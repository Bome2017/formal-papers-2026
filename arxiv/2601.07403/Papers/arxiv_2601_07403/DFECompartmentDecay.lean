module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Burcu Gürbüz, Aytül Gökçe, Joseph Páez Chávez, Thomas Götz, "Modeling and analysis of a novel
   two-strain dengue epidemics model considering secondary infections with increased mortality",
   arXiv:2601.07403, https://arxiv.org/abs/2601.07403. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2601_07403.DFELyapunovEstimate

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Compartmentwise Exponential Decay Estimates Near the DFE (`arXiv:2601.07403`, Section 3.2)

This module proves the coordinatewise exponential relaxation bounds for the susceptible and
recovered compartments (`S`, `U`, `R₁`, `R₂`, `S₁`, `S₂`, `R`) along any trajectory `γ` of
`vectorField p` inside a neighborhood of `p.dfe` once the infected human and vector aggregates
decay exponentially. Both interior differentiability (`∀ s > 0, HasDerivAt γ ... s`) and right-hand
continuity on `[0, ∞)` are used so the estimates apply directly to canonical
`ODE.IsGlobalForwardODESol` trajectories as well as globally `HasDerivAt` solutions.

## Main declarations

- `Papers.arxiv_2601_07403.dfeS_abs_decay_box`: two-sided exponential decay of
  `|γ t 0 - p.dfeS|`.
- `Papers.arxiv_2601_07403.dfeU_abs_decay_box`: two-sided exponential decay of
  `|γ t 10 - p.dfeU|`.
- `Papers.arxiv_2601_07403.secondary_human_decay_box`: exponential decay of the recovered and
  partially susceptible human compartments `R₁, R₂, S₁, S₂, R`.

## Source correspondence

Technical compartmentwise Grönwall estimates supporting the nonlinear local asymptotic stability
theorem in `twostrainbg.tex` (`\label{Subsec:R0}`, lines 546–552).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_07403

open Filter Set Topology

/-- Two-sided exponential decay of `|γ t 0 - p.dfeS|` inside a `B`-box around `p.dfe` whenever
the weighted vector aggregate `V₁ + V₂ + 2 V₁₂` decays exponentially. -/
lemma dfeS_abs_decay_box {p : ModelParams} {γ : ℝ → DengueState}
    {c B ηW W₀ δ t : ℝ} (hc_pos : 0 < c) (hηW : 0 < ηW) (hB : 0 < B) (hB_lt_U : B < p.dfeU)
    (hW₀_nn : 0 ≤ W₀) (hδ_pos : 0 < δ) (ht0 : 0 ≤ t)
    (hcont : ContinuousOn γ (Ici 0))
    (hγ : ∀ s > 0, HasDerivAt γ (vectorField p (γ s)) s)
    (hAdm : ∀ s ≥ 0, IsAdmissibleState (γ s))
    (h0 : |γ 0 0 - p.dfeS| < δ)
    (hbox : ∀ s ∈ Icc 0 t, ∀ i : Fin 14, |γ s i - p.dfe i| ≤ B)
    (hVH : ∀ s ∈ Icc 0 t, γ s 11 + γ s 12 + 2 * γ s 13 ≤ (W₀ / c) * Real.exp (-ηW * s)) :
    |γ t 0 - p.dfeS| ≤
      (δ + (2 * (p.α * (p.dfeS + B) / ((p.dfeU - B) * c)) / min p.μ ηW) * W₀) *
        Real.exp (-(min p.μ ηW / 2) * t) := by
  have hcont0 : ContinuousOn (fun s ↦ γ s 0) (Icc 0 t) :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp_continuousOn (hcont.mono Icc_subset_Ici_self)
  have hderiv0 : ∀ s > 0, HasDerivAt (fun r ↦ γ r 0) (vectorField p (γ s) 0) s := fun s hs ↦ by
    simpa [Function.comp_def] using
      (EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt.comp_hasDerivAt s (hγ s hs)
  have hΛ_eq : p.ΛN = p.μ * p.dfeS := by
    rw [p.dfeS_def, mul_div_cancel₀ _ p.μ_pos.ne']
  have hup : γ t 0 - p.dfeS ≤ δ * Real.exp (-p.μ * t) := by
    have hgron := TauCeti.le_mul_exp_integral_of_deriv_le_mul (q := fun _ ↦ -p.μ) ht0
      (hcont0.sub continuousOn_const) continuousOn_const intervalIntegrable_const
      (fun r hr ↦ (hderiv0 r hr.1).sub_const p.dfeS)
      (fun r hr ↦ by
        change vectorField p (γ r) 0 ≤ -p.μ * (γ r 0 - p.dfeS)
        simp only [vectorField_0, hΛ_eq]
        have hnn := (hAdm r hr.1.le).1
        have hMs_pos := (hAdm r hr.1.le).2.2
        have hdrop : 0 ≤ (p.α / vectorPop (γ r)) * γ r 0 * (γ r 11 + γ r 12 + 2 * γ r 13) :=
          mul_nonneg (mul_nonneg (div_nonneg p.α_pos.le hMs_pos.le) (hnn 0))
            (by linarith [hnn 11, hnn 12, hnn 13])
        linarith)
    have hint : ∫ _ in (0 : ℝ)..t, (-p.μ) = -p.μ * t := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
    rw [hint] at hgron
    exact hgron.trans (mul_le_mul_of_nonneg_right (abs_lt.1 h0).2.le (Real.exp_pos _).le)
  let K0 : ℝ := p.α * (p.dfeS + B) / ((p.dfeU - B) * c)
  have hK0_nn : 0 ≤ K0 := by
    have := sub_pos.2 hB_lt_U
    have := p.α_pos
    have := p.dfeS_pos
    positivity
  have hlow : p.dfeS - γ t 0 ≤
      (δ + (2 * K0 / min p.μ ηW) * W₀) * Real.exp (-(min p.μ ηW / 2) * t) := by
    have hdec := exp_decay_combined p.μ_pos hηW (mul_nonneg hK0_nn hW₀_nn) hδ_pos.le ht0
      (abs_lt.1 (abs_sub_comm (γ 0 0) p.dfeS ▸ h0)).2.le (continuousOn_const.sub hcont0)
      (fun r hr ↦ ⟨-vectorField p (γ r) 0,
        (hasDerivAt_const r p.dfeS).sub (hderiv0 r hr.1) |>.congr_deriv (by ring), by
        change -vectorField p (γ r) 0 ≤ K0 * W₀ * Real.exp (-ηW * r) - p.μ * (p.dfeS - γ r 0)
        simp only [vectorField_0, hΛ_eq]
        have hr_mem : r ∈ Icc 0 t := ⟨hr.1.le, hr.2.le⟩
        have hbr := hbox r hr_mem
        have hnn := (hAdm r hr.1.le).1
        have h0_le : γ r 0 ≤ p.dfeS + B := by
          have h1 := (abs_le.1 (hbr 0)).2; simp only [ModelParams.dfe_0] at h1; linarith
        have h10_ge : p.dfeU - B ≤ γ r 10 := by
          have h1 := (abs_le.1 (hbr 10)).1; simp only [ModelParams.dfe_10] at h1; linarith
        have hMs_ge : p.dfeU - B ≤ vectorPop (γ r) := by
          rw [vectorPop_def]; linarith [h10_ge, hnn 11, hnn 12, hnn 13]
        have hMs_pos : 0 < vectorPop (γ r) := lt_of_lt_of_le (sub_pos.2 hB_lt_U) hMs_ge
        have hVH_r := hVH r hr_mem
        have hterm : (p.α / vectorPop (γ r)) * γ r 0 * (γ r 11 + γ r 12 + 2 * γ r 13) ≤
            (K0 * W₀) * Real.exp (-ηW * r) := by
          have hS_add : 0 ≤ p.dfeS + B := by positivity [p.dfeS_pos]
          have hnum : p.α * γ r 0 * (γ r 11 + γ r 12 + 2 * γ r 13) ≤
              p.α * (p.dfeS + B) * ((W₀ / c) * Real.exp (-ηW * r)) := by
            have h1 : γ r 0 * (γ r 11 + γ r 12 + 2 * γ r 13) ≤
                (p.dfeS + B) * ((W₀ / c) * Real.exp (-ηW * r)) :=
              mul_le_mul h0_le hVH_r (by linarith [hnn 11, hnn 12, hnn 13]) hS_add
            have h2 := mul_le_mul_of_nonneg_left h1 p.α_pos.le
            linarith
          have hnum_nn : 0 ≤ p.α * (p.dfeS + B) * ((W₀ / c) * Real.exp (-ηW * r)) :=
            mul_nonneg (mul_nonneg p.α_pos.le hS_add)
              (mul_nonneg (div_nonneg hW₀_nn hc_pos.le) (Real.exp_pos _).le)
          calc (p.α / vectorPop (γ r)) * γ r 0 * (γ r 11 + γ r 12 + 2 * γ r 13)
              = (p.α * γ r 0 * (γ r 11 + γ r 12 + 2 * γ r 13)) / vectorPop (γ r) := by ring
            _ ≤ (p.α * (p.dfeS + B) * ((W₀ / c) * Real.exp (-ηW * r))) /
                  vectorPop (γ r) := div_le_div_of_nonneg_right hnum hMs_pos.le
            _ ≤ (p.α * (p.dfeS + B) * ((W₀ / c) * Real.exp (-ηW * r))) /
                  (p.dfeU - B) :=
                div_le_div_of_nonneg_left hnum_nn (sub_pos.2 hB_lt_U) hMs_ge
            _ = (K0 * W₀) * Real.exp (-ηW * r) := by
                dsimp only [K0]; field_simp [(sub_pos.2 hB_lt_U).ne', hc_pos.ne']
        linarith⟩)
    have hm_eq : 2 * (K0 * W₀) / min p.μ ηW = (2 * K0 / min p.μ ηW) * W₀ := by ring
    rwa [hm_eq] at hdec
  have hexp_μ : Real.exp (-p.μ * t) ≤ Real.exp (-(min p.μ ηW / 2) * t) := by
    apply Real.exp_le_exp.2
    have hm_le : min p.μ ηW ≤ p.μ := min_le_left p.μ ηW
    have hm_pos : 0 < min p.μ ηW := lt_min p.μ_pos hηW
    nlinarith [ht0]
  refine abs_le.2 ⟨?_, ?_⟩
  · linarith
  · have hm1 : δ * Real.exp (-p.μ * t) ≤ δ * Real.exp (-(min p.μ ηW / 2) * t) :=
      mul_le_mul_of_nonneg_left hexp_μ hδ_pos.le
    have hm2 : 0 ≤ (2 * K0 / min p.μ ηW) * W₀ * Real.exp (-(min p.μ ηW / 2) * t) := by
      have := lt_min p.μ_pos hηW
      positivity
    dsimp only [K0] at hm2
    linarith

/-- Two-sided exponential decay of `|γ t 10 - p.dfeU|` inside a `B`-box around `p.dfe` whenever
the human infectious aggregate `I₁ + I₂ + I₁₂ + I₂₁` decays exponentially. -/
lemma dfeU_abs_decay_box {p : ModelParams} {γ : ℝ → DengueState}
    {B ηW W₀ δ t : ℝ} (hηW : 0 < ηW) (hB : 0 < B) (hB_lt_S : B < p.dfeS)
    (hW₀_nn : 0 ≤ W₀) (hδ_pos : 0 < δ) (ht0 : 0 ≤ t)
    (hcont : ContinuousOn γ (Ici 0))
    (hγ : ∀ s > 0, HasDerivAt γ (vectorField p (γ s)) s)
    (hAdm : ∀ s ≥ 0, IsAdmissibleState (γ s))
    (h0 : |γ 0 10 - p.dfeU| < δ)
    (hbox : ∀ s ∈ Icc 0 t, ∀ i : Fin 14, |γ s i - p.dfe i| ≤ B)
    (hIH : ∀ s ∈ Icc 0 t, γ s 1 + γ s 2 + γ s 7 + γ s 8 ≤ W₀ * Real.exp (-ηW * s)) :
    |γ t 10 - p.dfeU| ≤
      (δ + (2 * (p.β * (p.dfeU + B) / (p.dfeS - B)) / min p.κ ηW) * W₀) *
        Real.exp (-(min p.κ ηW / 2) * t) := by
  have hcont10 : ContinuousOn (fun s ↦ γ s 10) (Icc 0 t) :=
    (EuclideanSpace.proj (𝕜 := ℝ) 10).continuous.comp_continuousOn (hcont.mono Icc_subset_Ici_self)
  have hderiv10 : ∀ s > 0, HasDerivAt (fun r ↦ γ r 10) (vectorField p (γ s) 10) s := fun s hs ↦ by
    simpa [Function.comp_def] using
      (EuclideanSpace.proj (𝕜 := ℝ) 10).hasFDerivAt.comp_hasDerivAt s (hγ s hs)
  have hΛ_eq : p.ΛM = p.κ * p.dfeU := by
    rw [p.dfeU_def, mul_div_cancel₀ _ p.κ_pos.ne']
  have hup : γ t 10 - p.dfeU ≤ δ * Real.exp (-p.κ * t) := by
    have hgron := TauCeti.le_mul_exp_integral_of_deriv_le_mul (q := fun _ ↦ -p.κ) ht0
      (hcont10.sub continuousOn_const) continuousOn_const intervalIntegrable_const
      (fun r hr ↦ (hderiv10 r hr.1).sub_const p.dfeU)
      (fun r hr ↦ by
        change vectorField p (γ r) 10 ≤ -p.κ * (γ r 10 - p.dfeU)
        simp only [vectorField_10, hΛ_eq]
        have hnn := (hAdm r hr.1.le).1
        have hNs_pos := (hAdm r hr.1.le).2.1
        have hdrop : 0 ≤ (p.β / humanPop (γ r)) * γ r 10 * (γ r 1 + γ r 2 + γ r 7 + γ r 8) :=
          mul_nonneg (mul_nonneg (div_nonneg p.β_pos.le hNs_pos.le) (hnn 10))
            (by linarith [hnn 1, hnn 2, hnn 7, hnn 8])
        linarith)
    have hint : ∫ _ in (0 : ℝ)..t, (-p.κ) = -p.κ * t := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
    rw [hint] at hgron
    exact hgron.trans (mul_le_mul_of_nonneg_right (abs_lt.1 h0).2.le (Real.exp_pos _).le)
  let K10 : ℝ := p.β * (p.dfeU + B) / (p.dfeS - B)
  have hK10_nn : 0 ≤ K10 := by
    have := sub_pos.2 hB_lt_S
    have := p.β_pos
    have := p.dfeU_pos
    positivity
  have hlow : p.dfeU - γ t 10 ≤
      (δ + (2 * K10 / min p.κ ηW) * W₀) * Real.exp (-(min p.κ ηW / 2) * t) := by
    have hdec := exp_decay_combined p.κ_pos hηW (mul_nonneg hK10_nn hW₀_nn) hδ_pos.le ht0
      (abs_lt.1 (abs_sub_comm (γ 0 10) p.dfeU ▸ h0)).2.le (continuousOn_const.sub hcont10)
      (fun r hr ↦ ⟨-vectorField p (γ r) 10,
        (hasDerivAt_const r p.dfeU).sub (hderiv10 r hr.1) |>.congr_deriv (by ring), by
        change -vectorField p (γ r) 10 ≤ K10 * W₀ * Real.exp (-ηW * r) - p.κ * (p.dfeU - γ r 10)
        simp only [vectorField_10, hΛ_eq]
        have hr_mem : r ∈ Icc 0 t := ⟨hr.1.le, hr.2.le⟩
        have hbr := hbox r hr_mem
        have hnn := (hAdm r hr.1.le).1
        have h10_le : γ r 10 ≤ p.dfeU + B := by
          have h1 := (abs_le.1 (hbr 10)).2; simp only [ModelParams.dfe_10] at h1; linarith
        have h0_ge : p.dfeS - B ≤ γ r 0 := by
          have h1 := (abs_le.1 (hbr 0)).1; simp only [ModelParams.dfe_0] at h1; linarith
        have hNs_ge : p.dfeS - B ≤ humanPop (γ r) := by
          rw [humanPop_def]
          linarith [h0_ge, hnn 1, hnn 2, hnn 3, hnn 4, hnn 5, hnn 6, hnn 7, hnn 8, hnn 9]
        have hNs_pos : 0 < humanPop (γ r) := lt_of_lt_of_le (sub_pos.2 hB_lt_S) hNs_ge
        have hIH_r := hIH r hr_mem
        have hterm : (p.β / humanPop (γ r)) * γ r 10 * (γ r 1 + γ r 2 + γ r 7 + γ r 8) ≤
            (K10 * W₀) * Real.exp (-ηW * r) := by
          have hU_add : 0 ≤ p.dfeU + B := by positivity [p.dfeU_pos]
          have hnum : p.β * γ r 10 * (γ r 1 + γ r 2 + γ r 7 + γ r 8) ≤
              p.β * (p.dfeU + B) * (W₀ * Real.exp (-ηW * r)) := by
            have h1 : γ r 10 * (γ r 1 + γ r 2 + γ r 7 + γ r 8) ≤
                (p.dfeU + B) * (W₀ * Real.exp (-ηW * r)) :=
              mul_le_mul h10_le hIH_r (by linarith [hnn 1, hnn 2, hnn 7, hnn 8]) hU_add
            have h2 := mul_le_mul_of_nonneg_left h1 p.β_pos.le
            linarith
          have hnum_nn : 0 ≤ p.β * (p.dfeU + B) * (W₀ * Real.exp (-ηW * r)) :=
            mul_nonneg (mul_nonneg p.β_pos.le hU_add) (mul_nonneg hW₀_nn (Real.exp_pos _).le)
          calc (p.β / humanPop (γ r)) * γ r 10 * (γ r 1 + γ r 2 + γ r 7 + γ r 8)
              = (p.β * γ r 10 * (γ r 1 + γ r 2 + γ r 7 + γ r 8)) / humanPop (γ r) := by ring
            _ ≤ (p.β * (p.dfeU + B) * (W₀ * Real.exp (-ηW * r))) / humanPop (γ r) :=
                div_le_div_of_nonneg_right hnum hNs_pos.le
            _ ≤ (p.β * (p.dfeU + B) * (W₀ * Real.exp (-ηW * r))) / (p.dfeS - B) :=
                div_le_div_of_nonneg_left hnum_nn (sub_pos.2 hB_lt_S) hNs_ge
            _ = (K10 * W₀) * Real.exp (-ηW * r) := by
                dsimp only [K10]; field_simp [(sub_pos.2 hB_lt_S).ne']
        linarith⟩)
    have hm_eq : 2 * (K10 * W₀) / min p.κ ηW = (2 * K10 / min p.κ ηW) * W₀ := by ring
    rwa [hm_eq] at hdec
  have hexp_κ : Real.exp (-p.κ * t) ≤ Real.exp (-(min p.κ ηW / 2) * t) := by
    apply Real.exp_le_exp.2
    have hm_le : min p.κ ηW ≤ p.κ := min_le_left p.κ ηW
    have hm_pos : 0 < min p.κ ηW := lt_min p.κ_pos hηW
    nlinarith [ht0]
  refine abs_le.2 ⟨?_, ?_⟩
  · linarith
  · have hm1 : δ * Real.exp (-p.κ * t) ≤ δ * Real.exp (-(min p.κ ηW / 2) * t) :=
      mul_le_mul_of_nonneg_left hexp_κ hδ_pos.le
    have hm2 : 0 ≤ (2 * K10 / min p.κ ηW) * W₀ * Real.exp (-(min p.κ ηW / 2) * t) := by
      have := lt_min p.κ_pos hηW
      positivity
    dsimp only [K10] at hm2
    linarith

/-- Cascaded exponential decay of the recovered and partially susceptible human compartments
`R₁` (`3`), `R₂` (`4`), `S₁` (`5`), `S₂` (`6`), and `R` (`9`) once `I₁ + I₂ + I₁₂ + I₂₁` decays
exponentially. -/
lemma secondary_human_decay_box {p : ModelParams} {γ : ℝ → DengueState}
    {ηW W₀ δ t mR12 η₁ mS12 mR9 : ℝ} (hηW : 0 < ηW) (hW₀_nn : 0 ≤ W₀) (hδ_pos : 0 < δ)
    (ht0 : 0 ≤ t) (hmR12 : mR12 = 2 * p.γ / min p.νbar ηW) (hη₁ : η₁ = min p.νbar ηW / 2)
    (hmS12 : mS12 = 2 * (p.ν * (1 + mR12)) / min p.μ η₁) (hmR9 : mR9 = 2 * p.γ / min p.μ ηW)
    (hcont : ContinuousOn γ (Ici 0))
    (hγ : ∀ s > 0, HasDerivAt γ (vectorField p (γ s)) s)
    (hAdm : ∀ s ≥ 0, IsAdmissibleState (γ s))
    (h0 : ∀ i : Fin 14, |γ 0 i - p.dfe i| < δ)
    (hIH : ∀ s ∈ Icc 0 t, γ s 1 + γ s 2 + γ s 7 + γ s 8 ≤ W₀ * Real.exp (-ηW * s))
    (hδ_le_W0 : δ ≤ W₀) :
    γ t 3 ≤ (δ + mR12 * W₀) * Real.exp (-η₁ * t) ∧
    γ t 4 ≤ (δ + mR12 * W₀) * Real.exp (-η₁ * t) ∧
    γ t 5 ≤ (δ + mS12 * W₀) * Real.exp (-(min p.μ η₁ / 2) * t) ∧
    γ t 6 ≤ (δ + mS12 * W₀) * Real.exp (-(min p.μ η₁ / 2) * t) ∧
    γ t 9 ≤ (δ + mR9 * W₀) * Real.exp (-(min p.μ ηW / 2) * t) := by
  have hcont_i : ∀ (i : Fin 14) {s : ℝ}, 0 ≤ s → ContinuousOn (fun r ↦ γ r i) (Icc 0 s) :=
    fun i s _ ↦
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn (hcont.mono Icc_subset_Ici_self)
  have hderiv : ∀ i : Fin 14, ∀ s > 0, HasDerivAt (fun r ↦ γ r i) (vectorField p (γ s) i) s :=
    fun i s hs ↦ by
      simpa [Function.comp_def] using
        (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt s (hγ s hs)
  have hR3_le : ∀ s ∈ Icc 0 t, γ s 3 ≤ (δ + mR12 * W₀) * Real.exp (-η₁ * s) := fun s hs ↦ by
    have h0_3 : γ 0 3 ≤ δ := by
      have h := (abs_lt.1 (h0 3)).2; simp only [ModelParams.dfe_3] at h; linarith
    have hdec := exp_decay_combined p.νbar_pos hηW (mul_nonneg p.γ_pos.le hW₀_nn) hδ_pos.le hs.1
      h0_3 (hcont_i 3 hs.1) (fun r hr ↦ ⟨vectorField p (γ r) 3, hderiv 3 r hr.1, by
        simp only [vectorField_3]
        have hnn := (hAdm r hr.1.le).1; have hI := hIH r ⟨hr.1.le, hr.2.le.trans hs.2⟩
        have hmul_γ := mul_le_mul_of_nonneg_left
          (by linarith [hnn 2, hnn 7, hnn 8] : γ r 1 ≤ W₀ * Real.exp (-ηW * r)) p.γ_pos.le
        linarith⟩)
    have hm_eq : 2 * (p.γ * W₀) / min p.νbar ηW = mR12 * W₀ := by rw [hmR12]; ring
    simpa only [← hη₁, hm_eq] using hdec
  have hR4_le : ∀ s ∈ Icc 0 t, γ s 4 ≤ (δ + mR12 * W₀) * Real.exp (-η₁ * s) := fun s hs ↦ by
    have h0_4 : γ 0 4 ≤ δ := by
      have h := (abs_lt.1 (h0 4)).2; simp only [ModelParams.dfe_4] at h; linarith
    have hdec := exp_decay_combined p.νbar_pos hηW (mul_nonneg p.γ_pos.le hW₀_nn) hδ_pos.le hs.1
      h0_4 (hcont_i 4 hs.1) (fun r hr ↦ ⟨vectorField p (γ r) 4, hderiv 4 r hr.1, by
        simp only [vectorField_4]
        have hnn := (hAdm r hr.1.le).1; have hI := hIH r ⟨hr.1.le, hr.2.le.trans hs.2⟩
        have hmul_γ := mul_le_mul_of_nonneg_left
          (by linarith [hnn 1, hnn 7, hnn 8] : γ r 2 ≤ W₀ * Real.exp (-ηW * r)) p.γ_pos.le
        linarith⟩)
    have hm_eq : 2 * (p.γ * W₀) / min p.νbar ηW = mR12 * W₀ := by rw [hmR12]; ring
    simpa only [← hη₁, hm_eq] using hdec
  have hη₁_pos : 0 < η₁ := by rw [hη₁]; exact half_pos (lt_min p.νbar_pos hηW)
  have hmR12_nn : 0 ≤ mR12 := by
    rw [hmR12]; exact div_nonneg (mul_nonneg zero_le_two p.γ_pos.le) (lt_min p.νbar_pos hηW).le
  have hC5_nn : 0 ≤ p.ν * ((1 + mR12) * W₀) :=
    mul_nonneg p.ν_pos.le (mul_nonneg (add_nonneg zero_le_one hmR12_nn) hW₀_nn)
  have hS5_le : γ t 5 ≤ (δ + mS12 * W₀) * Real.exp (-(min p.μ η₁ / 2) * t) := by
    have h0_5 : γ 0 5 ≤ δ := by
      have h := (abs_lt.1 (h0 5)).2; simp only [ModelParams.dfe_5] at h; linarith
    have hdec := exp_decay_combined p.μ_pos hη₁_pos hC5_nn hδ_pos.le ht0 h0_5 (hcont_i 5 ht0)
      (fun r hr ↦ ⟨vectorField p (γ r) 5, hderiv 5 r hr.1, by
        simp only [vectorField_5]
        have hnn := (hAdm r hr.1.le).1; have hMs_pos := (hAdm r hr.1.le).2.2
        have hdrop : 0 ≤ (p.σ / vectorPop (γ r)) * γ r 5 * (γ r 12 + γ r 13) :=
          mul_nonneg (mul_nonneg (div_nonneg p.σ_pos.le hMs_pos.le) (hnn 5))
            (add_nonneg (hnn 12) (hnn 13))
        have h3' : γ r 3 ≤ (1 + mR12) * W₀ * Real.exp (-η₁ * r) :=
          (hR3_le r ⟨hr.1.le, hr.2.le⟩).trans
            (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
        have hmul_ν := mul_le_mul_of_nonneg_left h3' p.ν_pos.le; linarith⟩)
    have hm_eq : 2 * (p.ν * ((1 + mR12) * W₀)) / min p.μ η₁ = mS12 * W₀ := by
      rw [hmS12]; ring
    rwa [hm_eq] at hdec
  have hS6_le : γ t 6 ≤ (δ + mS12 * W₀) * Real.exp (-(min p.μ η₁ / 2) * t) := by
    have h0_6 : γ 0 6 ≤ δ := by
      have h := (abs_lt.1 (h0 6)).2; simp only [ModelParams.dfe_6] at h; linarith
    have hdec := exp_decay_combined p.μ_pos hη₁_pos hC5_nn hδ_pos.le ht0 h0_6 (hcont_i 6 ht0)
      (fun r hr ↦ ⟨vectorField p (γ r) 6, hderiv 6 r hr.1, by
        simp only [vectorField_6]
        have hnn := (hAdm r hr.1.le).1; have hMs_pos := (hAdm r hr.1.le).2.2
        have hdrop : 0 ≤ (p.σ / vectorPop (γ r)) * γ r 6 * (γ r 11 + γ r 13) :=
          mul_nonneg (mul_nonneg (div_nonneg p.σ_pos.le hMs_pos.le) (hnn 6))
            (add_nonneg (hnn 11) (hnn 13))
        have h4' : γ r 4 ≤ (1 + mR12) * W₀ * Real.exp (-η₁ * r) :=
          (hR4_le r ⟨hr.1.le, hr.2.le⟩).trans
            (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
        have hmul_ν := mul_le_mul_of_nonneg_left h4' p.ν_pos.le; linarith⟩)
    have hm_eq : 2 * (p.ν * ((1 + mR12) * W₀)) / min p.μ η₁ = mS12 * W₀ := by
      rw [hmS12]; ring
    rwa [hm_eq] at hdec
  have hR9_le : γ t 9 ≤ (δ + mR9 * W₀) * Real.exp (-(min p.μ ηW / 2) * t) := by
    have h0_9 : γ 0 9 ≤ δ := by
      have h := (abs_lt.1 (h0 9)).2; simp only [ModelParams.dfe_9] at h; linarith
    have hdec := exp_decay_combined p.μ_pos hηW (mul_nonneg p.γ_pos.le hW₀_nn) hδ_pos.le ht0 h0_9
      (hcont_i 9 ht0) (fun r hr ↦ ⟨vectorField p (γ r) 9, hderiv 9 r hr.1, by
        simp only [vectorField_9]
        have hnn := (hAdm r hr.1.le).1; have hI := hIH r ⟨hr.1.le, hr.2.le⟩
        have hmul_γ := mul_le_mul_of_nonneg_left
          (by linarith [hnn 1, hnn 2] : γ r 7 + γ r 8 ≤ W₀ * Real.exp (-ηW * r)) p.γ_pos.le
        linarith⟩)
    have hm_eq : 2 * (p.γ * W₀) / min p.μ ηW = mR9 * W₀ := by rw [hmR9]; ring
    rwa [hm_eq] at hdec
  exact ⟨hR3_le t ⟨ht0, le_rfl⟩, hR4_le t ⟨ht0, le_rfl⟩, hS5_le, hS6_le, hR9_le⟩

end Papers.arxiv_2601_07403
