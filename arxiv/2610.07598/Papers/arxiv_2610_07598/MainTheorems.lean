module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nangao Zhang, "Stability threshold of the
   Poiseuille flow in 2D Navier-Stokes Boussinesq equations", arXiv:2610.07598,
   https://arxiv.org/abs/2610.07598. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2610.07598/README.md.
-/

public import Papers.arxiv_2610_07598.Bootstrap
public import Papers.arxiv_2610_07598.CounterexamplesUnbounded
public import Papers.arxiv_2610_07598.Counterexamples

/-!
# Main Theorems and Propositions 2.2 & 2.4

Main nonlinear stability and enhanced dissipation theorems for the 2D Navier–Stokes Boussinesq
equations around Poiseuille flow on `𝕋 × ℝ`, `𝕋 × [0, ∞)`, and `𝕋 × [-1, 1]` from Nangao Zhang,
*Stability threshold of the Poiseuille flow in 2D Navier-Stokes Boussinesq equations*
(`arXiv:2610.07598`, `arXiv:2610.07598v1`), under standard Lean axioms.

## Main declarations

* `prop2_2_omega`, `prop2_2_theta`: Proposition 2.2 (`\eqref{2.16}`–`\eqref{2.17}`).
* `prop2_4_omega`, `prop2_4_theta`: Proposition 2.4 (`\eqref{2.16}`–`\eqref{2.17}` on `[-1, 1]`).
* `thm1_1_bound`, `thm1_1`: Theorem 1.1 (`\label{thm1.1}`, `\eqref{1.4}`–`\eqref{1.7}`).
* `thm1_2_bound`, `thm1_2`: Theorem 1.2 (`\label{thm1.2}`, `\eqref{1.8}`–`\eqref{1.13}`,
  `\eqref{2.26}`–`\eqref{2.27}`).
* `thm1_1_nonvacuous`, `thm1_2_nonvacuous`: non-degenerate solution witnesses verifying joint
  satisfiability of all hypotheses of Theorems 1.1 and 1.2.

## Source correspondence

Corresponds to `arXiv:2610.07598v1`, Sections 1 and 2 (`\label{thm1.1}`, `\label{thm1.2}`,
`\label{p2}`, `\label{p4}`).
-/

public section

namespace Papers.arxiv_2610_07598

open MeasureTheory Set

/-! ### 1. Energy-to-Norm Extraction Helpers -/

private theorem nonzeroOmegaEnergy_le_totalOmegaEnergy {D : VerticalDomain} {ν μ m δ₀ t : ℝ}
    (hν : 0 < ν) (ω₀s : ℝ → ℝ → ℝ) (ωs φs : ℝ → ℤ → ℝ → ℂ) :
    nonzeroOmegaEnergy D ν μ m δ₀ t (ωs t) (φs t) ≤
      totalOmegaEnergy D ν μ m δ₀ ω₀s ωs φs t := by
  rw [totalOmegaEnergy_def]
  have h0 : 0 ≤ zeroOmegaEnergy D ν (ω₀s t) := by
    rw [zeroOmegaEnergy_def]
    positivity [yNormSq_nonneg D (ω₀s t),
      yNormSq_nonneg D (fun y ↦ y * dyFun (ω₀s t) y),
      yNormSq_nonneg D (dyFun (ω₀s t))]
  have hi : 0 ≤ (1 / 4 : ℝ) * ∫ τ in Icc 0 t,
      (zeroOmegaDissipation D ν (ω₀s τ) +
        nonzeroOmegaDissipation D ν μ m δ₀ τ (ωs τ) (φs τ)) :=
    mul_nonneg (by norm_num) (integral_Icc_nonneg_of_nonneg fun τ _ ↦ by
      have hd0 : 0 ≤ zeroOmegaDissipation D ν (ω₀s τ) := by
        rw [zeroOmegaDissipation_def]
        positivity [yNormSq_nonneg D (dyFun (ω₀s τ)),
          yNormSq_nonneg D (fun y ↦ y * dyyFun (ω₀s τ) y),
          yNormSq_nonneg D (dyyFun (ω₀s τ))]
      exact add_nonneg hd0 (nonzeroOmegaDissipation_nonneg hν.le _ _))
  linarith

private theorem nonzeroThetaEnergy_le_totalThetaEnergy {D : VerticalDomain} {ν μ m δ₀ t : ℝ}
    (hμ : 0 < μ) (θ₀s : ℝ → ℝ → ℝ) (θs : ℝ → ℤ → ℝ → ℂ) :
    nonzeroThetaEnergy D ν μ m δ₀ t (θs t) ≤
      totalThetaEnergy D ν μ m δ₀ θ₀s θs t := by
  rw [totalThetaEnergy_def]
  have h0 : 0 ≤ zeroThetaEnergy D μ (θ₀s t) := by
    rw [zeroThetaEnergy_def]
    positivity [yNormSq_nonneg D (θ₀s t),
      yNormSq_nonneg D (fun y ↦ y * dyFun (θ₀s t) y),
      yNormSq_nonneg D (dyFun (θ₀s t))]
  have hi : 0 ≤ (2 : ℝ) ^ (-14 : ℤ) * ∫ τ in Icc 0 t,
      (zeroThetaDissipation D μ (θ₀s τ) +
        nonzeroThetaDissipation D ν μ m δ₀ τ (θs τ)) :=
    mul_nonneg (by positivity) (integral_Icc_nonneg_of_nonneg fun τ _ ↦ by
      have hd0 : 0 ≤ zeroThetaDissipation D μ (θ₀s τ) := by
        rw [zeroThetaDissipation_def]
        positivity [yNormSq_nonneg D (dyFun (θ₀s τ)),
          yNormSq_nonneg D (fun y ↦ y * dyyFun (θ₀s τ) y),
          yNormSq_nonneg D (dyyFun (θ₀s τ))]
      exact add_nonneg hd0 (nonzeroThetaDissipation_nonneg hμ.le _))
  linarith

private theorem channelOmegaEnergy_split_le {ν μ m δ₀ t : ℝ} (hν : 0 < ν) (ht : 0 ≤ t)
    {u : ℝ → Torus2Pi → ℝ → ℝ × ℝ} {ω φ θ : ℝ → Torus2Pi → ℝ → ℝ}
    (hsol : IsPoiseuilleNSBSolution .channel ν μ m u ω φ θ) :
    Real.exp (2 * δ₀ * kappaMin ν μ * t) * zeroOmegaEnergy .channel ν (zeroModeReal (ω t)) ≤
        channelOmegaEnergy ν μ m δ₀ (fun s ↦ zeroModeReal (ω s))
          (fun s ↦ xMode (ω s)) (fun s ↦ xMode (φ s)) t ∧
      nonzeroOmegaEnergy .channel ν μ m δ₀ t (xMode (ω t)) (xMode (φ t)) ≤
        channelOmegaEnergy ν μ m δ₀ (fun s ↦ zeroModeReal (ω s))
          (fun s ↦ xMode (ω s)) (fun s ↦ xMode (φ s)) t := by
  rw [channelOmegaEnergy_def]
  have h0 : 0 ≤ Real.exp (2 * δ₀ * kappaMin ν μ * t) *
      zeroOmegaEnergy .channel ν (zeroModeReal (ω t)) := by
    rw [zeroOmegaEnergy_def]
    positivity [yNormSq_nonneg .channel (zeroModeReal (ω t)),
      yNormSq_nonneg .channel (fun y ↦ y * dyFun (zeroModeReal (ω t)) y),
      yNormSq_nonneg .channel (dyFun (zeroModeReal (ω t)))]
  have h1 : 0 ≤ nonzeroOmegaEnergy .channel ν μ m δ₀ t (xMode (ω t)) (xMode (φ t)) :=
    nonzeroOmegaEnergy_nonneg hν (fun _ hk ↦ (hsol.isSingleModeEvolution hk).reg_ω t ht)
      (μ := μ) (m := m) (δ₀ := δ₀) (t := t) (φk := xMode (φ t))
  have hi : 0 ≤ (1 / 4 : ℝ) * ∫ τ in Icc 0 t,
      (Real.exp (2 * δ₀ * kappaMin ν μ * τ) * zeroOmegaDissipation .channel ν (zeroModeReal (ω τ)) +
        nonzeroOmegaDissipation .channel ν μ m δ₀ τ (xMode (ω τ)) (xMode (φ τ))) :=
    mul_nonneg (by norm_num) (integral_Icc_nonneg_of_nonneg fun τ _ ↦ by
      have hd0 : 0 ≤ zeroOmegaDissipation .channel ν (zeroModeReal (ω τ)) := by
        rw [zeroOmegaDissipation_def]
        positivity [yNormSq_nonneg .channel (dyFun (zeroModeReal (ω τ))),
          yNormSq_nonneg .channel (fun y ↦ y * dyyFun (zeroModeReal (ω τ)) y),
          yNormSq_nonneg .channel (dyyFun (zeroModeReal (ω τ)))]
      exact add_nonneg (mul_nonneg (Real.exp_pos _).le hd0)
        (nonzeroOmegaDissipation_nonneg hν.le _ _))
  exact ⟨by linarith, by linarith⟩

private theorem channelThetaEnergySharp_split_le {ν μ m δ₀ t : ℝ} (hμ : 0 < μ) (ht : 0 ≤ t)
    {u : ℝ → Torus2Pi → ℝ → ℝ × ℝ} {ω φ θ : ℝ → Torus2Pi → ℝ → ℝ}
    (hsol : IsPoiseuilleNSBSolution .channel ν μ m u ω φ θ) :
    Real.exp (2 * δ₀ * kappaMin ν μ * t) * zeroThetaEnergy .channel μ (zeroModeReal (θ t)) ≤
        channelThetaEnergySharp ν μ m δ₀ (fun s ↦ zeroModeReal (θ s)) (fun s ↦ xMode (θ s)) t ∧
      nonzeroThetaEnergy .channel ν μ m δ₀ t (xMode (θ t)) ≤
        channelThetaEnergySharp ν μ m δ₀ (fun s ↦ zeroModeReal (θ s)) (fun s ↦ xMode (θ s)) t := by
  rw [channelThetaEnergySharp_def]
  have h0 : 0 ≤ Real.exp (2 * δ₀ * kappaMin ν μ * t) *
      zeroThetaEnergy .channel μ (zeroModeReal (θ t)) := by
    rw [zeroThetaEnergy_def]
    positivity [yNormSq_nonneg .channel (zeroModeReal (θ t)),
      yNormSq_nonneg .channel (fun y ↦ y * dyFun (zeroModeReal (θ t)) y),
      yNormSq_nonneg .channel (dyFun (zeroModeReal (θ t)))]
  have h1 : 0 ≤ nonzeroThetaEnergy .channel ν μ m δ₀ t (xMode (θ t)) :=
    nonzeroThetaEnergy_nonneg hμ (fun _ hk ↦ (hsol.isSingleModeEvolution hk).reg_θ t ht)
      (ν := ν) (m := m) (δ₀ := δ₀) (t := t)
  have hi : 0 ≤ (2 : ℝ) ^ (-14 : ℤ) * ∫ τ in Icc 0 t,
      (Real.exp (2 * δ₀ * kappaMin ν μ * τ) * zeroThetaDissipation .channel μ (zeroModeReal (θ τ)) +
        nonzeroThetaDissipation .channel ν μ m δ₀ τ (xMode (θ τ))) :=
    mul_nonneg (by positivity) (integral_Icc_nonneg_of_nonneg fun τ _ ↦ by
      have hd0 : 0 ≤ zeroThetaDissipation .channel μ (zeroModeReal (θ τ)) := by
        rw [zeroThetaDissipation_def]
        positivity [yNormSq_nonneg .channel (dyFun (zeroModeReal (θ τ))),
          yNormSq_nonneg .channel (fun y ↦ y * dyyFun (zeroModeReal (θ τ)) y),
          yNormSq_nonneg .channel (dyyFun (zeroModeReal (θ τ)))]
      exact add_nonneg (mul_nonneg (Real.exp_pos _).le hd0)
        (nonzeroThetaDissipation_nonneg hμ.le _))
  exact ⟨by linarith, by linarith⟩

private theorem exp_neg_mul_sqrt_bound {a B ε Ω E : ℝ}
    (hB : 0 ≤ B) (hε : 0 ≤ ε) (hΩ_nn : 0 ≤ Ω) (hΩ_le : Ω ≤ 1)
    (hE_le : Real.exp (2 * a) * E ≤ B * (ε * Ω) ^ 2) :
    Real.sqrt E ≤ Real.sqrt B * ε * Real.exp (-a) := by
  have hsq : (ε * Ω) ^ 2 ≤ ε ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hε hΩ_nn) (mul_le_of_le_one_right hε hΩ_le) 2
  have hB_le : Real.exp (2 * a) * E ≤ B * ε ^ 2 :=
    hE_le.trans (mul_le_mul_of_nonneg_left hsq hB)
  have hE_mul : E ≤ Real.exp (-(2 * a)) * (B * ε ^ 2) := by
    have hinv := mul_le_mul_of_nonneg_left hB_le (Real.exp_pos (-2 * a)).le
    rw [← mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul] at hinv
    simpa [neg_mul] using hinv
  have hrhs_sq : Real.exp (-(2 * a)) * (B * ε ^ 2) =
      (Real.sqrt B * ε * Real.exp (-a)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hB, sq (Real.exp (-a)), ← Real.exp_add,
      show -a + -a = -(2 * a) by ring, mul_comm]
  rw [hrhs_sq] at hE_mul
  exact (Real.sqrt_le_sqrt hE_mul).trans_eq (Real.sqrt_sq (by positivity))

private theorem uniform_channel_const_bounds (m : ℝ) :
    (5 * Real.sqrt (omegaBootstrapMult m) ≤
      nonzeroDecayConst m * Real.sqrt (omegaBootstrapMult m)) ∧
    (5 * Real.sqrt 8 ≤ nonzeroDecayConst m * Real.sqrt (omegaBootstrapMult m)) ∧
    (nonzeroDecayConst m * Real.sqrt 8 ≤
      nonzeroDecayConst m * Real.sqrt (omegaBootstrapMult m)) := by
  have h5_le : (5 : ℝ) ≤ nonzeroDecayConst m := by
    rw [nonzeroDecayConst_def]
    have h1 : 0 ≤ Real.sqrt (2 ^ (m + 1 : ℝ)) := Real.sqrt_nonneg _
    have h2 : 0 ≤ 32 * Real.sqrt (2 ^ (m - 1 / 4 : ℝ)) := by positivity
    linarith
  have h8_le : (8 : ℝ) ≤ omegaBootstrapMult m := by
    rw [omegaBootstrapMult_def]
    linarith [omegaConvectiveConst_pos m]
  have hrt8 : Real.sqrt 8 ≤ Real.sqrt (omegaBootstrapMult m) := Real.sqrt_le_sqrt h8_le
  have hC_nn : 0 ≤ nonzeroDecayConst m := (nonzeroDecayConst_pos m).le
  have hM_nn : 0 ≤ Real.sqrt (omegaBootstrapMult m) := Real.sqrt_nonneg _
  refine ⟨mul_le_mul_of_nonneg_right h5_le hM_nn, ?_, mul_le_mul_of_nonneg_left hrt8 hC_nn⟩
  exact (mul_le_mul_of_nonneg_left hrt8 (by norm_num)).trans
    (mul_le_mul_of_nonneg_right h5_le hM_nn)

/-! ### 2. Propositions 2.2 and 2.4 (`\eqref{2.16}`–`\eqref{2.17}`) -/

/-- Proposition 2.2 (`\eqref{2.16}`): nonzero-mode vorticity energy-dissipation differential
inequality on `[0, ∞)` across all three vertical domains `D`. -/
theorem prop2_2_omega {m : ℝ} (hm : 1 / 2 < m) :
    ∃ C > 0, ∀ {D : VerticalDomain} {ν μ δ₀ : ℝ},
      0 < ν → ν ≤ 1 → 0 < μ → μ ≤ 1 → 0 ≤ δ₀ → δ₀ ≤ (2 : ℝ) ^ (-16 : ℤ) →
      ∀ {u : ℝ → Torus2Pi → ℝ → ℝ × ℝ} {ω φ θ : ℝ → Torus2Pi → ℝ → ℝ},
      IsPoiseuilleNSBSolution D ν μ m u ω φ θ →
      ∀ {t : ℝ}, 0 ≤ t → ∃ S_ω : ℝ,
        HasDerivWithinAt (fun s ↦ nonzeroOmegaEnergy D ν μ m δ₀ s (xMode (ω s)) (xMode (φ s)))
          S_ω (Set.Ici 0) t ∧
        S_ω + (1 / 4 : ℝ) * nonzeroOmegaDissipation D ν μ m δ₀ t (xMode (ω t)) (xMode (φ t)) ≤
          C *
            (ν ^ (-(1 / 2 : ℝ)) *
                Real.sqrt (nonzeroOmegaEnergy D ν μ m δ₀ t (xMode (ω t)) (xMode (φ t))) *
                Real.sqrt (nonzeroOmegaDissipation D ν μ m δ₀ t (xMode (ω t)) (xMode (φ t))) *
                Real.sqrt (zeroOmegaDissipation D ν (zeroModeReal (ω t))) +
              ν ^ (-(3 / 4 : ℝ)) *
                Real.sqrt (nonzeroOmegaEnergy D ν μ m δ₀ t (xMode (ω t)) (xMode (φ t))) *
                nonzeroOmegaDissipation D ν μ m δ₀ t (xMode (ω t)) (xMode (φ t)) +
              ν ^ (-(1 / 2 : ℝ)) *
                Real.sqrt (zeroOmegaEnergy D ν (zeroModeReal (ω t))) *
                nonzeroOmegaDissipation D ν μ m δ₀ t (xMode (ω t)) (xMode (φ t)) +
              ν ^ (-(3 / 4 : ℝ)) *
                ySupNorm D (zeroModeReal fun x y ↦ (u t x y).1) *
                nonzeroOmegaDissipation D ν μ m δ₀ t (xMode (ω t)) (xMode (φ t)) +
              (ν ^ (-(1 / 2 : ℝ)) * μ ^ (-(5 / 6 : ℝ)) + ν⁻¹ * μ ^ (-(1 / 2 : ℝ))) *
                nonzeroThetaDissipation D ν μ m δ₀ t (xMode (θ t))) :=
  ⟨omegaConvectiveConst m, omegaConvectiveConst_pos m, by
    intro D ν μ δ₀ hν hν1 hμ hμ1 hδ₀ hδ_le u ω φ θ hsol t ht
    exact nonzeroOmegaEnergy_2_16 hsol hν hμ hν1 hμ1 hm hδ₀ hδ_le ht⟩

/-- Proposition 2.2 (`\eqref{2.17}`): nonzero-mode temperature energy-dissipation differential
inequality on `[0, ∞)` across all three vertical domains `D`, matching all terms of `\eqref{2.17}`
in `arXiv:2610.07598v1`. -/
theorem prop2_2_theta {m : ℝ} (hm : 1 / 2 < m) :
    ∃ C > 0, ∀ {D : VerticalDomain} {ν μ δ₀ : ℝ},
      0 < ν → ν ≤ 1 → 0 < μ → μ ≤ 1 → 0 ≤ δ₀ → δ₀ ≤ (2 : ℝ) ^ (-16 : ℤ) →
      ∀ {u : ℝ → Torus2Pi → ℝ → ℝ × ℝ} {ω φ θ : ℝ → Torus2Pi → ℝ → ℝ},
      IsPoiseuilleNSBSolution D ν μ m u ω φ θ →
      ∀ {t : ℝ}, 0 ≤ t → ∃ S_θ : ℝ,
        HasDerivWithinAt (fun s ↦ nonzeroThetaEnergy D ν μ m δ₀ s (xMode (θ s)))
          S_θ (Set.Ici 0) t ∧
        S_θ + (2 : ℝ) ^ (-14 : ℤ) * nonzeroThetaDissipation D ν μ m δ₀ t (xMode (θ t)) ≤
          C *
            (μ ^ (-(1 / 2 : ℝ)) *
                Real.sqrt (nonzeroThetaEnergy D ν μ m δ₀ t (xMode (θ t))) *
                Real.sqrt (nonzeroOmegaDissipation D ν μ m δ₀ t (xMode (ω t)) (xMode (φ t))) *
                Real.sqrt (zeroThetaDissipation D μ (zeroModeReal (θ t))) +
              (ν ^ (-(1 / 2 : ℝ)) + μ ^ (-(1 / 2 : ℝ)) + ν ^ (-(1 / 4 : ℝ)) * μ ^ (-(1 / 2 : ℝ))) *
                Real.sqrt (nonzeroThetaEnergy D ν μ m δ₀ t (xMode (θ t))) *
                Real.sqrt (nonzeroOmegaDissipation D ν μ m δ₀ t (xMode (ω t)) (xMode (φ t))) *
                Real.sqrt (nonzeroThetaDissipation D ν μ m δ₀ t (xMode (θ t))) +
              ν ^ (-(1 / 8 : ℝ)) * μ ^ (-(1 / 3 : ℝ)) *
                Real.sqrt (zeroOmegaEnergy D ν (zeroModeReal (ω t))) *
                nonzeroThetaDissipation D ν μ m δ₀ t (xMode (θ t)) +
              μ ^ (-(1 / 2 : ℝ)) *
                Real.sqrt (zeroThetaEnergy D μ (zeroModeReal (θ t))) *
                Real.sqrt (nonzeroThetaDissipation D ν μ m δ₀ t (xMode (θ t))) *
                Real.sqrt (nonzeroOmegaDissipation D ν μ m δ₀ t (xMode (ω t)) (xMode (φ t))) +
              μ ^ (-(1 / 2 : ℝ)) *
                Real.sqrt (nonzeroThetaEnergy D ν μ m δ₀ t (xMode (θ t))) *
                nonzeroThetaDissipation D ν μ m δ₀ t (xMode (θ t)) +
              μ ^ (-(2 / 3 : ℝ)) *
                ySupNorm D (zeroModeReal fun x y ↦ (u t x y).1) *
                nonzeroThetaDissipation D ν μ m δ₀ t (xMode (θ t)) +
              ν ^ (1 / 4 : ℝ) * μ ^ (-(3 / 4 : ℝ)) *
                Real.sqrt (nonzeroOmegaEnergy D ν μ m δ₀ t (xMode (ω t)) (xMode (φ t))) *
                Real.sqrt (nonzeroThetaDissipation D ν μ m δ₀ t (xMode (θ t))) *
                Real.sqrt (zeroThetaDissipation D μ (zeroModeReal (θ t))) +
              (ν ^ (1 / 4 : ℝ) * μ ^ (-(3 / 4 : ℝ)) + μ ^ (-(2 / 3 : ℝ)) + ν ^ (1 / 4 : ℝ) * μ⁻¹) *
                Real.sqrt (nonzeroOmegaEnergy D ν μ m δ₀ t (xMode (ω t)) (xMode (φ t))) *
                nonzeroThetaDissipation D ν μ m δ₀ t (xMode (θ t))) := by
  refine ⟨thetaConvectiveConst m, thetaConvectiveConst_pos m, ?_⟩
  intro D ν μ δ₀ hν hν1 hμ hμ1 hδ₀ hδ_le u ω φ θ hsol t ht
  obtain ⟨S_θ, hd, hb⟩ := nonzeroThetaEnergy_2_17 hsol hν hμ hν1 hμ1 hm hδ₀ hδ_le ht
  have hextra : 0 ≤ μ ^ (-(1 / 2 : ℝ)) *
      Real.sqrt (nonzeroThetaEnergy D ν μ m δ₀ t (xMode (θ t))) *
      nonzeroThetaDissipation D ν μ m δ₀ t (xMode (θ t)) :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hμ.le _) (Real.sqrt_nonneg _))
      (nonzeroThetaDissipation_nonneg hμ.le _)
  refine ⟨S_θ, hd, hb.trans (mul_le_mul_of_nonneg_left ?_ (thetaConvectiveConst_pos m).le)⟩
  linarith

/-- Proposition 2.4 (`\eqref{2.16}` on the finite channel `[-1, 1]`). -/
theorem prop2_4_omega {m : ℝ} (hm : 1 / 2 < m) :
    ∃ C > 0, ∀ {ν μ δ₀ : ℝ},
      0 < ν → ν ≤ 1 → 0 < μ → μ ≤ 1 → 0 ≤ δ₀ → δ₀ ≤ (2 : ℝ) ^ (-16 : ℤ) →
      ∀ {u : ℝ → Torus2Pi → ℝ → ℝ × ℝ} {ω φ θ : ℝ → Torus2Pi → ℝ → ℝ},
      IsPoiseuilleNSBSolution .channel ν μ m u ω φ θ →
      ∀ {t : ℝ}, 0 ≤ t → ∃ S_ω : ℝ,
        HasDerivWithinAt
          (fun s ↦ nonzeroOmegaEnergy .channel ν μ m δ₀ s (xMode (ω s)) (xMode (φ s)))
          S_ω (Set.Ici 0) t ∧
        S_ω + (1 / 4 : ℝ) *
            nonzeroOmegaDissipation .channel ν μ m δ₀ t (xMode (ω t)) (xMode (φ t)) ≤
          C *
            (ν ^ (-(1 / 2 : ℝ)) *
                Real.sqrt (nonzeroOmegaEnergy .channel ν μ m δ₀ t (xMode (ω t)) (xMode (φ t))) *
                Real.sqrt
                  (nonzeroOmegaDissipation .channel ν μ m δ₀ t (xMode (ω t)) (xMode (φ t))) *
                Real.sqrt (zeroOmegaDissipation .channel ν (zeroModeReal (ω t))) +
              ν ^ (-(3 / 4 : ℝ)) *
                Real.sqrt (nonzeroOmegaEnergy .channel ν μ m δ₀ t (xMode (ω t)) (xMode (φ t))) *
                nonzeroOmegaDissipation .channel ν μ m δ₀ t (xMode (ω t)) (xMode (φ t)) +
              ν ^ (-(1 / 2 : ℝ)) *
                Real.sqrt (zeroOmegaEnergy .channel ν (zeroModeReal (ω t))) *
                nonzeroOmegaDissipation .channel ν μ m δ₀ t (xMode (ω t)) (xMode (φ t)) +
              ν ^ (-(3 / 4 : ℝ)) *
                ySupNorm .channel (zeroModeReal fun x y ↦ (u t x y).1) *
                nonzeroOmegaDissipation .channel ν μ m δ₀ t (xMode (ω t)) (xMode (φ t)) +
              (ν ^ (-(1 / 2 : ℝ)) * μ ^ (-(5 / 6 : ℝ)) + ν⁻¹ * μ ^ (-(1 / 2 : ℝ))) *
                nonzeroThetaDissipation .channel ν μ m δ₀ t (xMode (θ t))) := by
  obtain ⟨C, hC, hprop⟩ := prop2_2_omega hm
  refine ⟨C, hC, ?_⟩
  intro ν μ δ₀ hν hν1 hμ hμ1 hδ₀ hδ_le u ω φ θ hsol t ht
  exact hprop hν hν1 hμ hμ1 hδ₀ hδ_le hsol ht

/-- Proposition 2.4 (`\eqref{2.17}` on the finite channel `[-1, 1]`). -/
theorem prop2_4_theta {m : ℝ} (hm : 1 / 2 < m) :
    ∃ C > 0, ∀ {ν μ δ₀ : ℝ},
      0 < ν → ν ≤ 1 → 0 < μ → μ ≤ 1 → 0 ≤ δ₀ → δ₀ ≤ (2 : ℝ) ^ (-16 : ℤ) →
      ∀ {u : ℝ → Torus2Pi → ℝ → ℝ × ℝ} {ω φ θ : ℝ → Torus2Pi → ℝ → ℝ},
      IsPoiseuilleNSBSolution .channel ν μ m u ω φ θ →
      ∀ {t : ℝ}, 0 ≤ t → ∃ S_θ : ℝ,
        HasDerivWithinAt (fun s ↦ nonzeroThetaEnergy .channel ν μ m δ₀ s (xMode (θ s)))
          S_θ (Set.Ici 0) t ∧
        S_θ + (2 : ℝ) ^ (-14 : ℤ) * nonzeroThetaDissipation .channel ν μ m δ₀ t (xMode (θ t)) ≤
          C *
            (μ ^ (-(1 / 2 : ℝ)) *
                Real.sqrt (nonzeroThetaEnergy .channel ν μ m δ₀ t (xMode (θ t))) *
                Real.sqrt
                  (nonzeroOmegaDissipation .channel ν μ m δ₀ t (xMode (ω t)) (xMode (φ t))) *
                Real.sqrt (zeroThetaDissipation .channel μ (zeroModeReal (θ t))) +
              (ν ^ (-(1 / 2 : ℝ)) + μ ^ (-(1 / 2 : ℝ)) + ν ^ (-(1 / 4 : ℝ)) * μ ^ (-(1 / 2 : ℝ))) *
                Real.sqrt (nonzeroThetaEnergy .channel ν μ m δ₀ t (xMode (θ t))) *
                Real.sqrt
                  (nonzeroOmegaDissipation .channel ν μ m δ₀ t (xMode (ω t)) (xMode (φ t))) *
                Real.sqrt (nonzeroThetaDissipation .channel ν μ m δ₀ t (xMode (θ t))) +
              ν ^ (-(1 / 8 : ℝ)) * μ ^ (-(1 / 3 : ℝ)) *
                Real.sqrt (zeroOmegaEnergy .channel ν (zeroModeReal (ω t))) *
                nonzeroThetaDissipation .channel ν μ m δ₀ t (xMode (θ t)) +
              μ ^ (-(1 / 2 : ℝ)) *
                Real.sqrt (zeroThetaEnergy .channel μ (zeroModeReal (θ t))) *
                Real.sqrt (nonzeroThetaDissipation .channel ν μ m δ₀ t (xMode (θ t))) *
                Real.sqrt
                  (nonzeroOmegaDissipation .channel ν μ m δ₀ t (xMode (ω t)) (xMode (φ t))) +
              μ ^ (-(1 / 2 : ℝ)) *
                Real.sqrt (nonzeroThetaEnergy .channel ν μ m δ₀ t (xMode (θ t))) *
                nonzeroThetaDissipation .channel ν μ m δ₀ t (xMode (θ t)) +
              μ ^ (-(2 / 3 : ℝ)) *
                ySupNorm .channel (zeroModeReal fun x y ↦ (u t x y).1) *
                nonzeroThetaDissipation .channel ν μ m δ₀ t (xMode (θ t)) +
              ν ^ (1 / 4 : ℝ) * μ ^ (-(3 / 4 : ℝ)) *
                Real.sqrt
                  (nonzeroOmegaEnergy .channel ν μ m δ₀ t (xMode (ω t)) (xMode (φ t))) *
                Real.sqrt (nonzeroThetaDissipation .channel ν μ m δ₀ t (xMode (θ t))) *
                Real.sqrt (zeroThetaDissipation .channel μ (zeroModeReal (θ t))) +
              (ν ^ (1 / 4 : ℝ) * μ ^ (-(3 / 4 : ℝ)) + μ ^ (-(2 / 3 : ℝ)) + ν ^ (1 / 4 : ℝ) * μ⁻¹) *
                Real.sqrt
                  (nonzeroOmegaEnergy .channel ν μ m δ₀ t (xMode (ω t)) (xMode (φ t))) *
                nonzeroThetaDissipation .channel ν μ m δ₀ t (xMode (θ t))) := by
  obtain ⟨C, hC, hprop⟩ := prop2_2_theta hm
  refine ⟨C, hC, ?_⟩
  intro ν μ δ₀ hν hν1 hμ hμ1 hδ₀ hδ_le u ω φ θ hsol t ht
  exact hprop hν hν1 hμ hμ1 hδ₀ hδ_le hsol ht

/-! ### 3. Main Theorems 1.1 and 1.2 -/

/-- Explicit-constant form of Theorem 1.1 on unbounded domains `D ∈ {ℝ, [0, ∞)}`:
for `0 < ε ≤ bootstrapEps m`, the global bootstrap energy bounds imply the exponential enhanced
dissipation bounds `\eqref{1.6}`–`\eqref{1.7}` for all `t ≥ 0` and `0 < ν, μ ≤ 1`. -/
theorem thm1_1_bound {D : VerticalDomain} (_hD : D.IsUnbounded) {ν μ m δ₀ ε : ℝ}
    (hν : 0 < ν) (hμ : 0 < μ) (hν1 : ν ≤ 1) (hμ1 : μ ≤ 1) (hm : 1 / 2 < m)
    (hδ₀ : 0 ≤ δ₀) (hδ_le : δ₀ ≤ (2 : ℝ) ^ (-16 : ℤ))
    (hε_pos : 0 < ε) (hε_le : ε ≤ bootstrapEps m)
    {u : ℝ → Torus2Pi → ℝ → ℝ × ℝ} {ω φ θ : ℝ → Torus2Pi → ℝ → ℝ}
    (hsol : IsPoiseuilleNSBSolution D ν μ m u ω φ θ)
    (hinit_ω : initialOmegaNorm D ν m (zeroModeReal fun x y ↦ (u 0 x y).1)
      (zeroModeReal (ω 0)) (xMode (ω 0)) (xMode (φ 0)) ≤ ε * omegaThreshold ν μ)
    (hinit_θ : initialThetaNorm D μ m (zeroModeReal (θ 0)) (xMode (θ 0)) ≤
      ε * thetaThreshold ν μ) :
    ∀ t ≥ 0,
      nonzeroOmegaDecayNorm D ν m (xMode (ω t)) (xMode (φ t)) ≤
        nonzeroDecayConst m * Real.sqrt (omegaBootstrapMult m) * ε *
          Real.exp (-δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t) ∧
      nonzeroThetaDecayNorm D μ m (xMode (θ t)) ≤
        nonzeroDecayConst m * Real.sqrt 8 * ε *
          Real.exp (-δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t) := by
  have hboot := totalOmegaThetaEnergy_global_bound hν hμ hν1 hμ1 hm hδ₀ hδ_le hε_pos hε_le
    hsol hinit_ω hinit_θ
  intro t ht
  obtain ⟨hEω, hEθ⟩ := hboot t ht
  have hω_le : nonzeroOmegaEnergy D ν μ m δ₀ t (xMode (ω t)) (xMode (φ t)) ≤
      omegaBootstrapMult m * (ε * omegaThreshold ν μ) ^ 2 :=
    (nonzeroOmegaEnergy_le_totalOmegaEnergy hν (fun s ↦ zeroModeReal (ω s))
      (fun s ↦ xMode (ω s)) (fun s ↦ xMode (φ s))).trans hEω
  have hθ_le : nonzeroThetaEnergy D ν μ m δ₀ t (xMode (θ t)) ≤
      8 * (ε * thetaThreshold ν μ) ^ 2 :=
    (nonzeroThetaEnergy_le_totalThetaEnergy hμ (fun s ↦ zeroModeReal (θ s))
      (fun s ↦ xMode (θ s))).trans hEθ
  have hrω : Real.sqrt (nonzeroOmegaEnergy D ν μ m δ₀ t (xMode (ω t)) (xMode (φ t))) ≤
      Real.sqrt (omegaBootstrapMult m) * ε := by
    have h0 : Real.exp (2 * (0 : ℝ)) *
        nonzeroOmegaEnergy D ν μ m δ₀ t (xMode (ω t)) (xMode (φ t)) ≤
        omegaBootstrapMult m * (ε * omegaThreshold ν μ) ^ 2 := by
      simpa using hω_le
    simpa using exp_neg_mul_sqrt_bound (omegaBootstrapMult_pos m).le hε_pos.le
      (omegaThreshold_pos hν hμ).le (omegaThreshold_le_one hν hν1) h0
  have hrθ : Real.sqrt (nonzeroThetaEnergy D ν μ m δ₀ t (xMode (θ t))) ≤ Real.sqrt 8 * ε := by
    have h0 : Real.exp (2 * (0 : ℝ)) * nonzeroThetaEnergy D ν μ m δ₀ t (xMode (θ t)) ≤
        8 * (ε * thetaThreshold ν μ) ^ 2 := by
      simpa using hθ_le
    simpa using exp_neg_mul_sqrt_bound (by norm_num) hε_pos.le
      (thetaThreshold_pos hν hμ).le (thetaThreshold_le_one hν hν1) h0
  have hnω := nonzeroOmegaDecayNorm_le (δ₀ := δ₀) hν hm ht hsol
  have hnθ := nonzeroThetaDecayNorm_le (ν := ν) (δ₀ := δ₀) hμ hm ht hsol
  have hexp_nn : 0 ≤ nonzeroDecayConst m * Real.exp (-δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t) :=
    mul_nonneg (nonzeroDecayConst_pos m).le (Real.exp_pos _).le
  refine ⟨?_, ?_⟩
  · exact hnω.trans ((mul_le_mul_of_nonneg_left hrω hexp_nn).trans_eq (by ring))
  · exact hnθ.trans ((mul_le_mul_of_nonneg_left hrθ hexp_nn).trans_eq (by ring))

/-- **Theorem 1.1** (`\label{thm1.1}`): nonlinear stability threshold and enhanced dissipation
for the 2D Navier–Stokes Boussinesq equations around Poiseuille flow on `𝕋 × ℝ` and
`𝕋 × [0, ∞)` (`\eqref{1.4}`–`\eqref{1.7}`). -/
theorem thm1_1 {m : ℝ} (hm : 1 / 2 < m) :
    ∃ ε₀ > 0, ∃ δ₁ > 0, ∃ C > 0, ∀ {D : VerticalDomain}, D.IsUnbounded →
      ∀ {ν μ δ₀ : ℝ}, 0 < ν → ν ≤ 1 → 0 < μ → μ ≤ 1 → 0 ≤ δ₀ → δ₀ ≤ δ₁ →
      ∀ {u : ℝ → Torus2Pi → ℝ → ℝ × ℝ} {ω φ θ : ℝ → Torus2Pi → ℝ → ℝ},
      IsPoiseuilleNSBSolution D ν μ m u ω φ θ →
      initialOmegaNorm D ν m (zeroModeReal fun x y ↦ (u 0 x y).1)
        (zeroModeReal (ω 0)) (xMode (ω 0)) (xMode (φ 0)) ≤ ε₀ * omegaThreshold ν μ →
      initialThetaNorm D μ m (zeroModeReal (θ 0)) (xMode (θ 0)) ≤
        ε₀ * thetaThreshold ν μ →
      ∀ t ≥ 0,
        nonzeroOmegaDecayNorm D ν m (xMode (ω t)) (xMode (φ t)) ≤
          C * ε₀ * Real.exp (-δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t) ∧
        nonzeroThetaDecayNorm D μ m (xMode (θ t)) ≤
          C * ε₀ * Real.exp (-δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t) := by
  let ε₀ := bootstrapEps m
  let δ₁ : ℝ := (2 : ℝ) ^ (-16 : ℤ)
  let C := nonzeroDecayConst m * Real.sqrt (omegaBootstrapMult m)
  have hε₀ : 0 < ε₀ := bootstrapEps_pos m
  have hδ₁ : 0 < δ₁ := by positivity
  have hC : 0 < C :=
    mul_pos (nonzeroDecayConst_pos m) (Real.sqrt_pos.mpr (omegaBootstrapMult_pos m))
  refine ⟨ε₀, hε₀, δ₁, hδ₁, C, hC, ?_⟩
  intro D hD ν μ δ₀ hν hν1 hμ hμ1 hδ₀ hδ_le u ω φ θ hsol hinit_ω hinit_θ t ht
  obtain ⟨hω, hθ⟩ := thm1_1_bound hD hν hμ hν1 hμ1 hm hδ₀ hδ_le hε₀ le_rfl
    hsol hinit_ω hinit_θ t ht
  have hCθ := (uniform_channel_const_bounds m).2.2
  have hexp_ε : 0 ≤ ε₀ * Real.exp (-δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t) :=
    mul_nonneg hε₀.le (Real.exp_pos _).le
  refine ⟨hω, hθ.trans ?_⟩
  calc nonzeroDecayConst m * Real.sqrt 8 * ε₀ * Real.exp (-δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t)
      = (nonzeroDecayConst m * Real.sqrt 8) *
          (ε₀ * Real.exp (-δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t)) := by ring
    _ ≤ C * (ε₀ * Real.exp (-δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t)) :=
        mul_le_mul_of_nonneg_right hCθ hexp_ε
    _ = C * ε₀ * Real.exp (-δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t) := by ring

/-- Explicit-constant form of Theorem 1.2 on the finite channel `𝕋 × [-1, 1]`:
gives both the channel energy bounds `\eqref{2.26}`–`\eqref{2.27}` and the four quantitative
decay inequalities `\eqref{1.10}`–`\eqref{1.13}` for all `t ≥ 0` and `0 < ν, μ ≤ 1`. -/
theorem thm1_2_bound {ν μ m δ₀ ε : ℝ}
    (hν : 0 < ν) (hμ : 0 < μ) (hν1 : ν ≤ 1) (hμ1 : μ ≤ 1) (hm : 1 / 2 < m)
    (hδ₀ : 0 ≤ δ₀) (hδ_le : δ₀ ≤ (2 : ℝ) ^ (-16 : ℤ))
    (hε_pos : 0 < ε) (hε_le : ε ≤ bootstrapEps m)
    {u : ℝ → Torus2Pi → ℝ → ℝ × ℝ} {ω φ θ : ℝ → Torus2Pi → ℝ → ℝ}
    (hsol : IsPoiseuilleNSBSolution .channel ν μ m u ω φ θ)
    (hinit_ω : initialOmegaNorm .channel ν m (zeroModeReal fun x y ↦ (u 0 x y).1)
      (zeroModeReal (ω 0)) (xMode (ω 0)) (xMode (φ 0)) ≤ ε * omegaThreshold ν μ)
    (hinit_θ : initialThetaNorm .channel μ m (zeroModeReal (θ 0)) (xMode (θ 0)) ≤
      ε * thetaThreshold ν μ) :
    ∀ t ≥ 0,
      channelOmegaEnergy ν μ m δ₀ (fun s ↦ zeroModeReal (ω s))
          (fun s ↦ xMode (ω s)) (fun s ↦ xMode (φ s)) t ≤
        omegaBootstrapMult m * (ε * omegaThreshold ν μ) ^ 2 ∧
      channelThetaEnergy ν μ m δ₀ (fun s ↦ zeroModeReal (θ s)) (fun s ↦ xMode (θ s)) t ≤
        32 * (ε * thetaThreshold ν μ) ^ 2 ∧
      zeroOmegaChannelNorm ν (zeroModeReal (ω t)) ≤
        5 * Real.sqrt (omegaBootstrapMult m) * ε * Real.exp (-δ₀ * kappaMin ν μ * t) ∧
      zeroThetaChannelNorm μ (zeroModeReal (θ t)) ≤
        5 * Real.sqrt 8 * ε * Real.exp (-δ₀ * kappaMin ν μ * t) ∧
      nonzeroOmegaDecayNorm .channel ν m (xMode (ω t)) (xMode (φ t)) ≤
        nonzeroDecayConst m * Real.sqrt (omegaBootstrapMult m) * ε *
          Real.exp (-δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t) ∧
      nonzeroThetaDecayNorm .channel μ m (xMode (θ t)) ≤
        nonzeroDecayConst m * Real.sqrt 8 * ε *
          Real.exp (-δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t) := by
  have hboot := channelOmegaThetaEnergy_global_bound hν hμ hν1 hμ1 hm hδ₀ hδ_le hε_pos hε_le
    hsol hinit_ω hinit_θ
  intro t ht
  obtain ⟨hEω, hEθ⟩ := hboot t ht
  have hEθ_lit : channelThetaEnergy ν μ m δ₀ (fun s ↦ zeroModeReal (θ s))
      (fun s ↦ xMode (θ s)) t ≤ 32 * (ε * thetaThreshold ν μ) ^ 2 :=
    (channelThetaEnergy_le_four_mul_sharp hμ ht hsol).trans (by linarith)
  obtain ⟨hω0_exp, hω1_le⟩ := channelOmegaEnergy_split_le hν ht hsol
  obtain ⟨hθ0_exp, hθ1_le⟩ := channelThetaEnergySharp_split_le hμ ht hsol
  have hrω0 : Real.sqrt (zeroOmegaEnergy .channel ν (zeroModeReal (ω t))) ≤
      Real.sqrt (omegaBootstrapMult m) * ε * Real.exp (-δ₀ * kappaMin ν μ * t) := by
    have h0 := hω0_exp.trans hEω
    rw [show 2 * δ₀ * kappaMin ν μ * t = 2 * (δ₀ * kappaMin ν μ * t) by ring] at h0
    simpa [neg_mul] using exp_neg_mul_sqrt_bound (omegaBootstrapMult_pos m).le hε_pos.le
      (omegaThreshold_pos hν hμ).le (omegaThreshold_le_one hν hν1) h0
  have hrθ0 : Real.sqrt (zeroThetaEnergy .channel μ (zeroModeReal (θ t))) ≤
      Real.sqrt 8 * ε * Real.exp (-δ₀ * kappaMin ν μ * t) := by
    have h0 := hθ0_exp.trans hEθ
    rw [show 2 * δ₀ * kappaMin ν μ * t = 2 * (δ₀ * kappaMin ν μ * t) by ring] at h0
    simpa [neg_mul] using exp_neg_mul_sqrt_bound (by norm_num) hε_pos.le
      (thetaThreshold_pos hν hμ).le (thetaThreshold_le_one hν hν1) h0
  have hrω1 : Real.sqrt (nonzeroOmegaEnergy .channel ν μ m δ₀ t (xMode (ω t)) (xMode (φ t))) ≤
      Real.sqrt (omegaBootstrapMult m) * ε := by
    have h0 : Real.exp (2 * (0 : ℝ)) *
        nonzeroOmegaEnergy .channel ν μ m δ₀ t (xMode (ω t)) (xMode (φ t)) ≤
        omegaBootstrapMult m * (ε * omegaThreshold ν μ) ^ 2 := by
      simpa using hω1_le.trans hEω
    simpa using exp_neg_mul_sqrt_bound (omegaBootstrapMult_pos m).le hε_pos.le
      (omegaThreshold_pos hν hμ).le (omegaThreshold_le_one hν hν1) h0
  have hrθ1 : Real.sqrt (nonzeroThetaEnergy .channel ν μ m δ₀ t (xMode (θ t))) ≤
      Real.sqrt 8 * ε := by
    have h0 : Real.exp (2 * (0 : ℝ)) * nonzeroThetaEnergy .channel ν μ m δ₀ t (xMode (θ t)) ≤
        8 * (ε * thetaThreshold ν μ) ^ 2 := by
      simpa using hθ1_le.trans hEθ
    simpa using exp_neg_mul_sqrt_bound (by norm_num) hε_pos.le
      (thetaThreshold_pos hν hμ).le (thetaThreshold_le_one hν hν1) h0
  have h0ω : zeroOmegaChannelNorm ν (zeroModeReal (ω t)) ≤
      5 * Real.sqrt (omegaBootstrapMult m) * ε * Real.exp (-δ₀ * kappaMin ν μ * t) :=
    (zeroOmegaChannelNorm_le hν (zeroModeReal (ω t))).trans
      ((mul_le_mul_of_nonneg_left hrω0 (by norm_num)).trans_eq (by ring))
  have h0θ : zeroThetaChannelNorm μ (zeroModeReal (θ t)) ≤
      5 * Real.sqrt 8 * ε * Real.exp (-δ₀ * kappaMin ν μ * t) :=
    (zeroThetaChannelNorm_le hμ (zeroModeReal (θ t))).trans
      ((mul_le_mul_of_nonneg_left hrθ0 (by norm_num)).trans_eq (by ring))
  have hexp_nn : 0 ≤ nonzeroDecayConst m * Real.exp (-δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t) :=
    mul_nonneg (nonzeroDecayConst_pos m).le (Real.exp_pos _).le
  have hnω : nonzeroOmegaDecayNorm .channel ν m (xMode (ω t)) (xMode (φ t)) ≤
      nonzeroDecayConst m * Real.sqrt (omegaBootstrapMult m) * ε *
        Real.exp (-δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t) :=
    (nonzeroOmegaDecayNorm_le (δ₀ := δ₀) hν hm ht hsol).trans
      ((mul_le_mul_of_nonneg_left hrω1 hexp_nn).trans_eq (by ring))
  have hnθ : nonzeroThetaDecayNorm .channel μ m (xMode (θ t)) ≤
      nonzeroDecayConst m * Real.sqrt 8 * ε *
        Real.exp (-δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t) :=
    (nonzeroThetaDecayNorm_le (ν := ν) (δ₀ := δ₀) hμ hm ht hsol).trans
      ((mul_le_mul_of_nonneg_left hrθ1 hexp_nn).trans_eq (by ring))
  exact ⟨hEω, hEθ_lit, h0ω, h0θ, hnω, hnθ⟩

/-- **Theorem 1.2** (`\label{thm1.2}`): nonlinear stability threshold, zero-mode Poincaré decay,
and nonzero-mode enhanced dissipation for the 2D Navier–Stokes Boussinesq equations around
Poiseuille flow on the finite channel `𝕋 × [-1, 1]` (`\eqref{1.8}`–`\eqref{1.13}`). -/
theorem thm1_2 {m : ℝ} (hm : 1 / 2 < m) :
    ∃ ε₀ > 0, ∃ δ₁ > 0, ∃ C > 0, ∀ {ν μ δ₀ : ℝ},
      0 < ν → ν ≤ 1 → 0 < μ → μ ≤ 1 → 0 ≤ δ₀ → δ₀ ≤ δ₁ →
      ∀ {u : ℝ → Torus2Pi → ℝ → ℝ × ℝ} {ω φ θ : ℝ → Torus2Pi → ℝ → ℝ},
      IsPoiseuilleNSBSolution .channel ν μ m u ω φ θ →
      initialOmegaNorm .channel ν m (zeroModeReal fun x y ↦ (u 0 x y).1)
        (zeroModeReal (ω 0)) (xMode (ω 0)) (xMode (φ 0)) ≤ ε₀ * omegaThreshold ν μ →
      initialThetaNorm .channel μ m (zeroModeReal (θ 0)) (xMode (θ 0)) ≤
        ε₀ * thetaThreshold ν μ →
      ∀ t ≥ 0,
        zeroOmegaChannelNorm ν (zeroModeReal (ω t)) ≤
          C * ε₀ * Real.exp (-δ₀ * kappaMin ν μ * t) ∧
        zeroThetaChannelNorm μ (zeroModeReal (θ t)) ≤
          C * ε₀ * Real.exp (-δ₀ * kappaMin ν μ * t) ∧
        nonzeroOmegaDecayNorm .channel ν m (xMode (ω t)) (xMode (φ t)) ≤
          C * ε₀ * Real.exp (-δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t) ∧
        nonzeroThetaDecayNorm .channel μ m (xMode (θ t)) ≤
          C * ε₀ * Real.exp (-δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t) := by
  let ε₀ := bootstrapEps m
  let δ₁ : ℝ := (2 : ℝ) ^ (-16 : ℤ)
  let C := nonzeroDecayConst m * Real.sqrt (omegaBootstrapMult m)
  have hε₀ : 0 < ε₀ := bootstrapEps_pos m
  have hδ₁ : 0 < δ₁ := by positivity
  have hC : 0 < C :=
    mul_pos (nonzeroDecayConst_pos m) (Real.sqrt_pos.mpr (omegaBootstrapMult_pos m))
  refine ⟨ε₀, hε₀, δ₁, hδ₁, C, hC, ?_⟩
  intro ν μ δ₀ hν hν1 hμ hμ1 hδ₀ hδ_le u ω φ θ hsol hinit_ω hinit_θ t ht
  obtain ⟨_, _, h0ω, h0θ, hnω, hnθ⟩ :=
    thm1_2_bound hν hμ hν1 hμ1 hm hδ₀ hδ_le hε₀ le_rfl hsol hinit_ω hinit_θ t ht
  obtain ⟨hC0ω, hC0θ, hCnθ⟩ := uniform_channel_const_bounds m
  have hexp0 : 0 ≤ ε₀ * Real.exp (-δ₀ * kappaMin ν μ * t) :=
    mul_nonneg hε₀.le (Real.exp_pos _).le
  have hexp1 : 0 ≤ ε₀ * Real.exp (-δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t) :=
    mul_nonneg hε₀.le (Real.exp_pos _).le
  refine ⟨h0ω.trans ?_, h0θ.trans ?_, hnω, hnθ.trans ?_⟩
  · exact ((mul_le_mul_of_nonneg_right hC0ω hexp0).trans_eq (by ring)).trans_eq' (by ring)
  · exact ((mul_le_mul_of_nonneg_right hC0θ hexp0).trans_eq (by ring)).trans_eq' (by ring)
  · exact ((mul_le_mul_of_nonneg_right hCnθ hexp1).trans_eq (by ring)).trans_eq' (by ring)

/-! ### 4. Joint Non-Vacuity Witnesses -/

/-- Non-vacuity of Theorem 1.1 on unbounded domains `D ∈ {ℝ, [0, ∞)}`:
for every `m > 1/2`, `0 < ν, μ ≤ 1`, and `0 ≤ δ₀ ≤ 2^(-16)`, there exists a non-zero global
classical solution satisfying the small-data hypotheses and conclusions of `thm1_1_bound`. -/
theorem thm1_1_nonvacuous {D : VerticalDomain} (hD : D.IsUnbounded)
    {ν μ m δ₀ : ℝ} (hν : 0 < ν) (hν1 : ν ≤ 1) (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    (hm : 1 / 2 < m) (hδ₀ : 0 ≤ δ₀) (hδ_le : δ₀ ≤ (2 : ℝ) ^ (-16 : ℤ)) :
    ∃ (u : ℝ → Torus2Pi → ℝ → ℝ × ℝ) (ω φ θ : ℝ → Torus2Pi → ℝ → ℝ),
      IsPoiseuilleNSBSolution D ν μ m u ω φ θ ∧
      ω 0 ≠ 0 ∧ θ 0 ≠ 0 ∧
      0 < yNormSq D (zeroModeReal (ω 0)) ∧ 0 < yNormSq D (zeroModeReal (θ 0)) ∧
      (∀ t ≥ 0,
        nonzeroOmegaDecayNorm D ν m (xMode (ω t)) (xMode (φ t)) ≤
          nonzeroDecayConst m * Real.sqrt (omegaBootstrapMult m) * bootstrapEps m *
            Real.exp (-δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t) ∧
        nonzeroThetaDecayNorm D μ m (xMode (θ t)) ≤
          nonzeroDecayConst m * Real.sqrt 8 * bootstrapEps m *
            Real.exp (-δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t)) := by
  have hε : 0 < bootstrapEps m := bootstrapEps_pos m
  obtain ⟨u, ω, φ, θ, hsol, hinit_ω, hinit_θ, hposω, hposθ, hneω, hneθ⟩ :=
    exists_nondegenerate_poiseuilleNSBSolution D ν μ m hε hν hν1 hμ hμ1
  exact ⟨u, ω, φ, θ, hsol, hneω, hneθ, hposω, hposθ,
    thm1_1_bound hD hν hμ hν1 hμ1 hm hδ₀ hδ_le hε le_rfl hsol hinit_ω hinit_θ⟩

/-- Non-vacuity of Theorem 1.2 on the finite channel `𝕋 × [-1, 1]`:
for every `m > 1/2`, `0 < ν, μ ≤ 1`, and `0 ≤ δ₀ ≤ 2^(-16)`, there exists a non-zero global
classical solution satisfying the small-data hypotheses and conclusions of `thm1_2_bound`. -/
theorem thm1_2_nonvacuous {ν μ m δ₀ : ℝ}
    (hν : 0 < ν) (hν1 : ν ≤ 1) (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    (hm : 1 / 2 < m) (hδ₀ : 0 ≤ δ₀) (hδ_le : δ₀ ≤ (2 : ℝ) ^ (-16 : ℤ)) :
    ∃ (u : ℝ → Torus2Pi → ℝ → ℝ × ℝ) (ω φ θ : ℝ → Torus2Pi → ℝ → ℝ),
      IsPoiseuilleNSBSolution .channel ν μ m u ω φ θ ∧
      ω 0 ≠ 0 ∧ θ 0 ≠ 0 ∧
      0 < yNormSq .channel (zeroModeReal (ω 0)) ∧ 0 < yNormSq .channel (zeroModeReal (θ 0)) ∧
      (∀ t ≥ 0,
        zeroOmegaChannelNorm ν (zeroModeReal (ω t)) ≤
          5 * Real.sqrt (omegaBootstrapMult m) * bootstrapEps m *
            Real.exp (-δ₀ * kappaMin ν μ * t) ∧
        zeroThetaChannelNorm μ (zeroModeReal (θ t)) ≤
          5 * Real.sqrt 8 * bootstrapEps m * Real.exp (-δ₀ * kappaMin ν μ * t) ∧
        nonzeroOmegaDecayNorm .channel ν m (xMode (ω t)) (xMode (φ t)) ≤
          nonzeroDecayConst m * Real.sqrt (omegaBootstrapMult m) * bootstrapEps m *
            Real.exp (-δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t) ∧
        nonzeroThetaDecayNorm .channel μ m (xMode (θ t)) ≤
          nonzeroDecayConst m * Real.sqrt 8 * bootstrapEps m *
            Real.exp (-δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t)) := by
  have hε : 0 < bootstrapEps m := bootstrapEps_pos m
  obtain ⟨u, ω, φ, θ, hsol, hinit_ω, hinit_θ, hposω, hposθ, hneω, hneθ⟩ :=
    exists_nondegenerate_poiseuilleNSBSolution .channel ν μ m hε hν hν1 hμ hμ1
  have hb := thm1_2_bound hν hμ hν1 hμ1 hm hδ₀ hδ_le hε le_rfl hsol hinit_ω hinit_θ
  exact ⟨u, ω, φ, θ, hsol, hneω, hneθ, hposω, hposθ, fun t ht ↦
    let ⟨_, _, h1, h2, h3, h4⟩ := hb t ht; ⟨h1, h2, h3, h4⟩⟩

end Papers.arxiv_2610_07598
