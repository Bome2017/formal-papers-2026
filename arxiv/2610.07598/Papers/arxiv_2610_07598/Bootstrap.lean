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

public import Papers.arxiv_2610_07598.BootstrapBounds

/-!
# Integrated Energy Bootstrap Inequalities and Global-in-Time Closure

Integrated bootstrap inequalities `\eqref{2.21}`–`\eqref{2.22}` and global-in-time energy closure
via the continuity bootstrap principle on `[0, ∞)` for both unbounded domains (`totalOmegaEnergy`,
`totalThetaEnergy`) and the finite channel (`channelOmegaEnergy`, `channelThetaEnergySharp`) in
Nangao Zhang, *Stability threshold of the Poiseuille flow in 2D Navier-Stokes Boussinesq equations*
(`arXiv:2610.07598`, `arXiv:2610.07598v1`), Section 2, under standard Lean axioms.

## Source correspondence

Corresponds to `arXiv:2610.07598v1`, Section 2 (`\eqref{2.21}`–`\eqref{2.22}`, proofs of Theorems
1.1 and 1.2).
-/

public section

namespace Papers.arxiv_2610_07598

open MeasureTheory Set Filter

/-! ### 1. Integration and Cauchy–Schwarz Helpers -/

private theorem integrableOn_of_continuousOn_Ici {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    {t : ℝ} : IntegrableOn f (Icc 0 t) volume :=
  (hf.mono Icc_subset_Ici_self).integrableOn_Icc

private theorem integral_const_mul_fn_le {f g : ℝ → ℝ} {c t : ℝ}
    (hf : ContinuousOn f (Ici 0)) (hg : ContinuousOn g (Ici 0))
    (hpt : ∀ τ ∈ Icc 0 t, f τ ≤ c * g τ) :
    ∫ τ in Icc 0 t, f τ ≤ c * ∫ τ in Icc 0 t, g τ := by
  have h1 := setIntegral_mono_on (integrableOn_of_continuousOn_Ici hf)
    ((integrableOn_of_continuousOn_Ici hg).const_mul c) measurableSet_Icc hpt
  rwa [integral_const_mul] at h1

private theorem integral_add_Icc_of_continuousOn {f g : ℝ → ℝ} {t : ℝ}
    (hf : ContinuousOn f (Ici 0)) (hg : ContinuousOn g (Ici 0)) :
    ∫ τ in Icc 0 t, (f τ + g τ) = (∫ τ in Icc 0 t, f τ) + (∫ τ in Icc 0 t, g τ) :=
  integral_add (integrableOn_of_continuousOn_Ici hf) (integrableOn_of_continuousOn_Ici hg)

private theorem integral_sqrt_mul_le_bound {E D : ℝ → ℝ} {M I t : ℝ}
    (hE : ContinuousOn E (Ici 0)) (hD : ContinuousOn D (Ici 0))
    (hD_nn : ∀ τ, 0 ≤ τ → 0 ≤ D τ)
    (hEM : ∀ τ ∈ Icc 0 t, E τ ≤ M) (hDI : ∫ τ in Icc 0 t, D τ ≤ I) :
    ∫ τ in Icc 0 t, Real.sqrt (E τ) * D τ ≤ Real.sqrt M * I := by
  have h1 := integral_const_mul_fn_le (c := Real.sqrt M) (hE.sqrt.mul hD) hD fun τ hτ ↦
    mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hEM τ hτ)) (hD_nn τ hτ.1)
  exact h1.trans (mul_le_mul_of_nonneg_left hDI (Real.sqrt_nonneg M))

private theorem integral_sqrt_cs_le_bound {E D₁ D₂ : ℝ → ℝ} {M I₁ I₂ t : ℝ}
    (hE : ContinuousOn E (Ici 0)) (hD₁ : ContinuousOn D₁ (Ici 0)) (hD₂ : ContinuousOn D₂ (Ici 0))
    (hD₁_nn : ∀ τ, 0 ≤ τ → 0 ≤ D₁ τ) (hD₂_nn : ∀ τ, 0 ≤ τ → 0 ≤ D₂ τ)
    (hEM : ∀ τ ∈ Icc 0 t, E τ ≤ M)
    (hI₁ : ∫ τ in Icc 0 t, D₁ τ ≤ I₁) (hI₂ : ∫ τ in Icc 0 t, D₂ τ ≤ I₂) :
    ∫ τ in Icc 0 t, Real.sqrt (E τ) * Real.sqrt (D₁ τ) * Real.sqrt (D₂ τ) ≤
      Real.sqrt M * Real.sqrt I₁ * Real.sqrt I₂ := by
  have hf : ContinuousOn (fun τ ↦ Real.sqrt (E τ) * Real.sqrt (D₁ τ) * Real.sqrt (D₂ τ))
      (Ici 0) := (hE.sqrt.mul hD₁.sqrt).mul hD₂.sqrt
  have hg : ContinuousOn (fun τ ↦ Real.sqrt (D₁ τ) * Real.sqrt (D₂ τ)) (Ici 0) :=
    hD₁.sqrt.mul hD₂.sqrt
  have h1 := integral_const_mul_fn_le (c := Real.sqrt M) hf hg fun τ hτ ↦ by
    have hsq : Real.sqrt (E τ) ≤ Real.sqrt M := Real.sqrt_le_sqrt (hEM τ hτ)
    calc Real.sqrt (E τ) * Real.sqrt (D₁ τ) * Real.sqrt (D₂ τ)
        = Real.sqrt (E τ) * (Real.sqrt (D₁ τ) * Real.sqrt (D₂ τ)) := by ring
      _ ≤ Real.sqrt M * (Real.sqrt (D₁ τ) * Real.sqrt (D₂ τ)) :=
          mul_le_mul_of_nonneg_right hsq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hcs := integral_sqrt_mul_sqrt_Icc_le hD₁_nn hD₂_nn hD₁ hD₂ (t := t)
  have hrt1 : Real.sqrt (∫ τ in Icc 0 t, D₁ τ) ≤ Real.sqrt I₁ := Real.sqrt_le_sqrt hI₁
  have hrt2 : Real.sqrt (∫ τ in Icc 0 t, D₂ τ) ≤ Real.sqrt I₂ := Real.sqrt_le_sqrt hI₂
  calc ∫ τ in Icc 0 t, Real.sqrt (E τ) * Real.sqrt (D₁ τ) * Real.sqrt (D₂ τ)
      ≤ Real.sqrt M * ∫ τ in Icc 0 t, Real.sqrt (D₁ τ) * Real.sqrt (D₂ τ) := h1
    _ ≤ Real.sqrt M * (Real.sqrt (∫ τ in Icc 0 t, D₁ τ) *
          Real.sqrt (∫ τ in Icc 0 t, D₂ τ)) :=
        mul_le_mul_of_nonneg_left hcs (Real.sqrt_nonneg M)
    _ ≤ Real.sqrt M * (Real.sqrt I₁ * Real.sqrt I₂) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hrt1 hrt2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
          (Real.sqrt_nonneg M)
    _ = Real.sqrt M * Real.sqrt I₁ * Real.sqrt I₂ := by ring

private theorem integral_add_hasDerivWithinAt_le {E₀ E₁ D₀ D₁ B₀ B₁ : ℝ → ℝ} {c t : ℝ}
    (ht : 0 ≤ t) (hD₀ : ContinuousOn D₀ (Ici 0)) (hD₁ : ContinuousOn D₁ (Ici 0))
    (hB₀ : ContinuousOn B₀ (Ici 0)) (hB₁ : ContinuousOn B₁ (Ici 0))
    (h₀ : ∀ τ, 0 ≤ τ → ∃ S₀, HasDerivWithinAt E₀ S₀ (Ici 0) τ ∧ S₀ + c * D₀ τ ≤ B₀ τ)
    (h₁ : ∀ τ, 0 ≤ τ → ∃ S₁, HasDerivWithinAt E₁ S₁ (Ici 0) τ ∧ S₁ + c * D₁ τ ≤ B₁ τ) :
    E₀ t + E₁ t + c * ∫ τ in Icc 0 t, (D₀ τ + D₁ τ) ≤
      (E₀ 0 + E₁ 0) + ((∫ τ in Icc 0 t, B₀ τ) + (∫ τ in Icc 0 t, B₁ τ)) := by
  have hint := integral_le_of_hasDerivWithinAt_Ici
    (E := fun s ↦ E₀ s + E₁ s) (D := fun τ ↦ D₀ τ + D₁ τ) (B := fun τ ↦ B₀ τ + B₁ τ)
    (c := c) ht (fun τ hτ ↦ by
      obtain ⟨S₀, hd₀, hb₀⟩ := h₀ τ hτ
      obtain ⟨S₁, hd₁, hb₁⟩ := h₁ τ hτ
      exact ⟨S₀ + S₁, hd₀.add hd₁, by linarith⟩)
    (hD₀.add hD₁) (hB₀.add hB₁)
  rwa [integral_add_Icc_of_continuousOn hB₀ hB₁] at hint

private theorem dissipation_integrals_le_of_energy {E₀ E₁ D₀ D₁ : ℝ → ℝ} {c M t : ℝ}
    (hc : 0 < c) (hE₀_nn : 0 ≤ E₀ t) (hE₁_nn : 0 ≤ E₁ t)
    (hD₀ : ContinuousOn D₀ (Ici 0)) (hD₁ : ContinuousOn D₁ (Ici 0))
    (hD₀_nn : ∀ τ, 0 ≤ τ → 0 ≤ D₀ τ) (hD₁_nn : ∀ τ, 0 ≤ τ → 0 ≤ D₁ τ)
    (hM : E₀ t + E₁ t + c * ∫ τ in Icc 0 t, (D₀ τ + D₁ τ) ≤ M) :
    (∫ τ in Icc 0 t, D₀ τ ≤ c⁻¹ * M) ∧ (∫ τ in Icc 0 t, D₁ τ ≤ c⁻¹ * M) := by
  have hint_eq : ∫ τ in Icc 0 t, (D₀ τ + D₁ τ) =
      (∫ τ in Icc 0 t, D₀ τ) + (∫ τ in Icc 0 t, D₁ τ) :=
    integral_add_Icc_of_continuousOn hD₀ hD₁
  have hI0_nn : 0 ≤ ∫ τ in Icc 0 t, D₀ τ := integral_Icc_nonneg_of_nonneg hD₀_nn
  have hI1_nn : 0 ≤ ∫ τ in Icc 0 t, D₁ τ := integral_Icc_nonneg_of_nonneg hD₁_nn
  have hmul : c * ((∫ τ in Icc 0 t, D₀ τ) + (∫ τ in Icc 0 t, D₁ τ)) ≤ M := by
    rw [← hint_eq]; linarith
  have hsum : (∫ τ in Icc 0 t, D₀ τ) + (∫ τ in Icc 0 t, D₁ τ) ≤ c⁻¹ * M := by
    have := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hc.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at this
  exact ⟨by linarith, by linarith⟩

/-! ### 2. Abstract Integrated Bootstrap Inequalities -/

private theorem abstract_omega_energy_step {ν μ m Mω Mθ uMax t : ℝ}
    {Eω0 Dω0 Eω1 Dω1 Dθ1 uSup : ℝ → ℝ}
    (hν : 0 < ν) (hν1 : ν ≤ 1) (hμ : 0 < μ) (ht : 0 ≤ t)
    (hMω : 0 ≤ Mω) (huMax : 0 ≤ uMax)
    (hEω0_c : ContinuousOn Eω0 (Ici 0)) (hEω1_c : ContinuousOn Eω1 (Ici 0))
    (hDω0_c : ContinuousOn Dω0 (Ici 0)) (hDω1_c : ContinuousOn Dω1 (Ici 0))
    (hDθ1_c : ContinuousOn Dθ1 (Ici 0)) (huSup_c : ContinuousOn uSup (Ici 0))
    (hDω0_nn : ∀ τ, 0 ≤ τ → 0 ≤ Dω0 τ) (hDω1_nn : ∀ τ, 0 ≤ τ → 0 ≤ Dω1 τ)
    (hEω0_le : ∀ τ ∈ Icc 0 t, Eω0 τ ≤ Mω)
    (hEω1_le : ∀ τ ∈ Icc 0 t, Eω1 τ ≤ Mω)
    (huSup_le : ∀ τ ∈ Icc 0 t, uSup τ ≤ uMax)
    (hIDω0 : ∫ τ in Icc 0 t, Dω0 τ ≤ 4 * Mω)
    (hIDω1 : ∫ τ in Icc 0 t, Dω1 τ ≤ 4 * Mω)
    (hIDθ1 : ∫ τ in Icc 0 t, Dθ1 τ ≤ (2 : ℝ) ^ 14 * Mθ)
    (hbal0 : ∀ τ, 0 ≤ τ → ∃ S₀, HasDerivWithinAt Eω0 S₀ (Ici 0) τ ∧
      S₀ + (1 / 4 : ℝ) * Dω0 τ ≤
        128 * ν ^ (-(1 / 2 : ℝ)) * Real.sqrt (Eω1 τ) * Real.sqrt (Dω0 τ) * Real.sqrt (Dω1 τ))
    (hbal1 : ∀ τ, 0 ≤ τ → ∃ S₁, HasDerivWithinAt Eω1 S₁ (Ici 0) τ ∧
      S₁ + (1 / 4 : ℝ) * Dω1 τ ≤ omegaConvectiveConst m *
        (ν ^ (-(1 / 2 : ℝ)) * Real.sqrt (Eω1 τ) * Real.sqrt (Dω1 τ) * Real.sqrt (Dω0 τ) +
         ν ^ (-(3 / 4 : ℝ)) * Real.sqrt (Eω1 τ) * Dω1 τ +
         ν ^ (-(1 / 2 : ℝ)) * Real.sqrt (Eω0 τ) * Dω1 τ +
         ν ^ (-(3 / 4 : ℝ)) * uSup τ * Dω1 τ +
         (ν ^ (-(1 / 2 : ℝ)) * μ ^ (-(5 / 6 : ℝ)) + ν⁻¹ * μ ^ (-(1 / 2 : ℝ))) * Dθ1 τ)) :
    Eω0 t + Eω1 t + (1 / 4 : ℝ) * ∫ τ in Icc 0 t, (Dω0 τ + Dω1 τ) ≤
      (Eω0 0 + Eω1 0) +
        ((512 + 12 * omegaConvectiveConst m) * ν ^ (-(3 / 4 : ℝ)) * Real.sqrt Mω * Mω +
          4 * omegaConvectiveConst m * ν ^ (-(3 / 4 : ℝ)) * uMax * Mω +
          (2 : ℝ) ^ 14 * omegaConvectiveConst m *
            (ν ^ (-(1 / 2 : ℝ)) * μ ^ (-(5 / 6 : ℝ)) + ν⁻¹ * μ ^ (-(1 / 2 : ℝ))) * Mθ) := by
  let Cω := omegaConvectiveConst m
  let B₀ : ℝ → ℝ := fun τ ↦
    128 * ν ^ (-(1 / 2 : ℝ)) * Real.sqrt (Eω1 τ) * Real.sqrt (Dω0 τ) * Real.sqrt (Dω1 τ)
  let t1 : ℝ → ℝ := fun τ ↦
    ν ^ (-(1 / 2 : ℝ)) * Real.sqrt (Eω1 τ) * Real.sqrt (Dω1 τ) * Real.sqrt (Dω0 τ)
  let t2 : ℝ → ℝ := fun τ ↦ ν ^ (-(3 / 4 : ℝ)) * Real.sqrt (Eω1 τ) * Dω1 τ
  let t3 : ℝ → ℝ := fun τ ↦ ν ^ (-(1 / 2 : ℝ)) * Real.sqrt (Eω0 τ) * Dω1 τ
  let t4 : ℝ → ℝ := fun τ ↦ ν ^ (-(3 / 4 : ℝ)) * uSup τ * Dω1 τ
  let t5 : ℝ → ℝ := fun τ ↦
    (ν ^ (-(1 / 2 : ℝ)) * μ ^ (-(5 / 6 : ℝ)) + ν⁻¹ * μ ^ (-(1 / 2 : ℝ))) * Dθ1 τ
  let B₁ : ℝ → ℝ := fun τ ↦ Cω * (t1 τ + t2 τ + t3 τ + t4 τ + t5 τ)
  have hcB₀ : ContinuousOn B₀ (Ici 0) :=
    (((hEω1_c.sqrt.const_mul (128 * ν ^ (-(1 / 2 : ℝ)))).mul hDω0_c.sqrt).mul hDω1_c.sqrt).congr
      fun τ _ ↦ by dsimp [B₀]
  have hct1 : ContinuousOn t1 (Ici 0) :=
    (((hEω1_c.sqrt.const_mul (ν ^ (-(1 / 2 : ℝ)))).mul hDω1_c.sqrt).mul hDω0_c.sqrt).congr
      fun τ _ ↦ by dsimp [t1]
  have hct2 : ContinuousOn t2 (Ici 0) :=
    ((hEω1_c.sqrt.const_mul (ν ^ (-(3 / 4 : ℝ)))).mul hDω1_c).congr
      fun τ _ ↦ by dsimp [t2]
  have hct3 : ContinuousOn t3 (Ici 0) :=
    ((hEω0_c.sqrt.const_mul (ν ^ (-(1 / 2 : ℝ)))).mul hDω1_c).congr
      fun τ _ ↦ by dsimp [t3]
  have hct4 : ContinuousOn t4 (Ici 0) :=
    ((huSup_c.const_mul (ν ^ (-(3 / 4 : ℝ)))).mul hDω1_c).congr
      fun τ _ ↦ by dsimp [t4]
  have hct5 : ContinuousOn t5 (Ici 0) := hDθ1_c.const_mul _
  have hcB₁ : ContinuousOn B₁ (Ici 0) :=
    ((((hct1.add hct2).add hct3).add hct4).add hct5).const_mul Cω
  have hint := integral_add_hasDerivWithinAt_le ht hDω0_c hDω1_c hcB₀ hcB₁ hbal0 hbal1
  have hrt4 : Real.sqrt (4 * Mω) = 2 * Real.sqrt Mω := by
    rw [Real.sqrt_mul (by norm_num),
      show Real.sqrt 4 = 2 by rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; norm_num]
  have hcs0 : ∫ τ in Icc 0 t, Real.sqrt (Eω1 τ) * Real.sqrt (Dω0 τ) * Real.sqrt (Dω1 τ) ≤
      4 * Real.sqrt Mω * Mω := by
    calc ∫ τ in Icc 0 t, Real.sqrt (Eω1 τ) * Real.sqrt (Dω0 τ) * Real.sqrt (Dω1 τ)
        ≤ Real.sqrt Mω * Real.sqrt (4 * Mω) * Real.sqrt (4 * Mω) :=
          integral_sqrt_cs_le_bound hEω1_c hDω0_c hDω1_c hDω0_nn hDω1_nn hEω1_le hIDω0 hIDω1
      _ = Real.sqrt Mω * (2 * Real.sqrt Mω) * (2 * Real.sqrt Mω) := by rw [hrt4]
      _ = 4 * Real.sqrt Mω * (Real.sqrt Mω * Real.sqrt Mω) := by ring
      _ = 4 * Real.sqrt Mω * Mω := by rw [Real.mul_self_sqrt hMω]
  have hcs1 : ∫ τ in Icc 0 t, Real.sqrt (Eω1 τ) * Real.sqrt (Dω1 τ) * Real.sqrt (Dω0 τ) ≤
      4 * Real.sqrt Mω * Mω := by
    have heq : (fun τ ↦ Real.sqrt (Eω1 τ) * Real.sqrt (Dω1 τ) * Real.sqrt (Dω0 τ)) =
        fun τ ↦ Real.sqrt (Eω1 τ) * Real.sqrt (Dω0 τ) * Real.sqrt (Dω1 τ) :=
      funext fun τ ↦ by ring
    rwa [heq]
  have hI_B₀ : ∫ τ in Icc 0 t, B₀ τ ≤ 512 * ν ^ (-(1 / 2 : ℝ)) * Real.sqrt Mω * Mω := by
    have heq : B₀ = fun τ ↦ (128 * ν ^ (-(1 / 2 : ℝ))) *
        (Real.sqrt (Eω1 τ) * Real.sqrt (Dω0 τ) * Real.sqrt (Dω1 τ)) :=
      funext fun τ ↦ by dsimp [B₀]; ring
    rw [heq, integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hcs0 (by positivity)).trans_eq (by ring)
  have hI_t1 : ∫ τ in Icc 0 t, t1 τ ≤ 4 * ν ^ (-(1 / 2 : ℝ)) * Real.sqrt Mω * Mω := by
    have heq : t1 = fun τ ↦ ν ^ (-(1 / 2 : ℝ)) *
        (Real.sqrt (Eω1 τ) * Real.sqrt (Dω1 τ) * Real.sqrt (Dω0 τ)) :=
      funext fun τ ↦ by dsimp [t1]; ring
    rw [heq, integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hcs1 (by positivity)).trans_eq (by ring)
  have hI_t2 : ∫ τ in Icc 0 t, t2 τ ≤ 4 * ν ^ (-(3 / 4 : ℝ)) * Real.sqrt Mω * Mω := by
    have heq : t2 = fun τ ↦ ν ^ (-(3 / 4 : ℝ)) * (Real.sqrt (Eω1 τ) * Dω1 τ) :=
      funext fun τ ↦ by dsimp [t2]; ring
    rw [heq, integral_const_mul]
    have hsub := integral_sqrt_mul_le_bound hEω1_c hDω1_c hDω1_nn hEω1_le hIDω1
    exact (mul_le_mul_of_nonneg_left hsub (by positivity)).trans_eq (by ring)
  have hI_t3 : ∫ τ in Icc 0 t, t3 τ ≤ 4 * ν ^ (-(1 / 2 : ℝ)) * Real.sqrt Mω * Mω := by
    have heq : t3 = fun τ ↦ ν ^ (-(1 / 2 : ℝ)) * (Real.sqrt (Eω0 τ) * Dω1 τ) :=
      funext fun τ ↦ by dsimp [t3]; ring
    rw [heq, integral_const_mul]
    have hsub := integral_sqrt_mul_le_bound hEω0_c hDω1_c hDω1_nn hEω0_le hIDω1
    exact (mul_le_mul_of_nonneg_left hsub (by positivity)).trans_eq (by ring)
  have hI_t4 : ∫ τ in Icc 0 t, t4 τ ≤ 4 * ν ^ (-(3 / 4 : ℝ)) * uMax * Mω := by
    have hsub := integral_const_mul_fn_le (c := ν ^ (-(3 / 4 : ℝ)) * uMax) hct4 hDω1_c
      fun τ hτ ↦ by
        dsimp only [t4]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (huSup_le τ hτ) (by positivity)) (hDω1_nn τ hτ.1)
    exact hsub.trans ((mul_le_mul_of_nonneg_left hIDω1 (by positivity)).trans_eq (by ring))
  have hI_t5 : ∫ τ in Icc 0 t, t5 τ ≤ (2 : ℝ) ^ 14 *
      (ν ^ (-(1 / 2 : ℝ)) * μ ^ (-(5 / 6 : ℝ)) + ν⁻¹ * μ ^ (-(1 / 2 : ℝ))) * Mθ := by
    have heq : t5 = fun τ ↦
        (ν ^ (-(1 / 2 : ℝ)) * μ ^ (-(5 / 6 : ℝ)) + ν⁻¹ * μ ^ (-(1 / 2 : ℝ))) * Dθ1 τ := rfl
    rw [heq, integral_const_mul]
    have hc_nn : 0 ≤ ν ^ (-(1 / 2 : ℝ)) * μ ^ (-(5 / 6 : ℝ)) + ν⁻¹ * μ ^ (-(1 / 2 : ℝ)) := by
      positivity
    exact (mul_le_mul_of_nonneg_left hIDθ1 hc_nn).trans_eq (by ring)
  have hI_B₁_split : ∫ τ in Icc 0 t, B₁ τ = Cω *
      ((∫ τ in Icc 0 t, t1 τ) + (∫ τ in Icc 0 t, t2 τ) + (∫ τ in Icc 0 t, t3 τ) +
        (∫ τ in Icc 0 t, t4 τ) + (∫ τ in Icc 0 t, t5 τ)) := by
    have h12 : ContinuousOn (fun τ ↦ t1 τ + t2 τ) (Ici 0) := hct1.add hct2
    have h123 : ContinuousOn (fun τ ↦ t1 τ + t2 τ + t3 τ) (Ici 0) := h12.add hct3
    have h1234 : ContinuousOn (fun τ ↦ t1 τ + t2 τ + t3 τ + t4 τ) (Ici 0) := h123.add hct4
    dsimp only [B₁]
    rw [integral_const_mul,
      integral_add_Icc_of_continuousOn h1234 hct5,
      integral_add_Icc_of_continuousOn h123 hct4,
      integral_add_Icc_of_continuousOn h12 hct3,
      integral_add_Icc_of_continuousOn hct1 hct2]
  have hν_le : ν ^ (-(1 / 2 : ℝ)) ≤ ν ^ (-(3 / 4 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_ge hν hν1 (by norm_num)
  have hCω_nn : 0 ≤ Cω := omegaConvectiveConst_pos m |>.le
  have hrm : 0 ≤ Real.sqrt Mω * Mω := mul_nonneg (Real.sqrt_nonneg _) hMω
  have h12 : 512 * ν ^ (-(1 / 2 : ℝ)) * Real.sqrt Mω * Mω +
      Cω * (4 * ν ^ (-(1 / 2 : ℝ)) * Real.sqrt Mω * Mω +
        4 * ν ^ (-(3 / 4 : ℝ)) * Real.sqrt Mω * Mω +
        4 * ν ^ (-(1 / 2 : ℝ)) * Real.sqrt Mω * Mω) ≤
      (512 + 12 * Cω) * ν ^ (-(3 / 4 : ℝ)) * Real.sqrt Mω * Mω := by
    have ha : ν ^ (-(1 / 2 : ℝ)) * (Real.sqrt Mω * Mω) ≤
        ν ^ (-(3 / 4 : ℝ)) * (Real.sqrt Mω * Mω) := mul_le_mul_of_nonneg_right hν_le hrm
    have hlin : (512 + 8 * Cω) * (ν ^ (-(1 / 2 : ℝ)) * (Real.sqrt Mω * Mω)) +
        4 * Cω * (ν ^ (-(3 / 4 : ℝ)) * (Real.sqrt Mω * Mω)) ≤
        (512 + 12 * Cω) * (ν ^ (-(3 / 4 : ℝ)) * (Real.sqrt Mω * Mω)) := by
      have h512 : 0 ≤ 512 + 8 * Cω := by positivity
      linarith [mul_le_mul_of_nonneg_left ha h512]
    linarith
  have hB₁_le : ∫ τ in Icc 0 t, B₁ τ ≤ Cω *
      ((4 * ν ^ (-(1 / 2 : ℝ)) * Real.sqrt Mω * Mω +
          4 * ν ^ (-(3 / 4 : ℝ)) * Real.sqrt Mω * Mω +
          4 * ν ^ (-(1 / 2 : ℝ)) * Real.sqrt Mω * Mω) +
        4 * ν ^ (-(3 / 4 : ℝ)) * uMax * Mω +
        (2 : ℝ) ^ 14 * (ν ^ (-(1 / 2 : ℝ)) * μ ^ (-(5 / 6 : ℝ)) + ν⁻¹ * μ ^ (-(1 / 2 : ℝ))) *
          Mθ) := by
    rw [hI_B₁_split]
    exact mul_le_mul_of_nonneg_left (by linarith) hCω_nn
  dsimp only [Cω] at h12 hB₁_le
  linarith

private theorem abstract_theta_energy_step {ν μ m Mω Mθ uMax t : ℝ}
    {Eθ0 Dθ0 Eθ1 Dθ1 Eω0 Eω1 Dω1 uSup : ℝ → ℝ}
    (hν : 0 < ν) (hμ : 0 < μ) (ht : 0 ≤ t)
    (hMθ : 0 ≤ Mθ) (huMax : 0 ≤ uMax)
    (hEθ0_c : ContinuousOn Eθ0 (Ici 0)) (hEθ1_c : ContinuousOn Eθ1 (Ici 0))
    (hDθ0_c : ContinuousOn Dθ0 (Ici 0)) (hDθ1_c : ContinuousOn Dθ1 (Ici 0))
    (hEω0_c : ContinuousOn Eω0 (Ici 0)) (hEω1_c : ContinuousOn Eω1 (Ici 0))
    (hDω1_c : ContinuousOn Dω1 (Ici 0)) (huSup_c : ContinuousOn uSup (Ici 0))
    (hDθ0_nn : ∀ τ, 0 ≤ τ → 0 ≤ Dθ0 τ) (hDθ1_nn : ∀ τ, 0 ≤ τ → 0 ≤ Dθ1 τ)
    (hDω1_nn : ∀ τ, 0 ≤ τ → 0 ≤ Dω1 τ)
    (hEθ0_le : ∀ τ ∈ Icc 0 t, Eθ0 τ ≤ Mθ)
    (hEθ1_le : ∀ τ ∈ Icc 0 t, Eθ1 τ ≤ Mθ)
    (hEω0_le : ∀ τ ∈ Icc 0 t, Eω0 τ ≤ Mω)
    (hEω1_le : ∀ τ ∈ Icc 0 t, Eω1 τ ≤ Mω)
    (huSup_le : ∀ τ ∈ Icc 0 t, uSup τ ≤ uMax)
    (hIDθ0 : ∫ τ in Icc 0 t, Dθ0 τ ≤ (2 : ℝ) ^ 14 * Mθ)
    (hIDθ1 : ∫ τ in Icc 0 t, Dθ1 τ ≤ (2 : ℝ) ^ 14 * Mθ)
    (hIDω1 : ∫ τ in Icc 0 t, Dω1 τ ≤ 4 * Mω)
    (hbal0 : ∀ τ, 0 ≤ τ → ∃ S₀, HasDerivWithinAt Eθ0 S₀ (Ici 0) τ ∧
      S₀ + (2 : ℝ) ^ (-14 : ℤ) * Dθ0 τ ≤ 128 *
        ((μ ^ (-(1 / 2 : ℝ)) + ν ^ (-(1 / 4 : ℝ)) * μ ^ (-(1 / 4 : ℝ))) *
            Real.sqrt (Eθ1 τ) * Real.sqrt (Dθ0 τ) * Real.sqrt (Dω1 τ) +
          ν ^ (1 / 4 : ℝ) * μ ^ (-(3 / 4 : ℝ)) *
            Real.sqrt (Eω1 τ) * Real.sqrt (Dθ0 τ) * Real.sqrt (Dθ1 τ)))
    (hbal1 : ∀ τ, 0 ≤ τ → ∃ S₁, HasDerivWithinAt Eθ1 S₁ (Ici 0) τ ∧
      S₁ + (2 : ℝ) ^ (-14 : ℤ) * Dθ1 τ ≤ thetaConvectiveConst m *
        (μ ^ (-(1 / 2 : ℝ)) * Real.sqrt (Eθ1 τ) * Real.sqrt (Dω1 τ) * Real.sqrt (Dθ0 τ) +
         (ν ^ (-(1 / 2 : ℝ)) + μ ^ (-(1 / 2 : ℝ)) + ν ^ (-(1 / 4 : ℝ)) * μ ^ (-(1 / 2 : ℝ))) *
           Real.sqrt (Eθ1 τ) * Real.sqrt (Dω1 τ) * Real.sqrt (Dθ1 τ) +
         ν ^ (-(1 / 8 : ℝ)) * μ ^ (-(1 / 3 : ℝ)) * Real.sqrt (Eω0 τ) * Dθ1 τ +
         μ ^ (-(1 / 2 : ℝ)) * Real.sqrt (Eθ0 τ) * Real.sqrt (Dθ1 τ) * Real.sqrt (Dω1 τ) +
         μ ^ (-(2 / 3 : ℝ)) * uSup τ * Dθ1 τ +
         ν ^ (1 / 4 : ℝ) * μ ^ (-(3 / 4 : ℝ)) *
           Real.sqrt (Eω1 τ) * Real.sqrt (Dθ1 τ) * Real.sqrt (Dθ0 τ) +
         (ν ^ (1 / 4 : ℝ) * μ ^ (-(3 / 4 : ℝ)) + μ ^ (-(2 / 3 : ℝ)) + ν ^ (1 / 4 : ℝ) * μ⁻¹) *
           Real.sqrt (Eω1 τ) * Dθ1 τ)) :
    Eθ0 t + Eθ1 t + (2 : ℝ) ^ (-14 : ℤ) * ∫ τ in Icc 0 t, (Dθ0 τ + Dθ1 τ) ≤
      (Eθ0 0 + Eθ1 0) +
        (((2 : ℝ) ^ 15 * (μ ^ (-(1 / 2 : ℝ)) + ν ^ (-(1 / 4 : ℝ)) * μ ^ (-(1 / 4 : ℝ))) +
            (2 : ℝ) ^ 21 * (ν ^ (1 / 4 : ℝ) * μ ^ (-(3 / 4 : ℝ)))) * Real.sqrt Mω * Mθ +
          thetaConvectiveConst m *
            (((2 : ℝ) ^ 8 * μ ^ (-(1 / 2 : ℝ)) +
                (2 : ℝ) ^ 8 *
                  (ν ^ (-(1 / 2 : ℝ)) + μ ^ (-(1 / 2 : ℝ)) +
                    ν ^ (-(1 / 4 : ℝ)) * μ ^ (-(1 / 2 : ℝ))) +
                (2 : ℝ) ^ 14 * (ν ^ (-(1 / 8 : ℝ)) * μ ^ (-(1 / 3 : ℝ))) +
                (2 : ℝ) ^ 8 * μ ^ (-(1 / 2 : ℝ)) +
                (2 : ℝ) ^ 14 * (ν ^ (1 / 4 : ℝ) * μ ^ (-(3 / 4 : ℝ))) +
                (2 : ℝ) ^ 14 *
                  (ν ^ (1 / 4 : ℝ) * μ ^ (-(3 / 4 : ℝ)) + μ ^ (-(2 / 3 : ℝ)) +
                    ν ^ (1 / 4 : ℝ) * μ⁻¹)) * Real.sqrt Mω * Mθ +
              (2 : ℝ) ^ 14 * μ ^ (-(2 / 3 : ℝ)) * uMax * Mθ)) := by
  let Cθ := thetaConvectiveConst m
  let p1 : ℝ → ℝ := fun τ ↦ (μ ^ (-(1 / 2 : ℝ)) + ν ^ (-(1 / 4 : ℝ)) * μ ^ (-(1 / 4 : ℝ))) *
    Real.sqrt (Eθ1 τ) * Real.sqrt (Dθ0 τ) * Real.sqrt (Dω1 τ)
  let p2 : ℝ → ℝ := fun τ ↦ ν ^ (1 / 4 : ℝ) * μ ^ (-(3 / 4 : ℝ)) *
    Real.sqrt (Eω1 τ) * Real.sqrt (Dθ0 τ) * Real.sqrt (Dθ1 τ)
  let B₀ : ℝ → ℝ := fun τ ↦ 128 * (p1 τ + p2 τ)
  let u1 : ℝ → ℝ := fun τ ↦
    μ ^ (-(1 / 2 : ℝ)) * Real.sqrt (Eθ1 τ) * Real.sqrt (Dω1 τ) * Real.sqrt (Dθ0 τ)
  let u2 : ℝ → ℝ := fun τ ↦
    (ν ^ (-(1 / 2 : ℝ)) + μ ^ (-(1 / 2 : ℝ)) + ν ^ (-(1 / 4 : ℝ)) * μ ^ (-(1 / 2 : ℝ))) *
      Real.sqrt (Eθ1 τ) * Real.sqrt (Dω1 τ) * Real.sqrt (Dθ1 τ)
  let u3 : ℝ → ℝ := fun τ ↦ ν ^ (-(1 / 8 : ℝ)) * μ ^ (-(1 / 3 : ℝ)) * Real.sqrt (Eω0 τ) * Dθ1 τ
  let u4 : ℝ → ℝ := fun τ ↦
    μ ^ (-(1 / 2 : ℝ)) * Real.sqrt (Eθ0 τ) * Real.sqrt (Dθ1 τ) * Real.sqrt (Dω1 τ)
  let u5 : ℝ → ℝ := fun τ ↦ μ ^ (-(2 / 3 : ℝ)) * uSup τ * Dθ1 τ
  let u6 : ℝ → ℝ := fun τ ↦ ν ^ (1 / 4 : ℝ) * μ ^ (-(3 / 4 : ℝ)) *
    Real.sqrt (Eω1 τ) * Real.sqrt (Dθ1 τ) * Real.sqrt (Dθ0 τ)
  let u7 : ℝ → ℝ := fun τ ↦
    (ν ^ (1 / 4 : ℝ) * μ ^ (-(3 / 4 : ℝ)) + μ ^ (-(2 / 3 : ℝ)) + ν ^ (1 / 4 : ℝ) * μ⁻¹) *
      Real.sqrt (Eω1 τ) * Dθ1 τ
  let B₁ : ℝ → ℝ := fun τ ↦ Cθ * (u1 τ + u2 τ + u3 τ + u4 τ + u5 τ + u6 τ + u7 τ)
  have hcp1 : ContinuousOn p1 (Ici 0) :=
    (((hEθ1_c.sqrt.const_mul _).mul hDθ0_c.sqrt).mul hDω1_c.sqrt).congr
      fun τ _ ↦ by dsimp [p1]
  have hcp2 : ContinuousOn p2 (Ici 0) :=
    (((hEω1_c.sqrt.const_mul _).mul hDθ0_c.sqrt).mul hDθ1_c.sqrt).congr
      fun τ _ ↦ by dsimp [p2]
  have hcB₀ : ContinuousOn B₀ (Ici 0) := (hcp1.add hcp2).const_mul 128
  have hcu1 : ContinuousOn u1 (Ici 0) :=
    (((hEθ1_c.sqrt.const_mul _).mul hDω1_c.sqrt).mul hDθ0_c.sqrt).congr
      fun τ _ ↦ by dsimp [u1]
  have hcu2 : ContinuousOn u2 (Ici 0) :=
    (((hEθ1_c.sqrt.const_mul _).mul hDω1_c.sqrt).mul hDθ1_c.sqrt).congr
      fun τ _ ↦ by dsimp [u2]
  have hcu3 : ContinuousOn u3 (Ici 0) :=
    ((hEω0_c.sqrt.const_mul _).mul hDθ1_c).congr fun τ _ ↦ by dsimp [u3]
  have hcu4 : ContinuousOn u4 (Ici 0) :=
    (((hEθ0_c.sqrt.const_mul _).mul hDθ1_c.sqrt).mul hDω1_c.sqrt).congr
      fun τ _ ↦ by dsimp [u4]
  have hcu5 : ContinuousOn u5 (Ici 0) :=
    ((huSup_c.const_mul _).mul hDθ1_c).congr fun τ _ ↦ by dsimp [u5]
  have hcu6 : ContinuousOn u6 (Ici 0) :=
    (((hEω1_c.sqrt.const_mul _).mul hDθ1_c.sqrt).mul hDθ0_c.sqrt).congr
      fun τ _ ↦ by dsimp [u6]
  have hcu7 : ContinuousOn u7 (Ici 0) :=
    ((hEω1_c.sqrt.const_mul _).mul hDθ1_c).congr fun τ _ ↦ by dsimp [u7]
  have hcB₁ : ContinuousOn B₁ (Ici 0) :=
    ((((((hcu1.add hcu2).add hcu3).add hcu4).add hcu5).add hcu6).add hcu7).const_mul Cθ
  have hint := integral_add_hasDerivWithinAt_le ht hDθ0_c hDθ1_c hcB₀ hcB₁ hbal0 hbal1
  have hrt4 : Real.sqrt (4 * Mω) = 2 * Real.sqrt Mω := by
    rw [Real.sqrt_mul (by norm_num),
      show Real.sqrt 4 = 2 by rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; norm_num]
  have hrt14 : Real.sqrt ((2 : ℝ) ^ 14 * Mθ) = (2 : ℝ) ^ 7 * Real.sqrt Mθ := by
    rw [Real.sqrt_mul (by positivity),
      show Real.sqrt ((2 : ℝ) ^ 14) = (2 : ℝ) ^ 7 by
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 7)]; norm_num]
  have hcs_θ0_ω1 : ∫ τ in Icc 0 t, Real.sqrt (Eθ1 τ) * Real.sqrt (Dθ0 τ) * Real.sqrt (Dω1 τ) ≤
      (2 : ℝ) ^ 8 * Real.sqrt Mω * Mθ := by
    calc ∫ τ in Icc 0 t, Real.sqrt (Eθ1 τ) * Real.sqrt (Dθ0 τ) * Real.sqrt (Dω1 τ)
        ≤ Real.sqrt Mθ * Real.sqrt ((2 : ℝ) ^ 14 * Mθ) * Real.sqrt (4 * Mω) :=
          integral_sqrt_cs_le_bound hEθ1_c hDθ0_c hDω1_c hDθ0_nn hDω1_nn hEθ1_le hIDθ0 hIDω1
      _ = Real.sqrt Mθ * ((2 : ℝ) ^ 7 * Real.sqrt Mθ) * (2 * Real.sqrt Mω) := by rw [hrt14, hrt4]
      _ = (2 : ℝ) ^ 8 * Real.sqrt Mω * (Real.sqrt Mθ * Real.sqrt Mθ) := by ring
      _ = (2 : ℝ) ^ 8 * Real.sqrt Mω * Mθ := by rw [Real.mul_self_sqrt hMθ]
  have hcs_ω1_θ01 : ∫ τ in Icc 0 t, Real.sqrt (Eω1 τ) * Real.sqrt (Dθ0 τ) * Real.sqrt (Dθ1 τ) ≤
      (2 : ℝ) ^ 14 * Real.sqrt Mω * Mθ := by
    calc ∫ τ in Icc 0 t, Real.sqrt (Eω1 τ) * Real.sqrt (Dθ0 τ) * Real.sqrt (Dθ1 τ)
        ≤ Real.sqrt Mω * Real.sqrt ((2 : ℝ) ^ 14 * Mθ) * Real.sqrt ((2 : ℝ) ^ 14 * Mθ) :=
          integral_sqrt_cs_le_bound hEω1_c hDθ0_c hDθ1_c hDθ0_nn hDθ1_nn hEω1_le hIDθ0 hIDθ1
      _ = Real.sqrt Mω * ((2 : ℝ) ^ 7 * Real.sqrt Mθ) * ((2 : ℝ) ^ 7 * Real.sqrt Mθ) := by
          rw [hrt14]
      _ = (2 : ℝ) ^ 14 * Real.sqrt Mω * (Real.sqrt Mθ * Real.sqrt Mθ) := by ring
      _ = (2 : ℝ) ^ 14 * Real.sqrt Mω * Mθ := by rw [Real.mul_self_sqrt hMθ]
  have hcs_θ1_ωθ : ∫ τ in Icc 0 t, Real.sqrt (Eθ1 τ) * Real.sqrt (Dω1 τ) * Real.sqrt (Dθ1 τ) ≤
      (2 : ℝ) ^ 8 * Real.sqrt Mω * Mθ := by
    calc ∫ τ in Icc 0 t, Real.sqrt (Eθ1 τ) * Real.sqrt (Dω1 τ) * Real.sqrt (Dθ1 τ)
        ≤ Real.sqrt Mθ * Real.sqrt (4 * Mω) * Real.sqrt ((2 : ℝ) ^ 14 * Mθ) :=
          integral_sqrt_cs_le_bound hEθ1_c hDω1_c hDθ1_c hDω1_nn hDθ1_nn hEθ1_le hIDω1 hIDθ1
      _ = Real.sqrt Mθ * (2 * Real.sqrt Mω) * ((2 : ℝ) ^ 7 * Real.sqrt Mθ) := by rw [hrt4, hrt14]
      _ = (2 : ℝ) ^ 8 * Real.sqrt Mω * (Real.sqrt Mθ * Real.sqrt Mθ) := by ring
      _ = (2 : ℝ) ^ 8 * Real.sqrt Mω * Mθ := by rw [Real.mul_self_sqrt hMθ]
  have hcs_θ0_θω : ∫ τ in Icc 0 t, Real.sqrt (Eθ0 τ) * Real.sqrt (Dθ1 τ) * Real.sqrt (Dω1 τ) ≤
      (2 : ℝ) ^ 8 * Real.sqrt Mω * Mθ := by
    calc ∫ τ in Icc 0 t, Real.sqrt (Eθ0 τ) * Real.sqrt (Dθ1 τ) * Real.sqrt (Dω1 τ)
        ≤ Real.sqrt Mθ * Real.sqrt ((2 : ℝ) ^ 14 * Mθ) * Real.sqrt (4 * Mω) :=
          integral_sqrt_cs_le_bound hEθ0_c hDθ1_c hDω1_c hDθ1_nn hDω1_nn hEθ0_le hIDθ1 hIDω1
      _ = Real.sqrt Mθ * ((2 : ℝ) ^ 7 * Real.sqrt Mθ) * (2 * Real.sqrt Mω) := by rw [hrt14, hrt4]
      _ = (2 : ℝ) ^ 8 * Real.sqrt Mω * (Real.sqrt Mθ * Real.sqrt Mθ) := by ring
      _ = (2 : ℝ) ^ 8 * Real.sqrt Mω * Mθ := by rw [Real.mul_self_sqrt hMθ]
  have hIp1 : ∫ τ in Icc 0 t, p1 τ ≤
      (2 : ℝ) ^ 8 * (μ ^ (-(1 / 2 : ℝ)) + ν ^ (-(1 / 4 : ℝ)) * μ ^ (-(1 / 4 : ℝ))) *
        Real.sqrt Mω * Mθ := by
    have heq : p1 = fun τ ↦ (μ ^ (-(1 / 2 : ℝ)) + ν ^ (-(1 / 4 : ℝ)) * μ ^ (-(1 / 4 : ℝ))) *
        (Real.sqrt (Eθ1 τ) * Real.sqrt (Dθ0 τ) * Real.sqrt (Dω1 τ)) :=
      funext fun τ ↦ by dsimp [p1]; ring
    rw [heq, integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hcs_θ0_ω1 (by positivity)).trans_eq (by ring)
  have hIp2 : ∫ τ in Icc 0 t, p2 τ ≤
      (2 : ℝ) ^ 14 * (ν ^ (1 / 4 : ℝ) * μ ^ (-(3 / 4 : ℝ))) * Real.sqrt Mω * Mθ := by
    have heq : p2 = fun τ ↦ (ν ^ (1 / 4 : ℝ) * μ ^ (-(3 / 4 : ℝ))) *
        (Real.sqrt (Eω1 τ) * Real.sqrt (Dθ0 τ) * Real.sqrt (Dθ1 τ)) :=
      funext fun τ ↦ by dsimp [p2]; ring
    rw [heq, integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hcs_ω1_θ01 (by positivity)).trans_eq (by ring)
  have hI_B₀ : ∫ τ in Icc 0 t, B₀ τ ≤
      ((2 : ℝ) ^ 15 * (μ ^ (-(1 / 2 : ℝ)) + ν ^ (-(1 / 4 : ℝ)) * μ ^ (-(1 / 4 : ℝ))) +
        (2 : ℝ) ^ 21 * (ν ^ (1 / 4 : ℝ) * μ ^ (-(3 / 4 : ℝ)))) * Real.sqrt Mω * Mθ := by
    dsimp only [B₀]
    rw [integral_const_mul, integral_add_Icc_of_continuousOn hcp1 hcp2]
    linarith
  have hIu1 : ∫ τ in Icc 0 t, u1 τ ≤ (2 : ℝ) ^ 8 * μ ^ (-(1 / 2 : ℝ)) * Real.sqrt Mω * Mθ := by
    have heq : u1 = fun τ ↦ μ ^ (-(1 / 2 : ℝ)) *
        (Real.sqrt (Eθ1 τ) * Real.sqrt (Dθ0 τ) * Real.sqrt (Dω1 τ)) :=
      funext fun τ ↦ by dsimp [u1]; ring
    rw [heq, integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hcs_θ0_ω1 (by positivity)).trans_eq (by ring)
  have hIu2 : ∫ τ in Icc 0 t, u2 τ ≤
      (2 : ℝ) ^ 8 * (ν ^ (-(1 / 2 : ℝ)) + μ ^ (-(1 / 2 : ℝ)) +
        ν ^ (-(1 / 4 : ℝ)) * μ ^ (-(1 / 2 : ℝ))) * Real.sqrt Mω * Mθ := by
    have heq : u2 = fun τ ↦
        (ν ^ (-(1 / 2 : ℝ)) + μ ^ (-(1 / 2 : ℝ)) + ν ^ (-(1 / 4 : ℝ)) * μ ^ (-(1 / 2 : ℝ))) *
          (Real.sqrt (Eθ1 τ) * Real.sqrt (Dω1 τ) * Real.sqrt (Dθ1 τ)) :=
      funext fun τ ↦ by dsimp [u2]; ring
    rw [heq, integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hcs_θ1_ωθ (by positivity)).trans_eq (by ring)
  have hIu3 : ∫ τ in Icc 0 t, u3 τ ≤
      (2 : ℝ) ^ 14 * (ν ^ (-(1 / 8 : ℝ)) * μ ^ (-(1 / 3 : ℝ))) * Real.sqrt Mω * Mθ := by
    have heq : u3 = fun τ ↦ (ν ^ (-(1 / 8 : ℝ)) * μ ^ (-(1 / 3 : ℝ))) *
        (Real.sqrt (Eω0 τ) * Dθ1 τ) := funext fun τ ↦ by dsimp [u3]; ring
    rw [heq, integral_const_mul]
    have hsub := integral_sqrt_mul_le_bound hEω0_c hDθ1_c hDθ1_nn hEω0_le hIDθ1
    exact (mul_le_mul_of_nonneg_left hsub (by positivity)).trans_eq (by ring)
  have hIu4 : ∫ τ in Icc 0 t, u4 τ ≤ (2 : ℝ) ^ 8 * μ ^ (-(1 / 2 : ℝ)) * Real.sqrt Mω * Mθ := by
    have heq : u4 = fun τ ↦ μ ^ (-(1 / 2 : ℝ)) *
        (Real.sqrt (Eθ0 τ) * Real.sqrt (Dθ1 τ) * Real.sqrt (Dω1 τ)) :=
      funext fun τ ↦ by dsimp [u4]; ring
    rw [heq, integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hcs_θ0_θω (by positivity)).trans_eq (by ring)
  have hIu5 : ∫ τ in Icc 0 t, u5 τ ≤ (2 : ℝ) ^ 14 * μ ^ (-(2 / 3 : ℝ)) * uMax * Mθ := by
    have hsub := integral_const_mul_fn_le (c := μ ^ (-(2 / 3 : ℝ)) * uMax) hcu5 hDθ1_c
      fun τ hτ ↦ by
        dsimp only [u5]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (huSup_le τ hτ) (by positivity)) (hDθ1_nn τ hτ.1)
    exact hsub.trans ((mul_le_mul_of_nonneg_left hIDθ1 (by positivity)).trans_eq (by ring))
  have hIu6 : ∫ τ in Icc 0 t, u6 τ ≤
      (2 : ℝ) ^ 14 * (ν ^ (1 / 4 : ℝ) * μ ^ (-(3 / 4 : ℝ))) * Real.sqrt Mω * Mθ := by
    have heq : u6 = fun τ ↦ (ν ^ (1 / 4 : ℝ) * μ ^ (-(3 / 4 : ℝ))) *
        (Real.sqrt (Eω1 τ) * Real.sqrt (Dθ0 τ) * Real.sqrt (Dθ1 τ)) :=
      funext fun τ ↦ by dsimp [u6]; ring
    rw [heq, integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hcs_ω1_θ01 (by positivity)).trans_eq (by ring)
  have hIu7 : ∫ τ in Icc 0 t, u7 τ ≤
      (2 : ℝ) ^ 14 * (ν ^ (1 / 4 : ℝ) * μ ^ (-(3 / 4 : ℝ)) + μ ^ (-(2 / 3 : ℝ)) +
        ν ^ (1 / 4 : ℝ) * μ⁻¹) * Real.sqrt Mω * Mθ := by
    have heq : u7 = fun τ ↦
        (ν ^ (1 / 4 : ℝ) * μ ^ (-(3 / 4 : ℝ)) + μ ^ (-(2 / 3 : ℝ)) + ν ^ (1 / 4 : ℝ) * μ⁻¹) *
          (Real.sqrt (Eω1 τ) * Dθ1 τ) := funext fun τ ↦ by dsimp [u7]; ring
    rw [heq, integral_const_mul]
    have hsub := integral_sqrt_mul_le_bound hEω1_c hDθ1_c hDθ1_nn hEω1_le hIDθ1
    exact (mul_le_mul_of_nonneg_left hsub (by positivity)).trans_eq (by ring)
  have hI_B₁_split : ∫ τ in Icc 0 t, B₁ τ = Cθ *
      ((∫ τ in Icc 0 t, u1 τ) + (∫ τ in Icc 0 t, u2 τ) + (∫ τ in Icc 0 t, u3 τ) +
        (∫ τ in Icc 0 t, u4 τ) + (∫ τ in Icc 0 t, u5 τ) + (∫ τ in Icc 0 t, u6 τ) +
        (∫ τ in Icc 0 t, u7 τ)) := by
    have h12 : ContinuousOn (fun τ ↦ u1 τ + u2 τ) (Ici 0) := hcu1.add hcu2
    have h123 : ContinuousOn (fun τ ↦ u1 τ + u2 τ + u3 τ) (Ici 0) := h12.add hcu3
    have h1234 : ContinuousOn (fun τ ↦ u1 τ + u2 τ + u3 τ + u4 τ) (Ici 0) := h123.add hcu4
    have h12345 : ContinuousOn (fun τ ↦ u1 τ + u2 τ + u3 τ + u4 τ + u5 τ) (Ici 0) :=
      h1234.add hcu5
    have h123456 : ContinuousOn (fun τ ↦ u1 τ + u2 τ + u3 τ + u4 τ + u5 τ + u6 τ) (Ici 0) :=
      h12345.add hcu6
    dsimp only [B₁]
    rw [integral_const_mul,
      integral_add_Icc_of_continuousOn h123456 hcu7,
      integral_add_Icc_of_continuousOn h12345 hcu6,
      integral_add_Icc_of_continuousOn h1234 hcu5,
      integral_add_Icc_of_continuousOn h123 hcu4,
      integral_add_Icc_of_continuousOn h12 hcu3,
      integral_add_Icc_of_continuousOn hcu1 hcu2]
  have hCθ_nn : 0 ≤ Cθ := thetaConvectiveConst_pos m |>.le
  have hB₁_le : ∫ τ in Icc 0 t, B₁ τ ≤ Cθ *
      (((2 : ℝ) ^ 8 * μ ^ (-(1 / 2 : ℝ)) +
          (2 : ℝ) ^ 8 *
            (ν ^ (-(1 / 2 : ℝ)) + μ ^ (-(1 / 2 : ℝ)) + ν ^ (-(1 / 4 : ℝ)) * μ ^ (-(1 / 2 : ℝ))) +
          (2 : ℝ) ^ 14 * (ν ^ (-(1 / 8 : ℝ)) * μ ^ (-(1 / 3 : ℝ))) +
          (2 : ℝ) ^ 8 * μ ^ (-(1 / 2 : ℝ)) +
          (2 : ℝ) ^ 14 * (ν ^ (1 / 4 : ℝ) * μ ^ (-(3 / 4 : ℝ))) +
          (2 : ℝ) ^ 14 *
            (ν ^ (1 / 4 : ℝ) * μ ^ (-(3 / 4 : ℝ)) + μ ^ (-(2 / 3 : ℝ)) +
              ν ^ (1 / 4 : ℝ) * μ⁻¹)) * Real.sqrt Mω * Mθ +
        (2 : ℝ) ^ 14 * μ ^ (-(2 / 3 : ℝ)) * uMax * Mθ) := by
    rw [hI_B₁_split]
    exact mul_le_mul_of_nonneg_left (by linarith) hCθ_nn
  dsimp only [Cθ] at hB₁_le
  exact hint.trans (add_le_add le_rfl (add_le_add hI_B₀ hB₁_le))

/-! ### 3. Domain Instantiations (`total*Energy` and `channel*Energy`) -/

private theorem zeroOmegaEnergy_nn {D : VerticalDomain} {ν : ℝ} (hν : 0 ≤ ν) (ω₀ : ℝ → ℝ) :
    0 ≤ zeroOmegaEnergy D ν ω₀ := by
  rw [zeroOmegaEnergy_def]
  positivity [yNormSq_nonneg D ω₀, yNormSq_nonneg D (fun y ↦ y * dyFun ω₀ y),
    yNormSq_nonneg D (dyFun ω₀)]

private theorem zeroThetaEnergy_nn {D : VerticalDomain} {μ : ℝ} (hμ : 0 ≤ μ) (θ₀ : ℝ → ℝ) :
    0 ≤ zeroThetaEnergy D μ θ₀ := by
  rw [zeroThetaEnergy_def]
  positivity [yNormSq_nonneg D θ₀, yNormSq_nonneg D (fun y ↦ y * dyFun θ₀ y),
    yNormSq_nonneg D (dyFun θ₀)]

private theorem zeroOmegaDissipation_nn {D : VerticalDomain} {ν : ℝ} (hν : 0 ≤ ν) (ω₀ : ℝ → ℝ) :
    0 ≤ zeroOmegaDissipation D ν ω₀ := by
  rw [zeroOmegaDissipation_def]
  positivity [yNormSq_nonneg D (dyFun ω₀), yNormSq_nonneg D (fun y ↦ y * dyyFun ω₀ y),
    yNormSq_nonneg D (dyyFun ω₀)]

private theorem zeroThetaDissipation_nn {D : VerticalDomain} {μ : ℝ} (hμ : 0 ≤ μ) (θ₀ : ℝ → ℝ) :
    0 ≤ zeroThetaDissipation D μ θ₀ := by
  rw [zeroThetaDissipation_def]
  positivity [yNormSq_nonneg D (dyFun θ₀), yNormSq_nonneg D (fun y ↦ y * dyyFun θ₀ y),
    yNormSq_nonneg D (dyyFun θ₀)]

private theorem exp_kappa_ge_one {ν μ δ₀ τ : ℝ} (hν : 0 ≤ ν) (hμ : 0 ≤ μ) (hδ₀ : 0 ≤ δ₀)
    (hτ : 0 ≤ τ) : 1 ≤ Real.exp (2 * δ₀ * kappaMin ν μ * τ) := by
  have hκ0 : 0 ≤ kappaMin ν μ := by rw [kappaMin_apply]; exact le_min hν hμ
  exact Real.one_le_exp (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hδ₀) hκ0) hτ)

private theorem energy_split_bounds {E₀ E₁ D₀ D₁ : ℝ → ℝ} {c τ M : ℝ}
    (hE₀ : 0 ≤ E₀ τ) (hE₁ : 0 ≤ E₁ τ)
    (hD₀ : ∀ s, 0 ≤ s → 0 ≤ D₀ s) (hD₁ : ∀ s, 0 ≤ s → 0 ≤ D₁ s)
    (hM : E₀ τ + E₁ τ + c * ∫ s in Icc 0 τ, (D₀ s + D₁ s) ≤ M) (hc : 0 ≤ c) :
    E₀ τ ≤ M ∧ E₁ τ ≤ M := by
  have hi : 0 ≤ c * ∫ s in Icc 0 τ, (D₀ s + D₁ s) :=
    mul_nonneg hc (integral_Icc_nonneg_of_nonneg fun s hs ↦ add_nonneg (hD₀ s hs) (hD₁ s hs))
  exact ⟨by linarith, by linarith⟩

private theorem nonzeroOmegaEnergy_sol_nn {D : VerticalDomain} {ν μ m δ₀ τ : ℝ}
    (hν : 0 < ν) (hτ : 0 ≤ τ) {u : ℝ → Torus2Pi → ℝ → ℝ × ℝ} {ω φ θ : ℝ → Torus2Pi → ℝ → ℝ}
    (hsol : IsPoiseuilleNSBSolution D ν μ m u ω φ θ) :
    0 ≤ nonzeroOmegaEnergy D ν μ m δ₀ τ (xMode (ω τ)) (xMode (φ τ)) :=
  nonzeroOmegaEnergy_nonneg hν (fun _ hk ↦ (hsol.isSingleModeEvolution hk).reg_ω τ hτ)
    (μ := μ) (m := m) (δ₀ := δ₀) (t := τ) (φk := xMode (φ τ))

private theorem nonzeroThetaEnergy_sol_nn {D : VerticalDomain} {ν μ m δ₀ τ : ℝ}
    (hμ : 0 < μ) (hτ : 0 ≤ τ) {u : ℝ → Torus2Pi → ℝ → ℝ × ℝ} {ω φ θ : ℝ → Torus2Pi → ℝ → ℝ}
    (hsol : IsPoiseuilleNSBSolution D ν μ m u ω φ θ) :
    0 ≤ nonzeroThetaEnergy D ν μ m δ₀ τ (xMode (θ τ)) :=
  nonzeroThetaEnergy_nonneg hμ (fun _ hk ↦ (hsol.isSingleModeEvolution hk).reg_θ τ hτ)
    (ν := ν) (m := m) (δ₀ := δ₀) (t := τ)

theorem totalOmegaEnergy_bootstrap_step_le {D : VerticalDomain} {ν μ m δ₀ Mω Mθ uMax t : ℝ}
    (hν : 0 < ν) (hμ : 0 < μ) (hν1 : ν ≤ 1) (hμ1 : μ ≤ 1) (hm : 1 / 2 < m)
    (hδ₀ : 0 ≤ δ₀) (hδ_le : δ₀ ≤ (2 : ℝ) ^ (-16 : ℤ)) (ht : 0 ≤ t)
    (hMω : 0 ≤ Mω) (huMax : 0 ≤ uMax)
    {u : ℝ → Torus2Pi → ℝ → ℝ × ℝ} {ω φ θ : ℝ → Torus2Pi → ℝ → ℝ}
    (hsol : IsPoiseuilleNSBSolution D ν μ m u ω φ θ)
    (hEω : ∀ τ ∈ Icc 0 t,
      totalOmegaEnergy D ν μ m δ₀ (fun s ↦ zeroModeReal (ω s))
        (fun s ↦ xMode (ω s)) (fun s ↦ xMode (φ s)) τ ≤ Mω)
    (hEθ : totalThetaEnergy D ν μ m δ₀ (fun s ↦ zeroModeReal (θ s)) (fun s ↦ xMode (θ s)) t ≤ Mθ)
    (huSup : ∀ τ ∈ Icc 0 t, ySupNorm D (zeroModeReal fun x y ↦ (u τ x y).1) ≤ uMax) :
    totalOmegaEnergy D ν μ m δ₀ (fun s ↦ zeroModeReal (ω s))
        (fun s ↦ xMode (ω s)) (fun s ↦ xMode (φ s)) t ≤
      totalOmegaEnergy D ν μ m δ₀ (fun s ↦ zeroModeReal (ω s))
        (fun s ↦ xMode (ω s)) (fun s ↦ xMode (φ s)) 0 +
        ((512 + 12 * omegaConvectiveConst m) * ν ^ (-(3 / 4 : ℝ)) * Real.sqrt Mω * Mω +
          4 * omegaConvectiveConst m * ν ^ (-(3 / 4 : ℝ)) * uMax * Mω +
          (2 : ℝ) ^ 14 * omegaConvectiveConst m *
            (ν ^ (-(1 / 2 : ℝ)) * μ ^ (-(5 / 6 : ℝ)) + ν⁻¹ * μ ^ (-(1 / 2 : ℝ))) * Mθ) := by
  let Eω0 : ℝ → ℝ := fun s ↦ zeroOmegaEnergy D ν (zeroModeReal (ω s))
  let Dω0 : ℝ → ℝ := fun τ ↦ zeroOmegaDissipation D ν (zeroModeReal (ω τ))
  let Eω1 : ℝ → ℝ := fun s ↦ nonzeroOmegaEnergy D ν μ m δ₀ s (xMode (ω s)) (xMode (φ s))
  let Dω1 : ℝ → ℝ := fun τ ↦ nonzeroOmegaDissipation D ν μ m δ₀ τ (xMode (ω τ)) (xMode (φ τ))
  let Dθ0 : ℝ → ℝ := fun τ ↦ zeroThetaDissipation D μ (zeroModeReal (θ τ))
  let Dθ1 : ℝ → ℝ := fun τ ↦ nonzeroThetaDissipation D ν μ m δ₀ τ (xMode (θ τ))
  have hEω0_c : ContinuousOn Eω0 (Ici 0) :=
    continuousOn_of_exists_hasDerivWithinAt_Ici fun τ hτ ↦
      let ⟨S, hd, _⟩ := prop2_1_omega hsol hν hμ.le hm hδ₀ hτ; ⟨S, hd⟩
  have hEω1_c : ContinuousOn Eω1 (Ici 0) :=
    continuousOn_of_exists_hasDerivWithinAt_Ici fun τ hτ ↦
      let ⟨S, hd, _⟩ := nonzeroOmegaEnergy_2_16 hsol hν hμ hν1 hμ1 hm hδ₀ hδ_le hτ; ⟨S, hd⟩
  have hDω0_c : ContinuousOn Dω0 (Ici 0) := hsol.continuousOn_zeroOmegaDissipation
  have hDω1_c : ContinuousOn Dω1 (Ici 0) := continuousOn_nonzeroOmegaDissipation hsol
  have hDθ0_c : ContinuousOn Dθ0 (Ici 0) := hsol.continuousOn_zeroThetaDissipation
  have hDθ1_c : ContinuousOn Dθ1 (Ici 0) := continuousOn_nonzeroThetaDissipation hsol
  have hDω0_nn : ∀ τ, 0 ≤ τ → 0 ≤ Dω0 τ := fun _ _ ↦ zeroOmegaDissipation_nn hν.le _
  have hDω1_nn : ∀ τ, 0 ≤ τ → 0 ≤ Dω1 τ := fun _ _ ↦ nonzeroOmegaDissipation_nonneg hν.le _ _
  have hDθ0_nn : ∀ τ, 0 ≤ τ → 0 ≤ Dθ0 τ := fun _ _ ↦ zeroThetaDissipation_nn hμ.le _
  have hDθ1_nn : ∀ τ, 0 ≤ τ → 0 ≤ Dθ1 τ := fun _ _ ↦ nonzeroThetaDissipation_nonneg hμ.le _
  have hEω_bd : ∀ τ ∈ Icc 0 t, Eω0 τ ≤ Mω ∧ Eω1 τ ≤ Mω := fun τ hτ ↦
    energy_split_bounds (zeroOmegaEnergy_nn hν.le _)
      (nonzeroOmegaEnergy_sol_nn hν hτ.1 hsol) hDω0_nn hDω1_nn
      (by have hM := hEω τ hτ; rw [totalOmegaEnergy_def] at hM; exact hM) (by norm_num)
  obtain ⟨hIDω0, hIDω1⟩ := dissipation_integrals_le_of_energy (E₀ := Eω0) (E₁ := Eω1)
    (c := 1 / 4) (M := Mω) (by norm_num) (zeroOmegaEnergy_nn hν.le _)
    (nonzeroOmegaEnergy_sol_nn hν ht hsol) hDω0_c hDω1_c hDω0_nn hDω1_nn (by
      have hM := hEω t ⟨ht, le_rfl⟩; rw [totalOmegaEnergy_def] at hM; exact hM)
  have h4 : (1 / 4 : ℝ)⁻¹ = 4 := by norm_num
  have hIDω0' : ∫ τ in Icc 0 t, Dω0 τ ≤ 4 * Mω := by rw [h4] at hIDω0; exact hIDω0
  have hIDω1' : ∫ τ in Icc 0 t, Dω1 τ ≤ 4 * Mω := by rw [h4] at hIDω1; exact hIDω1
  obtain ⟨_, hIDθ1⟩ := dissipation_integrals_le_of_energy
    (E₀ := fun s ↦ zeroThetaEnergy D μ (zeroModeReal (θ s)))
    (E₁ := fun s ↦ nonzeroThetaEnergy D ν μ m δ₀ s (xMode (θ s)))
    (c := (2 : ℝ) ^ (-14 : ℤ)) (M := Mθ)
    (by norm_num) (zeroThetaEnergy_nn hμ.le _) (nonzeroThetaEnergy_sol_nn hμ ht hsol)
    hDθ0_c hDθ1_c hDθ0_nn hDθ1_nn (by rw [totalThetaEnergy_def] at hEθ; exact hEθ)
  have hIDθ1' : ∫ τ in Icc 0 t, Dθ1 τ ≤ (2 : ℝ) ^ 14 * Mθ := by
    have h2 : ((2 : ℝ) ^ (-14 : ℤ))⁻¹ = (2 : ℝ) ^ 14 := by norm_num
    rwa [h2] at hIDθ1
  have hstep := abstract_omega_energy_step hν hν1 hμ ht hMω huMax hEω0_c hEω1_c hDω0_c hDω1_c
    hDθ1_c hsol.continuousOn_sup_u01 hDω0_nn hDω1_nn (fun τ hτ ↦ (hEω_bd τ hτ).1)
    (fun τ hτ ↦ (hEω_bd τ hτ).2) huSup hIDω0' hIDω1' hIDθ1'
    (fun τ hτ ↦ by
      obtain ⟨S₀, hd, hb⟩ := prop2_1_omega hsol hν hμ.le hm hδ₀ hτ
      exact ⟨S₀, hd, by linarith [hDω0_nn τ hτ]⟩)
    (fun τ hτ ↦ nonzeroOmegaEnergy_2_16 hsol hν hμ hν1 hμ1 hm hδ₀ hδ_le hτ)
  dsimp only [Eω0, Eω1, Dω0, Dω1] at hstep
  rw [totalOmegaEnergy_def, totalOmegaEnergy_def]
  simp only [integral_Icc_zero_self, mul_zero, add_zero] at hstep ⊢
  exact hstep

theorem totalThetaEnergy_bootstrap_step_le {D : VerticalDomain} {ν μ m δ₀ Mω Mθ uMax t : ℝ}
    (hν : 0 < ν) (hμ : 0 < μ) (hν1 : ν ≤ 1) (hμ1 : μ ≤ 1) (hm : 1 / 2 < m)
    (hδ₀ : 0 ≤ δ₀) (hδ_le : δ₀ ≤ (2 : ℝ) ^ (-16 : ℤ)) (ht : 0 ≤ t)
    (hMθ : 0 ≤ Mθ) (huMax : 0 ≤ uMax)
    {u : ℝ → Torus2Pi → ℝ → ℝ × ℝ} {ω φ θ : ℝ → Torus2Pi → ℝ → ℝ}
    (hsol : IsPoiseuilleNSBSolution D ν μ m u ω φ θ)
    (hEω : ∀ τ ∈ Icc 0 t,
      totalOmegaEnergy D ν μ m δ₀ (fun s ↦ zeroModeReal (ω s))
        (fun s ↦ xMode (ω s)) (fun s ↦ xMode (φ s)) τ ≤ Mω)
    (hEθ : ∀ τ ∈ Icc 0 t,
      totalThetaEnergy D ν μ m δ₀ (fun s ↦ zeroModeReal (θ s)) (fun s ↦ xMode (θ s)) τ ≤ Mθ)
    (huSup : ∀ τ ∈ Icc 0 t, ySupNorm D (zeroModeReal fun x y ↦ (u τ x y).1) ≤ uMax) :
    totalThetaEnergy D ν μ m δ₀ (fun s ↦ zeroModeReal (θ s)) (fun s ↦ xMode (θ s)) t ≤
      totalThetaEnergy D ν μ m δ₀ (fun s ↦ zeroModeReal (θ s)) (fun s ↦ xMode (θ s)) 0 +
        (((2 : ℝ) ^ 15 * (μ ^ (-(1 / 2 : ℝ)) + ν ^ (-(1 / 4 : ℝ)) * μ ^ (-(1 / 4 : ℝ))) +
            (2 : ℝ) ^ 21 * (ν ^ (1 / 4 : ℝ) * μ ^ (-(3 / 4 : ℝ)))) * Real.sqrt Mω * Mθ +
          thetaConvectiveConst m *
            (((2 : ℝ) ^ 8 * μ ^ (-(1 / 2 : ℝ)) +
                (2 : ℝ) ^ 8 *
                  (ν ^ (-(1 / 2 : ℝ)) + μ ^ (-(1 / 2 : ℝ)) +
                    ν ^ (-(1 / 4 : ℝ)) * μ ^ (-(1 / 2 : ℝ))) +
                (2 : ℝ) ^ 14 * (ν ^ (-(1 / 8 : ℝ)) * μ ^ (-(1 / 3 : ℝ))) +
                (2 : ℝ) ^ 8 * μ ^ (-(1 / 2 : ℝ)) +
                (2 : ℝ) ^ 14 * (ν ^ (1 / 4 : ℝ) * μ ^ (-(3 / 4 : ℝ))) +
                (2 : ℝ) ^ 14 *
                  (ν ^ (1 / 4 : ℝ) * μ ^ (-(3 / 4 : ℝ)) + μ ^ (-(2 / 3 : ℝ)) +
                    ν ^ (1 / 4 : ℝ) * μ⁻¹)) * Real.sqrt Mω * Mθ +
              (2 : ℝ) ^ 14 * μ ^ (-(2 / 3 : ℝ)) * uMax * Mθ)) := by
  let Eθ0 : ℝ → ℝ := fun s ↦ zeroThetaEnergy D μ (zeroModeReal (θ s))
  let Dθ0 : ℝ → ℝ := fun τ ↦ zeroThetaDissipation D μ (zeroModeReal (θ τ))
  let Eθ1 : ℝ → ℝ := fun s ↦ nonzeroThetaEnergy D ν μ m δ₀ s (xMode (θ s))
  let Dθ1 : ℝ → ℝ := fun τ ↦ nonzeroThetaDissipation D ν μ m δ₀ τ (xMode (θ τ))
  let Eω0 : ℝ → ℝ := fun s ↦ zeroOmegaEnergy D ν (zeroModeReal (ω s))
  let Dω0 : ℝ → ℝ := fun τ ↦ zeroOmegaDissipation D ν (zeroModeReal (ω τ))
  let Eω1 : ℝ → ℝ := fun s ↦ nonzeroOmegaEnergy D ν μ m δ₀ s (xMode (ω s)) (xMode (φ s))
  let Dω1 : ℝ → ℝ := fun τ ↦ nonzeroOmegaDissipation D ν μ m δ₀ τ (xMode (ω τ)) (xMode (φ τ))
  have hEθ0_c : ContinuousOn Eθ0 (Ici 0) :=
    continuousOn_of_exists_hasDerivWithinAt_Ici fun τ hτ ↦
      let ⟨S, hd, _⟩ := prop2_1_theta hsol hν hμ hm hδ₀ hτ; ⟨S, hd⟩
  have hEθ1_c : ContinuousOn Eθ1 (Ici 0) :=
    continuousOn_of_exists_hasDerivWithinAt_Ici fun τ hτ ↦
      let ⟨S, hd, _⟩ := nonzeroThetaEnergy_2_17 hsol hν hμ hν1 hμ1 hm hδ₀ hδ_le hτ; ⟨S, hd⟩
  have hEω0_c : ContinuousOn Eω0 (Ici 0) :=
    continuousOn_of_exists_hasDerivWithinAt_Ici fun τ hτ ↦
      let ⟨S, hd, _⟩ := prop2_1_omega hsol hν hμ.le hm hδ₀ hτ; ⟨S, hd⟩
  have hEω1_c : ContinuousOn Eω1 (Ici 0) :=
    continuousOn_of_exists_hasDerivWithinAt_Ici fun τ hτ ↦
      let ⟨S, hd, _⟩ := nonzeroOmegaEnergy_2_16 hsol hν hμ hν1 hμ1 hm hδ₀ hδ_le hτ; ⟨S, hd⟩
  have hDθ0_c : ContinuousOn Dθ0 (Ici 0) := hsol.continuousOn_zeroThetaDissipation
  have hDθ1_c : ContinuousOn Dθ1 (Ici 0) := continuousOn_nonzeroThetaDissipation hsol
  have hDω0_c : ContinuousOn Dω0 (Ici 0) := hsol.continuousOn_zeroOmegaDissipation
  have hDω1_c : ContinuousOn Dω1 (Ici 0) := continuousOn_nonzeroOmegaDissipation hsol
  have hDθ0_nn : ∀ τ, 0 ≤ τ → 0 ≤ Dθ0 τ := fun _ _ ↦ zeroThetaDissipation_nn hμ.le _
  have hDθ1_nn : ∀ τ, 0 ≤ τ → 0 ≤ Dθ1 τ := fun _ _ ↦ nonzeroThetaDissipation_nonneg hμ.le _
  have hDω0_nn : ∀ τ, 0 ≤ τ → 0 ≤ Dω0 τ := fun _ _ ↦ zeroOmegaDissipation_nn hν.le _
  have hDω1_nn : ∀ τ, 0 ≤ τ → 0 ≤ Dω1 τ := fun _ _ ↦ nonzeroOmegaDissipation_nonneg hν.le _ _
  have hEθ_bd : ∀ τ ∈ Icc 0 t, Eθ0 τ ≤ Mθ ∧ Eθ1 τ ≤ Mθ := fun τ hτ ↦
    energy_split_bounds (zeroThetaEnergy_nn hμ.le _)
      (nonzeroThetaEnergy_sol_nn hμ hτ.1 hsol) hDθ0_nn hDθ1_nn
      (by have hM := hEθ τ hτ; rw [totalThetaEnergy_def] at hM; exact hM) (by positivity)
  have hEω_bd : ∀ τ ∈ Icc 0 t, Eω0 τ ≤ Mω ∧ Eω1 τ ≤ Mω := fun τ hτ ↦
    energy_split_bounds (zeroOmegaEnergy_nn hν.le _)
      (nonzeroOmegaEnergy_sol_nn hν hτ.1 hsol) hDω0_nn hDω1_nn
      (by have hM := hEω τ hτ; rw [totalOmegaEnergy_def] at hM; exact hM) (by norm_num)
  obtain ⟨hIDθ0, hIDθ1⟩ := dissipation_integrals_le_of_energy (E₀ := Eθ0) (E₁ := Eθ1)
    (c := (2 : ℝ) ^ (-14 : ℤ)) (M := Mθ)
    (by norm_num) (zeroThetaEnergy_nn hμ.le _) (nonzeroThetaEnergy_sol_nn hμ ht hsol)
    hDθ0_c hDθ1_c hDθ0_nn hDθ1_nn (by
      have hM := hEθ t ⟨ht, le_rfl⟩; rw [totalThetaEnergy_def] at hM; exact hM)
  have h214 : ((2 : ℝ) ^ (-14 : ℤ))⁻¹ = (2 : ℝ) ^ 14 := by norm_num
  rw [h214] at hIDθ0 hIDθ1
  obtain ⟨_, hIDω1⟩ := dissipation_integrals_le_of_energy (E₀ := Eω0) (E₁ := Eω1)
    (c := 1 / 4) (M := Mω) (by norm_num)
    (zeroOmegaEnergy_nn hν.le _) (nonzeroOmegaEnergy_sol_nn hν ht hsol)
    hDω0_c hDω1_c hDω0_nn hDω1_nn (by
      have hM := hEω t ⟨ht, le_rfl⟩; rw [totalOmegaEnergy_def] at hM; exact hM)
  have hIDω1' : ∫ τ in Icc 0 t, Dω1 τ ≤ 4 * Mω := by
    rw [show (1 / 4 : ℝ)⁻¹ = 4 by norm_num] at hIDω1; exact hIDω1
  have hstep := abstract_theta_energy_step hν hμ ht hMθ huMax hEθ0_c hEθ1_c hDθ0_c hDθ1_c
    hEω0_c hEω1_c hDω1_c hsol.continuousOn_sup_u01 hDθ0_nn hDθ1_nn hDω1_nn
    (fun τ hτ ↦ (hEθ_bd τ hτ).1) (fun τ hτ ↦ (hEθ_bd τ hτ).2)
    (fun τ hτ ↦ (hEω_bd τ hτ).1) (fun τ hτ ↦ (hEω_bd τ hτ).2) huSup hIDθ0 hIDθ1 hIDω1'
    (fun τ hτ ↦ by
      obtain ⟨S₀, hd, hb⟩ := prop2_1_theta hsol hν hμ hm hδ₀ hτ
      have hc : (2 : ℝ) ^ (-14 : ℤ) ≤ 1 / 2 := by norm_num
      exact ⟨S₀, hd, by linarith [mul_le_mul_of_nonneg_right hc (hDθ0_nn τ hτ)]⟩)
    (fun τ hτ ↦ nonzeroThetaEnergy_2_17 hsol hν hμ hν1 hμ1 hm hδ₀ hδ_le hτ)
  dsimp only [Eθ0, Eθ1, Dθ0, Dθ1] at hstep
  rw [totalThetaEnergy_def, totalThetaEnergy_def]
  simp only [integral_Icc_zero_self, mul_zero, add_zero] at hstep ⊢
  exact hstep

theorem channelOmegaEnergy_bootstrap_step_le {ν μ m δ₀ Mω Mθ uMax t : ℝ}
    (hν : 0 < ν) (hμ : 0 < μ) (hν1 : ν ≤ 1) (hμ1 : μ ≤ 1) (hm : 1 / 2 < m)
    (hδ₀ : 0 ≤ δ₀) (hδ_le : δ₀ ≤ (2 : ℝ) ^ (-16 : ℤ)) (ht : 0 ≤ t)
    (hMω : 0 ≤ Mω) (huMax : 0 ≤ uMax)
    {u : ℝ → Torus2Pi → ℝ → ℝ × ℝ} {ω φ θ : ℝ → Torus2Pi → ℝ → ℝ}
    (hsol : IsPoiseuilleNSBSolution .channel ν μ m u ω φ θ)
    (hEω : ∀ τ ∈ Icc 0 t,
      channelOmegaEnergy ν μ m δ₀ (fun s ↦ zeroModeReal (ω s))
        (fun s ↦ xMode (ω s)) (fun s ↦ xMode (φ s)) τ ≤ Mω)
    (hEθ : channelThetaEnergySharp ν μ m δ₀ (fun s ↦ zeroModeReal (θ s))
      (fun s ↦ xMode (θ s)) t ≤ Mθ)
    (huSup : ∀ τ ∈ Icc 0 t, ySupNorm .channel (zeroModeReal fun x y ↦ (u τ x y).1) ≤ uMax) :
    channelOmegaEnergy ν μ m δ₀ (fun s ↦ zeroModeReal (ω s))
        (fun s ↦ xMode (ω s)) (fun s ↦ xMode (φ s)) t ≤
      channelOmegaEnergy ν μ m δ₀ (fun s ↦ zeroModeReal (ω s))
        (fun s ↦ xMode (ω s)) (fun s ↦ xMode (φ s)) 0 +
        ((512 + 12 * omegaConvectiveConst m) * ν ^ (-(3 / 4 : ℝ)) * Real.sqrt Mω * Mω +
          4 * omegaConvectiveConst m * ν ^ (-(3 / 4 : ℝ)) * uMax * Mω +
          (2 : ℝ) ^ 14 * omegaConvectiveConst m *
            (ν ^ (-(1 / 2 : ℝ)) * μ ^ (-(5 / 6 : ℝ)) + ν⁻¹ * μ ^ (-(1 / 2 : ℝ))) * Mθ) := by
  let w : ℝ → ℝ := fun τ ↦ Real.exp (2 * δ₀ * kappaMin ν μ * τ)
  let Eω0 : ℝ → ℝ := fun s ↦ w s * zeroOmegaEnergy .channel ν (zeroModeReal (ω s))
  let Dω0 : ℝ → ℝ := fun τ ↦ w τ * zeroOmegaDissipation .channel ν (zeroModeReal (ω τ))
  let Eω1 : ℝ → ℝ := fun s ↦ nonzeroOmegaEnergy .channel ν μ m δ₀ s (xMode (ω s)) (xMode (φ s))
  let Dω1 : ℝ → ℝ := fun τ ↦
    nonzeroOmegaDissipation .channel ν μ m δ₀ τ (xMode (ω τ)) (xMode (φ τ))
  let Dθ0 : ℝ → ℝ := fun τ ↦ w τ * zeroThetaDissipation .channel μ (zeroModeReal (θ τ))
  let Dθ1 : ℝ → ℝ := fun τ ↦ nonzeroThetaDissipation .channel ν μ m δ₀ τ (xMode (θ τ))
  have hw_c : ContinuousOn w (Ici 0) :=
    (by fun_prop : Continuous fun τ : ℝ ↦ Real.exp (2 * δ₀ * kappaMin ν μ * τ)).continuousOn
  have hw_ge : ∀ τ, 0 ≤ τ → 1 ≤ w τ := fun τ hτ ↦ exp_kappa_ge_one hν.le hμ.le hδ₀ hτ
  have hw_nn : ∀ τ, 0 ≤ w τ := fun τ ↦ (Real.exp_pos _).le
  have hδ16 : δ₀ ≤ 1 / 6 := hδ_le.trans (by norm_num)
  have hκ4 : kappaMin ν μ ≤ 4 := kappaMin_le_four hν1
  have hEω0_c : ContinuousOn Eω0 (Ici 0) :=
    continuousOn_of_exists_hasDerivWithinAt_Ici fun τ hτ ↦
      let ⟨S, hd, _⟩ := prop2_3_omega hsol hν hμ.le hm hδ₀ hδ16 hκ4 hτ; ⟨S, hd⟩
  have hEω1_c : ContinuousOn Eω1 (Ici 0) :=
    continuousOn_of_exists_hasDerivWithinAt_Ici fun τ hτ ↦
      let ⟨S, hd, _⟩ := nonzeroOmegaEnergy_2_16 hsol hν hμ hν1 hμ1 hm hδ₀ hδ_le hτ; ⟨S, hd⟩
  have hDω0_c : ContinuousOn Dω0 (Ici 0) := hw_c.mul hsol.continuousOn_zeroOmegaDissipation
  have hDω1_c : ContinuousOn Dω1 (Ici 0) := continuousOn_nonzeroOmegaDissipation hsol
  have hDθ0_c : ContinuousOn Dθ0 (Ici 0) := hw_c.mul hsol.continuousOn_zeroThetaDissipation
  have hDθ1_c : ContinuousOn Dθ1 (Ici 0) := continuousOn_nonzeroThetaDissipation hsol
  have hDω0_nn : ∀ τ, 0 ≤ τ → 0 ≤ Dω0 τ := fun τ _ ↦
    mul_nonneg (hw_nn τ) (zeroOmegaDissipation_nn hν.le _)
  have hDω1_nn : ∀ τ, 0 ≤ τ → 0 ≤ Dω1 τ := fun _ _ ↦ nonzeroOmegaDissipation_nonneg hν.le _ _
  have hDθ0_nn : ∀ τ, 0 ≤ τ → 0 ≤ Dθ0 τ := fun τ _ ↦
    mul_nonneg (hw_nn τ) (zeroThetaDissipation_nn hμ.le _)
  have hDθ1_nn : ∀ τ, 0 ≤ τ → 0 ≤ Dθ1 τ := fun _ _ ↦ nonzeroThetaDissipation_nonneg hμ.le _
  have hEω_bd : ∀ τ ∈ Icc 0 t, Eω0 τ ≤ Mω ∧ Eω1 τ ≤ Mω := fun τ hτ ↦
    energy_split_bounds (mul_nonneg (hw_nn τ) (zeroOmegaEnergy_nn hν.le _))
      (nonzeroOmegaEnergy_sol_nn hν hτ.1 hsol) hDω0_nn hDω1_nn
      (by have hM := hEω τ hτ; rw [channelOmegaEnergy_def] at hM; exact hM) (by norm_num)
  obtain ⟨hIDω0, hIDω1⟩ := dissipation_integrals_le_of_energy (E₀ := Eω0) (E₁ := Eω1)
    (c := 1 / 4) (M := Mω) (by norm_num) (mul_nonneg (hw_nn t) (zeroOmegaEnergy_nn hν.le _))
    (nonzeroOmegaEnergy_sol_nn hν ht hsol) hDω0_c hDω1_c hDω0_nn hDω1_nn (by
      have hM := hEω t ⟨ht, le_rfl⟩; rw [channelOmegaEnergy_def] at hM; exact hM)
  have h4 : (1 / 4 : ℝ)⁻¹ = 4 := by norm_num
  have hIDω0' : ∫ τ in Icc 0 t, Dω0 τ ≤ 4 * Mω := by rw [h4] at hIDω0; exact hIDω0
  have hIDω1' : ∫ τ in Icc 0 t, Dω1 τ ≤ 4 * Mω := by rw [h4] at hIDω1; exact hIDω1
  obtain ⟨_, hIDθ1⟩ := dissipation_integrals_le_of_energy
    (E₀ := fun s ↦ w s * zeroThetaEnergy .channel μ (zeroModeReal (θ s)))
    (E₁ := fun s ↦ nonzeroThetaEnergy .channel ν μ m δ₀ s (xMode (θ s)))
    (c := (2 : ℝ) ^ (-14 : ℤ)) (M := Mθ)
    (by norm_num) (mul_nonneg (hw_nn t) (zeroThetaEnergy_nn hμ.le _))
    (nonzeroThetaEnergy_sol_nn hμ ht hsol)
    hDθ0_c hDθ1_c hDθ0_nn hDθ1_nn (by rw [channelThetaEnergySharp_def] at hEθ; exact hEθ)
  have hIDθ1' : ∫ τ in Icc 0 t, Dθ1 τ ≤ (2 : ℝ) ^ 14 * Mθ := by
    have h2 : ((2 : ℝ) ^ (-14 : ℤ))⁻¹ = (2 : ℝ) ^ 14 := by norm_num
    rwa [h2] at hIDθ1
  have hstep := abstract_omega_energy_step hν hν1 hμ ht hMω huMax hEω0_c hEω1_c hDω0_c hDω1_c
    hDθ1_c hsol.continuousOn_sup_u01 hDω0_nn hDω1_nn (fun τ hτ ↦ (hEω_bd τ hτ).1)
    (fun τ hτ ↦ (hEω_bd τ hτ).2) huSup hIDω0' hIDω1' hIDθ1'
    (fun τ hτ ↦ by
      obtain ⟨S₀, hd, hb⟩ := prop2_3_omega hsol hν hμ.le hm hδ₀ hδ16 hκ4 hτ
      have hc : (1 / 4 : ℝ) ≤ 1 / 3 := by norm_num
      exact ⟨S₀, hd, by linarith [mul_le_mul_of_nonneg_right hc (hDω0_nn τ hτ)]⟩)
    (fun τ hτ ↦ by
      obtain ⟨S₁, hd, hb⟩ := nonzeroOmegaEnergy_2_16 hsol hν hμ hν1 hμ1 hm hδ₀ hδ_le hτ
      have h0_le : zeroOmegaEnergy .channel ν (zeroModeReal (ω τ)) ≤ Eω0 τ :=
        le_mul_of_one_le_left (zeroOmegaEnergy_nn hν.le _) (hw_ge τ hτ)
      have hD_le : zeroOmegaDissipation .channel ν (zeroModeReal (ω τ)) ≤ Dω0 τ :=
        le_mul_of_one_le_left (zeroOmegaDissipation_nn hν.le _) (hw_ge τ hτ)
      have hD1 := nonzeroOmegaDissipation_nonneg (D := .channel) (ν := ν) (μ := μ) (m := m)
        (δ₀ := δ₀) (t := τ) hν.le (xMode (ω τ)) (xMode (φ τ))
      have hCω := omegaConvectiveConst_pos m |>.le
      exact ⟨S₁, hd, hb.trans (by gcongr)⟩)
  dsimp only [Eω0, Eω1, Dω0, Dω1, w] at hstep
  rw [channelOmegaEnergy_def, channelOmegaEnergy_def]
  simp only [integral_Icc_zero_self, mul_zero, Real.exp_zero, one_mul, add_zero] at hstep ⊢
  exact hstep

theorem channelThetaEnergySharp_bootstrap_step_le {ν μ m δ₀ Mω Mθ uMax t : ℝ}
    (hν : 0 < ν) (hμ : 0 < μ) (hν1 : ν ≤ 1) (hμ1 : μ ≤ 1) (hm : 1 / 2 < m)
    (hδ₀ : 0 ≤ δ₀) (hδ_le : δ₀ ≤ (2 : ℝ) ^ (-16 : ℤ)) (ht : 0 ≤ t)
    (hMθ : 0 ≤ Mθ) (huMax : 0 ≤ uMax)
    {u : ℝ → Torus2Pi → ℝ → ℝ × ℝ} {ω φ θ : ℝ → Torus2Pi → ℝ → ℝ}
    (hsol : IsPoiseuilleNSBSolution .channel ν μ m u ω φ θ)
    (hEω : ∀ τ ∈ Icc 0 t,
      channelOmegaEnergy ν μ m δ₀ (fun s ↦ zeroModeReal (ω s))
        (fun s ↦ xMode (ω s)) (fun s ↦ xMode (φ s)) τ ≤ Mω)
    (hEθ : ∀ τ ∈ Icc 0 t,
      channelThetaEnergySharp ν μ m δ₀ (fun s ↦ zeroModeReal (θ s))
        (fun s ↦ xMode (θ s)) τ ≤ Mθ)
    (huSup : ∀ τ ∈ Icc 0 t, ySupNorm .channel (zeroModeReal fun x y ↦ (u τ x y).1) ≤ uMax) :
    channelThetaEnergySharp ν μ m δ₀ (fun s ↦ zeroModeReal (θ s)) (fun s ↦ xMode (θ s)) t ≤
      channelThetaEnergySharp ν μ m δ₀ (fun s ↦ zeroModeReal (θ s)) (fun s ↦ xMode (θ s)) 0 +
        (((2 : ℝ) ^ 15 * (μ ^ (-(1 / 2 : ℝ)) + ν ^ (-(1 / 4 : ℝ)) * μ ^ (-(1 / 4 : ℝ))) +
            (2 : ℝ) ^ 21 * (ν ^ (1 / 4 : ℝ) * μ ^ (-(3 / 4 : ℝ)))) * Real.sqrt Mω * Mθ +
          thetaConvectiveConst m *
            (((2 : ℝ) ^ 8 * μ ^ (-(1 / 2 : ℝ)) +
                (2 : ℝ) ^ 8 *
                  (ν ^ (-(1 / 2 : ℝ)) + μ ^ (-(1 / 2 : ℝ)) +
                    ν ^ (-(1 / 4 : ℝ)) * μ ^ (-(1 / 2 : ℝ))) +
                (2 : ℝ) ^ 14 * (ν ^ (-(1 / 8 : ℝ)) * μ ^ (-(1 / 3 : ℝ))) +
                (2 : ℝ) ^ 8 * μ ^ (-(1 / 2 : ℝ)) +
                (2 : ℝ) ^ 14 * (ν ^ (1 / 4 : ℝ) * μ ^ (-(3 / 4 : ℝ))) +
                (2 : ℝ) ^ 14 *
                  (ν ^ (1 / 4 : ℝ) * μ ^ (-(3 / 4 : ℝ)) + μ ^ (-(2 / 3 : ℝ)) +
                    ν ^ (1 / 4 : ℝ) * μ⁻¹)) * Real.sqrt Mω * Mθ +
              (2 : ℝ) ^ 14 * μ ^ (-(2 / 3 : ℝ)) * uMax * Mθ)) := by
  let w : ℝ → ℝ := fun τ ↦ Real.exp (2 * δ₀ * kappaMin ν μ * τ)
  let Eθ0 : ℝ → ℝ := fun s ↦ w s * zeroThetaEnergy .channel μ (zeroModeReal (θ s))
  let Dθ0 : ℝ → ℝ := fun τ ↦ w τ * zeroThetaDissipation .channel μ (zeroModeReal (θ τ))
  let Eθ1 : ℝ → ℝ := fun s ↦ nonzeroThetaEnergy .channel ν μ m δ₀ s (xMode (θ s))
  let Dθ1 : ℝ → ℝ := fun τ ↦ nonzeroThetaDissipation .channel ν μ m δ₀ τ (xMode (θ τ))
  let Eω0 : ℝ → ℝ := fun s ↦ w s * zeroOmegaEnergy .channel ν (zeroModeReal (ω s))
  let Dω0 : ℝ → ℝ := fun τ ↦ w τ * zeroOmegaDissipation .channel ν (zeroModeReal (ω τ))
  let Eω1 : ℝ → ℝ := fun s ↦ nonzeroOmegaEnergy .channel ν μ m δ₀ s (xMode (ω s)) (xMode (φ s))
  let Dω1 : ℝ → ℝ := fun τ ↦
    nonzeroOmegaDissipation .channel ν μ m δ₀ τ (xMode (ω τ)) (xMode (φ τ))
  have hw_c : ContinuousOn w (Ici 0) :=
    (by fun_prop : Continuous fun τ : ℝ ↦ Real.exp (2 * δ₀ * kappaMin ν μ * τ)).continuousOn
  have hw_ge : ∀ τ, 0 ≤ τ → 1 ≤ w τ := fun τ hτ ↦ exp_kappa_ge_one hν.le hμ.le hδ₀ hτ
  have hw_nn : ∀ τ, 0 ≤ w τ := fun τ ↦ (Real.exp_pos _).le
  have hδ16 : δ₀ ≤ 1 / 6 := hδ_le.trans (by norm_num)
  have hκ4 : kappaMin ν μ ≤ 4 := kappaMin_le_four hν1
  have hEθ0_c : ContinuousOn Eθ0 (Ici 0) :=
    continuousOn_of_exists_hasDerivWithinAt_Ici fun τ hτ ↦
      let ⟨S, hd, _⟩ := prop2_3_theta hsol hν hμ hm hδ₀ hδ16 hκ4 hτ; ⟨S, hd⟩
  have hEθ1_c : ContinuousOn Eθ1 (Ici 0) :=
    continuousOn_of_exists_hasDerivWithinAt_Ici fun τ hτ ↦
      let ⟨S, hd, _⟩ := nonzeroThetaEnergy_2_17 hsol hν hμ hν1 hμ1 hm hδ₀ hδ_le hτ; ⟨S, hd⟩
  have hEω0_c : ContinuousOn Eω0 (Ici 0) :=
    continuousOn_of_exists_hasDerivWithinAt_Ici fun τ hτ ↦
      let ⟨S, hd, _⟩ := prop2_3_omega hsol hν hμ.le hm hδ₀ hδ16 hκ4 hτ; ⟨S, hd⟩
  have hEω1_c : ContinuousOn Eω1 (Ici 0) :=
    continuousOn_of_exists_hasDerivWithinAt_Ici fun τ hτ ↦
      let ⟨S, hd, _⟩ := nonzeroOmegaEnergy_2_16 hsol hν hμ hν1 hμ1 hm hδ₀ hδ_le hτ; ⟨S, hd⟩
  have hDθ0_c : ContinuousOn Dθ0 (Ici 0) := hw_c.mul hsol.continuousOn_zeroThetaDissipation
  have hDθ1_c : ContinuousOn Dθ1 (Ici 0) := continuousOn_nonzeroThetaDissipation hsol
  have hDω0_c : ContinuousOn Dω0 (Ici 0) := hw_c.mul hsol.continuousOn_zeroOmegaDissipation
  have hDω1_c : ContinuousOn Dω1 (Ici 0) := continuousOn_nonzeroOmegaDissipation hsol
  have hDθ0_nn : ∀ τ, 0 ≤ τ → 0 ≤ Dθ0 τ := fun τ _ ↦
    mul_nonneg (hw_nn τ) (zeroThetaDissipation_nn hμ.le _)
  have hDθ1_nn : ∀ τ, 0 ≤ τ → 0 ≤ Dθ1 τ := fun _ _ ↦ nonzeroThetaDissipation_nonneg hμ.le _
  have hDω0_nn : ∀ τ, 0 ≤ τ → 0 ≤ Dω0 τ := fun τ _ ↦
    mul_nonneg (hw_nn τ) (zeroOmegaDissipation_nn hν.le _)
  have hDω1_nn : ∀ τ, 0 ≤ τ → 0 ≤ Dω1 τ := fun _ _ ↦ nonzeroOmegaDissipation_nonneg hν.le _ _
  have hEθ_bd : ∀ τ ∈ Icc 0 t, Eθ0 τ ≤ Mθ ∧ Eθ1 τ ≤ Mθ := fun τ hτ ↦
    energy_split_bounds (mul_nonneg (hw_nn τ) (zeroThetaEnergy_nn hμ.le _))
      (nonzeroThetaEnergy_sol_nn hμ hτ.1 hsol) hDθ0_nn hDθ1_nn
      (by have hM := hEθ τ hτ; rw [channelThetaEnergySharp_def] at hM; exact hM) (by positivity)
  have hEω_bd : ∀ τ ∈ Icc 0 t, Eω0 τ ≤ Mω ∧ Eω1 τ ≤ Mω := fun τ hτ ↦
    energy_split_bounds (mul_nonneg (hw_nn τ) (zeroOmegaEnergy_nn hν.le _))
      (nonzeroOmegaEnergy_sol_nn hν hτ.1 hsol) hDω0_nn hDω1_nn
      (by have hM := hEω τ hτ; rw [channelOmegaEnergy_def] at hM; exact hM) (by norm_num)
  obtain ⟨hIDθ0, hIDθ1⟩ := dissipation_integrals_le_of_energy (E₀ := Eθ0) (E₁ := Eθ1)
    (c := (2 : ℝ) ^ (-14 : ℤ)) (M := Mθ)
    (by norm_num) (mul_nonneg (hw_nn t) (zeroThetaEnergy_nn hμ.le _))
    (nonzeroThetaEnergy_sol_nn hμ ht hsol)
    hDθ0_c hDθ1_c hDθ0_nn hDθ1_nn (by
      have hM := hEθ t ⟨ht, le_rfl⟩; rw [channelThetaEnergySharp_def] at hM; exact hM)
  have h214 : ((2 : ℝ) ^ (-14 : ℤ))⁻¹ = (2 : ℝ) ^ 14 := by norm_num
  rw [h214] at hIDθ0 hIDθ1
  obtain ⟨_, hIDω1⟩ := dissipation_integrals_le_of_energy (E₀ := Eω0) (E₁ := Eω1)
    (c := 1 / 4) (M := Mω) (by norm_num)
    (mul_nonneg (hw_nn t) (zeroOmegaEnergy_nn hν.le _))
    (nonzeroOmegaEnergy_sol_nn hν ht hsol)
    hDω0_c hDω1_c hDω0_nn hDω1_nn (by
      have hM := hEω t ⟨ht, le_rfl⟩; rw [channelOmegaEnergy_def] at hM; exact hM)
  have hIDω1' : ∫ τ in Icc 0 t, Dω1 τ ≤ 4 * Mω := by
    rw [show (1 / 4 : ℝ)⁻¹ = 4 by norm_num] at hIDω1; exact hIDω1
  have hstep := abstract_theta_energy_step hν hμ ht hMθ huMax hEθ0_c hEθ1_c hDθ0_c hDθ1_c
    hEω0_c hEω1_c hDω1_c hsol.continuousOn_sup_u01 hDθ0_nn hDθ1_nn hDω1_nn
    (fun τ hτ ↦ (hEθ_bd τ hτ).1) (fun τ hτ ↦ (hEθ_bd τ hτ).2)
    (fun τ hτ ↦ (hEω_bd τ hτ).1) (fun τ hτ ↦ (hEω_bd τ hτ).2) huSup hIDθ0 hIDθ1 hIDω1'
    (fun τ hτ ↦ by
      obtain ⟨S₀, hd, hb⟩ := prop2_3_theta hsol hν hμ hm hδ₀ hδ16 hκ4 hτ
      have hc : (2 : ℝ) ^ (-14 : ℤ) ≤ 1 / 3 := by norm_num
      exact ⟨S₀, hd, by linarith [mul_le_mul_of_nonneg_right hc (hDθ0_nn τ hτ)]⟩)
    (fun τ hτ ↦ by
      obtain ⟨S₁, hd, hb⟩ := nonzeroThetaEnergy_2_17 hsol hν hμ hν1 hμ1 hm hδ₀ hδ_le hτ
      have h0θ : zeroThetaEnergy .channel μ (zeroModeReal (θ τ)) ≤ Eθ0 τ :=
        le_mul_of_one_le_left (zeroThetaEnergy_nn hμ.le _) (hw_ge τ hτ)
      have hDθ : zeroThetaDissipation .channel μ (zeroModeReal (θ τ)) ≤ Dθ0 τ :=
        le_mul_of_one_le_left (zeroThetaDissipation_nn hμ.le _) (hw_ge τ hτ)
      have h0ω : zeroOmegaEnergy .channel ν (zeroModeReal (ω τ)) ≤ Eω0 τ :=
        le_mul_of_one_le_left (zeroOmegaEnergy_nn hν.le _) (hw_ge τ hτ)
      have hD1θ := nonzeroThetaDissipation_nonneg (D := .channel) (ν := ν) (μ := μ) (m := m)
        (δ₀ := δ₀) (t := τ) hμ.le (xMode (θ τ))
      have hCθ := thetaConvectiveConst_pos m |>.le
      exact ⟨S₁, hd, hb.trans (by gcongr)⟩)
  dsimp only [Eθ0, Eθ1, Dθ0, Dθ1, w] at hstep
  rw [channelThetaEnergySharp_def, channelThetaEnergySharp_def]
  simp only [integral_Icc_zero_self, mul_zero, Real.exp_zero, one_mul, add_zero] at hstep ⊢
  exact hstep

/-! ### 4. Explicit Bootstrap Constants and Global Closure on `[0, ∞)` -/

/-- Explicit `m`-dependent energy multiplier `M_ω / (ε Ω)²` in the vorticity bootstrap bound. -/
noncomputable def omegaBootstrapMult (m : ℝ) : ℝ :=
  4 * (200 + (2 : ℝ) ^ 20 * omegaConvectiveConst m)

theorem omegaBootstrapMult_def (m : ℝ) :
    omegaBootstrapMult m = 4 * (200 + (2 : ℝ) ^ 20 * omegaConvectiveConst m) := by rfl

theorem omegaBootstrapMult_pos (m : ℝ) : 0 < omegaBootstrapMult m := by
  rw [omegaBootstrapMult_def]
  have h := omegaConvectiveConst_pos m
  positivity

/-- Explicit `m`-dependent nonlinear coefficient in the integrated vorticity bootstrap step. -/
noncomputable def omegaBootNonlinearCoeff (m : ℝ) : ℝ :=
  let cω := Real.sqrt (omegaBootstrapMult m)
  (512 + 12 * omegaConvectiveConst m) * cω +
    4 * omegaConvectiveConst m * (2 * Real.sqrt cω + 4 * cω)

theorem omegaBootNonlinearCoeff_def (m : ℝ) :
    omegaBootNonlinearCoeff m =
      (512 + 12 * omegaConvectiveConst m) * Real.sqrt (omegaBootstrapMult m) +
        4 * omegaConvectiveConst m *
          (2 * Real.sqrt (Real.sqrt (omegaBootstrapMult m)) +
            4 * Real.sqrt (omegaBootstrapMult m)) := by rfl

theorem omegaBootNonlinearCoeff_pos (m : ℝ) : 0 < omegaBootNonlinearCoeff m := by
  rw [omegaBootNonlinearCoeff_def]
  have h1 := omegaConvectiveConst_pos m
  have h2 := Real.sqrt_pos.mpr (omegaBootstrapMult_pos m)
  positivity

/-- Explicit `m`-dependent nonlinear coefficient in the integrated temperature bootstrap step. -/
noncomputable def thetaBootNonlinearCoeff (m : ℝ) : ℝ :=
  let cω := Real.sqrt (omegaBootstrapMult m)
  ((2 : ℝ) ^ 16 + (2 : ℝ) ^ 21) * cω +
    ((5 : ℝ) * (2 : ℝ) ^ 8 + 5 * (2 : ℝ) ^ 14) * thetaConvectiveConst m * cω +
    (2 : ℝ) ^ 14 * thetaConvectiveConst m * (2 * Real.sqrt cω + 4 * cω)

theorem thetaBootNonlinearCoeff_def (m : ℝ) :
    thetaBootNonlinearCoeff m =
      ((2 : ℝ) ^ 16 + (2 : ℝ) ^ 21) * Real.sqrt (omegaBootstrapMult m) +
        ((5 : ℝ) * (2 : ℝ) ^ 8 + 5 * (2 : ℝ) ^ 14) * thetaConvectiveConst m *
          Real.sqrt (omegaBootstrapMult m) +
        (2 : ℝ) ^ 14 * thetaConvectiveConst m *
          (2 * Real.sqrt (Real.sqrt (omegaBootstrapMult m)) +
            4 * Real.sqrt (omegaBootstrapMult m)) := by rfl

theorem thetaBootNonlinearCoeff_pos (m : ℝ) : 0 < thetaBootNonlinearCoeff m := by
  rw [thetaBootNonlinearCoeff_def]
  have h1 := thetaConvectiveConst_pos m
  have h2 := Real.sqrt_pos.mpr (omegaBootstrapMult_pos m)
  positivity

/-- Explicit smallness threshold `ε₀(m) > 0` closing the global bootstrap in Theorems 1.1–1.2. -/
noncomputable def bootstrapEps (m : ℝ) : ℝ :=
  min (1 / (2 * Real.sqrt (omegaBootstrapMult m)))
    (min (1 / (16 * omegaBootNonlinearCoeff m)) (1 / (4 * thetaBootNonlinearCoeff m)))

theorem bootstrapEps_def (m : ℝ) :
    bootstrapEps m =
      min (1 / (2 * Real.sqrt (omegaBootstrapMult m)))
        (min (1 / (16 * omegaBootNonlinearCoeff m)) (1 / (4 * thetaBootNonlinearCoeff m))) := by rfl

theorem bootstrapEps_pos (m : ℝ) : 0 < bootstrapEps m := by
  rw [bootstrapEps_def]
  have h1 := Real.sqrt_pos.mpr (omegaBootstrapMult_pos m)
  have h2 := omegaBootNonlinearCoeff_pos m
  have h3 := thetaBootNonlinearCoeff_pos m
  exact lt_min (by positivity) (lt_min (by positivity) (by positivity))

private theorem omega_algebra_closure {ν μ m ε Mω Mθ : ℝ}
    (hν : 0 < ν) (hν1 : ν ≤ 1) (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    (hε : 0 ≤ ε) (hε_le : ε ≤ bootstrapEps m)
    (hMω_eq : Mω = omegaBootstrapMult m * (ε * omegaThreshold ν μ) ^ 2)
    (hMθ_eq : Mθ = 8 * (ε * thetaThreshold ν μ) ^ 2) :
    ((512 + 12 * omegaConvectiveConst m) * ν ^ (-(3 / 4 : ℝ)) * Real.sqrt Mω * Mω +
      4 * omegaConvectiveConst m * ν ^ (-(3 / 4 : ℝ)) *
        ((2 * Real.sqrt (Real.sqrt (omegaBootstrapMult m)) +
          4 * Real.sqrt (omegaBootstrapMult m)) * ε * omegaThreshold ν μ) * Mω +
      (2 : ℝ) ^ 14 * omegaConvectiveConst m *
        (ν ^ (-(1 / 2 : ℝ)) * μ ^ (-(5 / 6 : ℝ)) + ν⁻¹ * μ ^ (-(1 / 2 : ℝ))) * Mθ) ≤
      (1 / 4 : ℝ) * Mω := by
  let Ω := omegaThreshold ν μ
  let cω := Real.sqrt (omegaBootstrapMult m)
  have hΩ_nn : 0 ≤ Ω := by
    dsimp [Ω]; rw [omegaThreshold_def]; positivity [Real.rpow_nonneg hν.le, Real.rpow_nonneg hμ.le]
  have hMω_nn : 0 ≤ Mω := by
    rw [hMω_eq]; exact mul_nonneg (omegaBootstrapMult_pos m).le (sq_nonneg _)
  have hcω_pos : 0 < cω := Real.sqrt_pos.mpr (omegaBootstrapMult_pos m)
  have hsqrtMω : Real.sqrt Mω = cω * ε * Ω := by
    rw [hMω_eq, Real.sqrt_mul (omegaBootstrapMult_pos m).le,
      Real.sqrt_sq (mul_nonneg hε hΩ_nn)]
    dsimp [cω]; ring
  have hnuΩ : ν ^ (-(3 / 4 : ℝ)) * Ω ≤ 1 := inv_three_quarters_mul_omegaThreshold_le_one hν
  have hbuoy_cross :
      (ν ^ (-(1 / 2 : ℝ)) * μ ^ (-(5 / 6 : ℝ)) + ν⁻¹ * μ ^ (-(1 / 2 : ℝ))) *
        thetaThreshold ν μ ^ 2 ≤ 2 * Ω ^ 2 :=
    thetaThreshold_cross_le_omegaThreshold_sq hν hν1 hμ hμ1
  have hCω := omegaConvectiveConst_pos m |>.le
  have hbuoy : (2 : ℝ) ^ 14 * omegaConvectiveConst m *
      (ν ^ (-(1 / 2 : ℝ)) * μ ^ (-(5 / 6 : ℝ)) + ν⁻¹ * μ ^ (-(1 / 2 : ℝ))) * Mθ ≤
      (1 / 16 : ℝ) * Mω := by
    have hMω_lb : (2 : ℝ) ^ 22 * omegaConvectiveConst m * (ε * Ω) ^ 2 ≤ Mω := by
      rw [hMω_eq, omegaBootstrapMult_def]
      nlinarith [sq_nonneg (ε * Ω)]
    calc (2 : ℝ) ^ 14 * omegaConvectiveConst m *
          (ν ^ (-(1 / 2 : ℝ)) * μ ^ (-(5 / 6 : ℝ)) + ν⁻¹ * μ ^ (-(1 / 2 : ℝ))) * Mθ
        = (2 : ℝ) ^ 17 * omegaConvectiveConst m * ε ^ 2 *
            ((ν ^ (-(1 / 2 : ℝ)) * μ ^ (-(5 / 6 : ℝ)) + ν⁻¹ * μ ^ (-(1 / 2 : ℝ))) *
              thetaThreshold ν μ ^ 2) := by
          rw [hMθ_eq]; ring
      _ ≤ (2 : ℝ) ^ 17 * omegaConvectiveConst m * ε ^ 2 * (2 * Ω ^ 2) := by gcongr
      _ = (1 / 16 : ℝ) * ((2 : ℝ) ^ 22 * omegaConvectiveConst m * (ε * Ω) ^ 2) := by ring
      _ ≤ (1 / 16 : ℝ) * Mω := by gcongr
  have heps_ω : omegaBootNonlinearCoeff m * ε ≤ 1 / 16 := by
    have hle : ε ≤ 1 / (16 * omegaBootNonlinearCoeff m) := by
      rw [bootstrapEps_def] at hε_le
      exact hε_le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hpos := omegaBootNonlinearCoeff_pos m
    calc omegaBootNonlinearCoeff m * ε
        ≤ omegaBootNonlinearCoeff m * (1 / (16 * omegaBootNonlinearCoeff m)) :=
          mul_le_mul_of_nonneg_left hle hpos.le
      _ = 1 / 16 := by field_simp [hpos.ne']
  have hnl : (512 + 12 * omegaConvectiveConst m) * ν ^ (-(3 / 4 : ℝ)) * Real.sqrt Mω * Mω +
      4 * omegaConvectiveConst m * ν ^ (-(3 / 4 : ℝ)) *
        ((2 * Real.sqrt cω + 4 * cω) * ε * Ω) * Mω ≤ (1 / 16 : ℝ) * Mω := by
    calc (512 + 12 * omegaConvectiveConst m) * ν ^ (-(3 / 4 : ℝ)) * Real.sqrt Mω * Mω +
          4 * omegaConvectiveConst m * ν ^ (-(3 / 4 : ℝ)) *
            ((2 * Real.sqrt cω + 4 * cω) * ε * Ω) * Mω
        = ((512 + 12 * omegaConvectiveConst m) * cω +
            4 * omegaConvectiveConst m * (2 * Real.sqrt cω + 4 * cω)) *
            (ν ^ (-(3 / 4 : ℝ)) * Ω) * ε * Mω := by rw [hsqrtMω]; ring
      _ ≤ ((512 + 12 * omegaConvectiveConst m) * cω +
            4 * omegaConvectiveConst m * (2 * Real.sqrt cω + 4 * cω)) * 1 * ε * Mω := by
          have hc1 : 0 ≤ (512 + 12 * omegaConvectiveConst m) * cω +
              4 * omegaConvectiveConst m * (2 * Real.sqrt cω + 4 * cω) := by positivity
          gcongr
      _ = (omegaBootNonlinearCoeff m * ε) * Mω := by
          rw [omegaBootNonlinearCoeff_def]; dsimp [cω]; ring
      _ ≤ (1 / 16 : ℝ) * Mω := mul_le_mul_of_nonneg_right heps_ω hMω_nn
  linarith

private theorem theta_algebra_closure {ν μ m ε Mω Mθ : ℝ}
    (hν : 0 < ν) (hν1 : ν ≤ 1) (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    (hε : 0 ≤ ε) (hε_le : ε ≤ bootstrapEps m)
    (hMω_eq : Mω = omegaBootstrapMult m * (ε * omegaThreshold ν μ) ^ 2)
    (hMθ_nn : 0 ≤ Mθ) :
    (((2 : ℝ) ^ 15 * (μ ^ (-(1 / 2 : ℝ)) + ν ^ (-(1 / 4 : ℝ)) * μ ^ (-(1 / 4 : ℝ))) +
        (2 : ℝ) ^ 21 * (ν ^ (1 / 4 : ℝ) * μ ^ (-(3 / 4 : ℝ)))) * Real.sqrt Mω * Mθ +
      thetaConvectiveConst m *
        (((2 : ℝ) ^ 8 * μ ^ (-(1 / 2 : ℝ)) +
            (2 : ℝ) ^ 8 *
              (ν ^ (-(1 / 2 : ℝ)) + μ ^ (-(1 / 2 : ℝ)) +
                ν ^ (-(1 / 4 : ℝ)) * μ ^ (-(1 / 2 : ℝ))) +
            (2 : ℝ) ^ 14 * (ν ^ (-(1 / 8 : ℝ)) * μ ^ (-(1 / 3 : ℝ))) +
            (2 : ℝ) ^ 8 * μ ^ (-(1 / 2 : ℝ)) +
            (2 : ℝ) ^ 14 * (ν ^ (1 / 4 : ℝ) * μ ^ (-(3 / 4 : ℝ))) +
            (2 : ℝ) ^ 14 *
              (ν ^ (1 / 4 : ℝ) * μ ^ (-(3 / 4 : ℝ)) + μ ^ (-(2 / 3 : ℝ)) +
                ν ^ (1 / 4 : ℝ) * μ⁻¹)) * Real.sqrt Mω * Mθ +
          (2 : ℝ) ^ 14 * μ ^ (-(2 / 3 : ℝ)) *
            ((2 * Real.sqrt (Real.sqrt (omegaBootstrapMult m)) +
              4 * Real.sqrt (omegaBootstrapMult m)) * ε * omegaThreshold ν μ) * Mθ)) ≤
      (1 / 4 : ℝ) * Mθ := by
  let Ω := omegaThreshold ν μ
  let cω := Real.sqrt (omegaBootstrapMult m)
  have hΩ_nn : 0 ≤ Ω := by
    dsimp [Ω]; rw [omegaThreshold_def]; positivity [Real.rpow_nonneg hν.le, Real.rpow_nonneg hμ.le]
  have hcω_pos : 0 < cω := Real.sqrt_pos.mpr (omegaBootstrapMult_pos m)
  have hsqrtMω : Real.sqrt Mω = cω * ε * Ω := by
    rw [hMω_eq, Real.sqrt_mul (omegaBootstrapMult_pos m).le,
      Real.sqrt_sq (mul_nonneg hε hΩ_nn)]
    dsimp [cω]; ring
  have h1 := inv_half_mul_omegaThreshold_le_one (μ := μ) hν hν1
  have h2 := mu_inv_half_mul_omegaThreshold_le_one (ν := ν) hμ hμ1
  have h3 := mu_inv_two_thirds_mul_omegaThreshold_le_one (ν := ν) hμ hμ1
  have h4 := nu_quarter_mu_inv_three_quarters_mul_omegaThreshold_le_one hν hν1 hμ
  have h5 := nu_quarter_mu_inv_mul_omegaThreshold_le_one hν hμ
  have h6 := nu_inv_quarter_mu_inv_quarter_mul_omegaThreshold_le_one hν hν1 hμ hμ1
  have h7 := nu_inv_quarter_mu_inv_half_mul_omegaThreshold_le_one hν hν1 hμ hμ1
  have h8 := nu_inv_eighth_mu_inv_third_mul_omegaThreshold_le_one hν hν1 hμ hμ1
  have hp_bd : ((2 : ℝ) ^ 15 * (μ ^ (-(1 / 2 : ℝ)) + ν ^ (-(1 / 4 : ℝ)) * μ ^ (-(1 / 4 : ℝ))) +
      (2 : ℝ) ^ 21 * (ν ^ (1 / 4 : ℝ) * μ ^ (-(3 / 4 : ℝ)))) * Ω ≤ (2 : ℝ) ^ 16 + (2 : ℝ) ^ 21 := by
    calc ((2 : ℝ) ^ 15 * (μ ^ (-(1 / 2 : ℝ)) + ν ^ (-(1 / 4 : ℝ)) * μ ^ (-(1 / 4 : ℝ))) +
          (2 : ℝ) ^ 21 * (ν ^ (1 / 4 : ℝ) * μ ^ (-(3 / 4 : ℝ)))) * Ω
        = (2 : ℝ) ^ 15 * (μ ^ (-(1 / 2 : ℝ)) * Ω + ν ^ (-(1 / 4 : ℝ)) * μ ^ (-(1 / 4 : ℝ)) * Ω) +
            (2 : ℝ) ^ 21 * (ν ^ (1 / 4 : ℝ) * μ ^ (-(3 / 4 : ℝ)) * Ω) := by ring
      _ ≤ (2 : ℝ) ^ 15 * (1 + 1) + (2 : ℝ) ^ 21 * 1 := by gcongr
      _ = (2 : ℝ) ^ 16 + (2 : ℝ) ^ 21 := by ring
  have hc_bd : ((2 : ℝ) ^ 8 * μ ^ (-(1 / 2 : ℝ)) +
      (2 : ℝ) ^ 8 * (ν ^ (-(1 / 2 : ℝ)) + μ ^ (-(1 / 2 : ℝ)) +
        ν ^ (-(1 / 4 : ℝ)) * μ ^ (-(1 / 2 : ℝ))) +
      (2 : ℝ) ^ 14 * (ν ^ (-(1 / 8 : ℝ)) * μ ^ (-(1 / 3 : ℝ))) +
      (2 : ℝ) ^ 8 * μ ^ (-(1 / 2 : ℝ)) +
      (2 : ℝ) ^ 14 * (ν ^ (1 / 4 : ℝ) * μ ^ (-(3 / 4 : ℝ))) +
      (2 : ℝ) ^ 14 * (ν ^ (1 / 4 : ℝ) * μ ^ (-(3 / 4 : ℝ)) + μ ^ (-(2 / 3 : ℝ)) +
        ν ^ (1 / 4 : ℝ) * μ⁻¹)) * Ω ≤ 5 * (2 : ℝ) ^ 8 + 5 * (2 : ℝ) ^ 14 := by
    calc _ = (2 : ℝ) ^ 8 * (μ ^ (-(1 / 2 : ℝ)) * Ω) +
          (2 : ℝ) ^ 8 * (ν ^ (-(1 / 2 : ℝ)) * Ω + μ ^ (-(1 / 2 : ℝ)) * Ω +
            ν ^ (-(1 / 4 : ℝ)) * μ ^ (-(1 / 2 : ℝ)) * Ω) +
          (2 : ℝ) ^ 14 * (ν ^ (-(1 / 8 : ℝ)) * μ ^ (-(1 / 3 : ℝ)) * Ω) +
          (2 : ℝ) ^ 8 * (μ ^ (-(1 / 2 : ℝ)) * Ω) +
          (2 : ℝ) ^ 14 * (ν ^ (1 / 4 : ℝ) * μ ^ (-(3 / 4 : ℝ)) * Ω) +
          (2 : ℝ) ^ 14 * (ν ^ (1 / 4 : ℝ) * μ ^ (-(3 / 4 : ℝ)) * Ω +
            μ ^ (-(2 / 3 : ℝ)) * Ω + ν ^ (1 / 4 : ℝ) * μ⁻¹ * Ω) := by ring
      _ ≤ (2 : ℝ) ^ 8 * 1 + (2 : ℝ) ^ 8 * (1 + 1 + 1) + (2 : ℝ) ^ 14 * 1 + (2 : ℝ) ^ 8 * 1 +
            (2 : ℝ) ^ 14 * 1 + (2 : ℝ) ^ 14 * (1 + 1 + 1) := by gcongr
      _ = 5 * (2 : ℝ) ^ 8 + 5 * (2 : ℝ) ^ 14 := by ring
  have heps_θ : thetaBootNonlinearCoeff m * ε ≤ 1 / 4 := by
    have hle : ε ≤ 1 / (4 * thetaBootNonlinearCoeff m) := by
      rw [bootstrapEps_def] at hε_le
      exact hε_le.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hpos := thetaBootNonlinearCoeff_pos m
    calc thetaBootNonlinearCoeff m * ε
        ≤ thetaBootNonlinearCoeff m * (1 / (4 * thetaBootNonlinearCoeff m)) :=
          mul_le_mul_of_nonneg_left hle hpos.le
      _ = 1 / 4 := by field_simp [hpos.ne']
  have hCθ := thetaConvectiveConst_pos m |>.le
  have hsu : 0 ≤ (2 * Real.sqrt cω + 4 * cω) * ε * Mθ := by positivity
  have hcmθ : 0 ≤ cω * ε * Mθ := by positivity
  calc _ = ((((2 : ℝ) ^ 15 * (μ ^ (-(1 / 2 : ℝ)) + ν ^ (-(1 / 4 : ℝ)) * μ ^ (-(1 / 4 : ℝ))) +
          (2 : ℝ) ^ 21 * (ν ^ (1 / 4 : ℝ) * μ ^ (-(3 / 4 : ℝ)))) * Ω) * (cω * ε * Mθ) +
        thetaConvectiveConst m *
          ((((2 : ℝ) ^ 8 * μ ^ (-(1 / 2 : ℝ)) +
              (2 : ℝ) ^ 8 * (ν ^ (-(1 / 2 : ℝ)) + μ ^ (-(1 / 2 : ℝ)) +
                ν ^ (-(1 / 4 : ℝ)) * μ ^ (-(1 / 2 : ℝ))) +
              (2 : ℝ) ^ 14 * (ν ^ (-(1 / 8 : ℝ)) * μ ^ (-(1 / 3 : ℝ))) +
              (2 : ℝ) ^ 8 * μ ^ (-(1 / 2 : ℝ)) +
              (2 : ℝ) ^ 14 * (ν ^ (1 / 4 : ℝ) * μ ^ (-(3 / 4 : ℝ))) +
              (2 : ℝ) ^ 14 * (ν ^ (1 / 4 : ℝ) * μ ^ (-(3 / 4 : ℝ)) + μ ^ (-(2 / 3 : ℝ)) +
                ν ^ (1 / 4 : ℝ) * μ⁻¹)) * Ω) * (cω * ε * Mθ) +
            (2 : ℝ) ^ 14 * (μ ^ (-(2 / 3 : ℝ)) * Ω) * ((2 * Real.sqrt cω + 4 * cω) * ε * Mθ))) := by
        rw [hsqrtMω]; dsimp [cω, Ω]; ring
    _ ≤ (((2 : ℝ) ^ 16 + (2 : ℝ) ^ 21) * (cω * ε * Mθ) +
          thetaConvectiveConst m * ((5 * (2 : ℝ) ^ 8 + 5 * (2 : ℝ) ^ 14) * (cω * ε * Mθ) +
            (2 : ℝ) ^ 14 * 1 * ((2 * Real.sqrt cω + 4 * cω) * ε * Mθ))) := by gcongr
    _ = (thetaBootNonlinearCoeff m * ε) * Mθ := by
        rw [thetaBootNonlinearCoeff_def]; dsimp [cω]; ring
    _ ≤ (1 / 4 : ℝ) * Mθ := mul_le_mul_of_nonneg_right heps_θ hMθ_nn

theorem totalOmegaThetaEnergy_global_bound {D : VerticalDomain} {ν μ m δ₀ ε : ℝ}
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
      totalOmegaEnergy D ν μ m δ₀ (fun s ↦ zeroModeReal (ω s))
          (fun s ↦ xMode (ω s)) (fun s ↦ xMode (φ s)) t ≤
        omegaBootstrapMult m * (ε * omegaThreshold ν μ) ^ 2 ∧
      totalThetaEnergy D ν μ m δ₀ (fun s ↦ zeroModeReal (θ s)) (fun s ↦ xMode (θ s)) t ≤
        8 * (ε * thetaThreshold ν μ) ^ 2 := by
  let Ω := omegaThreshold ν μ
  let Θ := thetaThreshold ν μ
  let Mω := omegaBootstrapMult m * (ε * Ω) ^ 2
  let Mθ := 8 * (ε * Θ) ^ 2
  have hMω_eq : Mω = omegaBootstrapMult m * (ε * omegaThreshold ν μ) ^ 2 := rfl
  have hMθ_eq : Mθ = 8 * (ε * thetaThreshold ν μ) ^ 2 := rfl
  have hΩ_pos : 0 < Ω := by
    dsimp [Ω]; rw [omegaThreshold_def]
    exact lt_min (Real.rpow_pos_of_pos hν _)
      (lt_min (Real.rpow_pos_of_pos hμ _) (mul_pos (Real.rpow_pos_of_pos hν _) hμ))
  have hΘ_pos : 0 < Θ := by
    dsimp [Θ]; rw [thetaThreshold_def]
    exact lt_min (Real.rpow_pos_of_pos hν _) (Real.rpow_pos_of_pos hμ _)
  have hMω_pos : 0 < Mω :=
    mul_pos (omegaBootstrapMult_pos m) (sq_pos_of_pos (mul_pos hε_pos hΩ_pos))
  have hMθ_pos : 0 < Mθ := mul_pos (by norm_num) (sq_pos_of_pos (mul_pos hε_pos hΘ_pos))
  have hcω_pos : 0 < Real.sqrt (omegaBootstrapMult m) :=
    Real.sqrt_pos.mpr (omegaBootstrapMult_pos m)
  have hcε : Real.sqrt (omegaBootstrapMult m) * ε ≤ 1 := by
    rw [bootstrapEps_def] at hε_le
    have hle := mul_le_mul_of_nonneg_left (hε_le.trans (min_le_left _ _)) hcω_pos.le
    exact hle.trans (by field_simp [hcω_pos.ne']; norm_num)
  have hMω_sq : Mω = (Real.sqrt (omegaBootstrapMult m) * ε * Ω) ^ 2 := by
    rw [hMω_eq]; simp only [mul_pow, Real.sq_sqrt (omegaBootstrapMult_pos m).le]; dsimp [Ω]; ring
  have hN₀_le : yNorm D (zeroModeReal fun x y ↦ (u 0 x y).1) ≤ ε * Ω :=
    (yNorm_u01_zero_le_initialOmegaNorm hν.le m _ _ _ _).trans hinit_ω
  have h0ω_le : totalOmegaEnergy D ν μ m δ₀ (fun s ↦ zeroModeReal (ω s))
      (fun s ↦ xMode (ω s)) (fun s ↦ xMode (φ s)) 0 ≤ Mω / 4 := by
    have h0 := totalOmegaEnergy_zero_le (δ₀ := δ₀) hν hm hsol
    have hN_nn : 0 ≤ initialOmegaNorm D ν m (zeroModeReal fun x y ↦ (u 0 x y).1)
        (zeroModeReal (ω 0)) (xMode (ω 0)) (xMode (φ 0)) :=
      (yNorm_nonneg D _).trans (yNorm_u01_zero_le_initialOmegaNorm hν.le m _ _ _ _)
    have hsq := pow_le_pow_left₀ hN_nn hinit_ω 2
    have h200 : (200 : ℝ) ≤ (1 / 4 : ℝ) * omegaBootstrapMult m := by
      rw [omegaBootstrapMult_def]; linarith [omegaConvectiveConst_pos m]
    calc _ ≤ 200 * (ε * Ω) ^ 2 := h0.trans (mul_le_mul_of_nonneg_left hsq (by norm_num))
      _ ≤ ((1 / 4 : ℝ) * omegaBootstrapMult m) * (ε * Ω) ^ 2 :=
          mul_le_mul_of_nonneg_right h200 (sq_nonneg _)
      _ = Mω / 4 := by dsimp [Mω]; ring
  have h0θ_le : totalThetaEnergy D ν μ m δ₀ (fun s ↦ zeroModeReal (θ s))
      (fun s ↦ xMode (θ s)) 0 ≤ Mθ / 4 := by
    have h0 := totalThetaEnergy_zero_le (δ₀ := δ₀) hμ hm hsol
    have hN_nn : 0 ≤ initialThetaNorm D μ m (zeroModeReal (θ 0)) (xMode (θ 0)) := by
      rw [initialThetaNorm_def, weightedPlancherelNorm_def, weightedPlancherelNorm_def,
        nonzeroPlancherelNorm_def]
      positivity [yNorm_nonneg D (fun y ↦ y * dyFun (zeroModeReal (θ 0)) y)]
    have hsq := pow_le_pow_left₀ hN_nn hinit_θ 2
    calc _ ≤ 2 * (ε * Θ) ^ 2 := h0.trans (mul_le_mul_of_nonneg_left hsq (by norm_num))
      _ = Mθ / 4 := by dsimp [Mθ]; ring
  refine continuity_bootstrap_two_Ici hMω_pos hMθ_pos
    (continuousOn_totalOmegaEnergy hsol hν hμ hν1 hμ1 hm hδ₀ hδ_le)
    (continuousOn_totalThetaEnergy hsol hν hμ hν1 hμ1 hm hδ₀ hδ_le)
    (by change totalOmegaEnergy D ν μ m δ₀ _ _ _ 0 ≤ Mω / 2; linarith)
    (by change totalThetaEnergy D ν μ m δ₀ _ _ 0 ≤ Mθ / 2; linarith) ?_
  intro t ht hEω_le hEθ_le
  let uMax := (2 * Real.sqrt (Real.sqrt (omegaBootstrapMult m)) +
    4 * Real.sqrt (omegaBootstrapMult m)) * ε * Ω
  have huMax_nn : 0 ≤ uMax := by dsimp [uMax]; positivity [hΩ_pos.le]
  have huSup : ∀ τ ∈ Icc 0 t, ySupNorm D (zeroModeReal fun x y ↦ (u τ x y).1) ≤ uMax := by
    intro τ hτ
    have hτ' : τ ∈ Icc 0 τ := ⟨hτ.1, le_rfl⟩
    have hEω0_τ : ∀ s ∈ Icc 0 τ, zeroOmegaEnergy D ν (zeroModeReal (ω s)) ≤ Mω := fun s hs ↦ by
      have hMs := hEω_le s ⟨hs.1, hs.2.trans hτ.2⟩
      rw [totalOmegaEnergy_def] at hMs
      have h1 := nonzeroOmegaEnergy_nonneg hν
        (fun k hk ↦ (hsol.isSingleModeEvolution hk).reg_ω s hs.1) (μ := μ) (m := m) (δ₀ := δ₀)
        (t := s) (φk := xMode (φ s))
      have hi : 0 ≤ (1 / 4 : ℝ) * ∫ r in Icc 0 s,
          (zeroOmegaDissipation D ν (zeroModeReal (ω r)) +
            nonzeroOmegaDissipation D ν μ m δ₀ r (xMode (ω r)) (xMode (φ r))) :=
        mul_nonneg (by norm_num) (integral_Icc_nonneg_of_nonneg fun r _ ↦
          add_nonneg (zeroOmegaDissipation_nn hν.le _) (nonzeroOmegaDissipation_nonneg hν.le _ _))
      linarith
    obtain ⟨_, hIDω1⟩ := dissipation_integrals_le_of_energy
      (E₀ := fun s ↦ zeroOmegaEnergy D ν (zeroModeReal (ω s)))
      (E₁ := fun s ↦ nonzeroOmegaEnergy D ν μ m δ₀ s (xMode (ω s)) (xMode (φ s)))
      (c := 1 / 4) (M := Mω) (by norm_num) (zeroOmegaEnergy_nn hν.le _)
      (nonzeroOmegaEnergy_nonneg hν (fun k hk ↦ (hsol.isSingleModeEvolution hk).reg_ω τ hτ.1)
        (μ := μ) (m := m) (δ₀ := δ₀) (t := τ) (φk := xMode (φ τ)))
      hsol.continuousOn_zeroOmegaDissipation (continuousOn_nonzeroOmegaDissipation hsol)
      (fun _ _ ↦ zeroOmegaDissipation_nn hν.le _)
      (fun _ _ ↦ nonzeroOmegaDissipation_nonneg hν.le _ _)
      (by have hM := hEω_le τ hτ; rw [totalOmegaEnergy_def] at hM; exact hM)
    have hIDω1' : ∫ r in Icc 0 τ,
        nonzeroOmegaDissipation D ν μ m δ₀ r (xMode (ω r)) (xMode (φ r)) ≤ 4 * Mω := by
      rw [show (1 / 4 : ℝ)⁻¹ = 4 by norm_num] at hIDω1; exact hIDω1
    have hu_sq : yNormSq D (zeroModeReal fun x y ↦ (u τ x y).1) ≤
        yNorm D (zeroModeReal fun x y ↦ (u 0 x y).1) ^ 2 + 16 * Mω ^ (3 / 2 : ℝ) := by
      rw [sq_yNorm]; exact yNorm_u01_sq_le hν hμ.le hm hδ₀ hτ.1 hMω_pos.le hsol hEω0_τ hIDω1'
    have hsup := ySupNorm_u01_le hν hτ.1 (yNorm_nonneg D _) hMω_pos.le hsol hu_sq (hEω0_τ τ hτ')
    exact ySupNorm_u01_le_linear hε_pos.le hcω_pos.le hΩ_pos.le
      (omegaThreshold_le_one hν hν1) hcε hN₀_le hMω_sq hsup
  have hω_step := totalOmegaEnergy_bootstrap_step_le hν hμ hν1 hμ1 hm hδ₀ hδ_le ht hMω_pos.le
    huMax_nn hsol hEω_le (hEθ_le t ⟨ht, le_rfl⟩) huSup
  have hθ_step := totalThetaEnergy_bootstrap_step_le hν hμ hν1 hμ1 hm hδ₀ hδ_le ht
    hMθ_pos.le huMax_nn hsol hEω_le hEθ_le huSup
  have hω_alg := omega_algebra_closure hν hν1 hμ hμ1 hε_pos.le hε_le hMω_eq hMθ_eq
  have hθ_alg := theta_algebra_closure hν hν1 hμ hμ1 hε_pos.le hε_le hMω_eq hMθ_pos.le
  change totalOmegaEnergy D ν μ m δ₀ _ _ _ t ≤ Mω / 2 ∧
    totalThetaEnergy D ν μ m δ₀ _ _ t ≤ Mθ / 2
  dsimp only [uMax, Ω, Θ] at hω_step hθ_step
  dsimp only [Mω, Mθ, Ω, Θ] at hω_alg hθ_alg h0ω_le h0θ_le ⊢
  exact ⟨by linarith, by linarith⟩

theorem channelOmegaThetaEnergy_global_bound {ν μ m δ₀ ε : ℝ}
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
      channelThetaEnergySharp ν μ m δ₀ (fun s ↦ zeroModeReal (θ s)) (fun s ↦ xMode (θ s)) t ≤
        8 * (ε * thetaThreshold ν μ) ^ 2 := by
  let Ω := omegaThreshold ν μ
  let Θ := thetaThreshold ν μ
  let Mω := omegaBootstrapMult m * (ε * Ω) ^ 2
  let Mθ := 8 * (ε * Θ) ^ 2
  have hMω_eq : Mω = omegaBootstrapMult m * (ε * omegaThreshold ν μ) ^ 2 := rfl
  have hMθ_eq : Mθ = 8 * (ε * thetaThreshold ν μ) ^ 2 := rfl
  have hΩ_pos : 0 < Ω := by
    dsimp [Ω]; rw [omegaThreshold_def]
    exact lt_min (Real.rpow_pos_of_pos hν _)
      (lt_min (Real.rpow_pos_of_pos hμ _) (mul_pos (Real.rpow_pos_of_pos hν _) hμ))
  have hΘ_pos : 0 < Θ := by
    dsimp [Θ]; rw [thetaThreshold_def]
    exact lt_min (Real.rpow_pos_of_pos hν _) (Real.rpow_pos_of_pos hμ _)
  have hMω_pos : 0 < Mω :=
    mul_pos (omegaBootstrapMult_pos m) (sq_pos_of_pos (mul_pos hε_pos hΩ_pos))
  have hMθ_pos : 0 < Mθ := mul_pos (by norm_num) (sq_pos_of_pos (mul_pos hε_pos hΘ_pos))
  have hcω_pos : 0 < Real.sqrt (omegaBootstrapMult m) :=
    Real.sqrt_pos.mpr (omegaBootstrapMult_pos m)
  have hcε : Real.sqrt (omegaBootstrapMult m) * ε ≤ 1 := by
    rw [bootstrapEps_def] at hε_le
    have hle := mul_le_mul_of_nonneg_left (hε_le.trans (min_le_left _ _)) hcω_pos.le
    exact hle.trans (by field_simp [hcω_pos.ne']; norm_num)
  have hMω_sq : Mω = (Real.sqrt (omegaBootstrapMult m) * ε * Ω) ^ 2 := by
    rw [hMω_eq]; simp only [mul_pow, Real.sq_sqrt (omegaBootstrapMult_pos m).le]; dsimp [Ω]; ring
  have hN₀_le : yNorm .channel (zeroModeReal fun x y ↦ (u 0 x y).1) ≤ ε * Ω :=
    (yNorm_u01_zero_le_initialOmegaNorm hν.le m _ _ _ _).trans hinit_ω
  have h0ω_le : channelOmegaEnergy ν μ m δ₀ (fun s ↦ zeroModeReal (ω s))
      (fun s ↦ xMode (ω s)) (fun s ↦ xMode (φ s)) 0 ≤ Mω / 4 := by
    have h0 := channelOmegaEnergy_zero_le (δ₀ := δ₀) hν hm hsol
    have hN_nn : 0 ≤ initialOmegaNorm .channel ν m (zeroModeReal fun x y ↦ (u 0 x y).1)
        (zeroModeReal (ω 0)) (xMode (ω 0)) (xMode (φ 0)) :=
      (yNorm_nonneg .channel _).trans (yNorm_u01_zero_le_initialOmegaNorm hν.le m _ _ _ _)
    have hsq := pow_le_pow_left₀ hN_nn hinit_ω 2
    have h200 : (200 : ℝ) ≤ (1 / 4 : ℝ) * omegaBootstrapMult m := by
      rw [omegaBootstrapMult_def]; linarith [omegaConvectiveConst_pos m]
    calc _ ≤ 200 * (ε * Ω) ^ 2 := h0.trans (mul_le_mul_of_nonneg_left hsq (by norm_num))
      _ ≤ ((1 / 4 : ℝ) * omegaBootstrapMult m) * (ε * Ω) ^ 2 :=
          mul_le_mul_of_nonneg_right h200 (sq_nonneg _)
      _ = Mω / 4 := by dsimp [Mω]; ring
  have h0θ_le : channelThetaEnergySharp ν μ m δ₀ (fun s ↦ zeroModeReal (θ s))
      (fun s ↦ xMode (θ s)) 0 ≤ Mθ / 4 := by
    have h0 := channelThetaEnergySharp_zero_le (δ₀ := δ₀) hμ hm hsol
    have hN_nn : 0 ≤ initialThetaNorm .channel μ m (zeroModeReal (θ 0)) (xMode (θ 0)) := by
      rw [initialThetaNorm_def, weightedPlancherelNorm_def, weightedPlancherelNorm_def,
        nonzeroPlancherelNorm_def]
      positivity [yNorm_nonneg .channel (fun y ↦ y * dyFun (zeroModeReal (θ 0)) y)]
    have hsq := pow_le_pow_left₀ hN_nn hinit_θ 2
    calc _ ≤ 2 * (ε * Θ) ^ 2 := h0.trans (mul_le_mul_of_nonneg_left hsq (by norm_num))
      _ = Mθ / 4 := by dsimp [Mθ]; ring
  refine continuity_bootstrap_two_Ici hMω_pos hMθ_pos
    (continuousOn_channelOmegaEnergy hsol hν hμ hν1 hμ1 hm hδ₀ hδ_le)
    (continuousOn_channelThetaEnergySharp hsol hν hμ hν1 hμ1 hm hδ₀ hδ_le)
    (by change channelOmegaEnergy ν μ m δ₀ _ _ _ 0 ≤ Mω / 2; linarith)
    (by change channelThetaEnergySharp ν μ m δ₀ _ _ 0 ≤ Mθ / 2; linarith) ?_
  intro t ht hEω_le hEθ_le
  let uMax := (2 * Real.sqrt (Real.sqrt (omegaBootstrapMult m)) +
    4 * Real.sqrt (omegaBootstrapMult m)) * ε * Ω
  have huMax_nn : 0 ≤ uMax := by dsimp [uMax]; positivity [hΩ_pos.le]
  let w : ℝ → ℝ := fun τ ↦ Real.exp (2 * δ₀ * kappaMin ν μ * τ)
  have hw_c : ContinuousOn w (Ici 0) :=
    (by fun_prop : Continuous fun τ : ℝ ↦ Real.exp (2 * δ₀ * kappaMin ν μ * τ)).continuousOn
  have hw_ge : ∀ τ, 0 ≤ τ → 1 ≤ w τ := fun τ hτ ↦ exp_kappa_ge_one hν.le hμ.le hδ₀ hτ
  have hw_nn : ∀ τ, 0 ≤ w τ := fun τ ↦ (Real.exp_pos _).le
  have huSup : ∀ τ ∈ Icc 0 t, ySupNorm .channel (zeroModeReal fun x y ↦ (u τ x y).1) ≤ uMax := by
    intro τ hτ
    have hτ' : τ ∈ Icc 0 τ := ⟨hτ.1, le_rfl⟩
    have hEω0_τ : ∀ s ∈ Icc 0 τ, zeroOmegaEnergy .channel ν (zeroModeReal (ω s)) ≤ Mω :=
      fun s hs ↦ by
        have hMs := hEω_le s ⟨hs.1, hs.2.trans hτ.2⟩
        rw [channelOmegaEnergy_def] at hMs
        have h0 : zeroOmegaEnergy .channel ν (zeroModeReal (ω s)) ≤
            w s * zeroOmegaEnergy .channel ν (zeroModeReal (ω s)) :=
          le_mul_of_one_le_left (zeroOmegaEnergy_nn hν.le _) (hw_ge s hs.1)
        have h1 := nonzeroOmegaEnergy_nonneg hν
          (fun k hk ↦ (hsol.isSingleModeEvolution hk).reg_ω s hs.1) (μ := μ) (m := m) (δ₀ := δ₀)
          (t := s) (φk := xMode (φ s))
        have hi : 0 ≤ (1 / 4 : ℝ) * ∫ r in Icc 0 s,
            (w r * zeroOmegaDissipation .channel ν (zeroModeReal (ω r)) +
              nonzeroOmegaDissipation .channel ν μ m δ₀ r (xMode (ω r)) (xMode (φ r))) :=
          mul_nonneg (by norm_num) (integral_Icc_nonneg_of_nonneg fun r _ ↦
            add_nonneg (mul_nonneg (hw_nn r) (zeroOmegaDissipation_nn hν.le _))
              (nonzeroOmegaDissipation_nonneg hν.le _ _))
        linarith
    obtain ⟨_, hIDω1⟩ := dissipation_integrals_le_of_energy
      (E₀ := fun s ↦ w s * zeroOmegaEnergy .channel ν (zeroModeReal (ω s)))
      (E₁ := fun s ↦ nonzeroOmegaEnergy .channel ν μ m δ₀ s (xMode (ω s)) (xMode (φ s)))
      (c := 1 / 4) (M := Mω) (by norm_num)
      (mul_nonneg (hw_nn τ) (zeroOmegaEnergy_nn hν.le _))
      (nonzeroOmegaEnergy_nonneg hν (fun k hk ↦ (hsol.isSingleModeEvolution hk).reg_ω τ hτ.1)
        (μ := μ) (m := m) (δ₀ := δ₀) (t := τ) (φk := xMode (φ τ)))
      (hw_c.mul hsol.continuousOn_zeroOmegaDissipation) (continuousOn_nonzeroOmegaDissipation hsol)
      (fun r _ ↦ mul_nonneg (hw_nn r) (zeroOmegaDissipation_nn hν.le _))
      (fun _ _ ↦ nonzeroOmegaDissipation_nonneg hν.le _ _)
      (by have hM := hEω_le τ hτ; rw [channelOmegaEnergy_def] at hM; exact hM)
    have hIDω1' : ∫ r in Icc 0 τ,
        nonzeroOmegaDissipation .channel ν μ m δ₀ r (xMode (ω r)) (xMode (φ r)) ≤ 4 * Mω := by
      rw [show (1 / 4 : ℝ)⁻¹ = 4 by norm_num] at hIDω1; exact hIDω1
    have hu_sq : yNormSq .channel (zeroModeReal fun x y ↦ (u τ x y).1) ≤
        yNorm .channel (zeroModeReal fun x y ↦ (u 0 x y).1) ^ 2 + 16 * Mω ^ (3 / 2 : ℝ) := by
      rw [sq_yNorm]
      exact yNorm_u01_sq_le hν hμ.le hm hδ₀ hτ.1 hMω_pos.le hsol hEω0_τ hIDω1'
    have hsup := ySupNorm_u01_le hν hτ.1 (yNorm_nonneg .channel _) hMω_pos.le hsol hu_sq
      (hEω0_τ τ hτ')
    exact ySupNorm_u01_le_linear hε_pos.le hcω_pos.le hΩ_pos.le
      (omegaThreshold_le_one hν hν1) hcε hN₀_le hMω_sq hsup
  have hω_step := channelOmegaEnergy_bootstrap_step_le hν hμ hν1 hμ1 hm hδ₀ hδ_le ht hMω_pos.le
    huMax_nn hsol hEω_le (hEθ_le t ⟨ht, le_rfl⟩) huSup
  have hθ_step := channelThetaEnergySharp_bootstrap_step_le hν hμ hν1 hμ1 hm hδ₀ hδ_le ht
    hMθ_pos.le huMax_nn hsol hEω_le hEθ_le huSup
  have hω_alg := omega_algebra_closure hν hν1 hμ hμ1 hε_pos.le hε_le hMω_eq hMθ_eq
  have hθ_alg := theta_algebra_closure hν hν1 hμ hμ1 hε_pos.le hε_le hMω_eq hMθ_pos.le
  change channelOmegaEnergy ν μ m δ₀ _ _ _ t ≤ Mω / 2 ∧
    channelThetaEnergySharp ν μ m δ₀ _ _ t ≤ Mθ / 2
  dsimp only [uMax, Ω, Θ] at hω_step hθ_step
  dsimp only [Mω, Mθ, Ω, Θ] at hω_alg hθ_alg h0ω_le h0θ_le ⊢
  exact ⟨by linarith, by linarith⟩

end Papers.arxiv_2610_07598
