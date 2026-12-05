module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yavkreet Swami and Amneet Pal Singh Bhalla, "Self-similar structure of non-isothermal
variable-density mushy Stefan problems and an improved low-Mach enthalpy method",
arXiv:2608.00960, https://arxiv.org/abs/2608.00960. Original paper copyright (c) 2026
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5; see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2608_00960.Defs

import Mathlib.Tactic.Linarith

/-!
# Enthalpy Model Formulation and Piecewise Constitutive Relations

Original and improved low-Mach mushy specific enthalpies, temperature-dependent liquid fractions,
bulk-volume enthalpy closure characterizations, equal-density equivalence, midpoint
nonlinearities, and global continuity for the non-isothermal variable-density mushy Stefan
formulation.

## Main declarations

- `Papers.arxiv_2608_00960.continuous_piecewise_three`,
  `Papers.arxiv_2608_00960.strictMono_three_pieces`
- `Papers.arxiv_2608_00960.ThermophysicalParams.mushyEnthalpyOrig`, `mushyEnthalpyImproved`,
  `liquidFractionOrig`, `liquidFractionImproved`,
  `satisfiesEnthalpyClosure_mushyEnthalpyOrig_iff`,
  `satisfiesEnthalpyClosure_mushyEnthalpyImproved_iff`,
  `liquidFractionOrig_eq_improved_of_eq_density`, `liquidFractionOrig_midpoint`,
  `liquidFractionImproved_midpoint`, `liquidFractionOrig_not_affine_of_ne_density`,
  `continuous_liquidFractionImproved`, `continuous_liquidFractionOrig`
- `Papers.arxiv_2608_00960.ThermophysicalParams.enthalpyOrig`, `enthalpyImproved`,
  `enthalpyOrig_eq_improved_of_eq_density`, `continuous_enthalpyOrig`,
  `continuous_enthalpyImproved`

## Source correspondence

- `paper.tex`:
  - `sec_specific_enthalpy`, `sec_enthalpy_justification`, `eqn_mushyh1_h2`,
    `eqn_old_mushy_definition`, `eqn_new_mushy_definition`, `eqn_h_pcm_old`, `eqn_h_pcm_new`,
    `eqn_varphi_temp_old`, `eqn_varphi_temp_new`: original vs. improved mushy specific
    enthalpies, bulk-volume closure equivalence, piecewise enthalpy and liquid-fraction
    relations, midpoint values, equal-density agreement, and global continuity.
  - `subsec_improved_lf_h_T_relations`, `eqn_phi_T_improved`: piecewise linear liquid fraction.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_00960

open Set

/-! ### Reusable Piecewise Continuity and Strict Monotonicity Helpers -/

/-- Continuity helper for three-piece real functions patched continuously at $a < b$. -/
theorem continuous_piecewise_three {a b : ℝ} (hab : a < b) {f₁ f₂ f₃ : ℝ → ℝ}
    (hf₁ : ContinuousOn f₁ (Iic a)) (hf₂ : ContinuousOn f₂ (Icc a b))
    (hf₃ : ContinuousOn f₃ (Ici b)) (hjoin₁ : f₁ a = f₂ a) (hjoin₂ : f₂ b = f₃ b) :
    Continuous (fun x ↦ if x < a then f₁ x else if x < b then f₂ x else f₃ x) := by
  let g₁ : ℝ → ℝ := fun x ↦ if x ≤ b then f₂ x else f₃ x
  have hg₁ : ContinuousOn g₁ (Ici a) := by
    rw [← Icc_union_Ici_eq_Ici hab.le]
    refine ContinuousOn.union_of_isClosed
      (hf₂.congr fun x hx ↦ ite_eq_left_iff.mpr fun h ↦ absurd hx.2 h) ?_
      isClosed_Icc isClosed_Ici
    refine hf₃.congr fun x hx ↦ ?_
    by_cases hxb : x ≤ b
    · rw [le_antisymm hxb hx]; change (if b ≤ b then f₂ b else f₃ b) = f₃ b
      rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, hjoin₂]
    · exact ite_eq_right_iff.mpr fun h ↦ absurd h hxb
  let g : ℝ → ℝ := fun x ↦ if x ≤ a then f₁ x else g₁ x
  have hg : Continuous g := by
    rw [← continuousOn_univ, ← Iic_union_Ici (a := a)]
    refine ContinuousOn.union_of_isClosed
      (hf₁.congr fun x hx ↦ ite_eq_left_iff.mpr fun h ↦ absurd hx h) ?_
      isClosed_Iic isClosed_Ici
    refine hg₁.congr fun x hx ↦ ?_
    by_cases hxa : x ≤ a
    · rw [le_antisymm hxa hx]; change (if a ≤ a then f₁ a else g₁ a) = g₁ a
      rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
      change f₁ a = if a ≤ b then f₂ a else f₃ a
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hab.le h, hjoin₁]
    · exact ite_eq_right_iff.mpr fun h ↦ absurd h hxa
  refine hg.congr fun x ↦ ?_
  by_cases h1 : x < a
  · change (if x ≤ a then f₁ x else g₁ x) = _
    rw [ite_eq_left_iff.mpr fun h ↦ absurd h1.le h, ite_eq_left_iff.mpr fun h ↦ absurd h1 h]
  · push Not at h1
    rcases eq_or_lt_of_le h1 with rfl | h1'
    · change (if a ≤ a then f₁ a else g₁ a) = _
      rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h,
        ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl a),
        ite_eq_left_iff.mpr fun h ↦ absurd hab h, hjoin₁]
    · have hna : ¬ x ≤ a := not_le.mpr h1'; have hna' : ¬ x < a := not_lt.mpr h1
      by_cases h2 : x < b
      · change (if x ≤ a then f₁ x else if x ≤ b then f₂ x else f₃ x) = _
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hna,
          ite_eq_left_iff.mpr fun h ↦ absurd h2.le h,
          ite_eq_right_iff.mpr fun h ↦ absurd h hna',
          ite_eq_left_iff.mpr fun h ↦ absurd h2 h]
      · push Not at h2
        rcases eq_or_lt_of_le h2 with rfl | h2'
        · change (if b ≤ a then f₁ b else if b ≤ b then f₂ b else f₃ b) = _
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hna,
            ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h,
            ite_eq_right_iff.mpr fun h ↦ absurd h hna',
            ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl b), hjoin₂]
        · change (if x ≤ a then f₁ x else if x ≤ b then f₂ x else f₃ x) = _
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hna,
            ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr h2'),
            ite_eq_right_iff.mpr fun h ↦ absurd h hna',
            ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr h2)]

/-- Strict monotonicity helper for a function strictly monotone on each of three contiguous
intervals meeting at $a < b$. -/
theorem strictMono_three_pieces {α β : Type*} [LinearOrder α] [Preorder β]
    {a b : α} (hab : a < b) {f : α → β}
    (h1 : StrictMonoOn f (Iic a)) (h2 : StrictMonoOn f (Icc a b))
    (h3 : StrictMonoOn f (Ici b)) : StrictMono f := by
  intro x y hxy
  by_cases hx1 : x ≤ a
  · by_cases hy1 : y ≤ a
    · exact h1 hx1 hy1 hxy
    · push Not at hy1
      by_cases hy2 : y ≤ b
      · exact (h1.monotoneOn hx1 le_rfl hx1).trans_lt (h2 ⟨le_rfl, hab.le⟩ ⟨hy1.le, hy2⟩ hy1)
      · push Not at hy2
        exact ((h1.monotoneOn hx1 le_rfl hx1).trans_lt
          (h2 ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab)).trans (h3 le_rfl hy2.le hy2)
  · push Not at hx1
    by_cases hx2 : x ≤ b
    · by_cases hy2 : y ≤ b
      · exact h2 ⟨hx1.le, hx2⟩ ⟨(hx1.trans hxy).le, hy2⟩ hxy
      · push Not at hy2
        exact (h2.monotoneOn ⟨hx1.le, hx2⟩ ⟨hab.le, le_rfl⟩ hx2).trans_lt (h3 le_rfl hy2.le hy2)
    · push Not at hx2
      exact h3 hx2.le (hx2.trans hxy).le hxy

namespace ThermophysicalParams

variable (p : ThermophysicalParams)

/-! ### Original vs. Improved Mushy Enthalpy and Liquid Fraction -/

/-- Original mushy specific enthalpy
$h_1^{\mathrm{M}}(\varphi, T) = \bar{C}(T - T^{\mathrm{sol}}) + h^{\mathrm{sol}} +
\varphi \frac{\rho^{\mathrm{L}}}{\rho(\varphi)} L$. -/
noncomputable def mushyEnthalpyOrig (φ T : ℝ) : ℝ :=
  p.Cbar * (T - p.Tsol) + p.hsol + φ * (p.ρL / p.densityOfFraction φ) * p.L

/-- Unfolding identity for `ThermophysicalParams.mushyEnthalpyOrig`. -/
lemma mushyEnthalpyOrig_def (φ T : ℝ) :
    p.mushyEnthalpyOrig φ T =
      p.Cbar * (T - p.Tsol) + p.hsol + φ * (p.ρL / p.densityOfFraction φ) * p.L := by rfl

/-- Improved mushy specific enthalpy
$h_2^{\mathrm{M}}(\varphi, T) = \frac{\rho^{\mathrm{L}}}{\rho(\varphi)}\bar{C}(T -
T^{\mathrm{sol}}) + h^{\mathrm{sol}} + \varphi \frac{\rho^{\mathrm{L}}}{\rho(\varphi)} L$. -/
noncomputable def mushyEnthalpyImproved (φ T : ℝ) : ℝ :=
  (p.ρL / p.densityOfFraction φ) * p.Cbar * (T - p.Tsol) + p.hsol +
    φ * (p.ρL / p.densityOfFraction φ) * p.L

/-- Unfolding identity for `ThermophysicalParams.mushyEnthalpyImproved`. -/
lemma mushyEnthalpyImproved_def (φ T : ℝ) :
    p.mushyEnthalpyImproved φ T =
      (p.ρL / p.densityOfFraction φ) * p.Cbar * (T - p.Tsol) + p.hsol +
        φ * (p.ρL / p.densityOfFraction φ) * p.L := by rfl

/-- Algebraic rewrite of the denominator in $\varphi_1(T)$. -/
lemma liquidFractionOrig_denom_eq (T : ℝ) :
    T * (p.ρS - p.ρL) + p.ρL * p.Tliq - p.ρS * p.Tsol =
      p.ρL * (p.Tliq - T) + p.ρS * (T - p.Tsol) := by ring

/-- Positivity of the denominator of $\varphi_1(T)$ on $[T^{\mathrm{sol}}, T^{\mathrm{liq}}]$. -/
lemma liquidFractionOrig_denom_pos {T : ℝ} (hlo : p.Tsol ≤ T) (hhi : T ≤ p.Tliq) :
    0 < T * (p.ρS - p.ρL) + p.ρL * p.Tliq - p.ρS * p.Tsol := by
  rw [liquidFractionOrig_denom_eq]
  rcases eq_or_lt_of_le hlo with rfl | hlo'
  · linarith [mul_pos p.hρL (sub_pos.mpr p.hT_lt)]
  · linarith [mul_nonneg p.hρL.le (sub_nonneg.mpr hhi), mul_pos p.hρS (sub_pos.mpr hlo')]

/-- Piecewise liquid fraction $\varphi_1(T)$ for the original low-Mach enthalpy model. -/
noncomputable def liquidFractionOrig (T : ℝ) : ℝ :=
  if T < p.Tsol then 0
  else if T < p.Tliq then
    p.ρS * (T - p.Tsol) / (T * (p.ρS - p.ρL) + p.ρL * p.Tliq - p.ρS * p.Tsol)
  else 1

/-- Unfolding identity for `ThermophysicalParams.liquidFractionOrig`. -/
lemma liquidFractionOrig_def (T : ℝ) :
    p.liquidFractionOrig T =
      if T < p.Tsol then 0
      else if T < p.Tliq then
        p.ρS * (T - p.Tsol) / (T * (p.ρS - p.ρL) + p.ρL * p.Tliq - p.ρS * p.Tsol)
      else 1 := by rfl

/-- Solid-region evaluation of `liquidFractionOrig` for $T < T^{\mathrm{sol}}$. -/
lemma liquidFractionOrig_of_lt {T : ℝ} (hT : T < p.Tsol) : p.liquidFractionOrig T = 0 := by
  rw [liquidFractionOrig_def, ite_eq_left_iff.mpr fun h ↦ absurd hT h]

/-- Mushy-region evaluation of `liquidFractionOrig` for
$T^{\mathrm{sol}} \le T < T^{\mathrm{liq}}$. -/
lemma liquidFractionOrig_of_mem {T : ℝ} (hlo : p.Tsol ≤ T) (hhi : T < p.Tliq) :
    p.liquidFractionOrig T =
      p.ρS * (T - p.Tsol) / (T * (p.ρS - p.ρL) + p.ρL * p.Tliq - p.ρS * p.Tsol) := by
  rw [liquidFractionOrig_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hlo),
    ite_eq_left_iff.mpr fun h ↦ absurd hhi h]

/-- Liquid-region evaluation of `liquidFractionOrig` for $T \ge T^{\mathrm{liq}}$. -/
lemma liquidFractionOrig_of_ge {T : ℝ} (hT : p.Tliq ≤ T) : p.liquidFractionOrig T = 1 := by
  rw [liquidFractionOrig_def,
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (p.hT_lt.le.trans hT)),
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hT)]

/-- Solidus boundary value $\varphi_1(T^{\mathrm{sol}}) = 0$. -/
@[simp] lemma liquidFractionOrig_Tsol : p.liquidFractionOrig p.Tsol = 0 := by
  rw [p.liquidFractionOrig_of_mem le_rfl p.hT_lt]; simp

/-- Liquidus boundary value $\varphi_1(T^{\mathrm{liq}}) = 1$. -/
@[simp] lemma liquidFractionOrig_Tliq : p.liquidFractionOrig p.Tliq = 1 :=
  p.liquidFractionOrig_of_ge le_rfl

/-- Closed-interval rational formula for $\varphi_1(T)$ on
$[T^{\mathrm{sol}}, T^{\mathrm{liq}}]$. -/
lemma liquidFractionOrig_eq_ratio_of_Icc {T : ℝ} (hlo : p.Tsol ≤ T) (hhi : T ≤ p.Tliq) :
    p.liquidFractionOrig T =
      p.ρS * (T - p.Tsol) / (T * (p.ρS - p.ρL) + p.ρL * p.Tliq - p.ρS * p.Tsol) := by
  rcases eq_or_lt_of_le hhi with rfl | hlt
  · rw [liquidFractionOrig_Tliq]
    have hden := p.liquidFractionOrig_denom_pos p.hT_lt.le le_rfl
    have heq : p.Tliq * (p.ρS - p.ρL) + p.ρL * p.Tliq - p.ρS * p.Tsol =
        p.ρS * (p.Tliq - p.Tsol) := by ring
    rw [heq, div_self (by linarith)]
  · exact p.liquidFractionOrig_of_mem hlo hlt

/-- Bounds $\varphi_1(T) \in [0, 1]$ for all $T \in \mathbb{R}$. -/
lemma liquidFractionOrig_mem_Icc (T : ℝ) : p.liquidFractionOrig T ∈ Icc (0 : ℝ) 1 := by
  by_cases h1 : T < p.Tsol
  · rw [p.liquidFractionOrig_of_lt h1]; exact ⟨le_rfl, zero_le_one⟩
  · push Not at h1
    by_cases h2 : T < p.Tliq
    · rw [p.liquidFractionOrig_of_mem h1 h2]
      have hden := p.liquidFractionOrig_denom_pos h1 h2.le
      refine ⟨div_nonneg (mul_nonneg p.hρS.le (sub_nonneg.mpr h1)) hden.le, ?_⟩
      rw [div_le_one hden, liquidFractionOrig_denom_eq]
      linarith [mul_nonneg p.hρL.le (sub_nonneg.mpr h2.le)]
    · push Not at h2; rw [p.liquidFractionOrig_of_ge h2]; exact ⟨zero_le_one, le_rfl⟩

/-- Piecewise linear liquid fraction $\varphi_2(T)$ for the improved low-Mach enthalpy model. -/
noncomputable def liquidFractionImproved (T : ℝ) : ℝ :=
  if T < p.Tsol then 0
  else if T < p.Tliq then (T - p.Tsol) / p.ΔT
  else 1

/-- Unfolding identity for `ThermophysicalParams.liquidFractionImproved`. -/
lemma liquidFractionImproved_def (T : ℝ) :
    p.liquidFractionImproved T =
      if T < p.Tsol then 0 else if T < p.Tliq then (T - p.Tsol) / p.ΔT else 1 := by rfl

/-- Solid-region evaluation of `liquidFractionImproved` for $T < T^{\mathrm{sol}}$. -/
lemma liquidFractionImproved_of_lt {T : ℝ} (hT : T < p.Tsol) :
    p.liquidFractionImproved T = 0 := by
  rw [liquidFractionImproved_def, ite_eq_left_iff.mpr fun h ↦ absurd hT h]

/-- Mushy-region evaluation of `liquidFractionImproved` for
$T^{\mathrm{sol}} \le T < T^{\mathrm{liq}}$. -/
lemma liquidFractionImproved_of_mem {T : ℝ} (hlo : p.Tsol ≤ T) (hhi : T < p.Tliq) :
    p.liquidFractionImproved T = (T - p.Tsol) / p.ΔT := by
  rw [liquidFractionImproved_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hlo),
    ite_eq_left_iff.mpr fun h ↦ absurd hhi h]

/-- Liquid-region evaluation of `liquidFractionImproved` for $T \ge T^{\mathrm{liq}}$. -/
lemma liquidFractionImproved_of_ge {T : ℝ} (hT : p.Tliq ≤ T) :
    p.liquidFractionImproved T = 1 := by
  rw [liquidFractionImproved_def,
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (p.hT_lt.le.trans hT)),
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hT)]

/-- Solidus boundary value $\varphi_2(T^{\mathrm{sol}}) = 0$. -/
@[simp] lemma liquidFractionImproved_Tsol : p.liquidFractionImproved p.Tsol = 0 := by
  rw [p.liquidFractionImproved_of_mem le_rfl p.hT_lt]; simp

/-- Liquidus boundary value $\varphi_2(T^{\mathrm{liq}}) = 1$. -/
@[simp] lemma liquidFractionImproved_Tliq : p.liquidFractionImproved p.Tliq = 1 :=
  p.liquidFractionImproved_of_ge le_rfl

/-- Closed-interval linear formula for $\varphi_2(T)$ on
$[T^{\mathrm{sol}}, T^{\mathrm{liq}}]$. -/
lemma liquidFractionImproved_eq_ratio_of_Icc {T : ℝ} (hlo : p.Tsol ≤ T) (hhi : T ≤ p.Tliq) :
    p.liquidFractionImproved T = (T - p.Tsol) / p.ΔT := by
  rcases eq_or_lt_of_le hhi with rfl | hlt
  · rw [liquidFractionImproved_Tliq, ← ΔT_def, div_self p.ΔT_ne_zero]
  · exact p.liquidFractionImproved_of_mem hlo hlt

/-- Bounds $\varphi_2(T) \in [0, 1]$ for all $T \in \mathbb{R}$. -/
lemma liquidFractionImproved_mem_Icc (T : ℝ) : p.liquidFractionImproved T ∈ Icc (0 : ℝ) 1 := by
  by_cases h1 : T < p.Tsol
  · rw [p.liquidFractionImproved_of_lt h1]; exact ⟨le_rfl, zero_le_one⟩
  · push Not at h1
    by_cases h2 : T < p.Tliq
    · rw [p.liquidFractionImproved_of_mem h1 h2]
      exact ⟨div_nonneg (sub_nonneg.mpr h1) p.ΔT_pos.le,
        (div_le_one p.ΔT_pos).mpr (by rw [ΔT_def]; linarith)⟩
    · push Not at h2; rw [p.liquidFractionImproved_of_ge h2]; exact ⟨zero_le_one, le_rfl⟩

/-- Exact closure characterization for the original mushy enthalpy on
$[T^{\mathrm{sol}}, T^{\mathrm{liq}}] \times [0, 1]$. -/
theorem satisfiesEnthalpyClosure_mushyEnthalpyOrig_iff {T φ : ℝ}
    (hTlo : p.Tsol ≤ T) (hThi : T ≤ p.Tliq) (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1) :
    p.SatisfiesEnthalpyClosure φ (p.mushyEnthalpyOrig φ T) ↔ φ = p.liquidFractionOrig T := by
  rw [satisfiesEnthalpyClosure_iff, mushyEnthalpyOrig_def,
    p.liquidFractionOrig_eq_ratio_of_Icc hTlo hThi]
  have hρne : p.densityOfFraction φ ≠ 0 := (p.densityOfFraction_pos hφ0 hφ1).ne'
  have hden_ne : T * (p.ρS - p.ρL) + p.ρL * p.Tliq - p.ρS * p.Tsol ≠ 0 :=
    (p.liquidFractionOrig_denom_pos hTlo hThi).ne'
  have hdiff : p.hliq - p.hsol = p.L + p.Cbar * (p.Tliq - p.Tsol) := by
    rw [hliq_def, ΔT_def]; ring
  rw [hdiff, eq_div_iff hden_ne]
  have hmul : p.densityOfFraction φ *
      (p.Cbar * (T - p.Tsol) + p.hsol + φ * (p.ρL / p.densityOfFraction φ) * p.L - p.hsol) =
      p.densityOfFraction φ * p.Cbar * (T - p.Tsol) + φ * p.ρL * p.L := by
    field_simp [hρne]; ring
  rw [hmul, densityOfFraction_def]
  have hid : ((φ * p.ρL + (1 - φ) * p.ρS) * p.Cbar * (T - p.Tsol) + φ * p.ρL * p.L) -
      φ * p.ρL * (p.L + p.Cbar * (p.Tliq - p.Tsol)) =
      p.Cbar * (p.ρS * (T - p.Tsol) -
        φ * (T * (p.ρS - p.ρL) + p.ρL * p.Tliq - p.ρS * p.Tsol)) := by ring
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hz : p.Cbar * (p.ρS * (T - p.Tsol) -
        φ * (T * (p.ρS - p.ρL) + p.ρL * p.Tliq - p.ρS * p.Tsol)) = 0 := by linarith [hid]
    linarith [(mul_eq_zero.mp hz).resolve_left p.hCbar.ne']
  · have hz : p.Cbar * (p.ρS * (T - p.Tsol) -
        φ * (T * (p.ρS - p.ρL) + p.ρL * p.Tliq - p.ρS * p.Tsol)) = 0 := by
      rw [h, sub_self, mul_zero]
    linarith [hid]

/-- Exact closure characterization for the improved mushy enthalpy on
$[T^{\mathrm{sol}}, T^{\mathrm{liq}}] \times [0, 1]$. -/
theorem satisfiesEnthalpyClosure_mushyEnthalpyImproved_iff {T φ : ℝ}
    (hTlo : p.Tsol ≤ T) (hThi : T ≤ p.Tliq) (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1) :
    p.SatisfiesEnthalpyClosure φ (p.mushyEnthalpyImproved φ T) ↔
      φ = p.liquidFractionImproved T := by
  rw [satisfiesEnthalpyClosure_iff, mushyEnthalpyImproved_def,
    p.liquidFractionImproved_eq_ratio_of_Icc hTlo hThi]
  have hρne : p.densityOfFraction φ ≠ 0 := (p.densityOfFraction_pos hφ0 hφ1).ne'
  have hdiff : p.hliq - p.hsol = p.L + p.Cbar * p.ΔT := by rw [hliq_def]; ring
  rw [hdiff, eq_div_iff p.ΔT_ne_zero]
  have hmul : p.densityOfFraction φ *
      ((p.ρL / p.densityOfFraction φ) * p.Cbar * (T - p.Tsol) + p.hsol +
        φ * (p.ρL / p.densityOfFraction φ) * p.L - p.hsol) =
      p.ρL * p.Cbar * (T - p.Tsol) + φ * p.ρL * p.L := by
    field_simp [hρne]; ring
  rw [hmul]
  have hid : (p.ρL * p.Cbar * (T - p.Tsol) + φ * p.ρL * p.L) - φ * p.ρL * (p.L + p.Cbar * p.ΔT) =
      p.ρL * p.Cbar * ((T - p.Tsol) - φ * p.ΔT) := by ring
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hz : p.ρL * p.Cbar * ((T - p.Tsol) - φ * p.ΔT) = 0 := by linarith [hid]
    linarith [(mul_eq_zero.mp hz).resolve_left (mul_pos p.hρL p.hCbar).ne']
  · have hz : p.ρL * p.Cbar * ((T - p.Tsol) - φ * p.ΔT) = 0 := by rw [h, sub_self, mul_zero]
    linarith [hid]

/-- For equal densities $\rho^{\mathrm{S}} = \rho^{\mathrm{L}}$, the original and improved
liquid fractions agree everywhere. -/
theorem liquidFractionOrig_eq_improved_of_eq_density (hρ : p.ρS = p.ρL) (T : ℝ) :
    p.liquidFractionOrig T = p.liquidFractionImproved T := by
  by_cases h1 : T < p.Tsol
  · rw [p.liquidFractionOrig_of_lt h1, p.liquidFractionImproved_of_lt h1]
  · push Not at h1
    by_cases h2 : T < p.Tliq
    · rw [p.liquidFractionOrig_of_mem h1 h2, p.liquidFractionImproved_of_mem h1 h2, ΔT_def, ← hρ]
      have hden : T * (p.ρS - p.ρS) + p.ρS * p.Tliq - p.ρS * p.Tsol =
          p.ρS * (p.Tliq - p.Tsol) := by ring
      rw [hden, mul_div_mul_left _ _ p.hρS.ne']
    · push Not at h2
      rw [p.liquidFractionOrig_of_ge h2, p.liquidFractionImproved_of_ge h2]

/-- At the symmetric midpoint $T_m$ ($T^{\mathrm{sol}} + T^{\mathrm{liq}} = 2 T_m$),
$\varphi_1(T_m) = \rho^{\mathrm{S}} / (\rho^{\mathrm{S}} + \rho^{\mathrm{L}})$. -/
theorem liquidFractionOrig_midpoint {Tm : ℝ} (hmid : p.Tsol + p.Tliq = 2 * Tm) :
    p.liquidFractionOrig Tm = p.ρS / (p.ρS + p.ρL) := by
  have hlo : p.Tsol ≤ Tm := by linarith [p.hT_lt]
  have hhi : Tm < p.Tliq := by linarith [p.hT_lt]
  rw [p.liquidFractionOrig_of_mem hlo hhi,
    div_eq_div_iff (p.liquidFractionOrig_denom_pos hlo hhi.le).ne' (add_pos p.hρS p.hρL).ne']
  rw [show p.Tliq = 2 * Tm - p.Tsol by linarith]; ring

/-- At the symmetric midpoint $T_m$ ($T^{\mathrm{sol}} + T^{\mathrm{liq}} = 2 T_m$),
$\varphi_2(T_m) = 1/2$, independent of the phase densities. -/
theorem liquidFractionImproved_midpoint {Tm : ℝ} (hmid : p.Tsol + p.Tliq = 2 * Tm) :
    p.liquidFractionImproved Tm = 1 / 2 := by
  rw [p.liquidFractionImproved_of_mem (by linarith [p.hT_lt]) (by linarith [p.hT_lt]), ΔT_def,
    div_eq_div_iff (sub_pos.mpr p.hT_lt).ne' two_ne_zero]; linarith

/-- Whenever $\rho^{\mathrm{S}} \ne \rho^{\mathrm{L}}$, $\varphi_1$ is not affine on
$[T^{\mathrm{sol}}, T^{\mathrm{liq}}]$. -/
theorem liquidFractionOrig_not_affine_of_ne_density (hρ : p.ρS ≠ p.ρL) :
    p.liquidFractionOrig ((p.Tsol + p.Tliq) / 2) ≠
      (p.liquidFractionOrig p.Tsol + p.liquidFractionOrig p.Tliq) / 2 := by
  rw [p.liquidFractionOrig_midpoint (by ring : p.Tsol + p.Tliq = 2 * ((p.Tsol + p.Tliq) / 2)),
    liquidFractionOrig_Tsol, liquidFractionOrig_Tliq]
  intro heq
  have h1 : p.ρS / (p.ρS + p.ρL) = 1 / 2 := by linarith
  rw [div_eq_div_iff (add_pos p.hρS p.hρL).ne' two_ne_zero] at h1
  exact hρ (by linarith)

/-- Continuity of the improved liquid fraction $\varphi_2$ on $\mathbb{R}$. -/
theorem continuous_liquidFractionImproved : Continuous p.liquidFractionImproved := by
  rw [funext p.liquidFractionImproved_def]
  exact continuous_piecewise_three p.hT_lt continuous_const.continuousOn
    ((continuous_id.sub continuous_const).div_const p.ΔT).continuousOn
    continuous_const.continuousOn (by simp) (by rw [← ΔT_def, div_self p.ΔT_ne_zero])

/-- Continuity of the original liquid fraction $\varphi_1$ on $\mathbb{R}$. -/
theorem continuous_liquidFractionOrig : Continuous p.liquidFractionOrig := by
  rw [funext p.liquidFractionOrig_def]
  refine continuous_piecewise_three p.hT_lt continuous_const.continuousOn
    (ContinuousOn.div (continuous_const.mul (continuous_id.sub continuous_const)).continuousOn
      (((continuous_id.mul continuous_const).add continuous_const).sub
        continuous_const).continuousOn
      fun T hT ↦ (p.liquidFractionOrig_denom_pos hT.1 hT.2).ne')
    continuous_const.continuousOn (by simp) ?_
  have hden := p.liquidFractionOrig_denom_pos p.hT_lt.le le_rfl
  rw [show p.Tliq * (p.ρS - p.ρL) + p.ρL * p.Tliq - p.ρS * p.Tsol =
    p.ρS * (p.Tliq - p.Tsol) by ring, div_self (by linarith)]

/-! ### Piecewise Specific Enthalpy Functions -/

/-- Piecewise specific enthalpy $h_1(T)$ for the original low-Mach enthalpy formulation. -/
noncomputable def enthalpyOrig (T : ℝ) : ℝ :=
  if T < p.Tsol then p.CS * (T - p.Tr)
  else if T < p.Tliq then p.mushyEnthalpyOrig (p.liquidFractionOrig T) T
  else p.CL * (T - p.Tliq) + p.hliq

/-- Unfolding identity for `ThermophysicalParams.enthalpyOrig`. -/
lemma enthalpyOrig_def (T : ℝ) :
    p.enthalpyOrig T =
      if T < p.Tsol then p.CS * (T - p.Tr)
      else if T < p.Tliq then p.mushyEnthalpyOrig (p.liquidFractionOrig T) T
      else p.CL * (T - p.Tliq) + p.hliq := by rfl

/-- Solid-region evaluation of `enthalpyOrig` for $T < T^{\mathrm{sol}}$. -/
lemma enthalpyOrig_of_lt {T : ℝ} (hT : T < p.Tsol) : p.enthalpyOrig T = p.CS * (T - p.Tr) := by
  rw [enthalpyOrig_def, ite_eq_left_iff.mpr fun h ↦ absurd hT h]

/-- Mushy-region evaluation of `enthalpyOrig` for $T^{\mathrm{sol}} \le T < T^{\mathrm{liq}}$. -/
lemma enthalpyOrig_of_mem {T : ℝ} (hlo : p.Tsol ≤ T) (hhi : T < p.Tliq) :
    p.enthalpyOrig T = p.mushyEnthalpyOrig (p.liquidFractionOrig T) T := by
  rw [enthalpyOrig_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hlo),
    ite_eq_left_iff.mpr fun h ↦ absurd hhi h]

/-- Liquid-region evaluation of `enthalpyOrig` for $T \ge T^{\mathrm{liq}}$. -/
lemma enthalpyOrig_of_ge {T : ℝ} (hT : p.Tliq ≤ T) :
    p.enthalpyOrig T = p.CL * (T - p.Tliq) + p.hliq := by
  rw [enthalpyOrig_def,
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (p.hT_lt.le.trans hT)),
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hT)]

/-- Solidus boundary value $h_1(T^{\mathrm{sol}}) = h^{\mathrm{sol}}$. -/
@[simp] lemma enthalpyOrig_Tsol : p.enthalpyOrig p.Tsol = p.hsol := by
  rw [p.enthalpyOrig_of_mem le_rfl p.hT_lt, mushyEnthalpyOrig_def, liquidFractionOrig_Tsol]; ring

/-- Liquidus boundary value $h_1(T^{\mathrm{liq}}) = h^{\mathrm{liq}}$. -/
@[simp] lemma enthalpyOrig_Tliq : p.enthalpyOrig p.Tliq = p.hliq := by
  rw [p.enthalpyOrig_of_ge le_rfl]; ring

/-- Piecewise specific enthalpy $h_2(T)$ for the improved low-Mach enthalpy formulation. -/
noncomputable def enthalpyImproved (T : ℝ) : ℝ :=
  if T < p.Tsol then p.CS * (T - p.Tr)
  else if T < p.Tliq then p.mushyEnthalpyImproved (p.liquidFractionImproved T) T
  else p.CL * (T - p.Tliq) + p.hliq

/-- Unfolding identity for `ThermophysicalParams.enthalpyImproved`. -/
lemma enthalpyImproved_def (T : ℝ) :
    p.enthalpyImproved T =
      if T < p.Tsol then p.CS * (T - p.Tr)
      else if T < p.Tliq then p.mushyEnthalpyImproved (p.liquidFractionImproved T) T
      else p.CL * (T - p.Tliq) + p.hliq := by rfl

/-- Solid-region evaluation of `enthalpyImproved` for $T < T^{\mathrm{sol}}$. -/
lemma enthalpyImproved_of_lt {T : ℝ} (hT : T < p.Tsol) :
    p.enthalpyImproved T = p.CS * (T - p.Tr) := by
  rw [enthalpyImproved_def, ite_eq_left_iff.mpr fun h ↦ absurd hT h]

/-- Mushy-region evaluation of `enthalpyImproved` for
$T^{\mathrm{sol}} \le T < T^{\mathrm{liq}}$. -/
lemma enthalpyImproved_of_mem {T : ℝ} (hlo : p.Tsol ≤ T) (hhi : T < p.Tliq) :
    p.enthalpyImproved T = p.mushyEnthalpyImproved (p.liquidFractionImproved T) T := by
  rw [enthalpyImproved_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hlo),
    ite_eq_left_iff.mpr fun h ↦ absurd hhi h]

/-- Liquid-region evaluation of `enthalpyImproved` for $T \ge T^{\mathrm{liq}}$. -/
lemma enthalpyImproved_of_ge {T : ℝ} (hT : p.Tliq ≤ T) :
    p.enthalpyImproved T = p.CL * (T - p.Tliq) + p.hliq := by
  rw [enthalpyImproved_def,
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (p.hT_lt.le.trans hT)),
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hT)]

/-- Solidus boundary value $h_2(T^{\mathrm{sol}}) = h^{\mathrm{sol}}$. -/
@[simp] lemma enthalpyImproved_Tsol : p.enthalpyImproved p.Tsol = p.hsol := by
  rw [p.enthalpyImproved_of_mem le_rfl p.hT_lt, mushyEnthalpyImproved_def,
    liquidFractionImproved_Tsol]; ring

/-- Liquidus boundary value $h_2(T^{\mathrm{liq}}) = h^{\mathrm{liq}}$. -/
@[simp] lemma enthalpyImproved_Tliq : p.enthalpyImproved p.Tliq = p.hliq := by
  rw [p.enthalpyImproved_of_ge le_rfl]; ring

/-- For equal densities $\rho^{\mathrm{S}} = \rho^{\mathrm{L}}$, $h_1$ and $h_2$ agree. -/
theorem enthalpyOrig_eq_improved_of_eq_density (hρ : p.ρS = p.ρL) (T : ℝ) :
    p.enthalpyOrig T = p.enthalpyImproved T := by
  by_cases h1 : T < p.Tsol
  · rw [p.enthalpyOrig_of_lt h1, p.enthalpyImproved_of_lt h1]
  · push Not at h1
    by_cases h2 : T < p.Tliq
    · rw [p.enthalpyOrig_of_mem h1 h2, p.enthalpyImproved_of_mem h1 h2,
        mushyEnthalpyOrig_def, mushyEnthalpyImproved_def,
        p.liquidFractionOrig_eq_improved_of_eq_density hρ T,
        p.densityOfFraction_eq_of_eq_density hρ, ← hρ, div_self p.hρS.ne']; ring
    · push Not at h2; rw [p.enthalpyOrig_of_ge h2, p.enthalpyImproved_of_ge h2]

private lemma continuous_densityOfFraction_comp {φ : ℝ → ℝ} (hφ : Continuous φ) :
    Continuous (fun T ↦ p.densityOfFraction (φ T)) := by
  have heq : (fun T ↦ p.densityOfFraction (φ T)) =
      fun T ↦ φ T * p.ρL + (1 - φ T) * p.ρS :=
    funext fun T ↦ p.densityOfFraction_def (φ T)
  rw [heq]
  exact (hφ.mul continuous_const).add ((continuous_const.sub hφ).mul continuous_const)

/-- Continuity of the original specific enthalpy $h_1$ on $\mathbb{R}$. -/
theorem continuous_enthalpyOrig : Continuous p.enthalpyOrig := by
  rw [funext p.enthalpyOrig_def]
  refine continuous_piecewise_three p.hT_lt
    (continuous_const.mul (continuous_id.sub continuous_const)).continuousOn ?_
    ((continuous_const.mul (continuous_id.sub continuous_const)).add
      continuous_const).continuousOn
    (by rw [mushyEnthalpyOrig_def, liquidFractionOrig_Tsol, hsol_def]; ring)
    (by rw [mushyEnthalpyOrig_def, liquidFractionOrig_Tliq, densityOfFraction_one,
      div_self p.hρL.ne', hliq_def, ΔT_def]; ring)
  have hρ_cont := p.continuous_densityOfFraction_comp p.continuous_liquidFractionOrig
  have hρ_ne : ∀ T ∈ Icc p.Tsol p.Tliq,
      p.densityOfFraction (p.liquidFractionOrig T) ≠ 0 := fun T _ ↦
    (p.densityOfFraction_pos (p.liquidFractionOrig_mem_Icc T).1
      (p.liquidFractionOrig_mem_Icc T).2).ne'
  have heq : EqOn (fun T ↦ p.mushyEnthalpyOrig (p.liquidFractionOrig T) T)
      (fun T ↦ p.Cbar * (T - p.Tsol) + p.hsol +
        p.liquidFractionOrig T * (p.ρL / p.densityOfFraction (p.liquidFractionOrig T)) * p.L)
      (Icc p.Tsol p.Tliq) := fun T _ ↦ p.mushyEnthalpyOrig_def (p.liquidFractionOrig T) T
  refine ContinuousOn.congr ?_ heq.symm
  exact ContinuousOn.add
    ((continuous_const.mul (continuous_id.sub continuous_const)).add
      continuous_const).continuousOn
    ((p.continuous_liquidFractionOrig.continuousOn.mul
      (continuous_const.continuousOn.div hρ_cont.continuousOn hρ_ne)).mul
      continuous_const.continuousOn)

/-- Continuity of the improved specific enthalpy $h_2$ on $\mathbb{R}$. -/
theorem continuous_enthalpyImproved : Continuous p.enthalpyImproved := by
  rw [funext p.enthalpyImproved_def]
  refine continuous_piecewise_three p.hT_lt
    (continuous_const.mul (continuous_id.sub continuous_const)).continuousOn ?_
    ((continuous_const.mul (continuous_id.sub continuous_const)).add
      continuous_const).continuousOn
    (by rw [mushyEnthalpyImproved_def, liquidFractionImproved_Tsol, hsol_def]; ring)
    (by rw [mushyEnthalpyImproved_def, liquidFractionImproved_Tliq, densityOfFraction_one,
      div_self p.hρL.ne', hliq_def, ΔT_def]; ring)
  have hρ_cont := p.continuous_densityOfFraction_comp p.continuous_liquidFractionImproved
  have hρ_ne : ∀ T ∈ Icc p.Tsol p.Tliq,
      p.densityOfFraction (p.liquidFractionImproved T) ≠ 0 := fun T _ ↦
    (p.densityOfFraction_pos (p.liquidFractionImproved_mem_Icc T).1
      (p.liquidFractionImproved_mem_Icc T).2).ne'
  have hfrac : ContinuousOn
      (fun T ↦ p.ρL / p.densityOfFraction (p.liquidFractionImproved T)) (Icc p.Tsol p.Tliq) :=
    continuous_const.continuousOn.div hρ_cont.continuousOn hρ_ne
  have heq : EqOn (fun T ↦ p.mushyEnthalpyImproved (p.liquidFractionImproved T) T)
      (fun T ↦ (p.ρL / p.densityOfFraction (p.liquidFractionImproved T)) * p.Cbar * (T - p.Tsol) +
        p.hsol + p.liquidFractionImproved T *
          (p.ρL / p.densityOfFraction (p.liquidFractionImproved T)) * p.L)
      (Icc p.Tsol p.Tliq) := fun T _ ↦
    p.mushyEnthalpyImproved_def (p.liquidFractionImproved T) T
  refine ContinuousOn.congr ?_ heq.symm
  exact ContinuousOn.add
    (((hfrac.mul continuous_const.continuousOn).mul
      (continuous_id.sub continuous_const).continuousOn).add continuous_const.continuousOn)
    ((p.continuous_liquidFractionImproved.continuousOn.mul hfrac).mul
      continuous_const.continuousOn)

end ThermophysicalParams

end Papers.arxiv_2608_00960
