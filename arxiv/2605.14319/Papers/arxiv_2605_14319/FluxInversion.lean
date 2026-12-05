module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wilten Nicola, Sue Ann Campbell,
   "Approximate Macroscopic Dynamics of Spiking Neural Networks Based on Solutions to the
   Transport Equation", arXiv:2605.14319 (v1), https://arxiv.org/abs/2605.14319v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_14319.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Invertibility of the Constant-Input Flux Operator

This module formalizes the constant-current boundary flux operator `R` and its explicit inverse
`R⁻¹` for one-dimensional integrate-and-fire populations in the excitation-driven regime,
establishing periodicity, open-interval bijection between `(0, Ω(I)⁻¹)` and `(vReset, vThr)`,
mutual inversion, linearity, positivity, and total integral preservation.

## Main declarations

- `Papers.arxiv_2605_14319.constBoundaryCharacteristic`: constant-current boundary
  characteristic `ṽ(t) = g⁻¹(mod(-Ω(I) * t, 1))`.
- `Papers.arxiv_2605_14319.fluxOperator`: boundary flux operator `R(ρ₀)(t)`.
- `Papers.arxiv_2605_14319.invTimeMap`: inverse characteristic time map
  `t⁻¹(v) = (1 - g(v)) / Ω(I)` repairing the sign in the source paper.
- `Papers.arxiv_2605_14319.invFluxOperator`: inverse flux operator `R⁻¹(z)(v)`.

## Source correspondence

- `main.tex` (`arXiv:2605.14319v1`): "Invertibility of the Flux
  for an Initial Density" and Materials and Methods Figure 2.

## Formalization Notes

Equations 42 (`main.tex:321`) and `\label{eqfr1}` (`main.tex:431`) write
`t⁻¹(v) = (g(v) - 1) / Ω(I)`, which lies in `[-Ω(I)⁻¹, 0]` rather than `[0, Ω(I)⁻¹]`; this
module uses the repaired sign `(1 - g(v)) / Ω(I)` (see `README.md#formalization-notes`).
-/

namespace Papers.arxiv_2605_14319

open MeasureTheory Set intervalIntegral

public section

/-- Constant-current boundary characteristic
`ṽ(t) = g⁻¹(mod(-Ω(I) * t, 1))` tracing a neuron firing at time `t` back to its initial
voltage at `t = 0`. -/
noncomputable def constBoundaryCharacteristic (F : ℝ → ℝ) (vReset vThr I t : ℝ) : ℝ :=
  invPhaseTransform F vReset vThr I (modOne (-oscillationRate F vReset vThr I * t))

theorem constBoundaryCharacteristic_def (F : ℝ → ℝ) (vReset vThr I t : ℝ) :
    constBoundaryCharacteristic F vReset vThr I t =
      invPhaseTransform F vReset vThr I (modOne (-oscillationRate F vReset vThr I * t)) := by
  rfl

@[simp]
theorem constBoundaryCharacteristic_apply (F : ℝ → ℝ) (vReset vThr I t : ℝ) :
    constBoundaryCharacteristic F vReset vThr I t =
      invPhaseTransform F vReset vThr I (modOne (-oscillationRate F vReset vThr I * t)) := by
  rfl

/-- Constant-current boundary flux operator `R(ρ₀)(t) = ρ₀(ṽ(t)) * (F(ṽ(t)) + I)` mapping an
initial voltage density `ρ₀` on `[vReset, vThr]` to a time-periodic firing rate. -/
noncomputable def fluxOperator (F : ℝ → ℝ) (vReset vThr I : ℝ) (ρ₀ : ℝ → ℝ) (t : ℝ) : ℝ :=
  ρ₀ (constBoundaryCharacteristic F vReset vThr I t) *
    (F (constBoundaryCharacteristic F vReset vThr I t) + I)

theorem fluxOperator_def (F : ℝ → ℝ) (vReset vThr I : ℝ) (ρ₀ : ℝ → ℝ) :
    fluxOperator F vReset vThr I ρ₀ = fun t ↦
      ρ₀ (constBoundaryCharacteristic F vReset vThr I t) *
        (F (constBoundaryCharacteristic F vReset vThr I t) + I) := by
  rfl

@[simp]
theorem fluxOperator_apply (F : ℝ → ℝ) (vReset vThr I : ℝ) (ρ₀ : ℝ → ℝ) (t : ℝ) :
    fluxOperator F vReset vThr I ρ₀ t =
      ρ₀ (constBoundaryCharacteristic F vReset vThr I t) *
        (F (constBoundaryCharacteristic F vReset vThr I t) + I) := by
  rfl

/-- Repaired inverse characteristic time map `t⁻¹(v) = (1 - g(v)) / Ω(I)` mapping `[vReset, vThr]`
onto `[0, Ω(I)⁻¹]`. -/
noncomputable def invTimeMap (F : ℝ → ℝ) (vReset vThr I v : ℝ) : ℝ :=
  (1 - phaseTransform F vReset vThr I v) / oscillationRate F vReset vThr I

theorem invTimeMap_def (F : ℝ → ℝ) (vReset vThr I v : ℝ) :
    invTimeMap F vReset vThr I v =
      (1 - phaseTransform F vReset vThr I v) / oscillationRate F vReset vThr I := by
  rfl

@[simp]
theorem invTimeMap_apply (F : ℝ → ℝ) (vReset vThr I v : ℝ) :
    invTimeMap F vReset vThr I v =
      (1 - phaseTransform F vReset vThr I v) / oscillationRate F vReset vThr I := by
  rfl

/-- Inverse flux operator `R⁻¹(z)(v) = z(t⁻¹(v)) / (F(v) + I)` recovering an initial voltage
density on `[vReset, vThr]` from a target firing rate `z` on `[0, Ω(I)⁻¹]`. -/
noncomputable def invFluxOperator (F : ℝ → ℝ) (vReset vThr I : ℝ) (z : ℝ → ℝ) (v : ℝ) : ℝ :=
  z (invTimeMap F vReset vThr I v) / (F v + I)

theorem invFluxOperator_def (F : ℝ → ℝ) (vReset vThr I : ℝ) (z : ℝ → ℝ) :
    invFluxOperator F vReset vThr I z = fun v ↦ z (invTimeMap F vReset vThr I v) / (F v + I) := by
  rfl

@[simp]
theorem invFluxOperator_apply (F : ℝ → ℝ) (vReset vThr I : ℝ) (z : ℝ → ℝ) (v : ℝ) :
    invFluxOperator F vReset vThr I z v = z (invTimeMap F vReset vThr I v) / (F v + I) := by
  rfl

/-! ### Periodicity and Endpoint Values -/

/-- The constant-current boundary characteristic is periodic with period `Ω(I)⁻¹`. -/
theorem constBoundaryCharacteristic_period {F : ℝ → ℝ} {vReset vThr I : ℝ}
    (hv : vReset < vThr) (hF : ContinuousOn F (Icc vReset vThr))
    (hex : IsExcitationDriven F vReset vThr I) (t : ℝ) :
    constBoundaryCharacteristic F vReset vThr I (t + (oscillationRate F vReset vThr I)⁻¹) =
      constBoundaryCharacteristic F vReset vThr I t := by
  have hΩ_ne : oscillationRate F vReset vThr I ≠ 0 := (oscillationRate_pos hv hF hex).ne'
  rw [constBoundaryCharacteristic_def, constBoundaryCharacteristic_def]
  have harg : -oscillationRate F vReset vThr I * (t + (oscillationRate F vReset vThr I)⁻¹) =
      -oscillationRate F vReset vThr I * t - ((1 : ℤ) : ℝ) := by
    field_simp [hΩ_ne]
    ring
  rw [harg, modOne_sub_int]

/-- The constant-current flux operator produces a periodic firing rate of period `Ω(I)⁻¹`. -/
theorem fluxOperator_period {F : ℝ → ℝ} {vReset vThr I : ℝ} (ρ₀ : ℝ → ℝ)
    (hv : vReset < vThr) (hF : ContinuousOn F (Icc vReset vThr))
    (hex : IsExcitationDriven F vReset vThr I) (t : ℝ) :
    fluxOperator F vReset vThr I ρ₀ (t + (oscillationRate F vReset vThr I)⁻¹) =
      fluxOperator F vReset vThr I ρ₀ t := by
  simp only [fluxOperator_apply, constBoundaryCharacteristic_period hv hF hex]

/-- `ṽ(t)` always takes values in `[vReset, vThr]`. -/
theorem constBoundaryCharacteristic_mem_Icc (F : ℝ → ℝ) {vReset vThr I : ℝ}
    (hv : vReset < vThr) (hF : ContinuousOn F (Icc vReset vThr))
    (hex : IsExcitationDriven F vReset vThr I) (t : ℝ) :
    constBoundaryCharacteristic F vReset vThr I t ∈ Icc vReset vThr := by
  rw [constBoundaryCharacteristic_def]
  exact invPhaseTransform_mem_Icc hv hF hex
    ⟨modOne_nonneg _, (modOne_lt_one _).le⟩

/-- At `t = 0`, the boundary characteristic starts at `vReset`. -/
theorem constBoundaryCharacteristic_zero {F : ℝ → ℝ} {vReset vThr I : ℝ}
    (hv : vReset < vThr) (hF : ContinuousOn F (Icc vReset vThr))
    (hex : IsExcitationDriven F vReset vThr I) :
    constBoundaryCharacteristic F vReset vThr I 0 = vReset := by
  rw [constBoundaryCharacteristic_def, mul_zero, modOne_zero,
    invPhaseTransform_zero hv hF hex]

/-- Value of `t⁻¹` at the reset voltage `vReset`. -/
theorem invTimeMap_left {F : ℝ → ℝ} {vReset vThr I : ℝ} :
    invTimeMap F vReset vThr I vReset = (oscillationRate F vReset vThr I)⁻¹ := by
  simp [phaseTransform_left, one_div]

/-- Value of `t⁻¹` at the threshold voltage `vThr`. -/
theorem invTimeMap_right {F : ℝ → ℝ} {vReset vThr I : ℝ}
    (hv : vReset < vThr) (hF : ContinuousOn F (Icc vReset vThr))
    (hex : IsExcitationDriven F vReset vThr I) :
    invTimeMap F vReset vThr I vThr = 0 := by
  simp [phaseTransform_right hv hF hex]

/-! ### Open-Interval Bijection Between `(0, Ω(I)⁻¹)` and `(vReset, vThr)` -/

private lemma oscillationRate_mul_mem_Ioo {F : ℝ → ℝ} {vReset vThr I t : ℝ}
    (hv : vReset < vThr) (hF : ContinuousOn F (Icc vReset vThr))
    (hex : IsExcitationDriven F vReset vThr I)
    (ht : t ∈ Ioo 0 (oscillationRate F vReset vThr I)⁻¹) :
    oscillationRate F vReset vThr I * t ∈ Ioo (0 : ℝ) 1 := by
  have hΩ_pos : 0 < oscillationRate F vReset vThr I := oscillationRate_pos hv hF hex
  refine ⟨mul_pos hΩ_pos ht.1, ?_⟩
  calc oscillationRate F vReset vThr I * t
      < oscillationRate F vReset vThr I * (oscillationRate F vReset vThr I)⁻¹ :=
        mul_lt_mul_of_pos_left ht.2 hΩ_pos
    _ = 1 := mul_inv_cancel₀ hΩ_pos.ne'

/-- On the open period `(0, Ω(I)⁻¹)`, the wraparound simplifies to `1 - Ω(I) * t`. -/
theorem constBoundaryCharacteristic_eq_of_mem_Ioo {F : ℝ → ℝ} {vReset vThr I t : ℝ}
    (hv : vReset < vThr) (hF : ContinuousOn F (Icc vReset vThr))
    (hex : IsExcitationDriven F vReset vThr I)
    (ht : t ∈ Ioo 0 (oscillationRate F vReset vThr I)⁻¹) :
    constBoundaryCharacteristic F vReset vThr I t =
      invPhaseTransform F vReset vThr I (1 - oscillationRate F vReset vThr I * t) := by
  have hx := oscillationRate_mul_mem_Ioo hv hF hex ht
  rw [constBoundaryCharacteristic_def, neg_mul, modOne_neg_of_mem_Ioo hx.1 hx.2]

/-- `ṽ` maps `(0, Ω(I)⁻¹)` into `(vReset, vThr)`. -/
theorem constBoundaryCharacteristic_mem_Ioo {F : ℝ → ℝ} {vReset vThr I t : ℝ}
    (hv : vReset < vThr) (hF : ContinuousOn F (Icc vReset vThr))
    (hex : IsExcitationDriven F vReset vThr I)
    (ht : t ∈ Ioo 0 (oscillationRate F vReset vThr I)⁻¹) :
    constBoundaryCharacteristic F vReset vThr I t ∈ Ioo vReset vThr := by
  have hx := oscillationRate_mul_mem_Ioo hv hF hex ht
  rw [constBoundaryCharacteristic_eq_of_mem_Ioo hv hF hex ht]
  exact invPhaseTransform_mem_Ioo hv hF hex ⟨by linarith [hx.2], by linarith [hx.1]⟩

/-- `t⁻¹` maps `(vReset, vThr)` into `(0, Ω(I)⁻¹)`. -/
theorem invTimeMap_mem_Ioo {F : ℝ → ℝ} {vReset vThr I v : ℝ}
    (hv : vReset < vThr) (hF : ContinuousOn F (Icc vReset vThr))
    (hex : IsExcitationDriven F vReset vThr I) (hv_mem : v ∈ Ioo vReset vThr) :
    invTimeMap F vReset vThr I v ∈ Ioo 0 (oscillationRate F vReset vThr I)⁻¹ := by
  have hΩ_pos : 0 < oscillationRate F vReset vThr I := oscillationRate_pos hv hF hex
  have hmono := phaseTransform_strictMonoOn hv hF hex
  have hg0 : 0 < phaseTransform F vReset vThr I v := by
    rw [← phaseTransform_left F vReset vThr I]
    exact hmono (left_mem_Icc.mpr hv.le) (Ioo_subset_Icc_self hv_mem) hv_mem.1
  have hg1 : phaseTransform F vReset vThr I v < 1 := by
    rw [← phaseTransform_right hv hF hex]
    exact hmono (Ioo_subset_Icc_self hv_mem) (right_mem_Icc.mpr hv.le) hv_mem.2
  rw [invTimeMap_def]
  refine ⟨div_pos (by linarith) hΩ_pos, ?_⟩
  rw [div_lt_iff₀ hΩ_pos, inv_mul_cancel₀ hΩ_pos.ne']
  linarith

/-- `t⁻¹` maps `[vReset, vThr]` into `[0, Ω(I)⁻¹]`. -/
theorem invTimeMap_mem_Icc {F : ℝ → ℝ} {vReset vThr I v : ℝ}
    (hv : vReset < vThr) (hF : ContinuousOn F (Icc vReset vThr))
    (hex : IsExcitationDriven F vReset vThr I) (hv_mem : v ∈ Icc vReset vThr) :
    invTimeMap F vReset vThr I v ∈ Icc 0 (oscillationRate F vReset vThr I)⁻¹ := by
  have hΩ_pos : 0 < oscillationRate F vReset vThr I := oscillationRate_pos hv hF hex
  have hg_mem := phaseTransform_mem_Icc hv hF hex hv_mem
  rw [invTimeMap_def]
  refine ⟨div_nonneg (by linarith [hg_mem.2]) hΩ_pos.le, ?_⟩
  rw [div_le_iff₀ hΩ_pos, inv_mul_cancel₀ hΩ_pos.ne']
  linarith [hg_mem.1]

/-- Left inverse relation `t⁻¹(ṽ(t)) = t` for `t ∈ (0, Ω(I)⁻¹)`. -/
theorem invTimeMap_constBoundaryCharacteristic {F : ℝ → ℝ} {vReset vThr I t : ℝ}
    (hv : vReset < vThr) (hF : ContinuousOn F (Icc vReset vThr))
    (hex : IsExcitationDriven F vReset vThr I)
    (ht : t ∈ Ioo 0 (oscillationRate F vReset vThr I)⁻¹) :
    invTimeMap F vReset vThr I (constBoundaryCharacteristic F vReset vThr I t) = t := by
  have hΩ_pos : 0 < oscillationRate F vReset vThr I := oscillationRate_pos hv hF hex
  have hx := oscillationRate_mul_mem_Ioo hv hF hex ht
  have hu : 1 - oscillationRate F vReset vThr I * t ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [hx.2], by linarith [hx.1]⟩
  rw [constBoundaryCharacteristic_eq_of_mem_Ioo hv hF hex ht, invTimeMap_def,
    phaseTransform_invPhaseTransform hv hF hex hu]
  field_simp [hΩ_pos.ne']
  ring

/-- Right inverse relation `ṽ(t⁻¹(v)) = v` for `v ∈ (vReset, vThr)`. -/
theorem constBoundaryCharacteristic_invTimeMap {F : ℝ → ℝ} {vReset vThr I v : ℝ}
    (hv : vReset < vThr) (hF : ContinuousOn F (Icc vReset vThr))
    (hex : IsExcitationDriven F vReset vThr I) (hv_mem : v ∈ Ioo vReset vThr) :
    constBoundaryCharacteristic F vReset vThr I (invTimeMap F vReset vThr I v) = v := by
  have hΩ_pos : 0 < oscillationRate F vReset vThr I := oscillationRate_pos hv hF hex
  have ht_mem := invTimeMap_mem_Ioo hv hF hex hv_mem
  rw [constBoundaryCharacteristic_eq_of_mem_Ioo hv hF hex ht_mem, invTimeMap_def]
  have harg : 1 - oscillationRate F vReset vThr I *
      ((1 - phaseTransform F vReset vThr I v) / oscillationRate F vReset vThr I) =
      phaseTransform F vReset vThr I v := by
    field_simp [hΩ_pos.ne']
    ring
  rw [harg, invPhaseTransform_phaseTransform hv hF hex (Ioo_subset_Icc_self hv_mem)]

/-! ### Mutual Inversion of `R` and `R⁻¹` -/

/-- `R` is a right inverse to `R⁻¹` on `(0, Ω(I)⁻¹)`: `R(R⁻¹(z))(t) = z(t)`. -/
theorem fluxOperator_invFluxOperator {F : ℝ → ℝ} {vReset vThr I : ℝ} (z : ℝ → ℝ)
    (hv : vReset < vThr) (hF : ContinuousOn F (Icc vReset vThr))
    (hex : IsExcitationDriven F vReset vThr I)
    {t : ℝ} (ht : t ∈ Ioo 0 (oscillationRate F vReset vThr I)⁻¹) :
    fluxOperator F vReset vThr I (invFluxOperator F vReset vThr I z) t = z t := by
  have hv_mem : constBoundaryCharacteristic F vReset vThr I t ∈ Icc vReset vThr :=
    Ioo_subset_Icc_self (constBoundaryCharacteristic_mem_Ioo hv hF hex ht)
  have hpos : F (constBoundaryCharacteristic F vReset vThr I t) + I ≠ 0 :=
    (hex _ hv_mem).ne'
  rw [fluxOperator_apply, invFluxOperator_apply,
    invTimeMap_constBoundaryCharacteristic hv hF hex ht, div_mul_cancel₀ _ hpos]

/-- `R⁻¹` is a left inverse to `R` on `(vReset, vThr)`: `R⁻¹(R(ρ₀))(v) = ρ₀(v)`. -/
theorem invFluxOperator_fluxOperator {F : ℝ → ℝ} {vReset vThr I : ℝ} (ρ₀ : ℝ → ℝ)
    (hv : vReset < vThr) (hF : ContinuousOn F (Icc vReset vThr))
    (hex : IsExcitationDriven F vReset vThr I)
    {v : ℝ} (hv_mem : v ∈ Ioo vReset vThr) :
    invFluxOperator F vReset vThr I (fluxOperator F vReset vThr I ρ₀) v = ρ₀ v := by
  have hpos : F v + I ≠ 0 := (hex v (Ioo_subset_Icc_self hv_mem)).ne'
  rw [invFluxOperator_apply, fluxOperator_apply,
    constBoundaryCharacteristic_invTimeMap hv hF hex hv_mem, mul_div_cancel_right₀ _ hpos]

/-! ### Linearity, Positivity, and Integral Preservation -/

/-- Additivity of the constant-current flux operator `R`. -/
theorem fluxOperator_add (F : ℝ → ℝ) (vReset vThr I : ℝ) (ρ₁ ρ₂ : ℝ → ℝ) (t : ℝ) :
    fluxOperator F vReset vThr I (ρ₁ + ρ₂) t =
      fluxOperator F vReset vThr I ρ₁ t + fluxOperator F vReset vThr I ρ₂ t := by
  simp only [fluxOperator_apply, Pi.add_apply, add_mul]

/-- Scalar homogeneity of the constant-current flux operator `R`. -/
theorem fluxOperator_smul (F : ℝ → ℝ) (vReset vThr I c : ℝ) (ρ₀ : ℝ → ℝ) (t : ℝ) :
    fluxOperator F vReset vThr I (c • ρ₀) t = c * fluxOperator F vReset vThr I ρ₀ t := by
  simp only [fluxOperator_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]

/-- Additivity of the inverse flux operator `R⁻¹`. -/
theorem invFluxOperator_add (F : ℝ → ℝ) (vReset vThr I : ℝ) (z₁ z₂ : ℝ → ℝ) (v : ℝ) :
    invFluxOperator F vReset vThr I (z₁ + z₂) v =
      invFluxOperator F vReset vThr I z₁ v + invFluxOperator F vReset vThr I z₂ v := by
  simp only [invFluxOperator_apply, Pi.add_apply, add_div]

/-- Scalar homogeneity of the inverse flux operator `R⁻¹`. -/
theorem invFluxOperator_smul (F : ℝ → ℝ) (vReset vThr I c : ℝ) (z : ℝ → ℝ) (v : ℝ) :
    invFluxOperator F vReset vThr I (c • z) v = c * invFluxOperator F vReset vThr I z v := by
  simp only [invFluxOperator_apply, Pi.smul_apply, smul_eq_mul, mul_div_assoc]

/-- `R` maps nonnegative densities on `[vReset, vThr]` to nonnegative firing rates. -/
theorem fluxOperator_nonneg {F : ℝ → ℝ} {vReset vThr I : ℝ} {ρ₀ : ℝ → ℝ}
    (hv : vReset < vThr) (hF : ContinuousOn F (Icc vReset vThr))
    (hex : IsExcitationDriven F vReset vThr I)
    (hρ : ∀ v ∈ Icc vReset vThr, 0 ≤ ρ₀ v) (t : ℝ) :
    0 ≤ fluxOperator F vReset vThr I ρ₀ t := by
  have hv_mem := constBoundaryCharacteristic_mem_Icc F hv hF hex t
  exact mul_nonneg (hρ _ hv_mem) (hex _ hv_mem).le

/-- `R⁻¹` maps firing rates nonnegative on `[0, Ω(I)⁻¹]` to densities nonnegative on
`[vReset, vThr]`. -/
theorem invFluxOperator_nonneg_on_Icc {F : ℝ → ℝ} {vReset vThr I : ℝ} {z : ℝ → ℝ}
    (hv : vReset < vThr) (hF : ContinuousOn F (Icc vReset vThr))
    (hex : IsExcitationDriven F vReset vThr I)
    (hz : ∀ t ∈ Icc 0 (oscillationRate F vReset vThr I)⁻¹, 0 ≤ z t)
    {v : ℝ} (hv_mem : v ∈ Icc vReset vThr) :
    0 ≤ invFluxOperator F vReset vThr I z v :=
  div_nonneg (hz _ (invTimeMap_mem_Icc hv hF hex hv_mem)) (hex v hv_mem).le

/-- `R⁻¹` maps firing rates nonnegative on `(0, Ω(I)⁻¹)` to densities nonnegative on
`(vReset, vThr)`. -/
theorem invFluxOperator_nonneg {F : ℝ → ℝ} {vReset vThr I : ℝ} {z : ℝ → ℝ}
    (hv : vReset < vThr) (hF : ContinuousOn F (Icc vReset vThr))
    (hex : IsExcitationDriven F vReset vThr I)
    (hz : ∀ t ∈ Ioo 0 (oscillationRate F vReset vThr I)⁻¹, 0 ≤ z t)
    {v : ℝ} (hv_mem : v ∈ Ioo vReset vThr) :
    0 ≤ invFluxOperator F vReset vThr I z v :=
  div_nonneg (hz _ (invTimeMap_mem_Ioo hv hF hex hv_mem))
    (hex v (Ioo_subset_Icc_self hv_mem)).le

/-- Total integral (mass) preservation for `R`:
`∫_0^{Ω(I)⁻¹} R(ρ₀)(t) dt = ∫_{vReset}^{vThr} ρ₀(v) dv`. -/
theorem integral_fluxOperator {F : ℝ → ℝ} {vReset vThr I : ℝ} {ρ₀ : ℝ → ℝ}
    (hv : vReset < vThr) (hF : ContinuousOn F (Icc vReset vThr))
    (hex : IsExcitationDriven F vReset vThr I) (hρ : ContinuousOn ρ₀ (Icc vReset vThr)) :
    (∫ t in (0 : ℝ)..(oscillationRate F vReset vThr I)⁻¹,
        fluxOperator F vReset vThr I ρ₀ t) =
      ∫ v in vReset..vThr, ρ₀ v := by
  have hΩ_pos : 0 < oscillationRate F vReset vThr I := oscillationRate_pos hv hF hex
  have hΩ_ne : oscillationRate F vReset vThr I ≠ 0 := hΩ_pos.ne'
  let Ω := oscillationRate F vReset vThr I
  let ginv := invPhaseTransform F vReset vThr I
  have h_eq_Ioo :
      (Ioo (0 : ℝ) Ω⁻¹).EqOn (fluxOperator F vReset vThr I ρ₀)
        (fun t ↦ ρ₀ (ginv (1 - Ω * t)) * (F (ginv (1 - Ω * t)) + I)) := by
    intro t ht
    rw [fluxOperator_apply, constBoundaryCharacteristic_eq_of_mem_Ioo hv hF hex ht]
  have h1 :
      (∫ t in (0 : ℝ)..Ω⁻¹, fluxOperator F vReset vThr I ρ₀ t) =
        ∫ t in (0 : ℝ)..Ω⁻¹, ρ₀ (ginv (1 - Ω * t)) * (F (ginv (1 - Ω * t)) + I) :=
    integral_congr_Ioo_of_le (inv_pos.mpr hΩ_pos).le h_eq_Ioo
  have h2 :
      (∫ t in (0 : ℝ)..Ω⁻¹, ρ₀ (ginv (1 - Ω * t)) * (F (ginv (1 - Ω * t)) + I)) =
        ∫ u in (0 : ℝ)..1, ρ₀ (ginv u) * ((F (ginv u) + I) / Ω) := by
    let φ : ℝ → ℝ := fun u ↦ ρ₀ (ginv u) * ((F (ginv u) + I) / Ω)
    let ψ : ℝ → ℝ := fun t ↦ 1 - Ω * t
    have hmul :
        (∫ t in (0 : ℝ)..Ω⁻¹, (φ ∘ ψ) t * (fun _ ↦ -Ω) t) =
          ∫ u in ψ 0..ψ Ω⁻¹, φ u := by
      refine integral_comp_mul_deriv_of_deriv_nonpos ?_ ?_ ?_
      · exact (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn
      · intro t _
        have hd : HasDerivAt ψ (0 - Ω * 1) t :=
          (hasDerivAt_const t 1).sub ((hasDerivAt_id t).const_mul Ω)
        simpa using hd
      · intro _ _
        linarith
    have h_integrand :
        (fun t ↦ ρ₀ (ginv (1 - Ω * t)) * (F (ginv (1 - Ω * t)) + I)) =
          fun t ↦ -((φ ∘ ψ) t * (fun _ ↦ -Ω) t) := by
      ext t
      simp only [Function.comp_apply, φ, ψ]
      rw [mul_neg, neg_neg, mul_assoc, div_mul_cancel₀ _ hΩ_ne]
    rw [h_integrand, intervalIntegral.integral_neg, hmul]
    have ha : ψ 0 = 1 := by simp [ψ]
    have hb : ψ Ω⁻¹ = 0 := by
      dsimp only [ψ, Ω]
      rw [mul_inv_cancel₀ hΩ_ne, sub_self]
    rw [ha, hb, integral_symm, neg_neg]
  have h3 :
      (∫ u in (0 : ℝ)..1, ρ₀ (ginv u) * ((F (ginv u) + I) / Ω)) =
        ∫ v in vReset..vThr, ρ₀ v := by
    have h_img : ginv '' uIcc (0 : ℝ) 1 ⊆ Icc vReset vThr := by
      rintro _ ⟨u, hu, rfl⟩
      rw [uIcc_of_le zero_le_one] at hu
      exact invPhaseTransform_mem_Icc hv hF hex hu
    have hsub :
        (∫ u in (0 : ℝ)..1,
            (ρ₀ ∘ ginv) u * (fun u' ↦ (F (ginv u') + I) / Ω) u) =
          ∫ v in ginv 0..ginv 1, ρ₀ v := by
      refine integral_comp_mul_deriv'' ?_ ?_ ?_ (hρ.mono h_img)
      · rw [uIcc_of_le zero_le_one]
        exact invPhaseTransform_continuousOn hv hF hex
      · intro u hu
        rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at hu
        exact (hasDerivAt_invPhaseTransform hv hF hex hu).hasDerivWithinAt
      · rw [uIcc_of_le zero_le_one]
        have hginv_cont := invPhaseTransform_continuousOn hv hF hex
        have hF_comp : ContinuousOn (fun u ↦ F (ginv u) + I) (Icc (0 : ℝ) 1) :=
          (hF.comp hginv_cont (fun u hu ↦ invPhaseTransform_mem_Icc hv hF hex hu)).add
            continuousOn_const
        exact hF_comp.div_const Ω
    simpa [ginv, invPhaseTransform_zero hv hF hex, invPhaseTransform_one hv hF hex] using hsub
  exact h1.trans (h2.trans h3)

/-- Total integral (mass) preservation for `R⁻¹`:
`∫_{vReset}^{vThr} R⁻¹(z)(v) dv = ∫_0^{Ω(I)⁻¹} z(t) dt`. -/
theorem integral_invFluxOperator {F : ℝ → ℝ} {vReset vThr I : ℝ} {z : ℝ → ℝ}
    (hv : vReset < vThr) (hF : ContinuousOn F (Icc vReset vThr))
    (hex : IsExcitationDriven F vReset vThr I)
    (hz : ContinuousOn z (Icc 0 (oscillationRate F vReset vThr I)⁻¹)) :
    (∫ v in vReset..vThr, invFluxOperator F vReset vThr I z v) =
      ∫ t in (0 : ℝ)..(oscillationRate F vReset vThr I)⁻¹, z t := by
  have hΩ_pos : 0 < oscillationRate F vReset vThr I := oscillationRate_pos hv hF hex
  have hΩ_ne : oscillationRate F vReset vThr I ≠ 0 := hΩ_pos.ne'
  let Ω := oscillationRate F vReset vThr I
  let tInv := invTimeMap F vReset vThr I
  have hcont_tInv : ContinuousOn tInv (Icc vReset vThr) := by
    have hg : ContinuousOn (phaseTransform F vReset vThr I) (Icc vReset vThr) :=
      phaseTransform_continuousOn hv.le hF hex
    exact (continuousOn_const.sub hg).div_const Ω
  have hderiv_tInv :
      ∀ v ∈ Ioo vReset vThr, HasDerivAt tInv (-(F v + I)⁻¹) v := by
    intro v hv_mem
    have hgd := hasDerivAt_phaseTransform hv hF hex hv_mem
    have hnum := (hasDerivAt_const v (1 : ℝ)).sub hgd
    have hdiv : HasDerivAt (fun x ↦ (1 - phaseTransform F vReset vThr I x) / Ω)
        ((0 - Ω / (F v + I)) / Ω) v := hnum.div_const Ω
    have hfn : (fun x ↦ (1 - phaseTransform F vReset vThr I x) / Ω) = tInv := by
      ext x
      simp [tInv, Ω]
    have hd_eq : (0 - Ω / (F v + I)) / Ω = -(F v + I)⁻¹ := by
      rw [zero_sub, neg_div, div_eq_mul_inv (Ω / (F v + I)), div_eq_mul_inv Ω,
        mul_comm Ω, mul_assoc, mul_inv_cancel₀ hΩ_ne, mul_one]
    rwa [hfn, hd_eq] at hdiv
  have h_img : tInv '' uIcc vReset vThr ⊆ Icc 0 Ω⁻¹ := by
    rintro _ ⟨v, hv_mem, rfl⟩
    rw [uIcc_of_le hv.le] at hv_mem
    exact invTimeMap_mem_Icc hv hF hex hv_mem
  have h_sub :
      (∫ v in vReset..vThr, (z ∘ tInv) v * (fun v' ↦ -(F v' + I)⁻¹) v) =
        ∫ t in tInv vReset..tInv vThr, z t := by
    refine integral_comp_mul_deriv'' ?_ ?_ ?_ (hz.mono h_img)
    · rw [uIcc_of_le hv.le]
      exact hcont_tInv
    · intro v hv_mem
      rw [min_eq_left hv.le, max_eq_right hv.le] at hv_mem
      exact (hderiv_tInv v hv_mem).hasDerivWithinAt
    · rw [uIcc_of_le hv.le]
      exact ((hF.add continuousOn_const).inv₀ (fun v hv_m ↦ (hex v hv_m).ne')).neg
  have h_neg :
      (fun v ↦ invFluxOperator F vReset vThr I z v) =
        fun v ↦ -((z ∘ tInv) v * (fun v' ↦ -(F v' + I)⁻¹) v) := by
    ext v
    simp only [invFluxOperator_apply, Function.comp_apply, tInv, div_eq_mul_inv]
    ring
  rw [h_neg, intervalIntegral.integral_neg, h_sub]
  simp only [tInv, invTimeMap_left, invTimeMap_right hv hF hex]
  rw [integral_symm, neg_neg]

end

end Papers.arxiv_2605_14319
