/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yilie Huang, Wenpin Tang, Xun Yu Zhou,
   "Adaptive Reparametrized Time for Score-Based Diffusion Sampling", arXiv:2607.02137 (v1),
   https://arxiv.org/abs/2607.02137. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2607_02137.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Baseline Schedules, 1D Analytical Example, and Log-Linear Resampling

Diffusion sampling schedules, ART time-reparameterization embeddings, the closed-form 1D
analytical diffusion benchmark, and the log-linear resampling operator from `arXiv:2607.02137v1`.

## Main declarations

- `uniformSchedule`, `edmSchedule`, `dpmSchedule`: Uniform, EDM, and DPM timestep grids.
- `uniformTimeMap`, `edmTimeMap`, `edmReparam`, `edmReparamRate`, `dpmTimeMap`, `dpmReparam`,
  `dpmReparamRate`: continuous ART time-change embeddings and `IsTimeReparam` proofs.
- `oneDimF`, `oneDimQ`, `oneDimScore`, `probFlowField_oneDim`, `eulerErrorCoeff_oneDim`,
  `oneDim_marginal_law`, `oneDim_terminal_law`, `oneDim_score_eq_deriv_log_gaussianPDFReal`:
  1D VE diffusion benchmark with closed-form `F`, `Q`, `N(0, 1 + t^2)` law, and exact score.
- `logLinearResample`, `logLinearResample_zero`, `logLinearResample_end`,
  `logLinearResample_lt_T`, `strictMono_logLinearResample`: log-linear grid resampling.

## Source correspondence

Formalizes Sections 6.1, 6.2, and 6.5.1 of `main_v1.tex`
(`arXiv:2607.02137v1`).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace Papers.arxiv_2607_02137

/-! ### 1. Baseline Timestep Schedules and ART Time-Change Embeddings (Sec. 6.1) -/

section Schedules

/-- The **uniform timestep schedule** `τ_k = k * T / K` on `[0, T]`. -/
@[expose] noncomputable def uniformSchedule (T : ℝ) (K k : ℕ) : ℝ := (k : ℝ) * T / (K : ℝ)

lemma uniformSchedule_def (T : ℝ) (K : ℕ) :
    uniformSchedule T K = fun k : ℕ ↦ (k : ℝ) * T / (K : ℝ) := rfl

@[simp] lemma uniformSchedule_apply (T : ℝ) (K k : ℕ) :
    uniformSchedule T K k = (k : ℝ) * T / (K : ℝ) := rfl

/-- The uniform schedule starts at `0`. -/
theorem uniformSchedule_zero (T : ℝ) (K : ℕ) : uniformSchedule T K 0 = 0 := by simp

/-- For `0 < K`, the uniform schedule reaches `T` at step `K`. -/
theorem uniformSchedule_end (T : ℝ) {K : ℕ} (hK : 0 < K) : uniformSchedule T K K = T := by
  have hK' : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  simp [hK']

/-- For `0 < T` and `0 < K`, the uniform schedule is strictly increasing. -/
theorem strictMono_uniformSchedule {T : ℝ} (hT : 0 < T) {K : ℕ} (hK : 0 < K) :
    StrictMono (uniformSchedule T K) := fun _ _ hab ↦ by
  have hK' : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  simp only [uniformSchedule_apply]; gcongr

/-- The **EDM timestep schedule** `(σmax^(1/ρ) + (k/K) * (σmin^(1/ρ) - σmax^(1/ρ)))^ρ`. -/
@[expose] noncomputable def edmSchedule (σmin σmax ρ : ℝ) (K k : ℕ) : ℝ :=
  (σmax ^ (1 / ρ) + (k : ℝ) / (K : ℝ) * (σmin ^ (1 / ρ) - σmax ^ (1 / ρ))) ^ ρ

lemma edmSchedule_def (σmin σmax ρ : ℝ) (K : ℕ) :
    edmSchedule σmin σmax ρ K = fun k : ℕ ↦
      (σmax ^ (1 / ρ) + (k : ℝ) / (K : ℝ) * (σmin ^ (1 / ρ) - σmax ^ (1 / ρ))) ^ ρ := rfl

@[simp] lemma edmSchedule_apply (σmin σmax ρ : ℝ) (K k : ℕ) :
    edmSchedule σmin σmax ρ K k =
      (σmax ^ (1 / ρ) + (k : ℝ) / (K : ℝ) * (σmin ^ (1 / ρ) - σmax ^ (1 / ρ))) ^ ρ := rfl

/-- At `k = 0`, the EDM schedule equals `σmax` whenever `0 < σmax` and `ρ ≠ 0`. -/
theorem edmSchedule_zero {σmin σmax ρ : ℝ} (hσmax : 0 < σmax) (hρ : ρ ≠ 0) (K : ℕ) :
    edmSchedule σmin σmax ρ K 0 = σmax := by
  simp only [edmSchedule_apply, Nat.cast_zero, zero_div, zero_mul, add_zero]
  rw [← Real.rpow_mul hσmax.le, one_div_mul_cancel hρ, Real.rpow_one]

/-- At `k = K` (`0 < K`), the EDM schedule equals `σmin` whenever `0 < σmin` and `ρ ≠ 0`. -/
theorem edmSchedule_end {σmin σmax ρ : ℝ} (hσmin : 0 < σmin) (hρ : ρ ≠ 0) {K : ℕ}
    (hK : 0 < K) : edmSchedule σmin σmax ρ K K = σmin := by
  have hK' : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  simp only [edmSchedule_apply, div_self hK', one_mul, add_sub_cancel]
  rw [← Real.rpow_mul hσmin.le, one_div_mul_cancel hρ, Real.rpow_one]

private lemma edmBase_pos_of_mem {σmin σmax ρ T t : ℝ} (hσmin : 0 < σmin) (hσ : σmin < σmax)
    (hT : 0 < T) (ht : t ∈ Icc 0 T) :
    0 < σmax ^ (1 / ρ) + t / T * (σmin ^ (1 / ρ) - σmax ^ (1 / ρ)) := by
  have ht0 : 0 ≤ t / T := div_nonneg ht.1 hT.le
  have ht1 : t / T ≤ 1 := (div_le_one hT).mpr ht.2
  rw [show σmax ^ (1 / ρ) + t / T * (σmin ^ (1 / ρ) - σmax ^ (1 / ρ)) =
      (1 - t / T) * σmax ^ (1 / ρ) + (t / T) * σmin ^ (1 / ρ) by ring]
  rcases eq_or_lt_of_le ht0 with hzero | hpos
  · rw [← hzero, sub_zero, one_mul, zero_mul, add_zero]
    exact Real.rpow_pos_of_pos (hσmin.trans hσ) _
  · exact add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr ht1) (Real.rpow_nonneg (hσmin.trans hσ).le _))
      (mul_pos hpos (Real.rpow_pos_of_pos hσmin _))

private lemma edmPow_strictAnti {σmin σmax ρ T t₁ t₂ : ℝ} (hσmin : 0 < σmin)
    (hσ : σmin < σmax) (hρ : 0 < ρ) (hT : 0 < T) (ht₂ : t₂ ∈ Icc 0 T) (ht : t₁ < t₂) :
    (σmax ^ (1 / ρ) + t₂ / T * (σmin ^ (1 / ρ) - σmax ^ (1 / ρ))) ^ ρ <
      (σmax ^ (1 / ρ) + t₁ / T * (σmin ^ (1 / ρ) - σmax ^ (1 / ρ))) ^ ρ := by
  have hpow_lt := Real.rpow_lt_rpow hσmin.le hσ (one_div_pos.mpr hρ)
  have hbase_lt :
      σmax ^ (1 / ρ) + t₂ / T * (σmin ^ (1 / ρ) - σmax ^ (1 / ρ)) <
        σmax ^ (1 / ρ) + t₁ / T * (σmin ^ (1 / ρ) - σmax ^ (1 / ρ)) := by
    linarith [mul_lt_mul_of_neg_right (div_lt_div_of_pos_right ht hT) (sub_neg.mpr hpow_lt)]
  exact Real.rpow_lt_rpow (edmBase_pos_of_mem (ρ := ρ) hσmin hσ hT ht₂).le hbase_lt hρ

/-- On `{0, ..., K}`, the EDM noise schedule is strictly decreasing for
`0 < σmin < σmax` and `0 < ρ`. -/
theorem strictAntiOn_edmSchedule {σmin σmax ρ : ℝ} (hσmin : 0 < σmin) (hσ : σmin < σmax)
    (hρ : 0 < ρ) {K : ℕ} (hK : 0 < K) : StrictAntiOn (edmSchedule σmin σmax ρ K) (Iic K) :=
  fun _ _ _ hb hab ↦ edmPow_strictAnti hσmin hσ hρ (Nat.cast_pos.mpr hK)
    ⟨Nat.cast_nonneg _, Nat.cast_le.mpr hb⟩ (Nat.cast_lt.mpr hab)

/-- The **DPM-Solver timestep schedule** `σmax * (σmin / σmax)^(k / K)`. -/
@[expose] noncomputable def dpmSchedule (σmin σmax : ℝ) (K k : ℕ) : ℝ :=
  σmax * (σmin / σmax) ^ ((k : ℝ) / (K : ℝ))

lemma dpmSchedule_def (σmin σmax : ℝ) (K : ℕ) :
    dpmSchedule σmin σmax K = fun k : ℕ ↦ σmax * (σmin / σmax) ^ ((k : ℝ) / (K : ℝ)) := rfl

@[simp] lemma dpmSchedule_apply (σmin σmax : ℝ) (K k : ℕ) :
    dpmSchedule σmin σmax K k = σmax * (σmin / σmax) ^ ((k : ℝ) / (K : ℝ)) := rfl

/-- At `k = 0`, the DPM schedule equals `σmax`. -/
theorem dpmSchedule_zero (σmin σmax : ℝ) (K : ℕ) : dpmSchedule σmin σmax K 0 = σmax := by simp

/-- At `k = K` (`0 < K`, `σmax ≠ 0`), the DPM schedule equals `σmin`. -/
theorem dpmSchedule_end {σmin σmax : ℝ} (hσmax : σmax ≠ 0) {K : ℕ} (hK : 0 < K) :
    dpmSchedule σmin σmax K K = σmin := by
  have hK' : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  simp only [dpmSchedule_apply, div_self hK', Real.rpow_one]
  exact mul_div_cancel₀ _ hσmax

/-- For `0 < σmin < σmax` and `0 < K`, the DPM noise schedule is strictly decreasing. -/
theorem strictAnti_dpmSchedule {σmin σmax : ℝ} (hσmin : 0 < σmin) (hσ : σmin < σmax)
    {K : ℕ} (hK : 0 < K) : StrictAnti (dpmSchedule σmin σmax K) := fun _ _ hab ↦ by
  have hσmax : 0 < σmax := hσmin.trans hσ
  exact mul_lt_mul_of_pos_left (Real.strictAnti_rpow_of_base_lt_one (div_pos hσmin hσmax)
    ((div_lt_one hσmax).mpr hσ)
    (div_lt_div_of_pos_right (Nat.cast_lt.mpr hab) (Nat.cast_pos.mpr hK))) hσmax

/-- The **uniform ART time map** `ψ(t) = t`. -/
@[expose] def uniformTimeMap (t : ℝ) : ℝ := t

lemma uniformTimeMap_def : uniformTimeMap = fun t ↦ t := rfl

@[simp] lemma uniformTimeMap_apply (t : ℝ) : uniformTimeMap t = t := rfl

/-- Evaluating `uniformTimeMap` on `k * T / K` recovers `uniformSchedule T K k`. -/
theorem uniformTimeMap_grid (T : ℝ) (K k : ℕ) :
    uniformTimeMap ((k : ℝ) * T / (K : ℝ)) = uniformSchedule T K k := rfl

/-- `uniformTimeMap` is an admissible ART time reparameterization on `[0, T]` with rate `1`. -/
theorem uniformTimeMap_reparam (T : ℝ) : IsTimeReparam T uniformTimeMap (fun _ ↦ 1) := by
  rw [isTimeReparam_iff]
  exact ⟨rfl, rfl, continuous_id.continuousOn, intervalIntegrable_const,
    fun t _ ↦ hasDerivAt_id t⟩

/-- Continuous **EDM noise-coordinate time map** `t ↦ σ_EDM(t)` on `[0, T]`. -/
@[expose] noncomputable def edmTimeMap (σmin σmax ρ T t : ℝ) : ℝ :=
  (σmax ^ (1 / ρ) + t / T * (σmin ^ (1 / ρ) - σmax ^ (1 / ρ))) ^ ρ

lemma edmTimeMap_def (σmin σmax ρ T : ℝ) : edmTimeMap σmin σmax ρ T =
    fun t ↦ (σmax ^ (1 / ρ) + t / T * (σmin ^ (1 / ρ) - σmax ^ (1 / ρ))) ^ ρ := rfl

@[simp] lemma edmTimeMap_apply (σmin σmax ρ T t : ℝ) : edmTimeMap σmin σmax ρ T t =
    (σmax ^ (1 / ρ) + t / T * (σmin ^ (1 / ρ) - σmax ^ (1 / ρ))) ^ ρ := rfl

/-- Evaluating `edmTimeMap` at `k * T / K` recovers `edmSchedule`. -/
theorem edmTimeMap_grid (σmin σmax ρ : ℝ) {T : ℝ} (hT : T ≠ 0) (K k : ℕ) :
    edmTimeMap σmin σmax ρ T ((k : ℝ) * T / (K : ℝ)) = edmSchedule σmin σmax ρ K k := by
  simp only [edmTimeMap_apply, edmSchedule_apply]
  rw [show (k : ℝ) * T / (K : ℝ) / T = (k : ℝ) / (K : ℝ) by field_simp [hT]]

/-- Normalized `[0, T] → [0, T]` **EDM ART time-change map**
`ψ_EDM(t) = (σmax - σ_EDM(t)) * T / (σmax - σmin)`. -/
@[expose] noncomputable def edmReparam (σmin σmax ρ T t : ℝ) : ℝ :=
  (σmax - edmTimeMap σmin σmax ρ T t) * T / (σmax - σmin)

lemma edmReparam_def (σmin σmax ρ T : ℝ) : edmReparam σmin σmax ρ T =
    fun t ↦ (σmax - edmTimeMap σmin σmax ρ T t) * T / (σmax - σmin) := rfl

@[simp] lemma edmReparam_apply (σmin σmax ρ T t : ℝ) : edmReparam σmin σmax ρ T t =
    (σmax - edmTimeMap σmin σmax ρ T t) * T / (σmax - σmin) := rfl

/-- Instantaneous rate `θ_EDM(t) = dψ_EDM/dt` for the normalized EDM time-change map. -/
@[expose] noncomputable def edmReparamRate (σmin σmax ρ T t : ℝ) : ℝ :=
  ρ * (σmax ^ (1 / ρ) + t / T * (σmin ^ (1 / ρ) - σmax ^ (1 / ρ))) ^ (ρ - 1) *
    (σmax ^ (1 / ρ) - σmin ^ (1 / ρ)) / (σmax - σmin)

@[simp] lemma edmReparamRate_apply (σmin σmax ρ T t : ℝ) : edmReparamRate σmin σmax ρ T t =
    ρ * (σmax ^ (1 / ρ) + t / T * (σmin ^ (1 / ρ) - σmax ^ (1 / ρ))) ^ (ρ - 1) *
      (σmax ^ (1 / ρ) - σmin ^ (1 / ρ)) / (σmax - σmin) := rfl

/-- The normalized EDM time-change map satisfies `ψ_EDM(0) = 0`. -/
theorem edmReparam_zero {σmin σmax ρ : ℝ} (hσmax : 0 < σmax) (hρ : ρ ≠ 0) (T : ℝ) :
    edmReparam σmin σmax ρ T 0 = 0 := by
  simp only [edmReparam_apply, edmTimeMap_apply, zero_div, zero_mul, add_zero]
  rw [← Real.rpow_mul hσmax.le, one_div_mul_cancel hρ, Real.rpow_one, sub_self, zero_mul,
    zero_div]

/-- The normalized EDM time-change map satisfies `ψ_EDM(T) = T`. -/
theorem edmReparam_end {σmin σmax ρ T : ℝ} (hσmin : 0 < σmin) (hσ : σmin ≠ σmax)
    (hρ : ρ ≠ 0) (hT : T ≠ 0) : edmReparam σmin σmax ρ T T = T := by
  simp only [edmReparam_apply, edmTimeMap_apply, div_self hT, one_mul, add_sub_cancel]
  rw [← Real.rpow_mul hσmin.le, one_div_mul_cancel hρ, Real.rpow_one]
  field_simp [sub_ne_zero.mpr hσ.symm]

/-- On `[0, T]`, `edmReparam` is strictly increasing for `0 < σmin < σmax`, `0 < ρ`, `0 < T`. -/
theorem strictMonoOn_edmReparam {σmin σmax ρ T : ℝ} (hσmin : 0 < σmin) (hσ : σmin < σmax)
    (hρ : 0 < ρ) (hT : 0 < T) : StrictMonoOn (edmReparam σmin σmax ρ T) (Icc 0 T) := by
  intro t₁ _ t₂ ht₂ ht
  have hrpow := edmPow_strictAnti hσmin hσ hρ hT ht₂ ht
  have hscale : 0 < T / (σmax - σmin) := div_pos hT (sub_pos.mpr hσ)
  simp only [edmReparam_apply, edmTimeMap_apply, mul_div_assoc]
  gcongr

/-- `edmReparam` is an admissible ART time reparameterization on `[0, T]` with rate
`edmReparamRate`. -/
theorem edmReparam_isTimeReparam {σmin σmax ρ T : ℝ} (hσmin : 0 < σmin) (hσ : σmin < σmax)
    (hρ : 0 < ρ) (hT : 0 < T) :
    IsTimeReparam T (edmReparam σmin σmax ρ T) (edmReparamRate σmin σmax ρ T) := by
  let u : ℝ → ℝ := fun t ↦ σmax ^ (1 / ρ) + t / T * (σmin ^ (1 / ρ) - σmax ^ (1 / ρ))
  have hu_pos : ∀ t ∈ Icc 0 T, u t ≠ 0 :=
    fun t ht ↦ (edmBase_pos_of_mem hσmin hσ hT ht).ne'
  have hu_cont : Continuous u := by fun_prop
  have hedm_eq : edmReparam σmin σmax ρ T =
      fun t ↦ (σmax - u t ^ ρ) * T / (σmax - σmin) := rfl
  have hcont_r : ContinuousOn (edmReparam σmin σmax ρ T) (Icc 0 T) := by
    rw [hedm_eq]
    exact (((continuousOn_const.sub (hu_cont.continuousOn.rpow_const fun t ht ↦
      Or.inl (hu_pos t ht))).mul continuousOn_const).div_const _)
  have hcont_rate : ContinuousOn (edmReparamRate σmin σmax ρ T) (Icc 0 T) :=
    (((continuousOn_const.mul (hu_cont.continuousOn.rpow_const fun t ht ↦
      Or.inl (hu_pos t ht))).mul continuousOn_const).div_const _)
  rw [isTimeReparam_iff]
  refine ⟨edmReparam_zero (hσmin.trans hσ) hρ.ne' T,
    edmReparam_end hσmin hσ.ne hρ.ne' hT.ne', hcont_r,
    hcont_rate.intervalIntegrable_of_Icc hT.le, fun t ht ↦ ?_⟩
  have hu_deriv : HasDerivAt u (1 / T * (σmin ^ (1 / ρ) - σmax ^ (1 / ρ))) t :=
    (((hasDerivAt_id' t).div_const T).mul_const _).const_add (σmax ^ (1 / ρ))
  have hpow := hu_deriv.rpow_const (p := ρ) (Or.inl (hu_pos t (Ioo_subset_Icc_self ht)))
  rw [hedm_eq]
  convert ((hpow.const_sub σmax).mul_const T).div_const (σmax - σmin) using 1
  simp only [edmReparamRate_apply, u]
  field_simp [hT.ne']; ring

/-- Rescaling `edmReparam` back from `[0, T]` to `[σmin, σmax]` on `k * T / K` recovers
`edmSchedule`. -/
theorem edmReparam_recovers_schedule {σmin σmax ρ T : ℝ} (hσ : σmin ≠ σmax) (hT : T ≠ 0)
    (K k : ℕ) :
    σmax - (σmax - σmin) / T * edmReparam σmin σmax ρ T ((k : ℝ) * T / (K : ℝ)) =
      edmSchedule σmin σmax ρ K k := by
  rw [edmReparam_apply, edmTimeMap_grid _ _ _ hT]
  field_simp [sub_ne_zero.mpr hσ.symm, hT]; ring

/-- Continuous **DPM-Solver noise-coordinate time map** `t ↦ σ_DPM(t)` on `[0, T]`. -/
@[expose] noncomputable def dpmTimeMap (σmin σmax T t : ℝ) : ℝ :=
  σmax * (σmin / σmax) ^ (t / T)

lemma dpmTimeMap_def (σmin σmax T : ℝ) :
    dpmTimeMap σmin σmax T = fun t ↦ σmax * (σmin / σmax) ^ (t / T) := rfl

@[simp] lemma dpmTimeMap_apply (σmin σmax T t : ℝ) :
    dpmTimeMap σmin σmax T t = σmax * (σmin / σmax) ^ (t / T) := rfl

/-- Evaluating `dpmTimeMap` at `k * T / K` recovers `dpmSchedule`. -/
theorem dpmTimeMap_grid (σmin σmax : ℝ) {T : ℝ} (hT : T ≠ 0) (K k : ℕ) :
    dpmTimeMap σmin σmax T ((k : ℝ) * T / (K : ℝ)) = dpmSchedule σmin σmax K k := by
  simp only [dpmTimeMap_apply, dpmSchedule_apply]
  rw [show (k : ℝ) * T / (K : ℝ) / T = (k : ℝ) / (K : ℝ) by field_simp [hT]]

/-- Normalized `[0, T] → [0, T]` **DPM-Solver ART time-change map**
`ψ_DPM(t) = (σmax - σ_DPM(t)) * T / (σmax - σmin)`. -/
@[expose] noncomputable def dpmReparam (σmin σmax T t : ℝ) : ℝ :=
  (σmax - dpmTimeMap σmin σmax T t) * T / (σmax - σmin)

lemma dpmReparam_def (σmin σmax T : ℝ) : dpmReparam σmin σmax T =
    fun t ↦ (σmax - dpmTimeMap σmin σmax T t) * T / (σmax - σmin) := rfl

@[simp] lemma dpmReparam_apply (σmin σmax T t : ℝ) : dpmReparam σmin σmax T t =
    (σmax - dpmTimeMap σmin σmax T t) * T / (σmax - σmin) := rfl

/-- Instantaneous rate `θ_DPM(t) = dψ_DPM/dt` for the normalized DPM time-change map. -/
@[expose] noncomputable def dpmReparamRate (σmin σmax T t : ℝ) : ℝ :=
  σmax * Real.log (σmax / σmin) / (σmax - σmin) * (σmin / σmax) ^ (t / T)

@[simp] lemma dpmReparamRate_apply (σmin σmax T t : ℝ) : dpmReparamRate σmin σmax T t =
    σmax * Real.log (σmax / σmin) / (σmax - σmin) * (σmin / σmax) ^ (t / T) := rfl

/-- The normalized DPM time-change map satisfies `ψ_DPM(0) = 0`. -/
theorem dpmReparam_zero (σmin σmax T : ℝ) : dpmReparam σmin σmax T 0 = 0 := by simp

/-- The normalized DPM time-change map satisfies `ψ_DPM(T) = T`. -/
theorem dpmReparam_end {σmin σmax T : ℝ} (hσmax : σmax ≠ 0) (hσ : σmin ≠ σmax)
    (hT : T ≠ 0) : dpmReparam σmin σmax T T = T := by
  simp only [dpmReparam_apply, dpmTimeMap_apply, div_self hT, Real.rpow_one]
  field_simp [hσmax, sub_ne_zero.mpr hσ.symm]

/-- For `0 < σmin < σmax` and `0 < T`, `dpmReparam` is strictly increasing on `ℝ`. -/
theorem strictMono_dpmReparam {σmin σmax T : ℝ} (hσmin : 0 < σmin) (hσ : σmin < σmax)
    (hT : 0 < T) : StrictMono (dpmReparam σmin σmax T) := by
  intro t₁ t₂ ht
  have hσmax : 0 < σmax := hσmin.trans hσ
  have hpow := Real.strictAnti_rpow_of_base_lt_one (div_pos hσmin hσmax)
    ((div_lt_one hσmax).mpr hσ) (div_lt_div_of_pos_right ht hT)
  have hscale : 0 < T / (σmax - σmin) := div_pos hT (sub_pos.mpr hσ)
  simp only [dpmReparam_apply, dpmTimeMap_apply, mul_div_assoc]
  gcongr

/-- On `[0, T]`, `dpmReparam` is strictly increasing for `0 < σmin < σmax` and `0 < T`. -/
theorem strictMonoOn_dpmReparam {σmin σmax T : ℝ} (hσmin : 0 < σmin) (hσ : σmin < σmax)
    (hT : 0 < T) : StrictMonoOn (dpmReparam σmin σmax T) (Icc 0 T) :=
  (strictMono_dpmReparam hσmin hσ hT).strictMonoOn _

/-- `dpmReparam` is an admissible ART time reparameterization on `[0, T]` with rate
`dpmReparamRate`. -/
theorem dpmReparam_isTimeReparam {σmin σmax T : ℝ} (hσmin : 0 < σmin) (hσ : σmin < σmax)
    (hT : 0 < T) :
    IsTimeReparam T (dpmReparam σmin σmax T) (dpmReparamRate σmin σmax T) := by
  have hσmax : 0 < σmax := hσmin.trans hσ
  have hq : 0 < σmin / σmax := div_pos hσmin hσmax
  have hpow_c : Continuous (fun t : ℝ ↦ (σmin / σmax) ^ (t / T)) :=
    continuous_const.rpow (continuous_id.div_const T) fun _ ↦ Or.inl hq.ne'
  have hdpm_eq : dpmReparam σmin σmax T =
      fun t ↦ (σmax - σmax * (σmin / σmax) ^ (t / T)) * T / (σmax - σmin) := rfl
  have hcont_r : Continuous (dpmReparam σmin σmax T) := by
    rw [hdpm_eq]
    exact ((continuous_const.sub (continuous_const.mul hpow_c)).mul continuous_const).div_const _
  rw [isTimeReparam_iff]
  refine ⟨dpmReparam_zero σmin σmax T, dpmReparam_end hσmax.ne' hσ.ne hT.ne',
    hcont_r.continuousOn, (continuous_const.mul hpow_c).intervalIntegrable 0 T, fun t _ ↦ ?_⟩
  have hpow := ((hasDerivAt_id' t).div_const T).const_rpow hq
  rw [hdpm_eq]
  convert (((hpow.const_mul σmax).const_sub σmax).mul_const T).div_const (σmax - σmin) using 1
  simp only [dpmReparamRate_apply]
  rw [show Real.log (σmax / σmin) = -Real.log (σmin / σmax) by rw [← Real.log_inv, inv_div]]
  field_simp [hT.ne']

/-- Rescaling `dpmReparam` back from `[0, T]` to `[σmin, σmax]` on `k * T / K` recovers
`dpmSchedule`. -/
theorem dpmReparam_recovers_schedule {σmin σmax T : ℝ} (hσ : σmin ≠ σmax) (hT : T ≠ 0)
    (K k : ℕ) :
    σmax - (σmax - σmin) / T * dpmReparam σmin σmax T ((k : ℝ) * T / (K : ℝ)) =
      dpmSchedule σmin σmax K k := by
  rw [dpmReparam_apply, dpmTimeMap_grid _ _ hT]
  field_simp [sub_ne_zero.mpr hσ.symm, hT]; ring

end Schedules

/-! ### 2. One-Dimensional Analytical Diffusion Example (Sec. 6.2) -/

section OneDimExample

/-- Closed-form probability-flow drift `F(x, ψ) = -(T - ψ) * x / (1 + (T - ψ)^2)`. -/
@[expose] noncomputable def oneDimF (T x ψ : ℝ) : ℝ := -((T - ψ) * x) / (1 + (T - ψ) ^ 2)

lemma oneDimF_def (T : ℝ) : oneDimF T = fun x ψ ↦ -((T - ψ) * x) / (1 + (T - ψ) ^ 2) := rfl

@[simp] lemma oneDimF_apply (T x ψ : ℝ) :
    oneDimF T x ψ = -((T - ψ) * x) / (1 + (T - ψ) ^ 2) := rfl

/-- Closed-form Euler error coefficient `Q(x, ψ) = x / (1 + (T - ψ)^2)^2`. -/
@[expose] noncomputable def oneDimQ (T x ψ : ℝ) : ℝ := x / (1 + (T - ψ) ^ 2) ^ 2

lemma oneDimQ_def (T : ℝ) : oneDimQ T = fun x ψ ↦ x / (1 + (T - ψ) ^ 2) ^ 2 := rfl

@[simp] lemma oneDimQ_apply (T x ψ : ℝ) :
    oneDimQ T x ψ = x / (1 + (T - ψ) ^ 2) ^ 2 := rfl

/-- Exact score function `S(t, x) = -x / (1 + t^2)` of the marginal law `N(0, 1 + t^2)`. -/
@[expose] noncomputable def oneDimScore (t x : ℝ) : ℝ := -x / (1 + t ^ 2)

lemma oneDimScore_def : oneDimScore = fun t x ↦ -x / (1 + t ^ 2) := rfl

@[simp] lemma oneDimScore_apply (t x : ℝ) : oneDimScore t x = -x / (1 + t ^ 2) := rfl

/-- Substituting `f = 0`, `g(t) = √(2t)`, and `oneDimScore` into `probFlowField` yields
`oneDimF T x ψ` for `ψ ≤ T`. -/
theorem probFlowField_oneDim (T x : ℝ) {ψ : ℝ} (hψ : ψ ≤ T) :
    probFlowField T (fun _ ↦ 0) (fun t ↦ Real.sqrt (2 * t)) oneDimScore x ψ =
      oneDimF T x ψ := by
  rw [probFlowField_apply]
  simp only [smul_eq_mul, oneDimScore_apply, oneDimF_apply, zero_mul, zero_add]
  rw [Real.sq_sqrt (mul_nonneg zero_le_two (sub_nonneg.mpr hψ))]; ring

/-- Substituting `f = 0`, `g(t) = √(2t)`, and `oneDimScore` into `eulerErrorCoeff` yields
`oneDimQ T x ψ` for `ψ < T`. -/
theorem eulerErrorCoeff_oneDim (T x : ℝ) {ψ : ℝ} (hψ : ψ < T) :
    eulerErrorCoeff T (fun _ ↦ 0) (fun t ↦ Real.sqrt (2 * t)) oneDimScore x ψ =
      oneDimQ T x ψ := by
  rw [eulerErrorCoeff_apply, probFlowField_oneDim T x hψ.le]
  set τ : ℝ := T - ψ
  have hτ : 0 < τ := sub_pos.mpr hψ
  have h2τ : 2 * τ ≠ 0 := by positivity
  have hsq_pos : 1 + τ ^ 2 ≠ 0 := by positivity
  have hsqrt_ne : Real.sqrt (2 * τ) ≠ 0 := by positivity
  have hderiv_g : deriv (fun t ↦ Real.sqrt (2 * t)) τ = 1 / Real.sqrt (2 * τ) := by
    rw [(((hasDerivAt_id' τ).const_mul 2).sqrt h2τ).deriv]; ring
  have hderiv_Sx : fderiv ℝ (oneDimScore τ) x =
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (-1 / (1 + τ ^ 2)) := by
    have hs : HasDerivAt (oneDimScore τ) (-1 / (1 + τ ^ 2)) x := by
      simpa [oneDimScore_def, neg_div] using ((hasDerivAt_id' x).neg).div_const (1 + τ ^ 2)
    exact hs.hasFDerivAt.fderiv
  have hderiv_St : deriv (fun t ↦ oneDimScore t x) τ = 2 * τ * x / (1 + τ ^ 2) ^ 2 := by
    have hden : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * τ) τ := by
      simpa using ((hasDerivAt_id' τ).pow 2).const_add 1
    have hst : HasDerivAt (fun t : ℝ ↦ -x / (1 + t ^ 2))
        ((0 * (1 + τ ^ 2) - (-x) * (2 * τ)) / (1 + τ ^ 2) ^ 2) τ :=
      (hasDerivAt_const τ (-x)).div hden hsq_pos
    change deriv (fun t ↦ -x / (1 + t ^ 2)) τ = _
    rw [hst.deriv]; ring
  rw [deriv_const τ (0 : ℝ), hderiv_g, hderiv_Sx, hderiv_St, Real.sq_sqrt (by positivity)]
  simp only [zero_smul, zero_add, smul_apply, ContinuousLinearMap.smulRight_apply,
    one_apply_eq_self, smul_eq_mul, oneDimF_apply, oneDimScore_apply, oneDimQ_apply]
  field_simp [hsqrt_ne, hsq_pos]; ring

/-- If `X₀ ~ N(0, 1)` and `W ~ N(0, t^2)` are independent, then `X₀ + W ~ N(0, 1 + t^2)`. -/
theorem oneDim_marginal_law {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X₀ W : Ω → ℝ} {t : ℝ} (hIndep : IndepFun X₀ W P)
    (hX₀ : HasLaw X₀ (gaussianReal 0 1) P)
    (hW : HasLaw W (gaussianReal 0 (t ^ 2).toNNReal) P) :
    HasLaw (X₀ + W) (gaussianReal 0 (1 + t ^ 2).toNNReal) P := by
  refine ⟨hX₀.aemeasurable.add hW.aemeasurable, ?_⟩
  rw [gaussianReal_add_gaussianReal_of_indepFun hIndep hX₀ hW, zero_add]
  congr 1; ext
  simp [Real.coe_toNNReal _ (sq_nonneg t), Real.coe_toNNReal _ (by positivity : 0 ≤ 1 + t ^ 2)]

/-- At terminal time `T = 3`, the marginal law of `X₀ + W` is `N(0, 10)`. -/
theorem oneDim_terminal_law {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X₀ W : Ω → ℝ} (hIndep : IndepFun X₀ W P) (hX₀ : HasLaw X₀ (gaussianReal 0 1) P)
    (hW : HasLaw W (gaussianReal 0 ((3 : ℝ) ^ 2).toNNReal) P) :
    HasLaw (X₀ + W) (gaussianReal 0 10) P := by
  have h := oneDim_marginal_law hIndep hX₀ hW
  have h10 : (1 + (3 : ℝ) ^ 2).toNNReal = 10 := by
    ext; rw [Real.coe_toNNReal _ (by norm_num)]; norm_num
  rwa [h10] at h

/-- The exact score `oneDimScore t x` equals `d/dx log(gaussianPDFReal 0 (1 + t^2) x)`. -/
theorem oneDim_score_eq_deriv_log_gaussianPDFReal (t x : ℝ) :
    deriv (fun y ↦ Real.log (gaussianPDFReal 0 (1 + t ^ 2).toNNReal y)) x = oneDimScore t x := by
  set v : ℝ≥0 := (1 + t ^ 2).toNNReal
  have hv_coe : (v : ℝ) = 1 + t ^ 2 := Real.coe_toNNReal _ (by positivity)
  have hv_pos : (0 : ℝ) < (v : ℝ) := by rw [hv_coe]; positivity
  have hpdf : gaussianPDFReal 0 v x ≠ 0 :=
    (gaussianPDFReal_pos 0 v x (NNReal.coe_ne_zero.mp hv_pos.ne')).ne'
  rw [((TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 v x).log hpdf).deriv, sub_zero,
    oneDimScore_apply, ← hv_coe]
  field_simp [hpdf, hv_pos.ne']

end OneDimExample

/-! ### 3. Log-Linear Resampling Operator (Sec. 6.5.1) -/

section LogLinearResample

/-- The **log-linear resampling operator** mapping a `K`-step schedule `ψ` on `[0, T]` to a
`K'`-step schedule by linear interpolation in `log (T - ψ)`. -/
@[expose] noncomputable def logLinearResample (T : ℝ) (ψ : ℕ → ℝ) (K K' j : ℕ) : ℝ :=
  if j = K' then T
  else
    let r : ℝ := (j : ℝ) * ((K : ℝ) - 1) / (K' : ℝ)
    let i : ℕ := Nat.floor r
    let α : ℝ := r - (i : ℝ)
    T - Real.exp ((1 - α) * Real.log (T - ψ i) + α * Real.log (T - ψ (i + 1)))

lemma logLinearResample_def (T : ℝ) (ψ : ℕ → ℝ) (K K' : ℕ) :
    logLinearResample T ψ K K' = fun j ↦ if j = K' then T else
      let r : ℝ := (j : ℝ) * ((K : ℝ) - 1) / (K' : ℝ)
      let i : ℕ := Nat.floor r
      let α : ℝ := r - (i : ℝ)
      T - Real.exp ((1 - α) * Real.log (T - ψ i) + α * Real.log (T - ψ (i + 1))) := rfl

/-- At the terminal index `j = K'`, log-linear resampling evaluates to `T`. -/
@[simp] theorem logLinearResample_end (T : ℝ) (ψ : ℕ → ℝ) (K K' : ℕ) :
    logLinearResample T ψ K K' K' = T := by simp [logLinearResample_def]

private lemma logLinearResample_of_lt {T : ℝ} {ψ : ℕ → ℝ} {K K' j : ℕ} (hj : j < K') :
    logLinearResample T ψ K K' j =
      let r : ℝ := (j : ℝ) * ((K : ℝ) - 1) / (K' : ℝ)
      let i : ℕ := Nat.floor r
      let α : ℝ := r - (i : ℝ)
      T - Real.exp ((1 - α) * Real.log (T - ψ i) + α * Real.log (T - ψ (i + 1))) := by
  rw [logLinearResample_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hj.ne

/-- At `j = 0`, log-linear resampling yields `0` whenever `0 < T`, `1 ≤ K'`, and `ψ 0 = 0`. -/
theorem logLinearResample_zero {T : ℝ} (hT : 0 < T) {ψ : ℕ → ℝ} {K K' : ℕ}
    (hK' : 1 ≤ K') (h0 : ψ 0 = 0) : logLinearResample T ψ K K' 0 = 0 := by
  rw [logLinearResample_of_lt hK']
  simp only [Nat.cast_zero, zero_mul, zero_div, Nat.floor_zero, sub_zero, one_mul, add_zero, h0]
  rw [Real.exp_log hT, sub_self]

/-- For every interior index `j < K'`, log-linear resampling stays strictly below `T`. -/
theorem logLinearResample_lt_T (T : ℝ) (ψ : ℕ → ℝ) (K : ℕ) {K' j : ℕ} (hj : j < K') :
    logLinearResample T ψ K K' j < T := by
  rw [logLinearResample_of_lt hj]; exact sub_lt_self T (Real.exp_pos _)

private lemma log_rem_antiOn {T : ℝ} {ψ : ℕ → ℝ} {K : ℕ} (hK_eq : ψ K = T)
    (hψ : StrictMonoOn ψ (Iic K)) {a b : ℕ} (ha : a ≤ b) (hb : b < K) :
    Real.log (T - ψ b) ≤ Real.log (T - ψ a) := by
  have hbT : 0 < T - ψ b := by
    rw [← hK_eq]; exact sub_pos.mpr (hψ (mem_Iic.mpr hb.le) (mem_Iic.mpr le_rfl) hb)
  exact Real.log_le_log hbT (sub_le_sub_left
    (hψ.monotoneOn (mem_Iic.mpr (ha.trans hb.le)) (mem_Iic.mpr hb.le) ha) T)

private lemma log_rem_strictAnti {T : ℝ} {ψ : ℕ → ℝ} {K : ℕ} (hK_eq : ψ K = T)
    (hψ : StrictMonoOn ψ (Iic K)) {k : ℕ} (hk : k + 1 < K) :
    Real.log (T - ψ (k + 1)) < Real.log (T - ψ k) := by
  have hpos : 0 < T - ψ (k + 1) := by
    rw [← hK_eq]; exact sub_pos.mpr (hψ (mem_Iic.mpr hk.le) (mem_Iic.mpr le_rfl) hk)
  exact Real.log_lt_log hpos (sub_lt_sub_left
    (hψ (mem_Iic.mpr (Nat.le_trans (Nat.le_succ k) hk.le)) (mem_Iic.mpr hk.le)
      (Nat.lt_succ_self k)) T)

/-- If `ψ` is strictly increasing on `{0, ..., K}` with `ψ K = T` and `2 ≤ K`, then
`j ↦ logLinearResample T ψ K K' j` is strictly increasing on `Fin (K' + 1)`. -/
theorem strictMono_logLinearResample {T : ℝ} {ψ : ℕ → ℝ} {K K' : ℕ}
    (hK : 2 ≤ K) (hK_eq : ψ K = T) (hψ : StrictMonoOn ψ (Iic K)) :
    StrictMono (fun j : Fin (K' + 1) ↦ logLinearResample T ψ K K' j) := by
  rw [Fin.strictMono_iff_lt_succ]
  intro j
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt j.isLt) with hjK' | hj_lt
  · simp only [Fin.val_castSucc, Fin.val_succ]
    rw [← Nat.succ_eq_add_one, hjK', logLinearResample_end]
    exact logLinearResample_lt_T T ψ K j.isLt
  · simp only [Fin.val_castSucc, Fin.val_succ]
    rw [logLinearResample_of_lt j.isLt, logLinearResample_of_lt hj_lt]
    dsimp only
    set r₁ := (j.1 : ℝ) * ((K : ℝ) - 1) / (K' : ℝ)
    set r₂ := ((j.1 + 1 : ℕ) : ℝ) * ((K : ℝ) - 1) / (K' : ℝ)
    set i₁ := Nat.floor r₁; set i₂ := Nat.floor r₂
    set α₁ := r₁ - (i₁ : ℝ); set α₂ := r₂ - (i₂ : ℝ)
    have hKpos : (0 : ℝ) < (K : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      linarith
    have hK'pos : (0 : ℝ) < (K' : ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) j.isLt)
    have hr_lt : r₁ < r₂ := div_lt_div_of_pos_right
      (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr (Nat.lt_succ_self j.1)) hKpos) hK'pos
    have hr₂_lt : r₂ < ((K - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]
      dsimp [r₂]; rw [div_lt_iff₀ hK'pos, mul_comm ((K : ℝ) - 1)]
      exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hj_lt) hKpos
    have hi₂_lt : i₂ < K - 1 := (Nat.floor_lt (by positivity)).mpr hr₂_lt
    have hi₂_succ_lt : i₂ + 1 < K := by omega
    have hα₁0 : 0 ≤ α₁ := sub_nonneg.mpr (Nat.floor_le (by positivity))
    have hα₁1 : α₁ < 1 := sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one r₁)
    have hα₂0 : 0 ≤ α₂ := sub_nonneg.mpr (Nat.floor_le (by positivity))
    have hα₂1 : α₂ < 1 := sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one r₂)
    refine sub_lt_sub_left (Real.exp_lt_exp.mpr ?_) T
    rcases eq_or_lt_of_le (Nat.floor_mono hr_lt.le) with hi_eq | hi_lt
    · change i₁ = i₂ at hi_eq
      have hα_lt : α₁ < α₂ := by dsimp [α₁, α₂]; rw [hi_eq]; linarith [hr_lt]
      have hstep := log_rem_strictAnti hK_eq hψ hi₂_succ_lt
      rw [hi_eq]; nlinarith
    · have hi₁_succ_lt : i₁ + 1 < K := by omega
      have hstep₂ := log_rem_strictAnti hK_eq hψ hi₂_succ_lt
      have hmid := log_rem_antiOn hK_eq hψ (hi_lt : i₁ + 1 ≤ i₂) (by omega)
      have hstep₁ := log_rem_strictAnti hK_eq hψ hi₁_succ_lt
      nlinarith

end LogLinearResample

end Papers.arxiv_2607_02137

end
