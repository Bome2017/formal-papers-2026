module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Laura Battagliola and Oscar Peralta,
   "Optimization-Free Concentrated Matrix-Exponentials", arXiv:2604.26304 (v1),
   https://arxiv.org/abs/2604.26304. Original paper copyright (c) 2026 Maria Laura Battagliola
   and Oscar Peralta, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (Section 5 of CC BY 4.0; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Papers.arxiv_2604_26304.KernelBounds

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# PF-CME Construction Parameters, Powered Fejér Kernel, and Density

This module defines the explicit PF-CME construction parameters `r_m`, `h_m`, `ω_m`, `L_m`,
`n_m`, `q_m`, the powered Fejér kernel `W_m(θ) = Φ_m(θ)^{r_m}`, the unnormalized and normalized
PF-CME densities `f_m`, and the induced probability measure `pfMeasure m` on `ℝ`.

## Main declarations

* `pfPower`, `pfPeriod`, `pfFreq`, `pfDegree`, `pfOrder`, `pfGeomParam`: explicit PF-CME
  parameters `r_m = ⌈log m⌉`, `h_m = 2 log m + log log m`, `ω_m = 2π / h_m`,
  `L_m = r_m (m - 1)`, `n_m = 2 r_m (m - 1) + 1`, and `q_m = exp(-h_m) = 1 / (m² log m)`.
* `poweredFejerKernel`, `pfDensityUnnorm`, `pfNormConst`, `pfDensity`, `pfMeasure`:
  powered Fejér kernel `W_m`, PF-CME density `f_m`, and law `pfMeasure m` (`IsProbabilityMeasure`
  for all `1 ≤ m`).

## Source correspondence

`arXiv:2604.26304v1` (`CME_arxiv_FINAL.tex`):

* `\label{eq:params}` — `pfPower`, `pfPeriod`, `pfFreq`, `pfDegree`, `pfOrder`, `pfGeomParam`.
* `\label{def:PFfamily}`, `\label{eq:densitypf}` — `poweredFejerKernel`, `pfDensityUnnorm`,
  `pfNormConst`, `pfDensity`, `pfMeasure`, `isProbabilityMeasure_pfMeasure`.
-/

@[expose] public section

open Filter MeasureTheory Set

namespace Papers.arxiv_2604_26304

/-! ### 1. Explicit PF-CME Parameters -/

/-- Logarithmic Fejér exponent `r_m := ⌈log m⌉`. -/
noncomputable def pfPower (m : ℕ) : ℕ :=
  Nat.ceil (Real.log (m : ℝ))

/-- Modulation period `h_m := 2 log m + log log m`. -/
noncomputable def pfPeriod (m : ℕ) : ℝ :=
  2 * Real.log (m : ℝ) + Real.log (Real.log (m : ℝ))

/-- Modulation angular frequency `ω_m := 2π / h_m`. -/
noncomputable def pfFreq (m : ℕ) : ℝ :=
  2 * Real.pi / pfPeriod m

/-- Trigonometric degree `L_m := r_m (m - 1)` of `W_m`. -/
noncomputable def pfDegree (m : ℕ) : ℕ :=
  pfPower m * (m - 1)

/-- Minimal matrix-exponential dimension `n_m := 2 r_m (m - 1) + 1`. -/
noncomputable def pfOrder (m : ℕ) : ℕ :=
  2 * pfDegree m + 1

/-- Geometric cell decay factor `q_m := exp(-h_m)`. -/
noncomputable def pfGeomParam (m : ℕ) : ℝ :=
  Real.exp (-pfPeriod m)

/-- Definitional formula for `pfPower`. -/
theorem pfPower_def (m : ℕ) : pfPower m = Nat.ceil (Real.log (m : ℝ)) := rfl

/-- Definitional formula for `pfPeriod`. -/
theorem pfPeriod_def (m : ℕ) :
    pfPeriod m = 2 * Real.log (m : ℝ) + Real.log (Real.log (m : ℝ)) := rfl

/-- Definitional formula for `pfFreq`. -/
theorem pfFreq_def (m : ℕ) : pfFreq m = 2 * Real.pi / pfPeriod m := rfl

/-- Definitional formula for `pfDegree`. -/
theorem pfDegree_def (m : ℕ) : pfDegree m = pfPower m * (m - 1) := rfl

/-- Definitional formula for `pfOrder`. -/
theorem pfOrder_def (m : ℕ) : pfOrder m = 2 * pfDegree m + 1 := rfl

/-- Definitional formula for `pfGeomParam`. -/
theorem pfGeomParam_def (m : ℕ) : pfGeomParam m = Real.exp (-pfPeriod m) := rfl

/-- For `2 ≤ m`, `0 < Real.log m`. -/
theorem log_nat_pos {m : ℕ} (hm : 2 ≤ m) : 0 < Real.log (m : ℝ) := by
  apply Real.log_pos
  exact_mod_cast (by omega : 1 < m)

/-- For `2 ≤ m`, `1 ≤ pfPower m`. -/
theorem one_le_pfPower {m : ℕ} (hm : 2 ≤ m) : 1 ≤ pfPower m :=
  Nat.ceil_pos.mpr (log_nat_pos hm)

/-- Product representation `pfPeriod m = Real.log (m² * log m)` for `2 ≤ m`. -/
theorem pfPeriod_eq_log_mul {m : ℕ} (hm : 2 ≤ m) :
    pfPeriod m = Real.log ((m : ℝ) ^ 2 * Real.log (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (m : ℝ) := log_nat_pos hm
  rw [pfPeriod_def, Real.log_mul (by positivity) hlog_pos.ne', Real.log_pow]
  push_cast
  ring

/-- For `2 ≤ m`, `0 < pfPeriod m`. -/
theorem pfPeriod_pos {m : ℕ} (hm : 2 ≤ m) : 0 < pfPeriod m := by
  rw [pfPeriod_eq_log_mul hm]
  apply Real.log_pos
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    have he : Real.exp (1 / 2 : ℝ) < 2 := by
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := by
        rw [← Real.exp_nat_mul]
        norm_num
        linarith [Real.exp_one_lt_d9]
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    exact he
  have hlogm : (1 / 2 : ℝ) < Real.log (m : ℝ) :=
    lt_of_lt_of_le hlog2 (Real.log_le_log (by norm_num) hm2)
  nlinarith

/-- For `2 ≤ m`, `0 < pfFreq m`. -/
theorem pfFreq_pos {m : ℕ} (hm : 2 ≤ m) : 0 < pfFreq m :=
  div_pos (mul_pos two_pos Real.pi_pos) (pfPeriod_pos hm)

/-- For `2 ≤ m`, `pfFreq m * pfPeriod m = 2 * π`. -/
theorem pfFreq_mul_pfPeriod {m : ℕ} (hm : 2 ≤ m) : pfFreq m * pfPeriod m = 2 * Real.pi :=
  div_mul_cancel₀ _ (pfPeriod_pos hm).ne'

/-- Closed form `q_m = 1 / (m² log m)` for `2 ≤ m`. -/
theorem pfGeomParam_eq_inv {m : ℕ} (hm : 2 ≤ m) :
    pfGeomParam m = 1 / ((m : ℝ) ^ 2 * Real.log (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (m : ℝ) := log_nat_pos hm
  rw [pfGeomParam_def, pfPeriod_eq_log_mul hm, Real.exp_neg,
    Real.exp_log (by positivity), inv_eq_one_div]

/-- Strict positivity `0 < pfGeomParam m`. -/
theorem pfGeomParam_pos (m : ℕ) : 0 < pfGeomParam m :=
  Real.exp_pos _

/-- Upper bound `pfGeomParam m < 1` for `2 ≤ m`. -/
theorem pfGeomParam_lt_one {m : ℕ} (hm : 2 ≤ m) : pfGeomParam m < 1 := by
  rw [pfGeomParam_def, Real.exp_lt_one_iff]
  linarith [pfPeriod_pos hm]

/-! ### 2. Powered Fejér Kernel and PF-CME Density -/

/-- Powered Fejér kernel `W_m(θ) := (Φ_m(θ))^{r_m}`. -/
noncomputable def poweredFejerKernel (m : ℕ) (θ : ℝ) : ℝ :=
  (fejerKernel m θ) ^ pfPower m

/-- Definitional formula for `poweredFejerKernel`. -/
theorem poweredFejerKernel_def (m : ℕ) (θ : ℝ) :
    poweredFejerKernel m θ = (fejerKernel m θ) ^ pfPower m := rfl

/-- Evenness of `poweredFejerKernel`. -/
@[simp, grind =] theorem poweredFejerKernel_neg (m : ℕ) (θ : ℝ) :
    poweredFejerKernel m (-θ) = poweredFejerKernel m θ := by
  simp [poweredFejerKernel]

/-- Periodicity of `poweredFejerKernel m` with period `2 * π`. -/
theorem poweredFejerKernel_periodic (m : ℕ) :
    Function.Periodic (poweredFejerKernel m) (2 * Real.pi) := by
  intro θ
  simp [poweredFejerKernel, fejerKernel_periodic m θ]

/-- Shift invariance of `poweredFejerKernel m` under integer multiples `2 * π * k`. -/
theorem poweredFejerKernel_add_two_pi_int_mul (m : ℕ) (θ : ℝ) (k : ℤ) :
    poweredFejerKernel m (θ + 2 * Real.pi * (k : ℝ)) = poweredFejerKernel m θ := by
  simpa [mul_comm] using (poweredFejerKernel_periodic m).int_mul k θ

/-- Continuity of `poweredFejerKernel m`. -/
@[fun_prop] theorem continuous_poweredFejerKernel (m : ℕ) :
    Continuous (poweredFejerKernel m) := by
  unfold poweredFejerKernel
  fun_prop

/-- Nonnegativity `0 ≤ W_m(θ)` for `1 ≤ m`. -/
theorem poweredFejerKernel_nonneg {m : ℕ} (hm : 1 ≤ m) (θ : ℝ) :
    0 ≤ poweredFejerKernel m θ :=
  pow_nonneg (fejerKernel_nonneg hm θ) _

/-- Uniform upper bound `W_m(θ) ≤ m^{r_m}` for `1 ≤ m`. -/
theorem poweredFejerKernel_le {m : ℕ} (hm : 1 ≤ m) (θ : ℝ) :
    poweredFejerKernel m θ ≤ (m : ℝ) ^ pfPower m :=
  pow_le_pow_left₀ (fejerKernel_nonneg hm θ) (fejerKernel_le hm θ) _

/-- Value of `poweredFejerKernel m` at `0` for `1 ≤ m`. -/
theorem poweredFejerKernel_zero {m : ℕ} (hm : 1 ≤ m) :
    poweredFejerKernel m 0 = (m : ℝ) ^ pfPower m := by
  simp [poweredFejerKernel, fejerKernel_zero hm]

/-- Unnormalized PF-CME density `exp(-t) * W_m(ω_m (t - 1))`. -/
noncomputable def pfDensityUnnorm (m : ℕ) (t : ℝ) : ℝ :=
  Real.exp (-t) * poweredFejerKernel m (pfFreq m * (t - 1))

/-- Definitional formula for `pfDensityUnnorm`. -/
theorem pfDensityUnnorm_def (m : ℕ) (t : ℝ) :
    pfDensityUnnorm m t = Real.exp (-t) * poweredFejerKernel m (pfFreq m * (t - 1)) := rfl

/-- Continuity of `pfDensityUnnorm m`. -/
@[fun_prop] theorem continuous_pfDensityUnnorm (m : ℕ) :
    Continuous (pfDensityUnnorm m) := by
  unfold pfDensityUnnorm
  fun_prop

/-- Nonnegativity of `pfDensityUnnorm m` for `1 ≤ m`. -/
theorem pfDensityUnnorm_nonneg {m : ℕ} (hm : 1 ≤ m) (t : ℝ) :
    0 ≤ pfDensityUnnorm m t :=
  mul_nonneg (Real.exp_pos _).le (poweredFejerKernel_nonneg hm _)

/-- Integrability of `pfDensityUnnorm m` on `(0, ∞)` for `1 ≤ m`. -/
theorem integrableOn_pfDensityUnnorm_Ioi {m : ℕ} (hm : 1 ≤ m) :
    IntegrableOn (pfDensityUnnorm m) (Ioi (0 : ℝ)) := by
  have hdom : IntegrableOn (fun t : ℝ ↦ (m : ℝ) ^ pfPower m * Real.exp (-1 * t)) (Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).const_mul _
  refine hdom.mono' (continuous_pfDensityUnnorm m).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
  rw [Real.norm_of_nonneg (pfDensityUnnorm_nonneg hm t), pfDensityUnnorm_def]
  have hle := poweredFejerKernel_le hm (pfFreq m * (t - 1))
  have hexp : Real.exp (-t) = Real.exp (-1 * t) := by ring_nf
  calc
    Real.exp (-t) * poweredFejerKernel m (pfFreq m * (t - 1))
        ≤ Real.exp (-t) * (m : ℝ) ^ pfPower m :=
          mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
    _ = (m : ℝ) ^ pfPower m * Real.exp (-1 * t) := by rw [hexp, mul_comm]

/-- Strict positivity of the normalizing integral `∫ t in Ioi 0, pfDensityUnnorm m t` for
`1 ≤ m`. -/
theorem integral_pfDensityUnnorm_Ioi_pos {m : ℕ} (hm : 1 ≤ m) :
    0 < ∫ t in Ioi (0 : ℝ), pfDensityUnnorm m t := by
  have hpos1 : 0 < pfDensityUnnorm m 1 := by
    rw [pfDensityUnnorm_def, sub_self, mul_zero, poweredFejerKernel_zero hm]
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  rw [integral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall (pfDensityUnnorm_nonneg hm))
    (integrableOn_pfDensityUnnorm_Ioi hm)]
  have hopen : IsOpen (Function.support (pfDensityUnnorm m)) :=
    isOpen_ne_fun (continuous_pfDensityUnnorm m) continuous_const
  rw [Measure.restrict_apply hopen.measurableSet]
  exact IsOpen.measure_pos (μ := volume) (hopen.inter isOpen_Ioi) ⟨(1 : ℝ), hpos1.ne', by norm_num⟩

/-- Normalizing constant `C_m := (∫ t in Ioi 0, pfDensityUnnorm m t)⁻¹`. -/
noncomputable def pfNormConst (m : ℕ) : ℝ :=
  (∫ t in Ioi (0 : ℝ), pfDensityUnnorm m t)⁻¹

/-- Definitional formula for `pfNormConst`. -/
theorem pfNormConst_def (m : ℕ) :
    pfNormConst m = (∫ t in Ioi (0 : ℝ), pfDensityUnnorm m t)⁻¹ := rfl

/-- Strict positivity `0 < pfNormConst m` for `1 ≤ m`. -/
theorem pfNormConst_pos {m : ℕ} (hm : 1 ≤ m) : 0 < pfNormConst m :=
  inv_pos.mpr (integral_pfDensityUnnorm_Ioi_pos hm)

/-- Normalized PF-CME density `f_m(t) = C_m exp(-t) W_m(ω_m (t - 1))` for `t ≥ 0` and `0` for
`t < 0`. -/
noncomputable def pfDensity (m : ℕ) (t : ℝ) : ℝ :=
  if 0 ≤ t then pfNormConst m * pfDensityUnnorm m t else 0

/-- Definitional formula for `pfDensity`. -/
theorem pfDensity_def (m : ℕ) (t : ℝ) :
    pfDensity m t = if 0 ≤ t then pfNormConst m * pfDensityUnnorm m t else 0 := rfl

/-- On `0 ≤ t`, `pfDensity m t = pfNormConst m * pfDensityUnnorm m t`. -/
@[simp] theorem pfDensity_of_nonneg {m : ℕ} {t : ℝ} (ht : 0 ≤ t) :
    pfDensity m t = pfNormConst m * pfDensityUnnorm m t := by
  simp [pfDensity, ht]

/-- On `t < 0`, `pfDensity m t = 0`. -/
@[simp] theorem pfDensity_of_neg {m : ℕ} {t : ℝ} (ht : t < 0) :
    pfDensity m t = 0 := by
  simp [pfDensity, not_le.mpr ht]

/-- Pointwise nonnegativity `0 ≤ pfDensity m t` for `1 ≤ m`. -/
theorem pfDensity_nonneg {m : ℕ} (hm : 1 ≤ m) (t : ℝ) : 0 ≤ pfDensity m t := by
  by_cases ht : 0 ≤ t
  · rw [pfDensity_of_nonneg ht]
    exact mul_nonneg (pfNormConst_pos hm).le (pfDensityUnnorm_nonneg hm t)
  · rw [pfDensity_of_neg (not_le.mp ht)]

/-- Measurability of `pfDensity m`. -/
@[fun_prop] theorem measurable_pfDensity (m : ℕ) : Measurable (pfDensity m) :=
  Measurable.ite measurableSet_Ici
    ((continuous_pfDensityUnnorm m).measurable.const_mul _) measurable_const

/-- Integrability of `pfDensity m` on `(0, ∞)` for `1 ≤ m`. -/
theorem integrableOn_pfDensity_Ioi {m : ℕ} (hm : 1 ≤ m) :
    IntegrableOn (pfDensity m) (Ioi (0 : ℝ)) := by
  refine IntegrableOn.congr_fun_ae ((integrableOn_pfDensityUnnorm_Ioi hm).const_mul (pfNormConst m))
    ?_
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioi]
  exact Eventually.of_forall fun t ht ↦ (pfDensity_of_nonneg (le_of_lt ht)).symm

/-- Integrability of `pfDensity m` on `ℝ` for `1 ≤ m`. -/
theorem integrable_pfDensity {m : ℕ} (hm : 1 ≤ m) :
    Integrable (pfDensity m) volume := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
  refine ⟨?_, integrableOn_pfDensity_Ioi hm⟩
  have hzero : IntegrableOn (fun _ : ℝ ↦ (0 : ℝ)) (Iic (0 : ℝ)) := integrableOn_zero
  refine hzero.congr_fun_ae ?_
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Iic]
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with t ht hle
  have hne : t ≠ 0 := by simpa using ht
  exact (pfDensity_of_neg (lt_of_le_of_ne hle hne)).symm

/-- Total integral `∫ t in Ioi 0, pfDensity m t = 1` for `1 ≤ m`. -/
theorem integral_pfDensity_Ioi {m : ℕ} (hm : 1 ≤ m) :
    ∫ t in Ioi (0 : ℝ), pfDensity m t = 1 := by
  have hcongr :
      ∫ t in Ioi (0 : ℝ), pfDensity m t =
        ∫ t in Ioi (0 : ℝ), pfNormConst m * pfDensityUnnorm m t := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    exact pfDensity_of_nonneg (le_of_lt ht)
  rw [hcongr, integral_const_mul, pfNormConst_def]
  exact inv_mul_cancel₀ (integral_pfDensityUnnorm_Ioi_pos hm).ne'

/-- Total integral `∫ t, pfDensity m t = 1` for `1 ≤ m`. -/
theorem integral_pfDensity {m : ℕ} (hm : 1 ≤ m) :
    ∫ t : ℝ, pfDensity m t = 1 := by
  have huniv : (univ : Set ℝ) = Iic 0 ∪ Ioi 0 := (Iic_union_Ioi).symm
  rw [← setIntegral_univ, huniv,
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      ((integrable_pfDensity hm).integrableOn) (integrableOn_pfDensity_Ioi hm)]
  have hleft : ∫ t in Iic (0 : ℝ), pfDensity m t = 0 := by
    rw [setIntegral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall (pfDensity_nonneg hm))
      ((integrable_pfDensity hm).integrableOn)]
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Iic]
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with t ht hle
    have hne : t ≠ 0 := by simpa using ht
    exact pfDensity_of_neg (lt_of_le_of_ne hle hne)
  rw [hleft, zero_add, integral_pfDensity_Ioi hm]

/-- The PF-CME probability distribution `X_m ~ PF-CME_m` on `ℝ`. -/
noncomputable def pfMeasure (m : ℕ) : Measure ℝ :=
  volume.withDensity (fun t ↦ ENNReal.ofReal (pfDensity m t))

/-- Definitional formula for `pfMeasure`. -/
theorem pfMeasure_def (m : ℕ) :
    pfMeasure m = volume.withDensity (fun t ↦ ENNReal.ofReal (pfDensity m t)) := rfl

/-- `pfMeasure m` is a probability measure on `ℝ` for every `1 ≤ m`. -/
theorem isProbabilityMeasure_pfMeasure {m : ℕ} (hm : 1 ≤ m) :
    IsProbabilityMeasure (pfMeasure m) where
  measure_univ := by
    rw [pfMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_pfDensity hm)
        (Eventually.of_forall (pfDensity_nonneg hm)),
      integral_pfDensity hm, ENNReal.ofReal_one]

end Papers.arxiv_2604_26304
