module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Kushaeva, S. Nasyrov, "Comparison of
   hyperbolic metric and triangular ratio metric in a square", arXiv:2602.04733,
   https://arxiv.org/abs/2602.04733. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Lemniscate
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Order.IntermediateValue

/-!
# Analytic Constants, Elliptic Integrals, and Rational Bounds

This module defines the real-analytic constants, special integral functions, and verified rational
bounds used in the comparison of the hyperbolic metric and the triangular ratio metric in the unit
square `[-1, 1]^2`.

## Main declarations

* `Cconst`, `Clambda0`: the Schwarz-Christoffel normalizing constant
  `∫ t in 0..1, (1 + t ^ 4) ^ (-1 / 2)` and the sharp ratio constant `2 * Cconst`, identified
  with `TauCeti.Real.lemniscateConstant / (2 * √2)` and `TauCeti.Real.legendreK (1 / √2)`.
* `Bfun`, `Afun`, `Ffun`, `Phifun`, `Efun`: the auxiliary elliptic-integral and distortion
  functions on `[0, 1]` and `(0, 1)`.
* `aOfR`, `rOfA`, `r0`, `a0`: the bijection between radial disk parameters `r ∈ [0, 1)` and square
  side parameters `a ∈ [0, 1)`, together with the threshold `r0 = 625623 / 1000000` and `a0`.
* `Ffun_strictAntiOn`, `Efun_strictMonoOn`: strict monotonicity properties on `(0, 1)` and
  `(0, r0]`.
* `Cconst_bounds`, `Bfun_r0_bounds`, `Ffun_r0_lt_one`, `a0_bounds`, `Afun_r0_bounds`,
  `Efun_r0_bounds`, `gamma1_gt`, `gamma2_gt`: rigorous rational bounds established via AGM
  convergence and degree-6 polynomial sandwiches.
-/

@[expose] public section

open MeasureTheory Real Set

namespace Papers.arxiv_2602_04733

/-! ### Definitions -/

/-- The Schwarz-Christoffel normalizing constant `∫ t in 0..1, (1 + t ^ 4) ^ (-1 / 2)`. -/
noncomputable def Cconst : ℝ :=
  ∫ t in (0 : ℝ)..1, (1 + t ^ 4) ^ (-1 / 2 : ℝ)

/-- Defining equation for `Cconst`. -/
theorem Cconst_def : Cconst = ∫ t in (0 : ℝ)..1, (1 + t ^ 4) ^ (-1 / 2 : ℝ) := rfl

/-- The sharp upper comparison constant `2 * Cconst` for the square `[-1, 1]^2`. -/
noncomputable def Clambda0 : ℝ := 2 * Cconst

/-- Defining equation for `Clambda0`. -/
theorem Clambda0_def : Clambda0 = 2 * Cconst := rfl

/-- The diagonal-radius integral `B(r) = ∫ t in 0..r, (1 - t ^ 4) ^ (-1 / 2)`. -/
noncomputable def Bfun (r : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..r, (1 - t ^ 4) ^ (-1 / 2 : ℝ)

/-- Defining equation for `Bfun`. -/
theorem Bfun_def (r : ℝ) : Bfun r = ∫ t in (0 : ℝ)..r, (1 - t ^ 4) ^ (-1 / 2 : ℝ) := rfl

/-- The derivative deviation bound `A(r) = √(1 + r ^ 4) - 1`. -/
noncomputable def Afun (r : ℝ) : ℝ := √(1 + r ^ 4) - 1

/-- Defining equation for `Afun`. -/
theorem Afun_def (r : ℝ) : Afun r = √(1 + r ^ 4) - 1 := rfl

/-- The large-`a` comparison quotient `F(r) = √2 * r / ((1 + r ^ 2) * B(r))`. -/
noncomputable def Ffun (r : ℝ) : ℝ := √2 * r / ((1 + r ^ 2) * Bfun r)

/-- Defining equation for `Ffun`. -/
theorem Ffun_def (r : ℝ) : Ffun r = √2 * r / ((1 + r ^ 2) * Bfun r) := rfl

/-- The denominator-perturbation sum `Φ(r) = A(r) + 2 A(r) B(r)^2 + A(r)^2 B(r)^2`. -/
noncomputable def Phifun (r : ℝ) : ℝ :=
  Afun r + 2 * Afun r * Bfun r ^ 2 + Afun r ^ 2 * Bfun r ^ 2

/-- Defining equation for `Phifun`. -/
theorem Phifun_def (r : ℝ) :
    Phifun r = Afun r + 2 * Afun r * Bfun r ^ 2 + Afun r ^ 2 * Bfun r ^ 2 := rfl

/-- The normalized small-`a` quotient `E(r) = A(r) / B(r)^2 + 2 A(r) + A(r)^2`. -/
noncomputable def Efun (r : ℝ) : ℝ :=
  Afun r / Bfun r ^ 2 + 2 * Afun r + Afun r ^ 2

/-- Defining equation for `Efun`. -/
theorem Efun_def (r : ℝ) : Efun r = Afun r / Bfun r ^ 2 + 2 * Afun r + Afun r ^ 2 := rfl

/-- The threshold radius `r0 = 0.625623`. -/
noncomputable def r0 : ℝ := 625623 / 1000000

/-- Defining equation for `r0`. -/
theorem r0_def : r0 = 625623 / 1000000 := rfl

/-- The half-side parameter `a(r) = B(r) / (√2 * Cconst)` corresponding to radius `r`. -/
noncomputable def aOfR (r : ℝ) : ℝ := Bfun r / (√2 * Cconst)

/-- Defining equation for `aOfR`. -/
theorem aOfR_def (r : ℝ) : aOfR r = Bfun r / (√2 * Cconst) := rfl

/-- The threshold square parameter `a0 = B(r0) / (√2 * Cconst)`. -/
noncomputable def a0 : ℝ := Bfun r0 / (√2 * Cconst)

/-- Defining equation for `a0`. -/
theorem a0_def : a0 = Bfun r0 / (√2 * Cconst) := rfl

/-- `a0` equals `aOfR r0`. -/
theorem a0_eq_aOfR : a0 = aOfR r0 := rfl

/-- The inverse map `r(a)` of `aOfR` on `[0, 1)`. -/
noncomputable def rOfA (a : ℝ) : ℝ :=
  sSup {r : ℝ | r ∈ Set.Ico (0 : ℝ) 1 ∧ aOfR r ≤ a}

/-- Defining equation for `rOfA`. -/
theorem rOfA_def (a : ℝ) :
    rOfA a = sSup {r : ℝ | r ∈ Set.Ico (0 : ℝ) 1 ∧ aOfR r ≤ a} := rfl

/-! ### Exact Identities for `Cconst` and `Clambda0` -/

private lemma one_add_pow_four_pos (t : ℝ) : 0 < 1 + t ^ 4 := by positivity

private lemma continuous_one_add_pow_four_rpow :
    Continuous (fun t : ℝ => (1 + t ^ 4) ^ (-1 / 2 : ℝ)) :=
  (continuous_const.add (continuous_id.pow 4)).rpow_const fun t =>
    Or.inl (one_add_pow_four_pos t).ne'

/-- The integrand `(1 + t ^ 4) ^ (-1 / 2)` is interval integrable on every bounded interval. -/
theorem intervalIntegrable_one_add_pow_four_rpow (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ => (1 + t ^ 4) ^ (-1 / 2 : ℝ)) volume a b :=
  continuous_one_add_pow_four_rpow.intervalIntegrable a b

/-- The algebraic substitution `u(t) = √2 * t / √(1 + t ^ 4)` sends `0 ↦ 0`, `1 ↦ 1`, and
identifies `Bfun 1` with `√2 * Cconst`. -/
theorem Bfun_one : Bfun 1 = √2 * Cconst := by
  let u : ℝ → ℝ := fun t => √2 * t / √(1 + t ^ 4)
  let u' : ℝ → ℝ := fun t => √2 * (1 - t ^ 4) / ((1 + t ^ 4) * √(1 + t ^ 4))
  have hu_cont : ContinuousOn u (uIcc (0 : ℝ) 1) := by
    refine (Continuous.div (continuous_const.mul continuous_id) ?_ ?_).continuousOn
    · exact (continuous_const.add (continuous_id.pow 4)).sqrt
    · intro t
      exact (Real.sqrt_pos.mpr (one_add_pow_four_pos t)).ne'
  have hu_deriv : ∀ t ∈ Ioo (min (0 : ℝ) 1) (max 0 1), HasDerivAt u (u' t) t := by
    intro t _
    have hpos : 0 < 1 + t ^ 4 := one_add_pow_four_pos t
    have hsqrt_pos : 0 < √(1 + t ^ 4) := Real.sqrt_pos.mpr hpos
    have h1 : HasDerivAt (fun x : ℝ => √2 * x) (√2 * 1) t :=
      (hasDerivAt_id t).const_mul √2
    have hpow : HasDerivAt (fun x : ℝ => 1 + x ^ 4) (4 * t ^ 3) t := by
      simpa using ((hasDerivAt_pow 4 t).const_add (1 : ℝ))
    have h2 : HasDerivAt (fun x : ℝ => √(1 + x ^ 4)) (4 * t ^ 3 / (2 * √(1 + t ^ 4))) t :=
      hpow.sqrt hpos.ne'
    refine (h1.div h2 hsqrt_pos.ne').congr_deriv ?_
    dsimp only [u']
    have hsq : √(1 + t ^ 4) ^ 2 = 1 + t ^ 4 := Real.sq_sqrt hpos.le
    field_simp [hsqrt_pos.ne', hpos.ne']
    rw [hsq]
    ring
  have hu_nonneg : ∀ t ∈ Ioo (min (0 : ℝ) 1) (max 0 1), 0 ≤ u' t := by
    intro t ht
    rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at ht
    have ht4 : t ^ 4 ≤ 1 := by
      have : t ^ 4 ≤ (1 : ℝ) ^ 4 := pow_le_pow_left₀ ht.1.le ht.2.le 4
      linarith
    dsimp only [u']
    have hpos : 0 < 1 + t ^ 4 := one_add_pow_four_pos t
    positivity
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (g := fun s : ℝ => (1 - s ^ 4) ^ (-1 / 2 : ℝ)) hu_cont hu_deriv hu_nonneg
  have hu0 : u 0 = 0 := by simp [u]
  have hu1 : u 1 = 1 := by
    simp only [u, one_pow, mul_one]
    norm_num
  rw [hu0, hu1] at hsub
  have hcongr :
      ∫ t in (0 : ℝ)..1, ((fun s : ℝ => (1 - s ^ 4) ^ (-1 / 2 : ℝ)) ∘ u) t * u' t =
        ∫ t in (0 : ℝ)..1, √2 * (1 + t ^ 4) ^ (-1 / 2 : ℝ) := by
    refine intervalIntegral.integral_congr_uIoo fun t ht => ?_
    rw [uIoo_of_lt zero_lt_one] at ht
    dsimp only [Function.comp_apply, u, u']
    have hpos : 0 < 1 + t ^ 4 := one_add_pow_four_pos t
    have hsub_pos : 0 < 1 - t ^ 4 := by
      have : t ^ 4 < (1 : ℝ) ^ 4 := pow_lt_pow_left₀ ht.2 ht.1.le (by norm_num)
      linarith
    have hsqrt_pos : 0 < √(1 + t ^ 4) := Real.sqrt_pos.mpr hpos
    have hsqrt2 : (√2 : ℝ) ^ 4 = 4 := by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt zero_le_two]
      norm_num
    have hsqrt_t : (√(1 + t ^ 4)) ^ 4 = (1 + t ^ 4) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt hpos.le]
    have hfac : 1 - (√2 * t / √(1 + t ^ 4)) ^ 4 = ((1 - t ^ 4) / (1 + t ^ 4)) ^ 2 := by
      rw [div_pow, mul_pow, hsqrt2, hsqrt_t]
      field_simp [hpos.ne']
      ring
    have hq_pos : 0 < (1 - t ^ 4) / (1 + t ^ 4) := div_pos hsub_pos hpos
    rw [hfac, ← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le]
    norm_num
    rw [Real.rpow_neg_one, inv_div, Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow]
    field_simp [hsub_pos.ne', hpos.ne', hsqrt_pos.ne']
  rw [Bfun_def, ← hsub, hcongr, intervalIntegral.integral_const_mul, ← Cconst_def]

/-- Exact relation between `Cconst` and Gauss's lemniscate constant. -/
theorem Cconst_eq_lemniscateConstant :
    Cconst = TauCeti.Real.lemniscateConstant / (2 * √2) := by
  have hlem : TauCeti.Real.lemniscateConstant = 2 * Bfun 1 := by
    rw [TauCeti.Real.lemniscateConstant_def, Bfun_def]
  rw [hlem, Bfun_one]
  have h2 : (0 : ℝ) < √2 := by positivity
  field_simp [h2.ne']

/-- Exact relation between `Clambda0` and Legendre's complete elliptic integral `K(1 / √2)`. -/
theorem Clambda0_eq_legendreK : Clambda0 = TauCeti.Real.legendreK (1 / √2) := by
  rw [Clambda0_def, Cconst_eq_lemniscateConstant,
    TauCeti.Real.lemniscateConstant_eq_sqrt_two_mul_legendreK]
  have h2 : (0 : ℝ) < √2 := by positivity
  field_simp [h2.ne']

/-- `Cconst` is strictly positive. -/
theorem Cconst_pos : 0 < Cconst := by
  rw [Cconst_eq_lemniscateConstant]
  exact div_pos TauCeti.Real.lemniscateConstant_pos (by positivity)

/-- `Clambda0` is strictly positive. -/
theorem Clambda0_pos : 0 < Clambda0 := by
  rw [Clambda0_def]
  exact mul_pos two_pos Cconst_pos

/-! ### Continuity, Integrability, and Derivatives of `Bfun` -/

/-- The integrand `(1 - t ^ 4) ^ (-1 / 2)` is interval integrable on `0..r` for `r ∈ [0, 1]`. -/
theorem intervalIntegrable_Bfun {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun t : ℝ => (1 - t ^ 4) ^ (-1 / 2 : ℝ)) volume 0 r := by
  refine TauCeti.Real.intervalIntegrable_one_sub_pow_four_rpow.mono_set ?_
  rw [uIcc_of_le hr.1, uIcc_of_le zero_le_one]
  exact Icc_subset_Icc_right hr.2

private lemma one_sub_pow_four_pos_of_mem_Ioo {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    0 < 1 - t ^ 4 := by
  have h2 : t ^ 2 < 1 := by nlinarith [ht.1, ht.2]
  have h4 : t ^ 4 < 1 := by nlinarith [sq_nonneg t]
  linarith

private lemma continuousOn_one_sub_pow_four_rpow_Ioo :
    ContinuousOn (fun t : ℝ => (1 - t ^ 4) ^ (-1 / 2 : ℝ)) (Ioo (-1) 1) := by
  refine (ContinuousOn.sub continuousOn_const (continuousOn_id.pow 4)).rpow_const
    fun t ht => Or.inl ?_
  exact (one_sub_pow_four_pos_of_mem_Ioo ht).ne'

/-- `Bfun 0 = 0`. -/
@[simp]
theorem Bfun_zero : Bfun 0 = 0 := by
  simp [Bfun]

/-- `Bfun` is continuous on `[0, 1]`. -/
theorem continuousOn_Bfun : ContinuousOn Bfun (Icc 0 1) := by
  have h := intervalIntegral.continuousOn_primitive_interval'
    TauCeti.Real.intervalIntegrable_one_sub_pow_four_rpow
    (a := (0 : ℝ)) (left_mem_uIcc)
  rw [uIcc_of_le zero_le_one] at h
  exact h

/-- `Bfun` is strictly increasing on `[0, 1]`. -/
theorem Bfun_strictMonoOn : StrictMonoOn Bfun (Icc 0 1) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  have hi1 := intervalIntegrable_Bfun hr₁
  have hi12 : IntervalIntegrable (fun t : ℝ => (1 - t ^ 4) ^ (-1 / 2 : ℝ)) volume r₁ r₂ := by
    refine TauCeti.Real.intervalIntegrable_one_sub_pow_four_rpow.mono_set ?_
    rw [uIcc_of_le hlt.le, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc hr₁.1 hr₂.2
  have hsub : Bfun r₂ - Bfun r₁ = ∫ t in r₁..r₂, (1 - t ^ 4) ^ (-1 / 2 : ℝ) := by
    rw [Bfun_def, Bfun_def, sub_eq_iff_eq_add',
      intervalIntegral.integral_add_adjacent_intervals hi1 hi12]
  rw [← sub_pos, hsub]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on hi12 (fun t ht => ?_) hlt
  have ht0 : -1 < t := by linarith [hr₁.1, ht.1]
  have ht1 : t < 1 := by linarith [hr₂.2, ht.2]
  exact Real.rpow_pos_of_pos (one_sub_pow_four_pos_of_mem_Ioo ⟨ht0, ht1⟩) _

/-- `Bfun` is strictly increasing on `[0, 1)`. -/
theorem Bfun_strictMonoOn_Ico : StrictMonoOn Bfun (Ico 0 1) :=
  Bfun_strictMonoOn.mono Ico_subset_Icc_self

/-- `Bfun r > 0` for `0 < r ≤ 1`. -/
theorem Bfun_pos {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) : 0 < Bfun r := by
  simpa using Bfun_strictMonoOn ⟨le_rfl, zero_le_one⟩ ⟨hr0.le, hr1⟩ hr0

/-- Derivative of `Bfun` on `(0, 1)`. -/
theorem hasDerivAt_Bfun {r : ℝ} (hr : r ∈ Ioo 0 1) :
    HasDerivAt Bfun ((1 - r ^ 4) ^ (-1 / 2 : ℝ)) r := by
  refine intervalIntegral.integral_hasDerivAt_right
    (intervalIntegrable_Bfun ⟨hr.1.le, hr.2.le⟩) ?_ ?_
  · exact continuousOn_one_sub_pow_four_rpow_Ioo.stronglyMeasurableAtFilter
      isOpen_Ioo r ⟨by linarith [hr.1], hr.2⟩
  · refine continuousOn_one_sub_pow_four_rpow_Ioo.continuousAt ?_
    exact isOpen_Ioo.mem_nhds ⟨by linarith [hr.1], hr.2⟩

/-- For `r ∈ (0, 1)`, `r < Bfun r`. -/
theorem Bfun_gt_self {r : ℝ} (hr : r ∈ Ioo 0 1) : r < Bfun r := by
  have hc : ContinuousOn (fun t : ℝ => (1 - t ^ 4) ^ (-1 / 2 : ℝ)) (Icc 0 r) :=
    continuousOn_one_sub_pow_four_rpow_Ioo.mono fun t ht =>
      ⟨by linarith [ht.1], by linarith [ht.2, hr.2]⟩
  have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hr.1
    (continuousOn_const (c := (1 : ℝ))) hc (fun t ht => ?_) ⟨r, ⟨hr.1.le, le_rfl⟩, ?_⟩
  · simpa [Bfun_def] using hlt
  · have hpos : 0 < 1 - t ^ 4 :=
      one_sub_pow_four_pos_of_mem_Ioo ⟨by linarith [ht.1], by linarith [ht.2, hr.2]⟩
    have hle : 1 - t ^ 4 ≤ 1 := by
      have : 0 ≤ t ^ 4 := pow_nonneg ht.1.le 4
      linarith
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hpos hle (by norm_num)
  · have hpos : 0 < 1 - r ^ 4 :=
      one_sub_pow_four_pos_of_mem_Ioo ⟨by linarith [hr.1], hr.2⟩
    have hlt1 : 1 - r ^ 4 < 1 := by
      have : 0 < r ^ 4 := pow_pos hr.1 4
      linarith
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg hpos.le,
      one_lt_inv₀ (Real.rpow_pos_of_pos hpos _), ← Real.sqrt_eq_rpow, Real.sqrt_lt' one_pos]
    linarith

/-- For `r ∈ (0, r0]`, `r < Bfun r`. -/
theorem Bfun_gt_self_of_mem_Ioc {r : ℝ} (hr : r ∈ Ioc 0 r0) : r < Bfun r :=
  Bfun_gt_self ⟨hr.1, lt_of_le_of_lt hr.2 (by norm_num [r0_def])⟩

/-- Upper integral bound `Bfun r < r * (1 - r ^ 4) ^ (-1 / 2)` for `r ∈ (0, 1)`. -/
theorem Bfun_lt_mul_integrand {r : ℝ} (hr : r ∈ Ioo 0 1) :
    Bfun r < r * (1 - r ^ 4) ^ (-1 / 2 : ℝ) := by
  have hc : ContinuousOn (fun t : ℝ => (1 - t ^ 4) ^ (-1 / 2 : ℝ)) (Icc 0 r) :=
    continuousOn_one_sub_pow_four_rpow_Ioo.mono fun t ht =>
      ⟨by linarith [ht.1], by linarith [ht.2, hr.2]⟩
  have hpos_r : 0 < 1 - r ^ 4 := one_sub_pow_four_pos_of_mem_Ioo ⟨by linarith [hr.1], hr.2⟩
  have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hr.1
    hc (continuousOn_const (c := (1 - r ^ 4) ^ (-1 / 2 : ℝ)))
    (fun t ht => ?_) ⟨0, ⟨le_rfl, hr.1.le⟩, ?_⟩
  · simpa [Bfun_def, smul_eq_mul] using hlt
  · have hle : 1 - r ^ 4 ≤ 1 - t ^ 4 := by
      have : t ^ 4 ≤ r ^ 4 := pow_le_pow_left₀ ht.1.le ht.2 4
      linarith
    exact Real.rpow_le_rpow_of_nonpos hpos_r hle (by norm_num)
  · have hlt1 : 1 - r ^ 4 < 1 := by
      have : 0 < r ^ 4 := pow_pos hr.1 4
      linarith
    rw [zero_pow (by norm_num), sub_zero, Real.one_rpow,
      show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg hpos_r.le,
      one_lt_inv₀ (Real.rpow_pos_of_pos hpos_r _), ← Real.sqrt_eq_rpow, Real.sqrt_lt' one_pos]
    linarith

/-! ### Bijection `aOfR` and Inverse `rOfA` -/

/-- `aOfR 0 = 0`. -/
@[simp]
theorem aOfR_zero : aOfR 0 = 0 := by
  simp [aOfR_def]

/-- `aOfR 1 = 1`. -/
@[simp]
theorem aOfR_one : aOfR 1 = 1 := by
  have hden : (√2 * Cconst) ≠ 0 := (mul_pos (by positivity) Cconst_pos).ne'
  rw [aOfR_def, Bfun_one, div_self hden]

/-- `aOfR` is continuous on `[0, 1]`. -/
theorem continuousOn_aOfR : ContinuousOn aOfR (Icc 0 1) :=
  continuousOn_Bfun.div_const _

/-- `aOfR` is strictly increasing on `[0, 1]`. -/
theorem aOfR_strictMonoOn : StrictMonoOn aOfR (Icc 0 1) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  have hden : 0 < √2 * Cconst := mul_pos (by positivity) Cconst_pos
  exact div_lt_div_of_pos_right (Bfun_strictMonoOn hr₁ hr₂ hlt) hden

/-- `aOfR` maps `[0, 1)` bijectively onto `[0, 1)`. -/
theorem aOfR_bijOn : BijOn aOfR (Ico 0 1) (Ico 0 1) := by
  have hmaps : MapsTo aOfR (Ico 0 1) (Ico 0 1) := by
    intro r hr
    refine ⟨?_, ?_⟩
    · rw [← aOfR_zero]
      exact (aOfR_strictMonoOn.monotoneOn) ⟨le_rfl, zero_le_one⟩ ⟨hr.1, hr.2.le⟩ hr.1
    · rw [← aOfR_one]
      exact aOfR_strictMonoOn ⟨hr.1, hr.2.le⟩ ⟨zero_le_one, le_rfl⟩ hr.2
  refine ⟨hmaps, (aOfR_strictMonoOn.mono Ico_subset_Icc_self).injOn, ?_⟩
  intro a ha
  have hmem : a ∈ Icc (aOfR 0) (aOfR 1) := by
    simpa [aOfR_zero, aOfR_one] using ⟨ha.1, ha.2.le⟩
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc zero_le_one continuousOn_aOfR hmem
  have hr1 : r < 1 := by
    refine lt_of_le_of_ne hr.2 ?_
    intro h
    rw [h, aOfR_one] at hreq
    linarith [ha.2]
  exact ⟨r, ⟨hr.1, hr1⟩, hreq⟩

private lemma exists_unique_preimage_aOfR {a : ℝ} (ha : a ∈ Ico (0 : ℝ) 1) :
    ∃ r ∈ Ico (0 : ℝ) 1, aOfR r = a :=
  aOfR_bijOn.surjOn ha

private lemma rOfA_eq_of_aOfR_eq {a r₁ : ℝ} (hr₁ : r₁ ∈ Ico (0 : ℝ) 1) (heq : aOfR r₁ = a) :
    rOfA a = r₁ := by
  let S : Set ℝ := {r : ℝ | r ∈ Ico (0 : ℝ) 1 ∧ aOfR r ≤ a}
  have hS : S = Icc 0 r₁ := by
    ext r
    simp only [S, mem_ofPred_eq, mem_Ico, mem_Icc]
    constructor
    · rintro ⟨hr, hla⟩
      refine ⟨hr.1, ?_⟩
      by_contra! hlt
      have := aOfR_strictMonoOn ⟨hr₁.1, hr₁.2.le⟩ ⟨hr.1, hr.2.le⟩ hlt
      linarith
    · rintro ⟨hr0, hle⟩
      refine ⟨⟨hr0, lt_of_le_of_lt hle hr₁.2⟩, ?_⟩
      rw [← heq]
      exact aOfR_strictMonoOn.monotoneOn ⟨hr0, (lt_of_le_of_lt hle hr₁.2).le⟩
        ⟨hr₁.1, hr₁.2.le⟩ hle
  rw [rOfA_def, show {r : ℝ | r ∈ Ico (0 : ℝ) 1 ∧ aOfR r ≤ a} = S from rfl, hS,
    csSup_Icc hr₁.1]

/-- `rOfA 0 = 0`. -/
@[simp]
theorem rOfA_zero : rOfA 0 = 0 :=
  rOfA_eq_of_aOfR_eq ⟨le_rfl, zero_lt_one⟩ aOfR_zero

/-- `rOfA a ∈ [0, 1)` when `a ∈ [0, 1)`. -/
theorem rOfA_mem_Ico {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) : rOfA a ∈ Ico (0 : ℝ) 1 := by
  obtain ⟨r₁, hr₁, hreq⟩ := exists_unique_preimage_aOfR ⟨ha0, ha1⟩
  rwa [rOfA_eq_of_aOfR_eq hr₁ hreq]

/-- `aOfR (rOfA a) = a` when `a ∈ [0, 1)`. -/
theorem aOfR_rOfA {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) : aOfR (rOfA a) = a := by
  obtain ⟨r₁, hr₁, hreq⟩ := exists_unique_preimage_aOfR ⟨ha0, ha1⟩
  rwa [rOfA_eq_of_aOfR_eq hr₁ hreq]

/-- `Bfun (rOfA a) = √2 * Cconst * a` when `a ∈ [0, 1)`. -/
theorem Bfun_rOfA {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) : Bfun (rOfA a) = √2 * Cconst * a := by
  have hden : (√2 * Cconst) ≠ 0 := (mul_pos (by positivity) Cconst_pos).ne'
  have h := aOfR_rOfA ha0 ha1
  rw [aOfR_def, div_eq_iff hden] at h
  simpa [mul_comm] using h

/-- `rOfA (aOfR r) = r` when `r ∈ [0, 1)`. -/
theorem rOfA_aOfR {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) : rOfA (aOfR r) = r :=
  rOfA_eq_of_aOfR_eq ⟨hr0, hr1⟩ rfl

/-- `rOfA a ∈ (0, 1)` when `a ∈ (0, 1)`. -/
theorem rOfA_mem_Ioo {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) : rOfA a ∈ Ioo (0 : ℝ) 1 := by
  have hm := rOfA_mem_Ico ha0.le ha1
  refine ⟨lt_of_le_of_ne hm.1 ?_, hm.2⟩
  intro h
  have ha_eq := aOfR_rOfA ha0.le ha1
  rw [← h, aOfR_zero] at ha_eq
  linarith

/-- `rOfA` is strictly increasing on `[0, 1)`. -/
theorem rOfA_strictMonoOn : StrictMonoOn rOfA (Ico 0 1) := by
  intro a₁ ha₁ a₂ ha₂ hlt
  by_contra! hle
  have hm1 := rOfA_mem_Ico ha₁.1 ha₁.2
  have hm2 := rOfA_mem_Ico ha₂.1 ha₂.2
  have hmono := aOfR_strictMonoOn.monotoneOn ⟨hm2.1, hm2.2.le⟩ ⟨hm1.1, hm1.2.le⟩ hle
  rw [aOfR_rOfA ha₁.1 ha₁.2, aOfR_rOfA ha₂.1 ha₂.2] at hmono
  linarith

/-- `r0 ∈ (0, 1)`. -/
theorem r0_mem_Ioo : r0 ∈ Ioo (0 : ℝ) 1 := by
  norm_num [r0_def]

/-- `a0 ∈ (0, 1)`. -/
theorem a0_mem_Ioo : a0 ∈ Ioo (0 : ℝ) 1 := by
  have hm := aOfR_bijOn.mapsTo ⟨r0_mem_Ioo.1.le, r0_mem_Ioo.2⟩
  rw [← a0_eq_aOfR] at hm
  refine ⟨lt_of_le_of_ne hm.1 ?_, hm.2⟩
  intro h
  have hB : Bfun r0 = 0 := by
    have hden : (√2 * Cconst) ≠ 0 := (mul_pos (by positivity) Cconst_pos).ne'
    rw [a0_def, eq_comm, div_eq_zero_iff] at h
    exact h.resolve_right hden
  have hpos := Bfun_pos r0_mem_Ioo.1 r0_mem_Ioo.2.le
  linarith

/-- `rOfA a0 = r0`. -/
@[simp]
theorem rOfA_a0 : rOfA a0 = r0 := by
  rw [a0_eq_aOfR]
  exact rOfA_aOfR r0_mem_Ioo.1.le r0_mem_Ioo.2

/-! ### Properties of `Afun`, `Phifun`, `Ffun`, and `Efun` -/

/-- `Afun 0 = 0`. -/
@[simp]
theorem Afun_zero : Afun 0 = 0 := by
  simp [Afun_def]

/-- `0 ≤ Afun r` for all real `r`. -/
theorem Afun_nonneg (r : ℝ) : 0 ≤ Afun r := by
  rw [Afun_def, sub_nonneg]
  have h4 : 0 ≤ r ^ 4 := by
    rw [show r ^ 4 = (r ^ 2) ^ 2 by ring]
    exact sq_nonneg (r ^ 2)
  exact Real.le_sqrt_of_sq_le (by linarith)

/-- `0 < Afun r` whenever `r ≠ 0`. -/
theorem Afun_pos {r : ℝ} (hr : r ≠ 0) : 0 < Afun r := by
  rw [Afun_def, sub_pos]
  refine Real.lt_sqrt_of_sq_lt ?_
  have : 0 < r ^ 4 := by
    rw [show r ^ 4 = (r ^ 2) ^ 2 by ring]
    exact sq_pos_iff.mpr (pow_ne_zero 2 hr)
  linarith

/-- `Afun` is strictly increasing on `[0, ∞)`. -/
theorem Afun_strictMonoOn : StrictMonoOn Afun (Ici 0) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  rw [Afun_def, Afun_def, sub_lt_sub_iff_right]
  refine Real.sqrt_lt_sqrt (one_add_pow_four_pos r₁).le ?_
  have : r₁ ^ 4 < r₂ ^ 4 := pow_lt_pow_left₀ hlt hr₁ (by norm_num)
  linarith

/-- `Phifun r = Efun r * Bfun r ^ 2` for `r ∈ (0, 1)`. -/
theorem Phifun_eq {r : ℝ} (hr : r ∈ Ioo 0 1) : Phifun r = Efun r * Bfun r ^ 2 := by
  have hB : Bfun r ≠ 0 := (Bfun_pos hr.1 hr.2.le).ne'
  rw [Phifun_def, Efun_def]
  field_simp [hB]

/-- Derivative of `Ffun` on `(0, 1)`. -/
theorem hasDerivAt_Ffun {r : ℝ} (hr : r ∈ Ioo 0 1) :
    HasDerivAt Ffun
      (√2 * ((1 - r ^ 2) * Bfun r - r * (1 + r ^ 2) * (1 - r ^ 4) ^ (-1 / 2 : ℝ)) /
        ((1 + r ^ 2) * Bfun r) ^ 2) r := by
  have hB : HasDerivAt Bfun ((1 - r ^ 4) ^ (-1 / 2 : ℝ)) r := hasDerivAt_Bfun hr
  have hpoly : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * r) r := by
    simpa using (hasDerivAt_pow 2 r).const_add (1 : ℝ)
  have hden : HasDerivAt (fun x : ℝ => (1 + x ^ 2) * Bfun x)
      (2 * r * Bfun r + (1 + r ^ 2) * (1 - r ^ 4) ^ (-1 / 2 : ℝ)) r :=
    hpoly.mul hB
  have hnum : HasDerivAt (fun x : ℝ => √2 * x) (√2 * 1) r := (hasDerivAt_id r).const_mul √2
  have hB_pos : 0 < Bfun r := Bfun_pos hr.1 hr.2.le
  have hden_ne : (1 + r ^ 2) * Bfun r ≠ 0 := by positivity
  refine (hnum.div hden hden_ne).congr_deriv ?_
  ring

/-- `Ffun` is strictly decreasing on `(0, 1)`. -/
theorem Ffun_strictAntiOn : StrictAntiOn Ffun (Ioo 0 1) := by
  have hderiv : ∀ r ∈ Ioo (0 : ℝ) 1,
      HasDerivAt Ffun
        (√2 * ((1 - r ^ 2) * Bfun r - r * (1 + r ^ 2) * (1 - r ^ 4) ^ (-1 / 2 : ℝ)) /
          ((1 + r ^ 2) * Bfun r) ^ 2) r :=
    fun _ hr => hasDerivAt_Ffun hr
  have hcont : ContinuousOn Ffun (Ioo 0 1) := fun r hr =>
    (hderiv r hr).continuousAt.continuousWithinAt
  have hint_eq : interior (Ioo (0 : ℝ) 1) = Ioo 0 1 := interior_Ioo
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ioo 0 1) hcont
    (fun r hr => (hderiv r (hint_eq ▸ hr)).hasDerivWithinAt) fun r hr => ?_
  rw [hint_eq] at hr
  have hB_lt : Bfun r < r * (1 - r ^ 4) ^ (-1 / 2 : ℝ) := Bfun_lt_mul_integrand hr
  have hB_pos : 0 < Bfun r := Bfun_pos hr.1 hr.2.le
  have h1r2 : 0 < 1 - r ^ 2 := by
    have : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
    linarith
  have hr4 : 0 < 1 - r ^ 4 := one_sub_pow_four_pos_of_mem_Ioo ⟨by linarith [hr.1], hr.2⟩
  have hrpow : 0 < (1 - r ^ 4) ^ (-1 / 2 : ℝ) := Real.rpow_pos_of_pos hr4 _
  have hstep1 : (1 - r ^ 2) * Bfun r < (1 - r ^ 2) * (r * (1 - r ^ 4) ^ (-1 / 2 : ℝ)) :=
    mul_lt_mul_of_pos_left hB_lt h1r2
  have hstep2 : (1 - r ^ 2) * (r * (1 - r ^ 4) ^ (-1 / 2 : ℝ)) <
      (1 + r ^ 2) * (r * (1 - r ^ 4) ^ (-1 / 2 : ℝ)) := by
    refine mul_lt_mul_of_pos_right ?_ (mul_pos hr.1 hrpow)
    nlinarith [sq_pos_iff.mpr hr.1.ne']
  have hnum_neg :
      √2 * ((1 - r ^ 2) * Bfun r - r * (1 + r ^ 2) * (1 - r ^ 4) ^ (-1 / 2 : ℝ)) < 0 := by
    refine mul_neg_of_pos_of_neg (by positivity) ?_
    linarith
  exact div_neg_of_neg_of_pos hnum_neg (sq_pos_of_pos (mul_pos (by positivity) hB_pos))

/-- `Efun` is strictly increasing on `(0, r0]`. -/
theorem Efun_strictMonoOn : StrictMonoOn Efun (Ioc 0 r0) := by
  let H : ℝ → ℝ := fun r => Afun r / Bfun r ^ 2
  have hr0_lt : r0 < 1 := by norm_num [r0_def]
  have hr0_fourth : r0 ^ 4 < 1 / 6 := by norm_num [r0_def]
  have hB_pos : ∀ r ∈ Ioc (0 : ℝ) r0, 0 < Bfun r :=
    fun r hr => Bfun_pos hr.1 (hr.2.trans hr0_lt.le)
  have hH_cont : ContinuousOn H (Ioc 0 r0) := by
    have hA_cont : ContinuousOn Afun (Ioc 0 r0) :=
      (((continuous_const.add (continuous_id.pow 4)).sqrt).sub continuous_const).continuousOn
    have hB_cont : ContinuousOn Bfun (Ioc 0 r0) :=
      continuousOn_Bfun.mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hr0_lt.le))
    exact hA_cont.div (hB_cont.pow 2) fun r hr => pow_ne_zero 2 (hB_pos r hr).ne'
  have hH_deriv : ∀ r ∈ Ioo (0 : ℝ) r0, HasDerivAt H
      ((2 * r ^ 3 / √(1 + r ^ 4) * Bfun r -
        2 * Afun r * (1 - r ^ 4) ^ (-1 / 2 : ℝ)) / Bfun r ^ 3) r := by
    intro r hr
    have hpos_add : 0 < 1 + r ^ 4 := one_add_pow_four_pos r
    have hsqrt_pos : 0 < √(1 + r ^ 4) := Real.sqrt_pos.mpr hpos_add
    have hA : HasDerivAt Afun (2 * r ^ 3 / √(1 + r ^ 4)) r := by
      have hpow : HasDerivAt (fun x : ℝ => 1 + x ^ 4) (4 * r ^ 3) r := by
        simpa using (hasDerivAt_pow 4 r).const_add (1 : ℝ)
      refine ((hpow.sqrt hpos_add.ne').sub_const 1).congr_deriv ?_
      ring
    have hB : HasDerivAt Bfun ((1 - r ^ 4) ^ (-1 / 2 : ℝ)) r :=
      hasDerivAt_Bfun ⟨hr.1, hr.2.trans hr0_lt⟩
    have hB2 : HasDerivAt (fun x : ℝ => Bfun x ^ 2)
        (2 * Bfun r ^ 1 * (1 - r ^ 4) ^ (-1 / 2 : ℝ)) r := hB.pow 2
    have hBr : Bfun r ≠ 0 := (hB_pos r ⟨hr.1, hr.2.le⟩).ne'
    refine (hA.div hB2 (pow_ne_zero 2 hBr)).congr_deriv ?_
    field_simp [hBr, hsqrt_pos.ne']
  have hH_mono : StrictMonoOn H (Ioc 0 r0) := by
    have hint_eq : interior (Ioc (0 : ℝ) r0) = Ioo 0 r0 := interior_Ioc
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioc 0 r0) hH_cont
      (fun r hr => (hH_deriv r (hint_eq ▸ hr)).hasDerivWithinAt) fun r hr => ?_
    rw [hint_eq] at hr
    have hBr : 0 < Bfun r := hB_pos r ⟨hr.1, hr.2.le⟩
    have hB_gt : r < Bfun r := Bfun_gt_self ⟨hr.1, hr.2.trans hr0_lt⟩
    have hr4_pos : 0 < r ^ 4 := pow_pos hr.1 4
    have hr4_lt : r ^ 4 < 1 / 6 :=
      (pow_lt_pow_left₀ hr.2 hr.1.le (by norm_num)).trans hr0_fourth
    have h1r4_pos : 0 < 1 - r ^ 4 := by linarith
    have hsqrt_add_ge : 1 ≤ √(1 + r ^ 4) := by
      refine Real.le_sqrt_of_sq_le ?_
      linarith
    have hsqrt_add_lt : √(1 + r ^ 4) < 6 / 5 := by
      rw [Real.sqrt_lt' (by norm_num)]
      linarith
    have hsqrt_sub_gt : 3 / 5 < √(1 - r ^ 4) := by
      refine Real.lt_sqrt_of_sq_lt ?_
      linarith
    have hfrac_lt : √(1 + r ^ 4) / (√(1 + r ^ 4) + 1) < √(1 - r ^ 4) := by
      have h1 : √(1 + r ^ 4) / (√(1 + r ^ 4) + 1) < (6 / 5) / 2 := by
        rw [div_lt_div_iff₀ (by linarith) two_pos]
        nlinarith
      linarith
    have hA_eq : Afun r * (√(1 + r ^ 4) + 1) = r ^ 4 := by
      rw [Afun_def, mul_comm, ← sq_sub_sq, Real.sq_sqrt (one_add_pow_four_pos r).le]
      ring
    have hA_expr : Afun r = r ^ 4 / (√(1 + r ^ 4) + 1) := by
      rw [eq_div_iff (by linarith), hA_eq]
    have hrpow_eq : (1 - r ^ 4) ^ (-1 / 2 : ℝ) = (√(1 - r ^ 4))⁻¹ := by
      rw [show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg h1r4_pos.le,
        ← Real.sqrt_eq_rpow]
    have h_cmp1 : 2 * Afun r * (1 - r ^ 4) ^ (-1 / 2 : ℝ) <
        2 * r ^ 4 / √(1 + r ^ 4) := by
      rw [hA_expr, hrpow_eq]
      have hsqrt_sub_pos : 0 < √(1 - r ^ 4) := Real.sqrt_pos.mpr h1r4_pos
      have hsqrt_add_pos : 0 < √(1 + r ^ 4) := Real.sqrt_pos.mpr (one_add_pow_four_pos r)
      have hden1 : 0 < (√(1 + r ^ 4) + 1) * √(1 - r ^ 4) := by positivity
      rw [show 2 * (r ^ 4 / (√(1 + r ^ 4) + 1)) * (√(1 - r ^ 4))⁻¹ =
          2 * r ^ 4 / ((√(1 + r ^ 4) + 1) * √(1 - r ^ 4)) by field_simp]
      refine div_lt_div_of_pos_left (by positivity) hsqrt_add_pos ?_
      rw [div_lt_iff₀ (by linarith)] at hfrac_lt
      linarith
    have h_cmp2 : 2 * r ^ 4 / √(1 + r ^ 4) < 2 * r ^ 3 / √(1 + r ^ 4) * Bfun r := by
      have heq : 2 * r ^ 4 / √(1 + r ^ 4) = 2 * r ^ 3 / √(1 + r ^ 4) * r := by ring
      rw [heq]
      refine mul_lt_mul_of_pos_left hB_gt ?_
      have hpos : 0 < r ^ 3 := pow_pos hr.1 3
      positivity
    refine div_pos (sub_pos.mpr (h_cmp1.trans h_cmp2)) (pow_pos hBr 3)
  intro r₁ hr₁ r₂ hr₂ hlt
  have hA_lt : Afun r₁ < Afun r₂ := Afun_strictMonoOn hr₁.1.le hr₂.1.le hlt
  have hA1 : 0 ≤ Afun r₁ := Afun_nonneg r₁
  have hH_lt : H r₁ < H r₂ := hH_mono hr₁ hr₂ hlt
  have hpoly : 2 * Afun r₁ + Afun r₁ ^ 2 < 2 * Afun r₂ + Afun r₂ ^ 2 := by nlinarith
  rw [Efun_def, Efun_def]
  change H r₁ + 2 * Afun r₁ + Afun r₁ ^ 2 < H r₂ + 2 * Afun r₂ + Afun r₂ ^ 2
  linarith

/-- `Efun` is monotone on `(0, r0]`. -/
theorem Efun_monoOn : MonotoneOn Efun (Ioc 0 r0) :=
  Efun_strictMonoOn.monotoneOn

/-! ### Verified Numerical Rational Bounds -/

/-- Tight rational bounds on `Cconst`: `0.927024 < Cconst < 0.927051`. -/
theorem Cconst_bounds : 927024 / 1000000 < Cconst ∧ Cconst < 927051 / 1000000 := by
  have hs2_lo : (141421356 / 100000000 : ℝ) < √2 :=
    Real.lt_sqrt_of_sq_lt (by norm_num)
  have hs2_hi : √2 < (141421357 / 100000000 : ℝ) :=
    (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  let s2 : NNReal := NNReal.sqrt 2
  let a₀ : ℝ := ((NNReal.agmSequences 1 s2 0).1 : ℝ)
  let b₀ : ℝ := ((NNReal.agmSequences 1 s2 0).2 : ℝ)
  let a₁ : ℝ := ((NNReal.agmSequences 1 s2 1).1 : ℝ)
  let b₁ : ℝ := ((NNReal.agmSequences 1 s2 1).2 : ℝ)
  have hs2_coe : (s2 : ℝ) = √2 := Real.coe_sqrt
  have ha0_eq : a₀ = √(1 * √2) := by
    simp only [a₀, NNReal.agmSequences_zero, Real.coe_sqrt, NNReal.coe_mul,
      NNReal.coe_one, hs2_coe]
  have hb0_eq : b₀ = (1 + √2) / 2 := by
    simp only [b₀, NNReal.agmSequences_zero, NNReal.coe_div, NNReal.coe_add,
      NNReal.coe_one, NNReal.coe_two, hs2_coe]
  have ha1_eq : a₁ = √(a₀ * b₀) := by
    simp only [a₁, a₀, b₀, NNReal.agmSequences_succ', Real.coe_sqrt, NNReal.coe_mul]
  have hb1_eq : b₁ = (a₀ + b₀) / 2 := by
    simp only [b₁, a₀, b₀, NNReal.agmSequences_succ', NNReal.coe_div, NNReal.coe_add,
      NNReal.coe_two]
  have ha0_lo : (118920711 / 100000000 : ℝ) < a₀ := by
    rw [ha0_eq, one_mul]
    exact Real.lt_sqrt_of_sq_lt (lt_trans (by norm_num) hs2_lo)
  have ha0_hi : a₀ < (118920712 / 100000000 : ℝ) := by
    rw [ha0_eq, one_mul, Real.sqrt_lt' (by norm_num)]
    exact lt_trans hs2_hi (by norm_num)
  have hb0_lo : (1 + 141421356 / 100000000 : ℝ) / 2 < b₀ := by
    rw [hb0_eq]; linarith
  have hb0_hi : b₀ < (1 + 141421357 / 100000000 : ℝ) / 2 := by
    rw [hb0_eq]; linarith
  have ha1_lo : (11981235 / 10000000 : ℝ) < a₁ := by
    rw [ha1_eq]
    refine Real.lt_sqrt_of_sq_lt ?_
    nlinarith
  have hb1_hi : b₁ < (118920712 / 100000000 + (1 + 141421357 / 100000000) / 2) / 2 := by
    rw [hb1_eq]; linarith
  have hM_ge : a₁ ≤ (NNReal.agm 1 s2 : ℝ) :=
    NNReal.coe_le_coe.mpr (NNReal.agmSequences_fst_le_agm 1)
  have hM_le : (NNReal.agm 1 s2 : ℝ) ≤ b₁ :=
    NNReal.coe_le_coe.mpr (NNReal.agm_le_agmSequences_snd 1)
  have hC_eq : Cconst = π / (2 * √2 * (NNReal.agm 1 s2 : ℝ)) := by
    rw [Cconst_eq_lemniscateConstant, TauCeti.Real.lemniscateConstant_eq_pi_div_agm]
    ring
  have hM_pos : 0 < (NNReal.agm 1 s2 : ℝ) :=
    lt_of_lt_of_le (by positivity) hM_ge
  have hs2_pos : (0 : ℝ) < √2 := by positivity
  have hden_hi : 2 * √2 * (NNReal.agm 1 s2 : ℝ) <
      2 * (141421357 / 100000000) *
        ((118920712 / 100000000 + (1 + 141421357 / 100000000) / 2) / 2) := by
    nlinarith
  have hden_lo : 2 * (141421356 / 100000000) * (11981235 / 10000000) <
      2 * √2 * (NNReal.agm 1 s2 : ℝ) := by
    nlinarith
  have hden_pos : 0 < 2 * √2 * (NNReal.agm 1 s2 : ℝ) := by positivity
  constructor
  · rw [hC_eq, lt_div_iff₀ hden_pos]
    have hpi : (3.141592 : ℝ) < π := Real.pi_gt_d6
    have hmul : (927024 / 1000000 : ℝ) * (2 * √2 * (NNReal.agm 1 s2 : ℝ)) <
        (927024 / 1000000) * (2 * (141421357 / 100000000) *
          ((118920712 / 100000000 + (1 + 141421357 / 100000000) / 2) / 2)) := by
      nlinarith
    linarith
  · rw [hC_eq, div_lt_iff₀ hden_pos]
    have hpi : π < (3.141593 : ℝ) := Real.pi_lt_d6
    have hmul : (927051 / 1000000 : ℝ) * (2 * (141421356 / 100000000) * (11981235 / 10000000)) <
        (927051 / 1000000) * (2 * √2 * (NNReal.agm 1 s2 : ℝ)) := by
      nlinarith
    linarith

private noncomputable def polyP6 (u : ℝ) : ℝ :=
  1 + 1 / 2 * u + 3 / 8 * u ^ 2 + 5 / 16 * u ^ 3 +
    35 / 128 * u ^ 4 + 63 / 256 * u ^ 5 + 231 / 1024 * u ^ 6

private noncomputable def polyQ6 (u : ℝ) : ℝ := polyP6 u + 3 / 10 * u ^ 7

private noncomputable def antiderivP6 (t : ℝ) : ℝ :=
  t + 1 / 10 * t ^ 5 + 1 / 24 * t ^ 9 + 5 / 208 * t ^ 13 +
    35 / 2176 * t ^ 17 + 3 / 256 * t ^ 21 + 231 / 25600 * t ^ 25

private noncomputable def antiderivQ6 (t : ℝ) : ℝ :=
  antiderivP6 t + 3 / 290 * t ^ 29

private lemma polyP6_le_integrand {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    polyP6 u ≤ (1 - u) ^ (-1 / 2 : ℝ) := by
  have hident : 1 - (1 - u) * polyP6 u ^ 2 = u ^ 7 * (
      429 / 1024 + 3003 / 16384 * u + 1001 / 8192 * u ^ 2 + 3003 / 32768 * u ^ 3 +
      9555 / 131072 * u ^ 4 + 63063 / 1048576 * u ^ 5 + 53361 / 1048576 * u ^ 6) := by
    dsimp only [polyP6]
    ring
  have hnonneg : 0 ≤ 1 - (1 - u) * polyP6 u ^ 2 := by
    rw [hident]
    positivity
  have h1u : 0 < 1 - u := sub_pos.mpr hu1
  have hsqrt_pos : 0 < √(1 - u) := Real.sqrt_pos.mpr h1u
  have hP_nonneg : 0 ≤ polyP6 u := by
    dsimp only [polyP6]
    positivity
  have hsq : (polyP6 u * √(1 - u)) ^ 2 ≤ 1 ^ 2 := by
    rw [mul_pow, Real.sq_sqrt h1u.le, mul_comm, one_pow]
    linarith
  have hprod : polyP6 u * √(1 - u) ≤ 1 := by
    nlinarith [mul_nonneg hP_nonneg hsqrt_pos.le]
  rw [show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg h1u.le, ← Real.sqrt_eq_rpow,
    inv_eq_one_div, le_div_iff₀ hsqrt_pos]
  exact hprod

private lemma integrand_le_polyQ6 {u : ℝ} (hu0 : 0 ≤ u) (hu6 : u ≤ 1 / 6) :
    (1 - u) ^ (-1 / 2 : ℝ) ≤ polyQ6 u := by
  have hident : (1 - u) * polyQ6 u ^ 2 - 1 = u ^ 7 * (
      927 / 5120 - u * (39591 / 81920 + 8077 / 40960 * u + 21159 / 163840 * u ^ 2 +
      12627 / 131072 * u ^ 3 + 401331 / 5242880 * u ^ 4 + 331317 / 5242880 * u ^ 5 +
      1161 / 25600 * u ^ 6 + 9 / 100 * u ^ 7)) := by
    dsimp only [polyQ6, polyP6]
    ring
  have hbound : u * (39591 / 81920 + 8077 / 40960 * u + 21159 / 163840 * u ^ 2 +
      12627 / 131072 * u ^ 3 + 401331 / 5242880 * u ^ 4 + 331317 / 5242880 * u ^ 5 +
      1161 / 25600 * u ^ 6 + 9 / 100 * u ^ 7) ≤ 927 / 5120 := by
    have hpoly_le : 39591 / 81920 + 8077 / 40960 * u + 21159 / 163840 * u ^ 2 +
        12627 / 131072 * u ^ 3 + 401331 / 5242880 * u ^ 4 + 331317 / 5242880 * u ^ 5 +
        1161 / 25600 * u ^ 6 + 9 / 100 * u ^ 7 ≤
        39591 / 81920 + 8077 / 40960 * (1 / 6) + 21159 / 163840 * (1 / 6) ^ 2 +
        12627 / 131072 * (1 / 6) ^ 3 + 401331 / 5242880 * (1 / 6) ^ 4 +
        331317 / 5242880 * (1 / 6) ^ 5 + 1161 / 25600 * (1 / 6) ^ 6 + 9 / 100 * (1 / 6) ^ 7 := by
      gcongr
    have hprod_le : u * (39591 / 81920 + 8077 / 40960 * u + 21159 / 163840 * u ^ 2 +
        12627 / 131072 * u ^ 3 + 401331 / 5242880 * u ^ 4 + 331317 / 5242880 * u ^ 5 +
        1161 / 25600 * u ^ 6 + 9 / 100 * u ^ 7) ≤
        (1 / 6) * (39591 / 81920 + 8077 / 40960 * (1 / 6) + 21159 / 163840 * (1 / 6) ^ 2 +
        12627 / 131072 * (1 / 6) ^ 3 + 401331 / 5242880 * (1 / 6) ^ 4 +
        331317 / 5242880 * (1 / 6) ^ 5 + 1161 / 25600 * (1 / 6) ^ 6 +
        9 / 100 * (1 / 6) ^ 7) := by
      exact mul_le_mul hu6 hpoly_le (by positivity) (by norm_num)
    linarith
  have hnonneg : 0 ≤ (1 - u) * polyQ6 u ^ 2 - 1 := by
    rw [hident]
    exact mul_nonneg (pow_nonneg hu0 7) (sub_nonneg.mpr hbound)
  have h1u : 0 < 1 - u := by linarith
  have hsqrt_pos : 0 < √(1 - u) := Real.sqrt_pos.mpr h1u
  have hQ_nonneg : 0 ≤ polyQ6 u := by
    dsimp only [polyQ6, polyP6]
    positivity
  have hsq : 1 ^ 2 ≤ (polyQ6 u * √(1 - u)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt h1u.le, mul_comm, one_pow]
    linarith
  have hprod : 1 ≤ polyQ6 u * √(1 - u) := by
    nlinarith [mul_nonneg hQ_nonneg hsqrt_pos.le]
  rw [show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg h1u.le, ← Real.sqrt_eq_rpow]
  exact (inv_le_iff_one_le_mul₀ hsqrt_pos).mpr hprod

private lemma hasDerivAt_antiderivP6 (t : ℝ) :
    HasDerivAt antiderivP6 (polyP6 (t ^ 4)) t := by
  dsimp only [antiderivP6, polyP6]
  have h1 := hasDerivAt_id t
  have h5 := (hasDerivAt_pow 5 t).const_mul (1 / 10 : ℝ)
  have h9 := (hasDerivAt_pow 9 t).const_mul (1 / 24 : ℝ)
  have h13 := (hasDerivAt_pow 13 t).const_mul (5 / 208 : ℝ)
  have h17 := (hasDerivAt_pow 17 t).const_mul (35 / 2176 : ℝ)
  have h21 := (hasDerivAt_pow 21 t).const_mul (3 / 256 : ℝ)
  have h25 := (hasDerivAt_pow 25 t).const_mul (231 / 25600 : ℝ)
  refine ((((((h1.add h5).add h9).add h13).add h17).add h21).add h25).congr_deriv ?_
  ring

private lemma hasDerivAt_antiderivQ6 (t : ℝ) :
    HasDerivAt antiderivQ6 (polyQ6 (t ^ 4)) t := by
  dsimp only [antiderivQ6, polyQ6]
  have h29 := (hasDerivAt_pow 29 t).const_mul (3 / 290 : ℝ)
  refine ((hasDerivAt_antiderivP6 t).add h29).congr_deriv ?_
  ring

/-- Tight rational bounds on `Bfun r0`: `0.6358794 < Bfun r0 < 0.6358795`. -/
theorem Bfun_r0_tight_bounds : 6358794 / 10000000 < Bfun r0 ∧ Bfun r0 < 6358795 / 10000000 := by
  have hr0_mem : r0 ∈ Icc (0 : ℝ) 1 := ⟨r0_mem_Ioo.1.le, r0_mem_Ioo.2.le⟩
  have hB_int := intervalIntegrable_Bfun hr0_mem
  have hP_cont : Continuous fun t : ℝ => polyP6 (t ^ 4) := by
    dsimp only [polyP6]
    fun_prop
  have hQ_cont : Continuous fun t : ℝ => polyQ6 (t ^ 4) := by
    dsimp only [polyQ6, polyP6]
    fun_prop
  have hP_int : ∫ t in (0 : ℝ)..r0, polyP6 (t ^ 4) = antiderivP6 r0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_antiderivP6 t)
      (hP_cont.intervalIntegrable 0 r0)]
    norm_num [antiderivP6]
  have hQ_int : ∫ t in (0 : ℝ)..r0, polyQ6 (t ^ 4) = antiderivQ6 r0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_antiderivQ6 t)
      (hQ_cont.intervalIntegrable 0 r0)]
    norm_num [antiderivQ6, antiderivP6]
  have h_lo : antiderivP6 r0 ≤ Bfun r0 := by
    rw [← hP_int, Bfun_def]
    refine intervalIntegral.integral_mono_on r0_mem_Ioo.1.le
      (hP_cont.intervalIntegrable 0 r0) hB_int fun t ht => ?_
    have ht4_lt : t ^ 4 < 1 := by
      have h1 : t < 1 := lt_of_le_of_lt ht.2 r0_mem_Ioo.2
      have h2 : t ^ 4 < (1 : ℝ) ^ 4 := pow_lt_pow_left₀ h1 ht.1 (by norm_num)
      linarith
    exact polyP6_le_integrand (pow_nonneg ht.1 4) ht4_lt
  have h_hi : Bfun r0 ≤ antiderivQ6 r0 := by
    rw [← hQ_int, Bfun_def]
    refine intervalIntegral.integral_mono_on r0_mem_Ioo.1.le
      hB_int (hQ_cont.intervalIntegrable 0 r0) fun t ht => ?_
    have ht4_le : t ^ 4 ≤ 1 / 6 := by
      have h1 : t ^ 4 ≤ r0 ^ 4 := pow_le_pow_left₀ ht.1 ht.2 4
      have h2 : r0 ^ 4 ≤ 1 / 6 := by norm_num [r0_def]
      linarith
    exact integrand_le_polyQ6 (pow_nonneg ht.1 4) ht4_le
  have hP_eval : (6358794 / 10000000 : ℝ) < antiderivP6 r0 := by
    dsimp only [antiderivP6]
    norm_num [r0_def]
  have hQ_eval : antiderivQ6 r0 < (6358795 / 10000000 : ℝ) := by
    dsimp only [antiderivQ6, antiderivP6]
    norm_num [r0_def]
  exact ⟨lt_of_lt_of_le hP_eval h_lo, lt_of_le_of_lt h_hi hQ_eval⟩

/-- Rational bounds on `Bfun r0`: `0.6358794 < Bfun r0 < 0.6358796`. -/
theorem Bfun_r0_bounds : 6358794 / 10000000 < Bfun r0 ∧ Bfun r0 < 6358796 / 10000000 :=
  ⟨Bfun_r0_tight_bounds.1, Bfun_r0_tight_bounds.2.trans (by norm_num)⟩

/-- `Ffun r0 < 1`. -/
theorem Ffun_r0_lt_one : Ffun r0 < 1 := by
  have hs2_hi : √2 < (141421357 / 100000000 : ℝ) :=
    (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have hB_lo : (6358794 / 10000000 : ℝ) < Bfun r0 := Bfun_r0_bounds.1
  have hden_pos : 0 < (1 + r0 ^ 2) * Bfun r0 := by
    have hr0_pos : 0 < Bfun r0 := by linarith
    positivity
  rw [Ffun_def, div_lt_one hden_pos]
  have hr0_eq : r0 = 625623 / 1000000 := r0_def
  have hnum_lt : √2 * r0 < (141421357 / 100000000 : ℝ) * (625623 / 1000000) := by
    rw [hr0_eq]
    nlinarith
  have h1r0 : 1 + r0 ^ 2 = 1 + (625623 / 1000000 : ℝ) ^ 2 := by rw [hr0_eq]
  have hden_gt : (1 + (625623 / 1000000 : ℝ) ^ 2) * (6358794 / 10000000) <
      (1 + r0 ^ 2) * Bfun r0 := by
    rw [h1r0]
    nlinarith
  linarith

/-- For all `r ∈ [r0, 1)`, `Ffun r < 1`. -/
theorem Ffun_lt_one_of_ge {r : ℝ} (hr0 : r0 ≤ r) (hr1 : r < 1) : Ffun r < 1 := by
  rcases eq_or_lt_of_le hr0 with rfl | hlt
  · exact Ffun_r0_lt_one
  · have hr_mem : r ∈ Ioo (0 : ℝ) 1 := ⟨lt_trans r0_mem_Ioo.1 hlt, hr1⟩
    exact (Ffun_strictAntiOn r0_mem_Ioo hr_mem hlt).trans Ffun_r0_lt_one

/-- Rational bounds on `a0`: `0.48501 < a0 < 0.485031`. -/
theorem a0_bounds : 48501 / 100000 < a0 ∧ a0 < 485031 / 1000000 := by
  have hs2_lo : (141421356 / 100000000 : ℝ) < √2 :=
    Real.lt_sqrt_of_sq_lt (by norm_num)
  have hs2_hi : √2 < (141421357 / 100000000 : ℝ) :=
    (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  obtain ⟨hC_lo, hC_hi⟩ := Cconst_bounds
  obtain ⟨hB_lo, hB_hi⟩ := Bfun_r0_bounds
  have hden_pos : 0 < √2 * Cconst := mul_pos (by positivity) Cconst_pos
  rw [a0_def]
  constructor
  · rw [lt_div_iff₀ hden_pos]
    have : (48501 / 100000 : ℝ) * (√2 * Cconst) <
        (48501 / 100000) * ((141421357 / 100000000) * (927051 / 1000000)) := by
      nlinarith
    linarith
  · rw [div_lt_iff₀ hden_pos]
    have : (485031 / 1000000 : ℝ) * ((141421356 / 100000000) * (927024 / 1000000)) <
        (485031 / 1000000) * (√2 * Cconst) := by
      nlinarith
    linarith

/-- `a0 < 0.485087`. -/
theorem a0_lt_paper : a0 < 485087 / 1000000 :=
  a0_bounds.2.trans (by norm_num)

/-- `a0 ^ 2 < 0.235309`. -/
theorem a0_sq_lt : a0 ^ 2 < 235309 / 1000000 := by
  obtain ⟨ha0_lo, ha0_hi⟩ := a0_bounds
  nlinarith

/-- Lower bound `0.933029 < 1 - a0 ^ 2 / (1 + √(1 - a0 ^ 2)) ^ 2`. -/
theorem one_sub_a0_sq_div_gt :
    933029 / 1000000 < 1 - a0 ^ 2 / (1 + √(1 - a0 ^ 2)) ^ 2 := by
  have ha02 : a0 ^ 2 < 235256 / 1000000 := by
    obtain ⟨ha0_lo, ha0_hi⟩ := a0_bounds
    nlinarith
  have h1a02 : (764744 / 1000000 : ℝ) < 1 - a0 ^ 2 := by linarith
  have hsqrt_gt : (874496 / 1000000 : ℝ) < √(1 - a0 ^ 2) :=
    Real.lt_sqrt_of_sq_lt (lt_trans (by norm_num) h1a02)
  have hden_pos : 0 < (1 + √(1 - a0 ^ 2)) ^ 2 := by positivity
  have hden_gt : (1 + 874496 / 1000000 : ℝ) ^ 2 < (1 + √(1 - a0 ^ 2)) ^ 2 := by
    nlinarith
  have hfrac : a0 ^ 2 / (1 + √(1 - a0 ^ 2)) ^ 2 <
      (235256 / 1000000 : ℝ) / (1 + 874496 / 1000000) ^ 2 := by
    rw [div_lt_div_iff₀ hden_pos (by positivity)]
    nlinarith
  linarith

/-- Rational bounds on `Afun r0`: `0.073870 < Afun r0 < 0.073871`. -/
theorem Afun_r0_bounds : 73870 / 1000000 < Afun r0 ∧ Afun r0 < 73871 / 1000000 := by
  rw [Afun_def]
  constructor
  · rw [lt_sub_iff_add_lt]
    refine Real.lt_sqrt_of_sq_lt ?_
    norm_num [r0_def]
  · rw [sub_lt_iff_lt_add, Real.sqrt_lt' (by norm_num)]
    norm_num [r0_def]

/-- Rational bounds on `Efun r0`: `0.3358 < Efun r0 < 0.3360`. -/
theorem Efun_r0_bounds : 3358 / 10000 < Efun r0 ∧ Efun r0 < 3360 / 10000 := by
  obtain ⟨hA_lo, hA_hi⟩ := Afun_r0_bounds
  obtain ⟨hB_lo, hB_hi⟩ := Bfun_r0_bounds
  have hB2_lo : (6358794 / 10000000 : ℝ) ^ 2 < Bfun r0 ^ 2 := by nlinarith
  have hB2_hi : Bfun r0 ^ 2 < (6358796 / 10000000 : ℝ) ^ 2 := by nlinarith
  have hB2_pos : 0 < Bfun r0 ^ 2 := by positivity
  have hq_lo : (73870 / 1000000 : ℝ) / (6358796 / 10000000) ^ 2 < Afun r0 / Bfun r0 ^ 2 := by
    rw [div_lt_div_iff₀ (by positivity) hB2_pos]
    nlinarith
  have hq_hi : Afun r0 / Bfun r0 ^ 2 < (73871 / 1000000 : ℝ) / (6358794 / 10000000) ^ 2 := by
    rw [div_lt_div_iff₀ hB2_pos (by positivity)]
    nlinarith
  rw [Efun_def]
  constructor
  · have : (73870 / 1000000 : ℝ) ^ 2 < Afun r0 ^ 2 := by nlinarith
    linarith
  · have : Afun r0 ^ 2 < (73871 / 1000000 : ℝ) ^ 2 := by nlinarith
    linarith

/-- Lower bound for the first small-`a` case constant `γ₁ > 0.3360`. -/
theorem gamma1_gt :
    3360 / 10000 <
      ((933029 / 1000000) * (Cconst ^ 2 - (235309 / 1000000) / 8 * (1 + Afun r0))) /
        (2 * Cconst ^ 2) := by
  obtain ⟨hC_lo, hC_hi⟩ := Cconst_bounds
  obtain ⟨_, hA_hi⟩ := Afun_r0_bounds
  have hden : 0 < 2 * Cconst ^ 2 := by positivity
  rw [lt_div_iff₀ hden]
  have hC2_lo : (927024 / 1000000 : ℝ) ^ 2 < Cconst ^ 2 := by nlinarith
  have hC2_hi : Cconst ^ 2 < (927051 / 1000000 : ℝ) ^ 2 := by nlinarith
  have hlhs : (3360 / 10000 : ℝ) * (2 * Cconst ^ 2) <
      (3360 / 10000) * (2 * (927051 / 1000000) ^ 2) := by linarith
  have hrhs : (933029 / 1000000 : ℝ) *
      ((927024 / 1000000) ^ 2 - (235309 / 1000000) / 8 * (1 + 73871 / 1000000)) <
      (933029 / 1000000) * (Cconst ^ 2 - (235309 / 1000000) / 8 * (1 + Afun r0)) := by
    linarith
  linarith

/-- Lower bound for the second small-`a` case constant `γ₂ > 0.3360`. -/
theorem gamma2_gt :
    3360 / 10000 < (1 * (Cconst ^ 2 - 2 / 8 * (1 + Afun r0))) / (2 * Cconst ^ 2) := by
  obtain ⟨hC_lo, hC_hi⟩ := Cconst_bounds
  obtain ⟨_, hA_hi⟩ := Afun_r0_bounds
  have hden : 0 < 2 * Cconst ^ 2 := by positivity
  rw [lt_div_iff₀ hden]
  have hC2_lo : (927024 / 1000000 : ℝ) ^ 2 < Cconst ^ 2 := by nlinarith
  have hC2_hi : Cconst ^ 2 < (927051 / 1000000 : ℝ) ^ 2 := by nlinarith
  have hlhs : (3360 / 10000 : ℝ) * (2 * Cconst ^ 2) <
      (3360 / 10000) * (2 * (927051 / 1000000) ^ 2) := by linarith
  have hrhs : (1 : ℝ) * ((927024 / 1000000) ^ 2 - 2 / 8 * (1 + 73871 / 1000000)) <
      1 * (Cconst ^ 2 - 2 / 8 * (1 + Afun r0)) := by
    linarith
  linarith

end Papers.arxiv_2602_04733
