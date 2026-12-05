module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto de A. Capistrano-Filho, William
   Artiles Roqueta, "Optimal Polynomial Stabilization of the Linearized Periodic
   Whitham--Boussinesq System", arXiv:2608.25226v1, https://arxiv.org/abs/2608.25226. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2608.25226/README.md.
-/

public import PaperLib.Analysis.Fourier.CircleMultiplier
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.LinearAlgebra.LinearPMap

import TauCeti.Analysis.SpecialFunctions.Artanh
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Definitions for the Linearized Periodic Whitham--Boussinesq System

This module defines the Fourier symbols, nonlocal multiplier operators, energy Hilbert space,
domain embedding, conservative generator, control and damping operators, and damped generator
for the linearized periodic Whitham--Boussinesq system on `ℝ / (2πℤ)` with dispersion parameter
`β > 0`, under standard Lean axioms.

## Main definitions

* `mSymbol`, `pSymbol`, `omega`, `kappa`, `ellSymbol`: Fourier symbols and dispersion sequence.
* `Tβ` (with operator norm bound `opNorm_Tβ_le`), `Pβ`, `PβSqrt`, `Pβ0`, `PβSqrt0`: nonlocal
  Fourier multiplier operators on periodic Sobolev spaces `CircleSobolev s ℂ`.
* `ControlSpace`, `DomainSpace`, `EnergySpace`: control space `L² × L²`, operator domain
  `H^{1/2} × L²`, and energy Hilbert space `L² × H^{-1/2}` with the `P_β`-weighted inner product.
* `toL2Prod`, `toStdProd`, `energy`, `domainEmb`: Hilbert isometry to `L² × L²`, norm equivalence
  with the standard product norm, quadratic energy, and compact domain embedding.
* `conservativeOpDom`, `conservativeOp`, `mulOp`, `controlOp`, `controlAdjointOp`, `dampingOp`,
  `dampedOp`, `dampedGraphNorm`: conservative and damped unbounded operators and graph norm.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_25226

open TauCeti
open scoped InnerProductSpace ContDiff TauCeti.CircleSobolev

/-! ### Fourier symbols and dispersion sequence -/

/-- The skew-adjoint multiplier symbol `m_β(k) = tanh(β k) / β`. -/
def mSymbol (β : ℝ) (k : ℤ) : ℝ := Real.tanh (β * (k : ℝ)) / β

theorem mSymbol_def (β : ℝ) (k : ℤ) : mSymbol β k = Real.tanh (β * (k : ℝ)) / β := by rfl

@[simp] theorem mSymbol_zero (β : ℝ) : mSymbol β 0 = 0 := by simp [mSymbol]

@[simp] theorem mSymbol_neg (β : ℝ) (k : ℤ) : mSymbol β (-k) = -mSymbol β k := by
  simp [mSymbol, Real.tanh_neg, neg_div]

theorem abs_mSymbol_le {β : ℝ} (hβ : 0 < β) (k : ℤ) : |mSymbol β k| ≤ 1 / β := by
  rw [mSymbol_def, abs_div, abs_of_pos hβ]
  exact div_le_div_of_nonneg_right (Real.abs_tanh_lt_one _).le hβ.le

/-- The elliptic multiplier symbol `p_β(k) = tanh(β k) / (β k)` for `k ≠ 0` and `p_β(0) = 1`. -/
def pSymbol (β : ℝ) (k : ℤ) : ℝ :=
  if k = 0 then 1 else Real.tanh (β * (k : ℝ)) / (β * (k : ℝ))

theorem pSymbol_def (β : ℝ) (k : ℤ) :
    pSymbol β k = if k = 0 then 1 else Real.tanh (β * (k : ℝ)) / (β * (k : ℝ)) := by rfl

theorem pSymbol_of_ne_zero (β : ℝ) {k : ℤ} (hk : k ≠ 0) :
    pSymbol β k = Real.tanh (β * (k : ℝ)) / (β * (k : ℝ)) := by simp [pSymbol, hk]

@[simp] theorem pSymbol_zero (β : ℝ) : pSymbol β 0 = 1 := by simp [pSymbol]

@[simp] theorem pSymbol_neg (β : ℝ) (k : ℤ) : pSymbol β (-k) = pSymbol β k := by
  by_cases hk : k = 0
  · subst hk; simp
  · rw [pSymbol_of_ne_zero β (neg_ne_zero.mpr hk), pSymbol_of_ne_zero β hk]
    push_cast; rw [mul_neg, Real.tanh_neg, neg_div_neg_eq]

private theorem pSymbol_eq_abs (β : ℝ) {k : ℤ} (hk : k ≠ 0) :
    pSymbol β k = Real.tanh (β * |(k : ℝ)|) / (β * |(k : ℝ)|) := by
  rcases lt_or_gt_of_ne hk with hneg | hpos
  · rw [abs_of_neg (by exact_mod_cast hneg), ← pSymbol_neg,
      pSymbol_of_ne_zero β (neg_ne_zero.mpr hk)]
    push_cast; rfl
  · rw [abs_of_pos (by exact_mod_cast hpos), pSymbol_of_ne_zero β hk]

theorem pSymbol_pos {β : ℝ} (hβ : 0 < β) (k : ℤ) : 0 < pSymbol β k := by
  by_cases hk : k = 0
  · subst hk; simp
  · rw [pSymbol_eq_abs β hk]
    have hprod : 0 < β * |(k : ℝ)| := mul_pos hβ (abs_pos.mpr (Int.cast_ne_zero.mpr hk))
    exact div_pos (by simpa [Real.tanh_zero] using Real.tanh_strictMono hprod) hprod

theorem pSymbol_le_one {β : ℝ} (hβ : 0 < β) (k : ℤ) : pSymbol β k ≤ 1 := by
  by_cases hk : k = 0
  · subst hk; simp
  · rw [pSymbol_eq_abs β hk]
    have hprod : 0 < β * |(k : ℝ)| := mul_pos hβ (abs_pos.mpr (Int.cast_ne_zero.mpr hk))
    exact (div_le_one hprod).mpr (Real.tanh_le_self hprod.le)

theorem mul_pSymbol_eq_mSymbol {β : ℝ} (hβ : 0 < β) (k : ℤ) :
    (k : ℝ) * pSymbol β k = mSymbol β k := by
  by_cases hk : k = 0
  · subst hk; simp
  · rw [pSymbol_of_ne_zero β hk, mSymbol_def]
    have hk' : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
    have hβ' : β ≠ 0 := hβ.ne'
    field_simp

theorem mul_mSymbol_nonneg {β : ℝ} (hβ : 0 < β) (k : ℤ) : 0 ≤ (k : ℝ) * mSymbol β k := by
  rw [← mul_pSymbol_eq_mSymbol hβ k, ← mul_assoc, ← sq]
  exact mul_nonneg (sq_nonneg _) (pSymbol_pos hβ k).le

theorem mul_mSymbol_pos {β : ℝ} (hβ : 0 < β) {k : ℤ} (hk : k ≠ 0) :
    0 < (k : ℝ) * mSymbol β k := by
  rw [← mul_pSymbol_eq_mSymbol hβ k, ← mul_assoc, ← sq]
  exact mul_pos (sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hk)) (pSymbol_pos hβ k)

private theorem one_le_abs_int_cast {k : ℤ} (hk : k ≠ 0) : (1 : ℝ) ≤ |(k : ℝ)| := by
  exact_mod_cast Int.one_le_abs hk

private theorem min_one_tanh_div_pos {β : ℝ} (hβ : 0 < β) : 0 < min 1 (Real.tanh β / β) :=
  lt_min zero_lt_one (div_pos (by simpa [Real.tanh_zero] using Real.tanh_strictMono hβ) hβ)

theorem pSymbol_le_mul_weight {β : ℝ} (hβ : 0 < β) (k : ℤ) :
    pSymbol β k ≤ max 1 (2 / β) * CircleSobolev.weight (-1) k := by
  rw [CircleSobolev.weight_def, Real.rpow_neg_one]
  by_cases hk : k = 0
  · subst hk; simp
  · rw [pSymbol_eq_abs β hk]
    have h1 : (1 : ℝ) ≤ |(k : ℝ)| := one_le_abs_int_cast hk
    have habs : (0 : ℝ) < |(k : ℝ)| := lt_of_lt_of_le zero_lt_one h1
    have h1x : 0 < 1 + |(k : ℝ)| := by linarith
    have h2 : |(k : ℝ)|⁻¹ ≤ 2 * (1 + |(k : ℝ)|)⁻¹ := by
      rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ habs h1x]; linarith
    calc
      Real.tanh (β * |(k : ℝ)|) / (β * |(k : ℝ)|) ≤ 1 / (β * |(k : ℝ)|) :=
        div_le_div_of_nonneg_right (Real.tanh_lt_one _).le (mul_pos hβ habs).le
      _ = |(k : ℝ)|⁻¹ * β⁻¹ := by rw [one_div, mul_inv_rev]
      _ ≤ (2 * (1 + |(k : ℝ)|)⁻¹) * β⁻¹ := mul_le_mul_of_nonneg_right h2 (inv_nonneg.mpr hβ.le)
      _ = (2 / β) * (1 + |(k : ℝ)|)⁻¹ := by rw [div_eq_mul_inv]; ring
      _ ≤ max 1 (2 / β) * (1 + |(k : ℝ)|)⁻¹ :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (inv_nonneg.mpr h1x.le)

theorem mul_weight_le_pSymbol {β : ℝ} (hβ : 0 < β) (k : ℤ) :
    min 1 (Real.tanh β / β) * CircleSobolev.weight (-1) k ≤ pSymbol β k := by
  rw [CircleSobolev.weight_def, Real.rpow_neg_one]
  by_cases hk : k = 0
  · subst hk; simp
  · rw [pSymbol_eq_abs β hk]
    have h1 : (1 : ℝ) ≤ |(k : ℝ)| := one_le_abs_int_cast hk
    have habs : (0 : ℝ) < |(k : ℝ)| := lt_of_lt_of_le zero_lt_one h1
    have h1x : 0 < 1 + |(k : ℝ)| := by linarith
    have htanh : 0 < Real.tanh β := by simpa [Real.tanh_zero] using Real.tanh_strictMono hβ
    have hinv : (1 + |(k : ℝ)|)⁻¹ ≤ |(k : ℝ)|⁻¹ := by rw [inv_le_inv₀ h1x habs]; linarith
    calc
      min 1 (Real.tanh β / β) * (1 + |(k : ℝ)|)⁻¹ ≤ (Real.tanh β / β) * (1 + |(k : ℝ)|)⁻¹ :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (inv_nonneg.mpr h1x.le)
      _ ≤ (Real.tanh β / β) * |(k : ℝ)|⁻¹ :=
        mul_le_mul_of_nonneg_left hinv (div_nonneg htanh.le hβ.le)
      _ = Real.tanh β / (β * |(k : ℝ)|) := by
        rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev, mul_assoc, mul_comm β⁻¹]
      _ ≤ Real.tanh (β * |(k : ℝ)|) / (β * |(k : ℝ)|) :=
        div_le_div_of_nonneg_right
          (Real.tanh_strictMono.monotone (le_mul_of_one_le_right hβ.le h1)) (mul_pos hβ habs).le

theorem exists_pSymbol_bounds {β : ℝ} (hβ : 0 < β) :
    ∃ c > 0, ∃ C > 0, ∀ k : ℤ,
      c * CircleSobolev.weight (-1) k ≤ pSymbol β k ∧
        pSymbol β k ≤ C * CircleSobolev.weight (-1) k :=
  ⟨min 1 (Real.tanh β / β), min_one_tanh_div_pos hβ, max 1 (2 / β),
    lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun k ↦ ⟨mul_weight_le_pSymbol hβ k, pSymbol_le_mul_weight hβ k⟩⟩

/-- The dispersion frequency sequence `ω_k = √(k m_β(k))`. -/
def omega (β : ℝ) (k : ℤ) : ℝ := √((k : ℝ) * mSymbol β k)

theorem omega_def (β : ℝ) (k : ℤ) : omega β k = √((k : ℝ) * mSymbol β k) := by rfl
@[simp] theorem omega_zero (β : ℝ) : omega β 0 = 0 := by simp [omega]
@[simp] theorem omega_neg (β : ℝ) (k : ℤ) : omega β (-k) = omega β k := by simp [omega]
theorem omega_nonneg (β : ℝ) (k : ℤ) : 0 ≤ omega β k := Real.sqrt_nonneg _
theorem omega_sq_eq {β : ℝ} (hβ : 0 < β) (k : ℤ) : omega β k ^ 2 = (k : ℝ) * mSymbol β k :=
  Real.sq_sqrt (mul_mSymbol_nonneg hβ k)

/-- The signed dispersion sequence `κ_k = k √(p_β(k))`. -/
def kappa (β : ℝ) (k : ℤ) : ℝ := (k : ℝ) * √(pSymbol β k)

theorem kappa_def (β : ℝ) (k : ℤ) : kappa β k = (k : ℝ) * √(pSymbol β k) := by rfl
@[simp] theorem kappa_zero (β : ℝ) : kappa β 0 = 0 := by simp [kappa]
@[simp] theorem kappa_neg (β : ℝ) (k : ℤ) : kappa β (-k) = -kappa β k := by simp [kappa]

/-- The squared dispersion symbol `ℓ_β(k) = k m_β(k)`. -/
def ellSymbol (β : ℝ) (k : ℤ) : ℝ := (k : ℝ) * mSymbol β k

theorem ellSymbol_def (β : ℝ) (k : ℤ) : ellSymbol β k = (k : ℝ) * mSymbol β k := by rfl
@[simp] theorem ellSymbol_zero (β : ℝ) : ellSymbol β 0 = 0 := by simp [ellSymbol]
@[simp] theorem ellSymbol_neg (β : ℝ) (k : ℤ) : ellSymbol β (-k) = ellSymbol β k := by
  simp [ellSymbol]
theorem ellSymbol_nonneg {β : ℝ} (hβ : 0 < β) (k : ℤ) : 0 ≤ ellSymbol β k :=
  mul_mSymbol_nonneg hβ k

theorem kappa_sq_eq {β : ℝ} (hβ : 0 < β) (k : ℤ) : kappa β k ^ 2 = ellSymbol β k := by
  rw [kappa_def, mul_pow, Real.sq_sqrt (pSymbol_pos hβ k).le, sq, mul_assoc,
    mul_pSymbol_eq_mSymbol hβ k, ellSymbol_def]

theorem ellSymbol_eq_omega_sq {β : ℝ} (hβ : 0 < β) (k : ℤ) : ellSymbol β k = omega β k ^ 2 :=
  (omega_sq_eq hβ k).symm

theorem abs_kappa_eq_omega {β : ℝ} (hβ : 0 < β) (k : ℤ) : |kappa β k| = omega β k := by
  rw [← Real.sqrt_sq_eq_abs, kappa_sq_eq hβ k, ellSymbol_def, omega_def]

/-! ### Nonlocal Fourier multiplier operators -/

private theorem norm_neg_I_mul_mSymbol_le {β : ℝ} (hβ : 0 < β) (k : ℤ) :
    ‖(-Complex.I) * (mSymbol β k : ℂ)‖ ≤ 1 / β := by
  rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  exact abs_mSymbol_le hβ k

/-- The skew-adjoint Fourier multiplier `T_β` with symbol `-i m_β(k)` on `H^s(𝕋)`. -/
def Tβ {β : ℝ} (hβ : 0 < β) (s : ℝ) : CircleSobolev s ℂ →L[ℂ] CircleSobolev s ℂ :=
  CircleSobolev.boundedFourierMultiplier (fun k ↦ (-Complex.I) * (mSymbol β k : ℂ))
    (norm_neg_I_mul_mSymbol_le hβ)

@[simp]
theorem coeff_Tβ {β : ℝ} (hβ : 0 < β) (s : ℝ) (u : CircleSobolev s ℂ) (k : ℤ) :
    (Tβ hβ s u).coeff k = (-Complex.I) * (mSymbol β k : ℂ) * u.coeff k := by
  simp [Tβ, smul_eq_mul]

theorem opNorm_Tβ_le {β : ℝ} (hβ : 0 < β) (s : ℝ) : ‖Tβ hβ s‖ ≤ 1 / β :=
  CircleSobolev.opNorm_boundedFourierMultiplier_le _ (norm_neg_I_mul_mSymbol_le hβ)

theorem inner_Tβ_eq_neg {β : ℝ} (hβ : 0 < β) (u v : CircleSobolev 0 ℂ) :
    ⟪Tβ hβ 0 u, v⟫_ℂ = -⟪u, Tβ hβ 0 v⟫_ℂ := by
  rw [CircleSobolev.inner_eq_tsum, CircleSobolev.inner_eq_tsum, ← tsum_neg]
  congr 1; ext k
  simp only [mul_zero, CircleSobolev.weight_zero_left, Complex.ofReal_one, one_mul,
    coeff_Tβ, RCLike.inner_apply, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
  ring

private theorem weight_shift_mul (s r : ℝ) (k : ℤ) :
    CircleSobolev.weight (s + r) k * CircleSobolev.weight (-r) k = CircleSobolev.weight s k := by
  rw [← CircleSobolev.weight_add]; ring_nf

private theorem weight_lower_of_order {s r c x : ℝ} (k : ℤ) (hx : 0 ≤ x)
    (h : c * CircleSobolev.weight (-r) k ≤ x) :
    c * CircleSobolev.weight s k ≤ CircleSobolev.weight (s + r) k * ‖(x : ℂ)‖ := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx, ← weight_shift_mul s r k]
  calc
    c * (CircleSobolev.weight (s + r) k * CircleSobolev.weight (-r) k)
      = CircleSobolev.weight (s + r) k * (c * CircleSobolev.weight (-r) k) := by ring
    _ ≤ CircleSobolev.weight (s + r) k * x :=
        mul_le_mul_of_nonneg_left h (CircleSobolev.weight_nonneg _ _)

private theorem weight_upper_of_order {s r C x : ℝ} (k : ℤ) (hx : 0 ≤ x)
    (h : x ≤ C * CircleSobolev.weight (-r) k) :
    CircleSobolev.weight (s + r) k * ‖(x : ℂ)‖ ≤ C * CircleSobolev.weight s k := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx, ← weight_shift_mul s r k]
  calc
    CircleSobolev.weight (s + r) k * x
      ≤ CircleSobolev.weight (s + r) k * (C * CircleSobolev.weight (-r) k) :=
        mul_le_mul_of_nonneg_left h (CircleSobolev.weight_nonneg _ _)
    _ = C * (CircleSobolev.weight (s + r) k * CircleSobolev.weight (-r) k) := by ring

/-- The elliptic isomorphism `P_β : H^s(𝕋) ≃L[ℂ] H^{s+1}(𝕋)` with symbol `p_β(k)`. -/
def Pβ {β : ℝ} (hβ : 0 < β) (s : ℝ) : CircleSobolev s ℂ ≃L[ℂ] CircleSobolev (s + 1) ℂ :=
  CircleSobolev.fourierMultiplierEquiv (fun k ↦ (pSymbol β k : ℂ)) (min_one_tanh_div_pos hβ)
    (fun k ↦ weight_lower_of_order k (pSymbol_pos hβ k).le (mul_weight_le_pSymbol hβ k))
    (fun k ↦ weight_upper_of_order k (pSymbol_pos hβ k).le (pSymbol_le_mul_weight hβ k))

@[simp]
theorem coeff_Pβ {β : ℝ} (hβ : 0 < β) (s : ℝ) (u : CircleSobolev s ℂ) (k : ℤ) :
    (Pβ hβ s u).coeff k = (pSymbol β k : ℂ) * u.coeff k := by simp [Pβ, smul_eq_mul]

@[simp]
theorem coeff_Pβ_symm {β : ℝ} (hβ : 0 < β) (s : ℝ) (v : CircleSobolev (s + 1) ℂ) (k : ℤ) :
    ((Pβ hβ s).symm v).coeff k = (pSymbol β k : ℂ)⁻¹ * v.coeff k := by simp [Pβ, smul_eq_mul]

private theorem sqrt_weight_neg_one (k : ℤ) :
    √(CircleSobolev.weight (-1) k) = CircleSobolev.weight (-(1 / 2)) k := by
  have hsq : CircleSobolev.weight (-(1 / 2)) k * CircleSobolev.weight (-(1 / 2)) k =
      CircleSobolev.weight (-1) k := by rw [← CircleSobolev.weight_add]; norm_num
  rw [← hsq, Real.sqrt_mul_self (CircleSobolev.weight_nonneg _ _)]

/-- The square-root isomorphism `P_β^{1/2} : H^s(𝕋) ≃L[ℂ] H^{s+1/2}(𝕋)` with symbol
`√(p_β(k))`. -/
def PβSqrt {β : ℝ} (hβ : 0 < β) (s : ℝ) :
    CircleSobolev s ℂ ≃L[ℂ] CircleSobolev (s + 1 / 2) ℂ :=
  CircleSobolev.fourierMultiplierEquiv (fun k ↦ (√(pSymbol β k) : ℂ))
    (Real.sqrt_pos.mpr (min_one_tanh_div_pos hβ))
    (fun k ↦ weight_lower_of_order k (Real.sqrt_nonneg _) <| by
      rw [← sqrt_weight_neg_one, ← Real.sqrt_mul (min_one_tanh_div_pos hβ).le]
      exact Real.sqrt_le_sqrt (mul_weight_le_pSymbol hβ k))
    (fun k ↦ weight_upper_of_order k (Real.sqrt_nonneg _) <| by
      rw [← sqrt_weight_neg_one, ← Real.sqrt_mul (le_trans zero_le_one (le_max_left _ _))]
      exact Real.sqrt_le_sqrt (pSymbol_le_mul_weight hβ k))

@[simp]
theorem coeff_PβSqrt {β : ℝ} (hβ : 0 < β) (s : ℝ) (u : CircleSobolev s ℂ) (k : ℤ) :
    (PβSqrt hβ s u).coeff k = (√(pSymbol β k) : ℂ) * u.coeff k := by simp [PβSqrt, smul_eq_mul]

@[simp]
theorem coeff_PβSqrt_symm {β : ℝ} (hβ : 0 < β) (s : ℝ) (v : CircleSobolev (s + 1 / 2) ℂ)
    (k : ℤ) :
    ((PβSqrt hβ s).symm v).coeff k = (√(pSymbol β k) : ℂ)⁻¹ * v.coeff k := by
  simp [PβSqrt, smul_eq_mul]

/-- Bounded order-zero realization of `P_β` on `L²(𝕋)`. -/
def Pβ0 {β : ℝ} (hβ : 0 < β) : CircleSobolev 0 ℂ →L[ℂ] CircleSobolev 0 ℂ :=
  (CircleSobolev.inclusion (by norm_num)).comp (Pβ hβ 0).toContinuousLinearMap

@[simp]
theorem coeff_Pβ0 {β : ℝ} (hβ : 0 < β) (u : CircleSobolev 0 ℂ) (k : ℤ) :
    (Pβ0 hβ u).coeff k = (pSymbol β k : ℂ) * u.coeff k := by simp [Pβ0]

theorem inner_Pβ0 {β : ℝ} (hβ : 0 < β) (u v : CircleSobolev 0 ℂ) :
    ⟪Pβ0 hβ u, v⟫_ℂ = ⟪u, Pβ0 hβ v⟫_ℂ := by
  rw [CircleSobolev.inner_eq_tsum, CircleSobolev.inner_eq_tsum]
  congr 1; ext k
  simp only [mul_zero, CircleSobolev.weight_zero_left, Complex.ofReal_one, one_mul,
    coeff_Pβ0, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

/-- Bounded order-zero realization of `P_β^{1/2}` on `L²(𝕋)`. -/
def PβSqrt0 {β : ℝ} (hβ : 0 < β) : CircleSobolev 0 ℂ →L[ℂ] CircleSobolev 0 ℂ :=
  (CircleSobolev.inclusion (by norm_num)).comp (PβSqrt hβ 0).toContinuousLinearMap

@[simp]
theorem coeff_PβSqrt0 {β : ℝ} (hβ : 0 < β) (u : CircleSobolev 0 ℂ) (k : ℤ) :
    (PβSqrt0 hβ u).coeff k = (√(pSymbol β k) : ℂ) * u.coeff k := by simp [PβSqrt0]

theorem inner_PβSqrt0 {β : ℝ} (hβ : 0 < β) (u v : CircleSobolev 0 ℂ) :
    ⟪PβSqrt0 hβ u, v⟫_ℂ = ⟪u, PβSqrt0 hβ v⟫_ℂ := by
  rw [CircleSobolev.inner_eq_tsum, CircleSobolev.inner_eq_tsum]
  congr 1; ext k
  simp only [mul_zero, CircleSobolev.weight_zero_left, Complex.ofReal_one, one_mul,
    coeff_PβSqrt0, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

theorem PβSqrt0_comp_PβSqrt0 {β : ℝ} (hβ : 0 < β) :
    (PβSqrt0 hβ).comp (PβSqrt0 hβ) = Pβ0 hβ := by
  ext u k
  simp only [ContinuousLinearMap.comp_apply, coeff_PβSqrt0, coeff_Pβ0]
  rw [← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt (pSymbol_pos hβ k).le]

theorem PβSqrt_comp_PβSqrt {β : ℝ} (hβ : 0 < β) (s : ℝ) (u : CircleSobolev s ℂ) :
    CircleSobolev.inclusion (show s + 1 ≤ s + 1 / 2 + 1 / 2 by linarith)
      (PβSqrt hβ (s + 1 / 2) (PβSqrt hβ s u)) = Pβ hβ s u := by
  ext k
  simp only [CircleSobolev.coeff_inclusion, coeff_PβSqrt, coeff_Pβ]
  rw [← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt (pSymbol_pos hβ k).le]

theorem derivative_comp_Pβ_eq_neg_Tβ {β : ℝ} (hβ : 0 < β) (s : ℝ) (u : CircleSobolev s ℂ) :
    CircleSobolev.derivative (2 * Real.pi) le_rfl (Pβ hβ s u) = -Tβ hβ s u := by
  ext k
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
  simp only [CircleSobolev.coeff_derivative, coeff_Pβ, CircleSobolev.coeff_neg, coeff_Tβ,
    Pi.neg_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]
  have hcancel : (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (2 * (Real.pi : ℂ))) =
      Complex.I * (k : ℂ) := by field_simp
  rw [hcancel, mul_assoc, ← mul_assoc (k : ℂ), ← Complex.ofReal_intCast, ← Complex.ofReal_mul,
    mul_pSymbol_eq_mSymbol hβ k]
  ring

theorem inner_PβSqrt_inclusion_eq_inner_Pβ {β : ℝ} (hβ : 0 < β)
    (v : CircleSobolev 0 ℂ) (u : CircleSobolev (-1 / 2) ℂ) :
    ⟪PβSqrt hβ (-1 / 2) (CircleSobolev.inclusion (by norm_num) v),
      PβSqrt hβ (-1 / 2) u⟫_ℂ =
      ⟪v, CircleSobolev.inclusion (show (0 : ℝ) ≤ -1 / 2 + 1 by norm_num)
        (Pβ hβ (-1 / 2) u)⟫_ℂ := by
  rw [CircleSobolev.inner_eq_tsum, CircleSobolev.inner_eq_tsum]
  congr 1; ext k
  rw [show 2 * ((-1 / 2 : ℝ) + 1 / 2) = 0 by norm_num, CircleSobolev.weight_zero_left]
  simp only [mul_zero, CircleSobolev.weight_zero_left, Complex.ofReal_one, one_mul,
    coeff_PβSqrt, CircleSobolev.coeff_inclusion, coeff_Pβ, RCLike.inner_apply,
    map_mul, Complex.conj_ofReal]
  have hsq : (√(pSymbol β k) : ℂ) * (√(pSymbol β k) : ℂ) = (pSymbol β k : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (pSymbol_pos hβ k).le]
  calc
    (√(pSymbol β k) : ℂ) * u.coeff k * ((√(pSymbol β k) : ℂ) * starRingEnd ℂ (v.coeff k))
      = ((√(pSymbol β k) : ℂ) * (√(pSymbol β k) : ℂ)) * u.coeff k * starRingEnd ℂ (v.coeff k) := by
          ring
    _ = (pSymbol β k : ℂ) * u.coeff k * starRingEnd ℂ (v.coeff k) := by rw [hsq]

private theorem inner_PβSqrt_eq_inner_Pβ_inclusion {β : ℝ} (hβ : 0 < β)
    (u : CircleSobolev (-1 / 2) ℂ) (v : CircleSobolev 0 ℂ) :
    ⟪PβSqrt hβ (-1 / 2) u,
      PβSqrt hβ (-1 / 2) (CircleSobolev.inclusion (by norm_num) v)⟫_ℂ =
      ⟪CircleSobolev.inclusion (show (0 : ℝ) ≤ -1 / 2 + 1 by norm_num)
        (Pβ hβ (-1 / 2) u), v⟫_ℂ := by
  rw [← inner_conj_symm, inner_PβSqrt_inclusion_eq_inner_Pβ hβ v u, inner_conj_symm]

/-! ### Control space, domain space, and energy Hilbert space -/

/-- The control space `𝒰 = L²(𝕋) × L²(𝕋)`. -/
abbrev ControlSpace : Type := WithLp 2 (CircleSobolev 0 ℂ × CircleSobolev 0 ℂ)

/-- The operator domain space `H^{1/2}(𝕋) × L²(𝕋)`. -/
abbrev DomainSpace : Type := WithLp 2 (CircleSobolev (1 / 2) ℂ × CircleSobolev 0 ℂ)

/-- The energy space `ℋ = L²(𝕋) × H^{-1/2}(𝕋)` with the `P_β`-weighted Hilbert structure. -/
@[ext]
structure EnergySpace (β : ℝ) (hβ : 0 < β) where
  /-- Surface elevation component in `L²(𝕋)`. -/
  h : CircleSobolev 0 ℂ
  /-- Velocity component in `H^{-1/2}(𝕋)`. -/
  u : CircleSobolev (-1 / 2) ℂ

namespace EnergySpace

variable {β : ℝ} {hβ : 0 < β}

instance : Zero (EnergySpace β hβ) := ⟨⟨0, 0⟩⟩
instance : Add (EnergySpace β hβ) := ⟨fun Z W ↦ ⟨Z.h + W.h, Z.u + W.u⟩⟩
instance : Neg (EnergySpace β hβ) := ⟨fun Z ↦ ⟨-Z.h, -Z.u⟩⟩
instance : Sub (EnergySpace β hβ) := ⟨fun Z W ↦ ⟨Z.h - W.h, Z.u - W.u⟩⟩
instance : SMul ℂ (EnergySpace β hβ) := ⟨fun c Z ↦ ⟨c • Z.h, c • Z.u⟩⟩
instance : SMul ℕ (EnergySpace β hβ) := ⟨fun n Z ↦ (n : ℂ) • Z⟩
instance : SMul ℤ (EnergySpace β hβ) := ⟨fun n Z ↦ (n : ℂ) • Z⟩

@[simp] theorem zero_h : (0 : EnergySpace β hβ).h = 0 := by rfl
@[simp] theorem zero_u : (0 : EnergySpace β hβ).u = 0 := by rfl
@[simp] theorem add_h (Z W : EnergySpace β hβ) : (Z + W).h = Z.h + W.h := by rfl
@[simp] theorem add_u (Z W : EnergySpace β hβ) : (Z + W).u = Z.u + W.u := by rfl
@[simp] theorem neg_h (Z : EnergySpace β hβ) : (-Z).h = -Z.h := by rfl
@[simp] theorem neg_u (Z : EnergySpace β hβ) : (-Z).u = -Z.u := by rfl
@[simp] theorem sub_h (Z W : EnergySpace β hβ) : (Z - W).h = Z.h - W.h := by rfl
@[simp] theorem sub_u (Z W : EnergySpace β hβ) : (Z - W).u = Z.u - W.u := by rfl
@[simp] theorem smul_h (c : ℂ) (Z : EnergySpace β hβ) : (c • Z).h = c • Z.h := by rfl
@[simp] theorem smul_u (c : ℂ) (Z : EnergySpace β hβ) : (c • Z).u = c • Z.u := by rfl

instance : AddCommGroup (EnergySpace β hβ) :=
  (show Function.Injective (fun Z : EnergySpace β hβ ↦ (Z.h, Z.u)) from
    fun _ _ hEq ↦ EnergySpace.ext (congrArg Prod.fst hEq) (congrArg Prod.snd hEq)).addCommGroup _
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun Z n ↦ Prod.ext (Nat.cast_smul_eq_nsmul ℂ n Z.h) (Nat.cast_smul_eq_nsmul ℂ n Z.u))
    (fun Z n ↦ Prod.ext (Int.cast_smul_eq_zsmul ℂ n Z.h) (Int.cast_smul_eq_zsmul ℂ n Z.u))

instance : Module ℂ (EnergySpace β hβ) :=
  (show Function.Injective (fun Z : EnergySpace β hβ ↦ (Z.h, Z.u)) from
    fun _ _ hEq ↦ EnergySpace.ext (congrArg Prod.fst hEq) (congrArg Prod.snd hEq)).module ℂ
    ⟨⟨fun Z : EnergySpace β hβ ↦ (Z.h, Z.u), rfl⟩, fun _ _ ↦ rfl⟩ fun _ _ ↦ rfl

/-- Linear equivalence identifying `EnergySpace β hβ` with `ControlSpace` via
`(h, u) ↦ (h, P_β^{1/2} u)`. -/
def toL2ProdLinearEquiv (hβ : 0 < β) : EnergySpace β hβ ≃ₗ[ℂ] ControlSpace where
  toFun Z := WithLp.toLp 2 (Z.h, CircleSobolev.inclusion (by norm_num) (PβSqrt hβ (-1 / 2) Z.u))
  map_add' Z W := by apply WithLp.ofLp_injective 2; ext <;> simp
  map_smul' c Z := by apply WithLp.ofLp_injective 2; ext <;> simp
  invFun W :=
    ⟨(WithLp.ofLp W).1,
      (PβSqrt hβ (-1 / 2)).symm (CircleSobolev.inclusion (by norm_num) (WithLp.ofLp W).2)⟩
  left_inv Z := by
    refine EnergySpace.ext rfl ?_
    have hinc : CircleSobolev.inclusion (show (-1 / 2 : ℝ) + 1 / 2 ≤ 0 by norm_num)
        (CircleSobolev.inclusion (show (0 : ℝ) ≤ -1 / 2 + 1 / 2 by norm_num)
          (PβSqrt hβ (-1 / 2) Z.u)) = PβSqrt hβ (-1 / 2) Z.u := by ext k; simp
    simp [hinc]
  right_inv W := by apply WithLp.ofLp_injective 2; ext <;> simp

instance : NormedAddCommGroup (EnergySpace β hβ) :=
  NormedAddCommGroup.induced _ _ (toL2ProdLinearEquiv hβ) (toL2ProdLinearEquiv hβ).injective

instance : NormedSpace ℂ (EnergySpace β hβ) :=
  NormedSpace.induced ℂ _ _ (toL2ProdLinearEquiv hβ)

instance : InnerProductSpace ℂ (EnergySpace β hβ) :=
  InnerProductSpace.induced (toL2ProdLinearEquiv hβ)

@[simp] theorem real_smul_h (r : ℝ) (Z : EnergySpace β hβ) : (r • Z).h = r • Z.h := by
  rw [← Complex.coe_smul, smul_h, Complex.coe_smul]

@[simp] theorem real_smul_u (r : ℝ) (Z : EnergySpace β hβ) : (r • Z).u = r • Z.u := by
  rw [← Complex.coe_smul, smul_u, Complex.coe_smul]

end EnergySpace

/-- The linear isometry equivalence identifying `EnergySpace β hβ` with `L²(𝕋) × L²(𝕋)` via
`(h, u) ↦ (h, P_β^{1/2} u)`. -/
def toL2Prod {β : ℝ} (hβ : 0 < β) : EnergySpace β hβ ≃ₗᵢ[ℂ] ControlSpace :=
  { EnergySpace.toL2ProdLinearEquiv hβ with norm_map' := fun _ ↦ rfl }

@[simp]
theorem toL2Prod_apply {β : ℝ} (hβ : 0 < β) (Z : EnergySpace β hβ) :
    toL2Prod hβ Z =
      WithLp.toLp 2 (Z.h, CircleSobolev.inclusion (by norm_num) (PβSqrt hβ (-1 / 2) Z.u)) := by
  rfl

@[simp]
theorem toL2Prod_symm_apply_h {β : ℝ} (hβ : 0 < β) (W : ControlSpace) :
    ((toL2Prod hβ).symm W).h = (WithLp.ofLp W).1 := by rfl

@[simp]
theorem toL2Prod_symm_apply_u {β : ℝ} (hβ : 0 < β) (W : ControlSpace) :
    ((toL2Prod hβ).symm W).u =
      (PβSqrt hβ (-1 / 2)).symm (CircleSobolev.inclusion (by norm_num) (WithLp.ofLp W).2) := by
  rfl

instance EnergySpace.instCompleteSpace {β : ℝ} {hβ : 0 < β} :
    CompleteSpace (EnergySpace β hβ) :=
  (toL2Prod hβ).toIsometryEquiv.completeSpace_iff.2 inferInstance

private theorem inner_inclusion_eq {s t : ℝ} (hst : t ≤ s) (hts : s ≤ t)
    (a b : CircleSobolev s ℂ) :
    ⟪CircleSobolev.inclusion hst a, CircleSobolev.inclusion hst b⟫_ℂ = ⟪a, b⟫_ℂ := by
  obtain rfl : t = s := le_antisymm hst hts
  simp [CircleSobolev.inner_eq_tsum]

private theorem norm_inclusion_eq {s t : ℝ} (hst : t ≤ s) (hts : s ≤ t) (a : CircleSobolev s ℂ) :
    ‖CircleSobolev.inclusion hst a‖ = ‖a‖ := by
  have h1 : ‖CircleSobolev.inclusion hst a‖ ^ 2 = ‖a‖ ^ 2 := by
    obtain rfl : t = s := le_antisymm hst hts
    simp [CircleSobolev.norm_sq_eq_tsum]
  nlinarith [norm_nonneg (CircleSobolev.inclusion hst a), norm_nonneg a]

theorem EnergySpace.inner_eq {β : ℝ} {hβ : 0 < β} (Z W : EnergySpace β hβ) :
    ⟪Z, W⟫_ℂ = ⟪Z.h, W.h⟫_ℂ + ⟪PβSqrt hβ (-1 / 2) Z.u, PβSqrt hβ (-1 / 2) W.u⟫_ℂ := by
  have h := (toL2Prod hβ).inner_map_map Z W
  rw [← h, toL2Prod_apply, toL2Prod_apply, WithLp.prod_inner_apply,
    inner_inclusion_eq (by norm_num) (by norm_num)]

theorem EnergySpace.norm_sq_eq {β : ℝ} {hβ : 0 < β} (Z : EnergySpace β hβ) :
    ‖Z‖ ^ 2 = ‖Z.h‖ ^ 2 + ‖PβSqrt hβ (-1 / 2) Z.u‖ ^ 2 := by
  have h := (toL2Prod hβ).norm_map Z
  rw [← h, toL2Prod_apply, WithLp.prod_norm_sq_eq_of_L2]
  dsimp only [WithLp.toLp_fst, WithLp.toLp_snd]
  rw [norm_inclusion_eq (by norm_num) (by norm_num)]

theorem EnergySpace.inner_eq_tsum {β : ℝ} {hβ : 0 < β} (Z W : EnergySpace β hβ) :
    ⟪Z, W⟫_ℂ =
      (∑' k : ℤ, starRingEnd ℂ (Z.h.coeff k) * W.h.coeff k) +
        (∑' k : ℤ, (pSymbol β k : ℂ) * starRingEnd ℂ (Z.u.coeff k) * W.u.coeff k) := by
  rw [EnergySpace.inner_eq, CircleSobolev.inner_eq_tsum, CircleSobolev.inner_eq_tsum]
  congr 1
  · congr 1; ext k; simp [RCLike.inner_apply, mul_comm]
  · congr 1; ext k
    rw [show 2 * ((-1 / 2 : ℝ) + 1 / 2) = 0 by norm_num, CircleSobolev.weight_zero_left]
    simp only [Complex.ofReal_one, one_mul, coeff_PβSqrt, RCLike.inner_apply,
      map_mul, Complex.conj_ofReal]
    have hsq : (√(pSymbol β k) : ℂ) * (√(pSymbol β k) : ℂ) = (pSymbol β k : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (pSymbol_pos hβ k).le]
    calc
      (√(pSymbol β k) : ℂ) * W.u.coeff k * ((√(pSymbol β k) : ℂ) * starRingEnd ℂ (Z.u.coeff k))
        = ((√(pSymbol β k) : ℂ) * (√(pSymbol β k) : ℂ)) *
            starRingEnd ℂ (Z.u.coeff k) * W.u.coeff k := by ring
      _ = (pSymbol β k : ℂ) * starRingEnd ℂ (Z.u.coeff k) * W.u.coeff k := by rw [hsq]

private def controlToStdEquiv {β : ℝ} (hβ : 0 < β) :
    ControlSpace ≃L[ℂ] WithLp 2 (CircleSobolev 0 ℂ × CircleSobolev (-1 / 2) ℂ) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ _ _).trans <|
    (ContinuousLinearEquiv.prodCongr (ContinuousLinearEquiv.refl ℂ _)
      ((CircleSobolev.weightEquiv 0 (-1 / 2 + 1 / 2) ℂ).toContinuousLinearEquiv.trans
        (PβSqrt hβ (-1 / 2)).symm)).trans
      (WithLp.prodContinuousLinearEquiv 2 ℂ _ _).symm

/-- Continuous linear equivalence between `EnergySpace β hβ` and the standard product Hilbert
space `L²(𝕋) × H^{-1/2}(𝕋)`, giving equivalence of the energy norm and standard product norm. -/
def toStdProd {β : ℝ} (hβ : 0 < β) :
    EnergySpace β hβ ≃L[ℂ] WithLp 2 (CircleSobolev 0 ℂ × CircleSobolev (-1 / 2) ℂ) :=
  (toL2Prod hβ).toContinuousLinearEquiv.trans (controlToStdEquiv hβ)

@[simp]
theorem toStdProd_apply {β : ℝ} (hβ : 0 < β) (Z : EnergySpace β hβ) :
    toStdProd hβ Z = WithLp.toLp 2 (Z.h, Z.u) := by
  apply WithLp.ofLp_injective 2
  refine Prod.ext rfl ?_
  have hwe : CircleSobolev.weightEquiv 0 (-1 / 2 + 1 / 2) ℂ
      (CircleSobolev.inclusion (by norm_num) (PβSqrt hβ (-1 / 2) Z.u)) =
      PβSqrt hβ (-1 / 2) Z.u := by
    ext k
    rw [CircleSobolev.coeff_weightEquiv, show (0 : ℝ) - (-1 / 2 + 1 / 2) = 0 by norm_num,
      CircleSobolev.weight_zero_left, one_smul, CircleSobolev.coeff_inclusion]
  change (PβSqrt hβ (-1 / 2)).symm
    (CircleSobolev.weightEquiv 0 (-1 / 2 + 1 / 2) ℂ
      (CircleSobolev.inclusion (by norm_num) (PβSqrt hβ (-1 / 2) Z.u))) = Z.u
  rw [hwe, ContinuousLinearEquiv.symm_apply_apply]

@[simp]
theorem toStdProd_symm_apply_h {β : ℝ} (hβ : 0 < β)
    (W : WithLp 2 (CircleSobolev 0 ℂ × CircleSobolev (-1 / 2) ℂ)) :
    ((toStdProd hβ).symm W).h = (WithLp.ofLp W).1 := by
  have h := congrArg (fun X ↦ (WithLp.ofLp X).1) ((toStdProd hβ).apply_symm_apply W)
  simpa only [toStdProd_apply, WithLp.ofLp_toLp] using h

@[simp]
theorem toStdProd_symm_apply_u {β : ℝ} (hβ : 0 < β)
    (W : WithLp 2 (CircleSobolev 0 ℂ × CircleSobolev (-1 / 2) ℂ)) :
    ((toStdProd hβ).symm W).u = (WithLp.ofLp W).2 := by
  have h := congrArg (fun X ↦ (WithLp.ofLp X).2) ((toStdProd hβ).apply_symm_apply W)
  simpa only [toStdProd_apply, WithLp.ofLp_toLp] using h

/-- The quadratic energy functional `E(Z) = (1 / 2) ‖Z‖²`. -/
def energy {β : ℝ} (hβ : 0 < β) (Z : EnergySpace β hβ) : ℝ := (1 / 2 : ℝ) * ‖Z‖ ^ 2

theorem energy_def {β : ℝ} (hβ : 0 < β) (Z : EnergySpace β hβ) :
    energy hβ Z = (1 / 2 : ℝ) * ‖Z‖ ^ 2 := by rfl

theorem energy_eq {β : ℝ} (hβ : 0 < β) (Z : EnergySpace β hβ) :
    energy hβ Z = (1 / 2 : ℝ) * ‖Z.h‖ ^ 2 + (1 / 2 : ℝ) * ‖PβSqrt hβ (-1 / 2) Z.u‖ ^ 2 := by
  rw [energy_def, EnergySpace.norm_sq_eq, mul_add]

theorem energy_nonneg {β : ℝ} (hβ : 0 < β) (Z : EnergySpace β hβ) : 0 ≤ energy hβ Z := by
  rw [energy_def]; positivity

/-- The continuous embedding `H^{1/2}(𝕋) × L²(𝕋) ↪ ℋ`. -/
def domainEmb {β : ℝ} (hβ : 0 < β) : DomainSpace →L[ℂ] EnergySpace β hβ :=
  (toStdProd hβ).symm.toContinuousLinearMap.comp <|
    (WithLp.prodContinuousLinearEquiv 2 ℂ _ _).symm.toContinuousLinearMap.comp <|
      (ContinuousLinearMap.prodMap
        (CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 / 2 by norm_num))
        (CircleSobolev.inclusion (show (-1 / 2 : ℝ) ≤ 0 by norm_num))).comp
        (WithLp.prodContinuousLinearEquiv 2 ℂ _ _).toContinuousLinearMap

@[simp]
theorem domainEmb_apply_h {β : ℝ} (hβ : 0 < β) (d : DomainSpace) :
    (domainEmb hβ d).h =
      CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 / 2 by norm_num) (WithLp.ofLp d).1 := by
  simp [domainEmb]

@[simp]
theorem domainEmb_apply_u {β : ℝ} (hβ : 0 < β) (d : DomainSpace) :
    (domainEmb hβ d).u =
      CircleSobolev.inclusion (show (-1 / 2 : ℝ) ≤ 0 by norm_num) (WithLp.ofLp d).2 := by
  simp [domainEmb]

theorem domainEmb_injective {β : ℝ} (hβ : 0 < β) : Function.Injective (domainEmb hβ) := by
  intro d₁ d₂ hEq
  apply WithLp.ofLp_injective 2
  refine Prod.ext
    (CircleSobolev.inclusion_injective (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by
      simpa using congrArg EnergySpace.h hEq))
    (CircleSobolev.inclusion_injective (show (-1 / 2 : ℝ) ≤ 0 by norm_num) (by
      simpa using congrArg EnergySpace.u hEq))

theorem isCompactOperator_domainEmb {β : ℝ} (hβ : 0 < β) : IsCompactOperator (domainEmb hβ) := by
  let eDom := (WithLp.prodContinuousLinearEquiv 2 ℂ (CircleSobolev (1 / 2) ℂ)
    (CircleSobolev 0 ℂ)).toContinuousLinearMap
  let eOut := (toStdProd hβ).symm.toContinuousLinearMap.comp
    (WithLp.prodContinuousLinearEquiv 2 ℂ _ _).symm.toContinuousLinearMap
  let p₁ := (ContinuousLinearMap.fst ℂ (CircleSobolev (1 / 2) ℂ) (CircleSobolev 0 ℂ)).comp eDom
  let p₂ := (ContinuousLinearMap.snd ℂ (CircleSobolev (1 / 2) ℂ) (CircleSobolev 0 ℂ)).comp eDom
  let i₁ := eOut.comp (ContinuousLinearMap.inl ℂ (CircleSobolev 0 ℂ) (CircleSobolev (-1 / 2) ℂ))
  let i₂ := eOut.comp (ContinuousLinearMap.inr ℂ (CircleSobolev 0 ℂ) (CircleSobolev (-1 / 2) ℂ))
  have hc₁ := CircleSobolev.isCompactOperator_inclusion (E := ℂ) (show (0 : ℝ) < 1 / 2 by norm_num)
  have hc₂ := CircleSobolev.isCompactOperator_inclusion (E := ℂ) (show (-1 / 2 : ℝ) < 0 by norm_num)
  have h1 : IsCompactOperator
      (i₁.comp ((CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 / 2 by norm_num)).comp p₁)) :=
    (hc₁.comp_clm p₁).clm_comp i₁
  have h2 : IsCompactOperator
      (i₂.comp ((CircleSobolev.inclusion (show (-1 / 2 : ℝ) ≤ 0 by norm_num)).comp p₂)) :=
    (hc₂.comp_clm p₂).clm_comp i₂
  have hsum : (domainEmb hβ : DomainSpace → EnergySpace β hβ) =
      (i₁.comp ((CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 / 2 by norm_num)).comp p₁) :
        DomainSpace → _) +
      (i₂.comp ((CircleSobolev.inclusion (show (-1 / 2 : ℝ) ≤ 0 by norm_num)).comp p₂) :
        DomainSpace → _) := by
    funext d
    simp only [Pi.add_apply, p₁, p₂, i₁, i₂, eDom, eOut, ContinuousLinearMap.comp_apply]
    refine EnergySpace.ext ?_ ?_ <;> simp
  rw [hsum]
  exact h1.add h2

/-! ### Conservative, control, damping, and damped operators -/

/-- The conservative operator viewed as a bounded map from `DomainSpace` to `EnergySpace β hβ`. -/
def conservativeOpDom {β : ℝ} (hβ : 0 < β) : DomainSpace →L[ℂ] EnergySpace β hβ :=
  let eDom := (WithLp.prodContinuousLinearEquiv 2 ℂ (CircleSobolev (1 / 2) ℂ)
    (CircleSobolev 0 ℂ)).toContinuousLinearMap
  (toStdProd hβ).symm.toContinuousLinearMap.comp <|
    (WithLp.prodContinuousLinearEquiv 2 ℂ _ _).symm.toContinuousLinearMap.comp <|
      ((Tβ hβ 0).comp ((ContinuousLinearMap.snd ℂ _ _).comp eDom)).prod
        ((-(CircleSobolev.derivative (2 * Real.pi)
          (show (-1 / 2 : ℝ) + 1 ≤ 1 / 2 by norm_num))).comp
          ((ContinuousLinearMap.fst ℂ _ _).comp eDom))

@[simp]
theorem conservativeOpDom_apply_h {β : ℝ} (hβ : 0 < β) (d : DomainSpace) :
    (conservativeOpDom hβ d).h = Tβ hβ 0 (WithLp.ofLp d).2 := by simp [conservativeOpDom]

@[simp]
theorem conservativeOpDom_apply_u {β : ℝ} (hβ : 0 < β) (d : DomainSpace) :
    (conservativeOpDom hβ d).u =
      -CircleSobolev.derivative (2 * Real.pi) (show (-1 / 2 : ℝ) + 1 ≤ 1 / 2 by norm_num)
        (WithLp.ofLp d).1 := by simp [conservativeOpDom]

/-- The unbounded conservative Whitham--Boussinesq operator `𝒜(h, u) = (T_β u, -h_x)` with domain
`D(𝒜) = H^{1/2}(𝕋) × L²(𝕋) ⊂ ℋ`. -/
def conservativeOp {β : ℝ} (hβ : 0 < β) : EnergySpace β hβ →ₗ.[ℂ] EnergySpace β hβ where
  domain := LinearMap.range (domainEmb hβ).toLinearMap
  toFun :=
    (conservativeOpDom hβ).toLinearMap.comp
      (LinearEquiv.ofInjective (domainEmb hβ).toLinearMap (domainEmb_injective hβ)).symm.toLinearMap

@[simp]
theorem conservativeOp_domain {β : ℝ} (hβ : 0 < β) :
    (conservativeOp hβ).domain = LinearMap.range (domainEmb hβ).toLinearMap := by rfl

theorem mem_conservativeOp_domain_iff {β : ℝ} (hβ : 0 < β) (Z : EnergySpace β hβ) :
    Z ∈ (conservativeOp hβ).domain ↔ ∃ d : DomainSpace, domainEmb hβ d = Z := by rfl

@[simp]
theorem conservativeOp_domainEmb {β : ℝ} (hβ : 0 < β) (d : DomainSpace) :
    conservativeOp hβ ⟨domainEmb hβ d, (mem_conservativeOp_domain_iff hβ _).mpr ⟨d, rfl⟩⟩ =
      conservativeOpDom hβ d := by
  change conservativeOpDom hβ
    ((LinearEquiv.ofInjective (domainEmb hβ).toLinearMap (domainEmb_injective hβ)).symm
      (LinearEquiv.ofInjective (domainEmb hβ).toLinearMap (domainEmb_injective hβ) d)) =
    conservativeOpDom hβ d
  rw [LinearEquiv.symm_apply_apply]

theorem conservativeOp_apply_h {β : ℝ} (hβ : 0 < β) (d : DomainSpace) :
    (conservativeOp hβ ⟨domainEmb hβ d, (mem_conservativeOp_domain_iff hβ _).mpr ⟨d, rfl⟩⟩).h =
      Tβ hβ 0 (WithLp.ofLp d).2 := by simp

theorem conservativeOp_apply_u {β : ℝ} (hβ : 0 < β) (d : DomainSpace) :
    (conservativeOp hβ ⟨domainEmb hβ d, (mem_conservativeOp_domain_iff hβ _).mpr ⟨d, rfl⟩⟩).u =
      -CircleSobolev.derivative (2 * Real.pi) (show (-1 / 2 : ℝ) + 1 ≤ 1 / 2 by norm_num)
        (WithLp.ofLp d).1 := by simp

/-- Pointwise multiplication operator by a real-valued function on `𝕋` acting on `H^s(𝕋)` via its
Fourier series. -/
def mulOp (f : AddCircle (2 * Real.pi) → ℝ) (s : ℝ) :
    CircleSobolev s ℂ →L[ℂ] CircleSobolev s ℂ :=
  CircleSobolev.mulFourierSeries (fourierCoeff fun x ↦ (f x : ℂ))

theorem mulOp_def (f : AddCircle (2 * Real.pi) → ℝ) (s : ℝ) :
    mulOp f s = CircleSobolev.mulFourierSeries (fourierCoeff fun x ↦ (f x : ℂ)) := by rfl

theorem mulOp_comp {f g : AddCircle (2 * Real.pi) → ℝ}
    (hf : ContDiff ℝ ∞ fun x : ℝ ↦ f x) (hg : ContDiff ℝ ∞ fun x : ℝ ↦ g x) (s : ℝ) :
    (mulOp f s).comp (mulOp g s) = mulOp (fun x ↦ f x * g x) s := by
  have hfℂ : ContDiff ℝ ∞ fun x : ℝ ↦ ((f x : ℝ) : ℂ) := Complex.ofRealCLM.contDiff.comp hf
  have hgℂ : ContDiff ℝ ∞ fun x : ℝ ↦ ((g x : ℝ) : ℂ) := Complex.ofRealCLM.contDiff.comp hg
  rw [mulOp_def, mulOp_def, mulOp_def, CircleSobolev.mulFourierSeries_fourierCoeff_comp hfℂ hgℂ]
  congr 2; funext x; exact (Complex.ofReal_mul (f x) (g x)).symm

theorem inner_mulOp {f : AddCircle (2 * Real.pi) → ℝ}
    (hf : ContDiff ℝ ∞ fun x : ℝ ↦ f x) (u v : CircleSobolev 0 ℂ) :
    ⟪mulOp f 0 u, v⟫_ℂ = ⟪u, mulOp f 0 v⟫_ℂ := by
  have hfℂ : ContDiff ℝ ∞ fun x : ℝ ↦ ((f x : ℝ) : ℂ) := Complex.ofRealCLM.contDiff.comp hf
  let fc : C(AddCircle (2 * Real.pi), ℂ) :=
    ⟨fun x ↦ (f x : ℂ), (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.2 hfℂ.continuous⟩
  have hmul : mulOp f 0 =
      CircleSobolev.multiplicationOperator (ContinuousMap.toLp ⊤ AddCircle.haarAddCircle ℂ fc) := by
    rw [mulOp_def]
    exact CircleSobolev.mulFourierSeries_fourierCoeff_eq_multiplicationOperator (T := 2 * Real.pi)
      (f := fc) hfℂ
  rw [hmul, ← (CircleSobolev.toLpₗᵢ (2 * Real.pi)).inner_map_map,
    ← (CircleSobolev.toLpₗᵢ (2 * Real.pi)).inner_map_map,
    MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [CircleSobolev.toLpₗᵢ_multiplicationOperator_ae (T := 2 * Real.pi) _ u,
    CircleSobolev.toLpₗᵢ_multiplicationOperator_ae (T := 2 * Real.pi) _ v,
    ContinuousMap.coeFn_toLp (p := ⊤) (𝕜 := ℂ) AddCircle.haarAddCircle fc] with x hxu hxv hxf
  rw [hxu, hxv, hxf]
  change ⟪(f x : ℂ) * (CircleSobolev.toLpₗᵢ (2 * Real.pi) u) x,
      (CircleSobolev.toLpₗᵢ (2 * Real.pi) v) x⟫_ℂ =
    ⟪(CircleSobolev.toLpₗᵢ (2 * Real.pi) u) x,
      (f x : ℂ) * (CircleSobolev.toLpₗᵢ (2 * Real.pi) v) x⟫_ℂ
  simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

/-- The control operator `ℬ(f, g) = (a f, b g)` from `ControlSpace` to `EnergySpace β hβ`. -/
def controlOp {β : ℝ} (hβ : 0 < β) (a b : AddCircle (2 * Real.pi) → ℝ) :
    ControlSpace →L[ℂ] EnergySpace β hβ :=
  (toStdProd hβ).symm.toContinuousLinearMap.comp <|
    (WithLp.prodContinuousLinearEquiv 2 ℂ _ _).symm.toContinuousLinearMap.comp <|
      (ContinuousLinearMap.prodMap (mulOp a 0)
        ((CircleSobolev.inclusion (show (-1 / 2 : ℝ) ≤ 0 by norm_num)).comp (mulOp b 0))).comp
        (WithLp.prodContinuousLinearEquiv 2 ℂ _ _).toContinuousLinearMap

@[simp]
theorem controlOp_apply_h {β : ℝ} (hβ : 0 < β) (a b : AddCircle (2 * Real.pi) → ℝ)
    (fg : ControlSpace) :
    (controlOp hβ a b fg).h = mulOp a 0 (WithLp.ofLp fg).1 := by simp [controlOp]

@[simp]
theorem controlOp_apply_u {β : ℝ} (hβ : 0 < β) (a b : AddCircle (2 * Real.pi) → ℝ)
    (fg : ControlSpace) :
    (controlOp hβ a b fg).u =
      CircleSobolev.inclusion (show (-1 / 2 : ℝ) ≤ 0 by norm_num)
        (mulOp b 0 (WithLp.ofLp fg).2) := by simp [controlOp]

/-- The explicit adjoint control operator `ℬ*(h, u) = (a h, b P_β u)` from `EnergySpace β hβ`
to `ControlSpace`. -/
def controlAdjointOp {β : ℝ} (hβ : 0 < β) (a b : AddCircle (2 * Real.pi) → ℝ) :
    EnergySpace β hβ →L[ℂ] ControlSpace :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ _ _).symm.toContinuousLinearMap.comp <|
    (ContinuousLinearMap.prodMap (mulOp a 0)
      ((mulOp b 0).comp
        ((CircleSobolev.inclusion (show (0 : ℝ) ≤ -1 / 2 + 1 by norm_num)).comp
          (Pβ hβ (-1 / 2)).toContinuousLinearMap))).comp <|
      (WithLp.prodContinuousLinearEquiv 2 ℂ _ _).toContinuousLinearMap.comp
        (toStdProd hβ).toContinuousLinearMap

@[simp]
theorem controlAdjointOp_apply {β : ℝ} (hβ : 0 < β) (a b : AddCircle (2 * Real.pi) → ℝ)
    (Z : EnergySpace β hβ) :
    controlAdjointOp hβ a b Z =
      WithLp.toLp 2 (mulOp a 0 Z.h,
        mulOp b 0 (CircleSobolev.inclusion (show (0 : ℝ) ≤ -1 / 2 + 1 by norm_num)
          (Pβ hβ (-1 / 2) Z.u))) := by simp [controlAdjointOp]

theorem controlOp_adjoint_eq {β : ℝ} (hβ : 0 < β) {a b : AddCircle (2 * Real.pi) → ℝ}
    (ha : ContDiff ℝ ∞ fun x : ℝ ↦ a x) (hb : ContDiff ℝ ∞ fun x : ℝ ↦ b x) :
    (controlOp hβ a b).adjoint = controlAdjointOp hβ a b := by
  symm
  refine (ContinuousLinearMap.eq_adjoint_iff (controlAdjointOp hβ a b) (controlOp hβ a b)).mpr ?_
  intro Z fg
  rw [controlAdjointOp_apply, WithLp.prod_inner_apply, WithLp.ofLp_toLp,
    EnergySpace.inner_eq, controlOp_apply_h, controlOp_apply_u,
    inner_mulOp ha, inner_PβSqrt_eq_inner_Pβ_inclusion hβ, inner_mulOp hb]

/-- The bounded damping operator `𝒟 = ℬ ℬ*` on `EnergySpace β hβ`. -/
def dampingOp {β : ℝ} (hβ : 0 < β) (a b : AddCircle (2 * Real.pi) → ℝ) :
    EnergySpace β hβ →L[ℂ] EnergySpace β hβ :=
  (controlOp hβ a b).comp (controlAdjointOp hβ a b)

theorem dampingOp_def {β : ℝ} (hβ : 0 < β) (a b : AddCircle (2 * Real.pi) → ℝ) :
    dampingOp hβ a b = (controlOp hβ a b).comp (controlAdjointOp hβ a b) := by rfl

theorem dampingOp_apply_h {β : ℝ} (hβ : 0 < β) {a b : AddCircle (2 * Real.pi) → ℝ}
    (ha : ContDiff ℝ ∞ fun x : ℝ ↦ a x) (Z : EnergySpace β hβ) :
    (dampingOp hβ a b Z).h = mulOp (fun x ↦ a x ^ 2) 0 Z.h := by
  simp only [dampingOp_def, ContinuousLinearMap.comp_apply, controlOp_apply_h,
    controlAdjointOp_apply]
  rw [← ContinuousLinearMap.comp_apply, mulOp_comp ha ha]
  simp_rw [sq]

theorem dampingOp_apply_u {β : ℝ} (hβ : 0 < β) {a b : AddCircle (2 * Real.pi) → ℝ}
    (hb : ContDiff ℝ ∞ fun x : ℝ ↦ b x) (Z : EnergySpace β hβ) :
    (dampingOp hβ a b Z).u =
      CircleSobolev.inclusion (show (-1 / 2 : ℝ) ≤ 0 by norm_num)
        (mulOp (fun x ↦ b x ^ 2) 0
          (CircleSobolev.inclusion (show (0 : ℝ) ≤ -1 / 2 + 1 by norm_num)
            (Pβ hβ (-1 / 2) Z.u))) := by
  simp only [dampingOp_def, ContinuousLinearMap.comp_apply, controlOp_apply_u,
    controlAdjointOp_apply]
  congr 1
  rw [← ContinuousLinearMap.comp_apply, mulOp_comp hb hb]
  simp_rw [sq]

/-- The damped Whitham--Boussinesq generator `𝒜_d = 𝒜 - 𝒟` on `EnergySpace β hβ`. -/
def dampedOp {β : ℝ} (hβ : 0 < β) (a b : AddCircle (2 * Real.pi) → ℝ) :
    EnergySpace β hβ →ₗ.[ℂ] EnergySpace β hβ :=
  (-(dampingOp hβ a b)).toLinearMap +ᵥ conservativeOp hβ

@[simp]
theorem dampedOp_domain {β : ℝ} (hβ : 0 < β) (a b : AddCircle (2 * Real.pi) → ℝ) :
    (dampedOp hβ a b).domain = (conservativeOp hβ).domain := by rfl

@[simp]
theorem dampedOp_apply {β : ℝ} (hβ : 0 < β) (a b : AddCircle (2 * Real.pi) → ℝ)
    (Z : (dampedOp hβ a b).domain) :
    dampedOp hβ a b Z =
      conservativeOp hβ ⟨Z.1, (dampedOp_domain hβ a b) ▸ Z.2⟩ -
        dampingOp hβ a b (Z : EnergySpace β hβ) := by
  have h : dampedOp hβ a b Z =
      (-(dampingOp hβ a b)) (Z : EnergySpace β hβ) + conservativeOp hβ ⟨Z.1, Z.2⟩ := rfl
  rw [h]
  simp [sub_eq_neg_add]

theorem dampedOp_domainEmb {β : ℝ} (hβ : 0 < β) (a b : AddCircle (2 * Real.pi) → ℝ)
    (d : DomainSpace) :
    dampedOp hβ a b ⟨domainEmb hβ d,
      (dampedOp_domain hβ a b).symm ▸ (mem_conservativeOp_domain_iff hβ _).mpr ⟨d, rfl⟩⟩ =
      conservativeOpDom hβ d - dampingOp hβ a b (domainEmb hβ d) := by
  rw [dampedOp_apply]; simp

/-- The graph norm `‖Z‖_{D(𝒜_d)} = √(‖Z‖² + ‖𝒜_d Z‖²)` on the domain of `𝒜_d`. -/
def dampedGraphNorm {β : ℝ} (hβ : 0 < β) (a b : AddCircle (2 * Real.pi) → ℝ)
    (Z : (dampedOp hβ a b).domain) : ℝ :=
  √(‖(Z : EnergySpace β hβ)‖ ^ 2 + ‖dampedOp hβ a b Z‖ ^ 2)

theorem dampedGraphNorm_def {β : ℝ} (hβ : 0 < β) (a b : AddCircle (2 * Real.pi) → ℝ)
    (Z : (dampedOp hβ a b).domain) :
    dampedGraphNorm hβ a b Z = √(‖(Z : EnergySpace β hβ)‖ ^ 2 + ‖dampedOp hβ a b Z‖ ^ 2) := by rfl

theorem dampedGraphNorm_nonneg {β : ℝ} (hβ : 0 < β) (a b : AddCircle (2 * Real.pi) → ℝ)
    (Z : (dampedOp hβ a b).domain) :
    0 ≤ dampedGraphNorm hβ a b Z := Real.sqrt_nonneg _

theorem dampedGraphNorm_sq {β : ℝ} (hβ : 0 < β) (a b : AddCircle (2 * Real.pi) → ℝ)
    (Z : (dampedOp hβ a b).domain) :
    dampedGraphNorm hβ a b Z ^ 2 = ‖(Z : EnergySpace β hβ)‖ ^ 2 + ‖dampedOp hβ a b Z‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

end Papers.arxiv_2608_25226
