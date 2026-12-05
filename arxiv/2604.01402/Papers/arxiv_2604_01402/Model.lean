module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bowen Xie, Yijin Gao, "Joint Pricing and
   Innovation Control in Regulated Recycling-Rate Diffusion", arXiv:2604.01402,
   https://arxiv.org/abs/2604.01402. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Defs.Basic
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.EMetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Economic Specifications and ODE Extensions for Recycling-Rate Control

This module formalizes the concrete economic functions, regularity properties, and smooth ODE
extension maps for Bowen Xie and Yijin Gao, *Joint Pricing and Innovation Control in Regulated
Recycling-Rate Diffusion* (`arXiv:2604.01402v1`), under standard Lean axioms.

## Main declarations

* Recycling drift, demand, and profit: `recyclingDrift`, `cobbDouglasDemand`, `profitFn`,
  `abs_recyclingDrift_le`, derivatives and signs matching Sections 2 and 3.1.
* HJB / ODE extensions: `constC`, `extF`, `extFDeriv`, `extG`, `extGDeriv`, together with
  monotonicity, sign, `C¹`, local Lipschitz, and derivative identities.

## Source correspondence

* `main.tex` (`arXiv:2604.01402v1`):
  * Section 2 (demand assumptions): `cobbDouglasDemand`, `deriv_cobbDouglasDemand_p_neg`,
    `deriv_cobbDouglasDemand_r_nonneg`, `deriv_deriv_cobbDouglasDemand_pr_nonpos`.
  * Section 3.1 (`sec: assumptions`): `recyclingDrift`, `deriv_recyclingDrift_u_pos`,
    `deriv_deriv_recyclingDrift_u_neg`, `deriv_recyclingDrift_r_le_one`, `profitFn`.
  * Section 3.3 (`sec: hjb`): `constC`, `extF`, `extFDeriv`, `extG`, `extGDeriv`.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped NNReal Topology

namespace Papers.arxiv_2604_01402

section ConcreteFunctions

/-- Concrete recycling drift `R(u, r) = γ * u^(1/γ) * (1 - r) - δ * r`. -/
def recyclingDrift (γ δ u r : ℝ) : ℝ :=
  γ * u ^ (1 / γ) * (1 - r) - δ * r

/-- Unfolding identity for `recyclingDrift`. -/
theorem recyclingDrift_def (γ δ u r : ℝ) :
    recyclingDrift γ δ u r = γ * u ^ (1 / γ) * (1 - r) - δ * r := rfl

/-- Linear growth bound on `|recyclingDrift γ δ u r|` for `1 < γ`, `0 ≤ u`, `r ∈ [0, 1]`. -/
theorem abs_recyclingDrift_le {γ δ u r : ℝ} (hγ : 1 < γ) (hu : 0 ≤ u) (hr : r ∈ Icc 0 1) :
    |recyclingDrift γ δ u r| ≤ γ * (1 + u) + |δ| := by
  have hur : u ^ (1 / γ) ≤ 1 + u := by
    rcases le_total u 1 with hu1 | hu1
    · exact (Real.rpow_le_one hu hu1 (by positivity)).trans (by linarith)
    · exact (Real.rpow_le_rpow_of_exponent_le hu1 ((div_le_one (by linarith)).mpr hγ.le)).trans
        (by rw [Real.rpow_one]; linarith)
  have h1r : |1 - r| ≤ 1 := abs_le.mpr ⟨by linarith [hr.2], by linarith [hr.1]⟩
  have hr_abs : |r| ≤ 1 := abs_le.mpr ⟨by linarith [hr.1], hr.2⟩
  rw [recyclingDrift_def]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_mul, abs_of_pos (by linarith), abs_of_nonneg (Real.rpow_nonneg hu _)]
    calc
      γ * u ^ (1 / γ) * |1 - r| ≤ γ * u ^ (1 / γ) * 1 :=
        mul_le_mul_of_nonneg_left h1r (mul_nonneg (by linarith) (Real.rpow_nonneg hu _))
      _ ≤ γ * (1 + u) := by rw [mul_one]; exact mul_le_mul_of_nonneg_left hur (by linarith)
  · rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hr_abs (abs_nonneg δ)).trans (by rw [mul_one])

/-- First derivative of `u ↦ recyclingDrift γ δ u r` for `u > 0` and `γ ≠ 0`. -/
theorem hasDerivAt_recyclingDrift_u {γ δ u r : ℝ} (hγ : γ ≠ 0) (hu : 0 < u) :
    HasDerivAt (fun x ↦ recyclingDrift γ δ x r) (u ^ (1 / γ - 1) * (1 - r)) u := by
  have hp := (Real.hasDerivAt_rpow_const (p := 1 / γ) (Or.inl hu.ne')).const_mul γ
  have hd := (hp.mul_const (1 - r)).sub_const (δ * r)
  exact hd.congr_deriv (by field_simp [hγ])

/-- Strict positivity of `∂R/∂u` on `u > 0` and `r < 1` when `γ > 1`. -/
theorem deriv_recyclingDrift_u_pos {γ δ u r : ℝ} (hγ : 1 < γ) (hu : 0 < u) (hr : r < 1) :
    0 < deriv (fun x ↦ recyclingDrift γ δ x r) u := by
  rw [(hasDerivAt_recyclingDrift_u (by linarith) hu).deriv]
  exact mul_pos (Real.rpow_pos_of_pos hu _) (sub_pos.mpr hr)

/-- Nonnegativity of `∂R/∂u` on `u > 0` and `r ≤ 1` when `γ > 1`. -/
theorem deriv_recyclingDrift_u_nonneg {γ δ u r : ℝ} (hγ : 1 < γ) (hu : 0 < u) (hr : r ≤ 1) :
    0 ≤ deriv (fun x ↦ recyclingDrift γ δ x r) u := by
  rw [(hasDerivAt_recyclingDrift_u (by linarith) hu).deriv]
  exact mul_nonneg (Real.rpow_nonneg hu.le _) (sub_nonneg.mpr hr)

/-- Second derivative of `u ↦ recyclingDrift γ δ u r` on `u > 0`. -/
theorem hasDerivAt_deriv_recyclingDrift_u {γ δ u r : ℝ} (hγ : γ ≠ 0) (hu : 0 < u) :
    HasDerivAt (fun x ↦ deriv (fun y ↦ recyclingDrift γ δ y r) x)
      ((1 / γ - 1) * u ^ (1 / γ - 2) * (1 - r)) u := by
  have hcongr : (fun x ↦ deriv (fun y ↦ recyclingDrift γ δ y r) x) =ᶠ[𝓝 u]
      fun x ↦ x ^ (1 / γ - 1) * (1 - r) :=
    Filter.mem_of_superset (Ioi_mem_nhds hu) fun x hx ↦ (hasDerivAt_recyclingDrift_u hγ hx).deriv
  refine ((Real.hasDerivAt_rpow_const (Or.inl hu.ne') (p := 1 / γ - 1)).mul_const
    (1 - r) |>.congr_of_eventuallyEq hcongr).congr_deriv ?_
  ring_nf

/-- Strict concavity of `u ↦ recyclingDrift γ δ u r` on `u > 0` and `r < 1` when `γ > 1`. -/
theorem deriv_deriv_recyclingDrift_u_neg {γ δ u r : ℝ} (hγ : 1 < γ) (hu : 0 < u) (hr : r < 1) :
    deriv (fun x ↦ deriv (fun y ↦ recyclingDrift γ δ y r) x) u < 0 := by
  rw [(hasDerivAt_deriv_recyclingDrift_u (by linarith) hu).deriv]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
    (sub_neg.mpr ((div_lt_one (by linarith)).mpr hγ)) (Real.rpow_pos_of_pos hu _))
    (sub_pos.mpr hr)

/-- Nonpositivity of `∂²R/∂u²` on `u > 0` and `r ≤ 1` when `γ > 1`. -/
theorem deriv_deriv_recyclingDrift_u_nonpos {γ δ u r : ℝ} (hγ : 1 < γ) (hu : 0 < u) (hr : r ≤ 1) :
    deriv (fun x ↦ deriv (fun y ↦ recyclingDrift γ δ y r) x) u ≤ 0 := by
  rw [(hasDerivAt_deriv_recyclingDrift_u (by linarith) hu).deriv]
  exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr ((div_le_one (by linarith)).mpr hγ.le)) (Real.rpow_nonneg hu.le _))
    (sub_nonneg.mpr hr)

/-- Derivative of `r ↦ recyclingDrift γ δ u r`. -/
theorem hasDerivAt_recyclingDrift_r (γ δ u r : ℝ) :
    HasDerivAt (fun x ↦ recyclingDrift γ δ u x) (-(γ * u ^ (1 / γ)) - δ) r := by
  have h1 : HasDerivAt (fun x : ℝ ↦ γ * u ^ (1 / γ) * (1 - x)) (-(γ * u ^ (1 / γ))) r := by
    simpa using ((hasDerivAt_id r).const_sub 1).const_mul (γ * u ^ (1 / γ))
  exact (h1.sub ((hasDerivAt_id r).const_mul δ)).congr_deriv (by simp)

/-- Standing bound `∂R/∂r ≤ 1` (in fact `≤ 0`) for `γ, δ, u ≥ 0`. -/
theorem deriv_recyclingDrift_r_le_one {γ δ u r : ℝ} (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hu : 0 ≤ u) :
    deriv (fun x ↦ recyclingDrift γ δ u x) r ≤ 1 := by
  rw [(hasDerivAt_recyclingDrift_r γ δ u r).deriv]
  linarith [mul_nonneg hγ (Real.rpow_nonneg hu (1 / γ))]

/-- Cobb–Douglas customer demand `D(p, r) = a₀ * p^(-a₁) * r^a₂`. -/
def cobbDouglasDemand (a₀ a₁ a₂ p r : ℝ) : ℝ :=
  a₀ * p ^ (-a₁) * r ^ a₂

/-- Unfolding identity for `cobbDouglasDemand`. -/
theorem cobbDouglasDemand_def (a₀ a₁ a₂ p r : ℝ) :
    cobbDouglasDemand a₀ a₁ a₂ p r = a₀ * p ^ (-a₁) * r ^ a₂ := rfl

/-- Nonnegativity of `cobbDouglasDemand` for `a₀, p, r ≥ 0`. -/
theorem cobbDouglasDemand_nonneg {a₀ a₁ a₂ p r : ℝ} (ha₀ : 0 ≤ a₀) (hp : 0 ≤ p) (hr : 0 ≤ r) :
    0 ≤ cobbDouglasDemand a₀ a₁ a₂ p r :=
  mul_nonneg (mul_nonneg ha₀ (Real.rpow_nonneg hp _)) (Real.rpow_nonneg hr _)

/-- Derivative of `p ↦ cobbDouglasDemand a₀ a₁ a₂ p r` for `p > 0`. -/
theorem hasDerivAt_cobbDouglasDemand_p {a₀ a₁ a₂ p r : ℝ} (hp : 0 < p) :
    HasDerivAt (fun x ↦ cobbDouglasDemand a₀ a₁ a₂ x r)
      (-a₀ * a₁ * p ^ (-a₁ - 1) * r ^ a₂) p := by
  have hd := ((Real.hasDerivAt_rpow_const (p := -a₁) (Or.inl hp.ne')).const_mul a₀).mul_const
    (r ^ a₂)
  exact hd.congr_deriv (by ring)

/-- Strict negativity `∂D/∂p < 0` on `(0, ∞) × (0, ∞)` for `a₀, a₁ > 0`. -/
theorem deriv_cobbDouglasDemand_p_neg {a₀ a₁ a₂ p r : ℝ} (ha₀ : 0 < a₀) (ha₁ : 0 < a₁)
    (hp : 0 < p) (hr : 0 < r) :
    deriv (fun x ↦ cobbDouglasDemand a₀ a₁ a₂ x r) p < 0 := by
  rw [(hasDerivAt_cobbDouglasDemand_p hp).deriv]
  have h1 : 0 < a₀ * a₁ * p ^ (-a₁ - 1) * r ^ a₂ :=
    mul_pos (mul_pos (mul_pos ha₀ ha₁) (Real.rpow_pos_of_pos hp _)) (Real.rpow_pos_of_pos hr _)
  linarith

/-- Derivative of `r ↦ cobbDouglasDemand a₀ a₁ a₂ p r` for `r > 0`. -/
theorem hasDerivAt_cobbDouglasDemand_r {a₀ a₁ a₂ p r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun x ↦ cobbDouglasDemand a₀ a₁ a₂ p x)
      (a₀ * a₂ * p ^ (-a₁) * r ^ (a₂ - 1)) r :=
  ((Real.hasDerivAt_rpow_const (Or.inl hr.ne') (p := a₂)).const_mul
    (a₀ * p ^ (-a₁))).congr_deriv (by ring)

/-- Nonnegativity `∂D/∂r ≥ 0` on `(0, ∞) × (0, ∞)` for `a₀, a₂ > 0`. -/
theorem deriv_cobbDouglasDemand_r_nonneg {a₀ a₁ a₂ p r : ℝ} (ha₀ : 0 < a₀) (ha₂ : 0 < a₂)
    (hp : 0 < p) (hr : 0 < r) :
    0 ≤ deriv (fun x ↦ cobbDouglasDemand a₀ a₁ a₂ p x) r := by
  rw [(hasDerivAt_cobbDouglasDemand_r hr).deriv]
  exact mul_nonneg (mul_nonneg (mul_nonneg ha₀.le ha₂.le) (Real.rpow_nonneg hp.le _))
    (Real.rpow_nonneg hr.le _)

/-- Mixed partial derivative `∂/∂r (∂D/∂p) ≤ 0` on `(0, ∞) × (0, ∞)` for `a₀, a₁, a₂ > 0`. -/
theorem deriv_deriv_cobbDouglasDemand_pr_nonpos {a₀ a₁ a₂ p r : ℝ} (ha₀ : 0 < a₀)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hp : 0 < p) (hr : 0 < r) :
    deriv (fun y ↦ deriv (fun x ↦ cobbDouglasDemand a₀ a₁ a₂ x y) p) r ≤ 0 := by
  have heq : (fun y ↦ deriv (fun x ↦ cobbDouglasDemand a₀ a₁ a₂ x y) p) =
      fun y ↦ (-a₀ * a₁ * p ^ (-a₁ - 1)) * y ^ a₂ := by
    ext y; rw [(hasDerivAt_cobbDouglasDemand_p hp).deriv]
  rw [heq, ((Real.hasDerivAt_rpow_const (Or.inl hr.ne') (p := a₂)).const_mul
    (-a₀ * a₁ * p ^ (-a₁ - 1))).deriv]
  have h1 : 0 ≤ a₀ * a₁ * p ^ (-a₁ - 1) :=
    mul_nonneg (mul_nonneg ha₀.le ha₁.le) (Real.rpow_nonneg hp.le _)
  have h2 : 0 ≤ a₂ * r ^ (a₂ - 1) := mul_nonneg ha₂.le (Real.rpow_nonneg hr.le _)
  nlinarith

/-- Instantaneous profit `π(p, u, r) = (p - (1 - r) * cᵥ) * D(p, r) - u`. -/
def profitFn (a₀ a₁ a₂ cᵥ p u r : ℝ) : ℝ :=
  (p - (1 - r) * cᵥ) * cobbDouglasDemand a₀ a₁ a₂ p r - u

/-- Unfolding identity for `profitFn`. -/
theorem profitFn_def (a₀ a₁ a₂ cᵥ p u r : ℝ) :
    profitFn a₀ a₁ a₂ cᵥ p u r =
      (p - (1 - r) * cᵥ) * cobbDouglasDemand a₀ a₁ a₂ p r - u := rfl

/-- Upper bound `π(p, u, r) ≤ a₀ * p₀^(1 - a₁) - u` for `a₁ ≤ 1`, `a₂ ≥ 0`, `0 < p ≤ p₀`,
and `r ∈ [0, 1]`. -/
theorem profitFn_le_of_a1_le_one {a₀ a₁ a₂ cᵥ p₀ p u r : ℝ} (ha₀ : 0 < a₀) (ha₁_le : a₁ ≤ 1)
    (ha₂ : 0 ≤ a₂) (hcᵥ : 0 ≤ cᵥ) (hp : 0 < p) (hp_le : p ≤ p₀) (hr : r ∈ Icc 0 1) :
    profitFn a₀ a₁ a₂ cᵥ p u r ≤ a₀ * p₀ ^ (1 - a₁) - u := by
  rw [profitFn_def, cobbDouglasDemand_def]
  have h1r : 0 ≤ (1 - r) * cᵥ := mul_nonneg (sub_nonneg.mpr hr.2) hcᵥ
  have hD : 0 ≤ a₀ * p ^ (-a₁) * r ^ a₂ :=
    mul_nonneg (mul_nonneg ha₀.le (Real.rpow_nonneg hp.le _)) (Real.rpow_nonneg hr.1 _)
  have hr_rpow : r ^ a₂ ≤ 1 := Real.rpow_le_one hr.1 hr.2 ha₂
  have hp_rpow : p ^ (1 - a₁) ≤ p₀ ^ (1 - a₁) :=
    Real.rpow_le_rpow hp.le hp_le (sub_nonneg.mpr ha₁_le)
  have hpow : p * p ^ (-a₁) = p ^ (1 - a₁) := by
    nth_rw 1 [← Real.rpow_one p]; rw [← Real.rpow_add hp]; ring_nf
  calc
    (p - (1 - r) * cᵥ) * (a₀ * p ^ (-a₁) * r ^ a₂) - u
        ≤ p * (a₀ * p ^ (-a₁) * r ^ a₂) - u := by gcongr; linarith
    _ = a₀ * p ^ (1 - a₁) * r ^ a₂ - u := by
          rw [show p * (a₀ * p ^ (-a₁) * r ^ a₂) = a₀ * (p * p ^ (-a₁)) * r ^ a₂ by ring, hpow]
    _ ≤ a₀ * p ^ (1 - a₁) * 1 - u := by gcongr
    _ ≤ a₀ * p₀ ^ (1 - a₁) - u := by rw [mul_one]; gcongr

/-- Profit-maximization constant `c` in the unconstrained `a₁ > 1` regime. -/
def constC (a₀ a₁ cᵥ : ℝ) : ℝ :=
  a₀ * cᵥ ^ (1 - a₁) * ((a₁ / (a₁ - 1)) ^ (1 - a₁) - (a₁ / (a₁ - 1)) ^ (-a₁))

/-- Unfolding identity for `constC`. -/
theorem constC_def (a₀ a₁ cᵥ : ℝ) :
    constC a₀ a₁ cᵥ =
      a₀ * cᵥ ^ (1 - a₁) * ((a₁ / (a₁ - 1)) ^ (1 - a₁) - (a₁ / (a₁ - 1)) ^ (-a₁)) := rfl

/-- Simplified positive expression for `constC` when `1 < a₁`. -/
theorem constC_eq {a₀ a₁ cᵥ : ℝ} (ha₁ : 1 < a₁) :
    constC a₀ a₁ cᵥ = a₀ * cᵥ ^ (1 - a₁) * (a₁ / (a₁ - 1)) ^ (-a₁) / (a₁ - 1) := by
  have hq : 0 < a₁ / (a₁ - 1) := div_pos (by linarith) (sub_pos.mpr ha₁)
  have h1 : (a₁ / (a₁ - 1)) ^ (1 - a₁) = (a₁ / (a₁ - 1)) * (a₁ / (a₁ - 1)) ^ (-a₁) := by
    rw [show (1 - a₁ : ℝ) = 1 + (-a₁) by ring, Real.rpow_add hq, Real.rpow_one]
  rw [constC_def, h1]; field_simp [(sub_pos.mpr ha₁).ne']; ring

/-- Strict positivity of `constC` when `a₀ > 0`, `a₁ > 1`, and `cᵥ > 0`. -/
theorem constC_pos {a₀ a₁ cᵥ : ℝ} (ha₀ : 0 < a₀) (ha₁ : 1 < a₁) (hcᵥ : 0 < cᵥ) :
    0 < constC a₀ a₁ cᵥ := by
  rw [constC_eq ha₁]
  exact div_pos (mul_pos (mul_pos ha₀ (Real.rpow_pos_of_pos hcᵥ _))
    (Real.rpow_pos_of_pos (div_pos (by linarith) (sub_pos.mpr ha₁)) _)) (sub_pos.mpr ha₁)

/-- Extended nonlinearity `F(x) = x ^ (γ / (γ - 1))` for `x ≥ 0` and `0` for `x < 0`. -/
def extF (γ x : ℝ) : ℝ :=
  if 0 ≤ x then x ^ (γ / (γ - 1)) else 0

/-- Derivative `F'(x) = (γ / (γ - 1)) * x ^ (1 / (γ - 1))` for `x ≥ 0` and `0` for `x < 0`. -/
def extFDeriv (γ x : ℝ) : ℝ :=
  if 0 ≤ x then (γ / (γ - 1)) * x ^ (1 / (γ - 1)) else 0

/-- Unfolding identity for `extF`. -/
theorem extF_def (γ x : ℝ) : extF γ x = if 0 ≤ x then x ^ (γ / (γ - 1)) else 0 := rfl

/-- Unfolding identity for `extFDeriv`. -/
theorem extFDeriv_def (γ x : ℝ) :
    extFDeriv γ x = if 0 ≤ x then (γ / (γ - 1)) * x ^ (1 / (γ - 1)) else 0 := rfl

@[simp] theorem extF_of_nonneg {γ x : ℝ} (hx : 0 ≤ x) :
    extF γ x = x ^ (γ / (γ - 1)) := by rw [extF_def, ite_eq_left hx]

@[simp] theorem extF_of_neg {γ x : ℝ} (hx : x < 0) :
    extF γ x = 0 := by rw [extF_def, ite_eq_right (not_le.mpr hx)]

theorem extF_zero {γ : ℝ} (hγ : 1 < γ) : extF γ 0 = 0 := by
  rw [extF_of_nonneg le_rfl, Real.zero_rpow (div_pos (by linarith) (sub_pos.mpr hγ)).ne']

@[simp] theorem extFDeriv_of_nonneg {γ x : ℝ} (hx : 0 ≤ x) :
    extFDeriv γ x = (γ / (γ - 1)) * x ^ (1 / (γ - 1)) := by
  rw [extFDeriv_def, ite_eq_left hx]

@[simp] theorem extFDeriv_of_neg {γ x : ℝ} (hx : x < 0) :
    extFDeriv γ x = 0 := by rw [extFDeriv_def, ite_eq_right (not_le.mpr hx)]

theorem extFDeriv_zero {γ : ℝ} (hγ : 1 < γ) : extFDeriv γ 0 = 0 := by
  rw [extFDeriv_of_nonneg le_rfl, Real.zero_rpow (div_pos one_pos (sub_pos.mpr hγ)).ne', mul_zero]

theorem extF_nonneg (γ x : ℝ) : 0 ≤ extF γ x := by
  rw [extF_def]; split_ifs with hx
  · exact Real.rpow_nonneg hx _
  · exact le_rfl

theorem extFDeriv_nonneg {γ : ℝ} (hγ : 1 < γ) (x : ℝ) : 0 ≤ extFDeriv γ x := by
  rw [extFDeriv_def]; split_ifs with hx
  · exact mul_nonneg (div_nonneg (by linarith) (sub_nonneg.mpr hγ.le)) (Real.rpow_nonneg hx _)
  · exact le_rfl

theorem mul_extF_nonneg (γ x : ℝ) : 0 ≤ x * extF γ x := by
  rcases le_total 0 x with hx | hx
  · exact mul_nonneg hx (extF_nonneg γ x)
  · rcases eq_or_lt_of_le hx with rfl | hneg
    · simp
    · rw [extF_of_neg hneg, mul_zero]

theorem monotone_extF {γ : ℝ} (hγ : 1 < γ) : Monotone (extF γ) := by
  intro x y hxy
  rcases lt_or_ge x 0 with hx | hx
  · rw [extF_of_neg hx]; exact extF_nonneg γ y
  · have hy : 0 ≤ y := hx.trans hxy
    rw [extF_of_nonneg hx, extF_of_nonneg hy]
    exact Real.rpow_le_rpow hx hxy (div_pos (by linarith) (sub_pos.mpr hγ)).le

theorem strictMonoOn_extF {γ : ℝ} (hγ : 1 < γ) : StrictMonoOn (extF γ) (Ici 0) := by
  intro x hx y hy hxy
  rw [extF_of_nonneg hx, extF_of_nonneg hy]
  exact Real.rpow_lt_rpow hx hxy (div_pos (by linarith) (sub_pos.mpr hγ))

theorem sub_mul_sub_extF_nonneg {γ : ℝ} (hγ : 1 < γ) (x y : ℝ) :
    0 ≤ (x - y) * (extF γ x - extF γ y) := by
  rcases le_total y x with hyx | hxy
  · exact mul_nonneg (sub_nonneg.mpr hyx) (sub_nonneg.mpr (monotone_extF hγ hyx))
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hxy)
      (sub_nonpos.mpr (monotone_extF hγ hxy))

private lemma extF_eq_max {γ : ℝ} (hγ : 1 < γ) :
    extF γ = fun x ↦ (max x 0) ^ (γ / (γ - 1)) := by
  have hp : 0 < γ / (γ - 1) := div_pos (by linarith) (sub_pos.mpr hγ)
  ext x; rw [extF_def]; split_ifs with hx
  · rw [max_eq_left hx]
  · rw [max_eq_right (not_le.mp hx).le, Real.zero_rpow hp.ne']

private lemma extFDeriv_eq_max {γ : ℝ} (hγ : 1 < γ) :
    extFDeriv γ = fun x ↦ (γ / (γ - 1)) * (max x 0) ^ (1 / (γ - 1)) := by
  have hp : 0 < 1 / (γ - 1) := div_pos one_pos (sub_pos.mpr hγ)
  ext x; rw [extFDeriv_def]; split_ifs with hx
  · rw [max_eq_left hx]
  · rw [max_eq_right (not_le.mp hx).le, Real.zero_rpow hp.ne', mul_zero]

/-- Global continuity of `extF γ` for `γ > 1`. -/
theorem continuous_extF {γ : ℝ} (hγ : 1 < γ) : Continuous (extF γ) := by
  rw [extF_eq_max hγ]
  exact (continuous_id.max continuous_const).rpow_const fun _ ↦
    Or.inr (div_pos (by linarith) (sub_pos.mpr hγ)).le

/-- Global continuity of `extFDeriv γ` for `γ > 1`. -/
theorem continuous_extFDeriv {γ : ℝ} (hγ : 1 < γ) : Continuous (extFDeriv γ) := by
  rw [extFDeriv_eq_max hγ]
  exact continuous_const.mul ((continuous_id.max continuous_const).rpow_const fun _ ↦
    Or.inr (div_pos one_pos (sub_pos.mpr hγ)).le)

/-- Global differentiability `HasDerivAt (extF γ) (extFDeriv γ x) x` for all `x : ℝ` (`γ > 1`). -/
theorem hasDerivAt_extF {γ : ℝ} (hγ : 1 < γ) (x : ℝ) :
    HasDerivAt (extF γ) (extFDeriv γ x) x := by
  have h1 : 1 ≤ γ / (γ - 1) := (one_le_div (sub_pos.mpr hγ)).mpr (by linarith)
  have hsub : γ / (γ - 1) - 1 = 1 / (γ - 1) := by field_simp [(sub_pos.mpr hγ).ne']; ring
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [extFDeriv_of_neg hx]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
      (Filter.mem_of_superset (Iio_mem_nhds hx) fun y hy ↦ extF_of_neg hy)
  · have hleft : HasDerivWithinAt (extF γ) 0 (Iic 0) 0 :=
      (hasDerivWithinAt_const (x := 0) (c := (0 : ℝ)) (s := Iic 0)).congr
        (fun y hy ↦ (eq_or_lt_of_le (hy : y ≤ 0)).elim (fun h ↦ h ▸ extF_zero hγ) extF_of_neg)
        (extF_zero hγ)
    have hright : HasDerivWithinAt (extF γ) 0 (Ici 0) 0 := by
      have hr := (Real.hasDerivAt_rpow_const (x := (0 : ℝ)) (p := γ / (γ - 1)) (Or.inr h1))
        |>.hasDerivWithinAt (s := Ici 0)
      rw [hsub, Real.zero_rpow (div_pos one_pos (sub_pos.mpr hγ)).ne', mul_zero] at hr
      exact hr.congr (fun y hy ↦ extF_of_nonneg hy) (extF_of_nonneg le_rfl)
    have hunion := hleft.union hright
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
    rwa [extFDeriv_zero hγ]
  · rw [extFDeriv_of_nonneg hx.le]
    exact ((Real.hasDerivAt_rpow_const (Or.inl hx.ne') (p := γ / (γ - 1))).congr_of_eventuallyEq
      (Filter.mem_of_superset (Ioi_mem_nhds hx) fun y hy ↦ extF_of_nonneg hy.le)).congr_deriv
      (by rw [hsub])

/-- Pointwise `deriv (extF γ) x = extFDeriv γ x` for `γ > 1`. -/
@[simp] theorem deriv_extF {γ : ℝ} (hγ : 1 < γ) (x : ℝ) :
    deriv (extF γ) x = extFDeriv γ x :=
  (hasDerivAt_extF hγ x).deriv

/-- `extF γ` is globally `C¹` on `ℝ` for `γ > 1`. -/
theorem contDiff_one_extF {γ : ℝ} (hγ : 1 < γ) : ContDiff ℝ 1 (extF γ) := by
  rw [contDiff_one_iff_deriv]
  exact ⟨fun x ↦ (hasDerivAt_extF hγ x).differentiableAt, by
    rw [show deriv (extF γ) = extFDeriv γ from funext (deriv_extF hγ)]
    exact continuous_extFDeriv hγ⟩

/-- Lipschitz bound on `extF γ` on `[a, b]` for every `γ > 1`. -/
theorem lipschitzOnWith_extF {γ a b : ℝ} (hγ : 1 < γ) :
    LipschitzOnWith
      ⟨(γ / (γ - 1)) * (max b 0) ^ (1 / (γ - 1)), by positivity⟩
      (extF γ) (Icc a b) := by
  refine (convex_Icc a b).lipschitzOnWith_of_nnNorm_deriv_le
    (fun x _ ↦ (hasDerivAt_extF hγ x).differentiableAt) fun x hx ↦ ?_
  rw [deriv_extF hγ, Real.nnNorm_of_nonneg (extFDeriv_nonneg hγ x)]
  refine Subtype.coe_le_coe.mp ?_
  change extFDeriv γ x ≤ (γ / (γ - 1)) * (max b 0) ^ (1 / (γ - 1))
  rw [extFDeriv_eq_max hγ]
  have hp : 0 < 1 / (γ - 1) := div_pos one_pos (sub_pos.mpr hγ)
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (le_max_right x 0)
    (max_le_max hx.2 le_rfl) hp.le) (by positivity)

/-- On `(0, ∞)`, `extFDeriv γ` is differentiable with derivative
`(γ/(γ-1)) * (1/(γ-1)) * x^(1/(γ-1) - 1)`. -/
theorem hasDerivAt_extFDeriv_of_pos {γ x : ℝ} (hx : 0 < x) :
    HasDerivAt (extFDeriv γ) ((γ / (γ - 1)) * (1 / (γ - 1)) * x ^ (1 / (γ - 1) - 1)) x := by
  have hev : extFDeriv γ =ᶠ[𝓝 x] fun y ↦ (γ / (γ - 1)) * y ^ (1 / (γ - 1)) :=
    Filter.mem_of_superset (Ioi_mem_nhds hx) fun y hy ↦ extFDeriv_of_nonneg hy.le
  exact (((Real.hasDerivAt_rpow_const (Or.inl hx.ne') (p := 1 / (γ - 1))).const_mul
    (γ / (γ - 1))).congr_of_eventuallyEq hev).congr_deriv (by ring)

/-- When `1 < γ < 2`, `1 / (γ - 1) > 1`, so `extFDeriv γ` is globally `C¹` on `ℝ`. -/
theorem contDiff_one_extFDeriv_of_lt_two {γ : ℝ} (hγ : 1 < γ) (hγ2 : γ < 2) :
    ContDiff ℝ 1 (extFDeriv γ) := by
  have hgt1 : 1 < 1 / (γ - 1) := (one_lt_div (sub_pos.mpr hγ)).mpr (by linarith)
  have hexp : 0 < 1 / (γ - 1) - 1 := sub_pos.mpr hgt1
  let g (x : ℝ) : ℝ :=
    if 0 ≤ x then (γ / (γ - 1)) * (1 / (γ - 1)) * x ^ (1 / (γ - 1) - 1) else 0
  have hd : ∀ x : ℝ, HasDerivAt (extFDeriv γ) (g x) x := fun x ↦ by
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · rw [show g x = 0 from ite_eq_right (not_le.mpr hx)]
      exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
        (Filter.mem_of_superset (Iio_mem_nhds hx) fun y hy ↦ extFDeriv_of_neg hy)
    · rw [show g 0 = 0 by
        dsimp only [g]; rw [ite_eq_left le_rfl, Real.zero_rpow hexp.ne', mul_zero]]
      have hleft : HasDerivWithinAt (extFDeriv γ) 0 (Iic 0) 0 :=
        (hasDerivWithinAt_const (x := 0) (c := (0 : ℝ)) (s := Iic 0)).congr
          (fun y hy ↦ (eq_or_lt_of_le (hy : y ≤ 0)).elim
            (fun h ↦ h ▸ extFDeriv_zero hγ) extFDeriv_of_neg)
          (extFDeriv_zero hγ)
      have hright : HasDerivWithinAt (extFDeriv γ) 0 (Ici 0) 0 := by
        have hr := ((Real.hasDerivAt_rpow_const (x := (0 : ℝ)) (p := 1 / (γ - 1))
          (Or.inr hgt1.le)).const_mul (γ / (γ - 1))).hasDerivWithinAt (s := Ici 0)
        rw [Real.zero_rpow hexp.ne', mul_zero, mul_zero] at hr
        exact hr.congr (fun y hy ↦ extFDeriv_of_nonneg hy) (extFDeriv_of_nonneg le_rfl)
      have hunion := hleft.union hright
      rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
    · rw [show g x = (γ / (γ - 1)) * (1 / (γ - 1)) * x ^ (1 / (γ - 1) - 1) from
        ite_eq_left hx.le]
      exact hasDerivAt_extFDeriv_of_pos hx
  have hg_cont : Continuous g := by
    have heq : g = fun x ↦ (γ / (γ - 1)) * (1 / (γ - 1)) * (max x 0) ^ (1 / (γ - 1) - 1) := by
      ext x; dsimp only [g]; split_ifs with hx
      · rw [max_eq_left hx]
      · rw [max_eq_right (not_le.mp hx).le, Real.zero_rpow hexp.ne', mul_zero]
    rw [heq]
    exact continuous_const.mul
      ((continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr hexp.le)
  rw [contDiff_one_iff_deriv]
  exact ⟨fun x ↦ (hd x).differentiableAt,
    by rwa [show deriv (extFDeriv γ) = g from funext fun x ↦ (hd x).deriv]⟩

/-- Lipschitz bound on `extFDeriv γ` on any bounded interval `[a, b]` when `1 < γ ≤ 2`. -/
theorem lipschitzOnWith_extFDeriv_of_le_two {γ : ℝ} (hγ : 1 < γ) (hγ2 : γ ≤ 2) {a b : ℝ} :
    LipschitzOnWith
      ⟨(γ / (γ - 1)) * (1 / (γ - 1)) * (max b 0) ^ (1 / (γ - 1) - 1), by positivity⟩
      (extFDeriv γ) (Icc a b) := by
  have hge1 : 1 ≤ 1 / (γ - 1) := (one_le_div (sub_pos.mpr hγ)).mpr (by linarith)
  have hexp_nn : 0 ≤ 1 / (γ - 1) - 1 := sub_nonneg.mpr hge1
  let K₁ : ℝ≥0 := ⟨(1 / (γ - 1)) * (max b 0) ^ (1 / (γ - 1) - 1), by positivity⟩
  have hrpow : LipschitzOnWith K₁ (fun t : ℝ ↦ t ^ (1 / (γ - 1))) (Icc 0 (max b 0)) := by
    refine (convex_Icc 0 (max b 0)).lipschitzOnWith_of_nnNorm_deriv_le
      (fun t _ ↦ (Real.hasDerivAt_rpow_const (Or.inr hge1)).differentiableAt) fun t ht ↦ ?_
    have hd_nn : 0 ≤ (1 / (γ - 1)) * t ^ (1 / (γ - 1) - 1) :=
      mul_nonneg (by positivity) (Real.rpow_nonneg ht.1 _)
    rw [(Real.hasDerivAt_rpow_const (Or.inr hge1)).deriv, Real.nnNorm_of_nonneg hd_nn]
    exact Subtype.coe_le_coe.mp (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow ht.1 ht.2 hexp_nn) (by positivity))
  have hmax : LipschitzWith 1 (fun x : ℝ ↦ max x 0) :=
    (LipschitzWith.id.max (LipschitzWith.const 0)).weaken (by simp)
  have hcomp := hrpow.comp (hmax.lipschitzOnWith (s := Icc a b))
    fun x hx ↦ ⟨le_max_right x 0, max_le_max hx.2 le_rfl⟩
  rw [extFDeriv_eq_max hγ]
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  have hc : 0 ≤ γ / (γ - 1) := by positivity
  have hd := hcomp.dist_le_mul x hx y hy
  simp only [Real.dist_eq, Function.comp_apply, mul_one] at hd ⊢
  rw [← mul_sub, abs_mul, abs_of_nonneg hc]
  have hK1 : (K₁ : ℝ) = (1 / (γ - 1)) * (max b 0) ^ (1 / (γ - 1) - 1) := rfl
  calc
    (γ / (γ - 1)) * |(max x 0) ^ (1 / (γ - 1)) - (max y 0) ^ (1 / (γ - 1))|
        ≤ (γ / (γ - 1)) * ((K₁ : ℝ) * |x - y|) := mul_le_mul_of_nonneg_left hd hc
    _ = ((γ / (γ - 1)) * (1 / (γ - 1)) * (max b 0) ^ (1 / (γ - 1) - 1)) * |x - y| := by
        rw [hK1]; ring

/-- Local Lipschitz continuity of `extFDeriv γ` on `[a, b] ⊆ (0, ∞)` for any `γ > 1`. -/
theorem lipschitzOnWith_extFDeriv_of_pos {γ a b : ℝ} (ha : 0 < a) :
    ∃ K : ℝ≥0, LipschitzOnWith K (extFDeriv γ) (Icc a b) := by
  rcases le_or_gt a b with hab | hba
  · have hcont : ContinuousOn (fun t : ℝ ↦
        (γ / (γ - 1)) * (1 / (γ - 1)) * t ^ (1 / (γ - 1) - 1)) (Icc a b) :=
      continuousOn_const.mul (continuousOn_id.rpow_const fun t ht ↦
        Or.inl (ha.trans_le ht.1).ne')
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    let K : ℝ≥0 := ⟨max M 0, le_max_right _ _⟩
    refine ⟨K, (convex_Icc a b).lipschitzOnWith_of_nnNorm_deriv_le
      (fun x hx ↦ (hasDerivAt_extFDeriv_of_pos (ha.trans_le hx.1)).differentiableAt)
      fun x hx ↦ ?_⟩
    have hx_pos := ha.trans_le hx.1
    rw [(hasDerivAt_extFDeriv_of_pos hx_pos).deriv]
    exact NNReal.coe_le_coe.mp ((hM x hx).trans (le_max_left _ _))
  · exact ⟨0, fun x hx _ _ ↦ absurd (hx.1.trans hx.2) (not_le.mpr hba)⟩

/-- Unified source term `G(r, a₁)` covering `a₁ > 1` and `0 < a₁ ≤ 1`. -/
def extG (a₀ a₁ a₂ cᵥ p₀ r : ℝ) : ℝ :=
  if 1 < a₁ then constC a₀ a₁ cᵥ * (1 - r) ^ (1 - a₁) * r ^ a₂
  else (p₀ - cᵥ * (1 - r)) * a₀ * p₀ ^ (-a₁) * r ^ a₂

/-- Derivative `G'(r, a₁)` with respect to `r`. -/
def extGDeriv (a₀ a₁ a₂ cᵥ p₀ r : ℝ) : ℝ :=
  if 1 < a₁ then constC a₀ a₁ cᵥ * (1 - r) ^ (-a₁) * r ^ a₂ * ((a₁ - 1) + (1 - r) * a₂ * r⁻¹)
  else a₀ * p₀ ^ (-a₁) * r ^ a₂ * (cᵥ + a₂ * r⁻¹ * (p₀ - cᵥ * (1 - r)))

/-- Unfolding identity for `extG`. -/
theorem extG_def (a₀ a₁ a₂ cᵥ p₀ r : ℝ) :
    extG a₀ a₁ a₂ cᵥ p₀ r =
      if 1 < a₁ then constC a₀ a₁ cᵥ * (1 - r) ^ (1 - a₁) * r ^ a₂
      else (p₀ - cᵥ * (1 - r)) * a₀ * p₀ ^ (-a₁) * r ^ a₂ := rfl

/-- Unfolding identity for `extGDeriv`. -/
theorem extGDeriv_def (a₀ a₁ a₂ cᵥ p₀ r : ℝ) :
    extGDeriv a₀ a₁ a₂ cᵥ p₀ r =
      if 1 < a₁ then constC a₀ a₁ cᵥ * (1 - r) ^ (-a₁) * r ^ a₂ * ((a₁ - 1) + (1 - r) * a₂ * r⁻¹)
      else a₀ * p₀ ^ (-a₁) * r ^ a₂ * (cᵥ + a₂ * r⁻¹ * (p₀ - cᵥ * (1 - r))) := rfl

@[simp] theorem extG_of_le_one {a₀ a₁ a₂ cᵥ p₀ r : ℝ} (ha₁ : a₁ ≤ 1) :
    extG a₀ a₁ a₂ cᵥ p₀ r = (p₀ - cᵥ * (1 - r)) * a₀ * p₀ ^ (-a₁) * r ^ a₂ := by
  rw [extG_def, ite_eq_right (not_lt.mpr ha₁)]

@[simp] theorem extG_of_gt_one {a₀ a₁ a₂ cᵥ p₀ r : ℝ} (ha₁ : 1 < a₁) :
    extG a₀ a₁ a₂ cᵥ p₀ r = constC a₀ a₁ cᵥ * (1 - r) ^ (1 - a₁) * r ^ a₂ := by
  rw [extG_def, ite_eq_left ha₁]

@[simp] theorem extGDeriv_of_le_one {a₀ a₁ a₂ cᵥ p₀ r : ℝ} (ha₁ : a₁ ≤ 1) :
    extGDeriv a₀ a₁ a₂ cᵥ p₀ r =
      a₀ * p₀ ^ (-a₁) * r ^ a₂ * (cᵥ + a₂ * r⁻¹ * (p₀ - cᵥ * (1 - r))) := by
  rw [extGDeriv_def, ite_eq_right (not_lt.mpr ha₁)]

@[simp] theorem extGDeriv_of_gt_one {a₀ a₁ a₂ cᵥ p₀ r : ℝ} (ha₁ : 1 < a₁) :
    extGDeriv a₀ a₁ a₂ cᵥ p₀ r =
      constC a₀ a₁ cᵥ * (1 - r) ^ (-a₁) * r ^ a₂ * ((a₁ - 1) + (1 - r) * a₂ * r⁻¹) := by
  rw [extGDeriv_def, ite_eq_left ha₁]

theorem extG_nonneg_of_le_one {a₀ a₁ a₂ cᵥ p₀ r : ℝ} (ha₀ : 0 ≤ a₀) (ha₁ : a₁ ≤ 1)
    (hcᵥ : 0 ≤ cᵥ) (hp₀ : cᵥ ≤ p₀) (hr : r ∈ Icc 0 1) :
    0 ≤ extG a₀ a₁ a₂ cᵥ p₀ r := by
  rw [extG_of_le_one ha₁]
  exact mul_nonneg (mul_nonneg (mul_nonneg (by nlinarith [hr.1, hr.2]) ha₀)
    (Real.rpow_nonneg (hcᵥ.trans hp₀) _)) (Real.rpow_nonneg hr.1 _)

theorem extG_le_of_le_one {a₀ a₁ a₂ cᵥ p₀ r : ℝ} (ha₀ : 0 ≤ a₀) (ha₁ : a₁ ≤ 1)
    (ha₂ : 0 ≤ a₂) (hcᵥ : 0 ≤ cᵥ) (hp₀ : 0 < p₀) (hr : r ∈ Icc 0 1) :
    extG a₀ a₁ a₂ cᵥ p₀ r ≤ a₀ * p₀ ^ (1 - a₁) := by
  rw [extG_of_le_one ha₁]
  have h1 : p₀ - cᵥ * (1 - r) ≤ p₀ := by linarith [mul_nonneg hcᵥ (sub_nonneg.mpr hr.2)]
  have hp_rpow : p₀ * p₀ ^ (-a₁) = p₀ ^ (1 - a₁) := by
    nth_rw 1 [← Real.rpow_one p₀]; rw [← Real.rpow_add hp₀]; ring_nf
  have hr_rpow : r ^ a₂ ≤ 1 := Real.rpow_le_one hr.1 hr.2 ha₂
  calc
    (p₀ - cᵥ * (1 - r)) * a₀ * p₀ ^ (-a₁) * r ^ a₂
        ≤ (p₀ * a₀ * p₀ ^ (-a₁)) * r ^ a₂ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 ha₀)
            (Real.rpow_nonneg hp₀.le _)) (Real.rpow_nonneg hr.1 _)
    _ = a₀ * p₀ ^ (1 - a₁) * r ^ a₂ := by
          rw [show p₀ * a₀ * p₀ ^ (-a₁) = a₀ * (p₀ * p₀ ^ (-a₁)) by ring, hp_rpow]
    _ ≤ a₀ * p₀ ^ (1 - a₁) * 1 := by gcongr
    _ = a₀ * p₀ ^ (1 - a₁) := mul_one _

theorem extG_nonneg_of_gt_one {a₀ a₁ a₂ cᵥ p₀ r : ℝ} (ha₀ : 0 < a₀) (ha₁ : 1 < a₁)
    (hcᵥ : 0 < cᵥ) (hr : r ∈ Icc 0 1) :
    0 ≤ extG a₀ a₁ a₂ cᵥ p₀ r := by
  rw [extG_of_gt_one ha₁]
  exact mul_nonneg (mul_nonneg (constC_pos ha₀ ha₁ hcᵥ).le
    (Real.rpow_nonneg (sub_nonneg.mpr hr.2) _)) (Real.rpow_nonneg hr.1 _)

theorem extGDeriv_pos_of_le_one {a₀ a₁ a₂ cᵥ p₀ r : ℝ} (ha₀ : 0 < a₀) (ha₁ : a₁ ≤ 1)
    (ha₂ : 0 < a₂) (hcᵥ : 0 < cᵥ) (hp₀ : cᵥ ≤ p₀) (hr : r ∈ Ioc 0 1) :
    0 < extGDeriv a₀ a₁ a₂ cᵥ p₀ r := by
  rw [extGDeriv_of_le_one ha₁]
  have hp_sub : 0 ≤ p₀ - cᵥ * (1 - r) := by nlinarith [hr.1.le, hr.2]
  have hfac : 0 < cᵥ + a₂ * r⁻¹ * (p₀ - cᵥ * (1 - r)) := by
    linarith [mul_nonneg (mul_nonneg ha₂.le (inv_nonneg.mpr hr.1.le)) hp_sub]
  exact mul_pos (mul_pos (mul_pos ha₀ (Real.rpow_pos_of_pos (hcᵥ.trans_le hp₀) _))
    (Real.rpow_pos_of_pos hr.1 _)) hfac

theorem extGDeriv_pos_of_gt_one {a₀ a₁ a₂ cᵥ p₀ r : ℝ} (ha₀ : 0 < a₀) (ha₁ : 1 < a₁)
    (ha₂ : 0 < a₂) (hcᵥ : 0 < cᵥ) (hr : r ∈ Ioo 0 1) :
    0 < extGDeriv a₀ a₁ a₂ cᵥ p₀ r := by
  rw [extGDeriv_of_gt_one ha₁]
  have h1r : 0 < 1 - r := sub_pos.mpr hr.2
  have hfac : 0 < (a₁ - 1) + (1 - r) * a₂ * r⁻¹ := by
    linarith [mul_nonneg (mul_nonneg h1r.le ha₂.le) (inv_nonneg.mpr hr.1.le)]
  exact mul_pos (mul_pos (mul_pos (constC_pos ha₀ ha₁ hcᵥ) (Real.rpow_pos_of_pos h1r _))
    (Real.rpow_pos_of_pos hr.1 _)) hfac

/-- Continuity of `extG` on `[0, ∞)` (hence on `[0, 1]`) when `a₁ ≤ 1` and `a₂ > 0`. -/
theorem continuousOn_extG_of_le_one {a₀ a₁ a₂ cᵥ p₀ : ℝ} (ha₁ : a₁ ≤ 1) (ha₂ : 0 < a₂) :
    ContinuousOn (extG a₀ a₁ a₂ cᵥ p₀) (Ici 0) := by
  refine ContinuousOn.congr ?_ (fun r _ ↦ extG_of_le_one ha₁)
  exact ((((continuous_const.sub (continuous_const.mul (continuous_const.sub continuous_id))).mul
    continuous_const).mul continuous_const).continuousOn).mul
      (continuousOn_id.rpow_const fun _ _ ↦ Or.inr ha₂.le)

/-- Continuity of `extGDeriv` on `(0, ∞)` when `a₁ ≤ 1`. -/
theorem continuousOn_extGDeriv_of_le_one {a₀ a₁ a₂ cᵥ p₀ : ℝ} (ha₁ : a₁ ≤ 1) :
    ContinuousOn (extGDeriv a₀ a₁ a₂ cᵥ p₀) (Ioi 0) := by
  refine ContinuousOn.congr ?_ (fun r _ ↦ extGDeriv_of_le_one ha₁)
  have hr_pow : ContinuousOn (fun r : ℝ ↦ r ^ a₂) (Ioi 0) :=
    continuousOn_id.rpow_const fun r hr ↦ Or.inl (ne_of_gt hr)
  have hinv : ContinuousOn (fun r : ℝ ↦ r⁻¹) (Ioi 0) :=
    continuousOn_id.inv₀ fun r hr ↦ ne_of_gt hr
  have hlin : ContinuousOn (fun r : ℝ ↦ p₀ - cᵥ * (1 - r)) (Ioi 0) :=
    (continuous_const.sub (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn
  exact ((continuousOn_const.mul hr_pow).mul
    (continuousOn_const.add ((continuousOn_const.mul hinv).mul hlin)))

/-- Derivative of `extG` on `(0, ∞)` when `a₁ ≤ 1`. -/
theorem hasDerivAt_extG_of_le_one {a₀ a₁ a₂ cᵥ p₀ r : ℝ} (ha₁ : a₁ ≤ 1) (hr : 0 < r) :
    HasDerivAt (extG a₀ a₁ a₂ cᵥ p₀) (extGDeriv a₀ a₁ a₂ cᵥ p₀ r) r := by
  have heq : extG a₀ a₁ a₂ cᵥ p₀ = fun x ↦ (p₀ - cᵥ * (1 - x)) * a₀ * p₀ ^ (-a₁) * x ^ a₂ := by
    ext x; exact extG_of_le_one ha₁
  rw [heq, extGDeriv_of_le_one ha₁]
  have h0 : HasDerivAt (fun x : ℝ ↦ p₀ - cᵥ * (1 - x)) cᵥ r := by
    have hs := ((hasDerivAt_id r).const_sub 1).const_mul cᵥ
    exact ((hasDerivAt_const r p₀).sub hs).congr_deriv (by simp)
  have hlin : HasDerivAt (fun x : ℝ ↦ (p₀ - cᵥ * (1 - x)) * a₀ * p₀ ^ (-a₁))
      (cᵥ * a₀ * p₀ ^ (-a₁)) r := by simpa using (h0.mul_const a₀).mul_const (p₀ ^ (-a₁))
  have hpow : HasDerivAt (fun x : ℝ ↦ x ^ a₂) (a₂ * r ^ (a₂ - 1)) r :=
    Real.hasDerivAt_rpow_const (Or.inl hr.ne')
  refine (hlin.mul hpow).congr_deriv ?_
  rw [show r ^ (a₂ - 1) = r ^ a₂ * r⁻¹ by
    rw [sub_eq_add_neg, Real.rpow_add hr, Real.rpow_neg hr.le, Real.rpow_one]]; ring

/-- Derivative of `extG` on `(0, 1)` when `a₁ > 1`. -/
theorem hasDerivAt_extG_of_gt_one {a₀ a₁ a₂ cᵥ p₀ r : ℝ} (ha₁ : 1 < a₁) (hr : r ∈ Ioo 0 1) :
    HasDerivAt (extG a₀ a₁ a₂ cᵥ p₀) (extGDeriv a₀ a₁ a₂ cᵥ p₀ r) r := by
  have heq : extG a₀ a₁ a₂ cᵥ p₀ = fun x ↦ constC a₀ a₁ cᵥ * (1 - x) ^ (1 - a₁) * x ^ a₂ := by
    ext x; exact extG_of_gt_one ha₁
  rw [heq, extGDeriv_of_gt_one ha₁]
  have h1r : 0 < 1 - r := sub_pos.mpr hr.2
  have hcomp : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) r := by
    simpa using (hasDerivAt_id r).const_sub (1 : ℝ)
  have hleft := (((Real.hasDerivAt_rpow_const (Or.inl h1r.ne') (p := 1 - a₁)).comp r
    hcomp).const_mul (constC a₀ a₁ cᵥ))
  have hright : HasDerivAt (fun x : ℝ ↦ x ^ a₂) (a₂ * r ^ (a₂ - 1)) r :=
    Real.hasDerivAt_rpow_const (Or.inl hr.1.ne')
  refine (hleft.mul hright).congr_deriv ?_
  have h1r_pow : (1 - r) ^ (1 - a₁) = (1 - r) * (1 - r) ^ (-a₁) := by
    rw [show (1 - a₁ : ℝ) = 1 + (-a₁) by ring, Real.rpow_add h1r, Real.rpow_one]
  have hr_pow : r ^ (a₂ - 1) = r ^ a₂ * r⁻¹ := by
    rw [sub_eq_add_neg, Real.rpow_add hr.1, Real.rpow_neg hr.1.le, Real.rpow_one]
  dsimp only [Function.comp_def]
  rw [show (1 - a₁ : ℝ) - 1 = -a₁ by ring, h1r_pow, hr_pow]; ring

end ConcreteFunctions

end Papers.arxiv_2604_01402
