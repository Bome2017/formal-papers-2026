module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Bosquez, Erick Pastén, Mauricio
   Cataldo, Norman Cruz, "On the geometrical and dynamical distinction between Unimodular and
   General Relativistic wormholes", arXiv:2607.19657 (v2), https://arxiv.org/abs/2607.19657.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Papers.arxiv_2607_19657.WormholeParameters

import Mathlib.Analysis.Asymptotics.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Order.Filter.AtTopBot.Ring
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.OrderClosed

/-!
# Exotic Matter Convergence (VIQ) and Effective Vacuum Sector

Sections 4 and 5 of `arXiv:2607.19657v2` analyze:
1. **Volume Integral Quantifier (VIQ)**: integrability of `4 π (ρ + p_r) r²` on `(r₀, ∞)` iff
   `ξ(α, β) < -1`, its closed-form evaluation `I_UG`, the Strategy A restriction `β_A(α)` with
   `I_A < 0` and asymptotics, the three-region `(α, β)` parameter-space partition (`ParamWhite`,
   `ParamYellow`, `ParamGreen`) with tunability across `(-∞, -4 π r₀ / κ)`, and invariance under
   Strategy B's effective vacuum split `Λ_int(r)`.
2. **Effective Vacuum Sector**: the radial profile `Λ_int(r)` satisfying the non-conservation ODE
   and `lim_{r → ∞} Λ_int(r) = Λ_∞`, throat offset `ΔΛ`, sign trichotomy relative to `ξ = 2β`,
   power-law decay `O(r^{ξ - 2})`, strong-flaring limit (`ξ → -∞`), and VIQ-threshold limit
   (`ξ → -1`).
-/

public section

open Asymptotics Filter MeasureTheory
open scoped Topology

noncomputable section

namespace Papers.arxiv_2607_19657

/-! ### 1. Volume Integral Quantifier (VIQ) and Convergence -/

/-- Radial integrand `4 π (ρ(r) + p_r(r)) r²` of the Volume Integral Quantifier (VIQ). -/
def viqIntegrand (κ r₀ α β r : ℝ) : ℝ :=
  4 * Real.pi * (rho κ r₀ α β r + pr κ r₀ α β r) * r ^ 2

theorem viqIntegrand_def (κ r₀ α β : ℝ) :
    viqIntegrand κ r₀ α β =
      fun r ↦ 4 * Real.pi * (rho κ r₀ α β r + pr κ r₀ α β r) * r ^ 2 := by rfl

@[simp] theorem viqIntegrand_apply (κ r₀ α β r : ℝ) :
    viqIntegrand κ r₀ α β r = 4 * Real.pi * (rho κ r₀ α β r + pr κ r₀ α β r) * r ^ 2 := by rfl

/-- Compact power-law form `(ρ + p_r) r² = (ξ / κ) r₀^{-ξ} r^ξ` for `κ ≠ 0`, `r₀ > 0`,
`1 + α(2β - 1) ≠ 0`, and `r > 0`. -/
theorem rho_add_pr_mul_sq_eq {κ r₀ α β r : ℝ} (hκ : κ ≠ 0) (hr₀ : 0 < r₀)
    (hd : 1 + α * (2 * β - 1) ≠ 0) (hr : 0 < r) :
    (rho κ r₀ α β r + pr κ r₀ α β r) * r ^ 2 = (xi α β / κ) * r₀ ^ (-xi α β) * r ^ xi α β := by
  rw [rho_add_pr_eq_compact hκ hd hr₀ hr]
  have hrpow : r ^ (xi α β - 2) * r ^ 2 = r ^ xi α β := by
    rw [← Real.rpow_natCast r 2, ← Real.rpow_add hr]
    norm_num
  calc
    (xi α β / κ * r₀ ^ (-xi α β) * r ^ (xi α β - 2)) * r ^ 2
        = (xi α β / κ * r₀ ^ (-xi α β)) * (r ^ (xi α β - 2) * r ^ 2) := by ring
    _ = (xi α β / κ) * r₀ ^ (-xi α β) * r ^ xi α β := by rw [hrpow]

/-- Simplified power-law formula for `viqIntegrand` on `r > 0` when `κ ≠ 0`, `r₀ > 0`, and
`1 + α(2β - 1) ≠ 0`. -/
theorem viqIntegrand_eq {κ r₀ α β r : ℝ} (hκ : κ ≠ 0) (hr₀ : 0 < r₀)
    (hd : 1 + α * (2 * β - 1) ≠ 0) (hr : 0 < r) :
    viqIntegrand κ r₀ α β r = (4 * Real.pi * xi α β / κ) * r₀ ^ (-xi α β) * r ^ xi α β := by
  rw [viqIntegrand_apply]
  have h := rho_add_pr_mul_sq_eq (κ := κ) (r₀ := r₀) (α := α) (β := β) hκ hr₀ hd hr
  calc
    4 * Real.pi * (rho κ r₀ α β r + pr κ r₀ α β r) * r ^ 2
        = 4 * Real.pi * ((rho κ r₀ α β r + pr κ r₀ α β r) * r ^ 2) := by ring
    _ = 4 * Real.pi * ((xi α β / κ) * r₀ ^ (-xi α β) * r ^ xi α β) := by rw [h]
    _ = (4 * Real.pi * xi α β / κ) * r₀ ^ (-xi α β) * r ^ xi α β := by ring

/-- The VIQ integrand is integrable on `(r₀, ∞)` whenever `κ ≠ 0`, `r₀ > 0`, and `ξ < -1`. -/
theorem integrableOn_viqIntegrand_Ioi_of_lt {κ r₀ α β : ℝ} (hκ : κ ≠ 0) (hr₀ : 0 < r₀)
    (hxi : xi α β < -1) :
    IntegrableOn (viqIntegrand κ r₀ α β) (Set.Ioi r₀) := by
  let c : ℝ := (4 * Real.pi * xi α β / κ) * r₀ ^ (-xi α β)
  have hd : 1 + α * (2 * β - 1) ≠ 0 := denom_ne_zero_of_xi_ne_zero (by linarith)
  have hpow : IntegrableOn (fun r : ℝ ↦ r ^ xi α β) (Set.Ioi r₀) :=
    (integrableOn_Ioi_rpow_iff hr₀).2 hxi
  have hmul : IntegrableOn (fun r : ℝ ↦ c * r ^ xi α β) (Set.Ioi r₀) := hpow.const_mul c
  refine hmul.congr_fun (fun r hr ↦ ?_) measurableSet_Ioi
  exact (viqIntegrand_eq hκ hr₀ hd (lt_trans hr₀ hr)).symm

/-- For a flaring-out wormhole (`ξ < 0`) with `κ > 0` and `r₀ > 0`, the VIQ converges on
`(r₀, ∞)` if and only if `ξ(α, β) < -1`. -/
theorem integrableOn_viqIntegrand_Ioi_iff {κ r₀ α β : ℝ} (hκ : 0 < κ) (hr₀ : 0 < r₀)
    (hfl : FlaringOutInequality α β) :
    IntegrableOn (viqIntegrand κ r₀ α β) (Set.Ioi r₀) ↔ xi α β < -1 := by
  let c : ℝ := (4 * Real.pi * xi α β / κ) * r₀ ^ (-xi α β)
  have hc : c ≠ 0 := by
    refine mul_ne_zero (div_ne_zero (mul_ne_zero (by positivity) hfl.xi_neg.ne) hκ.ne') ?_
    exact (Real.rpow_pos_of_pos hr₀ _).ne'
  have heq : Set.EqOn (viqIntegrand κ r₀ α β) (fun r : ℝ ↦ c * r ^ xi α β) (Set.Ioi r₀) :=
    fun r hr ↦ viqIntegrand_eq hκ.ne' hr₀ hfl.denom_ne_zero (lt_trans hr₀ hr)
  have hcongr :
      IntegrableOn (viqIntegrand κ r₀ α β) (Set.Ioi r₀) ↔
        IntegrableOn (fun r : ℝ ↦ c * r ^ xi α β) (Set.Ioi r₀) :=
    ⟨fun h ↦ h.congr_fun heq measurableSet_Ioi, fun h ↦ h.congr_fun heq.symm measurableSet_Ioi⟩
  rw [hcongr, IntegrableOn, integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hc)]
  exact integrableOn_Ioi_rpow_iff hr₀

/-- Closed-form value `I_UG = -(4 π / κ) (ξ / (ξ + 1)) r₀` of the convergent VIQ. -/
def viqUG (κ r₀ α β : ℝ) : ℝ := -(4 * Real.pi / κ) * (xi α β / (xi α β + 1)) * r₀

theorem viqUG_def :
    viqUG = fun κ r₀ α β ↦ -(4 * Real.pi / κ) * (xi α β / (xi α β + 1)) * r₀ := by rfl

@[simp] theorem viqUG_apply (κ r₀ α β : ℝ) :
    viqUG κ r₀ α β = -(4 * Real.pi / κ) * (xi α β / (xi α β + 1)) * r₀ := by rfl

/-- Exact evaluation of the improper VIQ integral for `κ > 0`, `r₀ > 0`, and `ξ < -1`. -/
theorem integral_viqIntegrand_eq_viqUG {κ r₀ α β : ℝ} (hκ : 0 < κ) (hr₀ : 0 < r₀)
    (hxi : xi α β < -1) :
    ∫ r in Set.Ioi r₀, viqIntegrand κ r₀ α β r = viqUG κ r₀ α β := by
  let c : ℝ := (4 * Real.pi * xi α β / κ) * r₀ ^ (-xi α β)
  have hd : 1 + α * (2 * β - 1) ≠ 0 := denom_ne_zero_of_xi_ne_zero (by linarith)
  have heq : Set.EqOn (viqIntegrand κ r₀ α β) (fun r : ℝ ↦ c * r ^ xi α β) (Set.Ioi r₀) :=
    fun r hr ↦ viqIntegrand_eq hκ.ne' hr₀ hd (lt_trans hr₀ hr)
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
    integral_Ioi_rpow_of_lt hxi hr₀]
  have hrpow : r₀ ^ (-xi α β) * r₀ ^ (xi α β + 1) = r₀ := by
    rw [← Real.rpow_add hr₀]
    norm_num
  have hxi1 : xi α β + 1 ≠ 0 := by linarith
  calc
    c * (-r₀ ^ (xi α β + 1) / (xi α β + 1))
        = -(4 * Real.pi / κ) * (xi α β / (xi α β + 1)) *
            (r₀ ^ (-xi α β) * r₀ ^ (xi α β + 1)) := by dsimp [c]; ring
    _ = viqUG κ r₀ α β := by rw [hrpow, viqUG_apply]

/-- For `ξ < -1`, the ratio `ξ / (ξ + 1)` is strictly positive. -/
theorem xi_div_xi_add_one_pos {α β : ℝ} (hxi : xi α β < -1) :
    0 < xi α β / (xi α β + 1) :=
  div_pos_of_neg_of_neg (by linarith) (by linarith)

/-- For `ξ < -1`, the ratio `ξ / (ξ + 1)` strictly exceeds `1`. -/
theorem one_lt_xi_div_xi_add_one {α β : ℝ} (hxi : xi α β < -1) :
    1 < xi α β / (xi α β + 1) := by
  have hden : xi α β + 1 < 0 := by linarith
  rw [lt_div_iff_of_neg hden]
  linarith

/-- Whenever the VIQ converges (`ξ < -1`) with `κ > 0` and `r₀ > 0`, `I_UG` is strictly negative,
confirming integrated NEC violation. -/
theorem viqUG_neg {κ r₀ α β : ℝ} (hκ : 0 < κ) (hr₀ : 0 < r₀) (hxi : xi α β < -1) :
    viqUG κ r₀ α β < 0 := by
  rw [viqUG_apply]
  have h1 : 0 < 4 * Real.pi / κ := by positivity
  have h2 : 0 < xi α β / (xi α β + 1) := xi_div_xi_add_one_pos hxi
  have hneg : -(4 * Real.pi / κ) * (xi α β / (xi α β + 1)) < 0 := by nlinarith
  exact mul_neg_of_neg_of_pos hneg hr₀

/-! ### 2. Strategy A Curve, Asymptotics, and Exact Benchmarks -/

/-- Shape-function exponent `ξ_A(α) = -(1 + α) / α` along the energy-conserving Strategy A
curve. -/
def xiA (α : ℝ) : ℝ := -(1 + α) / α

theorem xiA_def : xiA = fun α ↦ -(1 + α) / α := by rfl

@[simp] theorem xiA_apply (α : ℝ) : xiA α = -(1 + α) / α := by rfl

/-- Tangential anisotropy parameter `β_A(α) = -(1 + α) / (2α)` defining the Strategy A curve. -/
def betaA (α : ℝ) : ℝ := -(1 + α) / (2 * α)

theorem betaA_def : betaA = fun α ↦ -(1 + α) / (2 * α) := by rfl

@[simp] theorem betaA_apply (α : ℝ) : betaA α = -(1 + α) / (2 * α) := by rfl

/-- Strategy A Volume Integral Quantifier `I_A(α) = -(4 π / κ)(1 + α) r₀`. -/
def viqA (κ r₀ α : ℝ) : ℝ := -(4 * Real.pi / κ) * (1 + α) * r₀

theorem viqA_def : viqA = fun κ r₀ α ↦ -(4 * Real.pi / κ) * (1 + α) * r₀ := by rfl

@[simp] theorem viqA_apply (κ r₀ α : ℝ) : viqA κ r₀ α = -(4 * Real.pi / κ) * (1 + α) * r₀ := by
  rfl

theorem betaA_eq_xiA_div_two {α : ℝ} (hα : α ≠ 0) : betaA α = xiA α / 2 := by
  rw [betaA_apply, xiA_apply]
  field_simp

/-- Eliminating `β = ξ / 2` from the barotropic relation yields the quadratic identity
`(ξ - 2)(α ξ + α + 1) = 0`. -/
theorem xi_quad_of_beta_eq_xi_div_two {α β : ℝ} (hd : 1 + α * (2 * β - 1) ≠ 0)
    (hβ : β = xi α β / 2) :
    (xi α β - 2) * (α * xi α β + α + 1) = 0 := by
  have hden : 1 + α * (2 * (xi α β / 2) - 1) = 1 + α * (2 * β - 1) := by rw [← hβ]
  have hmul : xi α β * (1 + α * (2 * (xi α β / 2) - 1)) = 2 * (α + 1) := by
    rw [hden, xi_def]
    exact div_mul_cancel₀ _ hd
  linarith

/-- For a flaring-out wormhole (`ξ < 0`), imposing `β = ξ / 2` forces `α ≠ 0`, `ξ = ξ_A(α)`,
and `β = β_A(α)`. -/
theorem eq_xiA_and_betaA_of_beta_eq_xi_div_two {α β : ℝ} (hfl : FlaringOutInequality α β)
    (hβ : β = xi α β / 2) :
    α ≠ 0 ∧ xi α β = xiA α ∧ β = betaA α := by
  have hquad := xi_quad_of_beta_eq_xi_div_two hfl.denom_ne_zero hβ
  have hxi2 : xi α β - 2 ≠ 0 := by linarith [hfl.xi_neg]
  have hlin : α * xi α β + α + 1 = 0 := (mul_eq_zero.mp hquad).resolve_left hxi2
  have hα : α ≠ 0 := hfl.alpha_ne_zero
  have hxiA : xi α β = xiA α := by
    rw [xiA_apply]
    field_simp
    linarith
  refine ⟨hα, hxiA, ?_⟩
  rw [hβ, hxiA, betaA_eq_xiA_div_two hα]

/-- Substituting `β = β_A(α)` recovers `ξ(α, β_A(α)) = ξ_A(α)` for every `α ≠ 0`. -/
theorem xi_betaA {α : ℝ} (hα : α ≠ 0) : xi α (betaA α) = xiA α := by
  have hden : 1 + α * (2 * betaA α - 1) = -2 * α := by
    rw [betaA_apply]
    field_simp
    ring
  rw [xi_def, hden, xiA_apply]
  field_simp
  ring

/-- Along the Strategy A curve for `α > 0`, `ξ_A(α) < -1`, so the curve lies strictly inside
the finite-VIQ region. -/
theorem xiA_lt_neg_one {α : ℝ} (hα : 0 < α) : xiA α < -1 := by
  rw [xiA_apply, div_lt_iff₀ hα]
  linarith

/-- For `α < -1`, `β_A(α)` still satisfies flaring-out, but `-1 < ξ_A(α) < 0` (divergent VIQ),
explaining why the finite-VIQ Strategy A branch restricts to `α > 0`. -/
theorem xiA_divergent_of_lt_neg_one {α : ℝ} (hα : α < -1) : -1 < xiA α ∧ xiA α < 0 := by
  rw [xiA_apply]
  have hneg : α < 0 := by linarith
  exact ⟨(lt_div_iff_of_neg hneg).2 (by linarith), (div_lt_iff_of_neg hneg).2 (by linarith)⟩

theorem flaringOutInequality_betaA {α : ℝ} (hα : 0 < α) : FlaringOutInequality α (betaA α) :=
  (flaringOutInequality_iff_xi_neg α (betaA α)).2
    (by rw [xi_betaA hα.ne']; linarith [xiA_lt_neg_one hα])

theorem integrableOn_viqIntegrand_betaA {κ r₀ α : ℝ} (hκ : 0 < κ) (hr₀ : 0 < r₀) (hα : 0 < α) :
    IntegrableOn (viqIntegrand κ r₀ α (betaA α)) (Set.Ioi r₀) :=
  integrableOn_viqIntegrand_Ioi_of_lt hκ.ne' hr₀ (by rw [xi_betaA hα.ne']; exact xiA_lt_neg_one hα)

theorem xiA_div_xiA_add_one {α : ℝ} (hα : α ≠ 0) : xiA α / (xiA α + 1) = 1 + α := by
  rw [xiA_apply]
  field_simp
  ring

/-- Along Strategy A (`α > 0`), `I_UG` simplifies to `I_A(α) = -(4 π / κ)(1 + α) r₀`. -/
theorem viqUG_betaA_eq_viqA {κ r₀ α : ℝ} (hκ : κ ≠ 0) (hα : 0 < α) :
    viqUG κ r₀ α (betaA α) = viqA κ r₀ α := by
  rw [viqUG_apply, viqA_apply, xi_betaA hα.ne', xiA_apply]
  field_simp
  ring

theorem integral_viqIntegrand_betaA_eq_viqA {κ r₀ α : ℝ} (hκ : 0 < κ) (hr₀ : 0 < r₀)
    (hα : 0 < α) :
    ∫ r in Set.Ioi r₀, viqIntegrand κ r₀ α (betaA α) r = viqA κ r₀ α := by
  rw [integral_viqIntegrand_eq_viqUG hκ hr₀ (by rw [xi_betaA hα.ne']; exact xiA_lt_neg_one hα),
    viqUG_betaA_eq_viqA hκ.ne' hα]

theorem viqA_neg {κ r₀ α : ℝ} (hκ : 0 < κ) (hr₀ : 0 < r₀) (hα : 0 < α) :
    viqA κ r₀ α < 0 := by
  rw [viqA_apply]
  have h1 : 0 < 4 * Real.pi / κ := by positivity
  have hneg : -(4 * Real.pi / κ) * (1 + α) < 0 := by nlinarith
  exact mul_neg_of_neg_of_pos hneg hr₀

/-- As `α → 0⁺`, `β_A(α) → -∞`. -/
theorem betaA_tendsto_zero_right : Tendsto betaA (𝓝[>] 0) atBot := by
  have hev : (fun α : ℝ ↦ -(1 / 2 * α⁻¹ + 1 / 2)) =ᶠ[𝓝[>] 0] betaA := by
    filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
    rw [betaA_apply]
    field_simp
  refine Tendsto.congr' hev ?_
  rw [Filter.tendsto_neg_atBot_iff]
  have h1 : Tendsto (fun α : ℝ ↦ α⁻¹ * (1 / 2 : ℝ)) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.atTop_mul_const (by norm_num)
  have h2 : Tendsto (fun α : ℝ ↦ 1 / 2 * α⁻¹ + 1 / 2) (𝓝[>] 0) atTop := by
    simpa [mul_comm] using h1.atTop_add tendsto_const_nhds
  exact h2

/-- As `α → ∞`, `β_A(α)` approaches the horizontal asymptote `-1 / 2`. -/
theorem betaA_tendsto_atTop : Tendsto betaA atTop (𝓝 (-1 / 2)) := by
  have hev : (fun α : ℝ ↦ -(1 / 2 : ℝ) * α⁻¹ - 1 / 2) =ᶠ[atTop] betaA := by
    filter_upwards [eventually_ne_atTop (0 : ℝ)] with α hα
    rw [betaA_apply]
    field_simp
    ring
  refine Tendsto.congr' hev ?_
  have h := (tendsto_const_nhds (x := -(1 / 2 : ℝ))).mul tendsto_inv_atTop_zero |>.sub
    (tendsto_const_nhds (x := (1 / 2 : ℝ)))
  convert h using 2
  norm_num

/-- Red-star exact case and representative Strategy A benchmarks. -/
theorem betaA_one : betaA 1 = -1 := by rw [betaA_apply]; norm_num

theorem xiA_one : xiA 1 = -2 := by rw [xiA_apply]; norm_num

theorem xi_one_neg_one : xi 1 (-1) = -2 := by rw [xi_def]; norm_num

theorem xiA_benchmarks : xiA (1 / 5) = -6 ∧ xiA (1 / 2) = -3 ∧ xiA 2 = -3 / 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> { rw [xiA_apply]; norm_num }

/-! ### 3. Parameter-Space Partition, Tunability, and Strategy B Invariance -/

/-- White region of `(α, β)` parameter space: flaring-out fails (`ξ ≥ 0`), no throat exists. -/
def ParamWhite (α β : ℝ) : Prop := ¬ FlaringOutInequality α β

theorem paramWhite_def : ParamWhite = fun α β ↦ ¬ FlaringOutInequality α β := by rfl

@[simp] theorem paramWhite_iff (α β : ℝ) : ParamWhite α β ↔ ¬ FlaringOutInequality α β := Iff.rfl

/-- Yellow region of `(α, β)` parameter space: geometric wormhole (`-1 ≤ ξ < 0`) with divergent
VIQ. -/
def ParamYellow (α β : ℝ) : Prop := -1 ≤ xi α β ∧ xi α β < 0

theorem paramYellow_def : ParamYellow = fun α β ↦ -1 ≤ xi α β ∧ xi α β < 0 := by rfl

@[simp] theorem paramYellow_iff (α β : ℝ) : ParamYellow α β ↔ -1 ≤ xi α β ∧ xi α β < 0 := Iff.rfl

/-- Green region of `(α, β)` parameter space: physically admissible wormhole (`ξ < -1`) with
finite VIQ. -/
def ParamGreen (α β : ℝ) : Prop := xi α β < -1

theorem paramGreen_def : ParamGreen = fun α β ↦ xi α β < -1 := by rfl

@[simp] theorem paramGreen_iff (α β : ℝ) : ParamGreen α β ↔ xi α β < -1 := Iff.rfl

theorem paramWhite_iff_nonneg_xi {α β : ℝ} (hd : 1 + α * (2 * β - 1) ≠ 0) :
    ParamWhite α β ↔ 0 ≤ xi α β := by
  rw [paramWhite_iff, flaringOutInequality_def, xi_def, not_lt]
  rcases lt_or_gt_of_ne hd with hneg | hpos
  · rw [le_div_iff_of_neg hneg, zero_mul, le_div_iff_of_neg hneg, zero_mul]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  · rw [le_div_iff₀ hpos, zero_mul, le_div_iff₀ hpos, zero_mul]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Off the pole locus `1 + α(2β - 1) ≠ 0`, `ParamWhite`, `ParamYellow`, and `ParamGreen`
partition `(α, β)` parameter space. -/
theorem paramSpace_exhaustive {α β : ℝ} (hd : 1 + α * (2 * β - 1) ≠ 0) :
    ParamWhite α β ∨ ParamYellow α β ∨ ParamGreen α β := by
  rw [paramWhite_iff_nonneg_xi hd, paramYellow_iff, paramGreen_iff]
  rcases le_or_gt 0 (xi α β) with h0 | h0
  · exact Or.inl h0
  · rcases le_or_gt (-1) (xi α β) with h1 | h1
    · exact Or.inr (Or.inl ⟨h1, h0⟩)
    · exact Or.inr (Or.inr h1)

theorem paramSpace_disjoint_white_yellow (α β : ℝ) :
    ¬ (ParamWhite α β ∧ ParamYellow α β) := by
  rintro ⟨hw, hy⟩
  have hneg : xi α β < 0 := ((paramYellow_iff α β).1 hy).2
  have hd : 1 + α * (2 * β - 1) ≠ 0 := denom_ne_zero_of_xi_ne_zero hneg.ne
  have h0 : 0 ≤ xi α β := (paramWhite_iff_nonneg_xi hd).1 hw
  linarith

theorem paramSpace_disjoint_white_green (α β : ℝ) :
    ¬ (ParamWhite α β ∧ ParamGreen α β) := by
  rintro ⟨hw, hg⟩
  have hlt : xi α β < -1 := (paramGreen_iff α β).1 hg
  have hd : 1 + α * (2 * β - 1) ≠ 0 := denom_ne_zero_of_xi_ne_zero (by linarith)
  have h0 : 0 ≤ xi α β := (paramWhite_iff_nonneg_xi hd).1 hw
  linarith

theorem paramSpace_disjoint_yellow_green (α β : ℝ) :
    ¬ (ParamYellow α β ∧ ParamGreen α β) := by
  rw [paramYellow_iff, paramGreen_iff]; rintro ⟨⟨h1, _⟩, hlt⟩; linarith

theorem paramGreen_betaA {α : ℝ} (hα : 0 < α) : ParamGreen α (betaA α) := by
  rw [paramGreen_iff, xi_betaA hα.ne']
  exact xiA_lt_neg_one hα

theorem paramGreen_one_neg_one : ParamGreen 1 (-1) := by
  rw [paramGreen_iff, xi_one_neg_one]
  norm_num

theorem not_integrableOn_of_paramYellow {κ r₀ α β : ℝ} (hκ : 0 < κ) (hr₀ : 0 < r₀)
    (hy : ParamYellow α β) :
    ¬ IntegrableOn (viqIntegrand κ r₀ α β) (Set.Ioi r₀) := by
  rw [paramYellow_iff] at hy
  have hfl : FlaringOutInequality α β := (flaringOutInequality_iff_xi_neg α β).2 hy.2
  rw [integrableOn_viqIntegrand_Ioi_iff hκ hr₀ hfl]
  linarith

theorem integrableOn_of_paramGreen {κ r₀ α β : ℝ} (hκ : 0 < κ) (hr₀ : 0 < r₀)
    (hg : ParamGreen α β) :
    IntegrableOn (viqIntegrand κ r₀ α β) (Set.Ioi r₀) :=
  integrableOn_viqIntegrand_Ioi_of_lt hκ.ne' hr₀ ((paramGreen_iff α β).1 hg)

/-- Every green-region parameter pair gives `I_UG < -(4 π / κ) r₀`. -/
theorem viqUG_lt_bound {κ r₀ α β : ℝ} (hκ : 0 < κ) (hr₀ : 0 < r₀) (hg : ParamGreen α β) :
    viqUG κ r₀ α β < -(4 * Real.pi / κ) * r₀ := by
  have hxi : xi α β < -1 := (paramGreen_iff α β).1 hg
  have hratio : 1 < xi α β / (xi α β + 1) := one_lt_xi_div_xi_add_one hxi
  have hcoeff : 0 < (4 * Real.pi / κ) * r₀ := by positivity
  rw [viqUG_apply]
  have hmul : (4 * Real.pi / κ) * r₀ * 1 < (4 * Real.pi / κ) * r₀ * (xi α β / (xi α β + 1)) :=
    mul_lt_mul_of_pos_left hratio hcoeff
  linarith

/-- Tunability of UG exotic matter content: for fixed `α > 0`, `κ > 0`, `r₀ > 0`, and any target
`I₀ < -(4 π / κ) r₀`, there exists `β` in the green region achieving `I_UG = I₀`. -/
theorem exists_paramGreen_viqUG_eq {κ r₀ α I₀ : ℝ} (hα : 0 < α) (hκ : 0 < κ) (hr₀ : 0 < r₀)
    (hI₀ : I₀ < -(4 * Real.pi / κ) * r₀) :
    ∃ β : ℝ, ParamGreen α β ∧ viqUG κ r₀ α β = I₀ ∧
      ∫ r in Set.Ioi r₀, viqIntegrand κ r₀ α β r = I₀ := by
  let c : ℝ := -(4 * Real.pi / κ) * r₀
  have hc : c < 0 := by
    dsimp [c]
    have hpos : 0 < (4 * Real.pi / κ) * r₀ := by positivity
    linarith
  let s : ℝ := I₀ / c
  have hs : 1 < s := (lt_div_iff_of_neg hc).2 (by simpa [c] using hI₀)
  let ξ₀ : ℝ := -s / (s - 1)
  have hξ₀ : ξ₀ < -1 := by
    dsimp [ξ₀]
    rw [div_lt_iff₀ (by linarith)]
    linarith
  let β : ℝ := ((α - 1) + 2 * (α + 1) / ξ₀) / (2 * α)
  have hden : 1 + α * (2 * β - 1) = 2 * (α + 1) / ξ₀ := by
    dsimp [β]
    field_simp
    ring
  have hxi : xi α β = ξ₀ := by
    rw [xi_def, hden]
    have hα1 : α + 1 ≠ 0 := by linarith
    have hξ0 : ξ₀ ≠ 0 := by linarith
    field_simp
  have hratio : ξ₀ / (ξ₀ + 1) = s := by
    dsimp [ξ₀]
    have hs1 : s - 1 ≠ 0 := by linarith
    field_simp
    ring
  have hviq : viqUG κ r₀ α β = I₀ := by
    rw [viqUG_apply, hxi, hratio]
    have hc_ne : c ≠ 0 := hc.ne
    calc
      -(4 * Real.pi / κ) * s * r₀ = c * (I₀ / c) := by dsimp [c, s]; ring
      _ = I₀ := mul_div_cancel₀ I₀ hc_ne
  refine ⟨β, (paramGreen_iff α β).2 (hxi ▸ hξ₀), hviq, ?_⟩
  rw [integral_viqIntegrand_eq_viqUG hκ hr₀ (hxi ▸ hξ₀), hviq]

/-- Pointwise cancellation of the effective vacuum term `Λ(r) / κ` in the Strategy B radial
NEC combination `ρ_tot + p_r^tot` (`ρ_tot = ρ - Λ / κ`, `p_r^tot = p_r + Λ / κ`). -/
theorem rho_add_pr_strategyB_eq {κ r₀ α β r : ℝ} (Λ : ℝ → ℝ) (hκ : κ ≠ 0)
    (hd : 1 + α * (2 * β - 1) ≠ 0) (hr₀ : 0 < r₀) (hr : 0 < r) :
    (rho κ r₀ α β r - Λ r / κ) + (pr κ r₀ α β r + Λ r / κ) =
      rho κ r₀ α β r + pr κ r₀ α β r := by
  calc
    (rho κ r₀ α β r - Λ r / κ) + (pr κ r₀ α β r + Λ r / κ)
        = (rho κ r₀ α β r + pr κ r₀ α β r) + (Λ r - Λ r) / κ := by
            field_simp
            ring
    _ = (xi α β / κ) * r₀ ^ (-xi α β) * r ^ (xi α β - 2) := by
          rw [sub_self, zero_div, add_zero, rho_add_pr_eq_compact hκ hd hr₀ hr]
    _ = rho κ r₀ α β r + pr κ r₀ α β r := (rho_add_pr_eq_compact hκ hd hr₀ hr).symm

theorem viqIntegrand_strategyB_eq {κ r₀ α β r : ℝ} (Λ : ℝ → ℝ) (hκ : κ ≠ 0)
    (hd : 1 + α * (2 * β - 1) ≠ 0) (hr₀ : 0 < r₀) (hr : 0 < r) :
    4 * Real.pi * ((rho κ r₀ α β r - Λ r / κ) + (pr κ r₀ α β r + Λ r / κ)) * r ^ 2 =
      viqIntegrand κ r₀ α β r := by
  rw [rho_add_pr_strategyB_eq Λ hκ hd hr₀ hr, viqIntegrand_apply]

theorem integrableOn_viqIntegrand_strategyB_iff {κ r₀ α β : ℝ} (Λ : ℝ → ℝ) (hκ : 0 < κ)
    (hr₀ : 0 < r₀) (hfl : FlaringOutInequality α β) :
    IntegrableOn
        (fun r ↦
          4 * Real.pi * ((rho κ r₀ α β r - Λ r / κ) + (pr κ r₀ α β r + Λ r / κ)) * r ^ 2)
        (Set.Ioi r₀) ↔ xi α β < -1 := by
  have heq :
      Set.EqOn
        (fun r ↦
          4 * Real.pi * ((rho κ r₀ α β r - Λ r / κ) + (pr κ r₀ α β r + Λ r / κ)) * r ^ 2)
        (viqIntegrand κ r₀ α β) (Set.Ioi r₀) :=
    fun r hr ↦ viqIntegrand_strategyB_eq Λ hκ.ne' hfl.denom_ne_zero hr₀ (lt_trans hr₀ hr)
  rw [integrableOn_congr_fun heq measurableSet_Ioi]
  exact integrableOn_viqIntegrand_Ioi_iff hκ hr₀ hfl

/-- Strategy B VIQ invariance: `I_B = I_UG` for any radial vacuum profile `Λ(r)`. -/
theorem integral_viqIntegrand_strategyB_eq_viqUG {κ r₀ α β : ℝ} (Λ : ℝ → ℝ) (hκ : 0 < κ)
    (hr₀ : 0 < r₀) (hxi : xi α β < -1) :
    ∫ r in Set.Ioi r₀,
        4 * Real.pi * ((rho κ r₀ α β r - Λ r / κ) + (pr κ r₀ α β r + Λ r / κ)) * r ^ 2 =
      viqUG κ r₀ α β := by
  have hd : 1 + α * (2 * β - 1) ≠ 0 := denom_ne_zero_of_xi_ne_zero (by linarith)
  have heq :
      Set.EqOn
        (fun r ↦
          4 * Real.pi * ((rho κ r₀ α β r - Λ r / κ) + (pr κ r₀ α β r + Λ r / κ)) * r ^ 2)
        (viqIntegrand κ r₀ α β) (Set.Ioi r₀) :=
    fun r hr ↦ viqIntegrand_strategyB_eq Λ hκ.ne' hd hr₀ (lt_trans hr₀ hr)
  rw [setIntegral_congr_fun measurableSet_Ioi heq]
  exact integral_viqIntegrand_eq_viqUG hκ hr₀ hxi

/-! ### 4. Effective Vacuum Sector `Λ_int(r)`, Throat Offset `ΔΛ`, and Asymptotics -/

/-- Effective vacuum profile `Λ_int(r)` satisfying `lim_{r → ∞} Λ_int(r) = Λ_∞` when `ξ < 2`. -/
def lambdaIntProfile (Λinf r₀ α β r : ℝ) : ℝ :=
  Λinf - (α * xi α β * (xi α β - 2 * β) / ((α + 1) * (xi α β - 2))) *
    r₀ ^ (-xi α β) * r ^ (xi α β - 2)

theorem lambdaIntProfile_def (Λinf r₀ α β : ℝ) :
    lambdaIntProfile Λinf r₀ α β =
      fun r ↦ Λinf - (α * xi α β * (xi α β - 2 * β) / ((α + 1) * (xi α β - 2))) *
        r₀ ^ (-xi α β) * r ^ (xi α β - 2) := by rfl

@[simp] theorem lambdaIntProfile_apply (Λinf r₀ α β r : ℝ) :
    lambdaIntProfile Λinf r₀ α β r =
      Λinf - (α * xi α β * (xi α β - 2 * β) / ((α + 1) * (xi α β - 2))) *
        r₀ ^ (-xi α β) * r ^ (xi α β - 2) := by rfl

/-- Throat vacuum offset `ΔΛ = Λ_int(r₀) - Λ_∞`. -/
def deltaLambda (r₀ α β : ℝ) : ℝ :=
  -(α * xi α β * (xi α β - 2 * β) / ((α + 1) * (xi α β - 2) * r₀ ^ 2))

theorem deltaLambda_def :
    deltaLambda =
      fun r₀ α β ↦ -(α * xi α β * (xi α β - 2 * β) / ((α + 1) * (xi α β - 2) * r₀ ^ 2)) := by
  rfl

@[simp] theorem deltaLambda_apply (r₀ α β : ℝ) :
    deltaLambda r₀ α β =
      -(α * xi α β * (xi α β - 2 * β) / ((α + 1) * (xi α β - 2) * r₀ ^ 2)) := by rfl

private theorem lambdaIntProfile_prefactor_eq {α β : ℝ} (ha : α + 1 ≠ 0)
    (hd : 1 + α * (2 * β - 1) ≠ 0) (hxi : xi α β ≠ 2) :
    α * xi α β * (xi α β - 2 * β) / ((α + 1) * (xi α β - 2)) =
      2 * α * (xi α β - 2 * β) / ((1 + α * (2 * β - 1)) * (xi α β - 2)) := by
  have hq : xi α β / (α + 1) = 2 / (1 + α * (2 * β - 1)) := by
    rw [xi_def]
    field_simp
  have hxi2 : xi α β - 2 ≠ 0 := sub_ne_zero.mpr hxi
  have h1 : α * xi α β * (xi α β - 2 * β) / ((α + 1) * (xi α β - 2)) =
      (xi α β / (α + 1)) * (α * (xi α β - 2 * β) / (xi α β - 2)) := by
    field_simp
  rw [h1, hq]
  field_simp

private theorem lambdaIntProfile_eq_scaled {Λinf r₀ α β r : ℝ} (ha : α + 1 ≠ 0)
    (hd : 1 + α * (2 * β - 1) ≠ 0) (hxi : xi α β ≠ 2) (hr₀ : 0 < r₀) (hr : 0 < r) :
    lambdaIntProfile Λinf r₀ α β r =
      Λinf - (2 * α * (xi α β - 2 * β) / ((1 + α * (2 * β - 1)) * (xi α β - 2))) *
        r₀ ^ (-2 : ℝ) * (r / r₀) ^ (xi α β - 2) := by
  rw [lambdaIntProfile_apply, lambdaIntProfile_prefactor_eq ha hd hxi, Real.div_rpow hr.le hr₀.le,
    div_eq_mul_inv _ (r₀ ^ _), ← Real.rpow_neg hr₀.le]
  have hr₀exp : r₀ ^ (-2 : ℝ) * r₀ ^ (-(xi α β - 2)) = r₀ ^ (-xi α β) := by
    rw [← Real.rpow_add hr₀]
    congr 1
    ring
  calc
    Λinf - 2 * α * (xi α β - 2 * β) / ((1 + α * (2 * β - 1)) * (xi α β - 2)) *
        r₀ ^ (-xi α β) * r ^ (xi α β - 2)
        = Λinf - 2 * α * (xi α β - 2 * β) / ((1 + α * (2 * β - 1)) * (xi α β - 2)) *
            (r₀ ^ (-2 : ℝ) * r₀ ^ (-(xi α β - 2))) * r ^ (xi α β - 2) := by rw [hr₀exp]
    _ = Λinf - 2 * α * (xi α β - 2 * β) / ((1 + α * (2 * β - 1)) * (xi α β - 2)) *
          r₀ ^ (-2 : ℝ) * (r ^ (xi α β - 2) * r₀ ^ (-(xi α β - 2))) := by ring

/-- Radial derivative of `Λ_int(r)` for `r > 0`, `r₀ > 0`, `α + 1 ≠ 0`, `1 + α(2β - 1) ≠ 0`,
and `ξ ≠ 2`. -/
theorem hasDerivAt_lambdaIntProfile {Λinf r₀ α β r : ℝ} (ha : α + 1 ≠ 0)
    (hd : 1 + α * (2 * β - 1) ≠ 0) (hxi : xi α β ≠ 2) (hr₀ : 0 < r₀) (hr : 0 < r) :
    HasDerivAt (lambdaIntProfile Λinf r₀ α β)
      (-(α * xi α β * (xi α β - 2 * β) / (α + 1)) * r₀ ^ (-xi α β) * r ^ (xi α β - 3)) r := by
  let C₁ : ℝ :=
    (2 * α * (xi α β - 2 * β) / ((1 + α * (2 * β - 1)) * (xi α β - 2))) * r₀ ^ (-2 : ℝ)
  have hquot : HasDerivAt (fun s : ℝ ↦ s / r₀) (1 / r₀) r :=
    (hasDerivAt_id r).div_const r₀
  have hrdiv : r / r₀ ≠ 0 := div_ne_zero hr.ne' hr₀.ne'
  have hpow :
      HasDerivAt (fun s : ℝ ↦ (s / r₀) ^ (xi α β - 2))
        (1 / r₀ * (xi α β - 2) * (r / r₀) ^ (xi α β - 3)) r := by
    have h1 := hquot.rpow_const (p := xi α β - 2) (Or.inl hrdiv)
    have h2 : xi α β - 2 - 1 = xi α β - 3 := by ring
    rwa [h2] at h1
  have hsub := (hasDerivAt_const r Λinf).sub (hpow.const_mul C₁)
  have hev :
      lambdaIntProfile Λinf r₀ α β =ᶠ[𝓝 r]
        fun s ↦ Λinf - C₁ * (s / r₀) ^ (xi α β - 2) := by
    filter_upwards [lt_mem_nhds hr] with s hs
    exact lambdaIntProfile_eq_scaled ha hd hxi hr₀ hs
  have hder := hsub.congr_of_eventuallyEq hev
  have hxi2 : xi α β - 2 ≠ 0 := sub_ne_zero.mpr hxi
  have hq : xi α β / (α + 1) = 2 / (1 + α * (2 * β - 1)) := by
    rw [xi_def]
    field_simp
  have hrpow :
      (r / r₀) ^ (xi α β - 3) * r₀ ^ (-2 : ℝ) / r₀ =
        r₀ ^ (-xi α β) * r ^ (xi α β - 3) := by
    rw [Real.div_rpow hr.le hr₀.le, div_eq_mul_inv _ (r₀ ^ _), ← Real.rpow_neg hr₀.le,
      div_eq_mul_inv _ r₀, ← Real.rpow_neg_one r₀]
    have hadd : r₀ ^ (-(xi α β - 3)) * r₀ ^ (-2 : ℝ) * r₀ ^ (-1 : ℝ) = r₀ ^ (-xi α β) := by
      rw [← Real.rpow_add hr₀, ← Real.rpow_add hr₀]
      congr 1
      ring
    calc
      r ^ (xi α β - 3) * r₀ ^ (-(xi α β - 3)) * r₀ ^ (-2 : ℝ) * r₀ ^ (-1 : ℝ)
          = (r₀ ^ (-(xi α β - 3)) * r₀ ^ (-2 : ℝ) * r₀ ^ (-1 : ℝ)) * r ^ (xi α β - 3) := by
              ring
      _ = r₀ ^ (-xi α β) * r ^ (xi α β - 3) := by rw [hadd]
  convert hder using 1
  calc
    -(α * xi α β * (xi α β - 2 * β) / (α + 1)) * r₀ ^ (-xi α β) * r ^ (xi α β - 3)
        = -(α * (xi α β / (α + 1)) * (xi α β - 2 * β)) *
            (r₀ ^ (-xi α β) * r ^ (xi α β - 3)) := by ring
    _ = -(α * (2 / (1 + α * (2 * β - 1))) * (xi α β - 2 * β)) *
          ((r / r₀) ^ (xi α β - 3) * r₀ ^ (-2 : ℝ) / r₀) := by rw [hq, hrpow]
    _ = 0 - C₁ * (1 / r₀ * (xi α β - 2) * (r / r₀) ^ (xi α β - 3)) := by
          dsimp [C₁]
          field_simp
          ring

/-- Consistency with the radial non-conservation equation
`Λ_int'(r) = -κ (α ρ'(r) + (2 / r) α (1 - β) ρ(r))`. -/
theorem hasDerivAt_lambdaIntProfile_eq_neg_kappa_conservation {κ Λinf r₀ α β r : ℝ}
    (hfl : FlaringOutInequality α β) (hκ : κ ≠ 0) (hr₀ : 0 < r₀) (hr : 0 < r) :
    HasDerivAt (lambdaIntProfile Λinf r₀ α β)
      (-κ * (α * deriv (rho κ r₀ α β) r + (2 / r) * α * (1 - β) * rho κ r₀ α β r)) r := by
  have hxi2 : xi α β ≠ 2 := by linarith [hfl.xi_neg]
  have ha1 : α + 1 ≠ 0 := hfl.alpha_add_one_ne_zero
  have hd : 1 + α * (2 * β - 1) ≠ 0 := hfl.denom_ne_zero
  have hder := hasDerivAt_lambdaIntProfile (Λinf := Λinf) ha1 hd hxi2 hr₀ hr
  have hrho : deriv (rho κ r₀ α β) r = (xi α β - 2) * rho κ r₀ α β r / r :=
    (hasDerivAt_rho hfl hκ hr₀ hr).deriv
  have hrpow : r ^ (xi α β - 3) = r ^ (xi α β - 2) / r := by
    have : xi α β - 3 = (xi α β - 2) - 1 := by ring
    rw [this, Real.rpow_sub_one hr.ne', div_eq_mul_inv]
  convert hder using 1
  rw [hrho, rho_eq_compact hκ ha1 hd hr₀ hr, hrpow]
  field_simp
  ring

/-- Asymptotic boundary condition `lim_{r → ∞} Λ_int(r) = Λ_∞` whenever `α + 1 ≠ 0`,
`1 + α(2β - 1) ≠ 0`, `ξ < 2`, and `r₀ > 0`. -/
theorem tendsto_lambdaIntProfile_atTop {Λinf r₀ α β : ℝ} (ha : α + 1 ≠ 0)
    (hd : 1 + α * (2 * β - 1) ≠ 0) (hxi : xi α β < 2) (hr₀ : 0 < r₀) :
    Tendsto (lambdaIntProfile Λinf r₀ α β) atTop (𝓝 Λinf) := by
  let C₁ : ℝ :=
    (2 * α * (xi α β - 2 * β) / ((1 + α * (2 * β - 1)) * (xi α β - 2))) * r₀ ^ (-2 : ℝ)
  have hdiv : Tendsto (fun r : ℝ ↦ r / r₀) atTop atTop :=
    (tendsto_id.atTop_mul_const (inv_pos.mpr hr₀)).congr fun r ↦ (div_eq_mul_inv r r₀).symm
  have hpow : Tendsto (fun r : ℝ ↦ (r / r₀) ^ (xi α β - 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ ↦ (r / r₀) ^ (-(2 - xi α β))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by linarith)).comp hdiv
    simpa [show -(2 - xi α β) = xi α β - 2 by ring] using h1
  have hlim : Tendsto (fun r : ℝ ↦ Λinf - C₁ * (r / r₀) ^ (xi α β - 2)) atTop (𝓝 Λinf) := by
    simpa using (tendsto_const_nhds (x := Λinf)).sub
      ((tendsto_const_nhds (x := C₁)).mul hpow)
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  exact (lambdaIntProfile_eq_scaled ha hd hxi.ne hr₀ hr).symm

theorem FlaringOutInequality.tendsto_lambdaIntProfile_atTop {Λinf r₀ α β : ℝ}
    (hfl : FlaringOutInequality α β) (hr₀ : 0 < r₀) :
    Tendsto (lambdaIntProfile Λinf r₀ α β) atTop (𝓝 Λinf) :=
  Papers.arxiv_2607_19657.tendsto_lambdaIntProfile_atTop
    hfl.alpha_add_one_ne_zero hfl.denom_ne_zero (by linarith [hfl.xi_neg]) hr₀

/-- Throat evaluation `Λ_int(r₀) = Λ_∞ + ΔΛ` for `α + 1 ≠ 0`, `1 + α(2β - 1) ≠ 0`, `ξ ≠ 2`,
and `r₀ > 0`. -/
theorem lambdaIntProfile_throat {Λinf r₀ α β : ℝ} (ha : α + 1 ≠ 0)
    (hd : 1 + α * (2 * β - 1) ≠ 0) (hxi : xi α β ≠ 2) (hr₀ : 0 < r₀) :
    lambdaIntProfile Λinf r₀ α β r₀ = Λinf + deltaLambda r₀ α β := by
  rw [lambdaIntProfile_apply, deltaLambda_apply, lambdaIntProfile_prefactor_eq ha hd hxi,
    ← div_div _ _ (r₀ ^ 2), lambdaIntProfile_prefactor_eq ha hd hxi]
  have hrpow : r₀ ^ (-xi α β) * r₀ ^ (xi α β - 2) = (r₀ ^ 2)⁻¹ := by
    rw [← Real.rpow_add hr₀]
    have hexp : -xi α β + (xi α β - 2) = (-2 : ℝ) := by ring
    rw [hexp, Real.rpow_neg hr₀.le, Real.rpow_two]
  have hrpow' :
      (2 * α * (xi α β - 2 * β) / ((1 + α * (2 * β - 1)) * (xi α β - 2))) *
          r₀ ^ (-xi α β) * r₀ ^ (xi α β - 2) =
        (2 * α * (xi α β - 2 * β) / ((1 + α * (2 * β - 1)) * (xi α β - 2))) * (r₀ ^ 2)⁻¹ := by
    rw [mul_assoc, hrpow]
  rw [hrpow']
  have h0 : (1 + α * (2 * β - 1)) * (xi α β - 2) ≠ 0 := mul_ne_zero hd (sub_ne_zero.mpr hxi)
  field_simp
  ring

/-- For a flaring-out wormhole with `r₀ > 0`, `ΔΛ = 0` holds iff `ξ = 2β` (Strategy A). -/
theorem deltaLambda_eq_zero_iff {r₀ α β : ℝ} (hfl : FlaringOutInequality α β) (hr₀ : 0 < r₀) :
    deltaLambda r₀ α β = 0 ↔ xi α β = 2 * β := by
  rw [deltaLambda_apply, neg_eq_zero, div_eq_zero_iff]
  have hden : (α + 1) * (xi α β - 2) * r₀ ^ 2 ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero hfl.alpha_add_one_ne_zero ?_) (pow_ne_zero 2 hr₀.ne')
    linarith [hfl.xi_neg]
  have hα : α ≠ 0 := hfl.alpha_ne_zero
  have hxi : xi α β ≠ 0 := hfl.xi_neg.ne
  constructor
  · rintro (hnum | h0)
    · rcases mul_eq_zero.mp hnum with hαξ | hdiff
      · rcases mul_eq_zero.mp hαξ with h1 | h2
        · exact absurd h1 hα
        · exact absurd h2 hxi
      · exact sub_eq_zero.mp hdiff
    · exact absurd h0 hden
  · intro h
    left
    rw [h, sub_self, mul_zero]

theorem deltaLambda_eq_zero_iff_betaA {r₀ α β : ℝ} (hfl : FlaringOutInequality α β)
    (hr₀ : 0 < r₀) :
    deltaLambda r₀ α β = 0 ↔ β = betaA α := by
  rw [deltaLambda_eq_zero_iff hfl hr₀]
  constructor
  · intro h
    exact (eq_xiA_and_betaA_of_beta_eq_xi_div_two hfl (by linarith)).2.2
  · intro h
    rw [h, xi_betaA hfl.alpha_ne_zero, betaA_eq_xiA_div_two hfl.alpha_ne_zero]
    ring

private theorem deltaLambda_prefactor_neg {r₀ α β : ℝ} (hα : 0 < α) (hxi : xi α β < -1)
    (hr₀ : 0 < r₀) :
    -(α * xi α β) / ((α + 1) * (xi α β - 2) * r₀ ^ 2) < 0 := by
  have hnum : 0 < -(α * xi α β) := by nlinarith
  have hden1 : (α + 1) * (xi α β - 2) < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
  have hden : (α + 1) * (xi α β - 2) * r₀ ^ 2 < 0 :=
    mul_neg_of_neg_of_pos hden1 (sq_pos_of_pos hr₀)
  exact div_neg_of_pos_of_neg hnum hden

private theorem deltaLambda_eq_prefactor_mul (r₀ α β : ℝ) :
    deltaLambda r₀ α β =
      (-(α * xi α β) / ((α + 1) * (xi α β - 2) * r₀ ^ 2)) * (xi α β - 2 * β) := by
  rw [deltaLambda_apply]; ring

/-- Sign trichotomy case 1: when `ξ > 2β`, `ΔΛ < 0` and `Λ_int(r₀) < Λ_∞`. -/
theorem deltaLambda_neg_of_two_mul_lt {r₀ α β : ℝ} (hα : 0 < α) (hxi : xi α β < -1)
    (hr₀ : 0 < r₀) (hgt : 2 * β < xi α β) :
    deltaLambda r₀ α β < 0 := by
  rw [deltaLambda_eq_prefactor_mul]
  exact mul_neg_of_neg_of_pos (deltaLambda_prefactor_neg hα hxi hr₀) (by linarith)

theorem lambdaIntProfile_throat_lt_of_two_mul_lt {Λinf r₀ α β : ℝ} (hα : 0 < α)
    (hxi : xi α β < -1) (hr₀ : 0 < r₀) (hgt : 2 * β < xi α β) :
    lambdaIntProfile Λinf r₀ α β r₀ < Λinf := by
  have ha : α + 1 ≠ 0 := by linarith
  have hd : 1 + α * (2 * β - 1) ≠ 0 := denom_ne_zero_of_xi_ne_zero (by linarith)
  have hxi2 : xi α β ≠ 2 := by linarith
  rw [lambdaIntProfile_throat ha hd hxi2 hr₀]
  linarith [deltaLambda_neg_of_two_mul_lt hα hxi hr₀ hgt]

/-- Sign trichotomy case 2: when `ξ < 2β`, `ΔΛ > 0` and `Λ_int(r₀) > Λ_∞`. -/
theorem deltaLambda_pos_of_lt_two_mul {r₀ α β : ℝ} (hα : 0 < α) (hxi : xi α β < -1)
    (hr₀ : 0 < r₀) (hlt : xi α β < 2 * β) :
    0 < deltaLambda r₀ α β := by
  rw [deltaLambda_eq_prefactor_mul]
  exact mul_pos_of_neg_of_neg (deltaLambda_prefactor_neg hα hxi hr₀) (by linarith)

theorem lambdaIntProfile_throat_gt_of_lt_two_mul {Λinf r₀ α β : ℝ} (hα : 0 < α)
    (hxi : xi α β < -1) (hr₀ : 0 < r₀) (hlt : xi α β < 2 * β) :
    Λinf < lambdaIntProfile Λinf r₀ α β r₀ := by
  have ha : α + 1 ≠ 0 := by linarith
  have hd : 1 + α * (2 * β - 1) ≠ 0 := denom_ne_zero_of_xi_ne_zero (by linarith)
  have hxi2 : xi α β ≠ 2 := by linarith
  rw [lambdaIntProfile_throat ha hd hxi2 hr₀]
  linarith [deltaLambda_pos_of_lt_two_mul hα hxi hr₀ hlt]

/-- Sign trichotomy case 3: when `ξ = 2β`, `ΔΛ = 0` and `Λ_int(r) = Λ_∞` for all `r > 0`. -/
theorem deltaLambda_eq_zero_and_const_of_eq {Λinf r₀ α β : ℝ} (ha : α + 1 ≠ 0)
    (hd : 1 + α * (2 * β - 1) ≠ 0) (hxi : xi α β ≠ 2) (hr₀ : 0 < r₀)
    (heq : xi α β = 2 * β) :
    deltaLambda r₀ α β = 0 ∧ ∀ r : ℝ, 0 < r → lambdaIntProfile Λinf r₀ α β r = Λinf := by
  have hden1 : (1 + α * (2 * β - 1)) * (xi α β - 2) * r₀ ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero hd (sub_ne_zero.mpr hxi)) (pow_ne_zero 2 hr₀.ne')
  have hden2 : (1 + α * (2 * β - 1)) * (xi α β - 2) ≠ 0 :=
    mul_ne_zero hd (sub_ne_zero.mpr hxi)
  refine ⟨?_, fun r hr ↦ ?_⟩
  · rw [deltaLambda_apply, ← div_div _ _ (r₀ ^ 2), lambdaIntProfile_prefactor_eq ha hd hxi,
      neg_eq_zero, div_div, div_eq_iff hden1, zero_mul, heq, sub_self, mul_zero]
  · rw [lambdaIntProfile_eq_scaled ha hd hxi hr₀ hr,
      (div_eq_iff hden2).mpr (by rw [heq, sub_self, mul_zero, zero_mul]),
      zero_mul, zero_mul, sub_zero]

/-- In the finite-VIQ region `ξ < -1`, the vacuum decay exponent satisfies `ξ - 2 < -3`. -/
theorem xi_sub_two_lt_neg_three {α β : ℝ} (hxi : xi α β < -1) : xi α β - 2 < -3 := by linarith

theorem lambdaIntProfile_sub_div_rpow_eq {Λinf r₀ α β r : ℝ} (ha : α + 1 ≠ 0)
    (hd : 1 + α * (2 * β - 1) ≠ 0) (hxi : xi α β ≠ 2) (hr₀ : 0 < r₀) (hr : 0 < r) :
    (lambdaIntProfile Λinf r₀ α β r - Λinf) / r ^ (xi α β - 2) =
      -(α * xi α β * (xi α β - 2 * β) / ((α + 1) * (xi α β - 2))) * r₀ ^ (-xi α β) := by
  rw [lambdaIntProfile_eq_scaled ha hd hxi hr₀ hr, Real.div_rpow hr.le hr₀.le,
    div_eq_mul_inv _ (r₀ ^ _), ← Real.rpow_neg hr₀.le]
  have hrpow : r ^ (xi α β - 2) ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
  have hr₀exp : r₀ ^ (-2 : ℝ) * r₀ ^ (-(xi α β - 2)) = r₀ ^ (-xi α β) := by
    rw [← Real.rpow_add hr₀]
    congr 1
    ring
  have hp := lambdaIntProfile_prefactor_eq ha hd hxi
  calc
    (Λinf - 2 * α * (xi α β - 2 * β) / ((1 + α * (2 * β - 1)) * (xi α β - 2)) *
        r₀ ^ (-2 : ℝ) * (r ^ (xi α β - 2) * r₀ ^ (-(xi α β - 2))) - Λinf) /
        r ^ (xi α β - 2)
        = -(2 * α * (xi α β - 2 * β) / ((1 + α * (2 * β - 1)) * (xi α β - 2))) *
            (r₀ ^ (-2 : ℝ) * r₀ ^ (-(xi α β - 2))) *
            (r ^ (xi α β - 2) / r ^ (xi α β - 2)) := by ring
    _ = -(2 * α * (xi α β - 2 * β) / ((1 + α * (2 * β - 1)) * (xi α β - 2))) *
          r₀ ^ (-xi α β) := by rw [hr₀exp, div_self hrpow, mul_one]
    _ = -(α * xi α β * (xi α β - 2 * β) / ((α + 1) * (xi α β - 2))) * r₀ ^ (-xi α β) := by
          rw [← hp]

/-- Power-law decay ratio limit as `r → ∞`. -/
theorem tendsto_lambdaIntProfile_sub_div_rpow {Λinf r₀ α β : ℝ} (ha : α + 1 ≠ 0)
    (hd : 1 + α * (2 * β - 1) ≠ 0) (hxi : xi α β ≠ 2) (hr₀ : 0 < r₀) :
    Tendsto (fun r : ℝ ↦ (lambdaIntProfile Λinf r₀ α β r - Λinf) / r ^ (xi α β - 2))
      atTop (𝓝 (-(α * xi α β * (xi α β - 2 * β) / ((α + 1) * (xi α β - 2))) *
        r₀ ^ (-xi α β))) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  exact (lambdaIntProfile_sub_div_rpow_eq ha hd hxi hr₀ hr).symm

/-- Asymptotic bound `Λ_int(r) - Λ_∞ = O(r^{ξ - 2})` as `r → ∞`. -/
theorem isBigO_lambdaIntProfile_sub {Λinf r₀ α β : ℝ} (ha : α + 1 ≠ 0)
    (hd : 1 + α * (2 * β - 1) ≠ 0) (hxi : xi α β ≠ 2) (hr₀ : 0 < r₀) :
    (fun r : ℝ ↦ lambdaIntProfile Λinf r₀ α β r - Λinf) =O[atTop]
      (fun r : ℝ ↦ r ^ (xi α β - 2)) := by
  refine Asymptotics.isBigO_of_div_tendsto_nhds ?_ _
    (tendsto_lambdaIntProfile_sub_div_rpow ha hd hxi hr₀)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr h0
  exact absurd h0 (Real.rpow_pos_of_pos hr _).ne'

/-- In the finite-VIQ region `ξ < -1`, `Λ_int(r) - Λ_∞ = O(r^{-3})` as `r → ∞`. -/
theorem isBigO_lambdaIntProfile_sub_rpow_neg_three {Λinf r₀ α β : ℝ} (hxi : xi α β < -1)
    (hr₀ : 0 < r₀) :
    (fun r : ℝ ↦ lambdaIntProfile Λinf r₀ α β r - Λinf) =O[atTop]
      (fun r : ℝ ↦ r ^ (-3 : ℝ)) := by
  have ha : α + 1 ≠ 0 := alpha_add_one_ne_zero_of_xi_ne_zero (by linarith)
  have hd : 1 + α * (2 * β - 1) ≠ 0 := denom_ne_zero_of_xi_ne_zero (by linarith)
  have hxi2 : xi α β ≠ 2 := by linarith
  refine (isBigO_lambdaIntProfile_sub (Λinf := Λinf) ha hd hxi2 hr₀).trans
    (isBigO_iff.mpr ⟨1, ?_⟩)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
  have hpos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hpos _), abs_of_pos (Real.rpow_pos_of_pos hpos _)]
  exact Real.rpow_le_rpow_of_exponent_le hr (by linarith)

/-- `ΔΛ` parameterized explicitly as a function of `(r₀, α, β, ξ)` for asymptotic limits. -/
def deltaLambdaOfXi (r₀ α β ξ : ℝ) : ℝ :=
  -(α * ξ * (ξ - 2 * β) / ((α + 1) * (ξ - 2) * r₀ ^ 2))

theorem deltaLambdaOfXi_def :
    deltaLambdaOfXi =
      fun r₀ α β ξ ↦ -(α * ξ * (ξ - 2 * β) / ((α + 1) * (ξ - 2) * r₀ ^ 2)) := by rfl

@[simp] theorem deltaLambdaOfXi_apply (r₀ α β ξ : ℝ) :
    deltaLambdaOfXi r₀ α β ξ = -(α * ξ * (ξ - 2 * β) / ((α + 1) * (ξ - 2) * r₀ ^ 2)) := by rfl

theorem deltaLambda_eq_deltaLambdaOfXi (r₀ α β : ℝ) :
    deltaLambda r₀ α β = deltaLambdaOfXi r₀ α β (xi α β) := by rfl

private theorem tendsto_xi_sub_two_beta_div_sub_two (β : ℝ) :
    Tendsto (fun ξ : ℝ ↦ (1 - 2 * β * ξ⁻¹) / (1 - 2 * ξ⁻¹)) atBot (𝓝 1) := by
  have hinv : Tendsto (fun ξ : ℝ ↦ ξ⁻¹) atBot (𝓝 0) := tendsto_inv_atBot_zero
  have hnum : Tendsto (fun ξ : ℝ ↦ 1 - 2 * β * ξ⁻¹) atBot (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := 2 * β)).mul hinv)
  have hden : Tendsto (fun ξ : ℝ ↦ 1 - 2 * ξ⁻¹) atBot (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (2 : ℝ))).mul hinv)
  simpa [Pi.div_def] using hnum.div hden one_ne_zero

/-- Strong-flaring limit (`ξ → -∞`): `ΔΛ(ξ) / (-α ξ / ((α + 1) r₀²)) → 1`, independent of `β`. -/
theorem tendsto_deltaLambdaOfXi_div_strongFlaring {r₀ α : ℝ} (β : ℝ) (hα : α ≠ 0)
    (hα1 : α + 1 ≠ 0) (hr₀ : r₀ ≠ 0) :
    Tendsto (fun ξ : ℝ ↦ deltaLambdaOfXi r₀ α β ξ / (-(α * ξ / ((α + 1) * r₀ ^ 2))))
      atBot (𝓝 1) := by
  have hev :
      (fun ξ : ℝ ↦ (1 - 2 * β * ξ⁻¹) / (1 - 2 * ξ⁻¹)) =ᶠ[atBot]
        (fun ξ : ℝ ↦ deltaLambdaOfXi r₀ α β ξ / (-(α * ξ / ((α + 1) * r₀ ^ 2)))) := by
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with ξ hξ
    rw [deltaLambdaOfXi_apply]
    have hξ0 : ξ ≠ 0 := hξ.ne
    have hξ2 : ξ - 2 ≠ 0 := by linarith
    have hden : -(α * ξ / ((α + 1) * r₀ ^ 2)) ≠ 0 :=
      neg_ne_zero.mpr (div_ne_zero (mul_ne_zero hα hξ0) (mul_ne_zero hα1 (pow_ne_zero 2 hr₀)))
    have h1 : 1 - 2 * ξ⁻¹ ≠ 0 := by
      have : 1 - 2 * ξ⁻¹ = (ξ - 2) / ξ := by field_simp
      rw [this]
      exact div_ne_zero hξ2 hξ0
    field_simp
  exact (tendsto_xi_sub_two_beta_div_sub_two β).congr' hev

/-- In the strong-flaring limit (`ξ → -∞`) with `α > 0` and `r₀ ≠ 0`, `ΔΛ(ξ) → +∞`. -/
theorem tendsto_deltaLambdaOfXi_atBot {r₀ α : ℝ} (β : ℝ) (hα : 0 < α) (hr₀ : r₀ ≠ 0) :
    Tendsto (deltaLambdaOfXi r₀ α β) atBot atTop := by
  let c : ℝ := α / ((α + 1) * r₀ ^ 2)
  have hc : 0 < c := div_pos hα (mul_pos (by linarith) (sq_pos_of_ne_zero hr₀))
  have hev :
      (fun ξ : ℝ ↦ c * ((-ξ) * ((1 - 2 * β * ξ⁻¹) / (1 - 2 * ξ⁻¹)))) =ᶠ[atBot]
        deltaLambdaOfXi r₀ α β := by
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with ξ hξ
    rw [deltaLambdaOfXi_apply]
    have hξ0 : ξ ≠ 0 := hξ.ne
    have hξ2 : ξ - 2 ≠ 0 := by linarith
    have h1 : 1 - 2 * ξ⁻¹ ≠ 0 := by
      have : 1 - 2 * ξ⁻¹ = (ξ - 2) / ξ := by field_simp
      rw [this]
      exact div_ne_zero hξ2 hξ0
    dsimp [c]
    field_simp
  have hneg : Tendsto (fun ξ : ℝ ↦ -ξ) atBot atTop := tendsto_neg_atBot_atTop
  have hprod :
      Tendsto (fun ξ : ℝ ↦ (-ξ) * ((1 - 2 * β * ξ⁻¹) / (1 - 2 * ξ⁻¹))) atBot atTop :=
    hneg.atTop_mul_pos zero_lt_one (tendsto_xi_sub_two_beta_div_sub_two β)
  exact (hprod.const_mul_atTop hc).congr' hev

/-- VIQ convergence threshold limit (`ξ → -1`): `ΔΛ(ξ) → α (1 + 2β) / (3 (α + 1) r₀²)`. -/
theorem tendsto_deltaLambdaOfXi_neg_one {r₀ α : ℝ} (β : ℝ) (hα1 : α + 1 ≠ 0) (hr₀ : r₀ ≠ 0) :
    Tendsto (deltaLambdaOfXi r₀ α β) (𝓝 (-1))
      (𝓝 (α * (1 + 2 * β) / (3 * (α + 1) * r₀ ^ 2))) := by
  let c : ℝ := -(α / ((α + 1) * r₀ ^ 2))
  have hform : deltaLambdaOfXi r₀ α β = fun ξ ↦ c * (ξ * (ξ - 2 * β) / (ξ - 2)) := by
    funext ξ; rw [deltaLambdaOfXi_apply]; dsimp [c]; field_simp
  rw [hform]
  have hrat : Tendsto (fun ξ : ℝ ↦ ξ * (ξ - 2 * β) / (ξ - 2)) (𝓝 (-1))
      (𝓝 ((-1) * (-1 - 2 * β) / (-1 - 2))) :=
    ((tendsto_id.mul (tendsto_id.sub tendsto_const_nhds)).div
      (tendsto_id.sub tendsto_const_nhds) (by norm_num))
  have hlim := (tendsto_const_nhds (x := c)).mul hrat
  have hval : c * ((-1) * (-1 - 2 * β) / (-1 - 2)) = α * (1 + 2 * β) / (3 * (α + 1) * r₀ ^ 2) := by
    dsimp [c]; field_simp; ring
  rwa [hval] at hlim

end Papers.arxiv_2607_19657
