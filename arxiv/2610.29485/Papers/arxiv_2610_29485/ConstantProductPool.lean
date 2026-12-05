module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dennis N. Páez-Chala, Alfred Peris,
   "Frequency Structure of AMM Liquidity Pools: A Multiresolution Analysis of Regime
   Transitions", arXiv:2610.29485, https://arxiv.org/abs/2610.29485. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_29485.CausalWavelets

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Constant-Product AMM Pool, Return-to-Risk Indicator $m$, and Forward Performance (Section 5)

Formalization under standard Lean axioms of Section 5 of Dennis N. Páez-Chala and Alfred Peris,
*"Frequency Structure of AMM Liquidity Pools: A Multiresolution Analysis of Regime Transitions"*
(`arXiv:2610.29485`):

1. **Constant-Product AMM Pool and Swap Equations (Section 5.1)**: Uniswap V2-type constant-product
   pool state `ConstantProductPool` with positive reserves `reserveX > 0`, `reserveY > 0` and LP
   fee `lpFee ∈ [0, 1)`, invariant `k_t = x_t y_t`, spot price `P_t = y_t / x_t`, TVL in asset `y`
   (`tvlInY = 2 y_t`), fee-free swap relation `IsFeeFreeSwap` and closed-form output
   `feeFreeOutput`, post-swap price impact `P_{t+1} = P_t (x_t / (x_t + Δx))^2 < P_t`, the
   `1%` swap example (`10000 / 10201 ≈ 0.9803`), protocol fee income `intervalFee`, and strict
   invariant growth `k_{t+1} > k_t` (`swapWithFeeInvariant_gt`).
2. **Fee Yield, Realised Variance, and Indicator $m$ (Section 5.2)**: daily fee yield
   `dailyFeeYield` (`P_s(d) = Fee(d) / TVL_d`), intraday realised variance `realisedVariance`
   (`RV_d^2 = ∑_{t ∈ d} r_t^2`), return-to-risk indicator `mIndicator` (`m(d) = P_s(d) / RV_d^2`),
   exact causal *à trous* reconstruction (`mIndicator_atrous_reconstruction`), and second-order
   arbitrage coverage equivalence `P_s(d) ≥ RV_d^2 / 8 ↔ m(d) ≥ 1 / 8`
   (`arbitrageCoverage_iff_mIndicator_ge`).
3. **Forward Return-to-Risk Performance $m_f$ (Section 5.3.2)**: `forwardReturnToRisk`
   ($m_f(d, k)$), risk-weighted daily average representation
   (`forwardReturnToRisk_eq_riskWeighted_avg`), and convex-combination bounds.

## Main declarations

- `Papers.arxiv_2610_29485.ConstantProductPool`,
  `Papers.arxiv_2610_29485.ConstantProductPool.invariant`,
  `Papers.arxiv_2610_29485.ConstantProductPool.spotPrice`,
  `Papers.arxiv_2610_29485.ConstantProductPool.tvlInY`,
  `Papers.arxiv_2610_29485.IsFeeFreeSwap`, `Papers.arxiv_2610_29485.feeFreeOutput`,
  `Papers.arxiv_2610_29485.feeFreeSwapPool`, `Papers.arxiv_2610_29485.intervalFee`,
  `Papers.arxiv_2610_29485.swapWithFeeInvariant_gt`.
- `Papers.arxiv_2610_29485.dailyFeeYield`, `Papers.arxiv_2610_29485.realisedVariance`,
  `Papers.arxiv_2610_29485.mIndicator`,
  `Papers.arxiv_2610_29485.mIndicator_atrous_reconstruction`,
  `Papers.arxiv_2610_29485.lvrArbitrageCost`,
  `Papers.arxiv_2610_29485.arbitrageCoverage_iff_mIndicator_ge`,
  `Papers.arxiv_2610_29485.operationalThreshold_implies_arbitrageCoverage`,
  `Papers.arxiv_2610_29485.forwardReturnToRisk`,
  `Papers.arxiv_2610_29485.forwardReturnToRisk_eq_riskWeighted_avg`.

## Source correspondence

From `AMM_MRA.tex`:
- Section 5.1: `ConstantProductPool`,
  `ConstantProductPool.invariant`, `ConstantProductPool.spotPrice`, `ConstantProductPool.tvlInY`,
  `IsFeeFreeSwap`, `feeFreeOutput`, `feeFreeSwapPool`, `intervalFee`, `swapWithFeeInvariant_gt`.
- Section 5.2: `dailyFeeYield`, `realisedVariance`, `mIndicator`,
  `mIndicator_atrous_reconstruction`, `lvrArbitrageCost`, `arbitrageCoverage_iff_mIndicator_ge`,
  `operationalThreshold_implies_arbitrageCoverage`.
- Section 5.3.2: `forwardReturnToRisk`, `forwardReturnToRisk_eq_riskWeighted_avg`,
  `le_forwardReturnToRisk_of_forall_le`, `forwardReturnToRisk_le_of_forall_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_29485

/-! ### 1. Constant-Product AMM Pool and Swap Equations (Section 5.1) -/

section ConstantProductSwap

/-- State of a Uniswap V2-type constant-product liquidity pool with positive asset reserves
`reserveX > 0`, `reserveY > 0` and liquidity provider fee rate `lpFee ∈ [0, 1)`. -/
@[ext]
structure ConstantProductPool where
  /-- Reserve `x_t > 0` of asset `x`. -/
  reserveX : ℝ
  /-- Reserve `y_t > 0` of asset `y`. -/
  reserveY : ℝ
  /-- Strict positivity of asset `x` reserve. -/
  reserveX_pos : 0 < reserveX
  /-- Strict positivity of asset `y` reserve. -/
  reserveY_pos : 0 < reserveY
  /-- Dimensionless liquidity provider fee fraction `fee ∈ [0, 1)`. -/
  lpFee : ℝ
  /-- Nonnegativity of the liquidity provider fee fraction. -/
  lpFee_nonneg : 0 ≤ lpFee
  /-- Strict upper bound `fee < 1` on the liquidity provider fee fraction. -/
  lpFee_lt_one : lpFee < 1

/-- Constant-product pool invariant `k_t = x_t y_t`. -/
def ConstantProductPool.invariant (p : ConstantProductPool) : ℝ :=
  p.reserveX * p.reserveY

/-- Definitional unfolding of `ConstantProductPool.invariant`. -/
theorem ConstantProductPool.invariant_def (p : ConstantProductPool) :
    p.invariant = p.reserveX * p.reserveY := by rfl

/-- Strict positivity of `ConstantProductPool.invariant`. -/
theorem ConstantProductPool.invariant_pos (p : ConstantProductPool) :
    0 < p.invariant :=
  mul_pos p.reserveX_pos p.reserveY_pos

/-- Spot price `P_t = y_t / x_t` of asset `x` expressed in units of asset `y`. -/
noncomputable def ConstantProductPool.spotPrice (p : ConstantProductPool) : ℝ :=
  p.reserveY / p.reserveX

/-- Definitional unfolding of `ConstantProductPool.spotPrice`. -/
theorem ConstantProductPool.spotPrice_def (p : ConstantProductPool) :
    p.spotPrice = p.reserveY / p.reserveX := by rfl

/-- Strict positivity of `ConstantProductPool.spotPrice`. -/
theorem ConstantProductPool.spotPrice_pos (p : ConstantProductPool) :
    0 < p.spotPrice :=
  div_pos p.reserveY_pos p.reserveX_pos

/-- Identity `k_t = x_t^2 P_t` relating invariant, reserve `x_t`, and spot price `P_t`. -/
theorem ConstantProductPool.invariant_eq_sq_mul_spotPrice (p : ConstantProductPool) :
    p.invariant = p.reserveX ^ 2 * p.spotPrice := by
  rw [ConstantProductPool.invariant_def, ConstantProductPool.spotPrice_def]
  have hx : p.reserveX ≠ 0 := p.reserveX_pos.ne'
  field_simp

/-- Total deposited capital (TVL) of pool `p` denominated in units of numeraire asset `y`:
`TVL_t = x_t P_t + y_t`. -/
noncomputable def ConstantProductPool.tvlInY (p : ConstantProductPool) : ℝ :=
  p.reserveX * p.spotPrice + p.reserveY

/-- Definitional unfolding of `ConstantProductPool.tvlInY`. -/
theorem ConstantProductPool.tvlInY_def (p : ConstantProductPool) :
    p.tvlInY = p.reserveX * p.spotPrice + p.reserveY := by rfl

/-- Equal-value reserve balance identity in numeraire `y`: `TVL_t = 2 y_t`. -/
theorem ConstantProductPool.tvlInY_eq_two_mul_reserveY (p : ConstantProductPool) :
    p.tvlInY = 2 * p.reserveY := by
  rw [ConstantProductPool.tvlInY_def, ConstantProductPool.spotPrice_def,
    mul_div_cancel₀ _ p.reserveX_pos.ne']
  ring

/-- Strict positivity of `ConstantProductPool.tvlInY`. -/
theorem ConstantProductPool.tvlInY_pos (p : ConstantProductPool) :
    0 < p.tvlInY := by
  rw [ConstantProductPool.tvlInY_eq_two_mul_reserveY]
  exact mul_pos (by norm_num) p.reserveY_pos

/-- Fee-free constant-product swap relation `(x_t + dx) * (y_t - dy) = k_t`. -/
def IsFeeFreeSwap (p : ConstantProductPool) (dx dy : ℝ) : Prop :=
  (p.reserveX + dx) * (p.reserveY - dy) = p.invariant

/-- Definitional unfolding of `IsFeeFreeSwap`. -/
theorem isFeeFreeSwap_def (p : ConstantProductPool) (dx dy : ℝ) :
    IsFeeFreeSwap p dx dy = ((p.reserveX + dx) * (p.reserveY - dy) = p.invariant) := by rfl

/-- Characterization of `IsFeeFreeSwap`. -/
theorem isFeeFreeSwap_iff (p : ConstantProductPool) (dx dy : ℝ) :
    IsFeeFreeSwap p dx dy ↔ (p.reserveX + dx) * (p.reserveY - dy) = p.invariant :=
  Iff.rfl

/-- Fee-free output amount `Δy = y_t Δx / (x_t + Δx)` obtained when swapping
`dx` units of asset `x` into pool `p`. -/
noncomputable def feeFreeOutput (p : ConstantProductPool) (dx : ℝ) : ℝ :=
  p.reserveY * dx / (p.reserveX + dx)

/-- Definitional unfolding of `feeFreeOutput`. -/
theorem feeFreeOutput_def (p : ConstantProductPool) (dx : ℝ) :
    feeFreeOutput p dx = p.reserveY * dx / (p.reserveX + dx) := by rfl

/-- Zero input yields zero fee-free output. -/
@[simp]
theorem feeFreeOutput_zero (p : ConstantProductPool) :
    feeFreeOutput p 0 = 0 := by
  simp [feeFreeOutput_def]

/-- Difference identity `Δy = y_t - x_t y_t / (x_t + Δx)` for `0 ≤ dx`. -/
theorem feeFreeOutput_eq_sub (p : ConstantProductPool) {dx : ℝ} (hdx : 0 ≤ dx) :
    feeFreeOutput p dx = p.reserveY - p.invariant / (p.reserveX + dx) := by
  rw [feeFreeOutput_def, ConstantProductPool.invariant_def]
  have hden : p.reserveX + dx ≠ 0 := (add_pos_of_pos_of_nonneg p.reserveX_pos hdx).ne'
  field_simp
  ring

/-- Equivalence `IsFeeFreeSwap p dx dy ↔ dy = feeFreeOutput p dx` for `0 ≤ dx`. -/
theorem isFeeFreeSwap_iff_eq_feeFreeOutput (p : ConstantProductPool) {dx : ℝ}
    (hdx : 0 ≤ dx) (dy : ℝ) :
    IsFeeFreeSwap p dx dy ↔ dy = feeFreeOutput p dx := by
  rw [isFeeFreeSwap_iff, feeFreeOutput_def, ConstantProductPool.invariant_def]
  have hden : 0 < p.reserveX + dx := add_pos_of_pos_of_nonneg p.reserveX_pos hdx
  have hden_ne : p.reserveX + dx ≠ 0 := hden.ne'
  constructor
  · intro h
    have hsub : p.reserveY - dy = p.reserveX * p.reserveY / (p.reserveX + dx) :=
      eq_div_of_mul_eq hden_ne (by linarith)
    calc
      dy = p.reserveY - (p.reserveY - dy) := by ring
      _ = p.reserveY - p.reserveX * p.reserveY / (p.reserveX + dx) := by rw [hsub]
      _ = p.reserveY * dx / (p.reserveX + dx) := by field_simp; ring
  · rintro rfl
    field_simp
    ring

/-- Strictly positive input `0 < dx` produces strictly positive fee-free output. -/
theorem feeFreeOutput_pos (p : ConstantProductPool) {dx : ℝ} (hdx : 0 < dx) :
    0 < feeFreeOutput p dx :=
  div_pos (mul_pos p.reserveY_pos hdx) (add_pos p.reserveX_pos hdx)

/-- Fee-free output `feeFreeOutput p dx` is strictly bounded above by `p.reserveY` for
`0 ≤ dx`. -/
theorem feeFreeOutput_lt_reserveY (p : ConstantProductPool) {dx : ℝ} (hdx : 0 ≤ dx) :
    feeFreeOutput p dx < p.reserveY := by
  rw [feeFreeOutput_eq_sub p hdx, sub_lt_self_iff]
  exact div_pos p.invariant_pos (add_pos_of_pos_of_nonneg p.reserveX_pos hdx)

/-- Post-trade pool state after a fee-free swap of `dx ≥ 0` units of asset `x` into `p`. -/
noncomputable def feeFreeSwapPool (p : ConstantProductPool) (dx : ℝ) (hdx : 0 ≤ dx) :
    ConstantProductPool where
  reserveX := p.reserveX + dx
  reserveY := p.reserveY - feeFreeOutput p dx
  reserveX_pos := add_pos_of_pos_of_nonneg p.reserveX_pos hdx
  reserveY_pos := sub_pos.mpr (feeFreeOutput_lt_reserveY p hdx)
  lpFee := p.lpFee
  lpFee_nonneg := p.lpFee_nonneg
  lpFee_lt_one := p.lpFee_lt_one

/-- Reserve `x` after a fee-free swap of `dx`. -/
@[simp]
theorem feeFreeSwapPool_reserveX (p : ConstantProductPool) (dx : ℝ) (hdx : 0 ≤ dx) :
    (feeFreeSwapPool p dx hdx).reserveX = p.reserveX + dx := by rfl

/-- Reserve `y` after a fee-free swap of `dx`. -/
@[simp]
theorem feeFreeSwapPool_reserveY (p : ConstantProductPool) (dx : ℝ) (hdx : 0 ≤ dx) :
    (feeFreeSwapPool p dx hdx).reserveY = p.reserveY - feeFreeOutput p dx := by rfl

/-- Fee rate after a fee-free swap of `dx`. -/
@[simp]
theorem feeFreeSwapPool_lpFee (p : ConstantProductPool) (dx : ℝ) (hdx : 0 ≤ dx) :
    (feeFreeSwapPool p dx hdx).lpFee = p.lpFee := by rfl

/-- A fee-free swap of `0` leaves the pool state unchanged. -/
@[simp]
theorem feeFreeSwapPool_zero (p : ConstantProductPool) :
    feeFreeSwapPool p 0 (le_refl 0) = p := by
  ext <;> simp

/-- Conservation of the constant-product invariant under a fee-free swap. -/
theorem feeFreeSwapPool_invariant (p : ConstantProductPool) (dx : ℝ) (hdx : 0 ≤ dx) :
    (feeFreeSwapPool p dx hdx).invariant = p.invariant := by
  rw [ConstantProductPool.invariant_def, feeFreeSwapPool_reserveX, feeFreeSwapPool_reserveY]
  exact (isFeeFreeSwap_iff_eq_feeFreeOutput p hdx (feeFreeOutput p dx)).mpr rfl

/-- Post-swap spot price formula `P_{t+1} = P_t (x_t / (x_t + Δx))^2`. -/
theorem feeFreeSwapPool_spotPrice (p : ConstantProductPool) (dx : ℝ) (hdx : 0 ≤ dx) :
    (feeFreeSwapPool p dx hdx).spotPrice =
      p.spotPrice * (p.reserveX / (p.reserveX + dx)) ^ 2 := by
  rw [ConstantProductPool.spotPrice_def, ConstantProductPool.spotPrice_def,
    feeFreeSwapPool_reserveX, feeFreeSwapPool_reserveY, feeFreeOutput_def]
  have hx : p.reserveX ≠ 0 := p.reserveX_pos.ne'
  have hden : p.reserveX + dx ≠ 0 := (add_pos_of_pos_of_nonneg p.reserveX_pos hdx).ne'
  field_simp
  ring

/-- Buying asset `y` with `0 < dx` units of asset `x` strictly lowers the spot price of `x`. -/
theorem feeFreeSwapPool_spotPrice_lt (p : ConstantProductPool) {dx : ℝ} (hdx : 0 < dx) :
    (feeFreeSwapPool p dx hdx.le).spotPrice < p.spotPrice := by
  rw [feeFreeSwapPool_spotPrice]
  have hden : 0 < p.reserveX + dx := add_pos p.reserveX_pos hdx
  have hratio_pos : 0 < p.reserveX / (p.reserveX + dx) := div_pos p.reserveX_pos hden
  have hratio_lt : p.reserveX / (p.reserveX + dx) < 1 :=
    (div_lt_one hden).mpr (lt_add_of_pos_right p.reserveX hdx)
  have hsq_lt : (p.reserveX / (p.reserveX + dx)) ^ 2 < 1 := by
    nlinarith
  calc
    p.spotPrice * (p.reserveX / (p.reserveX + dx)) ^ 2 < p.spotPrice * 1 :=
      mul_lt_mul_of_pos_left hsq_lt p.spotPrice_pos
    _ = p.spotPrice := mul_one _

/-- Worked `1%` swap price-impact identity: when `Δx = 0.01 x_t`,
`P_{t+1} = (10000 / 10201) P_t`. -/
theorem feeFreeSwapPool_onePercent_example (p : ConstantProductPool) {dx : ℝ}
    (hdx : dx = p.reserveX / 100) :
    (feeFreeSwapPool p dx
      (by rw [hdx]; exact div_nonneg p.reserveX_pos.le (by norm_num))).spotPrice =
      (10000 / 10201 : ℝ) * p.spotPrice := by
  rw [feeFreeSwapPool_spotPrice]
  have hx : p.reserveX ≠ 0 := p.reserveX_pos.ne'
  rw [hdx]
  field_simp
  ring

/-- Accuracy bound for the `0.9803` decimal approximation in the `1%` swap example
(`|10000/10201 - 0.9803| < 10⁻⁴`). -/
theorem feeFreeSwapPool_onePercent_approx :
    |(10000 / 10201 : ℝ) - 9803 / 10000| < 1 / 10000 := by
  norm_num

/-- Liquidity provider fees accumulated during an interval:
`Fee(t) = fee * V_t`. -/
def intervalFee (feeRate volume : ℝ) : ℝ :=
  feeRate * volume

/-- Definitional unfolding of `intervalFee`. -/
theorem intervalFee_def (feeRate volume : ℝ) :
    intervalFee feeRate volume = feeRate * volume := by rfl

/-- Zero fee rate yields zero accumulated fee. -/
@[simp]
theorem intervalFee_zero_left (volume : ℝ) :
    intervalFee 0 volume = 0 := by
  simp [intervalFee_def]

/-- Zero traded volume yields zero accumulated fee. -/
@[simp]
theorem intervalFee_zero_right (feeRate : ℝ) :
    intervalFee feeRate 0 = 0 := by
  simp [intervalFee_def]

/-- Nonnegativity of `intervalFee` when `0 ≤ feeRate` and `0 ≤ volume`. -/
theorem intervalFee_nonneg {feeRate volume : ℝ} (hf : 0 ≤ feeRate) (hv : 0 ≤ volume) :
    0 ≤ intervalFee feeRate volume :=
  mul_nonneg hf hv

/-- Strict invariant growth under fee-bearing swaps: if `(x_t + (1 - γ) Δx)(y_t - Δy) = k_t`
for `0 < Δx` and total pool fee fraction `γ ∈ (0, 1)`, then the post-trade invariant
`(x_t + Δx)(y_t - Δy)` strictly exceeds `k_t`. -/
theorem swapWithFeeInvariant_gt (p : ConstantProductPool) {dx dy γ : ℝ}
    (hdx : 0 < dx) (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (hswap : (p.reserveX + (1 - γ) * dx) * (p.reserveY - dy) = p.invariant) :
    p.invariant < (p.reserveX + dx) * (p.reserveY - dy) := by
  rcases hγ with ⟨hγ0, hγ1⟩
  have heff_pos : 0 < p.reserveX + (1 - γ) * dx :=
    add_pos_of_pos_of_nonneg p.reserveX_pos (mul_nonneg (sub_nonneg.mpr hγ1.le) hdx.le)
  have hy_pos : 0 < p.reserveY - dy := by
    by_contra hy_le
    push Not at hy_le
    have hprod_le : (p.reserveX + (1 - γ) * dx) * (p.reserveY - dy) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos heff_pos.le hy_le
    linarith [p.invariant_pos]
  have hx_lt : p.reserveX + (1 - γ) * dx < p.reserveX + dx := by
    nlinarith
  calc
    p.invariant = (p.reserveX + (1 - γ) * dx) * (p.reserveY - dy) := hswap.symm
    _ < (p.reserveX + dx) * (p.reserveY - dy) :=
      mul_lt_mul_of_pos_right hx_lt hy_pos

end ConstantProductSwap

/-! ### 2. Fee Yield, Realised Variance, Indicator $m$, and Forward Performance (Section 5.2–5.3)
-/

section IndicatorM

/-- Daily liquidity provider fee yield per unit of deposited capital:
`P_s(d) = Fee(d) / TVL_d`. -/
noncomputable def dailyFeeYield (feeRate volume tvl : ℝ) : ℝ :=
  intervalFee feeRate volume / tvl

/-- Definitional unfolding of `dailyFeeYield`. -/
theorem dailyFeeYield_def (feeRate volume tvl : ℝ) :
    dailyFeeYield feeRate volume tvl = intervalFee feeRate volume / tvl := by rfl

/-- Zero fee rate yields zero daily fee yield. -/
@[simp]
theorem dailyFeeYield_zero_fee (volume tvl : ℝ) :
    dailyFeeYield 0 volume tvl = 0 := by
  simp [dailyFeeYield_def]

/-- Zero traded volume yields zero daily fee yield. -/
@[simp]
theorem dailyFeeYield_zero_volume (feeRate tvl : ℝ) :
    dailyFeeYield feeRate 0 tvl = 0 := by
  simp [dailyFeeYield_def]

/-- Zero TVL yields zero daily fee yield by division totalization. -/
@[simp]
theorem dailyFeeYield_zero_tvl (feeRate volume : ℝ) :
    dailyFeeYield feeRate volume 0 = 0 := by
  simp [dailyFeeYield_def]

/-- Operational turnover factorization `P_s(d) = fee * (V_d / TVL_d)`. -/
theorem dailyFeeYield_eq_mul_div (feeRate volume tvl : ℝ) :
    dailyFeeYield feeRate volume tvl = feeRate * (volume / tvl) := by
  rw [dailyFeeYield_def, intervalFee_def, mul_div_assoc]

/-- Nonnegativity of `dailyFeeYield` when `0 ≤ feeRate`, `0 ≤ volume`, and `0 ≤ tvl`. -/
theorem dailyFeeYield_nonneg {feeRate volume tvl : ℝ}
    (hf : 0 ≤ feeRate) (hv : 0 ≤ volume) (ht : 0 ≤ tvl) :
    0 ≤ dailyFeeYield feeRate volume tvl :=
  div_nonneg (intervalFee_nonneg hf hv) ht

/-- Strict positivity of `dailyFeeYield` when `0 < feeRate`, `0 < volume`, and `0 < tvl`. -/
theorem dailyFeeYield_pos {feeRate volume tvl : ℝ}
    (hf : 0 < feeRate) (hv : 0 < volume) (ht : 0 < tvl) :
    0 < dailyFeeYield feeRate volume tvl :=
  div_pos (mul_pos hf hv) ht

/-- Daily realised variance `RV_d^2 = ∑_{t ∈ d} r_t^2` computed from intraday log returns
`r` over the intraday slot index set `slots`. -/
def realisedVariance (r : ℕ → ℝ) (slots : Finset ℕ) : ℝ :=
  ∑ t ∈ slots, r t ^ 2

/-- Definitional unfolding of `realisedVariance`. -/
theorem realisedVariance_def (r : ℕ → ℝ) (slots : Finset ℕ) :
    realisedVariance r slots = ∑ t ∈ slots, r t ^ 2 := by rfl

/-- Realised variance over an empty set of intraday slots is `0`. -/
@[simp]
theorem realisedVariance_empty (r : ℕ → ℝ) :
    realisedVariance r ∅ = 0 := by
  simp [realisedVariance_def]

/-- Realised variance over a single intraday slot `{t}` equals `r t ^ 2`. -/
@[simp]
theorem realisedVariance_singleton (r : ℕ → ℝ) (t : ℕ) :
    realisedVariance r {t} = r t ^ 2 := by
  simp [realisedVariance_def]

/-- Nonnegativity of `realisedVariance`. -/
theorem realisedVariance_nonneg (r : ℕ → ℝ) (slots : Finset ℕ) :
    0 ≤ realisedVariance r slots :=
  Finset.sum_nonneg fun t _ ↦ sq_nonneg (r t)

/-- Additivity of `realisedVariance` over disjoint intraday slot sets. -/
theorem realisedVariance_union_disjoint (r : ℕ → ℝ) {s₁ s₂ : Finset ℕ} (h : Disjoint s₁ s₂) :
    realisedVariance r (s₁ ∪ s₂) = realisedVariance r s₁ + realisedVariance r s₂ := by
  rw [realisedVariance_def, realisedVariance_def, realisedVariance_def, Finset.sum_union h]

/-- Pool return-to-risk indicator `m(d) = P_s(d) / RV_d^2`. -/
noncomputable def mIndicator (ps rvSq : ℝ) : ℝ :=
  ps / rvSq

/-- Definitional unfolding of `mIndicator`. -/
theorem mIndicator_def (ps rvSq : ℝ) :
    mIndicator ps rvSq = ps / rvSq := by rfl

/-- Zero fee yield gives `mIndicator 0 rvSq = 0`. -/
@[simp]
theorem mIndicator_zero_left (rvSq : ℝ) :
    mIndicator 0 rvSq = 0 := by
  simp [mIndicator_def]

/-- Zero realised variance gives `mIndicator ps 0 = 0` by division totalization. -/
@[simp]
theorem mIndicator_zero_right (ps : ℝ) :
    mIndicator ps 0 = 0 := by
  simp [mIndicator_def]

/-- Nonnegativity of `mIndicator` when `0 ≤ ps` and `0 ≤ rvSq`. -/
theorem mIndicator_nonneg {ps rvSq : ℝ} (hps : 0 ≤ ps) (hrv : 0 ≤ rvSq) :
    0 ≤ mIndicator ps rvSq :=
  div_nonneg hps hrv

/-- Strict positivity of `mIndicator` when `0 < ps` and `0 < rvSq`. -/
theorem mIndicator_pos {ps rvSq : ℝ} (hps : 0 < ps) (hrv : 0 < rvSq) :
    0 < mIndicator ps rvSq :=
  div_pos hps hrv

/-- Operational identity relating `mIndicator` to capital turnover divided by realised variance:
`m(d) = fee * ((V_d / TVL_d) / RV_d^2)`. -/
theorem mIndicator_eq_turnover_div_rv (feeRate volume tvl rvSq : ℝ) :
    mIndicator (dailyFeeYield feeRate volume tvl) rvSq =
      feeRate * ((volume / tvl) / rvSq) := by
  rw [mIndicator_def, dailyFeeYield_eq_mul_div, mul_div_assoc]

/-- Exact causal Haar *à trous* reconstruction of a daily `mIndicator` sequence `mSeq` at depth
`J ≥ 1` and day `d ≥ 2 ^ J`:
`m(d) = A_J(d) + ∑_{j=1}^J D_j(d)`. -/
theorem mIndicator_atrous_reconstruction (mSeq : ℕ → ℝ) {J d : ℕ}
    (hJ : 1 ≤ J) (hd : 2 ^ J ≤ d) :
    mSeq d = atrousApprox mSeq J d + ∑ j ∈ Finset.Icc 1 J, atrousDetail mSeq j d :=
  atrous_exact_reconstruction mSeq J d hJ hd

/-- Second-order arbitrage loss per unit of pool value (`RV_d^2 / 8`, Section 5.1.1 and 5.2). -/
noncomputable def lvrArbitrageCost (rvSq : ℝ) : ℝ :=
  rvSq / 8

/-- Definitional unfolding of `lvrArbitrageCost`. -/
theorem lvrArbitrageCost_def (rvSq : ℝ) :
    lvrArbitrageCost rvSq = rvSq / 8 := by rfl

/-- Nonnegativity of `lvrArbitrageCost` when `0 ≤ rvSq`. -/
theorem lvrArbitrageCost_nonneg {rvSq : ℝ} (hrv : 0 ≤ rvSq) :
    0 ≤ lvrArbitrageCost rvSq :=
  div_nonneg hrv (by norm_num)

/-- Arbitrage cost coverage equivalence for `0 < rvSq`:
`P_s(d) ≥ RV_d^2 / 8 ↔ m(d) ≥ 1 / 8`. -/
theorem arbitrageCoverage_iff_mIndicator_ge {ps rvSq : ℝ} (hrv : 0 < rvSq) :
    lvrArbitrageCost rvSq ≤ ps ↔ (1 / 8 : ℝ) ≤ mIndicator ps rvSq := by
  rw [lvrArbitrageCost_def, mIndicator_def, le_div_iff₀ hrv]
  ring_nf

/-- Exceeding the operational threshold `m > 0.4` (`2 / 5`) strictly implies second-order
arbitrage coverage `m > 1 / 8` and `P_s > RV^2 / 8`. -/
theorem operationalThreshold_implies_arbitrageCoverage {ps rvSq : ℝ} (hrv : 0 < rvSq)
    (hm : (2 / 5 : ℝ) < mIndicator ps rvSq) :
    (1 / 8 : ℝ) < mIndicator ps rvSq ∧ lvrArbitrageCost rvSq < ps := by
  have hm_gt : (1 / 8 : ℝ) < mIndicator ps rvSq := by linarith
  refine ⟨hm_gt, ?_⟩
  rw [mIndicator_def, lt_div_iff₀ hrv] at hm_gt
  rw [lvrArbitrageCost_def]
  linarith

/-- Forward `k`-day return-to-risk ratio
`m_f(d, k) = (∑_{u = d + 1}^{d + k} P_s(u)) / (∑_{u = d + 1}^{d + k} RV_u^2)`. -/
noncomputable def forwardReturnToRisk (ps rvSq : ℕ → ℝ) (d k : ℕ) : ℝ :=
  (∑ u ∈ Finset.Icc (d + 1) (d + k), ps u) /
    (∑ u ∈ Finset.Icc (d + 1) (d + k), rvSq u)

/-- Definitional unfolding of `forwardReturnToRisk`. -/
theorem forwardReturnToRisk_def (ps rvSq : ℕ → ℝ) (d k : ℕ) :
    forwardReturnToRisk ps rvSq d k =
      (∑ u ∈ Finset.Icc (d + 1) (d + k), ps u) /
        (∑ u ∈ Finset.Icc (d + 1) (d + k), rvSq u) := by rfl

/-- Over a zero-day horizon `k = 0`, `forwardReturnToRisk ps rvSq d 0 = 0`. -/
@[simp]
theorem forwardReturnToRisk_zero (ps rvSq : ℕ → ℝ) (d : ℕ) :
    forwardReturnToRisk ps rvSq d 0 = 0 := by
  simp [forwardReturnToRisk_def]

private lemma sum_rvSq_pos {rvSq : ℕ → ℝ} {d k : ℕ} (hk : 1 ≤ k)
    (hrv : ∀ u ∈ Finset.Icc (d + 1) (d + k), 0 < rvSq u) :
    0 < ∑ u ∈ Finset.Icc (d + 1) (d + k), rvSq u := by
  have hmem : d + 1 ∈ Finset.Icc (d + 1) (d + k) := Finset.mem_Icc.mpr ⟨le_refl _, by omega⟩
  have hle : rvSq (d + 1) ≤ ∑ u ∈ Finset.Icc (d + 1) (d + k), rvSq u :=
    Finset.single_le_sum (fun u hu ↦ (hrv u hu).le) hmem
  exact lt_of_lt_of_le (hrv (d + 1) hmem) hle

private lemma sum_mIndicator_mul_rvSq_eq (ps rvSq : ℕ → ℝ) (d k : ℕ)
    (hrv : ∀ u ∈ Finset.Icc (d + 1) (d + k), 0 < rvSq u) :
    ∑ u ∈ Finset.Icc (d + 1) (d + k), mIndicator (ps u) (rvSq u) * rvSq u =
      ∑ u ∈ Finset.Icc (d + 1) (d + k), ps u := by
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  rw [mIndicator_def, div_mul_cancel₀ _ (hrv u hu).ne']

/-- Risk-weighted average representation of forward performance whenever `0 < rvSq u` on
`Finset.Icc (d + 1) (d + k)`: `forwardReturnToRisk ps rvSq d k` equals the risk-weighted
average of daily `mIndicator` values. -/
theorem forwardReturnToRisk_eq_riskWeighted_avg (ps rvSq : ℕ → ℝ) (d k : ℕ)
    (hrv : ∀ u ∈ Finset.Icc (d + 1) (d + k), 0 < rvSq u) :
    forwardReturnToRisk ps rvSq d k =
      (∑ u ∈ Finset.Icc (d + 1) (d + k), mIndicator (ps u) (rvSq u) * rvSq u) /
        (∑ u ∈ Finset.Icc (d + 1) (d + k), rvSq u) := by
  rw [forwardReturnToRisk_def, sum_mIndicator_mul_rvSq_eq ps rvSq d k hrv]

/-- Convex-combination lower bound on `forwardReturnToRisk`: if `c ≤ mIndicator (ps u) (rvSq u)`
for all `u ∈ Finset.Icc (d + 1) (d + k)` with `1 ≤ k` and positive daily realised variances,
then `c ≤ forwardReturnToRisk ps rvSq d k`. -/
theorem le_forwardReturnToRisk_of_forall_le (ps rvSq : ℕ → ℝ) {c : ℝ} {d k : ℕ} (hk : 1 ≤ k)
    (hrv : ∀ u ∈ Finset.Icc (d + 1) (d + k), 0 < rvSq u)
    (hc : ∀ u ∈ Finset.Icc (d + 1) (d + k), c ≤ mIndicator (ps u) (rvSq u)) :
    c ≤ forwardReturnToRisk ps rvSq d k := by
  rw [forwardReturnToRisk_eq_riskWeighted_avg ps rvSq d k hrv,
    le_div_iff₀ (sum_rvSq_pos hk hrv), Finset.mul_sum]
  exact Finset.sum_le_sum fun u hu ↦ mul_le_mul_of_nonneg_right (hc u hu) (hrv u hu).le

/-- Convex-combination upper bound on `forwardReturnToRisk`: if `mIndicator (ps u) (rvSq u) ≤ c`
for all `u ∈ Finset.Icc (d + 1) (d + k)` with `1 ≤ k` and positive daily realised variances,
then `forwardReturnToRisk ps rvSq d k ≤ c`. -/
theorem forwardReturnToRisk_le_of_forall_le (ps rvSq : ℕ → ℝ) {c : ℝ} {d k : ℕ} (hk : 1 ≤ k)
    (hrv : ∀ u ∈ Finset.Icc (d + 1) (d + k), 0 < rvSq u)
    (hc : ∀ u ∈ Finset.Icc (d + 1) (d + k), mIndicator (ps u) (rvSq u) ≤ c) :
    forwardReturnToRisk ps rvSq d k ≤ c := by
  rw [forwardReturnToRisk_eq_riskWeighted_avg ps rvSq d k hrv,
    div_le_iff₀ (sum_rvSq_pos hk hrv), Finset.mul_sum]
  exact Finset.sum_le_sum fun u hu ↦ mul_le_mul_of_nonneg_right (hc u hu) (hrv u hu).le

end IndicatorM

end Papers.arxiv_2610_29485
