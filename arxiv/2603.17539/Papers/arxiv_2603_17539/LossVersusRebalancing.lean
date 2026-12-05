module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Agustín Muñoz González,
   "Complex Markets and Mean Field Games: Beyond Basic Models", arXiv:2603.17539 (v1),
   https://arxiv.org/abs/2603.17539. Original paper copyright (c) 2026 Agustín Muñoz González,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical definitions, derivations, and statements translated and
   formalized in Lean 4; no endorsement by the original author is implied.
   See README.md. -/

public import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess
public import TauCeti.Probability.BrownianMotion.Geometric.Basic

import PaperLib.Probability.FunctionalLimit.Donsker
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Loss-Versus-Rebalancing and Liquidity Provider Adjusted Inventory

This module formalizes the constant-function market maker (CFMM) pool value optimization,
continuous-time loss-versus-rebalancing ($\mathrm{LVR}$) decomposition of Milionis, Moallemi,
Roughgarden, and Zhang (2022), constant-product automated market maker (CPAMM) closed-form formulas,
and the liquidity provider $\mathrm{LVR}$-adjusted inventory dynamics.

1. **CFMM and constant-product pool value optimization**: positive reserve level curves
   `cfmmReserveCurve` and `cpmmReserveCurve`, optimal arbitrage reserves
   `cpmmOptReserves k P = (√(k / P), √(k * P))`, pool value `cpmmPoolValue k P = 2 * √(k * P)`,
   least-element optimality `isLeast_cpmmPoolValue`, strict uniqueness `cpmmPoolValue_eq_iff`,
   `C²` regularity `contDiffOn_cpmmPoolValue`, envelope first derivative `deriv_cpmmPoolValue`,
   strict concavity second derivative `deriv2_cpmmPoolValue`, and instantaneous $\mathrm{LVR}$
   intensity `lvrIntensity` with closed form `lvrIntensity_cpmmPoolValue`.
2. **Continuous-time stochastic $\mathrm{LVR}$ decomposition**: risk-neutral geometric Brownian
   motion Itô representation `isItoProcess_riskNeutralGBM`, general `C²` pool value Itô
   representation `isItoProcess_poolValue_riskNeutralGBM`, cumulative loss-versus-rebalancing
   `lvrProcess`, external-market replication strategy `lvrReplication`, arbitrageur profit process
   `lvrArbGains`, general `C²` decomposition `milionis_lvr_decomposition`, constant-product AMM
   specialization `cpmm_lvr_decomposition`, pathwise positivity `lvrProcess_cpmmPoolValue_pos`,
   and canonical Wiener-space witness `exists_cpmm_lvr_wiener_witness`.
3. **Liquidity provider $\mathrm{LVR}$-adjusted inventory**: adjusted inventory
   `lpAdjustedInventory` and differential dynamics `isItoProcess_lvrProcess`,
   `IsItoProcess.sub_lvrProcess`, and `IsItoProcess.sub_lvrProcess_riskNeutralGBM`.

## Main declarations

* `Papers.«arxiv-2603.17539».cfmmReserveCurve`, `Papers.«arxiv-2603.17539».cfmmReserveCurve_def`,
  `Papers.«arxiv-2603.17539».mem_cfmmReserveCurve_iff`,
  `Papers.«arxiv-2603.17539».cpmmReserveCurve`,
  `Papers.«arxiv-2603.17539».cpmmReserveCurve_def`,
  `Papers.«arxiv-2603.17539».mem_cpmmReserveCurve_iff`.
* `Papers.«arxiv-2603.17539».cpmmOptReserves`, `Papers.«arxiv-2603.17539».cpmmOptReserves_def`,
  `Papers.«arxiv-2603.17539».cpmmOptReserves_fst`, `Papers.«arxiv-2603.17539».cpmmOptReserves_snd`,
  `Papers.«arxiv-2603.17539».cpmmPoolValue`, `Papers.«arxiv-2603.17539».cpmmPoolValue_def`,
  `Papers.«arxiv-2603.17539».cpmmPoolValue_zero_left`,
  `Papers.«arxiv-2603.17539».cpmmPoolValue_zero_right`,
  `Papers.«arxiv-2603.17539».cpmmPoolValue_nonneg`, `Papers.«arxiv-2603.17539».cpmmPoolValue_pos`,
  `Papers.«arxiv-2603.17539».cpmmOptReserves_mem`,
  `Papers.«arxiv-2603.17539».cpmmOptReserves_objective`,
  `Papers.«arxiv-2603.17539».isLeast_cpmmPoolValue`,
  `Papers.«arxiv-2603.17539».cpmmPoolValue_eq_iff`.
* `Papers.«arxiv-2603.17539».contDiffOn_cpmmPoolValue`,
  `Papers.«arxiv-2603.17539».deriv_cpmmPoolValue`,
  `Papers.«arxiv-2603.17539».deriv2_cpmmPoolValue`,
  `Papers.«arxiv-2603.17539».deriv2_cpmmPoolValue_neg`,
  `Papers.«arxiv-2603.17539».deriv2_cpmmPoolValue_nonpos`.
* `Papers.«arxiv-2603.17539».lvrIntensity`, `Papers.«arxiv-2603.17539».lvrIntensity_def`,
  `Papers.«arxiv-2603.17539».lvrIntensity_zero_vol`,
  `Papers.«arxiv-2603.17539».lvrIntensity_zero_price`,
  `Papers.«arxiv-2603.17539».lvrIntensity_nonneg`, `Papers.«arxiv-2603.17539».lvrIntensity_pos`,
  `Papers.«arxiv-2603.17539».lvrIntensity_cpmmPoolValue`,
  `Papers.«arxiv-2603.17539».lvrIntensity_cpmmPoolValue_eq_mul_value`.
* `Papers.«arxiv-2603.17539».isItoProcess_riskNeutralGBM`,
  `Papers.«arxiv-2603.17539».isItoProcess_poolValue_riskNeutralGBM`,
  `Papers.«arxiv-2603.17539».lvrProcess`, `Papers.«arxiv-2603.17539».lvrProcess_def`,
  `Papers.«arxiv-2603.17539».lvrProcess_apply`, `Papers.«arxiv-2603.17539».lvrProcess_zero_time`,
  `Papers.«arxiv-2603.17539».lvrProcess_zero_vol`,
  `Papers.«arxiv-2603.17539».isStronglyPredictable_lvrIntensity`,
  `Papers.«arxiv-2603.17539».isStronglyPredictable_lvrProcess`,
  `Papers.«arxiv-2603.17539».lvrReplication`, `Papers.«arxiv-2603.17539».lvrReplication_def`,
  `Papers.«arxiv-2603.17539».lvrReplication_apply`, `Papers.«arxiv-2603.17539».lvrArbGains`,
  `Papers.«arxiv-2603.17539».lvrArbGains_def`, `Papers.«arxiv-2603.17539».lvrArbGains_apply`,
  `Papers.«arxiv-2603.17539».milionis_lvr_decomposition`,
  `Papers.«arxiv-2603.17539».lvrReplication_cpmmPoolValue`,
  `Papers.«arxiv-2603.17539».lvrArbGains_cpmmPoolValue`,
  `Papers.«arxiv-2603.17539».cpmm_lvr_decomposition`,
  `Papers.«arxiv-2603.17539».lvrProcess_cpmmPoolValue_pos`,
  `Papers.«arxiv-2603.17539».exists_cpmm_lvr_wiener_witness`.
* `Papers.«arxiv-2603.17539».lpAdjustedInventory`,
  `Papers.«arxiv-2603.17539».lpAdjustedInventory_def`,
  `Papers.«arxiv-2603.17539».isItoProcess_lvrProcess`,
  `Papers.«arxiv-2603.17539».IsItoProcess.sub_lvrProcess`,
  `Papers.«arxiv-2603.17539».IsItoProcess.sub_lvrProcess_riskNeutralGBM`.

## Source correspondence

* `Parts/Interactions.tex`, Section 3.3 (`arXiv:2603.17539v1`):
  * Pool value minimization, optimal constant-product reserves, envelope derivative, and
    instantaneous $\mathrm{LVR}$ intensity (lines 68–76): `cfmmReserveCurve`, `cpmmReserveCurve`,
    `cpmmOptReserves`, `cpmmPoolValue`, `isLeast_cpmmPoolValue`, `cpmmPoolValue_eq_iff`,
    `contDiffOn_cpmmPoolValue`, `deriv_cpmmPoolValue`, `deriv2_cpmmPoolValue`, `lvrIntensity`,
    `lvrIntensity_cpmmPoolValue`, `lvrIntensity_cpmmPoolValue_eq_mul_value`.
  * Continuous-time $\mathrm{LVR}$ decomposition $V(P_t) = R_t - \mathrm{LVR}_t$ and arbitrageur
    gain identity $\mathrm{ARB}_T = \mathrm{LVR}_T$ under risk-neutral geometric Brownian motion
    $dP_t / P_t = \sigma\,dB_t^{\mathbb{Q}}$ (lines 62–79): `isItoProcess_riskNeutralGBM`,
    `isItoProcess_poolValue_riskNeutralGBM`, `lvrProcess`, `lvrReplication`, `lvrArbGains`,
    `milionis_lvr_decomposition`, `cpmm_lvr_decomposition`, `lvrProcess_cpmmPoolValue_pos`,
    `exists_cpmm_lvr_wiener_witness`.
  * `\label{Pool 3: Eq: Inventario LP - LVR}` and
    `\label{Pool 3: Eq: dinamica Inventario LP - LVR}` (lines 80–90): `lpAdjustedInventory`,
    `isItoProcess_lvrProcess`, `IsItoProcess.sub_lvrProcess`,
    `IsItoProcess.sub_lvrProcess_riskNeutralGBM`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2603_17539

/-! ### 1. CFMM and Constant-Product Pool Value Optimization -/

section PoolValueOptimization

/-- Positive reserve level set `{(x, y) ∈ ℝ² | 0 < x ∧ 0 < y ∧ f (x, y) = k}` of a constant-function
market maker with trading invariant `f : ℝ × ℝ → ℝ` at invariant level `k : ℝ`. -/
def cfmmReserveCurve (f : ℝ × ℝ → ℝ) (k : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ f p = k}

/-- Definitional unfolding lemma for `cfmmReserveCurve`. -/
theorem cfmmReserveCurve_def (f : ℝ × ℝ → ℝ) (k : ℝ) :
    cfmmReserveCurve f k = {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ f p = k} :=
  rfl

@[simp, grind =]
theorem mem_cfmmReserveCurve_iff {f : ℝ × ℝ → ℝ} {k : ℝ} {p : ℝ × ℝ} :
    p ∈ cfmmReserveCurve f k ↔ 0 < p.1 ∧ 0 < p.2 ∧ f p = k :=
  Iff.rfl

/-- Constant-product reserve curve `{(x, y) ∈ ℝ² | 0 < x ∧ 0 < y ∧ x * y = k}` at invariant level
`k : ℝ`. -/
def cpmmReserveCurve (k : ℝ) : Set (ℝ × ℝ) :=
  cfmmReserveCurve (fun p ↦ p.1 * p.2) k

/-- Definitional unfolding lemma for `cpmmReserveCurve`. -/
theorem cpmmReserveCurve_def (k : ℝ) :
    cpmmReserveCurve k = cfmmReserveCurve (fun p ↦ p.1 * p.2) k :=
  rfl

@[simp, grind =]
theorem mem_cpmmReserveCurve_iff {k : ℝ} {p : ℝ × ℝ} :
    p ∈ cpmmReserveCurve k ↔ 0 < p.1 ∧ 0 < p.2 ∧ p.1 * p.2 = k :=
  Iff.rfl

/-- Arbitrage-minimizing reserves `(x*(P), y*(P)) = (√(k / P), √(k * P))` of a constant-product
pool with invariant `k : ℝ` at external spot price `P : ℝ`. -/
def cpmmOptReserves (k P : ℝ) : ℝ × ℝ :=
  (Real.sqrt (k / P), Real.sqrt (k * P))

/-- Definitional unfolding lemma for `cpmmOptReserves`. -/
theorem cpmmOptReserves_def (k P : ℝ) :
    cpmmOptReserves k P = (Real.sqrt (k / P), Real.sqrt (k * P)) :=
  rfl

@[simp, grind =]
theorem cpmmOptReserves_fst (k P : ℝ) :
    (cpmmOptReserves k P).1 = Real.sqrt (k / P) :=
  rfl

@[simp, grind =]
theorem cpmmOptReserves_snd (k P : ℝ) :
    (cpmmOptReserves k P).2 = Real.sqrt (k * P) :=
  rfl

/-- Constant-product pool value function `V(P) = 2 * √(k * P)` solving the arbitrageur's
mark-to-market minimization problem over `cpmmReserveCurve k`. -/
def cpmmPoolValue (k P : ℝ) : ℝ :=
  2 * Real.sqrt (k * P)

/-- Definitional unfolding lemma for `cpmmPoolValue`. -/
theorem cpmmPoolValue_def (k P : ℝ) :
    cpmmPoolValue k P = 2 * Real.sqrt (k * P) :=
  rfl

@[simp, grind =]
theorem cpmmPoolValue_zero_left (P : ℝ) :
    cpmmPoolValue 0 P = 0 := by
  simp [cpmmPoolValue_def]

@[simp, grind =]
theorem cpmmPoolValue_zero_right (k : ℝ) :
    cpmmPoolValue k 0 = 0 := by
  simp [cpmmPoolValue_def]

/-- `cpmmPoolValue k P` is non-negative for all `k, P : ℝ`. -/
theorem cpmmPoolValue_nonneg (k P : ℝ) :
    0 ≤ cpmmPoolValue k P := by
  rw [cpmmPoolValue_def]
  positivity

/-- `cpmmPoolValue k P` is strictly positive when `0 < k` and `0 < P`. -/
theorem cpmmPoolValue_pos {k P : ℝ} (hk : 0 < k) (hP : 0 < P) :
    0 < cpmmPoolValue k P := by
  rw [cpmmPoolValue_def]
  positivity

/-- For `0 < k` and `0 < P`, `cpmmOptReserves k P` lies on the constant-product reserve curve
`cpmmReserveCurve k`. -/
theorem cpmmOptReserves_mem {k P : ℝ} (hk : 0 < k) (hP : 0 < P) :
    cpmmOptReserves k P ∈ cpmmReserveCurve k := by
  refine ⟨Real.sqrt_pos.mpr (div_pos hk hP), Real.sqrt_pos.mpr (mul_pos hk hP), ?_⟩
  simp only [cpmmOptReserves_fst, cpmmOptReserves_snd]
  rw [← Real.sqrt_mul (div_nonneg hk.le hP.le), show k / P * (k * P) = k ^ 2 by field_simp,
    Real.sqrt_sq hk.le]

/-- Evaluating the mark-to-market objective `P * x + y` at `cpmmOptReserves k P` yields
`cpmmPoolValue k P` whenever `0 ≤ k` and `0 < P`. -/
theorem cpmmOptReserves_objective {k P : ℝ} (hk : 0 ≤ k) (hP : 0 < P) :
    P * (cpmmOptReserves k P).1 + (cpmmOptReserves k P).2 = cpmmPoolValue k P := by
  rw [cpmmOptReserves_fst, cpmmOptReserves_snd, cpmmPoolValue_def, Real.sqrt_div hk,
    Real.sqrt_mul hk]
  have hP_sq : Real.sqrt P * Real.sqrt P = P := Real.mul_self_sqrt hP.le
  have hsqrtP : Real.sqrt P ≠ 0 := (Real.sqrt_pos.mpr hP).ne'
  calc P * (Real.sqrt k / Real.sqrt P) + Real.sqrt k * Real.sqrt P
      = (Real.sqrt P * Real.sqrt P) * (Real.sqrt k / Real.sqrt P) + Real.sqrt k * Real.sqrt P := by
        rw [hP_sq]
    _ = 2 * (Real.sqrt k * Real.sqrt P) := by field_simp; ring

private lemma cpmm_sum_sq_sub {k P : ℝ} {p : ℝ × ℝ} (hP : 0 < P)
    (hp : p ∈ cpmmReserveCurve k) :
    P * p.1 + p.2 - cpmmPoolValue k P = (Real.sqrt (P * p.1) - Real.sqrt p.2) ^ 2 := by
  obtain ⟨hp1, hp2, hprod⟩ := mem_cpmmReserveCurve_iff.mp hp
  have hPp1 : 0 ≤ P * p.1 := mul_nonneg hP.le hp1.le
  rw [cpmmPoolValue_def, sub_sq, Real.sq_sqrt hPp1, Real.sq_sqrt hp2.le, mul_assoc 2,
    ← Real.sqrt_mul hPp1, show P * p.1 * p.2 = k * P by rw [mul_assoc, hprod, mul_comm]]
  ring

/-- **Arbitrage minimization for a constant-product AMM**: for `0 < k` and `0 < P`,
`cpmmPoolValue k P = 2 * √(k * P)` is the least element of
`{P * x + y | (x, y) ∈ cpmmReserveCurve k}`. -/
theorem isLeast_cpmmPoolValue {k P : ℝ} (hk : 0 < k) (hP : 0 < P) :
    IsLeast ((fun p : ℝ × ℝ ↦ P * p.1 + p.2) '' cpmmReserveCurve k) (cpmmPoolValue k P) := by
  refine ⟨⟨cpmmOptReserves k P, cpmmOptReserves_mem hk hP, cpmmOptReserves_objective hk.le hP⟩, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  linarith [cpmm_sum_sq_sub hP hp, sq_nonneg (Real.sqrt (P * p.1) - Real.sqrt p.2)]

/-- **Strict uniqueness of optimal constant-product reserves**: for `0 < k`, `0 < P`, and
`p ∈ cpmmReserveCurve k`, `P * p.1 + p.2 = cpmmPoolValue k P` holds if and only if
`p = cpmmOptReserves k P`. -/
theorem cpmmPoolValue_eq_iff {k P : ℝ} {p : ℝ × ℝ} (hk : 0 < k) (hP : 0 < P)
    (hp : p ∈ cpmmReserveCurve k) :
    P * p.1 + p.2 = cpmmPoolValue k P ↔ p = cpmmOptReserves k P := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ cpmmOptReserves_objective hk.le hP⟩
  have hsq0 : (Real.sqrt (P * p.1) - Real.sqrt p.2) ^ 2 = 0 := by
    linarith [cpmm_sum_sq_sub hP hp]
  have hsqrt_eq : Real.sqrt (P * p.1) = Real.sqrt p.2 :=
    sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  obtain ⟨hp1, hp2, hprod⟩ := hp
  have hPp1 : P * p.1 = p.2 := by
    calc P * p.1 = Real.sqrt (P * p.1) ^ 2 := (Real.sq_sqrt (mul_nonneg hP.le hp1.le)).symm
      _ = Real.sqrt p.2 ^ 2 := by rw [hsqrt_eq]
      _ = p.2 := Real.sq_sqrt hp2.le
  have hp1_sq : p.1 ^ 2 = k / P := by
    rw [eq_div_iff hP.ne']
    nlinarith
  have hp2_sq : p.2 ^ 2 = k * P := by nlinarith
  ext
  · rw [cpmmOptReserves_fst, ← hp1_sq, Real.sqrt_sq hp1.le]
  · rw [cpmmOptReserves_snd, ← hp2_sq, Real.sqrt_sq hp2.le]

/-- **Smoothness of `cpmmPoolValue`**: for `0 < k`, `cpmmPoolValue k` is `C²` on `(0, ∞)`. -/
theorem contDiffOn_cpmmPoolValue {k : ℝ} (hk : 0 < k) :
    ContDiffOn ℝ 2 (cpmmPoolValue k) (Set.Ioi 0) := by
  have hfn : cpmmPoolValue k = fun P ↦ 2 * Real.sqrt (k * P) := funext (cpmmPoolValue_def k)
  rw [hfn]
  exact contDiffOn_const.mul
    ((contDiffOn_const.mul contDiffOn_id).sqrt fun P (hP : 0 < P) ↦ (mul_pos hk hP).ne')

private lemma hasDerivAt_cpmmPoolValue {k P : ℝ} (hk : 0 < k) (hP : 0 < P) :
    HasDerivAt (cpmmPoolValue k) (Real.sqrt (k / P)) P := by
  have hfn : cpmmPoolValue k = fun x ↦ 2 * Real.sqrt (k * x) := funext (cpmmPoolValue_def k)
  rw [hfn]
  have hd : HasDerivAt (fun x ↦ 2 * Real.sqrt (k * x))
      (2 * ((k * 1) / (2 * Real.sqrt (k * P)))) P :=
    (((hasDerivAt_id P).const_mul k).sqrt (mul_pos hk hP).ne').const_mul 2
  refine hd.congr_deriv ?_
  rw [Real.sqrt_div hk.le, Real.sqrt_mul hk.le]
  have hksq : Real.sqrt k * Real.sqrt k = k := Real.mul_self_sqrt hk.le
  have hsqrtk : Real.sqrt k ≠ 0 := (Real.sqrt_pos.mpr hk).ne'
  have hsqrtP : Real.sqrt P ≠ 0 := (Real.sqrt_pos.mpr hP).ne'
  calc 2 * (k * 1 / (2 * (Real.sqrt k * Real.sqrt P)))
      = 2 * ((Real.sqrt k * Real.sqrt k) / (2 * (Real.sqrt k * Real.sqrt P))) := by
        rw [mul_one, hksq]
    _ = Real.sqrt k / Real.sqrt P := by field_simp

/-- **Envelope first derivative of `cpmmPoolValue`**: for `0 < k` and `0 < P`,
`deriv (cpmmPoolValue k) P = (cpmmOptReserves k P).1 = √(k / P)`. -/
theorem deriv_cpmmPoolValue {k P : ℝ} (hk : 0 < k) (hP : 0 < P) :
    deriv (cpmmPoolValue k) P = (cpmmOptReserves k P).1 :=
  (hasDerivAt_cpmmPoolValue hk hP).deriv

/-- **Second derivative of `cpmmPoolValue`**: for `0 < k` and `0 < P`,
`deriv (deriv (cpmmPoolValue k)) P = -√k / (2 * P * √P)`. -/
theorem deriv2_cpmmPoolValue {k P : ℝ} (hk : 0 < k) (hP : 0 < P) :
    deriv (deriv (cpmmPoolValue k)) P = -Real.sqrt k / (2 * P * Real.sqrt P) := by
  have hev : deriv (cpmmPoolValue k) =ᶠ[𝓝 P] fun x ↦ Real.sqrt k * (Real.sqrt x)⁻¹ := by
    filter_upwards [Ioi_mem_nhds hP] with x (hx : 0 < x)
    rw [deriv_cpmmPoolValue hk hx, cpmmOptReserves_fst, Real.sqrt_div hk.le, div_eq_mul_inv]
  rw [hev.deriv_eq]
  have hsqrtP : Real.sqrt P ≠ 0 := (Real.sqrt_pos.mpr hP).ne'
  have hd : HasDerivAt (fun x ↦ Real.sqrt k * (Real.sqrt x)⁻¹)
      (Real.sqrt k * (-(1 / (2 * Real.sqrt P)) / Real.sqrt P ^ 2)) P :=
    ((Real.hasDerivAt_sqrt hP.ne').inv hsqrtP).const_mul (Real.sqrt k)
  rw [hd.deriv, Real.sq_sqrt hP.le]
  field_simp

/-- Strict concavity of `cpmmPoolValue k` on `(0, ∞)`: its second derivative is strictly negative
for `0 < k` and `0 < P`. -/
theorem deriv2_cpmmPoolValue_neg {k P : ℝ} (hk : 0 < k) (hP : 0 < P) :
    deriv (deriv (cpmmPoolValue k)) P < 0 := by
  rw [deriv2_cpmmPoolValue hk hP, neg_div]
  exact neg_lt_zero.mpr (div_pos (Real.sqrt_pos.mpr hk) (by positivity))

/-- Non-positivity of the second derivative of `cpmmPoolValue k` for `0 < k` and `0 < P`. -/
theorem deriv2_cpmmPoolValue_nonpos {k P : ℝ} (hk : 0 < k) (hP : 0 < P) :
    deriv (deriv (cpmmPoolValue k)) P ≤ 0 :=
  (deriv2_cpmmPoolValue_neg hk hP).le

/-- Instantaneous loss-versus-rebalancing intensity
`ℓ(P) = -(σ ^ 2 * P ^ 2 / 2) * deriv (deriv V) P` of a pool value function `V : ℝ → ℝ` at
volatility `σ : ℝ` and external spot price `P : ℝ`. -/
def lvrIntensity (σ : ℝ) (V : ℝ → ℝ) (P : ℝ) : ℝ :=
  -(σ ^ 2 * P ^ 2 / 2) * deriv (deriv V) P

/-- Definitional unfolding lemma for `lvrIntensity`. -/
theorem lvrIntensity_def (σ : ℝ) (V : ℝ → ℝ) (P : ℝ) :
    lvrIntensity σ V P = -(σ ^ 2 * P ^ 2 / 2) * deriv (deriv V) P :=
  rfl

@[simp, grind =]
theorem lvrIntensity_zero_vol (V : ℝ → ℝ) (P : ℝ) :
    lvrIntensity 0 V P = 0 := by
  simp [lvrIntensity_def]

@[simp, grind =]
theorem lvrIntensity_zero_price (σ : ℝ) (V : ℝ → ℝ) :
    lvrIntensity σ V 0 = 0 := by
  simp [lvrIntensity_def]

/-- `lvrIntensity σ V P` is non-negative whenever `deriv (deriv V) P ≤ 0`. -/
theorem lvrIntensity_nonneg {σ P : ℝ} {V : ℝ → ℝ} (hV : deriv (deriv V) P ≤ 0) :
    0 ≤ lvrIntensity σ V P := by
  rw [lvrIntensity_def]
  have h1 : 0 ≤ σ ^ 2 * P ^ 2 / 2 := by positivity
  nlinarith

/-- `lvrIntensity σ V P` is strictly positive whenever `σ ≠ 0`, `P ≠ 0`, and
`deriv (deriv V) P < 0`. -/
theorem lvrIntensity_pos {σ P : ℝ} {V : ℝ → ℝ} (hσ : σ ≠ 0) (hP : P ≠ 0)
    (hV : deriv (deriv V) P < 0) :
    0 < lvrIntensity σ V P := by
  rw [lvrIntensity_def, neg_mul_comm]
  exact mul_pos (by positivity) (neg_pos.mpr hV)

/-- **Closed-form instantaneous $\mathrm{LVR}$ intensity for a constant-product AMM**: for
`0 < k` and `0 < P`, `lvrIntensity σ (cpmmPoolValue k) P = (σ ^ 2 / 4) * √(k * P)`. -/
theorem lvrIntensity_cpmmPoolValue {σ k P : ℝ} (hk : 0 < k) (hP : 0 < P) :
    lvrIntensity σ (cpmmPoolValue k) P = (σ ^ 2 / 4) * Real.sqrt (k * P) := by
  rw [lvrIntensity_def, deriv2_cpmmPoolValue hk hP, Real.sqrt_mul hk.le]
  have hsqrtP : Real.sqrt P ≠ 0 := (Real.sqrt_pos.mpr hP).ne'
  have hP_sq : P ^ 2 = P * (Real.sqrt P * Real.sqrt P) := by
    rw [Real.mul_self_sqrt hP.le, sq]
  calc -(σ ^ 2 * P ^ 2 / 2) * (-Real.sqrt k / (2 * P * Real.sqrt P))
      = -(σ ^ 2 * (P * (Real.sqrt P * Real.sqrt P)) / 2) *
          (-Real.sqrt k / (2 * P * Real.sqrt P)) := by rw [hP_sq]
    _ = (σ ^ 2 / 4) * (Real.sqrt k * Real.sqrt P) := by field_simp; ring

/-- Constant-product instantaneous $\mathrm{LVR}$ intensity equals `(σ ^ 2 / 8) * cpmmPoolValue k P`
for `0 < k` and `0 < P`. -/
theorem lvrIntensity_cpmmPoolValue_eq_mul_value {σ k P : ℝ} (hk : 0 < k) (hP : 0 < P) :
    lvrIntensity σ (cpmmPoolValue k) P = (σ ^ 2 / 8) * cpmmPoolValue k P := by
  rw [lvrIntensity_cpmmPoolValue hk hP, cpmmPoolValue_def]
  ring

end PoolValueOptimization

/-! ### 2. Continuous-Time Stochastic LVR Decomposition -/

section StochasticLVR

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma isItoProcess_logReturn {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {Q : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B Q)
    (hc : ∀ᵐ ω ∂Q, Continuous (fun t ↦ B t ω))
    (hBp : IsStronglyPredictable ℱ B) (σ : ℝ) :
    IsItoProcess ℱ B Q (fun t ω ↦ -(σ ^ 2 / 2) * (t : ℝ) + σ * B t ω)
      (fun _ _ ↦ -(σ ^ 2 / 2)) (fun _ _ ↦ σ) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have ht_pred : IsStronglyPredictable ℱ (fun (t : ℝ≥0) (_ : Ω) ↦ -(σ ^ 2 / 2) * (t : ℝ)) :=
    ((NNReal.continuous_coe.measurable.comp ℱ.measurable_fst_predictable).stronglyMeasurable
      ).const_mul _
  refine ⟨hB, hc, ht_pred.add (hBp.const_mul σ),
    hc.mono fun _ hcω ↦ (continuous_const.mul NNReal.continuous_coe).add (continuous_const.mul hcω),
    stronglyMeasurable_const,
    .of_forall fun _ T ↦ integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top),
    (locallyBrownianIntegrable_const_iff (P := Q)).mpr stronglyMeasurable_const, ?_⟩
  filter_upwards [hB.localItoIntegral_const_indist hc (ξ := fun _ ↦ σ) stronglyMeasurable_const]
    with ω hI t
  simp only [NNReal.coe_zero, mul_zero, zero_add, setIntegral_const, smul_eq_mul, Measure.real_def,
    nnvolume_Ioc, tsub_zero, ENNReal.coe_toReal, hI t]
  ring

/-- **Itô-process representation of risk-neutral geometric Brownian motion**: for an a.s. continuous
strongly predictable filtered Brownian motion `(ℱ, B, Q)`, the martingale geometric Brownian motion
`geometricBrownianMotion P₀ 0 σ B` satisfies `dP_t = σ P_t dB_t`, i.e., `IsItoProcess` with zero
drift and diffusion `fun t ω ↦ σ * geometricBrownianMotion P₀ 0 σ B t ω`. -/
theorem isItoProcess_riskNeutralGBM {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {Q : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B Q)
    (hc : ∀ᵐ ω ∂Q, Continuous (fun t ↦ B t ω))
    (hBp : IsStronglyPredictable ℱ B) (P₀ σ : ℝ) :
    IsItoProcess ℱ B Q (geometricBrownianMotion P₀ 0 σ B) 0
      (fun t ω ↦ σ * geometricBrownianMotion P₀ 0 σ B t ω) := by
  let F : ℝ → ℝ := fun x ↦ P₀ * Real.exp x
  have hF : ContDiff ℝ 2 F := contDiff_const.mul Real.contDiff_exp
  have hd1 (x : ℝ) : deriv F x = F x :=
    ((Real.hasDerivAt_exp x).const_mul P₀).deriv
  have hd2 (x : ℝ) : deriv (deriv F) x = F x := by
    rw [funext hd1]; exact hd1 x
  have hbase := (isItoProcess_logReturn hB hc hBp σ).comp_contDiff hF
  have hX_eq : (fun (t : ℝ≥0) ω ↦ F (-(σ ^ 2 / 2) * (t : ℝ) + σ * B t ω)) =
      geometricBrownianMotion P₀ 0 σ B := by
    ext t ω; simp [F, geometricBrownianMotion_def]
  have hμ_eq : (fun (t : ℝ≥0) ω ↦
        deriv F (-(σ ^ 2 / 2) * (t : ℝ) + σ * B t ω) * -(σ ^ 2 / 2) +
          (1 / 2) * deriv (deriv F) (-(σ ^ 2 / 2) * (t : ℝ) + σ * B t ω) * σ ^ 2) = 0 := by
    ext t ω; rw [hd1, hd2]; simp only [Pi.zero_apply]; ring
  have hσ_eq : (fun (t : ℝ≥0) ω ↦ deriv F (-(σ ^ 2 / 2) * (t : ℝ) + σ * B t ω) * σ) =
      fun t ω ↦ σ * geometricBrownianMotion P₀ 0 σ B t ω := by
    ext t ω; rw [hd1]; simp [F, geometricBrownianMotion_def]; ring
  rwa [hX_eq, hμ_eq, hσ_eq] at hbase

/-- **Itô-process representation of a `C²` pool value along risk-neutral GBM**: for `0 < P₀` and
`ContDiffOn ℝ 2 V (Set.Ioi 0)`, `t ω ↦ V (geometricBrownianMotion P₀ 0 σ B t ω)` is a continuous
Brownian Itô process with drift `-lvrIntensity σ V (P_t)` and diffusion `V'(P_t) * (σ * P_t)`. -/
theorem isItoProcess_poolValue_riskNeutralGBM {ℱ : Filtration ℝ≥0 mΩ}
    {B : ℝ≥0 → Ω → ℝ} {Q : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B Q)
    (hc : ∀ᵐ ω ∂Q, Continuous (fun t ↦ B t ω))
    (hBp : IsStronglyPredictable ℱ B)
    {P₀ : ℝ} (hP₀ : 0 < P₀) (σ : ℝ) {V : ℝ → ℝ} (hV : ContDiffOn ℝ 2 V (Set.Ioi 0)) :
    IsItoProcess ℱ B Q (fun t ω ↦ V (geometricBrownianMotion P₀ 0 σ B t ω))
      (fun t ω ↦ -lvrIntensity σ V (geometricBrownianMotion P₀ 0 σ B t ω))
      (fun t ω ↦ deriv V (geometricBrownianMotion P₀ 0 σ B t ω) *
        (σ * geometricBrownianMotion P₀ 0 σ B t ω)) := by
  classical
  let V₁ : ℝ → ℝ := (Set.Ioi 0).piecewise V 0
  have hV₁_meas : Measurable V₁ :=
    hV.continuousOn.measurable_piecewise continuousOn_const measurableSet_Ioi
  have hV₁_cd : ContDiffOn ℝ 2 V₁ (Set.Ioi 0) :=
    hV.congr fun x hx ↦ Set.piecewise_eq_of_mem _ _ _ hx
  have hev {x : ℝ} (hx : x ∈ Set.Ioi (0 : ℝ)) : V₁ =ᶠ[𝓝 x] V :=
    Filter.mem_of_superset (isOpen_Ioi.mem_nhds hx) fun y hy ↦ Set.piecewise_eq_of_mem _ _ _ hy
  have hd2_eq {x : ℝ} (hx : x ∈ Set.Ioi (0 : ℝ)) : deriv (deriv V₁) x = deriv (deriv V) x := by
    have hev' : deriv V₁ =ᶠ[𝓝 x] deriv V :=
      Filter.mem_of_superset (isOpen_Ioi.mem_nhds hx) fun _ hy ↦ (hev hy).deriv_eq
    exact hev'.deriv_eq
  have hpos (ω : Ω) (t : ℝ≥0) : geometricBrownianMotion P₀ 0 σ B t ω ∈ Set.Ioi (0 : ℝ) :=
    geometricBrownianMotion_pos hP₀ 0 σ B t ω
  have hbase := (isItoProcess_riskNeutralGBM hB hc hBp P₀ σ).comp_contDiffOn
    isOpen_Ioi hV₁_cd hV₁_meas (.of_forall hpos)
  have hX_eq : (fun t ω ↦ V₁ (geometricBrownianMotion P₀ 0 σ B t ω)) =
      fun t ω ↦ V (geometricBrownianMotion P₀ 0 σ B t ω) := by
    ext t ω; exact Set.piecewise_eq_of_mem _ _ _ (hpos ω t)
  have hμ_eq : (fun t ω ↦ deriv V₁ (geometricBrownianMotion P₀ 0 σ B t ω) *
        (0 : ℝ≥0 → Ω → ℝ) t ω +
        (1 / 2) * deriv (deriv V₁) (geometricBrownianMotion P₀ 0 σ B t ω) *
          (σ * geometricBrownianMotion P₀ 0 σ B t ω) ^ 2) =
      fun t ω ↦ -lvrIntensity σ V (geometricBrownianMotion P₀ 0 σ B t ω) := by
    ext t ω; rw [hd2_eq (hpos ω t), lvrIntensity_def]; simp only [Pi.zero_apply]; ring
  have hσ_eq : (fun t ω ↦ deriv V₁ (geometricBrownianMotion P₀ 0 σ B t ω) *
        (σ * geometricBrownianMotion P₀ 0 σ B t ω)) =
      fun t ω ↦ deriv V (geometricBrownianMotion P₀ 0 σ B t ω) *
        (σ * geometricBrownianMotion P₀ 0 σ B t ω) := by
    ext t ω; rw [(hev (hpos ω t)).deriv_eq]
  rwa [hX_eq, hμ_eq, hσ_eq] at hbase

/-- Cumulative loss-versus-rebalancing process `LVR_t(ω) = ∫_{(0, t]} ℓ(P_s(ω)) ds` of a pool
value function `V : ℝ → ℝ` along an external spot price process `P : ℝ≥0 → Ω → ℝ` at volatility
`σ : ℝ`. -/
def lvrProcess (σ : ℝ) (V : ℝ → ℝ) (P : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ s in Ioc 0 t, lvrIntensity σ V (P s ω) ∂nnvolume

/-- Definitional unfolding lemma for `lvrProcess`. -/
theorem lvrProcess_def (σ : ℝ) (V : ℝ → ℝ) (P : ℝ≥0 → Ω → ℝ) :
    lvrProcess σ V P = fun t ω ↦ ∫ s in Ioc 0 t, lvrIntensity σ V (P s ω) ∂nnvolume :=
  rfl

/-- Pointwise evaluation lemma for `lvrProcess`. -/
theorem lvrProcess_apply (σ : ℝ) (V : ℝ → ℝ) (P : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    lvrProcess σ V P t ω = ∫ s in Ioc 0 t, lvrIntensity σ V (P s ω) ∂nnvolume :=
  rfl

@[simp, grind =]
theorem lvrProcess_zero_time (σ : ℝ) (V : ℝ → ℝ) (P : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    lvrProcess σ V P 0 ω = 0 := by
  simp [lvrProcess_apply]

@[simp, grind =]
theorem lvrProcess_zero_vol (V : ℝ → ℝ) (P : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    lvrProcess 0 V P t ω = 0 := by
  simp [lvrProcess_apply]

/-- Strong predictability of `fun t ω ↦ lvrIntensity σ V (P t ω)` whenever `P` is strongly
predictable. -/
theorem isStronglyPredictable_lvrIntensity {ℱ : Filtration ℝ≥0 mΩ} (σ : ℝ) (V : ℝ → ℝ)
    {P : ℝ≥0 → Ω → ℝ} (hP : IsStronglyPredictable ℱ P) :
    IsStronglyPredictable ℱ (fun t ω ↦ lvrIntensity σ V (P t ω)) := by
  have hg : Measurable (lvrIntensity σ V) := by
    rw [funext (lvrIntensity_def σ V)]
    exact (((measurable_const.mul (measurable_id.pow_const 2)).div_const 2).neg).mul
      (measurable_deriv (deriv V))
  exact (hg.comp hP.measurable).stronglyMeasurable

/-- Strong predictability of `lvrProcess σ V P` whenever `P` is strongly predictable. -/
theorem isStronglyPredictable_lvrProcess {ℱ : Filtration ℝ≥0 mΩ} (σ : ℝ) (V : ℝ → ℝ)
    {P : ℝ≥0 → Ω → ℝ} (hP : IsStronglyPredictable ℱ P) :
    IsStronglyPredictable ℱ (lvrProcess σ V P) :=
  isStronglyPredictable_integral_Ioc (isStronglyPredictable_lvrIntensity σ V hP)

/-- External-market rebalancing strategy `R_t = V(P₀) + ∫_0^t V'(P_s) dP_s` along the risk-neutral
geometric Brownian motion `P_s = geometricBrownianMotion P₀ 0 σ B s` (`dP_s = σ P_s dB_s`). -/
def lvrReplication {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {Q : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B Q) (P₀ σ : ℝ) (V : ℝ → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  V P₀ + hB.localItoIntegral (fun s ω' ↦
    deriv V (geometricBrownianMotion P₀ 0 σ B s ω') *
      (σ * geometricBrownianMotion P₀ 0 σ B s ω')) t ω

/-- Definitional unfolding lemma for `lvrReplication`. -/
theorem lvrReplication_def {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {Q : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B Q) (P₀ σ : ℝ) (V : ℝ → ℝ) :
    lvrReplication hB P₀ σ V = fun t ω ↦ V P₀ + hB.localItoIntegral (fun s ω' ↦
      deriv V (geometricBrownianMotion P₀ 0 σ B s ω') *
        (σ * geometricBrownianMotion P₀ 0 σ B s ω')) t ω :=
  rfl

/-- Pointwise evaluation lemma for `lvrReplication`. -/
theorem lvrReplication_apply {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {Q : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B Q) (P₀ σ : ℝ) (V : ℝ → ℝ) (t : ℝ≥0) (ω : Ω) :
    lvrReplication hB P₀ σ V t ω = V P₀ + hB.localItoIntegral (fun s ω' ↦
      deriv V (geometricBrownianMotion P₀ 0 σ B s ω') *
        (σ * geometricBrownianMotion P₀ 0 σ B s ω')) t ω :=
  rfl

/-- Arbitrageur profit process `ARB_t = V(P₀) + ∫_0^t V'(P_s) dP_s - V(P_t)` extracted from a pool
with value function `V` along `geometricBrownianMotion P₀ 0 σ B`. -/
def lvrArbGains {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {Q : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B Q) (P₀ σ : ℝ) (V : ℝ → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  lvrReplication hB P₀ σ V t ω - V (geometricBrownianMotion P₀ 0 σ B t ω)

/-- Definitional unfolding lemma for `lvrArbGains`. -/
theorem lvrArbGains_def {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {Q : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B Q) (P₀ σ : ℝ) (V : ℝ → ℝ) :
    lvrArbGains hB P₀ σ V = fun t ω ↦
      lvrReplication hB P₀ σ V t ω - V (geometricBrownianMotion P₀ 0 σ B t ω) :=
  rfl

/-- Pointwise evaluation lemma for `lvrArbGains`. -/
theorem lvrArbGains_apply {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {Q : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B Q) (P₀ σ : ℝ) (V : ℝ → ℝ) (t : ℝ≥0) (ω : Ω) :
    lvrArbGains hB P₀ σ V t ω =
      lvrReplication hB P₀ σ V t ω - V (geometricBrownianMotion P₀ 0 σ B t ω) :=
  rfl

/-- **Milionis–Moallemi–Roughgarden–Zhang continuous-time $\mathrm{LVR}$ decomposition**:
for `0 < P₀`, `ContDiffOn ℝ 2 V (Set.Ioi 0)`, and a strongly predictable a.s. continuous filtered
Brownian motion `(ℱ, B, Q)` driving the risk-neutral geometric Brownian motion
`P = geometricBrownianMotion P₀ 0 σ B`:
1. The rebalancing integrand `V'(P_s) * (σ * P_s)` lies in `LocallyBrownianIntegrable ℱ Q` and
   `lvrIntensity σ V (P_s)` is `Q`-a.s. integrable on `(0, T]` for every `T : ℝ≥0`;
2. Up to `Q`-indistinguishability, `V(P_t) = R_t - LVR_t`;
3. Up to `Q`-indistinguishability, `ARB_t = LVR_t`;
4. `lvrProcess σ V P` is `ℱ`-strongly predictable, and whenever `∀ P > 0, deriv (deriv V) P ≤ 0`,
   it is everywhere non-negative and `Q`-a.s. sample-path `Monotone`. -/
theorem milionis_lvr_decomposition {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {Q : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B Q)
    (hc : ∀ᵐ ω ∂Q, Continuous (fun t ↦ B t ω))
    (hBp : IsStronglyPredictable ℱ B)
    {P₀ : ℝ} (hP₀ : 0 < P₀) (σ : ℝ) {V : ℝ → ℝ} (hV : ContDiffOn ℝ 2 V (Set.Ioi 0)) :
    LocallyBrownianIntegrable ℱ Q (fun s ω ↦
      deriv V (geometricBrownianMotion P₀ 0 σ B s ω) *
        (σ * geometricBrownianMotion P₀ 0 σ B s ω)) ∧
    (∀ᵐ ω ∂Q, ∀ T : ℝ≥0, IntegrableOn
      (fun s ↦ lvrIntensity σ V (geometricBrownianMotion P₀ 0 σ B s ω)) (Ioc 0 T) nnvolume) ∧
    ((fun t ω ↦ V (geometricBrownianMotion P₀ 0 σ B t ω)) ≡ᵐ[Q] fun t ω ↦
      lvrReplication hB P₀ σ V t ω -
        lvrProcess σ V (geometricBrownianMotion P₀ 0 σ B) t ω) ∧
    (lvrArbGains hB P₀ σ V ≡ᵐ[Q]
      lvrProcess σ V (geometricBrownianMotion P₀ 0 σ B)) ∧
    IsStronglyPredictable ℱ (lvrProcess σ V (geometricBrownianMotion P₀ 0 σ B)) ∧
    ((∀ P > 0, deriv (deriv V) P ≤ 0) →
      (∀ t ω, 0 ≤ lvrProcess σ V (geometricBrownianMotion P₀ 0 σ B) t ω) ∧
      (∀ᵐ ω ∂Q, Monotone (fun t ↦ lvrProcess σ V (geometricBrownianMotion P₀ 0 σ B) t ω))) := by
  have hIto := isItoProcess_poolValue_riskNeutralGBM hB hc hBp hP₀ σ hV
  have hGBM := isItoProcess_riskNeutralGBM hB hc hBp P₀ σ
  have hint : ∀ᵐ ω ∂Q, ∀ T : ℝ≥0, IntegrableOn
      (fun s ↦ lvrIntensity σ V (geometricBrownianMotion P₀ 0 σ B s ω)) (Ioc 0 T) nnvolume :=
    hIto.ae_integrableOn_drift.mono fun ω hω T ↦ by simpa using (hω T).neg
  have hdecomp : (fun t ω ↦ V (geometricBrownianMotion P₀ 0 σ B t ω)) ≡ᵐ[Q] fun t ω ↦
      lvrReplication hB P₀ σ V t ω -
        lvrProcess σ V (geometricBrownianMotion P₀ 0 σ B) t ω := by
    filter_upwards [hIto.eq_indist, hB.ae_geometricBrownianMotion_zero P₀ 0 σ] with ω hω h0 t
    have ht := hω t
    rw [h0, integral_neg] at ht
    simp only [lvrReplication_apply, lvrProcess_apply]
    linarith
  have harb : lvrArbGains hB P₀ σ V ≡ᵐ[Q]
      lvrProcess σ V (geometricBrownianMotion P₀ 0 σ B) := by
    filter_upwards [hdecomp] with ω hω t
    simp only [lvrArbGains_apply, hω t]
    ring
  refine ⟨hIto.locallyBrownianIntegrable_diff, hint, hdecomp, harb,
    isStronglyPredictable_lvrProcess σ V hGBM.isStronglyPredictable_X, fun hconc ↦ ⟨?_, ?_⟩⟩
  · intro t ω
    exact integral_nonneg fun s ↦
      lvrIntensity_nonneg (hconc _ (geometricBrownianMotion_pos hP₀ 0 σ B s ω))
  · filter_upwards [hint] with ω hω t₁ t₂ ht
    exact setIntegral_mono_set (hω t₂)
      (.of_forall fun s ↦ lvrIntensity_nonneg
        (hconc _ (geometricBrownianMotion_pos hP₀ 0 σ B s ω)))
      (Eventually.of_forall (Ioc_subset_Ioc_right ht))

/-- For a constant-product AMM (`0 < k`, `0 < P₀`), `lvrReplication` equals the initial pool value
plus the localized Itô integral of optimal risky reserves `(cpmmOptReserves k P_s).1` against
`σ * P_s dB_s`. -/
theorem lvrReplication_cpmmPoolValue {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {Q : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B Q)
    {k P₀ : ℝ} (hk : 0 < k) (hP₀ : 0 < P₀) (σ : ℝ) (t : ℝ≥0) (ω : Ω) :
    lvrReplication hB P₀ σ (cpmmPoolValue k) t ω =
      cpmmPoolValue k P₀ +
        hB.localItoIntegral (fun s ω' ↦
          (cpmmOptReserves k (geometricBrownianMotion P₀ 0 σ B s ω')).1 *
            (σ * geometricBrownianMotion P₀ 0 σ B s ω')) t ω := by
  rw [lvrReplication_apply]
  congr 2
  ext s ω'
  rw [deriv_cpmmPoolValue hk (geometricBrownianMotion_pos hP₀ 0 σ B s ω')]

/-- For a constant-product AMM (`0 < k`, `0 < P₀`), `lvrArbGains` equals
`V(P₀) + ∫_0^t x*(P_s) (σ P_s) dB_s - V(P_t)` with `x*(P_s) = (cpmmOptReserves k P_s).1`. -/
theorem lvrArbGains_cpmmPoolValue {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {Q : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B Q)
    {k P₀ : ℝ} (hk : 0 < k) (hP₀ : 0 < P₀) (σ : ℝ) (t : ℝ≥0) (ω : Ω) :
    lvrArbGains hB P₀ σ (cpmmPoolValue k) t ω =
      cpmmPoolValue k P₀ +
        hB.localItoIntegral (fun s ω' ↦
          (cpmmOptReserves k (geometricBrownianMotion P₀ 0 σ B s ω')).1 *
            (σ * geometricBrownianMotion P₀ 0 σ B s ω')) t ω -
        cpmmPoolValue k (geometricBrownianMotion P₀ 0 σ B t ω) := by
  rw [lvrArbGains_apply, lvrReplication_cpmmPoolValue hB hk hP₀]

/-- **Constant-product AMM $\mathrm{LVR}$ decomposition**: specializing unconditionally to
`V = cpmmPoolValue k` (`0 < k`, `0 < P₀`), the replication integrand equals
`(cpmmOptReserves k P_s).1 * (σ * P_s)`, `V(P_t) = R_t - LVR_t` and `ARB_t = LVR_t` hold up to
`Q`-indistinguishability, `LVR_t = ∫_0^t (σ ^ 2 / 4) * √(k * P_s) ds`, and `LVR` is everywhere
non-negative, `Q`-a.s. sample-path `Monotone`, and `ℱ`-strongly predictable. -/
theorem cpmm_lvr_decomposition {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {Q : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B Q)
    (hc : ∀ᵐ ω ∂Q, Continuous (fun t ↦ B t ω))
    (hBp : IsStronglyPredictable ℱ B)
    {k P₀ : ℝ} (hk : 0 < k) (hP₀ : 0 < P₀) (σ : ℝ) :
    (∀ t ω, lvrReplication hB P₀ σ (cpmmPoolValue k) t ω =
      cpmmPoolValue k P₀ +
        hB.localItoIntegral (fun s ω' ↦
          (cpmmOptReserves k (geometricBrownianMotion P₀ 0 σ B s ω')).1 *
            (σ * geometricBrownianMotion P₀ 0 σ B s ω')) t ω) ∧
    ((fun t ω ↦ cpmmPoolValue k (geometricBrownianMotion P₀ 0 σ B t ω)) ≡ᵐ[Q] fun t ω ↦
      lvrReplication hB P₀ σ (cpmmPoolValue k) t ω -
        lvrProcess σ (cpmmPoolValue k) (geometricBrownianMotion P₀ 0 σ B) t ω) ∧
    (lvrArbGains hB P₀ σ (cpmmPoolValue k) ≡ᵐ[Q]
      lvrProcess σ (cpmmPoolValue k) (geometricBrownianMotion P₀ 0 σ B)) ∧
    (∀ t ω, lvrProcess σ (cpmmPoolValue k) (geometricBrownianMotion P₀ 0 σ B) t ω =
      ∫ s in Ioc 0 t,
        (σ ^ 2 / 4) * Real.sqrt (k * geometricBrownianMotion P₀ 0 σ B s ω) ∂nnvolume) ∧
    (∀ t ω, 0 ≤ lvrProcess σ (cpmmPoolValue k) (geometricBrownianMotion P₀ 0 σ B) t ω) ∧
    (∀ᵐ ω ∂Q,
      Monotone (fun t ↦ lvrProcess σ (cpmmPoolValue k) (geometricBrownianMotion P₀ 0 σ B) t ω)) ∧
    IsStronglyPredictable ℱ
      (lvrProcess σ (cpmmPoolValue k) (geometricBrownianMotion P₀ 0 σ B)) := by
  obtain ⟨-, -, hdec, harb, hpred, hconc⟩ :=
    milionis_lvr_decomposition hB hc hBp hP₀ σ (contDiffOn_cpmmPoolValue hk)
  obtain ⟨hnn, hmono⟩ := hconc fun _ hP ↦ deriv2_cpmmPoolValue_nonpos hk hP
  refine ⟨lvrReplication_cpmmPoolValue hB hk hP₀ σ, hdec, harb, fun t ω ↦ ?_, hnn, hmono, hpred⟩
  rw [lvrProcess_apply]
  exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦
    lvrIntensity_cpmmPoolValue hk (geometricBrownianMotion_pos hP₀ 0 σ B s ω)

private lemma integrableOn_of_continuousOn_Icc {f : ℝ≥0 → ℝ} {T : ℝ≥0}
    (hf : ContinuousOn f (Icc 0 T)) :
    IntegrableOn f (Ioc 0 T) nnvolume := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine (integrableOn_const (C := C) (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top)).mono'
    (hf.mono Ioc_subset_Icc_self |>.aestronglyMeasurable measurableSet_Ioc)
    ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
      simpa only [Real.norm_eq_abs] using hC s ⟨zero_le, hs.2⟩)

/-- **Strict positivity of constant-product $\mathrm{LVR}$**: along any sample path `ω` on which
`B · ω` is continuous on `[0, t]`, if `0 < k`, `0 < P₀`, `σ ≠ 0`, and `0 < t`, then
`0 < lvrProcess σ (cpmmPoolValue k) (geometricBrownianMotion P₀ 0 σ B) t ω`. -/
theorem lvrProcess_cpmmPoolValue_pos {B : ℝ≥0 → Ω → ℝ} {k P₀ σ : ℝ} {t : ℝ≥0} {ω : Ω}
    (hk : 0 < k) (hP₀ : 0 < P₀) (hσ : σ ≠ 0) (ht : 0 < t)
    (hc : ContinuousOn (fun s ↦ B s ω) (Icc 0 t)) :
    0 < lvrProcess σ (cpmmPoolValue k) (geometricBrownianMotion P₀ 0 σ B) t ω := by
  let g : ℝ≥0 → ℝ := fun s ↦
    (σ ^ 2 / 4) * Real.sqrt (k * geometricBrownianMotion P₀ 0 σ B s ω)
  have hg_cont : ContinuousOn g (Icc 0 t) := by
    have hgbm_cont : ContinuousOn (fun s ↦ geometricBrownianMotion P₀ 0 σ B s ω) (Icc 0 t) := by
      simp_rw [geometricBrownianMotion_def]
      exact continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
        ((continuousOn_const.mul NNReal.continuous_coe.continuousOn).add
          (continuousOn_const.mul hc)))
    exact continuousOn_const.mul ((continuousOn_const.mul hgbm_cont).sqrt)
  obtain ⟨s₀, hs₀_mem, hs₀_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr ht.le⟩ hg_cont
  have hg_pos : 0 < g s₀ :=
    mul_pos (by positivity)
      (Real.sqrt_pos.mpr (mul_pos hk (geometricBrownianMotion_pos hP₀ 0 σ B s₀ ω)))
  have heq : lvrProcess σ (cpmmPoolValue k) (geometricBrownianMotion P₀ 0 σ B) t ω =
      ∫ s in Ioc 0 t, g s ∂nnvolume :=
    setIntegral_congr_fun measurableSet_Ioc fun s _ ↦
      lvrIntensity_cpmmPoolValue hk (geometricBrownianMotion_pos hP₀ 0 σ B s ω)
  rw [heq]
  calc (0 : ℝ) < (t : ℝ) * g s₀ := mul_pos (NNReal.coe_pos.mpr ht) hg_pos
    _ = ∫ _ in Ioc 0 t, g s₀ ∂nnvolume := by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc, tsub_zero,
          ENNReal.coe_toReal]
    _ ≤ ∫ s in Ioc 0 t, g s ∂nnvolume :=
        setIntegral_mono_on
          (integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top))
          (integrableOn_of_continuousOn_Icc hg_cont) measurableSet_Ioc
          fun s hs ↦ hs₀_min ⟨zero_le, hs.2⟩

/-- **Canonical Wiener-space witness for constant-product $\mathrm{LVR}$**: on
`(ℕ → C(unitInterval, ℝ), stdWienerInfinitePi)` with `P₀ = 1`, `k = 1`, and `σ = 1`, the
constant-product pool value satisfies the full continuous-time $\mathrm{LVR}$ decomposition and
`0 < lvrProcess 1 (cpmmPoolValue 1) (geometricBrownianMotion 1 0 1 B) 1 ω` holds for every sample
path `ω`. -/
theorem exists_cpmm_lvr_wiener_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (Q : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ Q) (ℱ : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → ℝ)
      (hB : IsFilteredPreBrownianReal ℱ B Q),
      Nontrivial Ω ∧ (∀ ω, Continuous (fun t ↦ B t ω)) ∧ IsStronglyPredictable ℱ B ∧
      ((fun t ω ↦ cpmmPoolValue 1 (geometricBrownianMotion 1 0 1 B t ω)) ≡ᵐ[Q] fun t ω ↦
        lvrReplication hB 1 1 (cpmmPoolValue 1) t ω -
          lvrProcess 1 (cpmmPoolValue 1) (geometricBrownianMotion 1 0 1 B) t ω) ∧
      (lvrArbGains hB 1 1 (cpmmPoolValue 1) ≡ᵐ[Q]
        lvrProcess 1 (cpmmPoolValue 1) (geometricBrownianMotion 1 0 1 B)) ∧
      (∀ ω, 0 < lvrProcess 1 (cpmmPoolValue 1) (geometricBrownianMotion 1 0 1 B) 1 ω) := by
  have hm : ∀ t, StronglyMeasurable (gluedWienerProcess t) :=
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  let ℱ := Filtration.natural gluedWienerProcess hm
  have hB := isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hm
  have hcB : ∀ ω, Continuous (fun t ↦ gluedWienerProcess t ω) := continuous_gluedWienerProcess
  have hBp : IsStronglyPredictable ℱ gluedWienerProcess :=
    (Filtration.stronglyAdapted_natural hm).isStronglyPredictable_of_continuous hcB
  obtain ⟨-, hdec, harb, -, -, -, -⟩ :=
    cpmm_lvr_decomposition hB (.of_forall hcB) hBp zero_lt_one zero_lt_one 1
  exact ⟨ℕ → C(unitInterval, ℝ), inferInstance, stdWienerInfinitePi, inferInstance,
    ℱ, gluedWienerProcess, hB,
    ⟨0, fun _ ↦ ContinuousMap.const unitInterval 1,
      fun h ↦ zero_ne_one (congrArg (fun f : ℕ → C(unitInterval, ℝ) ↦ f 0 0) h)⟩,
    hcB, hBp, hdec, harb, fun ω ↦
      lvrProcess_cpmmPoolValue_pos zero_lt_one zero_lt_one one_ne_zero zero_lt_one
        (hcB ω).continuousOn⟩

end StochasticLVR

/-! ### 3. LP LVR-Adjusted Inventory Dynamics -/

section LPAdjustedInventory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Liquidity provider $\mathrm{LVR}$-adjusted inventory `Ṽ^{LP} = V^{LP} - LVR`. -/
def lpAdjustedInventory (VLP LVR : ℝ) : ℝ :=
  VLP - LVR

@[simp, grind =]
theorem lpAdjustedInventory_def (VLP LVR : ℝ) :
    lpAdjustedInventory VLP LVR = VLP - LVR :=
  rfl

private lemma ae_integrableOn_lvrIntensity {Q : Measure Ω} {P_proc : ℝ≥0 → Ω → ℝ} {V : ℝ → ℝ}
    (σ : ℝ) (hV : ContDiffOn ℝ 2 V (Set.Ioi 0))
    (hP_cont : ∀ᵐ ω ∂Q, Continuous (fun t ↦ P_proc t ω))
    (hP_pos : ∀ᵐ ω ∂Q, ∀ t : ℝ≥0, 0 < P_proc t ω) :
    ∀ᵐ ω ∂Q, ∀ T : ℝ≥0,
      IntegrableOn (fun s ↦ lvrIntensity σ V (P_proc s ω)) (Ioc 0 T) nnvolume := by
  have hd2_cont : ContinuousOn (deriv (deriv V)) (Set.Ioi 0) :=
    (hV.deriv_of_isOpen isOpen_Ioi (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
      ).continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl
  filter_upwards [hP_cont, hP_pos] with ω hcω hpω T
  have hlvr_cont : Continuous (fun s ↦ lvrIntensity σ V (P_proc s ω)) := by
    simp_rw [lvrIntensity_def]
    exact (((continuous_const.mul (hcω.pow 2)).div_const 2).neg).mul
      (hd2_cont.comp_continuous hcω hpω)
  exact integrableOn_of_continuousOn_Icc hlvr_cont.continuousOn

/-- For `ContDiffOn ℝ 2 V (Set.Ioi 0)` and a strongly predictable, `Q`-a.s. continuous, `Q`-a.s.
positive spot price process `P_proc`, `lvrProcess σ V P_proc` is a continuous Brownian Itô process
with drift `fun t ω ↦ lvrIntensity σ V (P_proc t ω)` and zero diffusion. -/
theorem isItoProcess_lvrProcess {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {Q : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W Q)
    (hc : ∀ᵐ ω ∂Q, Continuous (fun t ↦ W t ω))
    (σ : ℝ) {V : ℝ → ℝ} (hV : ContDiffOn ℝ 2 V (Set.Ioi 0))
    {P_proc : ℝ≥0 → Ω → ℝ} (hP_pred : IsStronglyPredictable ℱ P_proc)
    (hP_cont : ∀ᵐ ω ∂Q, Continuous (fun t ↦ P_proc t ω))
    (hP_pos : ∀ᵐ ω ∂Q, ∀ t : ℝ≥0, 0 < P_proc t ω) :
    IsItoProcess ℱ W Q (lvrProcess σ V P_proc)
      (fun t ω ↦ lvrIntensity σ V (P_proc t ω)) 0 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hint := ae_integrableOn_lvrIntensity σ hV hP_cont hP_pos
  refine ⟨hW, hc, isStronglyPredictable_lvrProcess σ V hP_pred,
    hint.mono fun _ hi ↦ continuous_integral_Ioc_of_forall_integrable hi,
    isStronglyPredictable_lvrIntensity σ V hP_pred, hint,
    (locallyBrownianIntegrable_const_iff (P := Q)).mpr stronglyMeasurable_const, ?_⟩
  filter_upwards [hW.localItoIntegral_zero_indist hc] with ω h0 t
  simp [lvrProcess_apply, h0 t]

/-- **Differential dynamics of the LP $\mathrm{LVR}$-adjusted inventory**: subtracting
`lvrProcess σ V P_proc` from an LP inventory Itô process `IsItoProcess ℱ W Q VLP μV σV` yields an
`IsItoProcess` with drift `fun t ω ↦ μV t ω - lvrIntensity σ V (P_proc t ω)` and diffusion `σV`
($d\widetilde{V}_t^{LP} = dV_t^{LP} - \ell(P_t)\,dt$). -/
theorem IsItoProcess.sub_lvrProcess {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {Q : Measure Ω}
    {VLP μV σV : ℝ≥0 → Ω → ℝ} (hVLP : IsItoProcess ℱ W Q VLP μV σV)
    (σ : ℝ) {V : ℝ → ℝ} (hV : ContDiffOn ℝ 2 V (Set.Ioi 0))
    {P_proc : ℝ≥0 → Ω → ℝ} (hP_pred : IsStronglyPredictable ℱ P_proc)
    (hP_cont : ∀ᵐ ω ∂Q, Continuous (fun t ↦ P_proc t ω))
    (hP_pos : ∀ᵐ ω ∂Q, ∀ t : ℝ≥0, 0 < P_proc t ω) :
    IsItoProcess ℱ W Q (fun t ω ↦ lpAdjustedInventory (VLP t ω) (lvrProcess σ V P_proc t ω))
      (fun t ω ↦ μV t ω - lvrIntensity σ V (P_proc t ω)) σV := by
  have hint := ae_integrableOn_lvrIntensity σ hV hP_cont hP_pos
  refine ⟨hVLP.isFilteredPreBrownian, hVLP.ae_continuous_W,
    hVLP.isStronglyPredictable_X.sub (isStronglyPredictable_lvrProcess σ V hP_pred),
    by filter_upwards [hVLP.ae_continuous_X, hint] with _ hcV hi
       exact hcV.sub (continuous_integral_Ioc_of_forall_integrable hi),
    hVLP.stronglyPredictable_drift.sub (isStronglyPredictable_lvrIntensity σ V hP_pred),
    by filter_upwards [hVLP.ae_integrableOn_drift, hint] with _ i1 i2 T
       exact (i1 T).sub (i2 T),
    hVLP.locallyBrownianIntegrable_diff, ?_⟩
  filter_upwards [hVLP.eq_indist, hVLP.ae_integrableOn_drift, hint] with ω hV_eq iV iL t
  simp only [lpAdjustedInventory_def, lvrProcess_zero_time, sub_zero]
  rw [hV_eq t, lvrProcess_apply, integral_sub (iV t) (iL t)]
  ring

/-- Specialization of `IsItoProcess.sub_lvrProcess` when the external price process is a
risk-neutral geometric Brownian motion `geometricBrownianMotion P₀ 0 σ B` driven by an adapted a.s.
continuous process `B` (`0 < P₀`). -/
theorem IsItoProcess.sub_lvrProcess_riskNeutralGBM {ℱ : Filtration ℝ≥0 mΩ}
    {W B : ℝ≥0 → Ω → ℝ} {Q : Measure Ω} {VLP μV σV : ℝ≥0 → Ω → ℝ}
    (hVLP : IsItoProcess ℱ W Q VLP μV σV)
    {P₀ : ℝ} (hP₀ : 0 < P₀) (σ : ℝ) {V : ℝ → ℝ} (hV : ContDiffOn ℝ 2 V (Set.Ioi 0))
    (hBp : IsStronglyPredictable ℱ B)
    (hBc : ∀ᵐ ω ∂Q, Continuous (fun t ↦ B t ω)) :
    IsItoProcess ℱ W Q
      (fun t ω ↦ lpAdjustedInventory (VLP t ω)
        (lvrProcess σ V (geometricBrownianMotion P₀ 0 σ B) t ω))
      (fun t ω ↦ μV t ω - lvrIntensity σ V (geometricBrownianMotion P₀ 0 σ B t ω)) σV := by
  have hP_pred : IsStronglyPredictable ℱ (geometricBrownianMotion P₀ 0 σ B) := by
    simp_rw [funext₂ (geometricBrownianMotion_def P₀ 0 σ B)]
    have ht_pred : IsStronglyPredictable ℱ (fun (t : ℝ≥0) (_ : Ω) ↦ (0 - σ ^ 2 / 2) * (t : ℝ)) :=
      ((NNReal.continuous_coe.measurable.comp ℱ.measurable_fst_predictable).stronglyMeasurable
        ).const_mul _
    exact (Real.continuous_exp.comp_stronglyMeasurable (ht_pred.add (hBp.const_mul σ))).const_mul P₀
  have hP_cont : ∀ᵐ ω ∂Q, Continuous (fun t ↦ geometricBrownianMotion P₀ 0 σ B t ω) := by
    filter_upwards [hBc] with ω hcω
    simp_rw [geometricBrownianMotion_def]
    exact continuous_const.mul (Real.continuous_exp.comp
      ((continuous_const.mul NNReal.continuous_coe).add (continuous_const.mul hcω)))
  exact IsItoProcess.sub_lvrProcess hVLP σ hV hP_pred hP_cont
    (.of_forall fun ω t ↦ geometricBrownianMotion_pos hP₀ 0 σ B t ω)

end LPAdjustedInventory

end Papers.arxiv_2603_17539

end
end
