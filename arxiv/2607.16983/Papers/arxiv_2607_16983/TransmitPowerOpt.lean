module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyan Ma, Shahryar Zehtabi, Yinan Zou,
   Taejoon Kim, Christopher G. Brinton, "Transmit Coefficients and Receive Combining Vector
   Design for OTA-FL with Imperfect CSI", arXiv:2607.16983 (v1),
   https://arxiv.org/abs/2607.16983. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_16983/README.md. -/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Topology.Basic
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Topology.Defs.Filter

import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Order.Real

/-!
# Transmit Power Optimization and Water-Filling Solution

Formalization of the device-side transmit coefficient optimization subproblem and its closed-form
water-filling solution from Xiaoyan Ma, Shahryar Zehtabi, Yinan Zou, Taejoon Kim, and
Christopher G. Brinton, "Transmit Coefficients and Receive Combining Vector Design for OTA-FL with
Imperfect CSI", `arXiv:2607.16983v1`.

## Main declarations
- `deviceMSE`, `devicePowerMSE`, `phaseAlign`, `alignedCoeff`: complex transmit-coefficient
  MSE objective, phase-aligned power objective, and unit-modulus phase alignment map.
- `devicePowerMSE_le_deviceMSE`, `deviceMSE_alignedCoeff_eq`: phase-alignment reduction
  showing that matching transmit phases to `star (⟪b t, hHat t k⟫_ℂ)` minimizes MSE for any
  fixed power profile.
- `IsPowerScheduleFeasible`, `waterFillPower`, `totalWaterFillPower`: peak and average power
  constraints and water-filling power allocation as a function of the dual multiplier `rho`.
- `existsUnique_waterFillMultiplier`, `waterFillMultiplier_lt_explicit_bound`: existence,
  uniqueness, and explicit upper bound for the positive dual multiplier when the unconstrained
  peak-capped power sum exceeds `T * Pave`.
- `devicePowerMSE_le_of_multiplier`, `optimalPowerSchedule`,
  `optimalPowerSchedule_isPowerScheduleFeasible`, `theorem2_optimalPower_isMinOn`,
  `optimalTransmitCoeff`, `optimalTransmitCoeff_feasible`, `theorem2_optimalCoeff_isMinOn`:
  global optimality of the water-filling power schedule and phase-aligned transmit coefficients.
- `bisectionBounds`, `bisectionBounds_width`, `bisectionBounds_mem`,
  `totalWaterFillPower_bisectionBounds_mem`: 1-D bisection convergence.
- `exists_theorem2_case1_witness`, `exists_theorem2_case2_witness`: explicit `T = 2`
  non-vacuity witnesses for both slack and active average-power regimes.

## Source correspondence
- `main.tex` Section IV-A (`\label{sec:alternative}`, Problems
  `(P1.1)`–`(P1.2)`, Theorem 2) and Appendix B (`\label{Theorem2}`,
  KKT conditions `\label{stationary}`–`\label{Final_Sla2}`).

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2607_16983

section PhaseAlignment

/-- Device-level time-averaged MSE objective over `T` aggregation rounds as a function of
complex transmit coefficients `mu : Fin T → ℂ`, effective channel inner products
`z t = ⟪b t, hHat t k⟫_ℂ`, and CSI error penalties `c t = sigmaH2 * ‖b t‖ ^ 2`. -/
noncomputable def deviceMSE {T : ℕ} (z : Fin T → ℂ) (c : Fin T → ℝ) (mu : Fin T → ℂ) : ℝ :=
  ∑ t : Fin T, (‖z t * mu t - 1‖ ^ 2 + ‖mu t‖ ^ 2 * c t)

@[simp, grind =]
theorem deviceMSE_def {T : ℕ} (z : Fin T → ℂ) (c : Fin T → ℝ) (mu : Fin T → ℂ) :
    deviceMSE z c mu = ∑ t : Fin T, (‖z t * mu t - 1‖ ^ 2 + ‖mu t‖ ^ 2 * c t) :=
  rfl

/-- Phase-aligned device-level MSE objective over `T` aggregation rounds in terms of transmit
powers `P : Fin T → ℝ`, effective channel magnitudes `a t = ‖z t‖`, and CSI penalties `c t`. -/
noncomputable def devicePowerMSE {T : ℕ} (a c : Fin T → ℝ) (P : Fin T → ℝ) : ℝ :=
  ∑ t : Fin T, ((a t * Real.sqrt (P t) - 1) ^ 2 + P t * c t)

@[simp, grind =]
theorem devicePowerMSE_def {T : ℕ} (a c : Fin T → ℝ) (P : Fin T → ℝ) :
    devicePowerMSE a c P = ∑ t : Fin T, ((a t * Real.sqrt (P t) - 1) ^ 2 + P t * c t) :=
  rfl

/-- Unit-modulus phase-alignment factor `star z / ‖z‖` for an effective complex channel `z`,
defaulting to `1` when `z = 0`. -/
noncomputable def phaseAlign (z : ℂ) : ℂ :=
  if z = 0 then 1 else star z / (‖z‖ : ℂ)

@[grind =]
theorem phaseAlign_def (z : ℂ) :
    phaseAlign z = if z = 0 then 1 else star z / (‖z‖ : ℂ) :=
  rfl

/-- Phase-aligned complex transmit coefficient `Real.sqrt P * phaseAlign z` with power `P`
and phase conjugate to `z`. -/
noncomputable def alignedCoeff (P : ℝ) (z : ℂ) : ℂ :=
  (Real.sqrt P : ℂ) * phaseAlign z

@[simp, grind =]
theorem alignedCoeff_def (P : ℝ) (z : ℂ) :
    alignedCoeff P z = (Real.sqrt P : ℂ) * phaseAlign z :=
  rfl

/-- The phase-alignment factor `phaseAlign z` always has unit modulus. -/
@[simp]
theorem norm_phaseAlign (z : ℂ) : ‖phaseAlign z‖ = 1 := by
  rw [phaseAlign_def]
  split_ifs with hz
  · simp
  · have hnz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z), norm_star,
      div_self hnz]

/-- Multiplying `z` by `phaseAlign z` yields the non-negative real magnitude `(‖z‖ : ℂ)`. -/
@[simp]
theorem mul_phaseAlign (z : ℂ) : z * phaseAlign z = (‖z‖ : ℂ) := by
  rw [phaseAlign_def]
  split_ifs with hz
  · simp [hz]
  · have hnz : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    rw [Complex.star_def, mul_div_assoc', Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_pow, sq, mul_div_cancel_right₀ _ hnz]

/-- For non-negative `P`, the squared modulus of `alignedCoeff P z` equals `P`. -/
theorem norm_sq_alignedCoeff {P : ℝ} (hP : 0 ≤ P) (z : ℂ) :
    ‖alignedCoeff P z‖ ^ 2 = P := by
  rw [alignedCoeff_def, norm_mul, norm_phaseAlign, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg P), Real.sq_sqrt hP]

/-- Multiplying `z` by `alignedCoeff P z` yields the real product
`((‖z‖ * Real.sqrt P : ℝ) : ℂ)`. -/
theorem mul_alignedCoeff (P : ℝ) (z : ℂ) :
    z * alignedCoeff P z = ((‖z‖ * Real.sqrt P : ℝ) : ℂ) := by
  rw [alignedCoeff_def, mul_left_comm, mul_phaseAlign, Complex.ofReal_mul, mul_comm]

/-- Pointwise signal-misalignment lower bound: phase alignment minimizes `‖z * mu - 1‖ ^ 2`
among all `mu : ℂ` with fixed modulus `‖mu‖`. -/
theorem norm_sub_one_sq_ge_aligned (z mu : ℂ) :
    (‖z‖ * ‖mu‖ - 1) ^ 2 ≤ ‖z * mu - 1‖ ^ 2 := by
  have h1 : |‖z‖ * ‖mu‖ - 1| ≤ ‖z * mu - 1‖ := by
    simpa [norm_mul, norm_one] using abs_norm_sub_norm_le (z * mu) 1
  have h2 : |‖z‖ * ‖mu‖ - 1| ^ 2 ≤ ‖z * mu - 1‖ ^ 2 :=
    sq_le_sq' (by linarith [abs_nonneg (‖z‖ * ‖mu‖ - 1), norm_nonneg (z * mu - 1)]) h1
  simpa [sq_abs] using h2

/-- Phase-alignment reduction from complex transmit coefficients to transmit powers: replacing
`mu t` by its squared magnitude `P t = ‖mu t‖ ^ 2` never increases the device MSE objective. -/
theorem devicePowerMSE_le_deviceMSE {T : ℕ} (z : Fin T → ℂ) (c : Fin T → ℝ)
    (mu : Fin T → ℂ) :
    devicePowerMSE (fun t ↦ ‖z t‖) c (fun t ↦ ‖mu t‖ ^ 2) ≤ deviceMSE z c mu := by
  rw [devicePowerMSE_def, deviceMSE_def]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  rw [Real.sqrt_sq (norm_nonneg (mu t))]
  exact add_le_add_left (norm_sub_one_sq_ge_aligned (z t) (mu t)) _

/-- Exact objective equivalence on phase-aligned transmit coefficients: for any non-negative
power schedule `P`, evaluating `deviceMSE` at `alignedCoeff (P t) (z t)` equals
`devicePowerMSE (fun t ↦ ‖z t‖) c P`. -/
theorem deviceMSE_alignedCoeff_eq {T : ℕ} (z : Fin T → ℂ) (c : Fin T → ℝ)
    {P : Fin T → ℝ} (hP : ∀ t, 0 ≤ P t) :
    deviceMSE z c (fun t ↦ alignedCoeff (P t) (z t)) =
      devicePowerMSE (fun t ↦ ‖z t‖) c P := by
  rw [deviceMSE_def, devicePowerMSE_def]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [mul_alignedCoeff, norm_sq_alignedCoeff (hP t)]
  have hsub : ((‖z t‖ * Real.sqrt (P t) : ℝ) : ℂ) - 1 =
      ((‖z t‖ * Real.sqrt (P t) - 1 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hsub, Complex.norm_real, Real.norm_eq_abs, sq_abs]

end PhaseAlignment

section WaterFilling

/-- Feasibility predicate for a power schedule `P : Fin T → ℝ` under per-round peak power
constraint `0 ≤ P t ≤ Pmax` and average power constraint `(T : ℝ)⁻¹ * ∑ t, P t ≤ Pave`. -/
def IsPowerScheduleFeasible {T : ℕ} (Pmax Pave : ℝ) (P : Fin T → ℝ) : Prop :=
  (∀ t, 0 ≤ P t ∧ P t ≤ Pmax) ∧ (T : ℝ)⁻¹ * ∑ t : Fin T, P t ≤ Pave

@[simp, grind =]
theorem isPowerScheduleFeasible_def {T : ℕ} (Pmax Pave : ℝ) (P : Fin T → ℝ) :
    IsPowerScheduleFeasible Pmax Pave P ↔
      (∀ t, 0 ≤ P t ∧ P t ≤ Pmax) ∧ (T : ℝ)⁻¹ * ∑ t : Fin T, P t ≤ Pave :=
  Iff.rfl

private lemma sum_le_mul_of_inv_mul_le {T : ℕ} {S Pave : ℝ}
    (hS : S = 0 ∨ 0 < T) (h : (T : ℝ)⁻¹ * S ≤ Pave) :
    S ≤ (T : ℝ) * Pave := by
  rcases eq_or_ne T 0 with rfl | hT
  · rcases hS with rfl | hpos
    · simp
    · exact False.elim (Nat.lt_irrefl 0 hpos)
  · have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hT)
    calc
      S = (T : ℝ) * ((T : ℝ)⁻¹ * S) := by field_simp
      _ ≤ (T : ℝ) * Pave := mul_le_mul_of_nonneg_left h hTpos.le

private lemma inv_mul_le_of_sum_le {T : ℕ} {S Pave : ℝ}
    (hPave : 0 ≤ Pave) (h : S ≤ (T : ℝ) * Pave) :
    (T : ℝ)⁻¹ * S ≤ Pave := by
  rcases eq_or_ne T 0 with rfl | hT
  · simpa using hPave
  · have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hT)
    calc
      (T : ℝ)⁻¹ * S ≤ (T : ℝ)⁻¹ * ((T : ℝ) * Pave) :=
        mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hTpos.le)
      _ = Pave := by field_simp

/-- Closed-form water-filling power allocation `min ((a / (a ^ 2 + c + rho)) ^ 2) Pmax` for
effective channel magnitude `a`, CSI uncertainty penalty `c`, peak limit `Pmax`, and Lagrange
multiplier `rho`. -/
noncomputable def waterFillPower (a c Pmax rho : ℝ) : ℝ :=
  min ((a / (a ^ 2 + c + rho)) ^ 2) Pmax

@[simp, grind =]
theorem waterFillPower_def (a c Pmax rho : ℝ) :
    waterFillPower a c Pmax rho = min ((a / (a ^ 2 + c + rho)) ^ 2) Pmax :=
  rfl

/-- Total water-filling power allocated across `T` rounds at Lagrange multiplier `rho`. -/
noncomputable def totalWaterFillPower {T : ℕ} (a c : Fin T → ℝ) (Pmax rho : ℝ) : ℝ :=
  ∑ t : Fin T, waterFillPower (a t) (c t) Pmax rho

@[simp, grind =]
theorem totalWaterFillPower_def {T : ℕ} (a c : Fin T → ℝ) (Pmax rho : ℝ) :
    totalWaterFillPower a c Pmax rho = ∑ t : Fin T, waterFillPower (a t) (c t) Pmax rho :=
  rfl

/-- `waterFillPower` is non-negative whenever `0 ≤ Pmax`. -/
theorem waterFillPower_nonneg {a c Pmax rho : ℝ} (hPmax : 0 ≤ Pmax) :
    0 ≤ waterFillPower a c Pmax rho :=
  le_min (sq_nonneg _) hPmax

/-- `waterFillPower` never exceeds the peak power budget `Pmax`. -/
theorem waterFillPower_le_max (a c Pmax rho : ℝ) :
    waterFillPower a c Pmax rho ≤ Pmax :=
  min_le_right _ _

/-- `waterFillPower` is continuous on `[0, ∞)` in `rho` whenever `0 ≤ a` and `0 ≤ c`,
including at `(a, c, rho) = (0, 0, 0)`. -/
theorem continuousOn_waterFillPower {a c Pmax : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) :
    ContinuousOn (waterFillPower a c Pmax) (Set.Ici 0) := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hconst : waterFillPower 0 c Pmax = fun _ ↦ min 0 Pmax := by
      ext rho
      simp [waterFillPower_def]
    rw [hconst]
    exact continuousOn_const
  · have hden : ContinuousOn (fun rho : ℝ ↦ a ^ 2 + c + rho) (Set.Ici 0) :=
      (continuousOn_const.add continuousOn_const).add continuousOn_id
    have hne : ∀ rho ∈ Set.Ici (0 : ℝ), a ^ 2 + c + rho ≠ 0 := fun rho hrho ↦ by
      have hpos : 0 < a ^ 2 + c + rho := by
        have h1 : 0 < a ^ 2 := sq_pos_of_pos ha_pos
        have h2 : 0 ≤ rho := hrho
        linarith
      exact hpos.ne'
    exact ContinuousOn.inf ((continuousOn_const.div hden hne).pow 2) continuousOn_const

/-- `waterFillPower` is antitone on `[0, ∞)` in `rho` whenever `0 ≤ a` and `0 ≤ c`. -/
theorem antitoneOn_waterFillPower {a c Pmax : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) :
    AntitoneOn (waterFillPower a c Pmax) (Set.Ici 0) := by
  intro rho₁ hrho₁ rho₂ hrho₂ hle
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp [waterFillPower_def]
  · have hden1 : 0 < a ^ 2 + c + rho₁ := by
      have h1 : 0 < a ^ 2 := sq_pos_of_pos ha_pos
      have h2 : 0 ≤ rho₁ := hrho₁
      linarith
    have hden_le : a ^ 2 + c + rho₁ ≤ a ^ 2 + c + rho₂ := by linarith
    have hdiv : a / (a ^ 2 + c + rho₂) ≤ a / (a ^ 2 + c + rho₁) :=
      div_le_div_of_nonneg_left ha hden1 hden_le
    have hdiv_nonneg : 0 ≤ a / (a ^ 2 + c + rho₂) :=
      div_nonneg ha (hden1.le.trans hden_le)
    have hsq : (a / (a ^ 2 + c + rho₂)) ^ 2 ≤ (a / (a ^ 2 + c + rho₁)) ^ 2 := by
      gcongr
    exact min_le_min_right Pmax hsq

/-- As `rho → +∞`, `waterFillPower a c Pmax rho` converges to `0` whenever `0 ≤ Pmax`. -/
theorem tendsto_waterFillPower_atTop {a c Pmax : ℝ} (hPmax : 0 ≤ Pmax) :
    Filter.Tendsto (waterFillPower a c Pmax) Filter.atTop (nhds 0) := by
  have hden : Filter.Tendsto (fun rho : ℝ ↦ a ^ 2 + c + rho) Filter.atTop Filter.atTop :=
    tendsto_const_nhds.add_atTop Filter.tendsto_id
  have hinv : Filter.Tendsto (fun rho : ℝ ↦ (a ^ 2 + c + rho)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hden
  have hdiv : Filter.Tendsto (fun rho : ℝ ↦ a / (a ^ 2 + c + rho)) Filter.atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using tendsto_const_nhds.mul hinv
  have hsq :
      Filter.Tendsto (fun rho : ℝ ↦ (a / (a ^ 2 + c + rho)) ^ 2) Filter.atTop (nhds 0) := by
    simpa using hdiv.pow 2
  have hmin :
      Filter.Tendsto (waterFillPower a c Pmax) Filter.atTop (nhds (min 0 Pmax)) :=
    hsq.min tendsto_const_nhds
  rwa [min_eq_left hPmax] at hmin

/-- `totalWaterFillPower` is non-negative whenever `0 ≤ Pmax`. -/
theorem totalWaterFillPower_nonneg {T : ℕ} (a c : Fin T → ℝ) {Pmax : ℝ}
    (hPmax : 0 ≤ Pmax) (rho : ℝ) :
    0 ≤ totalWaterFillPower a c Pmax rho :=
  Finset.sum_nonneg fun _ _ ↦ waterFillPower_nonneg hPmax

/-- `totalWaterFillPower` is bounded above by `(T : ℝ) * Pmax`. -/
theorem totalWaterFillPower_le_mul_max {T : ℕ} (a c : Fin T → ℝ) (Pmax rho : ℝ) :
    totalWaterFillPower a c Pmax rho ≤ (T : ℝ) * Pmax := by
  rw [totalWaterFillPower_def]
  calc
    ∑ t : Fin T, waterFillPower (a t) (c t) Pmax rho
      ≤ ∑ _t : Fin T, Pmax := Finset.sum_le_sum fun t _ ↦ waterFillPower_le_max _ _ _ _
    _ = (T : ℝ) * Pmax := by simp

/-- `totalWaterFillPower` is continuous on `[0, ∞)` in `rho` when `0 ≤ a t` and `0 ≤ c t`. -/
theorem continuousOn_totalWaterFillPower {T : ℕ} {a c : Fin T → ℝ} (Pmax : ℝ)
    (hac : ∀ t, 0 ≤ a t ∧ 0 ≤ c t) :
    ContinuousOn (totalWaterFillPower a c Pmax) (Set.Ici 0) :=
  continuousOn_finsetSum Finset.univ fun t _ ↦
    continuousOn_waterFillPower (hac t).1 (hac t).2

/-- `totalWaterFillPower` is antitone on `[0, ∞)` in `rho` when `0 ≤ a t` and `0 ≤ c t`. -/
theorem antitoneOn_totalWaterFillPower {T : ℕ} {a c : Fin T → ℝ} (Pmax : ℝ)
    (hac : ∀ t, 0 ≤ a t ∧ 0 ≤ c t) :
    AntitoneOn (totalWaterFillPower a c Pmax) (Set.Ici 0) :=
  fun _ h1 _ h2 hle ↦
    Finset.sum_le_sum fun t _ ↦ antitoneOn_waterFillPower (hac t).1 (hac t).2 h1 h2 hle

/-- As `rho → +∞`, `totalWaterFillPower a c Pmax rho` converges to `0` when `0 ≤ Pmax`. -/
theorem tendsto_totalWaterFillPower_atTop {T : ℕ} (a c : Fin T → ℝ) {Pmax : ℝ}
    (hPmax : 0 ≤ Pmax) :
    Filter.Tendsto (totalWaterFillPower a c Pmax) Filter.atTop (nhds 0) := by
  have hsum :
      Filter.Tendsto (totalWaterFillPower a c Pmax) Filter.atTop (nhds (∑ _t : Fin T, (0 : ℝ))) :=
    tendsto_finsetSum Finset.univ fun t _ ↦ tendsto_waterFillPower_atTop hPmax
  simpa using hsum

private lemma waterFillPower_eq_zero_of_eq {a c Pmax rho₁ rho₂ : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hrho₁ : 0 ≤ rho₁) (hlt : rho₁ < rho₂)
    (heq : waterFillPower a c Pmax rho₂ = waterFillPower a c Pmax rho₁) :
    waterFillPower a c Pmax 0 = waterFillPower a c Pmax rho₁ := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp [waterFillPower_def]
  · set u : ℝ → ℝ := fun r ↦ (a / (a ^ 2 + c + r)) ^ 2
    have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha_pos
    have hden1 : 0 < a ^ 2 + c + rho₁ := by linarith
    have hden0 : 0 < a ^ 2 + c + 0 := by linarith
    have hu_lt : u rho₂ < u rho₁ := by
      have hdiv : a / (a ^ 2 + c + rho₂) < a / (a ^ 2 + c + rho₁) :=
        div_lt_div_of_pos_left ha_pos hden1 (by linarith)
      have hdiv_pos : 0 < a / (a ^ 2 + c + rho₂) :=
        div_pos ha_pos (by linarith)
      dsimp [u]
      gcongr
    have hPmax_le1 : Pmax ≤ u rho₁ := by
      by_contra hnot
      have hu_lt_max : u rho₁ < Pmax := lt_of_not_ge hnot
      have h1 : waterFillPower a c Pmax rho₁ = u rho₁ := min_eq_left hu_lt_max.le
      have h2 : waterFillPower a c Pmax rho₂ ≤ u rho₂ := min_le_left _ _
      linarith
    have hu1_le0 : u rho₁ ≤ u 0 := by
      have hdiv : a / (a ^ 2 + c + rho₁) ≤ a / (a ^ 2 + c + 0) :=
        div_le_div_of_nonneg_left ha hden0 (by linarith)
      have hdiv_nonneg : 0 ≤ a / (a ^ 2 + c + rho₁) :=
        div_nonneg ha hden1.le
      dsimp [u]
      gcongr
    have hPmax_le0 : Pmax ≤ u 0 := hPmax_le1.trans hu1_le0
    rw [waterFillPower_def, waterFillPower_def, min_eq_right hPmax_le0, min_eq_right hPmax_le1]

/-- Once `totalWaterFillPower a c Pmax rho₁` falls strictly below its value at `0`,
`totalWaterFillPower a c Pmax` is strictly decreasing for all `rho₂ > rho₁`. -/
theorem totalWaterFillPower_strictAnti_of_lt_zero {T : ℕ} {a c : Fin T → ℝ} (Pmax : ℝ)
    (hac : ∀ t, 0 ≤ a t ∧ 0 ≤ c t) {rho₁ rho₂ : ℝ} (hrho₁ : 0 ≤ rho₁) (hlt : rho₁ < rho₂)
    (hactive : totalWaterFillPower a c Pmax rho₁ < totalWaterFillPower a c Pmax 0) :
    totalWaterFillPower a c Pmax rho₂ < totalWaterFillPower a c Pmax rho₁ := by
  have hle : totalWaterFillPower a c Pmax rho₂ ≤ totalWaterFillPower a c Pmax rho₁ :=
    antitoneOn_totalWaterFillPower Pmax hac hrho₁ (hrho₁.trans hlt.le) hlt.le
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hterm_le : ∀ t ∈ (Finset.univ : Finset (Fin T)),
      waterFillPower (a t) (c t) Pmax rho₂ ≤ waterFillPower (a t) (c t) Pmax rho₁ :=
    fun t _ ↦ antitoneOn_waterFillPower (hac t).1 (hac t).2 hrho₁ (hrho₁.trans hlt.le) hlt.le
  have hterm_eq : ∀ t ∈ (Finset.univ : Finset (Fin T)),
      waterFillPower (a t) (c t) Pmax rho₂ = waterFillPower (a t) (c t) Pmax rho₁ :=
    (Finset.sum_eq_sum_iff_of_le hterm_le).mp heq
  have hzero_eq : totalWaterFillPower a c Pmax 0 = totalWaterFillPower a c Pmax rho₁ :=
    Finset.sum_congr rfl fun t ht ↦
      waterFillPower_eq_zero_of_eq (hac t).1 (hac t).2 hrho₁ hlt (hterm_eq t ht)
  linarith

/-- Existence and uniqueness of the positive water-filling Lagrange multiplier `rhoStar` when
the unconstrained peak-capped power sum at `rho = 0` strictly exceeds `T * Pave`. -/
theorem existsUnique_waterFillMultiplier {T : ℕ} {a c : Fin T → ℝ} {Pmax Pave : ℝ}
    (hT : 0 < T) (hPave : 0 < Pave) (hPmax : Pave ≤ Pmax)
    (hac : ∀ t, 0 ≤ a t ∧ 0 ≤ c t)
    (hslack : (T : ℝ) * Pave < totalWaterFillPower a c Pmax 0) :
    ∃! rhoStar : ℝ, 0 < rhoStar ∧ totalWaterFillPower a c Pmax rhoStar = (T : ℝ) * Pave := by
  set target : ℝ := (T : ℝ) * Pave
  have htarget_pos : 0 < target := mul_pos (Nat.cast_pos.mpr hT) hPave
  have hPmax_nonneg : 0 ≤ Pmax := hPave.le.trans hPmax
  have htend := tendsto_totalWaterFillPower_atTop a c hPmax_nonneg
  obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp (htend (Iio_mem_nhds htarget_pos))
  set R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hR_lt : totalWaterFillPower a c Pmax R < target := hR₀ R (le_max_left R₀ 1)
  have hcont : ContinuousOn (totalWaterFillPower a c Pmax) (Set.Icc 0 R) :=
    (continuousOn_totalWaterFillPower Pmax hac).mono Set.Icc_subset_Ici_self
  obtain ⟨rhoStar, hmem, hroot⟩ :=
    intermediate_value_Icc' hR_pos.le hcont ⟨hR_lt.le, hslack.le⟩
  have hrho_pos : 0 < rhoStar := by
    refine lt_of_le_of_ne hmem.1 fun hzero ↦ ?_
    rw [← hzero] at hroot
    linarith
  refine ⟨rhoStar, ⟨hrho_pos, hroot⟩, fun rho ⟨hrho_p, hrho_eq⟩ ↦ ?_⟩
  rcases lt_trichotomy rho rhoStar with hlt | rfl | hgt
  · have hlt_zero : totalWaterFillPower a c Pmax rho < totalWaterFillPower a c Pmax 0 := by
      linarith
    have hstrict :=
      totalWaterFillPower_strictAnti_of_lt_zero Pmax hac hrho_p.le hlt hlt_zero
    linarith
  · rfl
  · have hlt_zero : totalWaterFillPower a c Pmax rhoStar < totalWaterFillPower a c Pmax 0 := by
      linarith
    have hstrict :=
      totalWaterFillPower_strictAnti_of_lt_zero Pmax hac hrho_pos.le hgt hlt_zero
    linarith

end WaterFilling

section Optimality

private lemma waterFillPower_sq_sqrt_eq {a c Pmax rho : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hrho : 0 ≤ rho) (hPmax : 0 ≤ Pmax) :
    let uStar := min (a / (a ^ 2 + c + rho)) (Real.sqrt Pmax)
    waterFillPower a c Pmax rho = uStar ^ 2 ∧
      Real.sqrt (waterFillPower a c Pmax rho) = uStar := by
  intro uStar
  have hr_nonneg : 0 ≤ a / (a ^ 2 + c + rho) := by positivity
  have hs_nonneg : 0 ≤ Real.sqrt Pmax := Real.sqrt_nonneg Pmax
  have hu_nonneg : 0 ≤ uStar := le_min hr_nonneg hs_nonneg
  have hsq_min : waterFillPower a c Pmax rho = uStar ^ 2 := by
    rw [waterFillPower_def]
    rcases le_total (a / (a ^ 2 + c + rho)) (Real.sqrt Pmax) with hrs | hsr
    · have hsq : (a / (a ^ 2 + c + rho)) ^ 2 ≤ Pmax := by
        calc
          (a / (a ^ 2 + c + rho)) ^ 2 ≤ Real.sqrt Pmax ^ 2 := by gcongr
          _ = Pmax := Real.sq_sqrt hPmax
      dsimp [uStar]
      rw [min_eq_left hsq, min_eq_left hrs]
    · have hsq : Pmax ≤ (a / (a ^ 2 + c + rho)) ^ 2 := by
        calc
          Pmax = Real.sqrt Pmax ^ 2 := (Real.sq_sqrt hPmax).symm
          _ ≤ (a / (a ^ 2 + c + rho)) ^ 2 := by gcongr
      dsimp [uStar]
      rw [min_eq_right hsq, min_eq_right hsr]
      exact (Real.sq_sqrt hPmax).symm
  refine ⟨hsq_min, ?_⟩
  rw [hsq_min, Real.sqrt_sq hu_nonneg]

private lemma pointwise_lagrangian_le {a c Pmax rho P : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hrho : 0 ≤ rho) (hP0 : 0 ≤ P) (hPmax : P ≤ Pmax) :
    (a * Real.sqrt (waterFillPower a c Pmax rho) - 1) ^ 2 +
        (c + rho) * waterFillPower a c Pmax rho ≤
      (a * Real.sqrt P - 1) ^ 2 + (c + rho) * P := by
  have hPmax0 : 0 ≤ Pmax := hP0.trans hPmax
  obtain ⟨hPStar_sq, hPStar_sqrt⟩ := waterFillPower_sq_sqrt_eq ha hc hrho hPmax0
  set r : ℝ := a / (a ^ 2 + c + rho)
  set s : ℝ := Real.sqrt Pmax
  set uStar : ℝ := min r s
  set u : ℝ := Real.sqrt P
  have hu_le : u ≤ s := Real.sqrt_le_sqrt hPmax
  rw [hPStar_sqrt, hPStar_sq, ← Real.sq_sqrt hP0]
  change (a * uStar - 1) ^ 2 + (c + rho) * uStar ^ 2 ≤ (a * u - 1) ^ 2 + (c + rho) * u ^ 2
  set D : ℝ := a ^ 2 + c + rho
  have hD_nonneg : 0 ≤ D := by positivity
  rcases eq_or_lt_of_le hD_nonneg with hD0 | hDpos
  · have ha0 : a = 0 := by nlinarith [sq_nonneg a]
    have hc0 : c = 0 := by nlinarith [sq_nonneg a]
    have hrho0 : rho = 0 := by nlinarith [sq_nonneg a]
    simp [ha0, hc0, hrho0]
  · have hDr : D * r = a := mul_div_cancel₀ a hDpos.ne'
    have hcomp : ∀ x : ℝ,
        (a * x - 1) ^ 2 + (c + rho) * x ^ 2 = D * (x - r) ^ 2 + (1 - D * r ^ 2) := fun x ↦ by
      calc
        (a * x - 1) ^ 2 + (c + rho) * x ^ 2
          = (a ^ 2 + c + rho) * x ^ 2 - 2 * a * x + 1 := by ring
        _ = D * x ^ 2 - 2 * (D * r) * x + 1 := by rw [hDr]
        _ = D * (x - r) ^ 2 + (1 - D * r ^ 2) := by ring
    rw [hcomp uStar, hcomp u]
    have hdiff_sq : (uStar - r) ^ 2 ≤ (u - r) ^ 2 := by
      rcases le_total r s with hrs | hsr
      · simp [uStar, min_eq_left hrs, sq_nonneg]
      · have h1 : 0 ≤ r - s := sub_nonneg.mpr hsr
        have h2 : r - s ≤ r - u := sub_le_sub_left hu_le r
        have hsq : (r - s) ^ 2 ≤ (r - u) ^ 2 := by gcongr
        dsimp [uStar]
        rw [min_eq_right hsr]
        calc
          (s - r) ^ 2 = (r - s) ^ 2 := by ring
          _ ≤ (r - u) ^ 2 := hsq
          _ = (u - r) ^ 2 := by ring
    nlinarith

/-- Global optimality from a dual multiplier `rhoStar ≥ 0`: if `rhoStar` satisfies either the
slack condition (`rhoStar = 0` and `totalWaterFillPower ≤ T * Pave`) or the active equality
(`totalWaterFillPower = T * Pave`), then `waterFillPower ... rhoStar` minimizes `devicePowerMSE`
over all feasible power schedules `P`. -/
theorem devicePowerMSE_le_of_multiplier {T : ℕ} {a c : Fin T → ℝ}
    {Pmax Pave rhoStar : ℝ} {P : Fin T → ℝ}
    (hac : ∀ t, 0 ≤ a t ∧ 0 ≤ c t) (hrho : 0 ≤ rhoStar)
    (hP : IsPowerScheduleFeasible Pmax Pave P)
    (hmult : (rhoStar = 0 ∧ totalWaterFillPower a c Pmax 0 ≤ (T : ℝ) * Pave) ∨
      totalWaterFillPower a c Pmax rhoStar = (T : ℝ) * Pave) :
    devicePowerMSE a c (fun t ↦ waterFillPower (a t) (c t) Pmax rhoStar) ≤
      devicePowerMSE a c P := by
  set PStar : Fin T → ℝ := fun t ↦ waterFillPower (a t) (c t) Pmax rhoStar
  have hlag : ∀ t : Fin T,
      ((a t * Real.sqrt (PStar t) - 1) ^ 2 + PStar t * c t) + rhoStar * PStar t ≤
        ((a t * Real.sqrt (P t) - 1) ^ 2 + P t * c t) + rhoStar * P t := fun t ↦ by
    have hpt := pointwise_lagrangian_le (hac t).1 (hac t).2 hrho (hP.1 t).1 (hP.1 t).2
    linarith
  have hsum_lag :
      devicePowerMSE a c PStar + rhoStar * (∑ t : Fin T, PStar t) ≤
        devicePowerMSE a c P + rhoStar * (∑ t : Fin T, P t) := by
    rw [devicePowerMSE_def, devicePowerMSE_def, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun t _ ↦ hlag t
  have hslack_ineq : rhoStar * (∑ t : Fin T, P t) ≤ rhoStar * (∑ t : Fin T, PStar t) := by
    rcases hmult with ⟨rfl, _⟩ | hactive
    · simp
    · have hsum_P : ∑ t : Fin T, P t ≤ (T : ℝ) * Pave := by
        rcases eq_or_ne T 0 with rfl | hT
        · simp
        · exact sum_le_mul_of_inv_mul_le (Or.inr (Nat.pos_of_ne_zero hT)) hP.2
      have hsum_PStar : ∑ t : Fin T, PStar t = (T : ℝ) * Pave := by
        simpa [PStar, totalWaterFillPower_def] using hactive
      rw [hsum_PStar]
      exact mul_le_mul_of_nonneg_left hsum_P hrho
  linarith

/-- Optimal closed-form water-filling power schedule over `T` rounds:
- `0` when `Pave ≤ 0`;
- `waterFillPower (a t) (c t) Pmax 0` when the peak-capped total power at `rho = 0` is at most
  `T * Pave`;
- `waterFillPower (a t) (c t) Pmax rhoStar` for the unique positive dual multiplier `rhoStar`
  solving `totalWaterFillPower a c Pmax rhoStar = T * Pave` when `(T : ℝ) * Pave` is exceeded. -/
noncomputable def optimalPowerSchedule {T : ℕ} (a c : Fin T → ℝ) (Pmax Pave : ℝ) :
    Fin T → ℝ :=
  if hPave : Pave ≤ 0 then fun _ ↦ 0
  else if hcond : totalWaterFillPower a c Pmax 0 ≤ (T : ℝ) * Pave then
    fun t ↦ waterFillPower (a t) (c t) Pmax 0
  else if h : 0 < T ∧ Pave ≤ Pmax ∧ (∀ t, 0 ≤ a t ∧ 0 ≤ c t) then
    let rhoStar := Classical.choose
      (existsUnique_waterFillMultiplier h.1 (lt_of_not_ge hPave) h.2.1 h.2.2
        (lt_of_not_ge hcond)).exists
    fun t ↦ waterFillPower (a t) (c t) Pmax rhoStar
  else fun _ ↦ 0

@[grind =]
theorem optimalPowerSchedule_def {T : ℕ} (a c : Fin T → ℝ) (Pmax Pave : ℝ) :
    optimalPowerSchedule a c Pmax Pave =
      if hPave : Pave ≤ 0 then fun _ ↦ 0
      else if hcond : totalWaterFillPower a c Pmax 0 ≤ (T : ℝ) * Pave then
        fun t ↦ waterFillPower (a t) (c t) Pmax 0
      else if h : 0 < T ∧ Pave ≤ Pmax ∧ (∀ t, 0 ≤ a t ∧ 0 ≤ c t) then
        let rhoStar := Classical.choose
          (existsUnique_waterFillMultiplier h.1 (lt_of_not_ge hPave) h.2.1 h.2.2
            (lt_of_not_ge hcond)).exists
        fun t ↦ waterFillPower (a t) (c t) Pmax rhoStar
      else fun _ ↦ 0 :=
  rfl

/-- Unfolding lemma for `optimalPowerSchedule` when `Pave ≤ 0` (zero transmit power). -/
@[simp]
theorem optimalPowerSchedule_of_nonpos {T : ℕ} (a c : Fin T → ℝ) (Pmax : ℝ) {Pave : ℝ}
    (hPave : Pave ≤ 0) :
    optimalPowerSchedule a c Pmax Pave = fun _ ↦ 0 := by
  rw [optimalPowerSchedule_def]
  split_ifs
  rfl

/-- Unfolding lemma for `optimalPowerSchedule` in Case 1 (slack or tight average power at
`rho = 0`, with `0 < Pave`). -/
theorem optimalPowerSchedule_of_slack {T : ℕ} (a c : Fin T → ℝ) {Pmax Pave : ℝ}
    (hPave : 0 < Pave) (hcond : totalWaterFillPower a c Pmax 0 ≤ (T : ℝ) * Pave) :
    optimalPowerSchedule a c Pmax Pave = fun t ↦ waterFillPower (a t) (c t) Pmax 0 := by
  rw [optimalPowerSchedule_def]
  split_ifs with h1
  · exact False.elim (not_le_of_gt hPave h1)
  · rfl

/-- Unfolding lemma for `optimalPowerSchedule` in Case 2 (active average power constraint
requiring `rhoStar > 0`). -/
theorem optimalPowerSchedule_of_active {T : ℕ} (a c : Fin T → ℝ) {Pmax Pave rhoStar : ℝ}
    (hT : 0 < T) (hPave : 0 < Pave) (hPmax : Pave ≤ Pmax)
    (hac : ∀ t, 0 ≤ a t ∧ 0 ≤ c t)
    (hslack : (T : ℝ) * Pave < totalWaterFillPower a c Pmax 0)
    (hrho : 0 < rhoStar) (hroot : totalWaterFillPower a c Pmax rhoStar = (T : ℝ) * Pave) :
    optimalPowerSchedule a c Pmax Pave =
      fun t ↦ waterFillPower (a t) (c t) Pmax rhoStar := by
  rw [optimalPowerSchedule_def]
  split_ifs with h1 h2 h3
  · exact False.elim (not_le_of_gt hPave h1)
  · exact False.elim (not_le_of_gt hslack h2)
  · have huniq := existsUnique_waterFillMultiplier hT hPave hPmax hac hslack
    set rhoChosen := Classical.choose huniq.exists
    have hspec := Classical.choose_spec huniq.exists
    have heq : rhoChosen = rhoStar := huniq.unique hspec ⟨hrho, hroot⟩
    rw [heq]
  · exact False.elim (h3 ⟨hT, hPmax, hac⟩)

/-- Feasibility of `optimalPowerSchedule` under `0 ≤ Pave`, `Pave ≤ Pmax`, and non-negative
channel/CSI parameters `a, c`. -/
theorem optimalPowerSchedule_isPowerScheduleFeasible {T : ℕ} {a c : Fin T → ℝ}
    {Pmax Pave : ℝ} (hPave : 0 ≤ Pave) (hPmax : Pave ≤ Pmax)
    (hac : ∀ t, 0 ≤ a t ∧ 0 ≤ c t) :
    IsPowerScheduleFeasible Pmax Pave (optimalPowerSchedule a c Pmax Pave) := by
  have hPmax0 : 0 ≤ Pmax := hPave.trans hPmax
  rw [optimalPowerSchedule_def]
  split_ifs with hPave0 hcond hvalid
  · refine ⟨fun _ ↦ ⟨le_rfl, hPmax0⟩, ?_⟩
    simpa using hPave
  · refine ⟨fun t ↦ ⟨waterFillPower_nonneg hPmax0, waterFillPower_le_max _ _ _ _⟩, ?_⟩
    exact inv_mul_le_of_sum_le hPave hcond
  · set rhoStar := Classical.choose
      (existsUnique_waterFillMultiplier hvalid.1 (lt_of_not_ge hPave0) hvalid.2.1 hvalid.2.2
        (lt_of_not_ge hcond)).exists
    have hspec := Classical.choose_spec
      (existsUnique_waterFillMultiplier hvalid.1 (lt_of_not_ge hPave0) hvalid.2.1 hvalid.2.2
        (lt_of_not_ge hcond)).exists
    refine ⟨fun t ↦ ⟨waterFillPower_nonneg hPmax0, waterFillPower_le_max _ _ _ _⟩, ?_⟩
    exact inv_mul_le_of_sum_le hPave hspec.2.le
  · exfalso
    have hPave_pos : 0 < Pave := lt_of_not_ge hPave0
    have hslack : (T : ℝ) * Pave < totalWaterFillPower a c Pmax 0 := lt_of_not_ge hcond
    rcases eq_or_ne T 0 with rfl | hT
    · simp at hslack
    · exact hvalid ⟨Nat.pos_of_ne_zero hT, hPmax, hac⟩

/-- Power-domain global optimality: `optimalPowerSchedule a c Pmax Pave` achieves the global
minimum of `devicePowerMSE a c` over all feasible power schedules `P`. -/
theorem theorem2_optimalPower_isMinOn {T : ℕ} {a c : Fin T → ℝ} {Pmax Pave : ℝ}
    {P : Fin T → ℝ} (hac : ∀ t, 0 ≤ a t ∧ 0 ≤ c t)
    (hP : IsPowerScheduleFeasible Pmax Pave P) :
    devicePowerMSE a c (optimalPowerSchedule a c Pmax Pave) ≤ devicePowerMSE a c P := by
  rcases eq_or_ne T 0 with rfl | hT
  · simp
  · have hTpos : 0 < T := Nat.pos_of_ne_zero hT
    have ht0 : Fin T := ⟨0, hTpos⟩
    have hPmax0 : 0 ≤ Pmax := (hP.1 ht0).1.trans (hP.1 ht0).2
    have hsumP_nonneg : 0 ≤ ∑ t : Fin T, P t :=
      Finset.sum_nonneg fun t _ ↦ (hP.1 t).1
    have hPave0 : 0 ≤ Pave :=
      (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg T)) hsumP_nonneg).trans hP.2
    rw [optimalPowerSchedule_def]
    split_ifs with hPave_le hcond hvalid
    · have hPave_eq : Pave = 0 := le_antisymm hPave_le hPave0
      have hsumP_le : ∑ t : Fin T, P t ≤ 0 := by
        have h := sum_le_mul_of_inv_mul_le (Or.inr hTpos) hP.2
        simpa [hPave_eq] using h
      have hsumP_eq : ∑ t : Fin T, P t = 0 := le_antisymm hsumP_le hsumP_nonneg
      have hP_zero : ∀ t ∈ (Finset.univ : Finset (Fin T)), P t = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun t _ ↦ (hP.1 t).1).mp hsumP_eq
      have hfun_eq : (fun _ : Fin T ↦ (0 : ℝ)) = P := by
        ext t
        exact (hP_zero t (Finset.mem_univ t)).symm
      rw [hfun_eq]
    · exact devicePowerMSE_le_of_multiplier hac le_rfl hP (Or.inl ⟨rfl, hcond⟩)
    · set rhoStar := Classical.choose
        (existsUnique_waterFillMultiplier hvalid.1 (lt_of_not_ge hPave_le) hvalid.2.1 hvalid.2.2
          (lt_of_not_ge hcond)).exists
      have hspec := Classical.choose_spec
        (existsUnique_waterFillMultiplier hvalid.1 (lt_of_not_ge hPave_le) hvalid.2.1 hvalid.2.2
          (lt_of_not_ge hcond)).exists
      exact devicePowerMSE_le_of_multiplier hac hspec.1.le hP (Or.inr hspec.2)
    · exfalso
      have hslack : (T : ℝ) * Pave < totalWaterFillPower a c Pmax 0 := lt_of_not_ge hcond
      have hle_max := totalWaterFillPower_le_mul_max a c Pmax 0
      have hTreal : (0 : ℝ) < T := Nat.cast_pos.mpr hTpos
      have hPave_le_max : Pave ≤ Pmax := by nlinarith
      exact hvalid ⟨hTpos, hPave_le_max, hac⟩

/-- Optimal complex transmit coefficients combining `optimalPowerSchedule` with `phaseAlign`. -/
noncomputable def optimalTransmitCoeff {T : ℕ} (z : Fin T → ℂ) (c : Fin T → ℝ)
    (Pmax Pave : ℝ) : Fin T → ℂ :=
  fun t ↦ alignedCoeff (optimalPowerSchedule (fun s ↦ ‖z s‖) c Pmax Pave t) (z t)

@[simp, grind =]
theorem optimalTransmitCoeff_def {T : ℕ} (z : Fin T → ℂ) (c : Fin T → ℝ)
    (Pmax Pave : ℝ) :
    optimalTransmitCoeff z c Pmax Pave =
      fun t ↦ alignedCoeff (optimalPowerSchedule (fun s ↦ ‖z s‖) c Pmax Pave t) (z t) :=
  rfl

/-- Feasibility of `optimalTransmitCoeff` under per-round peak and time-averaged power limits. -/
theorem optimalTransmitCoeff_feasible {T : ℕ} (z : Fin T → ℂ) {c : Fin T → ℝ}
    {Pmax Pave : ℝ} (hc : ∀ t, 0 ≤ c t) (hPave : 0 ≤ Pave) (hPmax : Pave ≤ Pmax) :
    (∀ t, ‖optimalTransmitCoeff z c Pmax Pave t‖ ^ 2 ≤ Pmax) ∧
      (T : ℝ)⁻¹ * ∑ t : Fin T, ‖optimalTransmitCoeff z c Pmax Pave t‖ ^ 2 ≤ Pave := by
  have hac : ∀ t, 0 ≤ ‖z t‖ ∧ 0 ≤ c t := fun t ↦ ⟨norm_nonneg (z t), hc t⟩
  have hfeas := optimalPowerSchedule_isPowerScheduleFeasible hPave hPmax hac
  have hsq : ∀ t, ‖optimalTransmitCoeff z c Pmax Pave t‖ ^ 2 =
      optimalPowerSchedule (fun s ↦ ‖z s‖) c Pmax Pave t :=
    fun t ↦ norm_sq_alignedCoeff (hfeas.1 t).1 (z t)
  simp_rw [hsq]
  exact ⟨fun t ↦ (hfeas.1 t).2, hfeas.2⟩

/-- Complex transmit-coefficient global optimality: `optimalTransmitCoeff` minimizes `deviceMSE z c`
over all complex transmit coefficient profiles `mu` satisfying the per-round peak power and
time-averaged power constraints. -/
theorem theorem2_optimalCoeff_isMinOn {T : ℕ} {z : Fin T → ℂ} {c : Fin T → ℝ}
    {Pmax Pave : ℝ} {mu : Fin T → ℂ} (hc : ∀ t, 0 ≤ c t)
    (hmax : ∀ t, ‖mu t‖ ^ 2 ≤ Pmax)
    (havg : (T : ℝ)⁻¹ * ∑ t : Fin T, ‖mu t‖ ^ 2 ≤ Pave) :
    deviceMSE z c (optimalTransmitCoeff z c Pmax Pave) ≤ deviceMSE z c mu := by
  have hac : ∀ t, 0 ≤ ‖z t‖ ∧ 0 ≤ c t := fun t ↦ ⟨norm_nonneg (z t), hc t⟩
  set P : Fin T → ℝ := fun t ↦ ‖mu t‖ ^ 2
  have hP_feas : IsPowerScheduleFeasible Pmax Pave P :=
    ⟨fun t ↦ ⟨sq_nonneg (‖mu t‖), hmax t⟩, havg⟩
  have hPstar_nonneg : ∀ t, 0 ≤ optimalPowerSchedule (fun s ↦ ‖z s‖) c Pmax Pave t := by
    rcases eq_or_ne T 0 with rfl | hT
    · intro t
      exact Fin.elim0 t
    · have hTpos : 0 < T := Nat.pos_of_ne_zero hT
      have ht0 : Fin T := ⟨0, hTpos⟩
      have hPmax0 : 0 ≤ Pmax := (hP_feas.1 ht0).1.trans (hP_feas.1 ht0).2
      intro t
      rw [optimalPowerSchedule_def]
      split_ifs
      · exact le_rfl
      · exact waterFillPower_nonneg hPmax0
      · exact waterFillPower_nonneg hPmax0
      · exact le_rfl
  calc
    deviceMSE z c (optimalTransmitCoeff z c Pmax Pave)
      = devicePowerMSE (fun t ↦ ‖z t‖) c
          (optimalPowerSchedule (fun s ↦ ‖z s‖) c Pmax Pave) :=
        deviceMSE_alignedCoeff_eq z c hPstar_nonneg
    _ ≤ devicePowerMSE (fun t ↦ ‖z t‖) c P :=
        theorem2_optimalPower_isMinOn hac hP_feas
    _ ≤ deviceMSE z c mu :=
        devicePowerMSE_le_deviceMSE z c mu

end Optimality

section Bisection

/-- `n`-step one-dimensional bisection interval `(lo_n, hi_n)` for locating a root of an
antitone function `f : ℝ → ℝ` equal to `target` inside `[lo, hi]`. -/
noncomputable def bisectionBounds (f : ℝ → ℝ) (target lo hi : ℝ) (n : ℕ) : ℝ × ℝ :=
  Nat.rec (motive := fun _ ↦ ℝ × ℝ) (lo, hi)
    (fun _ b ↦
      let mid := (b.1 + b.2) / 2
      if target ≤ f mid then (mid, b.2) else (b.1, mid))
    n

theorem bisectionBounds_def (f : ℝ → ℝ) (target lo hi : ℝ) (n : ℕ) :
    bisectionBounds f target lo hi n =
      Nat.rec (motive := fun _ ↦ ℝ × ℝ) (lo, hi)
        (fun _ b ↦
          let mid := (b.1 + b.2) / 2
          if target ≤ f mid then (mid, b.2) else (b.1, mid))
        n :=
  rfl

@[simp, grind =]
theorem bisectionBounds_zero (f : ℝ → ℝ) (target lo hi : ℝ) :
    bisectionBounds f target lo hi 0 = (lo, hi) :=
  rfl

@[simp, grind =]
theorem bisectionBounds_succ (f : ℝ → ℝ) (target lo hi : ℝ) (n : ℕ) :
    bisectionBounds f target lo hi (n + 1) =
      let b := bisectionBounds f target lo hi n
      let mid := (b.1 + b.2) / 2
      if target ≤ f mid then (mid, b.2) else (b.1, mid) :=
  rfl

/-- After `n` bisection steps on `[lo, hi]`, the interval width halves geometrically as
`(hi - lo) / 2 ^ n`. -/
theorem bisectionBounds_width (f : ℝ → ℝ) (target lo hi : ℝ) (n : ℕ) :
    (bisectionBounds f target lo hi n).2 - (bisectionBounds f target lo hi n).1 =
      (hi - lo) / 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [bisectionBounds_succ]
    dsimp only
    split_ifs
    · calc
        (bisectionBounds f target lo hi n).2 -
            ((bisectionBounds f target lo hi n).1 + (bisectionBounds f target lo hi n).2) / 2
          = ((bisectionBounds f target lo hi n).2 -
              (bisectionBounds f target lo hi n).1) / 2 := by ring
        _ = ((hi - lo) / 2 ^ n) / 2 := by rw [ih]
        _ = (hi - lo) / 2 ^ (n + 1) := by rw [pow_succ, div_div]
    · calc
        ((bisectionBounds f target lo hi n).1 + (bisectionBounds f target lo hi n).2) / 2 -
            (bisectionBounds f target lo hi n).1
          = ((bisectionBounds f target lo hi n).2 -
              (bisectionBounds f target lo hi n).1) / 2 := by ring
        _ = ((hi - lo) / 2 ^ n) / 2 := by rw [ih]
        _ = (hi - lo) / 2 ^ (n + 1) := by rw [pow_succ, div_div]

/-- Bisection invariant: if `rhoStar ∈ [lo, hi]` separates values strictly above `target` to
its left from values strictly below `target` to its right, then `rhoStar` remains inside
`bisectionBounds f target lo hi n` for every `n : ℕ`. -/
theorem bisectionBounds_mem {f : ℝ → ℝ} {target lo hi rhoStar : ℝ}
    (hleft : ∀ x ∈ Set.Icc lo hi, x < rhoStar → target < f x)
    (hright : ∀ x ∈ Set.Icc lo hi, rhoStar < x → f x < target)
    (hrho : rhoStar ∈ Set.Icc lo hi) (n : ℕ) :
    rhoStar ∈ Set.Icc (bisectionBounds f target lo hi n).1
      (bisectionBounds f target lo hi n).2 := by
  have hsub : ∀ k : ℕ,
      Set.Icc (bisectionBounds f target lo hi k).1
        (bisectionBounds f target lo hi k).2 ⊆ Set.Icc lo hi ∧
      rhoStar ∈ Set.Icc (bisectionBounds f target lo hi k).1
        (bisectionBounds f target lo hi k).2 := by
    intro k
    induction k with
    | zero => exact ⟨Set.Subset.rfl, hrho⟩
    | succ k ih =>
      rcases ih with ⟨hsub_k, hmem_k⟩
      set b := bisectionBounds f target lo hi k
      set mid := (b.1 + b.2) / 2
      have hmid_mem_k : mid ∈ Set.Icc b.1 b.2 := by
        have hle : b.1 ≤ b.2 := hmem_k.1.trans hmem_k.2
        dsimp [mid]
        exact ⟨by linarith, by linarith⟩
      have hmid_mem : mid ∈ Set.Icc lo hi := hsub_k hmid_mem_k
      rw [bisectionBounds_succ]
      dsimp only
      split_ifs with hcond
      · refine ⟨fun x hx ↦ hsub_k ⟨hmid_mem_k.1.trans hx.1, hx.2⟩, ⟨?_, hmem_k.2⟩⟩
        by_contra hlt
        exact absurd (hright mid hmid_mem (lt_of_not_ge hlt)) (not_lt_of_ge hcond)
      · refine ⟨fun x hx ↦ hsub_k ⟨hx.1, hx.2.trans hmid_mem_k.2⟩, ⟨hmem_k.1, ?_⟩⟩
        by_contra hlt
        exact absurd (le_of_lt (hleft mid hmid_mem (lt_of_not_ge hlt))) hcond
  exact (hsub n).2

/-- Explicit initial upper bound for the water-filling dual multiplier `rhoStar`:
`rhoStar < Real.sqrt ((∑ t, a t ^ 2) / ((T : ℝ) * Pave)) + 1`. -/
theorem waterFillMultiplier_lt_explicit_bound {T : ℕ} {a c : Fin T → ℝ}
    {Pmax Pave rhoStar : ℝ} (hT : 0 < T) (hPave : 0 < Pave)
    (hac : ∀ t, 0 ≤ a t ∧ 0 ≤ c t) (hrho : 0 ≤ rhoStar)
    (hroot : totalWaterFillPower a c Pmax rhoStar = (T : ℝ) * Pave) :
    rhoStar < Real.sqrt ((∑ t : Fin T, a t ^ 2) / ((T : ℝ) * Pave)) + 1 := by
  set Q : ℝ := (∑ t : Fin T, a t ^ 2) / ((T : ℝ) * Pave)
  set s : ℝ := Real.sqrt Q
  set hi : ℝ := s + 1
  have htarget_pos : 0 < (T : ℝ) * Pave := mul_pos (Nat.cast_pos.mpr hT) hPave
  have hQ_nonneg : 0 ≤ Q := by
    refine div_nonneg (Finset.sum_nonneg fun t _ ↦ sq_nonneg (a t)) htarget_pos.le
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg Q
  have hhi_pos : 0 < hi := by dsimp [hi]; linarith
  have hQ_lt_hi2 : Q < hi ^ 2 := by
    have hs2 : s ^ 2 = Q := Real.sq_sqrt hQ_nonneg
    have h1 : hi ^ 2 = s ^ 2 + 2 * s + 1 := by dsimp [hi]; ring
    linarith
  have hhi_sum : totalWaterFillPower a c Pmax hi ≤ (∑ t : Fin T, a t ^ 2) / hi ^ 2 := by
    rw [totalWaterFillPower_def, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    have hden_le : hi ≤ a t ^ 2 + c t + hi := by
      have ha2 : 0 ≤ a t ^ 2 := sq_nonneg (a t)
      have hc0 : 0 ≤ c t := (hac t).2
      linarith
    have hdiv : a t / (a t ^ 2 + c t + hi) ≤ a t / hi :=
      div_le_div_of_nonneg_left (hac t).1 hhi_pos hden_le
    have hdiv_nonneg : 0 ≤ a t / (a t ^ 2 + c t + hi) :=
      div_nonneg (hac t).1 (hhi_pos.le.trans hden_le)
    calc
      waterFillPower (a t) (c t) Pmax hi
        ≤ (a t / (a t ^ 2 + c t + hi)) ^ 2 := min_le_left _ _
      _ ≤ (a t / hi) ^ 2 := by gcongr
      _ = a t ^ 2 * (hi ^ 2)⁻¹ := by rw [div_pow, div_eq_mul_inv]
  have hdiv_lt : (∑ t : Fin T, a t ^ 2) / hi ^ 2 < (T : ℝ) * Pave := by
    rw [div_lt_iff₀ (sq_pos_of_pos hhi_pos)]
    have hQ_mul : ∑ t : Fin T, a t ^ 2 = Q * ((T : ℝ) * Pave) :=
      (div_mul_cancel₀ _ htarget_pos.ne').symm
    rw [hQ_mul, mul_comm ((T : ℝ) * Pave) (hi ^ 2)]
    exact mul_lt_mul_of_pos_right hQ_lt_hi2 htarget_pos
  by_contra hnot
  have hle : hi ≤ rhoStar := le_of_not_gt hnot
  have hanti := antitoneOn_totalWaterFillPower Pmax hac hhi_pos.le hrho hle
  linarith

/-- Specialization of `bisectionBounds_mem` to the water-filling total power function
`totalWaterFillPower a c Pmax`: for any bracket `[lo, hi]` with `0 ≤ lo` containing the unique
multiplier `rhoStar`, every bisection iterate `n` encloses `rhoStar`. -/
theorem totalWaterFillPower_bisectionBounds_mem {T : ℕ} {a c : Fin T → ℝ}
    {Pmax Pave lo hi rhoStar : ℝ}
    (hac : ∀ t, 0 ≤ a t ∧ 0 ≤ c t) (hlo : 0 ≤ lo) (hrho : rhoStar ∈ Set.Icc lo hi)
    (hslack : (T : ℝ) * Pave < totalWaterFillPower a c Pmax 0)
    (hroot : totalWaterFillPower a c Pmax rhoStar = (T : ℝ) * Pave) (n : ℕ) :
    rhoStar ∈ Set.Icc
      (bisectionBounds (totalWaterFillPower a c Pmax) ((T : ℝ) * Pave) lo hi n).1
      (bisectionBounds (totalWaterFillPower a c Pmax) ((T : ℝ) * Pave) lo hi n).2 := by
  have hrho0 : 0 ≤ rhoStar := hlo.trans hrho.1
  have hactive : totalWaterFillPower a c Pmax rhoStar < totalWaterFillPower a c Pmax 0 := by
    linarith
  refine bisectionBounds_mem ?_ ?_ hrho n
  · intro x hx hlt
    have hx0 : 0 ≤ x := hlo.trans hx.1
    have hle : totalWaterFillPower a c Pmax rhoStar ≤ totalWaterFillPower a c Pmax x :=
      antitoneOn_totalWaterFillPower Pmax hac hx0 hrho0 hlt.le
    refine lt_of_le_of_ne (hroot ▸ hle) fun heq ↦ ?_
    have hx_active : totalWaterFillPower a c Pmax x < totalWaterFillPower a c Pmax 0 := by
      linarith
    have hstrict :=
      totalWaterFillPower_strictAnti_of_lt_zero Pmax hac hx0 hlt hx_active
    linarith
  · intro x hx hgt
    have hstrict :=
      totalWaterFillPower_strictAnti_of_lt_zero Pmax hac hrho0 hgt hactive
    linarith

end Bisection

section NonVacuityWitnesses

private lemma totalWaterFillPower_fin2 (a₀ a₁ c₀ c₁ Pmax rho : ℝ) :
    totalWaterFillPower ![a₀, a₁] ![c₀, c₁] Pmax rho =
      min ((a₀ / (a₀ ^ 2 + c₀ + rho)) ^ 2) Pmax +
        min ((a₁ / (a₁ ^ 2 + c₁ + rho)) ^ 2) Pmax := by
  rw [totalWaterFillPower_def, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    waterFillPower_def]

/-- Concrete `T = 2` non-vacuity witness for Case 1 (slack average-power constraint, `rhoStar = 0`)
with strictly positive channel gains, CSI penalties, and peak/average budgets. -/
theorem exists_theorem2_case1_witness :
    ∃ (a c : Fin 2 → ℝ) (Pmax Pave : ℝ),
      0 < Pave ∧ Pave ≤ Pmax ∧ (∀ t, 0 < a t ∧ 0 < c t) ∧
        totalWaterFillPower a c Pmax 0 < (2 : ℝ) * Pave ∧
        optimalPowerSchedule a c Pmax Pave =
          (fun t ↦ waterFillPower (a t) (c t) Pmax 0) ∧
        IsPowerScheduleFeasible Pmax Pave (optimalPowerSchedule a c Pmax Pave) := by
  refine ⟨![1, 1 / 2], ![1, 1], 2, 1, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · intro t
    fin_cases t <;> norm_num
  · rw [totalWaterFillPower_fin2]
    norm_num
  · have hcond : totalWaterFillPower ![1, 1 / 2] ![1, 1] 2 0 ≤ (2 : ℝ) * 1 := by
      rw [totalWaterFillPower_fin2]
      norm_num
    exact optimalPowerSchedule_of_slack ![1, 1 / 2] ![1, 1] (by norm_num) hcond
  · exact optimalPowerSchedule_isPowerScheduleFeasible (by norm_num) (by norm_num)
      (fun t ↦ by fin_cases t <;> constructor <;> norm_num)

/-- Concrete `T = 2` non-vacuity witness for Case 2 (active average-power constraint,
`rhoStar = 1 / 2 > 0`) where round `0` hits the peak limit `Pmax = 1 / 4` and round `1` takes
the interior water-filling value `1 / 9`. -/
theorem exists_theorem2_case2_witness :
    ∃ (a c : Fin 2 → ℝ) (Pmax Pave rhoStar : ℝ),
      0 < Pave ∧ Pave < Pmax ∧ (∀ t, 0 < a t ∧ 0 < c t) ∧
        0 < rhoStar ∧
        (2 : ℝ) * Pave < totalWaterFillPower a c Pmax 0 ∧
        totalWaterFillPower a c Pmax rhoStar = (2 : ℝ) * Pave ∧
        optimalPowerSchedule a c Pmax Pave =
          (fun t ↦ waterFillPower (a t) (c t) Pmax rhoStar) ∧
        waterFillPower (a 0) (c 0) Pmax rhoStar = Pmax ∧
        waterFillPower (a 1) (c 1) Pmax rhoStar < Pmax ∧
        IsPowerScheduleFeasible Pmax Pave (optimalPowerSchedule a c Pmax Pave) := by
  refine ⟨![1, 1], ![1 / 4, 3 / 2], 1 / 4, 13 / 72, 1 / 2,
    by norm_num, by norm_num, ?_, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    fin_cases t <;> norm_num
  · rw [totalWaterFillPower_fin2]
    norm_num
  · rw [totalWaterFillPower_fin2]
    norm_num
  · have hslack : (2 : ℝ) * (13 / 72) < totalWaterFillPower ![1, 1] ![1 / 4, 3 / 2] (1 / 4) 0 := by
      rw [totalWaterFillPower_fin2]
      norm_num
    have hroot : totalWaterFillPower ![1, 1] ![1 / 4, 3 / 2] (1 / 4) (1 / 2) =
        (2 : ℝ) * (13 / 72) := by
      rw [totalWaterFillPower_fin2]
      norm_num
    exact optimalPowerSchedule_of_active ![1, 1] ![1 / 4, 3 / 2] (by norm_num) (by norm_num)
      (by norm_num) (fun t ↦ by fin_cases t <;> constructor <;> norm_num) hslack
      (by norm_num) hroot
  · rw [waterFillPower_def]
    norm_num
  · rw [waterFillPower_def]
    norm_num
  · exact optimalPowerSchedule_isPowerScheduleFeasible (by norm_num) (by norm_num)
      (fun t ↦ by fin_cases t <;> constructor <;> norm_num)

end NonVacuityWitnesses

end Papers.arxiv_2607_16983
