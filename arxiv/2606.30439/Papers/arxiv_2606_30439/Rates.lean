module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manh Tuan Hoang, Thi Kim Quy Ngo, Benjamin
   Wacker, "On a Generalized Compartment Model for Ethanol Metabolism in the Human Body",
   arXiv:2606.30439, https://arxiv.org/abs/2606.30439. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.Compact

/-!
# Hepatic Ethanol Metabolism Rate Functions and Quotient Rate Extrema

This module formalizes the admissibility predicate Property **(P)**, the concrete hepatic
metabolism rate families, and the quotient rate function `g(C)` together with its compact-interval
extrema `M` and `m` for the generalized ethanol metabolism model of Manh Tuan Hoang, Thi Kim Quy
Ngo, and Benjamin Wacker (`arXiv:2606.30439`).

## Main declarations

- `IsMetabolismRate`: admissibility predicate (Property **(P)**) requiring continuity and
  nonnegativity on `[0, ∞)` with `f x = 0 ↔ x = 0` for `x ≥ 0`.
- `michaelisMentenRate`, `inhibitoryRate`, `inhibitoryThreshold`, `hollingType1Rate`,
  `hollingType2Rate`, `hollingType3Rate`, `hollingType4Rate`, `tableRate1`, `tableRate2`,
  `tableRate3`, `tableRate4`: concrete hepatic metabolism rate families together with admissibility,
  monotonicity/extremum properties, and derivatives at `0`.
- `quotientRate`, `quotientRateMax`, `quotientRateMin`: the continuous quotient rate `g(C)` equal
  to `f'(0)` at `0` and `f(C) / C` for `C ≠ 0`, together with `f(C) = C * g(C)`, continuity on
  `[0, ∞)`, and exact compact-interval extrema `M = max_{0 ≤ C ≤ S₀} g(C)` and
  `m = min_{0 ≤ C ≤ S₀} g(C)`.

## Source correspondence

- Source file: `HoangMT_July2026_Updated.tex` (`arXiv:2606.30439`).
- Section 1:
  - `\eqref{eq:2}`: `michaelisMentenRate`, `isMetabolismRate_michaelisMentenRate`,
    `strictMonoOn_michaelisMentenRate`, `michaelisMentenRate_lt`,
    `hasDerivAt_michaelisMentenRate_zero`.
  - `\eqref{eq:3}`: `inhibitoryRate`, `inhibitoryThreshold`, `isMetabolismRate_inhibitoryRate`,
    `inhibitoryRate_threshold`, `inhibitoryRate_le_threshold`, `inhibitoryRate_eq_threshold_iff`,
    `strictMonoOn_inhibitoryRate_Icc`, `strictAntiOn_inhibitoryRate_Ici`,
    `hasDerivAt_inhibitoryRate_zero`.
  - Holling type I–IV rates (lines 228–240): `hollingType1Rate`–`hollingType4Rate` and
    `isMetabolismRate_hollingType1Rate`–`isMetabolismRate_hollingType4Rate`.
  - Property **(P)** (line 260): `IsMetabolismRate`.
- Section 3:
  - `\eqref{eq:DE0}`: `quotientRate`, `mul_quotientRate`, `continuousOn_quotientRate`.
  - `\eqref{eq:DE3}` and `\eqref{eq:DE3a}`: `quotientRateMax`, `isGreatest_quotientRateMax`,
    `quotientRateMin`, `isLeast_quotientRateMin`.
- Section 4, Table 1:
  - `tableRate1`–`tableRate4`, `isMetabolismRate_tableRate1`–`isMetabolismRate_tableRate4`,
    `hasDerivAt_tableRate1_zero`–`hasDerivAt_tableRate4_zero`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Real Set Topology

namespace Papers.arxiv_2606_30439

/-! ## Admissible Hepatic Metabolism Rate Functions (Property (P)) -/

section MetabolismRate

/-- Admissibility condition (Property **(P)**) for a hepatic ethanol metabolism rate function
`f : ℝ → ℝ`: continuity on `[0, ∞)`, nonnegativity on `[0, ∞)`, and vanishing on `[0, ∞)` if and
only if the concentration is zero. -/
def IsMetabolismRate (f : ℝ → ℝ) : Prop :=
  ContinuousOn f (Set.Ici 0) ∧ (∀ x ≥ 0, 0 ≤ f x) ∧ ∀ x ≥ 0, f x = 0 ↔ x = 0

/-- Defining equality for `IsMetabolismRate`. -/
theorem isMetabolismRate_def (f : ℝ → ℝ) :
    IsMetabolismRate f =
      (ContinuousOn f (Set.Ici 0) ∧ (∀ x ≥ 0, 0 ≤ f x) ∧ ∀ x ≥ 0, f x = 0 ↔ x = 0) := rfl

/-- Unfolding characterization of `IsMetabolismRate`. -/
@[simp, grind =]
theorem isMetabolismRate_iff {f : ℝ → ℝ} :
    IsMetabolismRate f ↔
      ContinuousOn f (Set.Ici 0) ∧ (∀ x ≥ 0, 0 ≤ f x) ∧ ∀ x ≥ 0, f x = 0 ↔ x = 0 := Iff.rfl

/-- An admissible metabolism rate function is continuous on `[0, ∞)`. -/
theorem IsMetabolismRate.continuousOn {f : ℝ → ℝ} (hf : IsMetabolismRate f) :
    ContinuousOn f (Set.Ici 0) := hf.1

/-- An admissible metabolism rate function is nonnegative on `[0, ∞)`. -/
theorem IsMetabolismRate.nonneg {f : ℝ → ℝ} (hf : IsMetabolismRate f) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ f x := hf.2.1 x hx

/-- On `[0, ∞)`, an admissible metabolism rate function vanishes if and only if its argument is
zero. -/
theorem IsMetabolismRate.eq_zero_iff {f : ℝ → ℝ} (hf : IsMetabolismRate f) {x : ℝ} (hx : 0 ≤ x) :
    f x = 0 ↔ x = 0 := hf.2.2 x hx

/-- Every admissible metabolism rate function maps `0` to `0`. -/
theorem IsMetabolismRate.map_zero {f : ℝ → ℝ} (hf : IsMetabolismRate f) : f 0 = 0 :=
  (hf.eq_zero_iff le_rfl).mpr rfl

/-- Every admissible metabolism rate function is strictly positive on `(0, ∞)`. -/
theorem IsMetabolismRate.pos_of_pos {f : ℝ → ℝ} (hf : IsMetabolismRate f) {x : ℝ} (hx : 0 < x) :
    0 < f x :=
  (hf.nonneg hx.le).lt_of_ne' fun h0 ↦ hx.ne' ((hf.eq_zero_iff hx.le).mp h0)

/-- Quotient criterion for `IsMetabolismRate` on `[0, ∞)` when the denominator is continuous and
strictly positive on `[0, ∞)`. -/
private lemma isMetabolismRate_of_div {u v : ℝ → ℝ}
    (hu_cont : ContinuousOn u (Set.Ici 0)) (hv_cont : ContinuousOn v (Set.Ici 0))
    (hu_nonneg : ∀ x ≥ 0, 0 ≤ u x) (hv_pos : ∀ x ≥ 0, 0 < v x)
    (hu_zero : ∀ x ≥ 0, u x = 0 ↔ x = 0) :
    IsMetabolismRate (fun x ↦ u x / v x) :=
  ⟨hu_cont.div hv_cont fun x hx ↦ (hv_pos x hx).ne',
    fun x hx ↦ div_nonneg (hu_nonneg x hx) (hv_pos x hx).le,
    fun x hx ↦ by rw [div_eq_zero_iff, or_iff_left (hv_pos x hx).ne', hu_zero x hx]⟩

/-- Quotient derivative shortcut at `0` when the numerator vanishes at `0` and the denominator
takes the value `1` at `0`. -/
private lemma hasDerivAt_div_zero_of_eq_zero_one {u v : ℝ → ℝ} {u' v' : ℝ}
    (hu : HasDerivAt u u' 0) (hu0 : u 0 = 0) (hv : HasDerivAt v v' 0) (hv0 : v 0 = 1) :
    HasDerivAt (fun x ↦ u x / v x) u' 0 := by
  convert hu.div hv (hv0 ▸ one_ne_zero) using 1
  rw [hu0, hv0]
  ring

end MetabolismRate

/-! ## Concrete Hepatic Metabolism Rate Families -/

section ConcreteRates

/-- The saturating **Michaelis–Menten hepatic metabolism rate** `C ↦ c * C / (d + C)`. -/
noncomputable def michaelisMentenRate (c d C : ℝ) : ℝ := c * C / (d + C)

/-- Defining equality for `michaelisMentenRate`. -/
theorem michaelisMentenRate_def (c d C : ℝ) :
    michaelisMentenRate c d C = c * C / (d + C) := rfl

@[simp, grind =]
theorem michaelisMentenRate_zero (c d : ℝ) : michaelisMentenRate c d 0 = 0 := by
  simp [michaelisMentenRate]

/-- For `0 < c` and `0 < d`, `michaelisMentenRate c d` satisfies `IsMetabolismRate`. -/
theorem isMetabolismRate_michaelisMentenRate {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    IsMetabolismRate (michaelisMentenRate c d) :=
  isMetabolismRate_of_div
    (continuousOn_const.mul continuousOn_id)
    (continuousOn_const.add continuousOn_id)
    (fun _ hx ↦ mul_nonneg hc.le hx)
    (fun _ hx ↦ add_pos_of_pos_of_nonneg hd hx)
    (fun _ _ ↦ mul_eq_zero_iff_left hc.ne')

/-- For `0 < c` and `0 < d`, `michaelisMentenRate c d` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_michaelisMentenRate {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    StrictMonoOn (michaelisMentenRate c d) (Set.Ici 0) := by
  intro x hx y hy hxy
  rw [michaelisMentenRate_def, michaelisMentenRate_def,
    div_lt_div_iff₀ (add_pos_of_pos_of_nonneg hd hx) (add_pos_of_pos_of_nonneg hd hy)]
  have hpos : 0 < c * d * (y - x) := mul_pos (mul_pos hc hd) (sub_pos.mpr hxy)
  linarith [show c * y * (d + x) - c * x * (d + y) = c * d * (y - x) by ring]

/-- For `0 < c`, `0 < d`, and `0 ≤ C`, the Michaelis–Menten rate is strictly bounded above by the
saturation capacity `c`. -/
theorem michaelisMentenRate_lt {c d C : ℝ} (hc : 0 < c) (hd : 0 < d) (hC : 0 ≤ C) :
    michaelisMentenRate c d C < c := by
  rw [michaelisMentenRate_def, div_lt_iff₀ (add_pos_of_pos_of_nonneg hd hC)]
  nlinarith

/-- For `d ≠ 0`, `michaelisMentenRate c d` has derivative `c / d` at `0`. -/
theorem hasDerivAt_michaelisMentenRate_zero {c d : ℝ} (hd : d ≠ 0) :
    HasDerivAt (michaelisMentenRate c d) (c / d) 0 := by
  have hu : HasDerivAt (fun C : ℝ ↦ c * C) c 0 := by
    simpa only [mul_one] using (hasDerivAt_id' (0 : ℝ)).const_mul c
  have hv : HasDerivAt (fun C : ℝ ↦ d + C) 1 0 :=
    (hasDerivAt_id' (0 : ℝ)).const_add d
  have hEq : (c * (d + 0) - (c * 0) * 1) / (d + 0) ^ 2 = c / d := by
    calc (c * (d + 0) - (c * 0) * 1) / (d + 0) ^ 2
      _ = (c * d) / (d * d) := by ring
      _ = c / d := mul_div_mul_right c d hd
  exact hEq ▸ hu.div hv (by simpa only [add_zero] using hd)

/-- The nonmonotone **inhibitory (overload) metabolism rate** `x ↦ κ₁ * x / (1 + κ₂ * x ^ 2)`. -/
noncomputable def inhibitoryRate (κ₁ κ₂ x : ℝ) : ℝ := κ₁ * x / (1 + κ₂ * x ^ 2)

/-- The **inhibitory threshold** `(√κ₂)⁻¹` at which `inhibitoryRate κ₁ κ₂` attains its maximum. -/
noncomputable def inhibitoryThreshold (κ₂ : ℝ) : ℝ := (Real.sqrt κ₂)⁻¹

/-- Defining equality for `inhibitoryRate`. -/
theorem inhibitoryRate_def (κ₁ κ₂ x : ℝ) :
    inhibitoryRate κ₁ κ₂ x = κ₁ * x / (1 + κ₂ * x ^ 2) := rfl

/-- Defining equality for `inhibitoryThreshold`. -/
theorem inhibitoryThreshold_def (κ₂ : ℝ) : inhibitoryThreshold κ₂ = (Real.sqrt κ₂)⁻¹ := rfl

@[simp, grind =]
theorem inhibitoryRate_zero (κ₁ κ₂ : ℝ) : inhibitoryRate κ₁ κ₂ 0 = 0 := by
  simp [inhibitoryRate]

/-- For `0 < κ₂`, the inhibitory threshold `(√κ₂)⁻¹` is strictly positive. -/
theorem inhibitoryThreshold_pos {κ₂ : ℝ} (hκ₂ : 0 < κ₂) : 0 < inhibitoryThreshold κ₂ :=
  inv_pos.mpr (Real.sqrt_pos.mpr hκ₂)

/-- For `0 < κ₁` and `0 < κ₂`, `inhibitoryRate κ₁ κ₂` satisfies `IsMetabolismRate`. -/
theorem isMetabolismRate_inhibitoryRate {κ₁ κ₂ : ℝ} (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) :
    IsMetabolismRate (inhibitoryRate κ₁ κ₂) :=
  isMetabolismRate_of_div
    (continuousOn_const.mul continuousOn_id)
    (continuousOn_const.add (continuousOn_const.mul (continuousOn_id.pow 2)))
    (fun _ hx ↦ mul_nonneg hκ₁.le hx)
    (fun x _ ↦ add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hκ₂.le (sq_nonneg x)))
    (fun _ _ ↦ mul_eq_zero_iff_left hκ₁.ne')

/-- At `x* = (√κ₂)⁻¹` (for `0 < κ₂`), `inhibitoryRate κ₁ κ₂` evaluates to `κ₁ / (2 * √κ₂)`. -/
theorem inhibitoryRate_threshold {κ₁ κ₂ : ℝ} (hκ₂ : 0 < κ₂) :
    inhibitoryRate κ₁ κ₂ (inhibitoryThreshold κ₂) = κ₁ / (2 * Real.sqrt κ₂) := by
  have hs : Real.sqrt κ₂ ≠ 0 := (Real.sqrt_pos.mpr hκ₂).ne'
  rw [inhibitoryRate_def, inhibitoryThreshold_def, inv_pow, Real.sq_sqrt hκ₂.le,
    mul_inv_cancel₀ hκ₂.ne']
  field_simp
  ring

/-- Global upper bound: for `0 < κ₁` and `0 < κ₂`, `inhibitoryRate κ₁ κ₂` never exceeds its value at
`inhibitoryThreshold κ₂`. -/
theorem inhibitoryRate_le_threshold {κ₁ κ₂ : ℝ} (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (x : ℝ) :
    inhibitoryRate κ₁ κ₂ x ≤ inhibitoryRate κ₁ κ₂ (inhibitoryThreshold κ₂) := by
  have hs_pos : 0 < 2 * Real.sqrt κ₂ := mul_pos zero_lt_two (Real.sqrt_pos.mpr hκ₂)
  have hden_pos : 0 < 1 + κ₂ * x ^ 2 :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hκ₂.le (sq_nonneg x))
  rw [inhibitoryRate_threshold hκ₂, inhibitoryRate_def, div_le_div_iff₀ hden_pos hs_pos]
  have hid : κ₁ * (1 - Real.sqrt κ₂ * x) ^ 2 =
      κ₁ * (1 + κ₂ * x ^ 2) - κ₁ * x * (2 * Real.sqrt κ₂) :=
    calc κ₁ * (1 - Real.sqrt κ₂ * x) ^ 2
      _ = κ₁ * (1 - 2 * Real.sqrt κ₂ * x + Real.sqrt κ₂ ^ 2 * x ^ 2) := by ring
      _ = κ₁ * (1 + κ₂ * x ^ 2) - κ₁ * x * (2 * Real.sqrt κ₂) := by
          rw [Real.sq_sqrt hκ₂.le]; ring
  have hnn : 0 ≤ κ₁ * (1 - Real.sqrt κ₂ * x) ^ 2 := mul_nonneg hκ₁.le (sq_nonneg _)
  linarith

/-- Uniqueness of the global maximizer: for `0 < κ₁` and `0 < κ₂`, `inhibitoryRate κ₁ κ₂ x` equals
its threshold value if and only if `x = inhibitoryThreshold κ₂`. -/
theorem inhibitoryRate_eq_threshold_iff {κ₁ κ₂ x : ℝ} (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) :
    inhibitoryRate κ₁ κ₂ x = inhibitoryRate κ₁ κ₂ (inhibitoryThreshold κ₂) ↔
      x = inhibitoryThreshold κ₂ := by
  refine ⟨fun heq ↦ ?_, fun hx ↦ hx ▸ rfl⟩
  have hs_pos : 0 < Real.sqrt κ₂ := Real.sqrt_pos.mpr hκ₂
  have hden_pos : 0 < 1 + κ₂ * x ^ 2 :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hκ₂.le (sq_nonneg x))
  rw [inhibitoryRate_threshold hκ₂, inhibitoryRate_def,
    div_eq_div_iff hden_pos.ne' (mul_pos zero_lt_two hs_pos).ne'] at heq
  have hid : κ₁ * (1 - Real.sqrt κ₂ * x) ^ 2 =
      κ₁ * (1 + κ₂ * x ^ 2) - κ₁ * x * (2 * Real.sqrt κ₂) :=
    calc κ₁ * (1 - Real.sqrt κ₂ * x) ^ 2
      _ = κ₁ * (1 - 2 * Real.sqrt κ₂ * x + Real.sqrt κ₂ ^ 2 * x ^ 2) := by ring
      _ = κ₁ * (1 + κ₂ * x ^ 2) - κ₁ * x * (2 * Real.sqrt κ₂) := by
          rw [Real.sq_sqrt hκ₂.le]; ring
  have hmul0 : κ₁ * (1 - Real.sqrt κ₂ * x) ^ 2 = 0 := by linarith
  have hzero : (1 - Real.sqrt κ₂ * x) ^ 2 = 0 := (mul_eq_zero.mp hmul0).resolve_left hκ₁.ne'
  have h1 : Real.sqrt κ₂ * x = 1 := by linarith [sq_eq_zero_iff.mp hzero]
  rw [inhibitoryThreshold_def]
  calc x = (Real.sqrt κ₂)⁻¹ * (Real.sqrt κ₂ * x) := by
        rw [← mul_assoc, inv_mul_cancel₀ hs_pos.ne', one_mul]
    _ = (Real.sqrt κ₂)⁻¹ := by rw [h1, mul_one]

/-- On `[0, (√κ₂)⁻¹]`, `inhibitoryRate κ₁ κ₂` is strictly increasing for `0 < κ₁` and `0 < κ₂`. -/
theorem strictMonoOn_inhibitoryRate_Icc {κ₁ κ₂ : ℝ} (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) :
    StrictMonoOn (inhibitoryRate κ₁ κ₂) (Set.Icc 0 (inhibitoryThreshold κ₂)) := by
  rintro x ⟨hx0, _⟩ y ⟨_, hy1⟩ hxy
  have hdx : 0 < 1 + κ₂ * x ^ 2 :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hκ₂.le (sq_nonneg x))
  have hdy : 0 < 1 + κ₂ * y ^ 2 :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hκ₂.le (sq_nonneg y))
  rw [inhibitoryRate_def, inhibitoryRate_def, div_lt_div_iff₀ hdx hdy]
  have hs_pos : 0 < Real.sqrt κ₂ := Real.sqrt_pos.mpr hκ₂
  have hx_lt : Real.sqrt κ₂ * x < 1 :=
    calc Real.sqrt κ₂ * x
      _ < Real.sqrt κ₂ * (Real.sqrt κ₂)⁻¹ := mul_lt_mul_of_pos_left (hxy.trans_le hy1) hs_pos
      _ = 1 := mul_inv_cancel₀ hs_pos.ne'
  have hy_pos : 0 < y := hx0.trans_lt hxy
  have hy_le : Real.sqrt κ₂ * y ≤ 1 :=
    calc Real.sqrt κ₂ * y
      _ ≤ Real.sqrt κ₂ * (Real.sqrt κ₂)⁻¹ := mul_le_mul_of_nonneg_left hy1 hs_pos.le
      _ = 1 := mul_inv_cancel₀ hs_pos.ne'
  have hxy_prod : κ₂ * (x * y) < 1 := by
    have h1 : (Real.sqrt κ₂ * x) * (Real.sqrt κ₂ * y) < 1 :=
      calc (Real.sqrt κ₂ * x) * (Real.sqrt κ₂ * y)
        _ < 1 * (Real.sqrt κ₂ * y) := mul_lt_mul_of_pos_right hx_lt (mul_pos hs_pos hy_pos)
        _ ≤ 1 := by linarith
    have hsq : Real.sqrt κ₂ * Real.sqrt κ₂ = κ₂ := Real.mul_self_sqrt hκ₂.le
    linarith [show (Real.sqrt κ₂ * x) * (Real.sqrt κ₂ * y) = κ₂ * (x * y) by
      calc (Real.sqrt κ₂ * x) * (Real.sqrt κ₂ * y)
        _ = (Real.sqrt κ₂ * Real.sqrt κ₂) * (x * y) := by ring
        _ = κ₂ * (x * y) := by rw [hsq]]
  have hpos : 0 < κ₁ * (y - x) * (1 - κ₂ * (x * y)) :=
    mul_pos (mul_pos hκ₁ (sub_pos.mpr hxy)) (sub_pos.mpr hxy_prod)
  linarith [show κ₁ * y * (1 + κ₂ * x ^ 2) - κ₁ * x * (1 + κ₂ * y ^ 2) =
      κ₁ * (y - x) * (1 - κ₂ * (x * y)) by ring]

/-- On `[(√κ₂)⁻¹, ∞)`, `inhibitoryRate κ₁ κ₂` is strictly decreasing for `0 < κ₁` and `0 < κ₂`. -/
theorem strictAntiOn_inhibitoryRate_Ici {κ₁ κ₂ : ℝ} (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) :
    StrictAntiOn (inhibitoryRate κ₁ κ₂) (Set.Ici (inhibitoryThreshold κ₂)) := by
  intro x hx y _ hxy
  have hdx : 0 < 1 + κ₂ * x ^ 2 :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hκ₂.le (sq_nonneg x))
  have hdy : 0 < 1 + κ₂ * y ^ 2 :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hκ₂.le (sq_nonneg y))
  rw [inhibitoryRate_def, inhibitoryRate_def, div_lt_div_iff₀ hdy hdx]
  have hs_pos : 0 < Real.sqrt κ₂ := Real.sqrt_pos.mpr hκ₂
  have hx_ge : 1 ≤ Real.sqrt κ₂ * x :=
    calc (1 : ℝ)
      _ = Real.sqrt κ₂ * (Real.sqrt κ₂)⁻¹ := (mul_inv_cancel₀ hs_pos.ne').symm
      _ ≤ Real.sqrt κ₂ * x := mul_le_mul_of_nonneg_left hx hs_pos.le
  have hy_gt : 1 < Real.sqrt κ₂ * y :=
    hx_ge.trans_lt (mul_lt_mul_of_pos_left hxy hs_pos)
  have hxy_prod : 1 < κ₂ * (x * y) := by
    have h1 : 1 < (Real.sqrt κ₂ * x) * (Real.sqrt κ₂ * y) :=
      calc (1 : ℝ)
        _ ≤ (Real.sqrt κ₂ * x) * 1 := by linarith
        _ < (Real.sqrt κ₂ * x) * (Real.sqrt κ₂ * y) :=
          mul_lt_mul_of_pos_left hy_gt (zero_lt_one.trans_le hx_ge)
    have hsq : Real.sqrt κ₂ * Real.sqrt κ₂ = κ₂ := Real.mul_self_sqrt hκ₂.le
    linarith [show (Real.sqrt κ₂ * x) * (Real.sqrt κ₂ * y) = κ₂ * (x * y) by
      calc (Real.sqrt κ₂ * x) * (Real.sqrt κ₂ * y)
        _ = (Real.sqrt κ₂ * Real.sqrt κ₂) * (x * y) := by ring
        _ = κ₂ * (x * y) := by rw [hsq]]
  have hpos : 0 < κ₁ * (y - x) * (κ₂ * (x * y) - 1) :=
    mul_pos (mul_pos hκ₁ (sub_pos.mpr hxy)) (sub_pos.mpr hxy_prod)
  linarith [show κ₁ * x * (1 + κ₂ * y ^ 2) - κ₁ * y * (1 + κ₂ * x ^ 2) =
      κ₁ * (y - x) * (κ₂ * (x * y) - 1) by ring]

/-- `inhibitoryRate κ₁ κ₂` has derivative `κ₁` at `0`. -/
theorem hasDerivAt_inhibitoryRate_zero (κ₁ κ₂ : ℝ) :
    HasDerivAt (inhibitoryRate κ₁ κ₂) κ₁ 0 := by
  have hu : HasDerivAt (fun x : ℝ ↦ κ₁ * x) κ₁ 0 := by
    simpa only [mul_one] using (hasDerivAt_id' (0 : ℝ)).const_mul κ₁
  have hv : HasDerivAt (fun x : ℝ ↦ 1 + κ₂ * x ^ 2) 0 0 := by
    simpa using ((hasDerivAt_pow 2 (0 : ℝ)).const_mul κ₂).const_add 1
  exact hasDerivAt_div_zero_of_eq_zero_one hu (mul_zero κ₁) hv (by norm_num)

/-- **Holling type I** linear metabolism rate `C ↦ k₁ * C`. -/
def hollingType1Rate (k₁ C : ℝ) : ℝ := k₁ * C

/-- Defining equality for `hollingType1Rate`. -/
theorem hollingType1Rate_def (k₁ C : ℝ) : hollingType1Rate k₁ C = k₁ * C := rfl

@[simp, grind =]
theorem hollingType1Rate_zero (k₁ : ℝ) : hollingType1Rate k₁ 0 = 0 := mul_zero k₁

/-- For `0 < k₁`, `hollingType1Rate k₁` satisfies `IsMetabolismRate`. -/
theorem isMetabolismRate_hollingType1Rate {k₁ : ℝ} (hk₁ : 0 < k₁) :
    IsMetabolismRate (hollingType1Rate k₁) :=
  ⟨continuousOn_const.mul continuousOn_id,
    fun _ hx ↦ mul_nonneg hk₁.le hx,
    fun _ _ ↦ mul_eq_zero_iff_left hk₁.ne'⟩

/-- **Holling type II** saturating metabolism rate `C ↦ k₂₁ * C / (1 + k₂₂ * C)`. -/
noncomputable def hollingType2Rate (k₂₁ k₂₂ C : ℝ) : ℝ := k₂₁ * C / (1 + k₂₂ * C)

/-- Defining equality for `hollingType2Rate`. -/
theorem hollingType2Rate_def (k₂₁ k₂₂ C : ℝ) :
    hollingType2Rate k₂₁ k₂₂ C = k₂₁ * C / (1 + k₂₂ * C) := rfl

@[simp, grind =]
theorem hollingType2Rate_zero (k₂₁ k₂₂ : ℝ) : hollingType2Rate k₂₁ k₂₂ 0 = 0 := by
  simp [hollingType2Rate]

/-- For `0 < k₂₁` and `0 < k₂₂`, `hollingType2Rate k₂₁ k₂₂` satisfies `IsMetabolismRate`. -/
theorem isMetabolismRate_hollingType2Rate {k₂₁ k₂₂ : ℝ} (hk₂₁ : 0 < k₂₁) (hk₂₂ : 0 < k₂₂) :
    IsMetabolismRate (hollingType2Rate k₂₁ k₂₂) :=
  isMetabolismRate_of_div
    (continuousOn_const.mul continuousOn_id)
    (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
    (fun _ hx ↦ mul_nonneg hk₂₁.le hx)
    (fun _ hx ↦ add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hk₂₂.le hx))
    (fun _ _ ↦ mul_eq_zero_iff_left hk₂₁.ne')

/-- **Holling type III** sigmoidal metabolism rate `C ↦ k₃₁ * C ^ m / (1 + k₃₂ * C ^ m)`. -/
noncomputable def hollingType3Rate (k₃₁ k₃₂ m C : ℝ) : ℝ := k₃₁ * C ^ m / (1 + k₃₂ * C ^ m)

/-- Defining equality for `hollingType3Rate`. -/
theorem hollingType3Rate_def (k₃₁ k₃₂ m C : ℝ) :
    hollingType3Rate k₃₁ k₃₂ m C = k₃₁ * C ^ m / (1 + k₃₂ * C ^ m) := rfl

/-- For `0 < k₃₁`, `0 < k₃₂`, and `1 < m`, `hollingType3Rate k₃₁ k₃₂ m` satisfies
`IsMetabolismRate`. -/
theorem isMetabolismRate_hollingType3Rate {k₃₁ k₃₂ m : ℝ}
    (hk₃₁ : 0 < k₃₁) (hk₃₂ : 0 < k₃₂) (hm : 1 < m) :
    IsMetabolismRate (hollingType3Rate k₃₁ k₃₂ m) := by
  have hm0 : 0 < m := zero_lt_one.trans hm
  have hpow_cont : ContinuousOn (fun C : ℝ ↦ C ^ m) (Set.Ici 0) :=
    continuousOn_id.rpow_const fun _ _ ↦ Or.inr hm0.le
  exact isMetabolismRate_of_div
    (continuousOn_const.mul hpow_cont)
    (continuousOn_const.add (continuousOn_const.mul hpow_cont))
    (fun _ hx ↦ mul_nonneg hk₃₁.le (Real.rpow_nonneg hx m))
    (fun _ hx ↦ add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hk₃₂.le (Real.rpow_nonneg hx m)))
    (fun _ hx ↦ (mul_eq_zero_iff_left hk₃₁.ne').trans (Real.rpow_eq_zero hx hm0.ne'))

/-- **Holling type IV** inhibitory metabolism rate `C ↦ k₄₁ * C ^ n / (1 + k₄₂ * C ^ (n + 1))`. -/
noncomputable def hollingType4Rate (k₄₁ k₄₂ n C : ℝ) : ℝ :=
  k₄₁ * C ^ n / (1 + k₄₂ * C ^ (n + 1))

/-- Defining equality for `hollingType4Rate`. -/
theorem hollingType4Rate_def (k₄₁ k₄₂ n C : ℝ) :
    hollingType4Rate k₄₁ k₄₂ n C = k₄₁ * C ^ n / (1 + k₄₂ * C ^ (n + 1)) := rfl

/-- For `0 < k₄₁`, `0 < k₄₂`, and `1 ≤ n`, `hollingType4Rate k₄₁ k₄₂ n` satisfies
`IsMetabolismRate`. -/
theorem isMetabolismRate_hollingType4Rate {k₄₁ k₄₂ n : ℝ}
    (hk₄₁ : 0 < k₄₁) (hk₄₂ : 0 < k₄₂) (hn : 1 ≤ n) :
    IsMetabolismRate (hollingType4Rate k₄₁ k₄₂ n) := by
  have hn0 : 0 < n := zero_lt_one.trans_le hn
  have hn1 : 0 ≤ n + 1 := by linarith
  exact isMetabolismRate_of_div
    (continuousOn_const.mul (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hn0.le))
    (continuousOn_const.add
      (continuousOn_const.mul (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hn1)))
    (fun _ hx ↦ mul_nonneg hk₄₁.le (Real.rpow_nonneg hx n))
    (fun _ hx ↦
      add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hk₄₂.le (Real.rpow_nonneg hx (n + 1))))
    (fun _ hx ↦ (mul_eq_zero_iff_left hk₄₁.ne').trans (Real.rpow_eq_zero hx hn0.ne'))

/-- First numerical benchmark metabolism rate `C ↦ α * C / (1 + β * C)`. -/
noncomputable def tableRate1 (α β C : ℝ) : ℝ := α * C / (1 + β * C)

/-- Defining equality for `tableRate1`. -/
theorem tableRate1_def (α β C : ℝ) : tableRate1 α β C = α * C / (1 + β * C) := rfl

@[simp, grind =]
theorem tableRate1_zero (α β : ℝ) : tableRate1 α β 0 = 0 := by simp [tableRate1]

/-- For `0 < α` and `0 < β`, `tableRate1 α β` satisfies `IsMetabolismRate`. -/
theorem isMetabolismRate_tableRate1 {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    IsMetabolismRate (tableRate1 α β) :=
  isMetabolismRate_hollingType2Rate hα hβ

/-- `tableRate1 α β` has derivative `α` at `0`. -/
theorem hasDerivAt_tableRate1_zero (α β : ℝ) : HasDerivAt (tableRate1 α β) α 0 := by
  have hu : HasDerivAt (fun C : ℝ ↦ α * C) α 0 := by
    simpa only [mul_one] using (hasDerivAt_id' (0 : ℝ)).const_mul α
  have hv : HasDerivAt (fun C : ℝ ↦ 1 + β * C) β 0 := by
    simpa only [mul_one] using ((hasDerivAt_id' (0 : ℝ)).const_mul β).const_add 1
  exact hasDerivAt_div_zero_of_eq_zero_one hu (mul_zero α) hv (by norm_num)

/-- Second numerical benchmark metabolism rate `C ↦ α * (1 - exp (-β * C))`. -/
noncomputable def tableRate2 (α β C : ℝ) : ℝ := α * (1 - Real.exp (-β * C))

/-- Defining equality for `tableRate2`. -/
theorem tableRate2_def (α β C : ℝ) : tableRate2 α β C = α * (1 - Real.exp (-β * C)) := rfl

@[simp, grind =]
theorem tableRate2_zero (α β : ℝ) : tableRate2 α β 0 = 0 := by simp [tableRate2]

/-- For `0 < α` and `0 < β`, `tableRate2 α β` satisfies `IsMetabolismRate`. -/
theorem isMetabolismRate_tableRate2 {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    IsMetabolismRate (tableRate2 α β) := by
  refine ⟨?_, fun x hx ↦ ?_, fun x _ ↦ ?_⟩
  · change ContinuousOn (fun C : ℝ ↦ α * (1 - Real.exp (-β * C))) (Set.Ici 0)
    fun_prop
  · have hexp : Real.exp (-β * x) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ.le) hx)
    exact mul_nonneg hα.le (sub_nonneg.mpr hexp)
  · rw [tableRate2_def, mul_eq_zero_iff_left hα.ne', sub_eq_zero, eq_comm, Real.exp_eq_one_iff,
      mul_eq_zero, neg_eq_zero, or_iff_right hβ.ne']

/-- `tableRate2 α β` has derivative `α * β` at `0`. -/
theorem hasDerivAt_tableRate2_zero (α β : ℝ) : HasDerivAt (tableRate2 α β) (α * β) 0 := by
  have hlin : HasDerivAt (fun C : ℝ ↦ -β * C) (-β) 0 := by
    simpa only [mul_one] using (hasDerivAt_id' (0 : ℝ)).const_mul (-β)
  have hexp : HasDerivAt (fun C : ℝ ↦ Real.exp (-β * C)) (-β) 0 := by
    simpa using hlin.exp
  have hsub : HasDerivAt (fun C : ℝ ↦ 1 - Real.exp (-β * C)) β 0 := by
    simpa only [neg_neg] using hexp.const_sub 1
  exact hsub.const_mul α

/-- Third numerical benchmark metabolism rate `C ↦ α * C / (1 + β * C ^ 2)`. -/
noncomputable def tableRate3 (α β C : ℝ) : ℝ := α * C / (1 + β * C ^ 2)

/-- Defining equality for `tableRate3`. -/
theorem tableRate3_def (α β C : ℝ) : tableRate3 α β C = α * C / (1 + β * C ^ 2) := rfl

@[simp, grind =]
theorem tableRate3_zero (α β : ℝ) : tableRate3 α β 0 = 0 := by simp [tableRate3]

/-- For `0 < α` and `0 < β`, `tableRate3 α β` satisfies `IsMetabolismRate`. -/
theorem isMetabolismRate_tableRate3 {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    IsMetabolismRate (tableRate3 α β) :=
  isMetabolismRate_inhibitoryRate hα hβ

/-- `tableRate3 α β` has derivative `α` at `0`. -/
theorem hasDerivAt_tableRate3_zero (α β : ℝ) : HasDerivAt (tableRate3 α β) α 0 :=
  hasDerivAt_inhibitoryRate_zero α β

/-- Fourth numerical benchmark metabolism rate `C ↦ α * C ^ 2 / (1 + β * C ^ 3)`. -/
noncomputable def tableRate4 (α β C : ℝ) : ℝ := α * C ^ 2 / (1 + β * C ^ 3)

/-- Defining equality for `tableRate4`. -/
theorem tableRate4_def (α β C : ℝ) : tableRate4 α β C = α * C ^ 2 / (1 + β * C ^ 3) := rfl

@[simp, grind =]
theorem tableRate4_zero (α β : ℝ) : tableRate4 α β 0 = 0 := by simp [tableRate4]

/-- For `0 < α` and `0 < β`, `tableRate4 α β` satisfies `IsMetabolismRate`. -/
theorem isMetabolismRate_tableRate4 {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    IsMetabolismRate (tableRate4 α β) :=
  isMetabolismRate_of_div
    (continuousOn_const.mul (continuousOn_id.pow 2))
    (continuousOn_const.add (continuousOn_const.mul (continuousOn_id.pow 3)))
    (fun x _ ↦ mul_nonneg hα.le (sq_nonneg x))
    (fun _ hx ↦ add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hβ.le (pow_nonneg hx 3)))
    (fun _ _ ↦ (mul_eq_zero_iff_left hα.ne').trans sq_eq_zero_iff)

/-- `tableRate4 α β` has derivative `0` at `0`. -/
theorem hasDerivAt_tableRate4_zero (α β : ℝ) : HasDerivAt (tableRate4 α β) 0 0 := by
  have hu : HasDerivAt (fun C : ℝ ↦ α * C ^ 2) 0 0 := by
    simpa using (hasDerivAt_pow 2 (0 : ℝ)).const_mul α
  have hv : HasDerivAt (fun C : ℝ ↦ 1 + β * C ^ 3) 0 0 := by
    simpa using ((hasDerivAt_pow 3 (0 : ℝ)).const_mul β).const_add 1
  exact hasDerivAt_div_zero_of_eq_zero_one hu (by norm_num) hv (by norm_num)

end ConcreteRates

/-! ## Quotient Rate Function `g(C)` and Compact-Interval Extrema -/

section QuotientRate

/-- Quotient metabolism rate `g(C)` equal to `f'` at `0` and `f C / C` for `C ≠ 0`. -/
noncomputable def quotientRate (f : ℝ → ℝ) (f' C : ℝ) : ℝ :=
  if C = 0 then f' else f C / C

/-- Defining equality for `quotientRate`. -/
theorem quotientRate_def (f : ℝ → ℝ) (f' C : ℝ) :
    quotientRate f f' C = if C = 0 then f' else f C / C := rfl

@[simp, grind =]
theorem quotientRate_zero (f : ℝ → ℝ) (f' : ℝ) : quotientRate f f' 0 = f' := by
  simp [quotientRate]

/-- Evaluation of `quotientRate` at any nonzero concentration. -/
theorem quotientRate_of_ne_zero (f : ℝ → ℝ) (f' : ℝ) {C : ℝ} (hC : C ≠ 0) :
    quotientRate f f' C = f C / C := by
  simp [quotientRate, hC]

/-- Factorization `C * quotientRate f f' C = f C` whenever `f 0 = 0`. -/
theorem mul_quotientRate {f : ℝ → ℝ} (hf0 : f 0 = 0) (f' C : ℝ) :
    C * quotientRate f f' C = f C := by
  by_cases hC : C = 0
  · simp [hC, hf0]
  · rw [quotientRate_of_ne_zero f f' hC, mul_div_cancel₀ _ hC]

/-- The right-hand derivative of an admissible metabolism rate at `0` is nonnegative. -/
theorem deriv_zero_nonneg_of_isMetabolismRate {f : ℝ → ℝ} {f' : ℝ} (hf : IsMetabolismRate f)
    (hdf : HasDerivWithinAt f f' (Set.Ici 0) 0) : 0 ≤ f' := by
  have hslope := hasDerivWithinAt_iff_tendsto_slope.mp hdf
  have hIoi : Set.Ioi (0 : ℝ) ⊆ Set.Ici 0 \ {0} := fun x hx ↦ ⟨hx.le, hx.ne'⟩
  have hlim : Tendsto (fun x : ℝ ↦ f x / x) (𝓝[>] 0) (𝓝 f') := by
    refine (hslope.mono_left (nhdsWithin_mono 0 hIoi)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    simp [slope, vsub_eq_sub, smul_eq_mul, hf.map_zero, div_eq_inv_mul]
  exact ge_of_tendsto hlim <| by
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    exact div_nonneg (hf.nonneg hx.le) hx.le

/-- Nonnegativity of `quotientRate f f'` on `[0, ∞)` under Property **(P)** and **(P*)**. -/
theorem quotientRate_nonneg {f : ℝ → ℝ} {f' : ℝ} (hf : IsMetabolismRate f)
    (hdf : HasDerivWithinAt f f' (Set.Ici 0) 0) {C : ℝ} (hC : 0 ≤ C) :
    0 ≤ quotientRate f f' C := by
  by_cases h0 : C = 0
  · subst h0
    rw [quotientRate_zero]
    exact deriv_zero_nonneg_of_isMetabolismRate hf hdf
  · rw [quotientRate_of_ne_zero f f' h0]
    exact div_nonneg (hf.nonneg hC) hC

/-- Strict positivity of `quotientRate f f' C` for `0 < C` under Property **(P)**. -/
theorem quotientRate_pos_of_pos {f : ℝ → ℝ} (hf : IsMetabolismRate f) (f' : ℝ) {C : ℝ}
    (hC : 0 < C) : 0 < quotientRate f f' C := by
  rw [quotientRate_of_ne_zero f f' hC.ne']
  exact div_pos (hf.pos_of_pos hC) hC

/-- Continuity of `quotientRate f f'` on `[0, ∞)` under Property **(P)** and **(P*)**. -/
theorem continuousOn_quotientRate {f : ℝ → ℝ} {f' : ℝ} (hf : IsMetabolismRate f)
    (hdf : HasDerivWithinAt f f' (Set.Ici 0) 0) :
    ContinuousOn (quotientRate f f') (Set.Ici 0) := by
  intro C hC
  by_cases h0 : C = 0
  · subst h0
    rw [ContinuousWithinAt, quotientRate_zero]
    have hslope := hasDerivWithinAt_iff_tendsto_slope.mp hdf
    have hIoi : Set.Ioi (0 : ℝ) ⊆ Set.Ici 0 \ {0} := fun x hx ↦ ⟨hx.le, hx.ne'⟩
    have hlim_gt : Tendsto (quotientRate f f') (𝓝[>] 0) (𝓝 f') := by
      refine (hslope.mono_left (nhdsWithin_mono 0 hIoi)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      rw [quotientRate_of_ne_zero f f' hx.ne']
      simp [slope, vsub_eq_sub, smul_eq_mul, hf.map_zero, div_eq_inv_mul]
    have hdecomp : Set.Ici (0 : ℝ) = {0} ∪ Set.Ioi 0 :=
      Set.ext fun x ↦ by simp [le_iff_eq_or_lt, eq_comm]
    rw [hdecomp, nhdsWithin_union, tendsto_sup]
    refine ⟨?_, hlim_gt⟩
    simpa [nhdsWithin_singleton, quotientRate_zero] using tendsto_pure_nhds (quotientRate f f') 0
  · have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm h0)
    have hdiv : ContinuousWithinAt (fun x : ℝ ↦ f x / x) (Set.Ici 0) C :=
      (hf.continuousOn C hC).div continuousWithinAt_id h0
    refine hdiv.congr_of_eventuallyEq ?_ (quotientRate_of_ne_zero f f' h0)
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hCpos)] with x (hx : 0 < x)
    exact quotientRate_of_ne_zero f f' hx.ne'

/-- Maximum `M = max_{0 ≤ C ≤ S₀} g(C)` of `quotientRate f f'` on `[0, S₀]`. -/
noncomputable def quotientRateMax (f : ℝ → ℝ) (f' S₀ : ℝ) : ℝ :=
  sSup (quotientRate f f' '' Set.Icc 0 S₀)

/-- Defining equality for `quotientRateMax`. -/
theorem quotientRateMax_def (f : ℝ → ℝ) (f' S₀ : ℝ) :
    quotientRateMax f f' S₀ = sSup (quotientRate f f' '' Set.Icc 0 S₀) := rfl

/-- Minimum `m = min_{0 ≤ C ≤ S₀} g(C)` of `quotientRate f f'` on `[0, S₀]`. -/
noncomputable def quotientRateMin (f : ℝ → ℝ) (f' S₀ : ℝ) : ℝ :=
  sInf (quotientRate f f' '' Set.Icc 0 S₀)

/-- Defining equality for `quotientRateMin`. -/
theorem quotientRateMin_def (f : ℝ → ℝ) (f' S₀ : ℝ) :
    quotientRateMin f f' S₀ = sInf (quotientRate f f' '' Set.Icc 0 S₀) := rfl

/-- Under Property **(P)** and **(P*)**, for `0 ≤ S₀`, `quotientRateMax f f' S₀` is attained as
the greatest value of `quotientRate f f'` on `[0, S₀]`. -/
theorem isGreatest_quotientRateMax {f : ℝ → ℝ} {f' S₀ : ℝ} (hf : IsMetabolismRate f)
    (hdf : HasDerivWithinAt f f' (Set.Ici 0) 0) (hS₀ : 0 ≤ S₀) :
    IsGreatest (quotientRate f f' '' Set.Icc 0 S₀) (quotientRateMax f f' S₀) := by
  have hcont : ContinuousOn (quotientRate f f') (Set.Icc 0 S₀) :=
    (continuousOn_quotientRate hf hdf).mono Set.Icc_subset_Ici_self
  obtain ⟨c, hc, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hS₀) hcont
  have hgr : IsGreatest (quotientRate f f' '' Set.Icc 0 S₀) (quotientRate f f' c) :=
    ⟨⟨c, hc, rfl⟩, by rintro _ ⟨x, hx, rfl⟩; exact hmax hx⟩
  simpa only [quotientRateMax_def, hgr.csSup_eq] using hgr

/-- Under Property **(P)** and **(P*)**, for `0 ≤ S₀`, `quotientRateMin f f' S₀` is attained as
the least value of `quotientRate f f'` on `[0, S₀]`. -/
theorem isLeast_quotientRateMin {f : ℝ → ℝ} {f' S₀ : ℝ} (hf : IsMetabolismRate f)
    (hdf : HasDerivWithinAt f f' (Set.Ici 0) 0) (hS₀ : 0 ≤ S₀) :
    IsLeast (quotientRate f f' '' Set.Icc 0 S₀) (quotientRateMin f f' S₀) := by
  have hcont : ContinuousOn (quotientRate f f') (Set.Icc 0 S₀) :=
    (continuousOn_quotientRate hf hdf).mono Set.Icc_subset_Ici_self
  obtain ⟨c, hc, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hS₀) hcont
  have hle : IsLeast (quotientRate f f' '' Set.Icc 0 S₀) (quotientRate f f' c) :=
    ⟨⟨c, hc, rfl⟩, by rintro _ ⟨x, hx, rfl⟩; exact hmin hx⟩
  simpa only [quotientRateMin_def, hle.csInf_eq] using hle

/-- Pointwise upper bound `quotientRate f f' C ≤ quotientRateMax f f' S₀` on `[0, S₀]`. -/
theorem quotientRate_le_quotientRateMax {f : ℝ → ℝ} {f' S₀ C : ℝ} (hf : IsMetabolismRate f)
    (hdf : HasDerivWithinAt f f' (Set.Ici 0) 0) (hC : C ∈ Set.Icc 0 S₀) :
    quotientRate f f' C ≤ quotientRateMax f f' S₀ :=
  (isGreatest_quotientRateMax hf hdf (hC.1.trans hC.2)).2 ⟨C, hC, rfl⟩

/-- Pointwise lower bound `quotientRateMin f f' S₀ ≤ quotientRate f f' C` on `[0, S₀]`. -/
theorem quotientRateMin_le_quotientRate {f : ℝ → ℝ} {f' S₀ C : ℝ} (hf : IsMetabolismRate f)
    (hdf : HasDerivWithinAt f f' (Set.Ici 0) 0) (hC : C ∈ Set.Icc 0 S₀) :
    quotientRateMin f f' S₀ ≤ quotientRate f f' C :=
  (isLeast_quotientRateMin hf hdf (hC.1.trans hC.2)).2 ⟨C, hC, rfl⟩

/-- The derivative `f'` at `0` satisfies `quotientRateMin f f' S₀ ≤ f' ≤ quotientRateMax f f' S₀`
for all `0 ≤ S₀`. -/
theorem deriv_zero_mem_Icc_quotientRateMin_max {f : ℝ → ℝ} {f' S₀ : ℝ} (hf : IsMetabolismRate f)
    (hdf : HasDerivWithinAt f f' (Set.Ici 0) 0) (hS₀ : 0 ≤ S₀) :
    f' ∈ Set.Icc (quotientRateMin f f' S₀) (quotientRateMax f f' S₀) := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 S₀ := ⟨le_rfl, hS₀⟩
  exact ⟨by simpa only [quotientRate_zero] using quotientRateMin_le_quotientRate hf hdf h0,
    by simpa only [quotientRate_zero] using quotientRate_le_quotientRateMax hf hdf h0⟩

/-- `quotientRateMax f f' S₀` is nonnegative for `0 ≤ S₀`. -/
theorem quotientRateMax_nonneg {f : ℝ → ℝ} {f' S₀ : ℝ} (hf : IsMetabolismRate f)
    (hdf : HasDerivWithinAt f f' (Set.Ici 0) 0) (hS₀ : 0 ≤ S₀) :
    0 ≤ quotientRateMax f f' S₀ :=
  (quotientRate_nonneg hf hdf le_rfl).trans
    (quotientRate_le_quotientRateMax hf hdf ⟨le_rfl, hS₀⟩)

/-- `quotientRateMin f f' S₀ ≤ quotientRateMax f f' S₀` for `0 ≤ S₀`. -/
theorem quotientRateMin_le_quotientRateMax {f : ℝ → ℝ} {f' S₀ : ℝ} (hf : IsMetabolismRate f)
    (hdf : HasDerivWithinAt f f' (Set.Ici 0) 0) (hS₀ : 0 ≤ S₀) :
    quotientRateMin f f' S₀ ≤ quotientRateMax f f' S₀ :=
  (quotientRateMin_le_quotientRate hf hdf ⟨le_rfl, hS₀⟩).trans
    (quotientRate_le_quotientRateMax hf hdf ⟨le_rfl, hS₀⟩)

/-- `quotientRateMin f f' S₀` is strictly positive if and only if `0 < f'`, for `0 ≤ S₀`. -/
theorem quotientRateMin_pos_iff {f : ℝ → ℝ} {f' S₀ : ℝ} (hf : IsMetabolismRate f)
    (hdf : HasDerivWithinAt f f' (Set.Ici 0) 0) (hS₀ : 0 ≤ S₀) :
    0 < quotientRateMin f f' S₀ ↔ 0 < f' := by
  refine ⟨fun hm ↦ hm.trans_le (deriv_zero_mem_Icc_quotientRateMin_max hf hdf hS₀).1, fun hf' ↦ ?_⟩
  obtain ⟨⟨c, hc, hce⟩, _⟩ := isLeast_quotientRateMin hf hdf hS₀
  rw [← hce]
  by_cases hc0 : c = 0
  · simpa [hc0] using hf'
  · exact quotientRate_pos_of_pos hf f' (lt_of_le_of_ne hc.1 (Ne.symm hc0))

end QuotientRate

end Papers.arxiv_2606_30439
