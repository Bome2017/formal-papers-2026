module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atushi Tanaka, Taksu Cheon, "Which
   Adiabatic Cycles Alter an Action Variable?", arXiv:2610.40671 (v1),
   https://arxiv.org/abs/2610.40671. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.UnitInterval
public import Papers.arxiv_2610_40671.KickedTopModel

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Path
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Action Variable Holonomy, Adiabatic Torus Pumping, and Open-Path Comparison

Formalizes Section III of Atushi Tanaka and Taksu Cheon, *"Which Adiabatic Cycles Alter an Action
Variable?"* (`arXiv:2610.40671v1`, Eqs. (4)–(7), Figures 1–2), under standard Lean axioms:

* **Angle-vector axis branches (`axisPlus`, `axisMinus`, Eq. (4))**: unit rotation-axis selectors
  `±(√(v ⬝ᵥ v))⁻¹ • v` on `ℝ³ \ {0}`, Rodrigues identities `Matrix.angleVectorRot v =
  Matrix.rodrigues (axisPlus v) √(v ⬝ᵥ v) = Matrix.rodrigues (axisMinus v) (-√(v ⬝ᵥ v))`,
  antipodal branch swap `axisPlus (-v) = axisMinus v`, continuity on `{v | v ≠ 0}`, and topological
  obstruction to continuous axis continuation through `v = 0` (`R = I₃`).
* **Angle-vector normalization (`normalizeAngle`, `angleVectorOfAxisAngle`, Eq. (5))**: canonical
  representative in the radius-`π` ball from `(n, θ)`, open-ball bound when `normalizeAngle θ ≠ π`,
  boundary antipodal pair at `normalizeAngle θ = π`, and exact fiber classification of
  `Matrix.angleVectorRot` on `{v | v ⬝ᵥ v ≤ π ^ 2}`.
* **Piecewise-ball cycles, surface crossings `ν(C)`, and holonomy (`PiecewiseBallCycle`,
  `continuedAxis`, Eqs. (6)–(7), Fig. 1)**: continuous continuation of the rotation axis across `k`
  antipodal crossings of `∂B`, uniqueness of continuous axis continuation, grazing-touch
  non-switching (`ν = 0`), concrete single-crossing cycle (`k = 1`, Fig. 1), axis holonomy
  `n₁ = (-1) ^ k • n₀`, and action variable holonomy `I(n₁) = (-1) ^ k * I(n₀)`.
* **Adiabatic torus pumping (`invariantTorus`, Fig. 2)**: invariance of `{S | S ⬝ᵥ S = r ^ 2 ∧
  actionVar n S = I₀}` for even `k`, pumping to the opposite-side torus `actionVar n₀ S = -I₀` for
  odd `k` (disjoint whenever `I₀ ≠ 0`), and fixed-equator exception at `I₀ = 0`.
* **Open-path comparison (`PiecewiseBallPath`, `PiecewiseBallPath.concatRev`)**: comparison of two
  open adiabatic paths `C₀, C₁` sharing the initial point, initial axis, and final rotation matrix
  via the concatenated cycle `C₀ · C₁⁻¹`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2610_40671

/-! ### 1. Angle-vector axis branches and origin obstruction -/

/-- Positive rotation-axis branch `n₊(v) = (√(v ⬝ᵥ v))⁻¹ • v` of an angle vector `v : Fin 3 → ℝ`. -/
noncomputable def axisPlus (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (Real.sqrt (v ⬝ᵥ v))⁻¹ • v

/-- Unapplied form of `axisPlus`. -/
theorem axisPlus_def : axisPlus = fun v : Fin 3 → ℝ ↦ (Real.sqrt (v ⬝ᵥ v))⁻¹ • v := by
  rfl

/-- Simp evaluation of `axisPlus`. -/
@[simp]
theorem axisPlus_apply (v : Fin 3 → ℝ) : axisPlus v = (Real.sqrt (v ⬝ᵥ v))⁻¹ • v := by
  rfl

/-- Negative rotation-axis branch `n₋(v) = -(√(v ⬝ᵥ v))⁻¹ • v` of an angle vector
`v : Fin 3 → ℝ`. -/
noncomputable def axisMinus (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  -((Real.sqrt (v ⬝ᵥ v))⁻¹ • v)

/-- Unapplied form of `axisMinus`. -/
theorem axisMinus_def : axisMinus = fun v : Fin 3 → ℝ ↦ -((Real.sqrt (v ⬝ᵥ v))⁻¹ • v) := by
  rfl

/-- Simp evaluation of `axisMinus`. -/
@[simp]
theorem axisMinus_apply (v : Fin 3 → ℝ) : axisMinus v = -((Real.sqrt (v ⬝ᵥ v))⁻¹ • v) := by
  rfl

/-- `axisMinus v` is the negation of `axisPlus v`. -/
theorem axisMinus_eq_neg_axisPlus (v : Fin 3 → ℝ) : axisMinus v = -axisPlus v := by
  simp

/-- Negating the angle vector swaps `axisPlus` to `axisMinus`. -/
theorem axisPlus_neg_eq_axisMinus (v : Fin 3 → ℝ) : axisPlus (-v) = axisMinus v := by
  simp

/-- Negating the angle vector swaps `axisMinus` to `axisPlus`. -/
theorem axisMinus_neg_eq_axisPlus (v : Fin 3 → ℝ) : axisMinus (-v) = axisPlus v := by
  simp

private lemma dot_self_pos_of_ne_zero {v : Fin 3 → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ v := by
  have hnonneg : 0 ≤ v ⬝ᵥ v := by simpa only [spinNormSq_apply] using spinNormSq_nonneg v
  have hne : v ⬝ᵥ v ≠ 0 := by
    intro h0
    exact hv ((spinNormSq_eq_zero_iff v).mp (by simpa only [spinNormSq_apply] using h0))
  exact lt_of_le_of_ne hnonneg hne.symm

/-- For every nonzero angle vector `v ≠ 0`, `axisPlus v` is a unit vector. -/
theorem axisPlus_dot_self {v : Fin 3 → ℝ} (hv : v ≠ 0) :
    axisPlus v ⬝ᵥ axisPlus v = 1 := by
  have hpos : 0 < v ⬝ᵥ v := dot_self_pos_of_ne_zero hv
  have hsqrt_pos : 0 < Real.sqrt (v ⬝ᵥ v) := Real.sqrt_pos.mpr hpos
  simp only [axisPlus_apply, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  have hsq : Real.sqrt (v ⬝ᵥ v) ^ 2 = v ⬝ᵥ v := Real.sq_sqrt hpos.le
  field_simp [hsqrt_pos.ne']
  linarith

/-- For every nonzero angle vector `v ≠ 0`, `axisMinus v` is a unit vector. -/
theorem axisMinus_dot_self {v : Fin 3 → ℝ} (hv : v ≠ 0) :
    axisMinus v ⬝ᵥ axisMinus v = 1 := by
  rw [axisMinus_eq_neg_axisPlus, neg_dotProduct, dotProduct_neg, neg_neg]
  exact axisPlus_dot_self hv

/-- Positive radial scaling leaves `axisPlus` invariant: `axisPlus (t • n) = n` for unit `n` and
`0 < t`. -/
theorem axisPlus_smul_unit {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) {t : ℝ} (ht : 0 < t) :
    axisPlus (t • n) = n := by
  simp only [axisPlus_apply, dotProduct_smul, smul_dotProduct, hn, smul_eq_mul, mul_one, ← sq,
    Real.sqrt_sq ht.le, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]

/-- Expresses `Matrix.angleVectorRot v` via the positive branch `axisPlus v` and angle
`√(v ⬝ᵥ v)`. -/
theorem angleVectorRot_eq_rodrigues_axisPlus (v : Fin 3 → ℝ) :
    Matrix.angleVectorRot v = Matrix.rodrigues (axisPlus v) (Real.sqrt (v ⬝ᵥ v)) := by
  by_cases hv : v = 0
  · subst hv
    simp [Matrix.rodrigues_zero]
  · have hpos : 0 < Real.sqrt (v ⬝ᵥ v) := Real.sqrt_pos.mpr (dot_self_pos_of_ne_zero hv)
    have hv_eq : v = Real.sqrt (v ⬝ᵥ v) • axisPlus v := by
      rw [axisPlus_apply, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
    conv_lhs => rw [hv_eq]
    exact Matrix.angleVectorRot_smul (axisPlus_dot_self hv) hpos.le

/-- Expresses `Matrix.angleVectorRot v` via the negative branch `axisMinus v` and angle
`-√(v ⬝ᵥ v)`. -/
theorem angleVectorRot_eq_rodrigues_axisMinus (v : Fin 3 → ℝ) :
    Matrix.angleVectorRot v = Matrix.rodrigues (axisMinus v) (-Real.sqrt (v ⬝ᵥ v)) := by
  rw [angleVectorRot_eq_rodrigues_axisPlus, axisMinus_eq_neg_axisPlus, Matrix.rodrigues_neg_neg]

private lemma continuous_dot_self : Continuous (fun v : Fin 3 → ℝ ↦ v ⬝ᵥ v) := by
  have h : (fun v : Fin 3 → ℝ ↦ v ⬝ᵥ v) = fun v ↦ v 0 * v 0 + v 1 * v 1 + v 2 * v 2 := by
    ext v
    simp [dotProduct, Fin.sum_univ_three, add_assoc]
  rw [h]
  exact (((continuous_apply 0).mul (continuous_apply 0)).add
    ((continuous_apply 1).mul (continuous_apply 1))).add
    ((continuous_apply 2).mul (continuous_apply 2))

/-- `axisPlus` is continuous at every nonzero vector `v ≠ 0`. -/
theorem continuousAt_axisPlus {v : Fin 3 → ℝ} (hv : v ≠ 0) : ContinuousAt axisPlus v := by
  have hsqrt_ne : Real.sqrt (v ⬝ᵥ v) ≠ 0 :=
    (Real.sqrt_pos.mpr (dot_self_pos_of_ne_zero hv)).ne'
  have hsqrt_cont : ContinuousAt (fun u : Fin 3 → ℝ ↦ Real.sqrt (u ⬝ᵥ u)) v :=
    (Real.continuous_sqrt.comp continuous_dot_self).continuousAt
  exact (hsqrt_cont.inv₀ hsqrt_ne).smul continuousAt_id

/-- `axisMinus` is continuous at every nonzero vector `v ≠ 0`. -/
theorem continuousAt_axisMinus {v : Fin 3 → ℝ} (hv : v ≠ 0) : ContinuousAt axisMinus v := by
  have h : axisMinus = fun u ↦ -axisPlus u := by
    ext u i
    simp
  rw [h]
  exact (continuousAt_axisPlus hv).neg

/-- Topological obstruction at the identity rotation (`v = 0`): no vector field `f : (Fin 3 → ℝ) →
(Fin 3 → ℝ)` can be continuous at `0` while assigning to every `v` in the punctured open ball
`0 < v ⬝ᵥ v < π ^ 2` a unit fixed axis of `Matrix.angleVectorRot v`. -/
theorem no_continuousAt_zero_unit_axis_selector
    (f : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (hunit : ∀ v, 0 < v ⬝ᵥ v → v ⬝ᵥ v < Real.pi ^ 2 → f v ⬝ᵥ f v = 1)
    (hfix : ∀ v, 0 < v ⬝ᵥ v → v ⬝ᵥ v < Real.pi ^ 2 →
      Matrix.angleVectorRot v *ᵥ f v = f v) :
    ¬ ContinuousAt f 0 := by
  intro hcont
  have he1 : (![1, 0, 0] : Fin 3 → ℝ) ⬝ᵥ ![1, 0, 0] = 1 := by
    simp [dotProduct, Fin.sum_univ_three]
  have he2 : (![0, 1, 0] : Fin 3 → ℝ) ⬝ᵥ ![0, 1, 0] = 1 := by
    simp [dotProduct, Fin.sum_univ_three]
  have hcos_ne : ∀ t : ℝ, 0 < t → t < Real.pi → Real.cos t ≠ 1 := by
    intro t ht0 htpi
    have hlt := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl htpi.le ht0
    rw [Real.cos_zero] at hlt
    exact hlt.ne
  have hf_e1 : ∀ t : ℝ, 0 < t → t < Real.pi → (f (t • ![1, 0, 0]) 0) ^ 2 = 1 := by
    intro t ht0 htpi
    have hdot : (t • (![1, 0, 0] : Fin 3 → ℝ)) ⬝ᵥ (t • ![1, 0, 0]) = t ^ 2 := by
      simp [dotProduct, Fin.sum_univ_three, sq]
    have ht_pos2 : 0 < t ^ 2 := sq_pos_of_pos ht0
    have ht_lt2 : t ^ 2 < Real.pi ^ 2 := by nlinarith
    have hfx := hfix (t • ![1, 0, 0]) (by linarith) (by linarith)
    rw [Matrix.angleVectorRot_smul he1 ht0.le] at hfx
    obtain ⟨c, hc⟩ := (Matrix.rodrigues_mulVec_eq_self_iff he1 (hcos_ne t ht0 htpi) _).mp hfx
    have hu := hunit (t • ![1, 0, 0]) (by linarith) (by linarith)
    rw [hc, dotProduct_smul, smul_dotProduct, he1, smul_eq_mul, smul_eq_mul, mul_one] at hu
    have hc0 : f (t • ![1, 0, 0]) 0 = c := by
      rw [hc]
      simp
    rw [hc0]
    nlinarith
  have hf_e2 : ∀ t : ℝ, 0 < t → t < Real.pi → f (t • ![0, 1, 0]) 0 = 0 := by
    intro t ht0 htpi
    have hdot : (t • (![0, 1, 0] : Fin 3 → ℝ)) ⬝ᵥ (t • ![0, 1, 0]) = t ^ 2 := by
      simp [dotProduct, Fin.sum_univ_three, sq]
    have ht_pos2 : 0 < t ^ 2 := sq_pos_of_pos ht0
    have ht_lt2 : t ^ 2 < Real.pi ^ 2 := by nlinarith
    have hfx := hfix (t • ![0, 1, 0]) (by linarith) (by linarith)
    rw [Matrix.angleVectorRot_smul he2 ht0.le] at hfx
    obtain ⟨c, hc⟩ := (Matrix.rodrigues_mulVec_eq_self_iff he2 (hcos_ne t ht0 htpi) _).mp hfx
    rw [hc]
    simp
  have hcont0 : ContinuousAt (fun v : Fin 3 → ℝ ↦ f v 0) 0 :=
    (continuous_apply 0).continuousAt.comp hcont
  rw [Metric.continuousAt_iff] at hcont0
  obtain ⟨δ, hδ_pos, hδ⟩ := hcont0 (1 / 2) (by norm_num)
  set t := min (δ / 2) (Real.pi / 2)
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have ht_pos : 0 < t := lt_min (by linarith) (by linarith)
  have ht_lt_pi : t < Real.pi := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have ht_lt_δ : t < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hdist1 : dist (t • (![1, 0, 0] : Fin 3 → ℝ)) 0 < δ := by
    rw [dist_zero_right, pi_norm_lt_iff hδ_pos]
    intro i
    fin_cases i <;> simp [abs_of_pos ht_pos, ht_lt_δ, hδ_pos]
  have hdist2 : dist (t • (![0, 1, 0] : Fin 3 → ℝ)) 0 < δ := by
    rw [dist_zero_right, pi_norm_lt_iff hδ_pos]
    intro i
    fin_cases i <;> simp [abs_of_pos ht_pos, ht_lt_δ, hδ_pos]
  have hd1 := hδ hdist1
  have hd2 := hδ hdist2
  rw [Real.dist_eq, hf_e2 t ht_pos ht_lt_pi, zero_sub, abs_neg] at hd2
  rw [Real.dist_eq] at hd1
  have hsq1 := hf_e1 t ht_pos ht_lt_pi
  have habs1 : |f (t • ![1, 0, 0]) 0| = 1 := by
    have h := sq_abs (f (t • ![1, 0, 0]) 0)
    nlinarith [abs_nonneg (f (t • ![1, 0, 0]) 0)]
  have htri := abs_sub_abs_le_abs_sub (f (t • ![1, 0, 0]) 0) (f 0 0)
  linarith

/-! ### 2. Angle-vector normalization from `(n, θ)` and closed-ball fibers -/

/-- Canonical angle normalization into `[0, 2π)` via `θ - 2π ⌊θ / (2π)⌋`. -/
noncomputable def normalizeAngle (θ : ℝ) : ℝ :=
  θ - 2 * Real.pi * ↑⌊θ / (2 * Real.pi)⌋

/-- Unapplied form of `normalizeAngle`. -/
theorem normalizeAngle_def :
    normalizeAngle = fun θ : ℝ ↦ θ - 2 * Real.pi * ↑⌊θ / (2 * Real.pi)⌋ := by
  rfl

/-- Simp evaluation of `normalizeAngle`. -/
@[simp]
theorem normalizeAngle_apply (θ : ℝ) :
    normalizeAngle θ = θ - 2 * Real.pi * ↑⌊θ / (2 * Real.pi)⌋ := by
  rfl

/-- `normalizeAngle θ` always lies in the half-open interval `[0, 2π)`. -/
theorem normalizeAngle_bounds (θ : ℝ) :
    0 ≤ normalizeAngle θ ∧ normalizeAngle θ < 2 * Real.pi := by
  set p := 2 * Real.pi
  have hp : 0 < p := by positivity
  have hle : (⌊θ / p⌋ : ℝ) ≤ θ / p := Int.floor_le (θ / p)
  have hlt : θ / p < (⌊θ / p⌋ : ℝ) + 1 := Int.lt_floor_add_one (θ / p)
  have hmul_le : p * (⌊θ / p⌋ : ℝ) ≤ θ := by
    have h := mul_le_mul_of_nonneg_left hle hp.le
    rwa [mul_div_cancel₀ θ hp.ne'] at h
  have hmul_lt : θ < p * (⌊θ / p⌋ : ℝ) + p := by
    have h := mul_lt_mul_of_pos_left hlt hp
    rwa [mul_div_cancel₀ θ hp.ne', mul_add, mul_one] at h
  rw [normalizeAngle_apply]
  exact ⟨by linarith, by linarith⟩

private lemma rodrigues_sub_two_pi_zmul (n : Fin 3 → ℝ) (θ : ℝ) (k : ℤ) :
    Matrix.rodrigues n (θ - 2 * Real.pi * (k : ℝ)) = Matrix.rodrigues n θ := by
  induction k using Int.induction_on with
  | zero => simp
  | succ m ih =>
    have h : θ - 2 * Real.pi * (((m : ℤ) + 1 : ℤ) : ℝ) =
        (θ - 2 * Real.pi * ((m : ℤ) : ℝ)) - 2 * Real.pi := by
      push_cast
      ring
    rw [h, Matrix.rodrigues_sub_two_pi, ih]
  | pred m ih =>
    have h : θ - 2 * Real.pi * ((-m - 1 : ℤ) : ℝ) =
        (θ - 2 * Real.pi * ((-m : ℤ) : ℝ)) + 2 * Real.pi := by
      push_cast
      ring
    rw [h, Matrix.rodrigues_add_two_pi, ih]

/-- Replacing `θ` by `normalizeAngle θ` preserves `Matrix.rodrigues n θ`. -/
theorem rodrigues_normalizeAngle (n : Fin 3 → ℝ) (θ : ℝ) :
    Matrix.rodrigues n (normalizeAngle θ) = Matrix.rodrigues n θ :=
  rodrigues_sub_two_pi_zmul n θ ⌊θ / (2 * Real.pi)⌋

/-- Canonical angle vector in the ball of radius `π` associated with unit axis `n` and angle `θ`:
`θ' • n` when `0 ≤ θ' ≤ π` and `-(2π - θ') • n` when `π < θ' < 2π`, with `θ' = normalizeAngle θ`. -/
noncomputable def angleVectorOfAxisAngle (n : Fin 3 → ℝ) (θ : ℝ) : Fin 3 → ℝ :=
  if normalizeAngle θ ≤ Real.pi then
    normalizeAngle θ • n
  else
    -((2 * Real.pi - normalizeAngle θ) • n)

/-- Unapplied form of `angleVectorOfAxisAngle`. -/
theorem angleVectorOfAxisAngle_def (n : Fin 3 → ℝ) :
    angleVectorOfAxisAngle n = fun θ ↦
      if normalizeAngle θ ≤ Real.pi then normalizeAngle θ • n
      else -((2 * Real.pi - normalizeAngle θ) • n) := by
  rfl

/-- Simp evaluation of `angleVectorOfAxisAngle`. -/
@[simp]
theorem angleVectorOfAxisAngle_apply (n : Fin 3 → ℝ) (θ : ℝ) :
    angleVectorOfAxisAngle n θ =
      if normalizeAngle θ ≤ Real.pi then normalizeAngle θ • n
      else -((2 * Real.pi - normalizeAngle θ) • n) := by
  rfl

/-- When `normalizeAngle θ ≠ π` and `n` is a unit vector, `angleVectorOfAxisAngle n θ` lies
strictly inside the open ball `{v | v ⬝ᵥ v < π ^ 2}`. -/
theorem angleVectorOfAxisAngle_dot_lt_pi_sq {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1)
    {θ : ℝ} (hθ : normalizeAngle θ ≠ Real.pi) :
    angleVectorOfAxisAngle n θ ⬝ᵥ angleVectorOfAxisAngle n θ < Real.pi ^ 2 := by
  obtain ⟨h0, h2pi⟩ := normalizeAngle_bounds θ
  rw [angleVectorOfAxisAngle_apply]
  split_ifs with hle
  · have hlt : normalizeAngle θ < Real.pi := lt_of_le_of_ne hle hθ
    simp only [dotProduct_smul, smul_dotProduct, hn, smul_eq_mul, mul_one]
    nlinarith
  · have hgt : Real.pi < normalizeAngle θ := not_le.mp hle
    simp only [dotProduct_neg, neg_dotProduct, dotProduct_smul, smul_dotProduct, hn,
      smul_eq_mul, mul_one]
    nlinarith

/-- Reconstructs `Matrix.rodrigues n θ` from `angleVectorOfAxisAngle n θ` for a unit vector `n`. -/
theorem angleVectorRot_angleVectorOfAxisAngle {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (θ : ℝ) :
    Matrix.angleVectorRot (angleVectorOfAxisAngle n θ) = Matrix.rodrigues n θ := by
  obtain ⟨h0, h2pi⟩ := normalizeAngle_bounds θ
  rw [angleVectorOfAxisAngle_apply, ← rodrigues_normalizeAngle n θ]
  split_ifs with hle
  · exact Matrix.angleVectorRot_smul hn h0
  · have hgt : Real.pi < normalizeAngle θ := not_le.mp hle
    have hn_neg : (-n) ⬝ᵥ (-n) = 1 := by simp [hn]
    have hvec : -((2 * Real.pi - normalizeAngle θ) • n) =
        (2 * Real.pi - normalizeAngle θ) • (-n) := by
      rw [smul_neg]
    rw [hvec, Matrix.angleVectorRot_smul hn_neg (by linarith), Matrix.rodrigues_neg_two_pi_sub]

/-- At `normalizeAngle θ = π`, both antipodal boundary vectors `±(π • n)` represent
`Matrix.rodrigues n θ`. -/
theorem angleVectorRot_pi_antipodal_pair {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1)
    {θ : ℝ} (hθ : normalizeAngle θ = Real.pi) :
    Matrix.angleVectorRot (Real.pi • n) = Matrix.rodrigues n θ ∧
      Matrix.angleVectorRot (-(Real.pi • n)) = Matrix.rodrigues n θ := by
  have hpos : 0 ≤ Real.pi := Real.pi_pos.le
  have h1 : Matrix.angleVectorRot (Real.pi • n) = Matrix.rodrigues n θ := by
    rw [Matrix.angleVectorRot_smul hn hpos, ← hθ, rodrigues_normalizeAngle]
  exact ⟨h1, (Matrix.angleVectorRot_neg_pi hn).trans h1⟩

/-- Exact fiber characterization of `Matrix.angleVectorRot` on the closed ball `{v | v ⬝ᵥ v ≤ π²}`:
two angle vectors map to the same rotation matrix if and only if they are equal or lie antipodally
opposite on the boundary sphere `v ⬝ᵥ v = π ^ 2`. -/
theorem angleVectorRot_eq_on_closedBall_iff {u w : Fin 3 → ℝ}
    (hu : u ⬝ᵥ u ≤ Real.pi ^ 2) (hw : w ⬝ᵥ w ≤ Real.pi ^ 2) :
    Matrix.angleVectorRot u = Matrix.angleVectorRot w ↔
      u = w ∨ (u ⬝ᵥ u = Real.pi ^ 2 ∧ w = -u) := by
  constructor
  · intro heq
    have htrace_gt_neg_one : ∀ x : Fin 3 → ℝ, x ⬝ᵥ x < Real.pi ^ 2 →
        -1 < (Matrix.angleVectorRot x).trace := by
      intro x hx
      by_cases hx0 : x = 0
      · subst hx0
        simp [Matrix.trace]
        norm_num
      · have hx_pos : 0 < x ⬝ᵥ x := dot_self_pos_of_ne_zero hx0
        set r := Real.sqrt (x ⬝ᵥ x)
        have hr_pos : 0 < r := Real.sqrt_pos.mpr hx_pos
        have hr_lt : r < Real.pi := by
          rw [← Real.sqrt_sq Real.pi_pos.le]
          exact Real.sqrt_lt_sqrt hx_pos.le hx
        have hcos_gt : -1 < Real.cos r := by
          have h := Real.cos_lt_cos_of_nonneg_of_le_pi hr_pos.le le_rfl hr_lt
          simpa [Real.cos_pi] using h
        rw [angleVectorRot_eq_rodrigues_axisPlus, Matrix.trace_rodrigues (axisPlus_dot_self hx0)]
        linarith
    have htrace_eq_neg_one : ∀ x : Fin 3 → ℝ, x ⬝ᵥ x = Real.pi ^ 2 →
        (Matrix.angleVectorRot x).trace = -1 := by
      intro x hx
      have hx0 : x ≠ 0 := by
        intro h0
        rw [h0, zero_dotProduct] at hx
        nlinarith [Real.pi_pos]
      have hr : Real.sqrt (x ⬝ᵥ x) = Real.pi := by
        rw [hx, Real.sqrt_sq Real.pi_pos.le]
      rw [angleVectorRot_eq_rodrigues_axisPlus, hr, Matrix.trace_rodrigues (axisPlus_dot_self hx0),
        Real.cos_pi]
      ring
    rcases lt_or_eq_of_le hu with hu_lt | hu_eq
    · rcases lt_or_eq_of_le hw with hw_lt | hw_eq
      · exact Or.inl (Matrix.angleVectorRot_injOn_openBall hu_lt hw_lt heq)
      · exfalso
        have ht1 := htrace_gt_neg_one u hu_lt
        have ht2 := htrace_eq_neg_one w hw_eq
        rw [heq, ht2] at ht1
        exact lt_irrefl (-1) ht1
    · rcases lt_or_eq_of_le hw with hw_lt | hw_eq
      · exfalso
        have ht1 := htrace_eq_neg_one u hu_eq
        have ht2 := htrace_gt_neg_one w hw_lt
        rw [← heq, ht1] at ht2
        exact lt_irrefl (-1) ht2
      · have hu0 : u ≠ 0 := by
          intro h0; rw [h0, zero_dotProduct] at hu_eq; nlinarith [Real.pi_pos]
        have hw0 : w ≠ 0 := by
          intro h0; rw [h0, zero_dotProduct] at hw_eq; nlinarith [Real.pi_pos]
        have hru : Real.sqrt (u ⬝ᵥ u) = Real.pi := by rw [hu_eq, Real.sqrt_sq Real.pi_pos.le]
        have hrw : Real.sqrt (w ⬝ᵥ w) = Real.pi := by rw [hw_eq, Real.sqrt_sq Real.pi_pos.le]
        rw [angleVectorRot_eq_rodrigues_axisPlus u, angleVectorRot_eq_rodrigues_axisPlus w,
          hru, hrw] at heq
        have hcos_ne : Real.cos Real.pi ≠ 1 := by rw [Real.cos_pi]; norm_num
        rcases (Matrix.rodrigues_eq_rodrigues_iff (axisPlus_dot_self hu0) (axisPlus_dot_self hw0)
          hcos_ne).mp heq with ⟨hax, _, _⟩ | ⟨hax, _, _⟩
        · left
          calc u = Real.pi • axisPlus u := by
                rw [axisPlus_apply, hru, smul_smul, mul_inv_cancel₀ Real.pi_pos.ne', one_smul]
            _ = Real.pi • axisPlus w := by rw [hax]
            _ = w := by
                rw [axisPlus_apply, hrw, smul_smul, mul_inv_cancel₀ Real.pi_pos.ne', one_smul]
        · right
          refine ⟨hu_eq, ?_⟩
          calc w = Real.pi • axisPlus w := by
                rw [axisPlus_apply, hrw, smul_smul, mul_inv_cancel₀ Real.pi_pos.ne', one_smul]
            _ = Real.pi • (-axisPlus u) := by rw [hax]
            _ = -(Real.pi • axisPlus u) := by rw [smul_neg]
            _ = -u := by
                rw [axisPlus_apply, hru, smul_smul, mul_inv_cancel₀ Real.pi_pos.ne', one_smul]
  · rintro (rfl | ⟨hu_eq, rfl⟩)
    · rfl
    · have hu0 : u ≠ 0 := by
        intro h0; rw [h0, zero_dotProduct] at hu_eq; nlinarith [Real.pi_pos]
      have hru : Real.sqrt (u ⬝ᵥ u) = Real.pi := by rw [hu_eq, Real.sqrt_sq Real.pi_pos.le]
      have hu_smul : u = Real.pi • axisPlus u := by
        rw [axisPlus_apply, hru, smul_smul, mul_inv_cancel₀ Real.pi_pos.ne', one_smul]
      conv_rhs => rw [hu_smul]
      conv_lhs => rw [hu_smul]
      exact (Matrix.angleVectorRot_neg_pi (axisPlus_dot_self hu0)).symm

/-! ### 3. Piecewise-ball cycles, surface crossings, and axis / action holonomy -/

/-- Piecewise-continuous closed adiabatic cycle in the punctured angle-vector ball
`B \ {0} = {v : Fin 3 → ℝ | v ≠ 0 ∧ v ⬝ᵥ v ≤ π ^ 2}` with `k` antipodal crossings of `∂B`. -/
structure PiecewiseBallCycle where
  /-- Number `ν(C)` of antipodal surface crossings on `∂B`. -/
  k : ℕ
  /-- Continuous angle-vector segments `Fin (k + 1) → C(unitInterval, Fin 3 → ℝ)`. -/
  seg : Fin (k + 1) → C(unitInterval, Fin 3 → ℝ)
  /-- Every point on every segment avoids the origin `0` (`R ≠ I₃`). -/
  seg_ne_zero : ∀ (i : Fin (k + 1)) (t : unitInterval), seg i t ≠ 0
  /-- Every point on every segment lies in the closed ball `{v | v ⬝ᵥ v ≤ π ^ 2}`. -/
  seg_dot_le : ∀ (i : Fin (k + 1)) (t : unitInterval), seg i t ⬝ᵥ seg i t ≤ Real.pi ^ 2
  /-- Each interior segment endpoint lies on the boundary sphere `∂B` (`v ⬝ᵥ v = π ^ 2`). -/
  crossing_boundary : ∀ i : Fin k, seg i.castSucc 1 ⬝ᵥ seg i.castSucc 1 = Real.pi ^ 2
  /-- Consecutive segments jump antipodally across `∂B`. -/
  crossing_antipodal : ∀ i : Fin k, seg i.succ 0 = -seg i.castSucc 1
  /-- The cycle closes at the initial angle-vector basepoint `v₀ = seg 0 0`. -/
  closed : seg (Fin.last k) 1 = seg 0 0

/-- Every point along a `PiecewiseBallCycle` has strictly positive squared Euclidean norm. -/
theorem PiecewiseBallCycle.seg_dot_pos (C : PiecewiseBallCycle) (i : Fin (C.k + 1))
    (t : unitInterval) : 0 < C.seg i t ⬝ᵥ C.seg i t :=
  dot_self_pos_of_ne_zero (C.seg_ne_zero i t)

/-- Every point along a `PiecewiseBallCycle` maps to a non-identity rotation matrix `R ≠ 1`. -/
theorem PiecewiseBallCycle.angleVectorRot_ne_one (C : PiecewiseBallCycle) (i : Fin (C.k + 1))
    (t : unitInterval) : Matrix.angleVectorRot (C.seg i t) ≠ 1 := by
  set r := Real.sqrt (C.seg i t ⬝ᵥ C.seg i t)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (C.seg_dot_pos i t)
  have hr_le : r ≤ Real.pi := by
    rw [← Real.sqrt_sq Real.pi_pos.le]
    exact Real.sqrt_le_sqrt (C.seg_dot_le i t)
  rw [angleVectorRot_eq_rodrigues_axisPlus,
    ne_eq, Matrix.rodrigues_eq_one_iff (axisPlus_dot_self (C.seg_ne_zero i t))]
  have hlt := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hr_le hr_pos
  rw [Real.cos_zero] at hlt
  exact hlt.ne

/-- Across each antipodal boundary jump, `Matrix.angleVectorRot` is continuous (`R` does not jump
in `SO(3)`). -/
theorem PiecewiseBallCycle.angleVectorRot_crossing (C : PiecewiseBallCycle) (i : Fin C.k) :
    Matrix.angleVectorRot (C.seg i.succ 0) = Matrix.angleVectorRot (C.seg i.castSucc 1) := by
  refine (angleVectorRot_eq_on_closedBall_iff (C.seg_dot_le _ _) (C.seg_dot_le _ _)).mpr ?_
  right
  rw [C.crossing_antipodal i, neg_dotProduct, dotProduct_neg, neg_neg, neg_neg]
  exact ⟨C.crossing_boundary i, rfl⟩

/-- Alternating branch sign `(-1) ^ m` after `m` antipodal crossings of `∂B`. -/
def branchSign (m : ℕ) : ℝ :=
  (-1 : ℝ) ^ m

/-- Unapplied form of `branchSign`. -/
theorem branchSign_def : branchSign = fun m : ℕ ↦ (-1 : ℝ) ^ m := by
  rfl

/-- Simp evaluation of `branchSign`. -/
@[simp]
theorem branchSign_apply (m : ℕ) : branchSign m = (-1 : ℝ) ^ m := by
  rfl

/-- Propagated unit rotation axis along a `PiecewiseBallCycle`, starting on branch `s₀ ∈ {1, -1}`
and switching between `axisPlus` and `axisMinus` at every antipodal crossing of `∂B`. -/
noncomputable def continuedAxis (C : PiecewiseBallCycle) (s₀ : ℝ) (_hs₀ : s₀ = 1 ∨ s₀ = -1)
    (i : Fin (C.k + 1)) (t : unitInterval) : Fin 3 → ℝ :=
  ((-1 : ℝ) ^ (i : ℕ) * s₀) • axisPlus (C.seg i t)

/-- Simp evaluation of `continuedAxis`. -/
@[simp]
theorem continuedAxis_apply (C : PiecewiseBallCycle) (s₀ : ℝ) (hs₀ : s₀ = 1 ∨ s₀ = -1)
    (i : Fin (C.k + 1)) (t : unitInterval) :
    continuedAxis C s₀ hs₀ i t = ((-1 : ℝ) ^ (i : ℕ) * s₀) • axisPlus (C.seg i t) := by
  rfl

private lemma sign_mul_sq {s₀ : ℝ} (hs₀ : s₀ = 1 ∨ s₀ = -1) (m : ℕ) :
    ((-1 : ℝ) ^ m * s₀) ^ 2 = 1 := by
  have hs2 : s₀ ^ 2 = 1 := by rcases hs₀ with rfl | rfl <;> norm_num
  rw [mul_pow, ← pow_mul, mul_comm m 2, pow_mul]
  norm_num [hs2]

/-- Every `continuedAxis C s₀ hs₀ i t` is a unit vector in `ℝ³`. -/
theorem continuedAxis_dot_self (C : PiecewiseBallCycle) (s₀ : ℝ) (hs₀ : s₀ = 1 ∨ s₀ = -1)
    (i : Fin (C.k + 1)) (t : unitInterval) :
    continuedAxis C s₀ hs₀ i t ⬝ᵥ continuedAxis C s₀ hs₀ i t = 1 := by
  simp only [continuedAxis_apply, dotProduct_smul, smul_dotProduct,
    axisPlus_dot_self (C.seg_ne_zero i t), smul_eq_mul, mul_one, ← sq]
  exact sign_mul_sq hs₀ i

/-- Every `continuedAxis C s₀ hs₀ i t` is a unit rotation axis of
`Matrix.angleVectorRot (C.seg i t)` (fixing it and generating it via `Matrix.rodrigues`). -/
theorem rodrigues_continuedAxis_eq_angleVectorRot (C : PiecewiseBallCycle) (s₀ : ℝ)
    (hs₀ : s₀ = 1 ∨ s₀ = -1) (i : Fin (C.k + 1)) (t : unitInterval) :
    Matrix.rodrigues (continuedAxis C s₀ hs₀ i t)
        (((-1 : ℝ) ^ (i : ℕ) * s₀) * Real.sqrt (C.seg i t ⬝ᵥ C.seg i t)) =
      Matrix.angleVectorRot (C.seg i t) ∧
      Matrix.angleVectorRot (C.seg i t) *ᵥ continuedAxis C s₀ hs₀ i t =
        continuedAxis C s₀ hs₀ i t := by
  have hsign : (-1 : ℝ) ^ (i : ℕ) * s₀ = 1 ∨ (-1 : ℝ) ^ (i : ℕ) * s₀ = -1 :=
    sq_eq_one_iff.mp (sign_mul_sq hs₀ i)
  refine ⟨?_, ?_⟩
  · rw [continuedAxis_apply, angleVectorRot_eq_rodrigues_axisPlus]
    rcases hsign with h1 | h1
    · rw [h1, one_smul, one_mul]
    · rw [h1, neg_one_smul, neg_one_mul, Matrix.rodrigues_neg_neg]
  · rw [angleVectorRot_eq_rodrigues_axisPlus, continuedAxis_apply, Matrix.mulVec_smul,
      Matrix.rodrigues_mulVec_self (axisPlus_dot_self (C.seg_ne_zero i t))]

/-- `continuedAxis` varies continuously along each segment `i : Fin (C.k + 1)`. -/
theorem continuous_continuedAxis_seg (C : PiecewiseBallCycle) (s₀ : ℝ) (hs₀ : s₀ = 1 ∨ s₀ = -1)
    (i : Fin (C.k + 1)) :
    Continuous (fun t : unitInterval ↦ continuedAxis C s₀ hs₀ i t) := by
  have haxis : Continuous (fun t : unitInterval ↦ axisPlus (C.seg i t)) := by
    rw [continuous_iff_continuousAt]
    intro t
    exact (continuousAt_axisPlus (C.seg_ne_zero i t)).comp (C.seg i).continuous.continuousAt
  have heq : (fun t : unitInterval ↦ continuedAxis C s₀ hs₀ i t) =
      fun t ↦ ((-1 : ℝ) ^ (i : ℕ) * s₀) • axisPlus (C.seg i t) := by
    ext t j; simp
  rw [heq]
  exact haxis.const_smul ((-1 : ℝ) ^ (i : ℕ) * s₀)

/-- `continuedAxis` is continuous across every antipodal boundary crossing `i.castSucc 1` to
`i.succ 0`: the antipodal sign `axisPlus (-v) = -axisPlus v` cancels the branch flip `-1`. -/
theorem continuedAxis_crossing (C : PiecewiseBallCycle) (s₀ : ℝ) (hs₀ : s₀ = 1 ∨ s₀ = -1)
    (i : Fin C.k) :
    continuedAxis C s₀ hs₀ i.succ 0 = continuedAxis C s₀ hs₀ i.castSucc 1 := by
  simp only [continuedAxis_apply, Fin.val_succ, Fin.val_castSucc, C.crossing_antipodal i,
    axisPlus_neg_eq_axisMinus, axisMinus_eq_neg_axisPlus, pow_succ, smul_neg]
  ext j
  simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma const_of_pm_one_unitInterval (g : unitInterval → ℝ) (hcont : Continuous g)
    (hpm : ∀ t, g t = 1 ∨ g t = -1) (t : unitInterval) : g t = g 0 := by
  by_contra hne
  have hprod : g 0 = 1 ∧ g t = -1 ∨ g 0 = -1 ∧ g t = 1 := by
    rcases hpm 0 with h0 | h0 <;> rcases hpm t with ht | ht
    · exact False.elim (hne (ht.trans h0.symm))
    · exact Or.inl ⟨h0, ht⟩
    · exact Or.inr ⟨h0, ht⟩
    · exact False.elim (hne (ht.trans h0.symm))
  have hconn : IsConnected (g '' Set.univ) := isConnected_univ.image g hcont.continuousOn
  have h0_mem : (0 : ℝ) ∈ Set.Icc (min (g 0) (g t)) (max (g 0) (g t)) := by
    rcases hprod with ⟨h0, ht⟩ | ⟨h0, ht⟩ <;> simp [h0, ht]
  have hsub : Set.Icc (min (g 0) (g t)) (max (g 0) (g t)) ⊆ g '' Set.univ := by
    rcases le_total (g 0) (g t) with hle | hle
    · rw [min_eq_left hle, max_eq_right hle]
      exact hconn.isPreconnected.Icc_subset ⟨0, trivial, rfl⟩ ⟨t, trivial, rfl⟩
    · rw [min_eq_right hle, max_eq_left hle]
      exact hconn.isPreconnected.Icc_subset ⟨t, trivial, rfl⟩ ⟨0, trivial, rfl⟩
  obtain ⟨u, _, hu0⟩ := hsub h0_mem
  rcases hpm u with hu | hu <;> linarith

/-- Uniqueness of continuous rotation-axis continuation: any segmentwise continuous unit fixed-axis
family along `C` that matches across every crossing and starts at `continuedAxis C s₀ hs₀ 0 0`
equals `continuedAxis C s₀ hs₀` everywhere. -/
theorem continuedAxis_unique (C : PiecewiseBallCycle) (s₀ : ℝ) (hs₀ : s₀ = 1 ∨ s₀ = -1)
    (n_fam : Fin (C.k + 1) → C(unitInterval, Fin 3 → ℝ))
    (hunit : ∀ i t, n_fam i t ⬝ᵥ n_fam i t = 1)
    (hfix : ∀ i t, Matrix.angleVectorRot (C.seg i t) *ᵥ n_fam i t = n_fam i t)
    (hcross : ∀ i : Fin C.k, n_fam i.succ 0 = n_fam i.castSucc 1)
    (hinit : n_fam 0 0 = continuedAxis C s₀ hs₀ 0 0) :
    ∀ (i : Fin (C.k + 1)) (t : unitInterval), n_fam i t = continuedAxis C s₀ hs₀ i t := by
  have hcol : ∀ i t, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ n_fam i t = σ • axisPlus (C.seg i t) := by
    intro i t
    set r := Real.sqrt (C.seg i t ⬝ᵥ C.seg i t)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (C.seg_dot_pos i t)
    have hr_le : r ≤ Real.pi := by
      rw [← Real.sqrt_sq Real.pi_pos.le]
      exact Real.sqrt_le_sqrt (C.seg_dot_le i t)
    have hcos_ne : Real.cos r ≠ 1 := by
      have hlt := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hr_le hr_pos
      rw [Real.cos_zero] at hlt
      exact hlt.ne
    have hfx := hfix i t
    rw [angleVectorRot_eq_rodrigues_axisPlus] at hfx
    obtain ⟨σ, hσ⟩ :=
      (Matrix.rodrigues_mulVec_eq_self_iff (axisPlus_dot_self (C.seg_ne_zero i t)) hcos_ne _).mp hfx
    have hu := hunit i t
    rw [hσ, dotProduct_smul, smul_dotProduct, axisPlus_dot_self (C.seg_ne_zero i t),
      smul_eq_mul, smul_eq_mul, mul_one, ← sq] at hu
    exact ⟨σ, sq_eq_one_iff.mp hu, hσ⟩
  have hseg_const : ∀ i t, n_fam i t ⬝ᵥ axisPlus (C.seg i t) =
      n_fam i 0 ⬝ᵥ axisPlus (C.seg i 0) := by
    intro i t
    refine const_of_pm_one_unitInterval (fun u ↦ n_fam i u ⬝ᵥ axisPlus (C.seg i u)) ?_ ?_ t
    · have h1 : Continuous (fun u : unitInterval ↦ n_fam i u) := (n_fam i).continuous
      have h2 : Continuous (fun u : unitInterval ↦ axisPlus (C.seg i u)) := by
        rw [continuous_iff_continuousAt]
        intro u
        exact (continuousAt_axisPlus (C.seg_ne_zero i u)).comp (C.seg i).continuous.continuousAt
      have heq : (fun u : unitInterval ↦ n_fam i u ⬝ᵥ axisPlus (C.seg i u)) =
          fun u ↦ n_fam i u 0 * axisPlus (C.seg i u) 0 +
            n_fam i u 1 * axisPlus (C.seg i u) 1 +
            n_fam i u 2 * axisPlus (C.seg i u) 2 := by
        ext u; simp [dotProduct, Fin.sum_univ_three, add_assoc]
      rw [heq]
      exact ((((continuous_apply 0).comp h1).mul ((continuous_apply 0).comp h2)).add
        (((continuous_apply 1).comp h1).mul ((continuous_apply 1).comp h2))).add
        (((continuous_apply 2).comp h1).mul ((continuous_apply 2).comp h2))
    · intro u
      obtain ⟨σ, hσ_pm, hσ_eq⟩ := hcol i u
      rw [hσ_eq, smul_dotProduct, axisPlus_dot_self (C.seg_ne_zero i u), smul_eq_mul, mul_one]
      exact hσ_pm
  have hsign_ind : ∀ (m : ℕ) (hm : m < C.k + 1),
      n_fam ⟨m, hm⟩ 0 ⬝ᵥ axisPlus (C.seg ⟨m, hm⟩ 0) = (-1 : ℝ) ^ m * s₀ := by
    intro m
    induction m with
    | zero =>
      intro hm
      have h0 : (⟨0, hm⟩ : Fin (C.k + 1)) = 0 := rfl
      rw [h0, hinit, continuedAxis_apply, Fin.val_zero, pow_zero, one_mul,
        smul_dotProduct, axisPlus_dot_self (C.seg_ne_zero 0 0), smul_eq_mul, mul_one]
    | succ m ih =>
      intro hm
      let idx : Fin C.k := ⟨m, Nat.lt_of_succ_lt_succ hm⟩
      have hsucc : (⟨m + 1, hm⟩ : Fin (C.k + 1)) = idx.succ := rfl
      have hcast : (⟨m, Nat.lt_of_succ_lt hm⟩ : Fin (C.k + 1)) = idx.castSucc := rfl
      rw [hsucc, hcross idx, C.crossing_antipodal idx, axisPlus_neg_eq_axisMinus,
        axisMinus_eq_neg_axisPlus, dotProduct_neg, hseg_const idx.castSucc 1, ← hcast,
        ih (Nat.lt_of_succ_lt hm), pow_succ]
      ring
  intro i t
  obtain ⟨σ, _, hσ_eq⟩ := hcol i t
  have hσ_val : σ = (-1 : ℝ) ^ (i : ℕ) * s₀ := by
    have hd := hseg_const i t
    rw [hσ_eq, smul_dotProduct, axisPlus_dot_self (C.seg_ne_zero i t), smul_eq_mul, mul_one] at hd
    exact hd.trans (hsign_ind i.1 i.2)
  rw [hσ_eq, hσ_val, continuedAxis_apply]

/-- Axis holonomy formula along an adiabatic cycle: after traversing `C`, the continued rotation
axis satisfies `n₁ = (-1) ^ C.k • n₀`. -/
theorem continuedAxis_holonomy (C : PiecewiseBallCycle) (s₀ : ℝ) (hs₀ : s₀ = 1 ∨ s₀ = -1) :
    continuedAxis C s₀ hs₀ (Fin.last C.k) 1 =
      ((-1 : ℝ) ^ C.k) • continuedAxis C s₀ hs₀ 0 0 := by
  simp only [continuedAxis_apply, Fin.val_last, Fin.val_zero, pow_zero, one_mul, C.closed,
    smul_smul]

/-- When the number of surface crossings `C.k` is even, the rotation axis returns unchanged. -/
theorem continuedAxis_holonomy_of_even (C : PiecewiseBallCycle) (s₀ : ℝ) (hs₀ : s₀ = 1 ∨ s₀ = -1)
    (heven : Even C.k) :
    continuedAxis C s₀ hs₀ (Fin.last C.k) 1 = continuedAxis C s₀ hs₀ 0 0 := by
  rw [continuedAxis_holonomy, heven.neg_one_pow, one_smul]

/-- When the number of surface crossings `C.k` is odd, the rotation axis reverses sign (`-n₀`). -/
theorem continuedAxis_holonomy_of_odd (C : PiecewiseBallCycle) (s₀ : ℝ) (hs₀ : s₀ = 1 ∨ s₀ = -1)
    (hodd : Odd C.k) :
    continuedAxis C s₀ hs₀ (Fin.last C.k) 1 = -continuedAxis C s₀ hs₀ 0 0 := by
  rw [continuedAxis_holonomy, hodd.neg_one_pow, neg_one_smul]

/-- Action variable holonomy formula: for every spin vector `S : Fin 3 → ℝ`,
`actionVar n₁ S = (-1) ^ C.k * actionVar n₀ S`. -/
theorem actionVar_holonomy (C : PiecewiseBallCycle) (s₀ : ℝ) (hs₀ : s₀ = 1 ∨ s₀ = -1)
    (S : Fin 3 → ℝ) :
    actionVar (continuedAxis C s₀ hs₀ (Fin.last C.k) 1) S =
      ((-1 : ℝ) ^ C.k) * actionVar (continuedAxis C s₀ hs₀ 0 0) S := by
  rw [continuedAxis_holonomy, actionVar_smul_axis]

/-- Functional form of action variable holonomy: `actionVar n₁ = (-1) ^ C.k • actionVar n₀` as
functions `(Fin 3 → ℝ) → ℝ`. -/
theorem actionVar_holonomy_fun (C : PiecewiseBallCycle) (s₀ : ℝ) (hs₀ : s₀ = 1 ∨ s₀ = -1) :
    actionVar (continuedAxis C s₀ hs₀ (Fin.last C.k) 1) =
      ((-1 : ℝ) ^ C.k) • actionVar (continuedAxis C s₀ hs₀ 0 0) := by
  ext S
  exact actionVar_holonomy C s₀ hs₀ S

/-- Nontrivial action variable holonomy occurs if and only if the surface-crossing count `C.k` is
odd. -/
theorem actionVar_holonomy_ne_iff_odd (C : PiecewiseBallCycle) (s₀ : ℝ) (hs₀ : s₀ = 1 ∨ s₀ = -1) :
    actionVar (continuedAxis C s₀ hs₀ (Fin.last C.k) 1) ≠
      actionVar (continuedAxis C s₀ hs₀ 0 0) ↔ Odd C.k := by
  constructor
  · intro hne
    rcases Nat.even_or_odd C.k with heven | hodd
    · exact False.elim (hne (congrArg actionVar (continuedAxis_holonomy_of_even C s₀ hs₀ heven)))
    · exact hodd
  · intro hodd heq
    set n₀ := continuedAxis C s₀ hs₀ 0 0
    have hn₀ : n₀ ⬝ᵥ n₀ = 1 := continuedAxis_dot_self C s₀ hs₀ 0 0
    have hval := congrFun heq n₀
    rw [continuedAxis_holonomy_of_odd C s₀ hs₀ hodd, actionVar_neg_axis, actionVar_apply, hn₀]
      at hval
    norm_num at hval

/-! ### 4. Grazing boundary touch (`ν = 0`) and concrete single-crossing cycle (`ν = 1`) -/

private noncomputable def glueSegments (f g : C(unitInterval, Fin 3 → ℝ)) (hfg : f 1 = g 0) :
    C(unitInterval, Fin 3 → ℝ) :=
  (({ toContinuousMap := f, source' := rfl, target' := rfl } : Path (f 0) (f 1)).trans
    ({ toContinuousMap := g, source' := hfg.symm, target' := rfl } :
      Path (f 1) (g 1))).toContinuousMap

private lemma glueSegments_zero (f g : C(unitInterval, Fin 3 → ℝ)) (hfg : f 1 = g 0) :
    glueSegments f g hfg 0 = f 0 :=
  (({ toContinuousMap := f, source' := rfl, target' := rfl } : Path (f 0) (f 1)).trans
    ({ toContinuousMap := g, source' := hfg.symm, target' := rfl } : Path (f 1) (g 1))).source

private lemma glueSegments_one (f g : C(unitInterval, Fin 3 → ℝ)) (hfg : f 1 = g 0) :
    glueSegments f g hfg 1 = g 1 :=
  (({ toContinuousMap := f, source' := rfl, target' := rfl } : Path (f 0) (f 1)).trans
    ({ toContinuousMap := g, source' := hfg.symm, target' := rfl } : Path (f 1) (g 1))).target

private lemma glueSegments_mem_union_range (f g : C(unitInterval, Fin 3 → ℝ)) (hfg : f 1 = g 0)
    (t : unitInterval) :
    glueSegments f g hfg t ∈ Set.range f ∪ Set.range g := by
  let p₁ : Path (f 0) (f 1) := { toContinuousMap := f, source' := rfl, target' := rfl }
  let p₂ : Path (f 1) (g 1) := { toContinuousMap := g, source' := hfg.symm, target' := rfl }
  have hmem : (p₁.trans p₂) t ∈ Set.range (p₁.trans p₂) := ⟨t, rfl⟩
  rw [Path.trans_range] at hmem
  exact hmem

/-- Merely touching the boundary sphere `∂B` (`seg₀ 1 ⬝ᵥ seg₀ 1 = π ^ 2`) without an antipodal jump
(`seg₁ 0 = seg₀ 1`) does not switch axis branches (`s₁ = s₀`) and forms a zero-crossing cycle
(`k = 0`) with trivial holonomy `n₁ = n₀`. -/
theorem grazingTouch_no_branch_switch
    (seg₀ seg₁ : C(unitInterval, Fin 3 → ℝ))
    (h0_ne : ∀ t, seg₀ t ≠ 0) (h1_ne : ∀ t, seg₁ t ≠ 0)
    (h0_le : ∀ t, seg₀ t ⬝ᵥ seg₀ t ≤ Real.pi ^ 2)
    (h1_le : ∀ t, seg₁ t ⬝ᵥ seg₁ t ≤ Real.pi ^ 2)
    (_htouch : seg₀ 1 ⬝ᵥ seg₀ 1 = Real.pi ^ 2)
    (hno_jump : seg₁ 0 = seg₀ 1)
    (hclose : seg₁ 1 = seg₀ 0)
    {s₀ s₁ : ℝ} (hs₀ : s₀ = 1 ∨ s₀ = -1) :
    (s₁ • axisPlus (seg₁ 0) = s₀ • axisPlus (seg₀ 1) ↔ s₁ = s₀) ∧
      ∃ C : PiecewiseBallCycle,
        C.k = 0 ∧ C.seg 0 0 = seg₀ 0 ∧
          continuedAxis C s₀ hs₀ (Fin.last C.k) 1 = continuedAxis C s₀ hs₀ 0 0 := by
  refine ⟨?_, ?_⟩
  · rw [hno_jump]
    constructor
    · intro heq
      have hd := congrArg (fun u ↦ u ⬝ᵥ axisPlus (seg₀ 1)) heq
      simpa only [smul_dotProduct, axisPlus_dot_self (h0_ne 1), smul_eq_mul, mul_one] using hd
    · rintro rfl
      rfl
  · let C : PiecewiseBallCycle :=
      { k := 0
        seg := fun _ ↦ glueSegments seg₀ seg₁ hno_jump.symm
        seg_ne_zero := fun _ t ↦ by
          rcases glueSegments_mem_union_range seg₀ seg₁ hno_jump.symm t with ⟨u, hu⟩ | ⟨u, hu⟩
          · rw [← hu]; exact h0_ne u
          · rw [← hu]; exact h1_ne u
        seg_dot_le := fun _ t ↦ by
          rcases glueSegments_mem_union_range seg₀ seg₁ hno_jump.symm t with ⟨u, hu⟩ | ⟨u, hu⟩
          · rw [← hu]; exact h0_le u
          · rw [← hu]; exact h1_le u
        crossing_boundary := fun i ↦ Fin.elim0 i
        crossing_antipodal := fun i ↦ Fin.elim0 i
        closed := by
          rw [glueSegments_one, glueSegments_zero, hclose] }
    exact ⟨C, rfl, glueSegments_zero seg₀ seg₁ hno_jump.symm,
      continuedAxis_holonomy_of_even C s₀ hs₀ Even.zero⟩

private noncomputable def singleCrossSeg0 : C(unitInterval, Fin 3 → ℝ) :=
  ⟨fun t : unitInterval ↦ ((1 + (t : ℝ)) * (Real.pi / 2)) • ![1, 0, 0],
    (((continuous_const.add continuous_subtype_val).mul continuous_const)).smul continuous_const⟩

private noncomputable def singleCrossSeg1 : C(unitInterval, Fin 3 → ℝ) :=
  ⟨fun t : unitInterval ↦
      ((2 - (t : ℝ)) * (Real.pi / 2)) •
        (Real.cos (Real.pi * (1 - (t : ℝ))) • ![1, 0, 0] +
          Real.sin (Real.pi * (1 - (t : ℝ))) • ![0, 1, 0]),
    (((continuous_const.sub continuous_subtype_val).mul continuous_const)).smul
      (((Real.continuous_cos.comp (continuous_const.mul
          (continuous_const.sub continuous_subtype_val))).smul continuous_const).add
        ((Real.continuous_sin.comp (continuous_const.mul
          (continuous_const.sub continuous_subtype_val))).smul continuous_const))⟩

private lemma singleCrossSeg0_dot (t : unitInterval) :
    singleCrossSeg0 t ⬝ᵥ singleCrossSeg0 t = ((1 + (t : ℝ)) * (Real.pi / 2)) ^ 2 := by
  simp only [singleCrossSeg0, ContinuousMap.coe_mk, dotProduct, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_succ,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma singleCrossSeg1_dot (t : unitInterval) :
    singleCrossSeg1 t ⬝ᵥ singleCrossSeg1 t = ((2 - (t : ℝ)) * (Real.pi / 2)) ^ 2 := by
  simp only [singleCrossSeg1, ContinuousMap.coe_mk, dotProduct, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_succ,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  linear_combination
    ((2 - (t : ℝ)) * (Real.pi / 2)) ^ 2 * Real.sin_sq_add_cos_sq (Real.pi * (1 - (t : ℝ)))

/-- Concrete single-crossing cycle (`k = 1`) in the punctured ball `B \ {0}`: starting at
`(π / 2) • ![1, 0, 0]`, segment `0` moves radially outward to `π • ![1, 0, 0] ∈ ∂B`, jumps
antipodally to `-π • ![1, 0, 0]`, and segment `1` returns around the origin in the `(x, y)`-plane
to `(π / 2) • ![1, 0, 0]`. -/
noncomputable def singleCrossingCycle : PiecewiseBallCycle where
  k := 1
  seg := ![singleCrossSeg0, singleCrossSeg1]
  seg_ne_zero := by
    intro i t h0
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    have hpi : 0 < Real.pi := Real.pi_pos
    have hd := congrArg (fun v ↦ v ⬝ᵥ v) h0
    rw [zero_dotProduct] at hd
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, singleCrossSeg0_dot] at hd
      have hpos : 0 < (1 + (t : ℝ)) * (Real.pi / 2) := by nlinarith
      linarith [sq_pos_of_pos hpos]
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, singleCrossSeg1_dot] at hd
      have hpos : 0 < (2 - (t : ℝ)) * (Real.pi / 2) := by nlinarith
      linarith [sq_pos_of_pos hpos]
  seg_dot_le := by
    intro i t
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    have hpi : 0 < Real.pi := Real.pi_pos
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, singleCrossSeg0_dot]
      have h1 : 0 ≤ (1 + (t : ℝ)) * (Real.pi / 2) := by nlinarith
      have h2 : (1 + (t : ℝ)) * (Real.pi / 2) ≤ Real.pi := by nlinarith
      nlinarith
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, singleCrossSeg1_dot]
      have h1 : 0 ≤ (2 - (t : ℝ)) * (Real.pi / 2) := by nlinarith
      have h2 : (2 - (t : ℝ)) * (Real.pi / 2) ≤ Real.pi := by nlinarith
      nlinarith
  crossing_boundary := by
    intro i
    fin_cases i
    simp only [Fin.zero_eta, Fin.castSucc_zero, Matrix.cons_val_zero, singleCrossSeg0_dot,
      Set.Icc.coe_one]
    ring
  crossing_antipodal := by
    intro i
    fin_cases i
    ext j
    fin_cases j <;>
      simp [singleCrossSeg0, singleCrossSeg1, Fin.zero_eta, Fin.succ_zero_eq_one,
        Fin.castSucc_zero, Real.cos_pi, Real.sin_pi];
      ring
  closed := by
    ext j
    fin_cases j <;> simp [singleCrossSeg0, singleCrossSeg1, Fin.last]; ring

/-- Non-vacuity witness: `singleCrossingCycle` has `k = 1` crossing and genuinely reverses the
initial rotation axis `![1, 0, 0]` to `-![1, 0, 0]`. -/
theorem singleCrossingCycle_reverses_axis :
    singleCrossingCycle.k = 1 ∧
      continuedAxis singleCrossingCycle 1 (Or.inl rfl) 0 0 = ![1, 0, 0] ∧
      continuedAxis singleCrossingCycle 1 (Or.inl rfl) (Fin.last singleCrossingCycle.k) 1 =
        -![1, 0, 0] := by
  have he1 : (![1, 0, 0] : Fin 3 → ℝ) ⬝ᵥ ![1, 0, 0] = 1 := by
    simp [dotProduct, Fin.sum_univ_three]
  have hinit : continuedAxis singleCrossingCycle 1 (Or.inl rfl) 0 0 = ![1, 0, 0] := by
    have hseg0 : singleCrossingCycle.seg 0 0 = (Real.pi / 2) • ![1, 0, 0] := by
      ext j
      fin_cases j <;> simp [singleCrossingCycle, singleCrossSeg0]
    rw [continuedAxis_apply, Fin.val_zero, pow_zero, one_mul, one_smul, hseg0]
    exact axisPlus_smul_unit he1 (by positivity)
  refine ⟨rfl, hinit, ?_⟩
  rw [continuedAxis_holonomy_of_odd singleCrossingCycle 1 (Or.inl rfl) ⟨0, rfl⟩, hinit]

/-! ### 5. Adiabatic torus pumping in phase space -/

/-- Instantaneous invariant torus (circle on the spin sphere of radius `r`) labeled by rotation
axis `n` and action-variable value `I₀`. -/
def invariantTorus (n : Fin 3 → ℝ) (r I₀ : ℝ) : Set (Fin 3 → ℝ) :=
  {S : Fin 3 → ℝ | S ⬝ᵥ S = r ^ 2 ∧ actionVar n S = I₀}

/-- Unapplied form of `invariantTorus`. -/
theorem invariantTorus_def (n : Fin 3 → ℝ) (r I₀ : ℝ) :
    invariantTorus n r I₀ = {S : Fin 3 → ℝ | S ⬝ᵥ S = r ^ 2 ∧ actionVar n S = I₀} := by
  rfl

/-- Membership characterization for `invariantTorus`. -/
@[simp]
theorem mem_invariantTorus_iff {n S : Fin 3 → ℝ} {r I₀ : ℝ} :
    S ∈ invariantTorus n r I₀ ↔ S ⬝ᵥ S = r ^ 2 ∧ actionVar n S = I₀ := by
  rfl

/-- `invariantTorus n r I₀` is invariant under `kickedTopStep (Matrix.rodrigues n θ)` for any unit
axis `n`. -/
theorem mem_invariantTorus_kickedTopStep {n S : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) {r I₀ : ℝ}
    (hS : S ∈ invariantTorus n r I₀) (θ : ℝ) :
    kickedTopStep (Matrix.rodrigues n θ) S ∈ invariantTorus n r I₀ := by
  rw [mem_invariantTorus_iff] at hS ⊢
  refine ⟨?_, ?_⟩
  · have hnorm := spinNormSq_kickedTopStep (Matrix.rodrigues_mem_specialOrthogonalGroup hn θ) S
    simpa only [spinNormSq_apply, hS.1] using hnorm
  · rw [actionVar_kickedTopStep hn θ S, hS.2]

/-- Reversing the axis sends `invariantTorus (-n) r I₀` to the opposite-side torus
`invariantTorus n r (-I₀)`. -/
theorem invariantTorus_neg_axis (n : Fin 3 → ℝ) (r I₀ : ℝ) :
    invariantTorus (-n) r I₀ = invariantTorus n r (-I₀) := by
  ext S
  simp only [mem_invariantTorus_iff, actionVar_neg_axis]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩⟩

/-- General torus-pumping formula after one adiabatic cycle `C`: the torus specified by
`actionVar n₁ S = I₀` at the endpoint equals `invariantTorus n₀ r ((-1) ^ C.k * I₀)`. -/
theorem invariantTorus_holonomy (C : PiecewiseBallCycle) (s₀ : ℝ) (hs₀ : s₀ = 1 ∨ s₀ = -1)
    (r I₀ : ℝ) :
    invariantTorus (continuedAxis C s₀ hs₀ (Fin.last C.k) 1) r I₀ =
      invariantTorus (continuedAxis C s₀ hs₀ 0 0) r (((-1 : ℝ) ^ C.k) * I₀) := by
  ext S
  simp only [mem_invariantTorus_iff, actionVar_holonomy]
  have hsq : ((-1 : ℝ) ^ C.k) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm C.k 2, pow_mul]
    norm_num
  constructor
  · rintro ⟨hS, hI⟩
    refine ⟨hS, ?_⟩
    calc actionVar (continuedAxis C s₀ hs₀ 0 0) S
        = ((-1 : ℝ) ^ C.k) ^ 2 * actionVar (continuedAxis C s₀ hs₀ 0 0) S := by
            rw [hsq, one_mul]
      _ = ((-1 : ℝ) ^ C.k) * (((-1 : ℝ) ^ C.k) * actionVar (continuedAxis C s₀ hs₀ 0 0) S) := by
            ring
      _ = ((-1 : ℝ) ^ C.k) * I₀ := by rw [hI]
  · rintro ⟨hS, hI⟩
    refine ⟨hS, ?_⟩
    rw [hI]
    linear_combination I₀ * hsq

/-- For even `C.k`, the invariant torus returns to its original position in phase space. -/
theorem invariantTorus_holonomy_of_even (C : PiecewiseBallCycle) (s₀ : ℝ) (hs₀ : s₀ = 1 ∨ s₀ = -1)
    (heven : Even C.k) (r I₀ : ℝ) :
    invariantTorus (continuedAxis C s₀ hs₀ (Fin.last C.k) 1) r I₀ =
      invariantTorus (continuedAxis C s₀ hs₀ 0 0) r I₀ := by
  rw [invariantTorus_holonomy, heven.neg_one_pow, one_mul]

/-- Adiabatic torus pumping: for odd `C.k`, the invariant torus is pumped to the opposite-side
torus `invariantTorus n₀ r (-I₀)`. -/
theorem invariantTorus_holonomy_of_odd (C : PiecewiseBallCycle) (s₀ : ℝ) (hs₀ : s₀ = 1 ∨ s₀ = -1)
    (hodd : Odd C.k) (r I₀ : ℝ) :
    invariantTorus (continuedAxis C s₀ hs₀ (Fin.last C.k) 1) r I₀ =
      invariantTorus (continuedAxis C s₀ hs₀ 0 0) r (-I₀) := by
  rw [invariantTorus_holonomy, hodd.neg_one_pow, neg_one_mul]

/-- Fixed-torus exception at `I₀ = 0`: the equatorial torus returns to itself regardless of the
parity of `C.k`. -/
theorem invariantTorus_holonomy_zero (C : PiecewiseBallCycle) (s₀ : ℝ) (hs₀ : s₀ = 1 ∨ s₀ = -1)
    (r : ℝ) :
    invariantTorus (continuedAxis C s₀ hs₀ (Fin.last C.k) 1) r 0 =
      invariantTorus (continuedAxis C s₀ hs₀ 0 0) r 0 := by
  rw [invariantTorus_holonomy, mul_zero]

/-- For odd `C.k` and any non-equatorial allowed action value (`-r ≤ I₀ ≤ r`, `I₀ ≠ 0`), the pumped
torus is nonempty and strictly disjoint from (hence distinct from) the initial torus. -/
theorem invariantTorus_pumping_disjoint_of_odd (C : PiecewiseBallCycle) (s₀ : ℝ)
    (hs₀ : s₀ = 1 ∨ s₀ = -1) (hodd : Odd C.k) {r I₀ : ℝ}
    (hlo : -r ≤ I₀) (hhi : I₀ ≤ r) (hI₀ : I₀ ≠ 0) :
    (invariantTorus (continuedAxis C s₀ hs₀ (Fin.last C.k) 1) r I₀).Nonempty ∧
      Disjoint (invariantTorus (continuedAxis C s₀ hs₀ (Fin.last C.k) 1) r I₀)
        (invariantTorus (continuedAxis C s₀ hs₀ 0 0) r I₀) ∧
      invariantTorus (continuedAxis C s₀ hs₀ (Fin.last C.k) 1) r I₀ ≠
        invariantTorus (continuedAxis C s₀ hs₀ 0 0) r I₀ := by
  set n₀ := continuedAxis C s₀ hs₀ 0 0
  set n₁ := continuedAxis C s₀ hs₀ (Fin.last C.k) 1
  have hn₁ : n₁ ⬝ᵥ n₁ = 1 := continuedAxis_dot_self C s₀ hs₀ (Fin.last C.k) 1
  obtain ⟨u₁, hu₁, horth₁⟩ := exists_unit_orth hn₁
  have hrange : invariantTorus n₁ r I₀ = Set.range (torusCircleParam n₁ u₁ r I₀) := by
    rw [invariantTorus_def]
    exact levelSet_eq_range_torusCircleParam hn₁ hu₁ horth₁ hlo hhi
  have hne_empty : (invariantTorus n₁ r I₀).Nonempty := by
    rw [hrange]
    exact ⟨torusCircleParam n₁ u₁ r I₀ 0, 0, rfl⟩
  have hdisj : Disjoint (invariantTorus n₁ r I₀) (invariantTorus n₀ r I₀) := by
    rw [invariantTorus_holonomy_of_odd C s₀ hs₀ hodd, Set.disjoint_left]
    intro S hS1 hS2
    rw [mem_invariantTorus_iff] at hS1 hS2
    exact hI₀ (by linarith [hS1.2, hS2.2])
  refine ⟨hne_empty, hdisj, fun heq ↦ ?_⟩
  obtain ⟨S, hS⟩ := hne_empty
  exact Set.disjoint_left.mp hdisj hS (heq ▸ hS)

/-! ### 6. Open-path comparison via the concatenated cycle `C₀ · C₁⁻¹` -/

/-- Open piecewise-ball adiabatic path in `B \ {0}` with `k` antipodal crossings of `∂B`. -/
structure PiecewiseBallPath where
  /-- Number `ν` of antipodal surface crossings on `∂B`. -/
  k : ℕ
  /-- Continuous angle-vector segments `Fin (k + 1) → C(unitInterval, Fin 3 → ℝ)`. -/
  seg : Fin (k + 1) → C(unitInterval, Fin 3 → ℝ)
  /-- Every point on every segment avoids the origin `0` (`R ≠ I₃`). -/
  seg_ne_zero : ∀ (i : Fin (k + 1)) (t : unitInterval), seg i t ≠ 0
  /-- Every point on every segment lies in `{v | v ⬝ᵥ v ≤ π ^ 2}`. -/
  seg_dot_le : ∀ (i : Fin (k + 1)) (t : unitInterval), seg i t ⬝ᵥ seg i t ≤ Real.pi ^ 2
  /-- Each interior segment endpoint lies on `∂B`. -/
  crossing_boundary : ∀ i : Fin k, seg i.castSucc 1 ⬝ᵥ seg i.castSucc 1 = Real.pi ^ 2
  /-- Consecutive segments jump antipodally across `∂B`. -/
  crossing_antipodal : ∀ i : Fin k, seg i.succ 0 = -seg i.castSucc 1

/-- Propagated rotation axis along an open `PiecewiseBallPath`. -/
noncomputable def continuedPathAxis (P : PiecewiseBallPath) (s₀ : ℝ) (_hs₀ : s₀ = 1 ∨ s₀ = -1)
    (i : Fin (P.k + 1)) (t : unitInterval) : Fin 3 → ℝ :=
  ((-1 : ℝ) ^ (i : ℕ) * s₀) • axisPlus (P.seg i t)

/-- Simp evaluation of `continuedPathAxis`. -/
@[simp]
theorem continuedPathAxis_apply (P : PiecewiseBallPath) (s₀ : ℝ) (hs₀ : s₀ = 1 ∨ s₀ = -1)
    (i : Fin (P.k + 1)) (t : unitInterval) :
    continuedPathAxis P s₀ hs₀ i t = ((-1 : ℝ) ^ (i : ℕ) * s₀) • axisPlus (P.seg i t) := by
  rfl

/-- Initial rotation axis of an open path `P` on branch `s₀`. -/
noncomputable def PiecewiseBallPath.initialAxis (P : PiecewiseBallPath) (s₀ : ℝ)
    (hs₀ : s₀ = 1 ∨ s₀ = -1) : Fin 3 → ℝ :=
  continuedPathAxis P s₀ hs₀ 0 0

/-- Final rotation axis of an open path `P` on branch `s₀`. -/
noncomputable def PiecewiseBallPath.finalAxis (P : PiecewiseBallPath) (s₀ : ℝ)
    (hs₀ : s₀ = 1 ∨ s₀ = -1) : Fin 3 → ℝ :=
  continuedPathAxis P s₀ hs₀ (Fin.last P.k) 1

/-- Simp evaluation of `PiecewiseBallPath.initialAxis`. -/
@[simp]
theorem PiecewiseBallPath.initialAxis_apply (P : PiecewiseBallPath) (s₀ : ℝ)
    (hs₀ : s₀ = 1 ∨ s₀ = -1) :
    P.initialAxis s₀ hs₀ = s₀ • axisPlus (P.seg 0 0) := by
  simp [PiecewiseBallPath.initialAxis]

/-- Simp evaluation of `PiecewiseBallPath.finalAxis`. -/
@[simp]
theorem PiecewiseBallPath.finalAxis_apply (P : PiecewiseBallPath) (s₀ : ℝ)
    (hs₀ : s₀ = 1 ∨ s₀ = -1) :
    P.finalAxis s₀ hs₀ = ((-1 : ℝ) ^ P.k * s₀) • axisPlus (P.seg (Fin.last P.k) 1) := by
  simp [PiecewiseBallPath.finalAxis]

private def revSegment (f : C(unitInterval, Fin 3 → ℝ)) : C(unitInterval, Fin 3 → ℝ) :=
  f.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩

private lemma revSegment_apply (f : C(unitInterval, Fin 3 → ℝ)) (t : unitInterval) :
    revSegment f t = f (unitInterval.symm t) :=
  rfl

/-- Time-reversed open piecewise-ball path `P⁻¹`, preserving the crossing count `k`. -/
def PiecewiseBallPath.reverse (P : PiecewiseBallPath) : PiecewiseBallPath where
  k := P.k
  seg := fun i ↦ revSegment (P.seg (Fin.rev i))
  seg_ne_zero := fun i t ↦ by
    rw [revSegment_apply]
    exact P.seg_ne_zero (Fin.rev i) (unitInterval.symm t)
  seg_dot_le := fun i t ↦ by
    rw [revSegment_apply]
    exact P.seg_dot_le (Fin.rev i) (unitInterval.symm t)
  crossing_boundary := fun i ↦ by
    simp only [revSegment_apply, unitInterval.symm_one, Fin.rev_castSucc,
      P.crossing_antipodal (Fin.rev i), neg_dotProduct, dotProduct_neg, neg_neg]
    exact P.crossing_boundary (Fin.rev i)
  crossing_antipodal := fun i ↦ by
    simp only [revSegment_apply, unitInterval.symm_zero, unitInterval.symm_one,
      Fin.rev_succ, Fin.rev_castSucc, P.crossing_antipodal (Fin.rev i), neg_neg]

private lemma reverse_k (P : PiecewiseBallPath) : P.reverse.k = P.k := rfl

private lemma reverse_seg_zero_zero (P : PiecewiseBallPath) :
    P.reverse.seg 0 0 = P.seg (Fin.last P.k) 1 := by
  change revSegment (P.seg (Fin.rev 0)) 0 = P.seg (Fin.last P.k) 1
  rw [revSegment_apply, unitInterval.symm_zero]
  have hrev : Fin.rev (0 : Fin (P.k + 1)) = Fin.last P.k := by ext; simp
  rw [hrev]

private lemma reverse_seg_last_one (P : PiecewiseBallPath) :
    P.reverse.seg (Fin.last P.reverse.k) 1 = P.seg 0 0 := by
  change revSegment (P.seg (Fin.rev (Fin.last P.k))) 1 = P.seg 0 0
  rw [revSegment_apply, unitInterval.symm_one]
  have hrev : Fin.rev (Fin.last P.k) = 0 := by ext; simp
  rw [hrev]

private noncomputable def transSameSeg (P Q : PiecewiseBallPath)
    (hjoin : P.seg (Fin.last P.k) 1 = Q.seg 0 0) (m : Fin (P.k + Q.k + 1)) :
    C(unitInterval, Fin 3 → ℝ) :=
  if hm : (m : ℕ) < P.k then
    P.seg ⟨m, by omega⟩
  else if _hm0 : (m : ℕ) = P.k then
    glueSegments (P.seg (Fin.last P.k)) (Q.seg 0) hjoin
  else
    Q.seg ⟨(m : ℕ) - P.k, by omega⟩

private lemma transSameSeg_of_lt (P Q : PiecewiseBallPath)
    (hjoin : P.seg (Fin.last P.k) 1 = Q.seg 0 0) {m : Fin (P.k + Q.k + 1)}
    (hm : (m : ℕ) < P.k) :
    transSameSeg P Q hjoin m = P.seg ⟨m, by omega⟩ := by
  simp only [transSameSeg, hm, reduceDIte]

private lemma transSameSeg_of_eq (P Q : PiecewiseBallPath)
    (hjoin : P.seg (Fin.last P.k) 1 = Q.seg 0 0) {m : Fin (P.k + Q.k + 1)}
    (hm : (m : ℕ) = P.k) :
    transSameSeg P Q hjoin m = glueSegments (P.seg (Fin.last P.k)) (Q.seg 0) hjoin := by
  simp only [transSameSeg, hm, Nat.lt_irrefl, reduceDIte]

private lemma transSameSeg_of_gt (P Q : PiecewiseBallPath)
    (hjoin : P.seg (Fin.last P.k) 1 = Q.seg 0 0) {m : Fin (P.k + Q.k + 1)}
    (hm : P.k < (m : ℕ)) :
    transSameSeg P Q hjoin m = Q.seg ⟨(m : ℕ) - P.k, by omega⟩ := by
  have hnlt : ¬ (m : ℕ) < P.k := by omega
  have hne : (m : ℕ) ≠ P.k := by omega
  simp only [transSameSeg, hnlt, hne, reduceDIte]

private noncomputable def transSamePt (P Q : PiecewiseBallPath)
    (hjoin : P.seg (Fin.last P.k) 1 = Q.seg 0 0) : PiecewiseBallPath where
  k := P.k + Q.k
  seg := transSameSeg P Q hjoin
  seg_ne_zero := fun m t ↦ by
    rcases lt_trichotomy (m : ℕ) P.k with hm | hm | hm
    · rw [transSameSeg_of_lt P Q hjoin hm]; exact P.seg_ne_zero _ t
    · rw [transSameSeg_of_eq P Q hjoin hm]
      rcases glueSegments_mem_union_range _ _ hjoin t with ⟨u, hu⟩ | ⟨u, hu⟩
      · rw [← hu]; exact P.seg_ne_zero _ u
      · rw [← hu]; exact Q.seg_ne_zero _ u
    · rw [transSameSeg_of_gt P Q hjoin hm]; exact Q.seg_ne_zero _ t
  seg_dot_le := fun m t ↦ by
    rcases lt_trichotomy (m : ℕ) P.k with hm | hm | hm
    · rw [transSameSeg_of_lt P Q hjoin hm]; exact P.seg_dot_le _ t
    · rw [transSameSeg_of_eq P Q hjoin hm]
      rcases glueSegments_mem_union_range _ _ hjoin t with ⟨u, hu⟩ | ⟨u, hu⟩
      · rw [← hu]; exact P.seg_dot_le _ u
      · rw [← hu]; exact Q.seg_dot_le _ u
    · rw [transSameSeg_of_gt P Q hjoin hm]; exact Q.seg_dot_le _ t
  crossing_boundary := fun i ↦ by
    have hi_bound := i.2
    rcases lt_trichotomy (i.castSucc : ℕ) P.k with hi | hi | hi
    · rw [transSameSeg_of_lt P Q hjoin hi]; exact P.crossing_boundary ⟨i, hi⟩
    · have hq : 0 < Q.k := by simp only [Fin.val_castSucc] at hi; omega
      rw [transSameSeg_of_eq P Q hjoin hi, glueSegments_one]
      exact Q.crossing_boundary ⟨0, hq⟩
    · have hq : (i : ℕ) - P.k < Q.k := by simp only [Fin.val_castSucc] at hi; omega
      rw [transSameSeg_of_gt P Q hjoin hi]
      exact Q.crossing_boundary ⟨(i : ℕ) - P.k, hq⟩
  crossing_antipodal := fun i ↦ by
    have hi_bound := i.2
    by_cases hi1 : (i.succ : ℕ) < P.k
    · have hi0 : (i.castSucc : ℕ) < P.k := by simp only [Fin.val_succ, Fin.val_castSucc] at *; omega
      rw [transSameSeg_of_lt P Q hjoin hi1, transSameSeg_of_lt P Q hjoin hi0]
      exact P.crossing_antipodal ⟨i, hi0⟩
    · by_cases hi0 : (i.castSucc : ℕ) < P.k
      · have heq : (i.succ : ℕ) = P.k := by simp only [Fin.val_succ, Fin.val_castSucc] at *; omega
        rw [transSameSeg_of_eq P Q hjoin heq, glueSegments_zero, transSameSeg_of_lt P Q hjoin hi0]
        have hfl : Fin.last P.k = (⟨i, hi0⟩ : Fin P.k).succ := by
          ext; simp only [Fin.val_last, Fin.val_succ]; simp only [Fin.val_succ] at heq; omega
        rw [hfl]; exact P.crossing_antipodal ⟨i, hi0⟩
      · by_cases heq0 : (i.castSucc : ℕ) = P.k
        · have hq : 0 < Q.k := by simp only [Fin.val_castSucc] at heq0; omega
          have hgt1 : P.k < (i.succ : ℕ) := by
            simp only [Fin.val_succ, Fin.val_castSucc] at *; omega
          rw [transSameSeg_of_gt P Q hjoin hgt1, transSameSeg_of_eq P Q hjoin heq0,
            glueSegments_one]
          have hfin : (⟨(i.succ : ℕ) - P.k, by omega⟩ : Fin (Q.k + 1)) =
              (⟨0, hq⟩ : Fin Q.k).succ := by
            ext; simp only [Fin.val_succ, Fin.val_castSucc] at heq0 ⊢; omega
          rw [hfin]; exact Q.crossing_antipodal ⟨0, hq⟩
        · have hgt0 : P.k < (i.castSucc : ℕ) := by omega
          have hgt1 : P.k < (i.succ : ℕ) := by
            simp only [Fin.val_succ, Fin.val_castSucc] at *; omega
          have hqj : (i : ℕ) - P.k < Q.k := by simp only [Fin.val_castSucc] at hgt0; omega
          rw [transSameSeg_of_gt P Q hjoin hgt1, transSameSeg_of_gt P Q hjoin hgt0]
          let j : Fin Q.k := ⟨(i : ℕ) - P.k, hqj⟩
          have hf1 : (⟨(i.succ : ℕ) - P.k, by omega⟩ : Fin (Q.k + 1)) = j.succ := by
            ext; simp only [j, Fin.val_succ]; simp only [Fin.val_castSucc] at hgt0; omega
          have hf2 : (⟨(i.castSucc : ℕ) - P.k, by omega⟩ : Fin (Q.k + 1)) = j.castSucc := rfl
          rw [hf1, hf2]; exact Q.crossing_antipodal j

private lemma transSamePt_seg_zero_zero (P Q : PiecewiseBallPath)
    (hjoin : P.seg (Fin.last P.k) 1 = Q.seg 0 0) :
    (transSamePt P Q hjoin).seg 0 0 = P.seg 0 0 := by
  change transSameSeg P Q hjoin 0 0 = P.seg 0 0
  rcases eq_or_lt_of_le (Nat.zero_le P.k) with hk0 | hk_pos
  · rw [transSameSeg_of_eq P Q hjoin hk0, glueSegments_zero]
    have hfl : Fin.last P.k = 0 := by ext; simp [← hk0]
    rw [hfl]
  · rw [transSameSeg_of_lt P Q hjoin hk_pos]; rfl

private lemma transSamePt_seg_last_one (P Q : PiecewiseBallPath)
    (hjoin : P.seg (Fin.last P.k) 1 = Q.seg 0 0) :
    (transSamePt P Q hjoin).seg (Fin.last (transSamePt P Q hjoin).k) 1 =
      Q.seg (Fin.last Q.k) 1 := by
  change transSameSeg P Q hjoin (Fin.last (P.k + Q.k)) 1 = Q.seg (Fin.last Q.k) 1
  rcases eq_or_lt_of_le (Nat.zero_le Q.k) with hq0 | hq_pos
  · have heq : (Fin.last (P.k + Q.k) : ℕ) = P.k := by simp [← hq0]
    rw [transSameSeg_of_eq P Q hjoin heq, glueSegments_one]
    have hfl : Fin.last Q.k = 0 := by ext; simp [← hq0]
    rw [hfl]
  · have hgt : P.k < (Fin.last (P.k + Q.k) : ℕ) := by simp; omega
    rw [transSameSeg_of_gt P Q hjoin hgt]
    have hfl : (⟨(Fin.last (P.k + Q.k) : ℕ) - P.k, by omega⟩ : Fin (Q.k + 1)) = Fin.last Q.k := by
      ext; simp
    rw [hfl]

private def transAntipodal (P Q : PiecewiseBallPath)
    (hb : P.seg (Fin.last P.k) 1 ⬝ᵥ P.seg (Fin.last P.k) 1 = Real.pi ^ 2)
    (ha : Q.seg 0 0 = -P.seg (Fin.last P.k) 1) : PiecewiseBallPath where
  k := P.k + Q.k + 1
  seg m := if hm : (m : ℕ) ≤ P.k then P.seg ⟨m, by omega⟩ else Q.seg ⟨(m : ℕ) - (P.k + 1), by omega⟩
  seg_ne_zero m t := by split_ifs <;> [exact P.seg_ne_zero _ t; exact Q.seg_ne_zero _ t]
  seg_dot_le m t := by split_ifs <;> [exact P.seg_dot_le _ t; exact Q.seg_dot_le _ t]
  crossing_boundary i := by
    by_cases hi : (i : ℕ) < P.k
    · have hle : (i : ℕ) ≤ P.k := by omega
      simp only [Fin.val_castSucc, hle, reduceDIte]; exact P.crossing_boundary ⟨i, hi⟩
    · by_cases hi0 : (i : ℕ) = P.k
      · have hle : (i : ℕ) ≤ P.k := by omega
        simp only [Fin.val_castSucc, hle, reduceDIte]
        have hf : (⟨(i : ℕ), by omega⟩ : Fin (P.k + 1)) = Fin.last P.k := by ext; exact hi0
        rw [hf]; exact hb
      · have hnle : ¬ (i : ℕ) ≤ P.k := by omega
        simp only [Fin.val_castSucc, hnle, reduceDIte]
        exact Q.crossing_boundary ⟨(i : ℕ) - (P.k + 1), by omega⟩
  crossing_antipodal i := by
    by_cases hi : (i : ℕ) < P.k
    · have hle1 : (i : ℕ) + 1 ≤ P.k := by omega
      have hle0 : (i : ℕ) ≤ P.k := by omega
      simp only [Fin.val_succ, Fin.val_castSucc, hle1, hle0, reduceDIte]
      exact P.crossing_antipodal ⟨i, hi⟩
    · by_cases hi0 : (i : ℕ) = P.k
      · have hnle1 : ¬ (i : ℕ) + 1 ≤ P.k := by omega
        have hle0 : (i : ℕ) ≤ P.k := by omega
        simp only [Fin.val_succ, Fin.val_castSucc, hnle1, hle0, reduceDIte]
        have hq0 : (⟨(i : ℕ) + 1 - (P.k + 1), by omega⟩ : Fin (Q.k + 1)) = 0 := by ext; simp [hi0]
        have hpl : (⟨(i : ℕ), by omega⟩ : Fin (P.k + 1)) = Fin.last P.k := by ext; exact hi0
        rw [hq0, hpl]; exact ha
      · have hnle1 : ¬ (i : ℕ) + 1 ≤ P.k := by omega
        have hnle0 : ¬ (i : ℕ) ≤ P.k := by omega
        simp only [Fin.val_succ, Fin.val_castSucc, hnle1, hnle0, reduceDIte]
        let j : Fin Q.k := ⟨(i : ℕ) - (P.k + 1), by omega⟩
        have hf1 : (⟨(i : ℕ) + 1 - (P.k + 1), by omega⟩ : Fin (Q.k + 1)) = j.succ := by
          ext; simp [j]; omega
        have hf2 : (⟨(i : ℕ) - (P.k + 1), by omega⟩ : Fin (Q.k + 1)) = j.castSucc := rfl
        rw [hf1, hf2]; exact Q.crossing_antipodal j

private lemma transAntipodal_seg_zero_zero (P Q : PiecewiseBallPath)
    (hb : P.seg (Fin.last P.k) 1 ⬝ᵥ P.seg (Fin.last P.k) 1 = Real.pi ^ 2)
    (ha : Q.seg 0 0 = -P.seg (Fin.last P.k) 1) :
    (transAntipodal P Q hb ha).seg 0 0 = P.seg 0 0 := by
  change (if hm : (0 : ℕ) ≤ P.k then P.seg ⟨0, by omega⟩
    else Q.seg ⟨0 - (P.k + 1), by omega⟩) 0 = P.seg 0 0
  have h0 : (0 : ℕ) ≤ P.k := Nat.zero_le _
  simp only [h0, reduceDIte]; rfl

private lemma transAntipodal_seg_last_one (P Q : PiecewiseBallPath)
    (hb : P.seg (Fin.last P.k) 1 ⬝ᵥ P.seg (Fin.last P.k) 1 = Real.pi ^ 2)
    (ha : Q.seg 0 0 = -P.seg (Fin.last P.k) 1) :
    (transAntipodal P Q hb ha).seg (Fin.last (transAntipodal P Q hb ha).k) 1 =
      Q.seg (Fin.last Q.k) 1 := by
  change (if hm : P.k + Q.k + 1 ≤ P.k then P.seg ⟨P.k + Q.k + 1, by omega⟩
    else Q.seg ⟨P.k + Q.k + 1 - (P.k + 1), by omega⟩) 1 = Q.seg (Fin.last Q.k) 1
  have hnle : ¬ P.k + Q.k + 1 ≤ P.k := by omega
  simp only [hnle, reduceDIte]
  have hfl : (⟨P.k + Q.k + 1 - (P.k + 1), by omega⟩ : Fin (Q.k + 1)) = Fin.last Q.k := by ext; simp
  rw [hfl]

private def toCycleOfClosed (P : PiecewiseBallPath) (hcl : P.seg (Fin.last P.k) 1 = P.seg 0 0) :
    PiecewiseBallCycle :=
  ⟨P.k, P.seg, P.seg_ne_zero, P.seg_dot_le, P.crossing_boundary, P.crossing_antipodal, hcl⟩

/-- Concatenated closed cycle `C₀ · C₁⁻¹` for two open piecewise-ball paths sharing the same
initial ball point `v₀` and the same final rotation matrix `R_final`. -/
noncomputable def PiecewiseBallPath.concatRev (C₀ C₁ : PiecewiseBallPath)
    (hstart : C₀.seg 0 0 = C₁.seg 0 0)
    (hend : Matrix.angleVectorRot (C₀.seg (Fin.last C₀.k) 1) =
      Matrix.angleVectorRot (C₁.seg (Fin.last C₁.k) 1)) :
    PiecewiseBallCycle := by
  classical
  exact
    if hpt : C₀.seg (Fin.last C₀.k) 1 = C₁.seg (Fin.last C₁.k) 1 then
      toCycleOfClosed (transSamePt C₀ C₁.reverse (by rw [reverse_seg_zero_zero, hpt]))
        (by rw [transSamePt_seg_last_one, transSamePt_seg_zero_zero, reverse_seg_last_one, hstart])
    else
      have hant : C₀.seg (Fin.last C₀.k) 1 ⬝ᵥ C₀.seg (Fin.last C₀.k) 1 = Real.pi ^ 2 ∧
          C₁.reverse.seg 0 0 = -C₀.seg (Fin.last C₀.k) 1 := by
        rcases (angleVectorRot_eq_on_closedBall_iff
          (C₀.seg_dot_le _ _) (C₁.seg_dot_le _ _)).mp hend with heq | ⟨hb, ha⟩
        · exact False.elim (hpt heq)
        · rw [reverse_seg_zero_zero]; exact ⟨hb, ha⟩
      toCycleOfClosed (transAntipodal C₀ C₁.reverse hant.1 hant.2)
        (by rw [transAntipodal_seg_last_one, transAntipodal_seg_zero_zero,
          reverse_seg_last_one, hstart])

/-- When `C₀` and `C₁` end at the same angle-vector point in `B \ {0}` (which holds automatically
whenever the final angle vector lies in the open ball `v ⬝ᵥ v < π ^ 2`), the concatenated cycle
`C₀ · C₁⁻¹` has surface-crossing count `ν(C₀ · C₁⁻¹) = C₀.k + C₁.k`. -/
theorem PiecewiseBallPath.concatRev_k_of_same_endPt (C₀ C₁ : PiecewiseBallPath)
    (hstart : C₀.seg 0 0 = C₁.seg 0 0)
    (hend : Matrix.angleVectorRot (C₀.seg (Fin.last C₀.k) 1) =
      Matrix.angleVectorRot (C₁.seg (Fin.last C₁.k) 1))
    (hpt : C₀.seg (Fin.last C₀.k) 1 = C₁.seg (Fin.last C₁.k) 1) :
    (C₀.concatRev C₁ hstart hend).k = C₀.k + C₁.k := by
  classical
  simp only [PiecewiseBallPath.concatRev, hpt, reduceDIte, toCycleOfClosed, transSamePt, reverse_k]

/-- Whenever `C₀`'s endpoint lies in the interior open ball `v ⬝ᵥ v < π ^ 2`, equality of final
rotation matrices forces `C₀` and `C₁` to share the same ball endpoint, so
`(C₀.concatRev C₁ hstart hend).k = C₀.k + C₁.k`. -/
theorem PiecewiseBallPath.concatRev_k_of_openBall_endPt (C₀ C₁ : PiecewiseBallPath)
    (hstart : C₀.seg 0 0 = C₁.seg 0 0)
    (hend : Matrix.angleVectorRot (C₀.seg (Fin.last C₀.k) 1) =
      Matrix.angleVectorRot (C₁.seg (Fin.last C₁.k) 1))
    (hopen : C₀.seg (Fin.last C₀.k) 1 ⬝ᵥ C₀.seg (Fin.last C₀.k) 1 < Real.pi ^ 2) :
    (C₀.concatRev C₁ hstart hend).k = C₀.k + C₁.k := by
  have hpt : C₀.seg (Fin.last C₀.k) 1 = C₁.seg (Fin.last C₁.k) 1 := by
    rcases (angleVectorRot_eq_on_closedBall_iff
      (C₀.seg_dot_le _ _) (C₁.seg_dot_le _ _)).mp hend with heq | ⟨hb, _⟩
    · exact heq
    · exfalso; linarith
  exact C₀.concatRev_k_of_same_endPt C₁ hstart hend hpt

/-- Fundamental open-path axis relation: for any two open paths `C₀, C₁` sharing the initial point,
initial branch `s₀`, and final rotation matrix, their final axes satisfy
`C₀.finalAxis s₀ hs₀ = (-1) ^ (C₀.concatRev C₁ hstart hend).k • C₁.finalAxis s₀ hs₀`. -/
theorem PiecewiseBallPath.finalAxis_eq_holonomy_concatRev (C₀ C₁ : PiecewiseBallPath)
    (hstart : C₀.seg 0 0 = C₁.seg 0 0)
    (hend : Matrix.angleVectorRot (C₀.seg (Fin.last C₀.k) 1) =
      Matrix.angleVectorRot (C₁.seg (Fin.last C₁.k) 1))
    (s₀ : ℝ) (hs₀ : s₀ = 1 ∨ s₀ = -1) :
    C₀.finalAxis s₀ hs₀ =
      ((-1 : ℝ) ^ (C₀.concatRev C₁ hstart hend).k) • C₁.finalAxis s₀ hs₀ := by
  classical
  have hpow2 : (-1 : ℝ) ^ C₁.k * (-1 : ℝ) ^ C₁.k = 1 := by
    rw [← sq, ← pow_mul, mul_comm C₁.k 2, pow_mul]; norm_num
  by_cases hpt : C₀.seg (Fin.last C₀.k) 1 = C₁.seg (Fin.last C₁.k) 1
  · have hk := C₀.concatRev_k_of_same_endPt C₁ hstart hend hpt
    rw [hk, PiecewiseBallPath.finalAxis_apply, PiecewiseBallPath.finalAxis_apply, hpt,
      smul_smul, pow_add]
    congr 1
    calc (-1 : ℝ) ^ C₀.k * s₀
        = (-1 : ℝ) ^ C₀.k * ((-1 : ℝ) ^ C₁.k * (-1 : ℝ) ^ C₁.k) * s₀ := by rw [hpow2, mul_one]
      _ = (-1 : ℝ) ^ C₀.k * (-1 : ℝ) ^ C₁.k * ((-1 : ℝ) ^ C₁.k * s₀) := by ring
  · have hk : (C₀.concatRev C₁ hstart hend).k = C₀.k + C₁.k + 1 := by
      simp only [PiecewiseBallPath.concatRev, hpt, reduceDIte, toCycleOfClosed, transAntipodal,
        reverse_k]
    have hant : C₁.seg (Fin.last C₁.k) 1 = -C₀.seg (Fin.last C₀.k) 1 := by
      rcases (angleVectorRot_eq_on_closedBall_iff
        (C₀.seg_dot_le _ _) (C₁.seg_dot_le _ _)).mp hend with heq | ⟨_, ha⟩
      · exact False.elim (hpt heq)
      · exact ha
    rw [hk, PiecewiseBallPath.finalAxis_apply, PiecewiseBallPath.finalAxis_apply, hant,
      axisPlus_neg_eq_axisMinus, axisMinus_eq_neg_axisPlus, smul_neg, smul_neg, smul_smul]
    ext j
    simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, pow_add, pow_one]
    calc (-1 : ℝ) ^ C₀.k * s₀ * axisPlus (C₀.seg (Fin.last C₀.k) 1) j
        = (-1 : ℝ) ^ C₀.k * ((-1 : ℝ) ^ C₁.k * (-1 : ℝ) ^ C₁.k) * s₀ *
            axisPlus (C₀.seg (Fin.last C₀.k) 1) j := by rw [hpow2, mul_one]
      _ = -((-1 : ℝ) ^ C₀.k * (-1 : ℝ) ^ C₁.k * -1 * ((-1 : ℝ) ^ C₁.k * s₀) *
            axisPlus (C₀.seg (Fin.last C₀.k) 1) j) := by ring

/-- Complete open-path comparison: for two open paths `C₀, C₁` with the same initial point, initial
axis branch `s₀`, and final rotation matrix, setting `ν = (C₀.concatRev C₁ hstart hend).k` (which
equals `C₀.k + C₁.k` whenever the paths meet at the same ball point):
1. The final axes and action variables coincide if and only if `Even ν`.
2. The final axes and action variables are opposite if and only if `Odd ν`.
3. Final tori coincide for `Even ν`, lie on opposite sides (`-I₀`) for `Odd ν`, and always
   coincide at `I₀ = 0`. -/
theorem openPath_comparison (C₀ C₁ : PiecewiseBallPath)
    (hstart : C₀.seg 0 0 = C₁.seg 0 0)
    (hend : Matrix.angleVectorRot (C₀.seg (Fin.last C₀.k) 1) =
      Matrix.angleVectorRot (C₁.seg (Fin.last C₁.k) 1))
    (s₀ : ℝ) (hs₀ : s₀ = 1 ∨ s₀ = -1) :
    let ν := (C₀.concatRev C₁ hstart hend).k
    (C₀.finalAxis s₀ hs₀ = C₁.finalAxis s₀ hs₀ ↔ Even ν) ∧
    (actionVar (C₀.finalAxis s₀ hs₀) = actionVar (C₁.finalAxis s₀ hs₀) ↔ Even ν) ∧
    (C₀.finalAxis s₀ hs₀ = -C₁.finalAxis s₀ hs₀ ↔ Odd ν) ∧
    (actionVar (C₀.finalAxis s₀ hs₀) = -actionVar (C₁.finalAxis s₀ hs₀) ↔ Odd ν) ∧
    (∀ r I₀, Even ν →
      invariantTorus (C₀.finalAxis s₀ hs₀) r I₀ = invariantTorus (C₁.finalAxis s₀ hs₀) r I₀) ∧
    (∀ r I₀, Odd ν →
      invariantTorus (C₀.finalAxis s₀ hs₀) r I₀ = invariantTorus (C₁.finalAxis s₀ hs₀) r (-I₀)) ∧
    (∀ r, invariantTorus (C₀.finalAxis s₀ hs₀) r 0 =
      invariantTorus (C₁.finalAxis s₀ hs₀) r 0) := by
  intro ν
  have hrel := C₀.finalAxis_eq_holonomy_concatRev C₁ hstart hend s₀ hs₀
  have hunit₁ : C₁.finalAxis s₀ hs₀ ⬝ᵥ C₁.finalAxis s₀ hs₀ = 1 := by
    simp only [PiecewiseBallPath.finalAxis_apply, dotProduct_smul, smul_dotProduct,
      axisPlus_dot_self (C₁.seg_ne_zero _ _), smul_eq_mul, mul_one, ← sq]
    exact sign_mul_sq hs₀ C₁.k
  have hax_even : C₀.finalAxis s₀ hs₀ = C₁.finalAxis s₀ hs₀ ↔ Even ν := by
    refine ⟨fun heq ↦ ?_, fun hev ↦ by rw [hrel, hev.neg_one_pow, one_smul]⟩
    rcases Nat.even_or_odd ν with hev | hod
    · exact hev
    · rw [hrel, hod.neg_one_pow, neg_one_smul] at heq
      have hd := congrArg (fun v ↦ v ⬝ᵥ C₁.finalAxis s₀ hs₀) heq
      simp only [neg_dotProduct, hunit₁] at hd; linarith
  have hax_odd : C₀.finalAxis s₀ hs₀ = -C₁.finalAxis s₀ hs₀ ↔ Odd ν := by
    refine ⟨fun heq ↦ ?_, fun hod ↦ by rw [hrel, hod.neg_one_pow, neg_one_smul]⟩
    rcases Nat.even_or_odd ν with hev | hod
    · rw [hrel, hev.neg_one_pow, one_smul] at heq
      have hd := congrArg (fun v ↦ v ⬝ᵥ C₁.finalAxis s₀ hs₀) heq
      simp only [neg_dotProduct, hunit₁] at hd; linarith
    · exact hod
  have hact_even :
      actionVar (C₀.finalAxis s₀ hs₀) = actionVar (C₁.finalAxis s₀ hs₀) ↔ Even ν := by
    refine ⟨fun hact ↦ hax_even.mp ?_, fun hev ↦ congrArg actionVar (hax_even.mpr hev)⟩
    rcases Nat.even_or_odd ν with hev | hod
    · exact hax_even.mpr hev
    · have hv := congrFun hact (C₁.finalAxis s₀ hs₀)
      rw [hax_odd.mpr hod, actionVar_neg_axis, actionVar_apply, hunit₁] at hv; linarith
  have hact_odd :
      actionVar (C₀.finalAxis s₀ hs₀) = -actionVar (C₁.finalAxis s₀ hs₀) ↔ Odd ν := by
    refine ⟨fun hact ↦ hax_odd.mp ?_, fun hod ↦ ?_⟩
    · rcases Nat.even_or_odd ν with hev | hod
      · have hv := congrFun hact (C₁.finalAxis s₀ hs₀)
        rw [hax_even.mpr hev, Pi.neg_apply, actionVar_apply, hunit₁] at hv; linarith
      · exact hax_odd.mpr hod
    · ext S; rw [hax_odd.mpr hod, actionVar_neg_axis, Pi.neg_apply]
  refine ⟨hax_even, hact_even, hax_odd, hact_odd, fun r I₀ hev ↦ by rw [hax_even.mpr hev],
    fun r I₀ hod ↦ by rw [hax_odd.mpr hod, invariantTorus_neg_axis], fun r ↦ ?_⟩
  rcases Nat.even_or_odd ν with hev | hod
  · rw [hax_even.mpr hev]
  · rw [hax_odd.mpr hod, invariantTorus_neg_axis, neg_zero]

end Papers.arxiv_2610_40671
