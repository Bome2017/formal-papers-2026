module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Qinyu Xie, Bin Zhou,
"Semi-Global Exact Prescribed-Time Stabilization of Linear Systems by Bounded Linear
Time-Varying Feedback", arXiv:2609.07281 (v1), https://arxiv.org/abs/2609.07281.
Original paper copyright (c) 2026 Qinyu Xie, Bin Zhou, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv-2609.07281/README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Basic.Real.Sign
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Minimum Feasible Settling Time for Bounded-Input Scalar Linear Systems

This file formalizes the scalar constrained stabilization lower and upper bounds from Section II.B
and Appendix A of Xie–Zhou (*Semi-Global Exact Prescribed-Time Stabilization of Linear Systems by
Bounded Linear Time-Varying Feedback*, arXiv:2609.07281v1). For the scalar constrained linear
system $\dot{x} = -\alpha_0 x + u$ with $|u| \le 1$, $\alpha_0 \ge 0$, and initial-condition ball
$\Omega = \{x \in \mathbb{R} \mid |x| \le D\}$ ($D > 0$), we model solutions in the Carathéodory
integral sense so that piecewise-constant bang-bang optimal controls are genuine trajectories on
$[0, \infty)$, establish the exact closed-form minimum feasible settling time
$$T^*(\Omega) = \begin{cases}
  \frac{1}{\alpha_0} \ln(1 + \alpha_0 D), & \alpha_0 > 0, \\
  D, & \alpha_0 = 0,
\end{cases}$$
characterize the set of admissible settling horizons as $[T^*(\Omega), \infty)$, and prove strict
monotonicity and the derivative $\mathrm{d}T^*/\mathrm{d}D = 1 / (1 + \alpha_0 D) > 0$ together
with right-continuity at $\alpha_0 = 0$.

## Main declarations

* **Carathéodory Trajectories of the Scalar Constrained System**:
  - `IsScalarConstrainedTrajectory`: Carathéodory integral trajectory predicate on
    $[0, \infty)$ for $\dot{x} = -\alpha_0 x + u$ with $|u(t)| \le 1$ and $x(0) = x_0$, together
    with `Papers.«arxiv-2609.07281».isScalarConstrainedTrajectory_def`,
    `Papers.«arxiv-2609.07281».isScalarConstrainedTrajectory_iff`,
    `IsScalarConstrainedTrajectory.apply_zero`, and the classical-derivative bridge
    `Papers.«arxiv-2609.07281».isScalarConstrainedTrajectory_of_hasDerivWithinAt`.
* **Minimum Feasible Settling Time $T^*(\Omega)$**:
  - `scalarAdmissibleTimes`: the set of horizons $T \ge 0$ for which every initial state
    $|x_0| \le D$ admits a constrained trajectory satisfying $x(t) = 0$ for all $t \ge T$.
  - `Papers.«arxiv-2609.07281».scalarMinSettlingTime`: minimum settling time
    $T^*(\Omega) = \inf \mathrm{scalarAdmissibleTimes}(\alpha_0, D)$.
  - `Papers.«arxiv-2609.07281».scalarMinSettlingTimeFormula`: closed-form expression
    $\ln(1 + \alpha_0 D) / \alpha_0$ for $\alpha_0 > 0$ and $D$ for $\alpha_0 = 0$.
  - `Papers.«arxiv-2609.07281».isLeast_scalarAdmissibleTimes`: $T^*(\Omega)$ is the least element of
    `scalarAdmissibleTimes α₀ D` for $\alpha_0 \ge 0$ and $D \ge 0$.
  - `Papers.«arxiv-2609.07281».scalarMinSettlingTime_eq`: closed-form formula for $T^*(\Omega)$ when
    $\alpha_0 \ge 0$ and $D > 0$.
  - `Papers.«arxiv-2609.07281».scalarAdmissibleTimes_eq_Ici`: exact horizon characterization
    `scalarAdmissibleTimes α₀ D = Set.Ici (scalarMinSettlingTime α₀ D)`.
* **Sensitivity, Monotonicity, and Singular-Limit Continuity**:
  - `Papers.«arxiv-2609.07281».hasDerivAt_scalarMinSettlingTime`:
    $\mathrm{d}T^*/\mathrm{d}D = 1 / (1 + \alpha_0 D)$ for $\alpha_0 \ge 0$ and $D > 0$.
  - `strictMonoOn_scalarMinSettlingTime`: strict monotonicity of $D \mapsto T^*(\Omega)$
    on $(0, \infty)$ for $\alpha_0 \ge 0$.
  - `Papers.«arxiv-2609.07281».tendsto_scalarMinSettlingTime_nhdsGT_zero`: right-continuity
    $\lim_{\alpha_0 \downarrow 0} T^*(\alpha_0, D) = T^*(0, D) = D$.

## Source correspondence

* Section II.B, equation `\label{sys2}` (`Papers.«arxiv-2609.07281».IsScalarConstrainedTrajectory`,
  `Papers.«arxiv-2609.07281».isScalarConstrainedTrajectory_of_hasDerivWithinAt`).
* Section II.B & Appendix A, `\label{lm1}`, `\label{eqzb2}`, `\label{uop}`
  (`scalarAdmissibleTimes`, `scalarMinSettlingTime`,
  `scalarMinSettlingTimeFormula`, `isLeast_scalarAdmissibleTimes`,
  `scalarMinSettlingTime_eq`, `scalarAdmissibleTimes_eq_Ici`).
* Section II.B, lines 238–239 (`Papers.«arxiv-2609.07281».hasDerivAt_scalarMinSettlingTime`,
  `Papers.«arxiv-2609.07281».strictMonoOn_scalarMinSettlingTime`,
  `Papers.«arxiv-2609.07281».tendsto_scalarMinSettlingTime_nhdsGT_zero`).

## Formalization notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped Interval Topology

namespace Papers.arxiv_2609_07281

/-! ### 1. Carathéodory trajectories of the scalar constrained linear system -/

/-- `IsScalarConstrainedTrajectory α₀ x₀ u x` states that `x : ℝ → ℝ` is a Carathéodory integral
trajectory on `[0, ∞)` of the scalar constrained linear system `x' = -α₀ x + u` starting from
`x 0 = x₀` under a locally integrable input `u : ℝ → ℝ` satisfying `|u t| ≤ 1` for all `t ≥ 0`. -/
def IsScalarConstrainedTrajectory (α₀ x₀ : ℝ) (u x : ℝ → ℝ) : Prop :=
  (∀ t ≥ 0, IntervalIntegrable u MeasureTheory.volume 0 t) ∧
  (∀ t ≥ 0, |u t| ≤ 1) ∧
  ContinuousOn x (Set.Ici 0) ∧
  ∀ t ≥ 0, x t = x₀ + ∫ s in (0 : ℝ)..t, (-α₀ * x s + u s)

theorem isScalarConstrainedTrajectory_def (α₀ x₀ : ℝ) (u x : ℝ → ℝ) :
    IsScalarConstrainedTrajectory α₀ x₀ u x ↔
      (∀ t ≥ 0, IntervalIntegrable u MeasureTheory.volume 0 t) ∧
      (∀ t ≥ 0, |u t| ≤ 1) ∧
      ContinuousOn x (Set.Ici 0) ∧
      ∀ t ≥ 0, x t = x₀ + ∫ s in (0 : ℝ)..t, (-α₀ * x s + u s) :=
  Iff.rfl

@[simp, grind =]
theorem isScalarConstrainedTrajectory_iff (α₀ x₀ : ℝ) (u x : ℝ → ℝ) :
    IsScalarConstrainedTrajectory α₀ x₀ u x ↔
      (∀ t ≥ 0, IntervalIntegrable u MeasureTheory.volume 0 t) ∧
      (∀ t ≥ 0, |u t| ≤ 1) ∧
      ContinuousOn x (Set.Ici 0) ∧
      ∀ t ≥ 0, x t = x₀ + ∫ s in (0 : ℝ)..t, (-α₀ * x s + u s) :=
  Iff.rfl

/-- Every Carathéodory trajectory of the scalar constrained system satisfies `x 0 = x₀`. -/
theorem IsScalarConstrainedTrajectory.apply_zero {α₀ x₀ : ℝ} {u x : ℝ → ℝ}
    (h : IsScalarConstrainedTrajectory α₀ x₀ u x) : x 0 = x₀ := by
  simpa using h.2.2.2 0 le_rfl

/-- Any continuous curve `x : ℝ → ℝ` on `[0, ∞)` with `x 0 = x₀` whose right derivative within
`[0, ∞)` satisfies `x'(t) = -α₀ * x(t) + u(t)` for a locally integrable input `u` bounded by `1`
is a Carathéodory trajectory in the sense of `IsScalarConstrainedTrajectory`. -/
theorem isScalarConstrainedTrajectory_of_hasDerivWithinAt {α₀ x₀ : ℝ} {u x : ℝ → ℝ}
    (hu_int : ∀ t ≥ 0, IntervalIntegrable u MeasureTheory.volume 0 t)
    (hu_bdd : ∀ t ≥ 0, |u t| ≤ 1)
    (hx_cont : ContinuousOn x (Set.Ici 0))
    (hx_zero : x 0 = x₀)
    (hx_deriv : ∀ t ≥ 0, HasDerivWithinAt x (-α₀ * x t + u t) (Set.Ici 0) t) :
    IsScalarConstrainedTrajectory α₀ x₀ u x := by
  refine ⟨hu_int, hu_bdd, hx_cont, fun t ht ↦ ?_⟩
  have hx_int : IntervalIntegrable (fun s ↦ -α₀ * x s + u s) volume 0 t := by
    have h1 : ContinuousOn (fun s ↦ -α₀ * x s) [[0, t]] := by
      rw [uIcc_of_le ht]
      exact continuousOn_const.mul (hx_cont.mono Icc_subset_Ici_self)
    exact h1.intervalIntegrable.add (hu_int t ht)
  have hftc : ∫ s in (0 : ℝ)..t, (-α₀ * x s + u s) = x t - x 0 :=
    intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht
      (hx_cont.mono Icc_subset_Ici_self)
      (fun s hs ↦ (hx_deriv s hs.1.le).mono (fun y hy ↦ (hs.1.trans hy).le))
      hx_int
  linarith [hx_zero]

/-! ### 2. Admissible settling horizons and closed-form minimum settling time -/

/-- `scalarAdmissibleTimes α₀ D` is the set of nonnegative horizons `T` for which every initial
state `x₀` in `Ω = {x | |x| ≤ D}` can be driven to `0` and held at `0` for all `t ≥ T` by a
constrained trajectory of `x' = -α₀ x + u` with `|u| ≤ 1`. -/
def scalarAdmissibleTimes (α₀ D : ℝ) : Set ℝ :=
  {T : ℝ | 0 ≤ T ∧ ∀ x₀ : ℝ, |x₀| ≤ D →
    ∃ u x : ℝ → ℝ, IsScalarConstrainedTrajectory α₀ x₀ u x ∧ ∀ t ≥ T, x t = 0}

theorem scalarAdmissibleTimes_def (α₀ D : ℝ) :
    scalarAdmissibleTimes α₀ D =
      {T : ℝ | 0 ≤ T ∧ ∀ x₀ : ℝ, |x₀| ≤ D →
        ∃ u x : ℝ → ℝ, IsScalarConstrainedTrajectory α₀ x₀ u x ∧ ∀ t ≥ T, x t = 0} := by
  rfl

@[simp, grind =]
theorem mem_scalarAdmissibleTimes_iff {α₀ D T : ℝ} :
    T ∈ scalarAdmissibleTimes α₀ D ↔
      0 ≤ T ∧ ∀ x₀ : ℝ, |x₀| ≤ D →
        ∃ u x : ℝ → ℝ, IsScalarConstrainedTrajectory α₀ x₀ u x ∧ ∀ t ≥ T, x t = 0 := by
  rfl

/-- The minimum feasible settling time `T*(Ω)` over the symmetric interval `Ω = {x | |x| ≤ D}`
for the scalar constrained linear system `x' = -α₀ x + u`, `|u| ≤ 1`. -/
noncomputable def scalarMinSettlingTime (α₀ D : ℝ) : ℝ :=
  sInf (scalarAdmissibleTimes α₀ D)

theorem scalarMinSettlingTime_def (α₀ D : ℝ) :
    scalarMinSettlingTime α₀ D = sInf (scalarAdmissibleTimes α₀ D) := by
  rfl

/-- The closed-form minimum settling-time expression `ln(1 + α₀ D) / α₀` for `α₀ > 0` and `D`
for `α₀ ≤ 0` (evaluating to `D` at `α₀ = 0`). -/
noncomputable def scalarMinSettlingTimeFormula (α₀ D : ℝ) : ℝ :=
  if α₀ > 0 then Real.log (1 + α₀ * D) / α₀ else D

theorem scalarMinSettlingTimeFormula_def (α₀ D : ℝ) :
    scalarMinSettlingTimeFormula α₀ D =
      if α₀ > 0 then Real.log (1 + α₀ * D) / α₀ else D := by
  rfl

@[simp, grind =]
theorem scalarMinSettlingTimeFormula_of_pos {α₀ : ℝ} (hα : 0 < α₀) (D : ℝ) :
    scalarMinSettlingTimeFormula α₀ D = Real.log (1 + α₀ * D) / α₀ := by
  rw [scalarMinSettlingTimeFormula_def, ite_eq_left hα]

@[simp, grind =]
theorem scalarMinSettlingTimeFormula_zero (D : ℝ) :
    scalarMinSettlingTimeFormula 0 D = D := by
  rw [scalarMinSettlingTimeFormula_def, ite_eq_right (lt_irrefl 0)]

@[simp]
theorem scalarMinSettlingTimeFormula_apply_zero (α₀ : ℝ) :
    scalarMinSettlingTimeFormula α₀ 0 = 0 := by
  by_cases hα : α₀ > 0
  · simp [scalarMinSettlingTimeFormula, hα]
  · simp [scalarMinSettlingTimeFormula, hα]

/-- `scalarMinSettlingTimeFormula α₀ D` is nonnegative whenever `α₀ ≥ 0` and `D ≥ 0`. -/
theorem scalarMinSettlingTimeFormula_nonneg {α₀ D : ℝ} (hα : 0 ≤ α₀) (hD : 0 ≤ D) :
    0 ≤ scalarMinSettlingTimeFormula α₀ D := by
  by_cases hα_pos : α₀ > 0
  · rw [scalarMinSettlingTimeFormula_of_pos hα_pos]
    exact div_nonneg (Real.log_nonneg (by nlinarith)) hα
  · simp only [scalarMinSettlingTimeFormula_def, hα_pos, ↓reduceIte]
    exact hD

/-- `scalarMinSettlingTimeFormula α₀` is monotone on `[0, ∞)` when `α₀ ≥ 0`. -/
theorem monotoneOn_scalarMinSettlingTimeFormula {α₀ : ℝ} (hα : 0 ≤ α₀) :
    MonotoneOn (scalarMinSettlingTimeFormula α₀) (Set.Ici 0) := by
  intro d₁ hd₁ d₂ _ hd
  have hd₁' : 0 ≤ d₁ := hd₁
  by_cases hα_pos : α₀ > 0
  · rw [scalarMinSettlingTimeFormula_of_pos hα_pos, scalarMinSettlingTimeFormula_of_pos hα_pos]
    refine div_le_div_of_nonneg_right ?_ hα
    exact Real.log_le_log (by positivity) (by nlinarith)
  · simp only [scalarMinSettlingTimeFormula_def, hα_pos, ↓reduceIte]
    exact hd

/-! ### 3. Comparison trajectory and proof of the lower bound -/

private noncomputable def lowerModel (α₀ D t : ℝ) : ℝ :=
  if α₀ > 0 then (D + α₀⁻¹) * Real.exp (-α₀ * t) - α₀⁻¹ else D - t

private lemma hasDerivAt_lowerModel (α₀ D t : ℝ) (hα : 0 ≤ α₀) :
    HasDerivAt (lowerModel α₀ D) (-α₀ * lowerModel α₀ D t - 1) t := by
  by_cases hα_pos : α₀ > 0
  · have hα_ne : α₀ ≠ 0 := hα_pos.ne'
    have heq : lowerModel α₀ D = fun s ↦ (D + α₀⁻¹) * Real.exp (-α₀ * s) - α₀⁻¹ := by
      ext s
      simp [lowerModel, hα_pos]
    rw [heq]
    have hd1 : HasDerivAt (fun s ↦ -α₀ * s) (-α₀) t := by
      simpa using (hasDerivAt_id t).const_mul (-α₀)
    have hd2 : HasDerivAt (fun s ↦ (D + α₀⁻¹) * Real.exp (-α₀ * s) - α₀⁻¹)
        ((D + α₀⁻¹) * (Real.exp (-α₀ * t) * (-α₀))) t := by
      simpa using (hd1.exp.const_mul (D + α₀⁻¹)).sub_const α₀⁻¹
    refine hd2.congr_deriv ?_
    field_simp [hα_ne]
    ring
  · have hα_zero : α₀ = 0 := le_antisymm (not_lt.mp hα_pos) hα
    subst hα_zero
    have heq : lowerModel 0 D = fun s ↦ D - s := by
      ext s
      simp [lowerModel]
    rw [heq]
    simpa using (hasDerivAt_id t).const_sub D

private lemma continuous_lowerModel (α₀ D : ℝ) (hα : 0 ≤ α₀) :
    Continuous (lowerModel α₀ D) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_lowerModel α₀ D t hα).continuousAt

private lemma lowerModel_zero (α₀ D : ℝ) : lowerModel α₀ D 0 = D := by
  by_cases hα_pos : α₀ > 0
  · simp [lowerModel, hα_pos]
  · simp [lowerModel, hα_pos]

private lemma lowerModel_integral_eq (α₀ D t : ℝ) (hα : 0 ≤ α₀) :
    lowerModel α₀ D t = D + ∫ s in (0 : ℝ)..t, (-α₀ * lowerModel α₀ D s - 1) := by
  have hint : IntervalIntegrable (fun s ↦ -α₀ * lowerModel α₀ D s - 1) volume 0 t :=
    (((continuous_lowerModel α₀ D hα).const_mul (-α₀)).sub continuous_const).intervalIntegrable 0 t
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hasDerivAt_lowerModel α₀ D s hα) hint
  linarith [lowerModel_zero α₀ D]

private lemma lowerModel_eval_formula {α₀ D : ℝ} (hD : 0 ≤ D) :
    lowerModel α₀ D (scalarMinSettlingTimeFormula α₀ D) = 0 := by
  by_cases hα_pos : α₀ > 0
  · have hα_ne : α₀ ≠ 0 := hα_pos.ne'
    have h1 : 0 < 1 + α₀ * D := by positivity
    rw [scalarMinSettlingTimeFormula_of_pos hα_pos]
    simp only [lowerModel, hα_pos, ↓reduceIte]
    have hexp : -α₀ * (Real.log (1 + α₀ * D) / α₀) = -Real.log (1 + α₀ * D) := by
      field_simp [hα_ne]
    rw [hexp, Real.exp_neg, Real.exp_log h1]
    field_simp [hα_ne, h1.ne']
    ring
  · simp [lowerModel, scalarMinSettlingTimeFormula, hα_pos]

private lemma formula_le_of_lowerModel_nonpos {α₀ D T : ℝ} (hα : 0 ≤ α₀) (hD : 0 ≤ D)
    (hle : lowerModel α₀ D T ≤ 0) :
    scalarMinSettlingTimeFormula α₀ D ≤ T := by
  by_cases hα_pos : α₀ > 0
  · have hα_ne : α₀ ≠ 0 := hα_pos.ne'
    simp only [lowerModel, hα_pos, ↓reduceIte, sub_nonpos] at hle
    rw [scalarMinSettlingTimeFormula_of_pos hα_pos, div_le_iff₀ hα_pos]
    have hmul : (1 + α₀ * D) * Real.exp (-α₀ * T) ≤ 1 := by
      have h2 := mul_le_mul_of_nonneg_left hle hα
      have h3 : α₀ * ((D + α₀⁻¹) * Real.exp (-α₀ * T)) = (1 + α₀ * D) * Real.exp (-α₀ * T) := by
        field_simp [hα_ne]
        ring
      have h4 : α₀ * α₀⁻¹ = 1 := mul_inv_cancel₀ hα_ne
      linarith
    have h1_pos : 0 < 1 + α₀ * D := by positivity
    have hexp_le : 1 + α₀ * D ≤ Real.exp (α₀ * T) := by
      have h5 := mul_le_mul_of_nonneg_right hmul (Real.exp_pos (α₀ * T)).le
      have h6 : (1 + α₀ * D) * Real.exp (-α₀ * T) * Real.exp (α₀ * T) = 1 + α₀ * D := by
        rw [mul_assoc, ← Real.exp_add]
        simp
      linarith
    have hlog := Real.log_le_log h1_pos hexp_le
    rw [Real.log_exp] at hlog
    linarith
  · simp only [lowerModel, scalarMinSettlingTimeFormula_def, hα_pos, ↓reduceIte] at hle ⊢
    linarith

private lemma lowerModel_le_trajectory {α₀ D T : ℝ} {u x : ℝ → ℝ}
    (hα : 0 ≤ α₀) (hT : 0 ≤ T) (htraj : IsScalarConstrainedTrajectory α₀ D u x) :
    lowerModel α₀ D T ≤ x T := by
  rcases htraj with ⟨hu_int, hu_bdd, hx_cont, hx_eq⟩
  let z := lowerModel α₀ D
  let w : ℝ → ℝ := fun t ↦ if 0 ≤ t then x t - z t else 0
  have hw_cont : Continuous w := by
    refine continuous_if_le continuous_const continuous_id
      (hx_cont.sub (continuous_lowerModel α₀ D hα).continuousOn) continuousOn_const ?_
    intro t ht
    subst ht
    have hx0 : x 0 = D := by simpa using hx_eq 0 le_rfl
    simp [z, hx0, lowerModel_zero]
  let F : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, (-α₀ * w s)
  have hF_deriv : ∀ t : ℝ, HasDerivAt F (-α₀ * w t) t := fun t ↦
    (hw_cont.const_mul (-α₀)).integral_hasStrictDerivAt 0 t |>.hasDerivAt
  let h : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, (u s + 1)
  have hh_int : ∀ t ∈ Icc 0 T, IntervalIntegrable (fun s ↦ u s + 1) volume 0 t :=
    fun t ht ↦ (hu_int t ht.1).add intervalIntegrable_const
  have hh_cont : ContinuousOn h (Icc 0 T) := by
    have hintT : IntervalIntegrable (fun s ↦ u s + 1) volume 0 T := hh_int T ⟨hT, le_rfl⟩
    simpa [uIcc_of_le hT] using
      intervalIntegral.continuousOn_primitive_interval' hintT (left_mem_uIcc (a := 0) (b := T))
  have hh_le : ∀ t ∈ Icc 0 T, h t ≤ h T := by
    intro t ht
    have hint_tT : IntervalIntegrable (fun s ↦ u s + 1) volume t T := by
      have hintT : IntervalIntegrable (fun s ↦ u s + 1) volume 0 T := hh_int T ⟨hT, le_rfl⟩
      exact (IntervalIntegrable.trans_iff (by rwa [uIcc_of_le hT])).mp hintT |>.2
    have hsplit : h t + ∫ s in t..T, (u s + 1) = h T :=
      intervalIntegral.integral_add_adjacent_intervals (hh_int t ht) hint_tT
    have hnonneg : 0 ≤ ∫ s in t..T, (u s + 1) := by
      refine intervalIntegral.integral_nonneg ht.2 fun s hs ↦ ?_
      have hs0 : 0 ≤ s := ht.1.trans hs.1
      have hub := neg_le_of_abs_le (hu_bdd s hs0)
      linarith
    linarith
  have hh_T_nonneg : 0 ≤ h T := by
    have h0 : h 0 = 0 := by simp [h]
    linarith [hh_le 0 ⟨le_rfl, hT⟩]
  have hw_decomp : ∀ t ≥ 0, w t = F t + h t := by
    intro t ht
    have hw_on : EqOn (fun s ↦ -α₀ * w s) (fun s ↦ -α₀ * (x s - z s)) [[0, t]] := by
      rw [uIcc_of_le ht]
      intro s hs
      simp [w, hs.1]
    have hF_eq : F t = ∫ s in (0 : ℝ)..t, (-α₀ * (x s - z s)) :=
      intervalIntegral.integral_congr hw_on
    have hint_x : IntervalIntegrable (fun s ↦ -α₀ * x s + u s) volume 0 t := by
      have hc : ContinuousOn (fun s ↦ -α₀ * x s) [[0, t]] := by
        rw [uIcc_of_le ht]
        exact continuousOn_const.mul (hx_cont.mono Icc_subset_Ici_self)
      exact hc.intervalIntegrable.add (hu_int t ht)
    have hint_z : IntervalIntegrable (fun s ↦ -α₀ * z s - 1) volume 0 t :=
      (((continuous_lowerModel α₀ D hα).const_mul (-α₀)).sub continuous_const).intervalIntegrable
        0 t
    have hdiff :
        (∫ s in (0 : ℝ)..t, (-α₀ * x s + u s)) - (∫ s in (0 : ℝ)..t, (-α₀ * z s - 1)) =
          ∫ s in (0 : ℝ)..t, ((-α₀ * (x s - z s)) + (u s + 1)) := by
      rw [← intervalIntegral.integral_sub hint_x hint_z]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      ring
    have hint_wxz : IntervalIntegrable (fun s ↦ -α₀ * (x s - z s)) volume 0 t := by
      have hc : ContinuousOn (fun s ↦ -α₀ * (x s - z s)) [[0, t]] := by
        rw [uIcc_of_le ht]
        exact continuousOn_const.mul
          ((hx_cont.mono Icc_subset_Ici_self).sub (continuous_lowerModel α₀ D hα).continuousOn)
      exact hc.intervalIntegrable
    have hint_u1 : IntervalIntegrable (fun s ↦ u s + 1) volume 0 t :=
      (hu_int t ht).add intervalIntegrable_const
    have hsum :
        ∫ s in (0 : ℝ)..t, ((-α₀ * (x s - z s)) + (u s + 1)) =
          (∫ s in (0 : ℝ)..t, (-α₀ * (x s - z s))) + h t :=
      intervalIntegral.integral_add hint_wxz hint_u1
    have hx_t := hx_eq t ht
    have hz_t := lowerModel_integral_eq α₀ D t hα
    have hw_t : w t = x t - z t := ite_eq_left ht
    linarith
  let G : ℝ → ℝ := fun t ↦ Real.exp (α₀ * t) * F t
  have hG_deriv : ∀ t ∈ Icc 0 T, HasDerivAt G (-α₀ * Real.exp (α₀ * t) * h t) t := by
    intro t ht
    have hd_exp : HasDerivAt (fun s ↦ Real.exp (α₀ * s)) (Real.exp (α₀ * t) * α₀) t := by
      simpa using ((hasDerivAt_id t).const_mul α₀).exp
    have hd_prod := hd_exp.mul (hF_deriv t)
    refine hd_prod.congr_deriv ?_
    rw [hw_decomp t ht.1]
    ring
  have hexp_cont : Continuous (fun t ↦ -α₀ * Real.exp (α₀ * t)) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hG_int : IntervalIntegrable (fun t ↦ -α₀ * Real.exp (α₀ * t) * h t) volume 0 T := by
    have hc : ContinuousOn (fun t ↦ -α₀ * Real.exp (α₀ * t) * h t) [[0, T]] := by
      rw [uIcc_of_le hT]
      exact hexp_cont.continuousOn.mul hh_cont
    exact hc.intervalIntegrable
  have hG_ftc : ∫ t in (0 : ℝ)..T, (-α₀ * Real.exp (α₀ * t) * h t) = G T - G 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ hG_deriv t (by rwa [uIcc_of_le hT] at ht)) hG_int
  have hG0 : G 0 = 0 := by simp [G, F]
  have hexp_int : IntervalIntegrable (fun t ↦ -α₀ * Real.exp (α₀ * t) * h T) volume 0 T :=
    (hexp_cont.mul continuous_const).intervalIntegrable 0 T
  have hG_bound : ∫ t in (0 : ℝ)..T, (-α₀ * Real.exp (α₀ * t) * h T) ≤ G T := by
    have hmono := intervalIntegral.integral_mono_on hT hexp_int hG_int fun t ht ↦ by
      have hnonpos : -α₀ * Real.exp (α₀ * t) ≤ 0 := by
        have hexp_pos := (Real.exp_pos (α₀ * t)).le
        nlinarith
      exact mul_le_mul_of_nonpos_left (hh_le t ht) hnonpos
    linarith
  have hexp_ftc :
      ∫ t in (0 : ℝ)..T, (-α₀ * Real.exp (α₀ * t) * h T) = (1 - Real.exp (α₀ * T)) * h T := by
    let H : ℝ → ℝ := fun t ↦ -Real.exp (α₀ * t) * h T
    have hH_deriv : ∀ t ∈ [[0, T]], HasDerivAt H (-α₀ * Real.exp (α₀ * t) * h T) t := by
      intro t _
      have hd : HasDerivAt (fun s ↦ Real.exp (α₀ * s)) (Real.exp (α₀ * t) * α₀) t := by
        simpa using ((hasDerivAt_id t).const_mul α₀).exp
      exact (hd.neg.mul_const (h T)).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hH_deriv hexp_int]
    simp [H]
    ring
  have hexpT_pos : 0 < Real.exp (α₀ * T) := Real.exp_pos (α₀ * T)
  have hwT_nonneg : 0 ≤ w T := by
    have h1 : (1 - Real.exp (α₀ * T)) * h T ≤ Real.exp (α₀ * T) * F T := by
      rw [hexp_ftc] at hG_bound
      exact hG_bound
    have h2 : h T ≤ Real.exp (α₀ * T) * (F T + h T) := by linarith
    have h3 : 0 ≤ Real.exp (α₀ * T) * (F T + h T) := le_trans hh_T_nonneg h2
    have h4 : 0 ≤ F T + h T := nonneg_of_mul_nonneg_right h3 hexpT_pos
    rwa [hw_decomp T hT]
  have hwT_eq : w T = x T - z T := ite_eq_left hT
  linarith

/-! ### 4. Bang-bang minimum-time control and proof of the upper bound -/

private noncomputable def bangBangControl (α₀ x₀ t : ℝ) : ℝ :=
  if t < scalarMinSettlingTimeFormula α₀ |x₀| then -Real.sign x₀ else 0

private noncomputable def bangBangState (α₀ x₀ t : ℝ) : ℝ :=
  if t ≤ scalarMinSettlingTimeFormula α₀ |x₀| then
    Real.sign x₀ * lowerModel α₀ |x₀| t
  else 0

private lemma sign_mul_abs_eq (x₀ : ℝ) : Real.sign x₀ * |x₀| = x₀ := by
  rcases lt_trichotomy x₀ 0 with hn | rfl | hp
  · rw [Real.sign_of_neg hn, abs_of_neg hn]
    ring
  · simp
  · rw [Real.sign_of_pos hp, abs_of_pos hp]
    ring

private lemma abs_sign_le_one (x₀ : ℝ) : |Real.sign x₀| ≤ 1 := by
  rcases Real.sign_apply_eq x₀ with h | h | h <;> simp [h]

private lemma intervalIntegrable_bangBangControl (α₀ x₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (bangBangControl α₀ x₀) volume 0 t := by
  let tf := scalarMinSettlingTimeFormula α₀ |x₀|
  by_cases hle : t ≤ tf
  · refine (intervalIntegrable_const (c := -Real.sign x₀)).congr_uIoo ?_
    rw [uIoo_of_le ht]
    intro s hs
    simp [bangBangControl, tf, lt_of_lt_of_le hs.2 hle]
  · push Not at hle
    by_cases htf0 : tf ≤ 0
    · refine (intervalIntegrable_const (c := (0 : ℝ))).congr_uIoo ?_
      rw [uIoo_of_le ht]
      intro s hs
      have hstf : ¬ s < tf := not_lt.mpr (htf0.trans hs.1.le)
      simp [bangBangControl, tf, hstf]
    · push Not at htf0
      have hmem : tf ∈ [[0, t]] := by
        rw [uIcc_of_le ht]
        exact ⟨htf0.le, hle.le⟩
      rw [IntervalIntegrable.trans_iff hmem]
      constructor
      · refine (intervalIntegrable_const (c := -Real.sign x₀)).congr_uIoo ?_
        rw [uIoo_of_le htf0.le]
        intro s hs
        simp [bangBangControl, tf, hs.2]
      · refine (intervalIntegrable_const (c := (0 : ℝ))).congr_uIoo ?_
        rw [uIoo_of_le hle.le]
        intro s hs
        simp [bangBangControl, tf, not_lt.mpr hs.1.le]

private lemma isScalarConstrainedTrajectory_bangBang {α₀ x₀ : ℝ} (hα : 0 ≤ α₀) :
    IsScalarConstrainedTrajectory α₀ x₀ (bangBangControl α₀ x₀) (bangBangState α₀ x₀) := by
  let tf := scalarMinSettlingTimeFormula α₀ |x₀|
  have htf_nonneg : 0 ≤ tf := scalarMinSettlingTimeFormula_nonneg hα (abs_nonneg x₀)
  have htf_zero : lowerModel α₀ |x₀| tf = 0 := lowerModel_eval_formula (abs_nonneg x₀)
  refine ⟨fun t ht ↦ intervalIntegrable_bangBangControl α₀ x₀ ht, ?_, ?_, ?_⟩
  · intro t _
    by_cases hlt : t < tf
    · simpa [bangBangControl, tf, hlt] using abs_sign_le_one x₀
    · simp [bangBangControl, tf, hlt]
  · have hcont_all : Continuous (bangBangState α₀ x₀) := by
      refine Continuous.if_le
        ((continuous_lowerModel α₀ |x₀| hα).const_mul (Real.sign x₀))
        continuous_const continuous_id continuous_const ?_
      intro t ht
      subst ht
      simp [tf, htf_zero]
    exact hcont_all.continuousOn
  · intro t ht
    by_cases h0 : x₀ = 0
    · subst h0
      have hstate : ∀ s ≥ 0, bangBangState α₀ 0 s = 0 := by
        intro s _
        simp [bangBangState]
      have hctrl : ∀ s ≥ 0, bangBangControl α₀ 0 s = 0 := by
        intro s _
        simp [bangBangControl]
      have hcongr :
          EqOn (fun s ↦ -α₀ * bangBangState α₀ 0 s + bangBangControl α₀ 0 s) (fun _ ↦ 0)
            [[0, t]] := by
        rw [uIcc_of_le ht]
        intro s hs
        simp [hstate s hs.1, hctrl s hs.1]
      rw [intervalIntegral.integral_congr hcongr]
      simp [hstate t ht]
    · have hstep : ∀ r ∈ Icc 0 tf,
          ∫ s in (0 : ℝ)..r, (-α₀ * bangBangState α₀ x₀ s + bangBangControl α₀ x₀ s) =
            bangBangState α₀ x₀ r - x₀ := by
        intro r hr
        have hcongr :
            EqOn (fun s ↦ -α₀ * bangBangState α₀ x₀ s + bangBangControl α₀ x₀ s)
              (fun s ↦ Real.sign x₀ * (-α₀ * lowerModel α₀ |x₀| s - 1)) (uIoo 0 r) := by
          rw [uIoo_of_le hr.1]
          intro s hs
          have hslt : s < scalarMinSettlingTimeFormula α₀ |x₀| := lt_of_lt_of_le hs.2 hr.2
          have hs_st : bangBangState α₀ x₀ s = Real.sign x₀ * lowerModel α₀ |x₀| s :=
            ite_eq_left hslt.le
          have hs_u : bangBangControl α₀ x₀ s = -Real.sign x₀ := ite_eq_left hslt
          dsimp only
          rw [hs_st, hs_u]
          ring
        rw [intervalIntegral.integral_congr_uIoo hcongr, intervalIntegral.integral_const_mul]
        have hz_r := lowerModel_integral_eq α₀ |x₀| r hα
        have hint_val :
            ∫ s in (0 : ℝ)..r, (-α₀ * lowerModel α₀ |x₀| s - 1) = lowerModel α₀ |x₀| r - |x₀| := by
          linarith
        have hr_st : bangBangState α₀ x₀ r = Real.sign x₀ * lowerModel α₀ |x₀| r :=
          ite_eq_left hr.2
        rw [hint_val, hr_st]
        calc
          Real.sign x₀ * (lowerModel α₀ |x₀| r - |x₀|)
            = Real.sign x₀ * lowerModel α₀ |x₀| r - Real.sign x₀ * |x₀| := by ring
          _ = Real.sign x₀ * lowerModel α₀ |x₀| r - x₀ := by rw [sign_mul_abs_eq]
      by_cases htle : t ≤ tf
      · linarith [hstep t ⟨ht, htle⟩]
      · push Not at htle
        have hint_0tf :
            IntervalIntegrable
              (fun s ↦ -α₀ * bangBangState α₀ x₀ s + bangBangControl α₀ x₀ s) volume 0 tf := by
          have hc : ContinuousOn (fun s ↦ -α₀ * bangBangState α₀ x₀ s) [[0, tf]] :=
            continuousOn_const.mul
              ((Continuous.if_le ((continuous_lowerModel α₀ |x₀| hα).const_mul (Real.sign x₀))
                continuous_const continuous_id continuous_const
                (fun s hs ↦ by subst hs; simp [tf, htf_zero])).continuousOn)
          exact hc.intervalIntegrable.add (intervalIntegrable_bangBangControl α₀ x₀ htf_nonneg)
        have hint_tft :
            IntervalIntegrable
              (fun s ↦ -α₀ * bangBangState α₀ x₀ s + bangBangControl α₀ x₀ s) volume tf t := by
          refine (intervalIntegrable_const (c := (0 : ℝ))).congr_uIoo ?_
          rw [uIoo_of_le htle.le]
          intro s hs
          have h1 : ¬ s ≤ tf := not_le.mpr hs.1
          have h2 : ¬ s < tf := not_lt.mpr hs.1.le
          simp [bangBangState, bangBangControl, tf, h1, h2]
        rw [← intervalIntegral.integral_add_adjacent_intervals hint_0tf hint_tft]
        have h1 := hstep tf ⟨htf_nonneg, le_rfl⟩
        have hst_tf : bangBangState α₀ x₀ tf = 0 := by
          simp [bangBangState, tf, htf_zero]
        have h2 :
            ∫ s in tf..t, (-α₀ * bangBangState α₀ x₀ s + bangBangControl α₀ x₀ s) = 0 := by
          have hcongr2 :
              EqOn (fun s ↦ -α₀ * bangBangState α₀ x₀ s + bangBangControl α₀ x₀ s)
                (fun _ ↦ 0) (uIoo tf t) := by
            rw [uIoo_of_le htle.le]
            intro s hs
            have hs1 : ¬ s ≤ tf := not_le.mpr hs.1
            have hs2 : ¬ s < tf := not_lt.mpr hs.1.le
            simp [bangBangState, bangBangControl, tf, hs1, hs2]
          rw [intervalIntegral.integral_congr_uIoo hcongr2]
          simp
        have hst_t : bangBangState α₀ x₀ t = 0 := by
          have hnle : ¬ t ≤ scalarMinSettlingTimeFormula α₀ |x₀| := not_le.mpr htle
          exact ite_eq_right hnle
        linarith

/-! ### 5. Exact characterization of admissible horizons and minimum settling time -/

/-- `scalarMinSettlingTimeFormula α₀ D` is the least element of `scalarAdmissibleTimes α₀ D`
for all `α₀ ≥ 0` and `D ≥ 0`. -/
theorem isLeast_scalarAdmissibleTimes {α₀ D : ℝ} (hα : 0 ≤ α₀) (hD : 0 ≤ D) :
    IsLeast (scalarAdmissibleTimes α₀ D) (scalarMinSettlingTimeFormula α₀ D) := by
  constructor
  · refine ⟨scalarMinSettlingTimeFormula_nonneg hα hD, fun x₀ hx₀ ↦ ?_⟩
    refine ⟨bangBangControl α₀ x₀, bangBangState α₀ x₀,
      isScalarConstrainedTrajectory_bangBang hα, fun t ht ↦ ?_⟩
    have hmono : scalarMinSettlingTimeFormula α₀ |x₀| ≤ scalarMinSettlingTimeFormula α₀ D :=
      monotoneOn_scalarMinSettlingTimeFormula hα (abs_nonneg x₀) hD hx₀
    by_cases hle : t ≤ scalarMinSettlingTimeFormula α₀ |x₀|
    · have heq : t = scalarMinSettlingTimeFormula α₀ |x₀| := le_antisymm hle (hmono.trans ht)
      rw [heq]
      simp [bangBangState, lowerModel_eval_formula (abs_nonneg x₀)]
    · exact ite_eq_right hle
  · rintro T ⟨hT, hadm⟩
    obtain ⟨u, x, htraj, hxT⟩ := hadm D (by rw [abs_of_nonneg hD])
    have hcomp : lowerModel α₀ D T ≤ x T := lowerModel_le_trajectory hα hT htraj
    rw [hxT T le_rfl] at hcomp
    exact formula_le_of_lowerModel_nonpos hα hD hcomp

/-- When `α₀ ≥ 0` and `D ≥ 0`, `scalarMinSettlingTime α₀ D` coincides with
`scalarMinSettlingTimeFormula α₀ D`. -/
theorem scalarMinSettlingTime_eq_formula {α₀ D : ℝ} (hα : 0 ≤ α₀) (hD : 0 ≤ D) :
    scalarMinSettlingTime α₀ D = scalarMinSettlingTimeFormula α₀ D :=
  (isLeast_scalarAdmissibleTimes hα hD).csInf_eq

/-- For the scalar constrained linear system `x' = -α₀ x + u` with `|u| ≤ 1`, `α₀ ≥ 0`, and
prescribed ball `Ω = {x | |x| ≤ D}` of radius `D > 0`, the minimum feasible settling time
`T*(Ω) = sInf (scalarAdmissibleTimes α₀ D)` equals `ln(1 + α₀ D) / α₀` when `α₀ > 0` and `D`
when `α₀ = 0`. -/
theorem scalarMinSettlingTime_eq {α₀ D : ℝ} (hα : 0 ≤ α₀) (hD : 0 < D) :
    scalarMinSettlingTime α₀ D =
      if α₀ > 0 then Real.log (1 + α₀ * D) / α₀ else D := by
  rw [scalarMinSettlingTime_eq_formula hα hD.le, scalarMinSettlingTimeFormula_def]

/-- A horizon `T` belongs to `scalarAdmissibleTimes α₀ D` (for `α₀ ≥ 0`, `D ≥ 0`) if and only if
`T ≥ scalarMinSettlingTime α₀ D`. -/
theorem scalarAdmissibleTimes_eq_Ici {α₀ D : ℝ} (hα : 0 ≤ α₀) (hD : 0 ≤ D) :
    scalarAdmissibleTimes α₀ D = Set.Ici (scalarMinSettlingTime α₀ D) := by
  have hleast := isLeast_scalarAdmissibleTimes hα hD
  rw [scalarMinSettlingTime_eq_formula hα hD]
  ext T
  simp only [Set.mem_Ici]
  refine ⟨fun hT ↦ hleast.2 hT, fun hT ↦ ?_⟩
  rcases hleast.1 with ⟨h0, hsol⟩
  exact ⟨h0.trans hT, fun x₀ hx₀ ↦ by
    obtain ⟨u, x, htraj, hzero⟩ := hsol x₀ hx₀
    exact ⟨u, x, htraj, fun t ht ↦ hzero t (hT.trans ht)⟩⟩

theorem mem_scalarAdmissibleTimes_iff_ge {α₀ D T : ℝ} (hα : 0 ≤ α₀) (hD : 0 ≤ D) :
    T ∈ scalarAdmissibleTimes α₀ D ↔ scalarMinSettlingTime α₀ D ≤ T := by
  rw [scalarAdmissibleTimes_eq_Ici hα hD, Set.mem_Ici]

/-! ### 6. Sensitivity `dT*/dD`, strict monotonicity, and continuity as `α₀ ↓ 0` -/

/-- For every `α₀ ≥ 0` and `D > 0`, the minimum feasible settling time `D ↦ T*(Ω)` has derivative
`1 / (1 + α₀ * D)` at `D` (giving `1 / (1 + α₀ * D) > 0` for `α₀ > 0` and `1` for `α₀ = 0`). -/
theorem hasDerivAt_scalarMinSettlingTime {α₀ D : ℝ} (hα : 0 ≤ α₀) (hD : 0 < D) :
    HasDerivAt (scalarMinSettlingTime α₀) (1 / (1 + α₀ * D)) D := by
  have hev : scalarMinSettlingTime α₀ =ᶠ[𝓝 D] scalarMinSettlingTimeFormula α₀ := by
    filter_upwards [Ioi_mem_nhds hD] with y hy
    exact scalarMinSettlingTime_eq_formula hα hy.le
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  by_cases hα_pos : α₀ > 0
  · have hα_ne : α₀ ≠ 0 := hα_pos.ne'
    have h1_pos : 0 < 1 + α₀ * D := by positivity
    have heq : scalarMinSettlingTimeFormula α₀ = fun y ↦ Real.log (1 + α₀ * y) / α₀ := by
      ext y
      exact scalarMinSettlingTimeFormula_of_pos hα_pos y
    rw [heq]
    have hd_aff : HasDerivAt (fun y ↦ 1 + α₀ * y) α₀ D := by
      simpa using ((hasDerivAt_id D).const_mul α₀).const_add 1
    have hd_log : HasDerivAt (fun y ↦ Real.log (1 + α₀ * y) / α₀)
        ((α₀ / (1 + α₀ * D)) / α₀) D :=
      (hd_aff.log h1_pos.ne').div_const α₀
    refine hd_log.congr_deriv ?_
    field_simp [hα_ne, h1_pos.ne']
  · have hα_zero : α₀ = 0 := le_antisymm (not_lt.mp hα_pos) hα
    subst hα_zero
    have heq : scalarMinSettlingTimeFormula 0 = id := by
      ext y
      exact scalarMinSettlingTimeFormula_zero y
    rw [heq]
    simpa using hasDerivAt_id D

/-- For every `α₀ ≥ 0`, the minimum feasible settling time `D ↦ T*(Ω)` is strictly increasing on
`(0, ∞)`. -/
theorem strictMonoOn_scalarMinSettlingTime {α₀ : ℝ} (hα : 0 ≤ α₀) :
    StrictMonoOn (scalarMinSettlingTime α₀) (Set.Ioi 0) := by
  have hcont : ContinuousOn (scalarMinSettlingTime α₀) (Set.Ioi 0) :=
    fun D hD ↦ (hasDerivAt_scalarMinSettlingTime hα hD).continuousAt.continuousWithinAt
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) hcont ?_
  rw [interior_Ioi]
  intro D (hD : 0 < D)
  rw [(hasDerivAt_scalarMinSettlingTime hα hD).deriv]
  positivity

/-- As `α₀ ↓ 0`, the minimum feasible settling time `scalarMinSettlingTime α₀ D` converges to the
pure-integrator value `scalarMinSettlingTime 0 D = D` for every `D ≥ 0`. -/
theorem tendsto_scalarMinSettlingTime_nhdsGT_zero {D : ℝ} (hD : 0 ≤ D) :
    Tendsto (fun α₀ ↦ scalarMinSettlingTime α₀ D) (𝓝[>] 0) (𝓝 (scalarMinSettlingTime 0 D)) := by
  rw [scalarMinSettlingTime_eq_formula le_rfl hD, scalarMinSettlingTimeFormula_zero]
  by_cases hD0 : D = 0
  · subst hD0
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with α₀ (hα : 0 < α₀)
    rw [scalarMinSettlingTime_eq_formula hα.le le_rfl, scalarMinSettlingTimeFormula_apply_zero]
  · have hd : HasDerivAt (fun α₀ ↦ Real.log (1 + α₀ * D)) D 0 := by
      have hd_aff : HasDerivAt (fun α₀ ↦ 1 + α₀ * D) D 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const D).const_add 1
      simpa using hd_aff.log (by norm_num)
    have hslope := hd.tendsto_slope_zero_right
    refine hslope.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with α₀ (hα : 0 < α₀)
    rw [scalarMinSettlingTime_eq_formula hα.le hD, scalarMinSettlingTimeFormula_of_pos hα]
    simp [smul_eq_mul, div_eq_inv_mul]

end Papers.arxiv_2609_07281
