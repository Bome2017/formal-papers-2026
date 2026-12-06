module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Ichida, Kyoichi Kakuno, Daisuke Yamane,
   "Dynamics and structure of pull-in and touchdown behavior in parallel-plate electrostatic
   MEMS actuators via geometric approaches", arXiv:2606.06796, https://arxiv.org/abs/2606.06796.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Papers.arxiv_2606_06796.Equilibria
public import Papers.arxiv_2606_06796.Model
public import TauCeti.Analysis.ODE.CenterEquation

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2606_06796.CenterManifoldNormalForm
import TauCeti.Analysis.Calculus.Deriv.Growth

/-!
# Critical-Voltage Asymptotic Decay and Global Desingularization Bridge

This module formalizes the physical-time and desingularized-time asymptotic decay rates at
critical equilibria (Sections 6.1 and 6.2, feeding into Theorems 2.2(ii) and 2.3(ii)) for the
MEMS actuator ODE of `arXiv:2606.06796` under standard Lean axioms, building on the normal forms
in `Papers.arxiv_2606_06796.CenterManifoldNormalForm`.

## Main declarations

- `memsAccel_eq_pullbackPolyF_div`, `pullbackPolyF_pos_of_unique_root_ne`,
  `pullbackPolyF_nonneg_of_unique_root`: pullback-polynomial bridge and nonnegativity between
  touchdown and critical equilibria.
- `IsGlobalMemsSolution.ne_crit_state`, `IsGlobalMemsSolution.lt_crit_of_le`: strict sub-critical
  gap invariance via backward ODE uniqueness.
- `tendsto_deriv_zero_of_isGlobalMemsSolution_tendsto`: velocity convergence `x'(t) → 0` for
  bounded global convergent solutions.
- `isBigO_sub_inv_of_tendsto_crit`: unconditional `x(t) - (g - φ*) = O(t⁻¹)` and `x'(t) → 0`
  for any global monotone trajectory converging to `g - φ*`.
- `isCenterEquationSolution_of_crit_wedge`: exact `TauCeti.IsCenterEquationSolution` reduction for
  `y(t) = (g - φ* - x(t)) - (m/c) x'(t)` inside a wedge `x'(t) ≤ θ (c/m)(g - φ* - x(t))`
  (`θ < 1`), yielding `g - φ* - x(t) ~ c (φ*)^2 / (H(φ*) t)` and `x'(t) = O(t⁻²)`.
- `exists_global_desingSolution_of_tendsto_crit`, `isEquivalent_desing_crit_of_tendsto`: global
  time-rescaling `t(s)` satisfying `t(s) / s → (φ*)^2` and `φ_s(s) - φ* ~ c / (H(φ*) s)`.
- `linear_crit_isBigO`, `linear_crit_isEquivalent`, `hard_crit_isBigO`, `hard_crit_isEquivalent`,
  `soft_crit_isBigO`, `soft_crit_isEquivalent`: specializations to `b = 0`, `b > 0`, and `b < 0`.

## Source correspondence

- Sections 6.1–6.2 (and Theorems 2.2(ii), 2.3(ii)): `isBigO_sub_inv_of_tendsto_crit`,
  `isCenterEquationSolution_of_crit_wedge`, `exists_global_desingSolution_of_tendsto_crit`,
  `isEquivalent_desing_crit_of_tendsto`, and the `linear_crit_*` / `hard_crit_*` / `soft_crit_*`
  specializations.
-/

public section

open Asymptotics Filter Set
open scoped NNReal Topology

namespace Papers.arxiv_2606_06796

/-! ### 0. Private asymptotics and ODE comparison helpers -/

private lemma isLittleO_of_norm_le_mul_tendsto_zero {f g h : ℝ → ℝ}
    (hle : ∀ᶠ t in atTop, ‖f t‖ ≤ g t * ‖h t‖) (hg : Tendsto g atTop (𝓝 0)) :
    f =o[atTop] h := by
  refine Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_
  filter_upwards [hle, hg.eventually (Metric.ball_mem_nhds 0 hε)] with t ht hgt
  rw [Real.dist_eq, sub_zero] at hgt
  exact ht.trans (mul_le_mul_of_nonneg_right ((le_abs_self (g t)).trans hgt.le) (norm_nonneg _))

private lemma exp_neg_half_le_inv {α t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    Real.exp (-α * (t - t / 2)) ≤ (2 / α) * t⁻¹ := by
  have hpos : 0 < α * (t - t / 2) := mul_pos hα (by linarith)
  have hle : α * (t - t / 2) ≤ Real.exp (α * (t - t / 2)) := by
    linarith [Real.add_one_le_exp (α * (t - t / 2))]
  rw [show -α * (t - t / 2) = -(α * (t - t / 2)) by ring, Real.exp_neg]
  calc (Real.exp (α * (t - t / 2)))⁻¹ ≤ (α * (t - t / 2))⁻¹ := inv_anti₀ hpos hle
    _ = (2 / α) * t⁻¹ := by field_simp [hα.ne', ht.ne']; ring

private lemma exp_neg_half_le_inv_sq {α t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    Real.exp (-α * (t - t / 2)) ≤ (16 / α ^ 2) * (t ^ 2)⁻¹ := by
  have hpos : 0 < α * (t / 4) := by positivity
  have h1 : α * (t / 4) ≤ Real.exp (α * (t / 4)) := by
    linarith [Real.add_one_le_exp (α * (t / 4))]
  have h2 : (α * (t / 4)) ^ 2 ≤ Real.exp (α * (t - t / 2)) := by
    have hexp : Real.exp (α * (t / 4)) ^ 2 = Real.exp (α * (t - t / 2)) := by
      rw [← Real.exp_nat_mul]; ring_nf
    rw [← hexp]; nlinarith
  rw [show -α * (t - t / 2) = -(α * (t - t / 2)) by ring, Real.exp_neg]
  calc (Real.exp (α * (t - t / 2)))⁻¹ ≤ ((α * (t / 4)) ^ 2)⁻¹ := inv_anti₀ (sq_pos_of_pos hpos) h2
    _ = (16 / α ^ 2) * (t ^ 2)⁻¹ := by field_simp [hα.ne', ht.ne']; ring

private lemma inv_le_of_deriv_quad_le {y y' : ℝ → ℝ} {T₀ κ₀ : ℝ}
    (hT₀ : 0 < T₀) (hκ₀ : 0 < κ₀) (hd : ∀ t > 0, HasDerivAt y (y' t) t)
    (hnonneg : ∀ t > 0, 0 ≤ y t) (hanti : AntitoneOn y (Ioi 0))
    (hode : ∀ t ≥ T₀, y' t ≤ -κ₀ * y t ^ 2) :
    ∀ t ≥ max (2 * T₀) 2, y t ≤ (2 / κ₀) * t⁻¹ := by
  intro t ht
  have htT₀ : T₀ < t := by linarith [le_max_left (2 * T₀) 2, le_max_right (2 * T₀) 2]
  have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num) ((le_max_right (2 * T₀) 2).trans ht)
  have hdiff_t : t / 2 ≤ t - T₀ := by linarith [le_max_left (2 * T₀) 2]
  by_cases hy0 : y t = 0
  · rw [hy0]; positivity
  · have hyt_pos : 0 < y t := (hnonneg t ht_pos).lt_of_ne (Ne.symm hy0)
    have hys_pos : ∀ s ∈ Icc T₀ t, 0 < y s := fun s hs ↦
      lt_of_lt_of_le hyt_pos (hanti (hT₀.trans_le hs.1) ht_pos hs.2)
    have hinv_deriv : ∀ s ∈ Icc T₀ t,
        HasDerivAt (fun τ ↦ (y τ)⁻¹ - κ₀ * τ) (-y' s / y s ^ 2 - κ₀) s := fun s hs ↦ by
      have h1 := ((hd s (hT₀.trans_le hs.1)).fun_inv (hys_pos s hs).ne').fun_sub
        ((hasDerivAt_id' s).const_mul κ₀)
      convert h1 using 1; ring
    have hmono : MonotoneOn (fun τ ↦ (y τ)⁻¹ - κ₀ * τ) (Icc T₀ t) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc T₀ t)
        (fun s hs ↦ (hinv_deriv s hs).continuousAt.continuousWithinAt)
        (fun s hs ↦ (hinv_deriv s (interior_subset hs)).hasDerivWithinAt)
        (fun s hs ↦ by
          have hs' := interior_subset hs
          rw [interior_Icc] at hs
          have hys2 : 0 < y s ^ 2 := sq_pos_of_pos (hys_pos s hs')
          rw [sub_nonneg, le_div_iff₀ hys2]
          linarith [hode s hs.1.le])
    have hle := hmono (left_mem_Icc.mpr htT₀.le) (right_mem_Icc.mpr htT₀.le) htT₀.le
    have hT₀_inv : 0 < (y T₀)⁻¹ := inv_pos.mpr (hys_pos T₀ (left_mem_Icc.mpr htT₀.le))
    have hdiff_mul : κ₀ * (t / 2) ≤ κ₀ * (t - T₀) := mul_le_mul_of_nonneg_left hdiff_t hκ₀.le
    have hinv_ge : κ₀ * (t / 2) ≤ (y t)⁻¹ := by linarith
    calc y t = (y t)⁻¹⁻¹ := (inv_inv (y t)).symm
      _ ≤ (κ₀ * (t / 2))⁻¹ := inv_anti₀ (by positivity) hinv_ge
      _ = (2 / κ₀) * t⁻¹ := by field_simp [hκ₀.ne', ht_pos.ne']

private lemma inv_ge_of_deriv_quad_ge {y y' : ℝ → ℝ} {T₀ K₃ : ℝ}
    (hT₀ : 1 ≤ T₀) (hK₃ : 0 < K₃)
    (hspec : ∀ s ≥ T₀, HasDerivAt y (y' s) s ∧ 0 < y s ∧ -y' s ≤ K₃ * y s ^ 2) :
    ∀ t ≥ T₀, ((y T₀)⁻¹ + K₃)⁻¹ * t⁻¹ ≤ y t := by
  intro t ht
  let K₄ : ℝ := (y T₀)⁻¹ + K₃
  have hinv_deriv : ∀ s ∈ Icc T₀ t,
      HasDerivAt (fun τ ↦ (y τ)⁻¹ - K₃ * τ) (-y' s / y s ^ 2 - K₃) s := fun s hs ↦ by
    have h1 := ((hspec s hs.1).1.fun_inv (hspec s hs.1).2.1.ne').fun_sub
      ((hasDerivAt_id' s).const_mul K₃)
    convert h1 using 1; ring
  have hinv_anti : AntitoneOn (fun τ ↦ (y τ)⁻¹ - K₃ * τ) (Icc T₀ t) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc T₀ t)
      (fun s hs ↦ (hinv_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hinv_deriv s (interior_subset hs)).hasDerivWithinAt)
      (fun s hs ↦ by
        have hs' := interior_subset hs
        have hys2 : 0 < y s ^ 2 := sq_pos_of_pos (hspec s hs'.1).2.1
        rw [sub_nonpos, div_le_iff₀ hys2]
        exact (hspec s hs'.1).2.2)
  have hle := hinv_anti (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  have hinv_ub : (y t)⁻¹ ≤ K₄ * t := by
    have h1 : (y t)⁻¹ ≤ (y T₀)⁻¹ + K₃ * (t - T₀) := by linarith
    have h2 : (y T₀)⁻¹ ≤ (y T₀)⁻¹ * t := by nlinarith [inv_pos.mpr (hspec T₀ le_rfl).2.1]
    have h3 : K₃ * (t - T₀) ≤ K₃ * t := by nlinarith
    dsimp only [K₄]; linarith
  have hy_pos : 0 < y t := (hspec t ht).2.1
  calc K₄⁻¹ * t⁻¹ = (K₄ * t)⁻¹ := (mul_inv K₄ t).symm
    _ ≤ (y t)⁻¹⁻¹ := inv_anti₀ (inv_pos.mpr hy_pos) hinv_ub
    _ = y t := inv_inv (y t)

private lemma exp_integrating_factor_le {w w' : ℝ → ℝ} {a b α M : ℝ}
    (hab : a ≤ b) (hα : 0 < α) (hM : 0 ≤ M)
    (hd : ∀ s ∈ Icc a b, HasDerivAt w (w' s) s)
    (hode : ∀ s ∈ Icc a b, w' s + α * w s ≤ M) :
    w b ≤ M / α + Real.exp (-α * (b - a)) * |w a| := by
  let f : ℝ → ℝ := fun s ↦ Real.exp (α * s) * (w s - M / α)
  have hf_deriv : ∀ s ∈ Icc a b,
      HasDerivAt f (Real.exp (α * s) * (w' s + α * w s - M)) s := fun s hs ↦ by
    have hexp : HasDerivAt (fun τ : ℝ ↦ Real.exp (α * τ)) (Real.exp (α * s) * α) s := by
      simpa using ((hasDerivAt_id s).const_mul α).exp
    have hw : HasDerivAt (fun τ ↦ w τ - M / α) (w' s) s := (hd s hs).sub_const (M / α)
    convert hexp.fun_mul hw using 1
    field_simp [hα.ne']; ring
  have hf_anti : AntitoneOn f (Icc a b) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
      (fun s hs ↦ (hf_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hf_deriv s (interior_subset hs)).hasDerivWithinAt)
      (fun s hs ↦ mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (sub_nonpos.mpr (hode s (interior_subset hs))))
  have hle := hf_anti (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  dsimp only [f] at hle
  have hexp_pos : 0 < Real.exp (α * b) := Real.exp_pos _
  have hdiv : w b - M / α ≤ Real.exp (-α * (b - a)) * (w a - M / α) := by
    rw [show Real.exp (-α * (b - a)) = Real.exp (α * a) / Real.exp (α * b) by
      rw [← Real.exp_sub]; ring_nf, div_mul_eq_mul_div, le_div_iff₀ hexp_pos]
    linarith
  have hwa : w a - M / α ≤ |w a| := by
    have : 0 ≤ M / α := div_nonneg hM hα.le
    linarith [le_abs_self (w a)]
  linarith [mul_le_mul_of_nonneg_left hwa (Real.exp_pos (-α * (b - a))).le]

/-! ### 1. Pullback bridge, nonnegativity, and strict sub-critical invariance -/

/-- Exact bridge relating `m * memsAccel + c * v` to `pullbackPolyF(g - x) / (g - x)^2`. -/
theorem memsAccel_eq_pullbackPolyF_div {m g : ℝ} (hm : m ≠ 0) {x : ℝ} (hx : x ≠ g)
    (c k b ε₀ S V v : ℝ) :
    m * memsAccel m c k b g ε₀ S V x v + c * v =
      pullbackPolyF b k g ε₀ S V (g - x) / (g - x) ^ 2 := by
  rw [memsAccel_eq_sub_div hm hx, pullbackPolyF_def]

/-- Positivity of `pullbackPolyF` on `[0, g] \ {φ*}` whenever `φ* ∈ (0, g)` is its unique
zero on `[0, g]`. -/
theorem pullbackPolyF_pos_of_unique_root_ne {b k g ε₀ S V φStar : ℝ}
    (hε₀ : 0 < ε₀) (hS : 0 < S) (hV : 0 < V)
    (huniq : ∀ φ ∈ Icc 0 g, pullbackPolyF b k g ε₀ S V φ = 0 → φ = φStar)
    {φ : ℝ} (hφ : φ ∈ Icc 0 g) (hne : φ ≠ φStar) :
    0 < pullbackPolyF b k g ε₀ S V φ := by
  have hc : Continuous (fun t ↦ pullbackPolyF b k g ε₀ S V t) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_pullbackPolyF b k g ε₀ S V t).continuousAt
  have hF0 : 0 < pullbackPolyF b k g ε₀ S V 0 := by rw [pullbackPolyF_zero]; positivity
  by_contra hle; push Not at hle
  obtain ⟨r, hr_mem, hr_eq⟩ :=
    intermediate_value_Icc' hφ.1 hc.continuousOn ⟨hle, hF0.le⟩
  have hr_eq_star : r = φStar := huniq r ⟨hr_mem.1, hr_mem.2.trans hφ.2⟩ hr_eq
  rcases eq_or_lt_of_le (hr_eq_star ▸ hr_mem.2 : φStar ≤ φ) with rfl | _
  · exact hne rfl
  · have hFg : 0 < pullbackPolyF b k g ε₀ S V g := by rw [pullbackPolyF_self]; positivity
    obtain ⟨r₂, hr₂_mem, hr₂_eq⟩ :=
      intermediate_value_Icc hφ.2 hc.continuousOn ⟨hle, hFg.le⟩
    have hr₂_eq_star : r₂ = φStar := huniq r₂ ⟨hφ.1.trans hr₂_mem.1, hr₂_mem.2⟩ hr₂_eq
    linarith [hr₂_mem.1, hr₂_eq_star]

/-- Nonnegativity of `pullbackPolyF` on `[0, g]` whenever `φ* ∈ (0, g)` is its unique zero on
`[0, g]`. -/
theorem pullbackPolyF_nonneg_of_unique_root {b k g ε₀ S V φStar : ℝ}
    (hε₀ : 0 < ε₀) (hS : 0 < S) (hV : 0 < V)
    (hF : pullbackPolyF b k g ε₀ S V φStar = 0)
    (huniq : ∀ φ ∈ Icc 0 g, pullbackPolyF b k g ε₀ S V φ = 0 → φ = φStar)
    {φ : ℝ} (hφ : φ ∈ Icc 0 g) :
    0 ≤ pullbackPolyF b k g ε₀ S V φ := by
  by_cases heq : φ = φStar
  · rw [heq, hF]
  · exact (pullbackPolyF_pos_of_unique_root_ne hε₀ hS hV huniq hφ heq).le

/-- Backward ODE uniqueness at a critical equilibrium `(g - φ*, 0)`: if a global solution
satisfies `x t₀ = g - φ*` and `deriv x t₀ = 0` for some `t₀ > 0`, it would have to stay
constant on `[0, t₀]`, contradicting `x 0 = 0` and `φ* < g`. -/
private lemma globPhase {m c k b g ε₀ S V : ℝ} {x : ℝ → ℝ}
    (hsol : IsGlobalMemsSolution m c k b g ε₀ S V x) {T : ℝ} (hT : 0 < T) :
    IsMemsPhaseSolution m c k b g ε₀ S V T x (derivWithin x (Ici 0)) :=
  (isMemsSolution_def m c k b g ε₀ S V T x).mp
    ((isGlobalMemsSolution_def m c k b g ε₀ S V x).mp hsol T hT)

theorem IsGlobalMemsSolution.ne_crit_state {m c k b g ε₀ S V φStar : ℝ}
    (hm : m ≠ 0) (hφ_pos : 0 < φStar) (hφ_lt : φStar < g)
    (hF : pullbackPolyF b k g ε₀ S V φStar = 0)
    {x : ℝ → ℝ} (hsol : IsGlobalMemsSolution m c k b g ε₀ S V x)
    {t₀ : ℝ} (ht₀ : 0 < t₀) :
    x t₀ ≠ g - φStar ∨ deriv x t₀ ≠ 0 := by
  by_contra hboth; push Not at hboth
  rcases hboth with ⟨hx_eq, hv_eq⟩
  let hsolFn := (isGlobalMemsSolution_def m c k b g ε₀ S V x).mp hsol
  let hT := hsolFn (t₀ + 1) (by linarith)
  let hTp := globPhase hsol (by linarith : 0 < t₀ + 1)
  let v : ℝ → ℝ := derivWithin x (Ici 0)
  let γ₁ : ℝ → ℝ × ℝ := fun s ↦ (x (t₀ - s), v (t₀ - s))
  let γ₂ : ℝ → ℝ × ℝ := fun _ ↦ (g - φStar, 0)
  have hv_cont : ContinuousOn v (Icc 0 t₀) :=
    hTp.continuousOn_vel.mono fun s hs ↦ ⟨hs.1, hs.2.trans_lt (lt_add_one t₀)⟩
  have hx_cont : ContinuousOn x (Icc 0 t₀) :=
    hTp.continuousOn_pos.mono fun s hs ↦ ⟨hs.1, hs.2.trans_lt (lt_add_one t₀)⟩
  have hrev_maps : MapsTo (fun s ↦ t₀ - s) (Icc 0 t₀) (Icc 0 t₀) :=
    fun s hs ↦ ⟨sub_nonneg.mpr hs.2, sub_le_self t₀ hs.1⟩
  have hγ₁_cont : ContinuousOn γ₁ (Icc 0 t₀) :=
    (hx_cont.comp (continuous_const.sub continuous_id).continuousOn hrev_maps).prodMk
      (hv_cont.comp (continuous_const.sub continuous_id).continuousOn hrev_maps)
  have hγ₂_cont : ContinuousOn γ₂ (Icc 0 t₀) := continuousOn_const
  have hγ₁_lt : ∀ s ∈ Icc 0 t₀, (γ₁ s).1 < g := fun s hs ↦
    hTp.lt_gap ⟨(hrev_maps hs).1, (hrev_maps hs).2.trans_lt (lt_add_one t₀)⟩
  have hγ₂_lt : ∀ s ∈ Icc 0 t₀, (γ₂ s).1 < g := fun _ _ ↦ by dsimp only [γ₂]; linarith
  have hmems_eq0 : memsVecField m c k b g ε₀ S V (g - φStar, 0) = (0, 0) := by
    rw [memsVecField_def]
    ext
    · rfl
    · have ha : m * memsAccel m c k b g ε₀ S V (g - φStar) 0 + c * 0 = 0 := by
        rw [memsAccel_eq_pullbackPolyF_div hm (by linarith : g - φStar ≠ g)]
        simp only [sub_sub_cancel, hF, zero_div]
      rw [mul_zero, add_zero, mul_eq_zero] at ha
      exact ha.resolve_left hm
  have hγ₁_deriv : ∀ s ∈ Ico 0 t₀,
      HasDerivWithinAt γ₁ (-memsVecField m c k b g ε₀ S V (γ₁ s)) (Ici s) s := by
    intro s hs
    have ht_pos : 0 < t₀ - s := sub_pos.mpr hs.2
    have hode := hsol.secondOrderODE ht_pos
    have hev_v : v =ᶠ[𝓝 (t₀ - s)] deriv x :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht_pos (lt_add_one (t₀ - s)))
        fun τ hτ ↦ (hsolFn (t₀ - s + 1) (by linarith)).derivWithin_eq_deriv hτ
    have hv_at : HasDerivAt v (memsAccel m c k b g ε₀ S V (x (t₀ - s)) (v (t₀ - s))) (t₀ - s) := by
      rw [hev_v.eq_of_nhds]
      exact hode.2.congr_of_eventuallyEq hev_v
    have hx_at : HasDerivAt x (v (t₀ - s)) (t₀ - s) := by
      rw [hev_v.eq_of_nhds]; exact hode.1
    have hsub : HasDerivAt (fun τ : ℝ ↦ t₀ - τ) (-1 : ℝ) s :=
      ((hasDerivAt_const s t₀).fun_sub (hasDerivAt_id' s)).congr_deriv (by ring)
    have h1 := (hx_at.comp s hsub).hasDerivWithinAt (s := Ici s)
    have h2 := (hv_at.comp s hsub).hasDerivWithinAt (s := Ici s)
    have h12 : HasDerivWithinAt γ₁ (v (t₀ - s) * -1,
        memsAccel m c k b g ε₀ S V (x (t₀ - s)) (v (t₀ - s)) * -1) (Ici s) s :=
      h1.prodMk h2
    refine h12.congr_deriv ?_
    rw [memsVecField_def]; ext <;> simp [γ₁]
  have hγ₂_deriv : ∀ s ∈ Ico 0 t₀,
      HasDerivWithinAt γ₂ (-memsVecField m c k b g ε₀ S V (γ₂ s)) (Ici s) s := fun s _ ↦ by
    convert (hasDerivWithinAt_const s (Ici s) (g - φStar, (0 : ℝ))) using 1
    simp [γ₂, hmems_eq0]
  let Kset : Set (ℝ × ℝ) := (γ₁ '' Icc 0 t₀) ∪ (γ₂ '' Icc 0 t₀)
  have hK_cpt : IsCompact Kset :=
    (isCompact_Icc.image_of_continuousOn hγ₁_cont).union
      (isCompact_Icc.image_of_continuousOn hγ₂_cont)
  have hK_ne : Kset.Nonempty := ⟨γ₁ 0, Or.inl ⟨0, left_mem_Icc.mpr ht₀.le, rfl⟩⟩
  obtain ⟨pmax, hpmax, hmax⟩ := hK_cpt.exists_isMaxOn hK_ne continuous_fst.continuousOn
  obtain ⟨pmin, _, hmin⟩ := hK_cpt.exists_isMinOn hK_ne continuous_fst.continuousOn
  obtain ⟨pvel, _, hvel⟩ :=
    hK_cpt.exists_isMaxOn hK_ne (continuous_abs.comp continuous_snd).continuousOn
  have hpmax_lt : pmax.1 < g := by
    rcases hpmax with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩ <;> [exact hγ₁_lt s hs; exact hγ₂_lt s hs]
  let Sbox : Set (ℝ × ℝ) := Icc pmin.1 pmax.1 ×ˢ Icc (-|pvel.2|) |pvel.2|
  obtain ⟨_, hLip⟩ := ((contDiffOn_memsVecField m c k b g ε₀ S V).neg.mono
    fun (_ : ℝ × ℝ) (hp : _ ∈ Icc pmin.1 pmax.1 ×ˢ Icc (-|pvel.2|) |pvel.2|) ↦
      hp.1.2.trans_lt hpmax_lt).exists_lipschitzOnWith one_ne_zero
    ((convex_Icc _ _).prod (convex_Icc _ _)) (isCompact_Icc.prod isCompact_Icc)
  have hmem_box : ∀ s ∈ Icc 0 t₀, γ₁ s ∈ Sbox ∧ γ₂ s ∈ Sbox := fun s hs ↦
    ⟨⟨⟨hmin (Or.inl ⟨s, hs, rfl⟩), hmax (Or.inl ⟨s, hs, rfl⟩)⟩,
        abs_le.mp (hvel (Or.inl ⟨s, hs, rfl⟩))⟩,
     ⟨⟨hmin (Or.inr ⟨s, hs, rfl⟩), hmax (Or.inr ⟨s, hs, rfl⟩)⟩,
        abs_le.mp (hvel (Or.inr ⟨s, hs, rfl⟩))⟩⟩
  have h0_eq : γ₁ 0 = γ₂ 0 := by
    dsimp only [γ₁, γ₂, v]
    rw [sub_zero, hT.derivWithin_eq_deriv ⟨ht₀, lt_add_one t₀⟩, hx_eq, hv_eq]
  have heqOn : EqOn γ₁ γ₂ (Icc 0 t₀) :=
    ODE_solution_unique_of_mem_Icc_right (fun _ _ ↦ hLip) hγ₁_cont hγ₁_deriv
      (fun s hs ↦ (hmem_box s (Ico_subset_Icc_self hs)).1) hγ₂_cont hγ₂_deriv
      (fun s hs ↦ (hmem_box s (Ico_subset_Icc_self hs)).2) h0_eq
  have hx0_eq := congrArg Prod.fst (heqOn ⟨ht₀.le, le_rfl⟩)
  dsimp only [γ₁, γ₂] at hx0_eq
  rw [sub_self, hT.zero] at hx0_eq
  linarith [hφ_lt]

/-- Any global solution remaining `≤ g - φ*` for all `t ≥ 0` stays strictly below `g - φ*`
for all `t ≥ 0`. -/
theorem IsGlobalMemsSolution.lt_crit_of_le {m c k b g ε₀ S V φStar : ℝ}
    (hm : m ≠ 0) (hφ_pos : 0 < φStar) (hφ_lt : φStar < g)
    (hF : pullbackPolyF b k g ε₀ S V φStar = 0)
    {x : ℝ → ℝ} (hsol : IsGlobalMemsSolution m c k b g ε₀ S V x)
    (hle : ∀ t ≥ 0, x t ≤ g - φStar) :
    ∀ t ≥ 0, x t < g - φStar := by
  intro t ht
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [((isGlobalMemsSolution_def m c k b g ε₀ S V x).mp hsol 1 zero_lt_one).zero]; linarith
  · refine lt_of_le_of_ne (hle t ht) fun heq ↦ ?_
    have hmax : IsLocalMax x t :=
      Filter.eventually_of_mem (Ioi_mem_nhds ht_pos) fun s (hs : 0 < s) ↦ by
        change x s ≤ x t; rw [heq]; exact hle s hs.le
    rcases hsol.ne_crit_state hm hφ_pos hφ_lt hF ht_pos with h1 | h2
    · exact h1 heq
    · exact h2 hmax.deriv_eq_zero

/-! ### 2. Physical-time velocity convergence, `O(t⁻¹)` bound, and `TauCeti` center equation -/

/-- Uniformly bounded global convergent solutions satisfy `deriv x t → 0` as `t → +∞`. -/
theorem tendsto_deriv_zero_of_isGlobalMemsSolution_tendsto {m c k b g ε₀ S V r xStar : ℝ}
    (hm : 0 < m) (hc : 0 ≤ c) (hg : 0 < g) (hε₀ : 0 < ε₀) (hS : 0 < S) (hV : 0 < V)
    (hrg : r < g) {x : ℝ → ℝ} (hsol : IsGlobalMemsSolution m c k b g ε₀ S V x)
    (hbound : ∀ t ≥ 0, x t ≤ r) (hlim : Tendsto x atTop (𝓝 xStar)) :
    Tendsto (deriv x) atTop (𝓝 0) := by
  let M : ℝ := Real.sqrt (2 * (memsEnergy m k b g ε₀ S V 0 0 -
    (min 0 (1 / 2 * k) * r ^ 2 + min 0 (1 / 4 * b) * r ^ 4 -
      (1 / 2) * ε₀ * S * V ^ 2 / (g - r))) / m)
  let A : ℝ := max ((|c| * M + |k| * r + |b| * r ^ 3 +
    (1 / 2) * ε₀ * S * V ^ 2 / (g - r) ^ 2) / m) 1
  have hA_pos : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hv_bound : ∀ t > 0, |deriv x t| ≤ M := fun t ht ↦ by
    have hT := (isGlobalMemsSolution_def m c k b g ε₀ S V x).mp hsol (t + 1) (by linarith)
    rw [← hT.derivWithin_eq_deriv ⟨ht, lt_add_one t⟩]
    exact (globPhase hsol (by linarith : 0 < t + 1)).norm_vel_le_of_le hm hc hg hε₀ hS hV
      ⟨ht.le, lt_add_one t⟩ hrg (hbound t ht.le)
  have ha_bound : ∀ t > 0, |memsAccel m c k b g ε₀ S V (x t) (deriv x t)| ≤ A := fun t ht ↦
    le_trans (IsMemsPhaseSolution.accel_abs_le_of_le hm hε₀.le hS.le hrg
      (hsol.nonneg hm hc hg hε₀ hS hV ht.le) (hbound t ht.le) (hv_bound t ht)) (le_max_left _ _)
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := ε / (2 * A)
  have hδ_pos : 0 < δ := div_pos hε (mul_pos two_pos hA_pos)
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hlim (ε * δ / 4) (by positivity)
  refine ⟨max T 1, fun t ht ↦ ?_⟩
  have htT : T ≤ t := (le_max_left T 1).trans ht
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ((le_max_right T 1).trans ht)
  have hxdiff : |x (t + δ) - x t| < ε * δ / 2 := by
    have h1 := hT (t + δ) (by linarith)
    have h2 := hT t htT
    rw [Real.dist_eq] at h1 h2
    have htri : |(x (t + δ) - xStar) + (xStar - x t)| ≤ |x (t + δ) - xStar| + |xStar - x t| :=
      abs_add_le _ _
    rw [abs_sub_comm xStar (x t)] at htri
    rw [show x (t + δ) - x t = (x (t + δ) - xStar) + (xStar - x t) by ring]
    linarith
  have hv_mvt : ∀ s ∈ Icc t (t + δ), |deriv x s - deriv x t| ≤ ε / 2 := fun s hs ↦ by
    have hmvt := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun u hu ↦ (hsol.secondOrderODE (ht_pos.trans_le hu.1)).2.hasDerivWithinAt)
      (fun u hu ↦ (Real.norm_eq_abs _).trans_le (ha_bound u (ht_pos.trans_le hu.1))) s hs
    rw [Real.norm_eq_abs] at hmvt
    calc |deriv x s - deriv x t| ≤ A * (s - t) := hmvt
      _ ≤ A * δ := mul_le_mul_of_nonneg_left (by linarith [hs.2]) hA_pos.le
      _ = ε / 2 := by dsimp only [δ]; field_simp [hA_pos.ne']
  rw [Real.dist_eq, sub_zero]
  by_contra hge; push Not at hge
  rcases le_abs.mp hge with hpos | hneg
  · have hmono : MonotoneOn (fun s ↦ x s - (ε / 2) * s) (Icc t (t + δ)) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun s ↦ deriv x s - ε / 2)
        (convex_Icc t (t + δ))
        (fun s hs ↦ ((hsol.secondOrderODE (ht_pos.trans_le hs.1)).1.fun_sub
          ((hasDerivAt_id s).const_mul (ε / 2))).continuousAt.continuousWithinAt)
        (fun s hs ↦ ?_) (fun s hs ↦ ?_)
      · rw [interior_Icc] at hs
        exact ((hsol.secondOrderODE (ht_pos.trans hs.1)).1.fun_sub
          ((hasDerivAt_id s).const_mul (ε / 2))).hasDerivWithinAt.congr_deriv (by simp)
      · rw [interior_Icc] at hs
        linarith [neg_abs_le (deriv x s - deriv x t), hv_mvt s ⟨hs.1.le, hs.2.le⟩]
    have hdiff := hmono (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith))
      (by linarith)
    linarith [le_abs_self (x (t + δ) - x t)]
  · have hmono : MonotoneOn (fun s ↦ -x s - (ε / 2) * s) (Icc t (t + δ)) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun s ↦ -deriv x s - ε / 2)
        (convex_Icc t (t + δ))
        (fun s hs ↦ (((hsol.secondOrderODE (ht_pos.trans_le hs.1)).1.fun_neg).fun_sub
          ((hasDerivAt_id s).const_mul (ε / 2))).continuousAt.continuousWithinAt)
        (fun s hs ↦ ?_) (fun s hs ↦ ?_)
      · rw [interior_Icc] at hs
        exact (((hsol.secondOrderODE (ht_pos.trans hs.1)).1.fun_neg).fun_sub
          ((hasDerivAt_id s).const_mul (ε / 2))).hasDerivWithinAt.congr_deriv (by simp)
      · rw [interior_Icc] at hs
        linarith [le_abs_self (deriv x s - deriv x t), hv_mvt s ⟨hs.1.le, hs.2.le⟩]
    have hdiff := hmono (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith))
      (by linarith)
    linarith [neg_le_abs (x (t + δ) - x t)]

private theorem global_upper_bound_of_tendsto {m c k b g ε₀ S V φStar : ℝ}
    (hφ_pos : 0 < φStar) {x : ℝ → ℝ} (hsol : IsGlobalMemsSolution m c k b g ε₀ S V x)
    (hlim : Tendsto x atTop (𝓝 (g - φStar))) :
    ∃ r < g, ∀ t ≥ 0, x t ≤ r := by
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (hlim.eventually (Iio_mem_nhds
    (by linarith : g - φStar < g - φStar / 2)))
  let Tpos := max T₀ 1
  have hTpos : 0 < Tpos := lt_of_lt_of_le zero_lt_one (le_max_right T₀ 1)
  have hcont : ContinuousOn x (Icc 0 Tpos) :=
    (globPhase hsol (by linarith : 0 < Tpos + 1)).continuousOn_pos.mono
      fun s hs ↦ ⟨hs.1, hs.2.trans_lt (lt_add_one Tpos)⟩
  obtain ⟨tm, htm_mem, htm_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hTpos.le⟩ hcont
  let r := max (x tm) (g - φStar / 2)
  have hr_lt : r < g := max_lt ((globPhase hsol (by linarith : 0 < Tpos + 1)).lt_gap
    ⟨htm_mem.1, htm_mem.2.trans_lt (lt_add_one Tpos)⟩) (by linarith)
  refine ⟨r, hr_lt, fun t ht ↦ ?_⟩
  by_cases hle : t ≤ Tpos
  · exact (htm_max ⟨ht, hle⟩).trans (le_max_left _ _)
  · push Not at hle
    exact (hT₀ t ((le_max_left T₀ 1).trans hle.le)).le.trans (le_max_right _ _)

private theorem hasDerivAt_centerProxy {m c k b g ε₀ S V φStar : ℝ}
    (hm : m ≠ 0) (hc : c ≠ 0) {x : ℝ → ℝ} (hsol : IsGlobalMemsSolution m c k b g ε₀ S V x)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun τ ↦ (g - φStar - x τ) - (m / c) * deriv x τ)
      (-pullbackPolyF b k g ε₀ S V (g - x t) / (c * (g - x t) ^ 2)) t := by
  have hode := hsol.secondOrderODE ht
  have hx_lt : x t < g :=
    (globPhase hsol (by linarith : 0 < t + 1)).lt_gap ⟨ht.le, lt_add_one t⟩
  have h1 : HasDerivAt (fun τ ↦ g - φStar - x τ) (-deriv x t) t := by
    simpa using (hasDerivAt_const t (g - φStar)).fun_sub hode.1
  have h2 : HasDerivAt (fun τ ↦ (m / c) * deriv x τ)
      ((m / c) * memsAccel m c k b g ε₀ S V (x t) (deriv x t)) t :=
    hode.2.const_mul (m / c)
  refine (h1.fun_sub h2).congr_deriv ?_
  have ha := memsAccel_eq_pullbackPolyF_div hm hx_lt.ne c k b ε₀ S V (deriv x t)
  have hgx : g - x t ≠ 0 := sub_ne_zero.mpr hx_lt.ne.symm
  rw [show -deriv x t - m / c * memsAccel m c k b g ε₀ S V (x t) (deriv x t) =
      -(m * memsAccel m c k b g ε₀ S V (x t) (deriv x t) + c * deriv x t) / c by
    field_simp [hc]; ring, ha]
  field_simp [hc, hgx]

private theorem crit_inv_bounds {m c k b g ε₀ S V φStar : ℝ}
    (hm : 0 < m) (hc : 0 < c) (hg : 0 < g) (hε₀ : 0 < ε₀) (hS : 0 < S) (hV : 0 < V)
    (hφStar_mem : φStar ∈ Ioo 0 g)
    (hF : pullbackPolyF b k g ε₀ S V φStar = 0)
    (hG : pullbackPolyG b k g φStar = 0)
    (hH : 0 < pullbackPolyH b k g φStar)
    (huniq : ∀ φ ∈ Icc 0 g, pullbackPolyF b k g ε₀ S V φ = 0 → φ = φStar)
    {x : ℝ → ℝ} (hsol : IsGlobalMemsSolution m c k b g ε₀ S V x)
    (hx_le : ∀ᶠ t in atTop, x t ≤ g - φStar)
    (hv_nonneg : ∀ᶠ t in atTop, 0 ≤ deriv x t)
    (hx_lim : Tendsto x atTop (𝓝 (g - φStar))) :
    Tendsto (deriv x) atTop (𝓝 0) ∧
      (∀ t > 0, 0 ≤ (g - φStar - x t) - (m / c) * deriv x t) ∧
      AntitoneOn (fun t ↦ (g - φStar - x t) - (m / c) * deriv x t) (Ioi 0) ∧
      (∃ C₂ : ℝ, ∀ᶠ t in atTop, 0 ≤ g - φStar - x t ∧ g - φStar - x t ≤ C₂ * t⁻¹) ∧
      (∀ᶠ t in atTop,
        pullbackPolyF b k g ε₀ S V (g - x t) / (c * (g - x t) ^ 2) ≤
          (8 * pullbackPolyH b k g φStar / (c * φStar ^ 2)) * (g - φStar - x t) ^ 2) := by
  obtain ⟨r, hrg, hbound⟩ := global_upper_bound_of_tendsto hφStar_mem.1 hsol hx_lim
  have hv_lim := tendsto_deriv_zero_of_isGlobalMemsSolution_tendsto
    hm hc.le hg hε₀ hS hV hrg hsol hbound hx_lim
  let u : ℝ → ℝ := fun t ↦ g - φStar - x t
  let y : ℝ → ℝ := fun t ↦ u t - (m / c) * deriv x t
  let y' : ℝ → ℝ := fun t ↦ -pullbackPolyF b k g ε₀ S V (g - x t) / (c * (g - x t) ^ 2)
  have hu_lim : Tendsto u atTop (𝓝 0) := by
    simpa [u] using (tendsto_const_nhds (x := g - φStar)).sub hx_lim
  have hy_lim : Tendsto y atTop (𝓝 0) := by
    simpa [y] using hu_lim.sub (hv_lim.const_mul (m / c))
  have hy_deriv : ∀ t > 0, HasDerivAt y (y' t) t := fun t ht ↦
    hasDerivAt_centerProxy hm.ne' hc.ne' hsol ht
  have hy'_nonpos : ∀ t > 0, y' t ≤ 0 := fun t ht ↦ by
    have hx_nonneg : 0 ≤ x t := hsol.nonneg hm hc.le hg hε₀ hS hV ht.le
    have hx_lt : x t < g :=
      (globPhase hsol (by linarith : 0 < t + 1)).lt_gap ⟨ht.le, lt_add_one t⟩
    have hF_nonneg := pullbackPolyF_nonneg_of_unique_root hε₀ hS hV hF huniq
      (φ := g - x t) ⟨by linarith, by linarith⟩
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hF_nonneg)
      (mul_nonneg hc.le (sq_nonneg _))
  have hy_anti : AntitoneOn y (Ioi 0) := fun a ha b hb hab ↦
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
      (fun s hs ↦ (hy_deriv s (ha.trans_le hs.1)).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hy_deriv s (ha.trans_le (interior_subset hs).1)).hasDerivWithinAt)
      (fun s hs ↦ hy'_nonpos s (ha.trans_le (interior_subset hs).1))
      (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  have hy_nonneg : ∀ t > 0, 0 ≤ y t := fun t ht ↦ by
    by_contra hneg; push Not at hneg
    obtain ⟨s, hs, hts⟩ :=
      ((hy_lim.eventually (lt_mem_nhds hneg)).and (eventually_ge_atTop t)).exists
    exact absurd hs (not_lt.mpr (hy_anti ht (ht.trans_le hts) hts))
  let H := pullbackPolyH b k g φStar
  have hrem_lim : Tendsto (fun t ↦ pullbackPolyRemainder b k g φStar (u t))
      atTop (𝓝 (pullbackPolyRemainder b k g φStar 0)) :=
    ((continuous_pullbackPolyRemainder b k g φStar).continuousAt.tendsto).comp hu_lim
  have hF_bounds_ev : ∀ᶠ t in atTop,
      H / 2 * u t ^ 2 ≤ pullbackPolyF b k g ε₀ S V (g - x t) ∧
      pullbackPolyF b k g ε₀ S V (g - x t) ≤ 2 * H * u t ^ 2 := by
    have h1 := hu_lim.eventually (Metric.ball_mem_nhds 0
      (div_pos (half_pos hH) (by positivity : 0 < |pullbackPolyRemainder b k g φStar 0| + 1)))
    have h2 := hrem_lim.eventually (Metric.ball_mem_nhds _ one_pos)
    filter_upwards [h1, h2] with t ht1 ht2
    have hgx : g - x t = φStar + u t := by dsimp only [u]; ring
    rw [Real.dist_eq, sub_zero] at ht1
    rw [Real.dist_eq] at ht2
    rw [hgx, pullbackPolyF_taylor_at_crit hF hG]
    have hR : |pullbackPolyRemainder b k g φStar (u t)| ≤
        |pullbackPolyRemainder b k g φStar 0| + 1 := by
      linarith [abs_sub_abs_le_abs_sub (pullbackPolyRemainder b k g φStar (u t))
        (pullbackPolyRemainder b k g φStar 0)]
    have hden : 0 < |pullbackPolyRemainder b k g φStar 0| + 1 := by positivity
    have hmul : |u t * pullbackPolyRemainder b k g φStar (u t)| ≤ H / 2 := by
      rw [abs_mul]
      calc |u t| * |pullbackPolyRemainder b k g φStar (u t)|
          ≤ (H / 2 / (|pullbackPolyRemainder b k g φStar 0| + 1)) *
              (|pullbackPolyRemainder b k g φStar 0| + 1) :=
            mul_le_mul ht1.le hR (abs_nonneg _) (by positivity)
        _ = H / 2 := div_mul_cancel₀ _ hden.ne'
    obtain ⟨hlo, hhi⟩ := abs_le.mp hmul
    refine ⟨?_, ?_⟩
    · calc H / 2 * u t ^ 2 ≤ (H + u t * pullbackPolyRemainder b k g φStar (u t)) * u t ^ 2 :=
            mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
        _ = H * u t ^ 2 + u t ^ 3 * pullbackPolyRemainder b k g φStar (u t) := by ring
    · calc H * u t ^ 2 + u t ^ 3 * pullbackPolyRemainder b k g φStar (u t)
          = (H + u t * pullbackPolyRemainder b k g φStar (u t)) * u t ^ 2 := by ring
        _ ≤ 2 * H * u t ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have hgap_bounds_ev : ∀ᶠ t in atTop, φStar / 2 ≤ g - x t ∧ g - x t ≤ 2 * φStar := by
    filter_upwards [hu_lim.eventually (Metric.ball_mem_nhds 0 (half_pos hφStar_mem.1))] with t ht
    rw [Real.dist_eq, sub_zero] at ht
    obtain ⟨hlo, hhi⟩ := abs_le.mp ht.le
    dsimp only [u] at hlo hhi
    exact ⟨by linarith, by linarith [hφStar_mem.1]⟩
  have hq_upper : ∀ᶠ t in atTop,
      pullbackPolyF b k g ε₀ S V (g - x t) / (c * (g - x t) ^ 2) ≤
        (8 * H / (c * φStar ^ 2)) * u t ^ 2 := by
    filter_upwards [hF_bounds_ev, hgap_bounds_ev] with t hFt hgt
    have hgx_pos : 0 < g - x t := lt_of_lt_of_le (half_pos hφStar_mem.1) hgt.1
    have hden_ge : c * (φStar / 2) ^ 2 ≤ c * (g - x t) ^ 2 := by
      have hsq : (φStar / 2) ^ 2 ≤ (g - x t) ^ 2 := by nlinarith [hφStar_mem.1]
      nlinarith
    have hden_pos : 0 < c * (φStar / 2) ^ 2 := by positivity [hφStar_mem.1]
    calc pullbackPolyF b k g ε₀ S V (g - x t) / (c * (g - x t) ^ 2)
        ≤ (2 * H * u t ^ 2) / (c * (g - x t) ^ 2) :=
          div_le_div_of_nonneg_right hFt.2 (mul_nonneg hc.le (sq_nonneg _))
      _ ≤ (2 * H * u t ^ 2) / (c * (φStar / 2) ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) hden_pos hden_ge
      _ = (8 * H / (c * φStar ^ 2)) * u t ^ 2 := by field_simp [hc.ne', hφStar_mem.1.ne']; ring
  let κ₀ : ℝ := H / (8 * c * φStar ^ 2)
  have hκ₀_pos : 0 < κ₀ := by positivity [hφStar_mem.1]
  have hy'_bound : ∀ᶠ t in atTop, y' t ≤ -κ₀ * y t ^ 2 := by
    filter_upwards [eventually_gt_atTop 0, hx_le, hv_nonneg, hF_bounds_ev, hgap_bounds_ev]
      with t ht _ hvt hFt hgt
    have hy_le_u : y t ≤ u t := by
      have : 0 ≤ (m / c) * deriv x t := mul_nonneg (div_pos hm hc).le hvt
      dsimp only [y]; linarith
    have hy_sq : y t ^ 2 ≤ u t ^ 2 := by nlinarith [hy_nonneg t ht]
    have hgx_pos : 0 < g - x t :=
      sub_pos.mpr ((globPhase hsol (by linarith : 0 < t + 1)).lt_gap ⟨ht.le, lt_add_one t⟩)
    have hden_le : c * (g - x t) ^ 2 ≤ 4 * c * φStar ^ 2 := by
      have hsq : (g - x t) ^ 2 ≤ (2 * φStar) ^ 2 := by nlinarith
      nlinarith
    have hden_pos : 0 < c * (g - x t) ^ 2 := mul_pos hc (sq_pos_of_pos hgx_pos)
    have hfrac1 : κ₀ * u t ^ 2 ≤ pullbackPolyF b k g ε₀ S V (g - x t) / (c * (g - x t) ^ 2) :=
      calc κ₀ * u t ^ 2 = H / 2 * u t ^ 2 / (4 * c * φStar ^ 2) := by dsimp only [κ₀]; ring
        _ ≤ (H / 2 * u t ^ 2) / (c * (g - x t) ^ 2) :=
            div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
        _ ≤ pullbackPolyF b k g ε₀ S V (g - x t) / (c * (g - x t) ^ 2) :=
            div_le_div_of_nonneg_right hFt.1 hden_pos.le
    have h1 : κ₀ * y t ^ 2 ≤ κ₀ * u t ^ 2 := mul_le_mul_of_nonneg_left hy_sq hκ₀_pos.le
    dsimp only [y']
    linarith [show -pullbackPolyF b k g ε₀ S V (g - x t) / (c * (g - x t) ^ 2) =
      -(pullbackPolyF b k g ε₀ S V (g - x t) / (c * (g - x t) ^ 2)) by ring]
  obtain ⟨T₃, hT₃⟩ :=
    eventually_atTop.mp ((hy'_bound.and (eventually_gt_atTop 0)).and hx_le)
  have hy_inv_bound : ∀ t ≥ max (2 * T₃) 2, y t ≤ (2 / κ₀) * t⁻¹ :=
    inv_le_of_deriv_quad_le (hT₃ T₃ le_rfl).1.2 hκ₀_pos hy_deriv hy_nonneg hy_anti
      fun t ht ↦ (hT₃ t ht).1.1
  let T₄ : ℝ := max (2 * T₃) 2
  have hT₄_pos : 0 < T₄ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ : ℝ, ∀ t ≥ T₄, |u t| ≤ M₀ := by
    obtain ⟨T₅, hT₅⟩ := eventually_atTop.mp (hu_lim.eventually (Metric.ball_mem_nhds 0 one_pos))
    let Tmid := max T₄ T₅
    have hcont : ContinuousOn u (Icc T₄ Tmid) := fun s hs ↦
      ((hasDerivAt_const s (g - φStar)).fun_sub
        (hsol.secondOrderODE (hT₄_pos.trans_le hs.1)).1).continuousAt.continuousWithinAt
    obtain ⟨tm, _, htm_max⟩ :=
      isCompact_Icc.exists_isMaxOn ⟨T₄, left_mem_Icc.mpr (le_max_left _ _)⟩
        (continuous_abs.comp_continuousOn hcont)
    refine ⟨max |u tm| 1, fun t ht ↦ ?_⟩
    by_cases hle : t ≤ Tmid
    · exact (htm_max ⟨ht, hle⟩).trans (le_max_left _ _)
    · push Not at hle
      have h1 := hT₅ t ((le_max_right T₄ T₅).trans hle.le)
      rw [Real.dist_eq, sub_zero] at h1
      exact h1.le.trans (le_max_right _ _)
  let α : ℝ := c / m
  have hα_pos : 0 < α := div_pos hc hm
  let C₂ : ℝ := 2 * (2 / κ₀) + (2 / α) * M₀
  have hu_inv_bound : ∀ t ≥ 2 * T₄, 0 ≤ u t ∧ u t ≤ C₂ * t⁻¹ := fun t ht ↦ by
    have ht_half : T₄ ≤ t / 2 := by linarith
    have ht_pos : 0 < t := by linarith
    have ht_ge_T₃ : T₃ ≤ t := by
      have : T₃ ≤ T₄ := le_trans (by linarith [(hT₃ T₃ le_rfl).1.2]) (le_max_left (2 * T₃) 2)
      linarith
    refine ⟨by have := (hT₃ t ht_ge_T₃).2; dsimp only [u]; linarith, ?_⟩
    have hu_deriv : ∀ s ∈ Icc (t / 2) t, HasDerivAt u (-deriv x s) s := fun s hs ↦ by
      simpa using (hasDerivAt_const s (g - φStar)).fun_sub
        (hsol.secondOrderODE (hT₄_pos.trans_le (ht_half.trans hs.1))).1
    have hu_ode : ∀ s ∈ Icc (t / 2) t,
        -deriv x s + α * u s ≤ α * ((2 / κ₀) * (t / 2)⁻¹) := fun s hs ↦ by
      have hs_inv : s⁻¹ ≤ (t / 2)⁻¹ :=
        (inv_le_inv₀ (hT₄_pos.trans_le (ht_half.trans hs.1)) (by linarith)).mpr hs.1
      have h1 : y s ≤ (2 / κ₀) * (t / 2)⁻¹ :=
        (hy_inv_bound s (ht_half.trans hs.1)).trans
          (mul_le_mul_of_nonneg_left hs_inv (by positivity))
      rw [show -deriv x s + α * u s = α * y s by
        dsimp only [α, y]; field_simp [hm.ne', hc.ne']; ring]
      exact mul_le_mul_of_nonneg_left h1 hα_pos.le
    have hstep := exp_integrating_factor_le (by linarith : t / 2 ≤ t) hα_pos (by positivity)
      hu_deriv hu_ode
    have hdiv_eq : α * ((2 / κ₀) * (t / 2)⁻¹) / α = 2 * (2 / κ₀) * t⁻¹ := by
      field_simp [hα_pos.ne', ht_pos.ne']
    have hterm2 : Real.exp (-α * (t - t / 2)) * |u (t / 2)| ≤ (2 / α * M₀) * t⁻¹ := by
      calc Real.exp (-α * (t - t / 2)) * |u (t / 2)|
          ≤ ((2 / α) * t⁻¹) * M₀ := mul_le_mul (exp_neg_half_le_inv hα_pos ht_pos)
            (hM₀ (t / 2) ht_half) (abs_nonneg _) (by positivity)
        _ = (2 / α * M₀) * t⁻¹ := by ring
    calc u t ≤ α * ((2 / κ₀) * (t / 2)⁻¹) / α + Real.exp (-α * (t - t / 2)) * |u (t / 2)| := hstep
      _ ≤ 2 * (2 / κ₀) * t⁻¹ + (2 / α * M₀) * t⁻¹ := by linarith
      _ = C₂ * t⁻¹ := by dsimp only [C₂]; ring
  exact ⟨hv_lim, hy_nonneg, hy_anti, ⟨C₂, eventually_atTop.mpr ⟨2 * T₄, hu_inv_bound⟩⟩, hq_upper⟩

/-- Unconditional `O(t⁻¹)` critical convergence rate: any global solution converging monotonically
to the critical equilibrium `g - φ*` satisfies `x(t) - (g - φ*) = O(t⁻¹)` and `deriv x t → 0`
as `t → +∞` (holding uniformly for both interior parabolic-sector orbits and the strong-stable
boundary orbit). -/
theorem isBigO_sub_inv_of_tendsto_crit {m c k b g ε₀ S V φStar : ℝ}
    (hm : 0 < m) (hc : 0 < c) (hg : 0 < g) (hε₀ : 0 < ε₀) (hS : 0 < S) (hV : 0 < V)
    (hφStar_mem : φStar ∈ Ioo 0 g)
    (hF : pullbackPolyF b k g ε₀ S V φStar = 0)
    (hG : pullbackPolyG b k g φStar = 0)
    (hH : 0 < pullbackPolyH b k g φStar)
    (huniq : ∀ φ ∈ Icc 0 g, pullbackPolyF b k g ε₀ S V φ = 0 → φ = φStar)
    {x : ℝ → ℝ} (hsol : IsGlobalMemsSolution m c k b g ε₀ S V x)
    (hx_le : ∀ᶠ t in atTop, x t ≤ g - φStar)
    (hv_nonneg : ∀ᶠ t in atTop, 0 ≤ deriv x t)
    (hx_lim : Tendsto x atTop (𝓝 (g - φStar))) :
    (fun t ↦ x t - (g - φStar)) =O[atTop] (fun t ↦ t⁻¹) ∧
      Tendsto (deriv x) atTop (𝓝 0) := by
  obtain ⟨hv_lim, _, _, ⟨C₂, hu_inv⟩, _⟩ := crit_inv_bounds hm hc hg hε₀ hS hV hφStar_mem
    hF hG hH huniq hsol hx_le hv_nonneg hx_lim
  refine ⟨Asymptotics.IsBigO.of_bound |C₂| ?_, hv_lim⟩
  filter_upwards [hu_inv, eventually_gt_atTop 0] with t ht ht_pos
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg ht.1,
    abs_of_pos (inv_pos.mpr ht_pos)]
  exact ht.2.trans (mul_le_mul_of_nonneg_right (le_abs_self C₂) (inv_pos.mpr ht_pos).le)

/-- **Center-equation reduction in the sub-separatrix wedge**: if a global monotone solution
converging to `g - φ*` eventually stays in the wedge `deriv x t ≤ θ * (c / m) * (g - φ* - x t)`
for some `θ < 1`, then `y(t) := (g - φ* - x t) - (m / c) * deriv x t` solves
`TauCeti.IsCenterEquationSolution (H(φ*) / (c * (φ*)²)) y y'`, is eventually positive,
satisfies `g - φ* - x t ~ c * (φ*)² / (H(φ*) * t)`, and satisfies `deriv x = O(t⁻²)`. -/
theorem isCenterEquationSolution_of_crit_wedge {m c k b g ε₀ S V φStar θ : ℝ}
    (hm : 0 < m) (hc : 0 < c) (hg : 0 < g) (hε₀ : 0 < ε₀) (hS : 0 < S) (hV : 0 < V)
    (hφStar_mem : φStar ∈ Ioo 0 g)
    (hF : pullbackPolyF b k g ε₀ S V φStar = 0)
    (hG : pullbackPolyG b k g φStar = 0)
    (hH : 0 < pullbackPolyH b k g φStar)
    (huniq : ∀ φ ∈ Icc 0 g, pullbackPolyF b k g ε₀ S V φ = 0 → φ = φStar)
    {x : ℝ → ℝ} (hsol : IsGlobalMemsSolution m c k b g ε₀ S V x)
    (hx_le : ∀ᶠ t in atTop, x t ≤ g - φStar)
    (hv_nonneg : ∀ᶠ t in atTop, 0 ≤ deriv x t)
    (hx_lim : Tendsto x atTop (𝓝 (g - φStar)))
    (hθ : θ < 1)
    (hwedge : ∀ᶠ t in atTop, deriv x t ≤ θ * (c / m) * (g - φStar - x t)) :
    let H := pullbackPolyH b k g φStar
    let κ := H / (c * φStar ^ 2)
    let y : ℝ → ℝ := fun t ↦ (g - φStar - x t) - (m / c) * deriv x t
    let y' : ℝ → ℝ := fun t ↦ -pullbackPolyF b k g ε₀ S V (g - x t) / (c * (g - x t) ^ 2)
    TauCeti.IsCenterEquationSolution κ y y' ∧
      (∀ᶠ t in atTop, 0 < y t) ∧
      ((fun t ↦ g - φStar - x t) ~[atTop] fun t ↦ c * φStar ^ 2 / (H * t)) ∧
      ((deriv x) =O[atTop] fun t ↦ (t ^ 2)⁻¹) := by
  intro H κ y y'
  obtain ⟨hv_lim, hy_nonneg, _, ⟨C₂, hu_inv⟩, hq_upper⟩ := crit_inv_bounds hm hc hg hε₀ hS hV
    hφStar_mem hF hG hH huniq hsol hx_le hv_nonneg hx_lim
  let u : ℝ → ℝ := fun t ↦ g - φStar - x t
  let w : ℝ → ℝ := fun t ↦ u t - y t
  let δ : ℝ := 1 - θ
  have hδ_pos : 0 < δ := sub_pos.mpr hθ
  have hu_lim : Tendsto u atTop (𝓝 0) := by
    simpa [u] using (tendsto_const_nhds (x := g - φStar)).sub hx_lim
  have hy_lim : Tendsto y atTop (𝓝 0) := by
    simpa [y, u] using hu_lim.sub (hv_lim.const_mul (m / c))
  have hy_wedge : ∀ᶠ t in atTop, δ * u t ≤ y t ∧ y t ≤ u t := by
    filter_upwards [hwedge, hv_nonneg] with t hwt hvt
    have hmc : (m / c) * deriv x t ≤ θ * u t := by
      calc (m / c) * deriv x t ≤ (m / c) * (θ * (c / m) * u t) :=
            mul_le_mul_of_nonneg_left hwt (div_pos hm hc).le
        _ = θ * u t := by field_simp [hm.ne', hc.ne']
    have hyu : y t ≤ u t := by
      have : 0 ≤ (m / c) * deriv x t := mul_nonneg (div_pos hm hc).le hvt
      dsimp only [y, u]; linarith
    exact ⟨by dsimp only [y, u, δ]; linarith, hyu⟩
  have hy_pos_ev : ∀ᶠ t in atTop, 0 < y t := by
    filter_upwards [eventually_gt_atTop 0, hy_wedge, hu_inv, hv_nonneg] with t ht hyw hu _
    refine (hy_nonneg t ht).lt_of_ne (Ne.symm fun hy0 ↦ ?_)
    have hu0 : u t = 0 := by nlinarith [hyw.1, hu.1]
    have hv0 : deriv x t = 0 := by
      have hmc : (m / c) * deriv x t = 0 := by
        dsimp only [y, u] at hy0 hu0; linarith
      exact (mul_eq_zero.mp hmc).resolve_left (div_pos hm hc).ne'
    have hx_eq : x t = g - φStar := by dsimp only [u] at hu0; linarith
    rcases hsol.ne_crit_state hm.ne' hφStar_mem.1 hφStar_mem.2 hF ht with h1 | h2
    · exact h1 hx_eq
    · exact h2 hv0
  let K₁ : ℝ := 8 * H / (c * φStar ^ 2)
  let K₂ : ℝ := K₁ * C₂ ^ 2
  have hK₁_nonneg : 0 ≤ K₁ := by positivity [hφStar_mem.1]
  have hK₂_nonneg : 0 ≤ K₂ := by positivity
  obtain ⟨T₅, hT₅⟩ := eventually_atTop.mp
    (((((eventually_ge_atTop (1 : ℝ)).and hu_inv).and (hv_nonneg.and hq_upper)).and
      (hy_wedge.and hy_pos_ev)).and (hv_lim.eventually (Metric.ball_mem_nhds 0 one_pos)))
  let α : ℝ := c / m
  have hα_pos : 0 < α := div_pos hc hm
  let M₁ : ℝ := m / c
  let C₃ : ℝ := 4 * K₂ / α + 16 / α ^ 2 * M₁
  have hw_inv2 : ∀ t ≥ 2 * T₅, 0 ≤ w t ∧ w t ≤ C₃ * (t ^ 2)⁻¹ := fun t ht ↦ by
    have htT₅ : T₅ ≤ t := by linarith [(hT₅ T₅ le_rfl).1.1.1.1]
    have ht_half : T₅ ≤ t / 2 := by linarith
    have ht_pos : 0 < t := by linarith [(hT₅ T₅ le_rfl).1.1.1.1]
    have hw_eq : ∀ s, w s = (m / c) * deriv x s := fun s ↦ by dsimp only [w, y, u]; ring
    refine ⟨by rw [hw_eq]; exact mul_nonneg (div_pos hm hc).le (hT₅ t htT₅).1.1.2.1, ?_⟩
    have hw_deriv : ∀ s ∈ Icc (t / 2) t, HasDerivAt w (-(deriv x s) - y' s) s := fun s hs ↦ by
      have hs_pos : 0 < s := by linarith [(hT₅ T₅ le_rfl).1.1.1.1, ht_half, hs.1]
      have hu_d : HasDerivAt u (-deriv x s) s := by
        simpa using (hasDerivAt_const s (g - φStar)).fun_sub (hsol.secondOrderODE hs_pos).1
      exact hu_d.fun_sub (hasDerivAt_centerProxy hm.ne' hc.ne' hsol hs_pos)
    have hw_ode : ∀ s ∈ Icc (t / 2) t,
        (-(deriv x s) - y' s) + α * w s ≤ (4 * K₂) * (t ^ 2)⁻¹ := fun s hs ↦ by
      have hsT₅ : T₅ ≤ s := ht_half.trans hs.1
      have hus := (hT₅ s hsT₅).1.1.1.2
      have hus2 : u s ^ 2 ≤ C₂ ^ 2 * (s ^ 2)⁻¹ := by
        calc u s ^ 2 ≤ (C₂ * s⁻¹) ^ 2 := by nlinarith [hus.1, hus.2]
          _ = C₂ ^ 2 * (s ^ 2)⁻¹ := by ring
      have ht2_pos : 0 < t / 2 := half_pos ht_pos
      have hs_inv2 : (s ^ 2)⁻¹ ≤ ((t / 2) ^ 2)⁻¹ :=
        (inv_le_inv₀ (sq_pos_of_pos (ht2_pos.trans_le hs.1))
          (sq_pos_of_pos ht2_pos)).mpr (pow_le_pow_left₀ ht2_pos.le hs.1 2)
      have hq_le : -y' s ≤ (4 * K₂) * (t ^ 2)⁻¹ := by
        rw [show -y' s = pullbackPolyF b k g ε₀ S V (g - x s) / (c * (g - x s) ^ 2) by
          dsimp only [y']; ring]
        calc pullbackPolyF b k g ε₀ S V (g - x s) / (c * (g - x s) ^ 2)
            ≤ K₁ * u s ^ 2 := (hT₅ s hsT₅).1.1.2.2
          _ ≤ K₁ * (C₂ ^ 2 * (s ^ 2)⁻¹) := mul_le_mul_of_nonneg_left hus2 hK₁_nonneg
          _ = K₂ * (s ^ 2)⁻¹ := by dsimp only [K₂]; ring
          _ ≤ K₂ * ((t / 2) ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hs_inv2 hK₂_nonneg
          _ = (4 * K₂) * (t ^ 2)⁻¹ := by field_simp [ht_pos.ne']; ring
      rw [show (-(deriv x s) - y' s) + α * w s = -y' s by
        rw [hw_eq]; dsimp only [α]; field_simp [hm.ne', hc.ne']; ring]
      exact hq_le
    have hstep := exp_integrating_factor_le (by linarith : t / 2 ≤ t) hα_pos (by positivity)
      hw_deriv hw_ode
    have hw_half_bound : |w (t / 2)| ≤ M₁ := by
      have hv_ball := (hT₅ (t / 2) ht_half).2
      rw [Real.dist_eq, sub_zero] at hv_ball
      rw [hw_eq, abs_mul, abs_of_pos (div_pos hm hc)]
      exact (mul_le_mul_of_nonneg_left hv_ball.le (div_pos hm hc).le).trans_eq
        (by dsimp only [M₁]; ring)
    have hterm2 : Real.exp (-α * (t - t / 2)) * |w (t / 2)| ≤ (16 / α ^ 2 * M₁) * (t ^ 2)⁻¹ :=
      calc Real.exp (-α * (t - t / 2)) * |w (t / 2)|
          ≤ ((16 / α ^ 2) * (t ^ 2)⁻¹) * M₁ := mul_le_mul (exp_neg_half_le_inv_sq hα_pos ht_pos)
            hw_half_bound (abs_nonneg _) (by positivity)
        _ = (16 / α ^ 2 * M₁) * (t ^ 2)⁻¹ := by ring
    have hdiv_eq : 4 * K₂ * (t ^ 2)⁻¹ / α = 4 * K₂ / α * (t ^ 2)⁻¹ := by ring
    calc w t ≤ 4 * K₂ * (t ^ 2)⁻¹ / α + Real.exp (-α * (t - t / 2)) * |w (t / 2)| := hstep
      _ ≤ 4 * K₂ / α * (t ^ 2)⁻¹ + (16 / α ^ 2 * M₁) * (t ^ 2)⁻¹ := by linarith
      _ = C₃ * (t ^ 2)⁻¹ := by dsimp only [C₃]; ring
  have hv_inv2 : (deriv x) =O[atTop] fun t ↦ (t ^ 2)⁻¹ := by
    refine Asymptotics.IsBigO.of_bound ((c / m) * |C₃|) ?_
    filter_upwards [eventually_ge_atTop (2 * T₅), eventually_gt_atTop 0] with t ht ht_pos
    have hw_t := hw_inv2 t ht
    have hdx : deriv x t = (c / m) * w t := by
      dsimp only [w, y, u]; field_simp [hm.ne', hc.ne']; ring
    rw [Real.norm_eq_abs, Real.norm_eq_abs, hdx, abs_mul, abs_of_pos (div_pos hc hm),
      abs_of_pos (inv_pos.mpr (sq_pos_of_pos ht_pos)), abs_of_nonneg hw_t.1]
    calc (c / m) * w t ≤ (c / m) * (|C₃| * (t ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left
            (hw_t.2.trans (mul_le_mul_of_nonneg_right (le_abs_self C₃) (by positivity)))
            (div_pos hc hm).le
      _ = c / m * |C₃| * (t ^ 2)⁻¹ := by ring
  let K₃ : ℝ := K₁ / δ ^ 2 + 1
  have hK₃_pos : 0 < K₃ := by positivity
  let K₄ : ℝ := (y T₅)⁻¹ + K₃
  have hT₅_pos : 0 < T₅ := by linarith [(hT₅ T₅ le_rfl).1.1.1.1]
  have hK₄_pos : 0 < K₄ := by positivity [(hT₅ T₅ le_rfl).1.2.2]
  have hy_lower : ∀ t ≥ T₅, K₄⁻¹ * t⁻¹ ≤ y t :=
    inv_ge_of_deriv_quad_ge (hT₅ T₅ le_rfl).1.1.1.1 hK₃_pos fun s hs ↦ by
      have hyw := (hT₅ s hs).1.2.1
      have hus := (hT₅ s hs).1.1.1.2
      have hu_le_y : u s ≤ δ⁻¹ * y s := by
        rw [inv_mul_eq_div, le_div_iff₀' hδ_pos]; exact hyw.1
      have hus2 : u s ^ 2 ≤ (δ⁻¹ * y s) ^ 2 := by nlinarith [hus.1]
      refine ⟨hasDerivAt_centerProxy hm.ne' hc.ne' hsol (hT₅_pos.trans_le hs),
        (hT₅ s hs).1.2.2, ?_⟩
      rw [show -y' s = pullbackPolyF b k g ε₀ S V (g - x s) / (c * (g - x s) ^ 2) by
        dsimp only [y']; ring]
      calc pullbackPolyF b k g ε₀ S V (g - x s) / (c * (g - x s) ^ 2)
          ≤ K₁ * u s ^ 2 := (hT₅ s hs).1.1.2.2
        _ ≤ K₁ * (δ⁻¹ * y s) ^ 2 := mul_le_mul_of_nonneg_left hus2 hK₁_nonneg
        _ = (K₁ / δ ^ 2) * y s ^ 2 := by rw [div_eq_mul_inv, mul_pow, ← inv_pow]; ring
        _ ≤ K₃ * y s ^ 2 := mul_le_mul_of_nonneg_right (by dsimp only [K₃]; linarith) (sq_nonneg _)
  have hrem_o : (fun t ↦ y' t + κ * y t ^ 2) =o[atTop] fun t ↦ y t ^ 2 := by
    let Ψ : ℝ → ℝ := fun v ↦
      (H * (2 * φStar + v) - φStar ^ 2 * pullbackPolyRemainder b k g φStar v) /
        (c * φStar ^ 2 * (φStar + v) ^ 2)
    have hcΨ : ContinuousAt Ψ 0 := by
      dsimp only [Ψ]
      refine ContinuousAt.div
        (((continuous_const.mul (continuous_const.add continuous_id)).sub
          (continuous_const.mul (continuous_pullbackPolyRemainder b k g φStar))).continuousAt)
        ((continuous_const.mul ((continuous_const.add continuous_id).pow 2)).continuousAt) ?_
      simp only [add_zero]; positivity [hφStar_mem.1]
    have hΨ_ev : ∀ᶠ t in atTop, |Ψ (u t)| ≤ |Ψ 0| + 1 := by
      filter_upwards [(hcΨ.tendsto.comp hu_lim).eventually (Metric.ball_mem_nhds (Ψ 0) one_pos)]
        with t ht
      dsimp only [Function.comp_def] at ht
      rw [Real.dist_eq] at ht
      linarith [abs_sub_abs_le_abs_sub (Ψ (u t)) (Ψ 0)]
    have hpart1 : (fun t ↦ y' t + κ * u t ^ 2) =o[atTop] fun t ↦ y t ^ 2 := by
      refine isLittleO_of_norm_le_mul_tendsto_zero (g := fun t ↦ (|Ψ 0| + 1) * δ⁻¹ ^ 3 * y t)
        ?_ (by simpa only [mul_zero] using hy_lim.const_mul ((|Ψ 0| + 1) * δ⁻¹ ^ 3))
      filter_upwards [eventually_ge_atTop T₅, hΨ_ev] with t ht hΨt
      have hus := (hT₅ t ht).1.1.1.2
      have hyt := (hT₅ t ht).1.2.2
      have hu_le_y : u t ≤ δ⁻¹ * y t := by
        rw [inv_mul_eq_div, le_div_iff₀' hδ_pos]; exact (hT₅ t ht).1.2.1.1
      have hgx : g - x t = φStar + u t := by dsimp only [u]; ring
      have hgx_pos : 0 < g - x t :=
        sub_pos.mpr ((globPhase hsol (by linarith : 0 < t + 1)).lt_gap
          ⟨(hT₅_pos.trans_le ht).le, lt_add_one t⟩)
      have hid : y' t + κ * u t ^ 2 = u t ^ 3 * Ψ (u t) := by
        dsimp only [y', κ, Ψ]
        rw [hgx, pullbackPolyF_taylor_at_crit hF hG]
        field_simp [hc.ne', hφStar_mem.1.ne', (hgx ▸ hgx_pos.ne' : φStar + u t ≠ 0)]; ring
      rw [Real.norm_eq_abs, Real.norm_eq_abs, hid, abs_mul, abs_pow, abs_of_nonneg hus.1,
        abs_of_nonneg (sq_nonneg (y t))]
      have hu3 : u t ^ 3 ≤ δ⁻¹ ^ 3 * y t ^ 3 := by
        calc u t ^ 3 ≤ (δ⁻¹ * y t) ^ 3 := pow_le_pow_left₀ hus.1 hu_le_y 3
          _ = δ⁻¹ ^ 3 * y t ^ 3 := by ring
      calc u t ^ 3 * |Ψ (u t)| ≤ (δ⁻¹ ^ 3 * y t ^ 3) * (|Ψ 0| + 1) :=
            mul_le_mul hu3 hΨt (abs_nonneg _) (by positivity)
        _ = ((|Ψ 0| + 1) * δ⁻¹ ^ 3 * y t) * y t ^ 2 := by ring
    have hpart2 : (fun t ↦ κ * (u t ^ 2 - y t ^ 2)) =o[atTop] fun t ↦ y t ^ 2 := by
      refine isLittleO_of_norm_le_mul_tendsto_zero
        (g := fun t ↦ κ * |C₃| * K₄ * (δ⁻¹ + 1) * t⁻¹) ?_
        (by simpa using tendsto_inv_atTop_zero.const_mul (κ * |C₃| * K₄ * (δ⁻¹ + 1)))
      filter_upwards [eventually_ge_atTop (max T₅ (2 * T₅)), eventually_gt_atTop 0]
        with t ht _
      have htT₅ : T₅ ≤ t := (le_max_left _ _).trans ht
      have hw_t := hw_inv2 t ((le_max_right _ _).trans ht)
      have hus := (hT₅ t htT₅).1.1.1.2
      have hyt := (hT₅ t htT₅).1.2.2
      have hu_le_y : u t ≤ δ⁻¹ * y t := by
        rw [inv_mul_eq_div, le_div_iff₀' hδ_pos]; exact (hT₅ t htT₅).1.2.1.1
      have ht_inv_le : t⁻¹ ≤ K₄ * y t :=
        calc t⁻¹ = K₄ * (K₄⁻¹ * t⁻¹) := by field_simp [hK₄_pos.ne']
          _ ≤ K₄ * y t := mul_le_mul_of_nonneg_left (hy_lower t htT₅) hK₄_pos.le
      have hκ_pos : 0 < κ := by positivity [hφStar_mem.1]
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos hκ_pos,
        show u t ^ 2 - y t ^ 2 = (u t - y t) * (u t + y t) by ring,
        abs_mul, abs_of_nonneg hw_t.1, abs_of_nonneg (add_nonneg hus.1 hyt.le),
        abs_of_nonneg (sq_nonneg (y t))]
      have hw_le : u t - y t ≤ |C₃| * K₄ * t⁻¹ * y t :=
        calc u t - y t = w t := rfl
          _ ≤ |C₃| * (t ^ 2)⁻¹ :=
              hw_t.2.trans (mul_le_mul_of_nonneg_right (le_abs_self C₃) (by positivity))
          _ = |C₃| * t⁻¹ * t⁻¹ := by ring
          _ ≤ |C₃| * t⁻¹ * (K₄ * y t) := mul_le_mul_of_nonneg_left ht_inv_le (by positivity)
          _ = |C₃| * K₄ * t⁻¹ * y t := by ring
      calc κ * ((u t - y t) * (u t + y t))
          ≤ κ * ((|C₃| * K₄ * t⁻¹ * y t) * ((δ⁻¹ + 1) * y t)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hw_le (by linarith) (add_nonneg hus.1 hyt.le) (by positivity)) hκ_pos.le
        _ = (κ * |C₃| * K₄ * (δ⁻¹ + 1) * t⁻¹) * y t ^ 2 := by ring
    exact (hpart1.sub hpart2).congr_left fun t ↦ by ring
  have hcenter : TauCeti.IsCenterEquationSolution κ y y' :=
    { hasDerivAt := eventually_gt_atTop 0 |>.mono fun t ht ↦
        hasDerivAt_centerProxy hm.ne' hc.ne' hsol ht
      isLittleO := hrem_o
      tendsto := hy_lim }
  have hne_zero : ¬ y =ᶠ[atTop] 0 := fun h0 ↦ by
    obtain ⟨t, ht1, ht2⟩ := (h0.and hy_pos_ev).exists
    exact ht2.ne' ht1
  have hy_eqv : y ~[atTop] fun t ↦ (κ * t)⁻¹ :=
    hcenter.isEquivalent (by positivity [hφStar_mem.1]) hne_zero
  have hu_eqv_y : u ~[atTop] y := by
    refine Asymptotics.isEquivalent_of_tendsto_one ?_
    have hbound_ratio : Tendsto (fun t ↦ u t / y t - 1) atTop (𝓝 0) := by
      refine squeeze_zero' ?_ ?_
        (by simpa using tendsto_inv_atTop_zero.const_mul (|C₃| * K₄))
      · filter_upwards [eventually_ge_atTop (max T₅ (2 * T₅))] with t ht
        have hw_t := hw_inv2 t ((le_max_right _ _).trans ht)
        have hyt := (hT₅ t ((le_max_left _ _).trans ht)).1.2.2
        have hdiv : w t / y t = u t / y t - 1 := by
          dsimp only [w]; rw [sub_div, div_self hyt.ne']
        rw [← hdiv]
        exact div_nonneg hw_t.1 hyt.le
      · filter_upwards [eventually_ge_atTop (max T₅ (2 * T₅)), eventually_gt_atTop 0]
          with t ht ht_pos
        have htT₅ : T₅ ≤ t := (le_max_left _ _).trans ht
        have hw_t := hw_inv2 t ((le_max_right _ _).trans ht)
        have hyt := (hT₅ t htT₅).1.2.2
        have hdiv : w t / y t = u t / y t - 1 := by
          dsimp only [w]; rw [sub_div, div_self hyt.ne']
        rw [← hdiv]
        calc w t / y t ≤ (|C₃| * (t ^ 2)⁻¹) / (K₄⁻¹ * t⁻¹) :=
              div_le_div₀ (by positivity)
                (hw_t.2.trans (mul_le_mul_of_nonneg_right (le_abs_self C₃) (by positivity)))
                (by positivity) (hy_lower t htT₅)
          _ = |C₃| * K₄ * t⁻¹ := by field_simp [K₄, hK₄_pos.ne', ht_pos.ne']
    simpa [Pi.div_def] using hbound_ratio.add_const 1
  have htarget_eq : (fun t ↦ (κ * t)⁻¹) = fun t ↦ c * φStar ^ 2 / (H * t) := by
    ext t; dsimp only [κ]; field_simp
  rw [htarget_eq] at hy_eqv
  exact ⟨hcenter, hy_pos_ev, hu_eqv_y.trans hy_eqv, hv_inv2⟩

/-! ### 3. Global time-rescaling `t(s)` and desingularized `s`-time asymptotics -/

/-- Global time-rescaling bridge from physical time `t` to desingularized time `s` (`dt/ds = φ²`)
for any global MEMS solution converging to a positive critical gap `φ* ∈ (0, g)`: constructs
`t : ℝ → ℝ` on `[0, ∞)` yielding global `IsDesingSolution`s with `t(s) / s → (φ*)^2`. -/
theorem exists_global_desingSolution_of_tendsto_crit {m c k b g ε₀ S V φStar : ℝ}
    (hm : 0 < m) (hc : 0 ≤ c) (hg : 0 < g) (hε₀ : 0 < ε₀) (hS : 0 < S) (hV : 0 < V)
    (hφStar_mem : φStar ∈ Ioo 0 g)
    {x : ℝ → ℝ} (hsol : IsGlobalMemsSolution m c k b g ε₀ S V x)
    (hx_lim : Tendsto x atTop (𝓝 (g - φStar))) :
    ∃ t : ℝ → ℝ,
      t 0 = 0 ∧ StrictMonoOn t (Ici 0) ∧ Tendsto t atTop atTop ∧
      (∀ s ≥ 0, HasDerivWithinAt t ((g - x (t s)) ^ 2) (Ici 0) s) ∧
      (∀ S_len > 0, IsDesingSolution m c k b g ε₀ S V S_len
        (fun s ↦ g - x (t s)) (fun s ↦ -derivWithin x (Ici 0) (t s))) ∧
      Tendsto (fun s ↦ t s / s) atTop (𝓝 (φStar ^ 2)) := by
  classical
  obtain ⟨r, hrg, hbound⟩ := global_upper_bound_of_tendsto hφStar_mem.1 hsol hx_lim
  let φ : ℝ → ℝ := fun τ ↦ g - x τ
  let ψ : ℝ → ℝ := fun τ ↦ -derivWithin x (Ici 0) τ
  let invSq : ℝ → ℝ := fun τ ↦ (φ τ ^ 2)⁻¹
  have hφ_bounds : ∀ τ ≥ 0, g - r ≤ φ τ ∧ φ τ ≤ g := fun τ hτ ↦
    ⟨by dsimp only [φ]; linarith [hbound τ hτ],
      by dsimp only [φ]; linarith [hsol.nonneg hm hc hg hε₀ hS hV hτ]⟩
  have hgr_pos : 0 < g - r := sub_pos.mpr hrg
  have hφ_cont : ContinuousOn φ (Ici 0) := fun τ hτ ↦
    ((hasDerivWithinAt_const τ (Ici 0) g).fun_sub
      ((globPhase hsol (by linarith [mem_Ici.mp hτ] : 0 < τ + 1)).hasDerivWithinAt_pos
        ⟨hτ, lt_add_one τ⟩)).continuousWithinAt
  have hinvSq_cont : ContinuousOn invSq (Ici 0) :=
    (hφ_cont.pow 2).inv₀ fun τ hτ ↦ pow_ne_zero 2 (hgr_pos.trans_le (hφ_bounds τ hτ).1).ne'
  let sFun : ℝ → ℝ := fun τ ↦ ∫ u in (0 : ℝ)..τ, invSq u
  have hs0 : sFun 0 = 0 := intervalIntegral.integral_same
  have hs_deriv : ∀ τ ≥ 0, HasDerivWithinAt sFun (invSq τ) (Ici 0) τ := fun τ hτ ↦ by
    have hc_icc : ContinuousOn invSq (Icc 0 (τ + 1)) := hinvSq_cont.mono fun _ hu ↦ hu.1
    have hmem : τ ∈ Icc 0 (τ + 1) := ⟨hτ, (lt_add_one τ).le⟩
    have : Fact (τ ∈ Icc 0 (τ + 1)) := ⟨hmem⟩
    have hd_icc : HasDerivWithinAt sFun (invSq τ) (Icc 0 (τ + 1)) τ :=
      intervalIntegral.integral_hasDerivWithinAt_right
        ((hc_icc.mono (uIcc_subset_Icc ⟨le_rfl, by linarith⟩ hmem)).intervalIntegrable)
        (hc_icc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc τ) (hc_icc τ hmem)
    exact hd_icc.mono_of_mem_nhdsWithin (by
      rw [← Ici_inter_Iic]; exact inter_mem_nhdsWithin _ (Iic_mem_nhds (lt_add_one τ)))
  have hs_diff_lower : ∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → τ₁ ≤ τ₂ →
      (g ^ 2)⁻¹ * (τ₂ - τ₁) ≤ sFun τ₂ - sFun τ₁ := fun τ₁ τ₂ hτ₁ h12 ↦ by
    have hd : ∀ u ∈ Icc τ₁ τ₂,
        HasDerivWithinAt (fun y ↦ sFun y - (g ^ 2)⁻¹ * y) (invSq u - (g ^ 2)⁻¹)
          (Icc τ₁ τ₂) u := fun u hu ↦
      ((hs_deriv u (hτ₁.trans hu.1)).mono fun _ (hw : _ ∈ Icc τ₁ τ₂) ↦ hτ₁.trans hw.1).fun_sub
        (((hasDerivAt_id' u).const_mul ((g ^ 2)⁻¹)).hasDerivWithinAt.congr_deriv (by ring))
    have hmono : MonotoneOn (fun y ↦ sFun y - (g ^ 2)⁻¹ * y) (Icc τ₁ τ₂) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc τ₁ τ₂)
        (fun u hu ↦ (hd u hu).continuousWithinAt)
        (fun u hu ↦ (hd u (interior_subset hu)).mono interior_subset)
        (fun u hu ↦ by
          have hu0 := hτ₁.trans (interior_subset hu).1
          have hφ_pos : 0 < φ u := hgr_pos.trans_le (hφ_bounds u hu0).1
          have hsq : φ u ^ 2 ≤ g ^ 2 := by nlinarith [hφ_bounds u hu0]
          rw [sub_nonneg]; exact (inv_le_inv₀ (sq_pos_of_pos hg) (sq_pos_of_pos hφ_pos)).mpr hsq)
    linarith [hmono (left_mem_Icc.mpr h12) (right_mem_Icc.mpr h12) h12]
  have hs_strict : StrictMonoOn sFun (Ici 0) := fun τ₁ hτ₁ τ₂ hτ₂ h12 ↦ by
    have hc₀ : 0 < (g ^ 2)⁻¹ := by positivity
    linarith [hs_diff_lower τ₁ τ₂ hτ₁ h12.le, mul_pos hc₀ (sub_pos.mpr h12)]
  have hs_surj : ∀ s ≥ 0, ∃ τ ≥ 0, sFun τ = s := fun s hs ↦ by
    let B : ℝ := g ^ 2 * (s + 1)
    have hB_nonneg : 0 ≤ B := by positivity
    have hsB : s ≤ sFun B := by
      have hlow := hs_diff_lower 0 B le_rfl hB_nonneg
      rw [hs0, sub_zero, sub_zero] at hlow
      have heq : (g ^ 2)⁻¹ * B = s + 1 := by dsimp only [B]; field_simp [hg.ne']
      linarith
    obtain ⟨τ, hτ_icc, hτ_eq⟩ := intermediate_value_Icc hB_nonneg
      (fun u hu ↦ (hs_deriv u hu.1).continuousWithinAt.mono fun _ hw ↦ hw.1)
      ⟨by rw [hs0]; exact hs, hsB⟩
    exact ⟨τ, hτ_icc.1, hτ_eq⟩
  let t : ℝ → ℝ := fun s ↦ if s ∈ Ici 0 then Function.invFunOn sFun (Ici 0) s else 0
  have ht_spec : ∀ s ≥ 0, 0 ≤ t s ∧ sFun (t s) = s := fun s hs ↦ by
    obtain ⟨τ, hτ0, rfl⟩ := hs_surj s hs
    have ht_val : t (sFun τ) = Function.invFunOn sFun (Ici 0) (sFun τ) := by
      dsimp only [t]; rw [ite_eq_left (hs0 ▸ hs_strict.monotoneOn le_rfl hτ0 hτ0)]
    rw [ht_val]
    exact ⟨Function.invFunOn_mem (f := sFun) (s := Ici 0) ⟨τ, hτ0, rfl⟩,
      Function.invFunOn_eq (f := sFun) (s := Ici 0) ⟨τ, hτ0, rfl⟩⟩
  have ht0 : t 0 = 0 := by
    have h0 := ht_spec 0 le_rfl
    exact hs_strict.injOn h0.1 le_rfl (h0.2.trans hs0.symm)
  have ht_mono : StrictMonoOn t (Ici 0) := fun s₁ hs₁ s₂ hs₂ h12 ↦ by
    have h1 := ht_spec s₁ hs₁; have h2 := ht_spec s₂ hs₂
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · linarith [h2.2.symm.trans (congrArg sFun heq |>.trans h1.2)]
    · linarith [h2.2 ▸ h1.2 ▸ hs_strict h2.1 h1.1 hlt]
  have ht_lim : Tendsto t atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    refine ⟨max (sFun (max M 0)) 0, fun s hs ↦ ?_⟩
    have hspec := ht_spec s ((le_max_right _ _).trans hs)
    have hsM : sFun (max M 0) ≤ sFun (t s) := by
      rw [hspec.2]; exact (le_max_left _ _).trans hs
    by_contra hlt; push Not at hlt
    linarith [hs_strict hspec.1 (le_max_right M 0) (lt_of_lt_of_le hlt (le_max_left M 0))]
  have ht_lip : LipschitzOnWith ((g ^ 2).toNNReal) t (Ici 0) := by
    refine LipschitzOnWith.of_dist_le_mul fun s₁ hs₁ s₂ hs₂ ↦ ?_
    wlog h12 : s₁ ≤ s₂ generalizing s₁ s₂
    · rw [dist_comm, dist_comm s₁]; exact this s₂ hs₂ s₁ hs₁ (le_of_not_ge h12)
    have ht12 := ht_mono.monotoneOn hs₁ hs₂ h12
    have h1 := ht_spec s₁ hs₁; have h2 := ht_spec s₂ hs₂
    have hlow := hs_diff_lower (t s₁) (t s₂) h1.1 ht12
    rw [h1.2, h2.2] at hlow
    rw [Real.dist_eq, Real.dist_eq, abs_sub_comm (t s₁), abs_sub_comm s₁,
      abs_of_nonneg (sub_nonneg.mpr ht12), abs_of_nonneg (sub_nonneg.mpr h12),
      Real.coe_toNNReal _ (sq_nonneg g)]
    have hg2 : 0 < g ^ 2 := sq_pos_of_pos hg
    calc t s₂ - t s₁ = g ^ 2 * ((g ^ 2)⁻¹ * (t s₂ - t s₁)) := by field_simp [hg2.ne']
      _ ≤ g ^ 2 * (s₂ - s₁) := mul_le_mul_of_nonneg_left hlow hg2.le
  have ht_deriv : ∀ s ≥ 0, HasDerivWithinAt t (φ (t s) ^ 2) (Ici 0) s := fun s hs ↦ by
    have hspec := ht_spec s hs
    have hφ_pos : 0 < φ (t s) := hgr_pos.trans_le (hφ_bounds (t s) hspec.1).1
    have hinv_ne : invSq (t s) ≠ 0 := by dsimp only [invSq]; positivity
    have ht_lim_within : Tendsto t (𝓝[Ici 0 \ {s}] s) (𝓝[Ici 0 \ {t s}] (t s)) := by
      rw [tendsto_nhdsWithin_iff]
      exact ⟨(ht_lip.continuousOn s hs).tendsto.mono_left (nhdsWithin_mono _ sdiff_subset),
        eventually_nhdsWithin_of_forall fun y hy ↦
          ⟨(ht_spec y hy.1).1, fun heq ↦ hy.2 (ht_mono.injOn hy.1 hs heq)⟩⟩
    have hrecip :=
      ((hasDerivWithinAt_iff_tendsto_slope.mp (hs_deriv (t s) hspec.1)).comp
        ht_lim_within).inv₀ hinv_ne
    rw [hasDerivWithinAt_iff_tendsto_slope]
    have hinv_val : (invSq (t s))⁻¹ = φ (t s) ^ 2 := by simp [invSq]
    rw [← hinv_val]
    refine hrecip.congr' (eventually_nhdsWithin_of_forall fun y hy ↦ ?_)
    simp only [Function.comp_def, slope_def_field]
    rw [(ht_spec y hy.1).2, hspec.2]
    have hys : y - s ≠ 0 := sub_ne_zero.mpr hy.2
    have htys : t y - t s ≠ 0 := sub_ne_zero.mpr fun heq ↦ hy.2 (ht_mono.injOn hy.1 hs heq)
    field_simp [hys, htys]
  have hdes : ∀ S_len > 0, IsDesingSolution m c k b g ε₀ S V S_len (φ ∘ t) (ψ ∘ t) :=
    fun S_len hS_len ↦
      isDesingSolution_comp_of_isGapSolution
        (globPhase hsol (T := t S_len + 1)
          (by linarith [(ht_spec S_len hS_len.le).1])).isGapSolution
        hS_len ht0 fun s hs ↦
          ⟨⟨(ht_spec s hs.1).1, by linarith [ht_mono hs.1 hS_len.le hs.2]⟩, ht_deriv s hs.1⟩
  have ht_asymp : Tendsto (fun s ↦ t s / s) atTop (𝓝 (φStar ^ 2)) := by
    have hd_ev : ∀ᶠ s in atTop, HasDerivAt t (φ (t s) ^ 2) s :=
      eventually_gt_atTop 0 |>.mono fun s hs ↦ (ht_deriv s hs.le).hasDerivAt (Ici_mem_nhds hs)
    have hlim_deriv : Tendsto (fun s ↦ φ (t s) ^ 2) atTop (𝓝 (φStar ^ 2)) := by
      simpa [φ] using (((tendsto_const_nhds (x := g)).sub hx_lim).comp ht_lim).pow 2
    exact (TauCeti.tendsto_inv_smul_atTop_of_tendsto_deriv hd_ev hlim_deriv).congr fun s ↦ by
      simp [smul_eq_mul, div_eq_inv_mul]
  exact ⟨t, ht0, ht_mono, ht_lim, ht_deriv, hdes, ht_asymp⟩

/-- Desingularized `s`-time asymptotic rate `φ_s(s) - φ* ~ c / (H(φ*) * s)` deduced from
physical `t`-time equivalence `g - φ* - x(t) ~ c * (φ*)² / (H(φ*) * t)` and `t(s) / s → (φ*)²`. -/
theorem isEquivalent_desing_crit_of_tendsto {g φStar c H : ℝ} {x t : ℝ → ℝ}
    (hφ_ne : φStar ≠ 0) (hH_ne : H ≠ 0) (hc_ne : c ≠ 0)
    (ht_lim : Tendsto t atTop atTop)
    (ht_div : Tendsto (fun s ↦ t s / s) atTop (𝓝 (φStar ^ 2)))
    (hx_eqv : (fun τ ↦ g - φStar - x τ) ~[atTop] fun τ ↦ c * φStar ^ 2 / (H * τ)) :
    (fun s ↦ (g - x (t s)) - φStar) ~[atTop] fun s ↦ c / (H * s) := by
  have h1 : (fun s ↦ (g - x (t s)) - φStar) ~[atTop] fun s ↦ c * φStar ^ 2 / (H * t s) :=
    (hx_eqv.comp_tendsto ht_lim).congr_left
      (Eventually.of_forall fun s ↦ by dsimp only [Function.comp_def]; ring)
  have h2 : (fun s ↦ c * φStar ^ 2 / (H * t s)) ~[atTop] fun s ↦ c / (H * s) := by
    refine Asymptotics.isEquivalent_of_tendsto_one ?_
    have hlim1 : Tendsto (fun s ↦ φStar ^ 2 / (t s / s)) atTop (𝓝 1) := by
      have := (tendsto_const_nhds (x := φStar ^ 2)).div ht_div (pow_ne_zero 2 hφ_ne)
      rwa [div_self (pow_ne_zero 2 hφ_ne)] at this
    refine hlim1.congr' ?_
    filter_upwards [eventually_ne_atTop 0, ht_lim.eventually_ne_atTop 0] with s hs hts
    simp only [Pi.div_apply]
    field_simp [hH_ne, hc_ne, hs, hts]
  exact h1.trans h2

/-! ### 4. Specializations for linear (`b = 0`), hard (`b > 0`), and soft (`b = -β < 0`) springs -/

/-- Linear-spring (`b = 0`) critical `O(t⁻¹)` rate (`φ* = 2g/3`, `x* = g/3`): unconditional for
any global monotone solution converging to `g/3`. -/
theorem linear_crit_isBigO {m c k g ε₀ S V : ℝ}
    (hm : 0 < m) (hc : 0 < c) (hk : 0 < k) (hg : 0 < g)
    (hε₀ : 0 < ε₀) (hS : 0 < S) (hV : 0 < V)
    (hF : pullbackPolyF 0 k g ε₀ S V (2 * g / 3) = 0)
    {x : ℝ → ℝ} (hsol : IsGlobalMemsSolution m c k 0 g ε₀ S V x)
    (hx_le : ∀ᶠ t in atTop, x t ≤ g / 3)
    (hv_nonneg : ∀ᶠ t in atTop, 0 ≤ deriv x t)
    (hx_lim : Tendsto x atTop (𝓝 (g / 3))) :
    (fun t ↦ x t - g / 3) =O[atTop] (fun t ↦ t⁻¹) ∧ Tendsto (deriv x) atTop (𝓝 0) := by
  have hG : pullbackPolyG 0 k g (2 * g / 3) = 0 := by rw [pullbackPolyG_two_thirds]; ring
  have hH : 0 < pullbackPolyH 0 k g (2 * g / 3) := by
    rw [pullbackPolyH_linear_crit]; exact mul_pos hk hg
  have huniq := (linearEquil_unique_root hk hg hF).2.2
  have hgx : g - 2 * g / 3 = g / 3 := by ring
  rw [← hgx] at hx_le hx_lim ⊢
  exact isBigO_sub_inv_of_tendsto_crit hm hc hg hε₀ hS hV ⟨by linarith, by linarith⟩
    hF hG hH (fun φ hφ h0 ↦ (huniq φ hφ).mp h0) hsol hx_le hv_nonneg hx_lim

/-- Linear-spring (`b = 0`) exact center-equation equivalence inside a sub-separatrix wedge
`deriv x t ≤ θ (c/m)(g/3 - x t)` (`θ < 1`): `g/3 - x(t) ~ (4 c g) / (9 k t)`. -/
theorem linear_crit_isEquivalent {m c k g ε₀ S V θ : ℝ}
    (hm : 0 < m) (hc : 0 < c) (hk : 0 < k) (hg : 0 < g)
    (hε₀ : 0 < ε₀) (hS : 0 < S) (hV : 0 < V)
    (hF : pullbackPolyF 0 k g ε₀ S V (2 * g / 3) = 0)
    {x : ℝ → ℝ} (hsol : IsGlobalMemsSolution m c k 0 g ε₀ S V x)
    (hx_le : ∀ᶠ t in atTop, x t ≤ g / 3)
    (hv_nonneg : ∀ᶠ t in atTop, 0 ≤ deriv x t)
    (hx_lim : Tendsto x atTop (𝓝 (g / 3)))
    (hθ : θ < 1)
    (hwedge : ∀ᶠ t in atTop, deriv x t ≤ θ * (c / m) * (g / 3 - x t)) :
    ((fun t ↦ g / 3 - x t) ~[atTop] fun t ↦ 4 * c * g / (9 * k * t)) ∧
      ((deriv x) =O[atTop] fun t ↦ (t ^ 2)⁻¹) := by
  have hG : pullbackPolyG 0 k g (2 * g / 3) = 0 := by rw [pullbackPolyG_two_thirds]; ring
  have hH : 0 < pullbackPolyH 0 k g (2 * g / 3) := by
    rw [pullbackPolyH_linear_crit]; exact mul_pos hk hg
  have huniq := (linearEquil_unique_root hk hg hF).2.2
  have hgx : g - 2 * g / 3 = g / 3 := by ring
  rw [← hgx] at hx_le hx_lim hwedge ⊢
  obtain ⟨_, _, heqv, hdv⟩ := isCenterEquationSolution_of_crit_wedge hm hc hg hε₀ hS hV
    ⟨by linarith, by linarith⟩ hF hG hH (fun φ hφ h0 ↦ (huniq φ hφ).mp h0) hsol
    hx_le hv_nonneg hx_lim hθ hwedge
  refine ⟨heqv.congr_right ?_, hdv⟩
  filter_upwards with t
  rw [pullbackPolyH_linear_crit]; field_simp [hk.ne', hg.ne']; ring

/-- Hard-spring (`b > 0`) critical `O(t⁻¹)` rate at `φ* = hardCriticalPhi b k g`. -/
theorem hard_crit_isBigO {m c k b g ε₀ S V : ℝ}
    (hm : 0 < m) (hc : 0 < c) (hb : 0 < b) (hk : 0 < k) (hg : 0 < g)
    (hε₀ : 0 < ε₀) (hS : 0 < S) (hV : 0 < V)
    (hF : pullbackPolyF b k g ε₀ S V (hardCriticalPhi b k g) = 0)
    {x : ℝ → ℝ} (hsol : IsGlobalMemsSolution m c k b g ε₀ S V x)
    (hx_le : ∀ᶠ t in atTop, x t ≤ g - hardCriticalPhi b k g)
    (hv_nonneg : ∀ᶠ t in atTop, 0 ≤ deriv x t)
    (hx_lim : Tendsto x atTop (𝓝 (g - hardCriticalPhi b k g))) :
    (fun t ↦ x t - (g - hardCriticalPhi b k g)) =O[atTop] (fun t ↦ t⁻¹) ∧
      Tendsto (deriv x) atTop (𝓝 0) :=
  isBigO_sub_inv_of_tendsto_crit hm hc hg hε₀ hS hV (hardCriticalPhi_mem_Ioo hb hk hg) hF
    (pullbackPolyG_hardCriticalPhi hb hk hg) (pullbackPolyH_hardCriticalPhi_pos hb hk hg)
    (fun φ hφ h0 ↦ ((hardEquil_unique_root hb hk hg hF).2 φ hφ).mp h0)
    hsol hx_le hv_nonneg hx_lim

/-- Hard-spring (`b > 0`) exact center-equation equivalence inside a sub-separatrix wedge. -/
theorem hard_crit_isEquivalent {m c k b g ε₀ S V θ : ℝ}
    (hm : 0 < m) (hc : 0 < c) (hb : 0 < b) (hk : 0 < k) (hg : 0 < g)
    (hε₀ : 0 < ε₀) (hS : 0 < S) (hV : 0 < V)
    (hF : pullbackPolyF b k g ε₀ S V (hardCriticalPhi b k g) = 0)
    {x : ℝ → ℝ} (hsol : IsGlobalMemsSolution m c k b g ε₀ S V x)
    (hx_le : ∀ᶠ t in atTop, x t ≤ g - hardCriticalPhi b k g)
    (hv_nonneg : ∀ᶠ t in atTop, 0 ≤ deriv x t)
    (hx_lim : Tendsto x atTop (𝓝 (g - hardCriticalPhi b k g)))
    (hθ : θ < 1)
    (hwedge : ∀ᶠ t in atTop, deriv x t ≤ θ * (c / m) * (g - hardCriticalPhi b k g - x t)) :
    ((fun t ↦ g - hardCriticalPhi b k g - x t) ~[atTop]
        fun t ↦ c * hardCriticalPhi b k g ^ 2 / (pullbackPolyH b k g (hardCriticalPhi b k g) * t)) ∧
      ((deriv x) =O[atTop] fun t ↦ (t ^ 2)⁻¹) := by
  obtain ⟨_, _, heqv, hdv⟩ := isCenterEquationSolution_of_crit_wedge hm hc hg hε₀ hS hV
    (hardCriticalPhi_mem_Ioo hb hk hg) hF (pullbackPolyG_hardCriticalPhi hb hk hg)
    (pullbackPolyH_hardCriticalPhi_pos hb hk hg)
    (fun φ hφ h0 ↦ ((hardEquil_unique_root hb hk hg hF).2 φ hφ).mp h0)
    hsol hx_le hv_nonneg hx_lim hθ hwedge
  exact ⟨heqv, hdv⟩

/-- Soft-spring (`b = -β < 0`) critical `O(t⁻¹)` rate at `φ_* = softCriticalPhi β k g`. -/
theorem soft_crit_isBigO {m c k β g ε₀ S V : ℝ}
    (hm : 0 < m) (hc : 0 < c) (hβ : 0 < β) (hk : 0 < k) (hg : 0 < g)
    (hε₀ : 0 < ε₀) (hS : 0 < S) (hV : 0 < V)
    (hF : pullbackPolyF (-β) k g ε₀ S V (softCriticalPhi β k g) = 0)
    {x : ℝ → ℝ} (hsol : IsGlobalMemsSolution m c k (-β) g ε₀ S V x)
    (hx_le : ∀ᶠ t in atTop, x t ≤ g - softCriticalPhi β k g)
    (hv_nonneg : ∀ᶠ t in atTop, 0 ≤ deriv x t)
    (hx_lim : Tendsto x atTop (𝓝 (g - softCriticalPhi β k g))) :
    (fun t ↦ x t - (g - softCriticalPhi β k g)) =O[atTop] (fun t ↦ t⁻¹) ∧
      Tendsto (deriv x) atTop (𝓝 0) := by
  have hmem := softCriticalPhi_mem_Ioo hβ hk hg
  exact isBigO_sub_inv_of_tendsto_crit hm hc hg hε₀ hS hV ⟨by linarith [hmem.1], hmem.2⟩ hF
    (pullbackPolyG_softCriticalPhi hβ hk hg) (pullbackPolyH_softCriticalPhi_pos hβ hk hg)
    (fun φ hφ h0 ↦ ((softEquil_unique_root hβ hk hg hε₀ hS hV hF).2 φ hφ).mp h0)
    hsol hx_le hv_nonneg hx_lim

/-- Soft-spring (`b = -β < 0`) exact center-equation equivalence inside a sub-separatrix wedge. -/
theorem soft_crit_isEquivalent {m c k β g ε₀ S V θ : ℝ}
    (hm : 0 < m) (hc : 0 < c) (hβ : 0 < β) (hk : 0 < k) (hg : 0 < g)
    (hε₀ : 0 < ε₀) (hS : 0 < S) (hV : 0 < V)
    (hF : pullbackPolyF (-β) k g ε₀ S V (softCriticalPhi β k g) = 0)
    {x : ℝ → ℝ} (hsol : IsGlobalMemsSolution m c k (-β) g ε₀ S V x)
    (hx_le : ∀ᶠ t in atTop, x t ≤ g - softCriticalPhi β k g)
    (hv_nonneg : ∀ᶠ t in atTop, 0 ≤ deriv x t)
    (hx_lim : Tendsto x atTop (𝓝 (g - softCriticalPhi β k g)))
    (hθ : θ < 1)
    (hwedge : ∀ᶠ t in atTop, deriv x t ≤ θ * (c / m) * (g - softCriticalPhi β k g - x t)) :
    ((fun t ↦ g - softCriticalPhi β k g - x t) ~[atTop]
        fun t ↦ c * softCriticalPhi β k g ^ 2 /
          (pullbackPolyH (-β) k g (softCriticalPhi β k g) * t)) ∧
      ((deriv x) =O[atTop] fun t ↦ (t ^ 2)⁻¹) := by
  have hmem := softCriticalPhi_mem_Ioo hβ hk hg
  obtain ⟨_, _, heqv, hdv⟩ := isCenterEquationSolution_of_crit_wedge hm hc hg hε₀ hS hV
    ⟨by linarith [hmem.1], hmem.2⟩ hF (pullbackPolyG_softCriticalPhi hβ hk hg)
    (pullbackPolyH_softCriticalPhi_pos hβ hk hg)
    (fun φ hφ h0 ↦ ((softEquil_unique_root hβ hk hg hε₀ hS hV hF).2 φ hφ).mp h0)
    hsol hx_le hv_nonneg hx_lim hθ hwedge
  exact ⟨heqv, hdv⟩

end Papers.arxiv_2606_06796
