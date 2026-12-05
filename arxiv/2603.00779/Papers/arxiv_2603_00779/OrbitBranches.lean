module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bogna Jaszczak-Dyka, Łukasz Płociniczak,
   "A Unified Model for Blood and Lymph Flow with Coupled Nonsmooth Biochemical Dynamics",
   arXiv:2603.00779, https://arxiv.org/abs/2603.00779. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2603_00779.BiochemicalSystem

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Closed-Form Orbit Branches and Integrating-Factor Potentials

This module formalizes the closed-form subsystem orbit flows `C⁻` and `C⁺`, their exact
differential equations, their removable singularities at `N → 0⁺` and `N → ζ⁻`, and the
separated integrating-factor potentials `Φ₋` and `Φ₊` used to construct the Poincaré return map
in Jaszczak-Dyka and Płociniczak (`arXiv:2603.00779v1`).

## Main declarations

1. **Lower-branch closed-form flow `lowerBranchC`**:
   - `lowerBranchC`, `lowerBranchC_def`, `lowerBranchC_self`, `lowerBranchC_eq_unscaled`,
     `lowerBranchC_pos`, `lowerBranchC_hasDerivAt`, `lowerBranchC_hasDerivAt_fieldMinus`, and
     `tendsto_lowerBranchC_nhdsGT_zero`.
2. **Upper-branch closed-form flow `upperBranchC`**:
   - `upperBranchC`, `upperBranchC_def`, `upperBranchC_self`, `upperBranchC_eq_unscaled`,
     `upperBranchC_hasDerivAt`, `upperBranchC_hasDerivAt_fieldPlus`, and
     `tendsto_upperBranchC_nhdsLT_zeta`.
3. **Separated integrating-factor potentials `lowerPotential` and `upperPotential`**:
   - `lowerPotential`, `lowerPotential_def`, `lowerPotential_self`, `upperPotential`,
     `upperPotential_def`, `upperPotential_self`.
   - Fundamental Theorem of Calculus identities `lowerBranchC_sub_one_eq_of_pos`,
     `lowerBranchC_sub_one_eq`, `lowerBranchC_eq_one_iff`, `lowerBranchC_lt_one_iff`,
     `upperBranchC_sub_one_eq_of_lt`, `upperBranchC_sub_one_eq`, `upperBranchC_eq_one_iff`, and
     `upperBranchC_gt_one_iff`.
   - Regularity, piecewise strict monotonicity/antitonicity, and boundary blow-up:
     `lowerPotential_hasDerivAt`, `continuousOn_lowerPotential`, `strictAntiOn_lowerPotential`,
     `strictMonoOn_lowerPotential`, `tendsto_lowerPotential_nhdsGT_zero`,
     `upperPotential_hasDerivAt`, `continuousOn_upperPotential`, `strictMonoOn_upperPotential`,
     `strictAntiOn_upperPotential`, and `tendsto_upperPotential_nhdsLT_zeta`.

## Source correspondence

- Specification source: `main.tex` (`arXiv:2603.00779v1`),
  Section 3.3 (closed-form subsystem flows `\eqref{eqn:FlowMinus}` and `\eqref{eqn:FlowPlus}`,
  removable singularities at `N → 0⁺` and `N → ζ⁻`, and separated potential analysis).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Interval Topology

namespace Papers.arxiv_2603_00779

/-! ### Private Continuity, Integrability, Derivative, and Limit Helpers -/

section Helpers

private lemma rpow_mul_rpow_neg {x : ℝ} (hx : 0 < x) (a : ℝ) :
    x ^ a * x ^ (-a) = 1 := by
  rw [Real.rpow_neg hx.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos hx a).ne']

private lemma rpow_neg_mul_rpow {x : ℝ} (hx : 0 < x) (a : ℝ) :
    x ^ (-a) * x ^ a = 1 := by
  rw [mul_comm, rpow_mul_rpow_neg hx a]

private lemma exp_neg_mul_exp (a : ℝ) : Real.exp (-a) * Real.exp a = 1 := by
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

private lemma exp_neg_mul_exp_mul (a x : ℝ) :
    Real.exp (-a * x) * Real.exp (a * x) = 1 := by
  rw [← Real.exp_add, show -a * x + a * x = 0 by ring, Real.exp_zero]

private lemma exp_mul_exp_neg_mul (a x : ℝ) :
    Real.exp (a * x) * Real.exp (-a * x) = 1 := by
  rw [mul_comm, exp_neg_mul_exp_mul a x]

private lemma continuous_exp_mul (a : ℝ) :
    Continuous (fun s : ℝ ↦ Real.exp (a * s)) :=
  Real.continuous_exp.comp (continuous_const.mul continuous_id')

private lemma uIcc_subset_Ioi_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Set.uIcc a b ⊆ Set.Ioi 0 :=
  fun _ hs ↦ lt_of_lt_of_le (lt_min ha hb) hs.1

private lemma uIcc_subset_Iio {a b c : ℝ} (ha : a < c) (hb : b < c) :
    Set.uIcc a b ⊆ Set.Iio c :=
  fun _ hs ↦ lt_of_le_of_lt hs.2 (max_lt ha hb)

private lemma hasDerivAt_integral_of_continuousOn {f : ℝ → ℝ} {s : Set ℝ}
    (hs : IsOpen s) (hf : ContinuousOn f s) {a b : ℝ}
    (hab : Set.uIcc a b ⊆ s) (hb : b ∈ s) :
    HasDerivAt (fun x ↦ ∫ t in a..x, f t) (f b) b :=
  intervalIntegral.integral_hasDerivAt_right
    ((hf.mono hab).intervalIntegrable)
    (hf.stronglyMeasurableAtFilter hs b hb)
    (hf.continuousAt (hs.mem_nhds hb))

private lemma continuousOn_lowerKernel (p : BiochemicalParams) :
    ContinuousOn (fun s : ℝ ↦ s ^ (-p.α - 1) * Real.exp (-p.α * s)) (Set.Ioi 0) :=
  (ContinuousOn.rpow_const continuousOn_id fun _ hx ↦ Or.inl (ne_of_gt hx)).mul
    (continuous_exp_mul (-p.α)).continuousOn

private lemma continuousOn_upperKernel (p : BiochemicalParams) :
    ContinuousOn
      (fun s : ℝ ↦ (p.ζ - s) ^ (-p.α * (p.ζ + 1) - 1) * Real.exp (-p.α * s))
      (Set.Iio p.ζ) :=
  ((continuous_const.sub continuous_id').continuousOn.rpow_const
    fun _ hx ↦ Or.inl (sub_pos.mpr hx).ne').mul
    (continuous_exp_mul (-p.α)).continuousOn

private lemma continuousOn_lowerPotentialIntegrand (p : BiochemicalParams) :
    ContinuousOn
      (fun s : ℝ ↦ (p.α * (s + 1) - p.β) * s ^ (-p.α - 1) * Real.exp (-p.α * s))
      (Set.Ioi 0) := by
  have hlin : Continuous (fun s : ℝ ↦ p.α * (s + 1) - p.β) :=
    (continuous_const.mul (continuous_id'.add continuous_const)).sub continuous_const
  have hrpow : ContinuousOn (fun s : ℝ ↦ s ^ (-p.α - 1)) (Set.Ioi 0) :=
    ContinuousOn.rpow_const continuousOn_id fun _ hx ↦ Or.inl (ne_of_gt hx)
  exact (hlin.continuousOn.mul hrpow).mul (continuous_exp_mul (-p.α)).continuousOn

private lemma continuousOn_upperPotentialIntegrand (p : BiochemicalParams) :
    ContinuousOn
      (fun s : ℝ ↦
        (p.β + p.γ - p.α * (s + 1)) * (p.ζ - s) ^ (-p.α * (p.ζ + 1) - 1) * Real.exp (-p.α * s))
      (Set.Iio p.ζ) := by
  have hlin : Continuous (fun s : ℝ ↦ p.β + p.γ - p.α * (s + 1)) :=
    continuous_const.sub (continuous_const.mul (continuous_id'.add continuous_const))
  have hrpow : ContinuousOn (fun s : ℝ ↦ (p.ζ - s) ^ (-p.α * (p.ζ + 1) - 1)) (Set.Iio p.ζ) :=
    (continuous_const.sub continuous_id').continuousOn.rpow_const
      fun _ hx ↦ Or.inl (sub_pos.mpr hx).ne'
  exact (hlin.continuousOn.mul hrpow).mul (continuous_exp_mul (-p.α)).continuousOn

private lemma continuousOn_upperAntiderivIntegrand (a q z : ℝ) :
    ContinuousOn
      (fun s : ℝ ↦ (q - a * (z - s)) * (z - s) ^ (-q - 1) * Real.exp (-a * s))
      (Set.Iio z) := by
  have hlin : Continuous (fun s : ℝ ↦ q - a * (z - s)) :=
    continuous_const.sub (continuous_const.mul (continuous_const.sub continuous_id'))
  have hrpow : ContinuousOn (fun s : ℝ ↦ (z - s) ^ (-q - 1)) (Set.Iio z) :=
    (continuous_const.sub continuous_id').continuousOn.rpow_const
      fun _ hx ↦ Or.inl (sub_pos.mpr hx).ne'
  exact (hlin.continuousOn.mul hrpow).mul (continuous_exp_mul (-a)).continuousOn

private lemma hasDerivAt_neg_rpow_neg_mul_exp (a x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun s : ℝ ↦ -s ^ (-a) * Real.exp (-a * s))
      (a * (x + 1) * x ^ (-a - 1) * Real.exp (-a * x)) x := by
  have hrpow : HasDerivAt (fun s : ℝ ↦ s ^ (-a)) ((-a) * x ^ (-a - 1)) x := by
    simpa using Real.hasDerivAt_rpow_const (Or.inl hx.ne') (p := -a)
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-a * s)) (Real.exp (-a * x) * (-a)) x := by
    simpa using ((hasDerivAt_id x).const_mul (-a)).exp
  refine ((hrpow.neg).mul hexp).congr_deriv ?_
  have hpow : x ^ (-a) = x * x ^ (-a - 1) := by
    conv_lhs => rw [show (-a : ℝ) = 1 + (-a - 1) by ring, Real.rpow_add hx, Real.rpow_one]
  simp only [Pi.neg_apply]
  rw [hpow]
  ring

private lemma hasDerivAt_sub_rpow_neg_mul_exp (a q z x : ℝ) (hx : x < z) :
    HasDerivAt (fun s : ℝ ↦ (z - s) ^ (-q) * Real.exp (-a * s))
      ((q - a * (z - x)) * (z - x) ^ (-q - 1) * Real.exp (-a * x)) x := by
  have hpos : 0 < z - x := sub_pos.mpr hx
  have hsub : HasDerivAt (fun s : ℝ ↦ z - s) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub z
  have hrpow : HasDerivAt (fun s : ℝ ↦ (z - s) ^ (-q))
      ((-q) * (z - x) ^ (-q - 1) * (-1)) x :=
    (Real.hasDerivAt_rpow_const (Or.inl hpos.ne') (p := -q)).comp x hsub
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-a * s)) (Real.exp (-a * x) * (-a)) x := by
    simpa using ((hasDerivAt_id x).const_mul (-a)).exp
  refine (hrpow.mul hexp).congr_deriv ?_
  have hpow : (z - x) ^ (-q) = (z - x) * (z - x) ^ (-q - 1) := by
    conv_lhs => rw [show (-q : ℝ) = 1 + (-q - 1) by ring, Real.rpow_add hpos, Real.rpow_one]
  rw [hpow]
  ring

private lemma tendsto_of_eventually_sandwich {α : Type*} {F : Filter α} {f : α → ℝ} {c : ℝ}
    (h : ∀ ε > 0, ∃ (L U : α → ℝ) (l u : ℝ),
      (∀ᶠ x in F, L x ≤ f x) ∧ (∀ᶠ x in F, f x ≤ U x) ∧
      Tendsto L F (𝓝 l) ∧ Tendsto U F (𝓝 u) ∧
      c - ε / 2 < l ∧ u < c + ε / 2) :
    Tendsto f F (𝓝 c) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨L, U, l, u, hLf, hfU, hL, hU, hcl, huc⟩ := h ε hε
  have hL' := Metric.tendsto_nhds.mp hL (ε / 2) (half_pos hε)
  have hU' := Metric.tendsto_nhds.mp hU (ε / 2) (half_pos hε)
  filter_upwards [hLf, hfU, hL', hU'] with x hxLf hxfU hxL hxU
  rw [Real.dist_eq, abs_lt] at hxL hxU ⊢
  constructor <;> linarith

private lemma tendsto_rpow_nhdsGT_zero' {q : ℝ} (hq : 0 < q) :
    Tendsto (fun u : ℝ ↦ u ^ q) (𝓝[>] 0) (𝓝 0) :=
  (Real.continuousAt_rpow_const 0 q (Or.inr hq.le)).tendsto.mono_left nhdsWithin_le_nhds |>.trans
    (by simp [Real.zero_rpow hq.ne'])

private lemma tendsto_rpow_neg_nhdsGT_zero {q : ℝ} (hq : 0 < q) :
    Tendsto (fun u : ℝ ↦ u ^ (-q)) (𝓝[>] 0) atTop := by
  have hpos : Tendsto (fun u : ℝ ↦ u ^ q) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_rpow_nhdsGT_zero' hq)
      (eventually_mem_nhdsWithin.mono fun _ hu ↦ Real.rpow_pos_of_pos hu q)
  have hinv := tendsto_inv_nhdsGT_zero.comp hpos
  refine hinv.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with u hu
  exact (Real.rpow_neg hu.le q).symm

private lemma tendsto_sub_nhdsLT (c : ℝ) :
    Tendsto (fun x : ℝ ↦ c - x) (𝓝[<] c) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have hc : Continuous (fun x : ℝ ↦ c - x) := continuous_const.sub continuous_id'
    simpa using (hc.tendsto c).mono_left nhdsWithin_le_nhds
  · exact eventually_mem_nhdsWithin.mono fun _ hx ↦ sub_pos.mpr hx

private lemma tendsto_const_add_atTop {α : Type*} {F : Filter α} {f : α → ℝ}
    (c : ℝ) (hf : Tendsto f F atTop) :
    Tendsto (fun x ↦ c + f x) F atTop := by
  rw [tendsto_atTop] at hf ⊢
  intro b
  filter_upwards [hf (b - c)] with x hx
  linarith

private lemma tendsto_const_add_atBot {α : Type*} {F : Filter α} {f : α → ℝ}
    (c : ℝ) (hf : Tendsto f F atBot) :
    Tendsto (fun x ↦ c + f x) F atBot := by
  rw [tendsto_atBot] at hf ⊢
  intro b
  filter_upwards [hf (b - c)] with x hx
  linarith

end Helpers

/-! ### 1. Lower-Branch Closed-Form Flow -/

section LowerBranch

/-- Closed-form trajectory `C⁻(N)` of the sub-threshold subsystem passing through `(N₀, 1)`. -/
noncomputable def lowerBranchC (p : BiochemicalParams) (N₀ N : ℝ) : ℝ :=
  (N / N₀) ^ p.α * Real.exp (p.α * (N - N₀)) *
    (1 - p.β * Real.exp (p.α * N₀) *
      ∫ s in (1 : ℝ)..(N / N₀), s ^ (-p.α - 1) * Real.exp (-p.α * N₀ * s))

theorem lowerBranchC_def (p : BiochemicalParams) (N₀ N : ℝ) :
    lowerBranchC p N₀ N =
      (N / N₀) ^ p.α * Real.exp (p.α * (N - N₀)) *
        (1 - p.β * Real.exp (p.α * N₀) *
          ∫ s in (1 : ℝ)..(N / N₀), s ^ (-p.α - 1) * Real.exp (-p.α * N₀ * s)) := rfl

@[simp]
theorem lowerBranchC_self {p : BiochemicalParams} {N₀ : ℝ} (hN₀ : 0 < N₀) :
    lowerBranchC p N₀ N₀ = 1 := by
  rw [lowerBranchC_def, div_self hN₀.ne', Real.one_rpow, sub_self, mul_zero, Real.exp_zero,
    intervalIntegral.integral_same, mul_zero, sub_zero, mul_one, mul_one]

/-- Unscaled integrating-factor representation of `lowerBranchC p N₀ N` on `(0, ∞)`. -/
theorem lowerBranchC_eq_unscaled {p : BiochemicalParams} {N₀ N : ℝ}
    (hN₀ : 0 < N₀) (hN : 0 < N) :
    lowerBranchC p N₀ N =
      N ^ p.α * Real.exp (p.α * N) *
        (N₀ ^ (-p.α) * Real.exp (-p.α * N₀) -
          p.β * ∫ s in N₀..N, s ^ (-p.α - 1) * Real.exp (-p.α * s)) := by
  have hcomp := intervalIntegral.integral_comp_mul_left
    (fun u : ℝ ↦ (u / N₀) ^ (-p.α - 1) * Real.exp (-p.α * u)) (a := 1) (b := N / N₀) hN₀.ne'
  rw [mul_one, mul_div_cancel₀ N hN₀.ne', smul_eq_mul] at hcomp
  have hint1 :
      (∫ s in (1 : ℝ)..(N / N₀), s ^ (-p.α - 1) * Real.exp (-p.α * N₀ * s)) =
      N₀⁻¹ * ∫ u in N₀..N, (u / N₀) ^ (-p.α - 1) * Real.exp (-p.α * u) := by
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [mul_div_cancel_left₀ s hN₀.ne', mul_assoc]
  have hint2 :
      (∫ u in N₀..N, (u / N₀) ^ (-p.α - 1) * Real.exp (-p.α * u)) =
      (N₀ ^ (-p.α - 1))⁻¹ * ∫ u in N₀..N, u ^ (-p.α - 1) * Real.exp (-p.α * u) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    have hu_pos : 0 < u := uIcc_subset_Ioi_zero hN₀ hN hu
    rw [Real.div_rpow hu_pos.le hN₀.le]
    ring
  have hpowN₀ : N₀⁻¹ * (N₀ ^ (-p.α - 1))⁻¹ = N₀ ^ p.α := by
    rw [show (-p.α - 1 : ℝ) = -1 + (-p.α) by ring, Real.rpow_add hN₀, Real.rpow_neg_one,
      Real.rpow_neg hN₀.le, mul_inv, ← mul_assoc, inv_inv, inv_mul_cancel₀ hN₀.ne', one_mul,
      inv_inv]
  rw [lowerBranchC_def, hint1, hint2, ← mul_assoc N₀⁻¹, hpowN₀,
    Real.div_rpow hN.le hN₀.le, show p.α * (N - N₀) = p.α * N - p.α * N₀ by ring, Real.exp_sub,
    div_eq_mul_inv, div_eq_mul_inv, ← Real.rpow_neg hN₀.le, ← Real.exp_neg]
  calc
    N ^ p.α * N₀ ^ (-p.α) * (Real.exp (p.α * N) * Real.exp (-(p.α * N₀))) *
        (1 - p.β * Real.exp (p.α * N₀) *
          (N₀ ^ p.α * ∫ u in N₀..N, u ^ (-p.α - 1) * Real.exp (-p.α * u)))
      = N ^ p.α * Real.exp (p.α * N) * (N₀ ^ (-p.α) * Real.exp (-(p.α * N₀))) -
        p.β * (N ^ p.α * Real.exp (p.α * N)) * (N₀ ^ (-p.α) * N₀ ^ p.α) *
          (Real.exp (-(p.α * N₀)) * Real.exp (p.α * N₀)) *
          ∫ u in N₀..N, u ^ (-p.α - 1) * Real.exp (-p.α * u) := by ring
    _ = N ^ p.α * Real.exp (p.α * N) * (N₀ ^ (-p.α) * Real.exp (-(p.α * N₀))) -
        p.β * (N ^ p.α * Real.exp (p.α * N)) * 1 * 1 *
          ∫ u in N₀..N, u ^ (-p.α - 1) * Real.exp (-p.α * u) := by
          rw [rpow_neg_mul_rpow hN₀ p.α, exp_neg_mul_exp (p.α * N₀)]
    _ = N ^ p.α * Real.exp (p.α * N) *
          (N₀ ^ (-p.α) * Real.exp (-p.α * N₀) -
            p.β * ∫ s in N₀..N, s ^ (-p.α - 1) * Real.exp (-p.α * s)) := by
          rw [neg_mul]; ring

/-- Strict positivity of `lowerBranchC p N₀ N` for `0 < N ≤ N₀`. -/
theorem lowerBranchC_pos {p : BiochemicalParams} {N₀ N : ℝ}
    (hN₀ : 0 < N₀) (hN : 0 < N) (hNN₀ : N ≤ N₀) :
    0 < lowerBranchC p N₀ N := by
  rw [lowerBranchC_eq_unscaled hN₀ hN, intervalIntegral.integral_symm N N₀]
  have hpref : 0 < N ^ p.α * Real.exp (p.α * N) :=
    mul_pos (Real.rpow_pos_of_pos hN p.α) (Real.exp_pos _)
  have hbase : 0 < N₀ ^ (-p.α) * Real.exp (-p.α * N₀) :=
    mul_pos (Real.rpow_pos_of_pos hN₀ (-p.α)) (Real.exp_pos _)
  have hint : 0 ≤ ∫ s in N..N₀, s ^ (-p.α - 1) * Real.exp (-p.α * s) :=
    intervalIntegral.integral_nonneg hNN₀ fun s hs ↦
      mul_nonneg (Real.rpow_nonneg (hN.trans_le hs.1).le _) (Real.exp_pos _).le
  have hinner : 0 < N₀ ^ (-p.α) * Real.exp (-p.α * N₀) -
      p.β * -∫ s in N..N₀, s ^ (-p.α - 1) * Real.exp (-p.α * s) := by
    have hmul : 0 ≤ p.β * ∫ s in N..N₀, s ^ (-p.α - 1) * Real.exp (-p.α * s) :=
      mul_nonneg p.β_pos.le hint
    linarith
  exact mul_pos hpref hinner

/-- `lowerBranchC p N₀` satisfies the sub-threshold orbit ODE on `(0, ∞)`. -/
theorem lowerBranchC_hasDerivAt {p : BiochemicalParams} {N₀ N : ℝ}
    (hN₀ : 0 < N₀) (hN : 0 < N) :
    HasDerivAt (lowerBranchC p N₀)
      ((-p.α * (N + 1) * lowerBranchC p N₀ N + p.β) / (-N)) N := by
  let g : ℝ → ℝ := fun x ↦ x ^ p.α * Real.exp (p.α * x) *
    (N₀ ^ (-p.α) * Real.exp (-p.α * N₀) -
      p.β * ∫ s in N₀..x, s ^ (-p.α - 1) * Real.exp (-p.α * s))
  have hev : lowerBranchC p N₀ =ᶠ[𝓝 N] g :=
    eventually_of_mem (isOpen_Ioi.mem_nhds hN) fun _ hx ↦ lowerBranchC_eq_unscaled hN₀ hx
  have hrpow : HasDerivAt (fun x : ℝ ↦ x ^ p.α) (p.α * N ^ (p.α - 1)) N := by
    simpa using Real.hasDerivAt_rpow_const (Or.inl hN.ne') (p := p.α)
  have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (p.α * x)) (Real.exp (p.α * N) * p.α) N := by
    simpa using ((hasDerivAt_id N).const_mul p.α).exp
  have hint : HasDerivAt (fun x : ℝ ↦ ∫ s in N₀..x, s ^ (-p.α - 1) * Real.exp (-p.α * s))
      (N ^ (-p.α - 1) * Real.exp (-p.α * N)) N :=
    hasDerivAt_integral_of_continuousOn isOpen_Ioi (continuousOn_lowerKernel p)
      (uIcc_subset_Ioi_zero hN₀ hN) hN
  have hB : HasDerivAt
      (fun x : ℝ ↦ N₀ ^ (-p.α) * Real.exp (-p.α * N₀) -
        p.β * ∫ s in N₀..x, s ^ (-p.α - 1) * Real.exp (-p.α * s))
      (-p.β * (N ^ (-p.α - 1) * Real.exp (-p.α * N))) N := by
    simpa using (hint.const_mul p.β).const_sub (N₀ ^ (-p.α) * Real.exp (-p.α * N₀))
  have hg : HasDerivAt g
      ((p.α * N ^ (p.α - 1) * Real.exp (p.α * N) + N ^ p.α * (Real.exp (p.α * N) * p.α)) *
          (N₀ ^ (-p.α) * Real.exp (-p.α * N₀) -
            p.β * ∫ s in N₀..N, s ^ (-p.α - 1) * Real.exp (-p.α * s)) +
        N ^ p.α * Real.exp (p.α * N) * (-p.β * (N ^ (-p.α - 1) * Real.exp (-p.α * N)))) N :=
    (hrpow.mul hexp).mul hB
  refine (hg.congr_of_eventuallyEq hev).congr_deriv ?_
  have hpow1 : N ^ (p.α - 1) = N ^ p.α / N := by
    rw [show p.α - 1 = p.α + (-1) by ring, Real.rpow_add hN, Real.rpow_neg_one, div_eq_mul_inv]
  have hpow2 : N ^ p.α * N ^ (-p.α - 1) = N⁻¹ := by
    rw [show (-p.α - 1 : ℝ) = -p.α + (-1) by ring, Real.rpow_add hN, ← mul_assoc,
      rpow_mul_rpow_neg hN p.α, one_mul, Real.rpow_neg_one]
  have hexp_cancel : Real.exp (p.α * N) * Real.exp (-p.α * N) = 1 :=
    exp_mul_exp_neg_mul p.α N
  have hval : g N = lowerBranchC p N₀ N := (lowerBranchC_eq_unscaled hN₀ hN).symm
  have hNne : N ≠ 0 := hN.ne'
  rw [← hval]
  dsimp only [g]
  rw [hpow1]
  have hterm2 :
      N ^ p.α * Real.exp (p.α * N) * (-p.β * (N ^ (-p.α - 1) * Real.exp (-p.α * N))) =
      -p.β * N⁻¹ := by
    calc
      N ^ p.α * Real.exp (p.α * N) * (-p.β * (N ^ (-p.α - 1) * Real.exp (-p.α * N)))
        = -p.β * (N ^ p.α * N ^ (-p.α - 1)) * (Real.exp (p.α * N) * Real.exp (-p.α * N)) := by
            ring
      _ = -p.β * N⁻¹ * 1 := by rw [hpow2, hexp_cancel]
      _ = -p.β * N⁻¹ := by ring
  rw [hterm2]
  field_simp [hNne]
  ring

/-- `lowerBranchC p N₀` satisfies `dC/dN = (fieldMinus p (N, C)).2 / (fieldMinus p (N, C)).1` on
`(0, ∞)`. -/
theorem lowerBranchC_hasDerivAt_fieldMinus {p : BiochemicalParams} {N₀ N : ℝ}
    (hN₀ : 0 < N₀) (hN : 0 < N) :
    HasDerivAt (lowerBranchC p N₀)
      ((fieldMinus p (N, lowerBranchC p N₀ N)).2 /
        (fieldMinus p (N, lowerBranchC p N₀ N)).1) N := by
  simpa [fieldMinus_apply] using lowerBranchC_hasDerivAt hN₀ hN

private lemma lowerBranchC_sandwich {p : BiochemicalParams} {N₀ δ N : ℝ}
    (hδ0 : 0 < δ) (hδN₀ : δ < N₀) (hN : 0 < N) (hNδ : N < δ) :
    let K : ℝ := N₀ ^ (-p.α) * Real.exp (-p.α * N₀) +
      p.β * ∫ s in δ..N₀, s ^ (-p.α - 1) * Real.exp (-p.α * s);
    let M : ℝ := (p.β / p.α) * Real.exp (p.α * N) * (1 - N ^ p.α * δ ^ (-p.α));
    N ^ p.α * Real.exp (p.α * N) * K + Real.exp (-p.α * δ) * M ≤ lowerBranchC p N₀ N ∧
    lowerBranchC p N₀ N ≤ N ^ p.α * Real.exp (p.α * N) * K + M := by
  intro K M
  have hN₀ : 0 < N₀ := hδ0.trans hδN₀
  rw [lowerBranchC_eq_unscaled hN₀ hN, intervalIntegral.integral_symm N N₀]
  have hsplit : (∫ s in N..N₀, s ^ (-p.α - 1) * Real.exp (-p.α * s)) =
      (∫ s in N..δ, s ^ (-p.α - 1) * Real.exp (-p.α * s)) +
      (∫ s in δ..N₀, s ^ (-p.α - 1) * Real.exp (-p.α * s)) :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((continuousOn_lowerKernel p).mono (uIcc_subset_Ioi_zero hN hδ0)).intervalIntegrable
      ((continuousOn_lowerKernel p).mono
        (uIcc_subset_Ioi_zero hδ0 hN₀)).intervalIntegrable).symm
  have hrpow_int : (∫ s in N..δ, s ^ (-p.α - 1)) = (N ^ (-p.α) - δ ^ (-p.α)) / p.α := by
    have hne : (-p.α - 1 : ℝ) ≠ -1 := by linarith [p.α_pos]
    rw [integral_rpow (Or.inr ⟨hne, fun h0 ↦ (uIcc_subset_Ioi_zero hN hδ0 h0).ne' rfl⟩)]
    ring_nf
  have hrpow_ii : IntervalIntegrable (fun s : ℝ ↦ s ^ (-p.α - 1)) volume N δ :=
    ((ContinuousOn.rpow_const continuousOn_id fun _ hx ↦ Or.inl (ne_of_gt hx)).mono
      (uIcc_subset_Ioi_zero hN hδ0)).intervalIntegrable
  have hker_ii : IntervalIntegrable
      (fun s : ℝ ↦ s ^ (-p.α - 1) * Real.exp (-p.α * s)) volume N δ :=
    ((continuousOn_lowerKernel p).mono (uIcc_subset_Ioi_zero hN hδ0)).intervalIntegrable
  have hlow : Real.exp (-p.α * δ) * ((N ^ (-p.α) - δ ^ (-p.α)) / p.α) ≤
      ∫ s in N..δ, s ^ (-p.α - 1) * Real.exp (-p.α * s) := by
    rw [← hrpow_int, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hNδ.le (hrpow_ii.const_mul _) hker_ii fun s hs ↦ ?_
    rw [mul_comm (Real.exp (-p.α * δ))]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith [p.α_pos, hs.2]))
      (Real.rpow_nonneg (hN.trans_le hs.1).le _)
  have hhigh : (∫ s in N..δ, s ^ (-p.α - 1) * Real.exp (-p.α * s)) ≤
      (N ^ (-p.α) - δ ^ (-p.α)) / p.α := by
    rw [← hrpow_int]
    refine intervalIntegral.integral_mono_on hNδ.le hker_ii hrpow_ii fun s hs ↦ ?_
    have hs0 : 0 ≤ s := (hN.trans_le hs.1).le
    have hexp1 : Real.exp (-p.α * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [p.α_pos, hs0])
    simpa using mul_le_mul_of_nonneg_left hexp1 (Real.rpow_nonneg hs0 _)
  have hM : p.β * (N ^ p.α * Real.exp (p.α * N)) * ((N ^ (-p.α) - δ ^ (-p.α)) / p.α) = M := by
    dsimp only [M]
    have hα : p.α ≠ 0 := p.α_ne_zero
    calc
      p.β * (N ^ p.α * Real.exp (p.α * N)) * ((N ^ (-p.α) - δ ^ (-p.α)) / p.α)
        = (p.β / p.α) * Real.exp (p.α * N) * (N ^ p.α * N ^ (-p.α) - N ^ p.α * δ ^ (-p.α)) := by
            field_simp [hα]
      _ = (p.β / p.α) * Real.exp (p.α * N) * (1 - N ^ p.α * δ ^ (-p.α)) := by
            rw [rpow_mul_rpow_neg hN p.α]
  have hpref : 0 ≤ p.β * (N ^ p.α * Real.exp (p.α * N)) :=
    mul_nonneg p.β_pos.le (mul_nonneg (Real.rpow_pos_of_pos hN p.α).le (Real.exp_pos _).le)
  have hmul_low := mul_le_mul_of_nonneg_left hlow hpref
  have hmul_high := mul_le_mul_of_nonneg_left hhigh hpref
  rw [hsplit]
  constructor
  · calc
      N ^ p.α * Real.exp (p.α * N) * K + Real.exp (-p.α * δ) * M
        = N ^ p.α * Real.exp (p.α * N) * K +
            p.β * (N ^ p.α * Real.exp (p.α * N)) *
              (Real.exp (-p.α * δ) * ((N ^ (-p.α) - δ ^ (-p.α)) / p.α)) := by
            rw [← hM]; ring
      _ ≤ N ^ p.α * Real.exp (p.α * N) * K +
            p.β * (N ^ p.α * Real.exp (p.α * N)) *
              ∫ s in N..δ, s ^ (-p.α - 1) * Real.exp (-p.α * s) :=
            add_le_add_right hmul_low _
      _ = N ^ p.α * Real.exp (p.α * N) *
            (N₀ ^ (-p.α) * Real.exp (-p.α * N₀) -
              p.β * -((∫ s in N..δ, s ^ (-p.α - 1) * Real.exp (-p.α * s)) +
                ∫ s in δ..N₀, s ^ (-p.α - 1) * Real.exp (-p.α * s))) := by
            dsimp only [K]; ring
  · calc
      N ^ p.α * Real.exp (p.α * N) *
          (N₀ ^ (-p.α) * Real.exp (-p.α * N₀) -
            p.β * -((∫ s in N..δ, s ^ (-p.α - 1) * Real.exp (-p.α * s)) +
              ∫ s in δ..N₀, s ^ (-p.α - 1) * Real.exp (-p.α * s)))
        = N ^ p.α * Real.exp (p.α * N) * K +
            p.β * (N ^ p.α * Real.exp (p.α * N)) *
              ∫ s in N..δ, s ^ (-p.α - 1) * Real.exp (-p.α * s) := by
            dsimp only [K]; ring
      _ ≤ N ^ p.α * Real.exp (p.α * N) * K +
            p.β * (N ^ p.α * Real.exp (p.α * N)) * ((N ^ (-p.α) - δ ^ (-p.α)) / p.α) :=
            add_le_add_right hmul_high _
      _ = N ^ p.α * Real.exp (p.α * N) * K + M := by rw [← hM]

/-- Removable singularity of `lowerBranchC p N₀` at `N → 0⁺`: limit equals `β / α`. -/
theorem tendsto_lowerBranchC_nhdsGT_zero {p : BiochemicalParams} {N₀ : ℝ}
    (hN₀ : 0 < N₀) :
    Tendsto (lowerBranchC p N₀) (𝓝[>] 0) (𝓝 (p.β / p.α)) := by
  refine tendsto_of_eventually_sandwich fun ε hε ↦ ?_
  have hδ_tend : Tendsto (fun δ : ℝ ↦ Real.exp (-p.α * δ) * (p.β / p.α))
      (𝓝[>] 0) (𝓝 (p.β / p.α)) := by
    have hc : Continuous (fun δ : ℝ ↦ Real.exp (-p.α * δ) * (p.β / p.α)) :=
      (continuous_exp_mul (-p.α)).mul continuous_const
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hδ_ev : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      δ ∈ Set.Iio N₀ ∧ p.β / p.α - ε / 2 < Real.exp (-p.α * δ) * (p.β / p.α) :=
    Filter.inter_mem (nhdsWithin_le_nhds (Iio_mem_nhds hN₀))
      (hδ_tend (Ioi_mem_nhds (sub_lt_self _ (half_pos hε))))
  obtain ⟨δ, hδ0, hδN₀, hδ_low⟩ := (eventually_mem_nhdsWithin.and hδ_ev).exists
  let K : ℝ := N₀ ^ (-p.α) * Real.exp (-p.α * N₀) +
    p.β * ∫ s in δ..N₀, s ^ (-p.α - 1) * Real.exp (-p.α * s)
  let M : ℝ → ℝ := fun N ↦ (p.β / p.α) * Real.exp (p.α * N) * (1 - N ^ p.α * δ ^ (-p.α))
  let L : ℝ → ℝ := fun N ↦ N ^ p.α * Real.exp (p.α * N) * K + Real.exp (-p.α * δ) * M N
  let U : ℝ → ℝ := fun N ↦ N ^ p.α * Real.exp (p.α * N) * K + M N
  have hrpow : Tendsto (fun N : ℝ ↦ N ^ p.α) (𝓝[>] 0) (𝓝 0) :=
    tendsto_rpow_nhdsGT_zero' p.α_pos
  have hexp : Tendsto (fun N : ℝ ↦ Real.exp (p.α * N)) (𝓝[>] 0) (𝓝 1) := by
    simpa using ((continuous_exp_mul p.α).tendsto 0).mono_left nhdsWithin_le_nhds
  have hM_tend : Tendsto M (𝓝[>] 0) (𝓝 (p.β / p.α)) := by
    have h := (hexp.const_mul (p.β / p.α)).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub (hrpow.mul_const (δ ^ (-p.α))))
    simpa [M] using h
  refine ⟨L, U, Real.exp (-p.α * δ) * (p.β / p.α), p.β / p.α, ?_, ?_, ?_, ?_, hδ_low,
    lt_add_of_pos_right _ (half_pos hε)⟩
  · filter_upwards [inter_mem_nhdsWithin (Set.Ioi 0) (Iio_mem_nhds hδ0)] with N ⟨hN, hNδ⟩
    exact (lowerBranchC_sandwich hδ0 hδN₀ hN hNδ).1
  · filter_upwards [inter_mem_nhdsWithin (Set.Ioi 0) (Iio_mem_nhds hδ0)] with N ⟨hN, hNδ⟩
    exact (lowerBranchC_sandwich hδ0 hδN₀ hN hNδ).2
  · exact (((hrpow.mul hexp).mul_const K).add (hM_tend.const_mul (Real.exp (-p.α * δ)))).trans
      (by rw [zero_mul, zero_mul, zero_add])
  · exact (((hrpow.mul hexp).mul_const K).add hM_tend).trans (by rw [zero_mul, zero_mul, zero_add])

end LowerBranch

/-! ### 2. Upper-Branch Closed-Form Flow -/

section UpperBranch

/-- Closed-form trajectory `C⁺(N)` of the supra-threshold subsystem passing through `(N₀, 1)`. -/
noncomputable def upperBranchC (p : BiochemicalParams) (N₀ N : ℝ) : ℝ :=
  Real.exp (p.α * (N - N₀)) * ((p.ζ - N) / (p.ζ - N₀)) ^ (p.α * (p.ζ + 1)) *
    (1 + ((p.β + p.γ) / (p.ζ - N₀)) *
      ∫ s in N₀..N, ((p.ζ - s) / (p.ζ - N₀)) ^ (-p.α * (p.ζ + 1) - 1) *
        Real.exp (-p.α * (s - N₀)))

theorem upperBranchC_def (p : BiochemicalParams) (N₀ N : ℝ) :
    upperBranchC p N₀ N =
      Real.exp (p.α * (N - N₀)) * ((p.ζ - N) / (p.ζ - N₀)) ^ (p.α * (p.ζ + 1)) *
        (1 + ((p.β + p.γ) / (p.ζ - N₀)) *
          ∫ s in N₀..N, ((p.ζ - s) / (p.ζ - N₀)) ^ (-p.α * (p.ζ + 1) - 1) *
            Real.exp (-p.α * (s - N₀))) := rfl

@[simp]
theorem upperBranchC_self {p : BiochemicalParams} {N₀ : ℝ} (hN₀ : N₀ < p.ζ) :
    upperBranchC p N₀ N₀ = 1 := by
  have hne : p.ζ - N₀ ≠ 0 := (sub_pos.mpr hN₀).ne'
  rw [upperBranchC_def, sub_self, mul_zero, Real.exp_zero, div_self hne, Real.one_rpow,
    intervalIntegral.integral_same, mul_zero, add_zero, mul_one, mul_one]

/-- Unscaled integrating-factor representation of `upperBranchC p N₀ N` on `(-∞, ζ)`. -/
theorem upperBranchC_eq_unscaled {p : BiochemicalParams} {N₀ N : ℝ}
    (hN₀ : N₀ < p.ζ) (hN : N < p.ζ) :
    upperBranchC p N₀ N =
      (p.ζ - N) ^ (p.α * (p.ζ + 1)) * Real.exp (p.α * N) *
        ((p.ζ - N₀) ^ (-(p.α * (p.ζ + 1))) * Real.exp (-p.α * N₀) +
          (p.β + p.γ) *
            ∫ s in N₀..N, (p.ζ - s) ^ (-p.α * (p.ζ + 1) - 1) * Real.exp (-p.α * s)) := by
  set q : ℝ := p.α * (p.ζ + 1)
  have hq : p.α * (p.ζ + 1) = q := rfl
  have hq_neg : -p.α * (p.ζ + 1) = -q := neg_mul p.α (p.ζ + 1)
  have hu₀ : 0 < p.ζ - N₀ := sub_pos.mpr hN₀
  have hu : 0 < p.ζ - N := sub_pos.mpr hN
  have hint :
      (∫ s in N₀..N, ((p.ζ - s) / (p.ζ - N₀)) ^ (-q - 1) * Real.exp (-p.α * (s - N₀))) =
      (p.ζ - N₀) ^ (q + 1) * Real.exp (p.α * N₀) *
        ∫ s in N₀..N, (p.ζ - s) ^ (-q - 1) * Real.exp (-p.α * s) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hs_pos : 0 < p.ζ - s := sub_pos.mpr (uIcc_subset_Iio hN₀ hN hs)
    rw [Real.div_rpow hs_pos.le hu₀.le,
      show -p.α * (s - N₀) = -p.α * s + p.α * N₀ by ring, Real.exp_add,
      show (-q - 1 : ℝ) = -(q + 1) by ring, Real.rpow_neg hu₀.le, div_inv_eq_mul]
    ring
  rw [upperBranchC_def]
  simp_rw [hq_neg]
  rw [hq, hint, Real.div_rpow hu.le hu₀.le, show p.α * (N - N₀) = p.α * N - p.α * N₀ by ring,
    Real.exp_sub, div_eq_mul_inv, div_eq_mul_inv, ← Real.rpow_neg hu₀.le, ← Real.exp_neg]
  have hcancel1 : (p.ζ - N₀) ^ (-q) * (p.ζ - N₀) ^ (q + 1) * (p.ζ - N₀)⁻¹ = 1 := by
    rw [Real.rpow_add hu₀, Real.rpow_one, Real.rpow_neg hu₀.le]
    have hq_ne : (p.ζ - N₀) ^ q ≠ 0 := (Real.rpow_pos_of_pos hu₀ q).ne'
    have hu_ne : p.ζ - N₀ ≠ 0 := hu₀.ne'
    field_simp [hq_ne, hu_ne]
  calc
    Real.exp (p.α * N) * Real.exp (-(p.α * N₀)) * ((p.ζ - N) ^ q * (p.ζ - N₀) ^ (-q)) *
        (1 + (p.β + p.γ) * (p.ζ - N₀)⁻¹ *
          ((p.ζ - N₀) ^ (q + 1) * Real.exp (p.α * N₀) *
            ∫ s in N₀..N, (p.ζ - s) ^ (-q - 1) * Real.exp (-p.α * s)))
      = (p.ζ - N) ^ q * Real.exp (p.α * N) * ((p.ζ - N₀) ^ (-q) * Real.exp (-(p.α * N₀))) +
        (p.ζ - N) ^ q * Real.exp (p.α * N) * (p.β + p.γ) *
          ((p.ζ - N₀) ^ (-q) * (p.ζ - N₀) ^ (q + 1) * (p.ζ - N₀)⁻¹) *
          (Real.exp (-(p.α * N₀)) * Real.exp (p.α * N₀)) *
          (∫ s in N₀..N, (p.ζ - s) ^ (-q - 1) * Real.exp (-p.α * s)) := by ring
    _ = (p.ζ - N) ^ q * Real.exp (p.α * N) * ((p.ζ - N₀) ^ (-q) * Real.exp (-(p.α * N₀))) +
        (p.ζ - N) ^ q * Real.exp (p.α * N) * (p.β + p.γ) * 1 * 1 *
          (∫ s in N₀..N, (p.ζ - s) ^ (-q - 1) * Real.exp (-p.α * s)) := by
            rw [hcancel1, exp_neg_mul_exp (p.α * N₀)]
    _ = (p.ζ - N) ^ q * Real.exp (p.α * N) *
          ((p.ζ - N₀) ^ (-q) * Real.exp (-p.α * N₀) +
            (p.β + p.γ) * ∫ s in N₀..N, (p.ζ - s) ^ (-q - 1) * Real.exp (-p.α * s)) := by
            rw [neg_mul]; ring

/-- `upperBranchC p N₀` satisfies the supra-threshold orbit ODE on `(-∞, ζ)`. -/
theorem upperBranchC_hasDerivAt {p : BiochemicalParams} {N₀ N : ℝ}
    (hN₀ : N₀ < p.ζ) (hN : N < p.ζ) :
    HasDerivAt (upperBranchC p N₀)
      ((-p.α * (N + 1) * upperBranchC p N₀ N + p.β + p.γ) / (p.ζ - N)) N := by
  set q : ℝ := p.α * (p.ζ + 1)
  have hq_neg : -p.α * (p.ζ + 1) = -q := neg_mul p.α (p.ζ + 1)
  have hu : 0 < p.ζ - N := sub_pos.mpr hN
  let g : ℝ → ℝ := fun x ↦ (p.ζ - x) ^ q * Real.exp (p.α * x) *
    ((p.ζ - N₀) ^ (-q) * Real.exp (-p.α * N₀) +
      (p.β + p.γ) * ∫ s in N₀..x, (p.ζ - s) ^ (-q - 1) * Real.exp (-p.α * s))
  have hev : upperBranchC p N₀ =ᶠ[𝓝 N] g := by
    refine eventually_of_mem (isOpen_Iio.mem_nhds hN) fun x hx ↦ ?_
    have hun := upperBranchC_eq_unscaled hN₀ hx
    simp_rw [hq_neg] at hun
    exact hun
  have hsub : HasDerivAt (fun x : ℝ ↦ p.ζ - x) (-1) N := by
    simpa using (hasDerivAt_id N).const_sub p.ζ
  have hrpow : HasDerivAt (fun x : ℝ ↦ (p.ζ - x) ^ q)
      (q * (p.ζ - N) ^ (q - 1) * (-1)) N :=
    (Real.hasDerivAt_rpow_const (Or.inl hu.ne') (p := q)).comp N hsub
  have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (p.α * x)) (Real.exp (p.α * N) * p.α) N := by
    simpa using ((hasDerivAt_id N).const_mul p.α).exp
  have hint : HasDerivAt (fun x : ℝ ↦ ∫ s in N₀..x, (p.ζ - s) ^ (-q - 1) * Real.exp (-p.α * s))
      ((p.ζ - N) ^ (-q - 1) * Real.exp (-p.α * N)) N := by
    have h0 := hasDerivAt_integral_of_continuousOn isOpen_Iio (continuousOn_upperKernel p)
      (uIcc_subset_Iio hN₀ hN) hN
    simp_rw [hq_neg] at h0
    exact h0
  have hB : HasDerivAt
      (fun x : ℝ ↦ (p.ζ - N₀) ^ (-q) * Real.exp (-p.α * N₀) +
        (p.β + p.γ) * ∫ s in N₀..x, (p.ζ - s) ^ (-q - 1) * Real.exp (-p.α * s))
      ((p.β + p.γ) * ((p.ζ - N) ^ (-q - 1) * Real.exp (-p.α * N))) N := by
    simpa using (hint.const_mul (p.β + p.γ)).const_add ((p.ζ - N₀) ^ (-q) * Real.exp (-p.α * N₀))
  have hg : HasDerivAt g
      ((q * (p.ζ - N) ^ (q - 1) * (-1) * Real.exp (p.α * N) +
          (p.ζ - N) ^ q * (Real.exp (p.α * N) * p.α)) *
          ((p.ζ - N₀) ^ (-q) * Real.exp (-p.α * N₀) +
            (p.β + p.γ) * ∫ s in N₀..N, (p.ζ - s) ^ (-q - 1) * Real.exp (-p.α * s)) +
        (p.ζ - N) ^ q * Real.exp (p.α * N) *
          ((p.β + p.γ) * ((p.ζ - N) ^ (-q - 1) * Real.exp (-p.α * N)))) N :=
    (hrpow.mul hexp).mul hB
  refine (hg.congr_of_eventuallyEq hev).congr_deriv ?_
  have hpow1 : (p.ζ - N) ^ (q - 1) = (p.ζ - N) ^ q / (p.ζ - N) := by
    rw [show q - 1 = q + (-1) by ring, Real.rpow_add hu, Real.rpow_neg_one, div_eq_mul_inv]
  have hpow2 : (p.ζ - N) ^ q * (p.ζ - N) ^ (-q - 1) = (p.ζ - N)⁻¹ := by
    rw [show (-q - 1 : ℝ) = -q + (-1) by ring, Real.rpow_add hu, ← mul_assoc,
      rpow_mul_rpow_neg hu q, one_mul, Real.rpow_neg_one]
  have hexp_cancel : Real.exp (p.α * N) * Real.exp (-p.α * N) = 1 :=
    exp_mul_exp_neg_mul p.α N
  have hval : g N = upperBranchC p N₀ N := by
    have hun := (upperBranchC_eq_unscaled hN₀ hN).symm
    simp_rw [hq_neg] at hun
    exact hun
  have hune : p.ζ - N ≠ 0 := hu.ne'
  rw [← hval]
  dsimp only [g]
  rw [hpow1]
  have hterm2 :
      (p.ζ - N) ^ q * Real.exp (p.α * N) *
        ((p.β + p.γ) * ((p.ζ - N) ^ (-q - 1) * Real.exp (-p.α * N))) =
      (p.β + p.γ) * (p.ζ - N)⁻¹ := by
    calc
      (p.ζ - N) ^ q * Real.exp (p.α * N) *
          ((p.β + p.γ) * ((p.ζ - N) ^ (-q - 1) * Real.exp (-p.α * N)))
        = (p.β + p.γ) * ((p.ζ - N) ^ q * (p.ζ - N) ^ (-q - 1)) *
            (Real.exp (p.α * N) * Real.exp (-p.α * N)) := by ring
      _ = (p.β + p.γ) * (p.ζ - N)⁻¹ * 1 := by rw [hpow2, hexp_cancel]
      _ = (p.β + p.γ) * (p.ζ - N)⁻¹ := by ring
  rw [hterm2]
  dsimp only [q]
  field_simp [hune]
  ring

/-- `upperBranchC p N₀` satisfies `dC/dN = (fieldPlus p (N, C)).2 / (fieldPlus p (N, C)).1` on
`(-∞, ζ)`. -/
theorem upperBranchC_hasDerivAt_fieldPlus {p : BiochemicalParams} {N₀ N : ℝ}
    (hN₀ : N₀ < p.ζ) (hN : N < p.ζ) :
    HasDerivAt (upperBranchC p N₀)
      ((fieldPlus p (N, upperBranchC p N₀ N)).2 /
        (fieldPlus p (N, upperBranchC p N₀ N)).1) N := by
  simpa [fieldPlus_apply, add_assoc, neg_add_eq_sub] using upperBranchC_hasDerivAt hN₀ hN

private lemma upperBranchC_sandwich {p : BiochemicalParams} {N₀ δ N : ℝ}
    (hN₀δ : N₀ < δ) (hδζ : δ < p.ζ) (hδN : δ < N) (hN : N < p.ζ) :
    let q : ℝ := p.α * (p.ζ + 1);
    let K : ℝ := (p.ζ - N₀) ^ (-q) * Real.exp (-p.α * N₀) +
      (p.β + p.γ) * ∫ s in N₀..δ, (p.ζ - s) ^ (-q - 1) * Real.exp (-p.α * s);
    let M : ℝ := ((p.β + p.γ) / q) * Real.exp (p.α * N) *
      (1 - (p.ζ - N) ^ q * (p.ζ - δ) ^ (-q));
    (p.ζ - N) ^ q * Real.exp (p.α * N) * K + Real.exp (-p.α * p.ζ) * M ≤ upperBranchC p N₀ N ∧
    upperBranchC p N₀ N ≤
      (p.ζ - N) ^ q * Real.exp (p.α * N) * K + Real.exp (-p.α * δ) * M := by
  intro q K M
  have hq_neg : -p.α * (p.ζ + 1) = -q := neg_mul p.α (p.ζ + 1)
  have hN₀ : N₀ < p.ζ := hN₀δ.trans hδζ
  have hu : 0 < p.ζ - N := sub_pos.mpr hN
  have hq : 0 < q := p.α_mul_ζ_add_one_pos
  rw [upperBranchC_eq_unscaled hN₀ hN]
  simp_rw [hq_neg]
  have hsplit : (∫ s in N₀..N, (p.ζ - s) ^ (-q - 1) * Real.exp (-p.α * s)) =
      (∫ s in N₀..δ, (p.ζ - s) ^ (-q - 1) * Real.exp (-p.α * s)) +
      (∫ s in δ..N, (p.ζ - s) ^ (-q - 1) * Real.exp (-p.α * s)) := by
    have h0 :
        (∫ s in N₀..δ, (p.ζ - s) ^ (-p.α * (p.ζ + 1) - 1) * Real.exp (-p.α * s)) +
          (∫ s in δ..N, (p.ζ - s) ^ (-p.α * (p.ζ + 1) - 1) * Real.exp (-p.α * s)) =
        ∫ s in N₀..N, (p.ζ - s) ^ (-p.α * (p.ζ + 1) - 1) * Real.exp (-p.α * s) :=
      intervalIntegral.integral_add_adjacent_intervals
        ((continuousOn_upperKernel p).mono (uIcc_subset_Iio hN₀ hδζ)).intervalIntegrable
        ((continuousOn_upperKernel p).mono (uIcc_subset_Iio hδζ hN)).intervalIntegrable
    simp_rw [hq_neg] at h0
    exact h0.symm
  have hrpow_ii : IntervalIntegrable (fun s : ℝ ↦ (p.ζ - s) ^ (-q - 1)) volume δ N :=
    (((continuous_const.sub continuous_id').continuousOn.rpow_const
      fun _ hx ↦ Or.inl (sub_pos.mpr hx).ne').mono
      (uIcc_subset_Iio hδζ hN)).intervalIntegrable
  have hker_ii : IntervalIntegrable
      (fun s : ℝ ↦ (p.ζ - s) ^ (-q - 1) * Real.exp (-p.α * s)) volume δ N := by
    have h0 : IntervalIntegrable
        (fun s : ℝ ↦ (p.ζ - s) ^ (-p.α * (p.ζ + 1) - 1) * Real.exp (-p.α * s)) volume δ N :=
      ((continuousOn_upperKernel p).mono (uIcc_subset_Iio hδζ hN)).intervalIntegrable
    simp_rw [hq_neg] at h0
    exact h0
  have hrpow_int : (∫ s in δ..N, (p.ζ - s) ^ (-q - 1)) =
      ((p.ζ - N) ^ (-q) - (p.ζ - δ) ^ (-q)) / q := by
    have hderiv : ∀ s ∈ Set.uIcc δ N,
        HasDerivAt (fun t : ℝ ↦ (p.ζ - t) ^ (-q) / q) ((p.ζ - s) ^ (-q - 1)) s := by
      intro s hs
      have hs_pos : 0 < p.ζ - s := sub_pos.mpr (uIcc_subset_Iio hδζ hN hs)
      have hsub : HasDerivAt (fun t : ℝ ↦ p.ζ - t) (-1) s := by
        simpa using (hasDerivAt_id s).const_sub p.ζ
      have hr := ((Real.hasDerivAt_rpow_const (Or.inl hs_pos.ne') (p := -q)).comp s hsub).div_const
        q
      refine hr.congr_deriv ?_
      have hqne : q ≠ 0 := hq.ne'
      field_simp [hqne]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hrpow_ii, sub_div]
  have hlow : Real.exp (-p.α * p.ζ) * (((p.ζ - N) ^ (-q) - (p.ζ - δ) ^ (-q)) / q) ≤
      ∫ s in δ..N, (p.ζ - s) ^ (-q - 1) * Real.exp (-p.α * s) := by
    rw [← hrpow_int, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hδN.le (hrpow_ii.const_mul _) hker_ii fun s hs ↦ ?_
    rw [mul_comm (Real.exp (-p.α * p.ζ))]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith [p.α_pos, hs.2, hN]))
      (Real.rpow_nonneg (sub_pos.mpr (hs.2.trans_lt hN)).le _)
  have hhigh : (∫ s in δ..N, (p.ζ - s) ^ (-q - 1) * Real.exp (-p.α * s)) ≤
      Real.exp (-p.α * δ) * (((p.ζ - N) ^ (-q) - (p.ζ - δ) ^ (-q)) / q) := by
    rw [← hrpow_int, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hδN.le hker_ii (hrpow_ii.const_mul _) fun s hs ↦ ?_
    rw [mul_comm (Real.exp (-p.α * δ))]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith [p.α_pos, hs.1]))
      (Real.rpow_nonneg (sub_pos.mpr (hs.2.trans_lt hN)).le _)
  have hM : (p.β + p.γ) * ((p.ζ - N) ^ q * Real.exp (p.α * N)) *
      (((p.ζ - N) ^ (-q) - (p.ζ - δ) ^ (-q)) / q) = M := by
    dsimp only [M]
    have hqne : q ≠ 0 := hq.ne'
    calc
      (p.β + p.γ) * ((p.ζ - N) ^ q * Real.exp (p.α * N)) *
          (((p.ζ - N) ^ (-q) - (p.ζ - δ) ^ (-q)) / q)
        = ((p.β + p.γ) / q) * Real.exp (p.α * N) *
            ((p.ζ - N) ^ q * (p.ζ - N) ^ (-q) - (p.ζ - N) ^ q * (p.ζ - δ) ^ (-q)) := by
              field_simp [hqne]
      _ = ((p.β + p.γ) / q) * Real.exp (p.α * N) *
            (1 - (p.ζ - N) ^ q * (p.ζ - δ) ^ (-q)) := by rw [rpow_mul_rpow_neg hu q]
  have hpref : 0 ≤ (p.β + p.γ) * ((p.ζ - N) ^ q * Real.exp (p.α * N)) :=
    mul_nonneg (add_pos p.β_pos p.γ_pos).le
      (mul_nonneg (Real.rpow_pos_of_pos hu q).le (Real.exp_pos _).le)
  have hmul_low := mul_le_mul_of_nonneg_left hlow hpref
  have hmul_high := mul_le_mul_of_nonneg_left hhigh hpref
  rw [hsplit]
  constructor
  · calc
      (p.ζ - N) ^ q * Real.exp (p.α * N) * K + Real.exp (-p.α * p.ζ) * M
        = (p.ζ - N) ^ q * Real.exp (p.α * N) * K +
            (p.β + p.γ) * ((p.ζ - N) ^ q * Real.exp (p.α * N)) *
              (Real.exp (-p.α * p.ζ) * (((p.ζ - N) ^ (-q) - (p.ζ - δ) ^ (-q)) / q)) := by
            rw [← hM]; ring
      _ ≤ (p.ζ - N) ^ q * Real.exp (p.α * N) * K +
            (p.β + p.γ) * ((p.ζ - N) ^ q * Real.exp (p.α * N)) *
              ∫ s in δ..N, (p.ζ - s) ^ (-q - 1) * Real.exp (-p.α * s) :=
            add_le_add_right hmul_low _
      _ = (p.ζ - N) ^ q * Real.exp (p.α * N) *
            ((p.ζ - N₀) ^ (-q) * Real.exp (-p.α * N₀) +
              (p.β + p.γ) * ((∫ s in N₀..δ, (p.ζ - s) ^ (-q - 1) * Real.exp (-p.α * s)) +
                ∫ s in δ..N, (p.ζ - s) ^ (-q - 1) * Real.exp (-p.α * s))) := by
            dsimp only [K]; ring
  · calc
      (p.ζ - N) ^ q * Real.exp (p.α * N) *
          ((p.ζ - N₀) ^ (-q) * Real.exp (-p.α * N₀) +
            (p.β + p.γ) * ((∫ s in N₀..δ, (p.ζ - s) ^ (-q - 1) * Real.exp (-p.α * s)) +
              ∫ s in δ..N, (p.ζ - s) ^ (-q - 1) * Real.exp (-p.α * s)))
        = (p.ζ - N) ^ q * Real.exp (p.α * N) * K +
            (p.β + p.γ) * ((p.ζ - N) ^ q * Real.exp (p.α * N)) *
              ∫ s in δ..N, (p.ζ - s) ^ (-q - 1) * Real.exp (-p.α * s) := by
            dsimp only [K]; ring
      _ ≤ (p.ζ - N) ^ q * Real.exp (p.α * N) * K +
            (p.β + p.γ) * ((p.ζ - N) ^ q * Real.exp (p.α * N)) *
              (Real.exp (-p.α * δ) * (((p.ζ - N) ^ (-q) - (p.ζ - δ) ^ (-q)) / q)) :=
            add_le_add_right hmul_high _
      _ = (p.ζ - N) ^ q * Real.exp (p.α * N) * K + Real.exp (-p.α * δ) * M := by
            rw [← hM]; ring

/-- Removable singularity of `upperBranchC p N₀` at `N → ζ⁻`: limit equals
`(β + γ) / (α * (ζ + 1))`. -/
theorem tendsto_upperBranchC_nhdsLT_zeta {p : BiochemicalParams} {N₀ : ℝ}
    (hN₀ : N₀ < p.ζ) :
    Tendsto (upperBranchC p N₀) (𝓝[<] p.ζ) (𝓝 ((p.β + p.γ) / (p.α * (p.ζ + 1)))) := by
  set q : ℝ := p.α * (p.ζ + 1)
  have hq : 0 < q := p.α_mul_ζ_add_one_pos
  set clim : ℝ := (p.β + p.γ) / q
  refine tendsto_of_eventually_sandwich fun ε hε ↦ ?_
  have hδ_tend : Tendsto (fun δ : ℝ ↦ Real.exp (p.α * (p.ζ - δ)) * clim)
      (𝓝[<] p.ζ) (𝓝 clim) := by
    have hc : Continuous (fun δ : ℝ ↦ Real.exp (p.α * (p.ζ - δ)) * clim) :=
      (Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub continuous_id'))).mul continuous_const
    simpa using (hc.tendsto p.ζ).mono_left nhdsWithin_le_nhds
  have hδ_ev : ∀ᶠ δ in 𝓝[<] p.ζ,
      δ ∈ Set.Ioi N₀ ∧ Real.exp (p.α * (p.ζ - δ)) * clim < clim + ε / 2 :=
    Filter.inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds hN₀))
      (hδ_tend (Iio_mem_nhds (lt_add_of_pos_right _ (half_pos hε))))
  obtain ⟨δ, hδζ, hN₀δ, hδ_high⟩ := (eventually_mem_nhdsWithin.and hδ_ev).exists
  let K : ℝ := (p.ζ - N₀) ^ (-q) * Real.exp (-p.α * N₀) +
    (p.β + p.γ) * ∫ s in N₀..δ, (p.ζ - s) ^ (-q - 1) * Real.exp (-p.α * s)
  let M : ℝ → ℝ := fun N ↦ clim * Real.exp (p.α * N) * (1 - (p.ζ - N) ^ q * (p.ζ - δ) ^ (-q))
  let L : ℝ → ℝ := fun N ↦ (p.ζ - N) ^ q * Real.exp (p.α * N) * K + Real.exp (-p.α * p.ζ) * M N
  let U : ℝ → ℝ := fun N ↦ (p.ζ - N) ^ q * Real.exp (p.α * N) * K + Real.exp (-p.α * δ) * M N
  have hrpow : Tendsto (fun N : ℝ ↦ (p.ζ - N) ^ q) (𝓝[<] p.ζ) (𝓝 0) :=
    (tendsto_rpow_nhdsGT_zero' hq).comp (tendsto_sub_nhdsLT p.ζ)
  have hexp : Tendsto (fun N : ℝ ↦ Real.exp (p.α * N)) (𝓝[<] p.ζ)
      (𝓝 (Real.exp (p.α * p.ζ))) :=
    ((continuous_exp_mul p.α).tendsto p.ζ).mono_left nhdsWithin_le_nhds
  have hM_tend : Tendsto M (𝓝[<] p.ζ) (𝓝 (clim * Real.exp (p.α * p.ζ))) := by
    have h := (hexp.const_mul clim).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub (hrpow.mul_const ((p.ζ - δ) ^ (-q))))
    simpa [M] using h
  refine ⟨L, U, clim, Real.exp (p.α * (p.ζ - δ)) * clim, ?_, ?_, ?_, ?_,
    sub_lt_self _ (half_pos hε), hδ_high⟩
  · filter_upwards [inter_mem_nhdsWithin (Set.Iio p.ζ) (Ioi_mem_nhds hδζ)] with N ⟨hN, hδN⟩
    exact (upperBranchC_sandwich hN₀δ hδζ hδN hN).1
  · filter_upwards [inter_mem_nhdsWithin (Set.Iio p.ζ) (Ioi_mem_nhds hδζ)] with N ⟨hN, hδN⟩
    exact (upperBranchC_sandwich hN₀δ hδζ hδN hN).2
  · have hlim_eq : Real.exp (-p.α * p.ζ) * (clim * Real.exp (p.α * p.ζ)) = clim := by
      rw [mul_left_comm, exp_neg_mul_exp_mul p.α p.ζ, mul_one]
    exact (((hrpow.mul hexp).mul_const K).add (hM_tend.const_mul (Real.exp (-p.α * p.ζ)))).trans
      (by rw [zero_mul, zero_mul, zero_add, hlim_eq])
  · have hlim_eq : Real.exp (-p.α * δ) * (clim * Real.exp (p.α * p.ζ)) =
        Real.exp (p.α * (p.ζ - δ)) * clim := by
      rw [mul_left_comm, ← Real.exp_add, show -p.α * δ + p.α * p.ζ = p.α * (p.ζ - δ) by ring,
        mul_comm]
    exact (((hrpow.mul hexp).mul_const K).add (hM_tend.const_mul (Real.exp (-p.α * δ)))).trans
      (by rw [zero_mul, zero_mul, zero_add, hlim_eq])

end UpperBranch

/-! ### 3. Separated Integrating-Factor Potentials `Φ₋` and `Φ₊` -/

section Potentials

/-- Separated integrating-factor potential `Φ₋(x)` for the lower orbit branch, anchored at
`x = β / α - 1`. -/
noncomputable def lowerPotential (p : BiochemicalParams) (x : ℝ) : ℝ :=
  ∫ s in (p.β / p.α - 1)..x, (p.α * (s + 1) - p.β) * s ^ (-p.α - 1) * Real.exp (-p.α * s)

theorem lowerPotential_def (p : BiochemicalParams) (x : ℝ) :
    lowerPotential p x =
      ∫ s in (p.β / p.α - 1)..x,
        (p.α * (s + 1) - p.β) * s ^ (-p.α - 1) * Real.exp (-p.α * s) := rfl

@[simp]
theorem lowerPotential_self (p : BiochemicalParams) :
    lowerPotential p (p.β / p.α - 1) = 0 :=
  intervalIntegral.integral_same

/-- Separated integrating-factor potential `Φ₊(x)` for the upper orbit branch, anchored at
`x = (β + γ) / α - 1`. -/
noncomputable def upperPotential (p : BiochemicalParams) (x : ℝ) : ℝ :=
  ∫ s in ((p.β + p.γ) / p.α - 1)..x,
    (p.β + p.γ - p.α * (s + 1)) * (p.ζ - s) ^ (-p.α * (p.ζ + 1) - 1) * Real.exp (-p.α * s)

theorem upperPotential_def (p : BiochemicalParams) (x : ℝ) :
    upperPotential p x =
      ∫ s in ((p.β + p.γ) / p.α - 1)..x,
        (p.β + p.γ - p.α * (s + 1)) * (p.ζ - s) ^ (-p.α * (p.ζ + 1) - 1) *
          Real.exp (-p.α * s) := rfl

@[simp]
theorem upperPotential_self (p : BiochemicalParams) :
    upperPotential p ((p.β + p.γ) / p.α - 1) = 0 :=
  intervalIntegral.integral_same

/-- FTC master identity relating `lowerBranchC` and `lowerPotential`
under `0 < β / α - 1`: `C⁻(N₀, N) - 1 = N^α e^{α N} (Φ₋(N) - Φ₋(N₀))`. -/
theorem lowerBranchC_sub_one_eq_of_pos {p : BiochemicalParams} (ha₀ : 0 < p.β / p.α - 1)
    {N₀ N : ℝ} (hN₀ : 0 < N₀) (hN : 0 < N) :
    lowerBranchC p N₀ N - 1 =
      N ^ p.α * Real.exp (p.α * N) * (lowerPotential p N - lowerPotential p N₀) := by
  have hadj :
      (∫ s in (p.β / p.α - 1)..N₀,
          (p.α * (s + 1) - p.β) * s ^ (-p.α - 1) * Real.exp (-p.α * s)) +
        (∫ s in N₀..N, (p.α * (s + 1) - p.β) * s ^ (-p.α - 1) * Real.exp (-p.α * s)) =
      ∫ s in (p.β / p.α - 1)..N,
        (p.α * (s + 1) - p.β) * s ^ (-p.α - 1) * Real.exp (-p.α * s) :=
    intervalIntegral.integral_add_adjacent_intervals
      ((continuousOn_lowerPotentialIntegrand p).mono
        (uIcc_subset_Ioi_zero ha₀ hN₀)).intervalIntegrable
      ((continuousOn_lowerPotentialIntegrand p).mono
        (uIcc_subset_Ioi_zero hN₀ hN)).intervalIntegrable
  have hdiff : lowerPotential p N - lowerPotential p N₀ =
      ∫ s in N₀..N, (p.α * (s + 1) - p.β) * s ^ (-p.α - 1) * Real.exp (-p.α * s) := by
    rw [lowerPotential_def, lowerPotential_def]
    linarith
  have h1_ii : IntervalIntegrable
      (fun s : ℝ ↦ p.α * (s + 1) * s ^ (-p.α - 1) * Real.exp (-p.α * s)) volume N₀ N :=
    (((continuous_const.mul (continuous_id'.add continuous_const)).continuousOn.mul
      (ContinuousOn.rpow_const continuousOn_id fun _ hx ↦ Or.inl (ne_of_gt hx))).mul
      (continuous_exp_mul (-p.α)).continuousOn).mono
      (uIcc_subset_Ioi_zero hN₀ hN) |>.intervalIntegrable
  have hrewrite :
      (∫ s in N₀..N, (p.α * (s + 1) - p.β) * s ^ (-p.α - 1) * Real.exp (-p.α * s)) =
      (∫ s in N₀..N, p.α * (s + 1) * s ^ (-p.α - 1) * Real.exp (-p.α * s)) -
      p.β * ∫ s in N₀..N, s ^ (-p.α - 1) * Real.exp (-p.α * s) := by
    rw [← intervalIntegral.integral_const_mul]
    have h2_ii : IntervalIntegrable
        (fun s : ℝ ↦ p.β * (s ^ (-p.α - 1) * Real.exp (-p.α * s))) volume N₀ N :=
      ((continuousOn_lowerKernel p).mono (uIcc_subset_Ioi_zero hN₀ hN)).intervalIntegrable.const_mul
        p.β
    rw [← intervalIntegral.integral_sub h1_ii h2_ii]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    ring
  have hftc : (∫ s in N₀..N, p.α * (s + 1) * s ^ (-p.α - 1) * Real.exp (-p.α * s)) =
      -N ^ (-p.α) * Real.exp (-p.α * N) - (-N₀ ^ (-p.α) * Real.exp (-p.α * N₀)) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ hasDerivAt_neg_rpow_neg_mul_exp p.α s (uIcc_subset_Ioi_zero hN₀ hN hs)) h1_ii
  rw [hdiff, hrewrite, hftc, lowerBranchC_eq_unscaled hN₀ hN]
  calc
    N ^ p.α * Real.exp (p.α * N) *
        (N₀ ^ (-p.α) * Real.exp (-p.α * N₀) -
          p.β * ∫ s in N₀..N, s ^ (-p.α - 1) * Real.exp (-p.α * s)) - 1
      = N ^ p.α * Real.exp (p.α * N) *
          (N₀ ^ (-p.α) * Real.exp (-p.α * N₀) -
            p.β * ∫ s in N₀..N, s ^ (-p.α - 1) * Real.exp (-p.α * s)) -
          (N ^ p.α * N ^ (-p.α)) * (Real.exp (p.α * N) * Real.exp (-p.α * N)) := by
          rw [rpow_mul_rpow_neg hN p.α, exp_mul_exp_neg_mul p.α N, mul_one]
    _ = N ^ p.α * Real.exp (p.α * N) *
          (-N ^ (-p.α) * Real.exp (-p.α * N) - -N₀ ^ (-p.α) * Real.exp (-p.α * N₀) -
            p.β * ∫ s in N₀..N, s ^ (-p.α - 1) * Real.exp (-p.α * s)) := by ring

/-- FTC master identity relating `lowerBranchC` and `lowerPotential`:
`C⁻(N₀, N) - 1 = N^α e^{α N} (Φ₋(N) - Φ₋(N₀))`. -/
theorem lowerBranchC_sub_one_eq {p : BiochemicalParams} (hp : OscillationRegime p)
    {N₀ N : ℝ} (hN₀ : 0 < N₀) (hN : 0 < N) :
    lowerBranchC p N₀ N - 1 =
      N ^ p.α * Real.exp (p.α * N) * (lowerPotential p N - lowerPotential p N₀) :=
  lowerBranchC_sub_one_eq_of_pos hp.zero_lt_beta_div_alpha_sub_one hN₀ hN

/-- Level-set equivalence `C⁻(N₀, N) = 1 ↔ Φ₋(N) = Φ₋(N₀)` on `(0, ∞)`. -/
theorem lowerBranchC_eq_one_iff {p : BiochemicalParams} (hp : OscillationRegime p)
    {N₀ N : ℝ} (hN₀ : 0 < N₀) (hN : 0 < N) :
    lowerBranchC p N₀ N = 1 ↔ lowerPotential p N = lowerPotential p N₀ := by
  have hpos : 0 < N ^ p.α * Real.exp (p.α * N) :=
    mul_pos (Real.rpow_pos_of_pos hN p.α) (Real.exp_pos _)
  rw [← sub_eq_zero, lowerBranchC_sub_one_eq hp hN₀ hN, mul_eq_zero, or_iff_right hpos.ne',
    sub_eq_zero]

/-- Sub-unit equivalence `C⁻(N₀, N) < 1 ↔ Φ₋(N) < Φ₋(N₀)` on `(0, ∞)`. -/
theorem lowerBranchC_lt_one_iff {p : BiochemicalParams} (hp : OscillationRegime p)
    {N₀ N : ℝ} (hN₀ : 0 < N₀) (hN : 0 < N) :
    lowerBranchC p N₀ N < 1 ↔ lowerPotential p N < lowerPotential p N₀ := by
  have hpos : 0 < N ^ p.α * Real.exp (p.α * N) :=
    mul_pos (Real.rpow_pos_of_pos hN p.α) (Real.exp_pos _)
  rw [← sub_neg, lowerBranchC_sub_one_eq hp hN₀ hN]
  exact ⟨fun h ↦ sub_neg.mp (lt_of_not_ge fun hge ↦ not_lt_of_ge (mul_nonneg hpos.le hge) h),
    fun h ↦ mul_neg_of_pos_of_neg hpos (sub_neg.mpr h)⟩

/-- FTC master identity relating `upperBranchC` and `upperPotential`
under `(β + γ) / α - 1 < ζ`:
`C⁺(N₀, N) - 1 = (ζ - N)^{α(ζ+1)} e^{α N} (Φ₊(N) - Φ₊(N₀))`. -/
theorem upperBranchC_sub_one_eq_of_lt {p : BiochemicalParams}
    (ha₁ : (p.β + p.γ) / p.α - 1 < p.ζ) {N₀ N : ℝ} (hN₀ : N₀ < p.ζ) (hN : N < p.ζ) :
    upperBranchC p N₀ N - 1 =
      (p.ζ - N) ^ (p.α * (p.ζ + 1)) * Real.exp (p.α * N) *
        (upperPotential p N - upperPotential p N₀) := by
  set q : ℝ := p.α * (p.ζ + 1)
  have hq : p.α * (p.ζ + 1) = q := rfl
  have hq_neg : -p.α * (p.ζ + 1) = -q := neg_mul p.α (p.ζ + 1)
  have hu : 0 < p.ζ - N := sub_pos.mpr hN
  have hadj :
      (∫ s in ((p.β + p.γ) / p.α - 1)..N₀,
          (p.β + p.γ - p.α * (s + 1)) * (p.ζ - s) ^ (-q - 1) * Real.exp (-p.α * s)) +
        (∫ s in N₀..N,
          (p.β + p.γ - p.α * (s + 1)) * (p.ζ - s) ^ (-q - 1) * Real.exp (-p.α * s)) =
      ∫ s in ((p.β + p.γ) / p.α - 1)..N,
        (p.β + p.γ - p.α * (s + 1)) * (p.ζ - s) ^ (-q - 1) * Real.exp (-p.α * s) := by
    have h0 :
        (∫ s in ((p.β + p.γ) / p.α - 1)..N₀,
            (p.β + p.γ - p.α * (s + 1)) * (p.ζ - s) ^ (-p.α * (p.ζ + 1) - 1) *
              Real.exp (-p.α * s)) +
          (∫ s in N₀..N,
            (p.β + p.γ - p.α * (s + 1)) * (p.ζ - s) ^ (-p.α * (p.ζ + 1) - 1) *
              Real.exp (-p.α * s)) =
        ∫ s in ((p.β + p.γ) / p.α - 1)..N,
          (p.β + p.γ - p.α * (s + 1)) * (p.ζ - s) ^ (-p.α * (p.ζ + 1) - 1) *
            Real.exp (-p.α * s) :=
      intervalIntegral.integral_add_adjacent_intervals
        ((continuousOn_upperPotentialIntegrand p).mono
          (uIcc_subset_Iio ha₁ hN₀)).intervalIntegrable
        ((continuousOn_upperPotentialIntegrand p).mono
          (uIcc_subset_Iio hN₀ hN)).intervalIntegrable
    simp_rw [hq_neg] at h0
    exact h0
  have hdiff : upperPotential p N - upperPotential p N₀ =
      ∫ s in N₀..N, (p.β + p.γ - p.α * (s + 1)) * (p.ζ - s) ^ (-q - 1) * Real.exp (-p.α * s) := by
    rw [upperPotential_def, upperPotential_def]
    simp_rw [hq_neg]
    linarith
  have h2_ii : IntervalIntegrable
      (fun s : ℝ ↦ (q - p.α * (p.ζ - s)) * (p.ζ - s) ^ (-q - 1) * Real.exp (-p.α * s))
      volume N₀ N :=
    ((continuousOn_upperAntiderivIntegrand p.α q p.ζ).mono
      (uIcc_subset_Iio hN₀ hN)).intervalIntegrable
  have hrewrite :
      (∫ s in N₀..N, (p.β + p.γ - p.α * (s + 1)) * (p.ζ - s) ^ (-q - 1) * Real.exp (-p.α * s)) =
      (p.β + p.γ) * (∫ s in N₀..N, (p.ζ - s) ^ (-q - 1) * Real.exp (-p.α * s)) -
      ∫ s in N₀..N, (q - p.α * (p.ζ - s)) * (p.ζ - s) ^ (-q - 1) * Real.exp (-p.α * s) := by
    rw [← intervalIntegral.integral_const_mul]
    have h1_ii : IntervalIntegrable
        (fun s : ℝ ↦ (p.β + p.γ) * ((p.ζ - s) ^ (-q - 1) * Real.exp (-p.α * s))) volume N₀ N := by
      have h0 : IntervalIntegrable
          (fun s : ℝ ↦
            (p.β + p.γ) * ((p.ζ - s) ^ (-p.α * (p.ζ + 1) - 1) * Real.exp (-p.α * s)))
          volume N₀ N :=
        ((continuousOn_upperKernel p).mono
          (uIcc_subset_Iio hN₀ hN)).intervalIntegrable.const_mul (p.β + p.γ)
      simp_rw [hq_neg] at h0
      exact h0
    rw [← intervalIntegral.integral_sub h1_ii h2_ii]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    dsimp only [q]
    ring
  have hftc : (∫ s in N₀..N, (q - p.α * (p.ζ - s)) * (p.ζ - s) ^ (-q - 1) * Real.exp (-p.α * s)) =
      (p.ζ - N) ^ (-q) * Real.exp (-p.α * N) - (p.ζ - N₀) ^ (-q) * Real.exp (-p.α * N₀) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ hasDerivAt_sub_rpow_neg_mul_exp p.α q p.ζ s (uIcc_subset_Iio hN₀ hN hs)) h2_ii
  rw [hdiff, hrewrite, hftc, upperBranchC_eq_unscaled hN₀ hN, hq]
  simp_rw [hq_neg]
  calc
    (p.ζ - N) ^ q * Real.exp (p.α * N) *
        ((p.ζ - N₀) ^ (-q) * Real.exp (-p.α * N₀) +
          (p.β + p.γ) * ∫ s in N₀..N, (p.ζ - s) ^ (-q - 1) * Real.exp (-p.α * s)) - 1
      = (p.ζ - N) ^ q * Real.exp (p.α * N) *
          ((p.ζ - N₀) ^ (-q) * Real.exp (-p.α * N₀) +
            (p.β + p.γ) * ∫ s in N₀..N, (p.ζ - s) ^ (-q - 1) * Real.exp (-p.α * s)) -
          ((p.ζ - N) ^ q * (p.ζ - N) ^ (-q)) * (Real.exp (p.α * N) * Real.exp (-p.α * N)) := by
          rw [rpow_mul_rpow_neg hu q, exp_mul_exp_neg_mul p.α N, mul_one]
    _ = (p.ζ - N) ^ q * Real.exp (p.α * N) *
          ((p.β + p.γ) * (∫ s in N₀..N, (p.ζ - s) ^ (-q - 1) * Real.exp (-p.α * s)) -
            ((p.ζ - N) ^ (-q) * Real.exp (-p.α * N) -
              (p.ζ - N₀) ^ (-q) * Real.exp (-p.α * N₀))) := by ring

/-- FTC master identity relating `upperBranchC` and `upperPotential`:
`C⁺(N₀, N) - 1 = (ζ - N)^{α(ζ+1)} e^{α N} (Φ₊(N) - Φ₊(N₀))`. -/
theorem upperBranchC_sub_one_eq {p : BiochemicalParams} (hp : OscillationRegime p)
    {N₀ N : ℝ} (hN₀ : N₀ < p.ζ) (hN : N < p.ζ) :
    upperBranchC p N₀ N - 1 =
      (p.ζ - N) ^ (p.α * (p.ζ + 1)) * Real.exp (p.α * N) *
        (upperPotential p N - upperPotential p N₀) :=
  upperBranchC_sub_one_eq_of_lt hp.beta_add_gamma_div_alpha_sub_one_lt_zeta hN₀ hN

/-- Level-set equivalence `C⁺(N₀, N) = 1 ↔ Φ₊(N) = Φ₊(N₀)` on `(-∞, ζ)`. -/
theorem upperBranchC_eq_one_iff {p : BiochemicalParams} (hp : OscillationRegime p)
    {N₀ N : ℝ} (hN₀ : N₀ < p.ζ) (hN : N < p.ζ) :
    upperBranchC p N₀ N = 1 ↔ upperPotential p N = upperPotential p N₀ := by
  have hu : 0 < p.ζ - N := sub_pos.mpr hN
  have hpos : 0 < (p.ζ - N) ^ (p.α * (p.ζ + 1)) * Real.exp (p.α * N) :=
    mul_pos (Real.rpow_pos_of_pos hu _) (Real.exp_pos _)
  rw [← sub_eq_zero, upperBranchC_sub_one_eq hp hN₀ hN, mul_eq_zero, or_iff_right hpos.ne',
    sub_eq_zero]

/-- Super-unit equivalence `1 < C⁺(N₀, N) ↔ Φ₊(N₀) < Φ₊(N)` on `(-∞, ζ)`. -/
theorem upperBranchC_gt_one_iff {p : BiochemicalParams} (hp : OscillationRegime p)
    {N₀ N : ℝ} (hN₀ : N₀ < p.ζ) (hN : N < p.ζ) :
    1 < upperBranchC p N₀ N ↔ upperPotential p N₀ < upperPotential p N := by
  have hu : 0 < p.ζ - N := sub_pos.mpr hN
  have hpos : 0 < (p.ζ - N) ^ (p.α * (p.ζ + 1)) * Real.exp (p.α * N) :=
    mul_pos (Real.rpow_pos_of_pos hu _) (Real.exp_pos _)
  rw [← sub_pos, upperBranchC_sub_one_eq hp hN₀ hN, mul_pos_iff_of_pos_left hpos, sub_pos]

/-- Derivative of `lowerPotential p` on `(0, ∞)`. -/
theorem lowerPotential_hasDerivAt {p : BiochemicalParams} (hp : OscillationRegime p)
    {x : ℝ} (hx : 0 < x) :
    HasDerivAt (lowerPotential p)
      ((p.α * (x + 1) - p.β) * x ^ (-p.α - 1) * Real.exp (-p.α * x)) x :=
  hasDerivAt_integral_of_continuousOn isOpen_Ioi (continuousOn_lowerPotentialIntegrand p)
    (uIcc_subset_Ioi_zero hp.zero_lt_beta_div_alpha_sub_one hx) hx

/-- Continuity of `lowerPotential p` on `(0, ∞)`. -/
theorem continuousOn_lowerPotential {p : BiochemicalParams} (hp : OscillationRegime p) :
    ContinuousOn (lowerPotential p) (Set.Ioi 0) :=
  fun x hx ↦ (lowerPotential_hasDerivAt hp (x := x) hx).continuousAt.continuousWithinAt

/-- Strict antitonicity of `lowerPotential p` on `(0, β / α - 1]`. -/
theorem strictAntiOn_lowerPotential {p : BiochemicalParams} (hp : OscillationRegime p) :
    StrictAntiOn (lowerPotential p) (Set.Ioc 0 (p.β / p.α - 1)) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ioc 0 (p.β / p.α - 1))
    ((continuousOn_lowerPotential hp).mono Set.Ioc_subset_Ioi_self)
    (fun x hx ↦
      (lowerPotential_hasDerivAt hp (x := x) (interior_subset hx).1).hasDerivWithinAt)
    fun x hx ↦ ?_
  rw [interior_Ioc, Set.mem_Ioo] at hx
  have hneg : p.α * (x + 1) - p.β < 0 := by
    have hlt : x + 1 < p.β / p.α := by linarith [hx.2]
    linarith [(lt_div_iff₀ p.α_pos).mp hlt]
  exact mul_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos hneg (Real.rpow_pos_of_pos hx.1 _)) (Real.exp_pos _)

/-- Strict monotonicity of `lowerPotential p` on `[β / α - 1, ∞)`. -/
theorem strictMonoOn_lowerPotential {p : BiochemicalParams} (hp : OscillationRegime p) :
    StrictMonoOn (lowerPotential p) (Set.Ici (p.β / p.α - 1)) := by
  have hsub : Set.Ici (p.β / p.α - 1) ⊆ Set.Ioi 0 :=
    fun _ hx ↦ lt_of_lt_of_le hp.zero_lt_beta_div_alpha_sub_one hx
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici (p.β / p.α - 1))
    ((continuousOn_lowerPotential hp).mono hsub)
    (fun x hx ↦
      (lowerPotential_hasDerivAt hp (x := x) (hsub (interior_subset hx))).hasDerivWithinAt)
    fun x hx ↦ ?_
  rw [interior_Ici, Set.mem_Ioi] at hx
  have hpos : 0 < p.α * (x + 1) - p.β := by
    have hlt : p.β / p.α < x + 1 := by linarith
    linarith [(div_lt_iff₀ p.α_pos).mp hlt]
  exact mul_pos
    (mul_pos hpos (Real.rpow_pos_of_pos (hp.zero_lt_beta_div_alpha_sub_one.trans hx) _))
    (Real.exp_pos _)

/-- Divergence `Φ₋(x) → +∞` as `x → 0⁺`. -/
theorem tendsto_lowerPotential_nhdsGT_zero {p : BiochemicalParams} (hp : OscillationRegime p) :
    Tendsto (lowerPotential p) (𝓝[>] 0) atTop := by
  set N₀ : ℝ := (p.β + p.γ) / p.α - 1
  have hN₀ : 0 < N₀ :=
    hp.threshold_chain.1.trans hp.threshold_chain.2.1
  have heq : lowerPotential p =ᶠ[𝓝[>] 0]
      fun x ↦ lowerPotential p N₀ +
        x ^ (-p.α) * (Real.exp (-p.α * x) * (lowerBranchC p N₀ x - 1)) := by
    filter_upwards [eventually_mem_nhdsWithin] with x (hx : 0 < x)
    have hsub := lowerBranchC_sub_one_eq hp hN₀ hx
    calc
      lowerPotential p x
        = lowerPotential p N₀ + (lowerPotential p x - lowerPotential p N₀) := by ring
      _ = lowerPotential p N₀ +
            (x ^ (-p.α) * x ^ p.α) * (Real.exp (-p.α * x) * Real.exp (p.α * x)) *
              (lowerPotential p x - lowerPotential p N₀) := by
            rw [rpow_neg_mul_rpow hx p.α, exp_neg_mul_exp_mul p.α x, one_mul, one_mul]
      _ = lowerPotential p N₀ +
            x ^ (-p.α) * (Real.exp (-p.α * x) *
              (x ^ p.α * Real.exp (p.α * x) * (lowerPotential p x - lowerPotential p N₀))) := by
            ring
      _ = lowerPotential p N₀ +
            x ^ (-p.α) * (Real.exp (-p.α * x) * (lowerBranchC p N₀ x - 1)) := by rw [← hsub]
  refine Tendsto.congr' heq.symm ?_
  have hrpow : Tendsto (fun x : ℝ ↦ x ^ (-p.α)) (𝓝[>] 0) atTop :=
    tendsto_rpow_neg_nhdsGT_zero p.α_pos
  have hexp : Tendsto (fun x : ℝ ↦ Real.exp (-p.α * x)) (𝓝[>] 0) (𝓝 1) := by
    simpa using ((continuous_exp_mul (-p.α)).tendsto 0).mono_left nhdsWithin_le_nhds
  have hC : Tendsto (fun x : ℝ ↦ lowerBranchC p N₀ x - 1) (𝓝[>] 0) (𝓝 (p.β / p.α - 1)) :=
    (tendsto_lowerBranchC_nhdsGT_zero hN₀).sub_const 1
  have hprod : Tendsto (fun x : ℝ ↦ Real.exp (-p.α * x) * (lowerBranchC p N₀ x - 1))
      (𝓝[>] 0) (𝓝 (p.β / p.α - 1)) := by
    simpa using hexp.mul hC
  exact tendsto_const_add_atTop (lowerPotential p N₀)
    (hrpow.atTop_mul_pos hp.zero_lt_beta_div_alpha_sub_one hprod)

/-- Derivative of `upperPotential p` on `(-∞, ζ)`. -/
theorem upperPotential_hasDerivAt {p : BiochemicalParams} (hp : OscillationRegime p)
    {x : ℝ} (hx : x < p.ζ) :
    HasDerivAt (upperPotential p)
      ((p.β + p.γ - p.α * (x + 1)) * (p.ζ - x) ^ (-p.α * (p.ζ + 1) - 1) *
        Real.exp (-p.α * x)) x :=
  hasDerivAt_integral_of_continuousOn isOpen_Iio (continuousOn_upperPotentialIntegrand p)
    (uIcc_subset_Iio hp.beta_add_gamma_div_alpha_sub_one_lt_zeta hx) hx

/-- Continuity of `upperPotential p` on `(-∞, ζ)`. -/
theorem continuousOn_upperPotential {p : BiochemicalParams} (hp : OscillationRegime p) :
    ContinuousOn (upperPotential p) (Set.Iio p.ζ) :=
  fun x hx ↦ (upperPotential_hasDerivAt hp (x := x) hx).continuousAt.continuousWithinAt

/-- Strict monotonicity of `upperPotential p` on `(-∞, (β + γ) / α - 1]`. -/
theorem strictMonoOn_upperPotential {p : BiochemicalParams} (hp : OscillationRegime p) :
    StrictMonoOn (upperPotential p) (Set.Iic ((p.β + p.γ) / p.α - 1)) := by
  have hsub : Set.Iic ((p.β + p.γ) / p.α - 1) ⊆ Set.Iio p.ζ :=
    fun _ hx ↦ lt_of_le_of_lt hx hp.beta_add_gamma_div_alpha_sub_one_lt_zeta
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Iic ((p.β + p.γ) / p.α - 1))
    ((continuousOn_upperPotential hp).mono hsub)
    (fun x hx ↦
      (upperPotential_hasDerivAt hp (x := x) (hsub (interior_subset hx))).hasDerivWithinAt)
    fun x hx ↦ ?_
  rw [interior_Iic, Set.mem_Iio] at hx
  have hxζ : x < p.ζ := hx.trans hp.beta_add_gamma_div_alpha_sub_one_lt_zeta
  have hpos : 0 < p.β + p.γ - p.α * (x + 1) := by
    have hlt : x + 1 < (p.β + p.γ) / p.α := by linarith
    linarith [(lt_div_iff₀ p.α_pos).mp hlt]
  exact mul_pos (mul_pos hpos (Real.rpow_pos_of_pos (sub_pos.mpr hxζ) _)) (Real.exp_pos _)

/-- Strict antitonicity of `upperPotential p` on `[(β + γ) / α - 1, ζ)`. -/
theorem strictAntiOn_upperPotential {p : BiochemicalParams} (hp : OscillationRegime p) :
    StrictAntiOn (upperPotential p) (Set.Ico ((p.β + p.γ) / p.α - 1) p.ζ) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ico ((p.β + p.γ) / p.α - 1) p.ζ)
    ((continuousOn_upperPotential hp).mono Set.Ico_subset_Iio_self)
    (fun x hx ↦
      (upperPotential_hasDerivAt hp (x := x) (interior_subset hx).2).hasDerivWithinAt)
    fun x hx ↦ ?_
  rw [interior_Ico, Set.mem_Ioo] at hx
  have hneg : p.β + p.γ - p.α * (x + 1) < 0 := by
    have hlt : (p.β + p.γ) / p.α < x + 1 := by linarith [hx.1]
    linarith [(div_lt_iff₀ p.α_pos).mp hlt]
  exact mul_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos hneg (Real.rpow_pos_of_pos (sub_pos.mpr hx.2) _)) (Real.exp_pos _)

/-- Divergence `Φ₊(x) → -∞` as `x → ζ⁻`. -/
theorem tendsto_upperPotential_nhdsLT_zeta {p : BiochemicalParams} (hp : OscillationRegime p) :
    Tendsto (upperPotential p) (𝓝[<] p.ζ) atBot := by
  set q : ℝ := p.α * (p.ζ + 1)
  set N₁ : ℝ := p.β / p.α - 1
  have hN₁ : N₁ < p.ζ := hp.threshold_chain.2.1.trans hp.threshold_chain.2.2
  have heq : upperPotential p =ᶠ[𝓝[<] p.ζ]
      fun x ↦ upperPotential p N₁ +
        (p.ζ - x) ^ (-q) * (Real.exp (-p.α * x) * (upperBranchC p N₁ x - 1)) := by
    filter_upwards [eventually_mem_nhdsWithin] with x (hx : x < p.ζ)
    have hu : 0 < p.ζ - x := sub_pos.mpr hx
    have hsub := upperBranchC_sub_one_eq hp hN₁ hx
    calc
      upperPotential p x
        = upperPotential p N₁ + (upperPotential p x - upperPotential p N₁) := by ring
      _ = upperPotential p N₁ +
            ((p.ζ - x) ^ (-q) * (p.ζ - x) ^ q) * (Real.exp (-p.α * x) * Real.exp (p.α * x)) *
              (upperPotential p x - upperPotential p N₁) := by
            rw [rpow_neg_mul_rpow hu q, exp_neg_mul_exp_mul p.α x, one_mul, one_mul]
      _ = upperPotential p N₁ +
            (p.ζ - x) ^ (-q) * (Real.exp (-p.α * x) *
              ((p.ζ - x) ^ q * Real.exp (p.α * x) *
                (upperPotential p x - upperPotential p N₁))) := by ring
      _ = upperPotential p N₁ +
            (p.ζ - x) ^ (-q) * (Real.exp (-p.α * x) * (upperBranchC p N₁ x - 1)) := by rw [← hsub]
  refine Tendsto.congr' heq.symm ?_
  have hrpow : Tendsto (fun x : ℝ ↦ (p.ζ - x) ^ (-q)) (𝓝[<] p.ζ) atTop :=
    (tendsto_rpow_neg_nhdsGT_zero p.α_mul_ζ_add_one_pos).comp (tendsto_sub_nhdsLT p.ζ)
  have hexp : Tendsto (fun x : ℝ ↦ Real.exp (-p.α * x)) (𝓝[<] p.ζ)
      (𝓝 (Real.exp (-p.α * p.ζ))) :=
    ((continuous_exp_mul (-p.α)).tendsto p.ζ).mono_left nhdsWithin_le_nhds
  have hC : Tendsto (fun x : ℝ ↦ upperBranchC p N₁ x - 1) (𝓝[<] p.ζ)
      (𝓝 ((p.β + p.γ) / q - 1)) :=
    (tendsto_upperBranchC_nhdsLT_zeta hN₁).sub_const 1
  have hprod : Tendsto (fun x : ℝ ↦ Real.exp (-p.α * x) * (upperBranchC p N₁ x - 1))
      (𝓝[<] p.ζ) (𝓝 (Real.exp (-p.α * p.ζ) * ((p.β + p.γ) / q - 1))) :=
    hexp.mul hC
  have hneg : Real.exp (-p.α * p.ζ) * ((p.β + p.γ) / q - 1) < 0 :=
    mul_neg_of_pos_of_neg (Real.exp_pos _) (sub_neg.mpr hp.2)
  exact tendsto_const_add_atBot (upperPotential p N₁) (hrpow.atTop_mul_neg hneg hprod)

end Potentials

end Papers.arxiv_2603_00779

end
