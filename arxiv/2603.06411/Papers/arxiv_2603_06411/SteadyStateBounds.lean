module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amaury Hayat, Nathan Lichtlé, "Exponential
   stability of the linearized viscous Saint-Venant equations using a quadratic Lyapunov
   function", arXiv:2603.06411 (v1), https://arxiv.org/abs/2603.06411v1, DOI:
   https://doi.org/10.1109/TAC.2025.3644127. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_06411.SteadyStateODE

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Outer Expansion, Duhamel Bounds, and Uniqueness for Steady-State Profiles

This module establishes the auxiliary singular-perturbation estimates and interval uniqueness
arguments used to prove Proposition 2.1 and Equations (6)–(8) in `SteadyState.lean`.

## Main declarations

* `outerSlope`, `outerSlopeDeriv`: outer algebraic manifold `ẑ(y) = 3 μ f̃(y) y / (Q₀ Γ(y))` and
  its derivative `dẑ/dy`.
* `outer_duhamel_bound`: `O(μ²)` interior boundary-layer approximation for `V*_x` (Equation (7)).
* `unique_steadyState_on_Icc`: uniqueness of subcritical `C²` steady states on `[0, L]`.

## Source correspondence

* Appendix C, Equations (55)–(68).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2603_06411

lemma integral_exp_sub_scale_ss {a x : ℝ} (ha : a ≠ 0) :
    ∫ s in (0 : ℝ)..x, Real.exp (-a * (x - s)) = (1 / a) * (1 - Real.exp (-a * x)) := by
  have hd : ∀ s ∈ uIcc (0 : ℝ) x,
      HasDerivAt (fun u ↦ (1 / a) * Real.exp (-a * (x - u))) (Real.exp (-a * (x - s))) s := by
    intro s _
    have hlin : HasDerivAt (fun u ↦ -a * (x - u)) a s := by
      simpa [mul_comm] using
        ((hasDerivAt_id s).const_sub x).const_mul (-a)
    convert (hlin.exp).const_mul (1 / a) using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) 0 x)]
  simp only [sub_self, mul_zero, Real.exp_zero, mul_one, sub_zero]
  ring

lemma nonneg_on_Icc_of_deriv_pos_at_zeros {L : ℝ} (hL : 0 < L)
    {z : ℝ → ℝ} (hz_cd1 : ContDiff ℝ 1 z) (hz0 : z 0 = 0)
    (hpos_zero : ∀ x₀ ∈ Icc (0 : ℝ) L, z x₀ = 0 → 0 < deriv z x₀) :
    ∀ x ∈ Icc (0 : ℝ) L, 0 ≤ z x := by
  have hz_cont : Continuous z := hz_cd1.continuous
  have hdz0 : 0 < deriv z 0 := hpos_zero 0 ⟨le_rfl, hL.le⟩ hz0
  have hd0 : HasDerivAt z (deriv z 0) 0 :=
    (hz_cd1.differentiable one_ne_zero 0).hasDerivAt
  have ht0 : Filter.Tendsto (fun x ↦ (x - 0)⁻¹ * (z x - z 0)) (𝓝[>] 0) (𝓝 (deriv z 0)) :=
    (hasDerivAt_iff_tendsto_slope.mp hd0).mono_left
      (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)
  obtain ⟨δ, hδ, hsub⟩ :=
    Metric.nhdsWithin_basis_ball.eventually_iff.mp (ht0.eventually (lt_mem_nhds hdz0))
  let l₁ := min (L / 2) (δ / 2)
  have hl₁_pos : 0 < l₁ := by positivity
  have hz_pos_init : ∀ x ∈ Ioc (0 : ℝ) l₁, 0 < z x := by
    intro x hx
    have hlt := hsub ⟨by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx.1]
      exact lt_of_le_of_lt hx.2 (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ)), hx.1⟩
    rw [sub_zero, hz0] at hlt
    have hmul := mul_lt_mul_of_pos_left hlt hx.1
    rw [mul_inv_cancel_left₀ hx.1.ne'] at hmul
    linarith
  by_contra hnot
  push Not at hnot
  obtain ⟨x₁, hx₁, hzx₁⟩ := hnot
  have hl₁_lt_x₁ : l₁ < x₁ := by
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hx₁.1 with rfl | hx₁_pos
    · linarith [hz0]
    · linarith [hz_pos_init x₁ ⟨hx₁_pos, hle⟩]
  let S : Set ℝ := {x ∈ Icc l₁ x₁ | z x ≤ 0}
  have hS_closed : IsClosed S := isClosed_Icc.inter (isClosed_le hz_cont continuous_const)
  have hS_bdd : BddBelow S := ⟨l₁, fun x hx ↦ hx.1.1⟩
  have hS_ne : S.Nonempty := ⟨x₁, ⟨hl₁_lt_x₁.le, le_rfl⟩, hzx₁.le⟩
  let x₂ := sInf S
  have hx₂_mem : x₂ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have hx₂_gt_l₁ : l₁ < x₂ := by
    rcases eq_or_lt_of_le hx₂_mem.1.1 with h_eq | hlt
    · exfalso
      have hzl₁ : 0 < z l₁ := hz_pos_init l₁ ⟨hl₁_pos, le_rfl⟩
      linarith [hx₂_mem.2, h_eq ▸ hzl₁]
    · exact hlt
  have hz_pos_Ico : ∀ t ∈ Ico l₁ x₂, 0 < z t := by
    intro t ht
    by_contra hle
    push Not at hle
    have htS : t ∈ S := ⟨⟨ht.1, le_trans ht.2.le hx₂_mem.1.2⟩, hle⟩
    exact not_lt_of_ge (csInf_le hS_bdd htS) ht.2
  have hzx₂_nn : 0 ≤ z x₂ := by
    have hlim : Filter.Tendsto z (𝓝[<] x₂) (𝓝 (z x₂)) :=
      hz_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hev_nn : ∀ᶠ t in 𝓝[<] x₂, 0 ≤ z t := by
      filter_upwards [Ioo_mem_nhdsLT hx₂_gt_l₁] with t ht
      exact (hz_pos_Ico t ⟨ht.1.le, ht.2⟩).le
    exact ge_of_tendsto hlim hev_nn
  have hzx₂ : z x₂ = 0 := le_antisymm hx₂_mem.2 hzx₂_nn
  have hx₂_Icc : x₂ ∈ Icc (0 : ℝ) L :=
    ⟨le_trans hl₁_pos.le hx₂_mem.1.1, le_trans hx₂_mem.1.2 hx₁.2⟩
  have hdzx₂ : 0 < deriv z x₂ := hpos_zero x₂ hx₂_Icc hzx₂
  have hdx₂ : HasDerivAt z (deriv z x₂) x₂ :=
    (hz_cd1.differentiable one_ne_zero x₂).hasDerivAt
  have htx₂ : Filter.Tendsto (fun t ↦ (t - x₂)⁻¹ * (z t - z x₂)) (𝓝[<] x₂) (𝓝 (deriv z x₂)) :=
    (hasDerivAt_iff_tendsto_slope.mp hdx₂).mono_left
      (nhdsWithin_mono x₂ fun _ ht ↦ ne_of_lt ht)
  have hev_left : ∀ᶠ t in 𝓝[<] x₂,
      t ∈ Ioo l₁ x₂ ∧ 0 < (t - x₂)⁻¹ * (z t - z x₂) :=
    Filter.Eventually.and (Ioo_mem_nhdsLT hx₂_gt_l₁) (htx₂.eventually (lt_mem_nhds hdzx₂))
  obtain ⟨t, ht_ioo, ht_slope⟩ := hev_left.exists
  rw [hzx₂, sub_zero] at ht_slope
  have hneg_sub : t - x₂ < 0 := sub_neg.mpr ht_ioo.2
  have hzt_neg : z t < 0 := by
    have hmul := mul_neg_of_neg_of_pos hneg_sub ht_slope
    rw [mul_inv_cancel_left₀ hneg_sub.ne] at hmul
    exact hmul
  linarith [hz_pos_Ico t ⟨ht_ioo.1.le, ht_ioo.2⟩]

lemma extend_positive_C2 {L c_y V₀ : ℝ} (hL : 0 < L) (hc_y : 0 < c_y)
    {y : ℝ → ℝ} (hy_cd2 : ContDiff ℝ 2 y)
    (hy_lb : ∀ x ∈ Icc (0 : ℝ) L, c_y ≤ y x) :
    ∃ y_ext : ℝ → ℝ,
      ContDiff ℝ 2 y_ext ∧
      EqOn y_ext y (Icc (0 : ℝ) L) ∧
      (∀ t : ℝ, min V₀ (c_y / 2) ≤ y_ext t) := by
  let U : Set ℝ := y ⁻¹' Ioi (c_y / 2)
  have hU_open : IsOpen U := isOpen_Ioi.preimage hy_cd2.continuous
  have hIcc_U : Icc (0 : ℝ) L ⊆ U := fun x hx ↦ by
    change c_y / 2 < y x
    linarith [hy_lb x hx]
  obtain ⟨δ, hδ_pos, hthick⟩ := isCompact_Icc.exists_thickening_subset_open hU_open hIcc_U
  let r := min (L / 2) (δ / 3)
  have hr_pos : 0 < r := by positivity
  let χ : ContDiffBump (L / 2) :=
    ⟨L / 2 + r, L / 2 + 2 * r, by linarith, by linarith⟩
  refine ⟨fun t ↦ V₀ + χ t * (y t - V₀), ?_, ?_, ?_⟩
  · exact contDiff_const.add ((χ.contDiff (n := 2)).mul (hy_cd2.sub contDiff_const))
  · intro x hx
    have hx_ball : x ∈ Metric.closedBall (L / 2) χ.rIn := by
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      dsimp [χ]; constructor <;> linarith [hx.1, hx.2]
    simp [χ.one_of_mem_closedBall hx_ball]
  · intro t
    by_cases ht_supp : t ∈ Metric.ball (L / 2) χ.rOut
    · have ht_thick : t ∈ Metric.thickening δ (Icc (0 : ℝ) L) := by
        rw [Metric.mem_thickening_iff]
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht_supp
        dsimp [χ] at ht_supp
        rcases le_total t 0 with ht0 | ht0
        · refine ⟨0, ⟨le_rfl, hL.le⟩, ?_⟩
          rw [Real.dist_eq, sub_zero, abs_of_nonpos ht0]
          have : 2 * r < δ := by
            have : r ≤ δ / 3 := min_le_right _ _
            linarith
          linarith [ht_supp.1]
        · rcases le_total t L with htL | htL
          · exact ⟨t, ⟨ht0, htL⟩, by simpa using hδ_pos⟩
          · refine ⟨L, ⟨hL.le, le_rfl⟩, ?_⟩
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr htL)]
            have : 2 * r < δ := by
              have : r ≤ δ / 3 := min_le_right _ _
              linarith
            linarith [ht_supp.2]
      have hyt : c_y / 2 < y t := hthick ht_thick
      have hχ0 : 0 ≤ χ t := χ.nonneg
      have hχ1 : χ t ≤ 1 := χ.le_one
      dsimp only
      have hconv : V₀ + χ t * (y t - V₀) = (1 - χ t) * V₀ + χ t * y t := by ring
      rw [hconv]
      have hm_le_V₀ : min V₀ (c_y / 2) ≤ V₀ := min_le_left _ _
      have hm_le_cy : min V₀ (c_y / 2) ≤ c_y / 2 := min_le_right _ _
      nlinarith
    · have hχ0 : χ t = 0 := χ.zero_of_le_dist (not_lt.mp ht_supp)
      simp only [hχ0, zero_mul, add_zero]
      exact min_le_left _ _

/-- Outer slow-manifold approximation `ẑ(y) = 3 μ f̃(y) y / (Q₀ Γ(y))` for `V*_x`. -/
def outerSlope (g κ Q₀ μ y : ℝ) : ℝ :=
  3 * μ * reducedFriction κ μ Q₀ y * y / (Q₀ * steadyStateDamping g Q₀ y)

/-- Unfolding lemma for `outerSlope`. -/
theorem outerSlope_def (g κ Q₀ μ y : ℝ) :
    outerSlope g κ Q₀ μ y =
      3 * μ * reducedFriction κ μ Q₀ y * y / (Q₀ * steadyStateDamping g Q₀ y) :=
  rfl

/-- Derivative `dẑ/dy` of the outer slow-manifold approximation `outerSlope`. -/
def outerSlopeDeriv (g κ Q₀ μ y : ℝ) : ℝ :=
  ((3 * μ * κ * (3 * y ^ 2 * (3 * μ * y + κ * Q₀) - y ^ 3 * (3 * μ)) /
      (3 * μ * y + κ * Q₀) ^ 2) * (Q₀ * steadyStateDamping g Q₀ y) -
    (3 * μ * κ * y ^ 3 / (3 * μ * y + κ * Q₀)) * (Q₀ * (-2 * g * Q₀ / y ^ 3 - 1))) /
  (Q₀ * steadyStateDamping g Q₀ y) ^ 2

/-- Unfolding lemma for `outerSlopeDeriv`. -/
theorem outerSlopeDeriv_def (g κ Q₀ μ y : ℝ) :
    outerSlopeDeriv g κ Q₀ μ y =
      ((3 * μ * κ * (3 * y ^ 2 * (3 * μ * y + κ * Q₀) - y ^ 3 * (3 * μ)) /
          (3 * μ * y + κ * Q₀) ^ 2) * (Q₀ * steadyStateDamping g Q₀ y) -
        (3 * μ * κ * y ^ 3 / (3 * μ * y + κ * Q₀)) * (Q₀ * (-2 * g * Q₀ / y ^ 3 - 1))) /
      (Q₀ * steadyStateDamping g Q₀ y) ^ 2 :=
  rfl

lemma hasDerivAt_outerSlope {g κ Q₀ μ y : ℝ}
    (hQ₀ : Q₀ ≠ 0) (hy : y ≠ 0) (hden_f : 3 * μ * y + κ * Q₀ ≠ 0)
    (hΓ : steadyStateDamping g Q₀ y ≠ 0) :
    HasDerivAt (outerSlope g κ Q₀ μ) (outerSlopeDeriv g κ Q₀ μ y) y := by
  let N : ℝ → ℝ := fun u ↦ 3 * μ * κ * u ^ 3 / (3 * μ * u + κ * Q₀)
  let D : ℝ → ℝ := fun u ↦ Q₀ * steadyStateDamping g Q₀ u
  have hdN : HasDerivAt N
      (3 * μ * κ * (3 * y ^ 2 * (3 * μ * y + κ * Q₀) - y ^ 3 * (3 * μ)) /
        (3 * μ * y + κ * Q₀) ^ 2) y := by
    have hnum : HasDerivAt (fun u ↦ 3 * μ * κ * u ^ 3) (3 * μ * κ * (3 * y ^ 2)) y := by
      simpa using ((hasDerivAt_pow 3 y).const_mul (3 * μ * κ))
    have hden : HasDerivAt (fun u ↦ 3 * μ * u + κ * Q₀) (3 * μ) y := by
      simpa using ((hasDerivAt_id y).const_mul (3 * μ)).add_const (κ * Q₀)
    convert HasDerivAt.div hnum hden hden_f using 1
    ring
  have hdD : HasDerivAt D (Q₀ * (-2 * g * Q₀ / y ^ 3 - 1)) y := by
    have heq : D = fun u ↦ Q₀ * (g * Q₀ * (u ^ 2)⁻¹ - u) := by
      ext u; simp [D, steadyStateDamping_def, div_eq_mul_inv]
    rw [heq]
    have hpow : HasDerivAt (fun u ↦ (u ^ 2)⁻¹) (-(2 * y) / (y ^ 2) ^ 2) y := by
      convert HasDerivAt.inv (hasDerivAt_pow 2 y) (pow_ne_zero 2 hy) using 1
      norm_num
    have hterm : HasDerivAt (fun u ↦ g * Q₀ * (u ^ 2)⁻¹ - u)
        (g * Q₀ * (-(2 * y) / (y ^ 2) ^ 2) - 1) y :=
      (hpow.const_mul (g * Q₀)).sub (hasDerivAt_id y)
    convert hterm.const_mul Q₀ using 1
    field_simp [hy]
  have houter_eq : outerSlope g κ Q₀ μ = fun u ↦ N u / D u := by
    ext u; simp [N, D, outerSlope, reducedFriction_def]; ring
  rw [houter_eq]
  exact HasDerivAt.div hdN hdD (mul_ne_zero hQ₀ hΓ)

lemma outerSlopeDeriv_bound {g κ Q₀ c_y ε : ℝ}
    (hg : 0 < g) (hκ : 0 < κ) (hQ₀ : 0 < Q₀) (hc_y : 0 < c_y) (hε : 0 < ε) :
    ∃ C_dz > 0, ∀ μ ∈ Ioo (0 : ℝ) 1, ∀ y : ℝ,
      c_y ≤ y → y ≤ g * Q₀ / c_y ^ 2 → ε ≤ steadyStateDamping g Q₀ y →
      |outerSlopeDeriv g κ Q₀ μ y| ≤ C_dz * μ := by
  let y_hi := g * Q₀ / c_y ^ 2
  let C_num := 3 * y_hi ^ 3 / Q₀
  let C_dnum := 9 * y_hi ^ 2 / Q₀
  let C_den := Q₀ * ε
  let C_dden := Q₀ * (2 * g * Q₀ / c_y ^ 3 + 1)
  let C_dz := (C_dnum * (Q₀ * y_hi) + C_num * C_dden) / C_den ^ 2 + 1
  refine ⟨C_dz, by dsimp [C_dz, C_den, y_hi]; positivity, fun μ hμ y hcy hy_hi hΓ ↦ ?_⟩
  have hy_pos : 0 < y := lt_of_lt_of_le hc_y hcy
  have hμ_pos : 0 < μ := hμ.1
  have hden_f : 0 < 3 * μ * y + κ * Q₀ := by positivity
  have hΓ_pos : 0 < steadyStateDamping g Q₀ y := lt_of_lt_of_le hε hΓ
  have hNy_abs : |3 * μ * κ * y ^ 3 / (3 * μ * y + κ * Q₀)| ≤ C_num * μ := by
    rw [abs_div, abs_of_pos hden_f, abs_of_pos (by positivity)]
    have hden_ge : κ * Q₀ ≤ 3 * μ * y + κ * Q₀ := by linarith [show 0 < 3 * μ * y by positivity]
    calc
      3 * μ * κ * y ^ 3 / (3 * μ * y + κ * Q₀)
        ≤ 3 * μ * κ * y ^ 3 / (κ * Q₀) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
      _ = (3 * y ^ 3 / Q₀) * μ := by field_simp [hκ.ne', hQ₀.ne']
      _ ≤ (3 * y_hi ^ 3 / Q₀) * μ := by gcongr
      _ = C_num * μ := rfl
  have hdNy_abs :
      |3 * μ * κ * (3 * y ^ 2 * (3 * μ * y + κ * Q₀) - y ^ 3 * (3 * μ)) /
        (3 * μ * y + κ * Q₀) ^ 2| ≤ C_dnum * μ := by
    have hnum_pos :
        0 ≤ 3 * μ * κ * (3 * y ^ 2 * (3 * μ * y + κ * Q₀) - y ^ 3 * (3 * μ)) := by
      have : 3 * μ * κ * (3 * y ^ 2 * (3 * μ * y + κ * Q₀) - y ^ 3 * (3 * μ)) =
          3 * μ * κ * (6 * μ * y ^ 3 + 3 * κ * Q₀ * y ^ 2) := by ring
      rw [this]; positivity
    rw [abs_div, abs_of_nonneg hnum_pos, abs_of_pos (sq_pos_of_pos hden_f)]
    have hnum_le :
        3 * μ * κ * (3 * y ^ 2 * (3 * μ * y + κ * Q₀) - y ^ 3 * (3 * μ)) ≤
          9 * μ * κ * y ^ 2 * (3 * μ * y + κ * Q₀) := by
      have hdiff :
          9 * μ * κ * y ^ 2 * (3 * μ * y + κ * Q₀) -
            3 * μ * κ * (3 * y ^ 2 * (3 * μ * y + κ * Q₀) - y ^ 3 * (3 * μ)) =
          3 * μ * κ * (3 * μ * y ^ 3) := by ring
      have : 0 ≤ 3 * μ * κ * (3 * μ * y ^ 3) := by positivity
      linarith
    have hden_ge : κ * Q₀ ≤ 3 * μ * y + κ * Q₀ := by linarith [show 0 < 3 * μ * y by positivity]
    calc
      3 * μ * κ * (3 * y ^ 2 * (3 * μ * y + κ * Q₀) - y ^ 3 * (3 * μ)) /
          (3 * μ * y + κ * Q₀) ^ 2
        ≤ (9 * μ * κ * y ^ 2 * (3 * μ * y + κ * Q₀)) / (3 * μ * y + κ * Q₀) ^ 2 :=
          div_le_div_of_nonneg_right hnum_le (sq_nonneg _)
      _ = 9 * μ * κ * y ^ 2 / (3 * μ * y + κ * Q₀) := by field_simp [hden_f.ne']
      _ ≤ 9 * μ * κ * y ^ 2 / (κ * Q₀) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
      _ = (9 * y ^ 2 / Q₀) * μ := by field_simp [hκ.ne', hQ₀.ne']
      _ ≤ (9 * y_hi ^ 2 / Q₀) * μ := by gcongr
      _ = C_dnum * μ := rfl
  have hDy_ge : C_den ≤ Q₀ * steadyStateDamping g Q₀ y := by
    dsimp [C_den]; exact mul_le_mul_of_nonneg_left hΓ hQ₀.le
  have hDy_le : Q₀ * steadyStateDamping g Q₀ y ≤ Q₀ * y_hi := by
    dsimp [steadyStateDamping_def, y_hi]
    have h1 : g * Q₀ / y ^ 2 ≤ g * Q₀ / c_y ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hc_y) (by nlinarith)
    have : g * Q₀ / y ^ 2 - y ≤ g * Q₀ / c_y ^ 2 := by linarith
    exact mul_le_mul_of_nonneg_left this hQ₀.le
  have hdDy_abs : |Q₀ * (-2 * g * Q₀ / y ^ 3 - 1)| ≤ C_dden := by
    rw [abs_mul, abs_of_pos hQ₀]
    have hdiv : 2 * g * Q₀ / y ^ 3 ≤ 2 * g * Q₀ / c_y ^ 3 :=
      div_le_div_of_nonneg_left (by positivity) (pow_pos hc_y 3) (by gcongr)
    have hneg : -2 * g * Q₀ / y ^ 3 - 1 ≤ 0 := by
      have : 0 ≤ 2 * g * Q₀ / y ^ 3 := by positivity
      have hsub : -2 * g * Q₀ / y ^ 3 - 1 = -(2 * g * Q₀ / y ^ 3) - 1 := by ring
      linarith
    rw [abs_of_nonpos hneg]
    have hflip : -(-2 * g * Q₀ / y ^ 3 - 1) = 2 * g * Q₀ / y ^ 3 + 1 := by ring
    rw [hflip]; dsimp [C_dden]; gcongr
  have hD_sq_pos : 0 < (Q₀ * steadyStateDamping g Q₀ y) ^ 2 :=
    sq_pos_of_pos (mul_pos hQ₀ hΓ_pos)
  dsimp [outerSlopeDeriv]
  rw [abs_div, abs_of_pos hD_sq_pos]
  have hnum_tot :
      |(3 * μ * κ * (3 * y ^ 2 * (3 * μ * y + κ * Q₀) - y ^ 3 * (3 * μ)) /
          (3 * μ * y + κ * Q₀) ^ 2) * (Q₀ * steadyStateDamping g Q₀ y) -
        (3 * μ * κ * y ^ 3 / (3 * μ * y + κ * Q₀)) * (Q₀ * (-2 * g * Q₀ / y ^ 3 - 1))| ≤
      (C_dnum * (Q₀ * y_hi) + C_num * C_dden) * μ := by
    have hD_abs : |Q₀ * steadyStateDamping g Q₀ y| ≤ Q₀ * y_hi := by
      rwa [abs_of_pos (mul_pos hQ₀ hΓ_pos)]
    have hterm1 :
        |(3 * μ * κ * (3 * y ^ 2 * (3 * μ * y + κ * Q₀) - y ^ 3 * (3 * μ)) /
            (3 * μ * y + κ * Q₀) ^ 2) * (Q₀ * steadyStateDamping g Q₀ y)| ≤
          (C_dnum * μ) * (Q₀ * y_hi) := by
      rw [abs_mul]; exact mul_le_mul hdNy_abs hD_abs (abs_nonneg _) (by positivity)
    have hterm2 :
        |(3 * μ * κ * y ^ 3 / (3 * μ * y + κ * Q₀)) * (Q₀ * (-2 * g * Q₀ / y ^ 3 - 1))| ≤
          (C_num * μ) * C_dden := by
      rw [abs_mul]; exact mul_le_mul hNy_abs hdDy_abs (abs_nonneg _) (by positivity)
    calc
      |(3 * μ * κ * (3 * y ^ 2 * (3 * μ * y + κ * Q₀) - y ^ 3 * (3 * μ)) /
          (3 * μ * y + κ * Q₀) ^ 2) * (Q₀ * steadyStateDamping g Q₀ y) -
        (3 * μ * κ * y ^ 3 / (3 * μ * y + κ * Q₀)) * (Q₀ * (-2 * g * Q₀ / y ^ 3 - 1))|
        ≤ |(3 * μ * κ * (3 * y ^ 2 * (3 * μ * y + κ * Q₀) - y ^ 3 * (3 * μ)) /
            (3 * μ * y + κ * Q₀) ^ 2) * (Q₀ * steadyStateDamping g Q₀ y)| +
          |(3 * μ * κ * y ^ 3 / (3 * μ * y + κ * Q₀)) * (Q₀ * (-2 * g * Q₀ / y ^ 3 - 1))| :=
          abs_sub _ _
      _ ≤ (C_dnum * μ) * (Q₀ * y_hi) + (C_num * μ) * C_dden := add_le_add hterm1 hterm2
      _ = (C_dnum * (Q₀ * y_hi) + C_num * C_dden) * μ := by ring
  calc
    |(3 * μ * κ * (3 * y ^ 2 * (3 * μ * y + κ * Q₀) - y ^ 3 * (3 * μ)) /
        (3 * μ * y + κ * Q₀) ^ 2) * (Q₀ * steadyStateDamping g Q₀ y) -
      (3 * μ * κ * y ^ 3 / (3 * μ * y + κ * Q₀)) * (Q₀ * (-2 * g * Q₀ / y ^ 3 - 1))| /
      (Q₀ * steadyStateDamping g Q₀ y) ^ 2
      ≤ ((C_dnum * (Q₀ * y_hi) + C_num * C_dden) * μ) / C_den ^ 2 :=
        div_le_div₀ (by dsimp [C_dnum, C_num, C_dden, y_hi]; positivity) hnum_tot
          (by dsimp [C_den]; positivity) (by gcongr)
    _ ≤ C_dz * μ := by
      dsimp [C_dz]
      have : ((C_dnum * (Q₀ * y_hi) + C_num * C_dden) * μ) / C_den ^ 2 =
          ((C_dnum * (Q₀ * y_hi) + C_num * C_dden) / C_den ^ 2) * μ := by ring
      linarith

lemma duhamel_exp_integral_bound {μ ε C x : ℝ} (hμ : 0 < μ) (hε : 0 < ε)
    (hC : 0 ≤ C) (hx : 0 ≤ x) {Γ F : ℝ → ℝ}
    (hΓ_cont : ContinuousOn Γ (Icc 0 x)) (hF_cont : ContinuousOn F (Icc 0 x))
    (hΓ_ge : ∀ s ∈ Icc (0 : ℝ) x, ε ≤ Γ s) (hF_le : ∀ s ∈ Icc (0 : ℝ) x, |F s| ≤ C) :
    Real.exp (-(1 / (4 * μ)) * ∫ u in (0 : ℝ)..x, Γ u) *
      |∫ s in (0 : ℝ)..x, Real.exp ((1 / (4 * μ)) * ∫ u in (0 : ℝ)..s, Γ u) * F s| ≤
      C * (4 * μ / ε) := by
  let intΓ : ℝ → ℝ := fun s ↦ ∫ u in (0 : ℝ)..s, Γ u
  let E : ℝ → ℝ := fun s ↦ Real.exp ((1 / (4 * μ)) * intΓ s)
  have hΓ_u : ContinuousOn Γ (uIcc 0 x) := by rwa [uIcc_of_le hx]
  have hint_all : IntervalIntegrable Γ volume 0 x := hΓ_u.intervalIntegrable
  have hint_cont : ContinuousOn intΓ (Icc 0 x) := by
    intro s hs
    exact (intervalIntegral.continuousOn_primitive_interval' hint_all
      (by rw [uIcc_of_le hx]; exact ⟨le_rfl, hx⟩)).mono (by rw [uIcc_of_le hx]) s hs
  have hE_cont : ContinuousOn E (Icc 0 x) :=
    Real.continuousOn_exp.comp (continuousOn_const.mul hint_cont) (mapsTo_univ _ _)
  have hEF_u : ContinuousOn (fun s ↦ E s * F s) (uIcc 0 x) := by
    rw [uIcc_of_le hx]; exact hE_cont.mul hF_cont
  have hEC_u : ContinuousOn (fun s ↦ E s * C) (uIcc 0 x) := by
    rw [uIcc_of_le hx]; exact hE_cont.mul continuousOn_const
  have h1 : |∫ s in (0 : ℝ)..x, E s * F s| ≤ ∫ s in (0 : ℝ)..x, E s * C := by
    calc
      |∫ s in (0 : ℝ)..x, E s * F s|
        ≤ ∫ s in (0 : ℝ)..x, |E s * F s| := intervalIntegral.abs_integral_le_integral_abs hx
      _ ≤ ∫ s in (0 : ℝ)..x, E s * C := by
          refine intervalIntegral.integral_mono_on hx hEF_u.abs.intervalIntegrable
            hEC_u.intervalIntegrable fun s hs ↦ ?_
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul_of_nonneg_left (hF_le s hs) (Real.exp_pos _).le
  have h2 : Real.exp (-(1 / (4 * μ)) * intΓ x) * ∫ s in (0 : ℝ)..x, E s * C =
      C * ∫ s in (0 : ℝ)..x, Real.exp (-(1 / (4 * μ)) * (intΓ x - intΓ s)) := by
    have h2a := intervalIntegral.integral_const_mul (μ := volume)
      (Real.exp (-(1 / (4 * μ)) * intΓ x)) (fun s ↦ E s * C) (a := 0) (b := x)
    have h2b := intervalIntegral.integral_const_mul (μ := volume)
      C (fun s ↦ Real.exp (-(1 / (4 * μ)) * (intΓ x - intΓ s))) (a := 0) (b := x)
    rw [← h2a, ← h2b]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp only [E]
    have : Real.exp (-(1 / (4 * μ)) * intΓ x) * (Real.exp ((1 / (4 * μ)) * intΓ s) * C) =
        C * (Real.exp (-(1 / (4 * μ)) * intΓ x) * Real.exp ((1 / (4 * μ)) * intΓ s)) := by ring
    rw [this, ← Real.exp_add]; congr 2; ring
  have h3 : ∫ s in (0 : ℝ)..x, Real.exp (-(1 / (4 * μ)) * (intΓ x - intΓ s)) ≤
      ∫ s in (0 : ℝ)..x, Real.exp (-(ε / (4 * μ)) * (x - s)) := by
    have hE_diff_u :
        ContinuousOn (fun s ↦ Real.exp (-(1 / (4 * μ)) * (intΓ x - intΓ s))) (uIcc 0 x) := by
      rw [uIcc_of_le hx]
      exact Real.continuousOn_exp.comp
        (continuousOn_const.mul (continuousOn_const.sub hint_cont)) (mapsTo_univ _ _)
    refine intervalIntegral.integral_mono_on hx hE_diff_u.intervalIntegrable
      (Continuous.intervalIntegrable (by fun_prop) 0 x) fun s hs ↦ ?_
    rw [Real.exp_le_exp]
    have hint_diff : intΓ x - intΓ s = ∫ u in s..x, Γ u := by
      have h0s : IntervalIntegrable Γ volume 0 s := hint_all.mono_set (by
        rw [uIcc_of_le hx, uIcc_of_le hs.1]; exact Icc_subset_Icc le_rfl hs.2)
      have hsx : IntervalIntegrable Γ volume s x := hint_all.mono_set (by
        rw [uIcc_of_le hx, uIcc_of_le hs.2]; exact Icc_subset_Icc hs.1 le_rfl)
      have hadd := intervalIntegral.integral_add_adjacent_intervals h0s hsx
      simp only [intΓ]; linarith
    rw [hint_diff]
    have hΓ_ge_int : ε * (x - s) ≤ ∫ u in s..x, Γ u := by
      have hconst : ∫ _ in s..x, ε = ε * (x - s) := by simp [smul_eq_mul, mul_comm]
      have hsx : IntervalIntegrable Γ volume s x := hint_all.mono_set (by
        rw [uIcc_of_le hx, uIcc_of_le hs.2]; exact Icc_subset_Icc hs.1 le_rfl)
      rw [← hconst]
      exact intervalIntegral.integral_mono_on (μ := volume) hs.2 intervalIntegrable_const hsx
        fun u hu ↦ hΓ_ge u ⟨le_trans hs.1 hu.1, hu.2⟩
    have hdiv : -(ε / (4 * μ)) * (x - s) = -(1 / (4 * μ)) * (ε * (x - s)) := by ring
    rw [hdiv]
    nlinarith [show (0 : ℝ) < 1 / (4 * μ) by positivity]
  have hint_eval := integral_exp_sub_scale_ss (a := ε / (4 * μ)) (x := x) (by positivity)
  have hexp_b : (1 / (ε / (4 * μ))) * (1 - Real.exp (-(ε / (4 * μ)) * x)) ≤ 4 * μ / ε := by
    have h_e : 1 - Real.exp (-(ε / (4 * μ)) * x) ≤ 1 := by
      linarith [Real.exp_pos (-(ε / (4 * μ)) * x)]
    have h_f : 1 / (ε / (4 * μ)) = 4 * μ / ε := by field_simp
    rw [h_f]; nlinarith [show (0 : ℝ) ≤ 4 * μ / ε by positivity]
  calc
    Real.exp (-(1 / (4 * μ)) * intΓ x) * |∫ s in (0 : ℝ)..x, E s * F s|
      ≤ Real.exp (-(1 / (4 * μ)) * intΓ x) * ∫ s in (0 : ℝ)..x, E s * C :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = C * ∫ s in (0 : ℝ)..x, Real.exp (-(1 / (4 * μ)) * (intΓ x - intΓ s)) := h2
    _ ≤ C * ∫ s in (0 : ℝ)..x, Real.exp (-(ε / (4 * μ)) * (x - s)) :=
        mul_le_mul_of_nonneg_left h3 hC
    _ ≤ C * (4 * μ / ε) := by rw [hint_eval]; exact mul_le_mul_of_nonneg_left hexp_b hC

/-- Duhamel outer slow-manifold estimate (Equation (7)) on `[0, L]`. -/
lemma outer_duhamel_bound {L g κ Q₀ c_y ε C_z1 : ℝ}
    (hg : 0 < g) (hκ : 0 < κ) (hQ₀ : 0 < Q₀) (hc_y : 0 < c_y) (hε : 0 < ε)
    (hC_z1_pos : 0 < C_z1) :
    ∃ C_Vx2 > 0, ∀ μ ∈ Ioo (0 : ℝ) 1, ∀ y z : ℝ → ℝ,
      ContDiff ℝ 2 y → ContDiff ℝ 1 z →
      (∀ t : ℝ, 0 < y t) → z 0 = 0 →
      (∀ x ∈ Icc (0 : ℝ) L,
        c_y ≤ y x ∧ y x ≤ g * Q₀ / c_y ^ 2 ∧
        ε ≤ steadyStateDamping g Q₀ (y x) ∧
        |z x| ≤ C_z1 * μ) →
      (∀ x ∈ Icc (0 : ℝ) L,
        deriv y x = z x ∧
        μ * deriv z x =
          z x * (y x - g * Q₀ / y x ^ 2) / 4 +
          3 * μ * reducedFriction κ μ Q₀ (y x) * y x / (4 * Q₀) +
          μ * z x ^ 2 / y x) →
      ∀ x ∈ Icc (0 : ℝ) L,
        |z x - (outerSlope g κ Q₀ μ (y x) -
          outerSlope g κ Q₀ μ (y 0) *
            Real.exp (-(1 / (4 * μ)) * ∫ s in (0 : ℝ)..x, steadyStateDamping g Q₀ (y s)))| ≤
          C_Vx2 * μ ^ 2 := by
  obtain ⟨C_dz, hC_dz_pos, hdz_bound⟩ := outerSlopeDeriv_bound hg hκ hQ₀ hc_y hε
  let C_R := C_z1 ^ 2 / c_y + C_dz * C_z1
  let C_Vx2 := 4 * C_R / ε + 1
  refine ⟨C_Vx2, by dsimp [C_Vx2, C_R]; positivity,
    fun μ hμ y z hy_cd2 hz_cd1 hy_all_pos hz0 hbounds hode x hx ↦ ?_⟩
  have hμ_pos : 0 < μ := hμ.1
  let Γ : ℝ → ℝ := fun t ↦ steadyStateDamping g Q₀ (y t)
  let zhat : ℝ → ℝ := fun t ↦ outerSlope g κ Q₀ μ (y t)
  let dzhat : ℝ → ℝ := fun t ↦ outerSlopeDeriv g κ Q₀ μ (y t) * z t
  let w : ℝ → ℝ := fun t ↦ z t - zhat t
  let R : ℝ → ℝ := fun t ↦ z t ^ 2 / y t - dzhat t
  let intΓ : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, Γ s
  let E : ℝ → ℝ := fun t ↦ Real.exp ((1 / (4 * μ)) * intΓ t)
  have hΓ_cont : Continuous Γ := by
    refine Continuous.sub ?_ hy_cd2.continuous
    exact continuous_const.div (hy_cd2.continuous.pow 2) (fun t ↦ pow_ne_zero 2 (hy_all_pos t).ne')
  have hintΓ_deriv : ∀ t : ℝ, HasDerivAt intΓ (Γ t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hΓ_cont.intervalIntegrable 0 t)
      (hΓ_cont.stronglyMeasurableAtFilter _ _) hΓ_cont.continuousAt
  have hint_cont : Continuous intΓ :=
    continuous_iff_continuousAt.mpr fun t ↦ (hintΓ_deriv t).continuousAt
  have hE_cont : Continuous E := Real.continuous_exp.comp (continuous_const.mul hint_cont)
  have hzhat_hasDeriv : ∀ t ∈ Icc (0 : ℝ) L, HasDerivAt zhat (dzhat t) t := by
    intro t ht
    have hy_pos : 0 < y t := lt_of_lt_of_le hc_y (hbounds t ht).1
    have hden_f : 3 * μ * y t + κ * Q₀ ≠ 0 := by positivity
    have hΓ_pos : 0 < steadyStateDamping g Q₀ (y t) := lt_of_lt_of_le hε (hbounds t ht).2.2.1
    have hd_out := hasDerivAt_outerSlope (g := g) (κ := κ) (μ := μ)
      hQ₀.ne' hy_pos.ne' hden_f hΓ_pos.ne'
    have hdy : HasDerivAt y (z t) t := by
      rw [← (hode t ht).1]
      exact (hy_cd2.differentiable two_ne_zero t).hasDerivAt
    exact hd_out.comp t hdy
  have hw_hasDeriv : ∀ t ∈ Icc (0 : ℝ) L,
      HasDerivAt w (-(1 / (4 * μ)) * Γ t * w t + R t) t := by
    intro t ht
    have hdz : HasDerivAt z (deriv z t) t :=
      (hz_cd1.differentiable one_ne_zero t).hasDerivAt
    have hdz_eq : deriv z t = -(1 / (4 * μ)) * Γ t * w t + z t ^ 2 / y t := by
      have hode_t := (hode t ht).2
      have hy_pos : 0 < y t := lt_of_lt_of_le hc_y (hbounds t ht).1
      have hΓ_pos : 0 < Γ t := lt_of_lt_of_le hε (hbounds t ht).2.2.1
      have hΓ_zhat :
          -(1 / (4 * μ)) * Γ t * (z t - zhat t) =
            z t * (y t - g * Q₀ / y t ^ 2) / (4 * μ) +
              3 * reducedFriction κ μ Q₀ (y t) * y t / (4 * Q₀) := by
        have h1 : Γ t * zhat t = 3 * μ * reducedFriction κ μ Q₀ (y t) * y t / Q₀ := by
          dsimp [zhat, outerSlope]
          change Γ t * (3 * μ * reducedFriction κ μ Q₀ (y t) * y t / (Q₀ * Γ t)) = _
          field_simp [hQ₀.ne', hΓ_pos.ne']
        have h2 : -(1 / (4 * μ)) * Γ t * (z t - zhat t) =
            -(Γ t * z t) / (4 * μ) + (Γ t * zhat t) / (4 * μ) := by ring
        rw [h2, h1]
        dsimp [Γ, steadyStateDamping_def]
        field_simp [hμ_pos.ne', hQ₀.ne']
        ring
      have hmul : μ * deriv z t =
          μ * (-(1 / (4 * μ)) * Γ t * w t + z t ^ 2 / y t) := by
        dsimp [w]
        rw [hode_t, hΓ_zhat]
        field_simp [hμ_pos.ne', hy_pos.ne', hQ₀.ne']
      exact mul_left_cancel₀ hμ_pos.ne' hmul
    convert hdz.sub (hzhat_hasDeriv t ht) using 1
    rw [hdz_eq]
    dsimp [R]
    ring
  have hE_deriv : ∀ t ∈ Icc (0 : ℝ) L,
      HasDerivAt (fun s ↦ E s * w s) (E t * R t) t := by
    intro t ht
    have hE1 : HasDerivAt E (E t * ((1 / (4 * μ)) * Γ t)) t :=
      ((hintΓ_deriv t).const_mul (1 / (4 * μ))).exp
    convert hE1.mul (hw_hasDeriv t ht) using 1
    ring
  have hR_cont : ContinuousOn R (Icc 0 L) := by
    have hy_cont : Continuous y := hy_cd2.continuous
    have hz_cont : Continuous z := hz_cd1.continuous
    have hdzhat_cont : ContinuousOn dzhat (Icc 0 L) := by
      intro t ht
      have hy_pos : 0 < y t := lt_of_lt_of_le hc_y (hbounds t ht).1
      have hden_f : 3 * μ * y t + κ * Q₀ ≠ 0 := by positivity
      have hΓ_pos : 0 < Γ t := lt_of_lt_of_le hε (hbounds t ht).2.2.1
      have hca : ContinuousAt (outerSlopeDeriv g κ Q₀ μ) (y t) := by
        unfold outerSlopeDeriv
        simp only [steadyStateDamping_def]
        refine ContinuousAt.div ?_ ?_ (pow_ne_zero 2 (mul_ne_zero hQ₀.ne' hΓ_pos.ne'))
        · refine ContinuousAt.sub ?_ ?_
          · refine ContinuousAt.mul ?_ ?_
            · refine ContinuousAt.div ?_ ?_ (pow_ne_zero 2 hden_f)
              · fun_prop
              · exact (((continuousAt_id.const_mul (3 * μ)).add continuousAt_const).pow 2)
            · exact continuousAt_const.mul
                ((continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hy_pos.ne')).sub
                  continuousAt_id)
          · refine ContinuousAt.mul ?_ ?_
            · refine ContinuousAt.div ?_ ?_ hden_f
              · fun_prop
              · exact (continuousAt_id.const_mul (3 * μ)).add continuousAt_const
            · exact continuousAt_const.mul
                ((continuousAt_const.div (continuousAt_id.pow 3) (pow_ne_zero 3 hy_pos.ne')).sub
                  continuousAt_const)
        · exact (continuousAt_const.mul
            ((continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hy_pos.ne')).sub
              continuousAt_id)).pow 2
      exact (hca.comp_continuousWithinAt hy_cont.continuousAt.continuousWithinAt).mul
        hz_cont.continuousAt.continuousWithinAt
    intro t ht
    have hy_pos : 0 < y t := lt_of_lt_of_le hc_y (hbounds t ht).1
    exact ((hz_cont.continuousAt.pow 2).div hy_cont.continuousAt hy_pos.ne').continuousWithinAt.sub
      (hdzhat_cont t ht)
  have hER_cont : ContinuousOn (fun s ↦ E s * R s) (Icc 0 L) := hE_cont.continuousOn.mul hR_cont
  have hsub_x : uIcc 0 x ⊆ Icc 0 L := by
    rw [uIcc_of_le hx.1]; exact Icc_subset_Icc le_rfl hx.2
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs ↦ hE_deriv s (hsub_x hs)) (hER_cont.mono hsub_x).intervalIntegrable
  have hE0 : E 0 = 1 := by simp [E, intΓ]
  have hw0 : w 0 = -zhat 0 := by simp [w, hz0]
  have hR_bound : ∀ s ∈ Icc (0 : ℝ) x, |R s| ≤ C_R * μ ^ 2 := by
    intro s hs
    have hsL : s ∈ Icc (0 : ℝ) L := ⟨hs.1, le_trans hs.2 hx.2⟩
    obtain ⟨hcy_s, hyhi_s, hΓ_s, hz_s⟩ := hbounds s hsL
    have h1 : |z s ^ 2 / y s| ≤ (C_z1 ^ 2 / c_y) * μ ^ 2 := by
      have hy_pos : 0 < y s := lt_of_lt_of_le hc_y hcy_s
      rw [abs_div, abs_of_pos hy_pos, abs_pow]
      have hz_sq : |z s| ^ 2 ≤ (C_z1 * μ) ^ 2 := by nlinarith [abs_nonneg (z s)]
      calc
        |z s| ^ 2 / y s ≤ (C_z1 * μ) ^ 2 / c_y :=
          div_le_div₀ (sq_nonneg _) hz_sq hc_y hcy_s
        _ = (C_z1 ^ 2 / c_y) * μ ^ 2 := by ring
    have h2 : |dzhat s| ≤ (C_dz * C_z1) * μ ^ 2 := by
      dsimp [dzhat]
      rw [abs_mul]
      have hdz_s := hdz_bound μ hμ (y s) hcy_s hyhi_s hΓ_s
      calc
        |outerSlopeDeriv g κ Q₀ μ (y s)| * |z s| ≤ (C_dz * μ) * (C_z1 * μ) := by gcongr
        _ = (C_dz * C_z1) * μ ^ 2 := by ring
    calc
      |R s| ≤ |z s ^ 2 / y s| + |dzhat s| := abs_sub _ _
      _ ≤ (C_z1 ^ 2 / c_y) * μ ^ 2 + (C_dz * C_z1) * μ ^ 2 := add_le_add h1 h2
      _ = C_R * μ ^ 2 := by dsimp [C_R]; ring
  have hw_eq : w x + zhat 0 * Real.exp (-(1 / (4 * μ)) * intΓ x) =
      Real.exp (-(1 / (4 * μ)) * intΓ x) * ∫ s in (0 : ℝ)..x, E s * R s := by
    have hmul := congr_arg (fun u ↦ Real.exp (-(1 / (4 * μ)) * intΓ x) * u) hftc
    rw [hE0, hw0] at hmul
    simp only [E, R] at hmul ⊢
    have hexp_cancel :
        Real.exp (-(1 / (4 * μ)) * intΓ x) * Real.exp ((1 / (4 * μ)) * intΓ x) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    calc
      w x + zhat 0 * Real.exp (-(1 / (4 * μ)) * intΓ x)
        = (Real.exp (-(1 / (4 * μ)) * intΓ x) * Real.exp ((1 / (4 * μ)) * intΓ x)) * w x +
            zhat 0 * Real.exp (-(1 / (4 * μ)) * intΓ x) := by rw [hexp_cancel, one_mul]
      _ = Real.exp (-(1 / (4 * μ)) * intΓ x) *
            (Real.exp ((1 / (4 * μ)) * intΓ x) * w x - 1 * (-zhat 0)) := by ring
      _ = Real.exp (-(1 / (4 * μ)) * intΓ x) *
            ∫ s in (0 : ℝ)..x, Real.exp ((1 / (4 * μ)) * intΓ s) * (z s ^ 2 / y s - dzhat s) :=
          hmul.symm
  have h_lhs : z x - (zhat x - zhat 0 * Real.exp (-(1 / (4 * μ)) * intΓ x)) =
      w x + zhat 0 * Real.exp (-(1 / (4 * μ)) * intΓ x) := by
    dsimp [w]; ring
  rw [h_lhs, hw_eq, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hint_abs := duhamel_exp_integral_bound hμ_pos hε (by dsimp [C_R]; positivity) hx.1
    hΓ_cont.continuousOn (hR_cont.mono (Icc_subset_Icc le_rfl hx.2))
    (fun s hs ↦ (hbounds s ⟨hs.1, le_trans hs.2 hx.2⟩).2.2.1) hR_bound
  calc
    Real.exp (-(1 / (4 * μ)) * intΓ x) * |∫ s in (0 : ℝ)..x, E s * R s|
      ≤ C_R * μ ^ 2 * (4 * μ / ε) := hint_abs
    _ = (4 * C_R / ε) * μ * μ ^ 2 := by ring
    _ ≤ (4 * C_R / ε) * 1 * μ ^ 2 := by gcongr; exact hμ.2.le
    _ ≤ C_Vx2 * μ ^ 2 := by dsimp [C_Vx2]; nlinarith [sq_nonneg μ]

/-- Uniqueness of subcritical `C²` steady-state profiles `(H*, V*)` on `[0, L]` matching the
constructed invariant-region trajectory. -/
lemma unique_steadyState_on_Icc
    {L g κ μ H₀ V₀ C₁ : ℝ} (hL : 0 < L) (hg : 0 < g) (hκ : 0 < κ)
    (hH₀ : 0 < H₀) (hV₀ : 0 < V₀) (hsub₀ : IsSubcritical g H₀ V₀)
    (hμ_pos : 0 < μ) (hC1_pos : 0 < C₁)
    (hC1_ge : 3 * (g * (H₀ * V₀) / (V₀ / 4) ^ 2) ^ 3 / (4 * (H₀ * V₀) ^ 2) + 1 / (V₀ / 4) ≤ C₁)
    (hμV : (4 * C₁ * L / ((g * H₀ - V₀ ^ 2) / (3 * V₀)) + 1) * μ ≤ V₀ / 2)
    (hμ_dz : (4 * C₁ / ((g * H₀ - V₀ ^ 2) / (3 * V₀))) * μ ≤ 1 / 2)
    (hμ_Γ : (2 * g * (H₀ * V₀) * (3 * V₀) / (V₀ / 2) ^ 4 + 1) *
      ((4 * C₁ * L / ((g * H₀ - V₀ ^ 2) / (3 * V₀)) + 1) * μ) ≤
      ((g * H₀ - V₀ ^ 2) / (3 * V₀)) / 2)
    {Hstar Vstar H' V' : ℝ → ℝ}
    (hSteady : IsSteadyState L g κ μ Hstar Vstar)
    (hH0 : Hstar 0 = H₀) (hV0 : Vstar 0 = V₀)
    (hV_pos_all : ∀ x ∈ Icc (0 : ℝ) L, 0 < Vstar x)
    (hyz_uniq : ∀ y' z' : ℝ → ℝ,
      ContDiff ℝ 2 y' → ContDiff ℝ 1 z' → y' 0 = V₀ → z' 0 = 0 →
      (∀ x ∈ Icc (0 : ℝ) L,
        (y' x, z' x) ∈ invariantDomain g (H₀ * V₀) (V₀ / 4) 1
          ((g * H₀ - V₀ ^ 2) / (3 * V₀))) →
      (∀ x ∈ Icc (0 : ℝ) L,
        deriv y' x = z' x ∧
        μ * deriv z' x =
          z' x * (y' x - g * (H₀ * V₀) / y' x ^ 2) / 4 +
          3 * μ * reducedFriction κ μ (H₀ * V₀) (y' x) * y' x / (4 * (H₀ * V₀)) +
          μ * z' x ^ 2 / y' x) →
      EqOn y' Vstar (Icc (0 : ℝ) L) ∧ EqOn z' (deriv Vstar) (Icc (0 : ℝ) L))
    (hSteady' : IsSteadyState L g κ μ H' V')
    (hH'0 : H' 0 = H₀) (hV'0 : V' 0 = V₀) (hdV'0 : deriv V' 0 = 0) :
    EqOn H' Hstar (Icc (0 : ℝ) L) ∧ EqOn V' Vstar (Icc (0 : ℝ) L) := by
  let Q₀ := H₀ * V₀
  have hQ₀ : 0 < Q₀ := mul_pos hH₀ hV₀
  let c_y := V₀ / 4
  let C_z : ℝ := 1
  let ε := (g * H₀ - V₀ ^ 2) / (3 * V₀)
  let C_V := 4 * C₁ * L / ε + 1
  let L_Γ := 2 * g * Q₀ * (3 * V₀) / (V₀ / 2) ^ 4 + 1
  let y_hi := g * Q₀ / c_y ^ 2
  rw [isSubcritical_iff] at hsub₀
  have hc_y : 0 < c_y := by dsimp [c_y]; positivity
  have hε : 0 < ε := by dsimp [ε]; exact div_pos (sub_pos.mpr hsub₀) (by positivity)
  have hΓ0 : 2 * ε < g * Q₀ / V₀ ^ 2 - V₀ := by
    have h1 : g * Q₀ / V₀ ^ 2 - V₀ = (g * H₀ - V₀ ^ 2) / V₀ := by dsimp [Q₀]; field_simp
    rw [h1]; dsimp [ε]; rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) hV₀]
    nlinarith [sub_pos.mpr hsub₀]
  obtain ⟨hH'_cd2, hV'_cd2, hHV'_pos, hQ'_deriv, hMom'⟩ := hSteady'
  have hHV_prod : ∀ x ∈ Icc (0 : ℝ) L, Hstar x * Vstar x = Q₀ := by
    obtain ⟨hH_cd2, hV_cd2, _, hQ_deriv, _⟩ := hSteady
    have hprod_cd1 : ContDiff ℝ 1 (fun s ↦ Hstar s * Vstar s) :=
      (hH_cd2.of_le one_le_two).mul (hV_cd2.of_le one_le_two)
    intro x hx
    have hconst := (convex_Icc (0 : ℝ) L).is_const_of_fderivWithin_eq_zero
      (fun u _ ↦ (hprod_cd1.differentiable one_ne_zero u).differentiableWithinAt)
      (fun u hu ↦ by
        have hd := (hprod_cd1.differentiable one_ne_zero u).hasDerivAt.hasFDerivAt
        rw [hd.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc hL u hu), hQ_deriv u hu]
        ext; simp)
      hx ⟨le_rfl, hL.le⟩
    rw [hconst, hH0, hV0]
  have hQ'_const : ∀ x ∈ Icc (0 : ℝ) L, H' x * V' x = Q₀ := by
    have hprod_cd1 : ContDiff ℝ 1 (fun s ↦ H' s * V' s) :=
      (hH'_cd2.of_le one_le_two).mul (hV'_cd2.of_le one_le_two)
    intro x hx
    have hconst := (convex_Icc (0 : ℝ) L).is_const_of_fderivWithin_eq_zero
      (fun u _ ↦ (hprod_cd1.differentiable one_ne_zero u).differentiableWithinAt)
      (fun u hu ↦ by
        have hd := (hprod_cd1.differentiable one_ne_zero u).hasDerivAt.hasFDerivAt
        rw [hd.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc hL u hu), hQ'_deriv u hu]
        ext; simp)
      hx ⟨le_rfl, hL.le⟩
    rw [hconst, hH'0, hV'0]
  have hV'_ode : ∀ x ∈ Icc (0 : ℝ) L,
      μ * deriv (deriv V') x =
        deriv V' x * (V' x - g * Q₀ / V' x ^ 2) / 4 +
        3 * μ * reducedFriction κ μ Q₀ (V' x) * V' x / (4 * Q₀) +
        μ * deriv V' x ^ 2 / V' x := by
    intro x hx
    have hV'_pos : 0 < V' x := (hHV'_pos x hx).2
    have hH'_eq : H' x = Q₀ / V' x := by
      have := hQ'_const x hx; field_simp [hV'_pos.ne'] at this ⊢; linarith
    have hdH'_eq : deriv H' x = -Q₀ * deriv V' x / V' x ^ 2 := by
      have hd_prod : HasDerivAt (fun s ↦ H' s * V' s)
          (deriv H' x * V' x + H' x * deriv V' x) x :=
        ((hH'_cd2.differentiable two_ne_zero x).hasDerivAt).mul
          ((hV'_cd2.differentiable two_ne_zero x).hasDerivAt)
      have h0 : deriv H' x * V' x + H' x * deriv V' x = 0 := by
        rw [← hd_prod.deriv, hQ'_deriv x hx]
      rw [hH'_eq] at h0; field_simp [hV'_pos.ne'] at h0 ⊢; linarith
    have hHV'_deriv : deriv (fun s ↦ H' s * deriv V' s) x =
        deriv H' x * deriv V' x + H' x * deriv (deriv V') x :=
      (((hH'_cd2.differentiable two_ne_zero x).hasDerivAt).mul
        ((((contDiff_succ_iff_deriv (n := 1)).mp hV'_cd2).2.2.differentiable
          one_ne_zero x).hasDerivAt)).deriv
    have hmom_x := hMom' x hx
    rw [hHV'_deriv, hdH'_eq] at hmom_x
    have hf_rel : frictionTerm κ μ (H' x) (V' x) = 3 * μ * reducedFriction κ μ Q₀ (V' x) := by
      rw [hH'_eq]; exact frictionTerm_div_eq_mul_reducedFriction hμ_pos.ne' hV'_pos.ne'
    rw [hf_rel, hH'_eq] at hmom_x
    have hmul : 1 / 4 * (V' x * deriv V' x + g * (-Q₀ * deriv V' x / V' x ^ 2) +
        3 * μ * reducedFriction κ μ Q₀ (V' x) / (Q₀ / V' x) -
        4 * μ * ((-Q₀ * deriv V' x / V' x ^ 2) * deriv V' x +
          Q₀ / V' x * deriv (deriv V') x) / (Q₀ / V' x)) = 0 := by
      have hlin : V' x * deriv V' x + g * (-Q₀ * deriv V' x / V' x ^ 2) +
          3 * μ * reducedFriction κ μ Q₀ (V' x) / (Q₀ / V' x) -
          4 * μ * ((-Q₀ * deriv V' x / V' x ^ 2) * deriv V' x +
            Q₀ / V' x * deriv (deriv V') x) / (Q₀ / V' x) = 0 := by
        convert hmom_x using 2; ring
      rw [hlin, mul_zero]
    have h_alg : 1 / 4 * (V' x * deriv V' x + g * (-Q₀ * deriv V' x / V' x ^ 2) +
        3 * μ * reducedFriction κ μ Q₀ (V' x) / (Q₀ / V' x) -
        4 * μ * ((-Q₀ * deriv V' x / V' x ^ 2) * deriv V' x +
          Q₀ / V' x * deriv (deriv V') x) / (Q₀ / V' x)) =
        (deriv V' x * (V' x - g * Q₀ / V' x ^ 2) / 4 +
          3 * μ * reducedFriction κ μ Q₀ (V' x) * V' x / (4 * Q₀) +
          μ * deriv V' x ^ 2 / V' x) - μ * deriv (deriv V') x := by
      field_simp [hμ_pos.ne', hV'_pos.ne', hQ₀.ne']; ring
    rw [h_alg] at hmul; linarith
  let P : ℝ → Prop := fun t ↦
    c_y ≤ V' t ∧ ε ≤ g * Q₀ / V' t ^ 2 - V' t ∧ |deriv V' t| ≤ C_z
  have h_apriori_dz : ∀ t ∈ Icc (0 : ℝ) L,
      (∀ r ∈ Icc (0 : ℝ) t, P r) →
      ∀ r ∈ Icc (0 : ℝ) t, |deriv V' r| ≤ (4 * C₁ / ε) * μ := by
    intro t ht hinv_t r hr
    let V'_safe : ℝ → ℝ := fun s ↦ max (V' s) (c_y / 2)
    let Γ' : ℝ → ℝ := fun s ↦ steadyStateDamping g Q₀ (V'_safe s)
    let intΓ' : ℝ → ℝ := fun s ↦ ∫ u in (0 : ℝ)..s, Γ' u
    let E' : ℝ → ℝ := fun s ↦ Real.exp ((1 / (4 * μ)) * intΓ' s)
    let src' : ℝ → ℝ := fun s ↦
      3 * reducedFriction κ μ Q₀ (V' s) * V' s / (4 * Q₀) + deriv V' s ^ 2 / V' s
    have hVsafe_eq : ∀ s ∈ Icc (0 : ℝ) t, V'_safe s = V' s := fun s hs ↦
      max_eq_left (by linarith [(hinv_t s hs).1])
    have hΓ'_eq : ∀ s ∈ Icc (0 : ℝ) t, Γ' s = steadyStateDamping g Q₀ (V' s) := fun s hs ↦ by
      dsimp [Γ']; rw [hVsafe_eq s hs]
    have hVsafe_cont : Continuous V'_safe := hV'_cd2.continuous.max continuous_const
    have hVsafe_pos : ∀ s : ℝ, 0 < V'_safe s := fun s ↦
      lt_of_lt_of_le (half_pos hc_y) (le_max_right _ _)
    have hΓ'_cont : Continuous Γ' := by
      dsimp [Γ', steadyStateDamping_def]
      exact (continuous_const.div (hVsafe_cont.pow 2)
        (fun s ↦ pow_ne_zero 2 (hVsafe_pos s).ne')).sub hVsafe_cont
    have hintΓ'_deriv : ∀ s : ℝ, HasDerivAt intΓ' (Γ' s) s := fun s ↦
      intervalIntegral.integral_hasDerivAt_right (hΓ'_cont.intervalIntegrable 0 s)
        (hΓ'_cont.stronglyMeasurableAtFilter _ _) hΓ'_cont.continuousAt
    have hintΓ'_cont : Continuous intΓ' :=
      continuous_iff_continuousAt.mpr fun s ↦ (hintΓ'_deriv s).continuousAt
    have hE'_deriv : ∀ s ∈ Icc (0 : ℝ) r,
        HasDerivAt (fun u ↦ E' u * deriv V' u) (E' s * src' s) s := by
      intro s hs
      have hs_t : s ∈ Icc (0 : ℝ) t := ⟨hs.1, le_trans hs.2 hr.2⟩
      have hs_L : s ∈ Icc (0 : ℝ) L := ⟨hs.1, le_trans hs_t.2 ht.2⟩
      have hE1 : HasDerivAt E' (E' s * ((1 / (4 * μ)) * Γ' s)) s :=
        ((hintΓ'_deriv s).const_mul (1 / (4 * μ))).exp
      have hdz : HasDerivAt (deriv V') (deriv (deriv V') s) s :=
        (((contDiff_succ_iff_deriv (n := 1)).mp hV'_cd2).2.2.differentiable
          one_ne_zero s).hasDerivAt
      have hdz_eq : deriv (deriv V') s = -(1 / (4 * μ)) * Γ' s * deriv V' s + src' s := by
        have hode_s := hV'_ode s hs_L
        have hVs_pos : 0 < V' s := lt_of_lt_of_le hc_y (hinv_t s hs_t).1
        rw [hΓ'_eq s hs_t]
        have hmul : μ * deriv (deriv V') s =
            μ * (-(1 / (4 * μ)) * steadyStateDamping g Q₀ (V' s) * deriv V' s + src' s) := by
          rw [hode_s]; dsimp [src', steadyStateDamping_def]
          field_simp [hμ_pos.ne', hVs_pos.ne', hQ₀.ne']; ring
        exact mul_left_cancel₀ hμ_pos.ne' hmul
      convert hE1.mul hdz using 1; rw [hdz_eq]; ring
    have hsrc_c : ContinuousOn src' (Icc 0 r) := by
      intro s hs
      have hVs : 0 < V' s := lt_of_lt_of_le hc_y (hinv_t s ⟨hs.1, le_trans hs.2 hr.2⟩).1
      have hden : 3 * μ * V' s + κ * Q₀ ≠ 0 := by positivity
      simp only [src', reducedFriction_def]
      refine ContinuousAt.continuousWithinAt (ContinuousAt.add ?_ ?_)
      · refine ContinuousAt.div ?_ continuousAt_const (by positivity)
        refine ContinuousAt.mul ?_ hV'_cd2.continuous.continuousAt
        refine ContinuousAt.mul continuousAt_const ?_
        exact ((hV'_cd2.continuous.continuousAt.pow 2).mul continuousAt_const).div
          ((continuousAt_const.mul hV'_cd2.continuous.continuousAt).add continuousAt_const) hden
      · have hdV'_c : ContinuousAt (deriv V') s :=
          ((contDiff_succ_iff_deriv (n := 1)).mp hV'_cd2).2.2.continuous.continuousAt
        exact (hdV'_c.pow 2).div hV'_cd2.continuous.continuousAt hVs.ne'
    have hEsrc_cont : ContinuousOn (fun s ↦ E' s * src' s) (Icc 0 r) :=
      (Real.continuous_exp.comp (continuous_const.mul hintΓ'_cont)).continuousOn.mul hsrc_c
    have hsub_r : uIcc 0 r ⊆ Icc 0 r := by rw [uIcc_of_le hr.1]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ hE'_deriv s (hsub_r hs)) (hEsrc_cont.mono hsub_r).intervalIntegrable
    have hE'0 : E' 0 = 1 := by simp [E', intΓ']
    rw [hE'0, hdV'0, mul_zero, sub_zero] at hftc
    have hsrc_bound : ∀ s ∈ Icc (0 : ℝ) r, |src' s| ≤ C₁ := by
      intro s hs
      have hinv_s := hinv_t s ⟨hs.1, le_trans hs.2 hr.2⟩
      have hVs_pos : 0 < V' s := lt_of_lt_of_le hc_y hinv_s.1
      have hrf_nn : 0 ≤ reducedFriction κ μ Q₀ (V' s) := by rw [reducedFriction_def]; positivity
      rw [abs_of_nonneg (by dsimp [src']; positivity)]
      have hVs_le : V' s ≤ y_hi := by
        dsimp [y_hi]
        have h1 : g * Q₀ / V' s ^ 2 ≤ g * Q₀ / c_y ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hc_y) (by nlinarith [hinv_s.1])
        linarith [hinv_s.2.1]
      have hrf_le : reducedFriction κ μ Q₀ (V' s) ≤ V' s ^ 2 / Q₀ := by
        rw [reducedFriction_def]
        have hden : κ * Q₀ ≤ 3 * μ * V' s + κ * Q₀ := by
          linarith [show 0 < 3 * μ * V' s by positivity]
        calc
          V' s ^ 2 * κ / (3 * μ * V' s + κ * Q₀) ≤ V' s ^ 2 * κ / (κ * Q₀) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden
          _ = V' s ^ 2 / Q₀ := by field_simp [hκ.ne', hQ₀.ne']
      dsimp [src', y_hi]
      have ht1 : 3 * reducedFriction κ μ Q₀ (V' s) * V' s / (4 * Q₀) ≤
          3 * (g * Q₀ / c_y ^ 2) ^ 3 / (4 * Q₀ ^ 2) := by
        calc
          3 * reducedFriction κ μ Q₀ (V' s) * V' s / (4 * Q₀)
            ≤ 3 * (V' s ^ 2 / Q₀) * V' s / (4 * Q₀) := by gcongr
          _ = 3 * V' s ^ 3 / (4 * Q₀ ^ 2) := by ring
          _ ≤ 3 * (g * Q₀ / c_y ^ 2) ^ 3 / (4 * Q₀ ^ 2) := by gcongr
      have ht2 : deriv V' s ^ 2 / V' s ≤ C_z ^ 2 / c_y := by
        have hsq : deriv V' s ^ 2 ≤ C_z ^ 2 := by
          nlinarith [hinv_s.2.2, abs_nonneg (deriv V' s), sq_abs (deriv V' s)]
        exact div_le_div₀ (sq_nonneg _) hsq hc_y hinv_s.1
      have hsum_le : 3 * (g * Q₀ / c_y ^ 2) ^ 3 / (4 * Q₀ ^ 2) + C_z ^ 2 / c_y ≤ C₁ := by
        simpa [Q₀, c_y, C_z] using hC1_ge
      linarith only [ht1, ht2, hsum_le]
    have heq :
        deriv V' r = Real.exp (-(1 / (4 * μ)) * intΓ' r) * ∫ s in (0 : ℝ)..r, E' s * src' s := by
      have hexp1 : Real.exp (-(1 / (4 * μ)) * intΓ' r) * E' r = 1 := by
        dsimp [E']; rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
      calc
        deriv V' r = (Real.exp (-(1 / (4 * μ)) * intΓ' r) * E' r) * deriv V' r := by
          rw [hexp1, one_mul]
        _ = Real.exp (-(1 / (4 * μ)) * intΓ' r) * (E' r * deriv V' r) := by ring
        _ = Real.exp (-(1 / (4 * μ)) * intΓ' r) * ∫ s in (0 : ℝ)..r, E' s * src' s := by rw [hftc]
    rw [heq, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hbound_r := duhamel_exp_integral_bound hμ_pos hε hC1_pos.le hr.1
      hΓ'_cont.continuousOn hsrc_c
      (fun s hs ↦ by
        rw [hΓ'_eq s ⟨hs.1, le_trans hs.2 hr.2⟩]
        exact (hinv_t s ⟨hs.1, le_trans hs.2 hr.2⟩).2.1) hsrc_bound
    calc
      Real.exp (-(1 / (4 * μ)) * intΓ' r) * |∫ s in (0 : ℝ)..r, E' s * src' s|
        ≤ C₁ * (4 * μ / ε) := hbound_r
      _ = (4 * C₁ / ε) * μ := by ring
  have h_apriori_strict : ∀ t ∈ Icc (0 : ℝ) L,
      (∀ r ∈ Icc (0 : ℝ) t, P r) →
      c_y < V' t ∧ ε < g * Q₀ / V' t ^ 2 - V' t ∧ |deriv V' t| < C_z := by
    intro t ht hinv_t
    have hftc_v := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ (hV'_cd2.differentiable two_ne_zero s).hasDerivAt)
      (((contDiff_succ_iff_deriv (n := 1)).mp hV'_cd2).2.2.continuous.intervalIntegrable 0 t)
    rw [hV'0] at hftc_v
    have hV'_diff : |V' t - V₀| ≤ C_V * μ := by
      rw [← hftc_v]
      have hmul_le : t * ((4 * C₁ / ε) * μ) ≤ L * ((4 * C₁ / ε) * μ) := by gcongr; exact ht.2
      calc
        |∫ s in (0 : ℝ)..t, deriv V' s|
          ≤ ∫ s in (0 : ℝ)..t, |deriv V' s| := intervalIntegral.abs_integral_le_integral_abs ht.1
        _ ≤ ∫ _ in (0 : ℝ)..t, (4 * C₁ / ε) * μ := by
            refine intervalIntegral.integral_mono_on ht.1
              (((contDiff_succ_iff_deriv (n := 1)).mp hV'_cd2).2.2.continuous.abs.intervalIntegrable
                0 t)
              intervalIntegrable_const fun s hs ↦ h_apriori_dz t ht hinv_t s hs
        _ = t * ((4 * C₁ / ε) * μ) := by simp [smul_eq_mul]; ring
        _ ≤ L * ((4 * C₁ / ε) * μ) := hmul_le
        _ = (4 * C₁ * L / ε) * μ := by ring
        _ ≤ C_V * μ := by dsimp [C_V]; nlinarith
    have hdiff_bounds := abs_le.mp hV'_diff
    dsimp [C_V, ε] at hdiff_bounds
    have hV'_lo : V₀ / 2 ≤ V' t := by linarith only [hdiff_bounds.1, hμV]
    have hV'_hi : V' t ≤ 2 * V₀ := by linarith only [hdiff_bounds.2, hμV, hV₀]
    have hdz_t : |deriv V' t| ≤ (4 * C₁ / ε) * μ := h_apriori_dz t ht hinv_t t ⟨ht.1, le_rfl⟩
    dsimp [ε] at hdz_t
    have hΓ_diff :
        |(g * Q₀ / V' t ^ 2 - V' t) - (g * Q₀ / V₀ ^ 2 - V₀)| ≤ L_Γ * |V' t - V₀| := by
      have hV'_pos : 0 < V' t := by linarith only [hV₀, hV'_lo]
      have hid : (g * Q₀ / V' t ^ 2 - V' t) - (g * Q₀ / V₀ ^ 2 - V₀) =
          g * Q₀ * ((V₀ - V' t) * (V₀ + V' t)) / (V' t ^ 2 * V₀ ^ 2) - (V' t - V₀) := by
        field_simp [hV'_pos.ne', hV₀.ne']; ring
      rw [hid]
      have hden_ge : (V₀ / 2) ^ 4 ≤ V' t ^ 2 * V₀ ^ 2 := by
        have h1 : (V₀ / 2) ^ 2 ≤ V' t ^ 2 := by nlinarith only [hV₀, hV'_lo]
        have h2 : (V₀ / 2) ^ 2 ≤ V₀ ^ 2 := by nlinarith only [hV₀]
        calc (V₀ / 2) ^ 4 = (V₀ / 2) ^ 2 * (V₀ / 2) ^ 2 := by ring
          _ ≤ V' t ^ 2 * V₀ ^ 2 := mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg _)
      have hfrac :
          |g * Q₀ * ((V₀ - V' t) * (V₀ + V' t)) / (V' t ^ 2 * V₀ ^ 2)| ≤
            (2 * g * Q₀ * (3 * V₀) / (V₀ / 2) ^ 4) * |V' t - V₀| := by
        rw [abs_div, abs_mul, abs_mul, abs_mul (V₀ - V' t), abs_of_pos hg, abs_of_pos hQ₀,
          abs_of_pos (mul_pos (sq_pos_of_pos hV'_pos) (sq_pos_of_pos hV₀)),
          abs_of_pos (by linarith only [hV₀, hV'_pos] : 0 < V₀ + V' t), abs_sub_comm V₀ (V' t)]
        have hstep1 :
            g * Q₀ * (|V' t - V₀| * (V₀ + V' t)) / (V' t ^ 2 * V₀ ^ 2) ≤
              g * Q₀ * (|V' t - V₀| * (3 * V₀)) / (V₀ / 2) ^ 4 := by
          gcongr; linarith only [hV'_hi]
        have hstep2 :
            g * Q₀ * (|V' t - V₀| * (3 * V₀)) / (V₀ / 2) ^ 4 ≤
              2 * g * Q₀ * (|V' t - V₀| * (3 * V₀)) / (V₀ / 2) ^ 4 := by
          have hnn : 0 ≤ g * Q₀ * (|V' t - V₀| * (3 * V₀)) / (V₀ / 2) ^ 4 := by positivity
          calc
            g * Q₀ * (|V' t - V₀| * (3 * V₀)) / (V₀ / 2) ^ 4
              = 1 * (g * Q₀ * (|V' t - V₀| * (3 * V₀)) / (V₀ / 2) ^ 4) := (one_mul _).symm
            _ ≤ 2 * (g * Q₀ * (|V' t - V₀| * (3 * V₀)) / (V₀ / 2) ^ 4) := by gcongr; norm_num
            _ = 2 * g * Q₀ * (|V' t - V₀| * (3 * V₀)) / (V₀ / 2) ^ 4 := by ring
        calc
          g * Q₀ * (|V' t - V₀| * (V₀ + V' t)) / (V' t ^ 2 * V₀ ^ 2)
            ≤ g * Q₀ * (|V' t - V₀| * (3 * V₀)) / (V₀ / 2) ^ 4 := hstep1
          _ ≤ 2 * g * Q₀ * (|V' t - V₀| * (3 * V₀)) / (V₀ / 2) ^ 4 := hstep2
          _ = (2 * g * Q₀ * (3 * V₀) / (V₀ / 2) ^ 4) * |V' t - V₀| := by ring
      calc
        |g * Q₀ * ((V₀ - V' t) * (V₀ + V' t)) / (V' t ^ 2 * V₀ ^ 2) - (V' t - V₀)|
          ≤ |g * Q₀ * ((V₀ - V' t) * (V₀ + V' t)) / (V' t ^ 2 * V₀ ^ 2)| + |V' t - V₀| :=
            abs_sub _ _
        _ ≤ (2 * g * Q₀ * (3 * V₀) / (V₀ / 2) ^ 4) * |V' t - V₀| + |V' t - V₀| := by gcongr
        _ = L_Γ * |V' t - V₀| := by dsimp [L_Γ]; ring
    refine ⟨by dsimp [c_y]; linarith only [hV₀, hV'_lo], ?_,
      by dsimp [C_z]; linarith only [hdz_t, hμ_dz]⟩
    have hle_diff : L_Γ * |V' t - V₀| ≤ ε / 2 := le_trans (by gcongr) hμ_Γ
    have hΓ_lb := (abs_le.mp hΓ_diff).1
    rw [le_sub_iff_add_le] at hΓ_lb
    dsimp [ε] at hle_diff hΓ_lb hΓ0 hε ⊢
    have hhalf : ((g * H₀ - V₀ ^ 2) / (3 * V₀)) / 2 * 2 = (g * H₀ - V₀ ^ 2) / (3 * V₀) :=
      div_mul_cancel₀ _ two_ne_zero
    linarith only [hΓ_lb, hle_diff, hΓ0, hhalf, hε]
  have hP_all : ∀ x ∈ Icc (0 : ℝ) L, P x := by
    by_contra hnot; push Not at hnot
    let T : Set ℝ := {t ∈ Icc 0 L | ¬P t}
    have hT_ne : T.Nonempty := hnot
    have hT_bdd : BddBelow T := ⟨0, fun t ht ↦ ht.1.1⟩
    let t₀ := sInf T
    have ht₀_mem_Icc : t₀ ∈ Icc (0 : ℝ) L :=
      ⟨le_csInf hT_ne fun t ht ↦ ht.1.1,
       csInf_le_of_le hT_bdd (Classical.choose_spec hT_ne) (Classical.choose_spec hT_ne).1.2⟩
    have hP_lt : ∀ r ∈ Ico (0 : ℝ) t₀, P r := fun r hr ↦ by
      by_contra hnr
      exact not_lt_of_ge (csInf_le hT_bdd ⟨⟨hr.1, le_trans hr.2.le ht₀_mem_Icc.2⟩, hnr⟩) hr.2
    have hV'_ca : ContinuousAt V' t₀ := hV'_cd2.continuous.continuousAt
    have hdV'_ca : ContinuousAt (deriv V') t₀ :=
      ((contDiff_succ_iff_deriv (n := 1)).mp hV'_cd2).2.2.continuous.continuousAt
    have hP_t₀ : P t₀ := by
      rcases eq_or_lt_of_le ht₀_mem_Icc.1 with h0 | ht₀_pos
      · rw [← h0]; dsimp [P]; rw [hV'0, hdV'0]
        exact ⟨by dsimp [c_y]; linarith, le_of_lt (lt_trans (by linarith) hΓ0), by simp [C_z]⟩
      · have hV'_t₀_ge : c_y ≤ V' t₀ := ge_of_tendsto (hV'_ca.tendsto.mono_left nhdsWithin_le_nhds)
          (by filter_upwards [Ioo_mem_nhdsLT ht₀_pos] with r hr; exact (hP_lt r ⟨hr.1.le, hr.2⟩).1)
        have hΓ'_ca : ContinuousAt (fun r ↦ g * Q₀ / V' r ^ 2 - V' r) t₀ :=
          (continuousAt_const.div (hV'_ca.pow 2)
            (pow_ne_zero 2 (lt_of_lt_of_le hc_y hV'_t₀_ge).ne')).sub hV'_ca
        refine ⟨hV'_t₀_ge,
          ge_of_tendsto (hΓ'_ca.tendsto.mono_left nhdsWithin_le_nhds)
            (by filter_upwards [Ioo_mem_nhdsLT ht₀_pos] with r hr
                exact (hP_lt r ⟨hr.1.le, hr.2⟩).2.1),
          le_of_tendsto ((continuous_abs.continuousAt.comp hdV'_ca).tendsto.mono_left
              nhdsWithin_le_nhds)
            (by filter_upwards [Ioo_mem_nhdsLT ht₀_pos] with r hr
                exact (hP_lt r ⟨hr.1.le, hr.2⟩).2.2)⟩
    have hP_le_t₀ : ∀ r ∈ Icc (0 : ℝ) t₀, P r := fun r hr ↦ by
      rcases eq_or_lt_of_le hr.2 with h_eq | hlt
      · exact h_eq ▸ hP_t₀
      · exact hP_lt r ⟨hr.1, hlt⟩
    obtain ⟨h1_s, h2_s, h3_s⟩ := h_apriori_strict t₀ ht₀_mem_Icc hP_le_t₀
    have hΓ'_ca : ContinuousAt (fun r ↦ g * Q₀ / V' r ^ 2 - V' r) t₀ :=
      (continuousAt_const.div (hV'_ca.pow 2)
        (pow_ne_zero 2 (lt_trans hc_y h1_s).ne')).sub hV'_ca
    have hev_P : ∀ᶠ r in 𝓝 t₀, P r := by
      filter_upwards [hV'_ca.eventually (lt_mem_nhds h1_s), hΓ'_ca.eventually (lt_mem_nhds h2_s),
        (continuous_abs.continuousAt.comp hdV'_ca).eventually (gt_mem_nhds h3_s)] with
        r hr1 hr2 hr3
      exact ⟨hr1.le, hr2.le, hr3.le⟩
    obtain ⟨δ, hδ_pos, hball_P⟩ := Metric.eventually_nhds_iff.mp hev_P
    have hlt_inf : t₀ < sInf T := by
      refine lt_of_lt_of_le (by linarith : t₀ < t₀ + δ / 2) (le_csInf hT_ne fun t ht ↦ ?_)
      by_contra hle; push Not at hle
      rcases le_total t t₀ with htt₀ | htt₀
      · exact ht.2 (hP_le_t₀ t ⟨ht.1.1, htt₀⟩)
      · exact ht.2 (hball_P (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr htt₀)]; linarith))
    exact lt_irrefl t₀ hlt_inf
  have hinv_all : ∀ x ∈ Icc (0 : ℝ) L, (V' x, deriv V' x) ∈ invariantDomain g Q₀ c_y C_z ε := by
    intro x hx
    obtain ⟨h1_s, h2_s, _⟩ := h_apriori_strict x hx (fun r hr ↦ hP_all r ⟨hr.1, le_trans hr.2 hx.2⟩)
    exact ⟨lt_trans hc_y h1_s, h2_s, (hP_all x hx).1, (hP_all x hx).2.2⟩
  obtain ⟨hV'_eq_y, _⟩ := hyz_uniq V' (deriv V') hV'_cd2
    ((contDiff_succ_iff_deriv (n := 1)).mp hV'_cd2).2.2 hV'0 hdV'0 hinv_all
    (fun x hx ↦ ⟨rfl, hV'_ode x hx⟩)
  refine ⟨fun x hx ↦ ?_, hV'_eq_y⟩
  have h1 := hQ'_const x hx; have h2 := hHV_prod x hx
  rw [hV'_eq_y hx] at h1
  exact mul_right_cancel₀ (hV_pos_all x hx).ne' (h1.trans h2.symm)

end Papers.arxiv_2603_06411

end
