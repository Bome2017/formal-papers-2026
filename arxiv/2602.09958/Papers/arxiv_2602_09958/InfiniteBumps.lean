module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Albert Chern and Sadashige Ishida, "l'Hôpital rules for complex-valued functions in higher
dimensions", arXiv:2602.09958 (v1), https://arxiv.org/abs/2602.09958v1. Original paper copyright (c)
2026 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Infinite Family of Bump Functions Discontinuous Along a Parabola

This module formalizes Example 4 of Albert Chern and
Sadashige Ishida, *l'Hôpital rules for complex-valued functions in higher dimensions*
(`arXiv:2602.09958v1`, `LHopitalRuleArxivFeb2026.tex`,
lines 641–646).

We construct an infinite family `{bumpFn n}` of smooth bump functions on `ℝ³` (`EuclideanSpace ℝ
(Fin 3)`) supported on open balls `Metric.ball (bumpCenter n) (bumpRadius n)` whose centers lie
on the parabola `z = 2 * √x` and whose closures touch the `z`-axis without intersecting it.
Their sum `infiniteBumpSum` is smooth away from the origin, vanishes identically on the `z`-axis
and in a neighborhood of `0` along every path intersecting the `z`-axis transversely, yet fails to
tend to `0` along the parabolic curves `(t, 0, a * √t)` for any `a > 2`, and is therefore
discontinuous at the origin.

## Main declarations

- `Papers.arxiv_2602_09958.bumpCenter`, `Papers.arxiv_2602_09958.bumpCenter_apply`,
  `Papers.arxiv_2602_09958.bumpCenter_on_parabola`, `Papers.arxiv_2602_09958.bumpRadius`:
  centers `(2⁻¹ ^ n, 0, 2 ^ (1 - n / 2))` and radii `2⁻¹ ^ n` of the supporting balls.
- `Papers.arxiv_2602_09958.bumpFn`, `Papers.arxiv_2602_09958.contDiff_bumpFn`,
  `Papers.arxiv_2602_09958.bumpFn_nonneg`, `Papers.arxiv_2602_09958.bumpFn_le_one`,
  `Papers.arxiv_2602_09958.bumpFn_center`, `Papers.arxiv_2602_09958.support_bumpFn`,
  `Papers.arxiv_2602_09958.disjoint_ball_zAxis`,
  `Papers.arxiv_2602_09958.closure_ball_inter_zAxis`:
  smooth bump functions supported on `Metric.ball (bumpCenter n) (bumpRadius n)` touching the
  `z`-axis.
- `Papers.arxiv_2602_09958.infiniteBumpSum`, `Papers.arxiv_2602_09958.summable_bumpFn`,
  `Papers.arxiv_2602_09958.infiniteBumpSum_zAxis`,
  `Papers.arxiv_2602_09958.infiniteBumpSum_zero`,
  `Papers.arxiv_2602_09958.locallyFinite_bumpFn_ne_zero`,
  `Papers.arxiv_2602_09958.contDiffAt_infiniteBumpSum_ne_zero`:
  the infinite sum, local finiteness and smoothness away from `0`, and vanishing on the `z`-axis.
- `Papers.arxiv_2602_09958.infiniteBumpSum_transverse_finite_balls`,
  `Papers.arxiv_2602_09958.eventually_infiniteBumpSum_comp_transverse_eq_zero`,
  `Papers.arxiv_2602_09958.tendsto_infiniteBumpSum_comp_transverse`:
  vanishing of the composition with any differentiable path through `0` transverse to the `z`-axis.
- `Papers.arxiv_2602_09958.parabolicCurve`, `Papers.arxiv_2602_09958.parabolicCurve_mem_ball`,
  `Papers.arxiv_2602_09958.smoothTransition_parabolic_pos`,
  `Papers.arxiv_2602_09958.infiniteBumpSum_parabolicCurve_ge`,
  `Papers.arxiv_2602_09958.not_tendsto_infiniteBumpSum_parabolicCurve`,
  `Papers.arxiv_2602_09958.not_continuousAt_infiniteBumpSum_zero`:
  persistent positivity along `(t, 0, a * √t)` (`a > 2`) and discontinuity of `infiniteBumpSum`
  at `0`.

## Source correspondence

Corresponds to `LHopitalRuleArxivFeb2026.tex`, lines 641–646.

## Formalization Notes

None.
-/

public section

open Filter Function Metric
open scoped ContDiff Topology

namespace Papers.arxiv_2602_09958

/-! ### Centers, radii, and individual bump functions -/

/-- Center of the `n`-th bump function in `ℝ³`, with coordinates
`(2⁻¹ ^ n, 0, (2 : ℝ) ^ (1 - (n : ℝ) / 2))`. -/
noncomputable def bumpCenter (n : ℕ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(2⁻¹ : ℝ) ^ n, 0, (2 : ℝ) ^ (1 - (n : ℝ) / 2)]

/-- Definitional equation for `bumpCenter`. -/
theorem bumpCenter_def (n : ℕ) :
    bumpCenter n = !₂[(2⁻¹ : ℝ) ^ n, 0, (2 : ℝ) ^ (1 - (n : ℝ) / 2)] := by rfl

/-- Coordinatewise evaluation of `bumpCenter n`. -/
@[simp, grind =]
theorem bumpCenter_apply (n : ℕ) (i : Fin 3) :
    bumpCenter n i = ![((2⁻¹ : ℝ) ^ n), 0, (2 : ℝ) ^ (1 - (n : ℝ) / 2)] i := by rfl

/-- First coordinate of `bumpCenter n`. -/
theorem bumpCenter_zero (n : ℕ) : bumpCenter n 0 = (2⁻¹ : ℝ) ^ n := by
  simp [bumpCenter_apply]

/-- Second coordinate of `bumpCenter n`. -/
theorem bumpCenter_one (n : ℕ) : bumpCenter n 1 = 0 := by
  simp [bumpCenter_apply]

/-- Third coordinate of `bumpCenter n`. -/
theorem bumpCenter_two (n : ℕ) : bumpCenter n 2 = (2 : ℝ) ^ (1 - (n : ℝ) / 2) := by
  simp [bumpCenter_apply]

/-- The centers `bumpCenter n` lie on the parabola `z = 2 * √x` in the `xz`-plane. -/
theorem bumpCenter_on_parabola (n : ℕ) :
    bumpCenter n 2 = 2 * Real.sqrt (bumpCenter n 0) := by
  rw [bumpCenter_two, bumpCenter_zero]
  have h2 : (0 : ℝ) < 2 := by norm_num
  rw [Real.sqrt_eq_rpow, inv_pow, ← Real.rpow_natCast (2 : ℝ) n,
    ← Real.rpow_neg h2.le, ← Real.rpow_mul h2.le,
    show (2 : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * (1 / 2)) =
      (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * (1 / 2)) by rw [Real.rpow_one],
    ← Real.rpow_add h2]
  congr 1
  ring

/-- Radius `(2⁻¹ : ℝ) ^ n` of the open ball supporting the `n`-th bump function. -/
noncomputable def bumpRadius (n : ℕ) : ℝ := (2⁻¹ : ℝ) ^ n

/-- Definitional equation for `bumpRadius`. -/
theorem bumpRadius_def (n : ℕ) : bumpRadius n = (2⁻¹ : ℝ) ^ n := by rfl

/-- The radius `bumpRadius n` is strictly positive for every `n : ℕ`. -/
theorem bumpRadius_pos (n : ℕ) : 0 < bumpRadius n := by
  rw [bumpRadius_def]
  positivity

/-- The `n`-th smooth bump function on `ℝ³`, taking value `1` at `bumpCenter n` and supported on
`Metric.ball (bumpCenter n) (bumpRadius n)`. -/
noncomputable def bumpFn (n : ℕ) (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.smoothTransition (1 - ‖p - bumpCenter n‖ ^ 2 / (bumpRadius n) ^ 2)

/-- Definitional equation for `bumpFn`. -/
theorem bumpFn_def (n : ℕ) (p : EuclideanSpace ℝ (Fin 3)) :
    bumpFn n p = Real.smoothTransition (1 - ‖p - bumpCenter n‖ ^ 2 / (bumpRadius n) ^ 2) := by rfl

/-- Each bump function `bumpFn n` is infinitely smooth on `ℝ³`. -/
@[fun_prop]
theorem contDiff_bumpFn (n : ℕ) : ContDiff ℝ ∞ (bumpFn n) := by
  change ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 3) ↦
    Real.smoothTransition (1 - ‖p - bumpCenter n‖ ^ 2 / (bumpRadius n) ^ 2))
  exact Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (((contDiff_id.sub contDiff_const).norm_sq ℝ).div_const _))

/-- Every bump function `bumpFn n` takes nonnegative values. -/
theorem bumpFn_nonneg (n : ℕ) (p : EuclideanSpace ℝ (Fin 3)) : 0 ≤ bumpFn n p :=
  Real.smoothTransition.nonneg _

/-- Every bump function `bumpFn n` is bounded above by `1`. -/
theorem bumpFn_le_one (n : ℕ) (p : EuclideanSpace ℝ (Fin 3)) : bumpFn n p ≤ 1 :=
  Real.smoothTransition.le_one _

/-- Each bump function `bumpFn n` attains its maximum value `1` at `bumpCenter n`. -/
@[simp]
theorem bumpFn_center (n : ℕ) : bumpFn n (bumpCenter n) = 1 := by
  simp [bumpFn_def]

/-- The support of `bumpFn n` is the open ball `Metric.ball (bumpCenter n) (bumpRadius n)`. -/
theorem support_bumpFn (n : ℕ) :
    Function.support (bumpFn n) = Metric.ball (bumpCenter n) (bumpRadius n) := by
  ext p
  rw [Function.mem_support, bumpFn_def, ne_eq, Real.smoothTransition.zero_iff_nonpos, not_le,
    sub_pos, div_lt_one (sq_pos_of_pos (bumpRadius_pos n)), Metric.mem_ball, dist_eq_norm,
    sq_lt_sq₀ (norm_nonneg _) (bumpRadius_pos n).le]

private theorem norm_sub_sq_three (p q : EuclideanSpace ℝ (Fin 3)) :
    ‖p - q‖ ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 + (p 2 - q 2) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp [PiLp.sub_apply, add_assoc]

/-- The open ball `Metric.ball (bumpCenter n) (bumpRadius n)` is disjoint from the `z`-axis. -/
theorem disjoint_ball_zAxis (n : ℕ) :
    Disjoint (Metric.ball (bumpCenter n) (bumpRadius n))
      {p : EuclideanSpace ℝ (Fin 3) | p 0 = 0 ∧ p 1 = 0} := by
  refine Set.disjoint_left.2 fun p hp_ball hp_axis ↦ ?_
  rw [Metric.mem_ball, dist_eq_norm] at hp_ball
  have hsq : ‖p - bumpCenter n‖ ^ 2 < (bumpRadius n) ^ 2 :=
    sq_lt_sq' (by linarith [norm_nonneg (p - bumpCenter n)]) hp_ball
  rw [norm_sub_sq_three, hp_axis.1, hp_axis.2, bumpCenter_zero, bumpCenter_one,
    bumpCenter_two, bumpRadius_def] at hsq
  nlinarith [sq_nonneg (p 2 - (2 : ℝ) ^ (1 - (n : ℝ) / 2))]

/-- The point `(0, 0, bumpCenter n 2)` on the `z`-axis lies in the closure of
`Metric.ball (bumpCenter n) (bumpRadius n)`. -/
theorem closure_ball_inter_zAxis (n : ℕ) :
    !₂[(0 : ℝ), 0, bumpCenter n 2] ∈ closure (Metric.ball (bumpCenter n) (bumpRadius n)) := by
  rw [closure_ball _ (bumpRadius_pos n).ne', Metric.mem_closedBall, dist_eq_norm]
  have hsq : ‖!₂[(0 : ℝ), 0, bumpCenter n 2] - bumpCenter n‖ ^ 2 = (bumpRadius n) ^ 2 := by
    rw [norm_sub_sq_three]
    simp [bumpRadius_def]
  rw [← sq_le_sq₀ (norm_nonneg _) (bumpRadius_pos n).le]
  exact hsq.le

/-! ### The infinite sum and its regularity away from the origin -/

/-- Sum of the infinite family of bump functions on `ℝ³`. -/
noncomputable def infiniteBumpSum (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑' n : ℕ, bumpFn n p

/-- Definitional equation for `infiniteBumpSum`. -/
theorem infiniteBumpSum_def (p : EuclideanSpace ℝ (Fin 3)) :
    infiniteBumpSum p = ∑' n : ℕ, bumpFn n p := by rfl

private theorem norm_bumpCenter_add_radius_sq_le (n : ℕ) :
    (‖bumpCenter n‖ + bumpRadius n) ^ 2 ≤ 12 * (2⁻¹ : ℝ) ^ n := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hpow_le : (2⁻¹ : ℝ) ^ n ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
  have hsq_half : ((2⁻¹ : ℝ) ^ n) ^ 2 ≤ (2⁻¹ : ℝ) ^ n := by
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) n]
  have hz_sq : ((2 : ℝ) ^ (1 - (n : ℝ) / 2)) ^ 2 = 4 * (2⁻¹ : ℝ) ^ n := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 - (n : ℝ) / 2)) 2, ← Real.rpow_mul h2.le]
    have hexp : (1 - (n : ℝ) / 2) * (2 : ℕ) = 2 + -(n : ℝ) := by push_cast; ring
    rw [hexp, Real.rpow_add h2, Real.rpow_neg h2.le, Real.rpow_natCast, inv_pow]
    norm_num
  have hcenter_sq : ‖bumpCenter n‖ ^ 2 ≤ 5 * (2⁻¹ : ℝ) ^ n := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, bumpCenter_zero, bumpCenter_one,
      bumpCenter_two, hz_sq]
    linarith
  have hrad_sq : (bumpRadius n) ^ 2 ≤ (2⁻¹ : ℝ) ^ n := by
    rw [bumpRadius_def]
    exact hsq_half
  have h2ab : (‖bumpCenter n‖ + bumpRadius n) ^ 2 ≤
      2 * (‖bumpCenter n‖ ^ 2 + (bumpRadius n) ^ 2) := by
    nlinarith [sq_nonneg (‖bumpCenter n‖ - bumpRadius n)]
  linarith

/-- Away from `0`, the family `{bumpFn n}` is locally finite: every `p ≠ 0` has an open ball
intersecting only finitely many supports. -/
theorem locallyFinite_bumpFn_ne_zero {p : EuclideanSpace ℝ (Fin 3)} (hp : p ≠ 0) :
    ∃ r > 0, {n : ℕ | ∃ q ∈ Metric.ball p r, bumpFn n q ≠ 0}.Finite := by
  have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp
  refine ⟨‖p‖ / 2, half_pos hp_pos, ?_⟩
  have hrad_pos : 0 < (‖p‖ / 2) ^ 2 / 12 := by positivity
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hrad_pos (by norm_num : (2⁻¹ : ℝ) < 1)
  refine (Set.finite_lt_nat N).subset fun n hn ↦ ?_
  by_contra hlt
  have hge : N ≤ n := Nat.not_lt.mp hlt
  obtain ⟨q, hq_ball, hq_nz⟩ := hn
  have hq_mem : q ∈ Metric.ball (bumpCenter n) (bumpRadius n) := by
    rw [← support_bumpFn]
    exact hq_nz
  rw [Metric.mem_ball, dist_eq_norm] at hq_ball hq_mem
  have hq_lower : ‖p‖ / 2 < ‖q‖ := by
    have htri : ‖p‖ ≤ ‖p - q‖ + ‖q‖ := by
      simpa [sub_add_cancel] using norm_add_le (p - q) q
    rw [norm_sub_rev] at htri
    linarith
  have hq_upper : ‖q‖ < ‖bumpCenter n‖ + bumpRadius n := by
    have htri : ‖q‖ ≤ ‖q - bumpCenter n‖ + ‖bumpCenter n‖ := by
      simpa [sub_add_cancel] using norm_add_le (q - bumpCenter n) (bumpCenter n)
    linarith
  have hpow_mono : (2⁻¹ : ℝ) ^ n ≤ (2⁻¹ : ℝ) ^ N :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hge
  have hsum_sq : (‖bumpCenter n‖ + bumpRadius n) ^ 2 < (‖p‖ / 2) ^ 2 := by
    calc (‖bumpCenter n‖ + bumpRadius n) ^ 2
        ≤ 12 * (2⁻¹ : ℝ) ^ n := norm_bumpCenter_add_radius_sq_le n
      _ ≤ 12 * (2⁻¹ : ℝ) ^ N := by gcongr
      _ < (‖p‖ / 2) ^ 2 := by linarith
  have hsum_lt : ‖bumpCenter n‖ + bumpRadius n < ‖p‖ / 2 := by
    nlinarith [norm_nonneg (bumpCenter n), bumpRadius_pos n]
  linarith

/-- For every `p ∈ ℝ³`, the series `∑' n, bumpFn n p` has finite support and is therefore
summable. -/
theorem summable_bumpFn (p : EuclideanSpace ℝ (Fin 3)) : Summable (fun n ↦ bumpFn n p) := by
  rcases eq_or_ne p 0 with rfl | hp
  · have hzero : ∀ n : ℕ, bumpFn n 0 = 0 := fun n ↦ by
      by_contra hnz
      have hmem : (0 : EuclideanSpace ℝ (Fin 3)) ∈ Metric.ball (bumpCenter n) (bumpRadius n) := by
        rw [← support_bumpFn]
        exact hnz
      exact Set.disjoint_left.mp (disjoint_ball_zAxis n) hmem ⟨rfl, rfl⟩
    simp [hzero]
  · obtain ⟨r, hr, hfin⟩ := locallyFinite_bumpFn_ne_zero hp
    have hfin_p : {n : ℕ | bumpFn n p ≠ 0}.Finite :=
      hfin.subset fun n hn ↦ ⟨p, Metric.mem_ball_self hr, hn⟩
    refine summable_of_ne_finset_zero (s := hfin_p.toFinset) fun n hn ↦ ?_
    by_contra hnz
    exact hn (hfin_p.mem_toFinset.mpr hnz)

/-- `infiniteBumpSum` vanishes identically along the `z`-axis `{p | p 0 = 0 ∧ p 1 = 0}`. -/
theorem infiniteBumpSum_zAxis {p : EuclideanSpace ℝ (Fin 3)} (hp0 : p 0 = 0) (hp1 : p 1 = 0) :
    infiniteBumpSum p = 0 := by
  have hzero : ∀ n : ℕ, bumpFn n p = 0 := fun n ↦ by
    by_contra hnz
    have hmem : p ∈ Metric.ball (bumpCenter n) (bumpRadius n) := by
      rw [← support_bumpFn]
      exact hnz
    exact Set.disjoint_left.mp (disjoint_ball_zAxis n) hmem ⟨hp0, hp1⟩
  simp [infiniteBumpSum_def, hzero]

/-- `infiniteBumpSum` vanishes at the origin. -/
@[simp]
theorem infiniteBumpSum_zero : infiniteBumpSum 0 = 0 :=
  infiniteBumpSum_zAxis rfl rfl

/-- `infiniteBumpSum` is infinitely smooth at every nonzero point of `ℝ³`. -/
theorem contDiffAt_infiniteBumpSum_ne_zero {p : EuclideanSpace ℝ (Fin 3)} (hp : p ≠ 0) :
    ContDiffAt ℝ ∞ infiniteBumpSum p := by
  obtain ⟨r, hr, hfin⟩ := locallyFinite_bumpFn_ne_zero hp
  let S : Finset ℕ := hfin.toFinset
  have hev : infiniteBumpSum =ᶠ[𝓝 p] fun q ↦ ∑ n ∈ S, bumpFn n q := by
    filter_upwards [Metric.ball_mem_nhds p hr] with q hq
    rw [infiniteBumpSum_def]
    refine tsum_eq_sum fun n hn ↦ ?_
    by_contra hnz
    exact hn (hfin.mem_toFinset.mpr ⟨q, hq, hnz⟩)
  refine (ContDiffAt.sum fun n _ ↦ (contDiff_bumpFn n).contDiffAt).congr_of_eventuallyEq hev

/-! ### Vanishing along paths transverse to the `z`-axis -/

private theorem eventually_coord_abs_le {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : DifferentiableAt ℝ γ 0) (hγ0 : γ 0 = 0) (i : Fin 3) :
    ∀ᶠ t in 𝓝 (0 : ℝ), |γ t i| ≤ (|deriv γ 0 i| + 1) * |t| := by
  have ho := hγ.hasDerivAt.isLittleO
  filter_upwards [ho.bound zero_lt_one] with t ht
  simp only [sub_zero, hγ0, Real.norm_eq_abs, one_mul] at ht
  have hcoord : |γ t i - t * deriv γ 0 i| ≤ ‖γ t - t • deriv γ 0‖ := by
    simpa [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] using
      PiLp.norm_apply_le (γ t - t • deriv γ 0) i
  have htri : |γ t i| ≤ |γ t i - t * deriv γ 0 i| + |t * deriv γ 0 i| := by
    simpa [sub_add_cancel] using abs_add_le (γ t i - t * deriv γ 0 i) (t * deriv γ 0 i)
  rw [abs_mul, mul_comm |t| _] at htri
  linarith

private theorem eventually_coord_abs_ge {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : DifferentiableAt ℝ γ 0) (hγ0 : γ 0 = 0) {i : Fin 3} (hi : deriv γ 0 i ≠ 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), (|deriv γ 0 i| / 2) * |t| ≤ |γ t i| := by
  have ho := hγ.hasDerivAt.isLittleO
  have hc : 0 < |deriv γ 0 i| / 2 := half_pos (abs_pos.mpr hi)
  filter_upwards [ho.bound hc] with t ht
  simp only [sub_zero, hγ0, Real.norm_eq_abs] at ht
  have hcoord : |γ t i - t * deriv γ 0 i| ≤ ‖γ t - t • deriv γ 0‖ := by
    simpa [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] using
      PiLp.norm_apply_le (γ t - t • deriv γ 0) i
  have htri : |t * deriv γ 0 i| ≤ |γ t i - t * deriv γ 0 i| + |γ t i| := by
    simpa [abs_sub_comm] using abs_sub_le (t * deriv γ 0 i) (γ t i) 0
  rw [abs_mul, mul_comm |t| _] at htri
  linarith

private theorem bumpCenter_two_sub_radius_ge (n : ℕ) :
    (2 : ℝ) ^ (-(n : ℝ) / 2) ≤ bumpCenter n 2 - bumpRadius n := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hc2 : bumpCenter n 2 = 2 * (2 : ℝ) ^ (-(n : ℝ) / 2) := by
    rw [bumpCenter_two, sub_eq_add_neg, Real.rpow_add h2, Real.rpow_one, neg_div]
  have hrad : bumpRadius n = (2 : ℝ) ^ (-(n : ℝ)) := by
    rw [bumpRadius_def, inv_pow, ← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_neg h2.le]
  have hle : (2 : ℝ) ^ (-(n : ℝ)) ≤ (2 : ℝ) ^ (-(n : ℝ) / 2) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith [Nat.cast_nonneg (α := ℝ) n]
  linarith

private theorem transverse_finite_balls_aux
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : DifferentiableAt ℝ γ 0) (hγ0 : γ 0 = 0)
    {i : Fin 3} (hi01 : i = 0 ∨ i = 1) (hi : deriv γ 0 i ≠ 0) :
    ∃ δ > 0, {n : ℕ | ∃ t ∈ Set.Ioo (-δ) δ,
      γ t ∈ Metric.ball (bumpCenter n) (bumpRadius n)}.Finite := by
  let c₁ : ℝ := |deriv γ 0 i| / 2
  let C₂ : ℝ := |deriv γ 0 2| + 1
  have hc₁ : 0 < c₁ := half_pos (abs_pos.mpr hi)
  have hC₂ : 0 < C₂ := by positivity
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), |γ t 2| ≤ C₂ * |t| ∧ c₁ * |t| ≤ |γ t i| :=
    (eventually_coord_abs_le hγ hγ0 2).and (eventually_coord_abs_ge hγ hγ0 hi)
  obtain ⟨δ, hδ, hδ_bound⟩ := Metric.mem_nhds_iff.mp hev
  refine ⟨δ, hδ, ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 * C₂) ^ 2 / c₁ ^ 2)
  refine (Set.finite_lt_nat N).subset fun n ⟨t, ht_Ioo, ht_ball⟩ ↦ ?_
  have ht_mem : t ∈ Metric.ball (0 : ℝ) δ := by
    rw [Real.ball_eq_Ioo, zero_sub, zero_add]
    exact ht_Ioo
  obtain ⟨ht2, hti⟩ := hδ_bound ht_mem
  rw [Metric.mem_ball, dist_eq_norm] at ht_ball
  have hcoord2 : |γ t 2 - bumpCenter n 2| < bumpRadius n := by
    have hle : |(γ t - bumpCenter n) 2| ≤ ‖γ t - bumpCenter n‖ :=
      PiLp.norm_apply_le (γ t - bumpCenter n) 2
    exact lt_of_le_of_lt (by simpa [PiLp.sub_apply] using hle) ht_ball
  have h2_lower : (2 : ℝ) ^ (-(n : ℝ) / 2) < |γ t 2| := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℝ) / 2) := by positivity
    have hsub : bumpCenter n 2 - bumpRadius n < γ t 2 := by linarith [(abs_lt.mp hcoord2).1]
    have hgt : (2 : ℝ) ^ (-(n : ℝ) / 2) < γ t 2 :=
      lt_of_le_of_lt (bumpCenter_two_sub_radius_ge n) hsub
    exact lt_of_lt_of_le hgt (le_abs_self _)
  have hi_upper : |γ t i| < 2 * bumpRadius n := by
    have hle : |γ t i - bumpCenter n i| < bumpRadius n := by
      have hcoord := PiLp.norm_apply_le (γ t - bumpCenter n) i
      exact lt_of_le_of_lt (by simpa [PiLp.sub_apply] using hcoord) ht_ball
    have hcenter_le : |bumpCenter n i| ≤ bumpRadius n := by
      rcases hi01 with rfl | rfl
      · rw [bumpCenter_zero, bumpRadius_def, abs_of_nonneg (by positivity)]
      · rw [bumpCenter_one, abs_zero]
        exact (bumpRadius_pos n).le
    have htri : |γ t i| ≤ |γ t i - bumpCenter n i| + |bumpCenter n i| := by
      simpa [sub_add_cancel] using abs_add_le (γ t i - bumpCenter n i) (bumpCenter n i)
    linarith
  have hchain : c₁ * (2 : ℝ) ^ (-(n : ℝ) / 2) < 2 * C₂ * bumpRadius n := by
    calc c₁ * (2 : ℝ) ^ (-(n : ℝ) / 2)
        < c₁ * |γ t 2| := by gcongr
      _ ≤ c₁ * (C₂ * |t|) := by gcongr
      _ = C₂ * (c₁ * |t|) := by ring
      _ ≤ C₂ * |γ t i| := by gcongr
      _ < C₂ * (2 * bumpRadius n) := by gcongr
      _ = 2 * C₂ * bumpRadius n := by ring
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hrad_split : bumpRadius n = (2 : ℝ) ^ (-(n : ℝ) / 2) * (2 : ℝ) ^ (-(n : ℝ) / 2) := by
    rw [bumpRadius_def, inv_pow, ← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_neg h2.le,
      ← Real.rpow_add h2]
    congr 1
    ring
  rw [hrad_split] at hchain
  have hcancel : c₁ < 2 * C₂ * (2 : ℝ) ^ (-(n : ℝ) / 2) := by
    nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (-(n : ℝ) / 2) by positivity]
  have hsq : c₁ ^ 2 < (2 * C₂) ^ 2 * ((2 : ℝ) ^ n)⁻¹ := by
    have hpow2 : ((2 : ℝ) ^ (-(n : ℝ) / 2)) ^ 2 = ((2 : ℝ) ^ n)⁻¹ := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(n : ℝ) / 2)) 2, ← Real.rpow_mul h2.le]
      have hexp : -(n : ℝ) / 2 * (2 : ℕ) = -(n : ℝ) := by push_cast; ring
      rw [hexp, Real.rpow_neg h2.le, Real.rpow_natCast]
    calc c₁ ^ 2
        < (2 * C₂ * (2 : ℝ) ^ (-(n : ℝ) / 2)) ^ 2 := by gcongr
      _ = (2 * C₂) ^ 2 * ((2 : ℝ) ^ (-(n : ℝ) / 2)) ^ 2 := by ring
      _ = (2 * C₂) ^ 2 * ((2 : ℝ) ^ n)⁻¹ := by rw [hpow2]
  have h2n_lt : (2 : ℝ) ^ n < (2 * C₂) ^ 2 / c₁ ^ 2 := by
    rw [lt_div_iff₀ (sq_pos_of_pos hc₁)]
    have hmul : c₁ ^ 2 * (2 : ℝ) ^ n < ((2 * C₂) ^ 2 * ((2 : ℝ) ^ n)⁻¹) * (2 : ℝ) ^ n :=
      mul_lt_mul_of_pos_right hsq (by positivity)
    rwa [mul_assoc, inv_mul_cancel₀ (by positivity), mul_one, mul_comm] at hmul
  have hn_real : (n : ℝ) < (N : ℝ) :=
    lt_trans (lt_trans (by exact_mod_cast Nat.lt_two_pow_self) h2n_lt) hN
  exact Nat.cast_lt.mp hn_real

/-- Any differentiable path `γ` through the origin transverse to the `z`-axis meets only
finitely many of the supporting open balls on some neighborhood `Set.Ioo (-δ) δ` of `0`. -/
theorem infiniteBumpSum_transverse_finite_balls
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : DifferentiableAt ℝ γ 0) (hγ0 : γ 0 = 0)
    (htrans : deriv γ 0 0 ≠ 0 ∨ deriv γ 0 1 ≠ 0) :
    ∃ δ > 0, {n : ℕ | ∃ t ∈ Set.Ioo (-δ) δ,
      γ t ∈ Metric.ball (bumpCenter n) (bumpRadius n)}.Finite := by
  rcases htrans with h0 | h1
  · exact transverse_finite_balls_aux hγ hγ0 (Or.inl rfl) h0
  · exact transverse_finite_balls_aux hγ hγ0 (Or.inr rfl) h1

/-- Along any differentiable path `γ` through `0` transverse to the `z`-axis, `infiniteBumpSum ∘ γ`
vanishes identically on a neighborhood of `0`. -/
theorem eventually_infiniteBumpSum_comp_transverse_eq_zero
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : DifferentiableAt ℝ γ 0) (hγ0 : γ 0 = 0)
    (htrans : deriv γ 0 0 ≠ 0 ∨ deriv γ 0 1 ≠ 0) :
    ∀ᶠ t in 𝓝 0, infiniteBumpSum (γ t) = 0 := by
  obtain ⟨δ, hδ, hfin⟩ := infiniteBumpSum_transverse_finite_balls hγ hγ0 htrans
  let S : Finset ℕ := hfin.toFinset
  have hzero_not_mem : ∀ n : ℕ, (0 : EuclideanSpace ℝ (Fin 3)) ∉
      Metric.closedBall (bumpCenter n) (bumpRadius n) := by
    intro n hmem
    rw [Metric.mem_closedBall, dist_eq_norm, zero_sub, norm_neg] at hmem
    have hsq : ‖bumpCenter n‖ ^ 2 ≤ (bumpRadius n) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (bumpRadius_pos n).le).mpr hmem
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, bumpCenter_zero, bumpCenter_one,
      bumpCenter_two, bumpRadius_def] at hsq
    have hpos : (0 : ℝ) < ((2 : ℝ) ^ (1 - (n : ℝ) / 2)) ^ 2 := by positivity
    linarith
  have hev_out : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ n ∈ S,
      γ t ∉ Metric.ball (bumpCenter n) (bumpRadius n) := by
    rw [eventually_all_finset]
    intro n _
    have hopen : IsOpen (Metric.closedBall (bumpCenter n) (bumpRadius n))ᶜ :=
      Metric.isClosed_closedBall.isOpen_compl
    have hnhds : (Metric.closedBall (bumpCenter n) (bumpRadius n))ᶜ ∈ 𝓝 (γ 0) := by
      rw [hγ0]
      exact hopen.mem_nhds (hzero_not_mem n)
    filter_upwards [hγ.continuousAt.preimage_mem_nhds hnhds] with t ht hball
    exact ht (Metric.ball_subset_closedBall hball)
  filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ, hev_out] with t ht_Ioo ht_out
  have hzero : ∀ n : ℕ, bumpFn n (γ t) = 0 := fun n ↦ by
    by_contra hnz
    have hball : γ t ∈ Metric.ball (bumpCenter n) (bumpRadius n) := by
      rw [← support_bumpFn]
      exact hnz
    by_cases hnS : n ∈ S
    · exact ht_out n hnS hball
    · exact hnS (hfin.mem_toFinset.mpr ⟨t, ht_Ioo, hball⟩)
  simp [infiniteBumpSum_def, hzero]

/-- Along any differentiable path `γ` through `0` transverse to the `z`-axis,
`infiniteBumpSum (γ t) → 0` as `t → 0`. -/
theorem tendsto_infiniteBumpSum_comp_transverse
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : DifferentiableAt ℝ γ 0) (hγ0 : γ 0 = 0)
    (htrans : deriv γ 0 0 ≠ 0 ∨ deriv γ 0 1 ≠ 0) :
    Tendsto (infiniteBumpSum ∘ γ) (𝓝 0) (𝓝 0) :=
  tendsto_const_nhds.congr' <|
    (eventually_infiniteBumpSum_comp_transverse_eq_zero hγ hγ0 htrans).mono fun _ h ↦ h.symm

/-! ### Discontinuity along parabolic curves and at the origin -/

/-- Parabolic curve `t ↦ (t, 0, a * √t)` in `ℝ³`. -/
noncomputable def parabolicCurve (a t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[t, 0, a * Real.sqrt t]

/-- Definitional equation for `parabolicCurve`. -/
theorem parabolicCurve_def (a t : ℝ) :
    parabolicCurve a t = !₂[t, 0, a * Real.sqrt t] := by rfl

/-- Coordinatewise evaluation of `parabolicCurve a t`. -/
@[simp, grind =]
theorem parabolicCurve_apply (a t : ℝ) (i : Fin 3) :
    parabolicCurve a t i = ![t, 0, a * Real.sqrt t] i := by rfl

/-- First coordinate of `parabolicCurve a t`. -/
theorem parabolicCurve_zero (a t : ℝ) : parabolicCurve a t 0 = t := by
  simp [parabolicCurve_apply]

/-- Second coordinate of `parabolicCurve a t`. -/
theorem parabolicCurve_one (a t : ℝ) : parabolicCurve a t 1 = 0 := by
  simp [parabolicCurve_apply]

/-- Third coordinate of `parabolicCurve a t`. -/
theorem parabolicCurve_two (a t : ℝ) : parabolicCurve a t 2 = a * Real.sqrt t := by
  simp [parabolicCurve_apply]

private theorem parabolicCurve_sample_norm_sq {a : ℝ} (ha : 2 < a) (n : ℕ) :
    ‖parabolicCurve a ((4 / a ^ 2) * (2⁻¹ : ℝ) ^ n) - bumpCenter n‖ ^ 2 =
      (1 - 4 / a ^ 2) ^ 2 * (bumpRadius n) ^ 2 := by
  have ha0 : 0 < a := by linarith
  have hsqrt_coeff : Real.sqrt (4 / a ^ 2) = 2 / a := by
    rw [show (4 / a ^ 2 : ℝ) = (2 / a) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hz_eq : parabolicCurve a ((4 / a ^ 2) * (2⁻¹ : ℝ) ^ n) 2 = bumpCenter n 2 := by
    rw [parabolicCurve_two, Real.sqrt_mul (by positivity), hsqrt_coeff, ← mul_assoc,
      mul_div_cancel₀ _ ha0.ne']
    simpa [bumpCenter_zero] using (bumpCenter_on_parabola n).symm
  rw [norm_sub_sq_three, hz_eq, sub_self, zero_pow two_ne_zero, add_zero,
    parabolicCurve_zero, parabolicCurve_one, bumpCenter_zero, bumpCenter_one, bumpRadius_def]
  ring

private theorem parabolic_ratio_sq_lt_one {a : ℝ} (ha : 2 < a) :
    (1 - 4 / a ^ 2) ^ 2 < 1 := by
  have ha2 : 4 < a ^ 2 := by nlinarith
  have hlt1 : 4 / a ^ 2 < 1 := (div_lt_one (by positivity)).mpr ha2
  have hpos : 0 < 4 / a ^ 2 := by positivity
  nlinarith

/-- For `2 < a`, the parabolic curve `parabolicCurve a` visits every open ball
`Metric.ball (bumpCenter n) (bumpRadius n)` at `t = (4 / a ^ 2) * (2⁻¹ : ℝ) ^ n`. -/
theorem parabolicCurve_mem_ball {a : ℝ} (ha : 2 < a) (n : ℕ) :
    parabolicCurve a ((4 / a ^ 2) * (2⁻¹ : ℝ) ^ n) ∈
      Metric.ball (bumpCenter n) (bumpRadius n) := by
  rw [Metric.mem_ball, dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) (bumpRadius_pos n).le,
    parabolicCurve_sample_norm_sq ha n]
  exact mul_lt_of_lt_one_left (sq_pos_of_pos (bumpRadius_pos n)) (parabolic_ratio_sq_lt_one ha)

/-- The positive lower bound `Real.smoothTransition (1 - (1 - 4 / a ^ 2) ^ 2)` is strictly
positive for every `a > 2`. -/
theorem smoothTransition_parabolic_pos {a : ℝ} (ha : 2 < a) :
    0 < Real.smoothTransition (1 - (1 - 4 / a ^ 2) ^ 2) :=
  Real.smoothTransition.pos_of_pos (sub_pos.mpr (parabolic_ratio_sq_lt_one ha))

/-- At every sample `t_n = (4 / a ^ 2) * (2⁻¹ : ℝ) ^ n` with `2 < a`, `infiniteBumpSum` is
bounded below by `Real.smoothTransition (1 - (1 - 4 / a ^ 2) ^ 2)`. -/
theorem infiniteBumpSum_parabolicCurve_ge {a : ℝ} (ha : 2 < a) (n : ℕ) :
    Real.smoothTransition (1 - (1 - 4 / a ^ 2) ^ 2) ≤
      infiniteBumpSum (parabolicCurve a ((4 / a ^ 2) * (2⁻¹ : ℝ) ^ n)) := by
  have hval : bumpFn n (parabolicCurve a ((4 / a ^ 2) * (2⁻¹ : ℝ) ^ n)) =
      Real.smoothTransition (1 - (1 - 4 / a ^ 2) ^ 2) := by
    rw [bumpFn_def, parabolicCurve_sample_norm_sq ha n,
      mul_div_cancel_right₀ _ (sq_pos_of_pos (bumpRadius_pos n)).ne']
  rw [← hval, infiniteBumpSum_def]
  exact (summable_bumpFn _).le_tsum n fun m _ ↦ bumpFn_nonneg m _

/-- For every `a > 2`, `infiniteBumpSum (parabolicCurve a t)` does not tend to `0` as `t → 0⁺`. -/
theorem not_tendsto_infiniteBumpSum_parabolicCurve {a : ℝ} (ha : 2 < a) :
    ¬ Tendsto (fun t ↦ infiniteBumpSum (parabolicCurve a t)) (𝓝[>] 0) (𝓝 0) := by
  intro hlim
  let seq : ℕ → ℝ := fun n ↦ (4 / a ^ 2) * (2⁻¹ : ℝ) ^ n
  have ha0 : 0 < a := by linarith
  have hseq_pos : ∀ n : ℕ, seq n ∈ Set.Ioi (0 : ℝ) := fun n ↦
    mul_pos (div_pos (by norm_num) (sq_pos_of_pos ha0)) (pow_pos (by norm_num) n)
  have hseq_tendsto : Tendsto seq atTop (𝓝 0) := by
    have hpow : Tendsto (fun n : ℕ ↦ (2⁻¹ : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa [seq] using hpow.const_mul (4 / a ^ 2)
  have hseq_within : Tendsto seq atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within seq hseq_tendsto
      (Eventually.of_forall hseq_pos)
  have hle : Real.smoothTransition (1 - (1 - 4 / a ^ 2) ^ 2) ≤ 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds (hlim.comp hseq_within)
      (infiniteBumpSum_parabolicCurve_ge ha)
  exact (smoothTransition_parabolic_pos ha).not_ge hle

/-- `infiniteBumpSum` is discontinuous at the origin `0`. -/
theorem not_continuousAt_infiniteBumpSum_zero : ¬ ContinuousAt infiniteBumpSum 0 := by
  intro hcont
  have h0 : Tendsto infiniteBumpSum (𝓝 0) (𝓝 0) := by
    simpa [infiniteBumpSum_zero] using hcont.tendsto
  have hcurve_cont : Continuous (parabolicCurve 3) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact continuous_id
    · exact continuous_const
    · exact continuous_const.mul Real.continuous_sqrt
  have hcurve_tendsto : Tendsto (parabolicCurve 3) (𝓝[>] 0) (𝓝 0) := by
    have hcurve0 : parabolicCurve 3 0 = 0 := by
      ext i
      fin_cases i <;> simp [parabolicCurve_apply]
    exact (hcurve_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).trans_eq
      (congrArg 𝓝 hcurve0)
  exact not_tendsto_infiniteBumpSum_parabolicCurve (by norm_num : (2 : ℝ) < 3)
    (h0.comp hcurve_tendsto)

end Papers.arxiv_2602_09958
