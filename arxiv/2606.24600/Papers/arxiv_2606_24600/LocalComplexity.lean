module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zihao Xia, Min Tao, "Bridging
   Identification and Second-Order Acceleration: A Fast Alternating Minimization Framework for
   Composite Optimization", arXiv:2606.24600 (v1), https://arxiv.org/abs/2606.24600v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_24600.Defs
public import Papers.arxiv_2606_24600.CubicSubproblem
public import Papers.arxiv_2606_24600.DescentAndGlobal

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Eventual Unit Stepsize, Limit Second-Order Stationarity, and Local Complexity

Formalization of Section 5 of `arXiv:2606.24600v1` under standard Lean axioms: eventual unit
cubic-Newton stepsizes `β_k = 1` with local restricted-Hessian variation bounds (`Theorem 6`),
approximate second-order stationarity of the limit point (`Corollary 1`), and local iteration
complexity
`KHat + O(max{ε_g^{-3/2}, ε_H^{-3/2}})` to reach an `(ε_g, ε_H)`-approximate second-order
stationary point (`Theorem 7`).

## Main declarations

* `Papers.arxiv_2606_24600.scnPg_unit_stepsize_local`: boundedness of restricted gradients,
  Hessians, and subproblem steps, uniform lower bound on backtracking stepsizes, vanishing steps
  `‖d^k‖ → 0`, eventual unit stepsize `β_k = 1` for `k ≥ KHat`, and local Hessian variation bound.
* `Papers.arxiv_2606_24600.scnPg_limit_secondOrder_stationarity`: first-order stationarity
  `∇_{\overline{S}} F(\overline{x}) = 0` and approximate second-order curvature
  `∇²_{\overline{S}} F(\overline{x}) ≽ -η I` at the limit point.
* `Papers.arxiv_2606_24600.scnPg_local_secondOrder_complexity`: small-step sufficiency for
  `(ε_g, ε_H)`-approximate second-order stationarity and local complexity bound
  `T - KHat ≤ ⌈(6(F(x^{KHat}) - F_low)/c) · min{...}^{-3} · max{ε_g^{-3/2}, ε_H^{-3/2}}⌉`.

## Source correspondence

Read against `cubic20260620updater.tex` (`arXiv:2606.24600v1`,
Section 5, lines 1766–2014):

* Theorem 6: `scnPg_unit_stepsize_local`.
  Note: Assumption 3 is required for uniform
  boundedness of `H^k = ∇²_{\overline{S}} F(x^k)` as `x^k → \overline{x}` off `M(\overline{x})`.
* Corollary 1:
  `scnPg_limit_secondOrder_stationarity`.
* Theorem 7:
  `scnPg_local_secondOrder_complexity` (using `max {ε_g^{-3/2}, ε_H^{-3/2}}` when inverting
  `min {ε_g^{3/2}, ε_H^{3/2}}`, matching line 1932).

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2606_24600

section LocalComplexityHelpers

variable {n : ℕ}

private lemma supportSet_nonempty_of_ne_zero {xBar : EuclideanSpace ℝ (Fin n)}
    (hxBar_ne : xBar ≠ 0) : (supportSet xBar).Nonempty := by
  by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
  apply hxBar_ne; ext i; by_contra hi
  have hmem := mem_supportSet_iff.2 hi; rw [h] at hmem; exact Finset.notMem_empty i hmem

private lemma min_abs_supportSet_pos {xBar : EuclideanSpace ℝ (Fin n)} (hxBar_ne : xBar ≠ 0) :
    0 < (supportSet xBar).inf' (supportSet_nonempty_of_ne_zero hxBar_ne) fun i ↦ |xBar.ofLp i| :=
  (Finset.lt_inf'_iff _).2 fun _ hi ↦ abs_pos.2 (mem_supportSet_iff.1 hi)

private lemma supportSet_subset_of_sub_norm_le_half_min
    {xBar z : EuclideanSpace ℝ (Fin n)} (hxBar_ne : xBar ≠ 0)
    (hz : ‖z - xBar‖ ≤ ((supportSet xBar).inf' (supportSet_nonempty_of_ne_zero hxBar_ne)
      fun i ↦ |xBar.ofLp i|) / 2) :
    supportSet xBar ⊆ supportSet z := by
  intro i hi
  have hm_pos := min_abs_supportSet_pos hxBar_ne
  have hm_le := Finset.inf'_le (f := fun j ↦ |xBar.ofLp j|) hi
  have hcoord : |(z - xBar).ofLp i| ≤ ‖z - xBar‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z - xBar) i
  simp only [PiLp.sub_apply] at hcoord
  refine mem_supportSet_iff.2 fun h0 ↦ ?_; rw [h0, zero_sub, abs_neg] at hcoord; linarith

private lemma smooth_upper_bound_lip
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ}
    (hsmooth : IsSmoothGradLip h L) (x z : EuclideanSpace ℝ (Fin n)) :
    h z ≤ h x + ⟪gradient h x, z - x⟫_ℝ + (L / 2) * ‖z - x‖ ^ 2 := by
  set d := z - x
  have hcont_grad : Continuous (gradient h) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
      (hsmooth.2.1.continuous_fderiv (by norm_num))
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ h (x + s • d)) ⟪gradient h (x + t • d), d⟫_ℝ t := fun t _ ↦ by
    have hfd : HasFDerivAt h (fderiv ℝ h (x + t • d)) (x + t • d) :=
      (hsmooth.2.1.contDiffAt.differentiableAt (by norm_num)).hasFDerivAt
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • d) d t := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const d).const_add x
    have hval : (fderiv ℝ h (x + t • d)) d = ⟪gradient h (x + t • d), d⟫_ℝ := by
      rw [gradient, InnerProductSpace.toDual_symm_apply]
    simpa only [Function.comp_def, hval] using hfd.comp_hasDerivAt t hline
  have hint_g : IntervalIntegrable (fun t : ℝ ↦ ⟪gradient h (x + t • d), d⟫_ℝ)
      MeasureTheory.volume 0 1 :=
    (((hcont_grad.comp (continuous_const.add (continuous_id.smul continuous_const))).inner
      continuous_const)).intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_g
  simp only [one_smul, zero_smul, add_zero, d, add_sub_cancel] at hftc
  have hmono : (∫ t in (0 : ℝ)..1, ⟪gradient h (x + t • d), d⟫_ℝ) ≤
      ∫ t in (0 : ℝ)..1, (⟪gradient h x, d⟫_ℝ + (L * ‖d‖ ^ 2) * t) := by
    refine intervalIntegral.integral_mono_on zero_le_one hint_g
      (Continuous.intervalIntegrable (by continuity) 0 1) fun t ht ↦ ?_
    have hcs : ⟪gradient h (x + t • d) - gradient h x, d⟫_ℝ ≤ L * ‖d‖ ^ 2 * t :=
      (real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_right (hsmooth.2.2 _ _)
        (norm_nonneg d)).trans_eq (by
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]; ring))
    rw [inner_sub_left] at hcs; linarith
  have hint_lin : (∫ t in (0 : ℝ)..1, (⟪gradient h x, d⟫_ℝ + (L * ‖d‖ ^ 2) * t)) =
      ⟪gradient h x, d⟫_ℝ + (L / 2) * ‖d‖ ^ 2 := by
    let P : ℝ → ℝ := fun s ↦ ⟪gradient h x, d⟫_ℝ * s + ((L * ‖d‖ ^ 2) / 2) * s ^ 2
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt P (⟪gradient h x, d⟫_ℝ + (L * ‖d‖ ^ 2) * s) s := fun s _ ↦ by
      convert ((hasDerivAt_id s).const_mul ⟪gradient h x, d⟫_ℝ).add
        ((hasDerivAt_pow 2 s).const_mul ((L * ‖d‖ ^ 2) / 2)) using 1
      · ext y; simp [P]
      · ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by continuity) 0 1)]
    dsimp only [P]; ring
  linarith

private lemma proxGradMin_composite_quad_bound
    {g : EuclideanSpace ℝ (Fin n) → EReal} {h : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ}
    (hass1 : SatisfiesAssump1 g h L) {α : ℝ} (hα : 0 < α)
    {y x z : EuclideanSpace ℝ (Fin n)} (hprox : IsProxGradMin g h α y x) (hgz : g z ≠ ⊤) :
    (TauCeti.erealCompositeObj h g x).toReal ≤ (TauCeti.erealCompositeObj h g z).toReal +
      ⟪(1 / α) • (x - y) + gradient h y - gradient h x, z - x⟫_ℝ +
      ((1 / (2 * α)) + 3 * L / 2) * ‖z - x‖ ^ 2 := by
  have hmin := hprox.2.2 z
  rw [← EReal.coe_toReal hprox.2.1 hprox.1, ← EReal.coe_toReal hgz (hass1.1.ne_bot z),
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hmin
  set u := x - (y - α • gradient h y)
  have hu_eq : u = (x - y) + α • gradient h y := by simp only [u]; abel
  have hz_eq : z - (y - α • gradient h y) = u + (z - x) := by simp only [u]; abel
  rw [hz_eq, norm_add_sq_real] at hmin
  have hdiv : (‖u‖ ^ 2 + 2 * ⟪u, z - x⟫_ℝ + ‖z - x‖ ^ 2) / (2 * α) - ‖u‖ ^ 2 / (2 * α) =
      (1 / α) * ⟪u, z - x⟫_ℝ + (1 / (2 * α)) * ‖z - x‖ ^ 2 := by ring
  have hlin : (1 / α) * ⟪u, z - x⟫_ℝ = ⟪(1 / α) • (x - y) + gradient h y, z - x⟫_ℝ := by
    simp [hu_eq, inner_add_left, inner_smul_left, mul_add, hα.ne']
  have hs := smooth_upper_bound_lip hass1.2.2.1 z x
  have hlip_in : ⟪gradient h z, x - z⟫_ℝ ≤ -⟪gradient h x, z - x⟫_ℝ + L * ‖z - x‖ ^ 2 := by
    have h1 : ⟪gradient h z, x - z⟫_ℝ =
        -⟪gradient h x, z - x⟫_ℝ + ⟪gradient h x - gradient h z, z - x⟫_ℝ := by
      rw [← neg_sub z x, inner_neg_right, inner_sub_left]; ring
    have h2 : ⟪gradient h x - gradient h z, z - x⟫_ℝ ≤ L * ‖z - x‖ ^ 2 :=
      (real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_right (hass1.2.2.1.2.2 x z)
        (norm_nonneg _)).trans_eq (by rw [norm_sub_rev]; ring))
    linarith
  rw [norm_sub_rev x z] at hs
  have hFx_tr : (TauCeti.erealCompositeObj h g x).toReal = h x + (g x).toReal := by
    rw [TauCeti.erealCompositeObj_eq_coe_compositeObj hprox.1 hprox.2.1,
      EReal.toReal_coe, TauCeti.compositeObj_def]
  have hFz_tr : (TauCeti.erealCompositeObj h g z).toReal = h z + (g z).toReal := by
    rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (hass1.1.ne_bot z) hgz,
      EReal.toReal_coe, TauCeti.compositeObj_def]
  have hinner_sub : ⟪(1 / α) • (x - y) + gradient h y, z - x⟫_ℝ - ⟪gradient h x, z - x⟫_ℝ =
      ⟪(1 / α) • (x - y) + gradient h y - gradient h x, z - x⟫_ℝ := (inner_sub_left _ _ _).symm
  rw [hFx_tr, hFz_tr, ← hinner_sub, ← hlin]
  have h1 : (g x).toReal ≤ (g z).toReal + (1 / α) * ⟪u, z - x⟫_ℝ +
      (1 / (2 * α)) * ‖z - x‖ ^ 2 := by linarith [hmin, hdiv]
  have hquad_add : ((1 / (2 * α)) + 3 * L / 2) * ‖z - x‖ ^ 2 =
      (L / 2) * ‖z - x‖ ^ 2 + L * ‖z - x‖ ^ 2 + (1 / (2 * α)) * ‖z - x‖ ^ 2 := by ring
  rw [hquad_add]; linarith [hs, hlip_in, h1]

private lemma hasDerivAt_restrictedSlice_self_norm_sq
    {F : EuclideanSpace ℝ (Fin n) → EReal} {S : Finset (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hdiff : IsTwiceDiffAlongSupport F S x) :
    HasDerivAt (fun t : ℝ ↦ restrictedSlice F S x (t • restrictedGrad F S x))
      (‖restrictedGrad F S x‖ ^ 2) 0 := by
  set gS : EuclideanSpace ℝ S := restrictedGrad F S x
  have hfd0 : HasFDerivAt (restrictedSlice F S x)
      (fderiv ℝ (restrictedSlice F S x) 0) ((0 : ℝ) • gS) := by
    simpa only [zero_smul] using (hdiff.2.2.differentiableAt (by norm_num)).hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ ↦ t • gS) gS (0 : ℝ) := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const gS
  have hval : (fderiv ℝ (restrictedSlice F S x) 0) gS = ‖gS‖ ^ 2 := by
    rw [← InnerProductSpace.toDual_symm_apply, ← gradient, ← restrictedGrad_def,
      real_inner_self_eq_norm_sq]
  simpa only [Function.comp_def, hval] using hfd0.comp_hasDerivAt (0 : ℝ) hline

private lemma sq_norm_eq_zero_of_top_seq
    {g : EuclideanSpace ℝ (Fin n) → EReal} {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {S : Finset (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hdiff : IsTwiceDiffAlongSupport (TauCeti.erealCompositeObj h g) S x)
    (htop_seq : ∀ δ > 0, ∃ t ∈ Metric.ball (0 : ℝ) δ, t ≠ 0 ∧
      g (x + supportEmbed S (t • restrictedGrad (TauCeti.erealCompositeObj h g) S x)) = ⊤) :
    ‖restrictedGrad (TauCeti.erealCompositeObj h g) S x‖ ^ 2 = 0 := by
  let F := TauCeti.erealCompositeObj h g
  let φ : ℝ → ℝ := fun t ↦ restrictedSlice F S x (t • restrictedGrad F S x)
  have hφ_deriv : HasDerivAt φ (‖restrictedGrad F S x‖ ^ 2) 0 :=
    hasDerivAt_restrictedSlice_self_norm_sq hdiff
  choose t ht_ball ht_ne ht_top using fun m : ℕ ↦ htop_seq _ Nat.one_div_pos_of_nat
  have ht_tend : Tendsto t atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
    exact ⟨K, fun m hm ↦ (ht_ball m).trans_le (le_trans (by gcongr) hK.le)⟩
  have hφ_zero : ∀ m : ℕ, φ (t m) = 0 := fun m ↦ by
    dsimp only [φ, F]; rw [restrictedSlice_def, TauCeti.erealCompositeObj_eq_top_iff.2 (ht_top m)]
    exact EReal.toReal_top
  have hφ0 : φ 0 = 0 := tendsto_nhds_unique
    ((hφ_deriv.continuousAt.tendsto.comp ht_tend).congr fun m ↦ hφ_zero m) tendsto_const_nhds
  have hsl := (hasDerivAt_iff_tendsto_slope_zero.1 hφ_deriv).comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht_tend (Eventually.of_forall ht_ne))
  refine tendsto_nhds_unique (hsl.congr fun m ↦ ?_) tendsto_const_nhds
  simp [(hφ_zero m).trans hφ0.symm]

private lemma norm_restrictedGrad_le_of_proxGradMin
    {g : EuclideanSpace ℝ (Fin n) → EReal} {h : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ}
    (hass1 : SatisfiesAssump1 g h L) {α : ℝ} (hα : 0 < α)
    {y x : EuclideanSpace ℝ (Fin n)} (hprox : IsProxGradMin g h α y x)
    {S : Finset (Fin n)}
    (hdiff : IsTwiceDiffAlongSupport (TauCeti.erealCompositeObj h g) S x) :
    ‖restrictedGrad (TauCeti.erealCompositeObj h g) S x‖ ≤ (1 / α + L) * ‖x - y‖ := by
  let F := TauCeti.erealCompositeObj h g
  set gS : EuclideanSpace ℝ S := restrictedGrad F S x
  let φ : ℝ → ℝ := fun t ↦ restrictedSlice F S x (t • gS)
  by_cases htop_seq : ∀ δ > 0, ∃ t ∈ Metric.ball (0 : ℝ) δ, t ≠ 0 ∧
      g (x + supportEmbed S (t • gS)) = ⊤
  · have hg0 : gS = 0 :=
      norm_eq_zero.1 (sq_eq_zero_iff.1 (sq_norm_eq_zero_of_top_seq hdiff htop_seq))
    rw [hg0, norm_zero]
    exact mul_nonneg (add_nonneg (one_div_nonneg.2 hα.le) hass1.2.2.1.1) (norm_nonneg _)
  · push Not at htop_seq; obtain ⟨δ, hδ, hnot_top⟩ := htop_seq
    let w : EuclideanSpace ℝ (Fin n) := (1 / α) • (x - y) + gradient h y - gradient h x
    have hw_norm : ‖w‖ ≤ (1 / α + L) * ‖x - y‖ := by
      rw [show w = (1 / α) • (x - y) + (gradient h y - gradient h x) by simp only [w]; abel]
      calc ‖(1 / α) • (x - y) + (gradient h y - gradient h x)‖
          ≤ ‖(1 / α) • (x - y)‖ + ‖gradient h y - gradient h x‖ := norm_add_le _ _
        _ ≤ (1 / α) * ‖x - y‖ + L * ‖y - x‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.2 hα)]
            gcongr; exact hass1.2.2.1.2.2 _ _
        _ = (1 / α + L) * ‖x - y‖ := by rw [norm_sub_rev]; ring
    let C : ℝ := ((1 / (2 * α)) + 3 * L / 2) * ‖gS‖ ^ 2
    have hφ_deriv : HasDerivAt φ (‖gS‖ ^ 2) 0 := hasDerivAt_restrictedSlice_self_norm_sq hdiff
    have hsl_lim : Tendsto (fun t : ℝ ↦ (φ t - φ 0) / t) (𝓝[<] 0) (𝓝 (‖gS‖ ^ 2)) :=
      (hasDerivAt_iff_tendsto_slope_zero.1 hφ_deriv).mono_left
        (nhdsWithin_mono 0 fun _ ht ↦ ne_of_lt ht) |>.congr fun t ↦ by simp [div_eq_inv_mul]
    have hrhs_lim : Tendsto (fun t : ℝ ↦ ‖w‖ * ‖gS‖ + C * (-t)) (𝓝[<] 0) (𝓝 (‖w‖ * ‖gS‖)) := by
      have h0 : Tendsto (fun t : ℝ ↦ ‖w‖ * ‖gS‖ + C * (-t)) (𝓝 (0 : ℝ))
          (𝓝 (‖w‖ * ‖gS‖ + C * (-(0 : ℝ)))) :=
        tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_id.neg)
      rw [neg_zero, mul_zero, add_zero] at h0; exact h0.mono_left nhdsWithin_le_nhds
    have hev_neg : ∀ᶠ t : ℝ in 𝓝[<] 0, (φ t - φ 0) / t ≤ ‖w‖ * ‖gS‖ + C * (-t) := by
      filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.2 hδ)] with t ht
      have htb : t ∈ Metric.ball (0 : ℝ) δ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg ht.2]; linarith [ht.1]
      have hqb := proxGradMin_composite_quad_bound hass1 hα hprox (hnot_top t htb ht.2.ne)
      have hnorm_dz : ‖(x + supportEmbed S (t • gS)) - x‖ = (-t) * ‖gS‖ := by
        rw [add_sub_cancel_left, norm_supportEmbed, norm_smul, Real.norm_eq_abs, abs_of_neg ht.2]
      have hcs : ⟪w, (x + supportEmbed S (t • gS)) - x⟫_ℝ ≤ ‖w‖ * ((-t) * ‖gS‖) :=
        (real_inner_le_norm _ _).trans_eq (by rw [hnorm_dz])
      rw [hnorm_dz] at hqb
      have hdiff_le : φ 0 - φ t ≤ (-t) * (‖w‖ * ‖gS‖ + C * (-t)) := by
        have hqb' : (F x).toReal ≤ (F (x + supportEmbed S (t • gS))).toReal +
            ⟪w, (x + supportEmbed S (t • gS)) - x⟫_ℝ +
            ((1 / (2 * α)) + 3 * L / 2) * ((-t) * ‖gS‖) ^ 2 := hqb
        have halg_eq : (-t) * (‖w‖ * ‖gS‖ + C * (-t)) =
            ‖w‖ * ((-t) * ‖gS‖) + ((1 / (2 * α)) + 3 * L / 2) * ((-t) * ‖gS‖) ^ 2 := by
          dsimp only [C]; ring
        rw [halg_eq]; dsimp only [φ]
        rw [restrictedSlice_def, restrictedSlice_def, zero_smul, map_zero, add_zero]
        linarith [hqb', hcs]
      rw [div_le_iff_of_neg ht.2]
      have hneg_eq : (‖w‖ * ‖gS‖ + C * (-t)) * t = -((-t) * (‖w‖ * ‖gS‖ + C * (-t))) := by ring
      rw [hneg_eq]; linarith [hdiff_le]
    have hsq_le : ‖gS‖ ^ 2 ≤ ‖w‖ * ‖gS‖ := le_of_tendsto_of_tendsto hsl_lim hrhs_lim hev_neg
    by_cases hg0 : ‖gS‖ = 0
    · rw [hg0]; exact mul_nonneg (add_nonneg (one_div_nonneg.2 hα.le) hass1.2.2.1.1) (norm_nonneg _)
    · exact (mul_le_mul_iff_left₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hg0))).1
        (by linarith [show ‖gS‖ ^ 2 = ‖gS‖ * ‖gS‖ by ring]) |>.trans hw_norm

private lemma restrictedGrad_limit_eq_zero
    {g : EuclideanSpace ℝ (Fin n) → EReal} {h : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ}
    (hass1 : SatisfiesAssump1 g h L) (hass2 : SatisfiesAssump2 (TauCeti.erealCompositeObj h g))
    (run : ScnPgRun g h) (hαL : run.α * L < 1)
    (hx0 : TauCeti.erealCompositeObj h g (run.x 0) ≠ ⊤) {xBar : EuclideanSpace ℝ (Fin n)}
    (hxBar_lim : Tendsto run.x atTop (𝓝 xBar)) (hyBar_lim : Tendsto run.y atTop (𝓝 xBar))
    (hdiff : IsTwiceDiffAlongSupport (TauCeti.erealCompositeObj h g) (supportSet xBar) xBar) :
    restrictedGrad (TauCeti.erealCompositeObj h g) (supportSet xBar) xBar = 0 := by
  let F := TauCeti.erealCompositeObj h g
  let SBar := supportSet xBar
  obtain ⟨_, _, _, _, _, FHat, htend_F, hΩ_crit⟩ :=
    scnPg_cluster_points_critical hass1 hass2 run hαL hx0
  have hFxBar_tr : (F xBar).toReal = FHat := by
    dsimp only [F]; rw [(hΩ_crit xBar hxBar_lim.mapClusterPt).1, EReal.toReal_coe]
  have hcont_grad : Continuous (gradient h) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
      (hass1.2.2.1.2.1.continuous_fderiv (by norm_num))
  have hy_prev_lim : Tendsto (fun k ↦ run.y (k - 1)) atTop (𝓝 xBar) := by
    rw [Metric.tendsto_atTop] at hyBar_lim ⊢; intro ε hε; obtain ⟨K, hK⟩ := hyBar_lim ε hε
    exact ⟨K + 1, fun k hk ↦ hK (k - 1) (by omega)⟩
  set gBar : EuclideanSpace ℝ SBar := restrictedGrad F SBar xBar
  let φ : ℝ → ℝ := fun t ↦ restrictedSlice F SBar xBar (t • gBar)
  have hsq0 : ‖gBar‖ ^ 2 = 0 := by
    by_cases htop_seq : ∀ δ > 0, ∃ t ∈ Metric.ball (0 : ℝ) δ, t ≠ 0 ∧
        g (xBar + supportEmbed SBar (t • gBar)) = ⊤
    · exact sq_norm_eq_zero_of_top_seq hdiff htop_seq
    · push Not at htop_seq; obtain ⟨δ, hδ, hnot_top⟩ := htop_seq
      let C : ℝ := ((1 / (2 * run.α)) + 3 * L / 2) * ‖gBar‖ ^ 2
      have hφ_deriv : HasDerivAt φ (‖gBar‖ ^ 2) 0 :=
        hasDerivAt_restrictedSlice_self_norm_sq hdiff
      have hsl_lim : Tendsto (fun t : ℝ ↦ (φ t - φ 0) / t) (𝓝[<] 0) (𝓝 (‖gBar‖ ^ 2)) :=
        (hasDerivAt_iff_tendsto_slope_zero.1 hφ_deriv).mono_left
          (nhdsWithin_mono 0 fun _ ht ↦ ne_of_lt ht) |>.congr fun t ↦ by simp [div_eq_inv_mul]
      have hrhs_lim : Tendsto (fun t : ℝ ↦ C * (-t)) (𝓝[<] 0) (𝓝 0) := by
        have h0 : Tendsto (fun t : ℝ ↦ C * (-t)) (𝓝 (0 : ℝ)) (𝓝 (C * (-(0 : ℝ)))) :=
          tendsto_const_nhds.mul tendsto_id.neg
        rw [neg_zero, mul_zero] at h0; exact h0.mono_left nhdsWithin_le_nhds
      have hev_neg : ∀ᶠ t : ℝ in 𝓝[<] 0, (φ t - φ 0) / t ≤ C * (-t) := by
        filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.2 hδ)] with t ht
        have htb : t ∈ Metric.ball (0 : ℝ) δ := by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg ht.2]; linarith [ht.1]
        set z := xBar + supportEmbed SBar (t • gBar)
        let wSeq : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦
          (1 / run.α) • (run.x k - run.y (k - 1)) + gradient h (run.y (k - 1)) -
            gradient h (run.x k)
        have hw_lim : Tendsto wSeq atTop (𝓝 0) := by
          have h1 : Tendsto (fun k ↦ (1 / run.α) • (run.x k - run.y (k - 1))) atTop (𝓝 0) := by
            simpa using (hxBar_lim.sub hy_prev_lim).const_smul (1 / run.α)
          have h2 : Tendsto (fun k ↦ gradient h (run.y (k - 1)) - gradient h (run.x k))
              atTop (𝓝 0) := by
            simpa using (hcont_grad.tendsto xBar |>.comp hy_prev_lim).sub
              (hcont_grad.tendsto xBar |>.comp hxBar_lim)
          simpa [wSeq, sub_eq_add_neg, add_assoc] using h1.add h2
        have hz_lim : Tendsto (fun k ↦ z - run.x k) atTop (𝓝 (z - xBar)) :=
          tendsto_const_nhds.sub hxBar_lim
        have hrhs_k : Tendsto (fun k ↦ (F z).toReal + ⟪wSeq k, z - run.x k⟫_ℝ +
            ((1 / (2 * run.α)) + 3 * L / 2) * ‖z - run.x k‖ ^ 2) atTop
            (𝓝 ((F z).toReal + ((1 / (2 * run.α)) + 3 * L / 2) * ‖z - xBar‖ ^ 2)) := by
          simpa using (tendsto_const_nhds.add (hw_lim.inner hz_lim)).add
            ((hz_lim.norm.pow 2).const_mul _)
        have hlim_le := le_of_tendsto_of_tendsto htend_F hrhs_k
          (eventually_atTop.2 ⟨1, fun k hk ↦
            proxGradMin_composite_quad_bound hass1 run.hα_pos (run.hprox k hk)
              (hnot_top t htb ht.2.ne)⟩)
        have hnorm_z : ‖z - xBar‖ ^ 2 = t ^ 2 * ‖gBar‖ ^ 2 := by
          rw [show z - xBar = supportEmbed SBar (t • gBar) by simp [z],
            norm_supportEmbed, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        have hq : φ 0 ≤ φ t + C * t ^ 2 := by
          dsimp only [φ]
          rw [restrictedSlice_def, restrictedSlice_def, zero_smul, map_zero, add_zero, hFxBar_tr]
          rw [hnorm_z] at hlim_le
          dsimp only [C]; linarith [show ((1 / (2 * run.α)) + 3 * L / 2) * (t ^ 2 * ‖gBar‖ ^ 2) =
            ((1 / (2 * run.α)) + 3 * L / 2) * ‖gBar‖ ^ 2 * t ^ 2 by ring]
        rw [div_le_iff_of_neg ht.2]; linarith [show C * (-t) * t = -(C * t ^ 2) by ring]
      exact le_antisymm (le_of_tendsto_of_tendsto hsl_lim hrhs_lim hev_neg) (sq_nonneg _)
  exact norm_eq_zero.1 (sq_eq_zero_iff.1 hsq0)

private lemma cubicSubproblemMin_inner_identities
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {gVec : V} {H : V →L[ℝ] V} {σ : ℝ} {d : V} (hd : IsCubicSubproblemMin gVec H σ d) :
    ⟪gVec, d⟫_ℝ + ⟪H d, d⟫_ℝ + (σ / 2) * ‖d‖ ^ 3 = 0 ∧
      -(σ / 2) * ‖d‖ ^ 3 ≤ ⟪H d, d⟫_ℝ := by
  let φ : ℝ → ℝ := fun t ↦ ⟪gVec, d⟫_ℝ * (1 + t) +
    ((1 / 2) * ⟪H d, d⟫_ℝ) * (1 + t) ^ 2 + ((σ / 6) * ‖d‖ ^ 3) * (1 + t) ^ 3
  have hmin : IsLocalMin φ 0 := by
    filter_upwards [eventually_gt_nhds (by norm_num : (-1 : ℝ) < 0)] with t ht
    have hnorm : ‖(1 + t) • d‖ ^ 3 = (1 + t) ^ 3 * ‖d‖ ^ 3 := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith), mul_pow]
    have hm := hd ((1 + t) • d)
    simp only [cubicSubproblemObj_def, inner_smul_right, map_smul, inner_smul_left,
      RCLike.conj_to_real, hnorm] at hm
    dsimp only [φ]; linarith [show (1 / 2 : ℝ) * ((1 + t) * ((1 + t) * ⟪H d, d⟫_ℝ)) =
      ((1 / 2) * ⟪H d, d⟫_ℝ) * (1 + t) ^ 2 by ring]
  have hd123 : HasDerivAt φ (⟪gVec, d⟫_ℝ + ⟪H d, d⟫_ℝ + (σ / 2) * ‖d‖ ^ 3) 0 := by
    have hbase : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add 1
    have hd1 : HasDerivAt (fun t : ℝ ↦ ⟪gVec, d⟫_ℝ * (1 + t)) ⟪gVec, d⟫_ℝ 0 := by
      simpa using hbase.const_mul ⟪gVec, d⟫_ℝ
    have hd2 : HasDerivAt (fun t : ℝ ↦ ((1 / 2) * ⟪H d, d⟫_ℝ) * (1 + t) ^ 2) ⟪H d, d⟫_ℝ 0 :=
      (((hasDerivAt_pow 2 (1 + (0 : ℝ))).comp (0 : ℝ) hbase).const_mul
        ((1 / 2) * ⟪H d, d⟫_ℝ)).congr_deriv (by simp; ring)
    have hd3 : HasDerivAt (fun t : ℝ ↦ ((σ / 6) * ‖d‖ ^ 3) * (1 + t) ^ 3) ((σ / 2) * ‖d‖ ^ 3) 0 :=
      (((hasDerivAt_pow 3 (1 + (0 : ℝ))).comp (0 : ℝ) hbase).const_mul
        ((σ / 6) * ‖d‖ ^ 3)).congr_deriv (by simp; ring)
    exact (hd1.add hd2).add hd3
  have hfo := IsLocalMin.hasDerivAt_eq_zero hmin hd123
  have hneg := hd (-d)
  simp only [cubicSubproblemObj_def, inner_neg_right, map_neg, inner_neg_left,
    neg_neg, norm_neg] at hneg
  exact ⟨hfo, by linarith⟩

private lemma isCubicSubproblemMin_cast {S₁ S₂ : Finset (Fin n)} (hS : S₁ = S₂)
    {gVec : EuclideanSpace ℝ S₁} {H : EuclideanSpace ℝ S₁ →L[ℝ] EuclideanSpace ℝ S₁}
    {σ : ℝ} {d : EuclideanSpace ℝ S₁} (hmin : IsCubicSubproblemMin gVec H σ d)
    {gVec' : EuclideanSpace ℝ S₂} {H' : EuclideanSpace ℝ S₂ →L[ℝ] EuclideanSpace ℝ S₂}
    {d' : EuclideanSpace ℝ S₂}
    (hg : gVec' = supportProj S₂ (supportEmbed S₁ gVec))
    (hH : ∀ u, H' u = supportProj S₂ (supportEmbed S₁ (H (supportProj S₁ (supportEmbed S₂ u)))))
    (hd : d' = supportProj S₂ (supportEmbed S₁ d)) :
    IsCubicSubproblemMin gVec' H' σ d' := by
  subst hS; simp only [supportProj_supportEmbed] at hg hd hH
  obtain rfl : H' = H := ContinuousLinearMap.ext hH
  subst hg hd; exact hmin

private lemma scnPg_hsub_on_SBar
    {g : EuclideanSpace ℝ (Fin n) → EReal} {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (run : ScnPgRun g h) {xBar : EuclideanSpace ℝ (Fin n)} (hxBar_ne : xBar ≠ 0)
    {k : ℕ} (hk : 1 ≤ k) (hSk : activeSubspace (run.x k) (run.ε k) = supportSet xBar) :
    let F := TauCeti.erealCompositeObj h g
    let S := activeSubspace (run.x k) (run.ε k)
    run.ω k * strictLipModRel (fun z ↦ restrictedHess F S z) (supportManifold (run.x k)) (run.x k) ≤
      run.Mval k ∧ 2 * (run.Mval k + run.c) / 3 ≤ run.σ k ∧
    IsCubicSubproblemMin (restrictedGrad F S (run.x k))
      (restrictedHess F S (run.x k) + run.η • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ S))
      (run.σ k) (run.d k) ∧
    IsBacktrackingResult F S (run.x k) (run.d k) run.η run.c run.q (run.β k) (run.y k) := by
  have hSne : (activeSubspace (run.x k) (run.ε k)).Nonempty := by
    rw [hSk]; exact supportSet_nonempty_of_ne_zero hxBar_ne
  have hsub_k := run.hsub k hk
  dsimp only at hsub_k; simp only [hSne, ↓reduceIte] at hsub_k; exact hsub_k

private lemma scnPg_subproblem_on_SBar
    {g : EuclideanSpace ℝ (Fin n) → EReal} {h : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ}
    (hass1 : SatisfiesAssump1 g h L) (run : ScnPgRun g h)
    {xBar : EuclideanSpace ℝ (Fin n)} (hxBar_ne : xBar ≠ 0)
    {k : ℕ} (hk : 1 ≤ k) (hxk_top : TauCeti.erealCompositeObj h g (run.x k) ≠ ⊤)
    (hSk : activeSubspace (run.x k) (run.ε k) = supportSet xBar) :
    let F := TauCeti.erealCompositeObj h g
    let SBar := supportSet xBar
    let dkS : EuclideanSpace ℝ SBar :=
      supportProj SBar (supportEmbed (activeSubspace (run.x k) (run.ε k)) (run.d k))
    supportEmbed SBar dkS = supportEmbed (activeSubspace (run.x k) (run.ε k)) (run.d k) ∧
      ‖dkS‖ = ‖run.d k‖ ∧ 0 ≤ run.σ k ∧
      LinearMap.IsSymmetric (restrictedHess F SBar (run.x k) +
        run.η • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ SBar)).toLinearMap ∧
      IsCubicSubproblemMin (restrictedGrad F SBar (run.x k))
        (restrictedHess F SBar (run.x k) + run.η • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ SBar))
        (run.σ k) dkS := by
  intro F SBar dkS
  obtain ⟨hMval_k, hσ_k, hd_min, _⟩ := scnPg_hsub_on_SBar run hxBar_ne hk hSk
  have hdk_embed : supportEmbed SBar dkS =
      supportEmbed (activeSubspace (run.x k) (run.ε k)) (run.d k) := by
    refine supportEmbed_supportProj_eq_self ?_
    dsimp only [SBar]; rw [← hSk]; exact supportSet_supportEmbed_subset _ (run.d k)
  have hdk_norm : ‖dkS‖ = ‖run.d k‖ := by
    rw [← norm_supportEmbed SBar dkS, hdk_embed, norm_supportEmbed]
  have hMval_nonneg : 0 ≤ run.Mval k := by
    have h1 := strictLipModRel_nonneg (fun z ↦ restrictedHess (TauCeti.erealCompositeObj h g)
      (activeSubspace (run.x k) (run.ε k)) z) (supportManifold (run.x k)) (run.x k)
    have hω := run.hω k; have hωBar := run.hωBar_gt
    exact le_trans (mul_nonneg (by linarith) h1) hMval_k
  have hdiff_k : IsTwiceDiffAlongSupport F SBar (run.x k) := by
    dsimp only [F, SBar]; rw [← hSk]
    exact (hass1.2.2.2.1 (run.x k) hxk_top _ (activeSubspace_subset_supportSet (run.hε k))).1
  refine ⟨hdk_embed, hdk_norm, by linarith [run.hc_pos], ?_, ?_⟩
  · intro v w
    change ⟪(restrictedHess F SBar (run.x k) +
        run.η • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ SBar)) v, w⟫_ℝ =
      ⟪v, (restrictedHess F SBar (run.x k) +
        run.η • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ SBar)) w⟫_ℝ
    simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_left,
      inner_add_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    exact congrArg (· + run.η * ⟪v, w⟫_ℝ) (isSelfAdjoint_restrictedHess hdiff_k v w)
  · refine isCubicSubproblemMin_cast hSk hd_min ?_ ?_ rfl
    · generalize hS : activeSubspace (run.x k) (run.ε k) = S at hSk ⊢; subst hSk; simp [F, SBar]
    · intro u
      generalize hS : activeSubspace (run.x k) (run.ε k) = S at hSk ⊢; subst hSk; simp [F, SBar]

private lemma supportZeroOutside_close_and_mem_supportManifold
    {xBar x : EuclideanSpace ℝ (Fin n)} (hxBar_ne : xBar ≠ 0)
    {δ : ℝ} (hδ_pos : 0 < δ)
    (hδ_m : δ ≤ ((supportSet xBar).inf' (supportSet_nonempty_of_ne_zero hxBar_ne)
      fun i ↦ |xBar.ofLp i|) / 4) (hx_close : ‖x - xBar‖ ≤ δ / 2) :
    let SBar := supportSet xBar
    let xHat := supportZeroOutside SBar x
    ‖xHat - xBar‖ ≤ δ / 2 ∧ xHat ∈ supportManifold xBar ∧
      ∀ w : EuclideanSpace ℝ SBar, ‖w‖ ≤ δ / 2 →
        xHat + supportEmbed SBar w ∈ supportManifold xBar ∩ Metric.closedBall xBar δ ∧
        x + supportEmbed SBar w ∈ Metric.closedBall xBar δ := by
  intro SBar xHat
  set mBar : ℝ := SBar.inf' (supportSet_nonempty_of_ne_zero hxBar_ne) fun i ↦ |xBar.ofLp i|
  have hmBar_pos : 0 < mBar := min_abs_supportSet_pos hxBar_ne
  have hxHat_norm : ‖xHat - xBar‖ ≤ ‖x - xBar‖ := by
    have hsq : ‖xHat - xBar‖ ^ 2 ≤ ‖x - xBar‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      by_cases hi : i ∈ SBar
      · exact (by simp [xHat, supportZeroOutside_def, hi] :
          (xHat.ofLp i - xBar.ofLp i) ^ 2 = (x.ofLp i - xBar.ofLp i) ^ 2).le
      · have hxBar0 : xBar.ofLp i = 0 := by by_contra hne; exact hi (mem_supportSet_iff.2 hne)
        simp only [xHat, supportZeroOutside_def, supportEmbed_apply_notMem _ hi,
          hxBar0, zero_sub, neg_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        exact sq_nonneg _
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq
  have hxHat_le : ‖xHat - xBar‖ ≤ δ / 2 := hxHat_norm.trans hx_close
  have hxHat_man : xHat ∈ supportManifold xBar := by
    rw [mem_supportManifold_iff]
    refine Finset.Subset.antisymm (fun i hi ↦ ?_)
      (supportSet_subset_of_sub_norm_le_half_min hxBar_ne (by linarith))
    by_contra hnot
    have h0 : xHat.ofLp i = 0 := by
      simp only [xHat, supportZeroOutside_def]; exact supportEmbed_apply_notMem _ hnot
    exact mem_supportSet_iff.1 hi h0
  refine ⟨hxHat_le, hxHat_man, fun w hw ↦ ?_⟩
  have hball_xHat : xHat + supportEmbed SBar w ∈ Metric.closedBall xBar δ := by
    rw [Metric.mem_closedBall, dist_eq_norm,
      show xHat + supportEmbed SBar w - xBar = (xHat - xBar) + supportEmbed SBar w by abel]
    have htri :=
      (norm_add_le (xHat - xBar) (supportEmbed SBar w)).trans_eq (by rw [norm_supportEmbed])
    linarith
  have hball_x : x + supportEmbed SBar w ∈ Metric.closedBall xBar δ := by
    rw [Metric.mem_closedBall, dist_eq_norm,
      show x + supportEmbed SBar w - xBar = (x - xBar) + supportEmbed SBar w by abel]
    have htri := (norm_add_le (x - xBar) (supportEmbed SBar w)).trans_eq (by rw [norm_supportEmbed])
    linarith
  have hman_w : xHat + supportEmbed SBar w ∈ supportManifold xBar := by
    rw [mem_supportManifold_iff]
    have hnorm_w : ‖(xHat + supportEmbed SBar w) - xBar‖ ≤ mBar / 2 := by
      have h1 : ‖(xHat + supportEmbed SBar w) - xBar‖ ≤ δ := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hball_xHat
      linarith
    refine Finset.Subset.antisymm (fun i hi ↦ ?_)
      (supportSet_subset_of_sub_norm_le_half_min hxBar_ne hnorm_w)
    by_contra hnot
    have h0 : (xHat + supportEmbed SBar w).ofLp i = 0 := by
      rw [PiLp.add_apply]; dsimp only [xHat]
      rw [supportZeroOutside_def, supportEmbed_apply_notMem _ hnot,
        supportEmbed_apply_notMem _ hnot, add_zero]
    exact mem_supportSet_iff.1 hi h0
  exact ⟨⟨hman_w, hball_xHat⟩, hball_x⟩

private lemma local_hessian_variation_bound
    {F : EuclideanSpace ℝ (Fin n) → EReal} {xBar : EuclideanSpace ℝ (Fin n)}
    (hxBar_ne : xBar ≠ 0) {η M : ℝ} (hη : 0 < η) (hM : 0 ≤ M)
    {δ_x δ_u : ℝ} (hδ_x : 0 < δ_x) (hδ_u : 0 < δ_u)
    (hucont : ∀ z₁ ∈ Metric.closedBall xBar δ_x, ∀ z₂ ∈ Metric.closedBall xBar δ_x,
      dist z₁ z₂ < δ_u →
        dist (restrictedHess F (supportSet xBar) z₁)
          (restrictedHess F (supportSet xBar) z₂) ≤ η / 4)
    (hlip_or_zero : M = 0 ∨ ∃ δ₁ > 0,
      ∀ z₁ ∈ Metric.closedBall xBar δ₁ ∩ supportManifold xBar,
      ∀ z₂ ∈ Metric.closedBall xBar δ₁ ∩ supportManifold xBar,
        dist (restrictedHess F (supportSet xBar) z₁)
          (restrictedHess F (supportSet xBar) z₂) ≤ M * dist z₁ z₂) :
    ∃ δBar > 0, δBar ≤ δ_x ∧
      ∀ x : EuclideanSpace ℝ (Fin n), ‖x - xBar‖ ≤ δBar / 2 →
      ∀ w : EuclideanSpace ℝ (supportSet xBar), ‖w‖ ≤ δBar / 2 →
        ‖restrictedHess F (supportSet xBar) (x + supportEmbed (supportSet xBar) w) -
          restrictedHess F (supportSet xBar) x‖ ≤ η / 2 + M * ‖w‖ := by
  let SBar := supportSet xBar
  set mBar : ℝ := SBar.inf' (supportSet_nonempty_of_ne_zero hxBar_ne) fun i ↦ |xBar.ofLp i|
  have hmBar_pos : 0 < mBar := min_abs_supportSet_pos hxBar_ne
  rcases hlip_or_zero with rfl | ⟨δ₁, hδ₁, hlip⟩
  · refine ⟨min δ_x (δ_u / 2), lt_min hδ_x (half_pos hδ_u), min_le_left _ _, fun x hx w hw ↦ ?_⟩
    have hx_ball : x ∈ Metric.closedBall xBar δ_x := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      linarith [min_le_left δ_x (δ_u / 2), norm_nonneg (x - xBar)]
    have hxw_ball : x + supportEmbed SBar w ∈ Metric.closedBall xBar δ_x := by
      rw [Metric.mem_closedBall, dist_eq_norm,
        show x + supportEmbed SBar w - xBar = (x - xBar) + supportEmbed SBar w by abel]
      have htri :=
        (norm_add_le (x - xBar) (supportEmbed SBar w)).trans_eq (by rw [norm_supportEmbed])
      linarith [min_le_left δ_x (δ_u / 2)]
    have h1 := hucont _ hxw_ball _ hx_ball (by
      rw [dist_eq_norm, add_sub_cancel_left, norm_supportEmbed]
      linarith [min_le_right δ_x (δ_u / 2)])
    rw [dist_eq_norm] at h1; linarith
  · set δBar : ℝ := min δ_x (min δ₁ (min (δ_u / 2) (mBar / 4)))
    have hδBar_pos : 0 < δBar :=
      lt_min hδ_x (lt_min hδ₁ (lt_min (half_pos hδ_u) (div_pos hmBar_pos (by norm_num))))
    have hδBar_x : δBar ≤ δ_x := min_le_left _ _
    have hδBar_1 : δBar ≤ δ₁ := (min_le_right _ _).trans (min_le_left _ _)
    have hδBar_u : δBar ≤ δ_u / 2 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hδBar_m : δBar ≤ mBar / 4 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    refine ⟨δBar, hδBar_pos, hδBar_x, fun x hx w hw ↦ ?_⟩
    obtain ⟨hxHat_le, hxHat_man, hprop⟩ :=
      supportZeroOutside_close_and_mem_supportManifold hxBar_ne hδBar_pos hδBar_m hx
    obtain ⟨⟨hxHatw_man, hxHatw_ball⟩, hxw_ball⟩ := hprop w hw
    set xHat := supportZeroOutside SBar x
    have hdist_xHat_x : dist xHat x < δ_u := by
      calc dist xHat x ≤ dist xHat xBar + dist xBar x := dist_triangle _ _ _
        _ = ‖xHat - xBar‖ + ‖x - xBar‖ := by rw [dist_eq_norm, dist_eq_norm, norm_sub_rev xBar x]
        _ ≤ δBar / 2 + δBar / 2 := add_le_add hxHat_le hx
        _ < δ_u := by linarith
    have ht1 := hucont _ (hxw_ball.trans hδBar_x) _ (hxHatw_ball.trans hδBar_x) (by
      rw [dist_eq_norm, add_sub_add_right_eq_sub, norm_sub_rev, ← dist_eq_norm]; exact hdist_xHat_x)
    have ht2 := hlip _ ⟨hxHatw_ball.trans hδBar_1, hxHatw_man⟩ _
      ⟨by rw [Metric.mem_closedBall, dist_eq_norm]; linarith, hxHat_man⟩
    have ht3 := hucont _ (by rw [Metric.mem_closedBall, dist_eq_norm]; linarith) _
      (by rw [Metric.mem_closedBall, dist_eq_norm]; linarith) hdist_xHat_x
    have hdist_w : dist (xHat + supportEmbed SBar w) xHat = ‖w‖ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_supportEmbed]
    rw [hdist_w] at ht2; rw [← dist_eq_norm]
    calc dist (restrictedHess F SBar (x + supportEmbed SBar w)) (restrictedHess F SBar x)
        ≤ dist (restrictedHess F SBar (x + supportEmbed SBar w))
            (restrictedHess F SBar (xHat + supportEmbed SBar w)) +
          dist (restrictedHess F SBar (xHat + supportEmbed SBar w)) (restrictedHess F SBar xHat) +
          dist (restrictedHess F SBar xHat) (restrictedHess F SBar x) := by
          linarith [dist_triangle (restrictedHess F SBar (x + supportEmbed SBar w))
            (restrictedHess F SBar (xHat + supportEmbed SBar w)) (restrictedHess F SBar x),
            dist_triangle (restrictedHess F SBar (xHat + supportEmbed SBar w))
              (restrictedHess F SBar xHat) (restrictedHess F SBar x)]
      _ ≤ η / 4 + M * ‖w‖ + η / 4 := add_le_add (add_le_add ht1 ht2) ht3
      _ = η / 2 + M * ‖w‖ := by ring

private lemma cubic_backtracking_accept_of_hess_bound
    {g : EuclideanSpace ℝ (Fin n) → EReal} {h : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ}
    (hass1 : SatisfiesAssump1 g h L)
    {x : EuclideanSpace ℝ (Fin n)} (hx_top : TauCeti.erealCompositeObj h g x ≠ ⊤)
    {S : Finset (Fin n)} (hSx : S ⊆ supportSet x)
    {η c M σ : ℝ} (hc : 0 < c) (hη : 0 < η) (hM : 0 ≤ M) (hσ : 2 * (M + c) / 3 ≤ σ)
    {d : EuclideanSpace ℝ S}
    (hd : IsCubicSubproblemMin
      (restrictedGrad (TauCeti.erealCompositeObj h g) S x)
      (restrictedHess (TauCeti.erealCompositeObj h g) S x +
        η • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ S)) σ d)
    {β : ℝ} (hβ : β ∈ Set.Ioc (0 : ℝ) 1)
    (hsupp : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      supportSet (x + t • supportEmbed S (β • d)) = supportSet x)
    (hdiff : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      IsTwiceDiffAlongSupport (TauCeti.erealCompositeObj h g) S (x + t • supportEmbed S (β • d)))
    (hhess : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖restrictedHess (TauCeti.erealCompositeObj h g) S (x + t • supportEmbed S (β • d)) -
        restrictedHess (TauCeti.erealCompositeObj h g) S x‖ ≤
          M * t * ‖supportEmbed S (β • d)‖ + η / 2) :
    AcceptsCubicBacktracking (TauCeti.erealCompositeObj h g) x
      (subspaceTrialPoint S x d β) η c := by
  let F := TauCeti.erealCompositeObj h g
  obtain ⟨hfo, hso⟩ := cubicSubproblemMin_inner_identities hd
  simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_left,
    inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq] at hfo hso
  set dβ : EuclideanSpace ℝ (Fin n) := supportEmbed S (β • d)
  have hdβ_norm : ‖dβ‖ = β * ‖d‖ := by
    rw [norm_supportEmbed, norm_smul, Real.norm_of_nonneg hβ.1.le]
  have hcub := inexact_cubic_upper (supportSet_supportEmbed_subset S (β • d)) hSx
    hsupp hdiff hM (half_pos hη).le hhess
  simp only [map_smul, supportProj_supportEmbed, inner_smul_right, inner_smul_left,
    RCLike.conj_to_real, norm_smul, norm_supportEmbed, Real.norm_of_nonneg hβ.1.le] at hcub
  have hnonneg : 0 ≤ β - β ^ 2 / 2 := by nlinarith [hβ.1, hβ.2]
  have hneg_hess : -⟪restrictedHess F S x d, d⟫_ℝ ≤ η * ‖d‖ ^ 2 + (σ / 2) * ‖d‖ ^ 3 := by
    linarith only [hso]
  have hquad_term : (β ^ 2 / 2 - β) * ⟪restrictedHess F S x d, d⟫_ℝ ≤
      (β - β ^ 2 / 2) * (η * ‖d‖ ^ 2 + (σ / 2) * ‖d‖ ^ 3) :=
    (mul_le_mul_of_nonneg_left hneg_hess hnonneg).trans_eq' (by ring)
  have hcub_coeff : M * β ^ 3 / 6 + (β - β ^ 2 / 2) * (σ / 2) - σ * β / 2 ≤ -(c / 6) * β ^ 3 := by
    have hβ_cu_sq : β ^ 3 ≤ β ^ 2 := by
      calc β ^ 3 = β * β ^ 2 := by ring
        _ ≤ 1 * β ^ 2 := mul_le_mul_of_nonneg_right hβ.2 (sq_nonneg β)
        _ = β ^ 2 := one_mul _
    have hprod : ((M + c) / 6) * β ^ 3 ≤ (σ / 4) * β ^ 2 :=
      (mul_le_mul_of_nonneg_right (by linarith only [hσ]) (pow_nonneg hβ.1.le 3)).trans
        (mul_le_mul_of_nonneg_left hβ_cu_sq (by linarith [hσ, hM, hc]))
    linarith only [hprod, show M * β ^ 3 / 6 + (β - β ^ 2 / 2) * (σ / 2) - σ * β / 2 -
      -(c / 6) * β ^ 3 = ((M + c) / 6) * β ^ 3 - (σ / 4) * β ^ 2 by ring]
  have h3_mul : (M * β ^ 3 / 6 + (β - β ^ 2 / 2) * (σ / 2) - σ * β / 2) *
      ‖d‖ ^ 3 ≤ -(c / 6) * (β * ‖d‖) ^ 3 :=
    (mul_le_mul_of_nonneg_right hcub_coeff (pow_nonneg (norm_nonneg d) 3)).trans_eq (by ring)
  have hg : ⟪restrictedGrad F S x, d⟫_ℝ =
      -⟪restrictedHess F S x d, d⟫_ℝ - η * ‖d‖ ^ 2 - (σ / 2) * ‖d‖ ^ 3 := by linarith only [hfo]
  have halg : ⟪restrictedGrad F S x, d⟫_ℝ * β +
      (1 / 2 : ℝ) * (β * (β * ⟪restrictedHess F S x d, d⟫_ℝ)) +
      ((η / 2) / 2) * (β * ‖d‖) ^ 2 + (M / 6) * (β * ‖d‖) ^ 3 =
      (β ^ 2 / 2 - β) * ⟪restrictedHess F S x d, d⟫_ℝ +
        ((η / 4) * β ^ 2 - η * β) * ‖d‖ ^ 2 -
        (σ * β / 2) * ‖d‖ ^ 3 + (M * β ^ 3 / 6) * ‖d‖ ^ 3 := by rw [hg]; ring
  have hη_term : (β - β ^ 2 / 2) * (η * ‖d‖ ^ 2 + (σ / 2) * ‖d‖ ^ 3) +
      ((η / 4) * β ^ 2 - η * β) * ‖d‖ ^ 2 =
      -(η / 4) * (β * ‖d‖) ^ 2 + ((β - β ^ 2 / 2) * (σ / 2)) * ‖d‖ ^ 3 := by ring
  have hreal_dec : (F (x + dβ)).toReal ≤
      (F x).toReal - ((η / 4) * (β * ‖d‖) ^ 2 + (c / 6) * (β * ‖d‖) ^ 3) := by
    rw [← map_smul] at hcub; linarith only [hcub, halg, hquad_term, hη_term, h3_mul]
  have hy_diff : IsTwiceDiffAlongSupport F S (x + dβ) := by
    simpa [dβ] using hdiff 1 ⟨zero_le_one, le_rfl⟩
  have hnorm_sub : ‖subspaceTrialPoint S x d β - x‖ = β * ‖d‖ := by
    rw [subspaceTrialPoint_def, add_sub_cancel_left, hdβ_norm]
  change F (x + dβ) ≤ F x - (((η / 4) * ‖subspaceTrialPoint S x d β - x‖ ^ 2 +
    (c / 6) * ‖subspaceTrialPoint S x d β - x‖ ^ 3 : ℝ) : EReal)
  rw [hnorm_sub, ← EReal.coe_toReal hy_diff.2.1 hy_diff.1,
    ← EReal.coe_toReal (show F x ≠ ⊤ from hx_top)
      (TauCeti.erealCompositeObj_ne_bot hass1.1.ne_bot _), ← EReal.coe_sub, EReal.coe_le_coe_iff]
  exact hreal_dec

end LocalComplexityHelpers

/-! ### Theorem 6: Eventual Unit Stepsize and Local Hessian Variation -/

section UnitStepsize

variable {n : ℕ}

/-- **Theorem 6**: under Assumptions 1–3, the KL
property, `0 < α < 1/L`, `F(x⁰) < +∞`, convergence `{x^k}, {y^k} → \overline{x} ≠ 0`,
`ε_k → 0`, and finite support identification `S^k = \overline{S}` for `k ≥ K₁`:
(i) `‖g^k‖`, `‖H^k‖`, and `‖d^k‖` are uniformly bounded for `k ≥ 1` with `S^k ≠ ∅`;
(ii) `β_k ≥ β_low > 0` for all sufficiently large `k`;
(iii) `‖d^k‖ → 0` as `k → +∞`;
(iv) there exists `KHat` such that `S^k = \overline{S}` and `β_k = 1` for all `k ≥ KHat`;
(v) `‖∇²_{\overline{S}} F(x^k + t d^k) - ∇²_{\overline{S}} F(x^k)‖ ≤ η/2 + M(\overline{x}) t ‖d^k‖`
for all `k ≥ KHat` and `t ∈ [0, 1]`. -/
theorem scnPg_unit_stepsize_local
    {g : EuclideanSpace ℝ (Fin n) → EReal} {h : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ}
    (hass1 : SatisfiesAssump1 g h L)
    (hass2 : SatisfiesAssump2 (TauCeti.erealCompositeObj h g))
    (_hkl : IsPaperKLFun (TauCeti.erealCompositeObj h g))
    (hass3 : SatisfiesAssump3 (TauCeti.erealCompositeObj h g))
    (run : ScnPgRun g h) (hαL : run.α * L < 1)
    (hx0 : TauCeti.erealCompositeObj h g (run.x 0) ≠ ⊤)
    {xBar : EuclideanSpace ℝ (Fin n)}
    (hxBar_lim : Tendsto run.x atTop (𝓝 xBar))
    (_hyBar_lim : Tendsto run.y atTop (𝓝 xBar))
    (hxBar_ne : xBar ≠ 0)
    (_hε_lim : Tendsto run.ε atTop (𝓝 0))
    (hsupp_id : ∃ K₁ : ℕ, ∀ k ≥ K₁, activeSubspace (run.x k) (run.ε k) = supportSet xBar) :
    let F := TauCeti.erealCompositeObj h g
    let SBar := supportSet xBar
    let MBar := ((run.ωBar + 1) / 2) *
      strictLipModRel (fun w ↦ restrictedHess F SBar w) (supportManifold xBar) xBar
    (∃ CHat₅ > 0, ∀ k ≥ 1, (activeSubspace (run.x k) (run.ε k)).Nonempty →
      ‖restrictedGrad F (activeSubspace (run.x k) (run.ε k)) (run.x k)‖ ≤ CHat₅ ∧
      ‖restrictedHess F (activeSubspace (run.x k) (run.ε k)) (run.x k)‖ ≤ CHat₅ ∧
      ‖run.d k‖ ≤ CHat₅) ∧
    (∃ βLow > 0, ∃ K₂ : ℕ, ∀ k ≥ K₂, βLow ≤ run.β k) ∧
    Tendsto (fun k ↦ ‖run.d k‖) atTop (𝓝 0) ∧
    ∃ KHat : ℕ,
      (∀ k ≥ KHat, activeSubspace (run.x k) (run.ε k) = SBar ∧ run.β k = 1) ∧
      ∀ k ≥ KHat, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        let dkS : EuclideanSpace ℝ SBar :=
          supportProj SBar (supportEmbed (activeSubspace (run.x k) (run.ε k)) (run.d k))
        ‖restrictedHess F SBar (run.x k + supportEmbed SBar (t • dkS)) -
          restrictedHess F SBar (run.x k)‖ ≤ run.η / 2 + MBar * t * ‖run.d k‖ := by
  intro F SBar MBar
  obtain ⟨K₁, hK₁⟩ := hsupp_id
  obtain ⟨hall_dec, _⟩ := scnPg_proxGrad_descent hass1 run hx0
  obtain ⟨hsum_sq, _, htend_adj1, _, _, _, _⟩ := scnPg_tendsto_adjacent hass1 run hαL hx0
  obtain ⟨_, _, _, _, _, _, _, hΩ_crit⟩ := scnPg_cluster_points_critical hass1 hass2 run hαL hx0
  have hFxBar_eq := (hΩ_crit xBar hxBar_lim.mapClusterPt).1
  have hcrit := (hΩ_crit xBar hxBar_lim.mapClusterPt).2
  have hFxBar_top : F xBar ≠ ⊤ := by
    change TauCeti.erealCompositeObj h g xBar ≠ ⊤; rw [hFxBar_eq]; exact EReal.coe_ne_top _
  obtain ⟨⟨δ_x, hδ_x, hdiff_ball, hucont_ball⟩, hlsc_lip⟩ := hass3 xBar ⟨0, hcrit⟩
  set mBar : ℝ := SBar.inf' (supportSet_nonempty_of_ne_zero hxBar_ne) fun i ↦ |xBar.ofLp i|
  have hmBar_pos : 0 < mBar := min_abs_supportSet_pos hxBar_ne
  have hpart1 : ∃ CHat₅ > 0, ∀ k ≥ 1, (activeSubspace (run.x k) (run.ε k)).Nonempty →
      ‖restrictedGrad F (activeSubspace (run.x k) (run.ε k)) (run.x k)‖ ≤ CHat₅ ∧
      ‖restrictedHess F (activeSubspace (run.x k) (run.ε k)) (run.x k)‖ ≤ CHat₅ ∧
      ‖run.d k‖ ≤ CHat₅ := by
    obtain ⟨K_xy, hK_xy⟩ := Metric.tendsto_atTop.1 htend_adj1 1 zero_lt_one
    have hne_xy : (Finset.range (K_xy + 1)).Nonempty := ⟨0, Finset.mem_range.2 (Nat.succ_pos K_xy)⟩
    let B_xy : ℝ := max 1 ((Finset.range (K_xy + 1)).sup' hne_xy fun k ↦ ‖run.x k - run.y (k - 1)‖)
    have hB_xy : ∀ k : ℕ, ‖run.x k - run.y (k - 1)‖ ≤ B_xy := fun k ↦ by
      by_cases hk : K_xy ≤ k
      · have h1 := hK_xy k hk; rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h1
        exact h1.le.trans (le_max_left _ _)
      · exact (Finset.le_sup' (f := fun j ↦ ‖run.x j - run.y (j - 1)‖)
          (Finset.mem_range.2 (by omega))).trans (le_max_right _ _)
    obtain ⟨M_H, hM_H⟩ :=
      (isCompact_closedBall xBar δ_x).exists_bound_of_continuousOn hucont_ball.norm
    obtain ⟨K_ball, hK_ball⟩ := Metric.tendsto_atTop.1 hxBar_lim δ_x hδ_x
    let K₀ : ℕ := max 1 (max K₁ K_ball)
    have hne_H : (Finset.range (K₀ + 1)).Nonempty := ⟨0, Finset.mem_range.2 (Nat.succ_pos K₀)⟩
    let C_H : ℝ := max (max 0 M_H) ((Finset.range (K₀ + 1)).sup' hne_H fun k ↦
      ‖restrictedHess F (activeSubspace (run.x k) (run.ε k)) (run.x k)‖)
    have hH_bound : ∀ k ≥ 1,
        ‖restrictedHess F (activeSubspace (run.x k) (run.ε k)) (run.x k)‖ ≤ C_H := fun k _ ↦ by
      by_cases hk : K₀ ≤ k
      · have hSk : activeSubspace (run.x k) (run.ε k) = SBar :=
          hK₁ k ((le_max_left K₁ K_ball).trans ((le_max_right 1 _).trans hk))
        rw [hSk]
        have h1 := hM_H (run.x k) (by rw [Metric.mem_closedBall]; exact (hK_ball k
          ((le_max_right K₁ K_ball).trans ((le_max_right 1 _).trans hk))).le)
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h1
        exact h1.trans ((le_max_right 0 M_H).trans (le_max_left _ _))
      · exact (Finset.le_sup' (f := fun j ↦
          ‖restrictedHess F (activeSubspace (run.x j) (run.ε j)) (run.x j)‖)
          (Finset.mem_range.2 (by omega))).trans (le_max_right _ _)
    let CHat₄ : ℝ := max 1 (max ((1 / run.α + L) * B_xy) C_H)
    have hCHat₄_pos : 0 < CHat₄ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    let CHat₅ : ℝ := max CHat₄ ((9 / run.c) * (3 * CHat₄ / 2))
    refine ⟨CHat₅, lt_of_lt_of_le hCHat₄_pos (le_max_left _ _), fun k hk hSne ↦ ?_⟩
    have hg_le : ‖restrictedGrad F (activeSubspace (run.x k) (run.ε k)) (run.x k)‖ ≤ CHat₄ := by
      have hdiff_k := (hass1.2.2.2.1 (run.x k) (hall_dec k).1
        (activeSubspace (run.x k) (run.ε k)) (activeSubspace_subset_supportSet (run.hε k))).1
      exact ((norm_restrictedGrad_le_of_proxGradMin hass1 run.hα_pos (run.hprox k hk)
        hdiff_k).trans (mul_le_mul_of_nonneg_left (hB_xy k)
          (add_nonneg (one_div_nonneg.2 run.hα_pos.le) hass1.2.2.1.1))).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    have hH_le : ‖restrictedHess F (activeSubspace (run.x k) (run.ε k)) (run.x k)‖ ≤ CHat₄ :=
      (hH_bound k hk).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hsub_k := run.hsub k hk
    dsimp only at hsub_k; simp only [hSne, ↓reduceIte] at hsub_k
    obtain ⟨hMval_k, hσ_k, hd_min, _⟩ := hsub_k
    have hωk_nonneg : 0 ≤ run.ω k := by linarith [run.hω k, run.hωBar_gt]
    have hMval_nonneg : 0 ≤ run.Mval k :=
      le_trans (mul_nonneg hωk_nonneg (strictLipModRel_nonneg (fun z ↦ restrictedHess
        (TauCeti.erealCompositeObj h g) (activeSubspace (run.x k) (run.ε k)) z)
        (supportManifold (run.x k)) (run.x k))) hMval_k
    have hσ_ge_c : run.c / 9 ≤ run.σ k / 6 := by have hc_pos := run.hc_pos; linarith
    have hm_le0 := hd_min 0
    simp only [cubicSubproblemObj_def, add_apply, smul_apply, ContinuousLinearMap.id_apply,
      inner_zero_right, map_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, add_zero] at hm_le0
    set gk := restrictedGrad F (activeSubspace (run.x k) (run.ε k)) (run.x k)
    set Hk := restrictedHess F (activeSubspace (run.x k) (run.ε k)) (run.x k)
    have h1 : -CHat₄ * ‖run.d k‖ ≤ ⟪gk, run.d k⟫_ℝ := by
      have := mul_le_mul_of_nonneg_right hg_le (norm_nonneg (run.d k))
      linarith [(abs_le.1 (abs_real_inner_le_norm gk (run.d k))).1]
    have h2 : -(CHat₄ * ‖run.d k‖ ^ 2) ≤ ⟪Hk (run.d k), run.d k⟫_ℝ := by
      have hmul : ‖Hk (run.d k)‖ * ‖run.d k‖ ≤ CHat₄ * ‖run.d k‖ ^ 2 :=
        ((mul_le_mul_of_nonneg_right (Hk.le_opNorm _) (norm_nonneg _)).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hH_le (norm_nonneg _))
            (norm_nonneg _))).trans_eq (by ring)
      linarith [(abs_le.1 (abs_real_inner_le_norm (Hk (run.d k)) (run.d k))).1]
    have h3 : 0 ≤ run.η * ‖run.d k‖ ^ 2 := mul_nonneg run.hη_pos.le (sq_nonneg _)
    have h4 : (run.c / 9) * ‖run.d k‖ ^ 3 ≤ (run.σ k / 6) * ‖run.d k‖ ^ 3 :=
      mul_le_mul_of_nonneg_right hσ_ge_c (pow_nonneg (norm_nonneg _) 3)
    have hinner_exp : ⟪Hk (run.d k) + run.η • run.d k, run.d k⟫_ℝ =
        ⟪Hk (run.d k), run.d k⟫_ℝ + run.η * ‖run.d k‖ ^ 2 := by
      rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
    rw [hinner_exp] at hm_le0
    have hcube_le : (run.c / 9) * ‖run.d k‖ ^ 3 ≤
        CHat₄ * ‖run.d k‖ + (CHat₄ / 2) * ‖run.d k‖ ^ 2 := by linarith
    have hd_le : ‖run.d k‖ ≤ CHat₅ := by
      by_contra hgt; push Not at hgt
      have hgt1 : 1 < ‖run.d k‖ := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hgt
      have hgt2 : (9 / run.c) * (3 * CHat₄ / 2) < ‖run.d k‖ := lt_of_le_of_lt (le_max_right _ _) hgt
      have hsq : ‖run.d k‖ ≤ ‖run.d k‖ ^ 2 := by nlinarith
      have hc_pos := run.hc_pos
      have hmul : 3 * CHat₄ / 2 < (run.c / 9) * ‖run.d k‖ := by
        have := mul_lt_mul_of_pos_left hgt2 (div_pos hc_pos (by norm_num : (0 : ℝ) < 9))
        have hcancel : (run.c / 9) * ((9 / run.c) * (3 * CHat₄ / 2)) = 3 * CHat₄ / 2 := by
          field_simp [hc_pos.ne']
        linarith
      have hcube_gt : (3 * CHat₄ / 2) * ‖run.d k‖ ^ 2 < (run.c / 9) * ‖run.d k‖ ^ 3 :=
        (mul_lt_mul_of_pos_right hmul (sq_pos_of_pos (zero_lt_one.trans hgt1))).trans_eq (by ring)
      have hlin_sq : CHat₄ * ‖run.d k‖ ≤ CHat₄ * ‖run.d k‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hsq hCHat₄_pos.le
      linarith
    exact ⟨hg_le.trans (le_max_left _ _), hH_le.trans (le_max_left _ _), hd_le⟩
  obtain ⟨CHat₅, hCHat₅_pos, hCHat₅⟩ := hpart1
  obtain ⟨δ_u, hδ_u, hucont_δ⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_closedBall xBar δ_x).uniformContinuousOn_of_continuous hucont_ball)
    (run.η / 4) (div_pos run.hη_pos (by norm_num))
  set lip₀ : ℝ := strictLipModRel (fun w ↦ restrictedHess F SBar w) (supportManifold xBar) xBar
  have hlip₀_nonneg : 0 ≤ lip₀ := strictLipModRel_nonneg _ _ _
  have hMBar_nonneg : 0 ≤ MBar := mul_nonneg (by linarith [run.hωBar_gt]) hlip₀_nonneg
  have hsc_xBar := (hass1.2.2.2.1 xBar hFxBar_top SBar (Finset.Subset.refl _)).2
  have hlip_or_zero : MBar = 0 ∨ ∃ δ₁ > 0,
      ∀ z₁ ∈ Metric.closedBall xBar δ₁ ∩ supportManifold xBar,
      ∀ z₂ ∈ Metric.closedBall xBar δ₁ ∩ supportManifold xBar,
        dist (restrictedHess F SBar z₁) (restrictedHess F SBar z₂) ≤ MBar * dist z₁ z₂ := by
    rcases eq_or_lt_of_le hlip₀_nonneg with h0 | hpos
    · left; dsimp only [MBar]; change ((run.ωBar + 1) / 2) * lip₀ = 0; rw [← h0]; ring
    · right; exact exists_ball_lipschitz_of_gt_strictLipModRel hsc_xBar
        (by dsimp only [MBar]; nlinarith [run.hωBar_gt])
  obtain ⟨δBar, hδBar_pos, hδBar_x, hhess_var⟩ :=
    local_hessian_variation_bound hxBar_ne run.hη_pos hMBar_nonneg hδ_x hδ_u
      (fun z₁ hz₁ z₂ hz₂ hd ↦ (hucont_δ z₁ hz₁ z₂ hz₂ hd).le) hlip_or_zero
  set δ₂ : ℝ := min δBar (mBar / 4)
  have hδ₂_pos : 0 < δ₂ := lt_min hδBar_pos (div_pos hmBar_pos (by norm_num))
  have hσ_ev : ∃ K_σ : ℕ, ∀ k ≥ K_σ, 2 * (MBar + run.c) / 3 ≤ run.σ k := by
    rcases eq_or_lt_of_le hlip₀_nonneg with h0 | hpos
    · refine ⟨max 1 K₁, fun k hk ↦ ?_⟩
      have hsub_k := scnPg_hsub_on_SBar run hxBar_ne ((le_max_left _ _).trans hk)
        (hK₁ k ((le_max_right _ _).trans hk))
      have hωk_nonneg : 0 ≤ run.ω k := by linarith [run.hω k, run.hωBar_gt]
      have hMval_nonneg : 0 ≤ run.Mval k :=
        le_trans (mul_nonneg hωk_nonneg (strictLipModRel_nonneg (fun z ↦ restrictedHess
          (TauCeti.erealCompositeObj h g) (activeSubspace (run.x k) (run.ε k)) z)
          (supportManifold (run.x k)) (run.x k))) hsub_k.1
      have hMBar0 : MBar = 0 := by
        dsimp only [MBar]; change ((run.ωBar + 1) / 2) * lip₀ = 0; rw [← h0]; ring
      linarith [hsub_k.2.1]
    · have hlt_low : ((1 + run.ωBar) / (2 * run.ωBar)) * lip₀ < lip₀ := by
        have hω := run.hωBar_gt; rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith
      obtain ⟨U, hU_nhds, hU_sub⟩ := Filter.Eventually.exists_mem (eventually_nhdsWithin_iff.1
        (hlsc_lip ((1 + run.ωBar) / (2 * run.ωBar) * lip₀) hlt_low))
      obtain ⟨r_u, hr_u, hball_U⟩ := Metric.mem_nhds_iff.1 hU_nhds
      obtain ⟨K_u, hK_u⟩ := Metric.tendsto_atTop.1 hxBar_lim r_u hr_u
      refine ⟨max 1 (max K₁ K_u), fun k hk ↦ ?_⟩
      have hSk : activeSubspace (run.x k) (run.ε k) = SBar :=
        hK₁ k ((le_max_left K₁ K_u).trans ((le_max_right 1 _).trans hk))
      have hsub_k := scnPg_hsub_on_SBar run hxBar_ne ((le_max_left _ _).trans hk) hSk
      have hlip_k := hU_sub (run.x k) (hball_U (hK_u k ((le_max_right K₁ K_u).trans
        ((le_max_right 1 _).trans hk)))) (by
          change SBar ⊆ supportSet (run.x k); rw [← hSk]
          exact activeSubspace_subset_supportSet (run.hε k))
      have hMval_k := hsub_k.1; rw [hSk] at hMval_k
      have hω_pos : 0 < run.ωBar := by linarith [run.hωBar_gt]
      have hmul_ω : MBar ≤ run.ωBar * strictLipModRel
          (fun w ↦ restrictedHess F SBar w) (supportManifold (run.x k)) (run.x k) := by
        have h1 := mul_lt_mul_of_pos_left hlip_k hω_pos
        have hcancel : run.ωBar * (((1 + run.ωBar) / (2 * run.ωBar)) * lip₀) = MBar := by
          dsimp only [MBar]; field_simp [hω_pos.ne']; ring
        linarith
      have hmul_ωk : run.ωBar * strictLipModRel
          (fun w ↦ restrictedHess F SBar w) (supportManifold (run.x k)) (run.x k) ≤
          run.ω k * strictLipModRel
            (fun w ↦ restrictedHess F SBar w) (supportManifold (run.x k)) (run.x k) :=
        mul_le_mul_of_nonneg_right (run.hω k) (strictLipModRel_nonneg _ _ _)
      linarith [hsub_k.2.1]
  obtain ⟨K_σ, hK_σ⟩ := hσ_ev
  obtain ⟨K_x, hK_x⟩ := Metric.tendsto_atTop.1 hxBar_lim (δ₂ / 2) (half_pos hδ₂_pos)
  let K₂ : ℕ := max 1 (max K₁ (max K_σ K_x))
  have haccept_small : ∀ k ≥ K₂, ∀ β ∈ Set.Ioc (0 : ℝ) 1, β * ‖run.d k‖ ≤ δ₂ / 2 →
      AcceptsCubicBacktracking F (run.x k)
        (subspaceTrialPoint (activeSubspace (run.x k) (run.ε k)) (run.x k) (run.d k) β)
        run.η run.c := by
    intro k hk β hβ hβd
    have hSk : activeSubspace (run.x k) (run.ε k) = SBar :=
      hK₁ k ((le_max_left K₁ _).trans ((le_max_right 1 _).trans hk))
    have hx_close : ‖run.x k - xBar‖ ≤ δ₂ / 2 := by
      have h0 := hK_x k ((le_max_right K_σ K_x).trans ((le_max_right K₁ _).trans
        ((le_max_right 1 _).trans hk)))
      rw [dist_eq_norm] at h0; exact h0.le
    obtain ⟨hdk_embed, hdk_norm, _, _, hd_min_SBar⟩ := scnPg_subproblem_on_SBar hass1 run
      hxBar_ne ((le_max_left _ _).trans hk) (hall_dec k).1 hSk
    set dkS : EuclideanSpace ℝ SBar :=
      supportProj SBar (supportEmbed (activeSubspace (run.x k) (run.ε k)) (run.d k))
    have hSxBar : SBar ⊆ supportSet (run.x k) := by
      rw [← hSk]; exact activeSubspace_subset_supportSet (run.hε k)
    have hball_seg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖(run.x k + t • supportEmbed SBar (β • dkS)) - xBar‖ ≤ δ₂ := by
      intro t ht
      have heq : run.x k + t • supportEmbed SBar (β • dkS) - xBar =
          (run.x k - xBar) + supportEmbed SBar ((t * β) • dkS) := by
        simp only [mul_smul, map_smul]; abel
      rw [heq]
      have htri := norm_add_le (run.x k - xBar) (supportEmbed SBar ((t * β) • dkS))
      rw [norm_supportEmbed, norm_smul, Real.norm_of_nonneg (mul_nonneg ht.1 hβ.1.le),
        hdk_norm, mul_assoc] at htri
      have htb : t * (β * ‖run.d k‖) ≤ δ₂ / 2 :=
        (mul_le_of_le_one_left (mul_nonneg hβ.1.le (norm_nonneg _)) ht.2).trans hβd
      linarith
    have hsupp_t : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        supportSet (run.x k + t • supportEmbed SBar (β • dkS)) = supportSet (run.x k) := by
      intro t ht; ext i; simp only [mem_supportSet_iff, PiLp.add_apply]
      by_cases hiS : i ∈ SBar
      · refine ⟨fun _ ↦ mem_supportSet_iff.1 (hSxBar hiS), fun _ ↦ ?_⟩
        have hsub := supportSet_subset_of_sub_norm_le_half_min hxBar_ne (by
          change ‖(run.x k + t • supportEmbed SBar (β • dkS)) - xBar‖ ≤ mBar / 2
          linarith [hball_seg t ht, min_le_right δBar (mBar / 4)])
        exact mem_supportSet_iff.1 (hsub hiS)
      · simp [hiS]
    have hdiff_t : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        IsTwiceDiffAlongSupport F SBar (run.x k + t • supportEmbed SBar (β • dkS)) := fun t ht ↦
      hdiff_ball _ (by
        rw [Metric.mem_closedBall, dist_eq_norm]
        linarith [hball_seg t ht, (min_le_left δBar (mBar / 4)).trans hδBar_x])
    have hhess_t : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖restrictedHess F SBar (run.x k + t • supportEmbed SBar (β • dkS)) -
          restrictedHess F SBar (run.x k)‖ ≤
            MBar * t * ‖supportEmbed SBar (β • dkS)‖ + run.η / 2 := by
      intro t ht
      have hw_le : ‖(t * β) • dkS‖ ≤ δBar / 2 := by
        rw [norm_smul, Real.norm_of_nonneg (mul_nonneg ht.1 hβ.1.le), hdk_norm, mul_assoc]
        exact ((mul_le_of_le_one_left (mul_nonneg hβ.1.le (norm_nonneg _)) ht.2).trans hβd).trans
          (by linarith [min_le_left δBar (mBar / 4)])
      have hv := hhess_var (run.x k) (hx_close.trans (by linarith [min_le_left δBar (mBar / 4)]))
        ((t * β) • dkS) hw_le
      rw [norm_supportEmbed, norm_smul, Real.norm_of_nonneg hβ.1.le, hdk_norm]
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg ht.1 hβ.1.le), hdk_norm] at hv
      rw [mul_smul, map_smul] at hv
      linarith [show MBar * (t * β * ‖run.d k‖) = MBar * t * (β * ‖run.d k‖) by ring]
    have hacc := cubic_backtracking_accept_of_hess_bound hass1 (hall_dec k).1 hSxBar
      run.hc_pos run.hη_pos hMBar_nonneg
      (hK_σ k ((le_max_left K_σ K_x).trans ((le_max_right K₁ _).trans
        ((le_max_right 1 _).trans hk))))
      hd_min_SBar hβ hsupp_t hdiff_t hhess_t
    have hsub_eq : subspaceTrialPoint (activeSubspace (run.x k) (run.ε k)) (run.x k) (run.d k) β =
        subspaceTrialPoint SBar (run.x k) dkS β := by
      rw [subspaceTrialPoint_def, subspaceTrialPoint_def, map_smul, map_smul, hdk_embed]
    rwa [hsub_eq]
  let βHat : ℝ := min 1 (δ₂ / (2 * CHat₅))
  have hβHat_pos : 0 < βHat := lt_min zero_lt_one (div_pos hδ₂_pos (by positivity))
  let βLow : ℝ := βHat * run.q
  have hβLow_pos : 0 < βLow := mul_pos hβHat_pos run.hq_mem.1
  have hpart2 : ∀ k ≥ K₂, βLow ≤ run.β k := by
    intro k hk
    have hSk : activeSubspace (run.x k) (run.ε k) = SBar :=
      hK₁ k ((le_max_left K₁ _).trans ((le_max_right 1 _).trans hk))
    have hSne : (activeSubspace (run.x k) (run.ε k)).Nonempty := by
      rw [hSk]; exact supportSet_nonempty_of_ne_zero hxBar_ne
    have hd_bound : ‖run.d k‖ ≤ CHat₅ := (hCHat₅ k ((le_max_left _ _).trans hk) hSne).2.2
    obtain ⟨j, hβ_eq, _, _, hmin_j⟩ :=
      (scnPg_hsub_on_SBar run hxBar_ne ((le_max_left _ _).trans hk) hSk).2.2.2
    rw [hβ_eq]
    cases j with
    | zero =>
      simp only [pow_zero]
      exact (mul_le_mul (min_le_left _ _) run.hq_mem.2.le run.hq_mem.1.le zero_le_one).trans_eq
        (one_mul 1)
    | succ m =>
      have hqm_gt : βHat < run.q ^ m := by
        by_contra hle; push Not at hle
        apply hmin_j m (Nat.lt_succ_self m)
        refine haccept_small k hk (run.q ^ m) ⟨pow_pos run.hq_mem.1 m,
          pow_le_one₀ run.hq_mem.1.le run.hq_mem.2.le⟩ ?_
        have hcancel : (δ₂ / (2 * CHat₅)) * CHat₅ = δ₂ / 2 := by field_simp [hCHat₅_pos.ne']
        linarith [mul_le_mul hle hd_bound (norm_nonneg _) hβHat_pos.le,
          mul_le_mul_of_nonneg_right (min_le_right (1 : ℝ) (δ₂ / (2 * CHat₅))) hCHat₅_pos.le]
      rw [pow_succ]; exact mul_le_mul_of_nonneg_right hqm_gt.le run.hq_mem.1.le
  have hpart3 : Tendsto (fun k ↦ ‖run.d k‖) atTop (𝓝 0) := by
    have hxy_tend : Tendsto (fun k ↦ ‖run.x k - run.y k‖) atTop (𝓝 0) := by
      simpa [Real.sqrt_sq (norm_nonneg _)] using
        (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_sq.tendsto_atTop_zero
          (fun _ ↦ sq_nonneg _) (fun k ↦ le_add_of_nonneg_left (sq_nonneg _))).sqrt
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa [one_div] using hxy_tend.const_mul (1 / βLow))
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [eventually_ge_atTop K₂] with k hk
    have hSk : activeSubspace (run.x k) (run.ε k) = SBar :=
      hK₁ k ((le_max_left K₁ _).trans ((le_max_right 1 _).trans hk))
    obtain ⟨_, _, hy_eq, _, _⟩ :=
      (scnPg_hsub_on_SBar run hxBar_ne ((le_max_left _ _).trans hk) hSk).2.2.2
    have hβ_ge : βLow ≤ run.β k := hpart2 k hk
    have hxy_norm : ‖run.x k - run.y k‖ = run.β k * ‖run.d k‖ := by
      rw [hy_eq, subspaceTrialPoint_def, norm_sub_rev, add_sub_cancel_left,
        norm_supportEmbed, norm_smul, Real.norm_of_nonneg (lt_of_lt_of_le hβLow_pos hβ_ge).le]
    have hmul : βLow * ‖run.d k‖ ≤ ‖run.x k - run.y k‖ := by
      rw [hxy_norm]; exact mul_le_mul_of_nonneg_right hβ_ge (norm_nonneg _)
    exact (le_inv_mul_iff₀ hβLow_pos).2 hmul
  obtain ⟨K₃, hK₃⟩ := Metric.tendsto_atTop.1 hpart3 (δ₂ / 2) (half_pos hδ₂_pos)
  let KHat : ℕ := max K₂ K₃
  have hpart4 : ∀ k ≥ KHat, activeSubspace (run.x k) (run.ε k) = SBar ∧ run.β k = 1 := by
    intro k hk
    have hk2 : K₂ ≤ k := (le_max_left _ _).trans hk
    have hSk : activeSubspace (run.x k) (run.ε k) = SBar :=
      hK₁ k ((le_max_left K₁ _).trans ((le_max_right 1 _).trans hk2))
    refine ⟨hSk, ?_⟩
    have h0 := hK₃ k ((le_max_right K₂ K₃).trans hk)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h0
    have hacc1 := haccept_small k hk2 1 ⟨zero_lt_one, le_rfl⟩ (by linarith)
    obtain ⟨j, hβ_eq, _, _, hmin_j⟩ :=
      (scnPg_hsub_on_SBar run hxBar_ne ((le_max_left _ _).trans hk2) hSk).2.2.2
    cases j with
    | zero => simp [hβ_eq]
    | succ m =>
      exfalso; have hnot0 := hmin_j 0 (Nat.succ_pos m); simp only [pow_zero] at hnot0
      exact hnot0 hacc1
  have hpart5 : ∀ k ≥ KHat, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      let dkS : EuclideanSpace ℝ SBar :=
        supportProj SBar (supportEmbed (activeSubspace (run.x k) (run.ε k)) (run.d k))
      ‖restrictedHess F SBar (run.x k + supportEmbed SBar (t • dkS)) -
        restrictedHess F SBar (run.x k)‖ ≤ run.η / 2 + MBar * t * ‖run.d k‖ := by
    intro k hk t ht; dsimp only
    have hk2 : K₂ ≤ k := (le_max_left _ _).trans hk
    obtain ⟨hdk_embed, hdk_norm, _, _, _⟩ := scnPg_subproblem_on_SBar hass1 run hxBar_ne
      ((le_max_left _ _).trans hk2) (hall_dec k).1 (hpart4 k hk).1
    have hx_close : ‖run.x k - xBar‖ ≤ δBar / 2 := by
      have h0 := hK_x k ((le_max_right K_σ K_x).trans ((le_max_right K₁ _).trans
        ((le_max_right 1 _).trans hk2)))
      rw [dist_eq_norm] at h0; linarith [min_le_left δBar (mBar / 4)]
    have h0 := hK₃ k ((le_max_right K₂ K₃).trans hk)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h0
    set dkS : EuclideanSpace ℝ SBar :=
      supportProj SBar (supportEmbed (activeSubspace (run.x k) (run.ε k)) (run.d k))
    have hw_le : ‖t • dkS‖ ≤ δBar / 2 := by
      rw [norm_smul, Real.norm_of_nonneg ht.1, hdk_norm]
      nlinarith [ht.1, ht.2, norm_nonneg (run.d k), min_le_left δBar (mBar / 4)]
    have hv := hhess_var (run.x k) hx_close (t • dkS) hw_le
    rw [norm_smul, Real.norm_of_nonneg ht.1, hdk_norm] at hv
    linarith [show MBar * (t * ‖run.d k‖) = MBar * t * ‖run.d k‖ by ring]
  exact ⟨⟨CHat₅, hCHat₅_pos, hCHat₅⟩, ⟨βLow, hβLow_pos, K₂, hpart2⟩, hpart3,
    ⟨KHat, hpart4, hpart5⟩⟩

end UnitStepsize

/-! ### Corollary 1: Limit Approximate Second-Order Stationarity -/

section LimitSecondOrder

variable {n : ℕ}

/-- **Corollary 1**: under the assumptions of
Theorem 6 together with a uniform upper bound `σ_k ≤ σBar`, the limit point `\overline{x}`
satisfies `∇_{\overline{S}} F(\overline{x}) = 0` and
`∇²_{\overline{S}} F(\overline{x}) ≽ -η I`. -/
theorem scnPg_limit_secondOrder_stationarity
    {g : EuclideanSpace ℝ (Fin n) → EReal} {h : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ}
    (hass1 : SatisfiesAssump1 g h L)
    (hass2 : SatisfiesAssump2 (TauCeti.erealCompositeObj h g))
    (hkl : IsPaperKLFun (TauCeti.erealCompositeObj h g))
    (hass3 : SatisfiesAssump3 (TauCeti.erealCompositeObj h g))
    (run : ScnPgRun g h) (hαL : run.α * L < 1)
    (hx0 : TauCeti.erealCompositeObj h g (run.x 0) ≠ ⊤)
    {xBar : EuclideanSpace ℝ (Fin n)}
    (hxBar_lim : Tendsto run.x atTop (𝓝 xBar))
    (hyBar_lim : Tendsto run.y atTop (𝓝 xBar))
    (hxBar_ne : xBar ≠ 0)
    (hε_lim : Tendsto run.ε atTop (𝓝 0))
    (hsupp_id : ∃ K₁ : ℕ, ∀ k ≥ K₁, activeSubspace (run.x k) (run.ε k) = supportSet xBar)
    (hσ_bdd : ∃ σBar : ℝ, ∀ k, run.σ k ≤ σBar) :
    let F := TauCeti.erealCompositeObj h g
    let SBar := supportSet xBar
    restrictedGrad F SBar xBar = 0 ∧
      ∀ u : EuclideanSpace ℝ SBar, -run.η * ‖u‖ ^ 2 ≤ ⟪restrictedHess F SBar xBar u, u⟫_ℝ := by
  intro F SBar
  obtain ⟨hall_dec, _⟩ := scnPg_proxGrad_descent hass1 run hx0
  obtain ⟨_, _, _, _, _, _, _, hΩ_crit⟩ := scnPg_cluster_points_critical hass1 hass2 run hαL hx0
  have hFxBar_top : F xBar ≠ ⊤ := by
    change TauCeti.erealCompositeObj h g xBar ≠ ⊤
    rw [(hΩ_crit xBar hxBar_lim.mapClusterPt).1]; exact EReal.coe_ne_top _
  refine ⟨restrictedGrad_limit_eq_zero hass1 hass2 run hαL hx0 hxBar_lim hyBar_lim
    (hass1.2.2.2.1 xBar hFxBar_top SBar (Finset.Subset.refl _)).1, ?_⟩
  obtain ⟨_, _, hd_tend, KHat, hKHat_unit, _⟩ :=
    scnPg_unit_stepsize_local hass1 hass2 hkl hass3 run hαL hx0 hxBar_lim hyBar_lim
      hxBar_ne hε_lim hsupp_id
  obtain ⟨σBar, hσBar⟩ := hσ_bdd
  obtain ⟨⟨δ_x, hδ_x, _, hucont_ball⟩, _⟩ := hass3 xBar ⟨0, (hΩ_crit xBar hxBar_lim.mapClusterPt).2⟩
  have hcont_at : ContinuousAt (fun z ↦ restrictedHess F SBar z) xBar :=
    hucont_ball.continuousAt (Metric.closedBall_mem_nhds xBar hδ_x)
  intro u
  have hlim_lhs : Tendsto (fun k ↦ ⟪restrictedHess F SBar (run.x k) u, u⟫_ℝ +
      (run.η + (σBar / 2) * ‖run.d k‖) * ‖u‖ ^ 2)
      atTop (𝓝 (⟪restrictedHess F SBar xBar u, u⟫_ℝ + run.η * ‖u‖ ^ 2)) :=
    (((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ SBar) u).continuous.tendsto _ |>.comp
      (hcont_at.tendsto.comp hxBar_lim)).inner tendsto_const_nhds).add
      (by simpa using (tendsto_const_nhds.add (hd_tend.const_mul (σBar / 2))).mul_const (‖u‖ ^ 2))
  have hev_ge : ∀ᶠ k : ℕ in atTop,
      0 ≤ ⟪restrictedHess F SBar (run.x k) u, u⟫_ℝ +
        (run.η + (σBar / 2) * ‖run.d k‖) * ‖u‖ ^ 2 := by
    filter_upwards [eventually_ge_atTop (max 1 KHat)] with k hk
    obtain ⟨_, hdk_norm, hσ_nonneg, hsym, hd_min_SBar⟩ := scnPg_subproblem_on_SBar hass1 run
      hxBar_ne ((le_max_left _ _).trans hk) (hall_dec k).1
      (hKHat_unit k ((le_max_right _ _).trans hk)).1
    have hso := cubicSubproblem_secondOrder hsym hσ_nonneg hd_min_SBar u
    simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_left,
      inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, hdk_norm] at hso
    have hσ_le : (run.σ k / 2) * ‖run.d k‖ * ‖u‖ ^ 2 ≤ (σBar / 2) * ‖run.d k‖ * ‖u‖ ^ 2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith [hσBar k]) (norm_nonneg _)) (sq_nonneg _)
    linarith
  linarith [ge_of_tendsto hlim_lhs hev_ge]

end LimitSecondOrder

/-! ### Theorem 7: Local Second-Order Iteration Complexity -/

section LocalComplexity

variable {n : ℕ}

/-- **Theorem 7**:
under the hypotheses of Corollary 1, let `FLow` be a lower bound of `F`, `σBar > 0` satisfy
`σ_k ≤ σBar`, `ε_g, ε_H > 0`, and
`η ≤ min { √((M(\overline{x}) + σBar) ε_g / 9),
((2 σBar + 2 M(\overline{x})) / (6 σBar + 9 M(\overline{x}))) √ε_H }`.
Then there exists `KHat` (from Theorem 6) such that:
1. whenever `k ≥ KHat` and `‖d^k‖ ≤ 3 η / (M(\overline{x}) + σBar)`, `y^k` is an
   `(ε_g, ε_H)`-approximate second-order stationary point on `\overline{S}`; and
2. there exists `T ≥ KHat` such that `y^T` is an `(ε_g, ε_H)`-approximate second-order stationary
   point on `\overline{S}` and `T - KHat` is at most
   `⌈(6(F(x^{KHat}) - FLow) / c) · min{√(1/(M(\overline{x})+σBar)),
   2/(3M(\overline{x})+2σBar)}^{-3} · max{ε_g^{-3/2}, ε_H^{-3/2}}⌉`. -/
theorem scnPg_local_secondOrder_complexity
    {g : EuclideanSpace ℝ (Fin n) → EReal} {h : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ}
    (hass1 : SatisfiesAssump1 g h L)
    (hass2 : SatisfiesAssump2 (TauCeti.erealCompositeObj h g))
    (hkl : IsPaperKLFun (TauCeti.erealCompositeObj h g))
    (hass3 : SatisfiesAssump3 (TauCeti.erealCompositeObj h g))
    (run : ScnPgRun g h) (hαL : run.α * L < 1)
    (hx0 : TauCeti.erealCompositeObj h g (run.x 0) ≠ ⊤)
    {xBar : EuclideanSpace ℝ (Fin n)}
    (hxBar_lim : Tendsto run.x atTop (𝓝 xBar))
    (hyBar_lim : Tendsto run.y atTop (𝓝 xBar))
    (hxBar_ne : xBar ≠ 0)
    (hε_lim : Tendsto run.ε atTop (𝓝 0))
    (hsupp_id : ∃ K₁ : ℕ, ∀ k ≥ K₁, activeSubspace (run.x k) (run.ε k) = supportSet xBar)
    {FLow : ℝ} (hFLow : ∀ x, (FLow : EReal) ≤ TauCeti.erealCompositeObj h g x)
    {σBar : ℝ} (hσBar_pos : 0 < σBar) (hσ_bdd : ∀ k, run.σ k ≤ σBar)
    {εg εH : ℝ} (hεg : 0 < εg) (hεH : 0 < εH)
    (hη_le :
      let F := TauCeti.erealCompositeObj h g
      let SBar := supportSet xBar
      let MBar := ((run.ωBar + 1) / 2) *
        strictLipModRel (fun w ↦ restrictedHess F SBar w) (supportManifold xBar) xBar
      run.η ≤ min (Real.sqrt ((MBar + σBar) * εg / 9))
        (((2 * σBar + 2 * MBar) / (6 * σBar + 9 * MBar)) * Real.sqrt εH)) :
    let F := TauCeti.erealCompositeObj h g
    let SBar := supportSet xBar
    let MBar := ((run.ωBar + 1) / 2) *
      strictLipModRel (fun w ↦ restrictedHess F SBar w) (supportManifold xBar) xBar
    ∃ KHat : ℕ,
      (∀ k ≥ KHat, ‖run.d k‖ ≤ 3 * run.η / (MBar + σBar) →
        IsApproxSecondOrderStationary F SBar (run.y k) εg εH) ∧
      ∃ T ≥ KHat,
        IsApproxSecondOrderStationary F SBar (run.y T) εg εH ∧
        T - KHat ≤ Nat.ceil
          ((6 * ((F (run.x KHat)).toReal - FLow) / run.c) *
            (min (Real.sqrt (1 / (MBar + σBar))) (2 / (3 * MBar + 2 * σBar))) ^ (-(3 : ℝ)) *
            max (εg ^ (-(3 : ℝ) / 2)) (εH ^ (-(3 : ℝ) / 2))) := by
  intro F SBar MBar
  dsimp only at hη_le
  obtain ⟨hall_dec, hpg_dec⟩ := scnPg_proxGrad_descent hass1 run hx0
  obtain ⟨_, _, _, _, _, _, _, hΩ_crit⟩ := scnPg_cluster_points_critical hass1 hass2 run hαL hx0
  obtain ⟨⟨δ_x, hδ_x, hdiff_ball, _⟩, _⟩ :=
    hass3 xBar ⟨0, (hΩ_crit xBar hxBar_lim.mapClusterPt).2⟩
  set mBar : ℝ := SBar.inf' (supportSet_nonempty_of_ne_zero hxBar_ne) fun i ↦ |xBar.ofLp i|
  have hmBar_pos : 0 < mBar := min_abs_supportSet_pos hxBar_ne
  set r_loc : ℝ := min (δ_x / 2) (mBar / 4)
  have hr_loc_pos : 0 < r_loc := lt_min (half_pos hδ_x) (div_pos hmBar_pos (by norm_num))
  obtain ⟨K_ball, hK_ball⟩ := Metric.tendsto_atTop.1 hxBar_lim r_loc hr_loc_pos
  obtain ⟨_, _, hd_tend, KHat₀, hKHat₀_unit, hKHat₀_hess⟩ :=
    scnPg_unit_stepsize_local hass1 hass2 hkl hass3 run hαL hx0 hxBar_lim hyBar_lim
      hxBar_ne hε_lim hsupp_id
  obtain ⟨K_d, hK_d⟩ := Metric.tendsto_atTop.1 hd_tend r_loc hr_loc_pos
  let KHat : ℕ := max 1 (max KHat₀ (max K_ball K_d))
  have hMBar_nonneg : 0 ≤ MBar :=
    mul_nonneg (by linarith [run.hωBar_gt]) (strictLipModRel_nonneg _ _ _)
  have hMS_pos : 0 < MBar + σBar := by linarith
  have h3M2S_pos : 0 < 3 * MBar + 2 * σBar := by linarith
  have hquad_bounds : ∀ k ≥ KHat,
      ‖restrictedGrad F SBar (run.y k)‖ ≤
        ((MBar + σBar) / 2) * ‖run.d k‖ ^ 2 + (3 * run.η / 2) * ‖run.d k‖ ∧
      ∀ u : EuclideanSpace ℝ SBar,
        -(3 * run.η / 2 + ((2 * MBar + σBar) / 2) * ‖run.d k‖) * ‖u‖ ^ 2 ≤
          ⟪restrictedHess F SBar (run.y k) u, u⟫_ℝ := by
    intro k hk
    have hk0 : KHat₀ ≤ k := (le_max_left _ _).trans ((le_max_right 1 _).trans hk)
    obtain ⟨hSk, hβk⟩ := hKHat₀_unit k hk0
    obtain ⟨hdk_embed, hdk_norm, hσ_nonneg, hsym_shift, hd_min_SBar⟩ := scnPg_subproblem_on_SBar
      hass1 run hxBar_ne ((le_max_left _ _).trans hk) (hall_dec k).1 hSk
    obtain ⟨_, _, hy_eq, _, _⟩ :=
      (scnPg_hsub_on_SBar run hxBar_ne ((le_max_left _ _).trans hk) hSk).2.2.2
    set dkS : EuclideanSpace ℝ SBar :=
      supportProj SBar (supportEmbed (activeSubspace (run.x k) (run.ε k)) (run.d k))
    have hyk_eq : run.y k = run.x k + supportEmbed SBar dkS := by
      rw [hy_eq, subspaceTrialPoint_def, hβk, one_smul, hdk_embed]
    have hfo := cubicSubproblem_firstOrder hsym_shift hd_min_SBar
    have hso := cubicSubproblem_secondOrder hsym_shift hσ_nonneg hd_min_SBar
    have hball_seg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖(run.x k + t • supportEmbed SBar dkS) - xBar‖ ≤ 2 * r_loc := by
      intro t ht
      rw [show run.x k + t • supportEmbed SBar dkS - xBar =
        (run.x k - xBar) + t • supportEmbed SBar dkS by abel]
      have hx_b := hK_ball k ((le_max_left _ _).trans ((le_max_right _ _).trans
        ((le_max_right 1 _).trans hk)))
      have hd_b := hK_d k ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right 1 _).trans hk)))
      rw [dist_eq_norm] at hx_b
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hd_b
      have htri := norm_add_le (run.x k - xBar) (t • supportEmbed SBar dkS)
      rw [norm_smul, Real.norm_of_nonneg ht.1, norm_supportEmbed, hdk_norm] at htri
      nlinarith [ht.1, ht.2, norm_nonneg (run.d k)]
    have hdiff_seg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        IsTwiceDiffAlongSupport F SBar (run.x k + t • supportEmbed SBar dkS) := fun t ht ↦
      hdiff_ball _ (by
        rw [Metric.mem_closedBall, dist_eq_norm]
        linarith [hball_seg t ht, (min_le_left (δ_x / 2) (mBar / 4) : r_loc ≤ δ_x / 2)])
    have hhess_seg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖restrictedHess F SBar (run.x k + t • supportEmbed SBar dkS) -
          restrictedHess F SBar (run.x k)‖ ≤
            MBar * t * ‖supportEmbed SBar dkS‖ + run.η / 2 := by
      intro t ht
      have h1 := hKHat₀_hess k hk0 t ht
      change ‖restrictedHess F SBar (run.x k + supportEmbed SBar (t • dkS)) -
          restrictedHess F SBar (run.x k)‖ ≤ run.η / 2 + MBar * t * ‖run.d k‖ at h1
      rw [map_smul] at h1; rw [norm_supportEmbed, hdk_norm]; linarith
    have hSxBar : SBar ⊆ supportSet (run.x k) :=
      calc SBar = activeSubspace (run.x k) (run.ε k) := hSk.symm
        _ ⊆ supportSet (run.x k) := activeSubspace_subset_supportSet (run.hε k)
    have hsupp_seg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        supportSet (run.x k + t • supportEmbed SBar dkS) = supportSet (run.x k) := by
      intro t ht; ext i; simp only [mem_supportSet_iff, PiLp.add_apply]
      by_cases hiS : i ∈ SBar
      · refine ⟨fun _ ↦ mem_supportSet_iff.1 (hSxBar hiS), fun _ ↦ ?_⟩
        have hsub := supportSet_subset_of_sub_norm_le_half_min hxBar_ne (by
          change ‖(run.x k + t • supportEmbed SBar dkS) - xBar‖ ≤ mBar / 2
          linarith [hball_seg t ht, min_le_right (δ_x / 2) (mBar / 4)])
        exact mem_supportSet_iff.1 (hsub hiS)
      · simp [hiS]
    have hgrad_var := inexact_cubic_grad_bound
      (supportSet_supportEmbed_subset SBar dkS) hSxBar hsupp_seg hdiff_seg hMBar_nonneg
      (half_pos run.hη_pos).le hhess_seg ⟨zero_le_one, le_rfl⟩
    simp only [one_smul, supportProj_supportEmbed, norm_supportEmbed, hdk_norm] at hgrad_var
    rw [← hyk_eq] at hgrad_var
    refine ⟨?_, ?_⟩
    · have hfo' : restrictedGrad F SBar (run.x k) + restrictedHess F SBar (run.x k) dkS +
          run.η • dkS + ((run.σ k / 2) * ‖dkS‖) • dkS = 0 := by
        simpa [add_apply, smul_apply, ContinuousLinearMap.id_apply, add_assoc] using hfo
      have hdecomp : restrictedGrad F SBar (run.y k) =
          (restrictedGrad F SBar (run.y k) - restrictedGrad F SBar (run.x k) -
            restrictedHess F SBar (run.x k) dkS) -
          run.η • dkS - ((run.σ k / 2) * ‖dkS‖) • dkS := by
        calc restrictedGrad F SBar (run.y k)
            = restrictedGrad F SBar (run.y k) - 0 := (sub_zero _).symm
          _ = (restrictedGrad F SBar (run.y k) - restrictedGrad F SBar (run.x k) -
                restrictedHess F SBar (run.x k) dkS) -
              run.η • dkS - ((run.σ k / 2) * ‖dkS‖) • dkS := by rw [← hfo']; abel
      rw [hdecomp, hdk_norm]
      have htri1 := norm_sub_le
        ((restrictedGrad F SBar (run.y k) - restrictedGrad F SBar (run.x k) -
          restrictedHess F SBar (run.x k) dkS) - run.η • dkS)
        (((run.σ k / 2) * ‖run.d k‖) • dkS)
      have htri2 := norm_sub_le (restrictedGrad F SBar (run.y k) - restrictedGrad F SBar (run.x k) -
          restrictedHess F SBar (run.x k) dkS) (run.η • dkS)
      rw [norm_smul, Real.norm_of_nonneg run.hη_pos.le, hdk_norm] at htri2
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (div_nonneg hσ_nonneg (by norm_num))
        (norm_nonneg _)), hdk_norm] at htri1
      have hσ_quad : ((run.σ k / 2) * ‖run.d k‖) * ‖run.d k‖ ≤ (σBar / 2) * ‖run.d k‖ ^ 2 := by
        nlinarith [hσ_bdd k, norm_nonneg (run.d k)]
      linarith [show ((MBar + σBar) / 2) * ‖run.d k‖ ^ 2 + (3 * run.η / 2) * ‖run.d k‖ =
        (run.η / 2) * ‖run.d k‖ + (MBar / 2) * ‖run.d k‖ ^ 2 + run.η * ‖run.d k‖ +
        (σBar / 2) * ‖run.d k‖ ^ 2 by ring]
    · intro u
      have hso_u := hso u
      simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_left,
        inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, hdk_norm] at hso_u
      have hhess1 := hKHat₀_hess k hk0 1 ⟨zero_le_one, le_rfl⟩
      change ‖restrictedHess F SBar (run.x k + supportEmbed SBar ((1 : ℝ) • dkS)) -
          restrictedHess F SBar (run.x k)‖ ≤ run.η / 2 + MBar * 1 * ‖run.d k‖ at hhess1
      rw [one_smul, ← hyk_eq, mul_one] at hhess1
      have hcs1 : ⟪(restrictedHess F SBar (run.x k) - restrictedHess F SBar (run.y k)) u, u⟫_ℝ ≤
          ‖restrictedHess F SBar (run.y k) - restrictedHess F SBar (run.x k)‖ * ‖u‖ ^ 2 := by
        rw [← norm_sub_rev]
        exact ((real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
          (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))).trans_eq (by ring)
      have hcs := hcs1.trans (mul_le_mul_of_nonneg_right hhess1 (sq_nonneg _))
      rw [sub_apply, inner_sub_left] at hcs
      have hσ_u : (run.σ k / 2) * ‖run.d k‖ * ‖u‖ ^ 2 ≤ (σBar / 2) * ‖run.d k‖ * ‖u‖ ^ 2 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith [hσ_bdd k]) (norm_nonneg _)) (sq_nonneg _)
      linarith [show -(3 * run.η / 2 + ((2 * MBar + σBar) / 2) * ‖run.d k‖) * ‖u‖ ^ 2 =
        -(run.η + (σBar / 2) * ‖run.d k‖) * ‖u‖ ^ 2 -
          (run.η / 2 + MBar * ‖run.d k‖) * ‖u‖ ^ 2 by ring]
  have hsmall_suff : ∀ k ≥ KHat, ‖run.d k‖ ≤ 3 * run.η / (MBar + σBar) →
      IsApproxSecondOrderStationary F SBar (run.y k) εg εH := by
    intro k hk hd_small
    have hη_pos := run.hη_pos
    obtain ⟨hg_k, hH_k⟩ := hquad_bounds k hk
    refine ⟨?_, ?_⟩
    · have hη_sq : run.η ^ 2 ≤ (MBar + σBar) * εg / 9 :=
        (sq_le_sq₀ run.hη_pos.le (Real.sqrt_nonneg _) |>.2
          (hη_le.trans (min_le_left _ _))).trans_eq (Real.sq_sqrt (by positivity))
      have hd_sq : ‖run.d k‖ ^ 2 ≤ (3 * run.η / (MBar + σBar)) ^ 2 :=
        sq_le_sq₀ (norm_nonneg _) (by positivity) |>.2 hd_small
      have hid : ((MBar + σBar) / 2) * (3 * run.η / (MBar + σBar)) ^ 2 +
          (3 * run.η / 2) * (3 * run.η / (MBar + σBar)) = 9 * run.η ^ 2 / (MBar + σBar) := by
        field_simp [hMS_pos.ne']; ring
      have h9 : 9 * run.η ^ 2 / (MBar + σBar) ≤ εg := by rw [div_le_iff₀ hMS_pos]; linarith
      linarith [mul_le_mul_of_nonneg_left hd_sq (by positivity : 0 ≤ (MBar + σBar) / 2),
        mul_le_mul_of_nonneg_left hd_small (by positivity : 0 ≤ 3 * run.η / 2)]
    · intro u
      have hη_H := hη_le.trans (min_le_right _ _)
      have hp1 : 2 * σBar + 2 * MBar ≠ 0 := by linarith
      have hp2 : 6 * σBar + 9 * MBar ≠ 0 := by linarith
      have hid : 3 * run.η / 2 + ((2 * MBar + σBar) / 2) * (3 * run.η / (MBar + σBar)) =
          run.η * ((6 * σBar + 9 * MBar) / (2 * σBar + 2 * MBar)) := by
        field_simp [hMS_pos.ne', hp1]; ring
      have hcancel : (((2 * σBar + 2 * MBar) / (6 * σBar + 9 * MBar)) * Real.sqrt εH) *
          ((6 * σBar + 9 * MBar) / (2 * σBar + 2 * MBar)) = Real.sqrt εH := by field_simp [hp1, hp2]
      have hcoeff_H : 3 * run.η / 2 + ((2 * MBar + σBar) / 2) * ‖run.d k‖ ≤ Real.sqrt εH := by
        linarith [mul_le_mul_of_nonneg_left hd_small (by positivity : 0 ≤ (2 * MBar + σBar) / 2),
          mul_le_mul_of_nonneg_right hη_H
            (by positivity : 0 ≤ (6 * σBar + 9 * MBar) / (2 * σBar + 2 * MBar))]
      linarith [mul_le_mul_of_nonneg_right hcoeff_H (sq_nonneg ‖u‖), hH_k u]
  have hex_T : ∃ k : ℕ, KHat ≤ k ∧ IsApproxSecondOrderStationary F SBar (run.y k) εg εH := by
    have hη_pos := run.hη_pos
    obtain ⟨K₄, hK₄⟩ := Metric.tendsto_atTop.1 hd_tend (3 * run.η / (MBar + σBar)) (by positivity)
    have h0 := hK₄ (max KHat K₄) (le_max_right _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h0
    exact ⟨max KHat K₄, le_max_left _ _, hsmall_suff _ (le_max_left _ _) h0.le⟩
  classical
  let T : ℕ := Nat.find hex_T
  have hT_spec := Nat.find_spec hex_T
  refine ⟨KHat, hsmall_suff, T, hT_spec.1, hT_spec.2, ?_⟩
  let a : ℝ := min (Real.sqrt (1 / (MBar + σBar))) (2 / (3 * MBar + 2 * σBar))
  let b : ℝ := min (Real.sqrt εg) (Real.sqrt εH)
  have ha_pos : 0 < a := lt_min (Real.sqrt_pos.2 (by positivity)) (by positivity)
  have hb_pos : 0 < b := lt_min (Real.sqrt_pos.2 hεg) (Real.sqrt_pos.2 hεH)
  have hstep_dec : ∀ k : ℕ, KHat ≤ k → k < T →
      (run.c / 6) * (a ^ 3 * b ^ 3) ≤ (F (run.x k)).toReal - (F (run.x (k + 1))).toReal := by
    intro k hk hkT
    have hnot_stat : ¬ IsApproxSecondOrderStationary F SBar (run.y k) εg εH := fun hstat ↦
      Nat.find_min hex_T hkT ⟨hk, hstat⟩
    have hd_gt : 3 * run.η / (MBar + σBar) < ‖run.d k‖ := by
      by_contra hle; push Not at hle; exact hnot_stat (hsmall_suff k hk hle)
    have hη_lt : run.η < ((MBar + σBar) / 3) * ‖run.d k‖ := by
      rw [div_lt_iff₀ hMS_pos] at hd_gt; linarith
    obtain ⟨hg_k, hH_k⟩ := hquad_bounds k hk
    have hη_pos := run.hη_pos
    have hd_pos : 0 < ‖run.d k‖ := lt_trans (by positivity) hd_gt
    have hg_strict : ‖restrictedGrad F SBar (run.y k)‖ < (MBar + σBar) * ‖run.d k‖ ^ 2 := by
      have hmul : (3 * run.η / 2) * ‖run.d k‖ < ((MBar + σBar) / 2) * ‖run.d k‖ ^ 2 := by nlinarith
      linarith
    have hmin_lt_d : min (Real.sqrt (εg / (MBar + σBar)))
        (2 * Real.sqrt εH / (3 * MBar + 2 * σBar)) < ‖run.d k‖ := by
      rw [isApproxSecondOrderStationary_def, not_and_or, not_le, not_forall] at hnot_stat
      rcases hnot_stat with hg_gt | ⟨u, hu_lt⟩
      · refine lt_of_le_of_lt (min_le_left _ _) ?_
        calc Real.sqrt (εg / (MBar + σBar)) < Real.sqrt (‖run.d k‖ ^ 2) :=
              Real.sqrt_lt_sqrt (by positivity) (by rw [div_lt_iff₀ hMS_pos]; linarith)
          _ = ‖run.d k‖ := Real.sqrt_sq (norm_nonneg _)
      · push Not at hu_lt; refine lt_of_le_of_lt (min_le_right _ _) ?_
        have hu_ne : u ≠ 0 := by intro hu0; subst hu0; simp at hu_lt
        have hu_sq_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hu_ne)
        have h2 := mul_le_mul_of_nonneg_right
          (by linarith : 3 * run.η / 2 + ((2 * MBar + σBar) / 2) * ‖run.d k‖ ≤
            ((3 * MBar + 2 * σBar) / 2) * ‖run.d k‖) (sq_nonneg ‖u‖)
        have hHu := hH_k u
        have hlt_coeff : Real.sqrt εH < ((3 * MBar + 2 * σBar) / 2) * ‖run.d k‖ := by nlinarith
        rw [div_lt_iff₀ h3M2S_pos]; linarith
    have hab_le : a * b ≤ min (Real.sqrt (εg / (MBar + σBar)))
        (2 * Real.sqrt εH / (3 * MBar + 2 * σBar)) :=
      le_min ((mul_le_mul (min_le_left _ _) (min_le_left _ _) hb_pos.le
        (Real.sqrt_nonneg _)).trans_eq (by rw [← Real.sqrt_mul (by positivity) εg]; ring_nf))
        ((mul_le_mul (min_le_right _ _) (min_le_right _ _) hb_pos.le (by positivity)).trans_eq
          (by ring))
    have hcube_lt : a ^ 3 * b ^ 3 < ‖run.d k‖ ^ 3 :=
      (pow_lt_pow_left₀ (hab_le.trans_lt hmin_lt_d) (mul_nonneg ha_pos.le hb_pos.le)
        (by decide : 3 ≠ 0)).trans_eq' (by ring)
    obtain ⟨hSk, hβk⟩ := hKHat₀_unit k ((le_max_left _ _).trans ((le_max_right 1 _).trans hk))
    obtain ⟨_, _, hy_eq, hacc_k, _⟩ :=
      (scnPg_hsub_on_SBar run hxBar_ne ((le_max_left _ _).trans hk) hSk).2.2.2
    have hxy_norm : ‖run.y k - run.x k‖ = ‖run.d k‖ := by
      rw [hy_eq, subspaceTrialPoint_def, add_sub_cancel_left, hβk, one_smul, norm_supportEmbed]
    dsimp only [F]
    change TauCeti.erealCompositeObj h g (run.y k) ≤ TauCeti.erealCompositeObj h g (run.x k) -
      (((run.η / 4) * ‖run.y k - run.x k‖ ^ 2 +
        (run.c / 6) * ‖run.y k - run.x k‖ ^ 3 : ℝ) : EReal) at hacc_k
    rw [← EReal.coe_toReal (hall_dec k).2.1 (TauCeti.erealCompositeObj_ne_bot hass1.1.ne_bot _),
      ← EReal.coe_toReal (hall_dec k).1 (TauCeti.erealCompositeObj_ne_bot hass1.1.ne_bot _),
      ← EReal.coe_sub, EReal.coe_le_coe_iff, hxy_norm] at hacc_k
    have hpg_k := hpg_dec (k + 1) (Nat.le_add_left 1 k)
    simp only [Nat.add_sub_cancel] at hpg_k
    have hdiv : L < 1 / run.α := (lt_div_iff₀ run.hα_pos).2 (by linarith)
    have h_nn1 : 0 ≤ ((1 / run.α - L) / 2) * ‖run.x (k + 1) - run.y k‖ ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    have h_nn2 : 0 ≤ (run.η / 4) * ‖run.d k‖ ^ 2 :=
      mul_nonneg (div_nonneg run.hη_pos.le (by norm_num)) (sq_nonneg _)
    have h_c3 : (run.c / 6) * (a ^ 3 * b ^ 3) ≤ (run.c / 6) * ‖run.d k‖ ^ 3 :=
      mul_le_mul_of_nonneg_left hcube_lt.le (div_nonneg run.hc_pos.le (by norm_num))
    linarith
  have htel : ∀ m : ℕ, KHat + m ≤ T →
      (m : ℝ) * ((run.c / 6) * (a ^ 3 * b ^ 3)) ≤
        (F (run.x KHat)).toReal - (F (run.x (KHat + m))).toReal := by
    intro m hm; induction m with
    | zero => simp
    | succ m ih =>
      have hstep := hstep_dec (KHat + m) (Nat.le_add_right KHat m) (by omega)
      have ih' := ih (by omega); push_cast; rw [Nat.add_assoc] at hstep; linarith
  have hT_bound := htel (T - KHat) (by omega)
  rw [Nat.add_sub_of_le hT_spec.1] at hT_bound
  have hFLow_tr : ∀ k : ℕ, FLow ≤ (F (run.x k)).toReal := fun k ↦ by
    have hle := hFLow (run.x k); dsimp only [F]
    rw [← EReal.coe_toReal (hall_dec k).1 (TauCeti.erealCompositeObj_ne_bot hass1.1.ne_bot _),
      EReal.coe_le_coe_iff] at hle; exact hle
  have hdiff_F : ((T - KHat : ℕ) : ℝ) * ((run.c / 6) * (a ^ 3 * b ^ 3)) ≤
      (F (run.x KHat)).toReal - FLow := by linarith [hFLow_tr T]
  have hdenom_pos : 0 < (run.c / 6) * (a ^ 3 * b ^ 3) :=
    mul_pos (div_pos run.hc_pos (by norm_num)) (mul_pos (pow_pos ha_pos 3) (pow_pos hb_pos 3))
  have hdiv_le : ((T - KHat : ℕ) : ℝ) ≤
      (6 * ((F (run.x KHat)).toReal - FLow) / run.c) * a ^ (-(3 : ℝ)) * (b ^ 3)⁻¹ := by
    rw [← le_div_iff₀ hdenom_pos] at hdiff_F
    rw [Real.rpow_neg ha_pos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    convert hdiff_F using 1; field_simp [run.hc_pos.ne', ha_pos.ne', hb_pos.ne']
  have hsqrt_inv : ∀ {ε : ℝ}, 0 < ε → ((Real.sqrt ε) ^ 3)⁻¹ = ε ^ (-(3 : ℝ) / 2) := fun {ε} hε ↦ by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (ε ^ ((1 : ℝ) / 2)) 3,
      ← Real.rpow_mul hε.le, ← Real.rpow_neg hε.le]; congr 1; norm_num
  have hb_inv : (b ^ 3)⁻¹ ≤ max (εg ^ (-(3 : ℝ) / 2)) (εH ^ (-(3 : ℝ) / 2)) := by
    rcases le_total (Real.sqrt εg) (Real.sqrt εH) with hle | hle
    · rw [show b = Real.sqrt εg from min_eq_left hle, hsqrt_inv hεg]; exact le_max_left _ _
    · rw [show b = Real.sqrt εH from min_eq_right hle, hsqrt_inv hεH]; exact le_max_right _ _
  have hnum_nonneg : 0 ≤ (6 * ((F (run.x KHat)).toReal - FLow) / run.c) * a ^ (-(3 : ℝ)) :=
    mul_nonneg (div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.2 (hFLow_tr KHat))) run.hc_pos.le)
      (Real.rpow_nonneg ha_pos.le _)
  exact (Nat.cast_le (α := ℝ)).1
    ((hdiv_le.trans (mul_le_mul_of_nonneg_left hb_inv hnum_nonneg)).trans (Nat.le_ceil _))

end LocalComplexity
end Papers.arxiv_2606_24600
