module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José G. Llorente, Artur Nicolau, "The Law
   of the iterated logaritm for smooth functions", arXiv:2605.20018,
   https://arxiv.org/abs/2605.20018. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2605_20018.Defs
public import TauCeti.Analysis.Complex.Conformal.Hyperbolic.ClosedForm
public import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Basic

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Complex.Conformal.Moebius
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Derivative

/-!
# Core Potential and Schwarz-Pick Estimates for Analytic Self-Maps

This module defines the hyperbolic derivative, radial square function, exponential covering map,
and lifted potential for analytic self-maps of the unit disc, and proves the first- and
second-order Schwarz-Pick bounds, smoothness, gradient formula, and Laplacian formula needed for
Corollary 1.4 and Remark 5.1 of Llorente and Nicolau (arXiv:2605.20018).
-/

public section

namespace Papers.arxiv_2605_20018

open Complex Metric Set Filter Topology MeasureTheory
open scoped ComplexConjugate InnerProductSpace Laplacian

/-! ### Core definitions -/

/-- The curvature `-1` Poincaré hyperbolic distance $d_h(z, w) = 2 \, \mathrm{hyperbolicDist}(z, w)$
on the open unit disc. -/
@[expose]
noncomputable def poincareDist (z w : ℂ) : ℝ :=
  2 * TauCeti.hyperbolicDist z w

@[simp]
theorem poincareDist_apply (z w : ℂ) :
    poincareDist z w = 2 * TauCeti.hyperbolicDist z w :=
  rfl

theorem poincareDist_zero_right {z : ℂ} (hz : ‖z‖ < 1) :
    poincareDist z 0 = Real.log ((1 + ‖z‖) / (1 - ‖z‖)) := by
  rw [poincareDist_apply, TauCeti.hyperbolicDist_zero_right_eq_half_log hz]
  ring

/-- The hyperbolic derivative $D_h(f)(z) = \frac{(1 - |z|^2) |f'(z)|}{1 - |f(z)|^2}$. -/
@[expose]
noncomputable def hyperbolicDeriv (f : ℂ → ℂ) (z : ℂ) : ℝ :=
  (1 - ‖z‖ ^ 2) * ‖deriv f z‖ / (1 - ‖f z‖ ^ 2)

@[simp]
theorem hyperbolicDeriv_apply (f : ℂ → ℂ) (z : ℂ) :
    hyperbolicDeriv f z = (1 - ‖z‖ ^ 2) * ‖deriv f z‖ / (1 - ‖f z‖ ^ 2) :=
  rfl

/-- The radial hyperbolic square function
$A^2(f)(\xi, r) = \int_0^r \frac{4 \log(1 / t) |f'(t \xi)|^2}{(1 - |f(t \xi)|^2)^2} \, dt$. -/
noncomputable def squareFuncSelfMap (f : ℂ → ℂ) (ξ : ℂ) (r : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..r,
    4 * Real.log (1 / t) * ‖deriv f ((t : ℂ) * ξ)‖ ^ 2 / (1 - ‖f ((t : ℂ) * ξ)‖ ^ 2) ^ 2

theorem squareFuncSelfMap_def (f : ℂ → ℂ) (ξ : ℂ) (r : ℝ) :
    squareFuncSelfMap f ξ r = ∫ t in (0 : ℝ)..r,
      4 * Real.log (1 / t) * ‖deriv f ((t : ℂ) * ξ)‖ ^ 2 / (1 - ‖f ((t : ℂ) * ξ)‖ ^ 2) ^ 2 := by
  dsimp only [squareFuncSelfMap]

/-- Exponential covering map $(x, y) \mapsto e^{i x_0 - y}$ from $\mathbb{R}^{1+1}_+$ to the
punctured open unit disc $\mathbb{D} \setminus \{0\}$. -/
@[expose]
noncomputable def expHalfSpaceToDisk (p : EuclideanSpace ℝ (Fin 1) × ℝ) : ℂ :=
  Complex.exp (Complex.I * (p.1 0 : ℂ) - (p.2 : ℂ))

@[simp]
theorem expHalfSpaceToDisk_apply (p : EuclideanSpace ℝ (Fin 1) × ℝ) :
    expHalfSpaceToDisk p = Complex.exp (Complex.I * (p.1 0 : ℂ) - (p.2 : ℂ)) :=
  rfl

theorem norm_expHalfSpaceToDisk (p : EuclideanSpace ℝ (Fin 1) × ℝ) :
    ‖expHalfSpaceToDisk p‖ = Real.exp (-p.2) := by
  rw [expHalfSpaceToDisk_apply, Complex.norm_exp]
  simp [Complex.mul_re]

theorem mem_ball_expHalfSpaceToDisk {p : EuclideanSpace ℝ (Fin 1) × ℝ}
    (hp : p ∈ UpperHalfSpaceRd 1) :
    expHalfSpaceToDisk p ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_expHalfSpaceToDisk, Real.exp_lt_one_iff]
  exact neg_lt_zero.mpr (mem_upperHalfSpaceRd.mp hp)

/-- The potential $u(z) = -\log(1 - |f(z)|^2)$ on the unit disc. -/
@[expose]
noncomputable def selfMapPotential (f : ℂ → ℂ) (z : ℂ) : ℝ :=
  -Real.log (1 - ‖f z‖ ^ 2)

@[simp]
theorem selfMapPotential_apply (f : ℂ → ℂ) (z : ℂ) :
    selfMapPotential f z = -Real.log (1 - ‖f z‖ ^ 2) :=
  rfl

/-- Lift of `selfMapPotential f` to the upper half-space $\mathbb{R}^{1+1}_+$ via
`expHalfSpaceToDisk`. -/
@[expose]
noncomputable def liftedSelfMapPotential (f : ℂ → ℂ) (p : EuclideanSpace ℝ (Fin 1) × ℝ) : ℝ :=
  selfMapPotential f (expHalfSpaceToDisk p)

@[simp]
theorem liftedSelfMapPotential_apply (f : ℂ → ℂ) (p : EuclideanSpace ℝ (Fin 1) × ℝ) :
    liftedSelfMapPotential f p = selfMapPotential f (expHalfSpaceToDisk p) :=
  rfl

/-! ### Schwarz-Pick and second-derivative Cauchy bounds -/

/-- The Schwarz-Pick lemma: any analytic self-map of `Metric.ball 0 1` satisfies
`hyperbolicDeriv f z ≤ 1` for all `z ∈ Metric.ball 0 1`. -/
theorem hyperbolicDeriv_le_one {f : ℂ → ℂ}
    (hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hf_maps : Set.MapsTo f (Metric.ball 0 1) (Metric.ball 0 1))
    {z : ℂ} (hz : z ∈ Metric.ball 0 1) :
    hyperbolicDeriv f z ≤ 1 := by
  rw [hyperbolicDeriv_apply]
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hpos : 0 < 1 - ‖z‖ ^ 2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hz1
  have hle := TauCeti.norm_deriv_div_one_sub_norm_sq_le hf_diff hf_maps hz
  rw [mul_div_assoc]
  exact (mul_le_mul_of_nonneg_left hle hpos.le).trans_eq (mul_one_div_cancel hpos.ne')

/-- Difference between `-log(1 - |f(z)|^2)` and `poincareDist (f z) 0` is bounded by `2 log 2`. -/
theorem abs_selfMapPotential_sub_poincareDist_le {f : ℂ → ℂ}
    (hf_maps : Set.MapsTo f (Metric.ball 0 1) (Metric.ball 0 1))
    {z : ℂ} (hz : z ∈ Metric.ball 0 1) :
    |selfMapPotential f z - poincareDist (f z) 0| ≤ 2 * Real.log 2 := by
  have hfz1 : ‖f z‖ < 1 := mem_ball_zero_iff.mp (hf_maps hz)
  set r : ℝ := ‖f z‖
  have hr0 : 0 ≤ r := norm_nonneg _
  have hsub : 0 < 1 - r := sub_pos.mpr hfz1
  have hadd : 0 < 1 + r := by linarith
  have hfac : 1 - r ^ 2 = (1 - r) * (1 + r) := by ring
  rw [selfMapPotential_apply, poincareDist_zero_right hfz1, hfac,
    Real.log_mul hsub.ne' hadd.ne', Real.log_div hadd.ne' hsub.ne']
  have hdiff : -(Real.log (1 - r) + Real.log (1 + r)) - (Real.log (1 + r) - Real.log (1 - r)) =
      -(2 * Real.log (1 + r)) := by ring
  rw [hdiff, abs_neg, abs_of_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith)))]
  exact mul_le_mul_of_nonneg_left (Real.log_le_log hadd (by linarith)) (by norm_num)

private lemma norm_iteratedDeriv_two_at_zero_le_two {h : ℂ → ℂ}
    (hh_diff : DifferentiableOn ℂ h (Metric.ball 0 1))
    (hh_maps : Set.MapsTo h (Metric.ball 0 1) (Metric.ball 0 1)) :
    ‖deriv (deriv h) 0‖ ≤ 2 := by
  have hbound : ∀ R ∈ Ioo (0 : ℝ) 1, ‖deriv (deriv h) 0‖ ≤ 2 / R ^ 2 := by
    intro R hR
    have hsub : closedBall (0 : ℂ) R ⊆ ball 0 1 := closedBall_subset_ball hR.2
    have hdiff_cl : DiffContOnCl ℂ h (ball 0 R) := by
      refine ⟨hh_diff.mono (ball_subset_closedBall.trans hsub), ?_⟩
      rw [closure_ball (0 : ℂ) hR.1.ne']
      exact (hh_diff.mono hsub).continuousOn
    have hsphere : ∀ w ∈ sphere (0 : ℂ) R, ‖h w‖ ≤ (1 : ℝ) :=
      fun w hw ↦ (mem_ball_zero_iff.mp (hh_maps (hsub (sphere_subset_closedBall hw)))).le
    have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
      2 hR.1 hdiff_cl hsphere
    rw [iteratedDeriv_succ, iteratedDeriv_one] at hcauchy
    simpa using hcauchy
  have htend : Tendsto (fun R : ℝ ↦ 2 / R ^ 2) (𝓝[<] 1) (𝓝 (2 / (1 : ℝ) ^ 2)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (tendsto_const_nhds.div (tendsto_id.pow 2) (by norm_num))
  have hev : ∀ᶠ R in 𝓝[<] (1 : ℝ), ‖deriv (deriv h) 0‖ ≤ 2 / R ^ 2 :=
    eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) hbound
  exact (ge_of_tendsto htend hev).trans_eq (by norm_num)

private lemma one_sub_conj_mul_eq_ofReal (w : ℂ) :
    (1 : ℂ) - starRingEnd ℂ w * w = ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, Complex.mul_conj', Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow]

private lemma second_deriv_schwarzPickConjugate_zero {f : ℂ → ℂ} {z : ℂ}
    (hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hf_maps : Set.MapsTo f (Metric.ball 0 1) (Metric.ball 0 1))
    (hz : z ∈ Metric.ball 0 1) :
    deriv (deriv (TauCeti.schwarzPickConjugate f z)) 0 / 2 +
      starRingEnd ℂ z * deriv (TauCeti.schwarzPickConjugate f z) 0 =
        ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) ^ 2 / ((1 - ‖f z‖ ^ 2 : ℝ) : ℂ) *
          (deriv (deriv f) z / 2 +
            starRingEnd ℂ (f z) * deriv f z ^ 2 / ((1 - ‖f z‖ ^ 2 : ℝ) : ℂ)) := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hfz1 : ‖f z‖ < 1 := mem_ball_zero_iff.mp (hf_maps hz)
  have hden_fz_ne : ((1 - ‖f z‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hfz1).ne'
  have hp_outer : (1 : ℂ) - starRingEnd ℂ (f z) * f z ≠ 0 := by
    rw [one_sub_conj_mul_eq_ofReal]; exact hden_fz_ne
  let s : ℂ → ℂ := fun ξ ↦ (ξ - (-z)) / (1 - starRingEnd ℂ (-z) * ξ)
  let t : ℂ → ℂ := fun η ↦ (η - f z) / (1 - starRingEnd ℂ (f z) * η)
  have hs_diff : DifferentiableOn ℂ s (ball 0 1) :=
    TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one (by simpa using hz1)
  have hs_maps : MapsTo s (ball 0 1) (ball 0 1) :=
    TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one (by simpa using hz1)
  have ht_diff : DifferentiableOn ℂ t (ball 0 1) :=
    TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hfz1
  have hs0 : s 0 = z := by simp [s]
  have h_eq : TauCeti.schwarzPickConjugate f z = t ∘ (f ∘ s) := by
    ext ξ; simp [TauCeti.schwarzPickConjugate_def, s, t, Function.comp_apply]
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hfs_diff : DifferentiableOn ℂ (f ∘ s) (ball 0 1) := hf_diff.comp hs_diff hs_maps
  have hfs_at : ContDiffAt ℂ 2 (f ∘ s) 0 :=
    (hfs_diff.contDiffOn isOpen_ball).contDiffAt (isOpen_ball.mem_nhds h0_mem)
  have hf_at : ContDiffAt ℂ 2 f z :=
    (hf_diff.contDiffOn isOpen_ball).contDiffAt (isOpen_ball.mem_nhds hz)
  have hs_at : ContDiffAt ℂ 2 s 0 :=
    (hs_diff.contDiffOn isOpen_ball).contDiffAt (isOpen_ball.mem_nhds h0_mem)
  have ht_at : ContDiffAt ℂ 2 t (f z) :=
    (ht_diff.contDiffOn isOpen_ball).contDiffAt (isOpen_ball.mem_nhds (hf_maps hz))
  have hs_deriv_fn : ∀ᶠ ξ in 𝓝 (0 : ℂ),
      deriv s ξ = (1 - starRingEnd ℂ (-z) * (-z)) / (1 - starRingEnd ℂ (-z) * ξ) ^ 2 := by
    filter_upwards [isOpen_ball.mem_nhds h0_mem] with ξ hξ
    have hξ1 : ‖ξ‖ < 1 := mem_ball_zero_iff.mp hξ
    have hden : 1 - starRingEnd ℂ (-z) * ξ ≠ 0 :=
      TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hξ1.le (by simpa using hz1)
    exact (TauCeti.hasDerivAt_unitDiscMoebiusFormula (-z) ξ hden).deriv
  have hs_d0 : deriv s 0 = ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Filter.EventuallyEq.eq_of_nhds hs_deriv_fn]
    simp [map_neg, one_sub_conj_mul_eq_ofReal]
  have hs_d2 : deriv (deriv s) 0 =
      -(2 * starRingEnd ℂ z * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ)) := by
    rw [Filter.EventuallyEq.deriv_eq hs_deriv_fn]
    have h1 : HasDerivAt (fun ξ : ℂ ↦ 1 - starRingEnd ℂ (-z) * ξ)
        (-starRingEnd ℂ (-z)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (starRingEnd ℂ (-z))).const_sub 1
    have hden : HasDerivAt (fun ξ : ℂ ↦ (1 - starRingEnd ℂ (-z) * ξ) ^ 2)
        ((2 : ℕ) * (1 - starRingEnd ℂ (-z) * 0) ^ (2 - 1) * (-starRingEnd ℂ (-z))) 0 :=
      h1.pow 2
    have hq := (hasDerivAt_const (0 : ℂ) (1 - starRingEnd ℂ (-z) * (-z))).div hden (by simp)
    have hq_deriv := hq.deriv
    simp only [Pi.div_def] at hq_deriv
    rw [hq_deriv]
    simp only [map_neg, mul_zero, sub_zero, one_pow, mul_one,
      neg_mul, mul_neg, div_one, Nat.cast_ofNat, Nat.reduceSub, pow_one, sub_neg_eq_add]
    have hid : 1 - starRingEnd ℂ z * z = ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) := one_sub_conj_mul_eq_ofReal z
    rw [← hid]
    ring
  have ht_deriv_fn : ∀ᶠ η in 𝓝 (f z),
      deriv t η = (1 - starRingEnd ℂ (f z) * f z) / (1 - starRingEnd ℂ (f z) * η) ^ 2 := by
    filter_upwards [isOpen_ball.mem_nhds (hf_maps hz)] with η hη
    have hη1 : ‖η‖ < 1 := mem_ball_zero_iff.mp hη
    have hden : 1 - starRingEnd ℂ (f z) * η ≠ 0 :=
      TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hη1.le hfz1
    exact (TauCeti.hasDerivAt_unitDiscMoebiusFormula (f z) η hden).deriv
  have ht_d0 : deriv t (f z) = 1 / ((1 - ‖f z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Filter.EventuallyEq.eq_of_nhds ht_deriv_fn, one_sub_conj_mul_eq_ofReal]
    field_simp [hden_fz_ne]
  have ht_d2 : deriv (deriv t) (f z) =
      2 * starRingEnd ℂ (f z) / ((1 - ‖f z‖ ^ 2 : ℝ) : ℂ) ^ 2 := by
    rw [Filter.EventuallyEq.deriv_eq ht_deriv_fn]
    have hden0 : (1 - starRingEnd ℂ (f z) * f z) ^ 2 ≠ 0 := pow_ne_zero 2 hp_outer
    have h1 : HasDerivAt (fun η : ℂ ↦ 1 - starRingEnd ℂ (f z) * η)
        (-(starRingEnd ℂ (f z) * 1)) (f z) :=
      ((hasDerivAt_id (f z)).const_mul (starRingEnd ℂ (f z))).const_sub 1
    have hden : HasDerivAt (fun η : ℂ ↦ (1 - starRingEnd ℂ (f z) * η) ^ 2)
        ((2 : ℕ) * (1 - starRingEnd ℂ (f z) * f z) ^ (2 - 1) *
          (-(starRingEnd ℂ (f z) * 1))) (f z) :=
      h1.pow 2
    have hq := (hasDerivAt_const (f z) (1 - starRingEnd ℂ (f z) * f z)).div hden hden0
    have hq_deriv := hq.deriv
    simp only [Pi.div_def] at hq_deriv
    rw [hq_deriv, one_sub_conj_mul_eq_ofReal]
    field_simp [hden_fz_ne]
    ring
  have h_iter2 : ∀ {g₁ g₂ : ℂ → ℂ} {x : ℂ},
      ContDiffAt ℂ 2 g₁ (g₂ x) → ContDiffAt ℂ 2 g₂ x →
      deriv (deriv (g₁ ∘ g₂)) x =
        deriv (deriv g₁) (g₂ x) * deriv g₂ x ^ 2 + deriv g₁ (g₂ x) * deriv (deriv g₂) x := by
    intro g₁ g₂ x hg₁ hg₂
    have hc := TauCeti.iteratedDeriv_two_comp hg₁ hg₂
    have hid2 : ∀ (φ : ℂ → ℂ) (w : ℂ), iteratedDeriv 2 φ w = deriv (deriv φ) w := fun φ w ↦ by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hlin : (fderiv ℂ g₁ (g₂ x)) (deriv (deriv g₂) x) =
        deriv g₁ (g₂ x) * deriv (deriv g₂) x := by
      have hsm : deriv (deriv g₂) x = deriv (deriv g₂) x • (1 : ℂ) := by simp
      conv_lhs => rw [hsm]
      rw [ContinuousLinearMap.map_smul, fderiv_apply_one_eq_deriv, smul_eq_mul, mul_comm]
    rw [hid2, hid2, TauCeti.fderiv_fderiv_apply_eq_smul_iteratedDeriv, hid2, hlin] at hc
    rw [hc]
    simp [smul_eq_mul]
    ring
  have hfs_d0 : deriv (f ∘ s) 0 = deriv f z * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) := by
    have hs_at1 : DifferentiableAt ℂ s 0 := hs_at.differentiableAt (by norm_num)
    have hf_at1 : DifferentiableAt ℂ f (s 0) := by
      rw [hs0]; exact hf_at.differentiableAt (by norm_num)
    rw [deriv_comp (0 : ℂ) hf_at1 hs_at1, hs0, hs_d0]
  have hfs_d2 : deriv (deriv (f ∘ s)) 0 =
      deriv (deriv f) z * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) ^ 2 -
        deriv f z * (2 * starRingEnd ℂ z * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ)) := by
    have h1 := h_iter2 (by rw [hs0]; exact hf_at) hs_at
    rw [hs0, hs_d0, hs_d2] at h1
    rw [h1]
    ring
  have htfs_d2 : deriv (deriv (TauCeti.schwarzPickConjugate f z)) 0 =
      (2 * starRingEnd ℂ (f z) / ((1 - ‖f z‖ ^ 2 : ℝ) : ℂ) ^ 2) *
          (deriv f z * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ)) ^ 2 +
        (1 / ((1 - ‖f z‖ ^ 2 : ℝ) : ℂ)) *
          (deriv (deriv f) z * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) ^ 2 -
            deriv f z * (2 * starRingEnd ℂ z * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ))) := by
    rw [h_eq]
    have ht_at' : ContDiffAt ℂ 2 t ((f ∘ s) 0) := by
      simp only [Function.comp_apply, hs0]
      exact ht_at
    have h1 := h_iter2 ht_at' hfs_at
    simp only [Function.comp_apply, hs0] at h1
    rw [h1, ht_d2, hfs_d0, ht_d0, hfs_d2]
  have hconj_d0 : deriv (TauCeti.schwarzPickConjugate f z) 0 =
      deriv f z * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) / ((1 - ‖f z‖ ^ 2 : ℝ) : ℂ) := by
    have hd := TauCeti.hasDerivAt_schwarzPickConjugate_zero hp_outer
      (hf_at.differentiableAt (by norm_num)).hasDerivAt
    rw [hd.deriv, one_sub_conj_mul_eq_ofReal, one_sub_conj_mul_eq_ofReal]
  rw [htfs_d2, hconj_d0]
  field_simp [hden_fz_ne]
  ring

/-- Second-derivative Schwarz-Pick bound on the open unit disc:
$(1 - |z|^2)^2 \left| \frac{f''(z)}{1 - |f(z)|^2} +
\frac{2 \overline{f(z)} f'(z)^2}{(1 - |f(z)|^2)^2} \right| \leq 4$. -/
theorem norm_second_combo_le {f : ℂ → ℂ}
    (hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hf_maps : Set.MapsTo f (Metric.ball 0 1) (Metric.ball 0 1))
    {z : ℂ} (hz : z ∈ Metric.ball 0 1) :
    (1 - ‖z‖ ^ 2) ^ 2 *
      ‖deriv (deriv f) z / ((1 - ‖f z‖ ^ 2 : ℝ) : ℂ) +
        2 * starRingEnd ℂ (f z) * deriv f z ^ 2 /
          ((1 - ‖f z‖ ^ 2 : ℝ) : ℂ) ^ 2‖ ≤ 4 := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hden_z_pos : 0 < 1 - ‖z‖ ^ 2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hz1
  obtain ⟨hh_diff, hh_maps, hh_zero⟩ :=
    TauCeti.differentiableOn_and_mapsTo_ball_and_apply_zero_schwarzPickConjugate hf_diff hf_maps hz1
  have h1 : ‖deriv (TauCeti.schwarzPickConjugate f z) 0‖ ≤ 1 := by
    have hm : MapsTo (TauCeti.schwarzPickConjugate f z) (ball 0 1)
        (closedBall (TauCeti.schwarzPickConjugate f z 0) 1) := by
      rw [hh_zero]
      exact fun ξ hξ ↦ ball_subset_closedBall (hh_maps hξ)
    exact Complex.norm_deriv_le_one_of_mapsTo_ball hh_diff hm zero_lt_one
  have h2 : ‖deriv (deriv (TauCeti.schwarzPickConjugate f z)) 0‖ ≤ 2 :=
    norm_iteratedDeriv_two_at_zero_le_two hh_diff hh_maps
  have hid := second_deriv_schwarzPickConjugate_zero hf_diff hf_maps hz
  have h_lhs : ‖deriv (deriv (TauCeti.schwarzPickConjugate f z)) 0 +
      2 * starRingEnd ℂ z * deriv (TauCeti.schwarzPickConjugate f z) 0‖ ≤ 4 := by
    calc ‖deriv (deriv (TauCeti.schwarzPickConjugate f z)) 0 +
          2 * starRingEnd ℂ z * deriv (TauCeti.schwarzPickConjugate f z) 0‖
      _ ≤ ‖deriv (deriv (TauCeti.schwarzPickConjugate f z)) 0‖ +
          ‖2 * starRingEnd ℂ z * deriv (TauCeti.schwarzPickConjugate f z) 0‖ := norm_add_le _ _
      _ = ‖deriv (deriv (TauCeti.schwarzPickConjugate f z)) 0‖ +
          2 * ‖z‖ * ‖deriv (TauCeti.schwarzPickConjugate f z) 0‖ := by
          simp
      _ ≤ 2 + 2 * 1 * 1 := by gcongr
      _ = 4 := by norm_num
  have hcongr2 :
      ‖deriv (deriv (TauCeti.schwarzPickConjugate f z)) 0 +
        2 * starRingEnd ℂ z * deriv (TauCeti.schwarzPickConjugate f z) 0‖ =
      (1 - ‖z‖ ^ 2) ^ 2 *
        ‖deriv (deriv f) z / ((1 - ‖f z‖ ^ 2 : ℝ) : ℂ) +
          2 * starRingEnd ℂ (f z) * deriv f z ^ 2 / ((1 - ‖f z‖ ^ 2 : ℝ) : ℂ) ^ 2‖ := by
    have hL : 2 * (deriv (deriv (TauCeti.schwarzPickConjugate f z)) 0 / 2 +
        starRingEnd ℂ z * deriv (TauCeti.schwarzPickConjugate f z) 0) =
        deriv (deriv (TauCeti.schwarzPickConjugate f z)) 0 +
          2 * starRingEnd ℂ z * deriv (TauCeti.schwarzPickConjugate f z) 0 := by ring
    have hR : 2 * (((1 - ‖z‖ ^ 2 : ℝ) : ℂ) ^ 2 / ((1 - ‖f z‖ ^ 2 : ℝ) : ℂ) *
        (deriv (deriv f) z / 2 +
          starRingEnd ℂ (f z) * deriv f z ^ 2 / ((1 - ‖f z‖ ^ 2 : ℝ) : ℂ))) =
        ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) ^ 2 *
          (deriv (deriv f) z / ((1 - ‖f z‖ ^ 2 : ℝ) : ℂ) +
            2 * starRingEnd ℂ (f z) * deriv f z ^ 2 / ((1 - ‖f z‖ ^ 2 : ℝ) : ℂ) ^ 2) := by ring
    have hcongr := congrArg (fun w : ℂ ↦ ‖2 * w‖) hid
    change ‖2 * (deriv (deriv (TauCeti.schwarzPickConjugate f z)) 0 / 2 +
        starRingEnd ℂ z * deriv (TauCeti.schwarzPickConjugate f z) 0)‖ =
      ‖2 * (((1 - ‖z‖ ^ 2 : ℝ) : ℂ) ^ 2 / ((1 - ‖f z‖ ^ 2 : ℝ) : ℂ) *
        (deriv (deriv f) z / 2 +
          starRingEnd ℂ (f z) * deriv f z ^ 2 / ((1 - ‖f z‖ ^ 2 : ℝ) : ℂ)))‖ at hcongr
    rw [hL, hR, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hden_z_pos.le] at hcongr
    exact hcongr
  exact hcongr2 ▸ h_lhs

/-! ### Smoothness, gradient, and Laplacian formulas -/

/-- Linear isometry equivalence `EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ` mapping `v` to
`v 0 + v 1 * I`. -/
noncomputable def euclideanTwoToComplexLIE : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm

theorem euclideanTwoToComplexLIE_apply (v : EuclideanSpace ℝ (Fin 2)) :
    euclideanTwoToComplexLIE v = (v 0 : ℂ) + (v 1 : ℂ) * Complex.I :=
  Complex.orthonormalBasisOneI_repr_symm_apply v

theorem euclideanTwoToComplexLIE_halfSpaceEquiv (x : EuclideanSpace ℝ (Fin 1)) (y : ℝ) :
    euclideanTwoToComplexLIE (halfSpaceEquiv 1 (x, y)) = (x 0 : ℂ) + (y : ℂ) * Complex.I := by
  rw [euclideanTwoToComplexLIE_apply]
  have h0 : halfSpaceEquiv 1 (x, y) 0 = x 0 :=
    halfSpaceEquiv_apply_castSucc 1 x y 0
  have h1 : halfSpaceEquiv 1 (x, y) 1 = y :=
    halfSpaceEquiv_apply_last 1 x y
  rw [h0, h1]

/-- Holomorphic covering map `ζ ↦ exp(I * ζ)` from `ℂ` to `ℂ`. -/
@[expose]
noncomputable def expCover (ζ : ℂ) : ℂ :=
  Complex.exp (Complex.I * ζ)

theorem expCover_def (ζ : ℂ) :
    expCover ζ = Complex.exp (Complex.I * ζ) :=
  rfl

private lemma expCover_eq_expHalfSpaceToDisk (x : EuclideanSpace ℝ (Fin 1)) (y : ℝ) :
    expCover ((x 0 : ℂ) + (y : ℂ) * Complex.I) = expHalfSpaceToDisk (x, y) := by
  rw [expCover_def, expHalfSpaceToDisk_apply]
  congr 1
  calc Complex.I * ((x 0 : ℂ) + (y : ℂ) * Complex.I)
    _ = Complex.I * (x 0 : ℂ) + (y : ℂ) * (Complex.I * Complex.I) := by ring
    _ = Complex.I * (x 0 : ℂ) + (y : ℂ) * (-1) := by rw [Complex.I_mul_I]
    _ = Complex.I * (x 0 : ℂ) - (y : ℂ) := by ring

theorem hasDerivAt_expCover (ζ : ℂ) :
    HasDerivAt expCover (Complex.I * expCover ζ) ζ := by
  have h : HasDerivAt (fun x : ℂ ↦ Complex.exp (Complex.I * x))
      (Complex.exp (Complex.I * ζ) * (Complex.I * 1)) ζ :=
    ((hasDerivAt_id ζ).const_mul Complex.I).cexp
  have hfn : (fun x : ℂ ↦ Complex.exp (Complex.I * x)) = expCover := rfl
  have hval : Complex.exp (Complex.I * ζ) * (Complex.I * 1) = Complex.I * expCover ζ := by
    rw [expCover_def]; ring
  rw [hfn, hval] at h
  exact h

private lemma contDiff_expCover {n : WithTop ℕ∞} : ContDiff ℂ n expCover :=
  (contDiff_const.mul contDiff_id).cexp

theorem expCover_mem_ball {ζ : ℂ} (hζ : 0 < ζ.im) :
    expCover ζ ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff]
  have hre : (Complex.I * ζ).re = -ζ.im := by simp [Complex.mul_re]
  rw [expCover_def, Complex.norm_exp, hre, Real.exp_lt_one_iff]
  exact neg_lt_zero.mpr hζ

/-- Auxiliary pulled-back potential `w(ζ) = -log(1 - |f(exp(I * ζ))|^2)` on `ℂ`. -/
@[expose]
noncomputable def pulledBackPotential (f : ℂ → ℂ) (ζ : ℂ) : ℝ :=
  selfMapPotential f (expCover ζ)

theorem pulledBackPotential_def (f : ℂ → ℂ) (ζ : ℂ) :
    pulledBackPotential f ζ = selfMapPotential f (expCover ζ) :=
  rfl

theorem liftHalfSpace_liftedSelfMapPotential (f : ℂ → ℂ) :
    liftHalfSpace (liftedSelfMapPotential f) =
      pulledBackPotential f ∘ euclideanTwoToComplexLIE := by
  ext v
  obtain ⟨⟨x, y⟩, rfl⟩ := (halfSpaceEquiv 1).surjective v
  rw [liftHalfSpace_def, Function.comp_apply, Function.comp_apply,
    ContinuousLinearEquiv.symm_apply_apply, euclideanTwoToComplexLIE_halfSpaceEquiv,
    pulledBackPotential_def, expCover_eq_expHalfSpaceToDisk, liftedSelfMapPotential_apply]

private lemma liftedSelfMapPotential_eq_comp (f : ℂ → ℂ) :
    liftedSelfMapPotential f =
      (pulledBackPotential f ∘ euclideanTwoToComplexLIE) ∘ halfSpaceEquiv 1 := by
  ext ⟨x, y⟩
  simp only [Function.comp_apply, euclideanTwoToComplexLIE_halfSpaceEquiv,
    pulledBackPotential_def, expCover_eq_expHalfSpaceToDisk, liftedSelfMapPotential_apply]

private lemma contDiffOn_pulledBackPotential (f : ℂ → ℂ)
    (hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hf_maps : Set.MapsTo f (Metric.ball 0 1) (Metric.ball 0 1)) :
    ContDiffOn ℝ ⊤ (pulledBackPotential f) {ζ : ℂ | 0 < ζ.im} := by
  have hopen : IsOpen {ζ : ℂ | 0 < ζ.im} := isOpen_lt continuous_const Complex.continuous_im
  have hexp_diff : Differentiable ℂ expCover :=
    (contDiff_expCover (n := (⊤ : WithTop ℕ∞))).differentiable (by simp)
  have hholo : DifferentiableOn ℂ (f ∘ expCover) {ζ : ℂ | 0 < ζ.im} :=
    hf_diff.comp hexp_diff.differentiableOn fun ζ hζ ↦ expCover_mem_ball hζ
  have hreal : ContDiffOn ℝ ⊤ (f ∘ expCover) {ζ : ℂ | 0 < ζ.im} :=
    (hholo.contDiffOn hopen).restrict_scalars ℝ
  have hnorm : ContDiffOn ℝ ⊤ (fun ζ ↦ 1 - ‖(f ∘ expCover) ζ‖ ^ 2) {ζ : ℂ | 0 < ζ.im} :=
    contDiffOn_const.sub (hreal.norm_sq ℝ)
  have hne : ∀ ζ ∈ {ζ : ℂ | 0 < ζ.im}, 1 - ‖(f ∘ expCover) ζ‖ ^ 2 ≠ 0 := by
    intro ζ hζ
    have hlt : ‖f (expCover ζ)‖ < 1 := mem_ball_zero_iff.mp (hf_maps (expCover_mem_ball hζ))
    exact (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hlt).ne'
  have hlog : ContDiffOn ℝ ⊤ (fun ζ ↦ Real.log (1 - ‖(f ∘ expCover) ζ‖ ^ 2))
      {ζ : ℂ | 0 < ζ.im} :=
    hnorm.log hne
  exact hlog.neg

/-- Smoothness of the lifted potential: `liftedSelfMapPotential f` is $C^3$ on the upper half-space
`UpperHalfSpaceRd 1`. -/
theorem liftedSelfMapPotential_contDiffOn {f : ℂ → ℂ}
    (hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hf_maps : Set.MapsTo f (Metric.ball 0 1) (Metric.ball 0 1)) :
    ContDiffOn ℝ 3 (liftedSelfMapPotential f) (UpperHalfSpaceRd 1) := by
  have htop : ContDiffOn ℝ ⊤ (pulledBackPotential f) {ζ : ℂ | 0 < ζ.im} :=
    contDiffOn_pulledBackPotential f hf_diff hf_maps
  have h3 : ContDiffOn ℝ 3 (pulledBackPotential f) {ζ : ℂ | 0 < ζ.im} :=
    htop.of_le (by norm_num)
  let L : (EuclideanSpace ℝ (Fin 1) × ℝ) →L[ℝ] ℂ :=
    (euclideanTwoToComplexLIE : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ).comp
      (halfSpaceEquiv 1 : (EuclideanSpace ℝ (Fin 1) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2))
  have hL_im : ∀ p ∈ UpperHalfSpaceRd 1, (L p).im = p.2 := by
    intro ⟨x, y⟩ _
    simp [L, euclideanTwoToComplexLIE_halfSpaceEquiv]
  rw [liftedSelfMapPotential_eq_comp]
  refine h3.comp L.contDiff.contDiffOn fun p hp ↦ ?_
  change 0 < (L p).im
  rw [hL_im p hp]
  exact mem_upperHalfSpaceRd.mp hp

private lemma hasFDerivAt_pulledBackPotential {f : ℂ → ℂ}
    (hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hf_maps : Set.MapsTo f (Metric.ball 0 1) (Metric.ball 0 1))
    {ζ : ℂ} (hζ : 0 < ζ.im) :
    HasFDerivAt (pulledBackPotential f)
      (((2 / (1 - ‖f (expCover ζ)‖ ^ 2)) •
        (innerSL ℝ (f (expCover ζ))).comp
          ((fderiv ℂ (f ∘ expCover) ζ).restrictScalars ℝ))) ζ := by
  have hz : expCover ζ ∈ ball (0 : ℂ) 1 := expCover_mem_ball hζ
  have hfz : ‖f (expCover ζ)‖ < 1 := mem_ball_zero_iff.mp (hf_maps hz)
  have hden : 1 - ‖f (expCover ζ)‖ ^ 2 ≠ 0 :=
    (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hfz).ne'
  have hholo : DifferentiableAt ℂ (f ∘ expCover) ζ :=
    (hf_diff.differentiableAt (isOpen_ball.mem_nhds hz)).comp ζ
      (hasDerivAt_expCover ζ).differentiableAt
  have hreal : HasFDerivAt (f ∘ expCover) ((fderiv ℂ (f ∘ expCover) ζ).restrictScalars ℝ) ζ :=
    hholo.hasFDerivAt.restrictScalars ℝ
  have hnorm : HasFDerivAt (fun w ↦ 1 - ‖(f ∘ expCover) w‖ ^ 2)
      (-(2 • (innerSL ℝ (f (expCover ζ))).comp
        ((fderiv ℂ (f ∘ expCover) ζ).restrictScalars ℝ))) ζ :=
    hreal.norm_sq.const_sub 1
  have hlog := (hnorm.log hden).neg
  have hfn : (-fun w ↦ Real.log (1 - ‖(f ∘ expCover) w‖ ^ 2)) = pulledBackPotential f := by
    ext w; rfl
  have hderiv : -((1 - ‖(f ∘ expCover) ζ‖ ^ 2)⁻¹ •
      (-(2 • (innerSL ℝ (f (expCover ζ))).comp
        ((fderiv ℂ (f ∘ expCover) ζ).restrictScalars ℝ)))) =
      (2 / (1 - ‖f (expCover ζ)‖ ^ 2)) •
        (innerSL ℝ (f (expCover ζ))).comp
          ((fderiv ℂ (f ∘ expCover) ζ).restrictScalars ℝ) := by
    ext v
    simp [div_eq_mul_inv]
    ring
  rw [hfn, hderiv] at hlog
  exact hlog

private lemma fderiv_pulledBackPotential_apply {f : ℂ → ℂ}
    (hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hf_maps : Set.MapsTo f (Metric.ball 0 1) (Metric.ball 0 1))
    {ζ : ℂ} (hζ : 0 < ζ.im) (v : ℂ) :
    fderiv ℝ (pulledBackPotential f) ζ v =
      2 / (1 - ‖f (expCover ζ)‖ ^ 2) *
        (Complex.I * expCover ζ * deriv f (expCover ζ) * v *
          starRingEnd ℂ (f (expCover ζ))).re := by
  have hz : expCover ζ ∈ ball (0 : ℂ) 1 := expCover_mem_ball hζ
  have hf_at : DifferentiableAt ℂ f (expCover ζ) :=
    hf_diff.differentiableAt (isOpen_ball.mem_nhds hz)
  have hexp_at : DifferentiableAt ℂ expCover ζ := (hasDerivAt_expCover ζ).differentiableAt
  have hd_comp : deriv (f ∘ expCover) ζ = Complex.I * expCover ζ * deriv f (expCover ζ) := by
    rw [deriv_comp ζ hf_at hexp_at, (hasDerivAt_expCover ζ).deriv]
    ring
  rw [(hasFDerivAt_pulledBackPotential hf_diff hf_maps hζ).fderiv]
  change (2 / (1 - ‖f (expCover ζ)‖ ^ 2)) *
      inner ℝ (f (expCover ζ)) ((fderiv ℂ (f ∘ expCover) ζ) v) =
    2 / (1 - ‖f (expCover ζ)‖ ^ 2) *
      (Complex.I * expCover ζ * deriv f (expCover ζ) * v *
        starRingEnd ℂ (f (expCover ζ))).re
  have hlin : (fderiv ℂ (f ∘ expCover) ζ) v = v * deriv (f ∘ expCover) ζ := by
    have hv : v = v • (1 : ℂ) := by simp
    conv_lhs => rw [hv]
    rw [ContinuousLinearMap.map_smul, fderiv_apply_one_eq_deriv, smul_eq_mul]
  rw [hlin, hd_comp, Complex.inner]
  ring_nf

theorem norm_expCover (ζ : ℂ) : ‖expCover ζ‖ = Real.exp (-ζ.im) := by
  have hre : (Complex.I * ζ).re = -ζ.im := by simp [Complex.mul_re]
  rw [expCover_def, Complex.norm_exp, hre]

private lemma norm_fderiv_pulledBackPotential {f : ℂ → ℂ}
    (hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hf_maps : Set.MapsTo f (Metric.ball 0 1) (Metric.ball 0 1))
    {ζ : ℂ} (hζ : 0 < ζ.im) :
    ‖fderiv ℝ (pulledBackPotential f) ζ‖ =
      2 * Real.exp (-ζ.im) * ‖f (expCover ζ)‖ * ‖deriv f (expCover ζ)‖ /
        (1 - ‖f (expCover ζ)‖ ^ 2) := by
  have hz : expCover ζ ∈ ball (0 : ℂ) 1 := expCover_mem_ball hζ
  have hfz : ‖f (expCover ζ)‖ < 1 := mem_ball_zero_iff.mp (hf_maps hz)
  have hden_pos : 0 < 1 - ‖f (expCover ζ)‖ ^ 2 :=
    TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hfz
  set c : ℂ := Complex.I * expCover ζ * deriv f (expCover ζ) * starRingEnd ℂ (f (expCover ζ))
  have hc_norm : ‖c‖ = Real.exp (-ζ.im) * ‖f (expCover ζ)‖ * ‖deriv f (expCover ζ)‖ := by
    simp only [c, norm_mul, Complex.norm_I, one_mul, norm_expCover, Complex.norm_conj]
    ring
  have hval : ∀ v : ℂ, fderiv ℝ (pulledBackPotential f) ζ v =
      (2 / (1 - ‖f (expCover ζ)‖ ^ 2)) * (c * v).re := fun v ↦ by
    rw [fderiv_pulledBackPotential_apply hf_diff hf_maps hζ v]
    congr 2
    ring
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    rw [hval v, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
    have hre : |(c * v).re| ≤ ‖c‖ * ‖v‖ :=
      (Complex.abs_re_le_norm (c * v)).trans_eq (norm_mul c v)
    calc (2 / (1 - ‖f (expCover ζ)‖ ^ 2)) * |(c * v).re|
      _ ≤ (2 / (1 - ‖f (expCover ζ)‖ ^ 2)) * (‖c‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left hre (by positivity)
      _ = (2 * Real.exp (-ζ.im) * ‖f (expCover ζ)‖ * ‖deriv f (expCover ζ)‖ /
            (1 - ‖f (expCover ζ)‖ ^ 2)) * ‖v‖ := by
          rw [hc_norm]; ring
  · by_cases hc0 : c = 0
    · have hzero : 2 * Real.exp (-ζ.im) * ‖f (expCover ζ)‖ * ‖deriv f (expCover ζ)‖ /
          (1 - ‖f (expCover ζ)‖ ^ 2) = 0 := by
        have hcn : ‖c‖ = 0 := norm_eq_zero.mpr hc0
        rw [hc_norm] at hcn
        have hnum : 2 * Real.exp (-ζ.im) * ‖f (expCover ζ)‖ * ‖deriv f (expCover ζ)‖ = 0 := by
          linarith
        rw [hnum, zero_div]
      rw [hzero]
      exact norm_nonneg _
    · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc0
      let v : ℂ := starRingEnd ℂ c / ((‖c‖ : ℂ))
      have hv_norm : ‖v‖ = 1 := by
        simp [v, div_self hc_pos.ne']
      have hcv : c * v = ((‖c‖ : ℂ)) := by
        dsimp [v]
        rw [← mul_div_assoc, Complex.mul_conj', ← Complex.ofReal_pow, sq,
          Complex.ofReal_mul, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hc_pos.ne')]
      have hle := (fderiv ℝ (pulledBackPotential f) ζ).le_opNorm v
      rw [hv_norm, mul_one, hval v, hcv, Complex.ofReal_re, Real.norm_eq_abs,
        abs_of_nonneg (by positivity)] at hle
      calc 2 * Real.exp (-ζ.im) * ‖f (expCover ζ)‖ * ‖deriv f (expCover ζ)‖ /
            (1 - ‖f (expCover ζ)‖ ^ 2)
        _ = 2 / (1 - ‖f (expCover ζ)‖ ^ 2) * ‖c‖ := by rw [hc_norm]; ring
        _ ≤ ‖fderiv ℝ (pulledBackPotential f) ζ‖ := hle

theorem gradNormHalfSpace_liftedSelfMapPotential {f : ℂ → ℂ}
    (hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hf_maps : Set.MapsTo f (Metric.ball 0 1) (Metric.ball 0 1))
    {x : EuclideanSpace ℝ (Fin 1)} {y : ℝ} (hy : 0 < y) :
    gradNormHalfSpace (liftedSelfMapPotential f) x y =
      2 * Real.exp (-y) * ‖f (expHalfSpaceToDisk (x, y))‖ *
        ‖deriv f (expHalfSpaceToDisk (x, y))‖ /
          (1 - ‖f (expHalfSpaceToDisk (x, y))‖ ^ 2) := by
  rw [gradNormHalfSpace_def, liftHalfSpace_liftedSelfMapPotential]
  have him : 0 < ((x 0 : ℂ) + (y : ℂ) * Complex.I).im := by simp [hy]
  have hopen : IsOpen {ζ : ℂ | 0 < ζ.im} := isOpen_lt continuous_const Complex.continuous_im
  have hdiff_pb : DifferentiableAt ℝ (pulledBackPotential f)
      (euclideanTwoToComplexLIE (halfSpaceEquiv 1 (x, y))) := by
    rw [euclideanTwoToComplexLIE_halfSpaceEquiv]
    exact ((contDiffOn_pulledBackPotential f hf_diff hf_maps).differentiableOn
      (by simp)).differentiableAt (hopen.mem_nhds him)
  have hcomp : fderiv ℝ (pulledBackPotential f ∘ euclideanTwoToComplexLIE)
      (halfSpaceEquiv 1 (x, y)) =
      (fderiv ℝ (pulledBackPotential f) (euclideanTwoToComplexLIE (halfSpaceEquiv 1 (x, y)))).comp
        (euclideanTwoToComplexLIE : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ) :=
    (hdiff_pb.hasFDerivAt.comp (halfSpaceEquiv 1 (x, y))
      euclideanTwoToComplexLIE.hasFDerivAt).fderiv
  rw [hcomp, ContinuousLinearMap.opNorm_comp_linearIsometryEquiv,
    euclideanTwoToComplexLIE_halfSpaceEquiv]
  rw [norm_fderiv_pulledBackPotential hf_diff hf_maps him, expCover_eq_expHalfSpaceToDisk]
  simp

theorem laplacian_pulledBackPotential {f : ℂ → ℂ}
    (hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hf_maps : Set.MapsTo f (Metric.ball 0 1) (Metric.ball 0 1))
    {ζ : ℂ} (hζ : 0 < ζ.im) :
    Δ (pulledBackPotential f) ζ =
      4 * Real.exp (-2 * ζ.im) * ‖deriv f (expCover ζ)‖ ^ 2 /
        (1 - ‖f (expCover ζ)‖ ^ 2) ^ 2 := by
  have hz : expCover ζ ∈ ball (0 : ℂ) 1 := expCover_mem_ball hζ
  have hfz : ‖f (expCover ζ)‖ < 1 := mem_ball_zero_iff.mp (hf_maps hz)
  have hden_pos : 0 < 1 - ‖f (expCover ζ)‖ ^ 2 :=
    TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hfz
  have hopen : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  have hsmooth : ContDiffAt ℝ 3 (pulledBackPotential f) ζ :=
    ((contDiffOn_pulledBackPotential f hf_diff hf_maps).of_le (by norm_num)).contDiffAt
      (hopen.mem_nhds hζ)
  have hdiff_fd : DifferentiableAt ℝ (fderiv ℝ (pulledBackPotential f)) ζ :=
    (hsmooth.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)
  rw [TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I hdiff_fd]
  let g : ℂ → ℂ := f ∘ expCover
  have hg_holo : DifferentiableOn ℂ g {w : ℂ | 0 < w.im} :=
    hf_diff.comp ((contDiff_expCover (n := (⊤ : WithTop ℕ∞))).differentiable
      (by simp)).differentiableOn fun w hw ↦ expCover_mem_ball hw
  have hg_cd : ContDiffAt ℂ 2 g ζ :=
    (hg_holo.contDiffOn hopen).contDiffAt (hopen.mem_nhds hζ)
  have h_eq_nhds : ∀ᶠ w in 𝓝 ζ,
      fderiv ℝ (pulledBackPotential f) w 1 =
        2 / (1 - ‖g w‖ ^ 2) * (deriv g w * starRingEnd ℂ (g w)).re ∧
      fderiv ℝ (pulledBackPotential f) w Complex.I =
        2 / (1 - ‖g w‖ ^ 2) * (Complex.I * deriv g w * starRingEnd ℂ (g w)).re := by
    filter_upwards [hopen.mem_nhds hζ] with w hw
    have hw_ball : expCover w ∈ ball (0 : ℂ) 1 := expCover_mem_ball hw
    have hf_w : DifferentiableAt ℂ f (expCover w) :=
      hf_diff.differentiableAt (isOpen_ball.mem_nhds hw_ball)
    have hexp_w : DifferentiableAt ℂ expCover w := (hasDerivAt_expCover w).differentiableAt
    have hdg : deriv g w = Complex.I * expCover w * deriv f (expCover w) := by
      rw [deriv_comp w hf_w hexp_w, (hasDerivAt_expCover w).deriv]
      ring
    refine ⟨?_, ?_⟩
    · rw [fderiv_pulledBackPotential_apply hf_diff hf_maps hw 1]
      simp only [g, Function.comp_apply, hdg, mul_one]
    · rw [fderiv_pulledBackPotential_apply hf_diff hf_maps hw Complex.I]
      simp only [g, Function.comp_apply, hdg]
      ring_nf
  have h1_ev : (fun w ↦ fderiv ℝ (pulledBackPotential f) w 1) =ᶠ[𝓝 ζ]
      fun w ↦ 2 / (1 - ‖g w‖ ^ 2) * (deriv g w * starRingEnd ℂ (g w)).re :=
    h_eq_nhds.mono fun _ h ↦ h.1
  have hI_ev : (fun w ↦ fderiv ℝ (pulledBackPotential f) w Complex.I) =ᶠ[𝓝 ζ]
      fun w ↦ 2 / (1 - ‖g w‖ ^ 2) * (Complex.I * deriv g w * starRingEnd ℂ (g w)).re :=
    h_eq_nhds.mono fun _ h ↦ h.2
  rw [h1_ev.fderiv_eq, hI_ev.fderiv_eq]
  have hg_at1 : DifferentiableAt ℂ g ζ := hg_cd.differentiableAt (by norm_num)
  have hg_real : HasFDerivAt g ((fderiv ℂ g ζ).restrictScalars ℝ) ζ :=
    hg_at1.hasFDerivAt.restrictScalars ℝ
  have hdg_cd : ContDiffAt ℂ 1 (deriv g) ζ := by
    have hfd : ContDiffAt ℂ 1 (fderiv ℂ g) ζ := hg_cd.fderiv_right (m := 1) (by norm_num)
    have hclm := hfd.clm_apply (contDiffAt_const (c := (1 : ℂ)))
    have hev : (fun w ↦ (fderiv ℂ g w) 1) = deriv g := funext fun w ↦ fderiv_apply_one_eq_deriv
    rwa [hev] at hclm
  have hdg_at1 : DifferentiableAt ℂ (deriv g) ζ := hdg_cd.differentiableAt (by norm_num)
  have hdg_real : HasFDerivAt (deriv g) ((fderiv ℂ (deriv g) ζ).restrictScalars ℝ) ζ :=
    hdg_at1.hasFDerivAt.restrictScalars ℝ
  have hden_ne : 1 - ‖g ζ‖ ^ 2 ≠ 0 := hden_pos.ne'
  let df_den : ℂ →L[ℝ] ℝ :=
    -((2 : ℝ) • (innerSL ℝ (g ζ)).comp ((fderiv ℂ g ζ).restrictScalars ℝ))
  have hden_fderiv : HasFDerivAt (fun w ↦ 1 - ‖g w‖ ^ 2) df_den ζ := by
    simpa [df_den, two_smul] using hg_real.norm_sq.const_sub 1
  have hinv_fderiv : HasFDerivAt (fun w ↦ 2 / (1 - ‖g w‖ ^ 2))
      ((2 : ℝ) • ((-((1 - ‖g ζ‖ ^ 2) ^ 2)⁻¹) • df_den)) ζ := by
    have hinv : HasFDerivAt (fun w ↦ (1 - ‖g w‖ ^ 2)⁻¹)
        ((-((1 - ‖g ζ‖ ^ 2) ^ 2)⁻¹) • df_den) ζ :=
      (hasDerivAt_inv hden_ne).comp_hasFDerivAt ζ hden_fderiv
    simpa [div_eq_mul_inv] using hinv.const_mul (2 : ℝ)
  have hconj_fderiv : HasFDerivAt (fun w ↦ starRingEnd ℂ (g w))
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp ((fderiv ℂ g ζ).restrictScalars ℝ)) ζ :=
    Complex.conjCLE.hasFDerivAt.comp ζ hg_real
  have hprod1_fderiv : HasFDerivAt (fun w ↦ (deriv g w * starRingEnd ℂ (g w)).re)
      (Complex.reCLM.comp
        ((deriv g ζ • (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp ((fderiv ℂ g ζ).restrictScalars ℝ)) +
         (starRingEnd ℂ (g ζ) • (fderiv ℂ (deriv g) ζ).restrictScalars ℝ))) ζ := by
    have hm : HasFDerivAt (fun w ↦ deriv g w * starRingEnd ℂ (g w))
        ((deriv g ζ • (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp ((fderiv ℂ g ζ).restrictScalars ℝ)) +
         (starRingEnd ℂ (g ζ) • (fderiv ℂ (deriv g) ζ).restrictScalars ℝ)) ζ := by
      have hm0 := hdg_real.mul' hconj_fderiv
      convert hm0 using 1
      ext v
      simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, op_smul_eq_mul, mul_comm]
    exact Complex.reCLM.hasFDerivAt.comp ζ hm
  have hprodI_fderiv : HasFDerivAt (fun w ↦ (Complex.I * deriv g w * starRingEnd ℂ (g w)).re)
      (Complex.reCLM.comp
        (((Complex.I * deriv g ζ) •
          (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp ((fderiv ℂ g ζ).restrictScalars ℝ)) +
         (starRingEnd ℂ (g ζ) •
          (Complex.I • (fderiv ℂ (deriv g) ζ).restrictScalars ℝ)))) ζ := by
    have hIdg : HasFDerivAt (fun w ↦ Complex.I * deriv g w)
        (Complex.I • (fderiv ℂ (deriv g) ζ).restrictScalars ℝ) ζ :=
      hdg_real.const_mul Complex.I
    have hm : HasFDerivAt (fun w ↦ (Complex.I * deriv g w) * starRingEnd ℂ (g w))
        (((Complex.I * deriv g ζ) •
          (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp ((fderiv ℂ g ζ).restrictScalars ℝ)) +
         (starRingEnd ℂ (g ζ) •
          (Complex.I • (fderiv ℂ (deriv g) ζ).restrictScalars ℝ))) ζ := by
      have hm0 := hIdg.mul' hconj_fderiv
      convert hm0 using 1
      ext v
      simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, op_smul_eq_mul, mul_comm]
    exact Complex.reCLM.hasFDerivAt.comp ζ hm
  have hfull1 := (hinv_fderiv.mul hprod1_fderiv).fderiv
  have hfullI := (hinv_fderiv.mul hprodI_fderiv).fderiv
  change (fderiv ℝ ((fun w ↦ 2 / (1 - ‖g w‖ ^ 2)) *
      fun w ↦ (deriv g w * starRingEnd ℂ (g w)).re) ζ) 1 +
    (fderiv ℝ ((fun w ↦ 2 / (1 - ‖g w‖ ^ 2)) *
      fun w ↦ (Complex.I * deriv g w * starRingEnd ℂ (g w)).re) ζ) Complex.I =
    4 * Real.exp (-2 * ζ.im) * ‖deriv f (expCover ζ)‖ ^ 2 /
      (1 - ‖f (expCover ζ)‖ ^ 2) ^ 2
  rw [hfull1, hfullI]
  have hlin_g : ∀ v : ℂ, (fderiv ℂ g ζ) v = v * deriv g ζ := fun v ↦ by
    have hv : v = v • (1 : ℂ) := by simp
    conv_lhs => rw [hv]
    rw [ContinuousLinearMap.map_smul, fderiv_apply_one_eq_deriv, smul_eq_mul]
  have hlin_dg : ∀ v : ℂ, (fderiv ℂ (deriv g) ζ) v = v * deriv (deriv g) ζ := fun v ↦ by
    have hv : v = v • (1 : ℂ) := by simp
    conv_lhs => rw [hv]
    rw [ContinuousLinearMap.map_smul, fderiv_apply_one_eq_deriv, smul_eq_mul]
  simp only [df_den, add_apply, smul_apply, neg_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    smul_eq_mul, Complex.reCLM_apply]
  rw [hlin_g 1, hlin_g Complex.I, hlin_dg 1, hlin_dg Complex.I]
  have hinner1 : (innerSL ℝ (g ζ)) (1 * deriv g ζ) =
      (deriv g ζ * starRingEnd ℂ (g ζ)).re := by
    rw [one_mul, innerSL_apply_apply, Complex.inner]
  have hinnerI : (innerSL ℝ (g ζ)) (Complex.I * deriv g ζ) =
      (Complex.I * deriv g ζ * starRingEnd ℂ (g ζ)).re := by
    rw [innerSL_apply_apply, Complex.inner]
  have hconj_coe : ∀ w : ℂ, (Complex.conjCLE : ℂ →L[ℝ] ℂ) w = starRingEnd ℂ w := fun _ ↦ rfl
  rw [hinner1, hinnerI, hconj_coe, hconj_coe]
  simp only [one_mul, map_mul, Complex.conj_I]
  have hf_at : DifferentiableAt ℂ f (expCover ζ) :=
    hf_diff.differentiableAt (isOpen_ball.mem_nhds hz)
  have hexp_at : DifferentiableAt ℂ expCover ζ := (hasDerivAt_expCover ζ).differentiableAt
  have hdg_eq : deriv g ζ = Complex.I * expCover ζ * deriv f (expCover ζ) := by
    rw [deriv_comp ζ hf_at hexp_at, (hasDerivAt_expCover ζ).deriv]
    ring
  have hdg_norm_sq : ‖deriv g ζ‖ ^ 2 = Real.exp (-2 * ζ.im) * ‖deriv f (expCover ζ)‖ ^ 2 := by
    rw [hdg_eq, norm_mul, norm_mul, Complex.norm_I, one_mul, norm_expCover, mul_pow,
      ← Real.exp_nat_mul]
    ring_nf
  have hrhs_eq : 4 * Real.exp (-2 * ζ.im) * ‖deriv f (expCover ζ)‖ ^ 2 /
      (1 - ‖f (expCover ζ)‖ ^ 2) ^ 2 = 4 * ‖deriv g ζ‖ ^ 2 / (1 - ‖g ζ‖ ^ 2) ^ 2 := by
    rw [hdg_norm_sq]
    simp only [g, Function.comp_apply]
    ring
  rw [hrhs_eq]
  set a := g ζ
  set b := deriv g ζ
  set c2 := deriv (deriv g) ζ
  have hb_re : (b * starRingEnd ℂ b).re = ‖b‖ ^ 2 := by
    rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hre1 : (b * starRingEnd ℂ b + starRingEnd ℂ a * c2).re =
      ‖b‖ ^ 2 + (starRingEnd ℂ a * c2).re := by
    rw [Complex.add_re, hb_re]
  have hre2 : (Complex.I * b * (-Complex.I * starRingEnd ℂ b) +
      starRingEnd ℂ a * (Complex.I * (Complex.I * c2))).re =
      ‖b‖ ^ 2 - (starRingEnd ℂ a * c2).re := by
    have hid1 : Complex.I * b * (-Complex.I * starRingEnd ℂ b) = b * starRingEnd ℂ b := by
      calc Complex.I * b * (-Complex.I * starRingEnd ℂ b)
        _ = -(Complex.I * Complex.I) * (b * starRingEnd ℂ b) := by ring
        _ = -(-1) * (b * starRingEnd ℂ b) := by rw [Complex.I_mul_I]
        _ = b * starRingEnd ℂ b := by ring
    have hid2 : starRingEnd ℂ a * (Complex.I * (Complex.I * c2)) = -(starRingEnd ℂ a * c2) := by
      calc starRingEnd ℂ a * (Complex.I * (Complex.I * c2))
        _ = (Complex.I * Complex.I) * (starRingEnd ℂ a * c2) := by ring
        _ = (-1) * (starRingEnd ℂ a * c2) := by rw [Complex.I_mul_I]
        _ = -(starRingEnd ℂ a * c2) := by ring
    rw [hid1, hid2, Complex.add_re, Complex.neg_re, hb_re, sub_eq_add_neg]
  have hcross : (b * starRingEnd ℂ a).re * (b * starRingEnd ℂ a).re +
      (Complex.I * b * starRingEnd ℂ a).re * (Complex.I * b * starRingEnd ℂ a).re =
      ‖a‖ ^ 2 * ‖b‖ ^ 2 := by
    set w := b * starRingEnd ℂ a
    have hw_norm : ‖w‖ ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 := by
      rw [norm_mul, Complex.norm_conj, mul_pow, mul_comm]
    have hIw : (Complex.I * w).re = -w.im := by simp [Complex.mul_re]
    have hIw_eq : Complex.I * b * starRingEnd ℂ a = Complex.I * w := by ring
    rw [hIw_eq, hIw]
    calc w.re * w.re + (-w.im) * (-w.im)
      _ = w.re * w.re + w.im * w.im := by ring
      _ = Complex.normSq w := (Complex.normSq_apply w).symm
      _ = ‖w‖ ^ 2 := Complex.normSq_eq_norm_sq w
      _ = ‖a‖ ^ 2 * ‖b‖ ^ 2 := hw_norm
  have hcomm1 : b * starRingEnd ℂ a = starRingEnd ℂ a * b := mul_comm _ _
  have hcomm2 : Complex.I * b * starRingEnd ℂ a = starRingEnd ℂ a * b * Complex.I := by ring
  rw [hcomm1, hcomm2] at hcross
  rw [hre1, hre2]
  field_simp [hden_ne]
  linear_combination 4 * hcross

/-- Exact formula for the upper half-space Laplacian of `liftedSelfMapPotential f`:
$\Delta u(x, y) = \frac{4 e^{-2y} |f'(e^{ix - y})|^2}{(1 - |f(e^{ix - y})|^2)^2}$. -/
theorem laplacianHalfSpace_liftedSelfMapPotential {f : ℂ → ℂ}
    (hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hf_maps : Set.MapsTo f (Metric.ball 0 1) (Metric.ball 0 1))
    (x : EuclideanSpace ℝ (Fin 1)) {y : ℝ} (hy : 0 < y) :
    laplacianHalfSpace (liftedSelfMapPotential f) x y =
      4 * Real.exp (-2 * y) * ‖deriv f (expHalfSpaceToDisk (x, y))‖ ^ 2 /
        (1 - ‖f (expHalfSpaceToDisk (x, y))‖ ^ 2) ^ 2 := by
  rw [laplacianHalfSpace_def, liftHalfSpace_liftedSelfMapPotential]
  have hlap := congrFun (TauCeti.laplacian_comp_linearIsometryEquiv_right
    euclideanTwoToComplexLIE (pulledBackPotential f)) (halfSpaceEquiv 1 (x, y))
  dsimp only [Function.comp_apply] at hlap
  rw [hlap, euclideanTwoToComplexLIE_halfSpaceEquiv]
  have him : 0 < ((x 0 : ℂ) + (y : ℂ) * Complex.I).im := by simp [hy]
  rw [laplacian_pulledBackPotential hf_diff hf_maps him, expCover_eq_expHalfSpaceToDisk]
  simp

theorem two_mul_exp_neg_div_one_sub_sq_le_one {y : ℝ} (hy : 0 < y) :
    2 * Real.exp (-y) / (1 - Real.exp (-2 * y)) ≤ 1 / y := by
  have hexp_pos : 0 < Real.exp (-y) := Real.exp_pos (-y)
  have hsq : Real.exp (-2 * y) = Real.exp (-y) ^ 2 := by
    rw [← Real.exp_nat_mul]
    ring_nf
  have hden_pos : 0 < 1 - Real.exp (-2 * y) := by
    have hexp_lt : Real.exp (-y) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hy)
    rw [hsq]
    nlinarith
  rw [div_le_div_iff₀ hden_pos hy, one_mul, hsq]
  have hsinh : y ≤ Real.sinh y := by
    have hmono : Monotone (fun t : ℝ ↦ Real.sinh t - t) := by
      refine monotone_of_deriv_nonneg (Real.differentiable_sinh.sub differentiable_id) fun t ↦ ?_
      have hd : HasDerivAt (fun s : ℝ ↦ Real.sinh s - s) (Real.cosh t - 1) t :=
        (Real.hasDerivAt_sinh t).sub (hasDerivAt_id t)
      rw [hd.deriv]
      linarith [Real.one_le_cosh t]
    have h0 := hmono hy.le
    simp only [Real.sinh_zero, sub_zero] at h0
    linarith
  rw [Real.sinh_eq] at hsinh
  have hmul := mul_le_mul_of_nonneg_right hsinh hexp_pos.le
  have h1 : (Real.exp y - Real.exp (-y)) / 2 * Real.exp (-y) =
      (1 - Real.exp (-y) ^ 2) / 2 := by
    have h0 : Real.exp y * Real.exp (-y) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    ring_nf
    rw [h0]
    ring
  rw [h1] at hmul
  linarith

end Papers.arxiv_2605_20018
