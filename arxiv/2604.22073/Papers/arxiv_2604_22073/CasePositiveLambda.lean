module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helge Kristian Jenssen, "Cumulative Euler
   flows", arXiv:2604.22073v1, https://arxiv.org/abs/2604.22073v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_22073.AffineSetup
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.EMetricSpace.BoundedVariation

import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Case (A): Radial Affine Flows with $\lambda > 0$

Formalization of Subsection 9.1 (`\label{lambda_pos}`, lines 1310–1473) of Helge Kristian Jenssen,
*Cumulative Euler flows* (`arXiv:2604.22073v1`): the no-accumulation lower bound and horizontal
asymptotes along `\label{once_intgrtd}`, singular integrability at $\xi = \alpha_*^+$ (Remark
9.1), implicit quadrature before and after stagnation
(including Erratum 3a and its repair), global $C^2$ existence of $\alpha(t)$, the far-field vs.
vacuum-interface dichotomy (Cases (Aa) and (Ab)), and Gaussian instantaneous velocity blowup
(Example 9.1) with uniform $L^1(\mathbb{R})$/$BV(\mathbb{R})$ smallness
and initial strict hyperbolicity in 1D (Remark 9.2).
-/

public section
noncomputable section

namespace Papers.arxiv_2604_22073

open CompressibleEuler Filter MeasureTheory Set Topology

/-! ### Integrand, lower bound, and Remark 9.1 -/

section IntegrandAndBounds

/-- The quadrature integrand
$\frac{\xi^{n(\gamma - 1)/2}}{\sqrt{\xi^{n(\gamma - 1)} - \alpha_*^{n(\gamma - 1)}}}$
on the left-hand side of `\label{alpha_formula}`. -/
def caseAIntegrand (n : ℕ) (γ αStar ξ : ℝ) : ℝ :=
  ξ ^ ((n : ℝ) * (γ - 1) / 2) / Real.sqrt (ξ ^ ((n : ℝ) * (γ - 1)) - αStar ^ ((n : ℝ) * (γ - 1)))

theorem caseAIntegrand_def (n : ℕ) (γ αStar ξ : ℝ) :
    caseAIntegrand n γ αStar ξ =
      ξ ^ ((n : ℝ) * (γ - 1) / 2) /
        Real.sqrt (ξ ^ ((n : ℝ) * (γ - 1)) - αStar ^ ((n : ℝ) * (γ - 1))) := by rfl

/-- Key algebraic identity: for $\lambda > 0$, $a > 0$, $x > 0$,
$a - a_0 x^{-\beta} = a (x^\beta - \alpha_*^\beta) / x^\beta$. -/
private theorem caseA_energy_sub_eq {n : ℕ} (hn : 1 ≤ n) {γ lam a x : ℝ}
    (hγ : 1 < γ) (hlam : 0 < lam) (ha : 0 < a) (hx : 0 < x) :
    let β : ℝ := (n : ℝ) * (γ - 1)
    a - 2 * lam / β * x ^ (-β) = a * (x ^ β - (alphaStar n γ lam a) ^ β) / x ^ β := by
  intro β; have hβ_pos : 0 < β := mul_pos (Nat.cast_pos.mpr (by omega)) (by linarith)
  have hxβ_pos : 0 < x ^ β := Real.rpow_pos_of_pos hx β
  have hstar := alphaStar_rpow_beta hn hγ hlam.ne' ha.ne'
  rw [abs_of_pos hlam, abs_of_pos ha] at hstar
  change (alphaStar n γ lam a) ^ β = 2 * lam / (β * a) at hstar
  rw [hstar, Real.rpow_neg hx.le]; field_simp [hβ_pos.ne', ha.ne', hxβ_pos.ne']

private theorem caseA_pointwise_bounds {n : ℕ} (hn : 1 ≤ n) {γ lam a x v : ℝ}
    (hγ : 1 < γ) (hlam : 0 < lam) (ha : aZero n γ lam ≤ a) (hx : 0 < x)
    (hE : affineEnergy n γ lam x v = a) :
    alphaStar n γ lam a ≤ x ∧ |v| < Real.sqrt a := by
  have hβ_pos : 0 < (n : ℝ) * (γ - 1) := mul_pos (Nat.cast_pos.mpr (by omega)) (by linarith)
  have ha_pos : 0 < a := lt_of_lt_of_le (by rw [aZero_def]; positivity) ha
  rw [affineEnergy_def] at hE
  have hpot_pos : 0 < 2 * lam / ((n : ℝ) * (γ - 1)) * x ^ (-(n : ℝ) * (γ - 1)) :=
    mul_pos (by positivity) (Real.rpow_pos_of_pos hx _)
  have hpot_le : 2 * lam / ((n : ℝ) * (γ - 1)) * x ^ (-(n : ℝ) * (γ - 1)) ≤ a := by
    nlinarith [sq_nonneg v]
  have hstar_pow := alphaStar_rpow_beta hn hγ hlam.ne' ha_pos.ne'
  rw [abs_of_pos hlam, abs_of_pos ha_pos] at hstar_pow
  have hxpow_pos : 0 < x ^ ((n : ℝ) * (γ - 1)) := Real.rpow_pos_of_pos hx _
  rw [neg_mul, Real.rpow_neg hx.le] at hpot_le
  have hpow_ge : (alphaStar n γ lam a) ^ ((n : ℝ) * (γ - 1)) ≤ x ^ ((n : ℝ) * (γ - 1)) := by
    rw [hstar_pow, div_le_iff₀ (mul_pos hβ_pos ha_pos)]
    have hmul := mul_le_mul_of_nonneg_right hpot_le hxpow_pos.le
    rw [mul_assoc, inv_mul_cancel₀ hxpow_pos.ne', mul_one, div_le_iff₀ hβ_pos] at hmul; linarith
  exact ⟨by_contra fun hlt ↦ not_lt_of_ge hpow_ge (Real.rpow_lt_rpow hx.le (lt_of_not_ge hlt)
      hβ_pos),
    by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)⟩

/-- Case (A) uniform lower bound, horizontal asymptotes, and absence of accumulation
(Subsection 9.1, lines 1312–1319): when $n \ge 1$, $\gamma > 1$, $\lambda > 0$, and $a \ge a_0$,
any positive trajectory $\alpha$ with $E(\alpha(t), \dot{\alpha}(t)) = a$ on $I$ satisfies
$\alpha(t) \ge \alpha_* > 0$ and $|\dot{\alpha}(t)| < \sqrt{a}$, has $\dot{\alpha}^2 \to a$ as
$\alpha \to +\infty$, and cannot accumulate at $0$ as $t \uparrow t_c$. -/
theorem caseA_lower_bound_and_no_accumulation {n : ℕ} (hn : 1 ≤ n) {γ lam a : ℝ}
    {α : ℝ → ℝ} {I : Set ℝ} (hγ : 1 < γ) (hlam : 0 < lam) (ha : aZero n γ lam ≤ a)
    (hpos : ∀ t ∈ I, 0 < α t) (hE : ∀ t ∈ I, affineEnergy n γ lam (α t) (deriv α t) = a) :
    0 < alphaStar n γ lam a ∧
      (∀ t ∈ I, alphaStar n γ lam a ≤ α t ∧ |deriv α t| < Real.sqrt a) ∧
      (Tendsto α atTop atTop → Tendsto (fun t ↦ (deriv α t) ^ 2) (atTop ⊓ 𝓟 I) (𝓝 a)) ∧
      (∀ tc > 0, Ioo 0 tc ⊆ I → ¬ Tendsto α (𝓝[<] tc) (𝓝 0)) := by
  have hβ_pos : 0 < (n : ℝ) * (γ - 1) := mul_pos (Nat.cast_pos.mpr (by omega)) (by linarith)
  have ha_pos : 0 < a := lt_of_lt_of_le (by rw [aZero_def]; positivity) ha
  have hstar_pos : 0 < alphaStar n γ lam a := alphaStar_pos hn hγ hlam.ne' ha_pos.ne'
  refine ⟨hstar_pos, fun t ht ↦ caseA_pointwise_bounds hn hγ hlam ha (hpos t ht) (hE t ht), ?_, ?_⟩
  · intro hα_top
    have hsub : Tendsto (fun t ↦ a - 2 * lam / ((n : ℝ) * (γ - 1)) * (α t) ^ (-(n : ℝ) * (γ - 1)))
        (atTop ⊓ 𝓟 I) (𝓝 a) := by
      simpa [neg_mul] using tendsto_const_nhds.sub
        ((((tendsto_rpow_neg_atTop hβ_pos).comp hα_top).mono_left inf_le_left).const_mul
          (2 * lam / ((n : ℝ) * (γ - 1))))
    refine hsub.congr' (eventuallyEq_inf_principal_iff.mpr (Eventually.of_forall fun t ht ↦ ?_))
    have hEt := hE t ht; rw [affineEnergy_def] at hEt; linarith
  · intro tc htc hsub hacc; let _ : (𝓝[<] tc).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, htc⟩
    obtain ⟨t, htIoo, htlt⟩ := Filter.Eventually.exists
      (Filter.inter_mem (Ioo_mem_nhdsLT htc) (hacc.eventually (Iio_mem_nhds hstar_pos)))
    exact not_lt_of_ge
      (caseA_pointwise_bounds hn hγ hlam ha (hpos t (hsub htIoo)) (hE t (hsub htIoo))).1 htlt

private theorem rpow_sub_rpow_mvt_bounds {αStar β ξ y : ℝ}
    (hα : 0 < αStar) (hβ : 0 < β) (hξ : αStar < ξ) (hξy : ξ ≤ y) :
    β * min (αStar ^ (β - 1)) (y ^ (β - 1)) * (ξ - αStar) ≤ ξ ^ β - αStar ^ β ∧
      ξ ^ β - αStar ^ β ≤ β * max (αStar ^ (β - 1)) (y ^ (β - 1)) * (ξ - αStar) := by
  have hsub_pos : 0 < ξ - αStar := sub_pos.mpr hξ
  obtain ⟨z, hz, hz_eq⟩ := exists_hasDerivAt_eq_slope (fun w : ℝ ↦ w ^ β)
    (fun x : ℝ ↦ β * x ^ (β - 1)) hξ
    (continuousOn_id.rpow_const fun x hx ↦ Or.inl (lt_of_lt_of_le hα hx.1).ne')
    (fun x hx ↦ by
      simpa [mul_comm] using (hasDerivAt_id x).rpow_const (Or.inl (lt_trans hα hx.1).ne'))
  have hsl : ξ ^ β - αStar ^ β = β * z ^ (β - 1) * (ξ - αStar) := by
    rw [hz_eq]; field_simp [hsub_pos.ne']
  have hz_pos : 0 < z := lt_trans hα hz.1
  have hbounds : min (αStar ^ (β - 1)) (y ^ (β - 1)) ≤ z ^ (β - 1) ∧
      z ^ (β - 1) ≤ max (αStar ^ (β - 1)) (y ^ (β - 1)) := by
    rcases le_or_gt 1 β with hβ1 | hβ1
    · exact ⟨le_trans (min_le_left _ _) (Real.rpow_le_rpow hα.le hz.1.le (by linarith)),
        le_trans (Real.rpow_le_rpow hz_pos.le (le_trans hz.2.le hξy) (by linarith))
          (le_max_right _ _)⟩
    · have hanti : ∀ u v : ℝ, 0 < u → u ≤ v → v ^ (β - 1) ≤ u ^ (β - 1) := fun u v hu huv ↦ by
        rw [show v ^ (β - 1) = (v ^ (1 - β))⁻¹ by
              rw [← Real.rpow_neg (lt_of_lt_of_le hu huv).le]; congr 1; ring,
            show u ^ (β - 1) = (u ^ (1 - β))⁻¹ by rw [← Real.rpow_neg hu.le]; congr 1; ring]
        exact inv_anti₀ (Real.rpow_pos_of_pos hu _)
          (Real.rpow_le_rpow hu.le huv (show 0 ≤ 1 - β by linarith))
      exact ⟨le_trans (min_le_right _ _) (hanti _ _ hz_pos (le_trans hz.2.le hξy)),
        le_trans (hanti _ _ hα hz.1.le) (le_max_left _ _)⟩
  rw [hsl]
  exact ⟨mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbounds.1 hβ.le) hsub_pos.le,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbounds.2 hβ.le) hsub_pos.le⟩

private theorem intervalIntegrable_sub_rpow_neg_half (a b : ℝ) :
    IntervalIntegrable (fun ξ : ℝ ↦ (ξ - a) ^ (-(1 / 2 : ℝ))) volume a b := by
  simpa [zero_add, sub_add_cancel] using
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := b - a) (by norm_num)).comp_sub_right a

private theorem caseAIntegrand_pointwise_mvt_bounds {n : ℕ} (hn : 1 ≤ n) {γ αStar ξ y : ℝ}
    (hγ : 1 < γ) (hα : 0 < αStar) (hξ : αStar < ξ) (hξy : ξ ≤ y) :
    let β : ℝ := (n : ℝ) * (γ - 1)
    (αStar ^ (β / 2) / Real.sqrt (β * max (αStar ^ (β - 1)) (y ^ (β - 1)))) *
        (ξ - αStar) ^ (-(1 / 2 : ℝ)) ≤ caseAIntegrand n γ αStar ξ ∧
      caseAIntegrand n γ αStar ξ ≤
        (y ^ (β / 2) / Real.sqrt (β * min (αStar ^ (β - 1)) (y ^ (β - 1)))) *
          (ξ - αStar) ^ (-(1 / 2 : ℝ)) := by
  intro β; have hβ_pos : 0 < β := mul_pos (Nat.cast_pos.mpr (by omega)) (by linarith)
  have hξ_pos : 0 < ξ := lt_trans hα hξ; have hy_pos : 0 < y := lt_of_lt_of_le hξ_pos hξy
  have hsub_pos : 0 < ξ - αStar := sub_pos.mpr hξ
  have hmvt := rpow_sub_rpow_mvt_bounds hα hβ_pos hξ hξy
  have hdiff_pos : 0 < ξ ^ β - αStar ^ β := sub_pos.mpr (Real.rpow_lt_rpow hα.le hξ hβ_pos)
  have hmin_pos : 0 < β * min (αStar ^ (β - 1)) (y ^ (β - 1)) :=
    mul_pos hβ_pos (lt_min (Real.rpow_pos_of_pos hα _) (Real.rpow_pos_of_pos hy_pos _))
  have hmax_pos : 0 < β * max (αStar ^ (β - 1)) (y ^ (β - 1)) :=
    mul_pos hβ_pos (lt_max_of_lt_left (Real.rpow_pos_of_pos hα _))
  rw [show (ξ - αStar) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (ξ - αStar))⁻¹ by
        rw [Real.sqrt_eq_rpow, Real.rpow_neg hsub_pos.le], caseAIntegrand_def]
  change _ ≤ ξ ^ (β / 2) / Real.sqrt (ξ ^ β - αStar ^ β) ∧
    ξ ^ (β / 2) / Real.sqrt (ξ ^ β - αStar ^ β) ≤ _
  refine ⟨?_, ?_⟩
  · rw [div_mul_eq_mul_div, ← div_eq_mul_inv, div_div]
    exact div_le_div₀ (Real.rpow_nonneg hξ_pos.le _) (Real.rpow_le_rpow hα.le hξ.le (by positivity))
      (Real.sqrt_pos.mpr hdiff_pos)
      (by rw [mul_comm, ← Real.sqrt_mul hmax_pos.le]; exact Real.sqrt_le_sqrt hmvt.2)
  · rw [div_mul_eq_mul_div, ← div_eq_mul_inv, div_div]
    exact div_le_div₀ (Real.rpow_nonneg hy_pos.le _)
      (Real.rpow_le_rpow hξ_pos.le hξy (by positivity))
      (mul_pos (Real.sqrt_pos.mpr hsub_pos) (Real.sqrt_pos.mpr hmin_pos))
      (by rw [mul_comm, ← Real.sqrt_mul hmin_pos.le]; exact Real.sqrt_le_sqrt hmvt.1)

/-- Remark 9.1 (`\label{intgrbl}`, lines 1338–1340): `caseAIntegrand n γ αStar` is integrable at
$\xi = \alpha_*^+$, i.e., `IntervalIntegrable` on $\alpha_* .. b$ for every $b \ge \alpha_* > 0$. -/
theorem caseA_remark_intgrbl {n : ℕ} (hn : 1 ≤ n) {γ αStar b : ℝ}
    (hγ : 1 < γ) (hα : 0 < αStar) (hb : αStar ≤ b) :
    IntervalIntegrable (caseAIntegrand n γ αStar) volume αStar b := by
  rcases eq_or_lt_of_le hb with rfl | hlt; · exact IntervalIntegrable.refl
  set β : ℝ := (n : ℝ) * (γ - 1)
  have hβ_pos : 0 < β := mul_pos (Nat.cast_pos.mpr (by omega)) (by linarith)
  set M : ℝ := b ^ (β / 2) / Real.sqrt (β * min (αStar ^ (β - 1)) (b ^ (β - 1)))
  have hmaj := (intervalIntegrable_sub_rpow_neg_half αStar b).const_mul M
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hb] at hmaj ⊢
  have hcont_Ioo : ContinuousOn (caseAIntegrand n γ αStar) (Ioo αStar b) := fun ξ hξ ↦ by
    have hξ_pos : 0 < ξ := lt_trans hα hξ.1
    exact ((ContinuousAt.rpow_const continuousAt_id (Or.inl hξ_pos.ne')).div
      (Real.continuous_sqrt.continuousAt.comp ((ContinuousAt.rpow_const continuousAt_id
        (Or.inl hξ_pos.ne')).sub continuousAt_const)) (Real.sqrt_pos.mpr
        (sub_pos.mpr (Real.rpow_lt_rpow hα.le hξ.1 hβ_pos))).ne').continuousWithinAt
  refine hmaj.mono' (hcont_Ioo.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with ξ hξ
  have hξ_pos : 0 < ξ := lt_trans hα hξ.1
  rw [Real.norm_of_nonneg (by rw [caseAIntegrand_def]; positivity)]
  exact (caseAIntegrand_pointwise_mvt_bounds hn hγ hα hξ.1 hξ.2.le).2

/-- Interval integrability of `caseAIntegrand n γ αStar` between any two points in `[αStar, ∞)`. -/
theorem caseAIntegrand_intervalIntegrable {n : ℕ} (hn : 1 ≤ n) {γ αStar u v : ℝ}
    (hγ : 1 < γ) (hα : 0 < αStar) (hu : αStar ≤ u) (hv : αStar ≤ v) :
    IntervalIntegrable (caseAIntegrand n γ αStar) volume u v :=
  (caseA_remark_intgrbl hn hγ hα hu).symm.trans (caseA_remark_intgrbl hn hγ hα hv)

end IntegrandAndBounds

/-! ### Implicit quadrature formula, Erratum 3a, and global existence -/

section QuadratureAndExistence

private theorem caseAIntegrand_continuousAt {n : ℕ} {γ αStar y : ℝ}
    (hγ : 1 < γ) (hα : 0 < αStar) (hy : αStar < y) :
    ContinuousAt (caseAIntegrand n γ αStar) y := by
  by_cases hn0 : n = 0
  · subst hn0; exact (by ext x; simp [caseAIntegrand_def] :
      caseAIntegrand 0 γ αStar = fun _ ↦ 1 / 0) ▸ continuousAt_const
  have hβ_pos : 0 < (n : ℝ) * (γ - 1) :=
    mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)) (by linarith)
  have hy_pos : 0 < y := lt_trans hα hy
  exact (ContinuousAt.rpow_const continuousAt_id (Or.inl hy_pos.ne')).div
    (Real.continuous_sqrt.continuousAt.comp
      ((ContinuousAt.rpow_const continuousAt_id (Or.inl hy_pos.ne')).sub continuousAt_const))
    (Real.sqrt_pos.mpr (sub_pos.mpr (Real.rpow_lt_rpow hα.le hy hβ_pos))).ne'

private theorem caseAIntegrand_mul_deriv_eq {n : ℕ} (hn : 1 ≤ n) {γ lam a x v : ℝ}
    (hγ : 1 < γ) (hlam : 0 < lam) (ha : aZero n γ lam ≤ a)
    (hx : alphaStar n γ lam a < x) (hE : affineEnergy n γ lam x v = a) :
    caseAIntegrand n γ (alphaStar n γ lam a) x * |v| = Real.sqrt a := by
  have hβ_pos : 0 < (n : ℝ) * (γ - 1) := mul_pos (Nat.cast_pos.mpr (by omega)) (by linarith)
  have ha_pos : 0 < a := lt_of_lt_of_le (by rw [aZero_def]; positivity) ha
  have hstar_pos : 0 < alphaStar n γ lam a := alphaStar_pos hn hγ hlam.ne' ha_pos.ne'
  have hx_pos : 0 < x := lt_trans hstar_pos hx
  have hv_sq : v ^ 2 = a * (x ^ ((n : ℝ) * (γ - 1)) - (alphaStar n γ lam a) ^ ((n : ℝ) * (γ - 1))) /
      x ^ ((n : ℝ) * (γ - 1)) := by
    have hsub := caseA_energy_sub_eq hn hγ hlam ha_pos hx_pos
    rw [affineEnergy_def, neg_mul] at hE; linarith
  have hdiff_pos : 0 < x ^ ((n : ℝ) * (γ - 1)) - (alphaStar n γ lam a) ^ ((n : ℝ) * (γ - 1)) :=
    sub_pos.mpr (Real.rpow_lt_rpow hstar_pos.le hx hβ_pos)
  rw [caseAIntegrand_def, ← Real.sqrt_sq_eq_abs, hv_sq,
    Real.sqrt_div (mul_nonneg ha_pos.le hdiff_pos.le), Real.sqrt_mul ha_pos.le,
    show Real.sqrt (x ^ ((n : ℝ) * (γ - 1))) = x ^ ((n : ℝ) * (γ - 1) / 2) by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx_pos.le]; congr 1; ring]
  field_simp [(Real.sqrt_pos.mpr hdiff_pos).ne', (Real.rpow_pos_of_pos hx_pos _).ne']

private theorem caseAIntegrand_stronglyMeasurableAtFilter {n : ℕ} (hn : 1 ≤ n) {γ αStar y : ℝ}
    (hγ : 1 < γ) (hα : 0 < αStar) (hy : αStar < y) :
    StronglyMeasurableAtFilter (caseAIntegrand n γ αStar) (𝓝 y) := by
  have hβ_pos : 0 < (n : ℝ) * (γ - 1) := mul_pos (Nat.cast_pos.mpr (by omega)) (by linarith)
  set m : ℝ := (αStar + y) / 2
  have hm_gt : αStar < m := by simp only [m]; linarith
  have hm_lt : m < y := by simp only [m]; linarith
  set δ : ℝ := m ^ ((n : ℝ) * (γ - 1)) - αStar ^ ((n : ℝ) * (γ - 1))
  have hδ_pos : 0 < δ := sub_pos.mpr (Real.rpow_lt_rpow hα.le hm_gt hβ_pos)
  let fAux : ℝ → ℝ := fun x ↦ x ^ ((n : ℝ) * (γ - 1) / 2) /
    Real.sqrt (max (x ^ ((n : ℝ) * (γ - 1)) - αStar ^ ((n : ℝ) * (γ - 1))) δ)
  have hf_cont : Continuous fAux := (continuous_id.rpow_const fun _ ↦ Or.inr (by positivity)).div
    (Real.continuous_sqrt.comp ((continuous_id.rpow_const
      (fun _ ↦ Or.inr hβ_pos.le)).sub continuous_const |>.max continuous_const))
    fun x ↦ (Real.sqrt_pos.mpr (lt_of_lt_of_le hδ_pos (le_max_right _ _))).ne'
  refine ⟨Ioi m, Ioi_mem_nhds hm_lt, hf_cont.aestronglyMeasurable.restrict.congr
    (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ ?_)⟩
  have hgt : δ ≤ x ^ ((n : ℝ) * (γ - 1)) - αStar ^ ((n : ℝ) * (γ - 1)) :=
    sub_le_sub_right (Real.rpow_le_rpow (lt_trans hα hm_gt).le (mem_Ioi.mp hx).le hβ_pos.le) _
  simp [fAux, caseAIntegrand_def, max_eq_left hgt]

private theorem caseA_quadrature_interval_pos {n : ℕ} (hn : 1 ≤ n) {γ lam a t₁ t₂ : ℝ}
    {α : ℝ → ℝ} (hγ : 1 < γ) (hlam : 0 < lam) (ha : aZero n γ lam ≤ a) (ht : t₁ ≤ t₂)
    (hcont : ContinuousOn α (Icc t₁ t₂)) (hge : ∀ τ ∈ Icc t₁ t₂, alphaStar n γ lam a ≤ α τ)
    (hdiff : ∀ τ ∈ Ioo t₁ t₂, DifferentiableAt ℝ α τ) (hpos' : ∀ τ ∈ Ioo t₁ t₂, 0 < deriv α τ)
    (hE : ∀ τ ∈ Ioo t₁ t₂, affineEnergy n γ lam (α τ) (deriv α τ) = a) :
    ∫ ξ in α t₁..α t₂, caseAIntegrand n γ (alphaStar n γ lam a) ξ = Real.sqrt a * (t₂ - t₁) := by
  rcases eq_or_lt_of_le ht with rfl | hlt; · simp
  have ha_pos : 0 < a := lt_of_lt_of_le (by rw [aZero_def]; positivity) ha
  set αs : ℝ := alphaStar n γ lam a
  have hαs_pos : 0 < αs := alphaStar_pos hn hγ hlam.ne' ha_pos.ne'
  set Ψ : ℝ → ℝ := fun y ↦ ∫ ξ in α t₁..y, caseAIntegrand n γ αs ξ
  have h_mono : StrictMonoOn α (Icc t₁ t₂) := strictMonoOn_of_hasDerivWithinAt_pos
    (convex_Icc t₁ t₂) hcont
    (fun τ hτ ↦ by rw [interior_Icc] at hτ; exact (hdiff τ hτ).hasDerivAt.hasDerivWithinAt)
    (fun τ hτ ↦ by rw [interior_Icc] at hτ; exact hpos' τ hτ)
  have hΨ_cont : ContinuousOn (fun τ ↦ Ψ (α τ)) (Icc t₁ t₂) := by
    have hprim := intervalIntegral.continuousOn_primitive_interval'
      (caseAIntegrand_intervalIntegrable hn hγ hαs_pos
        (hge t₁ (left_mem_Icc.mpr ht)) (hge t₂ (right_mem_Icc.mpr ht))) left_mem_uIcc
    rw [uIcc_of_le (h_mono.monotoneOn (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht)] at hprim
    exact hprim.comp hcont fun τ hτ ↦
      ⟨h_mono.monotoneOn (left_mem_Icc.mpr ht) hτ hτ.1,
        h_mono.monotoneOn hτ (right_mem_Icc.mpr ht) hτ.2⟩
  have hΨ_deriv : ∀ τ ∈ Ioo t₁ t₂, HasDerivAt (fun s ↦ Ψ (α s)) (Real.sqrt a) τ := fun τ hτ ↦ by
    have hgt : αs < α τ := lt_of_le_of_lt (hge t₁ (left_mem_Icc.mpr ht))
      (h_mono (left_mem_Icc.mpr ht) ⟨hτ.1.le, hτ.2.le⟩ hτ.1)
    have hcomp := (intervalIntegral.integral_hasDerivAt_right
      (caseAIntegrand_intervalIntegrable hn hγ hαs_pos (hge t₁ (left_mem_Icc.mpr ht)) hgt.le)
      (caseAIntegrand_stronglyMeasurableAtFilter hn hγ hαs_pos hgt)
      (caseAIntegrand_continuousAt hγ hαs_pos hgt)).comp τ (hdiff τ hτ).hasDerivAt
    have hval := caseAIntegrand_mul_deriv_eq hn hγ hlam ha hgt (hE τ hτ)
    rw [abs_of_pos (hpos' τ hτ)] at hval; rwa [hval] at hcomp
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (fun s ↦ Ψ (α s) - Real.sqrt a * s)
    (fun _ ↦ 0) hlt (hΨ_cont.sub (continuousOn_const.mul continuousOn_id))
    (fun τ hτ ↦ by simpa using (hΨ_deriv τ hτ).fun_sub ((hasDerivAt_id' τ).const_mul (Real.sqrt a)))
  have heq := (div_eq_zero_iff.mp hc.symm).resolve_right (sub_pos.mpr hlt).ne'
  have hΨ1 : Ψ (α t₁) = 0 := intervalIntegral.integral_same; linarith

/-- Quadrature formula on the expanding branch ($\dot{\alpha}(0) \ge 0$,
lines 1359–1363): $\int_1^{\alpha(t)} \mathrm{caseAIntegrand}\,d\xi = \sqrt{a}\,t$. -/
theorem caseA_alpha_formula_pos_branch {n : ℕ} (hn : 1 ≤ n) {γ lam a t : ℝ}
    {α : ℝ → ℝ} (hγ : 1 < γ) (hlam : 0 < lam) (ha : aZero n γ lam ≤ a)
    (ht : 0 ≤ t) (hα0 : α 0 = 1) (hcont : ContinuousOn α (Icc 0 t))
    (hpos_α : ∀ τ ∈ Icc 0 t, 0 < α τ) (hdiff : ∀ τ ∈ Ioo 0 t, DifferentiableAt ℝ α τ)
    (hpos' : ∀ τ ∈ Ioo 0 t, 0 < deriv α τ)
    (hE : ∀ τ ∈ Icc 0 t, affineEnergy n γ lam (α τ) (deriv α τ) = a) :
    ∫ ξ in (1 : ℝ)..α t, caseAIntegrand n γ (alphaStar n γ lam a) ξ = Real.sqrt a * t := by
  simpa [hα0] using caseA_quadrature_interval_pos hn hγ hlam ha ht hcont
    (fun τ hτ ↦ (caseA_pointwise_bounds hn hγ hlam ha (hpos_α τ hτ) (hE τ hτ)).1)
    hdiff hpos' (fun τ hτ ↦ hE τ ⟨hτ.1.le, hτ.2.le⟩)

/-- Quadrature formula on the pre-stagnation converging branch
($\dot{\alpha}(0) < 0$, $0 \le t \le t_*$, lines 1368–1372):
$\int_1^{\alpha(t)} \mathrm{caseAIntegrand}\,d\xi = -\sqrt{a}\,t$. -/
theorem caseA_alpha_formula_neg_branch {n : ℕ} (hn : 1 ≤ n) {γ lam a t : ℝ}
    {α : ℝ → ℝ} (hγ : 1 < γ) (hlam : 0 < lam) (ha : aZero n γ lam ≤ a)
    (ht : 0 ≤ t) (hα0 : α 0 = 1) (hcont : ContinuousOn α (Icc 0 t))
    (hpos_α : ∀ τ ∈ Icc 0 t, 0 < α τ) (hdiff : ∀ τ ∈ Ioo 0 t, DifferentiableAt ℝ α τ)
    (hneg' : ∀ τ ∈ Ioo 0 t, deriv α τ < 0)
    (hE : ∀ τ ∈ Icc 0 t, affineEnergy n γ lam (α τ) (deriv α τ) = a) :
    ∫ ξ in (1 : ℝ)..α t, caseAIntegrand n γ (alphaStar n γ lam a) ξ = -Real.sqrt a * t := by
  have hβ_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt (fun x ↦ α (t - x)) (-deriv α (t - s)) s :=
    fun s hs ↦ ((hdiff (t - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).hasDerivAt.comp s
      ((hasDerivAt_const s t).fun_sub (hasDerivAt_id' s))).congr_deriv (by ring)
  have hq := caseA_quadrature_interval_pos (α := fun s ↦ α (t - s)) hn hγ hlam ha ht
    (hcont.comp (continuousOn_const.sub continuousOn_id) fun s hs ↦
      ⟨by linarith [hs.2], by linarith [hs.1]⟩)
    (fun s hs ↦ (caseA_pointwise_bounds hn hγ hlam ha
      (hpos_α (t - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩)
      (hE (t - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩)).1)
    (fun s hs ↦ (hβ_deriv s hs).differentiableAt)
    (fun s hs ↦ by rw [(hβ_deriv s hs).deriv]
                   exact neg_pos.mpr (hneg' (t - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩))
    (fun s hs ↦ by rw [(hβ_deriv s hs).deriv, affineEnergy_def, neg_sq, ← affineEnergy_def]
                   exact hE (t - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩)
  simp only [sub_zero, sub_self, hα0] at hq; rw [intervalIntegral.integral_symm] at hq; linarith

/-- **Erratum 3a counterexample** (`arXiv:2604.22073v1`, Subsection 9.1, lines 1371–1372):
the text states that when $\dot{\alpha}(0) < 0$ with stagnation time $t_*$ ($\alpha(t_*) =
\alpha_*$), *"the `$+$' sign in (9.9) should be used for $t > t_*$"*, i.e.,
$\int_1^{\alpha(t)} \mathrm{caseAIntegrand}\,d\xi = +\sqrt{a}\,t$ for $t > t_*$.
Taking $n = 3$, $\gamma = 5/3$, $\lambda = 1 > 0$, $b = -1 < 0$, $a = 2 > a_0 = 1$, the exact
solution $\alpha(t) = \sqrt{2 t^2 - 2 t + 1}$ (`alphaQuad 2 (-1)`) satisfies `IsAffineScaleODE`,
$\alpha(0) = 1$, $\dot{\alpha}(0) = -1 < 0$, and stagnates at $t_* = 1/2$ with
$\alpha(1/2) = \alpha_* = 1/\sqrt{2}$. At $t = 1 > t_*$, $\alpha(1) = 1$, so the left-hand side of
`\label{alpha_formula}` vanishes whereas $+\sqrt{a}\,t = \sqrt{2} \ne 0$. -/
theorem erratum_caseA_post_stagnation_sign_counterexample :
    let α : ℝ → ℝ := alphaQuad 2 (-1)
    let tStar : ℝ := 1 / 2
    α 0 = 1 ∧ deriv α 0 = -1 ∧
      (∀ t : ℝ, 0 < α t ∧ IsAffineScaleODE 3 (5 / 3 : ℝ) 1 α t ∧
        affineEnergy 3 (5 / 3 : ℝ) 1 (α t) (deriv α t) = 2) ∧
      0 < tStar ∧ α tStar = alphaStar 3 (5 / 3 : ℝ) 1 2 ∧ deriv α tStar = 0 ∧ tStar < 1 ∧
      ∫ ξ in (1 : ℝ)..α 1, caseAIntegrand 3 (5 / 3 : ℝ) (alphaStar 3 (5 / 3 : ℝ) 1 2) ξ ≠
        Real.sqrt 2 * (1 : ℝ) := by
  intro α tStar
  have hβ : ((3 : ℕ) : ℝ) * ((5 / 3 : ℝ) - 1) = 2 := by norm_num
  have hq : ∀ t : ℝ, 0 < 2 * t ^ 2 + 2 * (-1 : ℝ) * t + 1 := fun t ↦ by
    rw [show 2 * t ^ 2 + 2 * (-1 : ℝ) * t + 1 = (2 * t - 1) ^ 2 / 2 + 1 / 2 by ring]; positivity
  refine ⟨alphaQuad_zero 2 (-1), deriv_alphaQuad_zero 2 (-1), fun t ↦ ?_, by norm_num, ?_, ?_,
    by norm_num, ?_⟩
  · have hqt := hq t
    have hpos : 0 < α t := by rw [show α t = Real.sqrt _ from alphaQuad_def 2 (-1) t]; positivity
    have hode := alphaQuad_isAffineScaleODE (n := 3) (γ := 5 / 3) (a := 2) (b := -1) (t := t) hβ hqt
    rw [show (2 : ℝ) - (-1 : ℝ) ^ 2 = 1 by norm_num] at hode
    refine ⟨hpos, hode, ?_⟩
    rw [affineEnergy_def]; change (deriv (alphaQuad 2 (-1)) t) ^ 2 + 2 * 1 /
      ((3 : ℕ) * ((5 / 3 : ℝ) - 1)) * (alphaQuad 2 (-1) t) ^ (-((3 : ℕ) : ℝ) * (5 / 3 - 1)) = 2
    rw [(hasDerivAt_alphaQuad hqt).deriv,
      show -(3 : ℕ) * ((5 / 3 : ℝ) - 1) = -((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg hpos.le, Real.rpow_natCast]
    have hsq : (alphaQuad 2 (-1) t) ^ 2 = 2 * t ^ 2 + 2 * (-1 : ℝ) * t + 1 := by
      rw [alphaQuad_def]; exact Real.sq_sqrt hqt.le
    have hpos' : 0 < alphaQuad 2 (-1) t := hpos
    dsimp only [α]; field_simp [hpos'.ne']; rw [hsq]; ring
  · rw [show α tStar = Real.sqrt (1 / 2) by simp only [α, tStar, alphaQuad_def]; ring_nf,
      alphaStar_def, hβ, Real.sqrt_eq_rpow]; norm_num
  · change deriv (alphaQuad 2 (-1)) tStar = 0; rw [(hasDerivAt_alphaQuad (hq tStar)).deriv]
    simp [tStar]
  · rw [show α 1 = 1 by simp only [α, alphaQuad_def]; norm_num, intervalIntegral.integral_same,
      mul_one]; exact (Real.sqrt_pos.mpr (by norm_num)).ne

/-- **Repaired post-stagnation quadrature formula** (Subsection 9.1, lines 1370–1376):
for a solution with $\alpha(0) = 1$, $\dot{\alpha} < 0$ on $(0, t_*)$, stagnation
$\alpha(t_*) = \alpha_*$ at $t_* \ge 0$, and $\dot{\alpha} > 0$ on $(t_*, t)$, integrating from the
turning point $t_*$ yields
$\int_{\alpha_*}^{\alpha(t)} \mathrm{caseAIntegrand}\,d\xi = \sqrt{a}\,(t - t_*)$ and
$\int_1^{\alpha(t)} \mathrm{caseAIntegrand}\,d\xi = \sqrt{a}\,(t - 2 t_*)$. -/
theorem caseA_post_stagnation_formula_repaired {n : ℕ} (hn : 1 ≤ n) {γ lam a tStar t : ℝ}
    {α : ℝ → ℝ} (hγ : 1 < γ) (hlam : 0 < lam) (ha : aZero n γ lam ≤ a)
    (htStar : 0 ≤ tStar) (ht : tStar ≤ t)
    (hα0 : α 0 = 1) (hαStar : α tStar = alphaStar n γ lam a)
    (hcont : ContinuousOn α (Icc 0 t))
    (hpos_α : ∀ τ ∈ Icc 0 t, 0 < α τ)
    (hdiff_pre : ∀ τ ∈ Ioo 0 tStar, DifferentiableAt ℝ α τ)
    (hneg_pre : ∀ τ ∈ Ioo 0 tStar, deriv α τ < 0)
    (hdiff_post : ∀ τ ∈ Ioo tStar t, DifferentiableAt ℝ α τ)
    (hpos_post : ∀ τ ∈ Ioo tStar t, 0 < deriv α τ)
    (hE : ∀ τ ∈ Icc 0 t, affineEnergy n γ lam (α τ) (deriv α τ) = a) :
    ∫ ξ in alphaStar n γ lam a..α t, caseAIntegrand n γ (alphaStar n γ lam a) ξ =
        Real.sqrt a * (t - tStar) ∧
      ∫ ξ in (1 : ℝ)..α t, caseAIntegrand n γ (alphaStar n γ lam a) ξ =
        Real.sqrt a * (t - 2 * tStar) := by
  have ha_pos : 0 < a := lt_of_lt_of_le (by rw [aZero_def]; positivity) ha
  set αs : ℝ := alphaStar n γ lam a
  have hαs_pos : 0 < αs := alphaStar_pos hn hγ hlam.ne' ha_pos.ne'
  have hge_all : ∀ τ ∈ Icc 0 t, αs ≤ α τ := fun τ hτ ↦
    (caseA_pointwise_bounds hn hγ hlam ha (hpos_α τ hτ) (hE τ hτ)).1
  have hpost : ∫ ξ in αs..α t, caseAIntegrand n γ αs ξ = Real.sqrt a * (t - tStar) := by
    have h1 := caseA_quadrature_interval_pos hn hγ hlam ha ht
      (hcont.mono (Icc_subset_Icc_left htStar))
      (fun τ hτ ↦ hge_all τ ⟨le_trans htStar hτ.1, hτ.2⟩) hdiff_post hpos_post
      (fun τ hτ ↦ hE τ ⟨le_trans htStar hτ.1.le, hτ.2.le⟩)
    rwa [hαStar] at h1
  have hpre : ∫ ξ in (1 : ℝ)..αs, caseAIntegrand n γ αs ξ = -Real.sqrt a * tStar := by
    have h1 := caseA_alpha_formula_neg_branch hn hγ hlam ha htStar hα0
      (hcont.mono (Icc_subset_Icc_right ht)) (fun τ hτ ↦ hpos_α τ ⟨hτ.1, le_trans hτ.2 ht⟩)
      hdiff_pre hneg_pre (fun τ hτ ↦ hE τ ⟨hτ.1, le_trans hτ.2 ht⟩)
    rwa [hαStar] at h1
  refine ⟨hpost, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals (caseAIntegrand_intervalIntegrable hn hγ
    hαs_pos (alphaStar_le_one_of_pos hn hγ hlam ha).1 le_rfl) (caseAIntegrand_intervalIntegrable hn
    hγ hαs_pos le_rfl (hge_all t ⟨le_trans htStar ht, le_rfl⟩)), hpre, hpost]; ring

/-! #### Explicit global $C^2$ solution construction via inverting the scaled quadrature -/

private theorem one_le_caseAIntegrand {n : ℕ} (hn : 1 ≤ n) {γ αStar ξ : ℝ}
    (hγ : 1 < γ) (hα : 0 < αStar) (hξ : αStar < ξ) : 1 ≤ caseAIntegrand n γ αStar ξ := by
  have hβ_pos : 0 < (n : ℝ) * (γ - 1) := mul_pos (Nat.cast_pos.mpr (by omega)) (by linarith)
  have hξ_pos : 0 < ξ := lt_trans hα hξ
  rw [caseAIntegrand_def,
    one_le_div (Real.sqrt_pos.mpr (sub_pos.mpr (Real.rpow_lt_rpow hα.le hξ hβ_pos))),
    ← show Real.sqrt (ξ ^ ((n : ℝ) * (γ - 1))) = ξ ^ ((n : ℝ) * (γ - 1) / 2) by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hξ_pos.le]; congr 1; ring]
  exact Real.sqrt_le_sqrt (by linarith [Real.rpow_nonneg hα.le ((n : ℝ) * (γ - 1))])

private theorem caseAIntegrand_antitone_on {n : ℕ} (hn : 1 ≤ n) {γ αStar ξ y : ℝ}
    (hγ : 1 < γ) (hα : 0 < αStar) (hξ : αStar < ξ) (hξy : ξ ≤ y) :
    caseAIntegrand n γ αStar y ≤ caseAIntegrand n γ αStar ξ := by
  set β : ℝ := (n : ℝ) * (γ - 1)
  have hβ_pos : 0 < β := mul_pos (Nat.cast_pos.mpr (by omega)) (by linarith)
  have hξ_pos : 0 < ξ := lt_trans hα hξ; have hy_pos : 0 < y := lt_of_lt_of_le hξ_pos hξy
  have hrw : ∀ x > αStar, caseAIntegrand n γ αStar x = (Real.sqrt (1 - (αStar / x) ^ β))⁻¹ :=
    fun x hx ↦ by
      have hx_pos : 0 < x := lt_trans hα hx
      have hxβ_pos : 0 < x ^ β := Real.rpow_pos_of_pos hx_pos β
      have h1_pos : 0 < 1 - (αStar / x) ^ β := by
        have := Real.rpow_lt_rpow (div_nonneg hα.le hx_pos.le) ((div_lt_one hx_pos).mpr hx) hβ_pos
        linarith [Real.one_rpow β]
      rw [caseAIntegrand_def]; change x ^ (β / 2) / Real.sqrt (x ^ β - αStar ^ β) = _
      rw [show x ^ β - αStar ^ β = x ^ β * (1 - (αStar / x) ^ β) by
            rw [Real.div_rpow hα.le hx_pos.le]; field_simp [hxβ_pos.ne'],
          Real.sqrt_mul hxβ_pos.le, show Real.sqrt (x ^ β) = x ^ (β / 2) by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx_pos.le]; congr 1; ring]
      field_simp [(Real.rpow_pos_of_pos hx_pos (β / 2)).ne', (Real.sqrt_pos.mpr h1_pos).ne']
  rw [hrw y (lt_of_lt_of_le hξ hξy), hrw ξ hξ]
  have hpow_le := Real.rpow_le_rpow (div_nonneg hα.le hy_pos.le)
    (div_le_div_of_nonneg_left hα.le hξ_pos hξy) hβ_pos.le
  have h1_ξ_pos : 0 < 1 - (αStar / ξ) ^ β := by
    have := Real.rpow_lt_rpow (div_nonneg hα.le hξ_pos.le) ((div_lt_one hξ_pos).mpr hξ) hβ_pos
    linarith [Real.one_rpow β]
  exact inv_anti₀ (Real.sqrt_pos.mpr h1_ξ_pos) (Real.sqrt_le_sqrt (by linarith))

private theorem const_mul_sub_le_integral_caseAIntegrand {n : ℕ} (hn : 1 ≤ n) {γ αStar y c : ℝ}
    (hγ : 1 < γ) (hα : 0 < αStar) (hy : αStar ≤ y)
    (hc : ∀ ξ ∈ Ioc αStar y, c ≤ caseAIntegrand n γ αStar ξ) :
    (y - αStar) * c ≤ ∫ ξ in αStar..y, caseAIntegrand n γ αStar ξ := by
  simpa [smul_eq_mul, max_eq_left (sub_nonneg.mpr hy), intervalIntegral.integral_of_le hy] using
    setIntegral_mono_ae_restrict intervalIntegrable_const.1 (caseA_remark_intgrbl hn hγ hα hy).1
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with ξ hξ; exact hc ξ hξ)

private theorem sub_le_integral_caseAIntegrand {n : ℕ} (hn : 1 ≤ n) {γ αStar y : ℝ}
    (hγ : 1 < γ) (hα : 0 < αStar) (hy : αStar ≤ y) :
    y - αStar ≤ ∫ ξ in αStar..y, caseAIntegrand n γ αStar ξ := by
  simpa using const_mul_sub_le_integral_caseAIntegrand hn hγ hα hy fun _ hξ ↦
    one_le_caseAIntegrand hn hγ hα hξ.1

private theorem mul_caseAIntegrand_le_integral {n : ℕ} (hn : 1 ≤ n) {γ αStar y : ℝ}
    (hγ : 1 < γ) (hα : 0 < αStar) (hy : αStar < y) :
    (y - αStar) * caseAIntegrand n γ αStar y ≤ ∫ ξ in αStar..y, caseAIntegrand n γ αStar ξ :=
  const_mul_sub_le_integral_caseAIntegrand hn hγ hα hy.le fun _ hξ ↦
    caseAIntegrand_antitone_on hn hγ hα hξ.1 hξ.2

private def caseAPhi (n : ℕ) (γ lam a y : ℝ) : ℝ :=
  (Real.sqrt a)⁻¹ * ∫ ξ in alphaStar n γ lam a..y, caseAIntegrand n γ (alphaStar n γ lam a) ξ

private theorem integral_sub_rpow_neg_half {αStar y : ℝ} (hy : αStar < y) :
    ∫ ξ in αStar..y, (ξ - αStar) ^ (-(1 / 2 : ℝ)) = 2 * Real.sqrt (y - αStar) := by
  have hsub : 0 < y - αStar := sub_pos.mpr hy
  rw [intervalIntegral.integral_comp_sub_right (fun x ↦ x ^ (-(1 / 2 : ℝ))) αStar, sub_self,
    integral_rpow (Or.inl (by norm_num)), Real.zero_rpow (by norm_num), sub_zero, Real.sqrt_eq_rpow]
  norm_num; ring

private theorem caseA_asymp_const_eq {n : ℕ} (hn : 1 ≤ n) {γ lam a : ℝ}
    (hγ : 1 < γ) (hlam : 0 < lam) (ha : 0 < a) :
    let αs : ℝ := alphaStar n γ lam a; let β : ℝ := (n : ℝ) * (γ - 1)
    a * (β * αs ^ (β - 1)) / αs ^ β = 2 * (lam * αs ^ (-β - 1)) := by
  intro αs β; have hβ_pos : 0 < β := mul_pos (Nat.cast_pos.mpr (by omega)) (by linarith)
  have hαs_pos : 0 < αs := alphaStar_pos hn hγ hlam.ne' ha.ne'
  have hstar := alphaStar_rpow_beta hn hγ hlam.ne' ha.ne'
  rw [abs_of_pos hlam, abs_of_pos ha] at hstar; change αs ^ β = 2 * lam / (β * a) at hstar
  have hp_ne : αs ^ β ≠ 0 := (Real.rpow_pos_of_pos hαs_pos β).ne'
  rw [show αs ^ (β - 1) = αs ^ β * αs⁻¹ by
        rw [sub_eq_add_neg, Real.rpow_add hαs_pos, Real.rpow_neg_one],
      show lam * αs ^ (-β - 1) = lam * (αs ^ β)⁻¹ * αs⁻¹ by
        rw [show -β - 1 = -β + (-1) by ring, Real.rpow_add hαs_pos,
          Real.rpow_neg hαs_pos.le, Real.rpow_neg_one]; ring]
  rw [hstar] at hp_ne ⊢; field_simp [hlam.ne', hβ_pos.ne', ha.ne', hαs_pos.ne', hp_ne]

private theorem caseAPhi_div_sqrt_tendsto {n : ℕ} (hn : 1 ≤ n) {γ lam a : ℝ}
    (hγ : 1 < γ) (hlam : 0 < lam) (ha : 0 < a) :
    let αs : ℝ := alphaStar n γ lam a; let β : ℝ := (n : ℝ) * (γ - 1)
    Tendsto (fun y ↦ caseAPhi n γ lam a y / Real.sqrt (y - αs))
      (𝓝[>] αs) (𝓝 (Real.sqrt (2 / (lam * αs ^ (-β - 1))))) := by
  intro αs β; set L : ℝ := lam * αs ^ (-β - 1)
  have hβ_pos : 0 < β := mul_pos (Nat.cast_pos.mpr (by omega)) (by linarith)
  have hαs_pos : 0 < αs := alphaStar_pos hn hγ hlam.ne' ha.ne'
  have hsqa_pos : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  let mMin : ℝ → ℝ := fun y ↦ min (αs ^ (β - 1)) (y ^ (β - 1))
  let mMax : ℝ → ℝ := fun y ↦ max (αs ^ (β - 1)) (y ^ (β - 1))
  let fLow : ℝ → ℝ := fun y ↦ 2 * αs ^ (β / 2) / (Real.sqrt a * Real.sqrt (β * mMax y))
  let fHigh : ℝ → ℝ := fun y ↦ 2 * y ^ (β / 2) / (Real.sqrt a * Real.sqrt (β * mMin y))
  have hlim_val : 2 * αs ^ (β / 2) / (Real.sqrt a * Real.sqrt (β * αs ^ (β - 1))) =
      Real.sqrt (2 / L) := by
    have hnn0 : 0 ≤ 2 * αs ^ (β / 2) / (Real.sqrt a * Real.sqrt (β * αs ^ (β - 1))) := by positivity
    rw [← Real.sqrt_sq hnn0]; congr 1
    have hpow2 : (αs ^ (β / 2)) ^ 2 = αs ^ β := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hαs_pos.le]; congr 1; ring
    have hden_sq : (Real.sqrt a * Real.sqrt (β * αs ^ (β - 1))) ^ 2 = a * (β * αs ^ (β - 1)) := by
      rw [mul_pow, Real.sq_sqrt ha.le, Real.sq_sqrt (by positivity)]
    have hL_pos : 0 < L := mul_pos hlam (Real.rpow_pos_of_pos hαs_pos _)
    rw [div_pow, mul_pow, hpow2, hden_sq, div_eq_div_iff (by positivity) hL_pos.ne']
    have h2L := caseA_asymp_const_eq hn hγ hlam ha
    dsimp only at h2L; rw [div_eq_iff (Real.rpow_pos_of_pos hαs_pos β).ne'] at h2L
    change 2 ^ 2 * αs ^ β * L = 2 * (a * (β * αs ^ (β - 1))); dsimp only [L]; linarith
  have hcont_pow1 : ContinuousAt (fun y : ℝ ↦ y ^ (β - 1)) αs :=
    ContinuousAt.rpow_const continuousAt_id (Or.inl hαs_pos.ne')
  have hden0_ne : Real.sqrt a * Real.sqrt (β * αs ^ (β - 1)) ≠ 0 := mul_ne_zero hsqa_pos.ne'
    (Real.sqrt_pos.mpr (mul_pos hβ_pos (Real.rpow_pos_of_pos hαs_pos _))).ne'
  have hLow_lim : Tendsto fLow (𝓝[>] αs) (𝓝 (Real.sqrt (2 / L))) :=
    (by dsimp only [fLow, mMax]; rw [max_self, hlim_val] : fLow αs = Real.sqrt (2 / L)) ▸
      (continuousAt_const.div (continuousAt_const.mul (Real.continuous_sqrt.continuousAt.comp
        (continuousAt_const.mul (continuousAt_const.max hcont_pow1))))
        (by simp only [Pi.mul_apply, Function.comp_apply, max_self]; exact hden0_ne)
      ).tendsto.mono_left nhdsWithin_le_nhds
  have hHigh_lim : Tendsto fHigh (𝓝[>] αs) (𝓝 (Real.sqrt (2 / L))) :=
    (by dsimp only [fHigh, mMin]; rw [min_self, hlim_val] : fHigh αs = Real.sqrt (2 / L)) ▸
      ((continuousAt_const.mul (ContinuousAt.rpow_const continuousAt_id (Or.inl hαs_pos.ne'))).div
        (continuousAt_const.mul (Real.continuous_sqrt.continuousAt.comp
          (continuousAt_const.mul (continuousAt_const.min hcont_pow1))))
        (by simp only [Pi.mul_apply, Function.comp_apply, ← show alphaStar n γ lam a = αs from rfl,
              min_self]; exact hden0_ne)).tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hLow_lim hHigh_lim ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with y hy
    have hmMax_pos : 0 < mMax y := lt_max_of_lt_left (Real.rpow_pos_of_pos hαs_pos _)
    have hsqrt_pos : 0 < Real.sqrt (y - αs) := Real.sqrt_pos.mpr (sub_pos.mpr hy)
    set C1 : ℝ := αs ^ (β / 2) / Real.sqrt (β * mMax y)
    have hle_int : C1 * (2 * Real.sqrt (y - αs)) ≤ ∫ ξ in αs..y, caseAIntegrand n γ αs ξ := by
      rw [← integral_sub_rpow_neg_half hy, ← intervalIntegral.integral_const_mul,
        intervalIntegral.integral_of_le hy.le, intervalIntegral.integral_of_le hy.le]
      exact setIntegral_mono_ae_restrict ((intervalIntegrable_sub_rpow_neg_half αs y).const_mul _).1
        (caseA_remark_intgrbl hn hγ hαs_pos hy.le).1 (by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with ξ hξ
          exact (caseAIntegrand_pointwise_mvt_bounds hn hγ hαs_pos hξ.1 hξ.2).1)
    refine (le_of_eq (by simp only [fLow, C1]; field_simp [hsqrt_pos.ne', hsqa_pos.ne',
      (Real.sqrt_pos.mpr (mul_pos hβ_pos hmMax_pos)).ne'])).trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hle_int (inv_nonneg.mpr hsqa_pos.le)) hsqrt_pos.le)
  · filter_upwards [self_mem_nhdsWithin] with y hy
    have hmMin_pos : 0 < mMin y :=
      lt_min (Real.rpow_pos_of_pos hαs_pos _) (Real.rpow_pos_of_pos (lt_trans hαs_pos hy) _)
    have hsqrt_pos : 0 < Real.sqrt (y - αs) := Real.sqrt_pos.mpr (sub_pos.mpr hy)
    set C2 : ℝ := y ^ (β / 2) / Real.sqrt (β * mMin y)
    have hle_int : ∫ ξ in αs..y, caseAIntegrand n γ αs ξ ≤ C2 * (2 * Real.sqrt (y - αs)) := by
      rw [← integral_sub_rpow_neg_half hy, ← intervalIntegral.integral_const_mul,
        intervalIntegral.integral_of_le hy.le, intervalIntegral.integral_of_le hy.le]
      exact setIntegral_mono_ae_restrict (caseA_remark_intgrbl hn hγ hαs_pos hy.le).1
        ((intervalIntegrable_sub_rpow_neg_half αs y).const_mul _).1 (by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with ξ hξ
          exact (caseAIntegrand_pointwise_mvt_bounds hn hγ hαs_pos hξ.1 hξ.2).2)
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle_int
      (inv_nonneg.mpr hsqa_pos.le)) hsqrt_pos.le).trans (le_of_eq (by
        simp only [fHigh, C2]; field_simp [hsqrt_pos.ne', hsqa_pos.ne',
          (Real.sqrt_pos.mpr (mul_pos hβ_pos hmMin_pos)).ne']))

/-- Global $C^2$ existence, turning-point behavior, and asymptotic speed in Case (A)
(Subsection 9.1, lines 1357–1377): for every $n \ge 1$, $\gamma > 1$, $\lambda > 0$, and
$b \in \mathbb{R}$ ($a = b^2 + a_0 \ge a_0 > 0$), there exists a global $C^2$ solution $\alpha$ to
`IsAffineScaleODE` with $\alpha(0) = 1$, $\dot{\alpha}(0) = b$, energy $a$, $\alpha \ge \alpha_*$,
$\alpha \to +\infty$, and $\dot{\alpha} \to \sqrt{a}$ as $t \to +\infty$, with $\dot{\alpha} > 0$
on $(0, \infty)$ when $b \ge 0$ and a turning point $t_* > 0$ ($\alpha(t_*) = \alpha_*$) when
$b < 0$. -/
theorem caseA_exists_global_solution {n : ℕ} (hn : 1 ≤ n) {γ lam : ℝ}
    (hγ : 1 < γ) (hlam : 0 < lam) (b : ℝ) :
    let a : ℝ := b ^ 2 + aZero n γ lam
    ∃ α : ℝ → ℝ,
      α 0 = 1 ∧ deriv α 0 = b ∧ Differentiable ℝ α ∧ Differentiable ℝ (deriv α) ∧
      (∀ t : ℝ, alphaStar n γ lam a ≤ α t ∧ IsAffineScaleODE n γ lam α t ∧
        affineEnergy n γ lam (α t) (deriv α t) = a) ∧
      Tendsto α atTop atTop ∧ Tendsto (deriv α) atTop (𝓝 (Real.sqrt a)) ∧
      (0 ≤ b → ∀ t > 0, 1 < α t ∧ 0 < deriv α t) ∧
      (b < 0 → ∃ tStar > 0, α tStar = alphaStar n γ lam a ∧ deriv α tStar = 0 ∧
        (∀ t ∈ Ico 0 tStar, deriv α t < 0) ∧ (∀ t > tStar, 0 < deriv α t)) := by
  intro a; set β : ℝ := (n : ℝ) * (γ - 1)
  have hβ_pos : 0 < β := mul_pos (Nat.cast_pos.mpr (by omega)) (by linarith)
  have ha_ge : aZero n γ lam ≤ a := by simp only [a]; nlinarith [sq_nonneg b]
  have ha_pos : 0 < a := lt_of_lt_of_le (by rw [aZero_def]; positivity) ha_ge
  have hsqa_pos : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha_pos
  set αs : ℝ := alphaStar n γ lam a
  have hαs_pos : 0 < αs := alphaStar_pos hn hγ hlam.ne' ha_pos.ne'
  have hαs_le1 : αs ≤ 1 := (alphaStar_le_one_of_pos hn hγ hlam ha_ge).1
  set Φ : ℝ → ℝ := caseAPhi n γ lam a
  have hΦ_αs : Φ αs = 0 := by
    dsimp only [Φ, caseAPhi, αs]; rw [intervalIntegral.integral_same, mul_zero]
  have hΦ_cont : ContinuousOn Φ (Ici αs) := fun y hy ↦ by
    have hy1 : αs ≤ y + 1 := by linarith [mem_Ici.mp hy]
    have hp := intervalIntegral.continuousOn_primitive_interval'
      (caseA_remark_intgrbl hn hγ hαs_pos hy1) left_mem_uIcc
    rw [uIcc_of_le hy1, ← Ici_inter_Iic] at hp
    exact ((continuousOn_const.mul hp) y ⟨hy, mem_Iic.mpr (by linarith)⟩).mono_of_mem_nhdsWithin
      (inter_mem_nhdsWithin (Ici αs) (Iic_mem_nhds (by linarith : y < y + 1)))
  have hΦ_deriv : ∀ y > αs, HasDerivAt Φ ((Real.sqrt a)⁻¹ * caseAIntegrand n γ αs y) y :=
    fun y hy ↦ (intervalIntegral.integral_hasDerivAt_right
      (caseA_remark_intgrbl hn hγ hαs_pos hy.le)
      (caseAIntegrand_stronglyMeasurableAtFilter hn hγ hαs_pos hy)
      (caseAIntegrand_continuousAt hγ hαs_pos hy)).const_mul (Real.sqrt a)⁻¹
  have hΦ_strictMono : StrictMonoOn Φ (Ici αs) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici αs) hΦ_cont
      (fun y hy ↦ by rw [interior_Ici] at hy; exact (hΦ_deriv y hy).hasDerivWithinAt)
      (fun y hy ↦ by
        rw [interior_Ici] at hy; have h1 := one_le_caseAIntegrand hn hγ hαs_pos hy; positivity)
  have hΦ_atTop : Tendsto Φ atTop atTop := tendsto_atTop.mpr fun M ↦ by
    filter_upwards [eventually_ge_atTop (max αs (αs + Real.sqrt a * max M 0))] with y hy
    have h1 : max M 0 ≤ (Real.sqrt a)⁻¹ * (y - αs) := by
      have hm := mul_le_mul_of_nonneg_left (show Real.sqrt a * max M 0 ≤ y - αs by
        linarith [le_max_right αs (αs + Real.sqrt a * max M 0)]) (inv_nonneg.mpr hsqa_pos.le)
      rwa [inv_mul_cancel_left₀ hsqa_pos.ne'] at hm
    exact le_trans (le_max_left M 0) (le_trans h1 (mul_le_mul_of_nonneg_left
      (sub_le_integral_caseAIntegrand hn hγ hαs_pos (le_trans (le_max_left _ _) hy))
      (inv_nonneg.mpr hsqa_pos.le)))
  have hΦ_img : Φ '' Ici αs = Ici 0 := Subset.antisymm
    (by rintro _ ⟨y, hy, rfl⟩; rw [mem_Ici, ← hΦ_αs]
        exact hΦ_strictMono.monotoneOn self_mem_Ici hy hy)
    (by simpa [hΦ_αs] using isPreconnected_Ici.intermediate_value_Ici (a := αs) self_mem_Ici
          (l := atTop) (le_principal_iff.mpr (Ici_mem_atTop αs)) hΦ_cont hΦ_atTop)
  let e : Ici αs ≃o Ici (0 : ℝ) :=
    (hΦ_strictMono.orderIso Φ (Ici αs)).trans (Set.orderIsoOfEq _ _ hΦ_img)
  let gPos : ℝ → ℝ := fun u ↦ if hu : 0 ≤ u then (e.symm ⟨u, hu⟩ : ℝ) else αs
  let g : ℝ → ℝ := fun u ↦ gPos |u|
  have hΦ_gPos : ∀ u ≥ 0, Φ (gPos u) = u := fun u hu ↦ by
    simp only [gPos, hu, ↓reduceDIte]; exact congrArg Subtype.val (e.apply_symm_apply ⟨u, hu⟩)
  have hgPos_Φ : ∀ y ≥ αs, gPos (Φ y) = y := fun y hy ↦ by
    have h0 : 0 ≤ Φ y := by rw [← hΦ_αs]; exact hΦ_strictMono.monotoneOn self_mem_Ici hy hy
    simp only [gPos, h0, ↓reduceDIte]
    rw [show (⟨Φ y, h0⟩ : Ici (0 : ℝ)) = e ⟨y, hy⟩ from Subtype.ext rfl, e.symm_apply_apply]
  have hg_zero : g 0 = αs := by simpa [g, hΦ_αs] using hgPos_Φ αs le_rfl
  have hg_even : ∀ u : ℝ, g (-u) = g u := fun _ ↦ by simp [g]
  have hg_ge : ∀ u : ℝ, αs ≤ g u := fun u ↦ by
    simp only [g, gPos, abs_nonneg u, ↓reduceDIte]; exact (e.symm ⟨|u|, abs_nonneg u⟩).2
  have hg_gt : ∀ u : ℝ, u ≠ 0 → αs < g u := fun u hu ↦ lt_of_le_of_ne (hg_ge u) fun heq ↦ by
    have h1 : Φ (g u) = |u| := hΦ_gPos |u| (abs_nonneg u)
    rw [← heq, hΦ_αs] at h1; linarith [abs_pos.mpr hu]
  have hg_cont : Continuous g := by
    have hc : ContinuousOn gPos (Ici 0) := continuousOn_iff_continuous_domRestrict.mpr (by
      convert continuous_subtype_val.comp e.symm.continuous using 1
      ext ⟨u, hu⟩; simp [gPos, mem_Ici.mp hu])
    exact hc.comp_continuous continuous_abs fun u ↦ abs_nonneg u
  let vel : ℝ → ℝ := fun y ↦ Real.sqrt (a - 2 * lam / β * y ^ (-β))
  have hsub_eq : ∀ y > 0, a - 2 * lam / β * y ^ (-β) = a * (y ^ β - αs ^ β) / y ^ β :=
    fun y hy ↦ caseA_energy_sub_eq hn hγ hlam ha_pos hy
  have hvel_αs : vel αs = 0 := by simp [vel, hsub_eq αs hαs_pos]
  have hvel_pos : ∀ y > αs, 0 < vel y := fun y hy ↦ by
    have hdiff : 0 < y ^ β - αs ^ β := sub_pos.mpr (Real.rpow_lt_rpow hαs_pos.le hy hβ_pos)
    have hy_pos : 0 < y := lt_trans hαs_pos hy; simp only [vel, hsub_eq y hy_pos]; positivity
  have hΦ'_inv : ∀ y > αs, ((Real.sqrt a)⁻¹ * caseAIntegrand n γ αs y)⁻¹ = vel y := fun y hy ↦ by
    have hy_pos : 0 < y := lt_trans hαs_pos hy
    have hd : 0 < y ^ β - αs ^ β := sub_pos.mpr (Real.rpow_lt_rpow hαs_pos.le hy hβ_pos)
    simp only [vel, caseAIntegrand_def]
    rw [hsub_eq y hy_pos, Real.sqrt_div (mul_nonneg ha_pos.le hd.le), Real.sqrt_mul ha_pos.le,
      show Real.sqrt (y ^ β) = y ^ (β / 2) by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hy_pos.le]; congr 1; ring]
    change ((Real.sqrt a)⁻¹ * (y ^ (β / 2) / Real.sqrt (y ^ β - αs ^ β)))⁻¹ = _
    field_simp [hsqa_pos.ne', (Real.rpow_pos_of_pos hy_pos (β / 2)).ne', (Real.sqrt_pos.mpr hd).ne']
  have hg_hasDeriv_pos : ∀ u > 0, HasDerivAt g (vel (g u)) u := fun u hu ↦ by
    have hgt : αs < g u := hg_gt u hu.ne'
    have hf_ne : (Real.sqrt a)⁻¹ * caseAIntegrand n γ αs (g u) ≠ 0 :=
      (mul_pos (inv_pos.mpr hsqa_pos)
        (lt_of_lt_of_le zero_lt_one (one_le_caseAIntegrand hn hγ hαs_pos hgt))).ne'
    exact (hΦ'_inv (g u) hgt) ▸ HasDerivAt.of_local_left_inverse hg_cont.continuousAt
      (hΦ_deriv (g u) hgt) hf_ne (by
        filter_upwards [Ioi_mem_nhds hu] with v hv
        simpa [g, abs_of_pos hv] using hΦ_gPos v hv.le)
  have hg_hasDeriv_neg : ∀ u < 0, HasDerivAt g (-vel (g u)) u := fun u hu ↦ by
    have hcomp := (hg_hasDeriv_pos (-u) (neg_pos.mpr hu)).comp u (hasDerivAt_id' u).fun_neg
    rw [show g ∘ Neg.neg = g from funext hg_even, hg_even u] at hcomp; simpa using hcomp
  have hg_hasDeriv_zero : HasDerivAt g 0 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhds]; intro ε hε
    have hv_cont : ContinuousOn vel (Ici αs) := Real.continuous_sqrt.comp_continuousOn
      (continuousOn_const.sub (continuousOn_const.mul (continuousOn_id.rpow_const fun y hy ↦
        Or.inl (lt_of_lt_of_le hαs_pos hy).ne')))
    have hvel_cont : Tendsto (fun u ↦ vel (g u)) (𝓝 0) (𝓝 0) := by
      have h1 : Tendsto (fun u ↦ vel (g u)) (𝓝 0) (𝓝 (vel (g 0))) :=
        (hv_cont (g 0) (hg_ge 0)).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within g
            hg_cont.continuousAt.tendsto (Eventually.of_forall hg_ge))
      rwa [hg_zero, hvel_αs] at h1
    filter_upwards [(hvel_cont.eventually (Metric.ball_mem_nhds 0 hε)).filter_mono
      nhdsWithin_le_nhds, self_mem_nhdsWithin] with u hu hne
    have hu_ne : u ≠ 0 := mem_compl_singleton_iff.mp hne; have hgt : αs < g u := hg_gt u hu_ne
    have hc_pos : 0 < (Real.sqrt a)⁻¹ * caseAIntegrand n γ αs (g u) :=
      mul_pos (inv_pos.mpr hsqa_pos)
        (lt_of_lt_of_le zero_lt_one (one_le_caseAIntegrand hn hγ hαs_pos hgt))
    have hmul := mul_le_mul_of_nonneg_left
      (mul_caseAIntegrand_le_integral hn hγ hαs_pos hgt) (inv_nonneg.mpr hsqa_pos.le)
    change (Real.sqrt a)⁻¹ * ((g u - αs) * caseAIntegrand n γ αs (g u)) ≤ Φ (g u) at hmul
    rw [show Φ (g u) = |u| by simpa [g] using hΦ_gPos |u| (abs_nonneg u)] at hmul
    have hineq : (g u - αs) / |u| ≤ vel (g u) := by
      rw [div_le_iff₀ (abs_pos.mpr hu_ne), ← hΦ'_inv (g u) hgt,
        ← inv_mul_cancel_left₀ hc_pos.ne' (g u - αs), mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hc_pos.le)
    simp only [zero_add, hg_zero, smul_eq_mul, Real.dist_eq, sub_zero, inv_mul_eq_div, abs_div,
      abs_of_pos (sub_pos.mpr hgt)]
    have hu' : |vel (g u)| < ε := by simpa [Real.dist_eq] using hu
    rw [abs_of_pos (hvel_pos (g u) hgt)] at hu'; exact lt_of_le_of_lt hineq hu'
  let g1 : ℝ → ℝ := fun u ↦ if 0 ≤ u then vel (g u) else -vel (g u)
  have hg_hasDeriv : ∀ u : ℝ, HasDerivAt g (g1 u) u := fun u ↦ by
    rcases lt_trichotomy u 0 with hlt | rfl | hgt
    · simp only [g1, not_le.mpr hlt, ↓reduceIte]; exact hg_hasDeriv_neg u hlt
    · simp only [g1, le_refl, ↓reduceIte, hg_zero, hvel_αs]; exact hg_hasDeriv_zero
    · simp only [g1, hgt.le, ↓reduceIte]; exact hg_hasDeriv_pos u hgt
  have hderiv_g_eq : deriv g = g1 := funext fun u ↦ (hg_hasDeriv u).deriv
  set L : ℝ := lam * αs ^ (-β - 1)
  have hrad_nonneg : ∀ y ≥ αs, 0 ≤ a - 2 * lam / β * y ^ (-β) := fun y hy ↦ by
    have hy_pos : 0 < y := lt_of_lt_of_le hαs_pos hy
    have hdy : 0 ≤ y ^ β - αs ^ β := sub_nonneg.mpr (Real.rpow_le_rpow hαs_pos.le hy hβ_pos.le)
    rw [hsub_eq y hy_pos]
    exact div_nonneg (mul_nonneg ha_pos.le hdy) (Real.rpow_nonneg hy_pos.le β)
  have hg'_hasDeriv_pos : ∀ u > 0, HasDerivAt (deriv g) (lam * (g u) ^ (-β - 1)) u := fun u hu ↦ by
    rw [hderiv_g_eq]; have hgt : αs < g u := hg_gt u hu.ne'
    have hgy_pos : 0 < g u := lt_trans hαs_pos hgt
    have hv_pos : 0 < vel (g u) := hvel_pos (g u) hgt
    have hrad_pos : 0 < a - 2 * lam / β * (g u) ^ (-β) := by
      have : 0 < (vel (g u)) ^ 2 := sq_pos_of_pos hv_pos
      rwa [Real.sq_sqrt (hrad_nonneg (g u) hgt.le)] at this
    have hvel_deriv : HasDerivAt vel (lam * (g u) ^ (-β - 1) / vel (g u)) (g u) := by
      have hp := (hasDerivAt_id' (g u)).rpow_const (p := -β) (Or.inl hgy_pos.ne')
      convert ((hasDerivAt_const (g u) a).fun_sub (hp.const_mul (2 * lam / β))).sqrt
        hrad_pos.ne' using 1; dsimp only [vel]; field_simp [hβ_pos.ne', hv_pos.ne']; ring
    have hcomp := hvel_deriv.comp u (hg_hasDeriv_pos u hu)
    rw [div_mul_cancel₀ _ hv_pos.ne'] at hcomp
    exact hcomp.congr_of_eventuallyEq
      (by filter_upwards [Ioi_mem_nhds hu] with v hv; simp [g1, hv.le])
  have hg'_hasDeriv_neg : ∀ u < 0, HasDerivAt (deriv g) (lam * (g u) ^ (-β - 1)) u := fun u hu ↦ by
    rw [hderiv_g_eq]; have hd := hg'_hasDeriv_pos (-u) (neg_pos.mpr hu); rw [hderiv_g_eq] at hd
    have hcomp' : HasDerivAt (fun v ↦ -g1 (-v)) (lam * (g u) ^ (-β - 1)) u :=
      ((hd.comp u (hasDerivAt_id' u).fun_neg).fun_neg).congr_deriv (by rw [hg_even u]; ring)
    exact hcomp'.congr_of_eventuallyEq (by
      filter_upwards [Iio_mem_nhds hu] with v hv
      have hv0 : v < 0 := mem_Iio.mp hv
      simp [g1, not_le.mpr hv0, (by linarith : 0 ≤ -v), hg_even v])
  have hg'_hasDeriv_zero : HasDerivAt (deriv g) L 0 := by
    rw [hderiv_g_eq, hasDerivAt_iff_tendsto_slope_zero]
    have hL_pos : 0 < L := mul_pos hlam (Real.rpow_pos_of_pos hαs_pos _)
    have hvel_div_sqrt : Tendsto (fun y ↦ vel y / Real.sqrt (y - αs))
        (𝓝[>] αs) (𝓝 (Real.sqrt (2 * L))) := by
      have hd : HasDerivAt (fun y : ℝ ↦ y ^ β) (β * αs ^ (β - 1)) αs := by
        simpa [mul_comm] using (hasDerivAt_id αs).rpow_const (Or.inl hαs_pos.ne')
      have hslope_lim : Tendsto (fun y ↦ (y ^ β - αs ^ β) / (y - αs))
          (𝓝[>] αs) (𝓝 (β * αs ^ (β - 1))) := ((hasDerivAt_iff_tendsto_slope.mp hd).mono_left
        (nhdsWithin_mono αs fun y (hy : y ∈ Ioi αs) ↦ hy.ne')).congr fun y ↦ slope_def_field _ _ _
      have hquot_lim : Tendsto (fun x ↦ a * ((x ^ β - αs ^ β) / (x - αs)) / x ^ β)
          (𝓝[>] αs) (𝓝 (a * (β * αs ^ (β - 1)) / αs ^ β)) :=
        ((tendsto_const_nhds (x := a)).mul hslope_lim).div
          ((ContinuousAt.rpow_const continuousAt_id (Or.inl hαs_pos.ne')).tendsto.mono_left
            nhdsWithin_le_nhds) (Real.rpow_pos_of_pos hαs_pos β).ne'
      have hc_eq : a * (β * αs ^ (β - 1)) / αs ^ β = 2 * L := caseA_asymp_const_eq hn hγ hlam ha_pos
      rw [hc_eq] at hquot_lim
      refine (Real.continuous_sqrt.continuousAt.tendsto.comp hquot_lim).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      have hy_pos : 0 < y := lt_trans hαs_pos hy; dsimp only [Function.comp_def, vel]
      rw [← Real.sqrt_div (hrad_nonneg y hy.le), hsub_eq y hy_pos]
      congr 1; field_simp [(sub_pos.mpr hy).ne', (Real.rpow_pos_of_pos hy_pos β).ne']
    have hratio_y : Tendsto (fun y ↦ vel y / Φ y) (𝓝[>] αs) (𝓝 L) := by
      have hq := hvel_div_sqrt.div (caseAPhi_div_sqrt_tendsto hn hγ hlam ha_pos)
        (Real.sqrt_pos.mpr (div_pos two_pos hL_pos)).ne'
      rw [show Real.sqrt (2 * L) / Real.sqrt (2 / L) = L by
        rw [← Real.sqrt_div (by positivity),
          show 2 * L / (2 / L) = L ^ 2 by field_simp [hL_pos.ne'], Real.sqrt_sq hL_pos.le]] at hq
      refine hq.congr' (by
        filter_upwards [self_mem_nhdsWithin] with y hy
        have hsub_ne : Real.sqrt (y - αs) ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr hy)).ne'
        change (vel y / Real.sqrt (y - αs)) / (Φ y / Real.sqrt (y - αs)) = vel y / Φ y
        field_simp [hsub_ne])
    refine (hratio_y.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within g
      (by rw [← hg_zero]; exact hg_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (by filter_upwards [self_mem_nhdsWithin] with u hu
          exact hg_gt u (mem_compl_singleton_iff.mp hu)))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu_ne : u ≠ 0 := mem_compl_singleton_iff.mp hu
    simp only [Function.comp_def, zero_add, g1, le_refl, ↓reduceIte, hg_zero, hvel_αs, sub_zero,
      smul_eq_mul, show Φ (g u) = |u| by simpa [g] using hΦ_gPos |u| (abs_nonneg u)]
    rcases lt_or_gt_of_ne hu_ne with hlt | hgt
    · simp only [not_le.mpr hlt, ↓reduceIte, abs_of_neg hlt]; field_simp [hu_ne]
    · simp only [hgt.le, ↓reduceIte, abs_of_pos hgt, inv_mul_eq_div]
  have hg'_hasDeriv : ∀ u : ℝ, HasDerivAt (deriv g) (lam * (g u) ^ (-β - 1)) u := fun u ↦ by
    rcases lt_trichotomy u 0 with hlt | rfl | hgt
    · exact hg'_hasDeriv_neg u hlt
    · simpa [hg_zero, L] using hg'_hasDeriv_zero
    · exact hg'_hasDeriv_pos u hgt
  have hg_energy : ∀ u : ℝ, affineEnergy n γ lam (g u) (deriv g u) = a := fun u ↦ by
    rw [hderiv_g_eq, affineEnergy_def]
    have hsq : (g1 u) ^ 2 = (vel (g u)) ^ 2 := by simp only [g1]; split_ifs <;> ring
    have hv2 : (vel (g u)) ^ 2 = a - 2 * lam / β * (g u) ^ (-β) :=
      Real.sq_sqrt (hrad_nonneg (g u) (hg_ge u))
    simpa [β, neg_mul] using (show (g1 u) ^ 2 + 2 * lam / β * (g u) ^ (-β) = a by linarith)
  have hg_atTop : Tendsto g atTop atTop := tendsto_atTop.mpr fun M ↦ by
    filter_upwards [eventually_ge_atTop (max 0 (Φ (max αs M)))] with u hu
    have hu0 : 0 ≤ u := le_trans (le_max_left _ _) hu
    refine le_trans (le_max_right αs M) (le_of_not_gt fun hlt ↦ ?_)
    have hΦ_lt := hΦ_strictMono (hg_ge u) (le_max_left αs M) hlt
    rw [show Φ (g u) = u by simpa [g, abs_of_nonneg hu0] using hΦ_gPos u hu0] at hΦ_lt
    exact not_lt_of_ge (le_trans (le_max_right _ _) hu) hΦ_lt
  have hg'_atTop : Tendsto (deriv g) atTop (𝓝 (Real.sqrt a)) := by
    have h1 : Tendsto (fun u ↦ a - 2 * lam / β * (g u) ^ (-β)) atTop (𝓝 a) := by
      simpa using tendsto_const_nhds.sub
        (((tendsto_rpow_neg_atTop hβ_pos).comp hg_atTop).const_mul (2 * lam / β))
    refine (Real.continuous_sqrt.continuousAt.tendsto.comp h1).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu; simp [hderiv_g_eq, g1, hu.le, vel]
  set u1 : ℝ := Φ 1
  have hu1_nonneg : 0 ≤ u1 := hΦ_αs ▸ hΦ_strictMono.monotoneOn self_mem_Ici hαs_le1 hαs_le1
  have hu1_pos_of_neg : b < 0 → 0 < u1 := fun hb_neg ↦ by
    have hlt_1 : αs < 1 := lt_of_le_of_ne hαs_le1 fun heq ↦ by
      have ha_eq := (alphaStar_le_one_of_pos hn hγ hlam ha_ge).2.mp heq
      exact hb_neg.ne (sq_eq_zero_iff.mp (by simp only [a] at ha_eq; linarith))
    exact hΦ_αs ▸ hΦ_strictMono self_mem_Ici hαs_le1 hlt_1
  have hg_u1 : g u1 = 1 := by simpa [g, abs_of_nonneg hu1_nonneg] using hgPos_Φ 1 hαs_le1
  have hvel_1 : vel 1 = |b| := by
    simp only [vel, Real.one_rpow, mul_one, show a - 2 * lam / β = b ^ 2 by simp [a, aZero_def, β],
      Real.sqrt_sq_eq_abs]
  set u0 : ℝ := if 0 ≤ b then u1 else -u1
  let α : ℝ → ℝ := fun t ↦ g (t + u0)
  have hα_deriv : ∀ t : ℝ, HasDerivAt α (deriv g (t + u0)) t := fun t ↦ by
    simpa [α, Function.comp_def, (hg_hasDeriv (t + u0)).deriv] using
      (hg_hasDeriv (t + u0)).comp t ((hasDerivAt_id' t).add_const u0)
  have hderiv_α_eq : deriv α = fun t ↦ deriv g (t + u0) := funext fun t ↦ (hα_deriv t).deriv
  have hα'_deriv : ∀ t : ℝ, HasDerivAt (deriv α) (lam * (α t) ^ (-β - 1)) t := fun t ↦ by
    rw [hderiv_α_eq]; simpa [α, Function.comp_def] using
      (hg'_hasDeriv (t + u0)).comp t ((hasDerivAt_id' t).add_const u0)
  refine ⟨α, by simp only [α, zero_add, u0]; split_ifs <;> simp [hg_even, hg_u1], ?_,
    fun t ↦ (hα_deriv t).differentiableAt, fun t ↦ (hα'_deriv t).differentiableAt,
    fun t ↦ ⟨hg_ge (t + u0), (by
      rw [isAffineScaleODE_iff, (hα'_deriv t).deriv]; congr 2; simp only [β]; ring),
      by rw [hderiv_α_eq]; exact hg_energy (t + u0)⟩,
    hg_atTop.comp (tendsto_atTop_add_const_right atTop u0 tendsto_id),
    by rw [hderiv_α_eq]; exact hg'_atTop.comp (tendsto_atTop_add_const_right atTop u0 tendsto_id),
    ?_, ?_⟩
  · rw [hderiv_α_eq]; dsimp only; rw [zero_add, hderiv_g_eq]; by_cases hb : 0 ≤ b
    · simp only [u0, hb, ↓reduceIte, g1, hu1_nonneg, hg_u1, hvel_1, abs_of_nonneg hb]
    · have hb_neg : b < 0 := lt_of_not_ge hb
      simp only [u0, hb, ↓reduceIte, g1, not_le.mpr (neg_neg_of_pos (hu1_pos_of_neg hb_neg)),
        hg_even, hg_u1, hvel_1, abs_of_neg hb_neg, neg_neg]
  · intro hb t ht; have hu0_eq : u0 = u1 := by simp only [u0, hb, ↓reduceIte]
    have hpos_tu : 0 < t + u0 := by linarith [hu1_nonneg]
    have hmono : StrictMonoOn α (Ici 0) := strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0)
      (hg_cont.comp (continuous_id.add continuous_const)).continuousOn
      (fun s hs ↦ by rw [interior_Ici] at hs; exact (hα_deriv s).hasDerivWithinAt)
      (fun s hs ↦ by
        rw [interior_Ici] at hs; rw [hderiv_g_eq]; have hps : 0 < s + u0 := by
          linarith [hu1_nonneg, mem_Ioi.mp hs]
        simp only [g1, hps.le, ↓reduceIte]; exact hvel_pos _ (hg_gt (s + u0) hps.ne'))
    refine ⟨by rw [← (by simp [α, hu0_eq, hg_u1] : α 0 = 1)]; exact hmono self_mem_Ici ht.le ht, ?_⟩
    rw [hderiv_α_eq, hderiv_g_eq]; dsimp only; simp only [g1, hpos_tu.le, ↓reduceIte]
    exact hvel_pos _ (hg_gt (t + u0) hpos_tu.ne')
  · intro hb_neg; have hu0_eq : u0 = -u1 := by simp only [u0, not_le.mpr hb_neg, ↓reduceIte]
    refine ⟨u1, hu1_pos_of_neg hb_neg, by simp [α, hu0_eq, hg_zero],
      by rw [hderiv_α_eq, hderiv_g_eq]; dsimp only; simp [hu0_eq, g1, hg_zero, hvel_αs],
      fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · have hneg_tu : t + u0 < 0 := by linarith [ht.2, hu0_eq]
      rw [hderiv_α_eq, hderiv_g_eq]; dsimp only; simp only [g1, not_le.mpr hneg_tu, ↓reduceIte]
      exact neg_lt_zero.mpr (hvel_pos _ (hg_gt (t + u0) hneg_tu.ne))
    · have hpos_tu : 0 < t + u0 := by linarith [ht, hu0_eq]
      rw [hderiv_α_eq, hderiv_g_eq]; dsimp only; simp only [g1, hpos_tu.le, ↓reduceIte]
      exact hvel_pos _ (hg_gt (t + u0) hpos_tu.ne')

end QuadratureAndExistence

/-! ### Cases (Aa) and (Ab): whole-space far-field blowup vs. vacuum interface -/

section CasesAaAndAb

/-- **Case (Aa)** (Subsection 9.1, lines 1386–1390): when $\lambda > 0$ and $\bar{p}'(s) < 0$ for
all $s > 0$, the density $\rho(t, r)$ is strictly positive for all $r > 0$, while at every time
$t$ with $\alpha(t) > 0$ and $\dot{\alpha}(t) \ne 0$, the Eulerian velocity
$u(t, r) = \frac{\dot{\alpha}(t)}{\alpha(t)} r$ is unbounded in the far field $r \to +\infty$. -/
theorem caseAa_unbounded_velocity_far_field {n : ℕ} {lam t : ℝ} {pBar α : ℝ → ℝ}
    (hlam : 0 < lam) (hpBar' : ∀ s > 0, deriv pBar s < 0)
    (hα_pos : 0 < α t) (hα'_ne : deriv α t ≠ 0) :
    (∀ r > 0, 0 < affineNonzeroRho n lam pBar α t r) ∧
      Tendsto (fun r : ℝ ↦ |affineNonzeroVel α t r|) atTop atTop := by
  refine ⟨fun r hr ↦ ?_, (Tendsto.const_mul_atTop (abs_pos.mpr (div_ne_zero hα'_ne hα_pos.ne'))
    tendsto_id).congr' (by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
      simp only [id_eq, affineNonzeroVel_def, abs_mul, abs_of_nonneg hr])⟩
  rw [affineNonzero_sign_condition hα_pos hr hlam.ne']
  exact mul_neg_of_pos_of_neg hlam (hpBar' (r / α t) (div_pos hr hα_pos))

/-- **Case (Ab)** (Subsection 9.1, lines 1391–1405): when the gas is initially supported in
$[0, s_0]$ ($s_0 > 0$) with $\bar{p}(s_0) = 0$ and $\lambda > 0$, the pressure vanishes along the
free boundary $r = \alpha(t) s_0$, and the free-boundary acceleration
$\frac{d^2}{dt^2}(\alpha(t) s_0) = \lambda\,\alpha(t)^{-n(\gamma - 1) - 1} s_0$ is strictly
positive and finite. -/
theorem caseAb_vacuum_interface {n : ℕ} {γ lam s₀ t : ℝ} {pBar α : ℝ → ℝ}
    (hlam : 0 < lam) (hs₀ : 0 < s₀) (hpBar_s₀ : pBar s₀ = 0)
    (hα_pos : 0 < α t)
    (hα_ev : ∀ᶠ τ in 𝓝 t, DifferentiableAt ℝ α τ)
    (hα'_diff : DifferentiableAt ℝ (deriv α) t)
    (hode : IsAffineScaleODE n γ lam α t) :
    affineNonzeroPressure n γ pBar α t (α t * s₀) = 0 ∧
      deriv (deriv (fun τ ↦ α τ * s₀)) t = lam * (α t) ^ (-(n : ℝ) * (γ - 1) - 1) * s₀ ∧
      0 < deriv (deriv (fun τ ↦ α τ * s₀)) t := by
  have hvel : (fun τ ↦ deriv (fun σ ↦ α σ * s₀) τ) =ᶠ[𝓝 t] (fun τ ↦ deriv α τ * s₀) :=
    hα_ev.mono fun τ hτ ↦ (hτ.hasDerivAt.mul_const s₀).deriv
  have hacc : deriv (deriv (fun τ ↦ α τ * s₀)) t =
      lam * (α t) ^ (-(n : ℝ) * (γ - 1) - 1) * s₀ := by
    rw [Filter.EventuallyEq.deriv_eq hvel, (hα'_diff.hasDerivAt.mul_const s₀).deriv,
      (isAffineScaleODE_iff _ _ _ _ _).mp hode]
  exact ⟨by rw [affineNonzeroPressure_def, mul_div_cancel_left₀ _ hα_pos.ne', hpBar_s₀, mul_zero],
    hacc, hacc ▸ mul_pos (mul_pos hlam (Real.rpow_pos_of_pos hα_pos _)) hs₀⟩

end CasesAaAndAb

/-! ### Example 9.1 and Remark 9.2 -/

section InstantBlowupExample

private theorem hasDerivAt_gaussian_pressure (p₀ s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ p₀ * Real.exp (-x ^ 2)) (-2 * p₀ * s * Real.exp (-s ^ 2)) s := by
  convert (((hasDerivAt_id' s).fun_pow 2).fun_neg.exp).const_mul p₀ using 1
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]; ring

/-- **Example 9.1** (`\label{instant_blowup}`, lines 1411–1420): with $\lambda > 0$, $p_0 > 0$,
$c_v > 0$, $\gamma > 1$, the Gaussian initial pressure $\bar{p}(s) = p_0 e^{-s^2}$ couples via
`\label{bar_p_bar_rho}` to the Gaussian initial density $\bar{\rho}(s) = \frac{2p_0}{\lambda}
e^{-s^2}$ with constant positive initial temperature $\bar{\theta}(s) = \frac{\lambda}{2 c_v
(\gamma - 1)} > 0$. Choosing the initially at-rest global solution ($\dot{\alpha}(0) = 0$,
$a = a_0$), the velocity vanishes identically at $t = 0$, the initial acceleration is unbounded as
$s \to +\infty$, and the Eulerian velocity $u(t, r)$ is unbounded as $r \to +\infty$ for every
$t > 0$. -/
theorem example_instant_blowup {n : ℕ} (hn : 1 ≤ n) {γ lam p₀ cv : ℝ}
    (hγ : 1 < γ) (hlam : 0 < lam) (hp₀ : 0 < p₀) (hcv : 0 < cv) :
    let pBar : ℝ → ℝ := fun s ↦ p₀ * Real.exp (-s ^ 2)
    let ρBar : ℝ → ℝ := fun s ↦ (2 * p₀ / lam) * Real.exp (-s ^ 2)
    (∀ s : ℝ, IsAffinePressureDensity lam pBar ρBar s) ∧
      (∀ s : ℝ, pBar s / (cv * (γ - 1) * ρBar s) = lam / (2 * cv * (γ - 1)) ∧
        0 < lam / (2 * cv * (γ - 1))) ∧
      ∃ α : ℝ → ℝ,
        α 0 = 1 ∧
        deriv α 0 = 0 ∧
        (∀ t : ℝ, IsAffineScaleODE n γ lam α t) ∧
        (∀ r : ℝ, affineNonzeroVel α 0 r = 0) ∧
        Tendsto (fun s : ℝ ↦ |deriv (fun t ↦ deriv (fun τ ↦ α τ * s) t) 0|) atTop atTop ∧
        ∀ t > 0, Tendsto (fun r : ℝ ↦ |affineNonzeroVel α t r|) atTop atTop := by
  intro pBar ρBar; have hγ1 : γ - 1 ≠ 0 := by linarith
  refine ⟨fun s ↦ (by rw [isAffinePressureDensity_iff, (hasDerivAt_gaussian_pressure p₀ s).deriv]
                      dsimp only [ρBar]; field_simp [hlam.ne']),
    fun s ↦ ⟨by dsimp only [pBar, ρBar]
                field_simp [hlam.ne', hp₀.ne', hcv.ne', hγ1, (Real.exp_pos (-s ^ 2)).ne'],
      by positivity⟩, ?_⟩
  obtain ⟨α, hα0, hα'0, hdiff, hdiff', hall, _, _, hpos_branch, _⟩ :=
    caseA_exists_global_solution hn hγ hlam 0
  refine ⟨α, hα0, hα'0, fun t ↦ (hall t).2.1, fun r ↦ by simp [affineNonzeroVel_def, hα'0],
    observation_obs1_accel hα0 hlam.ne' (Eventually.of_forall hdiff) (hdiff' 0) (hall 0).2.1,
    fun t ht ↦ (caseAa_unbounded_velocity_far_field (n := n) hlam (fun s hs ↦ by
      rw [(hasDerivAt_gaussian_pressure p₀ s).deriv]
      have hpos : 0 < 2 * p₀ * s * Real.exp (-s ^ 2) := by positivity
      linarith)
      (lt_trans zero_lt_one (hpos_branch le_rfl t ht).1) (hpos_branch le_rfl t ht).2.ne').2⟩

/-- Smooth global 1D Gaussian density field for Example 9.1 and Remark 9.2
(`\label{instant_blowup_rmk}`, line 1432):
$\rho(t, r) = \frac{2 p_0}{\lambda \alpha(t)} e^{-r^2 / \alpha(t)^2}$, obtained by cancelling the
removable $r / r$ factor in `affineNonzeroRho 1` so that $\rho$ is smooth and strictly positive on
all of $\mathbb{R}$ including $r = 0$. -/
def instantBlowup1DRho (lam p₀ : ℝ) (α : ℝ → ℝ) (t r : ℝ) : ℝ :=
  (2 * p₀ / (lam * α t)) * Real.exp (-r ^ 2 / (α t) ^ 2)

/-- Unfolding lemma for `instantBlowup1DRho`. -/
theorem instantBlowup1DRho_def (lam p₀ : ℝ) (α : ℝ → ℝ) (t r : ℝ) :
    instantBlowup1DRho lam p₀ α t r =
      (2 * p₀ / (lam * α t)) * Real.exp (-r ^ 2 / (α t) ^ 2) := by rfl

/-- On $r \ne 0$, `instantBlowup1DRho` coincides with `affineNonzeroRho 1` for the Gaussian profile
$\bar{p}(s) = p_0 e^{-s^2}$. -/
theorem instantBlowup1DRho_eq_affineNonzeroRho {lam p₀ t r : ℝ} {α : ℝ → ℝ}
    (hlam : lam ≠ 0) (hα : 0 < α t) (hr : r ≠ 0) :
    instantBlowup1DRho lam p₀ α t r =
      affineNonzeroRho 1 lam (fun s ↦ p₀ * Real.exp (-s ^ 2)) α t r := by
  have hexp_eq : Real.exp (-(r / α t) ^ 2) = Real.exp (-r ^ 2 / (α t) ^ 2) := by
    congr 1; rw [div_pow]; ring
  rw [instantBlowup1DRho_def, affineNonzeroRho_def,
    (hasDerivAt_gaussian_pressure p₀ (r / α t)).deriv, hexp_eq]
  simp only [Nat.cast_one, sub_self, Real.rpow_zero]; field_simp [hlam, hα.ne', hr]

/-- The smooth 1D Gaussian flow (`instantBlowup1DRho`, `affineNonzeroVel`,
`affineNonzeroPressure 1`) satisfies `IsRadialEulerFlow 1` for every $r \in \mathbb{R}$, including
at $r = 0$. -/
theorem instantBlowup1D_isRadialEulerFlow {γ lam p₀ t r : ℝ} {α : ℝ → ℝ}
    (hlam : lam ≠ 0) (hp₀ : p₀ ≠ 0) (hα : 0 < α t)
    (hα_diff : DifferentiableAt ℝ α t) (hα'_diff : DifferentiableAt ℝ (deriv α) t)
    (hode : IsAffineScaleODE 1 γ lam α t) :
    let pBar : ℝ → ℝ := fun s ↦ p₀ * Real.exp (-s ^ 2)
    IsRadialEulerFlow 1 γ (instantBlowup1DRho lam p₀ α) (affineNonzeroVel α)
      (affineNonzeroPressure 1 γ pBar α) t r := by
  intro pBar
  have hα_ne : α t ≠ 0 := hα.ne'
  have hexp_r : HasDerivAt (fun x ↦ Real.exp (-x ^ 2 / (α t) ^ 2))
      ((-2 * r / (α t) ^ 2) * Real.exp (-r ^ 2 / (α t) ^ 2)) r := by
    have hq : HasDerivAt (fun x ↦ -x ^ 2 / (α t) ^ 2) (-2 * r / (α t) ^ 2) r := by
      convert (((hasDerivAt_id' r).fun_pow 2).fun_neg).div_const ((α t) ^ 2) using 1; ring
    convert hq.exp using 1; ring
  have hexp_t : HasDerivAt (fun τ ↦ Real.exp (-r ^ 2 / (α τ) ^ 2))
      ((2 * r ^ 2 * deriv α t / (α t) ^ 3) * Real.exp (-r ^ 2 / (α t) ^ 2)) t := by
    have hq : HasDerivAt (fun τ ↦ -r ^ 2 / (α τ) ^ 2) (2 * r ^ 2 * deriv α t / (α t) ^ 3) t := by
      have hden : HasDerivAt (fun τ ↦ (α τ) ^ 2) (2 * α t * deriv α t) t := by
        convert hα_diff.hasDerivAt.fun_pow 2 using 1; ring
      convert (hasDerivAt_const t (-r ^ 2)).fun_div hden (pow_ne_zero 2 hα_ne) using 1
      field_simp [hα_ne]; ring
    convert hq.exp using 1; ring
  have hur : deriv (affineNonzeroVel α t) r = deriv α t / α t := by
    have h : HasDerivAt (fun x ↦ deriv α t / α t * x) (deriv α t / α t) r := by
      simpa using (hasDerivAt_id' r).const_mul (deriv α t / α t)
    rw [show affineNonzeroVel α t = fun x ↦ deriv α t / α t * x from
      funext (affineNonzeroVel_def α t)]; exact h.deriv
  have hut : deriv (fun τ ↦ affineNonzeroVel α τ r) t =
      (deriv (deriv α) t * α t - (deriv α t) ^ 2) / (α t) ^ 2 * r := by
    rw [show (fun τ ↦ affineNonzeroVel α τ r) = fun τ ↦ deriv α τ / α τ * r from
      funext fun τ ↦ affineNonzeroVel_def α τ r,
      ((hα'_diff.hasDerivAt.fun_div hα_diff.hasDerivAt hα_ne).mul_const r).deriv]; ring
  have hρr : deriv (instantBlowup1DRho lam p₀ α t) r =
      (2 * p₀ / (lam * α t)) * ((-2 * r / (α t) ^ 2) * Real.exp (-r ^ 2 / (α t) ^ 2)) :=
    (hexp_r.const_mul (2 * p₀ / (lam * α t))).deriv
  have hρt : deriv (fun τ ↦ instantBlowup1DRho lam p₀ α τ r) t =
      (-(2 * p₀ * deriv α t) / (lam * (α t) ^ 2)) * Real.exp (-r ^ 2 / (α t) ^ 2) +
        (2 * p₀ / (lam * α t)) *
          ((2 * r ^ 2 * deriv α t / (α t) ^ 3) * Real.exp (-r ^ 2 / (α t) ^ 2)) := by
    have hc : HasDerivAt (fun τ ↦ 2 * p₀ / (lam * α τ))
        (-(2 * p₀ * deriv α t) / (lam * (α t) ^ 2)) t := by
      convert (hasDerivAt_const t (2 * p₀)).fun_div (hα_diff.hasDerivAt.const_mul lam)
        (mul_ne_zero hlam hα_ne) using 1
      field_simp [hlam, hα_ne]; ring
    exact (hc.fun_mul hexp_t).deriv
  have hp_eq : ∀ τ x, affineNonzeroPressure 1 γ pBar α τ x =
      (α τ) ^ (-γ) * (p₀ * Real.exp (-x ^ 2 / (α τ) ^ 2)) := fun τ x ↦ by
    rw [affineNonzeroPressure_def]; dsimp only [pBar]
    simp only [Nat.cast_one, neg_mul, one_mul]; congr 3; rw [div_pow]; ring
  have hpr : deriv (affineNonzeroPressure 1 γ pBar α t) r =
      (α t) ^ (-γ) * (p₀ * ((-2 * r / (α t) ^ 2) * Real.exp (-r ^ 2 / (α t) ^ 2))) := by
    rw [show affineNonzeroPressure 1 γ pBar α t =
        fun x ↦ (α t) ^ (-γ) * (p₀ * Real.exp (-x ^ 2 / (α t) ^ 2)) from funext (hp_eq t)]
    exact ((hexp_r.const_mul p₀).const_mul ((α t) ^ (-γ))).deriv
  have hpt : deriv (fun τ ↦ affineNonzeroPressure 1 γ pBar α τ r) t =
      (-γ * (α t) ^ (-γ - 1) * deriv α t) * (p₀ * Real.exp (-r ^ 2 / (α t) ^ 2)) +
        (α t) ^ (-γ) *
          (p₀ * ((2 * r ^ 2 * deriv α t / (α t) ^ 3) * Real.exp (-r ^ 2 / (α t) ^ 2))) := by
    rw [show (fun τ ↦ affineNonzeroPressure 1 γ pBar α τ r) =
        fun τ ↦ (α τ) ^ (-γ) * (p₀ * Real.exp (-r ^ 2 / (α τ) ^ 2)) from
      funext fun τ ↦ hp_eq τ r]
    have hpow : HasDerivAt (fun τ ↦ (α τ) ^ (-γ)) (-γ * (α t) ^ (-γ - 1) * deriv α t) t := by
      convert hα_diff.hasDerivAt.rpow_const (p := -γ) (Or.inl hα_ne) using 1; ring
    exact (hpow.fun_mul (hexp_t.const_mul p₀)).deriv
  rw [isRadialEulerFlow_iff, radialMassEq_iff, radialMomEq_iff, radialPressureIdealEq_iff]
  simp only [Nat.cast_one, sub_self, zero_mul, zero_div, add_zero]
  refine ⟨?_, ?_, ?_⟩
  · rw [hρt, hρr, hur, instantBlowup1DRho_def, affineNonzeroVel_def]; field_simp [hlam, hα_ne]; ring
  · rw [hut, hur, hpr, instantBlowup1DRho_def, affineNonzeroVel_def,
      (isAffineScaleODE_iff _ _ _ _ _).mp hode]
    simp only [Nat.cast_one, neg_mul, one_mul]
    have hpow : (α t) ^ (-(γ - 1) - 1) = (α t) ^ (-γ) := by congr 1; ring
    rw [hpow]
    field_simp [hlam, hp₀, hα_ne, (Real.exp_pos (-r ^ 2 / (α t) ^ 2)).ne']; ring
  · rw [hpt, hpr, hur, hp_eq t r, affineNonzeroVel_def]
    have hpow : (α t) ^ (-γ - 1) = (α t) ^ (-γ) / α t := by rw [Real.rpow_sub hα, Real.rpow_one]
    rw [hpow]; field_simp [hα_ne]; ring

/-- **Remark 9.2 (1D conserved-quantity formulas)** (`\label{instant_blowup_rmk}`, lines 1430–1437):
for the smooth 1D Gaussian flow of Example 9.1 (`instantBlowup1DRho`, `affineNonzeroVel`,
`affineNonzeroPressure 1`), at any time $t$ with $\alpha(t) > 0$ and every $r \in \mathbb{R}$,
the density $\rho(t, r)$, momentum $(\rho u)(t, r)$, and total energy density
$\rho(\varepsilon + \frac{1}{2}u^2)(t, r)$ take the explicit Gaussian forms (matching
`affineNonzeroRho 1` for every $r \ne 0$). -/
theorem remark_instant_blowup_1d_formulas {γ lam p₀ t r : ℝ} {α : ℝ → ℝ}
    (hγ : 1 < γ) (hlam : lam ≠ 0) (hα : 0 < α t) :
    let pBar : ℝ → ℝ := fun s ↦ p₀ * Real.exp (-s ^ 2)
    let ρ := instantBlowup1DRho lam p₀ α
    let u := affineNonzeroVel α
    let p := affineNonzeroPressure 1 γ pBar α
    let ε : ℝ → ℝ → ℝ := fun τ x ↦ p τ x / ((γ - 1) * ρ τ x)
    (r ≠ 0 → ρ t r = affineNonzeroRho 1 lam pBar α t r) ∧
      ρ t r = (2 * p₀ / (lam * α t)) * Real.exp (-r ^ 2 / (α t) ^ 2) ∧
      ρ t r * u t r = (2 * p₀ * r * deriv α t / (lam * (α t) ^ 2)) *
        Real.exp (-r ^ 2 / (α t) ^ 2) ∧
      ρ t r * specificTotalEnergy (ε t r) (u t r) =
        p₀ * ((α t) ^ (-γ) / (γ - 1) + (deriv α t) ^ 2 * r ^ 2 / (lam * (α t) ^ 3)) *
          Real.exp (-r ^ 2 / (α t) ^ 2) := by
  intro pBar ρ u p ε
  have hexp_eq : Real.exp (-(r / α t) ^ 2) = Real.exp (-r ^ 2 / (α t) ^ 2) := by
    congr 1; rw [div_pow]; ring
  have hρ : ρ t r = (2 * p₀ / (lam * α t)) * Real.exp (-r ^ 2 / (α t) ^ 2) := rfl
  refine ⟨fun hr ↦ instantBlowup1DRho_eq_affineNonzeroRho hlam hα hr, hρ,
    by rw [hρ]; dsimp only [u]; rw [affineNonzeroVel_def]; field_simp [hlam, hα.ne'], ?_⟩
  have hγ1 : γ - 1 ≠ 0 := by linarith
  have hp : p t r = p₀ * (α t) ^ (-γ) * Real.exp (-r ^ 2 / (α t) ^ 2) := by
    dsimp only [p, pBar]; rw [affineNonzeroPressure_def, hexp_eq]
    simp only [Nat.cast_one, neg_mul, one_mul]; ring
  dsimp only [ε]; rw [specificTotalEnergy_def]
  rcases eq_or_ne p₀ 0 with rfl | hp₀; · simp [hρ, hp]
  have hρ_ne : ρ t r ≠ 0 := by
    rw [hρ]; exact mul_ne_zero (div_ne_zero (mul_ne_zero two_ne_zero hp₀)
      (mul_ne_zero hlam hα.ne')) (Real.exp_pos _).ne'
  rw [(by field_simp [hγ1, hρ_ne] :
    ρ t r * (p t r / ((γ - 1) * ρ t r) + (u t r) ^ 2 / 2) =
      p t r / (γ - 1) + ρ t r * (u t r) ^ 2 / 2),
    hp, hρ]; dsimp only [u]; rw [affineNonzeroVel_def]; field_simp [hlam, hα.ne', hγ1]

private theorem eVariationOn_const_mul_le (c : ℝ) (f : ℝ → ℝ) (s : Set ℝ) :
    eVariationOn (fun x ↦ c * f x) s ≤ ENNReal.ofReal |c| * eVariationOn f s := by
  rw [eVariationOn, eVariationOn, ENNReal.mul_iSup]; refine iSup_le fun p ↦ ?_
  refine (le_of_eq ?_).trans (le_iSup_of_le p le_rfl)
  simp only [edist_dist, Real.dist_eq, ← mul_sub, abs_mul, ENNReal.ofReal_mul (abs_nonneg c),
    ← Finset.mul_sum]

private theorem eVariationOn_add_le (f g : ℝ → ℝ) (s : Set ℝ) :
    eVariationOn (fun x ↦ f x + g x) s ≤ eVariationOn f s + eVariationOn g s := by
  refine iSup_le fun p ↦ (Finset.sum_le_sum fun i _ ↦ ?_).trans (by
    rw [Finset.sum_add_distrib]
    exact add_le_add (le_iSup_of_le p le_rfl) (le_iSup_of_le p le_rfl))
  rw [edist_dist, edist_dist, edist_dist, Real.dist_eq, Real.dist_eq, Real.dist_eq,
    ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (by
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
      abs_add_le (f (p.2.1 (i + 1)) - f (p.2.1 i)) (g (p.2.1 (i + 1)) - g (p.2.1 i)))

private theorem eVariationOn_le_of_monotoneOn_bounds {f : ℝ → ℝ} {s : Set ℝ} {a b : ℝ}
    (hf : MonotoneOn f s) (hb : ∀ x ∈ s, a ≤ f x ∧ f x ≤ b) :
    eVariationOn f s ≤ ENNReal.ofReal (b - a) := by
  refine iSup_le fun ⟨n, u, hu_mono, hu_mem⟩ ↦ ?_
  rw [Finset.sum_congr rfl fun i _ ↦ by
    rw [edist_dist, Real.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr (hf (hu_mem i) (hu_mem (i + 1)) (hu_mono (Nat.le_succ i))))]]
  have hsum : ∀ k, ∑ i ∈ Finset.range k, ENNReal.ofReal (f (u (i + 1)) - f (u i)) =
      ENNReal.ofReal (f (u k) - f (u 0)) := fun k ↦ by
    induction k with | zero => simp | succ m ih =>
      rw [Finset.sum_range_succ, ih, ← ENNReal.ofReal_add
        (sub_nonneg.mpr (hf (hu_mem 0) (hu_mem m) (hu_mono (Nat.zero_le m))))
        (sub_nonneg.mpr (hf (hu_mem m) (hu_mem (m + 1)) (hu_mono (Nat.le_succ m))))]; ring_nf
  rw [hsum n]
  exact ENNReal.ofReal_le_ofReal (by linarith [(hb (u 0) (hu_mem 0)).1, (hb (u n) (hu_mem n)).2])

private theorem eVariationOn_le_of_deriv_sign {a b : ℝ} {φ φ' : ℝ → ℝ} {s : Set ℝ}
    (hconv : Convex ℝ s) (hd : ∀ x, HasDerivAt φ (φ' x) x) (hb : ∀ x, a ≤ φ x ∧ φ x ≤ b)
    (hsign : (∀ x ∈ interior s, 0 ≤ φ' x) ∨ (∀ x ∈ interior s, φ' x ≤ 0)) :
    eVariationOn φ s ≤ ENNReal.ofReal (b - a) := by
  rcases hsign with hpos | hneg
  · exact eVariationOn_le_of_monotoneOn_bounds (monotoneOn_of_hasDerivWithinAt_nonneg hconv
      (fun x _ ↦ (hd x).continuousAt.continuousWithinAt) (fun x _ ↦ (hd x).hasDerivWithinAt) hpos)
      fun x _ ↦ hb x
  · rw [← (by simp only [eVariationOn, edist_neg_neg] :
      eVariationOn (fun x ↦ -φ x) s = eVariationOn φ s)]
    exact (eVariationOn_le_of_monotoneOn_bounds (monotoneOn_of_hasDerivWithinAt_nonneg hconv
      (fun x _ ↦ (hd x).fun_neg.continuousAt.continuousWithinAt)
      (fun x _ ↦ (hd x).fun_neg.hasDerivWithinAt) fun x hx ↦ neg_nonneg.mpr (hneg x hx))
      fun x _ ↦ ⟨neg_le_neg (hb x).2, neg_le_neg (hb x).1⟩).trans
      (ENNReal.ofReal_le_ofReal (by linarith))

private theorem eVariationOn_nonneg_mul_le_ofReal {c M : ℝ} (hc : 0 ≤ c) {f : ℝ → ℝ}
    (hf : eVariationOn f univ ≤ ENNReal.ofReal M) :
    eVariationOn (fun x ↦ c * f x) univ ≤ ENNReal.ofReal (c * M) :=
  (eVariationOn_const_mul_le c f univ).trans (by
    rw [abs_of_nonneg hc, ENNReal.ofReal_mul hc]
    exact mul_le_mul_of_nonneg_left hf (bot_le : (0 : ENNReal) ≤ _))

private theorem eVariationOn_Iic_Ici (f : ℝ → ℝ) (a : ℝ) :
    eVariationOn f univ = eVariationOn f (Iic a) + eVariationOn f (Ici a) := by
  simpa using eVariationOn.union f isGreatest_Iic isLeast_Ici

private theorem eVariationOn_Iic_Icc (f : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b) :
    eVariationOn f (Iic b) = eVariationOn f (Iic a) + eVariationOn f (Icc a b) := by
  simpa [Iic_union_Icc_eq_Iic hab] using eVariationOn.union f isGreatest_Iic (isLeast_Icc hab)

private theorem eVariationOn_gaussian_profiles {A : ℝ} (hA : 0 < A) :
    eVariationOn (fun r : ℝ ↦ Real.exp (-(r / A) ^ 2)) univ ≤ ENNReal.ofReal 2 ∧
      eVariationOn (fun r : ℝ ↦ (r / A) * Real.exp (-(r / A) ^ 2)) univ ≤ ENNReal.ofReal 6 ∧
      eVariationOn (fun r : ℝ ↦ (r / A) ^ 2 * Real.exp (-(r / A) ^ 2)) univ ≤ ENNReal.ofReal 4 := by
  have hscale : ∀ φ : ℝ → ℝ, eVariationOn (fun r ↦ φ (r / A)) univ ≤ eVariationOn φ univ :=
    fun φ ↦ eVariationOn.comp_le_of_monotoneOn φ (fun r ↦ r / A)
      (fun _ _ _ _ hxy ↦ div_le_div_of_nonneg_right hxy hA.le) (mapsTo_univ _ _)
  let φ₀ : ℝ → ℝ := fun t ↦ Real.exp (-t ^ 2); let φ₁ : ℝ → ℝ := fun t ↦ t * Real.exp (-t ^ 2)
  let φ₂ : ℝ → ℝ := fun t ↦ t ^ 2 * Real.exp (-t ^ 2)
  have hφ₀_bnd : ∀ x, 0 ≤ φ₀ x ∧ φ₀ x ≤ 1 := fun x ↦
    ⟨Real.exp_nonneg _, Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])⟩
  have hφ₁_bnd : ∀ x, -1 ≤ φ₁ x ∧ φ₁ x ≤ 1 := fun x ↦ by
    rw [← abs_le]; dsimp only [φ₁]; rw [abs_mul, abs_of_pos (Real.exp_pos _), Real.exp_neg,
      ← div_eq_mul_inv]
    exact div_le_one_of_le₀ (le_trans (abs_le.mpr ⟨by nlinarith, by nlinarith⟩)
      (Real.add_one_le_exp (x ^ 2))) (Real.exp_nonneg _)
  have hφ₂_bnd : ∀ x, 0 ≤ φ₂ x ∧ φ₂ x ≤ 1 := fun x ↦ ⟨by dsimp only [φ₂]; positivity, by
    dsimp only [φ₂]; rw [Real.exp_neg, ← div_eq_mul_inv]
    exact div_le_one_of_le₀ (by linarith [Real.add_one_le_exp (x ^ 2)]) (Real.exp_nonneg _)⟩
  have hφ₀_d : ∀ x, HasDerivAt φ₀ (-2 * x * Real.exp (-x ^ 2)) x := fun x ↦
    (((hasDerivAt_id' x).fun_pow 2).fun_neg.exp).congr_deriv (by simp; ring)
  have hφ₁_d : ∀ x, HasDerivAt φ₁ ((1 - 2 * x ^ 2) * Real.exp (-x ^ 2)) x := fun x ↦
    ((hasDerivAt_id' x).fun_mul
      ((hasDerivAt_id' x).fun_pow 2).fun_neg.exp).congr_deriv (by simp; ring)
  have hφ₂_d : ∀ x, HasDerivAt φ₂ (2 * x * (1 - x ^ 2) * Real.exp (-x ^ 2)) x := fun x ↦
    (((hasDerivAt_id' x).fun_pow 2).fun_mul
      ((hasDerivAt_id' x).fun_pow 2).fun_neg.exp).congr_deriv (by simp; ring)
  have hnn : ∀ {a b : ℝ}, a ≤ 0 → 0 ≤ b → a * b ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
  refine ⟨(hscale φ₀).trans ?_, (hscale φ₁).trans ?_, (hscale φ₂).trans ?_⟩
  · rw [eVariationOn_Iic_Ici _ 0, show ENNReal.ofReal 2 = ENNReal.ofReal (1 - 0) +
      ENNReal.ofReal (1 - 0) by norm_num [← ENNReal.ofReal_add]]
    exact add_le_add
      (eVariationOn_le_of_deriv_sign (convex_Iic 0) hφ₀_d hφ₀_bnd (Or.inl fun _ hx ↦ mul_nonneg
        (by have := mem_Iio.mp (interior_Iic.subset hx); linarith) (Real.exp_nonneg _)))
      (eVariationOn_le_of_deriv_sign (convex_Ici 0) hφ₀_d hφ₀_bnd (Or.inr fun _ hx ↦ hnn
        (by have := mem_Ioi.mp (interior_Ici.subset hx); linarith) (Real.exp_nonneg _)))
  · set c : ℝ := 1 / Real.sqrt 2; have hc_sq : c ^ 2 = 1 / 2 := by simp [c]
    have hc_nn : 0 ≤ c := by positivity
    rw [eVariationOn_Iic_Ici _ c, eVariationOn_Iic_Icc _ (by linarith : -c ≤ c),
      show ENNReal.ofReal 6 = ENNReal.ofReal (1 - -1) + ENNReal.ofReal (1 - -1) +
        ENNReal.ofReal (1 - -1) by norm_num [← ENNReal.ofReal_add]]
    exact add_le_add (add_le_add
      (eVariationOn_le_of_deriv_sign (convex_Iic (-c)) hφ₁_d hφ₁_bnd (Or.inr fun x hx ↦ hnn (by
        have := mem_Iio.mp (interior_Iic.subset hx)
        have hsq : c ^ 2 < x ^ 2 := by nlinarith [sq_nonneg (x + c)]
        linarith) (Real.exp_nonneg _)))
      (eVariationOn_le_of_deriv_sign (convex_Icc (-c) c) hφ₁_d hφ₁_bnd (Or.inl fun _ hx ↦
        mul_nonneg (by have := mem_Ioo.mp (interior_Icc.subset hx); nlinarith only [this.1, this.2,
          hc_sq]) (Real.exp_nonneg _))))
      (eVariationOn_le_of_deriv_sign (convex_Ici c) hφ₁_d hφ₁_bnd (Or.inr fun x hx ↦ hnn (by
        have := mem_Ioi.mp (interior_Ici.subset hx)
        have hsq : c ^ 2 < x ^ 2 := by nlinarith [sq_nonneg (x - c)]
        linarith) (Real.exp_nonneg _)))
  · rw [eVariationOn_Iic_Ici _ 1, eVariationOn_Iic_Icc _ (by norm_num : (0 : ℝ) ≤ 1),
      eVariationOn_Iic_Icc _ (by norm_num : (-1 : ℝ) ≤ 0),
      show ENNReal.ofReal 4 = ENNReal.ofReal (1 - 0) + ENNReal.ofReal (1 - 0) +
        ENNReal.ofReal (1 - 0) + ENNReal.ofReal (1 - 0) by norm_num [← ENNReal.ofReal_add]]
    exact add_le_add (add_le_add (add_le_add
      (eVariationOn_le_of_deriv_sign (convex_Iic (-1)) hφ₂_d hφ₂_bnd (Or.inl fun _ hx ↦ mul_nonneg
        (by have := mem_Iio.mp (interior_Iic.subset hx); nlinarith only [this])
        (Real.exp_nonneg _)))
      (eVariationOn_le_of_deriv_sign (convex_Icc (-1) 0) hφ₂_d hφ₂_bnd (Or.inr fun _ hx ↦ hnn
        (by have := mem_Ioo.mp (interior_Icc.subset hx); nlinarith only [this.1, this.2])
        (Real.exp_nonneg _))))
      (eVariationOn_le_of_deriv_sign (convex_Icc 0 1) hφ₂_d hφ₂_bnd (Or.inl fun _ hx ↦ mul_nonneg
        (by have := mem_Ioo.mp (interior_Icc.subset hx); nlinarith only [this.1, this.2])
        (Real.exp_nonneg _))))
      (eVariationOn_le_of_deriv_sign (convex_Ici 1) hφ₂_d hφ₂_bnd (Or.inr fun _ hx ↦ hnn
        (by have := mem_Ioi.mp (interior_Ici.subset hx); nlinarith only [this])
        (Real.exp_nonneg _)))

private theorem integrable_scale_div {f : ℝ → ℝ} (hf : Integrable f) {A : ℝ} (hA : 0 < A) :
    Integrable (fun r ↦ f (r / A)) := by
  simpa [inv_mul_eq_div] using (integrable_comp_smul_iff volume f (inv_ne_zero hA.ne')).mpr hf

private theorem integral_scale_div (f : ℝ → ℝ) {A : ℝ} (hA : 0 < A) :
    ∫ r : ℝ, f (r / A) = A * ∫ x : ℝ, f x := by
  simpa [abs_of_pos hA] using Measure.integral_comp_div f A

/-- **Remark 9.2 (uniform $L^1(\mathbb{R})$ and $BV(\mathbb{R})$ smallness)**
(`\label{instant_blowup_rmk}`, lines 1426–1451): for any $\lambda > 0$, $\gamma > 1$, and
$\varepsilon > 0$, there exists $p_0 > 0$ such that for every scale function $\alpha$ and every
$t \ge 0$ with $\alpha(t) \ge 1$ and $|\dot{\alpha}(t)| \le \sqrt{a_0(1, \gamma, \lambda)}$, the
smooth 1D conserved quantities — density $\rho(t, \cdot) = \mathrm{instantBlowup1DRho}$,
momentum $(\rho u)(t, \cdot)$, and total energy $\rho(\varepsilon + \frac{1}{2}u^2)(t, \cdot)$ —
are all integrable on $\mathbb{R}$ with $L^1(\mathbb{R})$ norms strictly less than $\varepsilon$
and total variations `eVariationOn · Set.univ` strictly less than `ENNReal.ofReal ε`. -/
theorem remark_instant_blowup_1d_L1_BV_uniform {γ lam ε : ℝ}
    (hγ : 1 < γ) (hlam : 0 < lam) (hε : 0 < ε) :
    ∃ p₀ > 0, ∀ (α : ℝ → ℝ) (t : ℝ), 0 ≤ t →
      1 ≤ α t → |deriv α t| ≤ Real.sqrt (aZero 1 γ lam) →
      let pBar : ℝ → ℝ := fun s ↦ p₀ * Real.exp (-s ^ 2)
      let ρ := instantBlowup1DRho lam p₀ α t
      let mom : ℝ → ℝ := fun r ↦ instantBlowup1DRho lam p₀ α t r * affineNonzeroVel α t r
      let totE : ℝ → ℝ := fun r ↦ affineNonzeroPressure 1 γ pBar α t r / (γ - 1) +
        instantBlowup1DRho lam p₀ α t r * (affineNonzeroVel α t r) ^ 2 / 2
      Integrable ρ ∧ (∫ r : ℝ, |ρ r|) < ε ∧ eVariationOn ρ Set.univ < ENNReal.ofReal ε ∧
        Integrable mom ∧ (∫ r : ℝ, |mom r|) < ε ∧ eVariationOn mom Set.univ < ENNReal.ofReal ε ∧
        Integrable totE ∧ (∫ r : ℝ, |totE r|) < ε ∧
          eVariationOn totE Set.univ < ENNReal.ofReal ε := by
  have hInt0 : Integrable (fun x : ℝ ↦ Real.exp (-x ^ 2)) := by
    simpa using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
  have hInt1_raw : Integrable (fun x : ℝ ↦ x * Real.exp (-x ^ 2)) volume := by
    simpa [Real.rpow_one] using integrable_rpow_mul_exp_neg_mul_sq
      (by norm_num : (0 : ℝ) < 1) (by norm_num : (-1 : ℝ) < 1)
  have hInt1 : Integrable (fun x : ℝ ↦ |x| * Real.exp (-x ^ 2)) volume := hInt1_raw.abs.congr
    (Eventually.of_forall fun x ↦ by simp [abs_mul, abs_of_pos (Real.exp_pos _)])
  have hInt2 : Integrable (fun x : ℝ ↦ x ^ 2 * Real.exp (-x ^ 2)) := by
    simpa [Real.rpow_two] using
      integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1) (by norm_num : (-1 : ℝ) < 2)
  set I₀ : ℝ := ∫ x : ℝ, Real.exp (-x ^ 2); set I₁ : ℝ := ∫ x : ℝ, |x| * Real.exp (-x ^ 2)
  set I₂ : ℝ := ∫ x : ℝ, x ^ 2 * Real.exp (-x ^ 2)
  have hI_nn : 0 ≤ I₀ ∧ 0 ≤ I₁ ∧ 0 ≤ I₂ := ⟨integral_nonneg fun _ ↦ Real.exp_nonneg _,
    integral_nonneg fun _ ↦ by positivity, integral_nonneg fun _ ↦ by positivity⟩
  set a₀ : ℝ := aZero 1 γ lam; have ha₀_pos : 0 < a₀ := by simp only [a₀, aZero_def]; positivity
  have hγ1 : 0 < γ - 1 := by linarith
  set M₁ : ℝ := 2 * I₀ / lam; set M₂ : ℝ := 2 * Real.sqrt a₀ * I₁ / lam; set M₃ : ℝ := I₀ / (γ - 1)
  set M₄ : ℝ := a₀ * I₂ / lam; set M₅ : ℝ := 4 / lam; set M₆ : ℝ := 12 * Real.sqrt a₀ / lam
  set M₇ : ℝ := 2 / (γ - 1); set M₈ : ℝ := 4 * a₀ / lam
  have hMnn : 0 ≤ M₁ ∧ 0 ≤ M₂ ∧ 0 ≤ M₃ ∧ 0 ≤ M₄ ∧ 0 ≤ M₅ ∧ 0 ≤ M₆ ∧ 0 ≤ M₇ ∧ 0 ≤ M₈ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [M₁, M₂, M₃, M₄, M₅, M₆, M₇, M₈] <;> positivity
  set C : ℝ := 1 + M₁ + M₂ + M₃ + M₄ + M₅ + M₆ + M₇ + M₈
  have hC_pos : 0 < C := by linarith
  refine ⟨ε / (2 * C), by positivity, fun α t _ hA1 hv_le ↦ ?_⟩
  dsimp only
  set p₀ : ℝ := ε / (2 * C); have hp₀_pos : 0 < p₀ := by positivity
  have hbound_C : ∀ x : ℝ, x ≤ M₁ + M₂ + M₃ + M₄ + M₅ + M₆ + M₇ + M₈ → p₀ * x < ε := fun x hx ↦
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (show x ≤ C by simp only [C]; linarith) hp₀_pos.le)
      (by
        have hhalf : p₀ * C = ε / 2 := by simp only [p₀]; field_simp [hC_pos.ne']
        linarith)
  set A : ℝ := α t; set v : ℝ := deriv α t
  have hA_pos : 0 < A := lt_of_lt_of_le zero_lt_one hA1
  have hv_sq : v ^ 2 ≤ a₀ := by
    have habs : |v| ≤ Real.sqrt a₀ := hv_le
    nlinarith [sq_abs v, abs_nonneg v, Real.sq_sqrt ha₀_pos.le]
  have hA_inv : A⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hA1
  let g₀ : ℝ → ℝ := fun r ↦ Real.exp (-(r / A) ^ 2)
  let g₁ : ℝ → ℝ := fun r ↦ (r / A) * Real.exp (-(r / A) ^ 2)
  let g₂ : ℝ → ℝ := fun r ↦ (r / A) ^ 2 * Real.exp (-(r / A) ^ 2)
  have hint_g₀ : ∫ r : ℝ, g₀ r = A * I₀ := integral_scale_div (fun x ↦ Real.exp (-x ^ 2)) hA_pos
  have hint_g₁ : ∫ r : ℝ, |g₁ r| = A * I₁ := by
    rw [← integral_scale_div (fun x ↦ |x| * Real.exp (-x ^ 2)) hA_pos]; congr 1 with r
    simp [g₁, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hint_g₂ : ∫ r : ℝ, g₂ r = A * I₂ :=
    integral_scale_div (fun x ↦ x ^ 2 * Real.exp (-x ^ 2)) hA_pos
  have hexp_rw : ∀ r : ℝ, Real.exp (-r ^ 2 / A ^ 2) = Real.exp (-(r / A) ^ 2) := fun r ↦ by
    congr 1; rw [div_pow]; ring
  have hρ_eq : instantBlowup1DRho lam p₀ α t = fun r ↦ (2 * p₀ / (lam * A)) * g₀ r :=
    funext fun r ↦ by rw [instantBlowup1DRho_def]; dsimp only [g₀]; rw [hexp_rw r]
  have hmom_eq : (fun r ↦ instantBlowup1DRho lam p₀ α t r * affineNonzeroVel α t r) =
      fun r ↦ (2 * p₀ * v / (lam * A)) * g₁ r :=
    funext fun r ↦ by
      rw [instantBlowup1DRho_def, affineNonzeroVel_def, hexp_rw r]; dsimp only [g₁]; ring
  have htotE_eq : (fun r ↦ affineNonzeroPressure 1 γ (fun s ↦ p₀ * Real.exp (-s ^ 2)) α t r /
      (γ - 1) + instantBlowup1DRho lam p₀ α t r * (affineNonzeroVel α t r) ^ 2 / 2) = fun r ↦
      p₀ * (A ^ (-γ) / (γ - 1)) * g₀ r + p₀ * (v ^ 2 / (lam * A)) * g₂ r :=
    funext fun r ↦ by
      rw [affineNonzeroPressure_def, instantBlowup1DRho_def, affineNonzeroVel_def, hexp_rw r]
      dsimp only [g₀, g₂]; simp only [Nat.cast_one, neg_mul, one_mul]
      change A ^ (-γ) * (p₀ * Real.exp (-(r / A) ^ 2)) / (γ - 1) +
        2 * p₀ / (lam * A) * Real.exp (-(r / A) ^ 2) * (v / A * r) ^ 2 / 2 = _
      field_simp [hlam.ne', hA_pos.ne', hγ1.ne']
  obtain ⟨hv_g₀, hv_g₁, hv_g₂⟩ := eVariationOn_gaussian_profiles hA_pos
  have h2A_le : 2 * p₀ / (lam * A) ≤ p₀ * (2 / lam) := by
    rw [show 2 * p₀ / (lam * A) = p₀ * (2 / lam) * A⁻¹ by field_simp [hlam.ne', hA_pos.ne']]
    exact mul_le_of_le_one_right (by positivity) hA_inv
  have habs_c : |2 * p₀ * v / (lam * A)| = 2 * p₀ * |v| / (lam * A) := by
    rw [abs_div, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos hp₀_pos,
      abs_of_pos (mul_pos hlam hA_pos)]
  have hi0 := (integrable_scale_div hInt0 hA_pos).const_mul (p₀ * (A ^ (-γ) / (γ - 1)))
  have hi2 := (integrable_scale_div hInt2 hA_pos).const_mul (p₀ * (v ^ 2 / (lam * A)))
  refine ⟨hρ_eq ▸ (integrable_scale_div hInt0 hA_pos).const_mul _,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp_rw [congrFun hρ_eq, fun r ↦ abs_of_nonneg (show 0 ≤ 2 * p₀ / (lam * A) * g₀ r by
      dsimp only [g₀]; positivity)]
    rw [integral_const_mul, hint_g₀,
      show 2 * p₀ / (lam * A) * (A * I₀) = p₀ * M₁ by
        simp only [M₁]; field_simp [hlam.ne', hA_pos.ne']]
    exact hbound_C M₁ (by linarith)
  · rw [hρ_eq]
    have h4 : 2 * p₀ / (lam * A) * 2 ≤ p₀ * M₅ :=
      (mul_le_mul_of_nonneg_right h2A_le zero_le_two).trans_eq (by simp only [M₅]; ring)
    exact lt_of_le_of_lt ((eVariationOn_nonneg_mul_le_ofReal (by positivity) hv_g₀).trans
      (ENNReal.ofReal_le_ofReal h4))
      ((ENNReal.ofReal_lt_ofReal_iff hε).mpr (hbound_C M₅ (by linarith)))
  · rw [hmom_eq]; exact ((integrable_scale_div hInt1 hA_pos).const_mul |2 * p₀ * v / (lam * A)|)
      |>.mono' (Continuous.aestronglyMeasurable (continuous_const.mul
        ((continuous_id.div_const A).mul
          (Real.continuous_exp.comp ((continuous_id.div_const A).pow 2).neg))))
      (Eventually.of_forall fun r ↦ by
        simp only [Real.norm_eq_abs, g₁, abs_mul, abs_of_pos (Real.exp_pos _)]; exact le_rfl)
  · simp_rw [congrFun hmom_eq, abs_mul]; rw [integral_const_mul, hint_g₁, habs_c,
      show 2 * p₀ * |v| / (lam * A) * (A * I₁) = p₀ * (2 * |v| * I₁ / lam) by
        field_simp [hlam.ne', hA_pos.ne']]
    have hle1 : 2 * |v| * I₁ / lam ≤ M₂ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv_le zero_le_two) hI_nn.2.1) hlam.le
    exact hbound_C _ (by linarith)
  · rw [hmom_eq]; refine lt_of_le_of_lt ((eVariationOn_const_mul_le _ _ univ).trans
      (mul_le_mul_of_nonneg_left hv_g₁ (bot_le : (0 : ENNReal) ≤ _))) ?_
    rw [habs_c, ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_lt_ofReal_iff hε,
      show 2 * p₀ * |v| / (lam * A) * 6 = p₀ * (12 * |v| / lam * A⁻¹) by
        field_simp [hlam.ne', hA_pos.ne']; ring]
    have h2 : 12 * |v| / lam * A⁻¹ ≤ M₆ := (mul_le_of_le_one_right (by positivity) hA_inv).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hv_le (by norm_num)) hlam.le)
    exact hbound_C _ (by linarith)
  · rw [htotE_eq]; exact hi0.add hi2
  · simp_rw [congrFun htotE_eq, fun r ↦ abs_of_nonneg (show 0 ≤ p₀ * (A ^ (-γ) / (γ - 1)) * g₀ r +
      p₀ * (v ^ 2 / (lam * A)) * g₂ r by dsimp only [g₀, g₂]; positivity)]
    have hrew1 : p₀ * (A ^ (-γ) / (γ - 1)) * (A * I₀) = p₀ * (A ^ (1 - γ) * I₀ / (γ - 1)) := by
      have hpow : A ^ (1 - γ) = A * A ^ (-γ) := by
        rw [sub_eq_add_neg, Real.rpow_add hA_pos, Real.rpow_one]
      rw [hpow]; ring
    have hrew2 : p₀ * (v ^ 2 / (lam * A)) * (A * I₂) = p₀ * (v ^ 2 * I₂ / lam) := by
      field_simp [hlam.ne', hA_pos.ne']
    rw [integral_add hi0 hi2, integral_const_mul, integral_const_mul, hint_g₀, hint_g₂,
      hrew1, hrew2, ← mul_add]
    have hb1 : A ^ (1 - γ) * I₀ / (γ - 1) ≤ M₃ := by
      have hp1 : A ^ (1 - γ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hA1 (by linarith)
      simpa [M₃] using div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hp1 hI_nn.1) hγ1.le
    have hb2 : v ^ 2 * I₂ / lam ≤ M₄ :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hv_sq hI_nn.2.2) hlam.le
    exact hbound_C _ (by linarith)
  · rw [htotE_eq]; refine lt_of_le_of_lt ((eVariationOn_add_le _ _ univ).trans (add_le_add
      (eVariationOn_nonneg_mul_le_ofReal (by positivity) hv_g₀)
      (eVariationOn_nonneg_mul_le_ofReal (by positivity) hv_g₂))) ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_lt_ofReal_iff hε,
      show p₀ * (v ^ 2 / (lam * A)) * 4 = p₀ * (4 * v ^ 2 / lam * A⁻¹) by
        field_simp [hlam.ne', hA_pos.ne'],
      show p₀ * (A ^ (-γ) / (γ - 1)) * 2 = p₀ * (A ^ (-γ) / (γ - 1) * 2) by ring, ← mul_add]
    have hb1 : A ^ (-γ) / (γ - 1) * 2 ≤ M₇ := by
      have h1 : A ^ (-γ) / (γ - 1) ≤ 1 / (γ - 1) := div_le_div_of_nonneg_right
        (Real.rpow_le_one_of_one_le_of_nonpos hA1 (by linarith)) hγ1.le
      exact (mul_le_mul_of_nonneg_right h1 zero_le_two).trans_eq (by simp only [M₇]; ring)
    have hb2 : 4 * v ^ 2 / lam * A⁻¹ ≤ M₈ := (mul_le_of_le_one_right (by positivity) hA_inv).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hv_sq (by norm_num)) hlam.le)
    exact hbound_C _ (by linarith)

/-- **Remark 9.2 (strict hyperbolicity at $t = 0$)** (`\label{instant_blowup_rmk}`,
lines 1453–1458): at initial time $t = 0$ ($\alpha(0) = 1$, $\dot{\alpha}(0) = 0$), the velocity
vanishes identically and the polytropic sound speed $c = \sqrt{\gamma p / \rho} =
\sqrt{\gamma \lambda / 2} > 0$ is strictly positive and spatially uniform for all
$r \in \mathbb{R}$. -/
theorem remark_instant_blowup_strict_hyperbolicity {γ lam p₀ r : ℝ} {α : ℝ → ℝ}
    (hγ : 1 < γ) (hlam : 0 < lam) (hp₀ : 0 < p₀)
    (hα0 : α 0 = 1) (hα'0 : deriv α 0 = 0) :
    let pBar : ℝ → ℝ := fun s ↦ p₀ * Real.exp (-s ^ 2)
    affineNonzeroVel α 0 r = 0 ∧
      soundSpeed γ (instantBlowup1DRho lam p₀ α 0 r)
        (affineNonzeroPressure 1 γ pBar α 0 r) = Real.sqrt (γ * lam / 2) ∧
      0 < Real.sqrt (γ * lam / 2) := by
  intro pBar
  refine ⟨by simp [affineNonzeroVel_def, hα'0], ?_, Real.sqrt_pos.mpr (by positivity)⟩
  rw [soundSpeed_def, polytropicSoundSpeedSq_def, instantBlowup1DRho_def,
    (by simp [pBar, affineNonzeroPressure_def, hα0] :
      affineNonzeroPressure 1 γ pBar α 0 r = p₀ * Real.exp (-r ^ 2 / (α 0) ^ 2)), hα0]
  congr 1; field_simp [hlam.ne', hp₀.ne', (Real.exp_pos (-r ^ 2 / (1 : ℝ) ^ 2)).ne']

end InstantBlowupExample

end Papers.arxiv_2604_22073
