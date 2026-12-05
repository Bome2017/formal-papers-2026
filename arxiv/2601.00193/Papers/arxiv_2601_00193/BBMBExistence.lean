module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lisen Ding, Xiangyi Peng, Dongling Wang,
   "Temporal Two-Grid Compact Difference Scheme for Benjamin-Bona-Mahony-Burgers Equation",
   arXiv:2601.00193, https://arxiv.org/abs/2601.00193. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_00193.Defs

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Continuous Conservation, Benchmark Solutions, and Smooth Periodic BBMB Existence

Proves continuous periodic energy conservation (`continuousEnergy_eq_zero_time`), benchmark
properties (`exm1ExactSolution`, `exm1Source`, `exm2Initial`), and local-in-time $C^7$ periodic
solutions of the homogeneous BBMB equation (`exists_nonconstant_periodic_bbmbSolution`) under
standard Lean axioms.

## Source correspondence
- `V2.tex` (`arXiv:2601.00193`), Sections 1, 3, 4.1, and 6.
-/

public section

namespace Papers.arxiv_2601_00193

open MeasureTheory Set Filter
open scoped Topology Interval ENNReal ComplexConjugate

/-! ### Continuous periodic energy conservation -/

private noncomputable def dirD (v : ℝ × ℝ) (g : ℝ × ℝ → ℝ) (xt : ℝ × ℝ) : ℝ := fderiv ℝ g xt v
private theorem hasDerivAt_sliceX {g : ℝ × ℝ → ℝ} {x t : ℝ} (hg : DifferentiableAt ℝ g (x, t)) :
    HasDerivAt (fun ξ ↦ g (ξ, t)) (dirD (1, 0) g (x, t)) x :=
  hg.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x t))
private theorem hasDerivAt_sliceT {g : ℝ × ℝ → ℝ} {x t : ℝ} (hg : DifferentiableAt ℝ g (x, t)) :
    HasDerivAt (fun τ ↦ g (x, τ)) (dirD (0, 1) g (x, t)) t :=
  hg.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))
private theorem contDiff_dirD (v : ℝ × ℝ) {g : ℝ × ℝ → ℝ} {m : ℕ}
    (hg : ContDiff ℝ (m + 1 : ℕ) g) : ContDiff ℝ (m : ℕ) (dirD v g) :=
  (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp
    (hg.fderiv_right (m := (m : ℕ)) (by norm_cast))
private theorem dirD_comm {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 2 g) (x t : ℝ) :
    dirD (1, 0) (dirD (0, 1) g) (x, t) = dirD (0, 1) (dirD (1, 0) g) (x, t) := by
  have hd := ((hg.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiable one_ne_zero) (x, t)
  have hc (v w : ℝ × ℝ) : dirD w (dirD v g) (x, t) = fderiv ℝ (fderiv ℝ g) (x, t) w v := by
    change fderiv ℝ (ContinuousLinearMap.apply ℝ ℝ v ∘ fderiv ℝ g) (x, t) w = _
    rw [(ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp (x, t) hd.hasFDerivAt |>.fderiv]; rfl
  exact (hc (0, 1) (1, 0)).trans (((hg.contDiffAt.isSymmSndFDerivAt (by simp)).eq
    (1, 0) (0, 1)).trans (hc (1, 0) (0, 1)).symm)
private theorem partialX_eq_dirD {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 1 u) (x t : ℝ) :
    partialX u x t = dirD (1, 0) u (x, t) := by
  rw [partialX_apply]; exact (hasDerivAt_sliceX ((hu.differentiable one_ne_zero) (x, t))).deriv
private theorem partialT_eq_dirD {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 1 u) (x t : ℝ) :
    partialT u x t = dirD (0, 1) u (x, t) := by
  rw [partialT_apply]; exact (hasDerivAt_sliceT ((hu.differentiable one_ne_zero) (x, t))).deriv
private theorem partialXX_eq_dirD {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 2 u) (x t : ℝ) :
    partialXX u x t = dirD (1, 0) (dirD (1, 0) u) (x, t) := by
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  rw [partialXX_apply, iteratedDeriv_succ, iteratedDeriv_one, show deriv (fun ξ ↦ u (ξ, t)) =
    fun ξ ↦ dirD (1, 0) u (ξ, t) from funext fun ξ ↦
      (hasDerivAt_sliceX ((hu1.differentiable one_ne_zero) (ξ, t))).deriv]
  exact (hasDerivAt_sliceX
    ((contDiff_dirD (1, 0) (m := 1) hu |>.differentiable one_ne_zero) (x, t))).deriv
private theorem partialXXT_eq_dirD {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 3 u) (x t : ℝ) :
    partialXXT u x t = dirD (0, 1) (dirD (1, 0) (dirD (1, 0) u)) (x, t) := by
  rw [partialXXT_apply, show (fun τ ↦ partialXX u x τ) = _ from
    funext fun τ ↦ partialXX_eq_dirD (hu.of_le (by norm_num)) x τ]
  exact (hasDerivAt_sliceT (((contDiff_dirD (1, 0) (m := 1) (contDiff_dirD (1, 0) (m := 2) hu))
    |>.differentiable one_ne_zero) (x, t))).deriv

/-- Conservation of continuous energy for $C^3$ periodic solutions of the BBMB problem. -/
theorem continuousEnergy_eq_zero_time {μ lam L T : ℝ} (y : ℝ) {φ : ℝ → ℝ} {u : ℝ × ℝ → ℝ}
    (hL : 0 < L) (hT : 0 ≤ T) (hu : ContDiff ℝ 3 u) (hsol : IsBBMBSolution μ lam L T φ u) :
    ∀ t ∈ Set.Icc 0 T, continuousEnergy μ lam L y u t = continuousEnergy μ lam L y u 0 := by
  rw [isBBMBSolution_iff] at hsol; rcases hsol with ⟨hpde, hper, -⟩; intro t ht
  rcases eq_or_lt_of_le hT with rfl | _; · rw [le_antisymm ht.2 ht.1]
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos; · simp [continuousEnergy_apply]
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have hfx := contDiff_dirD (1, 0) (m := 2) hu; have hft := contDiff_dirD (0, 1) (m := 2) hu
  have hfxt := contDiff_dirD (0, 1) (m := 1) hfx
  let G (s x : ℝ) : ℝ := u (x, s) ^ 2 + μ * dirD (1, 0) u (x, s) ^ 2
  let G' (s x : ℝ) : ℝ := 2 * u (x, s) * dirD (0, 1) u (x, s) +
    2 * μ * dirD (1, 0) u (x, s) * dirD (0, 1) (dirD (1, 0) u) (x, s)
  have hGc : Continuous (Function.uncurry G) := ((hu.continuous.comp continuous_swap).pow 2).add
    (continuous_const.mul ((hfx.continuous.comp continuous_swap).pow 2))
  have hG'c : Continuous (Function.uncurry G') := ((continuous_const.mul
      (hu.continuous.comp continuous_swap)).mul (hft.continuous.comp continuous_swap)).add
    ((continuous_const.mul (hfx.continuous.comp continuous_swap)).mul
      (hfxt.continuous.comp continuous_swap))
  have hG_diff (x s : ℝ) : HasDerivAt (fun τ ↦ G τ x) (G' s x) s := by
    have hd1 := hasDerivAt_sliceT ((hu1.differentiable one_ne_zero) (x, s))
    have hd2 := hasDerivAt_sliceT
      ((hfx.of_le (by norm_num) |>.differentiable one_ne_zero) (x, s))
    convert (hd1.pow 2).add ((hd2.pow 2).const_mul μ) using 1; simp only [G']; ring
  have hdG (s : ℝ) :
      HasDerivAt (fun τ ↦ ∫ x in y..(y + L), G τ x) (∫ x in y..(y + L), G' s x) s := by
    obtain ⟨B, hB⟩ := ((isCompact_closedBall s 1).prod (isCompact_uIcc (a := y) (b := y + L)))
      |>.exists_bound_of_continuousOn hG'c.continuousOn
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (bound := fun _ ↦ B) (Metric.closedBall_mem_nhds s zero_lt_one)
      (Filter.Eventually.of_forall fun τ ↦
        (hGc.comp (Continuous.prodMk_right τ)).aestronglyMeasurable)
      ((hGc.comp (Continuous.prodMk_right s)).intervalIntegrable y (y + L))
      (hG'c.comp (Continuous.prodMk_right s)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x hx τ hτ ↦ hB (τ, x) ⟨hτ, uIoc_subset_uIcc hx⟩)
      intervalIntegrable_const (Filter.Eventually.of_forall fun x _ τ _ ↦ hG_diff x τ)).2
  let Hx (s : ℝ) : ℝ := ∫ x in y..(y + L), dirD (1, 0) u (x, s) ^ 2
  have hHx : Continuous Hx := (((hfx.comp (contDiff_snd.prodMk contDiff_fst)).pow 2)
    |>.parametric_intervalIntegral (μ := volume) (a := y) (b := y + L)).continuous
  let Efun (s : ℝ) : ℝ := (∫ x in y..(y + L), G s x) + 2 * lam * ∫ r in (0 : ℝ)..s, Hx r
  have hE_eq (s : ℝ) : continuousEnergy μ lam L y u s = Efun s := by
    simp only [continuousEnergy_apply, Efun, G, Hx, partialX_eq_dirD hu1]
  have hE_deriv : ∀ s ∈ Set.Ioo 0 t, HasDerivAt Efun 0 s := fun s hs ↦ by
    have hsT : s ∈ Set.Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
    have hdE := (hdG s).add ((intervalIntegral.integral_hasDerivAt_right
      (hHx.intervalIntegrable 0 s) (hHx.stronglyMeasurableAtFilter volume (𝓝 s))
      hHx.continuousAt).const_mul (2 * lam))
    suffices hzero : (∫ x in y..(y + L), G' s x) + 2 * lam * Hx s = 0 by rwa [hzero] at hdE
    have hp_ux (x : ℝ) : ∀ τ ∈ Set.Icc 0 T, dirD (1, 0) u (x + L, τ) = dirD (1, 0) u (x, τ) :=
      fun τ hτ ↦ by rw [← partialX_eq_dirD hu1, ← partialX_eq_dirD hu1, partialX_apply,
        partialX_apply, ← deriv_comp_add_const, (funext (hper · τ hτ) : (fun ξ ↦ u _) = _)]
    have hp_uxt (x : ℝ) :
        dirD (0, 1) (dirD (1, 0) u) (x + L, s) = dirD (0, 1) (dirD (1, 0) u) (x, s) := by
      have hdf (z : ℝ) := (hfx.of_le (by norm_num) |>.differentiable one_ne_zero) (z, s)
      rw [← (hasDerivAt_sliceT (hdf (x + L))).deriv, ← (hasDerivAt_sliceT (hdf x)).deriv]
      apply Filter.EventuallyEq.deriv_eq
      filter_upwards [Icc_mem_nhds hs.1 (hs.2.trans_le ht.2)] with τ hτ using hp_ux x τ hτ
    let Q (x : ℝ) : ℝ := 2 * μ * u (x, s) * dirD (0, 1) (dirD (1, 0) u) (x, s) +
      2 * lam * u (x, s) * dirD (1, 0) u (x, s) - u (x, s) ^ 2 - (2 / 3 : ℝ) * u (x, s) ^ 3
    have hQ_deriv (x : ℝ) : HasDerivAt Q (G' s x + 2 * lam * dirD (1, 0) u (x, s) ^ 2) x := by
      have hdu := hasDerivAt_sliceX ((hu1.differentiable one_ne_zero) (x, s))
      have hdux := hasDerivAt_sliceX
        ((hfx.of_le (by norm_num) |>.differentiable one_ne_zero) (x, s))
      have hduxt := hasDerivAt_sliceX ((hfxt.differentiable one_ne_zero) (x, s))
      have hpde_x := hpde x s hsT
      rw [bbmbOperator_apply, partialX_eq_dirD hu1, partialT_eq_dirD hu1,
        partialXX_eq_dirD (hu.of_le (by norm_num)), partialXXT_eq_dirD hu,
        ← dirD_comm hfx x s] at hpde_x
      convert ((((hdu.const_mul (2 * μ)).mul hduxt).add ((hdu.const_mul (2 * lam)).mul hdux))
        |>.sub (hdu.pow 2)).sub ((hdu.pow 3).const_mul (2 / 3 : ℝ)) using 1
      simp only [G']; linear_combination 2 * u (x, s) * hpde_x
    have hiG' : IntervalIntegrable (G' s) volume y (y + L) :=
      (hG'c.comp (Continuous.prodMk_right s)).intervalIntegrable y (y + L)
    have hiHx : IntervalIntegrable (fun x ↦ dirD (1, 0) u (x, s) ^ 2) volume y (y + L) :=
      ((hfx.continuous.comp (Continuous.prodMk_left s)).pow 2).intervalIntegrable y (y + L)
    rw [show (∫ x in y..(y + L), G' s x) + 2 * lam * Hx s =
        ∫ x in y..(y + L), (G' s x + 2 * lam * dirD (1, 0) u (x, s) ^ 2) by
          simp only [Hx]; rw [← intervalIntegral.integral_const_mul,
            ← intervalIntegral.integral_add hiG' (hiHx.const_mul (2 * lam))],
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith)
        (fun x _ ↦ (hQ_deriv x).continuousAt.continuousWithinAt)
        (fun x _ ↦ hQ_deriv x) (hiG'.add (hiHx.const_mul (2 * lam)))]
    simp only [Q, hper y s hsT, hp_ux y s hsT, hp_uxt y, sub_self]
  have hprim : Continuous (fun s ↦ ∫ r in (0 : ℝ)..s, Hx r) :=
    intervalIntegral.continuous_primitive hHx.intervalIntegrable 0
  have hE_cont : ContinuousOn Efun (Set.Icc 0 t) := fun s _ ↦
    ((hdG s).continuousAt.add (hprim.continuousAt.const_mul (2 * lam))).continuousWithinAt
  obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope Efun (fun _ ↦ 0) ht_pos hE_cont hE_deriv
  rw [hE_eq t, hE_eq 0]
  linarith [(div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr ht_pos.ne')]

/-! ### Manufactured and solitary-wave benchmark properties -/

/-- Smoothness of the manufactured exact solution $u(x, t) = e^t \sin(\pi x)$. -/
theorem contDiff_exm1ExactSolution : ContDiff ℝ ⊤ exm1ExactSolution := by
  rw [exm1ExactSolution_def]; exact (Real.contDiff_exp.comp contDiff_snd).mul
    (Real.contDiff_sin.comp (contDiff_const.mul contDiff_fst))

/-- Smoothness of the manufactured source term `exm1Source μ lam`. -/
theorem contDiff_exm1Source (μ lam : ℝ) : ContDiff ℝ ⊤ (exm1Source μ lam) := by
  rw [exm1Source_def]; exact (((contDiff_const.mul (Real.contDiff_exp.comp contDiff_snd)).mul
      (Real.contDiff_sin.comp (contDiff_const.mul contDiff_fst))).add
    ((contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_snd))).mul
      (Real.contDiff_sin.comp (contDiff_const.mul contDiff_fst)))).add
    ((contDiff_const.mul (Real.contDiff_exp.comp contDiff_snd)).mul
      (Real.contDiff_cos.comp (contDiff_const.mul contDiff_fst)))

private theorem hasDerivAt_exm1_x (x t : ℝ) : HasDerivAt (fun ξ ↦ exm1ExactSolution (ξ, t))
    (Real.pi * Real.exp t * Real.cos (Real.pi * x)) x := by
  have hlin : HasDerivAt (fun ξ : ℝ ↦ Real.pi * ξ) Real.pi x := by
    simpa using (hasDerivAt_id x).const_mul Real.pi
  convert ((Real.hasDerivAt_sin (Real.pi * x)).comp x hlin).const_mul (Real.exp t) using 1
  · ext ξ; exact exm1ExactSolution_apply ξ t
  · ring
private theorem partialXX_exm1 (x t : ℝ) :
    partialXX exm1ExactSolution x t = -Real.pi ^ 2 * Real.exp t * Real.sin (Real.pi * x) := by
  rw [partialXX_apply, iteratedDeriv_succ, iteratedDeriv_one, show deriv
    (fun ξ ↦ exm1ExactSolution (ξ, t)) = _ from funext fun ξ ↦ (hasDerivAt_exm1_x ξ t).deriv]
  have hlin : HasDerivAt (fun ξ : ℝ ↦ Real.pi * ξ) Real.pi x := by
    simpa using (hasDerivAt_id x).const_mul Real.pi
  have hcos : HasDerivAt (fun ξ : ℝ ↦ Real.cos (Real.pi * ξ))
      (-Real.sin (Real.pi * x) * Real.pi) x := (Real.hasDerivAt_cos (Real.pi * x)).comp x hlin
  convert (hcos.const_mul (Real.pi * Real.exp t)).deriv using 1; ring

/-- The manufactured solution $u(x, t) = e^t \sin(\pi x)$ solves the periodic BBMB problem. -/
theorem isBBMBSolutionWithSource_exm1 (μ lam T : ℝ) :
    IsBBMBSolutionWithSource μ lam 2 T (fun x ↦ Real.sin (Real.pi * x))
      (exm1Source μ lam) exm1ExactSolution := by
  rw [isBBMBSolutionWithSource_iff]
  refine ⟨fun x t _ ↦ ?_, fun x t _ ↦ ?_, fun x ↦ by simp [exm1ExactSolution_apply]⟩
  · have hux := (partialX_apply _ x t).trans (hasDerivAt_exm1_x x t).deriv
    have hut : partialT exm1ExactSolution x t = Real.exp t * Real.sin (Real.pi * x) := by
      rw [partialT_apply, (funext (fun τ ↦ exm1ExactSolution_apply x τ) : _ = _)]
      exact ((Real.hasDerivAt_exp t).mul_const (Real.sin (Real.pi * x))).deriv
    have huxxt : partialXXT exm1ExactSolution x t =
        -Real.pi ^ 2 * (Real.exp t * Real.sin (Real.pi * x)) := by
      rw [partialXXT_apply, show (fun τ ↦ partialXX exm1ExactSolution x τ) =
        fun τ ↦ -Real.pi ^ 2 * (Real.exp τ * Real.sin (Real.pi * x)) from
          funext fun τ ↦ by rw [partialXX_exm1]; ring]
      exact (((Real.hasDerivAt_exp t).mul_const (Real.sin (Real.pi * x))).const_mul _).deriv
    rw [bbmbOperator_apply, hut, huxxt, hux, partialXX_exm1, exm1ExactSolution_apply,
      exm1Source_apply, show 2 * t = t + t by ring, Real.exp_add,
      show 2 * Real.pi * x = 2 * (Real.pi * x) by ring, Real.sin_two_mul]; ring
  · rw [exm1ExactSolution_apply, exm1ExactSolution_apply,
      show Real.pi * (x + 2) = Real.pi * x + 2 * Real.pi by ring, Real.sin_add_two_pi]

/-- The manufactured pair $(u, u_{xx})$ satisfies the order-reduced periodic BBMB system. -/
theorem isBBMBSystemWithSource_exm1 (μ lam T : ℝ) :
    IsBBMBSystemWithSource μ lam 2 T (fun x ↦ Real.sin (Real.pi * x)) (exm1Source μ lam)
      exm1ExactSolution (fun xt ↦ partialXX exm1ExactSolution xt.1 xt.2) := by
  have hsol := (isBBMBSolutionWithSource_iff _ _ _ _ _ _ _).mp
    (isBBMBSolutionWithSource_exm1 μ lam T)
  rw [isBBMBSystemWithSource_iff]; refine ⟨fun x t ht ↦ ?_, fun _ _ _ ↦ rfl, hsol.2.1, hsol.2.2⟩
  simpa [bbmbOperator_apply, partialXXT_apply, partialT_apply] using hsol.1 x t ht

/-- The manufactured benchmark solution `exm1ExactSolution` is non-constant at $t = 0$. -/
theorem exm1ExactSolution_nonconstant :
    ∃ x₁ x₂ : ℝ, exm1ExactSolution (x₁, 0) ≠ exm1ExactSolution (x₂, 0) := by
  refine ⟨0, 1 / 2, ?_⟩; rw [exm1ExactSolution_apply, exm1ExactSolution_apply,
    show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring]; simp

/-- Smoothness of the solitary-wave-type initial profile `exm2Initial`. -/
theorem contDiff_exm2Initial : ContDiff ℝ ⊤ exm2Initial := by
  rw [exm2Initial_def]; exact contDiff_const.mul
    (((Real.contDiff_cosh.comp (contDiff_id.div_const 3)).inv
      fun x ↦ (Real.cosh_pos (x / 3)).ne').pow 2)

/-- Strict positivity of the solitary-wave-type initial profile `exm2Initial`. -/
theorem exm2Initial_pos (x : ℝ) : 0 < exm2Initial x := by
  rw [exm2Initial_apply]; have := Real.cosh_pos (x / 3); positivity

/-- Spatial evenness of the solitary-wave-type initial profile `exm2Initial`. -/
theorem exm2Initial_even (x : ℝ) : exm2Initial (-x) = exm2Initial x := by
  rw [exm2Initial_apply, exm2Initial_apply, neg_div, Real.cosh_neg]

/-- Peak value of the solitary-wave-type initial profile `exm2Initial` at the origin. -/
theorem exm2Initial_zero : exm2Initial 0 = Real.sqrt 6 / 3 := by simp [exm2Initial_apply]

/-- Global upper bound `exm2Initial x ≤ exm2Initial 0` attained at $x = 0$. -/
theorem exm2Initial_le_zero (x : ℝ) : exm2Initial x ≤ exm2Initial 0 := by
  rw [exm2Initial_apply, exm2Initial_zero]
  have h1 : (Real.cosh (x / 3))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_cosh (x / 3))
  have h0 : 0 ≤ (Real.cosh (x / 3))⁻¹ := inv_nonneg.mpr (Real.cosh_pos (x / 3)).le
  nlinarith [Real.sqrt_nonneg 6, show (Real.cosh (x / 3))⁻¹ ^ 2 ≤ 1 by nlinarith]

/-! ### Weighted Fourier $\ell^1$ Banach ODE and smooth periodic BBMB solutions -/

private abbrev FL1 : Type := lp (fun _ : ℤ ↦ ℂ) 1
private noncomputable abbrev kwI (ω : ℝ) (k : ℤ) : ℂ := ((k : ℝ) * ω : ℝ) * Complex.I
private def fWt (k : ℤ) : ℝ := (1 + |(k : ℝ)|) ^ 9
private theorem one_le_fWt (k : ℤ) : 1 ≤ fWt k :=
  one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _))
private theorem fWt_pos (k : ℤ) : 0 < fWt k := lt_of_lt_of_le zero_lt_one (one_le_fWt k)
private theorem fWt_ne_zero (k : ℤ) : (fWt k : ℂ) ≠ 0 := mod_cast (fWt_pos k).ne'
private theorem fWt_neg (k : ℤ) : fWt (-k) = fWt k := by simp [fWt]
private theorem fWt_ratio_le (k j : ℤ) : fWt k / (fWt j * fWt (k - j)) ≤ 1 := by
  refine div_le_one_of_le₀ ?_ (mul_pos (fWt_pos j) (fWt_pos (k - j))).le
  have hadd : fWt (j + (k - j)) ≤ fWt j * fWt (k - j) := by
    simp only [fWt, Int.cast_add, ← mul_pow]; refine pow_le_pow_left₀ (by positivity) ?_ 9
    linarith [abs_add_le (j : ℝ) ((k - j : ℤ) : ℝ),
      mul_nonneg (abs_nonneg (j : ℝ)) (abs_nonneg ((k - j : ℤ) : ℝ))]
  simpa [add_sub_cancel] using hadd
private theorem summable_inv_sq : Summable fun k : ℤ ↦ 1 / (1 + |(k : ℝ)|) ^ 2 := by
  have hnat : Summable (fun n : ℕ ↦ 1 / (1 + |((n : ℤ) : ℝ)|) ^ 2) :=
    ((summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr one_lt_two)).congr fun n ↦ by
      rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n), Nat.cast_add, Nat.cast_one,
        add_comm, one_div]
  exact summable_int_iff_summable_nat_and_neg.mpr ⟨hnat, hnat.congr fun n ↦ by simp⟩
private theorem summable_norm_l1 (c : FL1) : Summable (fun k : ℤ ↦ ‖c k‖) := by
  simpa using (lp.memℓp c).summable zero_lt_one
private theorem tsum_norm_l1 (c : FL1) : (∑' k : ℤ, ‖c k‖) = ‖c‖ := by
  simpa using (lp.norm_rpow_eq_tsum zero_lt_one c).symm
private noncomputable def hermInv : FL1 →L[ℝ] FL1 :=
  LinearMap.mkContinuous
    { toFun c := ⟨fun k ↦ conj (c (-k)), memℓp_gen (p := 1) <|
        (((Equiv.neg ℤ).summable_iff (f := fun k ↦ ‖c k‖)).mpr (summable_norm_l1 c)).congr
          fun k ↦ by simp⟩
      map_add' c d := lp.ext <| funext fun k ↦ by
        change conj ((c + d) (-k)) = conj (c (-k)) + conj (d (-k)); simp
      map_smul' r c := lp.ext <| funext fun k ↦ by
        change conj ((r • c) (-k)) = r • conj (c (-k)); simp }
    1 fun c ↦ lp.norm_le_of_tsum_le zero_lt_one (by positivity) <| by
      simpa using (((Equiv.neg ℤ).tsum_eq (fun k : ℤ ↦ ‖c k‖)).trans (tsum_norm_l1 c)).le
private theorem hermInv_apply (c : FL1) (k : ℤ) : hermInv c k = conj (c (-k)) := by rfl
private theorem hermInv_invol (c : FL1) : hermInv (hermInv c) = c :=
  lp.ext (funext fun k ↦ by simp [hermInv_apply])
private noncomputable def HermSub : Submodule ℝ FL1 :=
  LinearMap.ker (hermInv.toLinearMap - LinearMap.id)
private theorem mem_hermSub_iff {c : FL1} : c ∈ HermSub ↔ hermInv c = c := by
  simp [HermSub, LinearMap.mem_ker, sub_eq_zero]
private local instance instCompleteSpaceHermSub : CompleteSpace HermSub := by
  have hclosed : IsClosed (HermSub : Set FL1) := by
    rw [show (HermSub : Set FL1) = {c | hermInv c = c} by ext; exact mem_hermSub_iff]
    exact isClosed_eq hermInv.continuous continuous_id
  exact hclosed.completeSpace_coe
private noncomputable def hermProj : FL1 →L[ℝ] HermSub :=
  let P₀ : FL1 →L[ℝ] FL1 := (2⁻¹ : ℝ) • (ContinuousLinearMap.id ℝ _ + hermInv)
  LinearMap.mkContinuous
    { toFun c := ⟨P₀ c, mem_hermSub_iff.mpr <| by
        simp [P₀, map_smul, map_add, hermInv_invol, add_comm]⟩
      map_add' c d := by ext1; exact P₀.map_add c d
      map_smul' r c := by ext1; exact P₀.map_smul r c } ‖P₀‖ P₀.le_opNorm
private theorem coe_hermProj_of_eq {c : FL1} (hc : hermInv c = c) :
    ((hermProj c : HermSub) : FL1) = c := by
  change (2⁻¹ : ℝ) • (c + hermInv c) = c; rw [hc, ← two_smul ℝ c, smul_smul]; norm_num
private def denR (μ ω : ℝ) (k : ℤ) : ℝ := 1 + μ * (k : ℝ) ^ 2 * ω ^ 2
private theorem denR_pos {μ : ℝ} (hμ : 0 < μ) (ω : ℝ) (k : ℤ) : 0 < denR μ ω k := by
  simp only [denR]; positivity
private theorem denR_neg (μ ω : ℝ) (k : ℤ) : denR μ ω (-k) = denR μ ω k := by simp [denR]
private theorem abs_mul_le_denR {μ : ℝ} (hμ : 0 < μ) (ω : ℝ) (k : ℤ) :
    |(k : ℝ)| * ω ≤ (1 + 1 / μ) * denR μ ω k := by
  let y : ℝ := |(k : ℝ)| * ω; have hc : (1 / μ) * (μ * y ^ 2) = y ^ 2 := by field_simp [hμ.ne']
  rw [show denR μ ω k = 1 + μ * y ^ 2 by simp [denR, y, mul_pow, sq_abs, mul_assoc] ]
  nlinarith [sq_nonneg (y - 1 / 2), div_pos one_pos hμ, mul_nonneg hμ.le (sq_nonneg y)]
private noncomputable def lMult (μ lam ω : ℝ) (k : ℤ) : ℂ :=
  ((-(lam * (k : ℝ) ^ 2 * ω ^ 2) : ℝ) - kwI ω k) / (denR μ ω k : ℂ)
private noncomputable def nMult (μ ω : ℝ) (k : ℤ) : ℂ :=
  ((-((k : ℝ) * ω / (2 * denR μ ω k)) : ℝ) : ℂ) * Complex.I
private theorem norm_lMult_le {μ lam ω : ℝ} (hμ : 0 < μ) (hlam : 0 < lam) (hω : 0 ≤ ω)
    (k : ℤ) : ‖lMult μ lam ω k‖ ≤ lam / μ + 1 + 1 / μ := by
  have hd : 0 < denR μ ω k := denR_pos hμ ω k
  rw [lMult, norm_div, Complex.norm_real, Real.norm_of_nonneg hd.le, div_le_iff₀ hd]
  have hnum := norm_sub_le (((-(lam * (k : ℝ) ^ 2 * ω ^ 2) : ℝ) : ℂ)) (kwI ω k)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity), norm_mul,
    Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg hω] at hnum
  have h1 : lam * (k : ℝ) ^ 2 * ω ^ 2 ≤ (lam / μ) * denR μ ω k := by
    simp only [denR]; linarith [div_pos hlam hμ, show (lam / μ) * (μ * (k : ℝ) ^ 2 * ω ^ 2) =
      lam * (k : ℝ) ^ 2 * ω ^ 2 by field_simp [hμ.ne'] ]
  linarith [hnum, h1, abs_mul_le_denR hμ ω k]
private theorem norm_nMult_le {μ ω : ℝ} (hμ : 0 < μ) (hω : 0 ≤ ω) (k : ℤ) :
    ‖nMult μ ω k‖ ≤ 1 + 1 / μ := by
  have hd : 0 < 2 * denR μ ω k := mul_pos two_pos (denR_pos hμ ω k)
  rw [show ‖nMult μ ω k‖ = |(k : ℝ)| * ω / (2 * denR μ ω k) by
    simp [nMult, abs_of_nonneg hω, abs_of_pos (denR_pos hμ ω k)], div_le_iff₀ hd]
  linarith [mul_pos (by positivity : 0 < 1 + 1 / μ) (denR_pos hμ ω k), abs_mul_le_denR hμ ω k]
private noncomputable def linOp (μ lam ω : ℝ) (hμ : 0 < μ) (hlam : 0 < lam) (hω : 0 ≤ ω) :
    FL1 →L[ℝ] FL1 :=
  have hbd (c : FL1) (k : ℤ) : ‖lMult μ lam ω k * c k‖ ≤ (lam / μ + 1 + 1 / μ) * ‖c k‖ := by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right (norm_lMult_le hμ hlam hω k) (norm_nonneg _)
  LinearMap.mkContinuous
    { toFun c := ⟨fun k ↦ lMult μ lam ω k * c k,
        Memℓp.mono ((lp.memℓp c).norm.const_mul (lam / μ + 1 + 1 / μ)) (hbd c)⟩
      map_add' c d := lp.ext <| funext fun k ↦ by
        change lMult μ lam ω k * (c + d) k = lMult μ lam ω k * c k + _; simp [mul_add]
      map_smul' r c := lp.ext <| funext fun k ↦ by
        change lMult μ lam ω k * (r • c) k = r • (lMult μ lam ω k * c k)
        simp [Complex.real_smul, mul_left_comm] }
    (lam / μ + 1 + 1 / μ) fun c ↦ lp.norm_le_of_tsum_le zero_lt_one (by positivity) <| by
      have hd := (summable_norm_l1 c).mul_left (lam / μ + 1 + 1 / μ)
      simpa [tsum_mul_left, tsum_norm_l1] using
        (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hbd c) hd).tsum_le_tsum (hbd c) hd
private theorem linOp_apply {μ lam ω : ℝ} (hμ : 0 < μ) (hlam : 0 < lam) (hω : 0 ≤ ω)
    (c : FL1) (k : ℤ) : linOp μ lam ω hμ hlam hω c k = lMult μ lam ω k * c k := by rfl
private theorem sum_cTerm (c d : FL1) (k : ℤ) :
    Summable fun j : ℤ ↦ (c j / (fWt j : ℂ)) * (d (k - j) / (fWt (k - j) : ℂ)) := by
  refine Summable.of_norm_bounded ((summable_norm_l1 c).mul_right ‖d‖) fun j ↦ ?_
  rw [norm_mul, norm_div, norm_div, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (fWt_pos j).le, Real.norm_of_nonneg (fWt_pos _).le]
  exact mul_le_mul (div_le_self (norm_nonneg _) (one_le_fWt j))
    ((div_le_self (norm_nonneg _) (one_le_fWt (k - j))).trans
      (lp.norm_apply_le_norm one_ne_zero d (k - j)))
    (div_nonneg (norm_nonneg _) (fWt_pos _).le) (norm_nonneg _)
private noncomputable def cSeq (c d : FL1) (k : ℤ) : ℂ :=
  ∑' j : ℤ, (c j / (fWt j : ℂ)) * (d (k - j) / (fWt (k - j) : ℂ))
private theorem cSeq_comm (c d : FL1) (k : ℤ) : cSeq c d k = cSeq d c k := by
  rw [cSeq, cSeq, ← (Equiv.subLeft k).tsum_eq]; exact tsum_congr fun j ↦ by
    simp only [Equiv.subLeft_apply, show k - (k - j) = j by omega]; ring
private noncomputable def bSeq (μ ω : ℝ) (c d : FL1) (k : ℤ) : ℂ :=
  nMult μ ω k * (fWt k : ℂ) * cSeq c d k
private theorem sum_norm_bSeq_le {μ ω : ℝ} (hμ : 0 < μ) (hω : 0 ≤ ω)
    (c d : FL1) (s : Finset ℤ) : (∑ k ∈ s, ‖bSeq μ ω c d k‖) ≤ (1 + 1 / μ) * ‖c‖ * ‖d‖ := by
  have hdom (k : ℤ) : Summable (fun j : ℤ ↦ ‖c j‖ * ‖d (k - j)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (fun j ↦ mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm one_ne_zero d (k - j))
        (norm_nonneg _)) ((summable_norm_l1 c).mul_right ‖d‖)
  have hterm (k : ℤ) : ‖bSeq μ ω c d k‖ ≤ (1 + 1 / μ) * ∑' j : ℤ, ‖c j‖ * ‖d (k - j)‖ := by
    have hfw : 0 < fWt k := fWt_pos k
    have hle_j (j : ℤ) : ‖(c j / (fWt j : ℂ)) * (d (k - j) / (fWt (k - j) : ℂ))‖ ≤
        (fWt k)⁻¹ * (‖c j‖ * ‖d (k - j)‖) := by
      rw [norm_mul, norm_div, norm_div, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (fWt_pos j).le, Real.norm_of_nonneg (fWt_pos (k - j)).le,
        show ‖c j‖ / fWt j * (‖d (k - j)‖ / fWt (k - j)) = (fWt k)⁻¹ *
          ((fWt k / (fWt j * fWt (k - j))) * (‖c j‖ * ‖d (k - j)‖)) by
            field_simp [(fWt_pos j).ne', (fWt_pos (k - j)).ne', hfw.ne'] ]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (fWt_ratio_le k j)) (inv_nonneg.mpr hfw.le)
    have hconv : ‖cSeq c d k‖ ≤ (fWt k)⁻¹ * ∑' j : ℤ, ‖c j‖ * ‖d (k - j)‖ :=
      ((norm_tsum_le_tsum_norm (sum_cTerm c d k).norm).trans
        ((sum_cTerm c d k).norm.tsum_le_tsum hle_j
          ((hdom k).mul_left (fWt k)⁻¹))).trans_eq tsum_mul_left
    rw [bSeq, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hfw.le]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right (norm_nMult_le hμ hω k) hfw.le) hconv
      (norm_nonneg _) (mul_nonneg (by positivity) hfw.le)).trans_eq (by field_simp [hfw.ne'])
  calc (∑ k ∈ s, ‖bSeq μ ω c d k‖) ≤ ∑ k ∈ s, (1 + 1 / μ) * ∑' j : ℤ, ‖c j‖ * ‖d (k - j)‖ :=
      Finset.sum_le_sum fun k _ ↦ hterm k
    _ = (1 + 1 / μ) * ∑' j : ℤ, ∑ k ∈ s, ‖c j‖ * ‖d (k - j)‖ := by
        rw [← Finset.mul_sum, ← Summable.tsum_finsetSum fun k _ ↦ hdom k]
    _ ≤ (1 + 1 / μ) * ∑' j : ℤ, ‖c j‖ * ‖d‖ := by
        refine mul_le_mul_of_nonneg_left ((summable_sum fun k _ ↦ hdom k).tsum_le_tsum
          (fun j ↦ ?_) ((summable_norm_l1 c).mul_right ‖d‖)) (by positivity)
        rw [← Finset.mul_sum]; refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        have him : (∑ k ∈ s, ‖d (k - j)‖) = ∑ l ∈ s.image (fun k ↦ k - j), ‖d l‖ :=
          (Finset.sum_image (f := fun l : ℤ ↦ ‖d l‖) sub_left_injective.injOn).symm
        have hlp := lp.sum_rpow_le_norm_rpow zero_lt_one d (s.image fun k ↦ k - j)
        simp only [ENNReal.toReal_one, Real.rpow_one] at hlp; exact him.trans_le hlp
    _ = (1 + 1 / μ) * ‖c‖ * ‖d‖ := by rw [tsum_mul_right, tsum_norm_l1, mul_assoc]
private noncomputable def bilinOp (μ ω : ℝ) (hμ : 0 < μ) (hω : 0 ≤ ω) :
    FL1 →L[ℝ] FL1 →L[ℝ] FL1 := let hmk (c d : FL1) : FL1 :=
    ⟨bSeq μ ω c d, memℓp_gen' fun s ↦ by simpa using sum_norm_bSeq_le hμ hω c d s⟩
  have hcomm (c d) : hmk c d = hmk d c :=
    lp.ext (funext fun k ↦ by simp only [hmk, bSeq, cSeq_comm c d k])
  have hadd (c₁ c₂ d) : hmk (c₁ + c₂) d = hmk c₁ d + hmk c₂ d := lp.ext <| funext fun k ↦ by
    change bSeq μ ω (c₁ + c₂) d k = bSeq μ ω c₁ d k + bSeq μ ω c₂ d k
    simp only [bSeq, cSeq, lp.coeFn_add, Pi.add_apply, ← mul_add,
      ← (sum_cTerm c₁ d k).tsum_add (sum_cTerm c₂ d k)]
    exact congr_arg _ (tsum_congr fun j ↦ by ring)
  have hsmul (r : ℝ) (c d) : hmk (r • c) d = r • hmk c d := lp.ext <| funext fun k ↦ by
    change bSeq μ ω (r • c) d k = r • bSeq μ ω c d k
    have hc : cSeq (r • c) d k = (r : ℂ) * cSeq c d k := (tsum_congr fun j ↦ by
      simp only [lp.coeFn_smul, Pi.smul_apply, Complex.real_smul]; ring).trans tsum_mul_left
    simp only [bSeq, hc, Complex.real_smul]; ring
  (LinearMap.mk₂ ℝ hmk hadd hsmul (fun c d₁ d₂ ↦ by rw [hcomm, hadd, hcomm d₁, hcomm d₂])
    (fun r c d ↦ by rw [hcomm, hsmul, hcomm])).mkContinuous₂ (1 + 1 / μ) fun c d ↦
      lp.norm_le_of_forall_sum_le zero_lt_one (by positivity) fun s ↦ by
        change (∑ k ∈ s, ‖bSeq μ ω c d k‖ ^ (1 : ℝ≥0∞).toReal) ≤ _
        simpa using sum_norm_bSeq_le hμ hω c d s
private theorem bilinOp_apply {μ ω : ℝ} (hμ : 0 < μ) (hω : 0 ≤ ω) (c d : FL1) (k : ℤ) :
    bilinOp μ ω hμ hω c d k = bSeq μ ω c d k := by rfl
private theorem hermInv_bbmbVec {μ lam ω : ℝ} (hμ : 0 < μ) (hlam : 0 < lam) (hω : 0 ≤ ω)
    {c : FL1} (hc : hermInv c = c) :
    hermInv (linOp μ lam ω hμ hlam hω c + bilinOp μ ω hμ hω c c) =
      linOp μ lam ω hμ hlam hω c + bilinOp μ ω hμ hω c c := by
  have hck (j : ℤ) : conj (c j) = c (-j) := by
    simpa [hermInv_apply] using congr_arg (fun f : FL1 ↦ f (-j)) hc
  have hclin (k : ℤ) : conj (lMult μ lam ω (-k)) = lMult μ lam ω k := by
    simp [lMult, kwI, denR_neg, sub_eq_add_neg]
  have hcnl (k : ℤ) : conj (nMult μ ω (-k)) = nMult μ ω k := by
    simp only [nMult, denR_neg, Int.cast_neg, neg_mul, neg_div, neg_neg, map_mul,
      Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
  refine lp.ext (funext fun k ↦ ?_); simp only [map_add, lp.coeFn_add, Pi.add_apply,
    hermInv_apply, linOp_apply, bilinOp_apply, bSeq]; congr 1
  · rw [map_mul, hclin, hck (-k), neg_neg]
  · rw [map_mul, map_mul, hcnl, Complex.conj_ofReal, fWt_neg]; congr 1
    rw [cSeq, cSeq, Complex.conj_tsum, ← (Equiv.neg ℤ).tsum_eq]; refine tsum_congr fun j ↦ ?_
    simp only [Equiv.neg_apply, map_mul, map_div₀, Complex.conj_ofReal, hck (-j), hck (-k - -j),
      neg_neg, fWt_neg]
    rw [show -(-k - -j) = k - j by omega, show -k - -j = -(k - j) by omega, fWt_neg]
private noncomputable def modeCLM (k : ℤ) : ℂ →L[ℝ] FL1 →L[ℝ] ℂ :=
  (LinearMap.mk₂ ℝ (fun z (c : FL1) ↦ z * c k) (fun z₁ z₂ c ↦ add_mul z₁ z₂ (c k))
    (fun r z c ↦ by simp [Complex.real_smul, mul_assoc]) (fun z c d ↦ mul_add z (c k) (d k))
    (fun r z c ↦ by simp [Complex.real_smul, mul_left_comm])).mkContinuous₂ 1 fun z c ↦ by
      change ‖z * c k‖ ≤ 1 * ‖z‖ * ‖c‖; rw [one_mul, norm_mul]
      exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm one_ne_zero c k) (norm_nonneg z)
private theorem modeCLM_apply (k : ℤ) (z : ℂ) (c : FL1) : modeCLM k z c = z * c k := by rfl
private theorem norm_modeCLM_le (k : ℤ) : ‖modeCLM k‖ ≤ 1 :=
  LinearMap.mkContinuous₂_norm_le _ zero_le_one _
private noncomputable def mExp (ω : ℝ) (k : ℤ) (x : ℝ) : ℂ :=
  Complex.exp (((k : ℝ) * ω * x : ℝ) * Complex.I) / (fWt k : ℂ)
private theorem mExp_add_period {ω L₀ : ℝ} (hL₀ : ω * L₀ = 2 * Real.pi) (k : ℤ) (x : ℝ) :
    mExp ω k (x + L₀) = mExp ω k x := by simp only [mExp]; congr 1; rw [show
      (((k : ℝ) * ω * (x + L₀) : ℝ) * Complex.I) = (((k : ℝ) * ω * x : ℝ) * Complex.I) +
        (k : ℂ) * (2 * Real.pi * Complex.I) by
          rw [show (k : ℝ) * ω * (x + L₀) = (k : ℝ) * ω * x + (k : ℝ) * (ω * L₀) by ring, hL₀]
          push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
private theorem hasDerivAt_mExp (ω : ℝ) (k : ℤ) (x : ℝ) :
    HasDerivAt (mExp ω k) (kwI ω k * mExp ω k x) x := by
  have h1 := (hasDerivAt_id x).const_mul ((k : ℝ) * ω)
  have hlin : HasDerivAt (fun ξ : ℝ ↦ (((k : ℝ) * ω * ξ : ℝ) * Complex.I)) (kwI ω k) x := by
    simpa [kwI, mul_assoc] using
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x h1).mul_const Complex.I
  exact (((Complex.hasDerivAt_exp _).comp x hlin).div_const _).congr_deriv
    (by simp [mExp]; ring)
private theorem contDiff_mExp (ω : ℝ) (k : ℤ) : ContDiff ℝ ⊤ (mExp ω k) :=
  (Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp
    (contDiff_const.mul contDiff_id)).mul contDiff_const)).div_const (fWt k : ℂ)
private theorem iteratedDeriv_mExp (ω : ℝ) (k : ℤ) (r : ℕ) (x : ℝ) :
    iteratedDeriv r (mExp ω k) x = kwI ω k ^ r * mExp ω k x := by
  induction r generalizing x with
  | zero => simp
  | succ r ih => rw [iteratedDeriv_succ, (funext ih : iteratedDeriv r (mExp ω k) = _),
      ((hasDerivAt_mExp ω k x).const_mul (kwI ω k ^ r)).deriv, pow_succ]; ring
private theorem norm_pow_mExp_le {ω : ℝ} (hω : 0 ≤ ω) (k : ℤ) {r : ℕ} (hr : r ≤ 7) (x : ℝ) :
    ‖kwI ω k ^ r * mExp ω k x‖ ≤ ω ^ r * (1 / (1 + |(k : ℝ)|) ^ 2) := by
  rw [norm_mul, norm_pow, show ‖kwI ω k‖ = |(k : ℝ)| * ω by simp [kwI, abs_of_nonneg hω],
    mul_pow, mExp, norm_div, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
    Real.norm_of_nonneg (fWt_pos k).le]
  have hk : |(k : ℝ)| ^ r ≤ (1 + |(k : ℝ)|) ^ r :=
    pow_le_pow_left₀ (abs_nonneg _) (by linarith) r
  have hratio : (1 + |(k : ℝ)|) ^ r / fWt k ≤ 1 / (1 + |(k : ℝ)|) ^ 2 := by
    rw [div_le_div_iff₀ (fWt_pos k) (by positivity), one_mul, fWt, ← pow_add]
    exact pow_le_pow_right₀ (le_add_of_nonneg_right (abs_nonneg _)) (by omega)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk (pow_nonneg hω r))
    (div_pos one_pos (fWt_pos k)).le).trans ((by ring : _ = ω ^ r * ((1 + |(k : ℝ)|) ^ r /
      fWt k)).trans_le (mul_le_mul_of_nonneg_left hratio (pow_nonneg hω r)))
private noncomputable def evalCLM (ω : ℝ) (r : ℕ) (x : ℝ) : FL1 →L[ℝ] ℂ :=
  ∑' k : ℤ, modeCLM k (kwI ω k ^ r * mExp ω k x)
private theorem summable_evalCLM {ω : ℝ} (hω : 0 ≤ ω) {r : ℕ} (hr : r ≤ 7) (x : ℝ) :
    Summable fun k : ℤ ↦ modeCLM k (kwI ω k ^ r * mExp ω k x) :=
  Summable.of_norm_bounded (summable_inv_sq.mul_left (ω ^ r)) fun k ↦
    ((modeCLM k).le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _)
      (norm_modeCLM_le k)).trans (norm_pow_mExp_le hω k hr x))
private theorem evalCLM_apply {ω : ℝ} (hω : 0 ≤ ω) {r : ℕ} (hr : r ≤ 7) (x : ℝ) (c : FL1) :
    evalCLM ω r x c = ∑' k : ℤ, (kwI ω k ^ r * mExp ω k x) * c k := by
  simpa [evalCLM, modeCLM_apply] using
    (ContinuousLinearMap.apply ℝ ℂ c).map_tsum (summable_evalCLM hω hr x)
private theorem summable_eval_mul {ω : ℝ} (hω : 0 ≤ ω) {r : ℕ} (hr : r ≤ 7) (x : ℝ) (c : FL1) :
    Summable fun k : ℤ ↦ ‖(kwI ω k ^ r * mExp ω k x) * c k‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ by
      rw [norm_mul]; exact mul_le_mul (norm_pow_mExp_le hω k hr x)
        (lp.norm_apply_le_norm one_ne_zero c k) (norm_nonneg _)
        (mul_nonneg (pow_nonneg hω r) (by positivity)))
    ((summable_inv_sq.mul_left (ω ^ r)).mul_right ‖c‖)
private theorem contDiff_evalCLM_zero {ω : ℝ} (hω : 0 ≤ ω) : ContDiff ℝ 7 (evalCLM ω 0) := by
  rw [show evalCLM ω 0 = fun x ↦ ∑' k : ℤ, modeCLM k (mExp ω k x) by ext x c; simp [evalCLM] ]
  refine contDiff_tsum (v := fun (r : ℕ) (k : ℤ) ↦ ω ^ r * (1 / (1 + |(k : ℝ)|) ^ 2))
    (fun k ↦ (modeCLM k).contDiff.comp ((contDiff_mExp ω k).of_le (by simp)))
    (fun r _ ↦ summable_inv_sq.mul_left (ω ^ r)) fun r k x hr ↦ ?_
  refine ((modeCLM k).norm_iteratedFDeriv_comp_left (contDiff_mExp ω k).contDiffAt
    (le_top : (r : WithTop ℕ∞) ≤ ⊤)).trans ?_
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_mExp]
  exact (mul_le_of_le_one_left (norm_nonneg _) (norm_modeCLM_le k)).trans
    (norm_pow_mExp_le hω k (by exact_mod_cast hr) x)
private theorem hasDerivAt_evalCLM_x {ω : ℝ} (hω : 0 ≤ ω) {r : ℕ} (hr : r ≤ 6) (c : FL1)
    (x : ℝ) : HasDerivAt (fun ξ ↦ evalCLM ω r ξ c) (evalCLM ω (r + 1) x c) x := by
  have hr7 : r ≤ 7 := (by omega); have hr1 : r + 1 ≤ 7 := by omega
  let g (m : ℕ) (k : ℤ) (ξ : ℝ) : ℂ := (kwI ω k ^ m * mExp ω k ξ) * c k
  rw [show (fun ξ ↦ evalCLM ω r ξ c) = fun ξ ↦ ∑' k : ℤ, g r k ξ from
      funext fun ξ ↦ evalCLM_apply hω hr7 ξ c, evalCLM_apply hω hr1 x c]
  refine hasDerivAt_tsum (g := g r) (g' := g (r + 1))
    (u := fun k : ℤ ↦ ω ^ (r + 1) * (1 / (1 + |(k : ℝ)|) ^ 2) * ‖c‖) (y₀ := 0)
    ((summable_inv_sq.mul_left (ω ^ (r + 1))).mul_right ‖c‖) (fun k ξ ↦ ?_) (fun k ξ ↦ ?_)
    (summable_eval_mul hω hr7 0 c).of_norm x
  · convert (((hasDerivAt_mExp ω k ξ).const_mul (kwI ω k ^ r)).mul_const (c k)) using 1
    dsimp [g]; rw [pow_succ]; ring
  · dsimp [g]; rw [norm_mul]
    exact mul_le_mul (norm_pow_mExp_le hω k hr1 ξ) (lp.norm_apply_le_norm one_ne_zero c k)
      (norm_nonneg _) (mul_nonneg (pow_nonneg hω (r + 1)) (by positivity))
private theorem im_evalCLM_eq_zero {ω : ℝ} (hω : 0 ≤ ω) {r : ℕ} (hr : r ≤ 7) (x : ℝ)
    {c : FL1} (hc : hermInv c = c) : (evalCLM ω r x c).im = 0 := by
  have hck (k : ℤ) : conj (c k) = c (-k) := by
    simpa [hermInv_apply] using congr_arg (fun f : FL1 ↦ f (-k)) hc
  refine Complex.conj_eq_iff_im.mp ?_; rw [evalCLM_apply hω hr x c, Complex.conj_tsum,
    ← (Equiv.neg ℤ).tsum_eq]; refine tsum_congr fun k ↦ ?_
  have hexp : conj (mExp ω (-k) x) = mExp ω k x := by
    simp only [mExp, map_div₀, Complex.conj_ofReal, fWt_neg, ← Complex.exp_conj]; congr 2; simp
  have hkw : conj (kwI ω (-k)) = kwI ω k := by simp [kwI]
  rw [Equiv.neg_apply, map_mul, map_mul, map_pow, hkw, hexp, hck (-k), neg_neg]
private def shear : ℤ × ℤ ≃ ℤ × ℤ :=
  { toFun p := (p.1 + p.2, p.1), invFun q := (q.2, q.1 - q.2)
    left_inv p := by ext <;> simp, right_inv q := by ext <;> simp }
private theorem fourier_pde_identity {μ lam ω : ℝ} (hμ : 0 < μ) (hlam : 0 < lam) (hω : 0 ≤ ω)
    (x : ℝ) {c : FL1} (hc : hermInv c = c) :
    let v := linOp μ lam ω hμ hlam hω c + bilinOp μ ω hμ hω c c
    (evalCLM ω 0 x v).re - μ * (evalCLM ω 2 x v).re +
      (evalCLM ω 0 x c).re * (evalCLM ω 1 x c).re +
      (evalCLM ω 1 x c).re - lam * (evalCLM ω 2 x c).re = 0 := by
  intro v; have hs0v := (summable_eval_mul hω (by decide : 0 ≤ 7) x v).of_norm
  have hs2v := (summable_eval_mul hω (by decide : 2 ≤ 7) x v).of_norm
  have hsq (k : ℤ) : kwI ω k ^ 2 = -(((k : ℝ) ^ 2 * ω ^ 2 : ℝ) : ℂ) := by
    simp only [kwI, mul_pow, Complex.I_sq, Complex.ofReal_mul, Complex.ofReal_pow]; ring
  let fm (r : ℕ) (j : ℤ) : ℂ := (kwI ω j ^ r * mExp ω j x) * c j
  let flin (k : ℤ) : ℂ := (lam : ℂ) * fm 2 k - fm 1 k
  let fnl (k : ℤ) : ℂ :=
    (-kwI ω k / 2) * Complex.exp (((k : ℝ) * ω * x : ℝ) * Complex.I) * cSeq c c k
  have hftot (k : ℤ) : (kwI ω k ^ 0 * mExp ω k x) * v k -
      (μ : ℂ) * ((kwI ω k ^ 2 * mExp ω k x) * v k) = flin k + fnl k := by
    have hd_ne : (denR μ ω k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (denR_pos hμ ω k).ne'
    have hlhs : (kwI ω k ^ 0 * mExp ω k x) * v k -
        (μ : ℂ) * ((kwI ω k ^ 2 * mExp ω k x) * v k) = (denR μ ω k : ℂ) * mExp ω k x * v k := by
      rw [pow_zero, one_mul, hsq k]; simp only [denR]; push_cast; ring
    rw [hlhs]; dsimp only [flin, fm, fnl]; rw [hsq k, pow_one]
    simp only [v, kwI, lp.coeFn_add, Pi.add_apply, linOp_apply, bilinOp_apply, lMult, bSeq,
      nMult, mExp]; push_cast; field_simp [hd_ne, fWt_ne_zero k]
  have hf := summable_eval_mul hω (by decide : 0 ≤ 7) x c
  have hg := summable_eval_mul hω (by decide : 1 ≤ 7) x c
  have hs2c := (summable_eval_mul hω (by decide : 2 ≤ 7) x c).of_norm
  have hs_lin : Summable flin := (hs2c.mul_left (lam : ℂ)).sub hg.of_norm
  have hp1 := summable_mul_of_summable_norm hf hg
  have hp2 := summable_mul_of_summable_norm hg hf
  let H (p : ℤ × ℤ) : ℂ := -(2⁻¹ : ℂ) * (fm 1 p.1 * fm 0 p.2 + fm 0 p.1 * fm 1 p.2)
  have hH_tsum : (∑' p : ℤ × ℤ, H p) = -(evalCLM ω 0 x c * evalCLM ω 1 x c) := by
    simp only [H]; rw [tsum_mul_left, hp2.tsum_add hp1, ← tsum_mul_tsum_of_summable_norm hg hf,
      ← tsum_mul_tsum_of_summable_norm hf hg, ← evalCLM_apply hω (by decide) x c,
      ← evalCLM_apply hω (by decide) x c]; ring
  have hshear : Summable (H ∘ shear.symm) :=
    shear.symm.summable_iff.mpr ((hp2.add hp1).mul_left (-(2⁻¹ : ℂ)))
  have hterm (k j : ℤ) : (H ∘ shear.symm) (k, j) =
      (-kwI ω k / 2) * Complex.exp (((k : ℝ) * ω * x : ℝ) * Complex.I) *
        ((c j / (fWt j : ℂ)) * (c (k - j) / (fWt (k - j) : ℂ))) := by
    simp only [Function.comp_apply, H, shear, Equiv.coe_fn_symm_mk, fm, kwI, pow_zero, pow_one,
      one_mul, mExp]; rw [← show Complex.exp (((j : ℝ) * ω * x : ℝ) * Complex.I) *
        Complex.exp ((((k - j : ℤ) : ℝ) * ω * x : ℝ) * Complex.I) =
        Complex.exp (((k : ℝ) * ω * x : ℝ) * Complex.I) by
          rw [← Complex.exp_add]; congr 1; push_cast; ring]
    push_cast; field_simp [fWt_ne_zero j, fWt_ne_zero (k - j)]; ring
  have hnl_tsum : (∑' k : ℤ, fnl k) = -(evalCLM ω 0 x c * evalCLM ω 1 x c) := by
    have hiter := Summable.tsum_prod' hshear fun k ↦
      ((sum_cTerm c c k).mul_left ((-kwI ω k / 2) *
        Complex.exp (((k : ℝ) * ω * x : ℝ) * Complex.I))).congr fun j ↦ (hterm k j).symm
    refine (tsum_congr fun k ↦ ?_).trans
      (hiter.symm.trans ((shear.symm.tsum_eq H).trans hH_tsum))
    dsimp only [fnl]; rw [cSeq, ← tsum_mul_left]; exact tsum_congr fun j ↦ (hterm k j).symm
  have hs_nl : Summable fnl :=
    (((hs0v.sub (hs2v.mul_left (μ : ℂ))).congr hftot).sub hs_lin).congr fun _ ↦ by ring
  have hlin_tsum : (∑' k : ℤ, flin k) = (lam : ℂ) * evalCLM ω 2 x c - evalCLM ω 1 x c := by
    dsimp only [flin, fm]; rw [(hs2c.mul_left (lam : ℂ)).tsum_sub hg.of_norm, tsum_mul_left,
      ← evalCLM_apply hω (by decide) x c, ← evalCLM_apply hω (by decide) x c]
  have hre := congr_arg Complex.re (show evalCLM ω 0 x v - (μ : ℂ) * evalCLM ω 2 x v =
      (lam : ℂ) * evalCLM ω 2 x c - evalCLM ω 1 x c - evalCLM ω 0 x c * evalCLM ω 1 x c by
    rw [evalCLM_apply hω (by decide) x v, evalCLM_apply hω (by decide) x v, ← tsum_mul_left,
      ← hs0v.tsum_sub (hs2v.mul_left (μ : ℂ)), tsum_congr hftot, hs_lin.tsum_add hs_nl,
      hlin_tsum, hnl_tsum]; ring)
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, im_evalCLM_eq_zero hω (by decide : 0 ≤ 7) x hc,
    im_evalCLM_eq_zero hω (by decide : 1 ≤ 7) x hc] at hre; linarith
private theorem evalCLM_pair {ω : ℝ} (hω : 0 ≤ ω) (x : ℝ) {c : FL1}
    (hc : ∀ k : ℤ, k ≠ 1 → k ≠ -1 → c k = 0) :
    evalCLM ω 0 x c = mExp ω 1 x * c 1 + mExp ω (-1) x * c (-1) := by
  rw [evalCLM_apply hω (by decide : 0 ≤ 7) x c,
    tsum_eq_sum (s := ({1, -1} : Finset ℤ)) fun k hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [hc k hk.1 hk.2], Finset.sum_pair (by decide : (1 : ℤ) ≠ -1)]; simp
private noncomputable def initR (A : ℝ) (k : ℤ) : ℝ :=
  if k = 1 ∨ k = -1 then A / 2 * fWt 1 else 0
private noncomputable def initL1 (A : ℝ) : FL1 := ⟨fun k : ℤ ↦ (initR A k : ℂ),
  (memℓp_zero <| (({1, -1} : Finset ℤ) : Set ℤ).toFinite.subset fun k hk ↦ by
    simp only [Set.mem_ofPred_eq, ne_eq, Complex.ofReal_eq_zero, initR, ite_eq_right_iff,
      Classical.not_forall] at hk; simpa using hk.1).of_exponent_ge zero_le⟩
private theorem initL1_apply (A : ℝ) (k : ℤ) : initL1 A k = (initR A k : ℂ) := by rfl
private theorem hermInv_initL1 (A : ℝ) : hermInv (initL1 A) = initL1 A :=
  lp.ext <| funext fun k ↦ by
    simp only [hermInv_apply, initL1_apply, Complex.conj_ofReal, initR]
    exact congr_arg Complex.ofReal
      (if_congr (by omega : (-k = 1 ∨ -k = -1) ↔ (k = 1 ∨ k = -1)) rfl rfl)
private theorem evalCLM_initL1_re {ω : ℝ} (hω : 0 ≤ ω) (A x : ℝ) :
    (evalCLM ω 0 x (initL1 A)).re = A * Real.cos (ω * x) := by
  rw [evalCLM_pair hω x fun k hk1 hk2 ↦ by simp [initL1_apply, initR, hk1, hk2] ]
  have hc (z w) : z / (fWt 1 : ℂ) * (w * (fWt 1 : ℂ)) = w * z := by field_simp [fWt_ne_zero 1]
  simp only [initL1_apply, initR, true_or, or_true, ↓reduceIte, mExp, fWt_neg, Int.cast_one,
    Int.cast_neg, one_mul, neg_one_mul]; rw [Complex.ofReal_mul (A / 2), hc, hc]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.exp_ofReal_mul_I_re, show -ω * x = -(ω * x) by ring, Real.cos_neg]; ring
private theorem init_dt_L {μ lam L : ℝ} (hμ : 0 < μ) (hlam : 0 < lam)
    (hL : 0 < L) (m : ℕ) (A : ℝ) : let ω := 2 * Real.pi * (m : ℝ) / L
    have hω : 0 ≤ ω := by positivity
    (evalCLM ω 0 L (linOp μ lam ω hμ hlam hω (initL1 A) +
      bilinOp μ ω hμ hω (initL1 A) (initL1 A))).re = -(A * lam * ω ^ 2) / (1 + μ * ω ^ 2) := by
  intro ω hω; rw [map_add, Complex.add_re]
  have hmodeL (k : ℤ) : mExp ω k L = 1 / (fWt k : ℂ) := by simp only [mExp]; congr 1; rw [show
    (((k : ℝ) * ω * L : ℝ) * Complex.I) = ((k * (m : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
      have hωL : ω * L = 2 * Real.pi * (m : ℝ) := by dsimp [ω]; field_simp [hL.ne']
      rw [show (k : ℝ) * ω * L = (k : ℝ) * (ω * L) by ring, hωL]; push_cast; ring,
    Complex.exp_int_mul_two_pi_mul_I]
  have hlin_part : (evalCLM ω 0 L (linOp μ lam ω hμ hlam hω (initL1 A))).re =
      -(A * lam * ω ^ 2) / (1 + μ * ω ^ 2) := by
    rw [evalCLM_pair hω L fun k hk1 hk2 ↦ by simp [linOp_apply, initL1_apply, initR, hk1, hk2] ]
    have hd_ne : ((1 + μ * ω ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by positivity : (0 : ℝ) < 1 + μ * ω ^ 2).ne'
    simp only [hmodeL, linOp_apply, initL1_apply, initR, true_or, or_true, ↓reduceIte, fWt_neg,
      lMult, kwI, denR, Int.cast_one, Int.cast_neg, one_pow, even_two.neg_pow, one_mul,
      neg_one_mul]; rw [← Complex.ofReal_re (-(A * lam * ω ^ 2) / (1 + μ * ω ^ 2))]
    congr 1; push_cast; field_simp [fWt_ne_zero 1, hd_ne]; ring
  have hnl_part : (evalCLM ω 0 L (bilinOp μ ω hμ hω (initL1 A) (initL1 A))).re = 0 := by
    rw [evalCLM_apply hω (by decide : 0 ≤ 7) L,
      Complex.re_tsum (summable_eval_mul hω (by decide : 0 ≤ 7) L _).of_norm]
    convert tsum_zero with k
    have hp : 1 / (fWt k : ℂ) * (nMult μ ω k * (fWt k : ℂ) * cSeq (initL1 A) (initL1 A) k) =
        nMult μ ω k * cSeq (initL1 A) (initL1 A) k := by field_simp [fWt_ne_zero k]
    rw [pow_zero, one_mul, hmodeL k, bilinOp_apply, bSeq, hp]
    have hconv_im : (cSeq (initL1 A) (initL1 A) k).im = 0 := by
      rw [cSeq, Complex.im_tsum (sum_cTerm (initL1 A) (initL1 A) k)]
      convert tsum_zero with j; simp [initL1_apply, ← Complex.ofReal_div, ← Complex.ofReal_mul]
    simp only [nMult, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, hconv_im]; ring
  rw [hlin_part, hnl_part, add_zero]

/-- Existence of a local-in-time $C^7$ periodic classical solution of the homogeneous BBMB
equation and its order-reduced system for initial data $x \mapsto A \cos(2\pi m x / L)$. -/
theorem exists_nonconstant_periodic_bbmbSolution {μ lam L : ℝ} (hμ : 0 < μ) (hlam : 0 < lam)
    (hL : 0 < L) {m : ℕ} (hm : 1 ≤ m) (A : ℝ) :
    ∃ T > (0 : ℝ), ∃ u : ℝ × ℝ → ℝ, ContDiff ℝ 7 u ∧
      IsBBMBSolution μ lam L T (fun x ↦ A * Real.cos (2 * Real.pi * (m : ℝ) * x / L)) u ∧
      IsBBMBSystemSolution μ lam L T (fun x ↦ A * Real.cos (2 * Real.pi * (m : ℝ) * x / L))
        u (fun xt ↦ partialXX u xt.1 xt.2) ∧ (∀ x t : ℝ, u (x + L / (m : ℝ), t) = u (x, t)) ∧
      partialT u L 0 = -(A * lam * (2 * Real.pi * (m : ℝ) / L) ^ 2) /
        (1 + μ * (2 * Real.pi * (m : ℝ) / L) ^ 2) ∧
      (A ≠ 0 → ∃ x₁ x₂ : ℝ, u (x₁, 0) ≠ u (x₂, 0)) := by
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  let ω : ℝ := 2 * Real.pi * (m : ℝ) / L; have hω : 0 ≤ ω := by positivity
  let vecE (c : FL1) : FL1 := linOp μ lam ω hμ hlam hω c + bilinOp μ ω hμ hω c c
  have hvecE : ContDiff ℝ ⊤ vecE := (linOp μ lam ω hμ hlam hω).contDiff.add
    (((bilinOp μ ω hμ hω).contDiff.comp contDiff_id).clm_apply contDiff_id)
  let vecH (h : HermSub) : HermSub := hermProj (vecE (HermSub.subtypeL h))
  have hvH : ContDiff ℝ ⊤ vecH := hermProj.contDiff.comp (hvecE.comp HermSub.subtypeL.contDiff)
  let h₀ : HermSub := ⟨initL1 A, mem_hermSub_iff.mpr (hermInv_initL1 A)⟩
  obtain ⟨α, hα0, ε, hε, hdα⟩ := ((hvH.of_le (by simp)).contDiffAt (x := h₀))
    |>.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  have hα_Icc : ContDiffOn ℝ (⊤ : ℕ∞) α (Set.Icc (-(ε / 2)) (ε / 2)) :=
    ODE.contDiffOn_enat_Icc_of_hasDerivWithinAt (f := fun _ y ↦ vecH y) (u := Set.univ)
      (((hvH.of_le (by simp)).comp contDiff_snd).contDiffOn)
      (fun t ht ↦ (hdα t ⟨by linarith [ht.1], by linarith [ht.2]⟩).hasDerivWithinAt)
      (mapsTo_univ _ _)
  let bump : ContDiffBump (0 : ℝ) := ⟨ε / 4, ε / 3, by linarith, by linarith⟩
  let γH (t : ℝ) : HermSub := bump t • α t; have hγH : ContDiff ℝ (⊤ : ℕ∞) γH := by
    rw [contDiff_iff_contDiffAt]; intro t; by_cases ht1 : |t| < ε / 2
    · obtain ⟨hl, hr⟩ := abs_lt.mp ht1
      exact bump.contDiffAt.smul ((hα_Icc t ⟨hl.le, hr.le⟩).contDiffAt (Icc_mem_nhds hl hr))
    · refine contDiffAt_const (c := (0 : HermSub)).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds
        (by linarith [not_lt.mp ht1] : ε / 3 < |t|)] with s hs
      have hsupp : s ∉ Function.support bump := by
        rw [bump.support_eq, Metric.mem_ball, Real.dist_eq, sub_zero]; exact not_lt.mpr hs.le
      simp only [γH, Function.notMem_support.mp hsupp, zero_smul]
  let γE (t : ℝ) : FL1 := HermSub.subtypeL (γH t)
  have hγH_eq {s : ℝ} (hs : |s| ≤ ε / 4) : γH s = α s := by
    simp [γH, bump.one_of_mem_closedBall (by simpa [Real.dist_eq] using hs)]
  have hγ0 : γE 0 = initL1 A := by simp [γE, hγH_eq (by rw [abs_zero]; positivity), hα0, h₀]
  have hγh (t : ℝ) : hermInv (γE t) = γE t := mem_hermSub_iff.mp (γH t).2
  have hdγ : ∀ t ∈ Set.Icc 0 (ε / 5), HasDerivAt γE (vecE (γE t)) t := fun t ht ↦ by
    have ht4 : |t| < ε / 4 := by rw [abs_of_nonneg ht.1]; linarith [ht.2]
    have hev : γH =ᶠ[𝓝 t] α := by
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds ht4] with _ hs
      exact hγH_eq hs.le
    have hdH := (hdα t ⟨by linarith [ht.1], by linarith [ht.2]⟩).congr_of_eventuallyEq hev
    rw [← hγH_eq ht4.le] at hdH
    exact (HermSub.subtypeL.hasFDerivAt.comp_hasDerivAt t hdH).congr_deriv
      (coe_hermProj_of_eq (hermInv_bbmbVec hμ hlam hω (hγh t)))
  let u (xt : ℝ × ℝ) : ℝ := (evalCLM ω 0 xt.1 (γE xt.2)).re
  have hu7 : ContDiff ℝ 7 u := Complex.reCLM.contDiff.comp
    (((contDiff_evalCLM_zero hω).comp contDiff_fst).clm_apply
      (((HermSub.subtypeL.contDiff.comp hγH).of_le (by simp)).comp contDiff_snd))
  have hdx (r : ℕ) (hr : r ≤ 6) (x t : ℝ) :
      deriv (fun ξ ↦ (evalCLM ω r ξ (γE t)).re) x = (evalCLM ω (r + 1) x (γE t)).re :=
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_evalCLM_x hω hr (γE t) x)).deriv
  have hdt (r : ℕ) (x : ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 (ε / 5)) :
      deriv (fun τ ↦ (evalCLM ω r x (γE τ)).re) t = (evalCLM ω r x (vecE (γE t))).re :=
    ((Complex.reCLM.comp (evalCLM ω r x)).hasFDerivAt.comp_hasDerivAt t (hdγ t ht)).deriv
  have hu_xx (x t : ℝ) : partialXX u x t = (evalCLM ω 2 x (γE t)).re := by
    rw [partialXX_apply, iteratedDeriv_succ, iteratedDeriv_one,
      (funext (hdx 0 (by decide) · t) : deriv (fun ξ ↦ u (ξ, t)) = _)]
    exact hdx 1 (by decide) x t
  have hper_m (x t : ℝ) : u (x + L / (m : ℝ), t) = u (x, t) := by
    have hωL₀ : ω * (L / (m : ℝ)) = 2 * Real.pi := by dsimp [ω]; field_simp [hL.ne', hm0.ne']
    simp only [u, evalCLM_apply hω (by decide : 0 ≤ 7) _ (γE t)]
    congr 1; exact tsum_congr fun k ↦ by rw [mExp_add_period hωL₀]
  have hperL (x t : ℝ) : u (x + L, t) = u (x, t) := by
    have hiter (j : ℕ) : u (x + (j : ℝ) * (L / (m : ℝ)), t) = u (x, t) := by induction j with
      | zero => simp
      | succ j ih => rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, hper_m, ih]
    simpa [mul_div_cancel₀ L hm0.ne'] using hiter m
  have hu_init (x : ℝ) : u (x, 0) = A * Real.cos (2 * Real.pi * (m : ℝ) * x / L) := by
    dsimp only [u]; rw [hγ0, evalCLM_initL1_re hω A x]; congr 2; dsimp [ω]; ring
  have hpde (x : ℝ) : ∀ t ∈ Set.Icc 0 (ε / 5), bbmbOperator μ lam u x t = 0 := fun t ht ↦ by
    rw [bbmbOperator_apply, partialT_apply, hdt 0 x ht, partialXXT_apply,
      (funext (hu_xx x) : (fun τ ↦ partialXX u x τ) = _), hdt 2 x ht,
      partialX_apply, hdx 0 (by decide) x t, hu_xx x t]
    exact fourier_pde_identity hμ hlam hω x (hγh t)
  refine ⟨ε / 5, by positivity, u, hu7, ?_, ?_, hper_m, ?_, ?_⟩
  · rw [isBBMBSolution_iff]; exact ⟨hpde, fun x t _ ↦ hperL x t, hu_init⟩
  · rw [isBBMBSystemSolution_iff]
    refine ⟨fun x t ht ↦ ?_, fun _ _ _ ↦ rfl, fun x t _ ↦ hperL x t, hu_init⟩
    simpa [bbmbOperator_apply, partialXXT_apply, partialT_apply] using hpde x t ht
  · rw [partialT_apply, hdt _ L ⟨le_rfl, by positivity⟩, hγ0]; exact init_dt_L hμ hlam hL m A
  · intro hA; refine ⟨0, L / (2 * (m : ℝ)), ?_⟩
    rw [hu_init 0, hu_init (L / (2 * (m : ℝ))), show 2 * Real.pi * (m : ℝ) *
      (L / (2 * (m : ℝ))) / L = Real.pi by field_simp [hL.ne', hm0.ne'],
      mul_zero, zero_div, Real.cos_zero, mul_one, Real.cos_pi, mul_neg_one]
    intro h; exact hA (by linarith)

end Papers.arxiv_2601_00193
