module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, Arne Decadt, Yanni Dong, Tao
   Hu, Quanyu Tang, "On the maximum product of distances of diameter $2$ point sets",
   arXiv:2603.07088, https://arxiv.org/abs/2603.07088. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_07088.Defs
public import Papers.arxiv_2603_07088.PerturbedPolygon
public import Papers.arxiv_2603_07088.FourierKernel
public import Papers.arxiv_2603_07088.FourierFejer
public import PaperLib.NumberTheory.Harmonic.OddHarmonic
public import Mathlib.Data.EReal.Basic

import PaperLib.NumberTheory.Harmonic.OddZetaBound
import PaperLib.Statistics.Nonparametric.MultidimensionalFejerKernel.Basic
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Fourier Evaluation of `J` and Main Uniform Even-`n` Lower Bound

Formalizes Sections 4–5 of Appendix D (`app:comp_J`), the evaluation of the continuum constant
`JConst`, and Theorem `thm:main_unifom_even_n_1` of `arXiv:2603.07088`:

1. General Fourier-series formula for `bQuad` (`lem:JFourier`) via Fejér approximation and
   dominated convergence, and application to `JConst`.
2. Exact closed form `JConst = 1 / 3 - 84 * (riemannZeta 3).re / Real.pi ^ 4 < 0` (`lem:Jvalue`),
   and the main uniform asymptotic lower bound for even `n` (`thm:main_unifom_even_n_1`).

## Main declarations

- `Papers.arxiv_2603_07088.rhoKernel`, `bQuad`, `bQuad_eq_tsum`, `re_bQuad_eq_tsum_ofReal`,
  `JConst_eq_tsum`: Parseval-type evaluation via Fejér means and dominated convergence
- `Papers.arxiv_2603_07088.JConst_eq`, `JConst_neg`: closed-form value and negativity of `JConst`
- `Papers.arxiv_2603_07088.tendsto_normalizedDiscProd_pertConfig`,
  `exp_seven_div_twentyFour_zeta3_sub_gt_one`, `liminf_even_normalizedDeltaMax_ge`:
  main uniform asymptotic lower bound for even `n`

## Source correspondence

- `paper.tex`, `arXiv:2603.07088`:
  - Appendix D (`lem:JFourier`, `lem:Jvalue`)
  - Section 1 / Section 5 (`thm:main_unifom_even_n_1`)

## Formalization Notes

None.
-/

public section

open Filter Set Finset Complex Real
open scoped Topology BigOperators

namespace Papers.arxiv_2603_07088

/-! ### 1. General `lem:JFourier` and Concrete Evaluation for `gPerturb` -/

/-- The general continuum difference quotient $\rho_f(x, y) = \frac{f(x) - f(y)}{e^{ix} - e^{iy}}$
(set to `0` when $d(x, y) = 0$). -/
noncomputable def rhoKernel (f : ℝ → ℂ) (x y : ℝ) : ℂ :=
  if circDist x y = 0 then 0
  else (f x - f y) / (Complex.exp ((x : ℂ) * Complex.I) - Complex.exp ((y : ℂ) * Complex.I))

theorem rhoKernel_def (f : ℝ → ℂ) (x y : ℝ) :
    rhoKernel f x y =
      if circDist x y = 0 then 0
      else (f x - f y) /
        (Complex.exp ((x : ℂ) * Complex.I) - Complex.exp ((y : ℂ) * Complex.I)) := by rfl

/-- The quadratic integral functional
$B(f) = \frac{1}{4\pi^2} \int_0^{2\pi} \int_0^{2\pi} \rho_f(x, y)^2\,dx\,dy$. -/
noncomputable def bQuad (f : ℝ → ℂ) : ℂ :=
  (1 / (4 * Real.pi ^ 2 : ℂ)) *
    ∫ y in (0 : ℝ)..(2 * Real.pi), ∫ x in (0 : ℝ)..(2 * Real.pi), (rhoKernel f x y) ^ 2

theorem bQuad_def (f : ℝ → ℂ) :
    bQuad f = (1 / (4 * Real.pi ^ 2 : ℂ)) *
      ∫ y in (0 : ℝ)..(2 * Real.pi), ∫ x in (0 : ℝ)..(2 * Real.pi), (rhoKernel f x y) ^ 2 := by
  rfl

private theorem norm_rhoKernel_le {f : ℝ → ℂ} {L : ℝ}
    (hf : ∀ x y : ℝ, ‖f x - f y‖ ≤ L * circDist x y) (x y : ℝ) :
    ‖rhoKernel f x y‖ ≤ (Real.pi / 2) * L := by
  have hL : 0 ≤ L := nonneg_of_circDist_lip hf
  rw [rhoKernel_def]
  split_ifs with hcd
  · rw [norm_zero]; positivity
  · exact norm_sub_div_exp_le_of_lip hf (lt_of_le_of_ne (circDist_nonneg x y) (Ne.symm hcd))

private theorem fourierCoeff_of_hasSum {f : ℝ → ℂ} {a : ℤ → ℂ}
    (hsum : ∀ x : ℝ,
      HasSum (fun j : ℤ ↦ a j * Complex.exp ((j : ℂ) * (x : ℂ) * Complex.I)) (f x))
    (ha_norm : Summable (fun j : ℤ ↦ ‖a j‖)) (k : ℤ) :
    (1 / (2 * Real.pi) : ℂ) * ∫ u in (0 : ℝ)..(2 * Real.pi),
      f u * Complex.exp (-(k : ℂ) * (u : ℂ) * Complex.I) = a k := by
  let F : ℤ → ℝ → ℂ := fun j u ↦
    a j * Complex.exp (((j - k : ℤ) : ℂ) * (u : ℂ) * Complex.I)
  have hF_int : ∀ j : ℤ,
      MeasureTheory.Integrable (F j) (MeasureTheory.volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
    fun j ↦ (continuous_const.mul (continuous_exp_int_mul_I (j - k))).integrableOn_Ioc
  have hF_sum : Summable (fun j : ℤ ↦ ∫ u in Set.Ioc 0 (2 * Real.pi), ‖F j u‖) := by
    have heq : (fun j : ℤ ↦ ∫ u in Set.Ioc 0 (2 * Real.pi), ‖F j u‖) =
        fun j : ℤ ↦ 2 * Real.pi * ‖a j‖ := by
      ext j
      have hnorm : ∀ u : ℝ, ‖F j u‖ = ‖a j‖ := fun u ↦ by
        dsimp [F]; rw [norm_mul, norm_exp_int_mul_I, mul_one]
      simp_rw [hnorm, MeasureTheory.setIntegral_const, smul_eq_mul,
        Real.volume_real_Ioc_of_le Real.two_pi_pos.le, sub_zero]
    rw [heq]; exact ha_norm.mul_left (2 * Real.pi)
  have htsum_pt : ∀ u : ℝ,
      f u * Complex.exp (-(k : ℂ) * (u : ℂ) * Complex.I) = ∑' j : ℤ, F j u := fun u ↦ by
    rw [← (hsum u).tsum_eq, ← tsum_mul_right]
    refine tsum_congr fun j ↦ ?_
    dsimp [F]; rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  have hint_tsum := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum
  rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
  simp_rw [htsum_pt]
  rw [← hint_tsum]
  have hterm : ∀ j : ℤ, (∫ u in Set.Ioc 0 (2 * Real.pi), F j u) =
      if j = k then (2 * Real.pi : ℂ) * a k else 0 := fun j ↦ by
    dsimp [F]
    rw [← intervalIntegral.integral_of_le Real.two_pi_pos.le,
      intervalIntegral.integral_const_mul, integral_exp_int_mul_I]
    by_cases hj : j = k
    · subst hj; simp [mul_comm]
    · have hjk : j - k ≠ 0 := sub_ne_zero.mpr hj
      simp [hj, hjk]
  simp_rw [hterm]
  rw [tsum_eq_single k (fun j hj ↦ by simp [hj])]
  simp only [↓reduceIte]
  have h2pi_ne : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  field_simp [h2pi_ne]

private theorem fejerMean_eq_sum_bartlettWeight {f : ℝ → ℂ} {a : ℤ → ℂ}
    (hsum : ∀ x : ℝ,
      HasSum (fun j : ℤ ↦ a j * Complex.exp ((j : ℂ) * (x : ℂ) * Complex.I)) (f x))
    (ha_norm : Summable (fun j : ℤ ↦ ‖a j‖)) (hf_cont : Continuous f)
    (hf_per : Function.Periodic f (2 * Real.pi)) (N : ℕ) (x : ℝ) :
    fejerMean N f x = ∑ k ∈ Finset.Icc (-((N + 1 : ℕ) : ℤ)) (N + 1),
      (PaperLib.AddCircle.bartlettWeight (N + 1) k : ℂ) * a k *
        Complex.exp ((k : ℂ) * (x : ℂ) * Complex.I) := by
  rw [fejerMean_def]
  have hker : ∀ t : ℝ,
      (PaperLib.AddCircle.fejerKernel (N + 1)
        ((t / (2 * Real.pi) : ℝ) : UnitAddCircle) : ℂ) =
      ∑ k ∈ Finset.Icc (-((N + 1 : ℕ) : ℤ)) (N + 1),
        (PaperLib.AddCircle.bartlettWeight (N + 1) k : ℂ) *
          Complex.exp ((k : ℂ) * (t : ℂ) * Complex.I) := fun t ↦ by
    rw [PaperLib.AddCircle.ofReal_fejerKernel_eq_sum_bartlettWeight]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1; rw [fourier_coe_apply]; congr 1; push_cast; field_simp [Real.pi_ne_zero]
  simp_rw [hker, Finset.mul_sum]
  have hint_k : ∀ k ∈ Finset.Icc (-((N + 1 : ℕ) : ℤ)) (N + 1),
      IntervalIntegrable (fun t : ℝ ↦ f (x - t) *
        ((PaperLib.AddCircle.bartlettWeight (N + 1) k : ℂ) *
        Complex.exp ((k : ℂ) * (t : ℂ) * Complex.I)))
      MeasureTheory.volume 0 (2 * Real.pi) := fun k _ ↦
    ((hf_cont.comp (continuous_const.sub continuous_id)).mul
      (continuous_const.mul (continuous_exp_int_mul_I k))).intervalIntegrable _ _
  rw [intervalIntegral.integral_finsetSum hint_k, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsplit : ∀ t : ℝ, f (x - t) * ((PaperLib.AddCircle.bartlettWeight (N + 1) k : ℂ) *
        Complex.exp ((k : ℂ) * (t : ℂ) * Complex.I)) =
      ((PaperLib.AddCircle.bartlettWeight (N + 1) k : ℂ) *
        Complex.exp ((k : ℂ) * (x : ℂ) * Complex.I)) *
        (f (x - t) * Complex.exp (-(k : ℂ) * ((x - t : ℝ) : ℂ) * Complex.I)) := fun t ↦ by
    have hexp : Complex.exp ((k : ℂ) * (t : ℂ) * Complex.I) =
        Complex.exp ((k : ℂ) * (x : ℂ) * Complex.I) *
          Complex.exp (-(k : ℂ) * ((x - t : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hexp]; ring
  simp_rw [hsplit, intervalIntegral.integral_const_mul]
  have hcomp := intervalIntegral.integral_comp_sub_left
    (fun u : ℝ ↦ f u * Complex.exp (-(k : ℂ) * (u : ℂ) * Complex.I)) x (a := 0) (b := 2 * Real.pi)
  have hper_g : Function.Periodic
      (fun u : ℝ ↦ f u * Complex.exp (-(k : ℂ) * (u : ℂ) * Complex.I)) (2 * Real.pi) :=
    fun u ↦ by
      dsimp only
      rw [hf_per u]; congr 1
      rw [show -(k : ℂ) * ((u + 2 * Real.pi : ℝ) : ℂ) * Complex.I =
          -(k : ℂ) * (u : ℂ) * Complex.I + (-k : ℤ) * (2 * Real.pi * Complex.I) by
          push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hshift : ∫ u in (x - 2 * Real.pi)..x,
        f u * Complex.exp (-(k : ℂ) * (u : ℂ) * Complex.I) =
      ∫ u in (0 : ℝ)..(2 * Real.pi),
        f u * Complex.exp (-(k : ℂ) * (u : ℂ) * Complex.I) := by
    simpa [sub_add_cancel, zero_add] using hper_g.intervalIntegral_add_eq (x - 2 * Real.pi) 0
  rw [sub_zero] at hcomp
  rw [hcomp, hshift, mul_left_comm (1 / (2 * Real.pi) : ℂ),
    fourierCoeff_of_hasSum hsum ha_norm k]
  ring

private theorem rhoKernel_fejerMean_eq_sum {f : ℝ → ℂ} {a : ℤ → ℂ}
    (hsum : ∀ x : ℝ,
      HasSum (fun j : ℤ ↦ a j * Complex.exp ((j : ℂ) * (x : ℂ) * Complex.I)) (f x))
    (ha_norm : Summable (fun j : ℤ ↦ ‖a j‖)) (hf_cont : Continuous f)
    (hf_per : Function.Periodic f (2 * Real.pi)) (N : ℕ) (x y : ℝ) :
    rhoKernel (fejerMean N f) x y = ∑ k ∈ Finset.Icc (-((N + 1 : ℕ) : ℤ)) (N + 1),
      ((PaperLib.AddCircle.bartlettWeight (N + 1) k : ℂ) * a k) * rkKernel k x y := by
  rw [rhoKernel_def]
  by_cases hcd : circDist x y = 0
  · have hexp := (circDist_eq_zero_iff x y).mp hcd
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcd h)]
    simp [rkKernel_def, hexp]
  · have hexp : Complex.exp ((x : ℂ) * Complex.I) ≠ Complex.exp ((y : ℂ) * Complex.I) := by
      rwa [ne_eq, ← circDist_eq_zero_iff]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcd),
      fejerMean_eq_sum_bartlettWeight hsum ha_norm hf_cont hf_per N x,
      fejerMean_eq_sum_bartlettWeight hsum ha_norm hf_cont hf_per N y,
      ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [rkKernel_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hexp)]
    ring

private theorem integral_rhoKernel_fejerMean_sq_eq {f : ℝ → ℂ} {a : ℤ → ℂ}
    (hsum : ∀ x : ℝ,
      HasSum (fun j : ℤ ↦ a j * Complex.exp ((j : ℂ) * (x : ℂ) * Complex.I)) (f x))
    (ha_norm : Summable (fun j : ℤ ↦ ‖a j‖)) (hf_cont : Continuous f)
    (hf_per : Function.Periodic f (2 * Real.pi)) (N : ℕ) (y : ℝ) :
    (∫ x in (0 : ℝ)..(2 * Real.pi), (rhoKernel (fejerMean N f) x y) ^ 2) =
      ∑ k ∈ Finset.Icc (-((N + 1 : ℕ) : ℤ)) (N + 1),
        ∑ l ∈ Finset.Icc (-((N + 1 : ℕ) : ℤ)) (N + 1),
          (((PaperLib.AddCircle.bartlettWeight (N + 1) k : ℂ) * a k) *
            ((PaperLib.AddCircle.bartlettWeight (N + 1) l : ℂ) * a l)) *
            ∫ x in (0 : ℝ)..(2 * Real.pi), rkPoly k x y * rkPoly l x y := by
  let S : Finset ℤ := Finset.Icc (-((N + 1 : ℕ) : ℤ)) (N + 1)
  let c : ℤ → ℂ := fun k ↦ (PaperLib.AddCircle.bartlettWeight (N + 1) k : ℂ) * a k
  have hsq : ∀ x : ℝ, (rhoKernel (fejerMean N f) x y) ^ 2 =
      ∑ k ∈ S, ∑ l ∈ S, (c k * c l) * (rkKernel k x y * rkKernel l x y) := fun x ↦ by
    rw [rhoKernel_fejerMean_eq_sum hsum ha_norm hf_cont hf_per N x y, sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  simp_rw [hsq]
  have hint1 : ∀ k ∈ S, IntervalIntegrable (fun x : ℝ ↦
      ∑ l ∈ S, (c k * c l) * (rkKernel k x y * rkKernel l x y))
      MeasureTheory.volume 0 (2 * Real.pi) := fun k _ ↦ by
    rw [show (fun x : ℝ ↦ ∑ l ∈ S, (c k * c l) * (rkKernel k x y * rkKernel l x y)) =
        ∑ l ∈ S, fun x : ℝ ↦ (c k * c l) * (rkKernel k x y * rkKernel l x y) by
      ext x; simp]
    exact IntervalIntegrable.sum _ fun l _ ↦ (intervalIntegrable_rkKernel_mul k l y).const_mul _
  rw [intervalIntegral.integral_finsetSum hint1]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hint2 : ∀ l ∈ S, IntervalIntegrable (fun x : ℝ ↦
      (c k * c l) * (rkKernel k x y * rkKernel l x y))
      MeasureTheory.volume 0 (2 * Real.pi) := fun l _ ↦
    (intervalIntegrable_rkKernel_mul k l y).const_mul _
  rw [intervalIntegral.integral_finsetSum hint2]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, integral_rkKernel_mul_eq_rkPoly]

private theorem bQuad_fejerMean_eq {f : ℝ → ℂ} {a : ℤ → ℂ}
    (hsum : ∀ x : ℝ,
      HasSum (fun j : ℤ ↦ a j * Complex.exp ((j : ℂ) * (x : ℂ) * Complex.I)) (f x))
    (ha_norm : Summable (fun j : ℤ ↦ ‖a j‖)) (hf_cont : Continuous f)
    (hf_per : Function.Periodic f (2 * Real.pi)) (N : ℕ) :
    bQuad (fejerMean N f) = ∑' k : ℤ,
      ((1 - |((k : ℝ) - 1)| : ℝ) : ℂ) *
        ((PaperLib.AddCircle.bartlettWeight (N + 1) k : ℂ) * a k) *
        ((PaperLib.AddCircle.bartlettWeight (N + 1) (2 - k) : ℂ) * a (2 - k)) := by
  let S : Finset ℤ := Finset.Icc (-((N + 1 : ℕ) : ℤ)) (N + 1)
  let c : ℤ → ℂ := fun k ↦ (PaperLib.AddCircle.bartlettWeight (N + 1) k : ℂ) * a k
  rw [bQuad_def]
  simp_rw [integral_rhoKernel_fejerMean_sq_eq hsum ha_norm hf_cont hf_per N]
  have hint_outer : ∀ k ∈ S, IntervalIntegrable (fun y : ℝ ↦
      ∑ l ∈ S, (c k * c l) * ∫ x in (0 : ℝ)..(2 * Real.pi), rkPoly k x y * rkPoly l x y)
      MeasureTheory.volume 0 (2 * Real.pi) := fun k _ ↦ by
    rw [show (fun y : ℝ ↦
        ∑ l ∈ S, (c k * c l) * ∫ x in (0 : ℝ)..(2 * Real.pi), rkPoly k x y * rkPoly l x y) =
        ∑ l ∈ S, fun y : ℝ ↦
          (c k * c l) * ∫ x in (0 : ℝ)..(2 * Real.pi), rkPoly k x y * rkPoly l x y by
      ext y; simp]
    exact IntervalIntegrable.sum _ fun l _ ↦ (intervalIntegrable_outer_rkPoly k l).const_mul _
  rw [intervalIntegral.integral_finsetSum hint_outer, Finset.mul_sum]
  have hdouble_sum :
      (∑ k ∈ S, (1 / (4 * Real.pi ^ 2 : ℂ)) * ∫ y in (0 : ℝ)..(2 * Real.pi), ∑ l ∈ S,
        (c k * c l) * ∫ x in (0 : ℝ)..(2 * Real.pi), rkPoly k x y * rkPoly l x y) =
      ∑ k ∈ S, ∑ l ∈ S, (c k * c l) *
        if k + l = 2 then (1 - |((k : ℝ) - 1)| : ℂ) else 0 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hint_inner : ∀ l ∈ S, IntervalIntegrable (fun y : ℝ ↦
        (c k * c l) * ∫ x in (0 : ℝ)..(2 * Real.pi), rkPoly k x y * rkPoly l x y)
        MeasureTheory.volume 0 (2 * Real.pi) := fun l _ ↦
      (intervalIntegrable_outer_rkPoly k l).const_mul _
    rw [intervalIntegral.integral_finsetSum hint_inner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [intervalIntegral.integral_const_mul]
    simp_rw [← integral_rkKernel_mul_eq_rkPoly k l]
    rw [mul_left_comm (1 / (4 * Real.pi ^ 2 : ℂ)), integral_rkKernel_mul_rkKernel]
  rw [hdouble_sum]
  have hc_out : ∀ j : ℤ, j ∉ S → c j = 0 := fun j hj ↦ by
    have hge : N + 1 ≤ j.natAbs := by dsimp [S] at hj; rw [Finset.mem_Icc] at hj; omega
    simp [c, PaperLib.AddCircle.bartlettWeight_of_le hge]
  have hinner_eval : ∀ k ∈ S,
      (∑ l ∈ S, (c k * c l) * if k + l = 2 then (1 - |((k : ℝ) - 1)| : ℂ) else 0) =
        ((1 - |((k : ℝ) - 1)| : ℝ) : ℂ) * c k * c (2 - k) := fun k _ ↦ by
    have hcond : ∀ l : ℤ, (k + l = 2) ↔ l = 2 - k := fun l ↦ by omega
    simp_rw [hcond, mul_ite, mul_zero, Finset.sum_ite_eq']
    split_ifs with h2k
    · push_cast; ring
    · rw [hc_out (2 - k) h2k]; ring
  rw [Finset.sum_congr rfl hinner_eval]
  exact (tsum_eq_sum (s := S) fun k hk ↦ by rw [hc_out k hk]; ring).symm

private theorem aesm_rhoKernel_sq {g : ℝ → ℂ} (hg : Continuous g) (y : ℝ) :
    MeasureTheory.AEStronglyMeasurable (fun x : ℝ ↦ (rhoKernel g x y) ^ 2)
      (MeasureTheory.volume.restrict (Set.Ioc 0 (2 * Real.pi))) := by
  have hcd : Measurable (fun x : ℝ ↦ circDist x y) :=
    (continuous_circDist.comp (continuous_id.prodMk continuous_const)).measurable
  have hexp : Measurable (fun x : ℝ ↦ Complex.exp ((x : ℂ) * Complex.I)) :=
    (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).measurable
  have hrho_m : Measurable (fun x : ℝ ↦ (rhoKernel g x y) ^ 2) := by
    rw [show (fun x : ℝ ↦ (rhoKernel g x y) ^ 2) = fun x : ℝ ↦
        if circDist x y = 0 then (0 : ℂ) else
          ((g x - g y) / (Complex.exp ((x : ℂ) * Complex.I) -
            Complex.exp ((y : ℂ) * Complex.I))) ^ 2 by
        ext x; rw [rhoKernel_def]; split_ifs <;> simp]
    exact Measurable.ite (hcd (MeasurableSet.singleton 0)) measurable_const
      (((hg.measurable.sub measurable_const).div (hexp.sub measurable_const)).pow_const 2)
  exact hrho_m.aestronglyMeasurable

private theorem continuous_fejerMean_of_hasSum {f : ℝ → ℂ} {a : ℤ → ℂ}
    (hsum : ∀ x : ℝ,
      HasSum (fun j : ℤ ↦ a j * Complex.exp ((j : ℂ) * (x : ℂ) * Complex.I)) (f x))
    (ha_norm : Summable (fun j : ℤ ↦ ‖a j‖)) (hf_cont : Continuous f)
    (hf_per : Function.Periodic f (2 * Real.pi)) (N : ℕ) : Continuous (fejerMean N f) := by
  have hfun : fejerMean N f = fun x : ℝ ↦ ∑ k ∈ Finset.Icc (-((N + 1 : ℕ) : ℤ)) (N + 1),
      (PaperLib.AddCircle.bartlettWeight (N + 1) k : ℂ) * a k *
        Complex.exp ((k : ℂ) * (x : ℂ) * Complex.I) :=
    funext (fejerMean_eq_sum_bartlettWeight hsum ha_norm hf_cont hf_per N)
  rw [hfun]
  exact continuous_finsetSum _ fun k _ ↦ continuous_const.mul (continuous_exp_int_mul_I k)

private theorem tendsto_integral_rhoKernel_fejerMean_sq {f : ℝ → ℂ} {a : ℤ → ℂ} {L : ℝ}
    (hf : ∀ x y : ℝ, ‖f x - f y‖ ≤ L * circDist x y)
    (hsum : ∀ x : ℝ,
      HasSum (fun j : ℤ ↦ a j * Complex.exp ((j : ℂ) * (x : ℂ) * Complex.I)) (f x))
    (ha_norm : Summable (fun j : ℤ ↦ ‖a j‖)) (y : ℝ) :
    Tendsto (fun N : ℕ ↦ ∫ x in Set.Ioc 0 (2 * Real.pi), (rhoKernel (fejerMean N f) x y) ^ 2)
      atTop (𝓝 (∫ x in Set.Ioc 0 (2 * Real.pi), (rhoKernel f x y) ^ 2)) := by
  have hL : 0 ≤ L := nonneg_of_circDist_lip hf
  have hpt := fun x : ℝ ↦ (tendstoUniformly_fejerMean hf).tendsto_at x
  refine MeasureTheory.tendsto_integral_of_dominated_convergence
    (fun _ ↦ ((Real.pi / 2) * L) ^ 2)
    (fun N ↦ aesm_rhoKernel_sq (continuous_fejerMean_of_hasSum hsum ha_norm
      (continuous_of_circDist_lip hf) (periodic_of_circDist_lip hf) N) y)
    (MeasureTheory.integrableOn_const
      (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne))
    (fun N ↦ Eventually.of_forall fun x ↦ by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _)
        (norm_rhoKernel_le (lipschitz_fejerMean hf N) x y) 2)
    (Eventually.of_forall fun x ↦ ?_)
  simp only [rhoKernel_def]
  by_cases hcd : circDist x y = 0
  · simp [hcd]
  · simp only [hcd, ↓reduceIte]
    exact (((hpt x).sub (hpt y)).div_const _).pow 2

private theorem aesm_integral_rhoKernel_fejerMean_sq {f : ℝ → ℂ} {a : ℤ → ℂ}
    (hsum : ∀ x : ℝ,
      HasSum (fun j : ℤ ↦ a j * Complex.exp ((j : ℂ) * (x : ℂ) * Complex.I)) (f x))
    (ha_norm : Summable (fun j : ℤ ↦ ‖a j‖)) (hf_cont : Continuous f)
    (hf_per : Function.Periodic f (2 * Real.pi)) (N : ℕ) :
    MeasureTheory.AEStronglyMeasurable
      (fun y : ℝ ↦ ∫ x in Set.Ioc 0 (2 * Real.pi), (rhoKernel (fejerMean N f) x y) ^ 2)
      (MeasureTheory.volume.restrict (Set.Ioc 0 (2 * Real.pi))) := by
  have heq : (fun y : ℝ ↦ ∫ x in Set.Ioc 0 (2 * Real.pi), (rhoKernel (fejerMean N f) x y) ^ 2) =
      fun y : ℝ ↦ ∑ k ∈ Finset.Icc (-((N + 1 : ℕ) : ℤ)) (N + 1),
        ∑ l ∈ Finset.Icc (-((N + 1 : ℕ) : ℤ)) (N + 1),
          (((PaperLib.AddCircle.bartlettWeight (N + 1) k : ℂ) * a k) *
            ((PaperLib.AddCircle.bartlettWeight (N + 1) l : ℂ) * a l)) *
            ∫ x in (0 : ℝ)..(2 * Real.pi), rkPoly k x y * rkPoly l x y := by
    ext y
    rw [← intervalIntegral.integral_of_le Real.two_pi_pos.le,
      integral_rhoKernel_fejerMean_sq_eq hsum ha_norm hf_cont hf_per N y]
  rw [heq]
  refine (continuous_finsetSum _ fun k _ ↦ continuous_finsetSum _ fun l _ ↦
    continuous_const.mul ?_).aestronglyMeasurable
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun y x ↦ rkPoly k x y * rkPoly l x y)
    (((continuous_rkPoly k).mul (continuous_rkPoly l)).comp continuous_swap) 0 (2 * Real.pi)

private theorem intervalIntegrable_rhoKernel_sq {f : ℝ → ℂ} {L : ℝ}
    (hf : ∀ x y : ℝ, ‖f x - f y‖ ≤ L * circDist x y) (y : ℝ) :
    IntervalIntegrable (fun x : ℝ ↦ (rhoKernel f x y) ^ 2)
      MeasureTheory.volume 0 (2 * Real.pi) := by
  have hL : 0 ≤ L := nonneg_of_circDist_lip hf
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le]
  refine MeasureTheory.IntegrableOn.of_bound
    (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)
    (aesm_rhoKernel_sq (continuous_of_circDist_lip hf) y) (((Real.pi / 2) * L) ^ 2) ?_
  filter_upwards with x
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_rhoKernel_le hf x y) 2

private theorem intervalIntegrable_integral_rhoKernel_sq {f : ℝ → ℂ} {a : ℤ → ℂ} {L : ℝ}
    (hf : ∀ x y : ℝ, ‖f x - f y‖ ≤ L * circDist x y)
    (hsum : ∀ x : ℝ,
      HasSum (fun j : ℤ ↦ a j * Complex.exp ((j : ℂ) * (x : ℂ) * Complex.I)) (f x))
    (ha_norm : Summable (fun j : ℤ ↦ ‖a j‖)) :
    IntervalIntegrable
      (fun y : ℝ ↦ ∫ x in (0 : ℝ)..(2 * Real.pi), (rhoKernel f x y) ^ 2)
      MeasureTheory.volume 0 (2 * Real.pi) := by
  have hL : 0 ≤ L := nonneg_of_circDist_lip hf
  have hmeas : MeasureTheory.AEStronglyMeasurable
      (fun y : ℝ ↦ ∫ x in Set.Ioc 0 (2 * Real.pi), (rhoKernel f x y) ^ 2)
      (MeasureTheory.volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun N ↦ aesm_integral_rhoKernel_fejerMean_sq hsum ha_norm
        (continuous_of_circDist_lip hf) (periodic_of_circDist_lip hf) N)
      (Eventually.of_forall fun y ↦ tendsto_integral_rhoKernel_fejerMean_sq hf hsum ha_norm y)
  simp_rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le]
  refine MeasureTheory.IntegrableOn.of_bound
    (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top) hmeas
    (2 * Real.pi * ((Real.pi / 2) * L) ^ 2) ?_
  filter_upwards with y
  rw [← intervalIntegral.integral_of_le Real.two_pi_pos.le]
  refine (intervalIntegral.norm_integral_le_integral_norm
    (μ := MeasureTheory.volume) Real.two_pi_pos.le).trans ?_
  calc ∫ x in (0 : ℝ)..(2 * Real.pi), ‖(rhoKernel f x y) ^ 2‖
      ≤ ∫ _x in (0 : ℝ)..(2 * Real.pi), ((Real.pi / 2) * L) ^ 2 := by
        refine intervalIntegral.integral_mono_on Real.two_pi_pos.le
          (intervalIntegrable_rhoKernel_sq hf y).norm intervalIntegrable_const fun x _ ↦ ?_
        rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_rhoKernel_le hf x y) 2
    _ = 2 * Real.pi * ((Real.pi / 2) * L) ^ 2 := by simp [mul_comm]

/-- Lemma (`lem:JFourier`, general form): if $f$ is Lipschitz wrt `circDist` with absolutely
summable Fourier series $\sum a_k e^{ikx}$ and $\sum (1 + |k-1|) |a_k a_{2-k}| < \infty$, then
$B(f) = \sum_{k \in \mathbb{Z}} (1 - |k - 1|) a_k a_{2-k}$. -/
theorem bQuad_eq_tsum {f : ℝ → ℂ} {a : ℤ → ℂ} {L : ℝ}
    (hf : ∀ x y : ℝ, ‖f x - f y‖ ≤ L * circDist x y)
    (hsum : ∀ x : ℝ,
      HasSum (fun k : ℤ ↦ a k * Complex.exp ((k : ℂ) * (x : ℂ) * Complex.I)) (f x))
    (ha_norm : Summable (fun k : ℤ ↦ ‖a k‖))
    (ha_prod : Summable (fun k : ℤ ↦ (1 + |((k : ℝ) - 1)|) * ‖a k * a (2 - k)‖)) :
    bQuad f = ∑' k : ℤ, ((1 - |((k : ℝ) - 1)| : ℝ) : ℂ) * a k * a (2 - k) := by
  have hL : 0 ≤ L := nonneg_of_circDist_lip hf
  have hf_cont : Continuous f := continuous_of_circDist_lip hf
  have hf_per : Function.Periodic f (2 * Real.pi) := periodic_of_circDist_lip hf
  let C : ℝ := ((Real.pi / 2) * L) ^ 2
  have houter_conv : Tendsto (fun N : ℕ ↦ bQuad (fejerMean N f)) atTop (𝓝 (bQuad f)) := by
    simp_rw [bQuad_def]
    refine tendsto_const_nhds.mul ?_
    simp_rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * Real.pi * C)
      (fun N ↦ aesm_integral_rhoKernel_fejerMean_sq hsum ha_norm hf_cont hf_per N)
      (MeasureTheory.integrableOn_const
        (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne))
      (fun N ↦ Eventually.of_forall fun y ↦ ?_)
      (Eventually.of_forall fun y ↦ tendsto_integral_rhoKernel_fejerMean_sq hf hsum ha_norm y)
    rw [← intervalIntegral.integral_of_le Real.two_pi_pos.le]
    refine (intervalIntegral.norm_integral_le_integral_norm
      (μ := MeasureTheory.volume) Real.two_pi_pos.le).trans ?_
    calc ∫ x in (0 : ℝ)..(2 * Real.pi), ‖(rhoKernel (fejerMean N f) x y) ^ 2‖
        ≤ ∫ _x in (0 : ℝ)..(2 * Real.pi), C := by
          refine intervalIntegral.integral_mono_on Real.two_pi_pos.le
            (intervalIntegrable_rhoKernel_sq (lipschitz_fejerMean hf N) y).norm
            intervalIntegrable_const fun x _ ↦ ?_
          rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _)
            (norm_rhoKernel_le (lipschitz_fejerMean hf N) x y) 2
      _ = 2 * Real.pi * C := by simp [mul_comm]
  have hseries_conv :
      Tendsto (fun N : ℕ ↦ bQuad (fejerMean N f)) atTop
        (𝓝 (∑' k : ℤ, ((1 - |((k : ℝ) - 1)| : ℝ) : ℂ) * a k * a (2 - k))) := by
    simp_rw [bQuad_fejerMean_eq hsum ha_norm hf_cont hf_per]
    refine tendsto_tsum_of_dominated_convergence ha_prod (fun k ↦ ?_)
      (Eventually.of_forall fun N k ↦ ?_)
    · have hbw1 : Tendsto (fun N : ℕ ↦
          ((PaperLib.AddCircle.bartlettWeight (N + 1) k : ℝ) : ℂ) * a k)
          atTop (𝓝 (a k)) := by
        simpa using ((Complex.continuous_ofReal.tendsto _).comp
          ((PaperLib.AddCircle.tendsto_bartlettWeight_atTop k).comp
            (tendsto_add_atTop_nat 1))).mul_const (a k)
      have hbw2 : Tendsto (fun N : ℕ ↦
            ((PaperLib.AddCircle.bartlettWeight (N + 1) (2 - k) : ℝ) : ℂ) * a (2 - k))
          atTop (𝓝 (a (2 - k))) := by
        simpa using ((Complex.continuous_ofReal.tendsto _).comp
          ((PaperLib.AddCircle.tendsto_bartlettWeight_atTop (2 - k)).comp
            (tendsto_add_atTop_nat 1))).mul_const (a (2 - k))
      simpa [mul_assoc] using (hbw1.mul hbw2).const_mul ((1 - |((k : ℝ) - 1)| : ℝ) : ℂ)
    · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (PaperLib.AddCircle.bartlettWeight_nonneg _ _),
        abs_of_nonneg (PaperLib.AddCircle.bartlettWeight_nonneg _ _)]
      have h1 : |1 - (|(k : ℝ) - 1|)| ≤ 1 + |(k : ℝ) - 1| := by
        calc |1 - (|(k : ℝ) - 1|)| ≤ |(1 : ℝ)| + |-(|(k : ℝ) - 1|)| := abs_add_le _ _
          _ = 1 + |(k : ℝ) - 1| := by simp
      have h2 : PaperLib.AddCircle.bartlettWeight (N + 1) k * ‖a k‖ *
            (PaperLib.AddCircle.bartlettWeight (N + 1) (2 - k) * ‖a (2 - k)‖) ≤
          ‖a k * a (2 - k)‖ := by
        rw [norm_mul]
        calc PaperLib.AddCircle.bartlettWeight (N + 1) k * ‖a k‖ *
                (PaperLib.AddCircle.bartlettWeight (N + 1) (2 - k) * ‖a (2 - k)‖)
            ≤ 1 * ‖a k‖ * (1 * ‖a (2 - k)‖) := by
              gcongr
              · exact mul_nonneg (PaperLib.AddCircle.bartlettWeight_nonneg _ _) (norm_nonneg _)
              · exact PaperLib.AddCircle.bartlettWeight_le_one _ _
              · exact PaperLib.AddCircle.bartlettWeight_le_one _ _
          _ = ‖a k‖ * ‖a (2 - k)‖ := by ring
      calc |1 - (|(k : ℝ) - 1|)| * (PaperLib.AddCircle.bartlettWeight (N + 1) k * ‖a k‖) *
              (PaperLib.AddCircle.bartlettWeight (N + 1) (2 - k) * ‖a (2 - k)‖)
          = |1 - (|(k : ℝ) - 1|)| * (PaperLib.AddCircle.bartlettWeight (N + 1) k * ‖a k‖ *
              (PaperLib.AddCircle.bartlettWeight (N + 1) (2 - k) * ‖a (2 - k)‖)) := by ring
        _ ≤ (1 + |(k : ℝ) - 1|) * ‖a k * a (2 - k)‖ := by
            gcongr
            exact mul_nonneg
              (mul_nonneg (PaperLib.AddCircle.bartlettWeight_nonneg _ _) (norm_nonneg _))
              (mul_nonneg (PaperLib.AddCircle.bartlettWeight_nonneg _ _) (norm_nonneg _))
  exact tendsto_nhds_unique houter_conv hseries_conv

/-- Corollary of `lem:JFourier` for real Fourier coefficients: $B(f)$ is real and equals
$\sum_{k \in \mathbb{Z}} (1 - |k - 1|) b_k b_{2-k}$. -/
theorem re_bQuad_eq_tsum_ofReal {f : ℝ → ℂ} {b : ℤ → ℝ} {L : ℝ}
    (hf : ∀ x y : ℝ, ‖f x - f y‖ ≤ L * circDist x y)
    (hsum : ∀ x : ℝ,
      HasSum (fun k : ℤ ↦ (b k : ℂ) * Complex.exp ((k : ℂ) * (x : ℂ) * Complex.I)) (f x))
    (hb_norm : Summable (fun k : ℤ ↦ ‖(b k : ℂ)‖))
    (hb_prod : Summable (fun k : ℤ ↦ (1 + |((k : ℝ) - 1)|) * ‖(b k : ℂ) * (b (2 - k) : ℂ)‖)) :
    (bQuad f).im = 0 ∧
      (bQuad f).re = ∑' k : ℤ, (1 - |((k : ℝ) - 1)|) * b k * b (2 - k) := by
  have hb := bQuad_eq_tsum hf hsum hb_norm hb_prod
  have hcast : (∑' k : ℤ, ((1 - |((k : ℝ) - 1)| : ℝ) : ℂ) * (b k : ℂ) * (b (2 - k) : ℂ)) =
      ((∑' k : ℤ, (1 - |((k : ℝ) - 1)|) * b k * b (2 - k) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    exact tsum_congr fun k ↦ by push_cast; ring
  rw [hb, hcast]
  exact ⟨Complex.ofReal_im _, Complex.ofReal_re _⟩

/-- Application of `lem:JFourier` to $f(x) = g(x) e^{ix}$:
$J = \sum_{k \in \mathbb{Z}} (1 - |k - 1|) a_k a_{2-k}$. -/
theorem JConst_eq_tsum :
    JConst = ∑' k : ℤ, (1 - |((k : ℝ) - 1)|) * fPerturbCoeff k * fPerturbCoeff (2 - k) := by
  let f : ℝ → ℂ := fun x ↦ (gPerturb x : ℂ) * Complex.exp ((x : ℂ) * Complex.I)
  have hlip : ∀ x y : ℝ, ‖f x - f y‖ ≤ (6 / Real.pi + 1) * circDist x y := fun x y ↦ by
    dsimp [f]
    have hsplit : (gPerturb x : ℂ) * Complex.exp ((x : ℂ) * Complex.I) -
          (gPerturb y : ℂ) * Complex.exp ((y : ℂ) * Complex.I) =
        ((gPerturb x - gPerturb y : ℝ) : ℂ) * Complex.exp ((x : ℂ) * Complex.I) +
          (gPerturb y : ℂ) * (Complex.exp ((x : ℂ) * Complex.I) -
            Complex.exp ((y : ℂ) * Complex.I)) := by push_cast; ring
    rw [hsplit]
    calc ‖((gPerturb x - gPerturb y : ℝ) : ℂ) * Complex.exp ((x : ℂ) * Complex.I) +
            (gPerturb y : ℂ) * (Complex.exp ((x : ℂ) * Complex.I) -
              Complex.exp ((y : ℂ) * Complex.I))‖
        ≤ ‖((gPerturb x - gPerturb y : ℝ) : ℂ) * Complex.exp ((x : ℂ) * Complex.I)‖ +
            ‖(gPerturb y : ℂ) * (Complex.exp ((x : ℂ) * Complex.I) -
              Complex.exp ((y : ℂ) * Complex.I))‖ := norm_add_le _ _
      _ = |gPerturb x - gPerturb y| +
            |gPerturb y| * ‖Complex.exp ((x : ℂ) * Complex.I) -
              Complex.exp ((y : ℂ) * Complex.I)‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I,
            mul_one, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ (6 / Real.pi) * circDist x y + 1 * (2 * Real.sin (circDist x y / 2)) := by
          gcongr
          · exact abs_gPerturb_sub_le x y
          · exact abs_gPerturb_le_one y
          · rw [norm_exp_I_sub_exp_I]
      _ ≤ (6 / Real.pi) * circDist x y + circDist x y := by
          have hsin := Real.sin_le (by positivity [circDist_nonneg x y] : 0 ≤ circDist x y / 2)
          linarith
      _ = (6 / Real.pi + 1) * circDist x y := by ring
  have hnorm_sum : Summable (fun k : ℤ ↦ ‖(fPerturbCoeff k : ℂ)‖) :=
    summable_fPerturbCoeff.congr fun k ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (fPerturbCoeff_nonneg k)]
  have hre := (re_bQuad_eq_tsum_ofReal hlip hasSum_gPerturb_mul_exp hnorm_sum
    summable_one_add_abs_fPerturbCoeff_mul).2
  have hrho_eq : ∀ x y : ℝ, rhoKernel f x y = continuumRho x y := fun x y ↦ by
    rw [rhoKernel_def, continuumRho_def]
  have hint_y := intervalIntegrable_integral_rhoKernel_sq hlip hasSum_gPerturb_mul_exp hnorm_sum
  have hcomm_y := Complex.reCLM.intervalIntegral_comp_comm hint_y
  have hcomm_x : ∀ y : ℝ,
      (∫ x in (0 : ℝ)..(2 * Real.pi), (rhoKernel f x y) ^ 2).re =
        ∫ x in (0 : ℝ)..(2 * Real.pi), continuumF x y := fun y ↦ by
    have hcx := Complex.reCLM.intervalIntegral_comp_comm (intervalIntegrable_rhoKernel_sq hlip y)
    rw [← Complex.reCLM_apply, ← hcx]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [Complex.reCLM_apply, hrho_eq, continuumF_eq_re_sq_continuumRho]
  have hb_eq : (bQuad f).re = JConst := by
    rw [bQuad_def, JConst_def,
      show (1 / (4 * Real.pi ^ 2 : ℂ)) = ((1 / (4 * Real.pi ^ 2) : ℝ) : ℂ) by simp,
      Complex.re_ofReal_mul]
    congr 1
    rw [← Complex.reCLM_apply, ← hcomm_y]
    exact intervalIntegral.integral_congr fun y _ ↦ by rw [Complex.reCLM_apply, hcomm_x y]
  exact hb_eq.symm.trans hre

/-! ### 2. Evaluation of `JConst` (`lem:Jvalue`) and Main Theorem (`thm:main_unifom_even_n_1`) -/

/-- Lemma (`lem:Jvalue`, closed form):
$J = \frac{1}{3} - \frac{84\,\zeta(3)}{\pi^4}$. -/
theorem JConst_eq : JConst = 1 / 3 - 84 * (riemannZeta 3).re / Real.pi ^ 4 := by
  rw [JConst_eq_tsum]
  let T : ℤ → ℝ := fun k ↦ (1 - |((k : ℝ) - 1)|) * fPerturbCoeff k * fPerturbCoeff (2 - k)
  have hT_zero : ∀ k : ℤ, k ∉ Set.range oddThreeSplit → T k = 0 := fun k hk ↦ by
    simp [T, fPerturbCoeff_eq_zero_of_not_mem hk]
  have hT_sum : Summable T :=
    summable_one_add_abs_fPerturbCoeff_mul.of_norm_bounded fun k ↦ by
      dsimp [T]; rw [abs_mul, abs_mul]
      have h1 : |1 - (|((k : ℝ) - 1)|)| ≤ 1 + |((k : ℝ) - 1)| := by
        calc |1 - (|((k : ℝ) - 1)|)| ≤ |(1 : ℝ)| + |-(|((k : ℝ) - 1)|)| := abs_add_le _ _
          _ = 1 + |((k : ℝ) - 1)| := by simp
      have h2 : |fPerturbCoeff k| * |fPerturbCoeff (2 - k)| =
          ‖(fPerturbCoeff k : ℂ) * (fPerturbCoeff (2 - k) : ℂ)‖ := by
        rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      rw [mul_assoc, h2]
      exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  have hT_split : Summable (T ∘ oddThreeSplit) :=
    hT_sum.comp_injective oddThreeSplit_injective
  have hT_inl : Summable (fun m : ℕ ↦ T (oddThreeSplit (Sum.inl m))) :=
    hT_split.comp_injective Sum.inl_injective
  have hT_inr : Summable (fun m : ℕ ↦ T (oddThreeSplit (Sum.inr m))) :=
    hT_split.comp_injective Sum.inr_injective
  have hsum_eq : ∑' k : ℤ, T k =
      ∑' m : ℕ, 2 * (1 - 3 * (2 * (m : ℝ) + 1)) *
        (4 / (Real.pi ^ 2 * (2 * (m : ℝ) + 1) ^ 2)) ^ 2 := by
    rw [← oddThreeSplit_injective.tsum_eq fun k hk ↦ by
        by_contra hmem; exact hk (hT_zero k hmem),
      Summable.tsum_sum hT_inl hT_inr, ← hT_inl.tsum_add hT_inr]
    refine tsum_congr fun m ↦ ?_
    dsimp [T]
    rw [oddThreeSplit_inl, oddThreeSplit_inr, fPerturbCoeff_two_sub, fPerturbCoeff_two_sub,
      fPerturbCoeff_add_three_mul, fPerturbCoeff_sub_three_mul,
      show |((1 + 3 * (2 * m + 1 : ℤ) : ℤ) : ℝ) - 1| = 3 * (2 * (m : ℝ) + 1) by
        push_cast; rw [add_sub_cancel_left, abs_of_nonneg (by positivity)],
      show |((1 - 3 * (2 * m + 1 : ℤ) : ℤ) : ℝ) - 1| = 3 * (2 * (m : ℝ) + 1) by
        push_cast; rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg (by positivity)],
      show ((2 * m + 1 : ℕ) : ℝ) = 2 * (m : ℝ) + 1 by push_cast; ring]
    ring
  rw [show (∑' k : ℤ, (1 - |((k : ℝ) - 1)|) * fPerturbCoeff k * fPerturbCoeff (2 - k)) =
      ∑' k : ℤ, T k from rfl, hsum_eq]
  have hterm_eq : ∀ m : ℕ, 2 * (1 - 3 * (2 * (m : ℝ) + 1)) *
        (4 / (Real.pi ^ 2 * (2 * (m : ℝ) + 1) ^ 2)) ^ 2 =
      (32 / Real.pi ^ 4) *
        (1 / (2 * (m : ℝ) + 1) ^ 4 - 3 * (1 / (2 * (m : ℝ) + 1) ^ 3)) := fun m ↦ by
    have hr : 2 * (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp [Real.pi_ne_zero, hr]; ring
  simp_rw [hterm_eq, tsum_mul_left]
  rw [Summable.tsum_sub (Harmonic.summable_one_div_two_mul_add_one_pow (by norm_num))
      ((Harmonic.summable_one_div_two_mul_add_one_pow (by norm_num)).mul_left 3),
    tsum_mul_left, Harmonic.tsum_one_div_two_mul_add_one_pow (n := 4) (by norm_num),
    Harmonic.tsum_one_div_two_mul_add_one_pow (n := 3) (by norm_num)]
  simp only [Nat.cast_ofNat, Harmonic.riemannZeta_four_re]
  field_simp [Real.pi_ne_zero]; ring

/-- Lemma (`lem:Jvalue`, negativity): $J < 0$. -/
theorem JConst_neg : JConst < 0 := by
  rw [JConst_eq]
  have hz3 : (12 : ℝ) / 10 < (riemannZeta 3).re := by
    have h := Harmonic.riemannZeta_three_re_gt_d19; linarith
  have hpi4 : Real.pi ^ 4 < 3.1416 ^ 4 :=
    pow_lt_pow_left₀ Real.pi_lt_d4 Real.pi_pos.le (by norm_num)
  have hnum : (1 : ℝ) / 3 < 84 * (12 / 10) / 3.1416 ^ 4 := by norm_num
  have hcomp : 84 * (12 / 10) / 3.1416 ^ 4 < 84 * (riemannZeta 3).re / Real.pi ^ 4 := by gcongr
  linarith

/-- Theorem (`thm:main_unifom_even_n_1`, asymptotic value along `pertConfig (2 * m)`):
$\overline{\Delta}(z^{(2m)}) \to \exp\left(\frac{7}{24}\zeta(3) - \frac{\pi^4}{864}\right)$. -/
theorem tendsto_normalizedDiscProd_pertConfig :
    Tendsto (fun m : ℕ ↦ normalizedDiscProd (pertConfig (2 * m))) atTop
      (𝓝 (Real.exp (7 / 24 * (riemannZeta 3).re - Real.pi ^ 4 / 864))) := by
  have heq : -(Real.pi ^ 4 / 288) * JConst =
      7 / 24 * (riemannZeta 3).re - Real.pi ^ 4 / 864 := by
    rw [JConst_eq]; field_simp [Real.pi_ne_zero]; ring
  simpa only [heq] using tendsto_normalizedDiscProd_pertConfig_of_JConst

/-- Strict positivity of the exponent, giving
$\exp\left(\frac{7}{24}\zeta(3) - \frac{\pi^4}{864}\right) > 1$. -/
theorem exp_seven_div_twentyFour_zeta3_sub_gt_one :
    1 < Real.exp (7 / 24 * (riemannZeta 3).re - Real.pi ^ 4 / 864) := by
  rw [Real.one_lt_exp_iff,
    show 7 / 24 * (riemannZeta 3).re - Real.pi ^ 4 / 864 = -(Real.pi ^ 4 / 288) * JConst by
      rw [JConst_eq]; field_simp [Real.pi_ne_zero]; ring]
  exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr (by positivity [Real.pi_pos])) JConst_neg

/-- Theorem (`thm:main_unifom_even_n_1`):
$\liminf_{m \to \infty} \overline{\Delta}_{\max}(2m) \ge
\exp\left(\frac{7}{24}\zeta(3) - \frac{\pi^4}{864}\right)$. -/
theorem liminf_even_normalizedDeltaMax_ge :
    (Real.exp (7 / 24 * (riemannZeta 3).re - Real.pi ^ 4 / 864) : EReal) ≤
      Filter.liminf (fun m : ℕ ↦ (normalizedDeltaMax (2 * m) : EReal)) Filter.atTop := by
  have htend_ereal : Tendsto
      (fun m : ℕ ↦ (normalizedDiscProd (pertConfig (2 * m)) : EReal)) atTop
      (𝓝 (Real.exp (7 / 24 * (riemannZeta 3).re - Real.pi ^ 4 / 864) : EReal)) :=
    continuous_coe_real_ereal.continuousAt.tendsto.comp tendsto_normalizedDiscProd_pertConfig
  rw [← htend_ereal.liminf_eq]
  refine Filter.liminf_le_liminf ?_
  filter_upwards [eventually_ge_atTop 4] with m hm
  rw [EReal.coe_le_coe_iff]
  exact normalizedDiscProd_le_normalizedDeltaMax
    (isDiamTwoFeasible_pertConfig ⟨m, by omega⟩ (by omega))

end Papers.arxiv_2603_07088
