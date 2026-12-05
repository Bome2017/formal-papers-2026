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

public import Papers.arxiv_2603_07088.PerturbedPolygon
public import PaperLib.Statistics.Nonparametric.MultidimensionalFejerKernel.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# Fejér Means on the Circle and Uniform Lipschitz Quotient Bounds

Formalizes Section 3 (`lem:FejerLip`) of Appendix D of `arXiv:2603.07088`:

- Definition of the $N$-th Fejér mean `fejerMean N f` via `AddCircle.fejerKernel (N + 1)`.
- General `circDist`-Lipschitz helper properties (`nonneg_of_circDist_lip`,
  `periodic_of_circDist_lip`, `continuous_of_circDist_lip`, `norm_sub_div_exp_le_of_lip`).
- Preservation of `circDist`-Lipschitz continuity (`lipschitz_fejerMean`), uniform
  difference-quotient bound (`norm_fejerMean_sub_div_exp_le`), and uniform convergence
  `fejerMean N f → f` (`tendstoUniformly_fejerMean`).

## Main declarations

- `Papers.arxiv_2603_07088.fejerMean`, `fejerMean_def`
- `Papers.arxiv_2603_07088.nonneg_of_circDist_lip`, `periodic_of_circDist_lip`,
  `continuous_of_circDist_lip`, `norm_sub_div_exp_le_of_lip`
- `Papers.arxiv_2603_07088.lipschitz_fejerMean`, `norm_fejerMean_sub_div_exp_le`,
  `tendstoUniformly_fejerMean`

## Source correspondence

- `paper.tex`, `arXiv:2603.07088`: Appendix D (`lem:FejerLip`)

## Formalization Notes

None.
-/

public section

open Filter Set Finset Complex Real
open scoped Topology BigOperators

namespace Papers.arxiv_2603_07088

/-! ### Fejér Means and Uniform Lipschitz Bound (`lem:FejerLip`) -/

/-- The $N$-th Fejér mean $f^{(N)}(x) = \frac{1}{2\pi} \int_0^{2\pi} f(x - t) K_N(t)\,dt$
using `PaperLib.AddCircle.fejerKernel (N + 1)` on `UnitAddCircle`. -/
noncomputable def fejerMean (N : ℕ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  (1 / (2 * Real.pi) : ℂ) * ∫ t in (0 : ℝ)..(2 * Real.pi),
    f (x - t) *
      (PaperLib.AddCircle.fejerKernel (N + 1) ((t / (2 * Real.pi) : ℝ) : UnitAddCircle) : ℂ)

theorem fejerMean_def (N : ℕ) (f : ℝ → ℂ) (x : ℝ) :
    fejerMean N f x = (1 / (2 * Real.pi) : ℂ) * ∫ t in (0 : ℝ)..(2 * Real.pi),
      f (x - t) *
        (PaperLib.AddCircle.fejerKernel (N + 1)
          ((t / (2 * Real.pi) : ℝ) : UnitAddCircle) : ℂ) := by
  rfl

private theorem integral_unitAddCircle_scale {F : UnitAddCircle → ℝ} :
    (1 / (2 * Real.pi)) *
        ∫ t in (0 : ℝ)..(2 * Real.pi), F ((t / (2 * Real.pi) : ℝ) : UnitAddCircle) =
      ∫ q : UnitAddCircle, F q := by
  have hcomp := intervalIntegral.integral_comp_mul_left
    (fun u : ℝ ↦ F (u : UnitAddCircle)) (a := 0) (b := 2 * Real.pi)
    (c := (2 * Real.pi)⁻¹)
  simp only [mul_zero, inv_mul_cancel₀ Real.two_pi_pos.ne', inv_inv, smul_eq_mul] at hcomp
  have h1 : (∫ t in (0 : ℝ)..(2 * Real.pi), F ((t / (2 * Real.pi) : ℝ) : UnitAddCircle)) =
      (2 * Real.pi) * ∫ u in (0 : ℝ)..1, F (u : UnitAddCircle) := by
    simpa [div_eq_inv_mul] using hcomp
  rw [h1, ← mul_assoc, one_div_mul_cancel Real.two_pi_pos.ne', one_mul]
  simpa [zero_add] using AddCircle.intervalIntegral_preimage (T := (1 : ℝ)) (0 : ℝ) F

private theorem integral_fejerKernel_two_pi (N : ℕ) :
    (1 / (2 * Real.pi)) * ∫ t in (0 : ℝ)..(2 * Real.pi),
      PaperLib.AddCircle.fejerKernel (N + 1) ((t / (2 * Real.pi) : ℝ) : UnitAddCircle) = 1 := by
  rw [integral_unitAddCircle_scale, PaperLib.AddCircle.integral_fejerKernel (Nat.succ_pos N)]

theorem nonneg_of_circDist_lip {f : ℝ → ℂ} {L : ℝ}
    (hf : ∀ x y : ℝ, ‖f x - f y‖ ≤ L * circDist x y) : 0 ≤ L := by
  have h := hf 1 0
  rw [circDist_def, sub_zero, Real.arccos_cos zero_le_one (by linarith [Real.two_le_pi]), mul_one]
    at h
  exact (norm_nonneg _).trans h

theorem periodic_of_circDist_lip {f : ℝ → ℂ} {L : ℝ}
    (hf : ∀ x y : ℝ, ‖f x - f y‖ ≤ L * circDist x y) :
    Function.Periodic f (2 * Real.pi) := fun x ↦ by
  have h := hf (x + 2 * Real.pi) x
  have hcd : circDist (x + 2 * Real.pi) x = 0 := by
    have := (circDist_add_int_mul_two_pi_left x x 1).trans (circDist_self x)
    simpa [add_comm (2 * Real.pi) x] using this
  rw [hcd, mul_zero, norm_le_zero_iff, sub_eq_zero] at h
  exact h

theorem continuous_of_circDist_lip {f : ℝ → ℂ} {L : ℝ}
    (hf : ∀ x y : ℝ, ‖f x - f y‖ ≤ L * circDist x y) : Continuous f := by
  have hL : 0 ≤ L := nonneg_of_circDist_lip hf
  refine Metric.continuous_iff.mpr fun x ε hε ↦ ⟨ε / (L + 1), by positivity, fun y hy ↦ ?_⟩
  calc dist (f y) (f x) = ‖f y - f x‖ := dist_eq_norm _ _
    _ ≤ L * circDist y x := hf y x
    _ ≤ L * |y - x| := mul_le_mul_of_nonneg_left (circDist_le_abs_sub y x) hL
    _ = L * dist y x := by rw [Real.dist_eq]
    _ < L * (ε / (L + 1)) + ε / (L + 1) := by
      have : L * dist y x ≤ L * (ε / (L + 1)) := mul_le_mul_of_nonneg_left hy.le hL
      linarith [show 0 < ε / (L + 1) by positivity]
    _ = ε := by field_simp [show L + 1 ≠ 0 by linarith]

private theorem continuous_fejerKernel_two_pi (N : ℕ) :
    Continuous (fun t : ℝ ↦
      PaperLib.AddCircle.fejerKernel (N + 1) ((t / (2 * Real.pi) : ℝ) : UnitAddCircle)) :=
  (PaperLib.AddCircle.continuous_fejerKernel (N + 1)).comp
    ((AddCircle.continuous_mk' 1).comp (continuous_id.div_const _))

/-- Lemma (`lem:FejerLip`, Lipschitz preservation): if `f` is `L`-Lipschitz with respect to
`circDist`, then `fejerMean N f` is also `L`-Lipschitz with respect to `circDist` for all `N`. -/
theorem lipschitz_fejerMean {f : ℝ → ℂ} {L : ℝ}
    (hf : ∀ x y : ℝ, ‖f x - f y‖ ≤ L * circDist x y) (N : ℕ) (x y : ℝ) :
    ‖fejerMean N f x - fejerMean N f y‖ ≤ L * circDist x y := by
  have hcont_f : Continuous f := continuous_of_circDist_lip hf
  have hcont_K : Continuous (fun t : ℝ ↦
      (PaperLib.AddCircle.fejerKernel (N + 1) ((t / (2 * Real.pi) : ℝ) : UnitAddCircle) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_fejerKernel_two_pi N)
  have hint_x : IntervalIntegrable (fun t : ℝ ↦ f (x - t) *
        (PaperLib.AddCircle.fejerKernel (N + 1) ((t / (2 * Real.pi) : ℝ) : UnitAddCircle) : ℂ))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    ((hcont_f.comp (continuous_const.sub continuous_id)).mul hcont_K).intervalIntegrable _ _
  have hint_y : IntervalIntegrable (fun t : ℝ ↦ f (y - t) *
        (PaperLib.AddCircle.fejerKernel (N + 1) ((t / (2 * Real.pi) : ℝ) : UnitAddCircle) : ℂ))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    ((hcont_f.comp (continuous_const.sub continuous_id)).mul hcont_K).intervalIntegrable _ _
  have hsub : fejerMean N f x - fejerMean N f y = (1 / (2 * Real.pi) : ℂ) *
      ∫ t in (0 : ℝ)..(2 * Real.pi),
        (f (x - t) - f (y - t)) *
          (PaperLib.AddCircle.fejerKernel (N + 1)
            ((t / (2 * Real.pi) : ℝ) : UnitAddCircle) : ℂ) := by
    rw [fejerMean_def, fejerMean_def, ← mul_sub, ← intervalIntegral.integral_sub hint_x hint_y]
    congr 2; ext t; ring
  rw [hsub, norm_mul, norm_div, norm_one, Complex.norm_mul, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  have hnorm_int := intervalIntegral.norm_integral_le_integral_norm
    (μ := MeasureTheory.volume)
    (f := fun t : ℝ ↦ (f (x - t) - f (y - t)) *
      (PaperLib.AddCircle.fejerKernel (N + 1) ((t / (2 * Real.pi) : ℝ) : UnitAddCircle) : ℂ))
    Real.two_pi_pos.le
  have hint_sub : IntervalIntegrable (fun t : ℝ ↦
        ‖(f (x - t) - f (y - t)) *
          (PaperLib.AddCircle.fejerKernel (N + 1) ((t / (2 * Real.pi) : ℝ) : UnitAddCircle) : ℂ)‖)
      MeasureTheory.volume 0 (2 * Real.pi) := by
    simpa only [← sub_mul] using (hint_x.sub hint_y).norm
  have hmono : ∫ t in (0 : ℝ)..(2 * Real.pi),
        ‖(f (x - t) - f (y - t)) *
          (PaperLib.AddCircle.fejerKernel (N + 1) ((t / (2 * Real.pi) : ℝ) : UnitAddCircle) : ℂ)‖ ≤
      ∫ t in (0 : ℝ)..(2 * Real.pi),
        (L * circDist x y) *
          PaperLib.AddCircle.fejerKernel (N + 1) ((t / (2 * Real.pi) : ℝ) : UnitAddCircle) := by
    refine intervalIntegral.integral_mono_on Real.two_pi_pos.le hint_sub
      ((continuous_const.mul (continuous_fejerKernel_two_pi N)).intervalIntegrable _ _)
      fun t _ ↦ ?_
    rw [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (PaperLib.AddCircle.fejerKernel_nonneg _ _)]
    have hlip := hf (x - t) (y - t)
    rw [circDist_sub_right] at hlip
    exact mul_le_mul_of_nonneg_right hlip (PaperLib.AddCircle.fejerKernel_nonneg _ _)
  have hconst_int : (1 / (2 * Real.pi)) * ∫ t in (0 : ℝ)..(2 * Real.pi),
        (L * circDist x y) *
          PaperLib.AddCircle.fejerKernel (N + 1) ((t / (2 * Real.pi) : ℝ) : UnitAddCircle) =
      L * circDist x y := by
    rw [intervalIntegral.integral_const_mul, mul_left_comm, integral_fejerKernel_two_pi N, mul_one]
  calc (1 / (2 * Real.pi)) * ‖∫ t in (0 : ℝ)..(2 * Real.pi), _‖
      ≤ (1 / (2 * Real.pi)) * ∫ t in (0 : ℝ)..(2 * Real.pi), ‖_‖ :=
        mul_le_mul_of_nonneg_left hnorm_int (by positivity)
    _ ≤ (1 / (2 * Real.pi)) * ∫ t in (0 : ℝ)..(2 * Real.pi),
          (L * circDist x y) *
            PaperLib.AddCircle.fejerKernel (N + 1) ((t / (2 * Real.pi) : ℝ) : UnitAddCircle) :=
        mul_le_mul_of_nonneg_left hmono (by positivity)
    _ = L * circDist x y := hconst_int

theorem norm_sub_div_exp_le_of_lip {g : ℝ → ℂ} {L : ℝ}
    (hg : ∀ x y : ℝ, ‖g x - g y‖ ≤ L * circDist x y) {x y : ℝ} (hxy : 0 < circDist x y) :
    ‖(g x - g y) / (Complex.exp ((x : ℂ) * Complex.I) - Complex.exp ((y : ℂ) * Complex.I))‖ ≤
      (Real.pi / 2) * L := by
  have hL : 0 ≤ L := nonneg_of_circDist_lip hg
  have hjordan : circDist x y / Real.pi ≤ Real.sin (circDist x y / 2) := by
    have h := Real.mul_le_sin (x := circDist x y / 2) (by positivity)
      (by linarith [circDist_le_pi x y])
    linarith [show 2 / Real.pi * (circDist x y / 2) = circDist x y / Real.pi by ring]
  have hden : 2 * (circDist x y / Real.pi) ≤
      ‖Complex.exp ((x : ℂ) * Complex.I) - Complex.exp ((y : ℂ) * Complex.I)‖ := by
    rw [norm_exp_I_sub_exp_I]; linarith
  rw [norm_div]
  refine (div_le_div₀ (mul_nonneg hL (circDist_nonneg x y)) (hg x y)
    (mul_pos two_pos (div_pos hxy Real.pi_pos)) hden).trans_eq ?_
  field_simp [hxy.ne', Real.pi_ne_zero]

/-- Lemma (`lem:FejerLip`, uniform quotient bound): for $d(x, y) > 0$,
$\left|\frac{f^{(N)}(x) - f^{(N)}(y)}{e^{ix} - e^{iy}}\right| \le \frac{\pi}{2} L$ uniformly in
$N$. -/
theorem norm_fejerMean_sub_div_exp_le {f : ℝ → ℂ} {L : ℝ}
    (hf : ∀ x y : ℝ, ‖f x - f y‖ ≤ L * circDist x y) (N : ℕ) {x y : ℝ}
    (hxy : 0 < circDist x y) :
    ‖(fejerMean N f x - fejerMean N f y) /
        (Complex.exp ((x : ℂ) * Complex.I) - Complex.exp ((y : ℂ) * Complex.I))‖ ≤
      (Real.pi / 2) * L :=
  norm_sub_div_exp_le_of_lip (lipschitz_fejerMean hf N) hxy

private theorem norm_unitAddCircle_le_half (q : UnitAddCircle) : ‖q‖ ≤ 1 / 2 := by
  set y := AddCircle.equivIoc (1 : ℝ) (-1 / 2) q
  have hs_coe : (y.1 : UnitAddCircle) = q :=
    AddCircle.coe_equivIoc (p := (1 : ℝ)) (a := -1 / 2) (y := q)
  have hs_abs : |y.1| ≤ |(1 : ℝ)| / 2 := by
    rw [abs_one, abs_le]; exact ⟨by linarith [y.2.1], by linarith [y.2.2]⟩
  rw [← hs_coe, (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr hs_abs]
  simpa using hs_abs

private theorem circDist_two_pi_mul_eq (u : ℝ) :
    circDist (2 * Real.pi * u) 0 = 2 * Real.pi * ‖(u : UnitAddCircle)‖ := by
  let q : UnitAddCircle := (u : UnitAddCircle)
  set y := AddCircle.equivIoc (1 : ℝ) (-1 / 2) q
  have hs_coe : (y.1 : UnitAddCircle) = q :=
    AddCircle.coe_equivIoc (p := (1 : ℝ)) (a := -1 / 2) (y := q)
  have hs_abs : |y.1| ≤ |(1 : ℝ)| / 2 := by
    rw [abs_one, abs_le]; exact ⟨by linarith [y.2.1], by linarith [y.2.2]⟩
  have hnorm : ‖q‖ = |y.1| := by
    rw [← hs_coe, (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr hs_abs]
  have hk_exists : ∃ k : ℤ, u = y.1 + k := by
    have hdiff : ((u - y.1 : ℝ) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_sub, hs_coe, sub_self]
    obtain ⟨k, hk⟩ :=
      AddSubgroup.mem_zmultiples_iff.mp ((QuotientAddGroup.eq_zero_iff (u - y.1)).mp hdiff)
    rw [zsmul_eq_mul, mul_one] at hk
    exact ⟨k, by linarith⟩
  obtain ⟨k, hk⟩ := hk_exists
  conv_lhs => rw [hk]
  rw [show 2 * Real.pi * (y.1 + (k : ℝ)) = 2 * Real.pi * y.1 + (k : ℤ) * (2 * Real.pi) by ring,
    circDist_add_int_mul_two_pi_left, show ‖q‖ = |y.1| from hnorm, circDist_def, sub_zero]
  have hcos_abs : Real.cos (2 * Real.pi * y.1) = Real.cos (2 * Real.pi * |y.1|) := by
    rcases le_total 0 y.1 with h0 | h0
    · rw [abs_of_nonneg h0]
    · rw [abs_of_nonpos h0, mul_neg, Real.cos_neg]
  have hle_pi : 2 * Real.pi * |y.1| ≤ Real.pi := by
    have hs_half : |y.1| ≤ 1 / 2 := by simpa using hs_abs
    nlinarith [Real.pi_pos]
  rw [hcos_abs, Real.arccos_cos (by positivity) hle_pi]

/-- Uniform convergence of Fejér means `fejerMean N f → f` for any `circDist`-Lipschitz function
`f : ℝ → ℂ` (`lem:FejerLip` / `lem:JFourier`). -/
theorem tendstoUniformly_fejerMean {f : ℝ → ℂ} {L : ℝ}
    (hf : ∀ x y : ℝ, ‖f x - f y‖ ≤ L * circDist x y) :
    TendstoUniformly (fun N ↦ fejerMean N f) f atTop := by
  have hL : 0 ≤ L := nonneg_of_circDist_lip hf
  have hcont_f : Continuous f := continuous_of_circDist_lip hf
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have htend : Tendsto (fun N : ℕ ↦ 4 * Real.pi * L * ((N + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)))
      atTop (𝓝 0) := by
    have hpow := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    simpa [mul_zero] using hpow.const_mul (4 * Real.pi * L)
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N₀, hN₀⟩ := htend ε hε
  filter_upwards [eventually_ge_atTop N₀] with N hN x
  have hcont_K : Continuous (fun t : ℝ ↦
      (PaperLib.AddCircle.fejerKernel (N + 1) ((t / (2 * Real.pi) : ℝ) : UnitAddCircle) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_fejerKernel_two_pi N)
  have hint_fx : IntervalIntegrable (fun t : ℝ ↦ f (x - t) *
        (PaperLib.AddCircle.fejerKernel (N + 1) ((t / (2 * Real.pi) : ℝ) : UnitAddCircle) : ℂ))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    ((hcont_f.comp (continuous_const.sub continuous_id)).mul hcont_K).intervalIntegrable _ _
  have hint_c : IntervalIntegrable (fun t : ℝ ↦ f x *
        (PaperLib.AddCircle.fejerKernel (N + 1) ((t / (2 * Real.pi) : ℝ) : UnitAddCircle) : ℂ))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (continuous_const.mul hcont_K).intervalIntegrable _ _
  have hfx_eq : f x = (1 / (2 * Real.pi) : ℂ) * ∫ t in (0 : ℝ)..(2 * Real.pi),
      f x * (PaperLib.AddCircle.fejerKernel (N + 1)
        ((t / (2 * Real.pi) : ℝ) : UnitAddCircle) : ℂ) := by
    rw [intervalIntegral.integral_const_mul, mul_left_comm, intervalIntegral.integral_ofReal,
      show (1 / (2 * Real.pi) : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) by simp,
      ← Complex.ofReal_mul, integral_fejerKernel_two_pi N, Complex.ofReal_one, mul_one]
  have hdiff : fejerMean N f x - f x = (1 / (2 * Real.pi) : ℂ) *
      ∫ t in (0 : ℝ)..(2 * Real.pi),
        (f (x - t) - f x) *
          (PaperLib.AddCircle.fejerKernel (N + 1)
            ((t / (2 * Real.pi) : ℝ) : UnitAddCircle) : ℂ) := by
    conv_lhs => rw [fejerMean_def, hfx_eq]
    rw [← mul_sub, ← intervalIntegral.integral_sub hint_fx hint_c]
    congr 2; ext t; ring
  have hint_sub : IntervalIntegrable (fun t : ℝ ↦
        ‖(f (x - t) - f x) *
          (PaperLib.AddCircle.fejerKernel (N + 1) ((t / (2 * Real.pi) : ℝ) : UnitAddCircle) : ℂ)‖)
      MeasureTheory.volume 0 (2 * Real.pi) := by
    simpa only [← sub_mul] using (hint_fx.sub hint_c).norm
  have hnorm_diff : dist (f x) (fejerMean N f x) ≤
      (1 / (2 * Real.pi)) * ∫ t in (0 : ℝ)..(2 * Real.pi),
        (2 * Real.pi * L * ‖((t / (2 * Real.pi) : ℝ) : UnitAddCircle)‖ ^ (1 / 2 : ℝ)) *
          PaperLib.AddCircle.fejerKernel (N + 1) ((t / (2 * Real.pi) : ℝ) : UnitAddCircle) := by
    rw [dist_comm, Complex.dist_eq, hdiff, norm_mul, norm_div, norm_one, Complex.norm_mul,
      Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (intervalIntegral.norm_integral_le_integral_norm
      (μ := MeasureTheory.volume) Real.two_pi_pos.le).trans ?_
    refine intervalIntegral.integral_mono_on Real.two_pi_pos.le hint_sub ?_
      fun t _ ↦ ?_
    · have hc_norm : Continuous (fun q : UnitAddCircle ↦ ‖q‖ ^ (1 / 2 : ℝ)) :=
        continuous_norm.rpow_const fun _ ↦ Or.inr (by norm_num)
      exact ((continuous_const.mul (hc_norm.comp ((AddCircle.continuous_mk' 1).comp
        (continuous_id.div_const _)))).mul (continuous_fejerKernel_two_pi N)).intervalIntegrable
        _ _
    · rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (PaperLib.AddCircle.fejerKernel_nonneg _ _)]
      refine mul_le_mul_of_nonneg_right ?_ (PaperLib.AddCircle.fejerKernel_nonneg _ _)
      have h1 : ‖f (x - t) - f x‖ ≤ L * circDist (x - t) x := hf (x - t) x
      have hcd : circDist (x - t) x = circDist t 0 := by
        rw [circDist_def, circDist_def, sub_sub_cancel_left, sub_zero, Real.cos_neg]
      have h2 : circDist t 0 = 2 * Real.pi * ‖((t / (2 * Real.pi) : ℝ) : UnitAddCircle)‖ := by
        simpa [mul_div_cancel₀ _ Real.two_pi_pos.ne'] using
          circDist_two_pi_mul_eq (t / (2 * Real.pi))
      have hq_le : ‖((t / (2 * Real.pi) : ℝ) : UnitAddCircle)‖ ≤ 1 :=
        (norm_unitAddCircle_le_half _).trans (by norm_num)
      have hrpow : ‖((t / (2 * Real.pi) : ℝ) : UnitAddCircle)‖ ≤
          ‖((t / (2 * Real.pi) : ℝ) : UnitAddCircle)‖ ^ (1 / 2 : ℝ) := by
        rcases eq_or_lt_of_le
            (norm_nonneg ((t / (2 * Real.pi) : ℝ) : UnitAddCircle)) with h0 | hp
        · rw [← h0]; norm_num
        · exact (Real.rpow_one _).symm.trans_le
            (Real.rpow_le_rpow_of_exponent_ge hp hq_le (by norm_num))
      calc ‖f (x - t) - f x‖ ≤ L * circDist t 0 := hcd ▸ h1
        _ = 2 * Real.pi * L * ‖((t / (2 * Real.pi) : ℝ) : UnitAddCircle)‖ := by rw [h2]; ring
        _ ≤ 2 * Real.pi * L * ‖((t / (2 * Real.pi) : ℝ) : UnitAddCircle)‖ ^ (1 / 2 : ℝ) := by
            gcongr
  have hchange : (1 / (2 * Real.pi)) * ∫ t in (0 : ℝ)..(2 * Real.pi),
        (2 * Real.pi * L * ‖((t / (2 * Real.pi) : ℝ) : UnitAddCircle)‖ ^ (1 / 2 : ℝ)) *
          PaperLib.AddCircle.fejerKernel (N + 1) ((t / (2 * Real.pi) : ℝ) : UnitAddCircle) =
      (2 * Real.pi * L) * ∫ q : UnitAddCircle,
        PaperLib.AddCircle.fejerKernel (N + 1) q * ‖q‖ ^ (1 / 2 : ℝ) := by
    rw [integral_unitAddCircle_scale
      (F := fun q : UnitAddCircle ↦ (2 * Real.pi * L * ‖q‖ ^ (1 / 2 : ℝ)) *
        PaperLib.AddCircle.fejerKernel (N + 1) q),
      show (fun q : UnitAddCircle ↦ (2 * Real.pi * L * ‖q‖ ^ (1 / 2 : ℝ)) *
        PaperLib.AddCircle.fejerKernel (N + 1) q) = fun q : UnitAddCircle ↦
        (2 * Real.pi * L) * (PaperLib.AddCircle.fejerKernel (N + 1) q * ‖q‖ ^ (1 / 2 : ℝ)) from
        funext fun _ ↦ by ring,
      MeasureTheory.integral_const_mul]
  have hmom := PaperLib.AddCircle.integral_fejerKernel_mul_norm_rpow_le (Nat.succ_pos N)
    (α := 1 / 2) (by norm_num) (by norm_num)
  rw [show (3 - 2 * (1 / 2 : ℝ)) / (2 * (1 - (1 / 2 : ℝ))) *
        ((N + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) =
      2 * ((N + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) by ring] at hmom
  have hlt : 4 * Real.pi * L * ((N + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) < ε := by
    have h1 := hN₀ N hN
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
  calc dist (f x) (fejerMean N f x)
      ≤ (2 * Real.pi * L) * ∫ q : UnitAddCircle,
          PaperLib.AddCircle.fejerKernel (N + 1) q * ‖q‖ ^ (1 / 2 : ℝ) :=
        hnorm_diff.trans_eq hchange
    _ ≤ (2 * Real.pi * L) * (2 * ((N + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left hmom (by positivity)
    _ = 4 * Real.pi * L * ((N + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by ring
    _ < ε := hlt

end Papers.arxiv_2603_07088
