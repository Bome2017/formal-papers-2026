/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiantian Zhou, Yutian Lei, "Distribution
   solutions of a static dispersion Schrödinger equation", arXiv:2607.05919,
   https://arxiv.org/abs/2607.05919. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_05919/README.md.
-/

public import Papers.arxiv_2607_05919.Defs
public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Analytic Properties of the Modified Coulomb Kernel

This module establishes the pointwise, differential, and $L^2$ properties of the modified
Coulomb potential $\mathcal{K}_a(x) = (1 - e^{-\|x\|/a}) / \|x\|$ (`20236.tex`, §1–§2):

- Positivity, uniform bound $0 < \mathcal{K}_a(x) \le a^{-1}$, upper bound
  $\mathcal{K}_a(x) \le \|x\|^{-1}$ ($x \neq 0$), strict radial monotonicity, and global
  Lipschitz continuity.
- Splitting $\mathcal{K}_a(x) = 4\pi (G_3(x) - G_{1/a}^{(3)}(x))$ away from $0$, where $G_3$ is
  the Newtonian kernel and $G_\lambda^{(3)}$ is the 3D Yukawa kernel.
- Explicit gradient `\eqref{chu}` (`coulombGrad`), pointwise gradient estimates `\eqref{wang}`,
  explicit Laplacian `\eqref{feng}` (`coulombLaplacian`), and $L^2(\mathbb{R}^3)$ membership of
  both $\nabla \mathcal{K}_a$ and $\Delta \mathcal{K}_a$.

See `CoulombDistribution.lean` for the weak gradient, fundamental solution identity `\eqref{peng}`,
and $L^2$ test-function pairing.

## Source correspondence

- `\eqref{chu}` (`20236.tex:510`), `\eqref{feng}` (`20236.tex:515`), `\eqref{wang}`
  (`20236.tex:519-526`): `hasGradientAt_coulombKernel`, `laplacian_coulombKernel`,
  `norm_coulombGrad_le`, `norm_coulombGrad_le_inv_sq`.
- `\eqref{shen}` (`20236.tex:691`): `tendsto_coulombKernel_zero`, `coulombKernel_lipschitzWith`.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_05919

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Gradient RealInnerProductSpace

/-! ### Positivity, Bounds, Strict Monotonicity, and Lipschitz Continuity -/

section Pointwise

theorem coulombKernel_pos {a : ℝ} (ha : 0 < a) (x : EuclideanSpace ℝ (Fin 3)) :
    0 < coulombKernel a x := by
  rw [coulombKernel_def]
  rcases eq_or_ne x 0 with rfl | hx
  · simpa using inv_pos.mpr ha
  · have hs : 0 < a⁻¹ * ‖x‖ := mul_pos (inv_pos.mpr ha) (norm_pos_iff.mpr hx)
    rw [CoulombEigenfunction.yukawaCoulombAux_eq_of_pos hs]
    refine mul_pos (inv_pos.mpr ha) (div_pos (sub_pos.mpr ?_) hs)
    exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs)

theorem coulombKernel_nonneg {a : ℝ} (ha : 0 ≤ a) (x : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ coulombKernel a x := by
  rw [coulombKernel_def]
  exact mul_nonneg (inv_nonneg.mpr ha) (CoulombEigenfunction.yukawaCoulombAux_nonneg _)

theorem coulombKernel_le_inv {a : ℝ} (ha : 0 < a) (x : EuclideanSpace ℝ (Fin 3)) :
    coulombKernel a x ≤ a⁻¹ := by
  rw [coulombKernel_def]
  exact mul_le_of_le_one_right (inv_nonneg.mpr ha.le)
    (CoulombEigenfunction.yukawaCoulombAux_le_one
      (mul_nonneg (inv_nonneg.mpr ha.le) (norm_nonneg x)))

theorem coulombKernel_le_inv_norm {a : ℝ} (ha : 0 < a) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ≠ 0) : coulombKernel a x ≤ ‖x‖⁻¹ := by
  rw [coulombKernel_eq_of_ne_zero ha hx, div_eq_mul_inv]
  refine mul_le_of_le_one_left (inv_nonneg.mpr (norm_nonneg x)) ?_
  linarith [Real.exp_pos (-‖x‖ / a)]

theorem coulombKernel_mul_norm_le_one {a : ℝ} (ha : 0 < a) (x : EuclideanSpace ℝ (Fin 3)) :
    coulombKernel a x * ‖x‖ ≤ 1 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · calc coulombKernel a x * ‖x‖ ≤ ‖x‖⁻¹ * ‖x‖ :=
          mul_le_mul_of_nonneg_right (coulombKernel_le_inv_norm ha hx) (norm_nonneg x)
      _ = 1 := inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)

theorem coulombKernel_lower_bound {a : ℝ} (ha : 0 < a) {r : ℝ} (_ : 0 ≤ r)
    {x : EuclideanSpace ℝ (Fin 3)} (hxr : r ≤ ‖x‖) :
    (1 - Real.exp (-r / a)) * ‖x‖⁻¹ ≤ coulombKernel a x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simpa using inv_nonneg.mpr ha.le
  · rw [coulombKernel_eq_of_ne_zero ha hx, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_right (sub_le_sub_left ?_ 1) (inv_nonneg.mpr (norm_nonneg x))
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hxr) ha.le)

private lemma strictAnti_radial_coulomb {a : ℝ} (ha : 0 < a) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁)
    (hr : r₁ < r₂) : (1 - Real.exp (-r₂ / a)) / r₂ < (1 - Real.exp (-r₁ / a)) / r₁ := by
  have hdrv : ∀ t : ℝ, t ∈ Ioo 0 (r₂ + 1) →
      deriv (fun s : ℝ ↦ (1 - Real.exp (-s / a)) / s) t < 0 := fun t ht ↦ by
    have htpos : 0 < t := ht.1
    have hd : HasDerivAt (fun s : ℝ ↦ (1 - Real.exp (-s / a)) / s)
        ((-1 + (t / a + 1) * Real.exp (-t / a)) / t ^ 2) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ -s / a) (-a⁻¹) t := by
        simpa [neg_div, div_eq_mul_inv] using (hasDerivAt_id t).neg.div_const a
      have h1 : HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-s / a)) (a⁻¹ * Real.exp (-t / a)) t := by
        refine (hlin.exp.const_sub 1).congr_deriv ?_
        ring
      refine (h1.div (hasDerivAt_id t) htpos.ne').congr_deriv ?_
      simp only [id_eq]
      field_simp [ha.ne', htpos.ne']; ring
    rw [hd.deriv]
    refine div_neg_of_neg_of_pos ?_ (sq_pos_of_pos htpos)
    have hexp : 1 + t / a < Real.exp (t / a) := by
      linarith [Real.add_one_lt_exp (div_pos htpos ha).ne']
    have hneg : (t / a + 1) * Real.exp (-t / a) < 1 := by
      rw [neg_div, Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
      linarith
    linarith
  have hc : ContinuousOn (fun s : ℝ ↦ (1 - Real.exp (-s / a)) / s) (Icc r₁ r₂) := by
    refine ContinuousOn.div ?_ continuousOn_id fun s hs ↦ (hr₁.trans_le hs.1).ne'
    exact (continuous_const.sub (Real.continuous_exp.comp
      (continuous_id.neg.div_const a))).continuousOn
  have hanti : StrictAntiOn (fun s : ℝ ↦ (1 - Real.exp (-s / a)) / s) (Icc r₁ r₂) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc r₁ r₂) hc fun s hs ↦ ?_
    rw [interior_Icc] at hs
    exact hdrv s ⟨hr₁.trans hs.1, hs.2.trans (lt_add_one r₂)⟩
  exact hanti ⟨le_rfl, hr.le⟩ ⟨hr.le, le_rfl⟩ hr

theorem coulombKernel_lt_coulombKernel_of_norm_lt {a : ℝ} (ha : 0 < a)
    {x y : EuclideanSpace ℝ (Fin 3)} (h : ‖x‖ < ‖y‖) :
    coulombKernel a y < coulombKernel a x := by
  have hy0 : y ≠ 0 := fun h0 ↦ by subst h0; simp at h; linarith [norm_nonneg x]
  rw [coulombKernel_eq_of_ne_zero ha hy0]
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [coulombKernel_zero]
    have hs : 0 < ‖y‖ / a := div_pos (norm_pos_iff.mpr hy0) ha
    have hlt : 1 - Real.exp (-‖y‖ / a) < ‖y‖ / a := by
      have hexp : 1 - ‖y‖ / a < Real.exp (-‖y‖ / a) := by
        have h1 := Real.add_one_lt_exp (neg_ne_zero.mpr hs.ne')
        rw [neg_div]
        linarith
      linarith
    rw [div_lt_iff₀ (norm_pos_iff.mpr hy0)]
    calc 1 - Real.exp (-‖y‖ / a) < ‖y‖ / a := hlt
      _ = a⁻¹ * ‖y‖ := by ring
  · rw [coulombKernel_eq_of_ne_zero ha hx0]
    exact strictAnti_radial_coulomb ha (norm_pos_iff.mpr hx0) h

theorem coulombKernel_le_coulombKernel_of_norm_le {a : ℝ} (ha : 0 < a)
    {x y : EuclideanSpace ℝ (Fin 3)} (h : ‖x‖ ≤ ‖y‖) :
    coulombKernel a y ≤ coulombKernel a x := by
  rcases h.lt_or_eq with hlt | heq
  · exact (coulombKernel_lt_coulombKernel_of_norm_lt ha hlt).le
  · simp [coulombKernel_def, heq]

theorem abs_coulombKernel_sub_le {a : ℝ} (ha : 0 < a)
    (x y : EuclideanSpace ℝ (Fin 3)) :
    |coulombKernel a x - coulombKernel a y| ≤ (2 * a ^ 2)⁻¹ * ‖x - y‖ := by
  rw [coulombKernel_def, coulombKernel_def, ← mul_sub, abs_mul,
    abs_of_pos (inv_pos.mpr ha)]
  have h1 := CoulombEigenfunction.abs_yukawaCoulombAux_sub_le
    (mul_nonneg (inv_pos.mpr ha).le (norm_nonneg x))
    (mul_nonneg (inv_pos.mpr ha).le (norm_nonneg y))
  have h2 : |a⁻¹ * ‖x‖ - a⁻¹ * ‖y‖| ≤ a⁻¹ * ‖x - y‖ := by
    rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr ha)]
    exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le x y) (inv_pos.mpr ha).le
  calc a⁻¹ * |CoulombEigenfunction.yukawaCoulombAux (a⁻¹ * ‖x‖) -
          CoulombEigenfunction.yukawaCoulombAux (a⁻¹ * ‖y‖)|
      ≤ a⁻¹ * ((1 / 2 : ℝ) * (a⁻¹ * ‖x - y‖)) :=
        mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 (by norm_num)))
          (inv_pos.mpr ha).le
    _ = (2 * a ^ 2)⁻¹ * ‖x - y‖ := by field_simp [ha.ne']

theorem coulombKernel_lipschitzWith {a : ℝ} (ha : 0 < a) :
    LipschitzWith ⟨(2 * a ^ 2)⁻¹, by positivity⟩ (coulombKernel a) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, dist_eq_norm]
  exact abs_coulombKernel_sub_le ha x y

theorem continuous_coulombKernel {a : ℝ} (ha : 0 < a) :
    Continuous (coulombKernel a) :=
  (coulombKernel_lipschitzWith ha).continuous

theorem tendsto_coulombKernel_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (coulombKernel a) (𝓝 0) (𝓝 a⁻¹) := by
  simpa [coulombKernel_zero] using (continuous_coulombKernel ha).continuousAt (x := 0) |>.tendsto

theorem tendsto_coulombKernel_cocompact {a : ℝ} (ha : 0 < a) :
    Tendsto (coulombKernel a) (cocompact (EuclideanSpace ℝ (Fin 3))) (𝓝 0) := by
  refine squeeze_zero' (g := fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖⁻¹)
    (Eventually.of_forall fun x ↦ coulombKernel_nonneg ha.le x) ?_ ?_
  · filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop (0 : ℝ)] with x hx
    exact coulombKernel_le_inv_norm ha (norm_pos_iff.mp hx)
  · exact tendsto_inv_atTop_zero.comp tendsto_norm_cocompact_atTop

theorem tendsto_coulombKernel_mul_norm_cocompact {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x : EuclideanSpace ℝ (Fin 3) ↦ coulombKernel a x * ‖x‖)
      (cocompact (EuclideanSpace ℝ (Fin 3))) (𝓝 1) := by
  have hexp : Tendsto (fun x : EuclideanSpace ℝ (Fin 3) ↦ 1 - Real.exp (-‖x‖ / a))
      (cocompact (EuclideanSpace ℝ (Fin 3))) (𝓝 1) := by
    have h0 : Tendsto (fun x : EuclideanSpace ℝ (Fin 3) ↦ -‖x‖ / a)
        (cocompact (EuclideanSpace ℝ (Fin 3))) atBot :=
      (Filter.tendsto_neg_atTop_atBot.comp tendsto_norm_cocompact_atTop).atBot_div_const ha
    simpa using tendsto_const_nhds.sub (Real.tendsto_exp_atBot.comp h0)
  refine hexp.congr' ?_
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop (0 : ℝ)] with x hx
  have hx0 : x ≠ 0 := norm_pos_iff.mp hx
  rw [coulombKernel_eq_of_ne_zero ha hx0, div_mul_cancel₀ _ hx.ne']

theorem tendsto_coulombKernel_sub_div {a : ℝ} (ha : 0 < a) (y : EuclideanSpace ℝ (Fin 3)) :
    Tendsto (fun x : EuclideanSpace ℝ (Fin 3) ↦ coulombKernel a (x - y) / coulombKernel a x)
      (cocompact (EuclideanSpace ℝ (Fin 3))) (𝓝 1) := by
  have h1 := tendsto_coulombKernel_mul_norm_cocompact ha
  have hsub_cc : Tendsto (fun x : EuclideanSpace ℝ (Fin 3) ↦ x - y)
      (cocompact (EuclideanSpace ℝ (Fin 3))) (cocompact (EuclideanSpace ℝ (Fin 3))) := by
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded, Filter.tendsto_atTop]
    intro b
    rw [Metric.cobounded_eq_cocompact]
    filter_upwards [tendsto_norm_cocompact_atTop.eventually_ge_atTop (b + ‖y‖)] with x hx
    linarith [norm_sub_norm_le x y]
  have h1' : Tendsto (fun x : EuclideanSpace ℝ (Fin 3) ↦ coulombKernel a (x - y) * ‖x - y‖)
      (cocompact (EuclideanSpace ℝ (Fin 3))) (𝓝 1) := h1.comp hsub_cc
  have hnorm : Tendsto (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖ / ‖x - y‖)
      (cocompact (EuclideanSpace ℝ (Fin 3))) (𝓝 1) := by
    have hinv : Tendsto (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖ / ‖x‖)
        (cocompact (EuclideanSpace ℝ (Fin 3))) (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_norm_cocompact_atTop
    have hup : ∀ᶠ x in cocompact (EuclideanSpace ℝ (Fin 3)),
        1 - ‖y‖ / ‖x‖ ≤ ‖x - y‖ / ‖x‖ ∧ ‖x - y‖ / ‖x‖ ≤ 1 + ‖y‖ / ‖x‖ := by
      filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop ‖y‖] with x hx
      have hxpos : 0 < ‖x‖ := (norm_nonneg y).trans_lt hx
      have htri1 : ‖x‖ - ‖y‖ ≤ ‖x - y‖ := norm_sub_norm_le x y
      have htri2 : ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
      constructor
      · rw [sub_le_iff_le_add]
        calc (1 : ℝ) = ‖x‖ / ‖x‖ := (div_self hxpos.ne').symm
          _ ≤ (‖x - y‖ + ‖y‖) / ‖x‖ := div_le_div_of_nonneg_right (by linarith) hxpos.le
          _ = ‖x - y‖ / ‖x‖ + ‖y‖ / ‖x‖ := add_div _ _ _
      · calc ‖x - y‖ / ‖x‖ ≤ (‖x‖ + ‖y‖) / ‖x‖ := div_le_div_of_nonneg_right htri2 hxpos.le
          _ = 1 + ‖y‖ / ‖x‖ := by rw [add_div, div_self hxpos.ne']
    have hsub_div : Tendsto (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x - y‖ / ‖x‖)
        (cocompact (EuclideanSpace ℝ (Fin 3))) (𝓝 1) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using tendsto_const_nhds.sub hinv)
        (by simpa using tendsto_const_nhds.add hinv)
        (hup.mono fun _ h ↦ h.1) (hup.mono fun _ h ↦ h.2)
    simpa using ((tendsto_inv₀ one_ne_zero).comp hsub_div).congr (fun x ↦ by simp [inv_div])
  have hquot : Tendsto (fun x ↦ (coulombKernel a (x - y) * ‖x - y‖) /
        (coulombKernel a x * ‖x‖) * (‖x‖ / ‖x - y‖))
      (cocompact (EuclideanSpace ℝ (Fin 3))) (𝓝 (1 / 1 * 1)) :=
    (h1'.div h1 one_ne_zero).mul hnorm
  rw [div_one, mul_one] at hquot
  refine hquot.congr' ?_
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop ‖y‖] with x hx
  have hxpos : 0 < ‖x‖ := (norm_nonneg y).trans_lt hx
  have hxypos : 0 < ‖x - y‖ := sub_pos.mpr hx |>.trans_le (norm_sub_norm_le x y)
  have hK : coulombKernel a x ≠ 0 := (coulombKernel_pos ha x).ne'
  field_simp [hK, hxpos.ne', hxypos.ne']

end Pointwise

/-! ### Splitting via Newtonian and Yukawa Kernels -/

section Splitting

theorem coulombKernel_eq_four_pi_sub {a : ℝ} (ha : 0 < a)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    coulombKernel a x =
      4 * Real.pi * (TauCeti.newtonianKernel 3 x - CoulombEigenfunction.yukawaKernel a⁻¹ x) := by
  rw [coulombKernel_eq_of_ne_zero ha hx, TauCeti.newtonianKernel_three,
    CoulombEigenfunction.yukawaKernel_three (inv_pos.mpr ha) hx]
  have hnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hpi : (4 * Real.pi * ‖x‖ : ℝ) ≠ 0 := by positivity
  rw [show -a⁻¹ * ‖x‖ = -‖x‖ / a by ring]
  field_simp [hpi, hnorm]

theorem locallyIntegrable_coulombKernel {a : ℝ} (ha : 0 < a) :
    LocallyIntegrable (coulombKernel a) volume :=
  (continuous_coulombKernel ha).locallyIntegrable

end Splitting

/-! ### Classical Gradient, Laplacian, and $L^2$ Bounds -/

section Calculus

/-- Explicit gradient field of $\mathcal{K}_a$ away from the origin (`\eqref{chu}`), extended by
$0$ at the origin. -/
def coulombGrad (a : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  ((-1 + (‖x‖ / a + 1) * Real.exp (-‖x‖ / a)) / ‖x‖ ^ 3) • x

theorem coulombGrad_def (a : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    coulombGrad a x = ((-1 + (‖x‖ / a + 1) * Real.exp (-‖x‖ / a)) / ‖x‖ ^ 3) • x := by
  rw [coulombGrad]

@[simp]
theorem coulombGrad_zero (a : ℝ) : coulombGrad a 0 = 0 := by
  simp [coulombGrad_def]

@[simp]
theorem coulombGrad_neg (a : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    coulombGrad a (-x) = -coulombGrad a x := by
  simp [coulombGrad_def, norm_neg, smul_neg]

/-- Explicit Laplacian of $\mathcal{K}_a$ away from the origin (`\eqref{feng}`), extended by $0$
at the origin. -/
def coulombLaplacian (a : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -Real.exp (-‖x‖ / a) / (a ^ 2 * ‖x‖)

theorem coulombLaplacian_def (a : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    coulombLaplacian a x = -Real.exp (-‖x‖ / a) / (a ^ 2 * ‖x‖) := by
  rw [coulombLaplacian]

@[simp]
theorem coulombLaplacian_zero (a : ℝ) : coulombLaplacian a 0 = 0 := by
  simp [coulombLaplacian_def]

theorem coulombLaplacian_eq_yukawaKernel {a : ℝ} (ha : 0 < a)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    coulombLaplacian a x = -(4 * Real.pi / a ^ 2) * CoulombEigenfunction.yukawaKernel a⁻¹ x := by
  rw [coulombLaplacian_def, CoulombEigenfunction.yukawaKernel_three (inv_pos.mpr ha) hx]
  have hnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  rw [show -a⁻¹ * ‖x‖ = -‖x‖ / a by ring]
  field_simp [ha.ne', Real.pi_ne_zero, hnorm]

theorem one_sub_one_add_mul_exp_neg_bounds {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ 1 - (1 + s) * Real.exp (-s) ∧ 1 - (1 + s) * Real.exp (-s) ≤ s ^ 2 / 2 ∧
      1 - (1 + s) * Real.exp (-s) < 1 := by
  have hexp_pos : 0 < Real.exp s := Real.exp_pos s
  have hexp_ge : 1 + s ≤ Real.exp s := by linarith [Real.add_one_le_exp s]
  have h1 : 0 ≤ 1 - (1 + s) * Real.exp (-s) := by
    rw [sub_nonneg, Real.exp_neg, ← div_eq_mul_inv]
    exact (div_le_one hexp_pos).mpr hexp_ge
  have h3 : 1 - (1 + s) * Real.exp (-s) < 1 := by
    have : 0 < (1 + s) * Real.exp (-s) := mul_pos (by linarith) (Real.exp_pos _)
    linarith
  have hderiv : ∀ t : ℝ, HasDerivAt (fun r : ℝ ↦ r ^ 2 / 2 - 1 + (1 + r) * Real.exp (-r))
      (t * (1 - Real.exp (-t))) t := fun t ↦ by
    have hA : HasDerivAt (fun r : ℝ ↦ r ^ 2 / 2 - 1) t t := by
      refine (((hasDerivAt_pow 2 t).div_const 2).sub_const 1).congr_deriv ?_
      ring
    have hB : HasDerivAt (fun r : ℝ ↦ (1 + r) * Real.exp (-r))
        (1 * Real.exp (-t) + (1 + t) * (-Real.exp (-t))) t := by
      have hid : HasDerivAt (fun r : ℝ ↦ r) 1 t := hasDerivAt_id t
      have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (-r)) (-Real.exp (-t)) t := by
        simpa using hid.neg.exp
      refine ((hid.const_add 1).mul hexp).congr_deriv ?_
      ring
    refine (hA.add hB).congr_deriv ?_
    ring
  have hmono : (0 : ℝ) ^ 2 / 2 - 1 + (1 + 0) * Real.exp (-0) ≤
      s ^ 2 / 2 - 1 + (1 + s) * Real.exp (-s) := by
    refine (monotoneOn_of_deriv_nonneg
      (f := fun r : ℝ ↦ r ^ 2 / 2 - 1 + (1 + r) * Real.exp (-r))
      (convex_Ici 0) ?_ ?_ ?_) (le_refl 0) hs hs
    · exact Continuous.continuousOn (by fun_prop)
    · exact Differentiable.differentiableOn fun t ↦ (hderiv t).differentiableAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hderiv t).deriv]
      exact mul_nonneg (le_of_lt ht)
        (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_of_lt ht))))
  norm_num at hmono
  exact ⟨h1, by linarith, h3⟩

theorem norm_coulombGrad_le {a : ℝ} (ha : 0 < a) (x : EuclideanSpace ℝ (Fin 3)) :
    ‖coulombGrad a x‖ ≤ (2 * a ^ 2)⁻¹ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp only [coulombGrad_zero, norm_zero]; positivity
  rw [coulombGrad_def, norm_smul, Real.norm_eq_abs, abs_div,
    abs_of_pos (pow_pos (norm_pos_iff.mpr hx) 3)]
  set s := ‖x‖ / a
  have hs : 0 < s := div_pos (norm_pos_iff.mpr hx) ha
  have hbounds := one_sub_one_add_mul_exp_neg_bounds hs.le
  have heq : |-1 + (s + 1) * Real.exp (-s)| = 1 - (1 + s) * Real.exp (-s) := by
    rw [show -1 + (s + 1) * Real.exp (-s) = -(1 - (1 + s) * Real.exp (-s)) by ring, abs_neg,
      abs_of_nonneg hbounds.1]
  have hs_eq : -‖x‖ / a = -s := by ring
  rw [hs_eq, heq]
  have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  calc (1 - (1 + s) * Real.exp (-s)) / ‖x‖ ^ 3 * ‖x‖
      = (1 - (1 + s) * Real.exp (-s)) / ‖x‖ ^ 2 := by field_simp [hnorm_pos.ne']
    _ ≤ (s ^ 2 / 2) / ‖x‖ ^ 2 := div_le_div_of_nonneg_right hbounds.2.1 (sq_nonneg _)
    _ = (2 * a ^ 2)⁻¹ := by simp only [s]; field_simp [ha.ne', hnorm_pos.ne']

theorem norm_coulombGrad_le_inv_sq {a : ℝ} (ha : 0 < a) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ≠ 0) : ‖coulombGrad a x‖ ≤ ‖x‖ ^ (-2 : ℝ) := by
  rw [coulombGrad_def, norm_smul, Real.norm_eq_abs, abs_div,
    abs_of_pos (pow_pos (norm_pos_iff.mpr hx) 3)]
  set s := ‖x‖ / a
  have hbounds := one_sub_one_add_mul_exp_neg_bounds (div_nonneg (norm_nonneg x) ha.le)
  have heq : |-1 + (s + 1) * Real.exp (-s)| = 1 - (1 + s) * Real.exp (-s) := by
    rw [show -1 + (s + 1) * Real.exp (-s) = -(1 - (1 + s) * Real.exp (-s)) by ring, abs_neg,
      abs_of_nonneg hbounds.1]
  have hs_eq : -‖x‖ / a = -s := by ring
  rw [hs_eq, heq]
  have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  calc (1 - (1 + s) * Real.exp (-s)) / ‖x‖ ^ 3 * ‖x‖
      = (1 - (1 + s) * Real.exp (-s)) / ‖x‖ ^ 2 := by field_simp [hnorm_pos.ne']
    _ ≤ 1 / ‖x‖ ^ 2 := div_le_div_of_nonneg_right hbounds.2.2.le (sq_nonneg _)
    _ = ‖x‖ ^ (-2 : ℝ) := by
        rw [← Real.rpow_natCast ‖x‖ 2, Real.rpow_neg (norm_nonneg x), one_div]
        norm_num

theorem coulombRadial_hasDerivAt {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    HasDerivAt (fun t : ℝ ↦ (1 - Real.exp (-t / a)) / t)
      ((-1 + (r / a + 1) * Real.exp (-r / a)) / r ^ 2) r := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -t / a) (-a⁻¹) r := by
    simpa [neg_div, div_eq_mul_inv] using (hasDerivAt_id r).neg.div_const a
  have hexp : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-t / a)) (a⁻¹ * Real.exp (-r / a)) r := by
    refine (h1.exp.const_sub 1).congr_deriv ?_
    ring
  refine (hexp.div (hasDerivAt_id r) hr.ne').congr_deriv ?_
  simp only [id_eq]
  field_simp [ha.ne', hr.ne']; ring

theorem hasFDerivAt_coulombKernel {a : ℝ} (ha : 0 < a) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ≠ 0) :
    HasFDerivAt (coulombKernel a) (innerSL ℝ (coulombGrad a x)) x := by
  have heq : coulombKernel a =ᶠ[𝓝 x] fun y : EuclideanSpace ℝ (Fin 3) ↦
      (1 - Real.exp (-‖y‖ / a)) / ‖y‖ :=
    Filter.mem_of_superset (isOpen_ne.mem_nhds hx) fun y hy ↦ coulombKernel_eq_of_ne_zero ha hy
  refine HasFDerivAt.congr_of_eventuallyEq ?_ heq
  have hnorm : HasFDerivAt (norm : EuclideanSpace ℝ (Fin 3) → ℝ) (‖x‖⁻¹ • innerSL ℝ x) x := by
    simpa [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one] using
      TauCeti.hasFDerivAt_norm_rpow_of_ne (E := EuclideanSpace ℝ (Fin 3)) 1 hx
  have hcomp := (coulombRadial_hasDerivAt ha (norm_pos_iff.mpr hx)).comp_hasFDerivAt x hnorm
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, coulombGrad_def,
    real_inner_smul_left]
  have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  field_simp [hnorm_pos.ne']

theorem hasGradientAt_coulombKernel {a : ℝ} (ha : 0 < a) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ≠ 0) : HasGradientAt (coulombKernel a) (coulombGrad a x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hasFDerivAt_coulombKernel ha hx).congr_fderiv ?_
  ext v
  simp [InnerProductSpace.toDual_apply_apply]

theorem gradient_coulombKernel {a : ℝ} (ha : 0 < a) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    ∇ (coulombKernel a) x = coulombGrad a x :=
  (hasGradientAt_coulombKernel ha hx).gradient

theorem contDiffOn_coulombKernel {a : ℝ} (ha : 0 < a) :
    ContDiffOn ℝ ⊤ (coulombKernel a) {0}ᶜ := by
  have hsub : Set.EqOn (coulombKernel a)
      (fun y : EuclideanSpace ℝ (Fin 3) ↦ (1 - Real.exp (-‖y‖ / a)) / ‖y‖) {0}ᶜ :=
    fun y hy ↦ coulombKernel_eq_of_ne_zero ha hy
  refine ContDiffOn.congr ?_ hsub
  have hnorm : ContDiffOn ℝ ⊤ (norm : EuclideanSpace ℝ (Fin 3) → ℝ) {0}ᶜ :=
    fun y hy ↦ (contDiffAt_norm (𝕜 := ℝ) hy).contDiffWithinAt
  have hexp : ContDiffOn ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin 3) ↦ 1 - Real.exp (-‖y‖ / a)) {0}ᶜ :=
    contDiffOn_const.sub ((Real.contDiff_exp.contDiffOn).comp (hnorm.neg.div_const a)
      fun _ _ ↦ Set.mem_univ _)
  exact hexp.div hnorm fun y hy ↦ norm_ne_zero_iff.mpr hy

theorem contDiffAt_coulombKernel {a : ℝ} (ha : 0 < a) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ≠ 0) : ContDiffAt ℝ ⊤ (coulombKernel a) x :=
  (contDiffOn_coulombKernel ha).contDiffAt (isOpen_ne.mem_nhds hx)

private lemma laplacian_comp_norm_sq_local {q : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hq : ContDiffAt ℝ 2 q (‖x‖ ^ 2)) :
    Δ (fun y : EuclideanSpace ℝ (Fin 3) ↦ q (‖y‖ ^ 2)) x =
      4 * ‖x‖ ^ 2 * deriv (deriv q) (‖x‖ ^ 2) + 6 * deriv q (‖x‖ ^ 2) := by
  have hcomp := hq.laplacian_comp (q := fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖ ^ 2)
    (contDiff_norm_sq ℝ).contDiffAt
  have hgrad : ∇ (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖ ^ 2) x = (2 : ℝ) • x := by
    refine HasGradientAt.gradient ?_
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (hasStrictFDerivAt_norm_sq x).hasFDerivAt.congr_fderiv ?_
    ext v
    simp [InnerProductSpace.toDual_apply_apply]
  change Δ (q ∘ fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖ ^ 2) x = _
  rw [hcomp, hgrad, norm_smul, Real.norm_ofNat, mul_pow, TauCeti.laplacian_norm_sq,
    finrank_euclideanSpace_fin]
  ring

theorem laplacian_coulombKernel {a : ℝ} (ha : 0 < a) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ≠ 0) : Δ (coulombKernel a) x = coulombLaplacian a x := by
  let q : ℝ → ℝ := fun s ↦ (1 - Real.exp (-√s / a)) / √s
  have heq : coulombKernel a =ᶠ[𝓝 x] fun y : EuclideanSpace ℝ (Fin 3) ↦ q (‖y‖ ^ 2) := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    simp only [q, Real.sqrt_sq (norm_nonneg y)]
    exact coulombKernel_eq_of_ne_zero ha hy
  rw [(laplacian_congr_nhds heq).self_of_nhds]
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hs0 : 0 < ‖x‖ ^ 2 := sq_pos_of_pos hx0
  have hq : ContDiffAt ℝ 2 q (‖x‖ ^ 2) := by
    have hsqrt : ContDiffAt ℝ 2 Real.sqrt (‖x‖ ^ 2) := Real.contDiffAt_sqrt hs0.ne'
    exact (contDiffAt_const.sub
      (Real.contDiff_exp.contDiffAt.comp _ ((hsqrt.neg).div_const a))).div
      hsqrt (Real.sqrt_pos.mpr hs0).ne'
  rw [laplacian_comp_norm_sq_local hq]
  let g : ℝ → ℝ := fun s ↦ -1 + (√s / a + 1) * Real.exp (-√s / a)
  let h : ℝ → ℝ := fun s ↦ 2 * s * √s
  have hq1 : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt q (g s / h s) s := fun s hs ↦ by
    have hspos : 0 < s := mem_Ioi.mp hs
    have hsq : HasDerivAt Real.sqrt (2 * √s)⁻¹ s := by
      simpa only [one_div] using Real.hasDerivAt_sqrt hspos.ne'
    have hcomp := (coulombRadial_hasDerivAt ha (Real.sqrt_pos.mpr hspos)).comp s hsq
    refine hcomp.congr_deriv ?_
    have hsq0 : √s ≠ 0 := (Real.sqrt_pos.mpr hspos).ne'
    simp only [g, h]
    rw [Real.sq_sqrt hspos.le]
    field_simp [hsq0, hspos.ne']
  have hqd1 : deriv q =ᶠ[𝓝 (‖x‖ ^ 2)] fun s ↦ g s / h s :=
    Filter.mem_of_superset (isOpen_Ioi.mem_nhds hs0) fun s hs ↦ (hq1 s hs).deriv
  have hsq_x : √(‖x‖ ^ 2) = ‖x‖ := Real.sqrt_sq (norm_nonneg x)
  have hg_drv : HasDerivAt g (-(1 / (2 * a ^ 2)) * Real.exp (-‖x‖ / a)) (‖x‖ ^ 2) := by
    let φ : ℝ → ℝ := fun r ↦ -1 + (r / a + 1) * Real.exp (-r / a)
    have hφ : HasDerivAt φ (-(‖x‖ / a ^ 2) * Real.exp (-‖x‖ / a)) √(‖x‖ ^ 2) := by
      rw [hsq_x]
      have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (-r / a)) (-a⁻¹ * Real.exp (-‖x‖ / a)) ‖x‖ := by
        have hlin : HasDerivAt (fun r : ℝ ↦ -r / a) (-a⁻¹) ‖x‖ := by
          simpa [neg_div, div_eq_mul_inv] using (hasDerivAt_id ‖x‖).neg.div_const a
        refine hlin.exp.congr_deriv ?_
        ring
      have hl : HasDerivAt (fun r : ℝ ↦ r / a + 1) a⁻¹ ‖x‖ := by
        simpa using ((hasDerivAt_id ‖x‖).div_const a).add_const 1
      have hmul := (hl.mul hexp).const_add (-1)
      refine hmul.congr_deriv ?_
      field_simp [ha.ne']; ring
    have hsq : HasDerivAt Real.sqrt (2 * ‖x‖)⁻¹ (‖x‖ ^ 2) := by
      simpa only [one_div, hsq_x] using Real.hasDerivAt_sqrt hs0.ne'
    have hcomp := hφ.comp (‖x‖ ^ 2) hsq
    refine hcomp.congr_deriv ?_
    field_simp [ha.ne', hx0.ne']
  have hh_drv : HasDerivAt h (3 * ‖x‖) (‖x‖ ^ 2) := by
    have h1 : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 (‖x‖ ^ 2) := by
      simpa using (hasDerivAt_id (‖x‖ ^ 2)).const_mul 2
    have h2 : HasDerivAt Real.sqrt (2 * ‖x‖)⁻¹ (‖x‖ ^ 2) := by
      simpa only [one_div, hsq_x] using Real.hasDerivAt_sqrt hs0.ne'
    have hm := h1.mul h2
    refine hm.congr_deriv ?_
    rw [hsq_x]
    field_simp [hx0.ne']; ring
  have hdiv : HasDerivAt (fun s ↦ g s / h s)
      ((-(1 / (2 * a ^ 2)) * Real.exp (-‖x‖ / a) * h (‖x‖ ^ 2) - g (‖x‖ ^ 2) * (3 * ‖x‖)) /
        (h (‖x‖ ^ 2)) ^ 2) (‖x‖ ^ 2) :=
    hg_drv.div hh_drv (by simp only [h, hsq_x]; positivity)
  have hq2 : deriv (deriv q) (‖x‖ ^ 2) =
      ((-(1 / (2 * a ^ 2)) * Real.exp (-‖x‖ / a)) * h (‖x‖ ^ 2) - g (‖x‖ ^ 2) * (3 * ‖x‖)) /
        (h (‖x‖ ^ 2)) ^ 2 := by
    rw [hqd1.deriv_eq, hdiv.deriv]
  rw [hq2, (hq1 (‖x‖ ^ 2) hs0).deriv, coulombLaplacian_def]
  simp only [h, g, hsq_x]
  field_simp [ha.ne', hx0.ne']
  ring

/-! ### $L^2(\mathbb{R}^3)$ Membership of $\nabla \mathcal{K}_a$ and $\Delta \mathcal{K}_a$ -/

theorem memLp_coulombGrad {a : ℝ} (ha : 0 < a) :
    MemLp (coulombGrad a) 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))) := by
  have hmeas : AEStronglyMeasurable (coulombGrad a) volume := by
    have hm : Measurable fun x ↦ coulombGrad a x := by
      simp_rw [coulombGrad_def]
      exact (((measurable_const.add ((continuous_norm.measurable.div_const a).add
        measurable_const |>.mul (Real.continuous_exp.measurable.comp
          (continuous_norm.measurable.neg.div_const a))))).div
        (continuous_norm.measurable.pow_const 3)).smul measurable_id
    exact hm.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  have h1 : IntegrableOn (fun x ↦ ‖coulombGrad a x‖ ^ 2)
      (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) volume := by
    refine (integrableOn_const (C := ((2 * a ^ 2)⁻¹) ^ 2)
      (hs := measure_closedBall_lt_top.ne)).mono' (hmeas.norm.pow 2).restrict ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_coulombGrad_le ha x) 2
  have hcompl : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖coulombGrad a x‖ ^ 2)
      (closedBall 0 1)ᶜ volume := by
    have hpow : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖ ^ (-4 : ℝ))
        (closedBall 0 1)ᶜ volume := by
      rw [TauCeti.integrableOn_norm_rpow_compl_closedBall_iff zero_lt_one,
        finrank_euclideanSpace_fin]
      norm_num
    refine hpow.mono' (hmeas.norm.pow 2).restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_closedBall.compl] with x hx
    have hx0 : x ≠ 0 := by
      intro h0; subst h0; simp at hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    calc ‖coulombGrad a x‖ ^ 2
        ≤ (‖x‖ ^ (-2 : ℝ)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _)
            (norm_coulombGrad_le_inv_sq ha hx0) 2
      _ = ‖x‖ ^ (-4 : ℝ) := by
          rw [← Real.rpow_natCast (‖x‖ ^ (-2 : ℝ)) 2, ← Real.rpow_mul (norm_nonneg x)]
          norm_num
  exact integrableOn_univ.mp (by rw [← union_compl_self (closedBall 0 1)]; exact h1.union hcompl)

theorem memLp_coulombLaplacian {a : ℝ} (ha : 0 < a) :
    MemLp (coulombLaplacian a) 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))) := by
  have hmeas : AEStronglyMeasurable (coulombLaplacian a) volume := by
    have hm : Measurable fun x ↦ coulombLaplacian a x := by
      simp_rw [coulombLaplacian_def]
      exact (Real.continuous_exp.measurable.comp
        (continuous_norm.measurable.neg.div_const a)).neg.div
        (measurable_const.mul continuous_norm.measurable)
    exact hm.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  have hball : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖coulombLaplacian a x‖ ^ 2)
      (closedBall 0 1) volume := by
    have hpow : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 3) ↦ a ^ (-4 : ℝ) * ‖x‖ ^ (-2 : ℝ))
        (ball 0 2) volume := by
      have hb : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖ ^ (-2 : ℝ))
          (ball 0 2) volume := by
        rw [TauCeti.integrableOn_norm_rpow_ball_iff two_pos, finrank_euclideanSpace_fin]
        norm_num
      exact hb.const_mul (a ^ (-4 : ℝ))
    refine (hpow.mono_set (closedBall_subset_ball one_lt_two)).mono'
      (hmeas.norm.pow 2).restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with x _
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    rcases eq_or_ne x 0 with rfl | hx
    · simp only [coulombLaplacian_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, Real.zero_rpow (by norm_num : (-2 : ℝ) ≠ 0), mul_zero, le_refl]
    have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rw [coulombLaplacian_def, Real.norm_eq_abs, abs_div, abs_neg,
      abs_of_pos (Real.exp_pos _), abs_of_pos (by positivity : 0 < a ^ 2 * ‖x‖)]
    have hexp : Real.exp (-‖x‖ / a) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx0.le) ha.le)
    calc (Real.exp (-‖x‖ / a) / (a ^ 2 * ‖x‖)) ^ 2
        ≤ (1 / (a ^ 2 * ‖x‖)) ^ 2 := by gcongr
      _ = a ^ (-4 : ℝ) * ‖x‖ ^ (-2 : ℝ) := by
          rw [div_pow, one_pow, one_div, mul_pow, mul_inv, ← pow_mul, ← Real.rpow_natCast a 4,
            ← Real.rpow_natCast ‖x‖ 2, Real.rpow_neg ha.le, Real.rpow_neg hx0.le]
          norm_cast
  have hcompl : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖coulombLaplacian a x‖ ^ 2)
      (closedBall 0 1)ᶜ volume := by
    have hpow : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 3) ↦ a ^ (-2 : ℝ) * ‖x‖ ^ (-4 : ℝ))
        (closedBall 0 1)ᶜ volume := by
      have hc : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖ ^ (-4 : ℝ))
          (closedBall 0 1)ᶜ volume := by
        rw [TauCeti.integrableOn_norm_rpow_compl_closedBall_iff zero_lt_one,
          finrank_euclideanSpace_fin]
        norm_num
      exact hc.const_mul (a ^ (-2 : ℝ))
    refine hpow.mono' (hmeas.norm.pow 2).restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_closedBall.compl] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hx1 : 1 < ‖x‖ := by simpa [mem_closedBall, dist_zero_right] using hx
    have hx0 : 0 < ‖x‖ := zero_lt_one.trans hx1
    rw [coulombLaplacian_def, Real.norm_eq_abs, abs_div, abs_neg,
      abs_of_pos (Real.exp_pos _), abs_of_pos (by positivity : 0 < a ^ 2 * ‖x‖)]
    have hexp_le : Real.exp (-‖x‖ / a) ≤ a / ‖x‖ := by
      have h1 : ‖x‖ / a ≤ Real.exp (‖x‖ / a) := by linarith [Real.add_one_le_exp (‖x‖ / a)]
      rw [neg_div, Real.exp_neg, ← inv_div ‖x‖ a]
      exact inv_anti₀ (div_pos hx0 ha) h1
    calc (Real.exp (-‖x‖ / a) / (a ^ 2 * ‖x‖)) ^ 2
        ≤ ((a / ‖x‖) / (a ^ 2 * ‖x‖)) ^ 2 := by gcongr
      _ = a ^ (-2 : ℝ) * ‖x‖ ^ (-4 : ℝ) := by
          have hpow4 : (‖x‖ ^ 2) ^ 2 = ‖x‖ ^ (4 : ℝ) := by
            rw [← pow_mul, ← Real.rpow_natCast ‖x‖ 4]; rfl
          rw [show (a / ‖x‖) / (a ^ 2 * ‖x‖) = (a * ‖x‖ ^ 2)⁻¹ by field_simp [ha.ne', hx0.ne'],
            inv_pow, mul_pow, mul_inv, ← Real.rpow_natCast a 2, Real.rpow_neg ha.le,
            hpow4, Real.rpow_neg hx0.le]
          norm_cast
  exact integrableOn_univ.mp (by rw [← union_compl_self (closedBall 0 1)]; exact hball.union hcompl)

end Calculus

end Papers.arxiv_2607_05919

end
