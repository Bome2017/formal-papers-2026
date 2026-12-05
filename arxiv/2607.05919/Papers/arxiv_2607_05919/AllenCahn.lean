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

public import Papers.arxiv_2607_05919.AllenCahnTail
public import Papers.arxiv_2607_05919.CoulombKernel
public import Papers.arxiv_2607_05919.Cutoff
public import Papers.arxiv_2607_05919.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.IntermediateValue

/-!
# Pohozaev Identity and Liouville Theorem for Allen–Cahn (`§7`)

This module establishes the differentiability of modified Coulomb convolutions, the unified
symmetric-cutoff integral Pohozaev identity, the $u \equiv 0$ Liouville rigidity regime
($1 < q \le 6$) of Theorem `\ref{th78}`(i), and the combined Theorem `\ref{th78}` for bounded
uniformly continuous solutions of the Allen–Cahn type integral equation `\eqref{A3}`
(`20236.tex`, §1 and §7):
$$
  u(x) = l + C_* \int_{\mathbb{R}^3} \mathcal{K}_a(x - y) u(y)^{q-1} (1 - u(y)^q)\,dy.
$$

All results are proved under standard Lean axioms.

## Source correspondence

- Pohozaev identity `\eqref{109}` (`20236.tex:2299-2470`): `pohozaev_coulomb_integral`.
- Theorem `\ref{th78}`(i) (`20236.tex:476-477, 2299-2523`): `th78_i`.
- Theorem `\ref{th78}` (`20236.tex:470-479, 2283-2523`): `th78`.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_05919

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ENNReal Gradient RealInnerProductSpace

/-! ### Pointwise Kernel and Gradient Comparison Lemmas -/

/-- Pointwise lower bound $a^{-1} e^{-\|z\|/a} \le \mathcal{K}_a(z)$ for all
$z \in \mathbb{R}^3$. -/
theorem inv_mul_exp_le_coulombKernel {a : ℝ} (ha : 0 < a) (z : EuclideanSpace ℝ (Fin 3)) :
    a⁻¹ * Real.exp (-‖z‖ / a) ≤ coulombKernel a z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [coulombKernel_zero]
  · have hnorm : 0 < ‖z‖ := norm_pos_iff.mpr hz
    set s := ‖z‖ / a
    have h1 := (one_sub_one_add_mul_exp_neg_bounds (div_pos hnorm ha).le).1
    rw [coulombKernel_eq_of_ne_zero ha hz, le_div_iff₀ hnorm, show -‖z‖ / a = -s by ring]
    have hmul : a⁻¹ * Real.exp (-s) * ‖z‖ = s * Real.exp (-s) := by
      simp only [s]; field_simp [ha.ne']
    rw [hmul]
    linarith

/-- Pointwise gradient domination $\|\nabla \mathcal{K}_a(z)\| \le a^{-1} \mathcal{K}_a(z)$
for all $z \in \mathbb{R}^3$. -/
theorem norm_coulombGrad_le_inv_mul_coulombKernel {a : ℝ} (ha : 0 < a)
    (z : EuclideanSpace ℝ (Fin 3)) :
    ‖coulombGrad a z‖ ≤ a⁻¹ * coulombKernel a z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp only [coulombGrad_zero, norm_zero, coulombKernel_zero]; positivity
  · have hnorm : 0 < ‖z‖ := norm_pos_iff.mpr hz
    set s := ‖z‖ / a
    have hbounds := one_sub_one_add_mul_exp_neg_bounds (div_pos hnorm ha).le
    rw [coulombGrad_def, coulombKernel_eq_of_ne_zero ha hz, norm_smul, Real.norm_eq_abs, abs_div,
      abs_of_pos (pow_pos hnorm 3)]
    have heq : |-1 + (s + 1) * Real.exp (-s)| = 1 - (1 + s) * Real.exp (-s) := by
      rw [show -1 + (s + 1) * Real.exp (-s) = -(1 - (1 + s) * Real.exp (-s)) by ring, abs_neg,
        abs_of_nonneg hbounds.1]
    rw [show -‖z‖ / a = -s by ring, heq]
    have hnum : 1 - (1 + s) * Real.exp (-s) ≤ s * (1 - Real.exp (-s)) := by
      linarith [Real.add_one_le_exp (-s)]
    calc (1 - (1 + s) * Real.exp (-s)) / ‖z‖ ^ 3 * ‖z‖
        = (1 - (1 + s) * Real.exp (-s)) / ‖z‖ ^ 2 := by field_simp [hnorm.ne']
      _ ≤ (s * (1 - Real.exp (-s))) / ‖z‖ ^ 2 := div_le_div_of_nonneg_right hnum (sq_nonneg _)
      _ = a⁻¹ * ((1 - Real.exp (-s)) / ‖z‖) := by simp only [s]; field_simp [ha.ne', hnorm.ne']

/-- Pointwise radial gradient bound $\|z\| \|\nabla \mathcal{K}_a(z)\| \le \mathcal{K}_a(z)$
for all $z \in \mathbb{R}^3$. -/
theorem norm_mul_norm_coulombGrad_le_coulombKernel {a : ℝ} (ha : 0 < a)
    (z : EuclideanSpace ℝ (Fin 3)) :
    ‖z‖ * ‖coulombGrad a z‖ ≤ coulombKernel a z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [coulombGrad_zero, coulombKernel_zero, inv_nonneg.mpr ha.le]
  · have hnorm : 0 < ‖z‖ := norm_pos_iff.mpr hz
    set s := ‖z‖ / a
    have hs : 0 < s := div_pos hnorm ha
    have hbounds := one_sub_one_add_mul_exp_neg_bounds hs.le
    rw [coulombGrad_def, coulombKernel_eq_of_ne_zero ha hz, norm_smul, Real.norm_eq_abs, abs_div,
      abs_of_pos (pow_pos hnorm 3)]
    have heq : |-1 + (s + 1) * Real.exp (-s)| = 1 - (1 + s) * Real.exp (-s) := by
      rw [show -1 + (s + 1) * Real.exp (-s) = -(1 - (1 + s) * Real.exp (-s)) by ring, abs_neg,
        abs_of_nonneg hbounds.1]
    rw [show -‖z‖ / a = -s by ring, heq]
    have hle : 1 - (1 + s) * Real.exp (-s) ≤ 1 - Real.exp (-s) := by
      linarith [mul_pos hs (Real.exp_pos (-s))]
    calc ‖z‖ * ((1 - (1 + s) * Real.exp (-s)) / ‖z‖ ^ 3 * ‖z‖)
        = (1 - (1 + s) * Real.exp (-s)) / ‖z‖ := by field_simp [hnorm.ne']
      _ ≤ (1 - Real.exp (-s)) / ‖z‖ := div_le_div_of_nonneg_right hle hnorm.le

/-! ### Differentiability and Gradient of Modified Coulomb Convolutions -/

private def unitVec0 : EuclideanSpace ℝ (Fin 3) :=
  EuclideanSpace.single (0 : Fin 3) (1 : ℝ)

private lemma norm_unitVec0 : ‖unitVec0‖ = 1 := by
  simp [unitVec0]

private lemma measurable_coulombGrad (a : ℝ) : Measurable (coulombGrad a) := by
  have heq : coulombGrad a = fun x : EuclideanSpace ℝ (Fin 3) ↦
      ((-1 + (‖x‖ / a + 1) * Real.exp (-‖x‖ / a)) / ‖x‖ ^ 3) • x :=
    funext (coulombGrad_def a)
  rw [heq]
  fun_prop

private lemma aestronglyMeasurable_of_integrable_coulombKernel_mul {a : ℝ} (ha : 0 < a)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hint : Integrable (fun y ↦ coulombKernel a (x - y) * f y) volume) :
    AEStronglyMeasurable f volume := by
  have hK_cont : Continuous (fun y : EuclideanSpace ℝ (Fin 3) ↦ (coulombKernel a (x - y))⁻¹) :=
    ((continuous_coulombKernel ha).comp (continuous_const.sub continuous_id)).inv₀
      fun y ↦ (coulombKernel_pos ha (x - y)).ne'
  have hprod : AEStronglyMeasurable
      (fun y ↦ (coulombKernel a (x - y))⁻¹ * (coulombKernel a (x - y) * f y)) volume :=
    hK_cont.aestronglyMeasurable.mul hint.aestronglyMeasurable
  refine hprod.congr (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [← mul_assoc, inv_mul_cancel₀ (coulombKernel_pos ha (x - y)).ne', one_mul]

/-- If $f \ge 0$ and $\mathcal{K}_a(x - \cdot) f \in L^1(\mathbb{R}^3)$, then
$y \mapsto f(y) \nabla \mathcal{K}_a(x - y)$ is Bochner integrable on $\mathbb{R}^3$. -/
theorem integrable_smul_coulombGrad {a : ℝ} (ha : 0 < a)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf_nn : ∀ x, 0 ≤ f x)
    {x : EuclideanSpace ℝ (Fin 3)}
    (hint : Integrable (fun y ↦ coulombKernel a (x - y) * f y) volume) :
    Integrable (fun y ↦ f y • coulombGrad a (x - y)) volume := by
  have hf_meas := aestronglyMeasurable_of_integrable_coulombKernel_mul ha hint
  have hgrad_meas : AEStronglyMeasurable
      (fun y : EuclideanSpace ℝ (Fin 3) ↦ coulombGrad a (x - y)) volume :=
    ((measurable_coulombGrad a).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
  refine (hint.const_mul a⁻¹).mono' (hf_meas.smul hgrad_meas) (Eventually.of_forall fun y ↦ ?_)
  rw [norm_smul, Real.norm_of_nonneg (hf_nn y)]
  calc f y * ‖coulombGrad a (x - y)‖
      ≤ f y * (a⁻¹ * coulombKernel a (x - y)) :=
        mul_le_mul_of_nonneg_left (norm_coulombGrad_le_inv_mul_coulombKernel ha (x - y)) (hf_nn y)
    _ = a⁻¹ * (coulombKernel a (x - y) * f y) := by ring

private lemma exists_coulombKernel_shift_bound {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ w h : EuclideanSpace ℝ (Fin 3), ‖h‖ ≤ 1 →
      coulombKernel a (w + h) ≤ C * coulombKernel a w := by
  let e₂ : EuclideanSpace ℝ (Fin 3) := (2 : ℝ) • unitVec0
  have he₂_norm : ‖e₂‖ = 2 := by
    simp [e₂, norm_smul, norm_unitVec0]
  have hKe₂_pos : 0 < coulombKernel a e₂ := coulombKernel_pos ha e₂
  refine ⟨max 2 (a⁻¹ / coulombKernel a e₂), le_trans (by norm_num) (le_max_left _ _), ?_⟩
  intro w h hh
  by_cases hw : ‖w‖ ≤ 2
  · have hKw : coulombKernel a e₂ ≤ coulombKernel a w :=
      coulombKernel_le_coulombKernel_of_norm_le ha (by simpa [he₂_norm] using hw)
    calc coulombKernel a (w + h)
        ≤ a⁻¹ := coulombKernel_le_inv ha (w + h)
      _ = (a⁻¹ / coulombKernel a e₂) * coulombKernel a e₂ := by field_simp [hKe₂_pos.ne']
      _ ≤ (a⁻¹ / coulombKernel a e₂) * coulombKernel a w :=
          mul_le_mul_of_nonneg_left hKw (by positivity)
      _ ≤ max 2 (a⁻¹ / coulombKernel a e₂) * coulombKernel a w :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (coulombKernel_nonneg ha.le w)
  · push Not at hw
    by_cases hcmp : ‖w‖ ≤ ‖w + h‖
    · calc coulombKernel a (w + h)
          ≤ coulombKernel a w := coulombKernel_le_coulombKernel_of_norm_le ha hcmp
        _ = 1 * coulombKernel a w := (one_mul _).symm
        _ ≤ max 2 (a⁻¹ / coulombKernel a e₂) * coulombKernel a w :=
            mul_le_mul_of_nonneg_right (le_trans (by norm_num) (le_max_left _ _))
              (coulombKernel_nonneg ha.le w)
    · push Not at hcmp
      have hwh_ge : ‖w‖ / 2 ≤ ‖w + h‖ := by
        have htri := norm_sub_norm_le w (-h)
        simp only [sub_neg_eq_add, norm_neg] at htri
        linarith
      have hwh_pos : 0 < ‖w + h‖ := by linarith
      have hw_ne : w ≠ 0 := norm_pos_iff.mp (by linarith)
      have hwh_ne : w + h ≠ 0 := norm_pos_iff.mp hwh_pos
      rw [coulombKernel_eq_of_ne_zero ha hwh_ne, coulombKernel_eq_of_ne_zero ha hw_ne]
      have hexp : 1 - Real.exp (-‖w + h‖ / a) ≤ 1 - Real.exp (-‖w‖ / a) :=
        sub_le_sub_left (Real.exp_le_exp.mpr
          (div_le_div_of_nonneg_right (neg_le_neg hcmp.le) ha.le)) 1
      have hnum_nn : 0 ≤ 1 - Real.exp (-‖w‖ / a) := by
        linarith [Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (norm_nonneg w)) ha.le)]
      have h2 : (1 - Real.exp (-‖w + h‖ / a)) / ‖w + h‖ ≤
          2 * ((1 - Real.exp (-‖w‖ / a)) / ‖w‖) := by
        calc (1 - Real.exp (-‖w + h‖ / a)) / ‖w + h‖
            ≤ (1 - Real.exp (-‖w‖ / a)) / ‖w + h‖ :=
              div_le_div_of_nonneg_right hexp hwh_pos.le
          _ ≤ (1 - Real.exp (-‖w‖ / a)) / (‖w‖ / 2) :=
              div_le_div_of_nonneg_left hnum_nn (by linarith) hwh_ge
          _ = 2 * ((1 - Real.exp (-‖w‖ / a)) / ‖w‖) := by ring
      exact h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (div_nonneg hnum_nn (norm_nonneg w)))

private lemma exists_coulombKernel_diff_bound {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w h : EuclideanSpace ℝ (Fin 3), ‖h‖ ≤ 1 →
      |coulombKernel a (w + h) - coulombKernel a w| ≤ ‖h‖ * C * coulombKernel a w := by
  obtain ⟨C₀, hC₀_ge, hC₀⟩ := exists_coulombKernel_shift_bound ha
  refine ⟨a⁻¹ * C₀, by positivity, ?_⟩
  intro w h hh
  let φ : ℝ → ℝ := fun t ↦ coulombKernel a (t • unitVec0)
  have hφ_norm : ∀ u : EuclideanSpace ℝ (Fin 3), coulombKernel a u = φ ‖u‖ := fun u ↦ by
    simp only [φ, coulombKernel_def, norm_smul, norm_unitVec0, mul_one,
      Real.norm_of_nonneg (norm_nonneg u)]
  set r₁ := min ‖w + h‖ ‖w‖
  set r₂ := max ‖w + h‖ ‖w‖
  have hr₁_nn : 0 ≤ r₁ := le_min (norm_nonneg _) (norm_nonneg _)
  by_cases heq : r₁ = r₂
  · have hnorm_eq : ‖w + h‖ = ‖w‖ := by
      linarith [le_max_left ‖w + h‖ ‖w‖, min_le_left ‖w + h‖ ‖w‖,
        le_max_right ‖w + h‖ ‖w‖, min_le_right ‖w + h‖ ‖w‖]
    rw [hφ_norm (w + h), hφ_norm w, hnorm_eq, sub_self, abs_zero]
    exact mul_nonneg (mul_nonneg (norm_nonneg h) (by positivity)) (coulombKernel_nonneg ha.le _)
  · have hr₁₂ : r₁ < r₂ := lt_of_le_of_ne min_le_max heq
    have hφ_cont : ContinuousOn φ (Icc r₁ r₂) :=
      ((continuous_coulombKernel ha).comp (continuous_id.smul continuous_const)).continuousOn
    let φ' : ℝ → ℝ := fun t ↦ (-1 + (t / a + 1) * Real.exp (-t / a)) / t ^ 2
    have hφ_deriv : ∀ t ∈ Ioo r₁ r₂, HasDerivAt φ (φ' t) t := by
      intro t ht
      have ht_pos : 0 < t := lt_of_le_of_lt hr₁_nn ht.1
      have hloc : φ =ᶠ[𝓝 t] fun s : ℝ ↦ (1 - Real.exp (-s / a)) / s := by
        filter_upwards [isOpen_Ioi.mem_nhds ht_pos] with s hs
        have hns : ‖s • unitVec0‖ = s := by
          simp [norm_smul, norm_unitVec0, abs_of_pos hs]
        have hne : s • unitVec0 ≠ 0 := norm_pos_iff.mp (by rwa [hns])
        simp only [φ, coulombKernel_eq_of_ne_zero ha hne, hns]
      exact (coulombRadial_hasDerivAt ha ht_pos).congr_of_eventuallyEq hloc
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope φ φ' hr₁₂ hφ_cont hφ_deriv
    have hc_pos : 0 < c := lt_of_le_of_lt hr₁_nn hc_mem.1
    have hc_abs : |φ' c| ≤ a⁻¹ * φ c := by
      let vc : EuclideanSpace ℝ (Fin 3) := c • unitVec0
      have hvc_norm : ‖vc‖ = c := by simp [vc, norm_smul, norm_unitVec0, abs_of_pos hc_pos]
      have hgrad_norm : ‖coulombGrad a vc‖ = |φ' c| := by
        rw [coulombGrad_def, norm_smul, Real.norm_eq_abs, hvc_norm, abs_div,
          abs_of_pos (pow_pos hc_pos 3)]
        simp only [φ', abs_div, abs_of_pos (sq_pos_of_pos hc_pos)]
        field_simp [hc_pos.ne']
      rw [← hgrad_norm]
      exact norm_coulombGrad_le_inv_mul_coulombKernel ha vc
    have hφc_le : φ c ≤ φ r₁ := by
      refine coulombKernel_le_coulombKernel_of_norm_le ha ?_
      simp [norm_smul, norm_unitVec0, abs_of_nonneg hr₁_nn, abs_of_pos hc_pos, hc_mem.1.le]
    have hφr₁_le : φ r₁ ≤ C₀ * coulombKernel a w := by
      rcases le_total ‖w + h‖ ‖w‖ with hle | hle
      · rw [show r₁ = ‖w + h‖ from min_eq_left hle, ← hφ_norm (w + h)]
        exact hC₀ w h hh
      · rw [show r₁ = ‖w‖ from min_eq_right hle, ← hφ_norm w]
        calc coulombKernel a w = 1 * coulombKernel a w := (one_mul _).symm
          _ ≤ C₀ * coulombKernel a w :=
              mul_le_mul_of_nonneg_right hC₀_ge (coulombKernel_nonneg ha.le w)
    have hsub_eq : |coulombKernel a (w + h) - coulombKernel a w| = |φ r₂ - φ r₁| := by
      rw [hφ_norm (w + h), hφ_norm w]
      rcases le_total ‖w + h‖ ‖w‖ with hle | hle
      · rw [show r₁ = ‖w + h‖ from min_eq_left hle, show r₂ = ‖w‖ from max_eq_right hle,
          abs_sub_comm]
      · rw [show r₁ = ‖w‖ from min_eq_right hle, show r₂ = ‖w + h‖ from max_eq_left hle]
    have hr_sub : r₂ - r₁ ≤ ‖h‖ := by
      have habs : r₂ - r₁ = |‖w + h‖ - ‖w‖| := by
        rcases le_total ‖w + h‖ ‖w‖ with hle | hle
        · rw [show r₁ = ‖w + h‖ from min_eq_left hle, show r₂ = ‖w‖ from max_eq_right hle,
            abs_of_nonpos (sub_nonpos.mpr hle)]
          ring
        · rw [show r₁ = ‖w‖ from min_eq_right hle, show r₂ = ‖w + h‖ from max_eq_left hle,
            abs_of_nonneg (sub_nonneg.mpr hle)]
      rw [habs]
      simpa [add_sub_cancel_left] using abs_norm_sub_norm_le (w + h) w
    have hdiff : φ r₂ - φ r₁ = φ' c * (r₂ - r₁) := by
      rw [hc_eq, div_mul_cancel₀ _ (sub_pos.mpr hr₁₂).ne']
    rw [hsub_eq, hdiff, abs_mul, abs_of_pos (sub_pos.mpr hr₁₂)]
    calc |φ' c| * (r₂ - r₁)
        ≤ (a⁻¹ * C₀ * coulombKernel a w) * (r₂ - r₁) := by
          refine mul_le_mul_of_nonneg_right ?_ (sub_pos.mpr hr₁₂).le
          calc |φ' c| ≤ a⁻¹ * φ c := hc_abs
            _ ≤ a⁻¹ * φ r₁ := mul_le_mul_of_nonneg_left hφc_le (inv_nonneg.mpr ha.le)
            _ ≤ a⁻¹ * (C₀ * coulombKernel a w) :=
                mul_le_mul_of_nonneg_left hφr₁_le (inv_nonneg.mpr ha.le)
            _ = a⁻¹ * C₀ * coulombKernel a w := by ring
      _ ≤ (a⁻¹ * C₀ * coulombKernel a w) * ‖h‖ :=
          mul_le_mul_of_nonneg_left hr_sub
            (mul_nonneg (by positivity) (coulombKernel_nonneg ha.le w))
      _ = ‖h‖ * (a⁻¹ * C₀) * coulombKernel a w := by ring

/-- Exact Fréchet differentiability and gradient formula for modified Coulomb convolutions
$z \mapsto C_* \int_{\mathbb{R}^3} \mathcal{K}_a(z - y) f(y)\,dy$. -/
theorem coulomb_hasGradientAt {a cStar : ℝ} (ha : 0 < a)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf_nn : ∀ x, 0 ≤ f x)
    (hint : ∀ x, Integrable (fun y ↦ coulombKernel a (x - y) * f y) volume)
    (x : EuclideanSpace ℝ (Fin 3)) :
    HasGradientAt (fun z ↦ cStar * ∫ y, coulombKernel a (z - y) * f y)
      (cStar • ∫ y, f y • coulombGrad a (x - y)) x := by
  have hbase : HasFDerivAt (fun z ↦ ∫ y, coulombKernel a (z - y) * f y)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))
        (∫ y, f y • coulombGrad a (x - y))) x := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.isLittleO_norm_right.mp ?_
    rw [Asymptotics.isLittleO_iff_tendsto'
      (Eventually.of_forall fun h hh ↦ by simp [norm_eq_zero.mp hh])]
    have hg_int := integrable_smul_coulombGrad ha hf_nn (hint x)
    obtain ⟨C, hC_nn, hC⟩ := exists_coulombKernel_diff_bound ha
    let G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ := fun h y ↦
      ‖h‖⁻¹ * ((coulombKernel a (x + h - y) - coulombKernel a (x - y) -
        ⟪coulombGrad a (x - y), h⟫_ℝ) * f y)
    have h3_int : ∀ h : EuclideanSpace ℝ (Fin 3),
        Integrable (fun y ↦ ⟪coulombGrad a (x - y), h⟫_ℝ * f y) volume := fun h ↦ by
      refine ((innerSL ℝ h).integrable_comp hg_int).congr (Eventually.of_forall fun y ↦ ?_)
      simp only [innerSL_apply_apply, real_inner_smul_right, real_inner_comm h, mul_comm]
    have hG_int : ∀ h : EuclideanSpace ℝ (Fin 3), Integrable (G h) volume := fun h ↦ by
      refine (((hint (x + h)).sub (hint x)).sub (h3_int h) |>.const_mul ‖h‖⁻¹).congr
        (Eventually.of_forall fun y ↦ ?_)
      simp only [G, Pi.sub_apply]; ring
    have hG_eq : ∀ h : EuclideanSpace ℝ (Fin 3), h ≠ 0 →
        ((∫ y, coulombKernel a (x + h - y) * f y) - (∫ y, coulombKernel a (x - y) * f y) -
          ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3)))
            (∫ y, f y • coulombGrad a (x - y))) h) / ‖h‖ = ∫ y, G h y := by
      intro h _
      have hinner : ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3)))
          (∫ y, f y • coulombGrad a (x - y))) h =
          ∫ y, ⟪coulombGrad a (x - y), h⟫_ℝ * f y := by
        rw [InnerProductSpace.toDual_apply_apply, real_inner_comm, ← integral_inner hg_int h]
        refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        dsimp only
        rw [real_inner_smul_right, real_inner_comm, mul_comm]
      have h12 : Integrable (fun y ↦
          coulombKernel a (x + h - y) * f y - coulombKernel a (x - y) * f y) volume :=
        (hint (x + h)).sub (hint x)
      have hsub : (∫ y, coulombKernel a (x + h - y) * f y) -
          (∫ y, coulombKernel a (x - y) * f y) -
          ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3)))
            (∫ y, f y • coulombGrad a (x - y))) h =
          ∫ y, (coulombKernel a (x + h - y) - coulombKernel a (x - y) -
            ⟪coulombGrad a (x - y), h⟫_ℝ) * f y := by
        rw [hinner, ← integral_sub (hint (x + h)) (hint x), ← integral_sub h12 (h3_int h)]
        refine integral_congr_ae (Eventually.of_forall fun y ↦ by ring)
      rw [hsub, div_eq_inv_mul, ← integral_const_mul]
    have htend_int : Tendsto (fun h ↦ ∫ y, G h y) (𝓝[≠] (0 : EuclideanSpace ℝ (Fin 3)))
        (𝓝 (∫ _y : EuclideanSpace ℝ (Fin 3), (0 : ℝ))) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun y ↦ (C + a⁻¹) * (coulombKernel a (x - y) * f y))
        (Eventually.of_forall fun h ↦ (hG_int h).aestronglyMeasurable)
        ?_ ((hint x).const_mul (C + a⁻¹)) ?_
      · filter_upwards [nhdsWithin_le_nhds
            (Metric.closedBall_mem_nhds (0 : EuclideanSpace ℝ (Fin 3)) zero_lt_one),
            self_mem_nhdsWithin] with h hh_ball hh_ne
        rw [Metric.mem_closedBall, dist_zero_right] at hh_ball
        have hh_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh_ne
        refine Eventually.of_forall fun y ↦ ?_
        simp only [G, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hh_pos),
          abs_of_nonneg (hf_nn y)]
        have h1 : |coulombKernel a (x + h - y) - coulombKernel a (x - y)| ≤
            ‖h‖ * C * coulombKernel a (x - y) := by
          simpa [add_sub_right_comm] using hC (x - y) h hh_ball
        have h2 : |⟪coulombGrad a (x - y), h⟫_ℝ| ≤ ‖h‖ * a⁻¹ * coulombKernel a (x - y) := by
          calc |⟪coulombGrad a (x - y), h⟫_ℝ|
              ≤ ‖coulombGrad a (x - y)‖ * ‖h‖ := abs_real_inner_le_norm _ _
            _ ≤ (a⁻¹ * coulombKernel a (x - y)) * ‖h‖ :=
                mul_le_mul_of_nonneg_right (norm_coulombGrad_le_inv_mul_coulombKernel ha (x - y))
                  (norm_nonneg h)
            _ = ‖h‖ * a⁻¹ * coulombKernel a (x - y) := by ring
        have htri : |coulombKernel a (x + h - y) - coulombKernel a (x - y) -
            ⟪coulombGrad a (x - y), h⟫_ℝ| ≤
            ‖h‖ * (C + a⁻¹) * coulombKernel a (x - y) := by
          calc _ ≤ |coulombKernel a (x + h - y) - coulombKernel a (x - y)| +
                  |⟪coulombGrad a (x - y), h⟫_ℝ| := abs_sub _ _
            _ ≤ ‖h‖ * C * coulombKernel a (x - y) + ‖h‖ * a⁻¹ * coulombKernel a (x - y) :=
                add_le_add h1 h2
            _ = ‖h‖ * (C + a⁻¹) * coulombKernel a (x - y) := by ring
        calc ‖h‖⁻¹ * (|coulombKernel a (x + h - y) - coulombKernel a (x - y) -
                ⟪coulombGrad a (x - y), h⟫_ℝ| * f y)
            ≤ ‖h‖⁻¹ * ((‖h‖ * (C + a⁻¹) * coulombKernel a (x - y)) * f y) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right htri (hf_nn y))
                (inv_nonneg.mpr (norm_nonneg h))
          _ = (C + a⁻¹) * (coulombKernel a (x - y) * f y) := by field_simp [hh_pos.ne']
      · have hae : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))), y ≠ x := by
          rw [ae_iff]; simp [measure_singleton]
        filter_upwards [hae] with y hy
        have hfd := hasFDerivAt_coulombKernel ha (sub_ne_zero.mpr hy.symm)
        rw [hasFDerivAt_iff_isLittleO_nhds_zero] at hfd
        have ht0 := (Asymptotics.isLittleO_norm_right.mpr hfd).tendsto_div_nhds_zero.mono_left
          (nhdsWithin_le_nhds (s := ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3)))))
        have ht_norm : Tendsto (fun h : EuclideanSpace ℝ (Fin 3) ↦
            ‖h‖⁻¹ * |coulombKernel a (x + h - y) - coulombKernel a (x - y) -
              ⟪coulombGrad a (x - y), h⟫_ℝ| * f y)
            (𝓝[≠] 0) (𝓝 (0 * f y)) := by
          have ht0' : Tendsto (fun h : EuclideanSpace ℝ (Fin 3) ↦
              ‖h‖⁻¹ * |coulombKernel a (x + h - y) - coulombKernel a (x - y) -
                ⟪coulombGrad a (x - y), h⟫_ℝ|) (𝓝[≠] 0) (𝓝 0) := by
            have ht0_norm := ht0.norm
            rw [norm_zero] at ht0_norm
            refine ht0_norm.congr' ?_
            filter_upwards [self_mem_nhdsWithin] with h _
            simp only [Real.norm_eq_abs, innerSL_apply_apply, add_sub_right_comm, div_eq_inv_mul,
              abs_mul, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg h))]
          exact ht0'.mul_const (f y)
        rw [zero_mul] at ht_norm
        refine squeeze_zero_norm' (a := fun h ↦ ‖h‖⁻¹ * |coulombKernel a (x + h - y) -
            coulombKernel a (x - y) - ⟪coulombGrad a (x - y), h⟫_ℝ| * f y) ?_ ht_norm
        filter_upwards [self_mem_nhdsWithin] with h hh
        simp only [G, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hh)),
          abs_of_nonneg (hf_nn y)]
        ring_nf; exact le_rfl
    rw [integral_zero] at htend_int
    have htend_full : Tendsto (fun h ↦
        ((∫ y, coulombKernel a (x + h - y) * f y) - (∫ y, coulombKernel a (x - y) * f y) -
          ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3)))
            (∫ y, f y • coulombGrad a (x - y))) h) / ‖h‖)
        (𝓝[≠] 0) (𝓝 0) := by
      refine htend_int.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with h hh
      exact (hG_eq h hh).symm
    rw [Metric.tendsto_nhds] at htend_full ⊢
    intro ε hε
    have hmem := htend_full ε hε
    rw [eventually_nhdsWithin_iff] at hmem
    filter_upwards [hmem] with h hh
    rcases eq_or_ne h 0 with rfl | hne
    · simpa using hε
    · exact hh hne
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hbase.const_mul cStar).congr_fderiv ?_
  ext v
  simp [InnerProductSpace.toDual_apply_apply]

/-! ### Unified Symmetric-Cutoff Integral Pohozaev Identity -/

private lemma abs_cutoffRadius_mul_norm_le {R : ℝ} (hR : 0 < R) (x : EuclideanSpace ℝ (Fin 3)) :
    |cutoffRadius R x| * ‖x‖ ≤ 2 * R := by
  rw [abs_of_nonneg (cutoffRadius_nonneg R x)]
  by_cases hx : ‖x‖ < 2 * R
  · calc cutoffRadius R x * ‖x‖ ≤ 1 * (2 * R) :=
          mul_le_mul (cutoffRadius_le_one R x) hx.le (norm_nonneg x) zero_le_one
      _ = 2 * R := one_mul _
  · push Not at hx
    rw [cutoffRadius_eq_zero_of_le_norm hR hx, zero_mul]; positivity

private lemma abs_cutoffRadius_grad_coord_le {C : ℝ} (hC_nn : 0 ≤ C)
    (hC : ∀ z, ‖∇ cutoffUnit z‖ ≤ C) {R : ℝ} (hR : 0 < R)
    (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    |(∇ (cutoffRadius R) x) i * x i + cutoffRadius R x| ≤ 2 * C + 1 := by
  by_cases hx : ‖x‖ ≤ 2 * R
  · have hgrad_le : ‖∇ (cutoffRadius R) x‖ ≤ R⁻¹ * C := by
      rw [gradient_cutoffRadius, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
      exact mul_le_mul_of_nonneg_left (hC _) (inv_nonneg.mpr hR.le)
    have hi1 : |(∇ (cutoffRadius R) x) i| ≤ ‖∇ (cutoffRadius R) x‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (∇ (cutoffRadius R) x) i
    have hi2 : |x i| ≤ ‖x‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
    calc |(∇ (cutoffRadius R) x) i * x i + cutoffRadius R x|
        ≤ |(∇ (cutoffRadius R) x) i| * |x i| + |cutoffRadius R x| := by
          simpa [abs_mul] using abs_add_le ((∇ (cutoffRadius R) x) i * x i) (cutoffRadius R x)
      _ ≤ ‖∇ (cutoffRadius R) x‖ * ‖x‖ + 1 := by
          refine add_le_add (mul_le_mul hi1 hi2 (abs_nonneg _) (norm_nonneg _)) ?_
          rw [abs_of_nonneg (cutoffRadius_nonneg R x)]
          exact cutoffRadius_le_one R x
      _ ≤ (R⁻¹ * C) * (2 * R) + 1 := by gcongr
      _ = 2 * C + 1 := by field_simp [hR.ne']
  · push Not at hx
    rw [gradient_cutoffRadius_eq_zero_of_two_mul_lt_norm hR hx,
      cutoffRadius_eq_zero_of_le_norm hR hx.le]
    simp only [PiLp.zero_apply, zero_mul, add_zero, abs_zero]
    linarith

private lemma norm_fderiv_cutoffRadius_le {C : ℝ} (hC : ∀ z, ‖∇ cutoffUnit z‖ ≤ C)
    {R : ℝ} (hR : 0 < R) (x : EuclideanSpace ℝ (Fin 3)) :
    ‖fderiv ℝ (cutoffRadius R) x‖ ≤ C / R := by
  have htd : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3)))
      (∇ (cutoffRadius R) x) = fderiv ℝ (cutoffRadius R) x :=
    toDual_gradient (𝕜 := ℝ) (f := cutoffRadius R)
  rw [← htd, LinearIsometryEquiv.norm_map, gradient_cutoffRadius, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hR.le), div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (hC _) (inv_nonneg.mpr hR.le)

private lemma abs_cutoffRadius_sub_le {C : ℝ} (hC : ∀ z, ‖∇ cutoffUnit z‖ ≤ C)
    {R : ℝ} (hR : 0 < R) (x y : EuclideanSpace ℝ (Fin 3)) :
    |cutoffRadius R x - cutoffRadius R y| ≤ (C / R) * ‖x - y‖ := by
  have hdiff : ∀ z ∈ (univ : Set (EuclideanSpace ℝ (Fin 3))),
      DifferentiableAt ℝ (cutoffRadius R) z :=
    fun z _ ↦ (contDiff_cutoffRadius R).differentiable (by simp) z
  have hbd : ∀ z ∈ (univ : Set (EuclideanSpace ℝ (Fin 3))),
      ‖fderiv ℝ (cutoffRadius R) z‖ ≤ C / R :=
    fun z _ ↦ norm_fderiv_cutoffRadius_le hC hR z
  simpa [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_fderiv_le hdiff hbd convex_univ (mem_univ y) (mem_univ x)

private lemma cutoff_ibp_identity {a cStar R : ℝ} (ha : 0 < a) (hc : 0 < cStar) (hR : 0 < R)
    {u f G : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (hf_nn : ∀ x, 0 ≤ f x)
    (hint : ∀ x, Integrable (fun y ↦ coulombKernel a (x - y) * f y) volume)
    (hu_eq : ∀ x, u x = cStar * ∫ y, coulombKernel a (x - y) * f y)
    (huf_int : Integrable (fun x ↦ u x * f x) volume)
    (hG_int : Integrable G volume)
    (hG_grad : ∀ x, HasGradientAt G (f x • (cStar • ∫ y, f y • coulombGrad a (x - y))) x) :
    ∫ x, cutoffRadius R x * ⟪x, f x • (cStar • ∫ y, f y • coulombGrad a (x - y))⟫_ℝ =
      -∫ x, (3 * cutoffRadius R x + ⟪x, ∇ (cutoffRadius R) x⟫_ℝ) * G x := by
  obtain ⟨C_cut, hC_cut_nn, hC_cut⟩ := exists_bound_gradient_cutoffUnit
  let gV : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun x ↦ f x • (cStar • ∫ y, f y • coulombGrad a (x - y))
  have hgV_meas : AEStronglyMeasurable gV volume := by
    have hprod_meas : AEStronglyMeasurable
        (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
          f p.2 • coulombGrad a (p.1 - p.2)) (volume.prod volume) :=
      hf_meas.comp_snd.smul
        ((measurable_coulombGrad a).comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable
    exact hf_meas.smul (hprod_meas.integral_prod_right'.const_smul cStar)
  have hgV_norm : ∀ x, ‖gV x‖ ≤ a⁻¹ * (u x * f x) := fun x ↦ by
    simp only [gV, norm_smul, Real.norm_of_nonneg (hf_nn x), Real.norm_of_nonneg hc.le]
    have h1 : ‖∫ y, f y • coulombGrad a (x - y)‖ ≤
        ∫ y, a⁻¹ * (coulombKernel a (x - y) * f y) := by
      calc ‖∫ y, f y • coulombGrad a (x - y)‖
          ≤ ∫ y, ‖f y • coulombGrad a (x - y)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ y, a⁻¹ * (coulombKernel a (x - y) * f y) := by
            refine integral_mono (integrable_smul_coulombGrad ha hf_nn (hint x)).norm
              ((hint x).const_mul a⁻¹) fun y ↦ ?_
            rw [norm_smul, Real.norm_of_nonneg (hf_nn y)]
            calc f y * ‖coulombGrad a (x - y)‖
                ≤ f y * (a⁻¹ * coulombKernel a (x - y)) :=
                  mul_le_mul_of_nonneg_left
                    (norm_coulombGrad_le_inv_mul_coulombKernel ha (x - y)) (hf_nn y)
              _ = a⁻¹ * (coulombKernel a (x - y) * f y) := by ring
    rw [integral_const_mul] at h1
    calc f x * (cStar * ‖∫ y, f y • coulombGrad a (x - y)‖)
        ≤ f x * (cStar * (a⁻¹ * ∫ y, coulombKernel a (x - y) * f y)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hc.le) (hf_nn x)
      _ = a⁻¹ * ((cStar * ∫ y, coulombKernel a (x - y) * f y) * f x) := by ring
      _ = a⁻¹ * (u x * f x) := by rw [← hu_eq x]
  have hcoord : ∀ i : Fin 3,
      ∫ x, cutoffRadius R x * x i * (gV x) i =
        -∫ x, ((∇ (cutoffRadius R) x) i * x i + cutoffRadius R x) * G x := by
    intro i
    let e : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single i (1 : ℝ)
    let φ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ cutoffRadius R x * x i
    have hφ_diff : ∀ x, HasFDerivAt φ
        (cutoffRadius R x • (EuclideanSpace.proj i : StrongDual ℝ (EuclideanSpace ℝ (Fin 3))) +
          x i • fderiv ℝ (cutoffRadius R) x) x := by
      intro x
      have h1 : HasFDerivAt (cutoffRadius R) (fderiv ℝ (cutoffRadius R) x) x :=
        ((contDiff_cutoffRadius R).differentiable (by simp) x).hasFDerivAt
      have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y i)
          (EuclideanSpace.proj i : StrongDual ℝ (EuclideanSpace ℝ (Fin 3))) x :=
        (EuclideanSpace.proj i : StrongDual ℝ (EuclideanSpace ℝ (Fin 3))).hasFDerivAt
      exact (h1.mul h2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    have hφ_fd : ∀ x, fderiv ℝ φ x e = (∇ (cutoffRadius R) x) i * x i + cutoffRadius R x := by
      intro x
      rw [(hφ_diff x).fderiv]
      have h1 : fderiv ℝ (cutoffRadius R) x e = (∇ (cutoffRadius R) x) i := by
        rw [← inner_gradient_left]
        dsimp only [e]
        rw [EuclideanSpace.inner_single_right]
        simp
      have h2 : (EuclideanSpace.proj i : StrongDual ℝ (EuclideanSpace ℝ (Fin 3))) e = 1 := by
        simp [e]
      simp [h1, h2, add_comm, mul_comm]
    have hG_fd : ∀ x, fderiv ℝ G x e = (gV x) i := fun x ↦ by
      rw [(hG_grad x).hasFDerivAt.fderiv, InnerProductSpace.toDual_apply_apply]
      dsimp only [e, gV]
      rw [EuclideanSpace.inner_single_right]
      simp
    have hφ_cont : Continuous φ :=
      (contDiff_cutoffRadius R).continuous.mul
        (EuclideanSpace.proj i : StrongDual ℝ (EuclideanSpace ℝ (Fin 3))).continuous
    have hφ_bd : ∀ x, ‖φ x‖ ≤ 2 * R := fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      have hi : |x i| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
      exact (mul_le_mul_of_nonneg_left hi (abs_nonneg _)).trans (abs_cutoffRadius_mul_norm_le hR x)
    have hφG_int : Integrable (fun x ↦ φ x * G x) volume := by
      refine (hG_int.norm.const_mul (2 * R)).mono'
        (hφ_cont.aestronglyMeasurable.mul hG_int.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hφ_bd x) (norm_nonneg _)
    have hφ'_cont : Continuous (fun x ↦ fderiv ℝ φ x e) := by
      simp_rw [hφ_fd]
      have hgrad_cont := continuous_gradient_of_contDiff (contDiff_cutoffRadius R)
      exact (((EuclideanSpace.proj i : StrongDual ℝ (EuclideanSpace ℝ (Fin 3))).continuous.comp
        hgrad_cont).mul
        (EuclideanSpace.proj i : StrongDual ℝ (EuclideanSpace ℝ (Fin 3))).continuous).add
        (contDiff_cutoffRadius R).continuous
    have hφ'G_int : Integrable (fun x ↦ fderiv ℝ φ x e * G x) volume := by
      refine (hG_int.norm.const_mul (2 * C_cut + 1)).mono'
        (hφ'_cont.aestronglyMeasurable.mul hG_int.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ ?_)
      rw [norm_mul, hφ_fd, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right
        (abs_cutoffRadius_grad_coord_le hC_cut_nn hC_cut hR i x) (norm_nonneg _)
    have hφG'_int : Integrable (fun x ↦ φ x * fderiv ℝ G x e) volume := by
      have hm : AEStronglyMeasurable (fun x ↦ fderiv ℝ G x e) volume := by
        simp_rw [hG_fd]
        exact (EuclideanSpace.proj i :
          StrongDual ℝ (EuclideanSpace ℝ (Fin 3))).continuous.comp_aestronglyMeasurable hgV_meas
      refine (huf_int.const_mul (2 * R * a⁻¹)).mono'
        (hφ_cont.aestronglyMeasurable.mul hm) (Eventually.of_forall fun x ↦ ?_)
      rw [norm_mul, hG_fd]
      calc ‖φ x‖ * ‖(gV x) i‖
          ≤ (2 * R) * ‖gV x‖ :=
            mul_le_mul (hφ_bd x) (PiLp.norm_apply_le (gV x) i) (norm_nonneg _) (by positivity)
        _ ≤ (2 * R) * (a⁻¹ * (u x * f x)) := mul_le_mul_of_nonneg_left (hgV_norm x) (by positivity)
        _ = 2 * R * a⁻¹ * (u x * f x) := by ring
    have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      hφ'G_int hφG'_int hφG_int
      (fun x _ ↦ (hφ_diff x).differentiableAt)
      (fun x _ ↦ (hG_grad x).hasFDerivAt.differentiableAt)
    simp_rw [hφ_fd, hG_fd] at hibp
    exact hibp
  have hsum_int : ∀ {F : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ},
      (∀ i, Integrable (F i) volume) →
      ∑ i : Fin 3, ∫ x, F i x = ∫ x, ∑ i : Fin 3, F i x := fun {F} hF ↦ by
    simp only [Fin.sum_univ_three]
    have h01 : Integrable (fun x ↦ F 0 x + F 1 x) volume := (hF 0).add (hF 1)
    rw [← integral_add (hF 0) (hF 1), ← integral_add h01 (hF 2)]
  have hlhs_int : ∀ i : Fin 3, Integrable (fun x ↦ cutoffRadius R x * x i * (gV x) i) volume :=
    fun i ↦ by
      have hm : AEStronglyMeasurable (fun x ↦ cutoffRadius R x * x i * (gV x) i) volume :=
        (((contDiff_cutoffRadius R).continuous.mul
          (EuclideanSpace.proj i :
            StrongDual ℝ (EuclideanSpace ℝ (Fin 3))).continuous).aestronglyMeasurable).mul
          ((EuclideanSpace.proj i :
            StrongDual ℝ (EuclideanSpace ℝ (Fin 3))).continuous.comp_aestronglyMeasurable hgV_meas)
      refine (huf_int.const_mul (2 * R * a⁻¹)).mono' hm (Eventually.of_forall fun x ↦ ?_)
      rw [norm_mul, Real.norm_eq_abs, abs_mul]
      have hi : |x i| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
      calc |cutoffRadius R x| * |x i| * ‖(gV x) i‖
          ≤ (|cutoffRadius R x| * ‖x‖) * ‖gV x‖ :=
            mul_le_mul (mul_le_mul_of_nonneg_left hi (abs_nonneg _))
              (PiLp.norm_apply_le (gV x) i) (norm_nonneg _) (by positivity)
        _ ≤ (2 * R) * (a⁻¹ * (u x * f x)) :=
            mul_le_mul (abs_cutoffRadius_mul_norm_le hR x) (hgV_norm x) (norm_nonneg _)
              (by positivity)
        _ = 2 * R * a⁻¹ * (u x * f x) := by ring
  have hrhs_int : ∀ i : Fin 3,
      Integrable (fun x ↦ ((∇ (cutoffRadius R) x) i * x i + cutoffRadius R x) * G x) volume := by
    intro i
    have hgrad_cont := continuous_gradient_of_contDiff (contDiff_cutoffRadius R)
    have hc : Continuous (fun x ↦ (∇ (cutoffRadius R) x) i * x i + cutoffRadius R x) :=
      (((EuclideanSpace.proj i : StrongDual ℝ (EuclideanSpace ℝ (Fin 3))).continuous.comp
        hgrad_cont).mul
        (EuclideanSpace.proj i : StrongDual ℝ (EuclideanSpace ℝ (Fin 3))).continuous).add
        (contDiff_cutoffRadius R).continuous
    refine (hG_int.norm.const_mul (2 * C_cut + 1)).mono'
      (hc.aestronglyMeasurable.mul hG_int.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right
      (abs_cutoffRadius_grad_coord_le hC_cut_nn hC_cut hR i x) (norm_nonneg _)
  have hsum : ∑ i : Fin 3, ∫ x, cutoffRadius R x * x i * (gV x) i =
      -∑ i : Fin 3, ∫ x, ((∇ (cutoffRadius R) x) i * x i + cutoffRadius R x) * G x := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ hcoord i
  rw [hsum_int hlhs_int, hsum_int hrhs_int] at hsum
  have hlhs_eq : (fun x ↦ ∑ i : Fin 3, cutoffRadius R x * x i * (gV x) i) =
      fun x ↦ cutoffRadius R x * ⟪x, gV x⟫_ℝ := by
    ext x
    rw [PiLp.inner_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  have hrhs_eq :
      (fun x ↦ ∑ i : Fin 3, ((∇ (cutoffRadius R) x) i * x i + cutoffRadius R x) * G x) =
      fun x ↦ (3 * cutoffRadius R x + ⟪x, ∇ (cutoffRadius R) x⟫_ℝ) * G x := by
    ext x
    rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, PiLp.inner_apply]
    simp only [Nat.cast_ofNat, RCLike.inner_apply, conj_trivial]
    ring
  rw [hlhs_eq, hrhs_eq] at hsum
  exact hsum

private lemma cutoff_diff_midpoint_le {C : ℝ} (hC : ∀ z, ‖∇ cutoffUnit z‖ ≤ C)
    {R : ℝ} (hR : 0 < R) (x y : EuclideanSpace ℝ (Fin 3)) :
    |cutoffRadius R x - cutoffRadius R y| * ‖(1 / 2 : ℝ) • (x + y)‖ ≤
      max (4 * C) 2 * ‖x - y‖ := by
  by_cases hxy : ‖x‖ ≤ 4 * R ∧ ‖y‖ ≤ 4 * R
  · have hmid : ‖(1 / 2 : ℝ) • (x + y)‖ ≤ 4 * R := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith [norm_add_le x y, hxy.1, hxy.2]
    calc |cutoffRadius R x - cutoffRadius R y| * ‖(1 / 2 : ℝ) • (x + y)‖
        ≤ ((C / R) * ‖x - y‖) * (4 * R) :=
          mul_le_mul (abs_cutoffRadius_sub_le hC hR x y) hmid (norm_nonneg _)
            (abs_nonneg _ |>.trans (abs_cutoffRadius_sub_le hC hR x y))
      _ = (4 * C) * ‖x - y‖ := by field_simp [hR.ne']
      _ ≤ max (4 * C) 2 * ‖x - y‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  · have hcut_le_one : |cutoffRadius R x - cutoffRadius R y| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [cutoffRadius_nonneg R x, cutoffRadius_le_one R x,
        cutoffRadius_nonneg R y, cutoffRadius_le_one R y]
    by_cases hboth : 2 * R ≤ ‖x‖ ∧ 2 * R ≤ ‖y‖
    · rw [cutoffRadius_eq_zero_of_le_norm hR hboth.1, cutoffRadius_eq_zero_of_le_norm hR hboth.2,
        sub_self, abs_zero, zero_mul]
      exact mul_nonneg (le_trans (by norm_num) (le_max_right _ _)) (norm_nonneg _)
    · have hmid_le : ‖(1 / 2 : ℝ) • (x + y)‖ ≤ 2 * ‖x - y‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
        have htri_add : ‖x + y‖ ≤ ‖x‖ + ‖y‖ := norm_add_le x y
        by_cases hx4 : 4 * R < ‖x‖
        · have hy2 : ‖y‖ < 2 * R := by
            by_contra hy2; push Not at hy2; exact hboth ⟨by linarith, hy2⟩
          linarith [norm_sub_norm_le x y]
        · push Not at hx4
          have hy4 : 4 * R < ‖y‖ := by
            by_contra hy4; push Not at hy4; exact hxy ⟨hx4, hy4⟩
          have hx2 : ‖x‖ < 2 * R := by
            by_contra hx2; push Not at hx2; exact hboth ⟨hx2, by linarith⟩
          have htri_sub : ‖y‖ - ‖x‖ ≤ ‖x - y‖ := by
            simpa [norm_sub_rev] using norm_sub_norm_le y x
          linarith
      calc |cutoffRadius R x - cutoffRadius R y| * ‖(1 / 2 : ℝ) • (x + y)‖
          ≤ 1 * (2 * ‖x - y‖) :=
            mul_le_mul hcut_le_one hmid_le (norm_nonneg _) zero_le_one
        _ = 2 * ‖x - y‖ := one_mul _
        _ ≤ max (4 * C) 2 * ‖x - y‖ :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

/-- Unified symmetric-cutoff integral Pohozaev identity for modified Coulomb convolutions:
if $u(x) = C_* \int \mathcal{K}_a(x - y) f(y)\,dy$ and $\nabla G = f \nabla u$ with
$G, u f \in L^1(\mathbb{R}^3)$, then
$-6 \int_{\mathbb{R}^3} G = -\int_{\mathbb{R}^3} u f +
\frac{C_*}{a} \iint e^{-\|x-y\|/a} f(x) f(y)\,dx\,dy$. -/
theorem pohozaev_coulomb_integral {a cStar : ℝ} (ha : 0 < a) (hc : 0 < cStar)
    {u f G : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (hf_nn : ∀ x, 0 ≤ f x)
    (hint : ∀ x, Integrable (fun y ↦ coulombKernel a (x - y) * f y) volume)
    (hu_eq : ∀ x, u x = cStar * ∫ y, coulombKernel a (x - y) * f y)
    (huf_int : Integrable (fun x ↦ u x * f x) volume)
    (hG_int : Integrable G volume)
    (hG_grad : ∀ x, HasGradientAt G (f x • (cStar • ∫ y, f y • coulombGrad a (x - y))) x) :
    -6 * ∫ x, G x =
      -(∫ x, u x * f x) +
        (cStar / a) * ∫ x, ∫ y, Real.exp (-‖x - y‖ / a) * (f x * f y) := by
  obtain ⟨C_cut, hC_cut_nn, hC_cut⟩ := exists_bound_gradient_cutoffUnit
  -- Step A: Product integrability of K_a(x - y) f(x) f(y) and exp(-‖x - y‖/a) f(x) f(y)
  have hK_prod : Integrable
      (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        coulombKernel a (p.1 - p.2) * (f p.1 * f p.2)) (volume.prod volume) := by
    have hm : AEStronglyMeasurable
        (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
          coulombKernel a (p.1 - p.2) * (f p.1 * f p.2)) (volume.prod volume) :=
      (((continuous_coulombKernel ha).comp
        (continuous_fst.sub continuous_snd)).aestronglyMeasurable).mul
        (hf_meas.comp_fst.mul hf_meas.comp_snd)
    rw [integrable_prod_iff hm]
    refine ⟨Eventually.of_forall fun x ↦ ?_, ?_⟩
    · refine ((hint x).const_mul (f x)).congr (Eventually.of_forall fun y ↦ by ring)
    · have heq : (fun x ↦ ∫ y, ‖coulombKernel a (x - y) * (f x * f y)‖) =
          fun x ↦ cStar⁻¹ * (u x * f x) := by
        ext x
        have hnn : ∀ y, ‖coulombKernel a (x - y) * (f x * f y)‖ =
            f x * (coulombKernel a (x - y) * f y) := fun y ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (coulombKernel_nonneg ha.le _)
            (mul_nonneg (hf_nn x) (hf_nn y)))]
          ring
        simp_rw [hnn, integral_const_mul, hu_eq x]
        field_simp [hc.ne']
      rw [heq]
      exact huf_int.const_mul cStar⁻¹
  have hExp_prod : Integrable
      (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        Real.exp (-‖p.1 - p.2‖ / a) * (f p.1 * f p.2)) (volume.prod volume) := by
    have hm : AEStronglyMeasurable
        (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
          Real.exp (-‖p.1 - p.2‖ / a) * (f p.1 * f p.2)) (volume.prod volume) :=
      ((Real.continuous_exp.comp (((continuous_fst.sub continuous_snd).norm.neg).div_const
        a)).aestronglyMeasurable).mul (hf_meas.comp_fst.mul hf_meas.comp_snd)
    refine (hK_prod.const_mul a).mono' hm (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (mul_nonneg (hf_nn p.1) (hf_nn p.2)))]
    have hle : Real.exp (-‖p.1 - p.2‖ / a) ≤ a * coulombKernel a (p.1 - p.2) := by
      calc Real.exp (-‖p.1 - p.2‖ / a)
          = a * (a⁻¹ * Real.exp (-‖p.1 - p.2‖ / a)) := by field_simp [ha.ne']
        _ ≤ a * coulombKernel a (p.1 - p.2) :=
            mul_le_mul_of_nonneg_left (inv_mul_exp_le_coulombKernel ha (p.1 - p.2)) ha.le
    calc Real.exp (-‖p.1 - p.2‖ / a) * (f p.1 * f p.2)
        ≤ (a * coulombKernel a (p.1 - p.2)) * (f p.1 * f p.2) :=
          mul_le_mul_of_nonneg_right hle (mul_nonneg (hf_nn p.1) (hf_nn p.2))
      _ = a * (coulombKernel a (p.1 - p.2) * (f p.1 * f p.2)) := by ring
  let I : ℝ → ℝ := fun R ↦
    ∫ x, cutoffRadius R x * ⟪x, f x • (cStar • ∫ y, f y • coulombGrad a (x - y))⟫_ℝ
  -- Step B: Limit of 2 * I(n + 1) via cutoff IBP and DCT on G
  have hlim_G : Tendsto (fun n : ℕ ↦ 2 * I ((n : ℝ) + 1)) atTop (𝓝 (-6 * ∫ x, G x)) := by
    have hI_eq : ∀ n : ℕ, 2 * I ((n : ℝ) + 1) =
        -2 * ∫ x, (3 * cutoffRadius ((n : ℝ) + 1) x +
          ⟪x, ∇ (cutoffRadius ((n : ℝ) + 1)) x⟫_ℝ) * G x := fun n ↦ by
      have hR : 0 < (n : ℝ) + 1 := by positivity
      dsimp only [I]
      rw [cutoff_ibp_identity ha hc hR hf_meas hf_nn hint hu_eq huf_int hG_int hG_grad]
      ring
    simp_rw [hI_eq]
    have htend : Tendsto (fun n : ℕ ↦
        ∫ x, (3 * cutoffRadius ((n : ℝ) + 1) x +
          ⟪x, ∇ (cutoffRadius ((n : ℝ) + 1)) x⟫_ℝ) * G x)
        atTop (𝓝 (∫ x, 3 * G x)) := by
      refine tendsto_integral_of_dominated_convergence (fun x ↦ (3 + 2 * C_cut) * ‖G x‖)
        ?_ (hG_int.norm.const_mul (3 + 2 * C_cut)) ?_ ?_
      · intro n
        have hc_n : Continuous (fun x ↦ 3 * cutoffRadius ((n : ℝ) + 1) x +
            ⟪x, ∇ (cutoffRadius ((n : ℝ) + 1)) x⟫_ℝ) :=
          (continuous_const.mul (contDiff_cutoffRadius _).continuous).add
            (continuous_id.inner (continuous_gradient_of_contDiff (contDiff_cutoffRadius _)))
        exact hc_n.aestronglyMeasurable.mul hG_int.aestronglyMeasurable
      · intro n
        have hR : 0 < (n : ℝ) + 1 := by positivity
        refine Eventually.of_forall fun x ↦ ?_
        rw [norm_mul, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        by_cases hx : ‖x‖ ≤ 2 * ((n : ℝ) + 1)
        · have hgrad_le : ‖∇ (cutoffRadius ((n : ℝ) + 1)) x‖ ≤ ((n : ℝ) + 1)⁻¹ * C_cut := by
            rw [gradient_cutoffRadius, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
            exact mul_le_mul_of_nonneg_left (hC_cut _) (inv_nonneg.mpr hR.le)
          calc |3 * cutoffRadius ((n : ℝ) + 1) x + ⟪x, ∇ (cutoffRadius ((n : ℝ) + 1)) x⟫_ℝ|
              ≤ |3 * cutoffRadius ((n : ℝ) + 1) x| + |⟪x, ∇ (cutoffRadius ((n : ℝ) + 1)) x⟫_ℝ| :=
                abs_add_le _ _
            _ ≤ 3 + ‖x‖ * ‖∇ (cutoffRadius ((n : ℝ) + 1)) x‖ := by
                refine add_le_add ?_ (abs_real_inner_le_norm _ _)
                rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
                  abs_of_nonneg (cutoffRadius_nonneg _ _)]
                linarith [cutoffRadius_le_one ((n : ℝ) + 1) x]
            _ ≤ 3 + (2 * ((n : ℝ) + 1)) * (((n : ℝ) + 1)⁻¹ * C_cut) := by gcongr
            _ = 3 + 2 * C_cut := by field_simp [hR.ne']
        · push Not at hx
          rw [cutoffRadius_eq_zero_of_le_norm hR hx.le,
            gradient_cutoffRadius_eq_zero_of_two_mul_lt_norm hR hx, inner_zero_right]
          simp only [mul_zero, add_zero, abs_zero]
          linarith
      · refine Eventually.of_forall fun x ↦ ?_
        obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop N] with n hn
        have hR : 0 < (n : ℝ) + 1 := by positivity
        have hx_lt : ‖x‖ < (n : ℝ) + 1 := by
          have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
          linarith
        rw [cutoffRadius_eq_one_of_norm_le hR hx_lt.le,
          gradient_cutoffRadius_eq_zero_of_norm_lt hR hx_lt, inner_zero_right]
        ring
    have hmul := htend.const_mul (-2 : ℝ)
    convert hmul using 2
    rw [integral_const_mul]
    ring
  -- Step C: Symmetrization of 2 * I(R) and DCT on volume.prod volume
  have hsymm : ∀ R : ℝ, 0 < R →
      2 * I R = cStar * ∫ p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
        (((cutoffRadius R p.1 + cutoffRadius R p.2) / 2) *
            (-coulombKernel a (p.1 - p.2) + a⁻¹ * Real.exp (-‖p.1 - p.2‖ / a)) +
          (cutoffRadius R p.1 - cutoffRadius R p.2) *
            ⟪(1 / 2 : ℝ) • (p.1 + p.2), coulombGrad a (p.1 - p.2)⟫_ℝ) *
          (f p.1 * f p.2) ∂(volume.prod volume) := by
    intro R hR
    let H : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ := fun p ↦
      cutoffRadius R p.1 * ⟪p.1, coulombGrad a (p.1 - p.2)⟫_ℝ * (f p.1 * f p.2)
    have hH_meas : AEStronglyMeasurable H (volume.prod volume) := by
      have hc1 : Continuous (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
          cutoffRadius R p.1) := (contDiff_cutoffRadius R).continuous.comp continuous_fst
      have hm2 : Measurable (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
          ⟪p.1, coulombGrad a (p.1 - p.2)⟫_ℝ) :=
        continuous_inner.measurable.comp
          (measurable_fst.prodMk ((measurable_coulombGrad a).comp
            (measurable_fst.sub measurable_snd)))
      exact (hc1.aestronglyMeasurable.mul hm2.aestronglyMeasurable).mul
        (hf_meas.comp_fst.mul hf_meas.comp_snd)
    have hH_int : Integrable H (volume.prod volume) := by
      refine (hK_prod.const_mul (2 * R * a⁻¹)).mono' hH_meas (Eventually.of_forall fun p ↦ ?_)
      simp only [H, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf_nn p.1), abs_of_nonneg (hf_nn p.2)]
      have hff : 0 ≤ f p.1 * f p.2 := mul_nonneg (hf_nn p.1) (hf_nn p.2)
      calc |cutoffRadius R p.1| * |⟪p.1, coulombGrad a (p.1 - p.2)⟫_ℝ| * (f p.1 * f p.2)
          ≤ |cutoffRadius R p.1| * (‖p.1‖ * ‖coulombGrad a (p.1 - p.2)‖) * (f p.1 * f p.2) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)) hff
        _ = (|cutoffRadius R p.1| * ‖p.1‖) * ‖coulombGrad a (p.1 - p.2)‖ * (f p.1 * f p.2) := by
            ring
        _ ≤ (2 * R) * (a⁻¹ * coulombKernel a (p.1 - p.2)) * (f p.1 * f p.2) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (abs_cutoffRadius_mul_norm_le hR p.1)
                (norm_coulombGrad_le_inv_mul_coulombKernel ha (p.1 - p.2))
                (norm_nonneg _) (by positivity)) hff
        _ = 2 * R * a⁻¹ * (coulombKernel a (p.1 - p.2) * (f p.1 * f p.2)) := by ring
    have hI_prod : I R = cStar * ∫ p, H p ∂(volume.prod volume) := by
      rw [integral_prod _ hH_int, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      have hg_int := integrable_smul_coulombGrad ha hf_nn (hint x)
      rw [real_inner_smul_right, real_inner_smul_right, ← integral_inner hg_int x]
      have hpull : cStar * ∫ y, H (x, y) =
          ∫ y, cutoffRadius R x * (f x * (cStar * ⟪x, f y • coulombGrad a (x - y)⟫_ℝ)) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        simp only [H, real_inner_smul_right]
        ring
      rw [hpull, integral_const_mul, integral_const_mul, integral_const_mul]
    let Hswap : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ := fun p ↦ H (p.2, p.1)
    have hHswap_int : Integrable Hswap (volume.prod volume) := hH_int.swap
    have hswap_eq : ∫ p, H p ∂(volume.prod volume) = ∫ p, Hswap p ∂(volume.prod volume) := by
      rw [integral_prod _ hH_int, integral_prod_symm _ hHswap_int]
    have h2I : 2 * I R = cStar * ∫ p, (H p + Hswap p) ∂(volume.prod volume) := by
      rw [integral_add hH_int hHswap_int, ← hswap_eq, hI_prod]
      ring
    rw [h2I]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    dsimp only
    have hneg : coulombGrad a (p.2 - p.1) = -coulombGrad a (p.1 - p.2) := by
      rw [← neg_sub p.1 p.2, coulombGrad_neg]
    have hsplit : cutoffRadius R p.1 • p.1 - cutoffRadius R p.2 • p.2 =
        ((cutoffRadius R p.1 + cutoffRadius R p.2) / 2) • (p.1 - p.2) +
          (cutoffRadius R p.1 - cutoffRadius R p.2) • ((1 / 2 : ℝ) • (p.1 + p.2)) := by
      module
    have hinner : ⟪cutoffRadius R p.1 • p.1 - cutoffRadius R p.2 • p.2,
        coulombGrad a (p.1 - p.2)⟫_ℝ =
        ((cutoffRadius R p.1 + cutoffRadius R p.2) / 2) *
            (-coulombKernel a (p.1 - p.2) + a⁻¹ * Real.exp (-‖p.1 - p.2‖ / a)) +
          (cutoffRadius R p.1 - cutoffRadius R p.2) *
            ⟪(1 / 2 : ℝ) • (p.1 + p.2), coulombGrad a (p.1 - p.2)⟫_ℝ := by
      rw [hsplit, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_comm (coulombGrad a (p.1 - p.2)) (p.1 - p.2),
        inner_coulombGrad_self ha (p.1 - p.2)]
    rw [← hinner]
    simp only [H, Hswap, hneg, inner_neg_right, inner_sub_left, real_inner_smul_left]
    ring
  have hlim_symm : Tendsto (fun n : ℕ ↦ 2 * I ((n : ℝ) + 1)) atTop
      (𝓝 (-(∫ x, u x * f x) +
        (cStar / a) * ∫ x, ∫ y, Real.exp (-‖x - y‖ / a) * (f x * f y))) := by
    have heq_n : ∀ n : ℕ, 2 * I ((n : ℝ) + 1) =
        cStar * ∫ p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
          (((cutoffRadius ((n : ℝ) + 1) p.1 + cutoffRadius ((n : ℝ) + 1) p.2) / 2) *
              (-coulombKernel a (p.1 - p.2) + a⁻¹ * Real.exp (-‖p.1 - p.2‖ / a)) +
            (cutoffRadius ((n : ℝ) + 1) p.1 - cutoffRadius ((n : ℝ) + 1) p.2) *
              ⟪(1 / 2 : ℝ) • (p.1 + p.2), coulombGrad a (p.1 - p.2)⟫_ℝ) *
            (f p.1 * f p.2) ∂(volume.prod volume) :=
      fun n ↦ hsymm ((n : ℝ) + 1) (by positivity)
    simp_rw [heq_n]
    let M : ℝ := 1 + max (4 * C_cut) 2
    have htend_prod : Tendsto (fun n : ℕ ↦
        ∫ p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
          (((cutoffRadius ((n : ℝ) + 1) p.1 + cutoffRadius ((n : ℝ) + 1) p.2) / 2) *
              (-coulombKernel a (p.1 - p.2) + a⁻¹ * Real.exp (-‖p.1 - p.2‖ / a)) +
            (cutoffRadius ((n : ℝ) + 1) p.1 - cutoffRadius ((n : ℝ) + 1) p.2) *
              ⟪(1 / 2 : ℝ) • (p.1 + p.2), coulombGrad a (p.1 - p.2)⟫_ℝ) *
            (f p.1 * f p.2) ∂(volume.prod volume))
        atTop
        (𝓝 (∫ p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
          (-coulombKernel a (p.1 - p.2) + a⁻¹ * Real.exp (-‖p.1 - p.2‖ / a)) *
            (f p.1 * f p.2) ∂(volume.prod volume))) := by
      refine tendsto_integral_of_dominated_convergence
        (fun p ↦ M * (coulombKernel a (p.1 - p.2) * (f p.1 * f p.2)))
        ?_ (hK_prod.const_mul M) ?_ ?_
      · intro n
        have hc1 : Continuous (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
            ((cutoffRadius ((n : ℝ) + 1) p.1 + cutoffRadius ((n : ℝ) + 1) p.2) / 2) *
              (-coulombKernel a (p.1 - p.2) + a⁻¹ * Real.exp (-‖p.1 - p.2‖ / a))) := by
          have hcut1 : Continuous (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
              cutoffRadius ((n : ℝ) + 1) p.1) :=
            (contDiff_cutoffRadius ((n : ℝ) + 1)).continuous.comp continuous_fst
          have hcut2 : Continuous (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
              cutoffRadius ((n : ℝ) + 1) p.2) :=
            (contDiff_cutoffRadius ((n : ℝ) + 1)).continuous.comp continuous_snd
          have hK : Continuous (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
              coulombKernel a (p.1 - p.2)) :=
            (continuous_coulombKernel ha).comp (continuous_fst.sub continuous_snd)
          have hE : Continuous (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
              Real.exp (-‖p.1 - p.2‖ / a)) :=
            Real.continuous_exp.comp (((continuous_fst.sub continuous_snd).norm.neg).div_const a)
          exact ((hcut1.add hcut2).div_const 2).mul (hK.neg.add (continuous_const.mul hE))
        have hm2 : Measurable (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
            (cutoffRadius ((n : ℝ) + 1) p.1 - cutoffRadius ((n : ℝ) + 1) p.2) *
              ⟪(1 / 2 : ℝ) • (p.1 + p.2), coulombGrad a (p.1 - p.2)⟫_ℝ) := by
          have hcut1 : Measurable (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
              cutoffRadius ((n : ℝ) + 1) p.1) :=
            ((contDiff_cutoffRadius ((n : ℝ) + 1)).continuous.comp continuous_fst).measurable
          have hcut2 : Measurable (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
              cutoffRadius ((n : ℝ) + 1) p.2) :=
            ((contDiff_cutoffRadius ((n : ℝ) + 1)).continuous.comp continuous_snd).measurable
          have hmid : Measurable (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
              (1 / 2 : ℝ) • (p.1 + p.2)) :=
            (measurable_fst.add measurable_snd).const_smul (1 / 2 : ℝ)
          have hgr : Measurable (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
              coulombGrad a (p.1 - p.2)) :=
            (measurable_coulombGrad a).comp (measurable_fst.sub measurable_snd)
          exact (hcut1.sub hcut2).mul (continuous_inner.measurable.comp (hmid.prodMk hgr))
        exact (hc1.aestronglyMeasurable.add hm2.aestronglyMeasurable).mul
          (hf_meas.comp_fst.mul hf_meas.comp_snd)
      · intro n
        have hR : 0 < (n : ℝ) + 1 := by positivity
        refine Eventually.of_forall fun p ↦ ?_
        rw [Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (mul_nonneg (hf_nn p.1) (hf_nn p.2))]
        have hterm1 : |((cutoffRadius ((n : ℝ) + 1) p.1 + cutoffRadius ((n : ℝ) + 1) p.2) / 2) *
            (-coulombKernel a (p.1 - p.2) + a⁻¹ * Real.exp (-‖p.1 - p.2‖ / a))| ≤
            1 * coulombKernel a (p.1 - p.2) := by
          rw [abs_mul]
          have havg_nn : 0 ≤ (cutoffRadius ((n : ℝ) + 1) p.1 +
              cutoffRadius ((n : ℝ) + 1) p.2) / 2 := by
            linarith [cutoffRadius_nonneg ((n : ℝ) + 1) p.1,
              cutoffRadius_nonneg ((n : ℝ) + 1) p.2]
          have havg : |(cutoffRadius ((n : ℝ) + 1) p.1 +
              cutoffRadius ((n : ℝ) + 1) p.2) / 2| ≤ 1 := by
            rw [abs_of_nonneg havg_nn]
            linarith [cutoffRadius_le_one ((n : ℝ) + 1) p.1,
              cutoffRadius_le_one ((n : ℝ) + 1) p.2]
          have hker : |-coulombKernel a (p.1 - p.2) + a⁻¹ * Real.exp (-‖p.1 - p.2‖ / a)| ≤
              coulombKernel a (p.1 - p.2) := by
            have hle := inv_mul_exp_le_coulombKernel ha (p.1 - p.2)
            have hexp_nn : 0 ≤ a⁻¹ * Real.exp (-‖p.1 - p.2‖ / a) := by positivity
            rw [abs_le]
            constructor <;> linarith
          exact mul_le_mul havg hker (abs_nonneg _) zero_le_one
        have hterm2 : |(cutoffRadius ((n : ℝ) + 1) p.1 - cutoffRadius ((n : ℝ) + 1) p.2) *
            ⟪(1 / 2 : ℝ) • (p.1 + p.2), coulombGrad a (p.1 - p.2)⟫_ℝ| ≤
            max (4 * C_cut) 2 * coulombKernel a (p.1 - p.2) := by
          rw [abs_mul]
          calc |cutoffRadius ((n : ℝ) + 1) p.1 - cutoffRadius ((n : ℝ) + 1) p.2| *
                  |⟪(1 / 2 : ℝ) • (p.1 + p.2), coulombGrad a (p.1 - p.2)⟫_ℝ|
              ≤ |cutoffRadius ((n : ℝ) + 1) p.1 - cutoffRadius ((n : ℝ) + 1) p.2| *
                  (‖(1 / 2 : ℝ) • (p.1 + p.2)‖ * ‖coulombGrad a (p.1 - p.2)‖) :=
                mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
            _ = (|cutoffRadius ((n : ℝ) + 1) p.1 - cutoffRadius ((n : ℝ) + 1) p.2| *
                  ‖(1 / 2 : ℝ) • (p.1 + p.2)‖) * ‖coulombGrad a (p.1 - p.2)‖ := by ring
            _ ≤ (max (4 * C_cut) 2 * ‖p.1 - p.2‖) * ‖coulombGrad a (p.1 - p.2)‖ :=
                mul_le_mul_of_nonneg_right
                  (cutoff_diff_midpoint_le hC_cut hR p.1 p.2) (norm_nonneg _)
            _ = max (4 * C_cut) 2 * (‖p.1 - p.2‖ * ‖coulombGrad a (p.1 - p.2)‖) := by ring
            _ ≤ max (4 * C_cut) 2 * coulombKernel a (p.1 - p.2) :=
                mul_le_mul_of_nonneg_left
                  (norm_mul_norm_coulombGrad_le_coulombKernel ha (p.1 - p.2))
                  (le_trans (by norm_num) (le_max_right _ _))
        have hsum_bd : |((cutoffRadius ((n : ℝ) + 1) p.1 + cutoffRadius ((n : ℝ) + 1) p.2) / 2) *
              (-coulombKernel a (p.1 - p.2) + a⁻¹ * Real.exp (-‖p.1 - p.2‖ / a)) +
            (cutoffRadius ((n : ℝ) + 1) p.1 - cutoffRadius ((n : ℝ) + 1) p.2) *
              ⟪(1 / 2 : ℝ) • (p.1 + p.2), coulombGrad a (p.1 - p.2)⟫_ℝ| ≤
            M * coulombKernel a (p.1 - p.2) := by
          calc _ ≤ _ + _ := abs_add_le _ _
            _ ≤ 1 * coulombKernel a (p.1 - p.2) +
                max (4 * C_cut) 2 * coulombKernel a (p.1 - p.2) := add_le_add hterm1 hterm2
            _ = M * coulombKernel a (p.1 - p.2) := by simp only [M]; ring
        calc _ ≤ (M * coulombKernel a (p.1 - p.2)) * (f p.1 * f p.2) :=
              mul_le_mul_of_nonneg_right hsum_bd (mul_nonneg (hf_nn p.1) (hf_nn p.2))
          _ = M * (coulombKernel a (p.1 - p.2) * (f p.1 * f p.2)) := by ring
      · refine Eventually.of_forall fun p ↦ ?_
        obtain ⟨N, hN⟩ := exists_nat_gt (max ‖p.1‖ ‖p.2‖)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop N] with n hn
        have hR : 0 < (n : ℝ) + 1 := by positivity
        have hN_le : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        have hp1 : ‖p.1‖ ≤ (n : ℝ) + 1 := by linarith [le_max_left ‖p.1‖ ‖p.2‖]
        have hp2 : ‖p.2‖ ≤ (n : ℝ) + 1 := by linarith [le_max_right ‖p.1‖ ‖p.2‖]
        rw [cutoffRadius_eq_one_of_norm_le hR hp1, cutoffRadius_eq_one_of_norm_le hR hp2]
        ring
    have hmul := htend_prod.const_mul cStar
    have hlim_eq : cStar * ∫ p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
        (-coulombKernel a (p.1 - p.2) + a⁻¹ * Real.exp (-‖p.1 - p.2‖ / a)) *
          (f p.1 * f p.2) ∂(volume.prod volume) =
        -(∫ x, u x * f x) +
          (cStar / a) * ∫ x, ∫ y, Real.exp (-‖x - y‖ / a) * (f x * f y) := by
      have hsplit_int : ∫ p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
          (-coulombKernel a (p.1 - p.2) + a⁻¹ * Real.exp (-‖p.1 - p.2‖ / a)) *
            (f p.1 * f p.2) ∂(volume.prod volume) =
          -(∫ p, coulombKernel a (p.1 - p.2) * (f p.1 * f p.2) ∂(volume.prod volume)) +
            a⁻¹ * ∫ p, Real.exp (-‖p.1 - p.2‖ / a) * (f p.1 * f p.2) ∂(volume.prod volume) := by
        have h1 : (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
            (-coulombKernel a (p.1 - p.2) + a⁻¹ * Real.exp (-‖p.1 - p.2‖ / a)) *
              (f p.1 * f p.2)) =
            fun p ↦ -(coulombKernel a (p.1 - p.2) * (f p.1 * f p.2)) +
              a⁻¹ * (Real.exp (-‖p.1 - p.2‖ / a) * (f p.1 * f p.2)) := by
          ext p; ring
        have hK_neg : Integrable
            (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
              -(coulombKernel a (p.1 - p.2) * (f p.1 * f p.2))) (volume.prod volume) :=
          hK_prod.neg
        rw [h1, integral_add hK_neg (hExp_prod.const_mul a⁻¹), integral_neg,
          integral_const_mul]
      have hK_val : cStar * ∫ p, coulombKernel a (p.1 - p.2) * (f p.1 * f p.2)
          ∂(volume.prod volume) = ∫ x, u x * f x := by
        rw [integral_prod _ hK_prod, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only
        have hy : (fun y ↦ coulombKernel a (x - y) * (f x * f y)) =
            fun y ↦ f x * (coulombKernel a (x - y) * f y) := by ext y; ring
        rw [hy, integral_const_mul, hu_eq x]
        ring
      rw [hsplit_int, mul_add, mul_neg, hK_val, integral_prod _ hExp_prod]
      ring
    rwa [hlim_eq] at hmul
  exact tendsto_nhds_unique hlim_G hlim_symm

/-! ### Liouville Rigidity for $1 < q \le 6$ (`th78`(i) and `th78`) -/

private lemma not_integrable_of_tendsto_one {g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hg : Integrable g volume)
    (hlim : Tendsto g (cocompact (EuclideanSpace ℝ (Fin 3))) (𝓝 1)) : False := by
  have hev : ∀ᶠ x in cocompact (EuclideanSpace ℝ (Fin 3)), (1 / 2 : ℝ) ≤ g x :=
    hlim.eventually (le_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  obtain ⟨K, hKc, hK⟩ := mem_cocompact.mp hev
  obtain ⟨R, hR⟩ := hKc.isBounded.subset_closedBall 0
  have hsub : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R)ᶜ ⊆ Kᶜ :=
    compl_subset_compl.mpr hR
  have hle : ENNReal.ofReal (1 / 2) *
      volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R)ᶜ ≤ ∫⁻ x, ‖g x‖ₑ := by
    calc ENNReal.ofReal (1 / 2) * volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R)ᶜ
        = ∫⁻ _x in (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R)ᶜ,
            ENNReal.ofReal (1 / 2) := by rw [setLIntegral_const]
      _ ≤ ∫⁻ x in (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R)ᶜ, ‖g x‖ₑ := by
          refine setLIntegral_mono' measurableSet_closedBall.compl fun x hx ↦ ?_
          have hgx : 1 / 2 ≤ g x := hK (hsub hx)
          rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by linarith)]
          exact ENNReal.ofReal_le_ofReal hgx
      _ ≤ ∫⁻ x, ‖g x‖ₑ := setLIntegral_le_lintegral _ _
  have hfin : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R)ᶜ < ∞ := by
    have hlt := hle.trans_lt hg.2
    rw [ENNReal.mul_lt_top_iff] at hlt
    rcases hlt with ⟨_, h⟩ | h0 | h0
    · exact h
    · exfalso; exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne' h0
    · simp [h0]
  have huniv : volume (univ : Set (EuclideanSpace ℝ (Fin 3))) < ∞ := by
    rw [← union_compl_self (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R),
      measure_union disjoint_compl_right measurableSet_closedBall.compl]
    exact ENNReal.add_lt_top.mpr ⟨measure_closedBall_lt_top, hfin⟩
  simp at huniv

/-- Theorem `\ref{th78}`(i) (`20236.tex:476-477, 2299-2523`): if $1 < q \le 6$ and
$u^{q-1} \in L^1(\mathbb{R}^3)$, then $u \equiv 0$ on $\mathbb{R}^3$. -/
theorem th78_i {a l cStar q : ℝ} (ha : 0 < a) (hc : 0 < cStar) (hq1 : 1 < q) (hq6 : q ≤ 6)
    {u : EuclideanSpace ℝ (Fin 3) → ℝ} (hu_unif : UniformContinuous u)
    (hu_diff : Differentiable ℝ u)
    (hsol : IsAllenCahnSol a l cStar q u) (hu_bounds : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (hint : Integrable (fun x ↦ (u x) ^ (q - 1) * (1 - (u x) ^ q)) volume)
    (hL1 : Integrable (fun x ↦ (u x) ^ (q - 1)) volume) :
    ∀ x : EuclideanSpace ℝ (Fin 3), u x = 0 := by
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hq1_pos : 0 < q - 1 := sub_pos.mpr hq1
  have hu_cont : Continuous u := hu_diff.continuous
  have hlim0 : Tendsto u (cocompact (EuclideanSpace ℝ (Fin 3))) (𝓝 0) := by
    rcases th79 hq1 hu_unif hu_bounds hint with ⟨_, h0⟩ | ⟨_, h1⟩
    · exact h0
    · exfalso
      have hp : Tendsto (fun x ↦ (u x) ^ (q - 1))
          (cocompact (EuclideanSpace ℝ (Fin 3))) (𝓝 (1 ^ (q - 1))) :=
        (Real.continuousAt_rpow_const _ _ (Or.inr hq1_pos.le)).tendsto.comp h1
      exact not_integrable_of_tendsto_one hL1 (by simpa using hp)
  have hl0 : l = 0 := by
    rcases th77 ha hc hq1 hu_unif hsol hu_bounds hint with ⟨_, hl⟩ | ⟨hL1_1q, _⟩
    · exact hl
    · exfalso
      have hp : Tendsto (fun x ↦ (u x) ^ q)
          (cocompact (EuclideanSpace ℝ (Fin 3))) (𝓝 (0 ^ q)) :=
        (Real.continuousAt_rpow_const _ _ (Or.inr hq0.le)).tendsto.comp hlim0
      rw [Real.zero_rpow hq0.ne'] at hp
      exact not_integrable_of_tendsto_one hL1_1q (by simpa using tendsto_const_nhds.sub hp)
  let f : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ (u y) ^ (q - 1) * (1 - (u y) ^ q)
  have hf_nn : ∀ y, 0 ≤ f y := fun y ↦ by
    refine mul_nonneg (Real.rpow_nonneg (hu_bounds y).1 _) ?_
    linarith [Real.rpow_le_one (hu_bounds y).1 (hu_bounds y).2 hq0.le]
  have hf_cont : Continuous f :=
    (hu_cont.rpow_const fun _ ↦ Or.inr hq1_pos.le).mul
      (continuous_const.sub (hu_cont.rpow_const fun _ ↦ Or.inr hq0.le))
  have hu_eq : ∀ x, u x = cStar * ∫ y, coulombKernel a (x - y) * f y := fun x ↦ by
    simpa [hl0, f] using hsol.eq x
  by_cases hzero : ∃ x₀, u x₀ = 0
  · obtain ⟨x₀, hx₀⟩ := hzero
    have hint0 : ∫ y, coulombKernel a (x₀ - y) * f y = 0 := by
      have hmul := hu_eq x₀
      rw [hx₀] at hmul
      exact (mul_eq_zero.mp hmul.symm).resolve_left hc.ne'
    have hcont_int : Continuous (fun y ↦ coulombKernel a (x₀ - y) * f y) :=
      ((continuous_coulombKernel ha).comp (continuous_const.sub continuous_id)).mul hf_cont
    have hae0 : (fun y ↦ coulombKernel a (x₀ - y) * f y) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun y ↦ mul_nonneg (coulombKernel_nonneg ha.le _)
        (hf_nn y)) (hsol.integrable x₀)).mp hint0
    have hall0 : ∀ y, coulombKernel a (x₀ - y) * f y = 0 :=
      fun y ↦ congr_fun (hcont_int.ae_eq_iff_eq volume continuous_const |>.mp hae0) y
    have hf0 : ∀ y, f y = 0 := fun y ↦
      (mul_eq_zero.mp (hall0 y)).resolve_left (coulombKernel_pos ha (x₀ - y)).ne'
    have hu01 : ∀ y, u y = 0 ∨ u y = 1 := fun y ↦ by
      rcases mul_eq_zero.mp (hf0 y) with h1 | h2
      · left
        by_contra hne
        exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (hu_bounds y).1 (Ne.symm hne)) _).ne' h1
      · right
        have hpow1 : (u y) ^ q = 1 := by linarith
        by_contra hne
        exact (Real.rpow_lt_one (hu_bounds y).1 (lt_of_le_of_ne (hu_bounds y).2 hne) hq0).ne hpow1
    intro x
    rcases hu01 x with hx | hx
    · exact hx
    · exfalso
      let γ : ℝ → ℝ := fun t ↦ u (x₀ + t • (x - x₀))
      have hγ_cont : ContinuousOn γ (Icc 0 1) :=
        (hu_cont.comp (continuous_const.add (continuous_id.smul continuous_const))).continuousOn
      have hmem : (1 / 2 : ℝ) ∈ Icc (γ 0) (γ 1) := by
        simp [γ, hx₀, hx]; norm_num
      obtain ⟨t, _, ht⟩ := intermediate_value_Icc zero_le_one hγ_cont hmem
      rcases hu01 (x₀ + t • (x - x₀)) with h0 | h1 <;> linarith [show γ t = 1 / 2 from ht]
  · push Not at hzero
    have hu_pos : ∀ x, 0 < u x := fun x ↦ lt_of_le_of_ne (hu_bounds x).1 (Ne.symm (hzero x))
    let G : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦
      (u x) ^ q / q - (u x) ^ (2 * q) / (2 * q)
    have hu_grad : ∀ x, HasGradientAt u (cStar • ∫ y, f y • coulombGrad a (x - y)) x := fun x ↦ by
      have hg := coulomb_hasGradientAt (cStar := cStar) ha hf_nn hsol.integrable x
      rwa [show (fun z ↦ cStar * ∫ y, coulombKernel a (z - y) * f y) = u from
        (funext hu_eq).symm] at hg
    have hG_grad : ∀ x,
        HasGradientAt G (f x • (cStar • ∫ y, f y • coulombGrad a (x - y))) x := by
      intro x
      let Φ : ℝ → ℝ := fun t ↦ t ^ q / q - t ^ (2 * q) / (2 * q)
      have hΦ_deriv : HasDerivAt Φ (f x) (u x) := by
        have hpos : 0 < u x := hu_pos x
        have h1 : HasDerivAt (fun t : ℝ ↦ t ^ q / q) ((u x) ^ (q - 1)) (u x) := by
          refine ((Real.hasDerivAt_rpow_const (Or.inl hpos.ne')).div_const q).congr_deriv ?_
          field_simp [hq0.ne']
        have h2 : HasDerivAt (fun t : ℝ ↦ t ^ (2 * q) / (2 * q))
            ((u x) ^ (2 * q - 1)) (u x) := by
          refine ((Real.hasDerivAt_rpow_const (Or.inl hpos.ne')).div_const (2 * q)).congr_deriv ?_
          field_simp [hq0.ne']
        refine (h1.sub h2).congr_deriv ?_
        have hpow : (u x) ^ (2 * q - 1) = (u x) ^ (q - 1) * (u x) ^ q := by
          rw [← Real.rpow_add hpos]
          congr 1; ring
        simp only [f, hpow]; ring
      rw [hasGradientAt_iff_hasFDerivAt]
      have hcomp := hΦ_deriv.comp_hasFDerivAt x (hu_grad x).hasFDerivAt
      refine hcomp.congr_fderiv ?_
      ext v
      simp [smul_eq_mul]
    have huq_int : Integrable (fun x ↦ (u x) ^ q) volume := by
      refine hL1.mono' (hu_cont.rpow_const fun _ ↦ Or.inr hq0.le).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (hu_bounds x).1 _)]
      exact Real.rpow_le_rpow_of_exponent_ge (hu_pos x) (hu_bounds x).2 (by linarith)
    have hu2q_int : Integrable (fun x ↦ (u x) ^ (2 * q)) volume := by
      refine hL1.mono' (hu_cont.rpow_const fun _ ↦ Or.inr (by linarith)).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (hu_bounds x).1 _)]
      exact Real.rpow_le_rpow_of_exponent_ge (hu_pos x) (hu_bounds x).2 (by linarith)
    have huf_eq : ∀ x, u x * f x = (u x) ^ q - (u x) ^ (2 * q) := fun x ↦ by
      have h1 : u x * (u x) ^ (q - 1) = (u x) ^ q := by
        conv_lhs => arg 1; rw [← Real.rpow_one (u x)]
        rw [← Real.rpow_add (hu_pos x)]
        congr 1; ring
      have h2 : (u x) ^ q * (u x) ^ q = (u x) ^ (2 * q) := by
        rw [← Real.rpow_add (hu_pos x)]
        congr 1; ring
      simp only [f]
      calc u x * ((u x) ^ (q - 1) * (1 - (u x) ^ q))
          = (u x * (u x) ^ (q - 1)) * (1 - (u x) ^ q) := by ring
        _ = (u x) ^ q - (u x) ^ q * (u x) ^ q := by rw [h1]; ring
        _ = (u x) ^ q - (u x) ^ (2 * q) := by rw [h2]
    have huf_int : Integrable (fun x ↦ u x * f x) volume :=
      (huq_int.sub hu2q_int).congr (Eventually.of_forall fun x ↦ (huf_eq x).symm)
    have hG_int : Integrable G volume :=
      (huq_int.div_const q).sub (hu2q_int.div_const (2 * q))
    have hpoh := pohozaev_coulomb_integral ha hc hf_cont.aestronglyMeasurable hf_nn
      hsol.integrable hu_eq huf_int hG_int hG_grad
    set A : ℝ := ∫ x, (u x) ^ q
    set B : ℝ := ∫ x, (u x) ^ (2 * q)
    set RHS : ℝ := (cStar / a) * ∫ x, ∫ y, Real.exp (-‖x - y‖ / a) * (f x * f y)
    have hG_val : ∫ x, G x = A / q - B / (2 * q) := by
      simp only [G, A, B]
      rw [integral_sub (huq_int.div_const q) (hu2q_int.div_const (2 * q)),
        integral_div, integral_div]
    have huf_val : ∫ x, u x * f x = A - B := by
      simp_rw [huf_eq]
      exact integral_sub huq_int hu2q_int
    have h109 : ((q - 6) / q) * A + ((3 - q) / q) * B = RHS := by
      rw [hG_val, huf_val] at hpoh
      have halg : ((q - 6) / q) * A + ((3 - q) / q) * B =
          -6 * (A / q - B / (2 * q)) + (A - B) := by
        field_simp [hq0.ne']; ring
      linarith
    have hRHS_nn : 0 ≤ RHS :=
      mul_nonneg (div_pos hc ha).le (integral_nonneg fun x ↦ integral_nonneg fun y ↦
        mul_nonneg (Real.exp_pos _).le (mul_nonneg (hf_nn x) (hf_nn y)))
    have hA_pos : 0 < A := by
      rw [integral_pos_iff_support_of_nonneg
        (fun x ↦ Real.rpow_nonneg (hu_bounds x).1 q) huq_int]
      have hsupp : Function.support (fun x ↦ (u x) ^ q) = univ := by
        ext x; simp [(Real.rpow_pos_of_pos (hu_pos x) q).ne']
      rw [hsupp]; simp
    have hB_pos : 0 < B := by
      rw [integral_pos_iff_support_of_nonneg
        (fun x ↦ Real.rpow_nonneg (hu_bounds x).1 (2 * q)) hu2q_int]
      have hsupp : Function.support (fun x ↦ (u x) ^ (2 * q)) = univ := by
        ext x; simp [(Real.rpow_pos_of_pos (hu_pos x) (2 * q)).ne']
      rw [hsupp]; simp
    have hB_le_A : B ≤ A :=
      integral_mono hu2q_int huq_int fun x ↦
        Real.rpow_le_rpow_of_exponent_ge (hu_pos x) (hu_bounds x).2 (by linarith)
    exfalso
    by_cases hq3 : 3 ≤ q
    · rcases hq6.lt_or_eq with hlt6 | rfl
      · have h1 : ((q - 6) / q) * A < 0 :=
          mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by linarith) hq0) hA_pos
        have h2 : ((3 - q) / q) * B ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (by linarith) hq0.le)
            hB_pos.le
        linarith
      · have h1 : ((6 - 6) / (6 : ℝ)) * A = 0 := by norm_num
        have h2 : ((3 - 6) / (6 : ℝ)) * B < 0 := by linarith
        linarith
    · push Not at hq3
      have hrew : ((q - 6) / q) * A + ((3 - q) / q) * B =
          -(3 / q) * A + ((q - 3) / q) * (A - B) := by
        field_simp [hq0.ne']; ring
      have h1 : -(3 / q) * A < 0 :=
        mul_neg_of_neg_of_pos (neg_lt_zero.mpr (div_pos (by norm_num) hq0)) hA_pos
      have h2 : ((q - 3) / q) * (A - B) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (by linarith) hq0.le)
          (sub_nonneg.mpr hB_le_A)
      linarith

/-- Theorem `\ref{th78}` (`20236.tex:470-479, 2283-2523`): any bounded uniformly continuous
differentiable solution $u$ of `\eqref{A3}` with $u^{q-1}(1 - u^q) \in L^1(\mathbb{R}^3)$
satisfies:
- (i) if $u^{q-1} \in L^1(\mathbb{R}^3)$ and $1 < q \le 6$, then $u \equiv 0$;
- (ii) if $1 - u^q \in L^1(\mathbb{R}^3)$, then $u \equiv 1$. -/
theorem th78 {a l cStar q : ℝ} (ha : 0 < a) (hc : 0 < cStar) (hq : 1 < q)
    {u : EuclideanSpace ℝ (Fin 3) → ℝ} (hu_unif : UniformContinuous u)
    (hu_diff : Differentiable ℝ u)
    (hsol : IsAllenCahnSol a l cStar q u) (hu_bounds : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (hint : Integrable (fun x ↦ (u x) ^ (q - 1) * (1 - (u x) ^ q)) volume) :
    (Integrable (fun x ↦ (u x) ^ (q - 1)) volume ∧ q ≤ 6 → ∀ x, u x = 0) ∧
      (Integrable (fun x ↦ 1 - (u x) ^ q) volume → ∀ x, u x = 1) :=
  ⟨fun ⟨hL1, hq6⟩ ↦ th78_i ha hc hq hq6 hu_unif hu_diff hsol hu_bounds hint hL1,
    fun hL1 ↦ th78_ii ha hc hq hu_unif hsol hu_bounds hint hL1⟩

end Papers.arxiv_2607_05919

end
