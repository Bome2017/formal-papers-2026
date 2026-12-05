module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexander Barvinok, "Computing Gaussian and exponential integrals in R^n", arXiv:2606.23556
(v3), https://arxiv.org/abs/2606.23556. Original paper copyright (c) 2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2606.23556/README.md. -/

public import Mathlib.Probability.Moments.SubGaussian
public import Papers.arxiv_2606_23556.Defs

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts

/-!
# Gaussian Lipschitz Concentration (Theorem 5.1)

This module formalizes Gaussian concentration for real-valued `ℓ²`-Lipschitz functions under
`stdGaussianPi n`, proving the sub-Gaussian MGF bound and the one- and two-sided tail inequalities
from Alexander Barvinok, *Computing Gaussian and exponential integrals in $\mathbb{R}^n$*
(`arXiv:2606.23556v3`), using standard Lean axioms only.

## Main declarations

* `Papers.«arxiv-2606.23556».gaussian_lipschitz_mgf_le`: MGF bound
  `∫ x, Real.exp (f x) ∂stdGaussianPi n ≤ Real.exp (L ^ 2 / 2)`.
* `Papers.«arxiv-2606.23556».gaussian_lipschitz_hasSubgaussianMGF`: `HasSubgaussianMGF` witness.
* `Papers.«arxiv-2606.23556».gaussian_lipschitz_tail_le`: one-sided tail inequality.
* `Papers.«arxiv-2606.23556».gaussian_lipschitz_abs_tail_le`: two-sided tail inequality.

## Source correspondence

Corresponds to Section 5, Theorem 5.1 (lines 524–535) of
`lipschitz.tex` (`arXiv:2606.23556v3`).

## Formalization notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology Convolution

namespace Papers.arxiv_2606_23556

/-! ### Scalar truncation, Euclidean basis, and derivative helpers -/

private theorem integrable_fun_sum {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private theorem integral_fun_sum {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      rw [integral_add (hf i (Finset.mem_insert_self i s))
        (integrable_fun_sum s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
        ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private theorem continuous_fun_sum {X ι E : Type*} [TopologicalSpace X] [TopologicalSpace E]
    [AddCommMonoid E] [ContinuousAdd E] (s : Finset ι) {f : ι → X → E}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simp [continuous_const]
  | @insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private noncomputable def clampReal (R x : ℝ) : ℝ := max (-R) (min R x)

private theorem abs_clampReal_le {R : ℝ} (hR : 0 ≤ R) (x : ℝ) : |clampReal R x| ≤ R := by
  dsimp only [clampReal]
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private theorem abs_clampReal_le_abs {R : ℝ} (hR : 0 ≤ R) (x : ℝ) :
    |clampReal R x| ≤ |x| := by
  dsimp only [clampReal]
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    have hmin_nn : 0 ≤ min R x := le_min hR hx
    rw [max_eq_right (by linarith), abs_of_nonneg hmin_nn]
    exact min_le_right R x
  · rw [abs_of_nonpos hx, min_eq_right (by linarith), abs_le]
    exact ⟨by linarith [le_max_right (-R) x], max_le (by linarith) (by linarith)⟩

private theorem abs_clampReal_sub_le (R a b : ℝ) :
    |clampReal R a - clampReal R b| ≤ |a - b| := by
  have hmin : ∀ x y : ℝ, |min R x - min R y| ≤ |x - y| := fun x y ↦ by
    rcases le_total x R with hx | hx <;> rcases le_total y R with hy | hy
    · simp [min_eq_right hx, min_eq_right hy]
    · rw [min_eq_right hx, min_eq_left hy, abs_le]
      exact ⟨by linarith [neg_abs_le (x - y)], by linarith [abs_nonneg (x - y)]⟩
    · rw [min_eq_left hx, min_eq_right hy, abs_le]
      exact ⟨by linarith [abs_nonneg (x - y)], by linarith [le_abs_self (x - y)]⟩
    · simp [min_eq_left hx, min_eq_left hy]
  have hmax : ∀ x y : ℝ, |max (-R) x - max (-R) y| ≤ |x - y| := fun x y ↦ by
    rcases le_total (-R) x with hx | hx <;> rcases le_total (-R) y with hy | hy
    · simp [max_eq_right hx, max_eq_right hy]
    · rw [max_eq_right hx, max_eq_left hy, abs_le]
      exact ⟨by linarith [abs_nonneg (x - y)], by linarith [le_abs_self (x - y)]⟩
    · rw [max_eq_left hx, max_eq_right hy, abs_le]
      exact ⟨by linarith [neg_abs_le (x - y)], by linarith [abs_nonneg (x - y)]⟩
    · simp [max_eq_left hx, max_eq_left hy]
  exact (hmax (min R a) (min R b)).trans (hmin a b)

private theorem norm_fderiv_le_of_lipschitzWith {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : E → ℝ} {K : ℝ≥0} (hg : LipschitzWith K g)
    (hgd : Differentiable ℝ g) (z : E) :
    ‖fderiv ℝ g z‖ ≤ (K : ℝ) := by
  refine ContinuousLinearMap.opNorm_le_bound _ K.coe_nonneg fun v ↦ ?_
  have hd : HasDerivAt (fun s : ℝ ↦ g (z + s • v)) (fderiv ℝ g z v) 0 := by
    have hline : HasDerivAt (fun s : ℝ ↦ z + s • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
    have hg_at : HasFDerivAt g (fderiv ℝ g z) (z + (0 : ℝ) • v) := by
      simpa using (hgd z).hasFDerivAt
    exact hg_at.comp_hasDerivAt 0 hline
  have hlim : Tendsto (fun s : ℝ ↦ |s|⁻¹ * ‖g (z + s • v) - g z‖)
      (𝓝[≠] (0 : ℝ)) (𝓝 ‖fderiv ℝ g z v‖) := by
    refine hd.tendsto_slope_zero.norm.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (_ : s ≠ 0)
    simp only [zero_add, zero_smul, add_zero, norm_smul, norm_inv, Real.norm_eq_abs]
  refine le_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 0)
  have hlip := hg.dist_le_mul (z + s • v) z
  rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at hlip
  calc |s|⁻¹ * ‖g (z + s • v) - g z‖
      ≤ |s|⁻¹ * ((K : ℝ) * (|s| * ‖v‖)) :=
        mul_le_mul_of_nonneg_left hlip (inv_nonneg.mpr (abs_nonneg s))
    _ = (K : ℝ) * ((|s|⁻¹ * |s|) * ‖v‖) := by ring
    _ = (K : ℝ) * ‖v‖ := by rw [inv_mul_cancel₀ (abs_ne_zero.mpr hs), one_mul]

private theorem norm_fderiv_fderiv_apply_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : E → ℝ} (hg : ContDiff ℝ 2 g) {B : ℝ}
    (hB : ∀ z : E, ‖iteratedFDeriv ℝ 2 g z‖ ≤ B) (z v w : E) :
    ‖fderiv ℝ (fun y ↦ fderiv ℝ g y v) z w‖ ≤ B * ‖v‖ * ‖w‖ := by
  have hdf : Differentiable ℝ (fderiv ℝ g) :=
    (hg.fderiv_right (m := (1 : WithTop ℕ∞)) (by norm_num)).differentiable one_ne_zero
  have hfd : HasFDerivAt (fun y ↦ fderiv ℝ g y v)
      ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ g) z)) z :=
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp z (hdf z).hasFDerivAt
  have h2 := iteratedFDeriv_two_apply (𝕜 := ℝ) g z ![w, v]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h2
  rw [hfd.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, ← h2]
  have hle := (iteratedFDeriv ℝ 2 g z).le_opNorm ![w, v]
  have hprod : ∏ i : Fin 2, ‖![w, v] i‖ = ‖w‖ * ‖v‖ := by simp [Fin.prod_univ_two]
  rw [hprod] at hle
  calc ‖iteratedFDeriv ℝ 2 g z ![w, v]‖
      ≤ ‖iteratedFDeriv ℝ 2 g z‖ * (‖w‖ * ‖v‖) := hle
    _ ≤ B * (‖w‖ * ‖v‖) := mul_le_mul_of_nonneg_right (hB z) (by positivity)
    _ = B * ‖v‖ * ‖w‖ := by ring

private theorem differentiable_fderiv_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : E → ℝ} (hg : ContDiff ℝ 2 g) (v : E) :
    Differentiable ℝ (fun y ↦ fderiv ℝ g y v) := fun z ↦ by
  have hdf : Differentiable ℝ (fderiv ℝ g) :=
    (hg.fderiv_right (m := (1 : WithTop ℕ∞)) (by norm_num)).differentiable one_ne_zero
  exact (ContinuousLinearMap.apply ℝ ℝ v).differentiableAt.comp z (hdf z)

private theorem continuous_fderiv_apply_fderiv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : E → ℝ} (hg : ContDiff ℝ 2 g) (v w : E) :
    Continuous (fun z ↦ fderiv ℝ (fun y ↦ fderiv ℝ g y v) z w) := by
  have hcd1 : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (m := (1 : WithTop ℕ∞)) (by norm_num)
  have hcdv : ContDiff ℝ 1 (fun y ↦ fderiv ℝ g y v) :=
    (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp hcd1
  exact (hcdv.continuous_fderiv one_ne_zero).clm_apply continuous_const

private theorem integrable_abs_coord_stdGaussianPi (n : ℕ) (k : Fin n) :
    Integrable (fun x : Fin n → ℝ ↦ |x k|) (stdGaussianPi n) := by
  refine (integrable_exp_mul_l2Norm_stdGaussianPi n 1).mono'
    ((continuous_apply k).abs.aestronglyMeasurable) (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (abs_nonneg _), one_mul]
  have hkx : |x k| ≤ l2Norm x := by
    rw [l2Norm_def]
    exact Real.abs_le_sqrt
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ k))
  exact hkx.trans (by linarith [Real.add_one_le_exp (l2Norm x)])

private theorem withLp_toLp_eq_sum_single (n : ℕ) (x : Fin n → ℝ) :
    WithLp.toLp 2 x = ∑ k : Fin n, x k • EuclideanSpace.single k (1 : ℝ) := by
  ext j
  rw [PiLp.toLp_apply, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single j]
  · simp [EuclideanSpace.single]
  · intro k _ hk; simp [EuclideanSpace.single, hk.symm]
  · intro hj; exact (hj (Finset.mem_univ j)).elim

private theorem norm_euclidean_single (n : ℕ) (k : Fin n) :
    ‖EuclideanSpace.single k (1 : ℝ)‖ = 1 := by
  simp [EuclideanSpace.single]

private theorem abs_fderiv_single_le {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {K : ℝ} (hK : ∀ z, ‖fderiv ℝ g z‖ ≤ K) (z : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    |fderiv ℝ g z (EuclideanSpace.single k (1 : ℝ))| ≤ K := by
  rw [← Real.norm_eq_abs]
  calc ‖fderiv ℝ g z (EuclideanSpace.single k (1 : ℝ))‖
      ≤ ‖fderiv ℝ g z‖ * ‖EuclideanSpace.single k (1 : ℝ)‖ := (fderiv ℝ g z).le_opNorm _
    _ = ‖fderiv ℝ g z‖ := by rw [norm_euclidean_single, mul_one]
    _ ≤ K := hK z

private theorem abs_fderiv_fderiv_single_le {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ContDiff ℝ 2 g) {B : ℝ} (hB : ∀ z, ‖iteratedFDeriv ℝ 2 g z‖ ≤ B)
    (z : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    |fderiv ℝ (fun w ↦ fderiv ℝ g w (EuclideanSpace.single k (1 : ℝ))) z
      (EuclideanSpace.single k (1 : ℝ))| ≤ B := by
  rw [← Real.norm_eq_abs]
  calc ‖fderiv ℝ (fun w ↦ fderiv ℝ g w (EuclideanSpace.single k (1 : ℝ))) z
          (EuclideanSpace.single k (1 : ℝ))‖
      ≤ B * ‖EuclideanSpace.single k (1 : ℝ)‖ * ‖EuclideanSpace.single k (1 : ℝ)‖ :=
        norm_fderiv_fderiv_apply_le hg hB z _ _
    _ = B := by rw [norm_euclidean_single, mul_one, mul_one]

/-! ### Ornstein–Uhlenbeck semigroup and Bakry–Émery argument -/

private noncomputable def ouA (t : ℝ) : ℝ := Real.exp (-t)

private noncomputable def ouB (t : ℝ) : ℝ := √(1 - Real.exp (-2 * t))

private theorem ouA_zero : ouA 0 = 1 := by simp [ouA]

private theorem ouB_zero : ouB 0 = 0 := by simp [ouB]

private theorem ouA_pos (t : ℝ) : 0 < ouA t := Real.exp_pos (-t)

private theorem ouA_le_one {t : ℝ} (ht : 0 ≤ t) : ouA t ≤ 1 := by
  rw [ouA, Real.exp_le_one_iff]
  linarith

private theorem ouB_pos {t : ℝ} (ht : 0 < t) : 0 < ouB t := by
  rw [ouB, Real.sqrt_pos]
  have hexp : Real.exp (-2 * t) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  linarith

private theorem ouB_le_of_le {s t : ℝ} (hst : s ≤ t) : ouB s ≤ ouB t := by
  refine Real.sqrt_le_sqrt ?_
  have hexp : Real.exp (-2 * t) ≤ Real.exp (-2 * s) := Real.exp_le_exp.mpr (by linarith)
  linarith

private theorem hasDerivAt_ouA (t : ℝ) : HasDerivAt ouA (-ouA t) t := by
  change HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t
  simpa using (hasDerivAt_id t).neg.exp

private theorem hasDerivAt_ouB {t : ℝ} (ht : 0 < t) :
    HasDerivAt ouB (ouA t ^ 2 / ouB t) t := by
  have hne : 1 - Real.exp (-2 * t) ≠ 0 := by
    have := ouB_pos ht
    rw [ouB, Real.sqrt_pos] at this
    exact this.ne'
  have h2 : HasDerivAt (fun s : ℝ ↦ -2 * s) (-2) t := by
    simpa using (hasDerivAt_id t).const_mul (-2 : ℝ)
  have h1 : HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-2 * s)) (2 * Real.exp (-2 * t)) t := by
    simpa [mul_comm] using h2.exp.const_sub (1 : ℝ)
  refine (h1.sqrt hne).congr_deriv ?_
  have ha : ouA t ^ 2 = Real.exp (-2 * t) := by rw [ouA, ← Real.exp_nat_mul]; ring_nf
  rw [ha, ouB]
  field_simp

private theorem tendsto_ouA : Tendsto ouA atTop (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero

private theorem tendsto_ouB : Tendsto ouB atTop (𝓝 1) := by
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-2 * t)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_mul, id_eq] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (by norm_num))
  have hsub : Tendsto (fun t : ℝ ↦ 1 - Real.exp (-2 * t)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hexp
  have hsqrt := hsub.sqrt
  rw [Real.sqrt_one] at hsqrt
  exact hsqrt

private noncomputable def ouVec {n : ℕ} (t : ℝ) (x y : Fin n → ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (ouA t • x + ouB t • y)

private theorem ouVec_eq_add_smul {n : ℕ} (t : ℝ) (x y : Fin n → ℝ) :
    ouVec t x y = ouA t • WithLp.toLp 2 x + ouB t • WithLp.toLp 2 y := by
  ext j; simp [ouVec]

private theorem ouVec_update_right {n : ℕ} (t : ℝ) (x y : Fin n → ℝ) (k : Fin n) (u : ℝ) :
    ouVec t x (Function.update y k u) =
      ouVec t x (Function.update y k 0) + (ouB t * u) • EuclideanSpace.single k (1 : ℝ) := by
  ext j
  simp only [ouVec, EuclideanSpace.single, PiLp.toLp_apply, PiLp.add_apply, PiLp.smul_apply,
    PiLp.ofLp_single, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  by_cases hj : j = k
  · subst hj; simp [Function.update_self]
  · simp [hj]

private theorem ouVec_update_left {n : ℕ} (t : ℝ) (x y : Fin n → ℝ) (k : Fin n) (u : ℝ) :
    ouVec t (Function.update x k u) y =
      ouVec t (Function.update x k 0) y + (ouA t * u) • EuclideanSpace.single k (1 : ℝ) := by
  ext j
  simp only [ouVec, EuclideanSpace.single, PiLp.toLp_apply, PiLp.add_apply, PiLp.smul_apply,
    PiLp.ofLp_single, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  by_cases hj : j = k
  · subst hj; simp [Function.update_self, add_comm]
  · simp [hj]

private noncomputable def ouP {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ)
    (x : Fin n → ℝ) : ℝ :=
  ∫ y, g (ouVec t x y) ∂stdGaussianPi n

private noncomputable def ouP₁ {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ)
    (k : Fin n) (x : Fin n → ℝ) : ℝ :=
  ∫ y, fderiv ℝ g (ouVec t x y) (EuclideanSpace.single k (1 : ℝ)) ∂stdGaussianPi n

private noncomputable def ouP₂ {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ)
    (k : Fin n) (x : Fin n → ℝ) : ℝ :=
  ∫ y, fderiv ℝ (fun z ↦ fderiv ℝ g z (EuclideanSpace.single k (1 : ℝ)))
    (ouVec t x y) (EuclideanSpace.single k (1 : ℝ)) ∂stdGaussianPi n

private noncomputable def ouU {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) : ℝ :=
  ∫ x, Real.exp (ouP g t x) ∂stdGaussianPi n

private theorem continuous_ouVec_right {n : ℕ} (t : ℝ) (x : Fin n → ℝ) :
    Continuous (fun y : Fin n → ℝ ↦ ouVec t x y) := by
  simp_rw [ouVec_eq_add_smul]
  exact continuous_const.add ((PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).const_smul (ouB t))

private theorem continuous_ouVec_left {n : ℕ} (t : ℝ) (y : Fin n → ℝ) :
    Continuous (fun x : Fin n → ℝ ↦ ouVec t x y) := by
  simp_rw [ouVec_eq_add_smul]
  exact ((PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).const_smul (ouA t)).add continuous_const

private theorem continuous_ouVec_time {n : ℕ} (x y : Fin n → ℝ) :
    Continuous (fun t : ℝ ↦ ouVec t x y) := by
  simp_rw [ouVec_eq_add_smul]
  have ha : Continuous ouA := Real.continuous_exp.comp continuous_neg
  have hb : Continuous ouB :=
    (continuous_const.sub (Real.continuous_exp.comp (continuous_const.mul continuous_id))).sqrt
  exact (ha.smul continuous_const).add (hb.smul continuous_const)

private theorem continuous_ouP {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_cont : Continuous g) {M : ℝ} (hM : ∀ z, |g z| ≤ M) (t : ℝ) :
    Continuous (ouP g t) := by
  change Continuous fun x ↦ ∫ y, g (ouVec t x y) ∂stdGaussianPi n
  refine continuous_of_dominated (bound := fun _ ↦ M) (fun x ↦ ?_) (fun x ↦ .of_forall fun y ↦ ?_)
    (integrable_const (μ := stdGaussianPi n) M) (.of_forall fun y ↦ ?_)
  · exact (hg_cont.comp (continuous_ouVec_right t x)).aestronglyMeasurable
  · exact hM (ouVec t x y)
  · exact hg_cont.comp (continuous_ouVec_left t y)

private theorem continuous_ouP₁ {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ContDiff ℝ 2 g) {K : ℝ} (hK : ∀ z, ‖fderiv ℝ g z‖ ≤ K) (t : ℝ) (k : Fin n) :
    Continuous (ouP₁ g t k) := by
  change Continuous fun x ↦ ∫ y, fderiv ℝ g (ouVec t x y) (EuclideanSpace.single k 1)
    ∂stdGaussianPi n
  have hdf : Continuous (fun z ↦ fderiv ℝ g z (EuclideanSpace.single k (1 : ℝ))) :=
    (hg.continuous_fderiv (by norm_num)).clm_apply continuous_const
  refine continuous_of_dominated (bound := fun _ ↦ K) (fun x ↦ ?_) (fun x ↦ .of_forall fun y ↦ ?_)
    (integrable_const (μ := stdGaussianPi n) K) (.of_forall fun y ↦ ?_)
  · exact (hdf.comp (continuous_ouVec_right t x)).aestronglyMeasurable
  · exact abs_fderiv_single_le hK (ouVec t x y) k
  · exact hdf.comp (continuous_ouVec_left t y)

private theorem continuous_ouP₂ {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ContDiff ℝ 2 g) {B : ℝ} (hB : ∀ z, ‖iteratedFDeriv ℝ 2 g z‖ ≤ B)
    (t : ℝ) (k : Fin n) :
    Continuous (ouP₂ g t k) := by
  change Continuous fun x ↦ ∫ y, fderiv ℝ (fun w ↦ fderiv ℝ g w (EuclideanSpace.single k 1))
    (ouVec t x y) (EuclideanSpace.single k 1) ∂stdGaussianPi n
  have hc : Continuous (fun z ↦ fderiv ℝ (fun w ↦ fderiv ℝ g w (EuclideanSpace.single k 1))
      z (EuclideanSpace.single k 1)) :=
    continuous_fderiv_apply_fderiv hg (EuclideanSpace.single k 1) (EuclideanSpace.single k 1)
  refine continuous_of_dominated (bound := fun _ ↦ B) (fun x ↦ ?_) (fun x ↦ .of_forall fun y ↦ ?_)
    (integrable_const (μ := stdGaussianPi n) B) (.of_forall fun y ↦ ?_)
  · exact (hc.comp (continuous_ouVec_right t x)).aestronglyMeasurable
  · exact abs_fderiv_fderiv_single_le hg hB (ouVec t x y) k
  · exact hc.comp (continuous_ouVec_left t y)

private theorem abs_ouP_le {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {M : ℝ} (hM : ∀ z, |g z| ≤ M) (t : ℝ) (x : Fin n → ℝ) :
    |ouP g t x| ≤ M := by
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le (integrable_const (μ := stdGaussianPi n) M)
    (.of_forall fun y ↦ hM (ouVec t x y))).trans (by simp)

private theorem abs_ouP₁_le {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {K : ℝ} (hK : ∀ z, ‖fderiv ℝ g z‖ ≤ K) (t : ℝ) (k : Fin n) (x : Fin n → ℝ) :
    |ouP₁ g t k x| ≤ K := by
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le (integrable_const (μ := stdGaussianPi n) K)
    (.of_forall fun y ↦ abs_fderiv_single_le hK (ouVec t x y) k)).trans (by simp)

private theorem abs_ouP₂_le {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ContDiff ℝ 2 g) {B : ℝ} (hB : ∀ z, ‖iteratedFDeriv ℝ 2 g z‖ ≤ B)
    (t : ℝ) (k : Fin n) (x : Fin n → ℝ) :
    |ouP₂ g t k x| ≤ B := by
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le (integrable_const (μ := stdGaussianPi n) B)
    (.of_forall fun y ↦ abs_fderiv_fderiv_single_le hg hB (ouVec t x y) k)).trans (by simp)

private theorem abs_exp_ouP_le {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {M : ℝ} (hM : ∀ z, |g z| ≤ M) (t : ℝ) (x : Fin n → ℝ) :
    |Real.exp (ouP g t x)| ≤ Real.exp M := by
  rw [abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr (le_trans (le_abs_self _) (abs_ouP_le hM t x))

private theorem continuous_ouP_time {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_cont : Continuous g) {M : ℝ} (hM : ∀ z, |g z| ≤ M) (x : Fin n → ℝ) :
    Continuous (fun t ↦ ouP g t x) := by
  change Continuous fun t ↦ ∫ y, g (ouVec t x y) ∂stdGaussianPi n
  refine continuous_of_dominated (bound := fun _ ↦ M) (fun t ↦ ?_) (fun t ↦ .of_forall fun y ↦ ?_)
    (integrable_const (μ := stdGaussianPi n) M) (.of_forall fun y ↦ ?_)
  · exact (hg_cont.comp (continuous_ouVec_right t x)).aestronglyMeasurable
  · exact hM (ouVec t x y)
  · exact hg_cont.comp (continuous_ouVec_time x y)

private theorem continuous_ouU {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_cont : Continuous g) {M : ℝ} (hM : ∀ z, |g z| ≤ M) :
    Continuous (ouU g) := by
  change Continuous fun t ↦ ∫ x, Real.exp (ouP g t x) ∂stdGaussianPi n
  refine continuous_of_dominated (bound := fun _ ↦ Real.exp M) (fun t ↦ ?_)
    (fun t ↦ .of_forall fun x ↦ ?_)
    (integrable_const (μ := stdGaussianPi n) (Real.exp M)) (.of_forall fun x ↦ ?_)
  · exact ((continuous_ouP hg_cont hM t).rexp).aestronglyMeasurable
  · exact abs_exp_ouP_le hM t x
  · exact (continuous_ouP_time hg_cont hM x).rexp

private theorem hasDerivAt_ouP {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ContDiff ℝ 2 g) {M K B : ℝ} (hM : ∀ z, |g z| ≤ M)
    (hK : ∀ z, ‖fderiv ℝ g z‖ ≤ K) (hB : ∀ z, ‖iteratedFDeriv ℝ 2 g z‖ ≤ B)
    {t : ℝ} (ht : 0 < t) (x : Fin n → ℝ) :
    HasDerivAt (fun s ↦ ouP g s x)
      (∑ k : Fin n, (-ouA t * x k * ouP₁ g t k x + ouA t ^ 2 * ouP₂ g t k x)) t := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  let F : ℝ → (Fin n → ℝ) → ℝ := fun s y ↦ g (ouVec s x y)
  let F' : ℝ → (Fin n → ℝ) → ℝ := fun s y ↦
    ∑ k : Fin n, (-ouA s * x k + (ouA s ^ 2 / ouB s) * y k) *
      fderiv ℝ g (ouVec s x y) (EuclideanSpace.single k (1 : ℝ))
  let bound : (Fin n → ℝ) → ℝ := fun y ↦
    ∑ k : Fin n, (|x k| + (1 / ouB (t / 2)) * |y k|) * K
  have hbound_int : Integrable bound (stdGaussianPi n) :=
    integrable_fun_sum _ fun k _ ↦ ((integrable_const |x k|).add
      ((integrable_abs_coord_stdGaussianPi n k).const_mul (1 / ouB (t / 2)))).mul_const K
  have hdf : Continuous (fun z ↦ fderiv ℝ g z) := hg.continuous_fderiv (by norm_num)
  have hF_meas : ∀ s : ℝ, AEStronglyMeasurable (F s) (stdGaussianPi n) := fun s ↦
    (hg.continuous.comp (continuous_ouVec_right s x)).aestronglyMeasurable
  have hterm_meas : ∀ s : ℝ, ∀ k : Fin n, AEStronglyMeasurable
      (fun y : Fin n → ℝ ↦ (-ouA s * x k + (ouA s ^ 2 / ouB s) * y k) *
        fderiv ℝ g (ouVec s x y) (EuclideanSpace.single k (1 : ℝ))) (stdGaussianPi n) :=
    fun s k ↦ ((continuous_const.add (continuous_const.mul (continuous_apply k))).mul
      ((hdf.comp (continuous_ouVec_right s x)).clm_apply continuous_const)).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' t) (stdGaussianPi n) :=
    Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦ hterm_meas t k
  have hF_int : Integrable (F t) (stdGaussianPi n) :=
    (integrable_const M).mono' (hF_meas t) (.of_forall fun y ↦ hM _)
  have hs_mem : Ioo (t / 2) (t + 1) ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
  have h_diff : ∀ y : Fin n → ℝ, ∀ s ∈ Ioo (t / 2) (t + 1),
      HasDerivAt (fun r ↦ F r y) (F' s y) s := fun y s hs ↦ by
    have hvec : HasDerivAt (fun r ↦ ouVec r x y)
        ((-ouA s) • WithLp.toLp 2 x + (ouA s ^ 2 / ouB s) • WithLp.toLp 2 y) s := by
      have hsum := ((hasDerivAt_ouA s).smul_const (WithLp.toLp 2 x)).fun_add
        ((hasDerivAt_ouB (by linarith [hs.1])).smul_const (WithLp.toLp 2 y))
      have hfn : (fun r ↦ ouA r • WithLp.toLp 2 x + ouB r • WithLp.toLp 2 y) =
          fun r ↦ ouVec r x y := funext fun r ↦ (ouVec_eq_add_smul r x y).symm
      rwa [hfn] at hsum
    have hcomp := (hg.differentiable (by norm_num) (ouVec s x y)).hasFDerivAt.comp_hasDerivAt s hvec
    refine hcomp.congr_deriv ?_
    rw [withLp_toLp_eq_sum_single n x, withLp_toLp_eq_sum_single n y,
      Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_smul, smul_smul, ← add_smul, map_smul, smul_eq_mul]
  have hterm_bound : ∀ (y : Fin n → ℝ) (k : Fin n) {s : ℝ}, s ∈ Ioo (t / 2) (t + 1) →
      ‖(-ouA s * x k + (ouA s ^ 2 / ouB s) * y k) *
        fderiv ℝ g (ouVec s x y) (EuclideanSpace.single k (1 : ℝ))‖ ≤
      (|x k| + (1 / ouB (t / 2)) * |y k|) * K := fun y k {s} hs ↦ by
    have hs_pos : 0 < s := by linarith [hs.1]
    have ha_nn : 0 ≤ ouA s := (ouA_pos s).le
    have ha_le : ouA s ≤ 1 := ouA_le_one hs_pos.le
    have hb_pos : 0 < ouB (t / 2) := ouB_pos (by linarith)
    have hb_le : ouB (t / 2) ≤ ouB s := ouB_le_of_le hs.1.le
    have hcoeff : ouA s ^ 2 / ouB s ≤ 1 / ouB (t / 2) :=
      div_le_div₀ zero_le_one (by nlinarith) hb_pos hb_le
    rw [Real.norm_eq_abs, abs_mul]
    have hc_le : |-ouA s * x k + (ouA s ^ 2 / ouB s) * y k| ≤
        |x k| + (1 / ouB (t / 2)) * |y k| := by
      calc |-ouA s * x k + (ouA s ^ 2 / ouB s) * y k|
          ≤ |-ouA s * x k| + |(ouA s ^ 2 / ouB s) * y k| := abs_add_le _ _
        _ = ouA s * |x k| + (ouA s ^ 2 / ouB s) * |y k| := by
            rw [abs_mul, abs_neg, abs_of_nonneg ha_nn, abs_mul,
              abs_of_nonneg (div_nonneg (sq_nonneg (ouA s)) (ouB_pos hs_pos).le)]
        _ ≤ 1 * |x k| + (1 / ouB (t / 2)) * |y k| := by gcongr
        _ = |x k| + (1 / ouB (t / 2)) * |y k| := by ring
    exact mul_le_mul hc_le (abs_fderiv_single_le hK _ k) (abs_nonneg _) (by positivity)
  have h_bound : ∀ y : Fin n → ℝ, ∀ s ∈ Ioo (t / 2) (t + 1), ‖F' s y‖ ≤ bound y := fun y s hs ↦
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ hterm_bound y k hs)
  obtain ⟨_, hderiv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_mem
    (Eventually.of_forall hF_meas) hF_int hF'_meas (.of_forall h_bound) hbound_int
    (.of_forall h_diff)
  refine hderiv.congr_deriv ?_
  have ht_mem : t ∈ Ioo (t / 2) (t + 1) := ⟨by linarith, by linarith⟩
  have hint_term : ∀ k : Fin n, Integrable
      (fun y : Fin n → ℝ ↦ (-ouA t * x k + (ouA t ^ 2 / ouB t) * y k) *
        fderiv ℝ g (ouVec t x y) (EuclideanSpace.single k (1 : ℝ))) (stdGaussianPi n) := fun k ↦
    (((integrable_const |x k|).add
      ((integrable_abs_coord_stdGaussianPi n k).const_mul (1 / ouB (t / 2)))).mul_const K).mono'
      (hterm_meas t k) (.of_forall fun y ↦ hterm_bound y k ht_mem)
  rw [integral_fun_sum _ fun k _ ↦ hint_term k]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hint1 : Integrable (fun y : Fin n → ℝ ↦
      fderiv ℝ g (ouVec t x y) (EuclideanSpace.single k (1 : ℝ))) (stdGaussianPi n) :=
    (integrable_const K).mono' ((hdf.comp (continuous_ouVec_right t x)).clm_apply
      continuous_const).aestronglyMeasurable (.of_forall fun y ↦ abs_fderiv_single_le hK _ k)
  have hint2 : Integrable (fun y : Fin n → ℝ ↦
      y k * fderiv ℝ g (ouVec t x y) (EuclideanSpace.single k (1 : ℝ))) (stdGaussianPi n) := by
    refine ((integrable_abs_coord_stdGaussianPi n k).mul_const K).mono'
      ((continuous_apply k).aestronglyMeasurable.mul hint1.aestronglyMeasurable)
      (.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_fderiv_single_le hK _ k) (abs_nonneg _)
  have hsplit : (∫ y, (-ouA t * x k + (ouA t ^ 2 / ouB t) * y k) *
      fderiv ℝ g (ouVec t x y) (EuclideanSpace.single k (1 : ℝ)) ∂stdGaussianPi n) =
      (-ouA t * x k) * ouP₁ g t k x + (ouA t ^ 2 / ouB t) *
        ∫ y, y k * fderiv ℝ g (ouVec t x y) (EuclideanSpace.single k (1 : ℝ)) ∂stdGaussianPi n := by
    have hfun : (fun y : Fin n → ℝ ↦ (-ouA t * x k + (ouA t ^ 2 / ouB t) * y k) *
        fderiv ℝ g (ouVec t x y) (EuclideanSpace.single k (1 : ℝ))) =
        fun y ↦ (-ouA t * x k) * fderiv ℝ g (ouVec t x y) (EuclideanSpace.single k (1 : ℝ)) +
          (ouA t ^ 2 / ouB t) *
            (y k * fderiv ℝ g (ouVec t x y) (EuclideanSpace.single k (1 : ℝ))) := by
      ext y; ring
    rw [hfun, integral_add (hint1.const_mul _) (hint2.const_mul _),
      integral_const_mul, integral_const_mul]
    rfl
  rw [hsplit]
  have hibp : ∫ y,
    y k * fderiv ℝ g (ouVec t x y) (EuclideanSpace.single k (1 : ℝ)) ∂stdGaussianPi n =
      ouB t * ouP₂ g t k x := by
    let H : (Fin n → ℝ) → ℝ := fun y ↦
      y k * fderiv ℝ g (ouVec t x y) (EuclideanSpace.single k (1 : ℝ))
    let H₂ : (Fin n → ℝ) → ℝ := fun y ↦
      fderiv ℝ (fun z ↦ fderiv ℝ g z (EuclideanSpace.single k (1 : ℝ)))
        (ouVec t x y) (EuclideanSpace.single k (1 : ℝ))
    have hH₂_int : Integrable H₂ (stdGaussianPi n) :=
      (integrable_const B).mono' ((continuous_fderiv_apply_fderiv hg (EuclideanSpace.single k 1)
        (EuclideanSpace.single k 1)).comp (continuous_ouVec_right t x)).aestronglyMeasurable
        (.of_forall fun y ↦ abs_fderiv_fderiv_single_le hg hB _ k)
    rw [stdGaussianPi_def n, ← TauCeti.integral_integral_update_pi
      (fun _ : Fin n ↦ gaussianReal 0 1) k (by rwa [← stdGaussianPi_def n])]
    have hinner : ∀ y : Fin n → ℝ,
        (∫ u, H (Function.update y k u) ∂gaussianReal 0 1) =
          ouB t * ∫ u, H₂ (Function.update y k u) ∂gaussianReal 0 1 := fun y ↦ by
      let ψ : ℝ → ℝ := fun u ↦
        fderiv ℝ g (ouVec t x (Function.update y k u)) (EuclideanSpace.single k (1 : ℝ))
      have hupd : (fun v ↦ ouVec t x (Function.update y k v)) = fun v ↦
          ouVec t x (Function.update y k 0) + (ouB t * v) • EuclideanSpace.single k (1 : ℝ) :=
        funext fun v ↦ ouVec_update_right t x y k v
      have hψ_deriv : ∀ u : ℝ, HasDerivAt ψ (ouB t * H₂ (Function.update y k u)) u := fun u ↦ by
        have hvec_u : HasDerivAt (fun v ↦ ouVec t x (Function.update y k v))
            (ouB t • EuclideanSpace.single k (1 : ℝ)) u := by
          rw [hupd]
          have hmul : HasDerivAt (fun v : ℝ ↦ ouB t * v) (ouB t * 1) u :=
            (hasDerivAt_id u).const_mul (ouB t)
          simpa using (hmul.smul_const (EuclideanSpace.single k (1 : ℝ))).const_add
            (ouVec t x (Function.update y k 0))
        have hfd := ((differentiable_fderiv_apply hg (EuclideanSpace.single k (1 : ℝ))
          (ouVec t x (Function.update y k u))).hasFDerivAt).comp_hasDerivAt u hvec_u
        refine hfd.congr_deriv ?_
        change fderiv ℝ (fun z ↦ fderiv ℝ g z (EuclideanSpace.single k 1))
          (ouVec t x (Function.update y k u)) (ouB t • EuclideanSpace.single k 1) =
          ouB t * H₂ (Function.update y k u)
        rw [map_smul, smul_eq_mul]
      have hψ_diff : Differentiable ℝ ψ := fun u ↦ (hψ_deriv u).differentiableAt
      have hψ_xint : Integrable (fun u ↦ u * ψ u) (gaussianReal 0 1) := by
        refine ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul K).mono'
          (continuous_id.mul hψ_diff.continuous).aestronglyMeasurable (.of_forall fun u ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, mul_comm K |u|]
        exact mul_le_mul_of_nonneg_left (abs_fderiv_single_le hK _ k) (abs_nonneg u)
      have hψ_dint : Integrable (deriv ψ) (gaussianReal 0 1) := by
        have hder_eq : deriv ψ = fun u ↦ ouB t * H₂ (Function.update y k u) :=
          funext fun u ↦ (hψ_deriv u).deriv
        rw [hder_eq]
        refine (integrable_const (|ouB t| * B)).mono' ?_ (.of_forall fun u ↦ ?_)
        · have hc := continuous_fderiv_apply_fderiv hg (EuclideanSpace.single k 1)
            (EuclideanSpace.single k 1)
          refine (continuous_const.mul (hc.comp ?_)).aestronglyMeasurable
          rw [hupd]
          exact continuous_const.add ((continuous_const.mul continuous_id).smul continuous_const)
        · rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_left (abs_fderiv_fderiv_single_le hg hB _ k) (abs_nonneg _)
      have hstein := TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal ψ
        hψ_diff hψ_xint hψ_dint
      have hH_eq : (fun u ↦ H (Function.update y k u)) = fun u ↦ u * ψ u := by
        ext u; simp [H, ψ, Function.update_self]
      have hder_eq : deriv ψ = fun u ↦ ouB t * H₂ (Function.update y k u) :=
        funext fun u ↦ (hψ_deriv u).deriv
      rw [hH_eq, hstein, hder_eq, integral_const_mul]
    dsimp only [H] at hinner
    simp_rw [hinner]
    rw [integral_const_mul, TauCeti.integral_integral_update_pi (fun _ : Fin n ↦ gaussianReal 0 1) k
      (by rwa [← stdGaussianPi_def n]), ← stdGaussianPi_def n]
    rfl
  rw [hibp]
  have hb_ne : ouB t ≠ 0 := (ouB_pos ht).ne'
  field_simp

private theorem hasDerivAt_ouP_update {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ContDiff ℝ 2 g) {M K : ℝ} (hM : ∀ z, |g z| ≤ M)
    (hK : ∀ z, ‖fderiv ℝ g z‖ ≤ K) (t : ℝ) (x : Fin n → ℝ) (k : Fin n) (u : ℝ) :
    HasDerivAt (fun v ↦ ouP g t (Function.update x k v))
      (ouA t * ouP₁ g t k (Function.update x k u)) u := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  let F : ℝ → (Fin n → ℝ) → ℝ := fun v y ↦ g (ouVec t (Function.update x k v) y)
  let F' : ℝ → (Fin n → ℝ) → ℝ := fun v y ↦
    ouA t * fderiv ℝ g (ouVec t (Function.update x k v) y) (EuclideanSpace.single k (1 : ℝ))
  have hdf : Continuous (fun z ↦ fderiv ℝ g z) := hg.continuous_fderiv (by norm_num)
  have hF_meas : ∀ v : ℝ, AEStronglyMeasurable (F v) (stdGaussianPi n) := fun v ↦
    (hg.continuous.comp (continuous_ouVec_right t (Function.update x k v))).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' u) (stdGaussianPi n) :=
    (continuous_const.mul ((hdf.comp (continuous_ouVec_right t
      (Function.update x k u))).clm_apply continuous_const)).aestronglyMeasurable
  have hF_int : Integrable (F u) (stdGaussianPi n) :=
    (integrable_const M).mono' (hF_meas u) (.of_forall fun y ↦ hM _)
  have h_diff : ∀ y : Fin n → ℝ, ∀ v ∈ (univ : Set ℝ),
      HasDerivAt (fun r ↦ F r y) (F' v y) v := fun y v _ ↦ by
    have hupd : (fun r ↦ ouVec t (Function.update x k r) y) = fun r ↦
        ouVec t (Function.update x k 0) y + (ouA t * r) • EuclideanSpace.single k (1 : ℝ) :=
      funext fun r ↦ ouVec_update_left t x y k r
    have hvec : HasDerivAt (fun r ↦ ouVec t (Function.update x k r) y)
        (ouA t • EuclideanSpace.single k (1 : ℝ)) v := by
      rw [hupd]
      have hmul : HasDerivAt (fun r : ℝ ↦ ouA t * r) (ouA t * 1) v :=
        (hasDerivAt_id v).const_mul (ouA t)
      simpa using (hmul.smul_const (EuclideanSpace.single k (1 : ℝ))).const_add
        (ouVec t (Function.update x k 0) y)
    have hcomp := (hg.differentiable (by norm_num)
      (ouVec t (Function.update x k v) y)).hasFDerivAt.comp_hasDerivAt v hvec
    refine hcomp.congr_deriv ?_
    change fderiv ℝ g (ouVec t (Function.update x k v) y)
      (ouA t • EuclideanSpace.single k (1 : ℝ)) = F' v y
    rw [map_smul, smul_eq_mul]
  have h_bound : ∀ y : Fin n → ℝ, ∀ v ∈ (univ : Set ℝ), ‖F' v y‖ ≤ |ouA t| * K :=
    fun y v _ ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_fderiv_single_le hK _ k) (abs_nonneg _)
  obtain ⟨_, hderiv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le univ_mem
    (Eventually.of_forall hF_meas) hF_int hF'_meas (.of_forall h_bound) (integrable_const _)
    (.of_forall h_diff)
  refine hderiv.congr_deriv ?_
  exact integral_const_mul _ _

private theorem hasDerivAt_ouP₁_update {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ContDiff ℝ 2 g) {K B : ℝ} (hK : ∀ z, ‖fderiv ℝ g z‖ ≤ K)
    (hB : ∀ z, ‖iteratedFDeriv ℝ 2 g z‖ ≤ B)
    (t : ℝ) (x : Fin n → ℝ) (k : Fin n) (u : ℝ) :
    HasDerivAt (fun v ↦ ouP₁ g t k (Function.update x k v))
      (ouA t * ouP₂ g t k (Function.update x k u)) u := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  let F : ℝ → (Fin n → ℝ) → ℝ := fun v y ↦
    fderiv ℝ g (ouVec t (Function.update x k v) y) (EuclideanSpace.single k (1 : ℝ))
  let F' : ℝ → (Fin n → ℝ) → ℝ := fun v y ↦
    ouA t * fderiv ℝ (fun z ↦ fderiv ℝ g z (EuclideanSpace.single k (1 : ℝ)))
      (ouVec t (Function.update x k v) y) (EuclideanSpace.single k (1 : ℝ))
  have hdf : Continuous (fun z ↦ fderiv ℝ g z) := hg.continuous_fderiv (by norm_num)
  have hdf2 : Continuous (fun z ↦ fderiv ℝ (fun w ↦ fderiv ℝ g w (EuclideanSpace.single k 1))
      z (EuclideanSpace.single k 1)) :=
    continuous_fderiv_apply_fderiv hg (EuclideanSpace.single k 1) (EuclideanSpace.single k 1)
  have hF_meas : ∀ v : ℝ, AEStronglyMeasurable (F v) (stdGaussianPi n) := fun v ↦
    ((hdf.comp (continuous_ouVec_right t (Function.update x k v))).clm_apply
      continuous_const).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' u) (stdGaussianPi n) :=
    (continuous_const.mul
      (hdf2.comp (continuous_ouVec_right t (Function.update x k u)))).aestronglyMeasurable
  have hF_int : Integrable (F u) (stdGaussianPi n) :=
    (integrable_const K).mono' (hF_meas u) (.of_forall fun y ↦ abs_fderiv_single_le hK _ k)
  have h_diff : ∀ y : Fin n → ℝ, ∀ v ∈ (univ : Set ℝ),
      HasDerivAt (fun r ↦ F r y) (F' v y) v := fun y v _ ↦ by
    have hupd : (fun r ↦ ouVec t (Function.update x k r) y) = fun r ↦
        ouVec t (Function.update x k 0) y + (ouA t * r) • EuclideanSpace.single k (1 : ℝ) :=
      funext fun r ↦ ouVec_update_left t x y k r
    have hvec : HasDerivAt (fun r ↦ ouVec t (Function.update x k r) y)
        (ouA t • EuclideanSpace.single k (1 : ℝ)) v := by
      rw [hupd]
      have hmul : HasDerivAt (fun r : ℝ ↦ ouA t * r) (ouA t * 1) v :=
        (hasDerivAt_id v).const_mul (ouA t)
      simpa using (hmul.smul_const (EuclideanSpace.single k (1 : ℝ))).const_add
        (ouVec t (Function.update x k 0) y)
    have hcomp := (differentiable_fderiv_apply hg (EuclideanSpace.single k (1 : ℝ))
      (ouVec t (Function.update x k v) y)).hasFDerivAt.comp_hasDerivAt v hvec
    refine hcomp.congr_deriv ?_
    change fderiv ℝ (fun z ↦ fderiv ℝ g z (EuclideanSpace.single k 1))
      (ouVec t (Function.update x k v) y) (ouA t • EuclideanSpace.single k 1) = F' v y
    rw [map_smul, smul_eq_mul]
  have h_bound : ∀ y : Fin n → ℝ, ∀ v ∈ (univ : Set ℝ), ‖F' v y‖ ≤ |ouA t| * B :=
    fun y v _ ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_fderiv_fderiv_single_le hg hB _ k) (abs_nonneg _)
  obtain ⟨_, hderiv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le univ_mem
    (Eventually.of_forall hF_meas) hF_int hF'_meas (.of_forall h_bound) (integrable_const _)
    (.of_forall h_diff)
  refine hderiv.congr_deriv ?_
  exact integral_const_mul _ _

private theorem hasDerivAt_ouU {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ContDiff ℝ 2 g) {M K B : ℝ} (hM : ∀ z, |g z| ≤ M)
    (hK : ∀ z, ‖fderiv ℝ g z‖ ≤ K) (hB : ∀ z, ‖iteratedFDeriv ℝ 2 g z‖ ≤ B)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (ouU g)
      (- ∑ k : Fin n, ouA t ^ 2 *
        ∫ x, Real.exp (ouP g t x) * ouP₁ g t k x ^ 2 ∂stdGaussianPi n) t := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  let F : ℝ → (Fin n → ℝ) → ℝ := fun s x ↦ Real.exp (ouP g s x)
  let F' : ℝ → (Fin n → ℝ) → ℝ := fun s x ↦
    Real.exp (ouP g s x) *
      ∑ k : Fin n, (-ouA s * x k * ouP₁ g s k x + ouA s ^ 2 * ouP₂ g s k x)
  let bound : (Fin n → ℝ) → ℝ := fun x ↦ Real.exp M * ∑ k : Fin n, (|x k| * K + B)
  have hbound_int : Integrable bound (stdGaussianPi n) :=
    Integrable.const_mul (integrable_fun_sum _ fun k _ ↦
      ((integrable_abs_coord_stdGaussianPi n k).mul_const K).add (integrable_const B)) _
  have hF_meas : ∀ s : ℝ, AEStronglyMeasurable (F s) (stdGaussianPi n) := fun s ↦
    ((continuous_ouP hg.continuous hM s).rexp).aestronglyMeasurable
  have hterm_cont : ∀ s : ℝ, ∀ k : Fin n, Continuous (fun x : Fin n → ℝ ↦
      Real.exp (ouP g s x) * (-ouA s * x k * ouP₁ g s k x + ouA s ^ 2 * ouP₂ g s k x)) :=
    fun s k ↦ (continuous_ouP hg.continuous hM s).rexp.mul
      (((continuous_const.mul (continuous_apply k)).mul (continuous_ouP₁ hg hK s k)).add
        (continuous_const.mul (continuous_ouP₂ hg hB s k)))
  have hF'_meas : AEStronglyMeasurable (F' t) (stdGaussianPi n) :=
    ((continuous_ouP hg.continuous hM t).rexp.mul (continuous_fun_sum _ fun k _ ↦
      ((continuous_const.mul (continuous_apply k)).mul (continuous_ouP₁ hg hK t k)).add
        (continuous_const.mul (continuous_ouP₂ hg hB t k)))).aestronglyMeasurable
  have hF_int : Integrable (F t) (stdGaussianPi n) :=
    (integrable_const (Real.exp M)).mono' (hF_meas t) (.of_forall fun x ↦ abs_exp_ouP_le hM t x)
  have hs_mem : Ioo (t / 2) (t + 1) ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
  have h_diff : ∀ x : Fin n → ℝ, ∀ s ∈ Ioo (t / 2) (t + 1),
      HasDerivAt (fun r ↦ F r x) (F' s x) s := fun x s hs ↦
    (hasDerivAt_ouP hg hM hK hB (by linarith [hs.1]) x).exp
  have hterm_bound : ∀ (x : Fin n → ℝ) (k : Fin n) {s : ℝ}, 0 < s →
      ‖Real.exp (ouP g s x) * (-ouA s * x k * ouP₁ g s k x + ouA s ^ 2 * ouP₂ g s k x)‖ ≤
      Real.exp M * (|x k| * K + B) := fun x k {s} hs ↦ by
    have ha_nn : 0 ≤ ouA s := (ouA_pos s).le
    have ha_le : ouA s ≤ 1 := ouA_le_one hs.le
    have ha2_le : ouA s ^ 2 ≤ 1 := by nlinarith
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul (abs_exp_ouP_le hM s x) ?_ (abs_nonneg _) (Real.exp_pos _).le
    calc |-ouA s * x k * ouP₁ g s k x + ouA s ^ 2 * ouP₂ g s k x|
        ≤ |-ouA s * x k * ouP₁ g s k x| + |ouA s ^ 2 * ouP₂ g s k x| := abs_add_le _ _
      _ = ouA s * |x k| * |ouP₁ g s k x| + ouA s ^ 2 * |ouP₂ g s k x| := by
          rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg ha_nn,
            abs_mul, abs_of_nonneg (sq_nonneg (ouA s))]
      _ ≤ 1 * |x k| * K + 1 * B := by
          gcongr
          · exact abs_ouP₁_le hK s k x
          · exact abs_ouP₂_le hg hB s k x
      _ = |x k| * K + B := by ring
  have h_bound : ∀ x : Fin n → ℝ, ∀ s ∈ Ioo (t / 2) (t + 1), ‖F' s x‖ ≤ bound x := fun x s hs ↦ by
    have hs_pos : 0 < s := by linarith [hs.1]
    have ha_nn : 0 ≤ ouA s := (ouA_pos s).le
    have ha_le : ouA s ≤ 1 := ouA_le_one hs_pos.le
    have ha2_le : ouA s ^ 2 ≤ 1 := by nlinarith
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul (abs_exp_ouP_le hM s x) ?_ (abs_nonneg _) (Real.exp_pos _).le
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    calc |-ouA s * x k * ouP₁ g s k x + ouA s ^ 2 * ouP₂ g s k x|
        ≤ |-ouA s * x k * ouP₁ g s k x| + |ouA s ^ 2 * ouP₂ g s k x| := abs_add_le _ _
      _ = ouA s * |x k| * |ouP₁ g s k x| + ouA s ^ 2 * |ouP₂ g s k x| := by
          rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg ha_nn,
            abs_mul, abs_of_nonneg (sq_nonneg (ouA s))]
      _ ≤ 1 * |x k| * K + 1 * B := by
          gcongr
          · exact abs_ouP₁_le hK s k x
          · exact abs_ouP₂_le hg hB s k x
      _ = |x k| * K + B := by ring
  obtain ⟨_, hderiv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_mem
    (Eventually.of_forall hF_meas) hF_int hF'_meas (.of_forall h_bound) hbound_int
    (.of_forall h_diff)
  refine hderiv.congr_deriv ?_
  have hint_k : ∀ k : Fin n, Integrable
      (fun x : Fin n → ℝ ↦
        Real.exp (ouP g t x) * (-ouA t * x k * ouP₁ g t k x + ouA t ^ 2 * ouP₂ g t k x))
      (stdGaussianPi n) := fun k ↦
    ((((integrable_abs_coord_stdGaussianPi n k).mul_const K).add
      (integrable_const B)).const_mul (Real.exp M)).mono'
      (hterm_cont t k).aestronglyMeasurable (.of_forall fun x ↦ hterm_bound x k ht)
  have hF'_eq : F' t = fun x ↦ ∑ k : Fin n,
      Real.exp (ouP g t x) * (-ouA t * x k * ouP₁ g t k x + ouA t ^ 2 * ouP₂ g t k x) := by
    ext x; simp [F', Finset.mul_sum]
  rw [hF'_eq, integral_fun_sum _ fun k _ ↦ hint_k k, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hint_a : Integrable (fun x : Fin n → ℝ ↦ x k * (Real.exp (ouP g t x) * ouP₁ g t k x))
      (stdGaussianPi n) := by
    refine ((integrable_abs_coord_stdGaussianPi n k).mul_const (Real.exp M * K)).mono'
      ((continuous_apply k).mul ((continuous_ouP hg.continuous hM t).rexp.mul
        (continuous_ouP₁ hg hK t k))).aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (abs_exp_ouP_le hM t x) (abs_ouP₁_le hK t k x)
      (abs_nonneg _) (Real.exp_pos _).le) (abs_nonneg _)
  have hint_b : Integrable (fun x : Fin n → ℝ ↦ Real.exp (ouP g t x) * ouP₂ g t k x)
      (stdGaussianPi n) := by
    refine (integrable_const (Real.exp M * B)).mono' ((continuous_ouP hg.continuous hM t).rexp.mul
      (continuous_ouP₂ hg hB t k)).aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (abs_exp_ouP_le hM t x) (abs_ouP₂_le hg hB t k x)
      (abs_nonneg _) (Real.exp_pos _).le
  have hint_c : Integrable (fun x : Fin n → ℝ ↦ Real.exp (ouP g t x) * ouP₁ g t k x ^ 2)
      (stdGaussianPi n) := by
    refine (integrable_const (Real.exp M * K ^ 2)).mono'
      ((continuous_ouP hg.continuous hM t).rexp.mul
        ((continuous_ouP₁ hg hK t k).pow 2)).aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    exact mul_le_mul (abs_exp_ouP_le hM t x)
      (pow_le_pow_left₀ (abs_nonneg _) (abs_ouP₁_le hK t k x) 2)
      (sq_nonneg _) (Real.exp_pos _).le
  have hsplit : (∫ x, Real.exp (ouP g t x) *
      (-ouA t * x k * ouP₁ g t k x + ouA t ^ 2 * ouP₂ g t k x) ∂stdGaussianPi n) =
      (-ouA t) * ∫ x, x k * (Real.exp (ouP g t x) * ouP₁ g t k x) ∂stdGaussianPi n +
        ouA t ^ 2 * ∫ x, Real.exp (ouP g t x) * ouP₂ g t k x ∂stdGaussianPi n := by
    have hfun : (fun x : Fin n → ℝ ↦ Real.exp (ouP g t x) *
        (-ouA t * x k * ouP₁ g t k x + ouA t ^ 2 * ouP₂ g t k x)) =
        fun x ↦ (-ouA t) * (x k * (Real.exp (ouP g t x) * ouP₁ g t k x)) +
          ouA t ^ 2 * (Real.exp (ouP g t x) * ouP₂ g t k x) := by
      ext x; ring
    rw [hfun, integral_add (hint_a.const_mul _) (hint_b.const_mul _),
      integral_const_mul, integral_const_mul]
  have hibp_x : ∫ x, x k * (Real.exp (ouP g t x) * ouP₁ g t k x) ∂stdGaussianPi n =
      ouA t * (∫ x, Real.exp (ouP g t x) * ouP₁ g t k x ^ 2 ∂stdGaussianPi n +
        ∫ x, Real.exp (ouP g t x) * ouP₂ g t k x ∂stdGaussianPi n) := by
    let H : (Fin n → ℝ) → ℝ := fun x ↦ x k * (Real.exp (ouP g t x) * ouP₁ g t k x)
    let D : (Fin n → ℝ) → ℝ := fun x ↦
      Real.exp (ouP g t x) * ouP₁ g t k x ^ 2 + Real.exp (ouP g t x) * ouP₂ g t k x
    rw [stdGaussianPi_def n, ← TauCeti.integral_integral_update_pi
      (fun _ : Fin n ↦ gaussianReal 0 1) k (by rwa [← stdGaussianPi_def n])]
    have hinner : ∀ x : Fin n → ℝ,
        (∫ u, H (Function.update x k u) ∂gaussianReal 0 1) =
          ouA t * ∫ u, D (Function.update x k u) ∂gaussianReal 0 1 := fun x ↦ by
      let ψ : ℝ → ℝ := fun u ↦
        Real.exp (ouP g t (Function.update x k u)) * ouP₁ g t k (Function.update x k u)
      have hψ_deriv : ∀ u : ℝ, HasDerivAt ψ (ouA t * D (Function.update x k u)) u := fun u ↦ by
        have h1 := (hasDerivAt_ouP_update hg hM hK t x k u).exp
        have h2 := hasDerivAt_ouP₁_update hg hK hB t x k u
        refine (h1.mul h2).congr_deriv ?_
        dsimp only [D]; ring
      have hψ_diff : Differentiable ℝ ψ := fun u ↦ (hψ_deriv u).differentiableAt
      have hψ_xint : Integrable (fun u ↦ u * ψ u) (gaussianReal 0 1) := by
        refine ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul
          (Real.exp M * K)).mono' (continuous_id.mul hψ_diff.continuous).aestronglyMeasurable
          (.of_forall fun u ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, mul_comm (Real.exp M * K) |u|]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg u)
        dsimp only [ψ]
        rw [abs_mul]
        exact mul_le_mul (abs_exp_ouP_le hM t _) (abs_ouP₁_le hK t k _)
          (abs_nonneg _) (Real.exp_pos _).le
      have hψ_dint : Integrable (deriv ψ) (gaussianReal 0 1) := by
        have hder_eq : deriv ψ = fun u ↦ ouA t * D (Function.update x k u) :=
          funext fun u ↦ (hψ_deriv u).deriv
        rw [hder_eq]
        refine (integrable_const (|ouA t| * (Real.exp M * K ^ 2 + Real.exp M * B))).mono'
          ?_ (.of_forall fun u ↦ ?_)
        · have hupd : Continuous (fun u : ℝ ↦ Function.update x k u) := by
            rw [continuous_pi_iff]
            intro j
            by_cases hj : j = k
            · subst hj; simp only [Function.update_self]; exact continuous_id
            · simp [Function.update_of_ne hj, continuous_const]
          have hDcont : Continuous D :=
            ((continuous_ouP hg.continuous hM t).rexp.mul
              ((continuous_ouP₁ hg hK t k).pow 2)).add
              ((continuous_ouP hg.continuous hM t).rexp.mul (continuous_ouP₂ hg hB t k))
          exact (continuous_const.mul (hDcont.comp hupd)).aestronglyMeasurable
        · rw [Real.norm_eq_abs, abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          dsimp only [D]
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul, abs_pow]
            exact mul_le_mul (abs_exp_ouP_le hM t _)
              (pow_le_pow_left₀ (abs_nonneg _) (abs_ouP₁_le hK t k _) 2)
              (sq_nonneg _) (Real.exp_pos _).le
          · rw [abs_mul]
            exact mul_le_mul (abs_exp_ouP_le hM t _) (abs_ouP₂_le hg hB t k _)
              (abs_nonneg _) (Real.exp_pos _).le
      have hstein := TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal ψ
        hψ_diff hψ_xint hψ_dint
      have hH_eq : (fun u ↦ H (Function.update x k u)) = fun u ↦ u * ψ u := by
        ext u; simp [H, ψ, Function.update_self]
      have hder_eq : deriv ψ = fun u ↦ ouA t * D (Function.update x k u) :=
        funext fun u ↦ (hψ_deriv u).deriv
      rw [hH_eq, hstein, hder_eq, integral_const_mul]
    dsimp only [H] at hinner
    simp_rw [hinner]
    have hint_cb : Integrable D (stdGaussianPi n) := hint_c.add hint_b
    rw [stdGaussianPi_def n] at hint_cb
    rw [integral_const_mul, TauCeti.integral_integral_update_pi
      (fun _ : Fin n ↦ gaussianReal 0 1) k hint_cb, ← stdGaussianPi_def n]
    dsimp only [D]
    rw [integral_add hint_c hint_b]
  rw [hsplit, hibp_x]
  ring

private theorem sum_ouP₁_sq_le {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ContDiff ℝ 2 g) {K : ℝ} (hK : ∀ z, ‖fderiv ℝ g z‖ ≤ K)
    (t : ℝ) (x : Fin n → ℝ) :
    ∑ k : Fin n, ouP₁ g t k x ^ 2 ≤ K ^ 2 := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  let v : EuclideanSpace ℝ (Fin n) :=
    ∑ k : Fin n, ouP₁ g t k x • EuclideanSpace.single k (1 : ℝ)
  have hv_coord : ∀ j : Fin n, v.ofLp j = ouP₁ g t j x := fun j ↦ by
    dsimp only [v]
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    refine (Finset.sum_eq_single j (fun k _ hk ↦ ?_)
      (fun hj ↦ (hj (Finset.mem_univ j)).elim)).trans ?_
    · simp [EuclideanSpace.single, hk.symm]
    · simp [EuclideanSpace.single]
  have hv_sq : ‖v‖ ^ 2 = ∑ k : Fin n, ouP₁ g t k x ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hv_coord j, Real.norm_eq_abs, sq_abs]
  have hdf : Continuous (fun z ↦ fderiv ℝ g z) := hg.continuous_fderiv (by norm_num)
  have hint_k : ∀ k : Fin n, Integrable
      (fun y : Fin n → ℝ ↦
        ouP₁ g t k x * fderiv ℝ g (ouVec t x y) (EuclideanSpace.single k (1 : ℝ)))
      (stdGaussianPi n) := fun k ↦ by
    refine (integrable_const (|ouP₁ g t k x| * K)).mono'
      (continuous_const.mul ((hdf.comp (continuous_ouVec_right t x)).clm_apply
        continuous_const)).aestronglyMeasurable (.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_fderiv_single_le hK _ k) (abs_nonneg _)
  have hlin : ∑ k : Fin n, ouP₁ g t k x ^ 2 =
      ∫ y, fderiv ℝ g (ouVec t x y) v ∂stdGaussianPi n := by
    have hterm : ∀ k : Fin n, ouP₁ g t k x ^ 2 =
        ∫ y, ouP₁ g t k x * fderiv ℝ g (ouVec t x y) (EuclideanSpace.single k (1 : ℝ))
          ∂stdGaussianPi n := fun k ↦ by
      rw [integral_const_mul, sq]; rfl
    rw [Finset.sum_congr rfl fun k _ ↦ hterm k, ← integral_fun_sum _ fun k _ ↦ hint_k k]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only [v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, smul_eq_mul]
  have hbound : ∫ y, fderiv ℝ g (ouVec t x y) v ∂stdGaussianPi n ≤ K * ‖v‖ := by
    calc ∫ y, fderiv ℝ g (ouVec t x y) v ∂stdGaussianPi n
        ≤ ‖∫ y, fderiv ℝ g (ouVec t x y) v ∂stdGaussianPi n‖ := le_abs_self _
      _ ≤ ∫ _y, K * ‖v‖ ∂stdGaussianPi n := by
          refine norm_integral_le_of_norm_le (integrable_const _) (.of_forall fun y ↦ ?_)
          exact ((fderiv ℝ g (ouVec t x y)).le_opNorm v).trans
            (mul_le_mul_of_nonneg_right (hK _) (norm_nonneg v))
      _ = K * ‖v‖ := by simp
  have hv_le : ‖v‖ ^ 2 ≤ K * ‖v‖ := by rw [hv_sq, hlin]; exact hbound
  rw [← hv_sq]
  nlinarith [norm_nonneg v]

private theorem ouU_zero_le_exp {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ContDiff ℝ 2 g) {M K B : ℝ} (hM : ∀ z, |g z| ≤ M)
    (hK : ∀ z, ‖fderiv ℝ g z‖ ≤ K) (hB : ∀ z, ‖iteratedFDeriv ℝ 2 g z‖ ≤ B)
    (hmean : ∫ x : Fin n → ℝ, g (WithLp.toLp 2 x) ∂stdGaussianPi n = 0) :
    ∫ x : Fin n → ℝ, Real.exp (g (WithLp.toLp 2 x)) ∂stdGaussianPi n ≤ Real.exp (K ^ 2 / 2) := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  have hU_pos : ∀ t : ℝ, 0 < ouU g t := fun t ↦ by
    have hlow : Real.exp (-M) ≤ ouU g t := by
      have hconst : Real.exp (-M) = ∫ _x, Real.exp (-M) ∂stdGaussianPi n := by simp
      rw [hconst]
      refine integral_mono (integrable_const _) ?_ fun x ↦ ?_
      · exact (integrable_const (Real.exp M)).mono'
          ((continuous_ouP hg.continuous hM t).rexp).aestronglyMeasurable
          (.of_forall fun x ↦ abs_exp_ouP_le hM t x)
      · exact Real.exp_le_exp.mpr (neg_le_of_abs_le (abs_ouP_le hM t x))
    exact lt_of_lt_of_le (Real.exp_pos (-M)) hlow
  let Φ : ℝ → ℝ := fun t ↦ Real.log (ouU g t) - Real.exp (-2 * t) * K ^ 2 / 2
  have hΦ_cont : Continuous Φ :=
    ((continuous_ouU hg.continuous hM).log fun t ↦ (hU_pos t).ne').sub
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        continuous_const).div_const 2)
  have hΦ_deriv : ∀ t ∈ interior (Ici (0 : ℝ)), HasDerivAt Φ
      ((- ∑ k : Fin n, ouA t ^ 2 *
          ∫ x, Real.exp (ouP g t x) * ouP₁ g t k x ^ 2 ∂stdGaussianPi n) / ouU g t +
        Real.exp (-2 * t) * K ^ 2) t := fun t ht ↦ by
    rw [interior_Ici] at ht
    have hlog := (hasDerivAt_ouU hg hM hK hB ht).log (hU_pos t).ne'
    have hexp2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s) * K ^ 2 / 2)
        (-Real.exp (-2 * t) * K ^ 2) t := by
      have h2 : HasDerivAt (fun s : ℝ ↦ -2 * s) (-2) t := by
        simpa using (hasDerivAt_id t).const_mul (-2 : ℝ)
      refine ((h2.exp.mul_const (K ^ 2)).div_const 2).congr_deriv ?_
      ring
    simpa [Φ, sub_neg_eq_add] using hlog.fun_sub hexp2
  have hΦ_mono : MonotoneOn Φ (Ici (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hΦ_cont.continuousOn
      (fun t ht ↦ (hΦ_deriv t ht).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [(hΦ_deriv t ht).deriv]
    have hsum_le : ∑ k : Fin n, ouA t ^ 2 *
        ∫ x, Real.exp (ouP g t x) * ouP₁ g t k x ^ 2 ∂stdGaussianPi n ≤
        Real.exp (-2 * t) * K ^ 2 * ouU g t := by
      have hint_k : ∀ k : Fin n, Integrable
          (fun x : Fin n → ℝ ↦ Real.exp (ouP g t x) * ouP₁ g t k x ^ 2)
          (stdGaussianPi n) := fun k ↦ by
        refine (integrable_const (Real.exp M * K ^ 2)).mono'
          ((continuous_ouP hg.continuous hM t).rexp.mul
            ((continuous_ouP₁ hg hK t k).pow 2)).aestronglyMeasurable (.of_forall fun x ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_pow]
        exact mul_le_mul (abs_exp_ouP_le hM t x)
          (pow_le_pow_left₀ (abs_nonneg _) (abs_ouP₁_le hK t k x) 2)
          (sq_nonneg _) (Real.exp_pos _).le
      have hint_sum : Integrable
          (fun x : Fin n → ℝ ↦ Real.exp (ouP g t x) * ∑ k : Fin n, ouP₁ g t k x ^ 2)
          (stdGaussianPi n) := by
        have heq : (fun x : Fin n → ℝ ↦
            Real.exp (ouP g t x) * ∑ k : Fin n, ouP₁ g t k x ^ 2) =
            fun x ↦ ∑ k : Fin n, Real.exp (ouP g t x) * ouP₁ g t k x ^ 2 := by
          ext x; simp [Finset.mul_sum]
        rw [heq]
        exact integrable_fun_sum _ fun k _ ↦ hint_k k
      have hint_rhs : Integrable (fun x : Fin n → ℝ ↦ Real.exp (ouP g t x) * K ^ 2)
          (stdGaussianPi n) := by
        refine (integrable_const (Real.exp M * K ^ 2)).mono'
          ((continuous_ouP hg.continuous hM t).rexp.mul continuous_const).aestronglyMeasurable
          (.of_forall fun x ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hK0]
        exact mul_le_mul_of_nonneg_right (abs_exp_ouP_le hM t x) (sq_nonneg K)
      have hrew : ∑ k : Fin n, ouA t ^ 2 *
          ∫ x, Real.exp (ouP g t x) * ouP₁ g t k x ^ 2 ∂stdGaussianPi n =
          ouA t ^ 2 * ∫ x, Real.exp (ouP g t x) * ∑ k : Fin n, ouP₁ g t k x ^ 2
            ∂stdGaussianPi n := by
        rw [← Finset.mul_sum]
        congr 1
        rw [← integral_fun_sum _ fun k _ ↦ hint_k k]
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        simp [Finset.mul_sum]
      have ha2 : ouA t ^ 2 = Real.exp (-2 * t) := by rw [ouA, ← Real.exp_nat_mul]; ring_nf
      rw [hrew, ha2]
      have hmono : ∫ x, Real.exp (ouP g t x) * ∑ k : Fin n, ouP₁ g t k x ^ 2 ∂stdGaussianPi n ≤
          K ^ 2 * ouU g t := by
        refine (integral_mono hint_sum hint_rhs fun x ↦
          mul_le_mul_of_nonneg_left (sum_ouP₁_sq_le hg hK t x) (Real.exp_pos _).le).trans_eq ?_
        rw [integral_mul_const]
        exact mul_comm _ (K ^ 2)
      calc Real.exp (-2 * t) *
            ∫ x, Real.exp (ouP g t x) * ∑ k : Fin n, ouP₁ g t k x ^ 2 ∂stdGaussianPi n
          ≤ Real.exp (-2 * t) * (K ^ 2 * ouU g t) :=
            mul_le_mul_of_nonneg_left hmono (Real.exp_pos _).le
        _ = Real.exp (-2 * t) * K ^ 2 * ouU g t := by ring
    have hdiv : -(Real.exp (-2 * t) * K ^ 2) ≤
        (-∑ k : Fin n, ouA t ^ 2 *
          ∫ x, Real.exp (ouP g t x) * ouP₁ g t k x ^ 2 ∂stdGaussianPi n) / ouU g t := by
      rw [le_div_iff₀ (hU_pos t)]
      linarith
    linarith
  have hΦ_le : ∀ N : ℕ, Φ 0 ≤ Φ (N : ℝ) := fun N ↦
    hΦ_mono (le_refl (0 : ℝ)) (Nat.cast_nonneg N) (Nat.cast_nonneg N)
  have hP_lim : ∀ x : Fin n → ℝ, Tendsto (fun N : ℕ ↦ ouP g (N : ℝ) x) atTop (𝓝 0) := fun x ↦ by
    rw [← hmean]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ M) (fun N ↦ ?_)
      (integrable_const M) (fun N ↦ .of_forall fun y ↦ hM _) (.of_forall fun y ↦ ?_)
    · exact (hg.continuous.comp (continuous_ouVec_right (N : ℝ) x)).aestronglyMeasurable
    · have hvec_lim : Tendsto (fun N : ℕ ↦ ouVec (N : ℝ) x y) atTop
          (𝓝 (WithLp.toLp 2 y)) := by
        have haN : Tendsto (fun N : ℕ ↦ ouA (N : ℝ)) atTop (𝓝 0) :=
          tendsto_ouA.comp tendsto_natCast_atTop_atTop
        have hbN : Tendsto (fun N : ℕ ↦ ouB (N : ℝ)) atTop (𝓝 1) :=
          tendsto_ouB.comp tendsto_natCast_atTop_atTop
        have hcomb := (haN.smul_const (WithLp.toLp 2 x)).add (hbN.smul_const (WithLp.toLp 2 y))
        simpa [ouVec_eq_add_smul] using hcomb
      exact hg.continuous.continuousAt.tendsto.comp hvec_lim
  have hU_lim : Tendsto (fun N : ℕ ↦ ouU g (N : ℝ)) atTop (𝓝 1) := by
    have h1 : (1 : ℝ) = ∫ _x : Fin n → ℝ, (1 : ℝ) ∂stdGaussianPi n := by simp
    rw [h1]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ Real.exp M) (fun N ↦ ?_)
      (integrable_const (Real.exp M)) (fun N ↦ .of_forall fun x ↦ abs_exp_ouP_le hM (N : ℝ) x)
      (.of_forall fun x ↦ ?_)
    · exact ((continuous_ouP hg.continuous hM (N : ℝ)).rexp).aestronglyMeasurable
    · simpa only [Function.comp_def, Real.exp_zero] using
        Real.continuous_exp.continuousAt.tendsto.comp (hP_lim x)
  have hΦ_lim : Tendsto (fun N : ℕ ↦ Φ (N : ℝ)) atTop (𝓝 0) := by
    have hlog_lim : Tendsto (fun N : ℕ ↦ Real.log (ouU g (N : ℝ))) atTop (𝓝 (Real.log 1)) :=
      (Real.continuousAt_log one_ne_zero).tendsto.comp hU_lim
    have hexp_lim : Tendsto (fun N : ℕ ↦ Real.exp (-2 * (N : ℝ)) * K ^ 2 / 2) atTop (𝓝 0) := by
      have hexp : Tendsto (fun N : ℕ ↦ Real.exp (-2 * (N : ℝ))) atTop (𝓝 0) := by
        simpa only [Function.comp_def, neg_mul] using
          Real.tendsto_exp_neg_atTop_nhds_zero.comp
            (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
      simpa using ((hexp.mul_const (K ^ 2)).div_const 2)
    simpa [Φ, Real.log_one] using hlog_lim.sub hexp_lim
  have hΦ0_le : Φ 0 ≤ 0 := ge_of_tendsto hΦ_lim (.of_forall hΦ_le)
  have hlog_le : Real.log (ouU g 0) ≤ K ^ 2 / 2 := by
    dsimp only [Φ] at hΦ0_le
    norm_num at hΦ0_le
    linarith
  have hU0_le : ouU g 0 ≤ Real.exp (K ^ 2 / 2) := by
    rw [← Real.exp_log (hU_pos 0)]
    exact Real.exp_le_exp.mpr hlog_le
  have hU0_eq : ouU g 0 = ∫ x : Fin n → ℝ, Real.exp (g (WithLp.toLp 2 x)) ∂stdGaussianPi n := by
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    have hP0 : ouP g 0 x = g (WithLp.toLp 2 x) := by
      have hvec0 : ∀ y : Fin n → ℝ, ouVec 0 x y = WithLp.toLp 2 x := fun y ↦ by
        simp [ouVec_eq_add_smul, ouA_zero, ouB_zero]
      simp [ouP, hvec0]
    dsimp only
    rw [hP0]
  rwa [← hU0_eq]

/-! ### Smooth bounded approximation and truncation limit -/

private noncomputable def bumpConv {n : ℕ}
    (ρ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : EuclideanSpace ℝ (Fin n) → ℝ :=
  ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u

private theorem contDiff_bumpConv {n : ℕ}
    (ρ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)))
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : LocallyIntegrable u volume) :
    ContDiff ℝ 2 (bumpConv ρ u) :=
  (ρ.hasCompactSupport_normed (μ := volume)).contDiff_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ) (ρ.contDiff_normed (n := (2 : ℕ∞))) hu

private theorem iteratedFDeriv_sub_const_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {h₀ : E → ℝ} (hh : ContDiff ℝ 2 h₀) (c₀ : ℝ) :
    iteratedFDeriv ℝ 2 (fun z ↦ h₀ z - c₀) = iteratedFDeriv ℝ 2 h₀ := by
  have hsub : iteratedFDeriv ℝ 2 (h₀ - fun _ ↦ c₀) =
      iteratedFDeriv ℝ 2 h₀ - iteratedFDeriv ℝ 2 (fun _ ↦ c₀) :=
    iteratedFDeriv_sub (hh.of_le (by norm_num)) contDiff_const
  have hc0 : iteratedFDeriv ℝ 2 (fun _ : E ↦ c₀) = 0 :=
    iteratedFDeriv_const_of_ne (by norm_num) c₀
  have hfun : (fun z : E ↦ h₀ z - c₀) = h₀ - fun _ ↦ c₀ := rfl
  rw [hfun, hsub, hc0, sub_zero]

private theorem norm_iteratedFDeriv_bumpConv_le {n : ℕ}
    (ρ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)))
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : LocallyIntegrable u volume)
    {R : ℝ} (hu_bound : ∀ z, |u z| ≤ R) (z : EuclideanSpace ℝ (Fin n)) :
    ‖iteratedFDeriv ℝ 2 (bumpConv ρ u) z‖ ≤
      R * ∫ y, ‖iteratedFDeriv ℝ 2 (ρ.normed volume) y‖ ∂volume := by
  dsimp only [bumpConv]
  exact (ρ.hasCompactSupport_normed (μ := volume)).norm_iteratedFDeriv_convolution_left_le
    (n := 2) (N := (2 : ℕ∞)) (ρ.contDiff_normed (n := (2 : ℕ∞))) le_rfl hu
    (fun y ↦ (Real.norm_eq_abs _).trans_le (hu_bound y)) z

private theorem bumpConv_mgf_le {n : ℕ} {K : ℝ≥0}
    (ρ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)))
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_lip : LipschitzWith K u)
    {R : ℝ} (hu_bound : ∀ z, |u z| ≤ R) :
    ∫ x : Fin n → ℝ,
      Real.exp (bumpConv ρ u (WithLp.toLp 2 x) -
        ∫ y : Fin n → ℝ, bumpConv ρ u (WithLp.toLp 2 y) ∂stdGaussianPi n)
      ∂stdGaussianPi n ≤ Real.exp ((K : ℝ) ^ 2 / 2) := by
  let h : EuclideanSpace ℝ (Fin n) → ℝ := bumpConv ρ u
  let c : ℝ := ∫ y : Fin n → ℝ, h (WithLp.toLp 2 y) ∂stdGaussianPi n
  have hh_cd : ContDiff ℝ 2 h := contDiff_bumpConv ρ hu_lip.continuous.locallyIntegrable
  have hh_bound : ∀ z, |h z| ≤ R := fun z ↦ by
    rw [← Real.norm_eq_abs]
    exact ρ.norm_normed_convolution_le (μ := volume) hu_bound z
  have hh_lip : LipschitzWith K h := hu_lip.normed_convolution ρ (μ := volume)
  have hc_bound : |c| ≤ R := by
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_of_norm_le (integrable_const R)
      (.of_forall fun y ↦ hh_bound (WithLp.toLp 2 y))).trans (by simp)
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ h z - c
  have hg_cd : ContDiff ℝ 2 g := hh_cd.sub contDiff_const
  have hg_bound : ∀ z, |g z| ≤ 2 * R := fun z ↦ by
    dsimp only [g]
    calc |h z - c| ≤ |h z| + |c| := abs_sub _ _
      _ ≤ R + R := add_le_add (hh_bound z) hc_bound
      _ = 2 * R := by ring
  have hg_K : ∀ z, ‖fderiv ℝ g z‖ ≤ (K : ℝ) := fun z ↦ by
    rw [show fderiv ℝ g z = fderiv ℝ h z from fderiv_sub_const c]
    exact norm_fderiv_le_of_lipschitzWith hh_lip (hh_cd.differentiable (by norm_num)) z
  let B : ℝ := R * ∫ y, ‖iteratedFDeriv ℝ 2 (ρ.normed volume) y‖ ∂volume
  have hg_B : ∀ z, ‖iteratedFDeriv ℝ 2 g z‖ ≤ B := fun z ↦ by
    rw [show iteratedFDeriv ℝ 2 g = iteratedFDeriv ℝ 2 h from iteratedFDeriv_sub_const_eq hh_cd c]
    exact norm_iteratedFDeriv_bumpConv_le ρ hu_lip.continuous.locallyIntegrable hu_bound z
  have hg_mean : ∫ x : Fin n → ℝ, g (WithLp.toLp 2 x) ∂stdGaussianPi n = 0 := by
    have hint_h : Integrable (fun x : Fin n → ℝ ↦ h (WithLp.toLp 2 x)) (stdGaussianPi n) :=
      (integrable_const R).mono'
        ((hh_cd.continuous.comp (PiLp.continuous_toLp 2 _)).aestronglyMeasurable)
        (.of_forall fun x ↦ hh_bound _)
    dsimp only [g]
    rw [integral_sub hint_h (integrable_const c)]
    simp [c]
  exact ouU_zero_le_exp hg_cd hg_bound hg_K hg_B hg_mean

private theorem truncated_mgf_le {n : ℕ} {K : ℝ≥0} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : LipschitzWith K f) {R : ℝ} (hR : 0 < R) :
    ∫ x : Fin n → ℝ,
      Real.exp (clampReal R (f (WithLp.toLp 2 x)) -
        ∫ y : Fin n → ℝ, clampReal R (f (WithLp.toLp 2 y)) ∂stdGaussianPi n)
      ∂stdGaussianPi n ≤ Real.exp ((K : ℝ) ^ 2 / 2) := by
  let fR : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ clampReal R (f z)
  have hfR_bound : ∀ z, |fR z| ≤ R := fun z ↦ abs_clampReal_le hR.le (f z)
  have hfR_lip : LipschitzWith K fR := LipschitzWith.of_dist_le_mul fun x y ↦ by
    calc dist (fR x) (fR y) = |clampReal R (f x) - clampReal R (f y)| := Real.dist_eq _ _
      _ ≤ |f x - f y| := abs_clampReal_sub_le R (f x) (f y)
      _ = dist (f x) (f y) := (Real.dist_eq _ _).symm
      _ ≤ (K : ℝ) * dist x y := hf.dist_le_mul x y
  let ρ : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) := fun k ↦
    ContDiffBump.shrinking (one_pos : (0 : ℝ) < 1) k
  let h : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun k ↦ bumpConv (ρ k) fR
  let c : ℕ → ℝ := fun k ↦ ∫ y : Fin n → ℝ, h k (WithLp.toLp 2 y) ∂stdGaussianPi n
  have hh_cd : ∀ k, ContDiff ℝ 2 (h k) := fun k ↦
    contDiff_bumpConv (ρ k) hfR_lip.continuous.locallyIntegrable
  have hh_bound : ∀ k z, |h k z| ≤ R := fun k z ↦ by
    rw [← Real.norm_eq_abs]
    exact (ρ k).norm_normed_convolution_le (μ := volume) hfR_bound z
  have hh_dist : ∀ k z, |h k z - fR z| ≤ (K : ℝ) * (ρ k).rOut := fun k z ↦ by
    rw [← Real.dist_eq]
    refine (ρ k).dist_normed_convolution_le hfR_lip.continuous.aestronglyMeasurable
      fun y hy ↦ ?_
    exact (hfR_lip.dist_le_mul y z).trans
      (mul_le_mul_of_nonneg_left (Metric.mem_ball.mp hy).le K.coe_nonneg)
  have hc_bound : ∀ k, |c k| ≤ R := fun k ↦ by
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_of_norm_le (integrable_const R)
      (.of_forall fun y ↦ hh_bound k (WithLp.toLp 2 y))).trans (by simp)
  have hstep : ∀ k : ℕ,
      ∫ x : Fin n → ℝ, Real.exp (h k (WithLp.toLp 2 x) - c k) ∂stdGaussianPi n ≤
        Real.exp ((K : ℝ) ^ 2 / 2) := fun k ↦ bumpConv_mgf_le (ρ k) hfR_lip hfR_bound
  have hrOut_lim : Tendsto (fun k : ℕ ↦ (K : ℝ) * (ρ k).rOut) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := (K : ℝ))).mul
        (ContDiffBump.tendsto_rOut_shrinking (c := (0 : EuclideanSpace ℝ (Fin n))) one_pos)
  let mR : ℝ := ∫ y : Fin n → ℝ, fR (WithLp.toLp 2 y) ∂stdGaussianPi n
  have hmR_lim : Tendsto c atTop (𝓝 mR) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun k ↦ norm_nonneg _)
      (fun k ↦ ?_) hrOut_lim)
    have hint_h : Integrable (fun y : Fin n → ℝ ↦ h k (WithLp.toLp 2 y)) (stdGaussianPi n) :=
      (integrable_const R).mono'
        (((hh_cd k).continuous.comp (PiLp.continuous_toLp 2 _)).aestronglyMeasurable)
        (.of_forall fun y ↦ hh_bound k _)
    have hint_fR : Integrable (fun y : Fin n → ℝ ↦ fR (WithLp.toLp 2 y)) (stdGaussianPi n) :=
      (integrable_const R).mono'
        ((hfR_lip.continuous.comp (PiLp.continuous_toLp 2 _)).aestronglyMeasurable)
        (.of_forall fun y ↦ hfR_bound _)
    dsimp only [c, mR]
    rw [← integral_sub hint_h hint_fR]
    calc ‖∫ y : Fin n → ℝ, h k (WithLp.toLp 2 y) - fR (WithLp.toLp 2 y) ∂stdGaussianPi n‖
        ≤ ∫ _y : Fin n → ℝ, (K : ℝ) * (ρ k).rOut ∂stdGaussianPi n :=
          norm_integral_le_of_norm_le (integrable_const _)
            (.of_forall fun y ↦ hh_dist k (WithLp.toLp 2 y))
      _ = (K : ℝ) * (ρ k).rOut := by simp
  have hint_lim : Tendsto
      (fun k : ℕ ↦ ∫ x : Fin n → ℝ, Real.exp (h k (WithLp.toLp 2 x) - c k) ∂stdGaussianPi n)
      atTop (𝓝 (∫ x : Fin n → ℝ, Real.exp (fR (WithLp.toLp 2 x) - mR) ∂stdGaussianPi n)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ Real.exp (2 * R)) (fun k ↦ ?_)
      (integrable_const (Real.exp (2 * R))) (fun k ↦ .of_forall fun x ↦ ?_) (.of_forall fun x ↦ ?_)
    · exact ((((hh_cd k).continuous.comp (PiLp.continuous_toLp 2 _)).sub
        continuous_const).rexp).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      refine Real.exp_le_exp.mpr ?_
      have h1 := le_abs_self (h k (WithLp.toLp 2 x) - c k)
      have h2 := (abs_sub (h k (WithLp.toLp 2 x)) (c k)).trans
        (add_le_add (hh_bound k _) (hc_bound k))
      linarith
    · have hh_pt : Tendsto (fun k : ℕ ↦ h k (WithLp.toLp 2 x)) atTop
          (𝓝 (fR (WithLp.toLp 2 x))) :=
        tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun k ↦ norm_nonneg _)
          (fun k ↦ hh_dist k (WithLp.toLp 2 x)) hrOut_lim)
      exact Real.continuous_exp.continuousAt.tendsto.comp (hh_pt.sub hmR_lim)
  exact le_of_tendsto' hint_lim hstep

private theorem euclidean_lipschitz_mgf_le {n : ℕ} {K : ℝ≥0} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : LipschitzWith K f)
    (hmean : ∫ x : Fin n → ℝ, f (WithLp.toLp 2 x) ∂stdGaussianPi n = 0) :
    ∫ x : Fin n → ℝ, Real.exp (f (WithLp.toLp 2 x)) ∂stdGaussianPi n ≤
      Real.exp ((K : ℝ) ^ 2 / 2) := by
  have hf_l2 : IsL2Lipschitz (K : ℝ) (fun x : Fin n → ℝ ↦ (f (WithLp.toLp 2 x) : ℂ)) :=
    fun x y ↦ by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← Real.dist_eq]
      refine (hf.dist_le_mul (WithLp.toLp 2 x) (WithLp.toLp 2 y)).trans_eq ?_
      congr 1
      rw [dist_eq_norm, ← WithLp.toLp_sub]
      exact (l2Norm_eq_euclideanNorm (x - y)).symm
  have hf_int : Integrable (fun x : Fin n → ℝ ↦ f (WithLp.toLp 2 x)) (stdGaussianPi n) := by
    have hint_dom : Integrable
        (fun x : Fin n → ℝ ↦ |f 0| + (K : ℝ) * Real.exp (1 * l2Norm x)) (stdGaussianPi n) :=
      (integrable_const |f 0|).add ((integrable_exp_mul_l2Norm_stdGaussianPi n 1).const_mul (K : ℝ))
    refine hint_dom.mono' (hf.continuous.comp (PiLp.continuous_toLp 2 _)).aestronglyMeasurable
      (.of_forall fun x ↦ ?_)
    have h1 : |f (WithLp.toLp 2 x)| ≤ |f 0| + (K : ℝ) * l2Norm x := by
      have hd := hf.dist_le_mul (WithLp.toLp 2 x) 0
      rw [Real.dist_eq, dist_zero_right, ← l2Norm_eq_euclideanNorm x] at hd
      calc |f (WithLp.toLp 2 x)| = |f 0 + (f (WithLp.toLp 2 x) - f 0)| := by ring_nf
        _ ≤ |f 0| + |f (WithLp.toLp 2 x) - f 0| := abs_add_le _ _
        _ ≤ |f 0| + (K : ℝ) * l2Norm x := add_le_add le_rfl hd
    have h2 : l2Norm x ≤ Real.exp (1 * l2Norm x) := by
      rw [one_mul]; linarith [Real.add_one_le_exp (l2Norm x)]
    have h3 : (K : ℝ) * l2Norm x ≤ (K : ℝ) * Real.exp (1 * l2Norm x) :=
      mul_le_mul_of_nonneg_left h2 K.coe_nonneg
    rw [Real.norm_eq_abs]
    linarith
  have hexp_int : Integrable (fun x : Fin n → ℝ ↦ Real.exp (f (WithLp.toLp 2 x)))
      (stdGaussianPi n) := by
    have hc := Complex.reCLM.integrable_comp (integrable_exp_of_isL2Lipschitz hf_l2)
    simpa [Complex.exp_ofReal_re] using hc
  let R : ℕ → ℝ := fun N ↦ (N : ℝ) + 1
  have hR_pos : ∀ N, 0 < R N := fun N ↦ by positivity
  let fN : ℕ → (Fin n → ℝ) → ℝ := fun N x ↦ clampReal (R N) (f (WithLp.toLp 2 x))
  let mN : ℕ → ℝ := fun N ↦ ∫ x : Fin n → ℝ, fN N x ∂stdGaussianPi n
  have hfN_pt : ∀ x : Fin n → ℝ,
      Tendsto (fun N : ℕ ↦ fN N x) atTop (𝓝 (f (WithLp.toLp 2 x))) := fun x ↦ by
    obtain ⟨N₀, hN₀⟩ := exists_nat_ge |f (WithLp.toLp 2 x)|
    refine tendsto_atTop_of_eventually_const (i₀ := N₀) fun N hN ↦ ?_
    have hRN : |f (WithLp.toLp 2 x)| ≤ R N := by
      have : (N₀ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
      dsimp only [R]; linarith
    have habs := abs_le.mp hRN
    dsimp only [fN, clampReal]
    rw [min_eq_right habs.2, max_eq_right habs.1]
  have hmN_lim : Tendsto mN atTop (𝓝 0) := by
    rw [← hmean]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ |f (WithLp.toLp 2 x)|)
      (fun N ↦ ?_) hf_int.abs (fun N ↦ .of_forall fun x ↦ ?_) (.of_forall hfN_pt)
    · have hc : Continuous (fun x : Fin n → ℝ ↦ f (WithLp.toLp 2 x)) :=
        hf.continuous.comp (PiLp.continuous_toLp 2 _)
      exact ((continuous_const.max (continuous_const.min hc))).aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      exact abs_clampReal_le_abs (hR_pos N).le _
  let gN : ℕ → (Fin n → ℝ) → ℝ≥0∞ := fun N x ↦
    ENNReal.ofReal (Real.exp (fN N x - mN N))
  have hgN_meas : ∀ N, Measurable (gN N) := fun N ↦ by
    have hc : Continuous (fun x : Fin n → ℝ ↦ f (WithLp.toLp 2 x)) :=
      hf.continuous.comp (PiLp.continuous_toLp 2 _)
    have hcN : Continuous (fun x : Fin n → ℝ ↦ Real.exp (fN N x - mN N)) :=
      ((continuous_const.max (continuous_const.min hc)).sub continuous_const).rexp
    exact ENNReal.continuous_ofReal.measurable.comp hcN.measurable
  have hfatou := MeasureTheory.lintegral_liminf_le (μ := stdGaussianPi n) (u := atTop) hgN_meas
  have hlim_eq : (fun x : Fin n → ℝ ↦ liminf (fun N ↦ gN N x) atTop) =
      fun x ↦ ENNReal.ofReal (Real.exp (f (WithLp.toLp 2 x))) := by
    ext x
    have hpt : Tendsto (fun N : ℕ ↦ gN N x) atTop
        (𝓝 (ENNReal.ofReal (Real.exp (f (WithLp.toLp 2 x))))) := by
      have hreal : Tendsto (fun N : ℕ ↦ Real.exp (fN N x - mN N)) atTop
          (𝓝 (Real.exp (f (WithLp.toLp 2 x)))) := by
        simpa only [Function.comp_def, sub_zero] using
          Real.continuous_exp.continuousAt.tendsto.comp ((hfN_pt x).sub hmN_lim)
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
    exact hpt.liminf_eq
  rw [hlim_eq] at hfatou
  have hN_lint : ∀ N : ℕ, ∫⁻ x, gN N x ∂stdGaussianPi n ≤
      ENNReal.ofReal (Real.exp ((K : ℝ) ^ 2 / 2)) := fun N ↦ by
    have hN_int : Integrable (fun x : Fin n → ℝ ↦ Real.exp (fN N x - mN N))
        (stdGaussianPi n) := by
      refine (integrable_const (Real.exp (R N - mN N))).mono' ?_ (.of_forall fun x ↦ ?_)
      · have hc : Continuous (fun x : Fin n → ℝ ↦ f (WithLp.toLp 2 x)) :=
          hf.continuous.comp (PiLp.continuous_toLp 2 _)
        exact (((continuous_const.max (continuous_const.min hc)).sub
          continuous_const).rexp).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.mpr (sub_le_sub_right
          (le_trans (le_abs_self _) (abs_clampReal_le (hR_pos N).le _)) _)
    rw [← ofReal_integral_eq_lintegral_ofReal hN_int (.of_forall fun _ ↦ (Real.exp_pos _).le)]
    exact ENNReal.ofReal_le_ofReal (truncated_mgf_le hf (hR_pos N))
  have hlin_bound : liminf (fun N : ℕ ↦ ∫⁻ x, gN N x ∂stdGaussianPi n) atTop ≤
      ENNReal.ofReal (Real.exp ((K : ℝ) ^ 2 / 2)) := by
    refine (liminf_le_liminf (f := atTop) (Filter.Eventually.of_forall hN_lint)).trans_eq ?_
    exact liminf_const _
  have hfinal : ENNReal.ofReal (∫ x : Fin n → ℝ, Real.exp (f (WithLp.toLp 2 x)) ∂stdGaussianPi n) ≤
      ENNReal.ofReal (Real.exp ((K : ℝ) ^ 2 / 2)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hexp_int (.of_forall fun _ ↦ (Real.exp_pos _).le)]
    exact hfatou.trans hlin_bound
  exact (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mp hfinal

/-! ### Public Theorem 5.1 statements and sub-Gaussian corollaries -/

/-- **Gaussian Lipschitz Concentration (MGF bound, Theorem 5.1(1)).** For any centered real
`L`-Lipschitz function `f : (Fin n → ℝ) → ℝ` in `ℓ²`,
`∫ x, Real.exp (f x) ∂stdGaussianPi n ≤ Real.exp (L ^ 2 / 2)`. -/
theorem gaussian_lipschitz_mgf_le {n : ℕ} {L : ℝ} (hL : 0 ≤ L)
    {f : (Fin n → ℝ) → ℝ} (hf : IsL2Lipschitz L (fun x ↦ (f x : ℂ)))
    (hmean : ∫ x, f x ∂stdGaussianPi n = 0) :
    ∫ x, Real.exp (f x) ∂stdGaussianPi n ≤ Real.exp (L ^ 2 / 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | _
  · have hconst : ∀ x : Fin 0 → ℝ, f x = f 0 := fun x ↦ congrArg f (Subsingleton.elim x 0)
    have hf0 : f 0 = 0 := by
      have h0 : ∫ _x : Fin 0 → ℝ, f 0 ∂stdGaussianPi 0 = f 0 := by simp
      rw [← h0, ← hmean]
      exact integral_congr_ae (.of_forall fun x ↦ (hconst x).symm)
    have h1 : ∫ x : Fin 0 → ℝ, Real.exp (f x) ∂stdGaussianPi 0 = 1 := by
      calc ∫ x : Fin 0 → ℝ, Real.exp (f x) ∂stdGaussianPi 0
          = ∫ _x : Fin 0 → ℝ, Real.exp 0 ∂stdGaussianPi 0 :=
            integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [hconst x, hf0])
        _ = 1 := by simp
    rw [h1]
    exact Real.one_le_exp (by positivity)
  · exact (euclidean_lipschitz_mgf_le (lipschitzWith_euclidean_of_isL2Lipschitz hL hf)
      hmean).trans_eq rfl

/-- **Sub-Gaussian MGF property** for centered real `ℓ²`-Lipschitz functions under
`stdGaussianPi n`. -/
theorem gaussian_lipschitz_hasSubgaussianMGF {n : ℕ} {L : ℝ} (hL : 0 ≤ L)
    {f : (Fin n → ℝ) → ℝ} (hf : IsL2Lipschitz L (fun x ↦ (f x : ℂ)))
    (hmean : ∫ x, f x ∂stdGaussianPi n = 0) :
    HasSubgaussianMGF f (⟨L, hL⟩ ^ 2) (stdGaussianPi n) := by
  have hscale : ∀ t : ℝ, IsL2Lipschitz (|t| * L) (fun x ↦ ((t * f x : ℝ) : ℂ)) := fun t x y ↦ by
    have hxy := hf x y
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hxy ⊢
    rw [← mul_sub, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hxy (abs_nonneg t)
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · simpa [← Complex.ofReal_mul, Complex.exp_ofReal_re] using
      Complex.reCLM.integrable_comp (integrable_exp_of_isL2Lipschitz (hscale t))
  · rw [mgf]
    have hmean_t : ∫ x, t * f x ∂stdGaussianPi n = 0 := by
      rw [integral_const_mul, hmean, mul_zero]
    have hle := gaussian_lipschitz_mgf_le (mul_nonneg (abs_nonneg t) hL) (hscale t) hmean_t
    refine hle.trans_eq ?_
    congr 1
    have hpow : NNReal.toReal (⟨L, hL⟩ ^ 2) = L ^ 2 :=
      (NNReal.coe_pow (⟨L, hL⟩ : ℝ≥0) 2).trans rfl
    calc (|t| * L) ^ 2 / 2
        = L ^ 2 * t ^ 2 / 2 := by rw [mul_pow, sq_abs]; ring
      _ = NNReal.toReal (⟨L, hL⟩ ^ 2) * t ^ 2 / 2 :=
        congrArg (fun r ↦ r * t ^ 2 / 2) hpow.symm

/-- **Gaussian Lipschitz Concentration (one-sided tail bound, Theorem 5.1(2)).** For any centered
real `L`-Lipschitz function `f` (`0 < L`) and `0 ≤ a`,
`(stdGaussianPi n).real {x | a ≤ f x} ≤ Real.exp (-a ^ 2 / (2 * L ^ 2))`. -/
theorem gaussian_lipschitz_tail_le {n : ℕ} {L : ℝ} (hL : 0 < L)
    {f : (Fin n → ℝ) → ℝ} (hf : IsL2Lipschitz L (fun x ↦ (f x : ℂ)))
    (hmean : ∫ x, f x ∂stdGaussianPi n = 0) {a : ℝ} (ha : 0 ≤ a) :
    (stdGaussianPi n).real {x | a ≤ f x} ≤ Real.exp (-a ^ 2 / (2 * L ^ 2)) := by
  have h := (gaussian_lipschitz_hasSubgaussianMGF hL.le hf hmean).measure_ge_le ha
  have hpow : NNReal.toReal (⟨L, hL.le⟩ ^ 2) = L ^ 2 :=
    (NNReal.coe_pow (⟨L, hL.le⟩ : ℝ≥0) 2).trans rfl
  exact h.trans_eq (congrArg (fun r ↦ Real.exp (-a ^ 2 / (2 * r))) hpow)

/-- **Gaussian Lipschitz Concentration (two-sided tail bound).** For any centered real
`L`-Lipschitz function `f` (`0 < L`) and `0 ≤ a`,
`(stdGaussianPi n).real {x | a ≤ |f x|} ≤ 2 * Real.exp (-a ^ 2 / (2 * L ^ 2))`. -/
theorem gaussian_lipschitz_abs_tail_le {n : ℕ} {L : ℝ} (hL : 0 < L)
    {f : (Fin n → ℝ) → ℝ} (hf : IsL2Lipschitz L (fun x ↦ (f x : ℂ)))
    (hmean : ∫ x, f x ∂stdGaussianPi n = 0) {a : ℝ} (ha : 0 ≤ a) :
    (stdGaussianPi n).real {x | a ≤ |f x|} ≤ 2 * Real.exp (-a ^ 2 / (2 * L ^ 2)) := by
  have hneg_lip : IsL2Lipschitz L (fun x ↦ ((-f x : ℝ) : ℂ)) := fun x y ↦ by
    simpa only [Complex.ofReal_neg] using hf.neg x y
  have hneg_mean : ∫ x, -f x ∂stdGaussianPi n = 0 := by
    rw [integral_neg, hmean, neg_zero]
  have hpos := gaussian_lipschitz_tail_le hL hf hmean ha
  have hneg := gaussian_lipschitz_tail_le hL hneg_lip hneg_mean ha
  have hsub : {x : Fin n → ℝ | a ≤ |f x|} ⊆ {x | a ≤ f x} ∪ {x | a ≤ -f x} := fun x hx ↦ by
    change a ≤ |f x| at hx
    rcases le_total 0 (f x) with hfx | hfx
    · exact Or.inl (by rwa [abs_of_nonneg hfx] at hx)
    · exact Or.inr (by rwa [abs_of_nonpos hfx] at hx)
  calc (stdGaussianPi n).real {x | a ≤ |f x|}
      ≤ (stdGaussianPi n).real ({x | a ≤ f x} ∪ {x | a ≤ -f x}) := measureReal_mono hsub
    _ ≤ (stdGaussianPi n).real {x | a ≤ f x} + (stdGaussianPi n).real {x | a ≤ -f x} :=
        measureReal_union_le _ _
    _ ≤ Real.exp (-a ^ 2 / (2 * L ^ 2)) + Real.exp (-a ^ 2 / (2 * L ^ 2)) :=
        add_le_add hpos hneg
    _ = 2 * Real.exp (-a ^ 2 / (2 * L ^ 2)) := by ring

end Papers.arxiv_2606_23556
