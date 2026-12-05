module

public import Papers.arxiv_2607_05922.Asymptotics
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Differentiability and Integral Gradient Formulas for Auxiliary Potentials

Parameter inequalities (`\eqref{vb7}`), kernel gradient identities, global kernel gradient
integrability away from the origin, and pointwise differentiability and integral gradient formulas
for the deweighted auxiliary functions $t$ and $s$ on $\mathbb{R}^n \setminus \{0\}$
(`\label{lem3}`, `\eqref{td}`, `\eqref{sd}`).

## Main declarations

* `Papers.arxiv_2607_05922.steinWeiss_exponent_lt_right`,
  `Papers.arxiv_2607_05922.steinWeiss_exponent_lt_left`: parameter inequalities deduced from
  the critical/subcritical reversed Stein–Weiss condition.
* `Papers.arxiv_2607_05922.hasGradientAt_norm_sub_rpow_of_ne`,
  `Papers.arxiv_2607_05922.hasGradientAt_norm_sub_rpow_of_one_lt`,
  `Papers.arxiv_2607_05922.gradient_norm_sub_rpow`: gradient of $z \mapsto \|z - y\|^\Lambda$.
* `IsPositiveSteinWeissSolution.integrable_gradient_kernel_right`,
  `IsPositiveSteinWeissSolution.integrable_gradient_kernel_left`: global $L^1$ integrability of
  the differentiated kernel away from the origin.
* `IsPositiveSteinWeissSolution.hasGradientAt_steinWeissAuxT`,
  `IsPositiveSteinWeissSolution.differentiableAt_steinWeissAuxT`,
  `IsPositiveSteinWeissSolution.differentiableOn_steinWeissAuxT`,
  `IsPositiveSteinWeissSolution.gradient_steinWeissAuxT_eq`,
  `IsPositiveSteinWeissSolution.gradient_steinWeissAuxT_eq_integral_gradient`, and their
  counterparts for `steinWeissAuxS`: differentiability on $\mathbb{R}^n \setminus \{0\}$ and
  integral gradient identities.

## Source correspondence

* `arXiv:2607.05922v1`, Section 2 (Lemma 2.2, `\label{lem3}`, `\eqref{td}`, `\eqref{sd}`,
  `\eqref{vb7}`).
-/

public section
noncomputable section

namespace Papers.arxiv_2607_05922

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### Parameter inequalities (`\eqref{vb7}`) -/

section ParameterInequalities

/-- Under the reversed Stein–Weiss parameter assumptions, $(p_2 - 1)(\Lambda + \beta) > n$. -/
theorem steinWeiss_exponent_lt_right {n : ℕ} {α β p₁ p₂ Λ : ℝ}
    (hn : 1 ≤ n) (hp : 1 < min p₁ p₂) (hαn : α < (n : ℝ) / (p₁ - 1))
    (hcrit : 1 / (p₁ - 1) + 1 / (p₂ - 1) ≤ (α + β + Λ) / n) :
    (n : ℝ) < (p₂ - 1) * (Λ + β) := by
  have hp₁ : 0 < p₁ - 1 := sub_pos.mpr (lt_of_lt_of_le hp (min_le_left _ _))
  have hp₂ : 0 < p₂ - 1 := sub_pos.mpr (lt_of_lt_of_le hp (min_le_right _ _))
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hα_div : α / n < 1 / (p₁ - 1) := by
    rw [div_lt_div_iff₀ hn_pos hp₁, one_mul]
    exact (lt_div_iff₀ hp₁).mp hαn
  have hsum : (α + β + Λ) / n = α / n + (Λ + β) / n := by ring
  have h_inv : 1 / (p₂ - 1) < (Λ + β) / n := by linarith
  calc
    (n : ℝ) = 1 * n := (one_mul _).symm
    _ < (Λ + β) * (p₂ - 1) := (div_lt_div_iff₀ hp₂ hn_pos).mp h_inv
    _ = (p₂ - 1) * (Λ + β) := by ring

/-- Symmetric counterpart of `steinWeiss_exponent_lt_right`: $(p_1 - 1)(\Lambda + \alpha) > n$. -/
theorem steinWeiss_exponent_lt_left {n : ℕ} {α β p₁ p₂ Λ : ℝ}
    (hn : 1 ≤ n) (hp : 1 < min p₁ p₂) (hβn : β < (n : ℝ) / (p₂ - 1))
    (hcrit : 1 / (p₁ - 1) + 1 / (p₂ - 1) ≤ (α + β + Λ) / n) :
    (n : ℝ) < (p₁ - 1) * (Λ + α) :=
  steinWeiss_exponent_lt_right hn (min_comm p₁ p₂ ▸ hp) hβn
    (by linarith [show (β + α + Λ) / n = (α + β + Λ) / n by ring])

end ParameterInequalities

/-! ### Gradient of the Riesz kernel -/

section KernelGradient

private lemma hasFDerivAt_norm_sub_rpow_of_ne {n : ℕ} (Λ : ℝ)
    {x y : EuclideanSpace ℝ (Fin n)} (hxy : x ≠ y) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z - y‖ ^ Λ)
      ((Λ * ‖x - y‖ ^ (Λ - 2)) • innerSL ℝ (x - y)) x := by
  have hshift : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ z - y)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) x :=
    (hasFDerivAt_id x).sub_const y
  simpa [Function.comp_def] using
    (TauCeti.hasFDerivAt_norm_rpow_of_ne Λ (sub_ne_zero.mpr hxy)).comp x hshift

private lemma toDual_eq_smul_innerSL {n : ℕ} (c : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (c • z) = c • innerSL ℝ z := by
  ext w
  simp [InnerProductSpace.toDual_apply_apply]

private lemma toDual_symm_smul_innerSL {n : ℕ} (c : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (c • innerSL ℝ z) = c • z := by
  rw [← toDual_eq_smul_innerSL, LinearIsometryEquiv.symm_apply_apply]

/-- Away from $y$, $z \mapsto \|z - y\|^\Lambda$ has gradient
$\Lambda \|x - y\|^{\Lambda - 2} (x - y)$ for every real exponent $\Lambda$. -/
theorem hasGradientAt_norm_sub_rpow_of_ne {n : ℕ} (Λ : ℝ)
    {x y : EuclideanSpace ℝ (Fin n)} (hxy : x ≠ y) :
    HasGradientAt (fun z ↦ ‖z - y‖ ^ Λ) ((Λ * ‖x - y‖ ^ (Λ - 2)) • (x - y)) x := by
  rw [hasGradientAt_iff_hasFDerivAt, toDual_eq_smul_innerSL]
  exact hasFDerivAt_norm_sub_rpow_of_ne Λ hxy

/-- For $\Lambda > 1$, $z \mapsto \|z - y\|^\Lambda$ has gradient
$\Lambda \|x - y\|^{\Lambda - 2} (x - y)$ everywhere on $\mathbb{R}^n$. -/
theorem hasGradientAt_norm_sub_rpow_of_one_lt {n : ℕ} {Λ : ℝ} (hΛ : 1 < Λ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun z ↦ ‖z - y‖ ^ Λ) ((Λ * ‖x - y‖ ^ (Λ - 2)) • (x - y)) x := by
  rw [hasGradientAt_iff_hasFDerivAt, toDual_eq_smul_innerSL]
  have hshift : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ z - y)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) x :=
    (hasFDerivAt_id x).sub_const y
  simpa [Function.comp_def] using (hasFDerivAt_norm_rpow (x - y) hΛ).comp x hshift

private lemma not_differentiableAt_norm_sub_rpow_self {n : ℕ} (hn : 1 ≤ n) {Λ : ℝ}
    (hΛ₀ : 0 < Λ) (hΛ₁ : Λ ≤ 1) (y : EuclideanSpace ℝ (Fin n)) :
    ¬ DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z - y‖ ^ Λ) y := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := ⟨⟨stdUnitVec hn, 0, fun h0 ↦ by
    have hnrm := congrArg norm h0
    rw [norm_stdUnitVec hn, norm_zero] at hnrm
    exact one_ne_zero hnrm⟩⟩
  rcases hΛ₁.eq_or_lt with rfl | hΛlt
  · intro hdiff
    have hnorm : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖)
        (0 : EuclideanSpace ℝ (Fin n)) := by
      have hsub : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ z + y)
          (0 : EuclideanSpace ℝ (Fin n)) :=
        (differentiableAt_id).add_const y
      have hdiff0 : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z - y‖ ^ (1 : ℝ))
          ((0 : EuclideanSpace ℝ (Fin n)) + y) := by
        rwa [zero_add]
      have hcomp := hdiff0.comp (0 : EuclideanSpace ℝ (Fin n)) hsub
      simpa [Function.comp_def, Real.rpow_one, add_sub_cancel_right] using hcomp
    exact not_differentiableAt_norm_zero (EuclideanSpace ℝ (Fin n)) hnorm
  · intro hdiff
    obtain ⟨C, hC⟩ := hdiff.hasFDerivAt.isBigO_sub.bound
    obtain ⟨U, hCU, hU_open, hyU⟩ := _root_.eventually_nhds_iff.mp hC
    obtain ⟨δ₀, hδ₀, hball⟩ := Metric.mem_nhds_iff.mp (hU_open.mem_nhds hyU)
    let M : ℝ := max (max C 1 + 2) (δ₀⁻¹ + 1)
    have hM_gt_C : C < M :=
      lt_of_lt_of_le (by linarith [le_max_left C 1]) (le_max_left _ _)
    have hM_gt_one : 1 < M :=
      lt_of_lt_of_le (by linarith [le_max_right C 1]) (le_max_left _ _)
    have hM_gt_inv : δ₀⁻¹ < M := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hM_pos : 0 < M := zero_lt_one.trans hM_gt_one
    have h1Λ : 0 < 1 - Λ := sub_pos.mpr hΛlt
    let t : ℝ := M ^ (-(1 - Λ)⁻¹)
    have ht_pos : 0 < t := Real.rpow_pos_of_pos hM_pos _
    have ht_le_one : t ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hM_gt_one.le (neg_nonpos.mpr (inv_nonneg.mpr h1Λ.le))
    have ht_pow : t ^ (1 - Λ) = M⁻¹ := by
      dsimp only [t]
      rw [← Real.rpow_mul hM_pos.le, neg_mul, inv_mul_cancel₀ h1Λ.ne', Real.rpow_neg_one]
    have ht_lt_δ₀ : t < δ₀ := by
      have h1 : t ^ (1 : ℝ) ≤ t ^ (1 - Λ) :=
        Real.rpow_le_rpow_of_exponent_ge ht_pos ht_le_one (by linarith)
      rw [Real.rpow_one, ht_pow] at h1
      exact h1.trans_lt (inv_lt_of_inv_lt₀ hδ₀ hM_gt_inv)
    let z : EuclideanSpace ℝ (Fin n) := y + t • stdUnitVec hn
    have hz_mem : z ∈ U := hball (by
      rw [Metric.mem_ball, dist_eq_norm]
      simpa [z, norm_smul, Real.norm_of_nonneg ht_pos.le, norm_stdUnitVec hn] using ht_lt_δ₀)
    have hle := hCU z hz_mem
    have hz_norm : ‖z - y‖ = t := by
      simp [z, norm_smul, Real.norm_of_nonneg ht_pos.le, norm_stdUnitVec hn]
    rw [sub_self, norm_zero, Real.zero_rpow hΛ₀.ne', sub_zero, hz_norm,
      Real.norm_of_nonneg (by positivity)] at hle
    have ht_eq : t ^ Λ = M * t := by
      calc
        t ^ Λ = t ^ Λ * (M * M⁻¹) := by rw [mul_inv_cancel₀ hM_pos.ne', mul_one]
        _ = M * (t ^ Λ * t ^ (1 - Λ)) := by rw [ht_pow]; ring
        _ = M * t := by
          rw [← Real.rpow_add ht_pos, add_sub_cancel, Real.rpow_one]
    rw [ht_eq] at hle
    nlinarith

/-- For every $\Lambda > 0$ and $x, y \in \mathbb{R}^n$, the gradient of
$z \mapsto \|z - y\|^\Lambda$ at $x$ equals $\Lambda \|x - y\|^{\Lambda - 2} (x - y)$. -/
theorem gradient_norm_sub_rpow {n : ℕ} {Λ : ℝ} (hΛ : 0 < Λ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    gradient (fun z ↦ ‖z - y‖ ^ Λ) x = (Λ * ‖x - y‖ ^ (Λ - 2)) • (x - y) := by
  by_cases hxy : x = y
  · subst hxy
    rw [sub_self, smul_zero]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Subsingleton.elim _ 0
    · rcases le_or_gt Λ 1 with hΛ₁ | hΛ₁
      · exact gradient_eq_zero_of_not_differentiableAt
          (not_differentiableAt_norm_sub_rpow_self hn hΛ hΛ₁ x)
      · simpa using (hasGradientAt_norm_sub_rpow_of_one_lt hΛ₁ x x).gradient
  · exact (hasGradientAt_norm_sub_rpow_of_ne Λ hxy).gradient

end KernelGradient

/-! ### Integrability of the differentiated kernel -/

section KernelIntegrability

private lemma aestronglyMeasurable_gradient_kernel {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : AEStronglyMeasurable f volume)
    (Λ γ q : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    AEStronglyMeasurable
      (fun y : EuclideanSpace ℝ (Fin n) ↦
        (Λ * ‖x - y‖ ^ (Λ - 2) * (f y) ^ (-q) * ‖y‖ ^ γ) • (x - y)) volume := by
  have h1 : Measurable (fun y : EuclideanSpace ℝ (Fin n) ↦ Λ * ‖x - y‖ ^ (Λ - 2)) :=
    measurable_const.mul ((continuous_const.sub continuous_id).norm.measurable.pow_const (Λ - 2))
  have h2 : AEMeasurable (fun y : EuclideanSpace ℝ (Fin n) ↦ (f y) ^ (-q) * ‖y‖ ^ γ) volume :=
    (hf.aemeasurable.pow_const (-q)).mul (continuous_norm.measurable.pow_const γ).aemeasurable
  have h3 : Measurable (fun y : EuclideanSpace ℝ (Fin n) ↦ x - y) :=
    (continuous_const.sub continuous_id).measurable
  have hfun :
      (fun y : EuclideanSpace ℝ (Fin n) ↦
        (Λ * ‖x - y‖ ^ (Λ - 2) * (f y) ^ (-q) * ‖y‖ ^ γ) • (x - y)) =
        fun y ↦ ((Λ * ‖x - y‖ ^ (Λ - 2)) * ((f y) ^ (-q) * ‖y‖ ^ γ)) • (x - y) := by
    ext y
    rw [mul_assoc, mul_assoc]
  rw [hfun]
  exact ((h1.aemeasurable.mul h2).smul h3.aemeasurable).aestronglyMeasurable

private lemma aestronglyMeasurable_gradient_fderiv {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : AEStronglyMeasurable f volume)
    (Λ γ q : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    AEStronglyMeasurable
      (fun y : EuclideanSpace ℝ (Fin n) ↦
        (Λ * ‖x - y‖ ^ (Λ - 2) * ((f y) ^ (-q) * ‖y‖ ^ γ)) • innerSL ℝ (x - y)) volume := by
  have h1 : Measurable (fun y : EuclideanSpace ℝ (Fin n) ↦ Λ * ‖x - y‖ ^ (Λ - 2)) :=
    measurable_const.mul ((continuous_const.sub continuous_id).norm.measurable.pow_const (Λ - 2))
  have h2 : AEMeasurable (fun y : EuclideanSpace ℝ (Fin n) ↦ (f y) ^ (-q) * ‖y‖ ^ γ) volume :=
    (hf.aemeasurable.pow_const (-q)).mul (continuous_norm.measurable.pow_const γ).aemeasurable
  have h3 : Measurable (fun y : EuclideanSpace ℝ (Fin n) ↦ innerSL ℝ (x - y)) :=
    ((innerSL ℝ : EuclideanSpace ℝ (Fin n) →L[ℝ]
      StrongDual ℝ (EuclideanSpace ℝ (Fin n))).continuous.comp
      (continuous_const.sub continuous_id)).measurable
  exact ((h1.aemeasurable.mul h2).smul h3.aemeasurable).aestronglyMeasurable

private lemma norm_gradient_kernel_le {n : ℕ} {Λ : ℝ} (hΛ : 0 < Λ) {c : ℝ} (hc : 0 ≤ c)
    (x y : EuclideanSpace ℝ (Fin n)) :
    ‖(Λ * ‖x - y‖ ^ (Λ - 2) * c) • (x - y)‖ ≤ Λ * ‖x - y‖ ^ (Λ - 1) * c := by
  by_cases hxy : x = y
  · subst hxy
    simp only [sub_self, smul_zero, norm_zero]
    exact mul_nonneg (mul_nonneg hΛ.le (Real.rpow_nonneg le_rfl _)) hc
  · have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    have hnn : 0 ≤ Λ * ‖x - y‖ ^ (Λ - 2) * c :=
      mul_nonneg (mul_nonneg hΛ.le (Real.rpow_nonneg hpos.le _)) hc
    rw [norm_smul, Real.norm_of_nonneg hnn]
    refine (calc
      Λ * ‖x - y‖ ^ (Λ - 2) * c * ‖x - y‖
          = Λ * (‖x - y‖ ^ (Λ - 2) * ‖x - y‖ ^ (1 : ℝ)) * c := by
        rw [Real.rpow_one]; ring
      _ = Λ * ‖x - y‖ ^ (Λ - 1) * c := by
        rw [← Real.rpow_add hpos, show (Λ - 2) + 1 = Λ - 1 by ring]).le

private lemma norm_gradient_fderiv_le {n : ℕ} {Λ : ℝ} (hΛ : 0 < Λ) {c : ℝ} (hc : 0 ≤ c)
    (x y : EuclideanSpace ℝ (Fin n)) :
    ‖(Λ * ‖x - y‖ ^ (Λ - 2) * c) • innerSL ℝ (x - y)‖ ≤ Λ * ‖x - y‖ ^ (Λ - 1) * c := by
  rw [norm_smul, innerSL_apply_norm, Real.norm_of_nonneg
    (mul_nonneg (mul_nonneg hΛ.le (Real.rpow_nonneg (norm_nonneg _) _)) hc)]
  by_cases hxy : x = y
  · subst hxy
    simp only [sub_self, norm_zero, mul_zero]
    exact mul_nonneg (mul_nonneg hΛ.le (Real.rpow_nonneg le_rfl _)) hc
  · have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    refine (calc
      Λ * ‖x - y‖ ^ (Λ - 2) * c * ‖x - y‖
          = Λ * (‖x - y‖ ^ (Λ - 2) * ‖x - y‖ ^ (1 : ℝ)) * c := by
        rw [Real.rpow_one]; ring
      _ = Λ * ‖x - y‖ ^ (Λ - 1) * c := by
        rw [← Real.rpow_add hpos, show (Λ - 2) + 1 = Λ - 1 by ring]).le

private lemma exists_rpow_mul_norm_rpow_bound_on_annulus {n : ℕ} {α β p₁ p₂ Λ : ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (h : IsPositiveSteinWeissSolution α β p₁ p₂ Λ u v)
    (hn : 1 ≤ n) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hΛ : 0 < Λ)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) :
    ∃ M > 0, ∀ y : EuclideanSpace ℝ (Fin n),
      r₁ ≤ ‖y‖ → ‖y‖ ≤ r₂ → (v y) ^ (-p₂) * ‖y‖ ^ β ≤ M := by
  obtain ⟨C₁, hC₁, _, hbd_ne⟩ := h.exists_growth_bounds hn hp₁ hp₂ hΛ
  let M : ℝ := C₁ ^ p₂ * max (r₁ ^ ((1 - p₂) * β)) (r₂ ^ ((1 - p₂) * β))
  have hr₁_pow : 0 < r₁ ^ ((1 - p₂) * β) := Real.rpow_pos_of_pos hr₁ _
  have hM : 0 < M :=
    mul_pos (Real.rpow_pos_of_pos hC₁ p₂) (lt_of_lt_of_le hr₁_pow (le_max_left _ _))
  refine ⟨M, hM, fun y hy₁ hy₂ ↦ ?_⟩
  have hy_pos : 0 < ‖y‖ := lt_of_lt_of_le hr₁ hy₁
  have hy_ne : y ≠ 0 := norm_pos_iff.mp hy_pos
  have hvy_div := (hbd_ne y hy_ne).2.2.1
  have hyβ_pos : 0 < ‖y‖ ^ β := Real.rpow_pos_of_pos hy_pos β
  have hv_lo : C₁⁻¹ * ‖y‖ ^ β ≤ v y := by
    have h1 : C₁⁻¹ ≤ v y / ‖y‖ ^ β := by
      have h1Λ : (1 : ℝ) ≤ 1 + ‖y‖ ^ Λ := le_add_of_nonneg_right (Real.rpow_nonneg hy_pos.le Λ)
      calc
        C₁⁻¹ = C₁⁻¹ * 1 := (mul_one _).symm
        _ ≤ C₁⁻¹ * (1 + ‖y‖ ^ Λ) := mul_le_mul_of_nonneg_left h1Λ (inv_nonneg.mpr hC₁.le)
        _ ≤ v y / ‖y‖ ^ β := hvy_div
    exact (le_div_iff₀ hyβ_pos).mp h1
  have hvp_le : (v y) ^ (-p₂) ≤ C₁ ^ p₂ * ‖y‖ ^ (-p₂ * β) := by
    have h1 := Real.rpow_le_rpow_of_nonpos (mul_pos (inv_pos.mpr hC₁) hyβ_pos) hv_lo
      (neg_nonpos.mpr hp₂.le)
    rw [Real.mul_rpow (inv_nonneg.mpr hC₁.le) hyβ_pos.le, Real.inv_rpow hC₁.le,
      ← Real.rpow_neg hC₁.le, neg_neg, ← Real.rpow_mul hy_pos.le, mul_comm β (-p₂)] at h1
    exact h1
  have hnorm_le : ‖y‖ ^ ((1 - p₂) * β) ≤ max (r₁ ^ ((1 - p₂) * β)) (r₂ ^ ((1 - p₂) * β)) := by
    rcases le_total 0 ((1 - p₂) * β) with hexp | hexp
    · exact (Real.rpow_le_rpow hy_pos.le hy₂ hexp).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_nonpos hr₁ hy₁ hexp).trans (le_max_left _ _)
  calc
    (v y) ^ (-p₂) * ‖y‖ ^ β
        ≤ (C₁ ^ p₂ * ‖y‖ ^ (-p₂ * β)) * ‖y‖ ^ β := mul_le_mul_of_nonneg_right hvp_le hyβ_pos.le
    _ = C₁ ^ p₂ * (‖y‖ ^ (-p₂ * β) * ‖y‖ ^ β) := by ring
    _ = C₁ ^ p₂ * ‖y‖ ^ ((1 - p₂) * β) := by
      rw [← Real.rpow_add hy_pos, show -p₂ * β + β = (1 - p₂) * β by ring]
    _ ≤ M := mul_le_mul_of_nonneg_left hnorm_le (Real.rpow_nonneg hC₁.le p₂)

/-- For $x \neq 0$, the differentiated reversed Stein–Weiss kernel for $v$ is globally Lebesgue
integrable on $\mathbb{R}^n$. -/
theorem IsPositiveSteinWeissSolution.integrable_gradient_kernel_right {n : ℕ}
    {α β p₁ p₂ Λ : ℝ} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsPositiveSteinWeissSolution α β p₁ p₂ Λ u v)
    (hn : 1 ≤ n) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hΛ : 0 < Λ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    Integrable (fun y ↦
      (Λ * ‖x - y‖ ^ (Λ - 2) * (v y) ^ (-p₂) * ‖y‖ ^ β) • (x - y)) volume := by
  let r₀ : ℝ := ‖x‖ / 2
  have hr₀ : 0 < r₀ := half_pos (norm_pos_iff.mpr hx)
  have hmeas := aestronglyMeasurable_gradient_kernel
    h.memLocLinfty_right.aestronglyMeasurable Λ β p₂ x
  have hfin : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) < Λ - 1 := by
    rw [finrank_euclideanSpace_fin]
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  obtain ⟨M, _, hM_le⟩ :=
    exists_rpow_mul_norm_rpow_bound_on_annulus h hn hp₁ hp₂ hΛ hr₀ (r₂ := 3 * r₀)
  have hon_ball : IntegrableOn (fun y ↦
      (Λ * ‖x - y‖ ^ (Λ - 2) * (v y) ^ (-p₂) * ‖y‖ ^ β) • (x - y))
      (Metric.ball x r₀) volume := by
    have hdom : IntegrableOn (fun y ↦ Λ * M * ‖x - y‖ ^ (Λ - 1)) (Metric.ball x r₀) volume :=
      ((TauCeti.integrableOn_norm_sub_rpow_ball (mu := volume) hfin x (R := r₀)).const_mul
        (Λ * M)).congr (Eventually.of_forall fun y ↦ by ring)
    refine hdom.mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    have hr₀_eq : r₀ = ‖x‖ / 2 := rfl
    have hdy : ‖y - x‖ < r₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hy
    have hy_lo : r₀ ≤ ‖y‖ := by linarith [norm_sub_norm_le x y, norm_sub_rev x y]
    have hy_hi : ‖y‖ ≤ 3 * r₀ := by linarith [norm_sub_norm_le y x]
    have hvy : 0 ≤ (v y) ^ (-p₂) * ‖y‖ ^ β :=
      mul_nonneg (Real.rpow_nonneg (h.nonneg_right y) _) (Real.rpow_nonneg (norm_nonneg y) _)
    calc
      ‖(Λ * ‖x - y‖ ^ (Λ - 2) * (v y) ^ (-p₂) * ‖y‖ ^ β) • (x - y)‖
          = ‖(Λ * ‖x - y‖ ^ (Λ - 2) * ((v y) ^ (-p₂) * ‖y‖ ^ β)) • (x - y)‖ := by
        rw [mul_assoc (Λ * ‖x - y‖ ^ (Λ - 2))]
      _ ≤ Λ * ‖x - y‖ ^ (Λ - 1) * ((v y) ^ (-p₂) * ‖y‖ ^ β) :=
        norm_gradient_kernel_le hΛ hvy x y
      _ ≤ Λ * ‖x - y‖ ^ (Λ - 1) * M :=
        mul_le_mul_of_nonneg_left (hM_le y hy_lo hy_hi)
          (mul_nonneg hΛ.le (Real.rpow_nonneg (norm_nonneg _) _))
      _ = Λ * M * ‖x - y‖ ^ (Λ - 1) := by ring
  have hon_compl : IntegrableOn (fun y ↦
      (Λ * ‖x - y‖ ^ (Λ - 2) * (v y) ^ (-p₂) * ‖y‖ ^ β) • (x - y))
      (Metric.ball x r₀)ᶜ volume := by
    let C : ℝ := Λ * max (r₀ ^ (Λ - 1)) (2 ^ Λ * max (‖x‖ ^ (Λ - 1)) 1)
    have hC0 : 0 ≤ C := mul_nonneg hΛ.le (le_trans (by positivity) (le_max_left _ _))
    have hdom : IntegrableOn (fun y ↦ C * ((1 + ‖y‖ ^ Λ) * (v y) ^ (-p₂) * ‖y‖ ^ β))
        (Metric.ball x r₀)ᶜ volume :=
      ((h.integrable_one_add_norm_rpow_right hn hΛ).const_mul C).integrableOn
    refine hdom.mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with y hy
    have hdy : r₀ ≤ ‖x - y‖ := by
      simpa [Set.mem_compl_iff, Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hy
    have hvy : 0 ≤ (v y) ^ (-p₂) * ‖y‖ ^ β :=
      mul_nonneg (Real.rpow_nonneg (h.nonneg_right y) _) (Real.rpow_nonneg (norm_nonneg y) _)
    have hpow_le : Λ * ‖x - y‖ ^ (Λ - 1) ≤ C * (1 + ‖y‖ ^ Λ) := by
      rcases le_or_gt Λ 1 with hΛ₁ | hΛ₁
      · have h1 : ‖x - y‖ ^ (Λ - 1) ≤ r₀ ^ (Λ - 1) :=
          Real.rpow_le_rpow_of_nonpos hr₀ hdy (sub_nonpos.mpr hΛ₁)
        have h1y : 1 ≤ 1 + ‖y‖ ^ Λ := le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg y) Λ)
        calc
          Λ * ‖x - y‖ ^ (Λ - 1) ≤ Λ * r₀ ^ (Λ - 1) := mul_le_mul_of_nonneg_left h1 hΛ.le
          _ ≤ C * 1 := by
            dsimp only [C]
            rw [mul_one]
            exact mul_le_mul_of_nonneg_left (le_max_left _ _) hΛ.le
          _ ≤ C * (1 + ‖y‖ ^ Λ) := mul_le_mul_of_nonneg_left h1y hC0
      · have hsub : 0 < Λ - 1 := sub_pos.mpr hΛ₁
        have htri : ‖x - y‖ ^ (Λ - 1) ≤ 2 ^ (Λ - 1) * (‖x‖ ^ (Λ - 1) + ‖y‖ ^ (Λ - 1)) :=
          (Real.rpow_le_rpow (norm_nonneg _) (norm_sub_le x y) hsub.le).trans
            (add_rpow_le (norm_nonneg x) (norm_nonneg y) hsub)
        have hy_le : ‖y‖ ^ (Λ - 1) ≤ 1 + ‖y‖ ^ Λ := by
          rcases le_or_gt ‖y‖ 1 with hy1 | hy1
          · have : ‖y‖ ^ (Λ - 1) ≤ 1 :=
              Real.rpow_le_one (norm_nonneg y) hy1 (sub_nonneg.mpr hΛ₁.le)
            linarith [Real.rpow_nonneg (norm_nonneg y) Λ]
          · have : ‖y‖ ^ (Λ - 1) ≤ ‖y‖ ^ Λ :=
              Real.rpow_le_rpow_of_exponent_le hy1.le (by linarith)
            linarith
        have h1_le : 1 ≤ max (‖x‖ ^ (Λ - 1)) 1 := le_max_right _ _
        have hsum_le :
            ‖x‖ ^ (Λ - 1) + ‖y‖ ^ (Λ - 1) ≤ 2 * max (‖x‖ ^ (Λ - 1)) 1 * (1 + ‖y‖ ^ Λ) := by
          calc
            ‖x‖ ^ (Λ - 1) + ‖y‖ ^ (Λ - 1)
                ≤ max (‖x‖ ^ (Λ - 1)) 1 + max (‖x‖ ^ (Λ - 1)) 1 * (1 + ‖y‖ ^ Λ) := by
              refine add_le_add (le_max_left _ _) ?_
              exact hy_le.trans (le_mul_of_one_le_left (by positivity) h1_le)
            _ = max (‖x‖ ^ (Λ - 1)) 1 * (2 + ‖y‖ ^ Λ) := by ring
            _ ≤ max (‖x‖ ^ (Λ - 1)) 1 * (2 * (1 + ‖y‖ ^ Λ)) := by
              gcongr
              linarith [Real.rpow_nonneg (norm_nonneg y) Λ]
            _ = 2 * max (‖x‖ ^ (Λ - 1)) 1 * (1 + ‖y‖ ^ Λ) := by ring
        have h2pow : (2 : ℝ) ^ (Λ - 1) * 2 = 2 ^ Λ := by
          calc
            (2 : ℝ) ^ (Λ - 1) * 2 = (2 : ℝ) ^ (Λ - 1) * (2 : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = (2 : ℝ) ^ ((Λ - 1) + 1) := (Real.rpow_add two_pos _ _).symm
            _ = 2 ^ Λ := by ring
        have hC_ge : Λ * (2 ^ (Λ - 1) * (2 * max (‖x‖ ^ (Λ - 1)) 1)) ≤ C := by
          have hmul : 2 ^ (Λ - 1) * (2 * max (‖x‖ ^ (Λ - 1)) 1) =
              2 ^ Λ * max (‖x‖ ^ (Λ - 1)) 1 := by
            rw [← mul_assoc, h2pow]
          dsimp only [C]
          rw [hmul]
          exact mul_le_mul_of_nonneg_left (le_max_right _ _) hΛ.le
        calc
          Λ * ‖x - y‖ ^ (Λ - 1)
              ≤ Λ * (2 ^ (Λ - 1) * (2 * max (‖x‖ ^ (Λ - 1)) 1 * (1 + ‖y‖ ^ Λ))) := by
            refine mul_le_mul_of_nonneg_left ?_ hΛ.le
            exact htri.trans (mul_le_mul_of_nonneg_left hsum_le (by positivity))
          _ = (Λ * (2 ^ (Λ - 1) * (2 * max (‖x‖ ^ (Λ - 1)) 1))) * (1 + ‖y‖ ^ Λ) := by ring
          _ ≤ C * (1 + ‖y‖ ^ Λ) :=
            mul_le_mul_of_nonneg_right hC_ge (by positivity)
    calc
      ‖(Λ * ‖x - y‖ ^ (Λ - 2) * (v y) ^ (-p₂) * ‖y‖ ^ β) • (x - y)‖
          = ‖(Λ * ‖x - y‖ ^ (Λ - 2) * ((v y) ^ (-p₂) * ‖y‖ ^ β)) • (x - y)‖ := by
        rw [mul_assoc (Λ * ‖x - y‖ ^ (Λ - 2))]
      _ ≤ Λ * ‖x - y‖ ^ (Λ - 1) * ((v y) ^ (-p₂) * ‖y‖ ^ β) :=
        norm_gradient_kernel_le hΛ hvy x y
      _ ≤ (C * (1 + ‖y‖ ^ Λ)) * ((v y) ^ (-p₂) * ‖y‖ ^ β) :=
        mul_le_mul_of_nonneg_right hpow_le hvy
      _ = C * ((1 + ‖y‖ ^ Λ) * (v y) ^ (-p₂) * ‖y‖ ^ β) := by ring
  rw [← integrableOn_univ, ← union_compl_self (Metric.ball x r₀)]
  exact hon_ball.union hon_compl

/-- For $x \neq 0$, the differentiated reversed Stein–Weiss kernel for $u$ is globally Lebesgue
integrable on $\mathbb{R}^n$. -/
theorem IsPositiveSteinWeissSolution.integrable_gradient_kernel_left {n : ℕ}
    {α β p₁ p₂ Λ : ℝ} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsPositiveSteinWeissSolution α β p₁ p₂ Λ u v)
    (hn : 1 ≤ n) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hΛ : 0 < Λ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    Integrable (fun y ↦
      (Λ * ‖x - y‖ ^ (Λ - 2) * (u y) ^ (-p₁) * ‖y‖ ^ α) • (x - y)) volume :=
  h.symm.integrable_gradient_kernel_right hn hp₂ hp₁ hΛ hx

end KernelIntegrability

/-! ### Differentiability on `ℝⁿ \ {0}` and integral gradient formulas (`\label{lem3}`) -/

section AuxiliaryDifferentiability

private lemma hasGradientAt_add {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {f' g' x : EuclideanSpace ℝ (Fin n)}
    (hf : HasGradientAt f f' x) (hg : HasGradientAt g g' x) :
    HasGradientAt (fun z ↦ f z + g z) (f' + g') x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_add]
  exact (hasGradientAt_iff_hasFDerivAt.mp hf).add (hasGradientAt_iff_hasFDerivAt.mp hg)

private lemma hasGradientAt_setIntegral_of_dominated {n : ℕ} {α β p₁ p₂ Λ : ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (h : IsPositiveSteinWeissSolution α β p₁ p₂ Λ u v)
    (hΛ : 0 < Λ) {x₀ : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A)
    {bound : EuclideanSpace ℝ (Fin n) → ℝ} (hbound_int : IntegrableOn bound A volume)
    (hne : ∀ y ∈ A, ∀ x ∈ Metric.ball x₀ r, x ≠ y)
    (hle : ∀ y ∈ A, ∀ x ∈ Metric.ball x₀ r,
      Λ * ‖x - y‖ ^ (Λ - 1) * ((v y) ^ (-p₂) * ‖y‖ ^ β) ≤ bound y) :
    HasGradientAt
      (fun x ↦ ∫ y in A, ‖x - y‖ ^ Λ * (v y) ^ (-p₂) * ‖y‖ ^ β)
      (∫ y in A, (Λ * ‖x₀ - y‖ ^ (Λ - 2) * (v y) ^ (-p₂) * ‖y‖ ^ β) • (x₀ - y)) x₀ := by
  let F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x y ↦ ‖x - y‖ ^ Λ * (v y) ^ (-p₂) * ‖y‖ ^ β
  let F' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      StrongDual ℝ (EuclideanSpace ℝ (Fin n)) :=
    fun x y ↦ (Λ * ‖x - y‖ ^ (Λ - 2) * ((v y) ^ (-p₂) * ‖y‖ ^ β)) • innerSL ℝ (x - y)
  have hF_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (F x) (volume.restrict A) :=
    Eventually.of_forall fun x ↦ (h.integrable_left x).aestronglyMeasurable.restrict
  have hF_int : Integrable (F x₀) (volume.restrict A) :=
    (h.integrable_left x₀).integrableOn
  have hF'_meas : AEStronglyMeasurable (F' x₀) (volume.restrict A) :=
    (aestronglyMeasurable_gradient_fderiv h.memLocLinfty_right.aestronglyMeasurable Λ β p₂
      x₀).restrict
  have h_bound : ∀ᵐ y ∂(volume.restrict A), ∀ x ∈ Metric.ball x₀ r, ‖F' x y‖ ≤ bound y := by
    filter_upwards [ae_restrict_mem hA] with y hy x hx
    have hvy : 0 ≤ (v y) ^ (-p₂) * ‖y‖ ^ β :=
      mul_nonneg (Real.rpow_nonneg (h.nonneg_right y) _) (Real.rpow_nonneg (norm_nonneg y) _)
    exact (norm_gradient_fderiv_le hΛ hvy x y).trans (hle y hy x hx)
  have h_diff : ∀ᵐ y ∂(volume.restrict A), ∀ x ∈ Metric.ball x₀ r,
      HasFDerivAt (F · y) (F' x y) x := by
    filter_upwards [ae_restrict_mem hA] with y hy x hx
    have h1 : HasFDerivAt (fun z ↦ ‖z - y‖ ^ Λ)
        ((Λ * ‖x - y‖ ^ (Λ - 2)) • innerSL ℝ (x - y)) x :=
      hasFDerivAt_norm_sub_rpow_of_ne Λ (hne y hy x hx)
    have h2 : HasFDerivAt (fun z ↦ ‖z - y‖ ^ Λ * ((v y) ^ (-p₂) * ‖y‖ ^ β)) (F' x y) x := by
      simpa only [F', mul_comm ((v y) ^ (-p₂) * ‖y‖ ^ β), smul_smul, mul_assoc] using
        h1.mul_const ((v y) ^ (-p₂) * ‖y‖ ^ β)
    refine h2.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)
    dsimp only [F]; ring
  have hfderiv : HasFDerivAt (fun x ↦ ∫ y in A, F x y) (∫ y in A, F' x₀ y) x₀ :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds x₀ hr)
      hF_meas hF_int hF'_meas h_bound hbound_int h_diff
  rw [hasFDerivAt_iff_hasGradientAt] at hfderiv
  let L : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toLinearMap :=
        { toFun := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
          map_add' := map_add _
          map_smul' := fun c x ↦ by
            rw [map_smulₛₗ, RingHom.id_apply, starRingEnd_apply, star_trivial] }
      cont := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous }
  have hF'_int : Integrable (F' x₀) (volume.restrict A) := by
    refine hbound_int.mono' hF'_meas ?_
    filter_upwards [h_bound] with y hy
    exact hy x₀ (Metric.mem_ball_self hr)
  have heq : L (∫ y in A, F' x₀ y) =
      ∫ y in A, (Λ * ‖x₀ - y‖ ^ (Λ - 2) * (v y) ^ (-p₂) * ‖y‖ ^ β) • (x₀ - y) := by
    rw [← L.integral_comp_comm hF'_int]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    change (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
        ((Λ * ‖x₀ - y‖ ^ (Λ - 2) * ((v y) ^ (-p₂) * ‖y‖ ^ β)) • innerSL ℝ (x₀ - y)) = _
    rw [toDual_symm_smul_innerSL]
    congr 1
    ring
  rwa [← heq]

private lemma hasGradientAt_compl_ball {n : ℕ} {α β p₁ p₂ Λ : ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (h : IsPositiveSteinWeissSolution α β p₁ p₂ Λ u v)
    (hn : 1 ≤ n) (hΛ : 0 < Λ) {x₀ : EuclideanSpace ℝ (Fin n)} :
    let R : ℝ := max 6 (2 * ‖x₀‖ + 1)
    x₀ ≠ 0 →
    HasGradientAt
      (fun x ↦ ∫ y in (Metric.ball 0 R)ᶜ, ‖x - y‖ ^ Λ * (v y) ^ (-p₂) * ‖y‖ ^ β)
      (∫ y in (Metric.ball 0 R)ᶜ,
        (Λ * ‖x₀ - y‖ ^ (Λ - 2) * (v y) ^ (-p₂) * ‖y‖ ^ β) • (x₀ - y)) x₀ := by
  intro R hx₀
  let δ : ℝ := min (1 / 4) (‖x₀‖ / 4)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hR6 : 6 ≤ R := le_max_left _ _
  have hR2x : 2 * ‖x₀‖ < R := by linarith [le_max_right (6 : ℝ) (2 * ‖x₀‖ + 1)]
  let C : ℝ := Λ * max (2 ^ (Λ - 1)) 1
  have hC0 : 0 ≤ C := mul_nonneg hΛ.le (le_trans zero_le_one (le_max_right _ _))
  have hbound_int : IntegrableOn (fun y ↦ C * ((1 + ‖y‖ ^ Λ) * (v y) ^ (-p₂) * ‖y‖ ^ β))
      (Metric.ball 0 R)ᶜ volume :=
    ((h.integrable_one_add_norm_rpow_right hn hΛ).const_mul C).integrableOn
  have hxy_bds : ∀ y ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ,
      ∀ x ∈ Metric.ball x₀ δ, 9 / 4 ≤ ‖x - y‖ ∧ ‖x - y‖ ≤ 2 * ‖y‖ := by
    intro y hy x hx
    have hyR : R ≤ ‖y‖ := by
      simpa [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right] using hy
    have hdx : ‖x - x₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hx
    have hx_le : ‖x‖ ≤ 5 / 4 * ‖x₀‖ := by
      have htri : ‖x‖ ≤ ‖x₀‖ + ‖x - x₀‖ := by
        calc
          ‖x‖ = ‖x₀ + (x - x₀)‖ := by rw [add_sub_cancel]
          _ ≤ ‖x₀‖ + ‖x - x₀‖ := norm_add_le _ _
      linarith [min_le_right (1 / 4 : ℝ) (‖x₀‖ / 4)]
    have hx_y : ‖x‖ ≤ 5 / 8 * ‖y‖ := by linarith
    have hlo : 3 / 8 * ‖y‖ ≤ ‖x - y‖ := by
      linarith [norm_sub_norm_le y x, norm_sub_rev x y]
    have hhi : ‖x - y‖ ≤ 2 * ‖y‖ := by
      have htri : ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
      linarith
    exact ⟨by linarith, hhi⟩
  refine hasGradientAt_setIntegral_of_dominated h hΛ hδ measurableSet_ball.compl hbound_int
    (fun y hy x hx ↦ ?_) (fun y hy x hx ↦ ?_)
  · exact sub_ne_zero.mp (norm_pos_iff.mp (by linarith [(hxy_bds y hy x hx).1]))
  · obtain ⟨hlo, hhi⟩ := hxy_bds y hy x hx
    have hyR : R ≤ ‖y‖ := by
      simpa [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right] using hy
    have hvy : 0 ≤ (v y) ^ (-p₂) * ‖y‖ ^ β :=
      mul_nonneg (Real.rpow_nonneg (h.nonneg_right y) _) (Real.rpow_nonneg (norm_nonneg y) _)
    have hpow : Λ * ‖x - y‖ ^ (Λ - 1) ≤ C * (1 + ‖y‖ ^ Λ) := by
      rcases le_or_gt Λ 1 with hΛ₁ | hΛ₁
      · have h1 : ‖x - y‖ ^ (Λ - 1) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (sub_nonpos.mpr hΛ₁)
        have h1y : 1 ≤ 1 + ‖y‖ ^ Λ := le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg y) Λ)
        calc
          Λ * ‖x - y‖ ^ (Λ - 1) ≤ Λ * 1 := mul_le_mul_of_nonneg_left h1 hΛ.le
          _ ≤ C * 1 := by
            dsimp only [C]
            rw [mul_one, mul_one]
            exact (mul_le_mul_of_nonneg_left (le_max_right (2 ^ (Λ - 1)) 1) hΛ.le).trans_eq'
              (mul_one Λ)
          _ ≤ C * (1 + ‖y‖ ^ Λ) := mul_le_mul_of_nonneg_left h1y hC0
      · have hsub : 0 ≤ Λ - 1 := sub_nonneg.mpr hΛ₁.le
        have h1 : ‖x - y‖ ^ (Λ - 1) ≤ 2 ^ (Λ - 1) * ‖y‖ ^ (Λ - 1) := by
          rw [← Real.mul_rpow zero_le_two (norm_nonneg y)]
          exact Real.rpow_le_rpow (norm_nonneg _) hhi hsub
        have hy_le : ‖y‖ ^ (Λ - 1) ≤ 1 + ‖y‖ ^ Λ := by
          have hy1 : 1 ≤ ‖y‖ := by linarith
          have : ‖y‖ ^ (Λ - 1) ≤ ‖y‖ ^ Λ :=
            Real.rpow_le_rpow_of_exponent_le hy1 (by linarith)
          linarith
        calc
          Λ * ‖x - y‖ ^ (Λ - 1) ≤ Λ * (2 ^ (Λ - 1) * (1 + ‖y‖ ^ Λ)) :=
            mul_le_mul_of_nonneg_left
              (h1.trans (mul_le_mul_of_nonneg_left hy_le (by positivity))) hΛ.le
          _ = (Λ * 2 ^ (Λ - 1)) * (1 + ‖y‖ ^ Λ) := by ring
          _ ≤ C * (1 + ‖y‖ ^ Λ) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact mul_le_mul_of_nonneg_left (le_max_left _ _) hΛ.le
    calc
      Λ * ‖x - y‖ ^ (Λ - 1) * ((v y) ^ (-p₂) * ‖y‖ ^ β)
          ≤ (C * (1 + ‖y‖ ^ Λ)) * ((v y) ^ (-p₂) * ‖y‖ ^ β) :=
        mul_le_mul_of_nonneg_right hpow hvy
      _ = C * ((1 + ‖y‖ ^ Λ) * (v y) ^ (-p₂) * ‖y‖ ^ β) := by ring

private lemma hasGradientAt_ball {n : ℕ} {α β p₁ p₂ Λ : ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (h : IsPositiveSteinWeissSolution α β p₁ p₂ Λ u v)
    (hn : 1 ≤ n) (hΛ : 0 < Λ) {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ≠ 0) :
    let δ : ℝ := min (1 / 4) (‖x₀‖ / 4)
    HasGradientAt
      (fun x ↦ ∫ y in Metric.ball 0 δ, ‖x - y‖ ^ Λ * (v y) ^ (-p₂) * ‖y‖ ^ β)
      (∫ y in Metric.ball 0 δ,
        (Λ * ‖x₀ - y‖ ^ (Λ - 2) * (v y) ^ (-p₂) * ‖y‖ ^ β) • (x₀ - y)) x₀ := by
  intro δ
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le : δ ≤ ‖x₀‖ / 4 := min_le_right _ _
  let C : ℝ := Λ * max ((‖x₀‖ / 2) ^ (Λ - 1)) ((3 / 2 * ‖x₀‖) ^ (Λ - 1))
  have hbound_int : IntegrableOn (fun y ↦ C * ((v y) ^ (-p₂) * ‖y‖ ^ β))
      (Metric.ball 0 δ) volume :=
    ((h.integrable_rpow_mul_norm_rpow_right hn hΛ).const_mul C).integrableOn
  have hxy_bds : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) δ,
      ∀ x ∈ Metric.ball x₀ δ, ‖x₀‖ / 2 ≤ ‖x - y‖ ∧ ‖x - y‖ ≤ 3 / 2 * ‖x₀‖ := by
    intro y hy x hx
    have hyδ : ‖y‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hy
    have hdx : ‖x - x₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hx
    have hlo : ‖x₀‖ / 2 ≤ ‖x - y‖ := by
      have htri : ‖x₀‖ ≤ ‖x - y‖ + ‖x - x₀‖ + ‖y‖ := by
        calc
          ‖x₀‖ = ‖(x - y) - (x - x₀) + y‖ := by rw [sub_sub_sub_cancel_left, sub_add_cancel]
          _ ≤ ‖(x - y) - (x - x₀)‖ + ‖y‖ := norm_add_le _ _
          _ ≤ ‖x - y‖ + ‖x - x₀‖ + ‖y‖ := by linarith [norm_sub_le (x - y) (x - x₀)]
      linarith
    have hhi : ‖x - y‖ ≤ 3 / 2 * ‖x₀‖ := by
      have htri : ‖x - y‖ ≤ ‖x₀‖ + ‖x - x₀‖ + ‖y‖ := by
        calc
          ‖x - y‖ = ‖x₀ + (x - x₀) - y‖ := by rw [add_sub_cancel]
          _ ≤ ‖x₀ + (x - x₀)‖ + ‖y‖ := norm_sub_le _ _
          _ ≤ ‖x₀‖ + ‖x - x₀‖ + ‖y‖ := by linarith [norm_add_le x₀ (x - x₀)]
      linarith
    exact ⟨hlo, hhi⟩
  refine hasGradientAt_setIntegral_of_dominated h hΛ hδ measurableSet_ball hbound_int
    (fun y hy x hx ↦ ?_) (fun y hy x hx ↦ ?_)
  · exact sub_ne_zero.mp (norm_pos_iff.mp (lt_of_lt_of_le (half_pos (norm_pos_iff.mpr hx₀))
      (hxy_bds y hy x hx).1))
  · obtain ⟨hlo, hhi⟩ := hxy_bds y hy x hx
    have hvy : 0 ≤ (v y) ^ (-p₂) * ‖y‖ ^ β :=
      mul_nonneg (Real.rpow_nonneg (h.nonneg_right y) _) (Real.rpow_nonneg (norm_nonneg y) _)
    have hpow : ‖x - y‖ ^ (Λ - 1) ≤ max ((‖x₀‖ / 2) ^ (Λ - 1)) ((3 / 2 * ‖x₀‖) ^ (Λ - 1)) := by
      rcases le_or_gt Λ 1 with hΛ₁ | hΛ₁
      · exact (Real.rpow_le_rpow_of_nonpos (half_pos (norm_pos_iff.mpr hx₀)) hlo
          (sub_nonpos.mpr hΛ₁)).trans (le_max_left _ _)
      · exact (Real.rpow_le_rpow (norm_nonneg _) hhi (sub_nonneg.mpr hΛ₁.le)).trans
          (le_max_right _ _)
    calc
      Λ * ‖x - y‖ ^ (Λ - 1) * ((v y) ^ (-p₂) * ‖y‖ ^ β)
          ≤ (Λ * max ((‖x₀‖ / 2) ^ (Λ - 1)) ((3 / 2 * ‖x₀‖) ^ (Λ - 1))) *
              ((v y) ^ (-p₂) * ‖y‖ ^ β) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hΛ.le) hvy
      _ = C * ((v y) ^ (-p₂) * ‖y‖ ^ β) := rfl

private lemma hasGradientAt_annulus_of_one_lt {n : ℕ} {α β p₁ p₂ Λ : ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (h : IsPositiveSteinWeissSolution α β p₁ p₂ Λ u v)
    (hn : 1 ≤ n) (hΛ₁ : 1 < Λ) {x₀ : EuclideanSpace ℝ (Fin n)} (R δ : ℝ) :
    let S : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball 0 R \ Metric.ball 0 δ
    HasGradientAt
      (fun x ↦ ∫ y in S, ‖x - y‖ ^ Λ * (v y) ^ (-p₂) * ‖y‖ ^ β)
      (∫ y in S, (Λ * ‖x₀ - y‖ ^ (Λ - 2) * (v y) ^ (-p₂) * ‖y‖ ^ β) • (x₀ - y)) x₀ := by
  intro S
  have hΛ : 0 < Λ := zero_lt_one.trans hΛ₁
  have hS : MeasurableSet S := measurableSet_ball.diff measurableSet_ball
  let R₀ : ℝ := max R 0
  let C : ℝ := Λ * (‖x₀‖ + 1 + R₀) ^ (Λ - 1)
  let F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x y ↦ ‖x - y‖ ^ Λ * (v y) ^ (-p₂) * ‖y‖ ^ β
  let F' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      StrongDual ℝ (EuclideanSpace ℝ (Fin n)) :=
    fun x y ↦ (Λ * ‖x - y‖ ^ (Λ - 2) * ((v y) ^ (-p₂) * ‖y‖ ^ β)) • innerSL ℝ (x - y)
  have hF_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (F x) (volume.restrict S) :=
    Eventually.of_forall fun x ↦ (h.integrable_left x).aestronglyMeasurable.restrict
  have hF_int : Integrable (F x₀) (volume.restrict S) :=
    (h.integrable_left x₀).integrableOn
  have hF'_meas : AEStronglyMeasurable (F' x₀) (volume.restrict S) :=
    (aestronglyMeasurable_gradient_fderiv h.memLocLinfty_right.aestronglyMeasurable Λ β p₂
      x₀).restrict
  have hbound_int : Integrable (fun y ↦ C * ((v y) ^ (-p₂) * ‖y‖ ^ β)) (volume.restrict S) :=
    ((h.integrable_rpow_mul_norm_rpow_right hn hΛ).const_mul C).integrableOn
  have h_bound : ∀ᵐ y ∂(volume.restrict S),
      ∀ x ∈ Metric.ball x₀ 1, ‖F' x y‖ ≤ C * ((v y) ^ (-p₂) * ‖y‖ ^ β) := by
    filter_upwards [ae_restrict_mem hS] with y hy x hx
    have hyR : ‖y‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hy.1
    have hdx : ‖x - x₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hx
    have hxy_le : ‖x - y‖ ≤ ‖x₀‖ + 1 + R₀ := by
      have htri : ‖x - y‖ ≤ ‖x₀‖ + ‖x - x₀‖ + ‖y‖ := by
        calc
          ‖x - y‖ = ‖x₀ + (x - x₀) - y‖ := by rw [add_sub_cancel]
          _ ≤ ‖x₀ + (x - x₀)‖ + ‖y‖ := norm_sub_le _ _
          _ ≤ ‖x₀‖ + ‖x - x₀‖ + ‖y‖ := by linarith [norm_add_le x₀ (x - x₀)]
      linarith [le_max_left R 0]
    have hvy : 0 ≤ (v y) ^ (-p₂) * ‖y‖ ^ β :=
      mul_nonneg (Real.rpow_nonneg (h.nonneg_right y) _) (Real.rpow_nonneg (norm_nonneg y) _)
    have hpow : ‖x - y‖ ^ (Λ - 1) ≤ (‖x₀‖ + 1 + R₀) ^ (Λ - 1) :=
      Real.rpow_le_rpow (norm_nonneg _) hxy_le (sub_nonneg.mpr hΛ₁.le)
    calc
      ‖F' x y‖ ≤ Λ * ‖x - y‖ ^ (Λ - 1) * ((v y) ^ (-p₂) * ‖y‖ ^ β) :=
        norm_gradient_fderiv_le hΛ hvy x y
      _ ≤ (Λ * (‖x₀‖ + 1 + R₀) ^ (Λ - 1)) * ((v y) ^ (-p₂) * ‖y‖ ^ β) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hΛ.le) hvy
      _ = C * ((v y) ^ (-p₂) * ‖y‖ ^ β) := rfl
  have h_diff : ∀ᵐ y ∂(volume.restrict S), ∀ x ∈ Metric.ball x₀ 1,
      HasFDerivAt (F · y) (F' x y) x := by
    filter_upwards with y x _
    have hshift : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ z - y)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) x :=
      (hasFDerivAt_id x).sub_const y
    have h1 : HasFDerivAt (fun z ↦ ‖z - y‖ ^ Λ)
        ((Λ * ‖x - y‖ ^ (Λ - 2)) • innerSL ℝ (x - y)) x := by
      simpa [Function.comp_def] using (hasFDerivAt_norm_rpow (x - y) hΛ₁).comp x hshift
    have h2 : HasFDerivAt (fun z ↦ ‖z - y‖ ^ Λ * ((v y) ^ (-p₂) * ‖y‖ ^ β)) (F' x y) x := by
      simpa only [F', mul_comm ((v y) ^ (-p₂) * ‖y‖ ^ β), smul_smul, mul_assoc] using
        h1.mul_const ((v y) ^ (-p₂) * ‖y‖ ^ β)
    refine h2.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)
    dsimp only [F]; ring
  have hfderiv : HasFDerivAt (fun x ↦ ∫ y in S, F x y) (∫ y in S, F' x₀ y) x₀ :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds x₀ one_pos)
      hF_meas hF_int hF'_meas h_bound hbound_int h_diff
  rw [hasFDerivAt_iff_hasGradientAt] at hfderiv
  let L : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toLinearMap :=
        { toFun := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
          map_add' := map_add _
          map_smul' := fun c x ↦ by
            rw [map_smulₛₗ, RingHom.id_apply, starRingEnd_apply, star_trivial] }
      cont := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous }
  have hF'_int : Integrable (F' x₀) (volume.restrict S) := by
    refine hbound_int.mono' hF'_meas ?_
    filter_upwards [h_bound] with y hy
    exact hy x₀ (Metric.mem_ball_self one_pos)
  have heq : L (∫ y in S, F' x₀ y) =
      ∫ y in S, (Λ * ‖x₀ - y‖ ^ (Λ - 2) * (v y) ^ (-p₂) * ‖y‖ ^ β) • (x₀ - y) := by
    rw [← L.integral_comp_comm hF'_int]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    change (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
        ((Λ * ‖x₀ - y‖ ^ (Λ - 2) * ((v y) ^ (-p₂) * ‖y‖ ^ β)) • innerSL ℝ (x₀ - y)) = _
    rw [toDual_symm_smul_innerSL]
    congr 1
    ring
  rwa [← heq]

private lemma norm_sub_rpow_sub_le_of_le_one {n : ℕ} {Λ : ℝ} (hΛ₀ : 0 < Λ) (hΛ₁ : Λ ≤ 1)
    (x x₀ y : EuclideanSpace ℝ (Fin n)) :
    |‖x - y‖ ^ Λ - ‖x₀ - y‖ ^ Λ| ≤ ‖x - x₀‖ ^ Λ := by
  have h1 : ‖x - y‖ ^ Λ ≤ ‖x - x₀‖ ^ Λ + ‖x₀ - y‖ ^ Λ := by
    have htri : ‖x - y‖ ≤ ‖x - x₀‖ + ‖x₀ - y‖ := by
      calc
        ‖x - y‖ = ‖(x - x₀) + (x₀ - y)‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖x - x₀‖ + ‖x₀ - y‖ := norm_add_le _ _
    exact (Real.rpow_le_rpow (norm_nonneg _) htri hΛ₀.le).trans
      (Real.rpow_add_le_add_rpow (norm_nonneg _) (norm_nonneg _) hΛ₀.le hΛ₁)
  have h2 : ‖x₀ - y‖ ^ Λ ≤ ‖x - x₀‖ ^ Λ + ‖x - y‖ ^ Λ := by
    have htri : ‖x₀ - y‖ ≤ ‖x - x₀‖ + ‖x - y‖ := by
      calc
        ‖x₀ - y‖ = ‖(x - y) - (x - x₀)‖ := by rw [sub_sub_sub_cancel_left]
        _ ≤ ‖x - y‖ + ‖x - x₀‖ := norm_sub_le _ _
        _ = ‖x - x₀‖ + ‖x - y‖ := add_comm _ _
    exact (Real.rpow_le_rpow (norm_nonneg _) htri hΛ₀.le).trans
      (Real.rpow_add_le_add_rpow (norm_nonneg _) (norm_nonneg _) hΛ₀.le hΛ₁)
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

private lemma hasGradientAt_annulus_of_le_one {n : ℕ} {α β p₁ p₂ Λ : ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (h : IsPositiveSteinWeissSolution α β p₁ p₂ Λ u v)
    (hn : 1 ≤ n) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hΛ : 0 < Λ) (hΛ₁ : Λ ≤ 1)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ≠ 0) {R δ : ℝ} (hδ : 0 < δ) :
    let S : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball 0 R \ Metric.ball 0 δ
    HasGradientAt
      (fun x ↦ ∫ y in S, ‖x - y‖ ^ Λ * (v y) ^ (-p₂) * ‖y‖ ^ β)
      (∫ y in S, (Λ * ‖x₀ - y‖ ^ (Λ - 2) * (v y) ^ (-p₂) * ‖y‖ ^ β) • (x₀ - y)) x₀ := by
  intro S
  have hS : MeasurableSet S := measurableSet_ball.diff measurableSet_ball
  let T₃ : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x ↦ ∫ y in S, ‖x - y‖ ^ Λ * (v y) ^ (-p₂) * ‖y‖ ^ β
  let g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun y ↦ (Λ * ‖x₀ - y‖ ^ (Λ - 2) * (v y) ^ (-p₂) * ‖y‖ ^ β) • (x₀ - y)
  let G₃ : EuclideanSpace ℝ (Fin n) := ∫ y in S, g y
  have hg_int : Integrable g (volume.restrict S) :=
    (h.integrable_gradient_kernel_right hn hp₁ hp₂ hΛ hx₀).integrableOn
  obtain ⟨M, hM, hM_le⟩ :=
    exists_rpow_mul_norm_rpow_bound_on_annulus h hn hp₁ hp₂ hΛ hδ (r₂ := R)
  have hM_S : ∀ y ∈ S, (v y) ^ (-p₂) * ‖y‖ ^ β ≤ M := by
    intro y hy
    have hy_lo : δ ≤ ‖y‖ := by
      simpa [Metric.mem_ball, dist_zero_right] using hy.2
    have hy_hi : ‖y‖ ≤ R :=
      (by simpa [Metric.mem_ball, dist_zero_right] using hy.1 : ‖y‖ < R).le
    exact hM_le y hy_lo hy_hi
  have hfin : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) < Λ - 1 := by
    rw [finrank_euclideanSpace_fin]
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hnΛ : 0 < (n : ℝ) + Λ - 1 := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  let E_err : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x y ↦
      (‖x - y‖ ^ Λ - ‖x₀ - y‖ ^ Λ) * ((v y) ^ (-p₂) * ‖y‖ ^ β) - ⟪g y, x - x₀⟫_ℝ
  have h_err_int : ∀ x, Integrable (E_err x) (volume.restrict S) := by
    intro x
    have h1 : Integrable (fun y ↦ ‖x - y‖ ^ Λ * ((v y) ^ (-p₂) * ‖y‖ ^ β))
        (volume.restrict S) :=
      (h.integrable_left x).integrableOn.congr (Eventually.of_forall fun y ↦ mul_assoc _ _ _)
    have h2 : Integrable (fun y ↦ ‖x₀ - y‖ ^ Λ * ((v y) ^ (-p₂) * ‖y‖ ^ β))
        (volume.restrict S) :=
      (h.integrable_left x₀).integrableOn.congr (Eventually.of_forall fun y ↦ mul_assoc _ _ _)
    have h3 : Integrable (fun y ↦ ⟪g y, x - x₀⟫_ℝ) (volume.restrict S) := by
      simpa only [innerSL_apply_apply, real_inner_comm (x - x₀)] using
        (innerSL ℝ (x - x₀)).integrable_comp hg_int
    refine ((h1.sub h2).sub h3).congr (Eventually.of_forall fun y ↦ ?_)
    dsimp only [E_err]
    simp only [Pi.sub_apply]
    ring
  have h_diff_eq : ∀ x, T₃ x - T₃ x₀ - ⟪G₃, x - x₀⟫_ℝ = ∫ y in S, E_err x y := by
    intro x
    have hinner_eq : ⟪G₃, x - x₀⟫_ℝ = ∫ y in S, ⟪g y, x - x₀⟫_ℝ := by
      simpa only [innerSL_apply_apply, real_inner_comm (x - x₀)] using
        ((innerSL ℝ (x - x₀)).integral_comp_comm hg_int).symm
    have h1 : Integrable (fun y ↦ ‖x - y‖ ^ Λ * ((v y) ^ (-p₂) * ‖y‖ ^ β))
        (volume.restrict S) :=
      (h.integrable_left x).integrableOn.congr (Eventually.of_forall fun y ↦ mul_assoc _ _ _)
    have h2 : Integrable (fun y ↦ ‖x₀ - y‖ ^ Λ * ((v y) ^ (-p₂) * ‖y‖ ^ β))
        (volume.restrict S) :=
      (h.integrable_left x₀).integrableOn.congr (Eventually.of_forall fun y ↦ mul_assoc _ _ _)
    have h3 : Integrable (fun y ↦ ⟪g y, x - x₀⟫_ℝ) (volume.restrict S) := by
      simpa only [innerSL_apply_apply, real_inner_comm (x - x₀)] using
        (innerSL ℝ (x - x₀)).integrable_comp hg_int
    have hT₃_eq : ∀ z, T₃ z = ∫ y in S, ‖z - y‖ ^ Λ * ((v y) ^ (-p₂) * ‖y‖ ^ β) := fun z ↦
      integral_congr_ae (Eventually.of_forall fun y ↦ mul_assoc _ _ _)
    have h12 : Integrable (fun y ↦ ‖x - y‖ ^ Λ * ((v y) ^ (-p₂) * ‖y‖ ^ β) -
        ‖x₀ - y‖ ^ Λ * ((v y) ^ (-p₂) * ‖y‖ ^ β)) (volume.restrict S) := h1.sub h2
    rw [hT₃_eq x, hT₃_eq x₀, hinner_eq, ← integral_sub h1 h2, ← integral_sub h12 h3]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only [E_err]
    ring
  let V₁ : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  let C_near : ℝ := M * 2 ^ n * V₁ + Λ * M * n * V₁ * 2 ^ ((n : ℝ) + Λ - 1) / ((n : ℝ) + Λ - 1)
  let C_far : ℝ := Λ * (2 ^ (1 - Λ) + 1) * M
  let F_far : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x y ↦
      (Metric.ball x₀ (2 * ‖x - x₀‖))ᶜ.indicator (fun y ↦ ‖x - x₀‖⁻¹ * |E_err x y|) y
  have h_near_bd : ∀ x, x ≠ x₀ →
      ‖x - x₀‖⁻¹ * ∫ y in S ∩ Metric.ball x₀ (2 * ‖x - x₀‖), |E_err x y| ≤
        C_near * ‖x - x₀‖ ^ ((n : ℝ) + Λ - 1) := by
    intro x hx
    let r : ℝ := ‖x - x₀‖
    have hr : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
    let B := Metric.ball x₀ (2 * r)
    have h_dom_int : IntegrableOn (fun y ↦ r ^ Λ * M + Λ * M * r * ‖x₀ - y‖ ^ (Λ - 1)) B volume :=
      (integrableOn_const measure_ball_lt_top.ne).add
        ((TauCeti.integrableOn_norm_sub_rpow_ball (mu := volume) hfin x₀
          (R := 2 * r)).const_mul _)
    have hS1_le : ∫ y in S ∩ B, |E_err x y| ≤
        ∫ y in S ∩ B, (r ^ Λ * M + Λ * M * r * ‖x₀ - y‖ ^ (Λ - 1)) := by
      refine setIntegral_mono_ae_restrict
        (IntegrableOn.mono_set (h_err_int x).norm inter_subset_left)
        (h_dom_int.mono_set inter_subset_right) ?_
      filter_upwards [ae_restrict_mem (hS.inter measurableSet_ball)] with y hy
      have hvy : 0 ≤ (v y) ^ (-p₂) * ‖y‖ ^ β :=
        mul_nonneg (Real.rpow_nonneg (h.nonneg_right y) _) (Real.rpow_nonneg (norm_nonneg y) _)
      have hvyM : (v y) ^ (-p₂) * ‖y‖ ^ β ≤ M := hM_S y hy.1
      have h1 : |‖x - y‖ ^ Λ - ‖x₀ - y‖ ^ Λ| * ((v y) ^ (-p₂) * ‖y‖ ^ β) ≤ r ^ Λ * M :=
        mul_le_mul (norm_sub_rpow_sub_le_of_le_one hΛ hΛ₁ x x₀ y) hvyM hvy (by positivity)
      have h2 : |⟪g y, x - x₀⟫_ℝ| ≤ Λ * M * r * ‖x₀ - y‖ ^ (Λ - 1) := by
        calc
          |⟪g y, x - x₀⟫_ℝ| ≤ ‖g y‖ * r := abs_real_inner_le_norm (g y) (x - x₀)
          _ ≤ (Λ * ‖x₀ - y‖ ^ (Λ - 1) * ((v y) ^ (-p₂) * ‖y‖ ^ β)) * r := by
            refine mul_le_mul_of_nonneg_right ?_ hr.le
            simpa only [g, mul_assoc] using norm_gradient_kernel_le hΛ hvy x₀ y
          _ ≤ (Λ * ‖x₀ - y‖ ^ (Λ - 1) * M) * r := by
            gcongr
          _ = Λ * M * r * ‖x₀ - y‖ ^ (Λ - 1) := by ring
      calc
        |E_err x y| ≤ |(‖x - y‖ ^ Λ - ‖x₀ - y‖ ^ Λ) * ((v y) ^ (-p₂) * ‖y‖ ^ β)| +
            |⟪g y, x - x₀⟫_ℝ| := abs_sub _ _
        _ = |‖x - y‖ ^ Λ - ‖x₀ - y‖ ^ Λ| * ((v y) ^ (-p₂) * ‖y‖ ^ β) + |⟪g y, x - x₀⟫_ℝ| := by
          rw [abs_mul, abs_of_nonneg hvy]
        _ ≤ r ^ Λ * M + Λ * M * r * ‖x₀ - y‖ ^ (Λ - 1) := add_le_add h1 h2
    have hB_le : ∫ y in S ∩ B, (r ^ Λ * M + Λ * M * r * ‖x₀ - y‖ ^ (Λ - 1)) ≤
        ∫ y in B, (r ^ Λ * M + Λ * M * r * ‖x₀ - y‖ ^ (Λ - 1)) :=
      setIntegral_mono_set h_dom_int
        (Eventually.of_forall fun y ↦ by positivity) inter_subset_right.eventuallySubset
    have hB_val : ∫ y in B, (r ^ Λ * M + Λ * M * r * ‖x₀ - y‖ ^ (Λ - 1)) =
        (2 * r) ^ n * V₁ * (r ^ Λ * M) +
          Λ * M * r * (n * V₁ * ((2 * r) ^ ((n : ℝ) + Λ - 1) / ((n : ℝ) + Λ - 1))) := by
      have hi1 : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin n) ↦ r ^ Λ * M) B volume :=
        integrableOn_const measure_ball_lt_top.ne
      have hi2 : IntegrableOn (fun y ↦ Λ * M * r * ‖x₀ - y‖ ^ (Λ - 1)) B volume :=
        (TauCeti.integrableOn_norm_sub_rpow_ball (mu := volume) hfin x₀ (R := 2 * r)).const_mul _
      rw [integral_add hi1 hi2, setIntegral_const, smul_eq_mul, integral_const_mul,
        volume.addHaar_real_ball_of_pos x₀ (by positivity : 0 < 2 * r),
        finrank_euclideanSpace_fin,
        TauCeti.integral_norm_sub_rpow_ball (mu := volume) hfin (by positivity : 0 ≤ 2 * r) x₀,
        finrank_euclideanSpace_fin]
      dsimp only [V₁]
      ring
    have hscale : r⁻¹ * ((2 * r) ^ n * V₁ * (r ^ Λ * M) +
        Λ * M * r * (n * V₁ * ((2 * r) ^ ((n : ℝ) + Λ - 1) / ((n : ℝ) + Λ - 1)))) =
        C_near * r ^ ((n : ℝ) + Λ - 1) := by
      have hr1 : r⁻¹ * ((2 * r) ^ n * (r ^ Λ)) = 2 ^ n * r ^ ((n : ℝ) + Λ - 1) := by
        calc
          r⁻¹ * ((2 * r) ^ n * r ^ Λ) = 2 ^ n * (r⁻¹ * (r ^ (n : ℝ) * r ^ Λ)) := by
            rw [mul_pow, Real.rpow_natCast]; ring
          _ = 2 ^ n * (r ^ (-1 : ℝ) * r ^ ((n : ℝ) + Λ)) := by
            rw [Real.rpow_neg_one, Real.rpow_add hr]
          _ = 2 ^ n * r ^ ((n : ℝ) + Λ - 1) := by
            rw [← Real.rpow_add hr, show (-1 : ℝ) + (n + Λ) = n + Λ - 1 by ring]
      have hr2 : r⁻¹ * (r * (2 * r) ^ ((n : ℝ) + Λ - 1)) =
          2 ^ ((n : ℝ) + Λ - 1) * r ^ ((n : ℝ) + Λ - 1) := by
        rw [← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul,
          Real.mul_rpow zero_le_two hr.le]
      dsimp only [C_near]
      calc
        r⁻¹ * ((2 * r) ^ n * V₁ * (r ^ Λ * M) +
            Λ * M * r * (n * V₁ * ((2 * r) ^ ((n : ℝ) + Λ - 1) / ((n : ℝ) + Λ - 1))))
            = M * V₁ * (r⁻¹ * ((2 * r) ^ n * r ^ Λ)) +
                Λ * M * n * V₁ / ((n : ℝ) + Λ - 1) *
                  (r⁻¹ * (r * (2 * r) ^ ((n : ℝ) + Λ - 1))) := by ring
        _ = M * V₁ * (2 ^ n * r ^ ((n : ℝ) + Λ - 1)) +
              Λ * M * n * V₁ / ((n : ℝ) + Λ - 1) *
                (2 ^ ((n : ℝ) + Λ - 1) * r ^ ((n : ℝ) + Λ - 1)) := by rw [hr1, hr2]
        _ = (M * 2 ^ n * V₁ + Λ * M * n * V₁ * 2 ^ ((n : ℝ) + Λ - 1) / ((n : ℝ) + Λ - 1)) *
              r ^ ((n : ℝ) + Λ - 1) := by ring
    calc
      r⁻¹ * ∫ y in S ∩ B, |E_err x y|
          ≤ r⁻¹ * ∫ y in B, (r ^ Λ * M + Λ * M * r * ‖x₀ - y‖ ^ (Λ - 1)) :=
        mul_le_mul_of_nonneg_left (hS1_le.trans hB_le) (inv_nonneg.mpr hr.le)
      _ = C_near * r ^ ((n : ℝ) + Λ - 1) := by rw [hB_val, hscale]
  have h_far_bound : ∀ x, ∀ y ∈ S, F_far x y ≤ C_far * ‖x₀ - y‖ ^ (Λ - 1) := by
    intro x y hy
    dsimp only [F_far]
    by_cases hyB : y ∈ Metric.ball x₀ (2 * ‖x - x₀‖)
    · rw [indicator_of_notMem (notMem_compl_iff.mpr hyB)]
      exact mul_nonneg (by positivity) (Real.rpow_nonneg (norm_nonneg _) _)
    · rw [indicator_of_mem hyB]
      rcases eq_or_ne x x₀ with rfl | hxx₀
      · simp only [sub_self, norm_zero, inv_zero, zero_mul]
        exact mul_nonneg (by positivity) (Real.rpow_nonneg (norm_nonneg _) _)
      · have hr : 0 < ‖x - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxx₀)
        have hy_ge : 2 * ‖x - x₀‖ ≤ ‖x₀ - y‖ := by
          have : 2 * ‖x - x₀‖ ≤ dist y x₀ := not_lt.mp (by simpa [Metric.mem_ball] using hyB)
          simpa [dist_eq_norm, norm_sub_rev] using this
        have hxy0_pos : 0 < ‖x₀ - y‖ := lt_of_lt_of_le (by positivity) hy_ge
        have hmvt : |‖x - y‖ ^ Λ - ‖x₀ - y‖ ^ Λ| ≤
            Λ * 2 ^ (1 - Λ) * ‖x₀ - y‖ ^ (Λ - 1) * ‖x - x₀‖ := by
          let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ ‖z - y‖ ^ Λ
          let φ' : EuclideanSpace ℝ (Fin n) → StrongDual ℝ (EuclideanSpace ℝ (Fin n)) :=
            fun z ↦ (Λ * ‖z - y‖ ^ (Λ - 2)) • innerSL ℝ (z - y)
          have hball_seg : ∀ z ∈ Metric.closedBall x₀ ‖x - x₀‖,
              HasFDerivWithinAt φ (φ' z) (Metric.closedBall x₀ ‖x - x₀‖) z ∧
                ‖φ' z‖ ≤ Λ * 2 ^ (1 - Λ) * ‖x₀ - y‖ ^ (Λ - 1) := by
            intro z hz
            have hz_le : ‖z - x₀‖ ≤ ‖x - x₀‖ := by
              simpa [Metric.mem_closedBall, dist_eq_norm] using hz
            have hzy_lo : (1 / 2 : ℝ) * ‖x₀ - y‖ ≤ ‖z - y‖ := by
              have htri : ‖x₀ - y‖ ≤ ‖z - y‖ + ‖z - x₀‖ := by
                calc
                  ‖x₀ - y‖ = ‖(z - y) - (z - x₀)‖ := by congr 1; abel
                  _ ≤ ‖z - y‖ + ‖z - x₀‖ := norm_sub_le _ _
              linarith
            have hzy_ne : z ≠ y :=
              sub_ne_zero.mp (norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hzy_lo))
            refine ⟨(hasFDerivAt_norm_sub_rpow_of_ne Λ hzy_ne).hasFDerivWithinAt, ?_⟩
            have hnorm_φ' : ‖φ' z‖ = Λ * ‖z - y‖ ^ (Λ - 1) := by
              dsimp only [φ']
              rw [norm_smul, innerSL_apply_norm, Real.norm_of_nonneg
                (mul_nonneg hΛ.le (Real.rpow_nonneg (norm_nonneg _) _))]
              have hzy_pos : 0 < ‖z - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzy_ne)
              calc
                Λ * ‖z - y‖ ^ (Λ - 2) * ‖z - y‖
                    = Λ * (‖z - y‖ ^ (Λ - 2) * ‖z - y‖ ^ (1 : ℝ)) := by
                  rw [Real.rpow_one]; ring
                _ = Λ * ‖z - y‖ ^ (Λ - 1) := by
                  rw [← Real.rpow_add hzy_pos, show (Λ - 2) + 1 = Λ - 1 by ring]
            have hpow_le : ‖z - y‖ ^ (Λ - 1) ≤ 2 ^ (1 - Λ) * ‖x₀ - y‖ ^ (Λ - 1) := by
              have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hzy_lo (sub_nonpos.mpr hΛ₁)
              rw [Real.mul_rpow (by norm_num) hxy0_pos.le] at h1
              have hhalf : (1 / 2 : ℝ) ^ (Λ - 1) = 2 ^ (1 - Λ) := by
                rw [one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two,
                  show -(Λ - 1) = 1 - Λ by ring]
              rwa [hhalf] at h1
            rw [hnorm_φ']
            exact (mul_le_mul_of_nonneg_left hpow_le hΛ.le).trans_eq (by ring)
          have hres := (convex_closedBall x₀ ‖x - x₀‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
            (fun z hz ↦ (hball_seg z hz).1) (fun z hz ↦ (hball_seg z hz).2)
            (Metric.mem_closedBall_self (norm_nonneg _))
            (by simpa [Metric.mem_closedBall, dist_eq_norm] using le_rfl)
          simpa [φ, Real.norm_eq_abs, dist_eq_norm] using hres
        have hvy : 0 ≤ (v y) ^ (-p₂) * ‖y‖ ^ β :=
          mul_nonneg (Real.rpow_nonneg (h.nonneg_right y) _) (Real.rpow_nonneg (norm_nonneg y) _)
        have hvyM : (v y) ^ (-p₂) * ‖y‖ ^ β ≤ M := hM_S y hy
        have hgrad : |⟪g y, x - x₀⟫_ℝ| ≤ Λ * ‖x₀ - y‖ ^ (Λ - 1) * M * ‖x - x₀‖ := by
          calc
            |⟪g y, x - x₀⟫_ℝ| ≤ ‖g y‖ * ‖x - x₀‖ := abs_real_inner_le_norm (g y) (x - x₀)
            _ ≤ (Λ * ‖x₀ - y‖ ^ (Λ - 1) * ((v y) ^ (-p₂) * ‖y‖ ^ β)) * ‖x - x₀‖ := by
              refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
              simpa only [g, mul_assoc] using norm_gradient_kernel_le hΛ hvy x₀ y
            _ ≤ (Λ * ‖x₀ - y‖ ^ (Λ - 1) * M) * ‖x - x₀‖ := by gcongr
        have herr_le : |E_err x y| ≤ C_far * ‖x₀ - y‖ ^ (Λ - 1) * ‖x - x₀‖ := by
          calc
            |E_err x y| ≤ |(‖x - y‖ ^ Λ - ‖x₀ - y‖ ^ Λ) * ((v y) ^ (-p₂) * ‖y‖ ^ β)| +
                |⟪g y, x - x₀⟫_ℝ| := abs_sub _ _
            _ = |‖x - y‖ ^ Λ - ‖x₀ - y‖ ^ Λ| * ((v y) ^ (-p₂) * ‖y‖ ^ β) + |⟪g y, x - x₀⟫_ℝ| := by
              rw [abs_mul, abs_of_nonneg hvy]
            _ ≤ (Λ * 2 ^ (1 - Λ) * ‖x₀ - y‖ ^ (Λ - 1) * ‖x - x₀‖) * M +
                  Λ * ‖x₀ - y‖ ^ (Λ - 1) * M * ‖x - x₀‖ :=
              add_le_add (mul_le_mul hmvt hvyM hvy (by positivity)) hgrad
            _ = C_far * ‖x₀ - y‖ ^ (Λ - 1) * ‖x - x₀‖ := by
              dsimp only [C_far]; ring
        calc
          ‖x - x₀‖⁻¹ * |E_err x y|
              ≤ ‖x - x₀‖⁻¹ * (C_far * ‖x₀ - y‖ ^ (Λ - 1) * ‖x - x₀‖) :=
            mul_le_mul_of_nonneg_left herr_le (inv_nonneg.mpr hr.le)
          _ = C_far * ‖x₀ - y‖ ^ (Λ - 1) := by
            rw [← mul_assoc, mul_comm ‖x - x₀‖⁻¹ (C_far * ‖x₀ - y‖ ^ (Λ - 1)), mul_assoc,
              inv_mul_cancel₀ hr.ne', mul_one]
  have h_far_tendsto : Tendsto (fun x ↦ ∫ y in S, F_far x y) (𝓝 x₀) (𝓝 0) := by
    have hbound_int : Integrable (fun y ↦ C_far * ‖x₀ - y‖ ^ (Λ - 1)) (volume.restrict S) := by
      have hsub : S ⊆ Metric.ball x₀ (‖x₀‖ + max R 0) := by
        intro y hy
        rw [Metric.mem_ball, dist_eq_norm]
        have hyR : ‖y‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hy.1
        have htri : ‖y - x₀‖ ≤ ‖y‖ + ‖x₀‖ := norm_sub_le y x₀
        linarith [le_max_left R 0]
      exact ((TauCeti.integrableOn_norm_sub_rpow_ball (mu := volume) hfin x₀
        (R := ‖x₀‖ + max R 0)).mono_set hsub).const_mul C_far
    have h_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (F_far x) (volume.restrict S) := by
      refine Eventually.of_forall fun x ↦ ?_
      refine ((h_err_int x).aestronglyMeasurable.norm.const_mul ‖x - x₀‖⁻¹).indicator
        measurableSet_ball.compl
    have h_bound : ∀ᶠ x in 𝓝 x₀, ∀ᵐ y ∂(volume.restrict S),
        ‖F_far x y‖ ≤ C_far * ‖x₀ - y‖ ^ (Λ - 1) := by
      refine Eventually.of_forall fun x ↦ ?_
      filter_upwards [ae_restrict_mem hS] with y hy
      have hnn : 0 ≤ F_far x y := indicator_nonneg (fun _ _ ↦ by positivity) _
      rw [Real.norm_of_nonneg hnn]
      exact h_far_bound x y hy
    have h_lim : ∀ᵐ y ∂(volume.restrict S), Tendsto (fun x ↦ F_far x y) (𝓝 x₀) (𝓝 0) := by
      have : Nontrivial (EuclideanSpace ℝ (Fin n)) := ⟨⟨x₀, 0, hx₀⟩⟩
      have hne_ae : ∀ᵐ y ∂(volume.restrict S), y ≠ x₀ :=
        ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton x₀))
      filter_upwards [hne_ae] with y hy
      have hgrad_y :=
        hasGradientAt_iff_tendsto.mp (hasGradientAt_norm_sub_rpow_of_ne Λ (Ne.symm hy))
      have hvy : 0 ≤ (v y) ^ (-p₂) * ‖y‖ ^ β :=
        mul_nonneg (Real.rpow_nonneg (h.nonneg_right y) _) (Real.rpow_nonneg (norm_nonneg y) _)
      have h_err_lim : Tendsto (fun x ↦ ‖x - x₀‖⁻¹ * |E_err x y|) (𝓝 x₀) (𝓝 0) := by
        have hmul := hgrad_y.mul_const ((v y) ^ (-p₂) * ‖y‖ ^ β)
        rw [zero_mul] at hmul
        refine hmul.congr' (Eventually.of_forall fun x ↦ ?_)
        dsimp only [E_err, g]
        rw [Real.norm_eq_abs, mul_assoc, ← abs_of_nonneg hvy, ← abs_mul]
        congr 2
        rw [real_inner_smul_left, real_inner_smul_left, abs_of_nonneg hvy]
        ring
      exact squeeze_zero (fun x ↦ indicator_nonneg (fun _ _ ↦ by positivity) _)
        (fun x ↦ indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ by positivity)) h_err_lim
    simpa only [integral_zero] using
      tendsto_integral_filter_of_dominated_convergence (fun y ↦ C_far * ‖x₀ - y‖ ^ (Λ - 1))
        h_meas h_bound hbound_int h_lim
  rw [hasGradientAt_iff_tendsto]
  refine squeeze_zero (g := fun x ↦ C_near * ‖x - x₀‖ ^ ((n : ℝ) + Λ - 1) + ∫ y in S, F_far x y)
    (fun x ↦ by positivity) (fun x ↦ ?_) ?_
  · rcases eq_or_ne x x₀ with hxx₀ | hx
    · rw [hxx₀]
      simp only [sub_self, norm_zero, inv_zero, zero_mul]
      have hnn : 0 ≤ ∫ y in S, F_far x₀ y :=
        integral_nonneg fun y ↦ indicator_nonneg (fun _ _ ↦ by positivity) y
      have h0 : (0 : ℝ) ^ ((n : ℝ) + Λ - 1) = 0 := Real.zero_rpow hnΛ.ne'
      rw [h0, mul_zero, zero_add]
      exact hnn
    · have hr : 0 < ‖x - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
      let B := Metric.ball x₀ (2 * ‖x - x₀‖)
      have hdisj : Disjoint (S ∩ B) (S \ B) :=
        disjoint_sdiff_self_right.mono_left inter_subset_right
      have hunion : (S ∩ B) ∪ (S \ B) = S := inter_union_sdiff S B
      have hsplit : ∫ y in S, E_err x y =
          (∫ y in S ∩ B, E_err x y) + (∫ y in S \ B, E_err x y) := by
        rw [← setIntegral_union hdisj (hS.diff measurableSet_ball)
          (IntegrableOn.mono_set (h_err_int x) inter_subset_left)
          (IntegrableOn.mono_set (h_err_int x) sdiff_subset), hunion]
      have hfar_eq : ‖x - x₀‖⁻¹ * ∫ y in S \ B, |E_err x y| = ∫ y in S, F_far x y := by
        rw [← integral_const_mul]
        dsimp only [F_far]
        rw [setIntegral_indicator measurableSet_ball.compl, ← Set.sdiff_eq]
      calc
        ‖x - x₀‖⁻¹ * ‖T₃ x - T₃ x₀ - ⟪G₃, x - x₀⟫_ℝ‖
            = ‖x - x₀‖⁻¹ * ‖∫ y in S, E_err x y‖ := by rw [h_diff_eq]
        _ ≤ ‖x - x₀‖⁻¹ * ((∫ y in S ∩ B, |E_err x y|) + (∫ y in S \ B, |E_err x y|)) := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hr.le)
          rw [hsplit]
          have htri1 : |∫ y in S ∩ B, E_err x y| ≤ ∫ y in S ∩ B, |E_err x y| := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun y ↦ E_err x y)
          have htri2 : |∫ y in S \ B, E_err x y| ≤ ∫ y in S \ B, |E_err x y| := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun y ↦ E_err x y)
          exact (abs_add_le _ _).trans (add_le_add htri1 htri2)
        _ = ‖x - x₀‖⁻¹ * (∫ y in S ∩ B, |E_err x y|) +
              ‖x - x₀‖⁻¹ * (∫ y in S \ B, |E_err x y|) := by ring
        _ ≤ C_near * ‖x - x₀‖ ^ ((n : ℝ) + Λ - 1) + ∫ y in S, F_far x y :=
          add_le_add (h_near_bd x hx) (le_of_eq hfar_eq)
  · have h_near_lim : Tendsto (fun x ↦ C_near * ‖x - x₀‖ ^ ((n : ℝ) + Λ - 1)) (𝓝 x₀) (𝓝 0) := by
      have hnorm : Tendsto (fun x ↦ ‖x - x₀‖) (𝓝 x₀) (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.mp tendsto_id
      have hpow : Tendsto (fun t : ℝ ↦ t ^ ((n : ℝ) + Λ - 1)) (𝓝 0) (𝓝 0) := by
        simpa [Real.zero_rpow hnΛ.ne'] using
          (Real.continuousAt_rpow_const 0 ((n : ℝ) + Λ - 1) (Or.inr hnΛ.le)).tendsto
      simpa [mul_zero] using tendsto_const_nhds.mul (hpow.comp hnorm)
    simpa only [add_zero] using h_near_lim.add h_far_tendsto

/-- For a pointwise positive Stein–Weiss solution pair with $n \ge 1$, $p_1, p_2 > 0$, and
$\Lambda > 0$, the auxiliary function $t$ has gradient
$\int_{\mathbb{R}^n} \Lambda \|x - y\|^{\Lambda - 2} v(y)^{-p_2} \|y\|^\beta (x - y) \, dy$
at every $x \neq 0$. -/
theorem IsPositiveSteinWeissSolution.hasGradientAt_steinWeissAuxT {n : ℕ} {α β p₁ p₂ Λ : ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (h : IsPositiveSteinWeissSolution α β p₁ p₂ Λ u v)
    (hn : 1 ≤ n) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hΛ : 0 < Λ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    HasGradientAt (steinWeissAuxT α β p₂ Λ u v)
      (∫ y, (Λ * ‖x - y‖ ^ (Λ - 2) * (v y) ^ (-p₂) * ‖y‖ ^ β) • (x - y)) x := by
  let R : ℝ := max 6 (2 * ‖x‖ + 1)
  let δ : ℝ := min (1 / 4) (‖x‖ / 4)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδR : δ ≤ R :=
    (min_le_left _ _).trans ((by norm_num : (1 / 4 : ℝ) ≤ 6).trans (le_max_left _ _))
  let U₁ : Set (EuclideanSpace ℝ (Fin n)) := (Metric.ball 0 R)ᶜ
  let U₂ : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball 0 δ
  let S : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball 0 R \ Metric.ball 0 δ
  have hU₂_sub : U₂ ⊆ Metric.ball 0 R := Metric.ball_subset_ball hδR
  have hdisj : Disjoint U₂ S := disjoint_sdiff_self_right
  have hunion_ball : U₂ ∪ S = Metric.ball 0 R := union_sdiff_cancel hU₂_sub
  have hT₁ := hasGradientAt_compl_ball h hn hΛ hx
  have hT₂ := hasGradientAt_ball h hn hΛ hx
  have hT₃ : HasGradientAt
      (fun z ↦ ∫ y in S, ‖z - y‖ ^ Λ * (v y) ^ (-p₂) * ‖y‖ ^ β)
      (∫ y in S, (Λ * ‖x - y‖ ^ (Λ - 2) * (v y) ^ (-p₂) * ‖y‖ ^ β) • (x - y)) x := by
    rcases le_or_gt Λ 1 with hΛ₁ | hΛ₁
    · exact hasGradientAt_annulus_of_le_one h hn hp₁ hp₂ hΛ hΛ₁ hx hδ
    · exact hasGradientAt_annulus_of_one_lt h hn hΛ₁ R δ
  have hT_sum := hasGradientAt_add hT₁ (hasGradientAt_add hT₂ hT₃)
  have hfun_eq : (fun z ↦
      (∫ y in U₁, ‖z - y‖ ^ Λ * (v y) ^ (-p₂) * ‖y‖ ^ β) +
      ((∫ y in U₂, ‖z - y‖ ^ Λ * (v y) ^ (-p₂) * ‖y‖ ^ β) +
       (∫ y in S, ‖z - y‖ ^ Λ * (v y) ^ (-p₂) * ‖y‖ ^ β))) =
      steinWeissAuxT α β p₂ Λ u v := by
    ext z
    have hfz := h.integrable_left z
    rw [← setIntegral_union hdisj (measurableSet_ball.diff measurableSet_ball)
      hfz.integrableOn hfz.integrableOn, hunion_ball, add_comm,
      integral_add_compl measurableSet_ball hfz, ← reversedSteinWeissPot_def,
      ← h.steinWeissAuxT_eq z]
  have hg := h.integrable_gradient_kernel_right hn hp₁ hp₂ hΛ hx
  have hG_eq :
      (∫ y in U₁, (Λ * ‖x - y‖ ^ (Λ - 2) * (v y) ^ (-p₂) * ‖y‖ ^ β) • (x - y)) +
      ((∫ y in U₂, (Λ * ‖x - y‖ ^ (Λ - 2) * (v y) ^ (-p₂) * ‖y‖ ^ β) • (x - y)) +
       (∫ y in S, (Λ * ‖x - y‖ ^ (Λ - 2) * (v y) ^ (-p₂) * ‖y‖ ^ β) • (x - y))) =
      ∫ y, (Λ * ‖x - y‖ ^ (Λ - 2) * (v y) ^ (-p₂) * ‖y‖ ^ β) • (x - y) := by
    rw [← setIntegral_union hdisj (measurableSet_ball.diff measurableSet_ball)
      hg.integrableOn hg.integrableOn, hunion_ball, add_comm,
      integral_add_compl measurableSet_ball hg]
  rwa [hfun_eq, hG_eq] at hT_sum

/-- For a pointwise positive Stein–Weiss solution pair with $n \ge 1$, $p_1, p_2 > 0$, and
$\Lambda > 0$, $t$ is differentiable at every $x \neq 0$. -/
theorem IsPositiveSteinWeissSolution.differentiableAt_steinWeissAuxT {n : ℕ} {α β p₁ p₂ Λ : ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (h : IsPositiveSteinWeissSolution α β p₁ p₂ Λ u v)
    (hn : 1 ≤ n) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hΛ : 0 < Λ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    DifferentiableAt ℝ (steinWeissAuxT α β p₂ Λ u v) x :=
  (h.hasGradientAt_steinWeissAuxT hn hp₁ hp₂ hΛ hx).differentiableAt

/-- For a pointwise positive Stein–Weiss solution pair with $n \ge 1$, $p_1, p_2 > 0$, and
$\Lambda > 0$, $t$ is differentiable on $\mathbb{R}^n \setminus \{0\}$. -/
theorem IsPositiveSteinWeissSolution.differentiableOn_steinWeissAuxT {n : ℕ} {α β p₁ p₂ Λ : ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (h : IsPositiveSteinWeissSolution α β p₁ p₂ Λ u v)
    (hn : 1 ≤ n) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hΛ : 0 < Λ) :
    DifferentiableOn ℝ (steinWeissAuxT α β p₂ Λ u v) ({0}ᶜ) :=
  fun _ hx ↦ (h.differentiableAt_steinWeissAuxT hn hp₁ hp₂ hΛ hx).differentiableWithinAt

/-- Integral representation of $\nabla t(x)$ for $x \neq 0$ in explicit kernel form. -/
theorem IsPositiveSteinWeissSolution.gradient_steinWeissAuxT_eq {n : ℕ} {α β p₁ p₂ Λ : ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (h : IsPositiveSteinWeissSolution α β p₁ p₂ Λ u v)
    (hn : 1 ≤ n) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hΛ : 0 < Λ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    gradient (steinWeissAuxT α β p₂ Λ u v) x =
      ∫ y, (Λ * ‖x - y‖ ^ (Λ - 2) * (v y) ^ (-p₂) * ‖y‖ ^ β) • (x - y) :=
  (h.hasGradientAt_steinWeissAuxT hn hp₁ hp₂ hΛ hx).gradient

/-- Integral representation of $\nabla t(x)$ for $x \neq 0$ in terms of
$\nabla_x \|x - y\|^\Lambda$. -/
theorem IsPositiveSteinWeissSolution.gradient_steinWeissAuxT_eq_integral_gradient {n : ℕ}
    {α β p₁ p₂ Λ : ℝ} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsPositiveSteinWeissSolution α β p₁ p₂ Λ u v)
    (hn : 1 ≤ n) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hΛ : 0 < Λ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    gradient (steinWeissAuxT α β p₂ Λ u v) x =
      ∫ y, ((v y) ^ (-p₂) * ‖y‖ ^ β) • gradient (fun z ↦ ‖z - y‖ ^ Λ) x := by
  rw [h.gradient_steinWeissAuxT_eq hn hp₁ hp₂ hΛ hx]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [gradient_norm_sub_rpow hΛ x y, smul_smul]
  congr 1
  ring

/-- For a pointwise positive Stein–Weiss solution pair with $n \ge 1$, $p_1, p_2 > 0$, and
$\Lambda > 0$, the auxiliary function $s$ has gradient
$\int_{\mathbb{R}^n} \Lambda \|x - y\|^{\Lambda - 2} u(y)^{-p_1} \|y\|^\alpha (x - y) \, dy$
at every $x \neq 0$. -/
theorem IsPositiveSteinWeissSolution.hasGradientAt_steinWeissAuxS {n : ℕ} {α β p₁ p₂ Λ : ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (h : IsPositiveSteinWeissSolution α β p₁ p₂ Λ u v)
    (hn : 1 ≤ n) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hΛ : 0 < Λ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    HasGradientAt (steinWeissAuxS α β p₁ Λ u v)
      (∫ y, (Λ * ‖x - y‖ ^ (Λ - 2) * (u y) ^ (-p₁) * ‖y‖ ^ α) • (x - y)) x := by
  rw [steinWeissAuxS_eq_steinWeissAuxT]
  exact h.symm.hasGradientAt_steinWeissAuxT hn hp₂ hp₁ hΛ hx

/-- For a pointwise positive Stein–Weiss solution pair with $n \ge 1$, $p_1, p_2 > 0$, and
$\Lambda > 0$, $s$ is differentiable at every $x \neq 0$. -/
theorem IsPositiveSteinWeissSolution.differentiableAt_steinWeissAuxS {n : ℕ} {α β p₁ p₂ Λ : ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (h : IsPositiveSteinWeissSolution α β p₁ p₂ Λ u v)
    (hn : 1 ≤ n) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hΛ : 0 < Λ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    DifferentiableAt ℝ (steinWeissAuxS α β p₁ Λ u v) x :=
  (h.hasGradientAt_steinWeissAuxS hn hp₁ hp₂ hΛ hx).differentiableAt

/-- For a pointwise positive Stein–Weiss solution pair with $n \ge 1$, $p_1, p_2 > 0$, and
$\Lambda > 0$, $s$ is differentiable on $\mathbb{R}^n \setminus \{0\}$. -/
theorem IsPositiveSteinWeissSolution.differentiableOn_steinWeissAuxS {n : ℕ} {α β p₁ p₂ Λ : ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (h : IsPositiveSteinWeissSolution α β p₁ p₂ Λ u v)
    (hn : 1 ≤ n) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hΛ : 0 < Λ) :
    DifferentiableOn ℝ (steinWeissAuxS α β p₁ Λ u v) ({0}ᶜ) :=
  fun _ hx ↦ (h.differentiableAt_steinWeissAuxS hn hp₁ hp₂ hΛ hx).differentiableWithinAt

/-- Integral representation of $\nabla s(x)$ for $x \neq 0$ in explicit kernel form. -/
theorem IsPositiveSteinWeissSolution.gradient_steinWeissAuxS_eq {n : ℕ} {α β p₁ p₂ Λ : ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (h : IsPositiveSteinWeissSolution α β p₁ p₂ Λ u v)
    (hn : 1 ≤ n) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hΛ : 0 < Λ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    gradient (steinWeissAuxS α β p₁ Λ u v) x =
      ∫ y, (Λ * ‖x - y‖ ^ (Λ - 2) * (u y) ^ (-p₁) * ‖y‖ ^ α) • (x - y) :=
  (h.hasGradientAt_steinWeissAuxS hn hp₁ hp₂ hΛ hx).gradient

/-- Integral representation of $\nabla s(x)$ for $x \neq 0$ in terms of
$\nabla_x \|x - y\|^\Lambda$. -/
theorem IsPositiveSteinWeissSolution.gradient_steinWeissAuxS_eq_integral_gradient {n : ℕ}
    {α β p₁ p₂ Λ : ℝ} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsPositiveSteinWeissSolution α β p₁ p₂ Λ u v)
    (hn : 1 ≤ n) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hΛ : 0 < Λ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    gradient (steinWeissAuxS α β p₁ Λ u v) x =
      ∫ y, ((u y) ^ (-p₁) * ‖y‖ ^ α) • gradient (fun z ↦ ‖z - y‖ ^ Λ) x := by
  rw [steinWeissAuxS_eq_steinWeissAuxT]
  exact h.symm.gradient_steinWeissAuxT_eq_integral_gradient hn hp₂ hp₁ hΛ hx

end AuxiliaryDifferentiability

end Papers.arxiv_2607_05922
