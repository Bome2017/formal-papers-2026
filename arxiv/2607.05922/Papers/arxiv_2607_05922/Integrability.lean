module

public import Papers.arxiv_2607_05922.Defs
public import Papers.arxiv_2607_05922.MovingPlaneGeom

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Global Weighted Integrability and Uniform Growth Bounds

Global weighted $L^1$ integrability, strict positivity of weighted integrals, and uniform
two-sided polynomial growth bounds for reversed Stein–Weiss potentials of almost-everywhere and
pointwise positive solutions of the reversed Stein–Weiss Euler–Lagrange integral system on
$\mathbb{R}^n$.

## Main declarations

* `Papers.arxiv_2607_05922.add_rpow_le`, `Papers.arxiv_2607_05922.norm_sub_rpow_le`:
  elementary real-power bounds for sums and norm differences.
* `IsAEPositiveSteinWeissSolution.integrable_one_add_norm_rpow_right`,
  `IsAEPositiveSteinWeissSolution.integrable_one_add_norm_rpow_left`,
  `IsAEPositiveSteinWeissSolution.integrable_rpow_mul_norm_rpow_right`,
  `IsAEPositiveSteinWeissSolution.integrable_rpow_mul_norm_rpow_left`,
  `IsAEPositiveSteinWeissSolution.integrable_norm_rpow_mul_right`,
  `IsAEPositiveSteinWeissSolution.integrable_norm_rpow_mul_left`,
  `IsAEPositiveSteinWeissSolution.integrable_left`,
  `IsAEPositiveSteinWeissSolution.integrable_right`, and the corresponding
  `IsPositiveSteinWeissSolution.integrable_*` lemmas: global weighted $L^1$ bounds.
* `IsAEPositiveSteinWeissSolution.integral_rpow_mul_norm_rpow_pos_right`,
  `IsAEPositiveSteinWeissSolution.integral_rpow_mul_norm_rpow_pos_left`,
  `IsPositiveSteinWeissSolution.integral_rpow_mul_norm_rpow_pos_right`,
  `IsPositiveSteinWeissSolution.integral_rpow_mul_norm_rpow_pos_left`:
  strict positivity of weighted solution integrals.
* `IsAEPositiveSteinWeissSolution.exists_reversedSteinWeissPot_bounds_right`,
  `IsAEPositiveSteinWeissSolution.exists_reversedSteinWeissPot_bounds_left`,
  `IsAEPositiveSteinWeissSolution.reversedSteinWeissPot_pos_right`,
  `IsAEPositiveSteinWeissSolution.reversedSteinWeissPot_pos_left`:
  uniform two-sided polynomial growth bounds and everywhere positivity of reversed Stein–Weiss
  potentials.

## Source correspondence

* `arXiv:2607.05922`, Section 2 (`\label{le1}`, `\label{600}`, `\label{601}`):
  `IsAEPositiveSteinWeissSolution.integrable_one_add_norm_rpow_right`,
  `IsAEPositiveSteinWeissSolution.integrable_one_add_norm_rpow_left`,
  `IsAEPositiveSteinWeissSolution.exists_reversedSteinWeissPot_bounds_right`, and
  `IsAEPositiveSteinWeissSolution.exists_reversedSteinWeissPot_bounds_left`.
-/

public section
noncomputable section

namespace Papers.arxiv_2607_05922

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### Elementary norm and power helpers -/

/-- For nonnegative reals $a, b$ and $\Lambda > 0$, $(a + b)^\Lambda \le 2^\Lambda (a^\Lambda +
b^\Lambda)$. -/
theorem add_rpow_le {a b Λ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hΛ : 0 < Λ) :
    (a + b) ^ Λ ≤ 2 ^ Λ * (a ^ Λ + b ^ Λ) := by
  have hle : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
  have hpow := Real.rpow_le_rpow (add_nonneg ha hb) hle hΛ.le
  rw [Real.mul_rpow (by norm_num) (le_max_iff.mpr (Or.inl ha))] at hpow
  have hmax : (max a b) ^ Λ ≤ a ^ Λ + b ^ Λ := by
    have ha0 : 0 ≤ a ^ Λ := Real.rpow_nonneg ha Λ
    have hb0 : 0 ≤ b ^ Λ := Real.rpow_nonneg hb Λ
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab]; linarith
    · rw [max_eq_left hba]; linarith
  exact hpow.trans (mul_le_mul_of_nonneg_left hmax (by positivity))

/-- For $\Lambda > 0$ and $x, y \in \mathbb{R}^n$,
$\|x - y\|^\Lambda \le 2^\Lambda (1 + \|x\|^\Lambda)(1 + \|y\|^\Lambda)$. -/
theorem norm_sub_rpow_le {n : ℕ} {Λ : ℝ} (hΛ : 0 < Λ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    ‖x - y‖ ^ Λ ≤ 2 ^ Λ * (1 + ‖x‖ ^ Λ) * (1 + ‖y‖ ^ Λ) := by
  have htri : ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
  have h1 : ‖x - y‖ ^ Λ ≤ (‖x‖ + ‖y‖) ^ Λ :=
    Real.rpow_le_rpow (norm_nonneg _) htri hΛ.le
  have h2 := add_rpow_le (norm_nonneg x) (norm_nonneg y) hΛ
  have hx0 : 0 ≤ ‖x‖ ^ Λ := Real.rpow_nonneg (norm_nonneg x) Λ
  have hy0 : 0 ≤ ‖y‖ ^ Λ := Real.rpow_nonneg (norm_nonneg y) Λ
  have h3 : ‖x‖ ^ Λ + ‖y‖ ^ Λ ≤ (1 + ‖x‖ ^ Λ) * (1 + ‖y‖ ^ Λ) := by nlinarith
  calc
    ‖x - y‖ ^ Λ ≤ 2 ^ Λ * (‖x‖ ^ Λ + ‖y‖ ^ Λ) := h1.trans h2
    _ ≤ 2 ^ Λ * ((1 + ‖x‖ ^ Λ) * (1 + ‖y‖ ^ Λ)) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = 2 ^ Λ * (1 + ‖x‖ ^ Λ) * (1 + ‖y‖ ^ Λ) := by ring

private lemma exists_mem_ball_of_ae {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r)
    {P : EuclideanSpace ℝ (Fin n) → Prop} (hP : ∀ᵐ x ∂volume, P x) :
    ∃ x ∈ Metric.ball c r, P x := by
  have hpos : 0 < volume (Metric.ball c r) := Metric.measure_ball_pos volume c hr
  by_contra! hnone
  exact hpos.ne' (measure_mono_null (fun x hx ↦ hnone x hx) (ae_iff.mp hP))

private lemma aestronglyMeasurable_rpow_mul_norm_rpow {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : AEStronglyMeasurable f volume) (γ q : ℝ) :
    AEStronglyMeasurable (fun y ↦ (f y) ^ (-q) * ‖y‖ ^ γ) volume :=
  ((hf.aemeasurable.pow_const (-q)).mul
    (continuous_norm.measurable.pow_const γ).aemeasurable).aestronglyMeasurable

private lemma aestronglyMeasurable_one_add_norm_rpow_mul {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : AEStronglyMeasurable f volume) (Λ γ q : ℝ) :
    AEStronglyMeasurable (fun y ↦ (1 + ‖y‖ ^ Λ) * (f y) ^ (-q) * ‖y‖ ^ γ) volume := by
  have hleft : AEMeasurable (fun y : EuclideanSpace ℝ (Fin n) ↦ 1 + ‖y‖ ^ Λ) volume :=
    (measurable_const.add (continuous_norm.measurable.pow_const Λ)).aemeasurable
  have hfun :
      (fun y : EuclideanSpace ℝ (Fin n) ↦ (1 + ‖y‖ ^ Λ) * (f y) ^ (-q) * ‖y‖ ^ γ) =
        fun y ↦ (1 + ‖y‖ ^ Λ) * ((f y) ^ (-q) * ‖y‖ ^ γ) := by
    ext y; ring
  rw [hfun]
  exact (hleft.mul
    (aestronglyMeasurable_rpow_mul_norm_rpow hf γ q).aemeasurable).aestronglyMeasurable

private lemma aestronglyMeasurable_kernel {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : AEStronglyMeasurable f volume)
    (Λ γ q : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    AEStronglyMeasurable (fun y ↦ ‖x - y‖ ^ Λ * (f y) ^ (-q) * ‖y‖ ^ γ) volume := by
  have hkern : AEMeasurable (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖x - y‖ ^ Λ) volume :=
    ((continuous_const.sub continuous_id).norm.measurable.pow_const Λ).aemeasurable
  have hfun :
      (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖x - y‖ ^ Λ * (f y) ^ (-q) * ‖y‖ ^ γ) =
        fun y ↦ ‖x - y‖ ^ Λ * ((f y) ^ (-q) * ‖y‖ ^ γ) := by
    ext y; ring
  rw [hfun]
  exact (hkern.mul
    (aestronglyMeasurable_rpow_mul_norm_rpow hf γ q).aemeasurable).aestronglyMeasurable

/-! ### Global weighted integrability (`\label{600}`) -/

section Integrability

/-- For an almost-everywhere positive Stein–Weiss solution pair with $n \ge 1$ and $\Lambda > 0$,
the weighted kernel $(1 + \|y\|^\Lambda) v(y)^{-p_2} \|y\|^\beta$ is globally Lebesgue
integrable on $\mathbb{R}^n$. -/
theorem IsAEPositiveSteinWeissSolution.integrable_one_add_norm_rpow_right {n : ℕ}
    {α β p₁ p₂ Λ : ℝ} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsAEPositiveSteinWeissSolution α β p₁ p₂ Λ u v) (hn : 1 ≤ n) (hΛ : 0 < Λ) :
    Integrable (fun y ↦ (1 + ‖y‖ ^ Λ) * (v y) ^ (-p₂) * ‖y‖ ^ β) volume := by
  let e := stdUnitVec hn
  obtain ⟨x₁, hx₁, hInt₁, _⟩ :=
    exists_mem_ball_of_ae e (by norm_num : (0 : ℝ) < 1 / 4) h.ae_eq_left
  obtain ⟨x₂, hx₂, hInt₂, _⟩ :=
    exists_mem_ball_of_ae ((2 : ℝ) • e) (by norm_num : (0 : ℝ) < 1 / 4) h.ae_eq_left
  have hx₁_norm : 3 / 4 < ‖x₁‖ := by
    have hd : ‖x₁ - e‖ < 1 / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hx₁
    have hle : ‖e‖ - ‖x₁ - e‖ ≤ ‖x₁‖ := by linarith [norm_sub_norm_le e x₁, norm_sub_rev x₁ e]
    rw [norm_stdUnitVec hn] at hle
    linarith
  have hx₂_norm : 7 / 4 < ‖x₂‖ := by
    have hd : ‖x₂ - (2 : ℝ) • e‖ < 1 / 4 := by
      simpa [Metric.mem_ball, dist_eq_norm] using hx₂
    have h2e : ‖(2 : ℝ) • e‖ = 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), norm_stdUnitVec hn, mul_one]
    have hle : ‖(2 : ℝ) • e‖ - ‖x₂ - (2 : ℝ) • e‖ ≤ ‖x₂‖ := by
      linarith [norm_sub_norm_le ((2 : ℝ) • e) x₂, norm_sub_rev x₂ ((2 : ℝ) • e)]
    linarith
  have hx₁_ne : 0 < ‖x₁‖ ^ α := Real.rpow_pos_of_pos (by linarith) α
  have hx₂_ne : 0 < ‖x₂‖ ^ α := Real.rpow_pos_of_pos (by linarith) α
  have hI₁ : Integrable (fun y ↦ ‖x₁ - y‖ ^ Λ * (v y) ^ (-p₂) * ‖y‖ ^ β) volume := by
    have hmul := hInt₁.const_mul (‖x₁‖ ^ α)⁻¹
    refine hmul.congr (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hx₁_ne.ne', one_mul]
  have hI₂ : Integrable (fun y ↦ ‖x₂ - y‖ ^ Λ * (v y) ^ (-p₂) * ‖y‖ ^ β) volume := by
    have hmul := hInt₂.const_mul (‖x₂‖ ^ α)⁻¹
    refine hmul.congr (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hx₂_ne.ne', one_mul]
  have hx₁₂ : 1 / 2 < ‖x₁ - x₂‖ := by
    have hd₁ : ‖x₁ - e‖ < 1 / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hx₁
    have hd₂ : ‖x₂ - (2 : ℝ) • e‖ < 1 / 4 := by
      simpa [Metric.mem_ball, dist_eq_norm] using hx₂
    have heq : (2 : ℝ) • e - e = x₂ - x₁ + (x₁ - e) - (x₂ - (2 : ℝ) • e) := by abel
    have hsub : ‖(2 : ℝ) • e - e‖ ≤ ‖x₂ - x₁‖ + ‖x₁ - e‖ + ‖x₂ - (2 : ℝ) • e‖ := by
      calc
        ‖(2 : ℝ) • e - e‖ = ‖x₂ - x₁ + (x₁ - e) - (x₂ - (2 : ℝ) • e)‖ := by rw [heq]
        _ ≤ ‖x₂ - x₁ + (x₁ - e)‖ + ‖x₂ - (2 : ℝ) • e‖ := norm_sub_le _ _
        _ ≤ ‖x₂ - x₁‖ + ‖x₁ - e‖ + ‖x₂ - (2 : ℝ) • e‖ := by
          linarith [norm_add_le (x₂ - x₁) (x₁ - e)]
    have hdiff_e : ‖(2 : ℝ) • e - e‖ = 1 := by
      have : (2 : ℝ) • e - e = e := by
        rw [show (2 : ℝ) • e - e = (2 - 1 : ℝ) • e by rw [sub_smul, one_smul]]
        norm_num
      rw [this, norm_stdUnitVec hn]
    rw [norm_sub_rev x₂ x₁] at hsub
    linarith
  let c₀ : ℝ := (1 / 4 : ℝ) ^ Λ
  have hc₀ : 0 < c₀ := by positivity
  let K : ℝ := (1 + 2 ^ Λ * ‖x₁‖ ^ Λ) * c₀⁻¹ + 2 ^ Λ
  have hK : 0 < K := by positivity
  have hsum_int :
      Integrable (fun y ↦
        K * ((‖x₁ - y‖ ^ Λ + ‖x₂ - y‖ ^ Λ) * (v y) ^ (-p₂) * ‖y‖ ^ β)) volume := by
    refine ((hI₁.add hI₂).const_mul K).congr (Eventually.of_forall fun y ↦ ?_)
    dsimp only [Pi.add_apply]
    ring
  refine hsum_int.mono'
    (aestronglyMeasurable_one_add_norm_rpow_mul
      h.memLocLinfty_right.aestronglyMeasurable Λ β p₂)
    (Eventually.of_forall fun y ↦ ?_)
  have hv0 : 0 ≤ (v y) ^ (-p₂) := Real.rpow_nonneg (h.nonneg_right y) (-p₂)
  have hy0 : 0 ≤ ‖y‖ ^ β := Real.rpow_nonneg (norm_nonneg y) β
  have hnonneg : 0 ≤ (1 + ‖y‖ ^ Λ) * (v y) ^ (-p₂) * ‖y‖ ^ β :=
    mul_nonneg
      (mul_nonneg (add_nonneg zero_le_one (Real.rpow_nonneg (norm_nonneg y) Λ)) hv0) hy0
  rw [Real.norm_of_nonneg hnonneg]
  have h1_le : 1 ≤ c₀⁻¹ * (‖x₁ - y‖ ^ Λ + ‖x₂ - y‖ ^ Λ) := by
    have htri : ‖x₁ - x₂‖ ≤ ‖x₁ - y‖ + ‖x₂ - y‖ := by
      calc
        ‖x₁ - x₂‖ = ‖(x₁ - y) - (x₂ - y)‖ := by rw [sub_sub_sub_cancel_right]
        _ ≤ ‖x₁ - y‖ + ‖x₂ - y‖ := norm_sub_le _ _
    have hmax : 1 / 4 ≤ max ‖x₁ - y‖ ‖x₂ - y‖ := by
      linarith [le_max_left ‖x₁ - y‖ ‖x₂ - y‖, le_max_right ‖x₁ - y‖ ‖x₂ - y‖]
    have hc_le : c₀ ≤ ‖x₁ - y‖ ^ Λ + ‖x₂ - y‖ ^ Λ := by
      rcases le_total ‖x₁ - y‖ ‖x₂ - y‖ with hle | hle
      · rw [max_eq_right hle] at hmax
        have hpow : c₀ ≤ ‖x₂ - y‖ ^ Λ := Real.rpow_le_rpow (by norm_num) hmax hΛ.le
        linarith [Real.rpow_nonneg (norm_nonneg (x₁ - y)) Λ]
      · rw [max_eq_left hle] at hmax
        have hpow : c₀ ≤ ‖x₁ - y‖ ^ Λ := Real.rpow_le_rpow (by norm_num) hmax hΛ.le
        linarith [Real.rpow_nonneg (norm_nonneg (x₂ - y)) Λ]
    calc
      1 = c₀⁻¹ * c₀ := (inv_mul_cancel₀ hc₀.ne').symm
      _ ≤ c₀⁻¹ * (‖x₁ - y‖ ^ Λ + ‖x₂ - y‖ ^ Λ) :=
        mul_le_mul_of_nonneg_left hc_le (inv_nonneg.mpr hc₀.le)
  have hy_le : ‖y‖ ^ Λ ≤ 2 ^ Λ * (‖x₁‖ ^ Λ + ‖x₁ - y‖ ^ Λ) := by
    have htri : ‖y‖ ≤ ‖x₁‖ + ‖x₁ - y‖ := by
      calc
        ‖y‖ = ‖x₁ - (x₁ - y)‖ := by rw [sub_sub_cancel]
        _ ≤ ‖x₁‖ + ‖x₁ - y‖ := norm_sub_le _ _
    exact (Real.rpow_le_rpow (norm_nonneg y) htri hΛ.le).trans
      (add_rpow_le (norm_nonneg x₁) (norm_nonneg (x₁ - y)) hΛ)
  have h1y_le : 1 + ‖y‖ ^ Λ ≤ K * (‖x₁ - y‖ ^ Λ + ‖x₂ - y‖ ^ Λ) := by
    have h2 : ‖x₁ - y‖ ^ Λ ≤ ‖x₁ - y‖ ^ Λ + ‖x₂ - y‖ ^ Λ :=
      le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) Λ)
    have hcoeff : 0 ≤ 1 + 2 ^ Λ * ‖x₁‖ ^ Λ := by positivity
    calc
      1 + ‖y‖ ^ Λ ≤ (1 + 2 ^ Λ * ‖x₁‖ ^ Λ) * 1 + 2 ^ Λ * ‖x₁ - y‖ ^ Λ := by linarith
      _ ≤ (1 + 2 ^ Λ * ‖x₁‖ ^ Λ) * (c₀⁻¹ * (‖x₁ - y‖ ^ Λ + ‖x₂ - y‖ ^ Λ)) +
          2 ^ Λ * (‖x₁ - y‖ ^ Λ + ‖x₂ - y‖ ^ Λ) := by
        gcongr
      _ = K * (‖x₁ - y‖ ^ Λ + ‖x₂ - y‖ ^ Λ) := by ring
  calc
    (1 + ‖y‖ ^ Λ) * (v y) ^ (-p₂) * ‖y‖ ^ β
        = (1 + ‖y‖ ^ Λ) * ((v y) ^ (-p₂) * ‖y‖ ^ β) := by ring
    _ ≤ (K * (‖x₁ - y‖ ^ Λ + ‖x₂ - y‖ ^ Λ)) * ((v y) ^ (-p₂) * ‖y‖ ^ β) :=
      mul_le_mul_of_nonneg_right h1y_le (mul_nonneg hv0 hy0)
    _ = K * ((‖x₁ - y‖ ^ Λ + ‖x₂ - y‖ ^ Λ) * (v y) ^ (-p₂) * ‖y‖ ^ β) := by ring

/-- For an almost-everywhere positive Stein–Weiss solution pair with $n \ge 1$ and $\Lambda > 0$,
the weighted kernel $(1 + \|y\|^\Lambda) u(y)^{-p_1} \|y\|^\alpha$ is globally Lebesgue
integrable on $\mathbb{R}^n$. -/
theorem IsAEPositiveSteinWeissSolution.integrable_one_add_norm_rpow_left {n : ℕ}
    {α β p₁ p₂ Λ : ℝ} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsAEPositiveSteinWeissSolution α β p₁ p₂ Λ u v) (hn : 1 ≤ n) (hΛ : 0 < Λ) :
    Integrable (fun y ↦ (1 + ‖y‖ ^ Λ) * (u y) ^ (-p₁) * ‖y‖ ^ α) volume :=
  h.symm.integrable_one_add_norm_rpow_right hn hΛ

/-- Global Lebesgue integrability of $v(y)^{-p_2} \|y\|^\beta$ for an almost-everywhere positive
Stein–Weiss solution pair with $n \ge 1$ and $\Lambda > 0$. -/
theorem IsAEPositiveSteinWeissSolution.integrable_rpow_mul_norm_rpow_right {n : ℕ}
    {α β p₁ p₂ Λ : ℝ} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsAEPositiveSteinWeissSolution α β p₁ p₂ Λ u v) (hn : 1 ≤ n) (hΛ : 0 < Λ) :
    Integrable (fun y ↦ (v y) ^ (-p₂) * ‖y‖ ^ β) volume := by
  refine (h.integrable_one_add_norm_rpow_right hn hΛ).mono'
    (aestronglyMeasurable_rpow_mul_norm_rpow h.memLocLinfty_right.aestronglyMeasurable β p₂)
    (Eventually.of_forall fun y ↦ ?_)
  have hvy : 0 ≤ (v y) ^ (-p₂) * ‖y‖ ^ β :=
    mul_nonneg (Real.rpow_nonneg (h.nonneg_right y) _) (Real.rpow_nonneg (norm_nonneg y) _)
  rw [Real.norm_of_nonneg hvy]
  have h1 : 1 ≤ 1 + ‖y‖ ^ Λ := le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg y) Λ)
  calc
    (v y) ^ (-p₂) * ‖y‖ ^ β = 1 * ((v y) ^ (-p₂) * ‖y‖ ^ β) := (one_mul _).symm
    _ ≤ (1 + ‖y‖ ^ Λ) * ((v y) ^ (-p₂) * ‖y‖ ^ β) := mul_le_mul_of_nonneg_right h1 hvy
    _ = (1 + ‖y‖ ^ Λ) * (v y) ^ (-p₂) * ‖y‖ ^ β := by ring

/-- Global Lebesgue integrability of $u(y)^{-p_1} \|y\|^\alpha$ for an almost-everywhere positive
Stein–Weiss solution pair with $n \ge 1$ and $\Lambda > 0$. -/
theorem IsAEPositiveSteinWeissSolution.integrable_rpow_mul_norm_rpow_left {n : ℕ}
    {α β p₁ p₂ Λ : ℝ} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsAEPositiveSteinWeissSolution α β p₁ p₂ Λ u v) (hn : 1 ≤ n) (hΛ : 0 < Λ) :
    Integrable (fun y ↦ (u y) ^ (-p₁) * ‖y‖ ^ α) volume :=
  h.symm.integrable_rpow_mul_norm_rpow_right hn hΛ

/-- Global Lebesgue integrability of $\|y\|^\Lambda v(y)^{-p_2} \|y\|^\beta$ for an
almost-everywhere positive Stein–Weiss solution pair with $n \ge 1$ and $\Lambda > 0$. -/
theorem IsAEPositiveSteinWeissSolution.integrable_norm_rpow_mul_right {n : ℕ}
    {α β p₁ p₂ Λ : ℝ} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsAEPositiveSteinWeissSolution α β p₁ p₂ Λ u v) (hn : 1 ≤ n) (hΛ : 0 < Λ) :
    Integrable (fun y ↦ ‖y‖ ^ Λ * (v y) ^ (-p₂) * ‖y‖ ^ β) volume := by
  refine (h.integrable_one_add_norm_rpow_right hn hΛ).mono'
    (by simpa [sub_zero] using
      aestronglyMeasurable_kernel h.memLocLinfty_right.aestronglyMeasurable Λ β p₂ 0)
    (Eventually.of_forall fun y ↦ ?_)
  have hvy : 0 ≤ (v y) ^ (-p₂) * ‖y‖ ^ β :=
    mul_nonneg (Real.rpow_nonneg (h.nonneg_right y) _) (Real.rpow_nonneg (norm_nonneg y) _)
  have hnonneg : 0 ≤ ‖y‖ ^ Λ * (v y) ^ (-p₂) * ‖y‖ ^ β := by
    rw [mul_assoc]
    exact mul_nonneg (Real.rpow_nonneg (norm_nonneg y) Λ) hvy
  rw [Real.norm_of_nonneg hnonneg]
  have hle : ‖y‖ ^ Λ ≤ 1 + ‖y‖ ^ Λ := le_add_of_nonneg_left zero_le_one
  calc
    ‖y‖ ^ Λ * (v y) ^ (-p₂) * ‖y‖ ^ β
        = ‖y‖ ^ Λ * ((v y) ^ (-p₂) * ‖y‖ ^ β) := by ring
    _ ≤ (1 + ‖y‖ ^ Λ) * ((v y) ^ (-p₂) * ‖y‖ ^ β) := mul_le_mul_of_nonneg_right hle hvy
    _ = (1 + ‖y‖ ^ Λ) * (v y) ^ (-p₂) * ‖y‖ ^ β := by ring

/-- Global Lebesgue integrability of $\|y\|^\Lambda u(y)^{-p_1} \|y\|^\alpha$ for an
almost-everywhere positive Stein–Weiss solution pair with $n \ge 1$ and $\Lambda > 0$. -/
theorem IsAEPositiveSteinWeissSolution.integrable_norm_rpow_mul_left {n : ℕ}
    {α β p₁ p₂ Λ : ℝ} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsAEPositiveSteinWeissSolution α β p₁ p₂ Λ u v) (hn : 1 ≤ n) (hΛ : 0 < Λ) :
    Integrable (fun y ↦ ‖y‖ ^ Λ * (u y) ^ (-p₁) * ‖y‖ ^ α) volume :=
  h.symm.integrable_norm_rpow_mul_right hn hΛ

/-- For an almost-everywhere positive Stein–Weiss solution pair with $n \ge 1$ and $\Lambda > 0$,
the potential kernel $y \mapsto \|x - y\|^\Lambda v(y)^{-p_2} \|y\|^\beta$ is Lebesgue integrable
for every $x \in \mathbb{R}^n$. -/
theorem IsAEPositiveSteinWeissSolution.integrable_left {n : ℕ} {α β p₁ p₂ Λ : ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (h : IsAEPositiveSteinWeissSolution α β p₁ p₂ Λ u v)
    (hn : 1 ≤ n) (hΛ : 0 < Λ) (x : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun y ↦ ‖x - y‖ ^ Λ * (v y) ^ (-p₂) * ‖y‖ ^ β) volume := by
  refine ((h.integrable_one_add_norm_rpow_right hn hΛ).const_mul
    (2 ^ Λ * (1 + ‖x‖ ^ Λ))).mono'
    (aestronglyMeasurable_kernel h.memLocLinfty_right.aestronglyMeasurable Λ β p₂ x)
    (Eventually.of_forall fun y ↦ ?_)
  have hvy : 0 ≤ (v y) ^ (-p₂) * ‖y‖ ^ β :=
    mul_nonneg (Real.rpow_nonneg (h.nonneg_right y) _) (Real.rpow_nonneg (norm_nonneg y) _)
  have hnonneg : 0 ≤ ‖x - y‖ ^ Λ * (v y) ^ (-p₂) * ‖y‖ ^ β := by
    rw [mul_assoc]
    exact mul_nonneg (Real.rpow_nonneg (norm_nonneg _) Λ) hvy
  rw [Real.norm_of_nonneg hnonneg]
  calc
    ‖x - y‖ ^ Λ * (v y) ^ (-p₂) * ‖y‖ ^ β
        = ‖x - y‖ ^ Λ * ((v y) ^ (-p₂) * ‖y‖ ^ β) := by ring
    _ ≤ (2 ^ Λ * (1 + ‖x‖ ^ Λ) * (1 + ‖y‖ ^ Λ)) * ((v y) ^ (-p₂) * ‖y‖ ^ β) :=
      mul_le_mul_of_nonneg_right (norm_sub_rpow_le hΛ x y) hvy
    _ = 2 ^ Λ * (1 + ‖x‖ ^ Λ) * ((1 + ‖y‖ ^ Λ) * (v y) ^ (-p₂) * ‖y‖ ^ β) := by ring

/-- For an almost-everywhere positive Stein–Weiss solution pair with $n \ge 1$ and $\Lambda > 0$,
the potential kernel $y \mapsto \|x - y\|^\Lambda u(y)^{-p_1} \|y\|^\alpha$ is Lebesgue integrable
for every $x \in \mathbb{R}^n$. -/
theorem IsAEPositiveSteinWeissSolution.integrable_right {n : ℕ} {α β p₁ p₂ Λ : ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (h : IsAEPositiveSteinWeissSolution α β p₁ p₂ Λ u v)
    (hn : 1 ≤ n) (hΛ : 0 < Λ) (x : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun y ↦ ‖x - y‖ ^ Λ * (u y) ^ (-p₁) * ‖y‖ ^ α) volume :=
  h.symm.integrable_left hn hΛ x

/-- Global Lebesgue integrability of $(1 + \|y\|^\Lambda) v(y)^{-p_2} \|y\|^\beta$ for a
pointwise positive Stein–Weiss solution pair with $n \ge 1$ and $\Lambda > 0$. -/
theorem IsPositiveSteinWeissSolution.integrable_one_add_norm_rpow_right {n : ℕ}
    {α β p₁ p₂ Λ : ℝ} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsPositiveSteinWeissSolution α β p₁ p₂ Λ u v) (hn : 1 ≤ n) (hΛ : 0 < Λ) :
    Integrable (fun y ↦ (1 + ‖y‖ ^ Λ) * (v y) ^ (-p₂) * ‖y‖ ^ β) volume :=
  h.isAEPositiveSteinWeissSolution.integrable_one_add_norm_rpow_right hn hΛ

/-- Global Lebesgue integrability of $(1 + \|y\|^\Lambda) u(y)^{-p_1} \|y\|^\alpha$ for a
pointwise positive Stein–Weiss solution pair with $n \ge 1$ and $\Lambda > 0$. -/
theorem IsPositiveSteinWeissSolution.integrable_one_add_norm_rpow_left {n : ℕ}
    {α β p₁ p₂ Λ : ℝ} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsPositiveSteinWeissSolution α β p₁ p₂ Λ u v) (hn : 1 ≤ n) (hΛ : 0 < Λ) :
    Integrable (fun y ↦ (1 + ‖y‖ ^ Λ) * (u y) ^ (-p₁) * ‖y‖ ^ α) volume :=
  h.isAEPositiveSteinWeissSolution.integrable_one_add_norm_rpow_left hn hΛ

/-- Global Lebesgue integrability of $v(y)^{-p_2} \|y\|^\beta$ for a pointwise positive
Stein–Weiss solution pair with $n \ge 1$ and $\Lambda > 0$. -/
theorem IsPositiveSteinWeissSolution.integrable_rpow_mul_norm_rpow_right {n : ℕ}
    {α β p₁ p₂ Λ : ℝ} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsPositiveSteinWeissSolution α β p₁ p₂ Λ u v) (hn : 1 ≤ n) (hΛ : 0 < Λ) :
    Integrable (fun y ↦ (v y) ^ (-p₂) * ‖y‖ ^ β) volume :=
  h.isAEPositiveSteinWeissSolution.integrable_rpow_mul_norm_rpow_right hn hΛ

/-- Global Lebesgue integrability of $u(y)^{-p_1} \|y\|^\alpha$ for a pointwise positive
Stein–Weiss solution pair with $n \ge 1$ and $\Lambda > 0$. -/
theorem IsPositiveSteinWeissSolution.integrable_rpow_mul_norm_rpow_left {n : ℕ}
    {α β p₁ p₂ Λ : ℝ} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsPositiveSteinWeissSolution α β p₁ p₂ Λ u v) (hn : 1 ≤ n) (hΛ : 0 < Λ) :
    Integrable (fun y ↦ (u y) ^ (-p₁) * ‖y‖ ^ α) volume :=
  h.isAEPositiveSteinWeissSolution.integrable_rpow_mul_norm_rpow_left hn hΛ

/-- Global Lebesgue integrability of $\|y\|^\Lambda v(y)^{-p_2} \|y\|^\beta$ for a pointwise
positive Stein–Weiss solution pair with $n \ge 1$ and $\Lambda > 0$. -/
theorem IsPositiveSteinWeissSolution.integrable_norm_rpow_mul_right {n : ℕ}
    {α β p₁ p₂ Λ : ℝ} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsPositiveSteinWeissSolution α β p₁ p₂ Λ u v) (hn : 1 ≤ n) (hΛ : 0 < Λ) :
    Integrable (fun y ↦ ‖y‖ ^ Λ * (v y) ^ (-p₂) * ‖y‖ ^ β) volume :=
  h.isAEPositiveSteinWeissSolution.integrable_norm_rpow_mul_right hn hΛ

/-- Global Lebesgue integrability of $\|y\|^\Lambda u(y)^{-p_1} \|y\|^\alpha$ for a pointwise
positive Stein–Weiss solution pair with $n \ge 1$ and $\Lambda > 0$. -/
theorem IsPositiveSteinWeissSolution.integrable_norm_rpow_mul_left {n : ℕ}
    {α β p₁ p₂ Λ : ℝ} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsPositiveSteinWeissSolution α β p₁ p₂ Λ u v) (hn : 1 ≤ n) (hΛ : 0 < Λ) :
    Integrable (fun y ↦ ‖y‖ ^ Λ * (u y) ^ (-p₁) * ‖y‖ ^ α) volume :=
  h.isAEPositiveSteinWeissSolution.integrable_norm_rpow_mul_left hn hΛ

end Integrability

/-! ### Uniform positivity and growth bounds (`\label{601}`) -/

section PositivityAndBounds

private lemma ae_lower_bound_on_ball_two {n : ℕ} {α β p₁ p₂ Λ : ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsAEPositiveSteinWeissSolution α β p₁ p₂ Λ u v) (hp₂ : 0 < p₂)
    {M : ℝ} (hM : ∀ᵐ y ∂(volume.restrict (Metric.ball 0 3)), |v y| ≤ M)
    {z : EuclideanSpace ℝ (Fin n)} (hz : ‖z‖ = 2) :
    (∀ y ∈ Metric.ball z (1 / 2), 3 / 2 ≤ ‖y‖ ∧ ‖y‖ ≤ 5 / 2) ∧
      ∀ᵐ y ∂(volume.restrict (Metric.ball z (1 / 2))),
        M ^ (-p₂) * min ((3 / 2 : ℝ) ^ β) ((5 / 2 : ℝ) ^ β) ≤ (v y) ^ (-p₂) * ‖y‖ ^ β := by
  have hsub : Metric.ball z (1 / 2) ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 3 := by
    intro y hy
    rw [Metric.mem_ball, dist_zero_right]
    have hd : ‖y - z‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
    calc
      ‖y‖ = ‖z + (y - z)‖ := by rw [add_sub_cancel]
      _ ≤ ‖z‖ + ‖y - z‖ := norm_add_le _ _
      _ < 3 := by linarith
  have hbounds : ∀ y ∈ Metric.ball z (1 / 2), 3 / 2 ≤ ‖y‖ ∧ ‖y‖ ≤ 5 / 2 := by
    intro y hy
    have hd : ‖y - z‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
    constructor
    · have hle : ‖z‖ - ‖y - z‖ ≤ ‖y‖ := by linarith [norm_sub_norm_le z y, norm_sub_rev y z]
      linarith
    · have hle : ‖y‖ ≤ ‖z‖ + ‖y - z‖ := by
        calc
          ‖y‖ = ‖z + (y - z)‖ := by rw [add_sub_cancel]
          _ ≤ ‖z‖ + ‖y - z‖ := norm_add_le _ _
      linarith
  refine ⟨hbounds, ?_⟩
  have hM_sub : ∀ᵐ y ∂(volume.restrict (Metric.ball z (1 / 2))), |v y| ≤ M :=
    ae_restrict_of_ae_restrict_of_subset hsub hM
  filter_upwards [hM_sub, ae_restrict_mem measurableSet_ball] with y hyM hyB
  obtain ⟨hy_lo, hy_hi⟩ := hbounds y hyB
  have hy_ne : y ≠ 0 := by
    intro hy0
    rw [hy0, norm_zero] at hy_lo
    linarith
  have hvpos : 0 < v y := h.pos_right hy_ne
  have hvle : v y ≤ M := (le_abs_self (v y)).trans hyM
  have hvp : M ^ (-p₂) ≤ (v y) ^ (-p₂) :=
    Real.rpow_le_rpow_of_nonpos hvpos hvle (neg_nonpos.mpr hp₂.le)
  have hyβ : min ((3 / 2 : ℝ) ^ β) ((5 / 2 : ℝ) ^ β) ≤ ‖y‖ ^ β := by
    rcases le_total 0 β with hβ0 | hβ0
    · exact (min_le_left _ _).trans (Real.rpow_le_rpow (by norm_num) hy_lo hβ0)
    · exact (min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos (by linarith) hy_hi hβ0)
  refine mul_le_mul hvp hyβ (by positivity) (Real.rpow_nonneg hvpos.le (-p₂))

/-- For an almost-everywhere positive Stein–Weiss solution pair with $n \ge 1$, $p_2 > 0$, and
$\Lambda > 0$, the integral $\int_{\mathbb{R}^n} v(y)^{-p_2} \|y\|^\beta \, dy$ is strictly
positive. -/
theorem IsAEPositiveSteinWeissSolution.integral_rpow_mul_norm_rpow_pos_right {n : ℕ}
    {α β p₁ p₂ Λ : ℝ} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsAEPositiveSteinWeissSolution α β p₁ p₂ Λ u v) (hn : 1 ≤ n) (hp₂ : 0 < p₂)
    (hΛ : 0 < Λ) :
    0 < ∫ y, (v y) ^ (-p₂) * ‖y‖ ^ β := by
  obtain ⟨M, hM_pos, hM⟩ := h.memLocLinfty_right.exists_ae_le_on_ball (by norm_num : (0 : ℝ) < 3)
  let z : EuclideanSpace ℝ (Fin n) := (2 : ℝ) • stdUnitVec hn
  have hz : ‖z‖ = 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), norm_stdUnitVec hn, mul_one]
  obtain ⟨_, h_ae⟩ := ae_lower_bound_on_ball_two h hp₂ hM hz
  let δ : ℝ := M ^ (-p₂) * min ((3 / 2 : ℝ) ^ β) ((5 / 2 : ℝ) ^ β)
  have hδ : 0 < δ := by positivity
  have hint := h.integrable_rpow_mul_norm_rpow_right hn hΛ
  have hvol_pos : 0 < volume.real (Metric.ball z (1 / 2)) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume z (by norm_num)).ne'
      measure_ball_lt_top.ne
  have hconst_le :
      ∫ _ in Metric.ball z (1 / 2), δ ≤ ∫ y in Metric.ball z (1 / 2), (v y) ^ (-p₂) * ‖y‖ ^ β :=
    setIntegral_mono_ae_restrict
      (integrableOn_const measure_ball_lt_top.ne) hint.integrableOn h_ae
  rw [setIntegral_const, smul_eq_mul] at hconst_le
  have hnonneg : (fun _ ↦ (0 : ℝ)) ≤ᵐ[volume] fun y ↦ (v y) ^ (-p₂) * ‖y‖ ^ β :=
    Eventually.of_forall fun y ↦
      mul_nonneg (Real.rpow_nonneg (h.nonneg_right y) _) (Real.rpow_nonneg (norm_nonneg y) _)
  exact (mul_pos hvol_pos hδ).trans_le (hconst_le.trans (setIntegral_le_integral hint hnonneg))

/-- For an almost-everywhere positive Stein–Weiss solution pair with $n \ge 1$, $p_1 > 0$, and
$\Lambda > 0$, the integral $\int_{\mathbb{R}^n} u(y)^{-p_1} \|y\|^\alpha \, dy$ is strictly
positive. -/
theorem IsAEPositiveSteinWeissSolution.integral_rpow_mul_norm_rpow_pos_left {n : ℕ}
    {α β p₁ p₂ Λ : ℝ} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsAEPositiveSteinWeissSolution α β p₁ p₂ Λ u v) (hn : 1 ≤ n) (hp₁ : 0 < p₁)
    (hΛ : 0 < Λ) :
    0 < ∫ y, (u y) ^ (-p₁) * ‖y‖ ^ α :=
  h.symm.integral_rpow_mul_norm_rpow_pos_right hn hp₁ hΛ

/-- For a pointwise positive Stein–Weiss solution pair with $n \ge 1$, $p_2 > 0$, and
$\Lambda > 0$, the integral $\int_{\mathbb{R}^n} v(y)^{-p_2} \|y\|^\beta \, dy$ is strictly
positive. -/
theorem IsPositiveSteinWeissSolution.integral_rpow_mul_norm_rpow_pos_right {n : ℕ}
    {α β p₁ p₂ Λ : ℝ} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsPositiveSteinWeissSolution α β p₁ p₂ Λ u v) (hn : 1 ≤ n) (hp₂ : 0 < p₂)
    (hΛ : 0 < Λ) :
    0 < ∫ y, (v y) ^ (-p₂) * ‖y‖ ^ β :=
  h.isAEPositiveSteinWeissSolution.integral_rpow_mul_norm_rpow_pos_right hn hp₂ hΛ

/-- For a pointwise positive Stein–Weiss solution pair with $n \ge 1$, $p_1 > 0$, and
$\Lambda > 0$, the integral $\int_{\mathbb{R}^n} u(y)^{-p_1} \|y\|^\alpha \, dy$ is strictly
positive. -/
theorem IsPositiveSteinWeissSolution.integral_rpow_mul_norm_rpow_pos_left {n : ℕ}
    {α β p₁ p₂ Λ : ℝ} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsPositiveSteinWeissSolution α β p₁ p₂ Λ u v) (hn : 1 ≤ n) (hp₁ : 0 < p₁)
    (hΛ : 0 < Λ) :
    0 < ∫ y, (u y) ^ (-p₁) * ‖y‖ ^ α :=
  h.isAEPositiveSteinWeissSolution.integral_rpow_mul_norm_rpow_pos_left hn hp₁ hΛ

/-- Two-sided polynomial growth bounds for the reversed Stein–Weiss potential of $v$ in an
almost-everywhere positive solution pair with $n \ge 1$, $p_2 > 0$, and $\Lambda > 0$. -/
theorem IsAEPositiveSteinWeissSolution.exists_reversedSteinWeissPot_bounds_right {n : ℕ}
    {α β p₁ p₂ Λ : ℝ} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsAEPositiveSteinWeissSolution α β p₁ p₂ Λ u v) (hn : 1 ≤ n) (hp₂ : 0 < p₂)
    (hΛ : 0 < Λ) :
    ∃ C₁ > 0, ∀ x,
      C₁⁻¹ * (1 + ‖x‖ ^ Λ) ≤ reversedSteinWeissPot Λ β p₂ v x ∧
        reversedSteinWeissPot Λ β p₂ v x ≤ C₁ * (1 + ‖x‖ ^ Λ) := by
  obtain ⟨M, hM_pos, hM⟩ := h.memLocLinfty_right.exists_ae_le_on_ball (by norm_num : (0 : ℝ) < 3)
  let e := stdUnitVec hn
  let z₁ : EuclideanSpace ℝ (Fin n) := (2 : ℝ) • e
  let z₂ : EuclideanSpace ℝ (Fin n) := (-2 : ℝ) • e
  have hz₁ : ‖z₁‖ = 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), norm_stdUnitVec hn, mul_one]
  have hz₂ : ‖z₂‖ = 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_neg (by norm_num), norm_stdUnitVec hn]
    norm_num
  let δ : ℝ := M ^ (-p₂) * min ((3 / 2 : ℝ) ^ β) ((5 / 2 : ℝ) ^ β)
  have hδ : 0 < δ := by positivity
  let c₁ : ℝ :=
    min ((3 / 2 : ℝ) ^ Λ / (1 + (4 : ℝ) ^ Λ)) ((3 / 8 : ℝ) ^ Λ / (1 + (4 : ℝ) ^ (-Λ)))
  have hc₁ : 0 < c₁ := by positivity
  let V₀ : ℝ :=
    min (volume.real (Metric.ball z₁ (1 / 2))) (volume.real (Metric.ball z₂ (1 / 2)))
  have hV₁ : 0 < volume.real (Metric.ball z₁ (1 / 2)) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume z₁ (by norm_num)).ne'
      measure_ball_lt_top.ne
  have hV₂ : 0 < volume.real (Metric.ball z₂ (1 / 2)) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume z₂ (by norm_num)).ne'
      measure_ball_lt_top.ne
  have hV₀ : 0 < V₀ := lt_min hV₁ hV₂
  let c : ℝ := V₀ * (c₁ * δ)
  have hc : 0 < c := by positivity
  let I₀ : ℝ := ∫ y, (1 + ‖y‖ ^ Λ) * (v y) ^ (-p₂) * ‖y‖ ^ β
  have hI₀_int := h.integrable_one_add_norm_rpow_right hn hΛ
  let C₂ : ℝ := 2 ^ Λ * I₀
  let C₁ : ℝ := max c⁻¹ (max C₂ 1)
  have hC₁ : 0 < C₁ :=
    (lt_of_lt_of_le (by positivity) (le_max_right _ _)).trans_le (le_max_right _ _)
  refine ⟨C₁, hC₁, fun x ↦ ⟨?_, ?_⟩⟩
  · have hz_choice : (2 ≤ ‖x - z₁‖ ∧ ‖z₁‖ = 2) ∨ (2 ≤ ‖x - z₂‖ ∧ ‖z₂‖ = 2) := by
      have hdiff : z₁ - z₂ = (4 : ℝ) • e := by
        dsimp only [z₁, z₂]
        rw [← sub_smul]
        norm_num
      have h4 : (4 : ℝ) ≤ ‖x - z₁‖ + ‖x - z₂‖ := by
        have hnd : ‖z₁ - z₂‖ = 4 := by
          rw [hdiff, norm_smul, Real.norm_of_nonneg (by norm_num), norm_stdUnitVec hn, mul_one]
        calc
          (4 : ℝ) = ‖z₁ - z₂‖ := hnd.symm
          _ = ‖(x - z₂) - (x - z₁)‖ := by rw [sub_sub_sub_cancel_left]
          _ ≤ ‖x - z₂‖ + ‖x - z₁‖ := norm_sub_le _ _
          _ = ‖x - z₁‖ + ‖x - z₂‖ := add_comm _ _
      by_cases h1 : 2 ≤ ‖x - z₁‖
      · exact Or.inl ⟨h1, hz₁⟩
      · exact Or.inr ⟨by linarith, hz₂⟩
    have hlow_for :
        ∀ z : EuclideanSpace ℝ (Fin n), ‖z‖ = 2 → 2 ≤ ‖x - z‖ →
          V₀ ≤ volume.real (Metric.ball z (1 / 2)) →
          c * (1 + ‖x‖ ^ Λ) ≤ reversedSteinWeissPot Λ β p₂ v x := by
      intro z hz hxz hVz
      obtain ⟨hy_bds, h_ae⟩ := ae_lower_bound_on_ball_two h hp₂ hM hz
      have hkern_ae :
          ∀ᵐ y ∂(volume.restrict (Metric.ball z (1 / 2))),
            c₁ * (1 + ‖x‖ ^ Λ) * δ ≤ ‖x - y‖ ^ Λ * (v y) ^ (-p₂) * ‖y‖ ^ β := by
        filter_upwards [h_ae, ae_restrict_mem measurableSet_ball] with y hy_ae hyB
        obtain ⟨_, hy_hi⟩ := hy_bds y hyB
        have hdy : ‖y - z‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hyB
        have hxy_lo : 3 / 2 ≤ ‖x - y‖ := by
          have htri : ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖ := by
            calc
              ‖x - z‖ = ‖(x - y) + (y - z)‖ := by rw [sub_add_sub_cancel]
              _ ≤ ‖x - y‖ + ‖y - z‖ := norm_add_le _ _
          linarith
        have hkern_lo : c₁ * (1 + ‖x‖ ^ Λ) ≤ ‖x - y‖ ^ Λ := by
          rcases lt_or_ge ‖x‖ 4 with hx4 | hx4
          · have h1x : 1 + ‖x‖ ^ Λ ≤ 1 + (4 : ℝ) ^ Λ := by gcongr
            have h32 : (3 / 2 : ℝ) ^ Λ ≤ ‖x - y‖ ^ Λ :=
              Real.rpow_le_rpow (by norm_num) hxy_lo hΛ.le
            calc
              c₁ * (1 + ‖x‖ ^ Λ) ≤ ((3 / 2 : ℝ) ^ Λ / (1 + (4 : ℝ) ^ Λ)) * (1 + ‖x‖ ^ Λ) :=
                mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
              _ ≤ ((3 / 2 : ℝ) ^ Λ / (1 + (4 : ℝ) ^ Λ)) * (1 + (4 : ℝ) ^ Λ) :=
                mul_le_mul_of_nonneg_left h1x (by positivity)
              _ = (3 / 2 : ℝ) ^ Λ := div_mul_cancel₀ _ (by positivity)
              _ ≤ ‖x - y‖ ^ Λ := h32
          · have hxy_x : (3 / 8 : ℝ) * ‖x‖ ≤ ‖x - y‖ := by
              have htri : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by
                calc
                  ‖x‖ = ‖(x - y) + y‖ := by rw [sub_add_cancel]
                  _ ≤ ‖x - y‖ + ‖y‖ := norm_add_le _ _
              linarith
            have h1_pow : 1 ≤ (4 : ℝ) ^ (-Λ) * ‖x‖ ^ Λ := by
              have h4x : (4 : ℝ) ^ Λ ≤ ‖x‖ ^ Λ := Real.rpow_le_rpow (by norm_num) hx4 hΛ.le
              calc
                (1 : ℝ) = (4 : ℝ) ^ (-Λ) * (4 : ℝ) ^ Λ := by
                  rw [Real.rpow_neg (by norm_num), inv_mul_cancel₀ (by positivity)]
                _ ≤ (4 : ℝ) ^ (-Λ) * ‖x‖ ^ Λ := mul_le_mul_of_nonneg_left h4x (by positivity)
            have h1x : 1 + ‖x‖ ^ Λ ≤ (1 + (4 : ℝ) ^ (-Λ)) * ‖x‖ ^ Λ := by linarith
            have h38 : (3 / 8 : ℝ) ^ Λ * ‖x‖ ^ Λ ≤ ‖x - y‖ ^ Λ := by
              rw [← Real.mul_rpow (by norm_num) (norm_nonneg x)]
              exact Real.rpow_le_rpow (by positivity) hxy_x hΛ.le
            calc
              c₁ * (1 + ‖x‖ ^ Λ)
                  ≤ ((3 / 8 : ℝ) ^ Λ / (1 + (4 : ℝ) ^ (-Λ))) * (1 + ‖x‖ ^ Λ) :=
                mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
              _ ≤ ((3 / 8 : ℝ) ^ Λ / (1 + (4 : ℝ) ^ (-Λ))) *
                  ((1 + (4 : ℝ) ^ (-Λ)) * ‖x‖ ^ Λ) :=
                mul_le_mul_of_nonneg_left h1x (by positivity)
              _ = (3 / 8 : ℝ) ^ Λ * ‖x‖ ^ Λ := by
                rw [← mul_assoc, div_mul_cancel₀ _ (by positivity)]
              _ ≤ ‖x - y‖ ^ Λ := h38
        have hrhs :
            c₁ * (1 + ‖x‖ ^ Λ) * δ ≤ ‖x - y‖ ^ Λ * ((v y) ^ (-p₂) * ‖y‖ ^ β) :=
          mul_le_mul hkern_lo hy_ae hδ.le (Real.rpow_nonneg (norm_nonneg _) Λ)
        linarith [show ‖x - y‖ ^ Λ * ((v y) ^ (-p₂) * ‖y‖ ^ β) =
          ‖x - y‖ ^ Λ * (v y) ^ (-p₂) * ‖y‖ ^ β by ring]
      have hint_x := h.integrable_left hn hΛ x
      have hconst_le :
          ∫ _ in Metric.ball z (1 / 2), (c₁ * (1 + ‖x‖ ^ Λ) * δ) ≤
            ∫ y in Metric.ball z (1 / 2), ‖x - y‖ ^ Λ * (v y) ^ (-p₂) * ‖y‖ ^ β :=
        setIntegral_mono_ae_restrict (integrableOn_const measure_ball_lt_top.ne)
          hint_x.integrableOn hkern_ae
      rw [setIntegral_const, smul_eq_mul] at hconst_le
      have hnonneg :
          (fun _ ↦ (0 : ℝ)) ≤ᵐ[volume] fun y ↦ ‖x - y‖ ^ Λ * (v y) ^ (-p₂) * ‖y‖ ^ β :=
        Eventually.of_forall fun y ↦
          mul_nonneg
            (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) Λ)
              (Real.rpow_nonneg (h.nonneg_right y) _))
            (Real.rpow_nonneg (norm_nonneg y) _)
      have hset_le :
          volume.real (Metric.ball z (1 / 2)) * (c₁ * (1 + ‖x‖ ^ Λ) * δ) ≤
            reversedSteinWeissPot Λ β p₂ v x := by
        rw [reversedSteinWeissPot_def]
        exact hconst_le.trans (setIntegral_le_integral hint_x hnonneg)
      have hc_le : c * (1 + ‖x‖ ^ Λ) ≤
          volume.real (Metric.ball z (1 / 2)) * (c₁ * (1 + ‖x‖ ^ Λ) * δ) := by
        have hpos_r : 0 ≤ c₁ * (1 + ‖x‖ ^ Λ) * δ := by positivity
        calc
          c * (1 + ‖x‖ ^ Λ) = V₀ * (c₁ * (1 + ‖x‖ ^ Λ) * δ) := by dsimp only [c]; ring
          _ ≤ volume.real (Metric.ball z (1 / 2)) * (c₁ * (1 + ‖x‖ ^ Λ) * δ) :=
            mul_le_mul_of_nonneg_right hVz hpos_r
      exact hc_le.trans hset_le
    have hlow : c * (1 + ‖x‖ ^ Λ) ≤ reversedSteinWeissPot Λ β p₂ v x := by
      rcases hz_choice with ⟨h1, hz1⟩ | ⟨h2, hz2⟩
      · exact hlow_for z₁ hz1 h1 (min_le_left _ _)
      · exact hlow_for z₂ hz2 h2 (min_le_right _ _)
    have hinv : C₁⁻¹ ≤ c := by
      have hc_inv : c⁻¹ ≤ C₁ := le_max_left _ _
      simpa using inv_anti₀ (inv_pos.mpr hc) hc_inv
    exact (mul_le_mul_of_nonneg_right hinv (by positivity)).trans hlow
  · have hint_x := h.integrable_left hn hΛ x
    have hmono :
        ∫ y, ‖x - y‖ ^ Λ * (v y) ^ (-p₂) * ‖y‖ ^ β ≤
          ∫ y, (2 ^ Λ * (1 + ‖x‖ ^ Λ)) * ((1 + ‖y‖ ^ Λ) * (v y) ^ (-p₂) * ‖y‖ ^ β) := by
      refine integral_mono hint_x (hI₀_int.const_mul _) fun y ↦ ?_
      have hvy : 0 ≤ (v y) ^ (-p₂) * ‖y‖ ^ β :=
        mul_nonneg (Real.rpow_nonneg (h.nonneg_right y) _) (Real.rpow_nonneg (norm_nonneg y) _)
      calc
        ‖x - y‖ ^ Λ * (v y) ^ (-p₂) * ‖y‖ ^ β
            = ‖x - y‖ ^ Λ * ((v y) ^ (-p₂) * ‖y‖ ^ β) := by ring
        _ ≤ (2 ^ Λ * (1 + ‖x‖ ^ Λ) * (1 + ‖y‖ ^ Λ)) * ((v y) ^ (-p₂) * ‖y‖ ^ β) :=
          mul_le_mul_of_nonneg_right (norm_sub_rpow_le hΛ x y) hvy
        _ = 2 ^ Λ * (1 + ‖x‖ ^ Λ) * ((1 + ‖y‖ ^ Λ) * (v y) ^ (-p₂) * ‖y‖ ^ β) := by ring
    rw [integral_const_mul] at hmono
    have hC₂_le : C₂ ≤ C₁ := (le_max_left C₂ 1).trans (le_max_right c⁻¹ _)
    calc
      reversedSteinWeissPot Λ β p₂ v x
          ≤ 2 ^ Λ * (1 + ‖x‖ ^ Λ) * I₀ := by rw [reversedSteinWeissPot_def]; exact hmono
      _ = C₂ * (1 + ‖x‖ ^ Λ) := by dsimp only [C₂]; ring
      _ ≤ C₁ * (1 + ‖x‖ ^ Λ) := mul_le_mul_of_nonneg_right hC₂_le (by positivity)

/-- Two-sided polynomial growth bounds for the reversed Stein–Weiss potential of $u$ in an
almost-everywhere positive solution pair with $n \ge 1$, $p_1 > 0$, and $\Lambda > 0$. -/
theorem IsAEPositiveSteinWeissSolution.exists_reversedSteinWeissPot_bounds_left {n : ℕ}
    {α β p₁ p₂ Λ : ℝ} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsAEPositiveSteinWeissSolution α β p₁ p₂ Λ u v) (hn : 1 ≤ n) (hp₁ : 0 < p₁)
    (hΛ : 0 < Λ) :
    ∃ C₁ > 0, ∀ x,
      C₁⁻¹ * (1 + ‖x‖ ^ Λ) ≤ reversedSteinWeissPot Λ α p₁ u x ∧
        reversedSteinWeissPot Λ α p₁ u x ≤ C₁ * (1 + ‖x‖ ^ Λ) :=
  h.symm.exists_reversedSteinWeissPot_bounds_right hn hp₁ hΛ

/-- Strict positivity everywhere of the reversed Stein–Weiss potential of $v$ for an
almost-everywhere positive solution pair with $n \ge 1$, $p_2 > 0$, and $\Lambda > 0$. -/
theorem IsAEPositiveSteinWeissSolution.reversedSteinWeissPot_pos_right {n : ℕ}
    {α β p₁ p₂ Λ : ℝ} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsAEPositiveSteinWeissSolution α β p₁ p₂ Λ u v) (hn : 1 ≤ n) (hp₂ : 0 < p₂)
    (hΛ : 0 < Λ) (x : EuclideanSpace ℝ (Fin n)) :
    0 < reversedSteinWeissPot Λ β p₂ v x := by
  obtain ⟨C₁, hC₁, hbd⟩ := h.exists_reversedSteinWeissPot_bounds_right hn hp₂ hΛ
  exact lt_of_lt_of_le (by positivity) (hbd x).1

/-- Strict positivity everywhere of the reversed Stein–Weiss potential of $u$ for an
almost-everywhere positive solution pair with $n \ge 1$, $p_1 > 0$, and $\Lambda > 0$. -/
theorem IsAEPositiveSteinWeissSolution.reversedSteinWeissPot_pos_left {n : ℕ}
    {α β p₁ p₂ Λ : ℝ} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsAEPositiveSteinWeissSolution α β p₁ p₂ Λ u v) (hn : 1 ≤ n) (hp₁ : 0 < p₁)
    (hΛ : 0 < Λ) (x : EuclideanSpace ℝ (Fin n)) :
    0 < reversedSteinWeissPot Λ α p₁ u x :=
  h.symm.reversedSteinWeissPot_pos_right hn hp₁ hΛ x

end PositivityAndBounds

end Papers.arxiv_2607_05922
