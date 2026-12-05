module
/- Source paper attribution (adapted work):
Authors: Dongxing Li, Songxiao Li, Weiye Pan, Hasi Wulan, and Mengmeng Zhou.
Title: Norm of the generalized Hilbert operator on weighted Bergman spaces.
Source: arXiv:2609.04833v1, https://arxiv.org/abs/2609.04833v1.
Copyright (c) 2026 Dongxing Li, Songxiao Li, Weiye Pan, Hasi Wulan, and Mengmeng Zhou.
License: Creative Commons Attribution 4.0 International (CC BY 4.0),
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode).
Distributed WITHOUT WARRANTY OF ANY KIND (CC BY 4.0 Section 5).
Modifications: Adapted and formalized in Lean 4 by Formal Papers; no endorsement by the original
authors is implied. -/

public import Papers.arxiv_2609_04833.SliceGeometry

import PaperLib.Analysis.Complex.DiskSpace.BergmanDensity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Upper Bounds for the Norm of $\mathcal{H}_b$ on $A_\alpha^p(\mathbb{D})$ ($\alpha \ge 0$)

Establishes all five operator-norm upper-bound regimes (i)--(v) for the generalized Hilbert
operator $\mathcal{H}_b$ (`genHilbertCLM`) on the weighted Bergman spaces
$A_\alpha^p(\mathbb{D})$ (`Complex.DiskWeightedBergmanSpace p α`) when $\alpha \ge 0$ and
$\alpha + 2 < p(b + 1)$.

## Main declarations

* `Papers.«arxiv-2609.04833».norm_genHilbertCLM_le_of_two_mul_le`:
  regime (i) $p \ge 2(\alpha + 2)$, giving
  $\|\mathcal{H}_b\|_{A_\alpha^p \to A_\alpha^p} \le
  B(\frac{\alpha + 2}{p}, b + 1 - \frac{\alpha + 2}{p})$.
* `Papers.«arxiv-2609.04833».norm_genHilbertCLM_le_of_add_three_le`:
  regime (ii) $\alpha + 3 \le p$, giving
  $\|\mathcal{H}_b\|_{A_\alpha^p \to A_\alpha^p} \le 2^{\frac{\alpha + 1}{p}}
  B(\frac{\alpha + 2}{p}, b + 1 - \frac{\alpha + 2}{p})$.
* `Papers.«arxiv-2609.04833».norm_genHilbertCLM_le_of_add_two_lt_add_three`:
  regime (iii) $\alpha + 2 < p < \alpha + 3$, giving
  $\|\mathcal{H}_b\|_{A_\alpha^p \to A_\alpha^p} \le
  B(\frac{\alpha + 2}{p}, b + 1 - \frac{\alpha + 2}{p}) +
  2^{\frac{2(\alpha + 2)}{p} - 1} B(1 - \frac{\alpha + 2}{p}, b + \frac{\alpha + 2}{p})$.
* `Papers.«arxiv-2609.04833».norm_genHilbertCLM_le_of_max_lt_le`:
  regime (iv) $\max\{\frac{\alpha + 2}{b + 1}, 2\} < p \le \alpha + 2$, giving
  $\|\mathcal{H}_b\|_{A_\alpha^p \to A_\alpha^p} \le
  2^{\frac{2(\alpha + 2)}{p} - 1} B(\frac{\alpha + 2}{p}, b + 1 - \frac{\alpha + 2}{p}) +
  2^{\frac{3\alpha + 8}{p} - 2} B(1 - \frac{2}{p}, b + \frac{2}{p})$.
* `Papers.«arxiv-2609.04833».norm_genHilbertCLM_le_sum_add_backwardShift`:
  regime (v) $b > 0$ via the $\lceil b \rceil$-term Taylor--backward-shift decomposition and
  hypergeometric monomial integrals.
* `Papers.«arxiv-2609.04833».remark_3_1`:
  Remark 3.1 ($b = 0$ and $\alpha \ge 0$ excludes $(\alpha + 2)/(b + 1) < p \le 2$).

## Source correspondence

Formalizes Section 3, lines 750--779 and 822--1048 (`\label{thm3}` cases (i)--(v), `\label{eq2}`,
`\label{eq303}`, `\label{eq5}`, `\label{eqxy}`, `\label{eq7}`, `\label{eq-3.19}`, `\label{eq-3.20}`,
`\label{eqi1i2}`, `\label{eqi1}`, `\label{eqi2}`, and Remark 3.1) of
`GeneralizedhilbertOperators+20260802.tex`.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal Real ComplexConjugate

namespace Papers.arxiv_2609_04833

private lemma p_pos_ub {p : ℝ} [Fact (1 ≤ p)] : 0 < p :=
  lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p)

private lemma alpha_add_one_pos_ub {α : ℝ} [Fact (-1 < α)] : 0 < α + 1 := by
  linarith [(Fact.out : -1 < α)]

private lemma add_rpow_le_rpow_add_ub {x y β : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hβ1 : β ≤ 1) : (x + y) ^ β ≤ x ^ β + y ^ β := by
  rcases hx.eq_or_lt with rfl | hxpos
  · rw [zero_add]; linarith [Real.rpow_nonneg le_rfl β]
  rcases hy.eq_or_lt with rfl | hypos
  · rw [add_zero]; linarith [Real.rpow_nonneg le_rfl β]
  have hxy : 0 < x + y := add_pos hxpos hypos
  have h1 : x * (x + y) ^ (β - 1) ≤ x ^ β := calc
    x * (x + y) ^ (β - 1) ≤ x * x ^ (β - 1) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hxpos (by linarith) (sub_nonpos.mpr hβ1)) hxpos.le
    _ = x ^ β := by rw [mul_comm, ← Real.rpow_add_one hxpos.ne', sub_add_cancel]
  have h2 : y * (x + y) ^ (β - 1) ≤ y ^ β := calc
    y * (x + y) ^ (β - 1) ≤ y * y ^ (β - 1) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hypos (by linarith) (sub_nonpos.mpr hβ1)) hypos.le
    _ = y ^ β := by rw [mul_comm, ← Real.rpow_add_one hypos.ne', sub_add_cancel]
  have hsplit : (x + y) ^ β = x * (x + y) ^ (β - 1) + y * (x + y) ^ (β - 1) := by
    rw [← add_mul, mul_comm, ← Real.rpow_add_one hxy.ne', sub_add_cancel]
  linarith

private lemma add_rpow_le_two_rpow_mul_add_ub {x y γ : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hγ : 0 ≤ γ) : (x + y) ^ γ ≤ 2 ^ γ * (x ^ γ + y ^ γ) := by
  have hxy : x + y ≤ 2 * max x y := by linarith [le_max_left x y, le_max_right x y]
  calc (x + y) ^ γ ≤ (2 * max x y) ^ γ := Real.rpow_le_rpow (add_nonneg hx hy) hxy hγ
    _ = 2 ^ γ * (max x y) ^ γ := Real.mul_rpow zero_le_two (hx.trans (le_max_left x y))
    _ ≤ 2 ^ γ * (x ^ γ + y ^ γ) := by
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg zero_le_two _)
      rcases le_total x y with hle | hle
      · rw [max_eq_right hle]; linarith [Real.rpow_nonneg hx γ]
      · rw [max_eq_left hle]; linarith [Real.rpow_nonneg hy γ]

private lemma integral_Ioo_betaKernel_eq {b p α : ℝ} (hα : -1 < α) (hp : 0 < p)
    (hbp : α + 2 < p * (b + 1)) :
    ∫ s in Ioo (0 : ℝ) 1, betaKernel b p α s =
      ProbabilityTheory.beta ((α + 2) / p) (b + 1 - (α + 2) / p) := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    integral_betaKernel_zero_one hα hp hbp]

private lemma integrableOn_Ioo_rpow_sub_one {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    IntegrableOn (fun s : ℝ ↦ s ^ (u - 1) * (1 - s) ^ (v - 1)) (Ioo (0 : ℝ) 1) volume :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
    (TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow hu hv ⟨le_rfl, zero_le_one⟩
      ⟨zero_le_one, le_rfl⟩)

private lemma integral_Ioo_rpow_sub_one {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    ∫ s in Ioo (0 : ℝ) 1, s ^ (u - 1) * (1 - s) ^ (v - 1) = ProbabilityTheory.beta u v := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    TauCeti.integral_rpow_mul_one_sub_rpow hu hv]

private lemma opNorm_genHilbertCLM_le_of_slice_kernel {b p α : ℝ} [Fact (1 ≤ p)]
    [Fact (-1 < α)] (hp : 1 < p) (hbp : α + 2 < p * (b + 1)) {K : ℝ → ℝ} {M : ℝ}
    (hK_int : IntegrableOn K (Ioo (0 : ℝ) 1) volume)
    (hK_nn : ∀ s ∈ Ioo (0 : ℝ) 1, 0 ≤ K s)
    (hslice : ∀ (f : DiskWeightedBergmanSpace p α) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1),
      weightedBergmanNorm p α (genHilbertSliceCLM b p α hs f) ≤
        K s * weightedBergmanNorm p α f)
    (hM : ∫ s in Ioo (0 : ℝ) 1, K s = M) :
    ‖genHilbertCLM b p α hp hbp‖ ≤ M := by
  have hM_nn : 0 ≤ M := hM ▸ setIntegral_nonneg measurableSet_Ioo hK_nn
  refine (opNorm_le_iff_weightedBergmanNorm (genHilbertCLM b p α hp hbp) hM_nn).mpr fun f ↦ ?_
  calc weightedBergmanNorm p α (genHilbertCLM b p α hp hbp f)
      ≤ ∫ s in Ioo (0 : ℝ) 1, K s * weightedBergmanNorm p α f :=
        weightedBergmanNorm_genHilbertCLM_le_integral_of_bound hp hbp f
          (hK_int.mul_const _) fun s hs ↦ hslice f hs
    _ = M * weightedBergmanNorm p α f := by rw [integral_mul_const, hM]

private lemma setIntegral_sliceImage_norm_rpow_le {p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    (s : ℝ) (f : DiskWeightedBergmanSpace p α) :
    Integrable (fun z : ℂ ↦ ‖f z‖ ^ p * (1 - ‖z‖ ^ 2) ^ α) diskAreaMeasure ∧
      ∫ z in ball (sliceImageCenter s : ℂ) (sliceImageRadius s),
          ‖f z‖ ^ p * (1 - ‖z‖ ^ 2) ^ α ∂diskAreaMeasure ≤
        (α + 1)⁻¹ * weightedBergmanNorm p α f ^ p := by
  have hα1 : 0 < α + 1 := alpha_add_one_pos_ub (α := α)
  have hint : Integrable (fun z : ℂ ↦ ‖f z‖ ^ p * (1 - ‖z‖ ^ 2) ^ α) diskAreaMeasure :=
    (integrable_weightedDiskAreaMeasure_iff.mp f.integrable_norm_rpow).congr
      (ae_mem_ball_diskAreaMeasure.mono fun _ _ ↦ by dsimp only; rw [smul_eq_mul, mul_comm])
  refine ⟨hint, ?_⟩
  have hae_nn : ∀ᵐ z ∂diskAreaMeasure, 0 ≤ ‖f z‖ ^ p * (1 - ‖z‖ ^ 2) ^ α :=
    ae_mem_ball_diskAreaMeasure.mono fun z hz ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (Real.rpow_nonneg (by nlinarith [norm_nonneg z, mem_ball_zero_iff.mp hz]) _)
  calc ∫ z in ball (sliceImageCenter s : ℂ) (sliceImageRadius s),
          ‖f z‖ ^ p * (1 - ‖z‖ ^ 2) ^ α ∂diskAreaMeasure
      ≤ ∫ z, ‖f z‖ ^ p * (1 - ‖z‖ ^ 2) ^ α ∂diskAreaMeasure := setIntegral_le_integral hint hae_nn
    _ = ‖f‖ ^ p := (DiskWeightedBergmanSpace.norm_rpow_eq_integral_diskAreaMeasure f).symm
    _ = (α + 1)⁻¹ * weightedBergmanNorm p α f ^ p := by
        rw [weightedBergmanNorm_rpow_eq_integral, ← DiskWeightedBergmanSpace.norm_rpow_eq_integral,
          inv_mul_cancel_left₀ hα1.ne']

/-! ### Regime (i): $p \ge 2(\alpha + 2)$ -/

section RegimeI

/-- **Upper bound in regime (i)**: for `0 ≤ α`, `1 < p`, `α + 2 < p * (b + 1)`, and
`2 * (α + 2) ≤ p`,
`‖genHilbertCLM b p α hp hbp‖ ≤ ProbabilityTheory.beta ((α + 2) / p) (b + 1 - (α + 2) / p)`. -/
theorem norm_genHilbertCLM_le_of_two_mul_le {b p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    (hα : 0 ≤ α) (hp : 1 < p) (hbp : α + 2 < p * (b + 1)) (hpα : 2 * (α + 2) ≤ p) :
    ‖genHilbertCLM b p α hp hbp‖ ≤
      ProbabilityTheory.beta ((α + 2) / p) (b + 1 - (α + 2) / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hα' : -1 < α := Fact.out
  have hα1 : 0 < α + 1 := alpha_add_one_pos_ub (α := α)
  refine opNorm_genHilbertCLM_le_of_slice_kernel hp hbp
    (integrableOn_Ioo_betaKernel hα' hp0 hbp)
    (fun s hs ↦ betaKernel_nonneg b p α hs.1.le hs.2.le)
    (fun f {s} hs ↦ ?_) (integral_Ioo_betaKernel_eq hα' hp0 hbp)
  obtain ⟨hF_int, hF_le⟩ := setIntegral_sliceImage_norm_rpow_le s f
  have hβ_pos : 0 < betaKernel b p α s := betaKernel_pos b p α hs.1 hs.2
  have hDs : ∫ z in ball (sliceImageCenter s : ℂ) (sliceImageRadius s),
        ‖z‖ ^ (p - 4 - 2 * α) * ‖f z‖ ^ p *
          ((sliceImageRadius s ^ 2 - ‖z - (sliceImageCenter s : ℂ)‖ ^ 2) /
            sliceImageRadius s) ^ α ∂diskAreaMeasure ≤
      (α + 1)⁻¹ * weightedBergmanNorm p α f ^ p := by
    refine (setIntegral_mono_on (integrableOn_sliceImage_factored hs f) hF_int.integrableOn
      isOpen_ball.measurableSet fun z hz ↦ ?_).trans hF_le
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp (mem_ball_zero_of_mem_sliceImage hs hz)
    have hzn : 0 < ‖z‖ := (div_pos hs.1 (by linarith [hs.2])).trans
      (div_two_sub_lt_norm_of_mem_sliceImage hs hz)
    have hzpow : ‖z‖ ^ (p - 4 - 2 * α) ≤ 1 := Real.rpow_le_one hzn.le hz1.le (by linarith [hpα])
    have hg_bd : ((sliceImageRadius s ^ 2 - ‖z - (sliceImageCenter s : ℂ)‖ ^ 2) /
        sliceImageRadius s) ^ α ≤ (1 - ‖z‖ ^ 2) ^ α :=
      Real.rpow_le_rpow (sliceImage_sq_diff_div_pos hs hz).le
        (sliceImage_sq_diff_div_le_one_sub_sq hs z) hα
    calc ‖z‖ ^ (p - 4 - 2 * α) * ‖f z‖ ^ p *
            ((sliceImageRadius s ^ 2 - ‖z - (sliceImageCenter s : ℂ)‖ ^ 2) /
              sliceImageRadius s) ^ α
        ≤ 1 * ‖f z‖ ^ p * (1 - ‖z‖ ^ 2) ^ α :=
          mul_le_mul (mul_le_mul_of_nonneg_right hzpow (Real.rpow_nonneg (norm_nonneg _) _)) hg_bd
            (Real.rpow_nonneg (sliceImage_sq_diff_div_pos hs hz).le _)
            (by positivity)
      _ = ‖f z‖ ^ p * (1 - ‖z‖ ^ 2) ^ α := by ring
  have hrpow : weightedBergmanNorm p α (genHilbertSliceCLM b p α hs f) ^ p ≤
      (betaKernel b p α s * weightedBergmanNorm p α f) ^ p := by
    rw [weightedBergmanNorm_rpow_genHilbertSliceCLM_eq_factored b hs f, div_eq_mul_inv,
      inv_s_one_sub_eq_betaKernel_rpow hs hp0,
      Real.mul_rpow hβ_pos.le (weightedBergmanNorm_nonneg f)]
    calc (α + 1) * betaKernel b p α s ^ p *
            ∫ z in ball (sliceImageCenter s : ℂ) (sliceImageRadius s),
              ‖z‖ ^ (p - 4 - 2 * α) * ‖f z‖ ^ p *
                ((sliceImageRadius s ^ 2 - ‖z - (sliceImageCenter s : ℂ)‖ ^ 2) /
                  sliceImageRadius s) ^ α ∂diskAreaMeasure
        ≤ (α + 1) * betaKernel b p α s ^ p *
            ((α + 1)⁻¹ * weightedBergmanNorm p α f ^ p) :=
          mul_le_mul_of_nonneg_left hDs (mul_nonneg hα1.le (Real.rpow_nonneg hβ_pos.le _))
      _ = betaKernel b p α s ^ p * weightedBergmanNorm p α f ^ p := by
          field_simp [hα1.ne']
  exact (Real.rpow_le_rpow_iff (weightedBergmanNorm_nonneg _)
    (mul_nonneg hβ_pos.le (weightedBergmanNorm_nonneg f)) hp0).mp hrpow

end RegimeI

/-! ### Regime (ii): $\alpha + 3 \le p$ -/

section RegimeII

private lemma integral_Ioo_sq_one_sub_circleAverage_le {p α s : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    (hα : 0 ≤ α) (hs : s ∈ Ioo (0 : ℝ) 1) (f : DiskWeightedBergmanSpace p α) :
    IntegrableOn (fun r : ℝ ↦ 2 * (1 - r) ^ α * Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r)
      (Ioo (s ^ 2) 1) volume ∧
    ∫ r in Ioo (s ^ 2) 1, 2 * (1 - r) ^ α * Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r ≤
      2 * (α + 1)⁻¹ * weightedBergmanNorm p α f ^ p := by
  have hα1 : 0 < α + 1 := alpha_add_one_pos_ub (α := α)
  have hint_sq : IntegrableOn
      (fun r : ℝ ↦ 2 * (1 - r) ^ α * Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r)
      (Ioo (s ^ 2) 1) volume := by
    let p₀ : ℝ := α + 3
    have hp₀_ge : 1 ≤ p₀ := by dsimp [p₀]; linarith
    have hs2 : 0 < s ^ 2 := sq_pos_of_pos hs.1
    have hbase := (integrableOn_radial_circleAverage_weighted f.integrable_norm_rpow).mono_set
      (Ioo_subset_Ioo_left hs2.le)
    have hmono_avg : MonotoneOn (fun r : ℝ ↦ Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r)
        (Ioo (s ^ 2) 1) := fun r₁ hr₁ r₂ hr₂ h12 ↦
      DiskBergmanSpace.circleAverage_norm_rpow_mono f.differentiableOn
        (hs2.trans hr₁.1).le h12 hr₂.2
    have hmeas : AEStronglyMeasurable
        (fun r : ℝ ↦ 2 * (1 - r) ^ α * Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r)
        (volume.restrict (Ioo (s ^ 2) 1)) :=
      ((continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).rpow_const
        fun r (hr : r ∈ Ioo (s ^ 2) 1) ↦ Or.inl (sub_pos.mpr hr.2).ne')).aestronglyMeasurable
        measurableSet_Ioo).mul
        (aemeasurable_restrict_of_monotoneOn measurableSet_Ioo hmono_avg).aestronglyMeasurable
    refine (hbase.const_mul (s ^ 2)⁻¹).mono' hmeas
      ((ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦ ?_)
    have hr0 : 0 < r := hs2.trans hr.1
    have h1r : 0 < 1 - r := sub_pos.mpr hr.2
    have havg_nn : 0 ≤ Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r :=
      Real.circleAverage_nonneg_of_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg h1r.le _))
      havg_nn)]
    have h1r2 : (1 - r) ^ α ≤ (1 - r ^ 2) ^ α := Real.rpow_le_rpow h1r.le (by nlinarith) hα
    have hrinv : 1 ≤ (s ^ 2)⁻¹ * r := by rw [← div_eq_inv_mul, one_le_div hs2]; exact hr.1.le
    calc 2 * (1 - r) ^ α * Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r
        = 1 * ((1 - r) ^ α * (2 * Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r)) := by ring
      _ ≤ ((s ^ 2)⁻¹ * r) *
            ((1 - r ^ 2) ^ α * (2 * Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r)) :=
          mul_le_mul hrinv (mul_le_mul_of_nonneg_right h1r2 (mul_nonneg zero_le_two havg_nn))
            (mul_nonneg (Real.rpow_nonneg h1r.le _) (mul_nonneg zero_le_two havg_nn))
            (mul_nonneg (inv_nonneg.mpr hs2.le) hr0.le)
      _ = (s ^ 2)⁻¹ * (2 * r * (1 - r ^ 2) ^ α *
            Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r) := by ring
  refine ⟨hint_sq, ?_⟩
  have himg : (fun ρ : ℝ ↦ ρ ^ 2) '' Ioo s 1 = Ioo (s ^ 2) 1 := by
    ext r; simp only [mem_image, mem_Ioo]; constructor
    · rintro ⟨ρ, ⟨hρs, hρ1⟩, rfl⟩
      exact ⟨by nlinarith [hs.1], by nlinarith [hs.1]⟩
    · rintro ⟨hrs, hr1⟩
      refine ⟨Real.sqrt r, ⟨?_, ?_⟩, Real.sq_sqrt (by nlinarith [hs.1])⟩
      · rw [← Real.sqrt_sq hs.1.le]; exact Real.sqrt_lt_sqrt (sq_nonneg s) hrs
      · rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by nlinarith [hs.1]) hr1
  have hinj : InjOn (fun ρ : ℝ ↦ ρ ^ 2) (Ioo s 1) := fun x hx y hy hxy ↦ by
    dsimp only at hxy
    nlinarith [hs.1.trans hx.1, hs.1.trans hy.1]
  have hcov := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (f' := fun ρ : ℝ ↦ 2 * ρ)
    (fun ρ _ ↦ by simpa using (hasDerivAt_pow 2 ρ).hasDerivWithinAt) hinj
    (fun r : ℝ ↦ 2 * (1 - r) ^ α * Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r)
  rw [himg] at hcov
  have hsub_int : IntegrableOn
      (fun ρ : ℝ ↦ |2 * ρ| • (2 * (1 - ρ ^ 2) ^ α *
        Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 (ρ ^ 2)))
      (Ioo s 1) volume :=
    (MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
      (f := fun ρ : ℝ ↦ ρ ^ 2) (f' := fun ρ : ℝ ↦ 2 * ρ)
      (fun ρ _ ↦ by simpa using (hasDerivAt_pow 2 ρ).hasDerivWithinAt) hinj
      (g := fun r : ℝ ↦ 2 * (1 - r) ^ α *
        Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r)).mp (himg.symm ▸ hint_sq)
  have hrad_int := integrableOn_radial_circleAverage_weighted f.integrable_norm_rpow
  rw [hcov]
  calc ∫ ρ in Ioo s 1, |2 * ρ| • (2 * (1 - ρ ^ 2) ^ α *
          Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 (ρ ^ 2))
      ≤ ∫ ρ in Ioo s 1, 2 * (2 * ρ * (1 - ρ ^ 2) ^ α *
          Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 ρ) := by
        refine setIntegral_mono_on hsub_int ((hrad_int.mono_set
          (Ioo_subset_Ioo_left hs.1.le)).const_mul 2) measurableSet_Ioo fun ρ hρ ↦ ?_
        have hρ0 : 0 < ρ := hs.1.trans hρ.1
        have havg_le := DiskBergmanSpace.circleAverage_norm_rpow_mono (p := p) f.differentiableOn
          (sq_nonneg ρ) (by nlinarith [hρ0, hρ.2]) hρ.2
        rw [abs_of_pos (by positivity : 0 < 2 * ρ), smul_eq_mul]
        calc 2 * ρ * (2 * (1 - ρ ^ 2) ^ α * Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 (ρ ^ 2))
            = 2 * (2 * ρ * (1 - ρ ^ 2) ^ α) *
                Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 (ρ ^ 2) := by ring
          _ ≤ 2 * (2 * ρ * (1 - ρ ^ 2) ^ α) *
                Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 ρ :=
              mul_le_mul_of_nonneg_left havg_le
                (mul_nonneg zero_le_two (mul_nonneg (by positivity)
                  (Real.rpow_nonneg (by nlinarith [hρ0, hρ.2]) _)))
          _ = 2 * (2 * ρ * (1 - ρ ^ 2) ^ α *
                Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 ρ) := by ring
    _ = 2 * ∫ ρ in Ioo s 1, 2 * ρ * (1 - ρ ^ 2) ^ α *
          Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 ρ := integral_const_mul _ _
    _ ≤ 2 * ∫ ρ in Ioo (0 : ℝ) 1, 2 * ρ * (1 - ρ ^ 2) ^ α *
          Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 ρ := by
        refine mul_le_mul_of_nonneg_left (setIntegral_mono_set hrad_int
          ((ae_restrict_mem measurableSet_Ioo).mono fun ρ hρ ↦ ?_)
          (Eventually.of_forall (Ioo_subset_Ioo_left hs.1.le))) zero_le_two
        exact mul_nonneg (mul_nonneg (by linarith [hρ.1])
          (Real.rpow_nonneg (by nlinarith [hρ.1, hρ.2]) _))
          (Real.circleAverage_nonneg_of_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
    _ = 2 * ‖f‖ ^ p := by
        rw [← integral_weightedDiskAreaMeasure_eq_integral_circleAverage_real
          f.integrable_norm_rpow, DiskWeightedBergmanSpace.norm_rpow_eq_integral]
    _ = 2 * (α + 1)⁻¹ * weightedBergmanNorm p α f ^ p := by
        rw [weightedBergmanNorm_rpow_eq_integral, ← DiskWeightedBergmanSpace.norm_rpow_eq_integral]
        field_simp [hα1.ne']

/-- **Upper bound in regime (ii)**: for `0 ≤ α`, `1 < p`, `α + 2 < p * (b + 1)`, and `α + 3 ≤ p`,
`‖genHilbertCLM b p α hp hbp‖ ≤ 2 ^ ((α + 1) / p) * ProbabilityTheory.beta ((α + 2) / p)
(b + 1 - (α + 2) / p)`. -/
theorem norm_genHilbertCLM_le_of_add_three_le {b p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    (hα : 0 ≤ α) (hp : 1 < p) (hbp : α + 2 < p * (b + 1)) (hpα : α + 3 ≤ p) :
    ‖genHilbertCLM b p α hp hbp‖ ≤
      2 ^ ((α + 1) / p) * ProbabilityTheory.beta ((α + 2) / p) (b + 1 - (α + 2) / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hα' : -1 < α := Fact.out
  have hα1 : 0 < α + 1 := alpha_add_one_pos_ub (α := α)
  refine opNorm_genHilbertCLM_le_of_slice_kernel hp hbp
    ((integrableOn_Ioo_betaKernel hα' hp0 hbp).const_mul (2 ^ ((α + 1) / p)))
    (fun s hs ↦ mul_nonneg (Real.rpow_nonneg zero_le_two _)
      (betaKernel_nonneg b p α hs.1.le hs.2.le))
    (fun f {s} hs ↦ ?_)
    (by rw [integral_const_mul, integral_Ioo_betaKernel_eq hα' hp0 hbp])
  obtain ⟨hint_sq, hsq_le⟩ := integral_Ioo_sq_one_sub_circleAverage_le hα hs f
  have hrad_le : ∫ r in Ioo (s ^ 2) 1,
        2 * r ^ (p - 3 - α) * (1 - r) ^ α * Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r ≤
      2 * (α + 1)⁻¹ * weightedBergmanNorm p α f ^ p := by
    refine (setIntegral_mono_on (integrableOn_radial_circleAverage_Ioo_sq hα hs f) hint_sq
      measurableSet_Ioo fun r hr ↦ ?_).trans hsq_le
    have hr0 : 0 < r := (sq_pos_of_pos hs.1).trans hr.1
    have hrpow : r ^ (p - 3 - α) ≤ 1 := Real.rpow_le_one hr0.le hr.2.le (by linarith [hpα])
    have havg_nn : 0 ≤ Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r :=
      Real.circleAverage_nonneg_of_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    calc 2 * r ^ (p - 3 - α) * (1 - r) ^ α * Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r
        = r ^ (p - 3 - α) * (2 * (1 - r) ^ α * Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r) := by
          ring
      _ ≤ 1 * (2 * (1 - r) ^ α * Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r) :=
          mul_le_mul_of_nonneg_right hrpow
            (mul_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg (sub_pos.mpr hr.2).le _))
              havg_nn)
      _ = 2 * (1 - r) ^ α * Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r := one_mul _
  have hβ_pos : 0 < betaKernel b p α s := betaKernel_pos b p α hs.1 hs.2
  have hrpow : weightedBergmanNorm p α (genHilbertSliceCLM b p α hs f) ^ p ≤
      ((2 ^ ((α + 1) / p) * betaKernel b p α s) * weightedBergmanNorm p α f) ^ p := by
    rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg zero_le_two _) hβ_pos.le)
        (weightedBergmanNorm_nonneg f),
      Real.mul_rpow (Real.rpow_nonneg zero_le_two _) hβ_pos.le,
      ← Real.rpow_mul zero_le_two, div_mul_cancel₀ _ hp0.ne']
    calc weightedBergmanNorm p α (genHilbertSliceCLM b p α hs f) ^ p
        ≤ 2 ^ α * (α + 1) * betaKernel b p α s ^ p *
            ∫ r in Ioo (s ^ 2) 1, 2 * r ^ (p - 3 - α) * (1 - r) ^ α *
              Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r :=
          weightedBergmanNorm_rpow_genHilbertSliceCLM_le_radial b hα hs f
      _ ≤ 2 ^ α * (α + 1) * betaKernel b p α s ^ p *
            (2 * (α + 1)⁻¹ * weightedBergmanNorm p α f ^ p) :=
          mul_le_mul_of_nonneg_left hrad_le
            (mul_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two _) hα1.le)
              (Real.rpow_nonneg hβ_pos.le _))
      _ = 2 ^ (α + 1) * betaKernel b p α s ^ p * weightedBergmanNorm p α f ^ p := by
          rw [Real.rpow_add_one two_ne_zero]; field_simp [hα1.ne']
  exact (Real.rpow_le_rpow_iff (weightedBergmanNorm_nonneg _)
    (mul_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two _) hβ_pos.le)
      (weightedBergmanNorm_nonneg f)) hp0).mp hrpow

end RegimeII

/-! ### Regime (iii): $\alpha + 2 < p < \alpha + 3$ -/

section RegimeIII

/-- **Upper bound in regime (iii)**: for `0 ≤ α`, `1 < p`, `α + 2 < p * (b + 1)`, `α + 2 < p`,
and `p < α + 3`,
`‖genHilbertCLM b p α hp hbp‖ ≤ B((α + 2)/p, b + 1 - (α + 2)/p) +
2 ^ (2 * (α + 2) / p - 1) * B(1 - (α + 2)/p, b + (α + 2)/p)`. -/
theorem norm_genHilbertCLM_le_of_add_two_lt_add_three {b p α : ℝ} [Fact (1 ≤ p)]
    [Fact (-1 < α)] (hα : 0 ≤ α) (hp : 1 < p) (hbp : α + 2 < p * (b + 1))
    (hp_lo : α + 2 < p) (hp_hi : p < α + 3) :
    ‖genHilbertCLM b p α hp hbp‖ ≤
      ProbabilityTheory.beta ((α + 2) / p) (b + 1 - (α + 2) / p) +
        2 ^ (2 * (α + 2) / p - 1) *
          ProbabilityTheory.beta (1 - (α + 2) / p) (b + (α + 2) / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hα' : -1 < α := Fact.out
  have hα1 : 0 < α + 1 := alpha_add_one_pos_ub (α := α)
  have hu_pos : 0 < 1 - (α + 2) / p := by rw [sub_pos, div_lt_one hp0]; exact hp_lo
  have hv_pos : 0 < b + (α + 2) / p := by
    have hmul : 0 < p * (b + (α + 2) / p) := by
      have heq : p * (b + (α + 2) / p) = p * (b + 1) - p + (α + 2) := by
        field_simp [hp0.ne']; ring
      rw [heq]; linarith
    exact pos_of_mul_pos_right hmul hp0.le
  let K : ℝ → ℝ := fun s ↦ betaKernel b p α s +
    2 ^ (2 * (α + 2) / p - 1) * (s ^ ((1 - (α + 2) / p) - 1) * (1 - s) ^ ((b + (α + 2) / p) - 1))
  have hK_int : IntegrableOn K (Ioo (0 : ℝ) 1) volume :=
    (integrableOn_Ioo_betaKernel hα' hp0 hbp).add
      ((integrableOn_Ioo_rpow_sub_one hu_pos hv_pos).const_mul _)
  have hK_eq : ∫ s in Ioo (0 : ℝ) 1, K s =
      ProbabilityTheory.beta ((α + 2) / p) (b + 1 - (α + 2) / p) +
        2 ^ (2 * (α + 2) / p - 1) *
          ProbabilityTheory.beta (1 - (α + 2) / p) (b + (α + 2) / p) := by
    dsimp only [K]
    rw [integral_add (integrableOn_Ioo_betaKernel hα' hp0 hbp)
      ((integrableOn_Ioo_rpow_sub_one hu_pos hv_pos).const_mul _),
      integral_const_mul, integral_Ioo_betaKernel_eq hα' hp0 hbp,
      integral_Ioo_rpow_sub_one hu_pos hv_pos]
  refine opNorm_genHilbertCLM_le_of_slice_kernel hp hbp hK_int
    (fun s hs ↦ add_nonneg (betaKernel_nonneg b p α hs.1.le hs.2.le)
      (mul_nonneg (Real.rpow_nonneg zero_le_two _)
        (mul_nonneg (Real.rpow_nonneg hs.1.le _) (Real.rpow_nonneg (sub_pos.mpr hs.2).le _))))
    (fun f {s} hs ↦ ?_) hK_eq
  have h1s : 0 < 1 - s := sub_pos.mpr hs.2
  have h2s : 0 < 2 - s := by linarith [hs.2]
  obtain ⟨hF_int, hF_le⟩ := setIntegral_sliceImage_norm_rpow_le s f
  have hDs : ∫ z in ball (sliceImageCenter s : ℂ) (sliceImageRadius s),
        ‖z‖ ^ (p - 4 - 2 * α) * ‖f z‖ ^ p *
          ((sliceImageRadius s ^ 2 - ‖z - (sliceImageCenter s : ℂ)‖ ^ 2) /
            sliceImageRadius s) ^ α ∂diskAreaMeasure ≤
      ((2 - s) / s) ^ (2 * α + 4 - p) * ((α + 1)⁻¹ * weightedBergmanNorm p α f ^ p) := by
    calc ∫ z in ball (sliceImageCenter s : ℂ) (sliceImageRadius s),
            ‖z‖ ^ (p - 4 - 2 * α) * ‖f z‖ ^ p *
              ((sliceImageRadius s ^ 2 - ‖z - (sliceImageCenter s : ℂ)‖ ^ 2) /
                sliceImageRadius s) ^ α ∂diskAreaMeasure
        ≤ ∫ z in ball (sliceImageCenter s : ℂ) (sliceImageRadius s),
            ((2 - s) / s) ^ (2 * α + 4 - p) * (‖f z‖ ^ p * (1 - ‖z‖ ^ 2) ^ α) ∂diskAreaMeasure := by
          refine setIntegral_mono_on (integrableOn_sliceImage_factored hs f)
            (hF_int.const_mul _).integrableOn isOpen_ball.measurableSet fun z hz ↦ ?_
          have hlo := div_two_sub_lt_norm_of_mem_sliceImage hs hz
          have hzpow : ‖z‖ ^ (p - 4 - 2 * α) ≤ ((2 - s) / s) ^ (2 * α + 4 - p) := by
            calc ‖z‖ ^ (p - 4 - 2 * α) ≤ (s / (2 - s)) ^ (p - 4 - 2 * α) :=
                  Real.rpow_le_rpow_of_nonpos (div_pos hs.1 h2s) hlo.le (by linarith)
              _ = ((2 - s) / s) ^ (2 * α + 4 - p) := by
                  rw [← inv_div, Real.inv_rpow (div_nonneg h2s.le hs.1.le),
                    ← Real.rpow_neg (div_nonneg h2s.le hs.1.le)]
                  congr 1; ring
          have hg_bd : ((sliceImageRadius s ^ 2 - ‖z - (sliceImageCenter s : ℂ)‖ ^ 2) /
              sliceImageRadius s) ^ α ≤ (1 - ‖z‖ ^ 2) ^ α :=
            Real.rpow_le_rpow (sliceImage_sq_diff_div_pos hs hz).le
              (sliceImage_sq_diff_div_le_one_sub_sq hs z) hα
          calc ‖z‖ ^ (p - 4 - 2 * α) * ‖f z‖ ^ p *
                  ((sliceImageRadius s ^ 2 - ‖z - (sliceImageCenter s : ℂ)‖ ^ 2) /
                    sliceImageRadius s) ^ α
              ≤ ((2 - s) / s) ^ (2 * α + 4 - p) * ‖f z‖ ^ p * (1 - ‖z‖ ^ 2) ^ α :=
                mul_le_mul (mul_le_mul_of_nonneg_right hzpow (Real.rpow_nonneg (norm_nonneg _) _))
                  hg_bd (Real.rpow_nonneg (sliceImage_sq_diff_div_pos hs hz).le _)
                  (mul_nonneg (Real.rpow_nonneg (div_nonneg h2s.le hs.1.le) _)
                    (Real.rpow_nonneg (norm_nonneg _) _))
            _ = ((2 - s) / s) ^ (2 * α + 4 - p) * (‖f z‖ ^ p * (1 - ‖z‖ ^ 2) ^ α) := by ring
      _ ≤ ((2 - s) / s) ^ (2 * α + 4 - p) * ((α + 1)⁻¹ * weightedBergmanNorm p α f ^ p) := by
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left hF_le (Real.rpow_nonneg (div_nonneg h2s.le hs.1.le) _)
  let W : ℝ := (2 - s) ^ (2 * (α + 2) / p - 1) * s ^ (-((α + 2) / p)) * (1 - s) ^ (b - (α + 2) / p)
  have hW_nn : 0 ≤ W := mul_nonneg (mul_nonneg (Real.rpow_nonneg h2s.le _)
    (Real.rpow_nonneg hs.1.le _)) (Real.rpow_nonneg h1s.le _)
  have hWp : weightedBergmanNorm p α (genHilbertSliceCLM b p α hs f) ^ p ≤
      (W * weightedBergmanNorm p α f) ^ p := by
    rw [weightedBergmanNorm_rpow_genHilbertSliceCLM_eq_factored b hs f,
      Real.mul_rpow hW_nn (weightedBergmanNorm_nonneg f)]
    have hWp_eq : W ^ p = (s ^ (p - 2 - α) * (1 - s) ^ (2 - p * b + α))⁻¹ *
        ((2 - s) / s) ^ (2 * α + 4 - p) := by
      dsimp only [W]
      rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg h2s.le _) (Real.rpow_nonneg hs.1.le _))
          (Real.rpow_nonneg h1s.le _),
        Real.mul_rpow (Real.rpow_nonneg h2s.le _) (Real.rpow_nonneg hs.1.le _),
        ← Real.rpow_mul h2s.le, ← Real.rpow_mul hs.1.le, ← Real.rpow_mul h1s.le,
        mul_inv, ← Real.rpow_neg hs.1.le, ← Real.rpow_neg h1s.le,
        Real.div_rpow h2s.le hs.1.le, div_eq_mul_inv (b := s ^ _), ← Real.rpow_neg hs.1.le]
      have he1 : (2 * (α + 2) / p - 1) * p = 2 * α + 4 - p := by field_simp [hp0.ne']; ring
      have he2 : -((α + 2) / p) * p = -(p - 2 - α) + -(2 * α + 4 - p) := by
        field_simp [hp0.ne']; ring
      have he3 : (b - (α + 2) / p) * p = -(2 - p * b + α) := by field_simp [hp0.ne']; ring
      rw [he1, he2, he3, Real.rpow_add hs.1]; ring
    rw [hWp_eq]
    calc (α + 1) / (s ^ (p - 2 - α) * (1 - s) ^ (2 - p * b + α)) *
            ∫ z in ball (sliceImageCenter s : ℂ) (sliceImageRadius s),
              ‖z‖ ^ (p - 4 - 2 * α) * ‖f z‖ ^ p *
                ((sliceImageRadius s ^ 2 - ‖z - (sliceImageCenter s : ℂ)‖ ^ 2) /
                  sliceImageRadius s) ^ α ∂diskAreaMeasure
        ≤ (α + 1) / (s ^ (p - 2 - α) * (1 - s) ^ (2 - p * b + α)) *
            (((2 - s) / s) ^ (2 * α + 4 - p) * ((α + 1)⁻¹ * weightedBergmanNorm p α f ^ p)) :=
          mul_le_mul_of_nonneg_left hDs
            (div_nonneg hα1.le (mul_nonneg (Real.rpow_nonneg hs.1.le _)
              (Real.rpow_nonneg h1s.le _)))
      _ = (s ^ (p - 2 - α) * (1 - s) ^ (2 - p * b + α))⁻¹ *
            ((2 - s) / s) ^ (2 * α + 4 - p) * weightedBergmanNorm p α f ^ p := by
          field_simp [hα1.ne']
  have hslice_W : weightedBergmanNorm p α (genHilbertSliceCLM b p α hs f) ≤
      W * weightedBergmanNorm p α f :=
    (Real.rpow_le_rpow_iff (weightedBergmanNorm_nonneg _)
      (mul_nonneg hW_nn (weightedBergmanNorm_nonneg f)) hp0).mp hWp
  have hW_le_K : W ≤ K s := by
    let β : ℝ := 2 * (α + 2) / p - 1
    have hβ1 : β ≤ 1 := by
      dsimp only [β]; rw [sub_le_iff_le_add, div_le_iff₀ hp0]; linarith
    have hsub : (2 - s) ^ β ≤ s ^ β + 2 ^ β * (1 - s) ^ β := by
      rw [show 2 - s = s + 2 * (1 - s) by ring]
      exact (add_rpow_le_rpow_add_ub hs.1.le (by positivity) hβ1).trans_eq
        (by rw [Real.mul_rpow zero_le_two h1s.le])
    dsimp only [W, K]; rw [betaKernel_def]
    calc (2 - s) ^ β * s ^ (-((α + 2) / p)) * (1 - s) ^ (b - (α + 2) / p)
        ≤ (s ^ β + 2 ^ β * (1 - s) ^ β) * s ^ (-((α + 2) / p)) * (1 - s) ^ (b - (α + 2) / p) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hsub (Real.rpow_nonneg hs.1.le _))
            (Real.rpow_nonneg h1s.le _)
      _ = (s ^ β * s ^ (-((α + 2) / p))) * (1 - s) ^ (b - (α + 2) / p) +
            2 ^ β * (s ^ (-((α + 2) / p)) * ((1 - s) ^ β * (1 - s) ^ (b - (α + 2) / p))) := by ring
      _ = _ := by
          rw [← Real.rpow_add hs.1, ← Real.rpow_add h1s]; dsimp only [β]; ring_nf
  exact hslice_W.trans (mul_le_mul_of_nonneg_right hW_le_K (weightedBergmanNorm_nonneg f))

end RegimeIII

/-! ### Regime (iv): $\max\{\frac{\alpha + 2}{b + 1}, 2\} < p \le \alpha + 2$ -/

section RegimeIV

/-- **Upper bound in regime (iv)**: for `1 < p`, `α + 2 < p * (b + 1)`,
`max ((α + 2) / (b + 1)) 2 < p`, and `p ≤ α + 2`,
`‖genHilbertCLM b p α hp hbp‖ ≤ 2 ^ (2 * (α + 2) / p - 1) * B((α + 2)/p, b + 1 - (α + 2)/p) +
2 ^ ((3 * α + 8) / p - 2) * B(1 - 2 / p, b + 2 / p)`. -/
theorem norm_genHilbertCLM_le_of_max_lt_le {b p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    (hp : 1 < p) (hbp : α + 2 < p * (b + 1))
    (hp_max : max ((α + 2) / (b + 1)) 2 < p) (hp_le : p ≤ α + 2) :
    ‖genHilbertCLM b p α hp hbp‖ ≤
      2 ^ (2 * (α + 2) / p - 1) *
          ProbabilityTheory.beta ((α + 2) / p) (b + 1 - (α + 2) / p) +
        2 ^ ((3 * α + 8) / p - 2) *
          ProbabilityTheory.beta (1 - 2 / p) (b + 2 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp2 : 2 < p := lt_of_le_of_lt (le_max_right _ _) hp_max
  have hα : 0 ≤ α := by linarith
  have hα' : -1 < α := Fact.out
  have hα1 : 0 < α + 1 := alpha_add_one_pos_ub (α := α)
  have hb : 0 < b := pos_of_mul_pos_right (by nlinarith : 0 < p * b) hp0.le
  have hu_pos : 0 < 1 - 2 / p := by rw [sub_pos, div_lt_one hp0]; exact hp2
  have hv_pos : 0 < b + 2 / p := add_pos hb (div_pos two_pos hp0)
  let K : ℝ → ℝ := fun s ↦ 2 ^ (2 * (α + 2) / p - 1) * betaKernel b p α s +
    2 ^ ((3 * α + 8) / p - 2) * (s ^ ((1 - 2 / p) - 1) * (1 - s) ^ ((b + 2 / p) - 1))
  have hK_int : IntegrableOn K (Ioo (0 : ℝ) 1) volume :=
    ((integrableOn_Ioo_betaKernel hα' hp0 hbp).const_mul _).add
      ((integrableOn_Ioo_rpow_sub_one hu_pos hv_pos).const_mul _)
  have hK_eq : ∫ s in Ioo (0 : ℝ) 1, K s =
      2 ^ (2 * (α + 2) / p - 1) *
          ProbabilityTheory.beta ((α + 2) / p) (b + 1 - (α + 2) / p) +
        2 ^ ((3 * α + 8) / p - 2) *
          ProbabilityTheory.beta (1 - 2 / p) (b + 2 / p) := by
    dsimp only [K]
    rw [integral_add ((integrableOn_Ioo_betaKernel hα' hp0 hbp).const_mul _)
      ((integrableOn_Ioo_rpow_sub_one hu_pos hv_pos).const_mul _),
      integral_const_mul, integral_const_mul, integral_Ioo_betaKernel_eq hα' hp0 hbp,
      integral_Ioo_rpow_sub_one hu_pos hv_pos]
  refine opNorm_genHilbertCLM_le_of_slice_kernel hp hbp hK_int
    (fun s hs ↦ add_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two _)
      (betaKernel_nonneg b p α hs.1.le hs.2.le))
      (mul_nonneg (Real.rpow_nonneg zero_le_two _)
        (mul_nonneg (Real.rpow_nonneg hs.1.le _) (Real.rpow_nonneg (sub_pos.mpr hs.2).le _))))
    (fun f {s} hs ↦ ?_) hK_eq
  have h1s : 0 < 1 - s := sub_pos.mpr hs.2
  have h2s : 0 < 2 - s := by linarith [hs.2]
  obtain ⟨hF_int, hF_le⟩ := setIntegral_sliceImage_norm_rpow_le s f
  have hDs : ∫ z in ball (sliceImageCenter s : ℂ) (sliceImageRadius s),
        ‖z‖ ^ (p - 4 - 2 * α) * ‖f z‖ ^ p *
          ((sliceImageRadius s ^ 2 - ‖z - (sliceImageCenter s : ℂ)‖ ^ 2) /
            sliceImageRadius s) ^ α ∂diskAreaMeasure ≤
      (2 ^ α * ((2 - s) / s) ^ (α + 4 - p)) * ((α + 1)⁻¹ * weightedBergmanNorm p α f ^ p) := by
    calc ∫ z in ball (sliceImageCenter s : ℂ) (sliceImageRadius s),
            ‖z‖ ^ (p - 4 - 2 * α) * ‖f z‖ ^ p *
              ((sliceImageRadius s ^ 2 - ‖z - (sliceImageCenter s : ℂ)‖ ^ 2) /
                sliceImageRadius s) ^ α ∂diskAreaMeasure
        ≤ ∫ z in ball (sliceImageCenter s : ℂ) (sliceImageRadius s),
            (2 ^ α * ((2 - s) / s) ^ (α + 4 - p)) *
              (‖f z‖ ^ p * (1 - ‖z‖ ^ 2) ^ α) ∂diskAreaMeasure := by
          refine setIntegral_mono_on (integrableOn_sliceImage_factored hs f)
            (hF_int.const_mul _).integrableOn isOpen_ball.measurableSet fun z hz ↦ ?_
          have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp (mem_ball_zero_of_mem_sliceImage hs hz)
          have hlo := div_two_sub_lt_norm_of_mem_sliceImage hs hz
          have hzn : 0 < ‖z‖ := (div_pos hs.1 h2s).trans hlo
          have h2_bd : ((sliceImageRadius s ^ 2 - ‖z - (sliceImageCenter s : ℂ)‖ ^ 2) /
              sliceImageRadius s) ^ α ≤ 2 ^ α * ‖z‖ ^ α * (1 - ‖z‖ ^ 2) ^ α := by
            calc ((sliceImageRadius s ^ 2 - ‖z - (sliceImageCenter s : ℂ)‖ ^ 2) /
                    sliceImageRadius s) ^ α
                ≤ (2 * ‖z‖ * (1 - ‖z‖)) ^ α :=
                  Real.rpow_le_rpow (sliceImage_sq_diff_div_pos hs hz).le
                    (sliceImage_sq_diff_div_le_two_mul hs z) hα
              _ = 2 ^ α * ‖z‖ ^ α * (1 - ‖z‖) ^ α := by
                  rw [Real.mul_rpow (mul_nonneg zero_le_two hzn.le) (sub_pos.mpr hz1).le,
                    Real.mul_rpow zero_le_two hzn.le]
              _ ≤ 2 ^ α * ‖z‖ ^ α * (1 - ‖z‖ ^ 2) ^ α :=
                  mul_le_mul_of_nonneg_left
                    (Real.rpow_le_rpow (sub_pos.mpr hz1).le (by nlinarith) hα)
                    (mul_nonneg (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg hzn.le _))
          have hzpow : ‖z‖ ^ (p - 4 - α) ≤ ((2 - s) / s) ^ (α + 4 - p) := by
            calc ‖z‖ ^ (p - 4 - α) ≤ (s / (2 - s)) ^ (p - 4 - α) :=
                  Real.rpow_le_rpow_of_nonpos (div_pos hs.1 h2s) hlo.le (by linarith)
              _ = ((2 - s) / s) ^ (α + 4 - p) := by
                  rw [← inv_div, Real.inv_rpow (div_nonneg h2s.le hs.1.le),
                    ← Real.rpow_neg (div_nonneg h2s.le hs.1.le)]
                  congr 1; ring
          calc ‖z‖ ^ (p - 4 - 2 * α) * ‖f z‖ ^ p *
                  ((sliceImageRadius s ^ 2 - ‖z - (sliceImageCenter s : ℂ)‖ ^ 2) /
                    sliceImageRadius s) ^ α
              ≤ ‖z‖ ^ (p - 4 - 2 * α) * ‖f z‖ ^ p * (2 ^ α * ‖z‖ ^ α * (1 - ‖z‖ ^ 2) ^ α) :=
                mul_le_mul_of_nonneg_left h2_bd
                  (mul_nonneg (Real.rpow_nonneg hzn.le _) (Real.rpow_nonneg (norm_nonneg _) _))
            _ = 2 ^ α * (‖z‖ ^ (p - 4 - 2 * α) * ‖z‖ ^ α) *
                  (‖f z‖ ^ p * (1 - ‖z‖ ^ 2) ^ α) := by ring
            _ = 2 ^ α * ‖z‖ ^ (p - 4 - α) * (‖f z‖ ^ p * (1 - ‖z‖ ^ 2) ^ α) := by
                rw [← Real.rpow_add hzn]; ring_nf
            _ ≤ (2 ^ α * ((2 - s) / s) ^ (α + 4 - p)) * (‖f z‖ ^ p * (1 - ‖z‖ ^ 2) ^ α) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hzpow (Real.rpow_nonneg zero_le_two _))
                  (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
                    (Real.rpow_nonneg (by nlinarith) _))
      _ ≤ (2 ^ α * ((2 - s) / s) ^ (α + 4 - p)) * ((α + 1)⁻¹ * weightedBergmanNorm p α f ^ p) := by
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left hF_le
            (mul_nonneg (Real.rpow_nonneg zero_le_two _)
              (Real.rpow_nonneg (div_nonneg h2s.le hs.1.le) _))
  let W : ℝ := 2 ^ (α / p) * (2 - s) ^ ((α + 4) / p - 1) * s ^ (-(2 / p)) *
    (1 - s) ^ (b - (α + 2) / p)
  have hW_nn : 0 ≤ W := mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two _)
    (Real.rpow_nonneg h2s.le _)) (Real.rpow_nonneg hs.1.le _)) (Real.rpow_nonneg h1s.le _)
  have hWp : weightedBergmanNorm p α (genHilbertSliceCLM b p α hs f) ^ p ≤
      (W * weightedBergmanNorm p α f) ^ p := by
    rw [weightedBergmanNorm_rpow_genHilbertSliceCLM_eq_factored b hs f,
      Real.mul_rpow hW_nn (weightedBergmanNorm_nonneg f)]
    have hWp_eq : W ^ p = (s ^ (p - 2 - α) * (1 - s) ^ (2 - p * b + α))⁻¹ *
        (2 ^ α * ((2 - s) / s) ^ (α + 4 - p)) := by
      dsimp only [W]
      rw [Real.mul_rpow (mul_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two _)
            (Real.rpow_nonneg h2s.le _)) (Real.rpow_nonneg hs.1.le _)) (Real.rpow_nonneg h1s.le _),
        Real.mul_rpow (mul_nonneg (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg h2s.le _))
          (Real.rpow_nonneg hs.1.le _),
        Real.mul_rpow (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg h2s.le _),
        ← Real.rpow_mul zero_le_two, div_mul_cancel₀ α hp0.ne',
        ← Real.rpow_mul h2s.le, ← Real.rpow_mul hs.1.le, ← Real.rpow_mul h1s.le,
        mul_inv, ← Real.rpow_neg hs.1.le, ← Real.rpow_neg h1s.le,
        Real.div_rpow h2s.le hs.1.le, div_eq_mul_inv (b := s ^ _), ← Real.rpow_neg hs.1.le]
      have he1 : ((α + 4) / p - 1) * p = α + 4 - p := by field_simp [hp0.ne']
      have he2 : -(2 / p) * p = -(p - 2 - α) + -(α + 4 - p) := by field_simp [hp0.ne']; ring
      have he3 : (b - (α + 2) / p) * p = -(2 - p * b + α) := by field_simp [hp0.ne']; ring
      rw [he1, he2, he3, Real.rpow_add hs.1]; ring
    rw [hWp_eq]
    calc (α + 1) / (s ^ (p - 2 - α) * (1 - s) ^ (2 - p * b + α)) *
            ∫ z in ball (sliceImageCenter s : ℂ) (sliceImageRadius s),
              ‖z‖ ^ (p - 4 - 2 * α) * ‖f z‖ ^ p *
                ((sliceImageRadius s ^ 2 - ‖z - (sliceImageCenter s : ℂ)‖ ^ 2) /
                  sliceImageRadius s) ^ α ∂diskAreaMeasure
        ≤ (α + 1) / (s ^ (p - 2 - α) * (1 - s) ^ (2 - p * b + α)) *
            ((2 ^ α * ((2 - s) / s) ^ (α + 4 - p)) *
              ((α + 1)⁻¹ * weightedBergmanNorm p α f ^ p)) :=
          mul_le_mul_of_nonneg_left hDs
            (div_nonneg hα1.le (mul_nonneg (Real.rpow_nonneg hs.1.le _)
              (Real.rpow_nonneg h1s.le _)))
      _ = (s ^ (p - 2 - α) * (1 - s) ^ (2 - p * b + α))⁻¹ *
            (2 ^ α * ((2 - s) / s) ^ (α + 4 - p)) * weightedBergmanNorm p α f ^ p := by
          field_simp [hα1.ne']
  have hslice_W : weightedBergmanNorm p α (genHilbertSliceCLM b p α hs f) ≤
      W * weightedBergmanNorm p α f :=
    (Real.rpow_le_rpow_iff (weightedBergmanNorm_nonneg _)
      (mul_nonneg hW_nn (weightedBergmanNorm_nonneg f)) hp0).mp hWp
  have hW_le_K : W ≤ K s := by
    let γ : ℝ := (α + 4) / p - 1
    have hγ0 : 0 ≤ γ := by dsimp only [γ]; rw [sub_nonneg, one_le_div hp0]; linarith
    have hsub : (2 - s) ^ γ ≤ 2 ^ γ * (s ^ γ + 2 ^ γ * (1 - s) ^ γ) := by
      rw [show 2 - s = s + 2 * (1 - s) by ring]
      exact (add_rpow_le_two_rpow_mul_add_ub hs.1.le (by positivity) hγ0).trans_eq
        (by rw [Real.mul_rpow zero_le_two h1s.le])
    dsimp only [W, K]; rw [betaKernel_def]
    calc 2 ^ (α / p) * (2 - s) ^ γ * s ^ (-(2 / p)) * (1 - s) ^ (b - (α + 2) / p)
        ≤ 2 ^ (α / p) * (2 ^ γ * (s ^ γ + 2 ^ γ * (1 - s) ^ γ)) * s ^ (-(2 / p)) *
            (1 - s) ^ (b - (α + 2) / p) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hsub (Real.rpow_nonneg zero_le_two _))
              (Real.rpow_nonneg hs.1.le _))
            (Real.rpow_nonneg h1s.le _)
      _ = (2 ^ (α / p) * 2 ^ γ) * ((s ^ γ * s ^ (-(2 / p))) * (1 - s) ^ (b - (α + 2) / p)) +
            (2 ^ (α / p) * 2 ^ γ * 2 ^ γ) *
              (s ^ (-(2 / p)) * ((1 - s) ^ γ * (1 - s) ^ (b - (α + 2) / p))) := by ring
      _ = _ := by
          rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos, ← Real.rpow_add hs.1,
            ← Real.rpow_add h1s]
          dsimp only [γ]
          have h2a : α / p + ((α + 4) / p - 1) = 2 * (α + 2) / p - 1 := by
            field_simp [hp0.ne']; ring
          have h2b : 2 * (α + 2) / p - 1 + ((α + 4) / p - 1) = (3 * α + 8) / p - 2 := by
            field_simp [hp0.ne']; ring
          have hsa : ((α + 4) / p - 1) + -(2 / p) = (α + 2) / p - 1 := by
            field_simp [hp0.ne']; ring
          have h1sa : ((α + 4) / p - 1) + (b - (α + 2) / p) = b + 2 / p - 1 := by
            field_simp [hp0.ne']; ring
          rw [h2a, h2b, hsa, h1sa]; ring_nf
  exact hslice_W.trans (mul_le_mul_of_nonneg_right hW_le_K (weightedBergmanNorm_nonneg f))

end RegimeIV

/-! ### Regime (v): $b > 0$ via Taylor--Backward-Shift Decomposition -/

section RegimeV

private lemma weightedBergmanNorm_iterate_backwardShift_le {p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    (m : ℕ) (f : DiskWeightedBergmanSpace p α) :
    weightedBergmanNorm p α ((DiskWeightedBergmanSpace.backwardShift p α)^[m] f) ≤
      ‖DiskWeightedBergmanSpace.backwardShift p α‖ ^ m * weightedBergmanNorm p α f := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ']
    calc weightedBergmanNorm p α
            (DiskWeightedBergmanSpace.backwardShift p α
              ((DiskWeightedBergmanSpace.backwardShift p α)^[k] f))
        ≤ ‖DiskWeightedBergmanSpace.backwardShift p α‖ *
            weightedBergmanNorm p α ((DiskWeightedBergmanSpace.backwardShift p α)^[k] f) :=
          weightedBergmanNorm_map_le _ _
      _ ≤ ‖DiskWeightedBergmanSpace.backwardShift p α‖ *
            (‖DiskWeightedBergmanSpace.backwardShift p α‖ ^ k * weightedBergmanNorm p α f) :=
          mul_le_mul_of_nonneg_left ih (norm_nonneg _)
      _ = _ := by ring

private lemma integral_ball_half_norm_rpow {γ : ℝ} (hγ : -2 < γ) :
    Integrable ((ball (0 : ℂ) (1 / 2) \ {0}).indicator fun w : ℂ ↦ ‖w‖ ^ γ) diskAreaMeasure ∧
      ∫ w, (ball (0 : ℂ) (1 / 2) \ {0}).indicator (fun w : ℂ ↦ ‖w‖ ^ γ) w ∂diskAreaMeasure =
        2 ^ (-γ - 1) / (γ + 2) := by
  let S : Set ℂ := ball (0 : ℂ) (1 / 2) \ {0}
  have hS_meas : MeasurableSet S := isOpen_ball.measurableSet.diff (measurableSet_singleton 0)
  let φ : ℂ → ℝ := S.indicator fun w ↦ ‖w‖ ^ γ
  have hφ_nn : ∀ w, 0 ≤ φ w := fun w ↦ by
    dsimp only [φ]
    by_cases hw : w ∈ S
    · rw [indicator_of_mem hw]; exact Real.rpow_nonneg (norm_nonneg _) _
    · rw [indicator_of_notMem hw]
  have hφ_meas : Measurable φ := (continuous_norm.measurable.pow_const γ).indicator hS_meas
  have hlint : ∫⁻ z, ENNReal.ofReal (φ z) ∂diskAreaMeasure =
      ENNReal.ofReal (2 ^ (-γ - 1) / (γ + 2)) := by
    rw [lintegral_diskAreaMeasure_eq_polar _ hφ_meas.ennreal_ofReal]
    have hinner : ∀ r ∈ Ioo (0 : ℝ) 1,
        ENNReal.ofReal r * ∫⁻ θ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal (φ (circleMap 0 r θ)) =
          (Ioo (0 : ℝ) (1 / 2)).indicator
            (fun r ↦ ENNReal.ofReal (Real.pi * (2 * r ^ (γ + 1)))) r := fun r hr ↦ by
      by_cases hr2 : r < 1 / 2
      · rw [indicator_of_mem (show r ∈ Ioo (0 : ℝ) (1 / 2) from ⟨hr.1, hr2⟩)]
        have hθ : ∀ θ : ℝ, ENNReal.ofReal (φ (circleMap 0 r θ)) = ENNReal.ofReal (r ^ γ) :=
          fun θ ↦ by
            have hnorm : ‖circleMap 0 r θ‖ = r := by
              rw [norm_circleMap_zero, abs_of_pos hr.1]
            have hmem : circleMap 0 r θ ∈ S :=
              ⟨by rw [mem_ball_zero_iff, hnorm]; exact hr2,
                fun h0 ↦ hr.1.ne' (by rw [← hnorm, mem_singleton_iff.mp h0, norm_zero])⟩
            dsimp only [φ]; rw [indicator_of_mem hmem, hnorm]
        simp_rw [hθ, setLIntegral_const, Real.volume_Ioo,
          show Real.pi - -Real.pi = 2 * Real.pi by ring]
        rw [← mul_assoc, ← ENNReal.ofReal_mul hr.1.le,
          ← ENNReal.ofReal_mul (mul_nonneg hr.1.le (Real.rpow_nonneg hr.1.le _))]
        congr 1; rw [show r ^ (γ + 1) = r ^ γ * r by rw [Real.rpow_add_one hr.1.ne']]; ring
      · have hnot : r ∉ Ioo (0 : ℝ) (1 / 2) := fun h ↦ hr2 h.2
        rw [indicator_of_notMem hnot]
        have hθ : ∀ θ : ℝ, ENNReal.ofReal (φ (circleMap 0 r θ)) = 0 := fun θ ↦ by
          have hnorm : ‖circleMap 0 r θ‖ = r := by rw [norm_circleMap_zero, abs_of_pos hr.1]
          have hnotS : circleMap 0 r θ ∉ S := fun hm ↦
            hr2 (by have hb := mem_ball_zero_iff.mp hm.1; rwa [hnorm] at hb)
          dsimp only [φ]; rw [indicator_of_notMem hnotS, ENNReal.ofReal_zero]
        simp_rw [hθ, lintegral_zero, mul_zero]
    have hmeas_r : Measurable (fun r : ℝ ↦ ENNReal.ofReal (2 * r ^ (γ + 1))) :=
      (measurable_const.mul (measurable_id.pow_const _)).ennreal_ofReal
    rw [setLIntegral_congr_fun measurableSet_Ioo hinner, setLIntegral_indicator measurableSet_Ioo,
      inter_eq_left.mpr (Ioo_subset_Ioo_right (by norm_num))]
    have hpull_pi : ∫⁻ r in Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal (Real.pi * (2 * r ^ (γ + 1))) =
        ENNReal.ofReal Real.pi * ∫⁻ r in Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal (2 * r ^ (γ + 1)) := by
      rw [← lintegral_const_mul _ hmeas_r]
      exact setLIntegral_congr_fun measurableSet_Ioo fun r _ ↦ by
        rw [ENNReal.ofReal_mul Real.pi_pos.le]
    rw [hpull_pi, ← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.mpr Real.pi_pos).le,
      inv_mul_cancel₀ Real.pi_pos.ne', ENNReal.ofReal_one, one_mul]
    have hr_int : IntegrableOn (fun r : ℝ ↦ 2 * r ^ (γ + 1)) (Ioo (0 : ℝ) (1 / 2)) volume :=
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)).mp
        ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < γ + 1)).const_mul 2))
    rw [← ofReal_integral_eq_lintegral_ofReal hr_int
      ((ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦
        mul_nonneg zero_le_two (Real.rpow_nonneg hr.1.le _))]
    congr 1
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2),
      intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith : -1 < γ + 1)),
      show γ + 1 + 1 = γ + 2 by ring, Real.zero_rpow (by linarith : γ + 2 ≠ 0), sub_zero,
      one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two,
      ← mul_div_assoc, mul_comm (2 : ℝ), ← Real.rpow_add_one two_ne_zero]
    congr 2; ring
  have hint_φ : Integrable φ diskAreaMeasure := by
    refine ⟨hφ_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hen : ∫⁻ w, ‖φ w‖ₑ ∂diskAreaMeasure = ∫⁻ w, ENNReal.ofReal (φ w) ∂diskAreaMeasure :=
      lintegral_congr fun w ↦ by rw [← ofReal_norm, Real.norm_of_nonneg (hφ_nn w)]
    rw [hen, hlint]; exact ENNReal.ofReal_lt_top
  refine ⟨hint_φ, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hφ_nn)
    hφ_meas.aestronglyMeasurable, hlint,
    ENNReal.toReal_ofReal (div_nonneg (Real.rpow_nonneg zero_le_two _) (by linarith))]

private lemma weightedBergmanNorm_sliceCLM_mulMonomial_le_of_nonneg (b : ℝ) {p α : ℝ}
    [Fact (1 ≤ p)] [Fact (-1 < α)] (hα : 0 ≤ α) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (m : ℕ)
    (hm : 0 < ((m : ℝ) + 1) * p - 2 - α) (g : DiskWeightedBergmanSpace p α) :
    weightedBergmanNorm p α
        (genHilbertSliceCLM b p α hs (mulMonomial p α m g)) ≤
      betaKernel b p α s *
        ((α + 1) * 2 ^ (2 * α + 7 - ((m : ℝ) + 1) * p) /
            (9 * (((m : ℝ) + 1) * p - 2 - α)) +
          2 ^ α * max 1 (2 ^ (α + 4 - ((m : ℝ) + 1) * p))) ^ (1 / p) *
        weightedBergmanNorm p α g := by
  have hp0 : 0 < p := p_pos_ub (p := p)
  have hα1 : 0 < α + 1 := alpha_add_one_pos_ub (α := α)
  let γ : ℝ := ((m : ℝ) + 1) * p - α - 4
  have hγ : -2 < γ := by dsimp [γ]; linarith
  obtain ⟨hφ_int, hφ_eq⟩ := integral_ball_half_norm_rpow hγ
  let S : Set ℂ := ball (0 : ℂ) (1 / 2) \ {0}
  let M₂ : ℝ := max 1 (2 ^ (α + 4 - ((m : ℝ) + 1) * p))
  have hM₂_nn : 0 ≤ M₂ := le_max_of_le_left zero_le_one
  have hg_int : Integrable (fun w : ℂ ↦ ‖g w‖ ^ p * (1 - ‖w‖ ^ 2) ^ α) diskAreaMeasure :=
    (integrable_weightedDiskAreaMeasure_iff.mp g.integrable_norm_rpow).congr
      (ae_mem_ball_diskAreaMeasure.mono fun _ _ ↦ by dsimp only; rw [smul_eq_mul, mul_comm])
  let dom : ℂ → ℝ := fun w ↦
    (16 / 9 * weightedBergmanNorm p α g ^ p) * S.indicator (fun z : ℂ ↦ ‖z‖ ^ γ) w +
      M₂ * (‖g w‖ ^ p * (1 - ‖w‖ ^ 2) ^ α)
  have hdom_int : Integrable dom diskAreaMeasure :=
    (hφ_int.const_mul _).add (hg_int.const_mul _)
  have hdom_ae_nn : ∀ᵐ w ∂diskAreaMeasure, 0 ≤ dom w :=
    ae_mem_ball_diskAreaMeasure.mono fun w hw ↦ by
      dsimp only [dom]
      have hS_nn : 0 ≤ S.indicator (fun z : ℂ ↦ ‖z‖ ^ γ) w := by
        by_cases hwS : w ∈ S
        · rw [indicator_of_mem hwS]; exact Real.rpow_nonneg (norm_nonneg _) _
        · rw [indicator_of_notMem hwS]
      exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num)
        (Real.rpow_nonneg (weightedBergmanNorm_nonneg g) _)) hS_nn)
        (mul_nonneg hM₂_nn (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
          (Real.rpow_nonneg (by nlinarith [norm_nonneg w, mem_ball_zero_iff.mp hw]) _)))
  have hDs : ∫ w in ball (sliceImageCenter s : ℂ) (sliceImageRadius s),
        ‖w‖ ^ (((m : ℝ) + 1) * p - 4 - 2 * α) * ‖g w‖ ^ p *
          ((sliceImageRadius s ^ 2 - ‖w - (sliceImageCenter s : ℂ)‖ ^ 2) /
            sliceImageRadius s) ^ α ∂diskAreaMeasure ≤
      2 ^ α * ∫ w, dom w ∂diskAreaMeasure := by
    rw [← integral_const_mul]
    refine (setIntegral_mono_on (integrableOn_sliceImage_mulMonomial hs m g)
      (hdom_int.const_mul (2 ^ α)).integrableOn isOpen_ball.measurableSet fun w hw ↦ ?_).trans
      (setIntegral_le_integral (hdom_int.const_mul (2 ^ α))
        (hdom_ae_nn.mono fun w hw ↦ mul_nonneg (Real.rpow_nonneg zero_le_two _) hw))
    have hwB : w ∈ ball (0 : ℂ) 1 := mem_ball_zero_of_mem_sliceImage hs hw
    have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hwB
    have hwn : 0 < ‖w‖ := (div_pos hs.1 (by linarith [hs.2])).trans
      (div_two_sub_lt_norm_of_mem_sliceImage hs hw)
    have h1w2 : 0 < 1 - ‖w‖ ^ 2 := by nlinarith
    have h2_bd : ((sliceImageRadius s ^ 2 - ‖w - (sliceImageCenter s : ℂ)‖ ^ 2) /
        sliceImageRadius s) ^ α ≤ 2 ^ α * ‖w‖ ^ α * (1 - ‖w‖ ^ 2) ^ α := by
      calc ((sliceImageRadius s ^ 2 - ‖w - (sliceImageCenter s : ℂ)‖ ^ 2) /
              sliceImageRadius s) ^ α
          ≤ (2 * ‖w‖ * (1 - ‖w‖)) ^ α :=
            Real.rpow_le_rpow (sliceImage_sq_diff_div_pos hs hw).le
              (sliceImage_sq_diff_div_le_two_mul hs w) hα
        _ = 2 ^ α * ‖w‖ ^ α * (1 - ‖w‖) ^ α := by
            rw [Real.mul_rpow (mul_nonneg zero_le_two hwn.le) (sub_pos.mpr hw1).le,
              Real.mul_rpow zero_le_two hwn.le]
        _ ≤ 2 ^ α * ‖w‖ ^ α * (1 - ‖w‖ ^ 2) ^ α :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (sub_pos.mpr hw1).le (by nlinarith) hα)
              (mul_nonneg (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg hwn.le _))
    have hstep1 : ‖w‖ ^ (((m : ℝ) + 1) * p - 4 - 2 * α) * ‖g w‖ ^ p *
          ((sliceImageRadius s ^ 2 - ‖w - (sliceImageCenter s : ℂ)‖ ^ 2) /
            sliceImageRadius s) ^ α ≤
        2 ^ α * (‖w‖ ^ γ * (‖g w‖ ^ p * (1 - ‖w‖ ^ 2) ^ α)) := by
      calc ‖w‖ ^ (((m : ℝ) + 1) * p - 4 - 2 * α) * ‖g w‖ ^ p *
              ((sliceImageRadius s ^ 2 - ‖w - (sliceImageCenter s : ℂ)‖ ^ 2) /
                sliceImageRadius s) ^ α
          ≤ ‖w‖ ^ (((m : ℝ) + 1) * p - 4 - 2 * α) * ‖g w‖ ^ p *
              (2 ^ α * ‖w‖ ^ α * (1 - ‖w‖ ^ 2) ^ α) :=
            mul_le_mul_of_nonneg_left h2_bd
              (mul_nonneg (Real.rpow_nonneg hwn.le _) (Real.rpow_nonneg (norm_nonneg _) _))
        _ = 2 ^ α * ((‖w‖ ^ (((m : ℝ) + 1) * p - 4 - 2 * α) * ‖w‖ ^ α) *
              (‖g w‖ ^ p * (1 - ‖w‖ ^ 2) ^ α)) := by ring
        _ = 2 ^ α * (‖w‖ ^ γ * (‖g w‖ ^ p * (1 - ‖w‖ ^ 2) ^ α)) := by
            rw [← Real.rpow_add hwn]; dsimp only [γ]; ring_nf
    refine hstep1.trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg zero_le_two _))
    dsimp only [dom]
    rcases lt_or_ge ‖w‖ (1 / 2) with hw_half | hw_half
    · have hwS : w ∈ S := ⟨mem_ball_zero_iff.mpr hw_half, norm_pos_iff.mp hwn⟩
      rw [indicator_of_mem hwS]
      have hev := g.norm_eval_le hwB
      rw [mul_right_comm, ← weightedBergmanNorm_def, mul_comm (weightedBergmanNorm p α g)] at hev
      have hev_p : ‖g w‖ ^ p ≤ (1 - ‖w‖ ^ 2) ^ (-(α + 2)) * weightedBergmanNorm p α g ^ p := by
        calc ‖g w‖ ^ p ≤ ((1 - ‖w‖ ^ 2) ^ (-((α + 2) / p)) * weightedBergmanNorm p α g) ^ p :=
              Real.rpow_le_rpow (norm_nonneg _) hev hp0.le
          _ = (1 - ‖w‖ ^ 2) ^ (-(α + 2)) * weightedBergmanNorm p α g ^ p := by
              rw [Real.mul_rpow (Real.rpow_nonneg h1w2.le _) (weightedBergmanNorm_nonneg g),
                ← Real.rpow_mul h1w2.le, neg_mul, div_mul_cancel₀ _ hp0.ne']
      have h16_9 : (1 - ‖w‖ ^ 2) ^ (-2 : ℝ) ≤ 16 / 9 := by
        have h34 : (3 / 4 : ℝ) ≤ 1 - ‖w‖ ^ 2 := by nlinarith
        calc (1 - ‖w‖ ^ 2) ^ (-2 : ℝ) ≤ (3 / 4 : ℝ) ^ (-2 : ℝ) :=
              Real.rpow_le_rpow_of_nonpos (by norm_num) h34 (by norm_num)
          _ = 16 / 9 := by
              rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg (by norm_num),
                Real.rpow_natCast]; norm_num
      have hgw_bd : ‖g w‖ ^ p * (1 - ‖w‖ ^ 2) ^ α ≤ 16 / 9 * weightedBergmanNorm p α g ^ p := by
        calc ‖g w‖ ^ p * (1 - ‖w‖ ^ 2) ^ α
            ≤ ((1 - ‖w‖ ^ 2) ^ (-(α + 2)) * weightedBergmanNorm p α g ^ p) *
                (1 - ‖w‖ ^ 2) ^ α :=
              mul_le_mul_of_nonneg_right hev_p (Real.rpow_nonneg h1w2.le _)
          _ = ((1 - ‖w‖ ^ 2) ^ (-(α + 2)) * (1 - ‖w‖ ^ 2) ^ α) *
                weightedBergmanNorm p α g ^ p := by ring
          _ = (1 - ‖w‖ ^ 2) ^ (-2 : ℝ) * weightedBergmanNorm p α g ^ p := by
              rw [← Real.rpow_add h1w2]; ring_nf
          _ ≤ 16 / 9 * weightedBergmanNorm p α g ^ p :=
              mul_le_mul_of_nonneg_right h16_9 (Real.rpow_nonneg (weightedBergmanNorm_nonneg g) _)
      have hterm2_nn : 0 ≤ M₂ * (‖g w‖ ^ p * (1 - ‖w‖ ^ 2) ^ α) :=
        mul_nonneg hM₂_nn (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
          (Real.rpow_nonneg h1w2.le _))
      have hterm1 := mul_le_mul_of_nonneg_left hgw_bd (Real.rpow_nonneg hwn.le γ)
      linarith
    · have hS_nn : 0 ≤ (16 / 9 * weightedBergmanNorm p α g ^ p) *
          S.indicator (fun z : ℂ ↦ ‖z‖ ^ γ) w := by
        by_cases hwS : w ∈ S
        · exact absurd (mem_ball_zero_iff.mp hwS.1) (not_lt.mpr hw_half)
        · rw [indicator_of_notMem hwS, mul_zero]
      have hwpow : ‖w‖ ^ γ ≤ M₂ := by
        dsimp only [M₂]
        rcases le_or_gt 0 γ with hγ_sign | hγ_sign
        · exact (Real.rpow_le_one hwn.le hw1.le hγ_sign).trans (le_max_left _ _)
        · calc ‖w‖ ^ γ ≤ (1 / 2 : ℝ) ^ γ :=
                Real.rpow_le_rpow_of_nonpos (by norm_num) hw_half hγ_sign.le
            _ = 2 ^ (α + 4 - ((m : ℝ) + 1) * p) := by
                rw [one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two]
                dsimp only [γ]; congr 1; ring
            _ ≤ _ := le_max_right _ _
      have hterm2 := mul_le_mul_of_nonneg_right hwpow
        (mul_nonneg (Real.rpow_nonneg (norm_nonneg (g w)) p) (Real.rpow_nonneg h1w2.le α))
      linarith
  have hdom_eval : ∫ w, dom w ∂diskAreaMeasure =
      (2 ^ (α + 7 - ((m : ℝ) + 1) * p) / (9 * (((m : ℝ) + 1) * p - 2 - α)) +
        M₂ * (α + 1)⁻¹) * weightedBergmanNorm p α g ^ p := by
    dsimp only [dom]
    rw [integral_add (hφ_int.const_mul _) (hg_int.const_mul _),
      integral_const_mul, integral_const_mul, hφ_eq,
      ← DiskWeightedBergmanSpace.norm_rpow_eq_integral_diskAreaMeasure,
      show ‖g‖ ^ p = (α + 1)⁻¹ * weightedBergmanNorm p α g ^ p by
        rw [weightedBergmanNorm_rpow_eq_integral, ← DiskWeightedBergmanSpace.norm_rpow_eq_integral,
          inv_mul_cancel_left₀ hα1.ne']]
    have h16 : (16 : ℝ) / 9 * (2 ^ (-γ - 1) / (γ + 2)) =
        2 ^ (α + 7 - ((m : ℝ) + 1) * p) / (9 * (((m : ℝ) + 1) * p - 2 - α)) := by
      have h24 : (16 : ℝ) = 2 ^ (4 : ℝ) := by norm_num
      rw [h24, div_mul_div_comm, ← Real.rpow_add two_pos]
      dsimp only [γ]; congr 2 <;> ring
    linear_combination weightedBergmanNorm p α g ^ p * h16
  let C_rem : ℝ := (α + 1) * 2 ^ (2 * α + 7 - ((m : ℝ) + 1) * p) /
      (9 * (((m : ℝ) + 1) * p - 2 - α)) + 2 ^ α * M₂
  have hC_rem_nn : 0 ≤ C_rem := add_nonneg
    (div_nonneg (mul_nonneg hα1.le (Real.rpow_nonneg zero_le_two _)) (by linarith))
    (mul_nonneg (Real.rpow_nonneg zero_le_two _) hM₂_nn)
  have hβ_pos : 0 < betaKernel b p α s := betaKernel_pos b p α hs.1 hs.2
  have hrpow : weightedBergmanNorm p α
        (genHilbertSliceCLM b p α hs (mulMonomial p α m g)) ^ p ≤
      (betaKernel b p α s * C_rem ^ (1 / p) * weightedBergmanNorm p α g) ^ p := by
    rw [weightedBergmanNorm_rpow_sliceCLM_mulMonomial_eq b hs m g, div_eq_mul_inv,
      inv_s_one_sub_eq_betaKernel_rpow hs hp0,
      Real.mul_rpow (mul_nonneg hβ_pos.le (Real.rpow_nonneg hC_rem_nn _))
        (weightedBergmanNorm_nonneg g),
      Real.mul_rpow hβ_pos.le (Real.rpow_nonneg hC_rem_nn _),
      ← Real.rpow_mul hC_rem_nn, one_div_mul_cancel hp0.ne', Real.rpow_one]
    calc (α + 1) * betaKernel b p α s ^ p *
            ∫ w in ball (sliceImageCenter s : ℂ) (sliceImageRadius s),
              ‖w‖ ^ (((m : ℝ) + 1) * p - 4 - 2 * α) * ‖g w‖ ^ p *
                ((sliceImageRadius s ^ 2 - ‖w - (sliceImageCenter s : ℂ)‖ ^ 2) /
                  sliceImageRadius s) ^ α ∂diskAreaMeasure
        ≤ (α + 1) * betaKernel b p α s ^ p * (2 ^ α * ∫ w, dom w ∂diskAreaMeasure) :=
          mul_le_mul_of_nonneg_left hDs (mul_nonneg hα1.le (Real.rpow_nonneg hβ_pos.le _))
      _ = betaKernel b p α s ^ p * C_rem * weightedBergmanNorm p α g ^ p := by
          rw [hdom_eval]
          dsimp only [C_rem]
          have h2pow : (2 : ℝ) ^ α * 2 ^ (α + 7 - ((m : ℝ) + 1) * p) =
              2 ^ (2 * α + 7 - ((m : ℝ) + 1) * p) := by
            rw [← Real.rpow_add two_pos]; congr 1; ring
          calc (α + 1) * betaKernel b p α s ^ p *
                (2 ^ α * ((2 ^ (α + 7 - ((m : ℝ) + 1) * p) /
                  (9 * (((m : ℝ) + 1) * p - 2 - α)) + M₂ * (α + 1)⁻¹) *
                  weightedBergmanNorm p α g ^ p))
              = betaKernel b p α s ^ p *
                  ((α + 1) * (2 ^ α * 2 ^ (α + 7 - ((m : ℝ) + 1) * p)) /
                    (9 * (((m : ℝ) + 1) * p - 2 - α)) +
                    2 ^ α * M₂ * ((α + 1) * (α + 1)⁻¹)) *
                  weightedBergmanNorm p α g ^ p := by ring
            _ = _ := by rw [h2pow, mul_inv_cancel₀ hα1.ne', mul_one]
  exact (Real.rpow_le_rpow_iff (weightedBergmanNorm_nonneg _)
    (mul_nonneg (mul_nonneg hβ_pos.le (Real.rpow_nonneg hC_rem_nn _))
      (weightedBergmanNorm_nonneg g)) hp0).mp hrpow

/-- **Upper bound in regime (v)**: for `0 ≤ α`, `0 < b`, `1 < p`, and `α + 2 < p * (b + 1)`,
bounds `‖genHilbertCLM b p α hp hbp‖` via the `⌈b⌉₊`-term Taylor--backward-shift decomposition
and hypergeometric monomial integrals. -/
theorem norm_genHilbertCLM_le_sum_add_backwardShift {b p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    (hα : 0 ≤ α) (hb : 0 < b) (hp : 1 < p) (hbp : α + 2 < p * (b + 1)) :
    ‖genHilbertCLM b p α hp hbp‖ ≤
      (∑ n ∈ Finset.range ⌈b⌉₊,
        ((α + 1) * ProbabilityTheory.beta ((n : ℝ) * p / 2 + 1) (α + 1)) ^ (-(1 / p)) *
          ∫ s in (0 : ℝ)..1,
            (1 - s) ^ b * s ^ n *
              ordinaryHypergeometric (p * ((n : ℝ) + 1) / 2) (p * ((n : ℝ) + 1) / 2)
                (α + 2) ((1 - s) ^ 2) ^ (1 / p)) +
        ProbabilityTheory.beta ((α + 2) / p) (b + 1 - (α + 2) / p) *
          ((α + 1) * 2 ^ (2 * α + 7 - ((⌈b⌉₊ : ℝ) + 1) * p) /
              (9 * (((⌈b⌉₊ : ℝ) + 1) * p - 2 - α)) +
            2 ^ α * max 1 (2 ^ (α + 4 - ((⌈b⌉₊ : ℝ) + 1) * p))) ^ (1 / p) *
          ‖DiskWeightedBergmanSpace.backwardShift p α‖ ^ ⌈b⌉₊ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hα' : -1 < α := Fact.out
  have hα1 : 0 < α + 1 := alpha_add_one_pos_ub (α := α)
  have hb1 : -1 < b := by linarith [hb]
  let m : ℕ := ⌈b⌉₊
  have hm_pos : 0 < ((m : ℝ) + 1) * p - 2 - α := by
    have hbm : b ≤ (m : ℝ) := Nat.le_ceil b
    nlinarith
  let R : ℝ := ((α + 1) * 2 ^ (2 * α + 7 - ((m : ℝ) + 1) * p) /
      (9 * (((m : ℝ) + 1) * p - 2 - α)) +
    2 ^ α * max 1 (2 ^ (α + 4 - ((m : ℝ) + 1) * p))) ^ (1 / p) *
    ‖DiskWeightedBergmanSpace.backwardShift p α‖ ^ m
  have hR_nn : 0 ≤ R := mul_nonneg (Real.rpow_nonneg (add_nonneg
    (div_nonneg (mul_nonneg hα1.le (Real.rpow_nonneg zero_le_two _)) (by linarith))
    (mul_nonneg (Real.rpow_nonneg zero_le_two _) (le_max_of_le_left zero_le_one))) _)
    (pow_nonneg (norm_nonneg _) _)
  let taylorK : ℕ → ℝ → ℝ := fun n s ↦
    ((α + 1) * ProbabilityTheory.beta ((n : ℝ) * p / 2 + 1) (α + 1)) ^ (-(1 / p)) *
      ((1 - s) ^ b * s ^ n *
        ordinaryHypergeometric (p * ((n : ℝ) + 1) / 2) (p * ((n : ℝ) + 1) / 2)
          (α + 2) ((1 - s) ^ 2) ^ (1 / p))
  let K : ℝ → ℝ := fun s ↦ (∑ n ∈ Finset.range m, taylorK n s) + betaKernel b p α s * R
  have htaylor_int : ∀ n : ℕ, IntegrableOn (taylorK n) (Ioo (0 : ℝ) 1) volume := fun n ↦
    (integrableOn_monomial_hypergeometric_Ioo (p := p) (α := α) hb1 n).const_mul _
  have hsum_int_eq : ∀ k : ℕ, IntegrableOn (fun s ↦ ∑ n ∈ Finset.range k, taylorK n s)
        (Ioo (0 : ℝ) 1) volume ∧
      ∫ s in Ioo (0 : ℝ) 1, (∑ n ∈ Finset.range k, taylorK n s) =
        ∑ n ∈ Finset.range k, ∫ s in Ioo (0 : ℝ) 1, taylorK n s := fun k ↦ by
    induction k with
    | zero => simp
    | succ j ih =>
      simp_rw [Finset.sum_range_succ]
      exact ⟨ih.1.add (htaylor_int j), by rw [integral_add ih.1 (htaylor_int j), ih.2]⟩
  obtain ⟨hsum_int, hsum_eq⟩ := hsum_int_eq m
  have hK_int : IntegrableOn K (Ioo (0 : ℝ) 1) volume :=
    hsum_int.add ((integrableOn_Ioo_betaKernel hα' hp0 hbp).mul_const R)
  have htaylor_nn : ∀ n : ℕ, ∀ s ∈ Ioo (0 : ℝ) 1, 0 ≤ taylorK n s := fun n s hs ↦ by
    dsimp only [taylorK]
    have hB_pos : 0 < ProbabilityTheory.beta ((n : ℝ) * p / 2 + 1) (α + 1) :=
      ProbabilityTheory.beta_pos (by positivity) hα1
    have hmon := weightedBergmanNorm_sliceCLM_monomial_eq (p := p) (α := α) b hs n
    exact mul_nonneg (Real.rpow_nonneg (mul_pos hα1 hB_pos).le _)
      (hmon ▸ weightedBergmanNorm_nonneg _)
  have hK_eq : ∫ s in Ioo (0 : ℝ) 1, K s =
      (∑ n ∈ Finset.range m,
        ((α + 1) * ProbabilityTheory.beta ((n : ℝ) * p / 2 + 1) (α + 1)) ^ (-(1 / p)) *
          ∫ s in (0 : ℝ)..1,
            (1 - s) ^ b * s ^ n *
              ordinaryHypergeometric (p * ((n : ℝ) + 1) / 2) (p * ((n : ℝ) + 1) / 2)
                (α + 2) ((1 - s) ^ 2) ^ (1 / p)) +
        ProbabilityTheory.beta ((α + 2) / p) (b + 1 - (α + 2) / p) * R := by
    dsimp only [K]
    rw [integral_add hsum_int ((integrableOn_Ioo_betaKernel hα' hp0 hbp).mul_const R),
      hsum_eq, integral_mul_const, integral_Ioo_betaKernel_eq hα' hp0 hbp]
    congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_
    dsimp only [taylorK]
    rw [integral_const_mul, intervalIntegral.integral_of_le zero_le_one,
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine opNorm_genHilbertCLM_le_of_slice_kernel hp hbp hK_int
    (fun s hs ↦ add_nonneg (Finset.sum_nonneg fun n _ ↦ htaylor_nn n s hs)
      (mul_nonneg (betaKernel_nonneg b p α hs.1.le hs.2.le) hR_nn))
    (fun f {s} hs ↦ ?_) (by rw [hK_eq]; dsimp only [R, m]; ring)
  have hsum_le : ∑ n ∈ Finset.range m,
        ‖DiskWeightedBergmanSpace.taylorCoeffCLM p α n f‖ *
          weightedBergmanNorm p α
            (genHilbertSliceCLM b p α hs (DiskWeightedBergmanSpace.monomial p α n)) ≤
      (∑ n ∈ Finset.range m, taylorK n s) * weightedBergmanNorm p α f := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun n _ ↦ weightedBergmanNorm_sliceCLM_taylor_term_le b hs f n
  have hrem_le : weightedBergmanNorm p α
        (genHilbertSliceCLM b p α hs
          (mulMonomial p α m
            ((DiskWeightedBergmanSpace.backwardShift p α)^[m] f))) ≤
      (betaKernel b p α s * R) * weightedBergmanNorm p α f := by
    calc weightedBergmanNorm p α
            (genHilbertSliceCLM b p α hs
              (mulMonomial p α m
                ((DiskWeightedBergmanSpace.backwardShift p α)^[m] f)))
        ≤ betaKernel b p α s *
            ((α + 1) * 2 ^ (2 * α + 7 - ((m : ℝ) + 1) * p) /
                (9 * (((m : ℝ) + 1) * p - 2 - α)) +
              2 ^ α * max 1 (2 ^ (α + 4 - ((m : ℝ) + 1) * p))) ^ (1 / p) *
            weightedBergmanNorm p α ((DiskWeightedBergmanSpace.backwardShift p α)^[m] f) :=
          weightedBergmanNorm_sliceCLM_mulMonomial_le_of_nonneg b hα hs m hm_pos _
      _ ≤ betaKernel b p α s *
            ((α + 1) * 2 ^ (2 * α + 7 - ((m : ℝ) + 1) * p) /
                (9 * (((m : ℝ) + 1) * p - 2 - α)) +
              2 ^ α * max 1 (2 ^ (α + 4 - ((m : ℝ) + 1) * p))) ^ (1 / p) *
            (‖DiskWeightedBergmanSpace.backwardShift p α‖ ^ m * weightedBergmanNorm p α f) := by
          refine mul_le_mul_of_nonneg_left (weightedBergmanNorm_iterate_backwardShift_le m f)
            (mul_nonneg (betaKernel_nonneg b p α hs.1.le hs.2.le)
              (Real.rpow_nonneg (add_nonneg
                (div_nonneg (mul_nonneg hα1.le (Real.rpow_nonneg zero_le_two _)) (by linarith))
                (mul_nonneg (Real.rpow_nonneg zero_le_two _)
                  (le_max_of_le_left zero_le_one))) _))
      _ = (betaKernel b p α s * R) * weightedBergmanNorm p α f := by dsimp only [R]; ring
  calc weightedBergmanNorm p α (genHilbertSliceCLM b p α hs f)
      ≤ (∑ n ∈ Finset.range m,
          ‖DiskWeightedBergmanSpace.taylorCoeffCLM p α n f‖ *
            weightedBergmanNorm p α
              (genHilbertSliceCLM b p α hs (DiskWeightedBergmanSpace.monomial p α n))) +
          weightedBergmanNorm p α
            (genHilbertSliceCLM b p α hs
              (mulMonomial p α m
                ((DiskWeightedBergmanSpace.backwardShift p α)^[m] f))) :=
        weightedBergmanNorm_sliceCLM_le_sum_add_mulMonomial b hs f m
    _ ≤ (∑ n ∈ Finset.range m, taylorK n s) * weightedBergmanNorm p α f +
          (betaKernel b p α s * R) * weightedBergmanNorm p α f := add_le_add hsum_le hrem_le
    _ = K s * weightedBergmanNorm p α f := by dsimp only [K]; ring

/-- **Remark 3.1**: when `b = 0` and `0 ≤ α`, the regime `(α + 2) / (b + 1) < p ≤ 2` is empty. -/
theorem remark_3_1 {α b p : ℝ} (hα : 0 ≤ α) (hb : b = 0) :
    ¬ ((α + 2) / (b + 1) < p ∧ p ≤ 2) := by
  subst hb; rintro ⟨h1, h2⟩; linarith

end RegimeV

end Papers.arxiv_2609_04833

end
