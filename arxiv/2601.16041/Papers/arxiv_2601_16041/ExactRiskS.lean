module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar Al-Ghattas, "Risk reversal for least
   squares estimators under nested convex constraints", arXiv:2601.16041,
   https://arxiv.org/abs/2601.16041. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2601_16041.Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Papers.arxiv_2601_16041.OwensT
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Exact Risk Analysis for the Smaller Constraint Set `Θ_S`

Formalization of Appendix A (`sec:auxresults`) and the
three-region projection geometry of `Θ_S = conv {v₁, v₂(c)}` (Figure 1 left) from Omar Al-Ghattas,
*Risk reversal for least squares estimators under nested convex constraints* (`arXiv:2601.16041v2`).

## Main declarations

- `Papers.arxiv_2601_16041.convexProj_thetaS_eq`: explicit clipped closed-form projection onto
  the segment `Θ_S = [v₁, v₂(c)]`.
- `Papers.arxiv_2601_16041.convexProj_thetaS_eq_v1`,
  `Papers.arxiv_2601_16041.convexProj_thetaS_eq_smul`,
  `Papers.arxiv_2601_16041.convexProj_thetaS_eq_coord`,
  `Papers.arxiv_2601_16041.convexProj_thetaS_eq_v2`: three-region characterization (`A₁`, `A₁₂`,
  `A₂`) of the projection onto `Θ_S`.
- `Papers.arxiv_2601_16041.lseRisk_thetaS_general`: exact finite-noise risk of the `Θ_S`-LSE for
  any ground-truth parameter `θ⋆ = t • v₂(c)` with `t ∈ [0, 1]`.
- `Papers.arxiv_2601_16041.lseRisk_thetaS_exact`: exact closed-form risk at `θ⋆ = v₁`.

## Source correspondence

- `risk-reversal-combined.tex` Figure 1 left:
  `convexProj_thetaS_eq_v1`, `convexProj_thetaS_eq_smul`, `convexProj_thetaS_eq_coord`,
  `convexProj_thetaS_eq_v2`.
- `risk-reversal-combined.tex` Appendix A
  (`sec:auxresults`): `convexProj_thetaS_eq`,
  `lseRisk_thetaS_general`, `lseRisk_thetaS_exact`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2601_16041

/-! ### 1. Explicit projection onto the line segment `Θ_S` -/

/-- Explicit closed-form orthogonal projection onto `Θ_S = conv {v₁, v₂(c)}`:
for every `c : ℝ` and `y ∈ ℝ²`, `Π_{Θ_S}(y) = min(1, max(0, ⟪y, v₂(c)⟫ / α_c)) • v₂(c)`. -/
theorem convexProj_thetaS_eq {c : ℝ} (y : EuclideanSpace ℝ (Fin 2)) :
    Optimization.metricProj (thetaS c) y =
      min 1 (max 0 (⟪y, v2 c⟫ / alphaC c)) • v2 c := by
  set s : ℝ := ⟪y, v2 c⟫ / alphaC c
  set t : ℝ := min 1 (max 0 s)
  have ht0 : 0 ≤ t := le_min zero_le_one (le_max_left 0 s)
  have ht1 : t ≤ 1 := min_le_left 1 (max 0 s)
  symm
  refine (Optimization.eq_metricProj_iff
    (nonempty_thetaS c) (isClosed_thetaS c) (convex_thetaS c)).mpr ⟨?_, ?_⟩
  · exact (mem_thetaS_iff c (t • v2 c)).mpr ⟨t, ⟨ht0, ht1⟩, rfl⟩
  · intro w hw
    rcases (mem_thetaS_iff c w).mp hw with ⟨u, hu, rfl⟩
    have hα : 0 < alphaC c := alphaC_pos c
    have hin_v2 : ⟪v2 c, v2 c⟫ = alphaC c := by
      rw [real_inner_self_eq_norm_sq, norm_v2_sq]
    have hin_y : ⟪y, v2 c⟫ = s * alphaC c := (div_mul_cancel₀ _ hα.ne').symm
    have hin_eq :
        ⟪y - t • v2 c, u • v2 c - t • v2 c⟫ = alphaC c * ((u - t) * (s - t)) := by
      rw [← sub_smul, real_inner_smul_right, inner_sub_left, real_inner_smul_left, hin_v2, hin_y]
      ring
    rw [hin_eq]
    refine mul_nonpos_of_nonneg_of_nonpos hα.le ?_
    rcases le_total s 0 with hs0 | hs0
    · have ht_eq : t = 0 := by
        dsimp only [t]
        rw [max_eq_left hs0, min_eq_right zero_le_one]
      rw [ht_eq]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu.1) (by linarith)
    · rcases le_total s 1 with hs1 | hs1
      · have ht_eq : t = s := by
          dsimp only [t]
          rw [max_eq_right hs0, min_eq_right hs1]
        rw [ht_eq, sub_self, mul_zero]
      · have ht_eq : t = 1 := by
          dsimp only [t]
          rw [max_eq_right (zero_le_one.trans hs1), min_eq_left hs1]
        rw [ht_eq]
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu.2) (sub_nonneg.mpr hs1)

/-- Projection onto `Θ_S` in region `A₁`: if `⟪y, v₂(c)⟫ ≤ 0`, then `Π_{Θ_S}(y) = v₁`. -/
theorem convexProj_thetaS_eq_v1 {c : ℝ} {y : EuclideanSpace ℝ (Fin 2)} (hy : ⟪y, v2 c⟫ ≤ 0) :
    Optimization.metricProj (thetaS c) y = v1 := by
  have hdiv : ⟪y, v2 c⟫ / alphaC c ≤ 0 := div_nonpos_of_nonpos_of_nonneg hy (alphaC_pos c).le
  rw [convexProj_thetaS_eq, max_eq_left hdiv, min_eq_right zero_le_one, zero_smul, ← v1_def]

/-- Projection onto `Θ_S` in region `A₁₂`: if `0 ≤ ⟪y, v₂(c)⟫ ≤ α_c`, then
`Π_{Θ_S}(y) = (⟪y, v₂(c)⟫ / α_c) • v₂(c)`. -/
theorem convexProj_thetaS_eq_smul {c : ℝ} {y : EuclideanSpace ℝ (Fin 2)}
    (hy₀ : 0 ≤ ⟪y, v2 c⟫) (hy₁ : ⟪y, v2 c⟫ ≤ alphaC c) :
    Optimization.metricProj (thetaS c) y = (⟪y, v2 c⟫ / alphaC c) • v2 c := by
  have hdiv₀ : 0 ≤ ⟪y, v2 c⟫ / alphaC c := div_nonneg hy₀ (alphaC_pos c).le
  have hdiv₁ : ⟪y, v2 c⟫ / alphaC c ≤ 1 := (div_le_one (alphaC_pos c)).mpr hy₁
  rw [convexProj_thetaS_eq, max_eq_right hdiv₀, min_eq_right hdiv₁]

/-- Coordinate form of the `Θ_S` projection in region `A₁₂` for `c ≠ 0`:
if `0 ≤ ⟪y, v₂(c)⟫ ≤ α_c`, then
`Π_{Θ_S}(y) = ((y₀ + c y₁) / (1 + c²), c (y₀ + c y₁) / (1 + c²))`. -/
theorem convexProj_thetaS_eq_coord {c : ℝ} (hc : c ≠ 0) {y : EuclideanSpace ℝ (Fin 2)}
    (hy₀ : 0 ≤ ⟪y, v2 c⟫) (hy₁ : ⟪y, v2 c⟫ ≤ alphaC c) :
    Optimization.metricProj (thetaS c) y =
      WithLp.toLp 2
        ![(y 0 + c * y 1) / (1 + c ^ 2), c * (y 0 + c * y 1) / (1 + c ^ 2)] := by
  rw [convexProj_thetaS_eq_smul hy₀ hy₁]
  have hin : ⟪y, v2 c⟫ = y 0 * c⁻¹ + y 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp [mul_comm]
  have h1c : (1 : ℝ) + c ^ 2 ≠ 0 := by positivity
  ext i
  fin_cases i
  · change ((⟪y, v2 c⟫ / alphaC c) • v2 c) 0 = (y 0 + c * y 1) / (1 + c ^ 2)
    simp only [PiLp.smul_apply, smul_eq_mul, v2_apply_zero, hin, alphaC_def]
    field_simp [hc, h1c]
    ring
  · change ((⟪y, v2 c⟫ / alphaC c) • v2 c) 1 = c * (y 0 + c * y 1) / (1 + c ^ 2)
    simp only [PiLp.smul_apply, smul_eq_mul, v2_apply_one, hin, alphaC_def]
    field_simp [hc, h1c]
    ring

/-- Projection onto `Θ_S` in region `A₂`: if `α_c ≤ ⟪y, v₂(c)⟫`, then `Π_{Θ_S}(y) = v₂(c)`. -/
theorem convexProj_thetaS_eq_v2 {c : ℝ} {y : EuclideanSpace ℝ (Fin 2)}
    (hy : alphaC c ≤ ⟪y, v2 c⟫) :
    Optimization.metricProj (thetaS c) y = v2 c := by
  have hdiv : 1 ≤ ⟪y, v2 c⟫ / alphaC c := (one_le_div (alphaC_pos c)).mpr hy
  rw [convexProj_thetaS_eq, max_eq_right (zero_le_one.trans hdiv), min_eq_left hdiv, one_smul]

/-! ### 2. 1D Gaussian reduction and exact risk on `Θ_S` -/

private lemma map_inner_stdGaussian_of_norm_eq_one {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun z ↦ ⟪u, z⟫) = gaussianReal 0 1 := by
  have h := IsGaussian.map_eq_gaussianReal (μ := stdGaussian (EuclideanSpace ℝ (Fin d)))
    (innerSL ℝ u)
  rw [integral_strongDual_stdGaussian, variance_dual_stdGaussian, innerSL_apply_norm, hu,
    one_pow, Real.toNNReal_one] at h
  have hcoe : (fun z : EuclideanSpace ℝ (Fin d) ↦ ⟪u, z⟫) = ⇑(innerSL ℝ u) := by
    funext z
    exact (innerSL_apply_apply ℝ u z).symm
  rwa [hcoe]

private lemma lseRisk_thetaS_eq_integral_gaussianReal (c σ t : ℝ) :
    lseRisk σ (t • v2 c) (thetaS c) =
      ∫ x : ℝ, alphaC c *
        (min 1 (max 0 (t + (σ / Real.sqrt (alphaC c)) * x)) - t) ^ 2 ∂(gaussianReal 0 1) := by
  set sα : ℝ := Real.sqrt (alphaC c)
  have hα : 0 < alphaC c := alphaC_pos c
  have hsα : 0 < sα := Real.sqrt_pos.mpr hα
  have hsα_sq : sα ^ 2 = alphaC c := Real.sq_sqrt hα.le
  set u : EuclideanSpace ℝ (Fin 2) := sα⁻¹ • v2 c
  have hv2_norm : ‖v2 c‖ = sα := by
    rw [← Real.sqrt_sq (norm_nonneg (v2 c)), norm_v2_sq]
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsα.le), hv2_norm, inv_mul_cancel₀ hsα.ne']
  have hv2_eq : v2 c = sα • u := by
    simp only [u, smul_smul, mul_inv_cancel₀ hsα.ne', one_smul]
  let f : ℝ → ℝ := fun x ↦ alphaC c * (min 1 (max 0 (t + (σ / sα) * x)) - t) ^ 2
  have hf_cont : Continuous f := by fun_prop
  have hpoint : ∀ z : EuclideanSpace ℝ (Fin 2),
      ‖Optimization.metricProj (thetaS c) (t • v2 c + σ • z) - t • v2 c‖ ^ 2 =
        f ⟪u, z⟫ := by
    intro z
    have hin_v2 : ⟪v2 c, v2 c⟫ = alphaC c := by
      rw [real_inner_self_eq_norm_sq, norm_v2_sq]
    have hin_zv2 : ⟪z, v2 c⟫ = sα * ⟪u, z⟫ := by
      rw [real_inner_comm, hv2_eq, real_inner_smul_left]
    have hproj_arg : ⟪t • v2 c + σ • z, v2 c⟫ / alphaC c = t + (σ / sα) * ⟪u, z⟫ := by
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hin_v2, hin_zv2, ← hsα_sq]
      field_simp [hsα.ne']
    rw [convexProj_thetaS_eq, hproj_arg, ← sub_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      norm_v2_sq, mul_comm]
  rw [lseRisk_def]
  simp_rw [hpoint]
  rw [← map_inner_stdGaussian_of_norm_eq_one hu_norm,
    integral_map (by fun_prop) hf_cont.aestronglyMeasurable]

private lemma setIntegral_Ioc_sq_gaussianReal_zero_one {a b : ℝ} (hab : a ≤ b) :
    ∫ x in Set.Ioc a b, x ^ 2 ∂(gaussianReal 0 1) =
      cdf (gaussianReal 0 1) b - cdf (gaussianReal 0 1) a -
        b * gaussianPDFReal 0 1 b + a * gaussianPDFReal 0 1 a := by
  have h1 : ∫ x in Set.Ioc a b, x ^ 2 ∂(gaussianReal 0 1) =
      ∫ x, (Set.Ioc a b).indicator (fun x : ℝ ↦ x ^ 2) x ∂(gaussianReal 0 1) :=
    (integral_indicator measurableSet_Ioc).symm
  have h2 : ∫ x, (Set.Ioc a b).indicator (fun x : ℝ ↦ x ^ 2) x ∂(gaussianReal 0 1) =
      ∫ x : ℝ, (Set.Ioc a b).indicator (fun x : ℝ ↦ x ^ 2 * gaussianPDFReal 0 1 x) x := by
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    congr 1
    ext x
    by_cases hx : x ∈ Set.Ioc a b <;> simp [hx, smul_eq_mul, mul_comm]
  rw [h1, h2, integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le hab]
  exact integral_sq_mul_gaussianPDFReal a b

/-- Exact finite-noise risk of the `Θ_S`-LSE for any ground-truth parameter `θ⋆ = t • v₂(c)` with
`t ∈ [0, 1]`. -/
theorem lseRisk_thetaS_general {c σ t : ℝ} (hσ : 0 < σ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    lseRisk σ (t • v2 c) (thetaS c) =
      alphaC c *
        (t ^ 2 * cdf (gaussianReal 0 1) (-(Real.sqrt (alphaC c) * t) / σ) +
          (1 - t) ^ 2 * cdf (gaussianReal 0 1) (-(Real.sqrt (alphaC c) * (1 - t) / σ))) +
      σ ^ 2 *
        (cdf (gaussianReal 0 1) (Real.sqrt (alphaC c) * (1 - t) / σ) -
          cdf (gaussianReal 0 1) (-(Real.sqrt (alphaC c) * t) / σ) -
          (Real.sqrt (alphaC c) * (1 - t) / σ) *
            gaussianPDFReal 0 1 (Real.sqrt (alphaC c) * (1 - t) / σ) +
          (-(Real.sqrt (alphaC c) * t) / σ) *
            gaussianPDFReal 0 1 (-(Real.sqrt (alphaC c) * t) / σ)) := by
  set sα : ℝ := Real.sqrt (alphaC c)
  have hα : 0 < alphaC c := alphaC_pos c
  have hsα : 0 < sα := Real.sqrt_pos.mpr hα
  have hsα_sq : sα ^ 2 = alphaC c := Real.sq_sqrt hα.le
  set a : ℝ := -(sα * t) / σ
  set b : ℝ := sα * (1 - t) / σ
  have hab : a ≤ b := by
    have hdiff : b - a = sα / σ := by
      dsimp only [a, b]
      ring
    linarith [div_nonneg hsα.le hσ.le]
  let f : ℝ → ℝ := fun x ↦ alphaC c * (min 1 (max 0 (t + (σ / sα) * x)) - t) ^ 2
  have hf_cont : Continuous f := by fun_prop
  have hf_int : Integrable f (gaussianReal 0 1) := by
    refine Integrable.mono' (integrable_const (alphaC c)) hf_cont.aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    set m : ℝ := min 1 (max 0 (t + (σ / sα) * x))
    have hm0 : 0 ≤ m := le_min zero_le_one (le_max_left 0 _)
    have hm1 : m ≤ 1 := min_le_left 1 _
    have hdiff_abs : |m - t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hsq_le : (m - t) ^ 2 ≤ 1 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (m - t)]
    have hf_nn : 0 ≤ f x := mul_nonneg hα.le (sq_nonneg _)
    rw [Real.norm_of_nonneg hf_nn]
    exact mul_le_of_le_one_right hα.le hsq_le
  have hscale : 0 < σ / sα := div_pos hσ hsα
  have hlin_a : t + (σ / sα) * a = 0 := by
    dsimp only [a]
    field_simp [hσ.ne', hsα.ne']
    ring
  have hlin_b : t + (σ / sα) * b = 1 := by
    dsimp only [b]
    field_simp [hσ.ne', hsα.ne']
    ring
  have hf_le : ∀ {x : ℝ}, x ≤ a → f x = alphaC c * t ^ 2 := by
    intro x hx
    have hx_le : t + (σ / sα) * x ≤ 0 := by
      nlinarith [mul_le_mul_of_nonneg_left hx hscale.le]
    dsimp only [f]
    rw [max_eq_left hx_le, min_eq_right zero_le_one]
    ring
  have hf_mid : ∀ {x : ℝ}, a ≤ x → x ≤ b → f x = σ ^ 2 * x ^ 2 := by
    intro x hax hxb
    have hx0 : 0 ≤ t + (σ / sα) * x := by
      nlinarith [mul_le_mul_of_nonneg_left hax hscale.le]
    have hx1 : t + (σ / sα) * x ≤ 1 := by
      nlinarith [mul_le_mul_of_nonneg_left hxb hscale.le]
    dsimp only [f]
    rw [max_eq_right hx0, min_eq_right hx1, ← hsα_sq]
    field_simp [hsα.ne']
    ring
  have hf_ge : ∀ {x : ℝ}, b ≤ x → f x = alphaC c * (1 - t) ^ 2 := by
    intro x hx
    have hx_ge : 1 ≤ t + (σ / sα) * x := by
      nlinarith [mul_le_mul_of_nonneg_left hx hscale.le]
    dsimp only [f]
    rw [max_eq_right (zero_le_one.trans hx_ge), min_eq_left hx_ge]
  have hIic : ∫ x in Set.Iic a, f x ∂(gaussianReal 0 1) =
      cdf (gaussianReal 0 1) a * (alphaC c * t ^ 2) := by
    rw [setIntegral_congr_fun measurableSet_Iic (fun x hx ↦ hf_le hx),
      setIntegral_const, smul_eq_mul, ← cdf_eq_real]
  have hIoc : ∫ x in Set.Ioc a b, f x ∂(gaussianReal 0 1) =
      σ ^ 2 * (cdf (gaussianReal 0 1) b - cdf (gaussianReal 0 1) a -
        b * gaussianPDFReal 0 1 b + a * gaussianPDFReal 0 1 a) := by
    rw [setIntegral_congr_fun measurableSet_Ioc (fun x hx ↦ hf_mid hx.1.le hx.2),
      integral_const_mul, setIntegral_Ioc_sq_gaussianReal_zero_one hab]
  have hIoi : ∫ x in Set.Ioi b, f x ∂(gaussianReal 0 1) =
      cdf (gaussianReal 0 1) (-b) * (alphaC c * (1 - t) ^ 2) := by
    have hconst : ∫ x in Set.Ioi b, f x ∂(gaussianReal 0 1) =
        (gaussianReal 0 1).real (Set.Ioi b) * (alphaC c * (1 - t) ^ 2) := by
      rw [setIntegral_congr_fun measurableSet_Ioi (fun x hx ↦ hf_ge (le_of_lt hx)),
        setIntegral_const, smul_eq_mul]
    rw [hconst, TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 one_ne_zero b]
    simp only [zero_sub, NNReal.coe_one, Real.sqrt_one, div_one]
  have hsplit1 : ∫ x in Set.Iic b, f x ∂(gaussianReal 0 1) =
      (∫ x in Set.Iic a, f x ∂(gaussianReal 0 1)) +
        (∫ x in Set.Ioc a b, f x ∂(gaussianReal 0 1)) := by
    rw [← Set.Iic_union_Ioc_eq_Iic hab,
      setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        hf_int.integrableOn hf_int.integrableOn]
  have hsplit2 : ∫ x : ℝ, f x ∂(gaussianReal 0 1) =
      (∫ x in Set.Iic b, f x ∂(gaussianReal 0 1)) +
        (∫ x in Set.Ioi b, f x ∂(gaussianReal 0 1)) := by
    rw [← setIntegral_univ (f := f) (μ := gaussianReal 0 1), ← Set.Iic_union_Ioi (a := b),
      setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hf_int.integrableOn hf_int.integrableOn]
  rw [lseRisk_thetaS_eq_integral_gaussianReal]
  change ∫ x : ℝ, f x ∂(gaussianReal 0 1) = _
  rw [hsplit2, hsplit1, hIic, hIoc, hIoi]
  ring

/-- Exact closed-form squared-error risk of the constrained LSE on `Θ_S = conv {v₁, v₂(c)}` at
`θ⋆ = v₁`:
`R_σ(v₁; Θ_S) = σ² (Φ(√α_c / σ) - 1/2 - (√α_c / σ) φ(√α_c / σ)) + α_c Φ(-√α_c / σ)`. -/
theorem lseRisk_thetaS_exact {c σ : ℝ} (hσ : 0 < σ) :
    lseRisk σ v1 (thetaS c) =
      σ ^ 2 * (cdf (gaussianReal 0 1) (Real.sqrt (alphaC c) / σ) - 1 / 2 -
        (Real.sqrt (alphaC c) / σ) * gaussianPDFReal 0 1 (Real.sqrt (alphaC c) / σ)) +
      alphaC c * cdf (gaussianReal 0 1) (-(Real.sqrt (alphaC c) / σ)) := by
  have h := lseRisk_thetaS_general (c := c) hσ (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Set.Icc 0 1)
  rw [zero_smul, ← v1_def] at h
  rw [mul_zero, neg_zero, zero_div, sub_zero, mul_one,
    TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero] at h
  rw [h]
  ring

end Papers.arxiv_2601_16041
