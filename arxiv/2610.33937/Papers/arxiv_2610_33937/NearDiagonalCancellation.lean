module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Borichev, Gérard Fantolini,
   El-Hassan Youssfi, "Berezin Transform Commutators", arXiv:2610.33937,
   https://arxiv.org/abs/2610.33937. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_33937.CommutatorKernel

import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Near-Diagonal Cancellation at Infinity (Lemma 5.3)

This module formalizes Lemma 5.3 (`\label{lem:near-diag}`, lines 909–951) of Alexander Borichev,
Gérard Fantolini, and El-Hassan Youssfi, *Berezin Transform Commutators* (`arXiv:2610.33937`):
for `2 < m`, `α, β > 0`, `M > 0`, and `ε > 0`, there exists `R₀ ≥ 1` such that
`|C_{α,β}(z, w)| ≤ ε / τ_α(z)^2` whenever `R₀ ≤ ‖z‖` and `w ∈ D_α(z, M)`.

## Main declarations

- `Papers.arxiv_2610_33937.tendsto_commutatorKernel_near_diag`

## Source correspondence

From `BFY2-l.tex` (`arXiv:2610.33937`):

- Lemma 5.3 (`\label{lem:near-diag}`, lines 909–951): `tendsto_commutatorKernel_near_diag`.
-/

namespace Papers.arxiv_2610_33937

noncomputable section

open scoped Topology ENNReal NNReal
open Filter Function MeasureTheory Set

private lemma inv_intrinsicScale_sq_eq_comp (m α : ℝ) (z : ℂ) :
    ((intrinsicScale m α z) ^ 2)⁻¹ =
      (((m * Real.sqrt α) / 2) ^ 2) * (max 1 ‖z‖) ^ (m - 2) := by
  rw [intrinsicScale_def]
  have hmax : 0 < max 1 ‖z‖ := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  have h1 : (intrinsicScale m α z)⁻¹ = ((m * Real.sqrt α) / 2) * (max 1 ‖z‖) ^ (m / 2 - 1) := by
    rw [intrinsicScale_def, mul_inv, inv_div, ← Real.rpow_neg hmax.le]; congr 2; ring
  rw [← inv_pow, ← intrinsicScale_def, h1, mul_pow,
    ← Real.rpow_natCast ((max 1 ‖z‖) ^ (m / 2 - 1)) 2, ← Real.rpow_mul hmax.le, Nat.cast_ofNat]
  congr 2; ring

private lemma det_toSpanSingleton_real (a : ℂ) :
    LinearMap.det (((ContinuousLinearMap.toSpanSingleton ℂ a).restrictScalars ℝ : ℂ →L[ℝ] ℂ) :
      ℂ →ₗ[ℝ] ℂ) = ‖a‖ ^ 2 := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.basisOneI, Complex.sq_norm, Complex.normSq_apply]

private lemma measurePreserving_unit_mul {ω : ℂ} (hω : ‖ω‖ = 1) :
    MeasurePreserving (fun u : ℂ ↦ ω * u) volume volume := by
  let f : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.toSpanSingleton ℂ ω).restrictScalars ℝ
  have hdet : LinearMap.det (f : ℂ →ₗ[ℝ] ℂ) = 1 := by rw [det_toSpanSingleton_real, hω, one_pow]
  refine ⟨(continuous_const.mul continuous_id).measurable, Measure.ext fun s hs ↦ ?_⟩
  have hf_eq : (fun u : ℂ ↦ ω * u) = f := by ext u; simp [f, mul_comm]
  rw [hf_eq, Measure.map_apply f.continuous.measurable hs]; simp [hdet]

private lemma commutatorKernel_unit_mul {m α β : ℝ} {ω : ℂ} (hω : ‖ω‖ = 1) (z w : ℂ) :
    commutatorKernel m α β (ω * z) (ω * w) = commutatorKernel m α β z w := by
  have hω0 : ω ≠ 0 := norm_pos_iff.mp (by linarith)
  rw [commutatorKernel_def, commutatorKernel_def,
    ← (measurePreserving_unit_mul hω).integral_comp
      (Homeomorph.mulLeft₀ ω hω0).measurableEmbedding
      (fun u : ℂ ↦ commutatorKernelDiff m α β (ω * z) u (ω * w))]
  congr 1 with u
  simp only [commutatorKernelDiff_def, berezinKernel_unit_mul m α hω,
    berezinKernel_unit_mul m β hω]

private def gaussianDiff (α β : ℝ) (zt wt v : ℂ) : ℝ :=
  Real.exp (-α * ‖zt - v‖ ^ 2 - β * ‖v - wt‖ ^ 2) -
    Real.exp (-β * ‖zt - v‖ ^ 2 - α * ‖v - wt‖ ^ 2)

private lemma abs_gaussianDiff_le {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (zt wt v : ℂ) :
    |gaussianDiff α β zt wt v| ≤ Real.exp (-min α β * ‖zt - v‖ ^ 2) := by
  have hc : min α β ≤ α ∧ min α β ≤ β := ⟨min_le_left α β, min_le_right α β⟩
  have h1 : Real.exp (-α * ‖zt - v‖ ^ 2 - β * ‖v - wt‖ ^ 2) ≤
      Real.exp (-min α β * ‖zt - v‖ ^ 2) :=
    Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ‖zt - v‖, sq_nonneg ‖v - wt‖])
  have h2 : Real.exp (-β * ‖zt - v‖ ^ 2 - α * ‖v - wt‖ ^ 2) ≤
      Real.exp (-min α β * ‖zt - v‖ ^ 2) :=
    Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ‖zt - v‖, sq_nonneg ‖v - wt‖])
  rw [gaussianDiff, abs_le]
  constructor <;> linarith [Real.exp_pos (-α * ‖zt - v‖ ^ 2 - β * ‖v - wt‖ ^ 2),
    Real.exp_pos (-β * ‖zt - v‖ ^ 2 - α * ‖v - wt‖ ^ 2)]

private lemma integrable_exp_neg_mul_norm_sq {c : ℝ} (hc : 0 < c) (zt : ℂ) :
    Integrable (fun v : ℂ ↦ Real.exp (-c * ‖zt - v‖ ^ 2)) volume := by
  have _ : IsProbabilityMeasure (weightedFockMeasure 2 c) :=
    isProbabilityMeasure_weightedFockMeasure zero_lt_two hc
  have hint : Integrable (fun _ : ℂ ↦ (1 : ℝ)) (weightedFockMeasure 2 c) := integrable_const 1
  rw [integrable_weightedFockMeasure_iff zero_lt_two hc] at hint
  have hkap : 0 < kappaFock 2 c := kappaFock_pos zero_lt_two hc
  have hbase : Integrable (fun w : ℂ ↦ Real.exp (-c * ‖w‖ ^ 2)) volume := by
    refine (hint.div_const (kappaFock 2 c)).congr (ae_of_all _ fun w ↦ ?_)
    simp only [smul_eq_mul, mul_one, Real.rpow_two]; field_simp [hkap.ne']
  change Integrable ((fun w : ℂ ↦ Real.exp (-c * ‖w‖ ^ 2)) ∘ fun v ↦ zt - v) volume
  exact ((volume.measurePreserving_sub_left zt).integrable_comp_emb
    (MeasurableEquiv.subLeft zt).measurableEmbedding).mpr hbase

private lemma integrable_gaussianDiff {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (zt wt : ℂ) :
    Integrable (gaussianDiff α β zt wt) volume := by
  have hcont : Continuous (gaussianDiff α β zt wt) :=
    (Real.continuous_exp.comp
      ((continuous_const.mul ((continuous_const.sub continuous_id).norm.pow 2)).sub
        (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2)))).sub
    (Real.continuous_exp.comp
      ((continuous_const.mul ((continuous_const.sub continuous_id).norm.pow 2)).sub
        (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2))))
  refine (integrable_exp_neg_mul_norm_sq (lt_min hα hβ) zt).mono' hcont.aestronglyMeasurable
    (ae_of_all _ fun v ↦ ?_)
  rw [Real.norm_eq_abs]; exact abs_gaussianDiff_le hα hβ zt wt v

private lemma integral_gaussianDiff_eq_zero (α β : ℝ) (zt wt : ℂ) :
    ∫ v : ℂ, gaussianDiff α β zt wt v ∂volume = 0 := by
  have hrefl := (volume.measurePreserving_sub_left (zt + wt)).integral_comp
    (MeasurableEquiv.subLeft (zt + wt)).measurableEmbedding (gaussianDiff α β zt wt)
  have hneg : ∀ v : ℂ, gaussianDiff α β zt wt (zt + wt - v) = -gaussianDiff α β zt wt v :=
    fun v ↦ by
      have h1 : zt - (zt + wt - v) = v - wt := by ring
      have h2 : (zt + wt - v) - wt = zt - v := by ring
      simp only [gaussianDiff, h1, h2]; ring_nf
  simp_rw [hneg, integral_neg] at hrefl; linarith

private lemma tendsto_setIntegral_exp_neg_mul_norm_sq_gt {c : ℝ} (hc : 0 < c) :
    Tendsto (fun R : ℝ ↦ ∫ v in {v : ℂ | R ≤ ‖v‖}, Real.exp (-c * ‖v‖ ^ 2) ∂volume)
      atTop (𝓝 0) := by
  have hmeas : ∀ R : ℝ, MeasurableSet {v' : ℂ | R ≤ ‖v'‖} := fun R ↦
    (isClosed_le continuous_const continuous_norm).measurableSet
  have hbase : Integrable (fun w : ℂ ↦ Real.exp (-c * ‖w‖ ^ 2)) volume := by
    simpa using integrable_exp_neg_mul_norm_sq hc 0
  have htend : Tendsto
      (fun R : ℝ ↦ ∫ v : ℂ, {v' : ℂ | R ≤ ‖v'‖}.indicator (fun w ↦ Real.exp (-c * ‖w‖ ^ 2)) v
        ∂volume)
      atTop (𝓝 (∫ _ : ℂ, (0 : ℝ) ∂volume)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun v ↦ Real.exp (-c * ‖v‖ ^ 2))
      (Eventually.of_forall fun R ↦ (hbase.indicator (hmeas R)).aestronglyMeasurable)
      (Eventually.of_forall fun R ↦ ae_of_all _ fun v ↦ ?_) hbase (ae_of_all _ fun v ↦ ?_)
    · by_cases hv : R ≤ ‖v‖
      · simp [hv, Real.norm_of_nonneg (Real.exp_pos _).le]
      · simp [hv, (Real.exp_pos _).le]
    · refine tendsto_nhds_of_eventually_eq ?_
      filter_upwards [eventually_gt_atTop ‖v‖] with R hR
      simp [not_le.mpr hR]
  simp only [integral_zero] at htend
  exact htend.congr fun R ↦ integral_indicator (hmeas R)

private lemma cpow_half_hasFDerivAt_of_re_pos {m : ℝ} {u : ℂ} (hu : 0 < u.re) :
    HasFDerivAt (fun x : ℂ ↦ x ^ ((m / 2 : ℝ) : ℂ))
      (((ContinuousLinearMap.toSpanSingleton ℂ
        (((m / 2 : ℝ) : ℂ) * u ^ (((m / 2 : ℝ) : ℂ) - 1))).restrictScalars ℝ)) u := by
  simpa using (((hasDerivAt_id u).cpow_const
    (Complex.mem_slitPlane_iff.mpr (Or.inl hu))).hasFDerivAt).restrictScalars ℝ

private lemma abs_det_cpow_half {m : ℝ} {u : ℂ} (hu : 0 < u.re) :
    |(((ContinuousLinearMap.toSpanSingleton ℂ
      (((m / 2 : ℝ) : ℂ) * u ^ (((m / 2 : ℝ) : ℂ) - 1))).restrictScalars ℝ)).det| =
      (m / 2) ^ 2 * ‖u‖ ^ (m - 2) := by
  have hu0 : u ≠ 0 := fun h0 ↦ by simp [h0] at hu
  have hnorm_u : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  have hdet : (((ContinuousLinearMap.toSpanSingleton ℂ
      (((m / 2 : ℝ) : ℂ) * u ^ (((m / 2 : ℝ) : ℂ) - 1))).restrictScalars ℝ)).det =
      ‖((m / 2 : ℝ) : ℂ) * u ^ (((m / 2 : ℝ) : ℂ) - 1)‖ ^ 2 :=
    det_toSpanSingleton_real _
  rw [hdet, abs_of_nonneg (sq_nonneg _), norm_mul, Complex.norm_real, Real.norm_eq_abs,
    ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_cpow_real, mul_pow, sq_abs,
    ← Real.rpow_natCast (‖u‖ ^ (m / 2 - 1)) 2, ← Real.rpow_mul hnorm_u.le, Nat.cast_ofNat]
  congr 2; ring

private lemma cpow_cpow_inv_of_abs_mul_arg_le {p : ℝ} (hp : p ≠ 0) {u : ℂ}
    (hu : u ≠ 0) (hθ_bd : |p * u.arg| ≤ Real.pi / 4) :
    (u ^ (p : ℂ)) ^ ((p⁻¹ : ℝ) : ℂ) = u := by
  have hup0 : u ^ (p : ℂ) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hu]; exact Complex.exp_ne_zero _
  have him : (Complex.log u * (p : ℂ)).im = p * u.arg := by simp [Complex.log_im, mul_comm]
  have him₁ : -Real.pi < (Complex.log u * (p : ℂ)).im := by
    rw [him]; linarith [(abs_le.mp hθ_bd).1, Real.pi_pos]
  have him₂ : (Complex.log u * (p : ℂ)).im ≤ Real.pi := by
    rw [him]; linarith [(abs_le.mp hθ_bd).2, Real.pi_pos]
  rw [Complex.cpow_def_of_ne_zero hup0, Complex.cpow_def_of_ne_zero hu,
    Complex.log_exp him₁ him₂, mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hp,
    Complex.ofReal_one, mul_one, Complex.exp_log hu]

private lemma norm_cpow_sub_ofReal_le {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {x : ℝ} (hx : 0 < x)
    {v : ℂ} (hv : ‖v - (x : ℂ)‖ ≤ x / 2) :
    ‖v ^ (p : ℂ) - ((x ^ p : ℝ) : ℂ)‖ ≤ p * ((1 / 2 : ℝ) * x) ^ (p - 1) * ‖v - (x : ℂ)‖ := by
  let H : Set ℂ := {ξ : ℂ | 0 < ξ.re}
  have hH_conv : Convex ℝ H := by
    intro a ha b hb s t hs ht hst
    change 0 < (s • a + t • b).re
    simp only [Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul]
    rcases eq_or_lt_of_le hs with rfl | hs'
    · simp only [zero_add] at hst; subst hst; simpa [H] using hb
    · nlinarith [show 0 < a.re from ha, show 0 < b.re from hb]
  have hv_re : (1 / 2 : ℝ) * x ≤ v.re := by
    have h1 : |v.re - x| ≤ ‖v - (x : ℂ)‖ :=
      (by simp : |v.re - x| = |((v - (x : ℂ)).re)|).trans_le (Complex.abs_re_le_norm _)
    linarith [(abs_le.mp (h1.trans hv)).1]
  have hseg : segment ℝ (x : ℂ) v ⊆ H :=
    hH_conv.segment_subset (show (x : ℂ) ∈ H by simpa [H] using hx)
      (show v ∈ H by simpa [H] using (by linarith : 0 < v.re))
  have hderiv : ∀ ξ ∈ segment ℝ (x : ℂ) v,
      HasDerivWithinAt (fun z : ℂ ↦ z ^ (p : ℂ)) ((p : ℂ) * ξ ^ ((p : ℂ) - 1))
        (segment ℝ (x : ℂ) v) ξ := fun ξ hξ ↦ by
    simpa using ((hasDerivAt_id ξ).cpow_const
      (Complex.mem_slitPlane_iff.mpr (Or.inl (hseg hξ)))).hasDerivWithinAt
  have hnorm_d : ∀ ξ ∈ segment ℝ (x : ℂ) v,
      ‖(p : ℂ) * ξ ^ ((p : ℂ) - 1)‖ ≤ p * ((1 / 2 : ℝ) * x) ^ (p - 1) := by
    intro ξ hξ
    rcases hξ with ⟨s, t, hs, ht, hst, rfl⟩
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hp0.le,
      ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_cpow_real]
    have hre_ge : (1 / 2 : ℝ) * x ≤ (s • (x : ℂ) + t • v).re := by
      simp only [Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul, Complex.ofReal_re]
      rcases eq_or_lt_of_le hs with rfl | hs'
      · simp only [zero_add] at hst; subst hst; simpa using hv_re
      · nlinarith
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (by positivity)
        (hre_ge.trans (Complex.re_le_norm _)) (by linarith)) hp0.le
  rw [Complex.ofReal_cpow hx.le p]
  exact (convex_segment (x : ℂ) v).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hnorm_d
    (left_mem_segment ℝ (x : ℂ) v) (right_mem_segment ℝ (x : ℂ) v)

private lemma commutatorKernelDiff_outer_integral_le {m α β M R ε : ℝ}
    (hm : 2 < m) (hα : 0 < α) (hR : 0 < R) (hε : 0 < ε)
    {C_diff c_diff K_sc R_tail1 : ℝ}
    (hdiff : ∀ z u w : ℂ, |commutatorKernelDiff m α β z u w| ≤
      C_diff * (Real.exp (-c_diff * (bergmanDist m α z u ^ 2 + bergmanDist m α u w ^ 2)) /
        (intrinsicScale m α z * intrinsicScale m α w * (intrinsicScale m α u) ^ 2)))
    (hscale : ∀ z u : ℂ, (intrinsicScale m α u)⁻¹ ≤
      K_sc * Real.exp ((c_diff / 2) * bergmanDist m α z u ^ 2) * (intrinsicScale m α z)⁻¹)
    (htail : ∀ R' ≥ R_tail1, ∀ z : ℂ,
      ∫ u : ℂ, Set.indicator {u' | R' < bergmanDist m α z u'}
        (auxGaussianKernel m α (c_diff / 2) z) u ∂volume ≤
          ε / (3 * (C_diff * K_sc ^ 2 * Real.exp ((c_diff / 2) * M ^ 2))))
    (hC_diff : 0 < C_diff) (hc_diff : 0 < c_diff) (hK_sc : 0 < K_sc) (hR_tail : 2 * R_tail1 ≤ R)
    {z₀ w : ℂ} (hw : bergmanDist m α z₀ w ≤ M) :
    |∫ u in (bergmanBall m α z₀ R)ᶜ, commutatorKernelDiff m α β z₀ u w ∂volume| ≤
      (ε / 3) / (intrinsicScale m α z₀) ^ 2 := by
  have hm0 : 0 < m := by linarith
  let C_M : ℝ := C_diff * K_sc ^ 2 * Real.exp ((c_diff / 2) * M ^ 2)
  have hC_M : 0 < C_M := by dsimp only [C_M]; positivity
  let S_out : Set ℂ := {u : ℂ | R / 2 < bergmanDist m α z₀ u}
  have hS_out_meas : MeasurableSet S_out :=
    (isOpen_lt continuous_const
      (Continuous.comp (bergmanDist_continuous hm hα)
        (continuous_const.prodMk continuous_id))).measurableSet
  have hsub_out : (bergmanBall m α z₀ R)ᶜ ⊆ S_out := fun u hu ↦ by
    have hge : R ≤ bergmanDist m α z₀ u := not_lt.mp (by simpa [mem_bergmanBall_iff] using hu)
    change R / 2 < bergmanDist m α z₀ u; linarith
  have hw_d : bergmanDist m α z₀ w ^ 2 ≤ M ^ 2 :=
    sq_le_sq.mpr (by
      rw [abs_of_nonneg (bergmanDist_nonneg hm0 hα z₀ w),
        abs_of_nonneg ((bergmanDist_nonneg hm0 hα z₀ w).trans hw)]
      exact hw)
  have hsc_w' : (intrinsicScale m α w)⁻¹ ≤
      K_sc * Real.exp ((c_diff / 2) * M ^ 2) * (intrinsicScale m α z₀)⁻¹ := by
    have h1 := hscale z₀ w
    have hexp_w : Real.exp ((c_diff / 2) * bergmanDist m α z₀ w ^ 2) ≤
        Real.exp ((c_diff / 2) * M ^ 2) := Real.exp_le_exp.mpr (by nlinarith)
    have hpos_z₀ := inv_nonneg.mpr (intrinsicScale_pos hm0 hα z₀).le
    exact h1.trans (by gcongr)
  have hpt_out : ∀ u : ℂ, ‖commutatorKernelDiff m α β z₀ u w‖ ≤
      (C_M / (intrinsicScale m α z₀) ^ 2) * auxGaussianKernel m α (c_diff / 2) z₀ u := by
    intro u; rw [Real.norm_eq_abs]
    have hexp_le : Real.exp (-c_diff * (bergmanDist m α z₀ u ^ 2 + bergmanDist m α u w ^ 2)) ≤
        Real.exp (-(c_diff / 2) * bergmanDist m α z₀ u ^ 2) *
          Real.exp (-(c_diff / 2) * bergmanDist m α z₀ u ^ 2) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (bergmanDist m α u w)])
    have hsc_u := hscale z₀ u
    have hexp_u_cancel : Real.exp (-(c_diff / 2) * bergmanDist m α z₀ u ^ 2) *
        Real.exp ((c_diff / 2) * bergmanDist m α z₀ u ^ 2) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    have hpos_z₀ := inv_nonneg.mpr (intrinsicScale_pos hm0 hα z₀).le
    have hpos_w := inv_nonneg.mpr (intrinsicScale_pos hm0 hα w).le
    have hpos_u := inv_nonneg.mpr (intrinsicScale_pos hm0 hα u).le
    calc |commutatorKernelDiff m α β z₀ u w|
        ≤ C_diff * (Real.exp (-c_diff * (bergmanDist m α z₀ u ^ 2 + bergmanDist m α u w ^ 2)) *
            ((intrinsicScale m α z₀)⁻¹ *
              ((intrinsicScale m α w)⁻¹ *
                ((intrinsicScale m α u)⁻¹ * (intrinsicScale m α u)⁻¹)))) := by
          refine (hdiff z₀ u w).trans_eq ?_
          rw [div_eq_mul_inv, mul_inv, mul_inv, sq (intrinsicScale m α u), mul_inv]; ring
      _ ≤ C_diff * ((Real.exp (-(c_diff / 2) * bergmanDist m α z₀ u ^ 2) *
              Real.exp (-(c_diff / 2) * bergmanDist m α z₀ u ^ 2)) *
            ((intrinsicScale m α z₀)⁻¹ *
              ((K_sc * Real.exp ((c_diff / 2) * M ^ 2) * (intrinsicScale m α z₀)⁻¹) *
                ((K_sc * Real.exp ((c_diff / 2) * bergmanDist m α z₀ u ^ 2) *
                  (intrinsicScale m α z₀)⁻¹) * (intrinsicScale m α u)⁻¹)))) := by gcongr
      _ = (C_M / (intrinsicScale m α z₀) ^ 2) * auxGaussianKernel m α (c_diff / 2) z₀ u := by
          have h_lhs : C_diff * (Real.exp (-(c_diff / 2) * bergmanDist m α z₀ u ^ 2) *
              Real.exp (-(c_diff / 2) * bergmanDist m α z₀ u ^ 2) *
              ((intrinsicScale m α z₀)⁻¹ *
                (K_sc * Real.exp ((c_diff / 2) * M ^ 2) * (intrinsicScale m α z₀)⁻¹ *
                  (K_sc * Real.exp ((c_diff / 2) * bergmanDist m α z₀ u ^ 2) *
                    (intrinsicScale m α z₀)⁻¹ * (intrinsicScale m α u)⁻¹)))) =
              (C_M / (intrinsicScale m α z₀) ^ 2) * auxGaussianKernel m α (c_diff / 2) z₀ u *
                (Real.exp (-(c_diff / 2) * bergmanDist m α z₀ u ^ 2) *
                  Real.exp ((c_diff / 2) * bergmanDist m α z₀ u ^ 2)) := by
            dsimp only [C_M]
            rw [auxGaussianKernel_def]
            have hz0_ne : intrinsicScale m α z₀ ≠ 0 := (intrinsicScale_pos hm0 hα z₀).ne'
            have hu_ne : intrinsicScale m α u ≠ 0 := (intrinsicScale_pos hm0 hα u).ne'
            field_simp [hz0_ne, hu_ne]
          rw [h_lhs, hexp_u_cancel, mul_one]
  have hconst_nn : 0 ≤ C_M / (intrinsicScale m α z₀) ^ 2 := by
    positivity [intrinsicScale_pos hm0 hα z₀]
  have hint_g := integrable_auxGaussianKernel hm hα (by positivity : 0 < c_diff / 2) z₀
  have hnorm_le := norm_integral_le_of_norm_le
    ((hint_g.const_mul (C_M / (intrinsicScale m α z₀) ^ 2)).restrict (s := (bergmanBall m α z₀ R)ᶜ))
    (ae_of_all _ hpt_out)
  rw [Real.norm_eq_abs, integral_const_mul] at hnorm_le
  have hset_le := setIntegral_mono_set hint_g.integrableOn
    (ae_of_all _ fun u ↦ auxGaussianKernel_nonneg hm0 hα (c_diff / 2) z₀ u)
    (Eventually.of_forall hsub_out)
  rw [← integral_indicator hS_out_meas] at hset_le
  calc |∫ u in (bergmanBall m α z₀ R)ᶜ, commutatorKernelDiff m α β z₀ u w ∂volume|
      ≤ (C_M / (intrinsicScale m α z₀) ^ 2) *
          ∫ u in (bergmanBall m α z₀ R)ᶜ, auxGaussianKernel m α (c_diff / 2) z₀ u ∂volume :=
        hnorm_le
    _ ≤ (C_M / (intrinsicScale m α z₀) ^ 2) *
          ∫ u : ℂ, S_out.indicator (auxGaussianKernel m α (c_diff / 2) z₀) u ∂volume :=
        mul_le_mul_of_nonneg_left hset_le hconst_nn
    _ ≤ (C_M / (intrinsicScale m α z₀) ^ 2) * (ε / (3 * C_M)) :=
        mul_le_mul_of_nonneg_left (htail (R / 2) (by linarith) z₀) hconst_nn
    _ = (ε / 3) / (intrinsicScale m α z₀) ^ 2 := by field_simp [hC_M.ne']

private lemma cpow_half_image_compl_subset {m α R r : ℝ} (hm : 2 < m) (hα : 0 < α)
    (hR : 0 < R) (hr : 1 ≤ r)
    (hR_half : R / (2 * (((m * Real.sqrt α) / 2) * (3 / 2 : ℝ) ^ (m / 2 - 1) *
        (2 / m) * (1 / 2 : ℝ) ^ (2 / m - 1))) *
      max 1 ((2 / m) * (1 / 2 : ℝ) ^ (2 / m - 1)) ≤ r ^ (m / 2) / 2)
    (hR_sin : R / (2 * (((m * Real.sqrt α) / 2) * (3 / 2 : ℝ) ^ (m / 2 - 1) *
        (2 / m) * (1 / 2 : ℝ) ^ (2 / m - 1))) ≤
      Real.sin (Real.pi / 4) * r ^ (m / 2)) :
    ((fun u : ℂ ↦ u ^ ((m / 2 : ℝ) : ℂ)) '' bergmanBall m α (r : ℂ) R)ᶜ ⊆
      {v : ℂ | R / (2 * (((m * Real.sqrt α) / 2) * (3 / 2 : ℝ) ^ (m / 2 - 1) *
        (2 / m) * (1 / 2 : ℝ) ^ (2 / m - 1))) ≤ ‖v - ((r ^ (m / 2) : ℝ) : ℂ)‖} := by
  have hm0 : 0 < m := by linarith
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  let A : ℝ := (m * Real.sqrt α) / 2; have hA : 0 < A := by positivity
  let C_dist : ℝ := A * (3 / 2 : ℝ) ^ (m / 2 - 1) * (2 / m) * (1 / 2 : ℝ) ^ (2 / m - 1)
  have hC_dist : 0 < C_dist := by dsimp only [C_dist]; positivity
  let C_inv : ℝ := max 1 ((2 / m) * (1 / 2 : ℝ) ^ (2 / m - 1))
  let xt : ℝ := r ^ (m / 2); have hxt_pos : 0 < xt := Real.rpow_pos_of_pos hr_pos _
  have hsin_pi4_pos : 0 < Real.sin (Real.pi / 4) :=
    Real.sin_pos_of_mem_Ioo ⟨by positivity, by linarith [Real.pi_pos]⟩
  intro v hv
  rw [Set.mem_ofPred_eq]
  change R / (2 * C_dist) ≤ ‖v - (xt : ℂ)‖
  change (R / (2 * C_dist)) * C_inv ≤ xt / 2 at hR_half
  change R / (2 * C_dist) ≤ Real.sin (Real.pi / 4) * xt at hR_sin
  by_contra hnot
  have hlt : ‖v - (xt : ℂ)‖ < R / (2 * C_dist) := not_le.mp hnot
  apply hv
  have hv_half : ‖v - (xt : ℂ)‖ ≤ xt / 2 := by
    have h1 : (R / (2 * C_dist)) * 1 ≤ (R / (2 * C_dist)) * C_inv :=
      mul_le_mul_of_nonneg_left (le_max_left 1 _) (by positivity)
    linarith
  have hv_sin : ‖v - (xt : ℂ)‖ ≤ Real.sin (Real.pi / 4) * xt := hlt.le.trans hR_sin
  have hsin_lt1 : Real.sin (Real.pi / 4) < 1 := by
    rw [Real.sin_pi_div_four]
    have hsq2 : Real.sqrt 2 < 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
    linarith
  have hv_arg : |v.arg| ≤ Real.pi / 4 :=
    abs_arg_le_of_norm_sub_ofReal_le hxt_pos (by positivity) hsin_lt1
      (by positivity) (by linarith [Real.pi_pos]) le_rfl hv_sin
  have hv_re : (1 / 2 : ℝ) * xt ≤ v.re := by
    have h1 : |v.re - xt| ≤ ‖v - (xt : ℂ)‖ :=
      (by simp : |v.re - xt| = |((v - (xt : ℂ)).re)|).trans_le (Complex.abs_re_le_norm _)
    linarith [(abs_le.mp (h1.trans hv_half)).1]
  have hv0 : v ≠ 0 := fun h0 ↦ by simp [h0] at hv_re; linarith
  let u : ℂ := v ^ ((2 / m : ℝ) : ℂ)
  have h2m_le1 : 2 / m ≤ 1 := (div_le_one hm0).mpr hm.le
  have hθ_v : |(2 / m) * v.arg| ≤ Real.pi / 4 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 / m)]; nlinarith [abs_nonneg v.arg]
  have hΦu : u ^ ((m / 2 : ℝ) : ℂ) = v := by
    dsimp only [u]
    have hinv_eq : ((2 / m : ℝ)⁻¹ : ℝ) = m / 2 := by field_simp [hm0.ne']
    rw [← hinv_eq]; exact cpow_cpow_inv_of_abs_mul_arg_le (by positivity : 2 / m ≠ 0) hv0 hθ_v
  have hu_sub : ‖u - (r : ℂ)‖ ≤
      (2 / m) * (1 / 2 : ℝ) ^ (2 / m - 1) * r ^ (1 - m / 2) * ‖v - (xt : ℂ)‖ := by
    have h1 := norm_cpow_sub_ofReal_le (by positivity : 0 < 2 / m) h2m_le1 hxt_pos hv_half
    have hxt_pow : ((xt ^ (2 / m) : ℝ) : ℂ) = (r : ℂ) := by
      dsimp only [xt]; rw [← Real.rpow_mul hr_pos.le,
        show (m / 2) * (2 / m) = 1 by field_simp [hm0.ne'], Real.rpow_one]
    have hxt_half : ((1 / 2 : ℝ) * xt) ^ (2 / m - 1) =
        (1 / 2 : ℝ) ^ (2 / m - 1) * r ^ (1 - m / 2) := by
      dsimp only [xt]; rw [Real.mul_rpow (by norm_num) hxt_pos.le, ← Real.rpow_mul hr_pos.le]
      congr 2; field_simp [hm0.ne']
    rw [hxt_pow, hxt_half] at h1; simpa [u, mul_assoc] using h1
  have hu_half : ‖u - (r : ℂ)‖ ≤ r / 2 := by
    have h1 : (R / (2 * C_dist)) * ((2 / m) * (1 / 2 : ℝ) ^ (2 / m - 1)) ≤ xt / 2 :=
      (mul_le_mul_of_nonneg_left (le_max_right 1 _) (by positivity)).trans hR_half
    have hprod : (2 / m) * (1 / 2 : ℝ) ^ (2 / m - 1) * ‖v - (xt : ℂ)‖ ≤ xt / 2 :=
      (mul_le_mul_of_nonneg_left hlt.le (by positivity)).trans (by linarith [h1])
    have hr_pow : r ^ (1 - m / 2) * xt = r := by
      dsimp only [xt]; rw [← Real.rpow_add hr_pos]; ring_nf; exact Real.rpow_one r
    calc ‖u - (r : ℂ)‖
        ≤ r ^ (1 - m / 2) * ((2 / m) * (1 / 2 : ℝ) ^ (2 / m - 1) * ‖v - (xt : ℂ)‖) :=
          hu_sub.trans_eq (by ring)
      _ ≤ r ^ (1 - m / 2) * (xt / 2) := mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = r / 2 := by rw [← mul_div_assoc, hr_pow]
  have hu_norm : ‖u‖ ≤ (3 / 2 : ℝ) * r := by
    calc ‖u‖ ≤ ‖(r : ℂ)‖ + ‖u - (r : ℂ)‖ := norm_le_insert' u (r : ℂ)
      _ ≤ (3 / 2 : ℝ) * r := by
          rw [Complex.norm_real, Real.norm_of_nonneg hr_pos.le]; linarith
  have hd_u : bergmanDist m α (r : ℂ) u < R := by
    have hl := bergmanDist_line_le hm hα (by linarith : 1 ≤ (3 / 2 : ℝ) * r)
      (by rw [Complex.norm_real, Real.norm_of_nonneg hr_pos.le]; linarith) hu_norm
    rw [Real.mul_rpow (by norm_num) hr_pos.le] at hl
    have hr_cancel : r ^ (m / 2 - 1) * r ^ (1 - m / 2) = 1 := by
      rw [← Real.rpow_add hr_pos]; ring_nf; exact Real.rpow_zero r
    calc bergmanDist m α (r : ℂ) u
        ≤ A * ((3 / 2 : ℝ) ^ (m / 2 - 1) * r ^ (m / 2 - 1)) *
            ((2 / m) * (1 / 2 : ℝ) ^ (2 / m - 1) * r ^ (1 - m / 2) * ‖v - (xt : ℂ)‖) :=
          hl.trans (mul_le_mul_of_nonneg_left hu_sub (by positivity))
      _ = C_dist * ‖v - (xt : ℂ)‖ := by
          have : A * ((3 / 2 : ℝ) ^ (m / 2 - 1) * r ^ (m / 2 - 1)) *
              ((2 / m) * (1 / 2 : ℝ) ^ (2 / m - 1) * r ^ (1 - m / 2) * ‖v - (xt : ℂ)‖) =
              C_dist * (r ^ (m / 2 - 1) * r ^ (1 - m / 2)) * ‖v - (xt : ℂ)‖ := by
            dsimp only [C_dist, A]; ring
          rw [this, hr_cancel, mul_one]
      _ < C_dist * (R / (2 * C_dist)) := mul_lt_mul_of_pos_left hlt hC_dist
      _ = R / 2 := by field_simp [hC_dist.ne']
      _ < R := by linarith
  exact ⟨u, by rw [mem_bergmanBall_iff]; exact hd_u, hΦu⟩

private lemma abs_setIntegral_modelDiff_le {m α β R ε r : ℝ} (hm : 2 < m) (hα : 0 < α) (hβ : 0 < β)
    (hR : 0 < R) (hε : 0 < ε) (hr1 : 1 ≤ r) {w : ℂ} (hw_norm_ub : ‖w‖ ≤ (3 / 2 : ℝ) * r)
    (hB_R_geom : ∀ x ∈ bergmanBall m α (r : ℂ) R,
      0 < x.re ∧ (1 / 2 : ℝ) * r ≤ ‖x‖ ∧ ‖x‖ ≤ (3 / 2 : ℝ) * r ∧ |x.arg| ≤ Real.pi / (2 * m))
    (hR_half : R / (2 * (((m * Real.sqrt α) / 2) * (3 / 2 : ℝ) ^ (m / 2 - 1) *
        (2 / m) * (1 / 2 : ℝ) ^ (2 / m - 1))) *
      max 1 ((2 / m) * (1 / 2 : ℝ) ^ (2 / m - 1)) ≤ r ^ (m / 2) / 2)
    (hR_sin : R / (2 * (((m * Real.sqrt α) / 2) * (3 / 2 : ℝ) ^ (m / 2 - 1) *
        (2 / m) * (1 / 2 : ℝ) ^ (2 / m - 1))) ≤ Real.sin (Real.pi / 4) * r ^ (m / 2))
    (htail_g : ∫ v in {v : ℂ | R / (2 * (((m * Real.sqrt α) / 2) * (3 / 2 : ℝ) ^ (m / 2 - 1) *
        (2 / m) * (1 / 2 : ℝ) ^ (2 / m - 1))) ≤ ‖v‖},
      Real.exp (-min α β * ‖v‖ ^ 2) ∂volume ≤
        ε / (3 * (((m ^ 2 / (4 * Real.pi)) ^ 2 * α * β) * (m / 2)⁻¹ ^ 2 *
          (3 / 2 : ℝ) ^ (m - 2) / ((m * Real.sqrt α) / 2) ^ 2))) :
    |∫ u in bergmanBall m α (r : ℂ) R,
      ((m ^ 2 / (4 * Real.pi)) ^ 2 * α * β) * ‖u * w‖ ^ (m - 2) *
        gaussianDiff α β ((r : ℂ) ^ ((m / 2 : ℝ) : ℂ)) (w ^ ((m / 2 : ℝ) : ℂ))
          (u ^ ((m / 2 : ℝ) : ℂ)) ∂volume| ≤
      (ε / 3) / (intrinsicScale m α (r : ℂ)) ^ 2 := by
  have hm0 : 0 < m := by linarith
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr1
  let A : ℝ := (m * Real.sqrt α) / 2; have hA : 0 < A := by positivity
  let κ : ℝ := (m ^ 2 / (4 * Real.pi)) ^ 2 * α * β; have hκ : 0 < κ := by positivity
  let C_pref : ℝ := κ * (m / 2)⁻¹ ^ 2 * (3 / 2 : ℝ) ^ (m - 2) / A ^ 2
  have hC_pref : 0 < C_pref := by dsimp only [C_pref]; positivity
  let C_dist : ℝ := A * (3 / 2 : ℝ) ^ (m / 2 - 1) * (2 / m) * (1 / 2 : ℝ) ^ (2 / m - 1)
  have hC_dist : 0 < C_dist := by dsimp only [C_dist]; positivity
  let B_R : Set ℂ := bergmanBall m α (r : ℂ) R
  have hB_R_meas : MeasurableSet B_R := measurableSet_bergmanBall hm hα (r : ℂ) R
  let Φ : ℂ → ℂ := fun u ↦ u ^ ((m / 2 : ℝ) : ℂ)
  let zt : ℂ := Φ (r : ℂ); let wt : ℂ := Φ w
  let f' : ℂ → ℂ →L[ℝ] ℂ := fun u ↦
    (ContinuousLinearMap.toSpanSingleton ℂ
      (((m / 2 : ℝ) : ℂ) * u ^ (((m / 2 : ℝ) : ℂ) - 1))).restrictScalars ℝ
  have hΦ_deriv : ∀ u ∈ B_R, HasFDerivWithinAt Φ (f' u) B_R u := fun u hu ↦
    (cpow_half_hasFDerivAt_of_re_pos (hB_R_geom u hu).1).hasFDerivWithinAt
  have hΦ_inj : Set.InjOn Φ B_R := by
    intro u₁ hu₁ u₂ hu₂ heq
    obtain ⟨_, hu₁_lb, _, hu₁_arg⟩ := hB_R_geom u₁ hu₁
    obtain ⟨_, hu₂_lb, _, hu₂_arg⟩ := hB_R_geom u₂ hu₂
    have hθ_le : ∀ {u : ℂ}, |u.arg| ≤ Real.pi / (2 * m) → |(m / 2) * u.arg| ≤ Real.pi / 4 := by
      intro u hu_a; rw [abs_mul, abs_of_pos (by positivity : 0 < m / 2)]
      calc (m / 2) * |u.arg| ≤ (m / 2) * (Real.pi / (2 * m)) :=
            mul_le_mul_of_nonneg_left hu_a (by positivity)
        _ = Real.pi / 4 := by field_simp [hm0.ne']; ring
    have hinv₁ := cpow_cpow_inv_of_abs_mul_arg_le (by positivity : m / 2 ≠ 0)
      (norm_pos_iff.mp (by linarith)) (hθ_le hu₁_arg)
    have hinv₂ := cpow_cpow_inv_of_abs_mul_arg_le (by positivity : m / 2 ≠ 0)
      (norm_pos_iff.mp (by linarith)) (hθ_le hu₂_arg)
    dsimp only [Φ] at heq; rw [← hinv₁, ← hinv₂, heq]
  have hcov := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
    hB_R_meas hΦ_deriv hΦ_inj (gaussianDiff α β zt wt)
  have hmodel_eq : ∫ u in B_R, κ * ‖u * w‖ ^ (m - 2) * gaussianDiff α β zt wt (Φ u) ∂volume =
      (κ * (m / 2)⁻¹ ^ 2 * ‖w‖ ^ (m - 2)) *
        ∫ v in Φ '' B_R, gaussianDiff α β zt wt v ∂volume := by
    rw [hcov, ← integral_const_mul]
    refine setIntegral_congr_fun hB_R_meas fun u hu ↦ ?_
    have hdet := abs_det_cpow_half (m := m) (hB_R_geom u hu).1
    rw [smul_eq_mul, hdet, norm_mul, Real.mul_rpow (norm_nonneg u) (norm_nonneg w)]
    have hm2_ne : (m / 2 : ℝ) ≠ 0 := by positivity
    field_simp [hm2_ne]
  have hImg_meas : MeasurableSet (Φ '' B_R) := by
    have hsub_eq : Φ '' B_R = (B_R.domRestrict Φ) '' Set.univ := by
      ext y
      simp only [Set.mem_image, Set.mem_univ, Set.domRestrict_apply, true_and, Subtype.exists]
      exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, hxy⟩, fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, hxy⟩⟩
    rw [hsub_eq]
    exact (measurableEmbedding_of_fderivWithin hB_R_meas hΦ_deriv hΦ_inj).measurableSet_image'
      MeasurableSet.univ
  have hcomp_eq : |∫ v in Φ '' B_R, gaussianDiff α β zt wt v ∂volume| ≤
      ∫ v in (Φ '' B_R)ᶜ, Real.exp (-min α β * ‖zt - v‖ ^ 2) ∂volume := by
    have hsplit := integral_add_compl hImg_meas (integrable_gaussianDiff hα hβ zt wt)
    rw [integral_gaussianDiff_eq_zero α β zt wt] at hsplit
    rw [eq_neg_of_add_eq_zero_left hsplit, abs_neg]
    exact norm_integral_le_of_norm_le (integrable_exp_neg_mul_norm_sq (lt_min hα hβ) zt).restrict
      (ae_of_all _ fun v ↦
        (Real.norm_eq_abs _).trans_le (abs_gaussianDiff_le hα hβ zt wt v))
  have hzt_eq : zt = ((r ^ (m / 2) : ℝ) : ℂ) := by
    dsimp only [zt, Φ]; rw [Complex.ofReal_cpow hr_pos.le]
  have hsub_compl : (Φ '' B_R)ᶜ ⊆ {v : ℂ | R / (2 * C_dist) ≤ ‖v - zt‖} := by
    have h := cpow_half_image_compl_subset hm hα hR hr1 hR_half hR_sin
    simpa only [B_R, Φ, hzt_eq, A, C_dist] using h
  let S_g : Set ℂ := {v : ℂ | R / (2 * C_dist) ≤ ‖v - zt‖}
  have hS_g_meas : MeasurableSet S_g :=
    (isClosed_le continuous_const (continuous_id.sub continuous_const).norm).measurableSet
  have hmono := setIntegral_mono_set
    (integrable_exp_neg_mul_norm_sq (lt_min hα hβ) zt).integrableOn
    (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) (Eventually.of_forall hsub_compl)
  have hshift_eq : ∫ v in S_g, Real.exp (-min α β * ‖zt - v‖ ^ 2) ∂volume =
      ∫ v in {v : ℂ | R / (2 * C_dist) ≤ ‖v‖}, Real.exp (-min α β * ‖v‖ ^ 2) ∂volume := by
    rw [← integral_indicator hS_g_meas,
      ← integral_indicator (isClosed_le continuous_const continuous_norm).measurableSet,
      ← (volume.measurePreserving_sub_left zt).integral_comp
        (MeasurableEquiv.subLeft zt).measurableEmbedding
        (fun v : ℂ ↦ {v' : ℂ | R / (2 * C_dist) ≤ ‖v'‖}.indicator
          (fun v' ↦ Real.exp (-min α β * ‖v'‖ ^ 2)) v)]
    congr 1 with v
    dsimp only [S_g]
    by_cases hv : R / (2 * C_dist) ≤ ‖zt - v‖
    · have hv' : R / (2 * C_dist) ≤ ‖v - zt‖ := by rwa [norm_sub_rev]
      simp [hv', norm_sub_rev]
    · have hv' : ¬ R / (2 * C_dist) ≤ ‖v - zt‖ := by rwa [norm_sub_rev]
      simp [hv, hv']
  have hw_pow : ‖w‖ ^ (m - 2) ≤ (3 / 2 : ℝ) ^ (m - 2) * r ^ (m - 2) :=
    (Real.rpow_le_rpow (norm_nonneg w) hw_norm_ub (by linarith)).trans_eq
      (Real.mul_rpow (by norm_num) hr_pos.le)
  have hinv_z₀ : ((intrinsicScale m α (r : ℂ)) ^ 2)⁻¹ = A ^ 2 * r ^ (m - 2) := by
    rw [inv_intrinsicScale_sq_eq_comp, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
      max_eq_right hr1]
  have hpref_le : κ * (m / 2)⁻¹ ^ 2 * ‖w‖ ^ (m - 2) ≤
      C_pref / (intrinsicScale m α (r : ℂ)) ^ 2 := by
    calc κ * (m / 2)⁻¹ ^ 2 * ‖w‖ ^ (m - 2)
        ≤ κ * (m / 2)⁻¹ ^ 2 * ((3 / 2 : ℝ) ^ (m - 2) * r ^ (m - 2)) :=
          mul_le_mul_of_nonneg_left hw_pow (by positivity)
      _ = C_pref * ((intrinsicScale m α (r : ℂ)) ^ 2)⁻¹ := by
          rw [hinv_z₀]; dsimp only [C_pref]; field_simp [hA.ne']
      _ = C_pref / (intrinsicScale m α (r : ℂ)) ^ 2 := by rw [div_eq_mul_inv]
  change |∫ u in B_R, κ * ‖u * w‖ ^ (m - 2) * gaussianDiff α β zt wt (Φ u) ∂volume| ≤ _
  rw [hmodel_eq, abs_mul, abs_of_nonneg (by positivity)]
  calc (κ * (m / 2)⁻¹ ^ 2 * ‖w‖ ^ (m - 2)) * |∫ v in Φ '' B_R, gaussianDiff α β zt wt v ∂volume|
      ≤ (C_pref / (intrinsicScale m α (r : ℂ)) ^ 2) * (ε / (3 * C_pref)) :=
        mul_le_mul hpref_le (hcomp_eq.trans (hmono.trans (hshift_eq.le.trans htail_g)))
          (abs_nonneg _) (div_nonneg hC_pref.le (sq_nonneg _))
    _ = (ε / 3) / (intrinsicScale m α (r : ℂ)) ^ 2 := by field_simp [hC_pref.ne']

public section

/-- **Lemma 5.3 (`\label{lem:near-diag}`, lines 909–951)**: near-diagonal cancellation of the
commutator kernel at infinity: for `2 < m`, `α, β > 0`, `M > 0`, and `ε > 0`, there exists
`R₀ ≥ 1` such that `|C_{α,β}(z, w)| ≤ ε / τ_α(z)^2` whenever `R₀ ≤ ‖z‖` and `w ∈ D_α(z, M)`. -/
theorem tendsto_commutatorKernel_near_diag {m α β : ℝ} (hm : 2 < m) (hα : 0 < α) (hβ : 0 < β) :
    ∀ M > 0, ∀ ε > 0, ∃ R₀ ≥ (1 : ℝ), ∀ z w : ℂ,
      R₀ ≤ ‖z‖ → w ∈ bergmanBall m α z M →
      |commutatorKernel m α β z w| ≤ ε / (intrinsicScale m α z) ^ 2 := by
  have hm0 : 0 < m := by linarith
  intro M hM ε hε
  obtain ⟨C_diff, hC_diff, c_diff, hc_diff, hdiff⟩ := abs_commutatorKernelDiff_le hm hα hβ
  obtain ⟨K_sc, hK_sc, hscale⟩ :=
    inv_intrinsicScale_le_mul_exp hm hα (by positivity : 0 < c_diff / 2)
  let A : ℝ := (m * Real.sqrt α) / 2; have hA : 0 < A := by positivity
  let C_M : ℝ := C_diff * K_sc ^ 2 * Real.exp ((c_diff / 2) * M ^ 2)
  have hC_M : 0 < C_M := by dsimp only [C_M]; positivity
  let κ : ℝ := (m ^ 2 / (4 * Real.pi)) ^ 2 * α * β
  let C_pref : ℝ := κ * (m / 2)⁻¹ ^ 2 * (3 / 2 : ℝ) ^ (m - 2) / A ^ 2
  have hC_pref : 0 < C_pref := by dsimp only [C_pref, κ]; positivity
  let C_dist : ℝ := A * (3 / 2 : ℝ) ^ (m / 2 - 1) * (2 / m) * (1 / 2 : ℝ) ^ (2 / m - 1)
  have hC_dist : 0 < C_dist := by dsimp only [C_dist]; positivity
  let C_inv : ℝ := max 1 ((2 / m) * (1 / 2 : ℝ) ^ (2 / m - 1))
  obtain ⟨R_tail1, _, htail1⟩ := exists_integral_gaussian_bergman_tail_le hm hα
    (by positivity : 0 < c_diff / 2) (ε / (3 * C_M)) (by positivity)
  obtain ⟨R_tail2, htail2⟩ := eventually_atTop.mp
    ((tendsto_setIntegral_exp_neg_mul_norm_sq_gt (lt_min hα hβ)).eventually
      (ge_mem_nhds (by positivity : 0 < ε / (3 * C_pref))))
  let R : ℝ := max (max (2 * M) 1) (max (2 * R_tail1) (2 * C_dist * max R_tail2 1))
  have hR : 0 < R := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hR1 : 1 ≤ R := (le_max_right (2 * M) 1).trans (le_max_left _ _)
  have hRM : 2 * M ≤ R := (le_max_left (2 * M) 1).trans (le_max_left _ _)
  obtain ⟨R_sub, _, R', hR', hsub_bd⟩ := norm_sub_le_of_bergmanDist_lt hm hα hR
  obtain ⟨C_t5, hC_t5, c_t5, hc_t5, ht5⟩ :=
    exists_commutatorKernelDiff_sub_le hm hα hβ hR
  obtain ⟨c₁_ball, c₂_ball, hc₁_b, hc₁₂_b, hvol⟩ := volume_real_bergmanBall_asymp hm hα
  have hc₂_ball : 0 < c₂_ball := lt_of_lt_of_le hc₁_b hc₁₂_b
  let θ_max : ℝ := Real.pi / (2 * m)
  have hθ_pos : 0 < θ_max := by dsimp only [θ_max]; positivity
  have hθ_lt : θ_max < Real.pi / 2 := by
    dsimp only [θ_max]; rw [div_lt_div_iff₀ (by positivity) two_pos]; nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin θ_max :=
    Real.sin_pos_of_mem_Ioo ⟨hθ_pos, by linarith [Real.pi_pos]⟩
  have htend_t5 : Tendsto
      (fun r : ℝ ↦ C_t5 * Real.exp (-c_t5 * r ^ m) * (c₂_ball * R ^ (4 / m))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ ↦ -c_t5 * r ^ m) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith) (tendsto_rpow_atTop hm0)
    have h2 : Tendsto (fun r : ℝ ↦ C_t5 * Real.exp (-c_t5 * r ^ m)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun r : ℝ ↦ C_t5 * Real.exp (-c_t5 * r ^ m)) atTop (𝓝 (C_t5 * 0)) :=
        (tendsto_const_nhds (x := C_t5)).mul (Real.tendsto_exp_atBot.comp h1)
      simpa only [mul_zero] using h0
    simpa only [zero_mul] using h2.mul_const (c₂_ball * R ^ (4 / m))
  obtain ⟨R_exp, hR_exp⟩ := eventually_atTop.mp
    (htend_t5.eventually (ge_mem_nhds (by positivity : 0 < (ε / 3) * A ^ 2)))
  let R_pow : ℝ := max (2 * (R / (2 * C_dist)) * C_inv)
    (R / (2 * C_dist * Real.sin (Real.pi / 4)))
  let R₀ : ℝ := max (max R_sub (max R_exp 1))
    (max ((2 * R') / Real.sin θ_max) (R_pow ^ (2 / m)))
  have hR₀1 : 1 ≤ R₀ :=
    (le_max_right R_exp 1).trans ((le_max_right _ _).trans (le_max_left _ _))
  refine ⟨R₀, hR₀1, fun z_in w_in hz_in hw_in ↦ ?_⟩
  have hz_pos : 0 < ‖z_in‖ := lt_of_lt_of_le zero_lt_one (le_trans hR₀1 hz_in)
  let ω : ℂ := (‖z_in‖ : ℂ) / z_in
  have hω : ‖ω‖ = 1 := by simp [ω, hz_pos.ne']
  let z₀ : ℂ := ω * z_in; let w : ℂ := ω * w_in
  have hz₀_eq : z₀ = (‖z_in‖ : ℂ) := by
    dsimp [z₀, ω]; exact div_mul_cancel₀ _ (norm_pos_iff.mp hz_pos)
  have hz₀_norm : ‖z₀‖ = ‖z_in‖ := by
    rw [hz₀_eq, Complex.norm_real, Real.norm_of_nonneg hz_pos.le]
  have hw_d_M : bergmanDist m α z₀ w < M := by
    rw [bergmanDist_unit_mul hm0 hα hω]
    rwa [mem_bergmanBall_iff] at hw_in
  have hsc_rot : intrinsicScale m α z₀ = intrinsicScale m α z_in := by
    simp [intrinsicScale_def, hz₀_norm]
  rw [← commutatorKernel_unit_mul hω z_in w_in, ← hsc_rot]
  let r : ℝ := ‖z_in‖; have hr1 : 1 ≤ r := le_trans hR₀1 hz_in
  have hz₀_r : z₀ = (r : ℂ) := hz₀_eq
  let B_R : Set ℂ := bergmanBall m α z₀ R
  have hB_R_meas : MeasurableSet B_R := measurableSet_bergmanBall hm hα z₀ R
  have htri_int : |commutatorKernel m α β z₀ w| ≤
      |∫ u in B_R, commutatorKernelDiff m α β z₀ u w ∂volume| +
        |∫ u in B_Rᶜ, commutatorKernelDiff m α β z₀ u w ∂volume| := by
    rw [commutatorKernel_def,
      ← integral_add_compl hB_R_meas (integrable_commutatorKernelDiff hm hα hβ z₀ w)]
    exact abs_add_le _ _
  have hI₂ : |∫ u in B_Rᶜ, commutatorKernelDiff m α β z₀ u w ∂volume| ≤
      (ε / 3) / (intrinsicScale m α z₀) ^ 2 := by
    refine commutatorKernelDiff_outer_integral_le hm hα hR hε hdiff hscale ?_ hC_diff hc_diff
      hK_sc ((le_max_left (2 * R_tail1) _).trans (le_max_right _ _)) hw_d_M.le
    intro R'' hR''_ge z
    have h := htail1 R'' hR''_ge z
    have heq : (fun u ↦ Real.exp (-(c_diff / 2) * bergmanDist m α z u ^ 2) /
          (intrinsicScale m α z * intrinsicScale m α u)) =
        auxGaussianKernel m α (c_diff / 2) z := by
      ext u; exact (auxGaussianKernel_def m α (c_diff / 2) z u).symm
    rwa [heq] at h
  have hB_R_geom : ∀ x ∈ B_R, 0 < x.re ∧ (1 / 2 : ℝ) * r ≤ ‖x‖ ∧ ‖x‖ ≤ (3 / 2 : ℝ) * r ∧
      |x.arg| ≤ θ_max := by
    intro x hx
    have hz₀_sub : R_sub ≤ ‖z₀‖ := by
      rw [hz₀_norm]
      exact (le_max_left R_sub _).trans ((le_max_left _ _).trans hz_in)
    have hd_x : bergmanDist m α z₀ x < R := (mem_bergmanBall_iff m α z₀ x R).mp hx
    have hsub_x := hsub_bd z₀ x hz₀_sub hd_x
    rw [hz₀_norm] at hsub_x
    have hrp_le1 : (1 + r) ^ (1 - m / 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    have hR'_le : R' ≤ (Real.sin θ_max / 2) * r := by
      have h1 : (2 * R') / Real.sin θ_max ≤ r :=
        (le_max_left _ _).trans ((le_max_right _ _).trans hz_in)
      rw [div_le_iff₀ hsin_pos] at h1; linarith
    have hdiff_x : ‖x - z₀‖ ≤ (Real.sin θ_max / 2) * r := by
      rw [norm_sub_rev]; calc ‖z₀ - x‖ ≤ R' * (1 + r) ^ (1 - m / 2) := hsub_x
        _ ≤ R' * 1 := mul_le_mul_of_nonneg_left hrp_le1 hR'.le
        _ ≤ (Real.sin θ_max / 2) * r := by linarith
    have hsin_le1 : Real.sin θ_max ≤ 1 := Real.sin_le_one θ_max
    have hdiff_half : ‖x - z₀‖ ≤ r / 2 := by nlinarith
    have hx_re : (1 / 2 : ℝ) * r ≤ x.re := by
      have h1 : |x.re - r| ≤ ‖x - z₀‖ :=
        (by simp [hz₀_r] : |x.re - r| = |((x - z₀).re)|).trans_le (Complex.abs_re_le_norm _)
      linarith [(abs_le.mp (h1.trans hdiff_half)).1]
    refine ⟨by linarith, hx_re.trans (Complex.re_le_norm x), ?_, ?_⟩
    · calc ‖x‖ ≤ ‖z₀‖ + ‖x - z₀‖ := norm_le_insert' x z₀
        _ ≤ (3 / 2 : ℝ) * r := by rw [hz₀_norm]; linarith
    · have hsin_lt1 : Real.sin θ_max < 1 := by
        have hmem1 : θ_max ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
          ⟨by linarith [hθ_pos, Real.pi_pos], hθ_lt.le⟩
        have hmem2 : Real.pi / 2 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
          ⟨by linarith [Real.pi_pos], le_rfl⟩
        simpa [Real.sin_pi_div_two] using Real.strictMonoOn_sin hmem1 hmem2 hθ_lt
      have hdiff_sin : ‖x - (r : ℂ)‖ ≤ Real.sin θ_max * r := by
        rw [← hz₀_r]; exact hdiff_x.trans (by nlinarith [hsin_pos])
      exact abs_arg_le_of_norm_sub_ofReal_le hz_pos hsin_pos.le hsin_lt1 hθ_pos hθ_lt
        le_rfl hdiff_sin
  have hw_B_R : w ∈ B_R := by rw [mem_bergmanBall_iff]; exact hw_d_M.trans_le (by linarith [hRM])
  obtain ⟨hw_re_pos, _, hw_norm_ub, hw_arg⟩ := hB_R_geom w hw_B_R
  let Φ : ℂ → ℂ := fun u ↦ u ^ ((m / 2 : ℝ) : ℂ)
  let modelDiff : ℂ → ℝ := fun u ↦ κ * ‖u * w‖ ^ (m - 2) * gaussianDiff α β (Φ z₀) (Φ w) (Φ u)
  have ht5_on : ∀ u ∈ B_R,
      |commutatorKernelDiff m α β z₀ u w - modelDiff u| ≤ C_t5 * Real.exp (-c_t5 * r ^ m) := by
    intro u hu
    obtain ⟨hu_re_pos, _, _, hu_arg⟩ := hB_R_geom u hu
    have hz₀_ne : z₀ ≠ 0 := by
      rw [hz₀_r]; exact Complex.ofReal_ne_zero.mpr hz_pos.ne'
    have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu_re_pos
    have hw_ne : w ≠ 0 := fun h0 ↦ by simp [h0] at hw_re_pos
    have harg_zu : |z₀.arg - u.arg| < Real.pi := by
      rw [hz₀_r, Complex.arg_ofReal_of_nonneg hz_pos.le, zero_sub, abs_neg]
      exact lt_of_le_of_lt hu_arg (by linarith [hθ_lt, Real.pi_pos])
    have harg_uw : |u.arg - w.arg| < Real.pi :=
      (abs_sub u.arg w.arg).trans_lt (by linarith [add_le_add hu_arg hw_arg, hθ_lt])
    have hpol_zu : ‖z₀‖ ^ m + ‖u‖ ^ m -
        2 * ((z₀ * starRingEnd ℂ u) ^ ((m / 2 : ℝ) : ℂ)).re = ‖Φ z₀ - Φ u‖ ^ 2 := by
      have h := two_re_cpow_half_sub_rpow_eq_neg_norm_sq hz₀_ne hu_ne harg_zu m
      dsimp only [Φ]; linarith
    have hpol_uw : ‖u‖ ^ m + ‖w‖ ^ m -
        2 * ((u * starRingEnd ℂ w) ^ ((m / 2 : ℝ) : ℂ)).re = ‖Φ u - Φ w‖ ^ 2 := by
      have h := two_re_cpow_half_sub_rpow_eq_neg_norm_sq hu_ne hw_ne harg_uw m
      dsimp only [Φ]; linarith
    have h1 := ht5 z₀ u w hu hw_B_R
    rw [hpol_zu, hpol_uw, hz₀_norm] at h1
    exact h1
  have hvol_B_R : volume.real B_R ≤ c₂_ball * R ^ (4 / m) :=
    ((hvol z₀ R (by rw [hz₀_norm]; exact hr1) hR1).2).trans
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hc₂_ball.le)
  have hB_R_fin : volume B_R ≠ ⊤ := by
    by_contra htop
    have h0 : volume.real B_R = 0 := by simp [Measure.real, htop]
    have hpos := (hvol z₀ R (by rw [hz₀_norm]; exact hr1) hR1).1
    have hmin_pos : 0 < min (‖z₀‖ ^ (2 - m) * R ^ 2) (R ^ (4 / m)) := by rw [hz₀_norm]; positivity
    have hmul_pos : 0 < c₁_ball * min (‖z₀‖ ^ (2 - m) * R ^ 2) (R ^ (4 / m)) :=
      mul_pos hc₁_b hmin_pos
    rw [h0] at hpos; exact absurd hpos (not_le.mpr hmul_pos)
  have hmodel_int : IntegrableOn modelDiff B_R volume := by
    have hsub_int : IntegrableOn (fun u ↦ commutatorKernelDiff m α β z₀ u w - modelDiff u)
        B_R volume := by
      refine (integrableOn_const (hs := hB_R_fin)
        (C := C_t5 * Real.exp (-c_t5 * r ^ m))).mono' ?_ ?_
      · refine (Continuous.comp (continuous_commutatorKernelDiff hm0 hα hβ)
          ((continuous_const : Continuous fun _ : ℂ ↦ (z₀, w)).prodMk
            continuous_id)).aestronglyMeasurable.sub ?_
        have hgd_cont : Continuous (gaussianDiff α β (Φ z₀) (Φ w)) :=
          (Real.continuous_exp.comp
            ((continuous_const.mul ((continuous_const.sub continuous_id).norm.pow 2)).sub
              (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2)))).sub
          (Real.continuous_exp.comp
            ((continuous_const.mul ((continuous_const.sub continuous_id).norm.pow 2)).sub
              (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2))))
        have hpow_cont : Continuous (fun u : ℂ ↦ ‖u * w‖ ^ (m - 2)) :=
          (continuous_id.mul continuous_const).norm.rpow_const (fun _ ↦ Or.inr (by linarith))
        have hcont_m : ContinuousOn modelDiff B_R :=
          (continuousOn_const.mul hpow_cont.continuousOn).mul
            (hgd_cont.comp_continuousOn fun u hu ↦
              (cpow_half_hasFDerivAt_of_re_pos
                (hB_R_geom u hu).1).continuousAt.continuousWithinAt)
        exact ContinuousOn.aestronglyMeasurable hcont_m hB_R_meas
      · rw [ae_restrict_iff' hB_R_meas]
        exact ae_of_all _ fun u hu ↦ by rw [Real.norm_eq_abs]; exact ht5_on u hu
    exact ((integrable_commutatorKernelDiff hm hα hβ z₀ w).integrableOn.sub hsub_int).congr_fun
      (fun u _ ↦ by simp only [Pi.sub_apply]; ring) hB_R_meas
  have hI₁_err : |∫ u in B_R, (commutatorKernelDiff m α β z₀ u w - modelDiff u) ∂volume| ≤
      (ε / 3) / (intrinsicScale m α z₀) ^ 2 := by
    have h1 := norm_setIntegral_le_of_norm_le_const_ae hB_R_fin.lt_top
      (ae_restrict_of_forall_mem hB_R_meas fun u hu ↦
        (Real.norm_eq_abs _).trans_le (ht5_on u hu))
    rw [Real.norm_eq_abs] at h1
    have h_exp_bd := hR_exp r
      ((le_max_left R_exp 1).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hz_in)))
    have hinv_z₀ : A ^ 2 ≤ ((intrinsicScale m α z₀) ^ 2)⁻¹ := by
      rw [inv_intrinsicScale_sq_eq_comp, hz₀_norm, max_eq_right hr1]
      have h1r : (1 : ℝ) ≤ r ^ (m - 2) := Real.one_le_rpow hr1 (by linarith)
      have hA_eq : (m * Real.sqrt α) / 2 = A := rfl
      rw [hA_eq]
      exact le_mul_of_one_le_right (sq_nonneg A) h1r
    have hA2_pos : 0 ≤ A ^ 2 := sq_nonneg A
    have hε_pos : 0 ≤ ε / 3 := div_nonneg hε.le (by norm_num)
    have hct_pos : 0 ≤ C_t5 * Real.exp (-c_t5 * r ^ m) :=
      mul_nonneg hC_t5.le (Real.exp_pos _).le
    calc |∫ u in B_R, (commutatorKernelDiff m α β z₀ u w - modelDiff u) ∂volume|
        ≤ C_t5 * Real.exp (-c_t5 * r ^ m) * volume.real B_R := h1
      _ ≤ C_t5 * Real.exp (-c_t5 * r ^ m) * (c₂_ball * R ^ (4 / m)) :=
          mul_le_mul_of_nonneg_left hvol_B_R hct_pos
      _ ≤ ((ε / 3) * A ^ 2) := h_exp_bd
      _ ≤ (ε / 3) * ((intrinsicScale m α z₀) ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_left hinv_z₀ hε_pos
      _ = (ε / 3) / (intrinsicScale m α z₀) ^ 2 := by ring
  have hR_pow_le : R_pow ≤ r ^ (m / 2) := by
    have h1 : R_pow ^ (2 / m) ≤ r := (le_max_right _ _).trans ((le_max_right _ _).trans hz_in)
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : 0 ≤ m / 2)
    rwa [← Real.rpow_mul (by positivity),
      show (2 / m) * (m / 2) = 1 by field_simp [hm0.ne'], Real.rpow_one] at h2
  have hR_half : R / (2 * C_dist) * C_inv ≤ r ^ (m / 2) / 2 := by
    have h1 : 2 * (R / (2 * C_dist)) * C_inv ≤ r ^ (m / 2) := (le_max_left _ _).trans hR_pow_le
    linarith
  have hR_sin : R / (2 * C_dist) ≤ Real.sin (Real.pi / 4) * r ^ (m / 2) := by
    have h1 : R / (2 * C_dist * Real.sin (Real.pi / 4)) ≤ r ^ (m / 2) :=
      (le_max_right _ _).trans hR_pow_le
    have hsin_pi4 : 0 < Real.sin (Real.pi / 4) :=
      Real.sin_pos_of_mem_Ioo ⟨by positivity, by linarith [Real.pi_pos]⟩
    have hden_pos : 0 < 2 * C_dist := mul_pos two_pos hC_dist
    have hden_sin_pos : 0 < 2 * C_dist * Real.sin (Real.pi / 4) := mul_pos hden_pos hsin_pi4
    rw [div_le_iff₀ hden_sin_pos] at h1
    rw [div_le_iff₀ hden_pos]
    calc R ≤ r ^ (m / 2) * (2 * C_dist * Real.sin (Real.pi / 4)) := h1
      _ = Real.sin (Real.pi / 4) * r ^ (m / 2) * (2 * C_dist) := by ring
  have hR_tail2 : R_tail2 ≤ R / (2 * C_dist) := by
    have h1 : 2 * C_dist * max R_tail2 1 ≤ R :=
      (le_max_right (2 * R_tail1) _).trans (le_max_right _ _)
    have hden_pos : 0 < 2 * C_dist := mul_pos two_pos hC_dist
    have h2 : max R_tail2 1 ≤ R / (2 * C_dist) := (le_div_iff₀' hden_pos).mpr h1
    exact (le_max_left R_tail2 1).trans h2
  have hI₁_main : |∫ u in B_R, modelDiff u ∂volume| ≤ (ε / 3) / (intrinsicScale m α z₀) ^ 2 := by
    have hB_R_geom' : ∀ x ∈ bergmanBall m α (r : ℂ) R,
        0 < x.re ∧ (1 / 2 : ℝ) * r ≤ ‖x‖ ∧ ‖x‖ ≤ (3 / 2 : ℝ) * r ∧ |x.arg| ≤ Real.pi / (2 * m) := by
      intro x hx
      exact hB_R_geom x (by dsimp only [B_R]; rw [hz₀_r]; exact hx)
    have h := abs_setIntegral_modelDiff_le hm hα hβ hR hε hr1 hw_norm_ub
      hB_R_geom' hR_half hR_sin (htail2 _ hR_tail2)
    have hlhs : |∫ u in B_R, modelDiff u ∂volume| =
        |∫ u in bergmanBall m α (r : ℂ) R,
          ((m ^ 2 / (4 * Real.pi)) ^ 2 * α * β) * ‖u * w‖ ^ (m - 2) *
            gaussianDiff α β ((r : ℂ) ^ ((m / 2 : ℝ) : ℂ)) (w ^ ((m / 2 : ℝ) : ℂ))
              (u ^ ((m / 2 : ℝ) : ℂ)) ∂volume| := by
      dsimp only [B_R, modelDiff, Φ, κ]; rw [hz₀_r]
    have hrhs : (ε / 3) / (intrinsicScale m α (r : ℂ)) ^ 2 =
        (ε / 3) / (intrinsicScale m α z₀) ^ 2 := by rw [hz₀_r]
    exact hlhs.trans_le (h.trans_eq hrhs)
  have hI₁ : |∫ u in B_R, commutatorKernelDiff m α β z₀ u w ∂volume| ≤
      (2 * ε / 3) / (intrinsicScale m α z₀) ^ 2 := by
    have hsplit : ∫ u in B_R, commutatorKernelDiff m α β z₀ u w ∂volume =
        (∫ u in B_R, modelDiff u ∂volume) +
          ∫ u in B_R, (commutatorKernelDiff m α β z₀ u w - modelDiff u) ∂volume := by
      rw [← integral_add hmodel_int]
      · congr 1 with u; ring
      · exact (integrable_commutatorKernelDiff hm hα hβ z₀ w).integrableOn.sub hmodel_int
    rw [hsplit]
    calc |(∫ u in B_R, modelDiff u ∂volume) +
            ∫ u in B_R, (commutatorKernelDiff m α β z₀ u w - modelDiff u) ∂volume|
        ≤ |∫ u in B_R, modelDiff u ∂volume| +
            |∫ u in B_R, (commutatorKernelDiff m α β z₀ u w - modelDiff u) ∂volume| :=
          abs_add_le _ _
      _ ≤ (ε / 3) / (intrinsicScale m α z₀) ^ 2 + (ε / 3) / (intrinsicScale m α z₀) ^ 2 :=
          add_le_add hI₁_main hI₁_err
      _ = (2 * ε / 3) / (intrinsicScale m α z₀) ^ 2 := by ring
  calc |commutatorKernel m α β z₀ w|
      ≤ |∫ u in B_R, commutatorKernelDiff m α β z₀ u w ∂volume| +
          |∫ u in B_Rᶜ, commutatorKernelDiff m α β z₀ u w ∂volume| := htri_int
    _ ≤ (2 * ε / 3) / (intrinsicScale m α z₀) ^ 2 + (ε / 3) / (intrinsicScale m α z₀) ^ 2 :=
        add_le_add hI₁ hI₂
    _ = ε / (intrinsicScale m α z₀) ^ 2 := by ring

end

end

end Papers.arxiv_2610_33937
