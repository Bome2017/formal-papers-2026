module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Milanian, Alex Dytso, Martina
   Cardone, "$\alpha$-Mutual Information for the Gaussian Noise Channel", arXiv:2604.10922 (v3),
   https://arxiv.org/abs/2604.10922. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_10922.OptimizerAlphaOne

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Data.Fin.Rev
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Papers.arxiv_2604_10922.ZeroSNRContinuity
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# Shannon-Case ($\alpha = 1$) Optimizer Sharpness Construction (`arXiv:2604.10922v3`)

Explicit symmetric purely atomic weakly compact convex sharpness construction at $\alpha = 1$
showing that $\sup_{P \in S} I_1(P; \mathrm{snr}) < \infty$ alone does not guarantee existence of a
maximizer (while any $k$-th absolute moment finiteness suffices, as proved in
`OptimizerAlphaOne.lean`), explaining why Lemma 6 (`\label{eq:alpha_mul_optimization}`,
`ArXiv_Revision_v2.tex:580-607`) of Milanian, Dytso, and Cardone, *"$\alpha$-Mutual Information for
the Gaussian Noise Channel"* (`arXiv:2604.10922v3`) excludes $\alpha = 1$, proved under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2604_10922.exists_weakly_compact_convex_sup_awgnAlphaMI_one_lt_top_no_maximizer`:
  complementary sharpness construction at $\alpha = 1$ exhibiting a symmetric purely atomic weakly
  compact convex set $S$ with finite supremum of $I_1(\cdot; \mathrm{snr})$ and no maximizer.

## Source correspondence

- Complementary $\alpha = 1$ sharpness result for Lemma 6 `\label{eq:alpha_mul_optimization}`
  (`ArXiv_Revision_v2.tex:580-607`):
  `exists_weakly_compact_convex_sup_awgnAlphaMI_one_lt_top_no_maximizer`.

## Source notes

In `arXiv:2604.10922v3`, Lemma 6 (`\label{eq:alpha_mul_optimization}`,
`ArXiv_Revision_v2.tex:580-607`) is restricted to $\alpha \in (0, 1) \cup (1, \infty)$ (with
uniform moment bounds for $\alpha > 1$). The construction in
`exists_weakly_compact_convex_sup_awgnAlphaMI_one_lt_top_no_maximizer` explains why $\alpha = 1$
is excluded without additional moment control: assuming only
$\sup_{P \in S} I_1(P; \mathrm{snr}) < \infty$ on a nonempty weakly compact convex set $S$ does not
prevent mass from escaping to infinity while keeping $I_1$ bounded.
-/

public section

namespace Papers.arxiv_2604_10922

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators BoundedContinuousFunction ENNReal NNReal Topology

noncomputable section

/-! ### Symmetric Purely Atomic Sharpness Construction at $\alpha = 1$ -/

private lemma neg_mul_log_le_two_sqrt {t : ℝ} (ht : 0 ≤ t) : -t * Real.log t ≤ 2 * Real.sqrt t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos; · simp
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
  have h1 : Real.log (Real.sqrt t)⁻¹ ≤ (Real.sqrt t)⁻¹ :=
    (Real.log_le_sub_one_of_pos (inv_pos.mpr hs)).trans (by linarith)
  rw [show -t * Real.log t = 2 * Real.sqrt t ^ 2 * Real.log (Real.sqrt t)⁻¹ by
    rw [Real.sq_sqrt ht, Real.log_inv, Real.log_sqrt ht]; ring]
  exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by field_simp [hs.ne'])

private def ψ0 (M t : ℝ) : ℝ := if t ≤ 0 then 0 else t * (Real.log (M / t) + 1)
private def ψCap (M t : ℝ) : ℝ := ψ0 M (min t M)

private lemma ψCap_of_nonpos {M t : ℝ} (ht : t ≤ 0) : ψCap M t = 0 := by
  simp [ψCap, ψ0, (min_le_left t M).trans ht]

private lemma ψCap_of_mem_Ioc {M t : ℝ} (ht0 : 0 < t) (htM : t ≤ M) :
    ψCap M t = t * (Real.log (M / t) + 1) := by simp [ψCap, ψ0, min_eq_left htM, not_le.mpr ht0]

private lemma ψCap_of_ge {M t : ℝ} (hM : 0 < M) (htM : M ≤ t) : ψCap M t = M := by
  simp [ψCap, ψ0, min_eq_right htM, not_le.mpr hM, div_self hM.ne']

private lemma ψCap_nonneg {M : ℝ} (hM : 0 < M) (t : ℝ) : 0 ≤ ψCap M t := by
  rcases le_or_gt t 0 with ht | ht; · rw [ψCap_of_nonpos ht]
  rcases le_or_gt t M with htM | htM
  · rw [ψCap_of_mem_Ioc ht htM]
    exact mul_nonneg ht.le (add_nonneg (Real.log_nonneg ((one_le_div ht).mpr htM)) zero_le_one)
  · rw [ψCap_of_ge hM htM.le]; exact hM.le

private lemma continuous_ψCap {M : ℝ} (hM : 0 < M) : Continuous (ψCap M) := by
  suffices h0 : Continuous (ψ0 M) from h0.comp (continuous_id.min continuous_const)
  rw [continuous_iff_continuousAt]; intro t₀
  rcases lt_trichotomy t₀ 0 with hneg | rfl | hpos
  · exact (continuousAt_const (y := (0 : ℝ))).congr
      (Filter.eventuallyEq_of_mem (Iio_mem_nhds hneg) fun t (ht : t < 0) ↦ by simp [ψ0, ht.le])
  · rw [ContinuousAt, show ψ0 M 0 = 0 by simp [ψ0], Metric.tendsto_nhds]; intro ε hε
    let L : ℝ := |Real.log M| + 1; let δ : ℝ := min 1 (min ((ε / 4) ^ 2) (ε / (2 * L + 1)))
    have hδ : 0 < δ := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
    filter_upwards [Metric.ball_mem_nhds 0 hδ] with t ht
    rw [Metric.mem_ball] at ht
    rw [Real.dist_eq, sub_zero] at ht ⊢
    rcases le_or_gt t 0 with ht0 | ht0; · simp [ψ0, ht0, hε]
    simp only [ψ0, not_le.mpr ht0, ↓reduceIte, Real.log_div hM.ne' ht0.ne']
    have ht_lt : t < δ := by rwa [abs_of_pos ht0] at ht
    have ht1 : t ≤ 1 := ht_lt.le.trans (min_le_left _ _)
    have hsq : Real.sqrt t < ε / 4 :=
      (Real.sqrt_lt_sqrt ht0.le (ht_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))))
        |>.trans_eq (Real.sqrt_sq (by positivity))
    have hnt : 0 ≤ -t * Real.log t := by nlinarith [Real.log_nonpos ht0.le ht1]
    have habs : |t * (Real.log M - Real.log t + 1)| ≤ t * L + (-t * Real.log t) :=
      (show t * (Real.log M - Real.log t + 1) = t * (Real.log M + 1) + (-t * Real.log t) by ring) ▸
        (abs_add_le _ _).trans (by
          rw [abs_mul, abs_of_pos ht0, abs_of_nonneg hnt]
          exact add_le_add_left (mul_le_mul_of_nonneg_left
            ((abs_add_le (Real.log M) 1).trans_eq (by rw [abs_one])) ht0.le) _)
    have hmulL : t * L < ε / 2 := by
      have h1 : t * (2 * L + 1) < ε := (lt_div_iff₀ (by dsimp [L]; positivity)).mp
        (ht_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
      nlinarith [abs_nonneg (Real.log M)]
    linarith [neg_mul_log_le_two_sqrt ht0.le]
  · exact (continuousAt_id.mul (((continuousAt_const (y := M).div continuousAt_id hpos.ne').log
      (div_pos hM hpos).ne').add (continuousAt_const (y := (1 : ℝ))))).congr
      (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hpos) fun t (ht : 0 < t) ↦ by
        simp [ψ0, not_le.mpr ht])

private lemma monotone_ψCap {M : ℝ} (hM : 0 < M) : Monotone (ψCap M) := fun s t hst ↦ by
  rcases le_or_gt (min s M) 0 with hs0 | hs0
  · rw [ψCap_of_nonpos (by by_contra h; exact not_lt.mpr hs0 (lt_min (not_le.mp h) hM))]
    exact ψCap_nonneg hM t
  · let u := min s M; let v := min t M
    have huv : u ≤ v := min_le_min_right M hst; have hv_pos : 0 < v := hs0.trans_le huv
    change ψ0 M u ≤ ψ0 M v; dsimp [ψ0]
    rw [ite_eq_right (not_le.mpr hs0), ite_eq_right (not_le.mpr hv_pos)]
    have hlog_eq : Real.log (M / u) = Real.log (M / v) + Real.log (v / u) := by
      rw [← Real.log_mul (div_pos hM hv_pos).ne' (div_pos hv_pos hs0).ne',
        div_mul_div_cancel₀ hv_pos.ne']
    have hvu : u * Real.log (v / u) ≤ v - u := by
      have h1 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hv_pos hs0)) hs0.le
      rwa [mul_sub, mul_div_cancel₀ _ hs0.ne', mul_one] at h1
    have hlog_nn : 0 ≤ Real.log (M / v) :=
      Real.log_nonneg ((one_le_div hv_pos).mpr (min_le_right _ _))
    rw [hlog_eq]; nlinarith [mul_le_mul_of_nonneg_right huv hlog_nn]

private lemma ψCap_add_le {M a b : ℝ} (hM : 0 < M) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ψCap M (a + b) ≤ ψCap M a + ψCap M b := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos; · rw [zero_add, ψCap_of_nonpos le_rfl, zero_add]
  rcases eq_or_lt_of_le hb with rfl | hb_pos; · rw [add_zero, ψCap_of_nonpos le_rfl, add_zero]
  rcases le_or_gt (a + b) M with habM | habM
  · rw [ψCap_of_mem_Ioc (add_pos ha_pos hb_pos) habM, ψCap_of_mem_Ioc ha_pos (by linarith),
      ψCap_of_mem_Ioc hb_pos (by linarith)]
    nlinarith [Real.log_le_log (div_pos hM (add_pos ha_pos hb_pos))
        (div_le_div_of_nonneg_left hM.le ha_pos (by linarith)),
      Real.log_le_log (div_pos hM (add_pos ha_pos hb_pos))
        (div_le_div_of_nonneg_left hM.le hb_pos (by linarith))]
  · rw [ψCap_of_ge hM habM.le]
    rcases le_or_gt M a with haM | haM; · rw [ψCap_of_ge hM haM]; linarith [ψCap_nonneg hM b]
    rcases le_or_gt M b with hbM | hbM; · rw [ψCap_of_ge hM hbM]; linarith [ψCap_nonneg hM a]
    rw [ψCap_of_mem_Ioc ha_pos haM.le, ψCap_of_mem_Ioc hb_pos hbM.le]
    nlinarith [Real.log_nonneg ((one_le_div ha_pos).mpr haM.le),
      Real.log_nonneg ((one_le_div hb_pos).mpr hbM.le)]

private lemma ψCap_finset_sum_le {ι : Type*} {M : ℝ} (hM : 0 < M) (s : Finset ι) (u : ι → ℝ)
    (hu : ∀ i ∈ s, 0 ≤ u i) : ψCap M (∑ i ∈ s, u i) ≤ ∑ i ∈ s, ψCap M (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ψCap_of_nonpos le_rfl]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (ψCap_add_le hM (hu a (Finset.mem_insert_self a s))
      (Finset.sum_nonneg fun i hi ↦ hu i (Finset.mem_insert_of_mem hi))).trans
      (add_le_add_right (ih fun i hi ↦ hu i (Finset.mem_insert_of_mem hi)) _)

private lemma awgnAlphaMI_one_ψCap_props {snr : ℝ} (hsnr : 0 < snr) :
    let M : ℝ := (Real.sqrt (2 * Real.pi * snr⁻¹))⁻¹
    let v : ℝ≥0 := Real.toNNReal snr⁻¹
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ C₀ ≤ 4 ∧
      (∀ μ : Measure ℝ, [IsProbabilityMeasure μ] →
        awgnAlphaMI 1 μ snr + ENNReal.ofReal C₀ =
          ∫⁻ y, ENNReal.ofReal (ψCap M (awgnOutputPDF μ snr y)) ∂volume) ∧
      (∀ (q x : ℝ), 0 < q → q ≤ 1 →
        (∫⁻ y, ENNReal.ofReal (ψCap M (q * gaussianPDFReal x v y)) ∂volume) =
          ENNReal.ofReal (q * (-Real.log q + C₀))) := by
  intro M v; have hτ : 0 < snr⁻¹ := inv_pos.mpr hsnr
  have hv : v ≠ 0 := (Real.toNNReal_pos.mpr hτ).ne'; have hM : 0 < M := by dsimp [M]; positivity
  let φ₀ : ℝ → ℝ := gaussianPDFReal 0 v
  have hφ₀_int := integrable_gaussianPDFReal 0 v
  have hφ₀_z2 := integrable_gaussianPDFReal_mul_sq hτ
  have hterm_int : Integrable (fun z ↦ φ₀ z * ((snr / 2) * z ^ 2 + 1)) volume :=
    (show (fun z ↦ φ₀ z * ((snr / 2) * z ^ 2 + 1)) = fun z ↦ (snr / 2) * (φ₀ z * z ^ 2) + φ₀ z by
      ext z; ring) ▸ ((hφ₀_z2.const_mul _).add hφ₀_int)
  let C₀ : ℝ := ∫ z, φ₀ z * ((snr / 2) * z ^ 2 + 1)
  have hC₀_ge : 1 ≤ C₀ := (integral_gaussianPDFReal_eq_one 0 hv).symm.trans_le
    (integral_mono hφ₀_int hterm_int fun z ↦ le_mul_of_one_le_right (gaussianPDFReal_nonneg _ _ _)
      (by linarith [mul_nonneg (by positivity : 0 ≤ snr / 2) (sq_nonneg z)]))
  have hC₀_le : C₀ ≤ 4 := by
    have h2τ : 0 < 2 * snr⁻¹ := by positivity
    let v2 : ℝ≥0 := Real.toNNReal (2 * snr⁻¹); have hv2 : v2 ≠ 0 := (Real.toNNReal_pos.mpr h2τ).ne'
    have hbound : ∀ z : ℝ, φ₀ z * ((snr / 2) * z ^ 2 + 1) ≤
        2 * Real.sqrt 2 * gaussianPDFReal 0 v2 z + φ₀ z := fun z ↦ by
      suffices h1 : φ₀ z * ((snr / 2) * z ^ 2) ≤ 2 * Real.sqrt 2 * gaussianPDFReal 0 v2 z by
        linarith
      dsimp [φ₀]; rw [gaussianPDFReal_toNNReal_of_pos hτ 0 z,
        gaussianPDFReal_toNNReal_of_pos h2τ 0 z, sub_zero]
      let t : ℝ := (snr / 4) * z ^ 2
      have htle : (snr / 2) * z ^ 2 ≤ 2 * Real.exp t := by
        dsimp [t]; linarith [Real.add_one_le_exp ((snr / 4) * z ^ 2)]
      have hpre : Real.sqrt 2 * (Real.sqrt (2 * Real.pi * (2 * snr⁻¹)))⁻¹ = M := by
        dsimp [M]; rw [show 2 * Real.pi * (2 * snr⁻¹) = 2 * (2 * Real.pi * snr⁻¹) by ring,
          Real.sqrt_mul zero_le_two, mul_inv, ← mul_assoc,
          mul_inv_cancel₀ (Real.sqrt_pos.mpr zero_lt_two).ne', one_mul]
      rw [show -z ^ 2 / (2 * snr⁻¹) = -(2 * t) by dsimp [t]; field_simp [hsnr.ne']; ring,
        show -z ^ 2 / (2 * (2 * snr⁻¹)) = -t by dsimp [t]; field_simp [hsnr.ne']; ring]
      calc M * Real.exp (-(2 * t)) * ((snr / 2) * z ^ 2)
          ≤ M * Real.exp (-(2 * t)) * (2 * Real.exp t) :=
            mul_le_mul_of_nonneg_left htle (mul_nonneg hM.le (Real.exp_pos _).le)
        _ = 2 * M * Real.exp (-t) := by
            rw [show M * Real.exp (-(2 * t)) * (2 * Real.exp t) =
              2 * M * (Real.exp (-(2 * t)) * Real.exp t) by ring, ← Real.exp_add]; congr 2; ring
        _ = 2 * Real.sqrt 2 * ((Real.sqrt (2 * Real.pi * (2 * snr⁻¹)))⁻¹ * Real.exp (-t)) := by
            rw [← hpre]; ring
    have hint_ub : C₀ ≤ 2 * Real.sqrt 2 * (∫ z, gaussianPDFReal 0 v2 z) + ∫ z, φ₀ z :=
      (integral_mono hterm_int (((integrable_gaussianPDFReal 0 v2).const_mul _).add hφ₀_int)
        hbound).trans_eq
        (by change ∫ z, (2 * Real.sqrt 2 * gaussianPDFReal 0 v2 z + φ₀ z) = _
            rw [integral_add ((integrable_gaussianPDFReal 0 v2).const_mul _) hφ₀_int,
              integral_const_mul])
    rw [integral_gaussianPDFReal_eq_one 0 hv2, integral_gaussianPDFReal_eq_one 0 hv, mul_one]
      at hint_ub
    have hsqrt2 : Real.sqrt 2 ≤ 3 / 2 :=
      (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)) ▸ Real.sqrt_le_sqrt (by norm_num)
    linarith
  have hshift_C₀ : ∀ x : ℝ, Integrable (fun y ↦ gaussianPDFReal x v y *
        ((snr / 2) * (y - x) ^ 2 + 1)) volume ∧
      (∫ y, gaussianPDFReal x v y * ((snr / 2) * (y - x) ^ 2 + 1)) = C₀ := fun x ↦ by
    have hsh : ∀ z, gaussianPDFReal x v (z + x) * ((snr / 2) * ((z + x) - x) ^ 2 + 1) =
        φ₀ z * ((snr / 2) * z ^ 2 + 1) := fun z ↦ by
      dsimp [φ₀]; rw [gaussianPDFReal_toNNReal_of_pos hτ x (z + x),
        gaussianPDFReal_toNNReal_of_pos hτ 0 z, add_sub_cancel_right, sub_zero]
    have hc : Integrable (fun z ↦ gaussianPDFReal x v (z + x) *
        ((snr / 2) * ((z + x) - x) ^ 2 + 1)) volume := (funext hsh) ▸ hterm_int
    refine ⟨by simpa using hc.comp_add_right (-x), ?_⟩
    rw [← integral_add_right_eq_self
      (fun y ↦ gaussianPDFReal x v y * ((snr / 2) * (y - x) ^ 2 + 1)) x]
    exact integral_congr_ae (ae_of_all _ hsh)
  refine ⟨C₀, hC₀_ge, hC₀_le, ?_, ?_⟩
  · intro μ hμ
    have hφ_int_μ : ∀ y, Integrable (fun x ↦ gaussianPDFReal x v y) μ := fun y ↦
      (integrable_const _).mono' ((continuous_gaussianPDFReal_uncurry hτ).comp
        (continuous_id.prodMk continuous_const)).aestronglyMeasurable (ae_of_all _ fun x ↦ by
          rw [Real.norm_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
          exact gaussianPDFReal_le_cap hτ x y)
    have hpdf_le : ∀ y, awgnOutputPDF μ snr y ≤ M := fun y ↦ by
      rw [awgnOutputPDF_def, gaussianSmoothedPDF_def]
      exact (integral_mono (hφ_int_μ y) (integrable_const M)
        fun x ↦ gaussianPDFReal_le_cap hτ x y).trans_eq (by simp)
    have hmi : awgnAlphaMI 1 μ snr = ∫⁻ x, klDiv (awgnKernel snr x) ((awgnKernel snr) ∘ₘ μ) ∂μ := by
      rw [awgnAlphaMI_def, ENNReal.ofReal_one, sibsonMutualInfo_one_eq_klDiv,
        ← Measure.compProd_const, TauCeti.klDiv_compProd_right]; rfl
    have hkl_x : ∀ x : ℝ, klDiv (awgnKernel snr x) ((awgnKernel snr) ∘ₘ μ) =
        ∫⁻ y, ENNReal.ofReal (awgnOutputPDF μ snr y *
          klFun (gaussianPDFReal x v y / awgnOutputPDF μ snr y)) ∂volume := fun x ↦ by
      have hker : awgnKernel snr x =
          volume.withDensity (fun y ↦ ENNReal.ofReal (gaussianPDFReal x v y)) := by
        rw [awgnKernel_of_pos hsnr, gaussianReal_of_var_ne_zero x hv, gaussianPDF_def]
      let _ : IsFiniteMeasure (volume.withDensity fun y ↦ ENNReal.ofReal (gaussianPDFReal x v y)) :=
        hker ▸ inferInstance
      let _ : IsFiniteMeasure (volume.withDensity fun y ↦ ENNReal.ofReal (awgnOutputPDF μ snr y)) :=
        (awgnKernel_comp_eq_withDensity μ hsnr) ▸ inferInstance
      rw [hker, awgnKernel_comp_eq_withDensity μ hsnr]
      exact klDiv_withDensity_of_pos_pdf
        ((continuous_gaussianPDFReal_uncurry hτ).comp (continuous_const.prodMk continuous_id))
        (fun _ ↦ gaussianPDFReal_nonneg _ _ _) (continuous_awgnOutputPDF_of_pos μ hsnr)
        (awgnOutputPDF_pos_of_pos μ hsnr)
    have hpt_alg : ∀ x y : ℝ,
        awgnOutputPDF μ snr y * klFun (gaussianPDFReal x v y / awgnOutputPDF μ snr y) +
          gaussianPDFReal x v y * ((snr / 2) * (y - x) ^ 2 + 1) =
        gaussianPDFReal x v y * Real.log (M / awgnOutputPDF μ snr y) + awgnOutputPDF μ snr y :=
      fun x y ↦ by
        let fy := awgnOutputPDF μ snr y; have hfy : 0 < fy := awgnOutputPDF_pos_of_pos μ hsnr y
        have hφ_pos : 0 < gaussianPDFReal x v y := by
          rw [gaussianPDFReal_toNNReal_of_pos hτ x y]; positivity
        have hlogφ : Real.log (gaussianPDFReal x v y / fy) =
            Real.log (M / fy) - (snr / 2) * (y - x) ^ 2 := by
          rw [Real.log_div hφ_pos.ne' hfy.ne', Real.log_div hM.ne' hfy.ne',
            gaussianPDFReal_toNNReal_of_pos hτ x y, Real.log_mul hM.ne' (Real.exp_pos _).ne',
            Real.log_exp]; field_simp [hsnr.ne']; ring
        rw [klFun_apply]
        have hmul : fy * (gaussianPDFReal x v y / fy) = gaussianPDFReal x v y :=
          mul_div_cancel₀ _ hfy.ne'
        calc fy * (gaussianPDFReal x v y / fy * Real.log (gaussianPDFReal x v y / fy) + 1 -
              gaussianPDFReal x v y / fy) + gaussianPDFReal x v y * ((snr / 2) * (y - x) ^ 2 + 1)
            = (fy * (gaussianPDFReal x v y / fy)) * Real.log (gaussianPDFReal x v y / fy) + fy -
                fy * (gaussianPDFReal x v y / fy) +
                gaussianPDFReal x v y * ((snr / 2) * (y - x) ^ 2 + 1) := by ring
          _ = gaussianPDFReal x v y * Real.log (M / fy) + fy := by rw [hmul, hlogφ]; ring
    have hmeas_xy : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal (gaussianPDFReal p.1 v p.2 *
        Real.log (M / awgnOutputPDF μ snr p.2) + awgnOutputPDF μ snr p.2) := by
      have hcont_f : Continuous fun p : ℝ × ℝ ↦ awgnOutputPDF μ snr p.2 :=
        (continuous_awgnOutputPDF_of_pos μ hsnr).comp continuous_snd
      exact ENNReal.measurable_ofReal.comp (((continuous_gaussianPDFReal_uncurry hτ).mul
        ((continuous_const.div hcont_f fun p ↦ (awgnOutputPDF_pos_of_pos μ hsnr p.2).ne').log
          fun p ↦ (div_pos hM (awgnOutputPDF_pos_of_pos μ hsnr p.2)).ne')).add hcont_f).measurable
    rw [hmi, show ENNReal.ofReal C₀ = ∫⁻ _, ENNReal.ofReal C₀ ∂μ by simp,
      ← lintegral_add_right _ measurable_const]
    have hstep1 : (∫⁻ x, (klDiv (awgnKernel snr x) ((awgnKernel snr) ∘ₘ μ) +
          ENNReal.ofReal C₀) ∂μ) =
        ∫⁻ x, (∫⁻ y, ENNReal.ofReal (gaussianPDFReal x v y *
          Real.log (M / awgnOutputPDF μ snr y) + awgnOutputPDF μ snr y) ∂volume) ∂μ := by
      refine lintegral_congr fun x ↦ ?_
      have hm2 : Measurable fun y ↦
          ENNReal.ofReal (gaussianPDFReal x v y * ((snr / 2) * (y - x) ^ 2 + 1)) :=
        ENNReal.measurable_ofReal.comp ((((continuous_gaussianPDFReal_uncurry hτ).comp
          (continuous_const.prodMk continuous_id)).mul (by fun_prop))).measurable
      rw [hkl_x x, ← (hshift_C₀ x).2, ofReal_integral_eq_lintegral_ofReal (hshift_C₀ x).1
        (ae_of_all _ fun y ↦ mul_nonneg (gaussianPDFReal_nonneg _ _ _) (by positivity)),
        ← lintegral_add_right _ hm2]
      refine lintegral_congr fun y ↦ ?_
      rw [← ENNReal.ofReal_add (mul_nonneg (awgnOutputPDF_pos_of_pos μ hsnr y).le (klFun_nonneg
        (div_nonneg (gaussianPDFReal_nonneg _ _ _) (awgnOutputPDF_pos_of_pos μ hsnr y).le)))
        (mul_nonneg (gaussianPDFReal_nonneg _ _ _) (by positivity)), hpt_alg x y]
    rw [hstep1, lintegral_lintegral_swap hmeas_xy.aemeasurable]
    refine lintegral_congr fun y ↦ ?_
    have hfy_pos : 0 < awgnOutputPDF μ snr y := awgnOutputPDF_pos_of_pos μ hsnr y
    have hlog_nn : 0 ≤ Real.log (M / awgnOutputPDF μ snr y) :=
      Real.log_nonneg ((one_le_div hfy_pos).mpr (hpdf_le y))
    have hint_y : Integrable (fun x ↦ gaussianPDFReal x v y *
        Real.log (M / awgnOutputPDF μ snr y) + awgnOutputPDF μ snr y) μ :=
      ((hφ_int_μ y).mul_const _).add (integrable_const _)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_y
      (ae_of_all _ fun _ ↦ add_nonneg (mul_nonneg (gaussianPDFReal_nonneg _ _ _) hlog_nn)
        hfy_pos.le),
      integral_add ((hφ_int_μ y).mul_const _) (integrable_const _), integral_mul_const,
      integral_const, probReal_univ, one_smul, ← gaussianSmoothedPDF_def, ← awgnOutputPDF_def,
      ψCap_of_mem_Ioc hfy_pos (hpdf_le y)]
    congr 1; ring
  · intro q x hq0 hq1
    have hfx_pos : ∀ y, 0 < gaussianPDFReal x v y := fun y ↦ by
      rw [gaussianPDFReal_toNNReal_of_pos hτ x y]; positivity
    have hfx_eq : ∀ y, ψCap M (q * gaussianPDFReal x v y) =
        q * (-Real.log q) * gaussianPDFReal x v y +
          q * (gaussianPDFReal x v y * ((snr / 2) * (y - x) ^ 2 + 1)) := fun y ↦ by
      have hqφ_pos : 0 < q * gaussianPDFReal x v y := mul_pos hq0 (hfx_pos y)
      rw [ψCap_of_mem_Ioc hqφ_pos
        ((mul_le_of_le_one_left (hfx_pos y).le hq1).trans (gaussianPDFReal_le_cap hτ x y))]
      have hlog : Real.log (M / (q * gaussianPDFReal x v y)) =
          -Real.log q + (snr / 2) * (y - x) ^ 2 := by
        rw [Real.log_div hM.ne' hqφ_pos.ne', Real.log_mul hq0.ne' (hfx_pos y).ne',
          gaussianPDFReal_toNNReal_of_pos hτ x y, Real.log_mul hM.ne' (Real.exp_pos _).ne',
          Real.log_exp]; field_simp [hsnr.ne']; ring
      rw [hlog]; ring
    have hint : Integrable (fun y ↦ ψCap M (q * gaussianPDFReal x v y)) volume :=
      (funext hfx_eq) ▸ (((integrable_gaussianPDFReal x v).const_mul _).add
        ((hshift_C₀ x).1.const_mul _))
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ ψCap_nonneg hM _)]
    congr 1; rw [integral_congr_ae (ae_of_all _ hfx_eq),
      integral_add ((integrable_gaussianPDFReal x v).const_mul _) ((hshift_C₀ x).1.const_mul _),
      integral_const_mul, integral_const_mul, integral_gaussianPDFReal_eq_one x hv, (hshift_C₀ x).2]
    ring

private def pSeq (n : ℕ) : ℝ := Real.exp (-(8 : ℝ) ^ (n + 3))
private def cSeq (n : ℕ) : ℝ := 10 - (2 : ℝ)⁻¹ ^ (n + 1)
private def KSeq (n : ℕ) : ℕ := Nat.floor (Real.exp (cSeq n / pSeq n) / 2)
private def RSeq (n : ℕ) : ℝ := 4 * ((n : ℝ) + 2)
private def atomPos (n : ℕ) (j : Fin (2 * KSeq n)) : ℝ :=
  (2 * (j : ℝ) + 1 - 2 * (KSeq n : ℝ)) * RSeq n

private lemma pSeq_pos (n : ℕ) : 0 < pSeq n := Real.exp_pos _
private lemma RSeq_pos (n : ℕ) : 0 < RSeq n := by dsimp [RSeq]; positivity

private lemma sqrt_pSeq_le (n : ℕ) : Real.sqrt (pSeq n) ≤ (2 : ℝ)⁻¹ ^ (2 * n + 10) := by
  have hnat : 2 * n + 10 ≤ 4 * 8 ^ (n + 2) := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      have hpow : 8 ^ (n + 1 + 2) = 8 * 8 ^ (n + 2) := by ring
      have hge1 : 1 ≤ 8 ^ (n + 2) := Nat.one_le_pow _ _ (by norm_num)
      omega
  let m : ℕ := 4 * 8 ^ (n + 2)
  have he2 : (2 : ℝ) ^ m ≤ Real.exp m :=
    (pow_le_pow_left₀ zero_le_two (by linarith [Real.add_one_le_exp (1 : ℝ)]) m).trans_eq
      (by rw [← Real.exp_nat_mul, mul_one])
  have hp_eq : pSeq n = Real.exp (-(m : ℝ)) ^ 2 := by
    dsimp [pSeq, m]; rw [sq, ← Real.exp_add]; congr 1; push_cast; ring
  rw [hp_eq, Real.sqrt_sq (Real.exp_pos _).le]
  exact ((Real.exp_neg (m : ℝ) ▸ (inv_pow (2 : ℝ) m).symm ▸ inv_anti₀ (by positivity) he2)).trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hnat)

private lemma pSeq_le_sqrt (n : ℕ) : pSeq n ≤ Real.sqrt (pSeq n) := by
  have h1 := (sqrt_pSeq_le n).trans (pow_le_one₀ (by norm_num) (by norm_num))
  nlinarith [Real.mul_self_sqrt (pSeq_pos n).le, Real.sqrt_nonneg (pSeq n)]

private lemma summable_half_pow : Summable fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n :=
  summable_geometric_two.congr fun _ ↦ by norm_num

private lemma tsum_half_pow : (∑' n : ℕ, (2 : ℝ)⁻¹ ^ n) = 2 := by
  rw [show (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n) = fun n ↦ (1 / 2 : ℝ) ^ n by norm_num, tsum_geometric_two]

private lemma summable_pSeq : Summable pSeq :=
  summable_half_pow.of_nonneg_of_le (fun n ↦ (pSeq_pos n).le) fun n ↦
    (pSeq_le_sqrt n).trans ((sqrt_pSeq_le n).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : n ≤ 2 * n + 10)))

private lemma tsum_pSeq_le_half : (∑' n, pSeq n) ≤ 1 / 2 := by
  have hle : ∀ n, pSeq n ≤ (2 : ℝ)⁻¹ ^ (n + 2) := fun n ↦ (pSeq_le_sqrt n).trans
    ((sqrt_pSeq_le n).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)))
  calc (∑' n, pSeq n) ≤ ∑' n, (2 : ℝ)⁻¹ ^ (n + 2) :=
        summable_pSeq.tsum_le_tsum hle (summable_half_pow.comp_injective (add_left_injective 2))
    _ = (2 : ℝ)⁻¹ ^ 2 * ∑' n, (2 : ℝ)⁻¹ ^ n := by rw [← tsum_mul_left]; congr 1 with n; ring
    _ = 1 / 2 := by rw [tsum_half_pow]; norm_num

private lemma KSeq_props (n : ℕ) :
    1 ≤ KSeq n ∧ cSeq n - Real.log 2 * pSeq n ≤ pSeq n * Real.log (2 * (KSeq n : ℝ)) ∧
      pSeq n * Real.log (2 * (KSeq n : ℝ)) ≤ cSeq n := by
  have hc_ge : 9 ≤ cSeq n := by
    dsimp [cSeq]; linarith [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num) (n := n + 1)]
  have hp_le1 : pSeq n ≤ 1 :=
    (pSeq_le_sqrt n).trans ((sqrt_pSeq_le n).trans (pow_le_one₀ (by norm_num) (by norm_num)))
  have hdiv_ge : 9 ≤ cSeq n / pSeq n := (le_div_iff₀ (pSeq_pos n)).mpr (by nlinarith)
  have hexp_ge : 5 ≤ Real.exp (cSeq n / pSeq n) / 2 := by
    linarith [Real.add_one_le_exp (cSeq n / pSeq n)]
  have hK1 : 1 ≤ KSeq n := le_trans (by norm_num : 1 ≤ 5) (Nat.le_floor (by norm_cast))
  have hK_pos : 0 < 2 * (KSeq n : ℝ) := by exact_mod_cast Nat.mul_pos zero_lt_two hK1
  have hfl : 2 * (KSeq n : ℝ) ≤ Real.exp (cSeq n / pSeq n) := by
    have hfl' := Nat.floor_le (by positivity : 0 ≤ Real.exp (cSeq n / pSeq n) / 2)
    change (KSeq n : ℝ) ≤ Real.exp (cSeq n / pSeq n) / 2 at hfl'; linarith
  have hub : pSeq n * Real.log (2 * (KSeq n : ℝ)) ≤ cSeq n := by
    have hl := Real.log_le_log hK_pos hfl; rw [Real.log_exp] at hl
    have hm := mul_le_mul_of_nonneg_left hl (pSeq_pos n).le
    rwa [mul_div_cancel₀ _ (pSeq_pos n).ne'] at hm
  have hlt : Real.exp (cSeq n / pSeq n) ≤ 2 * (2 * (KSeq n : ℝ)) := by
    have h1 : Real.exp (cSeq n / pSeq n) / 2 < (KSeq n : ℝ) + 1 := by
      simpa [KSeq] using Nat.lt_floor_add_one (Real.exp (cSeq n / pSeq n) / 2)
    have h2 : (1 : ℝ) ≤ (KSeq n : ℝ) := by exact_mod_cast hK1
    linarith
  have hlb : cSeq n - Real.log 2 * pSeq n ≤ pSeq n * Real.log (2 * (KSeq n : ℝ)) := by
    have hl := Real.log_le_log (Real.exp_pos _) hlt
    rw [Real.log_exp, Real.log_mul two_ne_zero hK_pos.ne'] at hl
    have hm := mul_le_mul_of_nonneg_left hl (pSeq_pos n).le
    rw [mul_div_cancel₀ _ (pSeq_pos n).ne', mul_add] at hm; linarith
  exact ⟨hK1, hlb, hub⟩

private lemma atomPos_revPerm (n : ℕ) (j : Fin (2 * KSeq n)) :
    atomPos n (Fin.revPerm j) = -atomPos n j := by
  have hv : ((Fin.revPerm j : Fin (2 * KSeq n)) : ℕ) = 2 * KSeq n - (j.1 + 1) := Fin.val_rev j
  dsimp [atomPos]; rw [hv, Nat.cast_sub j.isLt, Nat.cast_mul, Nat.cast_ofNat]; push_cast; ring

private lemma RSeq_le_abs_atomPos (n : ℕ) (j : Fin (2 * KSeq n)) : RSeq n ≤ |atomPos n j| := by
  have hd : (1 : ℝ) ≤ |2 * (j : ℝ) + 1 - 2 * (KSeq n : ℝ)| := by
    exact_mod_cast Int.one_le_abs (by omega : 2 * (j.1 : ℤ) + 1 - 2 * (KSeq n : ℤ) ≠ 0)
  rw [atomPos, abs_mul, abs_of_pos (RSeq_pos n)]; exact le_mul_of_one_le_left (RSeq_pos n).le hd

private lemma abs_atomPos_le (n : ℕ) (j : Fin (2 * KSeq n)) :
    |atomPos n j| ≤ 2 * (KSeq n : ℝ) * RSeq n := by
  have hj1 : (j : ℝ) + 1 ≤ 2 * (KSeq n : ℝ) := by exact_mod_cast j.isLt
  have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
  rw [atomPos, abs_mul, abs_of_pos (RSeq_pos n)]
  exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) (RSeq_pos n).le

private lemma two_mul_RSeq_le_dist (n : ℕ) {j₁ j₂ : Fin (2 * KSeq n)} (hne : j₁ ≠ j₂) :
    2 * RSeq n ≤ |atomPos n j₁ - atomPos n j₂| := by
  have hne' : j₁.1 ≠ j₂.1 := Fin.val_ne_of_ne hne
  have hgap : (1 : ℝ) ≤ |(j₁ : ℝ) - (j₂ : ℝ)| := by
    exact_mod_cast Int.one_le_abs (by omega : (j₁.1 : ℤ) - (j₂.1 : ℤ) ≠ 0)
  rw [show atomPos n j₁ - atomPos n j₂ = 2 * ((j₁ : ℝ) - (j₂ : ℝ)) * RSeq n by
    dsimp [atomPos]; ring, abs_mul, abs_mul, abs_of_nonneg zero_le_two, abs_of_pos (RSeq_pos n)]
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right zero_le_two hgap) (RSeq_pos n).le

private def QMeas (n : ℕ) : Measure ℝ :=
  ((2 * KSeq n : ℕ) : ℝ≥0∞)⁻¹ • ∑ j : Fin (2 * KSeq n), Measure.dirac (atomPos n j)

private lemma QMeas_apply (n : ℕ) {s : Set ℝ} (hs : MeasurableSet s) :
    QMeas n s = ((2 * KSeq n : ℕ) : ℝ≥0∞)⁻¹ *
      ∑ j : Fin (2 * KSeq n), Measure.dirac (atomPos n j) s := by
  rw [QMeas, smul_apply, ← Measure.sum_fintype, Measure.sum_apply _ hs, tsum_fintype, smul_eq_mul]

private instance instIsProbabilityMeasureQMeas (n : ℕ) : IsProbabilityMeasure (QMeas n) := by
  refine ⟨?_⟩; rw [QMeas_apply n MeasurableSet.univ]
  simp only [Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ]
  change ((2 * KSeq n : ℕ) : ℝ≥0∞)⁻¹ * ∑ _j : Fin (2 * KSeq n), (1 : ℝ≥0∞) = 1
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast (Nat.mul_pos zero_lt_two (KSeq_props n).1).ne')
    (ENNReal.natCast_ne_top _)

private def WSet : Set (ℕ → ℝ) := {w | (∀ n, 0 ≤ w n) ∧ ∀ F : Finset ℕ, ∑ n ∈ F, w n ≤ 1}
private lemma w_le_one {w : ℕ → ℝ} (hw : w ∈ WSet) (n : ℕ) : w n ≤ 1 := by simpa using hw.2 {n}
private lemma summable_w_mul_pSeq {w : ℕ → ℝ} (hw : w ∈ WSet) : Summable fun n ↦ w n * pSeq n :=
  summable_pSeq.of_nonneg_of_le (fun n ↦ mul_nonneg (hw.1 n) (pSeq_pos n).le) fun n ↦
    mul_le_of_le_one_left (pSeq_pos n).le (w_le_one hw n)

private lemma tsum_w_mul_pSeq_le_half {w : ℕ → ℝ} (hw : w ∈ WSet) :
    (∑' n, w n * pSeq n) ≤ 1 / 2 :=
  ((summable_w_mul_pSeq hw).tsum_le_tsum
    (fun n ↦ mul_le_of_le_one_left (pSeq_pos n).le (w_le_one hw n)) summable_pSeq).trans
    tsum_pSeq_le_half

private def deleteCoord (w : WSet) (n₀ : ℕ) : WSet :=
  ⟨fun n ↦ if n = n₀ then 0 else w.1 n,
    ⟨fun n ↦ by change 0 ≤ if n = n₀ then 0 else w.1 n; split_ifs; exacts [le_rfl, w.2.1 n],
     fun F ↦ (Finset.sum_le_sum fun n _ ↦ by
       change (if n = n₀ then 0 else w.1 n) ≤ w.1 n; split_ifs; exacts [w.2.1 n, le_rfl]).trans
       (w.2.2 F)⟩⟩

private def mixMeas (w : ℕ → ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - ∑' n, w n * pSeq n) • Measure.dirac 0 +
    Measure.sum (fun n ↦ ENNReal.ofReal (w n * pSeq n) • QMeas n)

private lemma isProbabilityMeasure_mixMeas {w : ℕ → ℝ} (hw : w ∈ WSet) :
    IsProbabilityMeasure (mixMeas w) := by
  refine ⟨?_⟩; have hle := tsum_w_mul_pSeq_le_half hw
  have hnn : ∀ n, 0 ≤ w n * pSeq n := fun n ↦ mul_nonneg (hw.1 n) (pSeq_pos n).le
  rw [mixMeas, add_apply, smul_apply, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, measure_univ, smul_eq_mul, mul_one,
    ← ENNReal.ofReal_tsum_of_nonneg hnn (summable_w_mul_pSeq hw),
    ← ENNReal.ofReal_add (by linarith : 0 ≤ 1 - ∑' n, w n * pSeq n) (tsum_nonneg hnn),
    sub_add_cancel, ENNReal.ofReal_one]

private def ΦPhi (w : WSet) : ProbabilityMeasure ℝ :=
  ⟨mixMeas w.1, isProbabilityMeasure_mixMeas w.2⟩

private lemma continuous_ΦPhi : Continuous ΦPhi := by
  refine continuous_iff_continuousAt.mpr fun _ ↦
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun g ↦ ?_
  have hint_eq : ∀ w : WSet, ∫ x, g x ∂(ΦPhi w : Measure ℝ) =
      (1 - ∑' n, w.1 n * pSeq n) * g 0 + ∑' n, w.1 n * pSeq n * ∫ x, g x ∂(QMeas n) := fun w ↦ by
    have : IsProbabilityMeasure (mixMeas w.1) := isProbabilityMeasure_mixMeas w.2
    have _ : IsFiniteMeasure (Measure.sum fun n ↦ ENNReal.ofReal (w.1 n * pSeq n) • QMeas n) :=
      ⟨(le_add_self.trans_eq (measure_univ (μ := mixMeas w.1))).trans_lt ENNReal.one_lt_top⟩
    have _ : IsFiniteMeasure
        (ENNReal.ofReal (1 - ∑' n, w.1 n * pSeq n) • Measure.dirac (0 : ℝ)) :=
      ⟨by rw [smul_apply, measure_univ, smul_eq_mul, mul_one]; exact ENNReal.ofReal_lt_top⟩
    change ∫ x, g x ∂(mixMeas w.1) = _
    rw [mixMeas, integral_add_measure (g.integrable _) (g.integrable _), integral_smul_measure,
      integral_dirac, ENNReal.toReal_ofReal (by linarith [tsum_w_mul_pSeq_le_half w.2]),
      smul_eq_mul, integral_sum_measure (g.integrable _)]
    congr 1; congr 1 with n
    rw [integral_smul_measure, ENNReal.toReal_ofReal (mul_nonneg (w.2.1 n) (pSeq_pos n).le),
      smul_eq_mul]
  simp_rw [hint_eq]
  have hc1 : Continuous fun w : WSet ↦ ∑' n, w.1 n * pSeq n := continuous_tsum
    (fun n ↦ ((continuous_apply n).comp continuous_subtype_val).mul continuous_const)
    summable_pSeq fun n w ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (w.2.1 n) (pSeq_pos n).le)]
      exact mul_le_of_le_one_left (pSeq_pos n).le (w_le_one w.2 n)
  have hc2 : Continuous fun w : WSet ↦ ∑' n, w.1 n * pSeq n * ∫ x, g x ∂(QMeas n) :=
    continuous_tsum (fun n ↦ (((continuous_apply n).comp continuous_subtype_val).mul
      continuous_const).mul continuous_const) (summable_pSeq.mul_right ‖g‖) fun n w ↦ by
        rw [norm_mul, Real.norm_of_nonneg (mul_nonneg (w.2.1 n) (pSeq_pos n).le)]
        have hqg : ‖∫ x, g x ∂(QMeas n)‖ ≤ ‖g‖ :=
          (norm_integral_le_integral_norm _).trans ((integral_mono (g.integrable _).norm
            (integrable_const _) fun x ↦ g.norm_coe_le_norm x).trans_eq (by simp))
        exact mul_le_mul (mul_le_of_le_one_left (pSeq_pos n).le (w_le_one w.2 n)) hqg
          (norm_nonneg _) (pSeq_pos n).le
  exact (((continuous_const.sub hc1).mul continuous_const).add hc2).continuousAt

private lemma convex_range_ΦPhi {P₁ P₂ : ProbabilityMeasure ℝ} (h₁ : P₁ ∈ Set.range ΦPhi)
    (h₂ : P₂ ∈ Set.range ΦPhi) (a b : ℝ≥0∞) (hab : a + b = 1) :
    ProbabilityMeasure.convexComb hab P₁ P₂ ∈ Set.range ΦPhi := by
  rcases h₁ with ⟨w₁, rfl⟩; rcases h₂ with ⟨w₂, rfl⟩
  have ha_lt : a ≠ ∞ := ((le_self_add.trans_eq hab).trans_lt ENNReal.one_lt_top).ne
  have hb_lt : b ≠ ∞ := ((le_add_self.trans_eq hab).trans_lt ENNReal.one_lt_top).ne
  let ar := a.toReal; let br := b.toReal
  have har : 0 ≤ ar := ENNReal.toReal_nonneg; have hbr : 0 ≤ br := ENNReal.toReal_nonneg
  have habr : ar + br = 1 := by rw [← ENNReal.toReal_add ha_lt hb_lt, hab, ENNReal.toReal_one]
  let w₃ : ℕ → ℝ := fun n ↦ ar * w₁.1 n + br * w₂.1 n
  have hw₃ : w₃ ∈ WSet :=
    ⟨fun n ↦ add_nonneg (mul_nonneg har (w₁.2.1 n)) (mul_nonneg hbr (w₂.2.1 n)), fun F ↦
      calc ∑ n ∈ F, w₃ n = ar * (∑ n ∈ F, w₁.1 n) + br * (∑ n ∈ F, w₂.1 n) := by
            dsimp [w₃]; rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
        _ ≤ ar * 1 + br * 1 := add_le_add (mul_le_mul_of_nonneg_left (w₁.2.2 F) har)
            (mul_le_mul_of_nonneg_left (w₂.2.2 F) hbr)
        _ = 1 := by linarith⟩
  refine ⟨⟨w₃, hw₃⟩, Subtype.ext ?_⟩
  change (ΦPhi ⟨w₃, hw₃⟩ : Measure ℝ) =
    (ProbabilityMeasure.convexComb hab (ΦPhi w₁) (ΦPhi w₂) : Measure ℝ)
  rw [ProbabilityMeasure.toMeasure_convexComb]; ext s hs
  change mixMeas w₃ s = (a • mixMeas w₁.1 + b • mixMeas w₂.1) s
  simp only [mixMeas, add_apply, smul_apply, Measure.sum_apply _ hs, smul_eq_mul]
  have htsum3 : (∑' n, w₃ n * pSeq n) =
      ar * (∑' n, w₁.1 n * pSeq n) + br * (∑' n, w₂.1 n * pSeq n) := by
    rw [show (fun n ↦ w₃ n * pSeq n) = fun n ↦ ar * (w₁.1 n * pSeq n) + br * (w₂.1 n * pSeq n) by
      ext n; dsimp [w₃]; ring,
      (summable_w_mul_pSeq w₁.2 |>.mul_left ar).tsum_add (summable_w_mul_pSeq w₂.2 |>.mul_left br),
      tsum_mul_left, tsum_mul_left]
  rw [← ENNReal.ofReal_toReal ha_lt, ← ENNReal.ofReal_toReal hb_lt, mul_add, mul_add,
    ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, add_add_add_comm, ← tsum_add]
  congr 1
  · have h1_nn : 0 ≤ 1 - ∑' n, w₁.1 n * pSeq n := by linarith [tsum_w_mul_pSeq_le_half w₁.2]
    have h2_nn : 0 ≤ 1 - ∑' n, w₂.1 n * pSeq n := by linarith [tsum_w_mul_pSeq_le_half w₂.2]
    rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul har, ← ENNReal.ofReal_mul hbr, ← add_mul,
      ← ENNReal.ofReal_add (mul_nonneg har h1_nn) (mul_nonneg hbr h2_nn)]
    congr 2; rw [htsum3]; linarith
  · refine tsum_congr fun n ↦ ?_
    rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul har, ← ENNReal.ofReal_mul hbr, ← add_mul,
      ← ENNReal.ofReal_add (mul_nonneg har (mul_nonneg (w₁.2.1 n) (pSeq_pos n).le))
        (mul_nonneg hbr (mul_nonneg (w₂.2.1 n) (pSeq_pos n).le))]
    congr 2; dsimp [w₃]; ring

private lemma symm_atomic_ΦPhi (w : WSet) :
    (ΦPhi w : Measure ℝ).map Neg.neg = (ΦPhi w : Measure ℝ) ∧
      (ΦPhi w : Measure ℝ).diffusePart = 0 := by
  classical
  refine ⟨?_, ?_⟩
  · ext s hs; rw [Measure.map_apply measurable_neg hs]
    change mixMeas w.1 (Neg.neg ⁻¹' s) = mixMeas w.1 s
    simp only [mixMeas, add_apply, smul_apply, Measure.sum_apply _ hs,
      Measure.sum_apply _ (measurable_neg hs), smul_eq_mul]
    congr 1
    · rw [Measure.dirac_apply' _ (measurable_neg hs), Measure.dirac_apply' _ hs,
        Set.indicator_apply, Set.indicator_apply]
      have h0 : (0 : ℝ) ∈ Neg.neg ⁻¹' s ↔ (0 : ℝ) ∈ s := by simp
      simp only [h0]
    · refine tsum_congr fun n ↦ ?_; congr 1
      rw [QMeas_apply n (measurable_neg hs), QMeas_apply n hs]; congr 1
      exact Fintype.sum_equiv Fin.revPerm _ _ fun j ↦ by
        rw [Measure.dirac_apply' _ (measurable_neg hs), Measure.dirac_apply' _ hs,
          Set.indicator_apply, Set.indicator_apply]
        have hmem : atomPos n j ∈ Neg.neg ⁻¹' s ↔ atomPos n (Fin.revPerm j) ∈ s := by
          rw [Set.mem_preimage, atomPos_revPerm]
        simp only [Pi.one_apply, hmem]
  · let A : Set ℝ := {0} ∪ ⋃ (n : ℕ) (j : Fin (2 * KSeq n)), {atomPos n j}
    have hA_cnt : A.Countable := (Set.countable_singleton 0).union
      (Set.countable_iUnion fun n ↦ Set.countable_iUnion fun _ ↦ Set.countable_singleton _)
    have hcompl : mixMeas w.1 Aᶜ = 0 := by
      rw [mixMeas, add_apply, smul_apply, Measure.dirac_apply' _ hA_cnt.measurableSet.compl,
        Set.indicator_of_notMem (fun (h : (0 : ℝ) ∈ Aᶜ) ↦ h (Or.inl rfl)), smul_zero, zero_add,
        Measure.sum_apply _ hA_cnt.measurableSet.compl]
      refine tsum_eq_zero_iff.mpr fun n ↦ ?_
      rw [smul_apply, QMeas_apply n hA_cnt.measurableSet.compl]
      have hsum0 : (∑ j : Fin (2 * KSeq n), Measure.dirac (atomPos n j) Aᶜ) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          rw [Measure.dirac_apply' _ hA_cnt.measurableSet.compl, Set.indicator_of_notMem
            (fun (h : atomPos n j ∈ Aᶜ) ↦
              h (Or.inr (Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨j, rfl⟩⟩)))]
      rw [hsum0, mul_zero, smul_zero]
    change (mixMeas w.1).diffusePart = 0; refine Measure.measure_univ_eq_zero.mp ?_
    rw [← Set.union_compl_self A, measure_union disjoint_compl_right hA_cnt.measurableSet.compl,
      hA_cnt.measure_zero _, le_antisymm ((Measure.diffusePart_le _ _).trans_eq hcompl) zero_le,
      add_zero]

private lemma awgnAlphaMI_ΦPhi_le {snr : ℝ} (hsnr : 0 < snr) :
    ∃ B : ℝ, ∀ w : WSet, awgnAlphaMI 1 (ΦPhi w : Measure ℝ) snr ≤ ENNReal.ofReal B := by
  obtain ⟨g_c, K₁, hK₁_nn, hg_c_cont, _, hg_c_le, hg_c_kl⟩ := awgnKernel_cauchyKL_props hsnr
  have hnat8 : ∀ k : ℕ, 8 * k + 17 ≤ 8 ^ (k + 3) := fun k ↦ by
    induction k with
    | zero => norm_num
    | succ m ih =>
      calc 8 * (m + 1) + 17 ≤ 8 * (8 * m + 17) := by omega
        _ ≤ 8 * 8 ^ (m + 3) := Nat.mul_le_mul_left 8 ih
        _ = 8 ^ (m + 4) := by ring
  refine ⟨2 * K₁ + 21, fun w ↦ ?_⟩
  have : IsProbabilityMeasure (mixMeas w.1) := isProbabilityMeasure_mixMeas w.2
  have hlog_at : ∀ n (j : Fin (2 * KSeq n)),
      Real.log (1 + atomPos n j ^ 2) ≤ 21 / pSeq n := fun n j ↦ by
    have hR : RSeq n ≤ Real.exp (4 * (n : ℝ) + 8) := by
      dsimp [RSeq]; linarith [Real.add_one_le_exp (4 * (n : ℝ) + 8)]
    have h2K : 2 * (KSeq n : ℝ) ≤ Real.exp (10 / pSeq n) := by
      have h1 : (KSeq n : ℝ) ≤ Real.exp (cSeq n / pSeq n) / 2 := Nat.floor_le (by positivity)
      exact (by linarith : 2 * (KSeq n : ℝ) ≤ Real.exp (cSeq n / pSeq n)).trans
        (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
          (by dsimp [cSeq]; linarith [pow_pos (by norm_num : (0 : ℝ) < 2⁻¹) (n + 1)])
          (pSeq_pos n).le))
    let E := 4 * (n : ℝ) + 8 + 10 / pSeq n
    have hat_E : |atomPos n j| ≤ Real.exp E :=
      ((abs_atomPos_le n j).trans (mul_le_mul h2K hR (RSeq_pos n).le (Real.exp_pos _).le)).trans_eq
        (by rw [← Real.exp_add]; congr 1; dsimp [E]; ring)
    have hsq_E : atomPos n j ^ 2 ≤ Real.exp (2 * E) := by
      rw [← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) hat_E 2).trans_eq (by rw [sq, ← Real.exp_add]; ring_nf)
    have h1x2 : 1 + atomPos n j ^ 2 ≤ Real.exp (8 * (n : ℝ) + 17 + 20 / pSeq n) := by
      have hE_nn : 0 ≤ E := by dsimp [E]; have := (pSeq_pos n).le; positivity
      have h1 : (1 : ℝ) ≤ Real.exp (2 * E) := Real.one_le_exp (mul_nonneg zero_le_two hE_nn)
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc 1 + atomPos n j ^ 2 ≤ 2 * Real.exp (2 * E) := by linarith
        _ ≤ Real.exp 1 * Real.exp (2 * E) := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
        _ = Real.exp (8 * (n : ℝ) + 17 + 20 / pSeq n) := by
            rw [← Real.exp_add]; congr 1; dsimp [E]; ring
    have hn_p : 8 * (n : ℝ) + 17 ≤ 1 / pSeq n := by
      have hc : 8 * (n : ℝ) + 17 ≤ (8 : ℝ) ^ (n + 3) := by exact_mod_cast hnat8 n
      have he : (8 : ℝ) ^ (n + 3) ≤ (pSeq n)⁻¹ := by
        dsimp [pSeq]; rw [Real.exp_neg, inv_inv]; linarith [Real.add_one_le_exp ((8 : ℝ) ^ (n + 3))]
      rw [one_div]; exact hc.trans he
    have hl := Real.log_le_log (by positivity) h1x2; rw [Real.log_exp] at hl
    have h1p : 1 / pSeq n + 20 / pSeq n = 21 / pSeq n := by ring
    linarith
  have hg_meas : Measurable fun x ↦ ENNReal.ofReal (g_c x) :=
    ENNReal.measurable_ofReal.comp hg_c_cont.measurable
  calc awgnAlphaMI 1 (mixMeas w.1) snr
      ≤ awgnAlphaMI 1 (mixMeas w.1) snr +
          klDiv ((awgnKernel snr) ∘ₘ (mixMeas w.1)) (cauchyMeasure 0 1) := le_self_add
    _ = ∫⁻ x, ENNReal.ofReal (g_c x) ∂(mixMeas w.1) := by
        rw [awgnAlphaMI_one_add_klDiv_cauchyMeasure (mixMeas w.1) snr]
        exact lintegral_congr hg_c_kl
    _ ≤ ENNReal.ofReal K₁ + ∑' n, ENNReal.ofReal (K₁ * pSeq n + 21 * w.1 n) := by
        rw [mixMeas, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac' _ hg_meas,
          lintegral_sum_measure]
        refine add_le_add ?_ (tsum_le_tsum fun n ↦ ?_)
        · have hq0 : 1 - ∑' n, w.1 n * pSeq n ≤ 1 :=
            sub_le_self 1 (tsum_nonneg fun n ↦ mul_nonneg (w.2.1 n) (pSeq_pos n).le)
          have hg0 : g_c 0 ≤ K₁ := by simpa using hg_c_le 0
          exact (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hq0) zero_le).trans
            (by simpa using ENNReal.ofReal_le_ofReal hg0)
        · rw [lintegral_smul_measure, QMeas, lintegral_smul_measure, lintegral_finsetSum_measure]
          have hQn : ((2 * KSeq n : ℕ) : ℝ≥0∞)⁻¹ *
              (∑ j : Fin (2 * KSeq n), ∫⁻ x, ENNReal.ofReal (g_c x) ∂Measure.dirac (atomPos n j)) ≤
              ENNReal.ofReal (K₁ + 21 / pSeq n) := by
            have hle_j : (∑ j : Fin (2 * KSeq n),
                ∫⁻ x, ENNReal.ofReal (g_c x) ∂Measure.dirac (atomPos n j)) ≤
                ∑ _j : Fin (2 * KSeq n), ENNReal.ofReal (K₁ + 21 / pSeq n) :=
              Finset.sum_le_sum fun j _ ↦ by
                rw [lintegral_dirac' _ hg_meas]
                exact ENNReal.ofReal_le_ofReal
                  ((hg_c_le _).trans (add_le_add_right (hlog_at n j) _))
            refine (mul_le_mul_of_nonneg_left hle_j zero_le).trans_eq ?_
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
              ENNReal.inv_mul_cancel
                (by exact_mod_cast (Nat.mul_pos zero_lt_two (KSeq_props n).1).ne')
                (ENNReal.natCast_ne_top _), one_mul]
          refine (mul_le_mul_of_nonneg_left hQn zero_le).trans ?_
          change ENNReal.ofReal (w.1 n * pSeq n) * ENNReal.ofReal (K₁ + 21 / pSeq n) ≤ _
          rw [← ENNReal.ofReal_mul (mul_nonneg (w.2.1 n) (pSeq_pos n).le)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [show w.1 n * pSeq n * (K₁ + 21 / pSeq n) = w.1 n * (K₁ * pSeq n) + 21 * w.1 n by
            field_simp [(pSeq_pos n).ne']]
          have hle1 : w.1 n * (K₁ * pSeq n) ≤ K₁ * pSeq n :=
            mul_le_of_le_one_left (mul_nonneg hK₁_nn (pSeq_pos n).le) (w_le_one w.2 n)
          linarith
    _ ≤ ENNReal.ofReal (2 * K₁ + 21) := by
        have hsum_w := summable_of_sum_le w.2.1 w.2.2
        have hsum_rhs := (summable_pSeq.mul_left K₁).add (hsum_w.mul_left 21)
        have hnn_rhs : ∀ n, 0 ≤ K₁ * pSeq n + 21 * w.1 n := fun n ↦
          add_nonneg (mul_nonneg hK₁_nn (pSeq_pos n).le) (mul_nonneg (by positivity) (w.2.1 n))
        rw [← ENNReal.ofReal_tsum_of_nonneg hnn_rhs hsum_rhs,
          ← ENNReal.ofReal_add hK₁_nn (tsum_nonneg hnn_rhs)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [(summable_pSeq.mul_left K₁).tsum_add (hsum_w.mul_left 21), tsum_mul_left, tsum_mul_left]
        linarith [Real.tsum_le_of_sum_le w.2.1 w.2.2,
          mul_le_mul_of_nonneg_left tsum_pSeq_le_half hK₁_nn]

private lemma awgnOutputPDF_ennreal_eq {snr : ℝ} (hsnr : 0 < snr) (μ : Measure ℝ)
    [IsFiniteMeasure μ] (y : ℝ) :
    ENNReal.ofReal (awgnOutputPDF μ snr y) =
      ∫⁻ x, ENNReal.ofReal (gaussianPDFReal x (Real.toNNReal snr⁻¹) y) ∂μ := by
  rw [awgnOutputPDF_def, gaussianSmoothedPDF_def, ofReal_integral_eq_lintegral_ofReal
    (ProbabilityTheory.integrable_gaussianPDFReal_left μ (inv_pos.mpr hsnr) y)
    (ae_of_all _ fun _ ↦ gaussianPDFReal_nonneg _ _ _)]

private lemma lintegral_gaussianPDFReal_QMeas {snr : ℝ} (hsnr : 0 < snr) (n : ℕ) (y : ℝ) :
    (∫⁻ x, ENNReal.ofReal (gaussianPDFReal x (Real.toNNReal snr⁻¹) y) ∂(QMeas n)) =
      ENNReal.ofReal ((2 * (KSeq n : ℝ))⁻¹ *
        ∑ j : Fin (2 * KSeq n), gaussianPDFReal (atomPos n j) (Real.toNNReal snr⁻¹) y) := by
  have hm : Measurable fun x ↦ ENNReal.ofReal (gaussianPDFReal x (Real.toNNReal snr⁻¹) y) :=
    ENNReal.measurable_ofReal.comp ((continuous_gaussianPDFReal_uncurry (inv_pos.mpr hsnr)).comp
      (continuous_id.prodMk continuous_const)).measurable
  have hpos : 0 < (2 * (KSeq n : ℝ)) := by exact_mod_cast Nat.mul_pos zero_lt_two (KSeq_props n).1
  have hinv : ((2 * KSeq n : ℕ) : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((2 * (KSeq n : ℝ))⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos hpos]; push_cast
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
  rw [QMeas, lintegral_smul_measure, lintegral_finsetSum_measure]
  simp_rw [lintegral_dirac' _ hm]
  rw [smul_eq_mul, hinv, ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ gaussianPDFReal_nonneg _ _ _,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le)]

private lemma perturb_ΦPhi_lower_bound {snr : ℝ} (hsnr : 0 < snr) {Ψ : WSet → ℝ}
    (hΨ_pos : ∀ w, 1 ≤ Ψ w)
    (hΨ_enn : ∀ w, (∫⁻ y, ENNReal.ofReal (ψCap (Real.sqrt (2 * Real.pi * snr⁻¹))⁻¹
      (awgnOutputPDF (ΦPhi w : Measure ℝ) snr y)) ∂volume) = ENNReal.ofReal (Ψ w))
    (w' : WSet) {η : ℝ} (hη : 0 < η) (hη_sum : (∑' n, w'.1 n) + η ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) : ∃ wN : WSet, Ψ w' + 10 * η - δ < Ψ wN := by
  have hτ : 0 < snr⁻¹ := inv_pos.mpr hsnr; let v : ℝ≥0 := Real.toNNReal snr⁻¹
  have hv : v ≠ 0 := (Real.toNNReal_pos.mpr hτ).ne'
  let M : ℝ := (Real.sqrt (2 * Real.pi * snr⁻¹))⁻¹; have hM : 0 < M := by dsimp [M]; positivity
  have hsum_nn : 0 ≤ ∑' n, w'.1 n := tsum_nonneg w'.2.1
  have hη_le1 : η ≤ 1 := by linarith
  let δ' : ℝ := min δ (min 1 (10 * η))
  have hδ' : 0 < δ' := lt_min hδ (lt_min zero_lt_one (by positivity))
  have hδ'_le : δ' ≤ δ := min_le_left _ _
  have hδ'_1 : δ' ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ'_η : δ' ≤ 10 * η := (min_le_right _ _).trans (min_le_right _ _)
  let wSeq : ℕ → ℕ → ℝ := fun N n ↦ w'.1 n + if n = N then η else 0
  have hwSeq : ∀ N, wSeq N ∈ WSet := fun N ↦ ⟨fun n ↦ by
    dsimp [wSeq]; split_ifs <;> linarith [w'.2.1 n], fun F ↦ by
    have hsw := (summable_of_sum_le w'.2.1 w'.2.2).sum_le_tsum F fun n _ ↦ w'.2.1 n
    have hif : (∑ n ∈ F, if n = N then η else 0) ≤ η := by
      by_cases hN : N ∈ F <;> simp [hN, hη.le]
    exact Finset.sum_add_distrib.trans_le ((add_le_add hsw hif).trans hη_sum)⟩
  let wN : ℕ → WSet := fun N ↦ ⟨wSeq N, hwSeq N⟩
  have hwN_tend : Tendsto (fun N ↦ ΦPhi (wN N)) atTop (𝓝 (ΦPhi w')) :=
    continuous_ΦPhi.continuousAt.tendsto.comp (tendsto_subtype_rng.mpr (tendsto_pi_nhds.mpr
      fun k ↦ tendsto_atTop_of_eventually_const (i₀ := k + 1) fun N hN ↦ by
        dsimp [wN, wSeq]; simp [show k ≠ N by omega]))
  let Bin : ℕ → Set ℝ := fun N ↦ {y | |y| ≤ RSeq N / 2}
  have hBin_m : ∀ N, MeasurableSet (Bin N) := fun _ ↦
    measurableSet_le continuous_abs.measurable measurable_const
  have hev_in : ∀ᶠ N in atTop, ENNReal.ofReal (Ψ w' - δ' / 2) <
      ∫⁻ y in Bin N, ENNReal.ofReal
        (ψCap M (awgnOutputPDF (ΦPhi (wN N) : Measure ℝ) snr y)) ∂volume := by
    let gin : ℕ → ℝ → ℝ≥0∞ := fun N y ↦ (Bin N).indicator
      (fun y ↦ ENNReal.ofReal (ψCap M (awgnOutputPDF (ΦPhi (wN N) : Measure ℝ) snr y))) y
    have hgin_m : ∀ N, Measurable (gin N) := fun N ↦
      (ENNReal.measurable_ofReal.comp ((continuous_ψCap hM).comp
        (continuous_awgnOutputPDF_of_pos (ΦPhi (wN N) : Measure ℝ) hsnr)).measurable).indicator
        (hBin_m N)
    have hpt_in : ∀ y, Tendsto (fun N ↦ gin N y) atTop
        (𝓝 (ENNReal.ofReal (ψCap M (awgnOutputPDF (ΦPhi w' : Measure ℝ) snr y)))) := fun y ↦ by
      refine ((ENNReal.continuous_ofReal.comp (continuous_ψCap hM)).continuousAt.tendsto.comp
        (tendsto_awgnOutputPDF hwN_tend hsnr y)).congr' ?_
      filter_upwards [Filter.Ici_mem_atTop (Nat.ceil |y|)] with N hN
      have hm : y ∈ Bin N := by
        have hc := Nat.le_ceil |y|; have hN' : (Nat.ceil |y| : ℝ) ≤ N := Nat.cast_le.mpr hN
        change |y| ≤ RSeq N / 2; dsimp [RSeq]; linarith
      dsimp [gin]; rw [Set.indicator_of_mem hm]
    have hfatou : ENNReal.ofReal (Ψ w') ≤ Filter.liminf (fun N ↦ ∫⁻ y, gin N y ∂volume) atTop := by
      rw [← hΨ_enn w']; simpa only [(hpt_in _).liminf_eq] using
        lintegral_liminf_le hgin_m (μ := volume) (u := atTop)
    have hΨ_sub : Ψ w' - δ' / 2 < Ψ w' := by linarith
    filter_upwards [eventually_lt_of_lt_liminf (lt_of_lt_of_le
      ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by linarith [hΨ_pos w'])).mpr hΨ_sub)
      hfatou)] with N hN
    dsimp [gin] at hN; rwa [lintegral_indicator (hBin_m N)] at hN
  let αSeq : ℕ → ℝ := fun N ↦
    ∫ z, (Set.Icc (-(RSeq N / 3)) (RSeq N / 3)).indicator (gaussianPDFReal 0 v) z
  have hα_tend : Tendsto αSeq atTop (𝓝 1) := by
    rw [← integral_gaussianPDFReal_eq_one 0 hv]
    refine tendsto_integral_of_dominated_convergence (gaussianPDFReal 0 v)
      (fun _ ↦ (integrable_gaussianPDFReal 0 v).aestronglyMeasurable.indicator measurableSet_Icc)
      (integrable_gaussianPDFReal 0 v) (fun N ↦ ae_of_all _ fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg
          (fun _ _ ↦ gaussianPDFReal_nonneg _ _ _) z), Set.indicator_apply]
        split_ifs <;> [exact le_rfl; exact gaussianPDFReal_nonneg _ _ _])
      (ae_of_all _ fun z ↦ tendsto_atTop_of_eventually_const (i₀ := Nat.ceil |z|) fun N hN ↦ by
        have hc := Nat.le_ceil |z|; have hN' : (Nat.ceil |z| : ℝ) ≤ N := Nat.cast_le.mpr hN
        exact Set.indicator_of_mem (by rw [Set.mem_Icc, ← abs_le]; dsimp [RSeq]; linarith) _)
  let qSeq : ℕ → ℝ := fun N ↦ η * pSeq N / (2 * (KSeq N : ℝ))
  have hq_pos : ∀ N, 0 < qSeq N := fun N ↦ div_pos (mul_pos hη (pSeq_pos N))
    (by exact_mod_cast Nat.mul_pos zero_lt_two (KSeq_props N).1)
  have hq_le1 : ∀ N, qSeq N ≤ 1 := fun N ↦ by
    have hK_pos : 0 < 2 * (KSeq N : ℝ) := by exact_mod_cast Nat.mul_pos zero_lt_two (KSeq_props N).1
    have h1 : η * pSeq N ≤ 1 := (mul_le_of_le_one_left (pSeq_pos N).le hη_le1).trans
      ((pSeq_le_sqrt N).trans ((sqrt_pSeq_le N).trans (pow_le_one₀ (by norm_num) (by norm_num))))
    have h2 : (1 : ℝ) ≤ (KSeq N : ℝ) := by exact_mod_cast (KSeq_props N).1
    dsimp [qSeq]; rw [div_le_one hK_pos]; linarith
  have hout_lb : ∀ N, ENNReal.ofReal (η * pSeq N * (-Real.log (qSeq N)) * αSeq N) ≤
      ∫⁻ y in (Bin N)ᶜ, ENNReal.ofReal
        (ψCap M (awgnOutputPDF (ΦPhi (wN N) : Measure ℝ) snr y)) ∂volume := fun N ↦ by
    let J : Fin (2 * KSeq N) → Set ℝ := fun j ↦
      Set.Icc (atomPos N j - RSeq N / 3) (atomPos N j + RSeq N / 3)
    have hJ_sub : ∀ j, J j ⊆ (Bin N)ᶜ := fun j y hy ↦ by
      rw [Set.mem_compl_iff]; dsimp [Bin]; push Not
      have hd : |atomPos N j - y| ≤ RSeq N / 3 :=
        abs_sub_le_iff.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
      linarith [RSeq_le_abs_atomPos N j, abs_sub_abs_le_abs_sub (atomPos N j) y, RSeq_pos N]
    have hJ_disj : ∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (J j₁) (J j₂) := fun j₁ j₂ hne ↦ by
      rw [Set.disjoint_left]; intro y hy1 hy2
      have hd1 : |atomPos N j₁ - y| ≤ RSeq N / 3 :=
        abs_sub_le_iff.mpr ⟨by linarith [hy1.1], by linarith [hy1.2]⟩
      have hd2 : |y - atomPos N j₂| ≤ RSeq N / 3 :=
        abs_sub_le_iff.mpr ⟨by linarith [hy2.2], by linarith [hy2.1]⟩
      have htri : |atomPos N j₁ - atomPos N j₂| ≤ |atomPos N j₁ - y| + |y - atomPos N j₂| := by
        simpa using abs_add_le (atomPos N j₁ - y) (y - atomPos N j₂)
      linarith [two_mul_RSeq_le_dist N hne, RSeq_pos N]
    have hpdf_ge : ∀ j y, qSeq N * gaussianPDFReal (atomPos N j) v y ≤
        awgnOutputPDF (ΦPhi (wN N) : Measure ℝ) snr y := fun j y ↦ by
      have : IsProbabilityMeasure (mixMeas (wSeq N)) := isProbabilityMeasure_mixMeas (hwSeq N)
      suffices he : ENNReal.ofReal (qSeq N * gaussianPDFReal (atomPos N j) v y) ≤
          ENNReal.ofReal (awgnOutputPDF (mixMeas (wSeq N)) snr y) from
        (ENNReal.ofReal_le_ofReal_iff (awgnOutputPDF_pos_of_pos (mixMeas (wSeq N)) hsnr y).le).mp he
      rw [awgnOutputPDF_ennreal_eq hsnr (mixMeas (wSeq N)) y, mixMeas, lintegral_add_measure,
        lintegral_sum_measure]
      refine le_trans ?_ (le_add_self.trans' (le_tsum _ N))
      rw [lintegral_smul_measure, smul_eq_mul, lintegral_gaussianPDFReal_QMeas hsnr N y,
        ← ENNReal.ofReal_mul (mul_nonneg ((hwSeq N).1 N) (pSeq_pos N).le)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : gaussianPDFReal (atomPos N j) v y ≤
          ∑ j' : Fin (2 * KSeq N), gaussianPDFReal (atomPos N j') v y :=
        Finset.single_le_sum (fun _ _ ↦ gaussianPDFReal_nonneg _ _ _) (Finset.mem_univ j)
      have h2 : η ≤ wSeq N N := by dsimp [wSeq]; simp [w'.2.1 N]
      have hK_pos : 0 < 2 * (KSeq N : ℝ) := by
        exact_mod_cast Nat.mul_pos zero_lt_two (KSeq_props N).1
      dsimp [qSeq]; rw [div_eq_mul_inv, mul_assoc]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (pSeq_pos N).le)
        (mul_nonneg (inv_nonneg.mpr hK_pos.le) (gaussianPDFReal_nonneg _ _ _))).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hK_pos.le))
          (mul_nonneg ((hwSeq N).1 N) (pSeq_pos N).le))
    have hlogq_nn : 0 ≤ -Real.log (qSeq N) := by linarith [Real.log_nonpos (hq_pos N).le (hq_le1 N)]
    have hterm_J : ∀ j, ENNReal.ofReal (qSeq N * (-Real.log (qSeq N)) * αSeq N) ≤
        ∫⁻ y, (J j).indicator (fun y ↦ ENNReal.ofReal
          (ψCap M (qSeq N * gaussianPDFReal (atomPos N j) v y))) y ∂volume := fun j ↦ by
      have hsh_eq : αSeq N = ∫ y, (J j).indicator (gaussianPDFReal (atomPos N j) v) y := by
        dsimp [αSeq, J]
        conv_rhs => rw [← integral_add_right_eq_self _ (atomPos N j)]
        refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
        have hmem : z + atomPos N j ∈ Set.Icc (atomPos N j - RSeq N / 3)
            (atomPos N j + RSeq N / 3) ↔ z ∈ Set.Icc (-(RSeq N / 3)) (RSeq N / 3) := by
          simp only [Set.mem_Icc]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
        have hval : gaussianPDFReal (atomPos N j) v (z + atomPos N j) = gaussianPDFReal 0 v z := by
          rw [gaussianPDFReal_toNNReal_of_pos hτ (atomPos N j) (z + atomPos N j),
            gaussianPDFReal_toNNReal_of_pos hτ 0 z]; congr 2; ring
        dsimp only
        by_cases hz : z ∈ Set.Icc (-(RSeq N / 3)) (RSeq N / 3)
        · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (hmem.mpr hz), hval]
        · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem (mt hmem.mp hz)]
      have hint_ind : Integrable (fun y ↦ qSeq N * (-Real.log (qSeq N)) *
          (J j).indicator (gaussianPDFReal (atomPos N j) v) y) volume :=
        ((integrable_gaussianPDFReal (atomPos N j) v).indicator measurableSet_Icc).const_mul _
      rw [hsh_eq, ← integral_const_mul, ofReal_integral_eq_lintegral_ofReal hint_ind (ae_of_all _
        fun y ↦ mul_nonneg (mul_nonneg (hq_pos N).le hlogq_nn)
          (Set.indicator_nonneg (fun _ _ ↦ gaussianPDFReal_nonneg _ _ _) _))]
      refine lintegral_mono fun y ↦ ?_
      by_cases hy : y ∈ J j
      · simp only [Set.indicator_of_mem hy]; refine ENNReal.ofReal_le_ofReal ?_
        have hfx_pos : 0 < gaussianPDFReal (atomPos N j) v y := by
          rw [gaussianPDFReal_toNNReal_of_pos hτ]; positivity
        rw [ψCap_of_mem_Ioc (mul_pos (hq_pos N) hfx_pos) ((mul_le_of_le_one_left hfx_pos.le
          (hq_le1 N)).trans (gaussianPDFReal_le_cap hτ _ _))]
        have hlog_ge : -Real.log (qSeq N) ≤
            Real.log (M / (qSeq N * gaussianPDFReal (atomPos N j) v y)) + 1 := by
          rw [Real.log_div hM.ne' (mul_pos (hq_pos N) hfx_pos).ne',
            Real.log_mul (hq_pos N).ne' hfx_pos.ne',
            gaussianPDFReal_toNNReal_of_pos hτ (atomPos N j) y,
            Real.log_mul hM.ne' (Real.exp_pos _).ne', Real.log_exp]
          have hsq : 0 ≤ (y - atomPos N j) ^ 2 / (2 * snr⁻¹) := by positivity
          rw [show -(y - atomPos N j) ^ 2 / (2 * snr⁻¹) =
            -((y - atomPos N j) ^ 2 / (2 * snr⁻¹)) by ring]; linarith
        calc qSeq N * (-Real.log (qSeq N)) * gaussianPDFReal (atomPos N j) v y
            = qSeq N * gaussianPDFReal (atomPos N j) v y * (-Real.log (qSeq N)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hlog_ge (mul_pos (hq_pos N) hfx_pos).le
      · simp [hy]
    have hpt_sum : ∀ y, (∑ j : Fin (2 * KSeq N), (J j).indicator (fun y ↦ ENNReal.ofReal
          (ψCap M (qSeq N * gaussianPDFReal (atomPos N j) v y))) y) ≤
        (Bin N)ᶜ.indicator (fun y ↦ ENNReal.ofReal
          (ψCap M (awgnOutputPDF (ΦPhi (wN N) : Measure ℝ) snr y))) y := fun y ↦ by
      by_cases hex : ∃ j₀, y ∈ J j₀
      · obtain ⟨j₀, hj₀⟩ := hex
        rw [Finset.sum_eq_single j₀ (fun j _ hj ↦ Set.indicator_of_notMem
          (Set.disjoint_left.mp (hJ_disj j₀ j hj.symm) hj₀) _)
          (fun hj ↦ absurd (Finset.mem_univ j₀) hj),
          Set.indicator_of_mem hj₀, Set.indicator_of_mem (hJ_sub j₀ hj₀)]
        exact ENNReal.ofReal_le_ofReal (monotone_ψCap hM (hpdf_ge j₀ y))
      · push Not at hex; simp [hex]
    have hm_J : ∀ j, Measurable fun y ↦ (J j).indicator (fun y ↦ ENNReal.ofReal
        (ψCap M (qSeq N * gaussianPDFReal (atomPos N j) v y))) y := fun _ ↦
      ((ENNReal.continuous_ofReal.comp ((continuous_ψCap hM).comp (continuous_const.mul
        ((continuous_gaussianPDFReal_uncurry hτ).comp
          (continuous_const.prodMk continuous_id))))).measurable).indicator measurableSet_Icc
    rw [← lintegral_indicator (hBin_m N).compl]
    refine le_trans ?_ ((lintegral_finsetSum Finset.univ fun j _ ↦ hm_J j).symm.trans_le
      (lintegral_mono hpt_sum))
    calc ENNReal.ofReal (η * pSeq N * (-Real.log (qSeq N)) * αSeq N)
        = (2 * KSeq N) • ENNReal.ofReal (qSeq N * (-Real.log (qSeq N)) * αSeq N) := by
          rw [← ENNReal.ofReal_nsmul, nsmul_eq_mul]; congr 1
          have hK_ne : (KSeq N : ℝ) ≠ 0 := by
            exact_mod_cast Nat.one_le_iff_ne_zero.mp (KSeq_props N).1
          change η * pSeq N * (-Real.log (qSeq N)) * αSeq N =
            ((2 * KSeq N : ℕ) : ℝ) * (qSeq N * (-Real.log (qSeq N)) * αSeq N)
          push_cast; dsimp [qSeq]; field_simp [hK_ne]
      _ = ∑ _j : Fin (2 * KSeq N), ENNReal.ofReal (qSeq N * (-Real.log (qSeq N)) * αSeq N) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ _ := Finset.sum_le_sum fun j _ ↦ hterm_J j
  have hlim_out : Tendsto (fun N ↦ η * pSeq N * (-Real.log (qSeq N)) * αSeq N) atTop
      (𝓝 (10 * η)) := by
    have hp_zero : Tendsto pSeq atTop (𝓝 0) := summable_pSeq.tendsto_atTop_zero
    have hsqrt_zero : Tendsto (fun N ↦ 2 * Real.sqrt (pSeq N)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
          (by norm_num : (2 : ℝ)⁻¹ < 1)).const_mul 2) (fun _ ↦ by positivity) fun N ↦
        mul_le_mul_of_nonneg_left ((sqrt_pSeq_le N).trans (pow_le_pow_of_le_one (by norm_num)
          (by norm_num) (by omega : N ≤ 2 * N + 10))) zero_le_two
    have hplog_zero : Tendsto (fun N ↦ -pSeq N * Real.log (pSeq N)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsqrt_zero (fun N ↦ by
        rw [neg_mul]; exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (pSeq_pos N).le
          (Real.log_nonpos (pSeq_pos N).le ((pSeq_le_sqrt N).trans
            ((sqrt_pSeq_le N).trans (pow_le_one₀ (by norm_num) (by norm_num)))))))
        fun N ↦ neg_mul_log_le_two_sqrt (pSeq_pos N).le
    have hc_tend : Tendsto cSeq atTop (𝓝 10) := by
      have hsub := (tendsto_const_nhds (x := (10 : ℝ))).sub ((tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (2 : ℝ)⁻¹ < 1)).comp (tendsto_add_atTop_nat 1))
      rw [sub_zero] at hsub; exact hsub.congr fun n ↦ by simp [cSeq]
    have hKlog_tend : Tendsto (fun N ↦ pSeq N * Real.log (2 * (KSeq N : ℝ))) atTop (𝓝 10) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le
        (by simpa using hc_tend.sub (hp_zero.const_mul (Real.log 2))) hc_tend
        (fun N ↦ (KSeq_props N).2.1) (fun N ↦ (KSeq_props N).2.2)
    have hmain_eq : (fun N ↦ η * pSeq N * (-Real.log (qSeq N))) =
        fun N ↦ (-η * Real.log η) * pSeq N + η * (-pSeq N * Real.log (pSeq N)) +
          η * (pSeq N * Real.log (2 * (KSeq N : ℝ))) := by
      ext N; dsimp [qSeq]
      have hK_pos : 0 < 2 * (KSeq N : ℝ) := by
        exact_mod_cast Nat.mul_pos zero_lt_two (KSeq_props N).1
      rw [Real.log_div (mul_pos hη (pSeq_pos N)).ne' hK_pos.ne',
        Real.log_mul hη.ne' (pSeq_pos N).ne']; ring
    have hlim_q : Tendsto (fun N ↦ η * pSeq N * (-Real.log (qSeq N))) atTop (𝓝 (10 * η)) := by
      rw [hmain_eq]
      simpa [mul_comm η 10] using
        ((hp_zero.const_mul (-η * Real.log η)).add (hplog_zero.const_mul η)).add
          (hKlog_tend.const_mul η)
    simpa using hlim_q.mul hα_tend
  have hev_out : ∀ᶠ N in atTop, ENNReal.ofReal (10 * η - δ' / 2) <
      ∫⁻ y in (Bin N)ᶜ, ENNReal.ofReal
        (ψCap M (awgnOutputPDF (ΦPhi (wN N) : Measure ℝ) snr y)) ∂volume := by
    filter_upwards [hlim_out.eventually (Ioi_mem_nhds (by linarith : 10 * η - δ' / 2 < 10 * η))]
      with N hN
    exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by linarith)).mpr hN).trans_le (hout_lb N)
  obtain ⟨N, hN_in, hN_out⟩ := (hev_in.and hev_out).exists
  refine ⟨wN N, ?_⟩
  have hadd_lt : ENNReal.ofReal (Ψ w' + 10 * η - δ') < ENNReal.ofReal (Ψ (wN N)) := by
    have heq_of : ENNReal.ofReal (Ψ w' + 10 * η - δ') =
        ENNReal.ofReal (Ψ w' - δ' / 2) + ENNReal.ofReal (10 * η - δ' / 2) := by
      rw [← ENNReal.ofReal_add (by linarith [hΨ_pos w']) (by linarith)]; congr 1; ring
    rw [heq_of, ← hΨ_enn (wN N), ← lintegral_add_compl _ (hBin_m N)]
    exact ENNReal.add_lt_add hN_in hN_out
  linarith [(ENNReal.ofReal_lt_ofReal_iff (by linarith [hΨ_pos (wN N)])).mp hadd_lt]

private lemma upper_bound_delete_one {snr C₀ : ℝ} (hsnr : 0 < snr) (hC₀_ge : 1 ≤ C₀)
    {Ψ : WSet → ℝ} (hΨ_pos : ∀ w, 1 ≤ Ψ w)
    (hΨ_enn : ∀ w, (∫⁻ y, ENNReal.ofReal (ψCap (Real.sqrt (2 * Real.pi * snr⁻¹))⁻¹
      (awgnOutputPDF (ΦPhi w : Measure ℝ) snr y)) ∂volume) = ENNReal.ofReal (Ψ w))
    (hSingle : ∀ (q x : ℝ), 0 < q → q ≤ 1 →
      (∫⁻ y, ENNReal.ofReal (ψCap (Real.sqrt (2 * Real.pi * snr⁻¹))⁻¹
        (q * gaussianPDFReal x (Real.toNNReal snr⁻¹) y)) ∂volume) =
        ENNReal.ofReal (q * (-Real.log q + C₀)))
    (wStar : WSet) (n₀ : ℕ) :
    let w' : WSet := deleteCoord wStar n₀
    Ψ wStar ≤ Ψ w' + 10 * wStar.1 n₀ -
      (wStar.1 n₀ * (2 : ℝ)⁻¹ ^ (n₀ + 1) - (2 * Real.sqrt (pSeq n₀) + C₀ * pSeq n₀)) := by
  intro w'; have hτ : 0 < snr⁻¹ := inv_pos.mpr hsnr; let v : ℝ≥0 := Real.toNNReal snr⁻¹
  let M : ℝ := (Real.sqrt (2 * Real.pi * snr⁻¹))⁻¹; have hM : 0 < M := by dsimp [M]; positivity
  let ε : ℝ := wStar.1 n₀; have hε_nn : 0 ≤ ε := wStar.2.1 n₀
  have hε_le1 : ε ≤ 1 := w_le_one wStar.2 n₀
  rcases eq_or_lt_of_le hε_nn with hε0 | hε_pos
  · have h0 : wStar.1 n₀ = 0 := hε0.symm
    have hw'_eq : w' = wStar := Subtype.ext (funext fun n ↦ by
      dsimp [w', deleteCoord]; split_ifs with hn <;> [exact hn ▸ h0.symm; rfl])
    have hnn_p : 0 ≤ 2 * Real.sqrt (pSeq n₀) + C₀ * pSeq n₀ := by
      have := (pSeq_pos n₀).le; positivity
    rw [hw'_eq, h0]; linarith
  have hw'_le : ∀ n, w'.1 n ≤ wStar.1 n := fun n ↦ by
    dsimp [w', deleteCoord]; split_ifs; exacts [wStar.2.1 n, le_rfl]
  have hK_pos : 0 < 2 * (KSeq n₀ : ℝ) := by exact_mod_cast Nat.mul_pos zero_lt_two (KSeq_props n₀).1
  let q0 := ε * pSeq n₀ / (2 * (KSeq n₀ : ℝ))
  have hq0_pos : 0 < q0 := div_pos (mul_pos hε_pos (pSeq_pos n₀)) hK_pos
  have hq0_le1 : q0 ≤ 1 := by
    have h1 : ε * pSeq n₀ ≤ 1 := (mul_le_of_le_one_left (pSeq_pos n₀).le hε_le1).trans
      ((pSeq_le_sqrt n₀).trans ((sqrt_pSeq_le n₀).trans (pow_le_one₀ (by norm_num) (by norm_num))))
    have h2 : (1 : ℝ) ≤ (KSeq n₀ : ℝ) := by exact_mod_cast (KSeq_props n₀).1
    dsimp [q0]; rw [div_le_one hK_pos]; linarith
  have hpdf_case2 : ∀ y, awgnOutputPDF (ΦPhi wStar : Measure ℝ) snr y ≤
      awgnOutputPDF (ΦPhi w' : Measure ℝ) snr y +
        ∑ j : Fin (2 * KSeq n₀), q0 * gaussianPDFReal (atomPos n₀ j) v y := fun y ↦ by
    have : IsProbabilityMeasure (mixMeas wStar.1) := isProbabilityMeasure_mixMeas wStar.2
    have : IsProbabilityMeasure (mixMeas w'.1) := isProbabilityMeasure_mixMeas w'.2
    suffices he : ENNReal.ofReal (awgnOutputPDF (mixMeas wStar.1) snr y) ≤
        ENNReal.ofReal (awgnOutputPDF (mixMeas w'.1) snr y +
          ∑ j : Fin (2 * KSeq n₀), q0 * gaussianPDFReal (atomPos n₀ j) v y) from
      (ENNReal.ofReal_le_ofReal_iff (add_nonneg (awgnOutputPDF_pos_of_pos (mixMeas w'.1) hsnr y).le
        (Finset.sum_nonneg fun _ _ ↦ mul_nonneg hq0_pos.le
          (gaussianPDFReal_nonneg _ _ _)))).mp he
    rw [ENNReal.ofReal_add (awgnOutputPDF_pos_of_pos (mixMeas w'.1) hsnr y).le
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg hq0_pos.le (gaussianPDFReal_nonneg _ _ _)),
      awgnOutputPDF_ennreal_eq hsnr (mixMeas wStar.1) y,
      awgnOutputPDF_ennreal_eq hsnr (mixMeas w'.1) y]
    simp only [mixMeas, lintegral_add_measure, lintegral_smul_measure, smul_eq_mul,
      lintegral_dirac, lintegral_sum_measure, lintegral_gaussianPDFReal_QMeas hsnr]
    have hdir_le : ENNReal.ofReal (1 - ∑' n, wStar.1 n * pSeq n) *
          ENNReal.ofReal (gaussianPDFReal 0 v y) ≤
        ENNReal.ofReal (1 - ∑' n, w'.1 n * pSeq n) * ENNReal.ofReal (gaussianPDFReal 0 v y) :=
      mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (by
        linarith [(summable_w_mul_pSeq w'.2).tsum_le_tsum
          (fun n ↦ mul_le_mul_of_nonneg_right (hw'_le n) (pSeq_pos n).le)
          (summable_w_mul_pSeq wStar.2)])) zero_le
    let fnStar : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (wStar.1 n * pSeq n) *
      ENNReal.ofReal ((2 * (KSeq n : ℝ))⁻¹ * ∑ j, gaussianPDFReal (atomPos n j) v y)
    let fn' : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (w'.1 n * pSeq n) *
      ENNReal.ofReal ((2 * (KSeq n : ℝ))⁻¹ * ∑ j, gaussianPDFReal (atomPos n j) v y)
    have hsum_split : (∑' n, fnStar n) ≤ (∑' n, fn' n) + fnStar n₀ := by
      calc (∑' n, fnStar n) ≤ ∑' n, (fn' n + if n = n₀ then fnStar n₀ else 0) :=
            tsum_le_tsum fun n ↦ by
              by_cases hn : n = n₀
              · subst hn; simp [fnStar]
              · have hwe : w'.1 n = wStar.1 n := by dsimp [w', deleteCoord]; exact ite_eq_right hn
                simp [fnStar, fn', hn, hwe]
        _ = (∑' n, fn' n) + fnStar n₀ := by rw [tsum_add, tsum_ite_eq]
    have hfn0_eq : fnStar n₀ = ENNReal.ofReal (∑ j : Fin (2 * KSeq n₀),
        q0 * gaussianPDFReal (atomPos n₀ j) v y) := by
      dsimp [fnStar, q0, ε]
      rw [← ENNReal.ofReal_mul (mul_nonneg hε_pos.le (pSeq_pos n₀).le)]
      congr 1; rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    change ENNReal.ofReal (1 - ∑' n, wStar.1 n * pSeq n) *
          ENNReal.ofReal (gaussianPDFReal 0 v y) + ∑' n, fnStar n ≤
        ENNReal.ofReal (1 - ∑' n, w'.1 n * pSeq n) *
          ENNReal.ofReal (gaussianPDFReal 0 v y) + ∑' n, fn' n +
          ENNReal.ofReal (∑ j : Fin (2 * KSeq n₀), q0 * gaussianPDFReal (atomPos n₀ j) v y)
    rw [← hfn0_eq, add_assoc (ENNReal.ofReal (1 - ∑' n, w'.1 n * pSeq n) * _) (∑' n, fn' n)]
    exact add_le_add hdir_le hsum_split
  have hpt : ∀ y, ENNReal.ofReal (ψCap M (awgnOutputPDF (ΦPhi wStar : Measure ℝ) snr y)) ≤
      ENNReal.ofReal (ψCap M (awgnOutputPDF (ΦPhi w' : Measure ℝ) snr y)) +
        ∑ j : Fin (2 * KSeq n₀), ENNReal.ofReal
          (ψCap M (q0 * gaussianPDFReal (atomPos n₀ j) v y)) := fun y ↦ by
    have h2 := (monotone_ψCap hM (hpdf_case2 y)).trans
      (ψCap_add_le hM (awgnOutputPDF_pos_of_pos (ΦPhi w' : Measure ℝ) hsnr y).le
        (Finset.sum_nonneg fun _ _ ↦ mul_nonneg hq0_pos.le (gaussianPDFReal_nonneg _ _ _)))
    have h3 := (add_le_add_right (ψCap_finset_sum_le hM _ _ fun _ _ ↦
      mul_nonneg hq0_pos.le (gaussianPDFReal_nonneg _ _ _)) _).trans' h2
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ ψCap_nonneg hM _,
      ← ENNReal.ofReal_add (ψCap_nonneg hM _) (Finset.sum_nonneg fun _ _ ↦ ψCap_nonneg hM _)]
    exact ENNReal.ofReal_le_ofReal h3
  have hm_w' : Measurable fun y ↦
      ENNReal.ofReal (ψCap M (awgnOutputPDF (ΦPhi w' : Measure ℝ) snr y)) :=
    ENNReal.measurable_ofReal.comp ((continuous_ψCap hM).comp
      (continuous_awgnOutputPDF_of_pos (ΦPhi w' : Measure ℝ) hsnr)).measurable
  have hm_at : ∀ j, Measurable fun y ↦
      ENNReal.ofReal (ψCap M (q0 * gaussianPDFReal (atomPos n₀ j) v y)) := fun _ ↦
    (ENNReal.continuous_ofReal.comp ((continuous_ψCap hM).comp (continuous_const.mul
      ((continuous_gaussianPDFReal_uncurry hτ).comp
        (continuous_const.prodMk continuous_id))))).measurable
  have hlint_le := lintegral_mono (μ := volume) hpt
  rw [hΨ_enn wStar, lintegral_add_left hm_w', hΨ_enn w',
    lintegral_finsetSum Finset.univ fun j _ ↦ hm_at j] at hlint_le
  have hsum_at : (∑ j : Fin (2 * KSeq n₀),
      ∫⁻ y, ENNReal.ofReal (ψCap M (q0 * gaussianPDFReal (atomPos n₀ j) v y)) ∂volume) =
      (2 * KSeq n₀) • ENNReal.ofReal (q0 * (-Real.log q0 + C₀)) := by
    dsimp [M, v]; rw [Finset.sum_congr rfl fun j _ ↦ hSingle q0 (atomPos n₀ j) hq0_pos hq0_le1,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have hq_nn : 0 ≤ q0 * (-Real.log q0 + C₀) := mul_nonneg hq0_pos.le
    (by linarith [Real.log_nonpos hq0_pos.le hq0_le1])
  rw [hsum_at, ← ENNReal.ofReal_nsmul, ← ENNReal.ofReal_add (by linarith [hΨ_pos w'])
    (nsmul_nonneg hq_nn _)] at hlint_le
  have hreal := (ENNReal.ofReal_le_ofReal_iff
    (add_nonneg (by linarith [hΨ_pos w']) (nsmul_nonneg hq_nn _))).mp hlint_le
  rw [nsmul_eq_mul] at hreal; push_cast at hreal
  have hmul : (2 * (KSeq n₀ : ℝ)) * q0 = ε * pSeq n₀ := mul_div_cancel₀ _ hK_pos.ne'
  have hlogq : Real.log q0 = Real.log (ε * pSeq n₀) - Real.log (2 * (KSeq n₀ : ℝ)) :=
    Real.log_div (mul_pos hε_pos (pSeq_pos n₀)).ne' hK_pos.ne'
  have hexp_eq : (2 * (KSeq n₀ : ℝ)) * (q0 * (-Real.log q0 + C₀)) =
      -(ε * pSeq n₀) * Real.log (ε * pSeq n₀) +
        ε * (pSeq n₀ * Real.log (2 * (KSeq n₀ : ℝ))) + ε * C₀ * pSeq n₀ := by
    calc (2 * (KSeq n₀ : ℝ)) * (q0 * (-Real.log q0 + C₀))
        = ((2 * (KSeq n₀ : ℝ)) * q0) * (-Real.log q0 + C₀) := by ring
      _ = _ := by rw [hmul, hlogq]; ring
  rw [hexp_eq] at hreal
  have hlog1 : -(ε * pSeq n₀) * Real.log (ε * pSeq n₀) ≤ 2 * Real.sqrt (pSeq n₀) :=
    (neg_mul_log_le_two_sqrt (mul_nonneg hε_pos.le (pSeq_pos n₀).le)).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
        (mul_le_of_le_one_left (pSeq_pos n₀).le hε_le1)) zero_le_two)
  have hlog2 : ε * (pSeq n₀ * Real.log (2 * (KSeq n₀ : ℝ))) ≤ ε * cSeq n₀ :=
    mul_le_mul_of_nonneg_left (KSeq_props n₀).2.2 hε_pos.le
  have hC_term : ε * C₀ * pSeq n₀ ≤ C₀ * pSeq n₀ := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ C₀) (pSeq_pos n₀).le]
  dsimp [cSeq] at hlog2; linarith

/-- Complementary sharpness construction at $\alpha = 1$ explaining why Lemma 6
(`\label{eq:alpha_mul_optimization}`, `ArXiv_Revision_v2.tex:580-607`, `arXiv:2604.10922v3`)
excludes $\alpha = 1$: for every $\mathrm{snr} > 0$, there exists a nonempty, weakly compact,
closed, convex set $S \subseteq \mathcal{P}(\mathbb{R})$ consisting entirely of symmetric purely
atomic probability measures such that $\sup_{P \in S} I_1(P; \mathrm{snr}) < \infty$, yet
$I_1(\cdot; \mathrm{snr})$ attains no maximum on $S$. (Requiring $\mathbb{E}_P[|\mathsf{X}|] <
\infty$ for all $P \in S$ forces a unique maximizer by
`existsUnique_maximizer_awgnAlphaMI_one_of_forall_moment_lt_top` with $k = 1$.) -/
theorem exists_weakly_compact_convex_sup_awgnAlphaMI_one_lt_top_no_maximizer {snr : ℝ}
    (hsnr : 0 < snr) :
    ∃ S : Set (ProbabilityMeasure ℝ),
      S.Nonempty ∧ IsCompact S ∧ IsClosed S ∧
      (∀ P₁ ∈ S, ∀ P₂ ∈ S, ∀ (a b : ℝ≥0∞) (hab : a + b = 1),
        ProbabilityMeasure.convexComb hab P₁ P₂ ∈ S) ∧
      (∀ P ∈ S, (P : Measure ℝ).map Neg.neg = (P : Measure ℝ) ∧
        (P : Measure ℝ).diffusePart = 0) ∧
      (⨆ P ∈ S, awgnAlphaMI 1 (P : Measure ℝ) snr) < ∞ ∧
      ¬ ∃ P₀ ∈ S, ∀ P ∈ S, awgnAlphaMI 1 (P : Measure ℝ) snr ≤
        awgnAlphaMI 1 (P₀ : Measure ℝ) snr := by
  have hW_closed : IsClosed WSet := by
    have h1 : IsClosed {w : ℕ → ℝ | ∀ n, 0 ≤ w n} := by
      rw [show {w : ℕ → ℝ | ∀ n, 0 ≤ w n} = ⋂ n, {w : ℕ → ℝ | 0 ≤ w n} by ext; simp]
      exact isClosed_iInter fun n ↦ isClosed_le continuous_const (continuous_apply n)
    have h2 : IsClosed {w : ℕ → ℝ | ∀ F : Finset ℕ, ∑ n ∈ F, w n ≤ 1} := by
      rw [show {w : ℕ → ℝ | ∀ F : Finset ℕ, ∑ n ∈ F, w n ≤ 1} =
          ⋂ F : Finset ℕ, {w : ℕ → ℝ | ∑ n ∈ F, w n ≤ 1} by ext; simp]
      exact isClosed_iInter fun F ↦
        isClosed_le (by fun_prop : Continuous fun w : ℕ → ℝ ↦ ∑ n ∈ F, w n) continuous_const
    exact h1.inter h2
  have hW_comp : IsCompact WSet :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hW_closed fun w hw n _ ↦
      ⟨hw.1 n, w_le_one hw n⟩
  have : CompactSpace WSet := isCompact_iff_compactSpace.mp hW_comp
  have hS_comp : IsCompact (Set.range ΦPhi) := isCompact_range continuous_ΦPhi
  obtain ⟨B, hB⟩ := awgnAlphaMI_ΦPhi_le hsnr
  have hsup_lt : (⨆ P ∈ Set.range ΦPhi, awgnAlphaMI 1 (P : Measure ℝ) snr) < ∞ :=
    (iSup₂_le fun P hP ↦ by obtain ⟨w, rfl⟩ := hP; exact hB w).trans_lt ENNReal.ofReal_lt_top
  refine ⟨Set.range ΦPhi, ⟨ΦPhi ⟨fun _ ↦ 0, ⟨fun _ ↦ le_rfl, fun _ ↦ by simp⟩⟩, ⟨_, rfl⟩⟩,
    hS_comp, hS_comp.isClosed, fun P₁ h₁ P₂ h₂ a b hab ↦ convex_range_ΦPhi h₁ h₂ a b hab,
    fun P hP ↦ by obtain ⟨w, rfl⟩ := hP; exact symm_atomic_ΦPhi w, hsup_lt, ?_⟩
  rintro ⟨P₀, ⟨wStar, rfl⟩, hmax⟩
  obtain ⟨C₀, hC₀_ge, hC₀_le, hΨ_eq, hSingle⟩ := awgnAlphaMI_one_ψCap_props hsnr
  let M : ℝ := (Real.sqrt (2 * Real.pi * snr⁻¹))⁻¹
  let Ψ : WSet → ℝ := fun w ↦ (awgnAlphaMI 1 (ΦPhi w : Measure ℝ) snr).toReal + C₀
  have hI_lt : ∀ w : WSet, awgnAlphaMI 1 (ΦPhi w : Measure ℝ) snr < ∞ :=
    fun w ↦ (hB w).trans_lt ENNReal.ofReal_lt_top
  have hΨ_pos : ∀ w, 1 ≤ Ψ w := fun w ↦ by dsimp [Ψ]; linarith [ENNReal.toReal_nonneg (a :=
    awgnAlphaMI 1 (ΦPhi w : Measure ℝ) snr)]
  have hΨ_enn : ∀ w, (∫⁻ y, ENNReal.ofReal (ψCap M (awgnOutputPDF (ΦPhi w : Measure ℝ) snr y))
      ∂volume) = ENNReal.ofReal (Ψ w) := fun w ↦ by
    have := hΨ_eq (ΦPhi w : Measure ℝ)
    rw [← this, ← ENNReal.ofReal_toReal (hI_lt w).ne,
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg (by linarith)]
  have hΨ_max : ∀ w : WSet, Ψ w ≤ Ψ wStar := fun w ↦ by
    dsimp [Ψ]; linarith [ENNReal.toReal_mono (hI_lt wStar).ne (hmax (ΦPhi w) ⟨w, rfl⟩)]
  have hsum_wStar := summable_of_sum_le wStar.2.1 wStar.2.2
  have htsum_le1 : (∑' n, wStar.1 n) ≤ 1 := Real.tsum_le_of_sum_le wStar.2.1 wStar.2.2
  rcases lt_or_eq_of_le htsum_le1 with hlt1 | heq1
  · let η : ℝ := 1 - ∑' n, wStar.1 n
    have hη : 0 < η := sub_pos.mpr hlt1
    obtain ⟨wN, hwN⟩ := perturb_ΦPhi_lower_bound hsnr hΨ_pos hΨ_enn wStar hη
      (by dsimp [η]; linarith) (by positivity : 0 < 5 * η)
    linarith [hΨ_max wN]
  · have h_ex : ∃ n₀ : ℕ, (2 : ℝ)⁻¹ ^ (n₀ + 2) < wStar.1 n₀ := by
      by_contra hnot; push Not at hnot
      have hle_half : (∑' n, wStar.1 n) ≤ 1 / 2 := by
        calc (∑' n, wStar.1 n) ≤ ∑' n, (2 : ℝ)⁻¹ ^ (n + 2) :=
              hsum_wStar.tsum_le_tsum hnot (summable_half_pow.comp_injective (add_left_injective 2))
          _ = (2 : ℝ)⁻¹ ^ 2 * ∑' n, (2 : ℝ)⁻¹ ^ n := by rw [← tsum_mul_left]; congr 1 with n; ring
          _ = 1 / 2 := by rw [tsum_half_pow]; norm_num
      linarith
    obtain ⟨n₀, hn₀⟩ := h_ex
    let ε : ℝ := wStar.1 n₀
    have hε : 0 < ε := lt_trans (by positivity) hn₀
    let w' : WSet := deleteCoord wStar n₀
    have hsum_w' : (∑' n, w'.1 n) + ε ≤ 1 := by
      have hsplit : (∑' n, w'.1 n) + ε = ∑' n, wStar.1 n := by
        have hadd : wStar.1 = fun n ↦ w'.1 n + if n = n₀ then ε else 0 := by
          ext n; dsimp [w', deleteCoord, ε]; split_ifs with hn <;> simp [hn]
        rw [hadd, (summable_of_sum_le w'.2.1 w'.2.2).tsum_add (hasSum_ite_eq n₀ ε).summable,
          tsum_ite_eq]
      linarith
    have hgap : (2 : ℝ)⁻¹ ^ (2 * n₀ + 3) < ε * (2 : ℝ)⁻¹ ^ (n₀ + 1) := by
      have heq : (2 : ℝ)⁻¹ ^ (n₀ + 2) * (2 : ℝ)⁻¹ ^ (n₀ + 1) = (2 : ℝ)⁻¹ ^ (2 * n₀ + 3) := by
        rw [← pow_add]; congr 1; omega
      rw [← heq]; exact mul_lt_mul_of_pos_right hn₀ (by positivity)
    have herr : 2 * Real.sqrt (pSeq n₀) + C₀ * pSeq n₀ ≤ 6 * (2 : ℝ)⁻¹ ^ (2 * n₀ + 10) := by
      have h1 := sqrt_pSeq_le n₀; have h2 := (pSeq_le_sqrt n₀).trans h1
      nlinarith [mul_le_mul_of_nonneg_right hC₀_le (pSeq_pos n₀).le]
    have h6 : 6 * (2 : ℝ)⁻¹ ^ (2 * n₀ + 10) < (2 : ℝ)⁻¹ ^ (2 * n₀ + 3) := by
      rw [show (2 * n₀ + 10 : ℕ) = (2 * n₀ + 3) + 7 by omega, pow_add]
      have hp : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (2 * n₀ + 3) := by positivity
      linarith [show 6 * (2 : ℝ)⁻¹ ^ 7 < 1 by norm_num]
    let Δ : ℝ := ε * (2 : ℝ)⁻¹ ^ (n₀ + 1) - (2 * Real.sqrt (pSeq n₀) + C₀ * pSeq n₀)
    have hΔ : 0 < Δ := by dsimp [Δ]; linarith
    have hub := upper_bound_delete_one hsnr hC₀_ge hΨ_pos hΨ_enn hSingle wStar n₀
    obtain ⟨wN, hwN⟩ := perturb_ΦPhi_lower_bound hsnr hΨ_pos hΨ_enn w' hε hsum_w'
      (by positivity : 0 < Δ / 2)
    change Ψ wStar ≤ Ψ w' + 10 * ε - Δ at hub
    linarith [hΨ_max wN]

end

end Papers.arxiv_2604_10922
