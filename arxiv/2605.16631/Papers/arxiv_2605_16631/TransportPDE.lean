module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Danilo Braghini, Eduardo S. Tognetti,
   Matthew M. Peet, "Static Output Feedback Stabilization of Linear Systems with Multiple
   Delays", arXiv:2605.16631 (v1), https://arxiv.org/abs/2605.16631v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_16631.PIEDefs
import Papers.arxiv_2605_16631.LyapunovStability
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Transport PDE Method of Characteristics for PIE Delay Channels

Rigorous weak/test-function method of characteristics for the pure-advection delay equation
$\partial_t \phi(t, s) = \tau^{-1} \partial_s \phi(t, s)$ on $L_2[-1, 0]$ used in the converse
direction of Lemma 3 in Braghini, Tognetti, and Peet (`arXiv:2605.16631v1`).

## Main declarations

- `Papers.arxiv_2605_16631.transport_char_eq`: recovers $\phi(t, s) = x(t + s\tau)$ for
  $t + s\tau \ge 0$ and $\phi(t, s) = \phi(0, s + t/\tau)$ for $t + s\tau \le 0$ from the
  $W^{1,2}_{\mathrm{loc}}$ integral advection law $\int_a^b \tau^{-1} f(r)\,dr = \phi(b) -
  \phi(a)$ with $\phi(t, s) = x(t) - \int_s^0 f(t, \theta)\, d\theta$.

## Source correspondence

- `Braghini_CDC2025_SOF_Sep7.tex`: converse direction of Lemma 3.
-/

namespace Papers.arxiv_2605_16631

open MeasureTheory Set Filter
open scoped InnerProductSpace Topology

private lemma unitMeasure_integral_eq {f : ℝ → ℝ} :
    (∫ s, f s ∂unitMeasure) = ∫ s in (-1 : ℝ)..0, f s := by
  rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 0), unitMeasure_def,
    unitIntervalNeg_def, MeasureTheory.integral_Icc_eq_integral_Ioc]

private noncomputable def bumpFn (a b : ℝ) : ℝ → ℝ :=
  fun t =>
    Real.smoothTransition ((t - a) / ((b - a) / 3)) *
      Real.smoothTransition ((b - t) / ((b - a) / 3))

private lemma bumpFn_contDiff {a b : ℝ} (n : ℕ∞) :
    ContDiff ℝ n (bumpFn a b) :=
  (Real.smoothTransition.contDiff.comp
      (((contDiff_id.sub contDiff_const).div_const _))).mul
    (Real.smoothTransition.contDiff.comp
      (((contDiff_const.sub contDiff_id).div_const _)))

private lemma bumpFn_zero_of_le_left {a b t : ℝ} (hab : a < b) (ht : t ≤ a) :
    bumpFn a b t = 0 := by
  dsimp only [bumpFn]
  have hδ : 0 < (b - a) / 3 := by linarith
  have hle : (t - a) / ((b - a) / 3) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
  rw [Real.smoothTransition.zero_of_nonpos hle, zero_mul]

private lemma bumpFn_zero_of_right_le {a b t : ℝ} (hab : a < b) (ht : b ≤ t) :
    bumpFn a b t = 0 := by
  dsimp only [bumpFn]
  have hδ : 0 < (b - a) / 3 := by linarith
  have hle : (b - t) / ((b - a) / 3) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
  rw [Real.smoothTransition.zero_of_nonpos hle, mul_zero]

private lemma bumpFn_pos_of_mem_Ioo {a b t : ℝ} (hab : a < b) (ht : t ∈ Set.Ioo a b) :
    0 < bumpFn a b t := by
  dsimp only [bumpFn]
  have hδ : 0 < (b - a) / 3 := by linarith
  exact mul_pos
    (Real.smoothTransition.pos_of_pos (div_pos (by linarith [ht.1]) hδ))
    (Real.smoothTransition.pos_of_pos (div_pos (by linarith [ht.2]) hδ))

private lemma bumpFn_shift {a b s shift : ℝ} :
    bumpFn (a + shift) (b + shift) (s + shift) = bumpFn a b s := by
  dsimp only [bumpFn]
  ring_nf

private lemma continuous_memLp_unit {g : ℝ → ℝ} (hg : Continuous g) :
    MemLp g 2 unitMeasure := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.continuousOn
  refine (memLp_const (max M 0)).mono' hg.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  exact (hM s hs).trans (le_max_left M 0)

private noncomputable def shiftTestLp (φ : ℝ → ℝ) (hφ : Continuous φ) (τ r : ℝ) :
    MeasureTheory.Lp ℝ 2 unitMeasure :=
  (continuous_memLp_unit (hφ.comp (continuous_id.add continuous_const))).toLp
    (fun s => φ (s + r / τ))

private lemma shiftTestLp_norm_le_of_ae_bound {g : ℝ → ℝ} (hg : MemLp g 2 unitMeasure)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ᵐ s ∂unitMeasure, ‖g s‖ ≤ C) :
    ‖hg.toLp g‖ ≤ C := by
  rw [Lp.norm_def, eLpNorm_congr_ae hg.coeFn_toLp]
  have hle := eLpNorm_le_of_ae_bound (p := 2) hg.aestronglyMeasurable hb
  have hfin : unitMeasure Set.univ ^ (ENNReal.toReal 2)⁻¹ * ENNReal.ofReal C ≠ ⊤ :=
    ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by simp) (measure_ne_top unitMeasure Set.univ))
      ENNReal.ofReal_ne_top
  refine le_trans (ENNReal.toReal_mono hfin hle) ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC, ← ENNReal.toReal_rpow]
  have huniv : unitMeasure Set.univ = 1 := by
    rw [unitMeasure_def, unitIntervalNeg_def]
    simp
  simp [huniv]

private lemma hasDerivAt_shiftTestLp (φ : ℝ → ℝ) (hφ : ContDiff ℝ 2 φ)
    {τ : ℝ} (hτ : 0 < τ) (r : ℝ) :
    HasDerivAt
      (shiftTestLp φ hφ.continuous τ)
      (shiftTestLp (fun u => τ⁻¹ * deriv φ u)
        (continuous_const.mul (hφ.continuous_deriv (by norm_num))) τ r)
      r := by
  have hdiff1 : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hcd1 : ContDiff ℝ 1 (deriv φ) :=
    ((contDiff_succ_iff_deriv (n := (1 : ℕ∞))).mp hφ).2.2
  have hdiff2 : Differentiable ℝ (deriv φ) := hcd1.differentiable (by norm_num)
  have hcont2 : Continuous (deriv (deriv φ)) :=
    ((contDiff_succ_iff_deriv (n := (0 : ℕ∞))).mp hcd1).2.2.continuous
  let K : Set ℝ := Set.Icc (-1 + r / τ - 1) (r / τ + 1)
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := K) hcont2.continuousOn
  set M : ℝ := max M₀ 0
  have hM : ∀ u ∈ K, ‖deriv (deriv φ) u‖ ≤ M := fun u hu => (hM₀ u hu).trans (le_max_left _ _)
  let D := shiftTestLp (fun u => τ⁻¹ * deriv φ u)
    (continuous_const.mul (hφ.continuous_deriv (by norm_num))) τ r
  have hpt : ∀ (s : ℝ), s ∈ Set.Icc (-1 : ℝ) 0 → ∀ (h : ℝ), |h| ≤ τ →
      |φ (s + (r + h) / τ) - φ (s + r / τ) - h * (τ⁻¹ * deriv φ (s + r / τ))| ≤
        (M / τ ^ 2) * h ^ 2 := by
    intro s hs h hh
    have hbase : s + r / τ ∈ K := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hmem : ∀ v ∈ Set.uIcc (0 : ℝ) h, s + (r + v) / τ ∈ K := by
      intro v hv
      have hv_abs : |v| ≤ τ := by
        rcases le_total 0 h with hh0 | hh0
        · rw [Set.uIcc_of_le hh0] at hv
          rw [abs_of_nonneg hv.1]
          exact le_trans hv.2 (le_trans (le_abs_self h) hh)
        · rw [Set.uIcc_of_ge hh0] at hv
          rw [abs_of_nonpos hv.2]
          have : -h ≤ |h| := neg_le_abs h
          linarith [hv.1]
      have hdiv : |v / τ| ≤ 1 := by
        rw [abs_div, abs_of_pos hτ, div_le_one hτ]
        exact hv_abs
      have hdv := abs_le.mp hdiv
      have hadd : s + (r + v) / τ = s + r / τ + v / τ := by ring
      rw [hadd]
      exact ⟨by linarith [hs.1, hdv.1], by linarith [hs.2, hdv.2]⟩
    let g : ℝ → ℝ := fun u => φ (s + (r + u) / τ) - u * (τ⁻¹ * deriv φ (s + r / τ))
    have hg_diff : ∀ v : ℝ, HasDerivAt g
        (τ⁻¹ * (deriv φ (s + (r + v) / τ) - deriv φ (s + r / τ))) v := by
      intro v
      have hlin : HasDerivAt (fun u => s + (r + u) / τ) τ⁻¹ v := by
        have h1 : (fun u => s + (r + u) / τ) = fun u => (s + r / τ) + τ⁻¹ * u := by
          ext u; ring
        rw [h1]
        simpa using ((hasDerivAt_id v).const_mul τ⁻¹).const_add (s + r / τ)
      have hφv : HasDerivAt (fun u => φ (s + (r + u) / τ))
          (deriv φ (s + (r + v) / τ) * τ⁻¹) v :=
        (hdiff1 (s + (r + v) / τ)).hasDerivAt.comp v hlin
      have hlin2 : HasDerivAt (fun u => u * (τ⁻¹ * deriv φ (s + r / τ)))
          (1 * (τ⁻¹ * deriv φ (s + r / τ))) v :=
        (hasDerivAt_id v).mul_const _
      convert hφv.sub hlin2 using 1
      ring
    have hbound : ∀ v ∈ Set.uIcc (0 : ℝ) h, ‖deriv g v‖ ≤ (M / τ ^ 2) * |h| := by
      intro v hv
      rw [(hg_diff v).deriv, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hτ]
      have hmv := (convex_Icc (-1 + r / τ - 1) (r / τ + 1)).norm_image_sub_le_of_norm_deriv_le
        (fun u _ => hdiff2 u) hM hbase (hmem v hv)
      have hsub : s + (r + v) / τ - (s + r / τ) = v / τ := by ring
      rw [hsub, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos hτ] at hmv
      have hv_le : |v| ≤ |h| := by
        rcases le_total 0 h with hh0 | hh0
        · rw [Set.uIcc_of_le hh0] at hv
          rw [abs_of_nonneg hv.1, abs_of_nonneg hh0]
          exact hv.2
        · rw [Set.uIcc_of_ge hh0] at hv
          rw [abs_of_nonpos hv.2, abs_of_nonpos hh0]
          linarith [hv.1]
      calc τ⁻¹ * |deriv φ (s + (r + v) / τ) - deriv φ (s + r / τ)|
          ≤ τ⁻¹ * (M * (|v| / τ)) := by gcongr
        _ ≤ τ⁻¹ * (M * (|h| / τ)) := by gcongr
        _ = (M / τ ^ 2) * |h| := by ring
    have hmv2 := (convex_uIcc (0 : ℝ) h).norm_image_sub_le_of_norm_deriv_le
      (fun v _ => (hg_diff v).differentiableAt) hbound Set.left_mem_uIcc Set.right_mem_uIcc
    have hg0 : g 0 = φ (s + r / τ) := by simp [g]
    have hgh : g h - g 0 =
        φ (s + (r + h) / τ) - φ (s + r / τ) - h * (τ⁻¹ * deriv φ (s + r / τ)) := by
      simp only [g, hg0]
      ring
    rw [hgh, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmv2
    calc |φ (s + (r + h) / τ) - φ (s + r / τ) - h * (τ⁻¹ * deriv φ (s + r / τ))|
        ≤ (M / τ ^ 2) * |h| * |h| := hmv2
      _ = (M / τ ^ 2) * h ^ 2 := by rw [mul_assoc, ← sq, sq_abs]
  have hnorm_bound : ∀ h : ℝ, |h| ≤ τ →
      ‖shiftTestLp φ hφ.continuous τ (r + h) - shiftTestLp φ hφ.continuous τ r - h • D‖ ≤
        (M / τ ^ 2) * h ^ 2 := by
    intro h hh
    let g_diff : ℝ → ℝ := fun s =>
      φ (s + (r + h) / τ) - φ (s + r / τ) - h * (τ⁻¹ * deriv φ (s + r / τ))
    have hm1 : MemLp (fun s => φ (s + (r + h) / τ)) 2 unitMeasure :=
      continuous_memLp_unit (hφ.continuous.comp (continuous_id.add continuous_const))
    have hm2 : MemLp (fun s => φ (s + r / τ)) 2 unitMeasure :=
      continuous_memLp_unit (hφ.continuous.comp (continuous_id.add continuous_const))
    have hm3 : MemLp (fun s => τ⁻¹ * deriv φ (s + r / τ)) 2 unitMeasure :=
      continuous_memLp_unit (continuous_const.mul
        ((hφ.continuous_deriv (by norm_num)).comp (continuous_id.add continuous_const)))
    have hm_diff : MemLp g_diff 2 unitMeasure := (hm1.sub hm2).sub (hm3.const_smul h)
    have heq_lp : shiftTestLp φ hφ.continuous τ (r + h) - shiftTestLp φ hφ.continuous τ r -
        h • D = hm_diff.toLp g_diff := by
      rw [Lp.ext_iff]
      filter_upwards [Lp.coeFn_sub (shiftTestLp φ hφ.continuous τ (r + h) -
          shiftTestLp φ hφ.continuous τ r) (h • D),
        Lp.coeFn_sub (shiftTestLp φ hφ.continuous τ (r + h)) (shiftTestLp φ hφ.continuous τ r),
        Lp.coeFn_smul h D, hm1.coeFn_toLp, hm2.coeFn_toLp, hm3.coeFn_toLp,
        hm_diff.coeFn_toLp] with s h1 h2 h3 ha hb hc hd
      dsimp only [shiftTestLp, D] at h1 h2 h3 ⊢
      rw [h1, Pi.sub_apply, h2, Pi.sub_apply, h3, Pi.smul_apply, smul_eq_mul, ha, hb, hc, hd]
    rw [heq_lp]
    refine shiftTestLp_norm_le_of_ae_bound hm_diff (by positivity) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    simpa [g_diff, Real.norm_eq_abs] using hpt s hs h hh
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  set C₀ : ℝ := M / τ ^ 2 + 1
  have hC₀ : 0 < C₀ := by positivity
  have hδ : 0 < min τ (c / C₀) := lt_min hτ (div_pos hc hC₀)
  refine Metric.eventually_nhds_iff.mpr ⟨min τ (c / C₀), hδ, fun {h} hh => ?_⟩
  rw [Real.dist_eq, sub_zero] at hh
  have hhτ : |h| ≤ τ := le_trans hh.le (min_le_left _ _)
  have hhc : |h| ≤ c / C₀ := le_trans hh.le (min_le_right _ _)
  have h1 := hnorm_bound h hhτ
  have hM_le : (M / τ ^ 2) * |h| ≤ C₀ * (c / C₀) :=
    mul_le_mul (by linarith) hhc (abs_nonneg _) hC₀.le
  have hC₀_cancel : C₀ * (c / C₀) = c := mul_div_cancel₀ c hC₀.ne'
  rw [Real.norm_eq_abs]
  calc ‖shiftTestLp φ hφ.continuous τ (r + h) - shiftTestLp φ hφ.continuous τ r - h • D‖
      ≤ (M / τ ^ 2) * h ^ 2 := h1
    _ = ((M / τ ^ 2) * |h|) * |h| := by rw [← sq_abs h]; ring
    _ ≤ c * |h| := mul_le_mul_of_nonneg_right (hM_le.trans_eq hC₀_cancel) (abs_nonneg h)

private lemma integrableOn_unit_ioc (f : MeasureTheory.Lp ℝ 2 unitMeasure) :
    IntegrableOn (f : ℝ → ℝ) (Set.Ioc (-1 : ℝ) 0) volume := by
  have hf1 : Integrable (f : ℝ → ℝ) unitMeasure := (Lp.memLp f).integrable one_le_two
  exact hf1.mono_measure (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl)

private lemma integrableOn_unit_icc (f : MeasureTheory.Lp ℝ 2 unitMeasure) :
    IntegrableOn (f : ℝ → ℝ) (Set.Icc (-1 : ℝ) 0) volume := by
  have hf1 : Integrable (f : ℝ → ℝ) unitMeasure := (Lp.memLp f).integrable one_le_two
  change Integrable (f : ℝ → ℝ) (volume.restrict (Set.Icc (-1 : ℝ) 0))
  rw [← unitIntervalNeg_def, ← unitMeasure_def]
  exact hf1

private lemma ibp_unit_char (φ : ℝ → ℝ) (hφ : ContDiff ℝ 2 φ) {τ : ℝ} (_hτ : 0 < τ)
    (c : ℝ) (f : MeasureTheory.Lp ℝ 2 unitMeasure) (r : ℝ) :
    (∫ s, (τ⁻¹ * deriv φ (s + r / τ)) *
        (c - ∫ θ in s..(0 : ℝ), (f : ℝ → ℝ) θ) ∂unitMeasure) +
      (∫ s, φ (s + r / τ) * (τ⁻¹ * (f : ℝ → ℝ) s) ∂unitMeasure) =
      τ⁻¹ * (φ (r / τ) * c -
        φ (-1 + r / τ) * (c - ∫ θ in (-1 : ℝ)..(0 : ℝ), (f : ℝ → ℝ) θ)) := by
  have hf_ioc := integrableOn_unit_ioc f
  have hdiff_φ : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hcont_dφ : Continuous (deriv φ) := hφ.continuous_deriv (by norm_num)
  let M_cont : Continuous (fun s => deriv φ (s + r / τ)) :=
    hcont_dφ.comp (continuous_id.add continuous_const)
  have hconst_int : (∫ s in (-1 : ℝ)..(0 : ℝ), deriv φ (s + r / τ) * c) =
      c * (φ (0 + r / τ) - φ (-1 + r / τ)) := by
    rw [intervalIntegral.integral_mul_const]
    have hftc : (∫ s in (-1 : ℝ)..(0 : ℝ), deriv φ (s + r / τ)) =
        φ (0 + r / τ) - φ (-1 + r / τ) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => φ (s + r / τ))
        (fun x _ => ?_) (M_cont.intervalIntegrable (-1) 0)
      have hlin : HasDerivAt (fun y => y + r / τ) 1 x := (hasDerivAt_id x).add_const (r / τ)
      convert (hdiff_φ (x + r / τ)).hasDerivAt.comp x hlin using 1
      · ext s; simp
      · ring
    rw [hftc]
    ring
  have hfubini : (∫ s in (-1 : ℝ)..(0 : ℝ),
      deriv φ (s + r / τ) * ∫ θ in s..(0 : ℝ), (f : ℝ → ℝ) θ) =
      ∫ θ in (-1 : ℝ)..(0 : ℝ), (f : ℝ → ℝ) θ * (φ (θ + r / τ) - φ (-1 + r / τ)) := by
    let F : ℝ → ℝ → ℝ := fun s θ => if s < θ then deriv φ (s + r / τ) * (f : ℝ → ℝ) θ else 0
    let μI : Measure ℝ := volume.restrict (Set.Ioc (-1 : ℝ) 0)
    have hF_meas : AEStronglyMeasurable (Function.uncurry F) (μI.prod μI) := by
      have hset : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} :=
        measurableSet_lt measurable_fst measurable_snd
      have hprod : AEStronglyMeasurable
          (fun p : ℝ × ℝ => deriv φ (p.1 + r / τ) * (f : ℝ → ℝ) p.2) (μI.prod μI) :=
        (M_cont.aestronglyMeasurable.comp_fst).mul hf_ioc.aestronglyMeasurable.comp_snd
      refine AEStronglyMeasurable.congr (hprod.indicator hset) (ae_of_all _ fun p => ?_)
      simp [F, Function.uncurry, Set.indicator]
    obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn M_cont.continuousOn
    have hF_int : Integrable (Function.uncurry F) (μI.prod μI) := by
      have hdom : Integrable (fun p : ℝ × ℝ => max M₁ 0 * |(f : ℝ → ℝ) p.2|) (μI.prod μI) := by
        have h1 : Integrable (fun _ : ℝ => max M₁ 0) μI := integrable_const _
        have h2 : Integrable (fun θ : ℝ => |(f : ℝ → ℝ) θ|) μI := hf_ioc.norm
        simpa [mul_assoc] using h1.mul_prod h2
      refine hdom.mono' hF_meas ?_
      have hae : ∀ᵐ p ∂(μI.prod μI), p ∈ Set.Ioc (-1 : ℝ) 0 ×ˢ Set.Ioc (-1 : ℝ) 0 := by
        rw [Measure.prod_restrict]
        exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
      filter_upwards [hae] with p hp
      have hp1 : p.1 ∈ Set.Icc (-1 : ℝ) 0 := Set.Ioc_subset_Icc_self hp.1
      dsimp only [Function.uncurry, F]
      split_ifs
      · rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right
          ((hM₁ p.1 hp1).trans (le_max_left _ _)) (abs_nonneg _)
      · simp [mul_nonneg (le_max_right M₁ 0) (abs_nonneg _)]
    have hswap := MeasureTheory.integral_integral_swap hF_int
    have hL : (∫ s, ∫ θ, F s θ ∂μI ∂μI) =
        ∫ s in (-1 : ℝ)..(0 : ℝ), deriv φ (s + r / τ) * ∫ θ in s..(0 : ℝ), (f : ℝ → ℝ) θ := by
      rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 0)]
      refine setIntegral_congr_ae measurableSet_Ioc ?_
      filter_upwards with s hs
      have hset : Set.Ioc (-1 : ℝ) 0 ∩ Set.Ioi s = Set.Ioc s 0 := by
        ext θ; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioi]; constructor
        · intro h; exact ⟨h.2, h.1.2⟩
        · intro h; exact ⟨⟨lt_trans hs.1 h.1, h.2⟩, h.1⟩
      have hind : (∫ θ, F s θ ∂μI) =
          ∫ θ in Set.Ioc (-1 : ℝ) 0, Set.indicator (Set.Ioi s)
            (fun θ => deriv φ (s + r / τ) * (f : ℝ → ℝ) θ) θ := by
        refine setIntegral_congr_ae measurableSet_Ioc ?_
        filter_upwards with θ _
        simp [F, Set.indicator, Set.mem_Ioi]
      rw [hind, setIntegral_indicator measurableSet_Ioi, hset,
        ← intervalIntegral.integral_of_le hs.2, intervalIntegral.integral_const_mul]
    have hR : (∫ θ, ∫ s, F s θ ∂μI ∂μI) =
        ∫ θ in (-1 : ℝ)..(0 : ℝ), (f : ℝ → ℝ) θ * (φ (θ + r / τ) - φ (-1 + r / τ)) := by
      rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 0)]
      refine setIntegral_congr_ae measurableSet_Ioc ?_
      filter_upwards with θ hθ
      have hset : Set.Ioc (-1 : ℝ) 0 ∩ Set.Iio θ = Set.Ioo (-1 : ℝ) θ := by
        ext s; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iio, Set.mem_Ioo]; constructor
        · intro h; exact ⟨h.1.1, h.2⟩
        · intro h; exact ⟨⟨h.1, h.2.le.trans hθ.2⟩, h.2⟩
      have hind : (∫ s, F s θ ∂μI) =
          ∫ s in Set.Ioc (-1 : ℝ) 0, Set.indicator (Set.Iio θ)
            (fun s => deriv φ (s + r / τ) * (f : ℝ → ℝ) θ) s := by
        refine setIntegral_congr_ae measurableSet_Ioc ?_
        filter_upwards with s _
        simp [F, Set.indicator, Set.mem_Iio]
      rw [hind, setIntegral_indicator measurableSet_Iio, hset,
        MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le hθ.1.le, intervalIntegral.integral_mul_const]
      have hftc : (∫ s in (-1 : ℝ)..θ, deriv φ (s + r / τ)) = φ (θ + r / τ) - φ (-1 + r / τ) := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => φ (s + r / τ))
          (fun x _ => ?_) (M_cont.intervalIntegrable (-1) θ)
        have hlin : HasDerivAt (fun y => y + r / τ) 1 x := (hasDerivAt_id x).add_const (r / τ)
        convert (hdiff_φ (x + r / τ)).hasDerivAt.comp x hlin using 1
        · ext s; simp
        · ring
      rw [hftc, mul_comm]
    linarith [hswap]
  have hsplit : (∫ s, (τ⁻¹ * deriv φ (s + r / τ)) *
      (c - ∫ θ in s..(0 : ℝ), (f : ℝ → ℝ) θ) ∂unitMeasure) =
      τ⁻¹ * ((∫ s in (-1 : ℝ)..(0 : ℝ), deriv φ (s + r / τ) * c) -
        (∫ s in (-1 : ℝ)..(0 : ℝ), deriv φ (s + r / τ) * ∫ θ in s..(0 : ℝ), (f : ℝ → ℝ) θ)) := by
    rw [unitMeasure_integral_eq]
    have h1 : IntervalIntegrable (fun s => deriv φ (s + r / τ) * c) volume (-1) 0 :=
      (M_cont.mul continuous_const).intervalIntegrable _ _
    have h2 : IntervalIntegrable
        (fun s => deriv φ (s + r / τ) * ∫ θ in s..(0 : ℝ), (f : ℝ → ℝ) θ) volume (-1) 0 := by
      have hprim : ContinuousOn (fun s => ∫ θ in s..(0 : ℝ), (f : ℝ → ℝ) θ)
          (Set.Icc (-1 : ℝ) 0) := by
        have hint : IntegrableOn (f : ℝ → ℝ) (Set.uIcc (-1 : ℝ) 0) volume := by
          rw [Set.uIcc_of_le (by norm_num)]
          exact integrableOn_unit_icc f
        have hprim0 := intervalIntegral.continuousOn_primitive_interval_left hint
        rwa [Set.uIcc_of_le (by norm_num)] at hprim0
      exact ((M_cont.continuousOn).mul hprim).intervalIntegrable_of_Icc (by norm_num)
    have heq : (fun s => (τ⁻¹ * deriv φ (s + r / τ)) *
        (c - ∫ θ in s..(0 : ℝ), (f : ℝ → ℝ) θ)) =
        fun s => τ⁻¹ * (deriv φ (s + r / τ) * c -
          deriv φ (s + r / τ) * ∫ θ in s..(0 : ℝ), (f : ℝ → ℝ) θ) := by
      ext s; ring
    rw [heq, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub h1 h2]
  have hf_term : (∫ s, φ (s + r / τ) * (τ⁻¹ * (f : ℝ → ℝ) s) ∂unitMeasure) =
      τ⁻¹ * ∫ θ in (-1 : ℝ)..(0 : ℝ), (f : ℝ → ℝ) θ * φ (θ + r / τ) := by
    rw [unitMeasure_integral_eq, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => by ring
  have hsub_int : (∫ θ in (-1 : ℝ)..(0 : ℝ), (f : ℝ → ℝ) θ * φ (θ + r / τ)) -
      (∫ θ in (-1 : ℝ)..(0 : ℝ), (f : ℝ → ℝ) θ * (φ (θ + r / τ) - φ (-1 + r / τ))) =
      φ (-1 + r / τ) * ∫ θ in (-1 : ℝ)..(0 : ℝ), (f : ℝ → ℝ) θ := by
    have hi1 : IntervalIntegrable (fun θ => (f : ℝ → ℝ) θ * φ (θ + r / τ)) volume (-1) 0 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
      obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (hφ.continuous.comp (continuous_id.add continuous_const)).continuousOn
      refine (hf_ioc.norm.const_mul (max M₂ 0)).mono' ?_ ?_
      · exact hf_ioc.aestronglyMeasurable.mul
          ((hφ.continuous.comp (continuous_id.add continuous_const)).aestronglyMeasurable)
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
        rw [Real.norm_eq_abs, abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right
          ((hM₂ θ (Set.Ioc_subset_Icc_self hθ)).trans (le_max_left _ _)) (abs_nonneg _)
    have hi2 : IntervalIntegrable
        (fun θ => (f : ℝ → ℝ) θ * (φ (θ + r / τ) - φ (-1 + r / τ))) volume (-1) 0 := by
      have hi3 : IntervalIntegrable (fun θ => (f : ℝ → ℝ) θ * φ (-1 + r / τ)) volume (-1) 0 := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
        exact hf_ioc.mul_const _
      exact (hi1.sub hi3).congr (fun θ _ => by ring)
    rw [← intervalIntegral.integral_sub hi1 hi2]
    have hfun : (fun θ => (f : ℝ → ℝ) θ * φ (θ + r / τ) -
        (f : ℝ → ℝ) θ * (φ (θ + r / τ) - φ (-1 + r / τ))) =
        fun θ => φ (-1 + r / τ) * (f : ℝ → ℝ) θ := by
      ext θ; ring
    rw [hfun, intervalIntegral.integral_const_mul]
  rw [hsplit, hconst_int, hfubini, hf_term]
  have hring : τ⁻¹ * (c * (φ (0 + r / τ) - φ (-1 + r / τ)) -
      ∫ θ in (-1 : ℝ)..(0 : ℝ), (f : ℝ → ℝ) θ * (φ (θ + r / τ) - φ (-1 + r / τ))) +
      τ⁻¹ * ∫ θ in (-1 : ℝ)..(0 : ℝ), (f : ℝ → ℝ) θ * φ (θ + r / τ) =
      τ⁻¹ * (φ (r / τ) * c - φ (-1 + r / τ) * c +
        ((∫ θ in (-1 : ℝ)..(0 : ℝ), (f : ℝ → ℝ) θ * φ (θ + r / τ)) -
          ∫ θ in (-1 : ℝ)..(0 : ℝ), (f : ℝ → ℝ) θ * (φ (θ + r / τ) - φ (-1 + r / τ)))) := by
    simp only [zero_add]; ring
  rw [hring, hsub_int]
  ring

private lemma eqOn_Icc_of_integral_bump_eq_zero {c d : ℝ} (hcd : c < d)
    (hc : -1 ≤ c) (hd : d ≤ 0) {w : ℝ → ℝ} (hw : ContinuousOn w (Set.Icc c d))
    (hint : ∀ a b : ℝ, c < a → a < b → b < d →
      ∫ s in (-1 : ℝ)..(0 : ℝ), bumpFn a b s * w s = 0) :
    ∀ s ∈ Set.Icc c d, w s = 0 := by
  have hIoo : ∀ s ∈ Set.Ioo c d, w s = 0 := by
    intro s hs
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hnhd : ∀ᶠ y in 𝓝 s, w y < 0 :=
        (hw.continuousAt (Icc_mem_nhds hs.1 hs.2)).eventually (Iio_mem_nhds hlt)
      obtain ⟨ε, hε, hε_ball⟩ := Metric.eventually_nhds_iff.mp hnhd
      let δ := min (ε / 2) (min ((s - c) / 2) ((d - s) / 2))
      have hδ : 0 < δ := lt_min (by linarith) (lt_min (by linarith [hs.1]) (by linarith [hs.2]))
      let a := s - δ
      let b := s + δ
      have hca : c < a := by
        have : δ ≤ (s - c) / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
        linarith [hs.1]
      have hbd : b < d := by
        have : δ ≤ (d - s) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
        linarith [hs.2]
      have hab : a < b := by dsimp only [a, b]; linarith
      have hneg_on : ∀ y ∈ Set.Ioo a b, bumpFn a b y * w y < 0 := by
        intro y hy
        have hδ_ε : δ ≤ ε / 2 := min_le_left _ _
        have hy_dist : dist y s < ε := by
          rw [Real.dist_eq, abs_lt]
          exact ⟨by dsimp only [a] at hy; linarith [hy.1], by dsimp only [b] at hy; linarith [hy.2]⟩
        exact mul_neg_of_pos_of_neg (bumpFn_pos_of_mem_Ioo hab hy) (hε_ball hy_dist)
      have hint0 := hint a b hca hab hbd
      have hpos : ∫ y in (-1 : ℝ)..(0 : ℝ), bumpFn a b y * w y < 0 := by
        have hle_a : -1 ≤ a := by linarith
        have hle_b : b ≤ 0 := by linarith
        have hi1 : IntervalIntegrable (fun y => bumpFn a b y * w y) volume (-1) a := by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle_a]
          refine integrableOn_zero.congr_fun (fun y hy => ?_) measurableSet_Ioc
          rw [bumpFn_zero_of_le_left hab (Set.mem_Ioc.mp hy).2, zero_mul]
        have hi2 : IntervalIntegrable (fun y => bumpFn a b y * w y) volume a b :=
          (((bumpFn_contDiff 0).continuous.continuousOn).mul
            (hw.mono (Set.Icc_subset_Icc hca.le hbd.le))).intervalIntegrable_of_Icc hab.le
        have hi3 : IntervalIntegrable (fun y => bumpFn a b y * w y) volume b 0 := by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle_b]
          refine integrableOn_zero.congr_fun (fun y hy => ?_) measurableSet_Ioc
          rw [bumpFn_zero_of_right_le hab (Set.mem_Ioc.mp hy).1.le, zero_mul]
        have hz1 : ∫ y in (-1 : ℝ)..a, bumpFn a b y * w y = 0 := by
          rw [intervalIntegral.integral_of_le hle_a]
          refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
          rw [bumpFn_zero_of_le_left hab hy.2, zero_mul]
        have hz3 : ∫ y in b..(0 : ℝ), bumpFn a b y * w y = 0 := by
          rw [intervalIntegral.integral_of_le hle_b]
          refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
          rw [bumpFn_zero_of_right_le hab hy.1.le, zero_mul]
        rw [← intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3,
          ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, hz1, hz3, zero_add, add_zero]
        have hneg_neg : 0 < ∫ y in a..b, -(bumpFn a b y * w y) :=
          intervalIntegral.intervalIntegral_pos_of_pos_on
            ((((bumpFn_contDiff 0).continuous.continuousOn).mul
              (hw.mono (Set.Icc_subset_Icc hca.le hbd.le))).neg.intervalIntegrable_of_Icc hab.le)
            (fun y hy => neg_pos.mpr (hneg_on y hy)) hab
        rw [intervalIntegral.integral_neg] at hneg_neg
        linarith
      linarith
    · have hnhd : ∀ᶠ y in 𝓝 s, 0 < w y :=
        (hw.continuousAt (Icc_mem_nhds hs.1 hs.2)).eventually (Ioi_mem_nhds hgt)
      obtain ⟨ε, hε, hε_ball⟩ := Metric.eventually_nhds_iff.mp hnhd
      let δ := min (ε / 2) (min ((s - c) / 2) ((d - s) / 2))
      have hδ : 0 < δ := lt_min (by linarith) (lt_min (by linarith [hs.1]) (by linarith [hs.2]))
      let a := s - δ
      let b := s + δ
      have hca : c < a := by
        have : δ ≤ (s - c) / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
        linarith [hs.1]
      have hbd : b < d := by
        have : δ ≤ (d - s) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
        linarith [hs.2]
      have hab : a < b := by dsimp only [a, b]; linarith
      have hpos_on : ∀ y ∈ Set.Ioo a b, 0 < bumpFn a b y * w y := by
        intro y hy
        have hδ_ε : δ ≤ ε / 2 := min_le_left _ _
        have hy_dist : dist y s < ε := by
          rw [Real.dist_eq, abs_lt]
          exact ⟨by dsimp only [a] at hy; linarith [hy.1], by dsimp only [b] at hy; linarith [hy.2]⟩
        exact mul_pos (bumpFn_pos_of_mem_Ioo hab hy) (hε_ball hy_dist)
      have hint0 := hint a b hca hab hbd
      have hpos : 0 < ∫ y in (-1 : ℝ)..(0 : ℝ), bumpFn a b y * w y := by
        have hle_a : -1 ≤ a := by linarith
        have hle_b : b ≤ 0 := by linarith
        have hi1 : IntervalIntegrable (fun y => bumpFn a b y * w y) volume (-1) a := by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle_a]
          refine integrableOn_zero.congr_fun (fun y hy => ?_) measurableSet_Ioc
          rw [bumpFn_zero_of_le_left hab (Set.mem_Ioc.mp hy).2, zero_mul]
        have hi2 : IntervalIntegrable (fun y => bumpFn a b y * w y) volume a b :=
          (((bumpFn_contDiff 0).continuous.continuousOn).mul
            (hw.mono (Set.Icc_subset_Icc hca.le hbd.le))).intervalIntegrable_of_Icc hab.le
        have hi3 : IntervalIntegrable (fun y => bumpFn a b y * w y) volume b 0 := by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle_b]
          refine integrableOn_zero.congr_fun (fun y hy => ?_) measurableSet_Ioc
          rw [bumpFn_zero_of_right_le hab (Set.mem_Ioc.mp hy).1.le, zero_mul]
        have hz1 : ∫ y in (-1 : ℝ)..a, bumpFn a b y * w y = 0 := by
          rw [intervalIntegral.integral_of_le hle_a]
          refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
          rw [bumpFn_zero_of_le_left hab hy.2, zero_mul]
        have hz3 : ∫ y in b..(0 : ℝ), bumpFn a b y * w y = 0 := by
          rw [intervalIntegral.integral_of_le hle_b]
          refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
          rw [bumpFn_zero_of_right_le hab hy.1.le, zero_mul]
        rw [← intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3,
          ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, hz1, hz3, zero_add, add_zero]
        exact intervalIntegral.intervalIntegral_pos_of_pos_on hi2 hpos_on hab
      linarith
  intro s hs
  have hmem_cl : s ∈ closure (Set.Ioo c d) := by
    rw [closure_Ioo hcd.ne]
    exact hs
  have hne : (𝓝[Set.Ioo c d] s).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hmem_cl
  have ht1 : Tendsto w (𝓝[Set.Ioo c d] s) (𝓝 (w s)) :=
    (hw s hs).mono_left (nhdsWithin_mono _ Set.Ioo_subset_Icc_self)
  have ht2 : Tendsto w (𝓝[Set.Ioo c d] s) (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun y hy => (hIoo y hy).symm)
  exact tendsto_nhds_unique ht1 ht2

public section

/-- Method of characteristics for the 1D transport equation $\partial_t \phi(t, \cdot) =
\tau^{-1} f(t, \cdot)$ in $L_2[-1, 0]$ where $\phi(t, s) = x(t) - \int_s^0 f(t, \theta)\, d\theta$:
for all $t \ge 0$ and $s \in [-1, 0]$, $\phi(t, s) = x(t + s\tau)$ when $t + s\tau \ge 0$ and
$\phi(t, s) = \phi(0, s + t/\tau)$ when $t + s\tau \le 0$. -/
theorem transport_char_eq {τ : ℝ} (hτ : 0 < τ)
    (x : ℝ → ℝ) (hx : ContinuousOn x (Set.Ici 0))
    (f φ_Lp : ℝ → MeasureTheory.Lp ℝ 2 unitMeasure)
    (hφ : ∀ t : ℝ, 0 ≤ t →
      φ_Lp t =ᵐ[unitMeasure] fun s => x t - ∫ θ in s..(0 : ℝ), (f t : ℝ → ℝ) θ)
    (hf_mem : ∀ T_end : ℝ, 0 ≤ T_end → MemLp f 2 (volume.restrict (Set.Icc 0 T_end)))
    (hflp : ∀ a b : ℝ, 0 ≤ a → a ≤ b → ∫ r in a..b, τ⁻¹ • f r = φ_Lp b - φ_Lp a) :
    ∀ t : ℝ, 0 ≤ t → ∀ s ∈ Set.Icc (-1 : ℝ) 0,
      (0 ≤ t + s * τ →
        x t - ∫ θ in s..(0 : ℝ), (f t : ℝ → ℝ) θ = x (t + s * τ)) ∧
      (t + s * τ ≤ 0 →
        x t - ∫ θ in s..(0 : ℝ), (f t : ℝ → ℝ) θ =
          x 0 - ∫ θ in (s + t / τ)..(0 : ℝ), (f 0 : ℝ → ℝ) θ) := by
  let φ : ℝ → ℝ → ℝ := fun r s => x r - ∫ θ in s..(0 : ℝ), (f r : ℝ → ℝ) θ
  have hφ_cont : ∀ r : ℝ, ContinuousOn (φ r) (Set.Icc (-1 : ℝ) 0) := by
    intro r
    have hint : IntegrableOn (f r : ℝ → ℝ) (Set.uIcc (-1 : ℝ) 0) volume := by
      rw [Set.uIcc_of_le (by norm_num)]
      exact integrableOn_unit_icc (f r)
    have hprim : ContinuousOn (fun s => ∫ θ in s..(0 : ℝ), (f r : ℝ → ℝ) θ)
        (Set.Icc (-1 : ℝ) 0) := by
      have hprim0 := intervalIntegral.continuousOn_primitive_interval_left hint
      rwa [Set.uIcc_of_le (by norm_num)] at hprim0
    exact continuousOn_const.sub hprim
  have hH_ftc : ∀ (η : ℝ → ℝ) (hη : ContDiff ℝ 3 η) {a' b' : ℝ} (ha' : 0 ≤ a') (hab' : a' ≤ b'),
      (∫ s, η (s + b' / τ) * φ b' s ∂unitMeasure) -
          (∫ s, η (s + a' / τ) * φ a' s ∂unitMeasure) =
        ∫ r in a'..b', τ⁻¹ * (η (r / τ) * x r - η (-1 + r / τ) * φ r (-1)) := by
    intro η hη a' b' ha' hab'
    have hη2 : ContDiff ℝ 2 η := hη.of_le (by norm_num)
    have hdη_cd : ContDiff ℝ 2 (fun w => τ⁻¹ * deriv η w) := by
      have h1 : ContDiff ℝ 2 (deriv η) := ((contDiff_succ_iff_deriv (n := (2 : ℕ∞))).mp hη).2.2
      exact contDiff_const.mul h1
    let ψ : ℝ → MeasureTheory.Lp ℝ 2 unitMeasure := shiftTestLp η hη.continuous τ
    let ψ' : ℝ → MeasureTheory.Lp ℝ 2 unitMeasure :=
      shiftTestLp (fun u => τ⁻¹ * deriv η u) hdη_cd.continuous τ
    have hψ_deriv : ∀ r : ℝ, HasDerivAt ψ (ψ' r) r := fun r =>
      hasDerivAt_shiftTestLp η hη2 hτ r
    have hψ'_cont : Continuous ψ' := by
      rw [continuous_iff_continuousAt]
      intro r
      exact (hasDerivAt_shiftTestLp (fun u => τ⁻¹ * deriv η u) hdη_cd hτ r).continuousAt
    have hψ_int : IntervalIntegrable ψ' volume a' b' := hψ'_cont.intervalIntegrable a' b'
    have hψ_ftc : ∀ p q : ℝ, a' ≤ p → p ≤ q → q ≤ b' → ∫ r in p..q, ψ' r = ψ q - ψ p :=
      fun p q _ _ _ => intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun r _ => hψ_deriv r) (hψ'_cont.intervalIntegrable p q)
    have hb' : 0 ≤ b' := le_trans ha' hab'
    have hf_int : IntervalIntegrable (fun r => τ⁻¹ • f r) volume a' b' := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab']
      have hmem : MemLp (fun r => τ⁻¹ • f r) 2 (volume.restrict (Set.Icc 0 b')) :=
        (hf_mem b' hb').const_smul τ⁻¹
      exact (hmem.integrable one_le_two).mono_measure
        (Measure.restrict_mono (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_left ha'))
          le_rfl)
    have hf_ftc : ∀ p q : ℝ, a' ≤ p → p ≤ q → q ≤ b' →
        ∫ r in p..q, τ⁻¹ • f r = φ_Lp q - φ_Lp p := fun p q hp hpq _ =>
      hflp p q (le_trans ha' hp) hpq
    have hibp := bochner_bilinear_ibp (innerSL ℝ) hab' ψ ψ' φ_Lp (fun r => τ⁻¹ • f r)
      hψ_int hf_int hψ_ftc hf_ftc
    have h_eq : ∀ u : ℝ, 0 ≤ u →
        ⟪ψ u, φ_Lp u⟫_ℝ = ∫ s, η (s + u / τ) * φ u s ∂unitMeasure := by
      intro u hu
      rw [MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      have hψ_ae : (ψ u : ℝ → ℝ) =ᵐ[unitMeasure] fun s => η (s + u / τ) :=
        (continuous_memLp_unit (hη.continuous.comp (continuous_id.add continuous_const))).coeFn_toLp
      filter_upwards [hψ_ae, hφ u hu] with s hs1 hs2
      rw [hs1, hs2, RCLike.inner_apply, conj_trivial]
      ring
    have h_val : ∀ r : ℝ, 0 ≤ r →
        ⟪ψ' r, φ_Lp r⟫_ℝ + ⟪ψ r, τ⁻¹ • f r⟫_ℝ =
          τ⁻¹ * (η (r / τ) * x r - η (-1 + r / τ) * φ r (-1)) := by
      intro r hr
      rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
      have h1 : (∫ s, ⟪(ψ' r : ℝ → ℝ) s, (φ_Lp r : ℝ → ℝ) s⟫_ℝ ∂unitMeasure) =
          ∫ s, (τ⁻¹ * deriv η (s + r / τ)) * φ r s ∂unitMeasure := by
        refine integral_congr_ae ?_
        have hψ'_ae : (ψ' r : ℝ → ℝ) =ᵐ[unitMeasure] fun s => τ⁻¹ * deriv η (s + r / τ) :=
          (continuous_memLp_unit (hdη_cd.continuous.comp
            (continuous_id.add continuous_const))).coeFn_toLp
        filter_upwards [hψ'_ae, hφ r hr] with s hs1 hs2
        rw [hs1, hs2, RCLike.inner_apply, conj_trivial]
        ring
      have h2 : (∫ s, ⟪(ψ r : ℝ → ℝ) s, ((τ⁻¹ • f r : MeasureTheory.Lp ℝ 2 unitMeasure) :
            ℝ → ℝ) s⟫_ℝ ∂unitMeasure) =
          ∫ s, η (s + r / τ) * (τ⁻¹ * (f r : ℝ → ℝ) s) ∂unitMeasure := by
        refine integral_congr_ae ?_
        have hψ_ae : (ψ r : ℝ → ℝ) =ᵐ[unitMeasure] fun s => η (s + r / τ) :=
          (continuous_memLp_unit
            (hη.continuous.comp (continuous_id.add continuous_const))).coeFn_toLp
        filter_upwards [hψ_ae, Lp.coeFn_smul τ⁻¹ (f r)] with s hs1 hs2
        rw [hs1, hs2, Pi.smul_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial]
        ring
      rw [h1, h2]
      exact ibp_unit_char η hη2 hτ (x r) (f r) r
    change ⟪ψ b', φ_Lp b'⟫_ℝ - ⟪ψ a', φ_Lp a'⟫_ℝ =
        ∫ r in a'..b', (⟪ψ' r, φ_Lp r⟫_ℝ + ⟪ψ r, τ⁻¹ • f r⟫_ℝ) at hibp
    rw [h_eq b' hb', h_eq a' ha'] at hibp
    rw [hibp]
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [Set.uIcc_of_le hab'] at hr
    exact h_val r (le_trans ha' hr.1)
  have hge_aux : ∀ (t₀ r : ℝ), 0 ≤ t₀ → t₀ ≤ r → r ≤ t₀ + τ →
      ∀ a b : ℝ, t₀ / τ < a → a < b → b < r / τ →
        ∫ s in (-1 : ℝ)..(0 : ℝ), bumpFn a b (s + r / τ) * (φ r s - x (r + s * τ)) = 0 := by
    intro t₀ r ht₀ htr hrt a b hta hab hbr
    let η := bumpFn a b
    let H : ℝ → ℝ := fun u => ∫ s, η (s + u / τ) * φ u s ∂unitMeasure
    have hH_t₀ : H t₀ = 0 := by
      dsimp only [H]
      rw [unitMeasure_integral_eq, intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 0)]
      refine setIntegral_eq_zero_of_forall_eq_zero fun s hs => ?_
      have hzero : η (s + t₀ / τ) = 0 := bumpFn_zero_of_le_left hab (by linarith [hs.2])
      rw [hzero, zero_mul]
    have hftc : H r = ∫ u in t₀..r, τ⁻¹ * (η (u / τ) * x u) := by
      have h1 := hH_ftc η (bumpFn_contDiff 3) ht₀ htr
      have hcongr :
          (∫ u in t₀..r, τ⁻¹ * (η (u / τ) * x u - η (-1 + u / τ) * φ u (-1))) =
            ∫ u in t₀..r, τ⁻¹ * (η (u / τ) * x u) := by
        refine intervalIntegral.integral_congr fun u hu => ?_
        rw [Set.uIcc_of_le htr] at hu
        have hzero : η (-1 + u / τ) = 0 := by
          apply bumpFn_zero_of_le_left hab
          have : u / τ ≤ (t₀ + τ) / τ := div_le_div_of_nonneg_right (le_trans hu.2 hrt) hτ.le
          have : -1 + u / τ ≤ t₀ / τ := by
            calc -1 + u / τ ≤ -1 + (t₀ + τ) / τ := by linarith
              _ = t₀ / τ := by field_simp [hτ.ne']; ring
          linarith
        rw [hzero, zero_mul, sub_zero]
      change H r - H t₀ = _ at h1
      rw [hH_t₀, sub_zero, hcongr] at h1
      exact h1
    have hcov : (∫ u in t₀..r, τ⁻¹ * (η (u / τ) * x u)) =
        ∫ s in (-1 : ℝ)..(0 : ℝ), η (s + r / τ) * x (r + s * τ) := by
      have hshift : (∫ u in t₀..r, τ⁻¹ * (η (u / τ) * x u)) =
          ∫ s in ((t₀ - r) / τ)..(0 : ℝ), η (s + r / τ) * x (r + s * τ) := by
        have h1 : (∫ s in ((t₀ - r) / τ)..(0 : ℝ), η (s + r / τ) * x (r + s * τ)) =
            ∫ s in ((t₀ - r) / τ)..(0 : ℝ), η ((τ * s + r) / τ) * x (τ * s + r) := by
          refine intervalIntegral.integral_congr fun s _ => ?_
          have heq1 : s + r / τ = (τ * s + r) / τ := by field_simp [hτ.ne']
          rw [heq1, mul_comm s τ, add_comm r (τ * s)]
        rw [h1]
        have hcomp := intervalIntegral.integral_comp_mul_add
          (fun u => η (u / τ) * x u) hτ.ne' r (a := (t₀ - r) / τ) (b := 0)
        have ha_eq : τ * ((t₀ - r) / τ) + r = t₀ := by field_simp [hτ.ne']; ring
        have hb_eq : τ * (0 : ℝ) + r = r := by ring
        rw [ha_eq, hb_eq, smul_eq_mul] at hcomp
        have hcm : (∫ u in t₀..r, τ⁻¹ * (η (u / τ) * x u)) =
            τ⁻¹ * ∫ u in t₀..r, η (u / τ) * x u := intervalIntegral.integral_const_mul _ _
        rw [hcm, hcomp]
      rw [hshift]
      have hle_left : -1 ≤ (t₀ - r) / τ := by rw [le_div_iff₀ hτ]; linarith
      have hle_right : (t₀ - r) / τ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hτ.le
      have hi_left : IntervalIntegrable
          (fun s => η (s + r / τ) * x (r + s * τ)) volume (-1) ((t₀ - r) / τ) := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle_left]
        refine integrableOn_zero.congr_fun (fun s hs => ?_) measurableSet_Ioc
        have hs_le : s + r / τ ≤ t₀ / τ := by
          have : s ≤ (t₀ - r) / τ := (Set.mem_Ioc.mp hs).2
          linarith [show (t₀ - r) / τ + r / τ = t₀ / τ by ring]
        symm
        dsimp only [η]
        rw [bumpFn_zero_of_le_left hab (by linarith), zero_mul]
      have hi_right : IntervalIntegrable
          (fun s => η (s + r / τ) * x (r + s * τ)) volume ((t₀ - r) / τ) 0 :=
        (((bumpFn_contDiff 0).continuous.comp (continuous_id.add continuous_const)).continuousOn.mul
          (hx.comp (continuous_const.add (continuous_id.mul continuous_const)).continuousOn
            (fun s hs => by
              change 0 ≤ r + s * τ
              have h2 : t₀ - r ≤ s * τ := (div_le_iff₀ hτ).mp hs.1
              linarith))).intervalIntegrable_of_Icc hle_right
      have hz_left : ∫ s in (-1 : ℝ)..((t₀ - r) / τ), η (s + r / τ) * x (r + s * τ) = 0 := by
        rw [intervalIntegral.integral_of_le hle_left]
        refine setIntegral_eq_zero_of_forall_eq_zero fun s hs => ?_
        have hs_le : s + r / τ ≤ t₀ / τ := by
          have : s ≤ (t₀ - r) / τ := hs.2
          linarith [show (t₀ - r) / τ + r / τ = t₀ / τ by ring]
        dsimp only [η]
        rw [bumpFn_zero_of_le_left hab (by linarith), zero_mul]
      have hi_split := intervalIntegral.integral_add_adjacent_intervals hi_left hi_right
      linarith
    have hH_eq : H r = ∫ s in (-1 : ℝ)..(0 : ℝ), η (s + r / τ) * φ r s := unitMeasure_integral_eq
    have hiA : IntervalIntegrable (fun s => η (s + r / τ) * φ r s) volume (-1) 0 :=
      (((bumpFn_contDiff 0).continuous.comp (continuous_id.add continuous_const)).continuousOn.mul
        (hφ_cont r)).intervalIntegrable_of_Icc (by norm_num)
    have hiB : IntervalIntegrable (fun s => η (s + r / τ) * x (r + s * τ)) volume (-1) 0 := by
      have hle_left : -1 ≤ (t₀ - r) / τ := by rw [le_div_iff₀ hτ]; linarith
      have hle_right : (t₀ - r) / τ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hτ.le
      have ha1 : IntervalIntegrable
          (fun s => η (s + r / τ) * x (r + s * τ)) volume (-1) ((t₀ - r) / τ) := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle_left]
        refine integrableOn_zero.congr_fun (fun s hs => ?_) measurableSet_Ioc
        have hs_le : s + r / τ ≤ t₀ / τ := by
          have : s ≤ (t₀ - r) / τ := (Set.mem_Ioc.mp hs).2
          linarith [show (t₀ - r) / τ + r / τ = t₀ / τ by ring]
        symm
        dsimp only [η]
        rw [bumpFn_zero_of_le_left hab (by linarith), zero_mul]
      have ha2 : IntervalIntegrable
          (fun s => η (s + r / τ) * x (r + s * τ)) volume ((t₀ - r) / τ) 0 :=
        (((bumpFn_contDiff 0).continuous.comp (continuous_id.add continuous_const)).continuousOn.mul
          (hx.comp (continuous_const.add (continuous_id.mul continuous_const)).continuousOn
            (fun s hs => by
              change 0 ≤ r + s * τ
              have h2 : t₀ - r ≤ s * τ := (div_le_iff₀ hτ).mp hs.1
              linarith))).intervalIntegrable_of_Icc hle_right
      exact ha1.trans ha2
    have hdiff0 : ∫ s in (-1 : ℝ)..(0 : ℝ),
        (η (s + r / τ) * φ r s - η (s + r / τ) * x (r + s * τ)) = 0 := by
      rw [intervalIntegral.integral_sub hiA hiB]
      linarith [hftc, hcov, hH_eq]
    refine (intervalIntegral.integral_congr fun s _ => ?_).trans hdiff0
    dsimp only [η]
    ring
  intro t ht s hs
  refine ⟨fun hnonneg => ?_, fun hnonpos => ?_⟩
  · rcases eq_or_lt_of_le ht with rfl | ht_pos
    · have hs0 : s = 0 := by nlinarith [hs.2]
      subst hs0
      simp
    · by_cases ht_ge : τ ≤ t
      · let t₀ := t - τ
        have ht₀ : 0 ≤ t₀ := by linarith
        have hcont_w : ContinuousOn (fun u => φ t u - x (t + u * τ)) (Set.Icc (-1 : ℝ) 0) :=
          (hφ_cont t).sub
            (hx.comp (continuous_const.add (continuous_id.mul continuous_const)).continuousOn
              fun u hu => by change 0 ≤ t + u * τ; nlinarith [hu.1, ht_ge])
        have hw0 := eqOn_Icc_of_integral_bump_eq_zero (by norm_num : (-1 : ℝ) < 0)
          le_rfl le_rfl hcont_w fun a b ha hab hb => by
          have ha' : t₀ / τ < a + t / τ := by
            have : t₀ / τ = -1 + t / τ := by dsimp only [t₀]; field_simp [hτ.ne']; ring
            linarith
          have hb' : b + t / τ < t / τ := by linarith
          have hint0 := hge_aux t₀ t ht₀ (by linarith [hτ]) (by linarith) (a + t / τ) (b + t / τ)
            ha' (by linarith) hb'
          simpa only [bumpFn_shift] using hint0
        exact sub_eq_zero.mp (hw0 s hs)
      · have ht_lt : t < τ := lt_of_not_ge ht_ge
        have hcd : -t / τ < 0 := div_neg_of_neg_of_pos (by linarith) hτ
        have hc : -1 ≤ -t / τ := by
          rw [neg_div, neg_le_neg_iff, div_le_one hτ]
          exact ht_lt.le
        have hcont_w : ContinuousOn (fun u => φ t u - x (t + u * τ)) (Set.Icc (-t / τ) 0) :=
          ((hφ_cont t).mono (Set.Icc_subset_Icc_left hc)).sub
            (hx.comp (continuous_const.add (continuous_id.mul continuous_const)).continuousOn
              fun u hu => by
                change 0 ≤ t + u * τ
                have h1 : -t ≤ u * τ := (div_le_iff₀ hτ).mp hu.1
                linarith)
        have hw0 := eqOn_Icc_of_integral_bump_eq_zero hcd hc le_rfl hcont_w fun a b ha hab hb => by
          have ha' : 0 / τ < a + t / τ := by
            have hz : (-t / τ) + t / τ = 0 := by ring
            have h0 : 0 / τ = 0 := zero_div τ
            linarith
          have hb' : b + t / τ < t / τ := by linarith
          have hle_t : t ≤ 0 + τ := by linarith
          have hint0 := hge_aux 0 t le_rfl ht_pos.le hle_t (a + t / τ) (b + t / τ)
            ha' (by linarith) hb'
          simpa only [bumpFn_shift] using hint0
        have hs_mem : s ∈ Set.Icc (-t / τ) 0 :=
          ⟨by rw [div_le_iff₀ hτ]; linarith, hs.2⟩
        exact sub_eq_zero.mp (hw0 s hs_mem)
  · rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp
    · by_cases ht_ge : τ ≤ t
      · have hs_neg1 : s = -1 := by nlinarith [hs.1, hnonpos, ht_ge]
        have ht_eq : t = τ := by nlinarith [hs.1, hnonpos, ht_ge]
        rw [hs_neg1, ht_eq]
        have hzero_arg : -1 + τ / τ = 0 := by field_simp [hτ.ne']; ring
        rw [hzero_arg]
        have hcont_w : ContinuousOn (fun u => φ τ u - x (τ + u * τ)) (Set.Icc (-1 : ℝ) 0) :=
          (hφ_cont τ).sub
            (hx.comp (continuous_const.add (continuous_id.mul continuous_const)).continuousOn
              fun u hu => by change 0 ≤ τ + u * τ; nlinarith [hu.1, hτ])
        have hw0 := eqOn_Icc_of_integral_bump_eq_zero (by norm_num : (-1 : ℝ) < 0)
          le_rfl le_rfl hcont_w fun a b ha hab hb => by
          have ha' : 0 / τ < a + τ / τ := by
            have h1 : -1 + τ / τ = 0 := by field_simp [hτ.ne']; ring
            have h0 : 0 / τ = 0 := zero_div τ
            linarith
          have hb' : b + τ / τ < τ / τ := by linarith
          have hle_t : τ ≤ 0 + τ := by linarith
          have hint0 := hge_aux 0 τ le_rfl hτ.le hle_t (a + τ / τ) (b + τ / τ)
            ha' (by linarith) hb'
          simpa only [bumpFn_shift] using hint0
        have hval := sub_eq_zero.mp (hw0 (-1) ⟨le_rfl, by norm_num⟩)
        have hzero2 : τ + (-1 : ℝ) * τ = 0 := by ring
        rw [hzero2] at hval
        simpa [φ] using hval
      · have ht_lt : t < τ := lt_of_not_ge ht_ge
        have hcd : -1 < -t / τ := by
          rw [neg_div, neg_lt_neg_iff, div_lt_one hτ]
          exact ht_lt
        have hd : -t / τ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hτ.le
        have hdiv_nn : 0 ≤ t / τ := div_nonneg ht_pos.le hτ.le
        have hcont_w : ContinuousOn (fun u => φ t u - φ 0 (u + t / τ))
            (Set.Icc (-1 : ℝ) (-t / τ)) :=
          ((hφ_cont t).mono (Set.Icc_subset_Icc_right hd)).sub
            ((hφ_cont 0).comp (continuous_id.add continuous_const).continuousOn
              fun u hu => by
                change -1 ≤ u + t / τ ∧ u + t / τ ≤ 0
                exact ⟨by linarith [hu.1],
                  by linarith [hu.2, show -t / τ + t / τ = 0 by ring]⟩)
        have hw0 := eqOn_Icc_of_integral_bump_eq_zero hcd le_rfl hd hcont_w fun a b ha hab hb => by
          let a' := a + t / τ
          let b' := b + t / τ
          let η := bumpFn a' b'
          have ha'b' : a' < b' := by linarith
          have ha'_gt : -1 + t / τ < a' := by linarith
          have hb'_lt : b' < 0 := by
            have : -t / τ + t / τ = 0 := by ring
            dsimp only [b']; linarith
          let H : ℝ → ℝ := fun u => ∫ y, η (y + u / τ) * φ u y ∂unitMeasure
          have hftc : H t - H 0 = 0 := by
            have h1 := hH_ftc η (bumpFn_contDiff 3) le_rfl ht_pos.le
            have hcongr :
                (∫ u in (0 : ℝ)..t, τ⁻¹ * (η (u / τ) * x u - η (-1 + u / τ) * φ u (-1))) =
                  ∫ _u in (0 : ℝ)..t, (0 : ℝ) := by
              refine intervalIntegral.integral_congr fun u hu => ?_
              rw [Set.uIcc_of_le ht_pos.le] at hu
              have hz1 : η (u / τ) = 0 :=
                bumpFn_zero_of_right_le ha'b' (by linarith [div_nonneg hu.1 hτ.le])
              have hz2 : η (-1 + u / τ) = 0 := by
                apply bumpFn_zero_of_le_left ha'b'
                have : u / τ ≤ t / τ := div_le_div_of_nonneg_right hu.2 hτ.le
                linarith
              rw [hz1, hz2, zero_mul, zero_mul, sub_zero, mul_zero]
            rw [hcongr, intervalIntegral.integral_zero] at h1
            exact h1
          have hHt_eq : H t = H 0 := sub_eq_zero.mp hftc
          dsimp only [H] at hHt_eq
          rw [unitMeasure_integral_eq, unitMeasure_integral_eq] at hHt_eq
          have hshift_0 : (∫ y in (-1 : ℝ)..(0 : ℝ), η (y + 0 / τ) * φ 0 y) =
              ∫ y in (-1 : ℝ)..(0 : ℝ), η (y + t / τ) * φ 0 (y + t / τ) := by
            have hη_cont : Continuous fun y => η (y + t / τ) :=
              (bumpFn_contDiff 0).continuous.comp (continuous_id.add continuous_const)
            have hi_l : IntervalIntegrable (fun y => η (y + t / τ) * φ 0 (y + t / τ))
                volume (-1) (-t / τ) := by
              have hcomp : ContinuousOn (fun y => η (y + t / τ) * φ 0 (y + t / τ))
                  (Set.Icc (-1 : ℝ) (-t / τ)) :=
                hη_cont.continuousOn.mul
                  ((hφ_cont 0).comp (continuous_id.add continuous_const).continuousOn
                    fun y hy => by
                      change -1 ≤ y + t / τ ∧ y + t / τ ≤ 0
                      exact ⟨by linarith [hy.1],
                        by linarith [hy.2, show -t / τ + t / τ = 0 by ring]⟩)
              exact hcomp.intervalIntegrable_of_Icc hcd.le
            have hi_r : IntervalIntegrable (fun y => η (y + t / τ) * φ 0 (y + t / τ))
                volume (-t / τ) 0 := by
              rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hd]
              refine integrableOn_zero.congr_fun (fun y hy => ?_) measurableSet_Ioc
              have hy_ge : 0 ≤ y + t / τ := by
                have := (Set.mem_Ioc.mp hy).1
                linarith [show -t / τ + t / τ = 0 by ring]
              symm
              dsimp only [η]
              rw [bumpFn_zero_of_right_le ha'b' (by linarith [hb'_lt]), zero_mul]
            have hz_r : ∫ y in (-t / τ)..(0 : ℝ), η (y + t / τ) * φ 0 (y + t / τ) = 0 := by
              rw [intervalIntegral.integral_of_le hd]
              refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
              have hy_ge : 0 ≤ y + t / τ := by
                have := hy.1
                linarith [show -t / τ + t / τ = 0 by ring]
              dsimp only [η]
              rw [bumpFn_zero_of_right_le ha'b' (by linarith [hb'_lt]), zero_mul]
            have hi_l0 : IntervalIntegrable (fun y => η y * φ 0 y) volume (-1) 0 :=
              (((bumpFn_contDiff 0).continuous.continuousOn).mul
                (hφ_cont 0)).intervalIntegrable_of_Icc (by norm_num)
            have h_zero_left : ∫ y in (-1 + t / τ)..(0 : ℝ), η y * φ 0 y =
                ∫ y in (-1 : ℝ)..(0 : ℝ), η y * φ 0 y := by
              have ha_le : -1 ≤ -1 + t / τ := by linarith
              have hb_le : -1 + t / τ ≤ 0 := by linarith [div_lt_one hτ |>.mpr ht_lt]
              have hz_extra : ∫ y in (-1 : ℝ)..(-1 + t / τ), η y * φ 0 y = 0 := by
                rw [intervalIntegral.integral_of_le ha_le]
                refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
                dsimp only [η]
                rw [bumpFn_zero_of_le_left ha'b' (by linarith [hy.2, ha'_gt]), zero_mul]
              have hsubA : Set.uIcc (-1) (-1 + t / τ) ⊆ Set.uIcc (-1) 0 := by
                rw [Set.uIcc_of_le ha_le, Set.uIcc_of_le (by norm_num)]
                exact Set.Icc_subset_Icc le_rfl hb_le
              have hsubB : Set.uIcc (-1 + t / τ) 0 ⊆ Set.uIcc (-1) 0 := by
                rw [Set.uIcc_of_le hb_le, Set.uIcc_of_le (by norm_num)]
                exact Set.Icc_subset_Icc ha_le le_rfl
              have hsplit := intervalIntegral.integral_add_adjacent_intervals
                (hi_l0.mono_set hsubA) (hi_l0.mono_set hsubB)
              linarith
            have h_zero_top : ∫ y in (-1 : ℝ)..(-t / τ), η (y + t / τ) * φ 0 (y + t / τ) =
                ∫ y in (-1 : ℝ)..(0 : ℝ), η (y + t / τ) * φ 0 (y + t / τ) := by
              have hsplit := intervalIntegral.integral_add_adjacent_intervals hi_l hi_r
              linarith
            have hsub1' : (∫ x in (-1 : ℝ)..(-t / τ), η (x + t / τ) * φ 0 (x + t / τ)) =
                ∫ z in (-1 + t / τ)..(0 : ℝ), η z * φ 0 z := by
              simpa [show -t / τ + t / τ = 0 by ring] using
                intervalIntegral.integral_comp_add_right (fun z => η z * φ 0 z) (t / τ)
                  (a := -1) (b := -t / τ)
            simp only [zero_div, add_zero]
            linarith [hsub1', h_zero_left, h_zero_top]
          have hη_cont : Continuous fun y => η (y + t / τ) :=
            (bumpFn_contDiff 0).continuous.comp (continuous_id.add continuous_const)
          have hiA : IntervalIntegrable (fun y => η (y + t / τ) * φ t y) volume (-1) 0 :=
            (hη_cont.continuousOn.mul (hφ_cont t)).intervalIntegrable_of_Icc (by norm_num)
          have hiB :
              IntervalIntegrable (fun y => η (y + t / τ) * φ 0 (y + t / τ)) volume (-1) 0 := by
            have hi1 : IntervalIntegrable (fun y => η (y + t / τ) * φ 0 (y + t / τ))
                volume (-1) (-t / τ) := by
              have hcomp1 : ContinuousOn (fun y => η (y + t / τ) * φ 0 (y + t / τ))
                  (Set.Icc (-1 : ℝ) (-t / τ)) :=
                hη_cont.continuousOn.mul
                  ((hφ_cont 0).comp (continuous_id.add continuous_const).continuousOn
                    fun y hy => by
                      change -1 ≤ y + t / τ ∧ y + t / τ ≤ 0
                      exact ⟨by linarith [hy.1],
                        by linarith [hy.2, show -t / τ + t / τ = 0 by ring]⟩)
              exact hcomp1.intervalIntegrable_of_Icc hcd.le
            have hi2 : IntervalIntegrable (fun y => η (y + t / τ) * φ 0 (y + t / τ))
                volume (-t / τ) 0 := by
              rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hd]
              refine integrableOn_zero.congr_fun (fun y hy => ?_) measurableSet_Ioc
              have hy_ge : 0 ≤ y + t / τ := by
                have := (Set.mem_Ioc.mp hy).1
                linarith [show -t / τ + t / τ = 0 by ring]
              symm
              dsimp only [η]
              rw [bumpFn_zero_of_right_le ha'b' (by linarith [hb'_lt]), zero_mul]
            exact hi1.trans hi2
          have hdiff0 : ∫ y in (-1 : ℝ)..(0 : ℝ),
              (η (y + t / τ) * φ t y - η (y + t / τ) * φ 0 (y + t / τ)) = 0 := by
            rw [intervalIntegral.integral_sub hiA hiB]
            linarith [hHt_eq, hshift_0]
          have hfin : ∫ y in (-1 : ℝ)..(0 : ℝ),
              bumpFn a b y * (φ t y - φ 0 (y + t / τ)) = 0 := by
            refine (intervalIntegral.integral_congr fun y _ => ?_).trans hdiff0
            have hsh : η (y + t / τ) = bumpFn a b y := by
              dsimp only [η, a', b']
              exact bumpFn_shift
            rw [hsh]
            ring
          exact hfin
        have hs_mem : s ∈ Set.Icc (-1 : ℝ) (-t / τ) :=
          ⟨hs.1, (le_div_iff₀ hτ).mpr (by linarith)⟩
        exact sub_eq_zero.mp (hw0 s hs_mem)

end

end Papers.arxiv_2605_16631
