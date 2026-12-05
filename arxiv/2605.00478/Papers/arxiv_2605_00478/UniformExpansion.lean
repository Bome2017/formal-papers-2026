module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masahiro Kaminaga, "Strong-disorder
   expansion of the root-averaged density of states for the Anderson model on the Bethe
   lattice", arXiv:2605.00478 (v1), https://arxiv.org/abs/2605.00478v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_00478.MainTheorems
public import Papers.arxiv_2605_00478.UniformStieltjes

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Explicit Two-Term Strong-Disorder Expansion for the Uniform Distribution

This module completes Section 7 (`\label{sec:uniform-distribution}`, lines 1289–1336) of Masahiro
Kaminaga, *Strong-disorder expansion of the root-averaged density of states for the Anderson model
on the Bethe lattice* (`arXiv:2605.00478v1`), proving all results under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_00478.continuedSingleSiteTransform_uniformSingleSiteMeasure_two`: analytic
  continuation of $s_2(\zeta) = -(a^2 - \zeta^2)^{-1}$ across $I = (b_1, b_2) \Subset (-a, a)$ to
  $\Omega_\delta(I)$ ($0 < \delta < \delta_0$).
* `Papers.arxiv_2605_00478.continuedWalkCoeff_uniformSingleSiteMeasure_two` and
  `Papers.arxiv_2605_00478.uniform_dosCoeff_two`: explicit formulas for $M_2(\zeta)$ and the
  first nonzero density of states correction
  $$a_2(\xi) = -\frac{q + 1}{2a(a^2 - \xi^2)}, \qquad \xi \in (b_1, b_2).$$
* `Papers.arxiv_2605_00478.uniform_strongDisorder_dos_twoTerm_expansion`: instantiation of the
  main strong-disorder theorems on the i.i.d. uniform Anderson model on $\mathbb{T}_q$, yielding
  $$n_\lambda(\lambda\xi) = \frac{1}{2a}\lambda^{-1} - \frac{q+1}{2a(a^2 - \xi^2)}\lambda^{-3}
    + r_{3,\lambda}(\xi)$$
  with $|r_{3,\lambda}(\xi)| \le \pi^{-1} C_{3,\delta} \lambda^{-5}$ uniformly for
  $\xi \in (b_1, b_2)$ (and on every closed subinterval thereof).
* `Papers.arxiv_2605_00478.tendsto_abs_uniform_dosCoeff_two_atTop_right` and
  `Papers.arxiv_2605_00478.tendsto_abs_uniform_dosCoeff_two_atTop_left`: divergence
  $|a_2(\xi)| \to \infty$ as $\xi \to a^-$ and $\xi \to (-a)^+$, establishing non-uniformity up
  to the endpoints $\xi = \pm a$.

## Source correspondence

* `BetheLatticeDSarXiv.tex` (`arXiv:2605.00478v1`):
  * Section 7, lines 1264–1268 & 1289–1309:
    `continuedSingleSiteTransform_uniformSingleSiteMeasure_two`,
    `continuedWalkCoeff_uniformSingleSiteMeasure_two`, `uniform_dosCoeff_two`.
  * Section 7, lines 1310–1325: `uniform_strongDisorder_dos_twoTerm_expansion`.
  * Section 7, lines 1326–1335: `tendsto_abs_uniform_dosCoeff_two_atTop_right`,
    `tendsto_abs_uniform_dosCoeff_two_atTop_left`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_00478

open MeasureTheory Set Filter
open scoped Topology

section UniformTwoTermExpansion

private lemma a_sq_sub_sq_ne_zero_of_mem_complexNbhd
    {a b₁ b₂ δ₀ δ : ℝ} (hb : b₁ < b₂)
    (hleft : -a < b₁ - δ₀) (hright : b₂ + δ₀ < a) (hδlt : δ < δ₀)
    {ζ : ℂ} (hζ : ζ ∈ complexNbhd b₁ b₂ δ) :
    (a : ℂ) ^ 2 - ζ ^ 2 ≠ 0 := by
  intro h0
  have hfac : ((a : ℂ) - ζ) * ((a : ℂ) + ζ) = 0 := by
    calc
      ((a : ℂ) - ζ) * ((a : ℂ) + ζ) = (a : ℂ) ^ 2 - ζ ^ 2 := by ring
      _ = 0 := h0
  have hζ_nbhd₀ : ζ ∈ complexNbhd b₁ b₂ δ₀ := complexNbhd_subset_of_le hδlt.le hζ
  rcases mul_eq_zero.mp hfac with hsub | hadd
  · have hζ_eq : ζ = (a : ℂ) := (sub_eq_zero.mp hsub).symm
    rw [hζ_eq] at hζ_nbhd₀
    have ha_mem := mem_Isharp_of_mem_complexNbhd hb hζ_nbhd₀
    linarith [ha_mem.2]
  · have hζ_eq : ζ = ((-a : ℝ) : ℂ) := by
      push_cast
      exact eq_neg_of_add_eq_zero_right hadd
    rw [hζ_eq] at hζ_nbhd₀
    have hna_mem := mem_Isharp_of_mem_complexNbhd hb hζ_nbhd₀
    linarith [hna_mem.1]

/-- Analytic continuation of the second single-site Stieltjes transform
$s_2(\zeta) = -(a^2 - \zeta^2)^{-1}$ across $I = (b_1, b_2)$ to $\Omega_\delta(I)$ for
$0 < \delta < \delta_0$. -/
theorem continuedSingleSiteTransform_uniformSingleSiteMeasure_two
    {a b₁ b₂ δ₀ δ : ℝ} (ha : 0 < a) (hb : b₁ < b₂) (hδ₀ : 0 < δ₀)
    (hleft : -a < b₁ - δ₀) (hright : b₂ + δ₀ < a) (hδ : 0 < δ) (hδlt : δ < δ₀)
    {ζ : ℂ} (hζ : ζ ∈ complexNbhd b₁ b₂ δ) :
    continuedSingleSiteTransform (uniformSingleSiteMeasure a) b₁ b₂ δ₀
      (fun _ ↦ ((2 * a : ℂ))⁻¹) 2 ζ = -(((a : ℂ) ^ 2 - ζ ^ 2)⁻¹) := by
  have hρ := hasLocalAnalyticDensity_uniformSingleSiteMeasure ha hb hδ₀ hleft hright
  have := isProbabilityMeasure_uniformSingleSiteMeasure ha
  let U : Set ℂ := complexNbhd b₁ b₂ δ
  have hU_open : IsOpen U := isOpen_complexNbhd b₁ b₂ δ
  have hU_conn : IsConnected U := isConnected_complexNbhd hb hδ
  have h1_holo : DifferentiableOn ℂ
      (continuedSingleSiteTransform (uniformSingleSiteMeasure a) b₁ b₂ δ₀
        (fun _ ↦ ((2 * a : ℂ))⁻¹) 2) U :=
    differentiableOn_continuedSingleSiteTransform hρ hδlt 2
  have h2_holo : DifferentiableOn ℂ (fun w : ℂ ↦ -(((a : ℂ) ^ 2 - w ^ 2)⁻¹)) U := by
    intro w hw
    have hne : (a : ℂ) ^ 2 - w ^ 2 ≠ 0 :=
      a_sq_sub_sq_ne_zero_of_mem_complexNbhd hb hleft hright hδlt hw
    have hd : DifferentiableAt ℂ (fun u : ℂ ↦ -(((a : ℂ) ^ 2 - u ^ 2)⁻¹)) w := by
      refine DifferentiableAt.neg (DifferentiableAt.inv ?_ hne)
      fun_prop
    exact hd.differentiableWithinAt
  let x₀ : ℝ := (b₁ + b₂) / 2
  let y₀ : ℝ := δ / 2
  let ζ₀ : ℂ := (x₀ : ℂ) + (y₀ : ℂ) * Complex.I
  have hx₀ : x₀ ∈ Ioo b₁ b₂ := ⟨by dsimp [x₀]; linarith, by dsimp [x₀]; linarith⟩
  have hy₀_pos : 0 < y₀ := half_pos hδ
  have hζ₀_mem : ζ₀ ∈ U := by
    rw [mem_complexNbhd_iff hb]
    refine ⟨x₀, hx₀, ?_⟩
    have hsub : ζ₀ - (x₀ : ℂ) = ((y₀ : ℂ) * Complex.I) := by simp [ζ₀]
    rw [dist_eq_norm, hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy₀_pos,
      Complex.norm_I, mul_one]
    exact half_lt_self hδ
  have hζ₀_im : 0 < ζ₀.im := by simp [ζ₀, hy₀_pos]
  have hUpos_mem : {w : ℂ | 0 < w.im} ∈ 𝓝 ζ₀ :=
    (isOpen_lt continuous_const Complex.continuous_im).mem_nhds hζ₀_im
  have hev : continuedSingleSiteTransform (uniformSingleSiteMeasure a) b₁ b₂ δ₀
      (fun _ ↦ ((2 * a : ℂ))⁻¹) 2 =ᶠ[𝓝 ζ₀]
      fun w : ℂ ↦ -(((a : ℂ) ^ 2 - w ^ 2)⁻¹) := by
    filter_upwards [hUpos_mem] with w hw
    rw [continuedSingleSiteTransform_eq_of_im_pos hρ 2 hw,
      singleSiteTransform_uniformSingleSiteMeasure_two_of_im_pos ha hw]
  exact (h1_holo.analyticOnNhd hU_open).eqOn_of_preconnected_of_eventuallyEq
    (h2_holo.analyticOnNhd hU_open) hU_conn.isPreconnected hζ₀_mem hev hζ

/-- Explicit formula for the second coefficient function $M_2(\zeta) = (q + 1) s_2(\zeta)
s_1(\zeta)$ on $\Omega_\delta(I)$ for the uniform distribution (`\eqref{eq:M2-formula}`). -/
theorem continuedWalkCoeff_uniformSingleSiteMeasure_two
    {a b₁ b₂ δ₀ δ : ℝ} (ha : 0 < a) (hb : b₁ < b₂) (hδ₀ : 0 < δ₀)
    (hleft : -a < b₁ - δ₀) (hright : b₂ + δ₀ < a) (hδ : 0 < δ) (hδlt : δ < δ₀)
    (q : ℕ) {ζ : ℂ} (hζ : ζ ∈ complexNbhd b₁ b₂ δ) :
    continuedWalkCoeff q (uniformSingleSiteMeasure a) b₁ b₂ δ₀
      (fun _ ↦ ((2 * a : ℂ))⁻¹) 2 ζ =
      (q + 1 : ℂ) * (-(((a : ℂ) ^ 2 - ζ ^ 2)⁻¹)) *
        continuedSingleSiteTransform (uniformSingleSiteMeasure a) b₁ b₂ δ₀
          (fun _ ↦ ((2 * a : ℂ))⁻¹) 1 ζ := by
  rw [continuedWalkCoeff_two,
    continuedSingleSiteTransform_uniformSingleSiteMeasure_two ha hb hδ₀ hleft hright hδ hδlt hζ]

/-- Explicit first nonzero correction term for the uniform distribution (`Section 7`, line 1308):
$$a_2(\xi) = \frac{1}{\pi}\mathrm{Im}\,M_2(\xi + i0) = -\frac{q + 1}{2a(a^2 - \xi^2)},
\qquad \xi \in I = (b_1, b_2).$$ -/
theorem uniform_dosCoeff_two
    {a b₁ b₂ δ₀ ξ : ℝ} (ha : 0 < a) (hb : b₁ < b₂) (hδ₀ : 0 < δ₀)
    (hleft : -a < b₁ - δ₀) (hright : b₂ + δ₀ < a) (hξ : ξ ∈ Ioo b₁ b₂) (q : ℕ) :
    dosExpansionCoeff q (uniformSingleSiteMeasure a) b₁ b₂ δ₀
      (fun _ ↦ ((2 * a : ℂ))⁻¹) 2 ξ =
      -((q + 1 : ℝ) / (2 * a * (a ^ 2 - ξ ^ 2))) := by
  have hδ : 0 < δ₀ / 2 := half_pos hδ₀
  have hδlt : δ₀ / 2 < δ₀ := half_lt_self hδ₀
  have hξ_nbhd : (ξ : ℂ) ∈ complexNbhd b₁ b₂ (δ₀ / 2) :=
    mem_complexNbhd_of_mem_Isharp hb hδ ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
  have hM2 := continuedWalkCoeff_uniformSingleSiteMeasure_two ha hb hδ₀ hleft hright hδ hδlt q
    hξ_nbhd
  have hs2_real : -(((a : ℂ) ^ 2 - (ξ : ℂ) ^ 2)⁻¹) = (((-(a ^ 2 - ξ ^ 2)⁻¹ : ℝ) : ℂ)) := by
    push_cast
    rfl
  rw [dosExpansionCoeff_def, hM2, hs2_real]
  have hq_real : (q + 1 : ℂ) * (((-(a ^ 2 - ξ ^ 2)⁻¹ : ℝ) : ℂ)) =
      ((((q + 1 : ℝ) * -(a ^ 2 - ξ ^ 2)⁻¹ : ℝ) : ℂ)) := by
    push_cast
    rfl
  rw [hq_real, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  have him_s1 := im_continuedSingleSiteTransform_uniformSingleSiteMeasure_one_real
    ha hb hδ₀ hleft hright hξ
  calc
    Real.pi⁻¹ * ((q + 1 : ℝ) * -(a ^ 2 - ξ ^ 2)⁻¹ *
        (continuedSingleSiteTransform (uniformSingleSiteMeasure a) b₁ b₂ δ₀
          (fun _ ↦ ((2 * a : ℂ))⁻¹) 1 (ξ : ℂ)).im)
        = (q + 1 : ℝ) * -(a ^ 2 - ξ ^ 2)⁻¹ *
            (Real.pi⁻¹ * (continuedSingleSiteTransform (uniformSingleSiteMeasure a) b₁ b₂ δ₀
              (fun _ ↦ ((2 * a : ℂ))⁻¹) 1 (ξ : ℂ)).im) := by ring
    _ = (q + 1 : ℝ) * -(a ^ 2 - ξ ^ 2)⁻¹ * (2 * a)⁻¹ := by rw [him_s1]
    _ = -((q + 1 : ℝ) / (2 * a * (a ^ 2 - ξ ^ 2))) := by
          field_simp

private lemma max_zero_eq_of_withDensity_Ioo_eq {u v : ℝ} {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Ioo u v)) (hg : ContinuousOn g (Ioo u v))
    (hwd : (volume.restrict (Ioo u v)).withDensity (fun t ↦ ENNReal.ofReal (f t)) =
      (volume.restrict (Ioo u v)).withDensity (fun t ↦ ENNReal.ofReal (g t)))
    {x : ℝ} (hx : x ∈ Ioo u v) :
    max (f x) 0 = max (g x) 0 := by
  have hnot_lt : ∀ {f₁ f₂ : ℝ → ℝ}, ContinuousOn f₁ (Ioo u v) → ContinuousOn f₂ (Ioo u v) →
      (volume.restrict (Ioo u v)).withDensity (fun t ↦ ENNReal.ofReal (f₁ t)) =
        (volume.restrict (Ioo u v)).withDensity (fun t ↦ ENNReal.ofReal (f₂ t)) →
      max (f₁ x) 0 < max (f₂ x) 0 → False := by
    intro f₁ f₂ hf₁ hf₂ hwd₁₂ hlt
    let φ₁ : ℝ → ℝ := fun t ↦ max (f₁ t) 0
    let φ₂ : ℝ → ℝ := fun t ↦ max (f₂ t) 0
    have hφ₁_cont : ContinuousOn φ₁ (Ioo u v) := hf₁.sup continuousOn_const
    have hφ₂_cont : ContinuousOn φ₂ (Ioo u v) := hf₂.sup continuousOn_const
    have hdiff_at : ContinuousAt (fun t ↦ φ₂ t - φ₁ t) x :=
      (hφ₂_cont.sub hφ₁_cont).continuousAt (isOpen_Ioo.mem_nhds hx)
    have hpos_nhds : {t : ℝ | 0 < φ₂ t - φ₁ t} ∈ 𝓝 x :=
      hdiff_at.preimage_mem_nhds (Ioi_mem_nhds (sub_pos.mpr hlt))
    have hinter_nhds : ({t : ℝ | 0 < φ₂ t - φ₁ t} ∩ Ioo u v) ∈ 𝓝 x :=
      Filter.inter_mem hpos_nhds (isOpen_Ioo.mem_nhds hx)
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hinter_nhds
    let c : ℝ := x - r / 2
    let d : ℝ := x + r / 2
    have hcd : c < d := by dsimp [c, d]; linarith
    have hx_mem_Icc : x ∈ Icc c d := ⟨by dsimp [c]; linarith, by dsimp [d]; linarith⟩
    have hIcc_ball : Icc c d ⊆ Metric.ball x r := by
      intro t ht
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      dsimp [c, d] at ht
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hIcc_Ioo : Icc c d ⊆ Ioo u v := fun t ht ↦ (hr_sub (hIcc_ball ht)).2
    have hIoc_Ioo : Ioc c d ⊆ Ioo u v := fun t ht ↦ hIcc_Ioo (Ioc_subset_Icc_self ht)
    have hle_on : ∀ t ∈ Ioc c d, φ₁ t ≤ φ₂ t := fun t ht ↦
      le_of_lt (sub_pos.mp (hr_sub (hIcc_ball (Ioc_subset_Icc_self ht))).1)
    have hint_lt : ∫ t in c..d, φ₁ t < ∫ t in c..d, φ₂ t :=
      intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hcd
        (hφ₁_cont.mono hIcc_Ioo) (hφ₂_cont.mono hIcc_Ioo) hle_on ⟨x, hx_mem_Icc, hlt⟩
    have h_ofReal_φ : ∀ (f₀ : ℝ → ℝ) (t : ℝ),
        ENNReal.ofReal (max (f₀ t) 0) = ENNReal.ofReal (f₀ t) := by
      intro f₀ t
      rcases le_total (f₀ t) 0 with hle | hge
      · rw [max_eq_right hle, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos hle]
      · rw [max_eq_left hge]
    have hmeas_eq : ∀ (f₀ : ℝ → ℝ), ContinuousOn f₀ (Ioo u v) →
        (volume.restrict (Ioo u v)).withDensity (fun t ↦ ENNReal.ofReal (f₀ t)) (Ioc c d) =
          ENNReal.ofReal (∫ t in c..d, max (f₀ t) 0) := by
      intro f₀ hf₀
      have hφ₀_cont : ContinuousOn (fun t ↦ max (f₀ t) 0) (Icc c d) :=
        (hf₀.sup continuousOn_const).mono hIcc_Ioo
      have hφ₀_int : IntegrableOn (fun t ↦ max (f₀ t) 0) (Ioc c d) volume :=
        (hφ₀_cont.integrableOn_Icc).mono_set Ioc_subset_Icc_self
      rw [withDensity_apply _ measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
        Set.inter_eq_left.mpr hIoc_Ioo]
      simp_rw [← h_ofReal_φ f₀]
      rw [← ofReal_integral_eq_lintegral_ofReal hφ₀_int
            (Filter.Eventually.of_forall fun t ↦ le_max_right _ _),
          intervalIntegral.integral_of_le hcd.le]
    have heq_ofReal :
        ENNReal.ofReal (∫ t in c..d, φ₁ t) = ENNReal.ofReal (∫ t in c..d, φ₂ t) := by
      rw [← hmeas_eq f₁ hf₁, ← hmeas_eq f₂ hf₂, hwd₁₂]
    have hnonneg₁ : 0 ≤ ∫ t in c..d, φ₁ t :=
      intervalIntegral.integral_nonneg hcd.le fun t _ ↦ le_max_right _ _
    have hnonneg₂ : 0 ≤ ∫ t in c..d, φ₂ t :=
      intervalIntegral.integral_nonneg hcd.le fun t _ ↦ le_max_right _ _
    have heq_int : ∫ t in c..d, φ₁ t = ∫ t in c..d, φ₂ t :=
      (ENNReal.ofReal_eq_ofReal_iff hnonneg₁ hnonneg₂).mp heq_ofReal
    linarith
  rcases lt_trichotomy (max (f x) 0) (max (g x) 0) with hlt | heq | hgt
  · exact False.elim (hnot_lt hf hg hwd hlt)
  · exact heq
  · exact False.elim (hnot_lt hg hf hwd.symm hgt)

private lemma ndos_eq_dosDensity_uniform_of_large
    (q : ℕ) {a b₁ b₂ δ₀ δ C_δ lam : ℝ} (ha : 0 < a) (hb : b₁ < b₂) (hδ₀ : 0 < δ₀)
    (hleft : -a < b₁ - δ₀) (hright : b₂ + δ₀ < a) (hδ : 0 < δ) (hδlt : δ < δ₀)
    (hC : ∀ k : ℕ, 1 ≤ k → ∀ ζ ∈ complexNbhd b₁ b₂ δ,
      ‖continuedSingleSiteTransform (uniformSingleSiteMeasure a) b₁ b₂ δ₀
        (fun _ ↦ ((2 * a : ℂ))⁻¹) k ζ‖ ≤ C_δ * (δ₀ - δ)⁻¹ ^ k)
    {n_dos : ℝ → ℝ → ℝ}
    (hwd : (dosMeasure q (uniformPotentialMeasure q a) (uniformPotential q a)
        ⟨a, fun x ω₀ ↦ uniformPotential_abs_le q x ω₀⟩ lam).restrict (Ioo (lam * b₁) (lam * b₂)) =
      (volume.restrict (Ioo (lam * b₁) (lam * b₂))).withDensity
        (fun E ↦ ENNReal.ofReal (n_dos lam E)))
    (han : AnalyticOn ℝ (n_dos lam) (Ioo (lam * b₁) (lam * b₂)))
    (hlam_gtQ : 2 * ((q + 1 : ℝ) * (max 1 C_δ * (δ₀ - δ)⁻¹)) < lam)
    (hlam_gtδ : 2 * (q + 1 : ℝ) / δ < lam)
    (hlam_gt_pos :
      2 * a * (Real.pi⁻¹ * (2 * (max 1 C_δ * (δ₀ - δ)⁻¹) *
        ((q + 1 : ℝ) * (max 1 C_δ * (δ₀ - δ)⁻¹)))) < lam)
    {ξ : ℝ} (hξ : ξ ∈ Ioo b₁ b₂) :
    n_dos lam (lam * ξ) =
      dosDensity q (uniformSingleSiteMeasure a) b₁ b₂ δ₀
        (fun _ ↦ ((2 * a : ℂ))⁻¹) lam (lam * ξ) := by
  have := isProbabilityMeasure_uniformPotentialMeasure q ha
  have := isProbabilityMeasure_uniformSingleSiteMeasure ha
  have hω := isBetheIIDPotential_uniformPotential q ha
  have hρ := hasLocalAnalyticDensity_uniformSingleSiteMeasure ha hb hδ₀ hleft hright
  have hlam_pos : 0 < lam := by
    have : 0 ≤ 2 * (q + 1 : ℝ) / δ := by positivity
    linarith
  have hwd_eq :
      (volume.restrict (Ioo (lam * b₁) (lam * b₂))).withDensity
          (fun E ↦ ENNReal.ofReal (n_dos lam E)) =
        (volume.restrict (Ioo (lam * b₁) (lam * b₂))).withDensity
          (fun E ↦ ENNReal.ofReal
            (dosDensity q (uniformSingleSiteMeasure a) b₁ b₂ δ₀
              (fun _ ↦ ((2 * a : ℂ))⁻¹) lam E)) :=
    hwd.symm.trans (dosMeasure_restrict_eq_withDensity hω hρ hδ hδlt hC hlam_gtQ hlam_gtδ)
  have hx_mem : lam * ξ ∈ Ioo (lam * b₁) (lam * b₂) :=
    ⟨mul_lt_mul_of_pos_left hξ.1 hlam_pos, mul_lt_mul_of_pos_left hξ.2 hlam_pos⟩
  have hmax_eq :
      max (n_dos lam (lam * ξ)) 0 =
        max (dosDensity q (uniformSingleSiteMeasure a) b₁ b₂ δ₀
          (fun _ ↦ ((2 * a : ℂ))⁻¹) lam (lam * ξ)) 0 :=
    max_zero_eq_of_withDensity_Ioo_eq han.continuousOn
      (analyticOn_dosDensity hρ hδ hδlt hC q hlam_gtQ).continuousOn hwd_eq hx_mem
  have ha0_canon : dosExpansionCoeff q (uniformSingleSiteMeasure a) b₁ b₂ δ₀
      (fun _ ↦ ((2 * a : ℂ))⁻¹) 0 ξ = (2 * a)⁻¹ := by
    rw [dosExpansionCoeff_zero_eq hρ q hξ]
    simp
  have hcanon_pos :
      0 < dosDensity q (uniformSingleSiteMeasure a) b₁ b₂ δ₀
        (fun _ ↦ ((2 * a : ℂ))⁻¹) lam (lam * ξ) := by
    have hexp0 := dosDensity_mul_eq_sum_add_remainder q (uniformSingleSiteMeasure a)
      b₁ b₂ δ₀ (fun _ ↦ ((2 * a : ℂ))⁻¹) 0 hlam_pos.ne' ξ
    simp only [Finset.range_one, Finset.sum_singleton, zero_add, pow_one, ha0_canon] at hexp0
    have hrem0 := abs_dosRemainder_le hρ.hab hδ hδlt hC q 0 hlam_gtQ hξ
    simp only [zero_add, pow_one] at hrem0
    have hrem0_ge := (abs_le.mp hrem0).1
    set C₀ : ℝ := Real.pi⁻¹ * (2 * (max 1 C_δ * (δ₀ - δ)⁻¹) *
      ((q + 1 : ℝ) * (max 1 C_δ * (δ₀ - δ)⁻¹)))
    have hC₀_nonneg : 0 ≤ C₀ := by
      have : 0 ≤ max 1 C_δ * (δ₀ - δ)⁻¹ :=
        mul_nonneg (zero_le_one.trans (le_max_left 1 C_δ)) (inv_nonneg.mpr (sub_pos.mpr hδlt).le)
      dsimp [C₀]
      positivity
    have hinv_pos : 0 < lam⁻¹ := inv_pos.mpr hlam_pos
    have hstep1 : C₀ * lam⁻¹ < (2 * a)⁻¹ := by
      have h1 : C₀ * lam⁻¹ < lam * ((2 * a)⁻¹ * lam⁻¹) := by
        calc
          C₀ * lam⁻¹ = ((2 * a) * C₀) * ((2 * a)⁻¹ * lam⁻¹) := by
            field_simp [ha.ne', hlam_pos.ne']
          _ < lam * ((2 * a)⁻¹ * lam⁻¹) :=
            mul_lt_mul_of_pos_right hlam_gt_pos (by positivity)
      have h2 : lam * ((2 * a)⁻¹ * lam⁻¹) = (2 * a)⁻¹ := by
        field_simp [ha.ne', hlam_pos.ne']
      linarith
    have hstep2 : C₀ * lam⁻¹ ^ 2 < (2 * a)⁻¹ * lam⁻¹ := by
      calc
        C₀ * lam⁻¹ ^ 2 = lam⁻¹ * (C₀ * lam⁻¹) := by ring
        _ < lam⁻¹ * (2 * a)⁻¹ := mul_lt_mul_of_pos_left hstep1 hinv_pos
        _ = (2 * a)⁻¹ * lam⁻¹ := by ring
    linarith
  have hmax_pos : 0 < max (n_dos lam (lam * ξ)) 0 := by
    rw [hmax_eq]
    exact lt_max_of_lt_left hcanon_pos
  have hndos_pos : 0 < n_dos lam (lam * ξ) := by
    by_contra hle
    push Not at hle
    rw [max_eq_right hle] at hmax_pos
    exact lt_irrefl 0 hmax_pos
  rw [max_eq_left hndos_pos.le, max_eq_left hcanon_pos.le] at hmax_eq
  exact hmax_eq

/-- **Explicit two-term strong-disorder expansion for the uniform distribution (`Section 7`)**:
for the i.i.d. uniform potential on $[-a, a]$ ($a > 0$) on the Bethe lattice $\mathbb{T}_q$, any
open interval $I = (b_1, b_2)$ with $[b_1 - \delta_0, b_2 + \delta_0] \subset (-a, a)$, and any
$0 < \delta < \delta_0$, there exist $\lambda_0 > 0$ and $C_{3,\delta} > 0$ such that for all
$\lambda \ge \lambda_0$, the root-averaged density of states measure $N_\lambda$ is absolutely
continuous on $\lambda I = (\lambda b_1, \lambda b_2)$ with real-analytic density $n_\lambda(E)$
satisfying
$$n_\lambda(\lambda\xi) =
  \frac{1}{2a}\lambda^{-1} - \frac{q + 1}{2a(a^2 - \xi^2)}\lambda^{-3} + r_{3,\lambda}(\xi)$$
with $|r_{3,\lambda}(\xi)| \le \pi^{-1} C_{3,\delta} \lambda^{-5}$ uniformly for all
$\xi \in (b_1, b_2)$ (and in particular uniformly on every closed subinterval $[c_1, c_2] \subset
(b_1, b_2)$). -/
theorem uniform_strongDisorder_dos_twoTerm_expansion
    (q : ℕ) {a b₁ b₂ δ₀ δ : ℝ} (ha : 0 < a) (hb : b₁ < b₂) (hδ₀ : 0 < δ₀)
    (hleft : -a < b₁ - δ₀) (hright : b₂ + δ₀ < a) (hδ : 0 < δ) (hδlt : δ < δ₀) :
    ∃ (lam₀ C_3δ : ℝ) (n_dos : ℝ → ℝ → ℝ) (r_rem : ℝ → ℝ → ℝ),
      0 < lam₀ ∧ 0 < C_3δ ∧
      (∀ lam ≥ lam₀,
        (dosMeasure q (uniformPotentialMeasure q a) (uniformPotential q a)
          ⟨a, fun x ω₀ ↦ uniformPotential_abs_le q x ω₀⟩ lam).restrict (Ioo (lam * b₁) (lam * b₂)) =
          (volume.restrict (Ioo (lam * b₁) (lam * b₂))).withDensity
            (fun E ↦ ENNReal.ofReal (n_dos lam E))) ∧
      (∀ lam ≥ lam₀,
        (dosMeasure q (uniformPotentialMeasure q a) (uniformPotential q a)
          ⟨a, fun x ω₀ ↦ uniformPotential_abs_le q x ω₀⟩ lam).restrict (Ioo (lam * b₁) (lam * b₂)) ≪
          volume.restrict (Ioo (lam * b₁) (lam * b₂))) ∧
      (∀ lam ≥ lam₀, AnalyticOn ℝ (n_dos lam) (Ioo (lam * b₁) (lam * b₂))) ∧
      (∀ lam ≥ lam₀, ∀ ξ ∈ Ioo b₁ b₂,
        n_dos lam (lam * ξ) =
          (2 * a)⁻¹ * lam⁻¹ - ((q + 1 : ℝ) / (2 * a * (a ^ 2 - ξ ^ 2))) * lam⁻¹ ^ 3 +
            r_rem lam ξ ∧
        |r_rem lam ξ| ≤ Real.pi⁻¹ * C_3δ * lam⁻¹ ^ 5) := by
  have := isProbabilityMeasure_uniformPotentialMeasure q ha
  have := isProbabilityMeasure_uniformSingleSiteMeasure ha
  have hω := isBetheIIDPotential_uniformPotential q ha
  have hρ := hasLocalAnalyticDensity_uniformSingleSiteMeasure ha hb hδ₀ hleft hright
  obtain ⟨lam₀, C_3δ, a_coeff, n_dos, r_rem, hlam₀, hC_3δ, hwd, habs, han, hexp, ha0, ha_odd⟩ :=
    exists_strongDisorder_dos_expansion hω hρ hδ hδlt 3
  refine ⟨lam₀, C_3δ, n_dos, r_rem, hlam₀, hC_3δ, hwd, habs, han, fun lam hlam ξ hξ ↦ ?_⟩
  obtain ⟨heq, hbound⟩ := hexp lam hlam ξ hξ
  have ha0_val : a_coeff 0 ξ = (2 * a)⁻¹ := by
    rw [ha0 ξ hξ]
    simp
  have ha1_val : a_coeff 1 ξ = 0 := ha_odd 1 (by decide) ξ
  have ha3_val : a_coeff 3 ξ = 0 := ha_odd 3 (by decide) ξ
  obtain ⟨C_δ, _, hC⟩ := exists_bound_continuedSingleSiteTransform hρ hδlt
  set K_δ : ℝ := max 1 C_δ * (δ₀ - δ)⁻¹
  set Q_δ : ℝ := (q + 1 : ℝ) * K_δ
  have ha0_canon : dosExpansionCoeff q (uniformSingleSiteMeasure a) b₁ b₂ δ₀
      (fun _ ↦ ((2 * a : ℂ))⁻¹) 0 ξ = (2 * a)⁻¹ := by
    rw [dosExpansionCoeff_zero_eq hρ q hξ]
    simp
  have ha1_canon : dosExpansionCoeff q (uniformSingleSiteMeasure a) b₁ b₂ δ₀
      (fun _ ↦ ((2 * a : ℂ))⁻¹) 1 ξ = 0 :=
    dosExpansionCoeff_of_odd q (uniformSingleSiteMeasure a) b₁ b₂ δ₀ _ (by decide) ξ
  have ha3_canon : dosExpansionCoeff q (uniformSingleSiteMeasure a) b₁ b₂ δ₀
      (fun _ ↦ ((2 * a : ℂ))⁻¹) 3 ξ = 0 :=
    dosExpansionCoeff_of_odd q (uniformSingleSiteMeasure a) b₁ b₂ δ₀ _ ⟨1, by omega⟩ ξ
  -- Identify `a_coeff 2 ξ` via the canonical coefficient `dosExpansionCoeff`
  have ha2_eq_canon : a_coeff 2 ξ =
      dosExpansionCoeff q (uniformSingleSiteMeasure a) b₁ b₂ δ₀
        (fun _ ↦ ((2 * a : ℂ))⁻¹) 2 ξ := by
    by_contra hne
    set d : ℝ := |a_coeff 2 ξ -
      dosExpansionCoeff q (uniformSingleSiteMeasure a) b₁ b₂ δ₀
        (fun _ ↦ ((2 * a : ℂ))⁻¹) 2 ξ|
    have hd_pos : 0 < d := abs_pos.mpr (sub_ne_zero.mpr hne)
    set C_rem : ℝ := Real.pi⁻¹ * (2 * K_δ * Q_δ ^ 4) + Real.pi⁻¹ * C_3δ
    set B_lam : ℝ := max (max lam₀ (2 * Q_δ + 1))
      (max (2 * (q + 1 : ℝ) / δ + 1)
        (max (2 * a * (Real.pi⁻¹ * (2 * K_δ * Q_δ)) + 1) (C_rem / d + 1)))
    have hB_ge_lam₀ : lam₀ ≤ B_lam :=
      (le_max_left _ _).trans (le_max_left _ _)
    have hB_gtQ : 2 * Q_δ < B_lam := by
      have : 2 * Q_δ + 1 ≤ B_lam := (le_max_right _ _).trans (le_max_left _ _)
      linarith
    have hB_gtδ : 2 * (q + 1 : ℝ) / δ < B_lam := by
      have : 2 * (q + 1 : ℝ) / δ + 1 ≤ B_lam := (le_max_left _ _).trans (le_max_right _ _)
      linarith
    have hB_gt_pos : 2 * a * (Real.pi⁻¹ * (2 * K_δ * Q_δ)) < B_lam := by
      have : 2 * a * (Real.pi⁻¹ * (2 * K_δ * Q_δ)) + 1 ≤ B_lam :=
        (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      linarith
    have hB_gtC : C_rem / d < B_lam := by
      have : C_rem / d + 1 ≤ B_lam :=
        (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      linarith
    have hB_pos : 0 < B_lam := lt_of_lt_of_le hlam₀ hB_ge_lam₀
    have hd_eq := ndos_eq_dosDensity_uniform_of_large q ha hb hδ₀ hleft hright hδ hδlt hC
      (hwd B_lam hB_ge_lam₀) (han B_lam hB_ge_lam₀) hB_gtQ hB_gtδ hB_gt_pos hξ
    have heq1 := (hexp B_lam hB_ge_lam₀ ξ hξ).1
    have heq2 := dosDensity_mul_eq_sum_add_remainder q (uniformSingleSiteMeasure a)
      b₁ b₂ δ₀ (fun _ ↦ ((2 * a : ℂ))⁻¹) 3 hB_pos.ne' ξ
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      ha0_val, ha1_val, ha3_val, ha0_canon, ha1_canon, ha3_canon, mul_zero, add_zero]
      at heq1 heq2
    have hdiff : B_lam⁻¹ ^ 3 * (a_coeff 2 ξ -
        dosExpansionCoeff q (uniformSingleSiteMeasure a) b₁ b₂ δ₀
          (fun _ ↦ ((2 * a : ℂ))⁻¹) 2 ξ) =
        dosRemainder q (uniformSingleSiteMeasure a) b₁ b₂ δ₀
          (fun _ ↦ ((2 * a : ℂ))⁻¹) 3 B_lam ξ - r_rem B_lam ξ := by
      linarith
    have h_abs_eq : B_lam⁻¹ ^ 3 * d =
        |dosRemainder q (uniformSingleSiteMeasure a) b₁ b₂ δ₀
          (fun _ ↦ ((2 * a : ℂ))⁻¹) 3 B_lam ξ - r_rem B_lam ξ| := by
      rw [← congrArg abs hdiff, abs_mul, abs_of_pos (pow_pos (inv_pos.mpr hB_pos) 3)]
    have h_abs_le : |dosRemainder q (uniformSingleSiteMeasure a) b₁ b₂ δ₀
        (fun _ ↦ ((2 * a : ℂ))⁻¹) 3 B_lam ξ - r_rem B_lam ξ| ≤ C_rem * B_lam⁻¹ ^ 5 := by
      calc
        |dosRemainder q (uniformSingleSiteMeasure a) b₁ b₂ δ₀
            (fun _ ↦ ((2 * a : ℂ))⁻¹) 3 B_lam ξ - r_rem B_lam ξ|
            ≤ |dosRemainder q (uniformSingleSiteMeasure a) b₁ b₂ δ₀
                (fun _ ↦ ((2 * a : ℂ))⁻¹) 3 B_lam ξ| + |r_rem B_lam ξ| :=
              abs_sub _ _
        _ ≤ Real.pi⁻¹ * (2 * K_δ * Q_δ ^ 4) * B_lam⁻¹ ^ 5 + Real.pi⁻¹ * C_3δ * B_lam⁻¹ ^ 5 :=
              add_le_add (abs_dosRemainder_le hρ.hab hδ hδlt hC q 3 hB_gtQ hξ)
                (hexp B_lam hB_ge_lam₀ ξ hξ).2
        _ = C_rem * B_lam⁻¹ ^ 5 := by dsimp [C_rem]; ring
    have h_mul : d ≤ C_rem * B_lam⁻¹ ^ 2 := by
      have hpos3 : 0 < B_lam⁻¹ ^ 3 := pow_pos (inv_pos.mpr hB_pos) 3
      have h1 : B_lam⁻¹ ^ 3 * d ≤ B_lam⁻¹ ^ 3 * (C_rem * B_lam⁻¹ ^ 2) := by
        calc
          B_lam⁻¹ ^ 3 * d ≤ C_rem * B_lam⁻¹ ^ 5 := by linarith [h_abs_eq, h_abs_le]
          _ = B_lam⁻¹ ^ 3 * (C_rem * B_lam⁻¹ ^ 2) := by ring
      exact le_of_mul_le_mul_left h1 hpos3
    have hB_ge1 : 1 ≤ B_lam := by
      have h0 : 0 ≤ C_rem / d := by
        have : 0 ≤ C_rem := by
          have : 0 ≤ K_δ := mul_nonneg (zero_le_one.trans (le_max_left 1 C_δ))
            (inv_nonneg.mpr (sub_pos.mpr hδlt).le)
          have : 0 ≤ Q_δ := mul_nonneg (by positivity) this
          dsimp [C_rem]
          positivity
        exact div_nonneg this hd_pos.le
      have h1 : C_rem / d + 1 ≤ B_lam :=
        (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      have h2 : 1 ≤ C_rem / d + 1 := le_add_of_nonneg_left h0
      exact h2.trans h1
    have hB_inv_le1 : B_lam⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hB_ge1
    have hB_sq_le : B_lam⁻¹ ^ 2 ≤ B_lam⁻¹ := by
      nlinarith [inv_pos.mpr hB_pos]
    have hC_nonneg : 0 ≤ C_rem := by
      have : 0 ≤ K_δ := mul_nonneg (zero_le_one.trans (le_max_left 1 C_δ))
        (inv_nonneg.mpr (sub_pos.mpr hδlt).le)
      have : 0 ≤ Q_δ := mul_nonneg (by positivity) this
      dsimp [C_rem]
      positivity
    have hcontra : d < d := by
      calc
        d ≤ C_rem * B_lam⁻¹ ^ 2 := h_mul
        _ ≤ C_rem * B_lam⁻¹ := mul_le_mul_of_nonneg_left hB_sq_le hC_nonneg
        _ < d := by
              rw [mul_inv_lt_iff₀ hB_pos]
              have : C_rem < B_lam * d := (div_lt_iff₀ hd_pos).mp hB_gtC
              linarith
    exact lt_irrefl d hcontra
  have ha2_val : a_coeff 2 ξ = -((q + 1 : ℝ) / (2 * a * (a ^ 2 - ξ ^ 2))) :=
    ha2_eq_canon.trans (uniform_dosCoeff_two ha hb hδ₀ hleft hright hξ q)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    ha0_val, ha1_val, ha2_val, ha3_val, mul_zero, add_zero, pow_one] at heq
  have heq' : n_dos lam (lam * ξ) =
      (2 * a)⁻¹ * lam⁻¹ - ((q + 1 : ℝ) / (2 * a * (a ^ 2 - ξ ^ 2))) * lam⁻¹ ^ 3 + r_rem lam ξ := by
    calc
      n_dos lam (lam * ξ) =
          lam⁻¹ * (2 * a)⁻¹ + lam⁻¹ ^ 3 * -((q + 1 : ℝ) / (2 * a * (a ^ 2 - ξ ^ 2))) +
            r_rem lam ξ := heq
      _ = (2 * a)⁻¹ * lam⁻¹ - ((q + 1 : ℝ) / (2 * a * (a ^ 2 - ξ ^ 2))) * lam⁻¹ ^ 3 +
            r_rem lam ξ := by ring
  exact ⟨heq', hbound⟩

/-- Endpoint singularity at $\xi \to a^-$ (`Section 7`, lines 1326–1335): the first nonzero
correction $|a_2(\xi)| = \frac{q + 1}{2a(a^2 - \xi^2)}$ diverges to $+\infty$ as
$\xi \to a^-$, showing that the strong-disorder expansion is not uniform up to the right
endpoint of the support $(-a, a)$. -/
theorem tendsto_abs_uniform_dosCoeff_two_atTop_right (q : ℕ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun ξ : ℝ ↦ |-((q + 1 : ℝ) / (2 * a * (a ^ 2 - ξ ^ 2)))|)
      (𝓝[<] a) atTop := by
  rw [tendsto_atTop]
  intro M
  let B : ℝ := max M 1
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  let δ : ℝ := min a ((q + 1 : ℝ) / (4 * a ^ 2 * B))
  have hδ : 0 < δ := lt_min ha (by positivity)
  filter_upwards [Ioo_mem_nhdsLT (sub_lt_self a hδ)] with ξ hξ
  have hξ_gt0 : 0 < ξ := by
    have : δ ≤ a := min_le_left _ _
    linarith [hξ.1]
  have hξ_lt_a : ξ < a := hξ.2
  have hdiff_pos : 0 < a - ξ := sub_pos.mpr hξ_lt_a
  have hdiff_lt : a - ξ < (q + 1 : ℝ) / (4 * a ^ 2 * B) := by
    have : δ ≤ (q + 1 : ℝ) / (4 * a ^ 2 * B) := min_le_right _ _
    linarith [hξ.1]
  have hsum_lt : a + ξ < 2 * a := by linarith
  have hden_pos : 0 < 2 * a * (a ^ 2 - ξ ^ 2) := by
    have : a ^ 2 - ξ ^ 2 = (a - ξ) * (a + ξ) := by ring
    rw [this]
    positivity
  have hden_lt : 2 * a * (a ^ 2 - ξ ^ 2) < (q + 1 : ℝ) / B := by
    have hfac : a ^ 2 - ξ ^ 2 = (a - ξ) * (a + ξ) := by ring
    rw [hfac]
    calc
      2 * a * ((a - ξ) * (a + ξ))
          < 2 * a * (((q + 1 : ℝ) / (4 * a ^ 2 * B)) * (2 * a)) := by
            refine mul_lt_mul_of_pos_left
              (mul_lt_mul'' hdiff_lt hsum_lt hdiff_pos.le (by positivity)) (by positivity)
      _ = (q + 1 : ℝ) / B := by
            field_simp [ha.ne', hB.ne']
            ring
  have hval_gt : B < (q + 1 : ℝ) / (2 * a * (a ^ 2 - ξ ^ 2)) := by
    rw [lt_div_iff₀ hden_pos]
    have h1 : B * (2 * a * (a ^ 2 - ξ ^ 2)) < B * ((q + 1 : ℝ) / B) :=
      mul_lt_mul_of_pos_left hden_lt hB
    rw [mul_div_cancel₀ _ hB.ne'] at h1
    linarith
  rw [abs_neg, abs_of_pos (by positivity)]
  exact (le_max_left M 1).trans hval_gt.le

/-- Endpoint singularity at $\xi \to (-a)^+$ (`Section 7`, lines 1326–1335): the first nonzero
correction $|a_2(\xi)| = \frac{q + 1}{2a(a^2 - \xi^2)}$ diverges to $+\infty$ as
$\xi \to (-a)^+$, showing that the strong-disorder expansion is not uniform up to the left
endpoint of the support $(-a, a)$. -/
theorem tendsto_abs_uniform_dosCoeff_two_atTop_left (q : ℕ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun ξ : ℝ ↦ |-((q + 1 : ℝ) / (2 * a * (a ^ 2 - ξ ^ 2)))|)
      (𝓝[>] (-a)) atTop := by
  have hcomp :
      (fun ξ : ℝ ↦ |-((q + 1 : ℝ) / (2 * a * (a ^ 2 - ξ ^ 2)))|) =
        (fun t : ℝ ↦ |-((q + 1 : ℝ) / (2 * a * (a ^ 2 - t ^ 2)))|) ∘ (fun ξ : ℝ ↦ -ξ) := by
    ext ξ; simp
  rw [hcomp]
  refine (tendsto_abs_uniform_dosCoeff_two_atTop_right q ha).comp ?_
  have hneg : Tendsto (fun ξ : ℝ ↦ -ξ) (𝓝[>] (-a)) (𝓝[<] (-(-a))) :=
    tendsto_neg_nhdsGT (a := -a)
  simpa using hneg

end UniformTwoTermExpansion

end Papers.arxiv_2605_00478
