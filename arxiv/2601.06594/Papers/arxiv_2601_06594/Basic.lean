module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rolf Schneider, "Radial measures of
   pseudo-cones", arXiv:2601.06594 (v1), https://arxiv.org/abs/2601.06594. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.PseudoCone.Integral

import Mathlib.Analysis.Convex.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Radial Measures, Functional $J_G$, Dual Curvature Measures, and Cone Translates

Core measure-theoretic and geometric definitions from Sections 2 and 4 of Rolf Schneider's
*Radial measures of pseudo-cones* (`arXiv:2601.06594v1`):

- **Radial measures and weight functionals**: spherical domain measure on $\Omega_C$, the base
  measure $\nu_{F,K}$ with density $F \circ \varrho_K$ on $\Omega_C$, its radial Gauss pushforward
  $\mu_{F,K} = (\alpha_K)_\sharp \nu_{F,K}$ supported on $\mathrm{cl}\,\Omega_{C^\circ}$, and the
  radial weight functional $J_G(K) = \int_{\Omega_C} (G \circ \varrho_K)(v)\,\mathrm{d}v$.
- **Dual volumes and dual curvature measures**: $\widetilde{V}_q(K)$ and
  $\widetilde{C}_q(K, \cdot)$ on $\mathrm{cl}\,\Omega_{C^\circ}$, positive homogeneity of
  $\widetilde{V}_q(\lambda K)$ and $\widetilde{C}_q(\lambda K, \cdot)$, and the power-weight
  specialization identities `(2.1)`, `(4.0)`, and `(4.0a)` for $G(x) = x^q$ and $F(x) = |q| x^q$.
- **Boundary concentration for cone translates**: for $z \in C \setminus \{o\}$ in dimension
  $n \ge 2$, $\alpha_{C+z}(v) \notin \Omega_{C^\circ}$ off the single ray $\mathbb{R}_{>0} z$, so
  $\mu_{F, C+z}(\Omega_{C^\circ}) = 0$ and $\widetilde{C}_q(C+z, \Omega_{C^\circ}) = 0$.

## Main declarations

- `sphericalDomainMeasure`, `radialBaseMeasure`, `radialMeasure`, `radialWeightFunctional`,
  `isFiniteMeasure_radialBaseMeasure`, `isFiniteMeasure_radialMeasure`,
  `radialMeasure_compl_closure_omegaDualCone`, `integral_radialMeasure`.
- `dualVolume`, `dualCurvatureMeasurePC`, `isFiniteMeasure_dualCurvatureMeasurePC`,
  `dualCurvatureMeasurePC_compl_closure_omegaDualCone`, `integral_dualCurvatureMeasurePC`,
  `radialMeasure_rpow_eq`, `radialWeightFunctional_rpow_eq`, `dualVolume_smul_pos`,
  `dualCurvatureMeasurePC_smul_pos`, `dualVolume_pos`.
- `isCPseudoCone_vadd_cone`, `radialGaussMapPC_vadd_eq_unit_of_mem_omegaDualCone`,
  `radialMeasure_omegaDualCone_vadd_eq_zero`, `dualCurvatureMeasurePC_omegaDualCone_vadd_eq_zero`.

## Source correspondence

`Radial.measures.tex` (`arXiv:2601.06594v1`):
- Section 2 (`(2.1)`, line 221): `sphericalDomainMeasure`, `radialBaseMeasure`,
  `radialMeasure`, `radialWeightFunctional`, `radialMeasure_rpow_eq`,
  `radialWeightFunctional_rpow_eq`, `radialMeasure_omegaDualCone_vadd_eq_zero`.
- Section 4 (`(4.0)`, `(4.0a)`, line 377, line 447): `dualVolume`,
  `dualCurvatureMeasurePC`, `integral_dualCurvatureMeasurePC`,
  `dualCurvatureMeasurePC_omegaDualCone_vadd_eq_zero`, `dualCurvatureMeasurePC_smul_pos`.
-/

public section

open Convex Filter MeasureTheory Metric Module Set Topology
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2601_06594

/-! ### Private analytic and geometric helpers -/

private lemma ne_zero_of_mem_sphere {E : Type*} [NormedAddCommGroup E]
    (u : Metric.sphere (0 : E) 1) : u.1 ≠ 0 := fun h0 ↦ by
  have h1 := norm_eq_of_mem_sphere u
  simp [h0] at h1

private lemma nontrivial_of_isCPseudoCone {E : Type*} [AddCommMonoid E] [Module ℝ E]
    [TopologicalSpace E] {C : ProperCone ℝ E} {K : Set E} (hK : IsCPseudoCone C K) :
    Nontrivial E :=
  let ⟨y, hy⟩ := hK.nonempty
  ⟨⟨y, 0, fun h0 ↦ hK.zero_notMem (h0 ▸ hy)⟩⟩

private lemma smul_mem_interior_cone' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : ProperCone ℝ E} {x : E} {c : ℝ} (hc : 0 < c) (hx : x ∈ interior (C : Set E)) :
    c • x ∈ interior (C : Set E) :=
  interior_maximal (by rintro _ ⟨z, hz, rfl⟩; exact C.smul_mem (interior_subset hz) hc.le)
    ((Homeomorph.smulOfNeZero c hc.ne').isOpenMap _ isOpen_interior) ⟨x, hx, rfl⟩

private lemma measurableSet_omegaCone {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [OpensMeasurableSpace E] (C : ProperCone ℝ E) :
    MeasurableSet (omegaCone C) :=
  (isOpen_omegaCone C).measurableSet

private lemma measurableSet_omegaDualCone {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (C : ProperCone ℝ E) : MeasurableSet (omegaDualCone C) :=
  (isOpen_omegaDualCone C).measurableSet

private lemma measurableSet_closure_omegaDualCone {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (C : ProperCone ℝ E) : MeasurableSet (closure (omegaDualCone C)) :=
  isClosed_closure.measurableSet

private lemma pseudoConeDist_le_pseudoRadialFun {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {C : ProperCone ℝ E} {K : Set E}
    (hK : IsCPseudoCone C K) {v : Metric.sphere (0 : E) 1} (hv : v ∈ omegaCone C) :
    pseudoConeDist K ≤ pseudoRadialFun K v.1 := by
  obtain ⟨_, hmem, _⟩ :=
    exists_smul_eq_pseudoRadialFun hK.isPseudoCone (omegaCone_subset_omegaConeSet hK hv)
  have hnorm := pseudoConeDist_le_norm hmem
  rwa [norm_smul, Real.norm_of_nonneg (pseudoRadialFun_nonneg K v.1),
    norm_eq_of_mem_sphere v, mul_one] at hnorm

private lemma pseudoRadialFun_pos_of_mem_omegaCone {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {C : ProperCone ℝ E} {K : Set E}
    (hK : IsCPseudoCone C K) {v : Metric.sphere (0 : E) 1} (hv : v ∈ omegaCone C) :
    0 < pseudoRadialFun K v.1 :=
  (exists_smul_eq_pseudoRadialFun hK.isPseudoCone (omegaCone_subset_omegaConeSet hK hv)).1

private lemma aemeasurable_pseudoRadialFun {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {C : ProperCone ℝ E} {K : Set E} (hK : IsCPseudoCone C K)
    (μ : Measure (Metric.sphere (0 : E) 1)) :
    AEMeasurable (fun v : Metric.sphere (0 : E) 1 ↦ pseudoRadialFun K v.1)
      (μ.restrict (omegaCone C)) :=
  (continuousOn_pseudoRadialFun_omegaCone hK).aemeasurable (measurableSet_omegaCone C)

private lemma aemeasurable_radialGaussMapPC_restrict {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] {C : ProperCone ℝ E} {K : Set E}
    (hK : IsCPseudoCone C K) :
    AEMeasurable (radialGaussMapPC K)
      ((volume : Measure E).toSphere.restrict (omegaCone C)) := by
  set μ := (volume : Measure E).toSphere
  rcases (interior (C : Set E)).eq_empty_or_nonempty with hemp | hint
  · have hom_emp : omegaCone C = ∅ := by
      ext v
      simp only [mem_omegaCone, hemp, mem_empty_iff_false]
    rw [hom_emp, Measure.restrict_empty]
    exact aemeasurable_zero_measure
  · set t := toMeasurable μ (singularRadialDirs K)
    have ht_meas : MeasurableSet t := measurableSet_toMeasurable μ (singularRadialDirs K)
    have ht_null : μ t = 0 := by
      rw [measure_toMeasurable]
      exact toSphere_singularRadialDirs_eq_zero hK
    have hcont : ContinuousOn (radialGaussMapPC K) (omegaCone C \ t) :=
      (continuousOn_radialGaussMapPC hK hint).mono
        (Set.sdiff_subset_sdiff_right (subset_toMeasurable μ (singularRadialDirs K)))
    have hae : AEMeasurable (radialGaussMapPC K) (μ.restrict (omegaCone C \ t)) :=
      hcont.aemeasurable ((measurableSet_omegaCone C).diff ht_meas)
    have hcongr : μ.restrict (omegaCone C) = μ.restrict (omegaCone C \ t) := by
      refine Measure.restrict_congr_set ?_
      have hae : ∀ᵐ x ∂μ, x ∉ t := by
        rw [ae_iff]
        simpa using ht_null
      exact hae.mono fun x hx ↦ ⟨fun h ↦ ⟨h, hx⟩, fun h ↦ h.1⟩
    rwa [hcongr]

/-! ### Section 1: Radial measures and weight functionals -/

section RadialMeasureDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasureSpace E]

/-- Spherical Lebesgue measure restricted to the open cone domain $\Omega_C$. -/
noncomputable def sphericalDomainMeasure (C : ProperCone ℝ E) :
    Measure (Metric.sphere (0 : E) 1) :=
  (volume : Measure E).toSphere.restrict (omegaCone C)

theorem sphericalDomainMeasure_def (C : ProperCone ℝ E) :
    sphericalDomainMeasure C = (volume : Measure E).toSphere.restrict (omegaCone C) := by
  unfold sphericalDomainMeasure; rfl

/-- The radial base measure $\nu_{F,K}$ on $\Omega_C$ with density $F \circ \varrho_K$ with
respect to spherical Lebesgue measure. -/
noncomputable def radialBaseMeasure (F : ℝ → ℝ) (C : ProperCone ℝ E) (K : Set E) :
    Measure (Metric.sphere (0 : E) 1) :=
  (sphericalDomainMeasure C).withDensity
    (fun v ↦ ENNReal.ofReal (F (pseudoRadialFun K v.1)))

theorem radialBaseMeasure_def (F : ℝ → ℝ) (C : ProperCone ℝ E) (K : Set E) :
    radialBaseMeasure F C K = (sphericalDomainMeasure C).withDensity
      (fun v ↦ ENNReal.ofReal (F (pseudoRadialFun K v.1))) := by
  unfold radialBaseMeasure; rfl

/-- The $F$-radial measure $\mu_{F,K} = (\alpha_K)_\sharp \nu_{F,K}$ on the unit sphere,
supported on $\mathrm{cl}\,\Omega_{C^\circ}$. -/
noncomputable def radialMeasure (F : ℝ → ℝ) (C : ProperCone ℝ E) (K : Set E) :
    Measure (Metric.sphere (0 : E) 1) :=
  Measure.map (radialGaussMapPC K) (radialBaseMeasure F C K)

theorem radialMeasure_def (F : ℝ → ℝ) (C : ProperCone ℝ E) (K : Set E) :
    radialMeasure F C K = Measure.map (radialGaussMapPC K) (radialBaseMeasure F C K) := by
  unfold radialMeasure; rfl

/-- The radial weight functional $J_G(K) = \int_{\Omega_C} (G \circ \varrho_K)(v)\,\mathrm{d}v$. -/
noncomputable def radialWeightFunctional (G : ℝ → ℝ) (C : ProperCone ℝ E) (K : Set E) : ℝ :=
  ∫ v in omegaCone C, G (pseudoRadialFun K v.1) ∂(volume : Measure E).toSphere

theorem radialWeightFunctional_def (G : ℝ → ℝ) (C : ProperCone ℝ E) (K : Set E) :
    radialWeightFunctional G C K =
      ∫ v in omegaCone C, G (pseudoRadialFun K v.1) ∂(volume : Measure E).toSphere := by
  unfold radialWeightFunctional; rfl

end RadialMeasureDefs

section RadialMeasures

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

instance isFiniteMeasure_sphericalDomainMeasure (C : ProperCone ℝ E) :
    IsFiniteMeasure (sphericalDomainMeasure C) := by
  rw [sphericalDomainMeasure_def]
  infer_instance

/-- The spherical domain measure $\sigma_{n-1}(\Omega_C)$ is strictly positive whenever `C` has
nonempty interior in a nontrivial space. -/
theorem sphericalDomainMeasure_univ_pos [Nontrivial E] {C : ProperCone ℝ E}
    (hint : (interior (C : Set E)).Nonempty) :
    0 < sphericalDomainMeasure C Set.univ := by
  rw [sphericalDomainMeasure_def, Measure.restrict_apply_univ,
    Measure.toSphere_apply' (volume : Measure E) (measurableSet_omegaCone C),
    pos_iff_ne_zero, ne_eq, mul_eq_zero, Nat.cast_eq_zero, not_or]
  refine ⟨Module.finrank_pos.ne', ?_⟩
  rw [← ne_eq, ← pos_iff_ne_zero]
  obtain ⟨p, hp⟩ := hint
  have hq_ex : ∃ q ∈ interior (C : Set E), q ≠ 0 := by
    by_cases hp0 : p = 0
    · obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hp)
      obtain ⟨w, hw0⟩ := exists_ne (0 : E)
      refine ⟨(r / (2 * ‖w‖)) • w, hball ?_,
        smul_ne_zero (div_pos hr (mul_pos two_pos (norm_pos_iff.mpr hw0))).ne' hw0⟩
      rw [Metric.mem_ball, hp0, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (div_pos hr (mul_pos two_pos (norm_pos_iff.mpr hw0))).le,
        div_mul_eq_mul_div, mul_div_mul_right _ _ (norm_ne_zero_iff.mpr hw0)]
      linarith
    · exact ⟨p, hp, hp0⟩
  obtain ⟨q, hq_int, hq0⟩ := hq_ex
  set U : Set E := (Metric.ball (0 : E) 1 \ {0}) ∩ interior (C : Set E)
  have hU_open : IsOpen U := (Metric.isOpen_ball.sdiff isClosed_singleton).inter isOpen_interior
  have hU_ne : U.Nonempty := by
    refine ⟨(1 / (2 * ‖q‖)) • q, ⟨?_, ?_⟩,
      smul_mem_interior_cone' (by positivity) hq_int⟩
    · rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
        one_div, mul_inv_rev, mul_right_comm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hq0), one_mul]
      norm_num
    · exact smul_ne_zero (by positivity) hq0
  have hU_sub : U ⊆ Set.Ioo (0 : ℝ) 1 • (((↑) : Metric.sphere (0 : E) 1 → E) '' omegaCone C) := by
    rintro x ⟨⟨hxball, hx0⟩, hxint⟩
    have hx_ne : x ≠ 0 := by simpa using hx0
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
    have hx_lt : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hxball
    let v : Metric.sphere (0 : E) 1 := ⟨‖x‖⁻¹ • x, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le),
        inv_mul_cancel₀ hx_pos.ne']⟩
    have hv_om : v ∈ omegaCone C := smul_mem_interior_cone' (inv_pos.mpr hx_pos) hxint
    refine ⟨‖x‖, ⟨hx_pos, hx_lt⟩, v.1, ⟨v, hv_om, rfl⟩, ?_⟩
    simp [v, smul_inv_smul₀ hx_pos.ne']
  exact (hU_open.measure_pos volume hU_ne).trans_le (measure_mono hU_sub)

/-- When $F$ is bounded above on $[\mathrm{dist}(o, K), \infty)$, the base measure $\nu_{F,K}$
is finite. -/
theorem isFiniteMeasure_radialBaseMeasure {F : ℝ → ℝ}
    {C : ProperCone ℝ E} {K : Set E} (hK : IsCPseudoCone C K)
    {M : ℝ} (hM : ∀ x ≥ pseudoConeDist K, F x ≤ M) :
    IsFiniteMeasure (radialBaseMeasure F C K) := by
  refine ⟨?_⟩
  rw [radialBaseMeasure_def, withDensity_apply' _ Set.univ]
  have hae : ∀ᵐ v ∂sphericalDomainMeasure C,
      ENNReal.ofReal (F (pseudoRadialFun K v.1)) ≤ ENNReal.ofReal (max M 0) := by
    rw [sphericalDomainMeasure_def, ae_restrict_iff' (measurableSet_omegaCone C)]
    refine Filter.Eventually.of_forall fun v hv ↦ ENNReal.ofReal_le_ofReal ?_
    exact (hM _ (pseudoConeDist_le_pseudoRadialFun hK hv)).trans (le_max_left M 0)
  calc ∫⁻ v in Set.univ, ENNReal.ofReal (F (pseudoRadialFun K v.1)) ∂sphericalDomainMeasure C
      ≤ ∫⁻ _ in Set.univ, ENNReal.ofReal (max M 0) ∂sphericalDomainMeasure C :=
        setLIntegral_mono_ae' MeasurableSet.univ (hae.mono fun _ h _ ↦ h)
    _ = ENNReal.ofReal (max M 0) * sphericalDomainMeasure C Set.univ := by simp
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ Set.univ)

instance isFiniteMeasure_radialMeasure (F : ℝ → ℝ) (C : ProperCone ℝ E) (K : Set E)
    [IsFiniteMeasure (radialBaseMeasure F C K)] :
    IsFiniteMeasure (radialMeasure F C K) := by
  rw [radialMeasure_def]
  infer_instance

/-- The $F$-radial measure $\mu_{F,K}$ assigns zero measure to the complement of
$\mathrm{cl}\,\Omega_{C^\circ}$. -/
theorem radialMeasure_compl_closure_omegaDualCone (F : ℝ → ℝ) {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient) {K : Set E}
    (hK : IsCPseudoCone C K) :
    radialMeasure F C K (closure (omegaDualCone C))ᶜ = 0 := by
  rw [radialMeasure_def, radialBaseMeasure_def, sphericalDomainMeasure_def]
  rw [Measure.map_apply_of_aemeasurable
    ((aemeasurable_radialGaussMapPC_restrict hK).mono_ac (withDensity_absolutelyContinuous _ _))
    (measurableSet_closure_omegaDualCone C).compl]
  rw [withDensity_apply' _ _]
  refine setLIntegral_measure_zero _ _ ?_
  change ∀ᵐ v ∂(volume : Measure E).toSphere.restrict (omegaCone C),
    radialGaussMapPC K v ∈ closure (omegaDualCone C)
  rw [ae_restrict_iff' (measurableSet_omegaCone C)]
  exact Filter.Eventually.of_forall fun v hv_om ↦
    radialGaussMapPC_mem_closure_omegaDualCone hsal hK hv_om

/-- Integration against $\mu_{F,K}$ reduces to spherical integration over $\Omega_C$ against
$g(\alpha_K(v)) F(\varrho_K(v))$. -/
theorem integral_radialMeasure {F : ℝ → ℝ} (hF_meas : Measurable F)
    {C : ProperCone ℝ E} {K : Set E} (hK : IsCPseudoCone C K)
    (hF_nonneg : ∀ x ≥ pseudoConeDist K, 0 ≤ F x)
    {g : Metric.sphere (0 : E) 1 → ℝ} (hg : Continuous g) :
    ∫ u, g u ∂radialMeasure F C K =
      ∫ v in omegaCone C, g (radialGaussMapPC K v) * F (pseudoRadialFun K v.1)
        ∂(volume : Measure E).toSphere := by
  have hae_map : AEMeasurable (radialGaussMapPC K) (radialBaseMeasure F C K) := by
    rw [radialBaseMeasure_def, sphericalDomainMeasure_def]
    exact (aemeasurable_radialGaussMapPC_restrict hK).mono_ac (withDensity_absolutelyContinuous _ _)
  rw [radialMeasure_def, integral_map hae_map hg.aestronglyMeasurable, radialBaseMeasure_def]
  have hF_aem : AEMeasurable (fun v : Metric.sphere (0 : E) 1 ↦
      ENNReal.ofReal (F (pseudoRadialFun K v.1))) (sphericalDomainMeasure C) :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      (hF_meas.comp_aemeasurable (aemeasurable_pseudoRadialFun hK _))
  have hae_nonneg : ∀ᵐ v ∂sphericalDomainMeasure C, 0 ≤ F (pseudoRadialFun K v.1) := by
    rw [sphericalDomainMeasure_def, ae_restrict_iff' (measurableSet_omegaCone C)]
    exact Filter.Eventually.of_forall fun v hv ↦
      hF_nonneg _ (pseudoConeDist_le_pseudoRadialFun hK hv)
  have hae_lt_top : ∀ᵐ v ∂sphericalDomainMeasure C,
      ENNReal.ofReal (F (pseudoRadialFun K v.1)) < ⊤ :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul₀ hF_aem hae_lt_top, sphericalDomainMeasure_def]
  refine setIntegral_congr_ae (measurableSet_omegaCone C) ?_
  rw [sphericalDomainMeasure_def, ae_restrict_iff' (measurableSet_omegaCone C)] at hae_nonneg
  exact hae_nonneg.mono fun v hnn hv ↦ by
    rw [ENNReal.toReal_ofReal (hnn hv), smul_eq_mul, mul_comm]

/-- Integrability of $v \mapsto G(\varrho_K(v))$ on $\Omega_C$ when $G$ is measurable and
bounded on $[\mathrm{dist}(o, K), \infty)$. -/
theorem integrableOn_comp_pseudoRadialFun_omegaCone {G : ℝ → ℝ} (hG_meas : Measurable G)
    {C : ProperCone ℝ E} {K : Set E} (hK : IsCPseudoCone C K)
    {M : ℝ} (hM : ∀ x ≥ pseudoConeDist K, |G x| ≤ M) :
    IntegrableOn (fun v : Metric.sphere (0 : E) 1 ↦ G (pseudoRadialFun K v.1))
      (omegaCone C) (volume : Measure E).toSphere := by
  refine ⟨(hG_meas.comp_aemeasurable (aemeasurable_pseudoRadialFun hK _)).aestronglyMeasurable, ?_⟩
  refine HasFiniteIntegral.of_mem_Icc (a := -max M 0) (b := max M 0) ?_
  rw [ae_restrict_iff' (measurableSet_omegaCone C)]
  refine Filter.Eventually.of_forall fun v hv ↦ ?_
  exact abs_le.mp ((hM _ (pseudoConeDist_le_pseudoRadialFun hK hv)).trans (le_max_left M 0))

end RadialMeasures

/-! ### Section 2: Dual volumes and dual curvature measures -/

section DualCurvatureDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasureSpace E]

/-- The $q$th dual volume
$\widetilde{V}_q(K) = \frac{1}{n} \int_{\Omega_C} \varrho_K(v)^q\,\mathrm{d}v$
of a $C$-pseudo-cone. -/
noncomputable def dualVolume (q : ℝ) (C : ProperCone ℝ E) (K : Set E) : ℝ :=
  (Module.finrank ℝ E : ℝ)⁻¹ *
    ∫ v in omegaCone C, pseudoRadialFun K v.1 ^ q ∂(volume : Measure E).toSphere

theorem dualVolume_def (q : ℝ) (C : ProperCone ℝ E) (K : Set E) :
    dualVolume q C K = (Module.finrank ℝ E : ℝ)⁻¹ *
      ∫ v in omegaCone C, pseudoRadialFun K v.1 ^ q ∂(volume : Measure E).toSphere := by
  unfold dualVolume; rfl

/-- The $q$th dual curvature measure $\widetilde{C}_q(K, \cdot)$ on
$\mathrm{cl}\,\Omega_{C^\circ}$, defined as the pushforward under $\alpha_K$ of
$\frac{1}{n} \varrho_K^q\,\mathrm{d}v|_{\Omega_C}$. -/
noncomputable def dualCurvatureMeasurePC (q : ℝ) (C : ProperCone ℝ E) (K : Set E) :
    Measure (Metric.sphere (0 : E) 1) :=
  radialMeasure (fun x ↦ (Module.finrank ℝ E : ℝ)⁻¹ * x ^ q) C K

theorem dualCurvatureMeasurePC_def (q : ℝ) (C : ProperCone ℝ E) (K : Set E) :
    dualCurvatureMeasurePC q C K =
      radialMeasure (fun x ↦ (Module.finrank ℝ E : ℝ)⁻¹ * x ^ q) C K := by
  unfold dualCurvatureMeasurePC; rfl

end DualCurvatureDefs

section DualCurvatureBasics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasureSpace E]

/-- Identity `(2.1)` / `(4.0a)`: for $G(x) = x^q$, $J_G(K) = n \widetilde{V}_q(K)$. -/
theorem radialWeightFunctional_rpow_eq [Nontrivial E] [FiniteDimensional ℝ E] (q : ℝ)
    (C : ProperCone ℝ E) (K : Set E) :
    radialWeightFunctional (fun x ↦ x ^ q) C K =
      (Module.finrank ℝ E : ℝ) * dualVolume q C K := by
  have hn : (0 : ℝ) < (Module.finrank ℝ E : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  rw [radialWeightFunctional_def, dualVolume_def, ← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul]

/-- Positive homogeneity of $\widetilde{V}_q(\lambda K) = \lambda^q \widetilde{V}_q(K)$ for
$\lambda > 0$. -/
theorem dualVolume_smul_pos [BorelSpace E] (q : ℝ) (C : ProperCone ℝ E) (K : Set E)
    {c : ℝ} (hc : 0 < c) :
    dualVolume q C (c • K) = c ^ q * dualVolume q C K := by
  rw [dualVolume_def, dualVolume_def]
  have hcongr : ∫ v in omegaCone C, pseudoRadialFun (c • K) v.1 ^ q ∂(volume : Measure E).toSphere =
      ∫ v in omegaCone C, c ^ q * pseudoRadialFun K v.1 ^ q ∂(volume : Measure E).toSphere := by
    refine setIntegral_congr_fun (measurableSet_omegaCone C) fun v _ ↦ ?_
    rw [pseudoRadialFun_set_smul hc K v.1, Real.mul_rpow hc.le (pseudoRadialFun_nonneg K v.1)]
  rw [hcongr, integral_const_mul]
  ring

end DualCurvatureBasics

private lemma isPseudoOuterNormal_smul_pos_iff' {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : Set E} {c : ℝ} (hc : 0 < c) {y u : E} :
    IsPseudoOuterNormal (c • K) (c • y) u ↔ IsPseudoOuterNormal K y u := by
  have hfr : c • y ∈ frontier (c • K) ↔ y ∈ frontier K := by
    have himg : ((Homeomorph.smulOfNeZero c hc.ne') '' K) = c • K := rfl
    rw [← himg, ← (Homeomorph.smulOfNeZero c hc.ne').image_frontier K]
    exact ⟨fun ⟨z, hz, hzy⟩ ↦ (smul_right_injective E hc.ne' hzy) ▸ hz, fun hy ↦ ⟨y, hy, rfl⟩⟩
  simp only [isPseudoOuterNormal_iff, hfr]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h z hz
    have h1 := h (c • z) (Set.smul_mem_smul_set hz)
    rw [← smul_sub, real_inner_smul_left] at h1
    exact nonpos_of_mul_nonpos_right h1 hc
  · intro h z' hz'
    rcases Set.mem_smul_set.mp hz' with ⟨z, hz, rfl⟩
    rw [← smul_sub, real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos hc.le (h z hz)

private lemma radialGaussMapPC_smul_pos_of_notMem_singularRadialDirs {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    {C : ProperCone ℝ E} {K : Set E} (hK : IsCPseudoCone C K) {c : ℝ} (hc : 0 < c)
    {v : Metric.sphere (0 : E) 1} (hv : v ∈ omegaCone C) (hns : v ∉ singularRadialDirs K) :
    radialGaussMapPC (c • K) v = radialGaussMapPC K v := by
  have hmap : pseudoRadialMap (c • K) v = c • pseudoRadialMap K v := by
    rw [pseudoRadialMap_def, pseudoRadialMap_def, pseudoRadialFun_set_smul hc K v.1, mul_smul]
  have h1 : IsPseudoOuterNormal K (pseudoRadialMap K v) (radialGaussMapPC (c • K) v).1 := by
    rw [← isPseudoOuterNormal_smul_pos_iff' hc, ← hmap]
    exact isPseudoOuterNormal_radialGaussMapPC (hK.smul_pos hc) hv
  have hfr : pseudoRadialMap K v ∈ frontier K \ singularBoundary K :=
    ⟨pseudoRadialMap_mem_frontier hK.isPseudoCone (omegaCone_subset_omegaConeSet hK hv),
      fun hsing ↦ hns (mem_singularRadialDirs.mpr hsing)⟩
  exact eq_sphericalImageMap_of_isPseudoOuterNormal hfr h1

section DualCurvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- For $q \le 0$ and any $C$-pseudo-cone $K$, $\widetilde{C}_q(K, \cdot)$ is a finite measure. -/
theorem isFiniteMeasure_dualCurvatureMeasurePC {q : ℝ} (hq : q ≤ 0)
    {C : ProperCone ℝ E} {K : Set E} (hK : IsCPseudoCone C K) :
    IsFiniteMeasure (dualCurvatureMeasurePC q C K) := by
  rw [dualCurvatureMeasurePC_def, radialMeasure_def]
  have hdist : 0 < pseudoConeDist K := hK.isPseudoCone.pseudoConeDist_pos
  have hfin : IsFiniteMeasure
      (radialBaseMeasure (fun x ↦ (Module.finrank ℝ E : ℝ)⁻¹ * x ^ q) C K) :=
    isFiniteMeasure_radialBaseMeasure hK fun x hx ↦
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hdist hx hq) (by positivity)
  infer_instance

/-- $\widetilde{C}_q(K, \cdot)$ is concentrated on $\mathrm{cl}\,\Omega_{C^\circ}$. -/
theorem dualCurvatureMeasurePC_compl_closure_omegaDualCone (q : ℝ) {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient) {K : Set E}
    (hK : IsCPseudoCone C K) :
    dualCurvatureMeasurePC q C K (closure (omegaDualCone C))ᶜ = 0 :=
  radialMeasure_compl_closure_omegaDualCone _ hsal hK

/-- Change-of-variables identity for $\widetilde{C}_q(K, \cdot)$ against continuous functions on
the unit sphere. -/
theorem integral_dualCurvatureMeasurePC (q : ℝ)
    {C : ProperCone ℝ E} {K : Set E} (hK : IsCPseudoCone C K)
    {g : Metric.sphere (0 : E) 1 → ℝ} (hg : Continuous g) :
    ∫ u, g u ∂dualCurvatureMeasurePC q C K =
      (Module.finrank ℝ E : ℝ)⁻¹ *
        ∫ v in omegaCone C, g (radialGaussMapPC K v) * pseudoRadialFun K v.1 ^ q
          ∂(volume : Measure E).toSphere := by
  have hdist : 0 < pseudoConeDist K := hK.isPseudoCone.pseudoConeDist_pos
  rw [dualCurvatureMeasurePC_def,
    integral_radialMeasure (by measurability) hK
      (fun x hx ↦ mul_nonneg (by positivity) (Real.rpow_nonneg (hdist.le.trans hx) q)) hg,
    ← integral_const_mul]
  refine setIntegral_congr_fun (measurableSet_omegaCone C) fun v _ ↦ ?_
  ring

/-- Identity `(4.0)`: for any Borel set $\omega \subseteq S^{n-1}$ and $q \le 0$,
$\widetilde{C}_q(K, \omega) = \mathrm{ENNReal.ofReal}\!\left(\frac{1}{n}
\int_{v \in \Omega_C \cap \alpha_K^{-1}(\omega)} \varrho_K(v)^q\,\mathrm{d}v\right)$. -/
theorem dualCurvatureMeasurePC_apply {q : ℝ} (hq : q ≤ 0)
    {C : ProperCone ℝ E} {K : Set E} (hK : IsCPseudoCone C K)
    {ω : Set (Metric.sphere (0 : E) 1)} (hω : MeasurableSet ω) :
    dualCurvatureMeasurePC q C K ω =
      ENNReal.ofReal ((Module.finrank ℝ E : ℝ)⁻¹ *
        ∫ v in omegaCone C ∩ radialGaussMapPC K ⁻¹' ω, pseudoRadialFun K v.1 ^ q
          ∂(volume : Measure E).toSphere) := by
  have : Nontrivial E := nontrivial_of_isCPseudoCone hK
  have hn : (0 : ℝ) < (Module.finrank ℝ E : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hdist : 0 < pseudoConeDist K := hK.isPseudoCone.pseudoConeDist_pos
  have hae_map :
      AEMeasurable (radialGaussMapPC K)
        (radialBaseMeasure (fun x ↦ (Module.finrank ℝ E : ℝ)⁻¹ * x ^ q) C K) := by
    rw [radialBaseMeasure_def, sphericalDomainMeasure_def]
    exact (aemeasurable_radialGaussMapPC_restrict hK).mono_ac (withDensity_absolutelyContinuous _ _)
  rw [dualCurvatureMeasurePC_def, radialMeasure_def,
    Measure.map_apply_of_aemeasurable hae_map hω, radialBaseMeasure_def, withDensity_apply' _ _,
    sphericalDomainMeasure_def, Measure.restrict_restrict' (measurableSet_omegaCone C),
    Set.inter_comm]
  have hint_pos :
      ∀ᵐ v ∂(volume : Measure E).toSphere.restrict (omegaCone C ∩ radialGaussMapPC K ⁻¹' ω),
        0 ≤ (Module.finrank ℝ E : ℝ)⁻¹ * pseudoRadialFun K v.1 ^ q := by
    refine Filter.Eventually.of_forall fun v ↦ ?_
    exact mul_nonneg (inv_nonneg.mpr hn.le) (Real.rpow_nonneg (pseudoRadialFun_nonneg K v.1) q)
  have hinteg :
      IntegrableOn (fun v : Metric.sphere (0 : E) 1 ↦
          (Module.finrank ℝ E : ℝ)⁻¹ * pseudoRadialFun K v.1 ^ q)
        (omegaCone C ∩ radialGaussMapPC K ⁻¹' ω) (volume : Measure E).toSphere := by
    have hbase := integrableOn_comp_pseudoRadialFun_omegaCone (G := fun x : ℝ ↦ x ^ q)
      (measurable_id.pow_const q) hK (M := pseudoConeDist K ^ q) fun x hx ↦ by
        rw [abs_of_nonneg (Real.rpow_nonneg (hdist.le.trans hx) q)]
        exact Real.rpow_le_rpow_of_nonpos hdist hx hq
    exact (hbase.mono_set Set.inter_subset_left).const_mul (Module.finrank ℝ E : ℝ)⁻¹
  rw [← ofReal_integral_eq_lintegral_ofReal hinteg hint_pos, integral_const_mul]

/-- Change-of-variables identity (`Radial.measures.tex`, line 378) for measurable functions
$g : \mathrm{cl}\,\Omega_{C^\circ} \to \mathbb{R}$ and $q \in \mathbb{R}$:
$\int_{\mathrm{cl}\,\Omega_{C^\circ}} g(u)\,\widetilde{C}_q(K, \mathrm{d}u) =
\frac{1}{n} \int_{\Omega_C} g(\alpha_K(v)) \varrho_K(v)^q\,\mathrm{d}v$. -/
theorem integral_dualCurvatureMeasurePC_of_measurable (q : ℝ)
    {C : ProperCone ℝ E} (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    {K : Set E} (hK : IsCPseudoCone C K)
    {g : Metric.sphere (0 : E) 1 → ℝ} (hg_meas : Measurable g) :
    ∫ u in closure (omegaDualCone C), g u ∂dualCurvatureMeasurePC q C K =
      (Module.finrank ℝ E : ℝ)⁻¹ *
        ∫ v in omegaCone C, g (radialGaussMapPC K v) * pseudoRadialFun K v.1 ^ q
          ∂(volume : Measure E).toSphere := by
  have hae_compl : ∀ᵐ u ∂dualCurvatureMeasurePC q C K,
      u ∉ closure (omegaDualCone C) → g u = 0 := by
    have hae_mem : ∀ᵐ u ∂dualCurvatureMeasurePC q C K, u ∈ closure (omegaDualCone C) := by
      rw [ae_iff]
      exact dualCurvatureMeasurePC_compl_closure_omegaDualCone q hsal hK
    exact hae_mem.mono fun u hu hnot ↦ absurd hu hnot
  have hset_eq :
      ∫ u in closure (omegaDualCone C), g u ∂dualCurvatureMeasurePC q C K =
        ∫ u, g u ∂dualCurvatureMeasurePC q C K :=
    setIntegral_eq_integral_of_ae_compl_eq_zero hae_compl
  have hae_map :
      AEMeasurable (radialGaussMapPC K)
        (radialBaseMeasure (fun x ↦ (Module.finrank ℝ E : ℝ)⁻¹ * x ^ q) C K) := by
    rw [radialBaseMeasure_def, sphericalDomainMeasure_def]
    exact (aemeasurable_radialGaussMapPC_restrict hK).mono_ac (withDensity_absolutelyContinuous _ _)
  rw [hset_eq, dualCurvatureMeasurePC_def, radialMeasure_def,
    integral_map hae_map hg_meas.aestronglyMeasurable, radialBaseMeasure_def]
  have hF_aem : AEMeasurable (fun v : Metric.sphere (0 : E) 1 ↦
      ENNReal.ofReal ((Module.finrank ℝ E : ℝ)⁻¹ * pseudoRadialFun K v.1 ^ q))
      (sphericalDomainMeasure C) :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      ((measurable_const.mul (measurable_id.pow_const q)).comp_aemeasurable
        (aemeasurable_pseudoRadialFun hK _))
  have hae_nonneg : ∀ᵐ v ∂sphericalDomainMeasure C,
      0 ≤ (Module.finrank ℝ E : ℝ)⁻¹ * pseudoRadialFun K v.1 ^ q := by
    rw [sphericalDomainMeasure_def, ae_restrict_iff' (measurableSet_omegaCone C)]
    exact Filter.Eventually.of_forall fun v _ ↦
      mul_nonneg (by positivity) (Real.rpow_nonneg (pseudoRadialFun_nonneg K v.1) q)
  have hae_lt_top : ∀ᵐ v ∂sphericalDomainMeasure C,
      ENNReal.ofReal ((Module.finrank ℝ E : ℝ)⁻¹ * pseudoRadialFun K v.1 ^ q) < ⊤ :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul₀ hF_aem hae_lt_top, sphericalDomainMeasure_def,
    ← integral_const_mul]
  refine setIntegral_congr_ae (measurableSet_omegaCone C) ?_
  rw [sphericalDomainMeasure_def, ae_restrict_iff' (measurableSet_omegaCone C)] at hae_nonneg
  exact hae_nonneg.mono fun v hnn hv ↦ by
    rw [ENNReal.toReal_ofReal (hnn hv), smul_eq_mul]
    ring

/-- Identity `(2.1)` / `(4.0)`: for $G(x) = x^q$ and $F(x) = |q| x^q$ ($q \in \mathbb{R}$),
$\mu_{F,K} = (|q| n) \cdot \widetilde{C}_q(K, \cdot)$. -/
theorem radialMeasure_rpow_eq [Nontrivial E] (q : ℝ)
    (C : ProperCone ℝ E) {K : Set E} (hK : IsCPseudoCone C K) :
    radialMeasure (fun x ↦ |q| * x ^ q) C K =
      ENNReal.ofReal (|q| * (Module.finrank ℝ E : ℝ)) • dualCurvatureMeasurePC q C K := by
  have hn : (0 : ℝ) < (Module.finrank ℝ E : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  rw [dualCurvatureMeasurePC_def, radialMeasure_def, radialMeasure_def, ← Measure.map_smul]
  · congr 1
    refine Measure.ext fun s hs ↦ ?_
    have haem : AEMeasurable (fun v : Metric.sphere (0 : E) 1 ↦
        ENNReal.ofReal ((Module.finrank ℝ E : ℝ)⁻¹ * pseudoRadialFun K v.1 ^ q))
        ((sphericalDomainMeasure C).restrict s) :=
      ENNReal.measurable_ofReal.comp_aemeasurable
        ((measurable_const.mul (measurable_id.pow_const q)).comp_aemeasurable
          ((aemeasurable_pseudoRadialFun hK _).restrict))
    rw [radialBaseMeasure_def, radialBaseMeasure_def, smul_apply,
      withDensity_apply _ hs, withDensity_apply _ hs, smul_eq_mul,
      ← lintegral_const_mul'' _ haem]
    refine setLIntegral_congr_fun hs fun v _ ↦ ?_
    rw [← ENNReal.ofReal_mul (mul_nonneg (abs_nonneg q) hn.le)]
    congr 1
    field_simp [hn.ne']
  · rw [radialBaseMeasure_def, sphericalDomainMeasure_def]
    exact (aemeasurable_radialGaussMapPC_restrict hK).mono_ac (withDensity_absolutelyContinuous _ _)

/-- Positivity of $\widetilde{V}_q(K)$ for $q \le 0$ and any $C$-pseudo-cone $K$ when $C$ has
nonempty interior. -/
theorem dualVolume_pos [Nontrivial E] {q : ℝ} (hq : q ≤ 0) {C : ProperCone ℝ E}
    (hint : (interior (C : Set E)).Nonempty) {K : Set E} (hK : IsCPseudoCone C K) :
    0 < dualVolume q C K := by
  have hn : (0 : ℝ) < (Module.finrank ℝ E : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hdist : 0 < pseudoConeDist K := hK.isPseudoCone.pseudoConeDist_pos
  rw [dualVolume_def]
  refine mul_pos (inv_pos.mpr hn) ?_
  have hint_pos : ∀ᵐ v ∂(volume : Measure E).toSphere.restrict (omegaCone C),
      0 < pseudoRadialFun K v.1 ^ q := by
    rw [ae_restrict_iff' (measurableSet_omegaCone C)]
    exact Filter.Eventually.of_forall fun v hv ↦
      Real.rpow_pos_of_pos (pseudoRadialFun_pos_of_mem_omegaCone hK hv) q
  have hinteg : IntegrableOn (fun v : Metric.sphere (0 : E) 1 ↦ pseudoRadialFun K v.1 ^ q)
      (omegaCone C) (volume : Measure E).toSphere :=
    integrableOn_comp_pseudoRadialFun_omegaCone (G := fun x : ℝ ↦ x ^ q)
      (measurable_id.pow_const q) hK (M := pseudoConeDist K ^ q) fun x hx ↦ by
        rw [abs_of_nonneg (Real.rpow_nonneg (hdist.le.trans hx) q)]
        exact Real.rpow_le_rpow_of_nonpos hdist hx hq
  rw [setIntegral_pos_iff_support_of_nonneg_ae (hint_pos.mono fun _ h ↦ h.le) hinteg]
  have hsub : omegaCone C ⊆
      Function.support (fun v : Metric.sphere (0 : E) 1 ↦ pseudoRadialFun K v.1 ^ q) ∩
        omegaCone C := fun v hv ↦
    ⟨(Real.rpow_pos_of_pos (pseudoRadialFun_pos_of_mem_omegaCone hK hv) q).ne', hv⟩
  have hpos_meas : 0 < (volume : Measure E).toSphere (omegaCone C) := by
    have h := sphericalDomainMeasure_univ_pos (E := E) hint
    rwa [sphericalDomainMeasure_def, Measure.restrict_apply_univ] at h
  exact hpos_meas.trans_le (measure_mono hsub)

/-- Positive homogeneity of
$\widetilde{C}_q(\lambda K, \cdot) = \lambda^q \widetilde{C}_q(K, \cdot)$ for $\lambda > 0$. -/
theorem dualCurvatureMeasurePC_smul_pos [Nontrivial E] (q : ℝ)
    {C : ProperCone ℝ E} {K : Set E} (hK : IsCPseudoCone C K) {c : ℝ} (hc : 0 < c) :
    dualCurvatureMeasurePC q C (c • K) =
      ENNReal.ofReal (c ^ q) • dualCurvatureMeasurePC q C K := by
  rw [dualCurvatureMeasurePC_def, dualCurvatureMeasurePC_def, radialMeasure_def,
    radialMeasure_def, ← Measure.map_smul]
  · have hae : radialGaussMapPC (c • K) =ᵐ[radialBaseMeasure
        (fun x ↦ (Module.finrank ℝ E : ℝ)⁻¹ * x ^ q) C (c • K)] radialGaussMapPC K := by
      rw [radialBaseMeasure_def, sphericalDomainMeasure_def]
      refine (withDensity_absolutelyContinuous _ _) ?_
      change ∀ᵐ v ∂(volume : Measure E).toSphere.restrict (omegaCone C),
        radialGaussMapPC (c • K) v = radialGaussMapPC K v
      rw [ae_restrict_iff' (measurableSet_omegaCone C)]
      have hnull : (volume : Measure E).toSphere (singularRadialDirs K) = 0 :=
        toSphere_singularRadialDirs_eq_zero hK
      have hae_ns : ∀ᵐ v ∂(volume : Measure E).toSphere, v ∉ singularRadialDirs K := by
        rw [ae_iff]; simp only [not_not, Set.ofPred_mem_eq]; exact hnull
      exact hae_ns.mono fun v hns hv ↦
        radialGaussMapPC_smul_pos_of_notMem_singularRadialDirs hK hc hv hns
    rw [Measure.map_congr hae]
    congr 1
    refine Measure.ext fun s hs ↦ ?_
    have haem : AEMeasurable (fun v : Metric.sphere (0 : E) 1 ↦
        ENNReal.ofReal ((Module.finrank ℝ E : ℝ)⁻¹ * pseudoRadialFun K v.1 ^ q))
        ((sphericalDomainMeasure C).restrict s) :=
      ENNReal.measurable_ofReal.comp_aemeasurable
        ((measurable_const.mul (measurable_id.pow_const q)).comp_aemeasurable
          ((aemeasurable_pseudoRadialFun hK _).restrict))
    rw [radialBaseMeasure_def, radialBaseMeasure_def, smul_apply,
      withDensity_apply _ hs, withDensity_apply _ hs, smul_eq_mul,
      ← lintegral_const_mul'' _ haem]
    refine setLIntegral_congr_fun hs fun v _ ↦ ?_
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hc.le q)]
    congr 1
    rw [pseudoRadialFun_set_smul hc K v.1, Real.mul_rpow hc.le (pseudoRadialFun_nonneg K v.1)]
    ring
  · rw [radialBaseMeasure_def, sphericalDomainMeasure_def]
    exact (aemeasurable_radialGaussMapPC_restrict hK).mono_ac (withDensity_absolutelyContinuous _ _)

end DualCurvature

/-! ### Section 3: Boundary concentration of radial measures for cone translates -/

section ConeTranslates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For a salient proper cone $C$ and $z \in C \setminus \{o\}$, the translate $C + z$ is a
$C$-pseudo-cone. -/
theorem isCPseudoCone_vadd_cone {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient) {z : E} (hzC : z ∈ C) (hz0 : z ≠ 0) :
    IsCPseudoCone C (z +ᵥ (C : Set E)) := by
  refine ⟨⟨⟨z, ⟨0, C.zero_mem, by simp⟩⟩,
    (Homeomorph.vadd z).isClosed_image.mpr C.isClosed,
    C.convex.vadd z, fun h0 ↦ ?_, fun y hy r hr ↦ ?_⟩, ?_⟩
  · rcases Set.mem_vadd_set.mp h0 with ⟨c, hc, hcz⟩
    rw [vadd_eq_add] at hcz
    have hneg : -z ∈ C := by
      have : c = -z := eq_neg_of_add_eq_zero_right hcz
      rwa [← this]
    exact hsal z hzC hz0 hneg
  · rcases Set.mem_vadd_set.mp hy with ⟨c, hc, rfl⟩
    rw [vadd_eq_add]
    refine Set.mem_vadd_set.mpr ⟨(r - 1) • z + r • c,
      C.add_mem (C.smul_mem hzC (sub_nonneg.mpr hr)) (C.smul_mem hc (zero_le_one.trans hr)), ?_⟩
    rw [vadd_eq_add, smul_add, sub_smul, one_smul]
    abel
  · ext w
    simp only [Set.mem_recessionCone]
    constructor
    · intro hw
      obtain ⟨c, hc, hcw⟩ := Set.mem_vadd_set.mp
        (hw z (Set.mem_vadd_set.mpr ⟨0, C.zero_mem, by simp⟩) 1 zero_le_one)
      rw [vadd_eq_add, one_smul] at hcw
      have hwc : w = c := add_left_cancel hcw.symm
      rwa [hwc]
    · intro hw y hy t ht
      rcases Set.mem_vadd_set.mp hy with ⟨c, hc, rfl⟩
      refine Set.mem_vadd_set.mpr ⟨c + t • w, C.add_mem hc (C.smul_mem hw ht), ?_⟩
      simp only [vadd_eq_add, add_assoc]

/-- For $z \in C \setminus \{o\}$ and $v \in \Omega_C$, if $\alpha_{C+z}(v) \in \Omega_{C^\circ}$,
then $v$ lies on the ray $\mathbb{R}_{>0} z$, i.e., $v = \|z\|^{-1} z$. -/
theorem radialGaussMapPC_vadd_eq_unit_of_mem_omegaDualCone [FiniteDimensional ℝ E]
    {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient) {z : E} (hzC : z ∈ C) (hz0 : z ≠ 0)
    {v : Metric.sphere (0 : E) 1} (hv : v ∈ omegaCone C)
    (hu : radialGaussMapPC (z +ᵥ (C : Set E)) v ∈ omegaDualCone C) :
    v.1 = ‖z‖⁻¹ • z := by
  have hK : IsCPseudoCone C (z +ᵥ (C : Set E)) := isCPseudoCone_vadd_cone hsal hzC hz0
  have hnor := isPseudoOuterNormal_radialGaussMapPC hK hv
  obtain ⟨c, hc, hcy⟩ := Set.mem_vadd_set.mp (hnor.mem hK.isClosed)
  rw [vadd_eq_add] at hcy
  have hz_mem : z ∈ z +ᵥ (C : Set E) :=
    ⟨0, C.zero_mem, by dsimp only; rw [vadd_eq_add, add_zero]⟩
  have hle := hnor.inner_sub_le hz_mem
  rw [← hcy, sub_add_eq_sub_sub, sub_self, zero_sub, inner_neg_left,
    neg_nonpos, real_inner_comm] at hle
  have hc0 : c = 0 := by
    by_contra hc_ne
    linarith [(interior_polarCone_iff C (radialGaussMapPC (z +ᵥ (C : Set E)) v).1).mp hu c hc hc_ne]
  rw [hc0, add_zero, pseudoRadialMap_def] at hcy
  have hnorm : pseudoRadialFun (z +ᵥ (C : Set E)) v.1 = ‖z‖ := by
    have := congrArg norm hcy.symm
    rwa [norm_smul, Real.norm_of_nonneg (pseudoRadialFun_nonneg _ v.1),
      norm_eq_of_mem_sphere v, mul_one] at this
  have hpos := pseudoRadialFun_pos_of_mem_omegaCone hK hv
  have h1 := congrArg (fun x : E ↦ (pseudoRadialFun (z +ᵥ (C : Set E)) v.1)⁻¹ • x) hcy
  rw [smul_smul, inv_mul_cancel₀ hpos.ne', one_smul, hnorm] at h1
  exact h1.symm

/-- In dimension $n \ge 2$, for any $z \in C \setminus \{o\}$, the $F$-radial measure
$\mu_{F, C+z}$ vanishes on the open dual domain $\Omega_{C^\circ}$. -/
theorem radialMeasure_omegaDualCone_vadd_eq_zero [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] (hdim : 2 ≤ Module.finrank ℝ E)
    (F : ℝ → ℝ) {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient) {z : E} (hzC : z ∈ C) (hz0 : z ≠ 0) :
    radialMeasure F C (z +ᵥ (C : Set E)) (omegaDualCone C) = 0 := by
  have hK : IsCPseudoCone C (z +ᵥ (C : Set E)) := isCPseudoCone_vadd_cone hsal hzC hz0
  rw [radialMeasure_def, radialBaseMeasure_def, sphericalDomainMeasure_def]
  rw [Measure.map_apply_of_aemeasurable
    ((aemeasurable_radialGaussMapPC_restrict hK).mono_ac (withDensity_absolutelyContinuous _ _))
    (measurableSet_omegaDualCone C)]
  rw [withDensity_apply' _ _]
  refine setLIntegral_measure_zero _ _ ?_
  let u₀ : Metric.sphere (0 : E) 1 := ⟨‖z‖⁻¹ • z, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg z)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz0)]⟩
  have hu₀_null : (volume : Measure E).toSphere ({u₀} : Set (Metric.sphere (0 : E) 1)) = 0 := by
    rw [Measure.toSphere_apply' (volume : Measure E) (measurableSet_singleton u₀)]
    have hray : Set.Ioo (0 : ℝ) 1 • (((↑) : Metric.sphere (0 : E) 1 → E) '' ({u₀})) ⊆
        (Submodule.span ℝ ({u₀.1} : Set E) : Set E) := by
      rintro _ ⟨t, _, _, ⟨_, rfl, rfl⟩, rfl⟩
      exact Submodule.smul_mem _ t (Submodule.subset_span rfl)
    have hne_top : Submodule.span ℝ ({u₀.1} : Set E) ≠ ⊤ := by
      intro htop
      have hfr := congrArg (fun p : Submodule ℝ E ↦ Module.finrank ℝ p) htop
      rw [finrank_span_singleton (ne_zero_of_mem_sphere u₀), finrank_top] at hfr
      omega
    have hvol0 : volume (Submodule.span ℝ ({u₀.1} : Set E) : Set E) = 0 :=
      Measure.addHaar_submodule volume _ hne_top
    rw [measure_mono_null hray hvol0, mul_zero]
  have hae_notMem : ∀ᵐ v ∂(volume : Measure E).toSphere.restrict (omegaCone C),
      radialGaussMapPC (z +ᵥ (C : Set E)) v ∉ omegaDualCone C := by
    rw [ae_restrict_iff' (measurableSet_omegaCone C)]
    have hae_ne : ∀ᵐ v ∂(volume : Measure E).toSphere,
        v ∉ ({u₀} : Set (Metric.sphere (0 : E) 1)) := by
      rw [ae_iff]; simp only [not_not, Set.ofPred_mem_eq]; exact hu₀_null
    exact hae_ne.mono fun v hne hv_om hv_pre ↦ hne (by
      ext; exact radialGaussMapPC_vadd_eq_unit_of_mem_omegaDualCone hsal hzC hz0 hv_om hv_pre)
  have hae_zero := ae_iff.mp hae_notMem
  simp only [not_not] at hae_zero
  exact hae_zero

/-- In dimension $n \ge 2$, for any $z \in C \setminus \{o\}$, the $q$th dual curvature measure
$\widetilde{C}_q(C+z, \cdot)$ vanishes on $\Omega_{C^\circ}$. -/
theorem dualCurvatureMeasurePC_omegaDualCone_vadd_eq_zero [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] (hdim : 2 ≤ Module.finrank ℝ E)
    (q : ℝ) {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient) {z : E} (hzC : z ∈ C) (hz0 : z ≠ 0) :
    dualCurvatureMeasurePC q C (z +ᵥ (C : Set E)) (omegaDualCone C) = 0 :=
  radialMeasure_omegaDualCone_vadd_eq_zero hdim _ hsal hzC hz0

end ConeTranslates

end Papers.arxiv_2601_06594
