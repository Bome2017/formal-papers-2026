module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michel Crouzeix, Anne Greenbaum, "Update
   to: Spectral sets: Numerical range and beyond", arXiv:2609.22460,
   https://arxiv.org/abs/2609.22460. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_22460.AnnulusAndTwoDisks
public import Papers.arxiv_2609_22460.KernelLowerBounds
public import Papers.arxiv_2609_22460.ModifiedDoubleLayerTheorem

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Cutout Spectral Sets and Numerical-Radius Annulus Bounds

This module formalizes Sections 4.2, 4.3, and 4.4 (lines 314–381) of Michel Crouzeix and Anne
Greenbaum, *Update to: Spectral sets: Numerical range and beyond* (`arXiv:2609.22460`), proving
the geometric circular arc-length bound $|S| \le 2\pi r$ from arclength parameterization and
injectivity (`volume_restrict_le_two_pi_mul_of_arc`).

## Main declarations

- **Section 4.2 (`ConvexCutoutDisk`)**:
  `Complex.RectifiableBoundaryDomain.volume_restrict_le_two_pi_mul_of_arc`,
  `Complex.RectifiableBoundaryDomain.isKSpectralSet_closure_convexCutoutDisk`,
  `Complex.RectifiableBoundaryDomain.convexCutoutDisk_const_le_four`,
  `Complex.RectifiableBoundaryDomain.isKSpectralSet_closure_convexCutoutDisk_four`.
- **Section 4.3 (`AnnulusNumericalRadius`)**:
  `ContinuousLinearMap.isKSpectralSet_closedConcentricAnnulus_four_of_numericalRadius`.
- **Section 4.4 (`ConvexCutoutMultiDisk`)**:
  `Complex.RectifiableBoundaryDomain.cutoutMultiDiskWeight`,
  `Complex.RectifiableBoundaryDomain.cutoutMultiDiskWeight_def`,
  `Complex.RectifiableBoundaryDomain.cutoutMultiDiskWeight_pos`,
  `Complex.RectifiableBoundaryDomain.isKSpectralSet_closure_convexCutoutMultiDisk`,
  `Complex.RectifiableBoundaryDomain.convexCutoutMultiDisk_const_le`,
  `Complex.RectifiableBoundaryDomain.isKSpectralSet_closure_convexCutoutMultiDisk_sum`.

## Source correspondence

- `CR_GR_n5more.tex`, Section 4.2 (lines 314–345):
  `Complex.RectifiableBoundaryDomain.volume_restrict_le_two_pi_mul_of_arc`,
  `Complex.RectifiableBoundaryDomain.isKSpectralSet_closure_convexCutoutDisk`,
  `Complex.RectifiableBoundaryDomain.convexCutoutDisk_const_le_four`,
  `Complex.RectifiableBoundaryDomain.isKSpectralSet_closure_convexCutoutDisk_four`.
- `CR_GR_n5more.tex`, Section 4.3 (lines 347–353):
  `ContinuousLinearMap.isKSpectralSet_closedConcentricAnnulus_four_of_numericalRadius`.
- `CR_GR_n5more.tex`, Section 4.4 (lines 355–381):
  `Complex.RectifiableBoundaryDomain.cutoutMultiDiskWeight`,
  `Complex.RectifiableBoundaryDomain.cutoutMultiDiskWeight_def`,
  `Complex.RectifiableBoundaryDomain.cutoutMultiDiskWeight_pos`,
  `Complex.RectifiableBoundaryDomain.isKSpectralSet_closure_convexCutoutMultiDisk`,
  `Complex.RectifiableBoundaryDomain.convexCutoutMultiDisk_const_le`,
  `Complex.RectifiableBoundaryDomain.isKSpectralSet_closure_convexCutoutMultiDisk_sum`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped Real Interval InnerProductSpace
open Complex

namespace Papers.arxiv_2609_22460

section PartitionHelpers

/-- Almost-everywhere property on `S₁ ∪ S₂` from almost-everywhere properties on `S₁` and `S₂`. -/
private theorem ae_restrict_union {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {S₁ S₂ : Set α} {P : α → Prop}
    (h₁ : ∀ᵐ s ∂μ.restrict S₁, P s) (h₂ : ∀ᵐ s ∂μ.restrict S₂, P s) :
    ∀ᵐ s ∂μ.restrict (S₁ ∪ S₂), P s := by
  rw [ae_iff] at h₁ h₂ ⊢
  have hle : (μ.restrict (S₁ ∪ S₂)) {s | ¬P s} ≤
      (μ.restrict S₁) {s | ¬P s} + (μ.restrict S₂) {s | ¬P s} := by
    calc (μ.restrict (S₁ ∪ S₂)) {s | ¬P s}
        ≤ (μ.restrict S₁ + μ.restrict S₂) {s | ¬P s} := Measure.restrict_union_le S₁ S₂ _
      _ = (μ.restrict S₁) {s | ¬P s} + (μ.restrict S₂) {s | ¬P s} := rfl
  rw [h₁, h₂, add_zero] at hle
  exact nonpos_iff_eq_zero.mp hle

/-- Almost-everywhere property on a countable union `⋃ j, S j` from almost-everywhere properties
on each `S j`. -/
private theorem ae_restrict_iUnion_countable {α ι : Type*} [MeasurableSpace α] [Countable ι]
    {μ : Measure α} {S : ι → Set α} {P : α → Prop}
    (h : ∀ j : ι, ∀ᵐ s ∂μ.restrict (S j), P s) :
    ∀ᵐ s ∂μ.restrict (⋃ j : ι, S j), P s := by
  simp_rw [ae_iff] at h ⊢
  have hle : (μ.restrict (⋃ j : ι, S j)) {s | ¬P s} ≤
      ∑' j : ι, (μ.restrict (S j)) {s | ¬P s} := by
    calc (μ.restrict (⋃ j : ι, S j)) {s | ¬P s}
        ≤ (Measure.sum fun j ↦ μ.restrict (S j)) {s | ¬P s} :=
          Measure.restrict_iUnion_le (s := S) _
      _ = ∑' j : ι, (μ.restrict (S j)) {s | ¬P s} := Measure.sum_apply_of_countable _ _
  simp only [h, tsum_zero] at hle
  exact nonpos_iff_eq_zero.mp hle

/-- For `2 ≤ ρ`, `max ρ (1 + Real.sqrt (ρ / 2)) = ρ`. -/
private lemma max_self_one_add_sqrt_half_of_two_le {ρ : ℝ} (hρ : 2 ≤ ρ) :
    max ρ (1 + Real.sqrt (ρ / 2)) = ρ := by
  apply max_eq_left
  have h1 : 1 ≤ ρ / 2 := by linarith
  have hsq_le : Real.sqrt (ρ / 2) ≤ ρ / 2 := by
    have hsq : Real.sqrt (ρ / 2) ^ 2 ≤ (ρ / 2) ^ 2 := by
      rw [Real.sq_sqrt (by linarith)]; nlinarith
    nlinarith [Real.sqrt_nonneg (ρ / 2)]
  linarith

end PartitionHelpers

/-! ### Section 4.2: Intersection of a Bounded Convex Domain with the Exterior of a Disk -/

section ConvexCutoutDisk

namespace Complex.RectifiableBoundaryDomain

variable {Ω : Set ℂ} (D : Complex.RectifiableBoundaryDomain Ω)
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Section 4.2 (`CR_GR_n5more.tex`, lines 314–345)**: let $\Omega$ have rectifiable positively
oriented boundary $\partial \omega = S_1 \sqcup S_2$, where $W(A)$ lies in the supporting
half-plane $\Pi_0$ a.e. on $S_1$ and $\sigma(s) - \xi = i R^{-1} \sigma'(s)$ a.e. on $S_2$ with
$R > 0$ and $w((A - \xi I)^{-1}) \le R$. Then $\overline{\Omega}$ is a
$\bigl(2 + \frac{R}{\pi} |S_2|\bigr)$-spectral set for $A$. -/
theorem isKSpectralSet_closure_convexCutoutDisk
    {A : H →L[ℂ] H} (hA : spectrum ℂ A ⊆ Ω)
    {S₁ S₂ : Set ℝ} (hS₁ : MeasurableSet S₁) (hS₂ : MeasurableSet S₂)
    (hdisj : Disjoint S₁ S₂) (hunion : S₁ ∪ S₂ = D.paramDomain)
    (hconv : ∀ᵐ s ∂volume.restrict S₁,
      A.numericalRange ⊆ Complex.outwardHalfPlane (D.param s) (deriv D.param s))
    {ξ : ℂ} (hξ : ξ ∈ resolventSet ℂ A) {R : ℝ} (hR : 0 < R)
    (hnum : (resolvent A ξ).numericalRadius ≤ R)
    (harc : ∀ᵐ s ∂volume.restrict S₂,
      D.param s - ξ = Complex.I * ((R⁻¹ : ℝ) : ℂ) * deriv D.param s) :
    ContinuousLinearMap.IsKSpectralSet A (closure Ω)
      (2 + (R / Real.pi) * (volume.restrict S₂ Set.univ).toReal) := by
  classical
  let c : ℝ := R / Real.pi
  let lam : ℝ → ℝ := fun s ↦ if s ∈ S₂ then -c else 0
  have hlam_meas : Measurable lam :=
    Measurable.ite hS₂ measurable_const measurable_const
  have hc_nonneg : 0 ≤ c := by positivity
  have hlam_bdd : ∃ M : ℝ, ∀ s ∈ D.paramDomain, |lam s| ≤ M := by
    refine ⟨c, fun s _ ↦ ?_⟩
    dsimp only [lam]
    split_ifs
    · rw [abs_neg, abs_of_nonneg hc_nonneg]
    · simp [hc_nonneg]
  have hS₁_sub : S₁ ⊆ D.paramDomain := hunion ▸ subset_union_left
  have hS₂_sub : S₂ ⊆ D.paramDomain := hunion ▸ subset_union_right
  have hderiv₂ : ∀ᵐ s ∂volume.restrict S₂, ‖deriv D.param s‖ = 1 :=
    ae_restrict_of_ae_restrict_of_subset hS₂_sub D.ae_norm_deriv_eq_one
  have hN₁ : ∀ᵐ s ∂volume.restrict S₁, (D.modifiedDoubleLayerKernel A lam s).IsPositive := by
    filter_upwards [ae_restrict_mem hS₁, hconv] with s hs₁ hW
    have hs_not_sp : D.param s ∉ spectrum ℂ A :=
      fun hmem ↦ D.param_notMem_domain (hS₁_sub hs₁) (hA hmem)
    have hlam0 : lam s = 0 :=
      ite_eq_right_iff.mpr fun h ↦ absurd h (Set.disjoint_left.mp hdisj hs₁)
    rw [D.modifiedDoubleLayerKernel_def, hlam0, D.outwardNormal_def]
    simpa using ContinuousLinearMap.doubleLayerKernel_isPositive_of_numericalRange_subset
      A hs_not_sp hW
  have hN₂ : ∀ᵐ s ∂volume.restrict S₂, (D.modifiedDoubleLayerKernel A lam s).IsPositive := by
    filter_upwards [ae_restrict_mem hS₂, hderiv₂, harc] with s hs₂ hder hdir
    have hs_not_sp : D.param s ∉ spectrum ℂ A :=
      fun hmem ↦ D.param_notMem_domain (hS₂_sub hs₂) (hA hmem)
    have hlam_s : lam s = -c := ite_eq_left_iff.mpr fun h ↦ absurd hs₂ h
    have hr₂_pos : 0 < R⁻¹ := inv_pos.mpr hR
    have hnum_r₂ : R⁻¹ * (resolvent A ξ).numericalRadius ≤ 1 := by
      calc R⁻¹ * (resolvent A ξ).numericalRadius ≤ R⁻¹ * R :=
            mul_le_mul_of_nonneg_left hnum hr₂_pos.le
        _ = 1 := inv_mul_cancel₀ hR.ne'
    have hinv_eq : (Real.pi * R⁻¹)⁻¹ = c := by
      dsimp only [c]; field_simp [Real.pi_ne_zero, hR.ne']
    rw [D.modifiedDoubleLayerKernel_def, hlam_s, D.outwardNormal_def]
    have hpos := ContinuousLinearMap.doubleLayerKernel_add_inv_pi_mul_isPositive
      A hs_not_sp hder hξ hdir hr₂_pos hnum_r₂
    rw [hinv_eq] at hpos
    convert hpos using 2
    push_cast; rw [neg_smul, sub_neg_eq_add]
  have hN : ∀ᵐ s ∂volume.restrict D.paramDomain,
      (D.modifiedDoubleLayerKernel A lam s).IsPositive := by
    rw [← hunion]; exact ae_restrict_union hN₁ hN₂
  have hlam_int : IntegrableOn lam D.paramDomain volume :=
    D.integrableOn_of_bounded hlam_meas.aestronglyMeasurable hlam_bdd
  have hint_lam : ∫ s in D.paramDomain, lam s = -(c * (volume.restrict S₂ Set.univ).toReal) := by
    rw [← hunion, setIntegral_union hdisj hS₂
      (hlam_int.mono_set hS₁_sub) (hlam_int.mono_set hS₂_sub)]
    have h1 : ∫ s in S₁, lam s = 0 := setIntegral_eq_zero_of_forall_eq_zero fun s hs₁ ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h (Set.disjoint_left.mp hdisj hs₁)
    have h2 : ∫ s in S₂, lam s = -(c * (volume.restrict S₂ Set.univ).toReal) := by
      have hcongr : EqOn lam (fun _ ↦ -c) S₂ := fun s hs₂ ↦
        ite_eq_left_iff.mpr fun h ↦ absurd hs₂ h
      rw [setIntegral_congr_fun hS₂ hcongr, setIntegral_const, Measure.real,
        Measure.restrict_apply_univ, smul_eq_mul]; ring
    rw [h1, h2, zero_add]
  have hρ_eq : 2 - ∫ s in D.paramDomain, lam s =
      2 + (R / Real.pi) * (volume.restrict S₂ Set.univ).toReal := by
    rw [hint_lam]; dsimp only [c]; ring
  have hρ_ge2 : 2 ≤ 2 - ∫ s in D.paramDomain, lam s := by
    rw [hρ_eq]
    linarith [mul_nonneg hc_nonneg (ENNReal.toReal_nonneg (a := volume.restrict S₂ Set.univ))]
  have hth := D.isKSpectralSet_closure_of_modifiedDoubleLayer_isPositive
    hA hlam_meas.aestronglyMeasurable hlam_bdd hN
  rwa [max_self_one_add_sqrt_half_of_two_le hρ_ge2, hρ_eq] at hth

omit [CompleteSpace H] in
/-- Geometric circular arc-length bound (`CR_GR_n5more.tex`, lines 339, 379): on any measurable
subset $S \subseteq \partial \omega$ where $\sigma$ satisfies the clockwise circular-arc relation
$\sigma(s) - \xi = i r \sigma'(s)$ ($r > 0$) almost everywhere, $|S| \le 2\pi r$. -/
theorem volume_restrict_le_two_pi_mul_of_arc
    {S : Set ℝ} (hS : MeasurableSet S) (hS_sub : S ⊆ D.paramDomain)
    {ξ : ℂ} {r : ℝ} (hr : 0 < r)
    (harc : ∀ᵐ s ∂volume.restrict S,
      D.param s - ξ = Complex.I * (r : ℂ) * deriv D.param s) :
    (volume.restrict S Set.univ).toReal ≤ 2 * Real.pi * r := by
  obtain ⟨N, hN_zero, hN_inj⟩ := D.ae_injOn_param
  obtain ⟨N_m, hNm_sub, hNm_meas, hNm_zero⟩ := exists_measurable_superset_of_null hN_zero
  have hdom_diff : ∀ᵐ s ∂volume.restrict D.paramDomain,
      DifferentiableAt ℝ D.param s ∧ ‖deriv D.param s‖ = 1 := by
    rw [D.paramDomain_def]; exact D.ae_differentiableAt_and_norm_deriv
  have hdiff_ae : ∀ᵐ s ∂volume.restrict S,
      DifferentiableAt ℝ D.param s ∧ ‖deriv D.param s‖ = 1 :=
    ae_restrict_of_ae_restrict_of_subset hS_sub hdom_diff
  obtain ⟨E₁, hE₁_sub, hE₁_meas, hE₁_zero⟩ :=
    exists_measurable_superset_of_null (ae_iff.mp hdiff_ae)
  obtain ⟨E₂, hE₂_sub, hE₂_meas, hE₂_zero⟩ :=
    exists_measurable_superset_of_null (ae_iff.mp harc)
  rw [Measure.restrict_apply hE₁_meas] at hE₁_zero
  rw [Measure.restrict_apply hE₂_meas] at hE₂_zero
  let pt : Set ℝ := (S \ N) ∩ {s : ℝ | D.param s = ξ + (r : ℂ)}
  have hpt_sub : pt.Subsingleton := fun s hs t ht ↦
    hN_inj ⟨hS_sub hs.1.1, hs.1.2⟩ ⟨hS_sub ht.1.1, ht.1.2⟩ (hs.2.trans ht.2.symm)
  have hpt_fin : pt.Finite := hpt_sub.finite
  let B : Set ℝ := (S ∩ N_m) ∪ (E₁ ∩ S) ∪ (E₂ ∩ S) ∪ pt
  have hB_meas : MeasurableSet B :=
    (((hS.inter hNm_meas).union (hE₁_meas.inter hS)).union (hE₂_meas.inter hS)).union
      hpt_fin.measurableSet
  have hB_zero : volume B = 0 :=
    measure_union_null (measure_union_null (measure_union_null
      (measure_mono_null inter_subset_right hNm_zero) hE₁_zero) hE₂_zero)
      (hpt_fin.measure_zero volume)
  let T : Set ℝ := S \ B
  have hT : MeasurableSet T := hS.diff hB_meas
  have hTS : T ⊆ S := sdiff_subset
  have hvol_ST : volume S = volume T := by
    refine le_antisymm ?_ (measure_mono hTS)
    calc volume S ≤ volume (T ∪ B) := measure_mono fun s hs ↦ by
          by_cases hsb : s ∈ B <;> [exact Or.inr hsb; exact Or.inl ⟨hs, hsb⟩]
      _ ≤ volume T + volume B := measure_union_le T B
      _ = volume T := by rw [hB_zero, add_zero]
  have hT_diff : ∀ s ∈ T, DifferentiableAt ℝ D.param s ∧ ‖deriv D.param s‖ = 1 := by
    intro s hs; by_contra hnot
    exact hs.2 (Or.inl (Or.inl (Or.inr ⟨hE₁_sub hnot, hTS hs⟩)))
  have hT_arc : ∀ s ∈ T, D.param s - ξ = Complex.I * (r : ℂ) * deriv D.param s := by
    intro s hs; by_contra hnot
    exact hs.2 (Or.inl (Or.inr ⟨hE₂_sub hnot, hTS hs⟩))
  have hT_sub_N : T ⊆ D.paramDomain \ N := fun s hs ↦
    ⟨hS_sub (hTS hs), fun hN ↦ hs.2 (Or.inl (Or.inl (Or.inl ⟨hTS hs, hNm_sub hN⟩)))⟩
  have hT_inj : Set.InjOn D.param T := hN_inj.mono hT_sub_N
  have hT_ne_r : ∀ s ∈ T, D.param s ≠ ξ + (r : ℂ) := fun s hs heq ↦
    hs.2 (Or.inr ⟨⟨hTS hs, fun hN ↦ hs.2 (Or.inl (Or.inl (Or.inl ⟨hTS hs, hNm_sub hN⟩)))⟩, heq⟩)
  have hT_norm : ∀ s ∈ T, ‖D.param s - ξ‖ = r := fun s hs ↦ by
    rw [hT_arc s hs, norm_mul, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, (hT_diff s hs).2, mul_one]
  have hT_slit : ∀ s ∈ T, -(D.param s - ξ) ∈ Complex.slitPlane := fun s hs ↦ by
    by_contra hnslit
    rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_ne_iff, Complex.neg_re, Complex.neg_im,
      neg_nonpos, neg_eq_zero] at hnslit
    have hsq : ‖D.param s - ξ‖ ^ 2 = (D.param s - ξ).re ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hnslit.2, mul_zero, add_zero, sq]
    rw [hT_norm s hs] at hsq
    have hre : (D.param s - ξ).re = r := by nlinarith [hr, hnslit.1]
    have h0 : D.param s - ξ = (r : ℂ) :=
      Complex.ext (by simpa using hre) (by simpa using hnslit.2)
    exact hT_ne_r s hs (by linear_combination h0)
  let g : ℝ → ℝ := fun s ↦ r * (Complex.arg (-(D.param s - ξ)) + Real.pi)
  have hg_img : g '' T ⊆ Set.Ioo 0 (2 * Real.pi * r) := by
    rintro _ ⟨s, hs, rfl⟩
    have hlt_pi : Complex.arg (-(D.param s - ξ)) < Real.pi := by
      rw [Complex.arg_lt_pi_iff]
      rcases Complex.mem_slitPlane_iff.mp (hT_slit s hs) with hre | him
      · exact Or.inl hre.le
      · exact Or.inr him
    have hgt_neg_pi : -Real.pi < Complex.arg (-(D.param s - ξ)) := Complex.neg_pi_lt_arg _
    refine ⟨mul_pos hr (by linarith), ?_⟩
    nlinarith [hr]
  have hg_inj : Set.InjOn g T := by
    intro s hs t ht heq
    have harg : Complex.arg (-(D.param s - ξ)) = Complex.arg (-(D.param t - ξ)) :=
      add_right_cancel (mul_left_cancel₀ hr.ne' heq)
    have hnorm_neg : ‖-(D.param s - ξ)‖ = ‖-(D.param t - ξ)‖ := by
      rw [norm_neg, norm_neg, hT_norm s hs, hT_norm t ht]
    have hneg_eq : -(D.param s - ξ) = -(D.param t - ξ) := Complex.ext_norm_arg hnorm_neg harg
    exact hT_inj hs ht (by linear_combination -hneg_eq)
  have hg_deriv : ∀ s ∈ T, HasDerivAt g (-1) s := fun s hs ↦ by
    have hf_deriv : HasDerivAt (fun t ↦ -(D.param t - ξ)) (-deriv D.param s) s :=
      ((hT_diff s hs).1.hasDerivAt.sub_const ξ).neg
    have hlog := hf_deriv.clog_real (hT_slit s hs)
    have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt s hlog
    have hfun : (Complex.imCLM ∘ fun t ↦ Complex.log (-(D.param t - ξ))) =
        fun t ↦ Complex.arg (-(D.param t - ξ)) := by
      ext t; rw [Function.comp_apply, Complex.imCLM_apply, Complex.log_im]
    rw [hfun] at him
    have hder_eq : Complex.imCLM ((-deriv D.param s) / (-(D.param s - ξ))) = -r⁻¹ := by
      rw [Complex.imCLM_apply, hT_arc s hs]
      have hder_ne : deriv D.param s ≠ 0 := by
        rw [← norm_ne_zero_iff, (hT_diff s hs).2]; exact one_ne_zero
      have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
      have hsimp : (-deriv D.param s) / (-(Complex.I * (r : ℂ) * deriv D.param s)) =
          -(Complex.I * ((r⁻¹ : ℝ) : ℂ)) := by
        push_cast; field_simp [hder_ne, hrc, Complex.I_ne_zero]; rw [Complex.I_sq]; ring
      rw [hsimp, Complex.neg_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [hder_eq] at him
    have hg_d := (him.add_const Real.pi).const_mul r
    have hmul1 : r * (-r⁻¹) = -1 := by field_simp [hr.ne']
    rwa [hmul1] at hg_d
  have hcov := MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul hT
    (fun s hs ↦ (hg_deriv s hs).hasDerivWithinAt) hg_inj (fun _ ↦ (1 : ENNReal))
  simp only [abs_neg, abs_one, ENNReal.ofReal_one, one_mul, mul_one,
    MeasureTheory.lintegral_const, Measure.restrict_apply_univ] at hcov
  have hvol_le : volume S ≤ ENNReal.ofReal (2 * Real.pi * r) := by
    calc volume S = volume T := hvol_ST
      _ = volume (g '' T) := hcov.symm
      _ ≤ volume (Set.Ioo 0 (2 * Real.pi * r)) := measure_mono hg_img
      _ = ENNReal.ofReal (2 * Real.pi * r) := by rw [Real.volume_Ioo, sub_zero]
  rw [Measure.restrict_apply_univ]
  calc (volume S).toReal
      ≤ (ENNReal.ofReal (2 * Real.pi * r)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_le
    _ = 2 * Real.pi * r := ENNReal.toReal_ofReal (by positivity)

omit [CompleteSpace H] in
/-- When $|S_2| \le 2\pi / R$ ($R > 0$), the cutout spectral constant satisfies
$2 + \frac{R}{\pi} |S_2| \le 4$ (`CR_GR_n5more.tex`, line 339). -/
theorem convexCutoutDisk_const_le_four {S₂ : Set ℝ} {R : ℝ} (hR : 0 < R)
    (hL₂ : (volume.restrict S₂ Set.univ).toReal ≤ 2 * Real.pi / R) :
    2 + (R / Real.pi) * (volume.restrict S₂ Set.univ).toReal ≤ 4 := by
  have h1 : (R / Real.pi) * (volume.restrict S₂ Set.univ).toReal ≤
      (R / Real.pi) * (2 * Real.pi / R) :=
    mul_le_mul_of_nonneg_left hL₂ (by positivity)
  have h2 : (R / Real.pi) * (2 * Real.pi / R) = 2 := by
    field_simp [Real.pi_ne_zero, hR.ne']
  linarith

/-- **Section 4.2 ($K = 4$ Cutout Spectral Set Theorem, lines 337–345)**: under the hypotheses of
`isKSpectralSet_closure_convexCutoutDisk`, $|S_2| \le 2\pi / R$ follows geometrically from
arclength parameterization and injectivity, so $\overline{\Omega}$ is a $4$-spectral set for $A$.
-/
theorem isKSpectralSet_closure_convexCutoutDisk_four
    {A : H →L[ℂ] H} (hA : spectrum ℂ A ⊆ Ω)
    {S₁ S₂ : Set ℝ} (hS₁ : MeasurableSet S₁) (hS₂ : MeasurableSet S₂)
    (hdisj : Disjoint S₁ S₂) (hunion : S₁ ∪ S₂ = D.paramDomain)
    (hconv : ∀ᵐ s ∂volume.restrict S₁,
      A.numericalRange ⊆ Complex.outwardHalfPlane (D.param s) (deriv D.param s))
    {ξ : ℂ} (hξ : ξ ∈ resolventSet ℂ A) {R : ℝ} (hR : 0 < R)
    (hnum : (resolvent A ξ).numericalRadius ≤ R)
    (harc : ∀ᵐ s ∂volume.restrict S₂,
      D.param s - ξ = Complex.I * ((R⁻¹ : ℝ) : ℂ) * deriv D.param s) :
    ContinuousLinearMap.IsKSpectralSet A (closure Ω) 4 := by
  have hL₂ : (volume.restrict S₂ Set.univ).toReal ≤ 2 * Real.pi / R := by
    rw [div_eq_mul_inv]
    exact D.volume_restrict_le_two_pi_mul_of_arc hS₂ (hunion ▸ subset_union_right)
      (inv_pos.mpr hR) harc
  exact (D.isKSpectralSet_closure_convexCutoutDisk
    hA hS₁ hS₂ hdisj hunion hconv hξ hR hnum harc).mono_const
    (convexCutoutDisk_const_le_four hR hL₂)

end Complex.RectifiableBoundaryDomain

end ConvexCutoutDisk

/-! ### Section 4.3: Annulus under Numerical Radius Assumptions -/

section AnnulusNumericalRadius

private lemma hasDerivAt_annulusOuterParam {R : ℝ} (hR : 0 < R) (s : ℝ) :
    HasDerivAt (Complex.annulusOuterParam R)
      (Complex.I * Complex.exp (Complex.I * ((s / R : ℝ) : ℂ))) s := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (t / R : ℝ)) (R⁻¹ : ℝ) s := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id s).mul_const R⁻¹
  have h2 : HasDerivAt (fun t : ℝ ↦ ((t / R : ℝ) : ℂ)) ((R⁻¹ : ℝ) : ℂ) s :=
    HasDerivAt.ofReal_comp h1
  have h3 : HasDerivAt (fun t : ℝ ↦ Complex.I * ((t / R : ℝ) : ℂ))
      (Complex.I * ((R⁻¹ : ℝ) : ℂ)) s := h2.const_mul Complex.I
  have h4 := ((Complex.hasDerivAt_exp _).comp s h3).const_mul (R : ℂ)
  have hfun : (fun y : ℝ ↦ (R : ℂ) * (Complex.exp ∘ fun t : ℝ ↦ Complex.I * ((t / R : ℝ) : ℂ)) y) =
      Complex.annulusOuterParam R := by
    ext y; simp only [Function.comp_apply, Complex.annulusOuterParam_def]
  rw [hfun] at h4
  have hval : (R : ℂ) *
      (Complex.exp (Complex.I * ((s / R : ℝ) : ℂ)) * (Complex.I * ((R⁻¹ : ℝ) : ℂ))) =
      Complex.I * Complex.exp (Complex.I * ((s / R : ℝ) : ℂ)) := by
    have hR0 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
    push_cast
    field_simp [hR0]
  rwa [hval] at h4

private lemma hasDerivAt_annulusInnerParam {R : ℝ} (hR : 0 < R) (s : ℝ) :
    HasDerivAt (Complex.annulusInnerParam R)
      (-Complex.I * Complex.exp (-Complex.I * (((s - (2 * Real.pi * R + 1)) * R : ℝ) : ℂ))) s := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (t - (2 * Real.pi * R + 1)) * R) R s := by
    simpa using ((hasDerivAt_id s).sub_const (2 * Real.pi * R + 1)).mul_const R
  have h2 : HasDerivAt (fun t : ℝ ↦ (((t - (2 * Real.pi * R + 1)) * R : ℝ) : ℂ)) (R : ℂ) s :=
    HasDerivAt.ofReal_comp h1
  have h3 : HasDerivAt (fun t : ℝ ↦ -Complex.I * (((t - (2 * Real.pi * R + 1)) * R : ℝ) : ℂ))
      (-Complex.I * (R : ℂ)) s := h2.const_mul (-Complex.I)
  have h4 := ((Complex.hasDerivAt_exp _).comp s h3).const_mul (R⁻¹ : ℂ)
  have hfun : (fun y : ℝ ↦ (R⁻¹ : ℂ) *
      (Complex.exp ∘ fun t : ℝ ↦ -Complex.I * (((t - (2 * Real.pi * R + 1)) * R : ℝ) : ℂ)) y) =
      Complex.annulusInnerParam R := by
    ext y; simp only [Function.comp_apply, Complex.annulusInnerParam_def]
  rw [hfun] at h4
  have hval : (R⁻¹ : ℂ) *
      (Complex.exp (-Complex.I * (((s - (2 * Real.pi * R + 1)) * R : ℝ) : ℂ)) *
        (-Complex.I * (R : ℂ))) =
      -Complex.I * Complex.exp (-Complex.I * (((s - (2 * Real.pi * R + 1)) * R : ℝ) : ℂ)) := by
    have hR0 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
    field_simp [hR0]
  rwa [hval] at h4

private lemma annulusParam_eventuallyEq_outer {R s : ℝ} (hs : s < 2 * Real.pi * R + 1 / 2) :
    Complex.annulusParam R =ᶠ[𝓝 s] Complex.annulusOuterParam R := by
  filter_upwards [Iio_mem_nhds hs] with t ht
  rw [Complex.annulusParam_def]
  exact ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot ht)

private lemma annulusParam_eventuallyEq_inner {R s : ℝ} (hs : 2 * Real.pi * R + 1 / 2 < s) :
    Complex.annulusParam R =ᶠ[𝓝 s] Complex.annulusInnerParam R := by
  filter_upwards [Ioi_mem_nhds hs] with t ht
  rw [Complex.annulusParam_def]
  exact ite_eq_right_iff.mpr fun hlt ↦ False.elim (not_lt.mpr ht.le hlt)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Section 4.3 (`CR_GR_n5more.tex`, lines 347–353)**: if $R > 1$, $w(A) < R$, $0 \in \rho(A)$,
and $w(A^{-1}) < R$, then the closed annulus
$\overline{\mathcal{A}_R} = \{z \in \mathbb{C} : R^{-1} \le |z| \le R\}$ is a
$4$-spectral set for $A$. -/
theorem ContinuousLinearMap.isKSpectralSet_closedConcentricAnnulus_four_of_numericalRadius
    (A : H →L[ℂ] H) {R : ℝ} (hR : 1 < R) (hwA : A.numericalRadius < R)
    (h0 : (0 : ℂ) ∈ resolventSet ℂ A) (hwAinv : (resolvent A (0 : ℂ)).numericalRadius < R) :
    ContinuousLinearMap.IsKSpectralSet A (Complex.closedConcentricAnnulus R) 4 := by
  have hR_pos : 0 < R := lt_trans zero_lt_one hR
  have hsp : spectrum ℂ A ⊆ Complex.concentricAnnulus R := by
    intro μ hμ
    rw [Complex.mem_concentricAnnulus_iff]
    have hμ_hi : ‖μ‖ < R := (A.norm_le_numericalRadius_of_mem_spectrum hμ).trans_lt hwA
    have hμ_ne : μ ≠ 0 := by
      rintro rfl
      exact hμ (by simpa [resolventSet] using h0) |> False.elim
    have hμ_norm_pos : 0 < ‖μ‖ := norm_pos_iff.mpr hμ_ne
    have hinv_sp : -μ⁻¹ ∈ spectrum ℂ (resolvent A (0 : ℂ)) := by
      intro hu_inv
      have hu_inv' : IsUnit (algebraMap ℂ (H →L[ℂ] H) (-μ⁻¹) - resolvent A (0 : ℂ)) :=
        spectrum.mem_resolventSet_iff.mp hu_inv
      have hu0 : IsUnit (algebraMap ℂ (H →L[ℂ] H) 0 - A) :=
        spectrum.mem_resolventSet_iff.mp h0
      have hmul1 : (algebraMap ℂ (H →L[ℂ] H) 0 - A) * resolvent A (0 : ℂ) = 1 :=
        Ring.mul_inverse_cancel _ hu0
      have hid : algebraMap ℂ (H →L[ℂ] H) μ - A =
          ((-μ) • (algebraMap ℂ (H →L[ℂ] H) 0 - A)) *
            (algebraMap ℂ (H →L[ℂ] H) (-μ⁻¹) - resolvent A (0 : ℂ)) := by
        simp only [Algebra.algebraMap_eq_smul_one, zero_smul, zero_sub]
        ext x
        simp only [mul_apply_eq_comp, sub_apply, smul_apply, neg_apply, one_apply_eq_self]
        have h1 : A ((resolvent A (0 : ℂ)) x) = -x := by
          have ha := congrArg (fun T : H →L[ℂ] H ↦ T x) hmul1
          simp only [Algebra.algebraMap_eq_smul_one, zero_smul, zero_sub, mul_apply_eq_comp,
            neg_apply, one_apply_eq_self] at ha
          exact neg_eq_iff_eq_neg.mp ha
        simp only [map_sub, map_smul, h1, smul_neg, smul_sub, smul_smul]
        rw [neg_mul_neg, mul_inv_cancel₀ hμ_ne, one_smul]
        module
      obtain ⟨u0, hu0_eq⟩ := hu0
      have hu_left : IsUnit ((-μ) • (algebraMap ℂ (H →L[ℂ] H) 0 - A)) :=
        ⟨⟨(-μ) • (u0 : H →L[ℂ] H), (-μ)⁻¹ • ((u0⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H),
          by rw [smul_mul_smul_comm, u0.mul_inv, mul_inv_cancel₀ (neg_ne_zero.mpr hμ_ne),
              one_smul],
          by rw [smul_mul_smul_comm, u0.inv_mul, inv_mul_cancel₀ (neg_ne_zero.mpr hμ_ne),
              one_smul]⟩,
          by simp [hu0_eq]⟩
      exact hμ (spectrum.mem_resolventSet_iff.mpr (hid ▸ hu_left.mul hu_inv'))
    have hinv_lt : ‖-μ⁻¹‖ < R :=
      ((resolvent A (0 : ℂ)).norm_le_numericalRadius_of_mem_spectrum hinv_sp).trans_lt hwAinv
    rw [norm_neg, norm_inv] at hinv_lt
    exact ⟨(inv_lt_comm₀ hμ_norm_pos hR_pos).mp hinv_lt, hμ_hi⟩
  let D := Complex.rectifiableBoundaryDomain_concentricAnnulus hR
  let S₁ : Set ℝ := Icc 0 (2 * Real.pi * R)
  let S₂ : Set ℝ := Icc (2 * Real.pi * R + 1) (2 * Real.pi * R + 1 + 2 * Real.pi * R⁻¹)
  have hS₁ : MeasurableSet S₁ := measurableSet_Icc
  have hS₂ : MeasurableSet S₂ := measurableSet_Icc
  have hdisj : Disjoint S₁ S₂ := by
    rw [Set.disjoint_left]; intro s hs₁ hs₂; linarith [hs₁.2, hs₂.1]
  have hunion : S₁ ∪ S₂ = D.paramDomain :=
    (Complex.rectifiableBoundaryDomain_concentricAnnulus_paramDomain hR).symm
  have hconv : ∀ᵐ s ∂volume.restrict S₁,
      A.numericalRange ⊆ Complex.outwardHalfPlane (D.param s) (deriv D.param s) := by
    refine ae_restrict_of_forall_mem hS₁ fun s hs₁ z hz ↦ ?_
    have hlt : s < 2 * Real.pi * R + 1 / 2 := by linarith [hs₁.2]
    have heq := annulusParam_eventuallyEq_outer (R := R) (s := s) hlt
    have hparam_eq : D.param = Complex.annulusParam R :=
      Complex.rectifiableBoundaryDomain_concentricAnnulus_param hR
    have hp : D.param s = Complex.annulusOuterParam R s := by
      rw [hparam_eq]; exact heq.eq_of_nhds
    have hd : deriv D.param s = Complex.I * Complex.exp (Complex.I * ((s / R : ℝ) : ℂ)) := by
      rw [hparam_eq, heq.deriv_eq, (hasDerivAt_annulusOuterParam hR_pos s).deriv]
    rw [Complex.mem_outwardHalfPlane_iff_re_outwardNormal, hp, hd]
    have hdiv_I : (Complex.I * Complex.exp (Complex.I * ((s / R : ℝ) : ℂ))) / Complex.I =
        Complex.exp (Complex.I * ((s / R : ℝ) : ℂ)) := by field_simp [Complex.I_ne_zero]
    rw [hdiv_I]
    let u : ℂ := Complex.exp (Complex.I * ((s / R : ℝ) : ℂ))
    have hu_norm : ‖u‖ = 1 := by
      dsimp only [u]; rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
    have hu_star : u * star u = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu_norm]; push_cast; ring
    have hexp : u * star (Complex.annulusOuterParam R s - z) = (R : ℂ) - u * star z := by
      rw [Complex.annulusOuterParam_def, star_sub, star_mul, Complex.star_def,
        Complex.conj_ofReal, ← Complex.star_def, mul_sub, ← mul_assoc]
      change u * star u * (R : ℂ) - u * star z = (R : ℂ) - u * star z
      rw [hu_star, one_mul]
    rw [hexp, Complex.sub_re, Complex.ofReal_re]
    have hz_norm : ‖z‖ ≤ A.numericalRadius :=
      le_csSup A.bddAbove_norm_image_numericalRange ⟨z, hz, rfl⟩
    have hre_le : (u * star z).re ≤ ‖z‖ := by
      calc (u * star z).re ≤ |(u * star z).re| := le_abs_self _
        _ ≤ ‖u * star z‖ := Complex.abs_re_le_norm _
        _ = ‖u‖ * ‖star z‖ := norm_mul _ _
        _ = ‖z‖ := by rw [hu_norm, one_mul, norm_star]
    linarith
  have harc : ∀ᵐ s ∂volume.restrict S₂,
      D.param s - 0 = Complex.I * ((R⁻¹ : ℝ) : ℂ) * deriv D.param s := by
    refine ae_restrict_of_forall_mem hS₂ fun s hs₂ ↦ ?_
    have hgt : 2 * Real.pi * R + 1 / 2 < s := by linarith [hs₂.1]
    have heq := annulusParam_eventuallyEq_inner (R := R) (s := s) hgt
    have hparam_eq : D.param = Complex.annulusParam R :=
      Complex.rectifiableBoundaryDomain_concentricAnnulus_param hR
    have hp : D.param s = Complex.annulusInnerParam R s := by
      rw [hparam_eq]; exact heq.eq_of_nhds
    have hd : deriv D.param s = -Complex.I *
        Complex.exp (-Complex.I * (((s - (2 * Real.pi * R + 1)) * R : ℝ) : ℂ)) := by
      rw [hparam_eq, heq.deriv_eq, (hasDerivAt_annulusInnerParam hR_pos s).deriv]
    rw [sub_zero, hp, hd, Complex.annulusInnerParam_def]
    calc (R⁻¹ : ℂ) *
          Complex.exp (-Complex.I * (((s - (2 * Real.pi * R + 1)) * R : ℝ) : ℂ))
        = (-(Complex.I ^ 2)) * ((R⁻¹ : ℂ) *
            Complex.exp (-Complex.I * (((s - (2 * Real.pi * R + 1)) * R : ℝ) : ℂ))) := by
          rw [Complex.I_sq]; ring
      _ = Complex.I * ((R⁻¹ : ℝ) : ℂ) * (-Complex.I *
            Complex.exp (-Complex.I * (((s - (2 * Real.pi * R + 1)) * R : ℝ) : ℂ))) := by
          push_cast; ring
  have hcl := D.isKSpectralSet_closure_convexCutoutDisk_four
    hsp hS₁ hS₂ hdisj hunion hconv h0 hR_pos hwAinv.le harc
  rwa [Complex.closure_concentricAnnulus_eq hR] at hcl

end AnnulusNumericalRadius

/-! ### Section 4.4: Removing Multiple Disks -/

section ConvexCutoutMultiDisk

namespace Complex.RectifiableBoundaryDomain

variable {Ω : Set ℂ} (D : Complex.RectifiableBoundaryDomain Ω)
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Multi-disk cutout weight $p_j \in \{1, 2\}$ (`CR_GR_n5more.tex`, lines 362–364): $p_j = 1$ if
$r_j \|(A - \xi_j I)^{-1}\| \le 1$, and $p_j = 2$ otherwise. -/
@[expose] noncomputable def cutoutMultiDiskWeight {m : ℕ} (A : H →L[ℂ] H)
    (ξ : Fin m → ℂ) (r : Fin m → ℝ) (j : Fin m) : ℝ :=
  if r j * ‖resolvent A (ξ j)‖ ≤ 1 then 1 else 2

omit [CompleteSpace H] in
/-- Definitional expansion of `cutoutMultiDiskWeight`. -/
theorem cutoutMultiDiskWeight_def {m : ℕ} (A : H →L[ℂ] H)
    (ξ : Fin m → ℂ) (r : Fin m → ℝ) (j : Fin m) :
    cutoutMultiDiskWeight A ξ r j =
      if r j * ‖resolvent A (ξ j)‖ ≤ 1 then 1 else 2 := rfl

omit [CompleteSpace H] in
lemma cutoutMultiDiskWeight_pos {m : ℕ} (A : H →L[ℂ] H)
    (ξ : Fin m → ℂ) (r : Fin m → ℝ) (j : Fin m) :
    0 < cutoutMultiDiskWeight A ξ r j := by
  dsimp only [cutoutMultiDiskWeight]; split_ifs <;> norm_num

/-- **Section 4.4 (`CR_GR_n5more.tex`, lines 355–381)**: removing $m$ disks $D(\xi_j, r_j)$ with
$\xi_j \in \rho(A)$ and $r_j w((A - \xi_j I)^{-1}) \le 1$ from a convex domain supporting $W(A)$
yields a $\bigl(2 + \sum_{j=1}^m \frac{p_j |S_j|}{2\pi r_j}\bigr)$-spectral set for $A$. -/
theorem isKSpectralSet_closure_convexCutoutMultiDisk
    {A : H →L[ℂ] H} (hA : spectrum ℂ A ⊆ Ω)
    {m : ℕ} {S₀ : Set ℝ} {S : Fin m → Set ℝ}
    (hS₀ : MeasurableSet S₀) (hS : ∀ j : Fin m, MeasurableSet (S j))
    (hdisj₀ : ∀ j : Fin m, Disjoint S₀ (S j))
    (hdisj : Pairwise fun i j : Fin m ↦ Disjoint (S i) (S j))
    (hunion : S₀ ∪ (⋃ j : Fin m, S j) = D.paramDomain)
    {ξ : Fin m → ℂ} {r : Fin m → ℝ} (hr : ∀ j : Fin m, 0 < r j)
    (hξ : ∀ j : Fin m, ξ j ∈ resolventSet ℂ A)
    (hnum : ∀ j : Fin m, r j * (resolvent A (ξ j)).numericalRadius ≤ 1)
    (hconv : ∀ᵐ s ∂volume.restrict S₀,
      A.numericalRange ⊆ Complex.outwardHalfPlane (D.param s) (deriv D.param s))
    (harc : ∀ j : Fin m, ∀ᵐ s ∂volume.restrict (S j),
      D.param s - ξ j = Complex.I * (r j : ℂ) * deriv D.param s) :
    ContinuousLinearMap.IsKSpectralSet A (closure Ω)
      (2 + ∑ j : Fin m,
        cutoutMultiDiskWeight A ξ r j * (volume.restrict (S j) Set.univ).toReal /
          (2 * Real.pi * r j)) := by
  classical
  let c : Fin m → ℝ := fun j ↦ cutoutMultiDiskWeight A ξ r j / (2 * Real.pi * r j)
  have hc_nonneg : ∀ j : Fin m, 0 ≤ c j := fun j ↦ by
    have hp := cutoutMultiDiskWeight_pos A ξ r j
    have hrj := hr j
    dsimp only [c]; positivity
  let lam : ℝ → ℝ := fun s ↦ ∑ j : Fin m, if s ∈ S j then -(c j) else 0
  have hlam_meas : Measurable lam :=
    Finset.measurable_sum Finset.univ fun j _ ↦
      Measurable.ite (hS j) measurable_const measurable_const
  have hlam_bdd : ∃ M : ℝ, ∀ s ∈ D.paramDomain, |lam s| ≤ M := by
    refine ⟨∑ j : Fin m, c j, fun s _ ↦ ?_⟩
    dsimp only [lam]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    split_ifs
    · rw [abs_neg, abs_of_nonneg (hc_nonneg j)]
    · simp [hc_nonneg j]
  have hS₀_sub : S₀ ⊆ D.paramDomain := hunion ▸ subset_union_left
  have hSj_sub : ∀ j : Fin m, S j ⊆ D.paramDomain := fun j ↦
    hunion ▸ (subset_iUnion S j).trans subset_union_right
  have hN₀ : ∀ᵐ s ∂volume.restrict S₀, (D.modifiedDoubleLayerKernel A lam s).IsPositive := by
    filter_upwards [ae_restrict_mem hS₀, hconv] with s hs₀ hW
    have hs_not_sp : D.param s ∉ spectrum ℂ A :=
      fun hmem ↦ D.param_notMem_domain (hS₀_sub hs₀) (hA hmem)
    have hlam0 : lam s = 0 := by
      dsimp only [lam]
      exact Finset.sum_eq_zero fun j _ ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h (Set.disjoint_left.mp (hdisj₀ j) hs₀)
    rw [D.modifiedDoubleLayerKernel_def, hlam0, D.outwardNormal_def]
    simpa using ContinuousLinearMap.doubleLayerKernel_isPositive_of_numericalRange_subset
      A hs_not_sp hW
  have hNj : ∀ j : Fin m, ∀ᵐ s ∂volume.restrict (S j),
      (D.modifiedDoubleLayerKernel A lam s).IsPositive := by
    intro j
    have hderiv_j : ∀ᵐ s ∂volume.restrict (S j), ‖deriv D.param s‖ = 1 :=
      ae_restrict_of_ae_restrict_of_subset (hSj_sub j) D.ae_norm_deriv_eq_one
    filter_upwards [ae_restrict_mem (hS j), hderiv_j, harc j] with s hsj hder hdir
    have hs_not_sp : D.param s ∉ spectrum ℂ A :=
      fun hmem ↦ D.param_notMem_domain (hSj_sub j hsj) (hA hmem)
    have hlam_s : lam s = -(c j) := by
      dsimp only [lam]
      rw [Finset.sum_eq_single j]
      · exact ite_eq_left_iff.mpr fun h ↦ absurd hsj h
      · intro i _ hij
        exact ite_eq_right_iff.mpr fun h ↦ absurd h (Set.disjoint_left.mp (hdisj hij.symm) hsj)
      · intro hnot; exact False.elim (hnot (Finset.mem_univ j))
    rw [D.modifiedDoubleLayerKernel_def, hlam_s, D.outwardNormal_def]
    have hrj := hr j
    by_cases hnorm : r j * ‖resolvent A (ξ j)‖ ≤ 1
    · have hcj : c j = (2 * Real.pi * r j)⁻¹ := by
        dsimp only [c, cutoutMultiDiskWeight]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hnorm h, one_div]
      rw [hcj]
      have hpos := ContinuousLinearMap.doubleLayerKernel_add_inv_two_pi_mul_isPositive
        A hs_not_sp hder (hξ j) hdir hrj hnorm
      convert hpos using 2
      push_cast; rw [neg_smul, sub_neg_eq_add]
    · have hcj : c j = (Real.pi * r j)⁻¹ := by
        dsimp only [c, cutoutMultiDiskWeight]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnorm]
        field_simp [Real.pi_ne_zero, hrj.ne']
      rw [hcj]
      have hpos := ContinuousLinearMap.doubleLayerKernel_add_inv_pi_mul_isPositive
        A hs_not_sp hder (hξ j) hdir hrj (hnum j)
      convert hpos using 2
      push_cast; rw [neg_smul, sub_neg_eq_add]
  have hN : ∀ᵐ s ∂volume.restrict D.paramDomain,
      (D.modifiedDoubleLayerKernel A lam s).IsPositive := by
    rw [← hunion]; exact ae_restrict_union hN₀ (ae_restrict_iUnion_countable hNj)
  have hterm_int : ∀ j : Fin m,
      IntegrableOn (fun s ↦ if s ∈ S j then -(c j) else 0) D.paramDomain volume := fun j ↦
    D.integrableOn_of_bounded
      (Measurable.ite (hS j) measurable_const measurable_const).aestronglyMeasurable
      ⟨c j, fun s _ ↦ by
        split_ifs
        · rw [abs_neg, abs_of_nonneg (hc_nonneg j)]
        · simp [hc_nonneg j]⟩
  have hint_lam : ∫ s in D.paramDomain, lam s =
      -(∑ j : Fin m, cutoutMultiDiskWeight A ξ r j * (volume.restrict (S j) Set.univ).toReal /
        (2 * Real.pi * r j)) := by
    dsimp only [lam]
    rw [MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦ hterm_int j,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsplit : D.paramDomain = S j ∪ (D.paramDomain \ S j) :=
      (Set.union_sdiff_cancel (hSj_sub j)).symm
    have hterm_sj : ∫ s in D.paramDomain, (if s ∈ S j then -(c j) else 0) =
        -(c j * (volume.restrict (S j) Set.univ).toReal) := by
      rw [hsplit, setIntegral_union disjoint_sdiff_self_right
        (D.measurableSet_paramDomain.diff (hS j))
        ((hterm_int j).mono_set (hSj_sub j)) ((hterm_int j).mono_set sdiff_subset)]
      have h1 : ∫ s in S j, (if s ∈ S j then -(c j) else 0) =
          -(c j * (volume.restrict (S j) Set.univ).toReal) := by
        rw [setIntegral_congr_fun (hS j)
            (fun s hsj ↦ ite_eq_left_iff.mpr fun h ↦ absurd hsj h),
          setIntegral_const, Measure.real, Measure.restrict_apply_univ, smul_eq_mul]; ring
      have h2 : ∫ s in (D.paramDomain \ S j), (if s ∈ S j then -(c j) else 0) = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦
          ite_eq_right_iff.mpr fun h ↦ absurd h hs.2
      rw [h1, h2, add_zero]
    rw [hterm_sj]; dsimp only [c]; ring
  have hρ_eq : 2 - ∫ s in D.paramDomain, lam s =
      2 + ∑ j : Fin m, cutoutMultiDiskWeight A ξ r j * (volume.restrict (S j) Set.univ).toReal /
        (2 * Real.pi * r j) := by
    rw [hint_lam]; ring
  have hρ_ge2 : 2 ≤ 2 - ∫ s in D.paramDomain, lam s := by
    rw [hρ_eq]
    have hsum_nn : 0 ≤ ∑ j : Fin m,
        cutoutMultiDiskWeight A ξ r j * (volume.restrict (S j) Set.univ).toReal /
          (2 * Real.pi * r j) := Finset.sum_nonneg fun j _ ↦ by
      have hp := (cutoutMultiDiskWeight_pos A ξ r j).le
      have hL := ENNReal.toReal_nonneg (a := volume.restrict (S j) Set.univ)
      have hrj := hr j
      positivity
    linarith
  have hth := D.isKSpectralSet_closure_of_modifiedDoubleLayer_isPositive
    hA hlam_meas.aestronglyMeasurable hlam_bdd hN
  rwa [max_self_one_add_sqrt_half_of_two_le hρ_ge2, hρ_eq] at hth

omit [CompleteSpace H] in
/-- When $|S_j| \le 2\pi r_j$ for every $j$, the multi-disk cutout constant satisfies
$2 + \sum_{j=1}^m \frac{p_j |S_j|}{2\pi r_j} \le 2 + \sum_{j=1}^m p_j$
(`CR_GR_n5more.tex`, lines 379–380). -/
theorem convexCutoutMultiDisk_const_le {m : ℕ} (A : H →L[ℂ] H)
    {S : Fin m → Set ℝ} {ξ : Fin m → ℂ} {r : Fin m → ℝ}
    (hr : ∀ j : Fin m, 0 < r j)
    (hL : ∀ j : Fin m, (volume.restrict (S j) Set.univ).toReal ≤ 2 * Real.pi * r j) :
    2 + ∑ j : Fin m, cutoutMultiDiskWeight A ξ r j * (volume.restrict (S j) Set.univ).toReal /
      (2 * Real.pi * r j) ≤
    2 + ∑ j : Fin m, cutoutMultiDiskWeight A ξ r j := by
  refine add_le_add_right (Finset.sum_le_sum fun j _ ↦ ?_) 2
  have hp := (cutoutMultiDiskWeight_pos A ξ r j).le
  have hrj := hr j
  have hden : 0 < 2 * Real.pi * r j := by positivity
  rw [div_le_iff₀ hden]
  exact mul_le_mul_of_nonneg_left (hL j) hp

/-- **Section 4.4 (Upper bound $K = 2 + \sum_{j=1}^m p_j$, lines 377–381)**: under the hypotheses of
`isKSpectralSet_closure_convexCutoutMultiDisk`, each arc length bound $|S_j| \le 2\pi r_j$ follows
geometrically from arclength parameterization and injectivity, so $\overline{\Omega}$ is a
$\bigl(2 + \sum_{j=1}^m p_j\bigr)$-spectral set for $A$. -/
theorem isKSpectralSet_closure_convexCutoutMultiDisk_sum
    {A : H →L[ℂ] H} (hA : spectrum ℂ A ⊆ Ω)
    {m : ℕ} {S₀ : Set ℝ} {S : Fin m → Set ℝ}
    (hS₀ : MeasurableSet S₀) (hS : ∀ j : Fin m, MeasurableSet (S j))
    (hdisj₀ : ∀ j : Fin m, Disjoint S₀ (S j))
    (hdisj : Pairwise fun i j : Fin m ↦ Disjoint (S i) (S j))
    (hunion : S₀ ∪ (⋃ j : Fin m, S j) = D.paramDomain)
    {ξ : Fin m → ℂ} {r : Fin m → ℝ} (hr : ∀ j : Fin m, 0 < r j)
    (hξ : ∀ j : Fin m, ξ j ∈ resolventSet ℂ A)
    (hnum : ∀ j : Fin m, r j * (resolvent A (ξ j)).numericalRadius ≤ 1)
    (hconv : ∀ᵐ s ∂volume.restrict S₀,
      A.numericalRange ⊆ Complex.outwardHalfPlane (D.param s) (deriv D.param s))
    (harc : ∀ j : Fin m, ∀ᵐ s ∂volume.restrict (S j),
      D.param s - ξ j = Complex.I * (r j : ℂ) * deriv D.param s) :
    ContinuousLinearMap.IsKSpectralSet A (closure Ω)
      (2 + ∑ j : Fin m, cutoutMultiDiskWeight A ξ r j) := by
  have hL : ∀ j : Fin m, (volume.restrict (S j) Set.univ).toReal ≤ 2 * Real.pi * r j :=
    fun j ↦ D.volume_restrict_le_two_pi_mul_of_arc (hS j)
      (hunion ▸ (subset_iUnion S j).trans subset_union_right) (hr j) (harc j)
  exact (D.isKSpectralSet_closure_convexCutoutMultiDisk hA hS₀ hS hdisj₀ hdisj hunion
    hr hξ hnum hconv harc).mono_const (convexCutoutMultiDisk_const_le A hr hL)

end Complex.RectifiableBoundaryDomain

end ConvexCutoutMultiDisk

end Papers.arxiv_2609_22460
