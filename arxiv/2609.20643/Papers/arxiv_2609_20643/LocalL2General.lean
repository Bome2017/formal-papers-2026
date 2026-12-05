module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vicente Vergara, "Normal-Direction Energy
   and Fourier Restriction for Convex Planar Curves", arXiv:2609.20643,
   https://arxiv.org/abs/2609.20643. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_20643/README.md.
-/

public import Papers.arxiv_2609_20643.EnergySumGeneral

import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.Fourier.NonnegTestFunction

/-!
# Rescaled Schwartz Ball Cutoffs and General Local $L^2$ Estimate

This module formalizes the frequency-localized spatial ball cutoffs and Lemma `lem:local-L2-general`
of Section 3.2 (`30_direct_general_RGM-EN.tex:246-273`) of `arXiv:2609.20643`:

- `rescaledHatCutoff`, `rescaledFreqKernel`, `fourier_rescaledHatCutoff_mul_extensionOp`, and
  `exists_ballSchwartzCutoff`: smooth frequency-compactly-supported Schwartz test functions bounded
  below on rescaled balls via `TauCeti.exists_contDiff_hasCompactSupport_fourier_nonneg`.
- `ConvexPlanarCurve.local_L2_general` (Lemma `lem:local-L2-general`).
- `ConvexPlanarCurve.memLp_and_integrable_of_generalEnergy_lt_top`: finiteness of
  `Γ.generalEnergy R f` implies `MemLp f 2 Γ.surfaceMeasure` and `Integrable f Γ.surfaceMeasure`.

All results are proved under standard Lean axioms.

## Formalization Notes

None.
-/

public section

open scoped Real ENNReal NNReal Topology InnerProductSpace FourierTransform Pointwise Convolution
open MeasureTheory Set Filter

namespace Papers.arxiv_2609_20643

/-! ### 1. Rescaled Frequency-Localized Cutoff and Extension-Operator Fourier Identity -/

lemma lintegral_finset_sum_ball {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    {f : ι → α → ℝ≥0∞} {μ : Measure α} (hf : ∀ i ∈ s, AEMeasurable (f i) μ) :
    (∫⁻ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, AEMeasurable (f i) μ :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [lintegral_add_left' hfa, ih hfs]

lemma integrable_finset_sum_ball {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    {f : ι → α → ℂ} {μ : Measure α} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

lemma integral_finset_sum_ball {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    {f : ι → α → ℂ} {μ : Measure α} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfs : ∀ i ∈ s, Integrable (f i) μ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s)) (integrable_finset_sum_ball s hfs), ih hfs]

private lemma lintegral_ofReal_norm_sq_eq_eLpNorm_sq_ball
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {g : α → ℂ}
    (hg : AEStronglyMeasurable g μ) :
    ∫⁻ x, ENNReal.ofReal (‖g x‖ ^ 2) ∂μ = (eLpNorm g 2 μ) ^ (2 : ℝ) := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) (by norm_num) hg
  rw [show ((2 : ℝ≥0) : ℝ≥0∞) = 2 by rfl, show ((2 : ℝ≥0) : ℝ) = 2 by rfl] at h
  rw [h]
  refine lintegral_congr fun x ↦ ?_
  rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]

private lemma plancherel_fourier_norm_sq_ball {g : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hg : Integrable g volume) (hg₂ : MemLp g 2 volume) :
    ∫⁻ ζ, ENNReal.ofReal (‖𝓕 g ζ‖ ^ 2) = ∫⁻ x, ENNReal.ofReal (‖g x‖ ^ 2) := by
  rw [lintegral_ofReal_norm_sq_eq_eLpNorm_sq_ball (hg.memLp_fourier_two hg₂).aestronglyMeasurable,
    lintegral_ofReal_norm_sq_eq_eLpNorm_sq_ball hg₂.aestronglyMeasurable,
    hg.eLpNorm_fourier_two_eq hg₂]

/-- Spatial cutoff $\psi(x) = \widehat{\eta}(-s(x - x_0))$ associated to a frequency bump $\eta$. -/
noncomputable def rescaledHatCutoff (η : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) (s : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  𝓕 η (-(s • (x - x₀)))

/-- Frequency kernel $\kappa(v) = s^{-2} e^{-2\pi i \langle x_0, v \rangle} \eta(s^{-1} v)$ whose
inverse Fourier transform equals `rescaledHatCutoff η x₀ s`. -/
noncomputable def rescaledFreqKernel (η : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) (s : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ((s⁻¹ ^ 2 : ℝ) : ℂ) *
    Complex.exp (((-2 * Real.pi * ⟪x₀, v⟫_ℝ : ℝ) : ℂ) * Complex.I) * η (s⁻¹ • v)

private lemma rescaledFreqKernel_props {η : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hη_cd : ContDiff ℝ (↑(⊤ : ℕ∞)) η) (hη_cs : HasCompactSupport η)
    {M_η C_η : ℝ} (_hM_pos : 0 < M_η) (_hC_nn : 0 ≤ C_η)
    (hη_supp : Function.support η ⊆ Metric.ball 0 M_η)
    (hη_bdd : ∀ u, ‖η u‖ ≤ C_η)
    (x₀ : EuclideanSpace ℝ (Fin 2)) {s : ℝ} (hs : 0 < s) :
    let ψ := rescaledHatCutoff η x₀ s
    let κ := rescaledFreqKernel η x₀ s
    Continuous ψ ∧ Integrable ψ volume ∧ Continuous κ ∧ Integrable κ volume ∧
      (∀ v, ‖κ v‖ ≤ s⁻¹ ^ 2 * C_η) ∧
      Function.support κ ⊆ Metric.ball 0 (M_η * s) ∧
      (∫ v, ‖κ v‖) = (∫ u, ‖η u‖) ∧
      (∀ x, 𝓕⁻ κ x = ψ x) := by
  dsimp only
  let ηS : SchwartzMap (EuclideanSpace ℝ (Fin 2)) ℂ := hη_cs.toSchwartzMap hη_cd
  let FηS : SchwartzMap (EuclideanSpace ℝ (Fin 2)) ℂ := 𝓕 ηS
  have hF_eq : (FηS : EuclideanSpace ℝ (Fin 2) → ℂ) = 𝓕 η := SchwartzMap.fourier_coe ηS
  have hF_cont : Continuous (𝓕 η) := hF_eq ▸ FηS.continuous
  have hF_int : Integrable (𝓕 η) volume := hF_eq ▸ FηS.integrable
  have hsub_c : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x - x₀) :=
    continuous_id.sub continuous_const
  have hsmul_c : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ s • (x - x₀)) :=
    (continuous_const (y := s)).smul hsub_c
  have hψ_cont : Continuous (rescaledHatCutoff η x₀ s) := hF_cont.comp hsmul_c.neg
  have hψ_int : Integrable (rescaledHatCutoff η x₀ s) volume := by
    have hfn : rescaledHatCutoff η x₀ s = fun x ↦ 𝓕 η ((-s) • (x - x₀)) := by
      ext x; simp [rescaledHatCutoff, neg_smul]
    rw [hfn]
    exact (hF_int.comp_smul (neg_ne_zero.mpr hs.ne')).comp_sub_right x₀
  have hκ_cont : Continuous (rescaledFreqKernel η x₀ s) := by
    unfold rescaledFreqKernel
    refine (continuous_const.mul ?_).mul
      (hη_cd.continuous.comp ((continuous_const (y := s⁻¹)).smul continuous_id))
    exact Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_const.inner continuous_id))).mul continuous_const)
  have hκ_supp : Function.support (rescaledFreqKernel η x₀ s) ⊆ Metric.ball 0 (M_η * s) := by
    intro v hv
    rw [Function.mem_support] at hv
    have hη_nz : η (s⁻¹ • v) ≠ 0 := by
      intro hz; apply hv; simp [rescaledFreqKernel, hz]
    have hmem := hη_supp (Function.mem_support.mpr hη_nz)
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hs)] at hmem
    rw [Metric.mem_ball, dist_zero_right]
    have hm := mul_lt_mul_of_pos_left hmem hs
    rwa [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul, mul_comm] at hm
  have hκ_cs : HasCompactSupport (rescaledFreqKernel η x₀ s) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (M_η * s))
      (hκ_supp.trans Metric.ball_subset_closedBall)
  have hκ_int : Integrable (rescaledFreqKernel η x₀ s) volume :=
    hκ_cont.integrable_of_hasCompactSupport hκ_cs
  have hκ_bdd : ∀ v, ‖rescaledFreqKernel η x₀ s v‖ ≤ s⁻¹ ^ 2 * C_η := by
    intro v
    dsimp [rescaledFreqKernel]
    have hexp_eq : (((-2 * Real.pi * ⟪x₀, v⟫_ℝ : ℝ) : ℂ) * Complex.I) =
        ((-(2 * Real.pi * ⟪x₀, v⟫_ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [norm_mul, norm_mul, hexp_eq, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hη_bdd _) (sq_nonneg _)
  have hκ_l1 : (∫ v, ‖rescaledFreqKernel η x₀ s v‖) = ∫ u, ‖η u‖ := by
    have hnorm_eq : (fun v ↦ ‖rescaledFreqKernel η x₀ s v‖) =
        fun v ↦ s⁻¹ ^ 2 * ‖η (s⁻¹ • v)‖ := by
      ext v
      dsimp [rescaledFreqKernel]
      have hexp_eq : (((-2 * Real.pi * ⟪x₀, v⟫_ℝ : ℝ) : ℂ) * Complex.I) =
          ((-(2 * Real.pi * ⟪x₀, v⟫_ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [norm_mul, norm_mul, hexp_eq, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (sq_nonneg _)]
    rw [hnorm_eq, integral_const_mul,
      volume.integral_comp_inv_smul_of_nonneg (fun u ↦ ‖η u‖) hs.le,
      finrank_euclideanSpace_fin, smul_eq_mul, ← mul_assoc]
    field_simp [hs.ne']
  have hκ_inv : ∀ x, 𝓕⁻ (rescaledFreqKernel η x₀ s) x = rescaledHatCutoff η x₀ s x := by
    intro x
    rw [Real.fourierInv_eq, rescaledHatCutoff, Real.fourier_eq]
    let fn : EuclideanSpace ℝ (Fin 2) → ℂ := fun u ↦
      Complex.exp (((2 * Real.pi * ⟪s • u, x - x₀⟫_ℝ : ℝ) : ℂ) * Complex.I) * η u
    have hcongr : (fun v ↦ Real.fourierChar ⟪v, x⟫_ℝ • rescaledFreqKernel η x₀ s v) =
        fun v ↦ ((s⁻¹ ^ 2 : ℝ) : ℂ) * fn (s⁻¹ • v) := by
      ext v
      dsimp [rescaledFreqKernel, fn]
      rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, smul_inv_smul₀ hs.ne']
      have hphase : Complex.exp (((2 * Real.pi * ⟪v, x⟫_ℝ : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((-2 * Real.pi * ⟪x₀, v⟫_ℝ : ℝ) : ℂ) * Complex.I) =
          Complex.exp (((2 * Real.pi * ⟪v, x - x₀⟫_ℝ : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]
        congr 1
        rw [inner_sub_right, real_inner_comm x₀ v]
        push_cast; ring
      calc Complex.exp (((2 * Real.pi * ⟪v, x⟫_ℝ : ℝ) : ℂ) * Complex.I) *
              (((s⁻¹ ^ 2 : ℝ) : ℂ) *
                Complex.exp (((-2 * Real.pi * ⟪x₀, v⟫_ℝ : ℝ) : ℂ) * Complex.I) * η (s⁻¹ • v))
          = ((s⁻¹ ^ 2 : ℝ) : ℂ) *
              ((Complex.exp (((2 * Real.pi * ⟪v, x⟫_ℝ : ℝ) : ℂ) * Complex.I) *
                Complex.exp (((-2 * Real.pi * ⟪x₀, v⟫_ℝ : ℝ) : ℂ) * Complex.I)) *
                η (s⁻¹ • v)) := by ring
        _ = ((s⁻¹ ^ 2 : ℝ) : ℂ) *
              (Complex.exp (((2 * Real.pi * ⟪v, x - x₀⟫_ℝ : ℝ) : ℂ) * Complex.I) *
                η (s⁻¹ • v)) := by rw [hphase]
    rw [hcongr, integral_const_mul,
      volume.integral_comp_inv_smul_of_nonneg fn hs.le,
      finrank_euclideanSpace_fin, Complex.real_smul, ← mul_assoc]
    have hsc : ((s⁻¹ ^ 2 : ℝ) : ℂ) * ((s ^ 2 : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul]; push_cast; field_simp [hs.ne']
    rw [hsc, one_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp [fn]
    rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, inner_neg_right, neg_neg,
      real_inner_smul_left, real_inner_smul_right]
  exact ⟨hψ_cont, hψ_int, hκ_cont, hκ_int, hκ_bdd, hκ_supp, hκ_l1, hκ_inv⟩

/-- Fourier transform formula and support localization for `(rescaledHatCutoff η x₀ s) * E_Γ g`. -/
lemma fourier_rescaledHatCutoff_mul_extensionOp (Γ : ConvexPlanarCurve)
    {η : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hη_cd : ContDiff ℝ (↑(⊤ : ℕ∞)) η) (hη_cs : HasCompactSupport η)
    {M_η C_η : ℝ} (hM_pos : 0 < M_η) (hC_nn : 0 ≤ C_η)
    (hη_supp : Function.support η ⊆ Metric.ball 0 M_η)
    (hη_bdd : ∀ u, ‖η u‖ ≤ C_η)
    (x₀ : EuclideanSpace ℝ (Fin 2)) {s : ℝ} (hs : 0 < s)
    {g : EuclideanSpace ℝ (Fin 2) → ℂ} (hg : Integrable g Γ.surfaceMeasure) :
    let ψ := rescaledHatCutoff η x₀ s
    let κ := rescaledFreqKernel η x₀ s
    let H : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦ ψ x * Γ.extensionOp g x
    let G : EuclideanSpace ℝ (Fin 2) → ℂ := fun ζ ↦ ∫ ξ, κ (ζ - ξ) * g ξ ∂Γ.surfaceMeasure
    Continuous H ∧ Integrable H volume ∧ Continuous G ∧ Integrable G volume ∧ MemLp G 2 volume ∧
      𝓕 H = G ∧
      ∀ S : Set (EuclideanSpace ℝ (Fin 2)),
        (∀ ξ ∈ Γ.carrier, ξ ∉ S → g ξ = 0) →
        Function.support G ⊆ S + Metric.ball 0 (M_η * s) := by
  dsimp only
  have : IsFiniteMeasure Γ.surfaceMeasure := Γ.isFiniteMeasure_surfaceMeasure
  obtain ⟨hψ_cont, hψ_int, hκ_cont, hκ_int, hκ_bdd, hκ_supp, _, hκ_inv⟩ :=
    rescaledFreqKernel_props hη_cd hη_cs hM_pos hC_nn hη_supp hη_bdd x₀ hs
  let ψ := rescaledHatCutoff η x₀ s
  let κ := rescaledFreqKernel η x₀ s
  let H : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦ ψ x * Γ.extensionOp g x
  let G : EuclideanSpace ℝ (Fin 2) → ℂ := fun ζ ↦ ∫ ξ, κ (ζ - ξ) * g ξ ∂Γ.surfaceMeasure
  have hH_cont : Continuous H := hψ_cont.mul (Γ.continuous_extensionOp hg)
  have hH_int : Integrable H volume := by
    set B_g := ∫ ξ, ‖g ξ‖ ∂Γ.surfaceMeasure
    refine (hψ_int.norm.mul_const B_g).mono' hH_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp [H]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (Γ.norm_extensionOp_le x) (norm_nonneg _)
  have hG_cont : Continuous G := by
    refine MeasureTheory.continuous_of_dominated
      (bound := fun ξ ↦ (s⁻¹ ^ 2 * C_η) * ‖g ξ‖) ?_ ?_ (hg.norm.const_mul _) ?_
    · intro ζ
      exact ((hκ_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable).mul
        hg.aestronglyMeasurable
    · intro ζ
      refine Filter.Eventually.of_forall fun ξ ↦ ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hκ_bdd _) (norm_nonneg _)
    · refine Filter.Eventually.of_forall fun ξ ↦ ?_
      exact (hκ_cont.comp (continuous_id.sub continuous_const)).mul continuous_const
  have hcar_comp : IsCompact Γ.carrier := by
    rw [ConvexPlanarCurve.carrier_def]
    exact isCompact_Icc.image_of_continuousOn (Γ.continuousOn_pos.mono Γ.Icc_subset_paramDomain)
  obtain ⟨R_Γ, hR_Γ⟩ := hcar_comp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))
  have hcar_compl_zero : Γ.surfaceMeasure Γ.carrierᶜ = 0 := by
    rw [ConvexPlanarCurve.surfaceMeasure_def,
      Measure.map_apply_of_aemeasurable Γ.aemeasurable_pos hcar_comp.isClosed.measurableSet.compl,
      ConvexPlanarCurve.arcLengthMeasure_def]
    have hpre : Γ.pos ⁻¹' Γ.carrierᶜ ∩ Set.Icc 0 Γ.length = ∅ := by
      ext t
      simp only [mem_inter_iff, mem_preimage, mem_compl_iff, ConvexPlanarCurve.carrier_def,
        mem_image, mem_empty_iff_false, iff_false, not_and]
      intro hnot ht
      exact hnot ⟨t, ht, rfl⟩
    rw [Measure.restrict_apply' measurableSet_Icc, hpre, measure_empty]
  have hG_supp_any : ∀ S : Set (EuclideanSpace ℝ (Fin 2)),
      (∀ ξ ∈ Γ.carrier, ξ ∉ S → g ξ = 0) →
      Function.support G ⊆ S + Metric.ball 0 (M_η * s) := by
    intro S hgS ζ hζ
    rw [Function.mem_support] at hζ
    by_contra hnot
    apply hζ
    dsimp [G]
    refine integral_eq_zero_of_ae ?_
    have hae_car : ∀ᵐ ξ ∂Γ.surfaceMeasure, ξ ∈ Γ.carrier := by
      rw [ae_iff]; exact hcar_compl_zero
    filter_upwards [hae_car] with ξ hξ
    by_cases hξS : ξ ∈ S
    · have hκ0 : κ (ζ - ξ) = 0 := by
        by_contra hκ_nz
        apply hnot
        exact ⟨ξ, hξS, ζ - ξ, hκ_supp (Function.mem_support.mpr hκ_nz), by simp⟩
      simp [hκ0]
    · simp [hgS ξ hξ hξS]
  have hG_cs : HasCompactSupport G := by
    have hsub1 : Function.support G ⊆ Γ.carrier + Metric.ball 0 (M_η * s) :=
      hG_supp_any Γ.carrier (fun _ h1 h2 ↦ (h2 h1).elim)
    have hsub2 : Γ.carrier + Metric.ball 0 (M_η * s) ⊆
        Metric.closedBall 0 (|R_Γ| + M_η * s) := by
      rintro _ ⟨ξ, hξ, e, he, rfl⟩
      have h1 : ‖ξ‖ ≤ R_Γ := by simpa [Metric.mem_closedBall, dist_zero_right] using hR_Γ hξ
      have h2 : ‖e‖ < M_η * s := by simpa [Metric.mem_ball, dist_zero_right] using he
      rw [Metric.mem_closedBall, dist_zero_right]
      calc ‖ξ + e‖ ≤ ‖ξ‖ + ‖e‖ := norm_add_le _ _
        _ ≤ |R_Γ| + M_η * s := by linarith [le_abs_self R_Γ]
    exact HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (|R_Γ| + M_η * s))
      (hsub1.trans hsub2)
  have hG_int : Integrable G volume := hG_cont.integrable_of_hasCompactSupport hG_cs
  have hG_l2 : MemLp G 2 volume := hG_cont.memLp_of_hasCompactSupport hG_cs
  have hinv_G : 𝓕⁻ G = H := by
    ext x
    rw [Real.fourierInv_eq]
    dsimp [G, H]
    have hprod_int : Integrable (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        Real.fourierChar ⟪q.1, x⟫_ℝ • (κ (q.1 - q.2) * g q.2))
        (volume.prod Γ.surfaceMeasure) := by
      have hmeas_q : AEStronglyMeasurable
          (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
            Real.fourierChar ⟪q.1, x⟫_ℝ • (κ (q.1 - q.2) * g q.2))
          (volume.prod Γ.surfaceMeasure) := by
        have hc1 : Continuous (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
            (Real.fourierChar ⟪q.1, x⟫_ℝ : ℂ) * κ (q.1 - q.2)) :=
          (continuous_subtype_val.comp (Real.continuous_fourierChar.comp
            (continuous_fst.inner continuous_const))).mul
            (hκ_cont.comp (continuous_fst.sub continuous_snd))
        have heq_fn : (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
            Real.fourierChar ⟪q.1, x⟫_ℝ • (κ (q.1 - q.2) * g q.2)) =
            fun q ↦ ((Real.fourierChar ⟪q.1, x⟫_ℝ : ℂ) * κ (q.1 - q.2)) * g q.2 := by
          ext q; simp [Circle.smul_def, mul_assoc]
        rw [heq_fn]
        exact hc1.aestronglyMeasurable.mul hg.aestronglyMeasurable.comp_snd
      refine ⟨hmeas_q, ?_⟩
      rw [HasFiniteIntegral, lintegral_prod_symm _ hmeas_q.eNorm]
      have hinner_b : ∀ ξ, (∫⁻ ζ, ‖Real.fourierChar ⟪ζ, x⟫_ℝ • (κ (ζ - ξ) * g ξ)‖ₑ) =
          ENNReal.ofReal (∫ v, ‖κ v‖) * ‖g ξ‖ₑ := by
        intro ξ
        have h1 : (fun ζ ↦ ‖Real.fourierChar ⟪ζ, x⟫_ℝ • (κ (ζ - ξ) * g ξ)‖ₑ) =
            fun ζ ↦ ENNReal.ofReal ‖κ (ζ - ξ)‖ * ‖g ξ‖ₑ := by
          ext ζ; rw [Circle.smul_def, smul_eq_mul, eNorm_mul, eNorm_mul]
          have hfc : ‖(Real.fourierChar ⟪ζ, x⟫_ℝ : ℂ)‖ₑ = 1 := by simp
          rw [hfc, one_mul, ofReal_norm]
        have hm_κ : Measurable (fun ζ ↦ ENNReal.ofReal ‖κ (ζ - ξ)‖) := by
          have hc : Continuous (fun ζ ↦ κ (ζ - ξ)) :=
            hκ_cont.comp (continuous_id.sub continuous_const)
          exact hc.norm.measurable.ennreal_ofReal
        rw [h1, lintegral_mul_const'' _ hm_κ.aemeasurable]
        congr 1
        have htr : (∫⁻ ζ, ENNReal.ofReal ‖κ (ζ - ξ)‖) = ∫⁻ v, ENNReal.ofReal ‖κ v‖ :=
          lintegral_sub_right_eq_self (fun v ↦ ENNReal.ofReal ‖κ v‖) ξ
        rw [htr, ← ofReal_integral_eq_lintegral_ofReal hκ_int.norm
          (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)]
      simp_rw [hinner_b]
      rw [lintegral_const_mul'' _ hg.aestronglyMeasurable.eNorm]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg.hasFiniteIntegral
    have hpush_smul : (∫ ζ, Real.fourierChar ⟪ζ, x⟫_ℝ • ∫ ξ, κ (ζ - ξ) * g ξ ∂Γ.surfaceMeasure) =
        ∫ ζ, ∫ ξ, Real.fourierChar ⟪ζ, x⟫_ℝ • (κ (ζ - ξ) * g ξ) ∂Γ.surfaceMeasure := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun ζ ↦ ?_)
      simp only [Circle.smul_def, smul_eq_mul, ← integral_const_mul]
    rw [hpush_smul, MeasureTheory.integral_integral_swap hprod_int]
    have hinner_eval : ∀ ξ,
        (∫ ζ, Real.fourierChar ⟪ζ, x⟫_ℝ • (κ (ζ - ξ) * g ξ)) =
          ψ x * (Complex.exp (((2 * Real.pi * ⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) * g ξ) := by
      intro ξ
      have hsh : (∫ ζ, Real.fourierChar ⟪ζ, x⟫_ℝ • (κ (ζ - ξ) * g ξ)) =
          ∫ v, Real.fourierChar ⟪v + ξ, x⟫_ℝ • (κ v * g ξ) := by
        have := (integral_add_right_eq_self (μ := volume)
          (fun ζ : EuclideanSpace ℝ (Fin 2) ↦ Real.fourierChar ⟪ζ, x⟫_ℝ • (κ (ζ - ξ) * g ξ)) ξ).symm
        simpa [add_sub_cancel_right] using this
      rw [hsh]
      have hfac : (fun v ↦ Real.fourierChar ⟪v + ξ, x⟫_ℝ • (κ v * g ξ)) =
          fun v ↦ (Real.fourierChar ⟪v, x⟫_ℝ • κ v) *
            (Complex.exp (((2 * Real.pi * ⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) * g ξ) := by
        ext v
        rw [inner_add_left, AddChar.map_add_eq_mul, Circle.smul_def, Circle.smul_def,
          Circle.coe_mul, smul_eq_mul, smul_eq_mul, Real.fourierChar_apply (⟪ξ, x⟫_ℝ),
          real_inner_comm ξ x]
        ring
      rw [hfac, integral_mul_const, ← Real.fourierInv_eq, hκ_inv x]
    simp_rw [hinner_eval]
    rw [integral_const_mul, ← Γ.extensionOp_def]
  have hF_H : 𝓕 H = G := by
    have hFG_int : Integrable (𝓕 G) volume := by
      have hfn : 𝓕 G = fun x ↦ H (-x) := by
        ext x; rw [← hinv_G, Real.fourierInv_eq_fourier_neg, neg_neg]
      rw [hfn]
      exact hH_int.comp_neg
    rw [← hinv_G]
    exact hG_cont.fourier_fourierInv_eq hG_int hFG_int
  exact ⟨hH_cont, hH_int, hG_cont, hG_int, hG_l2, hF_H, hG_supp_any⟩

/-- Existence of a frequency-compactly-supported Schwartz test function family `ψ_R x₀` bounded
below on `Metric.ball x₀ R`, together with smooth compactly supported frequency data for both
`ψ_R` and `ψ_R ^ 2`. -/
theorem exists_ballSchwartzCutoff :
    ∃ (η₀ η₂ : EuclideanSpace ℝ (Fin 2) → ℂ) (δ₀ c₀ M_ψ A₀ C_η₂ : ℝ),
      ContDiff ℝ (↑(⊤ : ℕ∞)) η₀ ∧ HasCompactSupport η₀ ∧
      ContDiff ℝ (↑(⊤ : ℕ∞)) η₂ ∧ HasCompactSupport η₂ ∧
      0 < δ₀ ∧ 0 < c₀ ∧ 0 < M_ψ ∧ 1 ≤ A₀ ∧ 0 ≤ C_η₂ ∧
      Function.support η₀ ⊆ Metric.ball 0 (A₀ / δ₀) ∧
      Function.support η₂ ⊆ Metric.ball 0 (2 * A₀ / δ₀) ∧
      (∀ u, ‖η₂ u‖ ≤ C_η₂) ∧
      ∀ (x₀ : EuclideanSpace ℝ (Fin 2)) {R : ℝ}, 0 < R →
        (∀ x ∈ Metric.ball x₀ R, c₀ ≤ ‖rescaledHatCutoff η₀ x₀ (δ₀ / R) x‖) ∧
        (∀ x, ‖rescaledHatCutoff η₀ x₀ (δ₀ / R) x‖ ≤ M_ψ) ∧
        (∀ x, (rescaledHatCutoff η₀ x₀ (δ₀ / R) x) ^ 2 =
          rescaledHatCutoff η₂ x₀ (δ₀ / R) x) := by
  obtain ⟨η₀, hη₀_cd, hη₀_cs, _, hη₀_pos⟩ :=
    TauCeti.exists_contDiff_hasCompactSupport_fourier_nonneg (V := EuclideanSpace ℝ (Fin 2))
  let ηS : SchwartzMap (EuclideanSpace ℝ (Fin 2)) ℂ := hη₀_cs.toSchwartzMap hη₀_cd
  let FηS : SchwartzMap (EuclideanSpace ℝ (Fin 2)) ℂ := 𝓕 ηS
  have hF_cont : Continuous (𝓕 η₀) := (SchwartzMap.fourier_coe ηS) ▸ FηS.continuous
  have h0_re : 0 < (𝓕 η₀ 0).re := (Complex.lt_def.mp hη₀_pos).1
  set c₀ := (𝓕 η₀ 0).re / 2
  have hc₀_pos : 0 < c₀ := half_pos h0_re
  have hcont_re : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦ (𝓕 η₀ (-y)).re) :=
    Complex.continuous_re.comp (hF_cont.comp continuous_neg)
  obtain ⟨δ₀, hδ₀_pos, hδ₀_ball⟩ := Metric.continuousAt_iff.mp hcont_re.continuousAt c₀ hc₀_pos
  have hc₀_le_norm : ∀ y : EuclideanSpace ℝ (Fin 2), ‖y‖ < δ₀ → c₀ ≤ ‖𝓕 η₀ (-y)‖ := by
    intro y hy
    have hd : dist y 0 < δ₀ := by rwa [dist_zero_right]
    have hclose := hδ₀_ball hd
    rw [neg_zero, Real.dist_eq] at hclose
    have hre_ge : c₀ ≤ (𝓕 η₀ (-y)).re := by
      have := (abs_lt.mp hclose).1; dsimp [c₀] at *; linarith
    exact hre_ge.trans (Complex.abs_re_le_norm (𝓕 η₀ (-y)) |>.trans' (le_abs_self _))
  have hη₀_int : Integrable η₀ volume := hη₀_cd.continuous.integrable_of_hasCompactSupport hη₀_cs
  set M_ψ := max 1 (∫ u, ‖η₀ u‖)
  have hM_ψ_pos : 0 < M_ψ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hF_bdd : ∀ y, ‖𝓕 η₀ y‖ ≤ M_ψ := by
    intro y
    rw [Real.fourier_eq]
    calc ‖∫ u, Real.fourierChar (-⟪u, y⟫_ℝ) • η₀ u‖
        ≤ ∫ u, ‖Real.fourierChar (-⟪u, y⟫_ℝ) • η₀ u‖ := norm_integral_le_integral_norm _
      _ = ∫ u, ‖η₀ u‖ := integral_congr_ae (Filter.Eventually.of_forall fun u ↦ by simp)
      _ ≤ M_ψ := le_max_right _ _
  let η₂ := η₀ ⋆[ContinuousLinearMap.mul ℂ ℂ] η₀
  have hη₂_cd : ContDiff ℝ (↑(⊤ : ℕ∞)) η₂ := by
    have hconv : η₂ = η₀ ⋆[ContinuousLinearMap.mul ℝ ℂ] η₀ := by
      ext v; simp [η₂, convolution_def]
    rw [hconv]
    exact hη₀_cs.contDiff_convolution_left _ hη₀_cd hη₀_int.locallyIntegrable
  have hη₂_cs : HasCompactSupport η₂ := hη₀_cs.convolution _ hη₀_cs
  obtain ⟨R₀, hR₀⟩ := hη₀_cs.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))
  set r₀ := |R₀| + 1
  have hr₀_pos : 0 < r₀ := by positivity
  have hsupp₀ : Function.support η₀ ⊆ Metric.ball 0 r₀ := by
    intro u hu
    have h1 : ‖u‖ ≤ R₀ := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR₀ (subset_tsupport _ hu)
    rw [Metric.mem_ball, dist_zero_right]
    dsimp [r₀]; linarith [le_abs_self R₀]
  have hsupp₂ : Function.support η₂ ⊆ Metric.ball 0 (2 * r₀) := by
    intro v hv
    rw [Function.mem_support] at hv
    by_contra hnot
    rw [Metric.mem_ball, dist_zero_right, not_lt] at hnot
    apply hv
    change ∫ u, η₀ u * η₀ (v - u) = 0
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    by_cases h1 : η₀ u = 0
    · simp [h1]
    · have hu_lt : ‖u‖ < r₀ := by
        simpa [Metric.mem_ball, dist_zero_right] using hsupp₀ (Function.mem_support.mpr h1)
      have h2 : η₀ (v - u) = 0 := by
        by_contra h2
        have hvu_lt : ‖v - u‖ < r₀ := by
          simpa [Metric.mem_ball, dist_zero_right] using hsupp₀ (Function.mem_support.mpr h2)
        have hv_lt : ‖v‖ < 2 * r₀ := by
          calc ‖v‖ = ‖u + (v - u)‖ := by simp
            _ ≤ ‖u‖ + ‖v - u‖ := norm_add_le _ _
            _ < r₀ + r₀ := add_lt_add hu_lt hvu_lt
            _ = 2 * r₀ := by ring
        linarith
      simp [h2]
  set A₀ := max 1 (r₀ * δ₀)
  have hA₀_ge1 : 1 ≤ A₀ := le_max_left _ _
  have hr₀_le : r₀ ≤ A₀ / δ₀ := by
    rw [le_div_iff₀ hδ₀_pos]; exact le_max_right _ _
  obtain ⟨C_η₀, hC_η₀⟩ := hη₀_cd.continuous.bounded_above_of_compact_support hη₀_cs
  set C_η₂ := max 0 (|C_η₀| * ∫ u, ‖η₀ u‖)
  have hη₂_bdd : ∀ v, ‖η₂ v‖ ≤ C_η₂ := by
    intro v
    have hdef : η₂ v = ∫ u, η₀ u * η₀ (v - u) := rfl
    rw [hdef]
    have hint_p : Integrable (fun u ↦ ‖η₀ u * η₀ (v - u)‖) volume := by
      refine (hη₀_int.norm.mul_const |C_η₀|).mono' ?_ (Filter.Eventually.of_forall fun u ↦ ?_)
      · exact (hη₀_cd.continuous.mul
          (hη₀_cd.continuous.comp (continuous_const.sub continuous_id))).norm.aestronglyMeasurable
      · rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul]
        exact mul_le_mul_of_nonneg_left ((hC_η₀ (v - u)).trans (le_abs_self _)) (norm_nonneg _)
    calc ‖∫ u, η₀ u * η₀ (v - u)‖
        ≤ ∫ u, ‖η₀ u * η₀ (v - u)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ u, |C_η₀| * ‖η₀ u‖ := integral_mono hint_p (hη₀_int.norm.const_mul _) fun u ↦ by
          rw [norm_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right ((hC_η₀ (v - u)).trans (le_abs_self _)) (norm_nonneg _)
      _ = |C_η₀| * ∫ u, ‖η₀ u‖ := integral_const_mul _ _
      _ ≤ C_η₂ := le_max_right _ _
  refine ⟨η₀, η₂, δ₀, c₀, M_ψ, A₀, C_η₂, hη₀_cd, hη₀_cs, hη₂_cd, hη₂_cs,
    hδ₀_pos, hc₀_pos, hM_ψ_pos, hA₀_ge1, le_max_left _ _,
    hsupp₀.trans (Metric.ball_subset_ball hr₀_le),
    hsupp₂.trans (Metric.ball_subset_ball (by
      calc 2 * r₀ ≤ 2 * (A₀ / δ₀) := mul_le_mul_of_nonneg_left hr₀_le two_pos.le
        _ = 2 * A₀ / δ₀ := by ring)),
    hη₂_bdd, fun x₀ {R} hR ↦ ⟨?_, fun x ↦ hF_bdd _, fun x ↦ ?_⟩⟩
  · intro x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    refine hc₀_le_norm ((δ₀ / R) • (x - x₀)) ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hδ₀_pos hR)]
    calc (δ₀ / R) * ‖x - x₀‖ < (δ₀ / R) * R := mul_lt_mul_of_pos_left hx (div_pos hδ₀_pos hR)
      _ = δ₀ := div_mul_cancel₀ _ hR.ne'
  · simp only [rescaledHatCutoff]
    rw [sq, ← Real.fourier_mul_convolution_eq hη₀_int hη₀_int]

/-! ### 2. General Local $L^2$ Estimate (`lem:local-L2-general`) -/

/-- Weighted Cauchy–Schwarz inequality `(∫_I w * h)^2 ≤ (∫_I w) * (∫_I w * h^2)` for nonnegative
integrands via the nonnegative quadratic discriminant `∫_I w * (h - λ)^2 ≥ 0`. -/
lemma sq_setIntegral_mul_le {I : Set ℝ} {w h : ℝ → ℝ}
    (hw_nn : ∀ t, 0 ≤ w t) (hw_int : IntegrableOn w I volume)
    (hwh_int : IntegrableOn (fun t ↦ w t * h t) I volume)
    (hwh2_int : IntegrableOn (fun t ↦ w t * h t ^ 2) I volume) :
    (∫ t in I, w t * h t) ^ 2 ≤ (∫ t in I, w t) * (∫ t in I, w t * h t ^ 2) := by
  set A := ∫ t in I, w t
  set B := ∫ t in I, w t * h t
  set C := ∫ t in I, w t * h t ^ 2
  have hquad : ∀ lam : ℝ, 0 ≤ C - 2 * lam * B + lam ^ 2 * A := by
    intro lam
    have hnn : 0 ≤ ∫ t in I, w t * (h t - lam) ^ 2 :=
      integral_nonneg fun t ↦ mul_nonneg (hw_nn t) (sq_nonneg _)
    let f1 : ℝ → ℝ := fun t ↦ w t * h t ^ 2
    let f2 : ℝ → ℝ := fun t ↦ (2 * lam) * (w t * h t)
    let f3 : ℝ → ℝ := fun t ↦ lam ^ 2 * w t
    have hexp : ∫ t in I, w t * (h t - lam) ^ 2 = ∫ t in I, ((f1 - f2) t + f3 t) :=
      integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by dsimp [f1, f2, f3]; ring)
    rw [hexp, integral_add (hwh2_int.sub (hwh_int.const_mul (2 * lam)))
      (hw_int.const_mul (lam ^ 2))] at hnn
    dsimp only [Pi.sub_apply, f1, f2, f3] at hnn
    rw [integral_sub hwh2_int (hwh_int.const_mul (2 * lam)),
      integral_const_mul, integral_const_mul] at hnn
    exact hnn
  have hA_nn : 0 ≤ A := integral_nonneg hw_nn
  rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
  · have hB0 : B = 0 := by
      by_contra hB_ne
      have hq := hquad ((C + 1) / (2 * B))
      rw [← hA0, mul_zero, add_zero] at hq
      have h1 : 2 * ((C + 1) / (2 * B)) * B = C + 1 := by field_simp [hB_ne]
      linarith
    rw [hB0, ← hA0]; simp
  · have hq := hquad (B / A)
    have hm := mul_nonneg hA_pos.le hq
    have halg : A * (C - 2 * (B / A) * B + (B / A) ^ 2 * A) = A * C - B ^ 2 := by
      field_simp [hA_pos.ne']; ring
    linarith

namespace ConvexPlanarCurve

/-- Lemma `lem:local-L2-general`: on any arc `[a₀, b₀] ⊆ [0, L]` of angular range at most `π / 2`,
for any frequency-compactly-supported bump `η₂` (`ψ₂_R(x) = rescaledHatCutoff η₂ x₀ (δ₀ / R) x`),
`∫ ‖ψ₂_R x‖^2 ‖E_Γ g x‖^2 dx ≤ C_L2 * R * ∫ ‖g‖^2 dσ` uniformly in `R > 0`, `x₀ ∈ ℝ²`, and any
`g ∈ L^2(Γ, dσ)` supported in `Γ.pos '' [a₀, b₀]`. -/
theorem local_L2_general (Γ : ConvexPlanarCurve)
    {η₂ : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hη₂_cd : ContDiff ℝ (↑(⊤ : ℕ∞)) η₂) (hη₂_cs : HasCompactSupport η₂)
    {δ₀ B₂ C_η₂ : ℝ} (hδ₀_pos : 0 < δ₀) (hB₂_pos : 0 < B₂) (hC_η₂_nn : 0 ≤ C_η₂)
    (hη₂_supp : Function.support η₂ ⊆ Metric.ball 0 (B₂ / δ₀))
    (hη₂_bdd : ∀ u, ‖η₂ u‖ ≤ C_η₂) :
    ∃ C_L2 > 0, ∀ {a₀ b₀ : ℝ},
      Set.Icc a₀ b₀ ⊆ Set.Icc 0 Γ.length →
      Γ.angle b₀ - Γ.angle a₀ ≤ Real.pi / 2 →
      ∀ (x₀ : EuclideanSpace ℝ (Fin 2)) {R : ℝ}, 0 < R →
      ∀ {g : EuclideanSpace ℝ (Fin 2) → ℂ},
        Integrable g Γ.surfaceMeasure → MemLp g 2 Γ.surfaceMeasure →
        (∀ ξ, ξ ∉ Γ.pos '' Set.Icc a₀ b₀ → g ξ = 0) →
        ∫⁻ x, ENNReal.ofReal
            (‖rescaledHatCutoff η₂ x₀ (δ₀ / R) x‖ ^ 2 * ‖Γ.extensionOp g x‖ ^ 2) ≤
          ENNReal.ofReal (C_L2 * R) *
            ∫⁻ ξ, ENNReal.ofReal (‖g ξ‖ ^ 2) ∂Γ.surfaceMeasure := by
  have hη₂_int : Integrable η₂ volume := hη₂_cd.continuous.integrable_of_hasCompactSupport hη₂_cs
  set L1_η₂ := ∫ u, ‖η₂ u‖
  have hL1_nn : 0 ≤ L1_η₂ := integral_nonneg fun _ ↦ norm_nonneg _
  set C_L2 := max 1 ((4 * Real.sqrt 2 * (C_η₂ / δ₀ ^ 2) * B₂) * L1_η₂)
  have hC_L2_pos : 0 < C_L2 := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C_L2, hC_L2_pos, fun {a₀ b₀} hab_Icc hang x₀ {R} hR {g} hg_int hg_l2 hg_supp ↦ ?_⟩
  set s := δ₀ / R
  have hs_pos : 0 < s := div_pos hδ₀_pos hR
  have hM_pos : 0 < B₂ / δ₀ := div_pos hB₂_pos hδ₀_pos
  obtain ⟨_, hH_int, _, _, _, hF_H, _⟩ :=
    fourier_rescaledHatCutoff_mul_extensionOp Γ hη₂_cd hη₂_cs hM_pos hC_η₂_nn
      hη₂_supp hη₂_bdd x₀ hs_pos hg_int
  obtain ⟨_, _, hκ_cont, hκ_int, hκ_bdd, hκ_supp, hκ_l1, _⟩ :=
    rescaledFreqKernel_props hη₂_cd hη₂_cs hM_pos hC_η₂_nn hη₂_supp hη₂_bdd x₀ hs_pos
  let H : EuclideanSpace ℝ (Fin 2) → ℂ :=
    fun x ↦ rescaledHatCutoff η₂ x₀ s x * Γ.extensionOp g x
  let κ := rescaledFreqKernel η₂ x₀ s
  let G : EuclideanSpace ℝ (Fin 2) → ℂ := fun ζ ↦ ∫ ξ, κ (ζ - ξ) * g ξ ∂Γ.surfaceMeasure
  have hH_l2 : MemLp H 2 volume := by
    set B_g := ∫ ξ, ‖g ξ‖ ∂Γ.surfaceMeasure
    have hF_bdd : ∀ y, ‖𝓕 η₂ y‖ ≤ L1_η₂ := by
      intro y; rw [Real.fourier_eq]
      calc ‖∫ u, Real.fourierChar (-⟪u, y⟫_ℝ) • η₂ u‖
          ≤ ∫ u, ‖Real.fourierChar (-⟪u, y⟫_ℝ) • η₂ u‖ := norm_integral_le_integral_norm _
        _ = L1_η₂ := integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by simp)
    have hH_bdd : ∀ x, ‖H x‖ ≤ L1_η₂ * B_g := fun x ↦ by
      dsimp [H, rescaledHatCutoff]
      rw [norm_mul]
      exact mul_le_mul (hF_bdd _) (Γ.norm_extensionOp_le x) (norm_nonneg _) hL1_nn
    change eLpNorm H 2 volume < ⊤
    have hsq_lt : (eLpNorm H 2 volume) ^ (2 : ℝ) < ⊤ := by
      rw [← lintegral_ofReal_norm_sq_eq_eLpNorm_sq_ball hH_int.aestronglyMeasurable]
      calc ∫⁻ x, ENNReal.ofReal (‖H x‖ ^ 2)
          ≤ ∫⁻ x, ENNReal.ofReal (L1_η₂ * B_g) * ENNReal.ofReal ‖H x‖ := by
            refine lintegral_mono fun x ↦ ?_
            rw [← ENNReal.ofReal_mul (mul_nonneg hL1_nn (integral_nonneg fun _ ↦ norm_nonneg _))]
            exact ENNReal.ofReal_le_ofReal (by
              calc ‖H x‖ ^ 2 = ‖H x‖ * ‖H x‖ := sq _
                _ ≤ (L1_η₂ * B_g) * ‖H x‖ :=
                  mul_le_mul_of_nonneg_right (hH_bdd x) (norm_nonneg _))
        _ = ENNReal.ofReal (L1_η₂ * B_g) * ∫⁻ x, ENNReal.ofReal ‖H x‖ :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ < ⊤ := by
            have hfin : HasFiniteIntegral H volume := hH_int.hasFiniteIntegral
            rw [HasFiniteIntegral] at hfin
            exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simpa [ofReal_norm] using hfin)
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_rpow_of_pos (by norm_num : (0 : ℝ) < 2)] at hsq_lt
    exact lt_irrefl ⊤ hsq_lt
  have hplanch : ∫⁻ x, ENNReal.ofReal
      (‖rescaledHatCutoff η₂ x₀ s x‖ ^ 2 * ‖Γ.extensionOp g x‖ ^ 2) =
      ∫⁻ ζ, ENNReal.ofReal (‖G ζ‖ ^ 2) := by
    have heq : (fun x ↦ ENNReal.ofReal
        (‖rescaledHatCutoff η₂ x₀ s x‖ ^ 2 * ‖Γ.extensionOp g x‖ ^ 2)) =
        fun x ↦ ENNReal.ofReal (‖H x‖ ^ 2) := by
      ext x; dsimp [H]; rw [norm_mul, mul_pow]
    rw [heq, ← plancherel_fourier_norm_sq_ball hH_int hH_l2, hF_H]
  rw [hplanch]
  have hg_param_int : IntegrableOn (fun t ↦ g (Γ.pos t)) (Set.Icc a₀ b₀) volume := by
    have hg' : Integrable g (Measure.map Γ.pos Γ.arcLengthMeasure) := by
      rwa [← Γ.surfaceMeasure_def]
    have h1 := (integrable_map_measure hg'.aestronglyMeasurable Γ.aemeasurable_pos).mp hg'
    rw [ConvexPlanarCurve.arcLengthMeasure_def] at h1
    exact Integrable.mono_measure h1 (Measure.restrict_mono hab_Icc le_rfl)
  have hg_sq_param : IntegrableOn (fun t ↦ ‖g (Γ.pos t)‖ ^ 2) (Set.Icc a₀ b₀) volume := by
    have hg2' : Integrable (fun ξ ↦ ‖g ξ‖ ^ 2) (Measure.map Γ.pos Γ.arcLengthMeasure) := by
      rw [← Γ.surfaceMeasure_def]
      exact hg_l2.integrable_norm_pow (by norm_num)
    have h1 := (integrable_map_measure hg2'.aestronglyMeasurable Γ.aemeasurable_pos).mp hg2'
    rw [ConvexPlanarCurve.arcLengthMeasure_def] at h1
    exact Integrable.mono_measure h1 (Measure.restrict_mono hab_Icc le_rfl)
  have hchord := Γ.biLipschitz_of_angle_range_le_pi_div_two
    (hab_Icc.trans Γ.Icc_subset_paramDomain) hang
  set C_row := 4 * Real.sqrt 2 * (C_η₂ / δ₀ ^ 2) * B₂
  have hC_row_nn : 0 ≤ C_row := by positivity
  have hrow_bdd : ∀ ζ : EuclideanSpace ℝ (Fin 2),
      ∫ t in Set.Icc a₀ b₀, ‖κ (ζ - Γ.pos t)‖ ≤ C_row * R := by
    intro ζ
    by_cases hne : ∃ t₀ ∈ Set.Icc a₀ b₀, κ (ζ - Γ.pos t₀) ≠ 0
    · obtain ⟨t₀, ht₀, hκ_t₀⟩ := hne
      have hrad_eq : (B₂ / δ₀) * s = B₂ * R⁻¹ := by dsimp [s]; field_simp [hδ₀_pos.ne', hR.ne']
      have ht₀_ball : ‖ζ - Γ.pos t₀‖ < B₂ * R⁻¹ := by
        have hm := hκ_supp (Function.mem_support.mpr hκ_t₀)
        rwa [hrad_eq, Metric.mem_ball, dist_zero_right] at hm
      set J_ζ := Set.Icc (t₀ - 2 * Real.sqrt 2 * B₂ * R⁻¹) (t₀ + 2 * Real.sqrt 2 * B₂ * R⁻¹)
      have hsupp_J : ∀ t ∈ Set.Icc a₀ b₀, t ∉ J_ζ → ‖κ (ζ - Γ.pos t)‖ = 0 := by
        intro t ht hnot
        rw [norm_eq_zero]
        by_contra hnz
        have ht_ball : ‖ζ - Γ.pos t‖ < B₂ * R⁻¹ := by
          have hm := hκ_supp (Function.mem_support.mpr hnz)
          rwa [hrad_eq, Metric.mem_ball, dist_zero_right] at hm
        have hch_t := hchord t ht t₀ ht₀
        have hpos_diff : ‖Γ.pos t - Γ.pos t₀‖ < 2 * B₂ * R⁻¹ := by
          calc ‖Γ.pos t - Γ.pos t₀‖ = ‖(ζ - Γ.pos t₀) - (ζ - Γ.pos t)‖ := by
                congr 1; abel
            _ ≤ ‖ζ - Γ.pos t₀‖ + ‖ζ - Γ.pos t‖ := norm_sub_le _ _
            _ < B₂ * R⁻¹ + B₂ * R⁻¹ := add_lt_add ht₀_ball ht_ball
            _ = 2 * B₂ * R⁻¹ := by ring
        have habs_t : |t - t₀| ≤ 2 * Real.sqrt 2 * B₂ * R⁻¹ := by
          have h1 := hch_t.trans hpos_diff.le
          have hm := mul_le_mul_of_nonneg_left h1 (show 0 ≤ Real.sqrt 2 by positivity)
          have hsq2 : Real.sqrt 2 * (Real.sqrt 2 / 2) = 1 := by
            rw [mul_div_assoc', ← Real.sqrt_mul (by norm_num), Real.sqrt_mul_self (by norm_num),
              div_self two_ne_zero]
          rw [← mul_assoc, hsq2, one_mul] at hm
          exact hm.trans_eq (by ring)
        apply hnot
        rw [abs_le] at habs_t
        exact ⟨by linarith [habs_t.1], by linarith [habs_t.2]⟩
      have hκ_cont_t : ContinuousOn (fun t ↦ ‖κ (ζ - Γ.pos t)‖) (Set.Icc a₀ b₀) :=
        (hκ_cont.comp_continuousOn (continuousOn_const.sub
          (Γ.continuousOn_pos.mono (hab_Icc.trans Γ.Icc_subset_paramDomain)))).norm
      have hint_t : IntegrableOn (fun t ↦ ‖κ (ζ - Γ.pos t)‖) (Set.Icc a₀ b₀) volume :=
        hκ_cont_t.integrableOn_Icc
      have heq_ind : ∫ t in Set.Icc a₀ b₀, ‖κ (ζ - Γ.pos t)‖ =
          ∫ t in Set.Icc a₀ b₀ ∩ J_ζ, ‖κ (ζ - Γ.pos t)‖ := by
        rw [← integral_indicator measurableSet_Icc,
          ← integral_indicator (measurableSet_Icc.inter measurableSet_Icc)]
        refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
        by_cases ht1 : t ∈ Set.Icc a₀ b₀
        · by_cases ht2 : t ∈ J_ζ
          · rw [Set.indicator_of_mem ht1,
              Set.indicator_of_mem (show t ∈ Set.Icc a₀ b₀ ∩ J_ζ from ⟨ht1, ht2⟩)]
          · have hm : t ∉ Set.Icc a₀ b₀ ∩ J_ζ := fun h ↦ ht2 h.2
            rw [Set.indicator_of_mem ht1, Set.indicator_of_notMem hm, hsupp_J t ht1 ht2]
        · have hm : t ∉ Set.Icc a₀ b₀ ∩ J_ζ := fun h ↦ ht1 h.1
          rw [Set.indicator_of_notMem ht1, Set.indicator_of_notMem hm]
      have hbd_κ : ∀ t, ‖κ (ζ - Γ.pos t)‖ ≤ (C_η₂ / δ₀ ^ 2) * R ^ 2 := fun t ↦
        (hκ_bdd _).trans_eq (by dsimp [s]; field_simp [hδ₀_pos.ne', hR.ne'])
      rw [heq_ind]
      calc ∫ t in Set.Icc a₀ b₀ ∩ J_ζ, ‖κ (ζ - Γ.pos t)‖
          ≤ ∫ _t in Set.Icc a₀ b₀ ∩ J_ζ, (C_η₂ / δ₀ ^ 2) * R ^ 2 :=
            setIntegral_mono (hint_t.mono_set Set.inter_subset_left)
              (integrableOn_const (hs := (measure_mono Set.inter_subset_right).trans_lt
                (by simp [J_ζ]) |>.ne))
              hbd_κ
        _ = (volume.real (Set.Icc a₀ b₀ ∩ J_ζ)) * ((C_η₂ / δ₀ ^ 2) * R ^ 2) := by
            rw [setIntegral_const, smul_eq_mul]
        _ ≤ (volume.real J_ζ) * ((C_η₂ / δ₀ ^ 2) * R ^ 2) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact measureReal_mono Set.inter_subset_right (by simp [J_ζ])
        _ = (4 * Real.sqrt 2 * B₂ * R⁻¹) * ((C_η₂ / δ₀ ^ 2) * R ^ 2) := by
            have hvol : volume.real J_ζ = 4 * Real.sqrt 2 * B₂ * R⁻¹ := by
              rw [measureReal_def, Real.volume_Icc]
              have hlen_nn : 0 ≤ (t₀ + 2 * Real.sqrt 2 * B₂ * R⁻¹) -
                  (t₀ - 2 * Real.sqrt 2 * B₂ * R⁻¹) := by
                have : 0 ≤ 2 * Real.sqrt 2 * B₂ * R⁻¹ := by positivity
                linarith
              rw [ENNReal.toReal_ofReal hlen_nn]; ring
            rw [hvol]
        _ = C_row * R := by dsimp [C_row]; field_simp [hR.ne']
    · push Not at hne
      have hzero : ∫ t in Set.Icc a₀ b₀, ‖κ (ζ - Γ.pos t)‖ = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ norm_eq_zero.mpr (hne t ht)
      rw [hzero]; positivity
  have hG_pt : ∀ ζ : EuclideanSpace ℝ (Fin 2),
      ‖G ζ‖ ^ 2 ≤ (C_row * R) * ∫ t in Set.Icc a₀ b₀, ‖κ (ζ - Γ.pos t)‖ * ‖g (Γ.pos t)‖ ^ 2 := by
    intro ζ
    have hg_aesm_map : AEStronglyMeasurable g (Measure.map Γ.pos Γ.arcLengthMeasure) := by
      rw [← ConvexPlanarCurve.surfaceMeasure_def]
      exact hg_int.aestronglyMeasurable
    have hκ_sub_cont : Continuous (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ κ (ζ - ξ)) :=
      hκ_cont.comp (continuous_const.sub continuous_id)
    have hG_param : G ζ = ∫ t in Set.Icc a₀ b₀, κ (ζ - Γ.pos t) * g (Γ.pos t) := by
      dsimp [G]
      have hmap := MeasureTheory.integral_map Γ.aemeasurable_pos
        (hκ_sub_cont.aestronglyMeasurable.mul hg_aesm_map)
      dsimp only [Pi.mul_apply] at hmap
      rw [ConvexPlanarCurve.surfaceMeasure_def, hmap, ConvexPlanarCurve.arcLengthMeasure_def]
      have hae_Ioo : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 Γ.length)), t ∈ Set.Ioo 0 Γ.length := by
        rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
        exact ae_restrict_mem measurableSet_Ioo
      have hcongr : (fun t ↦ κ (ζ - Γ.pos t) * g (Γ.pos t)) =ᵐ[
          volume.restrict (Set.Icc 0 Γ.length)]
          (Set.Icc a₀ b₀).indicator (fun t ↦ κ (ζ - Γ.pos t) * g (Γ.pos t)) := by
        filter_upwards [hae_Ioo] with t ht
        by_cases ht_in : t ∈ Set.Icc a₀ b₀
        · simp [Set.indicator_of_mem ht_in]
        · have hnot : Γ.pos t ∉ Γ.pos '' Set.Icc a₀ b₀ := by
            rwa [Γ.pos_mem_image_iff_of_mem_Ioo hab_Icc ht]
          simp [Set.indicator_of_notMem ht_in, hg_supp _ hnot]
      rw [integral_congr_ae hcongr, integral_indicator measurableSet_Icc,
        Measure.restrict_restrict measurableSet_Icc, Set.inter_eq_left.mpr hab_Icc]
    have hw_cont : ContinuousOn (fun t ↦ ‖κ (ζ - Γ.pos t)‖) (Set.Icc a₀ b₀) :=
      (hκ_cont.comp_continuousOn (continuousOn_const.sub
        (Γ.continuousOn_pos.mono (hab_Icc.trans Γ.Icc_subset_paramDomain)))).norm
    have hw_int : IntegrableOn (fun t ↦ ‖κ (ζ - Γ.pos t)‖) (Set.Icc a₀ b₀) volume :=
      hw_cont.integrableOn_Icc
    have hwh_int : IntegrableOn (fun t ↦ ‖κ (ζ - Γ.pos t)‖ * ‖g (Γ.pos t)‖)
        (Set.Icc a₀ b₀) volume := by
      refine (hg_param_int.norm.const_mul (s⁻¹ ^ 2 * C_η₂)).mono' ?_
        (Filter.Eventually.of_forall fun t ↦ ?_)
      · exact (hw_cont.aestronglyMeasurable measurableSet_Icc).mul
          hg_param_int.norm.aestronglyMeasurable
      · rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
        exact mul_le_mul_of_nonneg_right (hκ_bdd _) (norm_nonneg _)
    have hwh2_int : IntegrableOn (fun t ↦ ‖κ (ζ - Γ.pos t)‖ * ‖g (Γ.pos t)‖ ^ 2)
        (Set.Icc a₀ b₀) volume := by
      refine (hg_sq_param.const_mul (s⁻¹ ^ 2 * C_η₂)).mono' ?_
        (Filter.Eventually.of_forall fun t ↦ ?_)
      · exact (hw_cont.aestronglyMeasurable measurableSet_Icc).mul
          hg_sq_param.aestronglyMeasurable
      · rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (sq_nonneg _))]
        exact mul_le_mul_of_nonneg_right (hκ_bdd _) (sq_nonneg _)
    have hnorm_G : ‖G ζ‖ ≤ ∫ t in Set.Icc a₀ b₀, ‖κ (ζ - Γ.pos t)‖ * ‖g (Γ.pos t)‖ := by
      rw [hG_param]
      exact (norm_integral_le_integral_norm _).trans_eq
        (integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ norm_mul _ _))
    calc ‖G ζ‖ ^ 2
        ≤ (∫ t in Set.Icc a₀ b₀, ‖κ (ζ - Γ.pos t)‖ * ‖g (Γ.pos t)‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm_G 2
      _ ≤ (∫ t in Set.Icc a₀ b₀, ‖κ (ζ - Γ.pos t)‖) *
            (∫ t in Set.Icc a₀ b₀, ‖κ (ζ - Γ.pos t)‖ * ‖g (Γ.pos t)‖ ^ 2) :=
          sq_setIntegral_mul_le (fun _ ↦ norm_nonneg _) hw_int hwh_int hwh2_int
      _ ≤ (C_row * R) * ∫ t in Set.Icc a₀ b₀, ‖κ (ζ - Γ.pos t)‖ * ‖g (Γ.pos t)‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (hrow_bdd ζ)
            (integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (sq_nonneg _))
  have htonelli : ∫⁻ ζ, ENNReal.ofReal (‖G ζ‖ ^ 2) ≤
      ENNReal.ofReal ((C_row * L1_η₂) * R) *
        ∫⁻ t in Set.Icc a₀ b₀, ENNReal.ofReal (‖g (Γ.pos t)‖ ^ 2) := by
    let gm : ℝ → ℂ := hg_param_int.aestronglyMeasurable.mk (fun t ↦ g (Γ.pos t))
    have hgm_meas : Measurable gm :=
      hg_param_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    have hgm_ae : (fun t ↦ g (Γ.pos t)) =ᵐ[volume.restrict (Set.Icc a₀ b₀)] gm :=
      hg_param_int.aestronglyMeasurable.ae_eq_mk
    let posClamp : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ Γ.pos (min Γ.length (max 0 t))
    have hposClamp_cont : Continuous posClamp :=
      (Γ.continuousOn_pos.mono Γ.Icc_subset_paramDomain).comp_continuous
        (continuous_const.min (continuous_const.max continuous_id))
        fun _ ↦ ⟨le_min Γ.length_pos.le (le_max_left _ _), min_le_left _ _⟩
    have hjoint_meas : Measurable
        (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
          ENNReal.ofReal (‖κ (p.1 - posClamp p.2)‖ * ‖gm p.2‖ ^ 2)) :=
      Measurable.ennreal_ofReal
        (((hκ_cont.comp (continuous_fst.sub
          (hposClamp_cont.comp continuous_snd))).norm.measurable).mul
          ((hgm_meas.comp measurable_snd).norm.pow_const 2))
    calc ∫⁻ ζ, ENNReal.ofReal (‖G ζ‖ ^ 2)
        ≤ ∫⁻ ζ, ENNReal.ofReal ((C_row * R) *
            ∫ t in Set.Icc a₀ b₀, ‖κ (ζ - Γ.pos t)‖ * ‖g (Γ.pos t)‖ ^ 2) :=
          lintegral_mono fun ζ ↦ ENNReal.ofReal_le_ofReal (hG_pt ζ)
      _ ≤ ∫⁻ ζ, ENNReal.ofReal (C_row * R) *
            ∫⁻ t in Set.Icc a₀ b₀, ENNReal.ofReal (‖κ (ζ - posClamp t)‖ * ‖gm t‖ ^ 2) := by
          refine lintegral_mono fun ζ ↦ ?_
          rw [ENNReal.ofReal_mul (by positivity)]
          refine mul_le_mul_of_nonneg_left ?_ zero_le
          have hw2 : IntegrableOn (fun t ↦ ‖κ (ζ - Γ.pos t)‖ * ‖g (Γ.pos t)‖ ^ 2)
              (Set.Icc a₀ b₀) volume := by
            have hwc : ContinuousOn (fun t ↦ ‖κ (ζ - Γ.pos t)‖) (Set.Icc a₀ b₀) :=
              (hκ_cont.comp_continuousOn (continuousOn_const.sub
                (Γ.continuousOn_pos.mono (hab_Icc.trans Γ.Icc_subset_paramDomain)))).norm
            refine (hg_sq_param.const_mul (s⁻¹ ^ 2 * C_η₂)).mono'
              ((hwc.aestronglyMeasurable measurableSet_Icc).mul hg_sq_param.aestronglyMeasurable)
              (Filter.Eventually.of_forall fun t ↦ by
                rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (sq_nonneg _))]
                exact mul_le_mul_of_nonneg_right (hκ_bdd _) (sq_nonneg _))
          rw [ofReal_integral_eq_lintegral_ofReal hw2
            (Filter.Eventually.of_forall fun _ ↦ mul_nonneg (norm_nonneg _) (sq_nonneg _))]
          refine le_of_eq (lintegral_congr_ae ?_)
          filter_upwards [hgm_ae, ae_restrict_mem measurableSet_Icc] with t hgt ht
          have ht0 := hab_Icc ht
          dsimp [posClamp]
          rw [hgt, max_eq_right ht0.1, min_eq_right ht0.2]
      _ = ENNReal.ofReal (C_row * R) *
            ∫⁻ t in Set.Icc a₀ b₀, ∫⁻ ζ,
              ENNReal.ofReal (‖κ (ζ - posClamp t)‖ * ‖gm t‖ ^ 2) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_lintegral_swap hjoint_meas.aemeasurable]
      _ = ENNReal.ofReal ((C_row * L1_η₂) * R) *
            ∫⁻ t in Set.Icc a₀ b₀, ENNReal.ofReal (‖g (Γ.pos t)‖ ^ 2) := by
          have hinner_ζ : ∀ t, (∫⁻ ζ, ENNReal.ofReal (‖κ (ζ - posClamp t)‖ * ‖gm t‖ ^ 2)) =
              ENNReal.ofReal L1_η₂ * ENNReal.ofReal (‖gm t‖ ^ 2) := by
            intro t
            have h1 : (fun ζ ↦ ENNReal.ofReal (‖κ (ζ - posClamp t)‖ * ‖gm t‖ ^ 2)) =
                fun ζ ↦ ENNReal.ofReal ‖κ (ζ - posClamp t)‖ * ENNReal.ofReal (‖gm t‖ ^ 2) := by
              ext ζ; rw [ENNReal.ofReal_mul (norm_nonneg _)]
            have hm_κ : Measurable (fun ζ ↦ ENNReal.ofReal ‖κ (ζ - posClamp t)‖) := by
              have hc : Continuous (fun ζ ↦ κ (ζ - posClamp t)) :=
                hκ_cont.comp (continuous_id.sub continuous_const)
              exact hc.norm.measurable.ennreal_ofReal
            rw [h1, lintegral_mul_const'' _ hm_κ.aemeasurable,
              lintegral_sub_right_eq_self (fun v ↦ ENNReal.ofReal ‖κ v‖) (posClamp t),
              ← ofReal_integral_eq_lintegral_ofReal hκ_int.norm
                (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _), hκ_l1]
          simp_rw [hinner_ζ]
          rw [lintegral_const_mul'' _ ((hgm_meas.norm.pow_const 2).ennreal_ofReal.aemeasurable),
            ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          · congr 1; ring
          · refine lintegral_congr_ae ?_
            filter_upwards [hgm_ae] with t hgt; rw [← hgt]
  have hsurf_eq : ∫⁻ ξ, ENNReal.ofReal (‖g ξ‖ ^ 2) ∂Γ.surfaceMeasure =
      ∫⁻ t in Set.Icc a₀ b₀, ENNReal.ofReal (‖g (Γ.pos t)‖ ^ 2) := by
    have h1 := Γ.lintegral_indicator_cap_sq_eq measurableSet_Icc hab_Icc hg_int.aestronglyMeasurable
    have hind : Set.indicator (Γ.pos '' Set.Icc a₀ b₀) g = g := by
      ext ξ
      by_cases hξ : ξ ∈ Γ.pos '' Set.Icc a₀ b₀
      · simp [Set.indicator_of_mem hξ]
      · simp [Set.indicator_of_notMem hξ, hg_supp ξ hξ]
    rwa [hind] at h1
  rw [hsurf_eq]
  exact htonelli.trans (mul_le_mul_of_nonneg_right
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) hR.le)) zero_le)

/-- Whenever `Γ.generalEnergy R f < ⊤` (`R > 0`) for an a.e.-strongly measurable `f`, `f` belongs
to `L^2(Γ, dσ)` and `L^1(Γ, dσ)`. -/
lemma memLp_and_integrable_of_generalEnergy_lt_top (Γ : ConvexPlanarCurve) {R : ℝ} (hR : 0 < R)
    {f : EuclideanSpace ℝ (Fin 2) → ℂ} (hf : AEStronglyMeasurable f Γ.surfaceMeasure)
    (hfin : Γ.generalEnergy R f < ⊤) :
    MemLp f 2 Γ.surfaceMeasure ∧ Integrable f Γ.surfaceMeasure := by
  have hM_tot_pos : 0 < (Γ.turningMeasure Set.univ).toReal := by
    have h0 : Γ.pos 0 ∈ Γ.carrier := by
      rw [ConvexPlanarCurve.carrier_def]
      exact ⟨0, ⟨le_rfl, Γ.length_pos.le⟩, rfl⟩
    exact ENNReal.toReal_pos
      (lt_of_lt_of_le (Γ.turningMeasure_intrinsicBall_pos_of_pos h0 Γ.structuralRadius_pos)
        (measure_mono (Set.subset_univ _))).ne' (Γ.turningMeasure_ne_top _)
  set D_max := 2 + R⁻¹ * (max R Γ.terminalThreshold * (Γ.turningMeasure Set.univ).toReal)
  have hD_max_pos : 0 < D_max := by
    have : 0 < max R Γ.terminalThreshold :=
      lt_of_lt_of_le (by linarith [Γ.one_le_terminalThreshold]) (le_max_right _ _)
    positivity
  have hf_comp : AEStronglyMeasurable (fun t ↦ f (Γ.pos t)) Γ.arcLengthMeasure := by
    have hf' : AEStronglyMeasurable f (Measure.map Γ.pos Γ.arcLengthMeasure) := by
      rwa [← ConvexPlanarCurve.surfaceMeasure_def]
    exact hf'.comp_aemeasurable Γ.aemeasurable_pos
  have hsq_fin : (∫⁻ t in Set.Icc 0 Γ.length, ENNReal.ofReal (‖f (Γ.pos t)‖ ^ 2)) < ⊤ := by
    set S_f := ∫⁻ t in Set.Icc 0 Γ.length, ENNReal.ofReal (‖f (Γ.pos t)‖ ^ 2)
    have hm_t : AEMeasurable (fun t ↦ ENNReal.ofReal (‖f (Γ.pos t)‖ ^ 2))
        (volume.restrict (Set.Icc 0 Γ.length)) := by
      have h := (hf_comp.norm.pow 2).aemeasurable.ennreal_ofReal
      rwa [ConvexPlanarCurve.arcLengthMeasure_def] at h
    have hle_E : (S_f * S_f) * ENNReal.ofReal D_max⁻¹ ≤ Γ.generalEnergy R f := by
      rw [Γ.generalEnergy_eq_param_lintegral hf]
      have h1 : (S_f * S_f) * ENNReal.ofReal D_max⁻¹ =
          ∫⁻ t in Set.Icc 0 Γ.length, ∫⁻ s in Set.Icc 0 Γ.length,
            ENNReal.ofReal (‖f (Γ.pos t)‖ ^ 2 * ‖f (Γ.pos s)‖ ^ 2 / D_max) := by
        have hinner : ∀ t, (∫⁻ s in Set.Icc 0 Γ.length,
            ENNReal.ofReal (‖f (Γ.pos t)‖ ^ 2 * ‖f (Γ.pos s)‖ ^ 2 / D_max)) =
            ENNReal.ofReal D_max⁻¹ * ENNReal.ofReal (‖f (Γ.pos t)‖ ^ 2) * S_f := by
          intro t
          have heq : (fun s ↦ ENNReal.ofReal (‖f (Γ.pos t)‖ ^ 2 * ‖f (Γ.pos s)‖ ^ 2 / D_max)) =
              fun s ↦ (ENNReal.ofReal D_max⁻¹ * ENNReal.ofReal (‖f (Γ.pos t)‖ ^ 2)) *
                ENNReal.ofReal (‖f (Γ.pos s)‖ ^ 2) := by
            ext s
            rw [div_eq_inv_mul, ENNReal.ofReal_mul (by positivity),
              ENNReal.ofReal_mul (sq_nonneg _), mul_assoc]
          rw [heq, lintegral_const_mul'' _ hm_t]
        simp_rw [hinner]
        have hu_eq : (fun t ↦ ENNReal.ofReal D_max⁻¹ * ENNReal.ofReal (‖f (Γ.pos t)‖ ^ 2) * S_f) =
            fun t ↦ ENNReal.ofReal (‖f (Γ.pos t)‖ ^ 2) * (S_f * ENNReal.ofReal D_max⁻¹) := by
          ext t; ring
        rw [hu_eq, lintegral_mul_const'' _ hm_t, mul_assoc]
      rw [h1]
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (by positivity) ?_ ?_)
      · have hcu_pos := Γ.terminalCutoff_pos hR
          (by rw [ConvexPlanarCurve.carrier_def]; exact ⟨t, ht, rfl⟩)
        have hm_ge := le_max_left (Γ.terminalCutoff R (Γ.pos t)) (Γ.terminalCutoff R (Γ.pos s))
        linarith [norm_nonneg (Γ.normal t - Γ.normal s), hm_ge]
      · have hnorm_le : ‖Γ.normal t - Γ.normal s‖ ≤ 2 :=
          (norm_sub_le _ _).trans (by simp [ConvexPlanarCurve.normal_def]; norm_num)
        have hcut_ub : ∀ u ∈ Set.Icc 0 Γ.length,
            Γ.terminalCutoff R (Γ.pos u) ≤
              R⁻¹ * (max R Γ.terminalThreshold * (Γ.turningMeasure Set.univ).toReal) := by
          intro u hu
          rw [ConvexPlanarCurve.terminalCutoff_def, div_eq_mul_inv]
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hR.le)
          have hge := Γ.terminalScale_ge_inv_mul R
            (by rw [ConvexPlanarCurve.carrier_def]; exact ⟨u, hu, rfl⟩)
          have hpos_m : 0 < max R Γ.terminalThreshold * (Γ.turningMeasure Set.univ).toReal := by
            have : 0 < max R Γ.terminalThreshold :=
              lt_of_lt_of_le (by linarith [Γ.one_le_terminalThreshold]) (le_max_right _ _)
            positivity
          have hm := inv_anti₀ (inv_pos.mpr hpos_m) hge
          rwa [inv_inv] at hm
        dsimp [D_max]
        linarith [max_le (hcut_ub t ht) (hcut_ub s hs)]
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    have hd_ne : ENNReal.ofReal D_max⁻¹ ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (inv_pos.mpr hD_max_pos)).ne'
    rw [htop, ENNReal.top_mul (by simp), ENNReal.top_mul hd_ne] at hle_E
    exact not_lt_of_ge hle_E hfin
  have hl2 : MemLp f 2 Γ.surfaceMeasure := by
    change eLpNorm f 2 Γ.surfaceMeasure < ⊤
    have hsq : (eLpNorm f 2 Γ.surfaceMeasure) ^ (2 : ℝ) < ⊤ := by
      rw [← lintegral_ofReal_norm_sq_eq_eLpNorm_sq_ball hf,
        Γ.lintegral_surfaceMeasure_eq ((hf_comp.norm.pow 2).aemeasurable.ennreal_ofReal)]
      exact hsq_fin
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_rpow_of_pos (by norm_num : (0 : ℝ) < 2)] at hsq
    exact lt_irrefl ⊤ hsq
  have : IsFiniteMeasure Γ.surfaceMeasure := Γ.isFiniteMeasure_surfaceMeasure
  exact ⟨hl2, hl2.integrable (by norm_num)⟩

end ConvexPlanarCurve

end Papers.arxiv_2609_20643
