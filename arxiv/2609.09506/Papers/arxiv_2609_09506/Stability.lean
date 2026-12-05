module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filip Bělík, Akil Narayan, John Turnage,
   "Constructive Tchakaloff results and well-conditioned quadrature through randomized least
   squares", arXiv:2609.09506, https://arxiv.org/abs/2609.09506. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_09506.Concentration
public import Papers.arxiv_2609_09506.Pruning

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Positive, Stable, and Constructive Tchakaloff Quadrature Rules

Formalizes `cor:positive-intermediate-rule`, `thm:finite-sample-weight-approximation-positive`,
`lemma:condition-number-reduction`, `rem:absolute-condition-number-reduction`,
`lemma:reference-weight-empirical-concentration`, `thm:stable-intermediate-rule`,
`cor:stable-intermediate-approximation`, `thm:l2-tchakaloff`, `thm:l2-tchakaloff-conjugate`,
and joint `[0, 1]` witnesses (`arXiv:2609.09506`: `ls-positive-weights.tex` 604–1009,
`preliminaries.tex` 714–749 & 846–883, `caratheodory.tex` 85–98). Errata: none.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_09506

open MeasureTheory Filter ProbabilityTheory Complex
open scoped ENNReal NNReal Topology BigOperators Interval Matrix.Norms.L2Operator

/-! ### 1. Positive Intermediate Least-Squares Rule (`cor:positive-intermediate-rule`) -/

section PositiveIntermediate

variable {D : Type*} [MeasurableSpace D]

private lemma ae_nonneg_rieszRep_pos_density_pi {μ : Measure D} {N M : ℕ}
    {φ : Fin N → D → ℂ} {Lfn : trialSubmodule φ →ₗ[ℂ] ℂ} {τsq : D → ℝ}
    (hτ : IsSamplingDensity μ φ τsq) (hnp : IsNonnegPair μ φ Lfn) :
    ∀ᵐ ω ∂(Measure.pi fun _ : Fin M ↦ samplingMeasure μ τsq), ∀ m : Fin M,
      (rieszRep φ Lfn (ω m)).im = 0 ∧ 0 ≤ (rieszRep φ Lfn (ω m)).re ∧ 0 < τsq (ω m) := by
  let ρ := samplingMeasure μ τsq; have := isProbabilityMeasure_samplingMeasure hτ
  have hae : ∀ᵐ x ∂ρ, (rieszRep φ Lfn x).im = 0 ∧ 0 ≤ (rieszRep φ Lfn x).re ∧ 0 < τsq x := by
    filter_upwards [samplingMeasure_absolutelyContinuous μ τsq hnp.ae_nonneg_re,
      ae_samplingMeasure_density_pos hτ] with x hx1 hx2; exact ⟨hx1.1, hx1.2, hx2⟩
  exact ae_all_iff.mpr fun m ↦
    (measurePreserving_eval (fun _ : Fin M ↦ ρ) m).quasiMeasurePreserving.ae hae

private lemma measureReal_inter_ae_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (A B : Set Ω) (hB : ∀ᵐ ω ∂P, ω ∈ B) :
    P.real (A ∩ B) = P.real A := by
  have hBc : P Bᶜ = 0 := ae_iff.mp hB
  have hle : P A ≤ P (A ∩ B) :=
    (measure_mono fun ω hω ↦ (em (ω ∈ B)).elim (fun h ↦ Or.inl ⟨hω, h⟩) Or.inr).trans
      ((measure_union_le (A ∩ B) Bᶜ).trans_eq (by rw [hBc, add_zero]))
  simp only [measureReal_def, le_antisymm (measure_mono Set.inter_subset_left) hle]

/-- **Nonnegative and positive intermediate rule** (`cor:positive-intermediate-rule`,
`thm:finite-sample-weight-approximation-positive`, `ls-positive-weights.tex:604-639`). -/
theorem positive_intermediate_rule {μ : Measure D} {N : ℕ} (hN : 0 < N)
    {φ : Fin N → D → ℂ} (hφ : IsL2Orthonormal μ φ) (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ)
    {τsq : D → ℝ} (hτ : IsSamplingDensity μ φ τsq) (hnp : IsNonnegPair μ φ Lfn)
    (hadm : IsRelAdmissible μ φ Lfn τsq) {σ ξ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hξ0 : 0 < ξ) (hξ1 : ξ < 1) : ∃ J : ℝ, 1 ≤ J ∧ ∃ M : ℕ, 0 < M ∧
      (6 * (samplingParamQ μ φ τsq).toReal * J / σ ^ 2) * Real.log (4 * (N : ℝ) / ξ) ≤ M ∧
      (M : ℝ) ≤ (7 * (samplingParamQ μ φ τsq).toReal * J / σ ^ 2) * Real.log (4 * (N : ℝ) / ξ) ∧
      1 - ξ < (Measure.pi fun _ : Fin M ↦ samplingMeasure μ τsq).real
        { ω : Fin M → D | IsUnit (empGramian φ τsq ω) ∧
          IsExactOnV φ Lfn ω (lsWeights φ Lfn τsq ω) ∧ ∀ m : Fin M,
            (lsWeights φ Lfn τsq ω m).im = 0 ∧ 0 ≤ (lsWeights φ Lfn τsq ω m).re ∧
            (0 < (rieszRep φ Lfn (ω m)).re → 0 < (lsWeights φ Lfn τsq ω m).re) } := by
  obtain ⟨J, hJ1, M, hM_pos, hM_lo, hM_hi, hprob⟩ :=
    finite_sample_weight_approx_rel hN hφ Lfn hτ hadm hσ0 hξ0 hξ1
  let ρ := samplingMeasure μ τsq
  have : IsProbabilityMeasure ρ := isProbabilityMeasure_samplingMeasure hτ
  let E₁ : Set (Fin M → D) := { ω | IsUnit (empGramian φ τsq ω) ∧ IsExactOnV φ Lfn ω
    (lsWeights φ Lfn τsq ω) ∧ ∀ m : Fin M, ‖(M : ℂ) * lsWeights φ Lfn τsq ω m -
      refWeight φ Lfn τsq (ω m)‖ ≤ σ * ‖refWeight φ Lfn τsq (ω m)‖ }
  let E₂ : Set (Fin M → D) := { ω | ∀ m : Fin M, (rieszRep φ Lfn (ω m)).im = 0 ∧
    0 ≤ (rieszRep φ Lfn (ω m)).re ∧ 0 < τsq (ω m) }
  have hsub : E₁ ∩ E₂ ⊆ { ω : Fin M → D | IsUnit (empGramian φ τsq ω) ∧
      IsExactOnV φ Lfn ω (lsWeights φ Lfn τsq ω) ∧ ∀ m : Fin M,
        (lsWeights φ Lfn τsq ω m).im = 0 ∧ 0 ≤ (lsWeights φ Lfn τsq ω m).re ∧
        (0 < (rieszRep φ Lfn (ω m)).re → 0 < (lsWeights φ Lfn τsq ω m).re) } := by
    rintro ω ⟨⟨hG, hex, hrel⟩, hE₂⟩; refine ⟨hG, hex, fun m ↦ ?_⟩
    have hw_im := real_lsWeights_of_isRealPreserving hφ hnp.isRealPreserving hG m
    obtain ⟨hLim, hLre, hτpos⟩ := hE₂ m
    let r := (rieszRep φ Lfn (ω m)).re / τsq (ω m); have hr_nn : 0 ≤ r := div_nonneg hLre hτpos.le
    have hω_eq : refWeight φ Lfn τsq (ω m) = (r : ℂ) := by
      rw [refWeight_def, show rieszRep φ Lfn (ω m) = ((rieszRep φ Lfn (ω m)).re : ℂ) from
        Complex.ext rfl (by simp [hLim]), Complex.star_def, Complex.conj_ofReal,
        Complex.ofReal_div]
    have hbd_re : |(M : ℝ) * (lsWeights φ Lfn τsq ω m).re - r| ≤ σ * r := by
      have hm := hrel m
      rw [show lsWeights φ Lfn τsq ω m = ((lsWeights φ Lfn τsq ω m).re : ℂ) from
          Complex.ext rfl (by simp [hw_im]), hω_eq,
        show (M : ℂ) * ((lsWeights φ Lfn τsq ω m).re : ℂ) - (r : ℂ) =
          (((M : ℝ) * (lsWeights φ Lfn τsq ω m).re - r : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg hr_nn] at hm
      exact hm
    have hlow : (1 - σ) * r ≤ (M : ℝ) * (lsWeights φ Lfn τsq ω m).re := by
      linarith [(abs_le.mp hbd_re).1]
    exact ⟨hw_im, nonneg_of_mul_nonneg_right ((mul_nonneg (sub_pos.mpr hσ1).le hr_nn).trans hlow)
      (Nat.cast_pos.mpr hM_pos), fun hL_pos ↦ pos_of_mul_pos_right
      ((mul_pos (sub_pos.mpr hσ1) (div_pos hL_pos hτpos)).trans_le hlow)
      (Nat.cast_pos.mpr hM_pos).le⟩
  exact ⟨J, hJ1, M, hM_pos, hM_lo, hM_hi, lt_of_lt_of_le (hprob.trans_eq
    (measureReal_inter_ae_eq E₁ E₂ (ae_nonneg_rieszRep_pos_density_pi hτ hnp)).symm)
    (measureReal_mono hsub)⟩

end PositiveIntermediate

/-! ### 2. Condition-Number Reduction (`lemma:condition-number-reduction`) -/

section ConditionReduction

variable {D : Type*} [MeasurableSpace D]

private lemma quadCondNum_fin_zero {W : D → ℝ} (hW : ∀ y, 0 < W y)
    (x : Fin 0 → D) (w : Fin 0 → ℂ) : quadCondNum W x w = 0 :=
  le_antisymm (by simpa using quadCondNum_le_sum_div hW x w)
    (quadCondNum_nonneg W x w ⟨0, by rintro _ ⟨u, _, _, rfl⟩; simp [quadEval_def]⟩)

private lemma nat_mul_norm_le {M : ℕ} {w r : ℂ} : (M : ℝ) * ‖w‖ ≤ ‖(M : ℂ) * w - r‖ + ‖r‖ := by
  have h1 := norm_add_le ((M : ℂ) * w - r) r
  rwa [sub_add_cancel, norm_mul, Complex.norm_natCast] at h1

/-- **Condition-number reduction under relative weight approximation**
(`lemma:condition-number-reduction`, `ls-positive-weights.tex:649-686`). -/
theorem quadCondNum_le_of_rel_weight_err {N M : ℕ} (φ : Fin N → D → ℂ)
    (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ) (τsq : D → ℝ) {W : D → ℝ} (hW : ∀ y, 0 < W y)
    (x : Fin M → D) (w : Fin M → ℂ) {σ : ℝ} (hrel : ∀ m : Fin M,
      ‖(M : ℂ) * w m - refWeight φ Lfn τsq (x m)‖ ≤ σ * ‖refWeight φ Lfn τsq (x m)‖) :
    quadCondNum W x w ≤ ((1 + σ) / (M : ℝ)) * ∑ m : Fin M, refWeightMag φ Lfn τsq W (x m) := by
  by_cases hM : M = 0
  · subst hM; simp [quadCondNum_fin_zero hW x w]
  · have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM)
    refine (quadCondNum_le_sum_div hW x w).trans ?_; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    have hdiv : ‖w m‖ ≤ ((1 + σ) / (M : ℝ)) * ‖refWeight φ Lfn τsq (x m)‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀' hM_pos]
      linarith [nat_mul_norm_le (M := M) (w := w m) (r := refWeight φ Lfn τsq (x m)), hrel m]
    exact (div_le_div_of_nonneg_right hdiv (hW (x m)).le).trans_eq
      (by rw [refWeightMag_def]; ring)

/-- **Condition-number reduction under absolute weight approximation**
(`rem:absolute-condition-number-reduction`, `ls-positive-weights.tex:688-715`). -/
theorem quadCondNum_le_of_abs_weight_err {N M : ℕ} (φ : Fin N → D → ℂ)
    (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ) (τsq : D → ℝ) {W : D → ℝ} (hW : ∀ y, 0 < W y)
    (x : Fin M → D) (w : Fin M → ℂ) {σ : ℝ}
    (habs : ∀ m : Fin M, ‖(M : ℂ) * w m - refWeight φ Lfn τsq (x m)‖ ≤ σ) :
    quadCondNum W x w ≤ (M : ℝ)⁻¹ * ∑ m : Fin M, refWeightMag φ Lfn τsq W (x m) +
      (σ / (M : ℝ)) * ∑ m : Fin M, (W (x m))⁻¹ := by
  by_cases hM : M = 0
  · subst hM; simp [quadCondNum_fin_zero hW x w]
  · have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM)
    refine (quadCondNum_le_sum_div hW x w).trans ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    have hdiv : ‖w m‖ ≤ (M : ℝ)⁻¹ * ‖refWeight φ Lfn τsq (x m)‖ + σ / (M : ℝ) := by
      rw [← div_eq_inv_mul, ← add_div, le_div_iff₀' hM_pos]
      linarith [nat_mul_norm_le (M := M) (w := w m) (r := refWeight φ Lfn τsq (x m)), habs m]
    exact (div_le_div_of_nonneg_right hdiv (hW (x m)).le).trans_eq
      (by rw [refWeightMag_def, add_div, mul_div_assoc, div_eq_mul_inv (σ / (M : ℝ))])

end ConditionReduction

/-! ### 3. Empirical Reference-Weight Concentration -/

section RefWeightConcentration

private lemma eOrliczPsiNorm_comp_measurePreserving {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'} {f : Ω → Ω'}
    (hf : MeasurePreserving f μ ν) {α : ℝ} (g : Ω' → ℝ) (hg : Measurable g) :
    eOrliczPsiNorm α (fun ω ↦ g (f ω)) μ = eOrliczPsiNorm α g ν := by
  simp only [eOrliczPsiNorm_def]; refine iInf_congr fun c ↦ iInf_congr fun _ ↦ ?_
  have hm : Measurable (fun x : Ω' ↦ ENNReal.ofReal (psiOrlicz α (|g x| / (c : ℝ)))) := by
    simp_rw [psiOrlicz_def]
    exact ((((continuous_abs.measurable.comp hg).div_const (c : ℝ)).pow_const α).exp.sub
      measurable_const).ennreal_ofReal
  rw [hf.lintegral_comp hm]

private lemma ae_zero_emp_of_psiOrliczNorm_eq_zero {D : Type*} [MeasurableSpace D]
    {μ : Measure D} {N M : ℕ} {φ : Fin N → D → ℂ} (hφ : IsL2Orthonormal μ φ)
    (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ) {τsq W : D → ℝ} (hτ : IsSamplingDensity μ φ τsq)
    (hWm : Measurable W)
    (hmem : MemOrliczPsi 1 (refWeightMag φ Lfn τsq W) (samplingMeasure μ τsq))
    (hK0 : psiOrliczNorm 1 (refWeightMag φ Lfn τsq W) (samplingMeasure μ τsq) = 0) :
    (∫ x, ‖rieszRep φ Lfn x‖ / W x ∂μ = 0) ∧
      ∀ᵐ ω ∂(Measure.pi fun _ : Fin M ↦ samplingMeasure μ τsq),
        (M : ℝ)⁻¹ * ∑ m : Fin M, refWeightMag φ Lfn τsq W (ω m) = 0 := by
  let ρ := samplingMeasure μ τsq; have := isProbabilityMeasure_samplingMeasure hτ
  let K := refWeightMag φ Lfn τsq W
  have hKa : AEStronglyMeasurable K ρ :=
    (measurable_refWeightMag hφ Lfn hτ.measurable hWm).aestronglyMeasurable
  have he0 : eOrliczPsiNorm 1 K ρ = 0 :=
    ((ENNReal.toReal_eq_zero_iff _).mp hK0).resolve_right ((memOrliczPsi_iff).mp hmem)
  have hK_ae : K =ᵐ[ρ] 0 := (eOrliczPsiNorm_eq_zero_iff zero_lt_one hKa).mp he0
  refine ⟨by rw [← integral_refWeightMag hφ Lfn hτ]; simpa using integral_congr_ae hK_ae, ?_⟩
  filter_upwards [ae_all_iff.mpr fun m ↦
    (measurePreserving_eval (fun _ : Fin M ↦ ρ) m).quasiMeasurePreserving.ae hK_ae] with ω h0
  simp [K, h0]

/-- **Empirical reference-weight concentration**
(`lemma:reference-weight-empirical-concentration`, `ls-positive-weights.tex:719-822`). -/
theorem ref_weight_empirical_concentration : ∃ (c C : ℝ), 0 < c ∧ 0 < C ∧
    ∀ {D : Type*} [MeasurableSpace D] {μ : Measure D} {N M : ℕ}, 0 < M →
      ∀ {φ : Fin N → D → ℂ}, IsL2Orthonormal μ φ → ∀ (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ)
      {τsq W : D → ℝ}, IsSamplingDensity μ φ τsq → Measurable W →
      HasRefWeightConcentration μ φ Lfn τsq W →
      let ρ := samplingMeasure μ τsq; let ρM := Measure.pi fun _ : Fin M ↦ ρ
      let K := refWeightMag φ Lfn τsq W; let μK := ∫ x, ‖rieszRep φ Lfn x‖ / W x ∂μ
      let Knorm := psiOrliczNorm 1 K ρ
      (∀ t : ℝ, 0 < t → ρM.real { ω : Fin M → D | t < |(M : ℝ)⁻¹ * ∑ m, K (ω m) - μK| } ≤
        2 * Real.exp (-c * (M : ℝ) * min (t ^ 2 / Knorm ^ 2) (t / Knorm))) ∧
      (∀ η : ℝ, 0 < η → η < 1 →
        1 - η ≤ ρM.real { ω : Fin M → D | (M : ℝ)⁻¹ * ∑ m, K (ω m) ≤ μK + C * Knorm *
          (Real.sqrt (Real.log (2 / η) / (M : ℝ)) + Real.log (2 / η) / (M : ℝ)) }) := by
  obtain ⟨B₀, hB₀_pos, hbern⟩ := exists_bernstein_tail_of_memOrliczPsi_one
  let c : ℝ := min (1 / (9 * B₀)) 1; let C : ℝ := c⁻¹
  have hc_pos : 0 < c := lt_min (by positivity) one_pos
  have hC_pos : 0 < C := inv_pos.mpr hc_pos
  have hC_ge1 : 1 ≤ C := (one_le_inv₀ hc_pos).mpr (min_le_right _ _)
  refine ⟨c, C, hc_pos, hC_pos, fun {D} _ {μ} {N M} hM {φ} hφ Lfn {τsq W} hτ hWm hconc ↦ ?_⟩
  dsimp only
  let ρ := samplingMeasure μ τsq; have := isProbabilityMeasure_samplingMeasure hτ
  let ρM := Measure.pi fun _ : Fin M ↦ ρ; let K := refWeightMag φ Lfn τsq W
  let μK := ∫ x, ‖rieszRep φ Lfn x‖ / W x ∂μ; let Knorm := psiOrliczNorm 1 K ρ
  have hK_mem : MemOrliczPsi 1 K ρ := (hasRefWeightConcentration_def μ φ Lfn τsq W).mp hconc
  have hKm := measurable_refWeightMag hφ Lfn hτ.measurable hWm
  have hKa : AEStronglyMeasurable K ρ := hKm.aestronglyMeasurable
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have htail : ∀ t : ℝ, 0 < t → ρM.real { ω : Fin M → D |
      t < |(M : ℝ)⁻¹ * ∑ m : Fin M, K (ω m) - μK| } ≤
        2 * Real.exp (-c * (M : ℝ) * min (t ^ 2 / Knorm ^ 2) (t / Knorm)) := by
    intro t ht
    rcases eq_or_lt_of_le (psiOrliczNorm_nonneg 1 K ρ) with hK0 | hKpos
    · obtain ⟨hμK0, hω_ae⟩ :=
        ae_zero_emp_of_psiOrliczNorm_eq_zero (M := M) hφ Lfn hτ hWm hK_mem hK0.symm
      have hnull : ρM { ω : Fin M → D | t < |(M : ℝ)⁻¹ * ∑ m, K (ω m) - μK| } = 0 := by
        refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hω_ae); intro h0
        change t < |(M : ℝ)⁻¹ * ∑ m : Fin M, K (ω m) - μK| at hω; dsimp only [K, μK] at hω
        rw [h0, hμK0, sub_zero, abs_zero] at hω; linarith
      rw [measureReal_def, hnull, ENNReal.toReal_zero]; positivity
    · have hμK_eq : μK = ∫ x, K x ∂ρ := (integral_refWeightMag hφ Lfn hτ).symm
      have hμK_abs : |μK| ≤ Knorm := hμK_eq ▸
        (norm_integral_le_integral_norm K).trans (integral_abs_le_psiOrliczNorm_one hKa hK_mem)
      let Y₀ : D → ℝ := fun x ↦ K x - μK; have hY₀m : Measurable Y₀ := hKm.sub measurable_const
      have hcmem : MemOrliczPsi 1 (fun _ : D ↦ -μK) ρ := by
        rw [memOrliczPsi_iff, eOrliczPsiNorm_const zero_lt_one]; exact ENNReal.ofReal_ne_top
      have hY₀mem : MemOrliczPsi 1 Y₀ ρ := memOrliczPsi_iff.mpr (ne_top_of_le_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr ⟨hK_mem, hcmem⟩))
        (eOrliczPsiNorm_add_le zero_lt_one le_rfl hKa measurable_const.aestronglyMeasurable))
      have hY₀_norm : psiOrliczNorm 1 Y₀ ρ ≤ 3 * Knorm := by
        have hadd := psiOrliczNorm_add_le zero_lt_one le_rfl hKa
          measurable_const.aestronglyMeasurable hK_mem hcmem
        have hc_norm : psiOrliczNorm 1 (fun _ : D ↦ -μK) ρ = |μK| / Real.log 2 := by
          simpa using psiOrliczNorm_const zero_lt_one (-μK) ρ
        have hc_le : |μK| / Real.log 2 ≤ 2 * Knorm := by
          rw [div_le_iff₀ (Real.log_pos one_lt_two)]
          nlinarith [psiOrliczNorm_nonneg 1 K ρ, Real.one_sub_inv_le_log_of_pos zero_lt_two]
        rw [show Y₀ = K + fun _ : D ↦ -μK from rfl]
        linarith [hadd, hc_norm, hc_le, show (2 : ℝ) ^ (1 / (1 : ℝ) - 1) = 1 from by norm_num]
      let Y : Fin M → (Fin M → D) → ℝ := fun m ω ↦ Y₀ (ω m)
      have hY_ind : iIndepFun Y ρM :=
        (iIndepFun_pi (X := fun _ : Fin M ↦ (id : D → D)) (fun _ ↦ aemeasurable_id)).comp
          (fun _ ↦ Y₀) (fun _ ↦ hY₀m)
      have hY_e : ∀ m : Fin M, eOrliczPsiNorm 1 (Y m) ρM = eOrliczPsiNorm 1 Y₀ ρ := fun m ↦
        eOrliczPsiNorm_comp_measurePreserving
          (measurePreserving_eval (fun _ : Fin M ↦ ρ) m) Y₀ hY₀m
      have hY_mean : ∀ m : Fin M, ρM[Y m] = 0 := fun m ↦ by
        have hmp := measurePreserving_eval (fun _ : Fin M ↦ ρ) m; dsimp only [Y]
        rw [← integral_map_of_stronglyMeasurable hmp.measurable hY₀m.stronglyMeasurable,
          hmp.map_eq, show ∫ x, Y₀ x ∂ρ = ∫ x, (K x - μK) ∂ρ from rfl,
          integral_sub (hK_mem.integrable zero_lt_one hKa) (integrable_const μK),
          integral_const, probReal_univ, one_smul, ← hμK_eq, sub_self]
      have hb := hbern hM (mul_pos (by norm_num : (0 : ℝ) < 3) hKpos) hY_ind
        (fun m ↦ (hY₀m.comp (measurable_pi_apply m)).aestronglyMeasurable)
        (fun m ↦ memOrliczPsi_iff.mpr (hY_e m ▸ hY₀mem)) hY_mean
        (fun m ↦ by rw [psiOrliczNorm_def, hY_e m, ← psiOrliczNorm_def]; exact hY₀_norm)
        ((M : ℝ) * t) (mul_pos hM_pos ht).le
      have hsub : { ω : Fin M → D | t < |(M : ℝ)⁻¹ * ∑ m : Fin M, K (ω m) - μK| } ⊆
          { ω : Fin M → D | (M : ℝ) * t ≤ |∑ m : Fin M, Y m ω| } := fun ω hω ↦ by
        change t < |(M : ℝ)⁻¹ * ∑ m : Fin M, K (ω m) - μK| at hω
        have hsum : ∑ m : Fin M, Y m ω = (∑ m : Fin M, K (ω m)) - (M : ℝ) * μK := by
          simp [Y, Y₀, Finset.sum_sub_distrib]
        have hdiv : (M : ℝ)⁻¹ * ∑ m : Fin M, K (ω m) - μK = (M : ℝ)⁻¹ * ∑ m : Fin M, Y m ω := by
          rw [hsum, mul_sub, ← mul_assoc, inv_mul_cancel₀ hM_pos.ne', one_mul]
        rw [hdiv, abs_mul, abs_of_pos (inv_pos.mpr hM_pos)] at hω
        change (M : ℝ) * t ≤ |∑ m : Fin M, Y m ω|; rw [mul_comm]
        exact ((lt_inv_mul_iff₀' hM_pos).mp hω).le
      refine (measureReal_mono hsub).trans (hb.trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr ?_) zero_le_two))
      have harg2 : ((M : ℝ) / 9) * (t / Knorm) ≤ ((M : ℝ) * t) / (3 * Knorm) := by
        rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
        ring_nf; linarith [mul_pos (mul_pos hM_pos ht) hKpos]
      have hmin : c * (M : ℝ) * min (t ^ 2 / Knorm ^ 2) (t / Knorm) ≤
          (1 / B₀) * min (((M : ℝ) * t) ^ 2 / ((M : ℝ) * (3 * Knorm) ^ 2))
            (((M : ℝ) * t) / (3 * Knorm)) :=
        ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left _ _) hM_pos.le)
          (le_min (by positivity) (by positivity))).trans_eq (by ring)).trans
          (mul_le_mul_of_nonneg_left (le_min ((mul_le_mul_of_nonneg_left (min_le_left _ _)
            (by positivity)).trans_eq (by field_simp [hM_pos.ne']; ring))
            ((mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans harg2))
            (by positivity))
      linarith
  refine ⟨htail, fun η hη0 hη1 ↦ ?_⟩
  let L := Real.log (2 / η)
  have hL_pos : 0 < L := Real.log_pos ((one_lt_div hη0).mpr (by linarith))
  let t : ℝ := C * Knorm * (Real.sqrt (L / (M : ℝ)) + L / (M : ℝ))
  have h_emp_meas : Measurable (fun ω : Fin M → D ↦ (M : ℝ)⁻¹ * ∑ m : Fin M, K (ω m)) :=
    measurable_const.mul (Finset.measurable_sum _ fun m _ ↦ hKm.comp (measurable_pi_apply m))
  have hE_meas : MeasurableSet { ω : Fin M → D | |(M : ℝ)⁻¹ * ∑ m, K (ω m) - μK| ≤ t } :=
    (continuous_abs.measurable.comp (h_emp_meas.sub measurable_const)) measurableSet_Iic
  have hU_meas : MeasurableSet { ω : Fin M → D | (M : ℝ)⁻¹ * ∑ m, K (ω m) ≤ μK + t } :=
    h_emp_meas measurableSet_Iic
  have hsubU : { ω : Fin M → D | |(M : ℝ)⁻¹ * ∑ m, K (ω m) - μK| ≤ t } ⊆
      { ω : Fin M → D | (M : ℝ)⁻¹ * ∑ m, K (ω m) ≤ μK + t } := fun ω hω ↦ by
    change |(M : ℝ)⁻¹ * ∑ m : Fin M, K (ω m) - μK| ≤ t at hω
    change (M : ℝ)⁻¹ * ∑ m : Fin M, K (ω m) ≤ μK + t; linarith [(abs_le.mp hω).2]
  rcases eq_or_lt_of_le (psiOrliczNorm_nonneg 1 K ρ) with hK0 | hKpos
  · have ht0 : t = 0 := by dsimp only [t]; rw [show Knorm = 0 from hK0.symm, mul_zero, zero_mul]
    obtain ⟨hμK0, hω_ae⟩ :=
      ae_zero_emp_of_psiOrliczNorm_eq_zero (M := M) hφ Lfn hτ hWm hK_mem hK0.symm
    have hfull : ρM { ω : Fin M → D | (M : ℝ)⁻¹ * ∑ m : Fin M, K (ω m) ≤ μK + t }ᶜ = 0 := by
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hω_ae); intro h0; apply hω
      change (M : ℝ)⁻¹ * ∑ m : Fin M, K (ω m) ≤ μK + t
      dsimp only [K, μK]; rw [h0, hμK0, ht0, add_zero]
    have h1 : ρM.real { ω : Fin M → D | (M : ℝ)⁻¹ * ∑ m : Fin M, K (ω m) ≤ μK + t } = 1 := by
      rw [← compl_compl { ω : Fin M → D | (M : ℝ)⁻¹ * ∑ m : Fin M, K (ω m) ≤ μK + t },
        measureReal_compl hU_meas.compl, probReal_univ, measureReal_def, hfull]; simp
    linarith
  · have ht_pos : 0 < t := mul_pos (mul_pos hC_pos hKpos) (by positivity)
    have ht_div : t / Knorm = C * (Real.sqrt (L / (M : ℝ)) + L / (M : ℝ)) := by
      have hKne : Knorm ≠ 0 := hKpos.ne'; dsimp only [t]; field_simp [hKne]
    have h1 : L ≤ c * (M : ℝ) * (t ^ 2 / Knorm ^ 2) := by
      have hsq : C ^ 2 * (L / (M : ℝ)) ≤ t ^ 2 / Knorm ^ 2 := by
        rw [← Real.sq_sqrt (div_nonneg hL_pos.le hM_pos.le), ← mul_pow, ← div_pow]
        exact (sq_le_sq₀ (by positivity) (by positivity)).mpr
          (ht_div ▸ mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hC_pos.le)
      calc L ≤ C * L := le_mul_of_one_le_left hL_pos.le hC_ge1
        _ = c * (M : ℝ) * (C ^ 2 * (L / (M : ℝ))) := by
              dsimp only [C]; field_simp [hc_pos.ne', hM_pos.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left hsq (by positivity)
    have h2 : L ≤ c * (M : ℝ) * (t / Knorm) := by
      have hlin : C * (L / (M : ℝ)) ≤ t / Knorm := ht_div ▸ mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (Real.sqrt_nonneg (L / (M : ℝ)))) hC_pos.le
      calc L = c * (M : ℝ) * (C * (L / (M : ℝ))) := by
              dsimp only [C]; field_simp [hc_pos.ne', hM_pos.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left hlin (by positivity)
    have hmin_ge : L ≤ c * (M : ℝ) * min (t ^ 2 / Knorm ^ 2) (t / Knorm) := by
      rw [mul_min_of_nonneg _ _ (by positivity)]; exact le_min h1 h2
    have hexp_le : 2 * Real.exp (-c * (M : ℝ) * min (t ^ 2 / Knorm ^ 2) (t / Knorm)) ≤ η := by
      have hexp := Real.exp_le_exp.mpr (by linarith : -c * (M : ℝ) * min _ _ ≤ -L)
      rw [Real.exp_neg, Real.exp_log (by positivity), inv_div] at hexp; linarith
    have hcomp_le : ρM.real { ω : Fin M → D | |(M : ℝ)⁻¹ * ∑ m, K (ω m) - μK| ≤ t }ᶜ ≤ η := by
      rw [show { ω : Fin M → D | |(M : ℝ)⁻¹ * ∑ m, K (ω m) - μK| ≤ t }ᶜ =
        { ω : Fin M → D | t < |(M : ℝ)⁻¹ * ∑ m, K (ω m) - μK| } by ext; simp [not_le] ]
      exact (htail t ht_pos).trans hexp_le
    rw [measureReal_compl hE_meas, probReal_univ] at hcomp_le
    exact (by linarith : 1 - η ≤ ρM.real _).trans (measureReal_mono hsubU)

end RefWeightConcentration

/-! ### 4. Stable Intermediate Rule and Approximation (`thm:stable-intermediate-rule`) -/

section StableIntermediate

private lemma sqrt_log_add_div_le {M : ℕ} (hM : 0 < M) {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ < 1) :
    Real.sqrt (Real.log (6 / ξ) / (M : ℝ)) + Real.log (6 / ξ) / (M : ℝ) ≤
      2 * (Real.log (6 / ξ) / Real.sqrt (M : ℝ)) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hsM_pos : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM_pos
  have hsM_le : Real.sqrt M ≤ M :=
    Real.sqrt_le_iff.mpr ⟨hM_pos.le, by have : (1 : ℝ) ≤ M := Nat.one_le_cast.mpr hM; nlinarith⟩
  have hexp1 : Real.exp 1 ≤ 4 := by
    have h1 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(1 / 2 : ℝ)))
      (Real.exp_pos (1 / 2 : ℝ)).le
    rw [Real.exp_neg, mul_inv_cancel₀ (Real.exp_pos (1 / 2 : ℝ)).ne'] at h1
    rw [show (1 : ℝ) = 1 / 2 + 1 / 2 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hlog_ge1 : 1 ≤ Real.log (6 / ξ) := by
    have h6_lt : (6 : ℝ) < 6 / ξ := (lt_div_iff₀ hξ0).mpr (by nlinarith)
    rw [← Real.exp_le_exp, Real.exp_log (div_pos (by norm_num) hξ0)]; linarith
  have hsL_le : Real.sqrt (Real.log (6 / ξ)) ≤ Real.log (6 / ξ) :=
    Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have h1 : Real.sqrt (Real.log (6 / ξ) / M) ≤ Real.log (6 / ξ) / Real.sqrt M := by
    rw [Real.sqrt_div (by linarith)]; exact div_le_div_of_nonneg_right hsL_le hsM_pos.le
  linarith [div_le_div_of_nonneg_left (by linarith : 0 ≤ Real.log (6 / ξ)) hsM_pos hsM_le]

/-- **Stable intermediate least-squares rule** (`thm:stable-intermediate-rule`,
`preliminaries.tex:714-749`, `ls-positive-weights.tex:826-966`). -/
theorem stable_intermediate_rule : ∃ C : ℝ, 0 < C ∧
    ∀ {D : Type*} [MeasurableSpace D] {μ : Measure D} {N : ℕ}, 0 < N →
      ∀ {φ : Fin N → D → ℂ}, IsL2Orthonormal μ φ → ∀ (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ)
      {τsq W : D → ℝ}, IsSamplingDensity μ φ τsq → Measurable W → (∀ x, 0 < W x) →
      IsRelAdmissible μ φ Lfn τsq → HasRefWeightConcentration μ φ Lfn τsq W →
      ∀ {σ ξ : ℝ}, 0 < σ → 0 < ξ → ξ < 1 → ∃ J : ℝ, 1 ≤ J ∧ ∃ M : ℕ, 0 < M ∧
        (6 * (samplingParamQ μ φ τsq).toReal * J / σ ^ 2) * Real.log (6 * (N : ℝ) / ξ) ≤ M ∧
        (M : ℝ) ≤ (7 * (samplingParamQ μ φ τsq).toReal * J / σ ^ 2) *
          Real.log (6 * (N : ℝ) / ξ) ∧
        1 - ξ < (Measure.pi fun _ : Fin M ↦ samplingMeasure μ τsq).real
          { ω : Fin M → D | IsUnit (empGramian φ τsq ω) ∧
            IsExactOnV φ Lfn ω (lsWeights φ Lfn τsq ω) ∧
            quadCondNum W ω (lsWeights φ Lfn τsq ω) ≤
              (1 + σ) * (∫ x, ‖rieszRep φ Lfn x‖ / W x ∂μ +
                C * psiOrliczNorm 1 (refWeightMag φ Lfn τsq W) (samplingMeasure μ τsq) *
                  (Real.log (6 / ξ) / Real.sqrt (M : ℝ))) } := by
  obtain ⟨_, C₀, _, hC₀_pos, hbern_conc⟩ := ref_weight_empirical_concentration
  refine ⟨2 * C₀, mul_pos two_pos hC₀_pos,
    fun {D} _ {μ} {N} hN {φ} hφ Lfn {τsq W} hτ hWm hW hadm hconc {σ ξ} hσ hξ0 hξ1 ↦ ?_⟩
  obtain ⟨hQ, htend⟩ := (isRelAdmissible_def μ φ Lfn τsq).mp hadm
  let Q := (samplingParamQ μ φ τsq).toReal
  have hQ_pos : 0 < Q := by
    have hle := samplingParamQ_ge_dim hφ hτ; rw [← ENNReal.ofReal_natCast] at hle
    exact lt_of_lt_of_le (Nat.cast_pos.mpr hN) ((ENNReal.ofReal_le_iff_le_toReal hQ).mp hle)
  have hlog6_pos : 0 < Real.log (6 * (N : ℝ) / ξ) := Real.log_pos (by
    have : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN; rw [one_lt_div hξ0]; linarith)
  have hlog_beta_pos : 0 < Real.log (1 / (1 - ξ / 3)) := Real.log_pos (by
    rw [one_lt_div (by linarith : 0 < 1 - ξ / 3)]; linarith)
  let J_min := max 1 (max (σ ^ 2 / c₀_const ^ 2) (σ ^ 2 / (Q * Real.log (6 * (N : ℝ) / ξ))))
  let thresh :=
    min (1 / 2) (Real.log (1 / (1 - ξ / 3)) / ((14 * Q / σ ^ 2) * Real.log (6 * (N : ℝ) / ξ)))
  have hthresh_pos : 0 < thresh := lt_min (by norm_num)
    (div_pos hlog_beta_pos (mul_pos (div_pos (by positivity) (sq_pos_of_pos hσ)) hlog6_pos))
  obtain ⟨J, hJ_ge, hJr_lt⟩ :=
    ((eventually_ge_atTop J_min).and (htend.eventually (Iio_mem_nhds hthresh_pos))).exists
  have hJ1 : 1 ≤ J := le_trans (le_max_left _ _) hJ_ge; have hJ_pos : 0 < J := by linarith
  have hr_le : (samplingMeasure μ τsq).real (relGoodSet μ φ Lfn J)ᶜ ≤ 1 / 2 := by
    rw [← relTailProb_def]
    exact (le_mul_of_one_le_left (relTailProb_nonneg μ φ Lfn τsq J) hJ1).trans
      (lt_of_lt_of_le hJr_lt (min_le_left _ _)).le
  have h6N_eq : 2 * (N : ℝ) / (ξ / 3) = 6 * (N : ℝ) / ξ := by ring
  have hB_ge : 1 ≤ (Q * J / σ ^ 2) * Real.log (2 * (N : ℝ) / (ξ / 3)) := by
    have hJ_B := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hJ_ge
    rw [h6N_eq, show (Q * J / σ ^ 2) * Real.log (6 * (N : ℝ) / ξ) =
      (Q * J * Real.log (6 * (N : ℝ) / ξ)) / σ ^ 2 by ring]
    exact (one_le_div (sq_pos_of_pos hσ)).mpr
      (((div_le_iff₀ (mul_pos hQ_pos hlog6_pos)).mp hJ_B).trans_eq (by ring))
  have hcompat : (14 * Q * J * (samplingMeasure μ τsq).real (relGoodSet μ φ Lfn J)ᶜ / σ ^ 2) *
      Real.log (2 * (N : ℝ) / (ξ / 3)) < Real.log (1 / (1 - ξ / 3)) := by
    rw [h6N_eq, ← relTailProb_def]
    have hden_pos : 0 < (14 * Q / σ ^ 2) * Real.log (6 * (N : ℝ) / ξ) := by positivity
    exact lt_of_eq_of_lt (by ring)
      ((lt_div_iff₀ hden_pos).mp (lt_of_lt_of_le hJr_lt (min_le_right _ _)))
  have hG_meas := measurableSet_relGoodSet hφ Lfn J
  obtain ⟨M, hM_pos, hM_lo, hM_hi, hRM_gt, hSM_imp⟩ :=
    admissible_M_window hN hφ hτ hQ hG_meas (by linarith) (by linarith) (by linarith)
      (by linarith) hσ hJ1 hr_le hB_ge hcompat
  have hσ_c0 : σ / Real.sqrt J ≤ c₀_const := by
    have hJ_c0 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hJ_ge
    have h2 : σ ^ 2 ≤ (Real.sqrt J * c₀_const) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hJ_pos.le]
      exact (div_le_iff₀ (sq_pos_of_pos c₀_const_pos)).mp hJ_c0
    exact (div_le_iff₀ (Real.sqrt_pos.mpr hJ_pos)).mpr
      (((sq_le_sq₀ hσ.le (mul_nonneg (Real.sqrt_nonneg _) c₀_const_pos.le)).mp h2).trans_eq
        (mul_comm _ _))
  have hSM_ge := hSM_imp hσ_c0; rw [h6N_eq] at hM_lo hM_hi
  let ρ := samplingMeasure μ τsq; have := isProbabilityMeasure_samplingMeasure hτ
  let ρM := Measure.pi fun _ : Fin M ↦ ρ; let K := refWeightMag φ Lfn τsq W
  let μK := ∫ x, ‖rieszRep φ Lfn x‖ / W x ∂μ; let Knorm := psiOrliczNorm 1 K ρ
  have hEM_ge := (hbern_conc hM_pos hφ Lfn hτ hWm hconc).2 (ξ / 3) (by linarith) (by linarith)
  rw [show 2 / (ξ / 3) = 6 / ξ by ring] at hEM_ge
  let RM : Set (Fin M → D) := { ω | ∀ m : Fin M, ω m ∈ relGoodSet μ φ Lfn J }
  let SM : Set (Fin M → D) :=
    { ω | IsUnit (empGramian φ τsq ω) ∧ ‖(empGramian φ τsq ω)⁻¹ - 1‖ ≤ σ / Real.sqrt J }
  let EM : Set (Fin M → D) := { ω | (M : ℝ)⁻¹ * ∑ m : Fin M, K (ω m) ≤
    μK + C₀ * Knorm * (Real.sqrt (Real.log (6 / ξ) / (M : ℝ)) + Real.log (6 / ξ) / (M : ℝ)) }
  have hRM_meas : MeasurableSet RM := (show RM = Set.pi Set.univ fun _ : Fin M ↦
    relGoodSet μ φ Lfn J by ext ω; simp [RM]) ▸ MeasurableSet.univ_pi fun _ ↦ hG_meas
  have hSM_meas := measurableSet_inv_gramian_good hφ hτ.measurable (σ / Real.sqrt J) (M := M)
  have hEM_meas : MeasurableSet EM := (measurable_const.mul (Finset.measurable_sum _ fun m _ ↦
    (measurable_refWeightMag hφ Lfn hτ.measurable hWm).comp (measurable_pi_apply m)))
    measurableSet_Iic
  have hinter_gt : 1 - ξ < ρM.real (RM ∩ SM ∩ EM) := by
    have h1 : ρM.real RMᶜ < ξ / 3 := by rw [measureReal_compl hRM_meas, probReal_univ]; linarith
    have h2 : ρM.real SMᶜ ≤ ξ / 3 := by rw [measureReal_compl hSM_meas, probReal_univ]; linarith
    have h3 : ρM.real EMᶜ ≤ ξ / 3 := by rw [measureReal_compl hEM_meas, probReal_univ]; linarith
    have hc : ρM.real (RM ∩ SM ∩ EM)ᶜ < ξ := by
      rw [Set.compl_inter, Set.compl_inter]
      exact (measureReal_union_le _ _).trans_lt ((add_lt_add_of_lt_of_le
        ((measureReal_union_le _ _).trans_lt (add_lt_add_of_lt_of_le h1 h2)) h3).trans_eq
        (by ring))
    rw [measureReal_compl ((hRM_meas.inter hSM_meas).inter hEM_meas), probReal_univ] at hc
    linarith
  have hsub : RM ∩ SM ∩ EM ⊆ { ω : Fin M → D | IsUnit (empGramian φ τsq ω) ∧
      IsExactOnV φ Lfn ω (lsWeights φ Lfn τsq ω) ∧ quadCondNum W ω (lsWeights φ Lfn τsq ω) ≤
        (1 + σ) * (μK + (2 * C₀) * Knorm * (Real.log (6 / ξ) / Real.sqrt (M : ℝ))) } := by
    rintro ω ⟨⟨hωR, hωS⟩, hωE⟩; refine ⟨hωS.1, isExactOnV_lsWeights Lfn hωS.1, ?_⟩
    have hrel : ∀ m : Fin M,
        ‖(M : ℂ) * lsWeights φ Lfn τsq ω m - refWeight φ Lfn τsq (ω m)‖ ≤
          σ * ‖refWeight φ Lfn τsq (ω m)‖ := fun m ↦
      (deterministic_good_node_bounds hφ Lfn hωS.1 hJ1 hσ hωS.2 m
        (hτ.nonneg (ω m))).2 ((mem_relGoodSet_iff μ φ Lfn J (ω m)).mp (hωR m))
    have hκ := quadCondNum_le_of_rel_weight_err φ Lfn τsq hW ω (lsWeights φ Lfn τsq ω) hrel
    rw [div_eq_mul_inv] at hκ
    have hlog_bd := mul_le_mul_of_nonneg_left (sqrt_log_add_div_le hM_pos hξ0 hξ1)
      (mul_nonneg hC₀_pos.le (psiOrliczNorm_nonneg 1 K ρ))
    change (M : ℝ)⁻¹ * ∑ m : Fin M, K (ω m) ≤ _ at hωE
    calc quadCondNum W ω (lsWeights φ Lfn τsq ω)
          ≤ (1 + σ) * ((M : ℝ)⁻¹ * ∑ m : Fin M, K (ω m)) := by simpa [K, mul_assoc] using hκ
      _ ≤ (1 + σ) * (μK + (2 * C₀) * Knorm * (Real.log (6 / ξ) / Real.sqrt (M : ℝ))) :=
            mul_le_mul_of_nonneg_left (by dsimp only [Knorm] at hωE ⊢; linarith) (by linarith)
  exact ⟨J, hJ1, M, hM_pos, hM_lo, hM_hi, lt_of_lt_of_le hinter_gt (measureReal_mono hsub)⟩

/-- **Weighted Lebesgue approximation consequence** (`cor:stable-intermediate-approximation`,
`ls-positive-weights.tex:968-1009`). -/
theorem stable_intermediate_approximation : ∃ C : ℝ, 0 < C ∧
    ∀ {D : Type*} [MeasurableSpace D] {μ : Measure D} {N : ℕ}, 0 < N →
      ∀ {φ : Fin N → D → ℂ}, IsL2Orthonormal μ φ → ∀ (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ)
      {τsq W : D → ℝ}, IsSamplingDensity μ φ τsq → Measurable W → ∀ (hW : ∀ x, 0 < W x),
      IsRelAdmissible μ φ Lfn τsq → HasRefWeightConcentration μ φ Lfn τsq W →
      ∀ (hV : trialSubmodule φ ≤ weightedSupSubmodule fun x ↦ (hW x).le)
      (LW : weightedSupSubmodule (fun x ↦ (hW x).le) →ₗ[ℂ] ℂ),
      (∀ v : trialSubmodule φ, LW ⟨v.1, hV v.2⟩ = Lfn v) → ∀ (opNormLW : ℝ), 0 ≤ opNormLW →
      (∀ u : weightedSupSubmodule (fun x ↦ (hW x).le),
        ‖LW u‖ ≤ opNormLW * weightedSupNorm W u.1) →
      ∀ {σ ξ : ℝ}, 0 < σ → 0 < ξ → ξ < 1 → ∃ J : ℝ, 1 ≤ J ∧ ∃ M : ℕ, 0 < M ∧
        (6 * (samplingParamQ μ φ τsq).toReal * J / σ ^ 2) * Real.log (6 * (N : ℝ) / ξ) ≤ M ∧
        (M : ℝ) ≤ (7 * (samplingParamQ μ φ τsq).toReal * J / σ ^ 2) *
          Real.log (6 * (N : ℝ) / ξ) ∧
        1 - ξ < (Measure.pi fun _ : Fin M ↦ samplingMeasure μ τsq).real
          { ω : Fin M → D | IsUnit (empGramian φ τsq ω) ∧
            IsExactOnV φ Lfn ω (lsWeights φ Lfn τsq ω) ∧
            ∀ u : weightedSupSubmodule (fun y ↦ (hW y).le),
              ‖quadEval ω (lsWeights φ Lfn τsq ω) u.1 - LW u‖ ≤
                ((1 + σ) * (∫ x, ‖rieszRep φ Lfn x‖ / W x ∂μ +
                    C * psiOrliczNorm 1 (refWeightMag φ Lfn τsq W) (samplingMeasure μ τsq) *
                      (Real.log (6 / ξ) / Real.sqrt (M : ℝ))) + opNormLW) *
                  bestWeightedApproxErr (trialSubmodule φ) W u.1 } := by
  obtain ⟨C, hC_pos, hrule⟩ := stable_intermediate_rule
  refine ⟨C, hC_pos, fun {D} _ {μ} {N} hN {φ} hφ Lfn {τsq W} hτ hWm hW hadm hconc
      hV LW hLW_ext opNormLW hop_nonneg hLW_bdd {σ ξ} hσ hξ0 hξ1 ↦ ?_⟩
  have : IsProbabilityMeasure (samplingMeasure μ τsq) := isProbabilityMeasure_samplingMeasure hτ
  obtain ⟨J, hJ1, M, hM_pos, hM_lo, hM_hi, hprob⟩ :=
    hrule hN hφ Lfn hτ hWm hW hadm hconc hσ hξ0 hξ1
  refine ⟨J, hJ1, M, hM_pos, hM_lo, hM_hi, lt_of_lt_of_le hprob (measureReal_mono ?_)⟩
  rintro ω ⟨hG, hex, hκ⟩; refine ⟨hG, hex, fun u ↦ ?_⟩
  have hleb := lebesgue_ineq Lfn hW hV LW hLW_ext opNormLW hop_nonneg hLW_bdd hex u
  have herr_nn : 0 ≤ bestWeightedApproxErr (trialSubmodule φ) W u.1 := by
    rw [bestWeightedApproxErr_def]
    exact le_csInf ⟨_, 0, (trialSubmodule φ).zero_mem, rfl⟩
      (by rintro _ ⟨v, _, rfl⟩; exact weightedSupNorm_nonneg (fun y ↦ (hW y).le) _)
  exact hleb.trans (mul_le_mul_of_nonneg_right (by linarith) herr_nn)

end StableIntermediate

/-! ### 5. Constructive Generalized Tchakaloff Theorems -/

section ConstructiveTchakaloff

variable {D : Type*} [MeasurableSpace D]

private lemma nonempty_of_measureReal_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S : Set Ω} (hS : 0 < P.real S) : S.Nonempty := by
  by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h; simp [h] at hS

private lemma pruned_quad_avoid_null {μ : Measure D} {N : ℕ} (hN : 0 < N)
    {φ : Fin N → D → ℂ} (hφ : IsL2Orthonormal μ φ) (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ)
    {τsq : D → ℝ} (hτ : IsSamplingDensity μ φ τsq) (hnp : IsNonnegPair μ φ Lfn)
    (hadm : IsRelAdmissible μ φ Lfn τsq) {E : Set D} (hE : samplingMeasure μ τsq E = 0) :
    ∃ (Mtilde : ℕ) (x : Fin Mtilde → D) (w : Fin Mtilde → ℝ), Mtilde ≤ N ∧ (∀ n, 0 < w n) ∧
      IsExactOnV φ Lfn x (fun n ↦ (w n : ℂ)) ∧ ∀ n, x n ∉ E := by
  let ρ := samplingMeasure μ τsq; have := isProbabilityMeasure_samplingMeasure hτ
  obtain ⟨_, _, M, _, _, _, hprob⟩ := positive_intermediate_rule (σ := 1 / 2) (ξ := 1 / 2)
    hN hφ Lfn hτ hnp hadm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let Epos : Set (Fin M → D) := { ω | IsUnit (empGramian φ τsq ω) ∧ IsExactOnV φ Lfn ω
    (lsWeights φ Lfn τsq ω) ∧ ∀ m : Fin M, (lsWeights φ Lfn τsq ω m).im = 0 ∧
      0 ≤ (lsWeights φ Lfn τsq ω m).re ∧
      (0 < (rieszRep φ Lfn (ω m)).re → 0 < (lsWeights φ Lfn τsq ω m).re) }
  let Eavoid : Set (Fin M → D) := { ω | ∀ m : Fin M, ω m ∉ E }
  have hEavoid_ae : ∀ᵐ ω ∂Measure.pi (fun _ : Fin M ↦ ρ), ω ∈ Eavoid := ae_all_iff.mpr fun m ↦
    (measurePreserving_eval (fun _ : Fin M ↦ ρ) m).quasiMeasurePreserving.ae
      (by rw [ae_iff, show { x : D | ¬ x ∉ E } = E from by ext; simp]; exact hE)
  have hinter_eq := measureReal_inter_ae_eq Epos Eavoid hEavoid_ae
  obtain ⟨ω, ⟨_, hex, hweights⟩, hω_avoid⟩ :=
    nonempty_of_measureReal_pos (by linarith : 0 < (Measure.pi _).real (Epos ∩ Eavoid))
  let w₀ : Fin M → ℝ := fun m ↦ (lsWeights φ Lfn τsq ω m).re
  have hw₀_eq : lsWeights φ Lfn τsq ω = fun m ↦ (w₀ m : ℂ) :=
    funext fun m ↦ Complex.ext rfl (by simp [(hweights m).1])
  rw [hw₀_eq] at hex; have hconj := ((isRealPreserving_def φ Lfn).mp hnp.isRealPreserving).1
  obtain ⟨Mtilde, idx, what, hle, _, hpos, hex'⟩ :=
    positive_caratheodory_pruning_trialSubmodule hconj Lfn ω w₀ (fun m ↦ (hweights m).2.1) hex
  exact ⟨Mtilde, fun n ↦ ω (idx n), what, hle, hpos, hex', fun n ↦ hω_avoid (idx n)⟩

/-- **Constructive Generalized Tchakaloff Theorem** (`thm:l2-tchakaloff`,
`preliminaries.tex:864-866`, `caratheodory.tex:85-98`), including `N = 0`. -/
theorem constructive_l2_tchakaloff {μ : Measure D} {N : ℕ} {φ : Fin N → D → ℂ}
    (hφ : IsL2Orthonormal μ φ) (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ)
    {τsq : D → ℝ} (hτ : IsSamplingDensity μ φ τsq)
    (hnp : IsNonnegPair μ φ Lfn) (hadm : IsRelAdmissible μ φ Lfn τsq) :
    ∃ (Mtilde : ℕ) (x : Fin Mtilde → D) (w : Fin Mtilde → ℝ),
      Mtilde ≤ N ∧ (∀ n, 0 < w n) ∧ IsExactOnV φ Lfn x (fun n ↦ (w n : ℂ)) := by
  by_cases hN : N = 0
  · subst hN; refine ⟨0, Fin.elim0, Fin.elim0, le_rfl, fun n ↦ n.elim0, ?_⟩
    rw [isExactOnV_def]; intro v; have hv0 : v = 0 := Subtype.ext (by
      have hm : v.1 ∈ Submodule.span ℂ (Set.range φ) := by rw [← trialSubmodule_def]; exact v.2
      rw [Submodule.mem_span_range_iff_exists_fun] at hm; obtain ⟨c, hc⟩ := hm; rw [← hc]; simp)
    subst hv0; simp [quadEval_def]
  · obtain ⟨Mtilde, x, w, hle, hpos, hex, _⟩ :=
      pruned_quad_avoid_null (Nat.pos_of_ne_zero hN) hφ Lfn hτ hnp hadm measure_empty
    exact ⟨Mtilde, x, w, hle, hpos, hex⟩

lemma trialSubmodule_le_conjClosure {D : Type*} {N P : ℕ} {φ : Fin N → D → ℂ}
    {φtilde : Fin P → D → ℂ} (hφt_mem : ∀ p, φtilde p ∈ conjClosureSubmodule (trialSubmodule φ)) :
    trialSubmodule φtilde ≤ conjClosureSubmodule (trialSubmodule φ) := by
  rw [trialSubmodule_def, Submodule.span_le]; rintro _ ⟨p, rfl⟩; exact hφt_mem p

/-- Restriction of a linear functional on `conjClosureSubmodule (trialSubmodule φ)` to
`trialSubmodule φtilde` when each `φtilde p` lies in the conjugate closure. -/
def restrictConjClosure {D : Type*} {N P : ℕ} {φ : Fin N → D → ℂ} {φtilde : Fin P → D → ℂ}
    (hφt_mem : ∀ p, φtilde p ∈ conjClosureSubmodule (trialSubmodule φ))
    (Ltilde : conjClosureSubmodule (trialSubmodule φ) →ₗ[ℂ] ℂ) : trialSubmodule φtilde →ₗ[ℂ] ℂ :=
  Ltilde.comp (Submodule.inclusion (trialSubmodule_le_conjClosure hφt_mem))

lemma restrictConjClosure_def {D : Type*} {N P : ℕ} {φ : Fin N → D → ℂ} {φtilde : Fin P → D → ℂ}
    (hφt_mem : ∀ p, φtilde p ∈ conjClosureSubmodule (trialSubmodule φ))
    (Ltilde : conjClosureSubmodule (trialSubmodule φ) →ₗ[ℂ] ℂ) :
    restrictConjClosure hφt_mem Ltilde =
      Ltilde.comp (Submodule.inclusion (trialSubmodule_le_conjClosure hφt_mem)) := by rfl

@[simp]
lemma restrictConjClosure_apply {D : Type*} {N P : ℕ} {φ : Fin N → D → ℂ} {φtilde : Fin P → D → ℂ}
    (hφt_mem : ∀ p, φtilde p ∈ conjClosureSubmodule (trialSubmodule φ))
    (Ltilde : conjClosureSubmodule (trialSubmodule φ) →ₗ[ℂ] ℂ) (v : trialSubmodule φtilde) :
    restrictConjClosure hφt_mem Ltilde v =
      Ltilde ⟨v.1, trialSubmodule_le_conjClosure hφt_mem v.2⟩ := by
  rw [restrictConjClosure_def]; rfl

/-- **Generalized Tchakaloff theorem for non-conjugate-closed subspaces** (pointwise-spanning
basis form, `thm:l2-tchakaloff-conjugate`, `preliminaries.tex:873-883`). -/
theorem l2_tchakaloff_conjugate_of_basis {μ : Measure D} {N P : ℕ}
    {φ : Fin N → D → ℂ} (hφ : IsL2Orthonormal μ φ) (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ)
    (Ltilde : conjClosureSubmodule (trialSubmodule φ) →ₗ[ℂ] ℂ)
    (hL_ext : ∀ v : trialSubmodule φ, Ltilde ⟨v.1, le_conjClosureSubmodule _ v.2⟩ = Lfn v)
    {φtilde : Fin P → D → ℂ} (hφtilde : IsL2Orthonormal μ φtilde)
    (hspan : trialSubmodule φtilde = conjClosureSubmodule (trialSubmodule φ))
    {τsq : D → ℝ} (hτtilde : IsSamplingDensity μ φtilde τsq) (hnptilde : IsNonnegPair μ φtilde
      (restrictConjClosure (fun p ↦ hspan.le (basis_mem_trialSubmodule φtilde p)) Ltilde))
    (hadmtilde : IsRelAdmissible μ φtilde
      (restrictConjClosure (fun p ↦ hspan.le (basis_mem_trialSubmodule φtilde p)) Ltilde) τsq) :
    ∃ (Mtilde : ℕ) (x : Fin Mtilde → D) (w : Fin Mtilde → ℝ),
      Mtilde ≤ Module.finrank ℂ (conjClosureSubmodule (trialSubmodule φ)) ∧
      Module.finrank ℂ (conjClosureSubmodule (trialSubmodule φ)) ≤ 2 * N ∧ (∀ n, 0 < w n) ∧
      (∀ v : conjClosureSubmodule (trialSubmodule φ),
        quadEval x (fun n ↦ (w n : ℂ)) v.1 = Ltilde v) ∧
      IsExactOnV φ Lfn x (fun n ↦ (w n : ℂ)) := by
  let Lsub := restrictConjClosure (fun p ↦ hspan.le (basis_mem_trialSubmodule φtilde p)) Ltilde
  obtain ⟨Mtilde, x, w, hle, hpos, hex⟩ :=
    constructive_l2_tchakaloff hφtilde Lsub hτtilde hnptilde hadmtilde
  have hP_eq : P = Module.finrank ℂ (conjClosureSubmodule (trialSubmodule φ)) := by
    rw [← hspan]; exact (finrank_trialSubmodule hφtilde).symm
  have hex_tilde : ∀ v : conjClosureSubmodule (trialSubmodule φ),
      quadEval x (fun n ↦ (w n : ℂ)) v.1 = Ltilde v := fun v ↦ by
    have h1 := (isExactOnV_def _ _ _ _).mp hex ⟨v.1, hspan.ge v.2⟩
    rwa [restrictConjClosure_apply] at h1
  refine ⟨Mtilde, x, w, hle.trans_eq hP_eq, finrank_conjClosureSubmodule_le hφ, hpos, hex_tilde,
    ?_⟩
  rw [isExactOnV_def]; intro v; rw [← hL_ext v]
  exact hex_tilde ⟨v.1, le_conjClosureSubmodule _ v.2⟩

private lemma finiteDimensional_conjClosure {D : Type*} {N : ℕ} (φ : Fin N → D → ℂ) :
    FiniteDimensional ℂ (conjClosureSubmodule (trialSubmodule φ)) := by
  let gen : Fin N ⊕ Fin N → D → ℂ := Sum.elim φ (fun n x ↦ star (φ n x))
  have hle : conjClosureSubmodule (trialSubmodule φ) ≤ Submodule.span ℂ (Set.range gen) := by
    rw [conjClosureSubmodule_def]; refine sup_le ?_ ?_
    · rw [trialSubmodule_def, Submodule.span_le]; rintro _ ⟨n, rfl⟩
      exact Submodule.subset_span ⟨Sum.inl n, rfl⟩
    · intro w hw; rw [mem_conjSubmodule_iff, trialSubmodule_def,
        Submodule.mem_span_range_iff_exists_fun] at hw; obtain ⟨c, hc⟩ := hw
      rw [Submodule.mem_span_range_iff_exists_fun]; refine ⟨Sum.elim 0 (fun n ↦ star (c n)), ?_⟩
      ext x; simpa [gen, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, star_star] using
        congrArg star (congrFun hc x)
  have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range gen)) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range gen)
  exact Submodule.finiteDimensional_of_le hle

/-- **Generalized Tchakaloff theorem for non-conjugate-closed subspaces** (general `L²_μ`-basis
form from `exists_conjClosure_orthonormal_basis`, `thm:l2-tchakaloff-conjugate`,
`preliminaries.tex:873-883`). -/
theorem l2_tchakaloff_conjugate {μ : Measure D} {N P : ℕ}
    {φ : Fin N → D → ℂ} (hφ : IsL2Orthonormal μ φ) (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ)
    (Ltilde : conjClosureSubmodule (trialSubmodule φ) →ₗ[ℂ] ℂ)
    (hL_ext : ∀ v : trialSubmodule φ, Ltilde ⟨v.1, le_conjClosureSubmodule _ v.2⟩ = Lfn v)
    (hL_null : ∀ v : conjClosureSubmodule (trialSubmodule φ),
      (∀ᵐ x ∂μ, v.1 x = 0) → Ltilde v = 0)
    {φtilde : Fin P → D → ℂ} (hφtilde : IsL2Orthonormal μ φtilde)
    (hφt_mem : ∀ p, φtilde p ∈ conjClosureSubmodule (trialSubmodule φ))
    (hφt_ae : ∀ v ∈ conjClosureSubmodule (trialSubmodule φ),
      ∃ w ∈ trialSubmodule φtilde, v =ᵐ[μ] w)
    {τsq : D → ℝ} (hτtilde : IsSamplingDensity μ φtilde τsq)
    (hnptilde : IsNonnegPair μ φtilde (restrictConjClosure hφt_mem Ltilde))
    (hadmtilde : IsRelAdmissible μ φtilde (restrictConjClosure hφt_mem Ltilde) τsq) :
    ∃ (Mtilde : ℕ) (x : Fin Mtilde → D) (w : Fin Mtilde → ℝ),
      Mtilde ≤ P ∧ P ≤ 2 * N ∧ (∀ n, 0 < w n) ∧ (∀ v : conjClosureSubmodule (trialSubmodule φ),
        quadEval x (fun n ↦ (w n : ℂ)) v.1 = Ltilde v) ∧
      IsExactOnV φ Lfn x (fun n ↦ (w n : ℂ)) := by
  let Vtilde := conjClosureSubmodule (trialSubmodule φ)
  let Lsub := restrictConjClosure hφt_mem Ltilde
  have hsub_le := trialSubmodule_le_conjClosure hφt_mem
  have : FiniteDimensional ℂ Vtilde := finiteDimensional_conjClosure φ
  have hP_le : P ≤ 2 * N := ((finrank_trialSubmodule hφtilde).symm.trans_le
    (Submodule.finrank_mono hsub_le)).trans (finrank_conjClosureSubmodule_le hφ)
  by_cases hP : P = 0
  · subst hP
    have hex_tilde : ∀ v : Vtilde,
        quadEval Fin.elim0 (fun n : Fin 0 ↦ ((Fin.elim0 n : ℝ) : ℂ)) v.1 = Ltilde v := fun v ↦ by
      obtain ⟨w, hw, hae⟩ := hφt_ae v.1 v.2; have hw0 : w = 0 := by
        rw [trialSubmodule_def, Submodule.mem_span_range_iff_exists_fun] at hw
        obtain ⟨c, rfl⟩ := hw; simp
      rw [hw0] at hae; simp [quadEval_def, hL_null v hae]
    refine ⟨0, Fin.elim0, Fin.elim0, le_rfl, hP_le, fun n ↦ n.elim0, hex_tilde, ?_⟩
    rw [isExactOnV_def]; intro v; rw [← hL_ext v]
    exact hex_tilde ⟨v.1, le_conjClosureSubmodule _ v.2⟩
  · let d := Module.finrank ℂ Vtilde; let b := Module.finBasis ℂ Vtilde
    choose wb hwb_mem hwb_ae using fun i : Fin d ↦ hφt_ae (b i).1 (b i).2
    let E : Set D := ⋃ i : Fin d, { x : D | (b i).1 x ≠ wb i x }
    have hE_ρ : samplingMeasure μ τsq E = 0 := samplingMeasure_absolutelyContinuous μ τsq
      (measure_iUnion_null fun i ↦ ae_iff.mp (hwb_ae i))
    obtain ⟨Mtilde, x, what, hle, hpos, hex', hx_avoid⟩ := pruned_quad_avoid_null
      (Nat.pos_of_ne_zero hP) hφtilde Lsub hτtilde hnptilde hadmtilde hE_ρ
    have hex_basis : ∀ i : Fin d, quadEval x (fun n ↦ (what n : ℂ)) (b i).1 = Ltilde (b i) := by
      intro i
      have hpt : ∀ n : Fin Mtilde, (b i).1 (x n) = wb i (x n) := fun n ↦ by
        by_contra hne; exact hx_avoid n (Set.mem_iUnion.mpr ⟨i, hne⟩)
      have hq_eq : quadEval x (fun n ↦ (what n : ℂ)) (b i).1 =
          quadEval x (fun n ↦ (what n : ℂ)) (wb i) := by
        simp only [quadEval_def]; exact Finset.sum_congr rfl fun n _ ↦ by rw [hpt n]
      have hq_wb : quadEval x (fun n ↦ (what n : ℂ)) (wb i) =
          Ltilde ⟨wb i, hsub_le (hwb_mem i)⟩ := by
        have h1 := (isExactOnV_def _ _ _ _).mp hex' ⟨wb i, hwb_mem i⟩
        dsimp only [Lsub] at h1; rwa [restrictConjClosure_apply] at h1
      have hnull_i : Ltilde (b i - ⟨wb i, hsub_le (hwb_mem i)⟩) = 0 :=
        hL_null _ (by filter_upwards [hwb_ae i] with y hy; simp [hy])
      rw [map_sub, sub_eq_zero] at hnull_i; exact hq_eq.trans (hq_wb.trans hnull_i.symm)
    have hex_tilde : ∀ v : Vtilde, quadEval x (fun n ↦ (what n : ℂ)) v.1 = Ltilde v := fun v ↦ by
      have hv_rep := (b.sum_repr v).symm
      have hv_fn : v.1 = ∑ i : Fin d, b.repr v i • (b i).1 := by
        ext y; simpa only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply]
          using congrArg (fun u : Vtilde ↦ u.1 y) hv_rep
      rw [hv_fn]
      have hq_sum : quadEval x (fun n ↦ (what n : ℂ)) (∑ i : Fin d, b.repr v i • (b i).1) =
          ∑ i : Fin d, b.repr v i * quadEval x (fun n ↦ (what n : ℂ)) (b i).1 := by
        simp only [quadEval_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦
          Finset.sum_congr rfl fun n _ ↦ by ring
      rw [hq_sum]; conv_rhs => rw [hv_rep, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, hex_basis i]
    refine ⟨Mtilde, x, what, hle, hP_le, hpos, hex_tilde, ?_⟩
    rw [isExactOnV_def]; intro v; rw [← hL_ext v]
    exact hex_tilde ⟨v.1, le_conjClosureSubmodule _ v.2⟩

end ConstructiveTchakaloff

/-! ### 6. Public Joint Non-Vacuity Witnesses -/

section NonVacuityWitnesses

private def unitIccMeasure : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)

private lemma isProbabilityMeasure_unitIccMeasure : IsProbabilityMeasure unitIccMeasure := ⟨by
  rw [unitIccMeasure, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc]
  norm_num⟩

private def shiftedLegendreBasis (i : Fin 2) : ℝ → ℂ :=
  if i = 0 then (fun _ ↦ 1) else (fun x ↦ ((Real.sqrt 3 * (2 * x - 1) : ℝ) : ℂ))

private lemma isL2Orthonormal_shiftedLegendre :
    IsL2Orthonormal unitIccMeasure shiftedLegendreBasis := by
  have : IsProbabilityMeasure unitIccMeasure := isProbabilityMeasure_unitIccMeasure
  have h1ne : (1 : Fin 2) ≠ 0 := by decide
  have hmeas : ∀ i : Fin 2, Measurable (shiftedLegendreBasis i) := fun i ↦ by
    by_cases hi : i = 0 <;> simp only [shiftedLegendreBasis, hi, ↓reduceIte]
    · exact measurable_const
    · exact Complex.continuous_ofReal.measurable.comp
        (measurable_const.mul ((measurable_const.mul measurable_id).sub measurable_const))
  have hmem : ∀ i : Fin 2, MemLp (shiftedLegendreBasis i) 2 unitIccMeasure := fun i ↦ by
    refine MemLp.of_bound (hmeas i).aestronglyMeasurable 2 ?_
    by_cases hi : i = 0
    · simp only [shiftedLegendreBasis, hi, ↓reduceIte]; exact ae_of_all _ fun _ ↦ by norm_num
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      have habs : |2 * x - 1| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hs3 : Real.sqrt 3 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      simp only [shiftedLegendreBasis, hi, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs,
        abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact (mul_le_mul hs3 habs (abs_nonneg _) (by norm_num)).trans (by norm_num)
  rw [isL2Orthonormal_def]; refine ⟨hmeas, hmem, fun i j ↦ ?_⟩
  have hint_eq : ∀ f : ℝ → ℂ, ∫ x, f x ∂unitIccMeasure = ∫ x in (0 : ℝ)..1, f x := fun f ↦ by
    rw [unitIccMeasure, intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]
  have hic : ∀ p : ℝ → ℝ, Continuous p → IntervalIntegrable p volume 0 1 :=
    fun _ hp ↦ hp.intervalIntegrable 0 1
  have hint01 : ∫ x, ((Real.sqrt 3 * (2 * x - 1) : ℝ) : ℂ) ∂unitIccMeasure = 0 := by
    rw [hint_eq, intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (hic _ (by continuity)) (hic _ continuous_const),
      intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const]; norm_num
  fin_cases i <;> fin_cases j
  · simp [shiftedLegendreBasis]
  · simpa [shiftedLegendreBasis, h1ne] using hint01
  · simpa [shiftedLegendreBasis, h1ne] using hint01
  · change ∫ x, star (shiftedLegendreBasis 1 x) * shiftedLegendreBasis 1 x ∂unitIccMeasure = 1
    rw [show (fun x : ℝ ↦ star (shiftedLegendreBasis 1 x) * shiftedLegendreBasis 1 x) =
          fun x ↦ ((3 * (4 * x ^ 2 - 4 * x + 1) : ℝ) : ℂ) from by
        ext x; simp only [shiftedLegendreBasis, h1ne, ↓reduceIte, Complex.star_def,
          Complex.conj_ofReal, ← Complex.ofReal_mul]; congr 1
        rw [mul_mul_mul_comm, Real.mul_self_sqrt (by norm_num)]; ring, hint_eq,
      intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hic _ (by continuity)) (hic _ continuous_const),
      intervalIntegral.integral_sub (hic _ (by continuity)) (hic _ (by continuity)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_pow,
      integral_id, intervalIntegral.integral_const]; norm_num

/-- **Joint non-vacuity witness (real, positive, admissible, concentrated)**: on `D = ℝ` with
`μ = volume.restrict [0, 1]`, `{1, √3(2x - 1)}`, `L = integralFunctional`,
`τ² = inducedDensity φ`, and `W ≡ 1` jointly satisfy all hypotheses. -/
theorem witness_real_shifted_legendre_on_unit_interval :
    ∃ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ)
      (φ : Fin 2 → ℝ → ℂ) (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ) (τsq W : ℝ → ℝ),
      (Measurable W ∧ ∀ x, 0 < W x) ∧ IsL2Orthonormal μ φ ∧ IsSamplingDensity μ φ τsq ∧
      IsNonnegPair μ φ Lfn ∧ IsRelAdmissible μ φ Lfn τsq ∧
      HasRefWeightConcentration μ φ Lfn τsq W ∧ Lfn ≠ 0 := by
  have hprob_unit := isProbabilityMeasure_unitIccMeasure
  have hφ := isL2Orthonormal_shiftedLegendre
  obtain ⟨hint, hL_eq, hnorm_eq, _⟩ := rieszRep_integralFunctional_eq_one hφ
    (basis_mem_trialSubmodule shiftedLegendreBasis 0)
  let Lfn := integralFunctional unitIccMeasure shiftedLegendreBasis hint
  let τsq := inducedDensity shiftedLegendreBasis; let W : ℝ → ℝ := fun _ ↦ 1
  have hτ := isSamplingDensity_inducedDensity (by norm_num : 0 < 2) hφ
  have h1ne : (1 : Fin 2) ≠ 0 := by decide
  have hconj : IsConjClosed (trialSubmodule shiftedLegendreBasis) := by
    rw [isConjClosed_def]; intro v hv
    rw [trialSubmodule_def, Submodule.mem_span_range_iff_exists_fun] at hv ⊢
    obtain ⟨c, rfl⟩ := hv; refine ⟨fun i ↦ star (c i), ?_⟩; ext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two,
      shiftedLegendreBasis, Fin.isValue, ↓reduceIte, h1ne, Complex.star_def, map_add, map_mul,
      map_one, Complex.conj_ofReal]
  have hpres : IsRealPreserving shiftedLegendreBasis Lfn :=
    (isRealPreserving_iff_rieszRep_im_eq_zero hφ hconj Lfn).mpr fun x ↦ by simp [Lfn, hL_eq]
  have hnp : IsNonnegPair unitIccMeasure shiftedLegendreBasis Lfn := (isNonnegPair_def _ _ _).mpr
    ⟨hpres, fun _ ↦ 1, fun _ ↦ zero_le_one, ae_of_all _ fun x ↦ by simp [Lfn, hL_eq]⟩
  have hk_ge1 : ∀ x : ℝ, 1 ≤ christoffel shiftedLegendreBasis x := fun x ↦ by
    rw [christoffel_def, Fin.sum_univ_two]
    simp only [shiftedLegendreBasis, Fin.isValue, ↓reduceIte, norm_one, one_pow]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hL_ne : Lfn ≠ 0 := mt (funcOpNorm_eq_zero_iff hφ Lfn).mpr (by rw [hnorm_eq]; norm_num)
  have hQ_ne : samplingParamQ unitIccMeasure shiftedLegendreBasis τsq ≠ ⊤ := by
    dsimp only [τsq]; rw [samplingParamQ_inducedDensity (by norm_num : 0 < 2) hφ]
    exact ENNReal.natCast_ne_top 2
  have hadm : IsRelAdmissible unitIccMeasure shiftedLegendreBasis Lfn τsq := by
    rw [isRelAdmissible_def]; refine ⟨hQ_ne, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [eventually_gt_atTop (4 : ℝ)] with J hJ
    have hcos_ae : ∀ᵐ x ∂samplingMeasure unitIccMeasure τsq,
        J ^ (-(1 / 2 : ℝ)) < cosGamma unitIccMeasure shiftedLegendreBasis Lfn x := by
      filter_upwards [samplingMeasure_absolutelyContinuous _ _
        (ae_restrict_mem measurableSet_Icc)] with x hx
      have hk_pos : 0 < christoffel shiftedLegendreBasis x := by linarith [hk_ge1 x]
      have hk_le4 : christoffel shiftedLegendreBasis x ≤ 4 := by
        rw [christoffel_def, Fin.sum_univ_two]
        simp only [shiftedLegendreBasis, Fin.isValue, ↓reduceIte, h1ne, norm_one, one_pow,
          Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]
        rw [Real.sq_sqrt (by norm_num)]; nlinarith [hx.1, hx.2]
      rw [cosGamma_eq_of_pos hφ hL_ne hk_pos, show Lfn = integralFunctional _ _ hint from rfl,
        hL_eq, hnorm_eq, norm_one, one_mul, Real.rpow_neg (by linarith : 0 ≤ J),
        ← Real.sqrt_eq_rpow, inv_eq_one_div]
      exact one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr hk_pos)
        (Real.sqrt_lt_sqrt hk_pos.le (hk_le4.trans_lt hJ))
    have hnull : samplingMeasure unitIccMeasure τsq { x : ℝ |
        cosGamma unitIccMeasure shiftedLegendreBasis Lfn x ≤ J ^ (-(1 / 2 : ℝ)) } = 0 := by
      simpa only [not_lt] using ae_iff.mp hcos_ae
    rw [relTailProb_eq_measureReal, measureReal_def, hnull, ENNReal.toReal_zero, mul_zero]
  have hconc : HasRefWeightConcentration unitIccMeasure shiftedLegendreBasis Lfn τsq W :=
    (hasRefWeightConcentration_of_bound Lfn hτ (by norm_num : (0 : ℝ) ≤ 2)
      (ae_of_all _ fun x ↦ by
        have hτ_ge : 1 / 2 ≤ τsq x := by
          dsimp only [τsq]; rw [inducedDensity_def]; linarith [hk_ge1 x]
        rw [refWeightMag_def, div_one, norm_refWeight_of_nonneg _ _ (by linarith),
          show Lfn = integralFunctional _ _ hint from rfl, hL_eq, norm_one]
        exact (div_le_iff₀ (by linarith)).mpr (by linarith)) (fun _ ↦ zero_le_one)).1
  exact ⟨unitIccMeasure, hprob_unit, shiftedLegendreBasis, Lfn, τsq, W,
    ⟨measurable_const, fun _ ↦ one_pos⟩, hφ, hτ, hnp, hadm, hconc, hL_ne⟩

/-- **Non-conjugate-closed complex witness**: on `D = ℝ` with `μ = volume.restrict [0, 1]`,
`φ₀(x) = exp(2πix)` is `L²_μ`-orthonormal, `V = span {φ₀}` is not conjugate-closed, and its
conjugate closure has complex dimension `2`. -/
theorem witness_complex_non_conjClosed_unit_interval :
    ∃ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ) (φ : Fin 1 → ℝ → ℂ),
      IsL2Orthonormal μ φ ∧ ¬ IsConjClosed (trialSubmodule φ) ∧
      Module.finrank ℂ (conjClosureSubmodule (trialSubmodule φ)) = 2 := by
  have hprob_unit := isProbabilityMeasure_unitIccMeasure
  let φ : Fin 1 → ℝ → ℂ := fun _ x ↦ Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I)
  have hnorm : ∀ x : ℝ, ‖φ 0 x‖ = 1 := fun x ↦ Complex.norm_exp_ofReal_mul_I (2 * Real.pi * x)
  have hmeas : ∀ i : Fin 1, Measurable (φ i) := fun _ ↦ Complex.continuous_exp.measurable.comp
    ((Complex.continuous_ofReal.measurable.comp (measurable_const.mul measurable_id)).mul
      measurable_const)
  have hφ : IsL2Orthonormal unitIccMeasure φ := by
    rw [isL2Orthonormal_def]; refine ⟨hmeas, fun i ↦ MemLp.of_bound (hmeas i).aestronglyMeasurable
      1 (ae_of_all _ fun x ↦ (hnorm x).le), fun i j ↦ ?_⟩; fin_cases i; fin_cases j
    have hfun : (fun x : ℝ ↦ star (φ 0 x) * φ 0 x) = fun _ ↦ (1 : ℂ) := by
      ext x; rw [Complex.star_def, mul_comm, Complex.mul_conj', hnorm x]; norm_num
    change ∫ x, star (φ 0 x) * φ 0 x ∂unitIccMeasure = 1; rw [hfun]; simp
  have h0 : φ 0 0 = 1 := by simp [φ]
  have hq : φ 0 (1 / 4) = Complex.I := by
    simp only [φ, show (2 * Real.pi * (1 / 4 : ℝ) : ℝ) = Real.pi / 2 by ring,
      Complex.ofReal_div, Complex.ofReal_ofNat]; exact Complex.exp_pi_div_two_mul_I
  have hnot_conj : ¬ IsConjClosed (trialSubmodule φ) := fun hc ↦ by
    rw [isConjClosed_def] at hc; have hmem_s := hc (φ 0) (basis_mem_trialSubmodule φ 0)
    rw [trialSubmodule_def, Submodule.mem_span_range_iff_exists_fun] at hmem_s
    obtain ⟨c, hceq⟩ := hmem_s; have h0_eq := congrFun hceq 0; have hq_eq := congrFun hceq (1 / 4)
    simp only [Fin.sum_univ_one, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, h0, star_one,
      mul_one, hq] at h0_eq hq_eq; rw [show c 0 = 1 from h0_eq, one_mul] at hq_eq
    have him := congrArg Complex.im hq_eq; norm_num at him
  let u₀ : conjClosureSubmodule (trialSubmodule φ) :=
    ⟨φ 0, le_conjClosureSubmodule _ (basis_mem_trialSubmodule φ 0)⟩
  let u₁ : conjClosureSubmodule (trialSubmodule φ) := ⟨fun x ↦ star (φ 0 x), by
    rw [conjClosureSubmodule_def]; exact Submodule.mem_sup_right
      (by rw [mem_conjSubmodule_iff]; simpa only [star_star] using basis_mem_trialSubmodule φ 0)⟩
  have hli : LinearIndependent ℂ ![u₀, u₁] := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hc0 := congrArg (fun v : conjClosureSubmodule (trialSubmodule φ) ↦ v.1 0) hc
    have hcq := congrArg (fun v : conjClosureSubmodule (trialSubmodule φ) ↦ v.1 (1 / 4)) hc
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Submodule.coe_add,
      SetLike.val_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Submodule.coe_zero,
      Pi.zero_apply] at hc0 hcq
    dsimp only [u₀, u₁] at hc0 hcq
    rw [h0, star_one] at hc0; rw [hq, Complex.star_def, Complex.conj_I] at hcq
    have h3 : c 0 - c 1 = 0 := (mul_eq_zero.mp
      (by linear_combination hcq : (c 0 - c 1) * Complex.I = 0)).resolve_right Complex.I_ne_zero
    have hc_0 : c 0 = 0 := by linear_combination (hc0 + h3) / 2
    have hc_1 : c 1 = 0 := by linear_combination hc0 - hc_0
    intro i; fin_cases i <;> assumption
  have := finiteDimensional_conjClosure φ
  exact ⟨unitIccMeasure, hprob_unit, φ, hφ, hnot_conj,
    le_antisymm (by simpa using finrank_conjClosureSubmodule_le hφ)
      (by simpa using hli.fintype_card_le_finrank)⟩

end NonVacuityWitnesses

end Papers.arxiv_2609_09506

end
