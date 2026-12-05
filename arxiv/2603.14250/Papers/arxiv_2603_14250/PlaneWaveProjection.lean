module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maha Daoud, Hichem Hajaiej, "Lower and
   Upper Bounds for Sums of Eigenvalues of the Fractional-Logarithmic Laplacian",
   arXiv:2603.14250 (v2), https://arxiv.org/abs/2603.14250v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_14250.RayleighRitz

/-!
# Projected Plane-Wave Test Functions and $L^2(\Omega)$ Mass Bounds

This module formalizes the spectral projection $v_{\sigma,k}(z, x)$ of the modulated plane-wave
cutoff $v_\sigma(z, x) = w_\sigma(x) e^{-i\langle x, z\rangle}$ onto the orthogonal complement of
$\mathrm{span}\{\phi_0, \ldots, \phi_{k-1}\}$, proving the Bessel coefficient bound and
equation `eq:denominator-upper` of `arXiv:2603.14250v2`.

## Main declarations

- `Papers.arxiv_2603_14250.projCoeff`: spectral projection coefficient $a_j(z)$.
- `Papers.arxiv_2603_14250.projPlaneWave`: orthogonal projection $v_{\sigma,k}(z, x)$.
- `Papers.arxiv_2603_14250.integral_norm_projCoeff_sq_le`: integrated Bessel bound.
- `Papers.arxiv_2603_14250.projPlaneWave_l2_norm_sq`: equation `eq:denominator-upper`.

## Source correspondence

Corresponds to `arXiv:2603.14250v2` (`..._With_Numerical_Part_V2-26aout2026.tex`), Proof Steps 1–2
and `\label{eq:denominator-upper}` (`lines 1340–1407`).
-/

public section
noncomputable section

open Filter FractionalLogLaplacian MeasureTheory Metric Set
open scoped ENNReal FourierTransform InnerProductSpace NNReal Real Topology

namespace Papers.arxiv_2603_14250

section ProjectedPlaneWave

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Spectral projection coefficient `a_j(z) = ∫ x in Ω, starRingEnd ℂ (φ j x) * v_σ(z, x)`
for the modulated plane-wave cutoff (Step 3 of Theorem 3.2 in `arXiv:2603.14250v2`). -/
def projCoeff (Ω : Set E) (φ : ℕ → E → ℂ) (σ : ℝ) (j : ℕ) (z : E) : ℂ :=
  ∫ x in Ω, starRingEnd ℂ (φ j x) * planeWaveCutoff Ω σ z x

/-- Definitional unfolding of `projCoeff`. -/
theorem projCoeff_def (Ω : Set E) (φ : ℕ → E → ℂ) (σ : ℝ) (j : ℕ) (z : E) :
    projCoeff Ω φ σ j z = ∫ x in Ω, starRingEnd ℂ (φ j x) * planeWaveCutoff Ω σ z x := by
  unfold projCoeff; rfl

/-- Orthogonal projection `v_{σ, k}(z, x)` of `v_σ(z, x)` onto the orthogonal complement of
`span {φ_0, ..., φ_{k-1}}` (Step 1 of Theorem 3.2 in `arXiv:2603.14250v2`). -/
def projPlaneWave (Ω : Set E) (φ : ℕ → E → ℂ) (σ : ℝ) (k : ℕ) (z x : E) : ℂ :=
  planeWaveCutoff Ω σ z x - ∑ j ∈ Finset.range k, projCoeff Ω φ σ j z * φ j x

/-- Definitional unfolding of `projPlaneWave`. -/
theorem projPlaneWave_def (Ω : Set E) (φ : ℕ → E → ℂ) (σ : ℝ) (k : ℕ) (z x : E) :
    projPlaneWave Ω φ σ k z x =
      planeWaveCutoff Ω σ z x - ∑ j ∈ Finset.range k, projCoeff Ω φ σ j z * φ j x := by
  unfold projPlaneWave; rfl

private lemma norm_projCoeff_sq_eq {Ω : Set E} (hΩ_meas : MeasurableSet Ω)
    (φ : ℕ → E → ℂ) (σ : ℝ) (j : ℕ) (z : E) :
    ‖projCoeff Ω φ σ j z‖ ^ 2 =
      (2 * Real.pi) ^ (Module.finrank ℝ E : ℝ) *
        ‖bochnerFourier (Ω.indicator fun x : E ↦
          (domainCutoff Ω σ x : ℂ) * φ j x) (-z)‖ ^ 2 := by
  have hconj : starRingEnd ℂ (projCoeff Ω φ σ j z) =
      ∫ x in Ω, starRingEnd ℂ (planeWaveCutoff Ω σ z x) * φ j x := by
    unfold projCoeff
    rw [← integral_conj]
    refine setIntegral_congr_fun hΩ_meas fun x _ ↦ ?_
    rw [map_mul, starRingEnd_self_apply, mul_comm]
  have hpair := setIntegral_conj_mul_exp_neg_inner_eq_bochnerFourier hΩ_meas
    (fun x : E ↦ (domainCutoff Ω σ x : ℂ)) (φ j) z
  have h_eq_fn : (fun x : E ↦ starRingEnd ℂ (planeWaveCutoff Ω σ z x) * φ j x) =
      fun x : E ↦ starRingEnd ℂ ((domainCutoff Ω σ x : ℂ) *
        Complex.exp (-(⟪x, z⟫_ℝ : ℂ) * Complex.I)) * φ j x := by
    ext x
    rw [planeWaveCutoff_def]
    congr 4
    ring
  rw [h_eq_fn, hpair] at hconj
  have hind_eq : (Ω.indicator fun x : E ↦
      starRingEnd ℂ (domainCutoff Ω σ x : ℂ) * φ j x) =
      Ω.indicator fun x : E ↦ (domainCutoff Ω σ x : ℂ) * φ j x := by
    ext x
    by_cases hx : x ∈ Ω <;> simp [hx]
  rw [hind_eq] at hconj
  have hnorm_eq : ‖projCoeff Ω φ σ j z‖ =
      ‖(((2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) *
        bochnerFourier (Ω.indicator fun x : E ↦ (domainCutoff Ω σ x : ℂ) * φ j x) (-z)‖ := by
    rw [← hconj, RCLike.norm_conj]
  rw [hnorm_eq, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), mul_pow,
    ← Real.rpow_natCast ((2 * Real.pi) ^ _), ← Real.rpow_mul (by positivity)]
  congr 2
  push_cast
  ring

/-- Measurability of the spectral projection coefficient `projCoeff Ω φ σ j`. -/
theorem projCoeff_measurable {Ω : Set E} (hΩ_meas : MeasurableSet Ω)
    (hΩ_fin : volume Ω ≠ ⊤) {φ : ℕ → E → ℂ} (hφ_mem : ∀ j, MemLp (φ j) 2 volume)
    (σ : ℝ) (j : ℕ) : Measurable (projCoeff Ω φ σ j) := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by simpa [Measure.restrict_apply_univ] using hΩ_fin.lt_top⟩
  have hφ_int : IntegrableOn (φ j) Ω volume := ((hφ_mem j).restrict Ω).integrable one_le_two
  have h_eq : projCoeff Ω φ σ j = fun z : E ↦
      (((2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) *
        starRingEnd ℂ (bochnerFourier (Ω.indicator fun x : E ↦
          (domainCutoff Ω σ x : ℂ) * φ j x) (-z)) := by
    ext z
    have hconj : starRingEnd ℂ (projCoeff Ω φ σ j z) =
        ∫ x in Ω, starRingEnd ℂ (planeWaveCutoff Ω σ z x) * φ j x := by
      unfold projCoeff
      rw [← integral_conj]
      refine setIntegral_congr_fun hΩ_meas fun x _ ↦ ?_
      rw [map_mul, starRingEnd_self_apply, mul_comm]
    have hpair := setIntegral_conj_mul_exp_neg_inner_eq_bochnerFourier hΩ_meas
      (fun x : E ↦ (domainCutoff Ω σ x : ℂ)) (φ j) z
    have h_eq_fn : (fun x : E ↦ starRingEnd ℂ (planeWaveCutoff Ω σ z x) * φ j x) =
        fun x : E ↦ starRingEnd ℂ ((domainCutoff Ω σ x : ℂ) *
          Complex.exp (-(⟪x, z⟫_ℝ : ℂ) * Complex.I)) * φ j x := by
      ext x; rw [planeWaveCutoff_def]; congr 4; ring
    rw [h_eq_fn, hpair] at hconj
    have hind_eq : (Ω.indicator fun x : E ↦
        starRingEnd ℂ (domainCutoff Ω σ x : ℂ) * φ j x) =
        Ω.indicator fun x : E ↦ (domainCutoff Ω σ x : ℂ) * φ j x := by
      ext x; by_cases hx : x ∈ Ω <;> simp [hx]
    rw [hind_eq] at hconj
    have h2 := congrArg (starRingEnd ℂ) hconj
    rw [starRingEnd_self_apply, map_mul, Complex.conj_ofReal] at h2
    exact h2
  rw [h_eq]
  have hw_cont : Continuous (domainCutoff Ω σ) :=
    lipschitzWith_stdCutoff.continuous.comp
      ((Metric.continuous_infDist_pt Ωᶜ).div_const σ)
  have hind_int : Integrable (Ω.indicator fun x : E ↦
      (domainCutoff Ω σ x : ℂ) * φ j x) volume := by
    rw [integrable_indicator_iff hΩ_meas]
    refine hφ_int.norm.mono' ?_ ?_
    · exact ((Complex.continuous_ofReal.comp hw_cont).aestronglyMeasurable.mul
        (hφ_mem j).aestronglyMeasurable).restrict
    · filter_upwards [ae_restrict_mem hΩ_meas] with x _
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (domainCutoff_nonneg Ω σ x)]
      exact mul_le_of_le_one_left (norm_nonneg _) (domainCutoff_le_one Ω σ x)
  have hcont_bf : Continuous (bochnerFourier (Ω.indicator fun x : E ↦
      (domainCutoff Ω σ x : ℂ) * φ j x)) := by
    rw [continuous_iff_continuousAt]
    intro ξ
    have h_bf_fn : bochnerFourier (Ω.indicator fun x : E ↦
        (domainCutoff Ω σ x : ℂ) * φ j x) = fun η : E ↦
        (((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) •
          ∫ x : E, Complex.exp (-(⟪x, η⟫_ℝ : ℂ) * Complex.I) •
            (Ω.indicator fun y : E ↦ (domainCutoff Ω σ y : ℂ) * φ j y) x := by
      ext η; exact bochnerFourier_def _ η
    rw [h_bf_fn]
    refine ContinuousAt.const_smul (M := ℂ) ?_ _
    refine continuousAt_of_dominated
      (bound := fun x : E ↦ ‖(Ω.indicator fun y : E ↦
        (domainCutoff Ω σ y : ℂ) * φ j y) x‖) ?_ ?_ hind_int.norm ?_
    · refine Filter.Eventually.of_forall fun ξ' ↦ ?_
      have hcont_exp : Continuous (fun x : E ↦
          Complex.exp (-(⟪x, ξ'⟫_ℝ : ℂ) * Complex.I)) := by fun_prop
      exact (hcont_exp.aestronglyMeasurable (μ := volume)).smul (β := ℂ)
        hind_int.aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun ξ' ↦ Filter.Eventually.of_forall fun x ↦ ?_
      rw [norm_smul, Complex.norm_exp]
      simp
    · refine Filter.Eventually.of_forall fun x ↦ ?_
      fun_prop
  exact measurable_const.mul
    (continuous_star.measurable.comp (hcont_bf.measurable.comp measurable_neg))

/-- Pointwise Bessel-type bound `‖projCoeff Ω φ σ j z‖ ^ 2 ≤ volume.real Ω`. -/
theorem norm_projCoeff_sq_le_volume {Ω : Set E} (hΩ_meas : MeasurableSet Ω)
    (hΩ_fin : volume Ω ≠ ⊤) {s : ℝ} {lam : ℕ → ℝ} {φ : ℕ → E → ℂ}
    (hspec : IsFracLogDirichletSpectrum s Ω lam φ) (σ : ℝ) (j : ℕ) (z : E) :
    ‖projCoeff Ω φ σ j z‖ ^ 2 ≤ volume.real Ω := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by simpa [Measure.restrict_apply_univ] using hΩ_fin.lt_top⟩
  obtain ⟨b, hb⟩ := hspec.hilbertBasis
  have hφ1 : ∫ x in Ω, ‖φ j x‖ ^ 2 = 1 := by
    have h1 : ∫ x in Ω, ‖φ j x‖ ^ 2 = (⟪b j, b j⟫_ℂ).re := by
      rw [L2.inner_def, ← Complex.reCLM_apply,
        ← Complex.reCLM.integral_comp_comm (L2.integrable_inner (b j) (b j))]
      refine setIntegral_congr_ae hΩ_meas ?_
      filter_upwards [ae_imp_of_ae_restrict (hb j)] with x hbx hxΩ
      rw [← hbx hxΩ, Complex.reCLM_apply, inner_self_eq_norm_sq_to_K]
      norm_cast
    rw [h1, inner_self_eq_norm_sq_to_K, b.orthonormal.1 j]
    simp
  rw [norm_projCoeff_sq_eq hΩ_meas φ σ j z]
  have hg_bdd : ‖bochnerFourier (Ω.indicator fun x : E ↦
      (domainCutoff Ω σ x : ℂ) * φ j x) (-z)‖ ≤
      (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) * (volume.real Ω) ^ ((1 : ℝ) / 2) := by
    rw [bochnerFourier_def, norm_smul,
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    gcongr
    have h_ind_eq : (fun x : E ↦ Complex.exp (-(⟪x, -z⟫_ℝ : ℂ) * Complex.I) •
        (Ω.indicator fun y : E ↦ (domainCutoff Ω σ y : ℂ) * φ j y) x) =
        Ω.indicator fun x : E ↦ Complex.exp (-(⟪x, -z⟫_ℝ : ℂ) * Complex.I) *
          (domainCutoff Ω σ x : ℂ) * φ j x := by
      ext x
      by_cases hx : x ∈ Ω <;> simp [hx, mul_assoc]
    rw [h_ind_eq, integral_indicator hΩ_meas]
    have hre_exp : ∀ x : E, (-(⟪x, -z⟫_ℝ : ℂ) * Complex.I).re = 0 := fun _ ↦ by simp
    calc ‖∫ x in Ω, Complex.exp (-(⟪x, -z⟫_ℝ : ℂ) * Complex.I) *
          (domainCutoff Ω σ x : ℂ) * φ j x‖
        ≤ ∫ x in Ω, ‖Complex.exp (-(⟪x, -z⟫_ℝ : ℂ) * Complex.I) *
          (domainCutoff Ω σ x : ℂ) * φ j x‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ x in Ω, ‖φ j x‖ := by
          refine setIntegral_mono_on ?_ (((hspec.mem_energy j).1.restrict Ω).integrable
            one_le_two).norm hΩ_meas fun x _ ↦ ?_
          · refine (((hspec.mem_energy j).1.restrict Ω).integrable one_le_two).norm.mono' ?_ ?_
            · have hcont_exp : Continuous fun x : E ↦
                  Complex.exp (-(⟪x, -z⟫_ℝ : ℂ) * Complex.I) := by fun_prop
              have hcont_w : Continuous fun x : E ↦ (domainCutoff Ω σ x : ℂ) :=
                Complex.continuous_ofReal.comp
                  (lipschitzWith_stdCutoff.continuous.comp
                    ((Metric.continuous_infDist_pt Ωᶜ).div_const σ))
              exact ((hcont_exp.aestronglyMeasurable.mul hcont_w.aestronglyMeasurable).mul
                (hspec.mem_energy j).1.aestronglyMeasurable).norm.restrict
            · filter_upwards [ae_restrict_mem hΩ_meas] with x _
              rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, norm_mul, Complex.norm_exp,
                hre_exp x, Real.exp_zero, one_mul, Complex.norm_real,
                Real.norm_of_nonneg (domainCutoff_nonneg Ω σ x)]
              exact mul_le_of_le_one_left (norm_nonneg _) (domainCutoff_le_one Ω σ x)
          · rw [norm_mul, norm_mul, Complex.norm_exp, hre_exp x, Real.exp_zero, one_mul,
              Complex.norm_real, Real.norm_of_nonneg (domainCutoff_nonneg Ω σ x)]
            exact mul_le_of_le_one_left (norm_nonneg _) (domainCutoff_le_one Ω σ x)
      _ ≤ (volume.real Ω) ^ ((1 : ℝ) / 2) := by
          by_cases hV0 : volume.real Ω = 0
          · have hvol0 : volume Ω = 0 :=
              (ENNReal.toReal_eq_zero_iff _).mp hV0 |>.resolve_right hΩ_fin
            have hrest0 : volume.restrict Ω = 0 := by simp [hvol0]
            simp [hV0, hrest0]
          have hV_pos : 0 < volume.real Ω :=
            lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hV0)
          let c : ℝ := ((volume.real Ω) ^ ((1 : ℝ) / 2))⁻¹
          have hc_pos : 0 < c := by positivity
          have hint1 : IntegrableOn (fun x : E ↦ ‖φ j x‖) Ω volume :=
            (((hspec.mem_energy j).1.restrict Ω).integrable one_le_two).norm
          have hint2 : IntegrableOn (fun x : E ↦ ‖φ j x‖ ^ 2) Ω volume :=
            (((hspec.mem_energy j).1.restrict Ω).integrable_norm_rpow
              (by norm_num) (by norm_num)).congr (.of_forall fun _ ↦ by simp)
          have hintc : IntegrableOn (fun _ : E ↦ c ^ 2) Ω volume := integrableOn_const hΩ_fin
          have hint_sub1 : IntegrableOn (fun x : E ↦ ‖φ j x‖ ^ 2 - 2 * c * ‖φ j x‖) Ω volume :=
            (hint2.sub (hint1.const_mul (2 * c))).congr_fun (fun _ _ ↦ rfl) hΩ_meas
          have hsq_nonneg : 0 ≤ ∫ x in Ω, (‖φ j x‖ ^ 2 - 2 * c * ‖φ j x‖ + c ^ 2) :=
            setIntegral_nonneg hΩ_meas fun x _ ↦ by
              have : ‖φ j x‖ ^ 2 - 2 * c * ‖φ j x‖ + c ^ 2 = (‖φ j x‖ - c) ^ 2 := by ring
              rw [this]; exact sq_nonneg _
          rw [integral_add hint_sub1 hintc, integral_sub hint2 (hint1.const_mul (2 * c)),
            integral_const_mul, setIntegral_const, smul_eq_mul, hφ1] at hsq_nonneg
          have hc2V : c ^ 2 * volume.real Ω = 1 := by
            dsimp [c]
            rw [inv_pow, ← Real.rpow_natCast ((volume.real Ω) ^ _),
              ← Real.rpow_mul hV_pos.le]
            have h1 : (1 : ℝ) / 2 * (2 : ℕ) = 1 := by norm_num
            rw [h1, Real.rpow_one, inv_mul_cancel₀ hV_pos.ne']
          have h_le_c : c * (∫ x in Ω, ‖φ j x‖) ≤ 1 := by linarith
          calc ∫ x in Ω, ‖φ j x‖
              = (volume.real Ω) ^ ((1 : ℝ) / 2) * (c * ∫ x in Ω, ‖φ j x‖) := by
                  dsimp [c]
                  rw [← mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos hV_pos _).ne', one_mul]
            _ ≤ (volume.real Ω) ^ ((1 : ℝ) / 2) * 1 := by gcongr
            _ = (volume.real Ω) ^ ((1 : ℝ) / 2) := mul_one _
  calc (2 * Real.pi) ^ (Module.finrank ℝ E : ℝ) *
        ‖bochnerFourier (Ω.indicator fun x : E ↦
          (domainCutoff Ω σ x : ℂ) * φ j x) (-z)‖ ^ 2
      ≤ (2 * Real.pi) ^ (Module.finrank ℝ E : ℝ) *
          ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
            (volume.real Ω) ^ ((1 : ℝ) / 2)) ^ 2 := by gcongr
    _ = volume.real Ω := by
        have hvol_nn : 0 ≤ volume.real Ω := ENNReal.toReal_nonneg
        rw [mul_pow, ← Real.rpow_natCast ((2 * Real.pi) ^ _),
          ← Real.rpow_mul (by positivity), ← Real.rpow_natCast ((volume.real Ω) ^ _),
          ← Real.rpow_mul hvol_nn, ← mul_assoc,
          ← Real.rpow_add (by positivity)]
        have h1 : (Module.finrank ℝ E : ℝ) + -(Module.finrank ℝ E : ℝ) / 2 * (2 : ℕ) = 0 := by
          push_cast; ring
        have h2 : (1 : ℝ) / 2 * (2 : ℕ) = 1 := by norm_num
        rw [h1, h2, Real.rpow_zero, Real.rpow_one, one_mul]

/-- Bessel bound on the integrated projection coefficient:
`∫ z in ball 0 r, ‖projCoeff Ω φ σ j z‖ ^ 2 ≤ (2π)^d`. -/
theorem integral_norm_projCoeff_sq_le {Ω : Set E} (hΩ_meas : MeasurableSet Ω)
    (hΩ_fin : volume Ω ≠ ⊤) {s : ℝ} {lam : ℕ → ℝ} {φ : ℕ → E → ℂ}
    (hspec : IsFracLogDirichletSpectrum s Ω lam φ) (σ r : ℝ) (j : ℕ) :
    ∫ z in ball (0 : E) r, ‖projCoeff Ω φ σ j z‖ ^ 2 ≤
      (2 * Real.pi) ^ (Module.finrank ℝ E : ℝ) := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by simpa [Measure.restrict_apply_univ] using hΩ_fin.lt_top⟩
  let g : E → ℂ := Ω.indicator fun x : E ↦ (domainCutoff Ω σ x : ℂ) * φ j x
  have hw_cont : Continuous (domainCutoff Ω σ) :=
    lipschitzWith_stdCutoff.continuous.comp
      ((Metric.continuous_infDist_pt Ωᶜ).div_const σ)
  have hg_int : Integrable g volume := by
    rw [integrable_indicator_iff hΩ_meas]
    refine (((hspec.mem_energy j).1.restrict Ω).integrable one_le_two).norm.mono' ?_ ?_
    · exact ((Complex.continuous_ofReal.comp hw_cont).aestronglyMeasurable.mul
        (hspec.mem_energy j).1.aestronglyMeasurable).restrict
    · filter_upwards [ae_restrict_mem hΩ_meas] with x _
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (domainCutoff_nonneg Ω σ x)]
      exact mul_le_of_le_one_left (norm_nonneg _) (domainCutoff_le_one Ω σ x)
  have hg_mem : MemLp g 2 volume := by
    refine (hspec.mem_energy j).1.mono hg_int.aestronglyMeasurable ?_
    filter_upwards with x
    dsimp [g]
    by_cases hx : x ∈ Ω
    · simp only [indicator_of_mem hx, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (domainCutoff_nonneg Ω σ x)]
      exact mul_le_of_le_one_left (norm_nonneg _) (domainCutoff_le_one Ω σ x)
    · simp [indicator_of_notMem hx]
  have hg_hat_sq : Integrable (fun ξ : E ↦ ‖bochnerFourier g ξ‖ ^ 2) volume := by
    simpa using (hg_int.memLp_bochnerFourier_two hg_mem).integrable_norm_rpow
      (by norm_num) (by norm_num)
  have hneg_ball : ∫ z in ball (0 : E) r, ‖bochnerFourier g (-z)‖ ^ 2 =
      ∫ z in ball (0 : E) r, ‖bochnerFourier g z‖ ^ 2 := by
    rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball]
    have h_eq : (fun z : E ↦ (ball (0 : E) r).indicator (fun w ↦ ‖bochnerFourier g (-w)‖ ^ 2) z) =
        fun z : E ↦ (ball (0 : E) r).indicator (fun w ↦ ‖bochnerFourier g w‖ ^ 2) (-z) := by
      ext z
      by_cases hz : z ∈ ball (0 : E) r
      · have hnz : -z ∈ ball (0 : E) r := by simpa using hz
        simp [indicator_of_mem hz, indicator_of_mem hnz]
      · have hnz : -z ∉ ball (0 : E) r := by simpa using hz
        simp [indicator_of_notMem hz, indicator_of_notMem hnz]
    rw [h_eq]
    exact integral_neg_eq_self _ _
  have h_eq_fn : (fun z : E ↦ ‖projCoeff Ω φ σ j z‖ ^ 2) =
      fun z : E ↦ (2 * Real.pi) ^ (Module.finrank ℝ E : ℝ) * ‖bochnerFourier g (-z)‖ ^ 2 := by
    ext z; exact norm_projCoeff_sq_eq hΩ_meas φ σ j z
  obtain ⟨b, hb⟩ := hspec.hilbertBasis
  have hg_l2_le : ∫ x : E, ‖g x‖ ^ 2 ≤ 1 := by
    have hg_sq_int : Integrable (fun x : E ↦ ‖g x‖ ^ 2) volume :=
      (hg_mem.integrable_norm_rpow (by norm_num) (by norm_num)).congr
        (.of_forall fun _ ↦ by simp)
    rw [← integral_add_compl hΩ_meas hg_sq_int]
    have hcompl : ∫ x in Ωᶜ, ‖g x‖ ^ 2 = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_restrict_mem hΩ_meas.compl] with x hx
      simp [g, indicator_of_notMem hx]
    have hdom : ∫ x in Ω, ‖g x‖ ^ 2 ≤ ∫ x in Ω, ‖φ j x‖ ^ 2 := by
      refine setIntegral_mono_on
        (hg_sq_int.integrableOn)
        (((hspec.mem_energy j).1.integrable_norm_rpow
          (by norm_num) (by norm_num)).integrableOn.congr_fun (fun _ _ ↦ by simp) hΩ_meas)
        hΩ_meas fun x hx ↦ ?_
      simp only [g, indicator_of_mem hx, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (domainCutoff_nonneg Ω σ x), mul_pow]
      have h0 : 0 ≤ domainCutoff Ω σ x := domainCutoff_nonneg Ω σ x
      have h1 : domainCutoff Ω σ x ≤ 1 := domainCutoff_le_one Ω σ x
      have hsq1 : domainCutoff Ω σ x ^ 2 ≤ 1 := by nlinarith
      exact mul_le_of_le_one_left (sq_nonneg _) hsq1
    have hφ_norm : ∫ x in Ω, ‖φ j x‖ ^ 2 = 1 := by
      have h1 : ∫ x in Ω, ‖φ j x‖ ^ 2 = (⟪b j, b j⟫_ℂ).re := by
        rw [L2.inner_def, ← Complex.reCLM_apply,
          ← Complex.reCLM.integral_comp_comm (L2.integrable_inner (b j) (b j))]
        refine setIntegral_congr_ae hΩ_meas ?_
        filter_upwards [ae_imp_of_ae_restrict (hb j)] with x hbx hxΩ
        rw [← hbx hxΩ, Complex.reCLM_apply, inner_self_eq_norm_sq_to_K]
        norm_cast
      rw [h1, inner_self_eq_norm_sq_to_K, b.orthonormal.1 j]
      simp
    rw [hcompl, add_zero]
    exact hdom.trans_eq hφ_norm
  rw [h_eq_fn, integral_const_mul, hneg_ball]
  calc (2 * Real.pi) ^ (Module.finrank ℝ E : ℝ) * ∫ z in ball (0 : E) r, ‖bochnerFourier g z‖ ^ 2
      ≤ (2 * Real.pi) ^ (Module.finrank ℝ E : ℝ) * ∫ z : E, ‖bochnerFourier g z‖ ^ 2 :=
        mul_le_mul_of_nonneg_left
          (setIntegral_le_integral hg_hat_sq (.of_forall fun _ ↦ sq_nonneg _)) (by positivity)
    _ = (2 * Real.pi) ^ (Module.finrank ℝ E : ℝ) * ∫ x : E, ‖g x‖ ^ 2 := by
        rw [hg_int.integral_norm_sq_bochnerFourier_eq hg_mem]
    _ ≤ (2 * Real.pi) ^ (Module.finrank ℝ E : ℝ) * 1 := by gcongr
    _ = (2 * Real.pi) ^ (Module.finrank ℝ E : ℝ) := mul_one _

/-- Equation `eq:denominator-upper` of `arXiv:2603.14250v2`: exact ball-integrated $L^2(\Omega)$
mass of the projected plane-wave test function `projPlaneWave Ω φ σ k z` and its Kröger lower
bound. -/
theorem projPlaneWave_l2_norm_sq {Ω : Set E} (hΩ_meas : MeasurableSet Ω)
    (hΩ_fin : volume Ω ≠ ⊤) {s : ℝ} {lam : ℕ → ℝ} {φ : ℕ → E → ℂ}
    (hspec : IsFracLogDirichletSpectrum s Ω lam φ) (k : ℕ) {r σ : ℝ} (hr : 0 < r) :
    (∫ z in ball (0 : E) r, ∫ x in Ω, ‖projPlaneWave Ω φ σ k z x‖ ^ 2) =
      unitBallVolume E * r ^ (Module.finrank ℝ E : ℝ) *
        (∫ y in Ω, (domainCutoff Ω σ y) ^ 2) -
        ∑ j ∈ Finset.range k, ∫ z in ball (0 : E) r, ‖projCoeff Ω φ σ j z‖ ^ 2 ∧
      unitBallVolume E * r ^ (Module.finrank ℝ E : ℝ) *
        (∫ y in Ω, (domainCutoff Ω σ y) ^ 2) -
        (2 * Real.pi) ^ (Module.finrank ℝ E : ℝ) * (k : ℝ) ≤
      ∫ z in ball (0 : E) r, ∫ x in Ω, ‖projPlaneWave Ω φ σ k z x‖ ^ 2 := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by simpa [Measure.restrict_apply_univ] using hΩ_fin.lt_top⟩
  obtain ⟨b, hb⟩ := hspec.hilbertBasis
  have hBr_meas : MeasurableSet (ball (0 : E) r) := measurableSet_ball
  have hBr_fin : volume (ball (0 : E) r) ≠ ⊤ := measure_ball_lt_top.ne
  have hBr_vol : volume.real (ball (0 : E) r) =
      unitBallVolume E * r ^ (Module.finrank ℝ E : ℝ) := by
    by_cases hnt : Nontrivial E
    · have := hnt
      rw [unitBallVolume_def, measureReal_def, Measure.addHaar_ball volume (0 : E) hr.le,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le _), Real.rpow_natCast,
        ← measureReal_def, mul_comm]
    · rw [not_nontrivial_iff_subsingleton] at hnt
      have := hnt
      have hfin0 : Module.finrank ℝ E = 0 := Module.finrank_zero_of_subsingleton
      have hball_eq : ball (0 : E) r = ball (0 : E) 1 :=
        (Subsingleton.eq_univ_of_nonempty ⟨0, mem_ball_self hr⟩).trans
          (Subsingleton.eq_univ_of_nonempty ⟨0, mem_ball_self zero_lt_one⟩).symm
      simp [unitBallVolume_def, hfin0, hball_eq]
  have h_pt_z : ∀ z : E,
      ∫ x in Ω, ‖projPlaneWave Ω φ σ k z x‖ ^ 2 =
        (∫ y in Ω, (domainCutoff Ω σ y) ^ 2) -
          ∑ j ∈ Finset.range k, ‖projCoeff Ω φ σ j z‖ ^ 2 := by
    intro z
    have hv_mem : MemLp (planeWaveCutoff Ω σ z) 2 (volume.restrict Ω) := by
      have hw_cont : Continuous (domainCutoff Ω σ) :=
        lipschitzWith_stdCutoff.continuous.comp
          ((Metric.continuous_infDist_pt Ωᶜ).div_const σ)
      have h1_mem : MemLp (fun _ : E ↦ (1 : ℝ)) 2 (volume.restrict Ω) := memLp_const (1 : ℝ)
      refine h1_mem.mono' ?_ ?_
      · have hpw_eq : planeWaveCutoff Ω σ z = fun x : E ↦
            (domainCutoff Ω σ x : ℂ) * Complex.exp (-Complex.I * (⟪x, z⟫_ℝ : ℂ)) :=
          funext (planeWaveCutoff_def Ω σ z)
        rw [hpw_eq]
        exact ((Complex.continuous_ofReal.comp hw_cont).aestronglyMeasurable.mul
          (by fun_prop : Continuous fun x : E ↦
            Complex.exp (-Complex.I * (⟪x, z⟫_ℝ : ℂ))).aestronglyMeasurable).restrict
      · filter_upwards with x
        rw [planeWaveCutoff_def, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (domainCutoff_nonneg Ω σ x), Complex.norm_exp]
        have hre : (-Complex.I * (⟪x, z⟫_ℝ : ℂ)).re = 0 := by simp
        rw [hre, Real.exp_zero, mul_one]
        exact domainCutoff_le_one Ω σ x
    let vL2 : Lp ℂ 2 (volume.restrict Ω) := hv_mem.toLp (planeWaveCutoff Ω σ z)
    let pL2 : Lp ℂ 2 (volume.restrict Ω) :=
      ∑ j ∈ Finset.range k, projCoeff Ω φ σ j z • b j
    have ha_inner : ∀ j : ℕ, projCoeff Ω φ σ j z = ⟪b j, vL2⟫_ℂ := by
      intro j
      unfold projCoeff
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hb j, hv_mem.coeFn_toLp] with x hbx hvx
      rw [hbx, hvx, RCLike.inner_apply, mul_comm]
    have hp_orth : ⟪pL2, vL2 - pL2⟫_ℂ = 0 := by
      dsimp [pL2]
      rw [sum_inner]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [inner_smul_left, inner_sub_right, inner_sum]
      have h_sum_b : ∑ i ∈ Finset.range k, ⟪b j, projCoeff Ω φ σ i z • b i⟫_ℂ =
          projCoeff Ω φ σ j z := by
        simp only [inner_smul_right, orthonormal_iff_ite.mp b.orthonormal, mul_ite, mul_one,
          mul_zero, Finset.sum_ite_eq, hj, ↓reduceIte]
      rw [h_sum_b, ← ha_inner j, sub_self, mul_zero]
    have hp_orth2 : ⟪vL2 - pL2, pL2⟫_ℂ = 0 := by
      rw [← inner_conj_symm, hp_orth, map_zero]
    have hpyth : ‖vL2‖ ^ 2 = ‖vL2 - pL2‖ ^ 2 + ‖pL2‖ ^ 2 := by
      have h1 : ‖vL2‖ ^ 2 = (⟪pL2 + (vL2 - pL2), pL2 + (vL2 - pL2)⟫_ℂ).re := by
        rw [add_sub_cancel, ← RCLike.re_to_complex, inner_self_eq_norm_sq_to_K]
        norm_cast
      rw [h1, inner_add_left, inner_add_right, inner_add_right, hp_orth, hp_orth2,
        add_zero, zero_add, Complex.add_re, ← RCLike.re_to_complex, ← RCLike.re_to_complex,
        inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
      norm_cast
      ring
    have hv_norm : ‖vL2‖ ^ 2 = ∫ y in Ω, (domainCutoff Ω σ y) ^ 2 := by
      have hre : ‖vL2‖ ^ 2 = (⟪vL2, vL2⟫_ℂ).re := by
        rw [← RCLike.re_to_complex, inner_self_eq_norm_sq_to_K]
        norm_cast
      rw [hre, L2.inner_def, ← Complex.reCLM_apply,
        ← Complex.reCLM.integral_comp_comm (L2.integrable_inner vL2 vL2)]
      refine integral_congr_ae ?_
      filter_upwards [hv_mem.coeFn_toLp] with y hy
      rw [hy, Complex.reCLM_apply, inner_self_eq_norm_sq_to_K]
      norm_cast
      rw [planeWaveCutoff_def, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (domainCutoff_nonneg Ω σ y), Complex.norm_exp]
      have hre2 : (-Complex.I * (⟪y, z⟫_ℝ : ℂ)).re = 0 := by simp
      rw [hre2, Real.exp_zero, mul_one]
      norm_cast
    have hdiff_norm : ‖vL2 - pL2‖ ^ 2 = ∫ x in Ω, ‖projPlaneWave Ω φ σ k z x‖ ^ 2 := by
      have hre : ‖vL2 - pL2‖ ^ 2 = (⟪vL2 - pL2, vL2 - pL2⟫_ℂ).re := by
        rw [← RCLike.re_to_complex, inner_self_eq_norm_sq_to_K]
        norm_cast
      rw [hre, L2.inner_def, ← Complex.reCLM_apply,
        ← Complex.reCLM.integral_comp_comm (L2.integrable_inner (vL2 - pL2) (vL2 - pL2))]
      have h_coe_p : (⇑pL2 : E → ℂ) =ᵐ[volume.restrict Ω]
          fun x : E ↦ ∑ j ∈ Finset.range k, projCoeff Ω φ σ j z * φ j x := by
        dsimp [pL2]
        induction Finset.range k using Finset.induction_on with
        | empty =>
          filter_upwards [Lp.coeFn_zero ℂ 2 (volume.restrict Ω)] with x hx
          simp only [Finset.sum_empty]
          rw [hx]; simp
        | @insert m s hm ih =>
          filter_upwards [Lp.coeFn_add (projCoeff Ω φ σ m z • b m)
              (∑ j ∈ s, projCoeff Ω φ σ j z • b j),
            Lp.coeFn_smul (projCoeff Ω φ σ m z) (b m), hb m, ih] with x hadd hsmul hbm hsx
          rw [Finset.sum_insert hm, hadd, Pi.add_apply, hsmul, Pi.smul_apply, hbm, hsx,
            Finset.sum_insert hm, smul_eq_mul]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub vL2 pL2, hv_mem.coeFn_toLp, h_coe_p] with x hsub hvx hpx
      rw [hsub, Pi.sub_apply, hvx, hpx, Complex.reCLM_apply, inner_self_eq_norm_sq_to_K]
      norm_cast
    have hp_norm : ‖pL2‖ ^ 2 = ∑ j ∈ Finset.range k, ‖projCoeff Ω φ σ j z‖ ^ 2 := by
      dsimp [pL2]
      induction Finset.range k using Finset.induction_on with
      | empty => simp
      | @insert m s hm ih =>
        rw [Finset.sum_insert hm, Finset.sum_insert hm]
        have horth : ⟪projCoeff Ω φ σ m z • b m,
            ∑ j ∈ s, projCoeff Ω φ σ j z • b j⟫_ℂ = 0 := by
          rw [inner_sum]
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hne : m ≠ j := fun h_eq ↦ hm (h_eq ▸ hj)
          rw [inner_smul_left, inner_smul_right, b.orthonormal.2 hne, mul_zero, mul_zero]
        have horth2 : ⟪∑ j ∈ s, projCoeff Ω φ σ j z • b j,
            projCoeff Ω φ σ m z • b m⟫_ℂ = 0 := by
          rw [← inner_conj_symm, horth, map_zero]
        have h1 : ‖projCoeff Ω φ σ m z • b m + ∑ j ∈ s, projCoeff Ω φ σ j z • b j‖ ^ 2 =
            (⟪projCoeff Ω φ σ m z • b m + ∑ j ∈ s, projCoeff Ω φ σ j z • b j,
              projCoeff Ω φ σ m z • b m + ∑ j ∈ s, projCoeff Ω φ σ j z • b j⟫_ℂ).re := by
          rw [← RCLike.re_to_complex, inner_self_eq_norm_sq_to_K]; norm_cast
        rw [h1, inner_add_left, inner_add_right, inner_add_right, horth, horth2,
          add_zero, zero_add, Complex.add_re, ← RCLike.re_to_complex, ← RCLike.re_to_complex,
          inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
        norm_cast
        rw [norm_smul, mul_pow, b.orthonormal.1 m, one_pow, mul_one, ih]
    linarith
  have ha_sq_int : ∀ j : ℕ, IntegrableOn (fun z : E ↦ ‖projCoeff Ω φ σ j z‖ ^ 2)
      (ball (0 : E) r) volume := by
    intro j
    refine (integrableOn_const (C := volume.real Ω) hBr_fin).mono' ?_ ?_
    · exact ((projCoeff_measurable hΩ_meas hΩ_fin (fun i ↦ (hspec.mem_energy i).1)
        σ j).norm.pow_const 2).aestronglyMeasurable.restrict
    · filter_upwards [ae_restrict_mem hBr_meas] with z _
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact norm_projCoeff_sq_le_volume hΩ_meas hΩ_fin hspec σ j z
  have hsum_int_of : ∀ S : Finset ℕ,
      IntegrableOn (fun z : E ↦ ∑ j ∈ S, ‖projCoeff Ω φ σ j z‖ ^ 2)
        (ball (0 : E) r) volume := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert m s' hm ih =>
      have h1 : (fun z : E ↦ ∑ j ∈ insert m s', ‖projCoeff Ω φ σ j z‖ ^ 2) =
          fun z : E ↦ ‖projCoeff Ω φ σ m z‖ ^ 2 + ∑ j ∈ s', ‖projCoeff Ω φ σ j z‖ ^ 2 := by
        ext z; exact Finset.sum_insert hm
      rw [h1]
      exact (ha_sq_int m).add ih
  have hsum_int : IntegrableOn (fun z : E ↦ ∑ j ∈ Finset.range k, ‖projCoeff Ω φ σ j z‖ ^ 2)
      (ball (0 : E) r) volume := hsum_int_of (Finset.range k)
  have hsum_eval : ∫ z in ball (0 : E) r, ∑ j ∈ Finset.range k, ‖projCoeff Ω φ σ j z‖ ^ 2 =
      ∑ j ∈ Finset.range k, ∫ z in ball (0 : E) r, ‖projCoeff Ω φ σ j z‖ ^ 2 := by
    induction Finset.range k using Finset.induction_on with
    | empty => simp
    | @insert m s' hm ih =>
      have h1 : (fun z : E ↦ ∑ j ∈ insert m s', ‖projCoeff Ω φ σ j z‖ ^ 2) =
          fun z : E ↦ ‖projCoeff Ω φ σ m z‖ ^ 2 + ∑ j ∈ s', ‖projCoeff Ω φ σ j z‖ ^ 2 := by
        ext z; exact Finset.sum_insert hm
      rw [h1, integral_add (ha_sq_int m) (hsum_int_of s'), Finset.sum_insert hm, ih]
  have h_id : (∫ z in ball (0 : E) r, ∫ x in Ω, ‖projPlaneWave Ω φ σ k z x‖ ^ 2) =
      unitBallVolume E * r ^ (Module.finrank ℝ E : ℝ) *
        (∫ y in Ω, (domainCutoff Ω σ y) ^ 2) -
        ∑ j ∈ Finset.range k, ∫ z in ball (0 : E) r, ‖projCoeff Ω φ σ j z‖ ^ 2 := by
    rw [setIntegral_congr_fun hBr_meas fun z _ ↦ h_pt_z z,
      integral_sub (integrableOn_const hBr_fin) hsum_int,
      setIntegral_const, smul_eq_mul, hBr_vol, hsum_eval]
  refine ⟨h_id, ?_⟩
  rw [h_id]
  have hsum_le : ∑ j ∈ Finset.range k, ∫ z in ball (0 : E) r, ‖projCoeff Ω φ σ j z‖ ^ 2 ≤
      (2 * Real.pi) ^ (Module.finrank ℝ E : ℝ) * (k : ℝ) := by
    calc ∑ j ∈ Finset.range k, ∫ z in ball (0 : E) r, ‖projCoeff Ω φ σ j z‖ ^ 2
        ≤ ∑ _ ∈ Finset.range k, (2 * Real.pi) ^ (Module.finrank ℝ E : ℝ) :=
          Finset.sum_le_sum fun j _ ↦ integral_norm_projCoeff_sq_le hΩ_meas hΩ_fin hspec σ r j
      _ = (2 * Real.pi) ^ (Module.finrank ℝ E : ℝ) * (k : ℝ) := by
          simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
  linarith


end ProjectedPlaneWave

end Papers.arxiv_2603_14250
