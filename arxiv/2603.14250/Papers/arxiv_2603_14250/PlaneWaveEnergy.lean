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

public import Papers.arxiv_2603_14250.PlaneWaveProjection

/-!
# Ball-Integrated Energy Identity for Projected Plane-Wave Test Functions

This module formalizes Step 3 and equation `eq:numerator-upper` of Section 3 of
`arXiv:2603.14250v2`, expanding
$\int_{B_r} \mathrm{Re}\,\mathcal{E}_{s,\ln}(v_{\sigma,k}(z, \cdot), v_{\sigma,k}(z, \cdot))\,dz$
via Fourier orthogonality of the Dirichlet eigenfunctions.

## Main declarations

- `Papers.arxiv_2603_14250.projPlaneWave_energy_re`: equation `eq:numerator-upper`.

## Source correspondence

Corresponds to `arXiv:2603.14250v2` (`..._With_Numerical_Part_V2-26aout2026.tex`), Proof Step 3 and
`\label{eq:numerator-upper}` (`lines 1411–1500`).
-/

public section
noncomputable section

open Filter FractionalLogLaplacian MeasureTheory Metric Set
open scoped ENNReal FourierTransform InnerProductSpace NNReal Real Topology

namespace Papers.arxiv_2603_14250

section ProjectedPlaneWaveEnergy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma integrable_fracLogSymbol_mul_conj_mul {s : ℝ} (hs0 : 0 < s)
    (hmeas_sym : Measurable (fracLogSymbol s : E → ℝ)) {f g : E → ℂ}
    (hf_sym : Integrable (fun ξ : E ↦ fracLogSymbol s ξ * ‖f ξ‖ ^ 2) volume)
    (hg_sym : Integrable (fun ξ : E ↦ fracLogSymbol s ξ * ‖g ξ‖ ^ 2) volume)
    (hf2 : Integrable (fun ξ : E ↦ ‖f ξ‖ ^ 2) volume)
    (hg2 : Integrable (fun ξ : E ↦ ‖g ξ‖ ^ 2) volume)
    (hf_meas : AEStronglyMeasurable f volume)
    (hg_meas : AEStronglyMeasurable g volume) :
    Integrable (fun ξ : E ↦
      (fracLogSymbol s ξ : ℂ) * starRingEnd ℂ (f ξ) * g ξ) volume := by
  let c₀ : ℝ := 1 / (s * Real.exp 1)
  have hdom : Integrable (fun ξ : E ↦
      (fracLogSymbol s ξ * ‖f ξ‖ ^ 2 + fracLogSymbol s ξ * ‖g ξ‖ ^ 2) +
        (2 * c₀) * (‖f ξ‖ ^ 2 + ‖g ξ‖ ^ 2)) volume :=
    ((hf_sym.add hg_sym).add ((hf2.add hg2).const_mul (2 * c₀))).congr (.of_forall fun _ ↦ rfl)
  refine hdom.mono' ?_ ?_
  · exact ((Complex.continuous_ofReal.measurable.comp hmeas_sym).aestronglyMeasurable.mul
      hf_meas.star).mul hg_meas
  · filter_upwards with ξ
    have hw0 : 0 ≤ fracLogSymbol s ξ + c₀ := by
      dsimp [c₀]; linarith [neg_inv_mul_exp_le_fracLogSymbol hs0 ξ]
    have hc0 : 0 ≤ c₀ := by dsimp [c₀]; positivity
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, RCLike.norm_conj]
    have habs : |fracLogSymbol s ξ| ≤ (fracLogSymbol s ξ + c₀) + c₀ := by
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    have hfg : ‖f ξ‖ * ‖g ξ‖ ≤ ‖f ξ‖ ^ 2 + ‖g ξ‖ ^ 2 := by
      nlinarith [sq_nonneg (‖f ξ‖ - ‖g ξ‖)]
    calc |fracLogSymbol s ξ| * ‖f ξ‖ * ‖g ξ‖
        = |fracLogSymbol s ξ| * (‖f ξ‖ * ‖g ξ‖) := by ring
      _ ≤ ((fracLogSymbol s ξ + c₀) + c₀) * (‖f ξ‖ ^ 2 + ‖g ξ‖ ^ 2) := by gcongr
      _ = (fracLogSymbol s ξ * ‖f ξ‖ ^ 2 + fracLogSymbol s ξ * ‖g ξ‖ ^ 2) +
            (2 * c₀) * (‖f ξ‖ ^ 2 + ‖g ξ‖ ^ 2) := by ring

/-- Pointwise fractional-logarithmic energy identity for the projected plane-wave test function
`projPlaneWave Ω φ σ k z`. -/
theorem re_fracLogEnergyForm_projPlaneWave {Ω : Set E} (hΩ_meas : MeasurableSet Ω)
    (hΩ_fin : volume Ω ≠ ⊤) {s : ℝ} (hs0 : 0 < s)
    (hmeas_sym : Measurable (fracLogSymbol s : E → ℝ)) {lam : ℕ → ℝ} {φ : ℕ → E → ℂ}
    (hspec : IsFracLogDirichletSpectrum s Ω lam φ) (k : ℕ) {σ : ℝ}
    (hv_energy : ∀ z : E, MemFracLogEnergy s (planeWaveCutoff Ω σ z)) (z : E) :
    (fracLogEnergyForm s (projPlaneWave Ω φ σ k z) (projPlaneWave Ω φ σ k z)).re =
      (∫ ξ : E, fracLogSymbol s ξ * ‖bochnerFourier (planeWaveCutoff Ω σ z) ξ‖ ^ 2) -
        ∑ j ∈ Finset.range k, lam j * ‖projCoeff Ω φ σ j z‖ ^ 2 := by
  have hv_int : Integrable (planeWaveCutoff Ω σ z) volume :=
    integrable_of_supp_ae hΩ_meas hΩ_fin
      (.of_forall fun x hx ↦ by
        rw [planeWaveCutoff_def]; simp [domainCutoff_eq_zero_of_notMem σ hx])
      (hv_energy z).1
  have hφ_int : ∀ j, Integrable (φ j) volume := fun j ↦
    integrable_of_supp_ae hΩ_meas hΩ_fin (hspec.supp_ae j) (hspec.mem_energy j).1
  obtain ⟨b, hb⟩ := hspec.hilbertBasis
  let c₀ : ℝ := 1 / (s * Real.exp 1)
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
  rw [re_fracLogEnergyForm_self]
  let vz : E → ℂ := planeWaveCutoff Ω σ z
  let az : ℕ → ℂ := fun j ↦ projCoeff Ω φ σ j z
  let Sz : E → ℂ := fun ξ ↦ ∑ j ∈ Finset.range k, az j * bochnerFourier (φ j) ξ
  have hvzk_hat : ∀ ξ : E, bochnerFourier (projPlaneWave Ω φ σ k z) ξ =
      bochnerFourier vz ξ - Sz ξ := by
    intro ξ
    have hpw_eq : projPlaneWave Ω φ σ k z =
        fun x : E ↦ vz x - ∑ j ∈ Finset.range k, az j * φ j x :=
      funext (projPlaneWave_def Ω φ σ k z)
    rw [hpw_eq]
    exact bochnerFourier_sub_sum az vz φ hv_int hφ_int ξ
  have h_abs_sym : ∀ ξ : E, |fracLogSymbol s ξ| ≤ fracLogSymbol s ξ + 2 * c₀ := fun ξ ↦ by
    have h1 := neg_inv_mul_exp_le_fracLogSymbol hs0 ξ
    dsimp [c₀] at h1 ⊢
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  have hφ_hat_mem : ∀ j, MemLp (bochnerFourier (φ j)) 2 volume := fun j ↦
    (hφ_int j).memLp_bochnerFourier_two (hspec.mem_energy j).1
  have hv_hat_mem : MemLp (bochnerFourier vz) 2 volume :=
    hv_int.memLp_bochnerFourier_two (hv_energy z).1
  have hv_sq_int : Integrable (fun ξ : E ↦ ‖bochnerFourier vz ξ‖ ^ 2) volume := by
    simpa using hv_hat_mem.integrable_norm_rpow (by norm_num) (by norm_num)
  have hφ_sq_int : ∀ j : ℕ, Integrable (fun ξ : E ↦ ‖bochnerFourier (φ j) ξ‖ ^ 2) volume :=
    fun j ↦ by simpa using (hφ_hat_mem j).integrable_norm_rpow (by norm_num) (by norm_num)
  have hSz_norm_sq_le : ∀ ξ : E, ‖Sz ξ‖ ^ 2 ≤
      (k : ℝ) * ∑ j ∈ Finset.range k, ‖az j * bochnerFourier (φ j) ξ‖ ^ 2 := by
    intro ξ
    have h_real_sq : ∀ S : Finset ℕ, (∑ j ∈ S, ‖az j * bochnerFourier (φ j) ξ‖) ^ 2 ≤
        (S.card : ℝ) * ∑ j ∈ S, ‖az j * bochnerFourier (φ j) ξ‖ ^ 2 := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert m s' hm ih =>
        rw [Finset.sum_insert hm, Finset.sum_insert hm, Finset.card_insert_of_notMem hm]
        push_cast
        have hcross : 2 * ‖az m * bochnerFourier (φ m) ξ‖ *
            (∑ j ∈ s', ‖az j * bochnerFourier (φ j) ξ‖) ≤
            (s'.card : ℝ) * ‖az m * bochnerFourier (φ m) ξ‖ ^ 2 +
              ∑ j ∈ s', ‖az j * bochnerFourier (φ j) ξ‖ ^ 2 := by
          rw [Finset.mul_sum]
          calc ∑ j ∈ s', 2 * ‖az m * bochnerFourier (φ m) ξ‖ *
                ‖az j * bochnerFourier (φ j) ξ‖
              ≤ ∑ j ∈ s', (‖az m * bochnerFourier (φ m) ξ‖ ^ 2 +
                  ‖az j * bochnerFourier (φ j) ξ‖ ^ 2) :=
                Finset.sum_le_sum fun j _ ↦ by
                  nlinarith [sq_nonneg (‖az m * bochnerFourier (φ m) ξ‖ -
                    ‖az j * bochnerFourier (φ j) ξ‖)]
            _ = (s'.card : ℝ) * ‖az m * bochnerFourier (φ m) ξ‖ ^ 2 +
                  ∑ j ∈ s', ‖az j * bochnerFourier (φ j) ξ‖ ^ 2 := by
                rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        nlinarith [sq_nonneg ‖az m * bochnerFourier (φ m) ξ‖,
          Finset.sum_nonneg fun j (_ : j ∈ s') ↦ sq_nonneg ‖az j * bochnerFourier (φ j) ξ‖]
    calc ‖Sz ξ‖ ^ 2
        ≤ (∑ j ∈ Finset.range k, ‖az j * bochnerFourier (φ j) ξ‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ ((Finset.range k).card : ℝ) *
            ∑ j ∈ Finset.range k, ‖az j * bochnerFourier (φ j) ξ‖ ^ 2 := h_real_sq _
      _ = (k : ℝ) * ∑ j ∈ Finset.range k, ‖az j * bochnerFourier (φ j) ξ‖ ^ 2 := by
          rw [Finset.card_range]
  have hSz_aemeas : AEStronglyMeasurable Sz volume := by
    unfold Sz
    induction Finset.range k using Finset.induction_on with
    | empty => simp [aestronglyMeasurable_const]
    | @insert m s' hm ih =>
      have h1 : (fun ξ : E ↦ ∑ j ∈ insert m s', az j * bochnerFourier (φ j) ξ) =
          fun ξ : E ↦ az m * bochnerFourier (φ m) ξ + ∑ j ∈ s', az j * bochnerFourier (φ j) ξ := by
        ext ξ; exact Finset.sum_insert hm
      rw [h1]
      exact ((hφ_hat_mem m).aestronglyMeasurable.const_mul _).add ih
  have h_abs_Sz_int : Integrable (fun ξ : E ↦ |fracLogSymbol s ξ| * ‖Sz ξ‖ ^ 2) volume := by
    have h_bound : ∀ ξ : E, |fracLogSymbol s ξ| * ‖Sz ξ‖ ^ 2 ≤
        (k : ℝ) * ∑ j ∈ Finset.range k,
          ‖az j‖ ^ 2 * ((fracLogSymbol s ξ + 2 * c₀) * ‖bochnerFourier (φ j) ξ‖ ^ 2) := by
      intro ξ
      have h1 := hSz_norm_sq_le ξ
      have hsym := h_abs_sym ξ
      have hsym_nn : 0 ≤ fracLogSymbol s ξ + 2 * c₀ := (abs_nonneg _).trans hsym
      calc |fracLogSymbol s ξ| * ‖Sz ξ‖ ^ 2
          ≤ (fracLogSymbol s ξ + 2 * c₀) * ‖Sz ξ‖ ^ 2 := by gcongr
        _ ≤ (fracLogSymbol s ξ + 2 * c₀) *
              ((k : ℝ) * ∑ j ∈ Finset.range k, ‖az j * bochnerFourier (φ j) ξ‖ ^ 2) :=
            mul_le_mul_of_nonneg_left h1 hsym_nn
        _ = (k : ℝ) * ∑ j ∈ Finset.range k,
              ‖az j‖ ^ 2 * ((fracLogSymbol s ξ + 2 * c₀) * ‖bochnerFourier (φ j) ξ‖ ^ 2) := by
            rw [← mul_assoc, mul_comm (fracLogSymbol s ξ + 2 * c₀), mul_assoc, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [norm_mul, mul_pow]
            ring
    have hsum_dom : Integrable (fun ξ : E ↦ (k : ℝ) * ∑ j ∈ Finset.range k,
        ‖az j‖ ^ 2 * ((fracLogSymbol s ξ + 2 * c₀) * ‖bochnerFourier (φ j) ξ‖ ^ 2)) volume := by
      refine Integrable.const_mul ?_ (k : ℝ)
      induction Finset.range k using Finset.induction_on with
      | empty => simp
      | @insert m s' hm ih =>
        have h_eq : (fun ξ : E ↦ ∑ j ∈ insert m s',
            ‖az j‖ ^ 2 * ((fracLogSymbol s ξ + 2 * c₀) * ‖bochnerFourier (φ j) ξ‖ ^ 2)) =
            fun ξ : E ↦ ‖az m‖ ^ 2 * ((fracLogSymbol s ξ + 2 * c₀) *
              ‖bochnerFourier (φ m) ξ‖ ^ 2) +
              ∑ j ∈ s', ‖az j‖ ^ 2 * ((fracLogSymbol s ξ + 2 * c₀) *
                ‖bochnerFourier (φ j) ξ‖ ^ 2) := by
          ext ξ; exact Finset.sum_insert hm
        rw [h_eq]
        have hm_int : Integrable (fun ξ : E ↦
            (fracLogSymbol s ξ + 2 * c₀) * ‖bochnerFourier (φ m) ξ‖ ^ 2) volume := by
          have h_eq2 : (fun ξ : E ↦ (fracLogSymbol s ξ + 2 * c₀) *
              ‖bochnerFourier (φ m) ξ‖ ^ 2) =
              fun ξ : E ↦ fracLogSymbol s ξ * ‖bochnerFourier (φ m) ξ‖ ^ 2 +
                (2 * c₀) * ‖bochnerFourier (φ m) ξ‖ ^ 2 := by
            ext ξ; ring
          rw [h_eq2]
          exact (hspec.mem_energy m).2.add ((hφ_sq_int m).const_mul _)
        exact (hm_int.const_mul _).add ih
    refine hsum_dom.mono' ?_ ?_
    · exact (hmeas_sym.norm.aestronglyMeasurable.mul (hSz_aemeas.norm.pow 2))
    · filter_upwards with ξ
      rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _))]
      exact h_bound ξ
  have h_Sz_int : Integrable (fun ξ : E ↦ fracLogSymbol s ξ * ‖Sz ξ‖ ^ 2) volume := by
    refine h_abs_Sz_int.mono' ?_ ?_
    · exact (hmeas_sym.aestronglyMeasurable.mul (hSz_aemeas.norm.pow 2))
    · filter_upwards with ξ
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (‖Sz ξ‖))]
  have hSz_sq_int : Integrable (fun ξ : E ↦ ‖Sz ξ‖ ^ 2) volume := by
    have hsum_dom : Integrable (fun ξ : E ↦ (k : ℝ) * ∑ j ∈ Finset.range k,
        ‖az j‖ ^ 2 * ‖bochnerFourier (φ j) ξ‖ ^ 2) volume := by
      refine Integrable.const_mul ?_ (k : ℝ)
      induction Finset.range k using Finset.induction_on with
      | empty => simp
      | @insert m s' hm ih =>
        have h_eq : (fun ξ : E ↦ ∑ j ∈ insert m s', ‖az j‖ ^ 2 * ‖bochnerFourier (φ j) ξ‖ ^ 2) =
            fun ξ : E ↦ ‖az m‖ ^ 2 * ‖bochnerFourier (φ m) ξ‖ ^ 2 +
              ∑ j ∈ s', ‖az j‖ ^ 2 * ‖bochnerFourier (φ j) ξ‖ ^ 2 := by
          ext ξ; exact Finset.sum_insert hm
        rw [h_eq]
        exact ((hφ_sq_int m).const_mul _).add ih
    refine hsum_dom.mono' (hSz_aemeas.norm.pow 2) ?_
    filter_upwards with ξ
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    calc ‖Sz ξ‖ ^ 2
        ≤ (k : ℝ) * ∑ j ∈ Finset.range k, ‖az j * bochnerFourier (φ j) ξ‖ ^ 2 :=
          hSz_norm_sq_le ξ
      _ = (k : ℝ) * ∑ j ∈ Finset.range k, ‖az j‖ ^ 2 * ‖bochnerFourier (φ j) ξ‖ ^ 2 := by
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [norm_mul, mul_pow]
  have h_cross_Sz : (∫ ξ : E, (fracLogSymbol s ξ : ℂ) * starRingEnd ℂ (Sz ξ) *
      bochnerFourier vz ξ) =
      ∑ j ∈ Finset.range k, (lam j : ℂ) * ((‖az j‖ ^ 2 : ℝ) : ℂ) := by
    have h_eq : (fun ξ : E ↦ (fracLogSymbol s ξ : ℂ) * starRingEnd ℂ (Sz ξ) *
        bochnerFourier vz ξ) =
        fun ξ : E ↦ ∑ j ∈ Finset.range k,
          starRingEnd ℂ (az j) * ((fracLogSymbol s ξ : ℂ) *
            starRingEnd ℂ (bochnerFourier (φ j) ξ) * bochnerFourier vz ξ) := by
      ext ξ
      dsimp [Sz]
      rw [map_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_mul]
      ring
    have h_cross_sum_int : ∀ S : Finset ℕ,
        Integrable (fun ξ : E ↦ ∑ j ∈ S, starRingEnd ℂ (az j) *
          ((fracLogSymbol s ξ : ℂ) * starRingEnd ℂ (bochnerFourier (φ j) ξ) *
            bochnerFourier vz ξ)) volume := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert m' S' hm' ih' =>
        have h2 : (fun ξ : E ↦ ∑ j ∈ insert m' S', starRingEnd ℂ (az j) *
            ((fracLogSymbol s ξ : ℂ) * starRingEnd ℂ (bochnerFourier (φ j) ξ) *
              bochnerFourier vz ξ)) =
            fun ξ : E ↦ starRingEnd ℂ (az m') *
              ((fracLogSymbol s ξ : ℂ) * starRingEnd ℂ (bochnerFourier (φ m') ξ) *
                bochnerFourier vz ξ) +
              ∑ j ∈ S', starRingEnd ℂ (az j) *
                ((fracLogSymbol s ξ : ℂ) * starRingEnd ℂ (bochnerFourier (φ j) ξ) *
                  bochnerFourier vz ξ) := by
          ext ξ; exact Finset.sum_insert hm'
        rw [h2]
        exact ((integrable_fracLogSymbol_mul_conj_mul hs0 hmeas_sym
          (hspec.mem_energy m').2 (hv_energy z).2 (hφ_sq_int m') hv_sq_int
          (hφ_hat_mem m').aestronglyMeasurable hv_hat_mem.aestronglyMeasurable).const_mul
          (starRingEnd ℂ (az m'))).add ih'
    have h_swap : ∀ s' : Finset ℕ,
        ∫ ξ : E, ∑ j ∈ s', starRingEnd ℂ (az j) *
          ((fracLogSymbol s ξ : ℂ) * starRingEnd ℂ (bochnerFourier (φ j) ξ) *
            bochnerFourier vz ξ) =
        ∑ j ∈ s', starRingEnd ℂ (az j) *
          ∫ ξ : E, (fracLogSymbol s ξ : ℂ) * starRingEnd ℂ (bochnerFourier (φ j) ξ) *
            bochnerFourier vz ξ := by
      intro s'
      induction s' using Finset.induction_on with
      | empty => simp
      | @insert m s'' hm ih =>
        have h1 : (fun ξ : E ↦ ∑ j ∈ insert m s'', starRingEnd ℂ (az j) *
            ((fracLogSymbol s ξ : ℂ) * starRingEnd ℂ (bochnerFourier (φ j) ξ) *
              bochnerFourier vz ξ)) =
            fun ξ : E ↦ starRingEnd ℂ (az m) *
              ((fracLogSymbol s ξ : ℂ) * starRingEnd ℂ (bochnerFourier (φ m) ξ) *
                bochnerFourier vz ξ) +
              ∑ j ∈ s'', starRingEnd ℂ (az j) *
                ((fracLogSymbol s ξ : ℂ) * starRingEnd ℂ (bochnerFourier (φ j) ξ) *
                  bochnerFourier vz ξ) := by
          ext ξ; exact Finset.sum_insert hm
        have hm_int := (integrable_fracLogSymbol_mul_conj_mul hs0 hmeas_sym
          (hspec.mem_energy m).2 (hv_energy z).2 (hφ_sq_int m) hv_sq_int
          (hφ_hat_mem m).aestronglyMeasurable hv_hat_mem.aestronglyMeasurable).const_mul
          (starRingEnd ℂ (az m))
        rw [h1, integral_add hm_int (h_cross_sum_int s''), integral_const_mul, ih,
          Finset.sum_insert hm]
    rw [h_eq, h_swap (Finset.range k)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← fracLogEnergyForm_def,
      hspec.weak_eigen j vz (.of_forall fun x hx ↦ by
        dsimp [vz]; rw [planeWaveCutoff_def]; simp [domainCutoff_eq_zero_of_notMem σ hx])
        (hv_energy z)]
    have haz : ∫ x in Ω, starRingEnd ℂ (φ j x) * vz x = az j :=
      (projCoeff_def Ω φ σ j z).symm
    rw [haz, ← mul_assoc, mul_comm (starRingEnd ℂ (az j)), mul_assoc,
      mul_comm (starRingEnd ℂ (az j)), Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h_diag_Sz : ∫ ξ : E, fracLogSymbol s ξ * ‖Sz ξ‖ ^ 2 =
      ∑ j ∈ Finset.range k, lam j * ‖az j‖ ^ 2 := by
    have hC : (((∫ ξ : E, fracLogSymbol s ξ * ‖Sz ξ‖ ^ 2) : ℝ) : ℂ) =
        ∫ ξ : E, ((fracLogSymbol s ξ * ‖Sz ξ‖ ^ 2 : ℝ) : ℂ) := (integral_ofReal).symm
    have h_eq : (fun ξ : E ↦ ((fracLogSymbol s ξ * ‖Sz ξ‖ ^ 2 : ℝ) : ℂ)) =
        fun ξ : E ↦ ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k,
          starRingEnd ℂ (az i) * az j *
            ((fracLogSymbol s ξ : ℂ) * starRingEnd ℂ (bochnerFourier (φ i) ξ) *
              bochnerFourier (φ j) ξ) := by
      ext ξ
      rw [Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq,
        ← Complex.mul_conj, mul_comm (Sz ξ)]
      dsimp [Sz]
      rw [map_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_mul]
      ring
    have h_int_pair : ∀ (i j : ℕ), Integrable (fun ξ : E ↦ starRingEnd ℂ (az i) * az j *
        ((fracLogSymbol s ξ : ℂ) * starRingEnd ℂ (bochnerFourier (φ i) ξ) *
          bochnerFourier (φ j) ξ)) volume := fun i j ↦
      (integrable_fracLogSymbol_mul_conj_mul hs0 hmeas_sym
        (hspec.mem_energy i).2 (hspec.mem_energy j).2 (hφ_sq_int i) (hφ_sq_int j)
        (hφ_hat_mem i).aestronglyMeasurable (hφ_hat_mem j).aestronglyMeasurable).const_mul _
    have h_int_inner : ∀ (i : ℕ) (s' : Finset ℕ),
        Integrable (fun ξ : E ↦ ∑ j ∈ s', starRingEnd ℂ (az i) * az j *
          ((fracLogSymbol s ξ : ℂ) * starRingEnd ℂ (bochnerFourier (φ i) ξ) *
            bochnerFourier (φ j) ξ)) volume := by
      intro i s'
      induction s' using Finset.induction_on with
      | empty => simp
      | @insert m s'' hm ih =>
        have h1 : (fun ξ : E ↦ ∑ j ∈ insert m s'', starRingEnd ℂ (az i) * az j *
            ((fracLogSymbol s ξ : ℂ) * starRingEnd ℂ (bochnerFourier (φ i) ξ) *
              bochnerFourier (φ j) ξ)) =
            fun ξ : E ↦ starRingEnd ℂ (az i) * az m *
              ((fracLogSymbol s ξ : ℂ) * starRingEnd ℂ (bochnerFourier (φ i) ξ) *
                bochnerFourier (φ m) ξ) +
              ∑ j ∈ s'', starRingEnd ℂ (az i) * az j *
                ((fracLogSymbol s ξ : ℂ) * starRingEnd ℂ (bochnerFourier (φ i) ξ) *
                  bochnerFourier (φ j) ξ) := by
          ext ξ; exact Finset.sum_insert hm
        rw [h1]
        exact (h_int_pair i m).add ih
    have h_int_outer : ∀ S : Finset ℕ,
        Integrable (fun ξ : E ↦ ∑ i ∈ S, ∑ j ∈ Finset.range k, starRingEnd ℂ (az i) * az j *
          ((fracLogSymbol s ξ : ℂ) * starRingEnd ℂ (bochnerFourier (φ i) ξ) *
            bochnerFourier (φ j) ξ)) volume := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert m' S' hm' ih' =>
        have h2 : (fun ξ : E ↦ ∑ i ∈ insert m' S', ∑ j ∈ Finset.range k,
            starRingEnd ℂ (az i) * az j *
              ((fracLogSymbol s ξ : ℂ) * starRingEnd ℂ (bochnerFourier (φ i) ξ) *
                bochnerFourier (φ j) ξ)) =
            fun ξ : E ↦ (∑ j ∈ Finset.range k, starRingEnd ℂ (az m') * az j *
              ((fracLogSymbol s ξ : ℂ) * starRingEnd ℂ (bochnerFourier (φ m') ξ) *
                bochnerFourier (φ j) ξ)) +
              ∑ i ∈ S', ∑ j ∈ Finset.range k, starRingEnd ℂ (az i) * az j *
                ((fracLogSymbol s ξ : ℂ) * starRingEnd ℂ (bochnerFourier (φ i) ξ) *
                  bochnerFourier (φ j) ξ) := by
          ext ξ; exact Finset.sum_insert hm'
        rw [h2]
        exact (h_int_inner m' (Finset.range k)).add ih'
    have h_swap_outer : ∀ s' : Finset ℕ,
        ∫ ξ : E, ∑ i ∈ s', ∑ j ∈ Finset.range k, starRingEnd ℂ (az i) * az j *
          ((fracLogSymbol s ξ : ℂ) * starRingEnd ℂ (bochnerFourier (φ i) ξ) *
            bochnerFourier (φ j) ξ) =
        ∑ i ∈ s', ∫ ξ : E, ∑ j ∈ Finset.range k, starRingEnd ℂ (az i) * az j *
          ((fracLogSymbol s ξ : ℂ) * starRingEnd ℂ (bochnerFourier (φ i) ξ) *
            bochnerFourier (φ j) ξ) := by
      intro s'
      induction s' using Finset.induction_on with
      | empty => simp
      | @insert m s'' hm ih =>
        have h1 : (fun ξ : E ↦ ∑ i ∈ insert m s'', ∑ j ∈ Finset.range k,
            starRingEnd ℂ (az i) * az j *
              ((fracLogSymbol s ξ : ℂ) * starRingEnd ℂ (bochnerFourier (φ i) ξ) *
                bochnerFourier (φ j) ξ)) =
            fun ξ : E ↦ (∑ j ∈ Finset.range k, starRingEnd ℂ (az m) * az j *
              ((fracLogSymbol s ξ : ℂ) * starRingEnd ℂ (bochnerFourier (φ m) ξ) *
                bochnerFourier (φ j) ξ)) +
              ∑ i ∈ s'', ∑ j ∈ Finset.range k, starRingEnd ℂ (az i) * az j *
                ((fracLogSymbol s ξ : ℂ) * starRingEnd ℂ (bochnerFourier (φ i) ξ) *
                  bochnerFourier (φ j) ξ) := by
          ext ξ; exact Finset.sum_insert hm
        rw [h1, integral_add (h_int_inner m (Finset.range k)) (h_int_outer s''), ih,
          Finset.sum_insert hm]
    have h_swap_inner : ∀ (i : ℕ) (s' : Finset ℕ),
        ∫ ξ : E, ∑ j ∈ s', starRingEnd ℂ (az i) * az j *
          ((fracLogSymbol s ξ : ℂ) * starRingEnd ℂ (bochnerFourier (φ i) ξ) *
            bochnerFourier (φ j) ξ) =
        ∑ j ∈ s', starRingEnd ℂ (az i) * az j *
          ∫ ξ : E, (fracLogSymbol s ξ : ℂ) * starRingEnd ℂ (bochnerFourier (φ i) ξ) *
            bochnerFourier (φ j) ξ := by
      intro i s'
      induction s' using Finset.induction_on with
      | empty => simp
      | @insert m s'' hm ih =>
        have h1 : (fun ξ : E ↦ ∑ j ∈ insert m s'', starRingEnd ℂ (az i) * az j *
            ((fracLogSymbol s ξ : ℂ) * starRingEnd ℂ (bochnerFourier (φ i) ξ) *
              bochnerFourier (φ j) ξ)) =
            fun ξ : E ↦ starRingEnd ℂ (az i) * az m *
              ((fracLogSymbol s ξ : ℂ) * starRingEnd ℂ (bochnerFourier (φ i) ξ) *
                bochnerFourier (φ m) ξ) +
              ∑ j ∈ s'', starRingEnd ℂ (az i) * az j *
                ((fracLogSymbol s ξ : ℂ) * starRingEnd ℂ (bochnerFourier (φ i) ξ) *
                  bochnerFourier (φ j) ξ) := by
          ext ξ; exact Finset.sum_insert hm
        rw [h1, integral_add (h_int_pair i m) (h_int_inner i s''), integral_const_mul, ih,
          Finset.sum_insert hm]
    have h_orth_form : ∀ i j : ℕ,
        ∫ ξ : E, (fracLogSymbol s ξ : ℂ) * starRingEnd ℂ (bochnerFourier (φ i) ξ) *
          bochnerFourier (φ j) ξ = if i = j then (lam i : ℂ) else 0 := by
      intro i j
      rw [← fracLogEnergyForm_def, hspec.weak_eigen i (φ j) (hspec.supp_ae j)
        (hspec.mem_energy j)]
      have h_pair_Ω : ∫ x in Ω, starRingEnd ℂ (φ i x) * φ j x = if i = j then 1 else 0 := by
        have h_in : ∫ x in Ω, starRingEnd ℂ (φ i x) * φ j x = ⟪b i, b j⟫_ℂ := by
          rw [L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [hb i, hb j] with x hbi hbj
          rw [hbi, hbj, RCLike.inner_apply, mul_comm]
        rw [h_in, orthonormal_iff_ite.mp b.orthonormal i j]
      rw [h_pair_Ω]
      split_ifs <;> simp
    have h_eval_C : (((∫ ξ : E, fracLogSymbol s ξ * ‖Sz ξ‖ ^ 2) : ℝ) : ℂ) =
        ∑ j ∈ Finset.range k, ((lam j * ‖az j‖ ^ 2 : ℝ) : ℂ) := by
      rw [hC, h_eq, h_swap_outer (Finset.range k)]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [h_swap_inner i (Finset.range k)]
      simp only [h_orth_form, mul_ite, mul_zero, Finset.sum_ite_eq, hi, ↓reduceIte]
      rw [Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq,
        ← Complex.mul_conj, mul_comm (az i)]
      ring
    exact Complex.ofReal_injective (by simpa [Complex.ofReal_sum] using h_eval_C)
  have h_cross_int_Sz : Integrable (fun ξ : E ↦
      (fracLogSymbol s ξ : ℂ) * starRingEnd ℂ (Sz ξ) * bochnerFourier vz ξ) volume :=
    integrable_fracLogSymbol_mul_conj_mul hs0 hmeas_sym h_Sz_int (hv_energy z).2
      hSz_sq_int hv_sq_int hSz_aemeas hv_hat_mem.aestronglyMeasurable
  have h_pt : ∀ ξ : E, fracLogSymbol s ξ * ‖bochnerFourier (projPlaneWave Ω φ σ k z) ξ‖ ^ 2 =
      (fracLogSymbol s ξ * ‖bochnerFourier vz ξ‖ ^ 2 -
        2 * Complex.reCLM ((fracLogSymbol s ξ : ℂ) * starRingEnd ℂ (Sz ξ) *
          bochnerFourier vz ξ)) +
        fracLogSymbol s ξ * ‖Sz ξ‖ ^ 2 := by
    intro ξ
    rw [hvzk_hat ξ, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_sub]
    have hre_id : Complex.reCLM ((fracLogSymbol s ξ : ℂ) * starRingEnd ℂ (Sz ξ) *
        bochnerFourier vz ξ) =
        fracLogSymbol s ξ * (bochnerFourier vz ξ * starRingEnd ℂ (Sz ξ)).re := by
      have : (fracLogSymbol s ξ : ℂ) * starRingEnd ℂ (Sz ξ) * bochnerFourier vz ξ =
          (fracLogSymbol s ξ : ℂ) * (bochnerFourier vz ξ * starRingEnd ℂ (Sz ξ)) := by ring
      rw [Complex.reCLM_apply, this, Complex.re_ofReal_mul]
    rw [hre_id]
    ring
  have h_eq_fn : (fun ξ : E ↦ fracLogSymbol s ξ *
      ‖bochnerFourier (projPlaneWave Ω φ σ k z) ξ‖ ^ 2) =
      fun ξ : E ↦ (fracLogSymbol s ξ * ‖bochnerFourier vz ξ‖ ^ 2 -
        2 * Complex.reCLM ((fracLogSymbol s ξ : ℂ) * starRingEnd ℂ (Sz ξ) *
          bochnerFourier vz ξ)) +
        fracLogSymbol s ξ * ‖Sz ξ‖ ^ 2 := funext h_pt
  have h_sub_int : Integrable (fun ξ : E ↦ fracLogSymbol s ξ * ‖bochnerFourier vz ξ‖ ^ 2 -
      2 * Complex.reCLM ((fracLogSymbol s ξ : ℂ) * starRingEnd ℂ (Sz ξ) *
        bochnerFourier vz ξ)) volume :=
    ((hv_energy z).2.sub ((Complex.reCLM.integrable_comp h_cross_int_Sz).const_mul 2)).congr
      (.of_forall fun _ ↦ rfl)
  rw [h_eq_fn, integral_add h_sub_int h_Sz_int,
    integral_sub (hv_energy z).2 ((Complex.reCLM.integrable_comp h_cross_int_Sz).const_mul 2),
    integral_const_mul, Complex.reCLM.integral_comp_comm h_cross_int_Sz,
    h_cross_Sz, h_diag_Sz]
  have h_re_sum : (∑ j ∈ Finset.range k, (lam j : ℂ) * ((‖az j‖ ^ 2 : ℝ) : ℂ)).re =
      ∑ j ∈ Finset.range k, lam j * ‖az j‖ ^ 2 := by
    have : (∑ j ∈ Finset.range k, (lam j : ℂ) * ((‖az j‖ ^ 2 : ℝ) : ℂ)) =
        ((∑ j ∈ Finset.range k, lam j * ‖az j‖ ^ 2 : ℝ) : ℂ) := by
      simp [Complex.ofReal_sum, Complex.ofReal_mul]
    rw [this, Complex.ofReal_re]
  rw [Complex.reCLM_apply, h_re_sum]
  dsimp [vz, az]
  ring

/-- Every plane-wave cutoff function `planeWaveCutoff Ω σ z` belongs to the fractional-logarithmic
energy space `MemFracLogEnergy s` for `0 < s < 1` and `σ > 0`. -/
theorem memFracLogEnergy_planeWaveCutoff {Ω : Set E} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {σ : ℝ} (hσ : 0 < σ)
    (z : E) : MemFracLogEnergy s (planeWaveCutoff Ω σ z) := by
  have hΩ_meas : MeasurableSet Ω := hΩ_open.measurableSet
  have hΩ_fin : volume Ω ≠ ⊤ := hΩ_bdd.measure_lt_top.ne
  let wc : E → ℂ := fun x ↦ (domainCutoff Ω σ x : ℂ)
  have hwc_lip := lipschitzWith_domainCutoff Ω hσ
  have hwc_cont : Continuous wc := Complex.continuous_ofReal.comp hwc_lip.continuous
  have hwc_int : Integrable wc volume := by
    refine ((integrableOn_const (C := 1) hΩ_fin).integrable_indicator hΩ_meas).mono'
      hwc_cont.aestronglyMeasurable ?_
    filter_upwards with x
    by_cases hx : x ∈ Ω
    · simp [indicator_of_mem hx, wc, Complex.norm_real,
        abs_of_nonneg (domainCutoff_nonneg Ω σ x), domainCutoff_le_one Ω σ x]
    · simp [indicator_of_notMem hx, wc, domainCutoff_eq_zero_of_notMem σ hx]
  have hwc_mem : MemLp wc 2 volume := by
    refine (memLp_indicator_const 2 hΩ_meas.nullMeasurableSet (1 : ℂ) (Or.inr hΩ_fin)).mono
      hwc_cont.aestronglyMeasurable ?_
    filter_upwards with x
    by_cases hx : x ∈ Ω
    · simp [indicator_of_mem hx, wc, Complex.norm_real,
        abs_of_nonneg (domainCutoff_nonneg Ω σ x), domainCutoff_le_one Ω σ x]
    · simp [indicator_of_notMem hx, wc, domainCutoff_eq_zero_of_notMem σ hx]
  have hdiff_supp : ∀ (e : E), ‖e‖ = 1 → ∀ t ∈ Ioo (0 : ℝ) σ,
      volume {x : E | domainCutoff Ω σ (x + t • e) ≠ domainCutoff Ω σ x} ≤
        ENNReal.ofReal (2 * volume.real Ω) := by
    intro e _ t _
    have hsub : {x : E | domainCutoff Ω σ (x + t • e) ≠ domainCutoff Ω σ x} ⊆
        Ω ∪ ((fun x : E ↦ x + t • e) ⁻¹' Ω) := by
      intro x hx
      simp only [mem_ofPred_eq] at hx
      by_cases hxΩ : x ∈ Ω
      · exact Or.inl hxΩ
      · refine Or.inr ?_
        simp only [mem_preimage]
        by_contra hyΩ
        exact hx ((domainCutoff_eq_zero_of_notMem σ hyΩ).trans
          (domainCutoff_eq_zero_of_notMem σ hxΩ).symm)
    have hpre_eq : volume ((fun x : E ↦ x + t • e) ⁻¹' Ω) = volume Ω :=
      (measurePreserving_add_right volume (t • e)).measure_preimage hΩ_meas.nullMeasurableSet
    calc volume {x : E | domainCutoff Ω σ (x + t • e) ≠ domainCutoff Ω σ x}
        ≤ volume (Ω ∪ ((fun x : E ↦ x + t • e) ⁻¹' Ω)) := measure_mono hsub
      _ ≤ volume Ω + volume ((fun x : E ↦ x + t • e) ⁻¹' Ω) := measure_union_le _ _
      _ = 2 * volume Ω := by rw [hpre_eq, two_mul]
      _ = ENNReal.ofReal (2 * volume.real Ω) := by
          simp only [Measure.real, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
            ENNReal.ofReal_ofNat, ENNReal.ofReal_toReal hΩ_fin]
  obtain ⟨hgrad_int, _⟩ := integral_norm_sq_mul_bochnerFourier_le_of_lipschitz
    hΩ_meas hΩ_fin zero_le_one (fun x ↦ by
      rw [abs_of_nonneg (domainCutoff_nonneg Ω σ x)]; exact domainCutoff_le_one Ω σ x)
    hwc_lip (fun x hx ↦ domainCutoff_eq_zero_of_notMem σ hx) hσ (by positivity) hdiff_supp
  have hhat_sq_int : Integrable (fun ξ : E ↦ ‖bochnerFourier wc ξ‖ ^ 2) volume := by
    simpa using (hwc_int.memLp_bochnerFourier_two hwc_mem).integrable_norm_rpow
      (by norm_num) (by norm_num)
  obtain ⟨Csym, hCsym_pos, hCsym⟩ := exists_const_abs_fracLogSymbol_le (E := E) hs0 hs1
  have hmeas_sym : Measurable (fracLogSymbol s : E → ℝ) := by
    rw [funext (fracLogSymbol_def s)]; fun_prop
  refine ⟨?_, ?_⟩
  · refine (memLp_indicator_const 2 hΩ_meas.nullMeasurableSet (1 : ℂ) (Or.inr hΩ_fin)).mono ?_ ?_
    · have hpw_eq : planeWaveCutoff Ω σ z = fun x : E ↦
          (domainCutoff Ω σ x : ℂ) * Complex.exp (-Complex.I * (⟪x, z⟫_ℝ : ℂ)) :=
        funext (planeWaveCutoff_def Ω σ z)
      rw [hpw_eq]
      exact ((Complex.continuous_ofReal.comp
        (lipschitzWith_domainCutoff Ω hσ).continuous).aestronglyMeasurable.mul
        (by fun_prop : Continuous fun x : E ↦
          Complex.exp (-Complex.I * (⟪x, z⟫_ℝ : ℂ))).aestronglyMeasurable)
    · filter_upwards with x
      by_cases hx : x ∈ Ω
      · rw [planeWaveCutoff_def]
        simp only [indicator_of_mem hx, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (domainCutoff_nonneg Ω σ x), Complex.norm_exp, norm_one]
        have hre : (-Complex.I * (⟪x, z⟫_ℝ : ℂ)).re = 0 := by simp
        rw [hre, Real.exp_zero, mul_one]
        exact domainCutoff_le_one Ω σ x
      · rw [planeWaveCutoff_def]
        simp [indicator_of_notMem hx, domainCutoff_eq_zero_of_notMem σ hx]
  · have h_eq : (fun ξ : E ↦ fracLogSymbol s ξ * ‖bochnerFourier (planeWaveCutoff Ω σ z) ξ‖ ^ 2) =
        fun ξ : E ↦ fracLogSymbol s ξ * ‖bochnerFourier wc (ξ + z)‖ ^ 2 := by
      ext ξ; rw [bochnerFourier_planeWaveCutoff]
    rw [h_eq]
    have hshift_sq := hhat_sq_int.comp_add_right z
    have hshift_grad := hgrad_int.comp_add_right z
    have h_dom : Integrable (fun ξ : E ↦
        (2 * Csym * (1 + 2 * ‖z‖ ^ 2)) *
          (‖bochnerFourier wc (ξ + z)‖ ^ 2 + ‖ξ + z‖ ^ 2 * ‖bochnerFourier wc (ξ + z)‖ ^ 2))
        volume := (hshift_sq.add hshift_grad).const_mul _
    refine h_dom.mono' ?_ ?_
    · exact hmeas_sym.aestronglyMeasurable.mul hshift_sq.aestronglyMeasurable
    · filter_upwards with ξ
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (‖bochnerFourier wc (ξ + z)‖))]
      have h1 := hCsym ξ
      have htri : ‖ξ‖ ^ 2 ≤ 2 * ‖ξ + z‖ ^ 2 + 2 * ‖z‖ ^ 2 := by
        have hsub : ξ = (ξ + z) - z := (add_sub_cancel_right ξ z).symm
        have hnorm : ‖ξ‖ ≤ ‖ξ + z‖ + ‖z‖ := by
          conv_lhs => rw [hsub]
          exact norm_sub_le (ξ + z) z
        nlinarith [norm_nonneg ξ, norm_nonneg (ξ + z), norm_nonneg z,
          sq_nonneg (‖ξ + z‖ - ‖z‖)]
      have hsq : 0 ≤ ‖bochnerFourier wc (ξ + z)‖ ^ 2 := sq_nonneg _
      have h2_le : 1 + 2 * ‖ξ + z‖ ^ 2 + 2 * ‖z‖ ^ 2 ≤
          2 * (1 + 2 * ‖z‖ ^ 2) * (1 + ‖ξ + z‖ ^ 2) := by
        nlinarith [sq_nonneg ‖z‖, sq_nonneg ‖ξ + z‖]
      calc |fracLogSymbol s ξ| * ‖bochnerFourier wc (ξ + z)‖ ^ 2
          ≤ (Csym * (1 + ‖ξ‖ ^ 2)) * ‖bochnerFourier wc (ξ + z)‖ ^ 2 := by gcongr
        _ ≤ (Csym * (1 + 2 * ‖ξ + z‖ ^ 2 + 2 * ‖z‖ ^ 2)) *
              ‖bochnerFourier wc (ξ + z)‖ ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (by linarith) hCsym_pos.le) hsq
        _ ≤ (Csym * (2 * (1 + 2 * ‖z‖ ^ 2) * (1 + ‖ξ + z‖ ^ 2))) *
              ‖bochnerFourier wc (ξ + z)‖ ^ 2 := by gcongr
        _ = (2 * Csym * (1 + 2 * ‖z‖ ^ 2)) *
              (‖bochnerFourier wc (ξ + z)‖ ^ 2 +
                ‖ξ + z‖ ^ 2 * ‖bochnerFourier wc (ξ + z)‖ ^ 2) := by
            ring

/-- Ball-integrability of the frequency-integrated symbol energy of `planeWaveCutoff Ω σ z`. -/
theorem integrableOn_ball_integral_fracLogSymbol_planeWaveCutoff {Ω : Set E}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {r σ : ℝ} (hσ : 0 < σ) :
    IntegrableOn (fun z : E ↦
      ∫ ξ : E, fracLogSymbol s ξ * ‖bochnerFourier (planeWaveCutoff Ω σ z) ξ‖ ^ 2)
      (ball (0 : E) r) volume := by
  have hΩ_meas : MeasurableSet Ω := hΩ_open.measurableSet
  have hΩ_fin : volume Ω ≠ ⊤ := hΩ_bdd.measure_lt_top.ne
  let wc : E → ℂ := fun x ↦ (domainCutoff Ω σ x : ℂ)
  have hwc_lip := lipschitzWith_domainCutoff Ω hσ
  have hwc_cont : Continuous wc := Complex.continuous_ofReal.comp hwc_lip.continuous
  have hwc_int : Integrable wc volume := by
    refine ((integrableOn_const (C := 1) hΩ_fin).integrable_indicator hΩ_meas).mono'
      hwc_cont.aestronglyMeasurable ?_
    filter_upwards with x
    by_cases hx : x ∈ Ω
    · simp [indicator_of_mem hx, wc, Complex.norm_real,
        abs_of_nonneg (domainCutoff_nonneg Ω σ x), domainCutoff_le_one Ω σ x]
    · simp [indicator_of_notMem hx, wc, domainCutoff_eq_zero_of_notMem σ hx]
  have hwc_mem : MemLp wc 2 volume := by
    refine (memLp_indicator_const 2 hΩ_meas.nullMeasurableSet (1 : ℂ) (Or.inr hΩ_fin)).mono
      hwc_cont.aestronglyMeasurable ?_
    filter_upwards with x
    by_cases hx : x ∈ Ω
    · simp [indicator_of_mem hx, wc, Complex.norm_real,
        abs_of_nonneg (domainCutoff_nonneg Ω σ x), domainCutoff_le_one Ω σ x]
    · simp [indicator_of_notMem hx, wc, domainCutoff_eq_zero_of_notMem σ hx]
  have hdiff_supp : ∀ (e : E), ‖e‖ = 1 → ∀ t ∈ Ioo (0 : ℝ) σ,
      volume {x : E | domainCutoff Ω σ (x + t • e) ≠ domainCutoff Ω σ x} ≤
        ENNReal.ofReal (2 * volume.real Ω) := by
    intro e _ t _
    have hsub : {x : E | domainCutoff Ω σ (x + t • e) ≠ domainCutoff Ω σ x} ⊆
        Ω ∪ ((fun x : E ↦ x + t • e) ⁻¹' Ω) := by
      intro x hx
      simp only [mem_ofPred_eq] at hx
      by_cases hxΩ : x ∈ Ω
      · exact Or.inl hxΩ
      · refine Or.inr ?_
        simp only [mem_preimage]
        by_contra hyΩ
        exact hx ((domainCutoff_eq_zero_of_notMem σ hyΩ).trans
          (domainCutoff_eq_zero_of_notMem σ hxΩ).symm)
    have hpre_eq : volume ((fun x : E ↦ x + t • e) ⁻¹' Ω) = volume Ω :=
      (measurePreserving_add_right volume (t • e)).measure_preimage hΩ_meas.nullMeasurableSet
    calc volume {x : E | domainCutoff Ω σ (x + t • e) ≠ domainCutoff Ω σ x}
        ≤ volume (Ω ∪ ((fun x : E ↦ x + t • e) ⁻¹' Ω)) := measure_mono hsub
      _ ≤ volume Ω + volume ((fun x : E ↦ x + t • e) ⁻¹' Ω) := measure_union_le _ _
      _ = 2 * volume Ω := by rw [hpre_eq, two_mul]
      _ = ENNReal.ofReal (2 * volume.real Ω) := by
          simp only [Measure.real, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
            ENNReal.ofReal_ofNat, ENNReal.ofReal_toReal hΩ_fin]
  obtain ⟨hgrad_int, _⟩ := integral_norm_sq_mul_bochnerFourier_le_of_lipschitz
    hΩ_meas hΩ_fin zero_le_one (fun x ↦ by
      rw [abs_of_nonneg (domainCutoff_nonneg Ω σ x)]; exact domainCutoff_le_one Ω σ x)
    hwc_lip (fun x hx ↦ domainCutoff_eq_zero_of_notMem σ hx) hσ (by positivity) hdiff_supp
  have hhat_sq_int : Integrable (fun ξ : E ↦ ‖bochnerFourier wc ξ‖ ^ 2) volume := by
    simpa using (hwc_int.memLp_bochnerFourier_two hwc_mem).integrable_norm_rpow
      (by norm_num) (by norm_num)
  have hmeas_sym : Measurable (fracLogSymbol s : E → ℝ) := by
    rw [funext (fracLogSymbol_def s)]; fun_prop
  have hBr_meas : MeasurableSet (ball (0 : E) r) := measurableSet_ball
  have hBr_fin : volume (ball (0 : E) r) ≠ ⊤ := measure_ball_lt_top.ne
  have h_eq : (fun z : E ↦
      ∫ ξ : E, fracLogSymbol s ξ * ‖bochnerFourier (planeWaveCutoff Ω σ z) ξ‖ ^ 2) =
      fun z : E ↦ ∫ ξ : E, fracLogSymbol s (ξ - z) * ‖bochnerFourier wc ξ‖ ^ 2 := by
    ext z
    have h1 : (fun ξ : E ↦
        fracLogSymbol s ξ * ‖bochnerFourier (planeWaveCutoff Ω σ z) ξ‖ ^ 2) =
        fun ξ : E ↦ fracLogSymbol s ((ξ + z) - z) * ‖bochnerFourier wc (ξ + z)‖ ^ 2 := by
      ext ξ; rw [bochnerFourier_planeWaveCutoff, add_sub_cancel_right]
    rw [h1, integral_add_right_eq_self
      (fun ξ : E ↦ fracLogSymbol s (ξ - z) * ‖bochnerFourier wc ξ‖ ^ 2) z]
  rw [h_eq]
  let C_u : ℝ := (1 / (s * Real.exp 1) + 4 / (1 - s)) * (1 + 2 * r ^ 2)
  have h_prod_dom : Integrable (fun p : E × E ↦
      C_u * (‖bochnerFourier wc p.2‖ ^ 2 + ‖p.2‖ ^ 2 * ‖bochnerFourier wc p.2‖ ^ 2))
      ((volume.restrict (ball (0 : E) r)).prod volume) :=
    ((integrableOn_const (C := (1 : ℝ)) hBr_fin).mul_prod
      ((hhat_sq_int.add hgrad_int).const_mul C_u)).congr
      (.of_forall fun p ↦ by simp [Pi.add_apply, wc])
  have h_ae_prod : ∀ᵐ p : E × E ∂((volume.restrict (ball (0 : E) r)).prod volume),
      ‖fracLogSymbol s (p.2 - p.1) * ‖bochnerFourier wc p.2‖ ^ 2‖ ≤
        C_u * (‖bochnerFourier wc p.2‖ ^ 2 + ‖p.2‖ ^ 2 * ‖bochnerFourier wc p.2‖ ^ 2) := by
    have hfst : ∀ᵐ p : E × E ∂((volume.restrict (ball (0 : E) r)).prod volume),
        p.1 ∈ ball (0 : E) r :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
        (ae_restrict_mem hBr_meas)
    filter_upwards [hfst] with p hp
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (‖bochnerFourier wc p.2‖))]
    have hz_lt : ‖p.1‖ < r := mem_ball_zero_iff.mp hp
    have habs_le : |fracLogSymbol s (p.2 - p.1)| ≤
        (1 / (s * Real.exp 1) + 4 / (1 - s)) * (1 + 2 * r ^ 2) * (1 + ‖p.2‖ ^ 2) := by
      by_cases hxz1 : ‖p.2 - p.1‖ ≤ 1
      · have h_neg : fracLogSymbol s (p.2 - p.1) ≤ 0 := by
          rw [fracLogSymbol_def]
          refine mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (norm_nonneg _) _) ?_
          by_cases h0 : ‖p.2 - p.1‖ = 0
          · simp [h0]
          · exact Real.log_nonpos (sq_nonneg _) (by nlinarith [norm_nonneg (p.2 - p.1)])
        rw [abs_of_nonpos h_neg]
        have hlow := neg_inv_mul_exp_le_fracLogSymbol (E := E) hs0 (p.2 - p.1)
        have h1 : -fracLogSymbol s (p.2 - p.1) ≤ 1 / (s * Real.exp 1) := by linarith
        calc -fracLogSymbol s (p.2 - p.1)
            ≤ 1 / (s * Real.exp 1) := h1
          _ ≤ (1 / (s * Real.exp 1) + 4 / (1 - s)) * 1 * 1 := by
              have : 0 ≤ 4 / (1 - s) := by positivity
              linarith
          _ ≤ (1 / (s * Real.exp 1) + 4 / (1 - s)) * (1 + 2 * r ^ 2) * (1 + ‖p.2‖ ^ 2) := by
              gcongr <;> nlinarith [sq_nonneg r, sq_nonneg ‖p.2‖]
      · push Not at hxz1
        have htri_sq : ‖p.2 - p.1‖ ^ 2 ≤ 2 * ‖p.2‖ ^ 2 + 2 * r ^ 2 := by
          have h1 : ‖p.2 - p.1‖ ≤ ‖p.2‖ + ‖p.1‖ := norm_sub_le p.2 p.1
          nlinarith [norm_nonneg (p.2 - p.1), norm_nonneg p.2, norm_nonneg p.1,
            sq_nonneg (‖p.2‖ - ‖p.1‖)]
        have h_sym_le : |fracLogSymbol s (p.2 - p.1)| ≤ (2 / (1 - s)) * ‖p.2 - p.1‖ ^ 2 := by
          have hu_pos : 0 < ‖p.2 - p.1‖ := zero_lt_one.trans hxz1
          have hup : 0 ≤ fracLogSymbol s (p.2 - p.1) := by
            rw [fracLogSymbol_def]
            exact mul_nonneg (Real.rpow_nonneg hu_pos.le _) (Real.log_nonneg (by nlinarith))
          rw [abs_of_nonneg hup, fracLogSymbol_def, Real.log_pow]
          push_cast
          have hδ : 0 < 1 - s := by linarith
          have hlog_le : (1 - s) * Real.log ‖p.2 - p.1‖ ≤ ‖p.2 - p.1‖ ^ (1 - s) := by
            have h1 : (1 - s) * Real.log ‖p.2 - p.1‖ = Real.log (‖p.2 - p.1‖ ^ (1 - s)) := by
              rw [Real.log_rpow hu_pos]
            rw [h1]
            exact (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu_pos _)).trans (by linarith)
          have hpow_le : ‖p.2 - p.1‖ ^ (2 * s + (1 - s)) ≤ ‖p.2 - p.1‖ ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hxz1.le (by linarith)
          rw [Real.rpow_two] at hpow_le
          calc ‖p.2 - p.1‖ ^ (2 * s) * (2 * Real.log ‖p.2 - p.1‖)
              = (2 / (1 - s)) * (‖p.2 - p.1‖ ^ (2 * s) *
                  ((1 - s) * Real.log ‖p.2 - p.1‖)) := by field_simp [hδ.ne']
            _ ≤ (2 / (1 - s)) * (‖p.2 - p.1‖ ^ (2 * s) * ‖p.2 - p.1‖ ^ (1 - s)) := by gcongr
            _ = (2 / (1 - s)) * ‖p.2 - p.1‖ ^ (2 * s + (1 - s)) := by rw [← Real.rpow_add hu_pos]
            _ ≤ (2 / (1 - s)) * ‖p.2 - p.1‖ ^ 2 := by gcongr
        have ha : 0 ≤ 1 / (s * Real.exp 1) := by positivity
        have hb : 0 ≤ 1 - s := by linarith
        have hc : ‖p.2‖ ^ 2 + r ^ 2 ≤ (1 + 2 * r ^ 2) * (1 + ‖p.2‖ ^ 2) := by
          nlinarith [sq_nonneg r, sq_nonneg ‖p.2‖]
        calc |fracLogSymbol s (p.2 - p.1)|
            ≤ (2 / (1 - s)) * ‖p.2 - p.1‖ ^ 2 := h_sym_le
          _ ≤ (2 / (1 - s)) * (2 * ‖p.2‖ ^ 2 + 2 * r ^ 2) := by gcongr
          _ = (4 / (1 - s)) * (‖p.2‖ ^ 2 + r ^ 2) := by ring
          _ ≤ (1 / (s * Real.exp 1) + 4 / (1 - s)) * (‖p.2‖ ^ 2 + r ^ 2) := by
              gcongr; linarith
          _ ≤ (1 / (s * Real.exp 1) + 4 / (1 - s)) * ((1 + 2 * r ^ 2) * (1 + ‖p.2‖ ^ 2)) := by
              gcongr
          _ = (1 / (s * Real.exp 1) + 4 / (1 - s)) * (1 + 2 * r ^ 2) * (1 + ‖p.2‖ ^ 2) := by
              ring
    have h_sq_nonneg : 0 ≤ ‖bochnerFourier wc p.2‖ ^ 2 := sq_nonneg _
    calc |fracLogSymbol s (p.2 - p.1)| * ‖bochnerFourier wc p.2‖ ^ 2
        ≤ ((1 / (s * Real.exp 1) + 4 / (1 - s)) * (1 + 2 * r ^ 2) * (1 + ‖p.2‖ ^ 2)) *
            ‖bochnerFourier wc p.2‖ ^ 2 := mul_le_mul_of_nonneg_right habs_le h_sq_nonneg
      _ = C_u * (‖bochnerFourier wc p.2‖ ^ 2 + ‖p.2‖ ^ 2 * ‖bochnerFourier wc p.2‖ ^ 2) := by
          dsimp [C_u]; ring
  have hfub_int : Integrable (fun p : E × E ↦
      fracLogSymbol s (p.2 - p.1) * ‖bochnerFourier wc p.2‖ ^ 2)
      ((volume.restrict (ball (0 : E) r)).prod volume) :=
    h_prod_dom.mono'
      ((hmeas_sym.comp (continuous_snd.sub continuous_fst).measurable).aestronglyMeasurable.mul
        ((hwc_int.memLp_bochnerFourier_two hwc_mem).aestronglyMeasurable.comp_snd.norm.pow 2))
      h_ae_prod
  exact hfub_int.integral_prod_left

/-- Equation `eq:numerator-upper` of `arXiv:2603.14250v2`: exact ball-integrated
fractional-logarithmic energy identity for the projected plane-wave test function
`projPlaneWave Ω φ σ k z`. -/
theorem projPlaneWave_energy_re {Ω : Set E} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {lam : ℕ → ℝ} {φ : ℕ → E → ℂ}
    (hspec : IsFracLogDirichletSpectrum s Ω lam φ) (k : ℕ) {r σ : ℝ} (hσ : 0 < σ) :
    (∫ z in ball (0 : E) r,
      (fracLogEnergyForm s (projPlaneWave Ω φ σ k z) (projPlaneWave Ω φ σ k z)).re) =
      (∫ z in ball (0 : E) r,
        ∫ ξ : E, fracLogSymbol s ξ * ‖bochnerFourier (planeWaveCutoff Ω σ z) ξ‖ ^ 2) -
        ∑ j ∈ Finset.range k, lam j * ∫ z in ball (0 : E) r, ‖projCoeff Ω φ σ j z‖ ^ 2 := by
  have hΩ_meas : MeasurableSet Ω := hΩ_open.measurableSet
  have hΩ_fin : volume Ω ≠ ⊤ := hΩ_bdd.measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by simpa [Measure.restrict_apply_univ] using hΩ_fin.lt_top⟩
  have hmeas_sym : Measurable (fracLogSymbol s : E → ℝ) := by
    rw [funext (fracLogSymbol_def s)]; fun_prop
  have hv_energy : ∀ z : E, MemFracLogEnergy s (planeWaveCutoff Ω σ z) :=
    memFracLogEnergy_planeWaveCutoff hΩ_open hΩ_bdd hs0 hs1 hσ
  have h_pt_z : ∀ z : E,
      (fracLogEnergyForm s (projPlaneWave Ω φ σ k z) (projPlaneWave Ω φ σ k z)).re =
        (∫ ξ : E, fracLogSymbol s ξ * ‖bochnerFourier (planeWaveCutoff Ω σ z) ξ‖ ^ 2) -
          ∑ j ∈ Finset.range k, lam j * ‖projCoeff Ω φ σ j z‖ ^ 2 :=
    re_fracLogEnergyForm_projPlaneWave hΩ_meas hΩ_fin hs0 hmeas_sym hspec k hv_energy
  have hBr_meas : MeasurableSet (ball (0 : E) r) := measurableSet_ball
  have hBr_fin : volume (ball (0 : E) r) ≠ ⊤ := measure_ball_lt_top.ne
  have h_first_int : IntegrableOn (fun z : E ↦
      ∫ ξ : E, fracLogSymbol s ξ * ‖bochnerFourier (planeWaveCutoff Ω σ z) ξ‖ ^ 2)
      (ball (0 : E) r) volume :=
    integrableOn_ball_integral_fracLogSymbol_planeWaveCutoff hΩ_open hΩ_bdd hs0 hs1 hσ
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
      IntegrableOn (fun z : E ↦ ∑ j ∈ S, lam j * ‖projCoeff Ω φ σ j z‖ ^ 2)
        (ball (0 : E) r) volume := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert m S' hm ih =>
      have h1 : (fun z : E ↦ ∑ j ∈ insert m S', lam j * ‖projCoeff Ω φ σ j z‖ ^ 2) =
          fun z : E ↦ lam m * ‖projCoeff Ω φ σ m z‖ ^ 2 +
            ∑ j ∈ S', lam j * ‖projCoeff Ω φ σ j z‖ ^ 2 := by
        ext z; exact Finset.sum_insert hm
      rw [h1]
      exact ((ha_sq_int m).const_mul _).add ih
  have hsum_eval : ∫ z in ball (0 : E) r, ∑ j ∈ Finset.range k, lam j * ‖projCoeff Ω φ σ j z‖ ^ 2 =
      ∑ j ∈ Finset.range k, lam j * ∫ z in ball (0 : E) r, ‖projCoeff Ω φ σ j z‖ ^ 2 := by
    induction Finset.range k using Finset.induction_on with
    | empty => simp
    | @insert m S' hm ih =>
      have h1 : (fun z : E ↦ ∑ j ∈ insert m S', lam j * ‖projCoeff Ω φ σ j z‖ ^ 2) =
          fun z : E ↦ lam m * ‖projCoeff Ω φ σ m z‖ ^ 2 +
            ∑ j ∈ S', lam j * ‖projCoeff Ω φ σ j z‖ ^ 2 := by
        ext z; exact Finset.sum_insert hm
      rw [h1, integral_add ((ha_sq_int m).const_mul _) (hsum_int_of S'), integral_const_mul,
        Finset.sum_insert hm, ih]
  rw [setIntegral_congr_fun hBr_meas fun z _ ↦ h_pt_z z,
    integral_sub h_first_int (hsum_int_of (Finset.range k)), hsum_eval]


end ProjectedPlaneWaveEnergy

end Papers.arxiv_2603_14250
