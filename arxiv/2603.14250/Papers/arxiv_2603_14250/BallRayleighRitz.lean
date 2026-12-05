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

public import Papers.arxiv_2603_14250.PlaneWaveEnergy

/-!
# Ball-Integrated Rayleigh–Ritz Inequality for Projected Plane-Wave Test Functions

This module formalizes Step 1 and equation `eq:rayleigh-upper` of Section 3 of
`arXiv:2603.14250v2`, integrating the Rayleigh–Ritz inequality
$\lambda_k \|v_{\sigma,k}(z, \cdot)\|_{L^2(\Omega)}^2 \le
\mathrm{Re}\,\mathcal{E}_{s,\ln}(v_{\sigma,k}(z, \cdot), v_{\sigma,k}(z, \cdot))$ over
$z \in B_r$.

## Main declarations

- `Papers.arxiv_2603_14250.rayleigh_ritz_projPlaneWave_ball`: equation `eq:rayleigh-upper`.

## Source correspondence

Corresponds to `arXiv:2603.14250v2` (`..._With_Numerical_Part_V2-26aout2026.tex`), Proof Step 1 and
`\label{eq:rayleigh-upper}` (`lines 1340–1375`).
-/

public section
noncomputable section

open Filter FractionalLogLaplacian MeasureTheory Metric Set
open scoped ENNReal FourierTransform InnerProductSpace NNReal Real Topology

namespace Papers.arxiv_2603_14250

section BallRayleighRitz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Equation `eq:rayleigh-upper` of `arXiv:2603.14250v2`: ball-integrated Rayleigh–Ritz inequality
for the projected plane-wave test function `projPlaneWave Ω φ σ k z`. -/
theorem rayleigh_ritz_projPlaneWave_ball {Ω : Set E} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {lam : ℕ → ℝ} {φ : ℕ → E → ℂ} (hspec : IsFracLogDirichletSpectrum s Ω lam φ)
    (k : ℕ) {r σ : ℝ} (hr : 0 < r) (hσ : 0 < σ) :
    lam k * (unitBallVolume E * r ^ (Module.finrank ℝ E : ℝ) *
        (∫ y in Ω, (domainCutoff Ω σ y) ^ 2) -
        ∑ j ∈ Finset.range k, ∫ z in ball (0 : E) r, ‖projCoeff Ω φ σ j z‖ ^ 2) ≤
      (∫ z in ball (0 : E) r,
        ∫ ξ : E, fracLogSymbol s ξ * ‖bochnerFourier (planeWaveCutoff Ω σ z) ξ‖ ^ 2) -
        ∑ j ∈ Finset.range k, lam j * ∫ z in ball (0 : E) r, ‖projCoeff Ω φ σ j z‖ ^ 2 := by
  have hΩ_meas : MeasurableSet Ω := hΩ_open.measurableSet
  have hΩ_fin : volume Ω ≠ ⊤ := hΩ_bdd.measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by simpa [Measure.restrict_apply_univ] using hΩ_fin.lt_top⟩
  obtain ⟨b, hb⟩ := hspec.hilbertBasis
  obtain ⟨Csym, hCsym_pos, hCsym⟩ := exists_const_abs_fracLogSymbol_le (E := E) hs0 hs1
  have hmeas_sym : Measurable (fracLogSymbol s : E → ℝ) := by
    rw [funext (fracLogSymbol_def s)]; fun_prop
  have hv_energy : ∀ z : E, MemFracLogEnergy s (planeWaveCutoff Ω σ z) :=
    memFracLogEnergy_planeWaveCutoff hΩ_open hΩ_bdd hs0 hs1 hσ
  have hv_int : ∀ z : E, Integrable (planeWaveCutoff Ω σ z) volume := fun z ↦
    integrable_of_supp_ae hΩ_meas hΩ_fin
      (.of_forall fun x hx ↦ by
        rw [planeWaveCutoff_def]; simp [domainCutoff_eq_zero_of_notMem σ hx])
      (hv_energy z).1
  have hφ_int : ∀ j, Integrable (φ j) volume := fun j ↦
    integrable_of_supp_ae hΩ_meas hΩ_fin (hspec.supp_ae j) (hspec.mem_energy j).1
  let c₀ : ℝ := 1 / (s * Real.exp 1)
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
  have h_all_supp : ∀ᵐ x ∂volume, ∀ j : ℕ, x ∉ Ω → φ j x = 0 :=
    ae_all_iff.mpr hspec.supp_ae
  have h_rr_z : ∀ z : E,
      lam k * ∫ x in Ω, ‖projPlaneWave Ω φ σ k z x‖ ^ 2 ≤
        (fracLogEnergyForm s (projPlaneWave Ω φ σ k z)
          (projPlaneWave Ω φ σ k z)).re := by
    intro z
    refine rayleigh_ritz_orth hΩ_meas hΩ_fin hs0 hspec ?_ ?_ ?_
    · filter_upwards [h_all_supp] with x hxj hx
      rw [projPlaneWave_def, planeWaveCutoff_def]
      simp only [domainCutoff_eq_zero_of_notMem σ hx, Complex.ofReal_zero, zero_mul,
        zero_sub, neg_eq_zero]
      exact Finset.sum_eq_zero fun j _ ↦ by simp [hxj j hx]
    · refine ⟨?_, ?_⟩
      · have hsum_mem : MemLp (fun x : E ↦ ∑ j ∈ Finset.range k,
            projCoeff Ω φ σ j z * φ j x) 2 volume := by
          induction Finset.range k using Finset.induction_on with
          | empty => simp
          | @insert m s' hm ih =>
            have h1 : (fun x : E ↦ ∑ j ∈ insert m s', projCoeff Ω φ σ j z * φ j x) =
                fun x : E ↦ projCoeff Ω φ σ m z • φ m x +
                  ∑ j ∈ s', projCoeff Ω φ σ j z * φ j x := by
              ext x; rw [Finset.sum_insert hm, smul_eq_mul]
            rw [h1]
            exact (((hspec.mem_energy m).1.const_smul (projCoeff Ω φ σ m z)).add ih).ae_eq
              (.of_forall fun _ ↦ rfl)
        have hpw_eq : projPlaneWave Ω φ σ k z =
            fun x : E ↦ planeWaveCutoff Ω σ z x -
              ∑ j ∈ Finset.range k, projCoeff Ω φ σ j z * φ j x :=
          funext (projPlaneWave_def Ω φ σ k z)
        rw [hpw_eq]
        exact ((hv_energy z).1.sub hsum_mem).ae_eq (.of_forall fun _ ↦ rfl)
      · let vz : E → ℂ := planeWaveCutoff Ω σ z
        let az : ℕ → ℂ := fun j ↦ projCoeff Ω φ σ j z
        let Sz : E → ℂ := fun ξ ↦ ∑ j ∈ Finset.range k, az j * bochnerFourier (φ j) ξ
        have hvzk_hat : ∀ ξ : E, bochnerFourier (projPlaneWave Ω φ σ k z) ξ =
            bochnerFourier vz ξ - Sz ξ := by
          intro ξ
          have hpw_eq : projPlaneWave Ω φ σ k z =
              fun x : E ↦ vz x - ∑ j ∈ Finset.range k, az j * φ j x :=
            funext (projPlaneWave_def Ω φ σ k z)
          rw [hpw_eq]
          exact bochnerFourier_sub_sum az vz φ (hv_int z) hφ_int ξ
        have h_abs_sym : ∀ ξ : E, |fracLogSymbol s ξ| ≤ fracLogSymbol s ξ + 2 * c₀ := fun ξ ↦ by
          have h1 := neg_inv_mul_exp_le_fracLogSymbol hs0 ξ
          dsimp [c₀] at h1 ⊢
          rw [abs_le]
          exact ⟨by linarith, by linarith⟩
        have hφ_hat_mem : ∀ j, MemLp (bochnerFourier (φ j)) 2 volume := fun j ↦
          (hφ_int j).memLp_bochnerFourier_two (hspec.mem_energy j).1
        have hv_hat_mem : MemLp (bochnerFourier vz) 2 volume :=
          (hv_int z).memLp_bochnerFourier_two (hv_energy z).1
        have hv2 : Integrable (fun ξ : E ↦ ‖bochnerFourier vz ξ‖ ^ 2) volume := by
          simpa using hv_hat_mem.integrable_norm_rpow (by norm_num) (by norm_num)
        have hφ2 : ∀ j : ℕ, Integrable (fun ξ : E ↦ ‖bochnerFourier (φ j) ξ‖ ^ 2) volume :=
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
                fun ξ : E ↦ az m * bochnerFourier (φ m) ξ +
                  ∑ j ∈ s', az j * bochnerFourier (φ j) ξ := by
              ext ξ; exact Finset.sum_insert hm
            rw [h1]
            exact ((hφ_hat_mem m).aestronglyMeasurable.const_mul _).add ih
        have h_abs_Sz_int : Integrable (fun ξ : E ↦ |fracLogSymbol s ξ| * ‖Sz ξ‖ ^ 2) volume := by
          have h_bound : ∀ ξ : E, |fracLogSymbol s ξ| * ‖Sz ξ‖ ^ 2 ≤
              (k : ℝ) * ∑ j ∈ Finset.range k,
                ‖az j‖ ^ 2 *
                  ((fracLogSymbol s ξ + 2 * c₀) * ‖bochnerFourier (φ j) ξ‖ ^ 2) := by
            intro ξ
            have h1 := hSz_norm_sq_le ξ
            have hsym := h_abs_sym ξ
            have hsym_nn : 0 ≤ fracLogSymbol s ξ + 2 * c₀ := (abs_nonneg _).trans hsym
            calc |fracLogSymbol s ξ| * ‖Sz ξ‖ ^ 2
                ≤ (fracLogSymbol s ξ + 2 * c₀) * ‖Sz ξ‖ ^ 2 := by gcongr
              _ ≤ (fracLogSymbol s ξ + 2 * c₀) *
                    ((k : ℝ) * ∑ j ∈ Finset.range k,
                      ‖az j * bochnerFourier (φ j) ξ‖ ^ 2) :=
                  mul_le_mul_of_nonneg_left h1 hsym_nn
              _ = (k : ℝ) * ∑ j ∈ Finset.range k,
                    ‖az j‖ ^ 2 *
                      ((fracLogSymbol s ξ + 2 * c₀) * ‖bochnerFourier (φ j) ξ‖ ^ 2) := by
                  rw [← mul_assoc, mul_comm (fracLogSymbol s ξ + 2 * c₀), mul_assoc,
                    Finset.mul_sum]
                  congr 1
                  refine Finset.sum_congr rfl fun j _ ↦ ?_
                  rw [norm_mul, mul_pow]
                  ring
          have hsum_dom : Integrable (fun ξ : E ↦ (k : ℝ) * ∑ j ∈ Finset.range k,
              ‖az j‖ ^ 2 *
                ((fracLogSymbol s ξ + 2 * c₀) * ‖bochnerFourier (φ j) ξ‖ ^ 2)) volume := by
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
                      (2 * c₀) * ‖bochnerFourier (φ m) ξ‖ ^ 2 := by ext ξ; ring
                rw [h_eq2]
                exact (hspec.mem_energy m).2.add ((hφ2 m).const_mul _)
              exact (hm_int.const_mul _).add ih
          refine hsum_dom.mono' ?_ ?_
          · exact (hmeas_sym.norm.aestronglyMeasurable.mul (hSz_aemeas.norm.pow 2))
          · filter_upwards with ξ
            rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _))]
            exact h_bound ξ
        have h_abs_vz_int : Integrable (fun ξ : E ↦
            |fracLogSymbol s ξ| * ‖bochnerFourier vz ξ‖ ^ 2) volume := by
          have hdom : Integrable (fun ξ : E ↦
              fracLogSymbol s ξ * ‖bochnerFourier vz ξ‖ ^ 2 +
                (2 * c₀) * ‖bochnerFourier vz ξ‖ ^ 2) volume :=
            ((hv_energy z).2.add (hv2.const_mul (2 * c₀))).congr (.of_forall fun _ ↦ rfl)
          refine hdom.mono' ?_ ?_
          · exact (hmeas_sym.norm.aestronglyMeasurable.mul
              (hv_hat_mem.aestronglyMeasurable.norm.pow 2))
          · filter_upwards with ξ
            rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _))]
            have hsym := h_abs_sym ξ
            calc |fracLogSymbol s ξ| * ‖bochnerFourier vz ξ‖ ^ 2
                ≤ (fracLogSymbol s ξ + 2 * c₀) * ‖bochnerFourier vz ξ‖ ^ 2 := by gcongr
              _ = fracLogSymbol s ξ * ‖bochnerFourier vz ξ‖ ^ 2 +
                    (2 * c₀) * ‖bochnerFourier vz ξ‖ ^ 2 := by ring
        refine ((h_abs_vz_int.const_mul 2).add (h_abs_Sz_int.const_mul 2)).mono' ?_ ?_
        · have hvzk_eq : bochnerFourier (projPlaneWave Ω φ σ k z) =
              fun ξ ↦ bochnerFourier vz ξ - Sz ξ := funext hvzk_hat
          rw [hvzk_eq]
          have hdiff_aemeas : AEStronglyMeasurable
              (fun ξ : E ↦ ‖bochnerFourier vz ξ - Sz ξ‖ ^ 2) volume :=
            ((hv_hat_mem.aestronglyMeasurable.sub hSz_aemeas).norm.pow 2).congr
              (.of_forall fun _ ↦ rfl)
          exact hmeas_sym.aestronglyMeasurable.mul hdiff_aemeas
        · filter_upwards with ξ
          simp only [Pi.add_apply]
          rw [Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (sq_nonneg (‖bochnerFourier (projPlaneWave Ω φ σ k z) ξ‖)),
            hvzk_hat ξ]
          have h1 : ‖bochnerFourier vz ξ - Sz ξ‖ ^ 2 ≤
              2 * ‖bochnerFourier vz ξ‖ ^ 2 + 2 * ‖Sz ξ‖ ^ 2 := by
            have := norm_sub_le (bochnerFourier vz ξ) (Sz ξ)
            nlinarith [norm_nonneg (bochnerFourier vz ξ), norm_nonneg (Sz ξ),
              norm_nonneg (bochnerFourier vz ξ - Sz ξ),
              sq_nonneg (‖bochnerFourier vz ξ‖ - ‖Sz ξ‖)]
          have hnn : 0 ≤ |fracLogSymbol s ξ| := abs_nonneg _
          calc |fracLogSymbol s ξ| * ‖bochnerFourier vz ξ - Sz ξ‖ ^ 2
              ≤ |fracLogSymbol s ξ| *
                  (2 * ‖bochnerFourier vz ξ‖ ^ 2 + 2 * ‖Sz ξ‖ ^ 2) :=
                mul_le_mul_of_nonneg_left h1 hnn
            _ = 2 * (|fracLogSymbol s ξ| * ‖bochnerFourier vz ξ‖ ^ 2) +
                2 * (|fracLogSymbol s ξ| * ‖Sz ξ‖ ^ 2) := by ring
    · intro j hj
      have h_eq : (fun x : E ↦ starRingEnd ℂ (φ j x) * projPlaneWave Ω φ σ k z x) =
          fun x : E ↦ starRingEnd ℂ (φ j x) * planeWaveCutoff Ω σ z x -
            ∑ i ∈ Finset.range k, projCoeff Ω φ σ i z * (starRingEnd ℂ (φ j x) * φ i x) := by
        ext x
        rw [projPlaneWave_def, mul_sub, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      have hv_on : IntegrableOn (fun x : E ↦
          starRingEnd ℂ (φ j x) * planeWaveCutoff Ω σ z x) Ω volume := by
        refine (((hspec.mem_energy j).1.restrict Ω).integrable one_le_two).norm.mono' ?_ ?_
        · exact ((hspec.mem_energy j).1.aestronglyMeasurable.star.mul
            (hv_energy z).1.aestronglyMeasurable).restrict
        · filter_upwards [ae_restrict_mem hΩ_meas] with x _
          rw [norm_mul, RCLike.norm_conj, planeWaveCutoff_def, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (domainCutoff_nonneg Ω σ x), Complex.norm_exp]
          have hre : (-Complex.I * (⟪x, z⟫_ℝ : ℂ)).re = 0 := by simp
          rw [hre, Real.exp_zero, mul_one]
          exact mul_le_of_le_one_right (norm_nonneg _) (domainCutoff_le_one Ω σ x)
      have h_pair_int : ∀ i : ℕ, IntegrableOn (fun x : E ↦
          projCoeff Ω φ σ i z * (starRingEnd ℂ (φ j x) * φ i x)) Ω volume := by
        intro i
        have h_in : IntegrableOn (fun x : E ↦ starRingEnd ℂ (φ j x) * φ i x) Ω volume := by
          have h_ae : (fun x : E ↦ starRingEnd ℂ (φ j x) * φ i x) =ᵐ[volume.restrict Ω]
              fun x : E ↦ ⟪b j x, b i x⟫_ℂ := by
            filter_upwards [hb j, hb i] with x hbj hbi
            rw [hbj, hbi, RCLike.inner_apply, mul_comm]
          exact (L2.integrable_inner (b j) (b i)).congr h_ae.symm
        exact h_in.const_mul _
      have h_sum_int_of : ∀ S : Finset ℕ, IntegrableOn (fun x : E ↦ ∑ i ∈ S,
          projCoeff Ω φ σ i z * (starRingEnd ℂ (φ j x) * φ i x)) Ω volume := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp
        | @insert m s' hm ih =>
          have h1 : (fun x : E ↦ ∑ i ∈ insert m s',
              projCoeff Ω φ σ i z * (starRingEnd ℂ (φ j x) * φ i x)) =
              fun x : E ↦ projCoeff Ω φ σ m z * (starRingEnd ℂ (φ j x) * φ m x) +
                ∑ i ∈ s', projCoeff Ω φ σ i z * (starRingEnd ℂ (φ j x) * φ i x) := by
            ext x; exact Finset.sum_insert hm
          rw [h1]; exact (h_pair_int m).add ih
      have h_sum_eval : ∫ x in Ω, ∑ i ∈ Finset.range k,
          projCoeff Ω φ σ i z * (starRingEnd ℂ (φ j x) * φ i x) =
          ∑ i ∈ Finset.range k, projCoeff Ω φ σ i z *
            ∫ x in Ω, starRingEnd ℂ (φ j x) * φ i x := by
        induction Finset.range k using Finset.induction_on with
        | empty => simp
        | @insert m s' hm ih =>
          have h1 : (fun x : E ↦ ∑ i ∈ insert m s',
              projCoeff Ω φ σ i z * (starRingEnd ℂ (φ j x) * φ i x)) =
              fun x : E ↦ projCoeff Ω φ σ m z * (starRingEnd ℂ (φ j x) * φ m x) +
                ∑ i ∈ s', projCoeff Ω φ σ i z * (starRingEnd ℂ (φ j x) * φ i x) := by
            ext x; exact Finset.sum_insert hm
          rw [h1, integral_add (h_pair_int m) (h_sum_int_of s'), integral_const_mul,
            ih, Finset.sum_insert hm]
      have h_orth_ij : ∀ i : ℕ, ∫ x in Ω, starRingEnd ℂ (φ j x) * φ i x =
          if j = i then 1 else 0 := by
        intro i
        have h_in : ∫ x in Ω, starRingEnd ℂ (φ j x) * φ i x = ⟪b j, b i⟫_ℂ := by
          rw [L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [hb j, hb i] with x hbj hbi
          rw [hbj, hbi, RCLike.inner_apply, mul_comm]
        rw [h_in, orthonormal_iff_ite.mp b.orthonormal j i]
      rw [h_eq, integral_sub hv_on (h_sum_int_of (Finset.range k)), h_sum_eval]
      simp only [h_orth_ij, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.mem_range.mpr hj, ↓reduceIte]
      rw [projCoeff_def]
      ring
  have hBr_meas : MeasurableSet (ball (0 : E) r) := measurableSet_ball
  have hBr_fin : volume (ball (0 : E) r) ≠ ⊤ := measure_ball_lt_top.ne
  have hl2_id := (projPlaneWave_l2_norm_sq (σ := σ) hΩ_meas hΩ_fin hspec k hr).1
  have he_id := projPlaneWave_energy_re (r := r) hΩ_open hΩ_bdd hs0 hs1 hspec k hσ
  have ha_sq_int : ∀ j : ℕ, IntegrableOn (fun z : E ↦ ‖projCoeff Ω φ σ j z‖ ^ 2)
      (ball (0 : E) r) volume := by
    intro j
    refine (integrableOn_const (C := volume.real Ω) hBr_fin).mono' ?_ ?_
    · exact ((projCoeff_measurable hΩ_meas hΩ_fin (fun i ↦ (hspec.mem_energy i).1)
        σ j).norm.pow_const 2).aestronglyMeasurable.restrict
    · filter_upwards [ae_restrict_mem hBr_meas] with z _
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact norm_projCoeff_sq_le_volume hΩ_meas hΩ_fin hspec σ j z
  have h_sum_a_int : IntegrableOn (fun z : E ↦
      ∑ j ∈ Finset.range k, ‖projCoeff Ω φ σ j z‖ ^ 2) (ball (0 : E) r) volume := by
    induction Finset.range k using Finset.induction_on with
    | empty => simp
    | @insert m s' hm ih =>
      have h1 : (fun z : E ↦ ∑ j ∈ insert m s', ‖projCoeff Ω φ σ j z‖ ^ 2) =
          fun z : E ↦ ‖projCoeff Ω φ σ m z‖ ^ 2 + ∑ j ∈ s', ‖projCoeff Ω φ σ j z‖ ^ 2 := by
        ext z; exact Finset.sum_insert hm
      rw [h1]; exact (ha_sq_int m).add ih
  have h_lhs_int : IntegrableOn (fun z : E ↦
      lam k * ∫ x in Ω, ‖projPlaneWave Ω φ σ k z x‖ ^ 2) (ball (0 : E) r) volume := by
    have h_eq : (fun z : E ↦ lam k * ∫ x in Ω, ‖projPlaneWave Ω φ σ k z x‖ ^ 2) =
        fun z : E ↦ lam k * ((∫ y in Ω, (domainCutoff Ω σ y) ^ 2) -
          ∑ j ∈ Finset.range k, ‖projCoeff Ω φ σ j z‖ ^ 2) := by
      ext z
      have hv_mem : MemLp (planeWaveCutoff Ω σ z) 2 (volume.restrict Ω) :=
        (hv_energy z).1.restrict Ω
      let vL2 : Lp ℂ 2 (volume.restrict Ω) := hv_mem.toLp (planeWaveCutoff Ω σ z)
      let pL2 : Lp ℂ 2 (volume.restrict Ω) :=
        ∑ j ∈ Finset.range k, projCoeff Ω φ σ j z • b j
      have ha_inner : ∀ j : ℕ, projCoeff Ω φ σ j z = ⟪b j, vL2⟫_ℂ := by
        intro j; rw [projCoeff_def, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hb j, hv_mem.coeFn_toLp] with x hbx hvx
        rw [hbx, hvx, RCLike.inner_apply, mul_comm]
      have hp_orth : ⟪pL2, vL2 - pL2⟫_ℂ = 0 := by
        dsimp [pL2]; rw [sum_inner]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [inner_smul_left, inner_sub_right, inner_sum]
        have h_sum_b : ∑ i ∈ Finset.range k, ⟪b j, projCoeff Ω φ σ i z • b i⟫_ℂ =
            projCoeff Ω φ σ j z := by
          simp only [inner_smul_right, orthonormal_iff_ite.mp b.orthonormal, mul_ite, mul_one,
            mul_zero, Finset.sum_ite_eq, hj, ↓reduceIte]
        rw [h_sum_b, ← ha_inner j, sub_self, mul_zero]
      have hpyth : ‖vL2‖ ^ 2 = ‖vL2 - pL2‖ ^ 2 + ‖pL2‖ ^ 2 := by
        have h1 : ‖vL2‖ ^ 2 = (⟪pL2 + (vL2 - pL2), pL2 + (vL2 - pL2)⟫_ℂ).re := by
          rw [add_sub_cancel, ← RCLike.re_to_complex, inner_self_eq_norm_sq_to_K]; norm_cast
        rw [h1, inner_add_left, inner_add_right, inner_add_right, hp_orth,
          ← inner_conj_symm (vL2 - pL2) pL2, hp_orth, map_zero, add_zero, zero_add,
          Complex.add_re, ← RCLike.re_to_complex, ← RCLike.re_to_complex,
          inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
        norm_cast; ring
      have hv_norm : ‖vL2‖ ^ 2 = ∫ y in Ω, (domainCutoff Ω σ y) ^ 2 := by
        have hre : ‖vL2‖ ^ 2 = (⟪vL2, vL2⟫_ℂ).re := by
          rw [← RCLike.re_to_complex, inner_self_eq_norm_sq_to_K]; norm_cast
        rw [hre, L2.inner_def, ← Complex.reCLM_apply,
          ← Complex.reCLM.integral_comp_comm (L2.integrable_inner vL2 vL2)]
        refine integral_congr_ae ?_
        filter_upwards [hv_mem.coeFn_toLp] with y hy
        rw [hy, Complex.reCLM_apply, ← RCLike.re_to_complex, inner_self_eq_norm_sq_to_K]
        norm_cast
        rw [planeWaveCutoff_def, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (domainCutoff_nonneg Ω σ y), Complex.norm_exp]
        have hre2 : (-Complex.I * (⟪y, z⟫_ℝ : ℂ)).re = 0 := by simp
        rw [hre2, Real.exp_zero, mul_one]
      have hdiff_norm : ‖vL2 - pL2‖ ^ 2 = ∫ x in Ω, ‖projPlaneWave Ω φ σ k z x‖ ^ 2 := by
        have hre : ‖vL2 - pL2‖ ^ 2 = (⟪vL2 - pL2, vL2 - pL2⟫_ℂ).re := by
          rw [← RCLike.re_to_complex, inner_self_eq_norm_sq_to_K]; norm_cast
        rw [hre, L2.inner_def, ← Complex.reCLM_apply,
          ← Complex.reCLM.integral_comp_comm (L2.integrable_inner (vL2 - pL2) (vL2 - pL2))]
        have h_coe_p : (⇑pL2 : E → ℂ) =ᵐ[volume.restrict Ω]
            fun x : E ↦ ∑ j ∈ Finset.range k, projCoeff Ω φ σ j z * φ j x := by
          dsimp [pL2]
          induction Finset.range k using Finset.induction_on with
          | empty =>
            filter_upwards [Lp.coeFn_zero ℂ 2 (volume.restrict Ω)] with x hx
            simp only [Finset.sum_empty]
            rw [hx]; rfl
          | @insert m s' hm ih =>
            filter_upwards [Lp.coeFn_add (projCoeff Ω φ σ m z • b m)
                (∑ j ∈ s', projCoeff Ω φ σ j z • b j),
              Lp.coeFn_smul (projCoeff Ω φ σ m z) (b m), hb m, ih] with x hadd hsmul hbm hsx
            rw [Finset.sum_insert hm, hadd, Pi.add_apply, hsmul, Pi.smul_apply, hbm, hsx,
              Finset.sum_insert hm, smul_eq_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub vL2 pL2, hv_mem.coeFn_toLp, h_coe_p] with x hsub hvx hpx
        rw [hsub, Pi.sub_apply, hvx, hpx, Complex.reCLM_apply, ← RCLike.re_to_complex,
          inner_self_eq_norm_sq_to_K]
        norm_cast
        rw [← projPlaneWave_def]
      have hp_norm : ‖pL2‖ ^ 2 = ∑ j ∈ Finset.range k, ‖projCoeff Ω φ σ j z‖ ^ 2 := by
        dsimp [pL2]
        induction Finset.range k using Finset.induction_on with
        | empty => simp
        | @insert m s' hm ih =>
          rw [Finset.sum_insert hm, Finset.sum_insert hm]
          have horth : ⟪projCoeff Ω φ σ m z • b m,
              ∑ j ∈ s', projCoeff Ω φ σ j z • b j⟫_ℂ = 0 := by
            rw [inner_sum]
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            have hne : m ≠ j := fun h_eq ↦ hm (h_eq ▸ hj)
            rw [inner_smul_left, inner_smul_right, b.orthonormal.2 hne, mul_zero, mul_zero]
          have horth2 : ⟪∑ j ∈ s', projCoeff Ω φ σ j z • b j,
              projCoeff Ω φ σ m z • b m⟫_ℂ = 0 := by
            rw [← inner_conj_symm, horth, map_zero]
          have h1 : ‖projCoeff Ω φ σ m z • b m + ∑ j ∈ s', projCoeff Ω φ σ j z • b j‖ ^ 2 =
              (⟪projCoeff Ω φ σ m z • b m + ∑ j ∈ s', projCoeff Ω φ σ j z • b j,
                projCoeff Ω φ σ m z • b m + ∑ j ∈ s', projCoeff Ω φ σ j z • b j⟫_ℂ).re := by
            rw [← RCLike.re_to_complex, inner_self_eq_norm_sq_to_K]; norm_cast
          rw [h1, inner_add_left, inner_add_right, inner_add_right, horth, horth2,
            add_zero, zero_add, Complex.add_re, ← RCLike.re_to_complex, ← RCLike.re_to_complex,
            inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
          norm_cast
          rw [norm_smul, mul_pow, b.orthonormal.1 m, one_pow, mul_one, ih]
      congr 1; linarith
    rw [h_eq]
    exact (((integrableOn_const (C := ∫ y in Ω, (domainCutoff Ω σ y) ^ 2) hBr_fin).sub
      h_sum_a_int).const_mul (lam k)).congr (.of_forall fun _ ↦ rfl)
  have h_rhs_int : IntegrableOn (fun z : E ↦
      (fracLogEnergyForm s (projPlaneWave Ω φ σ k z)
        (projPlaneWave Ω φ σ k z)).re) (ball (0 : E) r) volume := by
    have h_first_int :=
      integrableOn_ball_integral_fracLogSymbol_planeWaveCutoff hΩ_open hΩ_bdd hs0 hs1 (r := r) hσ
    have h_sum_lam_int : IntegrableOn (fun z : E ↦
        ∑ j ∈ Finset.range k, lam j * ‖projCoeff Ω φ σ j z‖ ^ 2) (ball (0 : E) r) volume := by
      induction Finset.range k using Finset.induction_on with
      | empty => simp
      | @insert m s' hm ih =>
        have h1 : (fun z : E ↦ ∑ j ∈ insert m s', lam j * ‖projCoeff Ω φ σ j z‖ ^ 2) =
            fun z : E ↦ lam m * ‖projCoeff Ω φ σ m z‖ ^ 2 +
              ∑ j ∈ s', lam j * ‖projCoeff Ω φ σ j z‖ ^ 2 := by
          ext z; exact Finset.sum_insert hm
        rw [h1]; exact ((ha_sq_int m).const_mul _).add ih
    have h_eq_rhs : (fun z : E ↦
        (fracLogEnergyForm s (projPlaneWave Ω φ σ k z)
          (projPlaneWave Ω φ σ k z)).re) =
        fun z : E ↦ (∫ ξ : E, fracLogSymbol s ξ * ‖bochnerFourier (planeWaveCutoff Ω σ z) ξ‖ ^ 2) -
          ∑ j ∈ Finset.range k, lam j * ‖projCoeff Ω φ σ j z‖ ^ 2 :=
      funext (re_fracLogEnergyForm_projPlaneWave hΩ_meas hΩ_fin hs0 hmeas_sym hspec k hv_energy)
    rw [h_eq_rhs]
    exact (h_first_int.sub h_sum_lam_int).congr (.of_forall fun _ ↦ rfl)
  have h_int_mono := setIntegral_mono_on h_lhs_int h_rhs_int hBr_meas fun z _ ↦ h_rr_z z
  rw [integral_const_mul, hl2_id, he_id] at h_int_mono
  exact h_int_mono

end BallRayleighRitz

end Papers.arxiv_2603_14250
