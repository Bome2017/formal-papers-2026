module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksii Kachaiev, Luc Brogat-Motte, Silvia
   Villa, Lorenzo Rosasco, "Markov Chain Convergence in Kernel-Induced Geometry",
   arXiv:2610.13916 (v1), https://arxiv.org/abs/2610.13916. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13916.PoissonMartingale

import PaperLib.Probability.MarkovChain.SpectralGapBernstein.JiangBernstein
import PaperLib.Probability.Martingale.PinelisBernstein.Concentration
import Mathlib.MeasureTheory.Measure.Prokhorov
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# High-Probability and Almost-Sure Convergence of Empirical Occupation Measures in MMD

This module establishes the main convergence rates and ergodic limit theorems for empirical
occupation measures of discrete-time Markov chains in feature-induced maximum mean discrepancy
(MMD) geometry from Section 3.2 and Appendix C.2–C.4 of Kachaiev, Brogat-Motte, Villa, and Rosasco
(`arXiv:2610.13916v1`):

1. **Non-stationary and stationary high-probability MMD bounds with spectral gap**:
   combining the Bochner Poisson martingale decomposition (`poissonSolution`,
   `poissonMartingaleDiff`), the Hilbert-space Localized Pinelis–Bernstein
   inequality, and the Jiang–Sun–Fan scalar Markov
   Bernstein inequality yields variance-adaptive $O(\sqrt{\tau_{\mathrm{rel}} / T}) + O(1 / T)$
   high-probability bounds for both burn-in non-stationary trajectories with $L^p(\pi)$ initial
   densities (`measureReal_mmd_empiricalBurnInOccupationMeasure_gt_le`) and
   stationary trajectories (`measureReal_mmd_empiricalOccupationMeasure_gt_le`),
   together with sharpened centered-feature versions and the uniformly bounded one-step MMD
   contraction specialization.
2. **Kipnis–Varadhan stationary and reversible eigenfunction variance formulas**:
   exact finite-horizon second-moment and variance identities for centered $L^2(\pi)$
   eigenfunctions $P f = \rho f$, together with the asymptotic Kipnis–Varadhan limit
   $\lim_{T \to \infty} T\,\mathrm{Var}_\pi\bigl(\frac{1}{T}\sum_{t=0}^{T-1} f(X_t)\bigr) =
   \frac{1 + \rho}{1 - \rho}\,\|f\|_\pi^2$.
3. **High-probability MMD concentration without spectral gap**:
   from uniform geometric MMD relaxation alone (without `P.Invariant π` or spectral gap),
   worst-case predictable-variation control $V_u \le \tau_\theta^2$ gives universal $O(1/\sqrt{T})$
   high-probability bounds from arbitrary initial distributions
   (`measureReal_mmd_empiricalOccupationMeasure_gt_le_noGap`).
4. **Almost-sure MMD convergence, characteristic kernels, and weak convergence**:
   Borel–Cantelli yields $\mathrm{MMD}_\phi(\hat{\mu}_T, \pi) \to 0$ almost surely
   (`ae_tendsto_mmd_empiricalOccupationMeasure`), and on compact Hausdorff Borel
   state spaces with continuous characteristic kernel $k(x, y) = \langle \phi(x), \phi(y) \rangle$,
   the kernel mean embedding is a closed topological embedding on `ProbabilityMeasure X` so that
   $\hat{\mu}_T \to \pi$ weakly almost surely
   (`ae_tendsto_empiricalOccupationProbMeasure`).

## Main declarations

- `measureReal_mmd_empiricalBurnInOccupationMeasure_gt_centered_le`,
  `measureReal_mmd_empiricalBurnInOccupationMeasure_gt_le`,
  `le_measureReal_mmd_empiricalBurnInOccupationMeasure_le`.
- `measureReal_mmd_empiricalOccupationMeasure_gt_centered_le`,
  `measureReal_mmd_empiricalOccupationMeasure_gt_le`,
  `le_measureReal_mmd_empiricalOccupationMeasure_le`,
  `measureReal_mmd_empiricalOccupationMeasure_gt_le_of_oneStep_contraction`.
- `integral_sq_empiricalMean_markovChainLaw_of_eigenfunction`,
  `variance_empiricalMean_markovChainLaw_of_eigenfunction`,
  `tendsto_mul_variance_empiricalMean_markovChainLaw_of_eigenfunction`.
- `measureReal_mmd_empiricalBurnInOccupationMeasure_gt_le_noGap`,
  `measureReal_mmd_empiricalOccupationMeasure_gt_le_noGap`,
  `le_measureReal_mmd_empiricalOccupationMeasure_le_noGap`.
- `ae_tendsto_mmd_empiricalOccupationMeasure`,
  `IsCharacteristicKernel`, `isCharacteristicKernel_of_isUniversalKernel`,
  `not_isCharacteristicKernel_const_one_bool`,
  `isClosedEmbedding_meanEmbedding_probabilityMeasure`,
  `tendsto_probabilityMeasure_iff_tendsto_mmd`,
  `empiricalOccupationProbMeasure`,
  `ae_tendsto_empiricalOccupationProbMeasure`.

## Source correspondence

- `convergence_rate.tex` & `main_proof.tex`:
  - `\label{thm:mmd-occupation-measure-whp}`:
    `measureReal_mmd_empiricalOccupationMeasure_gt_le`,
    `le_measureReal_mmd_empiricalOccupationMeasure_le`.
  - Centered-feature sharpening & bounded one-step contraction specialization
    (`convergence_rate.tex:18-30`):
    `measureReal_mmd_empiricalOccupationMeasure_gt_centered_le`,
    `measureReal_mmd_empiricalOccupationMeasure_gt_le_of_oneStep_contraction`.
  - Kipnis–Varadhan eigenfunction variance & asymptotic limit (`convergence_rate.tex:68-80`):
    `integral_sq_empiricalMean_markovChainLaw_of_eigenfunction`,
    `variance_empiricalMean_markovChainLaw_of_eigenfunction`,
    `tendsto_mul_variance_empiricalMean_markovChainLaw_of_eigenfunction`.
- `non_stationary.tex` & `non_stationary_proof.tex`:
  - `\label{thm:mmd-occupation-measure-whp-nonstationary}`:
    `measureReal_mmd_empiricalBurnInOccupationMeasure_gt_centered_le`,
    `measureReal_mmd_empiricalBurnInOccupationMeasure_gt_le`,
    `le_measureReal_mmd_empiricalBurnInOccupationMeasure_le`.
- `bounded_corollary.tex` & `nogap_corollary_proof.tex`:
  - `\label{cor:no-gap}`:
    `measureReal_mmd_empiricalBurnInOccupationMeasure_gt_le_noGap`,
    `measureReal_mmd_empiricalOccupationMeasure_gt_le_noGap`,
    `le_measureReal_mmd_empiricalOccupationMeasure_le_noGap`.
- `convergence_as.tex`:
  - `\label{cor:mmd-occupation-weak-as}`:
    `ae_tendsto_mmd_empiricalOccupationMeasure`,
    `IsCharacteristicKernel`, `isCharacteristicKernel_of_isUniversalKernel`,
    `ae_tendsto_empiricalOccupationProbMeasure`.
-/

@[expose] public section

open Filter Finset ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2610_13916

open MeasureTheory

/-! ### 1. Non-stationary and stationary high-probability MMD concentration with spectral gap -/

section SpectralGapMMDConcentration

variable {X Ω H : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Sharpened non-stationary high-probability MMD bound (centered feature scale)**:
for a Markov chain with positive absolute $L^2(\pi)$ spectral gap (`markovSpectralRadius P hπ < 1`),
`IsUniformMMDRelaxed P π ϕ C θ`, initial law $\nu \ll \pi$ with finite $L^p(\pi)$ density
($1 < p \le \infty$), burn-in $t_0 \in \mathbb{N}$, horizon $T \ge 1$, and $\delta \in (0, 1)$,
the burn-in empirical occupation measure $\hat{\mu}_{T, t_0}$ concentrates around $\pi$ with
centered feature scale $\sqrt{\int \|\phi - m_\phi(\pi)\|_{\mathcal{H}}^2\,\mathrm{d}\pi}$. -/
theorem measureReal_mmd_empiricalBurnInOccupationMeasure_gt_centered_le
    (P : Kernel X X) [IsMarkovKernel P]
    {ν π : Measure X} [IsProbabilityMeasure ν] [IsProbabilityMeasure π]
    {μ : Measure Ω} {Y : ℕ → Ω → X}
    (hY : HasLaw (fun ω n ↦ Y n ω) (markovChainLaw ν P) μ)
    (hπ : P.Invariant π) (hgap : markovSpectralRadius P hπ < 1)
    (hνπ : ν ≪ π) {p : ℝ≥0∞} (hp1 : 1 < p) (hfin : eLpNorm (ν.rnDeriv π) p π < ∞)
    {ϕ : X → H} {C θ : ℝ} (hrel : IsUniformMMDRelaxed P π ϕ C θ) (hϕ : StronglyMeasurable ϕ)
    (t₀ : ℕ) {T : ℕ} (hT : 1 ≤ T) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let τ_rel := markovRelaxationTime P hπ
    let τ_θ := mmdRelaxationScale C θ
    let D := rnDerivLpNorm ((P ^ t₀ : Kernel X X) ∘ₘ ν) π p
    μ.real {ω |
      2 * Real.sqrt (∫ x, ‖ϕ x - meanEmbedding ϕ π‖ ^ 2 ∂π) *
          Real.sqrt (τ_rel * Real.log (4 / δ) / T) +
        12 * τ_θ * Real.sqrt (τ_rel * holderConjReal p * Real.log (4 / δ) *
          Real.log (4 * D / δ)) / T <
          mmd ϕ (empiricalBurnInOccupationMeasure (fun n ↦ Y n ω) T t₀) π} ≤ δ := by
  intro τ_rel τ_θ D
  let q := holderConjReal p
  let L_δ := Real.log (4 / δ)
  let L_νδ := Real.log (4 * D / δ)
  let s_ϕ := Real.sqrt (∫ x, ‖ϕ x - meanEmbedding ϕ π‖ ^ 2 ∂π)
  have hr := isUniformMMDRelaxed_iff.mp hrel
  have hπ_int : Integrable ϕ π := hr.2.2.2.2.1
  have hT_pos : (0 : ℝ) < (T : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hT))
  have hτ_rel_ge : 1 ≤ τ_rel := one_le_markovRelaxationTime hgap
  have hq_ge : 1 ≤ q := one_le_holderConjReal hp1
  obtain ⟨hν_t0_ac, hfin_t0, _⟩ := rnDerivLpNorm_comp_pow_le P hπ hνπ hp1.le hfin t₀
  have hD_ge : 1 ≤ D := one_le_rnDerivLpNorm hν_t0_ac hp1.le hfin_t0
  have h4δ : (4 : ℝ) < 4 / δ := by rw [lt_div_iff₀ hδ0]; linarith
  have hL_δ_gt_log4 : Real.log 4 < L_δ := Real.log_lt_log (by norm_num) h4δ
  have hL_δ_pos : 0 < L_δ :=
    lt_trans (lt_trans (by norm_num) thirteen_div_ten_lt_log_four) hL_δ_gt_log4
  have hL_δ_le_νδ : L_δ ≤ L_νδ :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by linarith) hδ0.le)
  have hL_νδ_pos : 0 < L_νδ := lt_of_lt_of_le hL_δ_pos hL_δ_le_νδ
  have hs_ϕ_nonneg : 0 ≤ s_ϕ := Real.sqrt_nonneg _
  let B : ℝ := 2 * s_ϕ * Real.sqrt (τ_rel * L_δ / T) +
    12 * τ_θ * Real.sqrt (τ_rel * q * L_δ * L_νδ) / T
  rcases eq_or_lt_of_le hr.1 with rfl | hC_pos
  · have hτ0 : τ_θ = 0 := by
      rw [show τ_θ = mmdRelaxationScale 0 θ from rfl, mmdRelaxationScale_def, zero_div]
    have hB_nonneg : 0 ≤ B := by dsimp only [B]; rw [hτ0]; positivity
    have hmmd0 : ∀ ω : Ω,
        mmd ϕ (empiricalBurnInOccupationMeasure (fun n ↦ Y n ω) T t₀) π = 0 := fun ω ↦ by
      rw [mmd_empiricalBurnInOccupationMeasure_eq hϕ hπ_int _ T t₀]
      have hconst : ∀ x : X, ϕ x = meanEmbedding ϕ π := fun x ↦
        sub_eq_zero.mp (norm_le_zero_iff.mp (hrel.norm_sub_meanEmbedding_le x))
      simp_rw [hconst]
      rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
        inv_mul_cancel₀ hT_pos.ne', one_smul, sub_self, norm_zero]
    have hempty : {ω : Ω | B < mmd ϕ (empiricalBurnInOccupationMeasure (fun n ↦ Y n ω) T t₀) π} =
        ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt, hmmd0]
      exact hB_nonneg
    rw [hempty, measureReal_empty]
    exact hδ0.le
  have hτ_θ_pos : 0 < τ_θ := div_pos hC_pos (sub_pos.mpr hr.2.2.1)
  rw [measureReal_mmd_burnIn_gt_eq_path hY hϕ hπ_int T t₀ B]
  let ν₀ : Measure X := (P ^ t₀ : Kernel X X) ∘ₘ ν
  let P_law : Measure (ℕ → X) := markovChainLaw ν₀ P
  let V := poissonCondVar P π ϕ
  let fV : ℕ → X → ℝ := fun _ x ↦ V x - ∫ y, V y ∂π
  let cV : ℝ := 4 * τ_θ ^ 2
  have hcV_pos : 0 < cV := by positivity
  have hV_int : Integrable V π :=
    (MemLp.of_bound (hrel.measurable_poissonCondVar hϕ).aestronglyMeasurable cV
      (ae_of_all π fun x ↦ by
        rw [Real.norm_of_nonneg (poissonCondVar_nonneg P π ϕ x)]
        exact hrel.poissonCondVar_le_four_mul_sq hϕ x)).integrable one_le_two
  have hmean_V_nonneg : 0 ≤ ∫ y, V y ∂π := integral_nonneg fun y ↦ poissonCondVar_nonneg P π ϕ y
  have hmean_V_le : ∫ y, V y ∂π ≤ cV := by
    calc ∫ y, V y ∂π ≤ ∫ _, cV ∂π :=
          integral_mono hV_int (integrable_const cV) (hrel.poissonCondVar_le_four_mul_sq hϕ)
      _ = cV := by simp [probReal_univ]
  have hfV_meas : ∀ t < T, Measurable (fV t) := fun _ _ ↦
    (hrel.measurable_poissonCondVar hϕ).sub measurable_const
  have hfV_mean : ∀ t < T, ∫ x, fV t x ∂π = 0 := fun _ _ ↦ by
    dsimp only [fV]
    rw [integral_sub hV_int (integrable_const _), integral_const, probReal_univ, smul_eq_mul,
      one_mul, sub_self]
  have hfV_bdd : ∀ t < T, ∀ x, |fV t x| ≤ cV := fun _ _ x ↦ by
    dsimp only [fV]; rw [abs_le]
    have hVx0 := poissonCondVar_nonneg P π ϕ x
    have hVx_le := hrel.poissonCondVar_le_four_mul_sq hϕ x
    constructor <;> linarith
  have hLaw_id : HasLaw (fun (η : ℕ → X) n ↦ η n) (markovChainLaw ν₀ P) P_law :=
    ⟨measurable_id.aemeasurable, Measure.map_id⟩
  have hJiang := measureReal_sum_gt_quantile_le_jiangBernstein_nonstationary P hLaw_id hπ hgap
    hν_t0_ac hp1 hfin_t0 hT hcV_pos hfV_meas hfV_mean hfV_bdd
    (by linarith : 0 < δ / 4) (by linarith : δ / 4 < 1)
  let V_env : ℝ :=
    2 * τ_rel * (Real.sqrt T * s_ϕ + 2 * Real.sqrt (5 * q * L_νδ) * τ_θ) ^ 2
  have hV_env_pos : 0 < V_env := by positivity
  set ρ := markovSpectralRadius P hπ
  have hρ0 : 0 ≤ ρ := markovSpectralRadius_nonneg P hπ
  let σT_sq : ℝ := (∑ _t ∈ Finset.range T, ∫ x, (V x - ∫ y, V y ∂π) ^ 2 ∂π) / (T : ℝ)
  have hL_eq : Real.log (rnDerivLpNorm ν₀ π p / (δ / 4)) = L_νδ := by
    congr 1; dsimp only [D, ν₀]; ring
  have hs_sq : s_ϕ ^ 2 = ∫ x, ‖ϕ x - meanEmbedding ϕ π‖ ^ 2 ∂π :=
    Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  have hmV_le : ∫ y, V y ∂π ≤ jiangAlpha1 ρ * s_ϕ ^ 2 := by
    rw [hs_sq]; exact hrel.integral_poissonCondVar_le_centered hπ hgap hϕ
  have hσ_le : σT_sq ≤ 4 * τ_θ ^ 2 * jiangAlpha1 ρ * s_ϕ ^ 2 := by
    dsimp only [σT_sq]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel_left₀ _ hT_pos.ne', hs_sq]
    exact hrel.integral_poissonCondVar_centered_sq_le hπ hgap hϕ
  have hQ_le_V_env :
      (T : ℝ) * (∫ y, V y ∂π) +
        (Real.sqrt (2 * (T : ℝ) * jiangAlpha1 ρ * q * σT_sq * L_νδ) +
          2 * jiangAlpha2 ρ * q * cV * L_νδ) ≤ V_env := by
    dsimp only [V_env, τ_rel, cV]
    rw [markovRelaxationTime_def]
    exact quadVar_quantile_le_envelope hρ0 hgap hτ_θ_pos.le hq_ge hL_νδ_pos hs_ϕ_nonneg hmV_le hσ_le
  have hV_sum_tail : P_law.real {η | V_env < ∑ k ∈ Finset.range T, V (η k)} ≤ δ / 4 := by
    have hsub : {η : ℕ → X | V_env < ∑ k ∈ Finset.range T, V (η k)} ⊆
        {η : ℕ → X | Real.sqrt (2 * (T : ℝ) * jiangAlpha1 ρ * q * σT_sq * L_νδ) +
            2 * jiangAlpha2 ρ * q * cV * L_νδ <
          ∑ k ∈ Finset.range T, fV k (η k)} := fun η hη ↦ by
      have hsum_fV : ∑ k ∈ Finset.range T, fV k (η k) =
          (∑ k ∈ Finset.range T, V (η k)) - (T : ℝ) * ∫ y, V y ∂π := by
        dsimp only [fV]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [Set.mem_ofPred_eq, hsum_fV]
      rw [Set.mem_ofPred_eq] at hη
      linarith
    exact (measureReal_mono hsub).trans (by simpa only [hL_eq] using hJiang)
  let d : ℕ → (ℕ → X) → H := poissonMartingaleDiff P π ϕ
  have hPB := measureReal_norm_sum_gt_and_quadVar_le_pinelisBernstein (μ := P_law)
    (ℱ := Filtration.piLE) (T := T) (R := 2 * τ_θ) (V := V_env) (δ := δ / 2) (d := d)
    (fun k _ ↦ hrel.stronglyMeasurable_poissonMartingaleDiff hϕ k)
    (by positivity : 0 ≤ 2 * τ_θ)
    (fun k _ ↦ ae_of_all _ (hrel.norm_poissonMartingaleDiff_le hϕ k))
    (fun k _ ↦ hrel.condExp_poissonMartingaleDiff hϕ ν₀ k)
    hV_env_pos.le (by linarith : 0 < δ / 2) (by linarith : δ / 2 < 1)
  rw [show (2 : ℝ) / (δ / 2) = 4 / δ by ring] at hPB
  have hQV_ae : ∀ᵐ η ∂P_law,
      ∑ k ∈ Finset.range T, P_law[fun η' ↦ ‖d k η'‖ ^ 2 | Filtration.piLE k] η =
        ∑ k ∈ Finset.range T, V (η k) := by
    filter_upwards [(ae_ball_iff (Finset.range T).countable_toSet).mpr
      fun k _ ↦ hrel.condExp_norm_poissonMartingaleDiff_sq hϕ ν₀ k] with η hη
    exact Finset.sum_congr rfl fun k hk ↦ hη k hk
  let q_PB : ℝ := Real.sqrt (2 * V_env * L_δ) + 2 * (2 * τ_θ) * L_δ / 3
  have hTB_ge : q_PB + 2 * τ_θ ≤ (T : ℝ) * B :=
    pinelis_boundary_le_threshold hT hτ_rel_ge hτ_θ_pos.le hq_ge hL_δ_gt_log4 hL_δ_le_νδ hs_ϕ_nonneg
  have hae_sub :
      ({η : ℕ → X | B < mmd ϕ (empiricalOccupationMeasure η T) π} : Set (ℕ → X)) ≤ᵐ[P_law]
        {η | q_PB < ‖∑ k ∈ Finset.range T, d k η‖ ∧
            ∑ k ∈ Finset.range T, P_law[fun η' ↦ ‖d k η'‖ ^ 2 | Filtration.piLE k] η ≤ V_env} ∪
          {η | V_env < ∑ k ∈ Finset.range T, V (η k)} := by
    filter_upwards [hQV_ae] with η hQV hB_lt
    rcases le_or_gt (∑ k ∈ Finset.range T, V (η k)) V_env with hV_le | hV_gt
    · left
      refine ⟨?_, by rwa [hQV]⟩
      have hB_lt' : B < ‖(T : ℝ)⁻¹ • (∑ t ∈ Finset.range T, ϕ (η t)) - meanEmbedding ϕ π‖ := by
        simpa only [Set.mem_ofPred_eq, mmd_empiricalOccupationMeasure_eq hϕ hπ_int η T] using hB_lt
      have hsum_id : (T : ℝ) • ((T : ℝ)⁻¹ • (∑ t ∈ Finset.range T, ϕ (η t)) - meanEmbedding ϕ π) =
          ∑ t ∈ Finset.range T, (ϕ (η t) - meanEmbedding ϕ π) := by
        rw [smul_sub, smul_inv_smul₀ hT_pos.ne', Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ]
      have hnorm_sum : (T : ℝ) * B < ‖∑ t ∈ Finset.range T, (ϕ (η t) - meanEmbedding ϕ π)‖ := by
        rw [← hsum_id, norm_smul, Real.norm_of_nonneg hT_pos.le]
        exact mul_lt_mul_of_pos_left hB_lt' hT_pos
      rw [hrel.sum_sub_meanEmbedding_eq_martingale_add_boundary hϕ η T] at hnorm_sum
      have hbdry : ‖poissonSolution P π ϕ (η 0) - poissonSolution P π ϕ (η T)‖ ≤ 2 * τ_θ := by
        calc ‖poissonSolution P π ϕ (η 0) - poissonSolution P π ϕ (η T)‖
            ≤ ‖poissonSolution P π ϕ (η 0)‖ + ‖poissonSolution P π ϕ (η T)‖ := norm_sub_le _ _
          _ ≤ τ_θ + τ_θ :=
              add_le_add (hrel.norm_poissonSolution_le hϕ _) (hrel.norm_poissonSolution_le hϕ _)
          _ = 2 * τ_θ := by ring
      have htri := norm_add_le (∑ k ∈ Finset.range T, d k η)
        (poissonSolution P π ϕ (η 0) - poissonSolution P π ϕ (η T))
      linarith
    · exact Or.inr hV_gt
  have hmono : P_law.real {η | B < mmd ϕ (empiricalOccupationMeasure η T) π} ≤
      P_law.real ({η | q_PB < ‖∑ k ∈ Finset.range T, d k η‖ ∧
          ∑ k ∈ Finset.range T, P_law[fun η' ↦ ‖d k η'‖ ^ 2 | Filtration.piLE k] η ≤ V_env} ∪
        {η | V_env < ∑ k ∈ Finset.range T, V (η k)}) :=
    ENNReal.toReal_mono (measure_ne_top P_law _) (measure_mono_ae hae_sub)
  have hunion := hmono.trans (measureReal_union_le _ _)
  linarith

/-- **Non-stationary high-probability MMD concentration with burn-in**:
for a Markov chain with positive absolute $L^2(\pi)$ spectral gap (`markovSpectralRadius P hπ < 1`),
`IsUniformMMDRelaxed P π ϕ C θ`, initial law $\nu \ll \pi$ with finite $L^p(\pi)$ density
($1 < p \le \infty$), burn-in $t_0 \in \mathbb{N}$, horizon $T \ge 1$, and $\delta \in (0, 1)$,
$$\mathbb{P}\biggl(\mathrm{MMD}_\phi(\hat{\mu}_{T, t_0}, \pi) >
  2 \|\phi\|_\pi \sqrt{\frac{\tau_{\mathrm{rel}} \log(4 / \delta)}{T}} +
  \frac{12 \tau_\theta \sqrt{\tau_{\mathrm{rel}}\,q \log(4 / \delta) \log(4 D / \delta)}}{T}
  \biggr) \le \delta.$$ -/
theorem measureReal_mmd_empiricalBurnInOccupationMeasure_gt_le
    (P : Kernel X X) [IsMarkovKernel P]
    {ν π : Measure X} [IsProbabilityMeasure ν] [IsProbabilityMeasure π]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : ℕ → Ω → X}
    (hY : HasLaw (fun ω n ↦ Y n ω) (markovChainLaw ν P) μ)
    (hπ : P.Invariant π) (hgap : markovSpectralRadius P hπ < 1)
    (hνπ : ν ≪ π) {p : ℝ≥0∞} (hp1 : 1 < p) (hfin : eLpNorm (ν.rnDeriv π) p π < ∞)
    {ϕ : X → H} {C θ : ℝ} (hrel : IsUniformMMDRelaxed P π ϕ C θ) (hϕ : StronglyMeasurable ϕ)
    (t₀ : ℕ) {T : ℕ} (hT : 1 ≤ T) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let τ_rel := markovRelaxationTime P hπ
    let τ_θ := mmdRelaxationScale C θ
    let D := rnDerivLpNorm ((P ^ t₀ : Kernel X X) ∘ₘ ν) π p
    μ.real {ω |
      2 * Real.sqrt (∫ x, ‖ϕ x‖ ^ 2 ∂π) * Real.sqrt (τ_rel * Real.log (4 / δ) / T) +
        12 * τ_θ * Real.sqrt (τ_rel * holderConjReal p * Real.log (4 / δ) *
          Real.log (4 * D / δ)) / T <
          mmd ϕ (empiricalBurnInOccupationMeasure (fun n ↦ Y n ω) T t₀) π} ≤ δ := by
  intro τ_rel τ_θ D
  have hs_le_u :
      Real.sqrt (∫ x, ‖ϕ x - meanEmbedding ϕ π‖ ^ 2 ∂π) ≤ Real.sqrt (∫ x, ‖ϕ x‖ ^ 2 ∂π) :=
    Real.sqrt_le_sqrt (integral_norm_sub_meanEmbedding_sq_le (hrel.memLp hϕ 2 π))
  have hcent := measureReal_mmd_empiricalBurnInOccupationMeasure_gt_centered_le
    P hY hπ hgap hνπ hp1 hfin hrel hϕ t₀ hT hδ0 hδ1
  refine (measureReal_mono fun ω hω ↦ ?_).trans hcent
  rw [Set.mem_ofPred_eq] at hω ⊢
  have hmul :
      2 * Real.sqrt (∫ x, ‖ϕ x - meanEmbedding ϕ π‖ ^ 2 ∂π) *
          Real.sqrt (τ_rel * Real.log (4 / δ) / T) ≤
        2 * Real.sqrt (∫ x, ‖ϕ x‖ ^ 2 ∂π) * Real.sqrt (τ_rel * Real.log (4 / δ) / T) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs_le_u zero_le_two) (Real.sqrt_nonneg _)
  linarith

/-- Complementary high-probability form ($1 - \delta \le \mathbb{P}(\dots)$) of the non-stationary
burn-in MMD bound. -/
theorem le_measureReal_mmd_empiricalBurnInOccupationMeasure_le
    (P : Kernel X X) [IsMarkovKernel P]
    {ν π : Measure X} [IsProbabilityMeasure ν] [IsProbabilityMeasure π]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : ℕ → Ω → X}
    (hY : HasLaw (fun ω n ↦ Y n ω) (markovChainLaw ν P) μ)
    (hπ : P.Invariant π) (hgap : markovSpectralRadius P hπ < 1)
    (hνπ : ν ≪ π) {p : ℝ≥0∞} (hp1 : 1 < p) (hfin : eLpNorm (ν.rnDeriv π) p π < ∞)
    {ϕ : X → H} {C θ : ℝ} (hrel : IsUniformMMDRelaxed P π ϕ C θ) (hϕ : StronglyMeasurable ϕ)
    (t₀ : ℕ) {T : ℕ} (hT : 1 ≤ T) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let τ_rel := markovRelaxationTime P hπ
    let τ_θ := mmdRelaxationScale C θ
    let D := rnDerivLpNorm ((P ^ t₀ : Kernel X X) ∘ₘ ν) π p
    1 - δ ≤ μ.real {ω | mmd ϕ (empiricalBurnInOccupationMeasure (fun n ↦ Y n ω) T t₀) π ≤
        2 * Real.sqrt (∫ x, ‖ϕ x‖ ^ 2 ∂π) * Real.sqrt (τ_rel * Real.log (4 / δ) / T) +
          12 * τ_θ * Real.sqrt (τ_rel * holderConjReal p * Real.log (4 / δ) *
            Real.log (4 * D / δ)) / T} :=
  le_measureReal_mmd_burnIn_le_of_gt_le hY hϕ (isUniformMMDRelaxed_iff.mp hrel).2.2.2.2.1
    (measureReal_mmd_empiricalBurnInOccupationMeasure_gt_le
      P hY hπ hgap hνπ hp1 hfin hrel hϕ t₀ hT hδ0 hδ1)

/-- **Sharpened stationary high-probability MMD bound (centered feature scale)**:
for a stationary Markov chain ($X_0 \sim \pi$) with positive absolute $L^2(\pi)$ spectral gap and
`IsUniformMMDRelaxed P π ϕ C θ`, for every $T \ge 1$ and $\delta \in (0, 1)$,
$$\mathbb{P}\biggl(\mathrm{MMD}_\phi(\hat{\mu}_T, \pi) >
  2 \|\phi - m_\phi(\pi)\|_\pi \sqrt{\frac{\tau_{\mathrm{rel}} \log(4 / \delta)}{T}} +
  \frac{12 \tau_\theta \sqrt{\tau_{\mathrm{rel}}}\,\log(4 / \delta)}{T}\biggr) \le \delta.$$ -/
theorem measureReal_mmd_empiricalOccupationMeasure_gt_centered_le
    (P : Kernel X X) [IsMarkovKernel P]
    {π : Measure X} [IsProbabilityMeasure π]
    {μ : Measure Ω} {Y : ℕ → Ω → X}
    (hY : HasLaw (fun ω n ↦ Y n ω) (markovChainLaw π P) μ)
    (hπ : P.Invariant π) (hgap : markovSpectralRadius P hπ < 1)
    {ϕ : X → H} {C θ : ℝ} (hrel : IsUniformMMDRelaxed P π ϕ C θ) (hϕ : StronglyMeasurable ϕ)
    {T : ℕ} (hT : 1 ≤ T) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let τ_rel := markovRelaxationTime P hπ
    let τ_θ := mmdRelaxationScale C θ
    let L_δ := Real.log (4 / δ)
    let s_ϕ := Real.sqrt (∫ x, ‖ϕ x - meanEmbedding ϕ π‖ ^ 2 ∂π)
    μ.real {ω | 2 * s_ϕ * Real.sqrt (τ_rel * L_δ / T) +
        12 * τ_θ * Real.sqrt τ_rel * L_δ / T <
          mmd ϕ (empiricalOccupationMeasure (fun n ↦ Y n ω) T) π} ≤ δ := by
  intro τ_rel τ_θ L_δ s_ϕ
  have hfin_self : eLpNorm (π.rnDeriv π) ∞ π < ∞ := by
    rw [eLpNorm_congr_ae π.rnDeriv_self]
    change eLpNorm (fun _ : X ↦ (1 : ℝ≥0∞)) ∞ π < ∞
    rw [eLpNorm_const _ ENNReal.top_ne_zero (NeZero.ne π)]
    simp
  have hspec := measureReal_mmd_empiricalBurnInOccupationMeasure_gt_centered_le
    P hY hπ hgap Measure.AbsolutelyContinuous.rfl ENNReal.one_lt_top hfin_self
    hrel hϕ 0 hT hδ0 hδ1
  have hD1 : rnDerivLpNorm ((P ^ 0 : Kernel X X) ∘ₘ π) π ∞ = 1 := by
    rw [hπ.pow_comp 0]; exact rnDerivLpNorm_self π ENNReal.top_ne_zero
  have hL_pos : 0 ≤ L_δ := Real.log_nonneg (by rw [one_le_div hδ0]; linarith)
  have hsqrt_id :
      Real.sqrt (τ_rel * holderConjReal ∞ * L_δ *
          Real.log (4 * rnDerivLpNorm ((P ^ 0 : Kernel X X) ∘ₘ π) π ∞ / δ)) =
        Real.sqrt τ_rel * L_δ := by
    rw [holderConjReal_top, hD1, mul_one, mul_one]
    change Real.sqrt (τ_rel * L_δ * L_δ) = Real.sqrt τ_rel * L_δ
    rw [mul_assoc, Real.sqrt_mul (markovRelaxationTime_pos hgap).le, ← sq, Real.sqrt_sq hL_pos]
  dsimp only [τ_rel, τ_θ, L_δ, s_ϕ] at hsqrt_id ⊢
  simpa only [hsqrt_id, ← mul_assoc, empiricalOccupationMeasure_def] using hspec

/-- **Stationary high-probability MMD concentration**:
for a stationary Markov chain ($X_0 \sim \pi$) with positive absolute $L^2(\pi)$ spectral gap
(`markovSpectralRadius P hπ < 1`) and `IsUniformMMDRelaxed P π ϕ C θ`, for every $T \ge 1$ and
$\delta \in (0, 1)$,
$$\mathbb{P}\biggl(\mathrm{MMD}_\phi(\hat{\mu}_T, \pi) >
  2 \|\phi\|_\pi \sqrt{\frac{\tau_{\mathrm{rel}} \log(4 / \delta)}{T}} +
  \frac{12 \tau_\theta \sqrt{\tau_{\mathrm{rel}}}\,\log(4 / \delta)}{T}\biggr) \le \delta.$$ -/
theorem measureReal_mmd_empiricalOccupationMeasure_gt_le
    (P : Kernel X X) [IsMarkovKernel P]
    {π : Measure X} [IsProbabilityMeasure π]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : ℕ → Ω → X}
    (hY : HasLaw (fun ω n ↦ Y n ω) (markovChainLaw π P) μ)
    (hπ : P.Invariant π) (hgap : markovSpectralRadius P hπ < 1)
    {ϕ : X → H} {C θ : ℝ} (hrel : IsUniformMMDRelaxed P π ϕ C θ) (hϕ : StronglyMeasurable ϕ)
    {T : ℕ} (hT : 1 ≤ T) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let τ_rel := markovRelaxationTime P hπ
    let τ_θ := mmdRelaxationScale C θ
    let L_δ := Real.log (4 / δ)
    let u_ϕ := Real.sqrt (∫ x, ‖ϕ x‖ ^ 2 ∂π)
    μ.real {ω | 2 * u_ϕ * Real.sqrt (τ_rel * L_δ / T) +
        12 * τ_θ * Real.sqrt τ_rel * L_δ / T <
          mmd ϕ (empiricalOccupationMeasure (fun n ↦ Y n ω) T) π} ≤ δ := by
  intro τ_rel τ_θ L_δ u_ϕ
  have hs_le_u : Real.sqrt (∫ x, ‖ϕ x - meanEmbedding ϕ π‖ ^ 2 ∂π) ≤ u_ϕ :=
    Real.sqrt_le_sqrt (integral_norm_sub_meanEmbedding_sq_le (hrel.memLp hϕ 2 π))
  have hcent := measureReal_mmd_empiricalOccupationMeasure_gt_centered_le
    P hY hπ hgap hrel hϕ hT hδ0 hδ1
  refine (measureReal_mono fun ω hω ↦ ?_).trans hcent
  rw [Set.mem_ofPred_eq] at hω ⊢
  have hmul : 2 * Real.sqrt (∫ x, ‖ϕ x - meanEmbedding ϕ π‖ ^ 2 ∂π) * Real.sqrt (τ_rel * L_δ / T) ≤
      2 * u_ϕ * Real.sqrt (τ_rel * L_δ / T) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs_le_u zero_le_two) (Real.sqrt_nonneg _)
  linarith

/-- Complementary high-probability form ($1 - \delta \le \mathbb{P}(\dots)$) of the stationary
MMD concentration bound. -/
theorem le_measureReal_mmd_empiricalOccupationMeasure_le
    (P : Kernel X X) [IsMarkovKernel P]
    {π : Measure X} [IsProbabilityMeasure π]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : ℕ → Ω → X}
    (hY : HasLaw (fun ω n ↦ Y n ω) (markovChainLaw π P) μ)
    (hπ : P.Invariant π) (hgap : markovSpectralRadius P hπ < 1)
    {ϕ : X → H} {C θ : ℝ} (hrel : IsUniformMMDRelaxed P π ϕ C θ) (hϕ : StronglyMeasurable ϕ)
    {T : ℕ} (hT : 1 ≤ T) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let τ_rel := markovRelaxationTime P hπ
    let τ_θ := mmdRelaxationScale C θ
    let L_δ := Real.log (4 / δ)
    let u_ϕ := Real.sqrt (∫ x, ‖ϕ x‖ ^ 2 ∂π)
    1 - δ ≤ μ.real {ω | mmd ϕ (empiricalOccupationMeasure (fun n ↦ Y n ω) T) π ≤
        2 * u_ϕ * Real.sqrt (τ_rel * L_δ / T) +
          12 * τ_θ * Real.sqrt τ_rel * L_δ / T} := by
  simpa only [empiricalOccupationMeasure_def] using
    le_measureReal_mmd_burnIn_le_of_gt_le (t₀ := 0) hY hϕ
      (isUniformMMDRelaxed_iff.mp hrel).2.2.2.2.1
      (by simpa only [empiricalOccupationMeasure_def] using
        measureReal_mmd_empiricalOccupationMeasure_gt_le P hY hπ hgap hrel hϕ hT hδ0 hδ1)

/-- **Uniformly bounded feature one-step MMD contraction specialization**:
if $\|\phi(x)\|_{\mathcal{H}} \le \kappa$ for all $x \in X$ and $P$ contracts one-step MMD toward
$\pi$ at rate $\theta \in [0, 1)$, then $C = 2 \kappa$ and
$\tau_\theta = \frac{2 \kappa}{1 - \theta}$ yield the stationary bound with remainder
$\frac{24 \kappa \sqrt{\tau_{\mathrm{rel}}} \log(4 / \delta)}{(1 - \theta) T}$. -/
theorem measureReal_mmd_empiricalOccupationMeasure_gt_le_of_oneStep_contraction
    (P : Kernel X X) [IsMarkovKernel P]
    {π : Measure X} [IsProbabilityMeasure π]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : ℕ → Ω → X}
    (hY : HasLaw (fun ω n ↦ Y n ω) (markovChainLaw π P) μ)
    (hπ : P.Invariant π) (hgap : markovSpectralRadius P hπ < 1)
    {ϕ : X → H} (hϕ : StronglyMeasurable ϕ) {κ : ℝ} (hbdd : ∀ x, ‖ϕ x‖ ≤ κ)
    {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1)
    (hstep : ∀ (μ₀ : Measure X) [IsProbabilityMeasure μ₀],
      mmd ϕ (P ∘ₘ μ₀) π ≤ θ * mmd ϕ μ₀ π)
    {T : ℕ} (hT : 1 ≤ T) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let τ_rel := markovRelaxationTime P hπ
    let L_δ := Real.log (4 / δ)
    let u_ϕ := Real.sqrt (∫ x, ‖ϕ x‖ ^ 2 ∂π)
    μ.real {ω | 2 * u_ϕ * Real.sqrt (τ_rel * L_δ / T) +
        24 * κ * Real.sqrt τ_rel * L_δ / ((1 - θ) * T) <
          mmd ϕ (empiricalOccupationMeasure (fun n ↦ Y n ω) T) π} ≤ δ := by
  intro τ_rel L_δ u_ϕ
  have hrel : IsUniformMMDRelaxed P π ϕ (2 * κ) θ :=
    isUniformMMDRelaxed_of_oneStep_contraction hϕ hbdd hθ₀ hθ₁ hstep
  have hmain := measureReal_mmd_empiricalOccupationMeasure_gt_le P hY hπ hgap hrel hϕ hT hδ0 hδ1
  have h1θ : 1 - θ ≠ 0 := sub_ne_zero.mpr hθ₁.ne'
  have hT0 : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hT)
  have hrem : 12 * mmdRelaxationScale (2 * κ) θ * Real.sqrt τ_rel * L_δ / T =
      24 * κ * Real.sqrt τ_rel * L_δ / ((1 - θ) * T) := by
    rw [mmdRelaxationScale_def]
    field_simp [h1θ, hT0]
    ring
  dsimp only [τ_rel, L_δ, u_ϕ] at hrem ⊢
  simpa only [hrem] using hmain

end SpectralGapMMDConcentration

/-! ### 2. Kipnis–Varadhan stationary and reversible eigenfunction variance formulas -/

section KipnisVaradhanEigenfunction

variable {X : Type*} [MeasurableSpace X]

private lemma memLp_coord_markovChainLaw (P : Kernel X X) [IsMarkovKernel P]
    {π : Measure X} (hπ : P.Invariant π) (f : Lp ℝ 2 π) (t : ℕ) :
    MemLp (fun ω : ℕ → X ↦ (f : X → ℝ) (ω t)) 2 (markovChainLaw π P) := by
  have h : MemLp (f : X → ℝ) 2 ((markovChainLaw π P).map (fun ω ↦ ω t)) := by
    rw [Measure.markovChainLaw_map_eval, hπ.pow_comp t]; exact Lp.memLp f
  exact (memLp_map_measure_iff h.aestronglyMeasurable (measurable_pi_apply t).aemeasurable).mp h

private lemma markovChainLaw_map_pair_zero_eval (ν : Measure X) [IsProbabilityMeasure ν]
    (P : Kernel X X) [IsMarkovKernel P] (k : ℕ) :
    (markovChainLaw ν P).map (fun ω ↦ (ω 0, ω k)) = ν ⊗ₘ (P ^ k) := by
  refine Measure.ext_prod fun {A B} hA hB ↦ ?_
  have hpair_meas : Measurable (fun ω : ℕ → X ↦ (ω 0, ω k)) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_apply k)
  rw [Measure.map_apply hpair_meas (hA.prod hB), Measure.compProd_apply_prod hA hB,
    Measure.markovChainLaw_eq_comp,
    Measure.bind_apply (hpair_meas (hA.prod hB)) P.markovChainKernel.aemeasurable]
  have hpre : (fun ω : ℕ → X ↦ (ω 0, ω k)) ⁻¹' (A ×ˢ B) =
      ((fun ω : ℕ → X ↦ ω 0) ⁻¹' A) ∩ ((fun ω : ℕ → X ↦ ω k) ⁻¹' B) := rfl
  rw [hpre]
  have hsect : ∀ x : X,
      P.markovChainKernel x (((fun ω : ℕ → X ↦ ω 0) ⁻¹' A) ∩ ((fun ω : ℕ → X ↦ ω k) ⁻¹' B)) =
        A.indicator (fun z ↦ (P ^ k) z B) x := fun x ↦ by
    rw [Kernel.markovChainKernel_apply]
    have h0_eq : markovChainLaw (Measure.dirac x) P ((fun ω : ℕ → X ↦ ω 0) ⁻¹' A) =
        Measure.dirac x A := by
      rw [← Measure.map_apply (measurable_pi_apply 0) hA, markovChainLaw_map_eval_zero]
    have hk_eq : markovChainLaw (Measure.dirac x) P ((fun ω : ℕ → X ↦ ω k) ⁻¹' B) =
        (P ^ k) x B := by
      rw [← Measure.map_apply (measurable_pi_apply k) hB, Measure.markovChainLaw_map_eval,
        Measure.dirac_bind (P ^ k).measurable]
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx, ← hk_eq]
      let μx := markovChainLaw (Measure.dirac x) P
      let SA : Set (ℕ → X) := (fun ω : ℕ → X ↦ ω 0) ⁻¹' A
      let SB : Set (ℕ → X) := (fun ω : ℕ → X ↦ ω k) ⁻¹' B
      have hSA : MeasurableSet SA := hA.preimage (measurable_pi_apply 0)
      have h0_compl : μx SAᶜ = 0 := by
        rw [prob_compl_eq_zero_iff hSA, h0_eq, Measure.dirac_apply' x hA,
          Set.indicator_of_mem hx, Pi.one_apply]
      have hdiff_null : μx (SB \ SA) = 0 :=
        measure_mono_null (fun _ h ↦ h.2) h0_compl
      calc μx (SA ∩ SB) = μx (SB ∩ SA) := by rw [Set.inter_comm]
        _ = μx (SB ∩ SA) + μx (SB \ SA) := by rw [hdiff_null, add_zero]
        _ = μx SB := measure_inter_add_sdiff SB hSA
    · rw [Set.indicator_of_notMem hx]
      have h0_zero : markovChainLaw (Measure.dirac x) P ((fun ω : ℕ → X ↦ ω 0) ⁻¹' A) = 0 := by
        rw [h0_eq, Measure.dirac_apply' x hA, Set.indicator_of_notMem hx]
      exact nonpos_iff_eq_zero.mp ((measure_mono Set.inter_subset_left).trans_eq h0_zero)
  rw [lintegral_congr hsect, lintegral_indicator hA]

private lemma sq_sum_range_eq_diag_add_offDiag (a : ℕ → ℝ) (T : ℕ) :
    (∑ t ∈ Finset.range T, a t) ^ 2 =
      (∑ t ∈ Finset.range T, a t ^ 2) +
        2 * ∑ k ∈ Finset.Ico 1 T, ∑ s ∈ Finset.range (T - k), a s * a (s + k) := by
  induction T with
  | zero => simp
  | succ n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [Finset.sum_range_succ, add_sq, ih, Finset.sum_range_succ _ n]
      have hsplit_Ico : Finset.Ico 1 (n + 1) = insert n (Finset.Ico 1 n) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnotMem : n ∉ Finset.Ico 1 n := by simp
      rw [hsplit_Ico, Finset.sum_insert hnotMem]
      have hn_term : ∑ s ∈ Finset.range (n + 1 - n), a s * a (s + n) = a 0 * a n := by
        rw [Nat.add_sub_cancel_left, Finset.sum_range_one, zero_add]
      have hprev_terms :
          ∑ k ∈ Finset.Ico 1 n, ∑ s ∈ Finset.range (n + 1 - k), a s * a (s + k) =
            (∑ k ∈ Finset.Ico 1 n, ∑ s ∈ Finset.range (n - k), a s * a (s + k)) +
              ∑ k ∈ Finset.Ico 1 n, a (n - k) * a n := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_lt : k < n := (Finset.mem_Ico.mp hk).2
        rw [show n + 1 - k = (n - k) + 1 by omega, Finset.sum_range_succ,
          Nat.sub_add_cancel hk_lt.le]
      have hbij : a 0 * a n + ∑ k ∈ Finset.Ico 1 n, a (n - k) * a n =
          (∑ s ∈ Finset.range n, a s) * a n := by
        have ha0 : a 0 * a n = (fun k ↦ a (n - k) * a n) n := by dsimp; rw [Nat.sub_self]
        rw [Finset.sum_mul, ha0, ← Finset.sum_insert (f := fun k ↦ a (n - k) * a n) hnotMem,
          ← hsplit_Ico]
        refine Finset.sum_bij (fun k _ ↦ n - k) (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ heq ↦ ?_)
          (fun s hs ↦ ?_) (fun _ _ ↦ rfl)
        · simp only [Finset.mem_Ico] at hk; simp only [Finset.mem_range]; omega
        · simp only [Finset.mem_Ico] at hk₁ hk₂; omega
        · simp only [Finset.mem_range] at hs
          exact ⟨n - s, by simp only [Finset.mem_Ico]; omega, by omega⟩
      rw [hn_term, hprev_terms]
      linarith

/-- Lag-$k$ stationary covariance identity on canonical path space: for $f \in L^2(\pi)$ and
$s, k \in \mathbb{N}$,
$\mathbb{E}_\pi[f(X_s)\,f(X_{s + k})] = \langle f, P^k f \rangle_\pi$. -/
theorem integral_mul_coord_markovChainLaw_eq_inner (P : Kernel X X) [IsMarkovKernel P]
    {π : Measure X} [IsProbabilityMeasure π] (hπ : P.Invariant π)
    (f : Lp ℝ 2 π) (s k : ℕ) :
    ∫ ω, (f : X → ℝ) (ω s) * (f : X → ℝ) (ω (s + k)) ∂(markovChainLaw π P) =
      ⟪f, ((markovL2Op P hπ) ^ k) f⟫_ℝ := by
  have hf_sm : StronglyMeasurable (f : X → ℝ) := Lp.stronglyMeasurable f
  have hshift_law : (markovChainLaw π P).map (shift X)^[s] = markovChainLaw π P := by
    rw [Measure.markovChainLaw_map_shift_iterate, hπ.pow_comp s]
  have hprod0_int : Integrable (fun ω : ℕ → X ↦ (f : X → ℝ) (ω 0) * (f : X → ℝ) (ω k))
      (markovChainLaw π P) :=
    (memLp_coord_markovChainLaw P hπ f 0).integrable_mul (memLp_coord_markovChainLaw P hπ f k)
  have hprod0_map : Integrable (fun ω : ℕ → X ↦ (f : X → ℝ) (ω 0) * (f : X → ℝ) (ω k))
      ((markovChainLaw π P).map (shift X)^[s]) := by rw [hshift_law]; exact hprod0_int
  have hshift_eq : ∫ ω, (f : X → ℝ) (ω s) * (f : X → ℝ) (ω (s + k)) ∂(markovChainLaw π P) =
      ∫ ω, (f : X → ℝ) (ω 0) * (f : X → ℝ) (ω k) ∂(markovChainLaw π P) := by
    let g0 : (ℕ → X) → ℝ := fun ω ↦ (f : X → ℝ) (ω 0) * (f : X → ℝ) (ω k)
    have hcomp : ∀ ω : ℕ → X, (f : X → ℝ) (ω s) * (f : X → ℝ) (ω (s + k)) =
        g0 ((shift X)^[s] ω) := fun ω ↦ by
      simp [g0, shift_iterate_apply, Nat.add_comm]
    simp_rw [hcomp]
    rw [← integral_map (f := g0) (measurable_shift_iterate s).aemeasurable
      hprod0_map.aestronglyMeasurable, hshift_law]
  rw [hshift_eq]
  let F : X × X → ℝ := fun p ↦ (f : X → ℝ) p.1 * (f : X → ℝ) p.2
  have hF_meas : StronglyMeasurable F :=
    (hf_sm.comp_measurable measurable_fst).mul (hf_sm.comp_measurable measurable_snd)
  have hpair_law := markovChainLaw_map_pair_zero_eval π P k
  have hF_map : Integrable F ((markovChainLaw π P).map (fun ω ↦ (ω 0, ω k))) :=
    (integrable_map_measure hF_meas.aestronglyMeasurable
      ((measurable_pi_apply 0).prodMk (measurable_pi_apply k)).aemeasurable).mpr hprod0_int
  have hF_int : Integrable F (π ⊗ₘ (P ^ k)) := by rwa [← hpair_law]
  have hcompProd : ∫ ω, (f : X → ℝ) (ω 0) * (f : X → ℝ) (ω k) ∂(markovChainLaw π P) =
      ∫ x, ∫ y, (f : X → ℝ) x * (f : X → ℝ) y ∂((P ^ k) x) ∂π := by
    let proj : (ℕ → X) → X × X := fun ω ↦ (ω 0, ω k)
    have hproj_meas : Measurable proj := (measurable_pi_apply 0).prodMk (measurable_pi_apply k)
    calc ∫ ω, F (proj ω) ∂(markovChainLaw π P)
        = ∫ p, F p ∂((markovChainLaw π P).map proj) :=
          (integral_map hproj_meas.aemeasurable hF_map.aestronglyMeasurable).symm
      _ = ∫ p, F p ∂(π ⊗ₘ (P ^ k)) := by rw [hpair_law]
      _ = ∫ x, ∫ y, (f : X → ℝ) x * (f : X → ℝ) y ∂((P ^ k) x) ∂π :=
          Measure.integral_compProd hF_int
  rw [hcompProd, markovL2Op_pow P hπ k, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_markovL2Op (P ^ k) (hπ.pow k) f] with x hx
  rw [RCLike.inner_apply, conj_trivial, hx, markovBochnerFun_apply, integral_const_mul, mul_comm]

/-- **Stationary eigenfunction empirical-mean second moment formula**:
for $f \in L^2(\pi)$ satisfying $P f = \rho f$ and $T \ge 1$,
$$\mathbb{E}_\pi\biggl[\Bigl(\frac{1}{T} \sum_{t=0}^{T-1} f(X_t)\Bigr)^2\biggr] =
  \frac{\|f\|_\pi^2}{T^2} \biggl(T + 2 \sum_{k=1}^{T-1} (T - k) \rho^k\biggr).$$ -/
theorem integral_sq_empiricalMean_markovChainLaw_of_eigenfunction
    (P : Kernel X X) [IsMarkovKernel P] {π : Measure X} [IsProbabilityMeasure π]
    (hπ : P.Invariant π) {f : Lp ℝ 2 π} {ρ : ℝ}
    (heig : markovL2Op P hπ f = ρ • f) {T : ℕ} (hT : 1 ≤ T) :
    ∫ ω, ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, (f : X → ℝ) (ω t)) ^ 2 ∂(markovChainLaw π P) =
      (‖f‖ ^ 2 / (T : ℝ) ^ 2) *
        ((T : ℝ) + 2 * ∑ k ∈ Finset.Ico 1 T, ((T - k : ℕ) : ℝ) * ρ ^ k) := by
  have hT0 : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hT)
  have hpow_eig : ∀ k : ℕ, ((markovL2Op P hπ) ^ k) f = (ρ ^ k) • f := fun k ↦ by
    induction k with
    | zero => simp [ContinuousLinearMap.one_def]
    | succ m ih =>
      rw [pow_succ']
      change markovL2Op P hπ (((markovL2Op P hπ) ^ m) f) = (ρ ^ (m + 1)) • f
      rw [ih, map_smul, heig, smul_smul, pow_succ]
  have hdiag_int : ∀ t : ℕ, Integrable (fun ω : ℕ → X ↦ (f : X → ℝ) (ω t) ^ 2)
      (markovChainLaw π P) := fun t ↦ (memLp_coord_markovChainLaw P hπ f t).integrable_sq
  have hoff_int : ∀ s k : ℕ,
      Integrable (fun ω : ℕ → X ↦ (f : X → ℝ) (ω s) * (f : X → ℝ) (ω (s + k)))
        (markovChainLaw π P) := fun s k ↦
    (memLp_coord_markovChainLaw P hπ f s).integrable_mul (memLp_coord_markovChainLaw P hπ f (s + k))
  have hdiag_val : ∀ t : ℕ, ∫ ω, (f : X → ℝ) (ω t) ^ 2 ∂(markovChainLaw π P) = ‖f‖ ^ 2 := fun t ↦ by
    simpa only [add_zero, pow_zero, ← sq, ContinuousLinearMap.one_def,
      ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq] using
      integral_mul_coord_markovChainLaw_eq_inner P hπ f t 0
  have hoff_val : ∀ s k : ℕ,
      ∫ ω, (f : X → ℝ) (ω s) * (f : X → ℝ) (ω (s + k)) ∂(markovChainLaw π P) =
        ρ ^ k * ‖f‖ ^ 2 := fun s k ↦ by
    rw [integral_mul_coord_markovChainLaw_eq_inner P hπ f s k, hpow_eig k,
      real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hpt : (fun ω : ℕ → X ↦ ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, (f : X → ℝ) (ω t)) ^ 2) =
      fun ω ↦ (T : ℝ)⁻¹ ^ 2 * ((∑ t ∈ Finset.range T, (f : X → ℝ) (ω t) ^ 2) +
        2 * ∑ k ∈ Finset.Ico 1 T, ∑ s ∈ Finset.range (T - k),
          (f : X → ℝ) (ω s) * (f : X → ℝ) (ω (s + k))) := by
    ext ω; rw [mul_pow, sq_sum_range_eq_diag_add_offDiag (fun t ↦ (f : X → ℝ) (ω t)) T]
  have hsum1_int : Integrable (fun ω : ℕ → X ↦ ∑ t ∈ Finset.range T, (f : X → ℝ) (ω t) ^ 2)
      (markovChainLaw π P) := integrable_finsetSum _ fun t _ ↦ hdiag_int t
  have hsum2_int : Integrable
      (fun ω : ℕ → X ↦ 2 * ∑ k ∈ Finset.Ico 1 T, ∑ s ∈ Finset.range (T - k),
        (f : X → ℝ) (ω s) * (f : X → ℝ) (ω (s + k))) (markovChainLaw π P) :=
    (integrable_finsetSum _ fun k _ ↦
      integrable_finsetSum _ fun s _ ↦ hoff_int s k).const_mul 2
  rw [hpt, integral_const_mul, integral_add hsum1_int hsum2_int,
    integral_finsetSum _ (fun t _ ↦ hdiag_int t), integral_const_mul,
    integral_finsetSum _ (fun k _ ↦ integrable_finsetSum _ fun s _ ↦ hoff_int s k)]
  simp_rw [hdiag_val, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hoff_sum : ∑ k ∈ Finset.Ico 1 T,
      ∫ ω, (∑ s ∈ Finset.range (T - k), (f : X → ℝ) (ω s) * (f : X → ℝ) (ω (s + k)))
        ∂(markovChainLaw π P) =
      (∑ k ∈ Finset.Ico 1 T, ((T - k : ℕ) : ℝ) * ρ ^ k) * ‖f‖ ^ 2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_finsetSum _ fun s _ ↦ hoff_int s k]
    simp_rw [hoff_val _ k, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]
  rw [hoff_sum]
  field_simp [hT0]

/-- **Kipnis–Varadhan reversible eigenfunction variance formula**:
for a $\pi$-reversible Markov kernel $P$, centered eigenfunction $f \in L_0^2(\pi)$ with
$P f = \rho f$, and $T \ge 1$,
$$\mathrm{Var}_\pi\biggl(\frac{1}{T} \sum_{t=0}^{T-1} f(X_t)\biggr) =
  \frac{\|f\|_\pi^2}{T^2} \biggl(T + 2 \sum_{k=1}^{T-1} (T - k) \rho^k\biggr).$$ -/
theorem variance_empiricalMean_markovChainLaw_of_eigenfunction
    (P : Kernel X X) [IsMarkovKernel P] {π : Measure X} [IsProbabilityMeasure π]
    (hrev : P.IsReversible π) {f : Lp ℝ 2 π} (hf : f ∈ centeredL2 π) {ρ : ℝ}
    (heig : markovL2Op P hrev.invariant f = ρ • f) {T : ℕ} (hT : 1 ≤ T) :
    variance (fun ω ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, (f : X → ℝ) (ω t))
        (markovChainLaw π P) =
      (‖f‖ ^ 2 / (T : ℝ) ^ 2) *
        ((T : ℝ) + 2 * ∑ k ∈ Finset.Ico 1 T, ((T - k : ℕ) : ℝ) * ρ ^ k) := by
  have hπ : P.Invariant π := hrev.invariant
  let S : (ℕ → X) → ℝ := fun ω ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, (f : X → ℝ) (ω t)
  have hS_mem : MemLp S 2 (markovChainLaw π P) := by
    have hsum_mem : MemLp (∑ t ∈ Finset.range T, fun ω : ℕ → X ↦ (f : X → ℝ) (ω t)) 2
        (markovChainLaw π P) := memLp_finsetSum' _ fun t _ ↦ memLp_coord_markovChainLaw P hπ f t
    have heq : S = (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, fun ω : ℕ → X ↦ (f : X → ℝ) (ω t) := by
      ext ω; simp [S]
    rw [heq]
    exact hsum_mem.const_smul (T : ℝ)⁻¹
  have hS_mean : ∫ ω, S ω ∂(markovChainLaw π P) = 0 := by
    dsimp only [S]
    rw [integral_const_mul, integral_finsetSum _
      fun t _ ↦ (memLp_coord_markovChainLaw P hπ f t).integrable one_le_two]
    have hterm0 : ∀ t : ℕ, ∫ ω, (f : X → ℝ) (ω t) ∂(markovChainLaw π P) = 0 := fun t ↦ by
      have hmap : (markovChainLaw π P).map (fun ω ↦ ω t) = π := by
        rw [Measure.markovChainLaw_map_eval, hπ.pow_comp t]
      have hf_map : Integrable (f : X → ℝ) ((markovChainLaw π P).map (fun ω ↦ ω t)) := by
        rw [hmap]; exact (Lp.memLp f).integrable one_le_two
      calc ∫ ω, (f : X → ℝ) (ω t) ∂(markovChainLaw π P)
          = ∫ x, (f : X → ℝ) x ∂((markovChainLaw π P).map (fun ω ↦ ω t)) :=
            (integral_map (measurable_pi_apply t).aemeasurable hf_map.aestronglyMeasurable).symm
        _ = ∫ x, (f : X → ℝ) x ∂π := by rw [hmap]
        _ = 0 := mem_centeredL2_iff.mp hf
    simp [hterm0]
  rw [variance_eq_integral hS_mem.aemeasurable]
  simp_rw [hS_mean, sub_zero]
  exact integral_sq_empiricalMean_markovChainLaw_of_eigenfunction P hπ heig hT

private lemma cesaro_geom_closed_form {ρ : ℝ} (hρ : ρ ≠ 1) {T : ℕ} (hT : 1 ≤ T) :
    ((T : ℝ) + 2 * ∑ k ∈ Finset.Ico 1 T, ((T - k : ℕ) : ℝ) * ρ ^ k) / (T : ℝ) =
      (1 + ρ) / (1 - ρ) - 2 * ρ * (1 - ρ ^ T) / ((T : ℝ) * (1 - ρ) ^ 2) := by
  have hT0 : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hT)
  have h1ρ : 1 - ρ ≠ 0 := sub_ne_zero.mpr hρ.symm
  have hpoly : ∀ n : ℕ, 1 ≤ n →
      (1 - ρ) ^ 2 * ((n : ℝ) + 2 * ∑ k ∈ Finset.Ico 1 n, ((n - k : ℕ) : ℝ) * ρ ^ k) =
        (n : ℝ) * (1 - ρ) * (1 + ρ) - 2 * ρ * (1 - ρ ^ n) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp; ring
    | succ m hm ih =>
      have hsplit : ∑ k ∈ Finset.Ico 1 (m + 1), ((m + 1 - k : ℕ) : ℝ) * ρ ^ k =
          (∑ k ∈ Finset.Ico 1 m, ((m - k : ℕ) : ℝ) * ρ ^ k) +
            ∑ k ∈ Finset.Ico 1 (m + 1), ρ ^ k := by
        have hIco : Finset.Ico 1 (m + 1) = insert m (Finset.Ico 1 m) := by
          ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        have hnotMem : m ∉ Finset.Ico 1 m := by simp
        rw [hIco, Finset.sum_insert hnotMem, Finset.sum_insert hnotMem,
          Nat.add_sub_cancel_left, Nat.cast_one, one_mul]
        have hcongr : ∑ k ∈ Finset.Ico 1 m, ((m + 1 - k : ℕ) : ℝ) * ρ ^ k =
            (∑ k ∈ Finset.Ico 1 m, ((m - k : ℕ) : ℝ) * ρ ^ k) +
              ∑ k ∈ Finset.Ico 1 m, ρ ^ k := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hk_lt : k < m := (Finset.mem_Ico.mp hk).2
          rw [show m + 1 - k = (m - k) + 1 by omega, Nat.cast_add, Nat.cast_one]; ring
        rw [hcongr]; ring
      have hgeom : (1 - ρ) * ∑ k ∈ Finset.Ico 1 (m + 1), ρ ^ k = ρ - ρ ^ (m + 1) := by
        have hrange : (1 : ℝ) + ∑ k ∈ Finset.Ico 1 (m + 1), ρ ^ k =
            ∑ k ∈ Finset.range (m + 1), ρ ^ k := by
          rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos m), pow_zero]
        calc (1 - ρ) * ∑ k ∈ Finset.Ico 1 (m + 1), ρ ^ k
            = ((1 : ℝ) + ∑ k ∈ Finset.Ico 1 (m + 1), ρ ^ k) * (1 - ρ) - (1 - ρ) := by ring
          _ = (∑ k ∈ Finset.range (m + 1), ρ ^ k) * (1 - ρ) - (1 - ρ) := by rw [hrange]
          _ = (1 - ρ ^ (m + 1)) - (1 - ρ) := by rw [← geom_sum_mul_neg]
          _ = ρ - ρ ^ (m + 1) := by ring
      rw [hsplit, Nat.cast_add, Nat.cast_one]
      have hkey : (1 - ρ) ^ 2 * (2 * ∑ k ∈ Finset.Ico 1 (m + 1), ρ ^ k) =
          2 * (1 - ρ) * (ρ - ρ ^ (m + 1)) := by
        calc (1 - ρ) ^ 2 * (2 * ∑ k ∈ Finset.Ico 1 (m + 1), ρ ^ k)
            = 2 * (1 - ρ) * ((1 - ρ) * ∑ k ∈ Finset.Ico 1 (m + 1), ρ ^ k) := by ring
          _ = 2 * (1 - ρ) * (ρ - ρ ^ (m + 1)) := by rw [hgeom]
      calc (1 - ρ) ^ 2 *
              (((m : ℝ) + 1) + 2 * ((∑ k ∈ Finset.Ico 1 m, ((m - k : ℕ) : ℝ) * ρ ^ k) +
                ∑ k ∈ Finset.Ico 1 (m + 1), ρ ^ k))
          = (1 - ρ) ^ 2 * ((m : ℝ) + 2 * ∑ k ∈ Finset.Ico 1 m, ((m - k : ℕ) : ℝ) * ρ ^ k) +
              (1 - ρ) ^ 2 + (1 - ρ) ^ 2 * (2 * ∑ k ∈ Finset.Ico 1 (m + 1), ρ ^ k) := by ring
        _ = ((m : ℝ) * (1 - ρ) * (1 + ρ) - 2 * ρ * (1 - ρ ^ m)) +
              (1 - ρ) ^ 2 + 2 * (1 - ρ) * (ρ - ρ ^ (m + 1)) := by rw [ih, hkey]
        _ = ((m : ℝ) + 1) * (1 - ρ) * (1 + ρ) - 2 * ρ * (1 - ρ ^ (m + 1)) := by
            rw [pow_succ]; ring
  have hId := hpoly T hT
  field_simp [hT0, h1ρ]
  linarith

/-- **Kipnis–Varadhan asymptotic variance limit**:
for a $\pi$-reversible Markov kernel $P$, centered eigenfunction $f \in L_0^2(\pi)$ with
$P f = \rho f$ and $|\rho| < 1$,
$$\lim_{T \to \infty} T\,\mathrm{Var}_\pi\biggl(\frac{1}{T} \sum_{t=0}^{T-1} f(X_t)\biggr) =
  \frac{1 + \rho}{1 - \rho}\,\|f\|_\pi^2.$$ -/
theorem tendsto_mul_variance_empiricalMean_markovChainLaw_of_eigenfunction
    (P : Kernel X X) [IsMarkovKernel P] {π : Measure X} [IsProbabilityMeasure π]
    (hrev : P.IsReversible π) {f : Lp ℝ 2 π} (hf : f ∈ centeredL2 π) {ρ : ℝ}
    (hρ : |ρ| < 1) (heig : markovL2Op P hrev.invariant f = ρ • f) :
    Tendsto
      (fun T : ℕ ↦ (T : ℝ) * variance
        (fun ω ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, (f : X → ℝ) (ω t)) (markovChainLaw π P))
      atTop (𝓝 (((1 + ρ) / (1 - ρ)) * ‖f‖ ^ 2)) := by
  have hρ_ne_one : ρ ≠ 1 := by intro h; subst h; norm_num at hρ
  have hev : (fun T : ℕ ↦ (T : ℝ) * variance
        (fun ω ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, (f : X → ℝ) (ω t)) (markovChainLaw π P))
      =ᶠ[atTop] fun T : ℕ ↦
        ‖f‖ ^ 2 * ((1 + ρ) / (1 - ρ) - 2 * ρ * (1 - ρ ^ T) / ((T : ℝ) * (1 - ρ) ^ 2)) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with T hT
    have hT0 : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hT)
    rw [variance_empiricalMean_markovChainLaw_of_eigenfunction P hrev hf heig hT]
    have hrew : (T : ℝ) * ((‖f‖ ^ 2 / (T : ℝ) ^ 2) *
          ((T : ℝ) + 2 * ∑ k ∈ Finset.Ico 1 T, ((T - k : ℕ) : ℝ) * ρ ^ k)) =
        ‖f‖ ^ 2 * (((T : ℝ) + 2 * ∑ k ∈ Finset.Ico 1 T, ((T - k : ℕ) : ℝ) * ρ ^ k) / (T : ℝ)) := by
      field_simp [hT0]
    rw [hrew, cesaro_geom_closed_form hρ_ne_one hT]
  rw [tendsto_congr' hev, mul_comm ((1 + ρ) / (1 - ρ)) (‖f‖ ^ 2)]
  have hpow0 : Tendsto (fun T : ℕ ↦ ρ ^ T) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one hρ
  have hinv0 : Tendsto (fun T : ℕ ↦ ((T : ℝ) * (1 - ρ) ^ 2)⁻¹) atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ * ((1 - ρ) ^ 2)⁻¹) atTop (𝓝 (0 * ((1 - ρ) ^ 2)⁻¹)) :=
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const _
    simpa only [zero_mul, mul_inv_rev, mul_comm ((1 - ρ) ^ 2)⁻¹] using h1
  have herr0 : Tendsto (fun T : ℕ ↦ 2 * ρ * (1 - ρ ^ T) / ((T : ℝ) * (1 - ρ) ^ 2)) atTop (𝓝 0) := by
    have hnum : Tendsto (fun T : ℕ ↦ 2 * ρ * (1 - ρ ^ T)) atTop (𝓝 (2 * ρ * (1 - 0))) :=
      (tendsto_const_nhds.sub hpow0).const_mul (2 * ρ)
    simpa only [div_eq_mul_inv, mul_zero] using hnum.mul hinv0
  simpa only [sub_zero] using (tendsto_const_nhds.sub herr0).const_mul (‖f‖ ^ 2)

end KipnisVaradhanEigenfunction

/-! ### 3. High-probability MMD concentration without spectral gap -/

section NoSpectralGapMMDConcentration

variable {X Ω H : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **High-probability MMD concentration without spectral gap (with optional burn-in)**:
under `IsUniformMMDRelaxed P π ϕ C θ` alone (requiring neither `P.Invariant π` nor a spectral gap),
from any initial probability distribution $\nu$ and burn-in $t_0 \in \mathbb{N}$, for every
$T \ge 1$ and $\delta \in (0, 1)$,
$$\mathbb{P}\biggl(\mathrm{MMD}_\phi(\hat{\mu}_{T, t_0}, \pi) >
  \tau_\theta \sqrt{\frac{2 \log(2 / \delta)}{T}} +
  \frac{5 \tau_\theta \log(2 / \delta)}{T}\biggr) \le \delta.$$ -/
theorem measureReal_mmd_empiricalBurnInOccupationMeasure_gt_le_noGap
    (P : Kernel X X) [IsMarkovKernel P]
    {ν π : Measure X} [IsProbabilityMeasure ν]
    {μ : Measure Ω} {Y : ℕ → Ω → X}
    (hY : HasLaw (fun ω n ↦ Y n ω) (markovChainLaw ν P) μ)
    {ϕ : X → H} {C θ : ℝ} (hrel : IsUniformMMDRelaxed P π ϕ C θ) (hϕ : StronglyMeasurable ϕ)
    (t₀ : ℕ) {T : ℕ} (hT : 1 ≤ T) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let τ_θ := mmdRelaxationScale C θ
    let L := Real.log (2 / δ)
    μ.real {ω | τ_θ * (Real.sqrt (2 * L / T) + 5 * L / T) <
        mmd ϕ (empiricalBurnInOccupationMeasure (fun n ↦ Y n ω) T t₀) π} ≤ δ := by
  intro τ_θ L
  have hr := isUniformMMDRelaxed_iff.mp hrel
  have hπ_int : Integrable ϕ π := hr.2.2.2.2.1
  have hτ_nonneg : 0 ≤ τ_θ := mmdRelaxationScale_nonneg hr.1 hr.2.2.1
  have hT_pos : (0 : ℝ) < (T : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hT))
  have h2δ : (2 : ℝ) < 2 / δ := by rw [lt_div_iff₀ hδ0]; linarith
  have hL_gt : (6 : ℝ) / 11 < L :=
    six_div_eleven_lt_log_two.trans (Real.log_lt_log zero_lt_two h2δ)
  have hL_pos : 0 < L := by linarith
  let B : ℝ := τ_θ * (Real.sqrt (2 * L / T) + 5 * L / T)
  rw [measureReal_mmd_burnIn_gt_eq_path hY hϕ hπ_int T t₀ B]
  let ν₀ : Measure X := (P ^ t₀ : Kernel X X) ∘ₘ ν
  let P_law : Measure (ℕ → X) := markovChainLaw ν₀ P
  let d : ℕ → (ℕ → X) → H := poissonMartingaleDiff P π ϕ
  let V_max : ℝ := (T : ℝ) * τ_θ ^ 2
  have hQV_le : (fun η ↦ ∑ k ∈ Finset.range T,
      P_law[fun η' ↦ ‖d k η'‖ ^ 2 | Filtration.piLE k] η) ≤ᵐ[P_law] fun _ ↦ V_max := by
    filter_upwards [(ae_ball_iff (Finset.range T).countable_toSet).mpr
      fun k _ ↦ hrel.condExp_norm_poissonMartingaleDiff_sq hϕ ν₀ k] with η hη
    calc ∑ k ∈ Finset.range T, P_law[fun η' ↦ ‖d k η'‖ ^ 2 | Filtration.piLE k] η
        = ∑ k ∈ Finset.range T, poissonCondVar P π ϕ (η k) :=
          Finset.sum_congr rfl fun k hk ↦ hη k hk
      _ ≤ ∑ _k ∈ Finset.range T, τ_θ ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ hrel.poissonCondVar_le_sq hϕ (η k)
      _ = V_max := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hPB := measureReal_norm_sum_gt_quantile_le_pinelisBernstein (μ := P_law)
    (ℱ := Filtration.piLE) (T := T) (R := 2 * τ_θ) (V := V_max) (δ := δ) (d := d)
    (fun k _ ↦ hrel.stronglyMeasurable_poissonMartingaleDiff hϕ k)
    (by positivity : 0 ≤ 2 * τ_θ)
    (fun k _ ↦ ae_of_all _ (hrel.norm_poissonMartingaleDiff_le hϕ k))
    (fun k _ ↦ hrel.condExp_poissonMartingaleDiff hϕ ν₀ k)
    hQV_le (by positivity : 0 ≤ V_max) hδ0 hδ1
  have hTB_ge :
      Real.sqrt (2 * V_max * L) + 2 * (2 * τ_θ) * L / 3 + 2 * τ_θ ≤ (T : ℝ) * B := by
    have hsqrt : Real.sqrt (2 * V_max * L) = (T : ℝ) * τ_θ * Real.sqrt (2 * L / T) := by
      have hsq : 2 * V_max * L = ((T : ℝ) * τ_θ * Real.sqrt (2 * L / T)) ^ 2 := by
        dsimp only [V_max]
        calc 2 * ((T : ℝ) * τ_θ ^ 2) * L
            = (T : ℝ) ^ 2 * τ_θ ^ 2 * (2 * L / T) := by field_simp [hT_pos.ne']
          _ = ((T : ℝ) * τ_θ * Real.sqrt (2 * L / T)) ^ 2 := by
              rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      rw [hsq, Real.sqrt_sq (by positivity)]
    have hmul_τ := mul_le_mul_of_nonneg_left (by linarith : 4 * L / 3 + 2 ≤ 5 * L) hτ_nonneg
    have hTB_eq : (T : ℝ) * B = (T : ℝ) * τ_θ * Real.sqrt (2 * L / T) + τ_θ * (5 * L) := by
      dsimp only [B]; field_simp [hT_pos.ne']
    rw [hsqrt, hTB_eq]
    linarith
  refine (measureReal_mono fun η hB_lt ↦ ?_).trans hPB
  rw [Set.mem_ofPred_eq, mmd_empiricalOccupationMeasure_eq hϕ hπ_int η T] at hB_lt
  rw [Set.mem_ofPred_eq]
  have hsum_id : (T : ℝ) • ((T : ℝ)⁻¹ • (∑ t ∈ Finset.range T, ϕ (η t)) - meanEmbedding ϕ π) =
      ∑ t ∈ Finset.range T, (ϕ (η t) - meanEmbedding ϕ π) := by
    rw [smul_sub, smul_inv_smul₀ hT_pos.ne', Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ]
  have hnorm_sum : (T : ℝ) * B < ‖∑ t ∈ Finset.range T, (ϕ (η t) - meanEmbedding ϕ π)‖ := by
    rw [← hsum_id, norm_smul, Real.norm_of_nonneg hT_pos.le]
    exact mul_lt_mul_of_pos_left hB_lt hT_pos
  rw [hrel.sum_sub_meanEmbedding_eq_martingale_add_boundary hϕ η T] at hnorm_sum
  have hbdry : ‖poissonSolution P π ϕ (η 0) - poissonSolution P π ϕ (η T)‖ ≤ 2 * τ_θ := by
    calc ‖poissonSolution P π ϕ (η 0) - poissonSolution P π ϕ (η T)‖
        ≤ ‖poissonSolution P π ϕ (η 0)‖ + ‖poissonSolution P π ϕ (η T)‖ := norm_sub_le _ _
      _ ≤ τ_θ + τ_θ :=
          add_le_add (hrel.norm_poissonSolution_le hϕ _) (hrel.norm_poissonSolution_le hϕ _)
      _ = 2 * τ_θ := by ring
  have htri := norm_add_le (∑ k ∈ Finset.range T, d k η)
    (poissonSolution P π ϕ (η 0) - poissonSolution P π ϕ (η T))
  linarith

/-- **High-probability MMD concentration without spectral gap**:
under `IsUniformMMDRelaxed P π ϕ C θ` alone, from any initial probability distribution $\nu$, for
every $T \ge 1$ and $\delta \in (0, 1)$,
$$\mathbb{P}\biggl(\mathrm{MMD}_\phi(\hat{\mu}_T, \pi) >
  \tau_\theta \Bigl(\sqrt{\frac{2 \log(2 / \delta)}{T}} +
  \frac{5 \log(2 / \delta)}{T}\Bigr)\biggr) \le \delta.$$ -/
theorem measureReal_mmd_empiricalOccupationMeasure_gt_le_noGap
    (P : Kernel X X) [IsMarkovKernel P]
    {ν π : Measure X} [IsProbabilityMeasure ν]
    {μ : Measure Ω} {Y : ℕ → Ω → X}
    (hY : HasLaw (fun ω n ↦ Y n ω) (markovChainLaw ν P) μ)
    {ϕ : X → H} {C θ : ℝ} (hrel : IsUniformMMDRelaxed P π ϕ C θ) (hϕ : StronglyMeasurable ϕ)
    {T : ℕ} (hT : 1 ≤ T) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let τ_θ := mmdRelaxationScale C θ
    let L := Real.log (2 / δ)
    μ.real {ω | τ_θ * (Real.sqrt (2 * L / T) + 5 * L / T) <
        mmd ϕ (empiricalOccupationMeasure (fun n ↦ Y n ω) T) π} ≤ δ := by
  simpa only [empiricalOccupationMeasure_def] using
    measureReal_mmd_empiricalBurnInOccupationMeasure_gt_le_noGap P hY hrel hϕ 0 hT hδ0 hδ1

/-- Complementary high-probability form ($1 - \delta \le \mathbb{P}(\dots)$) of the
spectral-gap-free MMD concentration bound. -/
theorem le_measureReal_mmd_empiricalOccupationMeasure_le_noGap
    (P : Kernel X X) [IsMarkovKernel P]
    {ν π : Measure X} [IsProbabilityMeasure ν]
    {μ : Measure Ω} {Y : ℕ → Ω → X}
    (hY : HasLaw (fun ω n ↦ Y n ω) (markovChainLaw ν P) μ)
    {ϕ : X → H} {C θ : ℝ} (hrel : IsUniformMMDRelaxed P π ϕ C θ) (hϕ : StronglyMeasurable ϕ)
    {T : ℕ} (hT : 1 ≤ T) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let τ_θ := mmdRelaxationScale C θ
    let L := Real.log (2 / δ)
    1 - δ ≤ μ.real {ω | mmd ϕ (empiricalOccupationMeasure (fun n ↦ Y n ω) T) π ≤
        τ_θ * (Real.sqrt (2 * L / T) + 5 * L / T)} := by
  simpa only [empiricalOccupationMeasure_def] using
    le_measureReal_mmd_burnIn_le_of_gt_le (t₀ := 0) hY hϕ
      (isUniformMMDRelaxed_iff.mp hrel).2.2.2.2.1
      (measureReal_mmd_empiricalBurnInOccupationMeasure_gt_le_noGap P hY hrel hϕ 0 hT hδ0 hδ1)

end NoSpectralGapMMDConcentration

/-! ### 4. Almost-sure MMD convergence, characteristic kernels, and weak convergence -/

section AlmostSureAndWeakConvergence

private lemma summable_one_div_add_two_sq :
    Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + 2) ^ 2) := by
  let g : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)
  have hg_hasSum : HasSum g 1 := by
    rw [hasSum_iff_tendsto_nat_of_nonneg]
    · have htel : ∀ N : ℕ, ∑ n ∈ Finset.range N, g n = 1 - 1 / ((N : ℝ) + 1) := fun N ↦ by
        have h := Finset.sum_range_sub' (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) N
        simpa only [g, Nat.cast_zero, zero_add, div_one, Nat.cast_add, Nat.cast_one, add_assoc,
          one_add_one_eq_two] using h
      simp_rw [htel]
      have hinv0 : Tendsto (fun N : ℕ ↦ 1 / ((N : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa only [sub_zero] using tendsto_const_nhds.sub hinv0
    · intro n
      dsimp only [g]
      rw [sub_nonneg]
      exact one_div_le_one_div_of_le (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) hg_hasSum.summable
  dsimp only [g]
  have h1 : 0 < (n : ℝ) + 1 := by positivity
  have h2 : 0 < (n : ℝ) + 2 := by positivity
  have hdiff : 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2) =
      1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by field_simp; ring
  rw [hdiff]
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith [Nat.cast_nonneg (α := ℝ) n])

private lemma tendsto_noGap_envelope_zero (τ_θ : ℝ) :
    Tendsto (fun n : ℕ ↦
      let δ := 1 / ((n : ℝ) + 2) ^ 2
      τ_θ * (Real.sqrt (2 * Real.log (2 / δ) / ((n : ℝ) + 2)) +
        5 * Real.log (2 / δ) / ((n : ℝ) + 2))) atTop (𝓝 0) := by
  have hlog_div : Tendsto
      (fun n : ℕ ↦ Real.log (2 / (1 / ((n : ℝ) + 2) ^ 2)) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    have hupper : Tendsto (fun n : ℕ ↦ 8 * (Real.sqrt ((n : ℝ) + 2))⁻¹) atTop (𝓝 0) := by
      have hsqrt_top : Tendsto (fun n : ℕ ↦ Real.sqrt ((n : ℝ) + 2)) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp
          (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
      have hinv : Tendsto (fun n : ℕ ↦ (Real.sqrt ((n : ℝ) + 2))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp hsqrt_top
      simpa only [mul_zero] using hinv.const_mul (8 : ℝ)
    refine squeeze_zero (fun n ↦ ?_) (fun n ↦ ?_) hupper
    · have h2δ : (1 : ℝ) ≤ 2 / (1 / ((n : ℝ) + 2) ^ 2) := by
        rw [div_div_eq_mul_div, div_one]
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      exact div_nonneg (Real.log_nonneg h2δ) (by positivity)
    · set x : ℝ := (n : ℝ) + 2
      have hx2 : (2 : ℝ) ≤ x := by dsimp only [x]; linarith [Nat.cast_nonneg (α := ℝ) n]
      have hx_pos : 0 < x := by linarith
      have h_arg : 2 / (1 / x ^ 2) ≤ x ^ 4 := by
        rw [div_div_eq_mul_div, div_one]
        have hx_sq : 4 ≤ x ^ 2 := by nlinarith
        nlinarith
      have hlog_x : Real.log x ≤ 2 * Real.sqrt x := by
        refine (Real.log_le_iff_le_exp hx_pos).mpr ?_
        have hu := Real.add_one_le_exp (Real.sqrt x)
        calc x = (Real.sqrt x) ^ 2 := (Real.sq_sqrt hx_pos.le).symm
          _ ≤ (Real.sqrt x + 1) ^ 2 :=
              pow_le_pow_left₀ (Real.sqrt_nonneg x) (by linarith) 2
          _ ≤ Real.exp (Real.sqrt x) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hu 2
          _ = Real.exp (2 * Real.sqrt x) := by rw [← Real.exp_nat_mul, Nat.cast_ofNat]
      have hlog_8 : Real.log (2 / (1 / x ^ 2)) ≤ 8 * Real.sqrt x := by
        calc Real.log (2 / (1 / x ^ 2))
            ≤ Real.log (x ^ 4) := Real.log_le_log (by positivity) h_arg
          _ = 4 * Real.log x := by rw [Real.log_pow]; norm_num
          _ ≤ 4 * (2 * Real.sqrt x) := mul_le_mul_of_nonneg_left hlog_x (by norm_num)
          _ = 8 * Real.sqrt x := by ring
      calc Real.log (2 / (1 / x ^ 2)) / x
          ≤ (8 * Real.sqrt x) / x := div_le_div_of_nonneg_right hlog_8 hx_pos.le
        _ = 8 * (Real.sqrt x)⁻¹ := by
            rw [div_eq_iff hx_pos.ne', mul_assoc, inv_mul_eq_div]
            congr 1
            rw [eq_div_iff (Real.sqrt_pos.mpr hx_pos).ne', Real.mul_self_sqrt hx_pos.le]
  have hfn2 : (fun n : ℕ ↦ 2 * Real.log (2 / (1 / ((n : ℝ) + 2) ^ 2)) / ((n : ℝ) + 2)) =
      fun n : ℕ ↦ 2 * (Real.log (2 / (1 / ((n : ℝ) + 2) ^ 2)) / ((n : ℝ) + 2)) := by
    ext n; exact mul_div_assoc _ _ _
  have hfn5 : (fun n : ℕ ↦ 5 * Real.log (2 / (1 / ((n : ℝ) + 2) ^ 2)) / ((n : ℝ) + 2)) =
      fun n : ℕ ↦ 5 * (Real.log (2 / (1 / ((n : ℝ) + 2) ^ 2)) / ((n : ℝ) + 2)) := by
    ext n; exact mul_div_assoc _ _ _
  have hsqrt_part : Tendsto
      (fun n : ℕ ↦ Real.sqrt (2 * Real.log (2 / (1 / ((n : ℝ) + 2) ^ 2)) / ((n : ℝ) + 2)))
      atTop (𝓝 0) := by
    have h2 : Tendsto
        (fun n : ℕ ↦ 2 * Real.log (2 / (1 / ((n : ℝ) + 2) ^ 2)) / ((n : ℝ) + 2))
        atTop (𝓝 0) := by
      rw [hfn2]; simpa only [mul_zero] using hlog_div.const_mul 2
    have hcomp := (Real.continuous_sqrt.tendsto 0).comp h2
    rwa [Real.sqrt_zero] at hcomp
  have hlin_part : Tendsto
      (fun n : ℕ ↦ 5 * Real.log (2 / (1 / ((n : ℝ) + 2) ^ 2)) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    rw [hfn5]; simpa only [mul_zero] using hlog_div.const_mul 5
  simpa using (hsqrt_part.add hlin_part).const_mul τ_θ

/-- **Almost-sure MMD convergence of burn-in empirical occupation measures**:
under `IsUniformMMDRelaxed P π ϕ C θ` and strong measurability of $\phi$, from any initial
probability distribution $\nu$ and burn-in $t_0 \in \mathbb{N}$,
$\mathrm{MMD}_\phi(\hat{\mu}_{T, t_0}, \pi) \to 0$ almost surely as $T \to \infty$. -/
theorem ae_tendsto_mmd_empiricalBurnInOccupationMeasure {X Ω H : Type*}
    [MeasurableSpace X] [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : Kernel X X) [IsMarkovKernel P]
    {ν π : Measure X} [IsProbabilityMeasure ν]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : ℕ → Ω → X}
    (hY : HasLaw (fun ω n ↦ Y n ω) (markovChainLaw ν P) μ)
    {ϕ : X → H} {C θ : ℝ} (hrel : IsUniformMMDRelaxed P π ϕ C θ) (hϕ : StronglyMeasurable ϕ)
    (t₀ : ℕ) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun T : ℕ ↦ mmd ϕ (empiricalBurnInOccupationMeasure (fun n ↦ Y n ω) T t₀) π)
      atTop (𝓝 0) := by
  let τ_θ := mmdRelaxationScale C θ
  let δ_seq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2) ^ 2
  let B_seq : ℕ → ℝ := fun n ↦
    τ_θ * (Real.sqrt (2 * Real.log (2 / δ_seq n) / ((n : ℝ) + 2)) +
      5 * Real.log (2 / δ_seq n) / ((n : ℝ) + 2))
  let E_seq : ℕ → Set Ω := fun n ↦
    {ω | B_seq n < mmd ϕ (empiricalBurnInOccupationMeasure (fun k ↦ Y k ω) (n + 2) t₀) π}
  have h_sum_ne_top : (∑' n : ℕ, μ (E_seq n)) ≠ ∞ := by
    have hbound : ∀ n : ℕ, μ (E_seq n) ≤ ENNReal.ofReal (δ_seq n) := fun n ↦ by
      have hδ0 : 0 < δ_seq n := by dsimp only [δ_seq]; positivity
      have hδ1 : δ_seq n < 1 := by
        dsimp only [δ_seq]; rw [div_lt_one (by positivity)]
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      have hreal := measureReal_mmd_empiricalBurnInOccupationMeasure_gt_le_noGap
        P hY hrel hϕ t₀ (T := n + 2) (by omega) hδ0 hδ1
      rw [show ((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2 by push_cast; ring] at hreal
      rw [← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal hreal
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hbound)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity)
      summable_one_div_add_two_sq]
    exact ENNReal.ofReal_ne_top
  have hB_lim : Tendsto B_seq atTop (𝓝 0) := tendsto_noGap_envelope_zero τ_θ
  filter_upwards [ae_eventually_notMem h_sum_ne_top] with ω hω
  rw [tendsto_atTop_nhds]
  intro U hU0 hU_open
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU_open 0 hU0
  rw [eventually_atTop] at hω
  obtain ⟨N₁, hN₁⟩ := hω
  obtain ⟨N₂, hN₂⟩ := (tendsto_atTop_nhds.mp hB_lim) (Metric.ball 0 ε)
    (Metric.mem_ball_self hε) Metric.isOpen_ball
  refine ⟨max N₁ N₂ + 2, fun T hT ↦ hball ?_⟩
  have hmmd_le : mmd ϕ (empiricalBurnInOccupationMeasure (fun k ↦ Y k ω) T t₀) π ≤
      B_seq (T - 2) := by
    have hnot := hN₁ (T - 2) (by omega)
    dsimp only [E_seq] at hnot
    rw [Set.mem_ofPred_eq, show T - 2 + 2 = T by omega, not_lt] at hnot
    exact hnot
  have hB_lt : B_seq (T - 2) < ε := by
    have hmem := hN₂ (T - 2) (by omega)
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hmem
    exact (le_abs_self _).trans_lt hmem
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (mmd_nonneg _ _ _)]
  exact hmmd_le.trans_lt hB_lt

/-- **Almost-sure MMD convergence of empirical occupation measures**:
under `IsUniformMMDRelaxed P π ϕ C θ` and strong measurability of $\phi$, from any initial
probability distribution $\nu$,
$\mathrm{MMD}_\phi(\hat{\mu}_T, \pi) \to 0$ almost surely as $T \to \infty$. -/
theorem ae_tendsto_mmd_empiricalOccupationMeasure {X Ω H : Type*}
    [MeasurableSpace X] [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : Kernel X X) [IsMarkovKernel P]
    {ν π : Measure X} [IsProbabilityMeasure ν]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : ℕ → Ω → X}
    (hY : HasLaw (fun ω n ↦ Y n ω) (markovChainLaw ν P) μ)
    {ϕ : X → H} {C θ : ℝ} (hrel : IsUniformMMDRelaxed P π ϕ C θ) (hϕ : StronglyMeasurable ϕ) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun T : ℕ ↦ mmd ϕ (empiricalOccupationMeasure (fun n ↦ Y n ω) T) π)
      atTop (𝓝 0) := by
  simpa only [empiricalOccupationMeasure_def] using
    ae_tendsto_mmd_empiricalBurnInOccupationMeasure P hY hrel hϕ 0

/-- A real kernel $k : X \times X \to \mathbb{R}$ on a measurable space $X$ is **characteristic**
if its section integrals uniquely determine probability measures on $X$ whenever all sections are
integrable. -/
def IsCharacteristicKernel {X : Type*} [MeasurableSpace X] (k : X → X → ℝ) : Prop :=
  ∀ (μ₁ μ₂ : Measure X) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂],
    (∀ x, Integrable (k x) μ₁) →
    (∀ x, Integrable (k x) μ₂) →
    (∀ x, ∫ y, k x y ∂μ₁ = ∫ y, k x y ∂μ₂) →
    μ₁ = μ₂

/-- Definitional unfolding of `IsCharacteristicKernel`. -/
theorem isCharacteristicKernel_def {X : Type*} [MeasurableSpace X] (k : X → X → ℝ) :
    IsCharacteristicKernel k =
      ∀ (μ₁ μ₂ : Measure X) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂],
        (∀ x, Integrable (k x) μ₁) →
        (∀ x, Integrable (k x) μ₂) →
        (∀ x, ∫ y, k x y ∂μ₁ = ∫ y, k x y ∂μ₂) →
        μ₁ = μ₂ :=
  rfl

@[simp, grind =]
theorem isCharacteristicKernel_iff {X : Type*} [MeasurableSpace X] {k : X → X → ℝ} :
    IsCharacteristicKernel k ↔
      ∀ (μ₁ μ₂ : Measure X) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂],
        (∀ x, Integrable (k x) μ₁) →
        (∀ x, Integrable (k x) μ₂) →
        (∀ x, ∫ y, k x y ∂μ₁ = ∫ y, k x y ∂μ₂) →
        μ₁ = μ₂ :=
  Iff.rfl

/-- **Universal kernels are characteristic**: on a compact Borel space with outer closed
approximations (`HasOuterApproxClosed`), every universal kernel `TauCeti.IsUniversalKernel k` is a
characteristic kernel. -/
theorem isCharacteristicKernel_of_isUniversalKernel {X : Type*}
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [HasOuterApproxClosed X] {k : X → X → ℝ} (hk : TauCeti.IsUniversalKernel k) :
    IsCharacteristicKernel k := by
  intro μ₁ μ₂ _ _ _ _ heq
  exact hk.ext_of_forall_integral_eq heq

/-- **Non-characteristic kernel witness**: the constant positive-semidefinite kernel $k(x, y) = 1$
on `Bool` fails to separate $\delta_{\mathrm{true}}$ from $\delta_{\mathrm{false}}$, hence is not
characteristic. -/
theorem not_isCharacteristicKernel_const_one_bool :
    ¬ IsCharacteristicKernel (fun (_ _ : Bool) ↦ (1 : ℝ)) := by
  intro hchar
  have heq : (Measure.dirac true : Measure Bool) = Measure.dirac false :=
    hchar (Measure.dirac true) (Measure.dirac false)
      (fun _ ↦ integrable_const 1) (fun _ ↦ integrable_const 1)
      (fun _ ↦ by simp)
  have h1 := congrArg (fun m : Measure Bool ↦ m {true}) heq
  simp at h1

section CompactMetrization

variable {X H : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [MeasurableSpace X] [CompleteSpace H] in
/-- If the induced kernel $k(x, y) = \langle \phi(x), \phi(y) \rangle_{\mathcal{H}}$ is jointly
continuous on $X \times X$, then the feature map $\phi : X \to \mathcal{H}$ is continuous. -/
theorem continuous_of_continuous_inner_kernel {ϕ : X → H}
    (hk_cont : Continuous (Function.uncurry fun x y ↦ ⟪ϕ x, ϕ y⟫_ℝ)) :
    Continuous ϕ := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  let d_sq : X → ℝ := fun x ↦
    ⟪ϕ x, ϕ x⟫_ℝ - 2 * ⟪ϕ x, ϕ x₀⟫_ℝ + ⟪ϕ x₀, ϕ x₀⟫_ℝ
  have hd_cont : Continuous d_sq := by
    have hc1 : Continuous (fun x : X ↦ ⟪ϕ x, ϕ x⟫_ℝ) :=
      hk_cont.comp (continuous_id.prodMk continuous_id)
    have hc2 : Continuous (fun x : X ↦ ⟪ϕ x, ϕ x₀⟫_ℝ) :=
      hk_cont.comp (continuous_id.prodMk continuous_const)
    exact (hc1.sub (hc2.const_mul 2)).add continuous_const
  have hd_eq : ∀ x : X, dist (ϕ x) (ϕ x₀) = Real.sqrt (d_sq x) := fun x ↦ by
    have hsq : dist (ϕ x) (ϕ x₀) ^ 2 = d_sq x := by
      rw [dist_eq_norm, norm_sub_sq_real, ← real_inner_self_eq_norm_sq,
        ← real_inner_self_eq_norm_sq]
    rw [← hsq, Real.sqrt_sq dist_nonneg]
  have hd0 : d_sq x₀ = 0 := by dsimp only [d_sq]; ring
  simp_rw [hd_eq]
  have hlim : Tendsto (fun x ↦ Real.sqrt (d_sq x)) (𝓝 x₀) (𝓝 (Real.sqrt (d_sq x₀))) :=
    (Real.continuous_sqrt.tendsto (d_sq x₀)).comp hd_cont.continuousAt
  simpa only [hd0, Real.sqrt_zero] using hlim

/-- On a compact space with Borel-measurable open sets, the Bochner mean embedding
$\mu \mapsto m_\phi(\mu)$ of a continuous Hilbert-space feature map $\phi : X \to \mathcal{H}$ is
continuous on `ProbabilityMeasure X` (with respect to weak convergence of probability measures). -/
theorem continuous_meanEmbedding_probabilityMeasure [CompactSpace X] [OpensMeasurableSpace X]
    {ϕ : X → H} (hϕ_cont : Continuous ϕ) :
    Continuous (fun μ : ProbabilityMeasure X ↦ meanEmbedding ϕ (μ : Measure X)) := by
  have hK : TotallyBounded (Set.range ϕ) := (isCompact_range hϕ_cont).totallyBounded
  have hexists_approx : ∀ n : ℕ, ∃ g : ProbabilityMeasure X → H,
      Continuous g ∧ ∀ μ : ProbabilityMeasure X,
        dist (g μ) (meanEmbedding ϕ (μ : Measure X)) ≤ 1 / ((n : ℝ) + 1) := fun n ↦ by
    have hε : 0 < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨t, ht_fin, ht_cov⟩ := Metric.totallyBounded_iff.mp hK (1 / ((n : ℝ) + 1)) hε
    let F : Finset H := ht_fin.toFinset
    let W : Submodule ℝ H := Submodule.span ℝ (F : Set H)
    have : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ F.finite_toSet
    let P_W : H →L[ℝ] H := W.starProjection
    have hpt_le : ∀ x : X, ‖P_W (ϕ x) - ϕ x‖ ≤ 1 / ((n : ℝ) + 1) := fun x ↦ by
      obtain ⟨v, hv_t, hv_ball⟩ := Set.mem_iUnion₂.mp (ht_cov (Set.mem_range_self x))
      have hv_W : v ∈ W := Submodule.subset_span (ht_fin.mem_toFinset.mpr hv_t)
      have hv_orth : Wᗮ.starProjection v = 0 := W.starProjection_orthogonal_apply_eq_zero hv_W
      have hdiff : ϕ x - P_W (ϕ x) = Wᗮ.starProjection (ϕ x - v) := by
        have hsum := W.starProjection_add_starProjection_orthogonal (ϕ x)
        rw [map_sub, hv_orth, sub_zero]
        exact (eq_sub_of_add_eq' hsum).symm
      rw [norm_sub_rev, hdiff]
      calc ‖Wᗮ.starProjection (ϕ x - v)‖
          ≤ ‖Wᗮ.starProjection‖ * ‖ϕ x - v‖ := Wᗮ.starProjection.le_opNorm _
        _ ≤ 1 * ‖ϕ x - v‖ :=
            mul_le_mul_of_nonneg_right Wᗮ.starProjection_norm_le (norm_nonneg _)
        _ ≤ 1 / ((n : ℝ) + 1) := by
            rw [one_mul, ← dist_eq_norm]; exact (Metric.mem_ball.mp hv_ball).le
    refine ⟨fun μ ↦ P_W (meanEmbedding ϕ (μ : Measure X)), ?_, fun μ ↦ ?_⟩
    · let b := stdOrthonormalBasis ℝ W
      have hexp : ∀ μ : ProbabilityMeasure X,
          P_W (meanEmbedding ϕ (μ : Measure X)) =
            ∑ i, (∫ x, ⟪(b i : H), ϕ x⟫_ℝ ∂(μ : Measure X)) • (b i : H) := fun μ ↦ by
        have hϕ_int : Integrable ϕ (μ : Measure X) := hϕ_cont.integrable_of_compactSpace
        have hu_eq : ∀ u : H, P_W u = ∑ i, ⟪(b i : H), u⟫_ℝ • (b i : H) := fun u ↦ by
          have hrepr := (b.sum_repr' (W.orthogonalProjectionOnto u)).symm
          have hcoe := congrArg (Subtype.val : W → H) hrepr
          rw [Submodule.coe_sum] at hcoe
          change P_W u = _ at hcoe
          rw [hcoe]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Submodule.coe_smul_of_tower]
          congr 1
          change ⟪(b i : H), P_W u⟫_ℝ = ⟪(b i : H), u⟫_ℝ
          rw [← W.inner_starProjection_left_eq_right, W.starProjection_eq_self_iff.mpr (b i).2]
        rw [hu_eq, meanEmbedding_def]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [integral_inner hϕ_int (b i : H)]
      simp_rw [hexp]
      have hterm_cont : ∀ i, Continuous (fun μ : ProbabilityMeasure X ↦
          (∫ x, ⟪(b i : H), ϕ x⟫_ℝ ∂(μ : Measure X)) • (b i : H)) := fun i ↦ by
        let f_i : C(X, ℝ) :=
          ⟨fun x ↦ ⟪(b i : H), ϕ x⟫_ℝ, (innerSL ℝ (b i : H)).continuous.comp hϕ_cont⟩
        exact (ProbabilityMeasure.continuous_integral_continuousMap f_i).smul continuous_const
      fun_prop
    · dsimp only
      have hϕ_int : Integrable ϕ (μ : Measure X) := hϕ_cont.integrable_of_compactSpace
      rw [dist_eq_norm, meanEmbedding_def, ← P_W.integral_comp_comm hϕ_int,
        ← integral_sub (P_W.integrable_comp hϕ_int) hϕ_int]
      calc ‖∫ x, (P_W (ϕ x) - ϕ x) ∂(μ : Measure X)‖
          ≤ ∫ x, ‖P_W (ϕ x) - ϕ x‖ ∂(μ : Measure X) := norm_integral_le_integral_norm _
        _ ≤ ∫ _, 1 / ((n : ℝ) + 1) ∂(μ : Measure X) :=
            integral_mono ((P_W.integrable_comp hϕ_int).sub hϕ_int).norm
              (integrable_const _) hpt_le
        _ = 1 / ((n : ℝ) + 1) := by simp [probReal_univ]
  choose g hg_cont hg_dist using hexists_approx
  have hunif : TendstoUniformly g (fun μ : ProbabilityMeasure X ↦ meanEmbedding ϕ (μ : Measure X))
      atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [(tendsto_order.mp tendsto_one_div_add_atTop_nhds_zero_nat).2 ε hε] with n hn μ
    rw [dist_comm]
    exact (hg_dist n μ).trans_lt hn
  exact hunif.continuous (Eventually.of_forall hg_cont).frequently

/-- **Topological closed-embedding theorem for characteristic kernel mean embeddings on compact
spaces**: on a compact Hausdorff Borel space $X$, if the induced kernel
$k(x, y) = \langle \phi(x), \phi(y) \rangle_{\mathcal{H}}$ is jointly continuous and characteristic,
then $\mu \mapsto m_\phi(\mu)$ is a closed topological embedding `ProbabilityMeasure X → H`. -/
theorem isClosedEmbedding_meanEmbedding_probabilityMeasure
    [T2Space X] [CompactSpace X] [BorelSpace X] {ϕ : X → H}
    (hk_cont : Continuous (Function.uncurry fun x y ↦ ⟪ϕ x, ϕ y⟫_ℝ))
    (hk_char : IsCharacteristicKernel (fun x y ↦ ⟪ϕ x, ϕ y⟫_ℝ)) :
    Topology.IsClosedEmbedding
      (fun μ : ProbabilityMeasure X ↦ meanEmbedding ϕ (μ : Measure X)) := by
  have hϕ_cont : Continuous ϕ := continuous_of_continuous_inner_kernel hk_cont
  have hcont := continuous_meanEmbedding_probabilityMeasure hϕ_cont
  refine hcont.isClosedEmbedding fun μ₁ μ₂ heq ↦ ProbabilityMeasure.toMeasure_injective ?_
  let k : X → X → ℝ := fun x y ↦ ⟪ϕ x, ϕ y⟫_ℝ
  have hk_sec_int : ∀ (ν : ProbabilityMeasure X) (x : X), Integrable (k x) (ν : Measure X) :=
    fun ν x ↦ ((innerSL ℝ (ϕ x)).continuous.comp hϕ_cont).integrable_of_compactSpace
  refine hk_char (μ₁ : Measure X) (μ₂ : Measure X) (hk_sec_int μ₁) (hk_sec_int μ₂) fun x ↦ ?_
  have hϕ_int1 : Integrable ϕ (μ₁ : Measure X) := hϕ_cont.integrable_of_compactSpace
  have hϕ_int2 : Integrable ϕ (μ₂ : Measure X) := hϕ_cont.integrable_of_compactSpace
  have h1 : ∫ y, k x y ∂(μ₁ : Measure X) = ⟪ϕ x, meanEmbedding ϕ (μ₁ : Measure X)⟫_ℝ := by
    dsimp only [k]; rw [meanEmbedding_def]
    exact integral_inner (𝕜 := ℝ) hϕ_int1 (ϕ x)
  have h2 : ∫ y, k x y ∂(μ₂ : Measure X) = ⟪ϕ x, meanEmbedding ϕ (μ₂ : Measure X)⟫_ℝ := by
    dsimp only [k]; rw [meanEmbedding_def]
    exact integral_inner (𝕜 := ℝ) hϕ_int2 (ϕ x)
  dsimp only at heq
  rw [h1, h2, heq]

/-- **Metrization of weak convergence on `ProbabilityMeasure X` by MMD**:
on a compact Hausdorff Borel space $X$, if
$k(x, y) = \langle \phi(x), \phi(y) \rangle_{\mathcal{H}}$ is jointly continuous and characteristic,
then $\mu_i \to \mu_0$ weakly in `ProbabilityMeasure X` if and only if
$\mathrm{MMD}_\phi(\mu_i, \mu_0) \to 0$. -/
theorem tendsto_probabilityMeasure_iff_tendsto_mmd {ι : Type*} {F : Filter ι}
    [T2Space X] [CompactSpace X] [BorelSpace X] {ϕ : X → H}
    (hk_cont : Continuous (Function.uncurry fun x y ↦ ⟪ϕ x, ϕ y⟫_ℝ))
    (hk_char : IsCharacteristicKernel (fun x y ↦ ⟪ϕ x, ϕ y⟫_ℝ))
    {μs : ι → ProbabilityMeasure X} {μ₀ : ProbabilityMeasure X} :
    Tendsto μs F (𝓝 μ₀) ↔
      Tendsto (fun i ↦ mmd ϕ (μs i : Measure X) (μ₀ : Measure X)) F (𝓝 0) := by
  have hϕ_cont : Continuous ϕ := continuous_of_continuous_inner_kernel hk_cont
  have hemb :=
    (isClosedEmbedding_meanEmbedding_probabilityMeasure hk_cont hk_char).isEmbedding
  rw [hemb.tendsto_nhds_iff, Function.comp_def, tendsto_iff_norm_sub_tendsto_zero]
  have hmmd_eq : ∀ i,
      ‖meanEmbedding ϕ (μs i : Measure X) - meanEmbedding ϕ (μ₀ : Measure X)‖ =
        mmd ϕ (μs i : Measure X) (μ₀ : Measure X) := fun i ↦
    (mmd_eq_norm_meanEmbedding_sub hϕ_cont.integrable_of_compactSpace
      hϕ_cont.integrable_of_compactSpace).symm
  simp_rw [hmmd_eq]

end CompactMetrization

/-- Empirical occupation probability measure in `ProbabilityMeasure X`, equal to
`⟨empiricalOccupationMeasure X_traj T, ...⟩` for $T \ge 1$ and anchored at `π₀` when $T = 0$. -/
noncomputable def empiricalOccupationProbMeasure {X : Type*} [MeasurableSpace X]
    (X_traj : ℕ → X) (T : ℕ) (π₀ : ProbabilityMeasure X) : ProbabilityMeasure X :=
  if hT : 1 ≤ T then
    ⟨empiricalOccupationMeasure X_traj T, isProbabilityMeasure_empiricalOccupationMeasure X_traj hT⟩
  else
    π₀

/-- Definitional unfolding of `empiricalOccupationProbMeasure`. -/
theorem empiricalOccupationProbMeasure_def {X : Type*} [MeasurableSpace X]
    (X_traj : ℕ → X) (T : ℕ) (π₀ : ProbabilityMeasure X) :
    empiricalOccupationProbMeasure X_traj T π₀ =
      if hT : 1 ≤ T then
        ⟨empiricalOccupationMeasure X_traj T,
          isProbabilityMeasure_empiricalOccupationMeasure X_traj hT⟩
      else
        π₀ :=
  rfl

@[simp, grind =]
theorem empiricalOccupationProbMeasure_zero {X : Type*} [MeasurableSpace X]
    (X_traj : ℕ → X) (π₀ : ProbabilityMeasure X) :
    empiricalOccupationProbMeasure X_traj 0 π₀ = π₀ := by
  simp [empiricalOccupationProbMeasure_def]

theorem coe_empiricalOccupationProbMeasure_of_one_le {X : Type*} [MeasurableSpace X]
    (X_traj : ℕ → X) {T : ℕ} (hT : 1 ≤ T) (π₀ : ProbabilityMeasure X) :
    (empiricalOccupationProbMeasure X_traj T π₀ : Measure X) =
      empiricalOccupationMeasure X_traj T := by
  simp [empiricalOccupationProbMeasure_def, hT]

/-- **Almost-sure weak convergence of empirical occupation measures**:
on a compact Hausdorff Borel state space $X$, if $P$ satisfies `IsUniformMMDRelaxed P π ϕ C θ` and
the induced kernel $k(x, y) = \langle \phi(x), \phi(y) \rangle_{\mathcal{H}}$ is jointly continuous
and characteristic, then from any initial probability distribution $\nu$,
$\hat{\mu}_T \to \pi$ weakly in `ProbabilityMeasure X` almost surely as $T \to \infty$. -/
theorem ae_tendsto_empiricalOccupationProbMeasure {X Ω H : Type*}
    [TopologicalSpace X] [T2Space X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : Kernel X X) [IsMarkovKernel P]
    {ν π : Measure X} [IsProbabilityMeasure ν] [IsProbabilityMeasure π]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : ℕ → Ω → X}
    (hY : HasLaw (fun ω n ↦ Y n ω) (markovChainLaw ν P) μ)
    {ϕ : X → H} {C θ : ℝ} (hrel : IsUniformMMDRelaxed P π ϕ C θ)
    (hk_cont : Continuous (Function.uncurry fun x y ↦ ⟪ϕ x, ϕ y⟫_ℝ))
    (hk_char : IsCharacteristicKernel (fun x y ↦ ⟪ϕ x, ϕ y⟫_ℝ)) :
    let π_prob : ProbabilityMeasure X := ⟨π, inferInstance⟩
    ∀ᵐ ω ∂μ, Tendsto
      (fun T : ℕ ↦ empiricalOccupationProbMeasure (fun n ↦ Y n ω) T π_prob)
      atTop (𝓝 π_prob) := by
  intro π_prob
  have hϕ_cont : Continuous ϕ := continuous_of_continuous_inner_kernel hk_cont
  have hϕ_sm : StronglyMeasurable ϕ :=
    hϕ_cont.stronglyMeasurable_of_hasCompactSupport (.of_compactSpace _)
  filter_upwards [ae_tendsto_mmd_empiricalOccupationMeasure P hY hrel hϕ_sm] with ω hω
  rw [tendsto_probabilityMeasure_iff_tendsto_mmd hk_cont hk_char]
  refine hω.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with T hT
  rw [coe_empiricalOccupationProbMeasure_of_one_le _ hT]
  rfl

end AlmostSureAndWeakConvergence

end Papers.arxiv_2610_13916
