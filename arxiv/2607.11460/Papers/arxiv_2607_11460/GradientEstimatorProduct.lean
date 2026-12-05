module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hubert Villuendas, Mathieu Besançon, Jérôme
   Malick, "First-Order Methods for Wasserstein Distributionally Robust Constrained
   Optimization", arXiv:2607.11460 (v2), https://arxiv.org/abs/2607.11460. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_11460.Defs
public import Papers.arxiv_2607_11460.SupportingLemmas

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Basic
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.ChiSquared.Basic

/-!
# Monte Carlo Gradient Estimator: Product Space and Moment Helpers

Canonical product probability space for the mini-batch Monte Carlo gradient estimator, Fubini and
mini-batch conditioning identities, eighth-moment bounds for `gaussianCenterMeasure`, and `L²`
orthogonality helpers for Villuendas, Besançon, and Malick (`arXiv:2607.11460v2`), under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_11460.mcLocalSampleMeasure`, `mcAllSamplesMeasure`, `mcBatchMeasure`,
  `isProbabilityMeasure_mcBatchMeasure`, `integral_mcBatchMeasure`,
  `integral_mcMiniBatchGradX_eq`, `integral_mcMiniBatchGradLam_eq`.
* `Papers.arxiv_2607_11460.integral_pow_eight_norm_sub_gaussianCenterMeasure`,
  `memLp_sq_norm_sub_gaussianCenterMeasure_four`, `integral_norm_sq_finset_sum_pi`.

## Source correspondence

* `wdro.tex:492-496` (`eq: gradient estimate`): `mcLocalSampleMeasure`, `mcAllSamplesMeasure`,
  `mcBatchMeasure`.
* `wdro.tex:506-516` (`Proposition 2`): `integral_mcMiniBatchGradX_eq`,
  `integral_mcMiniBatchGradLam_eq`.
* `wdro.tex:1433-1440` (`Lemma: mini-batch unbiasedness`): `integral_mcMiniBatch_avg_eq`.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2607_11460

/-! ### 1. Canonical product probability space and mini-batch conditioning -/

section ProductSpace

/-- Product Gaussian measure `𝓝(ξ, σ² I)^⊗S` for `S` i.i.d. local Monte Carlo draws. -/
def mcLocalSampleMeasure {d : ℕ} (S : ℕ) (ξ : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    Measure (Fin S → EuclideanSpace ℝ (Fin d)) :=
  Measure.pi (fun _ : Fin S ↦ gaussianCenterMeasure ξ σ)

/-- Definitional unfolding of `mcLocalSampleMeasure`. -/
theorem mcLocalSampleMeasure_def {d : ℕ} (S : ℕ) (ξ : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    mcLocalSampleMeasure S ξ σ = Measure.pi (fun _ : Fin S ↦ gaussianCenterMeasure ξ σ) := by
  rfl

/-- `mcLocalSampleMeasure S ξ σ` is a probability measure. -/
instance instIsProbabilityMeasureMcLocalSampleMeasure {d : ℕ} (S : ℕ)
    (ξ : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    IsProbabilityMeasure (mcLocalSampleMeasure S ξ σ) := by
  rw [mcLocalSampleMeasure_def]; infer_instance

/-- Joint product Gaussian measure across all `N` empirical centers `ξHat 0, …, ξHat (N - 1)`. -/
def mcAllSamplesMeasure {d N : ℕ} (S : ℕ) (ξHat : Fin N → EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    Measure (Fin N → Fin S → EuclideanSpace ℝ (Fin d)) :=
  Measure.pi (fun k ↦ mcLocalSampleMeasure S (ξHat k) σ)

/-- Definitional unfolding of `mcAllSamplesMeasure`. -/
theorem mcAllSamplesMeasure_def {d N : ℕ} (S : ℕ) (ξHat : Fin N → EuclideanSpace ℝ (Fin d))
    (σ : ℝ) :
    mcAllSamplesMeasure S ξHat σ = Measure.pi (fun k ↦ mcLocalSampleMeasure S (ξHat k) σ) := by
  rfl

/-- `mcAllSamplesMeasure S ξHat σ` is a probability measure. -/
instance instIsProbabilityMeasureMcAllSamplesMeasure {d N : ℕ} (S : ℕ)
    (ξHat : Fin N → EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    IsProbabilityMeasure (mcAllSamplesMeasure S ξHat σ) := by
  rw [mcAllSamplesMeasure_def]; infer_instance

/-- Canonical joint probability measure on `(J, ζ)` for mini-batch `J` and local samples `ζ`. -/
def mcBatchMeasure {d N : ℕ} (b S : ℕ) (ξHat : Fin N → EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    Measure (Finset (Fin N) × (Fin N → Fin S → EuclideanSpace ℝ (Fin d))) :=
  (miniBatchMeasure N b).prod (mcAllSamplesMeasure S ξHat σ)

/-- Definitional unfolding of `mcBatchMeasure`. -/
theorem mcBatchMeasure_def {d N : ℕ} (b S : ℕ) (ξHat : Fin N → EuclideanSpace ℝ (Fin d))
    (σ : ℝ) :
    mcBatchMeasure b S ξHat σ = (miniBatchMeasure N b).prod (mcAllSamplesMeasure S ξHat σ) := by
  rfl

/-- `mcBatchMeasure b S ξHat σ` is a probability measure whenever `b ≤ N`. -/
theorem isProbabilityMeasure_mcBatchMeasure {d N : ℕ} {b S : ℕ} (hbN : b ≤ N)
    (ξHat : Fin N → EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    IsProbabilityMeasure (mcBatchMeasure b S ξHat σ) := by
  rw [mcBatchMeasure_def]; have := isProbabilityMeasure_miniBatchMeasure hbN; infer_instance

/-- Expectation of a single coordinate functional under a finite product probability measure. -/
theorem integral_eval_pi {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (i : ι) {g : α i → F}
    (hg : AEStronglyMeasurable g (μ i)) :
    ∫ ω : ∀ k, α k, g (ω i) ∂Measure.pi μ = ∫ x, g x ∂(μ i) := by
  have hmp := measurePreserving_eval μ i
  rw [← hmp.map_eq, integral_map (measurable_pi_apply i).aemeasurable (hmp.map_eq.symm ▸ hg)]

/-- Slice-wise `MemLp` over a finite first factor lifts to `MemLp` on the product measure. -/
theorem memLp_finsetProd {α β F : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] {μ : Measure α} [IsProbabilityMeasure μ]
    {ν : Measure β} [SFinite ν] [NormedAddCommGroup F] {p : ℝ≥0∞} {g : α → β → F}
    (hg : ∀ a : α, MemLp (g a) p ν) : MemLp (fun ω : α × β ↦ g ω.1 ω.2) p (μ.prod ν) := by
  have := Fintype.ofFinite α
  rw [show (fun ω : α × β ↦ g ω.1 ω.2) = fun ω ↦ ∑ a : α, Set.indicator ({a} ×ˢ Set.univ)
      (fun q : α × β ↦ g a q.2) ω from funext fun ⟨a₀, _⟩ ↦ by
    rw [Finset.sum_eq_single a₀ (fun _ _ hb ↦ Set.indicator_of_notMem (by simp [Ne.symm hb]) _)
      (fun h ↦ (h (Finset.mem_univ a₀)).elim), Set.indicator_of_mem (by simp)]]
  exact memLp_finsetSum Finset.univ fun a _ ↦ ((hg a).comp_measurePreserving
    measurePreserving_snd).indicator ((MeasurableSet.singleton a).prod .univ).nullMeasurableSet

private lemma integrable_mcBatchMeasure_of_slices {d N b S : ℕ} (hbN : b ≤ N)
    (ξHat : Fin N → EuclideanSpace ℝ (Fin d)) (σ : ℝ) {F : Type*} [NormedAddCommGroup F]
    {g : Finset (Fin N) → (Fin N → Fin S → EuclideanSpace ℝ (Fin d)) → F}
    (hg : ∀ J : Finset (Fin N), Integrable (g J) (mcAllSamplesMeasure S ξHat σ)) :
    Integrable (fun ω ↦ g ω.1 ω.2) (mcBatchMeasure b S ξHat σ) := by
  rw [mcBatchMeasure_def]; have := isProbabilityMeasure_miniBatchMeasure hbN
  exact (memLp_finsetProd fun J ↦ memLp_one_iff_integrable.mpr (hg J)).integrable le_rfl

/-- Fubini integration formula over `mcBatchMeasure b S ξHat σ` when each slice is integrable. -/
theorem integral_mcBatchMeasure {d N b S : ℕ} (hbN : b ≤ N)
    (ξHat : Fin N → EuclideanSpace ℝ (Fin d)) (σ : ℝ) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : Finset (Fin N) → (Fin N → Fin S → EuclideanSpace ℝ (Fin d)) → F}
    (hg : ∀ J : Finset (Fin N), Integrable (g J) (mcAllSamplesMeasure S ξHat σ)) :
    ∫ ω, g ω.1 ω.2 ∂mcBatchMeasure b S ξHat σ =
      ∫ J, (∫ ζ, g J ζ ∂mcAllSamplesMeasure S ξHat σ) ∂miniBatchMeasure N b := by
  have hint := integrable_mcBatchMeasure_of_slices hbN ξHat σ hg
  rw [mcBatchMeasure_def] at hint ⊢; exact integral_prod (fun ω ↦ g ω.1 ω.2) hint

/-- Expectation of a generic mini-batch average of local sample estimators over `mcBatchMeasure`. -/
theorem integral_mcMiniBatch_avg_eq {d N b S : ℕ} (hb : 1 ≤ b) (hbN : b ≤ N) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (ξHat : Fin N → EuclideanSpace ℝ (Fin d)) (σ : ℝ)
    (Y : Fin N → (Fin S → EuclideanSpace ℝ (Fin d)) → F)
    (hint : ∀ k : Fin N, Integrable (Y k) (mcLocalSampleMeasure S (ξHat k) σ)) :
    ∫ ω : Finset (Fin N) × (Fin N → Fin S → EuclideanSpace ℝ (Fin d)),
        (ω.1.card : ℝ)⁻¹ • ∑ k ∈ ω.1, Y k (ω.2 k) ∂mcBatchMeasure b S ξHat σ =
      (N : ℝ)⁻¹ • ∑ k : Fin N, ∫ ζk, Y k ζk ∂mcLocalSampleMeasure S (ξHat k) σ := by
  have hY_int : ∀ k : Fin N, Integrable (fun ζ ↦ Y k (ζ k)) (mcAllSamplesMeasure S ξHat σ) :=
    fun k ↦ ((mcAllSamplesMeasure_def S ξHat σ ▸ measurePreserving_eval _ k).integrable_comp
      (hint k).aestronglyMeasurable).mpr (hint k)
  have hint_prod : Integrable (fun ω : Finset (Fin N) × (Fin N → Fin S → EuclideanSpace ℝ (Fin d))
      ↦ (ω.1.card : ℝ)⁻¹ • ∑ k ∈ ω.1, Y k (ω.2 k)) (mcBatchMeasure b S ξHat σ) :=
    integrable_mcBatchMeasure_of_slices hbN ξHat σ fun J ↦
      (integrable_finsetSum J fun k _ ↦ hY_int k).smul (J.card : ℝ)⁻¹
  have := isProbabilityMeasure_miniBatchMeasure hbN
  rw [mcBatchMeasure_def] at hint_prod ⊢; rw [integral_prod_symm _ hint_prod]
  simp_rw [integral_miniBatchAvg_card_eq hb hbN (fun k ↦ Y k _)]
  rw [integral_smul, integral_finsetSum Finset.univ fun k _ ↦ hY_int k]
  refine congr_arg ((N : ℝ)⁻¹ • ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [mcAllSamplesMeasure_def]; exact integral_eval_pi _ k (hint k).aestronglyMeasurable

/-- Mini-batch conditioning identity for `mcMiniBatchGradX` (`1 ≤ b ≤ N`). -/
theorem integral_mcMiniBatchGradX_eq {d N b S : ℕ} (hb : 1 ≤ b) (hbN : b ≤ N) {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ξHat : Fin N → EuclideanSpace ℝ (Fin d)) (ε σ : ℝ) (x : E) (lam : ℝ)
    (hint : ∀ k : Fin N, Integrable (fun ζk ↦ mcLocalGradX f c ε x lam (ξHat k) ζk)
      (mcLocalSampleMeasure S (ξHat k) σ)) :
    ∫ ω, mcMiniBatchGradX f c ξHat ε x lam ω.1 ω.2 ∂mcBatchMeasure b S ξHat σ =
      (N : ℝ)⁻¹ • ∑ k : Fin N,
        ∫ ζk, mcLocalGradX f c ε x lam (ξHat k) ζk ∂mcLocalSampleMeasure S (ξHat k) σ := by
  simpa only [mcMiniBatchGradX_def] using integral_mcMiniBatch_avg_eq hb hbN ξHat σ
    (fun k ζk ↦ mcLocalGradX f c ε x lam (ξHat k) ζk) hint

/-- Mini-batch conditioning identity for `mcMiniBatchGradLam` (`1 ≤ b ≤ N`). -/
theorem integral_mcMiniBatchGradLam_eq {d N b S : ℕ} (hb : 1 ≤ b) (hbN : b ≤ N) {E : Type*}
    (f : E → EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ξHat : Fin N → EuclideanSpace ℝ (Fin d)) (ε σ ϱ : ℝ) (x : E) (lam : ℝ)
    (hint : ∀ k : Fin N, Integrable (fun ζk ↦ mcLocalCostAvg f c ε x lam (ξHat k) ζk)
      (mcLocalSampleMeasure S (ξHat k) σ)) :
    ∫ ω, mcMiniBatchGradLam f c ξHat ε ϱ x lam ω.1 ω.2 ∂mcBatchMeasure b S ξHat σ =
      ϱ - (N : ℝ)⁻¹ * ∑ k : Fin N,
        ∫ ζk, mcLocalCostAvg f c ε x lam (ξHat k) ζk ∂mcLocalSampleMeasure S (ξHat k) σ := by
  let Y : Fin N → (Fin S → EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun k ζk ↦ mcLocalCostAvg f c ε x lam (ξHat k) ζk
  have hY_int : ∀ k : Fin N, Integrable (fun ζ ↦ Y k (ζ k)) (mcAllSamplesMeasure S ξHat σ) :=
    fun k ↦ ((mcAllSamplesMeasure_def S ξHat σ ▸ measurePreserving_eval _ k).integrable_comp
      (hint k).aestronglyMeasurable).mpr (hint k)
  have havg_int : Integrable (fun ω : Finset (Fin N) × (Fin N → Fin S → EuclideanSpace ℝ (Fin d))
      ↦ (ω.1.card : ℝ)⁻¹ * ∑ k ∈ ω.1, Y k (ω.2 k)) (mcBatchMeasure b S ξHat σ) :=
    integrable_mcBatchMeasure_of_slices hbN ξHat σ fun J ↦
      (integrable_finsetSum J fun k _ ↦ hY_int k).const_mul (J.card : ℝ)⁻¹
  have := isProbabilityMeasure_mcBatchMeasure (S := S) hbN ξHat σ
  simp_rw [mcMiniBatchGradLam_def]
  rw [integral_sub (integrable_const ϱ) havg_int, integral_const, probReal_univ, one_smul]
  congr 1; simpa only [smul_eq_mul] using integral_mcMiniBatch_avg_eq hb hbN ξHat σ Y hint

end ProductSpace

/-! ### 2. Gaussian eighth moments and Hilbert product `L²` helpers -/

section MomentAndVarianceHelpers

private lemma comp_add_smul_pow_eight {d : ℕ} (ξ : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    ((fun ζ ↦ ‖ξ - ζ‖ ^ 8) ∘ fun z ↦ ξ + σ • z) = fun z ↦ σ ^ 8 * ‖z‖ ^ 8 := funext fun z ↦ by
  have h8 : |σ| ^ 8 = σ ^ 8 := by rw [show |σ| ^ 8 = (|σ| ^ 2) ^ 4 by ring, sq_abs]; ring
  simp [norm_smul, Real.norm_eq_abs, mul_pow, h8]

/-- Integrability of `‖ξ - ζ‖ ^ 8` under `gaussianCenterMeasure ξ σ`. -/
theorem integrable_pow_eight_norm_sub_gaussianCenterMeasure {d : ℕ}
    (ξ : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    Integrable (fun ζ ↦ ‖ξ - ζ‖ ^ 8) (gaussianCenterMeasure ξ σ) := by
  have h8 : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 8) (stdGaussian _) := by
    simpa only [id_eq] using (IsGaussian.memLp_id (stdGaussian _) 8
      ENNReal.ofNat_ne_top).integrable_norm_pow (by norm_num)
  rw [gaussianCenterMeasure_eq_map_stdGaussian, integrable_map_measure (by fun_prop)
    (by fun_prop), comp_add_smul_pow_eight]; exact h8.const_mul (σ ^ 8)

/-- Closed-form eighth moment `σ⁸ d (d + 2) (d + 4) (d + 6)` under `gaussianCenterMeasure ξ σ`. -/
theorem integral_pow_eight_norm_sub_gaussianCenterMeasure {d : ℕ}
    (ξ : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    ∫ ζ, ‖ξ - ζ‖ ^ 8 ∂gaussianCenterMeasure ξ σ = σ ^ 8 * d * (d + 2) * (d + 4) * (d + 6) := by
  have hstd : ∫ z : EuclideanSpace ℝ (Fin d), ‖z‖ ^ 8 ∂stdGaussian _ =
      d * (d + 2) * (d + 4) * (d + 6) := by
    rw [show ∫ z : EuclideanSpace ℝ (Fin d), ‖z‖ ^ 8 ∂stdGaussian _ =
        ∫ x : ℝ, x ^ 4 ∂TauCeti.Probability.chiSquaredMeasure d from by
      rw [← show (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun z ↦ ‖z‖ ^ 2) =
          TauCeti.Probability.chiSquaredMeasure d by simp, integral_map (by fun_prop) (by fun_prop)]
      simp_rw [show ∀ z : EuclideanSpace ℝ (Fin d), (‖z‖ ^ 2) ^ 4 = ‖z‖ ^ 8 from fun _ ↦ by ring]]
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp [TauCeti.Probability.chiSquaredMeasure_zero]
    · have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
      rw [show ∫ x : ℝ, x ^ 4 ∂TauCeti.Probability.chiSquaredMeasure d =
          ∫ x : ℝ, x ^ (4 : ℝ) ∂TauCeti.Probability.chiSquaredMeasure d from
          integral_congr_ae (ae_of_all _ fun x ↦ (Real.rpow_ofNat x 4).symm),
        TauCeti.Probability.integral_rpow_chiSquaredMeasure hdR (by linarith),
        show (d : ℝ) / 2 + 4 = (d : ℝ) / 2 + 3 + 1 by ring, Real.Gamma_add_one (by positivity),
        show (d : ℝ) / 2 + 3 = (d : ℝ) / 2 + 2 + 1 by ring, Real.Gamma_add_one (by positivity),
        show (d : ℝ) / 2 + 2 = (d : ℝ) / 2 + 1 + 1 by ring, Real.Gamma_add_one (by positivity),
        Real.Gamma_add_one (half_pos hdR).ne']; field_simp; ring
  rw [integral_gaussianCenterMeasure ξ σ _ (by fun_prop), show (fun z : EuclideanSpace ℝ (Fin d)
      ↦ ‖ξ - (ξ + σ • z)‖ ^ 8) = (fun ζ ↦ ‖ξ - ζ‖ ^ 8) ∘ fun z ↦ ξ + σ • z from rfl,
    comp_add_smul_pow_eight, integral_const_mul, hstd]; ring

/-- `ζ ↦ ‖ξ - ζ‖ ^ 2` lies in `L⁴(gaussianCenterMeasure ξ σ)`. -/
theorem memLp_sq_norm_sub_gaussianCenterMeasure_four {d : ℕ}
    (ξ : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    MemLp (fun ζ ↦ ‖ξ - ζ‖ ^ 2) 4 (gaussianCenterMeasure ξ σ) := by
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by simp)
    (by fun_prop)]; simp only [ENNReal.toReal_ofNat]
  convert (integrable_pow_eight_norm_sub_gaussianCenterMeasure ξ σ).lintegral_lt_top using 3
    with ζ
  rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _), ENNReal.rpow_ofNat,
    ← ENNReal.ofReal_pow (sq_nonneg _), ← pow_mul]

/-- Orthogonality of zero-mean `L²` coordinate functions under a finite product measure. -/
theorem integral_norm_sq_finset_sum_pi {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (Z : ∀ i, α i → F) (s : Finset ι) (hZ : ∀ i ∈ s, MemLp (Z i) 2 (μ i))
    (hmean : ∀ i ∈ s, ∫ x, Z i x ∂(μ i) = 0) :
    ∫ ω, ‖∑ i ∈ s, Z i (ω i)‖ ^ 2 ∂Measure.pi μ = ∑ i ∈ s, ∫ x, ‖Z i x‖ ^ 2 ∂(μ i) := by
  have hZ_pi : ∀ i ∈ s, MemLp (fun ω : ∀ k, α k ↦ Z i (ω i)) 2 (Measure.pi μ) :=
    fun i hi ↦ (hZ i hi).comp_measurePreserving (measurePreserving_eval μ i)
  have h_in : ∀ i ∈ s, ∀ j ∈ s, Integrable (fun ω : ∀ k, α k ↦ ⟪Z i (ω i), Z j (ω j)⟫)
      (Measure.pi μ) := fun i hi j hj ↦ (MemLp.integrable_mul (hZ_pi i hi).norm
    (hZ_pi j hj).norm).mono' (continuous_inner.comp_aestronglyMeasurable₂
      (hZ_pi i hi).aestronglyMeasurable (hZ_pi j hj).aestronglyMeasurable) (ae_of_all _ fun _ ↦
        by simpa only [Real.norm_eq_abs, Pi.mul_apply] using abs_real_inner_le_norm _ _)
  have hsq_eq : ∀ ω : ∀ k, α k,
      ‖∑ i ∈ s, Z i (ω i)‖ ^ 2 = ∑ i ∈ s, ∑ j ∈ s, ⟪Z i (ω i), Z j (ω j)⟫ := fun ω ↦ by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    exact Finset.sum_congr rfl fun _ _ ↦ inner_sum _ _ _
  simp_rw [hsq_eq]
  rw [integral_finsetSum s fun i hi ↦ integrable_finsetSum s fun j hj ↦ h_in i hi j hj]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [integral_finsetSum s fun j hj ↦ h_in i hi j hj, Finset.sum_eq_single_of_mem i hi (fun j hj
    hji ↦ by
    have hind := (iIndepFun_pi (μ := μ) fun _ ↦ measurable_id.aemeasurable).indepFun hji.symm
    have hmap : (Measure.pi μ).map (fun ω ↦ (ω i, ω j)) = (μ i).prod (μ j) := by
      rw [hind.map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable
        (measurable_pi_apply j).aemeasurable, (measurePreserving_eval μ i).map_eq,
        (measurePreserving_eval μ j).map_eq]
    have hprod : Integrable (fun p : α i × α j ↦ ⟪Z i p.1, Z j p.2⟫) ((μ i).prod (μ j)) :=
      (((hZ i hi).norm.integrable one_le_two).mul_prod ((hZ j hj).norm.integrable
        one_le_two)).mono' (continuous_inner.comp_aestronglyMeasurable₂
          (hZ i hi).aestronglyMeasurable.comp_fst (hZ j hj).aestronglyMeasurable.comp_snd)
        (ae_of_all _ fun _ ↦ by simpa only [Real.norm_eq_abs] using abs_real_inner_le_norm _ _)
    have himap := integral_map ((measurable_pi_apply i).prodMk
      (measurable_pi_apply j)).aemeasurable (hmap ▸ hprod.aestronglyMeasurable)
    rw [hmap, integral_prod _ hprod] at himap
    have h0 : ∀ a : α i, ∫ b : α j, ⟪Z i a, Z j b⟫ ∂(μ j) = 0 := fun a ↦ by
      change ∫ b : α j, innerSL ℝ (Z i a) (Z j b) ∂(μ j) = 0
      rw [ContinuousLinearMap.integral_comp_comm _ ((hZ j hj).integrable one_le_two),
        hmean j hj, map_zero]
    simp_rw [h0, integral_zero] at himap; exact himap.symm)]
  simp_rw [real_inner_self_eq_norm_sq]
  exact integral_eval_pi μ i (hZ i hi).norm.integrable_sq.aestronglyMeasurable

/-- Pythagorean identity for `E[‖U + v‖²]` when `U` has mean zero in a Hilbert space. -/
theorem integral_norm_sq_add_const_of_integral_eq_zero {Ω F : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] {U : Ω → F} (hU : MemLp U 2 P) (hU0 : ∫ ω, U ω ∂P = 0) (v : F) :
    ∫ ω, ‖U ω + v‖ ^ 2 ∂P = ∫ ω, ‖U ω‖ ^ 2 ∂P + ‖v‖ ^ 2 := by
  have heq : (fun ω ↦ ⟪U ω, v⟫) = fun ω ↦ innerSL ℝ v (U ω) := funext fun _ ↦ real_inner_comm _ _
  have hinner : Integrable (fun ω ↦ ⟪U ω, v⟫) P := by
    simpa only [Function.comp_def, ← heq] using
      (innerSL ℝ v).integrable_comp (hU.integrable one_le_two)
  have hcross : ∫ ω, 2 * ⟪U ω, v⟫ ∂P = 0 := by
    rw [integral_const_mul, heq, ContinuousLinearMap.integral_comp_comm _
      (hU.integrable one_le_two), hU0, map_zero, mul_zero]
  have hsq : Integrable (fun ω ↦ ‖U ω‖ ^ 2 + 2 * ⟪U ω, v⟫) P :=
    hU.norm.integrable_sq.add (hinner.const_mul 2)
  simp_rw [norm_add_sq_real]; rw [integral_add hsq (integrable_const _),
    integral_add hU.norm.integrable_sq (hinner.const_mul 2), hcross, add_zero, integral_const,
    probReal_univ, one_smul]

/-- Variance minimizes mean squared deviation in a Hilbert space. -/
theorem integral_norm_sq_sub_integral_le {Ω F : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {Y : Ω → F} (hY : MemLp Y 2 P) (v : F) :
    ∫ ω, ‖Y ω - ∫ ω', Y ω' ∂P‖ ^ 2 ∂P ≤ ∫ ω, ‖Y ω - v‖ ^ 2 ∂P := by
  let m : F := ∫ ω', Y ω' ∂P
  have h0 : ∫ ω, (Y ω - m) ∂P = 0 := by rw [integral_sub (hY.integrable one_le_two)
    (integrable_const m), integral_const, probReal_univ, one_smul, sub_self]
  have hadd := integral_norm_sq_add_const_of_integral_eq_zero (hY.sub (memLp_const m)) h0 (m - v)
  simp only [Pi.sub_apply, sub_add_sub_cancel] at hadd; linarith [sq_nonneg ‖m - v‖]

/-- Cauchy-Schwarz `L¹ ≤ √(L²)` inequality on probability spaces. -/
theorem integral_norm_le_sqrt_integral_norm_sq {Ω F : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup F] {g : Ω → F}
    (hg : MemLp g 2 P) : ∫ ω, ‖g ω‖ ∂P ≤ Real.sqrt (∫ ω, ‖g ω‖ ^ 2 ∂P) := by
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := P) (p := 2) (q := 2)
    ⟨by norm_num, by positivity, by positivity⟩ (ae_of_all _ fun _ ↦ zero_le_one)
    (ae_of_all _ fun ω ↦ norm_nonneg (g ω)) (memLp_const (1 : ℝ))
    (by simpa only [ENNReal.ofReal_ofNat] using hg.norm)
  simp only [Real.rpow_two, one_pow, integral_const, probReal_univ, smul_eq_mul, mul_one,
    Real.one_rpow, one_mul] at hcs; rwa [← Real.sqrt_eq_rpow] at hcs

end MomentAndVarianceHelpers

end Papers.arxiv_2607_11460

end
