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

public import Mathlib.Probability.Kernel.WithDensity
public import Papers.arxiv_2610_13916.IntegralProbabilityMetric
public import TauCeti.Probability.Distributions.Gaussian.Periodization

import Mathlib.MeasureTheory.Function.Floor

/-!
# Noisy Doubling Map Dynamics, Doeblin Ergodicity, and One-Step Prediction

This module formalizes the stochastic dynamical system, wrapped Gaussian noise law, Markov
transition kernel, total-variation ergodicity, Fourier mode action, and one-step regression
innovations for the noisy doubling map on $[0, 1)$ (`Set.Ico (0 : ℝ) 1`) from Appendix B.4 of
Kachaiev, Brogat-Motte, Villa, and Rosasco (`arXiv:2610.13916v1`).

## Main declarations

- `instMeasureSpaceIcoZeroOne`,
  `instIsProbabilityMeasureVolumeIcoZeroOne`,
  `integral_icoZeroOne_eq_setIntegral`,
  `integral_icoZeroOne_eq_intervalIntegral`,
  `integral_sq_abs_volume_icoZeroOne`: subtype Lebesgue probability measure on
  $[0, 1)$, integration bridges, and second moment $\int_0^1 |x|^2\,\mathrm{d}x = 1/3$.
- `wrappedGaussianDensity`, `doublingNoiseScale`,
  `map_fract_gaussianReal_eq_withDensity`,
  `integral_cexp_mul_wrappedGaussianDensity`,
  `wrappedGaussianDensity_eq_fourierCosSeries`,
  `wrappedGaussianDensity_doublingNoiseScale_bounds`: wrapped Gaussian density,
  pushforward law, Fourier coefficients, cosine series, and uniform bounds $[1/3, 5/3]$.
- `noisyDoublingKernel`, `noisyDoublingKernel_eq_withDensity`,
  `invariant_noisyDoublingKernel_volume`,
  `smul_volume_le_noisyDoublingKernel`, `doublingResidualKernel`,
  `noisyDoublingKernel_eq_add_doublingResidualKernel`,
  `probTvDist_noisyDoublingKernel_pow_comp_le`,
  `eq_volume_of_invariant_noisyDoublingKernel`,
  `integral_cexp_noisyDoublingKernel_doublingNoiseScale`: noisy doubling Markov
  kernel, stationarity, Doeblin splitting, geometric TV contraction, uniqueness, and Fourier action.
- `doublingRegression`, `integral_mul_cos_two_pi_nat`,
  `integral_mul_sin_two_pi_nat`, `doublingRegression_eq_tsum`,
  `abs_sub_doublingRegression_le_one`,
  `integral_sq_sub_doublingRegression_le`: one-step prediction function, trigonometric
  moments and sine series, and bounded-innovation bounds ($M = 1$, $\sigma^2 = 1/4$).

## Source correspondence

- `\label{eq:nd-dynamics}` (`expanding_map.tex:4-14, 83`): `doublingNoiseScale`,
  `doublingNoiseScale_pos`, `noisyDoublingKernel`,
  `instIsMarkovKernelNoisyDoublingKernel`,
  `integral_sq_abs_volume_icoZeroOne`.
- `\label{eq:nd-noise}`, `\label{eq:nd-noise-fourier}`, `\label{eq:nd-noise-bounds}`
  (`expanding_map.tex:25-60`): `wrappedGaussianDensity`,
  `wrappedGaussianDensity_nonneg`, `wrappedGaussianDensity_periodic`,
  `continuous_wrappedGaussianDensity`,
  `map_fract_gaussianReal_eq_withDensity`,
  `integral_wrappedGaussianDensity_Ico`,
  `integral_cexp_mul_wrappedGaussianDensity`,
  `exp_doublingNoiseScale_mul_sq`,
  `integral_cexp_mul_wrappedGaussianDensity_doublingNoiseScale`,
  `wrappedGaussianDensity_eq_fourierCosSeries`,
  `wrappedGaussianDensity_doublingNoiseScale_eq_tsum`,
  `wrappedGaussianDensity_doublingNoiseScale_bounds`.
- Transition density, stationarity, Doeblin splitting, TV contraction, and
  `\label{eq:nd-fourier-action}` (`expanding_map.tex:61-90`):
  `noisyDoublingKernel_eq_withDensity`,
  `integral_wrappedGaussianDensity_sub_two_mul`,
  `invariant_noisyDoublingKernel_volume`,
  `smul_volume_le_noisyDoublingKernel`, `doublingResidualKernel`,
  `noisyDoublingKernel_eq_add_doublingResidualKernel`,
  `invariant_doublingResidualKernel_volume`,
  `exists_residualKernel_noisyDoublingKernel`,
  `probTvDist_noisyDoublingKernel_comp_le`,
  `probTvDist_noisyDoublingKernel_pow_comp_le`,
  `eq_volume_of_invariant_noisyDoublingKernel`,
  `integral_cexp_noisyDoublingKernel`,
  `integral_cexp_noisyDoublingKernel_doublingNoiseScale`.
- `\label{eq:nd-regression}` and bounded innovations (`expanding_map.tex:345-380`):
  `doublingRegression`, `doublingRegression_eq_intervalIntegral`,
  `integral_mul_cos_two_pi_nat`, `integral_mul_sin_two_pi_nat`,
  `doublingRegression_eq_tsum`, `doublingRegression_mem_Icc`,
  `integral_innovation_noisyDoublingKernel`,
  `abs_sub_doublingRegression_le_one`,
  `integral_sq_sub_doublingRegression_le`.
-/

@[expose] public section

open Filter ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2610_13916

open MeasureTheory

/-! ### 1. Subtype Lebesgue probability space on $[0, 1)$ -/

section SubtypeLebesgueIco

/-- Canonical Lebesgue measure space on the half-open unit interval $[0, 1)$, induced by restricting
real Lebesgue measure along `Subtype.val`. -/
noncomputable scoped instance instMeasureSpaceIcoZeroOne : MeasureSpace (Set.Ico (0 : ℝ) 1) :=
  Measure.Subtype.measureSpace

/-- Definitional characterization of `volume` on `Set.Ico (0 : ℝ) 1` as the subtype pullback of
real Lebesgue measure. -/
private theorem volume_icoZeroOne_def :
    (volume : Measure (Set.Ico (0 : ℝ) 1)) = volume.comap Subtype.val :=
  rfl

/-- Subtype Lebesgue measure on $[0, 1)$ is a probability measure. -/
scoped instance instIsProbabilityMeasureVolumeIcoZeroOne :
    IsProbabilityMeasure (volume : Measure (Set.Ico (0 : ℝ) 1)) where
  measure_univ := by
    rw [Measure.Subtype.volume_univ nullMeasurableSet_Ico, Real.volume_Ico, sub_zero,
      ENNReal.ofReal_one]

private theorem measurableEmbedding_coe_icoZeroOne :
    MeasurableEmbedding ((↑) : Set.Ico (0 : ℝ) 1 → ℝ) :=
  MeasurableEmbedding.subtype_coe measurableSet_Ico

/-- Subtype Lebesgue measure on $[0, 1)$ assigns measure zero to singletons. -/
scoped instance instNullSingletonClassVolumeIcoZeroOne :
    NullSingletonClass (volume : Measure (Set.Ico (0 : ℝ) 1)) where
  measure_singleton x := by
    rw [volume_icoZeroOne_def, measurableEmbedding_coe_icoZeroOne.comap_apply, image_singleton,
      measure_singleton]

/-- Bochner integration against `volume` on `Set.Ico (0 : ℝ) 1` agrees with set integration over
`Set.Ico (0 : ℝ) 1` in `ℝ`. -/
theorem integral_icoZeroOne_eq_setIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) :
    (∫ x : Set.Ico (0 : ℝ) 1, g (x : ℝ) ∂volume) = ∫ u in Set.Ico (0 : ℝ) 1, g u := by
  rw [volume_icoZeroOne_def, integral_subtype_comap measurableSet_Ico]

/-- Bochner integration against `volume` on `Set.Ico (0 : ℝ) 1` agrees with the interval integral
over `0..1`. -/
theorem integral_icoZeroOne_eq_intervalIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : ℝ → E) :
    (∫ x : Set.Ico (0 : ℝ) 1, g (x : ℝ) ∂volume) = ∫ u in (0 : ℝ)..1, g u := by
  rw [integral_icoZeroOne_eq_setIntegral, intervalIntegral.integral_of_le zero_le_one,
    integral_Ico_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]

/-- The squared state coordinate $x \mapsto |x|^2$ is integrable under Lebesgue measure on
$[0, 1)$. -/
theorem integrable_sq_abs_volume_icoZeroOne :
    Integrable (fun x : Set.Ico (0 : ℝ) 1 ↦ |(x : ℝ)| ^ 2) volume :=
  Integrable.of_bound (by fun_prop) 1 (.of_forall fun x ↦ by
    rw [Real.norm_eq_abs, sq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [x.2.1, x.2.2])

/-- Exact second moment of Lebesgue measure on $[0, 1)$: $\int_0^1 |x|^2\,\mathrm{d}x = 1/3$. -/
theorem integral_sq_abs_volume_icoZeroOne :
    (∫ x : Set.Ico (0 : ℝ) 1, |(x : ℝ)| ^ 2 ∂volume) = 1 / 3 := by
  have hcongr : (∫ x : Set.Ico (0 : ℝ) 1, |(x : ℝ)| ^ 2 ∂volume) =
      ∫ x : Set.Ico (0 : ℝ) 1, (x : ℝ) ^ 2 ∂volume := by simp_rw [sq_abs]
  rw [hcongr, integral_icoZeroOne_eq_intervalIntegral (fun u : ℝ ↦ u ^ 2), integral_pow]
  norm_num

end SubtypeLebesgueIco

/-! ### 2. Wrapped Gaussian density, Fourier series, and uniform bounds -/

section WrappedGaussian

private theorem sq_nnreal_ne_zero {η : ℝ} (hη : 0 < η) :
    (⟨η ^ 2, sq_nonneg η⟩ : ℝ≥0) ≠ 0 :=
  fun h ↦ (sq_pos_of_pos hη).ne' (congrArg NNReal.toReal h)

/-- Periodized Gaussian density on $\mathbb{R}$ with scale parameter $\eta$:
$\upsilon_\eta(u) = \frac{1}{\sqrt{2\pi}\,\eta}\sum_{j \in \mathbb{Z}}
\exp\bigl(-\frac{(u + j)^2}{2\eta^2}\bigr)$. -/
noncomputable def wrappedGaussianDensity (η : ℝ) (u : ℝ) : ℝ :=
  (1 / (Real.sqrt (2 * Real.pi) * η)) *
    ∑' j : ℤ, Real.exp (-(u + (j : ℝ)) ^ 2 / (2 * η ^ 2))

/-- Definitional unfolding of `wrappedGaussianDensity`. -/
theorem wrappedGaussianDensity_def (η u : ℝ) :
    wrappedGaussianDensity η u =
      (1 / (Real.sqrt (2 * Real.pi) * η)) *
        ∑' j : ℤ, Real.exp (-(u + (j : ℝ)) ^ 2 / (2 * η ^ 2)) :=
  rfl

/-- Representation of `wrappedGaussianDensity` through `Real.gaussianLatticeSum`. -/
theorem wrappedGaussianDensity_eq_gaussianLatticeSum (η u : ℝ) :
    wrappedGaussianDensity η u =
      (1 / (Real.sqrt (2 * Real.pi) * η)) * Real.gaussianLatticeSum u η := by
  rw [wrappedGaussianDensity_def, ← Real.gaussianLatticeSum_neg_left, Real.gaussianLatticeSum_def]
  congr 2; ext j; congr 2; ring

/-- For $\eta > 0$, the lattice series defining `wrappedGaussianDensity η u` is summable. -/
theorem summable_wrappedGaussianDensity_term {η : ℝ} (hη : 0 < η) (u : ℝ) :
    Summable fun j : ℤ ↦ Real.exp (-(u + (j : ℝ)) ^ 2 / (2 * η ^ 2)) := by
  refine (Real.hasSum_gaussianLatticeSum (-u) hη.ne').summable.congr fun j ↦ ?_
  congr 2; ring

/-- For $\eta > 0$, `wrappedGaussianDensity η u` equals the periodized real Gaussian density
$\sum_{j \in \mathbb{Z}} \mathrm{gaussianPDFReal}\,0\,\eta^2\,(u + j)$. -/
theorem hasSum_gaussianPDFReal_wrappedGaussianDensity {η : ℝ} (hη : 0 < η) (u : ℝ) :
    HasSum (fun j : ℤ ↦ ProbabilityTheory.gaussianPDFReal 0 ⟨η ^ 2, sq_nonneg η⟩ (u + (j : ℝ)))
      (wrappedGaussianDensity η u) := by
  have h : HasSum (fun j : ℤ ↦
      ProbabilityTheory.gaussianPDFReal 0 ⟨η ^ 2, sq_nonneg η⟩ (u + (j : ℝ))) _ :=
    (TauCeti.Probability.hasSum_gaussianPDFReal_add_zsmul 0 ⟨η ^ 2, sq_nonneg η⟩
      one_ne_zero u).congr_fun fun j ↦ by simp
  refine h.trans_eq (congrArg nhds ?_)
  rw [wrappedGaussianDensity_eq_gaussianLatticeSum]
  simp only [div_one, zero_sub, Real.gaussianLatticeSum_neg_left]
  change (Real.sqrt (2 * Real.pi * η ^ 2))⁻¹ * Real.gaussianLatticeSum u (Real.sqrt (η ^ 2)) = _
  rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi), Real.sqrt_sq hη.le, one_div]

/-- Strict positivity of `wrappedGaussianDensity η` for $\eta > 0$. -/
theorem wrappedGaussianDensity_pos {η : ℝ} (hη : 0 < η) (u : ℝ) :
    0 < wrappedGaussianDensity η u := by
  rw [wrappedGaussianDensity_eq_gaussianLatticeSum]
  exact mul_pos (by positivity) (Real.gaussianLatticeSum_pos u hη.ne')

/-- Nonnegativity of `wrappedGaussianDensity η` for $\eta > 0$. -/
theorem wrappedGaussianDensity_nonneg {η : ℝ} (hη : 0 < η) (u : ℝ) :
    0 ≤ wrappedGaussianDensity η u :=
  (wrappedGaussianDensity_pos hη u).le

@[simp, grind =]
theorem wrappedGaussianDensity_add_intCast (η u : ℝ) (k : ℤ) :
    wrappedGaussianDensity η (u + (k : ℝ)) = wrappedGaussianDensity η u := by
  rw [wrappedGaussianDensity_eq_gaussianLatticeSum, wrappedGaussianDensity_eq_gaussianLatticeSum,
    Real.gaussianLatticeSum_add_intCast]

/-- The wrapped Gaussian density is $1$-periodic on $\mathbb{R}$. -/
theorem wrappedGaussianDensity_periodic (η : ℝ) :
    Function.Periodic (wrappedGaussianDensity η) 1 := fun u ↦ by
  simpa using wrappedGaussianDensity_add_intCast η u 1

@[simp, grind =]
theorem wrappedGaussianDensity_neg (η u : ℝ) :
    wrappedGaussianDensity η (-u) = wrappedGaussianDensity η u := by
  rw [wrappedGaussianDensity_eq_gaussianLatticeSum, wrappedGaussianDensity_eq_gaussianLatticeSum,
    Real.gaussianLatticeSum_neg_left]

/-- The wrapped Gaussian density is continuous on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_wrappedGaussianDensity (η : ℝ) : Continuous (wrappedGaussianDensity η) := by
  rw [funext (wrappedGaussianDensity_eq_gaussianLatticeSum η)]
  exact continuous_const.mul (Real.contDiff_gaussianLatticeSum η (n := 1)).continuous

/-- General periodization identity for pushing a real density law forward along
$z \mapsto (c + z) \bmod 1 \in [0, 1)$. -/
private theorem map_fract_add_withDensity_eq {f : ℝ → ℝ≥0∞} (hf : Measurable f) (c : ℝ) :
    (volume.withDensity f).map
        (fun z : ℝ ↦ (⟨Int.fract (c + z),
          Set.mem_Ico.mpr ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩⟩ : Set.Ico (0 : ℝ) 1)) =
      (volume : Measure (Set.Ico (0 : ℝ) 1)).withDensity
        (fun y ↦ ∑' j : ℤ, f ((y : ℝ) - c + (j : ℝ))) := by
  let φ : ℝ → Set.Ico (0 : ℝ) 1 := fun z ↦
    ⟨Int.fract (c + z), Set.mem_Ico.mpr ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩⟩
  have hφ : Measurable φ :=
    (measurable_fract.comp (measurable_const.add measurable_id)).subtype_mk
  ext A hA
  let S : Set ℝ := Subtype.val '' A
  have hS_meas : MeasurableSet S := measurableEmbedding_coe_icoZeroOne.measurableSet_image.mpr hA
  have hmem_φ (z : ℝ) : φ z ∈ A ↔ Int.fract (c + z) ∈ S :=
    ⟨fun hz ↦ ⟨φ z, hz, rfl⟩, fun ⟨y, hyA, hy⟩ ↦ by
      have hyeq : φ z = y := Subtype.ext hy.symm
      exact hyeq ▸ hyA⟩
  have h_rhs :
      (volume : Measure (Set.Ico (0 : ℝ) 1)).withDensity
          (fun y ↦ ∑' j : ℤ, f ((y : ℝ) - c + (j : ℝ))) A =
        ∫⁻ u in Set.Ico (0 : ℝ) 1,
          S.indicator (fun u ↦ ∑' j : ℤ, f (u - c + (j : ℝ))) u := by
    rw [withDensity_apply _ hA, ← lintegral_indicator hA, volume_icoZeroOne_def,
      ← lintegral_subtype_comap measurableSet_Ico
        (S.indicator fun u ↦ ∑' j : ℤ, f (u - c + (j : ℝ)))]
    refine lintegral_congr fun y ↦ ?_
    have hy : y ∈ A ↔ (y : ℝ) ∈ S :=
      ⟨fun hyA ↦ ⟨y, hyA, rfl⟩, fun ⟨w, hwA, hw⟩ ↦ by
        have hweq : y = w := Subtype.ext hw.symm
        exact hweq ▸ hwA⟩
    by_cases h : y ∈ A
    · rw [indicator_of_mem h, indicator_of_mem (hy.mp h)]
    · rw [indicator_of_notMem h, indicator_of_notMem (mt hy.mpr h)]
  rw [Measure.map_apply hφ hA, withDensity_apply _ (hφ hA), ← lintegral_indicator (hφ hA), h_rhs]
  have hshift :
      (∫⁻ z : ℝ, (φ ⁻¹' A).indicator f z) =
        ∫⁻ w : ℝ, (Int.fract ⁻¹' S).indicator (fun w ↦ f (w - c)) w := by
    rw [← lintegral_add_right_eq_self (fun z : ℝ ↦ (φ ⁻¹' A).indicator f z) (-c)]
    refine lintegral_congr fun w ↦ ?_
    have hw : φ (w + -c) ∈ A ↔ Int.fract w ∈ S := by
      rw [hmem_φ, show c + (w + -c) = w by ring]
    have hwc : w + -c = w - c := sub_eq_add_neg w c |>.symm
    by_cases h : Int.fract w ∈ S
    · rw [indicator_of_mem (mem_preimage.mpr (hw.mpr h)),
        indicator_of_mem (mem_preimage.mpr h), hwc]
    · rw [indicator_of_notMem (mt (fun hp ↦ hw.mp (mem_preimage.mp hp)) h),
        indicator_of_notMem (mt mem_preimage.mp h)]
  rw [hshift]
  have hunion : (⋃ j : ℤ, Set.Ico (j : ℝ) ((j : ℝ) + 1)) = Set.univ := by
    ext w
    exact ⟨fun _ ↦ trivial, fun _ ↦ mem_iUnion.mpr ⟨⌊w⌋, Int.floor_le w, Int.lt_floor_add_one w⟩⟩
  have hdisj : Pairwise fun j₁ j₂ : ℤ ↦
      Disjoint (Set.Ico (j₁ : ℝ) ((j₁ : ℝ) + 1)) (Set.Ico (j₂ : ℝ) ((j₂ : ℝ) + 1)) := by
    intro j₁ j₂ hj
    refine Set.disjoint_left.mpr fun w hw₁ hw₂ ↦ hj ?_
    exact (Int.floor_eq_iff.mpr hw₁).symm.trans (Int.floor_eq_iff.mpr hw₂)
  calc (∫⁻ w : ℝ, (Int.fract ⁻¹' S).indicator (fun w ↦ f (w - c)) w)
      = ∫⁻ w in ⋃ j : ℤ, Set.Ico (j : ℝ) ((j : ℝ) + 1),
          (Int.fract ⁻¹' S).indicator (fun w ↦ f (w - c)) w := by
        rw [hunion, Measure.restrict_univ]
    _ = ∑' j : ℤ, ∫⁻ w in Set.Ico (j : ℝ) ((j : ℝ) + 1),
          (Int.fract ⁻¹' S).indicator (fun w ↦ f (w - c)) w :=
        lintegral_iUnion (fun _ ↦ measurableSet_Ico) hdisj _
    _ = ∑' j : ℤ, ∫⁻ u in Set.Ico (0 : ℝ) 1,
          S.indicator (fun u ↦ f (u - c + (j : ℝ))) u := by
        refine tsum_congr fun j ↦ ?_
        have himg : ∀ u : ℝ, u + (j : ℝ) ∈ Set.Ico (j : ℝ) ((j : ℝ) + 1) ↔
            u ∈ Set.Ico (0 : ℝ) 1 := fun u ↦ by
          simp only [mem_Ico]
          constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
        rw [← lintegral_indicator measurableSet_Ico, ← lintegral_indicator measurableSet_Ico,
          ← lintegral_add_right_eq_self
            (fun w : ℝ ↦ (Set.Ico (j : ℝ) ((j : ℝ) + 1)).indicator
              ((Int.fract ⁻¹' S).indicator fun w ↦ f (w - c)) w) (j : ℝ)]
        refine lintegral_congr fun u ↦ ?_
        by_cases hu : u ∈ Set.Ico (0 : ℝ) 1
        · have hu' : u + (j : ℝ) ∈ Set.Ico (j : ℝ) ((j : ℝ) + 1) := (himg u).mpr hu
          have hfr : Int.fract (u + (j : ℝ)) = u := by
            rw [Int.fract_add_intCast, Int.fract_eq_self.mpr hu]
          have harg : u + (j : ℝ) - c = u - c + (j : ℝ) := by ring
          simp only [indicator_of_mem hu, indicator_of_mem hu']
          by_cases hSu : u ∈ S
          · rw [indicator_of_mem (mem_preimage.mpr (by simpa [hfr] using hSu)),
              indicator_of_mem hSu, harg]
          · rw [indicator_of_notMem (mt mem_preimage.mp (by simpa [hfr] using hSu)),
              indicator_of_notMem hSu]
        · have hu' : u + (j : ℝ) ∉ Set.Ico (j : ℝ) ((j : ℝ) + 1) := mt (himg u).mp hu
          simp [indicator_of_notMem hu, indicator_of_notMem hu']
    _ = ∫⁻ u in Set.Ico (0 : ℝ) 1,
          S.indicator (fun u ↦ ∑' j : ℤ, f (u - c + (j : ℝ))) u := by
        refine (lintegral_tsum (f := fun (j : ℤ) (u : ℝ) ↦
          S.indicator (fun u ↦ f (u - c + (j : ℝ))) u) fun j ↦
          ((hf.comp ((measurable_id.sub measurable_const).add measurable_const)).indicator
            hS_meas).aemeasurable).symm.trans ?_
        refine lintegral_congr fun u ↦ ?_
        by_cases hSu : u ∈ S <;> simp [hSu]

/-- For $\eta > 0$, pushing $\mathcal{N}(0, \eta^2)$ forward along $z \mapsto z \bmod 1 \in [0, 1)$
yields the measure with density `wrappedGaussianDensity η` with respect to Lebesgue measure on
$[0, 1)$. -/
theorem map_fract_gaussianReal_eq_withDensity {η : ℝ} (hη : 0 < η) :
    (ProbabilityTheory.gaussianReal 0 ⟨η ^ 2, sq_nonneg η⟩).map
        (fun z : ℝ ↦ (⟨Int.fract z, Int.fract_nonneg z, Int.fract_lt_one z⟩ :
          Set.Ico (0 : ℝ) 1)) =
      (volume : Measure (Set.Ico (0 : ℝ) 1)).withDensity
        (fun y ↦ ENNReal.ofReal (wrappedGaussianDensity η (y : ℝ))) := by
  let v : ℝ≥0 := ⟨η ^ 2, sq_nonneg η⟩
  let φ : ℝ → Set.Ico (0 : ℝ) 1 := fun z ↦
    ⟨Int.fract (0 + z), Set.mem_Ico.mpr ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩⟩
  have hφ_eq :
      (fun z : ℝ ↦ (⟨Int.fract z, Int.fract_nonneg z, Int.fract_lt_one z⟩ : Set.Ico (0 : ℝ) 1)) =
        φ := by
    ext z; simp [φ]
  have h1 : (ProbabilityTheory.gaussianReal 0 ⟨η ^ 2, sq_nonneg η⟩).map
      (fun z : ℝ ↦ (⟨Int.fract z, Int.fract_nonneg z, Int.fract_lt_one z⟩ :
        Set.Ico (0 : ℝ) 1)) =
      (volume.withDensity (ProbabilityTheory.gaussianPDF 0 v)).map φ := by
    rw [hφ_eq]
    exact congrArg (Measure.map φ)
      (ProbabilityTheory.gaussianReal_of_var_ne_zero 0 (sq_nnreal_ne_zero hη))
  refine (h1.trans (map_fract_add_withDensity_eq
    (ProbabilityTheory.measurable_gaussianPDF 0 v) 0)).trans ?_
  congr 1; ext y
  have hsum := hasSum_gaussianPDFReal_wrappedGaussianDensity hη (y : ℝ)
  rw [← hsum.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ ProbabilityTheory.gaussianPDFReal_nonneg _ _ _)
      hsum.summable]
  exact tsum_congr fun _ ↦ by rw [sub_zero, ProbabilityTheory.gaussianPDF_def]

/-- For $\eta > 0$, `wrappedGaussianDensity η` integrates to $1$ on $[0, 1)$. -/
theorem integral_wrappedGaussianDensity_Ico {η : ℝ} (hη : 0 < η) :
    (∫ u in Set.Ico (0 : ℝ) 1, wrappedGaussianDensity η u) = 1 := by
  let φ : ℝ → Set.Ico (0 : ℝ) 1 := fun z ↦ ⟨Int.fract z, Int.fract_nonneg z, Int.fract_lt_one z⟩
  have hφ_meas : Measurable φ := measurable_fract.subtype_mk
  have hprob_g : IsProbabilityMeasure (ProbabilityTheory.gaussianReal 0 ⟨η ^ 2, sq_nonneg η⟩) :=
    ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 ⟨η ^ 2, sq_nonneg η⟩
  have huniv : ((ProbabilityTheory.gaussianReal 0 ⟨η ^ 2, sq_nonneg η⟩).map φ) Set.univ = 1 := by
    rw [Measure.map_apply hφ_meas MeasurableSet.univ, preimage_univ, measure_univ]
  rw [map_fract_gaussianReal_eq_withDensity hη, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, volume_icoZeroOne_def,
    lintegral_subtype_comap measurableSet_Ico
      (fun u ↦ ENNReal.ofReal (wrappedGaussianDensity η u))] at huniv
  have hint : IntegrableOn (wrappedGaussianDensity η) (Set.Ico (0 : ℝ) 1) volume :=
    ((continuous_wrappedGaussianDensity η).continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Set.Ico_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun u ↦ wrappedGaussianDensity_nonneg hη u), ← ENNReal.ofReal_one] at huniv
  exact (ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg fun u ↦ wrappedGaussianDensity_nonneg hη u) zero_le_one).mp huniv

/-- For $\eta > 0$, `wrappedGaussianDensity η` integrates to $1$ against `volume` on
`Set.Ico (0 : ℝ) 1`. -/
theorem integral_wrappedGaussianDensity_volume {η : ℝ} (hη : 0 < η) :
    (∫ x : Set.Ico (0 : ℝ) 1, wrappedGaussianDensity η (x : ℝ) ∂volume) = 1 := by
  rw [integral_icoZeroOne_eq_setIntegral (wrappedGaussianDensity η),
    integral_wrappedGaussianDensity_Ico hη]

private theorem cexp_two_pi_I_mul_fract (m : ℤ) (z : ℝ) :
    Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * ((Int.fract z : ℝ) : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (z : ℂ)) := by
  have hfr : ((Int.fract z : ℝ) : ℂ) = (z : ℂ) - (⌊z⌋ : ℂ) := by
    rw [eq_sub_of_add_eq (Int.fract_add_floor z), Complex.ofReal_sub, Complex.ofReal_intCast]
  have hexp :
      2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * ((z : ℂ) - (⌊z⌋ : ℂ)) =
        2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (z : ℂ) +
          ((-(m * ⌊z⌋) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by push_cast; ring
  rw [hfr, hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Exact Fourier coefficients of `wrappedGaussianDensity η` on $[0, 1)$ for $\eta > 0$:
$\int_0^1 e^{-2\pi i m u}\,\upsilon_\eta(u)\,\mathrm{d}u = e^{-2\pi^2 \eta^2 m^2}$. -/
theorem integral_cexp_mul_wrappedGaussianDensity {η : ℝ} (hη : 0 < η) (m : ℤ) :
    (∫ u in Set.Ico (0 : ℝ) 1,
        Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (u : ℂ)) *
          (wrappedGaussianDensity η u : ℂ)) =
      Complex.exp (-2 * (Real.pi : ℂ) ^ 2 * (η : ℂ) ^ 2 * (m : ℂ) ^ 2) := by
  let v : ℝ≥0 := ⟨η ^ 2, sq_nonneg η⟩
  let μ : Measure ℝ := ProbabilityTheory.gaussianReal 0 v
  let φ : ℝ → Set.Ico (0 : ℝ) 1 := fun z ↦ ⟨Int.fract z, Int.fract_nonneg z, Int.fract_lt_one z⟩
  let g : Set.Ico (0 : ℝ) 1 → ℂ := fun y ↦
    Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * ((y : ℝ) : ℂ))
  have hφ : Measurable φ := measurable_fract.subtype_mk
  have hg_cont : Continuous g := by fun_prop
  have hd_meas : Measurable (fun y : Set.Ico (0 : ℝ) 1 ↦
      ENNReal.ofReal (wrappedGaussianDensity η (y : ℝ))) := by fun_prop
  have h1 : (∫ y, g y ∂(μ.map φ)) =
      ∫ u in Set.Ico (0 : ℝ) 1,
        Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (u : ℂ)) *
          (wrappedGaussianDensity η u : ℂ) := by
    rw [map_fract_gaussianReal_eq_withDensity hη,
      integral_withDensity_eq_integral_toReal_smul hd_meas
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    have hsmul : (fun y : Set.Ico (0 : ℝ) 1 ↦
        (ENNReal.ofReal (wrappedGaussianDensity η (y : ℝ))).toReal • g y) =
        fun (y : Set.Ico (0 : ℝ) 1) ↦
          Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * ((y : ℝ) : ℂ)) *
            (wrappedGaussianDensity η (y : ℝ) : ℂ) := by
      ext y
      rw [ENNReal.toReal_ofReal (wrappedGaussianDensity_nonneg hη (y : ℝ)), Complex.real_smul,
        mul_comm]
    rw [hsmul, integral_icoZeroOne_eq_setIntegral (fun u : ℝ ↦
      Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (u : ℂ)) *
        (wrappedGaussianDensity η u : ℂ))]
  have h2 : (∫ y, g y ∂(μ.map φ)) =
      Complex.exp (-2 * (Real.pi : ℂ) ^ 2 * (η : ℂ) ^ 2 * (m : ℂ) ^ 2) := by
    rw [integral_map hφ.aemeasurable hg_cont.aestronglyMeasurable]
    have hgf : (fun z : ℝ ↦ g (φ z)) =
        fun z : ℝ ↦ Complex.exp (((-2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * (z : ℂ) * Complex.I) := by
      ext z
      have hneg :
          -2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * ((Int.fract z : ℝ) : ℂ) =
            2 * (Real.pi : ℂ) * Complex.I * ((-m : ℤ) : ℂ) * ((Int.fract z : ℝ) : ℂ) := by
        push_cast; ring
      change Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * ((Int.fract z : ℝ) : ℂ)) = _
      rw [hneg, cexp_two_pi_I_mul_fract (-m) z]
      congr 1; push_cast; ring
    rw [hgf, ← MeasureTheory.charFun_apply_real,
      ProbabilityTheory.charFun_gaussianReal (μ := 0) (v := v)]
    congr 1
    have hv_coe : ((v : ℝ) : ℂ) = (η : ℂ) ^ 2 := by
      change ((η ^ 2 : ℝ) : ℂ) = _; push_cast; rfl
    rw [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, hv_coe]
    push_cast; ring
  exact h1.symm.trans h2

/-- Summability of the cosine Fourier series of `wrappedGaussianDensity η` for $\eta > 0$. -/
theorem summable_wrappedGaussianDensity_fourierTerm {η : ℝ} (hη : 0 < η) (u : ℝ) :
    Summable fun m : ℕ ↦
      if m = 0 then (0 : ℝ)
      else Real.exp (-2 * Real.pi ^ 2 * η ^ 2 * (m : ℝ) ^ 2) *
        Real.cos (2 * Real.pi * (m : ℝ) * u) := by
  have hc : 0 < 2 * Real.pi ^ 2 * η ^ 2 := by positivity
  have hdom : Summable fun m : ℕ ↦ Real.exp (-(2 * Real.pi ^ 2 * η ^ 2) * (m : ℝ)) := by
    refine (summable_geometric_of_lt_one (Real.exp_nonneg _)
      (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hc))).congr fun m ↦ ?_
    rw [← Real.exp_nat_mul]; ring_nf
  refine hdom.of_norm_bounded fun m ↦ ?_
  by_cases hm : m = 0
  · simp [hm]
  · simp only [hm, ↓reduceIte, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hmR : (1 : ℝ) ≤ m := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hm)
    have hmsq : (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
    calc Real.exp (-2 * Real.pi ^ 2 * η ^ 2 * (m : ℝ) ^ 2) *
          |Real.cos (2 * Real.pi * (m : ℝ) * u)|
        ≤ Real.exp (-2 * Real.pi ^ 2 * η ^ 2 * (m : ℝ) ^ 2) * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.exp_nonneg _)
      _ ≤ Real.exp (-(2 * Real.pi ^ 2 * η ^ 2) * (m : ℝ)) := by
          rw [mul_one]; exact Real.exp_le_exp.mpr (by nlinarith)

/-- Cosine Fourier series of `wrappedGaussianDensity η` for $\eta > 0$:
$\upsilon_\eta(u) = 1 + 2\sum_{m \ge 1} e^{-2\pi^2 \eta^2 m^2}\cos(2\pi m u)$. -/
theorem wrappedGaussianDensity_eq_fourierCosSeries {η : ℝ} (hη : 0 < η) (u : ℝ) :
    wrappedGaussianDensity η u =
      1 + 2 * ∑' m : ℕ,
        (if m = 0 then 0
        else Real.exp (-2 * Real.pi ^ 2 * η ^ 2 * ((m : ℝ) ^ 2)) *
          Real.cos (2 * Real.pi * (m : ℝ) * u)) := by
  let aR : ℝ := 2 * Real.pi * η ^ 2
  have haR : 0 < aR := by positivity
  have haC : 0 < ((aR : ℂ)).re := by simpa using haR
  have hpoisson := Complex.tsum_exp_neg_quadratic haC (Complex.I * (u : ℂ))
  have hsqrt : ((aR : ℂ) ^ (1 / 2 : ℂ)) = ((Real.sqrt (2 * Real.pi) * η : ℝ) : ℂ) := by
    have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hhalf, ← Complex.ofReal_cpow haR.le, ← Real.sqrt_eq_rpow,
      show aR = (2 * Real.pi) * η ^ 2 from rfl, Real.sqrt_mul (by positivity), Real.sqrt_sq hη.le]
  have hrhs :
      1 / (aR : ℂ) ^ (1 / 2 : ℂ) *
          (∑' n : ℤ, Complex.exp (-Real.pi / (aR : ℂ) * ((n : ℂ) + Complex.I *
            (Complex.I * (u : ℂ))) ^ 2)) =
        (wrappedGaussianDensity η u : ℂ) := by
    rw [hsqrt, wrappedGaussianDensity_def]
    rw [show (∑' j : ℤ, Real.exp (-(u + (j : ℝ)) ^ 2 / (2 * η ^ 2))) =
        ∑' n : ℤ, Real.exp (-((n : ℝ) - u) ^ 2 / (2 * η ^ 2)) by
      rw [← (Equiv.neg ℤ).tsum_eq]
      exact tsum_congr fun n ↦ by simp only [Equiv.neg_apply, Int.cast_neg]; congr 2; ring]
    push_cast
    congr 1
    refine tsum_congr fun n ↦ ?_
    congr 1
    have hII : Complex.I * (Complex.I * (u : ℂ)) = -(u : ℂ) := by
      rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]
    rw [hII]
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have heta_ne : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη.ne'
    simp only [aR]
    push_cast; field_simp; ring
  let g : ℤ → ℂ := fun n ↦
    Complex.exp (-Real.pi * (aR : ℂ) * (n : ℂ) ^ 2 +
      2 * Real.pi * (Complex.I * (u : ℂ)) * (n : ℂ))
  have hg_sum : Summable g := by
    refine (summable_pow_mul_jacobiTheta₂_term_bound 0 haR 0).of_norm_bounded fun n ↦ ?_
    have hnorm : ‖g n‖ = Real.exp (-Real.pi * (aR * (n : ℝ) ^ 2 - 2 * 0 * |(n : ℝ)|)) := by
      simp only [g, Complex.norm_exp]
      congr 1
      have hexp :
          -Real.pi * (aR : ℂ) * (n : ℂ) ^ 2 + 2 * Real.pi * (Complex.I * (u : ℂ)) * (n : ℂ) =
            ((-Real.pi * aR * (n : ℝ) ^ 2 : ℝ) : ℂ) +
              ((2 * Real.pi * u * (n : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [hexp, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im]; ring
    simp [hnorm]
  have hpair := tsum_nat_add_neg hg_sum
  have hpair_term (m : ℕ) :
      (g m + g (-m)).re =
        (if m = 0 then (2 : ℝ) else 0) +
          2 * (if m = 0 then 0
            else Real.exp (-2 * Real.pi ^ 2 * η ^ 2 * (m : ℝ) ^ 2) *
              Real.cos (2 * Real.pi * (m : ℝ) * u)) := by
    by_cases hm : m = 0
    · simp [hm, g]; norm_num
    · simp only [hm, ↓reduceIte, zero_add]
      have hpos : g m = ((Real.exp (-2 * Real.pi ^ 2 * η ^ 2 * (m : ℝ) ^ 2) : ℝ) : ℂ) *
          Complex.exp (((2 * Real.pi * (m : ℝ) * u : ℝ) : ℂ) * Complex.I) := by
        simp only [g, aR, Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
      have hneg : g (-m) = ((Real.exp (-2 * Real.pi ^ 2 * η ^ 2 * (m : ℝ) ^ 2) : ℝ) : ℂ) *
          Complex.exp ((-((2 * Real.pi * (m : ℝ) * u : ℝ) : ℂ)) * Complex.I) := by
        simp only [g, aR, Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
      rw [hpos, hneg, ← mul_add, Complex.re_ofReal_mul, Complex.add_re, Complex.exp_mul_I,
        Complex.exp_mul_I]
      simp only [← Complex.ofReal_neg, Complex.add_re, Complex.cos_ofReal_re, Complex.mul_I_re,
        Complex.sin_ofReal_im, Real.cos_neg]
      ring
  have hg_pair_sum : Summable (fun m : ℕ ↦ g m + g (-m)) :=
    (hg_sum.comp_injective Nat.cast_injective).add
      (hg_sum.comp_injective (neg_injective.comp Nat.cast_injective))
  have hre_tsum : (∑' m : ℕ, (g m + g (-m))).re = ∑' m : ℕ, (g m + g (-m)).re := by
    simpa using Complex.reCLM.map_tsum hg_pair_sum
  have hlhs_re : (∑' n : ℤ, g n).re =
      1 + 2 * ∑' m : ℕ,
        (if m = 0 then 0
        else Real.exp (-2 * Real.pi ^ 2 * η ^ 2 * ((m : ℝ) ^ 2)) *
          Real.cos (2 * Real.pi * (m : ℝ) * u)) := by
    have hsub : ∑' n : ℤ, g n = (∑' m : ℕ, (g m + g (-m))) - g 0 := eq_sub_of_add_eq hpair.symm
    have hg0 : g 0 = 1 := by simp [g]
    rw [hsub, hg0, Complex.sub_re, Complex.one_re, hre_tsum]
    simp_rw [hpair_term]
    have hs1 : Summable fun m : ℕ ↦ if m = 0 then (2 : ℝ) else 0 :=
      summable_of_ne_finset_zero (s := {0}) fun m hm ↦ by simp [Finset.notMem_singleton.mp hm]
    have hs2 := (summable_wrappedGaussianDensity_fourierTerm hη u).mul_left 2
    rw [hs1.tsum_add hs2, tsum_ite_eq, tsum_mul_left]
    ring
  have hmain : ∑' n : ℤ, g n = (wrappedGaussianDensity η u : ℂ) := hpoisson.trans hrhs
  rw [← Complex.ofReal_re (wrappedGaussianDensity η u), ← hmain, hlhs_re]

/-- Calibrated Gaussian noise scale $\eta = \sqrt{\frac{\log 4}{2\pi^2}}$ for the noisy doubling
map. -/
noncomputable def doublingNoiseScale : ℝ := Real.sqrt (Real.log 4 / (2 * Real.pi ^ 2))

/-- Definitional unfolding of `doublingNoiseScale`. -/
theorem doublingNoiseScale_def :
    doublingNoiseScale = Real.sqrt (Real.log 4 / (2 * Real.pi ^ 2)) := rfl

/-- Strict positivity of `doublingNoiseScale`. -/
theorem doublingNoiseScale_pos : 0 < doublingNoiseScale :=
  Real.sqrt_pos.mpr (div_pos (Real.log_pos (by norm_num)) (by positivity))

@[simp, grind =]
theorem doublingNoiseScale_sq : doublingNoiseScale ^ 2 = Real.log 4 / (2 * Real.pi ^ 2) :=
  Real.sq_sqrt (div_nonneg (Real.log_nonneg (by norm_num)) (by positivity))

/-- At `doublingNoiseScale`, the Gaussian Fourier multiplier equals $4^{-m^2}$ for all
$m \in \mathbb{Z}$. -/
theorem exp_doublingNoiseScale_mul_sq (m : ℤ) :
    Real.exp (-2 * Real.pi ^ 2 * doublingNoiseScale ^ 2 * (m : ℝ) ^ 2) =
      (4 : ℝ) ^ (-(m ^ 2 : ℤ)) := by
  rw [doublingNoiseScale_sq]
  have hpi : (2 : ℝ) * Real.pi ^ 2 ≠ 0 := by positivity
  have hexp : -2 * Real.pi ^ 2 * (Real.log 4 / (2 * Real.pi ^ 2)) * (m : ℝ) ^ 2 =
      Real.log 4 * ((-(m ^ 2 : ℤ) : ℤ) : ℝ) := by push_cast; field_simp
  rw [hexp, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4), Real.rpow_intCast]

/-- Complex form of `exp_doublingNoiseScale_mul_sq`:
$\exp(-2\pi^2 \eta^2 m^2) = 4^{-m^2}$ in $\mathbb{C}$. -/
theorem cexp_doublingNoiseScale_mul_sq (m : ℤ) :
    Complex.exp (-2 * (Real.pi : ℂ) ^ 2 * (doublingNoiseScale : ℂ) ^ 2 * (m : ℂ) ^ 2) =
      (4 : ℂ) ^ (-(m ^ 2 : ℤ)) := by
  simpa only [Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat,
    Complex.ofReal_pow, Complex.ofReal_intCast, Complex.ofReal_zpow] using
    congrArg (Complex.ofReal : ℝ → ℂ) (exp_doublingNoiseScale_mul_sq m)

/-- Exact Fourier coefficients of `wrappedGaussianDensity doublingNoiseScale`:
$\int_0^1 e^{-2\pi i m u}\,\upsilon_\eta(u)\,\mathrm{d}u = 4^{-m^2}$. -/
theorem integral_cexp_mul_wrappedGaussianDensity_doublingNoiseScale (m : ℤ) :
    (∫ u in Set.Ico (0 : ℝ) 1,
        Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (u : ℂ)) *
          (wrappedGaussianDensity doublingNoiseScale u : ℂ)) = (4 : ℂ) ^ (-(m ^ 2 : ℤ)) := by
  rw [integral_cexp_mul_wrappedGaussianDensity doublingNoiseScale_pos,
    cexp_doublingNoiseScale_mul_sq]

/-- Cosine Fourier series of `wrappedGaussianDensity doublingNoiseScale`:
$\upsilon_\eta(u) = 1 + 2\sum_{m \ge 1} 4^{-m^2}\cos(2\pi m u)$. -/
theorem wrappedGaussianDensity_doublingNoiseScale_eq_tsum (u : ℝ) :
    wrappedGaussianDensity doublingNoiseScale u = 1 + 2 * ∑' m : ℕ,
      (if m = 0 then 0
      else (4 : ℝ) ^ (-(m ^ 2 : ℤ)) * Real.cos (2 * Real.pi * (m : ℝ) * u)) := by
  rw [wrappedGaussianDensity_eq_fourierCosSeries doublingNoiseScale_pos]
  refine congrArg (1 + ·) (congrArg (2 * ·) (tsum_congr fun m ↦ ?_))
  by_cases hm : m = 0
  · simp [hm]
  · simp only [hm, ↓reduceIte]
    simpa using congrArg (· * Real.cos (2 * Real.pi * (m : ℝ) * u))
      (exp_doublingNoiseScale_mul_sq (m : ℤ))

private theorem summable_quarter_pow_ite :
    Summable fun m : ℕ ↦ if m = 0 then (0 : ℝ) else (1 / 4 : ℝ) ^ m :=
  (summable_geometric_of_lt_one (by positivity) (by norm_num : (1 / 4 : ℝ) < 1)).of_nonneg_of_le
    (fun _ ↦ by split_ifs <;> positivity) fun _ ↦ by split_ifs <;> simp

private theorem tsum_quarter_pow_ite :
    (∑' m : ℕ, if m = 0 then (0 : ℝ) else (1 / 4 : ℝ) ^ m) = 1 / 3 := by
  have hg := hasSum_geometric_of_lt_one (by positivity) (by norm_num : (1 / 4 : ℝ) < 1)
  have hsplit := hg.summable.tsum_eq_zero_add
  rw [summable_quarter_pow_ite.tsum_eq_zero_add]; simp only [↓reduceIte, Nat.add_eq_zero_iff,
    one_ne_zero, and_false, zero_add]; linarith [hg.tsum_eq]

private theorem four_zpow_neg_sq_le_quarter_pow {m : ℕ} (hm : m ≠ 0) :
    (4 : ℝ) ^ (-(m ^ 2 : ℤ)) ≤ (1 / 4 : ℝ) ^ m := by
  have hm1 : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
  have hle : (-(m ^ 2 : ℤ)) ≤ -(m : ℤ) := neg_le_neg (by nlinarith)
  exact (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hle).trans_eq
    (by rw [zpow_neg, zpow_natCast, one_div, inv_pow])

/-- Uniform two-sided bounds on the calibrated wrapped Gaussian density:
$\frac{1}{3} \le \upsilon_\eta(u) \le \frac{5}{3}$ for every $u \in \mathbb{R}$. -/
theorem wrappedGaussianDensity_doublingNoiseScale_bounds (u : ℝ) :
    1 / 3 ≤ wrappedGaussianDensity doublingNoiseScale u ∧
      wrappedGaussianDensity doublingNoiseScale u ≤ 5 / 3 := by
  rw [wrappedGaussianDensity_doublingNoiseScale_eq_tsum]
  let t : ℕ → ℝ := fun m ↦
    if m = 0 then 0 else (4 : ℝ) ^ (-(m ^ 2 : ℤ)) * Real.cos (2 * Real.pi * (m : ℝ) * u)
  have ht_norm (m : ℕ) : ‖t m‖ ≤ if m = 0 then (0 : ℝ) else (1 / 4 : ℝ) ^ m := by
    by_cases hm : m = 0
    · simp [t, hm]
    · simp only [t, hm, ↓reduceIte, Real.norm_eq_abs, abs_mul]
      have hpos : 0 ≤ (4 : ℝ) ^ (-(m ^ 2 : ℤ)) := by positivity
      rw [abs_of_nonneg hpos]
      exact ((mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) hpos).trans_eq (mul_one _)).trans
        (four_zpow_neg_sq_le_quarter_pow hm)
  have ht_sum : Summable t := summable_quarter_pow_ite.of_norm_bounded ht_norm
  have habs : |∑' m : ℕ, t m| ≤ 1 / 3 := by
    rw [← Real.norm_eq_abs]
    exact (norm_tsum_le_tsum_norm ht_sum.norm).trans
      ((ht_sum.norm.tsum_le_tsum ht_norm summable_quarter_pow_ite).trans_eq tsum_quarter_pow_ite)
  have hbounds := abs_le.mp habs
  exact ⟨by linarith [hbounds.1], by linarith [hbounds.2]⟩

end WrappedGaussian

/-! ### 3. Noisy doubling Markov kernel, Lebesgue stationarity, and geometric TV ergodicity -/

section NoisyDoublingKernel

private theorem measurable_uncurry_noisyDoublingStep :
    Measurable (Function.uncurry fun (x : Set.Ico (0 : ℝ) 1) (z : ℝ) ↦
      (⟨Int.fract (2 * (x : ℝ) + z), Int.fract_nonneg _, Int.fract_lt_one _⟩ :
        Set.Ico (0 : ℝ) 1)) :=
  (measurable_fract.comp
    ((measurable_const.mul (measurable_subtype_coe.comp measurable_fst)).add
      measurable_snd)).subtype_mk

/-- Markov transition kernel of the noisy doubling map $X_{t+1} = 2 X_t + \eta Z_{t+1} \bmod 1$
on $[0, 1)$, sending $x \in [0, 1)$ to the pushforward of $\mathcal{N}(0, \eta^2)$ under
$z \mapsto (2x + z) \bmod 1 \in [0, 1)$. -/
noncomputable def noisyDoublingKernel (η : ℝ) :
    Kernel (Set.Ico (0 : ℝ) 1) (Set.Ico (0 : ℝ) 1) where
  toFun x :=
    (ProbabilityTheory.gaussianReal 0 ⟨η ^ 2, sq_nonneg η⟩).map
      (fun z : ℝ ↦
        (⟨Int.fract (2 * (x : ℝ) + z), Int.fract_nonneg _, Int.fract_lt_one _⟩ :
          Set.Ico (0 : ℝ) 1))
  measurable' := by
    have _ : IsProbabilityMeasure (ProbabilityTheory.gaussianReal 0 ⟨η ^ 2, sq_nonneg η⟩) :=
      ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 ⟨η ^ 2, sq_nonneg η⟩
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have hstep_meas (x : Set.Ico (0 : ℝ) 1) :
        Measurable fun z : ℝ ↦
          (⟨Int.fract (2 * (x : ℝ) + z), Int.fract_nonneg _, Int.fract_lt_one _⟩ :
            Set.Ico (0 : ℝ) 1) :=
      measurable_uncurry_noisyDoublingStep.of_uncurry_left
    have heq : (fun x : Set.Ico (0 : ℝ) 1 ↦
        ((ProbabilityTheory.gaussianReal 0 ⟨η ^ 2, sq_nonneg η⟩).map fun z : ℝ ↦
          (⟨Int.fract (2 * (x : ℝ) + z), Int.fract_nonneg _, Int.fract_lt_one _⟩ :
            Set.Ico (0 : ℝ) 1)) s) =
        fun (x : Set.Ico (0 : ℝ) 1) ↦ ∫⁻ z : ℝ, s.indicator 1
          (⟨Int.fract (2 * (x : ℝ) + z), Int.fract_nonneg _, Int.fract_lt_one _⟩ :
            Set.Ico (0 : ℝ) 1) ∂(ProbabilityTheory.gaussianReal 0 ⟨η ^ 2, sq_nonneg η⟩) := by
      ext x
      rw [Measure.map_apply (hstep_meas x) hs,
        ← lintegral_indicator_one (hs.preimage (hstep_meas x))]
      rfl
    rw [heq]
    exact ((measurable_one.indicator hs).comp
      measurable_uncurry_noisyDoublingStep).lintegral_prod_right'

/-- Definitional characterization of `noisyDoublingKernel η x` as a Gaussian pushforward. -/
theorem noisyDoublingKernel_def (η : ℝ) (x : Set.Ico (0 : ℝ) 1) :
    noisyDoublingKernel η x =
      (ProbabilityTheory.gaussianReal 0 ⟨η ^ 2, sq_nonneg η⟩).map
        (fun z : ℝ ↦
          (⟨Int.fract (2 * (x : ℝ) + z), Int.fract_nonneg _, Int.fract_lt_one _⟩ :
            Set.Ico (0 : ℝ) 1)) :=
  rfl

/-- `noisyDoublingKernel η` is a Markov kernel for every $\eta \in \mathbb{R}$. -/
instance instIsMarkovKernelNoisyDoublingKernel (η : ℝ) :
    IsMarkovKernel (noisyDoublingKernel η) where
  isProbabilityMeasure x :=
    ⟨by
      have _ : IsProbabilityMeasure (ProbabilityTheory.gaussianReal 0 ⟨η ^ 2, sq_nonneg η⟩) :=
        ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 ⟨η ^ 2, sq_nonneg η⟩
      rw [noisyDoublingKernel_def,
        Measure.map_apply measurable_uncurry_noisyDoublingStep.of_uncurry_left MeasurableSet.univ,
        preimage_univ, measure_univ]⟩

/-- For $\eta > 0$, `noisyDoublingKernel η x` has transition density
$y \mapsto \upsilon_\eta(y - 2x)$ with respect to Lebesgue measure on $[0, 1)$. -/
theorem noisyDoublingKernel_eq_withDensity {η : ℝ} (hη : 0 < η) (x : Set.Ico (0 : ℝ) 1) :
    noisyDoublingKernel η x =
      (volume : Measure (Set.Ico (0 : ℝ) 1)).withDensity
        (fun y ↦ ENNReal.ofReal (wrappedGaussianDensity η ((y : ℝ) - 2 * (x : ℝ)))) := by
  let v : ℝ≥0 := ⟨η ^ 2, sq_nonneg η⟩
  let φ : ℝ → Set.Ico (0 : ℝ) 1 := fun z ↦
    ⟨Int.fract (2 * (x : ℝ) + z), Set.mem_Ico.mpr ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩⟩
  have h1 : noisyDoublingKernel η x =
      (volume.withDensity (ProbabilityTheory.gaussianPDF 0 v)).map φ :=
    congrArg (Measure.map φ)
      (ProbabilityTheory.gaussianReal_of_var_ne_zero 0 (sq_nnreal_ne_zero hη))
  refine (h1.trans (map_fract_add_withDensity_eq
    (ProbabilityTheory.measurable_gaussianPDF 0 v) (2 * (x : ℝ)))).trans ?_
  congr 1; ext y
  have hsum := hasSum_gaussianPDFReal_wrappedGaussianDensity hη ((y : ℝ) - 2 * (x : ℝ))
  rw [← hsum.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ ProbabilityTheory.gaussianPDFReal_nonneg _ _ _)
      hsum.summable]
  exact tsum_congr fun _ ↦ by rw [ProbabilityTheory.gaussianPDF_def]

/-- For $\eta > 0$ and every $y \in \mathbb{R}$,
$\int_0^1 \upsilon_\eta(y - 2x)\,\mathrm{d}x = 1$. -/
theorem integral_wrappedGaussianDensity_sub_two_mul {η : ℝ} (hη : 0 < η) (y : ℝ) :
    (∫ x in Set.Ico (0 : ℝ) 1, wrappedGaussianDensity η (y - 2 * x)) = 1 := by
  have h1 : (∫ x in Set.Ico (0 : ℝ) 1, wrappedGaussianDensity η (y - 2 * x)) =
      ∫ x in (0 : ℝ)..1, wrappedGaussianDensity η (y - 2 * x) := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ico_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo]
  have hsub := intervalIntegral.integral_comp_sub_mul
    (f := wrappedGaussianDensity η) (a := (0 : ℝ)) (b := 1) (c := (2 : ℝ)) (d := y) two_ne_zero
  have h2 : (∫ x in (0 : ℝ)..1, wrappedGaussianDensity η (y - 2 * x)) =
      (1 / 2 : ℝ) * ∫ u in (y - 2)..y, wrappedGaussianDensity η u := by
    rw [hsub, mul_zero, sub_zero, mul_one, smul_eq_mul, one_div]
  have hint_all (t₁ t₂ : ℝ) : IntervalIntegrable (wrappedGaussianDensity η) volume t₁ t₂ :=
    (continuous_wrappedGaussianDensity η).intervalIntegrable t₁ t₂
  have hper := wrappedGaussianDensity_periodic η
  have htwo := hper.intervalIntegral_add_zsmul_eq 2 (y - 2) hint_all
  have hy : y - 2 + (2 : ℤ) • (1 : ℝ) = y := by norm_num
  rw [hy] at htwo
  rw [h1, h2, htwo, hper.intervalIntegral_add_eq (y - 2) 0, zero_add,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    ← integral_Ico_eq_integral_Ioo, integral_wrappedGaussianDensity_Ico hη]
  norm_num

/-- Lebesgue measure on $[0, 1)$ is stationary for `noisyDoublingKernel η` for all $\eta > 0$. -/
theorem invariant_noisyDoublingKernel_volume {η : ℝ} (hη : 0 < η) :
    (noisyDoublingKernel η).Invariant (volume : Measure (Set.Ico (0 : ℝ) 1)) := by
  ext A hA
  rw [Measure.bind_apply hA (noisyDoublingKernel η).aemeasurable]
  simp_rw [noisyDoublingKernel_eq_withDensity hη, withDensity_apply _ hA, ← lintegral_indicator hA]
  have hmeas : Measurable (Function.uncurry fun (x y : Set.Ico (0 : ℝ) 1) ↦
      A.indicator (fun y ↦ ENNReal.ofReal
        (wrappedGaussianDensity η ((y : ℝ) - 2 * (x : ℝ)))) y) := by
    have h1 : Measurable fun p : Set.Ico (0 : ℝ) 1 × Set.Ico (0 : ℝ) 1 ↦
        ENNReal.ofReal (wrappedGaussianDensity η ((p.2 : ℝ) - 2 * (p.1 : ℝ))) := by fun_prop
    have heq :
        (Function.uncurry fun (x y : Set.Ico (0 : ℝ) 1) ↦
          A.indicator (fun y ↦ ENNReal.ofReal
            (wrappedGaussianDensity η ((y : ℝ) - 2 * (x : ℝ)))) y) =
        (Prod.snd ⁻¹' A).indicator fun p : Set.Ico (0 : ℝ) 1 × Set.Ico (0 : ℝ) 1 ↦
          ENNReal.ofReal (wrappedGaussianDensity η ((p.2 : ℝ) - 2 * (p.1 : ℝ))) := by
      ext ⟨x, y⟩; by_cases hy : y ∈ A <;> simp [Function.uncurry, hy]
    rw [heq]
    exact h1.indicator (hA.preimage measurable_snd)
  rw [lintegral_lintegral_swap hmeas.aemeasurable]
  have hinner (y : Set.Ico (0 : ℝ) 1) :
      (∫⁻ x : Set.Ico (0 : ℝ) 1,
        A.indicator (fun y ↦ ENNReal.ofReal
          (wrappedGaussianDensity η ((y : ℝ) - 2 * (x : ℝ)))) y ∂volume) =
        (A.indicator 1 : Set.Ico (0 : ℝ) 1 → ℝ≥0∞) y := by
    by_cases hy : y ∈ A
    · simp only [indicator_of_mem hy, Pi.one_apply]
      rw [volume_icoZeroOne_def,
        lintegral_subtype_comap measurableSet_Ico
          (fun u : ℝ ↦ ENNReal.ofReal (wrappedGaussianDensity η ((y : ℝ) - 2 * u)))]
      have hcont_sub : Continuous (fun u : ℝ ↦ wrappedGaussianDensity η ((y : ℝ) - 2 * u)) := by
        fun_prop
      have hint : IntegrableOn (fun u : ℝ ↦ wrappedGaussianDensity η ((y : ℝ) - 2 * u))
          (Set.Ico (0 : ℝ) 1) volume :=
        (hcont_sub.continuousOn.integrableOn_compact isCompact_Icc).mono_set
          Set.Ico_subset_Icc_self
      rw [← ofReal_integral_eq_lintegral_ofReal hint
        (ae_of_all _ fun _ ↦ wrappedGaussianDensity_nonneg hη _),
        integral_wrappedGaussianDensity_sub_two_mul hη (y : ℝ), ENNReal.ofReal_one]
    · simp [indicator_of_notMem hy]
  simp_rw [hinner]
  exact lintegral_indicator_one hA

private theorem ennreal_ofReal_one_third : ENNReal.ofReal (1 / 3 : ℝ) = (1 / 3 : ℝ≥0∞) := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 3)]; simp

private theorem ennreal_ofReal_two_thirds : ENNReal.ofReal (2 / 3 : ℝ) = (2 / 3 : ℝ≥0∞) := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 3)]; simp

private theorem ennreal_one_third_toReal : (1 / 3 : ℝ≥0∞).toReal = 1 / 3 := by
  rw [← ennreal_ofReal_one_third, ENNReal.toReal_ofReal (by positivity)]

private theorem ennreal_two_thirds_toReal : (2 / 3 : ℝ≥0∞).toReal = 2 / 3 := by
  rw [← ennreal_ofReal_two_thirds, ENNReal.toReal_ofReal (by positivity)]

private theorem ennreal_two_thirds_ne_top : (2 / 3 : ℝ≥0∞) ≠ ⊤ := by
  rw [← ennreal_ofReal_two_thirds]; exact ENNReal.ofReal_ne_top

private theorem ennreal_one_third_ne_top : (1 / 3 : ℝ≥0∞) ≠ ⊤ := by
  rw [← ennreal_ofReal_one_third]; exact ENNReal.ofReal_ne_top

/-- Uniform Doeblin minorization of `noisyDoublingKernel doublingNoiseScale` by Lebesgue measure:
$P(x, \cdot) \ge \frac{1}{3}\,\pi$ for every $x \in [0, 1)$. -/
theorem smul_volume_le_noisyDoublingKernel (x : Set.Ico (0 : ℝ) 1) :
    (1 / 3 : ℝ≥0∞) • (volume : Measure (Set.Ico (0 : ℝ) 1)) ≤
      noisyDoublingKernel doublingNoiseScale x := by
  rw [Measure.le_iff]
  intro A hA
  rw [noisyDoublingKernel_eq_withDensity doublingNoiseScale_pos, withDensity_apply _ hA,
    smul_apply, smul_eq_mul, ← setLIntegral_const]
  refine setLIntegral_mono (by fun_prop) fun y _ ↦ ?_
  rw [← ennreal_ofReal_one_third]
  exact ENNReal.ofReal_le_ofReal
    (wrappedGaussianDensity_doublingNoiseScale_bounds ((y : ℝ) - 2 * (x : ℝ))).1

private theorem measurable_uncurry_doublingResidualDensity :
    Measurable (Function.uncurry fun (x y : Set.Ico (0 : ℝ) 1) ↦
      ENNReal.ofReal ((3 / 2 : ℝ) *
        (wrappedGaussianDensity doublingNoiseScale ((y : ℝ) - 2 * (x : ℝ)) - 1 / 3))) := by
  change Measurable fun p : Set.Ico (0 : ℝ) 1 × Set.Ico (0 : ℝ) 1 ↦
    ENNReal.ofReal ((3 / 2 : ℝ) *
      (wrappedGaussianDensity doublingNoiseScale ((p.2 : ℝ) - 2 * (p.1 : ℝ)) - 1 / 3))
  fun_prop

/-- Residual Markov kernel $R$ on $[0, 1)$ in the Doeblin splitting
$P(x, \cdot) = \frac{1}{3}\pi + \frac{2}{3}R(x, \cdot)$, defined with density
$\frac{3}{2}(\upsilon_\eta(y - 2x) - \frac{1}{3})$ with respect to Lebesgue measure. -/
noncomputable def doublingResidualKernel :
    Kernel (Set.Ico (0 : ℝ) 1) (Set.Ico (0 : ℝ) 1) :=
  Kernel.withDensity
    (Kernel.const (Set.Ico (0 : ℝ) 1) (volume : Measure (Set.Ico (0 : ℝ) 1))) fun x y ↦
      ENNReal.ofReal ((3 / 2 : ℝ) *
        (wrappedGaussianDensity doublingNoiseScale ((y : ℝ) - 2 * (x : ℝ)) - 1 / 3))

/-- Definitional unfolding of `doublingResidualKernel`. -/
theorem doublingResidualKernel_def :
    doublingResidualKernel =
      Kernel.withDensity
        (Kernel.const (Set.Ico (0 : ℝ) 1) (volume : Measure (Set.Ico (0 : ℝ) 1))) fun x y ↦
          ENNReal.ofReal ((3 / 2 : ℝ) *
            (wrappedGaussianDensity doublingNoiseScale ((y : ℝ) - 2 * (x : ℝ)) - 1 / 3)) :=
  rfl

/-- Pointwise evaluation of `doublingResidualKernel` as a `withDensity` measure on $[0, 1)$. -/
theorem doublingResidualKernel_apply (x : Set.Ico (0 : ℝ) 1) :
    doublingResidualKernel x =
      (volume : Measure (Set.Ico (0 : ℝ) 1)).withDensity (fun y ↦
        ENNReal.ofReal ((3 / 2 : ℝ) *
          (wrappedGaussianDensity doublingNoiseScale ((y : ℝ) - 2 * (x : ℝ)) - 1 / 3))) := by
  rw [doublingResidualKernel_def,
    Kernel.withDensity_apply _ measurable_uncurry_doublingResidualDensity, Kernel.const_apply]

/-- Exact Doeblin mixture decomposition:
$P(x, \cdot) = \frac{1}{3}\pi + \frac{2}{3}R(x, \cdot)$ for every $x \in [0, 1)$. -/
theorem noisyDoublingKernel_eq_add_doublingResidualKernel (x : Set.Ico (0 : ℝ) 1) :
    noisyDoublingKernel doublingNoiseScale x =
      (1 / 3 : ℝ≥0∞) • (volume : Measure (Set.Ico (0 : ℝ) 1)) +
        (2 / 3 : ℝ≥0∞) • doublingResidualKernel x := by
  ext A hA
  have hmeas_y : Measurable fun y : Set.Ico (0 : ℝ) 1 ↦
      ENNReal.ofReal ((3 / 2 : ℝ) *
        (wrappedGaussianDensity doublingNoiseScale ((y : ℝ) - 2 * (x : ℝ)) - 1 / 3)) :=
    measurable_uncurry_doublingResidualDensity.of_uncurry_left
  rw [noisyDoublingKernel_eq_withDensity doublingNoiseScale_pos, withDensity_apply _ hA,
    add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    doublingResidualKernel_apply, withDensity_apply _ hA, ← setLIntegral_const,
    ← lintegral_const_mul (2 / 3 : ℝ≥0∞) hmeas_y, ← lintegral_add_left measurable_const]
  refine setLIntegral_congr_fun hA fun y _ ↦ ?_
  have hlow := (wrappedGaussianDensity_doublingNoiseScale_bounds ((y : ℝ) - 2 * (x : ℝ))).1
  rw [← ennreal_ofReal_one_third, ← ennreal_ofReal_two_thirds,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by linarith)]
  congr 1; ring

/-- `doublingResidualKernel` is a Markov kernel on $[0, 1)$. -/
instance instIsMarkovKernelDoublingResidualKernel : IsMarkovKernel doublingResidualKernel where
  isProbabilityMeasure x := by
    constructor
    have h := congrArg (fun μ : Measure (Set.Ico (0 : ℝ) 1) ↦ μ Set.univ)
      (noisyDoublingKernel_eq_add_doublingResidualKernel x)
    simp only [measure_univ, add_apply, smul_apply, smul_eq_mul, mul_one] at h
    have hfin : doublingResidualKernel x Set.univ ≠ ⊤ := by
      rw [doublingResidualKernel_apply, withDensity_apply _ MeasurableSet.univ,
        Measure.restrict_univ]
      refine ne_top_of_le_ne_top (by simp : (2 : ℝ≥0∞) ≠ ⊤) ?_
      refine (lintegral_mono fun y ↦ ?_).trans_eq
        (by rw [lintegral_const, measure_univ, mul_one])
      have hup := (wrappedGaussianDensity_doublingNoiseScale_bounds ((y : ℝ) - 2 * (x : ℝ))).2
      exact (ENNReal.ofReal_le_ofReal (q := 2) (by linarith)).trans_eq (ENNReal.ofReal_ofNat 2)
    have hr := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_one, ENNReal.toReal_add ennreal_one_third_ne_top
      (ENNReal.mul_ne_top ennreal_two_thirds_ne_top hfin), ENNReal.toReal_mul,
      ennreal_one_third_toReal, ennreal_two_thirds_toReal] at hr
    have hval : (doublingResidualKernel x Set.univ).toReal = 1 := by linarith
    rw [← ENNReal.ofReal_toReal hfin, hval, ENNReal.ofReal_one]

private theorem noisyDoublingKernel_comp_eq_add (μ : Measure (Set.Ico (0 : ℝ) 1))
    [IsProbabilityMeasure μ] :
    noisyDoublingKernel doublingNoiseScale ∘ₘ μ =
      (1 / 3 : ℝ≥0∞) • (volume : Measure (Set.Ico (0 : ℝ) 1)) +
        (2 / 3 : ℝ≥0∞) • (doublingResidualKernel ∘ₘ μ) := by
  ext A hA
  rw [Measure.bind_apply hA (noisyDoublingKernel doublingNoiseScale).aemeasurable,
    add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.bind_apply hA doublingResidualKernel.aemeasurable]
  simp_rw [noisyDoublingKernel_eq_add_doublingResidualKernel, add_apply, smul_apply, smul_eq_mul]
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_const_mul _ (doublingResidualKernel.measurable_coe hA)]

private theorem comp_noisyDoublingKernel_measureReal_apply
    (μ : Measure (Set.Ico (0 : ℝ) 1)) [IsProbabilityMeasure μ] (A : Set (Set.Ico (0 : ℝ) 1)) :
    (noisyDoublingKernel doublingNoiseScale ∘ₘ μ).real A =
      (1 / 3 : ℝ) * (volume : Measure (Set.Ico (0 : ℝ) 1)).real A +
        (2 / 3 : ℝ) * (doublingResidualKernel ∘ₘ μ).real A := by
  have h := congrArg (fun ν : Measure (Set.Ico (0 : ℝ) 1) ↦ (ν A).toReal)
    (noisyDoublingKernel_comp_eq_add μ)
  simp only [add_apply, smul_apply, smul_eq_mul] at h
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ennreal_one_third_ne_top (measure_ne_top _ _))
    (ENNReal.mul_ne_top ennreal_two_thirds_ne_top (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ennreal_one_third_toReal,
    ennreal_two_thirds_toReal] at h
  exact h

/-- Lebesgue measure on $[0, 1)$ is stationary for `doublingResidualKernel`: $\pi R = \pi$. -/
theorem invariant_doublingResidualKernel_volume :
    doublingResidualKernel.Invariant (volume : Measure (Set.Ico (0 : ℝ) 1)) := by
  ext A _
  have hP : (noisyDoublingKernel doublingNoiseScale ∘ₘ volume).real A =
      (volume : Measure (Set.Ico (0 : ℝ) 1)).real A :=
    congrArg (fun ν : Measure (Set.Ico (0 : ℝ) 1) ↦ ν.real A)
      (invariant_noisyDoublingKernel_volume doublingNoiseScale_pos).def
  have hlin := comp_noisyDoublingKernel_measureReal_apply volume A
  have heq : (doublingResidualKernel ∘ₘ volume).real A =
      (volume : Measure (Set.Ico (0 : ℝ) 1)).real A := by linarith
  rw [← ENNReal.ofReal_toReal (measure_ne_top (doublingResidualKernel ∘ₘ volume) A),
    ← ENNReal.ofReal_toReal (measure_ne_top volume A)]
  exact congrArg ENNReal.ofReal heq

/-- Existence of the residual Markov kernel $R$ in the Doeblin splitting
$P(x, \cdot) = \frac{1}{3}\pi + \frac{2}{3}R(x, \cdot)$ with $\pi R = \pi$. -/
theorem exists_residualKernel_noisyDoublingKernel :
    ∃ R : Kernel (Set.Ico (0 : ℝ) 1) (Set.Ico (0 : ℝ) 1),
      IsMarkovKernel R ∧ R.Invariant (volume : Measure (Set.Ico (0 : ℝ) 1)) ∧
        ∀ x : Set.Ico (0 : ℝ) 1,
          noisyDoublingKernel doublingNoiseScale x =
            (1 / 3 : ℝ≥0∞) • (volume : Measure (Set.Ico (0 : ℝ) 1)) +
              (2 / 3 : ℝ≥0∞) • R x :=
  ⟨doublingResidualKernel, inferInstance, invariant_doublingResidualKernel_volume,
    noisyDoublingKernel_eq_add_doublingResidualKernel⟩

private theorem probTvDist_comp_le_aux (R : Kernel (Set.Ico (0 : ℝ) 1) (Set.Ico (0 : ℝ) 1))
    [IsMarkovKernel R] (μ ν : Measure (Set.Ico (0 : ℝ) 1))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    probTvDist (R ∘ₘ μ) (R ∘ₘ ν) ≤ probTvDist μ ν := by
  have hle :
      ipmEDist (tvTestClass (Set.Ico (0 : ℝ) 1)) (R ∘ₘ μ) (R ∘ₘ ν) ≤
        ipmEDist (tvTestClass (Set.Ico (0 : ℝ) 1)) μ ν := by
    refine ipmEDist_le fun f hf ↦ ?_
    have hf_int (σ : Measure (Set.Ico (0 : ℝ) 1)) [IsProbabilityMeasure σ] :
        Integrable f (R ∘ₘ σ) := isBoundedMeasurableClass_tvTestClass.integrable hf (R ∘ₘ σ)
    have hf_comp (σ : Measure (Set.Ico (0 : ℝ) 1)) [IsProbabilityMeasure σ] :
        (∫ y, f y ∂(R ∘ₘ σ)) = ∫ x, (∫ y, f y ∂R x) ∂σ := by
      have hint : Integrable f ((R ∘ₖ Kernel.const Unit σ) ()) := by
        rw [← Measure.comp_eq_comp_const_apply]; exact hf_int σ
      rw [Measure.comp_eq_comp_const_apply, Kernel.integral_comp hint, Kernel.const_apply]
    have hmem : (fun x ↦ ∫ y, f y ∂R x) ∈ tvTestClass (Set.Ico (0 : ℝ) 1) := by
      rw [mem_tvTestClass_iff] at hf ⊢
      refine ⟨hf.1.stronglyMeasurable.integral_kernel.measurable, fun x ↦ ⟨?_, ?_⟩⟩
      · exact integral_nonneg fun y ↦ (hf.2 y).1
      · have hint : Integrable f (R x) :=
          Integrable.of_bound hf.1.aestronglyMeasurable 1 (.of_forall fun y ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (hf.2 y).1]; exact (hf.2 y).2)
        exact (integral_mono hint (integrable_const 1) fun y ↦ (hf.2 y).2).trans_eq (by simp)
    refine ⟨hf_int μ, hf_int ν, ?_⟩
    rw [hf_comp μ, hf_comp ν]
    exact le_ipmEDist hmem (isBoundedMeasurableClass_tvTestClass.integrable hmem μ)
      (isBoundedMeasurableClass_tvTestClass.integrable hmem ν)
  rw [ipmEDist_tvTestClass_eq_ofReal_probTvDist, ipmEDist_tvTestClass_eq_ofReal_probTvDist] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (probTvDist_nonneg μ ν)).mp hle

/-- One-step total-variation contraction of `noisyDoublingKernel doublingNoiseScale` toward
Lebesgue measure:
$\|\mu P - \pi\|_{\mathrm{TV}} \le \frac{2}{3}\,\|\mu - \pi\|_{\mathrm{TV}}$. -/
theorem probTvDist_noisyDoublingKernel_comp_le
    (μ : Measure (Set.Ico (0 : ℝ) 1)) [IsProbabilityMeasure μ] :
    probTvDist (noisyDoublingKernel doublingNoiseScale ∘ₘ μ) volume ≤
      (2 / 3 : ℝ) * probTvDist μ volume := by
  rw [probTvDist_eq_iSup_abs_measureReal_sub]
  refine ciSup_le fun A ↦ ?_
  by_cases hA : MeasurableSet A
  · simp only [hA, ciSup_unique]
    have hcomp := comp_noisyDoublingKernel_measureReal_apply μ A
    have hRinv : (doublingResidualKernel ∘ₘ volume).real A =
        (volume : Measure (Set.Ico (0 : ℝ) 1)).real A :=
      congrArg (fun ν : Measure (Set.Ico (0 : ℝ) 1) ↦ ν.real A)
        invariant_doublingResidualKernel_volume.def
    have hdiff :
        (noisyDoublingKernel doublingNoiseScale ∘ₘ μ).real A -
            (volume : Measure (Set.Ico (0 : ℝ) 1)).real A =
          (2 / 3 : ℝ) * ((doublingResidualKernel ∘ₘ μ).real A -
            (doublingResidualKernel ∘ₘ volume).real A) := by linarith
    rw [hdiff, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / 3)]
    exact mul_le_mul_of_nonneg_left
      ((abs_measureReal_sub_le_probTvDist _ _ hA).trans
        (probTvDist_comp_le_aux doublingResidualKernel μ volume))
      (by positivity)
  · simpa [hA] using mul_nonneg (by positivity : (0 : ℝ) ≤ 2 / 3) (probTvDist_nonneg μ volume)

private theorem kernel_pow_succ_comp {X : Type*} [MeasurableSpace X]
    (κ : Kernel X X) (μ : Measure X) (n : ℕ) :
    ((κ ^ (n + 1) : Kernel X X) ∘ₘ μ) = κ ∘ₘ ((κ ^ n : Kernel X X) ∘ₘ μ) := by
  ext s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _),
    Measure.bind_apply hs (Kernel.aemeasurable _),
    Measure.lintegral_bind (Kernel.aemeasurable _) (Kernel.measurable_coe _ hs).aemeasurable]
  refine lintegral_congr fun x ↦ ?_
  have hmul : (κ ^ (n + 1)) x s = ((κ ∘ₖ (κ ^ n)) x) s := by
    rw [Nat.add_comm n 1, pow_add, pow_one]
    rfl
  rw [hmul, Kernel.comp_apply' _ _ _ hs]

/-- Geometric $n$-step total-variation contraction for `noisyDoublingKernel doublingNoiseScale`:
$\|\mu P^n - \pi\|_{\mathrm{TV}} \le (2/3)^n \|\mu - \pi\|_{\mathrm{TV}}$ for every probability
measure $\mu$ on $[0, 1)$ and every $n \in \mathbb{N}$. -/
theorem probTvDist_noisyDoublingKernel_pow_comp_le
    (μ : Measure (Set.Ico (0 : ℝ) 1)) [IsProbabilityMeasure μ] (n : ℕ) :
    probTvDist (((noisyDoublingKernel doublingNoiseScale) ^ n : Kernel _ _) ∘ₘ μ) volume ≤
      (2 / 3 : ℝ) ^ n * probTvDist μ volume := by
  induction n with
  | zero => simp [Kernel.one_def]
  | succ n ih =>
    have hstep := congrArg (fun ν ↦ probTvDist ν volume)
      (kernel_pow_succ_comp (noisyDoublingKernel doublingNoiseScale) μ n)
    refine hstep.trans_le ?_
    calc probTvDist (noisyDoublingKernel doublingNoiseScale ∘ₘ
            (((noisyDoublingKernel doublingNoiseScale) ^ n : Kernel _ _) ∘ₘ μ)) volume
        ≤ (2 / 3 : ℝ) *
            probTvDist (((noisyDoublingKernel doublingNoiseScale) ^ n : Kernel _ _) ∘ₘ μ) volume :=
          probTvDist_noisyDoublingKernel_comp_le _
      _ ≤ (2 / 3 : ℝ) * ((2 / 3 : ℝ) ^ n * probTvDist μ volume) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
      _ = (2 / 3 : ℝ) ^ (n + 1) * probTvDist μ volume := by ring

/-- Uniqueness of the invariant probability measure: Lebesgue measure on $[0, 1)$ is the unique
invariant probability measure of `noisyDoublingKernel doublingNoiseScale`. -/
theorem eq_volume_of_invariant_noisyDoublingKernel
    {μ : Measure (Set.Ico (0 : ℝ) 1)} [IsProbabilityMeasure μ]
    (hμ : (noisyDoublingKernel doublingNoiseScale).Invariant μ) :
    μ = volume := by
  have hle : probTvDist μ volume ≤ (2 / 3 : ℝ) * probTvDist μ volume := by
    simpa [hμ.def] using probTvDist_noisyDoublingKernel_comp_le μ
  have hzero : probTvDist μ volume = 0 := by linarith [probTvDist_nonneg μ volume]
  ext A hA
  have hA_diff : |μ.real A - (volume : Measure (Set.Ico (0 : ℝ) 1)).real A| ≤ 0 :=
    (abs_measureReal_sub_le_probTvDist _ _ hA).trans_eq hzero
  have hreal : μ.real A = (volume : Measure (Set.Ico (0 : ℝ) 1)).real A :=
    sub_eq_zero.mp (abs_nonpos_iff.mp hA_diff)
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ A),
    ← ENNReal.ofReal_toReal (measure_ne_top volume A)]
  exact congrArg ENNReal.ofReal hreal

/-- Action of `noisyDoublingKernel η` on complex Fourier modes $e_m(y) = e^{2\pi i m y}$:
$(P_\eta e_m)(x) = e^{-2\pi^2 \eta^2 m^2} e_{2m}(x)$. -/
theorem integral_cexp_noisyDoublingKernel (η : ℝ) (m : ℤ) (x : Set.Ico (0 : ℝ) 1) :
    (∫ y : Set.Ico (0 : ℝ) 1,
        Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (y : ℂ)) ∂(noisyDoublingKernel η x)) =
      Complex.exp (-2 * (Real.pi : ℂ) ^ 2 * (η : ℂ) ^ 2 * (m : ℂ) ^ 2) *
        Complex.exp (2 * Real.pi * Complex.I * (2 * m : ℂ) * (x : ℂ)) := by
  let v : ℝ≥0 := ⟨η ^ 2, sq_nonneg η⟩
  let φ : ℝ → Set.Ico (0 : ℝ) 1 := fun z ↦
    ⟨Int.fract (2 * (x : ℝ) + z), Int.fract_nonneg _, Int.fract_lt_one _⟩
  have hφ : Measurable φ := measurable_uncurry_noisyDoublingStep.of_uncurry_left
  have hg : Continuous (fun y : Set.Ico (0 : ℝ) 1 ↦
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * ((y : ℝ) : ℂ))) := by fun_prop
  rw [noisyDoublingKernel_def, integral_map hφ.aemeasurable hg.aestronglyMeasurable]
  have hfun : (fun z : ℝ ↦
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * ((φ z : ℝ) : ℂ))) =
      fun z : ℝ ↦
        Complex.exp (2 * Real.pi * Complex.I * (2 * m : ℂ) * ((x : ℝ) : ℂ)) *
          Complex.exp (((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * (z : ℂ) * Complex.I) := by
    ext z
    change Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) *
      ((Int.fract (2 * (x : ℝ) + z) : ℝ) : ℂ)) = _
    rw [cexp_two_pi_I_mul_fract m (2 * (x : ℝ) + z), ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [hfun, integral_const_mul, ← MeasureTheory.charFun_apply_real,
    ProbabilityTheory.charFun_gaussianReal (μ := 0) (v := v), mul_comm]
  congr 1; congr 1
  have hv_coe : ((v : ℝ) : ℂ) = (η : ℂ) ^ 2 := by
    change ((η ^ 2 : ℝ) : ℂ) = _; push_cast; rfl
  rw [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, hv_coe]
  push_cast; ring

/-- Action of `noisyDoublingKernel doublingNoiseScale` on complex Fourier modes:
$(P e_m)(x) = 4^{-m^2} e_{2m}(x)$. -/
theorem integral_cexp_noisyDoublingKernel_doublingNoiseScale (m : ℤ) (x : Set.Ico (0 : ℝ) 1) :
    (∫ y : Set.Ico (0 : ℝ) 1,
        Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (y : ℂ))
          ∂(noisyDoublingKernel doublingNoiseScale x)) =
      (4 : ℂ) ^ (-(m ^ 2 : ℤ)) *
        Complex.exp (2 * Real.pi * Complex.I * (2 * m : ℂ) * (x : ℂ)) := by
  rw [integral_cexp_noisyDoublingKernel, cexp_doublingNoiseScale_mul_sq]

end NoisyDoublingKernel

/-! ### 4. One-step prediction function and bounded innovations -/

section DoublingRegression

/-- One-step conditional mean prediction function $f_\star(x) = \int_{[0, 1)} y\,P(x, \mathrm{d}y)$
of the noisy doubling map for responses represented in $[0, 1)$. -/
noncomputable def doublingRegression (x : Set.Ico (0 : ℝ) 1) : ℝ :=
  ∫ y : Set.Ico (0 : ℝ) 1, (y : ℝ) ∂(noisyDoublingKernel doublingNoiseScale x)

/-- Definitional unfolding of `doublingRegression`. -/
theorem doublingRegression_def (x : Set.Ico (0 : ℝ) 1) :
    doublingRegression x =
      ∫ y : Set.Ico (0 : ℝ) 1, (y : ℝ) ∂(noisyDoublingKernel doublingNoiseScale x) :=
  rfl

/-- Interval-integral representation of `doublingRegression`:
$f_\star(x) = \int_0^1 y\,\upsilon_\eta(y - 2x)\,\mathrm{d}y$. -/
theorem doublingRegression_eq_intervalIntegral (x : Set.Ico (0 : ℝ) 1) :
    doublingRegression x =
      ∫ y in (0 : ℝ)..1,
        y * wrappedGaussianDensity doublingNoiseScale (y - 2 * (x : ℝ)) := by
  have hd_meas : Measurable (fun y : Set.Ico (0 : ℝ) 1 ↦
      ENNReal.ofReal (wrappedGaussianDensity doublingNoiseScale ((y : ℝ) - 2 * (x : ℝ)))) := by
    fun_prop
  rw [doublingRegression_def, noisyDoublingKernel_eq_withDensity doublingNoiseScale_pos,
    integral_withDensity_eq_integral_toReal_smul hd_meas
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hsmul : (fun y : Set.Ico (0 : ℝ) 1 ↦
      (ENNReal.ofReal
        (wrappedGaussianDensity doublingNoiseScale ((y : ℝ) - 2 * (x : ℝ)))).toReal • (y : ℝ)) =
      fun (y : Set.Ico (0 : ℝ) 1) ↦
        (y : ℝ) * wrappedGaussianDensity doublingNoiseScale ((y : ℝ) - 2 * (x : ℝ)) := by
    ext y
    rw [ENNReal.toReal_ofReal
      (wrappedGaussianDensity_nonneg doublingNoiseScale_pos ((y : ℝ) - 2 * (x : ℝ))),
      smul_eq_mul, mul_comm]
  rw [hsmul, integral_icoZeroOne_eq_intervalIntegral
    (fun y : ℝ ↦ y * wrappedGaussianDensity doublingNoiseScale (y - 2 * (x : ℝ)))]

/-- Elementary trigonometric moment $\int_0^1 y \cos(2\pi m y)\,\mathrm{d}y = 0$ for every integer
frequency $m \ge 1$. -/
theorem integral_mul_cos_two_pi_nat {m : ℕ} (hm : 1 ≤ m) :
    (∫ y in (0 : ℝ)..1, y * Real.cos (2 * Real.pi * (m : ℝ) * y)) = 0 := by
  let c : ℝ := 2 * Real.pi * (m : ℝ)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hc : c ≠ 0 := by positivity
  let F : ℝ → ℝ := fun y ↦ y * Real.sin (c * y) / c + Real.cos (c * y) / c ^ 2
  have hderiv (y : ℝ) (_ : y ∈ Set.uIcc (0 : ℝ) 1) :
      HasDerivAt F (y * Real.cos (c * y)) y := by
    have hd1 : HasDerivAt (fun t : ℝ ↦ c * t) c y := by simpa using (hasDerivAt_id y).const_mul c
    refine ((((hasDerivAt_id y).mul hd1.sin).div_const c).add
      (hd1.cos.div_const (c ^ 2))).congr_deriv ?_
    simp only [id_eq]; field_simp; ring
  have hcont : Continuous (fun y : ℝ ↦ y * Real.cos (c * y)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
  simp only [F, c, mul_one, mul_zero, zero_mul, zero_div, zero_add, Real.cos_zero]
  have hsin : Real.sin (2 * Real.pi * (m : ℝ)) = 0 := by
    rw [show 2 * Real.pi * (m : ℝ) = ((2 * m : ℕ) : ℤ) * Real.pi by push_cast; ring,
      Real.sin_int_mul_pi]
  have hcos : Real.cos (2 * Real.pi * (m : ℝ)) = 1 := by
    rw [show 2 * Real.pi * (m : ℝ) = ((m : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
      Real.cos_int_mul_two_pi]
  rw [hsin, hcos]; ring

/-- Elementary trigonometric moment $\int_0^1 y \sin(2\pi m y)\,\mathrm{d}y = -\frac{1}{2\pi m}$
for every integer frequency $m \ge 1$. -/
theorem integral_mul_sin_two_pi_nat {m : ℕ} (hm : 1 ≤ m) :
    (∫ y in (0 : ℝ)..1, y * Real.sin (2 * Real.pi * (m : ℝ) * y)) =
      -1 / (2 * Real.pi * (m : ℝ)) := by
  let c : ℝ := 2 * Real.pi * (m : ℝ)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hc : c ≠ 0 := by positivity
  let F : ℝ → ℝ := fun y ↦ -(y * Real.cos (c * y)) / c + Real.sin (c * y) / c ^ 2
  have hderiv (y : ℝ) (_ : y ∈ Set.uIcc (0 : ℝ) 1) :
      HasDerivAt F (y * Real.sin (c * y)) y := by
    have hd1 : HasDerivAt (fun t : ℝ ↦ c * t) c y := by simpa using (hasDerivAt_id y).const_mul c
    refine (((((hasDerivAt_id y).mul hd1.cos).neg).div_const c).add
      (hd1.sin.div_const (c ^ 2))).congr_deriv ?_
    simp only [id_eq]; field_simp; ring
  have hcont : Continuous (fun y : ℝ ↦ y * Real.sin (c * y)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
  simp only [F, c, mul_one, mul_zero, zero_mul, neg_zero, zero_div, Real.sin_zero, add_zero]
  have hsin : Real.sin (2 * Real.pi * (m : ℝ)) = 0 := by
    rw [show 2 * Real.pi * (m : ℝ) = ((2 * m : ℕ) : ℤ) * Real.pi by push_cast; ring,
      Real.sin_int_mul_pi]
  have hcos : Real.cos (2 * Real.pi * (m : ℝ)) = 1 := by
    rw [show 2 * Real.pi * (m : ℝ) = ((m : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
      Real.cos_int_mul_two_pi]
  rw [hsin, hcos]; ring

/-- Summability of the sine series of `doublingRegression`. -/
theorem summable_doublingRegression_term (x : Set.Ico (0 : ℝ) 1) :
    Summable fun m : ℕ ↦
      if m = 0 then (0 : ℝ)
      else (4 : ℝ) ^ (-(m ^ 2 : ℤ)) / (m : ℝ) *
        Real.sin (4 * Real.pi * (m : ℝ) * (x : ℝ)) := by
  refine summable_quarter_pow_ite.of_norm_bounded fun m ↦ ?_
  by_cases hm : m = 0
  · simp [hm]
  · simp only [hm, ↓reduceIte, Real.norm_eq_abs, abs_mul, abs_div]
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hm)
    have hpos : 0 ≤ (4 : ℝ) ^ (-(m ^ 2 : ℤ)) := by positivity
    rw [abs_of_nonneg hpos, abs_of_pos (by positivity : (0 : ℝ) < m)]
    calc (4 : ℝ) ^ (-(m ^ 2 : ℤ)) / (m : ℝ) * |Real.sin (4 * Real.pi * (m : ℝ) * (x : ℝ))|
        ≤ (4 : ℝ) ^ (-(m ^ 2 : ℤ)) / 1 * 1 :=
          mul_le_mul (div_le_div_of_nonneg_left hpos zero_lt_one hm1)
            (Real.abs_sin_le_one _) (abs_nonneg _) (div_nonneg hpos zero_le_one)
      _ = (4 : ℝ) ^ (-(m ^ 2 : ℤ)) := by ring
      _ ≤ (1 / 4 : ℝ) ^ m := four_zpow_neg_sq_le_quarter_pow hm

/-- Exact trigonometric series of the one-step prediction function:
$f_\star(x) = \frac{1}{2} - \frac{1}{\pi}\sum_{m \ge 1} \frac{4^{-m^2}}{m}\sin(4\pi m x)$. -/
theorem doublingRegression_eq_tsum (x : Set.Ico (0 : ℝ) 1) :
    doublingRegression x =
      1 / 2 - (1 / Real.pi) *
        ∑' m : ℕ,
          (if m = 0 then 0
          else (4 : ℝ) ^ (-(m ^ 2 : ℤ)) / (m : ℝ) *
            Real.sin (4 * Real.pi * (m : ℝ) * (x : ℝ))) := by
  rw [doublingRegression_eq_intervalIntegral,
    ← integral_icoZeroOne_eq_intervalIntegral
      (fun y : ℝ ↦ y * wrappedGaussianDensity doublingNoiseScale (y - 2 * (x : ℝ)))]
  let F : ℕ → Set.Ico (0 : ℝ) 1 → ℝ := fun m y ↦
    if m = 0 then 0
    else (y : ℝ) * ((4 : ℝ) ^ (-(m ^ 2 : ℤ)) *
      Real.cos (2 * Real.pi * (m : ℝ) * ((y : ℝ) - 2 * (x : ℝ))))
  have hF_meas (m : ℕ) : Measurable (F m) := by
    by_cases hm : m = 0 <;> simp only [F, hm, ↓reduceIte] <;> fun_prop
  have hF_bound (m : ℕ) (y : Set.Ico (0 : ℝ) 1) :
      ‖F m y‖ ≤ if m = 0 then (0 : ℝ) else (1 / 4 : ℝ) ^ m := by
    by_cases hm : m = 0
    · simp [F, hm]
    · have hpos : 0 ≤ (4 : ℝ) ^ (-(m ^ 2 : ℤ)) := by positivity
      simp only [F, hm, ↓reduceIte, Real.norm_eq_abs, abs_mul, abs_of_nonneg y.2.1,
        abs_of_nonneg hpos]
      calc (y : ℝ) * ((4 : ℝ) ^ (-(m ^ 2 : ℤ)) *
            |Real.cos (2 * Real.pi * (m : ℝ) * ((y : ℝ) - 2 * (x : ℝ)))|)
          ≤ 1 * ((4 : ℝ) ^ (-(m ^ 2 : ℤ)) * 1) :=
            mul_le_mul y.2.2.le (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) hpos)
              (by positivity) zero_le_one
        _ = (4 : ℝ) ^ (-(m ^ 2 : ℤ)) := by ring
        _ ≤ (1 / 4 : ℝ) ^ m := four_zpow_neg_sq_le_quarter_pow hm
  have hF_int (m : ℕ) : Integrable (F m) volume :=
    Integrable.of_bound (hF_meas m).aestronglyMeasurable
      (if m = 0 then (0 : ℝ) else (1 / 4 : ℝ) ^ m) (.of_forall (hF_bound m))
  have hF_sum_int : Summable fun m : ℕ ↦ ∫ y : Set.Ico (0 : ℝ) 1, ‖F m y‖ ∂volume := by
    refine summable_quarter_pow_ite.of_nonneg_of_le
      (fun m ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun m ↦ ?_
    exact (integral_mono (hF_int m).norm (integrable_const _) (hF_bound m)).trans_eq (by simp)
  have htsum_int : Integrable (fun y : Set.Ico (0 : ℝ) 1 ↦ ∑' m : ℕ, F m y) volume := by
    refine Integrable.of_bound (Measurable.tsum hF_meas).aestronglyMeasurable (1 / 3)
      (.of_forall fun y ↦ ?_)
    have hy_sum : Summable (fun m : ℕ ↦ F m y) :=
      summable_quarter_pow_ite.of_norm_bounded fun m ↦ hF_bound m y
    exact (norm_tsum_le_tsum_norm hy_sum.norm).trans
      ((hy_sum.norm.tsum_le_tsum (fun m ↦ hF_bound m y) summable_quarter_pow_ite).trans_eq
        tsum_quarter_pow_ite)
  have hexpand :
      (fun y : Set.Ico (0 : ℝ) 1 ↦
        (y : ℝ) * wrappedGaussianDensity doublingNoiseScale ((y : ℝ) - 2 * (x : ℝ))) =
      fun (y : Set.Ico (0 : ℝ) 1) ↦ (y : ℝ) + 2 * ∑' m : ℕ, F m y := by
    ext y
    rw [wrappedGaussianDensity_doublingNoiseScale_eq_tsum, mul_add, mul_one,
      ← mul_assoc, mul_comm (y : ℝ) 2, mul_assoc, ← tsum_mul_left]
    refine congrArg ((y : ℝ) + ·) (congrArg (2 * ·) (tsum_congr fun m ↦ ?_))
    by_cases hm : m = 0 <;> simp [F, hm]
  have hid_int : Integrable (fun y : Set.Ico (0 : ℝ) 1 ↦ (y : ℝ)) volume :=
    Integrable.of_bound continuous_subtype_val.aestronglyMeasurable 1 (.of_forall fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg y.2.1]; exact y.2.2.le)
  rw [hexpand, integral_add hid_int (htsum_int.const_mul 2), integral_const_mul,
    ← integral_tsum_of_summable_integral_norm hF_int hF_sum_int]
  have hid : (∫ y : Set.Ico (0 : ℝ) 1, (y : ℝ) ∂volume) = 1 / 2 := by
    rw [integral_icoZeroOne_eq_intervalIntegral (fun u : ℝ ↦ u)]
    have hp : (fun u : ℝ ↦ u) = fun u : ℝ ↦ u ^ 1 := by ext u; simp
    rw [hp, integral_pow]; norm_num
  have hterm (m : ℕ) :
      (∫ y : Set.Ico (0 : ℝ) 1, F m y ∂volume) =
        (-1 / (2 * Real.pi)) *
          (if m = 0 then 0
          else (4 : ℝ) ^ (-(m ^ 2 : ℤ)) / (m : ℝ) *
            Real.sin (4 * Real.pi * (m : ℝ) * (x : ℝ))) := by
    by_cases hm : m = 0
    · simp [F, hm]
    · simp only [F, hm, ↓reduceIte]
      rw [integral_icoZeroOne_eq_intervalIntegral
        (fun u : ℝ ↦ u * ((4 : ℝ) ^ (-(m ^ 2 : ℤ)) *
          Real.cos (2 * Real.pi * (m : ℝ) * (u - 2 * (x : ℝ)))))]
      have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
      let s_m : ℝ := Real.sin (4 * Real.pi * (m : ℝ) * (x : ℝ))
      let c_m : ℝ := Real.cos (4 * Real.pi * (m : ℝ) * (x : ℝ))
      have htrig :
          (fun u : ℝ ↦ u * ((4 : ℝ) ^ (-(m ^ 2 : ℤ)) *
            Real.cos (2 * Real.pi * (m : ℝ) * (u - 2 * (x : ℝ))))) =
          fun u : ℝ ↦
            ((4 : ℝ) ^ (-(m ^ 2 : ℤ)) * c_m) * (u * Real.cos (2 * Real.pi * (m : ℝ) * u)) +
            ((4 : ℝ) ^ (-(m ^ 2 : ℤ)) * s_m) * (u * Real.sin (2 * Real.pi * (m : ℝ) * u)) := by
        ext u
        rw [show 2 * Real.pi * (m : ℝ) * (u - 2 * (x : ℝ)) =
            2 * Real.pi * (m : ℝ) * u - 4 * Real.pi * (m : ℝ) * (x : ℝ) by ring,
          Real.cos_sub]
        dsimp only [s_m, c_m]
        ring
      have hc1 : Continuous fun u : ℝ ↦
          ((4 : ℝ) ^ (-(m ^ 2 : ℤ)) * c_m) * (u * Real.cos (2 * Real.pi * (m : ℝ) * u)) := by
        fun_prop
      have hc2 : Continuous fun u : ℝ ↦
          ((4 : ℝ) ^ (-(m ^ 2 : ℤ)) * s_m) * (u * Real.sin (2 * Real.pi * (m : ℝ) * u)) := by
        fun_prop
      rw [htrig, intervalIntegral.integral_add (hc1.intervalIntegrable 0 1)
        (hc2.intervalIntegrable 0 1), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, integral_mul_cos_two_pi_nat hm1,
        integral_mul_sin_two_pi_nat hm1]
      change ((4 : ℝ) ^ (-(m ^ 2 : ℤ)) * c_m) * 0 +
          ((4 : ℝ) ^ (-(m ^ 2 : ℤ)) * s_m) * (-1 / (2 * Real.pi * (m : ℝ))) =
        (-1 / (2 * Real.pi)) * ((4 : ℝ) ^ (-(m ^ 2 : ℤ)) / (m : ℝ) * s_m)
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
      field_simp; ring
  rw [hid]; simp_rw [hterm]; rw [tsum_mul_left]
  set S : ℝ := ∑' m : ℕ, (if m = 0 then (0 : ℝ)
    else (4 : ℝ) ^ (-(m ^ 2 : ℤ)) / (m : ℝ) * Real.sin (4 * Real.pi * (m : ℝ) * (x : ℝ)))
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp; ring

private theorem integrable_coe_noisyDoublingKernel (x : Set.Ico (0 : ℝ) 1) :
    Integrable (fun y : Set.Ico (0 : ℝ) 1 ↦ (y : ℝ))
      (noisyDoublingKernel doublingNoiseScale x) :=
  Integrable.of_bound continuous_subtype_val.aestronglyMeasurable 1 (.of_forall fun y ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg y.2.1]; exact y.2.2.le)

private theorem integrable_sq_coe_noisyDoublingKernel (x : Set.Ico (0 : ℝ) 1) :
    Integrable (fun y : Set.Ico (0 : ℝ) 1 ↦ (y : ℝ) ^ 2)
      (noisyDoublingKernel doublingNoiseScale x) :=
  Integrable.of_bound (continuous_subtype_val.pow 2).aestronglyMeasurable 1 (.of_forall fun y ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; nlinarith [y.2.1, y.2.2])

/-- The one-step prediction value `doublingRegression x` lies in $[0, 1]$ for every
$x \in [0, 1)$. -/
theorem doublingRegression_mem_Icc (x : Set.Ico (0 : ℝ) 1) :
    doublingRegression x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [doublingRegression_def]
  refine ⟨integral_nonneg fun y ↦ y.2.1, ?_⟩
  exact (integral_mono (integrable_coe_noisyDoublingKernel x) (integrable_const 1)
    fun y ↦ y.2.2.le).trans_eq (by simp)

/-- Zero conditional expectation of the one-step innovation
$\varepsilon(x, y) = y - f_\star(x)$ under `noisyDoublingKernel doublingNoiseScale x`. -/
theorem integral_innovation_noisyDoublingKernel (x : Set.Ico (0 : ℝ) 1) :
    (∫ y : Set.Ico (0 : ℝ) 1, ((y : ℝ) - doublingRegression x)
      ∂(noisyDoublingKernel doublingNoiseScale x)) = 0 := by
  rw [integral_sub (integrable_coe_noisyDoublingKernel x) (integrable_const _),
    integral_const, probReal_univ, one_smul, ← doublingRegression_def, sub_self]

/-- Pointwise boundedness of the one-step prediction innovation ($M = 1$):
$|y - f_\star(x)| \le 1$ for all $x, y \in [0, 1)$. -/
theorem abs_sub_doublingRegression_le_one (x y : Set.Ico (0 : ℝ) 1) :
    |(y : ℝ) - doublingRegression x| ≤ 1 := by
  have hx := doublingRegression_mem_Icc x
  exact abs_le.mpr ⟨by linarith [y.2.1, hx.2], by linarith [y.2.2, hx.1]⟩

/-- The squared innovation $y \mapsto |y - f_\star(x)|^2$ is integrable under
`noisyDoublingKernel doublingNoiseScale x`. -/
theorem integrable_sq_sub_doublingRegression (x : Set.Ico (0 : ℝ) 1) :
    Integrable (fun y : Set.Ico (0 : ℝ) 1 ↦ |(y : ℝ) - doublingRegression x| ^ 2)
      (noisyDoublingKernel doublingNoiseScale x) :=
  Integrable.of_bound (by fun_prop) 1 (.of_forall fun y ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h := abs_sub_doublingRegression_le_one x y
    nlinarith [abs_nonneg ((y : ℝ) - doublingRegression x)])

/-- Conditional second-moment bound on the one-step prediction innovation ($\sigma^2 = 1/4$):
$\int_{[0, 1)} |y - f_\star(x)|^2\,P(x, \mathrm{d}y) \le \frac{1}{4}$ for every $x \in [0, 1)$. -/
theorem integral_sq_sub_doublingRegression_le (x : Set.Ico (0 : ℝ) 1) :
    (∫ y : Set.Ico (0 : ℝ) 1, |(y : ℝ) - doublingRegression x| ^ 2
      ∂(noisyDoublingKernel doublingNoiseScale x)) ≤ 1 / 4 := by
  let μ := noisyDoublingKernel doublingNoiseScale x
  let c := doublingRegression x
  have hint1 : Integrable (fun y : Set.Ico (0 : ℝ) 1 ↦ (y : ℝ) ^ 2) μ :=
    integrable_sq_coe_noisyDoublingKernel x
  have hint2 : Integrable (fun y : Set.Ico (0 : ℝ) 1 ↦ 2 * c * (y : ℝ)) μ :=
    (integrable_coe_noisyDoublingKernel x).const_mul (2 * c)
  have hint_sub : Integrable (fun y : Set.Ico (0 : ℝ) 1 ↦ (y : ℝ) ^ 2 - 2 * c * (y : ℝ)) μ :=
    hint1.sub hint2
  have hexpand :
      (fun y : Set.Ico (0 : ℝ) 1 ↦ |(y : ℝ) - c| ^ 2) =
        fun (y : Set.Ico (0 : ℝ) 1) ↦ ((y : ℝ) ^ 2 - 2 * c * (y : ℝ)) + c ^ 2 := by
    ext y; rw [sq_abs]; ring
  have hid_eq :
      (∫ y : Set.Ico (0 : ℝ) 1, |(y : ℝ) - c| ^ 2 ∂μ) =
        (∫ y : Set.Ico (0 : ℝ) 1, (y : ℝ) ^ 2 ∂μ) - c ^ 2 := by
    rw [hexpand, integral_add hint_sub (integrable_const (c ^ 2)),
      integral_sub hint1 hint2, integral_const_mul, integral_const, probReal_univ, one_smul]
    change (∫ y : Set.Ico (0 : ℝ) 1, (y : ℝ) ^ 2 ∂μ) - 2 * c * c + c ^ 2 = _
    ring
  have hsq_le : (∫ y : Set.Ico (0 : ℝ) 1, (y : ℝ) ^ 2 ∂μ) ≤ c :=
    integral_mono hint1 (integrable_coe_noisyDoublingKernel x) fun y ↦ by nlinarith [y.2.1, y.2.2]
  change (∫ y : Set.Ico (0 : ℝ) 1, |(y : ℝ) - c| ^ 2 ∂μ) ≤ 1 / 4
  rw [hid_eq]
  nlinarith [sq_nonneg (c - 1 / 2)]

end DoublingRegression

end Papers.arxiv_2610_13916
