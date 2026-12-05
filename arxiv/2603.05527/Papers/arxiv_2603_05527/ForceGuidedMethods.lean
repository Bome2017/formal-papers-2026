module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pipi Hu, "Drifting to Boltzmann:
   Million-Fold Acceleration in Boltzmann Sampling with Force-Guided Drifting", arXiv:2603.05527
   (v1), https://arxiv.org/abs/2603.05527. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_05527.DriftingScoreIdentity
public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import Mathlib.Analysis.Convex.Hull

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Convex.Combination
import TauCeti.Analysis.Calculus.Gradient

/-!
# Force-Interpolated Drifting and Force-Aligned Kernels

Formalizes Sections 3.2 and 3.3 of Pipi Hu, *Drifting to Boltzmann: Million-Fold Acceleration in
Boltzmann Sampling with Force-Guided Drifting* (`arXiv:2603.05527v1`).

## Main declarations

- **Force-Interpolated Drifting (`sec:force-interp`)**:
  - `empiricalForceInterpAttraction`, `empiricalForceInterpAttraction_def`,
    `empiricalForceInterpAttraction_zero`, `empiricalForceInterpAttraction_one`: empirical
    force-interpolated attraction field `V_ω^+(x)` (`def:force-interp`, `eq:force-interp`).
  - `empiricalForceInterpAttraction_eq_add_residual`: force–displacement residual decomposition
    (`eq:force-interp-residual`).
  - `norm_forceInterpTerm_le`: convex-combination norm bound on interpolated per-sample terms.
  - `populationForceInterpAttraction`, `populationForceInterpAttraction_def`,
    `forceSubstitutedDriftingField`, `forceSubstitutedDriftingField_def`,
    `populationForceInterpAttraction_eq_add_boltzmannCorrection`,
    `forceSubstitutedDriftingField_eq_decompose`: population Boltzmann-correction decomposition
    (`prop:omega-controls`, `eq:omega-decompose`, `eq:full-decompose`).
- **Force-Aligned Kernel (`sec:force-kernel`, `sec:approximation`)**:
  - `energyReweightedLogits`, `energyReweightedLogits_def`, `forceAlignedLogits`,
    `forceAlignedLogits_def`, `forceAlignedWeights`, `forceAlignedWeights_def`,
    `forceAlignedAttraction`, `forceAlignedAttraction_def`: energy-reweighted and force-aligned
    kernel logits, softmax weights, and attraction field (`def:force-kernel`,
    `eq:energy-reweight-logit`, `eq:force-kernel-logits`, `eq:force-kernel-V`).
  - `energyReweightedSoftmax_eq_boltzmannReweight`, `softmax_mul_bounds_of_abs_sub_le`,
    `forceAlignedLogit_sub_energyLogit_abs_le`,
    `forceAlignedLogit_sub_energyLogit_abs_le_of_hessian_bound`,
    `forceAlignedWeights_bounds_of_hessian_bound`: exact Boltzmann importance reweighting for
    energy logits, second-order Taylor remainder bound for force-aligned logits, and
    multiplicative Boltzmann reweighting bounds for force-aligned softmax weights
    (`prop:boltzmann-reweight`, `eq:ideal-reweight`, `eq:boltzmann-reweight`).
  - `forceAlignedWeights_eq_boltzmannReweight_of_affine`,
    `forceAlignedWeights_eq_boltzmannReweight_of_locallyAffine`,
    `tendsto_forceAlignedWeights_error_nhds_zero`, `forceAlignedWeights_energy_zero`,
    `forceAlignedWeights_force_zero`: exactness of force-aligned weights for affine and locally
    affine potentials, asymptotic exactness as `τ → 0` (`sec:approximation`), and reduction to
    standard Gaussian normalized weights at `γ = 0` (`sec:force-kernel`).
  - `forceAlignedAttraction_add_mem_convexHull`, `norm_forceAlignedAttraction_le`,
    `forceAlignedLogit_relative_error_le`, `forceInterpDriftingField`,
    `forceAlignedDriftingField`: convex-hull and displacement-norm stability bounds, dimensionless
    Taylor control bound, and coordinate-space drifting algorithms (`alg:force-interp`,
    `alg:force-aligned`).

## Source correspondence

- `sec:force-interp`: Definition `def:force-interp`, Eqs. `eq:force-interp`,
  `eq:force-interp-residual`, `eq:omega-decompose`, `eq:full-decompose`, and Proposition
  `prop:omega-controls`.
- `sec:force-kernel` and `sec:approximation`: Definition `def:force-kernel`, Eqs.
  `eq:ideal-reweight`, `eq:energy-reweight-logit`, `eq:taylor-energy`, `eq:force-kernel-logits`,
  `eq:force-kernel-V`, `eq:boltzmann-reweight`, Proposition `prop:boltzmann-reweight`, and
  Algorithms `alg:force-interp`, `alg:force-aligned`.

## Source notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_05527

open MeasureTheory Filter Topology
open scoped InnerProductSpace

section ForceInterpolatedDrifting

/-- Empirical force-interpolated attraction field (`def:force-interp`, `eq:force-interp`):
`V_ω^+(x) = ∑ j ∈ s, k̄(x, y_j^+) • ((1 - ω) • (y_j^+ - x) + ω • (τ² • (kBT⁻¹ • F(y_j^+))))`. -/
noncomputable def empiricalForceInterpAttraction {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    (k : V → V → ℝ) (s : Finset ι) (yPos : ι → V) (F : V → V) (kBT τ ω : ℝ) (x : V) : V :=
  ∑ j ∈ s, empiricalNormalizedWeight k x s yPos j •
    ((1 - ω) • (yPos j - x) + ω • (τ ^ 2 • (kBT⁻¹ • F (yPos j))))

/-- Definitional unfolding lemma for `empiricalForceInterpAttraction`. -/
theorem empiricalForceInterpAttraction_def {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    (k : V → V → ℝ) (s : Finset ι) (yPos : ι → V) (F : V → V) (kBT τ ω : ℝ) (x : V) :
    empiricalForceInterpAttraction k s yPos F kBT τ ω x =
      ∑ j ∈ s, empiricalNormalizedWeight k x s yPos j •
        ((1 - ω) • (yPos j - x) + ω • (τ ^ 2 • (kBT⁻¹ • F (yPos j)))) := rfl

/-- At `ω = 0`, `empiricalForceInterpAttraction` reduces to the standard empirical attraction
field `empiricalAttraction` (`sec:force-interp`). -/
@[simp]
theorem empiricalForceInterpAttraction_zero {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    (k : V → V → ℝ) (s : Finset ι) (yPos : ι → V) (F : V → V) (kBT τ : ℝ) (x : V) :
    empiricalForceInterpAttraction k s yPos F kBT τ 0 x = empiricalAttraction k s yPos x := by
  simp [empiricalForceInterpAttraction_def, empiricalAttraction_def]

/-- At `ω = 1`, `empiricalForceInterpAttraction` uses full force substitution
(`sec:force-interp`). -/
@[simp]
theorem empiricalForceInterpAttraction_one {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    (k : V → V → ℝ) (s : Finset ι) (yPos : ι → V) (F : V → V) (kBT τ : ℝ) (x : V) :
    empiricalForceInterpAttraction k s yPos F kBT τ 1 x =
      ∑ j ∈ s, empiricalNormalizedWeight k x s yPos j •
        (τ ^ 2 • (kBT⁻¹ • F (yPos j))) := by
  simp [empiricalForceInterpAttraction_def]

/-- **Force–displacement residual decomposition** (`eq:force-interp-residual`):
`V_ω^+(x) = V_p^+(x) + ω • ∑ j ∈ s, k̄(x, y_j^+) • (τ² • (kBT⁻¹ • F(y_j^+)) - (y_j^+ - x))`. -/
theorem empiricalForceInterpAttraction_eq_add_residual {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    (k : V → V → ℝ) (s : Finset ι) (yPos : ι → V) (F : V → V) (kBT τ ω : ℝ) (x : V) :
    empiricalForceInterpAttraction k s yPos F kBT τ ω x =
      empiricalAttraction k s yPos x +
        ω • ∑ j ∈ s, empiricalNormalizedWeight k x s yPos j •
          (τ ^ 2 • (kBT⁻¹ • F (yPos j)) - (yPos j - x)) := by
  rw [empiricalForceInterpAttraction_def, empiricalAttraction_def, Finset.smul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hvec :
      (1 - ω) • (yPos j - x) + ω • (τ ^ 2 • (kBT⁻¹ • F (yPos j))) =
        (yPos j - x) + ω • (τ ^ 2 • (kBT⁻¹ • F (yPos j)) - (yPos j - x)) := by
    module
  rw [hvec, smul_add, smul_comm]

/-- Per-term magnitude bound for force-interpolated vectors when `0 ≤ ω` and `ω ≤ 1`
(`sec:force-interp`). -/
theorem norm_forceInterpTerm_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ω : ℝ} (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) (d f : V) :
    ‖(1 - ω) • d + ω • f‖ ≤ (1 - ω) * ‖d‖ + ω * ‖f‖ := by
  calc ‖(1 - ω) • d + ω • f‖
      ≤ ‖(1 - ω) • d‖ + ‖ω • f‖ := norm_add_le _ _
    _ = ‖1 - ω‖ * ‖d‖ + ‖ω‖ * ‖f‖ := by rw [norm_smul, norm_smul]
    _ = (1 - ω) * ‖d‖ + ω * ‖f‖ := by
        rw [Real.norm_of_nonneg (sub_nonneg.mpr hω1), Real.norm_of_nonneg hω0]

/-- Population force-interpolated attraction field (`prop:omega-controls`):
`V_ω^+(x) = ∫ y, (p_data(y) * k̄(x, y)) • ((1 - ω) • (y - x) + ω • (τ² • (kBT⁻¹ • F(y))))`,
where `F = molecularForce U`. -/
noncomputable def populationForceInterpAttraction {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasureSpace E]
    (k : E → E → ℝ) (p_data U : E → ℝ) (kBT τ ω : ℝ) (x : E) : E :=
  ∫ y, (p_data y * normalizedKernelWeight k p_data x y) •
    ((1 - ω) • (y - x) + ω • (τ ^ 2 • (kBT⁻¹ • molecularForce U y)))

/-- Definitional unfolding lemma for `populationForceInterpAttraction`. -/
theorem populationForceInterpAttraction_def {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasureSpace E]
    (k : E → E → ℝ) (p_data U : E → ℝ) (kBT τ ω : ℝ) (x : E) :
    populationForceInterpAttraction k p_data U kBT τ ω x =
      ∫ y, (p_data y * normalizedKernelWeight k p_data x y) •
        ((1 - ω) • (y - x) + ω • (τ ^ 2 • (kBT⁻¹ • molecularForce U y))) := rfl

/-- Complete force-substituted drifting field (`eq:full-decompose`), obtained by setting `ω = 1`
in `populationForceInterpAttraction` and subtracting `populationRepulsion k q x`. -/
noncomputable def forceSubstitutedDriftingField {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasureSpace E]
    (k : E → E → ℝ) (p_data q U : E → ℝ) (kBT τ : ℝ) (x : E) : E :=
  populationForceInterpAttraction k p_data U kBT τ 1 x - populationRepulsion k q x

/-- Definitional unfolding lemma for `forceSubstitutedDriftingField`. -/
theorem forceSubstitutedDriftingField_def {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasureSpace E]
    (k : E → E → ℝ) (p_data q U : E → ℝ) (kBT τ : ℝ) (x : E) :
    forceSubstitutedDriftingField k p_data q U kBT τ x =
      populationForceInterpAttraction k p_data U kBT τ 1 x - populationRepulsion k q x := rfl

private lemma gradient_log_boltzmannDensity_div_eq_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {U p_data : E → ℝ} {kBT Z : ℝ}
    (hU : Differentiable ℝ U) (hZ : 0 < Z) (hp_nonneg : ∀ y, 0 ≤ p_data y)
    (hp_diff : ∀ y, p_data y ≠ 0 → DifferentiableAt ℝ p_data y) {y : E} (hy0 : p_data y ≠ 0) :
    gradient (fun z ↦ Real.log (boltzmannDensity U kBT Z z / p_data z)) y =
      gradient (fun z ↦ Real.log (boltzmannDensity U kBT Z z)) y -
        gradient (fun z ↦ Real.log (p_data z)) y := by
  have hp_pos : 0 < p_data y := lt_of_le_of_ne (hp_nonneg y) hy0.symm
  have hp_ev : ∀ᶠ z in nhds y, p_data z ≠ 0 :=
    (hp_diff y hy0).continuousAt.eventually_ne hy0
  have hev :
      (fun z ↦ Real.log (boltzmannDensity U kBT Z z / p_data z)) =ᶠ[nhds y]
        fun z ↦ Real.log (boltzmannDensity U kBT Z z) - Real.log (p_data z) := by
    refine hp_ev.mono fun z hz ↦ ?_
    exact Real.log_div (boltzmannDensity_pos hZ z).ne' hz
  have hgrad_eq :
      gradient (fun z ↦ Real.log (boltzmannDensity U kBT Z z / p_data z)) y =
        gradient (fun z ↦ Real.log (boltzmannDensity U kBT Z z) - Real.log (p_data z)) y := by
    simp only [gradient, hev.fderiv_eq]
  have hboltz_diff : DifferentiableAt ℝ (boltzmannDensity U kBT Z) y := by
    have hfn : boltzmannDensity U kBT Z = fun z ↦ Z⁻¹ * Real.exp (-U z / kBT) := by
      ext z
      exact boltzmannDensity_def U kBT Z z
    rw [hfn]
    have harg : DifferentiableAt ℝ (fun z ↦ -U z / kBT) y := by
      simpa [div_eq_mul_inv] using ((hU y).neg).mul_const kBT⁻¹
    exact (harg.exp).const_mul Z⁻¹
  rw [hgrad_eq]
  exact TauCeti.gradient_sub (hboltz_diff.log (boltzmannDensity_pos hZ y).ne')
    ((hp_diff y hy0).log hy0)

/-- **Proposition 3.3 (`prop:omega-controls`, `eq:omega-decompose`)**: applying the Drifting Score
Identity (`driftingScoreIdentity`) to `p_data` decomposes the population force-interpolated
attraction field into the standard attraction field plus `ω * τ²` times the Boltzmann correction
expectation. -/
theorem populationForceInterpAttraction_eq_add_boltzmannCorrection {d : ℕ}
    {p_data U : EuclideanSpace ℝ (Fin d) → ℝ} {kBT Z τ ω : ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hτ : τ ≠ 0) (hU : Differentiable ℝ U) (hZ : 0 < Z)
    (hp : Differentiable ℝ p_data) (hp_nonneg : ∀ y, 0 ≤ p_data y)
    (hKp : kernelPartition (gaussianKernel τ) p_data x ≠ 0)
    (hbot : ∀ (i : Fin d) (y : EuclideanSpace ℝ (Fin d)),
      Tendsto (fun t : ℝ ↦
        (p_data * gaussianKernel τ x) (WithLp.toLp 2 (Function.update (WithLp.ofLp y) i t)))
        atBot (𝓝 0))
    (htop : ∀ (i : Fin d) (y : EuclideanSpace ℝ (Fin d)),
      Tendsto (fun t : ℝ ↦
        (p_data * gaussianKernel τ x) (WithLp.toLp 2 (Function.update (WithLp.ofLp y) i t)))
        atTop (𝓝 0))
    (hint1 : ∀ i : Fin d,
      Integrable (fun y ↦ p_data y * gradient (fun z ↦ gaussianKernel τ x z) y i))
    (hint2 : ∀ i : Fin d,
      Integrable (fun y ↦ gaussianKernel τ x y * gradient p_data y i))
    (hIntBoltz : Integrable (fun y ↦
      (p_data y * normalizedKernelWeight (gaussianKernel τ) p_data x y) •
        gradient (fun z ↦ Real.log (boltzmannDensity U kBT Z z)) y)) :
    populationForceInterpAttraction (gaussianKernel τ) p_data U kBT τ ω x =
      populationAttraction (gaussianKernel τ) p_data x +
        (ω * τ ^ 2) •
          ∫ y, (p_data y * normalizedKernelWeight (gaussianKernel τ) p_data x y) •
            gradient (fun z ↦ Real.log (boltzmannDensity U kBT Z z / p_data z)) y := by
  have hIntDisp :
      Integrable (fun y ↦
        (p_data y * normalizedKernelWeight (gaussianKernel τ) p_data x y) • (y - x)) :=
    integrable_normalizedWeight_sub_of_hint1 hτ x hint1
  have hIntData :
      Integrable (fun y ↦
        (p_data y * normalizedKernelWeight (gaussianKernel τ) p_data x y) •
          gradient (fun z ↦ Real.log (p_data z)) y) :=
    integrable_normalizedWeight_score_of_hint2 hp hp_nonneg x hint2
  have hScore : populationAttraction (gaussianKernel τ) p_data x =
      (τ ^ 2) • ∫ y, (p_data y * normalizedKernelWeight (gaussianKernel τ) p_data x y) •
        gradient (fun z ↦ Real.log (p_data z)) y :=
    driftingScoreIdentity hτ hp hp_nonneg x hKp hbot htop hint1 hint2
  let w : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun y ↦ p_data y * normalizedKernelWeight (gaussianKernel τ) p_data x y
  have hforce_eq :
      (fun y ↦ w y • (τ ^ 2 • (kBT⁻¹ • molecularForce U y))) =
        fun y ↦ (τ ^ 2) • (w y • gradient (fun z ↦ Real.log (boltzmannDensity U kBT Z z)) y) := by
    ext y
    rw [gradient_log_boltzmannDensity (hU y) hZ, smul_comm]
  have hIntForce : Integrable (fun y ↦ w y • (τ ^ 2 • (kBT⁻¹ • molecularForce U y))) := by
    rw [hforce_eq]
    exact hIntBoltz.smul (τ ^ 2)
  have hsplit_integrand :
      (fun y ↦ w y • ((1 - ω) • (y - x) + ω • (τ ^ 2 • (kBT⁻¹ • molecularForce U y)))) =
        fun y ↦ w y • (y - x) +
          ω • (w y • (τ ^ 2 • (kBT⁻¹ • molecularForce U y)) - w y • (y - x)) := by
    ext y i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hcomb_integrand :
      (fun y ↦ w y • (gradient (fun z ↦ Real.log (boltzmannDensity U kBT Z z)) y -
        gradient (fun z ↦ Real.log (p_data z)) y)) =
        fun y ↦ w y • gradient (fun z ↦ Real.log (boltzmannDensity U kBT Z z / p_data z)) y := by
    ext y
    by_cases hy0 : p_data y = 0
    · simp [w, hy0]
    · rw [gradient_log_boltzmannDensity_div_eq_sub hU hZ hp_nonneg (fun z _ ↦ hp z) hy0]
  have hIntRes :
      Integrable (fun y ↦ ω • (w y • (τ ^ 2 • (kBT⁻¹ • molecularForce U y)) - w y • (y - x))) :=
    (hIntForce.sub hIntDisp).smul ω
  rw [populationForceInterpAttraction_def]
  change ∫ y, w y • ((1 - ω) • (y - x) + ω • (τ ^ 2 • (kBT⁻¹ • molecularForce U y))) = _
  rw [hsplit_integrand, integral_add hIntDisp hIntRes,
    integral_smul, integral_sub hIntForce hIntDisp, ← populationAttraction_def,
    hforce_eq, integral_smul, hScore, ← smul_sub, smul_smul, ← integral_sub hIntBoltz hIntData]
  congr 2
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [← smul_sub]
  exact congr_fun hcomb_integrand y

/-- **Full force-substituted drifting field decomposition** (`eq:full-decompose`): setting `ω = 1`
yields the sum of the standard drifting field `V_{p_data, q}(x)` and the Boltzmann correction
expectation. -/
theorem forceSubstitutedDriftingField_eq_decompose {d : ℕ}
    {p_data q U : EuclideanSpace ℝ (Fin d) → ℝ} {kBT Z τ : ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hτ : τ ≠ 0) (hU : Differentiable ℝ U) (hZ : 0 < Z)
    (hp : Differentiable ℝ p_data) (hp_nonneg : ∀ y, 0 ≤ p_data y)
    (hKp : kernelPartition (gaussianKernel τ) p_data x ≠ 0)
    (hbot : ∀ (i : Fin d) (y : EuclideanSpace ℝ (Fin d)),
      Tendsto (fun t : ℝ ↦
        (p_data * gaussianKernel τ x) (WithLp.toLp 2 (Function.update (WithLp.ofLp y) i t)))
        atBot (𝓝 0))
    (htop : ∀ (i : Fin d) (y : EuclideanSpace ℝ (Fin d)),
      Tendsto (fun t : ℝ ↦
        (p_data * gaussianKernel τ x) (WithLp.toLp 2 (Function.update (WithLp.ofLp y) i t)))
        atTop (𝓝 0))
    (hint1 : ∀ i : Fin d,
      Integrable (fun y ↦ p_data y * gradient (fun z ↦ gaussianKernel τ x z) y i))
    (hint2 : ∀ i : Fin d,
      Integrable (fun y ↦ gaussianKernel τ x y * gradient p_data y i))
    (hIntBoltz : Integrable (fun y ↦
      (p_data y * normalizedKernelWeight (gaussianKernel τ) p_data x y) •
        gradient (fun z ↦ Real.log (boltzmannDensity U kBT Z z)) y)) :
    forceSubstitutedDriftingField (gaussianKernel τ) p_data q U kBT τ x =
      populationDriftingField (gaussianKernel τ) p_data q x +
        (τ ^ 2) •
          ∫ y, (p_data y * normalizedKernelWeight (gaussianKernel τ) p_data x y) •
            gradient (fun z ↦ Real.log (boltzmannDensity U kBT Z z / p_data z)) y := by
  rw [forceSubstitutedDriftingField_def,
    populationForceInterpAttraction_eq_add_boltzmannCorrection
      hτ hU hZ hp hp_nonneg hKp hbot htop hint1 hint2 hIntBoltz,
    one_mul, populationDriftingField_def]
  abel

end ForceInterpolatedDrifting

section ForceAlignedKernel

/-- Energy-reweighted kernel logits (`eq:energy-reweight-logit`):
`ℓ^E(x, y) = -‖x - y‖² / (2 * τ²) - γ * U(y) / kBT`. -/
noncomputable def energyReweightedLogits {E : Type*} [NormedAddCommGroup E]
    (U : E → ℝ) (kBT τ γ : ℝ) (x y : E) : ℝ :=
  -‖x - y‖ ^ 2 / (2 * τ ^ 2) - γ * U y / kBT

/-- Definitional unfolding lemma for `energyReweightedLogits`. -/
theorem energyReweightedLogits_def {E : Type*} [NormedAddCommGroup E]
    (U : E → ℝ) (kBT τ γ : ℝ) (x y : E) :
    energyReweightedLogits U kBT τ γ x y = -‖x - y‖ ^ 2 / (2 * τ ^ 2) - γ * U y / kBT := rfl

/-- Force-aligned kernel logits (`eq:force-kernel-logits`):
`ℓ^FA(x, y) = -‖x - y‖² / (2 * τ²) + γ * (⟪F(y), y - x⟫_ℝ / kBT)`, where `F = molecularForce U`. -/
noncomputable def forceAlignedLogits {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (U : E → ℝ) (kBT τ γ : ℝ) (x y : E) : ℝ :=
  -‖x - y‖ ^ 2 / (2 * τ ^ 2) + γ * (⟪molecularForce U y, y - x⟫_ℝ / kBT)

/-- Definitional unfolding lemma for `forceAlignedLogits`. -/
theorem forceAlignedLogits_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (U : E → ℝ) (kBT τ γ : ℝ) (x y : E) :
    forceAlignedLogits U kBT τ γ x y =
      -‖x - y‖ ^ 2 / (2 * τ ^ 2) + γ * (⟪molecularForce U y, y - x⟫_ℝ / kBT) := rfl

/-- Force-aligned normalized kernel weights (`def:force-kernel`, `eq:force-kernel-V`), defined
via `Finset.softmax` over the finite sample index set `s`. -/
noncomputable def forceAlignedWeights {ι : Type*} (s : Finset ι) (logits : ι → ℝ) (j : ι) : ℝ :=
  s.softmax logits j

/-- Definitional unfolding lemma for `forceAlignedWeights`. -/
theorem forceAlignedWeights_def {ι : Type*} (s : Finset ι) (logits : ι → ℝ) (j : ι) :
    forceAlignedWeights s logits j = s.softmax logits j := rfl

/-- Force-aligned attraction field (`eq:force-kernel-V`):
`V_FA^+(x) = ∑ j ∈ s, k̄_FA(x, y_j) • (y_j - x)`. -/
noncomputable def forceAlignedAttraction {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    (s : Finset ι) (logits : ι → ℝ) (y : ι → V) (x : V) : V :=
  ∑ j ∈ s, forceAlignedWeights s logits j • (y j - x)

/-- Definitional unfolding lemma for `forceAlignedAttraction`. -/
theorem forceAlignedAttraction_def {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    (s : Finset ι) (logits : ι → ℝ) (y : ι → V) (x : V) :
    forceAlignedAttraction s logits y x =
      ∑ j ∈ s, forceAlignedWeights s logits j • (y j - x) := rfl

/-- **Proposition 3.4, exact energy-reweighted softmax identity** (`prop:boltzmann-reweight`,
`eq:ideal-reweight`, `eq:boltzmann-reweight`): for `0 < Z` and any constant shift `c`, the
softmax weights of `energyReweightedLogits` equal the Boltzmann-reweighted kernel weights
`k(x, y_j) * p_Boltz(y_j)^γ / ∑ i ∈ s, k(x, y_i) * p_Boltz(y_i)^γ`. -/
theorem energyReweightedSoftmax_eq_boltzmannReweight {E ι : Type*} [NormedAddCommGroup E]
    (s : Finset ι) (U : E → ℝ) {Z : ℝ} (hZ : 0 < Z) (kBT τ γ c : ℝ)
    (x : E) (y : ι → E) (j : ι) :
    s.softmax (fun i ↦ energyReweightedLogits U kBT τ γ x (y i) + c) j =
      (gaussianKernel τ x (y j) * (boltzmannDensity U kBT Z (y j)) ^ γ) /
        ∑ i ∈ s, gaussianKernel τ x (y i) * (boltzmannDensity U kBT Z (y i)) ^ γ := by
  rw [Finset.softmax_add_const, Finset.softmax_apply]
  have hterm (i : ι) :
      gaussianKernel τ x (y i) * (boltzmannDensity U kBT Z (y i)) ^ γ =
        Real.exp (energyReweightedLogits U kBT τ γ x (y i)) * (Z⁻¹) ^ γ := by
    rw [gaussianKernel_def, boltzmannDensity_def, energyReweightedLogits_def,
      Real.mul_rpow (inv_nonneg.mpr hZ.le) (Real.exp_nonneg _), ← Real.exp_mul]
    have hexp :
        Real.exp (-‖x - y i‖ ^ 2 / (2 * τ ^ 2) - γ * U (y i) / kBT) =
          Real.exp (-‖x - y i‖ ^ 2 / (2 * τ ^ 2)) * Real.exp (-U (y i) / kBT * γ) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp]
    ring
  simp_rw [hterm, ← Finset.sum_mul]
  have hZpow : (Z⁻¹) ^ γ ≠ 0 := (Real.rpow_pos_of_pos (inv_pos.mpr hZ) γ).ne'
  exact (mul_div_mul_right _ _ hZpow).symm

private lemma deriv_comp_line_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {U : E → ℝ} (hU : ContDiff ℝ 2 U) (z v : E) :
    deriv (fun t : ℝ ↦ U (z + t • v)) 0 = ⟪gradient U z, v⟫_ℝ := by
  have hline : HasDerivAt (fun t : ℝ ↦ z + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
  have hU_diff0 : DifferentiableAt ℝ U (z + (0 : ℝ) • v) := by
    simpa using (hU.differentiable (by norm_num)).differentiableAt (x := z)
  have hcomp : HasDerivAt (fun t : ℝ ↦ U (z + t • v)) (fderiv ℝ U z v) 0 := by
    have h0 : HasDerivAt (fun t : ℝ ↦ U (z + t • v)) (fderiv ℝ U (z + (0 : ℝ) • v) v) 0 :=
      hU_diff0.hasFDerivAt.comp_hasDerivAt 0 hline
    simpa using h0
  rw [hcomp.deriv, inner_gradient_left]

private lemma taylorWithinEval_one_line_zero_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {U : E → ℝ} (hU : ContDiff ℝ 2 U) (z v : E) :
    taylorWithinEval (fun t : ℝ ↦ U (z + t • v)) 1 (Set.Icc (0 : ℝ) 1) 0 1 =
      U z + ⟪gradient U z, v⟫_ℝ := by
  let g : ℝ → ℝ := fun t ↦ U (z + t • v)
  have hg_cont : ContDiff ℝ 2 g :=
    hU.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hg_diff : DifferentiableAt ℝ g 0 :=
    (hg_cont.differentiable (by norm_num)).differentiableAt
  have hiter1 : iteratedDerivWithin 1 g (Set.Icc (0 : ℝ) 1) 0 = deriv g 0 := by
    rw [iteratedDerivWithin_one,
      hg_diff.derivWithin (uniqueDiffOn_Icc zero_lt_one 0 ⟨le_rfl, zero_le_one⟩)]
  change taylorWithinEval g 1 (Set.Icc (0 : ℝ) 1) 0 1 = U z + ⟪gradient U z, v⟫_ℝ
  rw [taylorWithinEval_succ, taylor_within_zero_eval, hiter1, deriv_comp_line_zero hU z v]
  simp [g]

/-- **Proposition 3.4, force-based Taylor remainder bound** (`prop:boltzmann-reweight`):
when `U` is `C²` and the directional second derivative of `t ↦ U(y_j + t • (x - y_j))` on `[0, 1]`
is bounded by `M₂ * ‖x - y_j‖²`, the discrepancy between `forceAlignedLogits` and
`energyReweightedLogits` (up to the `j`-independent offset `γ * U(x) / kBT`) is at most
`|γ| * M₂ * ‖x - y_j‖² / (2 * |kBT|)`. -/
theorem forceAlignedLogit_sub_energyLogit_abs_le {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {U : E → ℝ} (hU : ContDiff ℝ 2 U)
    (kBT τ γ M₂ : ℝ) (x : E) (y : ι → E) (j : ι)
    (hM₂ : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖iteratedDeriv 2 (fun s : ℝ ↦ U (y j + s • (x - y j))) t‖ ≤ M₂ * ‖x - y j‖ ^ 2) :
    |(forceAlignedLogits U kBT τ γ x (y j) - energyReweightedLogits U kBT τ γ x (y j)) -
        γ * U x / kBT| ≤
      |γ| * M₂ * ‖x - y j‖ ^ 2 / (2 * |kBT|) := by
  let g : ℝ → ℝ := fun t ↦ U (y j + t • (x - y j))
  have hg_cont : ContDiff ℝ 2 g :=
    hU.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hg_on : ContDiffOn ℝ (1 + 1) g (Set.uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact hg_cont.contDiffOn
  obtain ⟨t', ht'u, ht'eq⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (zero_ne_one' ℝ) hg_on
  rw [Set.uIoo_of_le zero_le_one] at ht'u
  rw [Set.uIcc_of_le zero_le_one] at ht'eq
  have ht'Icc : t' ∈ Set.Icc (0 : ℝ) 1 := ⟨ht'u.1.le, ht'u.2.le⟩
  have hrem_eq :
      g 1 - taylorWithinEval g 1 (Set.Icc (0 : ℝ) 1) 0 1 =
        U x - (U (y j) + ⟪gradient U (y j), x - y j⟫_ℝ) := by
    have hg1 : g 1 = U x := by simp [g]
    rw [hg1, taylorWithinEval_one_line_zero_one hU (y j) (x - y j)]
  have hrem_bound :
      |U x - (U (y j) + ⟪gradient U (y j), x - y j⟫_ℝ)| ≤ M₂ * ‖x - y j‖ ^ 2 / 2 := by
    rw [← hrem_eq, ht'eq, sub_zero, one_pow, mul_one, Nat.factorial_two, Nat.cast_ofNat,
      abs_div, Nat.abs_ofNat]
    exact div_le_div_of_nonneg_right (by simpa [Real.norm_eq_abs] using hM₂ t' ht'Icc) (by norm_num)
  have hdiff_id :
      (forceAlignedLogits U kBT τ γ x (y j) - energyReweightedLogits U kBT τ γ x (y j)) -
        γ * U x / kBT =
      -(γ / kBT) * (U x - (U (y j) + ⟪gradient U (y j), x - y j⟫_ℝ)) := by
    rw [forceAlignedLogits_def, energyReweightedLogits_def, molecularForce_def,
      ← neg_sub x (y j), inner_neg_neg]
    ring
  rw [hdiff_id, abs_mul, abs_neg, abs_div]
  calc (|γ| / |kBT|) * |U x - (U (y j) + ⟪gradient U (y j), x - y j⟫_ℝ)|
      ≤ (|γ| / |kBT|) * (M₂ * ‖x - y j‖ ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left hrem_bound (by positivity)
    _ = |γ| * M₂ * ‖x - y j‖ ^ 2 / (2 * |kBT|) := by ring

/-- **Proposition 3.4, Hessian-norm form** (`prop:boltzmann-reweight`): if the operator norm of the
second Fréchet derivative `iteratedFDeriv ℝ 2 U` along the segment from `y_j` to `x` is bounded by
`M₂`, then `forceAlignedLogit_sub_energyLogit_abs_le` holds with constant `M₂`. -/
theorem forceAlignedLogit_sub_energyLogit_abs_le_of_hessian_bound {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {U : E → ℝ}
    (hU : ContDiff ℝ 2 U) (kBT τ γ M₂ : ℝ) (x : E) (y : ι → E) (j : ι)
    (hM₂ : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ 2 U (y j + t • (x - y j))‖ ≤ M₂) :
    |(forceAlignedLogits U kBT τ γ x (y j) - energyReweightedLogits U kBT τ γ x (y j)) -
        γ * U x / kBT| ≤
      |γ| * M₂ * ‖x - y j‖ ^ 2 / (2 * |kBT|) := by
  refine forceAlignedLogit_sub_energyLogit_abs_le hU kBT τ γ M₂ x y j fun t ht ↦ ?_
  let v : E := x - y j
  let γ_line : ℝ → E := fun s ↦ y j + s • v
  have hline_deriv (s : ℝ) : HasDerivAt γ_line v s := by
    simpa [γ_line] using ((hasDerivAt_id s).smul_const v).const_add (y j)
  have hU1 : ContDiff ℝ 1 U := hU.of_le (by norm_num)
  have hfderiv_cont : ContDiff ℝ 1 (fderiv ℝ U) := hU.fderiv_right (m := 1) le_rfl
  have hderiv1 : deriv (U ∘ γ_line) = fun s ↦ fderiv ℝ U (γ_line s) v := by
    ext s
    have hcomp : HasDerivAt (U ∘ γ_line) (fderiv ℝ U (γ_line s) v) s :=
      (hU1.differentiable one_ne_zero (γ_line s)).hasFDerivAt.comp_hasDerivAt s (hline_deriv s)
    exact hcomp.deriv
  have hderiv2 :
      deriv (fun s ↦ fderiv ℝ U (γ_line s) v) t =
        iteratedFDeriv ℝ 2 U (γ_line t) ![v, v] := by
    have hclm : HasDerivAt (fun s ↦ fderiv ℝ U (γ_line s))
        (fderiv ℝ (fderiv ℝ U) (γ_line t) v) t :=
      (hfderiv_cont.differentiable one_ne_zero (γ_line t)).hasFDerivAt.comp_hasDerivAt t
        (hline_deriv t)
    have happ := hclm.clm_apply (hasDerivAt_const t v)
    rw [happ.deriv]
    simp [iteratedFDeriv_two_apply]
  have hiter2 :
      iteratedDeriv 2 (fun s : ℝ ↦ U (y j + s • (x - y j))) t =
        iteratedFDeriv ℝ 2 U (y j + t • (x - y j)) ![v, v] := by
    change iteratedDeriv 2 (U ∘ γ_line) t = _
    rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv1, hderiv2]
  rw [hiter2]
  calc ‖iteratedFDeriv ℝ 2 U (y j + t • (x - y j)) ![v, v]‖
      ≤ ‖iteratedFDeriv ℝ 2 U (y j + t • (x - y j))‖ * ∏ i : Fin 2, ‖(![v, v] : Fin 2 → E) i‖ :=
        (iteratedFDeriv ℝ 2 U (y j + t • (x - y j))).le_opNorm ![v, v]
    _ = ‖iteratedFDeriv ℝ 2 U (y j + t • (x - y j))‖ * ‖v‖ ^ 2 := by
        simp [Fin.prod_univ_two, sq]
    _ ≤ M₂ * ‖v‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (hM₂ t ht) (sq_nonneg _)

/-- Multiplicative stability of `Finset.softmax` under uniform `L∞` logit perturbations up to an
additive constant: if `|ℓ₁ i - (ℓ₂ i + c)| ≤ δ` for all `i ∈ s`, then for every `j ∈ s`,
`exp (-2 * δ) * s.softmax ℓ₂ j ≤ s.softmax ℓ₁ j ≤ exp (2 * δ) * s.softmax ℓ₂ j`. -/
theorem softmax_mul_bounds_of_abs_sub_le {ι : Type*} (s : Finset ι)
    (ℓ₁ ℓ₂ : ι → ℝ) (c δ : ℝ)
    (hdiff : ∀ i ∈ s, |ℓ₁ i - (ℓ₂ i + c)| ≤ δ) {j : ι} (hj : j ∈ s) :
    Real.exp (-2 * δ) * s.softmax ℓ₂ j ≤ s.softmax ℓ₁ j ∧
      s.softmax ℓ₁ j ≤ Real.exp (2 * δ) * s.softmax ℓ₂ j := by
  have hs : s.Nonempty := ⟨j, hj⟩
  let ℓ₂' : ι → ℝ := fun i ↦ ℓ₂ i + c
  have hshift : s.softmax ℓ₂ j = s.softmax ℓ₂' j :=
    congr_fun (Finset.softmax_add_const s ℓ₂ c).symm j
  rw [hshift, Finset.softmax_apply, Finset.softmax_apply]
  have hS₁ : 0 < ∑ i ∈ s, Real.exp (ℓ₁ i) := Finset.sum_exp_pos hs ℓ₁
  have hS₂ : 0 < ∑ i ∈ s, Real.exp (ℓ₂' i) := Finset.sum_exp_pos hs ℓ₂'
  have hlow : ∀ i ∈ s, Real.exp (-δ) * Real.exp (ℓ₂' i) ≤ Real.exp (ℓ₁ i) := by
    intro i hi
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [(abs_sub_le_iff.mp (hdiff i hi)).2])
  have hhigh : ∀ i ∈ s, Real.exp (ℓ₁ i) ≤ Real.exp δ * Real.exp (ℓ₂' i) := by
    intro i hi
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [(abs_sub_le_iff.mp (hdiff i hi)).1])
  have hsum_low :
      Real.exp (-δ) * ∑ i ∈ s, Real.exp (ℓ₂' i) ≤ ∑ i ∈ s, Real.exp (ℓ₁ i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hlow
  have hsum_high :
      ∑ i ∈ s, Real.exp (ℓ₁ i) ≤ Real.exp δ * ∑ i ∈ s, Real.exp (ℓ₂' i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hhigh
  refine ⟨?_, ?_⟩
  · have hdiv := div_le_div₀ (by positivity) (hlow j hj) hS₁ hsum_high
    refine le_trans (le_of_eq ?_) hdiv
    have hexp : Real.exp (-2 * δ) = Real.exp (-δ) / Real.exp δ := by
      rw [← Real.exp_sub]
      congr 1
      ring
    rw [hexp]
    ring
  · have hdiv := div_le_div₀ (by positivity) (hhigh j hj) (by positivity) hsum_low
    refine hdiv.trans (le_of_eq ?_)
    have hexp : Real.exp (2 * δ) = Real.exp δ / Real.exp (-δ) := by
      rw [← Real.exp_sub]
      congr 1
      ring
    rw [hexp]
    ring

/-- **Proposition 3.4, Boltzmann reweighting approximation bound** (`prop:boltzmann-reweight`,
`eq:boltzmann-reweight`): if `U` is `C²` with `‖iteratedFDeriv ℝ 2 U‖ ≤ M₂` along every segment
between `y_i` and `x` (`i ∈ s`), and `‖x - y_i‖ ≤ R` for all `i ∈ s`, then for every `j ∈ s`,
the force-aligned softmax weights `k̄_FA(x, y_j)` approximate the Boltzmann-reweighted kernel
weights `k(x, y_j) * p_Boltz(y_j)^γ / ∑ i ∈ s, k(x, y_i) * p_Boltz(y_i)^γ` up to multiplicative
factors `exp (± 2 * δ)` where `δ = |γ| * M₂ * R² / (2 * |kBT|)`. -/
theorem forceAlignedWeights_bounds_of_hessian_bound {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {U : E → ℝ}
    (hU : ContDiff ℝ 2 U) {Z : ℝ} (hZ : 0 < Z) (kBT τ γ M₂ R : ℝ)
    (hM₂_nonneg : 0 ≤ M₂) (hR_nonneg : 0 ≤ R) (s : Finset ι) (x : E) (y : ι → E)
    (hdist : ∀ i ∈ s, ‖x - y i‖ ≤ R)
    (hM₂ : ∀ i ∈ s, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ 2 U (y i + t • (x - y i))‖ ≤ M₂)
    {j : ι} (hj : j ∈ s) :
    Real.exp (-2 * (|γ| * M₂ * R ^ 2 / (2 * |kBT|))) *
        ((gaussianKernel τ x (y j) * (boltzmannDensity U kBT Z (y j)) ^ γ) /
          ∑ i ∈ s, gaussianKernel τ x (y i) * (boltzmannDensity U kBT Z (y i)) ^ γ) ≤
      forceAlignedWeights s (fun i ↦ forceAlignedLogits U kBT τ γ x (y i)) j ∧
    forceAlignedWeights s (fun i ↦ forceAlignedLogits U kBT τ γ x (y i)) j ≤
      Real.exp (2 * (|γ| * M₂ * R ^ 2 / (2 * |kBT|))) *
        ((gaussianKernel τ x (y j) * (boltzmannDensity U kBT Z (y j)) ^ γ) /
          ∑ i ∈ s, gaussianKernel τ x (y i) * (boltzmannDensity U kBT Z (y i)) ^ γ) := by
  let ℓ₁ : ι → ℝ := fun i ↦ forceAlignedLogits U kBT τ γ x (y i)
  let ℓ₂ : ι → ℝ := fun i ↦ energyReweightedLogits U kBT τ γ x (y i)
  let c : ℝ := γ * U x / kBT
  let δ : ℝ := |γ| * M₂ * R ^ 2 / (2 * |kBT|)
  have hdiff : ∀ i ∈ s, |ℓ₁ i - (ℓ₂ i + c)| ≤ δ := by
    intro i hi
    have h1 := forceAlignedLogit_sub_energyLogit_abs_le_of_hessian_bound
      hU kBT τ γ M₂ x y i (hM₂ i hi)
    have hsub : ℓ₁ i - (ℓ₂ i + c) =
        (forceAlignedLogits U kBT τ γ x (y i) - energyReweightedLogits U kBT τ γ x (y i)) -
          γ * U x / kBT := by
      simp only [ℓ₁, ℓ₂, c]
      ring
    rw [hsub]
    refine h1.trans ?_
    have hsq : ‖x - y i‖ ^ 2 ≤ R ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _),
        abs_of_nonneg hR_nonneg]; exact hdist i hi)
    have hnum : |γ| * M₂ * ‖x - y i‖ ^ 2 ≤ |γ| * M₂ * R ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (mul_nonneg (abs_nonneg γ) hM₂_nonneg)
    exact div_le_div_of_nonneg_right hnum (by positivity)
  have hsoft := softmax_mul_bounds_of_abs_sub_le s ℓ₁ ℓ₂ c δ hdiff hj
  have hboltz : s.softmax ℓ₂ j =
      (gaussianKernel τ x (y j) * (boltzmannDensity U kBT Z (y j)) ^ γ) /
        ∑ i ∈ s, gaussianKernel τ x (y i) * (boltzmannDensity U kBT Z (y i)) ^ γ := by
    simpa [ℓ₂] using energyReweightedSoftmax_eq_boltzmannReweight s U hZ kBT τ γ 0 x y j
  simpa only [forceAlignedWeights_def, ℓ₁, hboltz] using hsoft

private lemma molecularForce_affine {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (a : E) (b : ℝ) (z : E) :
    molecularForce (fun y ↦ ⟪a, y⟫_ℝ + b) z = -a := by
  rw [molecularForce_def]
  congr 1
  have hf : HasFDerivAt (fun y : E ↦ ⟪a, y⟫_ℝ + b) (InnerProductSpace.toDual ℝ E a) z := by
    simpa using (InnerProductSpace.toDual ℝ E a).hasFDerivAt.add_const b
  exact (hasGradientAt_iff_hasFDerivAt.mpr hf).gradient

/-- **Exactness of Force-Aligned Kernel for affine potentials** (`sec:approximation`): when
`U(z) = ⟪a, z⟫_ℝ + b` is affine, the force-aligned logits differ from the energy-reweighted
logits by the `j`-independent constant `γ * (⟪a, x⟫_ℝ + b) / kBT`, so `forceAlignedWeights`
equals the exact Boltzmann-reweighted kernel weights. -/
theorem forceAlignedWeights_eq_boltzmannReweight_of_affine {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (s : Finset ι) (a : E) (b : ℝ) {Z : ℝ} (hZ : 0 < Z) (kBT τ γ : ℝ)
    (x : E) (y : ι → E) (j : ι) :
    forceAlignedWeights s
        (fun i ↦ forceAlignedLogits (fun z ↦ ⟪a, z⟫_ℝ + b) kBT τ γ x (y i)) j =
      (gaussianKernel τ x (y j) *
          (boltzmannDensity (fun z ↦ ⟪a, z⟫_ℝ + b) kBT Z (y j)) ^ γ) /
        ∑ i ∈ s, gaussianKernel τ x (y i) *
          (boltzmannDensity (fun z ↦ ⟪a, z⟫_ℝ + b) kBT Z (y i)) ^ γ := by
  rw [forceAlignedWeights_def]
  have hlogits :
      (fun i ↦ forceAlignedLogits (fun z ↦ ⟪a, z⟫_ℝ + b) kBT τ γ x (y i)) =
        fun i ↦ energyReweightedLogits (fun z ↦ ⟪a, z⟫_ℝ + b) kBT τ γ x (y i) +
          γ * (⟪a, x⟫_ℝ + b) / kBT := by
    ext i
    rw [forceAlignedLogits_def, energyReweightedLogits_def, molecularForce_affine,
      inner_neg_left, inner_sub_right]
    ring
  rw [hlogits]
  exact energyReweightedSoftmax_eq_boltzmannReweight
    s (fun z ↦ ⟪a, z⟫_ℝ + b) hZ kBT τ γ (γ * (⟪a, x⟫_ℝ + b) / kBT) x y j

/-- **Exactness of Force-Aligned Kernel for locally affine potentials** (`sec:approximation`):
if `U` agrees with an affine functional `z ↦ ⟪a, z⟫_ℝ + b` on an open set `Ω` containing
`x` and every `y i` (`i ∈ s`), then `forceAlignedWeights` equals the exact
Boltzmann-reweighted kernel weights. -/
theorem forceAlignedWeights_eq_boltzmannReweight_of_locallyAffine {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {U : E → ℝ} {Ω : Set E} (hΩ : IsOpen Ω) (a : E) (b : ℝ)
    (hU_aff : ∀ z ∈ Ω, U z = ⟪a, z⟫_ℝ + b)
    {Z : ℝ} (hZ : 0 < Z) (kBT τ γ : ℝ)
    {s : Finset ι} {x : E} (hx : x ∈ Ω) {y : ι → E} (hy : ∀ i ∈ s, y i ∈ Ω)
    {j : ι} (hj : j ∈ s) :
    forceAlignedWeights s
        (fun i ↦ forceAlignedLogits U kBT τ γ x (y i)) j =
      (gaussianKernel τ x (y j) * (boltzmannDensity U kBT Z (y j)) ^ γ) /
        ∑ i ∈ s, gaussianKernel τ x (y i) * (boltzmannDensity U kBT Z (y i)) ^ γ := by
  have hlogits : ∀ i ∈ s,
      forceAlignedLogits U kBT τ γ x (y i) =
        energyReweightedLogits U kBT τ γ x (y i) + γ * U x / kBT := by
    intro i hi
    have hEq : U =ᶠ[𝓝 (y i)] fun z ↦ ⟪a, z⟫_ℝ + b :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ω, hΩ.mem_nhds (hy i hi), hU_aff⟩
    have hgrad : gradient U (y i) = gradient (fun z ↦ ⟪a, z⟫_ℝ + b) (y i) := by
      rw [gradient, gradient, hEq.fderiv_eq]
    have hforce : molecularForce U (y i) = molecularForce (fun z ↦ ⟪a, z⟫_ℝ + b) (y i) := by
      rw [molecularForce_def, molecularForce_def, hgrad]
    rw [forceAlignedLogits_def, energyReweightedLogits_def, hforce, molecularForce_affine,
      hU_aff (y i) (hy i hi), hU_aff x hx, inner_neg_left, inner_sub_right]
    ring
  have hsoft :
      forceAlignedWeights s (fun i ↦ forceAlignedLogits U kBT τ γ x (y i)) j =
        s.softmax (fun i ↦ energyReweightedLogits U kBT τ γ x (y i) + γ * U x / kBT) j := by
    simp only [forceAlignedWeights_def, Finset.softmax_apply]
    congr 1
    · rw [hlogits j hj]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [hlogits i hi]
  rw [hsoft]
  exact energyReweightedSoftmax_eq_boltzmannReweight s U hZ kBT τ γ (γ * U x / kBT) x y j

/-- **Asymptotic exactness as `τ → 0`** (`sec:approximation`): at bandwidth scale
`R(τ) = c * |τ|`, the multiplicative error exponent
`2 * (|γ| * M₂ * (c * |τ|) ^ 2 / (2 * |kBT|))` tends to `0` as `τ → 0`. -/
theorem tendsto_forceAlignedWeights_error_nhds_zero (γ M₂ c kBT : ℝ) :
    Tendsto (fun τ : ℝ ↦ 2 * (|γ| * M₂ * (c * |τ|) ^ 2 / (2 * |kBT|))) (𝓝 0) (𝓝 0) := by
  have hcont : Continuous (fun τ : ℝ ↦ 2 * (|γ| * M₂ * (c * |τ|) ^ 2 / (2 * |kBT|))) := by
    fun_prop
  exact hcont.tendsto' 0 0 (by simp)

/-- At `γ = 0`, the energy-reweighted softmax weights reduce to the standard normalized Gaussian
kernel weights `empiricalNormalizedWeight (gaussianKernel τ) x s y j` (`sec:force-kernel`). -/
theorem forceAlignedWeights_energy_zero {E ι : Type*} [NormedAddCommGroup E]
    (s : Finset ι) (U : E → ℝ) (kBT τ : ℝ) (x : E) (y : ι → E) (j : ι) :
    forceAlignedWeights s (fun i ↦ energyReweightedLogits U kBT τ 0 x (y i)) j =
      empiricalNormalizedWeight (gaussianKernel τ) x s y j := by
  simp only [forceAlignedWeights_def, Finset.softmax_apply, energyReweightedLogits_def,
    zero_mul, zero_div, sub_zero, ← gaussianKernel_def, empiricalNormalizedWeight_def]

/-- At `γ = 0`, the force-aligned softmax weights reduce to the standard normalized Gaussian
kernel weights `empiricalNormalizedWeight (gaussianKernel τ) x s y j` (`sec:force-kernel`). -/
theorem forceAlignedWeights_force_zero {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    (s : Finset ι) (U : E → ℝ) (kBT τ : ℝ) (x : E) (y : ι → E) (j : ι) :
    forceAlignedWeights s (fun i ↦ forceAlignedLogits U kBT τ 0 x (y i)) j =
      empiricalNormalizedWeight (gaussianKernel τ) x s y j := by
  simp only [forceAlignedWeights_def, Finset.softmax_apply, forceAlignedLogits_def,
    zero_mul, add_zero, ← gaussianKernel_def, empiricalNormalizedWeight_def]

/-- **Convex-hull stability of force-aligned attraction** (`sec:force-kernel`): on any nonempty
sample set `s`, `x + V_FA^+(x)` is a convex combination of `{y_j}_{j ∈ s}` and therefore lies in
`convexHull ℝ (s.image y)`. -/
theorem forceAlignedAttraction_add_mem_convexHull {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    [DecidableEq V] {s : Finset ι} (hs : s.Nonempty) (logits : ι → ℝ) (y : ι → V) (x : V) :
    x + forceAlignedAttraction s logits y x ∈ convexHull ℝ (s.image y : Set V) := by
  have hsum_w : ∑ j ∈ s, forceAlignedWeights s logits j = 1 := by
    simp only [forceAlignedWeights_def]
    exact Finset.sum_softmax hs logits
  have hcomb : x + forceAlignedAttraction s logits y x =
      ∑ j ∈ s, forceAlignedWeights s logits j • y j := by
    rw [forceAlignedAttraction_def]
    calc x + ∑ j ∈ s, forceAlignedWeights s logits j • (y j - x)
        = (∑ j ∈ s, forceAlignedWeights s logits j) • x +
            ∑ j ∈ s, forceAlignedWeights s logits j • (y j - x) := by
          rw [hsum_w, one_smul]
      _ = ∑ j ∈ s, (forceAlignedWeights s logits j • x +
            forceAlignedWeights s logits j • (y j - x)) := by
          rw [Finset.sum_smul, ← Finset.sum_add_distrib]
      _ = ∑ j ∈ s, forceAlignedWeights s logits j • y j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← smul_add, add_sub_cancel]
  rw [hcomb]
  refine (convex_convexHull ℝ (s.image y : Set V)).sum_mem
    (fun j _ ↦ by simpa [forceAlignedWeights_def] using s.softmax_nonneg logits j) hsum_w
    fun j hj ↦ ?_
  exact subset_convexHull ℝ (s.image y : Set V)
    (Finset.mem_coe.mpr (Finset.mem_image_of_mem y hj))

/-- **Displacement-norm stability of force-aligned attraction** (`sec:force-kernel`): if every
sample displacement satisfies `‖y_j - x‖ ≤ R` on a nonempty sample set `s`, then
`‖V_FA^+(x)‖ ≤ R`. -/
theorem norm_forceAlignedAttraction_le {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {s : Finset ι} (hs : s.Nonempty) (logits : ι → ℝ) (y : ι → V) (x : V)
    {R : ℝ} (hR : ∀ j ∈ s, ‖y j - x‖ ≤ R) :
    ‖forceAlignedAttraction s logits y x‖ ≤ R := by
  rw [forceAlignedAttraction_def]
  simp only [forceAlignedWeights_def]
  calc ‖∑ j ∈ s, s.softmax logits j • (y j - x)‖
      ≤ ∑ j ∈ s, ‖s.softmax logits j • (y j - x)‖ := norm_sum_le _ _
    _ = ∑ j ∈ s, s.softmax logits j * ‖y j - x‖ := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [norm_smul, Real.norm_of_nonneg (s.softmax_nonneg logits j)]
    _ ≤ ∑ j ∈ s, s.softmax logits j * R :=
        Finset.sum_le_sum fun j hj ↦
          mul_le_mul_of_nonneg_left (hR j hj) (s.softmax_nonneg logits j)
    _ = (∑ j ∈ s, s.softmax logits j) * R := (Finset.sum_mul _ _ _).symm
    _ = R := by rw [Finset.sum_softmax hs logits, one_mul]

/-- **Dimensionless Taylor control bound** (`prop:boltzmann-reweight`): at bandwidth scale
`‖x - y_j‖ ≤ τ` (`0 ≤ τ`, `0 ≤ M₂`, `M₁ ≠ 0`), the logit remainder bound
`|γ| * M₂ * ‖x - y_j‖² / (2 * |kBT|)` is bounded by `(|γ| * M₁ * τ / |kBT|) * (ε / 2)` where
`ε = τ * M₂ / M₁`. -/
theorem forceAlignedLogit_relative_error_le {E ι : Type*} [NormedAddCommGroup E]
    {kBT τ γ M₁ M₂ : ℝ} (x : E) (y : ι → E) (j : ι)
    (hτ : 0 ≤ τ) (hM₁ : M₁ ≠ 0) (hM₂ : 0 ≤ M₂) (hdist : ‖x - y j‖ ≤ τ) :
    |γ| * M₂ * ‖x - y j‖ ^ 2 / (2 * |kBT|) ≤
      (|γ| * M₁ * τ / |kBT|) * ((τ * M₂ / M₁) / 2) := by
  have hd0 : 0 ≤ ‖x - y j‖ := norm_nonneg _
  have hd_sq : ‖x - y j‖ ^ 2 ≤ τ ^ 2 := by nlinarith
  have hnum : |γ| * M₂ * ‖x - y j‖ ^ 2 ≤ |γ| * M₂ * τ ^ 2 :=
    mul_le_mul_of_nonneg_left hd_sq (by positivity)
  have hdiv : |γ| * M₂ * ‖x - y j‖ ^ 2 / (2 * |kBT|) ≤ |γ| * M₂ * τ ^ 2 / (2 * |kBT|) :=
    div_le_div_of_nonneg_right hnum (by positivity)
  refine hdiv.trans_eq ?_
  field_simp [hM₁]

/-- Coordinate-space Force-Interpolated Drifting field (`alg:force-interp`):
`V_FI(x) = V_ω^+(x) - V_q^-(x)`. -/
noncomputable def forceInterpDriftingField {V ι κ : Type*} [AddCommGroup V] [Module ℝ V]
    (k : V → V → ℝ) (s : Finset ι) (yPos : ι → V) (F : V → V)
    (t : Finset κ) (yNeg : κ → V) (kBT τ ω : ℝ) (x : V) : V :=
  empiricalForceInterpAttraction k s yPos F kBT τ ω x - empiricalRepulsion k t yNeg x

/-- Coordinate-space Force-Aligned Kernel drifting field (`alg:force-aligned`):
`V_FK(x) = V_FA^+(x) - V_q^-(x)`. -/
noncomputable def forceAlignedDriftingField {E ι κ : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    (U : E → ℝ) (s : Finset ι) (yPos : ι → E)
    (t : Finset κ) (yNeg : κ → E) (kBT τ γ : ℝ) (x : E) : E :=
  forceAlignedAttraction s (fun j ↦ forceAlignedLogits U kBT τ γ x (yPos j)) yPos x -
    empiricalRepulsion (gaussianKernel τ) t yNeg x

end ForceAlignedKernel

end Papers.arxiv_2603_05527
