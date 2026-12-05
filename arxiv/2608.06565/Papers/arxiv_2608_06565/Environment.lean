module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Platon Promyslov, "Smoothness of the
   survival probability in models with a random environment: the annuity and mixed cases",
   arXiv:2608.06565, https://arxiv.org/abs/2608.06565. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.BrownianMotion.ReflectionHitting.FirstPassage
public import PaperLib.Probability.Diffusion.AffineResolvent.KilledDiffusion
public import PaperLib.Probability.MarkovProcess.MatrixUniformization
public import PaperLib.Probability.MarkovProcess.PathLawFamily
public import Papers.arxiv_2608_06565.Convolution
public import TauCeti.Probability.Distributions.Exponential.Basic

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import TauCeti.Probability.Process.HittingTime

/-!
# Environment Parameters, Coupling Operator, and Inter-Event Affine Diffusion

This module defines the Section 2 regime-switching model parameters (`RegimeEnv`), the event rate
`totalEventRate`, the coupling operator `couplingOperator`, the inter-event mark and waiting-time
laws (`markMeasure`, `stepLaw`), and auxiliary shift/measurability lemmas for
`affineDiffusionPath` and `affineKillingTime` from `KilledDiffusion`.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_06565

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

/-! ### 1. Regime Environment, Coupling Operator, and Step Law -/

/-- Parameters of the Section 2 regime-switching jump-diffusion risk model on a finite regime
space `E`: Markov Q-matrix `qMatrix`, risky-asset parameters `(a, sigma)`, premium/annuity drift
`c`, jump intensities `alpha`, and jump size distributions `jumpDist` supported on `ℝ \ {0}`. -/
structure RegimeEnv (E : Type*) [Fintype E] [DecidableEq E] where
  /-- Intensity matrix `Λ = (λ_{ij})` of the continuous-time Markov environment. -/
  qMatrix : Matrix E E ℝ
  /-- Proof that `qMatrix` is a Markov Q-matrix (nonnegative off-diagonal, zero row sums). -/
  isMarkovGenerator : qMatrix.IsMarkovGenerator
  /-- Risky-asset mean return rate `a_i` in regime `i`. -/
  a : E → ℝ
  /-- Risky-asset volatility `σ_i` in regime `i`. -/
  sigma : E → ℝ
  /-- Non-degeneracy condition `σ_i > 0` for every regime `i`. -/
  sigma_pos : ∀ i, 0 < sigma i
  /-- Premium/annuity drift rate `c_i` in regime `i`. -/
  c : E → ℝ
  /-- Jump event intensity `α_i` in regime `i`. -/
  alpha : E → ℝ
  /-- Positivity `α_i > 0` of the jump event intensity in every regime `i`. -/
  alpha_pos : ∀ i, 0 < alpha i
  /-- Jump size distribution `F_i` in regime `i`. -/
  jumpDist : E → Measure ℝ
  /-- Probability-measure condition on each jump distribution `F_i`. -/
  isProb_jumpDist : ∀ i, IsProbabilityMeasure (jumpDist i)
  /-- Condition `F_i({0}) = 0` ensuring jump sizes lie in `ℝ \ {0}` a.s. -/
  jumpDist_zero : ∀ i, jumpDist i {0} = 0

section RegimeEnvAPI

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- Total event rate `λ̃_i := ∑_{j ≠ i} λ_{ij} + α_i` in regime `i`. -/
def totalEventRate (env : RegimeEnv E) (i : E) : ℝ :=
  env.qMatrix.departureRate i + env.alpha i

/-- Definitional equation for `totalEventRate`. -/
theorem totalEventRate_def (env : RegimeEnv E) :
    totalEventRate env = fun i ↦ env.qMatrix.departureRate i + env.alpha i := by rfl

@[simp]
theorem totalEventRate_apply (env : RegimeEnv E) (i : E) :
    totalEventRate env i = env.qMatrix.departureRate i + env.alpha i := by rfl

/-- Explicit expansion of `totalEventRate` as off-diagonal generator sum plus jump intensity. -/
theorem totalEventRate_eq_sum (env : RegimeEnv E) (i : E) :
    totalEventRate env i = (∑ j ∈ Finset.univ.erase i, env.qMatrix i j) + env.alpha i := by
  rw [totalEventRate_apply, Matrix.departureRate_def]

/-- Strict positivity of `totalEventRate env i` for every regime `i`. -/
theorem totalEventRate_pos (env : RegimeEnv E) (i : E) : 0 < totalEventRate env i := by
  have hdep := Matrix.departureRate_nonneg env.isMarkovGenerator.isMetzler i
  rw [totalEventRate_apply]; linarith [env.alpha_pos i]

/-- Coupling integral operator `H_i(Φ)(u) := ∑_{j ≠ i} λ_{ij} Φ_j(u) + α_i I_i(Φ_i)(u)`. -/
def couplingOperator (env : RegimeEnv E) (Φ : E → ℝ → ℝ) (i : E) (u : ℝ) : ℝ :=
  (∑ j ∈ Finset.univ.erase i, env.qMatrix i j * Φ j u) +
    env.alpha i * jumpConvolutionTerm (Φ i) (env.jumpDist i) u

/-- Definitional equation for `couplingOperator`. -/
theorem couplingOperator_def (env : RegimeEnv E) (Φ : E → ℝ → ℝ) :
    couplingOperator env Φ = fun i u ↦
      (∑ j ∈ Finset.univ.erase i, env.qMatrix i j * Φ j u) +
        env.alpha i * jumpConvolutionTerm (Φ i) (env.jumpDist i) u := by rfl

@[simp]
theorem couplingOperator_apply (env : RegimeEnv E) (Φ : E → ℝ → ℝ) (i : E) (u : ℝ) :
    couplingOperator env Φ i u =
      (∑ j ∈ Finset.univ.erase i, env.qMatrix i j * Φ j u) +
        env.alpha i * jumpConvolutionTerm (Φ i) (env.jumpDist i) u := by rfl

/-- Nonnegativity of `couplingOperator env Φ i u` for `u > 0` when `Φ ≥ 0` on `(0, ∞)`. -/
theorem couplingOperator_nonneg (env : RegimeEnv E) {Φ : E → ℝ → ℝ}
    (hΦ : ∀ j, ∀ x ∈ Ioi (0 : ℝ), 0 ≤ Φ j x) (i : E) {u : ℝ} (hu : 0 < u) :
    0 ≤ couplingOperator env Φ i u := by
  rw [couplingOperator_apply]
  refine add_nonneg (Finset.sum_nonneg fun j hj ↦ mul_nonneg ?_ (hΦ j u hu))
    (mul_nonneg (env.alpha_pos i).le (jumpConvolutionTerm_nonneg (hΦ i) (env.jumpDist i) u))
  exact env.isMarkovGenerator.offDiag (Finset.ne_of_mem_erase hj).symm

/-- Upper bound `couplingOperator env Φ i u ≤ totalEventRate env i` for `u > 0` when `Φ ≤ 1` on
`(0, ∞)`. -/
theorem couplingOperator_le (env : RegimeEnv E) {Φ : E → ℝ → ℝ}
    (hΦ : ∀ j, ∀ x ∈ Ioi (0 : ℝ), Φ j x ≤ 1) (i : E) {u : ℝ} (hu : 0 < u) :
    couplingOperator env Φ i u ≤ totalEventRate env i := by
  have : IsProbabilityMeasure (env.jumpDist i) := env.isProb_jumpDist i
  rw [couplingOperator_apply, totalEventRate_eq_sum]
  refine add_le_add (Finset.sum_le_sum fun j hj ↦ ?_) ?_
  · have hq := env.isMarkovGenerator.offDiag (Finset.ne_of_mem_erase hj).symm
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hΦ j u hu) hq
  · simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (jumpConvolutionTerm_le_one (hΦ i) (env.jumpDist i) u) (env.alpha_pos i).le

/-- Two-sided bounds `0 ≤ H_i(Φ)(u) ≤ λ̃_i` on `(0, ∞)` when `0 ≤ Φ ≤ 1` on `(0, ∞)`. -/
theorem bounds_couplingOperator (env : RegimeEnv E) {Φ : E → ℝ → ℝ}
    (hΦ : ∀ j, ∀ x ∈ Ioi (0 : ℝ), 0 ≤ Φ j x ∧ Φ j x ≤ 1) (i : E) {u : ℝ} (hu : 0 < u) :
    0 ≤ couplingOperator env Φ i u ∧ couplingOperator env Φ i u ≤ totalEventRate env i :=
  ⟨couplingOperator_nonneg env (fun j x hx ↦ (hΦ j x hx).1) i hu,
    couplingOperator_le env (fun j x hx ↦ (hΦ j x hx).2) i hu⟩

private lemma finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → Measure α) (S : Set α) : (∑ j ∈ s, μ j) S = ∑ j ∈ s, μ j S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih => rw [Finset.sum_insert hk, add_apply, ih, Finset.sum_insert hk]

/-- Event-mark distribution at departure from regime `i`: switch `j ≠ i` with probability
`λ_{ij} / λ̃_i`, or jump `z ~ jumpDist i` with probability `α_i / λ̃_i`. -/
def markMeasure (env : RegimeEnv E) [MeasurableSpace E] (i : E) : Measure (Sum E ℝ) :=
  (∑ j ∈ Finset.univ.erase i,
    ENNReal.ofReal (env.qMatrix i j / totalEventRate env i) • Measure.dirac (Sum.inl j)) +
  ENNReal.ofReal (env.alpha i / totalEventRate env i) • (env.jumpDist i).map Sum.inr

/-- Definitional equation for `markMeasure`. -/
theorem markMeasure_def (env : RegimeEnv E) [MeasurableSpace E] (i : E) :
    markMeasure env i =
      (∑ j ∈ Finset.univ.erase i,
        ENNReal.ofReal (env.qMatrix i j / totalEventRate env i) • Measure.dirac (Sum.inl j)) +
      ENNReal.ofReal (env.alpha i / totalEventRate env i) • (env.jumpDist i).map Sum.inr := by rfl

/-- `markMeasure env i` is a probability measure for every regime `i`. -/
theorem isProbabilityMeasure_markMeasure (env : RegimeEnv E) [MeasurableSpace E] (i : E) :
    IsProbabilityMeasure (markMeasure env i) := by
  have : IsProbabilityMeasure (env.jumpDist i) := env.isProb_jumpDist i
  have hrate := totalEventRate_pos env i
  refine ⟨?_⟩
  rw [markMeasure_def, add_apply, finset_sum_measure_apply]
  simp only [smul_apply, smul_eq_mul, measure_univ, mul_one,
    Measure.map_apply measurable_inr MeasurableSet.univ, preimage_univ]
  have hnn : ∀ j ∈ Finset.univ.erase i, 0 ≤ env.qMatrix i j / totalEventRate env i := fun j hj ↦
    div_nonneg (env.isMarkovGenerator.offDiag (Finset.ne_of_mem_erase hj).symm) hrate.le
  rw [← ENNReal.ofReal_sum_of_nonneg hnn, ← ENNReal.ofReal_add (Finset.sum_nonneg hnn)
    (div_nonneg (env.alpha_pos i).le hrate.le), ← Finset.sum_div, ← add_div,
    ← totalEventRate_eq_sum, div_self hrate.ne', ENNReal.ofReal_one]

/-- Integration against `markMeasure env i` decomposes into the switching sum plus jump integral. -/
theorem integral_markMeasure (env : RegimeEnv E) [MeasurableSpace E] (i : E)
    {g : Sum E ℝ → ℝ} (hg_meas : Measurable g) {M : ℝ} (hg_bdd : ∀ x, |g x| ≤ M) :
    ∫ m, g m ∂(markMeasure env i) =
      (∑ j ∈ Finset.univ.erase i, (env.qMatrix i j / totalEventRate env i) * g (Sum.inl j)) +
      (env.alpha i / totalEventRate env i) * ∫ z, g (Sum.inr z) ∂(env.jumpDist i) := by
  have : IsProbabilityMeasure (env.jumpDist i) := env.isProb_jumpDist i
  have hrate := totalEventRate_pos env i
  have hg_int : ∀ {ν : Measure (Sum E ℝ)}, IsFiniteMeasure ν → Integrable g ν := fun {ν} _ ↦
    Integrable.of_bound hg_meas.aestronglyMeasurable M (Eventually.of_forall hg_bdd)
  let term : E → Measure (Sum E ℝ) := fun j ↦
    ENNReal.ofReal (env.qMatrix i j / totalEventRate env i) • Measure.dirac (Sum.inl j)
  have hfin : ∀ s : Finset E, IsFiniteMeasure (∑ j ∈ s, term j) := fun s ↦
    ⟨by
      rw [finset_sum_measure_apply]
      exact ENNReal.sum_lt_top.mpr fun j _ ↦ by simp [term]⟩
  have hfin_jmp : IsFiniteMeasure
      (ENNReal.ofReal (env.alpha i / totalEventRate env i) •
        (env.jumpDist i).map (Sum.inr : ℝ → Sum E ℝ)) :=
    ⟨by simp⟩
  rw [markMeasure_def, integral_add_measure (hg_int (hfin _)) (hg_int hfin_jmp)]
  have hsum_int : ∀ s : Finset E, s ⊆ Finset.univ.erase i →
      ∫ m, g m ∂(∑ j ∈ s, term j) =
        ∑ j ∈ s, (env.qMatrix i j / totalEventRate env i) * g (Sum.inl j) := by
    intro s hs; induction s using Finset.induction_on with
    | empty => simp
    | @insert k s hk ih =>
      have hterm_fin : IsFiniteMeasure (term k) := ⟨by simp [term]⟩
      rw [Finset.sum_insert hk, integral_add_measure (hg_int hterm_fin) (hg_int (hfin s)),
        ih ((Finset.subset_insert k s).trans hs), Finset.sum_insert hk]
      have hq := env.isMarkovGenerator.offDiag
        (Finset.ne_of_mem_erase (hs (Finset.mem_insert_self k s))).symm
      dsimp only [term]
      rw [integral_smul_measure, ENNReal.toReal_ofReal (div_nonneg hq hrate.le),
        smul_eq_mul, integral_dirac' g (Sum.inl k) hg_meas.stronglyMeasurable]
  rw [hsum_int _ Finset.Subset.rfl, integral_smul_measure,
    ENNReal.toReal_ofReal (div_nonneg (env.alpha_pos i).le hrate.le), smul_eq_mul,
    integral_map measurable_inr.aemeasurable hg_meas.aestronglyMeasurable]

/-- Joint probability law of one inter-event step `(wait, mark)` indexed over regimes `E`. -/
def stepLaw (env : RegimeEnv E) [MeasurableSpace E] : Measure ((E → ℝ) × (E → Sum E ℝ)) :=
  (Measure.pi fun i ↦ ProbabilityTheory.expMeasure (totalEventRate env i)).prod
    (Measure.pi fun i ↦ markMeasure env i)

/-- Definitional equation for `stepLaw`. -/
theorem stepLaw_def (env : RegimeEnv E) [MeasurableSpace E] :
    stepLaw env =
      (Measure.pi fun i ↦ ProbabilityTheory.expMeasure (totalEventRate env i)).prod
        (Measure.pi fun i ↦ markMeasure env i) := by rfl

/-- `stepLaw env` is a probability measure. -/
theorem isProbabilityMeasure_stepLaw (env : RegimeEnv E) [MeasurableSpace E] :
    IsProbabilityMeasure (stepLaw env) := by
  have : ∀ i, IsProbabilityMeasure (ProbabilityTheory.expMeasure (totalEventRate env i)) :=
    fun i ↦ isProbabilityMeasure_expMeasure (totalEventRate_pos env i)
  have : ∀ i, IsProbabilityMeasure (markMeasure env i) :=
    fun i ↦ isProbabilityMeasure_markMeasure env i
  rw [stepLaw_def]; infer_instance

end RegimeEnvAPI

/-! ### 2. Shift Identities and Measurability for Affine Diffusion -/

/-- Shifted path increment `s ↦ w (t₀ + s) - w t₀`. -/
def shiftW (t₀ : ℝ≥0) (w : ℝ≥0 → ℝ) (s : ℝ≥0) : ℝ := w (t₀ + s) - w t₀

/-- Definitional equation for `shiftW`. -/
theorem shiftW_def (t₀ : ℝ≥0) (w : ℝ≥0 → ℝ) :
    shiftW t₀ w = fun s ↦ w (t₀ + s) - w t₀ := by rfl

@[simp]
theorem shiftW_apply (t₀ : ℝ≥0) (w : ℝ≥0 → ℝ) (s : ℝ≥0) :
    shiftW t₀ w s = w (t₀ + s) - w t₀ := by rfl

/-- Shifting by `0` leaves any path starting at `0` unchanged. -/
theorem shiftW_zero_left {w : ℝ≥0 → ℝ} (hw : w 0 = 0) : shiftW 0 w = w := by
  ext s; simp [shiftW_apply, hw]

/-- Composition law for nested time shifts `shiftW`. -/
theorem shiftW_add (t₁ t₂ : ℝ≥0) (w : ℝ≥0 → ℝ) :
    shiftW t₂ (shiftW t₁ w) = shiftW (t₁ + t₂) w := by
  ext s; simp only [shiftW_apply, add_assoc]; ring

/-- Multiplicative cocycle property of `affineExpFactorPath` under time shifts. -/
theorem affineExpFactorPath_add_shift (a σ : ℝ) (w : ℝ≥0 → ℝ) (t₀ s : ℝ≥0) :
    affineExpFactorPath a σ w (t₀ + s) =
      affineExpFactorPath a σ w t₀ * affineExpFactorPath a σ (shiftW t₀ w) s := by
  simp only [affineExpFactorPath_apply, shiftW_apply, NNReal.coe_add, ← Real.exp_add]
  congr 1; ring

/-- Difference between two affine diffusion trajectories starting at `u'` and `u`. -/
theorem affineDiffusionPath_sub (a c σ u' u : ℝ) (w : ℝ≥0 → ℝ) (t : ℝ≥0) :
    affineDiffusionPath a c σ u' w t - affineDiffusionPath a c σ u w t =
      (u' - u) * affineExpFactorPath a σ w t := by
  simp only [affineDiffusionPath_apply]; ring

/-- Monotonicity of `affineDiffusionPath` in the initial capital `u`. -/
theorem affineDiffusionPath_mono_u (a c σ : ℝ) {u u' : ℝ} (hu : u ≤ u') (w : ℝ≥0 → ℝ)
    (t : ℝ≥0) :
    affineDiffusionPath a c σ u w t ≤ affineDiffusionPath a c σ u' w t := by
  have hdiff := mul_nonneg (sub_nonneg.mpr hu) (affineExpFactorPath_pos a σ w t).le
  linarith [affineDiffusionPath_sub a c σ u' u w t]

/-- Flow semigroup property of `affineDiffusionPath` under time shifts. -/
theorem affineDiffusionPath_add_shift (a c σ u : ℝ) {w : ℝ≥0 → ℝ} (hw : Continuous w)
    (t₀ s : ℝ≥0) :
    affineDiffusionPath a c σ u w (t₀ + s) =
      affineDiffusionPath a c σ (affineDiffusionPath a c σ u w t₀) (shiftW t₀ w) s := by
  have hcont : Continuous (fun r : ℝ ↦ (affineExpFactorPath a σ w r.toNNReal)⁻¹) :=
    Continuous.inv₀ ((continuous_affineExpFactorPath a σ hw).comp continuous_real_toNNReal)
      fun r ↦ (affineExpFactorPath_pos a σ w r.toNNReal).ne'
  have hsplit : ∫ r in (0 : ℝ)..((t₀ + s : ℝ≥0) : ℝ), (affineExpFactorPath a σ w r.toNNReal)⁻¹ =
      (∫ r in (0 : ℝ)..(t₀ : ℝ), (affineExpFactorPath a σ w r.toNNReal)⁻¹) +
      ∫ r in (t₀ : ℝ)..((t₀ : ℝ) + (s : ℝ)), (affineExpFactorPath a σ w r.toNNReal)⁻¹ := by
    rw [NNReal.coe_add]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
  have hcomp : ∫ r in (t₀ : ℝ)..((t₀ : ℝ) + (s : ℝ)),
      (affineExpFactorPath a σ w r.toNNReal)⁻¹ =
      (affineExpFactorPath a σ w t₀)⁻¹ *
        ∫ r in (0 : ℝ)..(s : ℝ), (affineExpFactorPath a σ (shiftW t₀ w) r.toNNReal)⁻¹ := by
    have hshift : ∫ r in (t₀ : ℝ)..((t₀ : ℝ) + (s : ℝ)),
        (affineExpFactorPath a σ w r.toNNReal)⁻¹ =
        ∫ r in (0 : ℝ)..(s : ℝ), (affineExpFactorPath a σ w ((t₀ : ℝ) + r).toNNReal)⁻¹ := by
      simpa [zero_add] using (intervalIntegral.integral_comp_add_left
        (fun r ↦ (affineExpFactorPath a σ w r.toNNReal)⁻¹) (t₀ : ℝ) (a := 0) (b := (s : ℝ))).symm
    rw [hshift, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [Set.uIcc_of_le s.coe_nonneg] at hr
    rw [Real.toNNReal_add t₀.coe_nonneg hr.1, Real.toNNReal_coe,
      affineExpFactorPath_add_shift, mul_inv]
  have hid := mul_inv_cancel₀ (affineExpFactorPath_pos a σ w t₀).ne'
  rw [affineDiffusionPath_apply, affineDiffusionPath_apply, affineDiffusionPath_apply,
    affineExpFactorPath_add_shift, hsplit, hcomp]
  linear_combination (affineExpFactorPath a σ (shiftW t₀ w) s *
    c * ∫ r in (0 : ℝ)..(s : ℝ), (affineExpFactorPath a σ (shiftW t₀ w) r.toNNReal)⁻¹) * hid

/-- Agreement of `affineDiffusionPath` on a stopped driving path `pathStop s γ` up to time `s`. -/
theorem affineDiffusionPath_pathStop_eq (a c σ u : ℝ) (γ : C(ℝ≥0, ℝ)) {s t : ℝ≥0}
    (hts : t ≤ s) :
    affineDiffusionPath a c σ u (pathStop s γ) t = affineDiffusionPath a c σ u γ t := by
  simp only [affineDiffusionPath_apply, affineExpFactorPath_apply, pathStop_apply,
    min_eq_left hts]
  congr 3; refine intervalIntegral.integral_congr fun r hr ↦ ?_
  rw [Set.uIcc_of_le t.coe_nonneg] at hr
  simp [min_eq_left (Real.toNNReal_le_iff_le_coe.mpr (hr.2.trans (NNReal.coe_le_coe.mpr hts)))]

/-- Map sending each sample `ω` to its continuous sample path `C(ℝ≥0, ℝ)`. -/
def continuousPath {Ω : Type*} {W : ℝ≥0 → Ω → ℝ} (hcont : ∀ ω, Continuous (W · ω))
    (ω : Ω) : C(ℝ≥0, ℝ) :=
  ⟨fun t ↦ W t ω, hcont ω⟩

/-- Definitional equation for `continuousPath`. -/
theorem continuousPath_def {Ω : Type*} {W : ℝ≥0 → Ω → ℝ} (hcont : ∀ ω, Continuous (W · ω)) :
    continuousPath hcont = fun ω ↦ ⟨fun t ↦ W t ω, hcont ω⟩ := by rfl

@[simp]
theorem continuousPath_apply {Ω : Type*} {W : ℝ≥0 → Ω → ℝ} (hcont : ∀ ω, Continuous (W · ω))
    (ω : Ω) (t : ℝ≥0) : continuousPath hcont ω t = W t ω := by rfl

/-- Measurability of `continuousPath` when coordinate evaluations `W t` are measurable. -/
theorem measurable_continuousPath {Ω : Type*} [MeasurableSpace Ω] {W : ℝ≥0 → Ω → ℝ}
    (hW_meas : ∀ t, Measurable (W t)) (hcont : ∀ ω, Continuous (W · ω)) :
    Measurable (continuousPath hcont) :=
  (ContinuousMap.measurable_iff_eval_of_dense dense_univ).mpr fun t _ ↦ hW_meas t

/-- Measurability of `affineKillingTime` from measurable coordinates and continuous paths. -/
theorem measurable_affineKillingTime {Ω : Type*} [MeasurableSpace Ω] (a c σ u : ℝ)
    {W : ℝ≥0 → Ω → ℝ} (hW_meas : ∀ t, Measurable (W t)) (hcont : ∀ ω, Continuous (W · ω)) :
    Measurable (affineKillingTime a c σ u W) := by
  let pathKilling : C(ℝ≥0, ℝ) → WithTop ℝ≥0 :=
    levelPassageTime (fun t (γ : C(ℝ≥0, ℝ)) ↦ -affineDiffusionPath a c σ u (fun s ↦ γ s) t) 0
  have hev : Continuous (fun p : C(ℝ≥0, ℝ) × ℝ ↦ p.1 p.2.toNNReal) :=
    continuous_eval.comp (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd))
  have hH : Measurable (Function.uncurry fun (γ : C(ℝ≥0, ℝ)) (s : ℝ) ↦
      (affineExpFactorPath a σ (fun t ↦ γ t) s.toNNReal)⁻¹) := by
    have hEq : (Function.uncurry fun (γ : C(ℝ≥0, ℝ)) (s : ℝ) ↦
        (affineExpFactorPath a σ (fun t ↦ γ t) s.toNNReal)⁻¹) = fun p : C(ℝ≥0, ℝ) × ℝ ↦
        (Real.exp ((a - σ ^ 2 / 2) * (p.2.toNNReal : ℝ) + σ * p.1 p.2.toNNReal))⁻¹ := by
      ext ⟨γ, s⟩; simp only [Function.uncurry_apply_pair, affineExpFactorPath_apply]
    rw [hEq]
    exact Continuous.measurable (Continuous.inv₀ (Real.continuous_exp.comp
      ((continuous_const.mul (NNReal.continuous_coe.comp (continuous_real_toNNReal.comp
        continuous_snd))).add (continuous_const.mul hev))) fun _ ↦ (Real.exp_pos _).ne')
  have hY : ∀ t : ℝ≥0, Measurable (fun γ : C(ℝ≥0, ℝ) ↦
      affineDiffusionPath a c σ u (fun s ↦ γ s) t) := fun t ↦ by
    simp only [affineDiffusionPath_apply]
    have hE : Measurable (fun γ : C(ℝ≥0, ℝ) ↦ affineExpFactorPath a σ (fun s ↦ γ s) t) := by
      simp only [affineExpFactorPath_apply]
      exact Real.continuous_exp.measurable.comp
        (measurable_const.add (measurable_const.mul (ContinuousMap.measurable_eval t)))
    exact hE.mul (measurable_const.add (measurable_const.mul
      (measurable_intervalIntegral_zero measurable_const (fun _ ↦ t.coe_nonneg) hH)))
  have hkp : Measurable pathKilling :=
    measurable_levelPassageTime (fun t ↦ (hY t).neg)
      (fun γ ↦ (continuous_affineDiffusionPath a c σ u γ.continuous).neg) 0
  have heq : affineKillingTime a c σ u W = pathKilling ∘ continuousPath hcont := by
    ext ω; classical
    simp only [Function.comp_apply, affineKillingTime_apply, pathKilling, levelPassageTime_def,
      hittingAfter_def, mem_Iic, mem_Ici, neg_nonneg, continuousPath_apply]
  rw [heq]
  exact hkp.comp (measurable_continuousPath hW_meas hcont)

end Papers.arxiv_2608_06565
