module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuyuan Wang, Donglin Han, Michael Y. Li,
   "MCMC Methods for Parameter Inference in Structurally Nonidentifiable Models",
   arXiv:2607.13243 (v1), https://arxiv.org/abs/2607.13243. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2607_13243.Identifiability

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import TauCeti.Analysis.InnerProductSpace.NormDet
import TauCeti.Probability.Density

/-!
# Marginal Importance-Sampling Estimator and Direct Level-Set Sampling

Formalizes the unnormalized marginal posterior density `\tilde{\pi}_{\mathcal{C}}(\boldsymbol{c})`,
proposal measures `levelSetProposalMeasure`, the Monte Carlo importance-sampling estimator
`\widehat{\tilde{\pi}}_{\mathcal{C}}(\boldsymbol{c}, U)` (`\label{lem:3.1}`, `\eqref{eq:est}`),
and its specialization to direct uniform sampling on the level-set manifold `\mathcal{M}_c`.

## Main declarations
- `Papers.arxiv_2607_13243.unnormalizedMarginal`: unnormalized marginal posterior density on
  `\mathcal{M}_{\boldsymbol{c}} \cap \Theta`.
- `Papers.arxiv_2607_13243.levelSetProposalMeasure`: proposal measure on
  `\mathcal{M}_{\boldsymbol{c}} \cap \Theta` induced by a density `q_c` with respect to Hausdorff
  measure `\mathcal{H}^{d-q}`.
- `Papers.arxiv_2607_13243.pseudoMarginalEst`,
  `Papers.arxiv_2607_13243.lintegral_pseudoMarginalEst_eq`,
  `Papers.arxiv_2607_13243.pseudoMarginalEst_unbiased`: importance-sampling marginal estimator
  and unbiasedness (`\label{lem:3.1}`, `\eqref{eq:est}`).
- `Papers.arxiv_2607_13243.uniformLevelSetDensity`,
  `Papers.arxiv_2607_13243.uniformLevelSet_pseudoMarginalEst_eq`,
  `Papers.arxiv_2607_13243.uniformLevelSet_pseudoMarginalEst_unbiased`: direct uniform sampling
  specialization.

## Source correspondence
- `Journal_of_Computational_and_Graphical_Statistics_template.tex`:
  Section 3.2 intro (`\label{lem:3.1}`, `\eqref{eq:est}`, L869–931) and Section 3.2.1
  (`\label{sec:3.2}`, L1016–1036).
-/

public section

noncomputable section

open MeasureTheory Measure Set Filter Function
open scoped ENNReal Topology ContDiff

namespace Papers.arxiv_2607_13243

/-! ### Marginal Importance-Sampling Estimator and Direct Uniform Sampling -/

section PseudoMarginalEstimator

/-- Unnormalized marginal posterior density `\tilde{\pi}_{\mathcal{C}}(\boldsymbol{c})` on the
identifiable parameter level set. -/
def unnormalizedMarginal {d q : ℕ} (ξ : RationalCombinationMap d q)
    (πtilde : EuclideanSpace ℝ (Fin d) → ℝ) (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin q)) : ℝ :=
  marginalPosteriorDensity ξ.eval πtilde Θ c

theorem unnormalizedMarginal_def {d q : ℕ} (ξ : RationalCombinationMap d q)
    (πtilde : EuclideanSpace ℝ (Fin d) → ℝ) (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin q)) :
    unnormalizedMarginal ξ πtilde Θ c = marginalPosteriorDensity ξ.eval πtilde Θ c := (rfl)

@[simp, grind =]
theorem unnormalizedMarginal_apply {d q : ℕ} (ξ : RationalCombinationMap d q)
    (πtilde : EuclideanSpace ℝ (Fin d) → ℝ) (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin q)) :
    unnormalizedMarginal ξ πtilde Θ c =
      ∫ θ in identifiableLevelSet ξ Θ c, πtilde θ / coareaJacobian ξ.eval θ ∂μHE[d - q] := by
  simp [unnormalizedMarginal_def, marginalPosteriorDensity_def, identifiableLevelSet_def]; rfl

/-- Proposal measure on the level set induced by a density `q_c` with respect to Hausdorff measure.
-/
def levelSetProposalMeasure {d q : ℕ} (ξ : RationalCombinationMap d q)
    (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (qDens : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin q)) : Measure (EuclideanSpace ℝ (Fin d)) :=
  ((μHE[d - q]).restrict (identifiableLevelSet ξ Θ c)).withDensity
    fun θ ↦ ENNReal.ofReal (qDens c θ)

theorem levelSetProposalMeasure_def {d q : ℕ} (ξ : RationalCombinationMap d q)
    (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (qDens : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin q)) :
    levelSetProposalMeasure ξ Θ qDens c =
      ((μHE[d - q]).restrict (identifiableLevelSet ξ Θ c)).withDensity
        fun θ ↦ ENNReal.ofReal (qDens c θ) := (rfl)

@[simp, grind =]
theorem levelSetProposalMeasure_apply {d q : ℕ} (ξ : RationalCombinationMap d q)
    (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (qDens : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin q)) {s : Set (EuclideanSpace ℝ (Fin d))}
    (hs : MeasurableSet s) :
    levelSetProposalMeasure ξ Θ qDens c s =
      ∫⁻ θ in s, ENNReal.ofReal (qDens c θ)
        ∂((μHE[d - q]).restrict (identifiableLevelSet ξ Θ c)) := by
  rw [levelSetProposalMeasure_def, withDensity_apply _ hs]

/-- A density integrating to `1` in `ℝ≥0∞` on the level set defines a probability measure. -/
theorem isProbabilityMeasure_levelSetProposalMeasure_of_lintegral {d q : ℕ}
    (ξ : RationalCombinationMap d q) (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (qDens : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin q))
    (h1 : ∫⁻ θ in identifiableLevelSet ξ Θ c, ENNReal.ofReal (qDens c θ) ∂μHE[d - q] = 1) :
    IsProbabilityMeasure (levelSetProposalMeasure ξ Θ qDens c) :=
  ⟨by
    rw [levelSetProposalMeasure_apply ξ Θ qDens c MeasurableSet.univ, setLIntegral_univ]
    exact h1⟩

/-- A nonnegative integrable density integrating to `1` on the level set defines a probability
measure. -/
theorem isProbabilityMeasure_levelSetProposalMeasure {d q : ℕ}
    (ξ : RationalCombinationMap d q) (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (qDens : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin q))
    (hq_nn : ∀ᵐ θ ∂((μHE[d - q]).restrict (identifiableLevelSet ξ Θ c)), 0 ≤ qDens c θ)
    (hq_int : IntegrableOn (qDens c) (identifiableLevelSet ξ Θ c) μHE[d - q])
    (hq_one : ∫ θ in identifiableLevelSet ξ Θ c, qDens c θ ∂μHE[d - q] = 1) :
    IsProbabilityMeasure (levelSetProposalMeasure ξ Θ qDens c) := by
  refine isProbabilityMeasure_levelSetProposalMeasure_of_lintegral ξ Θ qDens c ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hq_int hq_nn, hq_one, ENNReal.ofReal_one]

/-- Monte Carlo importance-sampling estimator
`\widehat{\tilde{\pi}}_{\mathcal{C}}(\boldsymbol{c}, U)` (`\eqref{eq:est}`). -/
def pseudoMarginalEst {d q N : ℕ} (ξ : RationalCombinationMap d q)
    (πtilde : EuclideanSpace ℝ (Fin d) → ℝ)
    (qDens : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin q)) (U : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, πtilde (U i) / (coareaJacobian ξ.eval (U i) * qDens c (U i))

theorem pseudoMarginalEst_def {d q N : ℕ} (ξ : RationalCombinationMap d q)
    (πtilde : EuclideanSpace ℝ (Fin d) → ℝ)
    (qDens : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin q)) (U : Fin N → EuclideanSpace ℝ (Fin d)) :
    pseudoMarginalEst ξ πtilde qDens c U =
      (N : ℝ)⁻¹ * ∑ i : Fin N,
        πtilde (U i) / (coareaJacobian ξ.eval (U i) * qDens c (U i)) := (rfl)

@[simp, grind =]
theorem pseudoMarginalEst_apply {d q N : ℕ} (ξ : RationalCombinationMap d q)
    (πtilde : EuclideanSpace ℝ (Fin d) → ℝ)
    (qDens : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin q)) (U : Fin N → EuclideanSpace ℝ (Fin d)) :
    pseudoMarginalEst ξ πtilde qDens c U =
      (N : ℝ)⁻¹ * ∑ i : Fin N,
        πtilde (U i) / (coareaJacobian ξ.eval (U i) * qDens c (U i)) := (rfl)

/-- Extended nonnegative unbiasedness identity for the importance-sampling estimator on the level
set. -/
theorem lintegral_pseudoMarginalEst_eq {d q N : ℕ} [NeZero N]
    (ξ : RationalCombinationMap d q) (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (w : EuclideanSpace ℝ (Fin d) → ℝ≥0∞)
    (qDens : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin q))
    (hprob : IsProbabilityMeasure (levelSetProposalMeasure ξ Θ qDens c))
    (hw_meas : AEMeasurable w ((μHE[d - q]).restrict (identifiableLevelSet ξ Θ c)))
    (hq_meas : AEMeasurable (qDens c) ((μHE[d - q]).restrict (identifiableLevelSet ξ Θ c)))
    (hq_pos : ∀ᵐ θ ∂((μHE[d - q]).restrict (identifiableLevelSet ξ Θ c)),
      w θ ≠ 0 → 0 < qDens c θ) :
    ∫⁻ U : Fin N → EuclideanSpace ℝ (Fin d),
        (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, w (U i) /
          (ENNReal.ofReal (coareaJacobian ξ.eval (U i)) * ENNReal.ofReal (qDens c (U i)))
        ∂(Measure.pi fun _ : Fin N ↦ levelSetProposalMeasure ξ Θ qDens c) =
      ∫⁻ θ in identifiableLevelSet ξ Θ c,
        w θ / ENNReal.ofReal (coareaJacobian ξ.eval θ) ∂μHE[d - q] := by
  let μc := levelSetProposalMeasure ξ Θ qDens c
  have : IsProbabilityMeasure μc := hprob
  let ν := (μHE[d - q]).restrict (identifiableLevelSet ξ Θ c)
  have hJ_meas : Measurable fun θ ↦ ENNReal.ofReal (coareaJacobian ξ.eval θ) :=
    ENNReal.measurable_ofReal.comp (ContinuousLinearMap.continuous_normDet.measurable.comp
      (ContinuousLinearMap.adjoint.continuous.measurable.comp (measurable_fderiv ℝ ξ.eval)))
  let g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun θ ↦
    w θ / (ENNReal.ofReal (coareaJacobian ξ.eval θ) * ENNReal.ofReal (qDens c θ))
  have hg_ν : AEMeasurable g ν := hw_meas.div (hJ_meas.aemeasurable.mul hq_meas.ennreal_ofReal)
  have hg_μc : AEMeasurable g μc := hg_ν.mono_ac (withDensity_absolutelyContinuous _ _)
  have hsum_ae : ∀ i : Fin N, AEMeasurable (fun U : Fin N → EuclideanSpace ℝ (Fin d) ↦ g (U i))
      (Measure.pi fun _ : Fin N ↦ μc) := fun i ↦
    hg_μc.comp_quasiMeasurePreserving
      (measurePreserving_eval (fun _ : Fin N ↦ μc) i).quasiMeasurePreserving
  have hterm : ∀ i : Fin N,
      ∫⁻ U : Fin N → EuclideanSpace ℝ (Fin d), g (U i) ∂(Measure.pi fun _ : Fin N ↦ μc) =
        ∫⁻ θ, g θ ∂μc := fun i ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin N ↦ μc) i
    rcases hg_μc with ⟨g', hg'm, hg'ae⟩
    change (∫⁻ U, (g ∘ eval i) U ∂(Measure.pi fun _ : Fin N ↦ μc)) = ∫⁻ θ, g θ ∂μc
    rw [lintegral_congr_ae (hmp.quasiMeasurePreserving.ae_eq_comp hg'ae),
      lintegral_congr_ae hg'ae]
    conv_rhs => rw [← hmp.map_eq]
    exact (lintegral_map hg'm (measurable_pi_apply i)).symm
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (NeZero.ne N)))]
  have hfin_sum :
      ∫⁻ U : Fin N → EuclideanSpace ℝ (Fin d), ∑ i : Fin N, g (U i)
          ∂(Measure.pi fun _ : Fin N ↦ μc) =
        ∑ i : Fin N, ∫⁻ U : Fin N → EuclideanSpace ℝ (Fin d), g (U i)
          ∂(Measure.pi fun _ : Fin N ↦ μc) := by
    induction (Finset.univ : Finset (Fin N)) using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [lintegral_add_left' (hsum_ae a), ih]
  rw [hfin_sum]; simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (NeZero.ne N)) (ENNReal.natCast_ne_top N),
    one_mul]
  dsimp only [μc]
  rw [levelSetProposalMeasure_def,
    lintegral_withDensity_eq_lintegral_mul₀ hq_meas.ennreal_ofReal hg_ν]
  refine lintegral_congr_ae (hq_pos.mono fun θ hθ ↦ ?_)
  simp only [Pi.mul_apply, g]
  by_cases hw0 : w θ = 0
  · simp [hw0]
  · have hq_ne0 : ENNReal.ofReal (qDens c θ) ≠ 0 := (ENNReal.ofReal_pos.mpr (hθ hw0)).ne'
    rw [ENNReal.div_eq_inv_mul,
      ENNReal.mul_inv (Or.inr ENNReal.ofReal_ne_top) (Or.inl ENNReal.ofReal_ne_top),
      mul_assoc (ENNReal.ofReal (coareaJacobian ξ.eval θ))⁻¹,
      mul_left_comm (ENNReal.ofReal (qDens c θ)), ← mul_assoc (ENNReal.ofReal (qDens c θ)),
      ENNReal.mul_inv_cancel hq_ne0 ENNReal.ofReal_ne_top, one_mul, ← ENNReal.div_eq_inv_mul]

/-- Unbiasedness of the pseudo-marginal importance-sampling estimator. -/
theorem pseudoMarginalEst_unbiased {d q N : ℕ} [NeZero N]
    (ξ : RationalCombinationMap d q) (πtilde : EuclideanSpace ℝ (Fin d) → ℝ)
    (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (qDens : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin q))
    (hprob : IsProbabilityMeasure (levelSetProposalMeasure ξ Θ qDens c))
    (hq_meas : AEMeasurable (qDens c) ((μHE[d - q]).restrict (identifiableLevelSet ξ Θ c)))
    (hq_nn : 0 ≤ᵐ[(μHE[d - q]).restrict (identifiableLevelSet ξ Θ c)] qDens c)
    (hq_pos : ∀ᵐ θ ∂((μHE[d - q]).restrict (identifiableLevelSet ξ Θ c)),
      πtilde θ ≠ 0 → qDens c θ ≠ 0)
    (hint : IntegrableOn (fun θ ↦ πtilde θ / coareaJacobian ξ.eval θ)
      (identifiableLevelSet ξ Θ c) μHE[d - q]) :
    ∫ U : Fin N → EuclideanSpace ℝ (Fin d), pseudoMarginalEst ξ πtilde qDens c U
        ∂(Measure.pi fun _ : Fin N ↦ levelSetProposalMeasure ξ Θ qDens c) =
      unnormalizedMarginal ξ πtilde Θ c := by
  let μc := levelSetProposalMeasure ξ Θ qDens c
  have : IsProbabilityMeasure μc := hprob
  let ν := (μHE[d - q]).restrict (identifiableLevelSet ξ Θ c)
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun θ ↦ πtilde θ / (coareaJacobian ξ.eval θ * qDens c θ)
  have hprod_ae :
      (fun θ ↦ qDens c θ • g θ) =ᵐ[ν] fun θ ↦ πtilde θ / coareaJacobian ξ.eval θ := by
    filter_upwards [hq_pos] with θ hθ
    by_cases hπ : πtilde θ = 0
    · simp [g, hπ]
    · simp only [g, smul_eq_mul]
      rw [mul_div_assoc', mul_comm (qDens c θ) _, mul_div_mul_right _ _ (hθ hπ)]
  have hg_int_μc : Integrable g μc := by
    dsimp only [μc]
    rw [levelSetProposalMeasure_def,
      TauCeti.Probability.integrable_withDensity_ofReal_iff hq_meas hq_nn]
    exact hint.congr_fun_ae hprod_ae.symm
  have hg_int_eq : ∫ θ, g θ ∂μc = unnormalizedMarginal ξ πtilde Θ c := by
    dsimp only [μc]
    rw [levelSetProposalMeasure_def,
      TauCeti.Probability.integral_withDensity_ofReal hq_meas hq_nn,
      integral_congr_ae hprod_ae, unnormalizedMarginal_apply]
  have hmp_int : ∀ i : Fin N, Integrable (fun U : Fin N → EuclideanSpace ℝ (Fin d) ↦ g (U i))
      (Measure.pi fun _ : Fin N ↦ μc) := fun i ↦
    ((measurePreserving_eval (fun _ : Fin N ↦ μc) i).integrable_comp
      hg_int_μc.aestronglyMeasurable).mpr hg_int_μc
  have hmp_eq : ∀ i : Fin N,
      ∫ U : Fin N → EuclideanSpace ℝ (Fin d), g (U i) ∂(Measure.pi fun _ : Fin N ↦ μc) =
        ∫ θ, g θ ∂μc := fun i ↦ by
    conv_rhs => rw [← (measurePreserving_eval (fun _ : Fin N ↦ μc) i).map_eq]
    refine (integral_map (measurable_pi_apply i).aemeasurable ?_).symm
    rw [(measurePreserving_eval (fun _ : Fin N ↦ μc) i).map_eq]
    exact hg_int_μc.aestronglyMeasurable
  simp_rw [pseudoMarginalEst_apply]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hmp_int i]
  simp_rw [hmp_eq, hg_int_eq]
  simp [Nat.cast_ne_zero.mpr (NeZero.ne N)]

/-- Uniform proposal density `q_c(θ) = Vol(M_c ∩ Θ)⁻¹` on the level set. -/
def uniformLevelSetDensity {d q : ℕ} (ξ : RationalCombinationMap d q)
    (Θ : Set (EuclideanSpace ℝ (Fin d))) (c : EuclideanSpace ℝ (Fin q))
    (_ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ((μHE[d - q]).real (identifiableLevelSet ξ Θ c))⁻¹

theorem uniformLevelSetDensity_def {d q : ℕ} (ξ : RationalCombinationMap d q)
    (Θ : Set (EuclideanSpace ℝ (Fin d))) (c : EuclideanSpace ℝ (Fin q))
    (θ : EuclideanSpace ℝ (Fin d)) :
    uniformLevelSetDensity ξ Θ c θ = ((μHE[d - q]).real (identifiableLevelSet ξ Θ c))⁻¹ := (rfl)

@[simp, grind =]
theorem uniformLevelSetDensity_apply {d q : ℕ} (ξ : RationalCombinationMap d q)
    (Θ : Set (EuclideanSpace ℝ (Fin d))) (c : EuclideanSpace ℝ (Fin q))
    (θ : EuclideanSpace ℝ (Fin d)) :
    uniformLevelSetDensity ξ Θ c θ = ((μHE[d - q]).real (identifiableLevelSet ξ Θ c))⁻¹ := (rfl)

/-- When `0 < Vol(M_c ∩ Θ) < ∞`, the uniform density defines a probability measure on `M_c`. -/
theorem isProbabilityMeasure_levelSetProposalMeasure_uniform {d q : ℕ}
    (ξ : RationalCombinationMap d q) (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin q)) (hpos : 0 < μHE[d - q] (identifiableLevelSet ξ Θ c))
    (hfin : μHE[d - q] (identifiableLevelSet ξ Θ c) < ⊤) :
    IsProbabilityMeasure (levelSetProposalMeasure ξ Θ (uniformLevelSetDensity ξ Θ) c) := by
  refine isProbabilityMeasure_levelSetProposalMeasure_of_lintegral ξ Θ
    (uniformLevelSetDensity ξ Θ) c ?_
  have hreal_pos : 0 < (μHE[d - q]).real (identifiableLevelSet ξ Θ c) :=
    ENNReal.toReal_pos hpos.ne' hfin.ne
  simp_rw [uniformLevelSetDensity_apply]
  rw [setLIntegral_const, ← ENNReal.ofReal_toReal hfin.ne, ← Measure.real_def,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hreal_pos.le), inv_mul_cancel₀ hreal_pos.ne',
    ENNReal.ofReal_one]

/-- Specialization of the pseudo-marginal estimator to direct uniform sampling.
-/
theorem uniformLevelSet_pseudoMarginalEst_eq {d q N : ℕ} (ξ : RationalCombinationMap d q)
    (πtilde : EuclideanSpace ℝ (Fin d) → ℝ) (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin q)) (U : Fin N → EuclideanSpace ℝ (Fin d)) :
    pseudoMarginalEst ξ πtilde (uniformLevelSetDensity ξ Θ) c U =
      ((μHE[d - q]).real (identifiableLevelSet ξ Θ c) / N) *
        ∑ i : Fin N, πtilde (U i) / coareaJacobian ξ.eval (U i) := by
  simp only [pseudoMarginalEst_apply, uniformLevelSetDensity_apply]
  have hterm : ∀ i : Fin N,
      πtilde (U i) / (coareaJacobian ξ.eval (U i) *
          ((μHE[d - q]).real (identifiableLevelSet ξ Θ c))⁻¹) =
        (μHE[d - q]).real (identifiableLevelSet ξ Θ c) *
          (πtilde (U i) / coareaJacobian ξ.eval (U i)) := fun i ↦ by
    rw [← div_div, div_inv_eq_mul]; ring
  simp_rw [hterm, ← Finset.mul_sum]; ring

/-- Unbiasedness of the direct uniform-sampling pseudo-marginal estimator. -/
theorem uniformLevelSet_pseudoMarginalEst_unbiased {d q N : ℕ} [NeZero N]
    (ξ : RationalCombinationMap d q) (πtilde : EuclideanSpace ℝ (Fin d) → ℝ)
    (Θ : Set (EuclideanSpace ℝ (Fin d))) (c : EuclideanSpace ℝ (Fin q))
    (hpos : 0 < μHE[d - q] (identifiableLevelSet ξ Θ c))
    (hfin : μHE[d - q] (identifiableLevelSet ξ Θ c) < ⊤)
    (hint : IntegrableOn (fun θ ↦ πtilde θ / coareaJacobian ξ.eval θ)
      (identifiableLevelSet ξ Θ c) μHE[d - q]) :
    ∫ U : Fin N → EuclideanSpace ℝ (Fin d),
        pseudoMarginalEst ξ πtilde (uniformLevelSetDensity ξ Θ) c U
        ∂(Measure.pi fun _ : Fin N ↦
          levelSetProposalMeasure ξ Θ (uniformLevelSetDensity ξ Θ) c) =
      unnormalizedMarginal ξ πtilde Θ c := by
  have hprob := isProbabilityMeasure_levelSetProposalMeasure_uniform ξ Θ c hpos hfin
  have hreal_pos : 0 < (μHE[d - q]).real (identifiableLevelSet ξ Θ c) :=
    ENNReal.toReal_pos hpos.ne' hfin.ne
  exact pseudoMarginalEst_unbiased ξ πtilde Θ (uniformLevelSetDensity ξ Θ) c hprob
    aemeasurable_const (Filter.Eventually.of_forall fun _ ↦ inv_nonneg.mpr hreal_pos.le)
    (Filter.Eventually.of_forall fun _ _ ↦ inv_ne_zero hreal_pos.ne') hint

end PseudoMarginalEstimator

end Papers.arxiv_2607_13243
