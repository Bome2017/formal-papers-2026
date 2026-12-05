module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mostafa Haghir Chehreghani, "Persistent
   Gaussian Perturbations Prevent Oversmoothing in Recurrent Graph Neural Networks",
   arXiv:2607.28185 (v1), https://arxiv.org/abs/2607.28185. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.LaplacianRayleigh
public import PaperLib.Probability.MarkovChain.Contractive.SecondMoment
public import Papers.arxiv_2607_28185.Dynamics

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Moment

/-!
# Asymptotic Analysis and Escape from Oversmoothing

This module formalizes Section 5 of *Persistent Gaussian Perturbations Prevent Oversmoothing in
Recurrent Graph Neural Networks* (`arXiv:2607.28185v1`), together with the repaired sharp lower
bounds and coercive strengthenings (non-degenerate `K_3` intended-domain witnesses and formal
`K_2` counterexamples to the unamended `(1 - \alpha^2)^{-1}` factor live in
`Papers.arxiv_2607_28185.Witnesses`; see `README.md#formalization-notes`):

1. **Existence, uniqueness, and geometric ergodicity (Theorem 5.1)**:
   `stationaryProjectedMeasure`, `stationaryProjectedMeasure_invariant`,
   `stationaryProjectedMeasure_unique`, `existsUnique_invariant_projectedDynamicsKernel`,
   `tendsto_projectedNoisyRecurrence_probabilityMeasure`, and
   `tendsto_projectedNoisyRecurrence_wasserstein`.
2. **Stationary second-moment identity (Proposition 5.2)**:
   `stationaryProjected_secondMoment_eq` and `stationaryProjected_secondMoment_matrix_eq`,
   establishing `\mathbb{E}_\mu[\|\bar H\|_F^2] = \mathbb{E}_\mu[\|\Delta(\bar H)\|_F^2] +`
   `\sigma^2 (N - 1) d`.
3. **Contractive variance estimate and persistence of stationary variance
   (Lemma 5.3, Theorem 5.4)**:
   `stationaryProjected_update_secondMoment_le` (`\le \alpha^2 \mathbb{E}_\mu[\|\bar H\|_F^2]`),
   `stationaryProjected_secondMoment_le` (`\le \sigma^2 (N - 1) d / (1 - \alpha^2)`),
   `stationaryProjected_secondMoment_ge` (`\sigma^2 (N - 1) d \le \mathbb{E}_\mu[\|\bar H\|_F^2]`),
   and `stationaryProjected_secondMoment_coercive_ge`
   (`\sigma^2 (N - 1) d / (1 - \beta^2) \le \mathbb{E}_\mu[\|\bar H\|_F^2]` under coercivity
   `\beta ‖\bar H‖_F \le ‖\Delta(\bar H)‖_F`).
4. **Uniform boundedness of transient second moments (Lemma 5.5)**:
   `transient_secondMoment_le`, `transient_secondMoment_deterministic_le`, and
   `bddAbove_transient_secondMoment`.
5. **Main theorem and consensus separation corollary (Theorem 5.6, Corollary 5.7)**:
   `tendsto_expected_dirichletEnergy`, `stationary_dirichletEnergy_ge`,
   `stationary_dirichletEnergy_coercive_ge`, `escape_from_oversmoothing_thm_main`,
   `escape_from_oversmoothing_coercive`, `escape_from_oversmoothing_deterministic`, and
   `corollary_separation_from_consensus`.

## Main declarations

- `Papers.arxiv_2607_28185.stationaryProjectedMeasure`: unique invariant probability measure
  `\mu` in `TauCeti.WassersteinSpace 2 (zeroMeanEuclideanSubspace V d)`.
- `Papers.arxiv_2607_28185.stationaryProjectedMeasure_invariant`,
  `Papers.arxiv_2607_28185.stationaryProjectedMeasure_unique`,
  `Papers.arxiv_2607_28185.tendsto_projectedNoisyRecurrence_probabilityMeasure`, and
  `Papers.arxiv_2607_28185.tendsto_projectedNoisyRecurrence_wasserstein`: ergodicity and
  weak/`W_2` convergence (Theorem 5.1).
- `Papers.arxiv_2607_28185.stationaryProjected_secondMoment_eq`: stationary second-moment
  identity (Proposition 5.2).
- `Papers.arxiv_2607_28185.stationaryProjected_update_secondMoment_le`,
  `Papers.arxiv_2607_28185.stationaryProjected_secondMoment_ge`,
  `Papers.arxiv_2607_28185.stationaryProjected_secondMoment_coercive_ge`, and
  `Papers.arxiv_2607_28185.stationaryProjected_secondMoment_le`: contractive variance bound
  (Lemma 5.3) and sharp two-sided persistence bounds (Theorem 5.4).
- `Papers.arxiv_2607_28185.transient_secondMoment_le` and
  `Papers.arxiv_2607_28185.bddAbove_transient_secondMoment`: uniform boundedness of transient
  second moments (Lemma 5.5).
- `Papers.arxiv_2607_28185.escape_from_oversmoothing_thm_main`,
  `Papers.arxiv_2607_28185.escape_from_oversmoothing_coercive`,
  `Papers.arxiv_2607_28185.escape_from_oversmoothing_deterministic`, and
  `Papers.arxiv_2607_28185.corollary_separation_from_consensus`: main lower bounds on stationary
  Dirichlet energy and escape from oversmoothing (Theorem 5.6 and Corollary 5.7).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2607.28185v1`, Section 5):
- Theorem 5.1: `stationaryProjectedMeasure`, `stationaryProjectedMeasure_invariant`,
  `stationaryProjectedMeasure_unique`, `existsUnique_invariant_projectedDynamicsKernel`,
  `tendsto_projectedNoisyRecurrence_probabilityMeasure`,
  `tendsto_projectedNoisyRecurrence_wasserstein`.
- Remark 5.1: general finite-second-moment extension proved directly in
  `ProbabilityTheory.Kernel.stationaryAdditiveNoiseMeasure`,
  `ProbabilityTheory.Kernel.stationaryAdditiveNoiseMeasure_unique`, and
  `ProbabilityTheory.Kernel.tendsto_additiveNoise_wassersteinSpace` in
  `PaperLib.Probability.MarkovChain.Contractive.Ergodicity`.
- Proposition 5.2: `stationaryProjected_secondMoment_eq`,
  `stationaryProjected_secondMoment_matrix_eq`.
- Lemma 5.3: `stationaryProjected_update_secondMoment_le`.
- Theorem 5.4: `stationaryProjected_secondMoment_ge` (sharp unconditional
  lower bound `\sigma^2 (N - 1) d`), `stationaryProjected_secondMoment_coercive_ge` (coercive
  lower bound `\sigma^2 (N - 1) d / (1 - \beta^2)`), and
  `stationaryProjected_secondMoment_le` (upper bound `\sigma^2 (N - 1) d / (1 - \alpha^2)`).
- Lemma 5.5: `transient_secondMoment_le`,
  `transient_secondMoment_deterministic_le`, `bddAbove_transient_secondMoment`.
- Theorem 5.6 & Corollary 5.7: `tendsto_expected_dirichletEnergy`,
  `stationary_dirichletEnergy_ge`, `stationary_dirichletEnergy_coercive_ge`,
  `escape_from_oversmoothing_thm_main`, `escape_from_oversmoothing_coercive`,
  `escape_from_oversmoothing_deterministic`, `corollary_separation_from_consensus`.

## Formalization notes

See `README.md#formalization-notes` (Theorem 5.4 and Theorem 5.6 inequality direction in
`arXiv:2607.28185v1`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix Matrix.Norms.Frobenius NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2607_28185

private lemma measurable_projRepToEuclidean
    {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} :
    Measurable fun M : Matrix V (Fin d) ℝ ↦
      zeroMeanIsoEuclidean V d (projectedRep V d M) := by
  refine Measurable.subtype_mk ?_
  have hcoord : Measurable fun (M : Matrix V (Fin d) ℝ) (p : V × Fin d) ↦
      (Matrix.centeringProj V * M) p.1 p.2 := by
    simp_rw [Matrix.mul_apply]
    exact measurable_pi_iff.mpr fun p ↦ Finset.measurable_sum Finset.univ fun u _ ↦
      measurable_const.mul ((measurable_pi_apply p.2).comp (measurable_pi_apply u))
  have htoLp : Measurable
      (WithLp.toLp 2 : (V × Fin d → ℝ) → EuclideanSpace ℝ (V × Fin d)) := by
    fun_prop
  exact htoLp.comp hcoord

private lemma coe_wassersteinSpace_mk
    {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X]
    (μ : ProbabilityMeasure X) (hμ : TauCeti.HasFiniteMoment 2 (μ : Measure X)) :
    ((TauCeti.WassersteinSpace.mk μ hμ : ProbabilityMeasure X) : Measure X) = (μ : Measure X) :=
  congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk μ hμ)

private lemma hasFiniteMoment_map_projectedRep_of_integrable
    {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] (PΩ : Measure Ω)
    {X₀ : Ω → Matrix V (Fin d) ℝ} (hX₀ : Measurable X₀)
    (hX₀_sq : Integrable (fun ω ↦ ‖projectedRep V d (X₀ ω)‖ ^ 2) PΩ) :
    TauCeti.HasFiniteMoment 2
      (PΩ.map fun ω ↦ zeroMeanIsoEuclidean V d (projectedRep V d (X₀ ω))) := by
  let Y : Ω → zeroMeanEuclideanSubspace V d :=
    fun ω ↦ zeroMeanIsoEuclidean V d (projectedRep V d (X₀ ω))
  have hY_meas : Measurable Y := measurable_projRepToEuclidean.comp hX₀
  have hY_sq : Integrable (fun ω ↦ ‖Y ω‖ ^ 2) PΩ := by
    refine hX₀_sq.congr (.of_forall fun ω ↦ ?_)
    exact congrArg (· ^ 2) ((zeroMeanIsoEuclidean V d).norm_map (projectedRep V d (X₀ ω))).symm
  have hmem_Y : MemLp Y 2 PΩ :=
    (memLp_two_iff_integrable_sq_norm hY_meas.aestronglyMeasurable).2 hY_sq
  have hmem_id : MemLp id 2 (PΩ.map Y) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hY_meas.aemeasurable).2 hmem_Y
  have hen : MemLp (fun y : zeroMeanEuclideanSubspace V d ↦
      ‖(y : EuclideanSpace ℝ (V × Fin d))‖ₑ) 2 (PΩ.map Y) :=
    hmem_id.eNorm
  exact (TauCeti.hasFiniteMoment_def (p := 2) (ν := PΩ.map Y)).2
    ⟨0, by simpa [edist_dist, dist_zero_left] using hen⟩

private noncomputable def initWassersteinLaw
    {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] (PΩ : Measure Ω) [IsProbabilityMeasure PΩ]
    {X₀ : Ω → Matrix V (Fin d) ℝ} (hX₀ : Measurable X₀)
    (hX₀_sq : Integrable (fun ω ↦ ‖projectedRep V d (X₀ ω)‖ ^ 2) PΩ) :
    TauCeti.WassersteinSpace 2 (zeroMeanEuclideanSubspace V d) :=
  let Hbar0 : Ω → zeroMeanEuclideanSubspace V d :=
    fun ω ↦ zeroMeanIsoEuclidean V d (projectedRep V d (X₀ ω))
  have hHbar0 : Measurable Hbar0 := measurable_projRepToEuclidean.comp hX₀
  have hprob0 : IsProbabilityMeasure (PΩ.map Hbar0) :=
    (Measure.isProbabilityMeasure_map_iff hHbar0.aemeasurable).2 inferInstance
  TauCeti.WassersteinSpace.mk ⟨PΩ.map Hbar0, hprob0⟩
    (hasFiniteMoment_map_projectedRep_of_integrable PΩ hX₀ hX₀_sq)

private lemma coe_initWassersteinLaw
    {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] (PΩ : Measure Ω) [IsProbabilityMeasure PΩ]
    {X₀ : Ω → Matrix V (Fin d) ℝ} (hX₀ : Measurable X₀)
    (hX₀_sq : Integrable (fun ω ↦ ‖projectedRep V d (X₀ ω)‖ ^ 2) PΩ) :
    ((initWassersteinLaw PΩ hX₀ hX₀_sq :
      ProbabilityMeasure (zeroMeanEuclideanSubspace V d)) :
      Measure (zeroMeanEuclideanSubspace V d)) =
      PΩ.map fun ω ↦ zeroMeanIsoEuclidean V d (projectedRep V d (X₀ ω)) :=
  coe_wassersteinSpace_mk _ _

section Ergodicity

variable (V : Type*) [Fintype V] [DecidableEq V] (d : ℕ)
variable (F : Matrix V (Fin d) ℝ → Matrix V (Fin d) ℝ) (hF : Measurable F) (σ : ℝ)
variable {α : ℝ≥0} (hα : α < 1) (hLip : LipschitzWith α (projectedUpdate V d F))

/-- **Theorem 5.1, Invariant Measure**: the unique stationary
distribution `\mu` in `TauCeti.WassersteinSpace 2 (zeroMeanEuclideanSubspace V d)` of the
contractive projected noisy dynamics kernel `projectedDynamicsKernel V d F hF \sigma`. -/
noncomputable def stationaryProjectedMeasure :
    TauCeti.WassersteinSpace 2 (zeroMeanEuclideanSubspace V d) :=
  ProbabilityTheory.Kernel.stationaryAdditiveNoiseMeasure (p := 2) (by norm_num)
    (projectedUpdateEuclidean V d F) (measurable_projectedUpdateEuclidean F hF)
    hα ((lipschitzWith_projectedUpdateEuclidean_iff F α).2 hLip)
    (scaledProjectedNoiseLaw V d σ) (hasFiniteMoment_scaledProjectedNoiseLaw σ)

lemma stationaryProjectedMeasure_def :
    stationaryProjectedMeasure V d F hF σ hα hLip =
      ProbabilityTheory.Kernel.stationaryAdditiveNoiseMeasure (p := 2) (by norm_num)
        (projectedUpdateEuclidean V d F) (measurable_projectedUpdateEuclidean F hF)
        hα ((lipschitzWith_projectedUpdateEuclidean_iff F α).2 hLip)
        (scaledProjectedNoiseLaw V d σ) (hasFiniteMoment_scaledProjectedNoiseLaw σ) := rfl

/-- Invariance of `stationaryProjectedMeasure` under `projectedDynamicsKernel`. -/
theorem stationaryProjectedMeasure_invariant :
    Kernel.Invariant (projectedDynamicsKernel V d F hF σ)
      ((stationaryProjectedMeasure V d F hF σ hα hLip :
        ProbabilityMeasure (zeroMeanEuclideanSubspace V d)) :
        Measure (zeroMeanEuclideanSubspace V d)) :=
  ProbabilityTheory.Kernel.stationaryAdditiveNoiseMeasure_invariant (p := 2) (by norm_num)
    (projectedUpdateEuclidean V d F) (measurable_projectedUpdateEuclidean F hF)
    hα ((lipschitzWith_projectedUpdateEuclidean_iff F α).2 hLip)
    (scaledProjectedNoiseLaw V d σ) (hasFiniteMoment_scaledProjectedNoiseLaw σ)

/-- Global uniqueness of `stationaryProjectedMeasure` among all invariant probability measures on
`zeroMeanEuclideanSubspace V d` (without prior moment restrictions). -/
theorem stationaryProjectedMeasure_unique
    (ρ : Measure (zeroMeanEuclideanSubspace V d)) [IsProbabilityMeasure ρ]
    (hρ : Kernel.Invariant (projectedDynamicsKernel V d F hF σ) ρ) :
    ρ = ((stationaryProjectedMeasure V d F hF σ hα hLip :
      ProbabilityMeasure (zeroMeanEuclideanSubspace V d)) :
      Measure (zeroMeanEuclideanSubspace V d)) :=
  ProbabilityTheory.Kernel.stationaryAdditiveNoiseMeasure_unique (p := 2) (by norm_num)
    (projectedUpdateEuclidean V d F) (measurable_projectedUpdateEuclidean F hF)
    hα ((lipschitzWith_projectedUpdateEuclidean_iff F α).2 hLip)
    (scaledProjectedNoiseLaw V d σ) (hasFiniteMoment_scaledProjectedNoiseLaw σ) ρ hρ

include hα hLip in
/-- Existence and uniqueness of the invariant probability measure of `projectedDynamicsKernel`. -/
theorem existsUnique_invariant_projectedDynamicsKernel :
    ∃! μ : ProbabilityMeasure (zeroMeanEuclideanSubspace V d),
      Kernel.Invariant (projectedDynamicsKernel V d F hF σ) (μ : Measure _) := by
  refine ⟨(stationaryProjectedMeasure V d F hF σ hα hLip :
      ProbabilityMeasure (zeroMeanEuclideanSubspace V d)),
    stationaryProjectedMeasure_invariant V d F hF σ hα hLip, fun ρ hρ ↦ ?_⟩
  exact ProbabilityMeasure.toMeasure_injective
    (stationaryProjectedMeasure_unique V d F hF σ hα hLip (ρ : Measure _) hρ)

variable {V d F hF σ hα hLip}

/-- **Theorem 5.1, Weak Convergence from Every Initial Condition**:
for any initial distribution `X_0` (with no moment restriction), the law of `\bar H^{(t)}`
converges weakly to `stationaryProjectedMeasure`. -/
theorem tendsto_projectedNoisyRecurrence_probabilityMeasure
    (hProj : ∀ H : Matrix V (Fin d) ℝ,
      Matrix.centeringProj V * F H = Matrix.centeringProj V * F (Matrix.centeringProj V * H))
    {Ω : Type*} [MeasurableSpace Ω] (PΩ : Measure Ω) [IsProbabilityMeasure PΩ]
    {X₀ : Ω → Matrix V (Fin d) ℝ} (hX₀ : Measurable X₀)
    {Ξ : ℕ → Ω → Matrix V (Fin d) ℝ} (hΞ : ∀ t, Measurable (Ξ t))
    (hEntriesIndep : ∀ t : ℕ, iIndepFun (fun (p : V × Fin d) ω ↦ Ξ t ω p.1 p.2) PΩ)
    (hEntriesGauss : ∀ (t : ℕ) (i : V) (j : Fin d),
      HasLaw (fun ω ↦ Ξ t ω i j) (gaussianReal 0 1) PΩ)
    (hTimeIndep : iIndepFun Ξ PΩ)
    (hInitIndep : IndepFun X₀ (fun ω t ↦ Ξ t ω) PΩ) :
    let Hbar : ℕ → Ω → zeroMeanEuclideanSubspace V d :=
      fun t ω ↦ zeroMeanIsoEuclidean V d (projectedRep V d (noisyRecurrence F σ X₀ Ξ t ω))
    Tendsto (fun t : ℕ ↦ (PΩ.map (Hbar t)).toProbabilityMeasure)
      atTop
      (nhds (stationaryProjectedMeasure V d F hF σ hα hLip :
        ProbabilityMeasure (zeroMeanEuclideanSubspace V d))) := by
  intro Hbar
  have hHbar0 : Measurable (Hbar 0) := measurable_projRepToEuclidean.comp hX₀
  have hprob0 : IsProbabilityMeasure (PΩ.map (Hbar 0)) :=
    (Measure.isProbabilityMeasure_map_iff hHbar0.aemeasurable).2 inferInstance
  have htend := ProbabilityTheory.Kernel.tendsto_additiveNoise_probabilityMeasure
    (p := 2) (by norm_num) (projectedUpdateEuclidean V d F)
    (measurable_projectedUpdateEuclidean F hF) hα
    ((lipschitzWith_projectedUpdateEuclidean_iff F α).2 hLip)
    (scaledProjectedNoiseLaw V d σ) (hasFiniteMoment_scaledProjectedNoiseLaw σ)
    (PΩ.map (Hbar 0))
  have hcongr :
      (fun t : ℕ ↦ (((projectedDynamicsKernel V d F hF σ ^ t :
          Kernel (zeroMeanEuclideanSubspace V d) (zeroMeanEuclideanSubspace V d))) ∘ₘ
        (PΩ.map (Hbar 0))).toProbabilityMeasure) =
      fun t : ℕ ↦ (PΩ.map (Hbar t)).toProbabilityMeasure := by
    ext t : 1
    exact ProbabilityMeasure.toMeasure_injective
      (hasLaw_projectedNoisyRecurrence_eval F hF hProj σ PΩ hX₀ hΞ
        hEntriesIndep hEntriesGauss hTimeIndep hInitIndep t).map_eq.symm
  rw [← hcongr]
  exact htend

/-- **Theorem 5.1, Geometric `W_2` Convergence**: for any initial
distribution `X_0` with finite projected second moment, the law of `\bar H^{(t)}` converges
geometrically in `2`-Wasserstein distance at rate `\alpha^t` to `stationaryProjectedMeasure`. -/
theorem tendsto_projectedNoisyRecurrence_wasserstein
    (hProj : ∀ H : Matrix V (Fin d) ℝ,
      Matrix.centeringProj V * F H = Matrix.centeringProj V * F (Matrix.centeringProj V * H))
    {Ω : Type*} [MeasurableSpace Ω] (PΩ : Measure Ω) [IsProbabilityMeasure PΩ]
    {X₀ : Ω → Matrix V (Fin d) ℝ} (hX₀ : Measurable X₀)
    (hX₀_sq : Integrable (fun ω ↦ ‖projectedRep V d (X₀ ω)‖ ^ 2) PΩ)
    {Ξ : ℕ → Ω → Matrix V (Fin d) ℝ} (hΞ : ∀ t, Measurable (Ξ t))
    (hEntriesIndep : ∀ t : ℕ, iIndepFun (fun (p : V × Fin d) ω ↦ Ξ t ω p.1 p.2) PΩ)
    (hEntriesGauss : ∀ (t : ℕ) (i : V) (j : Fin d),
      HasLaw (fun ω ↦ Ξ t ω i j) (gaussianReal 0 1) PΩ)
    (hTimeIndep : iIndepFun Ξ PΩ)
    (hInitIndep : IndepFun X₀ (fun ω t ↦ Ξ t ω) PΩ) :
    let Hbar : ℕ → Ω → zeroMeanEuclideanSubspace V d :=
      fun t ω ↦ zeroMeanIsoEuclidean V d (projectedRep V d (noisyRecurrence F σ X₀ Ξ t ω))
    let μ := stationaryProjectedMeasure V d F hF σ hα hLip
    (∀ t : ℕ,
      TauCeti.wassersteinEDist 2 (PΩ.map (Hbar t))
          ((μ : ProbabilityMeasure (zeroMeanEuclideanSubspace V d)) :
            Measure (zeroMeanEuclideanSubspace V d)) ≤
        (α : ℝ≥0∞) ^ t *
          TauCeti.wassersteinEDist 2 (PΩ.map (Hbar 0))
            ((μ : ProbabilityMeasure (zeroMeanEuclideanSubspace V d)) :
              Measure (zeroMeanEuclideanSubspace V d))) ∧
    Tendsto
      (fun t : ℕ ↦ TauCeti.wassersteinEDist 2 (PΩ.map (Hbar t))
        ((μ : ProbabilityMeasure (zeroMeanEuclideanSubspace V d)) :
          Measure (zeroMeanEuclideanSubspace V d)))
      atTop (nhds 0) := by
  intro Hbar μ
  let ν₀ := initWassersteinLaw PΩ hX₀ hX₀_sq
  have htend := ProbabilityTheory.Kernel.tendsto_additiveNoise_wassersteinSpace
    (p := 2) (by norm_num) (projectedUpdateEuclidean V d F)
    (measurable_projectedUpdateEuclidean F hF) hα
    ((lipschitzWith_projectedUpdateEuclidean_iff F α).2 hLip)
    (scaledProjectedNoiseLaw V d σ) (hasFiniteMoment_scaledProjectedNoiseLaw σ) ν₀
  have h2 : ((ν₀ : ProbabilityMeasure (zeroMeanEuclideanSubspace V d)) :
      Measure (zeroMeanEuclideanSubspace V d)) = PΩ.map (Hbar 0) :=
    coe_initWassersteinLaw PΩ hX₀ hX₀_sq
  have hlaw_eq : ∀ t : ℕ,
      PΩ.map (Hbar t) =
        ((projectedDynamicsKernel V d F hF σ ^ t :
          Kernel (zeroMeanEuclideanSubspace V d) (zeroMeanEuclideanSubspace V d))) ∘ₘ
          ((ν₀ : ProbabilityMeasure (zeroMeanEuclideanSubspace V d)) :
            Measure (zeroMeanEuclideanSubspace V d)) := fun t ↦ by
    have h1 := (hasLaw_projectedNoisyRecurrence_eval F hF hProj σ PΩ hX₀ hΞ
      hEntriesIndep hEntriesGauss hTimeIndep hInitIndep t).map_eq
    rw [h2]
    exact h1
  have hbound : ∀ t : ℕ,
      TauCeti.wassersteinEDist 2 (PΩ.map (Hbar t))
          ((μ : ProbabilityMeasure (zeroMeanEuclideanSubspace V d)) :
            Measure (zeroMeanEuclideanSubspace V d)) ≤
        (α : ℝ≥0∞) ^ t *
          TauCeti.wassersteinEDist 2 (PΩ.map (Hbar 0))
            ((μ : ProbabilityMeasure (zeroMeanEuclideanSubspace V d)) :
              Measure (zeroMeanEuclideanSubspace V d)) := fun t ↦ by
    have ht := htend.1 t
    change TauCeti.wassersteinEDist 2
        (((projectedDynamicsKernel V d F hF σ ^ t :
          Kernel (zeroMeanEuclideanSubspace V d) (zeroMeanEuclideanSubspace V d))) ∘ₘ
          ((ν₀ : ProbabilityMeasure (zeroMeanEuclideanSubspace V d)) :
            Measure (zeroMeanEuclideanSubspace V d)))
        ((μ : ProbabilityMeasure (zeroMeanEuclideanSubspace V d)) :
          Measure (zeroMeanEuclideanSubspace V d)) ≤
      (α : ℝ≥0∞) ^ t * edist ν₀ μ at ht
    rw [← hlaw_eq t, TauCeti.WassersteinSpace.edist_def, h2] at ht
    exact ht
  refine ⟨hbound, ?_⟩
  have hlim_zero :
      Tendsto (fun t : ℕ ↦
        (α : ℝ≥0∞) ^ t *
          TauCeti.wassersteinEDist 2 (PΩ.map (Hbar 0))
            ((μ : ProbabilityMeasure (zeroMeanEuclideanSubspace V d)) :
              Measure (zeroMeanEuclideanSubspace V d)))
        atTop (nhds 0) := by
    have hfin : TauCeti.wassersteinEDist 2 (PΩ.map (Hbar 0))
        ((μ : ProbabilityMeasure (zeroMeanEuclideanSubspace V d)) :
          Measure (zeroMeanEuclideanSubspace V d)) ≠ ∞ := by
      rw [← h2, ← TauCeti.WassersteinSpace.edist_def]
      exact edist_ne_top ν₀ μ
    have hpow : Tendsto (fun t : ℕ ↦ (α : ℝ≥0∞) ^ t) atTop (nhds 0) :=
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by exact_mod_cast hα)
    simpa using ENNReal.Tendsto.mul_const hpow (Or.inr hfin)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_zero
    (fun _ ↦ bot_le) hbound

end Ergodicity

section StationarySecondMoment

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
variable {F : Matrix V (Fin d) ℝ → Matrix V (Fin d) ℝ} {hF : Measurable F} {σ : ℝ}
variable {α : ℝ≥0} {hα : α < 1} {hLip : LipschitzWith α (projectedUpdate V d F)}

/-- **Proposition 5.2**: exact stationary second-moment
balance identity
`\mathbb{E}_\mu[\|\bar H\|_F^2] = \mathbb{E}_\mu[\|\Delta(\bar H)\|_F^2] + \sigma^2 (N - 1) d`.
-/
theorem stationaryProjected_secondMoment_eq [Nonempty V] :
    let μ := ((stationaryProjectedMeasure V d F hF σ hα hLip :
      ProbabilityMeasure (zeroMeanEuclideanSubspace V d)) :
      Measure (zeroMeanEuclideanSubspace V d))
    ∫ x, ‖x‖ ^ 2 ∂μ =
      (∫ x, ‖projectedUpdateEuclidean V d F x‖ ^ 2 ∂μ) +
        σ ^ 2 * ((Fintype.card V - 1 : ℕ) * d : ℝ) := by
  intro μ
  have hid := ProbabilityTheory.Kernel.integral_norm_sq_invariant_additiveNoiseKernel
    (projectedUpdateEuclidean V d F) (measurable_projectedUpdateEuclidean F hF)
    ((lipschitzWith_projectedUpdateEuclidean_iff F α).2 hLip)
    (scaledProjectedNoiseLaw V d σ) (hasFiniteMoment_scaledProjectedNoiseLaw σ)
    (integral_scaledProjectedNoiseLaw_eq_zero σ)
    μ (stationaryProjectedMeasure V d F hF σ hα hLip).hasFiniteMoment
    (stationaryProjectedMeasure_invariant V d F hF σ hα hLip)
  rw [integral_norm_sq_scaledProjectedNoiseLaw σ] at hid
  exact hid

/-- Matrix-norm form of **Proposition 5.2**: exact stationary
second-moment balance identity expressed directly in terms of Frobenius norms on
`zeroMeanSubspace V d`. -/
theorem stationaryProjected_secondMoment_matrix_eq [Nonempty V] :
    let μ := ((stationaryProjectedMeasure V d F hF σ hα hLip :
      ProbabilityMeasure (zeroMeanEuclideanSubspace V d)) :
      Measure (zeroMeanEuclideanSubspace V d))
    ∫ x, ‖((zeroMeanIsoEuclidean V d).symm x : zeroMeanSubspace V d)‖ ^ 2 ∂μ =
      (∫ x, ‖projectedUpdate V d F ((zeroMeanIsoEuclidean V d).symm x)‖ ^ 2 ∂μ) +
        σ ^ 2 * ((Fintype.card V - 1 : ℕ) * d : ℝ) := by
  intro μ
  have hid := stationaryProjected_secondMoment_eq (V := V) (d := d)
    (F := F) (hF := hF) (σ := σ) (hα := hα) (hLip := hLip)
  dsimp only at hid
  have h1 :
      (fun x : zeroMeanEuclideanSubspace V d ↦
        ‖((zeroMeanIsoEuclidean V d).symm x : zeroMeanSubspace V d)‖ ^ 2) =
      fun x : zeroMeanEuclideanSubspace V d ↦ ‖x‖ ^ 2 := by
    ext x
    exact congrArg (· ^ 2) ((zeroMeanIsoEuclidean V d).symm.norm_map x)
  have h2 :
      (fun x : zeroMeanEuclideanSubspace V d ↦
        ‖projectedUpdate V d F ((zeroMeanIsoEuclidean V d).symm x)‖ ^ 2) =
      fun x : zeroMeanEuclideanSubspace V d ↦ ‖projectedUpdateEuclidean V d F x‖ ^ 2 := by
    ext x
    rw [projectedUpdateEuclidean_apply]
    exact congrArg (· ^ 2) ((zeroMeanIsoEuclidean V d).norm_map _).symm
  rw [h1, h2]
  exact hid

/-- **Lemma 5.3**: under `\Delta(0) = 0` and global
`\alpha`-contraction,
`\mathbb{E}_\mu[\|\Delta(\bar H)\|_F^2] \le \alpha^2 \mathbb{E}_\mu[\|\bar H\|_F^2]`. -/
theorem stationaryProjected_update_secondMoment_le
    (h0 : projectedUpdate V d F 0 = 0) :
    let μ := ((stationaryProjectedMeasure V d F hF σ hα hLip :
      ProbabilityMeasure (zeroMeanEuclideanSubspace V d)) :
      Measure (zeroMeanEuclideanSubspace V d))
    ∫ x, ‖projectedUpdateEuclidean V d F x‖ ^ 2 ∂μ ≤
      (α : ℝ) ^ 2 * ∫ x, ‖x‖ ^ 2 ∂μ := by
  intro μ
  have hLipE := (lipschitzWith_projectedUpdateEuclidean_iff F α).2 hLip
  have h0E := (projectedUpdateEuclidean_zero_iff F).2 h0
  rw [← integral_const_mul]
  refine integral_mono
    (ProbabilityTheory.Kernel.integrable_comp_norm_sq_of_lipschitzWith hLipE
      (stationaryProjectedMeasure V d F hF σ hα hLip).hasFiniteMoment)
    ((ProbabilityTheory.Kernel.integrable_norm_sq_of_hasFiniteMoment
      (stationaryProjectedMeasure V d F hF σ hα hLip).hasFiniteMoment).const_mul ((α : ℝ) ^ 2))
    fun x ↦ ?_
  have hnx : ‖projectedUpdateEuclidean V d F x‖ ≤ (α : ℝ) * ‖x‖ := by
    simpa only [h0E, dist_zero_right] using hLipE.dist_le_mul x 0
  calc ‖projectedUpdateEuclidean V d F x‖ ^ 2
      ≤ ((α : ℝ) * ‖x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnx 2
    _ = (α : ℝ) ^ 2 * ‖x‖ ^ 2 := by ring

/-- **Theorem 5.4, Sharp Unconditional Lower Bound**: for any
finite vertex set with `N \ge 2` (`Nontrivial V`), `d \ge 1`, and `\sigma > 0`, the stationary
projected second moment satisfies `\mathbb{E}_\mu[\|\bar H\|_F^2] \ge \sigma^2 (N - 1) d > 0`
(see `README.md#formalization-notes` for the reversed inequality sign in `arXiv:2607.28185v1`). -/
theorem stationaryProjected_secondMoment_ge [Nontrivial V]
    (hd : 0 < d) (hσ : 0 < σ) :
    let μ := ((stationaryProjectedMeasure V d F hF σ hα hLip :
      ProbabilityMeasure (zeroMeanEuclideanSubspace V d)) :
      Measure (zeroMeanEuclideanSubspace V d))
    σ ^ 2 * ((Fintype.card V - 1 : ℕ) * d : ℝ) ≤ ∫ x, ‖x‖ ^ 2 ∂μ ∧
    0 < σ ^ 2 * ((Fintype.card V - 1 : ℕ) * d : ℝ) := by
  intro μ
  have hge := ProbabilityTheory.Kernel.integral_norm_sq_stationaryAdditiveNoiseMeasure_ge
    (projectedUpdateEuclidean V d F) (measurable_projectedUpdateEuclidean F hF)
    hα ((lipschitzWith_projectedUpdateEuclidean_iff F α).2 hLip)
    (scaledProjectedNoiseLaw V d σ) (hasFiniteMoment_scaledProjectedNoiseLaw σ)
    (integral_scaledProjectedNoiseLaw_eq_zero σ)
  rw [integral_norm_sq_scaledProjectedNoiseLaw σ] at hge
  have hcard_pos : 0 < Fintype.card V - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
  exact ⟨hge, by positivity⟩

/-- **Theorem 5.4, Coercive Lower Bound**: when `\Delta`
satisfies the lower coercivity bound `\beta \|\bar H\|_F \le \|\Delta(\bar H)\|_F` on `\mathcal{X}`
for some `\beta < 1`, the stationary projected second moment satisfies
`\mathbb{E}_\mu[\|\bar H\|_F^2] \ge \frac{\sigma^2 (N - 1) d}{1 - \beta^2} > 0`. -/
theorem stationaryProjected_secondMoment_coercive_ge [Nontrivial V]
    (hd : 0 < d) (hσ : 0 < σ) {β : ℝ≥0} (hβ : β < 1)
    (hcoerc : ∀ Hbar : zeroMeanSubspace V d,
      (β : ℝ) * ‖Hbar‖ ≤ ‖projectedUpdate V d F Hbar‖) :
    let μ := ((stationaryProjectedMeasure V d F hF σ hα hLip :
      ProbabilityMeasure (zeroMeanEuclideanSubspace V d)) :
      Measure (zeroMeanEuclideanSubspace V d))
    σ ^ 2 * ((Fintype.card V - 1 : ℕ) * d : ℝ) / (1 - (β : ℝ) ^ 2) ≤
      ∫ x, ‖x‖ ^ 2 ∂μ ∧
    0 < σ ^ 2 * ((Fintype.card V - 1 : ℕ) * d : ℝ) / (1 - (β : ℝ) ^ 2) := by
  intro μ
  have hcoercE : ∀ x : zeroMeanEuclideanSubspace V d,
      (β : ℝ) * ‖x‖ ≤ ‖projectedUpdateEuclidean V d F x‖ := fun x ↦ by
    rw [projectedUpdateEuclidean_apply, (zeroMeanIsoEuclidean V d).norm_map,
      ← (zeroMeanIsoEuclidean V d).symm.norm_map x]
    exact hcoerc ((zeroMeanIsoEuclidean V d).symm x)
  have hge :=
    ProbabilityTheory.Kernel.integral_norm_sq_stationaryAdditiveNoiseMeasure_ge_of_coercive
    (projectedUpdateEuclidean V d F) (measurable_projectedUpdateEuclidean F hF)
    hα ((lipschitzWith_projectedUpdateEuclidean_iff F α).2 hLip) hβ hcoercE
    (scaledProjectedNoiseLaw V d σ) (hasFiniteMoment_scaledProjectedNoiseLaw σ)
    (integral_scaledProjectedNoiseLaw_eq_zero σ)
  rw [integral_norm_sq_scaledProjectedNoiseLaw σ] at hge
  have hβ_lt : (β : ℝ) < 1 := hβ
  have hβ_nn : 0 ≤ (β : ℝ) := NNReal.coe_nonneg β
  have hdenom : 0 < 1 - (β : ℝ) ^ 2 := by nlinarith
  have hcard_pos : 0 < Fintype.card V - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
  have hnum_pos : 0 < σ ^ 2 * ((Fintype.card V - 1 : ℕ) * d : ℝ) := by positivity
  exact ⟨hge, div_pos hnum_pos hdenom⟩

/-- Stationary variance upper bound from **Theorem 5.4**:
`\mathbb{E}_\mu[\|\bar H\|_F^2] \le \frac{\sigma^2 (N - 1) d}{1 - \alpha^2}`. -/
theorem stationaryProjected_secondMoment_le [Nonempty V]
    (h0 : projectedUpdate V d F 0 = 0) :
    let μ := ((stationaryProjectedMeasure V d F hF σ hα hLip :
      ProbabilityMeasure (zeroMeanEuclideanSubspace V d)) :
      Measure (zeroMeanEuclideanSubspace V d))
    ∫ x, ‖x‖ ^ 2 ∂μ ≤
      σ ^ 2 * ((Fintype.card V - 1 : ℕ) * d : ℝ) / (1 - (α : ℝ) ^ 2) := by
  intro μ
  have hle := ProbabilityTheory.Kernel.integral_norm_sq_stationaryAdditiveNoiseMeasure_le
    (projectedUpdateEuclidean V d F) (measurable_projectedUpdateEuclidean F hF)
    hα ((lipschitzWith_projectedUpdateEuclidean_iff F α).2 hLip)
    ((projectedUpdateEuclidean_zero_iff F).2 h0)
    (scaledProjectedNoiseLaw V d σ) (hasFiniteMoment_scaledProjectedNoiseLaw σ)
    (integral_scaledProjectedNoiseLaw_eq_zero σ)
  rwa [integral_norm_sq_scaledProjectedNoiseLaw σ] at hle

end StationarySecondMoment

section TransientMomentsAndMain

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

omit [DecidableEq V] in
private lemma connected_edgeFinset_card_pos [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    0 < G.edgeFinset.card := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne V
  obtain ⟨w⟩ := hG a b
  have hlen : 0 < w.length := by
    by_contra h0
    exact hab (SimpleGraph.Walk.eq_of_length_eq_zero (Nat.eq_zero_of_not_pos h0))
  rcases w with rfl | ⟨hadj, _⟩
  · exact False.elim (lt_irrefl 0 hlen)
  · exact Finset.card_pos.mpr ⟨s(_, _), G.mem_edgeFinset.mpr hadj⟩

/-- **Lemma 5.5**: explicit geometric transient second-moment
bound
`\mathbb{E}[\|\bar H^{(t)}\|_F^2] \le \alpha^{2t} \mathbb{E}[\|\bar H^{(0)}\|_F^2] +`
`\frac{\sigma^2 (N - 1) d}{1 - \alpha^2}`. -/
theorem transient_secondMoment_le [Nonempty V]
    (F : Matrix V (Fin d) ℝ → Matrix V (Fin d) ℝ) (hF : Measurable F)
    (hProj : ∀ H : Matrix V (Fin d) ℝ,
      Matrix.centeringProj V * F H = Matrix.centeringProj V * F (Matrix.centeringProj V * H))
    (σ : ℝ) {α : ℝ≥0} (hα : α < 1) (hLip : LipschitzWith α (projectedUpdate V d F))
    (h0 : projectedUpdate V d F 0 = 0)
    {Ω : Type*} [MeasurableSpace Ω] (PΩ : Measure Ω) [IsProbabilityMeasure PΩ]
    {X₀ : Ω → Matrix V (Fin d) ℝ} (hX₀ : Measurable X₀)
    (hX₀_sq : Integrable (fun ω ↦ ‖projectedRep V d (X₀ ω)‖ ^ 2) PΩ)
    {Ξ : ℕ → Ω → Matrix V (Fin d) ℝ} (hΞ : ∀ t, Measurable (Ξ t))
    (hEntriesIndep : ∀ t : ℕ, iIndepFun (fun (p : V × Fin d) ω ↦ Ξ t ω p.1 p.2) PΩ)
    (hEntriesGauss : ∀ (t : ℕ) (i : V) (j : Fin d),
      HasLaw (fun ω ↦ Ξ t ω i j) (gaussianReal 0 1) PΩ)
    (hTimeIndep : iIndepFun Ξ PΩ)
    (hInitIndep : IndepFun X₀ (fun ω t ↦ Ξ t ω) PΩ) (t : ℕ) :
    ∫ ω, ‖projectedRep V d (noisyRecurrence F σ X₀ Ξ t ω)‖ ^ 2 ∂PΩ ≤
      (α : ℝ) ^ (2 * t) * (∫ ω, ‖projectedRep V d (X₀ ω)‖ ^ 2 ∂PΩ) +
        σ ^ 2 * ((Fintype.card V - 1 : ℕ) * d : ℝ) / (1 - (α : ℝ) ^ 2) := by
  let Hbar : ℕ → Ω → zeroMeanEuclideanSubspace V d :=
    fun s ω ↦ zeroMeanIsoEuclidean V d (projectedRep V d (noisyRecurrence F σ X₀ Ξ s ω))
  let ρ₀ := initWassersteinLaw PΩ hX₀ hX₀_sq
  have hker := ProbabilityTheory.Kernel.integral_norm_sq_kernelPow_comp_le
    (projectedUpdateEuclidean V d F) (measurable_projectedUpdateEuclidean F hF)
    hα ((lipschitzWith_projectedUpdateEuclidean_iff F α).2 hLip)
    ((projectedUpdateEuclidean_zero_iff F).2 h0)
    (scaledProjectedNoiseLaw V d σ) (hasFiniteMoment_scaledProjectedNoiseLaw σ)
    (integral_scaledProjectedNoiseLaw_eq_zero σ) ρ₀ t
  have hLaw_t := hasLaw_projectedNoisyRecurrence_eval F hF hProj σ PΩ hX₀ hΞ
    hEntriesIndep hEntriesGauss hTimeIndep hInitIndep t
  have hρ0_eq : ((ρ₀ : ProbabilityMeasure (zeroMeanEuclideanSubspace V d)) :
      Measure (zeroMeanEuclideanSubspace V d)) = PΩ.map (Hbar 0) :=
    coe_initWassersteinLaw PΩ hX₀ hX₀_sq
  have hint_0 :
      ∫ x : zeroMeanEuclideanSubspace V d, ‖x‖ ^ 2 ∂(PΩ.map (Hbar 0)) =
        ∫ ω, ‖projectedRep V d (X₀ ω)‖ ^ 2 ∂PΩ := by
    have hHbar0 : Measurable (Hbar 0) := measurable_projRepToEuclidean.comp hX₀
    rw [integral_map hHbar0.aemeasurable (by fun_prop)]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    exact congrArg (· ^ 2) ((zeroMeanIsoEuclidean V d).norm_map (projectedRep V d (X₀ ω)))
  have hint_t :
      ∫ x : zeroMeanEuclideanSubspace V d, ‖x‖ ^ 2
        ∂(((projectedDynamicsKernel V d F hF σ ^ t :
          Kernel (zeroMeanEuclideanSubspace V d) (zeroMeanEuclideanSubspace V d))) ∘ₘ
          (PΩ.map (Hbar 0))) =
        ∫ ω, ‖projectedRep V d (noisyRecurrence F σ X₀ Ξ t ω)‖ ^ 2 ∂PΩ := by
    rw [← hLaw_t.map_eq, integral_map hLaw_t.aemeasurable (by fun_prop)]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    exact congrArg (· ^ 2)
      ((zeroMeanIsoEuclidean V d).norm_map (projectedRep V d (noisyRecurrence F σ X₀ Ξ t ω)))
  change ∫ x, ‖x‖ ^ 2
      ∂(((projectedDynamicsKernel V d F hF σ ^ t :
        Kernel (zeroMeanEuclideanSubspace V d) (zeroMeanEuclideanSubspace V d))) ∘ₘ
        ((ρ₀ : ProbabilityMeasure (zeroMeanEuclideanSubspace V d)) :
          Measure (zeroMeanEuclideanSubspace V d))) ≤ _ at hker
  rw [hρ0_eq, hint_0, hint_t, integral_norm_sq_scaledProjectedNoiseLaw σ] at hker
  exact hker

/-- Deterministic-initial-state form of **Lemma 5.5**:
for `H^{(0)} = X`,
`\mathbb{E}[\|\bar H^{(t)}\|_F^2] \le \alpha^{2t} \|\bar X\|_F^2 +`
`\frac{\sigma^2 (N - 1) d}{1 - \alpha^2}`. -/
theorem transient_secondMoment_deterministic_le [Nonempty V]
    (F : Matrix V (Fin d) ℝ → Matrix V (Fin d) ℝ) (hF : Measurable F)
    (hProj : ∀ H : Matrix V (Fin d) ℝ,
      Matrix.centeringProj V * F H = Matrix.centeringProj V * F (Matrix.centeringProj V * H))
    (σ : ℝ) {α : ℝ≥0} (hα : α < 1) (hLip : LipschitzWith α (projectedUpdate V d F))
    (h0 : projectedUpdate V d F 0 = 0) (X : Matrix V (Fin d) ℝ)
    {Ω : Type*} [MeasurableSpace Ω] (PΩ : Measure Ω) [IsProbabilityMeasure PΩ]
    {Ξ : ℕ → Ω → Matrix V (Fin d) ℝ} (hΞ : ∀ t, Measurable (Ξ t))
    (hEntriesIndep : ∀ t : ℕ, iIndepFun (fun (p : V × Fin d) ω ↦ Ξ t ω p.1 p.2) PΩ)
    (hEntriesGauss : ∀ (t : ℕ) (i : V) (j : Fin d),
      HasLaw (fun ω ↦ Ξ t ω i j) (gaussianReal 0 1) PΩ)
    (hTimeIndep : iIndepFun Ξ PΩ) (t : ℕ) :
    ∫ ω, ‖projectedRep V d (noisyRecurrence F σ (fun _ ↦ X) Ξ t ω)‖ ^ 2 ∂PΩ ≤
      (α : ℝ) ^ (2 * t) * ‖projectedRep V d X‖ ^ 2 +
        σ ^ 2 * ((Fintype.card V - 1 : ℕ) * d : ℝ) / (1 - (α : ℝ) ^ 2) := by
  have h := transient_secondMoment_le F hF hProj σ hα hLip h0 PΩ measurable_const
    (integrable_const _) hΞ hEntriesIndep hEntriesGauss hTimeIndep
    (indepFun_const_left X (fun ω s ↦ Ξ s ω)) t
  simpa only [integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one,
    one_mul] using h

/-- Uniform boundedness statement of **Lemma 5.5**:
`\sup_{t \ge 0} \mathbb{E}[\|\bar H^{(t)}\|_F^2] < \infty`. -/
theorem bddAbove_transient_secondMoment [Nonempty V]
    (F : Matrix V (Fin d) ℝ → Matrix V (Fin d) ℝ) (hF : Measurable F)
    (hProj : ∀ H : Matrix V (Fin d) ℝ,
      Matrix.centeringProj V * F H = Matrix.centeringProj V * F (Matrix.centeringProj V * H))
    (σ : ℝ) {α : ℝ≥0} (hα : α < 1) (hLip : LipschitzWith α (projectedUpdate V d F))
    (h0 : projectedUpdate V d F 0 = 0)
    {Ω : Type*} [MeasurableSpace Ω] (PΩ : Measure Ω) [IsProbabilityMeasure PΩ]
    {X₀ : Ω → Matrix V (Fin d) ℝ} (hX₀ : Measurable X₀)
    (hX₀_sq : Integrable (fun ω ↦ ‖projectedRep V d (X₀ ω)‖ ^ 2) PΩ)
    {Ξ : ℕ → Ω → Matrix V (Fin d) ℝ} (hΞ : ∀ t, Measurable (Ξ t))
    (hEntriesIndep : ∀ t : ℕ, iIndepFun (fun (p : V × Fin d) ω ↦ Ξ t ω p.1 p.2) PΩ)
    (hEntriesGauss : ∀ (t : ℕ) (i : V) (j : Fin d),
      HasLaw (fun ω ↦ Ξ t ω i j) (gaussianReal 0 1) PΩ)
    (hTimeIndep : iIndepFun Ξ PΩ)
    (hInitIndep : IndepFun X₀ (fun ω t ↦ Ξ t ω) PΩ) :
    BddAbove (Set.range fun t : ℕ ↦
      ∫ ω, ‖projectedRep V d (noisyRecurrence F σ X₀ Ξ t ω)‖ ^ 2 ∂PΩ) := by
  refine ⟨(∫ ω, ‖projectedRep V d (X₀ ω)‖ ^ 2 ∂PΩ) +
    σ ^ 2 * ((Fintype.card V - 1 : ℕ) * d : ℝ) / (1 - (α : ℝ) ^ 2), ?_⟩
  rintro _ ⟨t, rfl⟩
  have ht := transient_secondMoment_le F hF hProj σ hα hLip h0 PΩ hX₀ hX₀_sq
    hΞ hEntriesIndep hEntriesGauss hTimeIndep hInitIndep t
  have hpow : (α : ℝ) ^ (2 * t) ≤ 1 :=
    pow_le_one₀ (NNReal.coe_nonneg α) hα.le
  have hM0 : 0 ≤ ∫ ω, ‖projectedRep V d (X₀ ω)‖ ^ 2 ∂PΩ :=
    integral_nonneg fun _ ↦ sq_nonneg _
  nlinarith

/-- Convergence of expected Dirichlet energies to the stationary expected Dirichlet energy:
`\lim_{t \to \infty} \mathbb{E}[\mathcal{E}(H^{(t)})] = \mathbb{E}_\mu[\mathcal{E}(\bar H)]`. -/
theorem tendsto_expected_dirichletEnergy
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : Matrix V (Fin d) ℝ → Matrix V (Fin d) ℝ) (hF : Measurable F)
    (hProj : ∀ H : Matrix V (Fin d) ℝ,
      Matrix.centeringProj V * F H = Matrix.centeringProj V * F (Matrix.centeringProj V * H))
    (σ : ℝ) {α : ℝ≥0} (hα : α < 1) (hLip : LipschitzWith α (projectedUpdate V d F))
    {Ω : Type*} [MeasurableSpace Ω] (PΩ : Measure Ω) [IsProbabilityMeasure PΩ]
    {X₀ : Ω → Matrix V (Fin d) ℝ} (hX₀ : Measurable X₀)
    (hX₀_sq : Integrable (fun ω ↦ ‖projectedRep V d (X₀ ω)‖ ^ 2) PΩ)
    {Ξ : ℕ → Ω → Matrix V (Fin d) ℝ} (hΞ : ∀ t, Measurable (Ξ t))
    (hEntriesIndep : ∀ t : ℕ, iIndepFun (fun (p : V × Fin d) ω ↦ Ξ t ω p.1 p.2) PΩ)
    (hEntriesGauss : ∀ (t : ℕ) (i : V) (j : Fin d),
      HasLaw (fun ω ↦ Ξ t ω i j) (gaussianReal 0 1) PΩ)
    (hTimeIndep : iIndepFun Ξ PΩ)
    (hInitIndep : IndepFun X₀ (fun ω t ↦ Ξ t ω) PΩ) :
    Tendsto
      (fun t : ℕ ↦ ∫ ω, dirichletEnergy G (noisyRecurrence F σ X₀ Ξ t ω) ∂PΩ)
      atTop
      (nhds (∫ x, dirichletEnergyEuclidean G x
        ∂((stationaryProjectedMeasure V d F hF σ hα hLip :
          ProbabilityMeasure (zeroMeanEuclideanSubspace V d)) :
          Measure (zeroMeanEuclideanSubspace V d)))) := by
  let H := noisyRecurrence F σ X₀ Ξ
  let Hbar : ℕ → Ω → zeroMeanEuclideanSubspace V d :=
    fun t ω ↦ zeroMeanIsoEuclidean V d (projectedRep V d (H t ω))
  let ν₀ := initWassersteinLaw PΩ hX₀ hX₀_sq
  let κ := projectedDynamicsKernel V d F hF σ
  let hκ := ProbabilityTheory.Kernel.wassersteinEDist_additiveNoiseKernel_le (p := 2)
    (measurable_projectedUpdateEuclidean F hF)
    ((lipschitzWith_projectedUpdateEuclidean_iff F α).2 hLip)
    (scaledProjectedNoiseLaw V d σ)
  have hκ₀ : ∃ x₀, TauCeti.HasFiniteMoment 2 (κ x₀) :=
    ⟨0, ProbabilityTheory.Kernel.hasFiniteMoment_additiveNoiseKernel
      (measurable_projectedUpdateEuclidean F hF)
      (hasFiniteMoment_scaledProjectedNoiseLaw σ) 0⟩
  have htendW := (ProbabilityTheory.Kernel.tendsto_additiveNoise_wassersteinSpace
    (p := 2) (by norm_num) (projectedUpdateEuclidean V d F)
    (measurable_projectedUpdateEuclidean F hF) hα
    ((lipschitzWith_projectedUpdateEuclidean_iff F α).2 hLip)
    (scaledProjectedNoiseLaw V d σ) (hasFiniteMoment_scaledProjectedNoiseLaw σ) ν₀).2
  have hC : 0 ≤ G.maxLapEigenvalue / (G.edgeFinset.card : ℝ) :=
    div_nonneg G.maxLapEigenvalue_nonneg (Nat.cast_nonneg _)
  have hint_tend := ProbabilityTheory.Kernel.tendsto_integral_of_tendsto_wassersteinSpace_two
    htendW (measurable_dirichletEnergyEuclidean G) hC (abs_dirichletEnergyEuclidean_sub_le G)
  have hseq_eq :
      (fun t : ℕ ↦ ∫ x, dirichletEnergyEuclidean G x
        ∂(((ProbabilityTheory.Kernel.stepOperator κ hκ hκ₀)^[t] ν₀ :
          ProbabilityMeasure (zeroMeanEuclideanSubspace V d)) :
          Measure (zeroMeanEuclideanSubspace V d))) =
      fun t : ℕ ↦ ∫ ω, dirichletEnergy G (H t ω) ∂PΩ := by
    ext t
    rw [ProbabilityTheory.Kernel.toMeasure_iterate_stepOperator κ hκ hκ₀ ν₀ t]
    have hρ0 : ((ν₀ : ProbabilityMeasure (zeroMeanEuclideanSubspace V d)) :
        Measure (zeroMeanEuclideanSubspace V d)) = PΩ.map (Hbar 0) :=
      coe_initWassersteinLaw PΩ hX₀ hX₀_sq
    have hLaw_t := hasLaw_projectedNoisyRecurrence_eval F hF hProj σ PΩ hX₀ hΞ
      hEntriesIndep hEntriesGauss hTimeIndep hInitIndep t
    change ∫ x, dirichletEnergyEuclidean G x ∂(((κ ^ t : Kernel _ _)) ∘ₘ _) = _
    rw [hρ0, ← hLaw_t.map_eq, integral_map hLaw_t.aemeasurable
      (measurable_dirichletEnergyEuclidean G).aestronglyMeasurable]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    exact dirichletEnergyEuclidean_zeroMeanIsoEuclidean_projectedRep G (H t ω)
  rw [← hseq_eq]
  exact hint_tend

private lemma stationary_dirichletEnergy_ge_of_secondMoment_ge
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : Matrix V (Fin d) ℝ → Matrix V (Fin d) ℝ) (hF : Measurable F)
    (σ : ℝ) {α : ℝ≥0} (hα : α < 1) (hLip : LipschitzWith α (projectedUpdate V d F))
    (c : ℝ)
    (hc : c ≤ ∫ x, ‖x‖ ^ 2 ∂((stationaryProjectedMeasure V d F hF σ hα hLip :
      ProbabilityMeasure (zeroMeanEuclideanSubspace V d)) :
      Measure (zeroMeanEuclideanSubspace V d))) :
    (G.algebraicConnectivity / (G.edgeFinset.card : ℝ)) * c ≤
      ∫ x, dirichletEnergyEuclidean G x
        ∂((stationaryProjectedMeasure V d F hF σ hα hLip :
          ProbabilityMeasure (zeroMeanEuclideanSubspace V d)) :
          Measure (zeroMeanEuclideanSubspace V d)) := by
  let μW := stationaryProjectedMeasure V d F hF σ hα hLip
  let μ := ((μW : ProbabilityMeasure (zeroMeanEuclideanSubspace V d)) :
    Measure (zeroMeanEuclideanSubspace V d))
  have hint_norm : Integrable (fun x : zeroMeanEuclideanSubspace V d ↦ ‖x‖ ^ 2) μ :=
    ProbabilityTheory.Kernel.integrable_norm_sq_of_hasFiniteMoment μW.hasFiniteMoment
  have hint_E : Integrable (dirichletEnergyEuclidean (d := d) G) μ :=
    ProbabilityTheory.Kernel.integrable_of_quadratic_lipschitz
      (measurable_dirichletEnergyEuclidean G) (abs_dirichletEnergyEuclidean_sub_le G) μW
  have hcoef_nn : 0 ≤ G.algebraicConnectivity / (G.edgeFinset.card : ℝ) :=
    div_nonneg G.algebraicConnectivity_nonneg (Nat.cast_nonneg _)
  have hspec :
      (G.algebraicConnectivity / (G.edgeFinset.card : ℝ)) * (∫ x, ‖x‖ ^ 2 ∂μ) ≤
        ∫ x, dirichletEnergyEuclidean G x ∂μ := by
    rw [← integral_const_mul]
    exact integral_mono (hint_norm.const_mul _) hint_E
      (dirichletEnergyEuclidean_ge_spectral_gap G)
  exact (mul_le_mul_of_nonneg_left hc hcoef_nn).trans hspec

/-- Stationary Dirichlet energy lower bound under Assumptions 4.1–4.4:
`\mathbb{E}_\mu[\mathcal{E}(\bar H)] \ge \frac{\lambda_2(L)}{m} \sigma^2 (N - 1) d`. -/
theorem stationary_dirichletEnergy_ge [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : Matrix V (Fin d) ℝ → Matrix V (Fin d) ℝ) (hF : Measurable F)
    (σ : ℝ) (hd : 0 < d) (hσ : 0 < σ)
    {α : ℝ≥0} (hα : α < 1) (hLip : LipschitzWith α (projectedUpdate V d F)) :
    let μ := ((stationaryProjectedMeasure V d F hF σ hα hLip :
      ProbabilityMeasure (zeroMeanEuclideanSubspace V d)) :
      Measure (zeroMeanEuclideanSubspace V d))
    (G.algebraicConnectivity / (G.edgeFinset.card : ℝ)) *
        (σ ^ 2 * ((Fintype.card V - 1 : ℕ) * d : ℝ)) ≤
      ∫ x, dirichletEnergyEuclidean G x ∂μ :=
  stationary_dirichletEnergy_ge_of_secondMoment_ge G F hF σ hα hLip _
    (stationaryProjected_secondMoment_ge (V := V) (d := d)
      (F := F) (hF := hF) (σ := σ) (hα := hα) (hLip := hLip) hd hσ).1

/-- Coercive stationary Dirichlet energy lower bound: when
`\beta \|\bar H\|_F \le \|\Delta(\bar H)\|_F` on `\mathcal{X}` for some `\beta < 1`,
`\mathbb{E}_\mu[\mathcal{E}(\bar H)] \ge`
`\frac{\lambda_2(L)}{m} \frac{\sigma^2 (N - 1) d}{1 - \beta^2}`. -/
theorem stationary_dirichletEnergy_coercive_ge [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : Matrix V (Fin d) ℝ → Matrix V (Fin d) ℝ) (hF : Measurable F)
    (σ : ℝ) (hd : 0 < d) (hσ : 0 < σ)
    {α : ℝ≥0} (hα : α < 1) (hLip : LipschitzWith α (projectedUpdate V d F))
    {β : ℝ≥0} (hβ : β < 1)
    (hcoerc : ∀ Hbar : zeroMeanSubspace V d,
      (β : ℝ) * ‖Hbar‖ ≤ ‖projectedUpdate V d F Hbar‖) :
    let μ := ((stationaryProjectedMeasure V d F hF σ hα hLip :
      ProbabilityMeasure (zeroMeanEuclideanSubspace V d)) :
      Measure (zeroMeanEuclideanSubspace V d))
    (G.algebraicConnectivity / (G.edgeFinset.card : ℝ)) *
        (σ ^ 2 * ((Fintype.card V - 1 : ℕ) * d : ℝ) / (1 - (β : ℝ) ^ 2)) ≤
      ∫ x, dirichletEnergyEuclidean G x ∂μ :=
  stationary_dirichletEnergy_ge_of_secondMoment_ge G F hF σ hα hLip _
    (stationaryProjected_secondMoment_coercive_ge (V := V) (d := d)
      (F := F) (hF := hF) (σ := σ) (hα := hα) (hLip := hLip) hd hσ hβ hcoerc).1

private lemma escape_from_oversmoothing_of_secondMoment_ge [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
    (F : Matrix V (Fin d) ℝ → Matrix V (Fin d) ℝ) (hF : Measurable F)
    (hProj : ∀ H : Matrix V (Fin d) ℝ,
      Matrix.centeringProj V * F H = Matrix.centeringProj V * F (Matrix.centeringProj V * H))
    (σ : ℝ) {α : ℝ≥0} (hα : α < 1) (hLip : LipschitzWith α (projectedUpdate V d F))
    (c : ℝ) (hc_pos : 0 < c)
    (hc : c ≤ ∫ x, ‖x‖ ^ 2 ∂((stationaryProjectedMeasure V d F hF σ hα hLip :
      ProbabilityMeasure (zeroMeanEuclideanSubspace V d)) :
      Measure (zeroMeanEuclideanSubspace V d)))
    {Ω : Type*} [MeasurableSpace Ω] (PΩ : Measure Ω) [IsProbabilityMeasure PΩ]
    {X₀ : Ω → Matrix V (Fin d) ℝ} (hX₀ : Measurable X₀)
    (hX₀_sq : Integrable (fun ω ↦ ‖projectedRep V d (X₀ ω)‖ ^ 2) PΩ)
    {Ξ : ℕ → Ω → Matrix V (Fin d) ℝ} (hΞ : ∀ t, Measurable (Ξ t))
    (hEntriesIndep : ∀ t : ℕ, iIndepFun (fun (p : V × Fin d) ω ↦ Ξ t ω p.1 p.2) PΩ)
    (hEntriesGauss : ∀ (t : ℕ) (i : V) (j : Fin d),
      HasLaw (fun ω ↦ Ξ t ω i j) (gaussianReal 0 1) PΩ)
    (hTimeIndep : iIndepFun Ξ PΩ)
    (hInitIndep : IndepFun X₀ (fun ω t ↦ Ξ t ω) PΩ) :
    let H := noisyRecurrence F σ X₀ Ξ
    let μ := ((stationaryProjectedMeasure V d F hF σ hα hLip :
      ProbabilityMeasure (zeroMeanEuclideanSubspace V d)) :
      Measure (zeroMeanEuclideanSubspace V d))
    let lb := (G.algebraicConnectivity / (G.edgeFinset.card : ℝ)) * c
    Tendsto (fun t : ℕ ↦ ∫ ω, dirichletEnergy G (H t ω) ∂PΩ)
        atTop (nhds (∫ x, dirichletEnergyEuclidean G x ∂μ)) ∧
      lb ≤ ∫ x, dirichletEnergyEuclidean G x ∂μ ∧ 0 < lb ∧
      EscapesOversmoothing G PΩ H ∧ ¬ ExhibitsOversmoothing G PΩ H := by
  intro H μ lb
  have htend := tendsto_expected_dirichletEnergy G F hF hProj σ hα hLip PΩ hX₀ hX₀_sq
    hΞ hEntriesIndep hEntriesGauss hTimeIndep hInitIndep
  have hle := stationary_dirichletEnergy_ge_of_secondMoment_ge G F hF σ hα hLip c hc
  have hlam_pos : 0 < G.algebraicConnectivity :=
    (SimpleGraph.algebraicConnectivity_pos_iff_connected G).mpr hG
  have hedge_pos : 0 < (G.edgeFinset.card : ℝ) :=
    Nat.cast_pos.mpr (connected_edgeFinset_card_pos hG)
  have hlb_pos : 0 < lb := mul_pos (div_pos hlam_pos hedge_pos) hc_pos
  have hesc : EscapesOversmoothing G PΩ H := by
    rw [escapesOversmoothing_iff_eventually]
    refine ⟨lb / 2, half_pos hlb_pos, ?_⟩
    have hlt : lb / 2 < ∫ x, dirichletEnergyEuclidean G x ∂μ :=
      lt_of_lt_of_le (half_lt_self hlb_pos) hle
    exact (htend.eventually (lt_mem_nhds hlt)).mono fun _ ht ↦ ht.le
  exact ⟨htend, hle, hlb_pos, hesc,
    not_exhibitsOversmoothing_of_escapesOversmoothing G PΩ hesc⟩

/-- **Theorem 5.6, Escape from Oversmoothing under Contractive Noisy
Recurrent Dynamics**: on a connected graph (`N \ge 2`, `d \ge 1`, `\sigma > 0`) under projection
invariance, global `\alpha`-contraction (`\alpha < 1`, without requiring `\Delta(0) = 0`), and
i.i.d. standard Gaussian noise, the expected Dirichlet energy converges to the stationary expected
Dirichlet energy, satisfying `\mathbb{E}_\mu[\mathcal{E}(\bar H)] \ge \frac{\lambda_2(L)}{m}`
`\sigma^2 (N - 1) d > 0` (see `README.md#formalization-notes` for the `(1 - \alpha^2)^{-1}` factor
in
`arXiv:2607.28185v1`, and `escape_from_oversmoothing_coercive` for the coercive case).
Consequently, the noisy recurrent GNN escapes oversmoothing and cannot exhibit asymptotic
oversmoothing. -/
theorem escape_from_oversmoothing_thm_main [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (hd : 0 < d)
    (F : Matrix V (Fin d) ℝ → Matrix V (Fin d) ℝ) (hF : Measurable F)
    (hProj : ∀ H : Matrix V (Fin d) ℝ,
      Matrix.centeringProj V * F H = Matrix.centeringProj V * F (Matrix.centeringProj V * H))
    {α : ℝ≥0} (hα : α < 1) (hLip : LipschitzWith α (projectedUpdate V d F))
    (σ : ℝ) (hσ : 0 < σ)
    {Ω : Type*} [MeasurableSpace Ω] (PΩ : Measure Ω) [IsProbabilityMeasure PΩ]
    {X₀ : Ω → Matrix V (Fin d) ℝ} (hX₀ : Measurable X₀)
    (hX₀_sq : Integrable (fun ω ↦ ‖projectedRep V d (X₀ ω)‖ ^ 2) PΩ)
    {Ξ : ℕ → Ω → Matrix V (Fin d) ℝ} (hΞ : ∀ t, Measurable (Ξ t))
    (hEntriesIndep : ∀ t : ℕ, iIndepFun (fun (p : V × Fin d) ω ↦ Ξ t ω p.1 p.2) PΩ)
    (hEntriesGauss : ∀ (t : ℕ) (i : V) (j : Fin d),
      HasLaw (fun ω ↦ Ξ t ω i j) (gaussianReal 0 1) PΩ)
    (hTimeIndep : iIndepFun Ξ PΩ)
    (hInitIndep : IndepFun X₀ (fun ω t ↦ Ξ t ω) PΩ) :
    let H := noisyRecurrence F σ X₀ Ξ
    let μ := ((stationaryProjectedMeasure V d F hF σ hα hLip :
      ProbabilityMeasure (zeroMeanEuclideanSubspace V d)) :
      Measure (zeroMeanEuclideanSubspace V d))
    let lb := (G.algebraicConnectivity / (G.edgeFinset.card : ℝ)) *
      (σ ^ 2 * ((Fintype.card V - 1 : ℕ) * d : ℝ))
    Tendsto (fun t : ℕ ↦ ∫ ω, dirichletEnergy G (H t ω) ∂PΩ)
        atTop (nhds (∫ x, dirichletEnergyEuclidean G x ∂μ)) ∧
      lb ≤ ∫ x, dirichletEnergyEuclidean G x ∂μ ∧ 0 < lb ∧
      EscapesOversmoothing G PΩ H ∧ ¬ ExhibitsOversmoothing G PΩ H := by
  have hvar := stationaryProjected_secondMoment_ge (V := V) (d := d)
    (F := F) (hF := hF) (σ := σ) (hα := hα) (hLip := hLip) hd hσ
  exact escape_from_oversmoothing_of_secondMoment_ge G hG F hF hProj σ hα hLip
    (σ ^ 2 * ((Fintype.card V - 1 : ℕ) * d : ℝ)) hvar.2 hvar.1
    PΩ hX₀ hX₀_sq hΞ hEntriesIndep hEntriesGauss hTimeIndep hInitIndep

/-- **Theorem 5.6, Coercive Strengthening**: when the projected map `\Delta`
satisfies `\beta \|\bar H\|_F \le \|\Delta(\bar H)\|_F` on `\mathcal{X}` for some `\beta < 1`,
the expected Dirichlet energy converges to the stationary expected Dirichlet energy with the
enhanced lower bound
`\frac{\lambda_2(L)}{m} \frac{\sigma^2 (N - 1) d}{1 - \beta^2} > 0`. -/
theorem escape_from_oversmoothing_coercive [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (hd : 0 < d)
    (F : Matrix V (Fin d) ℝ → Matrix V (Fin d) ℝ) (hF : Measurable F)
    (hProj : ∀ H : Matrix V (Fin d) ℝ,
      Matrix.centeringProj V * F H = Matrix.centeringProj V * F (Matrix.centeringProj V * H))
    {α : ℝ≥0} (hα : α < 1) (hLip : LipschitzWith α (projectedUpdate V d F))
    {β : ℝ≥0} (hβ : β < 1)
    (hcoerc : ∀ Hbar : zeroMeanSubspace V d,
      (β : ℝ) * ‖Hbar‖ ≤ ‖projectedUpdate V d F Hbar‖)
    (σ : ℝ) (hσ : 0 < σ)
    {Ω : Type*} [MeasurableSpace Ω] (PΩ : Measure Ω) [IsProbabilityMeasure PΩ]
    {X₀ : Ω → Matrix V (Fin d) ℝ} (hX₀ : Measurable X₀)
    (hX₀_sq : Integrable (fun ω ↦ ‖projectedRep V d (X₀ ω)‖ ^ 2) PΩ)
    {Ξ : ℕ → Ω → Matrix V (Fin d) ℝ} (hΞ : ∀ t, Measurable (Ξ t))
    (hEntriesIndep : ∀ t : ℕ, iIndepFun (fun (p : V × Fin d) ω ↦ Ξ t ω p.1 p.2) PΩ)
    (hEntriesGauss : ∀ (t : ℕ) (i : V) (j : Fin d),
      HasLaw (fun ω ↦ Ξ t ω i j) (gaussianReal 0 1) PΩ)
    (hTimeIndep : iIndepFun Ξ PΩ)
    (hInitIndep : IndepFun X₀ (fun ω t ↦ Ξ t ω) PΩ) :
    let H := noisyRecurrence F σ X₀ Ξ
    let μ := ((stationaryProjectedMeasure V d F hF σ hα hLip :
      ProbabilityMeasure (zeroMeanEuclideanSubspace V d)) :
      Measure (zeroMeanEuclideanSubspace V d))
    let lb := (G.algebraicConnectivity / (G.edgeFinset.card : ℝ)) *
      (σ ^ 2 * ((Fintype.card V - 1 : ℕ) * d : ℝ) / (1 - (β : ℝ) ^ 2))
    Tendsto (fun t : ℕ ↦ ∫ ω, dirichletEnergy G (H t ω) ∂PΩ)
        atTop (nhds (∫ x, dirichletEnergyEuclidean G x ∂μ)) ∧
      lb ≤ ∫ x, dirichletEnergyEuclidean G x ∂μ ∧ 0 < lb ∧
      EscapesOversmoothing G PΩ H ∧ ¬ ExhibitsOversmoothing G PΩ H := by
  have hvar := stationaryProjected_secondMoment_coercive_ge (V := V) (d := d)
    (F := F) (hF := hF) (σ := σ) (hα := hα) (hLip := hLip) hd hσ hβ hcoerc
  exact escape_from_oversmoothing_of_secondMoment_ge G hG F hF hProj σ hα hLip
    (σ ^ 2 * ((Fintype.card V - 1 : ℕ) * d : ℝ) / (1 - (β : ℝ) ^ 2)) hvar.2 hvar.1
    PΩ hX₀ hX₀_sq hΞ hEntriesIndep hEntriesGauss hTimeIndep hInitIndep

/-- Deterministic-initial-state form of **Theorem 5.6**: starting from any
input feature matrix `H^{(0)} = X \in \mathbb{R}^{V \times d}`, the noisy recurrent GNN escapes
oversmoothing with the exact stationary Dirichlet energy lower bound. -/
theorem escape_from_oversmoothing_deterministic [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (hd : 0 < d)
    (F : Matrix V (Fin d) ℝ → Matrix V (Fin d) ℝ) (hF : Measurable F)
    (hProj : ∀ H : Matrix V (Fin d) ℝ,
      Matrix.centeringProj V * F H = Matrix.centeringProj V * F (Matrix.centeringProj V * H))
    {α : ℝ≥0} (hα : α < 1) (hLip : LipschitzWith α (projectedUpdate V d F))
    (σ : ℝ) (hσ : 0 < σ) (X : Matrix V (Fin d) ℝ)
    {Ω : Type*} [MeasurableSpace Ω] (PΩ : Measure Ω) [IsProbabilityMeasure PΩ]
    {Ξ : ℕ → Ω → Matrix V (Fin d) ℝ} (hΞ : ∀ t, Measurable (Ξ t))
    (hEntriesIndep : ∀ t : ℕ, iIndepFun (fun (p : V × Fin d) ω ↦ Ξ t ω p.1 p.2) PΩ)
    (hEntriesGauss : ∀ (t : ℕ) (i : V) (j : Fin d),
      HasLaw (fun ω ↦ Ξ t ω i j) (gaussianReal 0 1) PΩ)
    (hTimeIndep : iIndepFun Ξ PΩ) :
    let H := noisyRecurrence F σ (fun _ ↦ X) Ξ
    let μ := ((stationaryProjectedMeasure V d F hF σ hα hLip :
      ProbabilityMeasure (zeroMeanEuclideanSubspace V d)) :
      Measure (zeroMeanEuclideanSubspace V d))
    let lb := (G.algebraicConnectivity / (G.edgeFinset.card : ℝ)) *
      (σ ^ 2 * ((Fintype.card V - 1 : ℕ) * d : ℝ))
    Tendsto (fun t : ℕ ↦ ∫ ω, dirichletEnergy G (H t ω) ∂PΩ)
        atTop (nhds (∫ x, dirichletEnergyEuclidean G x ∂μ)) ∧
      lb ≤ ∫ x, dirichletEnergyEuclidean G x ∂μ ∧ 0 < lb ∧
      EscapesOversmoothing G PΩ H ∧ ¬ ExhibitsOversmoothing G PΩ H :=
  escape_from_oversmoothing_thm_main G hG hd F hF hProj hα hLip σ hσ
    PΩ measurable_const (integrable_const _) hΞ hEntriesIndep hEntriesGauss hTimeIndep
    (indepFun_const_left X (fun ω s ↦ Ξ s ω))

/-- **Corollary 5.7 (Separation from the Consensus Manifold)**: under the hypotheses of
`escape_from_oversmoothing_thm_main` (generalizing Theorem 5.6 without requiring
`\Delta(0) = 0`), the stationary expected Dirichlet energy is strictly positive and asymptotic
feature collapse (`ExhibitsOversmoothing`) is impossible. -/
theorem corollary_separation_from_consensus [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (hd : 0 < d)
    (F : Matrix V (Fin d) ℝ → Matrix V (Fin d) ℝ) (hF : Measurable F)
    (hProj : ∀ H : Matrix V (Fin d) ℝ,
      Matrix.centeringProj V * F H = Matrix.centeringProj V * F (Matrix.centeringProj V * H))
    {α : ℝ≥0} (hα : α < 1) (hLip : LipschitzWith α (projectedUpdate V d F))
    (σ : ℝ) (hσ : 0 < σ)
    {Ω : Type*} [MeasurableSpace Ω] (PΩ : Measure Ω) [IsProbabilityMeasure PΩ]
    {X₀ : Ω → Matrix V (Fin d) ℝ} (hX₀ : Measurable X₀)
    (hX₀_sq : Integrable (fun ω ↦ ‖projectedRep V d (X₀ ω)‖ ^ 2) PΩ)
    {Ξ : ℕ → Ω → Matrix V (Fin d) ℝ} (hΞ : ∀ t, Measurable (Ξ t))
    (hEntriesIndep : ∀ t : ℕ, iIndepFun (fun (p : V × Fin d) ω ↦ Ξ t ω p.1 p.2) PΩ)
    (hEntriesGauss : ∀ (t : ℕ) (i : V) (j : Fin d),
      HasLaw (fun ω ↦ Ξ t ω i j) (gaussianReal 0 1) PΩ)
    (hTimeIndep : iIndepFun Ξ PΩ)
    (hInitIndep : IndepFun X₀ (fun ω t ↦ Ξ t ω) PΩ) :
    let H := noisyRecurrence F σ X₀ Ξ
    let μ := ((stationaryProjectedMeasure V d F hF σ hα hLip :
      ProbabilityMeasure (zeroMeanEuclideanSubspace V d)) :
      Measure (zeroMeanEuclideanSubspace V d))
    0 < ∫ x, dirichletEnergyEuclidean G x ∂μ ∧
    EscapesOversmoothing G PΩ H ∧
    ¬ ExhibitsOversmoothing G PΩ H := by
  obtain ⟨_, hle, hpos, hesc, hno⟩ := escape_from_oversmoothing_thm_main G hG hd F hF hProj
    hα hLip σ hσ PΩ hX₀ hX₀_sq hΞ hEntriesIndep hEntriesGauss hTimeIndep hInitIndep
  exact ⟨lt_of_lt_of_le hpos hle, hesc, hno⟩

end TransientMomentsAndMain

end Papers.arxiv_2607_28185
