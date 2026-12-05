module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yann McLatchie, Louis Sharrock, David T.
   Frazier, Jeremias Knoblauch, "Markov chain Monte Carlo for predictively oriented posteriors",
   arXiv:2610.01818 (v1), https://arxiv.org/abs/2610.01818v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.GibbsVariational
public import PaperLib.InformationTheory.KullbackLeibler.BinaryJeffreys
public import PaperLib.InformationTheory.Renyi.Divergence
public import Mathlib.Probability.Kernel.Defs
public import Mathlib.Probability.Kernel.WithDensity
public import Mathlib.MeasureTheory.Constructions.Pi
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
public import TauCeti.Probability.Concentration.Poincare.LogSobolev
public import TauCeti.Probability.Process.EmpiricalMeasure

import Mathlib.InformationTheory.KullbackLeibler.KLFun
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import TauCeti.InformationTheory.KullbackLeibler.Convex
import TauCeti.MeasureTheory.Measure.Mixture.Basic

/-!
# Core Definitions and Assumptions for Predictively Oriented Posteriors

Core mathematical definitions and standing regularity assumptions for finite-particle MCMC
approximations of predictively oriented (PrO) posteriors, built directly on `Mathlib`,
`TauCeti`, and `PaperLib` canonical measure-theoretic, kernel, and information-theoretic
carriers.

## Main declarations

* `empiricalMeasure`, `empiricalMeasure_eq_empiricalFiniteMeasure`,
  `empiricalMeasure_eq_empiricalMeasureOfFintype`, `inducedPredictive`, `densityKernel`:
  $m$-particle empirical measure $\widehat{Q}_m(\theta_{1:m}) = m^{-1}\sum_{j=1}^m
  \delta_{\theta_j}$ (bridged to `TauCeti.Probability.empiricalFiniteMeasure` and
  `TauCeti.Probability.empiricalMeasureOfFintype`), predictive distribution $P_Q = P \circₘ Q$,
  and dominated density model kernel $P_\theta = \nu.\mathrm{withDensity}(p_\theta)$.
* `empiricalScore`, `expectedScore`, `scoreDivergence`, `logScoringRule`, `finiteParticleLoss`:
  empirical scoring rule $S_n(P')$, expected population score $\mathcal{S}(P', P_0)$, associated
  statistical divergence $d_{\mathcal{S}}(P', P_0)$, logarithmic scoring rule
  $S_{\log}(P', x) = -\log(\mathrm{d}P'/\mathrm{d}\nu(x))$, and $m$-particle loss
  $\mathsf{L}_{n,m}(\theta_{1:m})$.
* `proObjective`, `particleObjective`, `particleProGibbs`, `particleProPosterior`,
  `finiteParticleBias`: ideal PrO variational objective, $m$-particle linear variational
  objective on `Measure (Fin m → Θ)`, finite-particle Gibbs measure $Q_{n,m}$, common one-particle
  marginal $\overline{Q}_{n,m} = m^{-1}\sum_{j=1}^m Q_{n,m}^{(j)}$, and finite-particle bias
  $\beta_{n,m}(Q)$.
* `bregmanScoreDiv`, `IsFirstVariationOfScore`, `IsProperScoringRule`, `IsConvexScoringRule`,
  `HasVanishingParticleBias`, `HasUniformScoreConcentration`, `HasOptimalPredictivePriorKL`,
  `HasLogScoreMomentCondition`, `HasPosteriorIdentifiabilityLipschitz`, `HasPoCRegularity`:
  Bregman score divergence $\mathcal{B}_n(Q, Q')$, functional derivative characterization, and
  standing assumptions across Section 5 and Appendices B–D.

## Source correspondence

* `mcmc-pro-v3.tex` (`arXiv:2610.01818v1`):
  Section 2, Section 3, Section 4, Section 5, Section 6, Appendix A.2, Appendix B.2, Appendix
  B.5, Appendix C.1, and Appendix D.1.

## Formalization Notes

None.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2610_01818

section EmpiricalAndPredictive

variable {Θ 𝓧 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝓧]

/-- The $m$-particle empirical measure
$\widehat{Q}_m(\theta_{1:m}) = \frac{1}{m}\sum_{j=1}^m \delta_{\theta_j}$ on $\Theta$.
For $m = 0$, defaults to `0`. -/
noncomputable def empiricalMeasure {m : ℕ} (θ : Fin m → Θ) : Measure Θ :=
  (m : ℝ≥0∞)⁻¹ • ∑ j : Fin m, Measure.dirac (θ j)

/-- Unfolding definition of `empiricalMeasure`. -/
theorem empiricalMeasure_def {m : ℕ} (θ : Fin m → Θ) :
    empiricalMeasure θ = (m : ℝ≥0∞)⁻¹ • ∑ j : Fin m, Measure.dirac (θ j) :=
  by unfold empiricalMeasure; rfl

/-- Evaluation of `empiricalMeasure` on a measurable set. -/
@[simp, grind =]
theorem empiricalMeasure_apply {m : ℕ} (θ : Fin m → Θ) {s : Set Θ} (hs : MeasurableSet s) :
    empiricalMeasure θ s = (m : ℝ≥0∞)⁻¹ * ∑ j : Fin m, s.indicator 1 (θ j) := by
  simp [empiricalMeasure, Measure.dirac_apply' _ hs]

/-- For $m \ge 1$, the empirical measure $\widehat{Q}_m(\theta_{1:m})$ is a probability measure. -/
theorem isProbabilityMeasure_empiricalMeasure {m : ℕ} (hm : 0 < m) (θ : Fin m → Θ) :
    IsProbabilityMeasure (empiricalMeasure θ) where
  measure_univ := by
    have hm0 : (m : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have hmtop : (m : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top m
    simp [empiricalMeasure, ENNReal.inv_mul_cancel hm0 hmtop]

/-- Bridge identifying `empiricalMeasure` with `TauCeti.Probability.empiricalFiniteMeasure`. -/
theorem empiricalMeasure_eq_empiricalFiniteMeasure {m : ℕ} (θ : Fin m → Θ) :
    empiricalMeasure θ = (TauCeti.Probability.empiricalFiniteMeasure θ : Measure Θ) := by
  rw [empiricalMeasure_def, TauCeti.Probability.empiricalFiniteMeasure_toMeasure,
    Fintype.card_fin, Finset.smul_sum]

/-- Bridge identifying `empiricalMeasure` for $m \ge 1$ (`[Nonempty (Fin m)]`) with
`TauCeti.Probability.empiricalMeasureOfFintype`. -/
theorem empiricalMeasure_eq_empiricalMeasureOfFintype {m : ℕ} [Nonempty (Fin m)]
    (θ : Fin m → Θ) :
    empiricalMeasure θ = (TauCeti.Probability.empiricalMeasureOfFintype θ : Measure Θ) := by
  rw [empiricalMeasure_def, TauCeti.Probability.empiricalMeasureOfFintype_toMeasure,
    Fintype.card_fin, Finset.smul_sum]

/-- The $m$-fold product measure $Q^{\otimes m}$ on `Fin m → Θ`. -/
noncomputable def productPrior (m : ℕ) (Q : Measure Θ) : Measure (Fin m → Θ) :=
  Measure.pi fun _ : Fin m ↦ Q

/-- Unfolding definition of `productPrior`. -/
theorem productPrior_def (m : ℕ) (Q : Measure Θ) :
    productPrior m Q = Measure.pi fun _ : Fin m ↦ Q := by unfold productPrior; rfl

/-- When $Q$ is a probability measure, $Q^{\otimes m}$ is a probability measure. -/
instance instIsProbabilityMeasureProductPrior (m : ℕ) (Q : Measure Θ)
    [IsProbabilityMeasure Q] : IsProbabilityMeasure (productPrior m Q) := by
  unfold productPrior
  infer_instance

/-- Dominated statistical model kernel $P_\theta = \nu.\mathrm{withDensity}(p_\theta)$ induced by
a measurable family of real densities $p : \Theta \to \mathcal{X} \to \mathbb{R}$ with respect to
an $s$-finite reference measure $\nu$ on $\mathcal{X}$. -/
noncomputable def densityKernel (ν : Measure 𝓧) [SFinite ν] (p : Θ → 𝓧 → ℝ) : Kernel Θ 𝓧 :=
  Kernel.withDensity (Kernel.const Θ ν) (fun θ x ↦ ENNReal.ofReal (p θ x))

/-- Unfolding definition of `densityKernel`. -/
theorem densityKernel_def (ν : Measure 𝓧) [SFinite ν] (p : Θ → 𝓧 → ℝ) :
    densityKernel ν p = Kernel.withDensity (Kernel.const Θ ν) (fun θ x ↦ ENNReal.ofReal (p θ x)) :=
  by unfold densityKernel; rfl

/-- Evaluation of `densityKernel` at $\theta \in \Theta$ when $p$ is jointly measurable. -/
theorem densityKernel_apply (ν : Measure 𝓧) [SFinite ν] {p : Θ → 𝓧 → ℝ}
    (hp : Measurable (Function.uncurry p)) (θ : Θ) :
    densityKernel ν p θ = ν.withDensity (fun x ↦ ENNReal.ofReal (p θ x)) := by
  have hf : Measurable (Function.uncurry fun θ x ↦ ENNReal.ofReal (p θ x)) :=
    ENNReal.measurable_ofReal.comp hp
  rw [densityKernel_def, Kernel.withDensity_apply _ hf θ, Kernel.const_apply]

/-- When $p_\theta \ge 0$ integrates to $1$ against $\nu$ for every $\theta$, `densityKernel ν p`
is a Markov kernel. -/
theorem isMarkovKernel_densityKernel (ν : Measure 𝓧) [SFinite ν] {p : Θ → 𝓧 → ℝ}
    (hp_meas : Measurable (Function.uncurry p)) (hp_nn : ∀ θ x, 0 ≤ p θ x)
    (hp_int_one : ∀ θ, ∫ x, p θ x ∂ν = 1) (hp_int : ∀ θ, Integrable (p θ) ν) :
    IsMarkovKernel (densityKernel ν p) where
  isProbabilityMeasure θ := by
    constructor
    rw [densityKernel_apply ν hp_meas θ, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal (hp_int θ)
        (Filter.Eventually.of_forall (hp_nn θ)),
      hp_int_one θ, ENNReal.ofReal_one]

/-- The predictive distribution $P_Q = P \circₘ Q = \int P_\theta\,\mathrm{d}Q(\theta)$ induced
by mixing the statistical model kernel $P : \mathrm{Kernel}\ \Theta\ \mathcal{X}$ against
$Q \in \mathcal{P}(\Theta)$. -/
noncomputable def inducedPredictive (P : Kernel Θ 𝓧) (Q : Measure Θ) : Measure 𝓧 :=
  P ∘ₘ Q

/-- Unfolding definition of `inducedPredictive`. -/
theorem inducedPredictive_def (P : Kernel Θ 𝓧) (Q : Measure Θ) :
    inducedPredictive P Q = P ∘ₘ Q := by unfold inducedPredictive; rfl

/-- When $P$ is a Markov kernel and $Q$ is a probability measure, $P_Q$ is a probability
measure. -/
instance instIsProbabilityMeasureInducedPredictive (P : Kernel Θ 𝓧) [IsMarkovKernel P]
    (Q : Measure Θ) [IsProbabilityMeasure Q] :
    IsProbabilityMeasure (inducedPredictive P Q) := by
  unfold inducedPredictive
  infer_instance

/-- For a point mass $\delta_\theta$, the induced predictive distribution recovers $P_\theta$. -/
@[simp]
theorem inducedPredictive_dirac (P : Kernel Θ 𝓧) (θ : Θ) :
    inducedPredictive P (Measure.dirac θ) = P θ := by
  rw [inducedPredictive_def, Measure.dirac_bind P.measurable]

/-- Induced predictive distribution of `densityKernel ν p` against an $s$-finite mixing measure
$Q$ equals $\nu.\mathrm{withDensity}(\int^- p_\theta(x)\,\mathrm{d}Q(\theta))$. -/
theorem inducedPredictive_densityKernel (ν : Measure 𝓧) [SFinite ν] {p : Θ → 𝓧 → ℝ}
    (hp_meas : Measurable (Function.uncurry p)) (Q : Measure Θ) [SFinite Q] :
    inducedPredictive (densityKernel ν p) Q =
      ν.withDensity (fun x ↦ ∫⁻ θ, ENNReal.ofReal (p θ x) ∂Q) := by
  have hf : Measurable (Function.uncurry fun θ x ↦ ENNReal.ofReal (p θ x)) :=
    ENNReal.measurable_ofReal.comp hp_meas
  rw [inducedPredictive_def]
  exact Measure.bind_eq_withDensity_of_ae_eq Q ν hf
    (Filter.Eventually.of_forall fun θ ↦ densityKernel_apply ν hp_meas θ)

/-- Linearity of $Q \mapsto P_Q$ under finite nonnegative combinations. -/
theorem inducedPredictive_finset_sum {ι : Type*} (P : Kernel Θ 𝓧) (s : Finset ι)
    (w : ι → ℝ≥0∞) (Q : ι → Measure Θ) :
    inducedPredictive P (∑ i ∈ s, w i • Q i) = ∑ i ∈ s, w i • inducedPredictive P (Q i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext A hA
    simp [inducedPredictive_def]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    ext A hA
    simp only [inducedPredictive_def, Measure.bind_apply hA P.aemeasurable,
      add_apply, smul_apply, smul_eq_mul]
    rw [lintegral_add_measure, lintegral_smul_measure]
    rfl

/-- The $j$-th one-particle marginal $Q_m^{(j)} = (\mathrm{eval}_j)_\# Q_m$ of a joint
distribution $Q_m$ on `Fin m → Θ`. -/
noncomputable def particleMarginal {m : ℕ} (Qm : Measure (Fin m → Θ)) (j : Fin m) : Measure Θ :=
  Qm.map (fun θ ↦ θ j)

/-- Unfolding definition of `particleMarginal`. -/
theorem particleMarginal_def {m : ℕ} (Qm : Measure (Fin m → Θ)) (j : Fin m) :
    particleMarginal Qm j = Qm.map (fun θ ↦ θ j) := by unfold particleMarginal; rfl

/-- Evaluation of `particleMarginal` on a measurable set. -/
@[simp]
theorem particleMarginal_apply {m : ℕ} (Qm : Measure (Fin m → Θ)) (j : Fin m)
    {s : Set Θ} (hs : MeasurableSet s) :
    particleMarginal Qm j s = Qm {θ | θ j ∈ s} := by
  rw [particleMarginal_def, Measure.map_apply (measurable_pi_apply j) hs]
  rfl

/-- Marginalizing a probability measure $Q_m$ yields a probability measure $Q_m^{(j)}$. -/
instance instIsProbabilityMeasureParticleMarginal {m : ℕ} (Qm : Measure (Fin m → Θ))
    [IsProbabilityMeasure Qm] (j : Fin m) :
    IsProbabilityMeasure (particleMarginal Qm j) where
  measure_univ := by
    rw [particleMarginal_def, Measure.map_apply (measurable_pi_apply j) MeasurableSet.univ]
    simp

/-- The $k$-particle block marginal $Q_m^{(1:k)}$ obtained by projecting `Fin m → Θ` onto the
first $k$ coordinates via `Fin.castLE hk`. -/
noncomputable def blockMarginal {m k : ℕ} (hk : k ≤ m) (Qm : Measure (Fin m → Θ)) :
    Measure (Fin k → Θ) :=
  Qm.map (fun θ (i : Fin k) ↦ θ (Fin.castLE hk i))

/-- Unfolding definition of `blockMarginal`. -/
theorem blockMarginal_def {m k : ℕ} (hk : k ≤ m) (Qm : Measure (Fin m → Θ)) :
    blockMarginal hk Qm = Qm.map (fun θ (i : Fin k) ↦ θ (Fin.castLE hk i)) :=
  by unfold blockMarginal; rfl

/-- Every block marginal of a probability measure is a probability measure. -/
instance instIsProbabilityMeasureBlockMarginal {m k : ℕ} (hk : k ≤ m)
    (Qm : Measure (Fin m → Θ)) [IsProbabilityMeasure Qm] :
    IsProbabilityMeasure (blockMarginal hk Qm) where
  measure_univ := by
    have hm : Measurable (fun (θ : Fin m → Θ) (i : Fin k) ↦ θ (Fin.castLE hk i)) :=
      Measurable.of_eval fun i ↦ measurable_pi_apply (Fin.castLE hk i)
    rw [blockMarginal_def, Measure.map_apply hm MeasurableSet.univ]
    simp

/-- The common one-particle mixture marginal
$\overline{Q}_m = \frac{1}{m}\sum_{j=1}^m Q_m^{(j)}$ associated to $Q_m$ on `Fin m → Θ`. -/
noncomputable def meanParticleMarginal {m : ℕ} (Qm : Measure (Fin m → Θ)) : Measure Θ :=
  (m : ℝ≥0∞)⁻¹ • ∑ j : Fin m, particleMarginal Qm j

/-- Unfolding definition of `meanParticleMarginal`. -/
theorem meanParticleMarginal_def {m : ℕ} (Qm : Measure (Fin m → Θ)) :
    meanParticleMarginal Qm = (m : ℝ≥0∞)⁻¹ • ∑ j : Fin m, particleMarginal Qm j :=
  by unfold meanParticleMarginal; rfl

/-- When $m \ge 1$ and $Q_m$ is a probability measure, $\overline{Q}_m$ is a probability
measure. -/
theorem isProbabilityMeasure_meanParticleMarginal {m : ℕ} (hm : 0 < m)
    (Qm : Measure (Fin m → Θ)) [IsProbabilityMeasure Qm] :
    IsProbabilityMeasure (meanParticleMarginal Qm) where
  measure_univ := by
    have hm0 : (m : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have hmtop : (m : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top m
    simp [meanParticleMarginal, ENNReal.inv_mul_cancel hm0 hmtop]

end EmpiricalAndPredictive

section ScoringRulesAndObjectives

variable {Θ 𝓧 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝓧]

/-- The empirical scoring rule $S_n(P') = \frac{1}{n}\sum_{i=1}^n S(P', x_i)$ evaluated on a
sample $x : \mathrm{Fin}\ n \to \mathcal{X}$ (`0` when $n = 0$). -/
noncomputable def empiricalScore (S : Measure 𝓧 → 𝓧 → ℝ) {n : ℕ}
    (x : Fin n → 𝓧) (P' : Measure 𝓧) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, S P' (x i)

/-- Unfolding definition of `empiricalScore`. -/
theorem empiricalScore_def (S : Measure 𝓧 → 𝓧 → ℝ) {n : ℕ}
    (x : Fin n → 𝓧) (P' : Measure 𝓧) :
    empiricalScore S x P' = (n : ℝ)⁻¹ * ∑ i : Fin n, S P' (x i) := by unfold empiricalScore; rfl

/-- The expected population score $\mathcal{S}(P', P_0) = \mathbb{E}_{Y \sim P_0}[S(P', Y)]$. -/
noncomputable def expectedScore (S : Measure 𝓧 → 𝓧 → ℝ) (P' P₀ : Measure 𝓧) : ℝ :=
  ∫ y, S P' y ∂P₀

/-- Unfolding definition of `expectedScore`. -/
theorem expectedScore_def (S : Measure 𝓧 → 𝓧 → ℝ) (P' P₀ : Measure 𝓧) :
    expectedScore S P' P₀ = ∫ y, S P' y ∂P₀ := by unfold expectedScore; rfl

/-- The statistical divergence $d_{\mathcal{S}}(P', P_0) = \mathcal{S}(P', P_0) -
\mathcal{S}(P_0, P_0)$ induced by a scoring rule $S$. -/
noncomputable def scoreDivergence (S : Measure 𝓧 → 𝓧 → ℝ) (P' P₀ : Measure 𝓧) : ℝ :=
  expectedScore S P' P₀ - expectedScore S P₀ P₀

/-- Unfolding definition of `scoreDivergence`. -/
theorem scoreDivergence_def (S : Measure 𝓧 → 𝓧 → ℝ) (P' P₀ : Measure 𝓧) :
    scoreDivergence S P' P₀ = expectedScore S P' P₀ - expectedScore S P₀ P₀ :=
  by unfold scoreDivergence; rfl

@[simp]
theorem scoreDivergence_self (S : Measure 𝓧 → 𝓧 → ℝ) (P₀ : Measure 𝓧) :
    scoreDivergence S P₀ P₀ = 0 := sub_self _

/-- A scoring rule $S$ is proper at $P_0$ if $d_{\mathcal{S}}(P', P_0) \ge 0$ for every
probability measure $P'$. -/
def IsProperScoringRule (S : Measure 𝓧 → 𝓧 → ℝ) (P₀ : Measure 𝓧) : Prop :=
  ∀ P' : Measure 𝓧, IsProbabilityMeasure P' → 0 ≤ scoreDivergence S P' P₀

/-- Unfolding characterization of `IsProperScoringRule`. -/
theorem isProperScoringRule_def (S : Measure 𝓧 → 𝓧 → ℝ) (P₀ : Measure 𝓧) :
    IsProperScoringRule S P₀ ↔
      ∀ P' : Measure 𝓧, IsProbabilityMeasure P' → 0 ≤ scoreDivergence S P' P₀ := by
  unfold IsProperScoringRule; rfl

/-- The logarithmic scoring rule $S_{\log}^{(\nu)}(P', x) = -\log(\mathrm{d}P'/\mathrm{d}\nu(x))$
relative to a reference measure $\nu$ on $\mathcal{X}$. -/
noncomputable def logScoringRule (ν : Measure 𝓧) (P' : Measure 𝓧) (x : 𝓧) : ℝ :=
  -Real.log ((P'.rnDeriv ν x).toReal)

/-- Unfolding definition of `logScoringRule`. -/
theorem logScoringRule_def (ν : Measure 𝓧) (P' : Measure 𝓧) (x : 𝓧) :
    logScoringRule ν P' x = -Real.log ((P'.rnDeriv ν x).toReal) := by
  unfold logScoringRule; rfl

/-- The $m$-particle empirical predictive loss
$\mathsf{L}_{n,m}(\theta_{1:m}) = S_n(P_{\widehat{Q}_m(\theta_{1:m})})$. -/
noncomputable def finiteParticleLoss (P : Kernel Θ 𝓧) (S : Measure 𝓧 → 𝓧 → ℝ)
    {n m : ℕ} (x : Fin n → 𝓧) (θ : Fin m → Θ) : ℝ :=
  empiricalScore S x (inducedPredictive P (empiricalMeasure θ))

/-- Unfolding definition of `finiteParticleLoss`. -/
theorem finiteParticleLoss_def (P : Kernel Θ 𝓧) (S : Measure 𝓧 → 𝓧 → ℝ)
    {n m : ℕ} (x : Fin n → 𝓧) (θ : Fin m → Θ) :
    finiteParticleLoss P S x θ = empiricalScore S x (inducedPredictive P (empiricalMeasure θ)) :=
  by unfold finiteParticleLoss; rfl

/-- The ideal predictively oriented (PrO) variational objective
$S_n(P_Q) + \lambda_n^{-1} d_{\mathrm{KL}}(Q; \Pi)$. -/
noncomputable def proObjective (P : Kernel Θ 𝓧) (S : Measure 𝓧 → 𝓧 → ℝ)
    (π₀ : Measure Θ) (lam : ℝ) {n : ℕ} (x : Fin n → 𝓧) (Q : Measure Θ) : ℝ :=
  empiricalScore S x (inducedPredictive P Q) + (klDiv Q π₀).toReal / lam

/-- Unfolding definition of `proObjective`. -/
theorem proObjective_def (P : Kernel Θ 𝓧) (S : Measure 𝓧 → 𝓧 → ℝ)
    (π₀ : Measure Θ) (lam : ℝ) {n : ℕ} (x : Fin n → 𝓧) (Q : Measure Θ) :
    proObjective P S π₀ lam x Q =
      empiricalScore S x (inducedPredictive P Q) + (klDiv Q π₀).toReal / lam :=
  by unfold proObjective; rfl

/-- The $m$-particle linear variational objective
$\int \mathsf{L}_{n,m}(\theta_{1:m})\,\mathrm{d}Q_m(\theta_{1:m}) +
(m\lambda_n)^{-1} d_{\mathrm{KL}}(Q_m; \Pi^{\otimes m})$. -/
noncomputable def particleObjective (P : Kernel Θ 𝓧) (S : Measure 𝓧 → 𝓧 → ℝ)
    (π₀ : Measure Θ) (lam : ℝ) {n m : ℕ} (x : Fin n → 𝓧)
    (Qm : Measure (Fin m → Θ)) : ℝ :=
  (∫ θ, finiteParticleLoss P S x θ ∂Qm) +
    (klDiv Qm (productPrior m π₀)).toReal / ((m : ℝ) * lam)

/-- Unfolding definition of `particleObjective`. -/
theorem particleObjective_def (P : Kernel Θ 𝓧) (S : Measure 𝓧 → 𝓧 → ℝ)
    (π₀ : Measure Θ) (lam : ℝ) {n m : ℕ} (x : Fin n → 𝓧)
    (Qm : Measure (Fin m → Θ)) :
    particleObjective P S π₀ lam x Qm =
      (∫ θ, finiteParticleLoss P S x θ ∂Qm) +
        (klDiv Qm (productPrior m π₀)).toReal / ((m : ℝ) * lam) :=
  by unfold particleObjective; rfl

/-- The finite-particle Gibbs measure
$Q_{n,m} \propto \exp(-m \lambda_n \mathsf{L}_{n,m}(\theta_{1:m}))\,\Pi^{\otimes m}$, built
directly on `ProbabilityTheory.gibbsPosterior`. -/
noncomputable def particleProGibbs (P : Kernel Θ 𝓧) (S : Measure 𝓧 → 𝓧 → ℝ)
    (π₀ : Measure Θ) (lam : ℝ) {n m : ℕ} (x : Fin n → 𝓧) : Measure (Fin m → Θ) :=
  gibbsPosterior (productPrior m π₀) (fun θ ↦ (m : ℝ) * lam * finiteParticleLoss P S x θ)

/-- Unfolding definition of `particleProGibbs`. -/
theorem particleProGibbs_def (P : Kernel Θ 𝓧) (S : Measure 𝓧 → 𝓧 → ℝ)
    (π₀ : Measure Θ) (lam : ℝ) {n m : ℕ} (x : Fin n → 𝓧) :
    particleProGibbs P S π₀ lam x =
      gibbsPosterior (productPrior m π₀) (fun θ ↦ (m : ℝ) * lam * finiteParticleLoss P S x θ) :=
  by unfold particleProGibbs; rfl

/-- The particle PrO posterior $\overline{Q}_{n,m} = \frac{1}{m}\sum_{j=1}^m Q_{n,m}^{(j)}$,
defined as the common one-particle marginal of `particleProGibbs`. -/
noncomputable def particleProPosterior (P : Kernel Θ 𝓧) (S : Measure 𝓧 → 𝓧 → ℝ)
    (π₀ : Measure Θ) (lam : ℝ) {n : ℕ} (m : ℕ) (x : Fin n → 𝓧) : Measure Θ :=
  meanParticleMarginal (particleProGibbs (m := m) P S π₀ lam x)

/-- Unfolding definition of `particleProPosterior`. -/
theorem particleProPosterior_def (P : Kernel Θ 𝓧) (S : Measure 𝓧 → 𝓧 → ℝ)
    (π₀ : Measure Θ) (lam : ℝ) {n : ℕ} (m : ℕ) (x : Fin n → 𝓧) :
    particleProPosterior P S π₀ lam m x =
      meanParticleMarginal (particleProGibbs (m := m) P S π₀ lam x) := by
  unfold particleProPosterior; rfl

/-- The finite-particle bias
$\beta_{n,m}(Q) = \int \mathsf{L}_{n,m}(\theta_{1:m})\,\mathrm{d}Q^{\otimes m}(\theta_{1:m})
- S_n(P_Q)$. -/
noncomputable def finiteParticleBias (P : Kernel Θ 𝓧) (S : Measure 𝓧 → 𝓧 → ℝ)
    {n : ℕ} (m : ℕ) (x : Fin n → 𝓧) (Q : Measure Θ) : ℝ :=
  (∫ θ, finiteParticleLoss P S x θ ∂productPrior m Q) -
    empiricalScore S x (inducedPredictive P Q)

/-- Unfolding definition of `finiteParticleBias`. -/
theorem finiteParticleBias_def (P : Kernel Θ 𝓧) (S : Measure 𝓧 → 𝓧 → ℝ)
    {n : ℕ} (m : ℕ) (x : Fin n → 𝓧) (Q : Measure Θ) :
    finiteParticleBias P S m x Q =
      (∫ θ, finiteParticleLoss P S x θ ∂productPrior m Q) -
        empiricalScore S x (inducedPredictive P Q) := by unfold finiteParticleBias; rfl

/-- The Bregman divergence $\mathcal{B}_n(Q, Q') = S_n(P_Q) - S_n(P_{Q'}) -
\int g_n(\theta)\,\mathrm{d}(Q - Q')(\theta)$ induced by a first variation $g_n$ of
$Q \mapsto S_n(P_Q)$ at $Q'$. -/
noncomputable def bregmanScoreDiv (P : Kernel Θ 𝓧) (S : Measure 𝓧 → 𝓧 → ℝ)
    (g : Θ → ℝ) {n : ℕ} (x : Fin n → 𝓧) (Q Q' : Measure Θ) : ℝ :=
  empiricalScore S x (inducedPredictive P Q) - empiricalScore S x (inducedPredictive P Q') -
    ((∫ θ, g θ ∂Q) - (∫ θ, g θ ∂Q'))

/-- Unfolding definition of `bregmanScoreDiv`. -/
theorem bregmanScoreDiv_def (P : Kernel Θ 𝓧) (S : Measure 𝓧 → 𝓧 → ℝ)
    (g : Θ → ℝ) {n : ℕ} (x : Fin n → 𝓧) (Q Q' : Measure Θ) :
    bregmanScoreDiv P S g x Q Q' =
      empiricalScore S x (inducedPredictive P Q) - empiricalScore S x (inducedPredictive P Q') -
        ((∫ θ, g θ ∂Q) - (∫ θ, g θ ∂Q')) := by unfold bregmanScoreDiv; rfl

@[simp]
theorem bregmanScoreDiv_self (P : Kernel Θ 𝓧) (S : Measure 𝓧 → 𝓧 → ℝ)
    (g : Θ → ℝ) {n : ℕ} (x : Fin n → 𝓧) (Q : Measure Θ) :
    bregmanScoreDiv P S g x Q Q = 0 := by
  simp [bregmanScoreDiv_def]

/-- Characterization of $g : \Theta \to \mathbb{R}$ as a supporting subgradient / first
variation of $Q \mapsto S_n(P_Q)$ at $Q_n$ on $\mathcal{P}_\Pi(\Theta)$: the induced Bregman
divergence $\mathcal{B}_n(Q, Q_n)$ is nonnegative for all $Q \in \mathcal{P}_\Pi(\Theta)$. -/
def IsFirstVariationOfScore (P : Kernel Θ 𝓧) (S : Measure 𝓧 → 𝓧 → ℝ)
    (π₀ Qₙ : Measure Θ) (g : Θ → ℝ) {n : ℕ} (x : Fin n → 𝓧) : Prop :=
  ∀ Q : Measure Θ, IsProbabilityMeasure Q → klDiv Q π₀ ≠ ∞ →
    0 ≤ bregmanScoreDiv P S g x Q Qₙ

/-- Unfolding characterization of `IsFirstVariationOfScore`. -/
theorem isFirstVariationOfScore_def (P : Kernel Θ 𝓧) (S : Measure 𝓧 → 𝓧 → ℝ)
    (π₀ Qₙ : Measure Θ) (g : Θ → ℝ) {n : ℕ} (x : Fin n → 𝓧) :
    IsFirstVariationOfScore P S π₀ Qₙ g x ↔
      ∀ Q : Measure Θ, IsProbabilityMeasure Q → klDiv Q π₀ ≠ ∞ →
        0 ≤ bregmanScoreDiv P S g x Q Qₙ := by
  unfold IsFirstVariationOfScore; rfl

end ScoringRulesAndObjectives

section PaperAssumptions

universe u

/-- **Assumption 1**: $S(\cdot, x)$ is convex on probability measures
for every $x \in \mathcal{X}$ (including probability-kernel mixtures $K \circₘ \mu$), and
$d_{\mathcal{S}}(\cdot, \cdot)$ is jointly convex on pairs of probability measures. -/
structure IsConvexScoringRule {𝓧 : Type u} [MeasurableSpace 𝓧]
    (S : Measure 𝓧 → 𝓧 → ℝ) : Prop where
  score_convex : ∀ (x : 𝓧) (P₁ P₂ : Measure 𝓧) [IsProbabilityMeasure P₁]
    [IsProbabilityMeasure P₂] {a b : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 →
      S (ENNReal.ofReal a • P₁ + ENNReal.ofReal b • P₂) x ≤ a * S P₁ x + b * S P₂ x
  score_kernel_jensen : ∀ {Ω : Type u} [MeasurableSpace Ω] (K : Kernel Ω 𝓧) [IsMarkovKernel K]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (x : 𝓧),
    Integrable (fun ω ↦ S (K ω) x) μ → S (K ∘ₘ μ) x ≤ ∫ ω, S (K ω) x ∂μ
  div_jointly_convex : ∀ (P₁ P₂ P₀₁ P₀₂ : Measure 𝓧) [IsProbabilityMeasure P₁]
    [IsProbabilityMeasure P₂] [IsProbabilityMeasure P₀₁] [IsProbabilityMeasure P₀₂]
    {a b : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 →
      scoreDivergence S (ENNReal.ofReal a • P₁ + ENNReal.ofReal b • P₂)
        (ENNReal.ofReal a • P₀₁ + ENNReal.ofReal b • P₀₂) ≤
          a * scoreDivergence S P₁ P₀₁ + b * scoreDivergence S P₂ P₀₂

section GeneralAssumptions

variable {Θ 𝓧 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝓧]

/-- **Assumption 2**: the finite-particle bias
satisfies $\beta_{n,m}(Q) \le C \cdot M_n(Q) / m$ with $M_n(Q) > 0$ (where $M_n(Q)$ may depend on
the observed sample $x_{1:n}$) for all $Q \in \mathcal{P}(\Theta)$ and $m \ge 1$. -/
def HasVanishingParticleBias (P : Kernel Θ 𝓧) (S : Measure 𝓧 → 𝓧 → ℝ)
    (M : ∀ n : ℕ, (Fin n → 𝓧) → Measure Θ → ℝ) (C : ℝ) : Prop :=
  0 < C ∧ ∀ (n m : ℕ), 0 < m → ∀ (x : Fin n → 𝓧) (Q : Measure Θ) [IsProbabilityMeasure Q],
    0 < M n x Q ∧ finiteParticleBias P S m x Q ≤ C * M n x Q / (m : ℝ)

/-- Unfolding characterization of `HasVanishingParticleBias`. -/
theorem hasVanishingParticleBias_def (P : Kernel Θ 𝓧) (S : Measure 𝓧 → 𝓧 → ℝ)
    (M : ∀ n : ℕ, (Fin n → 𝓧) → Measure Θ → ℝ) (C : ℝ) :
    HasVanishingParticleBias P S M C ↔
      0 < C ∧ ∀ (n m : ℕ), 0 < m → ∀ (x : Fin n → 𝓧) (Q : Measure Θ) [IsProbabilityMeasure Q],
        0 < M n x Q ∧ finiteParticleBias P S m x Q ≤ C * M n x Q / (m : ℝ) := by
  unfold HasVanishingParticleBias; rfl

/-- **Assumption 3**: uniform empirical process concentration
$\mathbb{E}_{X \sim P_0^{\otimes n}}[\sup_{Q \in \mathcal{P}_\Pi} |S_n(P_Q) -
\mathcal{S}(P_Q, P_0)|] \le C_{\mathrm{ent}} r_n$ with $r_n > 0$, $r_n \to 0$, and pointwise
bounded integrable supremum envelope. -/
structure HasUniformScoreConcentration (P : Kernel Θ 𝓧) (S : Measure 𝓧 → 𝓧 → ℝ)
    (π₀ : Measure Θ) (P₀ : Measure 𝓧) (r : ℕ → ℝ) (C_ent : ℝ) : Prop where
  rate_pos : ∀ n : ℕ, 0 < r n
  rate_tendsto : Tendsto r atTop (nhds 0)
  const_pos : 0 < C_ent
  sup_bddAbove : ∀ (n : ℕ), 0 < n → ∀ x : Fin n → 𝓧,
    BddAbove {d : ℝ | ∃ Q : Measure Θ, IsProbabilityMeasure Q ∧ klDiv Q π₀ ≠ ∞ ∧
      d = |empiricalScore S x (inducedPredictive P Q) -
        expectedScore S (inducedPredictive P Q) P₀|}
  sup_integrable : ∀ (n : ℕ), 0 < n →
    Integrable (fun x : Fin n → 𝓧 ↦
      sSup {d : ℝ | ∃ Q : Measure Θ, IsProbabilityMeasure Q ∧ klDiv Q π₀ ≠ ∞ ∧
        d = |empiricalScore S x (inducedPredictive P Q) -
          expectedScore S (inducedPredictive P Q) P₀|})
      (Measure.pi fun _ : Fin n ↦ P₀)
  uniform_bound : ∀ n : ℕ, 0 < n →
    (∫ x : Fin n → 𝓧,
      sSup {d : ℝ | ∃ Q : Measure Θ, IsProbabilityMeasure Q ∧ klDiv Q π₀ ≠ ∞ ∧
        d = |empiricalScore S x (inducedPredictive P Q) -
          expectedScore S (inducedPredictive P Q) P₀|}
      ∂(Measure.pi fun _ : Fin n ↦ P₀)) ≤ C_ent * r n

/-- **Assumption 4**: existence of a population
predictive minimizer $Q^\star \in \arg\inf_{Q \in \mathcal{P}(\Theta)} d_{\mathcal{S}}(P_Q, P_0)$
with $d_{\mathrm{KL}}(Q^\star; \Pi) < \infty$ and $\mathbb{E}_0[M_n(Q^\star)] \le C_M < \infty$. -/
structure HasOptimalPredictivePriorKL (P : Kernel Θ 𝓧) (S : Measure 𝓧 → 𝓧 → ℝ)
    (π₀ : Measure Θ) (P₀ : Measure 𝓧) (M : ∀ n : ℕ, (Fin n → 𝓧) → Measure Θ → ℝ)
    (Q_star : Measure Θ) (C_M : ℝ) : Prop where
  isProb : IsProbabilityMeasure Q_star
  isMinimizer : ∀ Q : Measure Θ, IsProbabilityMeasure Q →
    scoreDivergence S (inducedPredictive P Q_star) P₀ ≤
      scoreDivergence S (inducedPredictive P Q) P₀
  kl_ne_top : klDiv Q_star π₀ ≠ ∞
  bias_moment_integrable : ∀ n : ℕ, 0 < n →
    Integrable (fun x : Fin n → 𝓧 ↦ M n x Q_star) (Measure.pi fun _ : Fin n ↦ P₀)
  bias_moment_bdd : ∀ n : ℕ, 0 < n →
    (∫ x : Fin n → 𝓧, M n x Q_star ∂(Measure.pi fun _ : Fin n ↦ P₀)) ≤ C_M

/-- **Assumption B.1**: existence of a population KL minimizer
$Q^\star \in \arg\inf_{Q \in \mathcal{P}(\Theta)} d_{\mathrm{KL}}(P_0; P_Q)$ with
$d_{\mathrm{KL}}(Q^\star; \Pi) < \infty$ and finite fourth-moment weight condition
$M(Q^\star) \le C_{\log} < \infty$ for the positive model densities $p_\theta(x)$ and data density
$p_0(x)$ with respect to a $\sigma$-finite reference measure $\nu$ on $\mathcal{X}$. -/
structure HasLogScoreMomentCondition (p : Θ → 𝓧 → ℝ) (p₀ : 𝓧 → ℝ)
    (ν : Measure 𝓧) [SigmaFinite ν] (π₀ Q_star : Measure Θ) (C_log : ℝ) : Prop where
  isProb : IsProbabilityMeasure Q_star
  p_pos : ∀ θ x, 0 < p θ x
  p_int_one : ∀ θ, Integrable (p θ) ν ∧ ∫ x, p θ x ∂ν = 1
  p₀_nonneg : ∀ x, 0 ≤ p₀ x
  p₀_int_one : Integrable p₀ ν ∧ ∫ x, p₀ x ∂ν = 1
  p_meas : Measurable (Function.uncurry p)
  p₀_meas : Measurable p₀
  kl_minimizer : ∀ Q : Measure Θ, IsProbabilityMeasure Q →
    klDiv (ν.withDensity fun x ↦ ENNReal.ofReal (p₀ x))
        (inducedPredictive (densityKernel ν p) Q_star) ≤
      klDiv (ν.withDensity fun x ↦ ENNReal.ofReal (p₀ x))
        (inducedPredictive (densityKernel ν p) Q)
  kl_ne_top : klDiv Q_star π₀ ≠ ∞
  p_int_star : ∀ x, Integrable (fun θ ↦ p θ x) Q_star
  w4_integrable : ∀ x, Integrable (fun θ ↦ (p θ x / ∫ θ', p θ' x ∂Q_star) ^ 4) Q_star
  log_w4_integrable : ∀ x,
    Integrable (fun θ ↦ (Real.log (p θ x / ∫ θ', p θ' x ∂Q_star)) ^ 4) Q_star
  moment_integrable :
    Integrable (fun x ↦
      (∫ θ, (p θ x / ∫ θ', p θ' x ∂Q_star) ^ 4 ∂Q_star) ^ ((1 : ℝ) / 2) *
        (∫ θ, (Real.log (p θ x / ∫ θ', p θ' x ∂Q_star)) ^ 4 ∂Q_star) ^ ((1 : ℝ) / 4) + 1)
      (ν.withDensity fun x ↦ ENNReal.ofReal (p₀ x))
  moment_bdd :
    (∫ x,
      ((∫ θ, (p θ x / ∫ θ', p θ' x ∂Q_star) ^ 4 ∂Q_star) ^ ((1 : ℝ) / 2) *
        (∫ θ, (Real.log (p θ x / ∫ θ', p θ' x ∂Q_star)) ^ 4 ∂Q_star) ^ ((1 : ℝ) / 4) + 1)
      ∂(ν.withDensity fun x ↦ ENNReal.ofReal (p₀ x))) ≤ C_log

/-- **Assumption B.2**: exact predictive recoverability
$P_{Q^\star} = P_0$, local Lipschitz continuity
$\mathsf{d}_1(Q, Q') \le C\,\mathsf{d}_2(P_Q, P_{Q'})$, and power comparison
$\mathsf{d}_2(P_Q, P_{Q'})^a \le K\,D(P_Q, P_{Q'})$ with $a \ge 1$. -/
structure HasPosteriorIdentifiabilityLipschitz (P : Kernel Θ 𝓧) (P₀ : Measure 𝓧)
    (π₀ Q_star : Measure Θ) (d₁ : Measure Θ → Measure Θ → ℝ)
    (d₂ D : Measure 𝓧 → Measure 𝓧 → ℝ)
    (C ε a K : ℝ) : Prop where
  isProb : IsProbabilityMeasure Q_star
  kl_ne_top : klDiv Q_star π₀ ≠ ∞
  predictive_eq : inducedPredictive P Q_star = P₀
  d₁_nonneg : ∀ Q Q', 0 ≤ d₁ Q Q'
  d₂_nonneg : ∀ P₁ P₂, 0 ≤ d₂ P₁ P₂
  D_nonneg : ∀ P₁ P₂, 0 ≤ D P₁ P₂
  const_nonneg : 0 ≤ C
  eps_pos : 0 < ε
  exp_ge_one : 1 ≤ a
  scale_pos : 0 < K
  local_lip : ∀ Q : Measure Θ, IsProbabilityMeasure Q →
    d₂ (inducedPredictive P Q) (inducedPredictive P Q_star) ≤ ε →
      d₁ Q Q_star ≤ C * d₂ (inducedPredictive P Q) (inducedPredictive P Q_star)
  power_dom : ∀ Q : Measure Θ, IsProbabilityMeasure Q →
    (d₂ (inducedPredictive P Q) (inducedPredictive P Q_star)) ^ a ≤
      K * D (inducedPredictive P Q) (inducedPredictive P Q_star)

/-- **Assumption D.1**: Wasserstein smoothness of the parameter gradient
$\nabla_\theta \delta S_n(P_\mu)(\theta) = \nabla_{\mathrm{W}_2} S_n(P_\mu)(\theta)$ over
$\mathcal{P}_2(E)$ (`TauCeti.HasFiniteMoment 2`) and uniform log-Sobolev inequality constant
$\overline{C}_{\mathrm{LSI}, n}$ for the ideal PrO posterior $Q_n$ and proximal Gibbs measures
$Q_n^\mu$ (`\mu \in \mathcal{P}_2(E)$). -/
structure HasPoCRegularity {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (π₀ Qₙ : Measure E) (δS : Measure E → E → ℝ)
    (L_n C_bar lam_n : ℝ) : Prop where
  L_nonneg : 0 ≤ L_n
  C_pos : 0 < C_bar
  lam_pos : 0 < lam_n
  diff_δS : ∀ (μ : Measure E) [IsProbabilityMeasure μ],
    TauCeti.HasFiniteMoment 2 μ → Differentiable ℝ (δS μ)
  fderiv_lip : ∀ (μ μ' : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'],
    TauCeti.HasFiniteMoment 2 μ → TauCeti.HasFiniteMoment 2 μ' →
    ∀ (θ θ' : E),
      ‖fderiv ℝ (δS μ) θ - fderiv ℝ (δS μ') θ'‖ ≤
        L_n * (‖θ - θ'‖ + (TauCeti.wassersteinEDist 1 μ μ').toReal)
  lsi_Qn : Qₙ.LogSobolevInequality C_bar
  lsi_proximal : ∀ (μ : Measure E) [IsProbabilityMeasure μ],
    TauCeti.HasFiniteMoment 2 μ →
    (gibbsPosterior π₀ fun θ ↦ lam_n * δS μ θ).LogSobolevInequality C_bar

end GeneralAssumptions

end PaperAssumptions

end Papers.arxiv_2610_01818
