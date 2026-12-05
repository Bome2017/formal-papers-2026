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

public import PaperLib.MeasureTheory.OptimalTransport.IntegralProbabilityMetric.Basic
public import PaperLib.Probability.StatisticalMechanics.LocalSpecification
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import TauCeti.Analysis.PositiveDefinite.Kernel.MeanEmbedding
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein
public import TauCeti.Probability.Kernel.Composition.Power

/-!
# Integral Probability Metrics, Banach Duality, and Uniform MMD Relaxation

This module formalizes the integral probability metric (IPM) preliminaries, Banach-space contraction
duality, Hilbert-space feature maps, Bochner mean embeddings, and uniform geometric maximum mean
discrepancy (MMD) relaxation from Sections 2 and 3.1 of Kachaiev, Brogat-Motte, Villa, and Rosasco
(`arXiv:2610.13916v1`), reusing `MeasureTheory.ipmEDist`, `MeasureTheory.ipmDist`, and
`ProbabilityTheory.probTvDist`:

1. **Integral probability metrics**: scaling and constant-shift comparison
   $\mathcal{F}_1 \subseteq \Lambda \mathcal{F}_2 + \mathbb{R}\mathbf{1}$ for
   `MeasureTheory.ipmEDist`, the $[0, 1]$-measurable total variation representation
   (`tvTestClass`, `ProbabilityTheory.probTvDist`), and Kantorovich--Rubinstein duality for the
   anchored $1$-Lipschitz class (`anchoredLipClass`).
2. **Comparison and uniform Markov relaxation (`IsBoundedMeasurableClass`)**:
   equivalence between worst-case point-mass initialization and worst-case probability-measure
   initialization, and uniform $n$-step geometric relaxation from one-step contraction.
3. **Banach-space contraction and dual IPM (`fixedPointSubmodule`,
   `banachUnitBallClass`)**: centered kernel invariance under a fixed-point projector
   $Q \circ T = Q$ and one-step contraction in the unit-ball dual IPM.
4. **Feature maps, mean embeddings, and uniform MMD relaxation (`featureEval`,
   `featureTestClass`, `mmdEDist`, `mmd`, `meanEmbedding`, `IsUniformMMDRelaxed`,
   `mmdRelaxationScale`)**: Bochner Hilbert-duality identity
   $\mathrm{MMD}_\phi(\mu, \nu) = \|m_\phi(\mu) - m_\phi(\nu)\|_{\mathcal{H}}$, scalar `RKHS` and
   Kolmogorov-space bridges, affine transformation bounds and translation invariance, uniform
   boundedness and $L^2$ integrability under uniform MMD relaxation, convergence of arbitrary
   initial laws, uniqueness of invariant probability measures under injective mean embeddings, and
   sufficiency of one-step MMD contraction for bounded feature maps.

## Main declarations

- `tvTestClass`, `anchoredLipClass`: canonical $[0, 1]$-measurable total-variation and anchored
  $W_1$ test classes.
- `ipmEDist_tvTestClass_eq_ofReal_probTvDist`, `ipmDist_tvTestClass_eq_probTvDist`,
  `ipmEDist_anchoredLipClass_eq_wassersteinEDist`: exact TV and $W_1$ IPM representations.
- `IsBoundedMeasurableClass`, `ipmEDist_le_mul_of_isBoundedMeasurableClass`,
  `ipmEDist_pow_le_of_isBoundedMeasurableClass`, `iSup_ipmEDist_pow_comp_eq`,
  `iSup_ipmEDist_pow_le_of_contraction`, `ipmDist_pow_le_of_contraction`:
  comparison, initial-distribution reduction, and contraction-to-relaxation properties of IPMs.
- `fixedPointSubmodule`, `banachUnitBallClass`,
  `ipmEDist_banachUnitBallClass_comp_le`: Banach fixed-point complement invariance and
  one-step dual IPM contraction.
- `featureEval`, `featureTestClass`, `mmdEDist`, `mmd`, `meanEmbedding`,
  `mmdEDist_eq_ofReal_norm_sub`, `mmd_eq_norm_meanEmbedding_sub`:
  feature-induced MMD and Bochner mean-embedding norm identity.
- `mmd_affine_le`, `mmd_add_const`, `IsUniformMMDRelaxed`, `mmdRelaxationScale`,
  `IsUniformMMDRelaxed.norm_sub_meanEmbedding_le`, `IsUniformMMDRelaxed.memLp`,
  `IsUniformMMDRelaxed.mmd_pow_comp_le`, `IsUniformMMDRelaxed.tendsto_mmd_pow_comp`,
  `IsUniformMMDRelaxed.invariant_unique`, `isUniformMMDRelaxed_of_oneStep_contraction`:
  affine MMD comparison and uniform geometric MMD relaxation theory.

## Source correspondence

- `background.tex`:
  - `\label{eq:ipm-definition}`: `MeasureTheory.ipmEDist`, `MeasureTheory.ipmDist`.
  - `\label{eq:tv-ipm-def}`: `tvTestClass`, `ProbabilityTheory.probTvDist`,
    `ipmEDist_tvTestClass_eq_ofReal_probTvDist`, `ipmDist_tvTestClass_eq_probTvDist`.
  - Anchored Lipschitz / Kantorovich--Rubinstein IPM (`background.tex:55-67`):
    `anchoredLipClass`, `ipmEDist_anchoredLipClass_eq_wassersteinEDist`.
  - `\label{prop:ipm-comparison-relaxation}` (`\label{eq:ipm-comparison-scaled}`,
    `\label{eq:weaker-ipm-uniform-convergence}`,
    `\label{eq:ipm-uniform-initial-distributions}`,
    `\label{eq:ipm-one-step-toward-invariant}`,
    `\label{eq:ipm-contraction-uniform-relaxation}`):
    `IsBoundedMeasurableClass`, `ipmEDist_le_mul_of_isBoundedMeasurableClass`,
    `ipmEDist_pow_le_of_isBoundedMeasurableClass`, `iSup_ipmEDist_pow_comp_eq`,
    `iSup_ipmEDist_pow_le_of_contraction`, `ipmDist_pow_le_of_contraction`.
  - `\label{eq:fixed-point-decomposition}`, `\label{eq:banach-space-contraction}`,
    `\label{eq:d-b0-sup}`, `\label{eq:dual-ipm-contraction}`:
    `fixedPointSubmodule`, `ker_projector_invariant`,
    `fixedPointSubmodule_eq_range_of_contraction`,
    `banachUnitBallClass`, `ipmEDist_banachUnitBallClass_comp_le`,
    `ipmEDist_banachUnitBallClass_comp_invariant_le`,
    `ipmEDist_banachUnitBallClass_le_of_sup_bound`.
- `uniform_relaxation.tex`:
  - `\label{eq:canonical-map-def}`, `\label{eq:s-phi-def}`, Bochner MMD duality
    (`uniform_relaxation.tex:4-48`): `featureEval`, `featureTestClass`,
    `mmdEDist`, `mmd`, `meanEmbedding`,
    `mmdEDist_eq_ofReal_norm_sub`, `mmd_eq_norm_meanEmbedding_sub`,
    `featureEval_rkhsKerFun_apply`, `featureTestClass_rkhsKerFun`,
    `meanEmbedding_kolmogorovFeature_eq`.
  - `\label{prop:mmd-affine-transformation}` (`\label{eq:mmd-affine-comparison}`):
    `meanEmbedding_affine`, `mmd_affine_le`, `mmd_add_const`, `mmd_sub_const`.
  - `\label{ass:uniform-mmd-ergodicity}`, `\label{eq:mu-0-cond}`, `\label{eq:relaxation-mmd-c}`,
    `\label{eq:mmd-one-step-contraction}`, `\label{eq:mmd-one-step-contraction-kappa}`:
    `IsUniformMMDRelaxed`, `mmdRelaxationScale`,
    `IsUniformMMDRelaxed.of_norm_le`, `IsUniformMMDRelaxed.norm_sub_meanEmbedding_le`,
    `IsUniformMMDRelaxed.norm_le`, `IsUniformMMDRelaxed.memLp`,
    `IsUniformMMDRelaxed.mmd_pow_comp_le`, `isUniformMMDRelaxed_iff_forall_prob_comp`,
    `IsUniformMMDRelaxed.tendsto_mmd_pow_comp`, `IsUniformMMDRelaxed.invariant_unique`,
    `isUniformMMDRelaxed_of_oneStep_contraction`.
-/

@[expose] public section

open Filter ProbabilityTheory Set
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2610_13916

open MeasureTheory

/-! ### 1. Integral probability metrics -/

section IPM

variable {X : Type*} [MeasurableSpace X]

/-- Scaling and constant-shift comparison for IPMs: if every $f \in \mathcal{F}_1$ has the form
$f = \Lambda g + c$ with $g \in \mathcal{F}_2$ integrable against two probability measures $\mu$
and $\nu$, then $d_{\mathcal{F}_1}(\mu, \nu) \le \Lambda d_{\mathcal{F}_2}(\mu, \nu)$. -/
theorem ipmEDist_le_ofReal_mul_of_forall_eq_mul_add {ℱ₁ ℱ₂ : Set (X → ℝ)} {Λ : ℝ} (hΛ : 0 ≤ Λ)
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hint : ∀ g ∈ ℱ₂, Integrable g μ ∧ Integrable g ν)
    (hsub : ∀ f ∈ ℱ₁, ∃ g ∈ ℱ₂, ∃ c : ℝ, f = fun x ↦ Λ * g x + c) :
    ipmEDist ℱ₁ μ ν ≤ ENNReal.ofReal Λ * ipmEDist ℱ₂ μ ν := by
  refine ipmEDist_le fun f hf ↦ ?_
  obtain ⟨g, hg, c, rfl⟩ := hsub f hf
  obtain ⟨hgμ, hgν⟩ := hint g hg
  have hfμ : Integrable (fun x ↦ Λ * g x + c) μ := (hgμ.const_mul Λ).add (integrable_const c)
  have hfν : Integrable (fun x ↦ Λ * g x + c) ν := (hgν.const_mul Λ).add (integrable_const c)
  refine ⟨hfμ, hfν, ?_⟩
  have hdiff :
      (∫ x, (Λ * g x + c) ∂μ - ∫ x, (Λ * g x + c) ∂ν) =
        Λ * (∫ x, g x ∂μ - ∫ x, g x ∂ν) := by
    rw [integral_add (hgμ.const_mul Λ) (integrable_const c),
      integral_add (hgν.const_mul Λ) (integrable_const c),
      integral_const_mul, integral_const_mul, integral_const, integral_const]
    simp only [probReal_univ, one_smul]
    ring
  rw [hdiff, abs_mul, abs_of_nonneg hΛ, ENNReal.ofReal_mul hΛ]
  exact mul_le_mul_right (le_ipmEDist hg hgμ hgν) _

end IPM

/-! ### 2. Total variation IPM and anchored $1$-Lipschitz ($W_1$) IPM -/

section TVAndWasserstein

section TV

variable {X : Type*} [MeasurableSpace X]

variable (X) in
/-- The $[0, 1]$-valued measurable test-function class
$\mathcal{F}_{\mathrm{TV}} := \{f : X \to [0, 1] \mid f \text{ is measurable}\}$. -/
def tvTestClass : Set (X → ℝ) :=
  {f | Measurable f ∧ ∀ x, f x ∈ Set.Icc (0 : ℝ) 1}

variable (X) in
/-- Definitional unfolding of `tvTestClass`. -/
theorem tvTestClass_def :
    tvTestClass X = {f | Measurable f ∧ ∀ x, f x ∈ Set.Icc (0 : ℝ) 1} :=
  rfl

@[simp, grind =]
theorem mem_tvTestClass_iff {f : X → ℝ} :
    f ∈ tvTestClass X ↔ Measurable f ∧ ∀ x, f x ∈ Set.Icc (0 : ℝ) 1 :=
  Iff.rfl

/-- Total variation IPM representation: for probability measures $\mu$ and $\nu$, the IPM over
`tvTestClass X` equals `ENNReal.ofReal (probTvDist μ ν)`. -/
theorem ipmEDist_tvTestClass_eq_ofReal_probTvDist (μ ν : Measure X) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    ipmEDist (tvTestClass X) μ ν = ENNReal.ofReal (probTvDist μ ν) := by
  have h_le : ipmEDist (tvTestClass X) μ ν ≤ ENNReal.ofReal (probTvDist μ ν) := by
    refine ipmEDist_le fun f hf ↦ ?_
    obtain ⟨hf_meas, hf_Icc⟩ := hf
    have hint (ρ : Measure X) [IsFiniteMeasure ρ] : Integrable f ρ :=
      Integrable.of_bound hf_meas.aestronglyMeasurable 1 (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hf_Icc x).1]
        exact (hf_Icc x).2)
    refine ⟨hint μ, hint ν, ?_⟩
    set d := μ.toSignedMeasure - ν.toSignedMeasure
    set j := d.toJordanDecomposition
    have hbal : μ + j.negPart = ν + j.posPart := by
      ext A hA
      have hd := d.apply_eq_posPart_real_sub_negPart_real hA
      rw [Measure.toSignedMeasure_sub_apply hA] at hd
      have hreal : (μ + j.negPart).real A = (ν + j.posPart).real A := by
        rw [measureReal_add_apply, measureReal_add_apply]
        linarith
      rwa [measureReal_def, measureReal_def,
        ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)] at hreal
    have hsum : ∫ x, f x ∂μ + ∫ x, f x ∂j.negPart = ∫ x, f x ∂ν + ∫ x, f x ∂j.posPart := by
      rw [← integral_add_measure (hint μ) (hint j.negPart), hbal,
        integral_add_measure (hint ν) (hint j.posPart)]
    have hdiff : ∫ x, f x ∂μ - ∫ x, f x ∂ν = ∫ x, f x ∂j.posPart - ∫ x, f x ∂j.negPart := by
      linarith
    have hbnd (ρ : Measure X) [IsFiniteMeasure ρ] :
        0 ≤ ∫ x, f x ∂ρ ∧ ∫ x, f x ∂ρ ≤ ρ.real univ :=
      ⟨integral_nonneg fun x ↦ (hf_Icc x).1,
        (integral_mono (hint ρ) (integrable_const 1) fun x ↦ (hf_Icc x).2).trans_eq (by simp)⟩
    have hneg_real : j.negPart.real univ = j.posPart.real univ := by
      have hu : (μ + j.negPart).real univ = (ν + j.posPart).real univ := by rw [hbal]
      rw [measureReal_add_apply, measureReal_add_apply, probReal_univ (μ := μ),
        probReal_univ (μ := ν)] at hu
      linarith
    have hpos_eq : j.posPart univ = j.negPart univ :=
      (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hneg_real.symm
    have htv_eq : probTvDist μ ν = j.posPart.real univ := by
      rw [probTvDist_def, tvDist, etvDist_eq_posPart_univ_add_negPart_univ]
      change (1 / 2 : ℝ) * (j.posPart univ + j.negPart univ).toReal = j.posPart.real univ
      rw [← hpos_eq, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), measureReal_def]
      ring
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hdiff, htv_eq, abs_sub_le_iff]
    exact ⟨by linarith [(hbnd j.posPart).2, (hbnd j.negPart).1],
      by linarith [(hbnd j.negPart).2, (hbnd j.posPart).1, hneg_real]⟩
  have hipm_ne_top : ipmEDist (tvTestClass X) μ ν ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top h_le
  refine le_antisymm h_le ?_
  rw [probTvDist_eq_iSup_abs_measureReal_sub]
  refine (ENNReal.ofReal_le_iff_le_toReal hipm_ne_top).mpr (ciSup_le fun A ↦ ?_)
  by_cases hA : MeasurableSet A
  · simp only [ciSup_unique, hA]
    have hf : A.indicator (1 : X → ℝ) ∈ tvTestClass X :=
      ⟨measurable_const.indicator hA, fun x ↦ by by_cases hx : x ∈ A <;> simp [hx]⟩
    have hint_ind (ρ : Measure X) [IsProbabilityMeasure ρ] :
        Integrable (A.indicator (1 : X → ℝ)) ρ :=
      (integrable_const (1 : ℝ)).indicator hA
    have hle := le_ipmEDist hf (hint_ind μ) (hint_ind ν)
    rw [integral_indicator_one hA, integral_indicator_one hA] at hle
    exact (ENNReal.ofReal_le_iff_le_toReal hipm_ne_top).mp hle
  · simp [hA]

/-- Real-valued total variation IPM identity: `ipmDist (tvTestClass X) μ ν = probTvDist μ ν` for
probability measures $\mu$ and $\nu$. -/
@[simp, grind =]
theorem ipmDist_tvTestClass_eq_probTvDist (μ ν : Measure X) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    ipmDist (tvTestClass X) μ ν = probTvDist μ ν := by
  rw [ipmDist_def, ipmEDist_tvTestClass_eq_ofReal_probTvDist,
    ENNReal.toReal_ofReal (probTvDist_nonneg μ ν)]

end TV

section AnchoredLipschitz

/-- Anchored $1$-Lipschitz test-function class
$\mathcal{F}_{\mathrm{Lip}(d)}(x_0) :=
  \{f : X \to \mathbb{R} \mid \mathrm{Lip}(f) \le 1,\; f(x_0) = 0\}$. -/
def anchoredLipClass {X : Type*} [PseudoEMetricSpace X] (x₀ : X) : Set (X → ℝ) :=
  {f | LipschitzWith 1 f ∧ f x₀ = 0}

/-- Definitional unfolding of `anchoredLipClass`. -/
theorem anchoredLipClass_def {X : Type*} [PseudoEMetricSpace X] (x₀ : X) :
    anchoredLipClass x₀ = {f | LipschitzWith 1 f ∧ f x₀ = 0} :=
  rfl

@[simp, grind =]
theorem mem_anchoredLipClass_iff {X : Type*} [PseudoEMetricSpace X] {x₀ : X} {f : X → ℝ} :
    f ∈ anchoredLipClass x₀ ↔ LipschitzWith 1 f ∧ f x₀ = 0 :=
  Iff.rfl

/-- Kantorovich--Rubinstein IPM identity for probability measures with finite first moments:
$d_{\mathcal{F}_{\mathrm{Lip}(d)}(x_0)}(\mu, \nu) = W_1(\mu, \nu)$. -/
theorem ipmEDist_anchoredLipClass_eq_wassersteinEDist_of_hasFiniteMoment
    {X : Type*} [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [StandardBorelSpace X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 1 μ) (hν : TauCeti.HasFiniteMoment 1 ν) (x₀ : X) :
    ipmEDist (anchoredLipClass x₀) μ ν = TauCeti.wassersteinEDist 1 μ ν := by
  rw [TauCeti.wassersteinEDist_one_eq_iSup_apply_eq_zero hμ hν x₀]
  refine le_antisymm
      (ipmEDist_le fun f hf ↦
        ⟨hμ.integrable_of_lipschitzWith hf.1, hν.integrable_of_lipschitzWith hf.1, ?_⟩)
      (iSup₂_le fun f hf₁ ↦ iSup_le fun hf₀ ↦ ?_)
  · rcases le_total 0 (∫ x, f x ∂μ - ∫ x, f x ∂ν) with hpos | hneg
    · rw [abs_of_nonneg hpos]
      exact le_iSup₂_of_le f hf.1 (le_iSup_of_le hf.2 le_rfl)
    · have hneg' : -(∫ x, f x ∂μ - ∫ x, f x ∂ν) = ∫ x, (-f) x ∂μ - ∫ x, (-f) x ∂ν := by
        simp only [Pi.neg_apply, integral_neg]
        ring
      rw [abs_of_nonpos hneg, hneg']
      exact le_iSup₂_of_le (-f) hf.1.neg (le_iSup_of_le (by simp [hf.2]) le_rfl)
  · refine (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans ?_
    exact le_ipmEDist (G := anchoredLipClass x₀) ⟨hf₁, hf₀⟩
      (hμ.integrable_of_lipschitzWith hf₁) (hν.integrable_of_lipschitzWith hf₁)

/-- **Kantorovich--Rubinstein IPM identity on bounded Polish Borel spaces**: for all probability
measures $\mu$ and $\nu$ and any basepoint $x_0 \in X$,
$d_{\mathcal{F}_{\mathrm{Lip}(d)}(x_0)}(\mu, \nu) = W_1(\mu, \nu)$. -/
theorem ipmEDist_anchoredLipClass_eq_wassersteinEDist
    {X : Type*} [MetricSpace X] [PolishSpace X] [BoundedSpace X] [MeasurableSpace X] [BorelSpace X]
    (x₀ : X) (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ipmEDist (anchoredLipClass x₀) μ ν = TauCeti.wassersteinEDist 1 μ ν := by
  have : Nonempty X := ⟨x₀⟩
  exact ipmEDist_anchoredLipClass_eq_wassersteinEDist_of_hasFiniteMoment
    (TauCeti.hasFiniteMoment_of_boundedSpace μ) (TauCeti.hasFiniteMoment_of_boundedSpace ν) x₀

end AnchoredLipschitz

end TVAndWasserstein

/-! ### 3. Comparison and uniform Markov relaxation of IPMs (Proposition 2.1) -/

section ComparisonAndRelaxation

variable {X : Type*} [MeasurableSpace X]

/-- Predicate asserting that $\mathcal{F} \subseteq \mathbb{R}^X$ is a nonempty class of uniformly
bounded measurable functions (where the bound may depend on $f \in \mathcal{F}$). -/
def IsBoundedMeasurableClass (ℱ : Set (X → ℝ)) : Prop :=
  ℱ.Nonempty ∧ ∀ f ∈ ℱ, Measurable f ∧ ∃ M : ℝ, ∀ x, |f x| ≤ M

/-- Definitional unfolding of `IsBoundedMeasurableClass`. -/
theorem isBoundedMeasurableClass_def (ℱ : Set (X → ℝ)) :
    IsBoundedMeasurableClass ℱ =
      (ℱ.Nonempty ∧ ∀ f ∈ ℱ, Measurable f ∧ ∃ M : ℝ, ∀ x, |f x| ≤ M) :=
  rfl

@[simp, grind =]
theorem isBoundedMeasurableClass_iff {ℱ : Set (X → ℝ)} :
    IsBoundedMeasurableClass ℱ ↔
      ℱ.Nonempty ∧ ∀ f ∈ ℱ, Measurable f ∧ ∃ M : ℝ, ∀ x, |f x| ≤ M :=
  Iff.rfl

/-- Every function in a `IsBoundedMeasurableClass` is integrable against any finite measure. -/
theorem IsBoundedMeasurableClass.integrable {ℱ : Set (X → ℝ)} (hℱ : IsBoundedMeasurableClass ℱ)
    {f : X → ℝ} (hf : f ∈ ℱ) (μ : Measure X) [IsFiniteMeasure μ] : Integrable f μ := by
  obtain ⟨hf_meas, M, hM⟩ := hℱ.2 f hf
  exact Integrable.of_bound hf_meas.aestronglyMeasurable M
    (.of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using hM x)

/-- The $[0, 1]$-valued measurable class `tvTestClass X` is a bounded measurable class. -/
theorem isBoundedMeasurableClass_tvTestClass : IsBoundedMeasurableClass (tvTestClass X) :=
  ⟨⟨fun _ ↦ 0, measurable_const, fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩,
    fun _ hf ↦ ⟨hf.1, 1, fun x ↦ abs_le.mpr ⟨by linarith [(hf.2 x).1], (hf.2 x).2⟩⟩⟩

/-- **Scaling and shift comparison for IPMs**: if $\mathcal{F}_2$ is a bounded measurable class and
$\mathcal{F}_1 \subseteq \Lambda \mathcal{F}_2 + \mathbb{R}\mathbf{1}$ for $\Lambda > 0$, then
$d_{\mathcal{F}_1}(\mu, \nu) \le \Lambda d_{\mathcal{F}_2}(\mu, \nu)$ for all probability measures
$\mu$ and $\nu$. -/
theorem ipmEDist_le_mul_of_isBoundedMeasurableClass {ℱ₁ ℱ₂ : Set (X → ℝ)}
    (hℱ₂ : IsBoundedMeasurableClass ℱ₂) {Λ : ℝ} (hΛ : 0 < Λ)
    (hsub : ∀ f ∈ ℱ₁, ∃ g ∈ ℱ₂, ∃ c : ℝ, f = fun x ↦ Λ * g x + c)
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ipmEDist ℱ₁ μ ν ≤ ENNReal.ofReal Λ * ipmEDist ℱ₂ μ ν :=
  ipmEDist_le_ofReal_mul_of_forall_eq_mul_add hΛ.le
    (fun _ hg ↦ ⟨hℱ₂.integrable hg μ, hℱ₂.integrable hg ν⟩) hsub

/-- **Transfer of uniform geometric Markov relaxation across comparable IPMs**: if
$\mathcal{F}_1 \subseteq \Lambda \mathcal{F}_2 + \mathbb{R}\mathbf{1}$ with $\Lambda > 0$ and
$d_{\mathcal{F}_2}(P^n(x, \cdot), \pi) \le C \theta^n$ for all $n \in \mathbb{N}$ and $x \in X$,
then $d_{\mathcal{F}_1}(P^n(x, \cdot), \pi) \le \Lambda C \theta^n$. -/
theorem ipmEDist_pow_le_of_isBoundedMeasurableClass {P : Kernel X X} [IsMarkovKernel P]
    {π : Measure X} [IsProbabilityMeasure π] {ℱ₁ ℱ₂ : Set (X → ℝ)}
    (hℱ₂ : IsBoundedMeasurableClass ℱ₂) {Λ C θ : ℝ} (hΛ : 0 < Λ)
    (hsub : ∀ f ∈ ℱ₁, ∃ g ∈ ℱ₂, ∃ c : ℝ, f = fun x ↦ Λ * g x + c)
    (hrel : ∀ (n : ℕ) (x : X), ipmEDist ℱ₂ ((P ^ n) x) π ≤ ENNReal.ofReal (C * θ ^ n)) :
    ∀ (n : ℕ) (x : X), ipmEDist ℱ₁ ((P ^ n) x) π ≤ ENNReal.ofReal (Λ * C * θ ^ n) := fun n x ↦ by
  calc ipmEDist ℱ₁ ((P ^ n) x) π
      ≤ ENNReal.ofReal Λ * ipmEDist ℱ₂ ((P ^ n) x) π :=
        ipmEDist_le_mul_of_isBoundedMeasurableClass hℱ₂ hΛ hsub ((P ^ n) x) π
    _ ≤ ENNReal.ofReal Λ * ENNReal.ofReal (C * θ ^ n) :=
        mul_le_mul_right (hrel n x) _
    _ = ENNReal.ofReal (Λ * C * θ ^ n) := by
        rw [← ENNReal.ofReal_mul hΛ.le, mul_assoc]

/-- For any Markov kernel $\kappa : \mathrm{Kernel}\,X\,Y$, target measure $\nu$, and bounded
measurable test class $\mathcal{F}$ on $Y$, the supremum of $d_{\mathcal{F}}(\mu \kappa, \nu)$ over
all probability measures $\mu$ on $X$ equals
$\sup_{x \in X} d_{\mathcal{F}}(\kappa(x, \cdot), \nu)$. -/
theorem iSup_ipmEDist_comp_eq {Y : Type*} [MeasurableSpace Y] {ℱ : Set (Y → ℝ)}
    (hℱ : IsBoundedMeasurableClass ℱ) (κ : Kernel X Y) [IsMarkovKernel κ] (ν : Measure Y) :
    (⨆ (μ : Measure X) (_ : IsProbabilityMeasure μ), ipmEDist ℱ (κ ∘ₘ μ) ν) =
      ⨆ x : X, ipmEDist ℱ (κ x) ν := by
  set R : ℝ≥0∞ := ⨆ x : X, ipmEDist ℱ (κ x) ν
  refine le_antisymm (iSup_le fun μ ↦ iSup_le fun hμ ↦ ?_) (iSup_le fun x ↦ ?_)
  · by_cases hR : R = ⊤
    · exact hR ▸ le_top
    obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure μ
    refine ipmEDist_le fun f hf ↦ ?_
    have hfx₀ : Integrable f (κ x₀) ∧ Integrable f ν :=
      integrable_of_ipmEDist_ne_top
        (ne_top_of_le_ne_top hR (le_iSup (fun x ↦ ipmEDist ℱ (κ x) ν) x₀)) hf
    have hf_comp : Integrable f (κ ∘ₘ μ) := hℱ.integrable hf (κ ∘ₘ μ)
    refine ⟨hf_comp, hfx₀.2, ?_⟩
    have hf_const : Integrable f ((κ ∘ₖ Kernel.const Unit μ) ()) := by
      rwa [← Measure.comp_eq_comp_const_apply]
    have hint_comp : ∫ y, f y ∂(κ ∘ₘ μ) = ∫ x, ∫ y, f y ∂κ x ∂μ := by
      rw [Measure.comp_eq_comp_const_apply, Kernel.integral_comp hf_const, Kernel.const_apply]
    have hslice_int : Integrable (fun x ↦ ∫ y, f y ∂κ x) μ := by
      simpa only [Kernel.const_apply] using hf_const.integral_comp
    have hpt (x : X) : |∫ y, f y ∂κ x - ∫ y, f y ∂ν| ≤ R.toReal := by
      have hfx : Integrable f (κ x) ∧ Integrable f ν :=
        integrable_of_ipmEDist_ne_top
          (ne_top_of_le_ne_top hR (le_iSup (fun x ↦ ipmEDist ℱ (κ x) ν) x)) hf
      have hx : ENNReal.ofReal |∫ y, f y ∂κ x - ∫ y, f y ∂ν| ≤ R :=
        (le_ipmEDist hf hfx.1 hfx.2).trans (le_iSup (fun x ↦ ipmEDist ℱ (κ x) ν) x)
      exact (ENNReal.ofReal_le_iff_le_toReal hR).mp hx
    have hdiff : ∫ y, f y ∂(κ ∘ₘ μ) - ∫ y, f y ∂ν =
        ∫ x, (∫ y, f y ∂κ x - ∫ y, f y ∂ν) ∂μ := by
      rw [hint_comp, integral_sub hslice_int (integrable_const _), integral_const,
        probReal_univ, one_smul]
    refine (ENNReal.ofReal_le_iff_le_toReal hR).mpr ?_
    rw [hdiff]
    calc |∫ x, (∫ y, f y ∂κ x - ∫ y, f y ∂ν) ∂μ|
        ≤ ∫ x, |∫ y, f y ∂κ x - ∫ y, f y ∂ν| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _, R.toReal ∂μ :=
          integral_mono (hslice_int.sub (integrable_const _)).abs (integrable_const _) hpt
      _ = R.toReal := by simp
  · have hdirac : κ ∘ₘ Measure.dirac x = κ x := Measure.dirac_bind κ.measurable x
    exact hdirac ▸ le_iSup₂_of_le (Measure.dirac x) inferInstance le_rfl

/-- **Uniformity over initial distributions for $n$-step transitions**: for all $n \in \mathbb{N}$,
$\sup_{\mu \in \mathcal{P}(X)} d_{\mathcal{F}}(\mu P^n, \pi) =
  \sup_{x \in X} d_{\mathcal{F}}(P^n(x, \cdot), \pi)$. -/
theorem iSup_ipmEDist_pow_comp_eq {ℱ : Set (X → ℝ)} (hℱ : IsBoundedMeasurableClass ℱ)
    (P : Kernel X X) [IsMarkovKernel P] (π : Measure X) (n : ℕ) :
    (⨆ (μ : Measure X) (_ : IsProbabilityMeasure μ), ipmEDist ℱ ((P ^ n : Kernel X X) ∘ₘ μ) π) =
      ⨆ x : X, ipmEDist ℱ ((P ^ n) x) π :=
  iSup_ipmEDist_comp_eq hℱ (P ^ n) π

/-- **One-step IPM contraction toward $\pi$ implies uniform $n$-step geometric relaxation**:
if $d_{\mathcal{F}}(\mu P, \pi) \le \theta\,d_{\mathcal{F}}(\mu, \pi)$ for all probability measures
$\mu$ with $\theta \ge 0$, then
$\sup_{x \in X} d_{\mathcal{F}}(P^n(x, \cdot), \pi) \le R_{\mathcal{F}}\,\theta^n$ for all
$n \in \mathbb{N}$, where $R_{\mathcal{F}} := \sup_{x \in X} d_{\mathcal{F}}(\delta_x, \pi)$. -/
theorem iSup_ipmEDist_pow_le_of_contraction {ℱ : Set (X → ℝ)}
    (P : Kernel X X) [IsMarkovKernel P] (π : Measure X) {θ : ℝ} (hθ : 0 ≤ θ)
    (hstep : ∀ (μ : Measure X) [IsProbabilityMeasure μ],
      ipmEDist ℱ (P ∘ₘ μ) π ≤ ENNReal.ofReal θ * ipmEDist ℱ μ π) (n : ℕ) :
    (⨆ x : X, ipmEDist ℱ ((P ^ n) x) π) ≤
      (⨆ x : X, ipmEDist ℱ (Measure.dirac x) π) * ENNReal.ofReal (θ ^ n) := by
  refine iSup_le fun x ↦ ?_
  have hiter : ∀ k : ℕ,
      ipmEDist ℱ ((P ^ k) x) π ≤ ipmEDist ℱ (Measure.dirac x) π * ENNReal.ofReal (θ ^ k) := by
    intro k
    induction k with
    | zero =>
      simp [Kernel.one_def, Kernel.id_apply]
    | succ k ih =>
      have hsucc : (P ^ (k + 1)) x = P ∘ₘ ((P ^ k) x) := by
        rw [Nat.add_comm k 1, pow_add, pow_one]
        rfl
      calc ipmEDist ℱ ((P ^ (k + 1)) x) π
          = ipmEDist ℱ (P ∘ₘ ((P ^ k) x)) π := by rw [hsucc]
        _ ≤ ENNReal.ofReal θ * ipmEDist ℱ ((P ^ k) x) π := hstep ((P ^ k) x)
        _ ≤ ENNReal.ofReal θ * (ipmEDist ℱ (Measure.dirac x) π * ENNReal.ofReal (θ ^ k)) :=
            mul_le_mul_right ih _
        _ = ipmEDist ℱ (Measure.dirac x) π * ENNReal.ofReal (θ ^ (k + 1)) := by
            rw [pow_succ', ENNReal.ofReal_mul hθ]
            ring
  exact (hiter n).trans
    (mul_le_mul_left (le_iSup (fun y ↦ ipmEDist ℱ (Measure.dirac y) π) x) _)

/-- Real-valued uniform $n$-step relaxation from one-step IPM contraction when the point-mass radius
$R_{\mathcal{F}} = \sup_{x \in X} d_{\mathcal{F}}(\delta_x, \pi)$ is finite. -/
theorem ipmDist_pow_le_of_contraction {ℱ : Set (X → ℝ)}
    (P : Kernel X X) [IsMarkovKernel P] (π : Measure X) {θ : ℝ} (hθ : 0 ≤ θ)
    (hR : (⨆ x : X, ipmEDist ℱ (Measure.dirac x) π) < ⊤)
    (hstep : ∀ (μ : Measure X) [IsProbabilityMeasure μ],
      ipmEDist ℱ (P ∘ₘ μ) π ≤ ENNReal.ofReal θ * ipmEDist ℱ μ π) (n : ℕ) (x : X) :
    ipmDist ℱ ((P ^ n) x) π ≤ (⨆ y : X, ipmEDist ℱ (Measure.dirac y) π).toReal * θ ^ n := by
  have hle : ipmEDist ℱ ((P ^ n) x) π ≤
      (⨆ y : X, ipmEDist ℱ (Measure.dirac y) π) * ENNReal.ofReal (θ ^ n) :=
    (le_iSup (fun z ↦ ipmEDist ℱ ((P ^ n) z) π) x).trans
      (iSup_ipmEDist_pow_le_of_contraction P π hθ hstep n)
  have htop : (⨆ y : X, ipmEDist ℱ (Measure.dirac y) π) * ENNReal.ofReal (θ ^ n) ≠ ⊤ :=
    ENNReal.mul_ne_top hR.ne ENNReal.ofReal_ne_top
  have hr := ENNReal.toReal_mono htop hle
  rw [ipmDist_def]
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hθ n)] at hr

end ComparisonAndRelaxation

/-! ### 4. Banach-space contraction and dual IPM -/

section BanachDualIPM

/-- The fixed-point submodule $\mathrm{Fix}(T) := \{f \in B \mid T f = f\}$ of a continuous linear
operator $T : B \toL[\mathbb{R}] B$. -/
def fixedPointSubmodule {B : Type*} [SeminormedAddCommGroup B] [NormedSpace ℝ B]
    (T : B →L[ℝ] B) : Submodule ℝ B :=
  LinearMap.eqLocus T.toLinearMap LinearMap.id

/-- Definitional unfolding of `fixedPointSubmodule`. -/
theorem fixedPointSubmodule_def {B : Type*} [SeminormedAddCommGroup B] [NormedSpace ℝ B]
    (T : B →L[ℝ] B) :
    fixedPointSubmodule T = LinearMap.eqLocus T.toLinearMap LinearMap.id :=
  rfl

@[simp, grind =]
theorem mem_fixedPointSubmodule_iff {B : Type*} [SeminormedAddCommGroup B] [NormedSpace ℝ B]
    {T : B →L[ℝ] B} {f : B} :
    f ∈ fixedPointSubmodule T ↔ T f = f :=
  Iff.rfl

/-- If a continuous linear operator $Q : B \toL[\mathbb{R}] B$ satisfies $Q \circ T = Q$,
then its kernel $B_0 := \ker(Q)$ is $T$-invariant. -/
theorem ker_projector_invariant {B : Type*} [SeminormedAddCommGroup B] [NormedSpace ℝ B]
    {T Q : B →L[ℝ] B} (hQT : Q.comp T = Q) {f : B} (hf : f ∈ LinearMap.ker Q.toLinearMap) :
    T f ∈ LinearMap.ker Q.toLinearMap := by
  rw [LinearMap.mem_ker] at hf ⊢
  calc Q (T f) = (Q.comp T) f := rfl
    _ = Q f := DFunLike.congr_fun hQT f
    _ = 0 := hf

/-- If $Q : B \toL[\mathbb{R}] B$ is an idempotent projector into $\mathrm{Fix}(T)$ and $T$ is a
strict contraction on $\ker(Q)$ with factor $\rho < 1$, then $\mathrm{Fix}(T) = \mathrm{ran}(Q)$. -/
theorem fixedPointSubmodule_eq_range_of_contraction {B : Type*} [NormedAddCommGroup B]
    [NormedSpace ℝ B] {T Q : B →L[ℝ] B} (hTQ : ∀ f : B, T (Q f) = Q f)
    (hQidem : ∀ f : B, Q (Q f) = Q f) {ρ : ℝ} (hρ : ρ < 1)
    (hcontr : ∀ f ∈ LinearMap.ker Q.toLinearMap, ‖T f‖ ≤ ρ * ‖f‖) :
    fixedPointSubmodule T = LinearMap.range Q.toLinearMap := by
  ext f
  simp only [mem_fixedPointSubmodule_iff, LinearMap.mem_range, ContinuousLinearMap.coe_coe]
  refine ⟨fun hTf ↦ ⟨f, ?_⟩, fun ⟨g, hg⟩ ↦ hg ▸ hTQ g⟩
  have hmem : f - Q f ∈ LinearMap.ker Q.toLinearMap := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, hQidem f, sub_self]
  have hTdiff : T (f - Q f) = f - Q f := by
    rw [map_sub, hTf, hTQ f]
  have hnorm : ‖f - Q f‖ ≤ ρ * ‖f - Q f‖ := by
    simpa only [hTdiff] using hcontr (f - Q f) hmem
  have hzero : ‖f - Q f‖ = 0 := by
    by_contra hne
    have hpos : 0 < ‖f - Q f‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    nlinarith
  exact (sub_eq_zero.mp (norm_eq_zero.mp hzero)).symm

/-- Unit-ball observable test class induced on $X$ by a submodule $B_0 \subseteq B$ and a linear
evaluation map $\iota : B \to_{\mathbb{R}} (X \to \mathbb{R})$:
$\{g : X \to \mathbb{R} \mid \exists f \in B_0,\; \|f\|_B \le 1 \wedge g = \iota(f)\}$. -/
def banachUnitBallClass {X B : Type*} [SeminormedAddCommGroup B] [NormedSpace ℝ B]
    (ι : B →ₗ[ℝ] (X → ℝ)) (B₀ : Submodule ℝ B) : Set (X → ℝ) :=
  {g | ∃ f ∈ B₀, ‖f‖ ≤ 1 ∧ g = ι f}

/-- Definitional unfolding of `banachUnitBallClass`. -/
theorem banachUnitBallClass_def {X B : Type*} [SeminormedAddCommGroup B] [NormedSpace ℝ B]
    (ι : B →ₗ[ℝ] (X → ℝ)) (B₀ : Submodule ℝ B) :
    banachUnitBallClass ι B₀ = {g | ∃ f ∈ B₀, ‖f‖ ≤ 1 ∧ g = ι f} :=
  rfl

@[simp, grind =]
theorem mem_banachUnitBallClass_iff {X B : Type*} [SeminormedAddCommGroup B] [NormedSpace ℝ B]
    {ι : B →ₗ[ℝ] (X → ℝ)} {B₀ : Submodule ℝ B} {g : X → ℝ} :
    g ∈ banachUnitBallClass ι B₀ ↔ ∃ f ∈ B₀, ‖f‖ ≤ 1 ∧ g = ι f :=
  Iff.rfl

/-- **Banach-space contraction implies one-step dual IPM contraction**: if a Markov operator $T$
leaves $B_0 \subseteq B$ invariant, contracts on $B_0$ with factor $\rho \ge 0$, and represents
pointwise integration against $P$, then
$d_{B_0}(\mu P, \nu P) \le \rho\,d_{B_0}(\mu, \nu)$. -/
theorem ipmEDist_banachUnitBallClass_comp_le {X B : Type*} [MeasurableSpace X]
    [NormedAddCommGroup B]
    [NormedSpace ℝ B] (ι : B →ₗ[ℝ] (X → ℝ)) (B₀ : Submodule ℝ B) (T : B →L[ℝ] B)
    (P : Kernel X X) {μ ν : Measure X} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hinv : ∀ f ∈ B₀, T f ∈ B₀)
    (hcontr : ∀ f ∈ B₀, ‖T f‖ ≤ ρ * ‖f‖)
    (hmarkov : ∀ f ∈ B₀, ∀ x : X, ι (T f) x = ∫ y, ι f y ∂P x)
    (hint : ∀ f ∈ B₀, Integrable (ι f) (P ∘ₘ μ) ∧ Integrable (ι f) (P ∘ₘ ν)) :
    ipmEDist (banachUnitBallClass ι B₀) (P ∘ₘ μ) (P ∘ₘ ν) ≤
      ENNReal.ofReal ρ * ipmEDist (banachUnitBallClass ι B₀) μ ν := by
  refine ipmEDist_le fun g hg ↦ ?_
  obtain ⟨f, hfB₀, hfnorm, rfl⟩ := hg
  obtain ⟨hfμ, hfν⟩ := hint f hfB₀
  refine ⟨hfμ, hfν, ?_⟩
  have hcomp_int (σ : Measure X) [IsProbabilityMeasure σ] (hfσ : Integrable (ι f) (P ∘ₘ σ)) :
      ∫ y, ι f y ∂(P ∘ₘ σ) = ∫ x, ι (T f) x ∂σ := by
    have hf_const : Integrable (ι f) ((P ∘ₖ Kernel.const Unit σ) ()) := by
      rwa [← Measure.comp_eq_comp_const_apply]
    rw [Measure.comp_eq_comp_const_apply, Kernel.integral_comp hf_const, Kernel.const_apply]
    exact integral_congr_ae (.of_forall fun x ↦ (hmarkov f hfB₀ x).symm)
  rw [hcomp_int μ hfμ, hcomp_int ν hfν]
  rcases eq_or_lt_of_le hρ with rfl | hρ_pos
  · have hTf : T f = 0 := norm_le_zero_iff.mp (by simpa using hcontr f hfB₀)
    simp [hTf]
  · set f' : B := ρ⁻¹ • T f
    have hf'_mem : ι f' ∈ banachUnitBallClass ι B₀ := by
      refine ⟨f', B₀.smul_mem ρ⁻¹ (hinv f hfB₀), ?_, rfl⟩
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρ_pos)]
      calc ρ⁻¹ * ‖T f‖ ≤ ρ⁻¹ * (ρ * ‖f‖) :=
            mul_le_mul_of_nonneg_left (hcontr f hfB₀) (inv_nonneg.mpr hρ_pos.le)
        _ = ‖f‖ := inv_mul_cancel_left₀ hρ_pos.ne' _
        _ ≤ 1 := hfnorm
    by_cases hint' : Integrable (ι f') μ ∧ Integrable (ι f') ν
    · have hscale : ι (T f) = ρ • ι f' := by
        rw [← map_smul, smul_smul, mul_inv_cancel₀ hρ_pos.ne', one_smul]
      have hdiff : ∫ x, ι (T f) x ∂μ - ∫ x, ι (T f) x ∂ν =
          ρ * (∫ x, ι f' x ∂μ - ∫ x, ι f' x ∂ν) := by
        rw [hscale]
        simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul, mul_sub]
      rw [hdiff, abs_mul, abs_of_pos hρ_pos, ENNReal.ofReal_mul hρ_pos.le]
      exact mul_le_mul_right (le_ipmEDist hf'_mem hint'.1 hint'.2) _
    · have htop : ipmEDist (banachUnitBallClass ι B₀) μ ν = ⊤ :=
        ipmEDist_eq_top_of_not_integrable hf'_mem hint'
      rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hρ_pos).ne']
      exact le_top

/-- Specialization of one-step dual IPM contraction to an invariant probability measure $\pi$. -/
theorem ipmEDist_banachUnitBallClass_comp_invariant_le {X B : Type*} [MeasurableSpace X]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (ι : B →ₗ[ℝ] (X → ℝ)) (B₀ : Submodule ℝ B)
    (T : B →L[ℝ] B) (P : Kernel X X) {μ π : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure π] (hπ : P.Invariant π) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hinv : ∀ f ∈ B₀, T f ∈ B₀)
    (hcontr : ∀ f ∈ B₀, ‖T f‖ ≤ ρ * ‖f‖)
    (hmarkov : ∀ f ∈ B₀, ∀ x : X, ι (T f) x = ∫ y, ι f y ∂P x)
    (hint : ∀ f ∈ B₀, Integrable (ι f) (P ∘ₘ μ) ∧ Integrable (ι f) π) :
    ipmEDist (banachUnitBallClass ι B₀) (P ∘ₘ μ) π ≤
      ENNReal.ofReal ρ * ipmEDist (banachUnitBallClass ι B₀) μ π := by
  have hstep := ipmEDist_banachUnitBallClass_comp_le ι B₀ T P (μ := μ) (ν := π) hρ hinv hcontr
    hmarkov (fun f hf ↦ ⟨(hint f hf).1, by rw [hπ.def]; exact (hint f hf).2⟩)
  rwa [hπ.def] at hstep

/-- Continuous embedding into bounded measurable functions ensures finiteness of the dual IPM on
all probability measures: if $|\iota(f)(x)| \le C_B \|f\|_B$ for all $f \in B_0$, then
$d_{B_0}(\mu, \nu) \le 2 C_B$. -/
theorem ipmEDist_banachUnitBallClass_le_of_sup_bound {X B : Type*} [MeasurableSpace X]
    [SeminormedAddCommGroup B] [NormedSpace ℝ B] (ι : B →ₗ[ℝ] (X → ℝ)) (B₀ : Submodule ℝ B)
    {C_B : ℝ} (hCB : 0 ≤ C_B)
    (hbnd : ∀ f ∈ B₀, Measurable (ι f) ∧ ∀ x : X, |ι f x| ≤ C_B * ‖f‖)
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ipmEDist (banachUnitBallClass ι B₀) μ ν ≤ ENNReal.ofReal (2 * C_B) := by
  refine ipmEDist_le fun g hg ↦ ?_
  obtain ⟨f, hfB₀, hfnorm, rfl⟩ := hg
  obtain ⟨hf_meas, hf_sup⟩ := hbnd f hfB₀
  have hpt (x : X) : |ι f x| ≤ C_B :=
    (hf_sup x).trans (mul_le_of_le_one_right hCB hfnorm)
  have hfi (σ : Measure X) [IsFiniteMeasure σ] : Integrable (ι f) σ :=
    Integrable.of_bound hf_meas.aestronglyMeasurable C_B
      (.of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using hpt x)
  have hint (σ : Measure X) [IsProbabilityMeasure σ] : |∫ x, ι f x ∂σ| ≤ C_B :=
    abs_integral_le_integral_abs.trans
      ((integral_mono (hfi σ).abs (integrable_const C_B) hpt).trans_eq (by simp))
  refine ⟨hfi μ, hfi ν, ENNReal.ofReal_le_ofReal ?_⟩
  linarith [abs_sub (∫ x, ι f x ∂μ) (∫ x, ι f x ∂ν), hint μ, hint ν]

end BanachDualIPM

/-! ### 5. Feature maps, Bochner mean embeddings, RKHS bridges, and affine transformations -/

section FeatureEval

variable {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Linear feature evaluation $(S_\phi h)(x) := \langle h, \phi(x) \rangle_{\mathcal{H}}$. -/
def featureEval (ϕ : X → H) (h : H) (x : X) : ℝ :=
  ⟪h, ϕ x⟫_ℝ

/-- Definitional unfolding of `featureEval`. -/
theorem featureEval_def (ϕ : X → H) (h : H) (x : X) :
    featureEval ϕ h x = ⟪h, ϕ x⟫_ℝ :=
  rfl

@[simp, grind =]
theorem featureEval_apply (ϕ : X → H) (h : H) (x : X) :
    featureEval ϕ h x = ⟪h, ϕ x⟫_ℝ :=
  rfl

@[grind =]
theorem featureEval_zero (ϕ : X → H) (x : X) : featureEval ϕ 0 x = 0 :=
  inner_zero_left _

theorem abs_featureEval_le (ϕ : X → H) (h : H) (x : X) :
    |featureEval ϕ h x| ≤ ‖h‖ * ‖ϕ x‖ :=
  abs_real_inner_le_norm h (ϕ x)

/-- Unit-ball feature test class
$\mathcal{F}_\phi := \{S_\phi h \mid h \in \mathcal{H},\; \|h\|_{\mathcal{H}} \le 1\}$. -/
def featureTestClass (ϕ : X → H) : Set (X → ℝ) :=
  {f | ∃ h : H, ‖h‖ ≤ 1 ∧ f = featureEval ϕ h}

/-- Definitional unfolding of `featureTestClass`. -/
theorem featureTestClass_def (ϕ : X → H) :
    featureTestClass ϕ = {f | ∃ h : H, ‖h‖ ≤ 1 ∧ f = featureEval ϕ h} :=
  rfl

@[simp, grind =]
theorem mem_featureTestClass_iff {ϕ : X → H} {f : X → ℝ} :
    f ∈ featureTestClass ϕ ↔ ∃ h : H, ‖h‖ ≤ 1 ∧ f = featureEval ϕ h :=
  Iff.rfl

theorem featureTestClass_nonempty (ϕ : X → H) : (featureTestClass ϕ).Nonempty :=
  ⟨featureEval ϕ 0, 0, by simp, rfl⟩

/-- For the canonical feature map $\phi(x) = \mathrm{kerFun}\,H\,x\,1$ of a scalar reproducing
kernel Hilbert space `RKHS ℝ H X ℝ`, the feature operator $S_\phi$ is the identity coercion
$h \mapsto \Uparrow h$. -/
@[grind =]
theorem featureEval_rkhsKerFun_apply [CompleteSpace H] [RKHS ℝ H X ℝ] (h : H) (x : X) :
    featureEval (fun y ↦ RKHS.kerFun H y 1) h x = h x := by
  simp [featureEval]

/-- For the canonical feature map $\phi(x) = \mathrm{kerFun}\,H\,x\,1$ of a scalar
`RKHS ℝ H X ℝ`, the induced test-function class $\mathcal{F}_\phi$ coincides with the closed unit
ball of $H$. -/
theorem featureTestClass_rkhsKerFun [CompleteSpace H] [RKHS ℝ H X ℝ] :
    featureTestClass (fun y ↦ RKHS.kerFun H y 1) = {f : X → ℝ | ∃ h : H, ‖h‖ ≤ 1 ∧ f = ⇑h} := by
  ext f
  simp only [mem_featureTestClass_iff, mem_ofPred_eq]
  refine exists_congr fun h ↦ and_congr_right fun _ ↦ ?_
  have heq : featureEval (fun y ↦ RKHS.kerFun H y 1) h = ⇑h := by
    ext x; exact featureEval_rkhsKerFun_apply h x
  rw [heq]

/-- Reproducing-kernel inner-product identity for the canonical `RKHS` feature map:
$\langle \phi(x), \phi(y) \rangle_H = (\mathrm{kernel}\,H\,x\,y)(1)$. -/
theorem inner_rkhsKerFun_one [CompleteSpace H] [RKHS ℝ H X ℝ] (x y : X) :
    ⟪RKHS.kerFun H x 1, RKHS.kerFun H y 1⟫_ℝ = RKHS.kernel H x y 1 := by
  rw [real_inner_comm, ← RKHS.kernel_inner H x y (1 : ℝ) (1 : ℝ)]
  simp

end FeatureEval

section FeatureMMD

variable {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Extended-valued maximum mean discrepancy
$\mathrm{MMD}_\phi(\mu, \nu) := d_{\mathcal{F}_\phi}(\mu, \nu)$. -/
noncomputable def mmdEDist (ϕ : X → H) (μ ν : Measure X) : ℝ≥0∞ :=
  ipmEDist (featureTestClass ϕ) μ ν

/-- Definitional unfolding of `mmdEDist`. -/
theorem mmdEDist_def (ϕ : X → H) (μ ν : Measure X) :
    mmdEDist ϕ μ ν = ipmEDist (featureTestClass ϕ) μ ν :=
  rfl

/-- Real-valued maximum mean discrepancy `MeasureTheory.ipmDist (featureTestClass ϕ) μ ν`. -/
noncomputable def mmd (ϕ : X → H) (μ ν : Measure X) : ℝ :=
  ipmDist (featureTestClass ϕ) μ ν

/-- Definitional representation of `mmd` as `MeasureTheory.ipmDist`. -/
theorem mmd_eq_ipmDist (ϕ : X → H) (μ ν : Measure X) :
    mmd ϕ μ ν = ipmDist (featureTestClass ϕ) μ ν :=
  rfl

/-- Definitional unfolding of `mmd` as `(mmdEDist ϕ μ ν).toReal`. -/
theorem mmd_def (ϕ : X → H) (μ ν : Measure X) :
    mmd ϕ μ ν = (mmdEDist ϕ μ ν).toReal := by
  rw [mmd_eq_ipmDist, ipmDist_def, mmdEDist_def]

@[simp, grind =]
theorem mmdEDist_self {ϕ : X → H} {μ : Measure X} (hμ : Integrable ϕ μ) :
    mmdEDist ϕ μ μ = 0 :=
  ipmEDist_self fun _ hmem ↦ by
    obtain ⟨h, _, rfl⟩ := hmem
    exact (innerSL ℝ h).integrable_comp hμ

@[simp, grind =]
theorem mmd_self (ϕ : X → H) (μ : Measure X) : mmd ϕ μ μ = 0 :=
  ipmDist_self _ _

theorem mmd_nonneg (ϕ : X → H) (μ ν : Measure X) : 0 ≤ mmd ϕ μ ν :=
  ipmDist_nonneg _ _ _

theorem mmdEDist_comm (ϕ : X → H) (μ ν : Measure X) : mmdEDist ϕ μ ν = mmdEDist ϕ ν μ :=
  ipmEDist_comm _ _ _

theorem mmd_comm (ϕ : X → H) (μ ν : Measure X) : mmd ϕ μ ν = mmd ϕ ν μ :=
  ipmDist_comm _ _ _

theorem mmdEDist_triangle (ϕ : X → H) (μ ρ ν : Measure X) :
    mmdEDist ϕ μ ν ≤ mmdEDist ϕ μ ρ + mmdEDist ϕ ρ ν :=
  ipmEDist_triangle _ _ _ _

/-- Bochner mean embedding $m_\phi(\mu) := \int \phi(x)\,\mu(\mathrm{d}x) \in \mathcal{H}$. -/
noncomputable def meanEmbedding (ϕ : X → H) (μ : Measure X) : H :=
  ∫ x, ϕ x ∂μ

/-- Definitional unfolding of `meanEmbedding`. -/
theorem meanEmbedding_def (ϕ : X → H) (μ : Measure X) :
    meanEmbedding ϕ μ = ∫ x, ϕ x ∂μ :=
  rfl

@[simp, grind =]
theorem meanEmbedding_zero (ϕ : X → H) : meanEmbedding ϕ (0 : Measure X) = 0 :=
  integral_zero_measure ϕ

/-- On any measurable space, if $\phi$ is almost-everywhere strongly measurable with respect to
$\delta_x$, then $m_\phi(\delta_x) = \phi(x)$. -/
theorem meanEmbedding_dirac_of_aestronglyMeasurable [CompleteSpace H] {ϕ : X → H} {x : X}
    (hϕ : AEStronglyMeasurable ϕ (Measure.dirac x)) :
    meanEmbedding ϕ (Measure.dirac x) = ϕ x := by
  have heq : hϕ.mk ϕ x = ϕ x := by
    by_contra hne
    have hsub : ({x} : Set X) ⊆ {y | ϕ y ≠ hϕ.mk ϕ y} :=
      Set.singleton_subset_iff.mpr (Ne.symm hne)
    have hzero : Measure.dirac x ({x} : Set X) = 0 :=
      measure_mono_null hsub (ae_iff.mp hϕ.ae_eq_mk)
    exact one_ne_zero ((Measure.dirac_apply_of_mem (Set.mem_singleton x)).symm.trans hzero)
  rw [meanEmbedding_def, integral_congr_ae hϕ.ae_eq_mk,
    integral_dirac' (hϕ.mk ϕ) x hϕ.stronglyMeasurable_mk, heq]

/-- If $\phi$ is strongly measurable, then $m_\phi(\delta_x) = \phi(x)$. -/
theorem meanEmbedding_dirac_of_stronglyMeasurable [CompleteSpace H] {ϕ : X → H}
    (hϕ : StronglyMeasurable ϕ) (x : X) :
    meanEmbedding ϕ (Measure.dirac x) = ϕ x :=
  meanEmbedding_dirac_of_aestronglyMeasurable hϕ.aestronglyMeasurable

@[simp, grind =]
theorem meanEmbedding_dirac [CompleteSpace H] [MeasurableSingletonClass X] (ϕ : X → H) (x : X) :
    meanEmbedding ϕ (Measure.dirac x) = ϕ x :=
  integral_dirac ϕ x

/-- Interchanging Bochner integration and the inner-product functional $S_\phi h$:
$\int (S_\phi h)(x)\,\mu(\mathrm{d}x) = \langle h, m_\phi(\mu) \rangle_{\mathcal{H}}$. -/
theorem integral_featureEval [CompleteSpace H] {ϕ : X → H} {μ : Measure X}
    (hμ : Integrable ϕ μ) (h : H) :
    ∫ x, featureEval ϕ h x ∂μ = ⟪h, meanEmbedding ϕ μ⟫_ℝ := by
  simpa only [featureEval_apply, meanEmbedding_def] using integral_inner (𝕜 := ℝ) hμ h

/-- **Bochner Hilbert-duality identity (extended-valued)**: whenever $\phi$ is Bochner integrable
against $\mu$ and $\nu$,
$\mathrm{mmdEDist}\,\phi\,\mu\,\nu =
  \mathrm{ofReal}\,\|m_\phi(\mu) - m_\phi(\nu)\|_{\mathcal{H}}$. -/
theorem mmdEDist_eq_ofReal_norm_sub [CompleteSpace H] {ϕ : X → H} {μ ν : Measure X}
    (hμ : Integrable ϕ μ) (hν : Integrable ϕ ν) :
    mmdEDist ϕ μ ν = ENNReal.ofReal ‖meanEmbedding ϕ μ - meanEmbedding ϕ ν‖ := by
  rw [mmdEDist_def]
  set v : H := meanEmbedding ϕ μ - meanEmbedding ϕ ν
  refine le_antisymm (ipmEDist_le fun f hf ↦ ?_) ?_
  · obtain ⟨h, hh, rfl⟩ := hf
    refine ⟨(innerSL ℝ h).integrable_comp hμ, (innerSL ℝ h).integrable_comp hν, ?_⟩
    rw [integral_featureEval hμ h, integral_featureEval hν h, ← inner_sub_right]
    refine ENNReal.ofReal_le_ofReal ?_
    exact (abs_real_inner_le_norm h v).trans (mul_le_of_le_one_left (norm_nonneg v) hh)
  · by_cases hv : v = 0
    · simp [hv]
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      set h : H := ‖v‖⁻¹ • v
      have hh_norm : ‖h‖ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv_pos),
          inv_mul_cancel₀ hv_pos.ne']
      have hf_mem : featureEval ϕ h ∈ featureTestClass ϕ := ⟨h, hh_norm, rfl⟩
      have hval : |∫ x, featureEval ϕ h x ∂μ - ∫ x, featureEval ϕ h x ∂ν| = ‖v‖ := by
        rw [integral_featureEval hμ h, integral_featureEval hν h, ← inner_sub_right]
        change |⟪‖v‖⁻¹ • v, v⟫_ℝ| = ‖v‖
        rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
          inv_mul_cancel₀ hv_pos.ne', one_mul, abs_of_pos hv_pos]
      simpa only [hval] using le_ipmEDist hf_mem
        ((innerSL ℝ h).integrable_comp hμ) ((innerSL ℝ h).integrable_comp hν)

/-- **Bochner Hilbert-duality identity (real-valued)**: whenever $\phi$ is Bochner integrable
against $\mu$ and $\nu$,
$\mathrm{MMD}_\phi(\mu, \nu) = \|m_\phi(\mu) - m_\phi(\nu)\|_{\mathcal{H}}$. -/
theorem mmd_eq_norm_meanEmbedding_sub [CompleteSpace H] {ϕ : X → H} {μ ν : Measure X}
    (hμ : Integrable ϕ μ) (hν : Integrable ϕ ν) :
    mmd ϕ μ ν = ‖meanEmbedding ϕ μ - meanEmbedding ϕ ν‖ := by
  rw [mmd_def, mmdEDist_eq_ofReal_norm_sub hμ hν, ENNReal.toReal_ofReal (norm_nonneg _)]

/-- Triangle inequality for real-valued MMD on integrable measures. -/
theorem mmd_triangle [CompleteSpace H] {ϕ : X → H} {μ ρ ν : Measure X}
    (hμ : Integrable ϕ μ) (hρ : Integrable ϕ ρ) (hν : Integrable ϕ ν) :
    mmd ϕ μ ν ≤ mmd ϕ μ ρ + mmd ϕ ρ ν := by
  rw [mmd_eq_norm_meanEmbedding_sub hμ hν, mmd_eq_norm_meanEmbedding_sub hμ hρ,
    mmd_eq_norm_meanEmbedding_sub hρ hν]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

/-- Agreement of `meanEmbedding` on the Kolmogorov canonical feature map with
`Matrix.PosSemidef.kernelMeanEmbedding`. -/
@[simp, grind =]
theorem meanEmbedding_kolmogorovFeature_eq {k : X → X → ℝ} (hk : Matrix.PosSemidef k)
    (μ : Measure X) :
    meanEmbedding hk.kolmogorovFeature μ = hk.kernelMeanEmbedding μ :=
  (hk.kernelMeanEmbedding_def μ).symm

/-- For a jointly continuous universal positive-definite kernel on a compact metrizable Borel space,
the MMD of its canonical feature map vanishes on two probability measures if and only if they are
equal. -/
theorem mmd_kolmogorovFeature_eq_zero_iff [TopologicalSpace X] [CompactSpace X] [BorelSpace X]
    [HasOuterApproxClosed X] {k : X → X → ℝ} (hk : Matrix.PosSemidef k)
    (hkc : Continuous (Function.uncurry k)) (hku : TauCeti.IsUniversalKernel k)
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    mmd hk.kolmogorovFeature μ ν = 0 ↔ μ = ν := by
  let _ : Fact (TauCeti.positiveDefiniteKernelOperator k).PosSemidef :=
    ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator hk⟩
  rw [mmd_eq_norm_meanEmbedding_sub (hk.integrable_kolmogorovFeature hkc μ)
      (hk.integrable_kolmogorovFeature hkc ν),
    norm_eq_zero, sub_eq_zero, meanEmbedding_kolmogorovFeature_eq,
    meanEmbedding_kolmogorovFeature_eq]
  exact hk.kernelMeanEmbedding_inj hkc hku

/-! #### Affine transformations of feature maps (Proposition 3.1) -/

/-- Bochner mean embedding of an affine-transformed feature map $\tilde{\phi}(x) = A\phi(x) + b$
against a probability measure $\mu$: $m_{\tilde{\phi}}(\mu) = A m_\phi(\mu) + b$. -/
theorem meanEmbedding_affine {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℝ H']
    [CompleteSpace H] [CompleteSpace H'] (A : H →L[ℝ] H') (b : H') {ϕ : X → H}
    {μ : Measure X} [IsProbabilityMeasure μ] (hμ : Integrable ϕ μ) :
    meanEmbedding (fun x ↦ A (ϕ x) + b) μ = A (meanEmbedding ϕ μ) + b := by
  rw [meanEmbedding_def, integral_add (A.integrable_comp hμ) (integrable_const b),
    A.integral_comp_comm hμ, integral_const, probReal_univ, one_smul, meanEmbedding_def]

/-- **Affine transformations of feature maps**: for a continuous linear operator
$A : \mathcal{H} \toL[\mathbb{R}] \widetilde{\mathcal{H}}$, a shift $b \in \widetilde{\mathcal{H}}$,
and probability measures $\mu$ and $\nu$ against which $\phi$ is Bochner integrable,
$\mathrm{MMD}_{A\phi + b}(\mu, \nu) \le \|A\|\,\mathrm{MMD}_\phi(\mu, \nu)$. -/
theorem mmd_affine_le {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℝ H']
    [CompleteSpace H] [CompleteSpace H'] (A : H →L[ℝ] H') (b : H') {ϕ : X → H}
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable ϕ μ) (hν : Integrable ϕ ν) :
    mmd (fun x ↦ A (ϕ x) + b) μ ν ≤ ‖A‖ * mmd ϕ μ ν := by
  have hμ' : Integrable (fun x ↦ A (ϕ x) + b) μ := (A.integrable_comp hμ).add (integrable_const b)
  have hν' : Integrable (fun x ↦ A (ϕ x) + b) ν := (A.integrable_comp hν).add (integrable_const b)
  rw [mmd_eq_norm_meanEmbedding_sub hμ' hν', mmd_eq_norm_meanEmbedding_sub hμ hν,
    meanEmbedding_affine A b hμ, meanEmbedding_affine A b hν, add_sub_add_right_eq_sub, ← map_sub]
  exact A.le_opNorm _

/-- **Translation invariance of MMD**: shifting a feature map by $b \in \mathcal{H}$ leaves MMD
between probability measures unchanged. -/
theorem mmd_add_const [CompleteSpace H] (b : H) {ϕ : X → H} {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable ϕ μ) (hν : Integrable ϕ ν) :
    mmd (fun x ↦ ϕ x + b) μ ν = mmd ϕ μ ν := by
  have hμ' : Integrable (fun x ↦ ϕ x + b) μ := hμ.add (integrable_const b)
  have hν' : Integrable (fun x ↦ ϕ x + b) ν := hν.add (integrable_const b)
  rw [mmd_eq_norm_meanEmbedding_sub hμ' hν', mmd_eq_norm_meanEmbedding_sub hμ hν]
  have hm (σ : Measure X) [IsProbabilityMeasure σ] (hσ : Integrable ϕ σ) :
      meanEmbedding (fun x ↦ ϕ x + b) σ = meanEmbedding ϕ σ + b := by
    simpa using meanEmbedding_affine (ContinuousLinearMap.id ℝ H) b hσ
  rw [hm μ hμ, hm ν hν, add_sub_add_right_eq_sub]

/-- Subtracting a constant vector from the feature map (in particular centering by $m_\phi(\pi)$)
leaves MMD between probability measures unchanged. -/
theorem mmd_sub_const [CompleteSpace H] (b : H) {ϕ : X → H} {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable ϕ μ) (hν : Integrable ϕ ν) :
    mmd (fun x ↦ ϕ x - b) μ ν = mmd ϕ μ ν := by
  simpa only [sub_eq_add_neg] using mmd_add_const (-b) hμ hν

end FeatureMMD

/-! ### 6. Uniform geometric MMD relaxation (Assumption 3.2) -/

section UniformMMDRelaxation

variable {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Uniform geometric MMD relaxation**: there exist $C \ge 0$ and $\theta \in [0, 1)$ such that
$\phi$ is Bochner integrable against $\pi$ and every $n$-step transition $P^n(x, \cdot)$, and
$\mathrm{MMD}_\phi(P^n(x, \cdot), \pi) \le C \theta^n$ for all $n \in \mathbb{N}$ and $x \in X$. -/
def IsUniformMMDRelaxed (P : Kernel X X) (π : Measure X) (ϕ : X → H) (C θ : ℝ) : Prop :=
  0 ≤ C ∧ 0 ≤ θ ∧ θ < 1 ∧
    (∀ n : ℕ, ∀ x : X, Integrable ϕ ((P ^ n) x)) ∧
    Integrable ϕ π ∧
    ∀ n : ℕ, ∀ x : X, mmd ϕ ((P ^ n) x) π ≤ C * θ ^ n

/-- Definitional unfolding of `IsUniformMMDRelaxed`. -/
theorem isUniformMMDRelaxed_def (P : Kernel X X) (π : Measure X) (ϕ : X → H) (C θ : ℝ) :
    IsUniformMMDRelaxed P π ϕ C θ =
      (0 ≤ C ∧ 0 ≤ θ ∧ θ < 1 ∧
        (∀ n : ℕ, ∀ x : X, Integrable ϕ ((P ^ n) x)) ∧
        Integrable ϕ π ∧
        ∀ n : ℕ, ∀ x : X, mmd ϕ ((P ^ n) x) π ≤ C * θ ^ n) :=
  rfl

@[simp, grind =]
theorem isUniformMMDRelaxed_iff {P : Kernel X X} {π : Measure X} {ϕ : X → H} {C θ : ℝ} :
    IsUniformMMDRelaxed P π ϕ C θ ↔
      0 ≤ C ∧ 0 ≤ θ ∧ θ < 1 ∧
        (∀ n : ℕ, ∀ x : X, Integrable ϕ ((P ^ n) x)) ∧
        Integrable ϕ π ∧
        ∀ n : ℕ, ∀ x : X, mmd ϕ ((P ^ n) x) π ≤ C * θ ^ n :=
  Iff.rfl

/-- Cumulative geometric MMD displacement scale $\tau_\theta := C / (1 - \theta)$. -/
noncomputable def mmdRelaxationScale (C θ : ℝ) : ℝ :=
  C / (1 - θ)

/-- Definitional unfolding of `mmdRelaxationScale`. -/
theorem mmdRelaxationScale_def (C θ : ℝ) :
    mmdRelaxationScale C θ = C / (1 - θ) :=
  rfl

/-- Nonnegativity of `mmdRelaxationScale C θ` when $C \ge 0$ and $\theta < 1$. -/
theorem mmdRelaxationScale_nonneg {C θ : ℝ} (hC : 0 ≤ C) (hθ : θ < 1) :
    0 ≤ mmdRelaxationScale C θ :=
  div_nonneg hC (sub_pos.mpr hθ).le

/-- Geometric series identity $\sum_{n=0}^\infty C \theta^n = \tau_\theta$ for
$\theta \in [0, 1)$. -/
theorem tsum_mul_pow_eq_mmdRelaxationScale (C : ℝ) {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1) :
    (∑' n : ℕ, C * θ ^ n) = mmdRelaxationScale C θ := by
  rw [tsum_mul_left, tsum_geometric_of_lt_one hθ₀ hθ₁, mmdRelaxationScale_def, div_eq_mul_inv]

/-- Simplified constructor for `IsUniformMMDRelaxed` when $\phi$ is strongly measurable and
uniformly bounded in norm by $\kappa$. -/
theorem IsUniformMMDRelaxed.of_norm_le {P : Kernel X X} [IsMarkovKernel P]
    {π : Measure X} [IsProbabilityMeasure π] {ϕ : X → H} {κ C θ : ℝ}
    (hϕ_meas : StronglyMeasurable ϕ) (hϕ_bdd : ∀ x, ‖ϕ x‖ ≤ κ)
    (hC : 0 ≤ C) (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1)
    (hmmd : ∀ (n : ℕ) (x : X), mmd ϕ ((P ^ n) x) π ≤ C * θ ^ n) :
    IsUniformMMDRelaxed P π ϕ C θ :=
  ⟨hC, hθ₀, hθ₁,
    fun _ _ ↦ Integrable.of_bound hϕ_meas.aestronglyMeasurable κ (.of_forall hϕ_bdd),
    Integrable.of_bound hϕ_meas.aestronglyMeasurable κ (.of_forall hϕ_bdd),
    hmmd⟩

/-- **Time-$0$ feature diameter bound**: under `IsUniformMMDRelaxed P π ϕ C θ`, every state
$x \in X$ satisfies $\|\phi(x) - m_\phi(\pi)\|_{\mathcal{H}} \le C$. -/
theorem IsUniformMMDRelaxed.norm_sub_meanEmbedding_le [CompleteSpace H]
    {P : Kernel X X} {π : Measure X} {ϕ : X → H} {C θ : ℝ}
    (hrel : IsUniformMMDRelaxed P π ϕ C θ) (x : X) :
    ‖ϕ x - meanEmbedding ϕ π‖ ≤ C := by
  obtain ⟨-, -, -, hint_pow, hint_π, hmmd⟩ := hrel
  have h0 := hmmd 0 x
  have hp0 : (P ^ 0) x = Measure.dirac x := by simp [Kernel.one_def, Kernel.id_apply]
  have hint_dirac : Integrable ϕ (Measure.dirac x) := hp0 ▸ hint_pow 0 x
  rw [hp0, mmd_eq_norm_meanEmbedding_sub hint_dirac hint_π,
    meanEmbedding_dirac_of_aestronglyMeasurable hint_dirac.aestronglyMeasurable,
    pow_zero, mul_one] at h0
  exact h0

/-- Uniform norm bound $\|\phi(x)\|_{\mathcal{H}} \le C + \|m_\phi(\pi)\|_{\mathcal{H}}$ derived
from `IsUniformMMDRelaxed`. -/
theorem IsUniformMMDRelaxed.norm_le [CompleteSpace H]
    {P : Kernel X X} {π : Measure X} {ϕ : X → H} {C θ : ℝ}
    (hrel : IsUniformMMDRelaxed P π ϕ C θ) (x : X) :
    ‖ϕ x‖ ≤ C + ‖meanEmbedding ϕ π‖ := by
  calc ‖ϕ x‖ = ‖(ϕ x - meanEmbedding ϕ π) + meanEmbedding ϕ π‖ := by rw [sub_add_cancel]
    _ ≤ ‖ϕ x - meanEmbedding ϕ π‖ + ‖meanEmbedding ϕ π‖ := norm_add_le _ _
    _ ≤ C + ‖meanEmbedding ϕ π‖ := add_le_add (hrel.norm_sub_meanEmbedding_le x) le_rfl

/-- Under `IsUniformMMDRelaxed` and strong measurability of $\phi$, the feature map $\phi$ belongs
to $L^p(\mu; \mathcal{H})$ for every exponent $p \in [0, \infty]$ and every finite measure $\mu$
(in particular $L^2(\mu; \mathcal{H})$ for every probability measure $\mu$). -/
theorem IsUniformMMDRelaxed.memLp [CompleteSpace H]
    {P : Kernel X X} {π : Measure X} {ϕ : X → H} {C θ : ℝ}
    (hrel : IsUniformMMDRelaxed P π ϕ C θ) (hϕ : StronglyMeasurable ϕ)
    (p : ℝ≥0∞) (μ : Measure X) [IsFiniteMeasure μ] :
    MemLp ϕ p μ :=
  MemLp.of_bound hϕ.aestronglyMeasurable (C + ‖meanEmbedding ϕ π‖)
    (.of_forall fun x ↦ hrel.norm_le x)

/-- Under `IsUniformMMDRelaxed` and strong measurability of $\phi$, $\phi$ is Bochner integrable
against every finite measure $\mu$. -/
theorem IsUniformMMDRelaxed.integrable [CompleteSpace H]
    {P : Kernel X X} {π : Measure X} {ϕ : X → H} {C θ : ℝ}
    (hrel : IsUniformMMDRelaxed P π ϕ C θ) (hϕ : StronglyMeasurable ϕ)
    (μ : Measure X) [IsFiniteMeasure μ] :
    Integrable ϕ μ :=
  memLp_one_iff_integrable.mp (hrel.memLp hϕ 1 μ)

/-- Under `IsUniformMMDRelaxed` and strong measurability of $\phi$, the unit-ball feature test
class $\mathcal{F}_\phi$ is a bounded measurable class. -/
theorem IsUniformMMDRelaxed.isBoundedMeasurableClass_featureTestClass [CompleteSpace H]
    {P : Kernel X X} {π : Measure X} {ϕ : X → H} {C θ : ℝ}
    (hrel : IsUniformMMDRelaxed P π ϕ C θ) (hϕ : StronglyMeasurable ϕ) :
    IsBoundedMeasurableClass (featureTestClass ϕ) := by
  refine ⟨featureTestClass_nonempty ϕ, ?_⟩
  rintro f ⟨h, hh, rfl⟩
  have hmeas : Measurable (featureEval ϕ h) :=
    ((innerSL ℝ h).continuous.comp_stronglyMeasurable hϕ).measurable
  refine ⟨hmeas, C + ‖meanEmbedding ϕ π‖, fun x ↦ ?_⟩
  exact (abs_featureEval_le ϕ h x).trans
    ((mul_le_mul hh (hrel.norm_le x) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))

/-- **Uniform MMD relaxation over arbitrary initial distributions**: under
`IsUniformMMDRelaxed P π ϕ C θ` and strong measurability of $\phi$, every initial probability
measure $\mu_0$ satisfies $\mathrm{MMD}_\phi(\mu_0 P^n, \pi) \le C \theta^n$. -/
theorem IsUniformMMDRelaxed.mmd_pow_comp_le [CompleteSpace H]
    {P : Kernel X X} [IsMarkovKernel P] {π : Measure X} {ϕ : X → H} {C θ : ℝ}
    (hrel : IsUniformMMDRelaxed P π ϕ C θ) (hϕ : StronglyMeasurable ϕ)
    (μ₀ : Measure X) [IsProbabilityMeasure μ₀] (n : ℕ) :
    mmd ϕ ((P ^ n : Kernel X X) ∘ₘ μ₀) π ≤ C * θ ^ n := by
  have hcls : IsBoundedMeasurableClass (featureTestClass ϕ) :=
    IsUniformMMDRelaxed.isBoundedMeasurableClass_featureTestClass hrel hϕ
  obtain ⟨hC, hθ₀, -, hint_pow, hint_π, hmmd⟩ := hrel
  have hRHS_nonneg : 0 ≤ C * θ ^ n := mul_nonneg hC (pow_nonneg hθ₀ n)
  have hpt : (⨆ x : X, mmdEDist ϕ ((P ^ n) x) π) ≤ ENNReal.ofReal (C * θ ^ n) := by
    refine iSup_le fun x ↦ ?_
    rw [mmdEDist_eq_ofReal_norm_sub (hint_pow n x) hint_π,
      ← mmd_eq_norm_meanEmbedding_sub (hint_pow n x) hint_π]
    exact ENNReal.ofReal_le_ofReal (hmmd n x)
  have hle : mmdEDist ϕ ((P ^ n : Kernel X X) ∘ₘ μ₀) π ≤ ENNReal.ofReal (C * θ ^ n) := by
    calc mmdEDist ϕ ((P ^ n : Kernel X X) ∘ₘ μ₀) π
        ≤ ⨆ (μ : Measure X) (_ : IsProbabilityMeasure μ),
            mmdEDist ϕ ((P ^ n : Kernel X X) ∘ₘ μ) π :=
          le_iSup₂_of_le μ₀ inferInstance le_rfl
      _ = ⨆ x : X, mmdEDist ϕ ((P ^ n) x) π := iSup_ipmEDist_pow_comp_eq hcls P π n
      _ ≤ ENNReal.ofReal (C * θ ^ n) := hpt
  rw [mmd_def]
  exact ENNReal.toReal_le_of_le_ofReal hRHS_nonneg hle

/-- Equivalence between `IsUniformMMDRelaxed` and uniform geometric MMD decay over all initial
probability distributions $\mu_0 \in \mathcal{P}(X)$. -/
theorem isUniformMMDRelaxed_iff_forall_prob_comp [CompleteSpace H]
    {P : Kernel X X} [IsMarkovKernel P] {π : Measure X}
    {ϕ : X → H} (hϕ : StronglyMeasurable ϕ) {C θ : ℝ} :
    IsUniformMMDRelaxed P π ϕ C θ ↔
      0 ≤ C ∧ 0 ≤ θ ∧ θ < 1 ∧ Integrable ϕ π ∧
        (∀ (n : ℕ) (μ₀ : Measure X) [IsProbabilityMeasure μ₀],
          Integrable ϕ ((P ^ n : Kernel X X) ∘ₘ μ₀) ∧
            mmd ϕ ((P ^ n : Kernel X X) ∘ₘ μ₀) π ≤ C * θ ^ n) := by
  refine ⟨fun hrel ↦ ⟨hrel.1, hrel.2.1, hrel.2.2.1, hrel.2.2.2.2.1,
    fun n μ₀ _ ↦ ⟨hrel.integrable hϕ _, hrel.mmd_pow_comp_le hϕ μ₀ n⟩⟩, ?_⟩
  rintro ⟨hC, hθ₀, hθ₁, hint_π, hall⟩
  refine ⟨hC, hθ₀, hθ₁, fun n x ↦ ?_, hint_π, fun n x ↦ ?_⟩
  · have h := (hall n (Measure.dirac x)).1
    rwa [Measure.dirac_bind (P ^ n).measurable x] at h
  · have h := (hall n (Measure.dirac x)).2
    rwa [Measure.dirac_bind (P ^ n).measurable x] at h

/-- **Convergence in MMD from arbitrary initializations**: under `IsUniformMMDRelaxed` and strong
measurability of $\phi$, $\mathrm{MMD}_\phi(\mu P^n, \pi) \to 0$ as $n \to \infty$ for every
probability measure $\mu$. -/
theorem IsUniformMMDRelaxed.tendsto_mmd_pow_comp [CompleteSpace H]
    {P : Kernel X X} [IsMarkovKernel P] {π : Measure X} {ϕ : X → H} {C θ : ℝ}
    (hrel : IsUniformMMDRelaxed P π ϕ C θ) (hϕ : StronglyMeasurable ϕ)
    (μ : Measure X) [IsProbabilityMeasure μ] :
    Tendsto (fun n : ℕ ↦ mmd ϕ ((P ^ n : Kernel X X) ∘ₘ μ) π) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ ↦ C * θ ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hrel.2.1 hrel.2.2.1).const_mul C
  exact squeeze_zero (fun n ↦ mmd_nonneg ϕ _ π) (fun n ↦ hrel.mmd_pow_comp_le hϕ μ n) hlim

/-- **Uniqueness of the invariant probability measure**: if `IsUniformMMDRelaxed P π ϕ C θ` holds
for a strongly measurable feature map $\phi$ whose mean embedding separates probability measures,
then $\pi$ is the unique $P$-invariant probability measure on $X$. -/
theorem IsUniformMMDRelaxed.invariant_unique [CompleteSpace H]
    {P : Kernel X X} [IsMarkovKernel P] {π ν : Measure X}
    [IsProbabilityMeasure π] [IsProbabilityMeasure ν] {ϕ : X → H} {C θ : ℝ}
    (hrel : IsUniformMMDRelaxed P π ϕ C θ) (hϕ : StronglyMeasurable ϕ)
    (hinj : ∀ (μ₁ μ₂ : Measure X) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂],
      meanEmbedding ϕ μ₁ = meanEmbedding ϕ μ₂ → μ₁ = μ₂)
    (hν : P.Invariant ν) :
    ν = π := by
  have hconst : (fun n : ℕ ↦ mmd ϕ ((P ^ n : Kernel X X) ∘ₘ ν) π) = fun _ ↦ mmd ϕ ν π := by
    ext n; rw [hν.pow_comp n]
  have hlim := hrel.tendsto_mmd_pow_comp hϕ ν
  rw [hconst] at hlim
  have hmmd0 : mmd ϕ ν π = 0 := tendsto_nhds_unique tendsto_const_nhds hlim
  rw [mmd_eq_norm_meanEmbedding_sub (hrel.integrable hϕ ν) hrel.2.2.2.2.1,
    norm_eq_zero, sub_eq_zero] at hmmd0
  exact hinj ν π hmmd0

/-- **One-step MMD contraction for a bounded feature map implies uniform MMD relaxation**: if
$\|\phi(x)\|_{\mathcal{H}} \le \kappa$ for all $x \in X$ and
$\mathrm{MMD}_\phi(\mu P, \pi) \le \theta\,\mathrm{MMD}_\phi(\mu, \pi)$ for all probability
measures $\mu$ with $\theta \in [0, 1)$, then `IsUniformMMDRelaxed P π ϕ (2 * κ) θ` holds. -/
theorem isUniformMMDRelaxed_of_oneStep_contraction [CompleteSpace H]
    {P : Kernel X X} [IsMarkovKernel P] {π : Measure X} [IsProbabilityMeasure π]
    {ϕ : X → H} {κ θ : ℝ} (hϕ_meas : StronglyMeasurable ϕ) (hϕ_bdd : ∀ x, ‖ϕ x‖ ≤ κ)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1)
    (hstep : ∀ (μ : Measure X) [IsProbabilityMeasure μ], mmd ϕ (P ∘ₘ μ) π ≤ θ * mmd ϕ μ π) :
    IsUniformMMDRelaxed P π ϕ (2 * κ) θ := by
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure π
  have hκ : 0 ≤ κ := (norm_nonneg (ϕ x₀)).trans (hϕ_bdd x₀)
  have hint_all (σ : Measure X) [IsFiniteMeasure σ] : Integrable ϕ σ :=
    Integrable.of_bound hϕ_meas.aestronglyMeasurable κ (.of_forall hϕ_bdd)
  have hπ_norm : ‖meanEmbedding ϕ π‖ ≤ κ :=
    (norm_integral_le_integral_norm ϕ).trans
      ((integral_mono (hint_all π).norm (integrable_const κ) hϕ_bdd).trans_eq (by simp))
  have hrad (x : X) : mmd ϕ (Measure.dirac x) π ≤ 2 * κ := by
    rw [mmd_eq_norm_meanEmbedding_sub (hint_all _) (hint_all π),
      meanEmbedding_dirac_of_stronglyMeasurable hϕ_meas x]
    calc ‖ϕ x - meanEmbedding ϕ π‖
        ≤ ‖ϕ x‖ + ‖meanEmbedding ϕ π‖ := norm_sub_le _ _
      _ ≤ κ + κ := add_le_add (hϕ_bdd x) hπ_norm
      _ = 2 * κ := by ring
  refine IsUniformMMDRelaxed.of_norm_le hϕ_meas hϕ_bdd (by positivity) hθ₀ hθ₁ fun n x ↦ ?_
  induction n with
  | zero =>
    simpa [Kernel.one_def, Kernel.id_apply] using hrad x
  | succ n ih =>
    have hsucc : (P ^ (n + 1)) x = P ∘ₘ ((P ^ n) x) := by
      rw [Nat.add_comm n 1, pow_add, pow_one]
      rfl
    calc mmd ϕ ((P ^ (n + 1)) x) π
        = mmd ϕ (P ∘ₘ ((P ^ n) x)) π := by rw [hsucc]
      _ ≤ θ * mmd ϕ ((P ^ n) x) π := hstep ((P ^ n) x)
      _ ≤ θ * (2 * κ * θ ^ n) := mul_le_mul_of_nonneg_left ih hθ₀
      _ = 2 * κ * θ ^ (n + 1) := by rw [pow_succ']; ring

end UniformMMDRelaxation

end Papers.arxiv_2610_13916
