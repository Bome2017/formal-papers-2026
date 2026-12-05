module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Ferko, James Halverson, Aaron
   Mutchler, "Universality of Neural Network Field Theory", arXiv:2601.14453 (v1),
   https://arxiv.org/abs/2601.14453. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_14453.GQSUniversality
public import PaperLib.Analysis.Distribution.SchwartzSpace.TemperedBorel
public import PaperLib.MeasureTheory.Constructions.BinaryExpansion
public import TauCeti.Probability.Quantile
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Data.Nat.Pairing
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Metrizable.ContinuousMap
import Mathlib.Topology.UniformSpace.CompactConvergence

/-!
# QFT Universality Over Tempered Distributions and Uniform Sampling

This module formalizes QFT universality over the space of tempered distributions $\mathcal{S}'(
\mathbb{R}^d)$ and its real-Hermite subspace, square-integrable and continuous-function GQS
examples, uniform $[0, 1]$ inverse-transform sampling, and Cantor-diagonalization splitting of a
single uniform draw into countably many i.i.d. uniform draws, all proved under standard Lean
axioms.

## Main declarations

- Tempered distributions and Hermitian QFT fields: `isExactGQS_temperedDistribution`,
  `hasBijectiveMeasurableNNRep_piReal_temperedDistribution`,
  `hasCountableParamNNRep_temperedDistribution`,
  `hasBijectiveMeasurableNNRep_unitIcc_temperedDistribution`,
  `hasUnitIntervalNNRep_temperedDistribution`, `paramCorrelator_re_temperedDistribution_eq`,
  `not_firstCountableTopology_temperedDistribution`,
  `not_pseudoMetrizableSpace_temperedDistribution`,
  `temperedDistribution_tsum_hermite_expansion`,
  `temperedDistribution_tsum_hermite_expansion_one`,
  `temperedDistribution_exists_pow_bound_hermiteSeq`,
  `temperedDistribution_ofHermiteSeq_hermiteSeq`, `hermitianTemperedSet`, `HermitianTempered`,
  `isClosed_hermitianTemperedSet`, `isLusinSpace_hermitianTempered`,
  `standardBorelSpace_hermitianTempered`, `uncountable_hermitianTempered`,
  `isExactGQS_hermitianTempered`, `hasCountableParamNNRep_hermitianTempered`,
  `paramCorrelator_re_hermitianTempered_eq`.
- Function-space GQS examples: `separableSpace_lpTwo_Icc`, `polishSpace_lpTwo_Icc`,
  `uncountable_lpTwo_Icc`, `isExactGQS_lpTwo_Icc`, `polishSpace_continuousMap_Icc`,
  `uncountable_continuousMap_Icc`, `isExactGQS_continuousMap_Icc`,
  `polishSpace_continuousMap_euclidean`, `uncountable_continuousMap_euclidean`,
  `isExactGQS_continuousMap_euclidean`.
- Uniform `[0, 1]` sampling and Cantor diagonalization: `hasUniformUnitNNRep_of_isExactGQS`,
  `hasUniformUnitNNRep_of_isAlmostSureGQS`, `paramCorrelator_uniformUnitNNRep_eq`,
  `cantorDiagonalSplit`, `cantorDiagonalSplit_def`, `cantorDiagonalSplit_apply`,
  `measurable_cantorDiagonalSplit`, `map_cantorDiagonalSplit`.

## Source correspondence

Source file: `letter.tex` (`arXiv:2601.14453v1`).

- Tempered distributions, Hermite expansion, non-metrizability, and function spaces:
  `isExactGQS_temperedDistribution`, `HermitianTempered`,
  `isExactGQS_lpTwo_Icc`, `isExactGQS_continuousMap_Icc`, `isExactGQS_continuousMap_euclidean`.
- Uniform `[0, 1]` sampling and Cantor diagonalization:
  `hasUniformUnitNNRep_of_isExactGQS`, `hasUniformUnitNNRep_of_isAlmostSureGQS`,
  `cantorDiagonalSplit`, `map_cantorDiagonalSplit`.
-/

public section

namespace Papers.arxiv_2601_14453

open MeasureTheory Set Filter Function TopologicalSpace Topology
open scoped ENNReal BigOperators SchwartzMap

section TemperedDistributionUniversality

variable {Ω : Type*}

/-- **Main QFT Universality Theorem (GQS property)**: every measurable random tempered distribution
valued in `𝓢'(ℝ^d)` is an exact generalized quantum system. -/
theorem isExactGQS_temperedDistribution {d : ℕ} [MeasurableSpace Ω]
    [MeasurableSpace (TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ)]
    [BorelSpace (TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ)]
    {x : Ω → TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ} (hx : Measurable x) :
    IsExactGQS x :=
  have := TemperedDistribution.isLusinSpace_euclidean d
  have := TemperedDistribution.uncountable_euclidean d
  isExactGQS_of_isLusinSpace hx

/-- Every measurable random tempered distribution admits a Borel-invertible countable-parameter NN
representation in `ℕ → ℝ`. -/
theorem hasBijectiveMeasurableNNRep_piReal_temperedDistribution {d : ℕ} [MeasurableSpace Ω]
    [MeasurableSpace (TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ)]
    [BorelSpace (TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ)]
    {x : Ω → TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ} (hx : Measurable x) :
    HasBijectiveMeasurableNNRep x (ℕ → ℝ) :=
  hasBijectiveMeasurableNNRep_piReal_of_isExactGQS (isExactGQS_temperedDistribution hx)

/-- Every Euclidean QFT modeled as a measurable random element of `𝓢'(ℝ^d)` admits a countable
neural network representation. -/
theorem hasCountableParamNNRep_temperedDistribution {d : ℕ} [MeasurableSpace Ω]
    [MeasurableSpace (TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ)]
    [BorelSpace (TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ)]
    {x : Ω → TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ} (hx : Measurable x) :
    HasCountableParamNNRep x :=
  hasCountableParamNNRep_of_isExactGQS (isExactGQS_temperedDistribution hx)

/-- Every measurable random tempered distribution admits a Borel-invertible unit-interval NN
representation in `[0, 1]`. -/
theorem hasBijectiveMeasurableNNRep_unitIcc_temperedDistribution {d : ℕ} [MeasurableSpace Ω]
    [MeasurableSpace (TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ)]
    [BorelSpace (TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ)]
    {x : Ω → TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ} (hx : Measurable x) :
    HasBijectiveMeasurableNNRep x (Set.Icc (0 : ℝ) 1) :=
  hasBijectiveMeasurableNNRep_unitIcc_of_isExactGQS (isExactGQS_temperedDistribution hx)

/-- Every measurable random tempered distribution admits a single-parameter NN representation in
`[0, 1]`. -/
theorem hasUnitIntervalNNRep_temperedDistribution {d : ℕ} [MeasurableSpace Ω]
    [MeasurableSpace (TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ)]
    [BorelSpace (TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ)]
    {x : Ω → TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ} (hx : Measurable x) :
    HasUnitIntervalNNRep x :=
  hasUnitIntervalNNRep_of_isExactGQS (isExactGQS_temperedDistribution hx)

/-- Real-part smeared `n`-point correlators of a random tempered distribution equal the parameter
correlators of its canonical countable-parameter NN representation. -/
theorem paramCorrelator_re_temperedDistribution_eq [MeasurableSpace Ω] {d : ℕ}
    [MeasurableSpace (TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ)]
    [BorelSpace (TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ)]
    (P : Measure Ω) {x : Ω → TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ}
    (hx : Measurable x) {n : ℕ} (f : Fin n → 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    let rep := nnRepPiReal (isExactGQS_temperedDistribution hx)
    paramCorrelator (rep.parameterMeasure P) (fun θ g ↦ (rep.phi θ g).re) f =
      outputCorrelator P (fun ω g ↦ (x ω g).re) f := by
  intro rep
  have hre : Measurable (fun T : TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ ↦
      fun g ↦ (T g).re) :=
    measurable_pi_iff.mpr fun g ↦
      (Complex.continuous_re.comp (continuous_eval_const g)).measurable
  rw [NNRepresentation.parameterMeasure_def]
  exact paramCorrelator_eq_outputCorrelator_of_factorizes P (fun ω g ↦ (x ω g).re)
    rep.theta (fun θ g ↦ (rep.phi θ g).re) rep.measurable_theta (hre.comp rep.measurable_phi)
    (funext fun ω ↦ funext fun g ↦ by simp [rep.factorizes_apply]) f

/-- For `0 < d`, `TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ` is not first-countable. -/
theorem not_firstCountableTopology_temperedDistribution {d : ℕ} (hd : 0 < d) :
    ¬ FirstCountableTopology (TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ) :=
  TemperedDistribution.not_firstCountableTopology_euclidean hd

/-- For `0 < d`, `TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ` is not pseudometrizable
(so its GQS universality cannot be obtained from Polishness/metrizability). -/
theorem not_pseudoMetrizableSpace_temperedDistribution {d : ℕ} (hd : 0 < d) :
    ¬ PseudoMetrizableSpace (TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ) :=
  TemperedDistribution.not_pseudoMetrizableSpace_euclidean hd

/-- Explicit multi-dimensional Hermite series expansion of a tempered distribution. -/
theorem temperedDistribution_tsum_hermite_expansion {d : ℕ}
    (T : TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ)
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    ∑' α : Fin d → ℕ,
      SchwartzMap.hermiteCoeffCLM d α f * T (SchwartzMap.hermitePiSchwartz d α) = T f :=
  TemperedDistribution.tsum_hermite_expansion T f

/-- Explicit 1D Hermite series expansion `T(f) = ∑' k, c_k(f) T(φ_k)`. -/
theorem temperedDistribution_tsum_hermite_expansion_one
    (T : TemperedDistribution (EuclideanSpace ℝ (Fin 1)) ℂ)
    (f : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) :
    ∑' k : ℕ, SchwartzMap.hermiteCoeffCLM 1 (fun _ ↦ k) f *
      T (SchwartzMap.hermitePiSchwartz 1 (fun _ ↦ k)) = T f :=
  TemperedDistribution.tsum_hermite_expansion_one T f

/-- Polynomial growth of the Hermite coefficients of any tempered distribution. -/
theorem temperedDistribution_exists_pow_bound_hermiteSeq {d : ℕ}
    (T : TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ) :
    ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ α : Fin d → ℕ,
      ‖T (SchwartzMap.hermitePiSchwartz d α)‖ ≤ C * (1 + ∑ i : Fin d, (α i : ℝ)) ^ N :=
  TemperedDistribution.exists_pow_bound_hermiteSeq T

/-- Reconstruction of any tempered distribution from its Hermite sequence. -/
theorem temperedDistribution_ofHermiteSeq_hermiteSeq {d : ℕ}
    (T : TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ) (N : ℕ) (C : ℝ)
    (hy : ∀ α : Fin d → ℕ,
      ‖TemperedDistribution.hermiteSeq d T α‖ ≤ C * (1 + ∑ i : Fin d, (α i : ℝ)) ^ N) :
    TemperedDistribution.ofHermiteSeq (TemperedDistribution.hermiteSeq d T) N C hy = T :=
  TemperedDistribution.ofHermiteSeq_hermiteSeq T N C hy

/-- Closed subset of tempered distributions having real evaluations on every multi-dimensional
Hermite Schwartz basis element (modeling real scalar QFT fields). -/
def hermitianTemperedSet (d : ℕ) :
    Set (TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ) :=
  { T | ∀ α : Fin d → ℕ, (T (SchwartzMap.hermitePiSchwartz d α)).im = 0 }

/-- Subtype of tempered distributions with real Hermite coefficients. -/
abbrev HermitianTempered (d : ℕ) : Type :=
  { T : TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ //
      ∀ α : Fin d → ℕ, (T (SchwartzMap.hermitePiSchwartz d α)).im = 0 }

/-- The real-Hermite condition defines a closed subset of `TemperedDistribution`. -/
theorem isClosed_hermitianTemperedSet (d : ℕ) : IsClosed (hermitianTemperedSet d) := by
  have heq : hermitianTemperedSet d =
      ⋂ α : Fin d → ℕ, (fun T : TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ ↦
        (T (SchwartzMap.hermitePiSchwartz d α)).im) ⁻¹' {0} := by
    ext T
    simp [hermitianTemperedSet]
  rw [heq]
  exact isClosed_iInter fun α ↦
    isClosed_singleton.preimage (Complex.continuous_im.comp (continuous_eval_const _))

/-- `HermitianTempered d` is a Lusin topological space. -/
theorem isLusinSpace_hermitianTempered (d : ℕ) : IsLusinSpace (HermitianTempered d) :=
  have := TemperedDistribution.isLusinSpace_euclidean d
  (isClosed_hermitianTemperedSet d).isLusinSpace

/-- `HermitianTempered d` with its Borel `σ`-algebra is a standard Borel space. -/
theorem standardBorelSpace_hermitianTempered (d : ℕ)
    [MeasurableSpace (TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ)]
    [BorelSpace (TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ)] :
    StandardBorelSpace (HermitianTempered d) :=
  have := isLusinSpace_hermitianTempered d
  IsLusinSpace.standardBorelSpace (HermitianTempered d)

/-- `HermitianTempered d` is uncountable for every `d : ℕ`. -/
theorem uncountable_hermitianTempered (d : ℕ) : Uncountable (HermitianTempered d) := by
  classical
  let ι : ℝ → HermitianTempered d := fun r ↦
    ⟨TemperedDistribution.ofHermiteSeq (fun α ↦ if α = 0 then (r : ℂ) else 0) 0 |r| fun α ↦ by
      rw [pow_zero, mul_one]
      split_ifs <;> simp,
     fun α ↦ by
      rw [TemperedDistribution.ofHermiteSeq_hermitePiSchwartz]
      split_ifs <;> simp⟩
  have hinj : Injective ι := fun r₁ r₂ h ↦ by
    have h0 := DFunLike.congr_fun (congrArg Subtype.val h) (SchwartzMap.hermitePiSchwartz d 0)
    have hc : (r₁ : ℂ) = (r₂ : ℂ) := by simpa [ι] using h0
    exact Complex.ofReal_injective hc
  exact Function.Injective.uncountable hinj

/-- Every measurable random field valued in `HermitianTempered d` (real scalar QFT) is an exact
GQS. -/
theorem isExactGQS_hermitianTempered {d : ℕ} [MeasurableSpace Ω]
    [MeasurableSpace (TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ)]
    [BorelSpace (TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ)]
    {x : Ω → HermitianTempered d} (hx : Measurable x) :
    IsExactGQS x :=
  have := isLusinSpace_hermitianTempered d
  have := uncountable_hermitianTempered d
  isExactGQS_of_isLusinSpace hx

/-- Every measurable random field valued in `HermitianTempered d` admits a countable-parameter NN
representation in `ℕ → ℝ`. -/
theorem hasCountableParamNNRep_hermitianTempered {d : ℕ} [MeasurableSpace Ω]
    [MeasurableSpace (TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ)]
    [BorelSpace (TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ)]
    {x : Ω → HermitianTempered d} (hx : Measurable x) :
    HasCountableParamNNRep x :=
  hasCountableParamNNRep_of_isExactGQS (isExactGQS_hermitianTempered hx)

/-- Real-part smeared correlator equality for real scalar QFT fields in `HermitianTempered d`. -/
theorem paramCorrelator_re_hermitianTempered_eq [MeasurableSpace Ω] {d : ℕ}
    [MeasurableSpace (TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ)]
    [BorelSpace (TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ)]
    (P : Measure Ω) {x : Ω → HermitianTempered d} (hx : Measurable x)
    {n : ℕ} (f : Fin n → 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    let rep := nnRepPiReal (isExactGQS_hermitianTempered hx)
    paramCorrelator (rep.parameterMeasure P) (fun θ g ↦ ((rep.phi θ).1 g).re) f =
      outputCorrelator P (fun ω g ↦ ((x ω).1 g).re) f := by
  intro rep
  have hre : Measurable (fun T : HermitianTempered d ↦ fun g ↦ (T.1 g).re) :=
    measurable_pi_iff.mpr fun g ↦
      (Complex.continuous_re.comp
        ((continuous_eval_const g).comp continuous_subtype_val)).measurable
  rw [NNRepresentation.parameterMeasure_def]
  exact paramCorrelator_eq_outputCorrelator_of_factorizes P (fun ω g ↦ ((x ω).1 g).re)
    rep.theta (fun θ g ↦ ((rep.phi θ).1 g).re) rep.measurable_theta (hre.comp rep.measurable_phi)
    (funext fun ω ↦ funext fun g ↦ by simp [rep.factorizes_apply]) f

end TemperedDistributionUniversality

section FunctionSpaceGQSExamples

variable {Ω : Type*}

/-- `Lp ℝ 2 (volume.restrict (Set.Icc a b))` is separable. -/
theorem separableSpace_lpTwo_Icc (a b : ℝ) :
    SeparableSpace (Lp ℝ 2 (volume.restrict (Set.Icc a b))) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  have : IsFiniteMeasure (volume.restrict (Set.Icc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  infer_instance

/-- `Lp ℝ 2 (volume.restrict (Set.Icc a b))` is a Polish space. -/
theorem polishSpace_lpTwo_Icc (a b : ℝ) :
    PolishSpace (Lp ℝ 2 (volume.restrict (Set.Icc a b))) := by
  have := separableSpace_lpTwo_Icc a b
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  infer_instance

/-- For `a < b`, `Lp ℝ 2 (volume.restrict (Set.Icc a b))` is uncountable. -/
theorem uncountable_lpTwo_Icc {a b : ℝ} (hab : a < b) :
    Uncountable (Lp ℝ 2 (volume.restrict (Set.Icc a b))) := by
  let μ : Measure ℝ := volume.restrict (Set.Icc a b)
  have hfin : IsFiniteMeasure μ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  let u : Lp ℝ 2 μ := BoundedContinuousFunction.toLp 2 μ ℝ (BoundedContinuousFunction.const ℝ 1)
  have hu : u ≠ 0 := by
    intro hu0
    have hae : (u : ℝ → ℝ) =ᵐ[μ] (1 : ℝ → ℝ) :=
      BoundedContinuousFunction.coeFn_toLp (E := ℝ) 2 μ ℝ (BoundedContinuousFunction.const ℝ 1)
    have hz : (u : ℝ → ℝ) =ᵐ[μ] (0 : ℝ → ℝ) := by
      simpa [hu0] using (Lp.coeFn_zero ℝ 2 μ)
    have h10 : (1 : ℝ → ℝ) =ᵐ[μ] (0 : ℝ → ℝ) := hae.symm.trans hz
    have hnull : μ Set.univ = 0 := by
      have h10' : ∀ᵐ x ∂μ, (1 : ℝ) = 0 := h10
      rw [ae_iff] at h10'
      convert h10' using 2
      ext x
      simp
    rw [Measure.restrict_apply_univ, Real.volume_Icc] at hnull
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' hnull
  exact Function.Injective.uncountable (smul_left_injective ℝ hu)

/-- For `a < b`, every measurable `L^2([a, b])`-valued process is an exact GQS (and hence admits
countable-parameter and single-parameter NN representations). -/
theorem isExactGQS_lpTwo_Icc {a b : ℝ} (hab : a < b) [MeasurableSpace Ω]
    [MeasurableSpace (Lp ℝ 2 (volume.restrict (Set.Icc a b)))]
    [BorelSpace (Lp ℝ 2 (volume.restrict (Set.Icc a b)))]
    {x : Ω → Lp ℝ 2 (volume.restrict (Set.Icc a b))} (hx : Measurable x) :
    IsExactGQS x :=
  have := polishSpace_lpTwo_Icc a b
  have := uncountable_lpTwo_Icc hab
  isExactGQS_of_polishSpace hx

/-- `C(Set.Icc a b, ℝ)` is a Polish space. -/
theorem polishSpace_continuousMap_Icc (a b : ℝ) : PolishSpace C(Set.Icc a b, ℝ) := by
  have : CompactSpace (Set.Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  let := UniformSpace.metricSpace C(Set.Icc a b, ℝ)
  infer_instance

/-- For `a < b`, `C(Set.Icc a b, ℝ)` is uncountable. -/
theorem uncountable_continuousMap_Icc {a b : ℝ} (hab : a < b) :
    Uncountable C(Set.Icc a b, ℝ) :=
  Function.Injective.uncountable (f := fun r : ℝ ↦ ContinuousMap.const (Set.Icc a b) r)
    fun _ _ h ↦ DFunLike.congr_fun h ⟨a, left_mem_Icc.mpr hab.le⟩

/-- For `a < b`, every measurable `C([a, b], ℝ)`-valued process is an exact GQS. -/
theorem isExactGQS_continuousMap_Icc {a b : ℝ} (hab : a < b) [MeasurableSpace Ω]
    {x : Ω → C(Set.Icc a b, ℝ)} (hx : Measurable x) :
    IsExactGQS x :=
  have := polishSpace_continuousMap_Icc a b
  have := uncountable_continuousMap_Icc hab
  isExactGQS_of_polishSpace hx

/-- `C(EuclideanSpace ℝ (Fin d), ℝ)` is a Polish space for every dimension `d : ℕ`. -/
theorem polishSpace_continuousMap_euclidean (d : ℕ) :
    PolishSpace C(EuclideanSpace ℝ (Fin d), ℝ) := by
  let := UniformSpace.metricSpace C(EuclideanSpace ℝ (Fin d), ℝ)
  infer_instance

/-- `C(EuclideanSpace ℝ (Fin d), ℝ)` is uncountable for every `d : ℕ`. -/
theorem uncountable_continuousMap_euclidean (d : ℕ) :
    Uncountable C(EuclideanSpace ℝ (Fin d), ℝ) :=
  Function.Injective.uncountable
    (f := fun r : ℝ ↦ ContinuousMap.const (EuclideanSpace ℝ (Fin d)) r)
    fun _ _ h ↦ DFunLike.congr_fun h 0

/-- Every measurable process valued in `C(ℝ^d, ℝ)` is an exact GQS. -/
theorem isExactGQS_continuousMap_euclidean {d : ℕ} [MeasurableSpace Ω]
    {x : Ω → C(EuclideanSpace ℝ (Fin d), ℝ)} (hx : Measurable x) :
    IsExactGQS x :=
  have := polishSpace_continuousMap_euclidean d
  have := uncountable_continuousMap_euclidean d
  isExactGQS_of_polishSpace hx

end FunctionSpaceGQSExamples

section UniformSamplingAndCantorDiagonalization

variable {Ω X S T : Type*}

/-- **Uniform `[0, 1]` sampling universality (exact GQS)**: for any probability measure `P` and any
exact GQS `x : Ω → X`, the law `Measure.map x P` equals the pushforward of the uniform Lebesgue
measure on `[0, 1]` along a measurable architecture `φ : [0, 1] → X`. -/
theorem hasUniformUnitNNRep_of_isExactGQS [MeasurableSpace Ω] [MeasurableSpace X]
    (P : Measure Ω) [IsProbabilityMeasure P] {x : Ω → X} (hx : IsExactGQS x) :
    HasUniformUnitNNRep P x := by
  have := hx.standardBorelSpace
  have := hx.uncountable
  let e : X ≃ᵐ ℝ := borelEquivReal_of_standardBorel X
  let μ : Measure ℝ := Measure.map (e ∘ x) P
  have hμ_prob : IsProbabilityMeasure μ := inferInstance
  let φ : Set.Icc (0 : ℝ) 1 → X := fun u ↦ e.symm (μ.quantile (u : ℝ))
  have hφ_meas : Measurable φ :=
    e.symm.measurable.comp ((Measure.measurable_quantile μ).comp measurable_subtype_coe)
  rw [hasUniformUnitNNRep_iff]
  refine ⟨φ, hφ_meas, ?_⟩
  have hcomp : φ = e.symm ∘ μ.quantile ∘ (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) := rfl
  rw [hcomp, ← Measure.map_map e.symm.measurable ((Measure.measurable_quantile μ).comp
    measurable_subtype_coe), ← Measure.map_map (Measure.measurable_quantile μ)
    measurable_subtype_coe, unitInterval.measurePreserving_coe.map_eq,
    ← MeasureTheory.restrict_Ioo_eq_restrict_Icc, Measure.map_quantile_volume_Ioo μ]
  change Measure.map e.symm (Measure.map (e ∘ x) P) = Measure.map x P
  rw [Measure.map_map e.symm.measurable (e.measurable.comp hx.measurable)]
  congr 1
  ext ω
  exact e.symm_apply_apply (x ω)

/-- **Uniform `[0, 1]` sampling universality (almost-sure GQS)**: for any probability measure `P`
and almost-sure GQS `(x, X)`, the law `Measure.map x P` is realized as the pushforward of uniform
Lebesgue measure on `[0, 1]` along a measurable architecture `φ : [0, 1] → S`. -/
theorem hasUniformUnitNNRep_of_isAlmostSureGQS [MeasurableSpace Ω] [MeasurableSpace S]
    (P : Measure Ω) [IsProbabilityMeasure P] {x : Ω → S} {X : Set S}
    (hx : IsAlmostSureGQS P x X) :
    HasUniformUnitNNRep P x := by
  let xSub : Ω → X := fun ω ↦ by
    classical
    exact ⟨if x ω ∈ X then x ω else (hx.nonempty.some : S), by
      split_ifs with h
      · exact h
      · exact hx.nonempty.some.property⟩
  have hxSub_meas : Measurable xSub := by
    classical
    exact (Measurable.ite (hx.measurable hx.measurableSet)
      hx.measurable measurable_const).subtype_mk
  have hxSub_ae : (fun ω ↦ (xSub ω : S)) =ᵐ[P] x := by
    classical
    filter_upwards [hx.ae_mem] with ω hω
    simp [xSub, hω]
  have hxSub : IsExactGQS xSub := by
    rw [isExactGQS_iff]
    exact ⟨hxSub_meas, hx.standardBorelSpace, hx.uncountable⟩
  have hrep := hasUniformUnitNNRep_of_isExactGQS P hxSub
  rw [hasUniformUnitNNRep_iff] at hrep ⊢
  obtain ⟨φ₀, hφ₀_meas, hφ₀_map⟩ := hrep
  refine ⟨Subtype.val ∘ φ₀, measurable_subtype_coe.comp hφ₀_meas, ?_⟩
  rw [← Measure.map_map measurable_subtype_coe hφ₀_meas, hφ₀_map,
    Measure.map_map measurable_subtype_coe hxSub_meas]
  exact Measure.map_congr hxSub_ae

/-- Correlator preservation under a uniform `[0, 1]` representation on `T → ℝ`: a single
measurable `[0, 1]`-parameterized architecture `φ` simultaneously reproduces all finite-point
output-space correlators. -/
theorem paramCorrelator_uniformUnitNNRep_eq [MeasurableSpace Ω] (P : Measure Ω)
    {x : Ω → (T → ℝ)} (hx : Measurable x) (hrep : HasUniformUnitNNRep P x) :
    ∃ φ : Set.Icc (0 : ℝ) 1 → (T → ℝ),
      Measurable φ ∧ ∀ {n : ℕ} (t : Fin n → T),
        paramCorrelator (volume : Measure (Set.Icc (0 : ℝ) 1)) φ t = outputCorrelator P x t := by
  rw [hasUniformUnitNNRep_iff] at hrep
  obtain ⟨φ, hφ_meas, hφ_map⟩ := hrep
  exact ⟨φ, hφ_meas, fun t ↦
    paramCorrelator_eq_outputCorrelator_of_map_eq P (volume : Measure (Set.Icc (0 : ℝ) 1))
      x φ hx hφ_meas hφ_map t⟩

private noncomputable def binaryToUnitIcc (α : ℕ → Bool) : Set.Icc (0 : ℝ) 1 :=
  ⟨MeasureTheory.binaryCantorToReal α, MeasureTheory.binaryCantorToReal_mem_Icc α⟩

private theorem measurable_binaryToUnitIcc : Measurable binaryToUnitIcc :=
  MeasureTheory.measurable_binaryCantorToReal.subtype_mk

private theorem map_binaryToUnitIcc_cantorUniformMeasure :
    MeasureTheory.cantorUniformMeasure.map binaryToUnitIcc =
      (volume : Measure (Set.Icc (0 : ℝ) 1)) := by
  refine unitInterval.measurableEmbedding_coe.map_injective ?_
  rw [Measure.map_map measurable_subtype_coe measurable_binaryToUnitIcc,
    unitInterval.measurePreserving_coe.map_eq]
  change MeasureTheory.cantorUniformMeasure.map MeasureTheory.binaryCantorToReal =
    volume.restrict (Set.Icc (0 : ℝ) 1)
  exact MeasureTheory.map_binaryCantorToReal_cantorUniformMeasure

/-- Cantor-diagonalization map splitting a single point `u ∈ [0, 1]` (via its canonical binary
digits and Cantor pairing `Nat.pair`) into a countable sequence of values in `[0, 1]`. -/
noncomputable def cantorDiagonalSplit (u : Set.Icc (0 : ℝ) 1) (i : ℕ) : Set.Icc (0 : ℝ) 1 :=
  binaryToUnitIcc fun j ↦ MeasureTheory.realToCantor (u : ℝ) (Nat.pair i j)

/-- Definitional expansion of `cantorDiagonalSplit`. -/
theorem cantorDiagonalSplit_def :
    cantorDiagonalSplit = fun (u : Set.Icc (0 : ℝ) 1) (i : ℕ) ↦
      ⟨MeasureTheory.binaryCantorToReal
          (fun j ↦ MeasureTheory.realToCantor (u : ℝ) (Nat.pair i j)),
        MeasureTheory.binaryCantorToReal_mem_Icc _⟩ := (rfl)

@[simp, grind =]
theorem cantorDiagonalSplit_apply (u : Set.Icc (0 : ℝ) 1) (i : ℕ) :
    cantorDiagonalSplit u i =
      ⟨MeasureTheory.binaryCantorToReal
          (fun j ↦ MeasureTheory.realToCantor (u : ℝ) (Nat.pair i j)),
        MeasureTheory.binaryCantorToReal_mem_Icc _⟩ := (rfl)

/-- Measurability of `cantorDiagonalSplit`. -/
theorem measurable_cantorDiagonalSplit : Measurable cantorDiagonalSplit := by
  refine measurable_pi_iff.mpr fun i ↦ measurable_binaryToUnitIcc.comp ?_
  refine measurable_pi_iff.mpr fun j ↦ ?_
  exact (measurable_pi_apply (Nat.pair i j)).comp
    (MeasureTheory.measurable_realToCantor.comp measurable_subtype_coe)

/-- **Cantor diagonalization of uniform draws**: pushing the uniform probability measure on `[0, 1]`
forward along `cantorDiagonalSplit` produces the countably infinite i.i.d. uniform product measure
`Measure.infinitePi (fun _ : ℕ ↦ (volume : Measure (Set.Icc (0 : ℝ) 1)))`. -/
theorem map_cantorDiagonalSplit :
    Measure.map cantorDiagonalSplit (volume : Measure (Set.Icc (0 : ℝ) 1)) =
      Measure.infinitePi (fun _ : ℕ ↦ (volume : Measure (Set.Icc (0 : ℝ) 1))) := by
  let reindex : (ℕ → Bool) → (ℕ × ℕ → Bool) :=
    MeasurableEquiv.piCongrLeft (fun _ : ℕ × ℕ ↦ Bool) Nat.pairEquiv.symm
  let splitRows : (ℕ × ℕ → Bool) → (ℕ → ℕ → Bool) :=
    MeasurableEquiv.curry ℕ ℕ Bool
  let decodeRows : (ℕ → ℕ → Bool) → (ℕ → Set.Icc (0 : ℝ) 1) :=
    fun γ i ↦ binaryToUnitIcc (γ i)
  have hreindex_meas : Measurable reindex :=
    (MeasurableEquiv.piCongrLeft (fun _ : ℕ × ℕ ↦ Bool) Nat.pairEquiv.symm).measurable
  have hsplit_meas : Measurable splitRows :=
    (MeasurableEquiv.curry ℕ ℕ Bool).measurable
  have hdecode_meas : Measurable decodeRows :=
    measurable_pi_iff.mpr fun i ↦ measurable_binaryToUnitIcc.comp (measurable_pi_apply i)
  have hcomp : cantorDiagonalSplit =
      decodeRows ∘ splitRows ∘ reindex ∘ MeasureTheory.realToCantor ∘ Subtype.val := by
    ext u i
    simp only [comp_apply, cantorDiagonalSplit, decodeRows, splitRows, reindex, binaryToUnitIcc]
    congr 1
    funext j
    rw [MeasurableEquiv.curry_apply, MeasurableEquiv.coe_piCongrLeft,
      Equiv.piCongrLeft_apply]
    simp
  rw [hcomp, ← Measure.map_map hdecode_meas
      (hsplit_meas.comp (hreindex_meas.comp
        (MeasureTheory.measurable_realToCantor.comp measurable_subtype_coe))),
    ← Measure.map_map hsplit_meas
      (hreindex_meas.comp (MeasureTheory.measurable_realToCantor.comp measurable_subtype_coe)),
    ← Measure.map_map hreindex_meas
      (MeasureTheory.measurable_realToCantor.comp measurable_subtype_coe),
    ← Measure.map_map MeasureTheory.measurable_realToCantor measurable_subtype_coe,
    unitInterval.measurePreserving_coe.map_eq,
    MeasureTheory.map_realToCantor_volume_restrict_Icc]
  have h1 : MeasureTheory.cantorUniformMeasure.map reindex =
      Measure.infinitePi (fun _ : ℕ × ℕ ↦ MeasureTheory.uniformBoolPMF.toMeasure) := by
    simpa [reindex, MeasureTheory.cantorUniformMeasure_def] using
      Measure.infinitePi_map_piCongrLeft
        (fun _ : ℕ × ℕ ↦ MeasureTheory.uniformBoolPMF.toMeasure) Nat.pairEquiv.symm
  have h2 : (Measure.infinitePi (fun _ : ℕ × ℕ ↦ MeasureTheory.uniformBoolPMF.toMeasure)).map
      splitRows = Measure.infinitePi (fun _ : ℕ ↦ MeasureTheory.cantorUniformMeasure) := by
    simpa [splitRows, MeasureTheory.cantorUniformMeasure_def] using
      Measure.infinitePi_map_curry (fun _ _ : ℕ ↦ MeasureTheory.uniformBoolPMF.toMeasure)
  rw [h1, h2]
  have h3 : (Measure.infinitePi (fun _ : ℕ ↦ MeasureTheory.cantorUniformMeasure)).map decodeRows =
      Measure.infinitePi (fun _ : ℕ ↦ MeasureTheory.cantorUniformMeasure.map binaryToUnitIcc) :=
    Measure.infinitePi_map_pi (fun _ : ℕ ↦ MeasureTheory.cantorUniformMeasure)
      (fun _ : ℕ ↦ measurable_binaryToUnitIcc)
  rw [h3]
  simp_rw [map_binaryToUnitIcc_cantorUniformMeasure]

end UniformSamplingAndCantorDiagonalization

end Papers.arxiv_2601_14453
