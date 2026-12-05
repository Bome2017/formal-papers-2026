module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tong Ye, Liu-Quan Yao, Shuai Yuan, Guanghui Wang,
"A Finite-Entropy Criterion for the Entropic Conditional Central Limit Theorem",
arXiv:2608.30579 (v1), https://arxiv.org/abs/2608.30579.
Original paper copyright (c) 2026 Tong Ye, Liu-Quan Yao, Shuai Yuan, Guanghui Wang, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by or affiliation with the original
authors or copyright holders is implied. See Papers/arxiv-2608.30579/README.md.
-/

public import Mathlib.Probability.HasCondDistrib
public import Mathlib.Probability.Kernel.CondDistrib
public import Papers.arxiv_2608_30579.EntropyInequalities
public import Papers.arxiv_2608_30579.FisherContinuity

import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.MeasurableIntegral
import TauCeti.InformationTheory.KullbackLeibler.Pinsker

/-!
# Conditional Information Functionals, Tail Extraction, and Weighted-L1 Continuity

Regular conditional information-theoretic functionals on Markov kernels and random-variable pairs,
uniform tail-event extraction via Markov's inequality, and Lipschitz continuity on `WeightedL1`
for `arXiv:2608.30579v1`.

## Main declarations

- `Papers.«arxiv-2608.30579».condDiffEntropy`, `Papers.«arxiv-2608.30579».condVariance`,
  `Papers.«arxiv-2608.30579».condLocationFisherInfo`,
  `Papers.«arxiv-2608.30579».condTailSecondMoment`,
  `Papers.«arxiv-2608.30579».condGaussianKLDiv`, and their random-variable versions
  `Papers.«arxiv-2608.30579».condDiffEntropyRV`, `Papers.«arxiv-2608.30579».condVarianceRV`,
  `Papers.«arxiv-2608.30579».condLocationFisherInfoRV`,
  `Papers.«arxiv-2608.30579».condTailSecondMomentRV`,
  `Papers.«arxiv-2608.30579».condGaussianKLDivRV`.
- `Papers.«arxiv-2608.30579».measurable_condMean`,
  `Papers.«arxiv-2608.30579».measurable_condVariance`,
  `Papers.«arxiv-2608.30579».measurable_condTailSecondMoment`,
  `Papers.«arxiv-2608.30579».measurable_gaussianSmoothedNegentropy`,
  `Papers.«arxiv-2608.30579».measurable_gaussianSmoothedFisherInfo`,
  `Papers.«arxiv-2608.30579».aemeasurable_diffEntropy_kernel`.
- `Papers.«arxiv-2608.30579».condDiffEntropy_le_log_condVariance`,
  `Papers.«arxiv-2608.30579».condGaussianKLDiv_le_sub_toReal_condDiffEntropy`,
  `Papers.«arxiv-2608.30579».condSetDiff_sq_le_half_condGaussianKLDiv`.
- `Papers.«arxiv-2608.30579».exists_antitone_tail_envelope_and_prob_compl_le`: Markov-inequality
  uniform tail-envelope extraction for sequences of conditional laws.

## Source correspondence

- `finite_entropy_cclt_arxiv.tex` (`arXiv:2608.30579v1`):
  - Section 2 (`\label{th:main}`, `\label{rem:relative-entropy}`), Eqs. (2.1)–(2.10).
  - Section 3.2 (`\label{prop:conditional-fisher}`), Eqs. (3.5)–(3.15).
  - Section 4 (`\label{sec:proof}`), Eqs. (4.8)–(4.11).
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2608_30579

/-! ### Conditional information-theoretic functionals on Markov kernels and random variables -/

section ConditionalFunctionals

/-- Expected conditional differential entropy `𝔼[h(κ(Y))] ∈ [-∞, +∞]` for a Markov kernel
`κ : Kernel 𝓨 ℝ` under base measure `ν : Measure 𝓨`. -/
@[expose] noncomputable def condDiffEntropy {𝓨 : Type*} [MeasurableSpace 𝓨] (κ : Kernel 𝓨 ℝ)
    (ν : Measure 𝓨) : EReal :=
  erealExpect (fun y ↦ diffEntropy (κ y)) ν

/-- Definitional unfolding of `Papers.«arxiv-2608.30579».condDiffEntropy`. -/
lemma condDiffEntropy_def {𝓨 : Type*} [MeasurableSpace 𝓨] (κ : Kernel 𝓨 ℝ) (ν : Measure 𝓨) :
    condDiffEntropy κ ν = erealExpect (fun y ↦ diffEntropy (κ y)) ν := rfl

/-- Expected conditional variance `𝔼[Var(κ(Y))]` for a Markov kernel `κ : Kernel 𝓨 ℝ` under
base measure `ν : Measure 𝓨`. -/
@[expose] noncomputable def condVariance {𝓨 : Type*} [MeasurableSpace 𝓨] (κ : Kernel 𝓨 ℝ)
    (ν : Measure 𝓨) : ℝ :=
  ∫ y, Var[id; κ y] ∂ν

/-- Definitional unfolding of `Papers.«arxiv-2608.30579».condVariance`. -/
lemma condVariance_def {𝓨 : Type*} [MeasurableSpace 𝓨] (κ : Kernel 𝓨 ℝ) (ν : Measure 𝓨) :
    condVariance κ ν = ∫ y, Var[id; κ y] ∂ν := rfl

/-- Expected conditional location Fisher information `𝔼[J(κ(Y))]` for a Markov kernel
`κ : Kernel 𝓨 ℝ` under base measure `ν : Measure 𝓨`. -/
@[expose] noncomputable def condLocationFisherInfo {𝓨 : Type*} [MeasurableSpace 𝓨] (κ : Kernel 𝓨 ℝ)
    (ν : Measure 𝓨) : ℝ :=
  ∫ y, (locationFisherInfo (κ y)).toReal ∂ν

/-- Definitional unfolding of `Papers.«arxiv-2608.30579».condLocationFisherInfo`. -/
lemma condLocationFisherInfo_def {𝓨 : Type*} [MeasurableSpace 𝓨] (κ : Kernel 𝓨 ℝ)
    (ν : Measure 𝓨) :
    condLocationFisherInfo κ ν = ∫ y, (locationFisherInfo (κ y)).toReal ∂ν := rfl

/-- Expected conditional tail second moment `𝔼[L_{κ(Y)}(R)]` for a Markov kernel
`κ : Kernel 𝓨 ℝ` under base measure `ν : Measure 𝓨`. -/
@[expose] noncomputable def condTailSecondMoment {𝓨 : Type*} [MeasurableSpace 𝓨] (κ : Kernel 𝓨 ℝ)
    (ν : Measure 𝓨) (R : ℝ) : ℝ :=
  ∫ y, tailSecondMoment (κ y) R ∂ν

/-- Definitional unfolding of `Papers.«arxiv-2608.30579».condTailSecondMoment`. -/
lemma condTailSecondMoment_def {𝓨 : Type*} [MeasurableSpace 𝓨] (κ : Kernel 𝓨 ℝ)
    (ν : Measure 𝓨) (R : ℝ) :
    condTailSecondMoment κ ν R = ∫ y, tailSecondMoment (κ y) R ∂ν := rfl

/-- Expected conditional relative entropy to the matched Gaussian
`𝔼[D(κ(Y) ‖ 𝒩(𝔼[κ(Y)], Var(κ(Y))))]` for a Markov kernel `κ : Kernel 𝓨 ℝ` under `ν`. -/
@[expose] noncomputable def condGaussianKLDiv {𝓨 : Type*} [MeasurableSpace 𝓨] (κ : Kernel 𝓨 ℝ)
    (ν : Measure 𝓨) : ℝ :=
  ∫ y, (klDiv (κ y) (gaussianReal (∫ x, x ∂(κ y)) (Var[id; κ y]).toNNReal)).toReal ∂ν

/-- Definitional unfolding of `Papers.«arxiv-2608.30579».condGaussianKLDiv`. -/
lemma condGaussianKLDiv_def {𝓨 : Type*} [MeasurableSpace 𝓨] (κ : Kernel 𝓨 ℝ)
    (ν : Measure 𝓨) :
    condGaussianKLDiv κ ν =
      ∫ y, (klDiv (κ y) (gaussianReal (∫ x, x ∂(κ y)) (Var[id; κ y]).toNNReal)).toReal ∂ν := rfl

/-- Expected conditional differential entropy `𝔼[h(X | Y)]` of a real random variable `X` given
`Y` under `P`, defined via Mathlib's regular conditional probability kernel `condDistrib X Y P`. -/
@[expose] noncomputable def condDiffEntropyRV {Ω 𝓨 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓨]
    (X : Ω → ℝ) (Y : Ω → 𝓨) (P : Measure Ω) [IsFiniteMeasure P] : EReal :=
  condDiffEntropy (condDistrib X Y P) (P.map Y)

/-- Definitional unfolding of `Papers.«arxiv-2608.30579».condDiffEntropyRV`. -/
lemma condDiffEntropyRV_def {Ω 𝓨 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓨]
    (X : Ω → ℝ) (Y : Ω → 𝓨) (P : Measure Ω) [IsFiniteMeasure P] :
    condDiffEntropyRV X Y P = condDiffEntropy (condDistrib X Y P) (P.map Y) := rfl

/-- Expected conditional variance `𝔼[Var(X | Y)]` of `X` given `Y` under `P`. -/
@[expose] noncomputable def condVarianceRV {Ω 𝓨 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓨]
    (X : Ω → ℝ) (Y : Ω → 𝓨) (P : Measure Ω) [IsFiniteMeasure P] : ℝ :=
  condVariance (condDistrib X Y P) (P.map Y)

/-- Definitional unfolding of `Papers.«arxiv-2608.30579».condVarianceRV`. -/
lemma condVarianceRV_def {Ω 𝓨 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓨]
    (X : Ω → ℝ) (Y : Ω → 𝓨) (P : Measure Ω) [IsFiniteMeasure P] :
    condVarianceRV X Y P = condVariance (condDistrib X Y P) (P.map Y) := rfl

/-- Expected conditional location Fisher information `𝔼[J(X | Y)]` of `X` given `Y` under `P`. -/
@[expose] noncomputable def condLocationFisherInfoRV {Ω 𝓨 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝓨] (X : Ω → ℝ) (Y : Ω → 𝓨) (P : Measure Ω) [IsFiniteMeasure P] : ℝ :=
  condLocationFisherInfo (condDistrib X Y P) (P.map Y)

/-- Definitional unfolding of `Papers.«arxiv-2608.30579».condLocationFisherInfoRV`. -/
lemma condLocationFisherInfoRV_def {Ω 𝓨 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓨]
    (X : Ω → ℝ) (Y : Ω → 𝓨) (P : Measure Ω) [IsFiniteMeasure P] :
    condLocationFisherInfoRV X Y P = condLocationFisherInfo (condDistrib X Y P) (P.map Y) := rfl

/-- Expected conditional tail second moment `𝔼[L_{X | Y}(R)]` of `X` given `Y` under `P`. -/
@[expose] noncomputable def condTailSecondMomentRV {Ω 𝓨 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝓨] (X : Ω → ℝ) (Y : Ω → 𝓨) (P : Measure Ω) [IsFiniteMeasure P]
    (R : ℝ) : ℝ :=
  condTailSecondMoment (condDistrib X Y P) (P.map Y) R

/-- Definitional unfolding of `Papers.«arxiv-2608.30579».condTailSecondMomentRV`. -/
lemma condTailSecondMomentRV_def {Ω 𝓨 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓨]
    (X : Ω → ℝ) (Y : Ω → 𝓨) (P : Measure Ω) [IsFiniteMeasure P] (R : ℝ) :
    condTailSecondMomentRV X Y P R = condTailSecondMoment (condDistrib X Y P) (P.map Y) R := rfl

/-- Expected conditional Gaussian relative entropy `𝔼[D(X | Y)]` of `X` given `Y` under `P`. -/
@[expose] noncomputable def condGaussianKLDivRV {Ω 𝓨 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝓨] (X : Ω → ℝ) (Y : Ω → 𝓨) (P : Measure Ω) [IsFiniteMeasure P] : ℝ :=
  condGaussianKLDiv (condDistrib X Y P) (P.map Y)

/-- Definitional unfolding of `Papers.«arxiv-2608.30579».condGaussianKLDivRV`. -/
lemma condGaussianKLDivRV_def {Ω 𝓨 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓨]
    (X : Ω → ℝ) (Y : Ω → 𝓨) (P : Measure Ω) [IsFiniteMeasure P] :
    condGaussianKLDivRV X Y P = condGaussianKLDiv (condDistrib X Y P) (P.map Y) := rfl

/-! ### Measurability of kernel information functionals -/

/-- The conditional mean `y ↦ ∫ x, x ∂(κ y)` is measurable for any kernel `κ : Kernel 𝓨 ℝ`. -/
theorem measurable_condMean {𝓨 : Type*} [MeasurableSpace 𝓨] (κ : Kernel 𝓨 ℝ) :
    Measurable (fun y ↦ ∫ x, x ∂(κ y)) :=
  (stronglyMeasurable_id.integral_kernel).measurable

/-- The conditional variance `y ↦ Var[id; κ y]` is measurable for any Markov kernel
`κ : Kernel 𝓨 ℝ`. -/
theorem measurable_condVariance {𝓨 : Type*} [MeasurableSpace 𝓨] (κ : Kernel 𝓨 ℝ)
    [IsMarkovKernel κ] :
    Measurable (fun y ↦ Var[id; κ y]) := by
  have hm : Measurable (fun y ↦ ∫ x, x ∂(κ y)) := measurable_condMean κ
  have hfn : StronglyMeasurable (Function.uncurry fun (y : 𝓨) (x : ℝ) ↦
      (x - ∫ z, z ∂(κ y)) ^ 2) :=
    ((measurable_snd.sub (hm.comp measurable_fst)).pow_const 2).stronglyMeasurable
  have hint_m : Measurable (fun y ↦ ∫ x, (x - ∫ z, z ∂(κ y)) ^ 2 ∂(κ y)) :=
    (hfn.integral_kernel_prod_right).measurable
  have heq : (fun y ↦ Var[id; κ y]) = fun y ↦ ∫ x, (x - ∫ z, z ∂(κ y)) ^ 2 ∂(κ y) := by
    ext y
    rw [variance_eq_integral measurable_id.aemeasurable]; rfl
  rwa [heq]

/-- The conditional tail second moment `y ↦ tailSecondMoment (κ y) R` is measurable for any
Markov kernel `κ : Kernel 𝓨 ℝ` and threshold `R : ℝ`. -/
theorem measurable_condTailSecondMoment {𝓨 : Type*} [MeasurableSpace 𝓨] (κ : Kernel 𝓨 ℝ)
    [IsMarkovKernel κ] (R : ℝ) :
    Measurable (fun y ↦ tailSecondMoment (κ y) R) := by
  have hm : Measurable (fun y ↦ ∫ x, x ∂(κ y)) := measurable_condMean κ
  have hset : MeasurableSet {p : 𝓨 × ℝ | R ≤ |p.2 - ∫ z, z ∂(κ p.1)|} :=
    measurableSet_le measurable_const
      (continuous_abs.measurable.comp (measurable_snd.sub (hm.comp measurable_fst)))
  have hfn : StronglyMeasurable (Function.uncurry fun (y : 𝓨) (x : ℝ) ↦
      if R ≤ |x - ∫ z, z ∂(κ y)| then (x - ∫ z, z ∂(κ y)) ^ 2 else 0) :=
    (Measurable.ite hset ((measurable_snd.sub (hm.comp measurable_fst)).pow_const 2)
      measurable_const).stronglyMeasurable
  have heq : (fun y ↦ tailSecondMoment (κ y) R) =
      fun y ↦ ∫ x, (if R ≤ |x - ∫ z, z ∂(κ y)| then (x - ∫ z, z ∂(κ y)) ^ 2 else 0) ∂(κ y) := by
    ext y
    have hm_y : MeasurableSet {x : ℝ | R ≤ |x - ∫ z, z ∂(κ y)|} :=
      measurableSet_le measurable_const (by fun_prop)
    rw [tailSecondMoment_def, ← integral_indicator hm_y]
    rfl
  rw [heq]
  exact (hfn.integral_kernel_prod_right).measurable

private lemma measurable_gaussianSmoothedPDF_uncurry {𝓨 : Type*} [MeasurableSpace 𝓨]
    (κ : Kernel 𝓨 ℝ) [IsMarkovKernel κ] (τ : ℝ) :
    Measurable (fun p : 𝓨 × ℝ ↦ gaussianSmoothedPDF (κ p.1) τ p.2) := by
  have hpdf : StronglyMeasurable (Function.uncurry fun (p : 𝓨 × ℝ) (x : ℝ) ↦
      gaussianPDFReal x τ.toNNReal p.2) := by
    have h1 : Measurable (fun q : (𝓨 × ℝ) × ℝ ↦ (q.2, q.1.2)) :=
      measurable_snd.prodMk (measurable_snd.comp measurable_fst)
    have h2 : Continuous (fun r : ℝ × ℝ ↦ gaussianPDFReal r.1 τ.toNNReal r.2) := by
      unfold gaussianPDFReal; fun_prop
    exact (h2.measurable.comp h1).stronglyMeasurable
  have heq : (fun p : 𝓨 × ℝ ↦ gaussianSmoothedPDF (κ p.1) τ p.2) =
      fun p : 𝓨 × ℝ ↦ ∫ x, gaussianPDFReal x τ.toNNReal p.2 ∂(κ p.1) :=
    funext fun p ↦ gaussianSmoothedPDF_def (κ p.1) τ p.2
  rw [heq]
  let κ' : Kernel (𝓨 × ℝ) ℝ := κ.comap Prod.fst measurable_fst
  have : IsMarkovKernel κ' := inferInstance
  exact (hpdf.integral_kernel_prod_right (κ := κ')).measurable

/-- Measurability of `y ↦ gaussianSmoothedNegentropy (κ y) τ` for `τ > 0`. -/
theorem measurable_gaussianSmoothedNegentropy {𝓨 : Type*} [MeasurableSpace 𝓨] (κ : Kernel 𝓨 ℝ)
    [IsMarkovKernel κ] {τ : ℝ} (hτ : 0 < τ) :
    Measurable (fun y ↦ gaussianSmoothedNegentropy (κ y) τ) := by
  have _ := hτ
  have hpdf := measurable_gaussianSmoothedPDF_uncurry κ τ
  have hfn : StronglyMeasurable (Function.uncurry fun (y : 𝓨) (z : ℝ) ↦
      gaussianSmoothedPDF (κ y) τ z * Real.log (gaussianSmoothedPDF (κ y) τ z)) :=
    (hpdf.mul (Real.measurable_log.comp hpdf)).stronglyMeasurable
  have heq : (fun y ↦ gaussianSmoothedNegentropy (κ y) τ) =
      fun y ↦ ∫ z, gaussianSmoothedPDF (κ y) τ z * Real.log (gaussianSmoothedPDF (κ y) τ z) :=
    funext fun y ↦ gaussianSmoothedNegentropy_def (κ y) τ
  rw [heq]
  let κ' : Kernel 𝓨 ℝ := Kernel.const 𝓨 volume
  exact (hfn.integral_kernel_prod_right (κ := κ')).measurable

/-- Measurability of `y ↦ gaussianSmoothedFisherInfo (κ y) τ` for `τ > 0`. -/
theorem measurable_gaussianSmoothedFisherInfo {𝓨 : Type*} [MeasurableSpace 𝓨] (κ : Kernel 𝓨 ℝ)
    [IsMarkovKernel κ] {τ : ℝ} (hτ : 0 < τ) :
    Measurable (fun y ↦ gaussianSmoothedFisherInfo (κ y) τ) := by
  have hpdf := measurable_gaussianSmoothedPDF_uncurry κ τ
  have hderiv_eq : ∀ y z, deriv (gaussianSmoothedPDF (κ y) τ) z =
      ∫ x, (x - z) / τ * gaussianPDFReal x τ.toNNReal z ∂(κ y) :=
    fun y z ↦ deriv_gaussianSmoothedPDF (κ y) hτ z
  have hscore : StronglyMeasurable (Function.uncurry fun (p : 𝓨 × ℝ) (x : ℝ) ↦
      (x - p.2) / τ * gaussianPDFReal x τ.toNNReal p.2) := by
    have hcont : Continuous (fun r : (ℝ × ℝ) ↦
        (r.1 - r.2) / τ * gaussianPDFReal r.1 τ.toNNReal r.2) := by
      unfold gaussianPDFReal; fun_prop
    exact (hcont.measurable.comp
      (measurable_snd.prodMk (measurable_snd.comp measurable_fst))).stronglyMeasurable
  let κ' : Kernel (𝓨 × ℝ) ℝ := κ.comap Prod.fst measurable_fst
  have hderiv_m : Measurable (fun p : 𝓨 × ℝ ↦ deriv (gaussianSmoothedPDF (κ p.1) τ) p.2) := by
    have heq' : (fun p : 𝓨 × ℝ ↦ deriv (gaussianSmoothedPDF (κ p.1) τ) p.2) =
        fun p : 𝓨 × ℝ ↦ ∫ x, (x - p.2) / τ * gaussianPDFReal x τ.toNNReal p.2 ∂(κ' p) :=
      funext fun p ↦ hderiv_eq p.1 p.2
    rw [heq']
    exact (hscore.integral_kernel_prod_right (κ := κ')).measurable
  have hfn : StronglyMeasurable (Function.uncurry fun (y : 𝓨) (z : ℝ) ↦
      (deriv (gaussianSmoothedPDF (κ y) τ) z) ^ 2 / gaussianSmoothedPDF (κ y) τ z) :=
    ((hderiv_m.pow_const 2).div hpdf).stronglyMeasurable
  have heq : (fun y ↦ gaussianSmoothedFisherInfo (κ y) τ) =
      fun y ↦ ∫ z, (deriv (gaussianSmoothedPDF (κ y) τ) z) ^ 2 / gaussianSmoothedPDF (κ y) τ z :=
    funext fun y ↦ gaussianSmoothedFisherInfo_def (κ y) τ
  rw [heq]
  exact (hfn.integral_kernel_prod_right (κ := Kernel.const 𝓨 volume)).measurable

/-- When `∀ᵐ y ∂ν, MemLp id 2 (κ y)`, `y ↦ diffEntropy (κ y)` is `ν`-a.e. measurable. -/
theorem aemeasurable_diffEntropy_kernel {𝓨 : Type*} [MeasurableSpace 𝓨] (κ : Kernel 𝓨 ℝ)
    [IsMarkovKernel κ] {ν : Measure 𝓨} (h2 : ∀ᵐ y ∂ν, MemLp id 2 (κ y)) :
    AEMeasurable (fun y ↦ diffEntropy (κ y)) ν := by
  let f : ℕ → 𝓨 → EReal := fun k y ↦
    ((-gaussianSmoothedNegentropy (κ y) (1 / ((k : ℝ) + 1)) : ℝ) : EReal)
  have hf_m (k : ℕ) : Measurable (f k) :=
    continuous_coe_real_ereal.measurable.comp
      (measurable_gaussianSmoothedNegentropy κ (by positivity)).neg
  have hlim : ∀ᵐ y ∂ν, Tendsto (fun k ↦ f k y) atTop (𝓝 (diffEntropy (κ y))) := by
    filter_upwards [h2] with y hy
    have hε : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Filter.Eventually.of_forall fun k : ℕ ↦ show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity)
      simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    have ht := (tendsto_diffEntropy_conv_gaussianReal_nhdsWithin_zero hy).comp hε
    refine ht.congr fun k ↦ ?_
    exact diffEntropy_conv_gaussianReal_eq_neg_smoothedNegentropy hy (by positivity)
  exact aemeasurable_of_tendsto_metrizable_ae atTop (fun k ↦ (hf_m k).aemeasurable) hlim

/-! ### Conditional Gaussian max-entropy, KL identity, and Pinsker bound -/

/-- Upper bound `condDiffEntropy κ ν ≤ 2⁻¹ * Real.log (2 * π * e * condVariance κ ν)` when
`condVariance κ ν > 0` and `∀ᵐ y ∂ν, MemLp id 2 (κ y)` with integrable conditional variance. -/
theorem condDiffEntropy_le_log_condVariance {𝓨 : Type*} [MeasurableSpace 𝓨] (κ : Kernel 𝓨 ℝ)
    [IsMarkovKernel κ] {ν : Measure 𝓨} [IsProbabilityMeasure ν]
    (h2 : ∀ᵐ y ∂ν, MemLp id 2 (κ y)) (hvar_int : Integrable (fun y ↦ Var[id; κ y]) ν)
    (hσ : 0 < condVariance κ ν) :
    condDiffEntropy κ ν ≤
      ((2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * condVariance κ ν) : ℝ) : EReal) := by
  have hae_le : (fun y ↦ diffEntropy (κ y)) ≤ᵐ[ν]
      fun y ↦ ((2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (Var[id; κ y] + 1)) : ℝ) : EReal) := by
    filter_upwards [h2] with y hy
    have hv_pos : 0 < Var[id; κ y] + 1 := by linarith [variance_nonneg id (κ y)]
    exact diffEntropy_le_of_variance_le hy hv_pos (by linarith)
  have hint_ub : Integrable (fun y ↦ 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 *
      (Var[id; κ y] + 1))) ν := by
    refine ((hvar_int.add (integrable_const (1 : ℝ))).add
      (integrable_const |Real.log (2 * Real.pi * Real.exp 1)|)).const_mul 2⁻¹ |>.mono'
      ((Real.measurable_log.comp (measurable_const.mul
        ((measurable_condVariance κ).add measurable_const))).const_mul 2⁻¹).aestronglyMeasurable
      (ae_of_all _ fun y ↦ ?_)
    have hv_nn : 0 ≤ Var[id; κ y] := variance_nonneg id (κ y)
    have hlog_nn : 0 ≤ Real.log (Var[id; κ y] + 1) := Real.log_nonneg (by linarith)
    have hlog_le : Real.log (Var[id; κ y] + 1) ≤ Var[id; κ y] := by
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < Var[id; κ y] + 1)]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2⁻¹),
      Real.log_mul (by positivity) (by positivity)]
    have habs_add := abs_add_le (Real.log (2 * Real.pi * Real.exp 1)) (Real.log (Var[id; κ y] + 1))
    rw [abs_of_nonneg hlog_nn] at habs_add
    dsimp only [Pi.add_apply]
    nlinarith
  have hpos_lt : ∫⁻ y, (diffEntropy (κ y)).toENNReal ∂ν < ∞ := by
    have hle_enn : (fun y ↦ (diffEntropy (κ y)).toENNReal) ≤ᵐ[ν]
        fun y ↦ ENNReal.ofReal |2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 *
          (Var[id; κ y] + 1))| := by
      filter_upwards [hae_le] with y hy
      induction h : diffEntropy (κ y) using EReal.rec with
      | bot => simp
      | top => rw [h] at hy; exact absurd hy (EReal.coe_lt_top _).not_ge
      | coe r =>
        rw [h] at hy
        have hr : r ≤ 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (Var[id; κ y] + 1)) :=
          EReal.coe_le_coe_iff.mp hy
        rcases le_total 0 r with hr0 | hr0
        · rw [← EReal.coe_ennreal_le_coe_ennreal_iff,
            EReal.coe_toENNReal (EReal.coe_nonneg.mpr hr0),
            EReal.coe_ennreal_ofReal, max_eq_left (abs_nonneg _), EReal.coe_le_coe_iff]
          exact hr.trans (le_abs_self _)
        · rw [EReal.toENNReal_eq_zero_iff.mpr (EReal.coe_nonpos.mpr hr0)]
          exact zero_le
    exact (lintegral_mono_ae hle_enn).trans_lt hint_ub.norm.lintegral_lt_top
  by_cases hbot : condDiffEntropy κ ν = ⊥
  · rw [hbot]; exact bot_le
  have hgt : ⊥ < condDiffEntropy κ ν := bot_lt_iff_ne_bot.mpr hbot
  obtain ⟨hae_fin, hint_h, heq_h⟩ := integrable_toReal_and_erealExpect_eq_of_bot_lt
    (aemeasurable_diffEntropy_kernel κ h2) hpos_lt hgt
  rw [condDiffEntropy_def, heq_h, EReal.coe_le_coe_iff]
  have hae_var_pos : ∀ᵐ y ∂ν, 0 < Var[id; κ y] := by
    filter_upwards [h2, hae_fin] with y hy ⟨hb, _⟩
    rcases (variance_nonneg id (κ y)).eq_or_lt with hv0 | hv_pos
    · exfalso
      rw [diffEntropy_of_variance_id_eq_zero hy hv0.symm] at hb
      exact lt_irrefl (⊥ : EReal) hb
    · exact hv_pos
  have hae_h_le_log : ∀ᵐ y ∂ν, (diffEntropy (κ y)).toReal ≤
      2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * Var[id; κ y]) := by
    filter_upwards [h2, hae_fin, hae_var_pos] with y hy ⟨hb, ht⟩ hv_pos
    have hle := diffEntropy_le_of_variance_le hy hv_pos le_rfl
    rw [← EReal.coe_toReal ht.ne hb.ne', EReal.coe_le_coe_iff] at hle
    exact hle
  have hae_log_le_jensen : ∀ᵐ y ∂ν,
      2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * Var[id; κ y]) ≤
        2⁻¹ * (Real.log (2 * Real.pi * Real.exp 1 * condVariance κ ν) +
          Var[id; κ y] / condVariance κ ν - 1) := by
    filter_upwards [hae_var_pos] with y hv_pos
    have hlog1 := Real.log_le_sub_one_of_pos (div_pos hv_pos hσ)
    rw [Real.log_div hv_pos.ne' hσ.ne'] at hlog1
    have hlog2 : Real.log (2 * Real.pi * Real.exp 1 * Var[id; κ y]) =
        Real.log (2 * Real.pi * Real.exp 1 * condVariance κ ν) +
          (Real.log (Var[id; κ y]) - Real.log (condVariance κ ν)) := by
      rw [Real.log_mul (by positivity) hv_pos.ne', Real.log_mul (by positivity) hσ.ne']
      ring
    rw [hlog2]; linarith
  have h1_int : Integrable (fun y ↦ Real.log (2 * Real.pi * Real.exp 1 * condVariance κ ν) +
      Var[id; κ y] / condVariance κ ν) ν :=
    (integrable_const _).add (hvar_int.div_const (condVariance κ ν))
  have hint_rhs : Integrable (fun y ↦
      2⁻¹ * (Real.log (2 * Real.pi * Real.exp 1 * condVariance κ ν) +
        Var[id; κ y] / condVariance κ ν - 1)) ν :=
    (h1_int.sub (integrable_const 1)).const_mul 2⁻¹
  have hle_rhs := integral_mono_ae hint_h hint_rhs (hae_h_le_log.and hae_log_le_jensen |>.mono
    fun y ⟨h1, h2'⟩ ↦ h1.trans h2')
  have hrhs_eq : ∫ y, 2⁻¹ * (Real.log (2 * Real.pi * Real.exp 1 * condVariance κ ν) +
      Var[id; κ y] / condVariance κ ν - 1) ∂ν =
      2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * condVariance κ ν) := by
    rw [integral_const_mul, integral_sub h1_int (integrable_const 1),
      integral_add (integrable_const _) (hvar_int.div_const (condVariance κ ν)),
      integral_div, integral_const, integral_const, probReal_univ, one_smul, one_smul,
      ← condVariance_def, div_self hσ.ne']
    ring
  exact hle_rhs.trans_eq hrhs_eq

/-- Conditional relative entropy bound (Remark 2.2, Eq. (2.5)): when `condVariance κ ν > 0`
and `⊥ < condDiffEntropy κ ν`,
`condGaussianKLDiv κ ν ≤ 2⁻¹ * log(2πe σ²) - (condDiffEntropy κ ν).toReal`. -/
theorem condGaussianKLDiv_le_sub_toReal_condDiffEntropy {𝓨 : Type*} [MeasurableSpace 𝓨]
    (κ : Kernel 𝓨 ℝ) [IsMarkovKernel κ] {ν : Measure 𝓨} [IsProbabilityMeasure ν]
    (h2 : ∀ᵐ y ∂ν, MemLp id 2 (κ y)) (hvar_int : Integrable (fun y ↦ Var[id; κ y]) ν)
    (hσ : 0 < condVariance κ ν) (hbot : ⊥ < condDiffEntropy κ ν) :
    condGaussianKLDiv κ ν ≤
      2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * condVariance κ ν) -
        (condDiffEntropy κ ν).toReal := by
  have hpos_lt : ∫⁻ y, (diffEntropy (κ y)).toENNReal ∂ν < ∞ := by
    have hae_le : (fun y ↦ diffEntropy (κ y)) ≤ᵐ[ν]
        fun y ↦ ((2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (Var[id; κ y] + 1)) : ℝ) : EReal) := by
      filter_upwards [h2] with y hy
      exact diffEntropy_le_of_variance_le hy (by linarith [variance_nonneg id (κ y)]) (by linarith)
    have hint_ub : Integrable (fun y ↦ 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 *
        (Var[id; κ y] + 1))) ν := by
      refine ((hvar_int.add (integrable_const (1 : ℝ))).add
        (integrable_const |Real.log (2 * Real.pi * Real.exp 1)|)).const_mul 2⁻¹ |>.mono'
        ((Real.measurable_log.comp (measurable_const.mul
          ((measurable_condVariance κ).add measurable_const))).const_mul 2⁻¹).aestronglyMeasurable
        (ae_of_all _ fun y ↦ ?_)
      have hv_nn : 0 ≤ Var[id; κ y] := variance_nonneg id (κ y)
      have hlog_nn : 0 ≤ Real.log (Var[id; κ y] + 1) := Real.log_nonneg (by linarith)
      have hlog_le : Real.log (Var[id; κ y] + 1) ≤ Var[id; κ y] := by
        linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < Var[id; κ y] + 1)]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2⁻¹),
        Real.log_mul (by positivity) (by positivity)]
      have habs_add :=
        abs_add_le (Real.log (2 * Real.pi * Real.exp 1)) (Real.log (Var[id; κ y] + 1))
      rw [abs_of_nonneg hlog_nn] at habs_add
      dsimp only [Pi.add_apply]; nlinarith
    have hle_enn : (fun y ↦ (diffEntropy (κ y)).toENNReal) ≤ᵐ[ν]
        fun y ↦ ENNReal.ofReal |2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 *
          (Var[id; κ y] + 1))| := by
      filter_upwards [hae_le] with y hy
      induction h : diffEntropy (κ y) using EReal.rec with
      | bot => simp
      | top => rw [h] at hy; exact absurd hy (EReal.coe_lt_top _).not_ge
      | coe r =>
        rw [h] at hy
        have hr : r ≤ 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (Var[id; κ y] + 1)) :=
          EReal.coe_le_coe_iff.mp hy
        rcases le_total 0 r with hr0 | hr0
        · rw [← EReal.coe_ennreal_le_coe_ennreal_iff,
            EReal.coe_toENNReal (EReal.coe_nonneg.mpr hr0),
            EReal.coe_ennreal_ofReal, max_eq_left (abs_nonneg _), EReal.coe_le_coe_iff]
          exact hr.trans (le_abs_self _)
        · rw [EReal.toENNReal_eq_zero_iff.mpr (EReal.coe_nonpos.mpr hr0)]
          exact zero_le
    exact (lintegral_mono_ae hle_enn).trans_lt hint_ub.norm.lintegral_lt_top
  obtain ⟨hae_fin, hint_h, heq_h⟩ := integrable_toReal_and_erealExpect_eq_of_bot_lt
    (aemeasurable_diffEntropy_kernel κ h2) hpos_lt hbot
  have hae_var_pos : ∀ᵐ y ∂ν, 0 < Var[id; κ y] := by
    filter_upwards [h2, hae_fin] with y hy ⟨hb, _⟩
    rcases (variance_nonneg id (κ y)).eq_or_lt with hv0 | hv_pos
    · exfalso; rw [diffEntropy_of_variance_id_eq_zero hy hv0.symm] at hb; exact lt_irrefl _ hb
    · exact hv_pos
  have hae_kl_eq : ∀ᵐ y ∂ν,
      (klDiv (κ y) (gaussianReal (∫ x, x ∂(κ y)) (Var[id; κ y]).toNNReal)).toReal =
        2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * Var[id; κ y]) - (diffEntropy (κ y)).toReal := by
    filter_upwards [h2, hae_fin, hae_var_pos] with y hy ⟨hb, ht⟩ hv_pos
    have hpyth := diffEntropy_eq_gaussian_sub_klDiv hy hv_pos
    have hD_ne : klDiv (κ y) (gaussianReal (∫ x, x ∂(κ y)) (Var[id; κ y]).toNNReal) ≠ ∞ := by
      intro hinf; rw [hinf, EReal.coe_ennreal_top, EReal.sub_top] at hpyth; exact hb.ne hpyth.symm
    rw [← EReal.coe_toReal ht.ne hb.ne', ← EReal.coe_ennreal_toReal hD_ne, ← EReal.coe_sub,
      EReal.coe_eq_coe_iff] at hpyth
    linarith
  have hae_kl_ub : ∀ᵐ y ∂ν,
      (klDiv (κ y) (gaussianReal (∫ x, x ∂(κ y)) (Var[id; κ y]).toNNReal)).toReal ≤
        2⁻¹ * (Real.log (2 * Real.pi * Real.exp 1 * condVariance κ ν) +
          Var[id; κ y] / condVariance κ ν - 1) - (diffEntropy (κ y)).toReal := by
    filter_upwards [hae_kl_eq, hae_var_pos] with y hkl hv_pos
    have hlog1 := Real.log_le_sub_one_of_pos (div_pos hv_pos hσ)
    rw [Real.log_div hv_pos.ne' hσ.ne'] at hlog1
    have hlog2 : Real.log (2 * Real.pi * Real.exp 1 * Var[id; κ y]) =
        Real.log (2 * Real.pi * Real.exp 1 * condVariance κ ν) +
          (Real.log (Var[id; κ y]) - Real.log (condVariance κ ν)) := by
      rw [Real.log_mul (by positivity) hv_pos.ne', Real.log_mul (by positivity) hσ.ne']; ring
    linarith
  have h1_int : Integrable (fun y ↦ Real.log (2 * Real.pi * Real.exp 1 * condVariance κ ν) +
      Var[id; κ y] / condVariance κ ν) ν :=
    (integrable_const _).add (hvar_int.div_const (condVariance κ ν))
  have hint_ub1 : Integrable (fun y ↦
      2⁻¹ * (Real.log (2 * Real.pi * Real.exp 1 * condVariance κ ν) +
        Var[id; κ y] / condVariance κ ν - 1)) ν :=
    (h1_int.sub (integrable_const 1)).const_mul 2⁻¹
  have hint_ub2 : Integrable (fun y ↦
      2⁻¹ * (Real.log (2 * Real.pi * Real.exp 1 * condVariance κ ν) +
        Var[id; κ y] / condVariance κ ν - 1) - (diffEntropy (κ y)).toReal) ν :=
    hint_ub1.sub hint_h
  have hint_kl : Integrable (fun y ↦
      (klDiv (κ y) (gaussianReal (∫ x, x ∂(κ y)) (Var[id; κ y]).toNNReal)).toReal) ν := by
    refine hint_ub2.mono' ?_ (hae_kl_ub.mono fun y hy ↦ by
      rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]; exact hy)
    have hsub_ae : AEStronglyMeasurable (fun y ↦
        2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * Var[id; κ y]) -
          (diffEntropy (κ y)).toReal) ν :=
      ((Real.measurable_log.comp
        (measurable_const.mul (measurable_condVariance κ))).const_mul
        2⁻¹).aestronglyMeasurable.sub
        (aemeasurable_diffEntropy_kernel κ h2).ereal_toReal.aestronglyMeasurable
    exact hsub_ae.congr (EventuallyEq.symm hae_kl_eq)
  rw [condGaussianKLDiv_def, condDiffEntropy_def, heq_h, EReal.toReal_coe]
  refine (integral_mono_ae hint_kl hint_ub2 hae_kl_ub).trans_eq ?_
  rw [integral_sub hint_ub1 hint_h, integral_const_mul, integral_sub h1_int (integrable_const 1),
    integral_add (integrable_const _) (hvar_int.div_const (condVariance κ ν)),
    integral_div, integral_const, integral_const, probReal_univ, one_smul, one_smul,
    ← condVariance_def, div_self hσ.ne']
  ring

/-! ### Uniform tail-envelope extraction via Markov's inequality -/

private lemma tailSecondMoment_eq_zero_of_not_memLp {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h2 : ¬MemLp id 2 μ) (R : ℝ) : tailSecondMoment μ R = 0 := by
  rw [tailSecondMoment_def]
  refine integral_undef fun hint ↦ h2 ?_
  let S : Set ℝ := {x : ℝ | R ≤ |x - ∫ z, z ∂μ|}
  have hS_m : MeasurableSet S := measurableSet_le measurable_const (by fun_prop)
  have hint_compl : IntegrableOn (fun x : ℝ ↦ (x - ∫ z, z ∂μ) ^ 2) Sᶜ μ := by
    refine (integrable_const (R ^ 2)).integrableOn.mono'
      ((measurable_id.sub measurable_const).pow_const 2).aestronglyMeasurable
      ((ae_restrict_iff' hS_m.compl).mpr (ae_of_all _ fun x hx ↦ ?_))
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (not_le.mp hx).le 2
  have hvar_int : Integrable (fun x : ℝ ↦ (x - ∫ z, z ∂μ) ^ 2) μ := by
    rw [← integrableOn_univ, ← union_compl_self S]
    exact integrableOn_union.mpr ⟨hint, hint_compl⟩
  have hid : MemLp (fun x : ℝ ↦ (x - ∫ z, z ∂μ) + ∫ z, z ∂μ) 2 μ :=
    ((memLp_two_iff_integrable_sq
      (measurable_id.sub measurable_const).aestronglyMeasurable).mpr
      hvar_int).add (memLp_const _)
  have hid_eq : (fun x : ℝ ↦ (x - ∫ z, z ∂μ) + ∫ z, z ∂μ) = id :=
    funext fun x ↦ sub_add_cancel x _
  rwa [hid_eq] at hid

/-- Uniform Markov tail extraction: if `condTailSecondMoment (κ n) (ν n) R ≤ l R` for all `n` and
`R ≥ 0` where `l R → 0` as `R → ∞`, then for every `α ∈ (0, 1)` there exists an antitone envelope
`ltilde : ℝ → ℝ` with `ltilde R → 0` as `R → ∞` such that for every `n`, the measurable set
`U n = {y | ∀ R > 0, tailSecondMoment (κ n y) R ≤ ltilde R}` satisfies `(ν n).real (U n)ᶜ ≤ α`. -/
theorem exists_antitone_tail_envelope_and_prob_compl_le
    {𝓨 : ℕ → Type*} [∀ n, MeasurableSpace (𝓨 n)]
    (κ : ∀ n, Kernel (𝓨 n) ℝ) [∀ n, IsMarkovKernel (κ n)]
    (ν : ∀ n, Measure (𝓨 n)) [∀ n, IsProbabilityMeasure (ν n)]
    {l : ℝ → ℝ} (hl_lim : Tendsto l atTop (𝓝 0))
    (htail_int : ∀ n R, 0 ≤ R → Integrable (fun y ↦ tailSecondMoment (κ n y) R) (ν n))
    (htail : ∀ n R, 0 ≤ R → condTailSecondMoment (κ n) (ν n) R ≤ l R)
    {α : ℝ} (hα : 0 < α) :
    ∃ (ltilde : ℝ → ℝ), Antitone ltilde ∧ Tendsto ltilde atTop (𝓝 0) ∧
      ∀ n, ∃ U : Set (𝓨 n), MeasurableSet U ∧
        (U ⊆ {y : 𝓨 n | ∀ R > 0, tailSecondMoment (κ n y) R ≤ ltilde R}) ∧
        (ν n).real Uᶜ ≤ α := by
  classical
  have hR_ex : ∀ (k : ℕ) (lb : ℝ), ∃ R : ℝ, lb ≤ R ∧ l R ≤ α * (1 / 2) ^ (2 * k + 3) := by
    intro k lb
    obtain ⟨R₀, hR₀⟩ := Metric.tendsto_atTop.mp hl_lim (α * (1 / 2) ^ (2 * k + 3)) (by positivity)
    refine ⟨max R₀ lb, le_max_right _ _, ?_⟩
    have hd := hR₀ (max R₀ lb) (le_max_left _ _)
    rw [Real.dist_eq, sub_zero] at hd
    exact (le_abs_self _).trans hd.le
  let Rseq : ℕ → ℝ := Nat.rec
    (Classical.choose (hR_ex 0 1))
    (fun k prev ↦ Classical.choose (hR_ex (k + 1) (prev + 1)))
  have hR_zero : 1 ≤ Rseq 0 := (Classical.choose_spec (hR_ex 0 1)).1
  have hR_succ (k : ℕ) : Rseq k + 1 ≤ Rseq (k + 1) :=
    (Classical.choose_spec (hR_ex (k + 1) (Rseq k + 1))).1
  have hR_bound (k : ℕ) : l (Rseq k) ≤ α * (1 / 2) ^ (2 * k + 3) := by
    cases k with
    | zero => exact (Classical.choose_spec (hR_ex 0 1)).2
    | succ k => exact (Classical.choose_spec (hR_ex (k + 1) (Rseq k + 1))).2
  have hR_ge (k : ℕ) : (k : ℝ) + 1 ≤ Rseq k := by
    induction k with
    | zero => simpa using hR_zero
    | succ k ih =>
      have hs := hR_succ k
      push_cast
      linarith
  have hR_mono : Monotone Rseq := monotone_nat_of_le_succ fun k ↦ by linarith [hR_succ k]
  have hex (R : ℝ) : ∃ k : ℕ, R < Rseq k := by
    refine ⟨⌈max R 0⌉₊, ?_⟩
    have h1 : R ≤ max R 0 := le_max_left R 0
    have h2 : max R 0 ≤ (⌈max R 0⌉₊ : ℝ) := Nat.le_ceil _
    have h3 : (⌈max R 0⌉₊ : ℝ) + 1 ≤ Rseq ⌈max R 0⌉₊ := hR_ge _
    linarith
  let M₀ : ℝ := max (2 * max (l 0) 0 / α) 1
  have hM₀_ge_one : 1 ≤ M₀ := le_max_right _ _
  have hM₀_pos : 0 < M₀ := zero_lt_one.trans_le hM₀_ge_one
  let idx : ℝ → ℕ := fun R ↦ sInf {k : ℕ | R < Rseq k}
  have hidx_spec (R : ℝ) : R < Rseq (idx R) := Nat.sInf_mem (s := {k : ℕ | R < Rseq k}) (hex R)
  have hidx_min (R : ℝ) {k : ℕ} (hk : R < Rseq k) : idx R ≤ k := Nat.sInf_le hk
  let ltilde : ℝ → ℝ := fun R ↦ M₀ * (1 / 2 : ℝ) ^ (idx R)
  have hltilde_anti : Antitone ltilde := by
    intro R₁ R₂ h12
    have hfind : idx R₁ ≤ idx R₂ := hidx_min R₁ (h12.trans_lt (hidx_spec R₂))
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (a := (1 / 2 : ℝ)) (by positivity) (by norm_num) hfind)
      hM₀_pos.le
  have hltilde_lim : Tendsto ltilde atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hε hM₀_pos) (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨Rseq k, fun R hR ↦ ?_⟩
    have hnn : 0 ≤ ltilde R := by dsimp only [ltilde]; positivity
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    have hspec : R < Rseq (idx R) := hidx_spec R
    have hk_le : k ≤ idx R := by
      by_contra hlt
      push Not at hlt
      have hle : Rseq (idx R) ≤ Rseq k := hR_mono hlt.le
      linarith
    calc M₀ * (1 / 2 : ℝ) ^ (idx R)
        ≤ M₀ * (1 / 2 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one (a := (1 / 2 : ℝ)) (by positivity) (by norm_num) hk_le)
            hM₀_pos.le
      _ < M₀ * (ε / M₀) := mul_lt_mul_of_pos_left hk hM₀_pos
      _ = ε := mul_div_cancel₀ ε hM₀_pos.ne'
  refine ⟨ltilde, hltilde_anti, hltilde_lim, fun n ↦ ?_⟩
  let E₀ : Set (𝓨 n) := {y | M₀ < tailSecondMoment (κ n y) 0}
  let Ek : ℕ → Set (𝓨 n) := fun k ↦
    {y | M₀ * (1 / 2 : ℝ) ^ (k + 1) < tailSecondMoment (κ n y) (Rseq k)}
  have hE₀_m : MeasurableSet E₀ :=
    measurableSet_lt measurable_const (measurable_condTailSecondMoment (κ n) 0)
  have hEk_m (k : ℕ) : MeasurableSet (Ek k) :=
    measurableSet_lt measurable_const (measurable_condTailSecondMoment (κ n) (Rseq k))
  let U : Set (𝓨 n) := (E₀ ∪ ⋃ k : ℕ, Ek k)ᶜ
  have hU_m : MeasurableSet U := (hE₀_m.union (MeasurableSet.iUnion hEk_m)).compl
  have hU_sub : U ⊆ {y : 𝓨 n | ∀ R > 0, tailSecondMoment (κ n y) R ≤ ltilde R} := by
    intro y hy
    rw [mem_compl_iff, mem_union, mem_iUnion, not_or, not_exists] at hy
    obtain ⟨hy0, hyk⟩ := hy
    simp only [E₀, Ek, mem_ofPred_eq, not_lt] at hy0 hyk
    have htail_mono : ∀ {R₁ R₂ : ℝ}, R₁ ≤ R₂ →
        tailSecondMoment (κ n y) R₂ ≤ tailSecondMoment (κ n y) R₁ := by
      intro R₁ R₂ h12
      by_cases h2 : MemLp id 2 (κ n y)
      · exact antitone_tailSecondMoment h2 h12
      · rw [tailSecondMoment_eq_zero_of_not_memLp h2 R₂]
        exact tailSecondMoment_nonneg _ _
    intro R hR_pos
    generalize hm : idx R = m
    cases m with
    | zero =>
      have hlt_eq : ltilde R = M₀ := by simp only [ltilde, hm, pow_zero, mul_one]
      rw [hlt_eq]
      exact (htail_mono hR_pos.le).trans hy0
    | succ k =>
      have hk : Rseq k ≤ R :=
        le_of_not_gt fun hlt ↦ by have hle := hidx_min R hlt; omega
      have hlt_eq : ltilde R = M₀ * (1 / 2 : ℝ) ^ (k + 1) := by simp only [ltilde, hm]
      rw [hlt_eq]
      exact (htail_mono hk).trans (hyk k)
  refine ⟨U, hU_m, hU_sub, ?_⟩
  rw [show Uᶜ = E₀ ∪ ⋃ k : ℕ, Ek k from compl_compl _]
  have hE₀_prob : (ν n).real E₀ ≤ α / 2 := by
    have hsub₀ : E₀ ⊆ {y : 𝓨 n | M₀ ≤ tailSecondMoment (κ n y) 0} :=
      fun _ hy ↦ mem_ofPred_eq.mpr (le_of_lt (mem_ofPred_eq.mp hy))
    have hmarkov : M₀ * (ν n).real E₀ ≤ ∫ y, tailSecondMoment (κ n y) 0 ∂(ν n) :=
      (mul_le_mul_of_nonneg_left (measureReal_mono hsub₀) hM₀_pos.le).trans
        (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun y ↦ tailSecondMoment_nonneg _ _)
          (htail_int n 0 le_rfl) M₀)
    have hle_l0 : ∫ y, tailSecondMoment (κ n y) 0 ∂(ν n) ≤ max (l 0) 0 :=
      (htail n 0 le_rfl).trans (le_max_left _ _)
    have hdiv : (ν n).real E₀ ≤ max (l 0) 0 / M₀ := by
      rw [le_div_iff₀ hM₀_pos]; linarith
    rcases (le_max_right (l 0) 0).eq_or_lt with h0 | hpos
    · rw [← h0, zero_div] at hdiv; linarith
    · have hM₀_ge : 2 * max (l 0) 0 / α ≤ M₀ := le_max_left _ _
      have h1 : max (l 0) 0 / M₀ ≤ α / 2 := by
        rw [div_le_div_iff₀ hM₀_pos two_pos]
        rw [div_le_iff₀ hα] at hM₀_ge
        linarith
      exact hdiv.trans h1
  have hEk_prob : ∀ k : ℕ, (ν n).real (Ek k) ≤ α * (1 / 2) ^ (k + 2) := by
    intro k
    have hRk_nn : 0 ≤ Rseq k := by linarith [hR_ge k]
    have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1) := by positivity
    have hsubk : Ek k ⊆ {y : 𝓨 n | (1 / 2 : ℝ) ^ (k + 1) ≤ tailSecondMoment (κ n y) (Rseq k)} :=
      fun _ hy ↦ mem_ofPred_eq.mpr
        ((le_mul_of_one_le_left (by positivity) hM₀_ge_one).trans (le_of_lt (mem_ofPred_eq.mp hy)))
    have hmarkov : (1 / 2 : ℝ) ^ (k + 1) * (ν n).real (Ek k) ≤
        ∫ y, tailSecondMoment (κ n y) (Rseq k) ∂(ν n) :=
      (mul_le_mul_of_nonneg_left (measureReal_mono hsubk) hpow_pos.le).trans
        (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun y ↦ tailSecondMoment_nonneg _ _)
          (htail_int n (Rseq k) hRk_nn) ((1 / 2 : ℝ) ^ (k + 1)))
    have hle_rk : ∫ y, tailSecondMoment (κ n y) (Rseq k) ∂(ν n) ≤ α * (1 / 2) ^ (2 * k + 3) :=
      (htail n (Rseq k) hRk_nn).trans (hR_bound k)
    rw [← le_div_iff₀' hpow_pos] at hmarkov
    refine hmarkov.trans ?_
    rw [div_le_iff₀' hpow_pos]
    rw [← mul_left_comm, ← pow_add, show k + 1 + (k + 2) = 2 * k + 3 by omega]
    exact hle_rk
  have hunion_prob : (ν n).real (⋃ k : ℕ, Ek k) ≤ α / 2 := by
    have hpow : (fun k : ℕ ↦ α * (1 / 2 : ℝ) ^ (k + 2)) =
        fun k ↦ (α / 4) * (1 / 2 : ℝ) ^ k := by
      ext k; rw [pow_add]; norm_num; ring
    have hsumm_base : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) := by
      exact summable_geometric_of_lt_one (by positivity) (by norm_num)
    have hsumm : Summable (fun k : ℕ ↦ α * (1 / 2 : ℝ) ^ (k + 2)) := by
      rw [hpow]
      exact hsumm_base.mul_left (α / 4)
    have hsum_val : ∑' k : ℕ, α * (1 / 2 : ℝ) ^ (k + 2) = α / 2 := by
      rw [hpow, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num)]
      ring
    have hterm : ∀ k : ℕ, (ν n) (Ek k) ≤ ENNReal.ofReal (α * (1 / 2) ^ (k + 2)) := by
      intro k
      rw [← ENNReal.ofReal_toReal (measure_ne_top (ν n) (Ek k))]
      exact ENNReal.ofReal_le_ofReal (hEk_prob k)
    have htsum_enn : ∑' k : ℕ, ENNReal.ofReal (α * (1 / 2) ^ (k + 2)) = ENNReal.ofReal (α / 2) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsumm, hsum_val]
    have henn : (ν n) (⋃ k : ℕ, Ek k) ≤ ENNReal.ofReal (α / 2) := by
      exact (measure_iUnion_le Ek).trans ((tsum_le_tsum hterm).trans_eq htsum_enn)
    have hreal : (ν n).real (⋃ k : ℕ, Ek k) ≤ (ENNReal.ofReal (α / 2)).toReal := by
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top henn
    rwa [ENNReal.toReal_ofReal (by positivity)] at hreal
  have hunion_bound : (ν n).real (E₀ ∪ ⋃ k : ℕ, Ek k) ≤
      (ν n).real E₀ + (ν n).real (⋃ k : ℕ, Ek k) := by
    exact measureReal_union_le E₀ (⋃ k : ℕ, Ek k)
  exact hunion_bound.trans ((add_le_add hE₀_prob hunion_prob).trans_eq (add_halves α))

/-- Conditional Pinsker bound (Remark 2.2):
`𝔼[‖κ(Y) - 𝒩(𝔼[κ(Y)], Var(κ(Y)))‖_TV^2] ≤ 2 * condGaussianKLDiv κ ν`. -/
theorem condSetDiff_sq_le_half_condGaussianKLDiv {𝓨 : Type*} [MeasurableSpace 𝓨]
    (κ : Kernel 𝓨 ℝ) [IsMarkovKernel κ] {ν : Measure 𝓨}
    (hkl_int : Integrable (fun y ↦
      (klDiv (κ y) (gaussianReal (∫ x, x ∂(κ y)) (Var[id; κ y]).toNNReal)).toReal) ν)
    (hkl_ne_top : ∀ᵐ y ∂ν,
      klDiv (κ y) (gaussianReal (∫ x, x ∂(κ y)) (Var[id; κ y]).toNNReal) ≠ ∞)
    (s : 𝓨 → Set ℝ) (hs : ∀ y, MeasurableSet (s y))
    (hdiff_int : Integrable (fun y ↦
      ((κ y).real (s y) -
        (gaussianReal (∫ x, x ∂(κ y)) (Var[id; κ y]).toNNReal).real (s y)) ^ 2) ν) :
    ∫ y, ((κ y).real (s y) -
        (gaussianReal (∫ x, x ∂(κ y)) (Var[id; κ y]).toNNReal).real (s y)) ^ 2 ∂ν ≤
      2⁻¹ * condGaussianKLDiv κ ν := by
  have hae : ∀ᵐ y ∂ν,
      ((κ y).real (s y) -
        (gaussianReal (∫ x, x ∂(κ y)) (Var[id; κ y]).toNNReal).real (s y)) ^ 2 ≤
      2⁻¹ * (klDiv (κ y) (gaussianReal (∫ x, x ∂(κ y)) (Var[id; κ y]).toNNReal)).toReal := by
    filter_upwards [hkl_ne_top] with y hy
    have hpinsker := TauCeti.two_mul_sq_measureReal_sub_le_klDiv (μ := κ y)
      (ν := gaussianReal (∫ x, x ∂(κ y)) (Var[id; κ y]).toNNReal) (hs y)
    have hle := ENNReal.toReal_mono hy hpinsker
    rw [ENNReal.toReal_ofReal (by positivity)] at hle
    linarith
  rw [condGaussianKLDiv_def, ← integral_const_mul]
  exact integral_mono_ae hdiff_int (hkl_int.const_mul 2⁻¹) hae

end ConditionalFunctionals

end Papers.arxiv_2608_30579
