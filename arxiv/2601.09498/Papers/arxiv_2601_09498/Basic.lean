module

/-
Source paper attribution (adapted work):
- Authors: Leonhard Grosse, Sara Saeidian, Tobias J. Oechtering, Mikael Skoglund
- Title: "Dobrushin Coefficients of Private Mechanisms Beyond Local Differential Privacy"
- Source: arXiv:2601.09498 (v2), https://arxiv.org/abs/2601.09498
  DOI: 10.1109/ISIT62367.2026.11653807
- Copyright © 2026 Leonhard Grosse, Sara Saeidian, Tobias J. Oechtering, Mikael Skoglund.
- License: Creative Commons Attribution 4.0 International (CC BY 4.0)
  https://creativecommons.org/licenses/by/4.0/
  Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
- Disclaimer of warranties: Provided "as-is" without representations or warranties of any kind
  (see Section 5 of the CC BY 4.0 license).
- Adaptation notice: This Lean 4 formalization module is an AI-generated mathematical adaptation
  of definitions and results from the source paper above.
- Non-endorsement notice: Neither the original authors nor any attribution parties endorse this
  adaptation or its use.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import PaperLib.Probability.ProbabilityMassFunction.SimplexRounding
public import PaperLib.InformationTheory.DifferentialPrivacy.Defs
public import PaperLib.InformationTheory.DifferentialPrivacy.PointwiseMaximalLeakage
public import PaperLib.InformationTheory.DifferentialPrivacy.Replicability
public import PaperLib.InformationTheory.ChannelCoding.Basic
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.Probability.Coupling.DoeblinMinorization
public import PaperLib.InformationTheory.Divergence.Contraction.ChannelContraction
public import PaperLib.InformationTheory.FDivergence.Basic
public import PaperLib.Statistics.HighDimensional.MinimaxRisk

import PaperLib.Probability.Coupling.MaximalCoupling

/-!
# Basic Distributions, Discrete $f$-Divergences, Contraction, and Le Cam Bounds

This module establishes the foundational definitions, canonical-carrier bridges, and preliminary
theorems from Sections I and II of Leonhard Grosse, Sara Saeidian, Tobias J. Oechtering, and
Mikael Skoglund, *Dobrushin Coefficients of Private Mechanisms Beyond Local Differential Privacy*
(`arXiv:2601.09498v2`):

1. **Output marginals and basic distributions** (`diracDist`, `uniformDist`, with bridge to
   `PMF.uniformFintype`) directly on top of `ProbabilityTheory.IsProbDist`,
   `ProbabilityTheory.finTvDist`, `InformationTheory.IsDiscreteMarkovKernel`, and
   `InformationTheory.outputMarginal`.
2. **Discrete $f$-divergences and canonical generators** (`discreteFDiv`, `tvGen`, `klGen`,
   `hellingerGen`, `chiSqGen`, `InformationTheory.discreteKLDiv`, `discreteHellingerSq`,
   `discreteChiSqDiv`) with bridges to `InformationTheory.fDiv`, `InformationTheory.klDiv`,
   `InformationTheory.hellingerSq`, and `InformationTheory.chiSqDiv`.
3. **Measure-theoretic kernel and contraction bridges** (`discreteMarkovToKernel`,
   `fDivContractionOn`, `fDivContraction`, `tvContractionOn`, `tvContraction`,
   `discreteDobrushinCoeff`), proving equivalence with `ProbabilityTheory.dobrushinCoeff`,
   `InformationTheory.tvContractionCoeff`, `InformationTheory.fDivContractionCoeff`, Dobrushin
   contraction, and Dobrushin's two-point formula.
4. **Le Cam's two-point minimax lower bound**, both in discrete finite-sample
   expectation form (`finLeCamTwoPoint`) and directly for `ProbabilityTheory.minimaxRisk`
   (`le_cam_minimaxRisk_triangle_tv_lower_bound`).

## Source correspondence

- Section I (`sections/intro.tex`): `finLeCamTwoPoint`,
  `le_cam_minimaxRisk_triangle_tv_lower_bound`.
- Section II (`sections/preliminaries.tex`): `discreteFDiv`, `tvGen`,
  `klGen`, `hellingerGen`, `chiSqGen`, `discreteHellingerSq`, `discreteChiSqDiv`,
  `fDivContractionOn`, `fDivContraction`, `tvContractionOn`, `tvContraction`,
  `tvContractionOn_eq_tvContractionCoeff`, `ofReal_fDivContractionOn_eq_fDivContractionCoeff`,
  `discreteDobrushinCoeff`, `finTvDist_outputMarginal_le_discreteDobrushinCoeff_mul`,
  `tvContraction_eq_discreteDobrushinCoeff`.

## Formalization notes

None.
-/

public section

open ProbabilityTheory InformationTheory MeasureTheory Filter
open PaperLib PaperLib.InformationTheory
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2601_09498

/-! ### 1. Output Marginals and Basic Discrete Distributions -/

section OutputMarginalAndDists

variable {X Y : Type*}

/-- Total mass of `outputMarginal P K` under a discrete Markov kernel `K` equals `∑ x, P x`. -/
lemma sum_outputMarginal [Fintype X] [Fintype Y] {K : X → Y → ℝ}
    (hK : IsDiscreteMarkovKernel K) (P : X → ℝ) :
    ∑ y : Y, outputMarginal P K y = ∑ x : X, P x := by
  simp_rw [outputMarginal_apply]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Finset.mul_sum, hK.sum_eq_one x, mul_one]

/-- Linearity of `outputMarginal` in linear combinations of input functions. -/
lemma outputMarginal_smul_add [Fintype X] (a b : ℝ) (P Q : X → ℝ) (K : X → Y → ℝ) (y : Y) :
    outputMarginal (fun x ↦ a * P x + b * Q x) K y =
      a * outputMarginal P K y + b * outputMarginal Q K y := by
  simp_rw [outputMarginal_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Difference identity for `outputMarginal`:
`outputMarginal P K y - outputMarginal Q K y = ∑ x, (P x - Q x) * K x y`. -/
lemma outputMarginal_sub_outputMarginal [Fintype X] (P Q : X → ℝ) (K : X → Y → ℝ) (y : Y) :
    outputMarginal P K y - outputMarginal Q K y = ∑ x : X, (P x - Q x) * K x y := by
  simp_rw [outputMarginal_apply, ← Finset.sum_sub_distrib, ← sub_mul]

/-- Evaluation of `outputMarginal` on an affine shift `x ↦ a * P x + c`. -/
lemma outputMarginal_affine_const [Fintype X] (a c : ℝ) (P : X → ℝ) (K : X → Y → ℝ) (y : Y) :
    outputMarginal (fun x ↦ a * P x + c) K y =
      a * outputMarginal P K y + c * ∑ x : X, K x y := by
  simp_rw [outputMarginal_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Dirac point-mass distribution `δ_{x₀}(x) = 1_{x = x₀}` on `X`. -/
def diracDist [DecidableEq X] (x₀ : X) (x : X) : ℝ := if x = x₀ then 1 else 0

/-- Definitional unfolding of `diracDist`. -/
lemma diracDist_def [DecidableEq X] (x₀ : X) :
    diracDist x₀ = fun x ↦ if x = x₀ then 1 else 0 := by rfl

/-- Pointwise evaluation of `diracDist`. -/
@[simp, grind =]
lemma diracDist_apply [DecidableEq X] (x₀ x : X) :
    diracDist x₀ x = if x = x₀ then 1 else 0 := by rfl

/-- `diracDist x₀` is a probability distribution on any finite type `X`. -/
lemma isProbDist_diracDist [Fintype X] [DecidableEq X] (x₀ : X) :
    IsProbDist (diracDist x₀) := isProbDist_ite_eq x₀

/-- Pushing `diracDist x₀` through `K` via `outputMarginal` recovers row `K x₀`. -/
@[simp, grind =]
lemma outputMarginal_diracDist [Fintype X] [DecidableEq X] (K : X → Y → ℝ) (x₀ : X) :
    outputMarginal (diracDist x₀) K = K x₀ := by
  ext y; simp [outputMarginal_apply, diracDist_apply]

/-- Uniform probability distribution `x ↦ (Fintype.card X : ℝ)⁻¹` on a finite type `X`. -/
noncomputable def uniformDist (X : Type*) [Fintype X] (_ : X) : ℝ :=
  (Fintype.card X : ℝ)⁻¹

/-- Definitional unfolding of `uniformDist`. -/
lemma uniformDist_def (X : Type*) [Fintype X] :
    uniformDist X = fun _ ↦ (Fintype.card X : ℝ)⁻¹ := by rfl

/-- Pointwise evaluation of `uniformDist`. -/
@[simp, grind =]
lemma uniformDist_apply (X : Type*) [Fintype X] (x : X) :
    uniformDist X x = (Fintype.card X : ℝ)⁻¹ := by rfl

/-- On nonempty finite `X`, `uniformDist X` is a discrete probability distribution. -/
lemma isProbDist_uniformDist (X : Type*) [Fintype X] [Nonempty X] :
    IsProbDist (uniformDist X) := by
  rw [isProbDist_iff]
  refine ⟨fun x ↦ by rw [uniformDist_apply]; positivity, ?_⟩
  have hN : (Fintype.card X : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  simp [uniformDist_apply, hN]

/-- Bridge between `uniformDist X` and `(PMF.uniformFintype X).toProbDist`. -/
lemma uniformDist_eq_uniformFintype_toProbDist (X : Type*) [Fintype X] [Nonempty X] :
    uniformDist X = (PMF.uniformFintype X).toProbDist := by
  ext x
  rw [uniformDist_apply, PMF.toProbDist_apply, PMF.uniformFintype_apply,
    ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- Distinct Dirac distributions on `X` have total variation distance `1`. -/
lemma finTvDist_diracDist_of_ne [Fintype X] [DecidableEq X] {x x' : X} (hne : x ≠ x') :
    finTvDist (diracDist x) (diracDist x') = 1 := by
  rw [finTvDist_apply]
  have h1 := (Finset.add_sum_erase Finset.univ
    (fun z : X ↦ |diracDist x z - diracDist x' z|) (Finset.mem_univ x)).symm
  have hx' : x' ∈ Finset.univ.erase x := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ x'⟩
  have h2 := (Finset.add_sum_erase (Finset.univ.erase x)
    (fun z : X ↦ |diracDist x z - diracDist x' z|) hx').symm
  have hrest : ∑ z ∈ (Finset.univ.erase x).erase x', |diracDist x z - diracDist x' z| = 0 :=
    Finset.sum_eq_zero fun z hz ↦ by
      have hzx' : z ≠ x' := (Finset.mem_erase.mp hz).1
      have hzx : z ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
      simp [diracDist_apply, hzx, hzx']
  rw [h1, h2, hrest]; simp only [diracDist_apply, ↓reduceIte, hne, hne.symm]; norm_num

/-- For any two discrete probability distributions `P, Q`, `finTvDist P Q ≤ 1`. -/
lemma finTvDist_le_one [Fintype Y] {P Q : Y → ℝ} (hP : IsProbDist P) (hQ : IsProbDist Q) :
    finTvDist P Q ≤ 1 := by
  rw [← one_sub_sum_min_eq_finTvDist hP hQ]
  have hnn : 0 ≤ ∑ y : Y, min (P y) (Q y) :=
    Finset.sum_nonneg fun y _ ↦ le_min (hP.nonneg y) (hQ.nonneg y)
  linarith

end OutputMarginalAndDists

/-! ### 2. Discrete $f$-Divergences, Generators, and `InformationTheory.fDiv` Bridges -/

section DiscreteFDivergences

variable {X : Type*} [Fintype X]

/-- Discrete $f$-divergence `∑ x with 0 < Q x, Q x * f (P x / Q x)` on a finite alphabet `X`. -/
noncomputable def discreteFDiv (f : ℝ → ℝ) (P Q : X → ℝ) : ℝ :=
  ∑ x : X with 0 < Q x, Q x * f (P x / Q x)

/-- Definitional unfolding of `discreteFDiv`. -/
lemma discreteFDiv_def (f : ℝ → ℝ) (P Q : X → ℝ) :
    discreteFDiv f P Q = ∑ x : X with 0 < Q x, Q x * f (P x / Q x) := by rfl

/-- When `Q` is strictly positive, `discreteFDiv f P Q = ∑ x, Q x * f (P x / Q x)`. -/
lemma discreteFDiv_of_pos (f : ℝ → ℝ) (P : X → ℝ) {Q : X → ℝ} (hQ : ∀ x, 0 < Q x) :
    discreteFDiv f P Q = ∑ x : X, Q x * f (P x / Q x) := by
  rw [discreteFDiv_def, Finset.filter_true_of_mem fun x _ ↦ hQ x]

/-- Total variation $f$-divergence generator `f_TV(t) = |t - 1| / 2`. -/
noncomputable def tvGen : ℝ → ℝ := fun t ↦ |t - 1| / 2

/-- Definitional unfolding of `tvGen`. -/
lemma tvGen_def : tvGen = fun t ↦ |t - 1| / 2 := by rfl

/-- Pointwise evaluation of `tvGen`. -/
@[simp, grind =]
lemma tvGen_apply (t : ℝ) : tvGen t = |t - 1| / 2 := by rfl

/-- Kullback--Leibler generator `f_KL(t) = t * log t`. -/
noncomputable def klGen : ℝ → ℝ := fun t ↦ t * Real.log t

/-- Definitional unfolding of `klGen`. -/
lemma klGen_def : klGen = fun t ↦ t * Real.log t := by rfl

/-- Pointwise evaluation of `klGen`. -/
@[simp, grind =]
lemma klGen_apply (t : ℝ) : klGen t = t * Real.log t := by rfl

/-- Squared Hellinger divergence generator `f_{H^2}(t) = (√t - 1)^2`. -/
noncomputable def hellingerGen : ℝ → ℝ := fun t ↦ (Real.sqrt t - 1) ^ 2

/-- Definitional unfolding of `hellingerGen`. -/
lemma hellingerGen_def : hellingerGen = fun t ↦ (Real.sqrt t - 1) ^ 2 := by rfl

/-- Pointwise evaluation of `hellingerGen`. -/
@[simp, grind =]
lemma hellingerGen_apply (t : ℝ) : hellingerGen t = (Real.sqrt t - 1) ^ 2 := by rfl

/-- Pearson `χ²`-divergence generator `f_{χ²}(t) = (t - 1)^2`. -/
def chiSqGen : ℝ → ℝ := fun t ↦ (t - 1) ^ 2

/-- Definitional unfolding of `chiSqGen`. -/
lemma chiSqGen_def : chiSqGen = fun t ↦ (t - 1) ^ 2 := by rfl

/-- Pointwise evaluation of `chiSqGen`. -/
@[simp, grind =]
lemma chiSqGen_apply (t : ℝ) : chiSqGen t = (t - 1) ^ 2 := by rfl

/-- Discrete squared Hellinger divergence `∑ x, (√(P x) - √(Q x))^2`. -/
noncomputable def discreteHellingerSq (P Q : X → ℝ) : ℝ :=
  ∑ x : X, (Real.sqrt (P x) - Real.sqrt (Q x)) ^ 2

/-- Definitional unfolding of `discreteHellingerSq`. -/
lemma discreteHellingerSq_def (P Q : X → ℝ) :
    discreteHellingerSq P Q = ∑ x : X, (Real.sqrt (P x) - Real.sqrt (Q x)) ^ 2 := by rfl

/-- Discrete `χ²`-divergence `∑ x, (P x - Q x)^2 / Q x`. -/
noncomputable def discreteChiSqDiv (P Q : X → ℝ) : ℝ :=
  ∑ x : X, (P x - Q x) ^ 2 / Q x

/-- Definitional unfolding of `discreteChiSqDiv`. -/
lemma discreteChiSqDiv_def (P Q : X → ℝ) :
    discreteChiSqDiv P Q = ∑ x : X, (P x - Q x) ^ 2 / Q x := by rfl

/-- For strictly positive `Q`, `discreteFDiv tvGen P Q = finTvDist P Q`. -/
theorem discreteFDiv_tvGen_eq_finTvDist (P : X → ℝ) {Q : X → ℝ} (hQ : ∀ x, 0 < Q x) :
    discreteFDiv tvGen P Q = finTvDist P Q := by
  rw [discreteFDiv_of_pos tvGen P hQ, finTvDist_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hQx : Q x ≠ 0 := (hQ x).ne'
  have hsub : P x / Q x - 1 = (P x - Q x) / Q x := by field_simp
  rw [tvGen_apply, hsub, abs_div, abs_of_pos (hQ x)]
  field_simp

/-- For strictly positive `Q`, `discreteFDiv klGen P Q = InformationTheory.discreteKLDiv P Q`. -/
theorem discreteFDiv_klGen_eq_discreteKLDiv (P : X → ℝ) {Q : X → ℝ} (hQ : ∀ x, 0 < Q x) :
    discreteFDiv klGen P Q = discreteKLDiv P Q := by
  rw [discreteFDiv_of_pos klGen P hQ, discreteKLDiv_eq_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [klGen_apply, ← mul_assoc, mul_div_cancel₀ _ (hQ x).ne']

/-- For nonnegative `P` and strictly positive `Q`,
`discreteFDiv hellingerGen P Q = discreteHellingerSq P Q`. -/
theorem discreteFDiv_hellingerGen_eq_discreteHellingerSq {P Q : X → ℝ}
    (hP : ∀ x, 0 ≤ P x) (hQ : ∀ x, 0 < Q x) :
    discreteFDiv hellingerGen P Q = discreteHellingerSq P Q := by
  rw [discreteFDiv_of_pos hellingerGen P hQ, discreteHellingerSq_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hsqrtQ : Real.sqrt (Q x) ≠ 0 := (Real.sqrt_pos.mpr (hQ x)).ne'
  have h1 : Real.sqrt (P x / Q x) - 1 = (Real.sqrt (P x) - Real.sqrt (Q x)) / Real.sqrt (Q x) := by
    rw [Real.sqrt_div (hP x), sub_div, div_self hsqrtQ]
  rw [hellingerGen_apply, h1, div_pow, Real.sq_sqrt (hQ x).le, mul_div_cancel₀ _ (hQ x).ne']

/-- For strictly positive `Q`, `discreteFDiv chiSqGen P Q = discreteChiSqDiv P Q`. -/
theorem discreteFDiv_chiSqGen_eq_discreteChiSqDiv (P : X → ℝ) {Q : X → ℝ} (hQ : ∀ x, 0 < Q x) :
    discreteFDiv chiSqGen P Q = discreteChiSqDiv P Q := by
  rw [discreteFDiv_of_pos chiSqGen P hQ, discreteChiSqDiv_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hQx : Q x ≠ 0 := (hQ x).ne'
  rw [chiSqGen_apply]; field_simp

end DiscreteFDivergences

/-! ### 3. Bridges to `ProbabilityTheory.Kernel` and `InformationTheory.fDiv` -/

section CanonicalMeasureBridges

variable {X Y : Type*}

/-- Canonical `ProbabilityTheory.Kernel X Y` induced by a discrete Markov kernel
`K : X → Y → ℝ`, built via `InformationTheory.discreteChannelToKernel`. -/
noncomputable def discreteMarkovToKernel [Fintype Y]
    [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [MeasurableSpace Y] {K : X → Y → ℝ} (hK : IsDiscreteMarkovKernel K) : Kernel X Y :=
  discreteChannelToKernel fun x ↦ (hK x).toPMF

/-- Definitional unfolding of `discreteMarkovToKernel`. -/
lemma discreteMarkovToKernel_def [Fintype Y] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [MeasurableSpace Y] {K : X → Y → ℝ} (hK : IsDiscreteMarkovKernel K) :
    discreteMarkovToKernel hK = discreteChannelToKernel fun x ↦ (hK x).toPMF := by rfl

/-- Evaluation of `discreteMarkovToKernel hK` at an input `x : X`. -/
lemma discreteMarkovToKernel_apply [Fintype Y] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [MeasurableSpace Y] {K : X → Y → ℝ} (hK : IsDiscreteMarkovKernel K) (x : X) :
    discreteMarkovToKernel hK x = (hK x).toPMF.toMeasure := by rfl

/-- `discreteMarkovToKernel hK` is a Markov kernel. -/
instance instIsMarkovKernelDiscreteMarkovToKernel [Fintype Y]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] [MeasurableSpace Y]
    {K : X → Y → ℝ} (hK : IsDiscreteMarkovKernel K) :
    IsMarkovKernel (discreteMarkovToKernel hK) := by
  dsimp [discreteMarkovToKernel]
  infer_instance

/-- Singleton evaluation `(discreteMarkovToKernel hK x) {y} = ENNReal.ofReal (K x y)`. -/
@[simp, grind =]
lemma discreteMarkovToKernel_apply_singleton [Fintype Y]
    [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {K : X → Y → ℝ} (hK : IsDiscreteMarkovKernel K) (x : X) (y : Y) :
    discreteMarkovToKernel hK x {y} = ENNReal.ofReal (K x y) := by
  rw [discreteMarkovToKernel_apply, (hK x).toMeasure_toPMF_singleton y]

/-- Pushing `hP.toPMF.toMeasure` forward along `discreteMarkovToKernel hK` yields the measure
of `outputMarginal P K`. -/
theorem discreteMarkovToKernel_comp_toMeasure [Fintype X] [Fintype Y]
    [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {K : X → Y → ℝ} (hK : IsDiscreteMarkovKernel K)
    {P : X → ℝ} (hP : IsProbDist P) :
    discreteMarkovToKernel hK ∘ₘ hP.toPMF.toMeasure =
      (isProbDist_outputMarginal hP hK).toPMF.toMeasure := by
  refine Measure.ext_of_singleton fun y ↦ ?_
  rw [Measure.bind_apply (measurableSet_singleton y) (Kernel.aemeasurable _), lintegral_fintype,
    (isProbDist_outputMarginal hP hK).toMeasure_toPMF_singleton y, outputMarginal_apply]
  have hnn : ∀ x : X, 0 ≤ P x * K x y := fun x ↦ mul_nonneg (hP.nonneg x) (hK.nonneg x y)
  rw [ENNReal.ofReal_sum_of_nonneg fun x _ ↦ hnn x]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [discreteMarkovToKernel_apply_singleton, hP.toMeasure_toPMF_singleton x,
    ENNReal.ofReal_mul (hP.nonneg x), mul_comm]

/-- Pointwise dominance `∀ x, Q x = 0 → P x = 0` implies absolute continuity of the
corresponding PMF measures on a finite measurable space with measurable singletons. -/
theorem toMeasure_absolutelyContinuous_of_discrete [Fintype X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    {P Q : X → ℝ} (hP : IsProbDist P) (hQ : IsProbDist Q) (hPQ : ∀ x : X, Q x = 0 → P x = 0) :
    hP.toPMF.toMeasure ≪ hQ.toPMF.toMeasure := by
  refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
  rw [← Set.Finite.coe_toFinset (Set.toFinite s), ← sum_measure_singleton]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  have hQ0 : Q x = 0 := by
    have hnx : hQ.toPMF.toMeasure {x} = 0 :=
      measure_mono_null (Set.singleton_subset_iff.mpr ((Set.toFinite s).mem_toFinset.mp hx)) hs
    rw [hQ.toMeasure_toPMF_singleton x, ENNReal.ofReal_eq_zero] at hnx
    exact le_antisymm hnx (hQ.nonneg x)
  rw [hP.toMeasure_toPMF_singleton x, hPQ x hQ0, ENNReal.ofReal_zero]

/-- On atoms with `0 < Q x`, the Radon--Nikodym derivative of `hP.toPMF.toMeasure` with respect
to `hQ.toPMF.toMeasure` satisfies `(rnDeriv).toReal = P x / Q x`. -/
lemma toReal_rnDeriv_toPMF_toMeasure [Fintype X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    {P Q : X → ℝ} (hP : IsProbDist P) (hQ : IsProbDist Q)
    (hPQ : ∀ x : X, Q x = 0 → P x = 0) {x : X} (hx : 0 < Q x) :
    (hP.toPMF.toMeasure.rnDeriv hQ.toPMF.toMeasure x).toReal = P x / Q x := by
  have hac := toMeasure_absolutelyContinuous_of_discrete hP hQ hPQ
  have hdens := Measure.setLIntegral_rnDeriv hac {x}
  rw [← lintegral_indicator (measurableSet_singleton x), lintegral_fintype,
    Finset.sum_eq_single x (fun y _ hy ↦ by simp [hy]) (fun h ↦ (h (Finset.mem_univ x)).elim),
    Set.indicator_of_mem rfl] at hdens
  have h1 := congrArg ENNReal.toReal hdens
  rw [ENNReal.toReal_mul, hP.toMeasure_toPMF_singleton x, hQ.toMeasure_toPMF_singleton x,
    ENNReal.toReal_ofReal (hP.nonneg x), ENNReal.toReal_ofReal hx.le] at h1
  exact eq_div_of_mul_eq hx.ne' h1

/-- **General discrete $f$-divergence bridge**: for convex `f` on `(0, ∞)` with `f 1 = 0` and
`f t → f 0` as `t ↓ 0`, whenever `P ≪ Q`,
`InformationTheory.fDiv f hP.toPMF.toMeasure hQ.toPMF.toMeasure` equals
`ENNReal.ofReal (discreteFDiv f P Q)`. -/
theorem fDiv_toPMF_toMeasure_eq_ofReal_discreteFDiv [Fintype X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    {P Q : X → ℝ} (hP : IsProbDist P) (hQ : IsProbDist Q) (hPQ : ∀ x : X, Q x = 0 → P x = 0) :
    InformationTheory.fDiv f hP.toPMF.toMeasure hQ.toPMF.toMeasure =
      ENNReal.ofReal (discreteFDiv f P Q) := by
  let μ := hP.toPMF.toMeasure
  let ν := hQ.toPMF.toMeasure
  have hac : μ ≪ ν := toMeasure_absolutelyContinuous_of_discrete hP hQ hPQ
  let a := fDivSubgrad f
  have ha : ∀ t > 0, a * (t - 1) ≤ f t := fun t ht ↦ fDivSubgrad_spec hf hf1 ht
  rw [fDiv_eq_lintegral_of_subgrad hf hf1 ha hac, lintegral_fintype]
  have h0_eq : fDivShifted f a 0 = ENNReal.ofReal (f 0 - a * (0 - 1)) := by
    have hev : fDivShifted f a =ᶠ[𝓝[>] 0] fun t ↦ ENNReal.ofReal (f t - a * (t - 1)) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [fDivShifted_of_pos f a ht]
    have htend_lin : Tendsto (fun t : ℝ ↦ a * (t - 1)) (𝓝[>] 0) (𝓝 (a * ((0 : ℝ) - 1))) :=
      ((continuous_const.mul (continuous_id.sub continuous_const)).continuousAt (x := 0)).tendsto
        |>.mono_left nhdsWithin_le_nhds
    have htend : Tendsto (fun t : ℝ ↦ ENNReal.ofReal (f t - a * (t - 1)))
        (𝓝[>] 0) (𝓝 (ENNReal.ofReal (f 0 - a * (0 - 1)))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hcont0.sub htend_lin)
    have hshifted : Tendsto (fDivShifted f a) (𝓝[>] 0) (𝓝 (fDivShifted f a 0)) :=
      ((continuousOn_fDivShifted hf hf1 ha 0 (Set.mem_Ici.mpr le_rfl)).tendsto).mono_left
        (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
    exact tendsto_nhds_unique (hshifted.congr' hev) htend
  have hf0_nn : 0 ≤ f 0 - a * (0 - 1) := by
    have hle : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ f t - a * (t - 1) := by
      filter_upwards [self_mem_nhdsWithin] with t ht using sub_nonneg.mpr (ha t ht)
    have htend_lin : Tendsto (fun t : ℝ ↦ a * (t - 1)) (𝓝[>] 0) (𝓝 (a * ((0 : ℝ) - 1))) :=
      ((continuous_const.mul (continuous_id.sub continuous_const)).continuousAt (x := 0)).tendsto
        |>.mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto (hcont0.sub htend_lin) hle
  have hshift_nonneg : ∀ t ≥ 0, 0 ≤ f t - a * (t - 1) := fun t ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · exact hf0_nn
    · exact sub_nonneg.mpr (ha t ht_pos)
  have hshift_ofReal : ∀ t ≥ 0, fDivShifted f a t = ENNReal.ofReal (f t - a * (t - 1)) :=
    fun t ht ↦ by
      rcases eq_or_lt_of_le ht with rfl | ht_pos
      · exact h0_eq
      · exact fDivShifted_of_pos f a ht_pos
  have hsum_filt :
      ∑ x : X, fDivShifted f a (μ.rnDeriv ν x).toReal * ν {x} =
        ∑ x : X with 0 < Q x,
          ENNReal.ofReal (Q x * (f (P x / Q x) - a * (P x / Q x - 1))) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : X ↦ 0 < Q x)]
    have hzero :
        ∑ x ∈ Finset.univ.filter (fun x : X ↦ ¬ 0 < Q x),
            fDivShifted f a (μ.rnDeriv ν x).toReal * ν {x} = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hx_le : Q x ≤ 0 := not_lt.mp (Finset.mem_filter.mp hx).2
      have hx0 : Q x = 0 := le_antisymm hx_le (hQ.nonneg x)
      have hν0 : ν {x} = 0 := by simp [ν, hQ.toMeasure_toPMF_singleton x, hx0]
      simp [hν0]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hx_pos : 0 < Q x := (Finset.mem_filter.mp hx).2
    have hrn := toReal_rnDeriv_toPMF_toMeasure hP hQ hPQ hx_pos
    have hdiv_nn : 0 ≤ P x / Q x := div_nonneg (hP.nonneg x) hx_pos.le
    rw [hrn, hshift_ofReal _ hdiv_nn]
    change ENNReal.ofReal (f (P x / Q x) - a * (P x / Q x - 1)) * ν {x} = _
    rw [hQ.toMeasure_toPMF_singleton x, mul_comm, ← ENNReal.ofReal_mul hx_pos.le]
  rw [hsum_filt, ← ENNReal.ofReal_sum_of_nonneg]
  · congr 1
    have hdiff :
        ∑ x : X with 0 < Q x, (P x - Q x) = 0 := by
      have hsum_P : ∑ x : X with 0 < Q x, P x = 1 := by
        rw [← hP.sum_eq_one,
          ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : X ↦ 0 < Q x)]
        have hP0 : ∑ x ∈ Finset.univ.filter (fun x : X ↦ ¬ 0 < Q x), P x = 0 :=
          Finset.sum_eq_zero fun x hx ↦
            hPQ x (le_antisymm (not_lt.mp (Finset.mem_filter.mp hx).2) (hQ.nonneg x))
        linarith
      have hsum_Q : ∑ x : X with 0 < Q x, Q x = 1 := by
        rw [← hQ.sum_eq_one,
          ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : X ↦ 0 < Q x)]
        have hQ0 : ∑ x ∈ Finset.univ.filter (fun x : X ↦ ¬ 0 < Q x), Q x = 0 :=
          Finset.sum_eq_zero fun x hx ↦
            le_antisymm (not_lt.mp (Finset.mem_filter.mp hx).2) (hQ.nonneg x)
        linarith
      rw [Finset.sum_sub_distrib, hsum_P, hsum_Q, sub_self]
    have hid :
        ∑ x : X with 0 < Q x, Q x * (f (P x / Q x) - a * (P x / Q x - 1)) =
          discreteFDiv f P Q - a * ∑ x : X with 0 < Q x, (P x - Q x) := by
      rw [discreteFDiv_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx_ne : Q x ≠ 0 := (Finset.mem_filter.mp hx).2.ne'
      field_simp [hx_ne]
    rw [hid, hdiff, mul_zero, sub_zero]
  · intro x hx
    exact mul_nonneg (Finset.mem_filter.mp hx).2.le
      (hshift_nonneg _ (div_nonneg (hP.nonneg x) (Finset.mem_filter.mp hx).2.le))

/-- Total variation bridge: for `P ≪ Q`,
`InformationTheory.fDiv tvGen hP.toPMF.toMeasure hQ.toPMF.toMeasure =`
`ENNReal.ofReal (finTvDist P Q)`. -/
theorem fDiv_tvGen_eq_ofReal_finTvDist [Fintype X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    {P Q : X → ℝ} (hP : IsProbDist P) (hQ : IsProbDist Q) (hPQ : ∀ x : X, Q x = 0 → P x = 0) :
    InformationTheory.fDiv tvGen hP.toPMF.toMeasure hQ.toPMF.toMeasure =
      ENNReal.ofReal (finTvDist P Q) := by
  have hac := toMeasure_absolutelyContinuous_of_discrete hP hQ hPQ
  change InformationTheory.fDiv (fun t : ℝ ↦ |t - 1| / 2) hP.toPMF.toMeasure hQ.toPMF.toMeasure = _
  rw [fDiv_abs_sub_one_div_two hac, PMF.tvDist_toMeasure_eq_two_mul_finTvDist,
    hP.toProbDist_toPMF, hQ.toProbDist_toPMF, mul_div_cancel_left₀ _ two_ne_zero]

/-- Kullback--Leibler bridge: for `P ≪ Q`,
`InformationTheory.klDiv hP.toPMF.toMeasure hQ.toPMF.toMeasure` equals
`ENNReal.ofReal (InformationTheory.discreteKLDiv P Q)`. -/
theorem klDiv_toPMF_toMeasure_eq_ofReal_discreteKLDiv [Fintype X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    {P Q : X → ℝ} (hP : IsProbDist P) (hQ : IsProbDist Q) (hPQ : ∀ x : X, Q x = 0 → P x = 0) :
    klDiv hP.toPMF.toMeasure hQ.toPMF.toMeasure = ENNReal.ofReal (discreteKLDiv P Q) := by
  rw [← fDiv_mul_log]
  have hcvx : ConvexOn ℝ (Set.Ioi (0 : ℝ)) klGen :=
    Real.convexOn_mul_log.subset (Set.Ioi_subset_Ici le_rfl) (convex_Ioi 0)
  have hcont : Tendsto klGen (𝓝[>] 0) (𝓝 (klGen 0)) := by
    simp only [klGen_def, zero_mul]
    have h0 : Tendsto (fun t : ℝ ↦ t * Real.log t) (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ) * Real.log 0)) :=
      Real.continuous_mul_log.continuousAt (x := (0 : ℝ))
    rw [zero_mul] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  rw [← klGen_def, fDiv_toPMF_toMeasure_eq_ofReal_discreteFDiv hcvx (by simp) hcont hP hQ hPQ]
  congr 1
  rw [discreteFDiv_def, discreteKLDiv_eq_sum,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : X ↦ 0 < Q x)]
  have hzero : ∑ x ∈ Finset.univ.filter (fun x : X ↦ ¬ 0 < Q x), P x * Real.log (P x / Q x) = 0 :=
    Finset.sum_eq_zero fun x hx ↦ by
      rw [hPQ x (le_antisymm (not_lt.mp (Finset.mem_filter.mp hx).2) (hQ.nonneg x)), zero_mul]
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [klGen_apply, ← mul_assoc, mul_div_cancel₀ _ (Finset.mem_filter.mp hx).2.ne']

/-- Squared Hellinger bridge: for `P ≪ Q`,
`ENNReal.ofReal (hellingerSq P Q) = ENNReal.ofReal (discreteHellingerSq P Q)` for PMF measures. -/
theorem ofReal_hellingerSq_toPMF_toMeasure_eq [Fintype X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    {P Q : X → ℝ} (hP : IsProbDist P) (hQ : IsProbDist Q) (hPQ : ∀ x : X, Q x = 0 → P x = 0) :
    ENNReal.ofReal (hellingerSq hP.toPMF.toMeasure hQ.toPMF.toMeasure) =
      ENNReal.ofReal (discreteHellingerSq P Q) := by
  have hac := toMeasure_absolutelyContinuous_of_discrete hP hQ hPQ
  rw [← fDiv_sqrt_sub_one_sq hac]
  have hcvx : ConvexOn ℝ (Set.Ioi (0 : ℝ)) hellingerGen := by
    refine ⟨convex_Ioi (0 : ℝ), fun x hx y hy u v hu hv huv ↦ ?_⟩
    have hx0 : 0 ≤ x := hx.le; have hy0 : 0 ≤ y := hy.le
    have hconc : u * Real.sqrt x + v * Real.sqrt y ≤ Real.sqrt (u * x + v * y) := by
      refine Real.le_sqrt_of_sq_le ?_
      have hdiff : (u * x + v * y) - (u * Real.sqrt x + v * Real.sqrt y) ^ 2 =
          u * v * (Real.sqrt x - Real.sqrt y) ^ 2 := by
        calc (u * x + v * y) - (u * Real.sqrt x + v * Real.sqrt y) ^ 2
            = (u + v) * (u * x + v * y) - (u * Real.sqrt x + v * Real.sqrt y) ^ 2 := by
              rw [huv, one_mul]
          _ = u * v * (Real.sqrt x - Real.sqrt y) ^ 2 := by
              rw [add_sq, sub_sq, mul_pow, mul_pow, Real.sq_sqrt hx0, Real.sq_sqrt hy0]; ring
      linarith [mul_nonneg (mul_nonneg hu hv) (sq_nonneg (Real.sqrt x - Real.sqrt y))]
    simp only [smul_eq_mul, hellingerGen_apply]
    have hexp {z : ℝ} (hz : 0 ≤ z) : (Real.sqrt z - 1) ^ 2 = z - 2 * Real.sqrt z + 1 := by
      rw [sub_sq, Real.sq_sqrt hz]; ring
    rw [hexp (add_nonneg (mul_nonneg hu hx0) (mul_nonneg hv hy0)), hexp hx0, hexp hy0]; linarith
  have hcont : Tendsto hellingerGen (𝓝[>] 0) (𝓝 (hellingerGen 0)) := by
    rw [hellingerGen_def]
    exact ((by fun_prop : Continuous fun t : ℝ ↦ (Real.sqrt t - 1) ^ 2).continuousAt
      (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  rw [← hellingerGen_def,
    fDiv_toPMF_toMeasure_eq_ofReal_discreteFDiv hcvx (by simp) hcont hP hQ hPQ]
  congr 1
  rw [discreteFDiv_def, discreteHellingerSq_def,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : X ↦ 0 < Q x)]
  have hzero :
      ∑ x ∈ Finset.univ.filter (fun x : X ↦ ¬ 0 < Q x),
          (Real.sqrt (P x) - Real.sqrt (Q x)) ^ 2 = 0 :=
    Finset.sum_eq_zero fun x hx ↦ by
      have hQ0 : Q x = 0 := le_antisymm (not_lt.mp (Finset.mem_filter.mp hx).2) (hQ.nonneg x)
      rw [hPQ x hQ0, hQ0, Real.sqrt_zero, sub_self, sq, zero_mul]
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hx_pos : 0 < Q x := (Finset.mem_filter.mp hx).2
  have hsqrtQ : Real.sqrt (Q x) ≠ 0 := (Real.sqrt_pos.mpr hx_pos).ne'
  have h1 : Real.sqrt (P x / Q x) - 1 = (Real.sqrt (P x) - Real.sqrt (Q x)) / Real.sqrt (Q x) := by
    rw [Real.sqrt_div (hP.nonneg x), sub_div, div_self hsqrtQ]
  rw [hellingerGen_apply, h1, div_pow, Real.sq_sqrt hx_pos.le, mul_div_cancel₀ _ hx_pos.ne']

/-- Squared `χ²`-divergence bridge: for `P ≪ Q`,
`chiSqDiv P Q = ENNReal.ofReal (discreteChiSqDiv P Q)` for the associated PMF measures. -/
theorem chiSqDiv_toPMF_toMeasure_eq_ofReal_discreteChiSqDiv [Fintype X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    {P Q : X → ℝ} (hP : IsProbDist P) (hQ : IsProbDist Q) (hPQ : ∀ x : X, Q x = 0 → P x = 0) :
    chiSqDiv hP.toPMF.toMeasure hQ.toPMF.toMeasure = ENNReal.ofReal (discreteChiSqDiv P Q) := by
  rw [← fDiv_sub_one_sq]
  have hcvx : ConvexOn ℝ (Set.Ioi (0 : ℝ)) chiSqGen := by
    refine ⟨convex_Ioi (0 : ℝ), fun x _ y _ u v hu hv huv ↦ ?_⟩
    have h := (Even.convexOn_pow ⟨1, rfl⟩ : ConvexOn ℝ Set.univ (fun z : ℝ ↦ z ^ 2)).2
      (Set.mem_univ (x - 1)) (Set.mem_univ (y - 1)) hu hv huv
    simp only [smul_eq_mul, chiSqGen_apply] at h ⊢
    rwa [show u * (x - 1) + v * (y - 1) = u * x + v * y - 1 by linarith] at h
  have hcont : Tendsto chiSqGen (𝓝[>] 0) (𝓝 (chiSqGen 0)) := by
    rw [chiSqGen_def]
    exact ((by fun_prop : Continuous fun t : ℝ ↦ (t - 1) ^ 2).continuousAt
      (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  rw [← chiSqGen_def,
    fDiv_toPMF_toMeasure_eq_ofReal_discreteFDiv hcvx (by simp) hcont hP hQ hPQ]
  congr 1
  rw [discreteFDiv_def, discreteChiSqDiv_def,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : X ↦ 0 < Q x)]
  have hzero :
      ∑ x ∈ Finset.univ.filter (fun x : X ↦ ¬ 0 < Q x), (P x - Q x) ^ 2 / Q x = 0 :=
    Finset.sum_eq_zero fun x hx ↦ by
      have hQ0 : Q x = 0 := le_antisymm (not_lt.mp (Finset.mem_filter.mp hx).2) (hQ.nonneg x)
      rw [hQ0, div_zero]
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hx_ne : Q x ≠ 0 := (Finset.mem_filter.mp hx).2.ne'
  rw [chiSqGen_apply]; field_simp

end CanonicalMeasureBridges

/-! ### 4. Contraction Coefficients, Dobrushin Bridges, and `\label{eq:Drobushin}` -/

section ContractionAndDobrushin

variable {X Y : Type*}

/-- Contraction coefficient `η_f^{\mathcal{S}}(K)` with respect to `discreteFDiv f` over pairs
`P, Q ∈ \mathcal{S}` with `P ≪ Q` and `discreteFDiv f P Q ≠ 0`. -/
noncomputable def fDivContractionOn [Fintype X] [Fintype Y] (f : ℝ → ℝ) (𝒮 : Set (X → ℝ))
    (K : X → Y → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ P ∈ 𝒮, ∃ Q ∈ 𝒮, (∀ x : X, Q x = 0 → P x = 0) ∧ discreteFDiv f P Q ≠ 0 ∧
    r = discreteFDiv f (outputMarginal P K) (outputMarginal Q K) / discreteFDiv f P Q}

/-- Definitional unfolding of `fDivContractionOn`. -/
lemma fDivContractionOn_def [Fintype X] [Fintype Y] (f : ℝ → ℝ) (𝒮 : Set (X → ℝ))
    (K : X → Y → ℝ) :
    fDivContractionOn f 𝒮 K =
      sSup {r : ℝ | ∃ P ∈ 𝒮, ∃ Q ∈ 𝒮, (∀ x : X, Q x = 0 → P x = 0) ∧ discreteFDiv f P Q ≠ 0 ∧
        r = discreteFDiv f (outputMarginal P K) (outputMarginal Q K) / discreteFDiv f P Q} := by
  rfl

/-- Unrestricted `f`-divergence contraction coefficient `η_f(K)` over `{P | IsProbDist P}`. -/
noncomputable def fDivContraction [Fintype X] [Fintype Y] (f : ℝ → ℝ) (K : X → Y → ℝ) : ℝ :=
  fDivContractionOn f {P | IsProbDist P} K

/-- Definitional unfolding of `fDivContraction`. -/
lemma fDivContraction_def [Fintype X] [Fintype Y] (f : ℝ → ℝ) (K : X → Y → ℝ) :
    fDivContraction f K = fDivContractionOn f {P | IsProbDist P} K := by rfl

/-- Total variation contraction coefficient `η_TV^{\mathcal{S}}(K)` over `P, Q ∈ \mathcal{S}`. -/
noncomputable def tvContractionOn [Fintype X] [Fintype Y] (𝒮 : Set (X → ℝ))
    (K : X → Y → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ P ∈ 𝒮, ∃ Q ∈ 𝒮, finTvDist P Q ≠ 0 ∧
    r = finTvDist (outputMarginal P K) (outputMarginal Q K) / finTvDist P Q}

/-- Definitional unfolding of `tvContractionOn`. -/
lemma tvContractionOn_def [Fintype X] [Fintype Y] (𝒮 : Set (X → ℝ)) (K : X → Y → ℝ) :
    tvContractionOn 𝒮 K =
      sSup {r : ℝ | ∃ P ∈ 𝒮, ∃ Q ∈ 𝒮, finTvDist P Q ≠ 0 ∧
        r = finTvDist (outputMarginal P K) (outputMarginal Q K) / finTvDist P Q} := by rfl

/-- Unrestricted total variation contraction coefficient `η_TV(K)` over `{P | IsProbDist P}`. -/
noncomputable def tvContraction [Fintype X] [Fintype Y] (K : X → Y → ℝ) : ℝ :=
  tvContractionOn {P | IsProbDist P} K

/-- Definitional unfolding of `tvContraction`. -/
lemma tvContraction_def [Fintype X] [Fintype Y] (K : X → Y → ℝ) :
    tvContraction K = tvContractionOn {P | IsProbDist P} K := by rfl

/-- Discrete Dobrushin row total variation coefficient `sup_{x, x'} finTvDist (K x) (K x')`. -/
noncomputable def discreteDobrushinCoeff [Fintype Y] (K : X → Y → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ x x' : X, r = finTvDist (K x) (K x')}

/-- Definitional unfolding of `discreteDobrushinCoeff`. -/
lemma discreteDobrushinCoeff_def [Fintype Y] (K : X → Y → ℝ) :
    discreteDobrushinCoeff K = sSup {r : ℝ | ∃ x x' : X, r = finTvDist (K x) (K x')} := by rfl

private lemma finite_dobrushinSet [Finite X] [Fintype Y] (K : X → Y → ℝ) :
    {r : ℝ | ∃ x x' : X, r = finTvDist (K x) (K x')}.Finite := by
  refine ((Set.finite_univ : (Set.univ : Set (X × X)).Finite).image
    (fun p : X × X ↦ finTvDist (K p.1) (K p.2))).subset ?_
  rintro r ⟨x, x', rfl⟩; exact ⟨(x, x'), Set.mem_univ _, rfl⟩

private lemma nonempty_dobrushinSet [Nonempty X] [Fintype Y] (K : X → Y → ℝ) :
    {r : ℝ | ∃ x x' : X, r = finTvDist (K x) (K x')}.Nonempty := by
  obtain ⟨x₀⟩ := ‹Nonempty X›; exact ⟨finTvDist (K x₀) (K x₀), x₀, x₀, rfl⟩

/-- Every pairwise row total variation `finTvDist (K x) (K x')` is at most
`discreteDobrushinCoeff K`. -/
lemma finTvDist_le_discreteDobrushinCoeff [Finite X] [Fintype Y] (K : X → Y → ℝ) (x x' : X) :
    finTvDist (K x) (K x') ≤ discreteDobrushinCoeff K :=
  le_csSup (finite_dobrushinSet K).bddAbove ⟨x, x', rfl⟩

/-- On a nonempty finite input alphabet `X`, `discreteDobrushinCoeff K` is attained by a pair of
rows `x, x' : X`. -/
theorem exists_eq_discreteDobrushinCoeff [Finite X] [Nonempty X] [Fintype Y] (K : X → Y → ℝ) :
    ∃ x x' : X, discreteDobrushinCoeff K = finTvDist (K x) (K x') := by
  cases nonempty_fintype X
  obtain ⟨⟨x, x'⟩, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (X × X))
    (fun p ↦ finTvDist (K p.1) (K p.2)) Finset.univ_nonempty
  refine ⟨x, x', le_antisymm (csSup_le (nonempty_dobrushinSet K) ?_)
    (finTvDist_le_discreteDobrushinCoeff K x x')⟩
  rintro r ⟨z, z', rfl⟩; exact hmax (z, z') (Finset.mem_univ (z, z'))

/-- Upper-bound characterization of `discreteDobrushinCoeff K` on nonempty finite `X`. -/
lemma discreteDobrushinCoeff_le_iff [Finite X] [Nonempty X] [Fintype Y] {K : X → Y → ℝ}
    {b : ℝ} :
    discreteDobrushinCoeff K ≤ b ↔ ∀ x x' : X, finTvDist (K x) (K x') ≤ b := by
  refine ⟨fun h x x' ↦ (finTvDist_le_discreteDobrushinCoeff K x x').trans h, fun h ↦ ?_⟩
  obtain ⟨x, x', hEq⟩ := exists_eq_discreteDobrushinCoeff K
  exact hEq.le.trans (h x x')

/-- `discreteDobrushinCoeff K` is nonnegative on nonempty finite `X`. -/
lemma discreteDobrushinCoeff_nonneg [Finite X] [Nonempty X] [Fintype Y] (K : X → Y → ℝ) :
    0 ≤ discreteDobrushinCoeff K := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  exact (finTvDist_nonneg (K x₀) (K x₀)).trans (finTvDist_le_discreteDobrushinCoeff K x₀ x₀)

/-- For any discrete Markov kernel `K`, `discreteDobrushinCoeff K ≤ 1`. -/
lemma discreteDobrushinCoeff_le_one [Finite X] [Fintype Y] {K : X → Y → ℝ}
    (hK : IsDiscreteMarkovKernel K) :
    discreteDobrushinCoeff K ≤ 1 := by
  rcases isEmpty_or_nonempty X with hEmpty | hNonempty
  · have hemp : {r : ℝ | ∃ x x' : X, r = finTvDist (K x) (K x')} = ∅ := by ext r; simp
    rw [discreteDobrushinCoeff_def, hemp, Real.sSup_empty]; norm_num
  · exact discreteDobrushinCoeff_le_iff.mpr fun x x' ↦ finTvDist_le_one (hK x) (hK x')

/-- Exact bridge between `discreteDobrushinCoeff K` and `ProbabilityTheory.dobrushinCoeff`
applied to `discreteMarkovToKernel hK`. -/
theorem discreteDobrushinCoeff_eq_dobrushinCoeff [Finite X] [Fintype Y]
    [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {K : X → Y → ℝ} (hK : IsDiscreteMarkovKernel K) :
    discreteDobrushinCoeff K = ProbabilityTheory.dobrushinCoeff (discreteMarkovToKernel hK) := by
  rcases isEmpty_or_nonempty X with hEmpty | hNonempty
  · have hemp : {r : ℝ | ∃ x x' : X, r = finTvDist (K x) (K x')} = ∅ := by ext r; simp
    rw [discreteDobrushinCoeff_def, hemp, Real.sSup_empty,
      ProbabilityTheory.dobrushinCoeff_of_isEmpty]
  · refine le_antisymm ?_ ?_
    · rw [discreteDobrushinCoeff_le_iff]; intro x x'
      have htv : tvDist (discreteMarkovToKernel hK x) (discreteMarkovToKernel hK x') =
          2 * finTvDist (K x) (K x') := by
        rw [discreteMarkovToKernel_apply, discreteMarkovToKernel_apply,
          PMF.tvDist_toMeasure_eq_two_mul_finTvDist,
          (hK x).toProbDist_toPMF, (hK x').toProbDist_toPMF]
      have hle := tvDist_le_two_mul_dobrushinCoeff (discreteMarkovToKernel hK) x x'
      linarith
    · rw [ProbabilityTheory.dobrushinCoeff_le_iff (discreteDobrushinCoeff_nonneg K)]
      intro x x'
      have htv : tvDist (discreteMarkovToKernel hK x) (discreteMarkovToKernel hK x') =
          2 * finTvDist (K x) (K x') := by
        rw [discreteMarkovToKernel_apply, discreteMarkovToKernel_apply,
          PMF.tvDist_toMeasure_eq_two_mul_finTvDist,
          (hK x).toProbDist_toPMF, (hK x').toProbDist_toPMF]
      linarith [finTvDist_le_discreteDobrushinCoeff K x x']

/-- **Dobrushin contraction inequality**:
`finTvDist (outputMarginal P K) (outputMarginal Q K) ≤ discreteDobrushinCoeff K * finTvDist P Q`. -/
theorem finTvDist_outputMarginal_le_discreteDobrushinCoeff_mul [Fintype X] [Fintype Y]
    (K : X → Y → ℝ) {P Q : X → ℝ} (hP : IsProbDist P) (hQ : IsProbDist Q) :
    finTvDist (outputMarginal P K) (outputMarginal Q K) ≤
      discreteDobrushinCoeff K * finTvDist P Q := by
  have : Nonempty X := hP.nonempty
  by_cases htv : finTvDist P Q = 0
  · simp [finTvDist_eq_zero_iff.mp htv]
  have htv_pos : 0 < finTvDist P Q := lt_of_le_of_ne (finTvDist_nonneg P Q) (Ne.symm htv)
  let dp : X → ℝ := fun x ↦ max (P x - Q x) 0
  let dm : X → ℝ := fun x ↦ max (Q x - P x) 0
  have hdp_nn : ∀ x, 0 ≤ dp x := fun _ ↦ le_max_right _ _
  have hdm_nn : ∀ x, 0 ≤ dm x := fun _ ↦ le_max_right _ _
  have hsub_eq : ∀ x, dp x - dm x = P x - Q x := fun x ↦ by
    dsimp [dp, dm]
    rcases le_total (P x) (Q x) with hle | hge
    · rw [max_eq_right (sub_nonpos.mpr hle), max_eq_left (sub_nonneg.mpr hle)]; ring
    · rw [max_eq_left (sub_nonneg.mpr hge), max_eq_right (sub_nonpos.mpr hge)]; ring
  have hadd_eq : ∀ x, dp x + dm x = |P x - Q x| := fun x ↦ by
    dsimp [dp, dm]
    rcases le_total (P x) (Q x) with hle | hge
    · rw [max_eq_right (sub_nonpos.mpr hle), max_eq_left (sub_nonneg.mpr hle),
        abs_of_nonpos (sub_nonpos.mpr hle)]; ring
    · rw [max_eq_left (sub_nonneg.mpr hge), max_eq_right (sub_nonpos.mpr hge),
        abs_of_nonneg (sub_nonneg.mpr hge)]; ring
  have hsum_sub : (∑ x : X, dp x) - ∑ x : X, dm x = 0 := by
    rw [← Finset.sum_sub_distrib]; simp_rw [hsub_eq]
    rw [Finset.sum_sub_distrib, hP.sum_eq_one, hQ.sum_eq_one, sub_self]
  have hsum_add : (∑ x : X, dp x) + ∑ x : X, dm x = 2 * finTvDist P Q := by
    rw [← Finset.sum_add_distrib]; simp_rw [hadd_eq]; rw [finTvDist_apply]; ring
  have hsum_dp : ∑ x : X, dp x = finTvDist P Q := by linarith
  have hsum_dm : ∑ x : X, dm x = finTvDist P Q := by linarith
  have hpoint : ∀ y : Y,
      finTvDist P Q * (outputMarginal P K y - outputMarginal Q K y) =
        ∑ x : X, ∑ x' : X, dp x * dm x' * (K x y - K x' y) := fun y ↦ by
    have h1 : ∀ x : X, ∑ x' : X, dp x * dm x' * K x y = (dp x * K x y) * ∑ x' : X, dm x' :=
      fun x ↦ by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have h2 : ∀ x' : X, ∑ x : X, dp x * dm x' * K x' y = (∑ x : X, dp x) * (dm x' * K x' y) :=
      fun x' ↦ by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hsplit :
        (∑ x : X, ∑ x' : X, dp x * dm x' * (K x y - K x' y)) =
          (∑ x : X, dp x * K x y) * (∑ x' : X, dm x') -
            (∑ x : X, dp x) * (∑ x' : X, dm x' * K x' y) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, h1, ← Finset.sum_mul]
      congr 1; rw [Finset.sum_comm]; simp_rw [h2, ← Finset.mul_sum]
    rw [hsplit, hsum_dp, hsum_dm, mul_comm (∑ x : X, dp x * K x y), ← mul_sub,
      ← Finset.sum_sub_distrib, outputMarginal_sub_outputMarginal]
    congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [← sub_mul, hsub_eq x]
  have habs_point : ∀ y : Y,
      finTvDist P Q * |outputMarginal P K y - outputMarginal Q K y| ≤
        ∑ x : X, ∑ x' : X, dp x * dm x' * |K x y - K x' y| := fun y ↦ by
    have h1 : finTvDist P Q * |outputMarginal P K y - outputMarginal Q K y| =
        |finTvDist P Q * (outputMarginal P K y - outputMarginal Q K y)| := by
      rw [abs_mul, abs_of_pos htv_pos]
    rw [h1, hpoint y]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x' _ ↦ ?_)
    rw [abs_mul, abs_of_nonneg (mul_nonneg (hdp_nn x) (hdm_nn x'))]
  have hsum_y :
      finTvDist P Q * finTvDist (outputMarginal P K) (outputMarginal Q K) ≤
        finTvDist P Q * (discreteDobrushinCoeff K * finTvDist P Q) := by
    calc
      finTvDist P Q * finTvDist (outputMarginal P K) (outputMarginal Q K) =
          (1 / 2 : ℝ) * ∑ y : Y,
            finTvDist P Q * |outputMarginal P K y - outputMarginal Q K y| := by
        rw [finTvDist_apply (outputMarginal P K) (outputMarginal Q K),
          mul_left_comm (finTvDist P Q), Finset.mul_sum]
      _ ≤ (1 / 2 : ℝ) * ∑ y : Y, ∑ x : X, ∑ x' : X, dp x * dm x' * |K x y - K x' y| :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ ↦ habs_point y) (by norm_num)
      _ = ∑ x : X, ∑ x' : X, dp x * dm x' * finTvDist (K x) (K x') := by
        rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x' _ ↦ ?_
        simp_rw [finTvDist_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ ∑ x : X, ∑ x' : X, dp x * dm x' * discreteDobrushinCoeff K :=
        Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun x' _ ↦
          mul_le_mul_of_nonneg_left (finTvDist_le_discreteDobrushinCoeff K x x')
            (mul_nonneg (hdp_nn x) (hdm_nn x'))
      _ = ((∑ x : X, dp x) * ∑ x' : X, dm x') * discreteDobrushinCoeff K := by
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
      _ = finTvDist P Q * (discreteDobrushinCoeff K * finTvDist P Q) := by
        rw [hsum_dp, hsum_dm]; ring
  exact le_of_mul_le_mul_left hsum_y htv_pos

/-- **Dobrushin's two-point formula**: on nonempty finite `X`,
`tvContraction K = discreteDobrushinCoeff K`. -/
theorem tvContraction_eq_discreteDobrushinCoeff [Fintype X] [Nonempty X] [Fintype Y]
    (K : X → Y → ℝ) :
    tvContraction K = discreteDobrushinCoeff K := by
  classical
  rw [tvContraction_def, tvContractionOn_def]
  set S : Set ℝ := {r : ℝ | ∃ P ∈ {P : X → ℝ | IsProbDist P}, ∃ Q ∈ {P : X → ℝ | IsProbDist P},
    finTvDist P Q ≠ 0 ∧ r = finTvDist (outputMarginal P K) (outputMarginal Q K) / finTvDist P Q}
  have hle : ∀ r ∈ S, r ≤ discreteDobrushinCoeff K := by
    rintro r ⟨P, hP, Q, hQ, hne, rfl⟩
    rw [div_le_iff₀ (lt_of_le_of_ne (finTvDist_nonneg P Q) (Ne.symm hne))]
    exact finTvDist_outputMarginal_le_discreteDobrushinCoeff_mul K hP hQ
  obtain ⟨x, x', hEq⟩ := exists_eq_discreteDobrushinCoeff K
  rcases eq_or_ne x x' with rfl | hne
  · have h0 : discreteDobrushinCoeff K = 0 := by simpa using hEq
    rcases S.eq_empty_or_nonempty with hemp | hneS
    · rw [hemp, Real.sSup_empty, h0]
    · refine le_antisymm (csSup_le hneS hle) ?_
      obtain ⟨r, hr⟩ := hneS
      have hr0 : 0 ≤ r := by
        rcases hr with ⟨P, _, Q, _, _, rfl⟩
        exact div_nonneg (finTvDist_nonneg _ _) (finTvDist_nonneg _ _)
      exact h0.le.trans (hr0.trans (le_csSup ⟨discreteDobrushinCoeff K, hle⟩ hr))
  · have hmem : discreteDobrushinCoeff K ∈ S := by
      refine ⟨diracDist x, isProbDist_diracDist x, diracDist x', isProbDist_diracDist x', ?_, ?_⟩
      · rw [finTvDist_diracDist_of_ne hne]; exact one_ne_zero
      · rw [outputMarginal_diracDist, outputMarginal_diracDist,
          finTvDist_diracDist_of_ne hne, div_one, hEq]
    exact le_antisymm (csSup_le ⟨discreteDobrushinCoeff K, hmem⟩ hle)
      (le_csSup ⟨discreteDobrushinCoeff K, hle⟩ hmem)

/-- Bridge between `tvContractionOn 𝒮 K` and `InformationTheory.tvContractionCoeff`. -/
theorem tvContractionOn_eq_tvContractionCoeff [Fintype X] [Fintype Y]
    [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {K : X → Y → ℝ} (hK : IsDiscreteMarkovKernel K)
    {𝒮 : Set (X → ℝ)} (h𝒮 : ∀ P ∈ 𝒮, IsProbDist P) :
    tvContractionOn 𝒮 K =
      InformationTheory.tvContractionCoeff (discreteMarkovToKernel hK)
        {μ | ∃ P ∈ 𝒮, ∃ hP : IsProbDist P, μ = hP.toPMF.toMeasure} := by
  rw [tvContractionOn_def, tvContractionCoeff_def]
  set S : Set ℝ := {r : ℝ | ∃ P ∈ 𝒮, ∃ Q ∈ 𝒮, finTvDist P Q ≠ 0 ∧
    r = finTvDist (outputMarginal P K) (outputMarginal Q K) / finTvDist P Q}
  set Mset : Set (Measure X) := {μ | ∃ P ∈ 𝒮, ∃ hP : IsProbDist P, μ = hP.toPMF.toMeasure}
  have hS_nonneg : ∀ r ∈ S, 0 ≤ r := by
    rintro r ⟨P, _, Q, _, _, rfl⟩
    exact div_nonneg (finTvDist_nonneg _ _) (finTvDist_nonneg _ _)
  have hset_eq :
      {r : ℝ | ∃ μ ∈ Mset, ∃ ν ∈ Mset, tvDist μ ν ≠ 0 ∧
        r = tvDist (discreteMarkovToKernel hK ∘ₘ μ) (discreteMarkovToKernel hK ∘ₘ ν) /
          tvDist μ ν} = S := by
    ext r; refine ⟨?_, ?_⟩
    · rintro ⟨μ, ⟨P, hP_mem, hP, rfl⟩, ν, ⟨Q, hQ_mem, hQ, rfl⟩, hne, rfl⟩
      have htv : tvDist hP.toPMF.toMeasure hQ.toPMF.toMeasure = 2 * finTvDist P Q := by
        rw [PMF.tvDist_toMeasure_eq_two_mul_finTvDist, hP.toProbDist_toPMF, hQ.toProbDist_toPMF]
      have htv_out :
          tvDist (discreteMarkovToKernel hK ∘ₘ hP.toPMF.toMeasure)
              (discreteMarkovToKernel hK ∘ₘ hQ.toPMF.toMeasure) =
            2 * finTvDist (outputMarginal P K) (outputMarginal Q K) := by
        rw [discreteMarkovToKernel_comp_toMeasure hK hP,
          discreteMarkovToKernel_comp_toMeasure hK hQ,
          PMF.tvDist_toMeasure_eq_two_mul_finTvDist,
          (isProbDist_outputMarginal hP hK).toProbDist_toPMF,
          (isProbDist_outputMarginal hQ hK).toProbDist_toPMF]
      rw [htv] at hne; rw [htv, htv_out, mul_div_mul_left _ _ two_ne_zero]
      exact ⟨P, hP_mem, Q, hQ_mem, right_ne_zero_of_mul hne, rfl⟩
    · rintro ⟨P, hP_mem, Q, hQ_mem, hne, rfl⟩
      have hP := h𝒮 P hP_mem; have hQ := h𝒮 Q hQ_mem
      have htv : tvDist hP.toPMF.toMeasure hQ.toPMF.toMeasure = 2 * finTvDist P Q := by
        rw [PMF.tvDist_toMeasure_eq_two_mul_finTvDist, hP.toProbDist_toPMF, hQ.toProbDist_toPMF]
      have htv_out :
          tvDist (discreteMarkovToKernel hK ∘ₘ hP.toPMF.toMeasure)
              (discreteMarkovToKernel hK ∘ₘ hQ.toPMF.toMeasure) =
            2 * finTvDist (outputMarginal P K) (outputMarginal Q K) := by
        rw [discreteMarkovToKernel_comp_toMeasure hK hP,
          discreteMarkovToKernel_comp_toMeasure hK hQ,
          PMF.tvDist_toMeasure_eq_two_mul_finTvDist,
          (isProbDist_outputMarginal hP hK).toProbDist_toPMF,
          (isProbDist_outputMarginal hQ hK).toProbDist_toPMF]
      refine ⟨hP.toPMF.toMeasure, ⟨P, hP_mem, hP, rfl⟩,
        hQ.toPMF.toMeasure, ⟨Q, hQ_mem, hQ, rfl⟩, ?_, ?_⟩
      · rw [htv]; exact mul_ne_zero two_ne_zero hne
      · rw [htv, htv_out, mul_div_mul_left _ _ two_ne_zero]
  rw [hset_eq]
  have hbdd_S : BddAbove S := by
    refine ⟨1, ?_⟩
    rintro r ⟨P, hP_mem, Q, hQ_mem, hne, rfl⟩
    have hP := h𝒮 P hP_mem; have hQ := h𝒮 Q hQ_mem
    have htv_pos : 0 < finTvDist P Q := lt_of_le_of_ne (finTvDist_nonneg P Q) (Ne.symm hne)
    rw [div_le_one htv_pos]
    calc finTvDist (outputMarginal P K) (outputMarginal Q K) ≤
          discreteDobrushinCoeff K * finTvDist P Q :=
        finTvDist_outputMarginal_le_discreteDobrushinCoeff_mul K hP hQ
      _ ≤ 1 * finTvDist P Q :=
        mul_le_mul_of_nonneg_right (discreteDobrushinCoeff_le_one hK) htv_pos.le
      _ = finTvDist P Q := one_mul _
  rcases S.eq_empty_or_nonempty with hemp | hneS
  · simp [hemp]
  · refine le_antisymm ?_ ?_
    · exact csSup_le hneS fun r hr ↦ le_csSup (hbdd_S.insert 0) (Set.mem_insert_of_mem 0 hr)
    · refine csSup_le (Set.insert_nonempty 0 S) ?_
      rintro r (rfl | hr)
      · obtain ⟨r₀, hr₀⟩ := hneS
        exact (hS_nonneg r₀ hr₀).trans (le_csSup hbdd_S hr₀)
      · exact le_csSup hbdd_S hr

/-- Unrestricted total variation contraction equals `InformationTheory.tvContractionCoeff`
over all probability measures on `X`. -/
theorem tvContraction_eq_tvContractionCoeff [Fintype X] [Fintype Y]
    [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {K : X → Y → ℝ} (hK : IsDiscreteMarkovKernel K) :
    tvContraction K =
      InformationTheory.tvContractionCoeff (discreteMarkovToKernel hK)
        {μ | IsProbabilityMeasure μ} := by
  have hset :
      {μ : Measure X | ∃ P ∈ {P : X → ℝ | IsProbDist P}, ∃ hP : IsProbDist P,
          μ = hP.toPMF.toMeasure} = {μ : Measure X | IsProbabilityMeasure μ} := by
    ext μ; refine ⟨?_, ?_⟩
    · rintro ⟨P, _, hP, rfl⟩; infer_instance
    · intro hμ
      have : IsProbabilityMeasure μ := hμ
      exact ⟨μ.toPMF.toProbDist, μ.toPMF.isProbDist_toProbDist, μ.toPMF.isProbDist_toProbDist,
        by rw [PMF.toPMF_toProbDist, μ.toPMF_toMeasure]⟩
  rw [tvContraction_def, tvContractionOn_eq_tvContractionCoeff hK (fun _ h ↦ h), hset]

private lemma discreteFDiv_nonneg_of_tendsto [Fintype X]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    {P Q : X → ℝ} (hP : IsProbDist P) (hQ : IsProbDist Q) (hPQ : ∀ x : X, Q x = 0 → P x = 0) :
    0 ≤ discreteFDiv f P Q := by
  let a := fDivSubgrad f
  have ha : ∀ t > 0, a * (t - 1) ≤ f t := fun t ht ↦ fDivSubgrad_spec hf hf1 ht
  have hf0_nn : 0 ≤ f 0 - a * (0 - 1) := by
    have hle : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ f t - a * (t - 1) := by
      filter_upwards [self_mem_nhdsWithin] with t ht using sub_nonneg.mpr (ha t ht)
    have htend_lin : Tendsto (fun t : ℝ ↦ a * (t - 1)) (𝓝[>] 0) (𝓝 (a * ((0 : ℝ) - 1))) :=
      ((continuous_const.mul (continuous_id.sub continuous_const)).continuousAt (x := 0)).tendsto
        |>.mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto (hcont0.sub htend_lin) hle
  have hshift_nonneg : ∀ t ≥ 0, 0 ≤ f t - a * (t - 1) := fun t ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · exact hf0_nn
    · exact sub_nonneg.mpr (ha t ht_pos)
  have hdiff : ∑ x : X with 0 < Q x, (P x - Q x) = 0 := by
    have hsum_P : ∑ x : X with 0 < Q x, P x = 1 := by
      rw [← hP.sum_eq_one,
        ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : X ↦ 0 < Q x)]
      have hP0 : ∑ x ∈ Finset.univ.filter (fun x : X ↦ ¬ 0 < Q x), P x = 0 :=
        Finset.sum_eq_zero fun x hx ↦
          hPQ x (le_antisymm (not_lt.mp (Finset.mem_filter.mp hx).2) (hQ.nonneg x))
      linarith
    have hsum_Q : ∑ x : X with 0 < Q x, Q x = 1 := by
      rw [← hQ.sum_eq_one,
        ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : X ↦ 0 < Q x)]
      have hQ0 : ∑ x ∈ Finset.univ.filter (fun x : X ↦ ¬ 0 < Q x), Q x = 0 :=
        Finset.sum_eq_zero fun x hx ↦
          le_antisymm (not_lt.mp (Finset.mem_filter.mp hx).2) (hQ.nonneg x)
      linarith
    rw [Finset.sum_sub_distrib, hsum_P, hsum_Q, sub_self]
  have hid : ∑ x : X with 0 < Q x, Q x * (f (P x / Q x) - a * (P x / Q x - 1)) =
      discreteFDiv f P Q - a * ∑ x : X with 0 < Q x, (P x - Q x) := by
    rw [discreteFDiv_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hx_ne : Q x ≠ 0 := (Finset.mem_filter.mp hx).2.ne'
    field_simp [hx_ne]
  have hnonneg : 0 ≤ ∑ x : X with 0 < Q x, Q x * (f (P x / Q x) - a * (P x / Q x - 1)) :=
    Finset.sum_nonneg fun x hx ↦ mul_nonneg (Finset.mem_filter.mp hx).2.le
      (hshift_nonneg _ (div_nonneg (hP.nonneg x) (Finset.mem_filter.mp hx).2.le))
  rw [hdiff, mul_zero, sub_zero] at hid
  linarith [hid, hnonneg]

private lemma outputMarginal_absCont_of_kernel [Fintype X] {K : X → Y → ℝ}
    (hK_nn : ∀ x y, 0 ≤ K x y) {P Q : X → ℝ} (hQ_nn : ∀ x, 0 ≤ Q x)
    (hPQ : ∀ x : X, Q x = 0 → P x = 0) :
    ∀ y : Y, outputMarginal Q K y = 0 → outputMarginal P K y = 0 := fun y hy ↦ by
  rw [outputMarginal_apply] at hy ⊢
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  have hterm : Q x * K x y = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦ mul_nonneg (hQ_nn z) (hK_nn z y)).mp
      hy x (Finset.mem_univ x)
  rcases mul_eq_zero.mp hterm with hQx | hKxy
  · rw [hPQ x hQx, zero_mul]
  · rw [hKxy, mul_zero]

/-- Bridge between `ENNReal.ofReal (fDivContractionOn f 𝒮 K)` and
`InformationTheory.fDivContractionCoeff`. -/
theorem ofReal_fDivContractionOn_eq_fDivContractionCoeff [Fintype X] [Fintype Y]
    [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    {K : X → Y → ℝ} (hK : IsDiscreteMarkovKernel K)
    {𝒮 : Set (X → ℝ)} (h𝒮 : ∀ P ∈ 𝒮, IsProbDist P) :
    ENNReal.ofReal (fDivContractionOn f 𝒮 K) =
      InformationTheory.fDivContractionCoeff f (discreteMarkovToKernel hK)
        {μ | ∃ P ∈ 𝒮, ∃ hP : IsProbDist P, μ = hP.toPMF.toMeasure} := by
  rw [fDivContractionOn_def, fDivContractionCoeff_def]
  set S : Set ℝ := {r : ℝ | ∃ P ∈ 𝒮, ∃ Q ∈ 𝒮, (∀ x : X, Q x = 0 → P x = 0) ∧
    discreteFDiv f P Q ≠ 0 ∧
    r = discreteFDiv f (outputMarginal P K) (outputMarginal Q K) / discreteFDiv f P Q}
  set Mset : Set (Measure X) := {μ | ∃ P ∈ 𝒮, ∃ hP : IsProbDist P, μ = hP.toPMF.toMeasure}
  have hMset_prob : ∀ μ ∈ Mset, IsProbabilityMeasure μ := by
    rintro μ ⟨P, _, hP, rfl⟩; infer_instance
  have hterm_eq : ∀ {P Q : X → ℝ} (hP : IsProbDist P) (hQ : IsProbDist Q)
      (hPQ : ∀ x : X, Q x = 0 → P x = 0) (hne : discreteFDiv f P Q ≠ 0),
      ENNReal.ofReal
          (discreteFDiv f (outputMarginal P K) (outputMarginal Q K) / discreteFDiv f P Q) =
        InformationTheory.fDiv f (discreteMarkovToKernel hK ∘ₘ hP.toPMF.toMeasure)
          (discreteMarkovToKernel hK ∘ₘ hQ.toPMF.toMeasure) /
          InformationTheory.fDiv f hP.toPMF.toMeasure hQ.toPMF.toMeasure := by
    intro P Q hP hQ hPQ hne
    have hPQ_out := outputMarginal_absCont_of_kernel hK.nonneg hQ.nonneg hPQ
    have hKP := isProbDist_outputMarginal hP hK
    have hKQ := isProbDist_outputMarginal hQ hK
    have hnum_nn : 0 ≤ discreteFDiv f (outputMarginal P K) (outputMarginal Q K) :=
      discreteFDiv_nonneg_of_tendsto hf hf1 hcont0 hKP hKQ hPQ_out
    have hden_pos : 0 < discreteFDiv f P Q :=
      lt_of_le_of_ne (discreteFDiv_nonneg_of_tendsto hf hf1 hcont0 hP hQ hPQ) (Ne.symm hne)
    rw [discreteMarkovToKernel_comp_toMeasure hK hP, discreteMarkovToKernel_comp_toMeasure hK hQ,
      fDiv_toPMF_toMeasure_eq_ofReal_discreteFDiv hf hf1 hcont0 hKP hKQ hPQ_out,
      fDiv_toPMF_toMeasure_eq_ofReal_discreteFDiv hf hf1 hcont0 hP hQ hPQ,
      div_eq_mul_inv, ENNReal.ofReal_mul hnum_nn, ENNReal.ofReal_inv_of_pos hden_pos,
      div_eq_mul_inv]
  have hbdd_S : BddAbove S := by
    refine ⟨1, ?_⟩
    rintro r ⟨P, hP_mem, Q, hQ_mem, hPQ, hne, rfl⟩
    have hP := h𝒮 P hP_mem; have hQ := h𝒮 Q hQ_mem
    have hPQ_out := outputMarginal_absCont_of_kernel hK.nonneg hQ.nonneg hPQ
    have hKP := isProbDist_outputMarginal hP hK
    have hKQ := isProbDist_outputMarginal hQ hK
    have hden_pos : 0 < discreteFDiv f P Q :=
      lt_of_le_of_ne (discreteFDiv_nonneg_of_tendsto hf hf1 hcont0 hP hQ hPQ) (Ne.symm hne)
    have hd_out := fDiv_toPMF_toMeasure_eq_ofReal_discreteFDiv hf hf1 hcont0 hKP hKQ hPQ_out
    have hd_in := fDiv_toPMF_toMeasure_eq_ofReal_discreteFDiv hf hf1 hcont0 hP hQ hPQ
    have hdpi : InformationTheory.fDiv f (discreteMarkovToKernel hK ∘ₘ hP.toPMF.toMeasure)
        (discreteMarkovToKernel hK ∘ₘ hQ.toPMF.toMeasure) ≤
        InformationTheory.fDiv f hP.toPMF.toMeasure hQ.toPMF.toMeasure :=
      fDiv_comp_right_le hf hf1 hP.toPMF.toMeasure hQ.toPMF.toMeasure (discreteMarkovToKernel hK)
    rw [discreteMarkovToKernel_comp_toMeasure hK hP, discreteMarkovToKernel_comp_toMeasure hK hQ,
      hd_out, hd_in, ENNReal.ofReal_le_ofReal_iff hden_pos.le] at hdpi
    exact (div_le_one hden_pos).mpr hdpi
  have hne_top :
      (⨆ P : {P : Measure X // P ∈ Mset}, ⨆ Q : {Q : Measure X // Q ∈ Mset ∧
        InformationTheory.fDiv f P.1 Q ≠ 0},
          InformationTheory.fDiv f (discreteMarkovToKernel hK ∘ₘ P.1)
              (discreteMarkovToKernel hK ∘ₘ Q.1) /
            InformationTheory.fDiv f P.1 Q) ≠ ⊤ := by
    rw [← fDivContractionCoeff_def]
    exact ne_top_of_le_ne_top ENNReal.one_ne_top (fDivContractionCoeff_le_one hf hf1 _ hMset_prob)
  refine le_antisymm ?_ ?_
  · rcases S.eq_empty_or_nonempty with hemp | hneS
    · simp [hemp]
    · rw [ENNReal.ofReal_le_iff_le_toReal hne_top]
      refine csSup_le hneS ?_
      rintro r ⟨P, hP_mem, Q, hQ_mem, hPQ, hne, rfl⟩
      have hP := h𝒮 P hP_mem; have hQ := h𝒮 Q hQ_mem
      have hf_ne : InformationTheory.fDiv f hP.toPMF.toMeasure hQ.toPMF.toMeasure ≠ 0 := by
        have hden_pos : 0 < discreteFDiv f P Q :=
          lt_of_le_of_ne (discreteFDiv_nonneg_of_tendsto hf hf1 hcont0 hP hQ hPQ) (Ne.symm hne)
        rw [fDiv_toPMF_toMeasure_eq_ofReal_discreteFDiv hf hf1 hcont0 hP hQ hPQ]
        exact (ENNReal.ofReal_pos.mpr hden_pos).ne'
      rw [← ENNReal.ofReal_le_iff_le_toReal hne_top, hterm_eq hP hQ hPQ hne]
      exact le_iSup_of_le ⟨hP.toPMF.toMeasure, ⟨P, hP_mem, hP, rfl⟩⟩
        (le_iSup_of_le ⟨hQ.toPMF.toMeasure, ⟨⟨Q, hQ_mem, hQ, rfl⟩, hf_ne⟩⟩ le_rfl)
  · refine iSup_le fun ⟨μ, P, hP_mem, hP, hμ⟩ ↦ iSup_le fun ⟨ν, ⟨Q, hQ_mem, hQ, hν⟩, hf_ne⟩ ↦ ?_
    subst hμ hν
    dsimp only at hf_ne ⊢
    by_cases hPQ : ∀ x : X, Q x = 0 → P x = 0
    · have hne : discreteFDiv f P Q ≠ 0 := by
        intro hz
        apply hf_ne
        rw [fDiv_toPMF_toMeasure_eq_ofReal_discreteFDiv hf hf1 hcont0 hP hQ hPQ, hz,
          ENNReal.ofReal_zero]
      rw [← hterm_eq hP hQ hPQ hne]
      exact ENNReal.ofReal_le_ofReal (le_csSup hbdd_S ⟨P, hP_mem, Q, hQ_mem, hPQ, hne, rfl⟩)
    · push Not at hPQ
      obtain ⟨x, hQx0, hPx0⟩ := hPQ
      have hnot_ac : ¬ (hP.toPMF.toMeasure ≪ hQ.toPMF.toMeasure) := by
        intro hac
        have hμ0 : hP.toPMF.toMeasure {x} = 0 := by
          apply hac; simp [hQ.toMeasure_toPMF_singleton x, hQx0]
        rw [hP.toMeasure_toPMF_singleton x] at hμ0
        have hPx_pos : 0 < P x := lt_of_le_of_ne (hP.nonneg x) (Ne.symm hPx0)
        exact (ENNReal.ofReal_pos.mpr hPx_pos).ne' hμ0
      rw [fDiv_of_not_ac f hnot_ac, ENNReal.div_top]
      exact zero_le

/-- Unrestricted `fDivContraction` equals `InformationTheory.fDivContractionCoeff` over all
probability measures on `X`. -/
theorem ofReal_fDivContraction_eq_fDivContractionCoeff [Fintype X] [Fintype Y]
    [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    {K : X → Y → ℝ} (hK : IsDiscreteMarkovKernel K) :
    ENNReal.ofReal (fDivContraction f K) =
      InformationTheory.fDivContractionCoeff f (discreteMarkovToKernel hK)
        {μ | IsProbabilityMeasure μ} := by
  have hset :
      {μ : Measure X | ∃ P ∈ {P : X → ℝ | IsProbDist P}, ∃ hP : IsProbDist P,
          μ = hP.toPMF.toMeasure} = {μ : Measure X | IsProbabilityMeasure μ} := by
    ext μ; refine ⟨?_, ?_⟩
    · rintro ⟨P, _, hP, rfl⟩; infer_instance
    · intro hμ
      have : IsProbabilityMeasure μ := hμ
      exact ⟨μ.toPMF.toProbDist, μ.toPMF.isProbDist_toProbDist, μ.toPMF.isProbDist_toProbDist,
        by rw [PMF.toPMF_toProbDist, μ.toPMF_toMeasure]⟩
  rw [fDivContraction_def, ofReal_fDivContractionOn_eq_fDivContractionCoeff hf hf1 hcont0 hK
    (fun _ h ↦ h), hset]

end ContractionAndDobrushin

/-! ### 5. Le Cam's Two-Point Minimax Lower Bound -/

section LeCamMinimax

/-- **Discrete Le Cam two-point inequality**: for any family of probability
distributions `P : Θ → Y → ℝ`, any nonnegative loss `l : Θ → Θ → ℝ` satisfying the triangle
inequality `l θ₀ θ₁ ≤ l t θ₀ + l t θ₁`, and any estimator `θhat : Y → Θ`,
`(l θ₀ θ₁ / 2) * (1 - finTvDist (P θ₀) (P θ₁)) ≤ max (R(θhat, θ₀)) (R(θhat, θ₁))`. -/
theorem finLeCamTwoPoint {Θ Y : Type*} [Fintype Y]
    (P : Θ → Y → ℝ) (hP : ∀ θ : Θ, IsProbDist (P θ))
    (l : Θ → Θ → ℝ) (hl_nn : ∀ a b : Θ, 0 ≤ l a b)
    (hl_tri : ∀ t a b : Θ, l a b ≤ l t a + l t b)
    (θ₀ θ₁ : Θ) (θhat : Y → Θ) :
    (l θ₀ θ₁ / 2) * (1 - finTvDist (P θ₀) (P θ₁)) ≤
      max (∑ y : Y, P θ₀ y * l (θhat y) θ₀) (∑ y : Y, P θ₁ y * l (θhat y) θ₁) := by
  have hmin_le : ∀ y : Y,
      min (P θ₀ y) (P θ₁ y) * l θ₀ θ₁ ≤
        P θ₀ y * l (θhat y) θ₀ + P θ₁ y * l (θhat y) θ₁ := fun y ↦ by
    have hm_nn : 0 ≤ min (P θ₀ y) (P θ₁ y) := le_min ((hP θ₀).nonneg y) ((hP θ₁).nonneg y)
    calc min (P θ₀ y) (P θ₁ y) * l θ₀ θ₁
        ≤ min (P θ₀ y) (P θ₁ y) * (l (θhat y) θ₀ + l (θhat y) θ₁) :=
          mul_le_mul_of_nonneg_left (hl_tri (θhat y) θ₀ θ₁) hm_nn
      _ = min (P θ₀ y) (P θ₁ y) * l (θhat y) θ₀ + min (P θ₀ y) (P θ₁ y) * l (θhat y) θ₁ :=
          mul_add _ _ _
      _ ≤ P θ₀ y * l (θhat y) θ₀ + P θ₁ y * l (θhat y) θ₁ :=
          add_le_add
            (mul_le_mul_of_nonneg_right (min_le_left _ _) (hl_nn _ _))
            (mul_le_mul_of_nonneg_right (min_le_right _ _) (hl_nn _ _))
  have hsum := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) ↦ hmin_le y
  rw [← Finset.sum_mul, Finset.sum_add_distrib,
    sum_min_eq_one_sub_finTvDist (hP θ₀) (hP θ₁)] at hsum
  linarith [le_max_left (∑ y : Y, P θ₀ y * l (θhat y) θ₀) (∑ y : Y, P θ₁ y * l (θhat y) θ₁),
    le_max_right (∑ y : Y, P θ₀ y * l (θhat y) θ₀) (∑ y : Y, P θ₁ y * l (θhat y) θ₁)]

private lemma two_mul_one_sub_half_tvDist {Y : Type*} [MeasurableSpace Y]
    (Q₀ Q₁ : Measure Y) [IsProbabilityMeasure Q₀] [IsProbabilityMeasure Q₁] :
    ENNReal.ofReal (1 - tvDist Q₀ Q₁ / 2) ≤ (Q₀ ⊓ Q₁) Set.univ := by
  have : IsFiniteMeasure (Q₀ ⊓ Q₁) := isFiniteMeasure_of_le Q₀ inf_le_left
  have htv := tvDist_eq_two_mul_real_univ_sub_inf_real_univ
    (by simp : Q₀ Set.univ = Q₁ Set.univ)
  rw [probReal_univ] at htv
  have heq : 1 - tvDist Q₀ Q₁ / 2 = (Q₀ ⊓ Q₁).real Set.univ := by linarith
  rw [heq, ofReal_measureReal (measure_ne_top (Q₀ ⊓ Q₁) Set.univ)]

/-- **Measure-theoretic Le Cam two-point minimax lower bound**: for any
observation Markov kernel `P : Kernel Θ X`, any nonnegative measurable loss `l : Θ → Θ → ℝ`
satisfying `l θ₀ θ₁ ≤ l t θ₀ + l t θ₁`, and any `θ₀ θ₁ : Θ`,
`ENNReal.ofReal ((l θ₀ θ₁ / 2) * (1 - tvDist (P θ₀) (P θ₁) / 2)) ≤ minimaxRisk ℓ P`
where `ℓ θ t := ENNReal.ofReal (l t θ)`. -/
theorem le_cam_minimaxRisk_triangle_tv_lower_bound {Θ X : Type*}
    [MeasurableSpace Θ] [MeasurableSpace X]
    (P : Kernel Θ X) [IsMarkovKernel P]
    (l : Θ → Θ → ℝ) (hl_nn : ∀ a b : Θ, 0 ≤ l a b)
    (hl_tri : ∀ t a b : Θ, l a b ≤ l t a + l t b) (θ₀ θ₁ : Θ)
    (hl_meas : Measurable fun t ↦ l t θ₀) :
    ENNReal.ofReal ((l θ₀ θ₁ / 2) * (1 - tvDist (P θ₀) (P θ₁) / 2)) ≤
      ProbabilityTheory.minimaxRisk (fun θ t ↦ ENNReal.ofReal (l t θ)) P := by
  set ℓ : Θ → Θ → ℝ≥0∞ := fun θ t ↦ ENNReal.ofReal (l t θ)
  rw [ProbabilityTheory.minimaxRisk_eq_iInf_iSup_estimatorRisk, le_iInf₂_iff]
  intro κ hκ
  set Q₀ := (κ ∘ₖ P) θ₀; set Q₁ := (κ ∘ₖ P) θ₁
  have htv_comp : tvDist Q₀ Q₁ ≤ tvDist (P θ₀) (P θ₁) := by
    change tvDist (κ ∘ₘ P θ₀) (κ ∘ₘ P θ₁) ≤ tvDist (P θ₀) (P θ₁)
    exact tvDist_comp_le κ (by simp)
  have hsum_risk :
      ENNReal.ofReal (l θ₀ θ₁ * (1 - tvDist (P θ₀) (P θ₁) / 2)) ≤
        estimatorRisk ℓ P κ θ₀ + estimatorRisk ℓ P κ θ₁ := by
    have htri_enn : ∀ t : Θ, ENNReal.ofReal (l θ₀ θ₁) ≤ ℓ θ₀ t + ℓ θ₁ t := fun t ↦ by
      dsimp [ℓ]; rw [← ENNReal.ofReal_add (hl_nn t θ₀) (hl_nn t θ₁)]
      exact ENNReal.ofReal_le_ofReal (hl_tri t θ₀ θ₁)
    have hint_tri :
        ENNReal.ofReal (l θ₀ θ₁) * (Q₀ ⊓ Q₁) Set.univ ≤
          (∫⁻ t, ℓ θ₀ t ∂(Q₀ ⊓ Q₁)) + ∫⁻ t, ℓ θ₁ t ∂(Q₀ ⊓ Q₁) := by
      rw [← lintegral_const, ← lintegral_add_left (Measurable.ennreal_ofReal hl_meas)]
      exact lintegral_mono htri_enn
    have hinf_le :
        (∫⁻ t, ℓ θ₀ t ∂(Q₀ ⊓ Q₁)) + ∫⁻ t, ℓ θ₁ t ∂(Q₀ ⊓ Q₁) ≤
          estimatorRisk ℓ P κ θ₀ + estimatorRisk ℓ P κ θ₁ := by
      rw [estimatorRisk_def, estimatorRisk_def]
      exact add_le_add (lintegral_mono' inf_le_left le_rfl) (lintegral_mono' inf_le_right le_rfl)
    calc ENNReal.ofReal (l θ₀ θ₁ * (1 - tvDist (P θ₀) (P θ₁) / 2))
        = ENNReal.ofReal (l θ₀ θ₁) * ENNReal.ofReal (1 - tvDist (P θ₀) (P θ₁) / 2) :=
          ENNReal.ofReal_mul (hl_nn θ₀ θ₁)
      _ ≤ ENNReal.ofReal (l θ₀ θ₁) * ENNReal.ofReal (1 - tvDist Q₀ Q₁ / 2) :=
          mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (by linarith)) zero_le
      _ ≤ ENNReal.ofReal (l θ₀ θ₁) * (Q₀ ⊓ Q₁) Set.univ :=
          mul_le_mul_of_nonneg_left (two_mul_one_sub_half_tvDist Q₀ Q₁) zero_le
      _ ≤ estimatorRisk ℓ P κ θ₀ + estimatorRisk ℓ P κ θ₁ := hint_tri.trans hinf_le
  have h2_mul :
      (2 : ℝ≥0∞) * ENNReal.ofReal ((l θ₀ θ₁ / 2) * (1 - tvDist (P θ₀) (P θ₁) / 2)) ≤
        2 * ⨆ θ : Θ, estimatorRisk ℓ P κ θ := by
    calc (2 : ℝ≥0∞) * ENNReal.ofReal ((l θ₀ θ₁ / 2) * (1 - tvDist (P θ₀) (P θ₁) / 2))
        = ENNReal.ofReal 2 * ENNReal.ofReal ((l θ₀ θ₁ / 2) * (1 - tvDist (P θ₀) (P θ₁) / 2)) := by
          rw [ENNReal.ofReal_ofNat]
      _ = ENNReal.ofReal (2 * ((l θ₀ θ₁ / 2) * (1 - tvDist (P θ₀) (P θ₁) / 2))) :=
          (ENNReal.ofReal_mul zero_le_two).symm
      _ = ENNReal.ofReal (l θ₀ θ₁ * (1 - tvDist (P θ₀) (P θ₁) / 2)) := by
          congr 1; ring
      _ ≤ estimatorRisk ℓ P κ θ₀ + estimatorRisk ℓ P κ θ₁ := hsum_risk
      _ ≤ (⨆ θ : Θ, estimatorRisk ℓ P κ θ) + (⨆ θ : Θ, estimatorRisk ℓ P κ θ) :=
          add_le_add (le_iSup _ θ₀) (le_iSup _ θ₁)
      _ = 2 * ⨆ θ : Θ, estimatorRisk ℓ P κ θ := (two_mul _).symm
  exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 h2_mul

end LeCamMinimax

end Papers.arxiv_2601_09498
