module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergely Flamich, Spencer Hill, "Singular
   Relative Entropy Coding with Bits-Back Rejection Sampling", arXiv:2604.06055 (v1),
   https://arxiv.org/abs/2604.06055. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.Entropy.SourceCoding
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import TauCeti.InformationTheory.KullbackLeibler.ChainRule

import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Core Definitions for Singular Relative Entropy Coding with BBRS

This module gathers the shared paper-specific definitions for the formalization of Gergely Flamich
and Spencer Hill, *Singular Relative Entropy Coding with Bits-Back Rejection Sampling*
(`arXiv:2604.06055v1`), built directly on canonical `Mathlib`, `TauCeti`, and `PaperLib`
carriers (`InformationTheory.mutualInfo`, `InformationTheory.shannonEntropy`,
`InformationTheory.pmfEntropyBase`, `InformationTheory.IsPrefixFree`, `MeasureTheory.Measure`,
`ProbabilityTheory.Kernel`, and `PMF`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2604_06055.binaryLog`: base-2 logarithm $\log_2 x$ and its basic calculus.
- `Papers.arxiv_2604_06055.mutualInfoBits`, `Papers.arxiv_2604_06055.channelMutualInfoBits`,
  `Papers.arxiv_2604_06055.shannonEntropyBits`: base-2 mutual information and discrete Shannon
  entropy built directly on `InformationTheory.mutualInfo` and `InformationTheory.shannonEntropy`.
- `Papers.arxiv_2604_06055.piSplitEquiv`, `Papers.arxiv_2604_06055.iidProductJoint`: $n$-fold
  i.i.d. product channel law $(X^n, Y^n)$.
- `Papers.arxiv_2604_06055.StochasticCode`, `Papers.arxiv_2604_06055.StochasticCode.simLaw`,
  `Papers.arxiv_2604_06055.StochasticCode.IsExactForKernel`,
  `Papers.arxiv_2604_06055.StochasticCode.expectedLength`: stochastic codes with common
  randomness (Section I, lines 64–76).
- `Papers.arxiv_2604_06055.logRedundancySeq`,
  `Papers.arxiv_2604_06055.asymptoticLogRedundancy`: asymptotic logarithmic redundancy
  (Section I, eq. (5), line 103).
- `Papers.arxiv_2604_06055.IsSingularChannelWith`, `Papers.arxiv_2604_06055.IsSingularChannel`,
  `Papers.arxiv_2604_06055.IsSingularJointMeasureWith`,
  `Papers.arxiv_2604_06055.IsSingularJointMeasure`,
  `Papers.arxiv_2604_06055.IsSingularPMFChannelWith`,
  `Papers.arxiv_2604_06055.IsSingularPMFChannel`: channel singularity definitions (Section II-A,
  Definition 1, lines 157–164).
- `Papers.arxiv_2604_06055.deltaQuantizer`, `Papers.arxiv_2604_06055.bbrsUpperBoundGamma`,
  `Papers.arxiv_2604_06055.bbrsUpperBound`: the $\Delta$-fine quantizer and BBRS rejection
  envelopes (Section III, lines 326–339).
- `Papers.arxiv_2604_06055.StreamCode`, `Papers.arxiv_2604_06055.InvertibleStreamCode`:
  LIFO stream codes and invertible samplers (Section II-D, lines 255–275).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory Set Filter

namespace Papers.arxiv_2604_06055

/-! ### Base-2 logarithm and algebraic calculus -/

/-- Base-2 logarithm $\log_2 x$, corresponding to $\log x$ in the paper's notation
(Section I-A, line 140). -/
def binaryLog (x : ℝ) : ℝ := Real.logb 2 x

/-- Definitional unfolding of `binaryLog` as `Real.logb 2 x`. -/
lemma binaryLog_def (x : ℝ) : binaryLog x = Real.logb 2 x := rfl

/-- Representation of `binaryLog x` as `Real.log x / Real.log 2`. -/
lemma binaryLog_eq_log_div_log_two (x : ℝ) : binaryLog x = Real.log x / Real.log 2 := by
  rw [binaryLog_def, Real.logb]

private lemma one_lt_two_real : (1 : ℝ) < 2 := by norm_num
private lemma two_pos_real : (0 : ℝ) < 2 := by norm_num
private lemma two_ne_one_real : (2 : ℝ) ≠ 1 := by norm_num
private lemma log_two_pos : 0 < Real.log 2 := Real.log_pos one_lt_two_real
private lemma log_two_ne_zero : Real.log 2 ≠ 0 := log_two_pos.ne'

/-- At zero, `binaryLog 0 = 0`. -/
@[simp, grind =]
lemma binaryLog_zero : binaryLog 0 = 0 := by simp [binaryLog]

/-- At one, `binaryLog 1 = 0`. -/
@[simp, grind =]
lemma binaryLog_one : binaryLog 1 = 0 := by simp [binaryLog]

/-- At two, `binaryLog 2 = 1`. -/
@[simp, grind =]
lemma binaryLog_two : binaryLog 2 = 1 := by
  rw [binaryLog_def, Real.logb_self_eq_one one_lt_two_real]

/-- Base-2 logarithm of a real power of two: $\log_2(2^y) = y$. -/
@[simp, grind =]
lemma binaryLog_rpow_two (y : ℝ) : binaryLog ((2 : ℝ) ^ y) = y := by
  rw [binaryLog_def]; exact Real.logb_rpow two_pos_real two_ne_one_real

/-- Base-2 logarithm of a natural power of two: $\log_2(2^n) = n$. -/
@[simp, grind =]
lemma binaryLog_pow_two (n : ℕ) : binaryLog ((2 : ℝ) ^ n) = n := by
  rw [← Real.rpow_natCast, binaryLog_rpow_two]

/-- Base-2 logarithm of an integer power of two: $\log_2(2^z) = z$. -/
@[simp, grind =]
lemma binaryLog_zpow_two (z : ℤ) : binaryLog ((2 : ℝ) ^ z) = z := by
  rw [← Real.rpow_intCast, binaryLog_rpow_two]

/-- Exponential inverse of `binaryLog` on $(0, \infty)$: $2^{\log_2 x} = x$. -/
@[simp, grind =]
lemma rpow_two_binaryLog {x : ℝ} (hx : 0 < x) : (2 : ℝ) ^ binaryLog x = x := by
  rw [binaryLog_def]; exact Real.rpow_logb two_pos_real two_ne_one_real hx

/-- Base-2 logarithm of a product of nonzero reals. -/
lemma binaryLog_mul {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    binaryLog (x * y) = binaryLog x + binaryLog y := by
  rw [binaryLog_def, binaryLog_def, binaryLog_def]; exact Real.logb_mul hx hy

/-- Base-2 logarithm of a quotient of nonzero reals. -/
lemma binaryLog_div {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    binaryLog (x / y) = binaryLog x - binaryLog y := by
  rw [binaryLog_def, binaryLog_def, binaryLog_def]; exact Real.logb_div hx hy

/-- Base-2 logarithm of an inverse. -/
@[simp, grind =]
lemma binaryLog_inv (x : ℝ) : binaryLog x⁻¹ = -binaryLog x := by
  rw [binaryLog_def, binaryLog_def]; exact Real.logb_inv 2 x

/-- Base-2 logarithm of `Real.exp x`: $\log_2(e^x) = x \log_2 e$. -/
lemma binaryLog_exp (x : ℝ) : binaryLog (Real.exp x) = x * binaryLog (Real.exp 1) := by
  simp only [binaryLog_eq_log_div_log_two, Real.log_exp]; ring

/-- Base-2 logarithm is nonnegative on $[1, \infty)$. -/
lemma binaryLog_nonneg {x : ℝ} (hx : 1 ≤ x) : 0 ≤ binaryLog x := by
  rw [binaryLog_def]; exact Real.logb_nonneg one_lt_two_real hx

/-- Base-2 logarithm is strictly positive on $(1, \infty)$. -/
lemma binaryLog_pos {x : ℝ} (hx : 1 < x) : 0 < binaryLog x := by
  rw [binaryLog_def]; exact Real.logb_pos one_lt_two_real hx

/-- Base-2 logarithm is monotone on $(0, \infty)$. -/
lemma binaryLog_le_binaryLog {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    binaryLog x ≤ binaryLog y := by
  rw [binaryLog_eq_log_div_log_two, binaryLog_eq_log_div_log_two]
  exact div_le_div_of_nonneg_right (Real.log_le_log hx hxy) log_two_pos.le

/-- Base-2 logarithm is strictly monotone on $(0, \infty)$. -/
lemma binaryLog_lt_binaryLog {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    binaryLog x < binaryLog y := by
  rw [binaryLog_def, binaryLog_def]
  exact (Real.strictMonoOn_logb one_lt_two_real) hx (hx.trans hxy) hxy

/-- Strict monotonicity of `binaryLog` on `Set.Ioi 0`. -/
lemma strictMonoOn_binaryLog : StrictMonoOn binaryLog (Set.Ioi 0) :=
  Real.strictMonoOn_logb one_lt_two_real

/-! ### Base-2 mutual information, discrete Shannon entropy, and i.i.d. products -/

/-- Base-2 mutual information $I(X; Y)$ in bits of a joint measure $\rho$ on $X \times Y$,
defined via the canonical `InformationTheory.mutualInfo`. -/
def mutualInfoBits {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ρ : Measure (X × Y)) : ℝ :=
  (InformationTheory.mutualInfo ρ).toReal / Real.log 2

/-- Definitional unfolding of `mutualInfoBits`. -/
lemma mutualInfoBits_def {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ρ : Measure (X × Y)) :
    mutualInfoBits ρ = (InformationTheory.mutualInfo ρ).toReal / Real.log 2 := rfl

/-- Base-2 mutual information $I(X; Y)$ in bits of an input distribution $\mu$ and channel kernel
$\kappa$. -/
def channelMutualInfoBits {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (κ : Kernel X Y) : ℝ :=
  mutualInfoBits (μ ⊗ₘ κ)

/-- Definitional unfolding of `channelMutualInfoBits`. -/
lemma channelMutualInfoBits_def {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (κ : Kernel X Y) :
    channelMutualInfoBits μ κ = mutualInfoBits (μ ⊗ₘ κ) := rfl

/-- Mutual information in bits is always nonnegative. -/
theorem mutualInfoBits_nonneg {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ρ : Measure (X × Y)) : 0 ≤ mutualInfoBits ρ :=
  div_nonneg ENNReal.toReal_nonneg log_two_pos.le

/-- Channel mutual information in bits is always nonnegative. -/
theorem channelMutualInfoBits_nonneg {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (κ : Kernel X Y) : 0 ≤ channelMutualInfoBits μ κ :=
  mutualInfoBits_nonneg (μ ⊗ₘ κ)

/-- The base-2 mutual information of an independent product of probability measures vanishes. -/
@[simp, grind =]
theorem mutualInfoBits_prod {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    mutualInfoBits (μ.prod ν) = 0 := by
  simp [mutualInfoBits, InformationTheory.mutualInfo_prod]

/-- For a joint probability measure $\rho$ with finite mutual information, `mutualInfoBits ρ = 0`
iff $\rho = \rho_1 \otimes \rho_2$. -/
theorem mutualInfoBits_eq_zero_iff {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {ρ : Measure (X × Y)} [IsProbabilityMeasure ρ] (hfin : InformationTheory.mutualInfo ρ ≠ ⊤) :
    mutualInfoBits ρ = 0 ↔ ρ = ρ.fst.prod ρ.snd := by
  rw [mutualInfoBits_def, div_eq_zero_iff, or_iff_left log_two_ne_zero,
    ENNReal.toReal_eq_zero_iff, or_iff_left hfin, InformationTheory.mutualInfo_eq_zero_iff]

/-- Base-2 discrete Shannon entropy in bits of a measure $\mu$, defined via the canonical
`InformationTheory.shannonEntropy`. -/
def shannonEntropyBits {X : Type*} [MeasurableSpace X] (μ : Measure X) : ℝ :=
  (InformationTheory.shannonEntropy μ).toReal / Real.log 2

/-- Definitional unfolding of `shannonEntropyBits`. -/
lemma shannonEntropyBits_def {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    shannonEntropyBits μ = (InformationTheory.shannonEntropy μ).toReal / Real.log 2 := rfl

/-- `shannonEntropyBits` is always nonnegative. -/
theorem shannonEntropyBits_nonneg {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    0 ≤ shannonEntropyBits μ :=
  div_nonneg ENNReal.toReal_nonneg log_two_pos.le

/-- On a finite measurable singleton space, `shannonEntropyBits p.toMeasure` agrees with the
canonical `InformationTheory.pmfEntropyBase 2 p`. -/
theorem shannonEntropyBits_toMeasure_eq_pmfEntropyBase {X : Type*} [Fintype X]
    [MeasurableSpace X] [MeasurableSingletonClass X] (p : PMF X) :
    shannonEntropyBits p.toMeasure = InformationTheory.pmfEntropyBase 2 p := by
  rw [shannonEntropyBits_def, InformationTheory.shannonEntropy_toMeasure,
    InformationTheory.pmfShannonEntropy_eq_ofReal_log_mul_pmfEntropyBase (D := 2) (by omega),
    ENNReal.toReal_ofReal (mul_nonneg (by positivity)
      (InformationTheory.pmfEntropyBase_nonneg 2 p))]
  simp only [Nat.cast_ofNat]
  rw [mul_div_cancel_left₀ _ log_two_ne_zero]

/-- Measurable equivalence splitting an $n$-tuple of pairs `Fin n → X × Y` into a pair of
$n$-tuples `(Fin n → X) × (Fin n → Y)`. -/
def piSplitEquiv (n : ℕ) (X Y : Type*) [MeasurableSpace X] [MeasurableSpace Y] :
    (Fin n → X × Y) ≃ᵐ (Fin n → X) × (Fin n → Y) where
  toFun f := (fun i ↦ (f i).1, fun i ↦ (f i).2)
  invFun p i := (p.1 i, p.2 i)
  left_inv f := by ext i <;> rfl
  right_inv p := by ext i <;> rfl
  measurable_toFun :=
    (measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i)).prodMk
      (measurable_pi_iff.mpr fun i ↦ measurable_snd.comp (measurable_pi_apply i))
  measurable_invFun :=
    measurable_pi_iff.mpr fun i ↦
      ((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd)

/-- The $n$-fold product joint law of $(X^n, Y^n)$ on `(Fin n → X) × (Fin n → Y)` formed from $n$
independent copies of $\rho$. -/
def iidProductJoint (n : ℕ) {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ρ : Measure (X × Y)) : Measure ((Fin n → X) × (Fin n → Y)) :=
  (Measure.pi fun _ : Fin n ↦ ρ).map (piSplitEquiv n X Y)

/-- Definitional unfolding of `iidProductJoint`. -/
lemma iidProductJoint_def (n : ℕ) {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ρ : Measure (X × Y)) :
    iidProductJoint n ρ = (Measure.pi fun _ : Fin n ↦ ρ).map (piSplitEquiv n X Y) :=
  rfl

/-! ### Stochastic codes and asymptotic logarithmic redundancy (Section I) -/

/-- A **stochastic code** $(Z, \mathrm{enc}, \mathrm{dec})$ with common randomness distribution
`commonRandomness` on $Z$, encoder $\mathrm{enc} : X \to Z \to \mathrm{List}\ \mathrm{Bool}$, and
decoder $\mathrm{dec} : \mathrm{List}\ \mathrm{Bool} \to Z \to Y$ (Section I, lines 64–71). -/
@[ext]
structure StochasticCode (X Y Z : Type*) [MeasurableSpace Z] where
  /-- Probability distribution of the shared common randomness $Z$. -/
  commonRandomness : Measure Z
  /-- Variable-length binary encoder $\mathrm{enc} : X \times Z \to \{0, 1\}^*$. -/
  enc : X → Z → List Bool
  /-- Variable-length binary decoder $\mathrm{dec} : \{0, 1\}^* \times Z \to Y$. -/
  dec : List Bool → Z → Y

/-- Pointwise simulated output $\mathrm{dec}(\mathrm{enc}(x, z), z)$ of a stochastic code `C` on
input `x` and common randomness realization `z`. -/
def StochasticCode.simMap {X Y Z : Type*} [MeasurableSpace Z]
    (C : StochasticCode X Y Z) (x : X) (z : Z) : Y :=
  C.dec (C.enc x z) z

/-- Definitional unfolding of `StochasticCode.simMap`. -/
lemma StochasticCode.simMap_def {X Y Z : Type*} [MeasurableSpace Z]
    (C : StochasticCode X Y Z) (x : X) (z : Z) : C.simMap x z = C.dec (C.enc x z) z := rfl

/-- Simulated conditional output distribution of $\mathrm{dec}(\mathrm{enc}(x, Z), Z)$ when
$Z \sim C.\mathrm{commonRandomness}$. -/
def StochasticCode.simLaw {X Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    (C : StochasticCode X Y Z) (x : X) : Measure Y :=
  C.commonRandomness.map (C.simMap x)

/-- Definitional unfolding of `StochasticCode.simLaw`. -/
lemma StochasticCode.simLaw_def {X Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    (C : StochasticCode X Y Z) (x : X) : C.simLaw x = C.commonRandomness.map (C.simMap x) := rfl

/-- Exact channel simulation identity for a stochastic code `C` and channel kernel $\kappa$
(eq. (1), line 75: $\mathrm{dec}(\mathrm{enc}(x, Z), Z) \sim P_{Y \mid X = x}$ for all
$x \in X$). -/
def StochasticCode.IsExactForKernel {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (C : StochasticCode X Y Z) (κ : Kernel X Y) : Prop :=
  IsProbabilityMeasure C.commonRandomness ∧
    (∀ x : X, Measurable (C.simMap x)) ∧
    ∀ x : X, C.simLaw x = κ x

/-- Definitional unfolding of `StochasticCode.IsExactForKernel`. -/
lemma StochasticCode.isExactForKernel_def {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (C : StochasticCode X Y Z) (κ : Kernel X Y) :
    C.IsExactForKernel κ =
      (IsProbabilityMeasure C.commonRandomness ∧
        (∀ x : X, Measurable (C.simMap x)) ∧ ∀ x : X, C.simLaw x = κ x) := rfl

/-- Equivalence characterization of `StochasticCode.IsExactForKernel`. -/
@[simp, grind =]
lemma StochasticCode.isExactForKernel_iff {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (C : StochasticCode X Y Z) (κ : Kernel X Y) :
    C.IsExactForKernel κ ↔
      IsProbabilityMeasure C.commonRandomness ∧
        (∀ x : X, Measurable (C.simMap x)) ∧ ∀ x : X, C.simLaw x = κ x := Iff.rfl

/-- Expected binary codelength $\mathbb{E}[|\mathrm{enc}(X, Z)|]$ under independent input
$X \sim \mu$ and common randomness $Z \sim C.\mathrm{commonRandomness}$. -/
def StochasticCode.expectedLength {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (C : StochasticCode X Y Z) (μ : Measure X) : ℝ :=
  ∫ p : X × Z, ((C.enc p.1 p.2).length : ℝ) ∂(μ.prod C.commonRandomness)

/-- Definitional unfolding of `StochasticCode.expectedLength`. -/
lemma StochasticCode.expectedLength_def {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (C : StochasticCode X Y Z) (μ : Measure X) :
    C.expectedLength μ =
      ∫ p : X × Z, ((C.enc p.1 p.2).length : ℝ) ∂(μ.prod C.commonRandomness) := rfl

/-- Expected binary codelength of a stochastic code is always nonnegative. -/
theorem StochasticCode.expectedLength_nonneg {X Y Z : Type*} [MeasurableSpace X]
    [MeasurableSpace Z] (C : StochasticCode X Y Z) (μ : Measure X) :
    0 ≤ C.expectedLength μ :=
  integral_nonneg fun _ ↦ Nat.cast_nonneg _

/-- Discrete PMF simulated conditional law of $Y = \mathrm{dec}(\mathrm{enc}(X, z), z)$ given
$Z = z$ when $X \sim p_X$. -/
def StochasticCode.fiberOutputPMF {X Y Z : Type*} [MeasurableSpace Z]
    (C : StochasticCode X Y Z) (pX : PMF X) (z : Z) : PMF Y :=
  pX.map (fun x ↦ C.simMap x z)

/-- Discrete PMF simulated joint law of $(X, Y)$ under independent $X \sim p_X$ and $Z \sim p_Z$. -/
def StochasticCode.jointOutputPMF {X Y Z : Type*} [MeasurableSpace Z]
    (C : StochasticCode X Y Z) (pX : PMF X) (pZ : PMF Z) : PMF (X × Y) :=
  pX.bind fun x ↦ pZ.map (fun z ↦ (x, C.simMap x z))

/-- Base-2 conditional output entropy $H_2(Y \mid Z) = \sum_z p_Z(z) H_2(Y \mid Z = z)$ of a
stochastic code `C` under independent $X \sim p_X$ and $Z \sim p_Z$, defined via the canonical
`InformationTheory.pmfEntropyBase 2`. -/
def StochasticCode.condOutputEntropyBits {X Y Z : Type*} [Fintype Y] [Fintype Z]
    [MeasurableSpace Z] (C : StochasticCode X Y Z) (pX : PMF X) (pZ : PMF Z) : ℝ :=
  ∑ z : Z, (pZ z).toReal * InformationTheory.pmfEntropyBase 2 (C.fiberOutputPMF pX z)

/-- Definitional unfolding of `StochasticCode.condOutputEntropyBits`. -/
lemma StochasticCode.condOutputEntropyBits_def {X Y Z : Type*} [Fintype Y] [Fintype Z]
    [MeasurableSpace Z] (C : StochasticCode X Y Z) (pX : PMF X) (pZ : PMF Z) :
    C.condOutputEntropyBits pX pZ =
      ∑ z : Z, (pZ z).toReal * InformationTheory.pmfEntropyBase 2 (C.fiberOutputPMF pX z) := rfl

/-- Expected binary codelength $\sum_z p_Z(z) \sum_x p_X(x) |\mathrm{enc}(x, z)|$ of a discrete
stochastic code under independent $X \sim p_X$ and $Z \sim p_Z$. -/
def StochasticCode.pmfExpectedLength {X Y Z : Type*} [Fintype X] [Fintype Z]
    [MeasurableSpace Z] (C : StochasticCode X Y Z) (pX : PMF X) (pZ : PMF Z) : ℝ :=
  ∑ z : Z, (pZ z).toReal * ∑ x : X, (pX x).toReal * ((C.enc x z).length : ℝ)

/-- Definitional unfolding of `StochasticCode.pmfExpectedLength`. -/
lemma StochasticCode.pmfExpectedLength_def {X Y Z : Type*} [Fintype X] [Fintype Z]
    [MeasurableSpace Z] (C : StochasticCode X Y Z) (pX : PMF X) (pZ : PMF Z) :
    C.pmfExpectedLength pX pZ =
      ∑ z : Z, (pZ z).toReal * ∑ x : X, (pX x).toReal * ((C.enc x z).length : ℝ) := rfl

/-- The finite-$n$ logarithmic redundancy ratio $\frac{n(R_n - I)}{\log_2 n}$
(Section I, eq. (5), line 103). -/
def logRedundancySeq (I : ℝ) (R : ℕ → ℝ) (n : ℕ) : ℝ :=
  ((n : ℝ) * (R n - I)) / binaryLog n

/-- Definitional unfolding of `logRedundancySeq`. -/
lemma logRedundancySeq_def (I : ℝ) (R : ℕ → ℝ) (n : ℕ) :
    logRedundancySeq I R n = ((n : ℝ) * (R n - I)) / binaryLog n := rfl

/-- **Asymptotic logarithmic redundancy**
$R^{\log} = \lim_{n \to \infty} \frac{n(R_n - I)}{\log_2 n}$
(`\label{eq:asymptotic_logarithmic_redundancy}`, eq. (5), line 103). -/
def asymptoticLogRedundancy (I : ℝ) (R : ℕ → ℝ) (L : ℝ) : Prop :=
  Tendsto (logRedundancySeq I R) atTop (nhds L)

/-- Definitional unfolding of `asymptoticLogRedundancy`. -/
lemma asymptoticLogRedundancy_def (I : ℝ) (R : ℕ → ℝ) (L : ℝ) :
    asymptoticLogRedundancy I R L = Tendsto (logRedundancySeq I R) atTop (nhds L) := rfl

/-- Equivalence characterization of `asymptoticLogRedundancy`. -/
@[simp, grind =]
lemma asymptoticLogRedundancy_iff (I : ℝ) (R : ℕ → ℝ) (L : ℝ) :
    asymptoticLogRedundancy I R L ↔ Tendsto (logRedundancySeq I R) atTop (nhds L) := Iff.rfl

/-! ### Singular channel definitions (Section II-A, Definition 1) -/

/-- A channel $(X, Y) \sim \mu \otimes_{\mathrm{m}} \kappa$ is **singular** with witness function
$g : Y \to \mathbb{R}_{\ge 0}^\infty$ (`\label{def:singular_channel}`, lines 157–164) if $g$ is
measurable and
$\frac{dP_{Y \mid X}}{dP_Y}(y \mid x) = g(y)$ holds $(P_X, P_{Y \mid X})$-almost everywhere. -/
def IsSingularChannelWith {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (κ : Kernel X Y) (g : Y → ℝ≥0∞) : Prop :=
  Measurable g ∧ ∀ᵐ x ∂μ, ∀ᵐ y ∂(κ x), (κ x).rnDeriv (μ ⊗ₘ κ).snd y = g y

/-- Definitional unfolding of `IsSingularChannelWith`. -/
lemma isSingularChannelWith_def {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (κ : Kernel X Y) (g : Y → ℝ≥0∞) :
    IsSingularChannelWith μ κ g =
      (Measurable g ∧ ∀ᵐ x ∂μ, ∀ᵐ y ∂(κ x), (κ x).rnDeriv (μ ⊗ₘ κ).snd y = g y) := rfl

/-- A channel $(X, Y) \sim \mu \otimes_{\mathrm{m}} \kappa$ is **singular**
(`\label{def:singular_channel}`, lines 157–164) if there exists a measurable witness
$g : Y \to \mathbb{R}_{\ge 0}^\infty$ satisfying `IsSingularChannelWith μ κ g`. -/
def IsSingularChannel {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (κ : Kernel X Y) : Prop :=
  ∃ g : Y → ℝ≥0∞, IsSingularChannelWith μ κ g

/-- Definitional unfolding of `IsSingularChannel`. -/
lemma isSingularChannel_def {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (κ : Kernel X Y) :
    IsSingularChannel μ κ = ∃ g : Y → ℝ≥0∞, IsSingularChannelWith μ κ g := rfl

/-- Joint-measure formulation of channel singularity with witness
$g : Y \to \mathbb{R}_{\ge 0}^\infty$: $g$ is measurable and
$\frac{d\rho}{d(\rho_1 \otimes \rho_2)}(x, y) = g(y)$ for $\rho$-almost all $(x, y)$. -/
def IsSingularJointMeasureWith {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ρ : Measure (X × Y)) (g : Y → ℝ≥0∞) : Prop :=
  Measurable g ∧ ∀ᵐ p ∂ρ, ρ.rnDeriv (ρ.fst.prod ρ.snd) p = g p.2

/-- Definitional unfolding of `IsSingularJointMeasureWith`. -/
lemma isSingularJointMeasureWith_def {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ρ : Measure (X × Y)) (g : Y → ℝ≥0∞) :
    IsSingularJointMeasureWith ρ g =
      (Measurable g ∧ ∀ᵐ p ∂ρ, ρ.rnDeriv (ρ.fst.prod ρ.snd) p = g p.2) := rfl

/-- Joint-measure formulation of channel singularity: there exists a measurable witness
$g : Y \to \mathbb{R}_{\ge 0}^\infty$ satisfying `IsSingularJointMeasureWith ρ g`. -/
def IsSingularJointMeasure {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ρ : Measure (X × Y)) : Prop :=
  ∃ g : Y → ℝ≥0∞, IsSingularJointMeasureWith ρ g

/-- Definitional unfolding of `IsSingularJointMeasure`. -/
lemma isSingularJointMeasure_def {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ρ : Measure (X × Y)) :
    IsSingularJointMeasure ρ = ∃ g : Y → ℝ≥0∞, IsSingularJointMeasureWith ρ g := rfl

/-- Discrete `PMF` formulation of channel singularity with witness $g : Y \to \mathbb{R}$:
for every $(x, y)$ in the joint support of $(p_X, p_{Y \mid X})$,
$\frac{P_{Y \mid X}(y \mid x)}{P_Y(y)} = g(y)$. -/
def IsSingularPMFChannelWith {X Y : Type*}
    (pX : PMF X) (pYGivenX : X → PMF Y) (g : Y → ℝ) : Prop :=
  ∀ (x : X) (y : Y), pX x ≠ 0 → pYGivenX x y ≠ 0 →
    (pYGivenX x y).toReal / ((pX.bind pYGivenX) y).toReal = g y

/-- Discrete `PMF` formulation of channel singularity: there exists $g : Y \to \mathbb{R}$
satisfying `IsSingularPMFChannelWith pX pYGivenX g`. -/
def IsSingularPMFChannel {X Y : Type*} (pX : PMF X) (pYGivenX : X → PMF Y) : Prop :=
  ∃ g : Y → ℝ, IsSingularPMFChannelWith pX pYGivenX g

/-- Equivalence characterization of `IsSingularPMFChannel`. -/
@[simp, grind =]
lemma isSingularPMFChannel_iff {X Y : Type*} (pX : PMF X) (pYGivenX : X → PMF Y) :
    IsSingularPMFChannel pX pYGivenX ↔
      ∃ g : Y → ℝ, IsSingularPMFChannelWith pX pYGivenX g := Iff.rfl

/-! ### $\Delta$-fine quantizer and BBRS rejection envelopes (Section III, lines 326–339) -/

/-- The $\Delta$-fine uniform quantizer $Q_\Delta(c) = \Delta \lfloor c / \Delta \rfloor$
(Section III, line 326). -/
def deltaQuantizer (Δ c : ℝ) : ℝ :=
  Δ * (⌊c / Δ⌋ : ℝ)

/-- Definitional unfolding of `deltaQuantizer`. -/
lemma deltaQuantizer_def (Δ c : ℝ) : deltaQuantizer Δ c = Δ * (⌊c / Δ⌋ : ℝ) := rfl

/-- Lower bound $Q_\Delta(c) \le c$ for any quantization step $\Delta > 0$. -/
theorem deltaQuantizer_le {Δ : ℝ} (hΔ : 0 < Δ) (c : ℝ) : deltaQuantizer Δ c ≤ c := by
  rw [deltaQuantizer_def, mul_comm, ← le_div_iff₀ hΔ]; exact Int.floor_le (c / Δ)

/-- Strict upper bound $c < Q_\Delta(c) + \Delta$ for any quantization step $\Delta > 0$. -/
theorem lt_deltaQuantizer_add {Δ : ℝ} (hΔ : 0 < Δ) (c : ℝ) : c < deltaQuantizer Δ c + Δ := by
  rw [deltaQuantizer_def]
  have h := mul_lt_mul_of_pos_left (Int.lt_floor_add_one (c / Δ)) hΔ
  rwa [mul_div_cancel₀ c hΔ.ne', mul_add, mul_one] at h

/-- Strict lower bound $c - \Delta < Q_\Delta(c)$ for any quantization step $\Delta > 0$. -/
theorem sub_lt_deltaQuantizer {Δ : ℝ} (hΔ : 0 < Δ) (c : ℝ) : c - Δ < deltaQuantizer Δ c := by
  linarith [lt_deltaQuantizer_add hΔ c]

/-- The marginal BBRS stage-3 rejection envelope $M(\Gamma) = 2^{\Gamma + \Delta}$
(Section III, eq. (15), line 337). -/
def bbrsUpperBoundGamma (Δ γ : ℝ) : ℝ := (2 : ℝ) ^ (γ + Δ)

/-- Definitional unfolding of `bbrsUpperBoundGamma`. -/
lemma bbrsUpperBoundGamma_def (Δ γ : ℝ) : bbrsUpperBoundGamma Δ γ = (2 : ℝ) ^ (γ + Δ) := rfl

/-- The marginal BBRS envelope $M(\Gamma) = 2^{\Gamma + \Delta}$ is strictly positive. -/
theorem bbrsUpperBoundGamma_pos (Δ γ : ℝ) : 0 < bbrsUpperBoundGamma Δ γ := by
  rw [bbrsUpperBoundGamma_def]; positivity

/-- Exact base-2 logarithm of `bbrsUpperBoundGamma`: $\log_2 M(\gamma) = \gamma + \Delta$. -/
@[simp, grind =]
theorem binaryLog_bbrsUpperBoundGamma (Δ γ : ℝ) :
    binaryLog (bbrsUpperBoundGamma Δ γ) = γ + Δ := by
  rw [bbrsUpperBoundGamma_def, binaryLog_rpow_two]

/-- The conditional BBRS stage-3 rejection envelope
$M(\Gamma, X) = M(\Gamma) / \frac{dP_{X \mid \Gamma}}{dP_X}(X \mid \Gamma)$
(Section III, eq. (16), line 338). -/
def bbrsUpperBound (Δ γ rX : ℝ) : ℝ := bbrsUpperBoundGamma Δ γ / rX

/-- Definitional unfolding of `bbrsUpperBound`. -/
lemma bbrsUpperBound_def (Δ γ rX : ℝ) : bbrsUpperBound Δ γ rX = bbrsUpperBoundGamma Δ γ / rX := rfl

/-! ### Stream codes and invertible samplers (Section II-D, lines 255–275) -/

/-- A stream code over stream state space `S` and source alphabet `α`, consisting of an encoder
`encode : S → α → S` ($C_P(s, x)$) and a decoder `decode : S → S × α` ($C_P^{-1}(s)$) satisfying
the exact left-inverse identity $C_P^{-1}(C_P(s, x)) = (s, x)$ (Section II-D, eq. (13),
line 257). -/
@[ext]
structure StreamCode (S α : Type*) where
  /-- Stream encoder mapping an existing stream state `s` and symbol `x` to an updated stream. -/
  encode : S → α → S
  /-- Stream decoder extracting a pair `(s, x)` of previous stream state and decoded symbol. -/
  decode : S → S × α
  /-- Decoding an encoded symbol recovers both the previous stream state and the symbol. -/
  decode_encode : ∀ (s : S) (x : α), decode (encode s x) = (s, x)

/-- An invertible stream code over stream state space `S` and source alphabet `α`: a `StreamCode`
satisfying the invertible sampler property that re-encoding $(S', X) = C_P^{-1}(S)$ recovers $S$
(Section II-D, lines 265–274). -/
@[ext]
structure InvertibleStreamCode (S α : Type*) extends StreamCode S α where
  /-- Re-encoding the decoded pair `decode s` recovers the original stream `s`. -/
  encode_decode : ∀ s : S, encode (decode s).1 (decode s).2 = s

end Papers.arxiv_2604_06055
