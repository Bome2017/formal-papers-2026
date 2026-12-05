module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liron Cohen, Tomer Samara,
   "Evidence-Tracked Tape Semantics for Probabilistic Computation", arXiv:2605.07259,
   https://arxiv.org/abs/2605.07259. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import Papers.arxiv_2605_07259.AlmostSure
public import Papers.arxiv_2605_07259.Streams

/-!
# Finitary Distributions as an Abstraction of Tapes

This module formalizes Section 5 (together with its Appendix proof) and the infinite bit-stream
strictness separation from Section 3.3 of Liron Cohen and Tomer Samara, *Evidence-Tracked Tape
Semantics for Probabilistic Computation* (`arXiv:2605.07259`), under standard Lean axioms.

Forgetting the explicit random tape of a computation `m : TapeM R X` and retaining only its
output distribution yields a coarser, law-level semantics. Over finitely supported probability
distributions `FinitaryDist`, probability-one validity is captured without numeric expectation by
Boolean truth values and the support-based `mustModality` (`⋄_{must}`), inducing the law-level
evidenced frame `efDist` (as well as its quantitative support-infimum counterpart
`quantMustModality` and its internal-law variant `efInternalDist` with numerical threshold
predicates). Pushing measurable tape computations forward under a tape probability measure `ρ`
produces outcome laws `pushLaw ρ m` that are invariant under almost-sure equality, strictly coarser
than almost-sure equality on stream tapes, and sound and stable for transferring probability-one
tape entailments to support-based must judgments.

## Main declarations

* `Papers.«arxiv-2605.07259».zeroStreamTape`,
  `Papers.«arxiv-2605.07259».mkOmegaAS_top_le_streamNullWitness`, and
  `Papers.«arxiv-2605.07259».exists_stream_entails_efTapeAS_not_entails_efTape`:
  the constant-zero stream `r₀ = 000⋯` on `StreamTape` and concrete strictness of the projection
  from pointwise `efTape` entailment to almost-sure `efTapeAS fairStreamMeasure` entailment.
* `Papers.«arxiv-2605.07259».FinitaryDist`, `Papers.«arxiv-2605.07259».FinitaryDist.toPMF`,
  `Papers.«arxiv-2605.07259».FinitaryDist.dirac`, `Papers.«arxiv-2605.07259».FinitaryDist.bind`,
  `Papers.«arxiv-2605.07259».FinitaryDist.map`, and
  `Papers.«arxiv-2605.07259».FinitaryDist.probOf`:
  finitely supported probability distributions `D_fin(Z)` equipped with their `LawfulMonad`
  structure, support characterization of Kleisli mixtures, event probabilities, and canonical
  embedding into `PMF Z`.
* `Papers.«arxiv-2605.07259».mustModality`, `Papers.«arxiv-2605.07259».mustMModality`,
  `Papers.«arxiv-2605.07259».quantMustModality`, and
  `Papers.«arxiv-2605.07259».quantMustMModality`:
  the Boolean support-based must `M`-modality `⋄_{must}`, its probability-one equivalence, and its
  quantitative `[0, 1]` support-infimum `M`-modality counterpart.
* `Papers.«arxiv-2605.07259».distCore`, `Papers.«arxiv-2605.07259».efDist`,
  `Papers.«arxiv-2605.07259».DistCode`, `Papers.«arxiv-2605.07259».efInternalDist`, and
  `Papers.«arxiv-2605.07259».internalLawThreshold`:
  the finitary-distribution monadic core and evidenced frame `EF_dist`, termination-and-safety
  characterization of entailment, `IsPreorderEvidencedFrame` structure, and the internal-law
  evidenced frame with numerical threshold predicates `P_{E, p}`.
* `Papers.«arxiv-2605.07259».pushLaw`, `Papers.«arxiv-2605.07259».pushFinitaryDist`,
  `Papers.«arxiv-2605.07259».pushFinitaryDistOfFinite`,
  `Papers.«arxiv-2605.07259».pushLaw_eq_of_ae_eq`, and
  `Papers.«arxiv-2605.07259».exists_streamTape_pushLaw_eq_not_ae_eq`:
  pushforward output laws from `TapeM R X`, almost-sure invariance, and strict coarseness of
  equality in law relative to almost-sure equality on `StreamTape`.
* `Papers.«arxiv-2605.07259».SatisfiesMust`,
  `Papers.«arxiv-2605.07259».satisfiesMust_pushFinitaryDist_iff_measure_eq_one`,
  `Papers.«arxiv-2605.07259».satisfiesMust_pushFinitaryDist_image_val_iff_probOneCollapse`,
  `Papers.«arxiv-2605.07259».satisfiesMust_pushFinitaryDist_of_entails_efTapeAS_top`, and
  `Papers.«arxiv-2605.07259».entails_efDist_of_entails_efTapeAS_crispPostMeas`:
  support-based must satisfaction `μ ⊨_{must} P` and the probability-one bridge between `efTapeAS`,
  `probOneCollapse`, `expectExtract`, `SatisfiesMust`, and `efDist`.

## Source correspondence

* `\label{sec:tape:as-quotient}` and `\label{prop:pointwise-to-as}` (stream strictness witness) —
  `zeroStreamTape`, `measurableSet_singleton_zeroStreamTape`,
  `mkOmegaAS_top_le_streamNullWitness`,
  `entails_efTapeAS_not_entails_efTape_stream_idComb`, and
  `exists_stream_entails_efTapeAS_not_entails_efTape`.
* `\label{sec:dist-final}` (Section 5.1, `\label{def:must-modality}`, `\label{lem:must-modality}`,
  and Appendix proof) — `FinitaryDist`, `FinitaryDist.dirac`, `FinitaryDist.bind`,
  `FinitaryDist.pos_bind_iff`, `mustModality`, `mustModality_eq_true_iff_probOf_eq_one`,
  `mustMModality`, `quantMustModality`, `quantMustMModality`, `distCore`, `efDist`,
  `entails_efDist_iff`, `entails_efDist_iff_bot_eq_zero_and_pos`,
  `instIsPreorderEvidencedFrameEfDist`, `efInternalDist`,
  `instIsPreorderEvidencedFrameEfInternalDist`, and `internalLawThreshold`.
* `\label{sec:dist-final}` (Section 5.2, from tapes to finitary laws) — `pushLaw`,
  `pushFinitaryDist`, `pushFinitaryDistOfFinite`, `pushLaw_eq_of_ae_eq`,
  `exists_streamTape_pushLaw_eq_not_ae_eq`, `SatisfiesMust`, `satisfiesMust_iff_probOf_eq_one`,
  `satisfiesMust_pushFinitaryDist_iff_measure_eq_one`,
  `satisfiesMust_pushFinitaryDist_image_val_iff_probOneCollapse`,
  `satisfiesMust_pushFinitaryDist_image_val_iff_expectExtract_eq_one`,
  `satisfiesMust_pushFinitaryDist_of_entails_efTapeAS_top`,
  `entails_efDist_of_entails_efTapeAS_crispPostMeas`, and
  `satisfiesMust_pushFinitaryDist_congr_ae`.
-/

@[expose] public section

namespace Papers.arxiv_2605_07259

open MeasureTheory
open scoped ENNReal

universe u v w

/-! ### 1. Concrete `StreamTape` strictness witness for almost-sure entailment -/

/-- The constant-zero infinite bit stream `r₀ = 000⋯` in `StreamTape = ℕ → Fin 2`. -/
def zeroStreamTape : StreamTape := fun _ ↦ 0

/-- Every coordinate of `zeroStreamTape` is `0`. -/
@[simp, grind =]
theorem zeroStreamTape_apply (n : ℕ) : zeroStreamTape n = 0 := rfl

/-- Every singleton `{r}` in `StreamTape` is measurable in the product `σ`-algebra, as the
countable intersection of its coordinatewise fibers. -/
theorem measurableSet_singleton_streamTape (r : StreamTape) :
    MeasurableSet ({r} : Set StreamTape) := by
  have heq : ({r} : Set StreamTape) = ⋂ n : ℕ, {r' : StreamTape | r' n = r n} := by
    ext r'; simp [funext_iff]
  rw [heq]
  exact MeasurableSet.iInter fun n ↦ measurableSet_eq_fun (measurable_pi_apply n) measurable_const

/-- Measurability of the singleton `{zeroStreamTape}` in `StreamTape`. -/
theorem measurableSet_singleton_zeroStreamTape :
    MeasurableSet ({zeroStreamTape} : Set StreamTape) :=
  measurableSet_singleton_streamTape zeroStreamTape

/-- Concrete strictness of the almost-sure order on `(StreamTape, fairStreamMeasure)` witnessed by
`zeroStreamTape`: letting `α' = ⊤` (`1` everywhere) and `β'` equal `0` at `zeroStreamTape` and `1`
elsewhere, `[α'] ≤_{a.s.} [β']` holds in `OmegaAS fairStreamMeasure` because
`fairStreamMeasure {zeroStreamTape} = 0`, whereas `α' ≤ β'` fails pointwise at `zeroStreamTape`. -/
theorem mkOmegaAS_top_le_streamNullWitness :
    mkOmegaAS (ρ := fairStreamMeasure) (⊤ : OmegaMeas StreamTape) ≤
      mkOmegaAS (nullSingletonWitness zeroStreamTape measurableSet_singleton_zeroStreamTape) ∧
    ¬ ((⊤ : OmegaR StreamTape) ≤
      (nullSingletonWitness zeroStreamTape measurableSet_singleton_zeroStreamTape :
        OmegaR StreamTape)) :=
  mkOmegaAS_top_le_nullSingletonWitness_and_not_le fairStreamMeasure
    measurableSet_singleton_zeroStreamTape (fairStreamMeasure_singleton zeroStreamTape)

/-- Over any countable-code monadic combinatory algebra `(Code, app)` on `TapeM StreamTape`, the
identity combinator `idComb` validates `[⊤] -[idComb]-> [β']` in `efTapeAS fairStreamMeasure app`
for the null-singleton predicate `β'` at `zeroStreamTape`, while refuting `⊤ -[idComb]-> β'` in
`efTape`. -/
theorem entails_efTapeAS_not_entails_efTape_stream_idComb
    {Code : Type v} [Countable Code] (app : Code → Code → TapeM StreamTape Code)
    [IsCountableMonadicCombinatoryAlgebra Code (TapeM StreamTape) app] :
    (efTapeAS fairStreamMeasure app).Entails
        (mkPredAS (fun _ : Code ↦ (⊤ : OmegaMeas StreamTape)))
        (IsCountableMonadicCombinatoryAlgebra.idComb (TapeM StreamTape) app : Code)
        (mkPredAS (fun _ : Code ↦
          nullSingletonWitness zeroStreamTape measurableSet_singleton_zeroStreamTape)) ∧
      ¬ (efTape app).Entails
        (fun _ : Code ↦ ((⊤ : OmegaMeas StreamTape) : OmegaR StreamTape))
        (IsCountableMonadicCombinatoryAlgebra.idComb (TapeM StreamTape) app : Code)
        (fun _ : Code ↦
          (nullSingletonWitness zeroStreamTape measurableSet_singleton_zeroStreamTape :
            OmegaR StreamTape)) :=
  entails_efTapeAS_not_entails_efTape_idComb fairStreamMeasure
    measurableSet_singleton_zeroStreamTape (fairStreamMeasure_singleton zeroStreamTape) app

/-- Concrete Turing-complete strictness witness on `(StreamTape, fairStreamMeasure)`: lifting
Kleene's partial recursive application `kleenePartialApp` to `TapeM StreamTape` produces a
countable-code monadic combinatory algebra on `ℕ` in which `efTapeAS fairStreamMeasure` validates
`[φ'] -[e]-> [ψ']` while `efTape` refutes `φ' -[e]-> ψ'`. -/
theorem exists_stream_entails_efTapeAS_not_entails_efTape :
    ∃ (app : ℕ → ℕ → TapeM StreamTape ℕ)
      (_ : IsCountableMonadicCombinatoryAlgebra ℕ (TapeM StreamTape) app)
      (φ' ψ' : ℕ → OmegaMeas StreamTape) (e : ℕ),
      (efTapeAS fairStreamMeasure app).Entails (mkPredAS φ') e (mkPredAS ψ') ∧
        ¬ (efTape app).Entails
          (fun c ↦ (φ' c : OmegaR StreamTape)) e
          (fun c ↦ (ψ' c : OmegaR StreamTape)) := by
  let app : ℕ → ℕ → TapeM StreamTape ℕ := constTapeApp kleenePartialApp
  exact ⟨app, inferInstance, fun _ ↦ ⊤,
    fun _ ↦ nullSingletonWitness zeroStreamTape measurableSet_singleton_zeroStreamTape,
    IsCountableMonadicCombinatoryAlgebra.idComb (TapeM StreamTape) app,
    entails_efTapeAS_not_entails_efTape_stream_idComb app⟩

/-! ### 2. Finitary probability distributions `FinitaryDist` and monad laws -/

/-- A finitely supported probability distribution `μ ∈ D_fin(Z)` on a type `Z`, assigning a
nonnegative real weight `μ z` to each outcome such that only finitely many outcomes have nonzero
weight and the total mass across `Z` sums to `1`. -/
structure FinitaryDist (Z : Type u) : Type u where
  /-- Probability mass assigned to each outcome `z : Z`. -/
  toFun : Z → ℝ
  /-- Nonnegativity of probability masses. -/
  nonneg' : ∀ z : Z, 0 ≤ toFun z
  /-- Finiteness of the support `{z : Z | toFun z ≠ 0}`. -/
  finite_support : (Function.support toFun).Finite
  /-- Normalization of total probability mass to `1`. -/
  tsum_eq_one : ∑' z : Z, toFun z = 1

namespace FinitaryDist

section Basic

variable {Z : Type u} {W : Type v} {U : Type w}

/-- Coercion of a finitary distribution `μ : FinitaryDist Z` to its mass function `Z → ℝ`. -/
instance instCoeFun : CoeFun (FinitaryDist Z) (fun _ ↦ Z → ℝ) := ⟨FinitaryDist.toFun⟩

/-- Extensionality for finitary distributions: two distributions are equal if they assign the same
probability mass to every outcome. -/
@[ext]
theorem ext {μ ν : FinitaryDist Z} (h : ∀ z : Z, μ z = ν z) : μ = ν := by
  cases μ; cases ν; congr; exact funext h

/-- Pointwise evaluation of `FinitaryDist.mk`. -/
theorem mk_apply (f : Z → ℝ) (h0 : ∀ z, 0 ≤ f z) (hfin : (Function.support f).Finite)
    (h1 : ∑' z : Z, f z = 1) (z : Z) :
    (FinitaryDist.mk f h0 hfin h1 : FinitaryDist Z) z = f z := rfl

/-- Every probability mass `μ z` of `μ : FinitaryDist Z` is nonnegative. -/
theorem nonneg (μ : FinitaryDist Z) (z : Z) : 0 ≤ μ z := μ.nonneg' z

/-- Finite support of `μ : FinitaryDist Z` packaged as a `Finset Z`. -/
noncomputable def supportFinset (μ : FinitaryDist Z) : Finset Z := μ.finite_support.toFinset

/-- Membership in `μ.supportFinset` holds if and only if `μ z ≠ 0`. -/
theorem mem_supportFinset_iff_ne_zero (μ : FinitaryDist Z) (z : Z) :
    z ∈ μ.supportFinset ↔ μ z ≠ 0 := by simp [supportFinset]

/-- Because `0 ≤ μ z`, `0 < μ z` holds if and only if `μ z ≠ 0`. -/
theorem pos_iff_ne_zero (μ : FinitaryDist Z) (z : Z) : 0 < μ z ↔ μ z ≠ 0 :=
  (μ.nonneg z).lt_iff_ne'

/-- Membership in `μ.supportFinset` holds if and only if `0 < μ z`. -/
@[simp, grind =]
theorem mem_supportFinset_iff {μ : FinitaryDist Z} {z : Z} :
    z ∈ μ.supportFinset ↔ 0 < μ z :=
  (μ.mem_supportFinset_iff_ne_zero z).trans (μ.pos_iff_ne_zero z).symm

/-- Outside `μ.supportFinset`, `μ` evaluates to `0`. -/
theorem eq_zero_of_notMem_supportFinset {μ : FinitaryDist Z} {z : Z}
    (hz : z ∉ μ.supportFinset) : μ z = 0 := by
  by_contra hne
  exact hz ((μ.mem_supportFinset_iff_ne_zero z).mpr hne)

/-- Every finitary distribution is unconditionally summable. -/
theorem summable (μ : FinitaryDist Z) : Summable μ :=
  summable_of_ne_finset_zero (s := μ.supportFinset) fun _ hz ↦
    μ.eq_zero_of_notMem_supportFinset hz

/-- Finite-sum reduction of the total mass of `μ` to `μ.supportFinset`. -/
theorem sum_supportFinset_eq_tsum (μ : FinitaryDist Z) :
    ∑ z ∈ μ.supportFinset, μ z = ∑' z : Z, μ z :=
  (tsum_eq_sum fun _ hz ↦ μ.eq_zero_of_notMem_supportFinset hz).symm

/-- Summing `μ` over its finite support `μ.supportFinset` yields `1`. -/
@[simp, grind =]
theorem sum_supportFinset_eq_one (μ : FinitaryDist Z) : ∑ z ∈ μ.supportFinset, μ z = 1 :=
  μ.sum_supportFinset_eq_tsum.trans μ.tsum_eq_one

/-- `HasSum` normalization for `μ : FinitaryDist Z`. -/
theorem hasSum_one (μ : FinitaryDist Z) : HasSum μ 1 := μ.tsum_eq_one ▸ μ.summable.hasSum

/-- Every probability mass `μ z` of `μ : FinitaryDist Z` is at most `1`. -/
theorem le_one (μ : FinitaryDist Z) (z : Z) : μ z ≤ 1 := by
  by_cases hz : z ∈ μ.supportFinset
  · exact (Finset.single_le_sum (fun w _ ↦ μ.nonneg w) hz).trans_eq μ.sum_supportFinset_eq_one
  · rw [μ.eq_zero_of_notMem_supportFinset hz]; exact zero_le_one

/-- Evaluation of `μ : FinitaryDist Z` valued directly in `unitInterval` (`[0, 1]`). -/
def applyUnit (μ : FinitaryDist Z) (z : Z) : unitInterval := ⟨μ z, μ.nonneg z, μ.le_one z⟩

/-- Coercing `μ.applyUnit z` to `ℝ` recovers `μ z`. -/
@[simp, norm_cast, grind =]
theorem coe_applyUnit (μ : FinitaryDist Z) (z : Z) :
    ((μ.applyUnit z : unitInterval) : ℝ) = μ z := rfl

/-- Construct a `FinitaryDist Z` from a `[0, 1]`-valued mass function with finite support and unit
total sum. -/
def ofUnitInterval (f : Z → unitInterval)
    (hfin : (Function.support (fun z : Z ↦ (f z : ℝ))).Finite)
    (h1 : ∑' z : Z, (f z : ℝ) = 1) : FinitaryDist Z where
  toFun z := (f z : ℝ)
  nonneg' := by exact fun z ↦ (f z).2.1
  finite_support := by exact hfin
  tsum_eq_one := by exact h1

/-- Pointwise evaluation of `FinitaryDist.ofUnitInterval`. -/
@[simp, grind =]
theorem ofUnitInterval_apply (f : Z → unitInterval)
    (hfin : (Function.support (fun z : Z ↦ (f z : ℝ))).Finite)
    (h1 : ∑' z : Z, (f z : ℝ) = 1) (z : Z) :
    ofUnitInterval f hfin h1 z = (f z : ℝ) := rfl

/-- `applyUnit` on `ofUnitInterval f hfin h1` recovers `f`. -/
@[simp, grind =]
theorem applyUnit_ofUnitInterval (f : Z → unitInterval)
    (hfin : (Function.support (fun z : Z ↦ (f z : ℝ))).Finite)
    (h1 : ∑' z : Z, (f z : ℝ) = 1) (z : Z) :
    (ofUnitInterval f hfin h1).applyUnit z = f z := Subtype.ext rfl

/-- The support `Finset` of any finitary distribution is nonempty. -/
theorem supportFinset_nonempty (μ : FinitaryDist Z) : μ.supportFinset.Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have h0 : ∑ z ∈ μ.supportFinset, μ z = 0 := by simp [hemp]
  linarith [μ.sum_supportFinset_eq_one]

/-- Every finitary distribution assigns strictly positive probability mass to at least one
outcome. -/
theorem exists_pos (μ : FinitaryDist Z) : ∃ z : Z, 0 < μ z :=
  let ⟨z, hz⟩ := μ.supportFinset_nonempty; ⟨z, mem_supportFinset_iff.mp hz⟩

/-- Canonical embedding of a finitary distribution `μ : FinitaryDist Z` into Mathlib's
probability mass functions `PMF Z`. -/
noncomputable def toPMF (μ : FinitaryDist Z) : PMF Z :=
  ⟨fun z ↦ ENNReal.ofReal (μ z), by
    have hsum : HasSum (fun z ↦ ENNReal.ofReal (μ z))
        (∑ z ∈ μ.supportFinset, ENNReal.ofReal (μ z)) :=
      hasSum_sum_of_ne_finset_zero fun z hz ↦ by
        rw [μ.eq_zero_of_notMem_supportFinset hz, ENNReal.ofReal_zero]
    have heq : ∑ z ∈ μ.supportFinset, ENNReal.ofReal (μ z) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ ↦ μ.nonneg z),
        μ.sum_supportFinset_eq_one, ENNReal.ofReal_one]
    exact heq ▸ hsum⟩

/-- Pointwise evaluation of `μ.toPMF` via `ENNReal.ofReal`. -/
@[simp, grind =]
theorem toPMF_apply (μ : FinitaryDist Z) (z : Z) : μ.toPMF z = ENNReal.ofReal (μ z) := rfl

/-- Converting `μ.toPMF z` back to `ℝ` via `ENNReal.toReal` recovers `μ z`. -/
@[grind =]
theorem toReal_toPMF_apply (μ : FinitaryDist Z) (z : Z) : (μ.toPMF z).toReal = μ z :=
  ENNReal.toReal_ofReal (μ.nonneg z)

/-- Injectivity of `FinitaryDist.toPMF`. -/
theorem toPMF_injective : Function.Injective (toPMF : FinitaryDist Z → PMF Z) := fun μ ν h ↦ by
  ext z; rw [← μ.toReal_toPMF_apply z, ← ν.toReal_toPMF_apply z, h]

/-- The support of `μ.toPMF` coincides with `{z : Z | 0 < μ z}`. -/
@[simp, grind =]
theorem support_toPMF (μ : FinitaryDist Z) : μ.toPMF.support = {z : Z | 0 < μ z} := by
  ext z; simp [PMF.mem_support_iff]

/-! #### Monad operations: `dirac`, `bind`, `map`, and `probOf` -/

/-- Dirac point-mass distribution `δ_x ∈ D_fin(Z)` concentrating mass `1` on `x` and `0`
elsewhere. -/
noncomputable def dirac (x : Z) : FinitaryDist Z where
  toFun := ({x} : Set Z).indicator (fun _ ↦ (1 : ℝ))
  nonneg' := by exact fun z ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) z
  finite_support := by exact (Set.finite_singleton x).subset Set.support_indicator_subset
  tsum_eq_one := by
    exact (tsum_eq_single x fun z hz ↦ Set.indicator_of_notMem hz _).trans
      (Set.indicator_of_mem rfl _)

/-- Pointwise evaluation of `FinitaryDist.dirac` at `x` yields `1`. -/
@[simp, grind =]
theorem dirac_apply_self (x : Z) : dirac x x = 1 := by
  change ({x} : Set Z).indicator (fun _ ↦ (1 : ℝ)) x = 1
  exact Set.indicator_of_mem (Set.mem_singleton x) _

/-- Pointwise evaluation of `FinitaryDist.dirac x` at `z ≠ x` yields `0`. -/
theorem dirac_apply_of_ne {x z : Z} (h : z ≠ x) : dirac x z = 0 := by
  change ({x} : Set Z).indicator (fun _ ↦ (1 : ℝ)) z = 0
  exact Set.indicator_of_notMem (by simpa using h) _

/-- Pointwise conditional formula for `FinitaryDist.dirac`. -/
theorem dirac_apply [DecidableEq Z] (x z : Z) : dirac x z = if z = x then 1 else 0 := by
  by_cases h : z = x
  · subst h; simp
  · rw [dirac_apply_of_ne h, ite_eq_right h]

/-- Positivity characterization of `FinitaryDist.dirac`: `0 < dirac x z ↔ z = x`. -/
@[simp, grind =]
theorem pos_dirac_iff {x z : Z} : 0 < dirac x z ↔ z = x := by
  by_cases h : z = x
  · subst h; simp
  · rw [dirac_apply_of_ne h]
    exact ⟨fun hlt ↦ (lt_irrefl 0 hlt).elim, fun heq ↦ (h heq).elim⟩

/-- Support `Finset` of `dirac x` is `{x}`. -/
@[simp, grind =]
theorem supportFinset_dirac (x : Z) : (dirac x).supportFinset = {x} := by ext z; simp

/-- `toPMF` sends `FinitaryDist.dirac x` to `PMF.pure x`. -/
@[simp, grind =]
theorem toPMF_dirac (x : Z) : (dirac x).toPMF = PMF.pure x := by
  ext z
  by_cases h : z = x
  · subst h; simp
  · simp [dirac_apply_of_ne h, PMF.pure_apply_of_ne _ _ h]

private theorem tsum_mul_eq_sum_supportFinset (μ : FinitaryDist Z) (g : Z → ℝ) :
    (∑' z : Z, μ z * g z) = ∑ z ∈ μ.supportFinset, μ z * g z :=
  tsum_eq_sum fun _ hz ↦ by rw [μ.eq_zero_of_notMem_supportFinset hz, zero_mul]

/-- Kleisli mixture `(μ >>= f)(w) := ∑' z : Z, μ z * f z w` of a finitary distribution `μ` with a
finitary kernel `f : Z → FinitaryDist W`. -/
noncomputable def bind (μ : FinitaryDist Z) (f : Z → FinitaryDist W) : FinitaryDist W where
  toFun w := ∑' z : Z, μ z * f z w
  nonneg' := by
    intro w
    rw [tsum_mul_eq_sum_supportFinset]
    exact Finset.sum_nonneg fun z _ ↦ mul_nonneg (μ.nonneg z) ((f z).nonneg w)
  finite_support := by
    classical
    let S : Finset W := μ.supportFinset.biUnion fun z ↦ (f z).supportFinset
    refine S.finite_toSet.subset fun w hw ↦ ?_
    rw [Function.mem_support, tsum_mul_eq_sum_supportFinset] at hw
    by_contra hnot
    apply hw
    refine Finset.sum_eq_zero fun z hz ↦ ?_
    have hfw : w ∉ (f z).supportFinset := fun hmem ↦
      hnot (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨z, hz, hmem⟩))
    rw [(f z).eq_zero_of_notMem_supportFinset hfw, mul_zero]
  tsum_eq_one := by
    classical
    let S : Finset W := μ.supportFinset.biUnion fun z ↦ (f z).supportFinset
    have hzero : ∀ w ∉ S, (∑' z : Z, μ z * f z w) = 0 := fun w hw ↦ by
      rw [tsum_mul_eq_sum_supportFinset]
      refine Finset.sum_eq_zero fun z hz ↦ ?_
      have hfw : w ∉ (f z).supportFinset := fun hmem ↦ hw (Finset.mem_biUnion.mpr ⟨z, hz, hmem⟩)
      rw [(f z).eq_zero_of_notMem_supportFinset hfw, mul_zero]
    rw [tsum_eq_sum hzero]
    simp_rw [tsum_mul_eq_sum_supportFinset]
    rw [Finset.sum_comm]
    have hinner : ∀ z ∈ μ.supportFinset, ∑ w ∈ S, μ z * f z w = μ z := fun z hz ↦ by
      rw [← Finset.mul_sum]
      have hsub : (f z).supportFinset ⊆ S := fun w hw ↦ Finset.mem_biUnion.mpr ⟨z, hz, hw⟩
      have hsum1 : ∑ w ∈ S, f z w = ∑ w ∈ (f z).supportFinset, f z w :=
        (Finset.sum_subset hsub fun w _ hw ↦ (f z).eq_zero_of_notMem_supportFinset hw).symm
      rw [hsum1, (f z).sum_supportFinset_eq_one, mul_one]
    rw [Finset.sum_congr rfl hinner, μ.sum_supportFinset_eq_one]

/-- Pointwise evaluation of `FinitaryDist.bind` as an infinite series. -/
@[simp, grind =]
theorem bind_apply (μ : FinitaryDist Z) (f : Z → FinitaryDist W) (w : W) :
    μ.bind f w = ∑' z : Z, μ z * f z w := rfl

/-- Finite-sum representation of `μ.bind f w` over `μ.supportFinset`. -/
theorem bind_apply_eq_sum (μ : FinitaryDist Z) (f : Z → FinitaryDist W) (w : W) :
    μ.bind f w = ∑ z ∈ μ.supportFinset, μ z * f z w :=
  tsum_mul_eq_sum_supportFinset μ fun z ↦ f z w

/-- Support characterization of `FinitaryDist.bind`: an outcome `w` has strictly positive
probability under `μ.bind f` if and only if there exists `z` with `0 < μ z` and `0 < f z w`. -/
theorem pos_bind_iff {μ : FinitaryDist Z} {f : Z → FinitaryDist W} {w : W} :
    0 < μ.bind f w ↔ ∃ z : Z, 0 < μ z ∧ 0 < f z w := by
  rw [bind_apply_eq_sum]
  constructor
  · intro hpos
    by_contra! hall
    have hzero : ∑ z ∈ μ.supportFinset, μ z * f z w = 0 :=
      Finset.sum_eq_zero fun z hz ↦ by
        rw [le_antisymm (hall z (mem_supportFinset_iff.mp hz)) ((f z).nonneg w), mul_zero]
    linarith
  · rintro ⟨z, hz, hfw⟩
    exact lt_of_lt_of_le (mul_pos hz hfw)
      (Finset.single_le_sum (fun x _ ↦ mul_nonneg (μ.nonneg x) ((f x).nonneg w))
        (mem_supportFinset_iff.mpr hz))

/-- Support `Finset` of `μ.bind f` equals `μ.supportFinset.biUnion (fun z ↦ (f z).supportFinset)`
when `DecidableEq W` is available. -/
theorem supportFinset_bind [DecidableEq W] (μ : FinitaryDist Z) (f : Z → FinitaryDist W) :
    (μ.bind f).supportFinset = μ.supportFinset.biUnion fun z ↦ (f z).supportFinset := by
  ext w
  rw [mem_supportFinset_iff, pos_bind_iff]
  simp

/-- Left unit law for `FinitaryDist.bind` and `FinitaryDist.dirac`. -/
@[simp, grind =]
theorem dirac_bind (x : Z) (f : Z → FinitaryDist W) : (dirac x).bind f = f x := by
  ext w
  rw [bind_apply_eq_sum, supportFinset_dirac, Finset.sum_singleton, dirac_apply_self, one_mul]

/-- Right unit law for `FinitaryDist.bind` and `FinitaryDist.dirac`. -/
@[simp, grind =]
theorem bind_dirac (μ : FinitaryDist Z) : μ.bind dirac = μ := by
  ext z
  rw [bind_apply_eq_sum]
  by_cases hz : z ∈ μ.supportFinset
  · rw [Finset.sum_eq_single z (fun x _ hxz ↦ by rw [dirac_apply_of_ne hxz.symm, mul_zero])
      (fun hnot ↦ (hnot hz).elim), dirac_apply_self, mul_one]
  · rw [μ.eq_zero_of_notMem_supportFinset hz]
    exact Finset.sum_eq_zero fun x hx ↦ by
      rw [dirac_apply_of_ne (fun heq : z = x ↦ hz (heq ▸ hx)), mul_zero]

/-- Associativity law for `FinitaryDist.bind`. -/
theorem bind_assoc (μ : FinitaryDist Z) (f : Z → FinitaryDist W) (g : W → FinitaryDist U) :
    (μ.bind f).bind g = μ.bind (fun z ↦ (f z).bind g) := by
  classical
  ext u
  let S : Finset W := μ.supportFinset.biUnion fun z ↦ (f z).supportFinset
  have hsub : (μ.bind f).supportFinset ⊆ S := fun w hw ↦ by
    obtain ⟨z, hz, hfw⟩ := pos_bind_iff.mp (mem_supportFinset_iff.mp hw)
    exact Finset.mem_biUnion.mpr ⟨z, mem_supportFinset_iff.mpr hz, mem_supportFinset_iff.mpr hfw⟩
  rw [bind_apply_eq_sum, Finset.sum_subset hsub fun w _ hw ↦ by
    rw [(μ.bind f).eq_zero_of_notMem_supportFinset hw, zero_mul]]
  simp_rw [bind_apply_eq_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  rw [← Finset.mul_sum]
  congr 1
  have hsub_z : (f z).supportFinset ⊆ S := fun w hw ↦ Finset.mem_biUnion.mpr ⟨z, hz, hw⟩
  exact (Finset.sum_subset hsub_z fun w _ hw ↦ by
    rw [(f z).eq_zero_of_notMem_supportFinset hw, zero_mul]).symm

/-- Functorial pushforward `g <$> μ` of a finitary distribution `μ : FinitaryDist Z` along
`g : Z → W`. -/
noncomputable def map (g : Z → W) (μ : FinitaryDist Z) : FinitaryDist W :=
  μ.bind (fun z ↦ dirac (g z))

/-- Defining equation for `FinitaryDist.map` via `bind` and `dirac`. -/
theorem map_def (g : Z → W) (μ : FinitaryDist Z) : μ.map g = μ.bind (fun z ↦ dirac (g z)) := rfl

/-- Finite-sum formula for `(μ.map g) w`. -/
theorem map_apply_eq_sum [DecidableEq W] (g : Z → W) (μ : FinitaryDist Z) (w : W) :
    (μ.map g) w = ∑ z ∈ μ.supportFinset, if g z = w then μ z else 0 := by
  rw [map_def, bind_apply_eq_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  by_cases h : g z = w
  · subst h; simp
  · rw [dirac_apply_of_ne (Ne.symm h), mul_zero, ite_eq_right h]

/-- Support characterization of `FinitaryDist.map`: `0 < (μ.map g) w` holds if and only if there
exists `z : Z` with `0 < μ z` and `g z = w`. -/
theorem pos_map_iff {g : Z → W} {μ : FinitaryDist Z} {w : W} :
    0 < (μ.map g) w ↔ ∃ z : Z, 0 < μ z ∧ g z = w := by
  rw [map_def, pos_bind_iff]
  simp_rw [pos_dirac_iff, eq_comm (a := w)]

/-- Identity functor law for `FinitaryDist.map`. -/
@[simp, grind =]
theorem map_id (μ : FinitaryDist Z) : μ.map (id : Z → Z) = μ := μ.bind_dirac

/-- Composition law for `FinitaryDist.map`. -/
theorem map_comp (h : W → U) (g : Z → W) (μ : FinitaryDist Z) :
    (μ.map g).map h = μ.map (h ∘ g) := by
  rw [map_def, map_def, bind_assoc]; simp [map_def]

/-- `toPMF` commutes with `FinitaryDist.bind` and `PMF.bind`. -/
@[simp, grind =]
theorem toPMF_bind (μ : FinitaryDist Z) (f : Z → FinitaryDist W) :
    (μ.bind f).toPMF = μ.toPMF.bind (fun z ↦ (f z).toPMF) := by
  ext w
  rw [toPMF_apply, bind_apply_eq_sum, ENNReal.ofReal_sum_of_nonneg
    (fun z _ ↦ mul_nonneg (μ.nonneg z) ((f z).nonneg w)), PMF.bind_apply,
    tsum_eq_sum (s := μ.supportFinset)]
  · exact Finset.sum_congr rfl fun z _ ↦ by
      rw [ENNReal.ofReal_mul (μ.nonneg z), toPMF_apply, toPMF_apply]
  · intro z hz
    rw [toPMF_apply, μ.eq_zero_of_notMem_supportFinset hz, ENNReal.ofReal_zero, zero_mul]

/-- Event probability `μ(P) := ∑_{z ∈ P} μ(z)` of a subset `P : Set Z` under
`μ : FinitaryDist Z`. -/
noncomputable def probOf (μ : FinitaryDist Z) (P : Set Z) : ℝ :=
  ∑' z : Z, P.indicator μ z

/-- Defining equation for `FinitaryDist.probOf` via `Set.indicator`. -/
theorem probOf_def (μ : FinitaryDist Z) (P : Set Z) :
    μ.probOf P = ∑' z : Z, P.indicator μ z := rfl

/-- Conditional series formula for `μ.probOf P` when membership in `P` is decidable. -/
theorem probOf_eq_tsum_ite (μ : FinitaryDist Z) (P : Set Z) [DecidablePred (· ∈ P)] :
    μ.probOf P = ∑' z : Z, if z ∈ P then μ z else 0 :=
  tsum_congr fun z ↦ Set.indicator_apply P μ z

/-- Finite-sum representation of `μ.probOf P` over `μ.supportFinset`. -/
theorem probOf_eq_sum_supportFinset (μ : FinitaryDist Z) (P : Set Z) :
    μ.probOf P = ∑ z ∈ μ.supportFinset, P.indicator μ z :=
  tsum_eq_sum fun z hz ↦ by simp [Set.indicator_apply_eq_zero, μ.eq_zero_of_notMem_supportFinset hz]

/-- Every event probability `μ.probOf P` is nonnegative. -/
theorem probOf_nonneg (μ : FinitaryDist Z) (P : Set Z) : 0 ≤ μ.probOf P := by
  rw [probOf_eq_sum_supportFinset]
  exact Finset.sum_nonneg fun z _ ↦ Set.indicator_nonneg (fun x _ ↦ μ.nonneg x) z

/-- Complementary event probabilities sum to `1`: `μ.probOf P + μ.probOf Pᶜ = 1`. -/
theorem probOf_add_probOf_compl (μ : FinitaryDist Z) (P : Set Z) :
    μ.probOf P + μ.probOf Pᶜ = 1 := by
  rw [probOf_eq_sum_supportFinset, probOf_eq_sum_supportFinset, ← Finset.sum_add_distrib]
  have hcongr : ∀ z ∈ μ.supportFinset, P.indicator μ z + Pᶜ.indicator μ z = μ z := fun z _ ↦ by
    by_cases hz : z ∈ P <;> simp [hz]
  rw [Finset.sum_congr rfl hcongr, μ.sum_supportFinset_eq_one]

/-- Every event probability `μ.probOf P` is bounded above by `1`. -/
theorem probOf_le_one (μ : FinitaryDist Z) (P : Set Z) : μ.probOf P ≤ 1 := by
  linarith [μ.probOf_add_probOf_compl P, μ.probOf_nonneg Pᶜ]

/-- Monotonicity of `FinitaryDist.probOf` with respect to set inclusion. -/
theorem probOf_mono (μ : FinitaryDist Z) {P Q : Set Z} (hPQ : P ⊆ Q) :
    μ.probOf P ≤ μ.probOf Q := by
  rw [probOf_eq_sum_supportFinset, probOf_eq_sum_supportFinset]
  exact Finset.sum_le_sum fun z _ ↦ Set.indicator_le_indicator_of_subset hPQ (fun x ↦ μ.nonneg x) z

/-- Event probability of the empty set is `0`. -/
@[simp, grind =]
theorem probOf_empty (μ : FinitaryDist Z) : μ.probOf ∅ = 0 := by
  rw [probOf_eq_sum_supportFinset]; simp

/-- Event probability of `Set.univ` is `1`. -/
@[simp, grind =]
theorem probOf_univ (μ : FinitaryDist Z) : μ.probOf Set.univ = 1 := by
  rw [probOf_eq_sum_supportFinset]; simp

/-- Support characterization of probability-one events: `μ.probOf P = 1` holds if and only if
every outcome `z` with `0 < μ z` belongs to `P`. -/
theorem probOf_eq_one_iff (μ : FinitaryDist Z) (P : Set Z) :
    μ.probOf P = 1 ↔ ∀ z : Z, 0 < μ z → z ∈ P := by
  have hcompl : μ.probOf P = 1 ↔ μ.probOf Pᶜ = 0 := by
    have hadd := μ.probOf_add_probOf_compl P
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hcompl, probOf_eq_sum_supportFinset,
    Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦ Set.indicator_nonneg (fun x _ ↦ μ.nonneg x) z]
  refine ⟨fun h z hz ↦ ?_, fun h z hz ↦ ?_⟩
  · have h0 := h z (mem_supportFinset_iff.mpr hz)
    by_contra hnotP
    rw [Set.indicator_of_mem hnotP] at h0
    linarith
  · exact Set.indicator_of_notMem (not_not.mpr (h z (mem_supportFinset_iff.mp hz))) μ

end Basic

end FinitaryDist

/-- Canonical `Monad` instance on `FinitaryDist` with Dirac unit and Kleisli mixture bind. -/
noncomputable instance instMonadFinitaryDist : Monad FinitaryDist.{u} where
  pure := FinitaryDist.dirac
  bind := FinitaryDist.bind
  map := FinitaryDist.map

/-- `@[simp]` reduction for `pure` on `FinitaryDist`. -/
@[simp, grind =]
theorem pure_finitaryDist_eq_dirac {Z : Type u} (x : Z) :
    (pure x : FinitaryDist Z) = FinitaryDist.dirac x := rfl

/-- `@[simp]` reduction for `>>=` on `FinitaryDist`. -/
@[simp, grind =]
theorem bind_finitaryDist_eq_bind {Z W : Type u} (μ : FinitaryDist Z) (f : Z → FinitaryDist W) :
    (μ >>= f) = μ.bind f := rfl

/-- `@[simp]` reduction for `<$>` on `FinitaryDist`. -/
@[simp, grind =]
theorem map_finitaryDist_eq_map {Z W : Type u} (g : Z → W) (μ : FinitaryDist Z) :
    (g <$> μ) = μ.map g := rfl

/-- `FinitaryDist` satisfies the `LawfulMonad` laws. -/
instance instLawfulMonadFinitaryDist : LawfulMonad FinitaryDist.{u} :=
  LawfulMonad.mk' FinitaryDist.{u}
    (id_map := by exact fun μ ↦ FinitaryDist.map_id μ)
    (pure_bind := by exact fun x f ↦ FinitaryDist.dirac_bind x f)
    (bind_assoc := by exact fun μ f g ↦ FinitaryDist.bind_assoc μ f g)
    (bind_pure_comp := by exact fun _ _ ↦ rfl)

/-! ### 3. Section 5.1: Support-based `mustModality`, `quantMustModality`, and `efDist` -/

/-- Support-based Boolean must modality `⟨⋄ x ← μ⟩^{must} φ(x)` on `FinitaryDist Z`, evaluating to
`true` if and only if `φ z = true` holds for every outcome `z` in the support of `μ`. -/
noncomputable def mustModality {Z : Type u} (μ : FinitaryDist Z) (φ : Z → Bool) : Bool :=
  @decide (∀ z : Z, 0 < μ z → φ z = true) (Classical.propDecidable _)

/-- Defining equivalence for `mustModality`: `mustModality μ φ = true` holds if and only if
`∀ z, 0 < μ z → φ z = true`. -/
@[simp, grind =]
theorem mustModality_eq_true_iff {Z : Type u} (μ : FinitaryDist Z) (φ : Z → Bool) :
    mustModality μ φ = true ↔ ∀ z : Z, 0 < μ z → φ z = true :=
  @decide_eq_true_iff _ (Classical.propDecidable _)

/-- Refutation characterization of `mustModality`: `mustModality μ φ = false` holds if and only if
some outcome in the support of `μ` falsifies `φ`. -/
theorem mustModality_eq_false_iff {Z : Type u} (μ : FinitaryDist Z) (φ : Z → Bool) :
    mustModality μ φ = false ↔ ∃ z : Z, 0 < μ z ∧ φ z = false := by
  rw [Bool.eq_false_iff, Ne, mustModality_eq_true_iff]
  push Not
  simp only [Bool.not_eq_true]

/-- Probability-one characterization of `mustModality`: `mustModality μ φ = true` holds if and only
if the event `{z : Z | φ z = true}` has probability `1` under `μ`. -/
theorem mustModality_eq_true_iff_probOf_eq_one {Z : Type u} (μ : FinitaryDist Z) (φ : Z → Bool) :
    mustModality μ φ = true ↔ μ.probOf {z : Z | φ z = true} = 1 :=
  (mustModality_eq_true_iff μ φ).trans (μ.probOf_eq_one_iff {z : Z | φ z = true}).symm

/-- Exact After-Return identity for `mustModality` on `FinitaryDist.dirac`. -/
@[simp, grind =]
theorem mustModality_dirac {Z : Type u} (x : Z) (φ : Z → Bool) :
    mustModality (FinitaryDist.dirac x) φ = φ x := by
  refine Bool.eq_iff_iff.mpr ?_; simp

/-- Exact After-Bind identity for `mustModality` along `FinitaryDist.bind`. -/
@[simp, grind =]
theorem mustModality_bind {Z : Type u} {W : Type v} (μ : FinitaryDist Z)
    (f : Z → FinitaryDist W) (φ : W → Bool) :
    mustModality (μ.bind f) φ = mustModality μ (fun z ↦ mustModality (f z) φ) := by
  refine Bool.eq_iff_iff.mpr ?_
  simp only [mustModality_eq_true_iff, FinitaryDist.pos_bind_iff]
  exact ⟨fun h z hz w hfw ↦ h w ⟨z, hz, hfw⟩, fun h w ⟨z, hz, hfw⟩ ↦ h z hz w hfw⟩

/-- Naturality of `mustModality` along `FinitaryDist.map`. -/
@[simp, grind =]
theorem mustModality_map {Z : Type u} {W : Type v} (g : Z → W) (μ : FinitaryDist Z)
    (ψ : W → Bool) :
    mustModality (μ.map g) ψ = mustModality μ (ψ ∘ g) := by
  rw [FinitaryDist.map_def, mustModality_bind]; simp [Function.comp_def]

/-- Internal monotonicity of `mustModality` with respect to the Boolean Heyting algebra `Bool`. -/
theorem mustModality_internal_mono {Z : Type u} (μ : FinitaryDist Z) (φ₁ φ₂ : Z → Bool) :
    (⨅ z : Z, φ₁ z ⇨ φ₂ z) ≤ (mustModality μ φ₁ ⇨ mustModality μ φ₂) := by
  rw [le_himp_iff]
  cases hlhs : (⨅ z : Z, φ₁ z ⇨ φ₂ z) ⊓ mustModality μ φ₁ with
  | false => exact Bool.false_le _
  | true =>
    have hboth : (⨅ z : Z, φ₁ z ⇨ φ₂ z) = true ∧ mustModality μ φ₁ = true :=
      Bool.and_eq_true_iff.mp hlhs
    have hmust₂ : mustModality μ φ₂ = true := by
      rw [mustModality_eq_true_iff]
      intro z hz
      have hφ₁ : φ₁ z = true := (mustModality_eq_true_iff μ φ₁).mp hboth.2 z hz
      have himp_z : (⊤ : Bool) ≤ φ₁ z ⇨ φ₂ z := by
        simpa [hboth.1] using (iInf_le (fun x : Z ↦ φ₁ x ⇨ φ₂ x) z)
      have hle_z : φ₁ z ≤ φ₂ z := by simpa using le_himp_iff.mp himp_z
      exact Bool.eq_true_of_true_le (hφ₁ ▸ hle_z)
    rw [hmust₂]

/-- Bundled Boolean `MModality` structure on `mustModality` over `FinitaryDist`. -/
noncomputable def mustMModality : MModality FinitaryDist.{u} Bool where
  diamond := mustModality
  diamond_map := by exact fun g μ ψ ↦ mustModality_map g μ ψ
  after_return := by exact fun φ a ↦ (mustModality_dirac a φ).ge
  after_bind := by exact fun μ f φ ↦ (mustModality_bind μ f φ).ge
  internal_mono := by exact fun μ φ₁ φ₂ ↦ mustModality_internal_mono μ φ₁ φ₂

/-- Action of `mustMModality.diamond` coincides with `mustModality`. -/
@[simp, grind =]
theorem mustMModality_diamond {Z : Type u} (μ : FinitaryDist Z) (φ : Z → Bool) :
    mustMModality.diamond μ φ = mustModality μ φ := rfl

/-- Explicit termination-and-safety characterization of `mustMModality.liftWithDiv` on
divergence-extended distributions `FinitaryDist (WithDiv X)`: `ψ` holds under `liftWithDiv` if and
only if `.bot` has mass `0` and every convergent outcome `.val a` with positive mass satisfies
`ψ a = true`. -/
theorem mustMModality_liftWithDiv_eq_true_iff {X : Type u} (μ : FinitaryDist (WithDiv X))
    (ψ : X → Bool) :
    mustMModality.liftWithDiv μ ψ = true ↔
      μ .bot = 0 ∧ ∀ a : X, 0 < μ (.val a) → ψ a = true := by
  rw [MModality.liftWithDiv_def, mustMModality_diamond, mustModality_eq_true_iff]
  constructor
  · intro h
    refine ⟨?_, fun a ha ↦ by simpa using h (.val a) ha⟩
    by_contra hne
    have hbot := h .bot ((μ.pos_iff_ne_zero .bot).mpr hne)
    simp at hbot
  · rintro ⟨hbot, hval⟩ (_ | a) hpos
    · linarith
    · exact hval a hpos

/-! #### Quantitative `[0, 1]` support-infimum `M`-modality `quantMustModality` -/

/-- Quantitative `[0, 1]`-valued must modality `⟨⋄ x ← μ⟩^{must} φ(x) := inf {φ(z) | μ(z) > 0}`,
taking the infimum of `φ` across the support of `μ : FinitaryDist Z`. -/
noncomputable def quantMustModality {Z : Type u} (μ : FinitaryDist Z)
    (φ : Z → unitInterval) : unitInterval :=
  ⨅ z : {z : Z // 0 < μ z}, φ z.1

/-- Equivalence of `quantMustModality μ φ` with the set infimum `sInf (φ '' {z : Z | 0 < μ z})`
in `unitInterval`. -/
theorem quantMustModality_eq_sInf {Z : Type u} (μ : FinitaryDist Z)
    (φ : Z → unitInterval) :
    quantMustModality μ φ = sInf (φ '' {z : Z | 0 < μ z}) := by
  rw [quantMustModality, sInf_image, iInf_subtype]; rfl

/-- Because `μ` has finite nonempty support, `quantMustModality μ φ` is attained at some outcome
`z` with `0 < μ z`. -/
theorem exists_pos_eq_quantMustModality {Z : Type u} (μ : FinitaryDist Z)
    (φ : Z → unitInterval) :
    ∃ z : Z, 0 < μ z ∧ φ z = quantMustModality μ φ := by
  obtain ⟨z₀, hz₀, hmin⟩ := Finset.exists_min_image μ.supportFinset φ μ.supportFinset_nonempty
  have hpos₀ : 0 < μ z₀ := FinitaryDist.mem_supportFinset_iff.mp hz₀
  refine ⟨z₀, hpos₀, le_antisymm ?_ ?_⟩
  · exact le_iInf fun ⟨z, hz⟩ ↦ hmin z (FinitaryDist.mem_supportFinset_iff.mpr hz)
  · exact iInf_le (fun x : {w : Z // 0 < μ w} ↦ φ x.1) ⟨z₀, hpos₀⟩

/-- Real-valued coercion of `quantMustModality μ φ` coincides with the real set infimum
`sInf ((fun z ↦ (φ z : ℝ)) '' {z : Z | 0 < μ z})` over the nonempty support of `μ`. -/
theorem coe_quantMustModality_eq_sInf {Z : Type u} (μ : FinitaryDist Z)
    (φ : Z → unitInterval) :
    ((quantMustModality μ φ : unitInterval) : ℝ) =
      sInf ((fun z : Z ↦ ((φ z : unitInterval) : ℝ)) '' {z : Z | 0 < μ z}) := by
  obtain ⟨z₀, hz₀, hmin⟩ := exists_pos_eq_quantMustModality μ φ
  let S : Set ℝ := (fun z : Z ↦ ((φ z : unitInterval) : ℝ)) '' {z : Z | 0 < μ z}
  have hbdd : BddBelow S := ⟨0, by rintro _ ⟨z, _, rfl⟩; exact (φ z).2.1⟩
  have hmem : ((quantMustModality μ φ : unitInterval) : ℝ) ∈ S :=
    ⟨z₀, hz₀, congrArg Subtype.val hmin⟩
  refine le_antisymm (le_csInf ⟨_, hmem⟩ ?_) (csInf_le hbdd hmem)
  rintro _ ⟨z, hz, rfl⟩
  exact Subtype.mk_le_mk.mp (iInf_le (fun x : {w : Z // 0 < μ w} ↦ φ x.1) ⟨z, hz⟩)

/-- Exact After-Return identity for `quantMustModality` on `FinitaryDist.dirac`. -/
@[simp, grind =]
theorem quantMustModality_dirac {Z : Type u} (a : Z) (φ : Z → unitInterval) :
    quantMustModality (FinitaryDist.dirac a) φ = φ a := by
  refine le_antisymm ?_ ?_
  · exact iInf_le (fun z : {z : Z // 0 < FinitaryDist.dirac a z} ↦ φ z.1) ⟨a, by simp⟩
  · refine le_iInf fun ⟨z, hz⟩ ↦ ?_
    change φ a ≤ φ z
    rw [FinitaryDist.pos_dirac_iff.mp hz]

/-- Exact After-Bind identity for `quantMustModality` along `FinitaryDist.bind`. -/
@[simp, grind =]
theorem quantMustModality_bind {Z : Type u} {W : Type v} (μ : FinitaryDist Z)
    (f : Z → FinitaryDist W) (φ : W → unitInterval) :
    quantMustModality (μ.bind f) φ =
      quantMustModality μ (fun z ↦ quantMustModality (f z) φ) := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun ⟨z, hz⟩ ↦ le_iInf fun ⟨w, hfw⟩ ↦ ?_
    exact iInf_le (fun y : {y : W // 0 < (μ.bind f) y} ↦ φ y.1)
      ⟨w, FinitaryDist.pos_bind_iff.mpr ⟨z, hz, hfw⟩⟩
  · refine le_iInf fun ⟨w, hw⟩ ↦ ?_
    obtain ⟨z, hz, hfw⟩ := FinitaryDist.pos_bind_iff.mp hw
    exact (iInf_le (fun x : {x : Z // 0 < μ x} ↦ quantMustModality (f x.1) φ) ⟨z, hz⟩).trans
      (iInf_le (fun y : {y : W // 0 < f z y} ↦ φ y.1) ⟨w, hfw⟩)

/-- Naturality of `quantMustModality` along `FinitaryDist.map`. -/
@[simp, grind =]
theorem quantMustModality_map {Z : Type u} {W : Type v} (g : Z → W) (μ : FinitaryDist Z)
    (ψ : W → unitInterval) :
    quantMustModality (μ.map g) ψ = quantMustModality μ (ψ ∘ g) := by
  rw [FinitaryDist.map_def, quantMustModality_bind]; simp [Function.comp_def]

/-- Internal monotonicity of `quantMustModality` with respect to Gödel implication on
`unitInterval`. -/
theorem quantMustModality_internal_mono {Z : Type u} (μ : FinitaryDist Z)
    (φ₁ φ₂ : Z → unitInterval) :
    (⨅ z : Z, φ₁ z ⇨ φ₂ z) ≤ (quantMustModality μ φ₁ ⇨ quantMustModality μ φ₂) := by
  rw [le_himp_iff]
  refine le_iInf fun ⟨z, hz⟩ ↦ ?_
  have h1 : (⨅ x : Z, φ₁ x ⇨ φ₂ x) ≤ φ₁ z ⇨ φ₂ z := iInf_le _ z
  have h2 : quantMustModality μ φ₁ ≤ φ₁ z :=
    iInf_le (fun x : {w : Z // 0 < μ w} ↦ φ₁ x.1) ⟨z, hz⟩
  exact (inf_le_inf h1 h2).trans (CompleteHeytingPrealgebra.himp_inf_le (φ₁ z) (φ₂ z))

/-- Bundled quantitative `MModality` structure on `quantMustModality` over `FinitaryDist` and
`unitInterval`. -/
noncomputable def quantMustMModality : MModality FinitaryDist.{u} unitInterval where
  diamond := quantMustModality
  diamond_map := by exact fun g μ ψ ↦ quantMustModality_map g μ ψ
  after_return := by exact fun φ a ↦ (quantMustModality_dirac a φ).ge
  after_bind := by exact fun μ f φ ↦ (quantMustModality_bind μ f φ).ge
  internal_mono := by exact fun μ φ₁ φ₂ ↦ quantMustModality_internal_mono μ φ₁ φ₂

/-- Action of `quantMustMModality.diamond` coincides with `quantMustModality`. -/
@[simp, grind =]
theorem quantMustMModality_diamond {Z : Type u} (μ : FinitaryDist Z) (φ : Z → unitInterval) :
    quantMustMModality.diamond μ φ = quantMustModality μ φ := rfl

/-! #### Evidenced frames `efDist` and `efInternalDist` -/

/-- Finitary-distribution monadic core `(Code, FinitaryDist (WithDiv Code), Bool, ⋄_{must})`
associated to an effectful application `app₀ : Code → Code → FinitaryDist (WithDiv Code)`. -/
noncomputable def distCore {Code : Type u} (app₀ : Code → Code → FinitaryDist (WithDiv Code)) :
    MonadicCore Code (FinitaryDist (WithDiv Code)) Bool :=
  MonadicCore.ofPartialMModality app₀ mustMModality

/-- Underlying code application of `distCore app₀`. -/
@[simp, grind =]
theorem distCore_app {Code : Type u} (app₀ : Code → Code → FinitaryDist (WithDiv Code))
    (e c : Code) : (distCore app₀).app e c = app₀ e c := rfl

/-- Underlying postcondition transformer of `distCore app₀`. -/
@[simp, grind =]
theorem distCore_afterApp {Code : Type u} (app₀ : Code → Code → FinitaryDist (WithDiv Code))
    (μ : FinitaryDist (WithDiv Code)) (ψ : Code → Bool) :
    (distCore app₀).afterApp μ ψ = mustMModality.liftWithDiv μ ψ := rfl

/-- The finitary-distribution evidenced frame `EF_dist` induced by `distCore app₀`, with Boolean
propositions `Code → Bool` and deterministic evidence codes `Code`. -/
noncomputable def efDist {Code : Type u} (app₀ : Code → Code → FinitaryDist (WithDiv Code)) :
    EvidencedFrame.{u, u} :=
  (distCore app₀).toEvidencedFrame

/-- Uniform refinement characterization of entailment in `efDist app₀`: `φ -[e]-> ψ` holds if and
only if for every input code `c` with `φ c = true`, `mustMModality.liftWithDiv (app₀ e c) ψ = true`
holds. -/
theorem entails_efDist_iff {Code : Type u} (app₀ : Code → Code → FinitaryDist (WithDiv Code))
    (φ : Code → Bool) (e : Code) (ψ : Code → Bool) :
    (efDist app₀).Entails φ e ψ ↔
      ∀ c : Code, φ c = true → mustMModality.liftWithDiv (app₀ e c) ψ = true := by
  change (∀ c : Code, φ c ≤ mustMModality.liftWithDiv (app₀ e c) ψ) ↔ _
  refine forall_congr' fun c ↦ ?_
  cases φ c
  · simp
  · exact ⟨fun h _ ↦ Bool.eq_true_of_true_le h, fun h ↦ (h rfl).ge⟩

/-- Explicit probability-one termination and support-safety characterization of entailment in
`efDist app₀`: `φ -[e]-> ψ` holds if and only if whenever `φ c = true`, `app₀ e c` assigns zero
mass to divergence `.bot` and every convergent output `a` with positive mass satisfies
`ψ a = true`. -/
theorem entails_efDist_iff_bot_eq_zero_and_pos {Code : Type u}
    (app₀ : Code → Code → FinitaryDist (WithDiv Code))
    (φ : Code → Bool) (e : Code) (ψ : Code → Bool) :
    (efDist app₀).Entails φ e ψ ↔
      ∀ c : Code, φ c = true →
        app₀ e c .bot = 0 ∧ ∀ a : Code, 0 < app₀ e c (.val a) → ψ a = true := by
  simp_rw [entails_efDist_iff, mustMModality_liftWithDiv_eq_true_iff]

/-- Whenever `(Code, app₀)` is a monadic combinatory algebra over `PartialMonad FinitaryDist`,
`efDist app₀` is a reflexive and transitive evidenced frame (`IsPreorderEvidencedFrame`). -/
instance instIsPreorderEvidencedFrameEfDist {Code : Type u}
    (app₀ : Code → Code → PartialMonad FinitaryDist Code)
    [IsMonadicCombinatoryAlgebra Code (PartialMonad FinitaryDist) app₀] :
    (efDist app₀).IsPreorderEvidencedFrame :=
  MonadicCore.instIsPreorderEvidencedFrameOfPartialMModality app₀ mustMModality

/-- Lift a deterministic partial outcome `PartialMonad Id X` into `PartialMonad FinitaryDist X`
via `FinitaryDist.dirac`. -/
noncomputable def liftPartialIdToDist {X : Type u} (z : PartialMonad Id X) :
    PartialMonad FinitaryDist X :=
  FinitaryDist.dirac (z : WithDiv X)

/-- Lift a deterministic partial code application `Code → Code → PartialMonad Id Code` to a
finitary-distribution code application via `FinitaryDist.dirac`. -/
noncomputable def diracDistApp {Code : Type u}
    (appDet : Code → Code → PartialMonad Id Code) (e c : Code) :
    PartialMonad FinitaryDist Code :=
  liftPartialIdToDist (appDet e c)

private theorem liftPartialIdToDist_pure {X : Type u} (x : X) :
    liftPartialIdToDist (pure x : PartialMonad Id X) =
      (pure x : PartialMonad FinitaryDist X) :=
  rfl

private theorem liftPartialIdToDist_bind {X Y : Type u}
    (z : PartialMonad Id X) (f : X → PartialMonad Id Y) :
    liftPartialIdToDist (z >>= f) =
      liftPartialIdToDist z >>= fun x ↦ liftPartialIdToDist (f x) := by
  let k : WithDiv X → FinitaryDist (WithDiv Y) := fun
    | .bot => FinitaryDist.dirac .bot
    | .val x => FinitaryDist.dirac (f x : WithDiv Y)
  rcases hz : (z : WithDiv X) with _ | x
  · have hz' : z = (.bot : PartialMonad Id X) := hz
    subst hz'
    exact (FinitaryDist.dirac_bind (.bot : WithDiv X) k).symm
  · have hz' : z = (pure x : PartialMonad Id X) := hz
    subst hz'
    exact (FinitaryDist.dirac_bind (.val x : WithDiv X) k).symm

/-- Any monadic combinatory algebra over `PartialMonad Id` (such as Kleene's partial recursive
algebra `kleenePartialApp` on `ℕ`) canonically lifts via `diracDistApp` to a monadic combinatory
algebra over `PartialMonad FinitaryDist`. -/
instance instIsMonadicCombinatoryAlgebraDiracDistApp {Code : Type u}
    (appDet : Code → Code → PartialMonad Id Code)
    [IsMonadicCombinatoryAlgebra Code (PartialMonad Id) appDet] :
    IsMonadicCombinatoryAlgebra Code (PartialMonad FinitaryDist) (diracDistApp appDet) where
  exists_k := by
    obtain ⟨kComb, k₁, hk₀, hk₁⟩ :=
      IsMonadicCombinatoryAlgebra.exists_k (M := PartialMonad Id) (app := appDet)
    exact ⟨kComb, k₁, fun a ↦ (congrArg liftPartialIdToDist (hk₀ a)).trans
      (liftPartialIdToDist_pure (k₁ a)),
      fun a b ↦ (congrArg liftPartialIdToDist (hk₁ a b)).trans (liftPartialIdToDist_pure a)⟩
  exists_s := by
    obtain ⟨sComb, s₁, s₂, hs₀, hs₁, hs₂⟩ :=
      IsMonadicCombinatoryAlgebra.exists_s (M := PartialMonad Id) (app := appDet)
    refine ⟨sComb, s₁, s₂,
      fun a ↦ (congrArg liftPartialIdToDist (hs₀ a)).trans (liftPartialIdToDist_pure (s₁ a)),
      fun a b ↦ (congrArg liftPartialIdToDist (hs₁ a b)).trans
        (liftPartialIdToDist_pure (s₂ a b)),
      fun a b c ↦ ?_⟩
    change liftPartialIdToDist (appDet (s₂ a b) c) = _
    rw [hs₂ a b c, liftPartialIdToDist_bind]
    congr 1
    funext x
    exact liftPartialIdToDist_bind (appDet b c) (fun y ↦ appDet x y)

/-- Carrier `Code* := D_fin(Code)` of finitary distributions over deterministic codes, used in the
internal-law variant of `efDist`. -/
abbrev DistCode (Code : Type u) : Type u := FinitaryDist Code

/-- Internal-law monadic core over distributional codes `DistCode Code = FinitaryDist Code` with
application `appStar : DistCode Code → DistCode Code → FinitaryDist (WithDiv (DistCode Code))`. -/
noncomputable def internalDistCore {Code : Type u}
    (appStar : DistCode Code → DistCode Code → FinitaryDist (WithDiv (DistCode Code))) :
    MonadicCore (DistCode Code) (FinitaryDist (WithDiv (DistCode Code))) Bool :=
  distCore appStar

/-- Internal-law evidenced frame whose propositions `(DistCode Code) → Bool` express Boolean
constraints on the internal finitary distribution carried by a distributional code. -/
noncomputable def efInternalDist {Code : Type u}
    (appStar : DistCode Code → DistCode Code → FinitaryDist (WithDiv (DistCode Code))) :
    EvidencedFrame.{u, u} :=
  efDist appStar

/-- Entailment characterization for the internal-law evidenced frame `efInternalDist`. -/
theorem entails_efInternalDist_iff {Code : Type u}
    (appStar : DistCode Code → DistCode Code → FinitaryDist (WithDiv (DistCode Code)))
    (φ : DistCode Code → Bool) (e : DistCode Code) (ψ : DistCode Code → Bool) :
    (efInternalDist appStar).Entails φ e ψ ↔
      ∀ ν : DistCode Code, φ ν = true →
        appStar e ν .bot = 0 ∧ ∀ μ : DistCode Code, 0 < appStar e ν (.val μ) → ψ μ = true :=
  entails_efDist_iff_bot_eq_zero_and_pos appStar φ e ψ

/-- Whenever `(DistCode Code, appStar)` is a monadic combinatory algebra over
`PartialMonad FinitaryDist`, `efInternalDist appStar` is a reflexive and transitive evidenced
frame (`IsPreorderEvidencedFrame`), without requiring `Code` or `DistCode Code` to be countable. -/
instance instIsPreorderEvidencedFrameEfInternalDist {Code : Type u}
    (appStar : DistCode Code → DistCode Code → PartialMonad FinitaryDist (DistCode Code))
    [IsMonadicCombinatoryAlgebra (DistCode Code) (PartialMonad FinitaryDist) appStar] :
    (efInternalDist appStar).IsPreorderEvidencedFrame :=
  instIsPreorderEvidencedFrameEfDist appStar

/-- Numerical threshold predicate `P_{E, p} : DistCode Code → Bool` on internal laws, evaluating to
`true` at `ν ∈ D_fin(Code)` if and only if `∑_{x ∈ E} ν(x) ≥ p`. -/
noncomputable def internalLawThreshold {Code : Type u} (E : Set Code) (p : unitInterval)
    (ν : FinitaryDist Code) : Bool :=
  @decide ((p : ℝ) ≤ ν.probOf E) (Classical.propDecidable _)

/-- Defining equivalence for `internalLawThreshold`: `P_{E, p}(ν) = true` holds if and only if
`(p : ℝ) ≤ ν.probOf E`. -/
@[simp, grind =]
theorem internalLawThreshold_eq_true_iff {Code : Type u} (E : Set Code) (p : unitInterval)
    (ν : FinitaryDist Code) :
    internalLawThreshold E p ν = true ↔ (p : ℝ) ≤ ν.probOf E :=
  @decide_eq_true_iff _ (Classical.propDecidable _)

/-- At threshold `p = 0`, `internalLawThreshold E 0 ν` holds identically for every `ν`. -/
@[simp, grind =]
theorem internalLawThreshold_zero {Code : Type u} (E : Set Code) (ν : FinitaryDist Code) :
    internalLawThreshold E 0 ν = true :=
  (internalLawThreshold_eq_true_iff E 0 ν).mpr (ν.probOf_nonneg E)

/-- At threshold `p = 1`, `internalLawThreshold E 1 ν = true` holds if and only if every code in
the support of `ν` lies in `E`. -/
theorem internalLawThreshold_one_eq_true_iff {Code : Type u} (E : Set Code)
    (ν : FinitaryDist Code) :
    internalLawThreshold E 1 ν = true ↔ ∀ x : Code, 0 < ν x → x ∈ E := by
  rw [internalLawThreshold_eq_true_iff, ← ν.probOf_eq_one_iff E]
  exact ⟨fun h ↦ le_antisymm (ν.probOf_le_one E) h, fun h ↦ by simp [h]⟩

/-- Monotonicity of `internalLawThreshold` in the event `E` and antitonicity in the threshold
`p`. -/
theorem internalLawThreshold_mono {Code : Type u} {E₁ E₂ : Set Code} (hE : E₁ ⊆ E₂)
    {p₁ p₂ : unitInterval} (hp : p₂ ≤ p₁) (ν : FinitaryDist Code) :
    internalLawThreshold E₁ p₁ ν ≤ internalLawThreshold E₂ p₂ ν := by
  cases h : internalLawThreshold E₁ p₁ ν with
  | false => exact Bool.false_le _
  | true =>
    have h1 : (p₁ : ℝ) ≤ ν.probOf E₁ := (internalLawThreshold_eq_true_iff E₁ p₁ ν).mp h
    have h2 : (p₂ : ℝ) ≤ ν.probOf E₂ :=
      (Subtype.mk_le_mk.mp hp).trans (h1.trans (ν.probOf_mono hE))
    rw [(internalLawThreshold_eq_true_iff E₂ p₂ ν).mpr h2]

/-! ### 4. Section 5.2: Pushforward finitary laws, almost-sure invariance, and must bridge -/

/-- `Finite` instance on `WithDiv X` inherited from `Finite X`. -/
instance WithDiv.instFinite {X : Type u} [Finite X] : Finite (WithDiv X) :=
  Finite.of_equiv (Option X) WithDiv.equivOption.symm

section PushLaws

variable {R : Type u} [MeasurableSpace R] (ρ : Measure R) [IsProbabilityMeasure ρ]

/-- Pushforward output law `push(m) : WithDiv X → unitInterval` of a measurable tape computation
`m : TapeM R X` under a probability measure `ρ`, assigning `ρ.real {r : R | m r = z}` to each
divergence-extended outcome `z : WithDiv X`. -/
noncomputable def pushLaw {X : Type v} (m : TapeM R X) (z : WithDiv X) : unitInterval :=
  ⟨ρ.real {r : R | m r = z}, measureReal_nonneg, measureReal_le_one⟩

/-- Real-valued coercion of `pushLaw ρ m z` equals `ρ.real {r : R | m r = z}`. -/
@[simp, norm_cast, grind =]
theorem coe_pushLaw {X : Type v} (m : TapeM R X) (z : WithDiv X) :
    ((pushLaw ρ m z : unitInterval) : ℝ) = ρ.real {r : R | m r = z} := rfl

/-- Compatibility of `pushLaw` with the pushforward outcome measure `tapeLaw`:
`(pushLaw ρ m z : ℝ)` equals the singleton mass `(tapeLaw ρ m).real {z}`. -/
theorem pushLaw_eq_tapeLaw_real {X : Type v} (m : TapeM R X) (z : WithDiv X) :
    ((pushLaw ρ m z : unitInterval) : ℝ) = (tapeLaw ρ m).real {z} :=
  (tapeLaw_real_apply ρ m {z}).symm

/-- `pushLaw` of `TapeM.pure x` concentrates mass `1` on `.val x` and `0` elsewhere. -/
theorem coe_pushLaw_pure {X : Type v} [DecidableEq X] (x : X) (z : WithDiv X) :
    ((pushLaw ρ (TapeM.pure x) z : unitInterval) : ℝ) = if z = .val x then 1 else 0 := by
  rw [coe_pushLaw]
  by_cases hz : z = .val x
  · subst hz
    have huniv : {r : R | (TapeM.pure x : TapeM R X) r = .val x} = Set.univ := by ext r; simp
    rw [huniv, probReal_univ, ite_eq_left rfl]
  · have hemp : {r : R | (TapeM.pure x : TapeM R X) r = z} = ∅ := by ext r; simp [Ne.symm hz]
    rw [hemp, measureReal_empty, ite_eq_right hz]

/-- Over a countable outcome space `X`, the real-valued indicator sum of `pushLaw ρ m` across any
subset `Q : Set (WithDiv X)` equals the pushforward probability `ρ.real {r : R | m r ∈ Q}`. -/
theorem tsum_indicator_pushLaw_eq_measureReal {X : Type v} [Countable X] (m : TapeM R X)
    (Q : Set (WithDiv X)) :
    (∑' z : WithDiv X, Q.indicator (fun z ↦ (pushLaw ρ m z : ℝ)) z) =
      ρ.real {r : R | m r ∈ Q} := by
  let g : WithDiv X → ℝ := Q.indicator (fun _ ↦ (1 : ℝ))
  have hg : Integrable g (tapeLaw ρ m) :=
    (integrable_const (1 : ℝ)).mono' Measurable.of_discrete.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ↦ by by_cases hz : z ∈ Q <;> simp [g, hz])
  have hmeas : MeasurableSet Q := trivial
  have hint : ∫ z : WithDiv X, g z ∂(tapeLaw ρ m) = ρ.real {r : R | m r ∈ Q} := by
    rw [integral_indicator hmeas]; simp [tapeLaw_real_apply, Set.preimage]
  rw [← hint, integral_countable hg]
  refine tsum_congr fun z ↦ ?_
  by_cases hz : z ∈ Q
  · simp [g, hz]; rfl
  · simp [g, hz]

/-- Over any countable outcome space `X`, the outcome probabilities `pushLaw ρ m z` sum to `1`
across `WithDiv X`. -/
theorem tsum_pushLaw_eq_one {X : Type v} [Countable X] (m : TapeM R X) :
    (∑' z : WithDiv X, (pushLaw ρ m z : ℝ)) = 1 := by
  simpa using tsum_indicator_pushLaw_eq_measureReal ρ m Set.univ

/-- Whenever `pushLaw ρ m` has finite support over a countable outcome space `X`, it packages into
a finitary distribution `pushFinitaryDist ρ m hfin : FinitaryDist (WithDiv X)`. -/
noncomputable def pushFinitaryDist {X : Type v} [Countable X] (m : TapeM R X)
    (hfin : (Function.support (fun z : WithDiv X ↦ (pushLaw ρ m z : ℝ))).Finite) :
    FinitaryDist (WithDiv X) :=
  FinitaryDist.ofUnitInterval (pushLaw ρ m) hfin (tsum_pushLaw_eq_one ρ m)

/-- Pointwise evaluation of `pushFinitaryDist ρ m hfin` equals `ρ.real {r : R | m r = z}`. -/
@[simp, grind =]
theorem pushFinitaryDist_apply {X : Type v} [Countable X] (m : TapeM R X)
    (hfin : (Function.support (fun z : WithDiv X ↦ (pushLaw ρ m z : ℝ))).Finite) (z : WithDiv X) :
    pushFinitaryDist ρ m hfin z = ρ.real {r : R | m r = z} := rfl

/-- `applyUnit` on `pushFinitaryDist ρ m hfin` recovers `pushLaw ρ m`. -/
@[simp, grind =]
theorem applyUnit_pushFinitaryDist {X : Type v} [Countable X] (m : TapeM R X)
    (hfin : (Function.support (fun z : WithDiv X ↦ (pushLaw ρ m z : ℝ))).Finite) :
    (pushFinitaryDist ρ m hfin).applyUnit = pushLaw ρ m := by ext z; rfl

/-- Event probability `(pushFinitaryDist ρ m hfin).probOf Q` equals `ρ.real {r : R | m r ∈ Q}`. -/
@[simp, grind =]
theorem probOf_pushFinitaryDist {X : Type v} [Countable X] (m : TapeM R X)
    (hfin : (Function.support (fun z : WithDiv X ↦ (pushLaw ρ m z : ℝ))).Finite)
    (Q : Set (WithDiv X)) :
    (pushFinitaryDist ρ m hfin).probOf Q = ρ.real {r : R | m r ∈ Q} :=
  tsum_indicator_pushLaw_eq_measureReal ρ m Q

/-- Automatic finitary pushforward distribution `pushFinitaryDistOfFinite ρ m` when the outcome
type `X` is finite (`[Finite X]`). -/
noncomputable def pushFinitaryDistOfFinite {X : Type v} [Finite X] (m : TapeM R X) :
    FinitaryDist (WithDiv X) :=
  let _ : Countable X := Finite.to_countable
  pushFinitaryDist ρ m (Set.toFinite _)

/-- Pointwise evaluation of `pushFinitaryDistOfFinite ρ m` equals `ρ.real {r : R | m r = z}`. -/
@[simp, grind =]
theorem pushFinitaryDistOfFinite_apply {X : Type v} [Finite X] (m : TapeM R X) (z : WithDiv X) :
    pushFinitaryDistOfFinite ρ m z = ρ.real {r : R | m r = z} := rfl

/-- Event probability of `pushFinitaryDistOfFinite ρ m` on `Q` equals
`ρ.real {r : R | m r ∈ Q}`. -/
@[simp, grind =]
theorem probOf_pushFinitaryDistOfFinite {X : Type v} [Finite X] (m : TapeM R X)
    (Q : Set (WithDiv X)) :
    (pushFinitaryDistOfFinite ρ m).probOf Q = ρ.real {r : R | m r ∈ Q} := by
  let _ : Countable X := Finite.to_countable
  exact probOf_pushFinitaryDist ρ m (Set.toFinite _) Q

/-- Almost-sure invariance of `pushLaw`: if two tape computations `m, n : TapeM R X` agree
`ρ`-almost everywhere, then `pushLaw ρ m = pushLaw ρ n`. -/
theorem pushLaw_eq_of_ae_eq {X : Type v} {m n : TapeM R X}
    (hae : (m : R → WithDiv X) =ᵐ[ρ] (n : R → WithDiv X)) : pushLaw ρ m = pushLaw ρ n := by
  ext z
  rw [coe_pushLaw, coe_pushLaw, Measure.real, Measure.real]
  congr 1
  exact measure_congr (hae.mono fun r (hr : m r = n r) ↦ by change m r = z ↔ n r = z; rw [hr])

/-- Almost-sure invariance of `pushFinitaryDist`: computations agreeing `ρ`-almost everywhere
induce the exact same `FinitaryDist`. -/
theorem pushFinitaryDist_eq_of_ae_eq {X : Type v} [Countable X] {m n : TapeM R X}
    (hae : (m : R → WithDiv X) =ᵐ[ρ] (n : R → WithDiv X))
    (hfin_m : (Function.support (fun z : WithDiv X ↦ (pushLaw ρ m z : ℝ))).Finite)
    (hfin_n : (Function.support (fun z : WithDiv X ↦ (pushLaw ρ n z : ℝ))).Finite) :
    pushFinitaryDist ρ m hfin_m = pushFinitaryDist ρ n hfin_n := by
  ext z
  exact congrArg (fun f : WithDiv X → unitInterval ↦ (f z : ℝ)) (pushLaw_eq_of_ae_eq ρ hae)

end PushLaws

private theorem fin2_ne_one_sub (b : Fin 2) : b ≠ 1 - b := by fin_cases b <;> decide

/-- Strict coarseness of equality in law relative to almost-sure equality on
`(StreamTape, fairStreamMeasure)`: reading bit `r 0` versus reading its complement `1 - r 0`
produces identical output laws (`pushLaw` and `pushFinitaryDistOfFinite`), yet the two tape
computations disagree at every stream (`fairStreamMeasure {r | m r = n r} = 0`) and hence are not
`fairStreamMeasure`-almost-surely equal. -/
theorem exists_streamTape_pushLaw_eq_not_ae_eq :
    ∃ m n : TapeM StreamTape (Fin 2),
      pushLaw fairStreamMeasure m = pushLaw fairStreamMeasure n ∧
      pushFinitaryDistOfFinite fairStreamMeasure m =
        pushFinitaryDistOfFinite fairStreamMeasure n ∧
      fairStreamMeasure {r : StreamTape | m r = n r} = 0 ∧
      ¬ ((m : StreamTape → WithDiv (Fin 2)) =ᵐ[fairStreamMeasure]
          (n : StreamTape → WithDiv (Fin 2))) := by
  let m : TapeM StreamTape (Fin 2) :=
    ⟨fun r ↦ .val (r 0), Measurable.of_discrete.comp (measurable_pi_apply (0 : ℕ))⟩
  let n : TapeM StreamTape (Fin 2) := reindexTapeM bitFlip measurable_bitFlip m
  have hlaw_meas : tapeLaw fairStreamMeasure m = tapeLaw fairStreamMeasure n := by
    rw [tapeLaw_reindexTapeM measurable_bitFlip fairStreamMeasure m,
      pushTapeMeasure_bitFlip_fairStreamMeasure]
  have hpush : pushLaw fairStreamMeasure m = pushLaw fairStreamMeasure n := by
    ext z; rw [pushLaw_eq_tapeLaw_real, pushLaw_eq_tapeLaw_real, hlaw_meas]
  have hdist : pushFinitaryDistOfFinite fairStreamMeasure m =
      pushFinitaryDistOfFinite fairStreamMeasure n := by
    ext z; exact congrArg (fun f : WithDiv (Fin 2) → unitInterval ↦ (f z : ℝ)) hpush
  have hemp : {r : StreamTape | m r = n r} = ∅ := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, m, n,
      reindexTapeM_apply, bitFlip_apply, WithDiv.val.injEq]
    exact fin2_ne_one_sub (r 0)
  have hzero : fairStreamMeasure {r : StreamTape | m r = n r} = 0 := by rw [hemp, measure_empty]
  have hnot_ae : ¬ ((m : StreamTape → WithDiv (Fin 2)) =ᵐ[fairStreamMeasure]
      (n : StreamTape → WithDiv (Fin 2))) := by
    intro hae
    have hcompl : {r : StreamTape | m r ≠ n r} = Set.univ := by
      rw [← Set.compl_ofPred, hemp, Set.compl_empty]
    have hnull : fairStreamMeasure {r : StreamTape | m r ≠ n r} = 0 := ae_iff.mp hae
    rw [hcompl, measure_univ] at hnull
    exact one_ne_zero hnull
  exact ⟨m, n, hpush, hdist, hzero, hnot_ae⟩

/-! #### Support-based must judgment `SatisfiesMust` and probability-one bridge -/

/-- Classical Boolean characteristic predicate `1_P : X → Bool` of a subset `P : Set X`. -/
noncomputable def crispBoolPred {X : Type u} (P : Set X) (x : X) : Bool :=
  @decide (x ∈ P) (Classical.propDecidable _)

/-- `crispBoolPred P x = true` holds if and only if `x ∈ P`. -/
@[simp, grind =]
theorem crispBoolPred_eq_true_iff {X : Type u} (P : Set X) (x : X) :
    crispBoolPred P x = true ↔ x ∈ P :=
  @decide_eq_true_iff _ (Classical.propDecidable _)

/-- Support-based must satisfaction `μ ⊨_{must} P` for a finitary distribution
`μ : FinitaryDist (WithDiv X)` and an outcome subset `P : Set (WithDiv X)`, requiring `z ∈ P` for
every outcome `z` with `0 < μ z`. -/
def SatisfiesMust {X : Type u} (μ : FinitaryDist (WithDiv X)) (P : Set (WithDiv X)) : Prop :=
  ∀ z : WithDiv X, 0 < μ z → z ∈ P

/-- Unfolding characterization of `SatisfiesMust`. -/
theorem satisfiesMust_def {X : Type u} (μ : FinitaryDist (WithDiv X)) (P : Set (WithDiv X)) :
    SatisfiesMust μ P ↔ ∀ z : WithDiv X, 0 < μ z → z ∈ P := Iff.rfl

/-- Probability-one characterization of `SatisfiesMust`: `μ ⊨_{must} P` holds if and only if
`μ.probOf P = 1`. -/
theorem satisfiesMust_iff_probOf_eq_one {X : Type u} (μ : FinitaryDist (WithDiv X))
    (P : Set (WithDiv X)) :
    SatisfiesMust μ P ↔ μ.probOf P = 1 :=
  (μ.probOf_eq_one_iff P).symm

/-- Equivalence between `SatisfiesMust μ P` and `mustModality μ (crispBoolPred P) = true`. -/
theorem satisfiesMust_iff_mustModality_eq_true {X : Type u} (μ : FinitaryDist (WithDiv X))
    (P : Set (WithDiv X)) :
    SatisfiesMust μ P ↔ mustModality μ (crispBoolPred P) = true := by simp [SatisfiesMust]

/-- For a terminating outcome subset `WithDiv.val '' P`, `SatisfiesMust μ (WithDiv.val '' P)`
coincides with `mustMModality.liftWithDiv μ (crispBoolPred P) = true`. -/
theorem satisfiesMust_image_val_iff_liftWithDiv_eq_true {X : Type u}
    (μ : FinitaryDist (WithDiv X)) (P : Set X) :
    SatisfiesMust μ (WithDiv.val '' P) ↔
      mustMModality.liftWithDiv μ (crispBoolPred P) = true := by
  rw [mustMModality_liftWithDiv_eq_true_iff, satisfiesMust_def]
  constructor
  · intro h
    refine ⟨?_, fun a ha ↦ ?_⟩
    · by_contra hne
      have hmem := h .bot ((μ.pos_iff_ne_zero .bot).mpr hne)
      simp at hmem
    · obtain ⟨x, hx, heq⟩ := h (.val a) ha
      cases heq
      exact (crispBoolPred_eq_true_iff P a).mpr hx
  · rintro ⟨hbot, hval⟩ (_ | a) hpos
    · linarith
    · exact ⟨a, (crispBoolPred_eq_true_iff P a).mp (hval a hpos), rfl⟩

/-- Monotonicity of `SatisfiesMust` with respect to postcondition inclusion. -/
theorem satisfiesMust_mono {X : Type u} {μ : FinitaryDist (WithDiv X)}
    {P Q : Set (WithDiv X)} (hPQ : P ⊆ Q) (h : SatisfiesMust μ P) : SatisfiesMust μ Q :=
  fun z hz ↦ hPQ (h z hz)

section MustBridge

variable {R : Type u} [MeasurableSpace R] (ρ : Measure R) [IsProbabilityMeasure ρ]

/-- Tape-to-law probability-one equivalence: over a countable outcome space `X`,
`pushFinitaryDist ρ m hfin` satisfies `SatisfiesMust` for `Q : Set (WithDiv X)` if and only if
`ρ {r : R | m r ∈ Q} = 1`. -/
theorem satisfiesMust_pushFinitaryDist_iff_measure_eq_one
    {X : Type v} [Countable X] (m : TapeM R X)
    (hfin : (Function.support (fun z : WithDiv X ↦ (pushLaw ρ m z : ℝ))).Finite)
    (Q : Set (WithDiv X)) :
    SatisfiesMust (pushFinitaryDist ρ m hfin) Q ↔ ρ {r : R | m r ∈ Q} = 1 := by
  rw [satisfiesMust_iff_probOf_eq_one, probOf_pushFinitaryDist, measureReal_def,
    ENNReal.toReal_eq_one_iff]

/-- Compatibility with `tapeLaw`: `SatisfiesMust (pushFinitaryDist ρ m hfin) Q` holds if and only
if `tapeLaw ρ m Q = 1`. -/
theorem satisfiesMust_pushFinitaryDist_iff_tapeLaw_eq_one
    {X : Type v} [Countable X] (m : TapeM R X)
    (hfin : (Function.support (fun z : WithDiv X ↦ (pushLaw ρ m z : ℝ))).Finite)
    (Q : Set (WithDiv X)) :
    SatisfiesMust (pushFinitaryDist ρ m hfin) Q ↔ tapeLaw ρ m Q = 1 := by
  rw [satisfiesMust_pushFinitaryDist_iff_measure_eq_one, tapeLaw_apply]; rfl

/-- Crisp terminating postcondition bridge to `probOneCollapse`: for `P : Set X` over a countable
outcome space `X`, `SatisfiesMust (pushFinitaryDist ρ m hfin) (WithDiv.val '' P)` holds if and only
if `probOneCollapse (mkOmegaAS (tapeModalityMeas m (crispPostMeas P))) = true`. -/
theorem satisfiesMust_pushFinitaryDist_image_val_iff_probOneCollapse
    {X : Type v} [Countable X] (m : TapeM R X)
    (hfin : (Function.support (fun z : WithDiv X ↦ (pushLaw ρ m z : ℝ))).Finite) (P : Set X) :
    SatisfiesMust (pushFinitaryDist ρ m hfin) (WithDiv.val '' P) ↔
      probOneCollapse (mkOmegaAS (ρ := ρ) (tapeModalityMeas m (crispPostMeas P))) = true := by
  rw [satisfiesMust_pushFinitaryDist_iff_tapeLaw_eq_one,
    ← probOneCollapse_asTapeModality_crispPostMeas_eq_true_iff, asTapeModality_mkPredAS]

/-- Crisp terminating postcondition bridge to numeric expectation extraction:
`SatisfiesMust (pushFinitaryDist ρ m hfin) (WithDiv.val '' P)` holds if and only if
`expectExtract ρ (tapeModalityMeas m (crispPostMeas P)) = 1`. -/
theorem satisfiesMust_pushFinitaryDist_image_val_iff_expectExtract_eq_one
    {X : Type v} [Countable X] (m : TapeM R X)
    (hfin : (Function.support (fun z : WithDiv X ↦ (pushLaw ρ m z : ℝ))).Finite) (P : Set X) :
    SatisfiesMust (pushFinitaryDist ρ m hfin) (WithDiv.val '' P) ↔
      expectExtract ρ (tapeModalityMeas m (crispPostMeas P)) = 1 := by
  rw [satisfiesMust_pushFinitaryDist_image_val_iff_probOneCollapse,
    probOneCollapse_eq_true_iff_expectExtractAS_eq_one, expectExtractAS_mkOmegaAS]

/-- Soundness of transferring almost-sure tape entailments to finitary must judgments: if
`⊤ -[e]-> [crispPostMeas P]` holds in `efTapeAS ρ app` and `app e c` has finitely supported output
law under `ρ`, then `pushFinitaryDist ρ (app e c) hfin` satisfies `SatisfiesMust` for
`WithDiv.val '' P`. -/
theorem satisfiesMust_pushFinitaryDist_of_entails_efTapeAS_top
    {Code : Type v} [Countable Code] (app : Code → Code → TapeM R Code) {e : Code} {P : Set Code}
    (hent : (efTapeAS ρ app).Entails (⊤ : Code → OmegaAS ρ) e (mkPredAS (crispPostMeas P)))
    (c : Code)
    (hfin : (Function.support (fun z : WithDiv Code ↦ (pushLaw ρ (app e c) z : ℝ))).Finite) :
    SatisfiesMust (pushFinitaryDist ρ (app e c) hfin) (WithDiv.val '' P) := by
  have hcollapse :
      probOneCollapse (asTapeModality ρ (app e c) (mkPredAS (crispPostMeas P))) = true :=
    probOneCollapse_asTapeModality_of_entails_efTapeAS ρ app hent probOneCollapse_top
  rw [asTapeModality_mkPredAS] at hcollapse
  exact (satisfiesMust_pushFinitaryDist_image_val_iff_probOneCollapse ρ (app e c) hfin P).mpr
    hcollapse

/-- Pointwise corollary: any intensional tape entailment `⊤ -[e]-> crispPost P` in `efTape app`
transfers to `SatisfiesMust (pushFinitaryDist ρ (app e c) hfin) (WithDiv.val '' P)`. -/
theorem satisfiesMust_pushFinitaryDist_of_entails_efTape_top
    {Code : Type v} [Countable Code] (app : Code → Code → TapeM R Code) {e : Code} {P : Set Code}
    (hent : (efTape app).Entails (⊤ : Code → OmegaR R) e (crispPost P)) (c : Code)
    (hfin : (Function.support (fun z : WithDiv Code ↦ (pushLaw ρ (app e c) z : ℝ))).Finite) :
    SatisfiesMust (pushFinitaryDist ρ (app e c) hfin) (WithDiv.val '' P) := by
  have hent_as : (efTapeAS ρ app).Entails
      (mkPredAS (fun _ : Code ↦ (⊤ : OmegaMeas R))) e (mkPredAS (crispPostMeas P)) :=
    entails_efTapeAS_of_entails_efTape ρ app (fun _ ↦ ⊤) (crispPostMeas P) e hent
  have htop : mkPredAS (ρ := ρ) (fun _ : Code ↦ (⊤ : OmegaMeas R)) = (⊤ : Code → OmegaAS ρ) := by
    ext x; simp
  rw [htop] at hent_as
  exact satisfiesMust_pushFinitaryDist_of_entails_efTapeAS_top ρ app hent_as c hfin

/-- Finitary-distribution code application `(e, c) ↦ pushFinitaryDist ρ (app e c) (hfin e c)`
induced by a tape application `app` whose output laws have finite support under `ρ`. -/
noncomputable def pushDistApp {Code : Type v} [Countable Code] (app : Code → Code → TapeM R Code)
    (hfin : ∀ e c : Code,
      (Function.support (fun z : WithDiv Code ↦ (pushLaw ρ (app e c) z : ℝ))).Finite)
    (e c : Code) : FinitaryDist (WithDiv Code) :=
  pushFinitaryDist ρ (app e c) (hfin e c)

/-- Pointwise evaluation of `pushDistApp`. -/
@[simp, grind =]
theorem pushDistApp_apply {Code : Type v} [Countable Code] (app : Code → Code → TapeM R Code)
    (hfin : ∀ e c : Code,
      (Function.support (fun z : WithDiv Code ↦ (pushLaw ρ (app e c) z : ℝ))).Finite)
    (e c : Code) :
    pushDistApp ρ app hfin e c = pushFinitaryDist ρ (app e c) (hfin e c) := rfl

/-- Exact correspondence between crisp almost-sure tape entailments in `efTapeAS ρ app` and
Boolean must entailments in `efDist (pushDistApp ρ app hfin)`: for any crisp code subsets
`Q₀, P : Set Code` and evidence code `e`, `[crispPostMeas Q₀] -[e]-> [crispPostMeas P]` holds in
`efTapeAS ρ app` if and only if `crispBoolPred Q₀ -[e]-> crispBoolPred P` holds in
`efDist (pushDistApp ρ app hfin)`. -/
theorem entails_efTapeAS_crispPostMeas_iff_entails_efDist
    {Code : Type v} [Countable Code] (app : Code → Code → TapeM R Code)
    (hfin : ∀ e c : Code,
      (Function.support (fun z : WithDiv Code ↦ (pushLaw ρ (app e c) z : ℝ))).Finite)
    (Q₀ P : Set Code) (e : Code) :
    (efTapeAS ρ app).Entails (mkPredAS (crispPostMeas Q₀)) e (mkPredAS (crispPostMeas P)) ↔
      (efDist (pushDistApp ρ app hfin)).Entails (crispBoolPred Q₀) e (crispBoolPred P) := by
  rw [entails_efTapeAS_iff, entails_efDist_iff]
  refine forall_congr' fun c ↦ ?_
  by_cases hc : c ∈ Q₀
  · have hpre_top : mkPredAS (ρ := ρ) (crispPostMeas Q₀) c = ⊤ := by
      have heq : crispPostMeas (R := R) Q₀ c = ⊤ := by ext r; simp [hc]
      simp [heq]
    have hbool : crispBoolPred Q₀ c = true := (crispBoolPred_eq_true_iff Q₀ c).mpr hc
    rw [hpre_top, hbool, top_le_iff, ← probOneCollapse_eq_true_iff_eq_top,
      asTapeModality_mkPredAS,
      ← satisfiesMust_pushFinitaryDist_image_val_iff_probOneCollapse ρ (app e c) (hfin e c) P,
      satisfiesMust_image_val_iff_liftWithDiv_eq_true, pushDistApp_apply]
    simp
  · have hpre_bot : mkPredAS (ρ := ρ) (crispPostMeas Q₀) c = ⊥ := by
      have heq : crispPostMeas (R := R) Q₀ c = ⊥ := by ext r; simp [hc]
      simp [heq]
    have hbool : crispBoolPred Q₀ c ≠ true := by simpa using hc
    rw [hpre_bot]
    exact ⟨fun _ htrue ↦ (hbool htrue).elim, fun _ ↦ bot_le⟩

/-- Soundness direction from `efTapeAS ρ app` to `efDist (pushDistApp ρ app hfin)` on crisp
specifications: any almost-sure crisp entailment `[crispPostMeas Q₀] -[e]-> [crispPostMeas P]`
induces the Boolean must entailment `crispBoolPred Q₀ -[e]-> crispBoolPred P` in `efDist`. -/
theorem entails_efDist_of_entails_efTapeAS_crispPostMeas
    {Code : Type v} [Countable Code] (app : Code → Code → TapeM R Code)
    (hfin : ∀ e c : Code,
      (Function.support (fun z : WithDiv Code ↦ (pushLaw ρ (app e c) z : ℝ))).Finite)
    {Q₀ P : Set Code} {e : Code}
    (hent : (efTapeAS ρ app).Entails
      (mkPredAS (crispPostMeas Q₀)) e (mkPredAS (crispPostMeas P))) :
    (efDist (pushDistApp ρ app hfin)).Entails (crispBoolPred Q₀) e (crispBoolPred P) :=
  (entails_efTapeAS_crispPostMeas_iff_entails_efDist ρ app hfin Q₀ P e).mp hent

/-- Stability of `SatisfiesMust` on `pushFinitaryDist` under `ρ`-almost-sure equality of tape
computations. -/
theorem satisfiesMust_pushFinitaryDist_congr_ae
    {X : Type v} [Countable X] {m n : TapeM R X}
    (hae : (m : R → WithDiv X) =ᵐ[ρ] (n : R → WithDiv X))
    (hfin_m : (Function.support (fun z : WithDiv X ↦ (pushLaw ρ m z : ℝ))).Finite)
    (hfin_n : (Function.support (fun z : WithDiv X ↦ (pushLaw ρ n z : ℝ))).Finite)
    (Q : Set (WithDiv X)) :
    SatisfiesMust (pushFinitaryDist ρ m hfin_m) Q ↔
      SatisfiesMust (pushFinitaryDist ρ n hfin_n) Q := by
  rw [pushFinitaryDist_eq_of_ae_eq ρ hae hfin_m hfin_n]

end MustBridge

/-- Concrete instantiation on von Neumann's unbounded stream computation `vonNeumann`: its
finitary pushforward law under `fairStreamMeasure` assigns mass `0` to `.bot`, mass `1 / 2` to
`.val .H`, and mass `1 / 2` to `.val .T`, validating `SatisfiesMust` for total termination
`WithDiv.val '' {.H, .T}` while refuting `SatisfiesMust` for `WithDiv.val '' {.H}`. -/
theorem pushFinitaryDistOfFinite_vonNeumann :
    pushFinitaryDistOfFinite fairStreamMeasure vonNeumann .bot = 0 ∧
    pushFinitaryDistOfFinite fairStreamMeasure vonNeumann (.val .H) = 1 / 2 ∧
    pushFinitaryDistOfFinite fairStreamMeasure vonNeumann (.val .T) = 1 / 2 ∧
    SatisfiesMust (pushFinitaryDistOfFinite fairStreamMeasure vonNeumann)
      (WithDiv.val '' ({.H, .T} : Set CoinVal)) ∧
    ¬ SatisfiesMust (pushFinitaryDistOfFinite fairStreamMeasure vonNeumann)
      (WithDiv.val '' ({.H} : Set CoinVal)) := by
  have hbot : pushFinitaryDistOfFinite fairStreamMeasure vonNeumann .bot = 0 := by
    rw [pushFinitaryDistOfFinite_apply, Measure.real, fairStreamMeasure_vonNeumann_bot,
      ENNReal.toReal_zero]
  have hH : pushFinitaryDistOfFinite fairStreamMeasure vonNeumann (.val .H) = 1 / 2 := by
    have hex : ((expectExtract fairStreamMeasure
        (tapeModalityMeas vonNeumann (crispPostMeas {.H})) : unitInterval) : ℝ) = 1 / 2 :=
      coe_expectExtract_vnAlphaH
    rw [coe_expectExtract_tapeModalityMeas_crispPost, Set.image_singleton,
      tapeLaw_real_apply] at hex
    exact hex
  have hT : pushFinitaryDistOfFinite fairStreamMeasure vonNeumann (.val .T) = 1 / 2 := by
    have hex : ((expectExtract fairStreamMeasure
        (tapeModalityMeas vonNeumann (crispPostMeas {.T})) : unitInterval) : ℝ) = 1 / 2 :=
      coe_expectExtract_vnAlphaT
    rw [coe_expectExtract_tapeModalityMeas_crispPost, Set.image_singleton,
      tapeLaw_real_apply] at hex
    exact hex
  refine ⟨hbot, hH, hT, ?_, ?_⟩
  · rintro (_ | (_ | _)) hpos
    · linarith
    · simp
    · simp
  · intro hmust
    have hposT : 0 < pushFinitaryDistOfFinite fairStreamMeasure vonNeumann (.val .T) := by
      rw [hT]; norm_num
    have hmem := hmust (.val .T) hposT
    simp at hmem

end Papers.arxiv_2605_07259

end
