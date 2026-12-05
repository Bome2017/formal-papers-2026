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

public import Papers.arxiv_2605_07259.TapeModel
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Almost-Sure Extensionality for Tape Truth Values

This module formalizes Section 3.3 of Liron Cohen and Tomer Samara,
*Evidence-Tracked Tape Semantics for Probabilistic Computation* (`arXiv:2605.07259`), together
with the corresponding modality proofs from the Appendix, under standard Lean axioms.

Once a probability measure `ρ` on a measurable tape space `(R, Σ)` is fixed, measurable tape truth
values `OmegaMeas R` are quotiented by `ρ`-almost-sure equality `aeEqOmega ρ`, producing the
extensional truth-value carrier `OmegaAS ρ` ordered by almost-sure inequality `≤_{a.s.}`. Arbitrary
(possibly uncountable) families in `OmegaMeas R` admit measurable essential suprema and essential
infima unique up to `ρ`-null sets, equipping `OmegaAS ρ` with canonical `Order.Frame` and
`CompleteHeytingPrealgebra` structures whose finitary connectives and Gödel implication lift
pointwise. Over countable outcome spaces, the weakest partial-correctness tape modality respects
almost-sure equality and descends to a countable-outcome `M`-modality `asTapeModality ρ`, inducing
the almost-sure evidenced frame `efTapeAS ρ app`, a strictness separation from intensional
pointwise entailment on null singletons, and well-defined monotone expectation and probability-one
extractions.

## Main declarations

* `Papers.«arxiv-2605.07259».aeEqOmega`, `Papers.«arxiv-2605.07259».omegaASSetoid`,
  `Papers.«arxiv-2605.07259».OmegaAS`, and `Papers.«arxiv-2605.07259».mkOmegaAS`:
  `ρ`-almost-sure equivalence `ρ {r | α r ≠ β r} = 0` on `OmegaMeas R` and its quotient carrier
  `Ω_{a.s.} = Ω_meas / ≡_{a.s.}`.
* `Papers.«arxiv-2605.07259».leOmegaMeasAS` and
  `Papers.«arxiv-2605.07259».instPartialOrderOmegaAS`: almost-sure order
  `[α] ≤_{a.s.} [β] ↔ ρ {r | α r ≤ β r} = 1` (`↔ ∀ᵐ r ∂ρ, α r ≤ β r`).
* `Papers.«arxiv-2605.07259».probOneCollapse`: canonical Boolean probability-one collapse sending
  `[α]` to `true` exactly when `ρ {r | α r = 1} = 1`.
* `Papers.«arxiv-2605.07259».IsEssUpperBound`, `Papers.«arxiv-2605.07259».IsEssSup`,
  `Papers.«arxiv-2605.07259».IsEssLowerBound`, `Papers.«arxiv-2605.07259».IsEssInf`,
  `Papers.«arxiv-2605.07259».essSupFamily`, `Papers.«arxiv-2605.07259».essInfFamily`,
  `Papers.«arxiv-2605.07259».essSupIdx`, and `Papers.«arxiv-2605.07259».essInfIdx`:
  essential bounds and existence/almost-sure uniqueness of measurable essential suprema and infima
  for arbitrary families in `OmegaMeas R`.
* `Papers.«arxiv-2605.07259».instFrameOmegaAS`: complete Heyting algebra (`Order.Frame`, hence
  `CompleteHeytingPrealgebra`) structure on `OmegaAS ρ` with pointwise `⊓`, `⊔`, `⇨` and essential
  supremum/infimum joins and meets.
* `Papers.«arxiv-2605.07259».aeEqOmega_tapeModalityMeas`,
  `Papers.«arxiv-2605.07259».asTapeModality`,
  `Papers.«arxiv-2605.07259».asTapeCountableMModality`, `Papers.«arxiv-2605.07259».asTapeCore`,
  and `Papers.«arxiv-2605.07259».efTapeAS`: congruence of `tapeModalityMeas` modulo null sets,
  the quotient `M`-modality `⋄^{a.s.}`, and the induced almost-sure evidenced frame `EF_R^{a.s.}`.
* `Papers.«arxiv-2605.07259».mkPredAS`,
  `Papers.«arxiv-2605.07259».entails_efTapeAS_of_entails_efTape`,
  `Papers.«arxiv-2605.07259».nullSingletonWitness`, and
  `Papers.«arxiv-2605.07259».entails_efTapeAS_not_entails_efTape_idComb`: projection from
  pointwise to almost-sure entailment and strictness on any measurable null singleton `{r₀}`.
* `Papers.«arxiv-2605.07259».expectExtractAS`, `Papers.«arxiv-2605.07259».expectExtractAS_mono`,
  and `Papers.«arxiv-2605.07259».expectExtractAS_le_of_entails_efTapeAS`: well-defined monotone
  expectation extraction on `OmegaAS ρ` and soundness for `efTapeAS` entailments.

## Source correspondence

* `\label{sec:tape:as-quotient}` — `aeEqOmega`, `OmegaAS`, `mkOmegaAS`, `leOmegaMeasAS`,
  `instPartialOrderOmegaAS`, `probOneCollapse`, `IsEssUpperBound`, `IsEssSup`, `IsEssLowerBound`,
  `IsEssInf`, `essSupFamily`, `essInfFamily`, `nullSingletonWitness`, and `expectExtractAS`.
* `\label{prop:omega-as-heyting}` — `instFrameOmegaAS` (yielding `CompleteHeytingPrealgebra` via
  `instCompleteHeytingPrealgebraOfFrame`), `mkOmegaAS_inf`, `mkOmegaAS_sup`, `mkOmegaAS_himp`,
  `iSup_mkOmegaAS`, and `iInf_mkOmegaAS`.
* `\label{lem:modality-respects-as}` — `aeEqOmega_tapeModalityMeas` and `asTapeModality`
  (with Appendix countable-null-union proof).
* `\label{prop:quotient-modality-axioms}` — `asTapeCountableMModality`, `asTapeCore`, `efTapeAS`,
  `entails_efTapeAS_iff`, and `instIsPreorderEvidencedFrameEfTapeAS` (with Appendix proof).
* `\label{prop:pointwise-to-as}` — `entails_efTapeAS_of_entails_efTape`, together with strictness
  theorems `mkOmegaAS_top_le_nullSingletonWitness_and_not_le`,
  `entails_efTapeAS_not_entails_efTape_of_pure`, and
  `entails_efTapeAS_not_entails_efTape_idComb`.
-/

@[expose] public section

namespace Papers.arxiv_2605_07259

open MeasureTheory
open scoped ENNReal

universe u v w

/-! ### 1. Almost-sure equivalence, quotient `OmegaAS`, and order `≤_{a.s.}` -/

section QuotientAndOrder

variable {R : Type u} [MeasurableSpace R]

/-- Almost-sure equivalence `α ≡_{a.s.} β` of measurable tape truth values under a measure `ρ`,
defined by `ρ {r : R | α r ≠ β r} = 0`. -/
def aeEqOmega (ρ : Measure R) (α β : OmegaMeas R) : Prop :=
  ρ {r : R | α r ≠ β r} = 0

/-- Defining characterization of `aeEqOmega`. -/
theorem aeEqOmega_def (ρ : Measure R) (α β : OmegaMeas R) :
    aeEqOmega ρ α β ↔ ρ {r : R | α r ≠ β r} = 0 :=
  Iff.rfl

/-- `aeEqOmega ρ α β` coincides with `ρ`-almost-everywhere equality
`(α : R → unitInterval) =ᵐ[ρ] β` via `MeasureTheory.ae_iff`. -/
theorem aeEqOmega_iff_aeEq (ρ : Measure R) (α β : OmegaMeas R) :
    aeEqOmega ρ α β ↔ (α : R → unitInterval) =ᵐ[ρ] (β : R → unitInterval) :=
  ae_iff.symm

/-- Reflexivity of `aeEqOmega ρ`. -/
@[simp, grind .]
theorem aeEqOmega_refl (ρ : Measure R) (α : OmegaMeas R) : aeEqOmega ρ α α :=
  (aeEqOmega_iff_aeEq ρ α α).mpr Filter.EventuallyEq.rfl

/-- Symmetry of `aeEqOmega ρ`. -/
theorem aeEqOmega_symm (ρ : Measure R) {α β : OmegaMeas R} (h : aeEqOmega ρ α β) :
    aeEqOmega ρ β α :=
  (aeEqOmega_iff_aeEq ρ β α).mpr ((aeEqOmega_iff_aeEq ρ α β).mp h).symm

/-- Transitivity of `aeEqOmega ρ`. -/
theorem aeEqOmega_trans (ρ : Measure R) {α β γ : OmegaMeas R}
    (h₁ : aeEqOmega ρ α β) (h₂ : aeEqOmega ρ β γ) :
    aeEqOmega ρ α γ :=
  (aeEqOmega_iff_aeEq ρ α γ).mpr
    (((aeEqOmega_iff_aeEq ρ α β).mp h₁).trans ((aeEqOmega_iff_aeEq ρ β γ).mp h₂))

/-- Setoid packaging `aeEqOmega ρ` on measurable tape truth values `OmegaMeas R`. -/
def omegaASSetoid (ρ : Measure R) : Setoid (OmegaMeas R) where
  r := aeEqOmega ρ
  iseqv := by
    exact ⟨aeEqOmega_refl ρ, fun h ↦ aeEqOmega_symm ρ h, fun h₁ h₂ ↦ aeEqOmega_trans ρ h₁ h₂⟩

/-- Extensional truth-value carrier `Ω_{a.s.} := Ω_meas / ≡_{a.s.}` obtained by quotienting
measurable tape truth values modulo `ρ`-null sets. -/
def OmegaAS (ρ : Measure R) : Type u :=
  Quotient (omegaASSetoid ρ)

/-- Canonical quotient projection `[α] : OmegaAS ρ` of a measurable truth value
`α : OmegaMeas R`. -/
def mkOmegaAS {ρ : Measure R} (α : OmegaMeas R) : OmegaAS ρ :=
  Quotient.mk (omegaASSetoid ρ) α

/-- Defining equation for `mkOmegaAS`. -/
theorem mkOmegaAS_def {ρ : Measure R} (α : OmegaMeas R) :
    mkOmegaAS (ρ := ρ) α = Quotient.mk (omegaASSetoid ρ) α :=
  rfl

/-- Induction principle for predicates on `OmegaAS ρ` via `mkOmegaAS`. -/
theorem OmegaAS.ind {ρ : Measure R} {P : OmegaAS ρ → Prop}
    (h : ∀ α : OmegaMeas R, P (mkOmegaAS α)) (a : OmegaAS ρ) : P a :=
  Quotient.inductionOn a h

/-- Two-argument induction principle on `OmegaAS ρ` via `mkOmegaAS`. -/
theorem OmegaAS.ind₂ {ρ : Measure R} {P : OmegaAS ρ → OmegaAS ρ → Prop}
    (h : ∀ α β : OmegaMeas R, P (mkOmegaAS α) (mkOmegaAS β)) (a b : OmegaAS ρ) : P a b :=
  Quotient.inductionOn₂ a b h

/-- Three-argument induction principle on `OmegaAS ρ` via `mkOmegaAS`. -/
theorem OmegaAS.ind₃ {ρ : Measure R} {P : OmegaAS ρ → OmegaAS ρ → OmegaAS ρ → Prop}
    (h : ∀ α β γ : OmegaMeas R, P (mkOmegaAS α) (mkOmegaAS β) (mkOmegaAS γ))
    (a b c : OmegaAS ρ) : P a b c :=
  Quotient.inductionOn₃ a b c h

/-- Two measurable truth values have equal classes in `OmegaAS ρ` if and only if they satisfy
`aeEqOmega ρ`. -/
theorem mkOmegaAS_eq_iff {ρ : Measure R} {α β : OmegaMeas R} :
    mkOmegaAS (ρ := ρ) α = mkOmegaAS β ↔ aeEqOmega ρ α β :=
  Quotient.eq (r := omegaASSetoid ρ)

/-- Two measurable truth values represent the same element of `OmegaAS ρ` if and only if they
agree `ρ`-almost everywhere. -/
theorem mkOmegaAS_eq_iff_aeEq {ρ : Measure R} {α β : OmegaMeas R} :
    mkOmegaAS (ρ := ρ) α = mkOmegaAS β ↔ (α : R → unitInterval) =ᵐ[ρ] (β : R → unitInterval) :=
  mkOmegaAS_eq_iff.trans (aeEqOmega_iff_aeEq ρ α β)

/-- Surjectivity of `mkOmegaAS`. -/
theorem mkOmegaAS_surjective (ρ : Measure R) : Function.Surjective (mkOmegaAS (ρ := ρ)) :=
  Quotient.mk_surjective

/-- Representative relation for `Quotient.out` on `OmegaAS ρ`. -/
@[simp, grind =]
theorem mkOmegaAS_out {ρ : Measure R} (a : OmegaAS ρ) :
    mkOmegaAS (ρ := ρ) (Quotient.out a) = a :=
  Quotient.out_eq a

/-- Almost-sure order relation on measurable representatives, defined by
`ρ {r : R | α r ≤ β r} = 1`. -/
def leOmegaMeasAS (ρ : Measure R) (α β : OmegaMeas R) : Prop :=
  ρ {r : R | α r ≤ β r} = 1

/-- Defining characterization of `leOmegaMeasAS`. -/
theorem leOmegaMeasAS_def (ρ : Measure R) (α β : OmegaMeas R) :
    leOmegaMeasAS ρ α β ↔ ρ {r : R | α r ≤ β r} = 1 :=
  Iff.rfl

private theorem measurableSet_le_omegaMeas' (α β : OmegaMeas R) :
    MeasurableSet {r : R | α r ≤ β r} :=
  measurableSet_le α.measurable β.measurable

/-- Over a probability space `(R, ρ)`, `leOmegaMeasAS ρ α β` (`ρ {r | α r ≤ β r} = 1`) holds if
and only if `α r ≤ β r` holds for `ρ`-almost every tape `r`. -/
theorem leOmegaMeasAS_iff_ae_le (ρ : Measure R) [IsProbabilityMeasure ρ]
    (α β : OmegaMeas R) :
    leOmegaMeasAS ρ α β ↔ ∀ᵐ r ∂ρ, α r ≤ β r := by
  rw [leOmegaMeasAS, ae_iff]
  exact (prob_compl_eq_zero_iff (measurableSet_le_omegaMeas' α β)).symm

/-- Congruence of `leOmegaMeasAS ρ` with respect to `aeEqOmega ρ` on both arguments. -/
theorem leOmegaMeasAS_congr (ρ : Measure R) [IsProbabilityMeasure ρ]
    {α₁ α₂ β₁ β₂ : OmegaMeas R} (hα : aeEqOmega ρ α₁ α₂) (hβ : aeEqOmega ρ β₁ β₂) :
    leOmegaMeasAS ρ α₁ β₁ ↔ leOmegaMeasAS ρ α₂ β₂ := by
  rw [leOmegaMeasAS_iff_ae_le ρ, leOmegaMeasAS_iff_ae_le ρ]
  have hα' := (aeEqOmega_iff_aeEq ρ α₁ α₂).mp hα
  have hβ' := (aeEqOmega_iff_aeEq ρ β₁ β₂).mp hβ
  exact Filter.eventually_congr (hα'.mp (hβ'.mono fun _ eβ eα ↦ by rw [eα, eβ]))

/-- Canonical almost-sure partial order `≤_{a.s.}` on `OmegaAS ρ` over a probability space
`(R, ρ)`. -/
instance instPartialOrderOmegaAS (ρ : Measure R) [IsProbabilityMeasure ρ] :
    PartialOrder (OmegaAS ρ) where
  le := Quotient.lift₂ (leOmegaMeasAS ρ) fun _ _ _ _ h₁ h₂ ↦ by
    exact propext (leOmegaMeasAS_congr ρ h₁ h₂)
  le_refl := by
    exact OmegaAS.ind fun α ↦
      (leOmegaMeasAS_iff_ae_le ρ α α).mpr (Filter.Eventually.of_forall fun _ ↦ le_rfl)
  le_trans := by
    refine OmegaAS.ind₃ fun α β γ h₁ h₂ ↦ ?_
    exact (leOmegaMeasAS_iff_ae_le ρ α γ).mpr
      (((leOmegaMeasAS_iff_ae_le ρ α β).mp h₁).mp
        (((leOmegaMeasAS_iff_ae_le ρ β γ).mp h₂).mono fun _ hβγ hαβ ↦ hαβ.trans hβγ))
  le_antisymm := by
    refine OmegaAS.ind₂ fun α β h₁ h₂ ↦ ?_
    apply mkOmegaAS_eq_iff_aeEq.mpr
    exact ((leOmegaMeasAS_iff_ae_le ρ α β).mp h₁).mp
      (((leOmegaMeasAS_iff_ae_le ρ β α).mp h₂).mono fun _ hβα hαβ ↦ le_antisymm hαβ hβα)

/-- Defining probability-one characterization of `[α] ≤_{a.s.} [β]` in `OmegaAS ρ`. -/
@[simp, grind =]
theorem mkOmegaAS_le_mkOmegaAS_iff {ρ : Measure R} [IsProbabilityMeasure ρ]
    {α β : OmegaMeas R} :
    mkOmegaAS (ρ := ρ) α ≤ mkOmegaAS β ↔ ρ {r : R | α r ≤ β r} = 1 :=
  Iff.rfl

/-- Almost-everywhere characterization of `[α] ≤_{a.s.} [β]` in `OmegaAS ρ`. -/
theorem mkOmegaAS_le_mkOmegaAS_iff_ae {ρ : Measure R} [IsProbabilityMeasure ρ]
    {α β : OmegaMeas R} :
    mkOmegaAS (ρ := ρ) α ≤ mkOmegaAS β ↔ ∀ᵐ r ∂ρ, α r ≤ β r :=
  leOmegaMeasAS_iff_ae_le ρ α β

/-- Pointwise inequality in `OmegaMeas R` implies almost-sure inequality in `OmegaAS ρ`. -/
theorem mkOmegaAS_mono {ρ : Measure R} [IsProbabilityMeasure ρ]
    {α β : OmegaMeas R} (h : α ≤ β) :
    mkOmegaAS (ρ := ρ) α ≤ mkOmegaAS β :=
  mkOmegaAS_le_mkOmegaAS_iff_ae.mpr (Filter.Eventually.of_forall h)

end QuotientAndOrder

/-! ### 2. Essential bounds and existence of essential suprema and infima -/

section EssentialSupInf

variable {R : Type u} [MeasurableSpace R]

/-- Order-reversing central symmetry `(1 - ·)` on measurable truth values `OmegaMeas R`. -/
def OmegaMeas.symm (α : OmegaMeas R) : OmegaMeas R where
  toFun r := unitInterval.symm (α r)
  measurable_toFun := by exact unitInterval.continuous_symm.measurable.comp α.measurable

/-- Pointwise evaluation of `OmegaMeas.symm` via `unitInterval.symm`. -/
@[simp, grind =]
theorem OmegaMeas.symm_apply (α : OmegaMeas R) (r : R) :
    α.symm r = unitInterval.symm (α r) :=
  rfl

/-- `OmegaMeas.symm` is an involution on `OmegaMeas R`. -/
@[simp, grind =]
theorem OmegaMeas.symm_symm (α : OmegaMeas R) : α.symm.symm = α := by
  ext r
  exact congrArg Subtype.val (unitInterval.symm_symm (α r))

/-- Order-reversing property of `OmegaMeas.symm` at each tape `r`. -/
theorem OmegaMeas.symm_le_symm_iff (α β : OmegaMeas R) (r : R) :
    α.symm r ≤ β.symm r ↔ β r ≤ α r :=
  unitInterval.symm_le_symm

/-- A measurable truth value `u : OmegaMeas R` is an essential upper bound of a family
`A : Set (OmegaMeas R)` under `ρ` if `ρ {r | α r ≤ u r} = 1` holds for every `α ∈ A`. -/
def IsEssUpperBound (ρ : Measure R) (A : Set (OmegaMeas R)) (u : OmegaMeas R) : Prop :=
  ∀ α ∈ A, ρ {r : R | α r ≤ u r} = 1

/-- Unfolding characterization of `IsEssUpperBound`. -/
theorem isEssUpperBound_def (ρ : Measure R) (A : Set (OmegaMeas R)) (u : OmegaMeas R) :
    IsEssUpperBound ρ A u ↔ ∀ α ∈ A, ρ {r : R | α r ≤ u r} = 1 :=
  Iff.rfl

/-- Almost-everywhere characterization of `IsEssUpperBound` over a probability space. -/
theorem isEssUpperBound_iff_ae (ρ : Measure R) [IsProbabilityMeasure ρ]
    (A : Set (OmegaMeas R)) (u : OmegaMeas R) :
    IsEssUpperBound ρ A u ↔ ∀ α ∈ A, ∀ᵐ r ∂ρ, α r ≤ u r :=
  forall₂_congr fun α _ ↦ leOmegaMeasAS_iff_ae_le ρ α u

/-- A measurable truth value `u : OmegaMeas R` is an essential supremum of `A` under `ρ` if `u` is
an essential upper bound of `A` and `u ≤_{a.s.} v` holds for every essential upper bound `v` of
`A`. -/
def IsEssSup (ρ : Measure R) (A : Set (OmegaMeas R)) (u : OmegaMeas R) : Prop :=
  IsEssUpperBound ρ A u ∧ ∀ v : OmegaMeas R, IsEssUpperBound ρ A v → leOmegaMeasAS ρ u v

/-- Unfolding characterization of `IsEssSup`. -/
theorem isEssSup_def (ρ : Measure R) (A : Set (OmegaMeas R)) (u : OmegaMeas R) :
    IsEssSup ρ A u ↔
      IsEssUpperBound ρ A u ∧ ∀ v : OmegaMeas R, IsEssUpperBound ρ A v → leOmegaMeasAS ρ u v :=
  Iff.rfl

/-- A measurable truth value `l : OmegaMeas R` is an essential lower bound of a family
`A : Set (OmegaMeas R)` under `ρ` if `ρ {r | l r ≤ α r} = 1` holds for every `α ∈ A`. -/
def IsEssLowerBound (ρ : Measure R) (A : Set (OmegaMeas R)) (l : OmegaMeas R) : Prop :=
  ∀ α ∈ A, ρ {r : R | l r ≤ α r} = 1

/-- Unfolding characterization of `IsEssLowerBound`. -/
theorem isEssLowerBound_def (ρ : Measure R) (A : Set (OmegaMeas R)) (l : OmegaMeas R) :
    IsEssLowerBound ρ A l ↔ ∀ α ∈ A, ρ {r : R | l r ≤ α r} = 1 :=
  Iff.rfl

/-- Almost-everywhere characterization of `IsEssLowerBound` over a probability space. -/
theorem isEssLowerBound_iff_ae (ρ : Measure R) [IsProbabilityMeasure ρ]
    (A : Set (OmegaMeas R)) (l : OmegaMeas R) :
    IsEssLowerBound ρ A l ↔ ∀ α ∈ A, ∀ᵐ r ∂ρ, l r ≤ α r :=
  forall₂_congr fun α _ ↦ leOmegaMeasAS_iff_ae_le ρ l α

/-- A measurable truth value `l : OmegaMeas R` is an essential infimum of `A` under `ρ` if `l` is
an essential lower bound of `A` and `w ≤_{a.s.} l` holds for every essential lower bound `w` of
`A`. -/
def IsEssInf (ρ : Measure R) (A : Set (OmegaMeas R)) (l : OmegaMeas R) : Prop :=
  IsEssLowerBound ρ A l ∧ ∀ w : OmegaMeas R, IsEssLowerBound ρ A w → leOmegaMeasAS ρ w l

/-- Unfolding characterization of `IsEssInf`. -/
theorem isEssInf_def (ρ : Measure R) (A : Set (OmegaMeas R)) (l : OmegaMeas R) :
    IsEssInf ρ A l ↔
      IsEssLowerBound ρ A l ∧ ∀ w : OmegaMeas R, IsEssLowerBound ρ A w → leOmegaMeasAS ρ w l :=
  Iff.rfl

/-- Uniqueness of essential suprema up to `aeEqOmega`: any two essential suprema of the same family
`A` agree `ρ`-almost everywhere. -/
theorem aeEqOmega_of_isEssSup (ρ : Measure R) [IsProbabilityMeasure ρ]
    {A : Set (OmegaMeas R)} {u₁ u₂ : OmegaMeas R}
    (h₁ : IsEssSup ρ A u₁) (h₂ : IsEssSup ρ A u₂) :
    aeEqOmega ρ u₁ u₂ := by
  rw [← mkOmegaAS_eq_iff]
  exact le_antisymm (h₁.2 u₂ h₂.1) (h₂.2 u₁ h₁.1)

/-- Uniqueness of essential infima up to `aeEqOmega`: any two essential infima of the same family
`A` agree `ρ`-almost everywhere. -/
theorem aeEqOmega_of_isEssInf (ρ : Measure R) [IsProbabilityMeasure ρ]
    {A : Set (OmegaMeas R)} {l₁ l₂ : OmegaMeas R}
    (h₁ : IsEssInf ρ A l₁) (h₂ : IsEssInf ρ A l₂) :
    aeEqOmega ρ l₁ l₂ := by
  rw [← mkOmegaAS_eq_iff]
  exact le_antisymm (h₂.2 l₁ h₁.1) (h₁.2 l₂ h₂.1)

private def finSupSet (A : Set (OmegaMeas R)) : Set (OmegaMeas R) :=
  {g : OmegaMeas R | ∃ s : Finset (OmegaMeas R), ↑s ⊆ A ∧ g = s.sup id}

private theorem bot_mem_finSupSet (A : Set (OmegaMeas R)) :
    (⊥ : OmegaMeas R) ∈ finSupSet A :=
  ⟨∅, by simp, by simp⟩

private theorem mem_finSupSet_of_mem {A : Set (OmegaMeas R)} {α : OmegaMeas R} (hα : α ∈ A) :
    α ∈ finSupSet A := by
  classical
  exact ⟨{α}, by simpa using hα, by simp⟩

private theorem sup_mem_finSupSet {A : Set (OmegaMeas R)} {g₁ g₂ : OmegaMeas R}
    (h₁ : g₁ ∈ finSupSet A) (h₂ : g₂ ∈ finSupSet A) :
    g₁ ⊔ g₂ ∈ finSupSet A := by
  classical
  rcases h₁ with ⟨s₁, hs₁, rfl⟩
  rcases h₂ with ⟨s₂, hs₂, rfl⟩
  refine ⟨s₁ ∪ s₂, ?_, Finset.sup_union.symm⟩
  rw [Finset.coe_union]
  exact Set.union_subset hs₁ hs₂

private theorem ae_le_of_mem_finSupSet (ρ : Measure R) [IsProbabilityMeasure ρ]
    {A : Set (OmegaMeas R)} {v : OmegaMeas R} (hv : IsEssUpperBound ρ A v)
    {g : OmegaMeas R} (hg : g ∈ finSupSet A) :
    ∀ᵐ r ∂ρ, g r ≤ v r := by
  classical
  rcases hg with ⟨s, hs, rfl⟩
  induction s using Finset.induction_on with
  | empty =>
    exact Filter.Eventually.of_forall fun r ↦ by simp
  | @insert α s' _ ih =>
    have hαA : α ∈ A := hs (by simp)
    have hs'A : (↑s' : Set (OmegaMeas R)) ⊆ A :=
      Set.Subset.trans (fun x hx ↦ by simp [hx]) hs
    have hαv : ∀ᵐ r ∂ρ, α r ≤ v r := (leOmegaMeasAS_iff_ae_le ρ α v).mp (hv α hαA)
    have hs'v : ∀ᵐ r ∂ρ, (s'.sup id) r ≤ v r := ih hs'A
    refine hαv.mp (hs'v.mono fun r hsr hαr ↦ ?_)
    rw [Finset.sup_insert, id_eq, OmegaMeas.sup_apply]
    exact max_le hαr hsr

private theorem coe_iSup_nat_unitInterval (x : ℕ → unitInterval) :
    ((⨆ n : ℕ, x n : unitInterval) : ℝ) = ⨆ n : ℕ, (x n : ℝ) := by
  have hbdd : BddAbove (Set.range fun n : ℕ ↦ (x n : ℝ)) :=
    ⟨1, Set.forall_mem_range.mpr fun n ↦ (x n).2.2⟩
  refine le_antisymm ?_ (ciSup_le fun n ↦ Subtype.mk_le_mk.mp (le_iSup x n))
  let s : ℝ := ⨆ n : ℕ, (x n : ℝ)
  have hs0 : 0 ≤ s := (x 0).2.1.trans (le_ciSup hbdd 0)
  have hs1 : s ≤ 1 := ciSup_le fun n ↦ (x n).2.2
  have hub : (⨆ n : ℕ, x n) ≤ (⟨s, hs0, hs1⟩ : unitInterval) :=
    iSup_le fun n ↦ Subtype.mk_le_mk.mpr (le_ciSup hbdd n)
  exact Subtype.mk_le_mk.mp hub

private noncomputable def iSupNatOmegaMeas (h : ℕ → OmegaMeas R) : OmegaMeas R where
  toFun r := ⨆ n : ℕ, h n r
  measurable_toFun := by
    exact Measurable.isLUB (fun n ↦ (h n).measurable) fun r ↦ isLUB_iSup

private theorem tendsto_expectExtract_of_monotone (ρ : Measure R) [IsProbabilityMeasure ρ]
    {h : ℕ → OmegaMeas R} (hmono : Monotone h) :
    Filter.Tendsto (fun n : ℕ ↦ ((expectExtract ρ (h n) : unitInterval) : ℝ))
      Filter.atTop (nhds ((expectExtract ρ (iSupNatOmegaMeas h) : unitInterval) : ℝ)) := by
  simp only [coe_expectExtract]
  refine tendsto_integral_of_dominated_convergence (fun _ : R ↦ (1 : ℝ))
    (fun n ↦ (h n).measurable_coe_real.aestronglyMeasurable)
    (integrable_const (1 : ℝ))
    (fun n ↦ Filter.Eventually.of_forall fun r ↦ by
      rw [Real.norm_of_nonneg (h n r).2.1]
      exact (h n r).2.2)
    (Filter.Eventually.of_forall fun r ↦ ?_)
  change Filter.Tendsto (fun n : ℕ ↦ ((h n r : unitInterval) : ℝ)) Filter.atTop
    (nhds (((⨆ n : ℕ, h n r : unitInterval) : ℝ)))
  rw [coe_iSup_nat_unitInterval]
  exact tendsto_atTop_ciSup
    (fun i j hij ↦ Subtype.mk_le_mk.mp (hmono hij r))
    ⟨1, Set.forall_mem_range.mpr fun n ↦ (h n r).2.2⟩

/-- Existence of a measurable essential supremum in `OmegaMeas R` for any (possibly uncountable)
family `A : Set (OmegaMeas R)` over a probability space `(R, ρ)`. -/
theorem exists_isEssSup (ρ : Measure R) [IsProbabilityMeasure ρ]
    (A : Set (OmegaMeas R)) :
    ∃ u : OmegaMeas R, IsEssSup ρ A u := by
  let E : Set ℝ := (fun g : OmegaMeas R ↦ ((expectExtract ρ g : unitInterval) : ℝ)) '' finSupSet A
  have hEnonempty : E.Nonempty := ⟨_, ⟨⊥, bot_mem_finSupSet A, rfl⟩⟩
  have hEbdd : BddAbove E := by
    refine ⟨1, ?_⟩
    rintro _ ⟨g, _, rfl⟩
    exact (expectExtract ρ g).2.2
  let M : ℝ := sSup E
  have hle_M : ∀ g ∈ finSupSet A, ((expectExtract ρ g : unitInterval) : ℝ) ≤ M :=
    fun g hg ↦ le_csSup hEbdd ⟨g, hg, rfl⟩
  have hex_g : ∀ n : ℕ, ∃ g : OmegaMeas R, g ∈ finSupSet A ∧
      M - 1 / ((n : ℝ) + 1) < ((expectExtract ρ g : unitInterval) : ℝ) := by
    intro n
    have hlt : M - 1 / ((n : ℝ) + 1) < M := by
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    obtain ⟨y, ⟨g, hg, rfl⟩, hy⟩ := exists_lt_of_lt_csSup hEnonempty hlt
    exact ⟨g, hg, hy⟩
  choose g hg_mem hg_lt using hex_g
  let h : ℕ → OmegaMeas R := Nat.rec (g 0) fun n hn ↦ hn ⊔ g (n + 1)
  have hh_mem : ∀ n : ℕ, h n ∈ finSupSet A := by
    intro n
    induction n with
    | zero => exact hg_mem 0
    | succ n ih => exact sup_mem_finSupSet ih (hg_mem (n + 1))
  have hg_le_h : ∀ n : ℕ, g n ≤ h n := by
    intro n
    cases n with
    | zero => exact le_rfl
    | succ n => exact le_sup_right
  have hh_mono : Monotone h := monotone_nat_of_le_succ fun n ↦ le_sup_left
  let u : OmegaMeas R := iSupNatOmegaMeas h
  have h_le_u : ∀ n : ℕ, h n ≤ u := fun n r ↦ le_iSup (fun m ↦ h m r) n
  have hu_ge_M : M ≤ ((expectExtract ρ u : unitInterval) : ℝ) := by
    by_contra! hlt
    let ε : ℝ := M - ((expectExtract ρ u : unitInterval) : ℝ)
    have hε : 0 < ε := sub_pos.mpr hlt
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    have hstep1 : M - 1 / ((n : ℝ) + 1) < ((expectExtract ρ (g n) : unitInterval) : ℝ) := hg_lt n
    have hstep2 : ((expectExtract ρ (g n) : unitInterval) : ℝ) ≤
        ((expectExtract ρ u : unitInterval) : ℝ) :=
      Subtype.mk_le_mk.mp (expectExtract_mono ρ ((hg_le_h n).trans (h_le_u n)))
    linarith [hn]
  have hu_le_M : ((expectExtract ρ u : unitInterval) : ℝ) ≤ M :=
    le_of_tendsto' (tendsto_expectExtract_of_monotone ρ hh_mono) fun n ↦ hle_M (h n) (hh_mem n)
  have hu_eq_M : ((expectExtract ρ u : unitInterval) : ℝ) = M := le_antisymm hu_le_M hu_ge_M
  refine ⟨u, ⟨?_, ?_⟩⟩
  · intro α hα
    rw [← leOmegaMeasAS_def, leOmegaMeasAS_iff_ae_le]
    let h' : ℕ → OmegaMeas R := fun n ↦ h n ⊔ α
    have hh'_mono : Monotone h' := fun i j hij ↦ sup_le_sup_right (hh_mono hij) α
    have hh'_mem : ∀ n : ℕ, h' n ∈ finSupSet A :=
      fun n ↦ sup_mem_finSupSet (hh_mem n) (mem_finSupSet_of_mem hα)
    have hiSup_h' : iSupNatOmegaMeas h' = u ⊔ α := by
      apply OmegaMeas.ext
      funext r
      change (⨆ n : ℕ, h n r ⊔ α r) = (⨆ n : ℕ, h n r) ⊔ α r
      refine le_antisymm (iSup_le fun n ↦ sup_le_sup_right (le_iSup (fun m ↦ h m r) n) (α r)) ?_
      exact sup_le (iSup_mono fun n ↦ le_sup_left)
        (le_trans (le_sup_right : α r ≤ h 0 r ⊔ α r) (le_iSup (fun m ↦ h m r ⊔ α r) 0))
    have htend' := tendsto_expectExtract_of_monotone ρ hh'_mono
    rw [hiSup_h'] at htend'
    have hle_uα : ((expectExtract ρ (u ⊔ α) : unitInterval) : ℝ) ≤ M :=
      le_of_tendsto' htend' fun n ↦ hle_M (h' n) (hh'_mem n)
    let d : R → ℝ := fun r ↦ (((u ⊔ α) r : unitInterval) : ℝ) - ((u r : unitInterval) : ℝ)
    have hd_nonneg : ∀ r : R, 0 ≤ d r := fun r ↦
      sub_nonneg.mpr (Subtype.mk_le_mk.mp ((le_sup_left : u ≤ u ⊔ α) r))
    have hd_int : Integrable d ρ := ((u ⊔ α).integrable ρ).sub (u.integrable ρ)
    have hd_int_eq : ∫ r : R, d r ∂ρ =
        ((expectExtract ρ (u ⊔ α) : unitInterval) : ℝ) -
          ((expectExtract ρ u : unitInterval) : ℝ) :=
      integral_sub ((u ⊔ α).integrable ρ) (u.integrable ρ)
    have hd_zero : ∫ r : R, d r ∂ρ = 0 := by
      refine le_antisymm ?_ (integral_nonneg hd_nonneg)
      linarith [hd_int_eq, hle_uα, hu_eq_M]
    have hd_ae : d =ᵐ[ρ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall hd_nonneg) hd_int).mp hd_zero
    refine hd_ae.mono fun r hr ↦ ?_
    have heq_r : (u ⊔ α) r = u r := Subtype.ext (sub_eq_zero.mp hr)
    rw [OmegaMeas.sup_apply] at heq_r
    exact (le_max_right (u r) (α r)).trans_eq heq_r
  · intro v hv
    rw [leOmegaMeasAS_iff_ae_le]
    have hall : ∀ᵐ r ∂ρ, ∀ n : ℕ, h n r ≤ v r :=
      ae_all_iff.mpr fun n ↦ ae_le_of_mem_finSupSet ρ hv (hh_mem n)
    exact hall.mono fun r hr ↦ iSup_le fun n ↦ hr n

/-- Chosen measurable essential supremum `ess sup A : OmegaMeas R` of a family
`A : Set (OmegaMeas R)` under a probability measure `ρ`. -/
noncomputable def essSupFamily (ρ : Measure R) [IsProbabilityMeasure ρ]
    (A : Set (OmegaMeas R)) : OmegaMeas R :=
  (exists_isEssSup ρ A).choose

/-- `essSupFamily ρ A` satisfies the defining `IsEssSup` universal property. -/
theorem isEssSup_essSupFamily (ρ : Measure R) [IsProbabilityMeasure ρ]
    (A : Set (OmegaMeas R)) :
    IsEssSup ρ A (essSupFamily ρ A) :=
  (exists_isEssSup ρ A).choose_spec

/-- `essSupFamily ρ A` is an essential upper bound of `A`. -/
theorem isEssUpperBound_essSupFamily (ρ : Measure R) [IsProbabilityMeasure ρ]
    (A : Set (OmegaMeas R)) :
    IsEssUpperBound ρ A (essSupFamily ρ A) :=
  (isEssSup_essSupFamily ρ A).1

/-- Least-upper-bound property of `essSupFamily ρ A` among essential upper bounds of `A`. -/
theorem essSupFamily_le_of_isEssUpperBound (ρ : Measure R) [IsProbabilityMeasure ρ]
    {A : Set (OmegaMeas R)} {v : OmegaMeas R} (hv : IsEssUpperBound ρ A v) :
    leOmegaMeasAS ρ (essSupFamily ρ A) v :=
  (isEssSup_essSupFamily ρ A).2 v hv

/-- Chosen measurable essential infimum `ess inf A : OmegaMeas R` of a family
`A : Set (OmegaMeas R)` under a probability measure `ρ`, obtained by order-reversing `1 - ·`
duality on `unitInterval` from `essSupFamily`. -/
noncomputable def essInfFamily (ρ : Measure R) [IsProbabilityMeasure ρ]
    (A : Set (OmegaMeas R)) : OmegaMeas R :=
  (essSupFamily ρ (OmegaMeas.symm '' A)).symm

/-- `essInfFamily ρ A` satisfies the defining `IsEssInf` universal property. -/
theorem isEssInf_essInfFamily (ρ : Measure R) [IsProbabilityMeasure ρ]
    (A : Set (OmegaMeas R)) :
    IsEssInf ρ A (essInfFamily ρ A) := by
  let B : Set (OmegaMeas R) := OmegaMeas.symm '' A
  let u : OmegaMeas R := essSupFamily ρ B
  refine ⟨?_, ?_⟩
  · intro α hα
    have hub := isEssUpperBound_essSupFamily ρ B α.symm ⟨α, hα, rfl⟩
    have hset : {r : R | essInfFamily ρ A r ≤ α r} = {r : R | α.symm r ≤ u r} :=
      Set.ext fun _ ↦ unitInterval.symm_le_comm
    rwa [hset]
  · intro w hw
    have hwB : IsEssUpperBound ρ B w.symm := by
      rintro _ ⟨α, hα, rfl⟩
      have hset : {r : R | α.symm r ≤ w.symm r} = {r : R | w r ≤ α r} :=
        Set.ext fun r ↦ OmegaMeas.symm_le_symm_iff α w r
      rw [hset]
      exact hw α hα
    have hle := essSupFamily_le_of_isEssUpperBound ρ hwB
    have hset : {r : R | w r ≤ essInfFamily ρ A r} = {r : R | u r ≤ w.symm r} :=
      Set.ext fun _ ↦ unitInterval.le_symm_comm
    change ρ {r : R | w r ≤ essInfFamily ρ A r} = 1
    rwa [hset]

/-- Existence of a measurable essential infimum in `OmegaMeas R` for any (possibly uncountable)
family `A : Set (OmegaMeas R)` over a probability space `(R, ρ)`. -/
theorem exists_isEssInf (ρ : Measure R) [IsProbabilityMeasure ρ]
    (A : Set (OmegaMeas R)) :
    ∃ l : OmegaMeas R, IsEssInf ρ A l :=
  ⟨essInfFamily ρ A, isEssInf_essInfFamily ρ A⟩

/-- `essInfFamily ρ A` is an essential lower bound of `A`. -/
theorem isEssLowerBound_essInfFamily (ρ : Measure R) [IsProbabilityMeasure ρ]
    (A : Set (OmegaMeas R)) :
    IsEssLowerBound ρ A (essInfFamily ρ A) :=
  (isEssInf_essInfFamily ρ A).1

/-- Greatest-lower-bound property of `essInfFamily ρ A` among essential lower bounds of `A`. -/
theorem le_essInfFamily_of_isEssLowerBound (ρ : Measure R) [IsProbabilityMeasure ρ]
    {A : Set (OmegaMeas R)} {w : OmegaMeas R} (hw : IsEssLowerBound ρ A w) :
    leOmegaMeasAS ρ w (essInfFamily ρ A) :=
  (isEssInf_essInfFamily ρ A).2 w hw

/-- Indexed measurable essential supremum `ess sup_{i : ι} f i : OmegaMeas R`. -/
noncomputable def essSupIdx (ρ : Measure R) [IsProbabilityMeasure ρ]
    {ι : Sort w} (f : ι → OmegaMeas R) : OmegaMeas R :=
  essSupFamily ρ (Set.range f)

/-- Unfolding equation for `essSupIdx`. -/
theorem essSupIdx_def (ρ : Measure R) [IsProbabilityMeasure ρ]
    {ι : Sort w} (f : ι → OmegaMeas R) :
    essSupIdx ρ f = essSupFamily ρ (Set.range f) :=
  rfl

/-- Indexed measurable essential infimum `ess inf_{i : ι} f i : OmegaMeas R`. -/
noncomputable def essInfIdx (ρ : Measure R) [IsProbabilityMeasure ρ]
    {ι : Sort w} (f : ι → OmegaMeas R) : OmegaMeas R :=
  essInfFamily ρ (Set.range f)

/-- Unfolding equation for `essInfIdx`. -/
theorem essInfIdx_def (ρ : Measure R) [IsProbabilityMeasure ρ]
    {ι : Sort w} (f : ι → OmegaMeas R) :
    essInfIdx ρ f = essInfFamily ρ (Set.range f) :=
  rfl

end EssentialSupInf

/-! ### 3. Complete Heyting algebra (`Order.Frame`) structure on `OmegaAS` and collapse -/

section FrameAndCollapse

variable {R : Type u} [MeasurableSpace R]

private theorem aeEqOmega_inf {ρ : Measure R} {α₁ α₂ β₁ β₂ : OmegaMeas R}
    (hα : aeEqOmega ρ α₁ α₂) (hβ : aeEqOmega ρ β₁ β₂) :
    aeEqOmega ρ (α₁ ⊓ β₁) (α₂ ⊓ β₂) := by
  rw [aeEqOmega_iff_aeEq] at *
  exact hα.mp (hβ.mono fun r eβ eα ↦ by simp [eα, eβ])

private theorem aeEqOmega_sup {ρ : Measure R} {α₁ α₂ β₁ β₂ : OmegaMeas R}
    (hα : aeEqOmega ρ α₁ α₂) (hβ : aeEqOmega ρ β₁ β₂) :
    aeEqOmega ρ (α₁ ⊔ β₁) (α₂ ⊔ β₂) := by
  rw [aeEqOmega_iff_aeEq] at *
  exact hα.mp (hβ.mono fun r eβ eα ↦ by simp [eα, eβ])

private theorem aeEqOmega_himp {ρ : Measure R} {α₁ α₂ β₁ β₂ : OmegaMeas R}
    (hα : aeEqOmega ρ α₁ α₂) (hβ : aeEqOmega ρ β₁ β₂) :
    aeEqOmega ρ (α₁ ⇨ β₁) (α₂ ⇨ β₂) := by
  rw [aeEqOmega_iff_aeEq] at *
  exact hα.mp (hβ.mono fun r eβ eα ↦ by simp [eα, eβ])

private theorem aeEqOmega_compl {ρ : Measure R} {α₁ α₂ : OmegaMeas R}
    (hα : aeEqOmega ρ α₁ α₂) :
    aeEqOmega ρ α₁ᶜ α₂ᶜ :=
  aeEqOmega_himp hα (aeEqOmega_refl ρ ⊥)

/-- Over any probability space `(R, ρ)`, the almost-sure quotient `OmegaAS ρ` forms an
`Order.Frame` (complete Heyting algebra), and hence canonically a `CompleteHeytingPrealgebra` via
`instCompleteHeytingPrealgebraOfFrame`, with pointwise `⊓`, `⊔`, and Gödel implication `⇨` and
essential supremum/infimum arbitrary joins and meets. -/
noncomputable instance instFrameOmegaAS (ρ : Measure R) [IsProbabilityMeasure ρ] :
    Order.Frame (OmegaAS ρ) where
  __ := instPartialOrderOmegaAS ρ
  sup := Quotient.map₂ (· ⊔ ·) fun _ _ h₁ _ _ h₂ ↦ by exact aeEqOmega_sup h₁ h₂
  le_sup_left := by exact OmegaAS.ind₂ fun _ _ ↦ mkOmegaAS_mono le_sup_left
  le_sup_right := by exact OmegaAS.ind₂ fun _ _ ↦ mkOmegaAS_mono le_sup_right
  sup_le := by
    refine OmegaAS.ind₃ fun α β γ h₁ h₂ ↦ ?_
    change mkOmegaAS (α ⊔ β) ≤ mkOmegaAS γ
    rw [mkOmegaAS_le_mkOmegaAS_iff_ae] at h₁ h₂ ⊢
    exact h₁.mp (h₂.mono fun _ hβ hα ↦ max_le hα hβ)
  inf := Quotient.map₂ (· ⊓ ·) fun _ _ h₁ _ _ h₂ ↦ by exact aeEqOmega_inf h₁ h₂
  inf_le_left := by exact OmegaAS.ind₂ fun _ _ ↦ mkOmegaAS_mono inf_le_left
  inf_le_right := by exact OmegaAS.ind₂ fun _ _ ↦ mkOmegaAS_mono inf_le_right
  le_inf := by
    refine OmegaAS.ind₃ fun α β γ h₁ h₂ ↦ ?_
    change mkOmegaAS α ≤ mkOmegaAS (β ⊓ γ)
    rw [mkOmegaAS_le_mkOmegaAS_iff_ae] at h₁ h₂ ⊢
    exact h₁.mp (h₂.mono fun _ hβ hα ↦ le_min hα hβ)
  sSup S := mkOmegaAS (essSupFamily ρ {α : OmegaMeas R | mkOmegaAS α ∈ S})
  isLUB_sSup := by
    intro S
    refine ⟨?_, ?_⟩
    · intro a ha
      obtain ⟨α, rfl⟩ := mkOmegaAS_surjective ρ a
      exact isEssUpperBound_essSupFamily ρ {β : OmegaMeas R | mkOmegaAS β ∈ S} α ha
    · intro b hb
      obtain ⟨v, rfl⟩ := mkOmegaAS_surjective ρ b
      exact essSupFamily_le_of_isEssUpperBound ρ fun α hα ↦ hb hα
  sInf S := mkOmegaAS (essInfFamily ρ {α : OmegaMeas R | mkOmegaAS α ∈ S})
  isGLB_sInf := by
    intro S
    refine ⟨?_, ?_⟩
    · intro a ha
      obtain ⟨α, rfl⟩ := mkOmegaAS_surjective ρ a
      exact isEssLowerBound_essInfFamily ρ {β : OmegaMeas R | mkOmegaAS β ∈ S} α ha
    · intro b hb
      obtain ⟨w, rfl⟩ := mkOmegaAS_surjective ρ b
      exact le_essInfFamily_of_isEssLowerBound ρ fun α hα ↦ hb hα
  top := mkOmegaAS ⊤
  le_top := by exact OmegaAS.ind fun _ ↦ mkOmegaAS_mono le_top
  bot := mkOmegaAS ⊥
  bot_le := by exact OmegaAS.ind fun _ ↦ mkOmegaAS_mono bot_le
  himp := Quotient.map₂ (· ⇨ ·) fun _ _ h₁ _ _ h₂ ↦ by exact aeEqOmega_himp h₁ h₂
  le_himp_iff := by
    refine OmegaAS.ind₃ fun α β γ ↦ ?_
    change mkOmegaAS α ≤ mkOmegaAS (β ⇨ γ) ↔ mkOmegaAS (α ⊓ β) ≤ mkOmegaAS γ
    rw [mkOmegaAS_le_mkOmegaAS_iff_ae, mkOmegaAS_le_mkOmegaAS_iff_ae]
    exact Filter.eventually_congr (Filter.Eventually.of_forall fun _ ↦ le_himp_iff)
  compl := Quotient.map (·ᶜ) fun _ _ h ↦ by exact aeEqOmega_compl h
  himp_bot := by exact OmegaAS.ind fun _ ↦ rfl

/-- Default element of `OmegaAS ρ` over a probability space, given by `⊥`. -/
noncomputable instance instInhabitedOmegaAS (ρ : Measure R) [IsProbabilityMeasure ρ] :
    Inhabited (OmegaAS ρ) :=
  ⟨⊥⟩

/-- Quotient projection of `⊤` in `OmegaMeas R` is `⊤` in `OmegaAS ρ`. -/
@[simp, grind =]
theorem mkOmegaAS_top {ρ : Measure R} [IsProbabilityMeasure ρ] :
    mkOmegaAS (ρ := ρ) (⊤ : OmegaMeas R) = ⊤ :=
  rfl

/-- Quotient projection of `⊥` in `OmegaMeas R` is `⊥` in `OmegaAS ρ`. -/
@[simp, grind =]
theorem mkOmegaAS_bot {ρ : Measure R} [IsProbabilityMeasure ρ] :
    mkOmegaAS (ρ := ρ) (⊥ : OmegaMeas R) = ⊥ :=
  rfl

/-- Binary meet in `OmegaAS ρ` is represented by pointwise minimum on `OmegaMeas R`. -/
@[simp, grind =]
theorem mkOmegaAS_inf {ρ : Measure R} [IsProbabilityMeasure ρ] (α β : OmegaMeas R) :
    mkOmegaAS (ρ := ρ) α ⊓ mkOmegaAS β = mkOmegaAS (α ⊓ β) :=
  rfl

/-- Binary join in `OmegaAS ρ` is represented by pointwise maximum on `OmegaMeas R`. -/
@[simp, grind =]
theorem mkOmegaAS_sup {ρ : Measure R} [IsProbabilityMeasure ρ] (α β : OmegaMeas R) :
    mkOmegaAS (ρ := ρ) α ⊔ mkOmegaAS β = mkOmegaAS (α ⊔ β) :=
  rfl

/-- Heyting implication in `OmegaAS ρ` is represented by pointwise Gödel implication on
`OmegaMeas R`. -/
@[simp, grind =]
theorem mkOmegaAS_himp {ρ : Measure R} [IsProbabilityMeasure ρ] (α β : OmegaMeas R) :
    mkOmegaAS (ρ := ρ) α ⇨ mkOmegaAS β = mkOmegaAS (α ⇨ β) :=
  rfl

/-- Heyting pseudocomplement in `OmegaAS ρ` is represented by pointwise pseudocomplement on
`OmegaMeas R`. -/
@[simp, grind =]
theorem mkOmegaAS_compl {ρ : Measure R} [IsProbabilityMeasure ρ] (α : OmegaMeas R) :
    (mkOmegaAS (ρ := ρ) α)ᶜ = mkOmegaAS αᶜ :=
  rfl

/-- Arbitrary indexed joins in `OmegaAS ρ` are represented by `essSupIdx ρ`. -/
theorem iSup_mkOmegaAS {ρ : Measure R} [IsProbabilityMeasure ρ]
    {ι : Sort w} (f : ι → OmegaMeas R) :
    (⨆ i : ι, mkOmegaAS (ρ := ρ) (f i)) = mkOmegaAS (essSupIdx ρ f) := by
  refine le_antisymm ?_ ?_
  · exact iSup_le fun i ↦ isEssUpperBound_essSupFamily ρ (Set.range f) (f i) ⟨i, rfl⟩
  · obtain ⟨v, hv_eq⟩ := mkOmegaAS_surjective ρ (⨆ i : ι, mkOmegaAS (ρ := ρ) (f i))
    rw [← hv_eq]
    refine essSupFamily_le_of_isEssUpperBound ρ ?_
    rintro _ ⟨i, rfl⟩
    have hle : mkOmegaAS (ρ := ρ) (f i) ≤ ⨆ j : ι, mkOmegaAS (ρ := ρ) (f j) :=
      le_iSup (fun j ↦ mkOmegaAS (ρ := ρ) (f j)) i
    rwa [← hv_eq, mkOmegaAS_le_mkOmegaAS_iff] at hle

/-- Arbitrary indexed meets in `OmegaAS ρ` are represented by `essInfIdx ρ`. -/
theorem iInf_mkOmegaAS {ρ : Measure R} [IsProbabilityMeasure ρ]
    {ι : Sort w} (f : ι → OmegaMeas R) :
    (⨅ i : ι, mkOmegaAS (ρ := ρ) (f i)) = mkOmegaAS (essInfIdx ρ f) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨w, hw_eq⟩ := mkOmegaAS_surjective ρ (⨅ i : ι, mkOmegaAS (ρ := ρ) (f i))
    rw [← hw_eq]
    refine le_essInfFamily_of_isEssLowerBound ρ ?_
    rintro _ ⟨i, rfl⟩
    have hle : (⨅ j : ι, mkOmegaAS (ρ := ρ) (f j)) ≤ mkOmegaAS (ρ := ρ) (f i) :=
      iInf_le (fun j ↦ mkOmegaAS (ρ := ρ) (f j)) i
    rwa [← hw_eq, mkOmegaAS_le_mkOmegaAS_iff] at hle
  · exact le_iInf fun i ↦ isEssLowerBound_essInfFamily ρ (Set.range f) (f i) ⟨i, rfl⟩

/-- Supremum of `mkOmegaAS '' A` in `OmegaAS ρ` is represented by `essSupFamily ρ A`. -/
theorem sSup_image_mkOmegaAS {ρ : Measure R} [IsProbabilityMeasure ρ]
    (A : Set (OmegaMeas R)) :
    sSup (mkOmegaAS (ρ := ρ) '' A) = mkOmegaAS (essSupFamily ρ A) := by
  refine le_antisymm ?_ ?_
  · rw [sSup_image]
    exact iSup₂_le fun α hα ↦ isEssUpperBound_essSupFamily ρ A α hα
  · obtain ⟨v, hv_eq⟩ := mkOmegaAS_surjective ρ (sSup (mkOmegaAS (ρ := ρ) '' A))
    rw [← hv_eq]
    refine essSupFamily_le_of_isEssUpperBound ρ fun α hα ↦ ?_
    have hle : mkOmegaAS (ρ := ρ) α ≤ sSup (mkOmegaAS (ρ := ρ) '' A) := le_sSup ⟨α, hα, rfl⟩
    rwa [← hv_eq, mkOmegaAS_le_mkOmegaAS_iff] at hle

/-- Infimum of `mkOmegaAS '' A` in `OmegaAS ρ` is represented by `essInfFamily ρ A`. -/
theorem sInf_image_mkOmegaAS {ρ : Measure R} [IsProbabilityMeasure ρ]
    (A : Set (OmegaMeas R)) :
    sInf (mkOmegaAS (ρ := ρ) '' A) = mkOmegaAS (essInfFamily ρ A) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨w, hw_eq⟩ := mkOmegaAS_surjective ρ (sInf (mkOmegaAS (ρ := ρ) '' A))
    rw [← hw_eq]
    refine le_essInfFamily_of_isEssLowerBound ρ fun α hα ↦ ?_
    have hle : sInf (mkOmegaAS (ρ := ρ) '' A) ≤ mkOmegaAS (ρ := ρ) α := sInf_le ⟨α, hα, rfl⟩
    rwa [← hw_eq, mkOmegaAS_le_mkOmegaAS_iff] at hle
  · rw [sInf_image]
    exact le_iInf₂ fun α hα ↦ isEssLowerBound_essInfFamily ρ A α hα

private theorem measurableSet_eq_one_omegaMeas (α : OmegaMeas R) :
    MeasurableSet {r : R | α r = 1} := by
  have heq : {r : R | α r = 1} = {r : R | (1 : unitInterval) ≤ α r} := by
    ext r
    exact ⟨fun h ↦ h.ge, fun h ↦ le_antisymm unitInterval.le_one' h⟩
  rw [heq]
  exact measurableSet_le measurable_const α.measurable

private theorem measure_eq_one_iff_ae_eq_one (ρ : Measure R) [IsProbabilityMeasure ρ]
    (α : OmegaMeas R) :
    ρ {r : R | α r = 1} = 1 ↔ ∀ᵐ r ∂ρ, α r = 1 := by
  rw [ae_iff]
  exact (prob_compl_eq_zero_iff (measurableSet_eq_one_omegaMeas α)).symm

/-- Canonical Boolean probability-one collapse `OmegaAS ρ → Bool`, sending `[α]` to `true`
if and only if `ρ {r : R | α r = 1} = 1` (equivalently `α r = 1` for `ρ`-almost every tape `r`). -/
noncomputable def probOneCollapse {ρ : Measure R} [IsProbabilityMeasure ρ] :
    OmegaAS ρ → Bool :=
  Quotient.lift
    (fun α : OmegaMeas R ↦ @decide (ρ {r : R | α r = 1} = 1) (Classical.propDecidable _))
    fun α β h ↦ by
      simp only [decide_eq_decide]
      rw [measure_eq_one_iff_ae_eq_one, measure_eq_one_iff_ae_eq_one]
      exact Filter.eventually_congr (((aeEqOmega_iff_aeEq ρ α β).mp h).mono fun _ hr ↦ by rw [hr])

/-- Evaluating `probOneCollapse` at `mkOmegaAS α` yields `true` if and only if
`ρ {r : R | α r = 1} = 1`. -/
@[simp, grind =]
theorem probOneCollapse_mkOmegaAS_eq_true_iff {ρ : Measure R} [IsProbabilityMeasure ρ]
    (α : OmegaMeas R) :
    probOneCollapse (mkOmegaAS (ρ := ρ) α) = true ↔ ρ {r : R | α r = 1} = 1 :=
  @decide_eq_true_iff (ρ {r : R | α r = 1} = 1) (Classical.propDecidable _)

/-- Almost-everywhere characterization of `probOneCollapse (mkOmegaAS α) = true`. -/
theorem probOneCollapse_mkOmegaAS_eq_true_iff_ae {ρ : Measure R} [IsProbabilityMeasure ρ]
    (α : OmegaMeas R) :
    probOneCollapse (mkOmegaAS (ρ := ρ) α) = true ↔ ∀ᵐ r ∂ρ, α r = 1 :=
  (probOneCollapse_mkOmegaAS_eq_true_iff α).trans (measure_eq_one_iff_ae_eq_one ρ α)

/-- `probOneCollapse a = true` holds if and only if `a` equals the top element `⊤` of
`OmegaAS ρ`. -/
theorem probOneCollapse_eq_true_iff_eq_top {ρ : Measure R} [IsProbabilityMeasure ρ]
    (a : OmegaAS ρ) :
    probOneCollapse a = true ↔ a = ⊤ := by
  obtain ⟨α, rfl⟩ := mkOmegaAS_surjective ρ a
  rw [probOneCollapse_mkOmegaAS_eq_true_iff_ae, ← mkOmegaAS_top, mkOmegaAS_eq_iff_aeEq]
  exact Iff.rfl

/-- Probability-one collapse sends `⊤` in `OmegaAS ρ` to `true`. -/
@[simp, grind =]
theorem probOneCollapse_top {ρ : Measure R} [IsProbabilityMeasure ρ] :
    probOneCollapse (⊤ : OmegaAS ρ) = true :=
  (probOneCollapse_eq_true_iff_eq_top ⊤).mpr rfl

/-- Monotonicity of `probOneCollapse` with respect to the almost-sure order on `OmegaAS ρ`. -/
theorem probOneCollapse_mono {ρ : Measure R} [IsProbabilityMeasure ρ] :
    Monotone (probOneCollapse (ρ := ρ)) := by
  intro a b hab
  cases ha : probOneCollapse a with
  | false => exact Bool.false_le _
  | true =>
    have hatop : a = ⊤ := (probOneCollapse_eq_true_iff_eq_top a).mp ha
    have hbtop : b = ⊤ := top_unique (hatop ▸ hab)
    rw [hbtop, probOneCollapse_top]

/-- Preservation of binary meets by `probOneCollapse`: `[α] ⊓ [β]` holds with probability `1` if
and only if both `[α]` and `[β]` hold with probability `1`. -/
@[simp, grind =]
theorem probOneCollapse_inf {ρ : Measure R} [IsProbabilityMeasure ρ]
    (a b : OmegaAS ρ) :
    probOneCollapse (a ⊓ b) = (probOneCollapse a && probOneCollapse b) := by
  refine Bool.eq_iff_iff.mpr ?_
  rw [Bool.and_eq_true, probOneCollapse_eq_true_iff_eq_top,
    probOneCollapse_eq_true_iff_eq_top, probOneCollapse_eq_true_iff_eq_top]
  exact inf_eq_top_iff

end FrameAndCollapse

/-! ### 4. Almost-sure tape modality `asTapeModality` and evidenced frame `efTapeAS` -/

section AlmostSureModalityAndEF

variable {R : Type u} [MeasurableSpace R]

/-- Over a countable outcome space `X`, the measurable tape modality `tapeModalityMeas` respects
`aeEqOmega ρ`: changing postconditions on countably many `ρ`-null sets alters the resulting
precondition only on their countable union, which is again `ρ`-null. -/
theorem aeEqOmega_tapeModalityMeas (ρ : Measure R) {X : Type v} [Countable X]
    (m : TapeM R X) {ψ ψ' : X → OmegaMeas R}
    (hψ : ∀ x : X, aeEqOmega ρ (ψ x) (ψ' x)) :
    aeEqOmega ρ (tapeModalityMeas m ψ) (tapeModalityMeas m ψ') := by
  have hnull : ρ (⋃ x : X, {r : R | ψ x r ≠ ψ' x r}) = 0 :=
    measure_iUnion_null hψ
  refine measure_mono_null (fun r hr ↦ ?_) hnull
  change tapeModalityMeas m ψ r ≠ tapeModalityMeas m ψ' r at hr
  rw [Set.mem_iUnion]
  cases hmr : m r with
  | bot =>
    exfalso
    apply hr
    simp [hmr]
  | val x =>
    refine ⟨x, ?_⟩
    simpa [hmr] using hr

/-- Almost-sure monotonicity of `tapeModalityMeas` over a countable outcome space. -/
theorem leOmegaMeasAS_tapeModalityMeas (ρ : Measure R) [IsProbabilityMeasure ρ]
    {X : Type v} [Countable X] (m : TapeM R X) {ψ χ : X → OmegaMeas R}
    (h : ∀ x : X, leOmegaMeasAS ρ (ψ x) (χ x)) :
    leOmegaMeasAS ρ (tapeModalityMeas m ψ) (tapeModalityMeas m χ) := by
  rw [leOmegaMeasAS_iff_ae_le]
  have hall : ∀ᵐ r ∂ρ, ∀ x : X, ψ x r ≤ χ x r :=
    ae_all_iff.mpr fun x ↦ (leOmegaMeasAS_iff_ae_le ρ (ψ x) (χ x)).mp (h x)
  exact hall.mono fun r hr ↦ WithDiv.liftPred_mono (fun x ↦ hr x) (m r)

/-- Extensional almost-sure tape modality `⟨⋄ x ← m⟩^{a.s.} ψ(x)` on `OmegaAS ρ` over countable
outcome spaces `X`, defined by applying `tapeModalityMeas m` to measurable representatives. -/
noncomputable def asTapeModality (ρ : Measure R)
    {X : Type v} [Countable X] (m : TapeM R X) (ψ : X → OmegaAS ρ) : OmegaAS ρ :=
  mkOmegaAS (tapeModalityMeas m (fun x ↦ Quotient.out (ψ x)))

/-- Representative-independent characterization of `asTapeModality`: on quotient classes
`x ↦ mkOmegaAS (ψ x)`, `asTapeModality ρ m` equals `mkOmegaAS (tapeModalityMeas m ψ)`. -/
theorem asTapeModality_mkOmegaAS (ρ : Measure R)
    {X : Type v} [Countable X] (m : TapeM R X) (ψ : X → OmegaMeas R) :
    asTapeModality ρ m (fun x ↦ mkOmegaAS (ψ x)) = mkOmegaAS (tapeModalityMeas m ψ) := by
  apply mkOmegaAS_eq_iff.mpr
  refine aeEqOmega_tapeModalityMeas ρ m fun x ↦ ?_
  exact mkOmegaAS_eq_iff.mp (mkOmegaAS_out (mkOmegaAS (ψ x)))

/-- Computing `asTapeModality ρ m barψ` from any family of measurable representatives `ψ` with
`mkOmegaAS (ψ x) = barψ x` for all `x : X`. -/
theorem asTapeModality_eq_mkOmegaAS (ρ : Measure R)
    {X : Type v} [Countable X] (m : TapeM R X) {barψ : X → OmegaAS ρ} {ψ : X → OmegaMeas R}
    (hψ : ∀ x : X, mkOmegaAS (ψ x) = barψ x) :
    asTapeModality ρ m barψ = mkOmegaAS (tapeModalityMeas m ψ) := by
  have heq : barψ = fun x ↦ mkOmegaAS (ψ x) := funext fun x ↦ (hψ x).symm
  rw [heq, asTapeModality_mkOmegaAS]

/-- Exact After-Return identity for `asTapeModality` on `TapeM.pure`. -/
@[simp, grind =]
theorem asTapeModality_pure (ρ : Measure R)
    {X : Type v} [Countable X] (x : X) (ψ : X → OmegaAS ρ) :
    asTapeModality ρ (TapeM.pure x : TapeM R X) ψ = ψ x := by
  rw [asTapeModality, tapeModalityMeas_pure, mkOmegaAS_out]

/-- Divergence law: `asTapeModality` on `TapeM.bot` evaluates to `⊥` in `OmegaAS ρ`. -/
@[simp, grind =]
theorem asTapeModality_bot (ρ : Measure R) [IsProbabilityMeasure ρ]
    {X : Type v} [Countable X] (ψ : X → OmegaAS ρ) :
    asTapeModality ρ (TapeM.bot : TapeM R X) ψ = ⊥ := by
  rw [asTapeModality, tapeModalityMeas_bot, mkOmegaAS_bot]

/-- Naturality of `asTapeModality` along `TapeM.map` between countable outcome spaces. -/
@[simp, grind =]
theorem asTapeModality_map (ρ : Measure R)
    {X : Type v} {Y : Type w} [Countable X] [Countable Y]
    (g : X → Y) (m : TapeM R X) (ψ : Y → OmegaAS ρ) :
    asTapeModality ρ (m.map g) ψ = asTapeModality ρ m (ψ ∘ g) := by
  rw [asTapeModality, tapeModalityMeas_map]
  rfl

/-- Exact After-Bind identity for `asTapeModality` along `TapeM.bind` across countable outcome
spaces. -/
@[simp, grind =]
theorem asTapeModality_bind (ρ : Measure R)
    {X : Type v} {Y : Type w} [Countable X] [Countable Y]
    (m : TapeM R X) (f : X → TapeM R Y) (ψ : Y → OmegaAS ρ) :
    asTapeModality ρ (m.bind f) ψ =
      asTapeModality ρ m (fun x ↦ asTapeModality ρ (f x) ψ) := by
  have hrep :
      (fun x : X ↦ asTapeModality ρ (f x) ψ) =
        fun x : X ↦ mkOmegaAS (tapeModalityMeas (f x) (fun y ↦ Quotient.out (ψ y))) := rfl
  rw [hrep, asTapeModality_mkOmegaAS, asTapeModality, tapeModalityMeas_bind]

/-- Internal monotonicity of `asTapeModality` over countable outcome spaces `X` with respect to the
Heyting implication and countable infimum on `OmegaAS ρ`. -/
theorem asTapeModality_internal_mono (ρ : Measure R) [IsProbabilityMeasure ρ]
    {X : Type v} [Countable X] (m : TapeM R X) (φ₁ φ₂ : X → OmegaAS ρ) :
    (⨅ x : X, φ₁ x ⇨ φ₂ x) ≤ asTapeModality ρ m φ₁ ⇨ asTapeModality ρ m φ₂ := by
  let ψ₁ : X → OmegaMeas R := fun x ↦ Quotient.out (φ₁ x)
  let ψ₂ : X → OmegaMeas R := fun x ↦ Quotient.out (φ₂ x)
  have h₁ : φ₁ = fun x ↦ mkOmegaAS (ψ₁ x) := funext fun x ↦ (mkOmegaAS_out (φ₁ x)).symm
  have h₂ : φ₂ = fun x ↦ mkOmegaAS (ψ₂ x) := funext fun x ↦ (mkOmegaAS_out (φ₂ x)).symm
  rw [h₁, h₂]
  simp only [mkOmegaAS_himp]
  rw [iInf_mkOmegaAS, asTapeModality_mkOmegaAS, asTapeModality_mkOmegaAS, mkOmegaAS_himp,
    mkOmegaAS_le_mkOmegaAS_iff_ae]
  let l : OmegaMeas R := essInfIdx ρ (fun x : X ↦ ψ₁ x ⇨ ψ₂ x)
  have hall : ∀ᵐ r ∂ρ, ∀ x : X, l r ≤ (ψ₁ x ⇨ ψ₂ x) r :=
    ae_all_iff.mpr fun x ↦
      (leOmegaMeasAS_iff_ae_le ρ l (ψ₁ x ⇨ ψ₂ x)).mp
        (isEssLowerBound_essInfFamily ρ
          (Set.range fun y : X ↦ ψ₁ y ⇨ ψ₂ y) (ψ₁ x ⇨ ψ₂ x) ⟨x, rfl⟩)
  refine hall.mono fun r hr ↦ ?_
  have hle_iInf : l r ≤ ⨅ x : X, (ψ₁ x r ⇨ ψ₂ x r) := le_iInf fun x ↦ hr x
  have hmod := tapeModality_internal_mono m (fun x ↦ (ψ₁ x : OmegaR R))
    (fun x ↦ (ψ₂ x : OmegaR R)) r
  rw [iInf_apply] at hmod
  exact hle_iInf.trans hmod

/-- Bundled `CountableMModality` structure on `asTapeModality ρ` for `TapeM R` valued in the
extensional frame `OmegaAS ρ`. -/
noncomputable def asTapeCountableMModality (ρ : Measure R) [IsProbabilityMeasure ρ] :
    CountableMModality (TapeM.{u, v} R) (OmegaAS ρ) where
  diamond m ψ := asTapeModality ρ m ψ
  diamond_map := by exact fun g m ψ ↦ asTapeModality_map ρ g m ψ
  after_return := by exact fun φ a ↦ (asTapeModality_pure ρ a φ).ge
  after_bind := by exact fun m f φ ↦ (asTapeModality_bind ρ m f φ).ge
  internal_mono := by exact fun m φ₁ φ₂ ↦ asTapeModality_internal_mono ρ m φ₁ φ₂

/-- Action of `asTapeCountableMModality ρ` coincides with `asTapeModality ρ`. -/
@[simp, grind =]
theorem asTapeCountableMModality_diamond (ρ : Measure R) [IsProbabilityMeasure ρ]
    {X : Type v} [Countable X] (m : TapeM R X) (ψ : X → OmegaAS ρ) :
    (asTapeCountableMModality ρ).diamond m ψ = asTapeModality ρ m ψ :=
  rfl

/-- External monotonicity of `asTapeModality ρ`. -/
theorem asTapeModality_mono (ρ : Measure R) [IsProbabilityMeasure ρ]
    {X : Type v} [Countable X] (m : TapeM R X) {φ₁ φ₂ : X → OmegaAS ρ}
    (h : ∀ x : X, φ₁ x ≤ φ₂ x) :
    asTapeModality ρ m φ₁ ≤ asTapeModality ρ m φ₂ :=
  (asTapeCountableMModality ρ).mono m h

/-- Almost-sure monadic core `(Code, TapeM R Code, OmegaAS ρ, asTapeModality ρ)` over a countable
code space. -/
noncomputable def asTapeCore (ρ : Measure R) [IsProbabilityMeasure ρ]
    {Code : Type v} [Countable Code] (app : Code → Code → TapeM R Code) :
    MonadicCore Code (TapeM R Code) (OmegaAS ρ) :=
  MonadicCore.ofCountableMModality app (asTapeCountableMModality ρ)

/-- Underlying code application of `asTapeCore ρ app`. -/
@[simp, grind =]
theorem asTapeCore_app (ρ : Measure R) [IsProbabilityMeasure ρ]
    {Code : Type v} [Countable Code] (app : Code → Code → TapeM R Code) (e c : Code) :
    (asTapeCore ρ app).app e c = app e c :=
  rfl

/-- Underlying postcondition transformer of `asTapeCore ρ app`. -/
@[simp, grind =]
theorem asTapeCore_afterApp (ρ : Measure R) [IsProbabilityMeasure ρ]
    {Code : Type v} [Countable Code] (app : Code → Code → TapeM R Code)
    (m : TapeM R Code) (ψ : Code → OmegaAS ρ) :
    (asTapeCore ρ app).afterApp m ψ = asTapeModality ρ m ψ :=
  rfl

/-- The almost-sure tape evidenced frame `EF_R^{a.s.}` induced by `asTapeCore ρ app`, with
extensional propositions `Code → OmegaAS ρ` and evidence terms `Code`. -/
noncomputable def efTapeAS (ρ : Measure R) [IsProbabilityMeasure ρ]
    {Code : Type v} [Countable Code] (app : Code → Code → TapeM R Code) :
    EvidencedFrame.{max v u, v} :=
  (asTapeCore ρ app).toEvidencedFrame

/-- Characterization of entailment in `efTapeAS ρ app`: `φ -[e]-> ψ` holds if and only if
`φ c ≤ asTapeModality ρ (app e c) ψ` holds in `OmegaAS ρ` for every input code `c`. -/
@[simp, grind =]
theorem entails_efTapeAS_iff (ρ : Measure R) [IsProbabilityMeasure ρ]
    {Code : Type v} [Countable Code] (app : Code → Code → TapeM R Code)
    (φ : Code → OmegaAS ρ) (e : Code) (ψ : Code → OmegaAS ρ) :
    (efTapeAS ρ app).Entails φ e ψ ↔
      ∀ c : Code, φ c ≤ asTapeModality ρ (app e c) ψ :=
  Iff.rfl

/-- Whenever `(Code, app)` is a countable-code monadic combinatory algebra over `TapeM R`, the
induced almost-sure tape evidenced frame `efTapeAS ρ app` is reflexive and transitive
(`IsPreorderEvidencedFrame`), inducing a preordered realizability tripos on all fibers. -/
instance instIsPreorderEvidencedFrameEfTapeAS (ρ : Measure R) [IsProbabilityMeasure ρ]
    {Code : Type v} [Countable Code] (app : Code → Code → TapeM R Code)
    [IsCountableMonadicCombinatoryAlgebra Code (TapeM R) app] :
    (efTapeAS ρ app).IsPreorderEvidencedFrame :=
  MonadicCore.instIsPreorderEvidencedFrameOfCountableMModality app (asTapeCountableMModality ρ)

end AlmostSureModalityAndEF

/-! ### 5. Pointwise-to-almost-sure projection, null-singleton strictness, and expectation -/

section ProjectionStrictnessAndExtraction

variable {R : Type u} [MeasurableSpace R]

/-- Pointwise quotient projection `[φ] : Code → OmegaAS ρ` of a measurable tape-indexed predicate
`φ : Code → OmegaMeas R`. -/
def mkPredAS {ρ : Measure R} {Code : Type v} (φ : Code → OmegaMeas R) : Code → OmegaAS ρ :=
  fun c ↦ mkOmegaAS (φ c)

/-- Pointwise evaluation of `mkPredAS`. -/
@[simp, grind =]
theorem mkPredAS_apply {ρ : Measure R} {Code : Type v} (φ : Code → OmegaMeas R) (c : Code) :
    mkPredAS (ρ := ρ) φ c = mkOmegaAS (φ c) :=
  rfl

/-- Evaluating `asTapeModality ρ m` on a projected measurable predicate `mkPredAS ψ` yields
`mkOmegaAS (tapeModalityMeas m ψ)`. -/
@[simp, grind =]
theorem asTapeModality_mkPredAS (ρ : Measure R)
    {X : Type v} [Countable X] (m : TapeM R X) (ψ : X → OmegaMeas R) :
    asTapeModality ρ m (mkPredAS ψ) = mkOmegaAS (tapeModalityMeas m ψ) :=
  asTapeModality_mkOmegaAS ρ m ψ

/-- Probability-one characterization of `efTapeAS ρ app` entailment on projected measurable
predicates `mkPredAS φ` and `mkPredAS ψ`. -/
theorem entails_efTapeAS_mkPredAS_iff (ρ : Measure R) [IsProbabilityMeasure ρ]
    {Code : Type v} [Countable Code] (app : Code → Code → TapeM R Code)
    (φ ψ : Code → OmegaMeas R) (e : Code) :
    (efTapeAS ρ app).Entails (mkPredAS φ) e (mkPredAS ψ) ↔
      ∀ c : Code, ρ {r : R | φ c r ≤ tapeModalityMeas (app e c) ψ r} = 1 := by
  simp only [entails_efTapeAS_iff, mkPredAS_apply, asTapeModality_mkPredAS,
    mkOmegaAS_le_mkOmegaAS_iff]

/-- Almost-everywhere characterization of `efTapeAS ρ app` entailment on projected measurable
predicates `mkPredAS φ` and `mkPredAS ψ`. -/
theorem entails_efTapeAS_mkPredAS_iff_ae (ρ : Measure R) [IsProbabilityMeasure ρ]
    {Code : Type v} [Countable Code] (app : Code → Code → TapeM R Code)
    (φ ψ : Code → OmegaMeas R) (e : Code) :
    (efTapeAS ρ app).Entails (mkPredAS φ) e (mkPredAS ψ) ↔
      ∀ c : Code, ∀ᵐ r ∂ρ, φ c r ≤ tapeModalityMeas (app e c) ψ r := by
  simp only [entails_efTapeAS_mkPredAS_iff, ← leOmegaMeasAS_def, leOmegaMeasAS_iff_ae_le]

/-- Every entailment `φ -[e]-> ψ` in the intensional pointwise evidenced frame `efTape app` between
measurable predicates projects to the corresponding entailment `[φ] -[e]-> [ψ]` in the almost-sure
evidenced frame `efTapeAS ρ app` witnessed by the very same evidence code `e`. -/
theorem entails_efTapeAS_of_entails_efTape (ρ : Measure R) [IsProbabilityMeasure ρ]
    {Code : Type v} [Countable Code] (app : Code → Code → TapeM R Code)
    (φ ψ : Code → OmegaMeas R) (e : Code)
    (hent : (efTape app).Entails (fun c ↦ (φ c : OmegaR R)) e (fun c ↦ (ψ c : OmegaR R))) :
    (efTapeAS ρ app).Entails (mkPredAS φ) e (mkPredAS ψ) := by
  rw [entails_efTapeAS_mkPredAS_iff]
  intro c
  have huniv : {r : R | φ c r ≤ tapeModalityMeas (app e c) ψ r} = Set.univ :=
    Set.eq_univ_of_forall fun r ↦ hent c r
  rw [huniv, measure_univ]

/-- Measurable truth value `β' = 1_{R \ {r₀}} : OmegaMeas R` associated to a measurable singleton
`{r₀}`, taking value `0` at `r₀` and `1` on every other tape. -/
noncomputable def nullSingletonWitness (r₀ : R) (hr₀ : MeasurableSet ({r₀} : Set R)) :
    OmegaMeas R where
  toFun := crispIndicator ({r₀} : Set R)ᶜ
  measurable_toFun := by exact measurable_crispIndicator hr₀.compl

/-- Underlying `OmegaR R` function of `nullSingletonWitness r₀ hr₀`. -/
theorem toFun_nullSingletonWitness (r₀ : R) (hr₀ : MeasurableSet ({r₀} : Set R)) :
    (nullSingletonWitness r₀ hr₀ : OmegaR R) = crispIndicator ({r₀} : Set R)ᶜ :=
  rfl

/-- At `r₀`, `nullSingletonWitness r₀ hr₀` evaluates to `0`. -/
@[simp, grind =]
theorem nullSingletonWitness_apply_self (r₀ : R) (hr₀ : MeasurableSet ({r₀} : Set R)) :
    nullSingletonWitness r₀ hr₀ r₀ = 0 :=
  crispIndicator_of_notMem (by simp)

/-- At any tape `r ≠ r₀`, `nullSingletonWitness r₀ hr₀` evaluates to `1`. -/
theorem nullSingletonWitness_apply_of_ne (r₀ : R) (hr₀ : MeasurableSet ({r₀} : Set R))
    {r : R} (hr : r ≠ r₀) :
    nullSingletonWitness r₀ hr₀ r = 1 :=
  crispIndicator_of_mem (by simpa using hr)

/-- Strictness of the almost-sure order on any measurable `ρ`-null singleton `{r₀}`: setting
`α' = ⊤` (`1` everywhere) and `β' = nullSingletonWitness r₀ hr₀` (`0` at `r₀`, `1` elsewhere)
yields `[α'] ≤_{a.s.} [β']` in `OmegaAS ρ` while `α' ≤ β'` fails pointwise in `OmegaR R`. -/
theorem mkOmegaAS_top_le_nullSingletonWitness_and_not_le
    (ρ : Measure R) [IsProbabilityMeasure ρ] {r₀ : R}
    (hr₀ : MeasurableSet ({r₀} : Set R)) (hnull : ρ {r₀} = 0) :
    mkOmegaAS (ρ := ρ) (⊤ : OmegaMeas R) ≤ mkOmegaAS (nullSingletonWitness r₀ hr₀) ∧
      ¬ (((⊤ : OmegaMeas R) : OmegaR R) ≤ (nullSingletonWitness r₀ hr₀ : OmegaR R)) := by
  refine ⟨?_, ?_⟩
  · rw [mkOmegaAS_le_mkOmegaAS_iff_ae, ae_iff]
    refine measure_mono_null (fun r hr ↦ ?_) hnull
    by_contra hne
    apply hr
    rw [nullSingletonWitness_apply_of_ne r₀ hr₀ hne]
    exact le_rfl
  · rw [OmegaR.le_iff]
    push Not
    refine ⟨r₀, ?_⟩
    change (nullSingletonWitness r₀ hr₀ r₀ : unitInterval) <
      ((⊤ : OmegaMeas R) r₀ : unitInterval)
    rw [nullSingletonWitness_apply_self, OmegaMeas.top_apply]
    exact Subtype.mk_lt_mk.mpr zero_lt_one

/-- Strictness of the projection from `efTape app` to `efTapeAS ρ app` on any measurable `ρ`-null
singleton `{r₀}` and any pure-identity evidence code `e` (`∀ c, app e c = TapeM.pure c`). -/
theorem entails_efTapeAS_not_entails_efTape_of_pure
    (ρ : Measure R) [IsProbabilityMeasure ρ] {r₀ : R}
    (hr₀ : MeasurableSet ({r₀} : Set R)) (hnull : ρ {r₀} = 0)
    {Code : Type v} [Countable Code] (app : Code → Code → TapeM R Code)
    {e : Code} (he : ∀ c : Code, app e c = TapeM.pure c) :
    (efTapeAS ρ app).Entails
        (mkPredAS (fun _ : Code ↦ (⊤ : OmegaMeas R))) e
        (mkPredAS (fun _ : Code ↦ nullSingletonWitness r₀ hr₀)) ∧
      ¬ (efTape app).Entails
        (fun _ : Code ↦ ((⊤ : OmegaMeas R) : OmegaR R)) e
        (fun _ : Code ↦ (nullSingletonWitness r₀ hr₀ : OmegaR R)) := by
  obtain ⟨has, hnot⟩ := mkOmegaAS_top_le_nullSingletonWitness_and_not_le ρ hr₀ hnull
  refine ⟨?_, ?_⟩
  · rw [entails_efTapeAS_iff]
    intro c
    rw [mkPredAS_apply, he c, asTapeModality_pure, mkPredAS_apply, mkOmegaAS_top]
    simpa only [mkOmegaAS_top] using has
  · intro hent
    apply hnot
    intro r
    have hstep := (entails_efTape_iff app _ e _).mp hent e r
    rwa [he e, tapeModality_pure] at hstep

/-- Over any countable-code monadic combinatory algebra `(Code, app)` on `TapeM R` and any
measurable `ρ`-null singleton `{r₀}`, the identity combinator `idComb` witnesses strictness of the
implication from intensional `efTape app` entailment to almost-sure `efTapeAS ρ app` entailment. -/
theorem entails_efTapeAS_not_entails_efTape_idComb
    (ρ : Measure R) [IsProbabilityMeasure ρ] {r₀ : R}
    (hr₀ : MeasurableSet ({r₀} : Set R)) (hnull : ρ {r₀} = 0)
    {Code : Type v} [Countable Code] (app : Code → Code → TapeM R Code)
    [IsCountableMonadicCombinatoryAlgebra Code (TapeM R) app] :
    (efTapeAS ρ app).Entails
        (mkPredAS (fun _ : Code ↦ (⊤ : OmegaMeas R)))
        (IsCountableMonadicCombinatoryAlgebra.idComb (TapeM R) app : Code)
        (mkPredAS (fun _ : Code ↦ nullSingletonWitness r₀ hr₀)) ∧
      ¬ (efTape app).Entails
        (fun _ : Code ↦ ((⊤ : OmegaMeas R) : OmegaR R))
        (IsCountableMonadicCombinatoryAlgebra.idComb (TapeM R) app : Code)
        (fun _ : Code ↦ (nullSingletonWitness r₀ hr₀ : OmegaR R)) :=
  entails_efTapeAS_not_entails_efTape_of_pure ρ hr₀ hnull app
    (IsCountableMonadicCombinatoryAlgebra.app_idComb (TapeM R) app)

/-- Concrete non-vacuity benchmark on `(Bool, Measure.dirac true)` with null singleton `{false}`
and Kleene's Turing-complete combinatory algebra: `efTapeAS` strictly extends `efTape`. -/
theorem exists_entails_efTapeAS_not_entails_efTape_kleene :
    ∃ (ρ : Measure Bool) (hρ : IsProbabilityMeasure ρ)
      (app : ℕ → ℕ → TapeM Bool ℕ) (_ : IsCountableMonadicCombinatoryAlgebra ℕ (TapeM Bool) app)
      (φ ψ : ℕ → OmegaMeas Bool) (e : ℕ),
      (@efTapeAS Bool _ ρ hρ ℕ _ app).Entails (mkPredAS φ) e (mkPredAS ψ) ∧
        ¬ (efTape app).Entails (fun c ↦ (φ c : OmegaR Bool)) e (fun c ↦ (ψ c : OmegaR Bool)) := by
  let ρ : Measure Bool := Measure.dirac true
  let app : ℕ → ℕ → TapeM Bool ℕ := constTapeApp kleenePartialApp
  have hmeas : MeasurableSet ({false} : Set Bool) := MeasurableSet.singleton false
  have hnull : ρ {false} = 0 := by
    rw [Measure.dirac_apply' true hmeas]
    simp
  exact ⟨ρ, inferInstance, app, inferInstance, fun _ ↦ ⊤,
    fun _ ↦ nullSingletonWitness false hmeas,
    IsCountableMonadicCombinatoryAlgebra.idComb (TapeM Bool) app,
    entails_efTapeAS_not_entails_efTape_idComb ρ hmeas hnull app⟩

/-- Well-defined numeric expectation extraction `E_ρ : OmegaAS ρ → unitInterval` on the almost-sure
quotient, sending `[α]` to `∫ r, α(r) dρ(r)`. -/
noncomputable def expectExtractAS (ρ : Measure R) [IsProbabilityMeasure ρ] :
    OmegaAS ρ → unitInterval :=
  Quotient.lift (expectExtract ρ) fun α β h ↦
    expectExtract_congr_ae ρ ((aeEqOmega_iff_aeEq ρ α β).mp h)

/-- Evaluating `expectExtractAS ρ` on `mkOmegaAS α` recovers `expectExtract ρ α`. -/
@[simp, grind =]
theorem expectExtractAS_mkOmegaAS (ρ : Measure R) [IsProbabilityMeasure ρ]
    (α : OmegaMeas R) :
    expectExtractAS ρ (mkOmegaAS α) = expectExtract ρ α :=
  rfl

/-- Expectation extraction on `⊥` in `OmegaAS ρ` yields `0`. -/
@[simp, grind =]
theorem expectExtractAS_bot (ρ : Measure R) [IsProbabilityMeasure ρ] :
    expectExtractAS ρ (⊥ : OmegaAS ρ) = 0 :=
  expectExtract_bot ρ

/-- Expectation extraction on `⊤` in `OmegaAS ρ` yields `1`. -/
@[simp, grind =]
theorem expectExtractAS_top (ρ : Measure R) [IsProbabilityMeasure ρ] :
    expectExtractAS ρ (⊤ : OmegaAS ρ) = 1 :=
  expectExtract_top ρ

/-- Monotonicity of `expectExtractAS ρ` with respect to the almost-sure order on `OmegaAS ρ`. -/
theorem expectExtractAS_mono (ρ : Measure R) [IsProbabilityMeasure ρ]
    {a b : OmegaAS ρ} (h : a ≤ b) :
    expectExtractAS ρ a ≤ expectExtractAS ρ b := by
  obtain ⟨α, rfl⟩ := mkOmegaAS_surjective ρ a
  obtain ⟨β, rfl⟩ := mkOmegaAS_surjective ρ b
  exact expectExtract_mono_ae ρ (mkOmegaAS_le_mkOmegaAS_iff_ae.mp h)

/-- `expectExtractAS ρ` is an order-preserving (`Monotone`) map `OmegaAS ρ → unitInterval`. -/
theorem monotone_expectExtractAS (ρ : Measure R) [IsProbabilityMeasure ρ] :
    Monotone (expectExtractAS ρ) :=
  fun _ _ h ↦ expectExtractAS_mono ρ h

/-- Compatibility between the two extensional readouts on `OmegaAS ρ`: `probOneCollapse a = true`
holds if and only if the extracted expectation `expectExtractAS ρ a` equals `1`. -/
theorem probOneCollapse_eq_true_iff_expectExtractAS_eq_one
    (ρ : Measure R) [IsProbabilityMeasure ρ] (a : OmegaAS ρ) :
    probOneCollapse a = true ↔ expectExtractAS ρ a = 1 := by
  obtain ⟨α, rfl⟩ := mkOmegaAS_surjective ρ a
  rw [probOneCollapse_mkOmegaAS_eq_true_iff_ae, expectExtractAS_mkOmegaAS]
  refine ⟨fun hae ↦ ?_, fun heq ↦ ?_⟩
  · rw [← expectExtract_top ρ]
    exact expectExtract_congr_ae ρ hae
  · let d : R → ℝ := fun r ↦ 1 - ((α r : unitInterval) : ℝ)
    have hd_nonneg : ∀ r : R, 0 ≤ d r := fun r ↦ unitInterval.one_sub_nonneg (α r)
    have hd_int : Integrable d ρ := (integrable_const (1 : ℝ)).sub (α.integrable ρ)
    have hd_int_zero : ∫ r : R, d r ∂ρ = 0 := by
      have hsub := integral_sub (integrable_const (1 : ℝ)) (α.integrable ρ)
      have hα1 : ∫ r : R, ((α r : unitInterval) : ℝ) ∂ρ = 1 := by
        simpa [coe_expectExtract] using congrArg Subtype.val heq
      simpa [d, hα1] using hsub
    have hd_ae : d =ᵐ[ρ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (Filter.Eventually.of_forall hd_nonneg) hd_int).mp hd_int_zero
    exact hd_ae.mono fun r (hr : 1 - (α r : ℝ) = 0) ↦ Subtype.ext (sub_eq_zero.mp hr).symm

/-- Soundness of numeric expectation extraction on the almost-sure evidenced frame: any entailment
`φ -[e]-> ψ` in `efTapeAS ρ app` yields the numeric expectation bound
`E_ρ(φ(c)) ≤ E_ρ(⟨⋄ a ← e · c⟩^{a.s.} ψ(a))` for every input code `c`. -/
theorem expectExtractAS_le_of_entails_efTapeAS
    (ρ : Measure R) [IsProbabilityMeasure ρ] {Code : Type v} [Countable Code]
    (app : Code → Code → TapeM R Code) (φ ψ : Code → OmegaAS ρ) (e : Code)
    (hent : (efTapeAS ρ app).Entails φ e ψ) (c : Code) :
    expectExtractAS ρ (φ c) ≤ expectExtractAS ρ (asTapeModality ρ (app e c) ψ) :=
  expectExtractAS_mono ρ (hent c)

/-- Measurable-representative form of extraction soundness for `efTapeAS ρ app`: if
`[φ] -[e]-> [ψ]` holds in `efTapeAS ρ app`, then `E_ρ(φ(c)) ≤ E_ρ(⟨⋄ a ← e · c⟩ ψ(a))` holds for
every input code `c` without requiring pointwise inequality on null sets. -/
theorem expectExtract_le_of_entails_efTapeAS_mkPredAS
    (ρ : Measure R) [IsProbabilityMeasure ρ] {Code : Type v} [Countable Code]
    (app : Code → Code → TapeM R Code) (φ ψ : Code → OmegaMeas R) (e : Code)
    (hent : (efTapeAS ρ app).Entails (mkPredAS φ) e (mkPredAS ψ)) (c : Code) :
    expectExtract ρ (φ c) ≤ expectExtract ρ (tapeModalityMeas (app e c) ψ) := by
  have h := expectExtractAS_le_of_entails_efTapeAS ρ app (mkPredAS φ) (mkPredAS ψ) e hent c
  simpa only [mkPredAS_apply, asTapeModality_mkPredAS, expectExtractAS_mkOmegaAS] using h

/-- Soundness of Boolean probability-one collapse across `efTapeAS ρ app` entailments: if `φ c`
holds with probability `1` and `φ -[e]-> ψ` holds in `efTapeAS ρ app`, then
`asTapeModality ρ (app e c) ψ` also holds with probability `1`. -/
theorem probOneCollapse_asTapeModality_of_entails_efTapeAS
    (ρ : Measure R) [IsProbabilityMeasure ρ] {Code : Type v} [Countable Code]
    (app : Code → Code → TapeM R Code) {φ ψ : Code → OmegaAS ρ} {e c : Code}
    (hent : (efTapeAS ρ app).Entails φ e ψ) (hφ : probOneCollapse (φ c) = true) :
    probOneCollapse (asTapeModality ρ (app e c) ψ) = true := by
  have hle := probOneCollapse_mono (hent c)
  rw [hφ] at hle
  exact Bool.eq_true_of_true_le hle

/-- Probability-one crisp postcondition characterization: for a subset `P : Set X` of a countable
outcome space `X`, `probOneCollapse (asTapeModality ρ m [crispPostMeas P]) = true` holds if and
only if the pushforward outcome law `tapeLaw ρ m` assigns probability `1` to `WithDiv.val '' P`. -/
theorem probOneCollapse_asTapeModality_crispPostMeas_eq_true_iff
    (ρ : Measure R) [IsProbabilityMeasure ρ] {X : Type v} [Countable X]
    (m : TapeM R X) (P : Set X) :
    probOneCollapse (asTapeModality ρ m (mkPredAS (crispPostMeas P))) = true ↔
      tapeLaw ρ m (WithDiv.val '' P) = 1 := by
  rw [probOneCollapse_eq_true_iff_expectExtractAS_eq_one, asTapeModality_mkPredAS,
    expectExtractAS_mkOmegaAS, Subtype.ext_iff, coe_expectExtract_tapeModalityMeas_crispPost]
  change (tapeLaw ρ m).real (WithDiv.val '' P) = 1 ↔ tapeLaw ρ m (WithDiv.val '' P) = 1
  rw [measureReal_def]
  exact ⟨fun h ↦ (ENNReal.toReal_eq_one_iff _).mp h, fun h ↦ by simp [h]⟩

end ProjectionStrictnessAndExtraction

end Papers.arxiv_2605_07259

end
