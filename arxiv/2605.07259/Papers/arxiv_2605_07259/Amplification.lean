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

public import Papers.arxiv_2605_07259.Streams
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Error Reduction by Majority and Combinatory Stream-Code Realizability

This module formalizes the majority-amplification derivation of Section 4.2 of Liron Cohen and
Tomer Samara, *Evidence-Tracked Tape Semantics for Probabilistic Computation*
(`arXiv:2605.07259`), together with an explicit combinatory stream-code language instantiating the
abstract monadic combinatory algebra and tape-map realizability hypotheses simultaneously, under
standard Lean axioms.

Because sequential composition in `TapeM R` reuses the same tape, repeating a randomized verifier
does not automatically yield independent trials. Error reduction by majority proceeds in three
stages: build a `k`-tape threshold verifier witnessing an evidenced entailment over `Fin k → R`,
transport that entailment back to a single-tape program along a realizable `k`-ary splitting map
`κ : R → (Fin k → R)`, and extract quantitative expectations under a probability measure `ρ` pushed
forward by `κ` to `ρ^{⊗ k}`. For `(k, t) = (3, 2)` this yields `3 p_c^2 - 2 p_c^3` and strict
amplification whenever `1 / 2 < p_c < 1`. We then construct a countable combinatory code language
`StreamCode` over single streams, pairs, and `k`-tuples that forms a monadic combinatory algebra
while simultaneously realizing `bitFlip`, `tapeSplit`, and `tapeSplitK k`.

## Main declarations

* `Papers.«arxiv-2605.07259».tapeProdMeasure`, `Papers.«arxiv-2605.07259».acceptEvent`,
  `Papers.«arxiv-2605.07259».acceptCount`, and `Papers.«arxiv-2605.07259».thresholdPred`:
  `k`-fold product tape measure `ρ^{⊗ k}`, one-shot acceptance events, measurable `k`-tape
  acceptance counts, and crisp threshold predicates `φ^{(k)}_{≥ t} : Code → OmegaMeas (Fin k → R)`.
* `Papers.«arxiv-2605.07259».entails_efTape_thresholdPred_crispPost_iff`,
  `Papers.«arxiv-2605.07259».entails_efTape_reindex_thresholdPred`,
  `Papers.«arxiv-2605.07259».expectExtract_reindexOmegaMeas_thresholdPred`, and
  `Papers.«arxiv-2605.07259».expectExtract_thresholdPred_le_of_realizesTapeMap`:
  characterization of `k`-tape threshold verifiers, single-tape entailment transport along
  realizable splitting maps, pushforward invariance, and extracted single-tape bounds.
* `Papers.«arxiv-2605.07259».oneShotAcceptProb`,
  `Papers.«arxiv-2605.07259».coe_expectExtract_thresholdPred_three_two`,
  `Papers.«arxiv-2605.07259».le_majorityThree_poly`, and
  `Papers.«arxiv-2605.07259».lt_majorityThree_poly`:
  one-shot acceptance probability `p_c`, the majority-of-three identity `3 p_c^2 - 2 p_c^3`, and
  sharp majority-amplification inequalities on `[1 / 2, 1]` and `(1 / 2, 1)`.
* `Papers.«arxiv-2605.07259».StreamCode`, `Papers.«arxiv-2605.07259».StreamEnv`,
  `Papers.«arxiv-2605.07259».streamCodeApp`, `Papers.«arxiv-2605.07259».streamCodeAppProd`, and
  `Papers.«arxiv-2605.07259».streamCodeAppK`: explicit countable combinatory stream-code language
  and fueled-limit measurable tape evaluators.
* `Papers.«arxiv-2605.07259».instIsCountableMonadicCombinatoryAlgebraStreamCode`,
  `Papers.«arxiv-2605.07259».isRealizableTapeMap_bitFlip_streamCode`,
  `Papers.«arxiv-2605.07259».isRealizableTapeMap_tapeSplit_streamCode`,
  `Papers.«arxiv-2605.07259».isRealizableTapeMap_tapeSplitK_streamCode`, and
  `Papers.«arxiv-2605.07259».amplifiedTwoBit34_acceptProb`: simultaneous countable-code monadic
  combinatory completeness, tape-map realizability for `bitFlip`, `tapeSplit`, and `tapeSplitK k`,
  and an end-to-end single-tape majority-of-three theorem boosting `3 / 4` to `27 / 32`.

## Source correspondence

* Section 4.1 (`bitFlip` realizability witness) — `StreamCode.vnCode`, `StreamCode.onFlip`,
  `realizesTapeMap_bitFlip_streamCode`, `isRealizableTapeMap_bitFlip_streamCode`, and
  `coe_oneShotAcceptProb_vnCode_H`.
* Section 4.2 (`tapeSplit` and `tapeSplitK` realizability witnesses) — `StreamCode.onSplit2`,
  `StreamCode.onSplitK`, `realizesTapeMap_tapeSplit_streamCode`,
  `isRealizableTapeMap_tapeSplit_streamCode`, `realizesTapeMap_tapeSplitK_streamCode`, and
  `isRealizableTapeMap_tapeSplitK_streamCode`.
* Section 4.2 (error-reduction-by-majority example) — `tapeProdMeasure`, `acceptCount`,
  `thresholdPred`, `entails_efTape_thresholdPred_crispPost_iff`,
  `entails_efTape_reindex_thresholdPred`, `expectExtract_reindexOmegaMeas_thresholdPred`,
  `expectExtract_thresholdPred_le_of_realizesTapeMap`, `oneShotAcceptProb`,
  `coe_expectExtract_thresholdPred_three_two`, `le_majorityThree_poly`, `lt_majorityThree_poly`,
  `majorityThree_amplification_streamTape`, and `amplifiedTwoBit34_acceptProb`.
-/

@[expose] public section

namespace Papers.arxiv_2605_07259

open MeasureTheory ProbabilityTheory
open scoped ENNReal

universe u v

/-! ### 1. Product tape measures, acceptance counts, and threshold predicates -/

/-- The `k`-fold product tape measure `ρ^{⊗ k} := Measure.pi (fun _ : Fin k ↦ ρ)` on `Fin k → R`
modeling `k` independent random tapes with common marginal `ρ`. -/
noncomputable def tapeProdMeasure {R : Type u} [MeasurableSpace R] (k : ℕ) (ρ : Measure R) :
    Measure (Fin k → R) :=
  Measure.pi (fun _ : Fin k ↦ ρ)

/-- Defining equation for `tapeProdMeasure`. -/
theorem tapeProdMeasure_def {R : Type u} [MeasurableSpace R] (k : ℕ) (ρ : Measure R) :
    tapeProdMeasure k ρ = Measure.pi (fun _ : Fin k ↦ ρ) := rfl

/-- Whenever `ρ` is a probability measure on `R`, `tapeProdMeasure k ρ` is a probability measure on
`Fin k → R`. -/
instance instIsProbabilityMeasureTapeProdMeasure {R : Type u} [MeasurableSpace R] (k : ℕ)
    (ρ : Measure R) [IsProbabilityMeasure ρ] : IsProbabilityMeasure (tapeProdMeasure k ρ) := by
  change IsProbabilityMeasure (Measure.pi (fun _ : Fin k ↦ ρ)); infer_instance

/-- Pushing an infinite product stream measure forward along `streamSplitK k` (`k ≠ 0`) yields
`tapeProdMeasure k`. -/
theorem map_streamSplitK_eq_tapeProdMeasure {α : Type u} [MeasurableSpace α] (ρ₀ : Measure α)
    [IsProbabilityMeasure ρ₀] (k : ℕ) [NeZero k] :
    Measure.map (streamSplitK k) (Measure.infinitePi (fun _ : ℕ ↦ ρ₀)) =
      tapeProdMeasure k (Measure.infinitePi (fun _ : ℕ ↦ ρ₀)) :=
  map_streamSplitK_infinitePi ρ₀ k

/-- Pushing `fairStreamMeasure` forward along `tapeSplitK k` (`k ≠ 0`) yields
`tapeProdMeasure k fairStreamMeasure`. -/
theorem map_tapeSplitK_eq_tapeProdMeasure (k : ℕ) [NeZero k] :
    Measure.map (tapeSplitK k) fairStreamMeasure = tapeProdMeasure k fairStreamMeasure :=
  map_tapeSplitK_fairStreamMeasure k

/-- One-shot acceptance event `{r : R | ∃ a ∈ P, app e c r = .val a}` of a verifier code `e` on
input `c` with respect to an accepting set `P : Set Code`. -/
def acceptEvent {R : Type u} [MeasurableSpace R] {Code : Type v}
    (app : Code → Code → TapeM R Code) (P : Set Code) (e c : Code) : Set R :=
  {r : R | ∃ a ∈ P, app e c r = .val a}

/-- Membership characterization for `acceptEvent`. -/
@[simp, grind =]
theorem mem_acceptEvent_iff {R : Type u} [MeasurableSpace R] {Code : Type v}
    {app : Code → Code → TapeM R Code} {P : Set Code} {e c : Code} {r : R} :
    r ∈ acceptEvent app P e c ↔ ∃ a ∈ P, app e c r = .val a := Iff.rfl

/-- Express `acceptEvent app P e c` as the preimage of `WithDiv.val '' P` under `app e c`. -/
theorem acceptEvent_eq_preimage {R : Type u} [MeasurableSpace R] {Code : Type v}
    (app : Code → Code → TapeM R Code) (P : Set Code) (e c : Code) :
    acceptEvent app P e c = (app e c) ⁻¹' (WithDiv.val '' P) := by
  ext r; simp [acceptEvent, eq_comm]

/-- Measurability of the one-shot acceptance event `acceptEvent app P e c` in `(R, Σ)`. -/
theorem measurableSet_acceptEvent {R : Type u} [MeasurableSpace R] {Code : Type v}
    (app : Code → Code → TapeM R Code) (P : Set Code) (e c : Code) :
    MeasurableSet (acceptEvent app P e c) := by
  rw [acceptEvent_eq_preimage]
  exact (app e c).measurable (trivial : MeasurableSet (WithDiv.val '' P))

private theorem measurable_card_filter_fin {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    (p : Fin k → Ω → Prop) [∀ i ω, Decidable (p i ω)]
    (hp : ∀ i : Fin k, MeasurableSet {ω : Ω | p i ω}) :
    Measurable (fun ω : Ω ↦ (Finset.univ.filter (fun i : Fin k ↦ p i ω)).card) := by
  refine measurable_to_countable' fun m ↦ ?_
  have hpre :
      (fun ω : Ω ↦ (Finset.univ.filter (fun i : Fin k ↦ p i ω)).card) ⁻¹' ({m} : Set ℕ) =
        ⋃ S ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun S ↦ S.card = m),
          (⋂ i ∈ S, {ω : Ω | p i ω}) ∩ (⋂ i ∈ Sᶜ, {ω : Ω | ¬ p i ω}) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Finset.mem_filter,
      Finset.mem_univ, true_and, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_compl,
      Set.mem_ofPred_eq]
    refine ⟨fun hm ↦ ⟨Finset.univ.filter (fun i : Fin k ↦ p i ω), hm,
        fun _ hi ↦ (Finset.mem_filter.mp hi).2,
        fun i hi hpi ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpi⟩)⟩, ?_⟩
    rintro ⟨S, rfl, hIn, hOut⟩
    congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hi ↦ by_contra fun hni ↦ hOut i hni hi, fun hi ↦ hIn i hi⟩
  rw [hpre]
  exact Finset.measurableSet_biUnion _ fun _ _ ↦
    (Finset.measurableSet_biInter _ fun i _ ↦ hp i).inter
      (Finset.measurableSet_biInter _ fun i _ ↦ (hp i).compl)

/-- Threshold acceptance count `#{i : Fin k | ∃ a ∈ P, (e · c)(rs i) = val a}` across a `k`-tuple
of tapes `rs : Fin k → R`. -/
noncomputable def acceptCount {R : Type u} [MeasurableSpace R] {Code : Type v}
    (app : Code → Code → TapeM R Code) (P : Set Code) (e c : Code) {k : ℕ} (rs : Fin k → R) :
    ℕ := by
  classical
  exact (Finset.univ.filter (fun i : Fin k ↦ ∃ a ∈ P, app e c (rs i) = .val a)).card

/-- Unfolding characterization of `acceptCount` in terms of `acceptEvent`. -/
theorem acceptCount_def {R : Type u} [MeasurableSpace R] {Code : Type v}
    (app : Code → Code → TapeM R Code) (P : Set Code) (e c : Code) {k : ℕ} (rs : Fin k → R) :
    acceptCount app P e c rs =
      (let _ := Classical.propDecidable
       (Finset.univ.filter (fun i : Fin k ↦ rs i ∈ acceptEvent app P e c)).card) := by
  classical simp only [acceptCount, mem_acceptEvent_iff]

/-- Express `acceptCount` as a finite sum of `{0, 1}`-valued coordinate acceptance indicators. -/
theorem acceptCount_eq_sum {R : Type u} [MeasurableSpace R] {Code : Type v}
    (app : Code → Code → TapeM R Code) (P : Set Code) (e c : Code) {k : ℕ} (rs : Fin k → R) :
    acceptCount app P e c rs =
      let _ := Classical.propDecidable
      ∑ i : Fin k, if rs i ∈ acceptEvent app P e c then 1 else 0 := by
  classical
  rw [acceptCount_def]
  convert Finset.card_filter (fun i : Fin k ↦ rs i ∈ acceptEvent app P e c) Finset.univ

/-- Upper bound `acceptCount app P e c rs ≤ k` on `k` component tapes. -/
theorem acceptCount_le {R : Type u} [MeasurableSpace R] {Code : Type v}
    (app : Code → Code → TapeM R Code) (P : Set Code) (e c : Code) {k : ℕ} (rs : Fin k → R) :
    acceptCount app P e c rs ≤ k := by
  classical
  simpa [acceptCount] using Finset.card_filter_le (Finset.univ : Finset (Fin k))
    (fun i : Fin k ↦ ∃ a ∈ P, app e c (rs i) = .val a)

/-- Measurability of `acceptCount app P e c : (Fin k → R) → ℕ` with respect to the product
`σ`-algebra on `Fin k → R` and the discrete `σ`-algebra on `ℕ`. -/
@[fun_prop]
theorem measurable_acceptCount {R : Type u} [MeasurableSpace R] {Code : Type v}
    (app : Code → Code → TapeM R Code) (P : Set Code) (e c : Code) (k : ℕ) :
    Measurable (fun rs : Fin k → R ↦ acceptCount app P e c rs) := by
  classical
  have hA := measurableSet_acceptEvent app P e c
  simpa only [acceptCount] using measurable_card_filter_fin
    (fun (i : Fin k) (rs : Fin k → R) ↦ ∃ a ∈ P, app e c (rs i) = .val a)
    (fun i ↦ hA.preimage (measurable_pi_apply i))

/-- Measurability of `{rs : Fin k → R | t ≤ acceptCount app P e c rs}`. -/
theorem measurableSet_le_acceptCount {R : Type u} [MeasurableSpace R] {Code : Type v}
    (app : Code → Code → TapeM R Code) (P : Set Code) (e c : Code) (k t : ℕ) :
    MeasurableSet {rs : Fin k → R | t ≤ acceptCount app P e c rs} := by
  change MeasurableSet ((fun rs : Fin k → R ↦ acceptCount app P e c rs) ⁻¹' Set.Ici t)
  exact measurable_acceptCount app P e c k trivial

/-- Measurable `k`-tape crisp threshold predicate `φ^{(k)}_{≥ t}(c) ∈ Ω_meas(R^k)` evaluating to
`1` when at least `t` of the `k` component runs `(e · c)(rs i)` accept in `P`, and `0` otherwise. -/
noncomputable def thresholdPred {R : Type u} [MeasurableSpace R] {Code : Type v}
    (app : Code → Code → TapeM R Code) (P : Set Code) (e : Code) (k t : ℕ) (c : Code) :
    OmegaMeas (Fin k → R) where
  toFun := crispIndicator {rs : Fin k → R | t ≤ acceptCount app P e c rs}
  measurable_toFun := by
    exact measurable_crispIndicator (measurableSet_le_acceptCount app P e c k t)

/-- Defining equation for `thresholdPred` on `OmegaR (Fin k → R)`. -/
theorem thresholdPred_def {R : Type u} [MeasurableSpace R] {Code : Type v}
    (app : Code → Code → TapeM R Code) (P : Set Code) (e : Code) (k t : ℕ) (c : Code) :
    (thresholdPred app P e k t c : OmegaR (Fin k → R)) =
      crispIndicator {rs : Fin k → R | t ≤ acceptCount app P e c rs} := rfl

/-- Pointwise evaluation of `thresholdPred`. -/
@[simp, grind =]
theorem thresholdPred_apply {R : Type u} [MeasurableSpace R] {Code : Type v}
    (app : Code → Code → TapeM R Code) (P : Set Code) (e : Code) (k t : ℕ) (c : Code)
    (rs : Fin k → R) :
    thresholdPred app P e k t c rs =
      crispIndicator {rs' : Fin k → R | t ≤ acceptCount app P e c rs'} rs := rfl

/-- `thresholdPred` evaluates to `1` whenever `t ≤ acceptCount app P e c rs`. -/
theorem thresholdPred_apply_of_le {R : Type u} [MeasurableSpace R] {Code : Type v}
    {app : Code → Code → TapeM R Code} {P : Set Code} {e : Code} {k t : ℕ} {c : Code}
    {rs : Fin k → R} (h : t ≤ acceptCount app P e c rs) :
    thresholdPred app P e k t c rs = 1 :=
  crispIndicator_of_mem h

/-- `thresholdPred` evaluates to `0` whenever `acceptCount app P e c rs < t`. -/
theorem thresholdPred_apply_of_lt {R : Type u} [MeasurableSpace R] {Code : Type v}
    {app : Code → Code → TapeM R Code} {P : Set Code} {e : Code} {k t : ℕ} {c : Code}
    {rs : Fin k → R} (h : acceptCount app P e c rs < t) :
    thresholdPred app P e k t c rs = 0 :=
  crispIndicator_of_notMem (not_le_of_gt h)

/-- Under any probability measure `ν` on `Fin k → R`, the extracted expectation of
`thresholdPred app P e k t c` equals `ν.real {rs | t ≤ acceptCount app P e c rs}`. -/
theorem coe_expectExtract_thresholdPred {R : Type u} [MeasurableSpace R] {Code : Type v}
    {k : ℕ} (ν : Measure (Fin k → R)) [IsProbabilityMeasure ν]
    (app : Code → Code → TapeM R Code) (P : Set Code) (e : Code) (t : ℕ) (c : Code) :
    ((expectExtract ν (thresholdPred app P e k t c) : unitInterval) : ℝ) =
      ν.real {rs : Fin k → R | t ≤ acceptCount app P e c rs} := by
  rw [coe_expectExtract]
  simp_rw [thresholdPred_apply, coe_crispIndicator]
  rw [integral_indicator (measurableSet_le_acceptCount app P e c k t)]; simp

/-! ### 2. Abstract `k`-tape threshold entailment, transport, and expectation bounds -/

section AbstractAmplification

variable {R : Type u} [MeasurableSpace R] {Code : Type v}

/-- Exact characterization of `k`-tape threshold verifiers: `e_kt` witnesses
`φ^{(k)}_{≥ t} -[e_kt]-> ψ_P` in `efTape appK` if and only if whenever at least `t` component runs
accept on `rs`, `appK e_kt c rs` terminates with an accepting value in `P`. -/
theorem entails_efTape_thresholdPred_crispPost_iff
    (app : Code → Code → TapeM R Code) (P : Set Code) (e : Code) (k t : ℕ)
    (appK : Code → Code → TapeM (Fin k → R) Code) (e_kt : Code) :
    (efTape appK).Entails
      (fun c ↦ (thresholdPred app P e k t c : OmegaR (Fin k → R))) e_kt (crispPost P) ↔
      ∀ (c : Code) (rs : Fin k → R),
        t ≤ acceptCount app P e c rs → ∃ a ∈ P, appK e_kt c rs = .val a := by
  classical
  rw [entails_efTape_iff]
  refine ⟨fun h c rs hle ↦ ?_, fun h c rs ↦ ?_⟩
  · have hrs := h c rs
    rw [thresholdPred_apply_of_le hle, tapeModality_crispPost_apply] at hrs
    split_ifs at hrs with hex
    · exact hex
    · exact (not_le_of_gt (by norm_num : (0 : ℝ) < 1) (Subtype.mk_le_mk.mp hrs)).elim
  · by_cases hle : t ≤ acceptCount app P e c rs
    · rw [thresholdPred_apply_of_le hle, tapeModality_crispPost_apply, ite_eq_left (h c rs hle)]
    · rw [thresholdPred_apply_of_lt (lt_of_not_ge hle)]; exact unitInterval.nonneg _

/-- Sufficient condition constructing `φ^{(k)}_{≥ t} -[e_kt]-> ψ_P` in `efTape appK` from pointwise
threshold correctness of `e_kt`. -/
theorem entails_efTape_thresholdPred_of_le_acceptCount
    {app : Code → Code → TapeM R Code} {P : Set Code} {e : Code} {k t : ℕ}
    {appK : Code → Code → TapeM (Fin k → R) Code} {e_kt : Code}
    (h : ∀ (c : Code) (rs : Fin k → R),
      t ≤ acceptCount app P e c rs → ∃ a ∈ P, appK e_kt c rs = .val a) :
    (efTape appK).Entails
      (fun c ↦ (thresholdPred app P e k t c : OmegaR (Fin k → R))) e_kt (crispPost P) :=
  (entails_efTape_thresholdPred_crispPost_iff app P e k t appK e_kt).mpr h

/-- Single-tape entailment transport for a `k`-tape threshold verifier along any realizable
splitting map `κ : R → (Fin k → R)` witnessed by `tr_k : Code → Code`. -/
theorem entails_efTape_reindex_thresholdPred
    {app : Code → Code → TapeM R Code} {P : Set Code} {e : Code} {k t : ℕ}
    {appK : Code → Code → TapeM (Fin k → R) Code} {e_kt : Code}
    {κ : R → Fin k → R} {hκ : Measurable κ} {tr_k : Code → Code}
    (htr : RealizesTapeMap κ hκ app appK tr_k)
    (hent : (efTape appK).Entails
      (fun c ↦ (thresholdPred app P e k t c : OmegaR (Fin k → R))) e_kt (crispPost P)) :
    (efTape app).Entails
      (reindexPred κ (fun c ↦ (thresholdPred app P e k t c : OmegaR (Fin k → R))))
      (tr_k e_kt) (reindexPred κ (crispPost (R := Fin k → R) P)) :=
  entails_efTape_of_realizesTapeMap htr hent

/-- Single-tape transported threshold entailment simplified via tape-invariance
`reindexPred κ (crispPost P) = crispPost P`. -/
theorem entails_efTape_reindex_thresholdPred_crispPost
    {app : Code → Code → TapeM R Code} {P : Set Code} {e : Code} {k t : ℕ}
    {appK : Code → Code → TapeM (Fin k → R) Code} {e_kt : Code}
    {κ : R → Fin k → R} {hκ : Measurable κ} {tr_k : Code → Code}
    (htr : RealizesTapeMap κ hκ app appK tr_k)
    (hent : (efTape appK).Entails
      (fun c ↦ (thresholdPred app P e k t c : OmegaR (Fin k → R))) e_kt (crispPost P)) :
    (efTape app).Entails
      (reindexPred κ (fun c ↦ (thresholdPred app P e k t c : OmegaR (Fin k → R))))
      (tr_k e_kt) (crispPost (R := R) P) := by
  simpa only [reindexPred_crispPost] using entails_efTape_reindex_thresholdPred htr hent

/-- Whenever `κ : R → (Fin k → R)` pushes a probability measure `ρ` forward to
`tapeProdMeasure k ρ`, extracting the `κ`-reindexed threshold predicate under `ρ` coincides with
extracting `thresholdPred` under `tapeProdMeasure k ρ`. -/
theorem expectExtract_reindexOmegaMeas_thresholdPred
    (ρ : Measure R) [IsProbabilityMeasure ρ]
    (app : Code → Code → TapeM R Code) (P : Set Code) (e : Code) (k t : ℕ) (c : Code)
    {κ : R → Fin k → R} (hκ : Measurable κ) (hmap : Measure.map κ ρ = tapeProdMeasure k ρ) :
    expectExtract ρ (reindexOmegaMeas κ hκ (thresholdPred app P e k t c)) =
      expectExtract (tapeProdMeasure k ρ) (thresholdPred app P e k t c) := by
  apply Subtype.ext
  have hpush : pushTapeMeasure κ ρ = tapeProdMeasure k ρ := hmap
  rw [expectExtract_reindexOmegaMeas hκ ρ (thresholdPred app P e k t c),
    coe_expectExtract, coe_expectExtract, hpush]

/-- Extracted single-tape soundness bound for a reindexed `k`-tape threshold verifier prior to
identifying the pushforward measure. -/
theorem expectExtract_reindex_thresholdPred_le_of_realizesTapeMap [Countable Code]
    (ρ : Measure R) [IsProbabilityMeasure ρ]
    {app : Code → Code → TapeM R Code} {P : Set Code} {e : Code} {k t : ℕ}
    {appK : Code → Code → TapeM (Fin k → R) Code} {e_kt : Code}
    {κ : R → Fin k → R} {hκ : Measurable κ} {tr_k : Code → Code}
    (htr : RealizesTapeMap κ hκ app appK tr_k)
    (hent : (efTape appK).Entails
      (fun c ↦ (thresholdPred app P e k t c : OmegaR (Fin k → R))) e_kt (crispPost P))
    (c : Code) :
    expectExtract ρ (reindexOmegaMeas κ hκ (thresholdPred app P e k t c)) ≤
      expectExtract ρ (tapeModalityMeas (app (tr_k e_kt) c) (crispPostMeas P)) :=
  expectExtract_le_of_entails_efTape ρ app
    (fun c' ↦ reindexOmegaMeas κ hκ (thresholdPred app P e k t c'))
    (crispPostMeas P) (tr_k e_kt)
    (entails_efTape_reindex_thresholdPred_crispPost htr hent) c

/-- Abstract `k`-tape error-reduction inequality: if `e_kt` witnesses the `k`-tape threshold
entailment, `tr_k` realizes `κ : R → (Fin k → R)`, and `κ_* ρ = tapeProdMeasure k ρ`, then the
single-tape translated code `tr_k e_kt` achieves extracted acceptance probability at least
`E_{ρ^{⊗ k}}(φ^{(k)}_{≥ t}(c))`. -/
theorem expectExtract_thresholdPred_le_of_realizesTapeMap [Countable Code]
    (ρ : Measure R) [IsProbabilityMeasure ρ]
    {app : Code → Code → TapeM R Code} {P : Set Code} {e : Code} {k t : ℕ}
    {appK : Code → Code → TapeM (Fin k → R) Code} {e_kt : Code}
    {κ : R → Fin k → R} {hκ : Measurable κ} {tr_k : Code → Code}
    (htr : RealizesTapeMap κ hκ app appK tr_k)
    (hmap : Measure.map κ ρ = tapeProdMeasure k ρ)
    (hent : (efTape appK).Entails
      (fun c ↦ (thresholdPred app P e k t c : OmegaR (Fin k → R))) e_kt (crispPost P))
    (c : Code) :
    expectExtract (tapeProdMeasure k ρ) (thresholdPred app P e k t c) ≤
      expectExtract ρ (tapeModalityMeas (app (tr_k e_kt) c) (crispPostMeas P)) := by
  rw [← expectExtract_reindexOmegaMeas_thresholdPred ρ app P e k t c hκ hmap]
  exact expectExtract_reindex_thresholdPred_le_of_realizesTapeMap ρ htr hent c

end AbstractAmplification

/-- Specialization of `expectExtract_reindexOmegaMeas_thresholdPred` to `StreamTape`,
`fairStreamMeasure`, and `tapeSplitK k` (`k ≠ 0`). -/
theorem expectExtract_reindex_thresholdPred_tapeSplitK {Code : Type v}
    (app : Code → Code → TapeM StreamTape Code) (P : Set Code) (e : Code)
    (k : ℕ) [NeZero k] (t : ℕ) (c : Code) :
    expectExtract fairStreamMeasure
        (reindexOmegaMeas (tapeSplitK k) (measurable_tapeSplitK k)
          (thresholdPred app P e k t c)) =
      expectExtract (tapeProdMeasure k fairStreamMeasure) (thresholdPred app P e k t c) :=
  expectExtract_reindexOmegaMeas_thresholdPred fairStreamMeasure app P e k t c
    (measurable_tapeSplitK k) (map_tapeSplitK_eq_tapeProdMeasure k)

/-- Specialization of the `k`-tape error-reduction inequality to `StreamTape`,
`fairStreamMeasure`, and `tapeSplitK k` (`k ≠ 0`). -/
theorem expectExtract_thresholdPred_le_of_realizesTapeSplitK {Code : Type v} [Countable Code]
    {app : Code → Code → TapeM StreamTape Code} {P : Set Code} {e : Code}
    (k : ℕ) [NeZero k] {t : ℕ}
    {appK : Code → Code → TapeM (Fin k → StreamTape) Code} {e_kt : Code} {tr_k : Code → Code}
    (htr : RealizesTapeMap (tapeSplitK k) (measurable_tapeSplitK k) app appK tr_k)
    (hent : (efTape appK).Entails
      (fun c ↦ (thresholdPred app P e k t c : OmegaR (Fin k → StreamTape))) e_kt (crispPost P))
    (c : Code) :
    expectExtract (tapeProdMeasure k fairStreamMeasure) (thresholdPred app P e k t c) ≤
      expectExtract fairStreamMeasure
        (tapeModalityMeas (app (tr_k e_kt) c) (crispPostMeas P)) :=
  expectExtract_thresholdPred_le_of_realizesTapeMap fairStreamMeasure htr
    (map_tapeSplitK_eq_tapeProdMeasure k) hent c

/-! ### 3. Majority of three (`k = 3, t = 2`): exact polynomial and strict amplification -/

/-- One-shot acceptance probability `p_c := E_ρ(⟨⋄ a ← e · c⟩ ψ_P(a)) ∈ [0, 1]` of a verifier `e`
on input `c` with respect to an accepting set `P` and tape probability measure `ρ`. -/
noncomputable def oneShotAcceptProb {R : Type u} [MeasurableSpace R]
    (ρ : Measure R) [IsProbabilityMeasure ρ] {Code : Type v} [Countable Code]
    (app : Code → Code → TapeM R Code) (P : Set Code) (e c : Code) : unitInterval :=
  expectExtract ρ (tapeModalityMeas (app e c) (crispPostMeas P))

/-- Defining equation for `oneShotAcceptProb`. -/
theorem oneShotAcceptProb_def {R : Type u} [MeasurableSpace R]
    (ρ : Measure R) [IsProbabilityMeasure ρ] {Code : Type v} [Countable Code]
    (app : Code → Code → TapeM R Code) (P : Set Code) (e c : Code) :
    oneShotAcceptProb ρ app P e c =
      expectExtract ρ (tapeModalityMeas (app e c) (crispPostMeas P)) := rfl

/-- Real-valued characterization of `oneShotAcceptProb` as `ρ.real (acceptEvent app P e c)`. -/
theorem coe_oneShotAcceptProb_eq_measureReal {R : Type u} [MeasurableSpace R]
    (ρ : Measure R) [IsProbabilityMeasure ρ] {Code : Type v} [Countable Code]
    (app : Code → Code → TapeM R Code) (P : Set Code) (e c : Code) :
    ((oneShotAcceptProb ρ app P e c : unitInterval) : ℝ) = ρ.real (acceptEvent app P e c) :=
  coe_expectExtract_tapeModalityMeas_crispPost_eq_measureReal ρ (app e c) P

private def box3 {R : Type u} (S₀ S₁ S₂ : Set R) : Set (Fin 3 → R) :=
  Set.univ.pi fun i : Fin 3 ↦ match i with | ⟨0, _⟩ => S₀ | ⟨1, _⟩ => S₁ | ⟨2, _⟩ => S₂

private theorem mem_box3_iff {R : Type u} {S₀ S₁ S₂ : Set R} {rs : Fin 3 → R} :
    rs ∈ box3 S₀ S₁ S₂ ↔ rs 0 ∈ S₀ ∧ rs 1 ∈ S₁ ∧ rs 2 ∈ S₂ := by
  simp only [box3, Set.mem_pi, Set.mem_univ, forall_const]
  refine ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ ?_⟩
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

private theorem measurableSet_box3 {R : Type u} [MeasurableSpace R]
    {S₀ S₁ S₂ : Set R} (h₀ : MeasurableSet S₀) (h₁ : MeasurableSet S₁) (h₂ : MeasurableSet S₂) :
    MeasurableSet (box3 S₀ S₁ S₂) := by
  refine MeasurableSet.univ_pi fun i ↦ ?_; fin_cases i <;> assumption

private theorem tapeProdMeasure_real_box3 {R : Type u} [MeasurableSpace R]
    (ρ : Measure R) [IsProbabilityMeasure ρ] (S₀ S₁ S₂ : Set R) :
    (tapeProdMeasure 3 ρ).real (box3 S₀ S₁ S₂) = ρ.real S₀ * ρ.real S₁ * ρ.real S₂ := by
  rw [Measure.real, tapeProdMeasure, box3, Measure.pi_pi, Fin.prod_univ_three,
    ENNReal.toReal_mul, ENNReal.toReal_mul]
  rfl

/-- Exact majority-of-three product probability identity: for `(k, t) = (3, 2)`, the extracted
expectation of `thresholdPred app P e 3 2 c` under `tapeProdMeasure 3 ρ` equals
`3 p_c^2 - 2 p_c^3`, where `p_c = oneShotAcceptProb ρ app P e c`. -/
theorem coe_expectExtract_thresholdPred_three_two {R : Type u} [MeasurableSpace R]
    (ρ : Measure R) [IsProbabilityMeasure ρ] {Code : Type v} [Countable Code]
    (app : Code → Code → TapeM R Code) (P : Set Code) (e c : Code) :
    ((expectExtract (tapeProdMeasure 3 ρ) (thresholdPred app P e 3 2 c) : unitInterval) : ℝ) =
      3 * ((oneShotAcceptProb ρ app P e c : unitInterval) : ℝ) ^ 2 -
        2 * ((oneShotAcceptProb ρ app P e c : unitInterval) : ℝ) ^ 3 := by
  classical
  let A : Set R := acceptEvent app P e c
  have hA : MeasurableSet A := measurableSet_acceptEvent app P e c
  have hp : ((oneShotAcceptProb ρ app P e c : unitInterval) : ℝ) = ρ.real A :=
    coe_oneShotAcceptProb_eq_measureReal ρ app P e c
  have hAc : ρ.real Aᶜ = 1 - ρ.real A := by linarith [probReal_add_probReal_compl (μ := ρ) hA]
  let b111 : Set (Fin 3 → R) := box3 A A A
  let b110 : Set (Fin 3 → R) := box3 A A Aᶜ
  let b101 : Set (Fin 3 → R) := box3 A Aᶜ A
  let b011 : Set (Fin 3 → R) := box3 Aᶜ A A
  have hb110 : MeasurableSet b110 := measurableSet_box3 hA hA hA.compl
  have hb101 : MeasurableSet b101 := measurableSet_box3 hA hA.compl hA
  have hb011 : MeasurableSet b011 := measurableSet_box3 hA.compl hA hA
  have hdisj1 : Disjoint b111 b110 :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ (mem_box3_iff.mp h2).2.2 (mem_box3_iff.mp h1).2.2
  have hdisj2 : Disjoint (b111 ∪ b110) b101 := by
    refine Set.disjoint_left.mpr fun _ h12 h3 ↦ (mem_box3_iff.mp h3).2.1 ?_
    rcases h12 with h1 | h2 <;> exact (mem_box3_iff.mp ‹_›).2.1
  have hdisj3 : Disjoint (b111 ∪ b110 ∪ b101) b011 := by
    refine Set.disjoint_left.mpr fun _ h123 h4 ↦ (mem_box3_iff.mp h4).1 ?_
    rcases h123 with (h1 | h2) | h3 <;> exact (mem_box3_iff.mp ‹_›).1
  have hset : {rs : Fin 3 → R | 2 ≤ acceptCount app P e c rs} = (b111 ∪ b110 ∪ b101) ∪ b011 := by
    ext rs
    rw [Set.mem_ofPred_eq, acceptCount_eq_sum, Fin.sum_univ_three]
    simp only [Set.mem_union, b111, b110, b101, b011, mem_box3_iff, Set.mem_compl_iff]
    by_cases h0 : rs 0 ∈ A <;> by_cases h1 : rs 1 ∈ A <;> by_cases h2 : rs 2 ∈ A <;>
      simp [A, h0, h1, h2]
  rw [coe_expectExtract_thresholdPred, hset, measureReal_union hdisj3 hb011,
    measureReal_union hdisj2 hb101, measureReal_union hdisj1 hb110]
  simp only [b111, b110, b101, b011, tapeProdMeasure_real_box3, hAc, hp]
  ring

private theorem majorityThree_sub_self_eq (p : ℝ) :
    3 * p ^ 2 - 2 * p ^ 3 - p = p * (2 * p - 1) * (1 - p) := by ring

/-- Majority-of-three amplification inequality on `[1 / 2, 1]`: whenever `1 / 2 ≤ p` and `p ≤ 1`,
`p ≤ 3 * p ^ 2 - 2 * p ^ 3`. -/
theorem le_majorityThree_poly {p : ℝ} (hlo : 1 / 2 ≤ p) (hhi : p ≤ 1) :
    p ≤ 3 * p ^ 2 - 2 * p ^ 3 := by
  have hnonneg : 0 ≤ p * (2 * p - 1) * (1 - p) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  linarith [majorityThree_sub_self_eq p]

/-- Strict majority-of-three amplification on `(1 / 2, 1)`: whenever `1 / 2 < p` and `p < 1`,
`p < 3 * p ^ 2 - 2 * p ^ 3`. -/
theorem lt_majorityThree_poly {p : ℝ} (hlo : 1 / 2 < p) (hhi : p < 1) :
    p < 3 * p ^ 2 - 2 * p ^ 3 := by
  have hpos : 0 < p * (2 * p - 1) * (1 - p) :=
    mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  linarith [majorityThree_sub_self_eq p]

/-- Single-tape majority-of-three lower bound over an arbitrary tape probability space: if `e_32`
is a `3`-tape majority-of-two verifier, `tr_3` realizes `κ : R → (Fin 3 → R)`, and `κ` pushes `ρ`
forward to `tapeProdMeasure 3 ρ`, then `oneShotAcceptProb` of `tr_3 e_32` is at least
`3 p_c^2 - 2 p_c^3`. -/
theorem majorityThree_amplification_bound {R : Type u} [MeasurableSpace R]
    (ρ : Measure R) [IsProbabilityMeasure ρ] {Code : Type v} [Countable Code]
    {app : Code → Code → TapeM R Code} {P : Set Code} {e : Code}
    {app3 : Code → Code → TapeM (Fin 3 → R) Code} {e_32 : Code}
    {κ : R → Fin 3 → R} {hκ : Measurable κ} {tr_3 : Code → Code}
    (htr : RealizesTapeMap κ hκ app app3 tr_3)
    (hmap : Measure.map κ ρ = tapeProdMeasure 3 ρ)
    (hent : (efTape app3).Entails
      (fun c ↦ (thresholdPred app P e 3 2 c : OmegaR (Fin 3 → R))) e_32 (crispPost P))
    (c : Code) :
    3 * ((oneShotAcceptProb ρ app P e c : unitInterval) : ℝ) ^ 2 -
        2 * ((oneShotAcceptProb ρ app P e c : unitInterval) : ℝ) ^ 3 ≤
      ((oneShotAcceptProb ρ app P (tr_3 e_32) c : unitInterval) : ℝ) := by
  rw [← coe_expectExtract_thresholdPred_three_two ρ app P e c, oneShotAcceptProb_def]
  exact Subtype.mk_le_mk.mp (expectExtract_thresholdPred_le_of_realizesTapeMap ρ htr hmap hent c)

/-- Specialization of single-tape majority-of-three amplification to `StreamTape`,
`fairStreamMeasure`, and `tapeSplitK 3`, with strict accuracy improvement when `1 / 2 < p_c < 1`. -/
theorem majorityThree_amplification_streamTape {Code : Type v} [Countable Code]
    {app : Code → Code → TapeM StreamTape Code} {P : Set Code} {e : Code}
    {app3 : Code → Code → TapeM (Fin 3 → StreamTape) Code} {e_32 : Code} {tr_3 : Code → Code}
    (htr : RealizesTapeMap (tapeSplitK 3) (measurable_tapeSplitK 3) app app3 tr_3)
    (hent : (efTape app3).Entails
      (fun c ↦ (thresholdPred app P e 3 2 c : OmegaR (Fin 3 → StreamTape))) e_32 (crispPost P))
    (c : Code) :
    3 * ((oneShotAcceptProb fairStreamMeasure app P e c : unitInterval) : ℝ) ^ 2 -
        2 * ((oneShotAcceptProb fairStreamMeasure app P e c : unitInterval) : ℝ) ^ 3 ≤
      ((oneShotAcceptProb fairStreamMeasure app P (tr_3 e_32) c : unitInterval) : ℝ) ∧
    (1 / 2 < ((oneShotAcceptProb fairStreamMeasure app P e c : unitInterval) : ℝ) →
      ((oneShotAcceptProb fairStreamMeasure app P e c : unitInterval) : ℝ) < 1 →
      ((oneShotAcceptProb fairStreamMeasure app P e c : unitInterval) : ℝ) <
        ((oneShotAcceptProb fairStreamMeasure app P (tr_3 e_32) c : unitInterval) : ℝ)) := by
  have hbound :=
    majorityThree_amplification_bound fairStreamMeasure htr (map_tapeSplitK_eq_tapeProdMeasure 3)
      hent c
  exact ⟨hbound, fun hlo hhi ↦ (lt_majorityThree_poly hlo hhi).trans_le hbound⟩

/-! ### 4. Explicit combinatory stream-code MCA (`StreamCode`) and tape-map realizers -/

/-- Explicit combinatory stream-code language supporting combinatory completeness (`K`, `S`),
observable bit and coin literals, stream-reading primitives (`readBit`, `vnCode`, `twoBit34`),
parallel `k`-tape threshold/majority verification (`maj`), component projection (`onComp`), and
uniform tape-rewiring constructors (`onFlip`, `onSplit2`, `onSplitK`). -/
inductive StreamCode : Type
  /-- Combinator `K` returning a constant-function code `K1 a`. -/
  | K : StreamCode
  /-- Partially applied constant combinator `K1 a` returning `a` on every argument. -/
  | K1 (a : StreamCode) : StreamCode
  /-- Combinator `S` sequencing effectful function and argument evaluations. -/
  | S : StreamCode
  /-- Once-applied `S` combinator `S1 a`. -/
  | S1 (a : StreamCode) : StreamCode
  /-- Twice-applied `S` combinator `S2 a b`. -/
  | S2 (a b : StreamCode) : StreamCode
  /-- Observable binary outcome literal `0` or `1`. -/
  | bit (b : Fin 2) : StreamCode
  /-- Observable coin outcome literal `H` or `T`. -/
  | coin (v : CoinVal) : StreamCode
  /-- Stream-reading primitive returning `bit (r idx)` from coordinate `idx` of the active tape. -/
  | readBit (idx : ℕ) : StreamCode
  /-- Unbounded von Neumann unbiasing primitive returning `coin H` or `coin T`. -/
  | vnCode : StreamCode
  /-- Two-bit biased verifier returning `bit 0` on prefix `00` and `bit 1` otherwise. -/
  | twoBit34 : StreamCode
  /-- Parallel `k`-tape threshold combinator running `e` across `k` component tapes and returning
  `bit 1` when at least `t` runs return `bit 1` (and `bit 0` when all `k` runs halt with fewer
  than `t` returning `bit 1`). -/
  | maj (e : StreamCode) (k t : ℕ) : StreamCode
  /-- Component-selection combinator running `e` on component `i` of a `k`-tape environment. -/
  | onComp (k i : ℕ) (e : StreamCode) : StreamCode
  /-- Tape-rewiring combinator realizing `bitFlip : StreamTape → StreamTape`. -/
  | onFlip (e : StreamCode) : StreamCode
  /-- Tape-rewiring combinator realizing `tapeSplit : StreamTape → StreamTape × StreamTape`. -/
  | onSplit2 (e : StreamCode) : StreamCode
  /-- Tape-rewiring combinator realizing `tapeSplitK k : StreamTape → (Fin k → StreamTape)`. -/
  | onSplitK (k : ℕ) (e : StreamCode) : StreamCode
  deriving DecidableEq

namespace StreamCode

private def codeDepth : StreamCode → ℕ
  | .K | .S | .bit _ | .coin _ | .readBit _ | .vnCode | .twoBit34 => 0
  | .K1 a | .S1 a | .maj a _ _ | .onComp _ _ a | .onFlip a | .onSplit2 a | .onSplitK _ a =>
      codeDepth a + 1
  | .S2 a b => max (codeDepth a) (codeDepth b) + 1

private def encodeCode : StreamCode → ℕ
  | .K => Nat.pair 0 0
  | .K1 a => Nat.pair 1 (encodeCode a)
  | .S => Nat.pair 2 0
  | .S1 a => Nat.pair 3 (encodeCode a)
  | .S2 a b => Nat.pair 4 (Nat.pair (encodeCode a) (encodeCode b))
  | .bit b => Nat.pair 5 b.1
  | .coin .H => Nat.pair 6 0
  | .coin .T => Nat.pair 6 1
  | .readBit idx => Nat.pair 7 idx
  | .vnCode => Nat.pair 8 0
  | .twoBit34 => Nat.pair 9 0
  | .maj e k t => Nat.pair 10 (Nat.pair (encodeCode e) (Nat.pair k t))
  | .onComp k i e => Nat.pair 11 (Nat.pair k (Nat.pair i (encodeCode e)))
  | .onFlip e => Nat.pair 12 (encodeCode e)
  | .onSplit2 e => Nat.pair 13 (encodeCode e)
  | .onSplitK k e => Nat.pair 14 (Nat.pair k (encodeCode e))

private def decodeCodeAux : ℕ → ℕ → Option StreamCode
  | 0, _ => none
  | d + 1, n =>
      let p := n.unpair.2
      match n.unpair.1 with
      | 0 => some .K
      | 1 => (decodeCodeAux d p).map .K1
      | 2 => some .S
      | 3 => (decodeCodeAux d p).map .S1
      | 4 =>
          match decodeCodeAux d p.unpair.1, decodeCodeAux d p.unpair.2 with
          | some a, some b => some (.S2 a b)
          | _, _ => none
      | 5 => if hp : p < 2 then some (.bit ⟨p, hp⟩) else none
      | 6 => if p = 0 then some (.coin .H) else some (.coin .T)
      | 7 => some (.readBit p)
      | 8 => some .vnCode
      | 9 => some .twoBit34
      | 10 =>
          (decodeCodeAux d p.unpair.1).map (fun e ↦ .maj e p.unpair.2.unpair.1 p.unpair.2.unpair.2)
      | 11 =>
          (decodeCodeAux d p.unpair.2.unpair.2).map
            (fun e ↦ .onComp p.unpair.1 p.unpair.2.unpair.1 e)
      | 12 => (decodeCodeAux d p).map .onFlip
      | 13 => (decodeCodeAux d p).map .onSplit2
      | 14 => (decodeCodeAux d p.unpair.2).map (.onSplitK p.unpair.1)
      | _ => none

private theorem decodeCodeAux_encodeCode :
    ∀ (d : ℕ) (c : StreamCode), codeDepth c < d → decodeCodeAux d (encodeCode c) = some c
  | 0, _, hd => nomatch hd
  | d + 1, c, hd => by
    cases c with
    | K | S | readBit _ | vnCode | twoBit34 => simp [decodeCodeAux, encodeCode]
    | bit b => simp [decodeCodeAux, encodeCode, b.isLt]
    | coin v => cases v <;> simp [decodeCodeAux, encodeCode]
    | K1 a | S1 a | maj a _ _ | onComp _ _ a | onFlip a | onSplit2 a | onSplitK _ a =>
      simp [codeDepth] at hd
      simp [decodeCodeAux, encodeCode, decodeCodeAux_encodeCode d a hd]
    | S2 a b =>
      simp only [codeDepth, Nat.add_lt_add_iff_right, max_lt_iff] at hd
      simp [decodeCodeAux, encodeCode,
        decodeCodeAux_encodeCode d a hd.1, decodeCodeAux_encodeCode d b hd.2]

private theorem injective_encodePair :
    Function.Injective (fun c : StreamCode ↦ (codeDepth c + 1, encodeCode c)) := by
  intro c₁ c₂ h
  have hd : codeDepth c₁ + 1 = codeDepth c₂ + 1 := congrArg Prod.fst h
  have he : encodeCode c₁ = encodeCode c₂ := congrArg Prod.snd h
  have h1 := decodeCodeAux_encodeCode (codeDepth c₁ + 1) c₁ (Nat.lt_succ_self _)
  have h2 := decodeCodeAux_encodeCode (codeDepth c₂ + 1) c₂ (Nat.lt_succ_self _)
  rw [hd, he, h2] at h1
  exact Option.some.inj h1.symm

end StreamCode

/-- Countability of the combinatory stream-code carrier `StreamCode`. -/
instance instCountableStreamCode : Countable StreamCode :=
  StreamCode.injective_encodePair.countable

/-- Inhabitedness of `StreamCode`, defaulting to `StreamCode.K`. -/
instance instInhabitedStreamCode : Inhabited StreamCode := ⟨.K⟩

/-- Runtime stream-tape environment unifying evaluation on single streams, binary stream pairs,
and `k`-tuples of streams. -/
inductive StreamEnv : Type
  /-- Single binary stream tape `r : StreamTape`. -/
  | single (r : StreamTape) : StreamEnv
  /-- Binary pair of stream tapes `(r₁, r₂)`. -/
  | pair (r₁ r₂ : StreamTape) : StreamEnv
  /-- `k`-ary tuple of stream tapes `rs : Fin k → StreamTape`. -/
  | tuple (k : ℕ) (rs : Fin k → StreamTape) : StreamEnv

namespace StreamEnv

/-- Active primary stream associated to a runtime environment `StreamEnv`. -/
def headStream : StreamEnv → StreamTape
  | .single r => r
  | .pair r₁ _ => r₁
  | .tuple k rs => if h : 0 < k then rs ⟨0, h⟩ else fun _ ↦ 0

/-- `i`-th component stream (`i : Fin k`) extracted from a runtime environment `StreamEnv`. -/
def component : StreamEnv → {k : ℕ} → Fin k → StreamTape
  | .single r, k, i => tapeSplitK k r i
  | .pair r₁ r₂, _, i => if i.1 = 0 then r₁ else if i.1 = 1 then r₂ else fun _ ↦ 0
  | .tuple k' rs, _, i => if h : i.1 < k' then rs ⟨i.1, h⟩ else fun _ ↦ 0

/-- Primary stream of `StreamEnv.single r` is `r`. -/
@[simp, grind =]
theorem headStream_single (r : StreamTape) : (single r).headStream = r := rfl

/-- Primary stream of `StreamEnv.pair r₁ r₂` is `r₁`. -/
@[simp, grind =]
theorem headStream_pair (r₁ r₂ : StreamTape) : (pair r₁ r₂).headStream = r₁ := rfl

/-- `i`-th component of `StreamEnv.tuple k rs` is `rs i`. -/
@[simp, grind =]
theorem component_tuple (k : ℕ) (rs : Fin k → StreamTape) (i : Fin k) :
    (tuple k rs).component i = rs i := by simp [component, i.isLt]

end StreamEnv

/-- Step-indexed operational evaluator for `StreamCode` over a `StreamEnv`. Monotonicity in the
fuel bound `n` ensures that taking the fuel-unbounded limit yields exact `K` and `S` combinator
equations and exact commutation with `bitFlip`, `tapeSplit`, and `tapeSplitK`. -/
noncomputable def evalFuel : ℕ → StreamEnv → StreamCode → StreamCode → WithDiv StreamCode
  | 0, _, _, _ => .bot
  | _ + 1, _, .K, a => .val (.K1 a)
  | _ + 1, _, .K1 a, _ => .val a
  | _ + 1, _, .S, a => .val (.S1 a)
  | _ + 1, _, .S1 a, b => .val (.S2 a b)
  | n + 1, env, .S2 a b, c =>
      match evalFuel n env a c with
      | .bot => .bot
      | .val x =>
          match evalFuel n env b c with
          | .bot => .bot
          | .val y => evalFuel n env x y
  | _ + 1, _, .bit b, _ => .val (.bit b)
  | _ + 1, _, .coin v, _ => .val (.coin v)
  | _ + 1, env, .readBit idx, _ => .val (.bit (env.headStream idx))
  | _ + 1, env, .vnCode, _ => WithDiv.map .coin (vonNeumannRun env.headStream)
  | _ + 1, env, .twoBit34, _ =>
      if env.headStream 0 = 0 ∧ env.headStream 1 = 0 then .val (.bit 0) else .val (.bit 1)
  | n + 1, env, .maj e k t, c =>
      let acceptIdx := Finset.univ.filter
        (fun i : Fin k ↦ evalFuel n (.single (env.component i)) e c = .val (.bit 1))
      if t ≤ acceptIdx.card then .val (.bit 1)
      else if ∀ i : Fin k, evalFuel n (.single (env.component i)) e c ≠ .bot then .val (.bit 0)
      else .bot
  | n + 1, env, .onComp k i e, c =>
      evalFuel n (.single (if hi : i < k then env.component ⟨i, hi⟩ else env.headStream)) e c
  | n + 1, env, .onFlip e, c => evalFuel n (.single (bitFlip env.headStream)) e c
  | n + 1, env, .onSplit2 e, c =>
      evalFuel n (.pair (evenTape env.headStream) (oddTape env.headStream)) e c
  | n + 1, env, .onSplitK k e, c => evalFuel n (.tuple k (tapeSplitK k env.headStream)) e c

/-- Monotonicity of `evalFuel`: once evaluation converges to `.val w` at fuel `n`, it produces the
same convergent outcome `.val w` at every larger fuel `m ≥ n`. -/
theorem evalFuel_mono {n m : ℕ} (hnm : n ≤ m) {env : StreamEnv} {e c w : StreamCode}
    (heval : evalFuel n env e c = .val w) :
    evalFuel m env e c = .val w := by
  induction n generalizing m env e c w with
  | zero => cases heval
  | succ n ih =>
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, (Nat.sub_add_cancel (by omega)).symm⟩
    have hle : n ≤ m := Nat.succ_le_succ_iff.mp hnm
    cases e with
    | K | K1 _ | S | S1 _ | bit _ | coin _ | readBit _ | vnCode | twoBit34 =>
      simpa [evalFuel] using heval
    | S2 a b =>
      simp only [evalFuel] at heval ⊢
      rcases ha : evalFuel n env a c with _ | x
      · rw [ha] at heval; cases heval
      · rcases hb : evalFuel n env b c with _ | y
        · rw [ha, hb] at heval; cases heval
        · rw [ha, hb] at heval; dsimp only at heval
          rw [ih hle ha, ih hle hb]
          exact ih hle heval
    | maj e₀ k t =>
      simp only [evalFuel] at heval ⊢
      split_ifs at heval with hcard hall
      · have hsub :
            Finset.univ.filter
              (fun i : Fin k ↦ evalFuel n (.single (env.component i)) e₀ c = .val (.bit 1)) ⊆
            Finset.univ.filter
              (fun i : Fin k ↦ evalFuel m (.single (env.component i)) e₀ c = .val (.bit 1)) := by
          intro i hi; rw [Finset.mem_filter] at hi ⊢; exact ⟨hi.1, ih hle hi.2⟩
        rw [ite_eq_left (hcard.trans (Finset.card_le_card hsub))]; exact heval
      · have hsame : ∀ i : Fin k,
            evalFuel m (.single (env.component i)) e₀ c =
              evalFuel n (.single (env.component i)) e₀ c := by
          intro i
          rcases hi : evalFuel n (.single (env.component i)) e₀ c with _ | v
          · exact (hall i hi).elim
          · exact ih hle hi
        simp_rw [hsame]; rw [ite_eq_right hcard, ite_eq_left hall]; exact heval
    | onComp k i e₀ | onFlip e₀ | onSplit2 e₀ | onSplitK k e₀ => exact ih hle heval

/-- Determinism across fuel bounds: convergent values produced by `evalFuel` at any two fuel levels
`n₁, n₂` coincide. -/
theorem evalFuel_val_unique {n₁ n₂ : ℕ} {env : StreamEnv} {e c x₁ x₂ : StreamCode}
    (h₁ : evalFuel n₁ env e c = .val x₁) (h₂ : evalFuel n₂ env e c = .val x₂) :
    x₁ = x₂ :=
  WithDiv.val.inj
    ((evalFuel_mono (Nat.le_max_left n₁ n₂) h₁).symm.trans
      (evalFuel_mono (Nat.le_max_right n₁ n₂) h₂))

/-- Fuel-unbounded partial evaluator for `StreamCode` in environment `env`, returning the unique
convergent value of `evalFuel n env e c` if some fuel `n` halts, and `.bot` otherwise. -/
noncomputable def streamCodeEval (env : StreamEnv) (e c : StreamCode) : WithDiv StreamCode := by
  classical
  exact if h : ∃ n : ℕ, evalFuel n env e c ≠ .bot then evalFuel (Nat.find h) env e c else .bot

/-- Convergence characterization for `streamCodeEval`: `streamCodeEval env e c = .val x` holds if
and only if `evalFuel n env e c = .val x` at some finite fuel `n`. -/
theorem streamCodeEval_eq_val_iff {env : StreamEnv} {e c x : StreamCode} :
    streamCodeEval env e c = .val x ↔ ∃ n : ℕ, evalFuel n env e c = .val x := by
  classical
  rw [streamCodeEval]
  refine ⟨fun h ↦ ?_, ?_⟩
  · split_ifs at h with hex; exact ⟨Nat.find hex, h⟩
  · rintro ⟨n, hn⟩
    have hex : ∃ m : ℕ, evalFuel m env e c ≠ .bot := ⟨n, by simp [hn]⟩
    rw [dite_eq_left hex]
    rcases hfind : evalFuel (Nat.find hex) env e c with _ | y
    · exact (Nat.find_spec hex hfind).elim
    · exact congrArg WithDiv.val (evalFuel_val_unique hfind hn)

/-- Divergence characterization for `streamCodeEval`: `streamCodeEval env e c = .bot` holds if and
only if `evalFuel n env e c = .bot` for every fuel `n`. -/
theorem streamCodeEval_eq_bot_iff {env : StreamEnv} {e c : StreamCode} :
    streamCodeEval env e c = .bot ↔ ∀ n : ℕ, evalFuel n env e c = .bot := by
  rcases h : streamCodeEval env e c with _ | x
  · simp only [true_iff]; intro n
    rcases hn : evalFuel n env e c with _ | y
    · rfl
    · have hval := streamCodeEval_eq_val_iff.mpr ⟨n, hn⟩; rw [h] at hval; cases hval
  · simp only [reduceCtorEq, false_iff]; push Not
    obtain ⟨n, hn⟩ := streamCodeEval_eq_val_iff.mp h; exact ⟨n, by simp [hn]⟩

private theorem withDiv_eq_iff_forall_eq_val {X : Type*} {z₁ z₂ : WithDiv X} :
    z₁ = z₂ ↔ ∀ x : X, (z₁ = .val x ↔ z₂ = .val x) := by
  rcases z₁ with _ | a <;> rcases z₂ with _ | b
  · simp
  · exact ⟨fun h ↦ (nomatch h), fun h ↦ (nomatch (h b).mpr rfl)⟩
  · exact ⟨fun h ↦ (nomatch h), fun h ↦ (nomatch (h a).mp rfl)⟩
  · exact ⟨fun h x ↦ by rw [h], fun h ↦ ((h a).mp rfl).symm⟩

private theorem streamCodeEval_of_step {env : StreamEnv} {e c : StreamCode}
    {z : WithDiv StreamCode} (hstep : ∀ n : ℕ, evalFuel (n + 1) env e c = z) :
    streamCodeEval env e c = z := by
  rw [withDiv_eq_iff_forall_eq_val]; intro x; rw [streamCodeEval_eq_val_iff]
  refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun hz ↦ ⟨1, (hstep 0).trans hz⟩⟩
  cases n with | zero => cases hn | succ n => rwa [hstep n] at hn

private theorem streamCodeEval_of_shift {env env' : StreamEnv} {e e' c c' : StreamCode}
    (hshift : ∀ n : ℕ, evalFuel (n + 1) env e c = evalFuel n env' e' c') :
    streamCodeEval env e c = streamCodeEval env' e' c' := by
  rw [withDiv_eq_iff_forall_eq_val]; intro x
  rw [streamCodeEval_eq_val_iff, streamCodeEval_eq_val_iff]
  refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun ⟨n, hn⟩ ↦ ⟨n + 1, (hshift n).trans hn⟩⟩
  cases n with | zero => cases hn | succ n => exact ⟨n, (hshift n).symm.trans hn⟩

/-- Evaluation of `StreamCode.K` on `a` yields `K1 a`. -/
@[simp, grind =]
theorem streamCodeEval_K (env : StreamEnv) (a : StreamCode) :
    streamCodeEval env .K a = .val (.K1 a) := streamCodeEval_of_step fun _ ↦ rfl

/-- Evaluation of `StreamCode.K1 a` on `b` yields `a`. -/
@[simp, grind =]
theorem streamCodeEval_K1 (env : StreamEnv) (a b : StreamCode) :
    streamCodeEval env (.K1 a) b = .val a := streamCodeEval_of_step fun _ ↦ rfl

/-- Evaluation of `StreamCode.S` on `a` yields `S1 a`. -/
@[simp, grind =]
theorem streamCodeEval_S (env : StreamEnv) (a : StreamCode) :
    streamCodeEval env .S a = .val (.S1 a) := streamCodeEval_of_step fun _ ↦ rfl

/-- Evaluation of `StreamCode.S1 a` on `b` yields `S2 a b`. -/
@[simp, grind =]
theorem streamCodeEval_S1 (env : StreamEnv) (a b : StreamCode) :
    streamCodeEval env (.S1 a) b = .val (.S2 a b) := streamCodeEval_of_step fun _ ↦ rfl

/-- Exact Kleisli `S`-combinator law for `streamCodeEval` across every `StreamEnv`. -/
@[simp, grind =]
theorem streamCodeEval_S2 (env : StreamEnv) (a b c : StreamCode) :
    streamCodeEval env (.S2 a b) c =
      match streamCodeEval env a c with
      | .bot => .bot
      | .val x =>
          match streamCodeEval env b c with
          | .bot => .bot
          | .val y => streamCodeEval env x y := by
  rw [withDiv_eq_iff_forall_eq_val]; intro z; rw [streamCodeEval_eq_val_iff]
  constructor
  · rintro ⟨_ | n, hn⟩
    · cases hn
    · simp only [evalFuel] at hn
      rcases ha : evalFuel n env a c with _ | x
      · rw [ha] at hn; cases hn
      · rcases hb : evalFuel n env b c with _ | y
        · rw [ha, hb] at hn; cases hn
        · rw [ha, hb] at hn; dsimp only at hn
          rw [streamCodeEval_eq_val_iff.mpr ⟨n, ha⟩, streamCodeEval_eq_val_iff.mpr ⟨n, hb⟩]
          exact streamCodeEval_eq_val_iff.mpr ⟨n, hn⟩
  · intro hrhs
    rcases ha : streamCodeEval env a c with _ | x
    · rw [ha] at hrhs; cases hrhs
    · rcases hb : streamCodeEval env b c with _ | y
      · rw [ha, hb] at hrhs; cases hrhs
      · rw [ha, hb] at hrhs; dsimp only at hrhs
        obtain ⟨n₁, hn₁⟩ := streamCodeEval_eq_val_iff.mp ha
        obtain ⟨n₂, hn₂⟩ := streamCodeEval_eq_val_iff.mp hb
        obtain ⟨n₃, hn₃⟩ := streamCodeEval_eq_val_iff.mp hrhs
        let N : ℕ := max n₁ (max n₂ n₃)
        refine ⟨N + 1, ?_⟩; dsimp only [evalFuel]
        rw [evalFuel_mono (Nat.le_max_left n₁ _) hn₁,
          evalFuel_mono ((Nat.le_max_left n₂ n₃).trans (Nat.le_max_right n₁ _)) hn₂]
        exact evalFuel_mono ((Nat.le_max_right n₂ n₃).trans (Nat.le_max_right n₁ _)) hn₃

/-- Evaluation of `StreamCode.bit b` returns `bit b`. -/
@[simp, grind =]
theorem streamCodeEval_bit (env : StreamEnv) (b : Fin 2) (c : StreamCode) :
    streamCodeEval env (.bit b) c = .val (.bit b) := streamCodeEval_of_step fun _ ↦ rfl

/-- Evaluation of `StreamCode.coin v` returns `coin v`. -/
@[simp, grind =]
theorem streamCodeEval_coin (env : StreamEnv) (v : CoinVal) (c : StreamCode) :
    streamCodeEval env (.coin v) c = .val (.coin v) := streamCodeEval_of_step fun _ ↦ rfl

/-- Evaluation of `StreamCode.readBit idx` reads coordinate `idx` of `env.headStream`. -/
@[simp, grind =]
theorem streamCodeEval_readBit (env : StreamEnv) (idx : ℕ) (c : StreamCode) :
    streamCodeEval env (.readBit idx) c = .val (.bit (env.headStream idx)) :=
  streamCodeEval_of_step fun _ ↦ rfl

/-- Evaluation of `StreamCode.vnCode` maps `vonNeumannRun env.headStream` via `StreamCode.coin`. -/
@[simp, grind =]
theorem streamCodeEval_vnCode (env : StreamEnv) (c : StreamCode) :
    streamCodeEval env .vnCode c = WithDiv.map .coin (vonNeumannRun env.headStream) :=
  streamCodeEval_of_step fun _ ↦ rfl

/-- Evaluation of `StreamCode.twoBit34` returns `bit 0` on `00` and `bit 1` otherwise. -/
@[simp, grind =]
theorem streamCodeEval_twoBit34 (env : StreamEnv) (c : StreamCode) :
    streamCodeEval env .twoBit34 c =
      if env.headStream 0 = 0 ∧ env.headStream 1 = 0 then .val (.bit 0) else .val (.bit 1) :=
  streamCodeEval_of_step fun _ ↦ rfl

/-- Evaluation of `StreamCode.onComp k i e` projects to component `i` of a `k`-tape environment. -/
@[simp, grind =]
theorem streamCodeEval_onComp (env : StreamEnv) (k i : ℕ) (e c : StreamCode) :
    streamCodeEval env (.onComp k i e) c =
      streamCodeEval
        (.single (if hi : i < k then env.component ⟨i, hi⟩ else env.headStream)) e c :=
  streamCodeEval_of_shift fun _ ↦ rfl

/-- Evaluation of `StreamCode.onFlip e` rewires `env.headStream` along `bitFlip`. -/
@[simp, grind =]
theorem streamCodeEval_onFlip (env : StreamEnv) (e c : StreamCode) :
    streamCodeEval env (.onFlip e) c = streamCodeEval (.single (bitFlip env.headStream)) e c :=
  streamCodeEval_of_shift fun _ ↦ rfl

/-- Evaluation of `StreamCode.onSplit2 e` rewires `env.headStream` along `tapeSplit`. -/
@[simp, grind =]
theorem streamCodeEval_onSplit2 (env : StreamEnv) (e c : StreamCode) :
    streamCodeEval env (.onSplit2 e) c =
      streamCodeEval (.pair (evenTape env.headStream) (oddTape env.headStream)) e c :=
  streamCodeEval_of_shift fun _ ↦ rfl

/-- Evaluation of `StreamCode.onSplitK k e` rewires `env.headStream` along `tapeSplitK k`. -/
@[simp, grind =]
theorem streamCodeEval_onSplitK (env : StreamEnv) (k : ℕ) (e c : StreamCode) :
    streamCodeEval env (.onSplitK k e) c =
      streamCodeEval (.tuple k (tapeSplitK k env.headStream)) e c :=
  streamCodeEval_of_shift fun _ ↦ rfl

/-! ### 5. Measurability of `streamCodeEval` and induced `TapeM` applications -/

private structure MeasurableStreamEnv {Ω : Type*} [MeasurableSpace Ω] (toEnv : Ω → StreamEnv) :
    Prop where
  measurable_head : Measurable fun ω ↦ (toEnv ω).headStream
  measurable_comp : ∀ (k : ℕ) (i : Fin k), Measurable fun ω ↦ (toEnv ω).component i

private theorem measurableStreamEnv_single {Ω : Type*} [MeasurableSpace Ω]
    {s : Ω → StreamTape} (hs : Measurable s) :
    MeasurableStreamEnv (fun ω ↦ StreamEnv.single (s ω)) where
  measurable_head := by exact hs
  measurable_comp := by
    exact fun k i ↦ ((measurable_pi_apply i).comp (measurable_tapeSplitK k)).comp hs

private theorem measurableStreamEnv_pair {Ω : Type*} [MeasurableSpace Ω]
    {s₁ s₂ : Ω → StreamTape} (hs₁ : Measurable s₁) (hs₂ : Measurable s₂) :
    MeasurableStreamEnv (fun ω ↦ StreamEnv.pair (s₁ ω) (s₂ ω)) where
  measurable_head := by exact hs₁
  measurable_comp := by
    intro k i; simp only [StreamEnv.component]
    split_ifs <;> first | exact hs₁ | exact hs₂ | exact measurable_const

private theorem measurableStreamEnv_tuple {Ω : Type*} [MeasurableSpace Ω] (k : ℕ)
    {s : Ω → Fin k → StreamTape} (hs : Measurable s) :
    MeasurableStreamEnv (fun ω ↦ StreamEnv.tuple k (s ω)) where
  measurable_head := by
    simp only [StreamEnv.headStream]; split_ifs with hk
    · exact (measurable_pi_apply ⟨0, hk⟩).comp hs
    · exact measurable_const
  measurable_comp := by
    intro _ i; simp only [StreamEnv.component]; split_ifs with hi
    · exact (measurable_pi_apply ⟨i.1, hi⟩).comp hs
    · exact measurable_const

private theorem measurable_withDiv_bind {Ω : Type*} [MeasurableSpace Ω]
    {m₀ : Ω → WithDiv StreamCode} (hm₀ : Measurable m₀)
    {f₀ : StreamCode → Ω → WithDiv StreamCode} (hf₀ : ∀ x : StreamCode, Measurable (f₀ x)) :
    Measurable (fun ω : Ω ↦ match m₀ ω with | .bot => WithDiv.bot | .val x => f₀ x ω) := by
  let mBind := (TapeM.mk m₀ hm₀).bind (fun x ↦ TapeM.mk (f₀ x) (hf₀ x))
  have heq : (fun ω : Ω ↦ match m₀ ω with | .bot => WithDiv.bot | .val x => f₀ x ω) =
      mBind.run := by
    ext ω
    rw [TapeM.bind_apply, TapeM.mk_apply]
    rcases m₀ ω with _ | x <;> rfl
  rw [heq]
  exact mBind.measurable

private theorem measurable_evalFuel {Ω : Type*} [MeasurableSpace Ω] (n : ℕ) :
    ∀ {toEnv : Ω → StreamEnv}, MeasurableStreamEnv toEnv →
      ∀ e c : StreamCode, Measurable (fun ω ↦ evalFuel n (toEnv ω) e c) := by
  induction n with
  | zero => intro _ _ _ _; exact measurable_const
  | succ n ih =>
    intro toEnv hEnv e c
    cases e with
    | K | K1 _ | S | S1 _ | bit _ | coin _ => exact measurable_const
    | S2 a b =>
      simp only [evalFuel]
      refine measurable_withDiv_bind (ih hEnv a c) fun x ↦ ?_
      exact measurable_withDiv_bind (ih hEnv b c) fun y ↦ ih hEnv x y
    | readBit idx =>
      simp only [evalFuel]
      exact (Measurable.of_discrete :
          Measurable fun b : Fin 2 ↦ WithDiv.val (StreamCode.bit b)).comp
        ((measurable_pi_apply idx).comp hEnv.measurable_head)
    | vnCode =>
      simp only [evalFuel]
      exact (WithDiv.measurable_map StreamCode.coin).comp
        (measurable_vonNeumannRun.comp hEnv.measurable_head)
    | twoBit34 =>
      simp only [evalFuel]
      have h00 : MeasurableSet {ω : Ω | (toEnv ω).headStream 0 = 0 ∧ (toEnv ω).headStream 1 = 0} :=
        (measurableSet_eq_fun ((measurable_pi_apply 0).comp hEnv.measurable_head)
          measurable_const).inter
          (measurableSet_eq_fun ((measurable_pi_apply 1).comp hEnv.measurable_head)
            measurable_const)
      exact Measurable.ite h00 measurable_const measurable_const
    | maj e₀ k t =>
      classical
      simp only [evalFuel]
      have hg : ∀ i : Fin k,
          Measurable (fun ω ↦ evalFuel n (.single ((toEnv ω).component i)) e₀ c) :=
        fun i ↦ ih (measurableStreamEnv_single (hEnv.measurable_comp k i)) e₀ c
      have hcnt : Measurable (fun ω : Ω ↦
          (Finset.univ.filter (fun i : Fin k ↦
            evalFuel n (.single ((toEnv ω).component i)) e₀ c = .val (.bit 1))).card) :=
        measurable_card_filter_fin _ fun i ↦ by
          change MeasurableSet
            ((fun ω ↦ evalFuel n (.single ((toEnv ω).component i)) e₀ c) ⁻¹' {.val (.bit 1)})
          exact hg i trivial
      have hcard : MeasurableSet {ω : Ω |
          t ≤ (Finset.univ.filter (fun i : Fin k ↦
            evalFuel n (.single ((toEnv ω).component i)) e₀ c = .val (.bit 1))).card} := by
        change MeasurableSet ((fun ω : Ω ↦ (Finset.univ.filter (fun i : Fin k ↦
          evalFuel n (.single ((toEnv ω).component i)) e₀ c = .val (.bit 1))).card) ⁻¹' Set.Ici t)
        exact hcnt trivial
      have hall : MeasurableSet {ω : Ω | ∀ i : Fin k,
          evalFuel n (.single ((toEnv ω).component i)) e₀ c ≠ .bot} := by
        have heq :
            {ω : Ω | ∀ i : Fin k, evalFuel n (.single ((toEnv ω).component i)) e₀ c ≠ .bot} =
              ⋂ i : Fin k,
                ((fun ω ↦ evalFuel n (.single ((toEnv ω).component i)) e₀ c) ⁻¹' {.bot})ᶜ := by
          ext ω; simp
        rw [heq]
        exact MeasurableSet.iInter fun i ↦ (hg i trivial).compl
      exact Measurable.ite hcard measurable_const
        (Measurable.ite hall measurable_const measurable_const)
    | onComp k i e₀ =>
      have hs : Measurable (fun ω : Ω ↦
          if hi : i < k then (toEnv ω).component ⟨i, hi⟩ else (toEnv ω).headStream) := by
        split_ifs with hi
        · exact hEnv.measurable_comp k ⟨i, hi⟩
        · exact hEnv.measurable_head
      exact ih (measurableStreamEnv_single hs) e₀ c
    | onFlip e₀ =>
      exact ih (measurableStreamEnv_single (measurable_bitFlip.comp hEnv.measurable_head)) e₀ c
    | onSplit2 e₀ =>
      exact ih (measurableStreamEnv_pair
        (measurable_evenTape.comp hEnv.measurable_head)
        (measurable_oddTape.comp hEnv.measurable_head)) e₀ c
    | onSplitK k e₀ =>
      exact ih (measurableStreamEnv_tuple k
        ((measurable_tapeSplitK k).comp hEnv.measurable_head)) e₀ c

private theorem measurable_streamCodeEval {Ω : Type*} [MeasurableSpace Ω]
    {toEnv : Ω → StreamEnv} (hEnv : MeasurableStreamEnv toEnv) (e c : StreamCode) :
    Measurable (fun ω ↦ streamCodeEval (toEnv ω) e c) := by
  refine measurable_to_countable' fun z ↦ ?_
  rcases z with _ | x
  · have hbot :
        (fun ω ↦ streamCodeEval (toEnv ω) e c) ⁻¹' ({.bot} : Set (WithDiv StreamCode)) =
          ⋂ n : ℕ, (fun ω ↦ evalFuel n (toEnv ω) e c) ⁻¹' {.bot} := by
      ext ω; simp [streamCodeEval_eq_bot_iff]
    rw [hbot]
    exact MeasurableSet.iInter fun n ↦ measurable_evalFuel n hEnv e c trivial
  · have hval :
        (fun ω ↦ streamCodeEval (toEnv ω) e c) ⁻¹' ({.val x} : Set (WithDiv StreamCode)) =
          ⋃ n : ℕ, (fun ω ↦ evalFuel n (toEnv ω) e c) ⁻¹' {.val x} := by
      ext ω; simp [streamCodeEval_eq_val_iff]
    rw [hval]
    exact MeasurableSet.iUnion fun n ↦ measurable_evalFuel n hEnv e c trivial

/-- Single-stream measurable tape application
`StreamCode → StreamCode → TapeM StreamTape StreamCode`. -/
noncomputable def streamCodeApp (e c : StreamCode) : TapeM StreamTape StreamCode where
  run r := streamCodeEval (.single r) e c
  measurable_run := by
    exact measurable_streamCodeEval (measurableStreamEnv_single measurable_id) e c

/-- Binary-product stream tape application
`StreamCode → StreamCode → TapeM (StreamTape × StreamTape) StreamCode`. -/
noncomputable def streamCodeAppProd (e c : StreamCode) :
    TapeM (StreamTape × StreamTape) StreamCode where
  run p := streamCodeEval (.pair p.1 p.2) e c
  measurable_run := by
    exact measurable_streamCodeEval (measurableStreamEnv_pair measurable_fst measurable_snd) e c

/-- `k`-tuple stream tape application
`StreamCode → StreamCode → TapeM (Fin k → StreamTape) StreamCode`. -/
noncomputable def streamCodeAppK (k : ℕ) (e c : StreamCode) :
    TapeM (Fin k → StreamTape) StreamCode where
  run rs := streamCodeEval (.tuple k rs) e c
  measurable_run := by
    exact measurable_streamCodeEval (measurableStreamEnv_tuple k measurable_id) e c

/-- Pointwise evaluation of `streamCodeApp` in `StreamEnv.single`. -/
@[simp, grind =]
theorem streamCodeApp_apply (e c : StreamCode) (r : StreamTape) :
    streamCodeApp e c r = streamCodeEval (.single r) e c := rfl

/-- Pointwise evaluation of `streamCodeAppProd` in `StreamEnv.pair`. -/
@[simp, grind =]
theorem streamCodeAppProd_apply (e c : StreamCode) (p : StreamTape × StreamTape) :
    streamCodeAppProd e c p = streamCodeEval (.pair p.1 p.2) e c := rfl

/-- Pointwise evaluation of `streamCodeAppK` in `StreamEnv.tuple`. -/
@[simp, grind =]
theorem streamCodeAppK_apply (k : ℕ) (e c : StreamCode) (rs : Fin k → StreamTape) :
    streamCodeAppK k e c rs = streamCodeEval (.tuple k rs) e c := rfl

private theorem isCountableMonadicCombinatoryAlgebra_of_toEnv {Ω : Type u} [MeasurableSpace Ω]
    (toEnv : Ω → StreamEnv) (app : StreamCode → StreamCode → TapeM Ω StreamCode)
    (happ : ∀ e c ω, app e c ω = streamCodeEval (toEnv ω) e c) :
    IsCountableMonadicCombinatoryAlgebra StreamCode (TapeM Ω) app where
  exists_k :=
    ⟨.K, .K1,
      fun a ↦ TapeM.ext (funext fun ω ↦ by simp [happ]),
      fun a b ↦ TapeM.ext (funext fun ω ↦ by simp [happ])⟩
  exists_s :=
    ⟨.S, .S1, .S2,
      fun a ↦ TapeM.ext (funext fun ω ↦ by simp [happ]),
      fun a b ↦ TapeM.ext (funext fun ω ↦ by simp [happ]),
      fun a b c ↦ TapeM.ext (funext fun ω ↦ by
        simp only [countableMonad_bind_tapeM, TapeM.bind_apply, happ, streamCodeEval_S2]
        rcases streamCodeEval (toEnv ω) a c with _ | x
        · rfl
        · rcases streamCodeEval (toEnv ω) b c with _ | y <;> rfl)⟩

/-- `(StreamCode, streamCodeApp)` is a genuine stream-reading
`IsCountableMonadicCombinatoryAlgebra` over `TapeM StreamTape`. -/
instance instIsCountableMonadicCombinatoryAlgebraStreamCode :
    IsCountableMonadicCombinatoryAlgebra StreamCode (TapeM StreamTape) streamCodeApp :=
  isCountableMonadicCombinatoryAlgebra_of_toEnv StreamEnv.single streamCodeApp (fun _ _ _ ↦ rfl)

/-- `(StreamCode, streamCodeAppProd)` is an `IsCountableMonadicCombinatoryAlgebra` over
`TapeM (StreamTape × StreamTape)`. -/
instance instIsCountableMonadicCombinatoryAlgebraStreamCodeProd :
    IsCountableMonadicCombinatoryAlgebra StreamCode
      (TapeM (StreamTape × StreamTape)) streamCodeAppProd :=
  isCountableMonadicCombinatoryAlgebra_of_toEnv
    (fun p ↦ .pair p.1 p.2) streamCodeAppProd (fun _ _ _ ↦ rfl)

/-- For every `k : ℕ`, `(StreamCode, streamCodeAppK k)` is an
`IsCountableMonadicCombinatoryAlgebra` over `TapeM (Fin k → StreamTape)`. -/
instance instIsCountableMonadicCombinatoryAlgebraStreamCodeK (k : ℕ) :
    IsCountableMonadicCombinatoryAlgebra StreamCode
      (TapeM (Fin k → StreamTape)) (streamCodeAppK k) :=
  isCountableMonadicCombinatoryAlgebra_of_toEnv (.tuple k) (streamCodeAppK k) (fun _ _ _ ↦ rfl)

/-- `StreamCode.onFlip` uniformly realizes the bit-flip symmetry `bitFlip : StreamTape → StreamTape`
on `streamCodeApp`. -/
theorem realizesTapeMap_bitFlip_streamCode :
    RealizesTapeMap bitFlip measurable_bitFlip streamCodeApp streamCodeApp StreamCode.onFlip := by
  intro e c; ext r; simp [reindexTapeM_apply, streamCodeApp_apply]

/-- `bitFlip` is a realizable tape map on `(StreamCode, streamCodeApp)`. -/
theorem isRealizableTapeMap_bitFlip_streamCode :
    IsRealizableTapeMap bitFlip measurable_bitFlip streamCodeApp streamCodeApp :=
  ⟨StreamCode.onFlip, realizesTapeMap_bitFlip_streamCode⟩

/-- `StreamCode.onSplit2` uniformly realizes `tapeSplit : StreamTape → StreamTape × StreamTape`
between `streamCodeApp` and `streamCodeAppProd`. -/
theorem realizesTapeMap_tapeSplit_streamCode :
    RealizesTapeMap tapeSplit measurable_tapeSplit streamCodeApp streamCodeAppProd
      StreamCode.onSplit2 := by
  intro e c; ext r; simp [reindexTapeM_apply, streamCodeApp_apply, streamCodeAppProd_apply]

/-- `tapeSplit` is a realizable tape map between `streamCodeApp` and `streamCodeAppProd`. -/
theorem isRealizableTapeMap_tapeSplit_streamCode :
    IsRealizableTapeMap tapeSplit measurable_tapeSplit streamCodeApp streamCodeAppProd :=
  ⟨StreamCode.onSplit2, realizesTapeMap_tapeSplit_streamCode⟩

/-- `StreamCode.onSplitK k` uniformly realizes `tapeSplitK k : StreamTape → (Fin k → StreamTape)`
between `streamCodeApp` and `streamCodeAppK k`. -/
theorem realizesTapeMap_tapeSplitK_streamCode (k : ℕ) :
    RealizesTapeMap (tapeSplitK k) (measurable_tapeSplitK k)
      streamCodeApp (streamCodeAppK k) (StreamCode.onSplitK k) := by
  intro e c; ext r; simp [reindexTapeM_apply, streamCodeApp_apply, streamCodeAppK_apply]

/-- For every `k : ℕ`, `tapeSplitK k` is a realizable tape map between `streamCodeApp` and
`streamCodeAppK k`. -/
theorem isRealizableTapeMap_tapeSplitK_streamCode (k : ℕ) :
    IsRealizableTapeMap (tapeSplitK k) (measurable_tapeSplitK k)
      streamCodeApp (streamCodeAppK k) :=
  ⟨StreamCode.onSplitK k, realizesTapeMap_tapeSplitK_streamCode k⟩

/-! ### 6. Concrete end-to-end instances: von Neumann and `3 / 4 → 27 / 32` amplification -/

/-- Exact acceptance characterization for `StreamCode.maj e k t` on `Fin k → StreamTape`:
`streamCodeAppK k (.maj e k t) c rs` converges to `.bit 1` if and only if at least `t` of the `k`
single-stream runs `streamCodeApp e c (rs i)` converge to `.bit 1`. -/
theorem streamCodeAppK_maj_eq_bit_one_iff (e : StreamCode) (k t : ℕ) (c : StreamCode)
    (rs : Fin k → StreamTape) :
    streamCodeAppK k (.maj e k t) c rs = .val (.bit 1) ↔
      t ≤ acceptCount streamCodeApp ({.bit 1} : Set StreamCode) e c rs := by
  classical
  rw [streamCodeAppK_apply, streamCodeEval_eq_val_iff]
  constructor
  · rintro ⟨_ | n, hn⟩
    · cases hn
    · simp only [evalFuel, StreamEnv.component_tuple] at hn
      split_ifs at hn with hcard hall
      · refine hcard.trans (Finset.card_le_card fun i hi ↦ ?_)
        rw [Finset.mem_filter] at hi ⊢
        exact ⟨hi.1, .bit 1, rfl, streamCodeEval_eq_val_iff.mpr ⟨n, hi.2⟩⟩
      · cases hn
  · intro hle
    let S : Finset (Fin k) := Finset.univ.filter (fun i : Fin k ↦
      ∃ a ∈ ({.bit 1} : Set StreamCode), streamCodeApp e c (rs i) = .val a)
    have hScard : t ≤ S.card := by simpa [S, acceptCount] using hle
    have hex : ∀ i : Fin k, i ∈ S → ∃ n : ℕ, evalFuel n (.single (rs i)) e c = .val (.bit 1) := by
      intro i hi
      obtain ⟨_, ⟨a, haP, ha⟩⟩ := Finset.mem_filter.mp hi
      rw [Set.mem_singleton_iff.mp haP, streamCodeApp_apply] at ha
      exact streamCodeEval_eq_val_iff.mp ha
    choose nFn hnFn using hex
    let N : ℕ := S.attach.sup (fun i ↦ nFn i.1 i.2)
    refine ⟨N + 1, ?_⟩
    simp only [evalFuel, StreamEnv.component_tuple]
    have hsub : S ⊆ Finset.univ.filter
        (fun i : Fin k ↦ evalFuel N (.single (rs i)) e c = .val (.bit 1)) := by
      intro i hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
      exact evalFuel_mono
        (Finset.le_sup (f := fun j ↦ nFn j.1 j.2) (Finset.mem_attach S ⟨i, hi⟩)) (hnFn i hi)
    rw [ite_eq_left (hScard.trans (Finset.card_le_card hsub))]

/-- For every verifier code `e : StreamCode` and parameters `k, t : ℕ`, `StreamCode.maj e k t`
witnesses the `k`-tape threshold entailment `φ^{(k)}_{≥ t} -[maj e k t]-> ψ_{bit 1}` in
`efTape (streamCodeAppK k)`. -/
theorem entails_efTape_streamCode_maj (e : StreamCode) (k t : ℕ) :
    (efTape (streamCodeAppK k)).Entails
      (fun c ↦ (thresholdPred streamCodeApp ({.bit 1} : Set StreamCode) e k t c :
        OmegaR (Fin k → StreamTape)))
      (.maj e k t) (crispPost ({.bit 1} : Set StreamCode)) :=
  entails_efTape_thresholdPred_of_le_acceptCount fun c rs hle ↦
    ⟨.bit 1, rfl, (streamCodeAppK_maj_eq_bit_one_iff e k t c rs).mpr hle⟩

/-- Inside `StreamCode`, `vnCode` internalizes von Neumann's pair-scanning procedure with exact
fairness `1 / 2` for `.coin .H` on every input `c`, while `onFlip vnCode` swaps `.coin .H` and
`.coin .T`. -/
theorem coe_oneShotAcceptProb_vnCode_H (c : StreamCode) :
    ((oneShotAcceptProb fairStreamMeasure streamCodeApp ({.coin .H} : Set StreamCode)
        .vnCode c : unitInterval) : ℝ) = 1 / 2 ∧
      ∀ r : StreamTape,
        streamCodeApp (.onFlip .vnCode) c r =
          WithDiv.map .coin (coinSwap (vonNeumann r)) := by
  refine ⟨?_, fun r ↦ ?_⟩
  · have hmod :
        tapeModalityMeas (streamCodeApp .vnCode c) (crispPostMeas ({.coin .H} : Set StreamCode)) =
          vnAlphaH := by
      ext r
      change (tapeModalityMeas (streamCodeApp .vnCode c)
          (crispPostMeas ({.coin .H} : Set StreamCode)) r : ℝ) =
        (tapeModalityMeas vonNeumann (crispPostMeas ({.H} : Set CoinVal)) r : ℝ)
      simp only [tapeModalityMeas_apply, streamCodeApp_apply, streamCodeEval_vnCode,
        StreamEnv.headStream_single, ← vonNeumann_apply]
      rcases vonNeumann r with _ | (_ | _) <;> simp
    rw [oneShotAcceptProb_def, hmod, coe_expectExtract_vnAlphaH]
  · rw [streamCodeApp_apply, streamCodeEval_onFlip, StreamEnv.headStream_single,
      streamCodeEval_vnCode, StreamEnv.headStream_single, ← vonNeumann_apply, vonNeumann_bitFlip]

/-- One-shot acceptance probability of `StreamCode.twoBit34` for `{.bit 1}` under
`fairStreamMeasure` is `3 / 4` on every input code `c`. -/
theorem coe_oneShotAcceptProb_twoBit34 (c : StreamCode) :
    ((oneShotAcceptProb fairStreamMeasure streamCodeApp ({.bit 1} : Set StreamCode)
        .twoBit34 c : unitInterval) : ℝ) = 3 / 4 := by
  rw [coe_oneShotAcceptProb_eq_measureReal]
  have hev :
      acceptEvent streamCodeApp ({.bit 1} : Set StreamCode) .twoBit34 c =
        (prefixCylinder [0, 0])ᶜ := by
    ext r
    have h2 : streamCodeApp .twoBit34 c r =
        if r 0 = 0 ∧ r 1 = 0 then .val (.bit 0) else .val (.bit 1) :=
      streamCodeEval_twoBit34 (.single r) c
    simp only [mem_acceptEvent_iff, Set.mem_singleton_iff, exists_eq_left, h2, Set.mem_compl_iff,
      mem_prefixCylinder_iff, List.length_cons, List.length_nil]
    by_cases h00 : r 0 = 0 ∧ r 1 = 0
    · rw [ite_eq_left h00]
      refine ⟨fun h ↦ (nomatch h), fun hnot ↦ (hnot fun i hi ↦ ?_).elim⟩
      interval_cases i
      · exact h00.1
      · exact h00.2
    · rw [ite_eq_right h00]
      exact ⟨fun _ hall ↦ h00 ⟨hall 0 (by omega), hall 1 (by omega)⟩, fun _ ↦ rfl⟩
  rw [hev]
  have hsum := probReal_add_probReal_compl (μ := fairStreamMeasure)
    (measurableSet_prefixCylinder [0, 0])
  have hcyl : fairStreamMeasure.real (prefixCylinder [0, 0]) = 1 / 4 := by
    rw [fairStreamMeasure_real_prefixCylinder]; norm_num
  linarith

/-- Single-tape amplified code `tr_3(e_{3, 2}) := onSplitK 3 (maj twoBit34 3 2)` compiled from the
`3`-tape majority-of-two verifier for `twoBit34` via `tapeSplitK 3`. -/
def amplifiedTwoBit34 : StreamCode :=
  .onSplitK 3 (.maj .twoBit34 3 2)

/-- Concrete end-to-end single-tape majority-of-three amplification in
`(StreamCode, streamCodeApp)`:
1. `amplifiedTwoBit34` witnesses the transported single-tape threshold entailment in
   `efTape streamCodeApp`;
2. `twoBit34` has one-shot acceptance probability `3 / 4`; and
3. `amplifiedTwoBit34` achieves extracted single-tape acceptance probability `27 / 32`
   (`≥ 27 / 32 > 3 / 4`), reducing the rejection error from `1 / 4` to `5 / 32`. -/
theorem amplifiedTwoBit34_acceptProb (c : StreamCode) :
    (efTape streamCodeApp).Entails
      (reindexPred (tapeSplitK 3)
        (fun c' ↦ (thresholdPred streamCodeApp ({.bit 1} : Set StreamCode) .twoBit34 3 2 c' :
          OmegaR (Fin 3 → StreamTape))))
      amplifiedTwoBit34 (crispPost ({.bit 1} : Set StreamCode)) ∧
    ((oneShotAcceptProb fairStreamMeasure streamCodeApp ({.bit 1} : Set StreamCode)
        .twoBit34 c : unitInterval) : ℝ) = 3 / 4 ∧
    (27 / 32 : ℝ) ≤
      ((oneShotAcceptProb fairStreamMeasure streamCodeApp ({.bit 1} : Set StreamCode)
          amplifiedTwoBit34 c : unitInterval) : ℝ) ∧
    ((oneShotAcceptProb fairStreamMeasure streamCodeApp ({.bit 1} : Set StreamCode)
        amplifiedTwoBit34 c : unitInterval) : ℝ) = 27 / 32 ∧
    ((oneShotAcceptProb fairStreamMeasure streamCodeApp ({.bit 1} : Set StreamCode)
        .twoBit34 c : unitInterval) : ℝ) <
      ((oneShotAcceptProb fairStreamMeasure streamCodeApp ({.bit 1} : Set StreamCode)
          amplifiedTwoBit34 c : unitInterval) : ℝ) := by
  have hent3 := entails_efTape_streamCode_maj .twoBit34 3 2
  have htr3 := realizesTapeMap_tapeSplitK_streamCode 3
  have hent1 := entails_efTape_reindex_thresholdPred_crispPost htr3 hent3
  have hp := coe_oneShotAcceptProb_twoBit34 c
  have hmaj_bound :
      (27 / 32 : ℝ) ≤
        ((oneShotAcceptProb fairStreamMeasure streamCodeApp ({.bit 1} : Set StreamCode)
            amplifiedTwoBit34 c : unitInterval) : ℝ) := by
    have hstep := (majorityThree_amplification_streamTape htr3 hent3 c).1
    change 3 * _ ^ 2 - 2 * _ ^ 3 ≤
      ((oneShotAcceptProb fairStreamMeasure streamCodeApp ({.bit 1} : Set StreamCode)
          amplifiedTwoBit34 c : unitInterval) : ℝ) at hstep
    rw [hp] at hstep
    linarith [show 3 * (3 / 4 : ℝ) ^ 2 - 2 * (3 / 4 : ℝ) ^ 3 = 27 / 32 by norm_num]
  have hmaj_eq :
      ((oneShotAcceptProb fairStreamMeasure streamCodeApp ({.bit 1} : Set StreamCode)
          amplifiedTwoBit34 c : unitInterval) : ℝ) = 27 / 32 := by
    have hmod :
        tapeModalityMeas (streamCodeApp amplifiedTwoBit34 c)
            (crispPostMeas ({.bit 1} : Set StreamCode)) =
          reindexOmegaMeas (tapeSplitK 3) (measurable_tapeSplitK 3)
            (thresholdPred streamCodeApp ({.bit 1} : Set StreamCode) .twoBit34 3 2 c) := by
      ext r
      have hiff := streamCodeAppK_maj_eq_bit_one_iff .twoBit34 3 2 c (tapeSplitK 3 r)
      have happ :
          streamCodeApp amplifiedTwoBit34 c r =
            streamCodeAppK 3 (.maj .twoBit34 3 2) c (tapeSplitK 3 r) := by
        simp [amplifiedTwoBit34, streamCodeApp_apply, streamCodeAppK_apply]
      change (tapeModality (streamCodeApp amplifiedTwoBit34 c)
          (crispPost ({.bit 1} : Set StreamCode)) r : ℝ) =
        (thresholdPred streamCodeApp ({.bit 1} : Set StreamCode) .twoBit34 3 2 c
          (tapeSplitK 3 r) : ℝ)
      rw [tapeModality_crispPost_apply, thresholdPred_apply]
      simp only [Set.mem_singleton_iff, exists_eq_left, happ]
      by_cases hle :
          2 ≤ acceptCount streamCodeApp ({.bit 1} : Set StreamCode) .twoBit34 c (tapeSplitK 3 r)
      · rw [ite_eq_left (hiff.mpr hle), crispIndicator_of_mem hle]
      · rw [ite_eq_right (mt hiff.mp hle), crispIndicator_of_notMem hle]
    rw [oneShotAcceptProb_def, hmod, expectExtract_reindex_thresholdPred_tapeSplitK,
      coe_expectExtract_thresholdPred_three_two, hp]
    norm_num
  exact ⟨hent1, hp, hmaj_bound, hmaj_eq, by linarith⟩

end Papers.arxiv_2605_07259

end
