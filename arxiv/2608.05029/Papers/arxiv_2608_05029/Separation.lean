module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyu Li, Andi Han, Dai Shi, Jiaojiao
   Jiang, Junbin Gao, "On Computational Hardness of Mistake-Bounded Language Generation: A
   Random-Oracle Query Separation", arXiv:2608.05029, https://arxiv.org/abs/2608.05029. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Crypto.Negligible
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2608_05029.Unpredictability

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Finset.Card
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Information-Theoretic Easiness, Computational Hardness, and Main Separation (`arXiv:2608.05029`)

This module formalizes Section 3 (`lem:easy`, `lem:hard`, `prop:perseed-exp`, `thm:as-exp`, and
`thm:main`) of `arXiv:2608.05029`:

- `zeroMistakeStrategy` and `zero_mistakes_on_agreementEvent` / `almost_sure_zero_mistake_unbounded`
  (`lem:easy`).
- `canonical_finite_horizon_joint_bound`: the window-agnostic dense-band reduction to `(S3)` over
  canonical enumerations.
- `hard_canonical_joint_bound` and `hard_canonical_joint_bound_negligible` (`lem:hard`).
- `perseed_exp_canonical_bound` (`prop:perseed-exp`).
- `almost_sure_exponential_hardness` (`thm:as-exp`).
- `main_separation` (`thm:main`).
-/

public section

namespace Papers.arxiv_2608_05029

open MeasureTheory ProbabilityTheory Cslib Cslib.Probability Cslib.Crypto
open Turing Turing.MultiTapeTM
open scoped NNReal ENNReal Topology

/-! ### Unbounded zero-mistake generation (`lem:easy`, `alg:zero-mistake`) -/

/-- Length-`len` seeds whose oracle language contains every string in `hist`. -/
@[expose] noncomputable def consistentSeeds (H : Oracle) (len : ℕ+)
    (hist : List (List Bool)) : Finset (Cslib.BitString len) :=
  let := Classical.propDecidable
  Finset.univ.filter fun b => ∀ x ∈ hist, x ∈ langOf H len b

theorem mem_consistentSeeds_iff {H : Oracle} {len : ℕ+} {hist : List (List Bool)}
    {b : Cslib.BitString len} :
    b ∈ consistentSeeds H len hist ↔ ∀ x ∈ hist, x ∈ langOf H len b := by
  classical
  simp [consistentSeeds]

/-- Explicit computationally unbounded strategy (`alg:zero-mistake`, `lem:easy`): given oracle
access to `H`, length `len`, and valid history `hist`, find a positive index whose graph value
agrees across all length-`len` seeds consistent with `hist` and does not appear in `hist`. -/
@[expose] noncomputable def zeroMistakeStrategy (H : Oracle) (len : ℕ+)
    (hist : List (List Bool)) : List Bool :=
  let := Classical.propDecidable
  let B := consistentSeeds H len hist
  if hB : B.Nonempty then
    let b₀ := hB.choose
    if hex : ∃ j : ℕ+, j ∈ agreementIndices H len B ∧ pointOf H len b₀ j ∉ hist then
      pointOf H len b₀ hex.choose
    else []
  else []

/-- On `agreementEvent`, `zeroMistakeStrategy` makes zero mistakes at every round on every target
`langOf H len b` under every complete distinct enumeration `σ` (`lem:easy`). -/
theorem zero_mistakes_on_agreementEvent {H : Oracle} (hH : H ∈ agreementEvent) (len : ℕ+)
    (b : Cslib.BitString len) {σ : ℕ+ → List Bool}
    (hσ : CompleteDistinctEnum (langOf H len b) σ) (t : ℕ) :
    mistakeIndicator (langOf H len b) σ t (zeroMistakeStrategy H len (history σ t)) = 0 := by
  have hbMem : b ∈ consistentSeeds H len (history σ t) := by
    rw [mem_consistentSeeds_iff]
    intro x hx
    rw [mem_history_iff] at hx
    rcases hx with ⟨k, _, rfl⟩
    rw [← hσ.2]
    exact Set.mem_range_self _
  unfold zeroMistakeStrategy
  dsimp only
  split
  case isTrue hB =>
    split
    case isTrue hex =>
      have hspec := hex.choose_spec
      have hOracleEq : H ⟨len, hB.choose, hex.choose⟩ = H ⟨len, b, hex.choose⟩ :=
        hspec.1 hB.choose hB.choose_spec b hbMem
      have hptEq : pointOf H len hB.choose hex.choose = pointOf H len b hex.choose :=
        congrArg (fun v => encodeTaggedPoint ⟨len, hex.choose, v⟩) hOracleEq
      have hinL : pointOf H len hB.choose hex.choose ∈ langOf H len b := by
        rw [hptEq]
        exact ⟨hex.choose, rfl⟩
      have hnotRev : pointOf H len hB.choose hex.choose ∉ revealedSet σ t := by
        rw [← mem_history_iff_mem_revealedSet]
        exact hspec.2
      exact mistakeIndicator_of_mem ⟨hinL, hnotRev⟩
    case isFalse hex =>
      exfalso
      have hagrInf : (agreementIndices H len (consistentSeeds H len (history σ t))).Infinite :=
        Set.mem_iInter.mp (Set.mem_iInter.mp (Set.mem_iInter.mp hH len) _) hB
      have himgInf : (pointOf H len hB.choose ''
          agreementIndices H len (consistentSeeds H len (history σ t))).Infinite :=
        hagrInf.image (pointOf_injective H len hB.choose).injOn
      have hdiffInf : (pointOf H len hB.choose ''
          agreementIndices H len (consistentSeeds H len (history σ t)) \
            { x : List Bool | x ∈ history σ t }).Infinite :=
        himgInf.sdiff (history σ t).finite_toSet
      obtain ⟨y, ⟨j, hjAgr, hjEq⟩, hyNotHist⟩ := hdiffInf.nonempty
      exact hex ⟨j, hjAgr, hjEq ▸ hyNotHist⟩
  case isFalse hB =>
    exact False.elim (hB ⟨b, hbMem⟩)

/-- On `agreementEvent`, `zeroMistakeStrategy` incurs zero cumulative mistakes (`mistakesTotal = 0`)
on every target under every complete distinct enumeration (`lem:easy`). -/
theorem zero_total_mistakes_on_agreementEvent {H : Oracle} (hH : H ∈ agreementEvent) (len : ℕ+)
    (b : Cslib.BitString len) {σ : ℕ+ → List Bool}
    (hσ : CompleteDistinctEnum (langOf H len b) σ) :
    mistakesTotal (langOf H len b) σ (fun t => zeroMistakeStrategy H len (history σ t)) = 0 := by
  refine finite_burn_in_mistakesTotal (K := 0) fun t => ?_
  simpa using zero_mistakes_on_agreementEvent hH len b hσ t

/-- Almost surely over `H`, there exists an unbounded strategy making zero total mistakes on
every target `langOf H len b` under every complete distinct enumeration (`lem:easy`). -/
theorem almost_sure_zero_mistake_unbounded :
    oracleMeasure { H : Oracle |
      ∃ strat : ℕ+ → List (List Bool) → List Bool,
        ∀ (len : ℕ+) (b : Cslib.BitString len) (σ : ℕ+ → List Bool),
          CompleteDistinctEnum (langOf H len b) σ →
            mistakesTotal (langOf H len b) σ (fun t => strat len (history σ t)) = 0 } = 1 := by
  have hsub : agreementEvent ⊆ { H : Oracle |
      ∃ strat : ℕ+ → List (List Bool) → List Bool,
        ∀ (len : ℕ+) (b : Cslib.BitString len) (σ : ℕ+ → List Bool),
          CompleteDistinctEnum (langOf H len b) σ →
            mistakesTotal (langOf H len b) σ (fun t => strat len (history σ t)) = 0 } :=
    fun H hH => ⟨zeroMistakeStrategy H, fun len b _ hσ =>
      zero_total_mistakes_on_agreementEvent hH len b hσ⟩
  exact le_antisymm prob_le_one (oracleMeasure_agreementEvent_eq_one ▸ measure_mono hsub)

/-! ### Canonical prefix predictor and window-agnostic reduction (`lem:hard`, `prop:perseed-exp`) -/

/-- Embedding `k ↦ k + 1` into `ℕ+`. -/
@[expose] def succPNat : ℕ ↪ ℕ+ :=
  ⟨fun k => ⟨k + 1, Nat.succ_pos k⟩, fun _ _ h => Nat.succ.inj (Subtype.mk.inj h)⟩

@[simp]
theorem succPNat_val (k : ℕ) : (succPNat k).val = k + 1 := rfl

/-- Canonical index prefix set `{1, ..., t}` (`∅` at `t = 0`). -/
@[expose] def prefixSet (t : ℕ) : Finset ℕ+ :=
  (Finset.range t).map succPNat

theorem mem_prefixSet_iff (t : ℕ) (j : ℕ+) : j ∈ prefixSet t ↔ j.val ≤ t := by
  simp only [prefixSet, Finset.mem_map, Finset.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩
    simp only [succPNat_val]
    omega
  · intro hj
    refine ⟨j.val - 1, by have := j.pos; omega, PNat.eq ?_⟩
    simp only [succPNat_val]
    have := j.pos
    omega

/-- Reconstruct the canonical prefix history `[E(b, 1), ..., E(b, t)]` from planted samples
`(i, H(b, i))` on `prefixSet t`. -/
@[expose] def histOfSamples (len : ℕ+) (t : ℕ)
    (s : (i : prefixSet t) → Cslib.BitString len) : List (List Bool) :=
  List.ofFn fun k : Fin t =>
    encodeTaggedPoint ⟨len, ⟨k.val + 1, Nat.succ_pos k.val⟩,
      s ⟨⟨k.val + 1, Nat.succ_pos k.val⟩,
        (mem_prefixSet_iff t ⟨k.val + 1, Nat.succ_pos k.val⟩).mpr (by dsimp; exact k.isLt)⟩⟩

@[simp]
theorem histOfSamples_oracle (H : Oracle) (len : ℕ+) (b : Cslib.BitString len) (t : ℕ) :
    histOfSamples len t (fun i => H ⟨len, b, i.1⟩) = history (canonicalEnum H len b) t := by
  unfold histOfSamples
  refine List.ext_getElem (by simp [length_history]) fun k hk₁ hk₂ => ?_
  simp only [List.length_ofFn] at hk₁
  rw [getElem_history _ _ _ hk₁, canonicalEnum_eq_pointOf]
  simp only [List.getElem_ofFn]
  exact (pointOf_eq_encodeTaggedPoint H len b ⟨k + 1, Nat.succ_pos k⟩).symm

/-- Canonical predictor `A` stopped at round `t` for the `(S3)` game on `Q = prefixSet t`. -/
@[expose] noncomputable def canonPredictor (G : UniformOracleGenerator) (coins : CoinTape)
    (len : ℕ+) (T t : ℕ) (s : (i : prefixSet t) → Cslib.BitString len) :
    Cslib.OracleComp TaggedOracleSpec (List Bool) :=
  interactiveToOracleComp G coins len (histOfSamples len t s) T

/-- Measurability of canonical history equality on any measurable product. -/
theorem measurableSet_canonical_history {α : Type*} [MeasurableSpace α] (len : ℕ+)
    (hFun : α → Oracle) (bFun : α → Cslib.BitString len)
    (hh : Measurable hFun) (hb : Measurable bFun) (t : ℕ) (hist : List (List Bool)) :
    MeasurableSet { a : α | history (canonicalEnum (hFun a) len (bFun a)) t = hist } := by
  classical
  by_cases hlen : hist.length = t
  · have heq : { a : α | history (canonicalEnum (hFun a) len (bFun a)) t = hist } =
        ⋃ b₀ : Cslib.BitString len,
          { a : α | bFun a = b₀ } ∩
          ⋂ k : Fin t,
            { a : α | pointOf (hFun a) len b₀ ⟨k.val + 1, Nat.succ_pos k.val⟩ =
              hist[k.val]'(hlen ▸ k.isLt) } := by
      ext a
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter]
      constructor
      · intro hhist
        refine ⟨bFun a, rfl, fun k => ?_⟩
        have hget := congrArg (fun ll : List (List Bool) => ll[k.val]?) hhist
        simpa [canonicalEnum_eq_pointOf, k.isLt, hlen] using hget
      · rintro ⟨b₀, hbEq, hk⟩
        rw [hbEq]
        refine List.ext_getElem (by simp [length_history, hlen]) fun m hm₁ hm₂ => ?_
        rw [length_history] at hm₁
        rw [getElem_history _ _ _ hm₁, canonicalEnum_eq_pointOf]
        simpa using hk ⟨m, hm₁⟩
    rw [heq]
    refine MeasurableSet.iUnion fun b₀ => MeasurableSet.inter ?_ ?_
    · exact (measurableSet_singleton b₀).preimage hb
    · refine MeasurableSet.iInter fun k => ?_
      let w0 := hist[k.val]'(hlen ▸ k.isLt)
      let S : Set (Cslib.BitString len) :=
        { z | encodeTaggedPoint ⟨len, ⟨k.val + 1, Nat.succ_pos k.val⟩, z⟩ = w0 }
      have hpre : { a : α | pointOf (hFun a) len b₀ ⟨k.val + 1, Nat.succ_pos k.val⟩ = w0 } =
          (fun a => hFun a ⟨len, b₀, ⟨k.val + 1, Nat.succ_pos k.val⟩⟩) ⁻¹' S := rfl
      rw [hpre]
      exact (MeasurableSet.of_discrete).preimage ((measurable_pi_apply _).comp hh)
  · have heq : { a : α | history (canonicalEnum (hFun a) len (bFun a)) t = hist } = ∅ := by
      ext a
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro h
      exact hlen ((congrArg List.length h).symm.trans (length_history _ t))
    rw [heq]
    exact MeasurableSet.empty

/-- Measurability of canonical fresh target membership `w ∈ L_b \ revealedSet σ_b t`. -/
theorem measurableSet_canonical_diff {α : Type*} [MeasurableSpace α] (len : ℕ+)
    (hFun : α → Oracle) (bFun : α → Cslib.BitString len)
    (hh : Measurable hFun) (hb : Measurable bFun) (t : ℕ) (w : List Bool) :
    MeasurableSet { a : α |
      w ∈ langOf (hFun a) len (bFun a) \ revealedSet (canonicalEnum (hFun a) len (bFun a)) t } := by
  classical
  cases hdec : decodeTaggedPoint? w with
  | none =>
    have heq : { a : α | w ∈ langOf (hFun a) len (bFun a) \
        revealedSet (canonicalEnum (hFun a) len (bFun a)) t } = ∅ := by
      ext a
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, Set.mem_sdiff]
      rintro ⟨⟨j, hj⟩, _⟩
      have hbad := (decodeTaggedPoint?_eq_none_iff w).mp hdec ⟨len, j, hFun a ⟨len, bFun a, j⟩⟩
      exact hbad hj
    rw [heq]
    exact MeasurableSet.empty
  | some p =>
    by_cases hcond : p.len = len ∧ t < p.idx.val
    · rcases hcond with ⟨hlen, hgt⟩
      rcases p with ⟨l, j, v⟩
      dsimp only at hlen hgt
      subst hlen
      have henc : encodeTaggedPoint ⟨l, j, v⟩ = w := (decodeTaggedPoint?_eq_some_iff w _).mp hdec
      have heq : { a : α | w ∈ langOf (hFun a) l (bFun a) \
            revealedSet (canonicalEnum (hFun a) l (bFun a)) t } =
          ⋃ b₀ : Cslib.BitString l,
            { a : α | bFun a = b₀ } ∩ { a : α | hFun a ⟨l, b₀, j⟩ = v } := by
        ext a
        simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_iUnion, Set.mem_inter_iff]
        constructor
        · rintro ⟨⟨j', hj'⟩, _⟩
          have hpt := encodeTaggedPoint_injective (hj'.trans henc.symm)
          have hjEq : j' = j := (TaggedPoint.mk.inj hpt).2.1
          subst hjEq
          exact ⟨bFun a, rfl, eq_of_heq (TaggedPoint.mk.inj hpt).2.2⟩
        · rintro ⟨b₀, hbEq, hv⟩
          rw [hbEq]
          refine ⟨⟨j, ?_⟩, ?_⟩
          · rw [pointOf_eq_encodeTaggedPoint, hv, henc]
          · rintro ⟨k, hk, hkeq⟩
            have hpt := encodeTaggedPoint_injective (hkeq.trans henc.symm)
            have hkEq : k = j := (TaggedPoint.mk.inj hpt).2.1
            subst hkEq
            omega
      rw [heq]
      refine MeasurableSet.iUnion fun b₀ => MeasurableSet.inter ?_ ?_
      · exact (measurableSet_singleton b₀).preimage hb
      · exact (measurableSet_singleton v).preimage ((measurable_pi_apply _).comp hh)
    · have heq : { a : α | w ∈ langOf (hFun a) len (bFun a) \
          revealedSet (canonicalEnum (hFun a) len (bFun a)) t } = ∅ := by
        ext a
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, Set.mem_sdiff]
        rintro ⟨⟨j, hj⟩, hnot⟩
        have hsome : decodeTaggedPoint? w = some ⟨len, j, hFun a ⟨len, bFun a, j⟩⟩ :=
          (decodeTaggedPoint?_eq_some_iff w _).mpr hj
        rw [hsome] at hdec
        cases hdec
        dsimp only at hcond
        have hle : j.val ≤ t := Nat.le_of_not_lt fun hlt => hcond ⟨rfl, hlt⟩
        exact hnot ⟨j, hle, hj⟩
      rw [heq]
      exact MeasurableSet.empty

/-- Measurability of the single-round non-mistake event `{ a | mistakeIndicator ... t ... = 0 }`
along arbitrary measurable `(hFun, cFun, bFun)`. -/
theorem measurableSet_canonical_nonMistake {α : Type*} [MeasurableSpace α]
    (G : UniformOracleGenerator) (len : ℕ+) (hFun : α → Oracle) (cFun : α → CoinTape)
    (bFun : α → Cslib.BitString len) (hh : Measurable hFun) (hc : Measurable cFun)
    (hb : Measurable bFun) (t : ℕ) :
    MeasurableSet { a : α |
      mistakeIndicator (langOf (hFun a) len (bFun a))
        (canonicalEnum (hFun a) len (bFun a)) t
        (generatorOutputs G (hFun a) (cFun a) len
          (canonicalEnum (hFun a) len (bFun a)) t) = 0 } := by
  classical
  have heq : { a : α |
      mistakeIndicator (langOf (hFun a) len (bFun a))
        (canonicalEnum (hFun a) len (bFun a)) t
        (generatorOutputs G (hFun a) (cFun a) len
          (canonicalEnum (hFun a) len (bFun a)) t) = 0 } =
      ⋃ w : List Bool,
        { a : α | generatorOutputs G (hFun a) (cFun a) len
          (canonicalEnum (hFun a) len (bFun a)) t = w } ∩
        { a : α | w ∈ langOf (hFun a) len (bFun a) \
          revealedSet (canonicalEnum (hFun a) len (bFun a)) t } := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff,
      mistakeIndicator_eq_zero_iff]
    constructor
    · intro hmem
      exact ⟨_, rfl, hmem⟩
    · rintro ⟨w, hwa, hmem⟩
      rwa [hwa]
  rw [heq]
  refine MeasurableSet.iUnion fun w => MeasurableSet.inter ?_ ?_
  · exact measurableSet_interactiveOutput_comp_eq G.desc len hFun cFun
      (fun a => history (canonicalEnum (hFun a) len (bFun a)) t) hh hc
      (measurableSet_canonical_history len hFun bFun hh hb t) w
  · exact measurableSet_canonical_diff len hFun bFun hh hb t w

/-- Measurability of `expectedMistakesLT G H len (langOf H len b) (canonicalEnum H len b) W` in
`p : Cslib.BitString len × Oracle`. -/
theorem measurable_canonical_expectedMistakesLT (G : UniformOracleGenerator) (len : ℕ+)
    (W : ℕ) :
    Measurable (fun p : Cslib.BitString len × Oracle =>
      expectedMistakesLT G p.2 len (langOf p.2 len p.1) (canonicalEnum p.2 len p.1) W) := by
  let hFun : (Cslib.BitString len × Oracle) × CoinTape → Oracle := fun q => q.1.2
  let cFun : (Cslib.BitString len × Oracle) × CoinTape → CoinTape := fun q => q.2
  let bFun : (Cslib.BitString len × Oracle) × CoinTape → Cslib.BitString len := fun q => q.1.1
  have hh : Measurable hFun := measurable_snd.comp measurable_fst
  have hc : Measurable cFun := measurable_snd
  have hb : Measurable bFun := measurable_fst.comp measurable_fst
  have hhist : ∀ t hist,
      MeasurableSet { q : (Cslib.BitString len × Oracle) × CoinTape |
        history (canonicalEnum (hFun q) len (bFun q)) t = hist } :=
    measurableSet_canonical_history len hFun bFun hh hb
  have hdiff : ∀ t w,
      MeasurableSet { q : (Cslib.BitString len × Oracle) × CoinTape |
        w ∈ langOf (hFun q) len (bFun q) \
          revealedSet (canonicalEnum (hFun q) len (bFun q)) t } :=
    measurableSet_canonical_diff len hFun bFun hh hb
  have hmProd : Measurable (fun q : (Cslib.BitString len × Oracle) × CoinTape =>
      (mistakesLT (langOf (hFun q) len (bFun q)) (canonicalEnum (hFun q) len (bFun q))
        (fun t => interactiveOutput G.desc (hFun q) (cFun q) len
          (history (canonicalEnum (hFun q) len (bFun q)) t)) W : ℝ)) :=
    measurable_mistakesLT_comp G.desc len hFun cFun
      (fun q => langOf (hFun q) len (bFun q)) (fun q => canonicalEnum (hFun q) len (bFun q))
      hh hc hhist hdiff W
  exact (hmProd.stronglyMeasurable.integral_prod_right').measurable

private abbrev canonicalGoodSet (G : UniformOracleGenerator) (len : ℕ+) (t : ℕ) :
    Set (CoinTape × Cslib.BitString len × Oracle) :=
  { a | mistakeIndicator (langOf a.2.2 len a.2.1) (canonicalEnum a.2.2 len a.2.1) t
    (generatorOutputs G a.2.2 a.1 len (canonicalEnum a.2.2 len a.2.1) t) = 0 }

private theorem measurableSet_canonicalGoodSet (G : UniformOracleGenerator) (len : ℕ+) (t : ℕ) :
    MeasurableSet (canonicalGoodSet G len t) := by
  let hFun : CoinTape × Cslib.BitString len × Oracle → Oracle := fun a => a.2.2
  let cFun : CoinTape × Cslib.BitString len × Oracle → CoinTape := fun a => a.1
  let bFun : CoinTape × Cslib.BitString len × Oracle → Cslib.BitString len := fun a => a.2.1
  have hh : Measurable hFun := measurable_snd.comp measurable_snd
  have hc : Measurable cFun := measurable_fst
  have hb : Measurable bFun := measurable_fst.comp measurable_snd
  exact measurableSet_canonical_nonMistake G len hFun cFun bFun hh hc hb t

private theorem ennreal_bound_ne_top (T n : ℕ) :
    ((T : ENNReal) + 1) * (2 : ENNReal)⁻¹ ^ n ≠ ⊤ :=
  ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top _, ENNReal.one_ne_top⟩)
    (ENNReal.pow_ne_top (by simp))

private theorem canonicalGoodSet_bound (G : UniformOracleGenerator) (len : ℕ+) {W T t : ℕ}
    (ht : t < W)
    (hT : ∀ (H' : Oracle) (coins : CoinTape) (hist : List (List Bool)),
      IsValidHistory len hist → hist.length < W →
        interactiveCumulRawQueries G.desc H' coins len hist.reverse ≤ T) :
    (coinMeasure.prod ((uniformBitStringMeasure len).prod oracleMeasure))
        (canonicalGoodSet G len t) ≤
      ((T : ENNReal) + 1) * (2 : ENNReal)⁻¹ ^ (len : ℕ) := by
  let A : CoinTape → ((i : prefixSet t) → Cslib.BitString len) →
      Cslib.OracleComp TaggedOracleSpec (List Bool) :=
    fun coins s => canonPredictor G coins len T t s
  have hEqSet : canonicalGoodSet G len t = { a : CoinTape × Cslib.BitString len × Oracle |
      ∃ j : ℕ+, j ∉ prefixSet t ∧
        evalOracleComp a.2.2 (A a.1 (fun i => a.2.2 ⟨len, a.2.1, i.1⟩)) =
          pointOf a.2.2 len a.2.1 j } := by
    ext ⟨coins, b, H⟩
    simp only [canonicalGoodSet, Set.mem_ofPred_eq, A, canonPredictor, histOfSamples_oracle]
    have hvalid : IsValidHistory len (history (canonicalEnum H len b) t) :=
      isValidHistory_of_enum (canonicalEnum_completeDistinct H len b) t
    have heval := evalOracleComp_interactiveToOracleComp coins hvalid
      (fun H' => hT H' coins _ hvalid (by simp [ht])) H
    change mistakeIndicator (langOf H len b) (canonicalEnum H len b) t
        (generatorOutputs G H coins len (canonicalEnum H len b) t) = 0 ↔
      ∃ j : ℕ+, j ∉ prefixSet t ∧
        evalOracleComp H (interactiveToOracleComp G coins len
          (history (canonicalEnum H len b) t) T) = pointOf H len b j
    rw [heval]
    change mistakeIndicator (langOf H len b) (canonicalEnum H len b) t
        (generatorOutputs G H coins len (canonicalEnum H len b) t) = 0 ↔
      ∃ j : ℕ+, j ∉ prefixSet t ∧
        generatorOutputs G H coins len (canonicalEnum H len b) t = pointOf H len b j
    rw [mistakeIndicator_eq_zero_iff]
    constructor
    · rintro ⟨⟨j, hj⟩, hnot⟩
      refine ⟨j, ?_, hj.symm⟩
      rw [mem_prefixSet_iff]
      intro hle
      exact hnot ⟨j, hle, hj⟩
    · rintro ⟨j, hjnot, hjEq⟩
      refine ⟨⟨j, hjEq.symm⟩, ?_⟩
      rintro ⟨k, hkle, hkEq⟩
      have hinj := pointOf_injective H len b (hkEq.trans hjEq)
      subst hinj
      exact hjnot ((mem_prefixSet_iff t k).mpr hkle)
  have hmSucc := measurableSet_canonicalGoodSet G len t
  rw [hEqSet] at hmSucc ⊢
  exact s3_fresh_point_unpredictability coinMeasure len (prefixSet t) T A
    (fun coins s => isQueryBounded_interactiveToOracleComp G coins len _ T) hmSucc

private theorem canonical_slice_identity (G : UniformOracleGenerator) (len : ℕ+) (W : ℕ)
    (p : Cslib.BitString len × Oracle) :
    (∑ t ∈ Finset.range W,
      (coinMeasure { coins : CoinTape | (coins, p) ∈ canonicalGoodSet G len t }).toReal) +
    expectedMistakesLT G p.2 len (langOf p.2 len p.1) (canonicalEnum p.2 len p.1) W =
    (W : ℝ) := by
  let z (t : ℕ) (coins : CoinTape) : ℝ :=
    if mistakeIndicator (langOf p.2 len p.1) (canonicalEnum p.2 len p.1) t
        (generatorOutputs G p.2 coins len (canonicalEnum p.2 len p.1) t) = 0
    then 1 else 0
  have hz_meas : ∀ t, Measurable (z t) := fun t => by
    have hms : MeasurableSet { coins : CoinTape | (coins, p) ∈ canonicalGoodSet G len t } :=
      (measurableSet_canonicalGoodSet G len t).preimage measurable_prodMk_right
    exact Measurable.ite hms measurable_const measurable_const
  have hz_int : ∀ t, Integrable (z t) coinMeasure := fun t =>
    Integrable.of_mem_Icc 0 1 (hz_meas t).aemeasurable
      (ae_of_all _ fun coins => by dsimp only [z]; split_ifs <;> norm_num)
  have hptwise : ∀ coins : CoinTape,
      (∑ t ∈ Finset.range W, z t coins) +
        (mistakesLT (langOf p.2 len p.1) (canonicalEnum p.2 len p.1)
          (generatorOutputs G p.2 coins len (canonicalEnum p.2 len p.1)) W : ℝ) =
      (W : ℝ) := by
    intro coins
    rw [mistakesLT_eq_sum]
    push_cast
    rw [← Finset.sum_add_distrib]
    have hterm : ∀ t ∈ Finset.range W,
        z t coins + (mistakeIndicator (langOf p.2 len p.1) (canonicalEnum p.2 len p.1) t
          (generatorOutputs G p.2 coins len (canonicalEnum p.2 len p.1) t) : ℝ) = 1 := by
      intro t _
      by_cases hmem : generatorOutputs G p.2 coins len (canonicalEnum p.2 len p.1) t ∈
          langOf p.2 len p.1 \ revealedSet (canonicalEnum p.2 len p.1) t <;>
        simp [z, hmem]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have hm_int : Integrable (fun coins : CoinTape =>
      (mistakesLT (langOf p.2 len p.1) (canonicalEnum p.2 len p.1)
        (generatorOutputs G p.2 coins len (canonicalEnum p.2 len p.1)) W : ℝ)) coinMeasure := by
    refine Integrable.of_mem_Icc 0 W ?_ (ae_of_all _ fun coins => ⟨by positivity, ?_⟩)
    · exact (measurable_mistakesLT_comp G.desc len (fun _ => p.2) id
        (fun _ => langOf p.2 len p.1) (fun _ => canonicalEnum p.2 len p.1)
        measurable_const measurable_id
        (measurableSet_canonical_history len _ _ measurable_const measurable_const)
        (measurableSet_canonical_diff len _ _ measurable_const measurable_const) W).aemeasurable
    · exact_mod_cast mistakesLT_le _ _ _ W
  have hz_term : ∀ t,
      (coinMeasure { coins : CoinTape | (coins, p) ∈ canonicalGoodSet G len t }).toReal =
      ∫ coins, z t coins ∂coinMeasure := by
    intro t
    have hms : MeasurableSet { coins : CoinTape | (coins, p) ∈ canonicalGoodSet G len t } :=
      (measurableSet_canonicalGoodSet G len t).preimage measurable_prodMk_right
    have hind : z t = { coins : CoinTape |
        (coins, p) ∈ canonicalGoodSet G len t }.indicator 1 := by
      ext coins
      rw [Set.indicator_apply]
      by_cases hmem : mistakeIndicator (langOf p.2 len p.1) (canonicalEnum p.2 len p.1) t
          (generatorOutputs G p.2 coins len (canonicalEnum p.2 len p.1) t) = 0 <;>
        simp only [z, canonicalGoodSet, Set.mem_ofPred_eq, Pi.one_apply, hmem, ↓reduceIte]
    rw [hind, integral_indicator_one hms, Measure.real]
  simp_rw [hz_term]
  rw [← integral_finsetSum (Finset.range W) (fun t _ => hz_int t)]
  rw [expectedMistakesLT_eq]
  rw [← integral_add (integrable_finsetSum _ fun t _ => hz_int t) hm_int]
  simp_rw [hptwise]
  simp

/-- **Window-agnostic joint seed-oracle bound** (`lem:hard` Step 2-3, `prop:perseed-exp`):
given any `m < W` and uniform cumulative query cap `T` through horizon `< W`,
`P_{b,H}[ E_G[mist_{<W}] ≤ m ] ≤ (W / (W - m)) * (T + 1) * 2^{-λ}`. -/
theorem canonical_finite_horizon_joint_bound (G : UniformOracleGenerator) (len : ℕ+)
    {m W T : ℕ} (hmW : m < W)
    (hT : ∀ (H' : Oracle) (coins : CoinTape) (hist : List (List Bool)),
      IsValidHistory len hist → hist.length < W →
        interactiveCumulRawQueries G.desc H' coins len hist.reverse ≤ T) :
    ((uniformBitStringMeasure len).prod oracleMeasure)
      { p : Cslib.BitString len × Oracle |
        expectedMistakesLT G p.2 len (langOf p.2 len p.1) (canonicalEnum p.2 len p.1) W ≤
          (m : ℝ) } ≤
      ((W : ENNReal) / ((W - m : ℕ) : ENNReal)) *
        (((T : ENNReal) + 1) * (2 : ENNReal)⁻¹ ^ (len : ℕ)) := by
  classical
  let μbH := (uniformBitStringMeasure len).prod oracleMeasure
  let B : Set (Cslib.BitString len × Oracle) :=
    { p | expectedMistakesLT G p.2 len (langOf p.2 len p.1) (canonicalEnum p.2 len p.1) W ≤
      (m : ℝ) }
  have hB_meas : MeasurableSet B :=
    measurableSet_le (measurable_canonical_expectedMistakesLT G len W) measurable_const
  have hGood_real : ∀ t ∈ Finset.range W,
      ((coinMeasure.prod μbH) (canonicalGoodSet G len t)).toReal ≤
        ((T : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (len : ℕ) := by
    intro t ht
    have hb := canonicalGoodSet_bound G len (Finset.mem_range.mp ht) hT
    have htoReal := ENNReal.toReal_mono (ennreal_bound_ne_top T len.val) hb
    simpa [ENNReal.toReal_mul, ENNReal.toReal_add, ENNReal.toReal_pow] using htoReal
  have hsum_int : ∀ t ∈ Finset.range W,
      Integrable (fun p : Cslib.BitString len × Oracle =>
        (coinMeasure { coins : CoinTape | (coins, p) ∈ canonicalGoodSet G len t }).toReal) μbH := by
    intro t ht
    refine Integrable.of_mem_Icc 0 1 ?_ (ae_of_all _ fun p => ⟨ENNReal.toReal_nonneg, ?_⟩)
    · have hm_set : Measurable (fun p : Cslib.BitString len × Oracle =>
          coinMeasure { coins : CoinTape | (coins, p) ∈ canonicalGoodSet G len t }) :=
        measurable_measure_prodMk_left
          ((measurableSet_canonicalGoodSet G len t).preimage measurable_swap)
      exact hm_set.ennreal_toReal.aemeasurable
    · simpa using ENNReal.toReal_mono (by simp) (prob_le_one (μ := coinMeasure))
  have hLHS_le : ((W - m : ℕ) : ℝ) * (μbH B).toReal ≤
      ∑ t ∈ Finset.range W, ((coinMeasure.prod μbH) (canonicalGoodSet G len t)).toReal := by
    have hlow : ∀ p ∈ B,
        ((W - m : ℕ) : ℝ) ≤
        ∑ t ∈ Finset.range W,
          (coinMeasure { coins : CoinTape |
            (coins, p) ∈ canonicalGoodSet G len t }).toReal := by
      intro p hpB
      change expectedMistakesLT G p.2 len (langOf p.2 len p.1) (canonicalEnum p.2 len p.1) W ≤
        (m : ℝ) at hpB
      have hsub := canonical_slice_identity G len W p
      have hcast : ((W - m : ℕ) : ℝ) = (W : ℝ) - (m : ℝ) := Nat.cast_sub hmW.le
      linarith
    have hB_ind_int : Integrable (B.indicator fun _ => ((W - m : ℕ) : ℝ)) μbH :=
      (integrable_const ((W - m : ℕ) : ℝ)).indicator hB_meas
    have hsum_full_int : Integrable (fun p : Cslib.BitString len × Oracle =>
        ∑ t ∈ Finset.range W,
          (coinMeasure { coins : CoinTape |
            (coins, p) ∈ canonicalGoodSet G len t }).toReal) μbH :=
      integrable_finsetSum _ hsum_int
    have hint_le : ∫ p, B.indicator (fun _ => ((W - m : ℕ) : ℝ)) p ∂μbH ≤
        ∫ p, (∑ t ∈ Finset.range W,
          (coinMeasure { coins : CoinTape |
            (coins, p) ∈ canonicalGoodSet G len t }).toReal) ∂μbH := by
      refine integral_mono hB_ind_int hsum_full_int fun p => ?_
      by_cases hp : p ∈ B
      · simpa [hp] using hlow p hp
      · rw [Set.indicator_of_notMem hp]
        exact Finset.sum_nonneg fun t _ => ENNReal.toReal_nonneg
    have hLHS_eq : ∫ p, B.indicator (fun _ => ((W - m : ℕ) : ℝ)) p ∂μbH =
        ((W - m : ℕ) : ℝ) * (μbH B).toReal := by
      rw [integral_indicator hB_meas, setIntegral_const, smul_eq_mul, mul_comm]
      rfl
    have hRHS_eq : ∫ p, (∑ t ∈ Finset.range W,
          (coinMeasure { coins : CoinTape |
            (coins, p) ∈ canonicalGoodSet G len t }).toReal) ∂μbH =
        ∑ t ∈ Finset.range W, ((coinMeasure.prod μbH) (canonicalGoodSet G len t)).toReal := by
      rw [integral_finsetSum _ hsum_int]
      refine Finset.sum_congr rfl fun t _ => ?_
      have hswap : MeasurableSet (Prod.swap ⁻¹' canonicalGoodSet G len t) :=
        (measurableSet_canonicalGoodSet G len t).preimage measurable_swap
      have heqM : ((coinMeasure.prod μbH) (canonicalGoodSet G len t)).toReal =
          ((μbH.prod coinMeasure) (Prod.swap ⁻¹' canonicalGoodSet G len t)).toReal := by
        rw [← Measure.measurePreserving_swap.measure_preimage hswap.nullMeasurableSet]
        congr 2
      rw [heqM, Measure.prod_apply hswap]
      rw [← integral_toReal (measurable_measure_prodMk_left hswap).aemeasurable
        (ae_of_all _ fun p => lt_of_le_of_lt prob_le_one ENNReal.one_lt_top)]
      rfl
    linarith [hLHS_eq, hRHS_eq, hint_le]
  have hRHS_sum_bound :
      (∑ t ∈ Finset.range W, ((coinMeasure.prod μbH) (canonicalGoodSet G len t)).toReal) ≤
      (W : ℝ) * (((T : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (len : ℕ)) := by
    calc ∑ t ∈ Finset.range W, ((coinMeasure.prod μbH) (canonicalGoodSet G len t)).toReal
        ≤ ∑ _t ∈ Finset.range W, (((T : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (len : ℕ)) :=
          Finset.sum_le_sum hGood_real
      _ = (W : ℝ) * (((T : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (len : ℕ)) := by simp
  have hdenomPos : (0 : ℝ) < ((W - m : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_pos_of_lt hmW
  have hreal_bound : (μbH B).toReal ≤
      ((W : ℝ) / ((W - m : ℕ) : ℝ)) * (((T : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (len : ℕ)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hdenomPos, mul_comm]
    exact hLHS_le.trans hRHS_sum_bound
  have hBneTop : μbH B ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top prob_le_one
  rw [← ENNReal.ofReal_toReal hBneTop]
  have hofReal := ENNReal.ofReal_le_ofReal hreal_bound
  have hRHS_enn : ENNReal.ofReal
      (((W : ℝ) / ((W - m : ℕ) : ℝ)) * (((T : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (len : ℕ))) =
      ((W : ENNReal) / ((W - m : ℕ) : ENNReal)) *
        (((T : ENNReal) + 1) * (2 : ENNReal)⁻¹ ^ (len : ℕ)) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_div_of_pos hdenomPos,
      ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one,
      ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by norm_num),
      ENNReal.ofReal_ofNat]
  exact hofReal.trans_eq hRHS_enn

/-- Specialization of `canonical_finite_horizon_joint_bound` to `W = 2 * (m + 1)`:
`(W / (W - m)) ≤ 2`, yielding a bound of `2 * (T + 1) * 2^{-λ}`. -/
theorem canonical_doubled_window_joint_bound (G : UniformOracleGenerator) (len : ℕ+)
    (m T : ℕ)
    (hT : ∀ (H' : Oracle) (coins : CoinTape) (hist : List (List Bool)),
      IsValidHistory len hist → hist.length < 2 * (m + 1) →
        interactiveCumulRawQueries G.desc H' coins len hist.reverse ≤ T) :
    ((uniformBitStringMeasure len).prod oracleMeasure)
      { p : Cslib.BitString len × Oracle |
        expectedMistakesLT G p.2 len (langOf p.2 len p.1) (canonicalEnum p.2 len p.1)
          (2 * (m + 1)) ≤ (m : ℝ) } ≤
      2 * (((T : ENNReal) + 1) * (2 : ENNReal)⁻¹ ^ (len : ℕ)) := by
  have hmW : m < 2 * (m + 1) := by omega
  have hbase := canonical_finite_horizon_joint_bound G len hmW hT
  have hratio : ((2 * (m + 1) : ℕ) : ENNReal) / ((2 * (m + 1) - m : ℕ) : ENNReal) ≤ 2 := by
    have hnat : 2 * (m + 1) - m = m + 2 := by omega
    rw [hnat, ENNReal.div_le_iff_le_mul]
    · norm_cast
      omega
    · left; exact Nat.cast_ne_zero.mpr (by omega)
    · left; exact ENNReal.natCast_ne_top _
  exact hbase.trans (mul_le_mul_of_nonneg_right hratio (zero_le))

/-! ### Computational hardness (`lem:hard`) and exponential floor (`prop:perseed-exp`) -/

/-- **Computational hardness (`lem:hard`)**: for every uniform polynomial-query generator `G` and
polynomially bounded budget `p : ℕ → ℕ`, the joint seed-oracle probability of
`E_G[mist_{< W_p}(G, L_b, σ_b)] ≤ m_p` (`m_p = p λ`, `W_p = 2(m_p + 1)`) is `Negligible` in `λ`. -/
theorem hard_canonical_joint_bound (G : UniformOracleGenerator) (hG : IsPolyQueryGenerator G)
    (p : ℕ → ℕ) (hp : Cslib.PolynomiallyBounded p) :
    Negligible (fun lenVal : ℕ =>
      if hpos : 0 < lenVal then
        let len : ℕ+ := ⟨lenVal, hpos⟩
        ((uniformBitStringMeasure len).prod oracleMeasure).real
          { q : Cslib.BitString len × Oracle |
            expectedMistakesLT G q.2 len (langOf q.2 len q.1) (canonicalEnum q.2 len q.1)
              (2 * (p lenVal + 1)) ≤ (p lenVal : ℝ) }
        |> Real.toNNReal
      else 0) := by
  classical
  rcases hG with ⟨dG, rG, hrG, hcapG⟩
  let Tbound : ℕ → ℕ := fun lenVal => rG lenVal * (2 * (p lenVal + 1) + 1) ^ (dG + 1)
  have hTpoly : Cslib.PolynomiallyBounded Tbound := by
    rw [polynomiallyBounded_iff_le] at hrG hp ⊢
    obtain ⟨cr, dr, hcr⟩ := hrG
    obtain ⟨cp, dp, hcp⟩ := hp
    refine ⟨cr * (2 * cp + 3) ^ (dG + 1), dr + dp * (dG + 1), fun n => ?_⟩
    have hn1 : 1 ≤ (n + 1) ^ dp := Nat.one_le_pow dp (n + 1) (Nat.succ_pos n)
    have hWn : 2 * (p n + 1) + 1 ≤ (2 * cp + 3) * (n + 1) ^ dp := by
      have hp1 := hcp n
      nlinarith
    calc rG n * (2 * (p n + 1) + 1) ^ (dG + 1)
        ≤ (cr * (n + 1) ^ dr) * ((2 * cp + 3) * (n + 1) ^ dp) ^ (dG + 1) :=
          Nat.mul_le_mul (hcr n) (Nat.pow_le_pow_left hWn (dG + 1))
      _ = (cr * (2 * cp + 3) ^ (dG + 1)) * (n + 1) ^ (dr + dp * (dG + 1)) := by
          rw [mul_pow, ← pow_mul, pow_add]
          ring
  have hp2 : Cslib.PolynomiallyBounded (fun n => 2 * (Tbound n + 2)) := by
    rw [polynomiallyBounded_iff_le] at hTpoly ⊢
    obtain ⟨ct, dt, hct⟩ := hTpoly
    refine ⟨2 * (ct + 2), dt, fun n => ?_⟩
    have h1 : 1 ≤ (n + 1) ^ dt := Nat.one_le_pow dt (n + 1) (Nat.succ_pos n)
    have hct' := hct n
    nlinarith
  have hneg := negligible_two_inv_pow.polynomiallyBounded_mul hp2
  rw [negligible_iff] at hneg ⊢
  intro k δ hδ
  obtain ⟨m₀, hm₀⟩ := hneg k δ hδ
  refine ⟨m₀, fun n hn => lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (zero_le)) (hm₀ n hn)⟩
  by_cases hpos : 0 < n
  · simp only [hpos, ↓reduceDIte]
    let len : ℕ+ := ⟨n, hpos⟩
    have hcap : ∀ (H' : Oracle) (coins : CoinTape) (hist : List (List Bool)),
        IsValidHistory len hist → hist.length < 2 * (p n + 1) →
          interactiveCumulRawQueries G.desc H' coins len hist.reverse ≤ Tbound n := by
      intro H' coins hist hvalid hlt
      have hcumul := interactiveCumulRawQueries_le_of_polyQuery hcapG H' coins len hist.reverse
        (by simpa using hvalid)
      have hrev : hist.reverse.length + 1 ≤ 2 * (p n + 1) + 1 := by
        rw [List.length_reverse]
        omega
      exact hcumul.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hrev (dG + 1)))
    have hb := canonical_doubled_window_joint_bound G len (p n) (Tbound n) hcap
    have hreal : ((uniformBitStringMeasure len).prod oracleMeasure).real
        { q : Cslib.BitString len × Oracle |
          expectedMistakesLT G q.2 len (langOf q.2 len q.1) (canonicalEnum q.2 len q.1)
            (2 * (p n + 1)) ≤ (p n : ℝ) } ≤
        (2 : ℝ) * (((Tbound n : ℝ) + 1) * (2 : ℝ)⁻¹ ^ n) := by
      have hto := ENNReal.toReal_mono
        (ENNReal.mul_ne_top (by norm_num) (ennreal_bound_ne_top (Tbound n) len.val)) hb
      simpa [Measure.real, len, ENNReal.toReal_mul, ENNReal.toReal_add, ENNReal.toReal_pow]
        using hto
    have hreal2 : (2 : ℝ) * (((Tbound n : ℝ) + 1) * (2 : ℝ)⁻¹ ^ n) ≤
        ((((2 * (Tbound n + 2) : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ n : ℝ≥0) : ℝ) := by
      push_cast
      have hpow : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ n := by positivity
      nlinarith
    exact Real.toNNReal_le_iff_le_coe.mpr (hreal.trans hreal2)
  · simp [hpos]

/-- **Joint seed-oracle exponential floor (`prop:perseed-exp`)**:
when `q_G(λ, i) ≤ r_G(λ) * (i + 1)^d` and `0 < c < 1 / (d + 1)`, there exist `γ > 0` and
`lam0` such that for every `λ ≥ lam0`, `P_{b,H}[E_G[mist_{< W_c}] ≤ m_c] ≤ 2^{-γ λ}` where
`m_c = ⌈2^{c λ}⌉` and `W_c = 2(m_c + 1)`. -/
theorem perseed_exp_canonical_bound (G : UniformOracleGenerator) {d : ℕ} {r : ℕ → ℕ}
    (hr : Cslib.PolynomiallyBounded r)
    (hcap : ∀ (H : Oracle) (coins : CoinTape) (len : ℕ+) (hist : List (List Bool)),
      IsValidHistory len hist →
        interactiveRoundRawQueries G.desc H coins len hist ≤ r len.val * (hist.length + 1) ^ d)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / ((d : ℝ) + 1)) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ lam0 : ℕ, ∀ len : ℕ+, lam0 ≤ len.val →
      ((uniformBitStringMeasure len).prod oracleMeasure).real
        { p : Cslib.BitString len × Oracle |
          expectedMistakesLT G p.2 len (langOf p.2 len p.1) (canonicalEnum p.2 len p.1)
            (2 * (Nat.ceil ((2 : ℝ) ^ (c * (len : ℝ))) + 1)) ≤
            (Nat.ceil ((2 : ℝ) ^ (c * (len : ℝ))) : ℝ) } ≤
        (2 : ℝ) ^ (-γ * (len : ℝ)) := by
  let δ : ℝ := 1 - c * ((d : ℝ) + 1)
  have hδpos : 0 < δ := by
    dsimp only [δ]
    have hdpos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    rw [lt_div_iff₀ hdpos] at hc1
    linarith
  let γ : ℝ := δ / 2
  have hγpos : 0 < γ := by positivity
  rw [polynomiallyBounded_iff_le] at hr
  obtain ⟨cr, dr, hcr⟩ := hr
  let C : ℝ := 2 * (((cr : ℝ) * (7 : ℝ) ^ (d + 1)) + 1)
  have hCpos : 0 < C := by positivity
  let base : ℝ := (2 : ℝ) ^ (-γ)
  have hbase_nn : 0 ≤ base := by positivity
  have hbase_lt1 : base < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have htend : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ dr * base ^ n) Filter.atTop (𝓝 0) :=
    tendsto_pow_const_mul_const_pow_of_lt_one dr hbase_nn hbase_lt1
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N₀, hN₀⟩ := htend (1 / (C * (2 : ℝ) ^ dr)) (by positivity)
  refine ⟨γ, hγpos, max N₀ 2, fun len hlen => ?_⟩
  let m := Nat.ceil ((2 : ℝ) ^ (c * (len : ℝ)))
  let W := 2 * (m + 1)
  let T := r len.val * (W + 1) ^ d.succ
  have hlen2 : 2 ≤ len.val := le_trans (le_max_right _ _) hlen
  have hlenN₀ : N₀ ≤ len.val := le_trans (le_max_left _ _) hlen
  have hcapW : ∀ (H' : Oracle) (coins : CoinTape) (hist : List (List Bool)),
      IsValidHistory len hist → hist.length < W →
        interactiveCumulRawQueries G.desc H' coins len hist.reverse ≤ T := by
    intro H' coins hist hvalid hlt
    have hcumul := interactiveCumulRawQueries_le_of_polyQuery hcap H' coins len hist.reverse
      (by simpa using hvalid)
    have hrev : hist.reverse.length + 1 ≤ W + 1 := by
      rw [List.length_reverse]
      omega
    exact hcumul.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hrev (d + 1)))
  have hjoint := canonical_doubled_window_joint_bound G len m T hcapW
  have hreal : ((uniformBitStringMeasure len).prod oracleMeasure).real
      { p : Cslib.BitString len × Oracle |
        expectedMistakesLT G p.2 len (langOf p.2 len p.1) (canonicalEnum p.2 len p.1) W ≤
          (m : ℝ) } ≤
      (2 : ℝ) * (((T : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (len : ℕ)) := by
    have hto := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (by norm_num) (ennreal_bound_ne_top T len.val)) hjoint
    simpa [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_add, ENNReal.toReal_pow] using hto
  -- Bound T + 1 in terms of (len + 1)^dr * 2^{c(d+1) λ}.
  let E : ℝ := (2 : ℝ) ^ (c * (len : ℝ))
  have hE_ge1 : 1 ≤ E := by
    apply Real.one_le_rpow (by norm_num)
    exact mul_nonneg hc0.le (Nat.cast_nonneg _)
  have hm_le : (m : ℝ) < E + 1 := by
    exact Nat.ceil_lt_add_one (by positivity)
  have hW_le : (W : ℝ) + 1 ≤ 7 * E := by
    have : (W : ℝ) + 1 = 2 * ((m : ℝ) + 1) + 1 := by push_cast [W]; ring
    linarith
  have hr_le : (r len.val : ℝ) ≤ (cr : ℝ) * ((len : ℝ) + 1) ^ dr := by
    exact_mod_cast hcr len.val
  have hlen1_le : (len : ℝ) + 1 ≤ 2 * (len : ℝ) := by
    have : (1 : ℝ) ≤ (len : ℝ) := by exact_mod_cast len.pos
    linarith
  have hT_le : (T : ℝ) + 1 ≤ (C / 2 * (2 : ℝ) ^ dr) * (len : ℝ) ^ dr * E ^ (d + 1) := by
    have hpowE : (W + 1 : ℝ) ^ (d + 1) ≤ (7 * E) ^ (d + 1) :=
      pow_le_pow_left₀ (by positivity) hW_le _
    have hpowLen : ((len : ℝ) + 1) ^ dr ≤ (2 * (len : ℝ)) ^ dr :=
      pow_le_pow_left₀ (by positivity) hlen1_le _
    have hTcast : (T : ℝ) = (r len.val : ℝ) * ((W : ℝ) + 1) ^ (d + 1) := by
      push_cast [T]
      rfl
    have h1_le_term : 1 ≤ (len : ℝ) ^ dr * E ^ (d + 1) := by
      have hL1 : (1 : ℝ) ≤ (len : ℝ) ^ dr := one_le_pow₀ (by exact_mod_cast len.pos)
      have hE1 : (1 : ℝ) ≤ E ^ (d + 1) := one_le_pow₀ hE_ge1
      nlinarith
    calc (T : ℝ) + 1
        = (r len.val : ℝ) * ((W : ℝ) + 1) ^ (d + 1) + 1 := by rw [hTcast]
      _ ≤ (cr : ℝ) * ((len : ℝ) + 1) ^ dr * (7 * E) ^ (d + 1) + 1 := by gcongr
      _ ≤ (cr : ℝ) * (2 * (len : ℝ)) ^ dr * (7 * E) ^ (d + 1) + 1 := by gcongr
      _ = ((cr : ℝ) * (2 : ℝ) ^ dr * (7 : ℝ) ^ (d + 1)) * ((len : ℝ) ^ dr * E ^ (d + 1)) + 1 := by
          rw [mul_pow, mul_pow]
          ring
      _ ≤ ((cr : ℝ) * (2 : ℝ) ^ dr * (7 : ℝ) ^ (d + 1) + 1) * ((len : ℝ) ^ dr * E ^ (d + 1)) := by
          linarith
      _ ≤ (C / 2 * (2 : ℝ) ^ dr) * ((len : ℝ) ^ dr * E ^ (d + 1)) := by
          have hCdiv : C / 2 * (2 : ℝ) ^ dr =
              (cr : ℝ) * (2 : ℝ) ^ dr * (7 : ℝ) ^ (d + 1) + (2 : ℝ) ^ dr := by
            dsimp only [C]
            ring
          have h12 : (1 : ℝ) ≤ (2 : ℝ) ^ dr := one_le_pow₀ (by norm_num)
          nlinarith [show 0 ≤ (len : ℝ) ^ dr * E ^ (d + 1) by positivity]
      _ = (C / 2 * (2 : ℝ) ^ dr) * (len : ℝ) ^ dr * E ^ (d + 1) := by ring
  have hpowEq : E ^ (d + 1) * (2 : ℝ) ^ (-(len : ℝ)) =
      base ^ len.val * (2 : ℝ) ^ (-γ * (len : ℝ)) := by
    have hEpow : E ^ (d + 1) = (2 : ℝ) ^ ((c * ((d : ℝ) + 1)) * (len : ℝ)) := by
      dsimp only [E]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      congr 1
      push_cast
      ring
    have hbasePow : base ^ len.val = (2 : ℝ) ^ (-γ * (len : ℝ)) := by
      dsimp only [base]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    rw [hEpow, hbasePow, ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
    congr 1
    dsimp only [γ, δ]
    ring
  have hsmall : C * (2 : ℝ) ^ dr * ((len : ℝ) ^ dr * base ^ len.val) ≤ 1 := by
    have hdist := hN₀ len.val hlenN₀
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
    have hCDpos : 0 < C * (2 : ℝ) ^ dr := by positivity
    exact (le_div_iff₀' hCDpos).mp hdist.le
  have hpowInv : (2 : ℝ)⁻¹ ^ (len : ℕ) = (2 : ℝ) ^ (-(len : ℝ)) := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_pow]
  calc ((uniformBitStringMeasure len).prod oracleMeasure).real _
      ≤ (2 : ℝ) * (((T : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (len : ℕ)) := hreal
    _ ≤ (2 : ℝ) * (((C / 2 * (2 : ℝ) ^ dr) * (len : ℝ) ^ dr * E ^ (d + 1)) *
          (2 : ℝ) ^ (-(len : ℝ))) := by
        rw [hpowInv]
        gcongr
    _ = (C * (2 : ℝ) ^ dr * ((len : ℝ) ^ dr * base ^ len.val)) * (2 : ℝ) ^ (-γ * (len : ℝ)) := by
        calc (2 : ℝ) * (((C / 2 * (2 : ℝ) ^ dr) * (len : ℝ) ^ dr * E ^ (d + 1)) *
              (2 : ℝ) ^ (-(len : ℝ)))
            = C * (2 : ℝ) ^ dr * (len : ℝ) ^ dr * (E ^ (d + 1) * (2 : ℝ) ^ (-(len : ℝ))) := by
              ring
          _ = C * (2 : ℝ) ^ dr * (len : ℝ) ^ dr *
                (base ^ len.val * (2 : ℝ) ^ (-γ * (len : ℝ))) := by
              rw [hpowEq]
          _ = (C * (2 : ℝ) ^ dr * ((len : ℝ) ^ dr * base ^ len.val)) *
                (2 : ℝ) ^ (-γ * (len : ℝ)) := by ring
    _ ≤ 1 * (2 : ℝ) ^ (-γ * (len : ℝ)) := by
        exact mul_le_mul_of_nonneg_right hsmall (by positivity)
    _ = (2 : ℝ) ^ (-γ * (len : ℝ)) := one_mul _

/-! ### Almost-sure exponential hardness (`thm:as-exp`) and Main Separation (`thm:main`) -/

/-- `UniformOracleGenerator` is countable because `UniformOracleGenerator.desc` embeds it into
the countable description type `Universal.Desc`. -/
instance instCountableUniformOracleGenerator : Countable UniformOracleGenerator := by
  refine Function.Injective.countable (f := UniformOracleGenerator.desc) ?_
  rintro ⟨d₁, h₁⟩ ⟨d₂, h₂⟩ rfl
  rfl

/-- Per-generator exponential hardness event `ℰ_G` on `Oracle` (`thm:as-exp`). -/
@[expose] def asExpEventFor (G : UniformOracleGenerator) : Set Oracle :=
  { H : Oracle |
    ∃ c : ℝ, 0 < c ∧ ∃ Λ : ℕ, ∀ len : ℕ+, Λ ≤ len.val →
      ∃ b : Cslib.BitString len,
        (Nat.ceil ((2 : ℝ) ^ (c * (len : ℝ))) : ℝ) <
          expectedMistakesLT G H len (langOf H len b) (canonicalEnum H len b)
            (2 * (Nat.ceil ((2 : ℝ) ^ (c * (len : ℝ))) + 1)) }

/-- Simultaneous almost-sure exponential hardness event `ℰ* = ⋂_G ℰ_G` (`thm:as-exp`). -/
@[expose] def asExpEvent : Set Oracle :=
  ⋂ G : { G : UniformOracleGenerator // IsPolyQueryGenerator G }, asExpEventFor G.1

private theorem exists_measurable_asExpEventFor (G : UniformOracleGenerator)
    (hG : IsPolyQueryGenerator G) :
    ∃ E : Set Oracle, MeasurableSet E ∧ oracleMeasure E = 1 ∧ E ⊆ asExpEventFor G := by
  classical
  rcases hG with ⟨dG, rG, hrG, hcapG⟩
  let cG : ℝ := 1 / (2 * ((dG : ℝ) + 1))
  have hc0 : 0 < cG := by positivity
  have hc1 : cG < 1 / ((dG : ℝ) + 1) := by
    dsimp only [cG]
    have hdpos : (0 : ℝ) < (dG : ℝ) + 1 := by positivity
    rw [div_lt_div_iff₀ (by positivity) hdpos]
    nlinarith
  obtain ⟨γ, hγpos, lam0, hjoint⟩ := perseed_exp_canonical_bound G hrG hcapG hc0 hc1
  let Easy (len : ℕ+) : Set (Cslib.BitString len × Oracle) :=
    { p | expectedMistakesLT G p.2 len (langOf p.2 len p.1) (canonicalEnum p.2 len p.1)
      (2 * (Nat.ceil ((2 : ℝ) ^ (cG * (len : ℝ))) + 1)) ≤
        (Nat.ceil ((2 : ℝ) ^ (cG * (len : ℝ))) : ℝ) }
  have hEasy_meas : ∀ len : ℕ+, MeasurableSet (Easy len) := fun len =>
    measurableSet_le (measurable_canonical_expectedMistakesLT G len _) measurable_const
  let f (len : ℕ+) (H : Oracle) : ℝ :=
    (uniformBitStringMeasure len).real { b : Cslib.BitString len | (b, H) ∈ Easy len }
  have hf_meas : ∀ len : ℕ+, Measurable (f len) := fun len => by
    have hswap : MeasurableSet (Prod.swap ⁻¹' Easy len) :=
      (hEasy_meas len).preimage measurable_swap
    exact (measurable_measure_prodMk_left hswap).ennreal_toReal
  have hf_int : ∀ len : ℕ+, Integrable (f len) oracleMeasure := fun len =>
    Integrable.of_mem_Icc 0 1 (hf_meas len).aemeasurable
      (ae_of_all _ fun H => ⟨ENNReal.toReal_nonneg,
        by simpa [f, Measure.real] using
          ENNReal.toReal_mono (by simp) (prob_le_one (μ := uniformBitStringMeasure len))⟩)
  have hf_exp : ∀ len : ℕ+, lam0 ≤ len.val →
      ∫ H, f len H ∂oracleMeasure ≤ (2 : ℝ) ^ (-γ * (len : ℝ)) := by
    intro len hlen
    have hton : ∫ H, f len H ∂oracleMeasure =
        ((uniformBitStringMeasure len).prod oracleMeasure).real (Easy len) := by
      have hswap : MeasurableSet (Prod.swap ⁻¹' Easy len) :=
        (hEasy_meas len).preimage measurable_swap
      have hprod : ((uniformBitStringMeasure len).prod oracleMeasure) (Easy len) =
          ∫⁻ H, uniformBitStringMeasure len { b | (b, H) ∈ Easy len } ∂oracleMeasure := by
        rw [Measure.prod_apply_symm (hEasy_meas len)]
        rfl
      have hrealEq : ((uniformBitStringMeasure len).prod oracleMeasure).real (Easy len) =
          (∫⁻ H, uniformBitStringMeasure len { b | (b, H) ∈ Easy len } ∂oracleMeasure).toReal :=
        congrArg ENNReal.toReal hprod
      rw [hrealEq]
      have hmeasL : Measurable (fun H : Oracle =>
          uniformBitStringMeasure len { b | (b, H) ∈ Easy len }) :=
        measurable_measure_prodMk_left hswap
      rw [← integral_toReal hmeasL.aemeasurable
        (ae_of_all _ fun H => lt_of_le_of_lt prob_le_one ENNReal.one_lt_top)]
      rfl
    rw [hton]
    exact hjoint len hlen
  let Bad (n : ℕ) : Set Oracle :=
    if h : max lam0 2 ≤ n then
      { H : Oracle | (n : ℝ)⁻¹ ^ 2 ≤ f ⟨n, by omega⟩ H }
    else ∅
  have hBad_meas : ∀ n : ℕ, MeasurableSet (Bad n) := fun n => by
    dsimp only [Bad]
    split_ifs
    · exact measurableSet_le measurable_const (hf_meas _)
    · exact MeasurableSet.empty
  have hBad_sum_le : ∀ n : ℕ, (oracleMeasure (Bad n)).toReal ≤
      (n : ℝ) ^ 2 * ((2 : ℝ) ^ (-γ)) ^ n := by
    intro n
    by_cases h : max lam0 2 ≤ n
    · simp only [Bad, h, ↓reduceDIte]
      let len : ℕ+ := ⟨n, by omega⟩
      have hmarkov := mul_meas_ge_le_integral_of_nonneg
        (ae_of_all _ fun H => ENNReal.toReal_nonneg (a := uniformBitStringMeasure len _))
        (hf_int len) ((n : ℝ)⁻¹ ^ 2)
      have hm_le : ((n : ℝ)⁻¹ ^ 2) * (oracleMeasure.real { H | (n : ℝ)⁻¹ ^ 2 ≤ f len H }) ≤
          (2 : ℝ) ^ (-γ * (n : ℝ)) :=
        hmarkov.trans (hf_exp len (le_trans (le_max_left _ _) h))
      have hdiv : oracleMeasure.real { H | (n : ℝ)⁻¹ ^ 2 ≤ f len H } ≤
          (n : ℝ) ^ 2 * ((2 : ℝ) ^ (-γ)) ^ n := by
        have hposSq : (0 : ℝ) < (n : ℝ)⁻¹ ^ 2 := by
          have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
          positivity
        have h1 : oracleMeasure.real { H | (n : ℝ)⁻¹ ^ 2 ≤ f len H } ≤
            (2 : ℝ) ^ (-γ * (n : ℝ)) / ((n : ℝ)⁻¹ ^ 2) := (le_div_iff₀' hposSq).mpr hm_le
        have h2 : (2 : ℝ) ^ (-γ * (n : ℝ)) / ((n : ℝ)⁻¹ ^ 2) =
            (n : ℝ) ^ 2 * ((2 : ℝ) ^ (-γ)) ^ n := by
          rw [div_eq_mul_inv, inv_pow, inv_inv, mul_comm, Real.rpow_mul (by norm_num),
            Real.rpow_natCast]
        exact h1.trans_eq h2
      simpa [Measure.real, len] using hdiv
    · simp only [Bad, h, ↓reduceDIte, measure_empty, ENNReal.toReal_zero]
      positivity
  have hbase_norm : ‖(2 : ℝ) ^ (-γ)‖ < 1 := by
    have hpos : 0 ≤ (2 : ℝ) ^ (-γ) := by positivity
    rw [Real.norm_of_nonneg hpos]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hsummReal : Summable (fun n : ℕ => (oracleMeasure (Bad n)).toReal) :=
    Summable.of_nonneg_of_le (fun _ => ENNReal.toReal_nonneg) hBad_sum_le
      (summable_pow_mul_geometric_of_norm_lt_one 2 hbase_norm)
  have hsummTop : (∑' n : ℕ, oracleMeasure (Bad n)) ≠ ∞ := by
    have hcoe : (fun n : ℕ => oracleMeasure (Bad n)) =
        fun n => ENNReal.ofReal (oracleMeasure (Bad n)).toReal := by
      funext n
      exact (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top prob_le_one)).symm
    rw [hcoe, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => ENNReal.toReal_nonneg) hsummReal]
    exact ENNReal.ofReal_ne_top
  have hae : ∀ᵐ H ∂oracleMeasure, ∀ᶠ n in Filter.atTop, H ∉ Bad n :=
    ae_eventually_notMem hsummTop
  let E : Set Oracle := { H : Oracle | ∀ᶠ n in Filter.atTop, H ∉ Bad n }
  have hE_meas : MeasurableSet E := by
    have heq : E = ⋃ N₁ : ℕ, ⋂ n : ℕ, ⋂ (_ : N₁ ≤ n), (Bad n)ᶜ := by
      ext H
      simp [E, Filter.eventually_atTop]
    rw [heq]
    exact MeasurableSet.iUnion fun N₁ => MeasurableSet.iInter fun n =>
      MeasurableSet.iInter fun _ => (hBad_meas n).compl
  have hE_one : oracleMeasure E = 1 := by
    rw [← prob_compl_eq_zero_iff hE_meas]
    have hcomplE : Eᶜ = { H : Oracle | ¬ ∀ᶠ n in Filter.atTop, H ∉ Bad n } := rfl
    rw [hcomplE]
    simpa [ae_iff] using hae
  have hsub : E ⊆ asExpEventFor G := by
    intro H hEv
    rw [Set.mem_ofPred_eq, Filter.eventually_atTop] at hEv
    obtain ⟨N₁, hN₁⟩ := hEv
    refine ⟨cG, hc0, max N₁ (max lam0 2), fun len hlen => ?_⟩
    have hmax : max lam0 2 ≤ len.val := le_trans (le_max_right _ _) hlen
    have hnot : H ∉ Bad len.val := hN₁ len.val (le_trans (le_max_left _ _) hlen)
    simp only [Bad, hmax, ↓reduceDIte, Set.mem_ofPred_eq, not_le] at hnot
    have hlt1 : f len H < 1 := by
      have hlen2 : (2 : ℝ) ≤ len.val := by
        exact_mod_cast le_trans (le_max_right _ _) hmax
      have hsq : (len.val : ℝ)⁻¹ ^ 2 < 1 := by
        have hinv : (len.val : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
        nlinarith [show (0 : ℝ) ≤ (len.val : ℝ)⁻¹ by positivity]
      exact hnot.trans hsq
    by_contra hnone
    push Not at hnone
    have huniv : { b : Cslib.BitString len | (b, H) ∈ Easy len } = Set.univ := by
      ext b
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, Easy]
      exact hnone b
    have hf1 : f len H = 1 := by
      simp [f, huniv, Measure.real]
    linarith
  exact ⟨E, hE_meas, hE_one, hsub⟩

/-- For any single uniform polynomial-query generator `G`, `oracleMeasure (asExpEventFor G) = 1`
(`thm:as-exp` Steps 1–5). -/
theorem oracleMeasure_asExpEventFor_eq_one (G : UniformOracleGenerator)
    (hG : IsPolyQueryGenerator G) :
    oracleMeasure (asExpEventFor G) = 1 := by
  obtain ⟨E, _, hEone, hEsub⟩ := exists_measurable_asExpEventFor G hG
  exact le_antisymm prob_le_one (hEone ▸ measure_mono hEsub)

/-- **Almost-sure exponential hardness (`thm:as-exp`)**: there is a measurable full-measure event
`E* ⊆ asExpEvent` (`oracleMeasure = 1`) on which, simultaneously for every uniform polynomial-query
generator `G`, there exist `c_G > 0` and `Λ(G, H)` such that for all `λ ≥ Λ`, some length-`λ`
seed `b` satisfies `E_G[mist_{< W_G}(G, L_b, σ_b)] > m_G(λ) ≥ 2^{c_G λ}`. -/
theorem almost_sure_exponential_hardness :
    ∃ E : Set Oracle, MeasurableSet E ∧ oracleMeasure E = 1 ∧ E ⊆ asExpEvent ∧
      oracleMeasure asExpEvent = 1 := by
  classical
  let Efor := fun G : { G : UniformOracleGenerator // IsPolyQueryGenerator G } =>
    (exists_measurable_asExpEventFor G.1 G.2).choose
  have hEfor : ∀ G, MeasurableSet (Efor G) ∧ oracleMeasure (Efor G) = 1 ∧
      Efor G ⊆ asExpEventFor G.1 :=
    fun G => (exists_measurable_asExpEventFor G.1 G.2).choose_spec
  let E : Set Oracle := ⋂ G, Efor G
  have hE_meas : MeasurableSet E := MeasurableSet.iInter fun G => (hEfor G).1
  have hE_one : oracleMeasure E = 1 := by
    rw [← prob_compl_eq_zero_iff hE_meas]
    have hcompl : Eᶜ = ⋃ G, (Efor G)ᶜ := by
      ext H
      simp [E]
    rw [hcompl]
    refine measure_iUnion_null fun G => ?_
    rw [prob_compl_eq_zero_iff (hEfor G).1]
    exact (hEfor G).2.1
  have hE_sub : E ⊆ asExpEvent := by
    intro H hHE
    dsimp only [asExpEvent]
    rw [Set.mem_iInter]
    intro G
    exact (hEfor G).2.2 (Set.mem_iInter.mp hHE G)
  exact ⟨E, hE_meas, hE_one, hE_sub, le_antisymm prob_le_one (hE_one ▸ measure_mono hE_sub)⟩

/-- **Main separation (`thm:main`)**: combining `(S1)`, `(S2)`, `lem:easy`, and `thm:as-exp` onto
a single probability-one realized oracle event `agreementEvent ∩ asExpEvent`:

- **(i) Recognizable & enumerable**: for every oracle `H` and seed `b`, membership and enumeration
  are decided by single-query uniform `IsOraclePPTOn` programs `s1MemberProg` and `s1EnumProg`, and
  each `langOf H len b` is infinite.
- **(ii) Information-theoretically easy**: on `agreementEvent ∩ asExpEvent`,
  `closureDim (collection H) = 0` and `zeroMistakeStrategy H` achieves `mistakesTotal = 0` on
  every target `langOf H len b` under every complete distinct enumeration.
- **(iii) Computationally hard**: on `agreementEvent ∩ asExpEvent`, every uniform polynomial-query
  generator `G` incurs `expectedMistakesLT G H λ L_b σ_b (2(⌈2^{c_G λ}⌉ + 1)) > 2^{c_G λ}` at
  all sufficiently large lengths `λ` for some target `b ∈ {0, 1}^λ`. -/
theorem main_separation :
    oracleMeasure (agreementEvent ∩ asExpEvent) = 1 ∧
    (∀ (H : Oracle) (len : ℕ+) (b : Cslib.BitString len) (x : List Bool) (i : ℕ+),
      IsOraclePPTOn (encPair encBits encBits) encBool s1MemberProg ∧
      (let _ := Classical.propDecidable (x ∈ langOf H len b)
       ProbOracleComp.runWith (fun (p : Unit × List Bool) s => PMF.pure (taggedBoolOracle H p.2, s))
         (s1MemberProg (List.ofFn b, x)) () = PMF.pure (decide (x ∈ langOf H len b), ())) ∧
      IsOraclePPTOn (encPair encBits encNat) encBits s1EnumProg ∧
      (langOf H len b).Infinite ∧
      ProbOracleComp.runWith (fun (p : Unit × List Bool) s => PMF.pure (taggedBoolOracle H p.2, s))
        (s1EnumProg (List.ofFn b, i.val)) () = PMF.pure (pointOf H len b i, ())) ∧
    (∀ H ∈ agreementEvent ∩ asExpEvent,
      closureDim (collection H) = 0 ∧
      (∀ (len : ℕ+) (b : Cslib.BitString len) (σ : ℕ+ → List Bool),
        CompleteDistinctEnum (langOf H len b) σ →
          mistakesTotal (langOf H len b) σ (fun t => zeroMistakeStrategy H len (history σ t)) = 0) ∧
      (∀ G : UniformOracleGenerator, IsPolyQueryGenerator G →
        ∃ cG : ℝ, 0 < cG ∧ ∃ Λ : ℕ, ∀ len : ℕ+, Λ ≤ len.val →
          ∃ b : Cslib.BitString len,
            (2 : ℝ) ^ (cG * (len : ℝ)) <
              expectedMistakesLT G H len (langOf H len b) (canonicalEnum H len b)
                (2 * (Nat.ceil ((2 : ℝ) ^ (cG * (len : ℝ))) + 1)))) := by
  obtain ⟨E, hE_meas, hE_one, hE_sub, _⟩ := almost_sure_exponential_hardness
  have hcomb_meas : MeasurableSet (agreementEvent ∩ E) :=
    measurableSet_agreementEvent.inter hE_meas
  have hcomb_one : oracleMeasure (agreementEvent ∩ E) = 1 := by
    rw [← prob_compl_eq_zero_iff hcomb_meas, Set.compl_inter]
    refine measure_union_null ?_ ?_
    · rw [prob_compl_eq_zero_iff measurableSet_agreementEvent]
      exact oracleMeasure_agreementEvent_eq_one
    · rw [prob_compl_eq_zero_iff hE_meas]
      exact hE_one
  have hprob_one : oracleMeasure (agreementEvent ∩ asExpEvent) = 1 :=
    le_antisymm prob_le_one (hcomb_one ▸ measure_mono (Set.inter_subset_inter_right _ hE_sub))
  refine ⟨hprob_one, ?_, ?_⟩
  · intro H len b x i
    exact ⟨isOraclePPTOn_s1MemberProg, (s1MemberProg_spec H len b x).1,
      isOraclePPTOn_s1EnumProg, langOf_infinite H len b, s1EnumProg_spec H len b i⟩
  · rintro H ⟨hHagr, hHexp⟩
    refine ⟨closureDim_eq_zero_on_agreementEvent hHagr, ?_, ?_⟩
    · intro len b σ hσ
      exact zero_total_mistakes_on_agreementEvent hHagr len b hσ
    · intro G hG
      obtain ⟨cG, hc0, Λ, hΛ⟩ := Set.mem_iInter.mp hHexp ⟨G, hG⟩
      refine ⟨cG, hc0, Λ, fun len hlen => ?_⟩
      obtain ⟨b, hb⟩ := hΛ len hlen
      exact ⟨b, lt_of_le_of_lt (Nat.le_ceil _) hb⟩

end Papers.arxiv_2608_05029

