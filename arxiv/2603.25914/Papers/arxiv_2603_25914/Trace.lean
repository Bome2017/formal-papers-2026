module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Young Kun Ko, "An $Ω((\log n/\log\log
   n)^2)$ Cell-Probe Lower Bound for Dynamic Boolean Data Structures", arXiv:2603.25914,
   https://arxiv.org/abs/2603.25914. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.CellProbe.Chronogram
public import PaperLib.InformationTheory.Entropy.AverageMinEntropy
public import Papers.arxiv_2603_25914.Defs
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.Product
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Trace Simulation, Chronogram Epochs, and Sampling Helpers (Section 3.1 of arXiv:2603.25914)

Reusable bounded-list encodings, cell-probe query trace simulation and verification, Chronogram
epoch decomposition helpers, and Bernoulli subset sampling / Chernoff bounds used by
`Papers.arxiv_2603_25914.Simulation`.
-/

public section

namespace Papers.arxiv_2603_25914

open Cslib Cslib.CellProbe Cslib.BitString Cslib.Probability.PMF PaperLib.InformationTheory
open scoped BigOperators ENNReal

/-! ### Bounded-length list encoding for message-alphabet cardinality bounds -/

/-- Type of lists of elements of `α` of length at most `L`, with automatic `Fintype` instance. -/
abbrev BoundedList (α : Type) (L : ℕ) : Type :=
  Σ k : Fin (L + 1), Fin k.1 → α

/-- Cardinality of `BoundedList α L` is at most `(L + 1) * B ^ L` whenever `|α| ≤ B` and `1 ≤ B`
(works even when `α` is empty!). -/
theorem card_boundedList_le_of_card_le {α : Type} [Fintype α] {B : ℕ}
    (hcard : Fintype.card α ≤ B) (hB : 1 ≤ B) (L : ℕ) :
    Fintype.card (BoundedList α L) ≤ (L + 1) * B ^ L := by
  rw [Fintype.card_sigma]
  calc ∑ k : Fin (L + 1), Fintype.card (Fin k.1 → α)
      = ∑ k : Fin (L + 1), Fintype.card α ^ k.1 := by simp
    _ ≤ ∑ k : Fin (L + 1), B ^ k.1 :=
        Finset.sum_le_sum fun k _ => Nat.pow_le_pow_left hcard k.1
    _ ≤ ∑ _k : Fin (L + 1), B ^ L :=
        Finset.sum_le_sum fun k _ => Nat.pow_le_pow_right hB (Nat.le_of_lt_succ k.2)
    _ = (L + 1) * B ^ L := by simp

/-- Cardinality of `BoundedList α L` is at most `(L + 1) * |α| ^ L` whenever `α` is nonempty. -/
theorem card_boundedList_le {α : Type} [Fintype α] [Nonempty α] (L : ℕ) :
    Fintype.card (BoundedList α L) ≤ (L + 1) * Fintype.card α ^ L :=
  card_boundedList_le_of_card_le le_rfl Fintype.card_pos L

/-- Encode a `Finset` of keys `s` with values `f c` as a `BoundedList` of pairs. -/
@[expose] def finsetKVToBoundedList {α γ : Type} [LinearOrder α] (s : Finset α) (f : α → γ)
    {L : ℕ} (hs : s.card ≤ L) : BoundedList (α × γ) L :=
  ⟨⟨s.card, Nat.lt_succ_of_le hs⟩, fun i =>
    let a := (s.orderEmbOfFin rfl) i
    (a, f a)⟩

/-- Encode a `List α` of length at most `L` as a `BoundedList α L`. -/
@[expose] def listToBoundedList {α : Type} (l : List α) {L : ℕ} (hl : l.length ≤ L) :
    BoundedList α L :=
  ⟨⟨l.length, Nat.lt_succ_of_le hl⟩, fun i => l.get i⟩

/-- `List.ofFn` recovers the original list from `listToBoundedList`. -/
theorem ofFn_listToBoundedList {α : Type} (l : List α) {L : ℕ} (hl : l.length ≤ L) :
    List.ofFn (listToBoundedList l hl).2 = l := by
  apply List.ext_getElem
  · simp [listToBoundedList]
  · intro i h1 h2
    simp [listToBoundedList]

/-- Encode a `Finset` of cardinality at most `L` as a `BoundedList`. -/
@[expose] def finsetToBoundedList {α : Type} [LinearOrder α] (s : Finset α) {L : ℕ}
    (hs : s.card ≤ L) : BoundedList α L :=
  ⟨⟨s.card, Nat.lt_succ_of_le hs⟩, fun i => (s.orderEmbOfFin rfl) i⟩

/-- Decode a `BoundedList` of `(key, val)` pairs into a partial lookup function (first match). -/
@[expose] def boundedListLookup {α γ : Type} [DecidableEq α] {L : ℕ}
    (bl : BoundedList (α × γ) L) (a : α) : Option γ :=
  (List.ofFn bl.2).find? (fun p => decide (p.1 = a)) |>.map Prod.snd

/-- Encoding a `Finset` of pairs `(c, f c)` and looking up any `c ∈ s` recovers `some (f c)`. -/
theorem boundedListLookup_finset {α γ : Type} [LinearOrder α] [DecidableEq α]
    (s : Finset α) (f : α → γ) {L : ℕ} (hs : s.card ≤ L) (c : α) :
    boundedListLookup (finsetKVToBoundedList s f hs) c =
      if c ∈ s then some (f c) else none := by
  classical
  unfold boundedListLookup finsetKVToBoundedList
  by_cases hc : c ∈ s
  · simp only [hc, ↓reduceIte]
    set g : Fin s.card → α × γ := fun i => ((s.orderEmbOfFin rfl) i, f ((s.orderEmbOfFin rfl) i))
    have hmem : (c, f c) ∈ List.ofFn g := by
      rw [List.mem_ofFn]
      obtain ⟨i, hi⟩ : ∃ i : Fin s.card, (s.orderEmbOfFin rfl) i = c := by
        have hrange : Set.range (s.orderEmbOfFin rfl) = (s : Set α) := by
          simp [Finset.range_orderEmbOfFin]
        have : c ∈ Set.range (s.orderEmbOfFin rfl) := hrange.symm ▸ hc
        exact this
      exact ⟨i, by simp [g, hi]⟩
    have hfound : ∃ p ∈ List.ofFn g, decide (p.1 = c) = true := ⟨(c, f c), hmem, by simp⟩
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hfound)
    have hp_mem : p ∈ List.ofFn g := List.mem_of_find?_eq_some hp
    have hp_eq : p.1 = c :=
      of_decide_eq_true (List.find?_some (p := fun p : α × γ => decide (p.1 = c)) hp)
    rw [List.mem_ofFn] at hp_mem
    obtain ⟨j, rfl⟩ := hp_mem
    have hpg : (g j).2 = f c := congrArg f hp_eq
    simp [hp, hpg]
  · simp only [hc, ↓reduceIte]
    have hnone : (List.ofFn fun i : Fin s.card =>
        ((s.orderEmbOfFin rfl) i, f ((s.orderEmbOfFin rfl) i))).find?
        (fun p => decide (p.1 = c)) = none := by
      rw [List.find?_eq_none]
      intro p hp
      rw [List.mem_ofFn] at hp
      obtain ⟨i, rfl⟩ := hp
      simp only [decide_eq_true_eq]
      intro heq
      exact hc (heq ▸ Finset.orderEmbOfFin_mem s rfl i)
    simp [hnone]

/-! ### Sum of binomial coefficients bound -/

/-- Standard binomial tail bound: `∑_{r=0}^K C(t, r) ≤ (t + 1) ^ K`. -/
theorem sum_choose_le_pow (t K : ℕ) :
    ∑ r ∈ Finset.range (K + 1), t.choose r ≤ (t + 1) ^ K := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hchoose : ∀ r : ℕ, t.choose r ≤ t ^ r := by
      intro r
      clear ih
      induction r generalizing t with
      | zero => simp
      | succ r ihr =>
        have h1 : t.choose (r + 1) * (r + 1) = t.choose r * (t - r) := by
          have := Nat.choose_succ_right_eq t r
          linarith
        have hle : t.choose (r + 1) ≤ t.choose r * t := by
          have h2 : t.choose (r + 1) ≤ t.choose (r + 1) * (r + 1) :=
            Nat.le_mul_of_pos_right _ (Nat.succ_pos r)
          have h3 : t.choose r * (t - r) ≤ t.choose r * t :=
            Nat.mul_le_mul_left _ (Nat.sub_le t r)
          omega
        calc t.choose (r + 1) ≤ t.choose r * t := hle
          _ ≤ t ^ r * t := Nat.mul_le_mul_right t (ihr t)
          _ = t ^ (r + 1) := by ring
    rw [Finset.sum_range_succ, pow_succ]
    have hlast : t.choose (K + 1) ≤ t * (t + 1) ^ K := by
      calc t.choose (K + 1) ≤ t ^ (K + 1) := hchoose (K + 1)
        _ = t * t ^ K := by ring
        _ ≤ t * (t + 1) ^ K := Nat.mul_le_mul_left t (Nat.pow_le_pow_left (Nat.le_succ t) K)
    linarith

/-- Cardinality of subsets of `Fin t` of size at most `K` is at most `(t + 1) ^ K`. -/
theorem card_powerset_le_card_le_pow (t K : ℕ) :
    Fintype.card { R : Finset (Fin t) // R.card ≤ K } ≤ (t + 1) ^ K := by
  classical
  have heq : Fintype.card { R : Finset (Fin t) // R.card ≤ K } =
      ((Finset.univ : Finset (Fin t)).powerset.filter fun R => R.card ≤ K).card := by
    rw [Fintype.card_subtype]
    congr 1
  rw [heq]
  have hpart : ((Finset.univ : Finset (Fin t)).powerset.filter fun R => R.card ≤ K) =
      (Finset.range (K + 1)).biUnion (fun r => (Finset.univ : Finset (Fin t)).powersetCard r) := by
    ext R
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
      Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard, Nat.lt_succ_iff]
    exact ⟨fun h => ⟨R.card, h, rfl⟩, fun ⟨_, hr, hcard⟩ => hcard ▸ hr⟩
  rw [hpart, Finset.card_biUnion]
  · simp only [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact sum_choose_le_pow t K
  · intro r₁ _ r₂ _ hne
    exact Finset.disjoint_left.mpr fun R h1 h2 =>
      hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)

/-! ### Query Execution Trace, Simulation, and Bob's Verification -/

/-- A single step of a query execution transcript: `(isWrite, cell, word)`. -/
abbrev TraceStep (cells w : ℕ) : Type := Bool × Fin cells × Fin (2 ^ w)

/-- Cardinality of `TraceStep cells w` is at most `2 ^ (2 * w + 1)` when `cells ≤ 2 ^ w`. -/
theorem card_traceStep_le {cells w : ℕ} (hcells : cells ≤ 2 ^ w) :
    Fintype.card (TraceStep cells w) ≤ 2 ^ (2 * w + 1) := by
  simp only [TraceStep, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  calc 2 * (cells * 2 ^ w) ≤ 2 * (2 ^ w * 2 ^ w) :=
        Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hcells)
    _ = 2 ^ (2 * w + 1) := by
        rw [show 2 * w + 1 = w + w + 1 by omega, pow_add, pow_add, pow_one]; ring

/-- Full execution trace of a deterministic `ProbeTree` from memory `m`, recording every
`(isWrite, cell, word)` probe and the final Boolean answer. -/
def probeTrace {cells w : ℕ} :
    ProbeTree cells w Bool → Mem cells w → List (TraceStep cells w) × Bool
  | .pure b, _ => ([], b)
  | .liftBind (.read c) k, m =>
      let r := probeTrace (k (m c)) m
      ((false, c, m c) :: r.1, r.2)
  | .liftBind (.write c v) k, m =>
      let r := probeTrace (k PUnit.unit) (Function.update m c v)
      ((true, c, v) :: r.1, r.2)

/-- The output of `probeTrace` equals `ProbeTree.eval`. -/
theorem probeTrace_snd {cells w : ℕ} (t : ProbeTree cells w Bool) (m : Mem cells w) :
    (probeTrace t m).2 = t.eval m := by
  induction t generalizing m with
  | pure b => rfl
  | liftBind q cont ih =>
    cases q with
    | read c => exact ih (m c) m
    | write c v => exact ih PUnit.unit (Function.update m c v)

/-- The length of `probeTrace` equals `ProbeTree.probes`. -/
theorem probeTrace_length {cells w : ℕ} (t : ProbeTree cells w Bool) (m : Mem cells w) :
    (probeTrace t m).1.length = t.probes m := by
  induction t generalizing m with
  | pure b => rfl
  | liftBind q cont ih =>
    cases q with
    | read c =>
      change ((false, c, m c) :: (probeTrace (cont (m c)) m).1).length =
        1 + ProbeTree.probes (cont (m c)) m
      rw [List.length_cons, ih (m c) m]; omega
    | write c v =>
      change ((true, c, v) :: (probeTrace (cont PUnit.unit) (Function.update m c v)).1).length =
        1 + ProbeTree.probes (cont PUnit.unit) (Function.update m c v)
      rw [List.length_cons, ih PUnit.unit (Function.update m c v)]; omega

/-- Exact set of read-probe timestamps (not preceded by a local write to the same cell) where
the true execution of `t` on `m` reads a cell in `Ci`. -/
def trueEpochProbeTimes {cells w : ℕ} (Ci : Finset (Fin cells)) :
    ProbeTree cells w Bool → Mem cells w → ℕ → Finset (Fin cells) → Finset ℕ
  | .pure _, _, _, _ => ∅
  | .liftBind (.read c) k, m, step, locW =>
      let rest := trueEpochProbeTimes Ci (k (m c)) m (step + 1) locW
      if c ∉ locW ∧ c ∈ Ci then insert step rest else rest
  | .liftBind (.write c v) k, m, step, locW =>
      trueEpochProbeTimes Ci (k PUnit.unit) (Function.update m c v) (step + 1) (insert c locW)

/-- Every timestamp in `trueEpochProbeTimes` is strictly between `step` (inclusive) and
`step + t.probes m`. -/
theorem mem_trueEpochProbeTimes_bounds {cells w : ℕ} (Ci : Finset (Fin cells))
    (t : ProbeTree cells w Bool) (m : Mem cells w) (step : ℕ) (locW : Finset (Fin cells))
    {τ : ℕ} (hτ : τ ∈ trueEpochProbeTimes Ci t m step locW) :
    step ≤ τ ∧ τ < step + t.probes m := by
  induction t generalizing m step locW with
  | pure b => simp [trueEpochProbeTimes] at hτ
  | liftBind q cont ih =>
    cases q with
    | read c =>
      simp only [trueEpochProbeTimes] at hτ
      change _ ∧ τ < step + (1 + ProbeTree.probes (cont (m c)) m)
      split_ifs at hτ with h
      · rcases Finset.mem_insert.mp hτ with rfl | hrest
        · omega
        · obtain ⟨h1, h2⟩ := ih (m c) m (step + 1) locW hrest
          omega
      · obtain ⟨h1, h2⟩ := ih (m c) m (step + 1) locW hτ
        omega
    | write c v =>
      simp only [trueEpochProbeTimes] at hτ
      change _ ∧ τ < step + (1 + ProbeTree.probes (cont PUnit.unit) (Function.update m c v))
      obtain ⟨h1, h2⟩ := ih PUnit.unit (Function.update m c v) (step + 1) (insert c locW) hτ
      omega

/-- Cardinality of `trueEpochProbeTimes` is at most the number of distinct cells in `Ci` probed
by `t` when counting probe steps: in fact it is at most `t.probes m` and at most the number of
probe steps hitting `Ci`. -/
def epochProbeCount {cells w : ℕ} (Ci : Finset (Fin cells)) :
    ProbeTree cells w Bool → Mem cells w → ℕ
  | .pure _, _ => 0
  | .liftBind (.read c) k, m =>
      (if c ∈ Ci then 1 else 0) + epochProbeCount Ci (k (m c)) m
  | .liftBind (.write c v) k, m =>
      (if c ∈ Ci then 1 else 0) + epochProbeCount Ci (k PUnit.unit) (Function.update m c v)

/-- `trueEpochProbeTimes` has cardinality at most `epochProbeCount`. -/
theorem card_trueEpochProbeTimes_le {cells w : ℕ} (Ci : Finset (Fin cells))
    (t : ProbeTree cells w Bool) (m : Mem cells w) (step : ℕ) (locW : Finset (Fin cells)) :
    (trueEpochProbeTimes Ci t m step locW).card ≤ epochProbeCount Ci t m := by
  induction t generalizing m step locW with
  | pure b => simp [trueEpochProbeTimes, epochProbeCount]
  | liftBind q cont ih =>
    cases q with
    | read c =>
      simp only [trueEpochProbeTimes, epochProbeCount]
      have hih := ih (m c) m (step + 1) locW
      split_ifs with h1 h2
      · exact (Finset.card_insert_le _ _).trans (by omega)
      · exact absurd h1.2 h2
      · exact hih.trans (by omega)
      · exact hih.trans (by omega)
    | write c v =>
      simp only [trueEpochProbeTimes, epochProbeCount]
      exact (ih PUnit.unit (Function.update m c v) (step + 1) (insert c locW)).trans (by omega)

/-- For pairwise disjoint epoch cell sets `C_j`, the sum of `epochProbeCount (C_j)` across `j` is
at most `t.probes m`. -/
theorem sum_epochProbeCount_le_probes {cells w : ℕ} {ι : Type*} (s : Finset ι)
    (C : ι → Finset (Fin cells))
    (hdisj : (s : Set ι).PairwiseDisjoint C)
    (t : ProbeTree cells w Bool) (m : Mem cells w) :
    ∑ j ∈ s, epochProbeCount (C j) t m ≤ t.probes m := by
  induction t generalizing m with
  | pure b => simp [epochProbeCount]
  | liftBind q cont ih =>
    cases q with
    | read c =>
      simp only [epochProbeCount, Finset.sum_add_distrib]
      change _ ≤ 1 + ProbeTree.probes (cont (m c)) m
      have h1 : ∑ j ∈ s, (if c ∈ C j then 1 else 0) ≤ 1 := by
        rw [← Finset.card_filter]
        refine Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ => ?_
        by_contra hne
        exact Finset.disjoint_left.mp (hdisj (Finset.mem_filter.mp hj₁).1
          (Finset.mem_filter.mp hj₂).1 hne) (Finset.mem_filter.mp hj₁).2
          (Finset.mem_filter.mp hj₂).2
      have h2 := ih (m c) m
      omega
    | write c v =>
      simp only [epochProbeCount, Finset.sum_add_distrib]
      change _ ≤ 1 + ProbeTree.probes (cont PUnit.unit) (Function.update m c v)
      have h1 : ∑ j ∈ s, (if c ∈ C j then 1 else 0) ≤ 1 := by
        rw [← Finset.card_filter]
        refine Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ => ?_
        by_contra hne
        exact Finset.disjoint_left.mp (hdisj (Finset.mem_filter.mp hj₁).1
          (Finset.mem_filter.mp hj₂).1 hne) (Finset.mem_filter.mp hj₁).2
          (Finset.mem_filter.mp hj₂).2
      have h2 := ih PUnit.unit (Function.update m c v)
      omega

/-- Alice's simulated execution of `t` given overlay memory `mOverlay`, sampled epoch-`i`
lookup `sample`, and guessed probe-time set `R : Finset ℕ`. Returns `none` (FAIL) if a read
at time `step ∈ R` misses `sample`. -/
def simTrace {cells w : ℕ} (mOverlay : Mem cells w)
    (sample : Fin cells → Option (Fin (2 ^ w))) (R : Finset ℕ) :
    ProbeTree cells w Bool → ℕ → Finset (Fin cells) →
      Option (List (TraceStep cells w) × Bool)
  | .pure b, _, _ => some ([], b)
  | .liftBind (.read c) k, step, locW =>
      if c ∈ locW then
        (simTrace mOverlay sample R (k (mOverlay c)) (step + 1) locW).map fun r =>
          ((false, c, mOverlay c) :: r.1, r.2)
      else if step ∈ R then
        match sample c with
        | none => none
        | some v =>
            (simTrace mOverlay sample R (k v) (step + 1) locW).map fun r =>
              ((false, c, v) :: r.1, r.2)
      else
        (simTrace mOverlay sample R (k (mOverlay c)) (step + 1) locW).map fun r =>
          ((false, c, mOverlay c) :: r.1, r.2)
  | .liftBind (.write c v) k, step, locW =>
      (simTrace (Function.update mOverlay c v) sample R (k PUnit.unit)
        (step + 1) (insert c locW)).map fun r =>
        ((true, c, v) :: r.1, r.2)

/-- Bob's verification of Alice's transcript `tr` against the true epoch-`i` cell set `Ci`,
the set of all updated cells `updatedCells`, their final values `updatedVal`, and Alice's
guessed timestamps `R`. Checks only `U`-known data (never needs `vecS`). -/
def bobVerifyTrace {cells w : ℕ} (Ci updatedCells : Finset (Fin cells))
    (updatedVal : Fin cells → Fin (2 ^ w)) (R : Finset ℕ) :
    List (TraceStep cells w) → ℕ → Finset (Fin cells) → Bool
  | [], _, _ => true
  | (isW, c, v) :: rest, step, locW =>
      if isW then
        bobVerifyTrace Ci updatedCells updatedVal R rest (step + 1) (insert c locW)
      else if c ∈ locW then
        bobVerifyTrace Ci updatedCells updatedVal R rest (step + 1) locW
      else
        decide (step ∈ R ↔ c ∈ Ci) &&
        decide (c ∈ updatedCells → v = updatedVal c) &&
        bobVerifyTrace Ci updatedCells updatedVal R rest (step + 1) locW

/-- Any successful `simTrace` has transcript length at most `t.depth`. -/
theorem simTrace_length_le {cells w : ℕ} (mOverlay : Mem cells w)
    (sample : Fin cells → Option (Fin (2 ^ w))) (R : Finset ℕ)
    (t : ProbeTree cells w Bool) (step : ℕ) (locW : Finset (Fin cells))
    (tr : List (TraceStep cells w)) (zOut : Bool)
    (hsim : simTrace mOverlay sample R t step locW = some (tr, zOut)) :
    tr.length ≤ t.depth := by
  induction t generalizing mOverlay step locW tr zOut with
  | pure b =>
    simp only [simTrace, Option.some.injEq, Prod.mk.injEq] at hsim
    rw [← hsim.1]; simp
  | liftBind q cont ih =>
    cases q with
    | read c =>
      simp only [simTrace] at hsim
      change tr.length ≤ Finset.univ.sup (fun v => ProbeTree.depth (cont v)) + 1
      by_cases hloc : c ∈ locW
      · simp only [hloc, ↓reduceIte, Option.map_eq_some_iff] at hsim
        obtain ⟨⟨tr', z'⟩, hsim', heq⟩ := hsim
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        have h1 := ih (mOverlay c) mOverlay (step + 1) locW tr' z' hsim'
        have h2 : ProbeTree.depth (cont (mOverlay c)) ≤
            Finset.univ.sup (fun v => ProbeTree.depth (cont v)) :=
          Finset.le_sup (f := fun v => ProbeTree.depth (cont v)) (Finset.mem_univ _)
        rw [List.length_cons]
        exact Nat.add_le_add_right (h1.trans h2) 1
      · simp only [hloc, ↓reduceIte] at hsim
        by_cases hR : step ∈ R
        · simp only [hR, ↓reduceIte] at hsim
          cases hsc : sample c with
          | none => simp [hsc] at hsim
          | some v =>
            simp only [hsc, Option.map_eq_some_iff] at hsim
            obtain ⟨⟨tr', z'⟩, hsim', heq⟩ := hsim
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
            have h1 := ih v mOverlay (step + 1) locW tr' z' hsim'
            have h2 : ProbeTree.depth (cont v) ≤
                Finset.univ.sup (fun v => ProbeTree.depth (cont v)) :=
              Finset.le_sup (f := fun v => ProbeTree.depth (cont v)) (Finset.mem_univ _)
            rw [List.length_cons]
            exact Nat.add_le_add_right (h1.trans h2) 1
        · simp only [hR, ↓reduceIte, Option.map_eq_some_iff] at hsim
          obtain ⟨⟨tr', z'⟩, hsim', heq⟩ := hsim
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          have h1 := ih (mOverlay c) mOverlay (step + 1) locW tr' z' hsim'
          have h2 : ProbeTree.depth (cont (mOverlay c)) ≤
              Finset.univ.sup (fun v => ProbeTree.depth (cont v)) :=
            Finset.le_sup (f := fun v => ProbeTree.depth (cont v)) (Finset.mem_univ _)
          rw [List.length_cons]
          exact Nat.add_le_add_right (h1.trans h2) 1
    | write c v =>
      simp only [simTrace, Option.map_eq_some_iff] at hsim
      obtain ⟨⟨tr', z'⟩, hsim', heq⟩ := hsim
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      change ((true, c, v) :: tr').length ≤ ProbeTree.depth (cont PUnit.unit) + 1
      have h1 :=
        ih PUnit.unit (Function.update mOverlay c v) (step + 1) (insert c locW) tr' z' hsim'
      simp only [List.length_cons]; omega

/-- **Verification Soundness (generalized over `locW`)**: Any simulated trace passing
`bobVerifyTrace` equals the true execution `probeTrace t mFinal`. -/
theorem simTrace_verify_sound_gen {cells w : ℕ}
    (Ci updatedCells : Finset (Fin cells)) (updatedVal : Fin cells → Fin (2 ^ w))
    (sample : Fin cells → Option (Fin (2 ^ w))) (R : Finset ℕ)
    (t : ProbeTree cells w Bool) (mOverlay mFinal : Mem cells w)
    (step : ℕ) (locW : Finset (Fin cells))
    (tr : List (TraceStep cells w)) (zOut : Bool)
    (hupd : ∀ c ∈ updatedCells, c ∉ locW → updatedVal c = mFinal c)
    (hsamp : ∀ c v, c ∉ locW → sample c = some v → c ∈ Ci ∧ v = mFinal c)
    (hover : ∀ c, c ∉ Ci ∨ c ∈ locW → mOverlay c = mFinal c)
    (hsim : simTrace mOverlay sample R t step locW = some (tr, zOut))
    (hver : bobVerifyTrace Ci updatedCells updatedVal R tr step locW = true) :
    (tr, zOut) = probeTrace t mFinal := by
  induction t generalizing mOverlay mFinal step locW tr zOut with
  | pure b =>
    simp only [simTrace, Option.some.injEq, Prod.mk.injEq] at hsim
    rw [← hsim.1, ← hsim.2]; rfl
  | liftBind q cont ih =>
    cases q with
    | read c =>
      simp only [simTrace] at hsim
      by_cases hloc : c ∈ locW
      · simp only [hloc, ↓reduceIte, Option.map_eq_some_iff] at hsim
        obtain ⟨⟨tr', z'⟩, hsim', heq⟩ := hsim
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        have hc : mOverlay c = mFinal c := hover c (Or.inr hloc)
        have hih := ih (mOverlay c) mOverlay mFinal (step + 1) locW tr' z' hupd hsamp hover hsim'
          (by simpa [bobVerifyTrace, hloc] using hver)
        rw [hc] at hih
        simp only [probeTrace, hc]
        rw [← hih]
      · simp only [hloc, ↓reduceIte] at hsim
        by_cases hR : step ∈ R
        · simp only [hR, ↓reduceIte] at hsim
          cases hsc : sample c with
          | none => simp [hsc] at hsim
          | some v =>
            simp only [hsc, Option.map_eq_some_iff] at hsim
            obtain ⟨⟨tr', z'⟩, hsim', heq⟩ := hsim
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
            obtain ⟨_, hv⟩ := hsamp c v hloc hsc
            simp only [bobVerifyTrace, Bool.false_eq_true, ↓reduceIte, hloc,
              Bool.and_eq_true] at hver
            have hih := ih v mOverlay mFinal (step + 1) locW tr' z' hupd hsamp hover hsim' hver.2
            rw [hv] at hih
            simp only [probeTrace, hv]
            rw [← hih]
        · simp only [hR, ↓reduceIte, Option.map_eq_some_iff] at hsim
          obtain ⟨⟨tr', z'⟩, hsim', heq⟩ := hsim
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          simp only [bobVerifyTrace, Bool.false_eq_true, ↓reduceIte, hloc, Bool.and_eq_true,
            decide_eq_true_eq] at hver
          have hnotCi : c ∉ Ci := fun hci => hR (hver.1.1.mpr hci)
          have hc : mOverlay c = mFinal c := hover c (Or.inl hnotCi)
          have hih := ih (mOverlay c) mOverlay mFinal (step + 1) locW tr' z' hupd hsamp hover
            hsim' hver.2
          rw [hc] at hih
          simp only [probeTrace, hc]
          rw [← hih]
    | write c v =>
      simp only [simTrace, Option.map_eq_some_iff] at hsim
      obtain ⟨⟨tr', z'⟩, hsim', heq⟩ := hsim
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      simp only [bobVerifyTrace, ↓reduceIte] at hver
      have hupd' : ∀ c' ∈ updatedCells, c' ∉ insert c locW →
          updatedVal c' = Function.update mFinal c v c' := by
        intro c' hc' hnot
        have hne : c' ≠ c := fun h => hnot (h ▸ Finset.mem_insert_self c locW)
        rw [Function.update_of_ne hne]
        exact hupd c' hc' fun h => hnot (Finset.mem_insert_of_mem h)
      have hsamp' : ∀ c' v', c' ∉ insert c locW → sample c' = some v' →
          c' ∈ Ci ∧ v' = Function.update mFinal c v c' := by
        intro c' v' hnot hs'
        have hne : c' ≠ c := fun h => hnot (h ▸ Finset.mem_insert_self c locW)
        rw [Function.update_of_ne hne]
        exact hsamp c' v' (fun h => hnot (Finset.mem_insert_of_mem h)) hs'
      have hover' : ∀ c', c' ∉ Ci ∨ c' ∈ insert c locW →
          Function.update mOverlay c v c' = Function.update mFinal c v c' := by
        intro c' h'
        by_cases hcc : c' = c
        · subst hcc; simp
        · rw [Function.update_of_ne hcc, Function.update_of_ne hcc]
          rcases h' with h1 | h2
          · exact hover c' (Or.inl h1)
          · exact hover c' (Or.inr ((Finset.mem_insert.mp h2).resolve_left hcc))
      have hih := ih PUnit.unit (Function.update mOverlay c v) (Function.update mFinal c v)
        (step + 1) (insert c locW) tr' z' hupd' hsamp' hover' hsim' hver
      simp only [probeTrace]
      rw [← hih]

/-- Set of cells in `Ci` read by `t` on memory `m` before being locally written (so `sample` is
actually queried on them during `simTrace`). -/
def trueEpochReadCells {cells w : ℕ} (Ci : Finset (Fin cells))
    (t : ProbeTree cells w Bool) (m : Mem cells w) (locW : Finset (Fin cells)) :
    Finset (Fin cells) :=
  match t with
  | .pure _ => ∅
  | .liftBind (.read c) cont =>
    if c ∈ locW then trueEpochReadCells Ci (cont (m c)) m locW
    else if c ∈ Ci then
      insert c (trueEpochReadCells Ci (cont (m c)) m locW)
    else trueEpochReadCells Ci (cont (m c)) m locW
  | .liftBind (.write c v) cont =>
    trueEpochReadCells Ci (cont PUnit.unit) (Function.update m c v) (insert c locW)

/-- Every cell in `trueEpochReadCells` belongs to `Ci` and is not in `locW`. -/
theorem mem_trueEpochReadCells_spec {cells w : ℕ} (Ci : Finset (Fin cells))
    (t : ProbeTree cells w Bool) (m : Mem cells w) (locW : Finset (Fin cells))
    {c : Fin cells} (hc : c ∈ trueEpochReadCells Ci t m locW) :
    c ∈ Ci ∧ c ∉ locW := by
  induction t generalizing m locW with
  | pure _ => simp [trueEpochReadCells] at hc
  | liftBind q cont ih =>
    cases q with
    | read c' =>
      simp only [trueEpochReadCells] at hc
      split_ifs at hc with h1 h2
      · exact ih (m c') m locW hc
      · rcases Finset.mem_insert.mp hc with rfl | hrest
        · exact ⟨h2, h1⟩
        · exact ih (m c') m locW hrest
      · exact ih (m c') m locW hc
    | write c' v' =>
      simp only [trueEpochReadCells] at hc
      have h := ih PUnit.unit (Function.update m c' v') (insert c' locW) hc
      exact ⟨h.1, fun hmem => h.2 (Finset.mem_insert_of_mem hmem)⟩

/-- Cardinality of `trueEpochReadCells` is at most `(trueEpochProbeTimes ...).card`. -/
theorem card_trueEpochReadCells_le {cells w : ℕ} (Ci : Finset (Fin cells))
    (t : ProbeTree cells w Bool) (m : Mem cells w) (step : ℕ) (locW : Finset (Fin cells)) :
    (trueEpochReadCells Ci t m locW).card ≤ (trueEpochProbeTimes Ci t m step locW).card := by
  induction t generalizing m step locW with
  | pure _ => simp [trueEpochReadCells, trueEpochProbeTimes]
  | liftBind q cont ih =>
    cases q with
    | read c =>
      by_cases h1 : c ∈ locW
      · simp only [trueEpochReadCells, trueEpochProbeTimes, h1, ↓reduceIte, not_true_eq_false,
          false_and]
        exact ih (m c) m (step + 1) locW
      · by_cases h2 : c ∈ Ci
        · simp only [trueEpochReadCells, trueEpochProbeTimes, h1, h2, ↓reduceIte,
            not_false_eq_true, and_self]
          have hnot : step ∉ trueEpochProbeTimes Ci (cont (m c)) m (step + 1) locW := by
            intro hmem
            have hb := (mem_trueEpochProbeTimes_bounds Ci _ m (step + 1) locW hmem).1
            omega
          rw [Finset.card_insert_of_notMem hnot]
          exact (Finset.card_insert_le _ _).trans
            (Nat.add_le_add_right (ih (m c) m (step + 1) locW) 1)
        · simp only [trueEpochReadCells, trueEpochProbeTimes, h1, h2, ↓reduceIte, and_false]
          exact ih (m c) m (step + 1) locW
    | write c v =>
      exact ih PUnit.unit (Function.update m c v) (step + 1) (insert c locW)

private theorem simTrace_insert_step_eq {cells w : ℕ}
    (mOverlay : Mem cells w) (sample : Fin cells → Option (Fin (2 ^ w)))
    (step : ℕ) (R : Finset ℕ) (t' : ProbeTree cells w Bool) (s' : ℕ) (locW : Finset (Fin cells))
    (hs' : step < s') :
    simTrace mOverlay sample (insert step R) t' s' locW =
      simTrace mOverlay sample R t' s' locW := by
  induction t' generalizing mOverlay s' locW with
  | pure _ => rfl
  | liftBind q' cont' ih' =>
    cases q' with
    | read c' =>
      simp only [simTrace]
      by_cases hl' : c' ∈ locW
      · simp only [hl', ↓reduceIte, ih' _ _ (s' + 1) locW (by omega)]
      · simp only [hl', ↓reduceIte, Finset.mem_insert, show s' ≠ step by omega, false_or]
        split_ifs
        · cases sample c' <;> simp [ih' _ _ (s' + 1) locW (by omega)]
        · simp [ih' _ _ (s' + 1) locW (by omega)]
    | write c' v' =>
      simp only [simTrace, ih' _ _ (s' + 1) (insert c' locW) (by omega)]

/-- **Verification Completeness**: When Alice guesses `R = trueEpochProbeTimes ...`
and `sample` contains all `trueEpochReadCells Ci t mFinal locW`, `simTrace` returns
`some (probeTrace t mFinal)` and passes `bobVerifyTrace`. -/
theorem simTrace_verify_complete {cells w : ℕ}
    (Ci updatedCells : Finset (Fin cells)) (updatedVal : Fin cells → Fin (2 ^ w))
    (sample : Fin cells → Option (Fin (2 ^ w)))
    (t : ProbeTree cells w Bool) (mOverlay mFinal : Mem cells w)
    (step : ℕ) (locW : Finset (Fin cells))
    (hupd : ∀ c ∈ updatedCells, c ∉ locW → updatedVal c = mFinal c)
    (hsamp_hit : ∀ c ∈ trueEpochReadCells Ci t mFinal locW, sample c = some (mFinal c))
    (hover : ∀ c, c ∉ Ci ∨ c ∈ locW → mOverlay c = mFinal c) :
    simTrace mOverlay sample (trueEpochProbeTimes Ci t mFinal step locW) t step locW =
      some (probeTrace t mFinal) ∧
    bobVerifyTrace Ci updatedCells updatedVal
      (trueEpochProbeTimes Ci t mFinal step locW) (probeTrace t mFinal).1 step locW = true := by
  induction t generalizing mOverlay mFinal step locW with
  | pure b =>
    simp [simTrace, probeTrace, bobVerifyTrace]
  | liftBind q cont ih =>
    cases q with
    | read c =>
      have hsamp_sub : ∀ c' ∈ trueEpochReadCells Ci (cont (mFinal c)) mFinal locW,
          sample c' = some (mFinal c') := by
        intro c' hc'
        apply hsamp_hit
        simp only [trueEpochReadCells]
        split_ifs
        · exact hc'
        · exact Finset.mem_insert_of_mem hc'
        · exact hc'
      have hih := ih (mFinal c) mOverlay mFinal (step + 1) locW hupd hsamp_sub hover
      -- Show `trueEpochProbeTimes` at `step` is not in the tail `rest`.
      have hnot_rest : step ∉ trueEpochProbeTimes Ci (cont (mFinal c)) mFinal (step + 1) locW := by
        intro hmem
        have hb := (mem_trueEpochProbeTimes_bounds Ci _ mFinal (step + 1) locW hmem).1
        omega
      by_cases hloc : c ∈ locW
      · have hc : mOverlay c = mFinal c := hover c (Or.inr hloc)
        have hR_eq : trueEpochProbeTimes Ci (.liftBind (.read c) cont) mFinal step locW =
            trueEpochProbeTimes Ci (cont (mFinal c)) mFinal (step + 1) locW := by
          simp [trueEpochProbeTimes, hloc]
        rw [hR_eq]
        simp only [simTrace, hloc, ↓reduceIte, hc, hih.1, Option.map_some, probeTrace,
          bobVerifyTrace, Bool.false_eq_true, hih.2, and_self]
      · by_cases hci : c ∈ Ci
        · have hR_eq : trueEpochProbeTimes Ci (.liftBind (.read c) cont) mFinal step locW =
              insert step (trueEpochProbeTimes Ci (cont (mFinal c)) mFinal (step + 1) locW) := by
            simp [trueEpochProbeTimes, hloc, hci]
          have hsc : sample c = some (mFinal c) := by
            apply hsamp_hit
            simp [trueEpochReadCells, hloc, hci]
          have hsim_eq := simTrace_insert_step_eq mOverlay sample step
            (trueEpochProbeTimes Ci (cont (mFinal c)) mFinal (step + 1) locW)
            (cont (mFinal c)) (step + 1) locW (by omega)
          have hver_eq : ∀ (tr' : List (TraceStep cells w)) (s' : ℕ) (lW : Finset (Fin cells)),
              step < s' →
              bobVerifyTrace Ci updatedCells updatedVal
                (insert step (trueEpochProbeTimes Ci (cont (mFinal c)) mFinal (step + 1) locW))
                tr' s' lW =
              bobVerifyTrace Ci updatedCells updatedVal
                (trueEpochProbeTimes Ci (cont (mFinal c)) mFinal (step + 1) locW) tr' s' lW := by
            intro tr' s' lW hs'
            induction tr' generalizing s' lW with
            | nil => rfl
            | cons e rest ih' =>
              rcases e with ⟨isW, c', v'⟩
              simp only [bobVerifyTrace]
              split_ifs
              · exact ih' (s' + 1) (insert c' lW) (by omega)
              · exact ih' (s' + 1) lW (by omega)
              · simp only [Finset.mem_insert, show s' ≠ step by omega, false_or,
                  ih' (s' + 1) lW (by omega)]
          rw [hR_eq]
          simp only [simTrace, hloc, ↓reduceIte, Finset.mem_insert_self, hsc, hsim_eq, hih.1,
            Option.map_some, probeTrace, bobVerifyTrace, Bool.false_eq_true, hci, decide_true,
            Bool.true_and, Bool.and_eq_true, decide_eq_true_eq,
            hver_eq _ (step + 1) locW (by omega), hih.2, and_true]
          exact ⟨trivial, fun hc_upd => (hupd c hc_upd hloc).symm⟩
        · have hc : mOverlay c = mFinal c := hover c (Or.inl hci)
          have hR_eq : trueEpochProbeTimes Ci (.liftBind (.read c) cont) mFinal step locW =
              trueEpochProbeTimes Ci (cont (mFinal c)) mFinal (step + 1) locW := by
            simp [trueEpochProbeTimes, hloc, hci]
          rw [hR_eq]
          simp only [simTrace, hloc, ↓reduceIte, hnot_rest, hc, hih.1, Option.map_some, probeTrace,
            bobVerifyTrace, Bool.false_eq_true, hci, decide_true, Bool.true_and, Bool.and_eq_true,
            decide_eq_true_eq, hih.2, and_true]
          exact ⟨trivial, fun hc_upd => (hupd c hc_upd hloc).symm⟩
    | write c v =>
      have hupd' : ∀ c' ∈ updatedCells, c' ∉ insert c locW →
          updatedVal c' = Function.update mFinal c v c' := by
        intro c' hc' hnot
        have hne : c' ≠ c := fun h => hnot (h ▸ Finset.mem_insert_self c locW)
        rw [Function.update_of_ne hne]
        exact hupd c' hc' fun h => hnot (Finset.mem_insert_of_mem h)
      have hsamp' : ∀ c' ∈ trueEpochReadCells Ci (cont PUnit.unit)
            (Function.update mFinal c v) (insert c locW),
          sample c' = some (Function.update mFinal c v c') := by
        intro c' hc'
        have hnot := (mem_trueEpochReadCells_spec Ci _ _ _ hc').2
        have hne : c' ≠ c := fun h => hnot (h ▸ Finset.mem_insert_self c locW)
        rw [Function.update_of_ne hne]
        exact hsamp_hit c' hc'
      have hover' : ∀ c', c' ∉ Ci ∨ c' ∈ insert c locW →
          Function.update mOverlay c v c' = Function.update mFinal c v c' := by
        intro c' h'
        by_cases hcc : c' = c
        · subst hcc; simp
        · rw [Function.update_of_ne hcc, Function.update_of_ne hcc]
          rcases h' with h1 | h2
          · exact hover c' (Or.inl h1)
          · exact hover c' (Or.inr ((Finset.mem_insert.mp h2).resolve_left hcc))
      have hih := ih PUnit.unit (Function.update mOverlay c v) (Function.update mFinal c v)
        (step + 1) (insert c locW) hupd' hsamp' hover'
      simp only [trueEpochProbeTimes, simTrace, hih.1, Option.map_some, probeTrace,
        bobVerifyTrace, ↓reduceIte, hih.2, and_self]

/-! ### Chronogram Epoch Decomposition of a Multiphase Data Structure -/

/-- Sum of geometric epoch sizes `∑_{k=1}^ℓ β^k`. -/
@[expose] def totalEpochSize (β ℓ : ℕ) : ℕ :=
  ∑ k ∈ Finset.range ℓ, β ^ (k + 1)

/-- Reflected indexing of `totalEpochSize`: `∑_{k < ℓ} β^{ℓ - k} = totalEpochSize β ℓ`. -/
theorem totalEpochSize_eq_sum_reflect (β ℓ : ℕ) :
    ∑ k ∈ Finset.range ℓ, β ^ (ℓ - k) = totalEpochSize β ℓ := by
  rw [totalEpochSize, ← Finset.sum_range_reflect (fun k => β ^ (k + 1)) ℓ]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range.mp hk
  congr 1; omega

/-- Size of epoch `i ∈ {1, ..., ℓ}` is `β ^ i`. -/
def epochSize (β i : ℕ) : ℕ :=
  β ^ i

/-- Segment `j` of `updateOps X` in the Chronogram decomposition with `ℓ + 1` segments:
* Segment `0`: oldest `n - totalEpochSize β ℓ` updates (prefix before Epoch `ℓ`).
* Segment `j` (`1 ≤ j ≤ ℓ`): Chronogram Epoch `i = ℓ + 1 - j` of size `β ^ (ℓ + 1 - j)`. -/
def chronogramSeg {n : ℕ} (β ℓ : ℕ) (X : BitString n) (j : ℕ) : List (MultiphaseUpdateOp n) :=
  let ops := updateOps X
  let rem := n - totalEpochSize β ℓ
  if j = 0 then ops.take rem
  else if j ≤ ℓ then
    let start := rem + ∑ k ∈ Finset.range (j - 1), β ^ (ℓ - k)
    (ops.drop start).take (β ^ (ℓ + 1 - j))
  else []

/-- Sum of segment lengths for `j < ℓ + 1` equals `n` when `totalEpochSize β ℓ ≤ n`. -/
theorem chronogramSeg_flatMap {n : ℕ} (β ℓ : ℕ) (h : totalEpochSize β ℓ ≤ n) (X : BitString n) :
    (List.range (ℓ + 1)).flatMap (chronogramSeg β ℓ X) = updateOps X := by
  set ops := updateOps X
  have hlen : ops.length = n := updateOps_length X
  set rem := n - totalEpochSize β ℓ
  -- Prove by induction on `r ≤ ℓ` that `flatMap (range (r + 1))` equals `ops.take (rem + ∑ ...)`.
  have hpref : ∀ r ≤ ℓ,
      (List.range (r + 1)).flatMap (chronogramSeg β ℓ X) =
        ops.take (rem + ∑ k ∈ Finset.range r, β ^ (ℓ - k)) := by
    intro r hr
    induction r with
    | zero =>
      simp [chronogramSeg, ops, rem]
    | succ r ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ih (by omega)]
      have hseg : chronogramSeg β ℓ X (r + 1) =
          (ops.drop (rem + ∑ k ∈ Finset.range r, β ^ (ℓ - k))).take (β ^ (ℓ - r)) := by
        simp [chronogramSeg, show r + 1 ≤ ℓ by omega, show ℓ + 1 - (r + 1) = ℓ - r by omega,
          ops, rem]
      rw [hseg, ← List.take_add, Finset.sum_range_succ, ← Nat.add_assoc]
  rw [hpref ℓ le_rfl]
  have hsum : ∑ k ∈ Finset.range ℓ, β ^ (ℓ - k) = totalEpochSize β ℓ :=
    totalEpochSize_eq_sum_reflect β ℓ
  have htake_eq : ops.take n = ops := by
    conv_lhs => arg 1; rw [← hlen]
    exact List.take_length
  rw [hsum, Nat.sub_add_cancel h, htake_eq]

/-- Length of segment `j` (`1 ≤ j ≤ ℓ`) is `β ^ (ℓ + 1 - j)` when `totalEpochSize β ℓ ≤ n`. -/
theorem chronogramSeg_length {n : ℕ} (β ℓ : ℕ) (h : totalEpochSize β ℓ ≤ n) (X : BitString n)
    {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ ℓ) :
    (chronogramSeg β ℓ X j).length = β ^ (ℓ + 1 - j) := by
  have hlen : (updateOps X).length = n := updateOps_length X
  simp only [chronogramSeg, show j ≠ 0 by omega, ↓reduceIte, hj2, List.length_take,
    List.length_drop, hlen]
  have hsum_le : ∑ k ∈ Finset.range (j - 1), β ^ (ℓ - k) + β ^ (ℓ + 1 - j) ≤
      totalEpochSize β ℓ := by
    have hsum_eq : ∑ k ∈ Finset.range j, β ^ (ℓ - k) =
        ∑ k ∈ Finset.range (j - 1), β ^ (ℓ - k) + β ^ (ℓ + 1 - j) := by
      have hjp : j = (j - 1) + 1 := by omega
      conv_lhs => rw [hjp, Finset.sum_range_succ]
      congr 1; congr 1; omega
    rw [← hsum_eq, ← totalEpochSize_eq_sum_reflect β ℓ]
    exact Finset.sum_le_sum_of_subset (Finset.range_mono hj2)
  omega

/-- Segment `j` (`j < j₀`) depends only on the first `rem + ∑_{k < j₀ - 1} β ^ (ℓ - k)` bits
of `X`. -/
theorem chronogramSeg_eq_of_prefix {n : ℕ} (β ℓ : ℕ) (X X' : BitString n) {j₀ : ℕ}
    (hj₀1 : 1 ≤ j₀) (hj₀2 : j₀ ≤ ℓ)
    (hpref : ∀ idx : Fin n, idx.1 < (n - totalEpochSize β ℓ) +
        ∑ k ∈ Finset.range (j₀ - 1), β ^ (ℓ - k) → X idx = X' idx) :
    ∀ k < j₀, chronogramSeg β ℓ X k = chronogramSeg β ℓ X' k := by
  intro k hk
  have htake : (updateOps X).take ((n - totalEpochSize β ℓ) +
      ∑ r ∈ Finset.range (j₀ - 1), β ^ (ℓ - r)) =
      (updateOps X').take ((n - totalEpochSize β ℓ) +
      ∑ r ∈ Finset.range (j₀ - 1), β ^ (ℓ - r)) := by
    apply List.ext_getElem
    · simp only [List.length_take, updateOps_length]
    · intro idx h1 h2
      simp only [List.getElem_take]
      rw [updateOps_getElem, updateOps_getElem]
      have hlt : idx < (n - totalEpochSize β ℓ) + ∑ r ∈ Finset.range (j₀ - 1), β ^ (ℓ - r) := by
        simp only [List.length_take, updateOps_length] at h1
        exact lt_of_lt_of_le h1 (Nat.min_le_left _ _)
      have hn : idx < n := by
        simp only [List.length_take, updateOps_length] at h1
        exact lt_of_lt_of_le h1 (Nat.min_le_right _ _)
      exact Prod.ext rfl (hpref ⟨idx, hn⟩ hlt)
  by_cases hk0 : k = 0
  · subst hk0
    simp only [chronogramSeg, ↓reduceIte]
    have hle : n - totalEpochSize β ℓ ≤
        (n - totalEpochSize β ℓ) + ∑ r ∈ Finset.range (j₀ - 1), β ^ (ℓ - r) := Nat.le_add_right _ _
    have htake2 : ∀ ops : List (MultiphaseUpdateOp n),
        ops.take (n - totalEpochSize β ℓ) =
          (ops.take ((n - totalEpochSize β ℓ) + ∑ r ∈ Finset.range (j₀ - 1), β ^ (ℓ - r))).take
            (n - totalEpochSize β ℓ) := fun ops => by
      rw [List.take_take, Nat.min_eq_left hle]
    rw [htake2 (updateOps X), htake, ← htake2 (updateOps X')]
  · simp only [chronogramSeg, hk0, ↓reduceIte, show k ≤ ℓ by omega]
    set s := (n - totalEpochSize β ℓ) + ∑ r ∈ Finset.range (k - 1), β ^ (ℓ - r)
    set L := (n - totalEpochSize β ℓ) + ∑ r ∈ Finset.range (j₀ - 1), β ^ (ℓ - r)
    have hsL : s + β ^ (ℓ + 1 - k) ≤ L := by
      have hstep : ∑ r ∈ Finset.range k, β ^ (ℓ - r) =
          ∑ r ∈ Finset.range (k - 1), β ^ (ℓ - r) + β ^ (ℓ + 1 - k) := by
        have hkp : k = (k - 1) + 1 := by omega
        conv_lhs => rw [hkp, Finset.sum_range_succ]
        congr 1; congr 1; omega
      have hsub : ∑ r ∈ Finset.range k, β ^ (ℓ - r) ≤
          ∑ r ∈ Finset.range (j₀ - 1), β ^ (ℓ - r) :=
        Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
      omega
    have hslice : ∀ ops : List (MultiphaseUpdateOp n),
        (ops.drop s).take (β ^ (ℓ + 1 - k)) = ((ops.take L).drop s).take (β ^ (ℓ + 1 - k)) := by
      intro ops
      rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
    rw [hslice (updateOps X), htake, ← hslice (updateOps X')]

/-! ### Geometric series and sampling helper bounds -/

/-- Geometric series bound: for `β ≥ 2`, `∑_{k=1}^{i-1} β^k ≤ β^i / (β - 1)`. -/
theorem sum_pow_lt_div (β i : ℕ) (hβ : 2 ≤ β) :
    (∑ k ∈ Finset.range (i - 1), β ^ (k + 1)) * (β - 1) ≤ β ^ i := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp
  · have hgeom : (∑ k ∈ Finset.range (i - 1), β ^ k) * (β - 1) + 1 = β ^ (i - 1) := by
      have hz : ((∑ k ∈ Finset.range (i - 1), (β : ℤ) ^ k) * ((β : ℤ) - 1)) =
          (β : ℤ) ^ (i - 1) - 1 := geom_sum_mul (β : ℤ) (i - 1)
      have hcast : (((∑ k ∈ Finset.range (i - 1), β ^ k) * (β - 1) + 1 : ℕ) : ℤ) =
          ((β ^ (i - 1) : ℕ) : ℤ) := by
        push_cast [Nat.cast_sub (by omega : 1 ≤ β)]
        linarith
      exact_mod_cast hcast
    have hshift : ∑ k ∈ Finset.range (i - 1), β ^ (k + 1) =
        β * ∑ k ∈ Finset.range (i - 1), β ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hpow : β * β ^ (i - 1) = β ^ i := by
      rw [← pow_succ', Nat.sub_add_cancel hi]
    rw [hshift, mul_assoc]
    calc β * ((∑ k ∈ Finset.range (i - 1), β ^ k) * (β - 1))
        ≤ β * β ^ (i - 1) := Nat.mul_le_mul_left β (by omega)
      _ = β ^ i := hpow

/-- Product-of-Bernoulli inclusion probability: sampling each element of a finite set `S`
independently with probability `p ∈ [0, 1]` includes all elements of a subset `T ⊆ S` with
probability `p ^ T.card`. -/
theorem bernoulli_subset_prob {ι : Type*} [Fintype ι]
    (T : Finset ι) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ((pi fun _ : ι => bernoulliPMF p hp0 hp1).toOuterMeasure
      {x : ι → Bool | ∀ c ∈ T, x c = true}).toReal = p ^ T.card := by
  classical
  set μ := pi fun _ : ι => bernoulliPMF p hp0 hp1
  have hsum : (μ.toOuterMeasure {x : ι → Bool | ∀ c ∈ T, x c = true}).toReal =
      ∑ x : ι → Bool, ∏ c : ι,
        ((bernoulliPMF p hp0 hp1 (x c)).toReal * (if c ∈ T → x c = true then 1 else 0)) := by
    rw [toOuterMeasure_apply_toReal]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hμ : (μ x).toReal = ∏ c : ι, (bernoulliPMF p hp0 hp1 (x c)).toReal := by
      rw [pi_apply, ENNReal.toReal_prod]
    rw [Finset.prod_mul_distrib, ← hμ]
    by_cases hx : ∀ c ∈ T, x c = true
    · have hprod : ∏ c : ι, (if c ∈ T → x c = true then (1 : ℝ) else 0) = 1 :=
        Finset.prod_eq_one fun c _ => by
          split_ifs with hc
          · rfl
          · exact absurd (hx c) hc
      rw [hprod, mul_one]
      split_ifs with h
      · rfl
      · exact absurd hx h
    · have hx' : ∃ c ∈ T, x c ≠ true := by simpa using hx
      obtain ⟨c₀, hc₀T, hc₀f⟩ := hx'
      have hprod : ∏ c : ι, (if c ∈ T → x c = true then (1 : ℝ) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ c₀) (by
          split_ifs with hc
          · exact absurd (hc hc₀T) hc₀f
          · rfl)
      rw [hprod, mul_zero]
      split_ifs with h
      · exact absurd h hx
      · rfl
  rw [hsum, ← Fintype.prod_sum (fun (c : ι) (b : Bool) =>
    (bernoulliPMF p hp0 hp1 b).toReal * (if c ∈ T → b = true then 1 else 0))]
  have hcoord (c : ι) :
      ∑ b : Bool, (bernoulliPMF p hp0 hp1 b).toReal * (if c ∈ T → b = true then 1 else 0) =
        if c ∈ T then p else 1 := by
    rw [Fintype.sum_bool]
    by_cases hc : c ∈ T <;> simp [hc]
  simp_rw [hcoord]
  simp

/-- Chernoff tail bound on a subset `S` of i.i.d. `Ber(p)` coordinates: if `|S| ≤ N` and
`0 < p < 1/3`, the probability that more than `⌊2 p N⌋` elements of `S` are sampled is at most
`exp(-(2 ln 2 - 1) * p * N)`. -/
theorem bernoulli_subset_card_gt_le {ι : Type*} [Fintype ι]
    (S : Finset ι) {N : ℕ} (hSN : S.card ≤ N) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 3) :
    ((pi fun _ : ι => bernoulliPMF p hp0.le (by linarith)).toOuterMeasure
      {x : ι → Bool | Nat.floor (2 * p * (N : ℝ)) < (S.filter fun c => x c = true).card}).toReal ≤
      Real.exp (-(2 * Real.log 2 - 1) * p * (N : ℝ)) := by
  classical
  set μ := pi fun _ : ι => bernoulliPMF p hp0.le (by linarith)
  set M := S.card
  by_cases hbound : (M : ℝ) ≤ 2 * p * (N : ℝ)
  · have hzero : (μ.toOuterMeasure
        {x : ι → Bool | Nat.floor (2 * p * (N : ℝ)) < (S.filter fun c => x c = true).card}).toReal =
        0 := by
      rw [toOuterMeasure_apply_toReal]
      refine Finset.sum_eq_zero fun x _ => ?_
      have hnot : ¬(Nat.floor (2 * p * (N : ℝ)) < (S.filter fun c => x c = true).card) := by
        rw [not_lt]
        have hcard : (S.filter fun c => x c = true).card ≤ M := Finset.card_filter_le _ _
        have hR : ((S.filter fun c => x c = true).card : ℝ) ≤ 2 * p * (N : ℝ) :=
          (Nat.cast_le.mpr hcard).trans hbound
        exact Nat.le_floor hR
      simp [hnot]
    rw [hzero]
    positivity
  · push Not at hbound
    have hM_pos : 0 < M := by
      by_contra h0
      have hM0 : M = 0 := Nat.eq_zero_of_not_pos h0
      have hnonneg : (0 : ℝ) ≤ 2 * p * (N : ℝ) := by positivity
      rw [hM0, Nat.cast_zero] at hbound
      linarith
    have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
    let eS : {c // c ∈ S} ≃ Fin M := S.equivFin
    let emb : Fin M ↪ ι :=
      ⟨fun i => (eS.symm i).1, fun _ _ h => eS.symm.injective (Subtype.ext h)⟩
    let μM : PMF (Fin M → Bool) := pi fun _ : Fin M => bernoulliPMF p hp0.le (by linarith)
    have hpush : μ.map (fun x i => x (emb i)) = μM := by
      ext y
      have hsplit : (μ.map (fun x i => x (emb i))) y =
          ∑ x : ι → Bool, ∏ c : ι,
            bernoulliPMF p hp0.le (by linarith) (x c) *
              (if ∀ i : Fin M, emb i = c → x c = y i then (1 : ℝ≥0∞) else 0) := by
        rw [PMF.map_apply, tsum_fintype]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.prod_mul_distrib, ← pi_apply]
        by_cases hy : y = fun i => x (emb i)
        · have h1 : ∏ c : ι,
              (if ∀ i : Fin M, emb i = c → x c = y i then (1 : ℝ≥0∞) else 0) = 1 :=
            Finset.prod_eq_one fun c _ => by
              split_ifs with h
              · rfl
              · exact absurd (fun i hi => hi ▸ (congrFun hy i).symm) h
          rw [h1, mul_one]
          simp only [hy, ↓reduceIte]
          rfl
        · have hex : ∃ i : Fin M, x (emb i) ≠ y i := by
            by_contra hall; push Not at hall
            exact hy (funext fun i => (hall i).symm)
          obtain ⟨i₀, hi₀⟩ := hex
          have h0 : ∏ c : ι,
              (if ∀ i : Fin M, emb i = c → x c = y i then (1 : ℝ≥0∞) else 0) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ (emb i₀)) (by
              split_ifs with h
              · exact absurd (h i₀ rfl) hi₀
              · rfl)
          rw [h0, mul_zero]
          simp only [hy, ↓reduceIte]
      rw [hsplit, pi_apply, ← Fintype.prod_sum (fun (c : ι) (b : Bool) =>
        bernoulliPMF p hp0.le (by linarith) b *
          (if ∀ i : Fin M, emb i = c → b = y i then (1 : ℝ≥0∞) else 0))]
      have hcoord : ∀ c : ι,
          (∑ b : Bool, bernoulliPMF p hp0.le (by linarith) b *
            (if ∀ i : Fin M, emb i = c → b = y i then (1 : ℝ≥0∞) else 0)) =
          if hc : c ∈ S then bernoulliPMF p hp0.le (by linarith) (y (eS ⟨c, hc⟩)) else 1 := by
        intro c
        by_cases hc : c ∈ S
        · simp only [hc, ↓reduceDIte]
          let i₀ : Fin M := eS ⟨c, hc⟩
          have hi₀ : emb i₀ = c := congrArg Subtype.val (eS.symm_apply_apply ⟨c, hc⟩)
          have hcond : ∀ b : Bool, (∀ i : Fin M, emb i = c → b = y i) ↔ b = y i₀ := by
            intro b
            constructor
            · intro h; exact h i₀ hi₀
            · intro h i hi; rw [show i = i₀ from emb.injective (hi.trans hi₀.symm)]; exact h
          rw [Fintype.sum_bool]
          have ht : (if ∀ i : Fin M, emb i = c → true = y i then (1 : ℝ≥0∞) else 0) =
              if true = y i₀ then 1 else 0 := if_congr (hcond true) rfl rfl
          have hf : (if ∀ i : Fin M, emb i = c → false = y i then (1 : ℝ≥0∞) else 0) =
              if false = y i₀ then 1 else 0 := if_congr (hcond false) rfl rfl
          rw [ht, hf]
          cases hy0 : y i₀ <;> simp
        · simp only [hc, ↓reduceDIte]
          have hnone : ∀ b : Bool,
              (if ∀ i : Fin M, emb i = c → b = y i then (1 : ℝ≥0∞) else 0) = 1 := fun b => by
            split_ifs with h
            · rfl
            · exact absurd (fun i hi => absurd (hi ▸ (eS.symm i).2) hc) h
          simp_rw [hnone, mul_one]
          have hsum := (bernoulliPMF p hp0.le (by linarith)).tsum_coe
          rw [tsum_fintype] at hsum
          exact hsum
      simp_rw [hcoord]
      rw [Finset.prod_dite, Finset.prod_const_one, mul_one]
      refine Finset.prod_bij (fun x _ => eS ⟨x.1, (Finset.mem_filter.mp x.2).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro x₁ _ x₂ _ heq
        have h := congrArg (fun i => (eS.symm i).1) heq
        exact Subtype.ext (by simpa using h)
      · intro i _
        refine ⟨⟨(eS.symm i).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (eS.symm i).2⟩⟩,
          Finset.mem_attach _ _, by simp⟩
      · intro _ _; rfl
    set q : ℝ := 2 * p * (N : ℝ) / (M : ℝ)
    set ε : ℝ := q - p
    have hM_le_N : (M : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hSN
    have hq_ge : 2 * p ≤ q := by dsimp [q]; rw [le_div_iff₀ hMR]; nlinarith
    have hε0 : 0 < ε := by dsimp [ε]; linarith
    have hpε : p + ε < 1 := by
      rw [show p + ε = q by dsimp [ε]; ring]
      exact (div_lt_one hMR).mpr hbound
    have hcard_eq : ∀ x : ι → Bool,
        (S.filter fun c => x c = true).card =
          (Finset.univ.filter fun i : Fin M => x (emb i) = true).card := by
      intro x
      symm
      refine Finset.card_bij (fun i _ => emb i) ?_ ?_ ?_
      · intro i hi
        exact Finset.mem_filter.mpr ⟨(eS.symm i).2, (Finset.mem_filter.mp hi).2⟩
      · intro i₁ _ i₂ _ h; exact emb.injective h
      · intro c hc
        have hcS := (Finset.mem_filter.mp hc).1
        have hcx := (Finset.mem_filter.mp hc).2
        let i : Fin M := eS ⟨c, hcS⟩
        have hi : emb i = c := congrArg Subtype.val (eS.symm_apply_apply ⟨c, hcS⟩)
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.symm ▸ hcx⟩, hi⟩
    have hsub_ev : (μ.toOuterMeasure
        {x : ι → Bool | Nat.floor (2 * p * (N : ℝ)) < (S.filter fun c => x c = true).card}).toReal ≤
        (μM.toOuterMeasure
          {y : Fin M → Bool | (p + ε) * (M : ℝ) ≤
            (Finset.univ.filter fun i : Fin M => y i = true).card}).toReal := by
      have h1 : (μ.toOuterMeasure
          {x : ι → Bool |
            Nat.floor (2 * p * (N : ℝ)) < (S.filter fun c => x c = true).card}).toReal ≤
          (μ.toOuterMeasure
            {x : ι → Bool | (p + ε) * (M : ℝ) ≤
              (Finset.univ.filter fun i : Fin M => x (emb i) = true).card}).toReal := by
        rw [toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal]
        refine Finset.sum_le_sum fun x _ => ?_
        by_cases hx : Nat.floor (2 * p * (N : ℝ)) < (S.filter fun c => x c = true).card
        · have hx' : (p + ε) * (M : ℝ) ≤
              ((Finset.univ.filter fun i : Fin M => x (emb i) = true).card : ℝ) := by
            rw [← hcard_eq x, show (p + ε) * (M : ℝ) = 2 * p * (N : ℝ) by
              dsimp [ε, q]; field_simp; ring]
            have hlt : 2 * p * (N : ℝ) < (Nat.floor (2 * p * (N : ℝ)) : ℝ) + 1 :=
              Nat.lt_floor_add_one _
            have hgeR : (Nat.floor (2 * p * (N : ℝ)) : ℝ) + 1 ≤
                ((S.filter fun c => x c = true).card : ℝ) := by exact_mod_cast hx
            linarith
          simp [hx, hx']
        · split_ifs with h1 h2
          · exact absurd h1 hx
          · exact absurd h1 hx
          · exact ENNReal.toReal_nonneg
          · exact le_rfl
      have hmap_ev : μ.toOuterMeasure
            {x : ι → Bool | (p + ε) * (M : ℝ) ≤
              (Finset.univ.filter fun i : Fin M => x (emb i) = true).card} =
          μM.toOuterMeasure
            {y : Fin M → Bool | (p + ε) * (M : ℝ) ≤
              (Finset.univ.filter fun i : Fin M => y i = true).card} := by
        rw [← hpush, PMF.toOuterMeasure_map_apply]; rfl
      rwa [← hmap_ev]
    have hch := bernoulli_chernoff_kl_le (n := M) hp0 hε0 hpε
    have hkl_ge : (2 * Real.log 2 - 1) * p * (N : ℝ) ≤ (M : ℝ) * bernoulliKL (p + ε) p := by
      have hpe : p + ε = q := by dsimp [ε]; ring
      rw [hpe]
      set c : ℝ := (N : ℝ) / (M : ℝ)
      have hc1 : 1 ≤ c := (one_le_div hMR).mpr hM_le_N
      have hq_eq : q = 2 * p * c := by dsimp [q, c]; ring
      have hkl_step : c * (2 * Real.log 2 - 1) * p ≤ bernoulliKL q p := by
        rw [hq_eq]
        exact bernoulliKL_two_mul_mul_ge hp0 hc1 (by linarith)
      have hmul := mul_le_mul_of_nonneg_left hkl_step hMR.le
      have hlhs :
          (M : ℝ) * (c * (2 * Real.log 2 - 1) * p) = (2 * Real.log 2 - 1) * p * (N : ℝ) := by
        dsimp [c]; field_simp
      linarith
    calc _ ≤ (μM.toOuterMeasure _).toReal := hsub_ev
      _ ≤ Real.exp (-(M : ℝ) * bernoulliKL (p + ε) p) := hch
      _ ≤ Real.exp (-(2 * Real.log 2 - 1) * p * (N : ℝ)) := by
          apply Real.exp_le_exp.mpr; linarith

end Papers.arxiv_2603_25914
