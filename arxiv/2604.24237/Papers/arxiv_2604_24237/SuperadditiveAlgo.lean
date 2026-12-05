module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simeon Pawlowski, Vincent Froese,
   "Computational Complexity of the Interval Ordering Problem", arXiv:2604.24237,
   https://arxiv.org/abs/2604.24237. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_24237.Preproc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `O(n^3)` Enumeration Algorithm for Shifted Superadditive Exposed Parts (Lemma 8)

This module defines `computeSupAddExposedM`, proves its amortized `O(n^3)` running-time bound
(`computeSupAddExposedM_time_le`), and establishes the specifications of its array-sweep
subroutines for Lemma 8 (`lem:sup-add-subset`) of Pawlowski and Froese (arXiv:2604.24237).

## Main definitions

* `Papers.arxiv_2604_24237.computeSupAddExposedM`: `O(n^3)` enumeration of `ℰ'_sup`.

## Main results

* `computeSupAddExposedM_time_le` (Lemma 8 running time: `≤ 25 · (n + 1)^3`).
-/

public section

namespace Papers.arxiv_2604_24237

open Cslib.Algorithms.Lean (TimeM)

/-! ### `O(n^3)` algorithm `computeSupAddExposedM` for Lemma 8 -/

/-- Tally difference-array updates for all proper subintervals of `[a, b)` in `intervals`. -/
@[expose] def tallyProperSubsM (a b : ℕ) :
    List CompressedInterval → Array ℤ → TimeM ℕ (Array ℤ)
  | [], diff => do
    TimeM.tick 1
    return diff
  | cK :: rest, diff => do
    TimeM.tick 1
    let diff' :=
      if a ≤ cK.l ∧ cK.r ≤ b ∧ (a < cK.l ∨ cK.r < b) then
        let d1 := diff.setIfInBounds cK.l (diff.getD cK.l 0 + 1)
        d1.setIfInBounds cK.r (d1.getD cK.r 0 - 1)
      else diff
    tallyProperSubsM a b rest diff'

/-- Prefix-sum sweep building `uncov[k] = true ↔ a ≤ k ∧ k < b ∧ depth = 0` in `O(m)` time. -/
@[expose] def sweepUncovAuxM (diff : Array ℤ) (a b m : ℕ) :
    ℕ → ℤ → Array Bool → TimeM ℕ (Array Bool)
  | 0, _, uncov => do
    TimeM.tick 1
    return uncov
  | rem + 1, acc, uncov => do
    TimeM.tick 1
    let k := m - (rem + 1)
    let acc' := acc + diff.getD k 0
    let uncov' := uncov.setIfInBounds k (decide (a ≤ k ∧ k < b ∧ acc' = 0))
    sweepUncovAuxM diff a b m rem acc' uncov'

/-- Backward scan building `nextUncov[x]` = smallest `k ≥ x` with `uncov[k] = true` (or `m`). -/
@[expose] def buildNextUncovM (uncov : Array Bool) (m : ℕ) :
    ℕ → ℕ → Array ℕ → TimeM ℕ (Array ℕ)
  | 0, _, arr => do
    TimeM.tick 1
    return arr
  | k + 1, cur, arr => do
    TimeM.tick 1
    let cur' := if uncov.getD k false then k else cur
    buildNextUncovM uncov m k cur' (arr.setIfInBounds k cur')

/-- Forward scan building `prevUncovEnd[x]` = largest `k + 1 ≤ x` with `uncov[k] = true`
(or `0`). -/
@[expose] def buildPrevUncovEndM (uncov : Array Bool) (m : ℕ) :
    ℕ → ℕ → Array ℕ → TimeM ℕ (Array ℕ)
  | 0, _, arr => do
    TimeM.tick 1
    return arr
  | rem + 1, cur, arr => do
    TimeM.tick 1
    let k := m - (rem + 1)
    let cur' := if uncov.getD k false then k + 1 else cur
    buildPrevUncovEndM uncov m rem cur' (arr.setIfInBounds (k + 1) cur')

/-- Extract maximal contiguous `true`-runs of `uncov` inside `[s, t)` in `O(t - s + 1)` time. -/
@[expose] def extractUncovRunsAuxM (uncov : Array Bool) (t : ℕ) :
    ℕ → Option ℕ → List (ℕ × ℕ) → TimeM ℕ (List (ℕ × ℕ))
  | 0, cur, acc => do
    TimeM.tick 1
    match cur with
    | none => return acc.reverse
    | some st => return ((st, t) :: acc).reverse
  | rem + 1, cur, acc => do
    TimeM.tick 1
    let k := t - (rem + 1)
    if uncov.getD k false then
      match cur with
      | none => extractUncovRunsAuxM uncov t rem (some k) acc
      | some st => extractUncovRunsAuxM uncov t rem (some st) acc
    else
      match cur with
      | none => extractUncovRunsAuxM uncov t rem none acc
      | some st => extractUncovRunsAuxM uncov t rem none ((st, k) :: acc)

/-- Collect left clippers `a :: [K.r | K.l < a < K.r < b]` in `O(n)` time. -/
@[expose] def collectLeftClipsM (a b : ℕ) :
    List CompressedInterval → List ℕ → TimeM ℕ (List ℕ)
  | [], acc => do TimeM.tick 1; return a :: acc
  | cK :: rest, acc => do
    TimeM.tick 1
    let acc' := if cK.l < a ∧ a < cK.r ∧ cK.r < b then cK.r :: acc else acc
    collectLeftClipsM a b rest acc'

/-- Collect right clippers `b :: [K.l | a < K.l < b < K.r]` in `O(n)` time. -/
@[expose] def collectRightClipsM (a b : ℕ) :
    List CompressedInterval → List ℕ → TimeM ℕ (List ℕ)
  | [], acc => do TimeM.tick 1; return b :: acc
  | cK :: rest, acc => do
    TimeM.tick 1
    let acc' := if a < cK.l ∧ cK.l < b ∧ b < cK.r then cK.l :: acc else acc
    collectRightClipsM a b rest acc'

/-- Inner loop over right clippers `tRaw ∈ rClips`, materializing runs ONLY on first sight in the
global `seen` matrix (`O(m)` per new `(s, t)` pair, `O(1)` otherwise). -/
@[expose] def supAddInnerM (uncov : Array Bool) (nextU prevU : Array ℕ) (m sRaw : ℕ) :
    List ℕ → Array Bool → List (List (ℕ × ℕ)) →
    TimeM ℕ (Array Bool × List (List (ℕ × ℕ)))
  | [], seen, out => do
    TimeM.tick 1
    return (seen, out)
  | tRaw :: rest, seen, out => do
    TimeM.tick 1
    let s := nextU.getD sRaw m
    let t := prevU.getD tRaw 0
    if sRaw < tRaw ∧ s < t ∧ t < m ∧ !gridTableGet seen m s t false then
      let seen' := gridTableSet seen m s t true
      let runs ← extractUncovRunsAuxM uncov t (t - s) none []
      supAddInnerM uncov nextU prevU m sRaw rest seen' (runs :: out)
    else
      supAddInnerM uncov nextU prevU m sRaw rest seen out

/-- Middle loop over left clippers `sRaw ∈ lClips`. -/
@[expose] def supAddMiddleM (uncov : Array Bool) (nextU prevU : Array ℕ) (m : ℕ)
    (rClips : List ℕ) :
    List ℕ → Array Bool → List (List (ℕ × ℕ)) →
    TimeM ℕ (Array Bool × List (List (ℕ × ℕ)))
  | [], seen, out => do
    TimeM.tick 1
    return (seen, out)
  | sRaw :: rest, seen, out => do
    let res ← supAddInnerM uncov nextU prevU m sRaw rClips seen out
    supAddMiddleM uncov nextU prevU m rClips rest res.1 res.2

/-- Outer loop over all `cI ∈ ci.intervals` for Lemma 8 (`lem:sup-add-subset`). -/
@[expose] def supAddOuterM (allInts : List CompressedInterval) (m : ℕ) :
    List CompressedInterval → Array Bool → List (List (ℕ × ℕ)) →
    TimeM ℕ (Array Bool × List (List (ℕ × ℕ)))
  | [], seen, out => do
    TimeM.tick 1
    return (seen, out)
  | cI :: rest, seen, out => do
    TimeM.tick (4 * m + 4)
    let diff ← tallyProperSubsM cI.l cI.r allInts (Array.replicate (m + 1) 0)
    let uncov ← sweepUncovAuxM diff cI.l cI.r m m 0 (Array.replicate m false)
    let nextU ← buildNextUncovM uncov m m m (Array.replicate (m + 1) m)
    let prevU ← buildPrevUncovEndM uncov m m 0 (Array.replicate (m + 1) 0)
    let lClips ← collectLeftClipsM cI.l cI.r allInts []
    let rClips ← collectRightClipsM cI.l cI.r allInts []
    let res ← supAddMiddleM uncov nextU prevU m rClips lClips seen out
    supAddOuterM allInts m rest res.1 res.2

/-- **Lemma 8 (`lem:sup-add-subset`)**: Compute the exact deduplicated list of all non-empty
exposed parts `ℰ'_sup` in `O(n^3)` time. -/
@[expose] def computeSupAddExposedM (ci : CompressedInstance) :
    TimeM ℕ (List (List (ℕ × ℕ))) := do
  let m := ci.pts.size
  TimeM.tick (m * m)
  let res ← supAddOuterM ci.intervals m ci.intervals (gridTableInit m false) []
  return res.2

theorem supAddInnerM_nil (uncov : Array Bool) (nextU prevU : Array ℕ) (m sRaw : ℕ)
    (seen : Array Bool) (out : List (List (ℕ × ℕ))) :
    supAddInnerM uncov nextU prevU m sRaw [] seen out = (do TimeM.tick 1; return (seen, out)) :=
  rfl

theorem supAddInnerM_cons (uncov : Array Bool) (nextU prevU : Array ℕ) (m sRaw tRaw : ℕ)
    (rest : List ℕ) (seen : Array Bool) (out : List (List (ℕ × ℕ))) :
    supAddInnerM uncov nextU prevU m sRaw (tRaw :: rest) seen out = (do
      TimeM.tick 1
      let s := nextU.getD sRaw m
      let t := prevU.getD tRaw 0
      if sRaw < tRaw ∧ s < t ∧ t < m ∧ !gridTableGet seen m s t false then
        let seen' := gridTableSet seen m s t true
        let runs ← extractUncovRunsAuxM uncov t (t - s) none []
        supAddInnerM uncov nextU prevU m sRaw rest seen' (runs :: out)
      else
        supAddInnerM uncov nextU prevU m sRaw rest seen out) :=
  rfl

theorem supAddMiddleM_nil (uncov : Array Bool) (nextU prevU : Array ℕ) (m : ℕ)
    (rClips : List ℕ) (seen : Array Bool) (out : List (List (ℕ × ℕ))) :
    supAddMiddleM uncov nextU prevU m rClips [] seen out = (do TimeM.tick 1; return (seen, out)) :=
  rfl

theorem supAddMiddleM_cons (uncov : Array Bool) (nextU prevU : Array ℕ) (m : ℕ)
    (rClips : List ℕ) (sRaw : ℕ) (rest : List ℕ) (seen : Array Bool) (out : List (List (ℕ × ℕ))) :
    supAddMiddleM uncov nextU prevU m rClips (sRaw :: rest) seen out = (do
      let res ← supAddInnerM uncov nextU prevU m sRaw rClips seen out
      supAddMiddleM uncov nextU prevU m rClips rest res.1 res.2) :=
  rfl

theorem supAddOuterM_nil (allInts : List CompressedInterval) (m : ℕ)
    (seen : Array Bool) (out : List (List (ℕ × ℕ))) :
    supAddOuterM allInts m [] seen out = (do TimeM.tick 1; return (seen, out)) :=
  rfl

theorem supAddOuterM_cons (allInts : List CompressedInterval) (m : ℕ)
    (cI : CompressedInterval) (rest : List CompressedInterval)
    (seen : Array Bool) (out : List (List (ℕ × ℕ))) :
    supAddOuterM allInts m (cI :: rest) seen out = (do
      TimeM.tick (4 * m + 4)
      let diff ← tallyProperSubsM cI.l cI.r allInts (Array.replicate (m + 1) 0)
      let uncov ← sweepUncovAuxM diff cI.l cI.r m m 0 (Array.replicate m false)
      let nextU ← buildNextUncovM uncov m m m (Array.replicate (m + 1) m)
      let prevU ← buildPrevUncovEndM uncov m m 0 (Array.replicate (m + 1) 0)
      let lClips ← collectLeftClipsM cI.l cI.r allInts []
      let rClips ← collectRightClipsM cI.l cI.r allInts []
      let res ← supAddMiddleM uncov nextU prevU m rClips lClips seen out
      supAddOuterM allInts m rest res.1 res.2) :=
  rfl

theorem computeSupAddExposedM_eq (ci : CompressedInstance) :
    computeSupAddExposedM ci = (do
      let m := ci.pts.size
      TimeM.tick (m * m)
      let res ← supAddOuterM ci.intervals m ci.intervals (gridTableInit m false) []
      return res.2) :=
  rfl

/-! ### Amortized `O(n^3)` running-time analysis of `computeSupAddExposedM` -/

private theorem tallyProperSubsM_time (a b : ℕ) (L : List CompressedInterval) (diff : Array ℤ) :
    (tallyProperSubsM a b L diff).time = L.length + 1 := by
  induction L generalizing diff with
  | nil => simp [tallyProperSubsM]
  | cons _ _ ih => simp only [tallyProperSubsM, TimeM.time_bind, TimeM.time_tick, ih,
      List.length_cons]; omega

private theorem sweepUncovAuxM_time (diff : Array ℤ) (a b m rem : ℕ) (acc : ℤ)
    (uncov : Array Bool) :
    (sweepUncovAuxM diff a b m rem acc uncov).time = rem + 1 := by
  induction rem generalizing acc uncov with
  | zero => simp [sweepUncovAuxM]
  | succ _ ih => simp only [sweepUncovAuxM, TimeM.time_bind, TimeM.time_tick, ih]; omega

private theorem buildNextUncovM_time (uncov : Array Bool) (m k cur : ℕ) (arr : Array ℕ) :
    (buildNextUncovM uncov m k cur arr).time = k + 1 := by
  induction k generalizing cur arr with
  | zero => simp [buildNextUncovM]
  | succ _ ih => simp only [buildNextUncovM, TimeM.time_bind, TimeM.time_tick, ih]; omega

private theorem buildPrevUncovEndM_time (uncov : Array Bool) (m rem cur : ℕ) (arr : Array ℕ) :
    (buildPrevUncovEndM uncov m rem cur arr).time = rem + 1 := by
  induction rem generalizing cur arr with
  | zero => simp [buildPrevUncovEndM]
  | succ _ ih => simp only [buildPrevUncovEndM, TimeM.time_bind, TimeM.time_tick, ih]; omega

private theorem extractUncovRunsAuxM_time (uncov : Array Bool) (t rem : ℕ)
    (cur : Option ℕ) (acc : List (ℕ × ℕ)) :
    (extractUncovRunsAuxM uncov t rem cur acc).time = rem + 1 := by
  induction rem generalizing cur acc with
  | zero => cases cur <;> simp [extractUncovRunsAuxM]
  | succ _ ih =>
    unfold extractUncovRunsAuxM
    simp only [TimeM.time_bind, TimeM.time_tick]
    split_ifs <;> cases cur <;> simp only [ih] <;> omega

private theorem collectLeftClipsM_time_and_len (a b : ℕ) (L : List CompressedInterval)
    (acc : List ℕ) :
    (collectLeftClipsM a b L acc).time = L.length + 1 ∧
    (collectLeftClipsM a b L acc).ret.length ≤ L.length + acc.length + 1 := by
  induction L generalizing acc with
  | nil => simp [collectLeftClipsM]
  | cons cK rest ih =>
    unfold collectLeftClipsM
    simp only [TimeM.time_bind, TimeM.time_tick, TimeM.ret_bind, List.length_cons]
    set acc' := if cK.l < a ∧ a < cK.r ∧ cK.r < b then cK.r :: acc else acc
    obtain ⟨ht, hl⟩ := ih acc'
    have hacc' : acc'.length ≤ acc.length + 1 := by dsimp only [acc']; split_ifs <;> simp
    omega

private theorem collectRightClipsM_time_and_len (a b : ℕ) (L : List CompressedInterval)
    (acc : List ℕ) :
    (collectRightClipsM a b L acc).time = L.length + 1 ∧
    (collectRightClipsM a b L acc).ret.length ≤ L.length + acc.length + 1 := by
  induction L generalizing acc with
  | nil => simp [collectRightClipsM]
  | cons cK rest ih =>
    unfold collectRightClipsM
    simp only [TimeM.time_bind, TimeM.time_tick, TimeM.ret_bind, List.length_cons]
    set acc' := if a < cK.l ∧ cK.l < b ∧ b < cK.r then cK.l :: acc else acc
    obtain ⟨ht, hl⟩ := ih acc'
    have hacc' : acc'.length ≤ acc.length + 1 := by dsimp only [acc']; split_ifs <;> simp
    omega

/-- Count of `true` entries in `seen` bounds every insertion in `supAddInnerM`. -/
private theorem supAddInnerM_amortized (uncov : Array Bool) (nextU prevU : Array ℕ)
    (m sRaw : ℕ) (rClips : List ℕ) (seen : Array Bool) (out : List (List (ℕ × ℕ))) :
    let res := (supAddInnerM uncov nextU prevU m sRaw rClips seen out).ret
    out.length ≤ res.2.length ∧
    (supAddInnerM uncov nextU prevU m sRaw rClips seen out).time ≤
      rClips.length + 1 + (res.2.length - out.length) * (m + 1) := by
  induction rClips generalizing seen out with
  | nil => simp [supAddInnerM]
  | cons tRaw rest ih =>
    unfold supAddInnerM
    simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick, List.length_cons]
    set s := nextU.getD sRaw m
    set t := prevU.getD tRaw 0
    split_ifs with hcond
    · simp only [TimeM.ret_bind, TimeM.time_bind]
      have htr : t - s ≤ m := by omega
      have hrun_t := extractUncovRunsAuxM_time uncov t (t - s) none []
      obtain ⟨hlen, htime⟩ := ih (gridTableSet seen m s t true)
        ((extractUncovRunsAuxM uncov t (t - s) none []).ret :: out)
      simp only [List.length_cons] at hlen htime
      have hmul : (res_len : ℕ) → out.length + 1 ≤ res_len →
          (res_len - (out.length + 1)) * (m + 1) + (m + 1) = (res_len - out.length) * (m + 1) := by
        intro rl hrl
        rw [← Nat.succ_mul]
        congr 1; omega
      have hm1 := hmul _ hlen
      omega
    · obtain ⟨hlen, htime⟩ := ih seen out
      omega

private theorem supAddMiddleM_amortized (uncov : Array Bool) (nextU prevU : Array ℕ) (m : ℕ)
    (rClips lClips : List ℕ) (seen : Array Bool) (out : List (List (ℕ × ℕ))) :
    let res := (supAddMiddleM uncov nextU prevU m rClips lClips seen out).ret
    out.length ≤ res.2.length ∧
    (supAddMiddleM uncov nextU prevU m rClips lClips seen out).time ≤
      lClips.length * (rClips.length + 1) + 1 + (res.2.length - out.length) * (m + 1) := by
  induction lClips generalizing seen out with
  | nil => simp [supAddMiddleM]
  | cons sRaw rest ih =>
    unfold supAddMiddleM
    simp only [TimeM.ret_bind, TimeM.time_bind, List.length_cons]
    obtain ⟨hl1, ht1⟩ := supAddInnerM_amortized uncov nextU prevU m sRaw rClips seen out
    set res1 := (supAddInnerM uncov nextU prevU m sRaw rClips seen out).ret
    obtain ⟨hl2, ht2⟩ := ih res1.1 res1.2
    have hmul : (rest.length + 1) * (rClips.length + 1) =
        rest.length * (rClips.length + 1) + (rClips.length + 1) := Nat.succ_mul _ _
    have hadd : (res1.2.length - out.length) * (m + 1) +
        ((supAddMiddleM uncov nextU prevU m rClips rest res1.1 res1.2).ret.2.length -
          res1.2.length) * (m + 1) =
        ((supAddMiddleM uncov nextU prevU m rClips rest res1.1 res1.2).ret.2.length -
          out.length) * (m + 1) := by
      rw [← Nat.add_mul]; congr 1; omega
    omega

private theorem supAddOuterM_amortized (allInts : List CompressedInterval) (m : ℕ)
    (todo : List CompressedInterval) (seen : Array Bool) (out : List (List (ℕ × ℕ))) :
    let n := allInts.length
    let res := (supAddOuterM allInts m todo seen out).ret
    out.length ≤ res.2.length ∧
    (supAddOuterM allInts m todo seen out).time ≤
      todo.length * (7 * m + 3 * n + (n + 1) * (n + 2) + 12) + 1 +
        (res.2.length - out.length) * (m + 1) := by
  induction todo generalizing seen out with
  | nil => simp [supAddOuterM]
  | cons cI rest ih =>
    unfold supAddOuterM
    simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick, List.length_cons]
    have ht_tally := tallyProperSubsM_time cI.l cI.r allInts (Array.replicate (m + 1) 0)
    have ht_sweep := sweepUncovAuxM_time
      (tallyProperSubsM cI.l cI.r allInts (Array.replicate (m + 1) 0)).ret cI.l cI.r m m 0
      (Array.replicate m false)
    set uncov := (sweepUncovAuxM
      (tallyProperSubsM cI.l cI.r allInts (Array.replicate (m + 1) 0)).ret cI.l cI.r m m 0
      (Array.replicate m false)).ret
    have ht_next := buildNextUncovM_time uncov m m m (Array.replicate (m + 1) m)
    have ht_prev := buildPrevUncovEndM_time uncov m m 0 (Array.replicate (m + 1) 0)
    obtain ⟨ht_l, hl_l⟩ := collectLeftClipsM_time_and_len cI.l cI.r allInts []
    obtain ⟨ht_r, hl_r⟩ := collectRightClipsM_time_and_len cI.l cI.r allInts []
    set nextU := (buildNextUncovM uncov m m m (Array.replicate (m + 1) m)).ret
    set prevU := (buildPrevUncovEndM uncov m m 0 (Array.replicate (m + 1) 0)).ret
    set lClips := (collectLeftClipsM cI.l cI.r allInts []).ret
    set rClips := (collectRightClipsM cI.l cI.r allInts []).ret
    obtain ⟨hl_mid, ht_mid⟩ := supAddMiddleM_amortized uncov nextU prevU m rClips lClips seen out
    set res1 := (supAddMiddleM uncov nextU prevU m rClips lClips seen out).ret
    obtain ⟨hl2, ht2⟩ := ih res1.1 res1.2
    simp only [List.length_nil, Nat.add_zero] at hl_l hl_r
    have hmul_clips : lClips.length * (rClips.length + 1) ≤
        (allInts.length + 1) * (allInts.length + 2) :=
      Nat.mul_le_mul hl_l (by omega)
    have hmul_step : (rest.length + 1) *
        (7 * m + 3 * allInts.length + (allInts.length + 1) * (allInts.length + 2) + 12) =
        rest.length *
          (7 * m + 3 * allInts.length + (allInts.length + 1) * (allInts.length + 2) + 12) +
          (7 * m + 3 * allInts.length + (allInts.length + 1) * (allInts.length + 2) + 12) :=
      Nat.succ_mul _ _
    have hadd : (res1.2.length - out.length) * (m + 1) +
        ((supAddOuterM allInts m rest res1.1 res1.2).ret.2.length - res1.2.length) * (m + 1) =
        ((supAddOuterM allInts m rest res1.1 res1.2).ret.2.length - out.length) * (m + 1) := by
      rw [← Nat.add_mul]; congr 1; omega
    omega

/-- Track `seen`-matrix count invariant: `out.length` never exceeds the number of `true` entries
in `seen` (hence `out.length ≤ m * m`). -/
private theorem supAddInnerM_seen_count (uncov : Array Bool) (nextU prevU : Array ℕ)
    (m sRaw : ℕ) (rClips : List ℕ) (seen : Array Bool) (out : List (List (ℕ × ℕ)))
    (hsz : seen.size = m * m)
    (hcnt : out.length ≤ (Finset.univ.filter fun i : Fin (m * m) =>
      seen.getD i.val false = true).card) :
    let res := (supAddInnerM uncov nextU prevU m sRaw rClips seen out).ret
    res.1.size = m * m ∧
    res.2.length ≤ (Finset.univ.filter fun i : Fin (m * m) =>
      res.1.getD i.val false = true).card := by
  induction rClips generalizing seen out with
  | nil =>
    simp only [supAddInnerM, TimeM.ret_bind, TimeM.ret_pure]
    exact ⟨hsz, hcnt⟩
  | cons tRaw rest ih =>
    unfold supAddInnerM
    simp only [TimeM.ret_bind]
    set s := nextU.getD sRaw m
    set t := prevU.getD tRaw 0
    split_ifs with hcond
    · obtain ⟨_, hst, htm, hnot⟩ := hcond
      have hsm : s < m := lt_trans hst htm
      have hidx : s * m + t < m * m := by
        calc s * m + t < s * m + m := by omega
          _ = (s + 1) * m := by ring
          _ ≤ m * m := Nat.mul_le_mul_right m hsm
      set seen' := gridTableSet seen m s t true
      have hsz' : seen'.size = m * m := by
        dsimp only [seen']; rw [gridTableSet_size, hsz]
      have hfalse : seen.getD (s * m + t) false = false := by
        rw [gridTableGet_eq_getD] at hnot
        simpa using hnot
      have hcard_inc : (Finset.univ.filter fun i : Fin (m * m) =>
            seen.getD i.val false = true).card + 1 ≤
          (Finset.univ.filter fun i : Fin (m * m) =>
            seen'.getD i.val false = true).card := by
        let S1 := Finset.univ.filter fun i : Fin (m * m) => seen.getD i.val false = true
        let S2 := Finset.univ.filter fun i : Fin (m * m) => seen'.getD i.val false = true
        let idx0 : Fin (m * m) := ⟨s * m + t, hidx⟩
        have hnot_S1 : idx0 ∉ S1 := by
          simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and, idx0, hfalse,
            Bool.false_eq_true, not_false_eq_true]
        have hsub : insert idx0 S1 ⊆ S2 := by
          intro i hi
          simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and]
          dsimp only [seen']
          rw [gridTableSet_eq_setIfInBounds,
            array_getD_eq_getElem (seen.setIfInBounds (s * m + t) true)
              (by rw [Array.size_setIfInBounds, hsz]; exact i.isLt)]
          rcases Finset.mem_insert.mp hi with rfl | hi1
          · exact Array.getElem_setIfInBounds_self
              (by rw [Array.size_setIfInBounds, hsz]; exact hidx)
          · have hne : s * m + t ≠ i.val := fun h => hnot_S1 ((Fin.ext h.symm : i = idx0) ▸ hi1)
            rw [Array.getElem_setIfInBounds_ne (h := hne) (by rw [hsz]; exact i.isLt),
              ← array_getD_eq_getElem seen (hsz.symm ▸ i.isLt)]
            exact (Finset.mem_filter.mp hi1).2
        have hle := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hnot_S1] at hle
        exact hle
      exact ih seen' _ hsz' (by simp only [List.length_cons]; omega)
    · exact ih seen out hsz hcnt

private theorem supAddMiddleM_seen_count (uncov : Array Bool) (nextU prevU : Array ℕ) (m : ℕ)
    (rClips lClips : List ℕ) (seen : Array Bool) (out : List (List (ℕ × ℕ)))
    (hsz : seen.size = m * m)
    (hcnt : out.length ≤ (Finset.univ.filter fun i : Fin (m * m) =>
      seen.getD i.val false = true).card) :
    let res := (supAddMiddleM uncov nextU prevU m rClips lClips seen out).ret
    res.1.size = m * m ∧
    res.2.length ≤ (Finset.univ.filter fun i : Fin (m * m) =>
      res.1.getD i.val false = true).card := by
  induction lClips generalizing seen out with
  | nil =>
    simp only [supAddMiddleM, TimeM.ret_bind, TimeM.ret_pure]
    exact ⟨hsz, hcnt⟩
  | cons sRaw rest ih =>
    unfold supAddMiddleM
    simp only [TimeM.ret_bind]
    obtain ⟨hsz1, hcnt1⟩ :=
      supAddInnerM_seen_count uncov nextU prevU m sRaw rClips seen out hsz hcnt
    exact ih _ _ hsz1 hcnt1

private theorem supAddOuterM_seen_count (allInts : List CompressedInterval) (m : ℕ)
    (todo : List CompressedInterval) (seen : Array Bool) (out : List (List (ℕ × ℕ)))
    (hsz : seen.size = m * m)
    (hcnt : out.length ≤ (Finset.univ.filter fun i : Fin (m * m) =>
      seen.getD i.val false = true).card) :
    let res := (supAddOuterM allInts m todo seen out).ret
    res.1.size = m * m ∧
    res.2.length ≤ (Finset.univ.filter fun i : Fin (m * m) =>
      res.1.getD i.val false = true).card := by
  induction todo generalizing seen out with
  | nil =>
    simp only [supAddOuterM, TimeM.ret_bind, TimeM.ret_pure]
    exact ⟨hsz, hcnt⟩
  | cons cI rest ih =>
    unfold supAddOuterM
    simp only [TimeM.ret_bind]
    obtain ⟨hsz1, hcnt1⟩ := supAddMiddleM_seen_count _ _ _ m _ _ seen out hsz hcnt
    exact ih _ _ hsz1 hcnt1

/-- **Lemma 8 (`lem:sup-add-subset`) running time**: `computeSupAddExposedM` runs in `O(n^3)`
time (`≤ 25 * (n + 1)^3`). -/
theorem computeSupAddExposedM_time_le (ci : CompressedInstance)
    (hm : ci.pts.size ≤ 2 * ci.intervals.length) :
    let n := ci.intervals.length
    (computeSupAddExposedM ci).time ≤ 25 * (n + 1) ^ 3 := by
  unfold computeSupAddExposedM
  simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure]
  set m := ci.pts.size
  set n := ci.intervals.length
  have hinit_sz : (gridTableInit m false).size = m * m := gridTableInit_size m false
  obtain ⟨hsz_res, hcnt⟩ := supAddOuterM_seen_count ci.intervals m ci.intervals
    (gridTableInit m false) [] hinit_sz (by simp)
  have hout_le_m2 :
      (supAddOuterM ci.intervals m ci.intervals (gridTableInit m false) []).ret.2.length ≤
        m * m :=
    le_trans hcnt (le_trans (Finset.card_filter_le _ _) (by simp))
  obtain ⟨_, htime⟩ := supAddOuterM_amortized ci.intervals m ci.intervals (gridTableInit m false) []
  simp only [List.length_nil, Nat.sub_zero] at htime
  have hm_mul : (supAddOuterM ci.intervals m ci.intervals (gridTableInit m false) []).ret.2.length *
      (m + 1) ≤ m * m * (m + 1) := Nat.mul_le_mul_right _ hout_le_m2
  have hm_bd1 : m * m ≤ 4 * n ^ 2 := by nlinarith
  have hm_bd2 : m * m * (m + 1) ≤ 8 * n ^ 3 + 4 * n ^ 2 := by nlinarith
  have hm_bd3 : n * (7 * m + 3 * n + (n + 1) * (n + 2) + 12) ≤
      n ^ 3 + 20 * n ^ 2 + 14 * n := by nlinarith
  have hgl : ci.intervals.length * (7 * m + 3 * ci.intervals.length +
      (ci.intervals.length + 1) * (ci.intervals.length + 2) + 12) =
      n * (7 * m + 3 * n + (n + 1) * (n + 2) + 12) := rfl
  have hexp : (n + 1) ^ 3 = n ^ 3 + 3 * n ^ 2 + 3 * n + 1 := by ring
  change m * m + ((supAddOuterM ci.intervals m ci.intervals (gridTableInit m false) []).time + 0) ≤
    25 * (n + 1) ^ 3
  omega

/-! ### Correctness of `computeSupAddExposedM` (Lemma 8) -/

theorem tallyProperSubsM_spec (a b m : ℕ) (L : List CompressedInterval)
    (hbd : ∀ c ∈ L, c.r < m) (diff : Array ℤ) (hsz : diff.size = m + 1) :
    let out := (tallyProperSubsM a b L diff).ret
    out.size = m + 1 ∧
    ∀ k < m + 1, out.getD k 0 = diff.getD k 0 +
      ((L.filter fun c => decide (a ≤ c.l ∧ c.r ≤ b ∧ (a < c.l ∨ c.r < b) ∧ c.l = k)).length : ℤ) -
      ((L.filter fun c => decide (a ≤ c.l ∧ c.r ≤ b ∧ (a < c.l ∨ c.r < b) ∧
        c.r = k)).length : ℤ) := by
  induction L generalizing diff with
  | nil => simp [tallyProperSubsM, hsz]
  | cons cK rest ih =>
    unfold tallyProperSubsM
    simp only [TimeM.ret_bind]
    have hcKr : cK.r < m := hbd cK List.mem_cons_self
    have hcKl : cK.l < m := lt_trans cK.lt hcKr
    set diff' :=
      if a ≤ cK.l ∧ cK.r ≤ b ∧ (a < cK.l ∨ cK.r < b) then
        let d1 := diff.setIfInBounds cK.l (diff.getD cK.l 0 + 1)
        d1.setIfInBounds cK.r (d1.getD cK.r 0 - 1)
      else diff
    have hsz' : diff'.size = m + 1 := by
      dsimp only [diff']; split_ifs <;> simp [Array.size_setIfInBounds, hsz]
    obtain ⟨hsz_out, hval_out⟩ := ih (fun c hc => hbd c (List.mem_cons_of_mem _ hc)) diff' hsz'
    refine ⟨hsz_out, fun k hk => ?_⟩
    rw [hval_out k hk]
    have hdiff'_k : diff'.getD k 0 = diff.getD k 0 +
        (if a ≤ cK.l ∧ cK.r ≤ b ∧ (a < cK.l ∨ cK.r < b) ∧ cK.l = k then (1 : ℤ) else 0) -
        (if a ≤ cK.l ∧ cK.r ≤ b ∧ (a < cK.l ∨ cK.r < b) ∧ cK.r = k then (1 : ℤ) else 0) := by
      dsimp only [diff']
      by_cases hp : a ≤ cK.l ∧ cK.r ≤ b ∧ (a < cK.l ∨ cK.r < b)
      · simp only [hp, true_and, ↓reduceIte]
        set d1 := diff.setIfInBounds cK.l (diff.getD cK.l 0 + 1)
        have hd1_sz : d1.size = m + 1 := by simp [d1, Array.size_setIfInBounds, hsz]
        have hne_lr : cK.l ≠ cK.r := ne_of_lt cK.lt
        have hd1_get : ∀ j < m + 1, d1.getD j 0 =
            if cK.l = j then diff.getD j 0 + 1 else diff.getD j 0 := by
          intro j hj
          rw [array_getD_eq_getElem d1 (by omega)]
          by_cases hlj : cK.l = j
          · subst hlj
            simp only [d1, ↓reduceIte, Array.getElem_setIfInBounds_self]
          · simp only [d1, hlj, ↓reduceIte]
            rw [Array.getElem_setIfInBounds_ne (h := hlj) (by omega),
              ← array_getD_eq_getElem diff (by omega)]
        rw [array_getD_eq_getElem (d1.setIfInBounds cK.r (d1.getD cK.r 0 - 1))
          (by rw [Array.size_setIfInBounds, hd1_sz]; exact hk)]
        by_cases hrk : cK.r = k
        · subst hrk
          have hlk : cK.l ≠ cK.r := hne_lr
          simp only [hlk, ↓reduceIte, Array.getElem_setIfInBounds_self]
          rw [hd1_get cK.r (by omega)]; simp only [hlk, ↓reduceIte]; ring
        · rw [Array.getElem_setIfInBounds_ne (h := hrk) (by omega),
            ← array_getD_eq_getElem d1 (by omega), hd1_get k hk]
          simp only [hrk, ↓reduceIte]
          split_ifs <;> ring
      · have h1 : ¬ (a ≤ cK.l ∧ cK.r ≤ b ∧ (a < cK.l ∨ cK.r < b) ∧ cK.l = k) :=
          fun h => hp ⟨h.1, h.2.1, h.2.2.1⟩
        have h2 : ¬ (a ≤ cK.l ∧ cK.r ≤ b ∧ (a < cK.l ∨ cK.r < b) ∧ cK.r = k) :=
          fun h => hp ⟨h.1, h.2.1, h.2.2.1⟩
        simp only [hp, h1, h2, ↓reduceIte]; ring
    rw [hdiff'_k]
    simp only [List.filter_cons]
    by_cases h1 : a ≤ cK.l ∧ cK.r ≤ b ∧ (a < cK.l ∨ cK.r < b) ∧ cK.l = k
    · by_cases h2 : a ≤ cK.l ∧ cK.r ≤ b ∧ (a < cK.l ∨ cK.r < b) ∧ cK.r = k
      · rw [decide_eq_true h1, decide_eq_true h2]
        simp only [↓reduceIte, List.length_cons, Nat.cast_add, Nat.cast_one]
        split_ifs; ring
      · rw [decide_eq_true h1, decide_eq_false h2]
        simp only [↓reduceIte, Bool.false_eq_true, List.length_cons, Nat.cast_add, Nat.cast_one]
        split_ifs; ring
    · by_cases h2 : a ≤ cK.l ∧ cK.r ≤ b ∧ (a < cK.l ∨ cK.r < b) ∧ cK.r = k
      · rw [decide_eq_false h1, decide_eq_true h2]
        simp only [↓reduceIte, Bool.false_eq_true, List.length_cons, Nat.cast_add, Nat.cast_one]
        split_ifs; ring
      · rw [decide_eq_false h1, decide_eq_false h2]
        simp only [↓reduceIte, Bool.false_eq_true]
        split_ifs; ring

theorem sweepUncovAuxM_spec (a b m : ℕ) (L : List CompressedInterval)
    (hbd : ∀ c ∈ L, c.r < m) :
    let diff := (tallyProperSubsM a b L (Array.replicate (m + 1) 0)).ret
    let uncov := (sweepUncovAuxM diff a b m m 0 (Array.replicate m false)).ret
    uncov.size = m ∧
    ∀ k < m, uncov.getD k false = true ↔
      a ≤ k ∧ k < b ∧ ¬ ∃ cK ∈ L, a ≤ cK.l ∧ cK.r ≤ b ∧ (a < cK.l ∨ cK.r < b) ∧
        cK.l ≤ k ∧ k < cK.r := by
  set diff := (tallyProperSubsM a b L (Array.replicate (m + 1) 0)).ret
  obtain ⟨_, hdiff⟩ := tallyProperSubsM_spec a b m L hbd (Array.replicate (m + 1) 0) (by simp)
  have hdiff_val : ∀ k < m, diff.getD k 0 =
      ((L.filter fun c => decide (a ≤ c.l ∧ c.r ≤ b ∧ (a < c.l ∨ c.r < b) ∧ c.l = k)).length : ℤ) -
      ((L.filter fun c => decide (a ≤ c.l ∧ c.r ≤ b ∧ (a < c.l ∨ c.r < b) ∧
        c.r = k)).length : ℤ) := by
    intro k hk
    have h := hdiff k (by omega)
    rw [array_getD_eq_getElem (Array.replicate (m + 1) 0) (by simp; omega)] at h
    simp only [Array.getElem_replicate, zero_add] at h
    exact h
  let activeCnt (k : ℕ) : ℕ :=
    (L.filter fun c => decide (a ≤ c.l ∧ c.r ≤ b ∧ (a < c.l ∨ c.r < b) ∧ c.l ≤ k ∧ k < c.r)).length
  have hstep_cnt : ∀ k < m,
      ((activeCnt k : ℤ)) =
        (if k = 0 then (0 : ℤ) else (activeCnt (k - 1) : ℤ)) + diff.getD k 0 := by
    intro k hk
    rw [hdiff_val k hk]
    -- Prove by induction on `L`!
    have hrec : ∀ (M : List CompressedInterval),
        ((M.filter fun c => decide (a ≤ c.l ∧ c.r ≤ b ∧ (a < c.l ∨ c.r < b) ∧
          c.l ≤ k ∧ k < c.r)).length : ℤ) =
        (if k = 0 then (0 : ℤ) else
          ((M.filter fun c => decide (a ≤ c.l ∧ c.r ≤ b ∧ (a < c.l ∨ c.r < b) ∧
            c.l ≤ k - 1 ∧ k - 1 < c.r)).length : ℤ)) +
        (((M.filter fun c => decide (a ≤ c.l ∧ c.r ≤ b ∧ (a < c.l ∨ c.r < b) ∧
          c.l = k)).length : ℤ) -
        ((M.filter fun c => decide (a ≤ c.l ∧ c.r ≤ b ∧ (a < c.l ∨ c.r < b) ∧
          c.r = k)).length : ℤ)) := by
      intro M
      induction M with
      | nil => split_ifs <;> simp
      | cons c rest ih =>
        have hclt := c.lt
        simp only [List.filter_cons]
        by_cases hk0 : k = 0
        · subst hk0
          simp only [↓reduceIte, zero_add] at ih ⊢
          have hnotr : ¬ c.r = 0 := by omega
          by_cases hp : a ≤ c.l ∧ c.r ≤ b ∧ (a < c.l ∨ c.r < b)
          · by_cases hcl0 : c.l = 0
            · have h1 : a ≤ c.l ∧ c.r ≤ b ∧ (a < c.l ∨ c.r < b) ∧ c.l ≤ 0 ∧ 0 < c.r :=
                ⟨hp.1, hp.2.1, hp.2.2, by omega, by omega⟩
              have h2 : a ≤ c.l ∧ c.r ≤ b ∧ (a < c.l ∨ c.r < b) ∧ c.l = 0 :=
                ⟨hp.1, hp.2.1, hp.2.2, hcl0⟩
              have h3 : ¬ (a ≤ c.l ∧ c.r ≤ b ∧ (a < c.l ∨ c.r < b) ∧ c.r = 0) := by omega
              simp only [decide_eq_true h1, decide_eq_true h2, decide_eq_false h3,
                ↓reduceIte, Bool.false_eq_true, List.length_cons, Nat.cast_add, Nat.cast_one]
              linarith
            · have h1 : ¬ (a ≤ c.l ∧ c.r ≤ b ∧ (a < c.l ∨ c.r < b) ∧ c.l ≤ 0 ∧ 0 < c.r) := by omega
              have h2 : ¬ (a ≤ c.l ∧ c.r ≤ b ∧ (a < c.l ∨ c.r < b) ∧ c.l = 0) := by omega
              have h3 : ¬ (a ≤ c.l ∧ c.r ≤ b ∧ (a < c.l ∨ c.r < b) ∧ c.r = 0) := by omega
              simp only [decide_eq_false h1, decide_eq_false h2, decide_eq_false h3,
                Bool.false_eq_true, ↓reduceIte]
              linarith
          · have h1 : ¬ (a ≤ c.l ∧ c.r ≤ b ∧ (a < c.l ∨ c.r < b) ∧ c.l ≤ 0 ∧ 0 < c.r) :=
              fun h => hp ⟨h.1, h.2.1, h.2.2.1⟩
            have h2 : ¬ (a ≤ c.l ∧ c.r ≤ b ∧ (a < c.l ∨ c.r < b) ∧ c.l = 0) :=
              fun h => hp ⟨h.1, h.2.1, h.2.2.1⟩
            have h3 : ¬ (a ≤ c.l ∧ c.r ≤ b ∧ (a < c.l ∨ c.r < b) ∧ c.r = 0) :=
              fun h => hp ⟨h.1, h.2.1, h.2.2.1⟩
            simp only [decide_eq_false h1, decide_eq_false h2, decide_eq_false h3,
              Bool.false_eq_true, ↓reduceIte]
            linarith
        · simp only [hk0, ↓reduceIte] at ih ⊢
          by_cases hp : a ≤ c.l ∧ c.r ≤ b ∧ (a < c.l ∨ c.r < b)
          · split_ifs <;> simp only [List.length_cons, Nat.cast_add, Nat.cast_one,
              decide_eq_true_eq] at * <;> omega
          · have h1 : ¬ (a ≤ c.l ∧ c.r ≤ b ∧ (a < c.l ∨ c.r < b) ∧ c.l ≤ k ∧ k < c.r) :=
              fun h => hp ⟨h.1, h.2.1, h.2.2.1⟩
            have h2 : ¬ (a ≤ c.l ∧ c.r ≤ b ∧ (a < c.l ∨ c.r < b) ∧ c.l ≤ k - 1 ∧ k - 1 < c.r) :=
              fun h => hp ⟨h.1, h.2.1, h.2.2.1⟩
            have h3 : ¬ (a ≤ c.l ∧ c.r ≤ b ∧ (a < c.l ∨ c.r < b) ∧ c.l = k) :=
              fun h => hp ⟨h.1, h.2.1, h.2.2.1⟩
            have h4 : ¬ (a ≤ c.l ∧ c.r ≤ b ∧ (a < c.l ∨ c.r < b) ∧ c.r = k) :=
              fun h => hp ⟨h.1, h.2.1, h.2.2.1⟩
            simp only [decide_eq_false h1, decide_eq_false h2, decide_eq_false h3,
              decide_eq_false h4, Bool.false_eq_true, ↓reduceIte]
            exact ih
    exact hrec L
  -- Sweep induction
  have hloop : ∀ (rem : ℕ) (hrem : rem ≤ m) (acc : ℤ) (uncov : Array Bool),
      uncov.size = m →
      acc = (if m - rem = 0 then (0 : ℤ) else (activeCnt (m - rem - 1) : ℤ)) →
      (∀ k < m - rem, uncov.getD k false = decide (a ≤ k ∧ k < b ∧ activeCnt k = 0)) →
      let out := (sweepUncovAuxM diff a b m rem acc uncov).ret
      out.size = m ∧
      ∀ k < m, out.getD k false = decide (a ≤ k ∧ k < b ∧ activeCnt k = 0) := by
    intro rem
    induction rem with
    | zero =>
      intro _ _ uncov hsz _ hinv
      simp only [sweepUncovAuxM, TimeM.ret_bind, TimeM.ret_pure]
      exact ⟨hsz, fun k hk => hinv k (by omega)⟩
    | succ rem ih =>
      intro hrem acc uncov hsz hacc hinv
      unfold sweepUncovAuxM
      simp only [TimeM.ret_bind]
      set k0 := m - (rem + 1)
      have hk0_lt : k0 < m := by omega
      have hacc'_eq : acc + diff.getD k0 0 = (activeCnt k0 : ℤ) := by
        have h1 := hstep_cnt k0 hk0_lt
        have hacc' : acc = if k0 = 0 then 0 else (activeCnt (k0 - 1) : ℤ) := hacc
        linarith
      set uncov' := uncov.setIfInBounds k0 (decide (a ≤ k0 ∧ k0 < b ∧ acc + diff.getD k0 0 = 0))
      have hsz' : uncov'.size = m := by simp [uncov', Array.size_setIfInBounds, hsz]
      have hacc_next : acc + diff.getD k0 0 =
          if m - rem = 0 then (0 : ℤ) else (activeCnt (m - rem - 1) : ℤ) := by
        have hne : m - rem ≠ 0 := by omega
        have heq : m - rem - 1 = k0 := by omega
        simp only [hne, ↓reduceIte, heq, hacc'_eq]
      refine ih (by omega) _ uncov' hsz' hacc_next fun k hk => ?_
      rw [array_getD_eq_getElem uncov' (by omega)]
      by_cases hkk : k = k0
      · subst hkk
        simp only [uncov', Array.getElem_setIfInBounds_self, hacc'_eq, Nat.cast_eq_zero]
      · simp only [uncov']
        rw [Array.getElem_setIfInBounds_ne (h := fun h => hkk h.symm) (by omega),
          ← array_getD_eq_getElem uncov (by omega)]
        exact hinv k (by omega)
  obtain ⟨hsz_u, hu⟩ := hloop m (le_refl m) 0 (Array.replicate m false) (by simp) (by simp)
    (fun k hk => by omega)
  refine ⟨hsz_u, fun k hk => ?_⟩
  rw [hu k hk, decide_eq_true_eq]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  simp only [activeCnt, List.length_eq_zero_iff, List.filter_eq_nil_iff, decide_eq_true_eq,
    not_exists, not_and]

theorem buildNextUncovM_spec (uncov : Array Bool) (m k cur : ℕ) (hk : k ≤ m)
    (arr : Array ℕ) (hsz : arr.size = m + 1) (hcur_le : cur ≤ m)
    (hcur_spec : ∀ x, k ≤ x → x < m → uncov.getD x false = true → cur ≤ x)
    (hcur_val : cur = m ∨ (k ≤ cur ∧ cur < m ∧ uncov.getD cur false = true))
    (harr_ge : ∀ x, k ≤ x → x ≤ m →
      arr.getD x m ≤ m ∧
      (∀ y, x ≤ y → y < m → uncov.getD y false = true → arr.getD x m ≤ y) ∧
      (arr.getD x m = m ∨ (x ≤ arr.getD x m ∧ arr.getD x m < m ∧
        uncov.getD (arr.getD x m) false = true))) :
    let out := (buildNextUncovM uncov m k cur arr).ret
    out.size = m + 1 ∧
    ∀ x ≤ m,
      out.getD x m ≤ m ∧
      (∀ y, x ≤ y → y < m → uncov.getD y false = true → out.getD x m ≤ y) ∧
      (out.getD x m = m ∨ (x ≤ out.getD x m ∧ out.getD x m < m ∧
        uncov.getD (out.getD x m) false = true)) := by
  induction k generalizing cur arr with
  | zero =>
    simp only [buildNextUncovM, TimeM.ret_bind, TimeM.ret_pure]
    exact ⟨hsz, fun x hx => harr_ge x (Nat.zero_le _) hx⟩
  | succ k ih =>
    unfold buildNextUncovM
    simp only [TimeM.ret_bind]
    set cur' := if uncov.getD k false then k else cur
    have hcur'_le : cur' ≤ m := by dsimp only [cur']; split_ifs <;> omega
    have hcur'_spec : ∀ x, k ≤ x → x < m → uncov.getD x false = true → cur' ≤ x := by
      intro x hx1 hx2 hux
      dsimp only [cur']
      by_cases hkx : x = k
      · subst hkx; simp [hux]
      · split_ifs
        · omega
        · exact hcur_spec x (by omega) hx2 hux
    have hcur'_val : cur' = m ∨ (k ≤ cur' ∧ cur' < m ∧ uncov.getD cur' false = true) := by
      dsimp only [cur']
      by_cases huk : uncov.getD k false = true
      · simp only [huk, ↓reduceIte]; exact Or.inr ⟨le_refl _, by omega, trivial⟩
      · have hf : uncov.getD k false = false := Bool.eq_false_iff.mpr huk
        simp only [hf, Bool.false_eq_true, ↓reduceIte]
        rcases hcur_val with h | ⟨h1, h2, h3⟩
        · exact Or.inl h
        · exact Or.inr ⟨by omega, h2, h3⟩
    set arr' := arr.setIfInBounds k cur'
    have hsz' : arr'.size = m + 1 := by simp [arr', Array.size_setIfInBounds, hsz]
    refine ih cur' (by omega) arr' hsz' hcur'_le hcur'_spec hcur'_val fun x hx1 hx2 => ?_
    rw [array_getD_eq_getElem arr' (by omega)]
    by_cases hxk : x = k
    · subst hxk
      simp only [arr', Array.getElem_setIfInBounds_self]
      exact ⟨hcur'_le, hcur'_spec, hcur'_val⟩
    · simp only [arr']
      rw [Array.getElem_setIfInBounds_ne (h := fun h => hxk h.symm) (by omega),
        ← array_getD_eq_getElem arr (by omega)]
      exact harr_ge x (by omega) hx2

theorem buildPrevUncovEndM_spec (uncov : Array Bool) (m rem cur : ℕ) (hrem : rem ≤ m)
    (arr : Array ℕ) (hsz : arr.size = m + 1) (hcur_le : cur ≤ m - rem)
    (hcur_spec : ∀ y < m - rem, uncov.getD y false = true → y + 1 ≤ cur)
    (hcur_val : cur = 0 ∨ (0 < cur ∧ cur ≤ m - rem ∧ uncov.getD (cur - 1) false = true))
    (harr_le : ∀ x ≤ m - rem,
      arr.getD x 0 ≤ x ∧
      (∀ y < x, uncov.getD y false = true → y + 1 ≤ arr.getD x 0) ∧
      (arr.getD x 0 = 0 ∨ (0 < arr.getD x 0 ∧ arr.getD x 0 ≤ x ∧
        uncov.getD (arr.getD x 0 - 1) false = true))) :
    let out := (buildPrevUncovEndM uncov m rem cur arr).ret
    out.size = m + 1 ∧
    ∀ x ≤ m,
      out.getD x 0 ≤ x ∧
      (∀ y < x, uncov.getD y false = true → y + 1 ≤ out.getD x 0) ∧
      (out.getD x 0 = 0 ∨ (0 < out.getD x 0 ∧ out.getD x 0 ≤ x ∧
        uncov.getD (out.getD x 0 - 1) false = true)) := by
  induction rem generalizing cur arr with
  | zero =>
    simp only [buildPrevUncovEndM, TimeM.ret_bind, TimeM.ret_pure]
    exact ⟨hsz, fun x hx => harr_le x (by omega)⟩
  | succ rem ih =>
    unfold buildPrevUncovEndM
    simp only [TimeM.ret_bind]
    set k := m - (rem + 1)
    have hkm : m - rem = k + 1 := by omega
    set cur' := if uncov.getD k false then k + 1 else cur
    have hcur'_le : cur' ≤ m - rem := by dsimp only [cur']; split_ifs <;> omega
    have hcur'_spec : ∀ y < m - rem, uncov.getD y false = true → y + 1 ≤ cur' := by
      intro y hy huy
      dsimp only [cur']
      by_cases hyk : y = k
      · subst hyk; simp [huy]
      · split_ifs
        · omega
        · exact hcur_spec y (by omega) huy
    have hcur'_val : cur' = 0 ∨
        (0 < cur' ∧ cur' ≤ m - rem ∧ uncov.getD (cur' - 1) false = true) := by
      dsimp only [cur']
      by_cases huk : uncov.getD k false = true
      · simp only [huk, ↓reduceIte]; exact Or.inr ⟨by omega, by omega, by simpa using huk⟩
      · have hf : uncov.getD k false = false := Bool.eq_false_iff.mpr huk
        simp only [hf, Bool.false_eq_true, ↓reduceIte]
        rcases hcur_val with h | ⟨h1, h2, h3⟩
        · exact Or.inl h
        · exact Or.inr ⟨h1, by omega, h3⟩
    set arr' := arr.setIfInBounds (k + 1) cur'
    have hsz' : arr'.size = m + 1 := by simp [arr', Array.size_setIfInBounds, hsz]
    refine ih cur' (by omega) arr' hsz' hcur'_le hcur'_spec hcur'_val fun x hx => ?_
    rw [array_getD_eq_getElem arr' (by omega)]
    by_cases hxk : x = k + 1
    · subst hxk
      simp only [arr', Array.getElem_setIfInBounds_self]
      exact ⟨by omega, fun y hy => hcur'_spec y (by omega),
        hcur'_val.elim Or.inl (fun ⟨h1, h2, h3⟩ => Or.inr ⟨h1, by omega, h3⟩)⟩
    · simp only [arr']
      rw [Array.getElem_setIfInBounds_ne (h := fun h => hxk h.symm) (by omega),
        ← array_getD_eq_getElem arr (by omega)]
      exact harr_le x (by omega)

theorem extractUncovRunsAuxM_spec (uncov : Array Bool) (s t : ℕ) (hst : s < t)
    (hs_u : uncov.getD s false = true) (_ht_u : uncov.getD (t - 1) false = true) :
    let runs := (extractUncovRunsAuxM uncov t (t - s) none []).ret
    runs ≠ [] ∧
    runs.Pairwise (fun p q => p.2 < q.1) ∧
    (∀ q ∈ runs, s ≤ q.1 ∧ q.1 < q.2 ∧ q.2 ≤ t) ∧
    (∀ k, (∃ q ∈ runs, q.1 ≤ k ∧ k < q.2) ↔ s ≤ k ∧ k < t ∧ uncov.getD k false = true) := by
  have hloop : ∀ (rem : ℕ) (hrem : rem ≤ t - s) (cur : Option ℕ) (acc : List (ℕ × ℕ)),
      acc.Pairwise (fun p q => q.2 < p.1) →
      (∀ q ∈ acc, s ≤ q.1 ∧ q.1 < q.2 ∧ q.2 < t - rem) →
      (match cur with
       | none => ∀ k, (∃ q ∈ acc, q.1 ≤ k ∧ k < q.2) ↔
           s ≤ k ∧ k < t - rem ∧ uncov.getD k false = true
       | some st => s ≤ st ∧ st < t - rem ∧
           (∀ q ∈ acc, q.2 < st) ∧
           (∀ k, ((∃ q ∈ acc, q.1 ≤ k ∧ k < q.2) ∨ (st ≤ k ∧ k < t - rem)) ↔
             s ≤ k ∧ k < t - rem ∧ uncov.getD k false = true)) →
      let out := (extractUncovRunsAuxM uncov t rem cur acc).ret
      out.Pairwise (fun p q => p.2 < q.1) ∧
      (∀ q ∈ out, s ≤ q.1 ∧ q.1 < q.2 ∧ q.2 ≤ t) ∧
      (∀ k, (∃ q ∈ out, q.1 ≤ k ∧ k < q.2) ↔ s ≤ k ∧ k < t ∧ uncov.getD k false = true) := by
    intro rem
    induction rem with
    | zero =>
      intro _ cur acc hpw hbd hinv
      simp only [Nat.sub_zero] at hbd hinv
      cases cur with
      | none =>
        simp only [extractUncovRunsAuxM, TimeM.ret_bind, TimeM.ret_pure]
        refine ⟨List.pairwise_reverse.mpr hpw,
          fun q hq => by have := hbd q (List.mem_reverse.mp hq); omega,
          fun k => by simpa [List.mem_reverse] using hinv k⟩
      | some st =>
        simp only [extractUncovRunsAuxM, TimeM.ret_bind, TimeM.ret_pure]
        obtain ⟨hst1, hst2, hacc_lt, hiff⟩ := hinv
        have hpw' : ((st, t) :: acc).Pairwise (fun p q => q.2 < p.1) :=
          List.pairwise_cons.mpr ⟨fun q hq => hacc_lt q hq, hpw⟩
        refine ⟨List.pairwise_reverse.mpr hpw', fun q hq => ?_, fun k => ?_⟩
        · rw [List.mem_reverse, List.mem_cons] at hq
          rcases hq with rfl | hq'
          · exact ⟨hst1, hst2, le_refl _⟩
          · have := hbd q hq'; omega
        · simp only [List.mem_reverse, List.mem_cons, exists_eq_or_imp]
          rw [or_comm]
          exact hiff k
    | succ rem ih =>
      intro hrem cur acc hpw hbd hinv
      unfold extractUncovRunsAuxM
      simp only [TimeM.ret_bind]
      set k0 := t - (rem + 1)
      have hk0_next : t - rem = k0 + 1 := by omega
      have hsk0 : s ≤ k0 := by omega
      by_cases huk : uncov.getD k0 false = true
      · simp only [huk, ↓reduceIte]
        cases cur with
        | none =>
          refine ih (by omega) (some k0) acc hpw
            (fun q hq => by have := hbd q hq; omega) ?_
          refine ⟨hsk0, by omega, fun q hq => (hbd q hq).2.2, fun k => ?_⟩
          rw [hinv k, hk0_next]
          by_cases hkk : k = k0
          · subst hkk
            simp only [lt_irrefl, false_and, and_false, false_or, le_refl, Nat.lt_succ_self,
              true_and, hsk0, huk]
          · constructor
            · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2⟩)
              · exact ⟨h1, by omega, h3⟩
              · omega
            · rintro ⟨h1, h2, h3⟩
              exact Or.inl ⟨h1, by omega, h3⟩
        | some st =>
          obtain ⟨hst1, hst2, hacc_lt, hiff⟩ := hinv
          refine ih (by omega) (some st) acc hpw
            (fun q hq => by have := hbd q hq; omega) ?_
          refine ⟨hst1, by omega, hacc_lt, fun k => ?_⟩
          rw [hk0_next]
          by_cases hkk : k = k0
          · subst hkk
            constructor
            · intro _; exact ⟨hsk0, Nat.lt_succ_self _, huk⟩
            · intro _; exact Or.inr ⟨by omega, Nat.lt_succ_self _⟩
          · have hlt_iff : k < k0 + 1 ↔ k < k0 := by omega
            simp only [hlt_iff]
            exact hiff k
      · have hf : uncov.getD k0 false = false := Bool.eq_false_iff.mpr huk
        simp only [hf, Bool.false_eq_true, ↓reduceIte]
        cases cur with
        | none =>
          refine ih (by omega) none acc hpw
            (fun q hq => by have := hbd q hq; omega) fun k => ?_
          rw [hinv k, hk0_next]
          by_cases hkk : k = k0
          · subst hkk; simp [hf]
          · have hlt_iff : k < k0 + 1 ↔ k < k0 := by omega
            simp only [hlt_iff]
        | some st =>
          obtain ⟨hst1, hst2, hacc_lt, hiff⟩ := hinv
          have hpw' : ((st, k0) :: acc).Pairwise (fun p q => q.2 < p.1) :=
            List.pairwise_cons.mpr ⟨fun q hq => hacc_lt q hq, hpw⟩
          refine ih (by omega) none ((st, k0) :: acc) hpw'
            (fun q hq => by
              rcases List.mem_cons.mp hq with rfl | hq'
              · exact ⟨hst1, hst2, by omega⟩
              · have := hbd q hq'; omega) fun k => ?_
          simp only [List.mem_cons, exists_eq_or_imp]
          rw [or_comm, hiff k, hk0_next]
          by_cases hkk : k = k0
          · subst hkk; simp [hf]
          · have hlt_iff : k < k0 + 1 ↔ k < k0 := by omega
            simp only [hlt_iff]
  obtain ⟨hpw, hbd, hiff⟩ := hloop (t - s) (le_refl _) none [] List.Pairwise.nil
    (fun _ h => absurd h List.not_mem_nil)
    (fun k => by
      have hts : t - (t - s) = s := by omega
      simp only [hts, List.not_mem_nil, false_and, exists_false, false_iff, not_and]
      intro h1 h2; omega)
  refine ⟨?_, hpw, hbd, hiff⟩
  intro hemp
  have h1 := (hiff s).mpr ⟨le_refl _, hst, hs_u⟩
  rw [hemp] at h1
  obtain ⟨_, hm, _⟩ := h1
  exact List.not_mem_nil hm

theorem collectLeftClipsM_mem (a b : ℕ) (L : List CompressedInterval) (acc : List ℕ) (x : ℕ) :
    x ∈ (collectLeftClipsM a b L acc).ret ↔
      x = a ∨ x ∈ acc ∨ ∃ cK ∈ L, cK.l < a ∧ a < cK.r ∧ cK.r < b ∧ x = cK.r := by
  induction L generalizing acc with
  | nil => simp [collectLeftClipsM]
  | cons cK rest ih =>
    unfold collectLeftClipsM
    simp only [TimeM.ret_bind]
    set acc' := if cK.l < a ∧ a < cK.r ∧ cK.r < b then cK.r :: acc else acc
    rw [ih acc']
    have hacc' : x ∈ acc' ↔ x ∈ acc ∨ (cK.l < a ∧ a < cK.r ∧ cK.r < b ∧ x = cK.r) := by
      dsimp only [acc']
      by_cases hc : cK.l < a ∧ a < cK.r ∧ cK.r < b
      · simp [hc, or_comm]
      · simp only [hc, ↓reduceIte]
        exact ⟨Or.inl, fun h => h.elim id fun ⟨h1, h2, h3, _⟩ => absurd ⟨h1, h2, h3⟩ hc⟩
    rw [hacc']
    simp only [List.mem_cons, exists_eq_or_imp]
    constructor
    · rintro (h1 | (h2 | h3) | h4)
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl h3))
      · exact Or.inr (Or.inr (Or.inr h4))
    · rintro (h1 | h2 | (h3 | h4))
      · exact Or.inl h1
      · exact Or.inr (Or.inl (Or.inl h2))
      · exact Or.inr (Or.inl (Or.inr h3))
      · exact Or.inr (Or.inr h4)

theorem collectRightClipsM_mem (a b : ℕ) (L : List CompressedInterval) (acc : List ℕ)
    (x : ℕ) :
    x ∈ (collectRightClipsM a b L acc).ret ↔
      x = b ∨ x ∈ acc ∨ ∃ cK ∈ L, a < cK.l ∧ cK.l < b ∧ b < cK.r ∧ x = cK.l := by
  induction L generalizing acc with
  | nil => simp [collectRightClipsM]
  | cons cK rest ih =>
    unfold collectRightClipsM
    simp only [TimeM.ret_bind]
    set acc' := if a < cK.l ∧ cK.l < b ∧ b < cK.r then cK.l :: acc else acc
    rw [ih acc']
    have hacc' : x ∈ acc' ↔ x ∈ acc ∨ (a < cK.l ∧ cK.l < b ∧ b < cK.r ∧ x = cK.l) := by
      dsimp only [acc']
      by_cases hc : a < cK.l ∧ cK.l < b ∧ b < cK.r
      · simp [hc, or_comm]
      · simp only [hc, ↓reduceIte]
        exact ⟨Or.inl, fun h => h.elim id fun ⟨h1, h2, h3, _⟩ => absurd ⟨h1, h2, h3⟩ hc⟩
    rw [hacc']
    simp only [List.mem_cons, exists_eq_or_imp]
    constructor
    · rintro (h1 | (h2 | h3) | h4)
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl h3))
      · exact Or.inr (Or.inr (Or.inr h4))
    · rintro (h1 | h2 | (h3 | h4))
      · exact Or.inl h1
      · exact Or.inr (Or.inl (Or.inl h2))
      · exact Or.inr (Or.inl (Or.inr h3))
      · exact Or.inr (Or.inr h4)


end Papers.arxiv_2604_24237
