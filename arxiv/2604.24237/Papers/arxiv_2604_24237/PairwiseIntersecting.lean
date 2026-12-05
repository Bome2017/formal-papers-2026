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
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pairwise Intersecting / Single-Interval Covered Areas (Section 4.3)

This module formalizes Section 4.3 of Pawlowski and Froese (arXiv:2604.24237):

* If all intervals in `ℐ` pairwise intersect or touch, then every non-empty covered area is a
  single interval (`allCoveredAreasInterval_of_pairwise_intersecting_or_touching`).
* **Theorem 4 (`thm:pairwise-intersecting`)**: Any `f`-Interval Ordering instance where every
  non-empty covered area is a single interval has `|ℰ_ℐ| ≤ n (n^2 + 1)` (`O(n^3)`) with every
  exposed part having at most 2 interval components, and is solved exactly in `O(n^6)` time for
  arbitrary cost functions `f`.

## Main definitions

* `Papers.arxiv_2604_24237.RealInterval.intersectsOrTouches`: two intervals intersect or touch
  (`I.startPt ≤ J.endPt ∧ J.startPt ≤ I.endPt`).
* `Papers.arxiv_2604_24237.AllCoveredAreasInterval`: predicate that every non-empty subset
  `S ⊆ ℐ` has a single-interval covered area `C(S)`.
* `Papers.arxiv_2604_24237.computeSingleCovExposedM`: `O(n^4)` exact enumeration of `ℰ_ℐ`.
* `Papers.arxiv_2604_24237.solveSingleIntervalCoveredM`: end-to-end `O(n^6)` solver for
  Theorem 4 (`thm:pairwise-intersecting`).

## Main results

* `allCoveredAreasInterval_of_pairwise_intersecting_or_touching`.
* `card_exposedParts_le_of_allCoveredAreasInterval`.
* `solveSingleIntervalCoveredM_correct_and_time` (Theorem 4, `thm:pairwise-intersecting`).
-/

public section

namespace Papers.arxiv_2604_24237

open Cslib.Algorithms.Lean (TimeM)

/-! ### Pairwise intersecting or touching intervals imply single-interval covered areas -/

/-- Predicate that every non-empty subset `S ⊆ ℐ` has a single-interval covered area `C(S)`. -/
def AllCoveredAreasInterval (ℐ : Finset RealInterval) : Prop :=
  ∀ S : Finset RealInterval, S ⊆ ℐ → S.Nonempty → ∃ C : RealInterval, coveredArea S = C.toSet

theorem allCoveredAreasInterval_iff (ℐ : Finset RealInterval) :
    AllCoveredAreasInterval ℐ ↔
      ∀ S : Finset RealInterval, S ⊆ ℐ → S.Nonempty →
        ∃ C : RealInterval, coveredArea S = C.toSet := Iff.rfl

/-- If intervals in `ℐ` pairwise intersect or touch, then every non-empty covered area is a
single interval. -/
theorem allCoveredAreasInterval_of_pairwise_intersecting_or_touching {ℐ : Finset RealInterval}
    (hpair : ∀ I ∈ ℐ, ∀ J ∈ ℐ, I.intersectsOrTouches J) :
    AllCoveredAreasInterval ℐ := by
  intro S hS hSne
  obtain ⟨Imin, hImin_S, hImin_le⟩ := Finset.exists_min_image S RealInterval.startPt hSne
  obtain ⟨Imax, hImax_S, hImax_ge⟩ := Finset.exists_max_image S RealInterval.endPt hSne
  have hlt : Imin.startPt < Imax.endPt :=
    lt_of_lt_of_le Imin.lt (hImax_ge Imin hImin_S)
  refine ⟨⟨Imin.startPt, Imax.endPt, hlt⟩, ?_⟩
  ext x
  rw [mem_coveredArea]
  change (∃ I ∈ S, I.startPt ≤ x ∧ x < I.endPt) ↔ Imin.startPt ≤ x ∧ x < Imax.endPt
  constructor
  · rintro ⟨I, hIS, h1, h2⟩
    exact ⟨le_trans (hImin_le I hIS) h1, lt_of_lt_of_le h2 (hImax_ge I hIS)⟩
  · rintro ⟨h1, h2⟩
    by_cases hx : x < Imin.endPt
    · exact ⟨Imin, hImin_S, h1, hx⟩
    · push Not at hx
      have ht := ((RealInterval.intersectsOrTouches_iff Imin Imax).mp
        (hpair Imin (hS hImin_S) Imax (hS hImax_S))).2
      exact ⟨Imax, hImax_S, le_trans ht hx, h2⟩

/-! ### `O(n^4)` enumeration of `ℰ_ℐ` when all covered areas are intervals -/

/-- Subtract each covered interval `(a, b) ∈ coveredList` from a single interval `cI`, appending
all non-empty results to `acc`. Each call to `subtractIntervalFromRunsM` runs in `O(1)` time. -/
@[expose] def singleCovInnerM (cI : CompressedInterval) :
    List (ℕ × ℕ) → List (List (ℕ × ℕ)) → TimeM ℕ (List (List (ℕ × ℕ)))
  | [], acc => do
    TimeM.tick 1
    return acc
  | (a, b) :: rest, acc => do
    let sub ← subtractIntervalFromRunsM a b [(cI.l, cI.r)]
    TimeM.tick 1
    let acc' := if sub.isEmpty then acc else sub :: acc
    singleCovInnerM cI rest acc'

/-- Outer loop over `cI ∈ intervals` collecting `[(cI.l, cI.r)]` and all non-empty `cI \ C` for
`C ∈ coveredList`. -/
@[expose] def singleCovOuterM (coveredList : List (ℕ × ℕ)) :
    List CompressedInterval → List (List (ℕ × ℕ)) → TimeM ℕ (List (List (ℕ × ℕ)))
  | [], acc => do
    TimeM.tick 1
    return acc
  | cI :: rest, acc => do
    TimeM.tick 1
    let acc1 ← singleCovInnerM cI coveredList ([(cI.l, cI.r)] :: acc)
    singleCovOuterM coveredList rest acc1

/-- Compute the exact deduplicated list of all non-empty exposed parts `ℰ_ℐ` for instances where
every covered area is a single interval, in `O(n^4)` time. -/
@[expose] def computeSingleCovExposedM (ci : CompressedInstance) (coveredList : List (ℕ × ℕ)) :
    TimeM ℕ (List (List (ℕ × ℕ))) := do
  let raw ← singleCovOuterM coveredList ci.intervals []
  let sorted ← mergeSortCostM 3 runsLexLe raw
  dedupSortedM 3 (fun x y => decide (x = y)) sorted

private theorem singleCovInnerM_time_le (cI : CompressedInterval) (cl : List (ℕ × ℕ))
    (acc : List (List (ℕ × ℕ))) :
    (singleCovInnerM cI cl acc).time ≤ 4 * cl.length + 1 := by
  induction cl generalizing acc with
  | nil => simp [singleCovInnerM]
  | cons p rest ih =>
    obtain ⟨a, b⟩ := p
    unfold singleCovInnerM
    simp only [TimeM.time_bind, TimeM.time_tick, List.length_cons]
    have hsub := subtractIntervalFromRunsM_time a b [(cI.l, cI.r)]
    simp only [List.length_singleton] at hsub
    have hih := ih (if (subtractIntervalFromRunsM a b [(cI.l, cI.r)]).ret.isEmpty then acc
      else (subtractIntervalFromRunsM a b [(cI.l, cI.r)]).ret :: acc)
    omega

private theorem singleCovOuterM_time_le (cl : List (ℕ × ℕ)) (ints : List CompressedInterval)
    (acc : List (List (ℕ × ℕ))) :
    (singleCovOuterM cl ints acc).time ≤ ints.length * (4 * cl.length + 2) + 1 := by
  induction ints generalizing acc with
  | nil => simp [singleCovOuterM]
  | cons cI rest ih =>
    unfold singleCovOuterM
    simp only [TimeM.time_bind, TimeM.time_tick, List.length_cons]
    have h1 := singleCovInnerM_time_le cI cl ([(cI.l, cI.r)] :: acc)
    have h2 := ih (singleCovInnerM cI cl ([(cI.l, cI.r)] :: acc)).ret
    have hmul : (rest.length + 1) * (4 * cl.length + 2) =
        rest.length * (4 * cl.length + 2) + (4 * cl.length + 2) := Nat.succ_mul _ _
    omega

private theorem singleCovInnerM_spec (cI : CompressedInterval) (cl : List (ℕ × ℕ))
    (acc : List (List (ℕ × ℕ))) :
    let out := (singleCovInnerM cI cl acc).ret
    out.length ≤ cl.length + acc.length ∧
    (∀ x, x ∈ out ↔ x ∈ acc ∨
      ∃ p ∈ cl, x = (subtractIntervalFromRunsM p.1 p.2 [(cI.l, cI.r)]).ret ∧ x ≠ []) := by
  induction cl generalizing acc with
  | nil => simp [singleCovInnerM]
  | cons p rest ih =>
    obtain ⟨a, b⟩ := p
    unfold singleCovInnerM
    simp only [TimeM.ret_bind, List.length_cons]
    set sub := (subtractIntervalFromRunsM a b [(cI.l, cI.r)]).ret
    set acc' := if sub.isEmpty then acc else sub :: acc
    obtain ⟨hlen, hmem⟩ := ih acc'
    have hacc'_len : acc'.length ≤ acc.length + 1 := by
      dsimp only [acc']; split_ifs <;> simp
    refine ⟨by omega, fun x => ?_⟩
    rw [hmem x]
    have hacc'_mem : x ∈ acc' ↔ x ∈ acc ∨ (x = sub ∧ x ≠ []) := by
      dsimp only [acc']
      by_cases hemp : sub = []
      · simp [hemp]
      · have hne : sub.isEmpty = false := by
          cases hsub : sub with
          | nil => exact absurd hsub hemp
          | cons _ _ => rfl
        simp only [hne, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
        constructor
        · rintro (rfl | h)
          · exact Or.inr ⟨rfl, hemp⟩
          · exact Or.inl h
        · rintro (h | ⟨rfl, _⟩)
          · exact Or.inr h
          · exact Or.inl rfl
    rw [hacc'_mem]
    simp only [List.mem_cons, exists_eq_or_imp]
    tauto

private theorem singleCovOuterM_spec (cl : List (ℕ × ℕ)) (ints : List CompressedInterval)
    (acc : List (List (ℕ × ℕ))) :
    let out := (singleCovOuterM cl ints acc).ret
    out.length ≤ ints.length * (cl.length + 1) + acc.length ∧
    (∀ x, x ∈ out ↔ x ∈ acc ∨
      ∃ cI ∈ ints, x = [(cI.l, cI.r)] ∨
        ∃ p ∈ cl, x = (subtractIntervalFromRunsM p.1 p.2 [(cI.l, cI.r)]).ret ∧ x ≠ []) := by
  induction ints generalizing acc with
  | nil => simp [singleCovOuterM]
  | cons cI rest ih =>
    unfold singleCovOuterM
    simp only [TimeM.ret_bind, List.length_cons]
    obtain ⟨hlen1, hmem1⟩ := singleCovInnerM_spec cI cl ([(cI.l, cI.r)] :: acc)
    obtain ⟨hlen2, hmem2⟩ := ih (singleCovInnerM cI cl ([(cI.l, cI.r)] :: acc)).ret
    simp only [List.length_cons] at hlen1
    have hmul : (rest.length + 1) * (cl.length + 1) =
        rest.length * (cl.length + 1) + (cl.length + 1) := Nat.succ_mul _ _
    refine ⟨by omega, fun x => ?_⟩
    rw [hmem2 x, hmem1 x]
    simp only [List.mem_cons, exists_eq_or_imp]
    constructor
    · rintro (((h1 | h2) | h3) | h4)
      · exact Or.inr (Or.inl (Or.inl h1))
      · exact Or.inl h2
      · exact Or.inr (Or.inl (Or.inr h3))
      · exact Or.inr (Or.inr h4)
    · rintro (h2 | ((h1 | h3) | h4))
      · exact Or.inl (Or.inl (Or.inr h2))
      · exact Or.inl (Or.inl (Or.inl h1))
      · exact Or.inl (Or.inr h3)
      · exact Or.inr h4

private theorem setOfRuns_eq_setOfMask_pi {pts : Array ℝ} (hsorted : pts.toList.Pairwise (· < ·))
    {runs : List (ℕ × ℕ)} (hbd : ∀ q ∈ runs, q.1 < q.2 ∧ q.2 < pts.size) :
    let g : EndpointGrid := ⟨pts.toList, hsorted⟩
    setOfRuns pts runs = g.setOfMask
      (Finset.univ.filter fun k => ∃ q ∈ runs, q.1 ≤ k.val ∧ k.val < q.2) := by
  let g : EndpointGrid := ⟨pts.toList, hsorted⟩
  ext x
  rw [mem_setOfRuns, g.mem_setOfMask]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨q, hq, hx⟩
    have hqbd := hbd q hq
    rw [array_getD_eq_getElem pts (lt_trans hqbd.1 hqbd.2),
      array_getD_eq_getElem pts hqbd.2] at hx
    have hx' : x ∈ g.setOfMask (g.maskOfIdx q.1 q.2) := by
      rw [g.setOfMask_maskOfIdx hqbd.1 hqbd.2]; exact hx
    obtain ⟨k, hk, hxk⟩ := g.mem_setOfMask.mp hx'
    obtain ⟨h1, h2⟩ := g.mem_maskOfIdx.mp hk
    exact ⟨k, ⟨q, hq, h1, h2⟩, hxk⟩
  · rintro ⟨k, ⟨q, hq, h1, h2⟩, hxk⟩
    have hqbd := hbd q hq
    have hx' : x ∈ (g.intervalOfIdx q.1 q.2 hqbd.1 hqbd.2).toSet := by
      rw [← g.setOfMask_maskOfIdx hqbd.1 hqbd.2]
      exact g.mem_setOfMask.mpr ⟨k, g.mem_maskOfIdx.mpr ⟨h1, h2⟩, hxk⟩
    refine ⟨q, hq, ?_⟩
    rw [array_getD_eq_getElem pts (lt_trans hqbd.1 hqbd.2),
      array_getD_eq_getElem pts hqbd.2]
    exact hx'

private theorem setOfRuns_subtract_pi {pts : Array ℝ} (hsorted : pts.toList.Pairwise (· < ·))
    {a b : ℕ} (hab : a < b) (hb : b < pts.size)
    {runs : List (ℕ × ℕ)} (hpw : runs.Pairwise (fun p q => p.2 < q.1))
    (hbd : ∀ q ∈ runs, q.1 < q.2 ∧ q.2 < pts.size) :
    let g : EndpointGrid := ⟨pts.toList, hsorted⟩
    setOfRuns pts (subtractIntervalFromRunsM a b runs).ret =
      setOfRuns pts runs \ (g.intervalOfIdx a b hab hb).toSet := by
  let g : EndpointGrid := ⟨pts.toList, hsorted⟩
  obtain ⟨_, hbd_out, _, hiff⟩ := subtractIntervalFromRunsM_spec hab hb runs hpw hbd
  rw [setOfRuns_eq_setOfMask_pi hsorted hbd_out, setOfRuns_eq_setOfMask_pi hsorted hbd]
  dsimp only
  change g.setOfMask _ = g.setOfMask _ \ (g.intervalOfIdx a b hab hb).toSet
  rw [← g.setOfMask_maskOfIdx hab hb, ← g.setOfMask_sdiff]
  congr 1; ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, g.mem_maskOfIdx]
  exact hiff k.val

private theorem setOfRuns_singleton_pi {pts : Array ℝ} (hsorted : pts.toList.Pairwise (· < ·))
    {a b : ℕ} (hab : a < b) (hb : b < pts.size) :
    let g : EndpointGrid := ⟨pts.toList, hsorted⟩
    setOfRuns pts [(a, b)] = (g.intervalOfIdx a b hab hb).toSet := by
  let g : EndpointGrid := ⟨pts.toList, hsorted⟩
  ext x
  rw [mem_setOfRuns]
  simp only [List.mem_singleton, exists_eq_left]
  rw [array_getD_eq_getElem pts (lt_trans hab hb), array_getD_eq_getElem pts hb]
  rfl

private theorem setOfRuns_inj_of_valid_pi {pts : Array ℝ} (hsorted : pts.toList.Pairwise (· < ·))
    {r₁ r₂ : List (ℕ × ℕ)} (hv₁ : IsValidCompressedRuns pts.size r₁)
    (hv₂ : IsValidCompressedRuns pts.size r₂)
    (heq : setOfRuns pts r₁ = setOfRuns pts r₂) : r₁ = r₂ := by
  let g : EndpointGrid := ⟨pts.toList, hsorted⟩
  have h1 := isValidCompressedRuns_iff.mp hv₁
  have h2 := isValidCompressedRuns_iff.mp hv₂
  have hdec : ∀ (r : List (ℕ × ℕ)) (hr : IsValidCompressedRuns pts.size r),
      IsIntervalDecomposition (setOfRuns pts r)
        (r.pmap (fun q (hq : q.1 < q.2 ∧ q.2 < pts.size) => g.intervalOfIdx q.1 q.2 hq.1 hq.2)
          (fun q hq => (isValidCompressedRuns_iff.mp hr).2.2 q hq)) := by
    intro r hr
    have hv := isValidCompressedRuns_iff.mp hr
    have hpw : (r.pmap (fun q (hq : q.1 < q.2 ∧ q.2 < pts.size) =>
        g.intervalOfIdx q.1 q.2 hq.1 hq.2) (fun q hq => hv.2.2 q hq)).Pairwise
        (fun I J => I.endPt < J.startPt) := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp only [List.length_pmap] at hi hj
      simp only [List.getElem_pmap]
      have hrel := List.pairwise_iff_getElem.mp hv.2.1 i j hi hj hij
      have hbi := hv.2.2 r[i] (List.getElem_mem hi)
      have hbj := hv.2.2 r[j] (List.getElem_mem hj)
      exact g.getElem_lt_getElem hbi.2 (lt_trans hbj.1 hbj.2) hrel
    refine isIntervalDecomposition_iff.mpr ⟨hpw, ?_⟩
    ext x
    simp only [mem_setOfRuns, Set.mem_iUnion, exists_prop, List.mem_pmap]
    constructor
    · rintro ⟨q, hq, hx⟩
      have hbd := hv.2.2 q hq
      refine ⟨g.intervalOfIdx q.1 q.2 hbd.1 hbd.2, ⟨q, hq, rfl⟩, ?_⟩
      rw [array_getD_eq_getElem pts (lt_trans hbd.1 hbd.2),
        array_getD_eq_getElem pts hbd.2] at hx
      exact hx
    · rintro ⟨_, ⟨q, hq, rfl⟩, hx⟩
      have hbd := hv.2.2 q hq
      refine ⟨q, hq, ?_⟩
      rw [array_getD_eq_getElem pts (lt_trans hbd.1 hbd.2),
        array_getD_eq_getElem pts hbd.2]
      exact hx
  have hd1 := hdec r₁ hv₁
  have hd2 := hdec r₂ hv₂
  rw [heq] at hd1
  have hlist := isIntervalDecomposition_unique hd1 hd2
  have hlen : r₁.length = r₂.length := by
    have := congrArg List.length hlist
    simpa using this
  refine List.ext_getElem hlen fun i hi₁ hi₂ => ?_
  have hgi := congrArg (fun L => L[i]?) hlist
  have hi₁' : i < (r₁.pmap (fun q (hq : q.1 < q.2 ∧ q.2 < pts.size) =>
      g.intervalOfIdx q.1 q.2 hq.1 hq.2) (fun q hq => h1.2.2 q hq)).length := by
    simp [hi₁]
  have hi₂' : i < (r₂.pmap (fun q (hq : q.1 < q.2 ∧ q.2 < pts.size) =>
      g.intervalOfIdx q.1 q.2 hq.1 hq.2) (fun q hq => h2.2.2 q hq)).length := by
    simp [hi₂]
  rw [List.getElem?_eq_getElem hi₁', List.getElem?_eq_getElem hi₂'] at hgi
  simp only [Option.some.injEq, List.getElem_pmap] at hgi
  have hbi := h1.2.2 r₁[i] (List.getElem_mem hi₁)
  have hbj := h2.2.2 r₂[i] (List.getElem_mem hi₂)
  exact Prod.ext
    (g.getElem_inj (lt_trans hbi.1 hbi.2) (lt_trans hbj.1 hbj.2)
      (congrArg RealInterval.startPt hgi))
    (g.getElem_inj hbi.2 hbj.2 (congrArg RealInterval.endPt hgi))

/-- Correctness of `computeSingleCovExposedM` under `AllCoveredAreasInterval ℐ`. -/
theorem computeSingleCovExposedM_spec {ℐ : Finset RealInterval} {ci : CompressedInstance}
    {coveredList : List (ℕ × ℕ)} {isCovered : Array Bool} {countArr : Array ℕ}
    (hpre : ValidPreproc ℐ ci coveredList isCovered countArr)
    (hcov_len : coveredList.length ≤ ℐ.card ^ 2)
    (hall : AllCoveredAreasInterval ℐ) :
    let out := (computeSingleCovExposedM ci coveredList).ret
    out.Nodup ∧
    out.length ≤ ℐ.card * (ℐ.card ^ 2 + 1) ∧
    (∀ runs ∈ out, IsValidCompressedRuns ci.pts.size runs ∧ runs.length ≤ 2) ∧
    (∀ E : Set ℝ, E ∈ exposedParts ℐ ↔ ∃ runs ∈ out, setOfRuns ci.pts runs = E) := by
  classical
  set raw := (singleCovOuterM coveredList ci.intervals []).ret
  set sorted := (mergeSortCostM 3 runsLexLe raw).ret
  set dedup := (dedupSortedM 3 (fun x y => decide (x = y)) sorted).ret
  obtain ⟨hraw_len, hraw_mem⟩ := singleCovOuterM_spec coveredList ci.intervals []
  have hsort_perm : sorted.Perm raw := mergeSortCostM_perm 3 runsLexLe raw
  have hsort_pw : sorted.Pairwise (fun a b => runsLexLe a b = true) :=
    mergeSortCostM_pairwise 3 runsLexLe runsLexLe_total (fun _ _ _ => runsLexLe_trans) raw
  obtain ⟨_, hdd_nd, hdd_mem⟩ := dedupSortedM_spec 3
    (r := fun a b => runsLexLe a b = true) (fun _ _ => runsLexLe_antisymm) hsort_pw
  have hmem_dedup : ∀ x, x ∈ dedup ↔ x ∈ raw := fun x =>
    (hdd_mem x).trans hsort_perm.mem_iff
  have hci_len : ci.intervals.length = ℐ.card := by
    have hbi : (ci.intervals.attach.map fun c =>
        hpre.toGrid.intervalOfIdx c.1.l c.1.r c.1.lt (hpre.intervals_inBounds c.1 c.2)).Nodup := by
      rw [List.nodup_map_iff_inj_on (List.nodup_attach.mpr hpre.intervals_nodup)]
      intro a _ b _ heq
      have hra := hpre.intervals_inBounds a.1 a.2
      have hrb := hpre.intervals_inBounds b.1 b.2
      exact Subtype.ext (CompressedInterval.ext
        (hpre.toGrid.getElem_inj (lt_trans a.1.lt hra) (lt_trans b.1.lt hrb)
          (congrArg RealInterval.startPt heq))
        (hpre.toGrid.getElem_inj hra hrb (congrArg RealInterval.endPt heq)))
    have hto : (ci.intervals.attach.map fun c =>
        hpre.toGrid.intervalOfIdx c.1.l c.1.r c.1.lt
          (hpre.intervals_inBounds c.1 c.2)).toFinset = ℐ := by
      ext I
      simp only [List.mem_toFinset, List.mem_map, List.mem_attach, true_and, Subtype.exists]
      rw [hpre.intervals_mem_iff]
      constructor
      · rintro ⟨c, hc, hEq⟩
        exact ⟨c, hc, hpre.intervals_inBounds c hc, congrArg RealInterval.startPt hEq.symm,
          congrArg RealInterval.endPt hEq.symm⟩
      · rintro ⟨c, hc, hr, hs, he⟩
        exact ⟨c, hc, RealInterval.ext hs.symm he.symm⟩
    rw [← hto, List.toFinset_card_of_nodup hbi, List.length_map, List.length_attach]
  have hout_len : dedup.length ≤ ℐ.card * (ℐ.card ^ 2 + 1) := by
    have h1 := dedupSortedM_length_le 3 (fun x y => decide (x = y)) sorted
    rw [hsort_perm.length_eq] at h1
    simp only [List.length_nil, Nat.add_zero] at hraw_len
    have h2 : ci.intervals.length * (coveredList.length + 1) ≤ ℐ.card * (ℐ.card ^ 2 + 1) := by
      rw [hci_len]
      exact Nat.mul_le_mul_left _ (Nat.add_le_add_right hcov_len 1)
    exact le_trans h1 (le_trans hraw_len h2)
  have hout_val : ∀ runs ∈ dedup, IsValidCompressedRuns ci.pts.size runs ∧ runs.length ≤ 2 := by
    intro runs hruns
    rw [hmem_dedup, hraw_mem] at hruns
    rcases hruns with hnil | ⟨cI, hcI, rfl | ⟨⟨a, b⟩, hp, rfl, hne⟩⟩
    · exact absurd hnil List.not_mem_nil
    · have hcIr := hpre.intervals_inBounds cI hcI
      exact ⟨isValidCompressedRuns_iff.mpr ⟨by simp, List.pairwise_singleton _ _,
        fun q hq => by simp only [List.mem_singleton] at hq; rw [hq]; exact ⟨cI.lt, hcIr⟩⟩, by simp⟩
    · obtain ⟨hab, hb, _⟩ := (hpre.coveredList_mem_iff (a, b)).mp hp
      have hcIr := hpre.intervals_inBounds cI hcI
      obtain ⟨hpw, hbd_out, hlen_out, _⟩ := subtractIntervalFromRunsM_spec hab hb
        [(cI.l, cI.r)] (List.pairwise_singleton _ _)
        (fun q hq => by simp only [List.mem_singleton] at hq; rw [hq]; exact ⟨cI.lt, hcIr⟩)
      simp only [List.length_singleton] at hlen_out
      exact ⟨isValidCompressedRuns_iff.mpr ⟨hne, hpw, hbd_out⟩, hlen_out⟩
  have hout_ex : ∀ E : Set ℝ, E ∈ exposedParts ℐ ↔ ∃ runs ∈ dedup, setOfRuns ci.pts runs = E := by
    intro E
    constructor
    · intro hE
      obtain ⟨hEne, I, hI, P, hP, hI_not, rfl⟩ := mem_exposedParts_iff.mp hE
      obtain ⟨cI, hcI, hcIr, hIs, hIe⟩ := (hpre.intervals_mem_iff I).mp hI
      have hI_eq : I = hpre.toGrid.intervalOfIdx cI.l cI.r cI.lt hcIr := RealInterval.ext hIs hIe
      by_cases hPemp : P = ∅
      · refine ⟨[(cI.l, cI.r)], ?_, ?_⟩
        · rw [hmem_dedup, hraw_mem]
          exact Or.inr ⟨cI, hcI, Or.inl rfl⟩
        · rw [hPemp, coveredArea_empty, Set.sdiff_empty, hI_eq,
            setOfRuns_singleton_pi hpre.pts_sorted cI.lt hcIr]
          rfl
      · have hPne : P.Nonempty := Finset.nonempty_iff_ne_empty.mpr hPemp
        obtain ⟨C, hC_eq⟩ := hall P hP hPne
        have hC_cov : IsCoveredInterval ℐ C := by
          have hdec : IsIntervalDecomposition (coveredArea P) [C] :=
            isIntervalDecomposition_iff.mpr ⟨List.pairwise_singleton _ _, by simp [hC_eq]⟩
          exact (component_of_coveredArea_isCoveredInterval hP hdec List.mem_cons_self).1
        have hC_ep : C.startPt ∈ ci.pts.toList ∧ C.endPt ∈ ci.pts.toList := by
          obtain ⟨⟨K1, hK1, hK1s⟩, ⟨K2, hK2, hK2e⟩⟩ := endpoints_of_isCoveredInterval hC_cov
          exact ⟨(hpre.pts_eq_endpoints _).mpr (hK1s ▸ startPt_mem_endpointsFinset hK1),
            (hpre.pts_eq_endpoints _).mpr (hK2e ▸ endPt_mem_endpointsFinset hK2)⟩
        obtain ⟨a, ha, hCs⟩ := List.getElem_of_mem hC_ep.1
        obtain ⟨b, hb, hCe⟩ := List.getElem_of_mem hC_ep.2
        have ha_sz : a < ci.pts.size := ha
        have hb_sz : b < ci.pts.size := hb
        have hab : a < b := by
          by_contra hle; push Not at hle
          have hge := hpre.toGrid.getElem_le_getElem hb_sz ha_sz hle
          change ci.pts.toList[b]'hb_sz ≤ ci.pts.toList[a]'ha_sz at hge
          rw [hCs, hCe] at hge; linarith [C.lt]
        have hC_idx : C = hpre.toGrid.intervalOfIdx a b hab hb_sz :=
          RealInterval.ext hCs.symm hCe.symm
        have hp_mem : (a, b) ∈ coveredList :=
          (hpre.coveredList_mem_iff (a, b)).mpr ⟨hab, hb_sz,
            by convert hC_cov using 1; exact hC_idx.symm⟩
        set sub := (subtractIntervalFromRunsM a b [(cI.l, cI.r)]).ret
        have hsub_set : setOfRuns ci.pts sub = I.toSet \ coveredArea P := by
          rw [setOfRuns_subtract_pi hpre.pts_sorted hab hb_sz (List.pairwise_singleton _ _)
              (fun q hq => by simp only [List.mem_singleton] at hq; rw [hq]; exact ⟨cI.lt, hcIr⟩),
            setOfRuns_singleton_pi hpre.pts_sorted cI.lt hcIr]
          change (hpre.toGrid.intervalOfIdx cI.l cI.r cI.lt hcIr).toSet \
              (hpre.toGrid.intervalOfIdx a b hab hb_sz).toSet = I.toSet \ coveredArea P
          rw [← hI_eq, ← hC_idx, hC_eq]
        have hsub_ne : sub ≠ [] := by
          intro h; rw [h] at hsub_set
          obtain ⟨x, hx⟩ := hEne
          rw [← hsub_set, mem_setOfRuns] at hx
          obtain ⟨_, hmem, _⟩ := hx
          exact List.not_mem_nil hmem
        refine ⟨sub, ?_, hsub_set⟩
        rw [hmem_dedup, hraw_mem]
        exact Or.inr ⟨cI, hcI, Or.inr ⟨(a, b), hp_mem, rfl, hsub_ne⟩⟩
    · rintro ⟨runs, hruns, rfl⟩
      rw [hmem_dedup, hraw_mem] at hruns
      rcases hruns with hnil | ⟨cI, hcI, rfl | ⟨⟨a, b⟩, hp, rfl, hne⟩⟩
      · exact absurd hnil List.not_mem_nil
      · have hcIr := hpre.intervals_inBounds cI hcI
        let I := hpre.toGrid.intervalOfIdx cI.l cI.r cI.lt hcIr
        have hI_mem : I ∈ ℐ := (hpre.intervals_mem_iff I).mpr ⟨cI, hcI, hcIr, rfl, rfl⟩
        rw [setOfRuns_singleton_pi hpre.pts_sorted cI.lt hcIr]
        refine mem_exposedParts_iff.mpr ⟨⟨I.startPt, RealInterval.startPt_mem I⟩, I, hI_mem,
          ∅, Finset.empty_subset _, Finset.notMem_empty _, ?_⟩
        rw [coveredArea_empty, Set.sdiff_empty]; rfl
      · obtain ⟨hab, hb, hC_cov⟩ := (hpre.coveredList_mem_iff (a, b)).mp hp
        have hcIr := hpre.intervals_inBounds cI hcI
        let I := hpre.toGrid.intervalOfIdx cI.l cI.r cI.lt hcIr
        let C := hpre.toGrid.intervalOfIdx a b hab hb
        have hI_mem : I ∈ ℐ := (hpre.intervals_mem_iff I).mpr ⟨cI, hcI, hcIr, rfl, rfl⟩
        have hsub_set : setOfRuns ci.pts (subtractIntervalFromRunsM a b [(cI.l, cI.r)]).ret =
            I.toSet \ C.toSet := by
          rw [setOfRuns_subtract_pi hpre.pts_sorted hab hb (List.pairwise_singleton _ _)
              (fun q hq => by simp only [List.mem_singleton] at hq; rw [hq]; exact ⟨cI.lt, hcIr⟩),
            setOfRuns_singleton_pi hpre.pts_sorted cI.lt hcIr]
          rfl
        have hsub_ne : (I.toSet \ C.toSet).Nonempty := by
          rw [← hsub_set]
          obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil _ hne
          have hqbd := (subtractIntervalFromRunsM_spec hab hb [(cI.l, cI.r)]
            (List.pairwise_singleton _ _)
            (fun r hr => by simp only [List.mem_singleton] at hr; rw [hr]; exact ⟨cI.lt, hcIr⟩)).2.1
            q hq
          refine ⟨ci.pts[q.1]'(lt_trans hqbd.1 hqbd.2), mem_setOfRuns.mpr ⟨q, hq, ?_⟩⟩
          rw [array_getD_eq_getElem ci.pts (lt_trans hqbd.1 hqbd.2),
            array_getD_eq_getElem ci.pts hqbd.2]
          exact ⟨le_refl _, hpre.toGrid.getElem_lt_getElem (lt_trans hqbd.1 hqbd.2) hqbd.2 hqbd.1⟩
        -- Since `C ∈ 𝒞*_ℐ`, `C = C(induced ℐ C)`, and `I \ C ≠ ∅` forces `I ∉ induced ℐ C`
        have hC_ind : coveredArea (induced ℐ C.toSet) = C.toSet := by
          obtain ⟨P₀, hP₀_sub, hP₀_cov⟩ := isCoveredInterval_iff.mp hC_cov
          have hP₀_cov' : coveredArea P₀ = C.toSet := hP₀_cov
          refine Set.Subset.antisymm (coveredArea_induced_subset ℐ C.toSet) ?_
          rw [← hP₀_cov']
          exact coveredArea_mono fun K hK => mem_induced.mpr ⟨hP₀_sub hK, fun x hx =>
            hP₀_cov' ▸ mem_coveredArea.mpr ⟨K, hK, hx⟩⟩
        have hI_not_ind : I ∉ induced ℐ C.toSet := by
          intro hmem
          obtain ⟨x, hxI, hxnotC⟩ := hsub_ne
          exact hxnotC ((mem_induced.mp hmem).2 hxI)
        rw [hsub_set]
        exact mem_exposedParts_iff.mpr ⟨hsub_ne, I, hI_mem, induced ℐ C.toSet,
          induced_subset ℐ C.toSet, hI_not_ind, by rw [hC_ind]⟩
  exact ⟨hdd_nd, hout_len, hout_val, hout_ex⟩

/-- Cardinality bound of **Theorem 4 (`thm:pairwise-intersecting`)**: when every non-empty covered
area of `ℐ` is a single interval, `|ℰ_ℐ| ≤ n (n^2 + 1)` (`O(n^3)`). -/
theorem card_exposedParts_le_of_allCoveredAreasInterval {ℐ : Finset RealInterval}
    (hall : AllCoveredAreasInterval ℐ) :
    (exposedPartsFinset ℐ).card ≤ ℐ.card * (ℐ.card ^ 2 + 1) := by
  classical
  set L := ℐ.toList
  have hL_nd : L.Nodup := Finset.nodup_toList ℐ
  have hL_mem : ∀ I, I ∈ L ↔ I ∈ ℐ := fun _ => Finset.mem_toList
  obtain ⟨hpts_sorted, _, hpts_eq, hbd, hnd, _, hmem⟩ := compressIntervalsM_spec hL_nd hL_mem
  set ci := (compressIntervalsM L).ret
  obtain ⟨hpre, hcov_len, _, _, _⟩ := preprocCoveredIntervalsM_spec hpts_sorted hpts_eq hbd hnd hmem
  set pre := (preprocCoveredIntervalsM ci).ret
  obtain ⟨hout_nd, hout_len, hout_val, hout_ex⟩ :=
    computeSingleCovExposedM_spec hpre hcov_len hall
  set out := (computeSingleCovExposedM ci pre.1).ret
  have hcard_eq : (exposedPartsFinset ℐ).card = out.length := by
    rw [← List.toFinset_card_of_nodup hout_nd]
    symm
    refine Finset.card_bij (fun runs _ => setOfRuns ci.pts runs) ?_ ?_ ?_
    · intro runs hr
      exact mem_exposedPartsFinset.mpr ((hout_ex _).mpr ⟨runs, List.mem_toFinset.mp hr, rfl⟩)
    · intro r₁ hr₁ r₂ hr₂ heq
      exact setOfRuns_inj_of_valid_pi hpts_sorted (hout_val r₁ (List.mem_toFinset.mp hr₁)).1
        (hout_val r₂ (List.mem_toFinset.mp hr₂)).1 heq
    · intro E hE
      obtain ⟨runs, hruns, rfl⟩ := (hout_ex E).mp (mem_exposedPartsFinset.mp hE)
      exact ⟨runs, List.mem_toFinset.mpr hruns, rfl⟩
  omega

/-! ### Theorem 4 (`thm:pairwise-intersecting`): End-to-end `O(n^6)` algorithm -/

/-- **Theorem 4 (`thm:pairwise-intersecting`)**: End-to-end `O(n^6)` solver for instances whose
non-empty covered areas are single intervals (in particular, pairwise intersecting or touching
intervals). -/
@[expose] noncomputable def solveSingleIntervalCoveredM (L : List RealInterval) (f : ℝ → ℝ) :
    TimeM ℕ (Option ℝ) := do
  let ci ← compressIntervalsM L
  let pre ← preprocCoveredIntervalsM ci
  let exposedList ← computeSingleCovExposedM ci pre.1
  let tbl ← algComputeOptM ci.pts ci.intervals pre.1 pre.2.1 pre.2.2.1 exposedList f
  sumTableComponentsM ci.pts.size tbl pre.2.2.2

/-- **Theorem 4 (`thm:pairwise-intersecting`)**: Any `f`-Interval Ordering instance where every
non-empty covered area is a single interval is solved exactly by `solveSingleIntervalCoveredM` in
`O(n^6)` time for arbitrary `f : ℝ → ℝ`. -/
theorem solveSingleIntervalCoveredM_correct_and_time {ℐ : Finset RealInterval}
    {L : List RealInterval} (hL_nd : L.Nodup) (hL_mem : ∀ I, I ∈ L ↔ I ∈ ℐ) (f : ℝ → ℝ)
    (hall : AllCoveredAreasInterval ℐ) :
    (solveSingleIntervalCoveredM L f).ret = some (optCost f ℐ) ∧
    (solveSingleIntervalCoveredM L f).time ≤ 100 * (ℐ.card + 1) ^ 6 := by
  classical
  have hcard : L.length = ℐ.card := by
    have hto : L.toFinset = ℐ := by ext I; simp [hL_mem]
    rw [← hto, List.toFinset_card_of_nodup hL_nd]
  obtain ⟨hpts_sorted, hpts_sz, hpts_eq, hbd, hnd, hci_len, hmem⟩ :=
    compressIntervalsM_spec hL_nd hL_mem
  set ci := (compressIntervalsM L).ret
  obtain ⟨hpre, hcov_len, htop_bd, htop_len, htop_decomp⟩ :=
    preprocCoveredIntervalsM_spec hpts_sorted hpts_eq hbd hnd hmem
  set pre := (preprocCoveredIntervalsM ci).ret
  obtain ⟨_, hexp_len, hexp_val, hexp_ex⟩ := computeSingleCovExposedM_spec hpre hcov_len hall
  set expList := (computeSingleCovExposedM ci pre.1).ret
  constructor
  · unfold solveSingleIntervalCoveredM
    simp only [TimeM.ret_bind]
    obtain ⟨σ, hσ⟩ := exists_optimalOrdering f ℐ
    refine algComputeOptM_correct_of_subset hpre expList
      (fun r hr => (hexp_val r hr).1)
      (fun r hr => (hexp_ex _).mpr ⟨r, hr, rfl⟩)
      f ⟨σ, (isOptimalOrdering_iff_eq_optCost f σ).mpr hσ, fun k hne =>
        (hexp_ex _).mp (mem_exposedParts.mpr ⟨hne, σ, k, rfl⟩)⟩
      pre.2.2.2 htop_bd htop_decomp
  · unfold solveSingleIntervalCoveredM
    simp only [TimeM.time_bind]
    set n := ℐ.card
    change (compressIntervalsM L).time + ((preprocCoveredIntervalsM ci).time +
        ((computeSingleCovExposedM ci pre.1).time +
        ((algComputeOptM ci.pts ci.intervals pre.1 pre.2.1 pre.2.2.1 expList f).time +
        (sumTableComponentsM ci.pts.size
          (algComputeOptM ci.pts ci.intervals pre.1 pre.2.1 pre.2.2.1 expList f).ret
          pre.2.2.2).time))) ≤
      100 * (n + 1) ^ 6
    have ht1 := compressIntervalsM_time_le L
    rw [hcard] at ht1
    have hlog2n : Nat.clog 2 (2 * n) ≤ n + 1 := by
      refine (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).mpr ?_
      induction n with
      | zero => simp
      | succ k ih =>
        have hpow : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by ring
        have hpos : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
        omega
    have ht1' : (compressIntervalsM L).time ≤ 5 * n * (n + 1) + 6 * n + 3 := by
      have := Nat.mul_le_mul_left (5 * n) hlog2n; omega
    have ht2 := preprocCoveredIntervalsM_time_le ci (hci_len.symm ▸ hpts_sz)
    rw [hci_len] at ht2
    -- Bound `(computeSingleCovExposedM ci pre.1).time`
    have ht3 : (computeSingleCovExposedM ci pre.1).time ≤ 20 * (n + 1) ^ 4 := by
      unfold computeSingleCovExposedM
      simp only [TimeM.time_bind]
      set raw := (singleCovOuterM pre.1 ci.intervals []).ret
      set sorted := (mergeSortCostM 3 runsLexLe raw).ret
      have hraw_len := (singleCovOuterM_spec pre.1 ci.intervals []).1
      simp only [List.length_nil, Nat.add_zero, hci_len] at hraw_len
      have hraw_bd : raw.length ≤ n * (n ^ 2 + 1) :=
        le_trans hraw_len (Nat.mul_le_mul_left n (Nat.add_le_add_right hcov_len 1))
      have hraw_le_pow : raw.length ≤ (n + 1) ^ 3 := by nlinarith
      have ht_outer := singleCovOuterM_time_le pre.1 ci.intervals []
      rw [hci_len] at ht_outer
      have ht_outer' : (singleCovOuterM pre.1 ci.intervals []).time ≤
          n * (4 * n ^ 2 + 2) + 1 := by
        have := Nat.mul_le_mul_left n (show 4 * pre.1.length + 2 ≤ 4 * n ^ 2 + 2 by omega)
        omega
      have ht_sort := mergeSortCostM_time_le 3 runsLexLe raw
      have ht_dedup := dedupSortedM_time_le 3 (fun x y => decide (x = y)) sorted
      have hsort_len : sorted.length = raw.length := (mergeSortCostM_perm 3 runsLexLe raw).length_eq
      have hlog_raw : Nat.clog 2 raw.length ≤ 3 * n + 3 := by
        refine (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).mpr ?_
        have h1 : n + 1 ≤ 2 ^ (n + 1) := by
          induction n with
          | zero => simp
          | succ k ih =>
            have h2 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by ring
            have hp : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
            omega
        calc raw.length ≤ (n + 1) ^ 3 := hraw_le_pow
          _ ≤ (2 ^ (n + 1)) ^ 3 := Nat.pow_le_pow_left h1 3
          _ = 2 ^ (3 * n + 3) := by rw [← pow_mul]; congr 1; ring
      have hmul_sort : 3 * (raw.length * Nat.clog 2 raw.length) ≤
          3 * ((n + 1) ^ 3 * (3 * n + 3)) :=
        Nat.mul_le_mul_left 3 (Nat.mul_le_mul hraw_le_pow hlog_raw)
      have hdedup_le : sorted.length * 3 ≤ (n + 1) ^ 3 * 3 := by
        rw [hsort_len]; exact Nat.mul_le_mul_right 3 hraw_le_pow
      have hpoly3 : (n * (4 * n ^ 2 + 2) + 1) + (3 * ((n + 1) ^ 3 * (3 * n + 3)) + 2) +
          ((n + 1) ^ 3 * 3 + 2) ≤ 20 * (n + 1) ^ 4 := by
        have h1 : (n + 1) ^ 4 = n ^ 4 + 4 * n ^ 3 + 6 * n ^ 2 + 4 * n + 1 := by ring
        have h2 : (n + 1) ^ 3 * (3 * n + 3) =
            3 * n ^ 4 + 12 * n ^ 3 + 18 * n ^ 2 + 12 * n + 3 := by ring
        have h3 : (n + 1) ^ 3 = n ^ 3 + 3 * n ^ 2 + 3 * n + 1 := by ring
        have h4 : n * (4 * n ^ 2 + 2) = 4 * n ^ 3 + 2 * n := by ring
        omega
      change (singleCovOuterM pre.1 ci.intervals []).time +
          ((mergeSortCostM 3 runsLexLe raw).time +
          (dedupSortedM 3 (fun x y => decide (x = y)) sorted).time) ≤ 20 * (n + 1) ^ 4
      omega
    have ht4 : (algComputeOptM ci.pts ci.intervals pre.1 pre.2.1 pre.2.2.1 expList f).time ≤
        pre.1.length * (expList.length * (5 * n + 14) + 2) + 1 := by
      have h := algComputeOptM_time_le ci.pts ci.intervals pre.1 pre.2.1 pre.2.2.1 expList f
        (fun r hr => by
          have hl2 := (hexp_val r hr).2
          have hE : setOfRuns ci.pts r ∈ exposedParts ℐ := (hexp_ex _).mpr ⟨r, hr, rfl⟩
          obtain ⟨_, I, hI, P, hP, hI_not, hIP⟩ := mem_exposedParts_iff.mp hE
          rw [hci_len]
          by_cases hPemp : P = ∅
          · rw [hPemp, coveredArea_empty, Set.sdiff_empty] at hIP
            have hdec1 := hpre.setOfRuns_decomp (hexp_val r hr).1
            rw [← hIP] at hdec1
            have heq_l := isIntervalDecomposition_unique hdec1 (isIntervalDecomposition_singleton I)
            have hlen1 : r.length = 1 := by
              have := congrArg List.length heq_l; simpa using this
            have h1 : 1 ≤ n := Finset.one_le_card.mpr ⟨I, hI⟩
            omega
          · obtain ⟨J, hJ⟩ := Finset.nonempty_iff_ne_empty.mpr hPemp
            have hneJI : J ≠ I := fun heq => hI_not (heq ▸ hJ)
            have h2 : 2 ≤ n := by
              have hsub : ({I, J} : Finset RealInterval) ⊆ ℐ := by
                intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
                · exact hI
                · rw [Finset.mem_singleton.mp hx]; exact hP hJ
              have hc := Finset.card_le_card hsub
              rw [Finset.card_pair hneJI.symm] at hc
              exact hc
            omega)
      rw [hci_len] at h
      have hle : 5 * n + 10 ≤ 5 * n + 14 := by omega
      have hmul := Nat.mul_le_mul_left pre.1.length
        (Nat.add_le_add_right (Nat.mul_le_mul_left expList.length hle) 2)
      omega
    have ht4_le : pre.1.length * (expList.length * (5 * n + 14) + 2) + 1 ≤
        n ^ 2 * (n * (n ^ 2 + 1) * (5 * n + 14) + 2) + 1 := by
      refine Nat.add_le_add_right (Nat.mul_le_mul hcov_len ?_) 1
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hexp_len) 2
    have ht5 := sumTableComponentsM_time_le ci.pts.size
      (algComputeOptM ci.pts ci.intervals pre.1 pre.2.1 pre.2.2.1 expList f).ret pre.2.2.2
    have hexp1 : n ^ 2 * (n * (n ^ 2 + 1) * (5 * n + 14) + 2) =
        5 * n ^ 6 + 14 * n ^ 5 + 5 * n ^ 4 + 14 * n ^ 3 + 2 * n ^ 2 := by ring
    have hexp2 : (n + 1) ^ 6 =
        n ^ 6 + 6 * n ^ 5 + 15 * n ^ 4 + 20 * n ^ 3 + 15 * n ^ 2 + 6 * n + 1 := by ring
    have hexp3 : 20 * (n + 1) ^ 4 =
        20 * n ^ 4 + 80 * n ^ 3 + 120 * n ^ 2 + 80 * n + 20 := by ring
    have hexp4 : 5 * n * (n + 1) = 5 * n ^ 2 + 5 * n := by ring
    omega

/-- Corollary of **Theorem 4 (`thm:pairwise-intersecting`)**: any pairwise intersecting or
touching family `ℐ` is solved exactly in `O(n^6)` time for arbitrary `f : ℝ → ℝ`. -/
theorem solvePairwiseIntersectingM_correct_and_time {ℐ : Finset RealInterval}
    {L : List RealInterval} (hL_nd : L.Nodup) (hL_mem : ∀ I, I ∈ L ↔ I ∈ ℐ) (f : ℝ → ℝ)
    (hpair : ∀ I ∈ ℐ, ∀ J ∈ ℐ, I.intersectsOrTouches J) :
    (solveSingleIntervalCoveredM L f).ret = some (optCost f ℐ) ∧
    (solveSingleIntervalCoveredM L f).time ≤ 100 * (ℐ.card + 1) ^ 6 :=
  solveSingleIntervalCoveredM_correct_and_time hL_nd hL_mem f
    (allCoveredAreasInterval_of_pairwise_intersecting_or_touching hpair)

end Papers.arxiv_2604_24237
