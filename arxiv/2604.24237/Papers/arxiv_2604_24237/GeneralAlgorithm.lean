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
# Computing All Exposed Parts (Lemma 4) and the General `O(n^3 · 2^n)` Algorithm (Theorem 1)

This module formalizes Lemma 4 (`lem:compute-exposed`) and Theorem 1 (`thm:general-time`) from
Section 3 of Pawlowski and Froese (arXiv:2604.24237).

## Main definitions

* `Papers.arxiv_2604_24237.computeExposedPartsM`: iterative length-descending construction of
  all non-empty exposed parts `ℰ_ℐ` in `O(n^2 · 2^n)` time.
* `Papers.arxiv_2604_24237.solveGeneralM`: end-to-end `O(n^3 · 2^n)` solver for arbitrary cost
  functions `f`, combining coordinate compression, Lemma 3 preprocessing, Lemma 4 exposed-part
  enumeration, and Algorithm 1.

## Main results

* `card_exposedParts_le` (Lemma 4, `lem:compute-exposed`):
  `|ℰ_ℐ| ≤ 6 · 2^n - n^2 - 4n - 6` for `n ≥ 1` (and `|ℰ_ℐ| ≤ 6 · 2^n` for all `n`).
* `computeExposedPartsM_spec`, `computeExposedPartsM_time_le` (Lemma 4, `lem:compute-exposed`):
  exact enumeration of `ℰ_ℐ` in `O(n^2 · 2^n)` time.
* `solveGeneralM_ret`, `solveGeneralM_time_le` (Theorem 1, `thm:general-time`): exact computation
  of `opt(ℐ)` in `O(n^3 · 2^n)` time.
-/

public section

namespace Papers.arxiv_2604_24237

open Cslib.Algorithms.Lean (TimeM)

/-! ### Arithmetic helpers for the `6 · 2^k - k^2 - 4k - 6` recurrence -/

private theorem poly_le_six_two_pow (k : ℕ) (hk : 1 ≤ k) :
    k ^ 2 + 4 * k + 6 ≤ 6 * 2 ^ k := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => norm_num
    | succ k' =>
      have hk1 : 1 ≤ k' + 1 := by omega
      have hih := ih hk1
      have hpow : 6 * 2 ^ (k' + 2) = 2 * (6 * 2 ^ (k' + 1)) := by ring
      have hsq : (k' + 2) ^ 2 + 4 * (k' + 2) + 6 ≤ 2 * ((k' + 1) ^ 2 + 4 * (k' + 1) + 6) := by
        nlinarith
      change (k' + 2) ^ 2 + 4 * (k' + 2) + 6 ≤ 6 * 2 ^ (k' + 2)
      omega

private theorem sq_succ_le_two_pow_add (k : ℕ) : (k + 1) ^ 2 ≤ 2 * 2 ^ k + 1 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    cases k with
    | zero => norm_num
    | succ k1 =>
      cases k1 with
      | zero => norm_num
      | succ k2 =>
        cases k2 with
        | zero => norm_num
        | succ k3 =>
          have hpow : 2 * 2 ^ (k3 + 4) = 2 * (2 * 2 ^ (k3 + 3)) := by ring
          have hsq : (k3 + 5) ^ 2 + 1 ≤ 2 * (k3 + 4) ^ 2 := by
            have h1 : (k3 + 5) ^ 2 = k3 * k3 + 10 * k3 + 25 := by ring
            have h2 : (k3 + 4) ^ 2 = k3 * k3 + 8 * k3 + 16 := by ring
            omega
          change (k3 + 4) ^ 2 ≤ 2 * 2 ^ (k3 + 3) + 1 at ih
          change (k3 + 5) ^ 2 ≤ 2 * 2 ^ (k3 + 4) + 1
          omega

private theorem exposed_bound_step (k : ℕ) (hk : 1 ≤ k) :
    2 * (6 * 2 ^ k - k ^ 2 - 4 * k - 6) + (k + 1) ^ 2 =
      6 * 2 ^ (k + 1) - (k + 1) ^ 2 - 4 * (k + 1) - 6 := by
  have h1 := poly_le_six_two_pow k hk
  have h2 := poly_le_six_two_pow (k + 1) (by omega)
  have hpow : 6 * 2 ^ (k + 1) = 2 * (6 * 2 ^ k) := by ring
  have hsq : (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := by ring
  omega

private theorem clog_le_add_four {x k : ℕ} (hx : x ≤ 16 * 2 ^ k) :
    Nat.clog 2 x ≤ k + 4 := by
  have h16 : 16 * 2 ^ k = 2 ^ (k + 4) := by ring
  rw [h16] at hx
  exact (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).mpr hx

private theorem clog_two_mul_le (n : ℕ) : Nat.clog 2 (2 * n) ≤ n + 1 := by
  refine (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).mpr ?_
  induction n with
  | zero => simp
  | succ k ih =>
    have hpow : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by ring
    have hpos : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
    omega

/-! ### Subroutines for iterative construction of `ℰ_ℐ` -/

/-- Comparator sorting compressed intervals in descending order of real length. -/
@[expose] noncomputable def leLenDesc (pts : Array ℝ) (I J : CompressedInterval) : Bool :=
  decide (pts.getD J.r 0 - pts.getD J.l 0 ≤ pts.getD I.r 0 - pts.getD I.l 0)

private theorem leLenDesc_total (pts : Array ℝ) (I J : CompressedInterval) :
    leLenDesc pts I J = true ∨ leLenDesc pts J I = true := by
  unfold leLenDesc
  rcases le_total (pts.getD J.r 0 - pts.getD J.l 0) (pts.getD I.r 0 - pts.getD I.l 0) with h | h
  · exact Or.inl (decide_eq_true h)
  · exact Or.inr (decide_eq_true h)

private theorem leLenDesc_trans (pts : Array ℝ) (I J K : CompressedInterval)
    (h1 : leLenDesc pts I J = true) (h2 : leLenDesc pts J K = true) :
    leLenDesc pts I K = true := by
  unfold leLenDesc at h1 h2 ⊢
  exact decide_eq_true (le_trans (of_decide_eq_true h2) (of_decide_eq_true h1))

/-- Given `expList` for `ℐ_k`, keep every `E ∈ expList` and also prepend `E \ [a, b)` whenever
non-empty, accumulating onto `acc`. -/
@[expose] def extendExistingM (a b : ℕ) :
    List (List (ℕ × ℕ)) → List (List (ℕ × ℕ)) → TimeM ℕ (List (List (ℕ × ℕ)))
  | [], acc => do
    TimeM.tick 1
    return acc
  | runs :: rest, acc => do
    let sub ← subtractIntervalFromRunsM a b runs
    TimeM.tick 1
    let acc' := if sub.isEmpty then runs :: acc else sub :: runs :: acc
    extendExistingM a b rest acc'

private theorem extendExistingM_time_le (a b k : ℕ)
    (es acc : List (List (ℕ × ℕ))) (hlen : ∀ r ∈ es, r.length ≤ k) :
    (extendExistingM a b es acc).time ≤ es.length * (k + 2) + 1 := by
  induction es generalizing acc with
  | nil => simp [extendExistingM]
  | cons runs rest ih =>
    unfold extendExistingM
    simp only [TimeM.time_bind, TimeM.time_tick, subtractIntervalFromRunsM_time, List.length_cons]
    have hl := hlen runs List.mem_cons_self
    set sub := (subtractIntervalFromRunsM a b runs).ret
    have hih := ih (if sub.isEmpty then runs :: acc else sub :: runs :: acc)
      (fun r hr => hlen r (List.mem_cons_of_mem _ hr))
    have hmul : (rest.length + 1) * (k + 2) = rest.length * (k + 2) + (k + 2) := Nat.succ_mul _ _
    omega

private theorem extendExistingM_spec (a b : ℕ) (es acc : List (List (ℕ × ℕ))) :
    let out := (extendExistingM a b es acc).ret
    out.length ≤ 2 * es.length + acc.length ∧
    (∀ x, x ∈ out ↔ x ∈ acc ∨ x ∈ es ∨
      ∃ runs ∈ es, x = (subtractIntervalFromRunsM a b runs).ret ∧ x ≠ []) := by
  induction es generalizing acc with
  | nil => simp [extendExistingM]
  | cons runs rest ih =>
    unfold extendExistingM
    simp only [TimeM.ret_bind, List.length_cons]
    set sub := (subtractIntervalFromRunsM a b runs).ret
    set acc' := if sub.isEmpty then runs :: acc else sub :: runs :: acc
    obtain ⟨hlen, hmem⟩ := ih acc'
    have hacc'_len : acc'.length ≤ acc.length + 2 := by
      dsimp only [acc']; split_ifs <;> simp
    refine ⟨by omega, fun x => ?_⟩
    rw [hmem x]
    have hacc'_mem : x ∈ acc' ↔ x ∈ acc ∨ x = runs ∨ (x = sub ∧ x ≠ []) := by
      dsimp only [acc']
      by_cases hemp : sub = []
      · simp [hemp]; tauto
      · have hne : sub.isEmpty = false := by
          cases hsub : sub with
          | nil => exact absurd hsub hemp
          | cons _ _ => rfl
        simp only [hne, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
        constructor
        · rintro (rfl | rfl | h)
          · exact Or.inr (Or.inr ⟨rfl, hemp⟩)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl h
        · rintro (h | rfl | ⟨rfl, _⟩)
          · exact Or.inr (Or.inr h)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
    rw [hacc'_mem]
    simp only [List.mem_cons, exists_eq_or_imp]
    tauto

/-- Inner loop adding `[(s, t)]` for each `t ∈ ends` with `a ≤ s < t ≤ b`. -/
@[expose] def ownPairsInnerM (a b s : ℕ) :
    List ℕ → List (List (ℕ × ℕ)) → TimeM ℕ (List (List (ℕ × ℕ)))
  | [], acc => do
    TimeM.tick 1
    return acc
  | t :: rest, acc => do
    TimeM.tick 1
    let acc' := if a ≤ s ∧ s < t ∧ t ≤ b then [(s, t)] :: acc else acc
    ownPairsInnerM a b s rest acc'

/-- Outer loop over candidate starts `starts` and candidate ends `ends` for `I_{k+1} = [a, b)`. -/
@[expose] def ownPairsOuterM (a b : ℕ) (ends : List ℕ) :
    List ℕ → List (List (ℕ × ℕ)) → TimeM ℕ (List (List (ℕ × ℕ)))
  | [], acc => do
    TimeM.tick 1
    return acc
  | s :: rest, acc => do
    let acc' ← ownPairsInnerM a b s ends acc
    ownPairsOuterM a b ends rest acc'

private theorem ownPairsInnerM_time (a b s : ℕ) (ends : List ℕ) (acc : List (List (ℕ × ℕ))) :
    (ownPairsInnerM a b s ends acc).time = ends.length + 1 := by
  induction ends generalizing acc with
  | nil => simp [ownPairsInnerM]
  | cons t rest ih =>
    unfold ownPairsInnerM
    simp only [TimeM.time_bind, TimeM.time_tick, ih, List.length_cons]
    omega

private theorem ownPairsOuterM_time (a b : ℕ) (ends starts : List ℕ) (acc : List (List (ℕ × ℕ))) :
    (ownPairsOuterM a b ends starts acc).time = starts.length * (ends.length + 1) + 1 := by
  induction starts generalizing acc with
  | nil => simp [ownPairsOuterM]
  | cons s rest ih =>
    unfold ownPairsOuterM
    simp only [TimeM.time_bind, ownPairsInnerM_time, ih, List.length_cons]
    have hmul : (rest.length + 1) * (ends.length + 1) =
        rest.length * (ends.length + 1) + (ends.length + 1) := Nat.succ_mul _ _
    omega

private theorem ownPairsInnerM_spec (a b s : ℕ) (ends : List ℕ) (acc : List (List (ℕ × ℕ))) :
    let out := (ownPairsInnerM a b s ends acc).ret
    out.length ≤ ends.length + acc.length ∧
    (∀ x, x ∈ out ↔ x ∈ acc ∨ ∃ t ∈ ends, a ≤ s ∧ s < t ∧ t ≤ b ∧ x = [(s, t)]) := by
  induction ends generalizing acc with
  | nil => simp [ownPairsInnerM]
  | cons t rest ih =>
    unfold ownPairsInnerM
    simp only [TimeM.ret_bind, List.length_cons]
    set acc' := if a ≤ s ∧ s < t ∧ t ≤ b then [(s, t)] :: acc else acc
    obtain ⟨hlen, hmem⟩ := ih acc'
    have hacc'_len : acc'.length ≤ acc.length + 1 := by
      dsimp only [acc']; split_ifs <;> simp
    refine ⟨by omega, fun x => ?_⟩
    rw [hmem x]
    have hacc'_mem : x ∈ acc' ↔ x ∈ acc ∨ (a ≤ s ∧ s < t ∧ t ≤ b ∧ x = [(s, t)]) := by
      dsimp only [acc']
      by_cases hc : a ≤ s ∧ s < t ∧ t ≤ b
      · simp [hc, or_comm]
      · simp only [hc, ↓reduceIte]
        constructor
        · exact Or.inl
        · rintro (h | ⟨h1, h2, h3, _⟩)
          · exact h
          · exact absurd ⟨h1, h2, h3⟩ hc
    rw [hacc'_mem]
    simp only [List.mem_cons, exists_eq_or_imp]
    tauto

private theorem ownPairsOuterM_spec (a b : ℕ) (ends starts : List ℕ) (acc : List (List (ℕ × ℕ))) :
    let out := (ownPairsOuterM a b ends starts acc).ret
    out.length ≤ starts.length * ends.length + acc.length ∧
    (∀ x, x ∈ out ↔ x ∈ acc ∨
      ∃ s ∈ starts, ∃ t ∈ ends, a ≤ s ∧ s < t ∧ t ≤ b ∧ x = [(s, t)]) := by
  induction starts generalizing acc with
  | nil => simp [ownPairsOuterM]
  | cons s rest ih =>
    unfold ownPairsOuterM
    simp only [TimeM.ret_bind, List.length_cons]
    obtain ⟨hlen1, hmem1⟩ := ownPairsInnerM_spec a b s ends acc
    obtain ⟨hlen2, hmem2⟩ := ih (ownPairsInnerM a b s ends acc).ret
    have hmul : (rest.length + 1) * ends.length = rest.length * ends.length + ends.length :=
      Nat.succ_mul _ _
    refine ⟨by omega, fun x => ?_⟩
    rw [hmem2 x, hmem1 x]
    simp only [List.mem_cons, exists_eq_or_imp]
    exact or_assoc

/-- Collect `c.r` (or `c.l`) from `prevInts` in `O(k)` time. -/
@[expose] def mapEndsM : List CompressedInterval → TimeM ℕ (List ℕ)
  | [] => do TimeM.tick 1; return []
  | c :: rest => do TimeM.tick 1; return c.r :: (← mapEndsM rest)

/-- Collect `c.l` from `prevInts` in `O(k)` time. -/
@[expose] def mapStartsM : List CompressedInterval → TimeM ℕ (List ℕ)
  | [] => do TimeM.tick 1; return []
  | c :: rest => do TimeM.tick 1; return c.l :: (← mapStartsM rest)

private theorem mapEndsM_time (L : List CompressedInterval) :
    (mapEndsM L).time = L.length + 1 := by
  induction L with
  | nil => simp [mapEndsM]
  | cons _ _ ih => simp only [mapEndsM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, ih,
      List.length_cons]; omega

private theorem mapStartsM_time (L : List CompressedInterval) :
    (mapStartsM L).time = L.length + 1 := by
  induction L with
  | nil => simp [mapStartsM]
  | cons _ _ ih => simp only [mapStartsM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, ih,
      List.length_cons]; omega

private theorem mapEndsM_ret (L : List CompressedInterval) :
    (mapEndsM L).ret = L.map (·.r) := by
  induction L with
  | nil => simp [mapEndsM]
  | cons _ _ ih => simp [mapEndsM, ih]

private theorem mapStartsM_ret (L : List CompressedInterval) :
    (mapStartsM L).ret = L.map (·.l) := by
  induction L with
  | nil => simp [mapStartsM]
  | cons _ _ ih => simp [mapStartsM, ih]

/-- Single step `k → k + 1` of Lemma 4's iterative exposed-part construction. -/
@[expose] def extendExposedStepM (k : ℕ) (prevInts : List CompressedInterval)
    (cI : CompressedInterval) (expList : List (List (ℕ × ℕ))) :
    TimeM ℕ (List (List (ℕ × ℕ))) := do
  let cand1 ← extendExistingM cI.l cI.r expList []
  let prevR ← mapEndsM prevInts
  let prevL ← mapStartsM prevInts
  let cand2 ← ownPairsOuterM cI.l cI.r (cI.r :: prevL) (cI.l :: prevR) cand1
  let sorted ← mergeSortCostM (k + 2) runsLexLe cand2
  dedupSortedM (k + 2) (fun x y => decide (x = y)) sorted

/-- Main loop of Lemma 4 over intervals sorted in descending order of length. -/
@[expose] def computeExposedLoopM (k : ℕ) (prevInts : List CompressedInterval)
    (expList : List (List (ℕ × ℕ))) :
    List CompressedInterval → TimeM ℕ (List (List (ℕ × ℕ)))
  | [] => do
    TimeM.tick 1
    return expList
  | cI :: rest => do
    let exp' ← extendExposedStepM k prevInts cI expList
    computeExposedLoopM (k + 1) (cI :: prevInts) exp' rest

/-- **Lemma 4 (`lem:compute-exposed`)**: Compute the exact deduplicated list of all non-empty
exposed parts `ℰ_ℐ` in `O(n^2 · 2^n)` time. -/
@[expose] noncomputable def computeExposedPartsM (ci : CompressedInstance) :
    TimeM ℕ (List (List (ℕ × ℕ))) := do
  let sortedInts ← mergeSortCostM 1 (leLenDesc ci.pts) ci.intervals
  computeExposedLoopM 0 [] [] sortedInts

/-! ### Correctness and exact `O(n^2 · 2^n)` running time of Lemma 4 -/

private theorem setOfRuns_eq_setOfMask {pts : Array ℝ} (hsorted : pts.toList.Pairwise (· < ·))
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

private theorem setOfRuns_inj_of_valid {pts : Array ℝ} (hsorted : pts.toList.Pairwise (· < ·))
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

private theorem setOfRuns_subtract {pts : Array ℝ} (hsorted : pts.toList.Pairwise (· < ·))
    {a b : ℕ} (hab : a < b) (hb : b < pts.size)
    {runs : List (ℕ × ℕ)} (hpw : runs.Pairwise (fun p q => p.2 < q.1))
    (hbd : ∀ q ∈ runs, q.1 < q.2 ∧ q.2 < pts.size) :
    let g : EndpointGrid := ⟨pts.toList, hsorted⟩
    setOfRuns pts (subtractIntervalFromRunsM a b runs).ret =
      setOfRuns pts runs \ (g.intervalOfIdx a b hab hb).toSet := by
  let g : EndpointGrid := ⟨pts.toList, hsorted⟩
  obtain ⟨_, hbd_out, _, hiff⟩ := subtractIntervalFromRunsM_spec hab hb runs hpw hbd
  rw [setOfRuns_eq_setOfMask hsorted hbd_out, setOfRuns_eq_setOfMask hsorted hbd]
  dsimp only
  change g.setOfMask _ = g.setOfMask _ \ (g.intervalOfIdx a b hab hb).toSet
  rw [← g.setOfMask_maskOfIdx hab hb, ← g.setOfMask_sdiff]
  congr 1; ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, g.mem_maskOfIdx]
  exact hiff k.val

private theorem setOfRuns_singleton {pts : Array ℝ} (hsorted : pts.toList.Pairwise (· < ·))
    {a b : ℕ} (hab : a < b) (hb : b < pts.size) :
    let g : EndpointGrid := ⟨pts.toList, hsorted⟩
    setOfRuns pts [(a, b)] = (g.intervalOfIdx a b hab hb).toSet := by
  let g : EndpointGrid := ⟨pts.toList, hsorted⟩
  ext x
  rw [mem_setOfRuns]
  simp only [List.mem_singleton, exists_eq_left]
  rw [array_getD_eq_getElem pts (lt_trans hab hb), array_getD_eq_getElem pts hb]
  rfl

private theorem sdiff_coveredArea_insert [DecidableEq RealInterval]
    (J I : RealInterval) (P : Finset RealInterval) :
    J.toSet \ coveredArea (insert I P) = (J.toSet \ coveredArea P) \ I.toSet := by
  ext x
  simp only [Set.mem_sdiff, mem_coveredArea, Finset.mem_insert, exists_eq_or_imp, not_or]
  tauto

private noncomputable def setOfCompressedList (pts : Array ℝ)
    (hpts_sorted : pts.toList.Pairwise (· < ·)) (L : List CompressedInterval) :
    Finset RealInterval := by
  classical
  let g : EndpointGrid := ⟨pts.toList, hpts_sorted⟩
  exact (L.attach.map fun c =>
    if h : c.1.r < pts.size then g.intervalOfIdx c.1.l c.1.r c.1.lt h
    else ⟨0, 1, by norm_num⟩).toFinset

private theorem mem_setOfCompressedList {pts : Array ℝ}
    (hpts_sorted : pts.toList.Pairwise (· < ·)) {L : List CompressedInterval}
    (hL : ∀ c ∈ L, c.r < pts.size) (I : RealInterval) :
    I ∈ setOfCompressedList pts hpts_sorted L ↔
      ∃ c ∈ L, ∃ hr : c.r < pts.size,
        I.startPt = pts[c.l]'(lt_trans c.lt hr) ∧ I.endPt = pts[c.r]'hr := by
  classical
  unfold setOfCompressedList
  simp only [List.mem_toFinset, List.mem_map, List.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨c, hc, hEq⟩
    have hr := hL c hc
    simp only [hr, ↓reduceDIte] at hEq
    exact ⟨c, hc, hr, congrArg RealInterval.startPt hEq.symm, congrArg RealInterval.endPt hEq.symm⟩
  · rintro ⟨c, hc, hr, hs, he⟩
    refine ⟨c, hc, ?_⟩
    simp only [hr, ↓reduceDIte]
    exact RealInterval.ext hs.symm he.symm

private def ExposedLoopInv (pts : Array ℝ) (hpts_sorted : pts.toList.Pairwise (· < ·))
    (k : ℕ) (prev : List CompressedInterval) (expList : List (List (ℕ × ℕ))) : Prop :=
  prev.length = k ∧
  prev.Nodup ∧
  (∀ c ∈ prev, c.r < pts.size) ∧
  expList.Nodup ∧
  (∀ runs ∈ expList, IsValidCompressedRuns pts.size runs ∧ runs.length ≤ k) ∧
  (∀ E : Set ℝ, E ∈ exposedParts (setOfCompressedList pts hpts_sorted prev) ↔
    ∃ runs ∈ expList, setOfRuns pts runs = E) ∧
  (1 ≤ k → expList.length ≤ 6 * 2 ^ k - k ^ 2 - 4 * k - 6) ∧
  expList.length ≤ 6 * 2 ^ k

private theorem extendExposedStepM_spec_and_time {pts : Array ℝ}
    (hpts_sorted : pts.toList.Pairwise (· < ·))
    {k : ℕ} {prev : List CompressedInterval} {cI : CompressedInterval}
    {expList : List (List (ℕ × ℕ))}
    (hInv : ExposedLoopInv pts hpts_sorted k prev expList)
    (hcIr : cI.r < pts.size) (hcI_not : cI ∉ prev)
    (hlen_prev : ∀ J ∈ prev, leLenDesc pts J cI = true) :
    let exp' := (extendExposedStepM k prev cI expList).ret
    ExposedLoopInv pts hpts_sorted (k + 1) (cI :: prev) exp' ∧
    (extendExposedStepM k prev cI expList).time ≤ 30 * (k + 4) ^ 2 * 2 ^ k := by
  classical
  let g : EndpointGrid := ⟨pts.toList, hpts_sorted⟩
  let setOfList := setOfCompressedList pts hpts_sorted
  have hmem_setOfList : ∀ (L : List CompressedInterval), (∀ c ∈ L, c.r < pts.size) →
      ∀ I : RealInterval, I ∈ setOfList L ↔
        ∃ c ∈ L, ∃ hr : c.r < pts.size,
          I.startPt = pts[c.l]'(lt_trans c.lt hr) ∧ I.endPt = pts[c.r]'hr :=
    fun _ hL I => mem_setOfCompressedList hpts_sorted hL I
  obtain ⟨hpk, hp_nd, hp_bd, he_nd, he_val, he_ex, he_tight, he_le⟩ := hInv
  set cand1 := (extendExistingM cI.l cI.r expList []).ret
  set prevR := (mapEndsM prev).ret
  set prevL := (mapStartsM prev).ret
  set cand2 := (ownPairsOuterM cI.l cI.r (cI.r :: prevL) (cI.l :: prevR) cand1).ret
  set sorted := (mergeSortCostM (k + 2) runsLexLe cand2).ret
  set dedup := (dedupSortedM (k + 2) (fun x y => decide (x = y)) sorted).ret
  have hprevR : prevR = prev.map (·.r) := mapEndsM_ret prev
  have hprevL : prevL = prev.map (·.l) := mapStartsM_ret prev
  obtain ⟨hc1_len, hc1_mem⟩ := extendExistingM_spec cI.l cI.r expList []
  obtain ⟨hc2_len, hc2_mem⟩ := ownPairsOuterM_spec cI.l cI.r (cI.r :: prevL) (cI.l :: prevR) cand1
  have hsort_perm : sorted.Perm cand2 := mergeSortCostM_perm (k + 2) runsLexLe cand2
  have hsort_pw : sorted.Pairwise (fun a b => runsLexLe a b = true) :=
    mergeSortCostM_pairwise (k + 2) runsLexLe runsLexLe_total
      (fun _ _ _ => runsLexLe_trans) cand2
  obtain ⟨_, hdd_nd, hdd_mem⟩ := dedupSortedM_spec (k + 2)
    (r := fun a b => runsLexLe a b = true) (fun _ _ => runsLexLe_antisymm) hsort_pw
  have hmem_dedup : ∀ x, x ∈ dedup ↔ x ∈ cand2 := fun x =>
    (hdd_mem x).trans hsort_perm.mem_iff
  have hcand2_len_bound : cand2.length ≤ 2 * expList.length + (k + 1) ^ 2 := by
    have hl1 : (cI.l :: prevR).length = k + 1 := by simp [hprevR, hpk]
    have hl2 : (cI.r :: prevL).length = k + 1 := by simp [hprevL, hpk]
    rw [hl1, hl2] at hc2_len
    simp only [List.length_nil, Nat.add_zero] at hc1_len
    change cand1.length ≤ 2 * expList.length at hc1_len
    change cand2.length ≤ (k + 1) * (k + 1) + cand1.length at hc2_len
    have hsq : (k + 1) * (k + 1) = (k + 1) ^ 2 := by ring
    omega
  have hcand2_le_15 : cand2.length ≤ 15 * 2 ^ k := by
    have hsq := sq_succ_le_two_pow_add k
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega
  have htime : (extendExposedStepM k prev cI expList).time ≤ 30 * (k + 4) ^ 2 * 2 ^ k := by
    unfold extendExposedStepM
    simp only [TimeM.time_bind]
    set P := 2 ^ k
    change (extendExistingM cI.l cI.r expList []).time + ((mapEndsM prev).time +
        ((mapStartsM prev).time +
        ((ownPairsOuterM cI.l cI.r (cI.r :: prevL) (cI.l :: prevR) cand1).time +
        ((mergeSortCostM (k + 2) runsLexLe cand2).time +
        (dedupSortedM (k + 2) (fun x y => decide (x = y)) sorted).time)))) ≤
      30 * (k + 4) ^ 2 * P
    have ht1 := extendExistingM_time_le cI.l cI.r k expList [] (fun r hr => (he_val r hr).2)
    have ht2 := mapEndsM_time prev
    have ht3 := mapStartsM_time prev
    have ht4 := ownPairsOuterM_time cI.l cI.r (cI.r :: prevL) (cI.l :: prevR) cand1
    have ht5 := mergeSortCostM_time_le (k + 2) runsLexLe cand2
    have ht6 := dedupSortedM_time_le (k + 2) (fun x y => decide (x = y)) sorted
    have hsort_len : sorted.length = cand2.length := hsort_perm.length_eq
    have hlog : Nat.clog 2 cand2.length ≤ k + 4 := clog_le_add_four (by omega)
    have hmul5 : (k + 2) * (cand2.length * Nat.clog 2 cand2.length) ≤
        (k + 2) * (15 * P * (k + 4)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul hcand2_le_15 hlog)
    have hmul6 : sorted.length * (k + 2) ≤ 15 * P * (k + 2) := by
      rw [hsort_len]; exact Nat.mul_le_mul_right _ hcand2_le_15
    have hmul1 : expList.length * (k + 2) ≤ 6 * P * (k + 2) :=
      Nat.mul_le_mul_right _ he_le
    have hl1 : (cI.l :: prevR).length = k + 1 := by simp [hprevR, hpk]
    have hl2 : (cI.r :: prevL).length = k + 1 := by simp [hprevL, hpk]
    rw [hl1, hl2] at ht4
    change (ownPairsOuterM cI.l cI.r (cI.r :: prevL) (cI.l :: prevR) cand1).time =
      (k + 1) * (k + 2) + 1 at ht4
    rw [hpk] at ht2 ht3
    have hpow : 1 ≤ P := Nat.one_le_two_pow
    have hcand2_le_P : cand2.length ≤ 15 * P := hcand2_le_15
    have he_le_P : expList.length ≤ 6 * P := he_le
    have ha1 : (k + 2) * (15 * (k + 4)) + 15 * (k + 2) + 6 * (k + 2) + 21 ≤
        26 * (k + 4) ^ 2 := by nlinarith
    have ha2 : 2 * (k + 1) + (k + 1) * (k + 2) + 7 ≤ 4 * (k + 4) ^ 2 := by nlinarith
    have hb1 := Nat.mul_le_mul_right P ha1
    have hb2 : 2 * (k + 1) + (k + 1) * (k + 2) + 7 ≤ 4 * (k + 4) ^ 2 * P := by
      calc 2 * (k + 1) + (k + 1) * (k + 2) + 7 ≤ 4 * (k + 4) ^ 2 * 1 := by omega
        _ ≤ 4 * (k + 4) ^ 2 * P := Nat.mul_le_mul_left _ hpow
    have hcomb : (k + 2) * (15 * P * (k + 4)) + 15 * P * (k + 2) + 6 * P * (k + 2) +
        21 * P = ((k + 2) * (15 * (k + 4)) + 15 * (k + 2) + 6 * (k + 2) + 21) * P := by ring
    have htot : 26 * (k + 4) ^ 2 * P + 4 * (k + 4) ^ 2 * P = 30 * (k + 4) ^ 2 * P := by ring
    omega
  -- Validity of all entries in `dedup`
  have hdd_valid : ∀ runs ∈ dedup, IsValidCompressedRuns pts.size runs ∧ runs.length ≤ k + 1 := by
    intro runs hruns
    rw [hmem_dedup, hc2_mem, hc1_mem] at hruns
    rcases hruns with (hnil | hr_old | ⟨r0, hr0, rfl, hne⟩) | ⟨s, hs, t, ht, h1, h2, h3, rfl⟩
    · exact absurd hnil List.not_mem_nil
    · obtain ⟨hv0, hl0⟩ := he_val runs hr_old
      exact ⟨hv0, by omega⟩
    · obtain ⟨hv0, hl0⟩ := he_val r0 hr0
      have hv0' := isValidCompressedRuns_iff.mp hv0
      obtain ⟨hpw_s, hbd_s, hlen_s, _⟩ :=
        subtractIntervalFromRunsM_spec cI.lt hcIr r0 hv0'.2.1 hv0'.2.2
      exact ⟨isValidCompressedRuns_iff.mpr ⟨hne, hpw_s, hbd_s⟩, by omega⟩
    · refine ⟨isValidCompressedRuns_iff.mpr ⟨List.cons_ne_nil _ _, List.pairwise_singleton _ _,
        fun q hq => ?_⟩, by simp⟩
      rw [List.mem_singleton.mp hq]
      exact ⟨h2, lt_of_le_of_lt h3 hcIr⟩
  -- Exactness: `E ∈ exposedParts (setOfList (cI :: prev)) ↔ ∃ runs ∈ dedup, setOfRuns pts runs = E`
  set I_real : RealInterval := g.intervalOfIdx cI.l cI.r cI.lt hcIr
  have hI_not_prev : I_real ∉ setOfList prev := by
    intro hmem_p
    obtain ⟨c, hc, hcr, hs, he⟩ := (hmem_setOfList prev hp_bd I_real).mp hmem_p
    have hceq : c = cI := CompressedInterval.ext
      (g.getElem_inj (lt_trans c.lt hcr) (lt_trans cI.lt hcIr) hs.symm)
      (g.getElem_inj hcr hcIr he.symm)
    exact hcI_not (hceq ▸ hc)
  have hset_cons : setOfList (cI :: prev) = insert I_real (setOfList prev) := by
    ext J
    rw [hmem_setOfList (cI :: prev) (fun c hc => by
        rcases List.mem_cons.mp hc with rfl | hc'
        · exact hcIr
        · exact hp_bd c hc'),
      Finset.mem_insert, hmem_setOfList prev hp_bd]
    simp only [List.mem_cons, exists_eq_or_imp]
    constructor
    · rintro (⟨hr, hs, he⟩ | h)
      · exact Or.inl (RealInterval.ext hs he)
      · exact Or.inr h
    · rintro (rfl | h)
      · exact Or.inl ⟨hcIr, rfl, rfl⟩
      · exact Or.inr h
  -- Helper: length comparison for `J ∈ prev`
  have hlen_ge : ∀ c ∈ prev, ∀ (hcr : c.r < pts.size),
      (g.intervalOfIdx cI.l cI.r cI.lt hcIr).length ≤
        (g.intervalOfIdx c.l c.r c.lt hcr).length := by
    intro c hc hcr
    have hle := of_decide_eq_true (hlen_prev c hc)
    rw [array_getD_eq_getElem pts hcIr, array_getD_eq_getElem pts (lt_trans cI.lt hcIr),
      array_getD_eq_getElem pts hcr, array_getD_eq_getElem pts (lt_trans c.lt hcr)] at hle
    exact hle
  have hdd_exact : ∀ E : Set ℝ, E ∈ exposedParts (setOfList (cI :: prev)) ↔
      ∃ runs ∈ dedup, setOfRuns pts runs = E := by
    intro E
    constructor
    · intro hE
      obtain ⟨hEne, J, hJ_mem, P, hP_sub, hJ_not_P, hE_eq⟩ := mem_exposedParts_iff.mp hE
      rw [hset_cons, Finset.mem_insert] at hJ_mem
      rcases hJ_mem with rfl | hJ_prev
      · -- `E = I_real \ coveredArea P` where `P ⊆ setOfList prev`
        have hP_prev : P ⊆ setOfList prev := by
          intro K hK
          have hK' := hP_sub hK
          rw [hset_cons, Finset.mem_insert] at hK'
          exact hK'.resolve_left (fun heq => hJ_not_P (heq ▸ hK))
        -- Every `K ∈ P` has `|K| ≥ |I_real|` and `K ≠ I_real`, so no `K ∈ P` lies in `I_real`
        -- Show `E = [pts[s], pts[t])` with `s ∈ cI.l :: prevR` and `t ∈ cI.r :: prevL`
        -- Use `Set` endpoints via masks on `g`:
        have hK_no_inner : ∀ K ∈ P, K.startPt < I_real.startPt ∨ I_real.endPt < K.endPt := by
          intro K hK
          obtain ⟨cK, hcK, hcKr, hKs, hKe⟩ := (hmem_setOfList prev hp_bd K).mp (hP_prev hK)
          have hK_eq : K = g.intervalOfIdx cK.l cK.r cK.lt hcKr :=
            RealInterval.ext hKs hKe
          have hlen := hlen_ge cK hcK hcKr
          rw [← hK_eq] at hlen
          by_contra hnot; push Not at hnot
          have heq_len : K.length = I_real.length := by
            rw [RealInterval.length_eq, RealInterval.length_eq] at hlen ⊢; linarith [hnot.1, hnot.2]
          have hK_eq_I : K = I_real := RealInterval.ext
            (by rw [RealInterval.length_eq, RealInterval.length_eq] at heq_len
                linarith [hnot.1, hnot.2])
            (by rw [RealInterval.length_eq, RealInterval.length_eq] at heq_len
                linarith [hnot.1, hnot.2])
          exact hJ_not_P (hK_eq_I ▸ hK)
        -- Left-clippers: `K ∈ P` with `K.startPt < I_real.startPt < K.endPt < I_real.endPt`
        -- Right-clippers: `K ∈ P` with `I_real.startPt < K.startPt < I_real.endPt < K.endPt`
        -- Neither can cover all of `I_real` since `E.Nonempty`
        let leftSet : Finset ℕ := insert cI.l ((prev.filter fun c =>
          ∃ hc : c.r < pts.size, g.intervalOfIdx c.l c.r c.lt hc ∈ P ∧
            c.l < cI.l ∧ cI.l < c.r ∧ c.r < cI.r).map (·.r)).toFinset
        let rightSet : Finset ℕ := insert cI.r ((prev.filter fun c =>
          ∃ hc : c.r < pts.size, g.intervalOfIdx c.l c.r c.lt hc ∈ P ∧
            cI.l < c.l ∧ c.l < cI.r ∧ cI.r < c.r).map (·.l)).toFinset
        set s := leftSet.max' (Finset.insert_nonempty _ _) with hs_def
        set t := rightSet.min' (Finset.insert_nonempty _ _) with ht_def
        have hs_mem : s ∈ cI.l :: prevR := by
          have hsm := Finset.max'_mem leftSet (Finset.insert_nonempty _ _)
          rw [← hs_def] at hsm
          simp only [leftSet, Finset.mem_insert, List.mem_toFinset, List.mem_map,
            List.mem_filter] at hsm
          rcases hsm with h | ⟨c, ⟨hc, _⟩, h⟩
          · rw [h]; exact List.mem_cons_self
          · rw [← h]; exact List.mem_cons_of_mem _ (hprevR ▸ List.mem_map_of_mem hc)
        have ht_mem : t ∈ cI.r :: prevL := by
          have htm := Finset.min'_mem rightSet (Finset.insert_nonempty _ _)
          rw [← ht_def] at htm
          simp only [rightSet, Finset.mem_insert, List.mem_toFinset, List.mem_map,
            List.mem_filter] at htm
          rcases htm with h | ⟨c, ⟨hc, _⟩, h⟩
          · rw [h]; exact List.mem_cons_self
          · rw [← h]; exact List.mem_cons_of_mem _ (hprevL ▸ List.mem_map_of_mem hc)
        have hs_ge : cI.l ≤ s := Finset.le_max' leftSet cI.l (Finset.mem_insert_self _ _)
        have ht_le : t ≤ cI.r := Finset.min'_le rightSet cI.r (Finset.mem_insert_self _ _)
        have hs_lt_r : s < pts.size := by
          have hsm := Finset.max'_mem leftSet (Finset.insert_nonempty _ _)
          rw [← hs_def] at hsm
          simp only [leftSet, Finset.mem_insert, List.mem_toFinset, List.mem_map,
            List.mem_filter] at hsm
          rcases hsm with h | ⟨c, ⟨hc, _⟩, h⟩
          · rw [h]; exact lt_trans cI.lt hcIr
          · rw [← h]; exact hp_bd c hc
        have ht_lt_r : t < pts.size := lt_of_le_of_lt ht_le hcIr
        -- Show `E = Set.Ico pts[s] pts[t]`
        have hE_ico : E = Set.Ico (pts[s]'hs_lt_r) (pts[t]'ht_lt_r) := by
          ext x
          rw [← hE_eq, Set.mem_sdiff, mem_coveredArea, Set.mem_Ico]
          constructor
          · rintro ⟨hxI, hnotP⟩
            constructor
            · have hsm := Finset.max'_mem leftSet (Finset.insert_nonempty _ _)
              rw [← hs_def] at hsm
              simp only [leftSet, Finset.mem_insert, List.mem_toFinset, List.mem_map,
                List.mem_filter] at hsm
              rcases hsm with hs_eq | ⟨c, ⟨hc, hdec⟩, hs_eq⟩
              · have hpt : pts[s]'hs_lt_r = I_real.startPt := by
                  simp [I_real, EndpointGrid.intervalOfIdx_startPt, g, hs_eq]
                rw [hpt]; exact hxI.1
              · obtain ⟨hcr, hcP, hcl, hcr1, hcr2⟩ := of_decide_eq_true hdec
                by_contra hlt; push Not at hlt
                refine hnotP ⟨g.intervalOfIdx c.l c.r c.lt hcr, hcP, ?_, ?_⟩
                · exact le_trans (g.getElem_le_getElem (lt_trans c.lt hcr) (lt_trans cI.lt hcIr)
                    (le_of_lt hcl)) hxI.1
                · have hpt : (g.intervalOfIdx c.l c.r c.lt hcr).endPt = pts[s]'hs_lt_r := by
                    simp [EndpointGrid.intervalOfIdx_endPt, g, hs_eq]
                  rw [hpt]; exact hlt
            · have htm := Finset.min'_mem rightSet (Finset.insert_nonempty _ _)
              rw [← ht_def] at htm
              simp only [rightSet, Finset.mem_insert, List.mem_toFinset, List.mem_map,
                List.mem_filter] at htm
              rcases htm with ht_eq | ⟨c, ⟨hc, hdec⟩, ht_eq⟩
              · have hpt : pts[t]'ht_lt_r = I_real.endPt := by
                  simp [I_real, EndpointGrid.intervalOfIdx_endPt, g, ht_eq]
                rw [hpt]; exact hxI.2
              · obtain ⟨hcr, hcP, hcl1, hcl2, hcr2⟩ := of_decide_eq_true hdec
                by_contra hge; push Not at hge
                refine hnotP ⟨g.intervalOfIdx c.l c.r c.lt hcr, hcP, ?_, ?_⟩
                · have hpt : (g.intervalOfIdx c.l c.r c.lt hcr).startPt =
                      pts[t]'ht_lt_r := by
                    simp [EndpointGrid.intervalOfIdx_startPt, g, ht_eq]
                  rw [hpt]; exact hge
                · exact lt_of_lt_of_le hxI.2 (g.getElem_le_getElem hcIr hcr (le_of_lt hcr2))
          · rintro ⟨hxs, hxt⟩
            refine ⟨⟨le_trans (g.getElem_le_getElem (lt_trans cI.lt hcIr) hs_lt_r hs_ge) hxs,
              lt_of_lt_of_le hxt (g.getElem_le_getElem ht_lt_r hcIr ht_le)⟩, ?_⟩
            rintro ⟨K, hKP, hxK⟩
            obtain ⟨cK, hcK, hcKr, hKs, hKe⟩ := (hmem_setOfList prev hp_bd K).mp (hP_prev hKP)
            have hK_eq : K = g.intervalOfIdx cK.l cK.r cK.lt hcKr := RealInterval.ext hKs hKe
            rcases hK_no_inner K hKP with hleft | hright
            · have hcl : cK.l < cI.l := by
                by_contra hge; push Not at hge
                have h1 : g.pts[cI.l]'(lt_trans cI.lt hcIr) ≤ g.pts[cK.l]'(lt_trans cK.lt hcKr) :=
                  g.getElem_le_getElem (lt_trans cI.lt hcIr) (lt_trans cK.lt hcKr) hge
                change I_real.startPt ≤ pts[cK.l]'(lt_trans cK.lt hcKr) at h1
                rw [← hKs] at h1; exact not_lt.mpr h1 hleft
              by_cases hcr : cK.r < cI.r
              · have hcr1 : cI.l < cK.r := by
                  by_contra hle; push Not at hle
                  have h1 : g.pts[cK.r]'hcKr ≤ g.pts[cI.l]'(lt_trans cI.lt hcIr) :=
                    g.getElem_le_getElem hcKr (lt_trans cI.lt hcIr) hle
                  have h2 : g.pts[cI.l]'(lt_trans cI.lt hcIr) ≤ x :=
                    le_trans (g.getElem_le_getElem (lt_trans cI.lt hcIr) hs_lt_r hs_ge) hxs
                  have h3 : x < g.pts[cK.r]'hcKr := hKe ▸ hxK.2
                  linarith
                have hmem_l : cK.r ∈ leftSet := by
                  simp only [leftSet, Finset.mem_insert, List.mem_toFinset, List.mem_map,
                    List.mem_filter]
                  exact Or.inr ⟨cK, ⟨hcK, decide_eq_true ⟨hcKr, hK_eq ▸ hKP, hcl, hcr1, hcr⟩⟩,
                    rfl⟩
                have hle_s : cK.r ≤ s := Finset.le_max' leftSet cK.r hmem_l
                have h1 : g.pts[cK.r]'hcKr ≤ g.pts[s]'hs_lt_r :=
                  g.getElem_le_getElem hcKr hs_lt_r hle_s
                have h2 : x < g.pts[cK.r]'hcKr := hKe ▸ hxK.2
                have h3 : g.pts[s]'hs_lt_r ≤ x := hxs
                linarith
              · push Not at hcr
                -- `K` covers all of `I_real`, contradicting `E.Nonempty`
                obtain ⟨y, hyE⟩ := hEne
                rw [← hE_eq] at hyE
                have hyK : y ∈ K.toSet := ⟨le_trans (le_of_lt hleft) hyE.1.1,
                  lt_of_lt_of_le hyE.1.2 (hKe.symm ▸ g.getElem_le_getElem hcIr hcKr hcr)⟩
                exact hyE.2 (mem_coveredArea.mpr ⟨K, hKP, hyK⟩)
            · have hcr : cI.r < cK.r := by
                by_contra hle; push Not at hle
                have h1 : g.pts[cK.r]'hcKr ≤ g.pts[cI.r]'hcIr :=
                  g.getElem_le_getElem hcKr hcIr hle
                change pts[cK.r]'hcKr ≤ I_real.endPt at h1
                rw [← hKe] at h1; exact not_lt.mpr h1 hright
              by_cases hcl : cI.l < cK.l
              · have hcl2 : cK.l < cI.r := by
                  by_contra hge; push Not at hge
                  have h1 : g.pts[cI.r]'hcIr ≤ g.pts[cK.l]'(lt_trans cK.lt hcKr) :=
                    g.getElem_le_getElem hcIr (lt_trans cK.lt hcKr) hge
                  have h2 : x < g.pts[cI.r]'hcIr :=
                    lt_of_lt_of_le hxt (g.getElem_le_getElem ht_lt_r hcIr ht_le)
                  have h3 : g.pts[cK.l]'(lt_trans cK.lt hcKr) ≤ x := hKs ▸ hxK.1
                  linarith
                have hmem_r : cK.l ∈ rightSet := by
                  simp only [rightSet, Finset.mem_insert, List.mem_toFinset, List.mem_map,
                    List.mem_filter]
                  exact Or.inr ⟨cK, ⟨hcK, decide_eq_true ⟨hcKr, hK_eq ▸ hKP, hcl, hcl2, hcr⟩⟩,
                    rfl⟩
                have hle_t : t ≤ cK.l := Finset.min'_le rightSet cK.l hmem_r
                have h1 : g.pts[t]'ht_lt_r ≤ g.pts[cK.l]'(lt_trans cK.lt hcKr) :=
                  g.getElem_le_getElem ht_lt_r (lt_trans cK.lt hcKr) hle_t
                have h2 : g.pts[cK.l]'(lt_trans cK.lt hcKr) ≤ x := hKs ▸ hxK.1
                have h3 : x < g.pts[t]'ht_lt_r := hxt
                linarith
              · push Not at hcl
                obtain ⟨y, hyE⟩ := hEne
                rw [← hE_eq] at hyE
                have hyK : y ∈ K.toSet :=
                  ⟨le_trans (hKs.symm ▸ g.getElem_le_getElem (lt_trans cK.lt hcKr)
                    (lt_trans cI.lt hcIr) hcl) hyE.1.1, lt_trans hyE.1.2 hright⟩
                exact hyE.2 (mem_coveredArea.mpr ⟨K, hKP, hyK⟩)
        have hst : s < t := by
          obtain ⟨x, hx⟩ := hEne
          rw [hE_ico] at hx
          by_contra hge; push Not at hge
          have h1 : g.pts[t]'ht_lt_r ≤ g.pts[s]'hs_lt_r :=
            g.getElem_le_getElem ht_lt_r hs_lt_r hge
          have hx1 : g.pts[s]'hs_lt_r ≤ x := hx.1
          have hx2 : x < g.pts[t]'ht_lt_r := hx.2
          linarith
        refine ⟨[(s, t)], ?_, ?_⟩
        · rw [hmem_dedup, hc2_mem]
          exact Or.inr ⟨s, hs_mem, t, ht_mem, hs_ge, hst, ht_le, rfl⟩
        · rw [setOfRuns_singleton hpts_sorted hst ht_lt_r, hE_ico]; rfl
      · -- `J ∈ setOfList prev`: split on whether `I_real ∈ P`
        by_cases hI_in_P : I_real ∈ P
        · let P' := P.erase I_real
          have hP'_sub : P' ⊆ setOfList prev := by
            intro K hK
            have hK' := hP_sub (Finset.mem_of_mem_erase hK)
            rw [hset_cons, Finset.mem_insert] at hK'
            exact hK'.resolve_left (Finset.ne_of_mem_erase hK)
          have hJ_not_P' : J ∉ P' := fun h => hJ_not_P (Finset.mem_of_mem_erase h)
          set E0 := J.toSet \ coveredArea P'
          have hE_sub_E0 : E ⊆ E0 := by
            rw [← hE_eq]
            intro x hx
            exact ⟨hx.1, fun h => hx.2 (coveredArea_mono (Finset.erase_subset _ _) h)⟩
          have hE0_ne : E0.Nonempty := hEne.mono hE_sub_E0
          have hE0_mem : E0 ∈ exposedParts (setOfList prev) :=
            mem_exposedParts_iff.mpr ⟨hE0_ne, J, hJ_prev, P', hP'_sub, hJ_not_P', rfl⟩
          obtain ⟨runs0, hruns0, hruns0_eq⟩ := (he_ex E0).mp hE0_mem
          have hv0 := isValidCompressedRuns_iff.mp (he_val runs0 hruns0).1
          set sub := (subtractIntervalFromRunsM cI.l cI.r runs0).ret
          have hsub_set : setOfRuns pts sub = E := by
            rw [setOfRuns_subtract hpts_sorted cI.lt hcIr hv0.2.1 hv0.2.2, hruns0_eq, ← hE_eq]
            have hP_ins : P = insert I_real P' := (Finset.insert_erase hI_in_P).symm
            rw [hP_ins, sdiff_coveredArea_insert]
          have hsub_ne : sub ≠ [] := by
            intro hemp
            rw [hemp] at hsub_set
            obtain ⟨x, hx⟩ := hEne
            rw [← hsub_set, mem_setOfRuns] at hx
            rcases hx with ⟨_, hmem_nil, _⟩
            exact List.not_mem_nil hmem_nil
          refine ⟨sub, ?_, hsub_set⟩
          rw [hmem_dedup, hc2_mem, hc1_mem]
          exact Or.inl (Or.inr (Or.inr ⟨runs0, hruns0, rfl, hsub_ne⟩))
        · have hP_prev : P ⊆ setOfList prev := by
            intro K hK
            have hK' := hP_sub hK
            rw [hset_cons, Finset.mem_insert] at hK'
            exact hK'.resolve_left (fun heq => hI_in_P (heq ▸ hK))
          have hE_prev : E ∈ exposedParts (setOfList prev) :=
            mem_exposedParts_iff.mpr ⟨hEne, J, hJ_prev, P, hP_prev, hJ_not_P, hE_eq⟩
          obtain ⟨runs0, hruns0, hruns0_eq⟩ := (he_ex E).mp hE_prev
          refine ⟨runs0, ?_, hruns0_eq⟩
          rw [hmem_dedup, hc2_mem, hc1_mem]
          exact Or.inl (Or.inr (Or.inl hruns0))
    · rintro ⟨runs, hruns, rfl⟩
      rw [hmem_dedup, hc2_mem, hc1_mem] at hruns
      rcases hruns with (hnil | hr_old | ⟨r0, hr0, rfl, hne⟩) | ⟨s, hs, t, ht, h1, h2, h3, rfl⟩
      · exact absurd hnil List.not_mem_nil
      · have hmem0 : setOfRuns pts runs ∈ exposedParts (setOfList prev) :=
          (he_ex _).mpr ⟨runs, hr_old, rfl⟩
        obtain ⟨hne0, J, hJ, P, hP, hnot, heq⟩ := mem_exposedParts_iff.mp hmem0
        exact mem_exposedParts_iff.mpr ⟨hne0, J, hset_cons ▸ Finset.mem_insert_of_mem hJ,
          P, Finset.Subset.trans hP (hset_cons ▸ Finset.subset_insert _ _), hnot, heq⟩
      · have hv0 := isValidCompressedRuns_iff.mp (he_val r0 hr0).1
        have hmem0 : setOfRuns pts r0 ∈ exposedParts (setOfList prev) :=
          (he_ex _).mpr ⟨r0, hr0, rfl⟩
        obtain ⟨_, J, hJ, P, hP, hnot, heq⟩ := mem_exposedParts_iff.mp hmem0
        have hsub_set := setOfRuns_subtract hpts_sorted cI.lt hcIr hv0.2.1 hv0.2.2
        have hsub_ne : (setOfRuns pts (subtractIntervalFromRunsM cI.l cI.r r0).ret).Nonempty := by
          obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil _ hne
          have hqbd := (subtractIntervalFromRunsM_spec cI.lt hcIr r0 hv0.2.1 hv0.2.2).2.1 q hq
          refine ⟨pts[q.1]'(lt_trans hqbd.1 hqbd.2), mem_setOfRuns.mpr ⟨q, hq, ?_⟩⟩
          rw [array_getD_eq_getElem pts (lt_trans hqbd.1 hqbd.2),
            array_getD_eq_getElem pts hqbd.2]
          exact ⟨le_refl _, g.getElem_lt_getElem (lt_trans hqbd.1 hqbd.2) hqbd.2 hqbd.1⟩
        have hJ_ne_I : J ≠ I_real := fun h => hI_not_prev (h ▸ hJ)
        refine mem_exposedParts_iff.mpr ⟨hsub_ne, J, hset_cons ▸ Finset.mem_insert_of_mem hJ,
          insert I_real P, ?_, ?_, ?_⟩
        · intro K hK
          rw [Finset.mem_insert] at hK
          rw [hset_cons, Finset.mem_insert]
          rcases hK with rfl | hK'
          · exact Or.inl rfl
          · exact Or.inr (hP hK')
        · simp [hJ_ne_I, hnot]
        · rw [hsub_set, ← heq, sdiff_coveredArea_insert]
      · -- `[(s, t)]` with `s ∈ cI.l :: prevR`, `t ∈ cI.r :: prevL`, `cI.l ≤ s < t ≤ cI.r`
        have ht_lt : t < pts.size := lt_of_le_of_lt h3 hcIr
        have hne_st : (setOfRuns pts [(s, t)]).Nonempty := by
          rw [setOfRuns_singleton hpts_sorted h2 ht_lt]
          exact ⟨(g.intervalOfIdx s t h2 ht_lt).startPt, RealInterval.startPt_mem _⟩
        -- Build `P_left` (empty if `s = cI.l`, `{J_L}` if `cI.l < s`) and `P_right`
        have hleft_ex : ∃ PL : Finset RealInterval, PL ⊆ setOfList prev ∧
            (∀ x ∈ I_real.toSet, x ∈ coveredArea PL ↔ x < pts[s]'(lt_trans h2 ht_lt)) := by
          by_cases hsl : s = cI.l
          · refine ⟨∅, Finset.empty_subset _, fun x hx => ?_⟩
            rw [coveredArea_empty]; simp only [Set.mem_empty_iff_false, false_iff, not_lt]
            have hpt : pts[s]'(lt_trans h2 ht_lt) = I_real.startPt := by
              simp [I_real, EndpointGrid.intervalOfIdx_startPt, g, hsl]
            rw [hpt]; exact hx.1
          · have hslt : cI.l < s := by omega
            rcases List.mem_cons.mp hs with rfl | hs_prev
            · exact absurd rfl hsl
            · rw [hprevR] at hs_prev
              obtain ⟨cL, hcL, hcLr_eq⟩ := List.mem_map.mp hs_prev
              have hcLr := hp_bd cL hcL
              set JL := g.intervalOfIdx cL.l cL.r cL.lt hcLr
              have hlenL := hlen_ge cL hcL hcLr
              have hJL_l_lt : JL.startPt < I_real.startPt := by
                have hr_lt : JL.endPt < I_real.endPt :=
                  g.getElem_lt_getElem hcLr hcIr (by omega)
                rw [RealInterval.length_eq, RealInterval.length_eq] at hlenL
                linarith
              refine ⟨{JL}, Finset.singleton_subset_iff.mpr
                ((hmem_setOfList prev hp_bd JL).mpr ⟨cL, hcL, hcLr, rfl, rfl⟩),
                fun x hx => ?_⟩
              rw [coveredArea_singleton]
              change (JL.startPt ≤ x ∧ x < JL.endPt) ↔ x < pts[s]'(lt_trans h2 ht_lt)
              have hJL_end : JL.endPt = pts[s]'(lt_trans h2 ht_lt) := by
                simp [JL, EndpointGrid.intervalOfIdx_endPt, g, hcLr_eq]
              rw [hJL_end]
              exact ⟨fun h => h.2, fun h => ⟨le_trans (le_of_lt hJL_l_lt) hx.1, h⟩⟩
        have hright_ex : ∃ PR : Finset RealInterval, PR ⊆ setOfList prev ∧
            (∀ x ∈ I_real.toSet, x ∈ coveredArea PR ↔ pts[t]'ht_lt ≤ x) := by
          by_cases htr : t = cI.r
          · refine ⟨∅, Finset.empty_subset _, fun x hx => ?_⟩
            rw [coveredArea_empty]; simp only [Set.mem_empty_iff_false, false_iff, not_le]
            have hpt : pts[t]'ht_lt = I_real.endPt := by
              simp [I_real, EndpointGrid.intervalOfIdx_endPt, g, htr]
            rw [hpt]; exact hx.2
          · have htrlt : t < cI.r := by omega
            rcases List.mem_cons.mp ht with rfl | ht_prev
            · exact absurd rfl htr
            · rw [hprevL] at ht_prev
              obtain ⟨cR, hcR, hcRl_eq⟩ := List.mem_map.mp ht_prev
              have hcRr := hp_bd cR hcR
              set JR := g.intervalOfIdx cR.l cR.r cR.lt hcRr
              have hlenR := hlen_ge cR hcR hcRr
              have hJR_r_gt : I_real.endPt < JR.endPt := by
                have hl_gt : I_real.startPt < JR.startPt :=
                  g.getElem_lt_getElem (lt_trans cI.lt hcIr) (lt_trans cR.lt hcRr) (by omega)
                rw [RealInterval.length_eq, RealInterval.length_eq] at hlenR
                linarith
              refine ⟨{JR}, Finset.singleton_subset_iff.mpr
                ((hmem_setOfList prev hp_bd JR).mpr ⟨cR, hcR, hcRr, rfl, rfl⟩),
                fun x hx => ?_⟩
              rw [coveredArea_singleton]
              change (JR.startPt ≤ x ∧ x < JR.endPt) ↔ pts[t]'ht_lt ≤ x
              have hJR_start : JR.startPt = pts[t]'ht_lt := by
                simp [JR, EndpointGrid.intervalOfIdx_startPt, g, hcRl_eq]
              rw [hJR_start]
              exact ⟨fun h => h.1, fun h => ⟨h, lt_trans hx.2 hJR_r_gt⟩⟩
        obtain ⟨PL, hPL_sub, hPL_cov⟩ := hleft_ex
        obtain ⟨PR, hPR_sub, hPR_cov⟩ := hright_ex
        refine mem_exposedParts_iff.mpr ⟨hne_st, I_real, hset_cons ▸ Finset.mem_insert_self _ _,
          PL ∪ PR, ?_, ?_, ?_⟩
        · rw [Finset.union_subset_iff]
          exact ⟨Finset.Subset.trans hPL_sub (hset_cons ▸ Finset.subset_insert _ _),
            Finset.Subset.trans hPR_sub (hset_cons ▸ Finset.subset_insert _ _)⟩
        · intro hmem_u
          rcases Finset.mem_union.mp hmem_u with hL | hR
          · exact hI_not_prev (hPL_sub hL)
          · exact hI_not_prev (hPR_sub hR)
        · rw [setOfRuns_singleton hpts_sorted h2 ht_lt, coveredArea_union]
          ext x
          simp only [Set.mem_sdiff, Set.mem_union]
          constructor
          · rintro ⟨hxI, hnot⟩
            push Not at hnot
            have h1' : ¬ x < pts[s]'(lt_trans h2 ht_lt) := fun h =>
              hnot.1 ((hPL_cov x hxI).mpr h)
            have h2' : ¬ pts[t]'ht_lt ≤ x := fun h => hnot.2 ((hPR_cov x hxI).mpr h)
            exact ⟨not_lt.mp h1', not_le.mp h2'⟩
          · intro hxst
            have hxI : x ∈ I_real.toSet :=
              ⟨le_trans (g.getElem_le_getElem (lt_trans cI.lt hcIr) (lt_trans h2 ht_lt) h1) hxst.1,
               lt_of_lt_of_le hxst.2 (g.getElem_le_getElem ht_lt hcIr h3)⟩
            refine ⟨hxI, fun hu => ?_⟩
            rcases hu with hL | hR
            · exact not_lt.mpr hxst.1 ((hPL_cov x hxI).mp hL)
            · exact not_le.mpr hxst.2 ((hPR_cov x hxI).mp hR)
  -- Size bounds for `dedup`
  have hdd_len_le_cand2 : dedup.length ≤ cand2.length := by
    have h1 := dedupSortedM_length_le (k + 2) (fun x y => decide (x = y)) sorted
    rw [hsort_perm.length_eq] at h1
    exact h1
  have hdd_tight : dedup.length ≤ 6 * 2 ^ (k + 1) - (k + 1) ^ 2 - 4 * (k + 1) - 6 := by
    cases k with
    | zero =>
      have hprev_nil : prev = [] := List.length_eq_zero_iff.mp hpk
      have hexp_nil : expList = [] := by
        by_contra hne
        obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil _ hne
        have := (he_val r hr).1
        have := (he_val r hr).2
        have := (isValidCompressedRuns_iff.mp ‹_›).1
        cases r with
        | nil => exact absurd rfl this
        | cons _ _ => simp at *
      have hc2_1 : cand2.length ≤ 1 := by
        rw [hexp_nil] at hcand2_len_bound; simpa using hcand2_len_bound
      omega
    | succ k' =>
      have hprev_t := he_tight (by omega)
      have hrec := exposed_bound_step (k' + 1) (by omega)
      omega
  have hdd_le : dedup.length ≤ 6 * 2 ^ (k + 1) := by omega
  refine ⟨⟨by simp [hpk], List.nodup_cons.mpr ⟨hcI_not, hp_nd⟩, ?_, hdd_nd, hdd_valid,
    hdd_exact, fun _ => hdd_tight, hdd_le⟩, htime⟩
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc'
  · exact hcIr
  · exact hp_bd c hc'

/-- Master correctness and running-time theorem for **Lemma 4 (`lem:compute-exposed`)**:
`computeExposedPartsM` enumerates the exact set of non-empty exposed parts of `ℐ`, with
`|ℰ_ℐ| ≤ 6 · 2^n - n^2 - 4n - 6` (for `n ≥ 1`), `|ℰ_ℐ| ≤ 6 · 2^n` (always), every element
valid of length `≤ n`, and running time `O(n^2 · 2^n)`. -/
theorem computeExposedPartsM_spec_and_time {ℐ : Finset RealInterval} {ci : CompressedInstance}
    (hpts_sorted : ci.pts.toList.Pairwise (· < ·))
    (hbd : ∀ c ∈ ci.intervals, c.r < ci.pts.size)
    (hnd : ci.intervals.Nodup)
    (hmem : ∀ I : RealInterval, I ∈ ℐ ↔
      ∃ c ∈ ci.intervals, ∃ hr : c.r < ci.pts.size,
        I.startPt = ci.pts[c.l]'(lt_trans c.lt hr) ∧ I.endPt = ci.pts[c.r]'hr) :
    let out := (computeExposedPartsM ci).ret
    let n := ℐ.card
    out.Nodup ∧
    (∀ runs ∈ out, IsValidCompressedRuns ci.pts.size runs ∧ runs.length ≤ n) ∧
    (∀ E : Set ℝ, E ∈ exposedParts ℐ ↔ ∃ runs ∈ out, setOfRuns ci.pts runs = E) ∧
    (1 ≤ n → out.length ≤ 6 * 2 ^ n - n ^ 2 - 4 * n - 6) ∧
    out.length ≤ 6 * 2 ^ n ∧
    (computeExposedPartsM ci).time ≤ 30 * (n + 4) ^ 2 * 2 ^ n + 5 := by
  classical
  let g : EndpointGrid := ⟨ci.pts.toList, hpts_sorted⟩
  set sortedInts := (mergeSortCostM 1 (leLenDesc ci.pts) ci.intervals).ret
  have hperm : sortedInts.Perm ci.intervals := mergeSortCostM_perm 1 _ _
  have hsorted_nd : sortedInts.Nodup := hperm.nodup_iff.mpr hnd
  have hsorted_bd : ∀ c ∈ sortedInts, c.r < ci.pts.size := fun c hc => hbd c (hperm.subset hc)
  have hsorted_len_desc : sortedInts.Pairwise (fun I J => leLenDesc ci.pts I J = true) :=
    mergeSortCostM_pairwise 1 (leLenDesc ci.pts) (leLenDesc_total ci.pts)
      (leLenDesc_trans ci.pts) ci.intervals
  let setOfList := setOfCompressedList ci.pts hpts_sorted
  have hmem_setOfList := fun (L : List CompressedInterval) (hL : ∀ c ∈ L, c.r < ci.pts.size) =>
    mem_setOfCompressedList hpts_sorted hL
  have hset_all : setOfList sortedInts = ℐ := by
    ext I
    rw [hmem_setOfList sortedInts hsorted_bd I, hmem I]
    constructor
    · rintro ⟨c, hc, hr, hs, he⟩; exact ⟨c, hperm.subset hc, hr, hs, he⟩
    · rintro ⟨c, hc, hr, hs, he⟩; exact ⟨c, hperm.symm.subset hc, hr, hs, he⟩
  have hcard_sorted : sortedInts.length = ℐ.card := by
    rw [← hset_all]
    have hbi : (sortedInts.attach.map fun c =>
        if h : c.1.r < ci.pts.size then g.intervalOfIdx c.1.l c.1.r c.1.lt h
        else ⟨0, 1, by norm_num⟩).Nodup := by
      rw [List.nodup_map_iff_inj_on (List.nodup_attach.mpr hsorted_nd)]
      intro a _ b _ heq
      have hra := hsorted_bd a.1 a.2
      have hrb := hsorted_bd b.1 b.2
      simp only [hra, hrb, ↓reduceDIte] at heq
      exact Subtype.ext (CompressedInterval.ext
        (g.getElem_inj (lt_trans a.1.lt hra) (lt_trans b.1.lt hrb)
          (congrArg RealInterval.startPt heq))
        (g.getElem_inj hra hrb (congrArg RealInterval.endPt heq)))
    dsimp only [setOfList, setOfCompressedList]
    rw [List.toFinset_card_of_nodup hbi, List.length_map, List.length_attach]
  let LoopInv := ExposedLoopInv ci.pts hpts_sorted
  have hStep : ∀ (k : ℕ) (prev : List CompressedInterval) (cI : CompressedInterval)
      (expList : List (List (ℕ × ℕ))),
      LoopInv k prev expList →
      cI.r < ci.pts.size →
      cI ∉ prev →
      (∀ J ∈ prev, leLenDesc ci.pts J cI = true) →
      let exp' := (extendExposedStepM k prev cI expList).ret
      LoopInv (k + 1) (cI :: prev) exp' ∧
      (extendExposedStepM k prev cI expList).time ≤ 30 * (k + 4) ^ 2 * 2 ^ k :=
    fun _ _ _ _ hInv hcIr hcI_not hlen_prev =>
      extendExposedStepM_spec_and_time hpts_sorted hInv hcIr hcI_not hlen_prev
  -- Induction along `computeExposedLoopM`
  have hLoop : ∀ (rest prev : List CompressedInterval) (k : ℕ)
      (expList : List (List (ℕ × ℕ))),
      LoopInv k prev expList →
      (∀ c ∈ rest, c.r < ci.pts.size) →
      rest.Nodup →
      (∀ c ∈ rest, c ∉ prev) →
      (∀ J ∈ prev, ∀ K ∈ rest, leLenDesc ci.pts J K = true) →
      rest.Pairwise (fun I J => leLenDesc ci.pts I J = true) →
      let out := (computeExposedLoopM k prev expList rest).ret
      LoopInv (k + rest.length) (rest.reverse ++ prev) out ∧
      (computeExposedLoopM k prev expList rest).time ≤
        30 * (k + rest.length + 4) ^ 2 * (2 ^ (k + rest.length) - 2 ^ k) + 1 := by
    intro rest
    induction rest with
    | nil =>
      intro prev k expList hInv _ _ _ _ _
      simp only [computeExposedLoopM, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind,
        TimeM.time_tick, TimeM.time_pure, List.length_nil, Nat.add_zero, List.reverse_nil,
        List.nil_append, Nat.sub_self, Nat.mul_zero, Nat.zero_add, le_refl, and_true]
      exact hInv
    | cons cI rest' ih =>
      intro prev k expList hInv hrb hrnd hdisj hprev_ge hrpw
      have hcIr := hrb cI List.mem_cons_self
      have hcI_not := hdisj cI List.mem_cons_self
      have hprev_cI : ∀ J ∈ prev, leLenDesc ci.pts J cI = true :=
        fun J hJ => hprev_ge J hJ cI List.mem_cons_self
      obtain ⟨hInv1, htime1⟩ := hStep k prev cI expList hInv hcIr hcI_not hprev_cI
      obtain ⟨hcI_not_rest', hr'_nd⟩ := List.nodup_cons.mp hrnd
      obtain ⟨hcI_ge_rest', hr'_pw⟩ := List.pairwise_cons.mp hrpw
      have hdisj' : ∀ c ∈ rest', c ∉ cI :: prev := by
        intro c hc hmem'
        rcases List.mem_cons.mp hmem' with rfl | hmp
        · exact hcI_not_rest' hc
        · exact hdisj c (List.mem_cons_of_mem _ hc) hmp
      have hprev_ge' : ∀ J ∈ cI :: prev, ∀ K ∈ rest', leLenDesc ci.pts J K = true := by
        intro J hJ K hK
        rcases List.mem_cons.mp hJ with rfl | hJp
        · exact hcI_ge_rest' K hK
        · exact hprev_ge J hJp K (List.mem_cons_of_mem _ hK)
      obtain ⟨hInv2, htime2⟩ := ih (cI :: prev) (k + 1) _ hInv1
        (fun c hc => hrb c (List.mem_cons_of_mem _ hc)) hr'_nd hdisj' hprev_ge' hr'_pw
      unfold computeExposedLoopM
      simp only [TimeM.ret_bind, TimeM.time_bind, List.length_cons, List.reverse_cons,
        List.append_assoc, List.singleton_append]
      have hk_eq : k + 1 + rest'.length = k + (rest'.length + 1) := by omega
      rw [hk_eq] at hInv2 htime2
      refine ⟨hInv2, ?_⟩
      have hsq_mono : (k + 4) ^ 2 ≤ (k + (rest'.length + 1) + 4) ^ 2 := by nlinarith
      have hpow_le : 2 ^ (k + 1) ≤ 2 ^ (k + (rest'.length + 1)) :=
        Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega)
      have hpow_split : 2 ^ k + (2 ^ (k + (rest'.length + 1)) - 2 ^ (k + 1)) =
          2 ^ (k + (rest'.length + 1)) - 2 ^ k := by
        have h2k : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
        rw [h2k] at hpow_le ⊢
        have h1 : 2 ^ k + (2 ^ (k + (rest'.length + 1)) - (2 ^ k + 2 ^ k)) + 2 ^ k =
            2 ^ (k + (rest'.length + 1)) := by
          calc _ = 2 ^ (k + (rest'.length + 1)) - (2 ^ k + 2 ^ k) + (2 ^ k + 2 ^ k) := by ring
            _ = 2 ^ (k + (rest'.length + 1)) := Nat.sub_add_cancel hpow_le
        exact Nat.eq_sub_of_add_eq h1
      have hmul1 : 30 * (k + 4) ^ 2 * 2 ^ k ≤
          30 * (k + (rest'.length + 1) + 4) ^ 2 * 2 ^ k :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hsq_mono)
      have hdist : 30 * (k + (rest'.length + 1) + 4) ^ 2 * 2 ^ k +
          30 * (k + (rest'.length + 1) + 4) ^ 2 *
            (2 ^ (k + (rest'.length + 1)) - 2 ^ (k + 1)) =
          30 * (k + (rest'.length + 1) + 4) ^ 2 *
            (2 ^ (k + (rest'.length + 1)) - 2 ^ k) := by
        rw [← Nat.mul_add, hpow_split]
      omega
  have hInit : LoopInv 0 [] [] := by
    refine ⟨rfl, List.nodup_nil, fun _ h => absurd h List.not_mem_nil, List.nodup_nil,
      fun _ h => absurd h List.not_mem_nil, fun E => ?_, fun h => by omega, by simp⟩
    simp only [List.not_mem_nil, false_and, exists_false, iff_false]
    intro hE
    obtain ⟨_, J, hJ, _⟩ := mem_exposedParts_iff.mp hE
    simp [setOfCompressedList] at hJ
  obtain ⟨hFinal, hLoopTime⟩ := hLoop sortedInts [] 0 [] hInit hsorted_bd hsorted_nd
    (fun _ _ => List.not_mem_nil) (fun _ h => absurd h List.not_mem_nil) hsorted_len_desc
  simp only [Nat.zero_add, List.append_nil, hcard_sorted] at hFinal hLoopTime
  have hrev_set : setOfCompressedList ci.pts hpts_sorted sortedInts.reverse = ℐ := by
    rw [← hset_all]
    ext I
    rw [hmem_setOfList sortedInts.reverse (fun c hc => hsorted_bd c (List.mem_reverse.mp hc)) I,
      hmem_setOfList sortedInts hsorted_bd I]
    simp [List.mem_reverse]
  dsimp only [LoopInv, ExposedLoopInv] at hFinal
  rw [hrev_set] at hFinal
  unfold computeExposedPartsM
  simp only [TimeM.ret_bind, TimeM.time_bind]
  refine ⟨hFinal.2.2.2.1, hFinal.2.2.2.2.1, hFinal.2.2.2.2.2.1, hFinal.2.2.2.2.2.2.1,
    hFinal.2.2.2.2.2.2.2, ?_⟩
  have hsort_time := mergeSortCostM_time_le 1 (leLenDesc ci.pts) ci.intervals
  have hlen_ci : ci.intervals.length = ℐ.card := by rw [← hperm.length_eq, hcard_sorted]
  rw [Nat.one_mul, hlen_ci] at hsort_time
  have hlog_n : Nat.clog 2 ℐ.card ≤ ℐ.card + 1 := by
    have := clog_two_mul_le ℐ.card
    exact le_trans (Nat.clog_monotone 2 (by omega : ℐ.card ≤ 2 * ℐ.card)) this
  have hsort_le : ℐ.card * Nat.clog 2 ℐ.card ≤ (ℐ.card + 4) ^ 2 := by
    have h1 := Nat.mul_le_mul_left ℐ.card hlog_n
    nlinarith
  have hsub_le : 30 * (ℐ.card + 4) ^ 2 * (2 ^ ℐ.card - 1) + ℐ.card * Nat.clog 2 ℐ.card + 1 ≤
      30 * (ℐ.card + 4) ^ 2 * 2 ^ ℐ.card + 5 := by
    have hpow : 1 ≤ 2 ^ ℐ.card := Nat.one_le_two_pow
    have hmul : 30 * (ℐ.card + 4) ^ 2 * (2 ^ ℐ.card - 1) + 30 * (ℐ.card + 4) ^ 2 =
        30 * (ℐ.card + 4) ^ 2 * 2 ^ ℐ.card := by
      rw [← Nat.mul_succ]; congr 1; omega
    omega
  simp only [pow_zero] at hLoopTime
  change (mergeSortCostM 1 (leLenDesc ci.pts) ci.intervals).time +
      (computeExposedLoopM 0 [] [] sortedInts).time ≤
    30 * (ℐ.card + 4) ^ 2 * 2 ^ ℐ.card + 5
  omega

/-- **Lemma 4 (`lem:compute-exposed`) cardinality bound**:
`|ℰ_ℐ| ≤ 6 · 2^n - n^2 - 4n - 6` for `n ≥ 1` and `|ℰ_ℐ| ≤ 6 · 2^n` for all `n`. -/
theorem card_exposedParts_le (ℐ : Finset RealInterval) :
    (1 ≤ ℐ.card → (exposedPartsFinset ℐ).card ≤ 6 * 2 ^ ℐ.card - ℐ.card ^ 2 - 4 * ℐ.card - 6) ∧
    (exposedPartsFinset ℐ).card ≤ 6 * 2 ^ ℐ.card := by
  classical
  set L := ℐ.toList
  have hL_nd : L.Nodup := Finset.nodup_toList ℐ
  have hL_mem : ∀ I, I ∈ L ↔ I ∈ ℐ := fun I => Finset.mem_toList
  obtain ⟨hpts_sorted, _, _, hbd, hnd, _, hmem⟩ := compressIntervalsM_spec hL_nd hL_mem
  set ci := (compressIntervalsM L).ret
  obtain ⟨hout_nd, hout_val, hout_ex, hout_tight, hout_le, _⟩ :=
    computeExposedPartsM_spec_and_time hpts_sorted hbd hnd hmem
  set out := (computeExposedPartsM ci).ret
  have hcard_eq : (exposedPartsFinset ℐ).card = out.length := by
    rw [← List.toFinset_card_of_nodup hout_nd]
    symm
    refine Finset.card_bij (fun runs _ => setOfRuns ci.pts runs) ?_ ?_ ?_
    · intro runs hr
      exact mem_exposedPartsFinset.mpr ((hout_ex _).mpr ⟨runs, List.mem_toFinset.mp hr, rfl⟩)
    · intro r₁ hr₁ r₂ hr₂ heq
      exact setOfRuns_inj_of_valid hpts_sorted (hout_val r₁ (List.mem_toFinset.mp hr₁)).1
        (hout_val r₂ (List.mem_toFinset.mp hr₂)).1 heq
    · intro E hE
      obtain ⟨runs, hruns, rfl⟩ := (hout_ex E).mp (mem_exposedPartsFinset.mp hE)
      exact ⟨runs, List.mem_toFinset.mpr hruns, rfl⟩
  rw [hcard_eq]
  exact ⟨hout_tight, hout_le⟩

/-! ### Theorem 1 (`thm:general-time`): End-to-end `O(n^3 · 2^n)` general algorithm -/

/-- **Theorem 1 (`thm:general-time`)**: End-to-end `TimeM ℕ` algorithm solving `f`-Interval
Ordering for arbitrary cost functions `f` in `O(n^3 · 2^n)` time. -/
@[expose] noncomputable def solveGeneralM (L : List RealInterval) (f : ℝ → ℝ) :
    TimeM ℕ (Option ℝ) := do
  let ci ← compressIntervalsM L
  let pre ← preprocCoveredIntervalsM ci
  let exposedList ← computeExposedPartsM ci
  let tbl ← algComputeOptM ci.pts ci.intervals pre.1 pre.2.1 pre.2.2.1 exposedList f
  sumTableComponentsM ci.pts.size tbl pre.2.2.2

/-- **Theorem 1 (`thm:general-time`) correctness and running time**:
For any duplicate-free list `L` representing `ℐ` (`n = |ℐ|`) and arbitrary `f : ℝ → ℝ`,
`solveGeneralM L f` returns `some (optCost f ℐ)` in `O(n^3 · 2^n)` time. -/
theorem solveGeneralM_correct_and_time {ℐ : Finset RealInterval} {L : List RealInterval}
    (hL_nd : L.Nodup) (hL_mem : ∀ I, I ∈ L ↔ I ∈ ℐ) (f : ℝ → ℝ) :
    (solveGeneralM L f).ret = some (optCost f ℐ) ∧
    (solveGeneralM L f).time ≤ 600 * (ℐ.card + 1) ^ 3 * 2 ^ ℐ.card := by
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
  obtain ⟨_, hexp_val, hexp_ex, _, hexp_len, hexp_time⟩ :=
    computeExposedPartsM_spec_and_time hpts_sorted hbd hnd hmem
  set expList := (computeExposedPartsM ci).ret
  constructor
  · unfold solveGeneralM
    simp only [TimeM.ret_bind]
    obtain ⟨σ, hσ⟩ := exists_optimalOrdering f ℐ
    refine algComputeOptM_correct_of_subset hpre expList
      (fun r hr => (hexp_val r hr).1)
      (fun r hr => (hexp_ex _).mpr ⟨r, hr, rfl⟩)
      f ⟨σ, (isOptimalOrdering_iff_eq_optCost f σ).mpr hσ, fun k hne =>
        (hexp_ex _).mp (mem_exposedParts.mpr ⟨hne, σ, k, rfl⟩)⟩
      pre.2.2.2 htop_bd htop_decomp
  · unfold solveGeneralM
    simp only [TimeM.time_bind]
    set n := ℐ.card
    set P := 2 ^ n
    change (compressIntervalsM L).time + ((preprocCoveredIntervalsM ci).time +
        ((computeExposedPartsM ci).time +
        ((algComputeOptM ci.pts ci.intervals pre.1 pre.2.1 pre.2.2.1 expList f).time +
        (sumTableComponentsM ci.pts.size
          (algComputeOptM ci.pts ci.intervals pre.1 pre.2.1 pre.2.2.1 expList f).ret
          pre.2.2.2).time))) ≤
      600 * (n + 1) ^ 3 * P
    have ht1 := compressIntervalsM_time_le L
    rw [hcard] at ht1
    have hlog2n := clog_two_mul_le n
    have ht1' : (compressIntervalsM L).time ≤ 5 * n * (n + 1) + 6 * n + 3 := by
      have := Nat.mul_le_mul_left (5 * n) hlog2n
      omega
    have ht2 := preprocCoveredIntervalsM_time_le ci (hci_len.symm ▸ hpts_sz)
    rw [hci_len] at ht2
    have ht4 := algComputeOptM_time_le ci.pts ci.intervals pre.1 pre.2.1 pre.2.2.1 expList f
      (fun r hr => hci_len.symm ▸ (hexp_val r hr).2)
    rw [hci_len] at ht4
    have ht4_le : pre.1.length * (expList.length * (5 * n + 10) + 2) + 1 ≤
        n ^ 2 * (6 * P * (5 * n + 10) + 2) + 1 := by
      refine Nat.add_le_add_right (Nat.mul_le_mul hcov_len ?_) 1
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hexp_len) 2
    have ht5 := sumTableComponentsM_time_le ci.pts.size
      (algComputeOptM ci.pts ci.intervals pre.1 pre.2.1 pre.2.2.1 expList f).ret pre.2.2.2
    have hpow : 1 ≤ P := Nat.one_le_two_pow
    have hexp_time' : (computeExposedPartsM ci).time ≤ 30 * (n + 4) ^ 2 * P + 5 := hexp_time
    have hp1 : 30 * (n + 4) ^ 2 ≤ 480 * (n + 1) ^ 3 := by nlinarith
    have hp2 : n ^ 2 * (6 * (5 * n + 10)) ≤ 60 * (n + 1) ^ 3 := by nlinarith
    have hp3 : 2 * n ^ 2 + (5 * n * (n + 1) + 6 * n + 3) +
        (24 * n ^ 3 + 18 * n ^ 2 + 7 * n + 4) + n + 7 ≤ 60 * (n + 1) ^ 3 := by nlinarith
    have hq1 := Nat.mul_le_mul_right P hp1
    have hq2 := Nat.mul_le_mul_right P hp2
    have hq3 : 2 * n ^ 2 + (5 * n * (n + 1) + 6 * n + 3) +
        (24 * n ^ 3 + 18 * n ^ 2 + 7 * n + 4) + n + 7 ≤ 60 * (n + 1) ^ 3 * P := by
      calc _ ≤ 60 * (n + 1) ^ 3 * 1 := by omega
        _ ≤ 60 * (n + 1) ^ 3 * P := Nat.mul_le_mul_left _ hpow
    have hrew1 : n ^ 2 * (6 * P * (5 * n + 10) + 2) =
        n ^ 2 * (6 * (5 * n + 10)) * P + 2 * n ^ 2 := by ring
    have hrew2 : 480 * (n + 1) ^ 3 * P + 60 * (n + 1) ^ 3 * P + 60 * (n + 1) ^ 3 * P =
        600 * (n + 1) ^ 3 * P := by ring
    omega

end Papers.arxiv_2604_24237
