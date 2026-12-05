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

public import Papers.arxiv_2604_24237.Recursion
public import Cslib.Algorithms.Lean.TimeM
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.Ring

/-!
# Algorithm 1: Compressed Representation, Primitives, and Time Complexity

This module defines the coordinate-compressed interval representation, flat `O(1)` lookup tables,
the executable `TimeM ℕ` implementation of Algorithm 1 (`alg:compute-opt`) from Section 3 of
Pawlowski and Froese (arXiv:2604.24237), its exact running-time bound
`O(|𝒞*_ℐ| · |E_list| · n)`, the `ValidPreproc` invariant, and the literal Line 625 step used for
the Formalization Note witness in `Algorithm1Correctness.lean`.

## Main definitions

* `Papers.arxiv_2604_24237.CompressedInterval`, `CompressedInstance`, `ValidPreproc`:
  coordinate-compressed interval representation and table invariants.
* `Papers.arxiv_2604_24237.algComputeOptM`, `sumTableComponentsM`: executable `TimeM ℕ`
  implementation of Algorithm 1 (`alg:compute-opt`, initializing `k` freshly per exposed part `E`
  matching `main.tex:654`).
* `Papers.arxiv_2604_24237.algLiteralLine625Step`: literal transcription of `main.tex:625-641`.

## Main results

* `algComputeOptM_time_le`: Algorithm 1 runs in `O(|coveredList| · |exposedList| · n)` time.
* `compDiff_decomp`, `algInnerComponentsM_spec`, `algForExposedM_spec`: specifications of the
  Algorithm 1 subroutines (using the table lookup helper `array_getD_eq_getElem`).
-/

public section

namespace Papers.arxiv_2604_24237

open scoped BigOperators
open Cslib.Algorithms.Lean (TimeM)

/-! ### Compressed representation and `O(1)` flat `m × m` tables -/

/-- A coordinate-compressed interval `[l, r)` on an endpoint array `pts`. -/
@[ext]
structure CompressedInterval where
  /-- Compressed start index `l`. -/
  l : ℕ
  /-- Compressed end index `r`. -/
  r : ℕ
  /-- Non-emptiness `l < r`. -/
  lt : l < r
  deriving DecidableEq, Repr

/-- A coordinate-compressed interval ordering instance: strictly increasing endpoint array `pts`
together with compressed intervals `intervals`. -/
@[ext]
structure CompressedInstance where
  /-- Strictly increasing sorted distinct endpoints `pts`. -/
  pts : Array ℝ
  /-- Compressed intervals `(l_j, r_j)` indexing into `pts`. -/
  intervals : List CompressedInterval

/-- A flat `m × m` table stored in a 1D `Array α` for `O(1)` lookup and update. -/
@[expose] def gridTableInit {α : Type} (m : ℕ) (d : α) : Array α :=
  Array.replicate (m * m) d

/-- `O(1)` read at `(l, r)` in an `m × m` flat table. -/
@[expose] def gridTableGet {α : Type} (tbl : Array α) (m l r : ℕ) (d : α) : α :=
  tbl.getD (l * m + r) d

/-- `O(1)` write at `(l, r)` in an `m × m` flat table. -/
@[expose] def gridTableSet {α : Type} (tbl : Array α) (m l r : ℕ) (v : α) : Array α :=
  tbl.setIfInBounds (l * m + r) v

theorem gridTableInit_size {α : Type} (m : ℕ) (d : α) :
    (gridTableInit m d).size = m * m := by
  simp [gridTableInit]

theorem gridTableGet_eq_getD {α : Type} (tbl : Array α) (m l r : ℕ) (d : α) :
    gridTableGet tbl m l r d = tbl.getD (l * m + r) d :=
  rfl

theorem gridTableSet_eq_setIfInBounds {α : Type} (tbl : Array α) (m l r : ℕ) (v : α) :
    gridTableSet tbl m l r v = tbl.setIfInBounds (l * m + r) v :=
  rfl

theorem gridTableGet_init {α : Type} (m l r : ℕ) (d : α) :
    gridTableGet (gridTableInit m d) m l r d = d := by
  unfold gridTableGet gridTableInit Array.getD
  split_ifs <;> simp

theorem gridTableInit_getD {α : Type} (m i : ℕ) (d : α) :
    (gridTableInit m d).getD i d = d := by
  unfold gridTableInit Array.getD
  split_ifs <;> simp

theorem gridTableSet_size {α : Type} (tbl : Array α) (m l r : ℕ) (v : α) :
    (gridTableSet tbl m l r v).size = tbl.size := by
  simp [gridTableSet]

theorem gridTableIdx_lt {m l r : ℕ} (hl : l < m) (hr : r < m) :
    l * m + r < m * m := by
  have h1 : (l + 1) * m ≤ m * m := Nat.mul_le_mul_right m hl
  have h2 : (l + 1) * m = l * m + m := Nat.succ_mul l m
  omega

theorem gridTableIdx_inj {m l₁ r₁ l₂ r₂ : ℕ} (hr₁ : r₁ < m) (hr₂ : r₂ < m)
    (heq : l₁ * m + r₁ = l₂ * m + r₂) :
    l₁ = l₂ ∧ r₁ = r₂ := by
  have heq' : m * l₁ + r₁ = m * l₂ + r₂ := by
    rw [Nat.mul_comm m l₁, Nat.mul_comm m l₂]; exact heq
  have hq : (m * l₁ + r₁) / m = (m * l₂ + r₂) / m := congrArg (· / m) heq'
  have hm : (m * l₁ + r₁) % m = (m * l₂ + r₂) % m := congrArg (· % m) heq'
  have hmpos : 0 < m := by omega
  rw [Nat.mul_add_div hmpos, Nat.mul_add_div hmpos, Nat.div_eq_of_lt hr₁,
    Nat.div_eq_of_lt hr₂] at hq
  rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hr₁, Nat.mod_eq_of_lt hr₂] at hm
  omega

theorem gridTableGet_set_eq {α : Type} {tbl : Array α} {m l r : ℕ} (hsz : tbl.size = m * m)
    (hl : l < m) (hr : r < m) (v d : α) :
    gridTableGet (gridTableSet tbl m l r v) m l r d = v := by
  have hlt : l * m + r < tbl.size := hsz ▸ gridTableIdx_lt hl hr
  unfold gridTableGet gridTableSet Array.getD
  simp [hlt]

theorem gridTableGet_set_ne {α : Type} {tbl : Array α} {m l₁ r₁ l₂ r₂ : ℕ}
    (hr₁ : r₁ < m) (hr₂ : r₂ < m) (hne : (l₁, r₁) ≠ (l₂, r₂)) (v d : α) :
    gridTableGet (gridTableSet tbl m l₁ r₁ v) m l₂ r₂ d = gridTableGet tbl m l₂ r₂ d := by
  have hidx_ne : l₁ * m + r₁ ≠ l₂ * m + r₂ := fun h => by
    have ⟨hl, hr⟩ := gridTableIdx_inj hr₁ hr₂ h
    exact hne (Prod.ext hl hr)
  unfold gridTableGet gridTableSet Array.getD
  by_cases h2 : l₂ * m + r₂ < tbl.size
  · simp [h2, hidx_ne]
  · simp [h2]

theorem array_getD_eq_getElem {α : Type} (a : Array α) {i : ℕ} (hi : i < a.size) (d : α) :
    a.getD i d = a[i]'hi := by
  simp [Array.getD, hi]

/-- The real subset represented by a list of compressed runs `[(s₁, t₁), …]` on endpoint array
`pts`. -/
def setOfRuns (pts : Array ℝ) (runs : List (ℕ × ℕ)) : Set ℝ :=
  ⋃ q ∈ runs, Set.Ico (pts.getD q.1 0) (pts.getD q.2 0)

theorem mem_setOfRuns {pts : Array ℝ} {runs : List (ℕ × ℕ)} {x : ℝ} :
    x ∈ setOfRuns pts runs ↔ ∃ q ∈ runs, x ∈ Set.Ico (pts.getD q.1 0) (pts.getD q.2 0) := by
  simp only [setOfRuns, Set.mem_iUnion, exists_prop]

/-- Validity predicate for a compressed exposed part: non-empty strictly gap-separated list of
in-bounds runs `(s, t)` with `s < t < m`. -/
def IsValidCompressedRuns (m : ℕ) (runs : List (ℕ × ℕ)) : Prop :=
  runs ≠ [] ∧ runs.Pairwise (fun a b => a.2 < b.1) ∧ ∀ q ∈ runs, q.1 < q.2 ∧ q.2 < m

theorem isValidCompressedRuns_iff {m : ℕ} {runs : List (ℕ × ℕ)} :
    IsValidCompressedRuns m runs ↔
      runs ≠ [] ∧ runs.Pairwise (fun a b => a.2 < b.1) ∧ ∀ q ∈ runs, q.1 < q.2 ∧ q.2 < m := by
  rfl

/-! ### `TimeM ℕ` primitives for Algorithm 1 -/

/-- Auxiliary loop for computing the interval components of `[l, r) \ runs` in `TimeM ℕ`. -/
@[expose] def compDiffAuxM (cur r : ℕ) : List (ℕ × ℕ) → TimeM ℕ (List (ℕ × ℕ))
  | [] => do
    TimeM.tick 1
    return if cur < r then [(cur, r)] else []
  | (s, t) :: rest => do
    TimeM.tick 1
    let tail ← compDiffAuxM t r rest
    return if cur < s then (cur, s) :: tail else tail

/-- Compute the interval components of `[l, r) \ runs` in `O(runs.length)` steps. -/
@[expose] def compDiffM (l r : ℕ) (runs : List (ℕ × ℕ)) : TimeM ℕ (List (ℕ × ℕ)) :=
  compDiffAuxM l r runs

theorem compDiffAuxM_time (cur r : ℕ) (runs : List (ℕ × ℕ)) :
    (compDiffAuxM cur r runs).time = runs.length + 1 := by
  induction runs generalizing cur with
  | nil => simp [compDiffAuxM]
  | cons q rest ih =>
    rcases q with ⟨s, t⟩
    simp only [compDiffAuxM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, ih t,
      List.length_cons]
    omega

theorem compDiffM_time (l r : ℕ) (runs : List (ℕ × ℕ)) :
    (compDiffM l r runs).time = runs.length + 1 :=
  compDiffAuxM_time l r runs

theorem compDiffAuxM_spec (cur r : ℕ) (runs : List (ℕ × ℕ))
    (hpw : runs.Pairwise (fun a b => a.2 < b.1))
    (hbd : ∀ q ∈ runs, cur ≤ q.1 ∧ q.1 < q.2 ∧ q.2 ≤ r) :
    let out := (compDiffAuxM cur r runs).ret
    out.length ≤ runs.length + 1 ∧
    out.Pairwise (fun a b => a.2 < b.1) ∧
    (∀ q ∈ out, cur ≤ q.1 ∧ q.1 < q.2 ∧ q.2 ≤ r) ∧
    (∀ k : ℕ, (cur ≤ k ∧ k < r ∧ ∀ q ∈ runs, ¬ (q.1 ≤ k ∧ k < q.2)) ↔
      ∃ p ∈ out, p.1 ≤ k ∧ k < p.2) := by
  induction runs generalizing cur with
  | nil =>
    simp only [compDiffAuxM, TimeM.ret_bind, TimeM.ret_pure, List.length_nil]
    by_cases hcr : cur < r
    · simp only [hcr, ↓reduceIte, List.length_singleton, le_refl, List.pairwise_singleton,
        List.mem_singleton, forall_eq, List.not_mem_nil, false_implies, implies_true, and_true,
        exists_eq_left]
    · simp only [hcr, ↓reduceIte, List.length_nil, Nat.zero_le, List.Pairwise.nil,
        List.not_mem_nil, false_implies, implies_true, and_true, true_and, false_and, exists_false,
        iff_false, not_and]
      omega
  | cons q rest ih =>
    rcases q with ⟨s, t⟩
    have hp := List.pairwise_cons.mp hpw
    have hq := hbd (s, t) List.mem_cons_self
    have hbd_rest : ∀ q' ∈ rest, t ≤ q'.1 ∧ q'.1 < q'.2 ∧ q'.2 ≤ r := by
      intro q' hq'
      have h' := hbd q' (List.mem_cons_of_mem _ hq')
      exact ⟨le_of_lt (hp.1 q' hq'), h'.2.1, h'.2.2⟩
    obtain ⟨hlen, hpw_t, hbd_t, hiff_t⟩ := ih t hp.2 hbd_rest
    simp only [compDiffAuxM, TimeM.ret_bind, TimeM.ret_pure]
    by_cases hcs : cur < s
    · simp only [hcs, ↓reduceIte, List.length_cons]
      refine ⟨by omega, ?_, ?_, ?_⟩
      · refine List.pairwise_cons.mpr ⟨fun p hp' => ?_, hpw_t⟩
        have := (hbd_t p hp').1; omega
      · intro p hp'
        rcases List.mem_cons.mp hp' with rfl | hp'
        · exact ⟨le_refl _, hcs, by omega⟩
        · have := hbd_t p hp'; exact ⟨by omega, this.2.1, this.2.2⟩
      · intro k
        simp only [List.mem_cons, exists_eq_or_imp, forall_eq_or_imp]
        constructor
        · rintro ⟨hk1, hk2, hnotq, hnotr⟩
          by_cases hks : k < s
          · exact Or.inl ⟨hk1, hks⟩
          · have htk : t ≤ k := by omega
            exact Or.inr ((hiff_t k).mp ⟨htk, hk2, hnotr⟩)
        · rintro (⟨h1, h2⟩ | h)
          · refine ⟨h1, by omega, by omega, fun q' hq' => ?_⟩
            have := hbd_rest q' hq'; omega
          · obtain ⟨hk1, hk2, hnotr⟩ := (hiff_t k).mpr h
            exact ⟨by omega, hk2, by omega, hnotr⟩
    · simp only [hcs, ↓reduceIte, List.length_cons]
      have hcur_eq : cur = s := by omega
      refine ⟨by omega, hpw_t, ?_, ?_⟩
      · intro p hp'
        have := hbd_t p hp'; exact ⟨by omega, this.2.1, this.2.2⟩
      · intro k
        simp only [List.mem_cons, forall_eq_or_imp]
        rw [← hiff_t k]
        constructor
        · rintro ⟨hk1, hk2, hnotq, hnotr⟩
          exact ⟨by omega, hk2, hnotr⟩
        · rintro ⟨hk1, hk2, hnotr⟩
          exact ⟨by omega, hk2, by omega, hnotr⟩

/-- Compute `|E| = ∑ (s, t) ∈ runs, (pts[t] - pts[s])` in `O(runs.length)` steps. -/
@[expose] def compLengthM (pts : Array ℝ) : List (ℕ × ℕ) → TimeM ℕ ℝ
  | [] => do
    TimeM.tick 1
    return 0
  | (s, t) :: rest => do
    TimeM.tick 1
    let r ← compLengthM pts rest
    return (pts.getD t 0 - pts.getD s 0) + r

theorem compLengthM_time (pts : Array ℝ) (runs : List (ℕ × ℕ)) :
    (compLengthM pts runs).time = runs.length + 1 := by
  induction runs with
  | nil => simp [compLengthM]
  | cons q rest ih =>
    rcases q with ⟨s, t⟩
    simp only [compLengthM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, ih,
      List.length_cons]
    omega

theorem compLengthM_ret (pts : Array ℝ) (runs : List (ℕ × ℕ)) :
    (compLengthM pts runs).ret =
      (runs.map (fun q => pts.getD q.2 0 - pts.getD q.1 0)).sum := by
  induction runs with
  | nil => simp [compLengthM]
  | cons q rest ih =>
    rcases q with ⟨s, t⟩
    simp [compLengthM, ih]

/-- Check Line 627 of Algorithm 1: whether there exists `I ∈ intervals` with
`l ≤ I.l ≤ sFirst` and `tLast ≤ I.r ≤ r` (equivalently `E ⊆ I ⊆ C`). -/
@[expose] def existsContainingIntervalM (intervals : List CompressedInterval)
    (l r sFirst tLast : ℕ) : TimeM ℕ Bool :=
  match intervals with
  | [] => do
    TimeM.tick 1
    return false
  | I :: rest => do
    TimeM.tick 1
    if decide (l ≤ I.l ∧ I.l ≤ sFirst ∧ tLast ≤ I.r ∧ I.r ≤ r) then
      return true
    else
      existsContainingIntervalM rest l r sFirst tLast

theorem existsContainingIntervalM_time_le (intervals : List CompressedInterval)
    (l r sFirst tLast : ℕ) :
    (existsContainingIntervalM intervals l r sFirst tLast).time ≤ intervals.length + 1 := by
  induction intervals with
  | nil => simp [existsContainingIntervalM]
  | cons I rest ih =>
    unfold existsContainingIntervalM
    simp only [TimeM.time_bind, TimeM.time_tick, List.length_cons]
    split_ifs
    · simp [TimeM.time_pure]
    · omega

theorem existsContainingIntervalM_ret (intervals : List CompressedInterval)
    (l r sFirst tLast : ℕ) :
    (existsContainingIntervalM intervals l r sFirst tLast).ret = true ↔
      ∃ I ∈ intervals, l ≤ I.l ∧ I.l ≤ sFirst ∧ tLast ≤ I.r ∧ I.r ≤ r := by
  induction intervals with
  | nil => simp [existsContainingIntervalM]
  | cons I rest ih =>
    unfold existsContainingIntervalM
    simp only [TimeM.ret_bind, List.mem_cons]
    split_ifs with h
    · simp only [TimeM.ret_pure, true_iff]
      exact ⟨I, Or.inl rfl, of_decide_eq_true h⟩
    · rw [ih]
      constructor
      · rintro ⟨J, hJ, hcond⟩; exact ⟨J, Or.inr hJ, hcond⟩
      · rintro ⟨J, rfl | hJ, hcond⟩
        · exact absurd (decide_eq_true hcond) h
        · exact ⟨J, hJ, hcond⟩

/-- Tail-recursive helper scanning to the final run endpoint of a run list. -/
@[expose] def runsSpanMGo (lastT : ℕ) : List (ℕ × ℕ) → TimeM ℕ ℕ
  | [] => do
    TimeM.tick 1
    return lastT
  | (_, t') :: r' => do
    TimeM.tick 1
    runsSpanMGo t' r'

/-- Extract `(first start, last end)` from a non-empty list of runs in `O(runs.length)` steps. -/
@[expose] def runsSpanM : List (ℕ × ℕ) → TimeM ℕ (Option (ℕ × ℕ))
  | [] => do
    TimeM.tick 1
    return none
  | (s, t) :: rest => do
    TimeM.tick 1
    let tLast ← runsSpanMGo t rest
    return some (s, tLast)

private theorem runsSpanM_go_time (lastT : ℕ) (rest : List (ℕ × ℕ)) :
    (runsSpanMGo lastT rest).time = rest.length + 1 := by
  induction rest generalizing lastT with
  | nil => simp [runsSpanMGo]
  | cons q r' ih =>
    rcases q with ⟨_, t'⟩
    simp only [runsSpanMGo, TimeM.time_bind, TimeM.time_tick, ih t', List.length_cons]
    omega

theorem runsSpanM_time_le (runs : List (ℕ × ℕ)) :
    (runsSpanM runs).time ≤ runs.length + 2 := by
  cases runs with
  | nil => simp [runsSpanM]
  | cons q rest =>
    rcases q with ⟨s, t⟩
    simp only [runsSpanM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, runsSpanM_go_time,
      List.length_cons]
    omega

private theorem runsSpanM_go_ret (lastT : ℕ) (rest : List (ℕ × ℕ)) :
    (runsSpanMGo lastT rest).ret = (((0, lastT) :: rest).getLast (List.cons_ne_nil _ _)).2 := by
  induction rest generalizing lastT with
  | nil => simp [runsSpanMGo]
  | cons q r' ih =>
    rcases q with ⟨s', t'⟩
    simp only [runsSpanMGo, TimeM.ret_bind, ih t']
    cases r' with
    | nil => simp
    | cons q2 r2 =>
      simp only [List.getLast_cons_cons]

theorem runsSpanM_ret_cons (s t : ℕ) (rest : List (ℕ × ℕ)) :
    (runsSpanM ((s, t) :: rest)).ret =
      some (s, (((s, t) :: rest).getLast (List.cons_ne_nil _ _)).2) := by
  simp only [runsSpanM, TimeM.ret_bind, TimeM.ret_pure, runsSpanM_go_ret]
  cases rest with
  | nil => simp
  | cons q r' => simp

/-- Inner loop of Algorithm 1 over the interval components `C'_l` of `C \ E` (Lines 632–638). -/
@[expose] def algInnerComponentsM (m : ℕ) (isCovered : Array Bool) (containedCount : Array ℕ)
    (optTbl : Array (Option ℝ)) :
    List (ℕ × ℕ) → ℕ → ℝ → TimeM ℕ (Option (ℕ × ℝ))
  | [], k, ω => do
    TimeM.tick 1
    return some (k, ω)
  | (a, b) :: rest, k, ω => do
    TimeM.tick 1
    if !gridTableGet isCovered m a b false then
      return none
    else
      match gridTableGet optTbl m a b none with
      | none => return none
      | some v =>
        let cnt := gridTableGet containedCount m a b 0
        algInnerComponentsM m isCovered containedCount optTbl rest (k - cnt) (ω + v)

theorem algInnerComponentsM_time_le (m : ℕ) (isCovered : Array Bool) (containedCount : Array ℕ)
    (optTbl : Array (Option ℝ)) (comps : List (ℕ × ℕ)) (k : ℕ) (ω : ℝ) :
    (algInnerComponentsM m isCovered containedCount optTbl comps k ω).time ≤ comps.length + 1 := by
  induction comps generalizing k ω with
  | nil => simp [algInnerComponentsM]
  | cons q rest ih =>
    rcases q with ⟨a, b⟩
    unfold algInnerComponentsM
    simp only [TimeM.time_bind, TimeM.time_tick, List.length_cons]
    split_ifs
    · simp [TimeM.time_pure]
    · cases h : gridTableGet optTbl m a b none with
      | none => simp [TimeM.time_pure]
      | some v =>
        simp only
        have := ih (k - gridTableGet containedCount m a b 0) (ω + v)
        omega

/-- Evaluate a single candidate exposed part `runs` for covered interval `(l, r)` in Algorithm 1.
Initializes `k ← |ℐ_C| - 1` freshly per `E`, matching `main.tex:654`. -/
@[expose] def algEvalCandidateM (pts : Array ℝ) (intervals : List CompressedInterval)
    (isCovered : Array Bool) (containedCount : Array ℕ) (optTbl : Array (Option ℝ))
    (f : ℝ → ℝ) (l r : ℕ) (runs : List (ℕ × ℕ)) : TimeM ℕ (Option ℝ) := do
  let m := pts.size
  match ← runsSpanM runs with
  | none => return none
  | some (sFirst, tLast) =>
    if !(← existsContainingIntervalM intervals l r sFirst tLast) then
      return none
    else
      let comps ← compDiffM l r runs
      let lenE ← compLengthM pts runs
      TimeM.tick 1
      let ω0 := f lenE
      let k0 := gridTableGet containedCount m l r 0 - 1
      match ← algInnerComponentsM m isCovered containedCount optTbl comps k0 ω0 with
      | none => return none
      | some (kRem, ωSum) =>
        TimeM.tick 1
        return some (ωSum + (kRem : ℝ) * f 0)

theorem algEvalCandidateM_time_le (pts : Array ℝ) (intervals : List CompressedInterval)
    (isCovered : Array Bool) (containedCount : Array ℕ) (optTbl : Array (Option ℝ))
    (f : ℝ → ℝ) (l r : ℕ) (runs : List (ℕ × ℕ)) :
    (algEvalCandidateM pts intervals isCovered containedCount optTbl f l r runs).time ≤
      intervals.length + 4 * runs.length + 9 := by
  unfold algEvalCandidateM
  simp only [TimeM.time_bind]
  have h1 := runsSpanM_time_le runs
  cases hspan : (runsSpanM runs).ret with
  | none =>
    simp only [TimeM.time_pure]
    omega
  | some sp =>
    rcases sp with ⟨sFirst, tLast⟩
    simp only [TimeM.time_bind]
    have h2 := existsContainingIntervalM_time_le intervals l r sFirst tLast
    by_cases hcont : (existsContainingIntervalM intervals l r sFirst tLast).ret = true
    · simp only [hcont, Bool.not_true, Bool.false_eq_true, ↓reduceIte, TimeM.time_bind,
        TimeM.time_tick]
      have h3 := compDiffM_time l r runs
      have h4 := compLengthM_time pts runs
      have hlen_comps : (compDiffM l r runs).ret.length ≤ runs.length + 1 := by
        have haux : ∀ (cur : ℕ) (rs : List (ℕ × ℕ)),
            (compDiffAuxM cur r rs).ret.length ≤ rs.length + 1 := by
          intro cur rs
          induction rs generalizing cur with
          | nil =>
            simp only [compDiffAuxM, TimeM.ret_bind, TimeM.ret_pure, List.length_nil]
            split_ifs <;> simp
          | cons q rest ih =>
            rcases q with ⟨s, t⟩
            simp only [compDiffAuxM, TimeM.ret_bind, TimeM.ret_pure, List.length_cons]
            split_ifs
            · simp only [List.length_cons]; have := ih t; omega
            · have := ih t; omega
        exact haux l runs
      have h5 := algInnerComponentsM_time_le pts.size isCovered containedCount optTbl
        (compDiffM l r runs).ret (gridTableGet containedCount pts.size l r 0 - 1)
        (f (compLengthM pts runs).ret)
      cases (algInnerComponentsM pts.size isCovered containedCount optTbl (compDiffM l r runs).ret
          (gridTableGet containedCount pts.size l r 0 - 1) (f (compLengthM pts runs).ret)).ret with
      | none =>
        simp only [TimeM.time_pure]
        omega
      | some p =>
        simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure]
        omega
    · have hf : (existsContainingIntervalM intervals l r sFirst tLast).ret = false :=
        Bool.eq_false_iff.mpr hcont
      simp only [hf, Bool.not_false, ↓reduceIte, TimeM.time_pure]
      omega

theorem algEvalCandidateM_eq (pts : Array ℝ) (intervals : List CompressedInterval)
    (isCovered : Array Bool) (containedCount : Array ℕ) (optTbl : Array (Option ℝ))
    (f : ℝ → ℝ) (l r : ℕ) (runs : List (ℕ × ℕ)) :
    algEvalCandidateM pts intervals isCovered containedCount optTbl f l r runs = (do
      let m := pts.size
      match ← runsSpanM runs with
      | none => return none
      | some (sFirst, tLast) =>
        if !(← existsContainingIntervalM intervals l r sFirst tLast) then
          return none
        else
          let comps ← compDiffM l r runs
          let lenE ← compLengthM pts runs
          TimeM.tick 1
          let ω0 := f lenE
          let k0 := gridTableGet containedCount m l r 0 - 1
          match ← algInnerComponentsM m isCovered containedCount optTbl comps k0 ω0 with
          | none => return none
          | some (kRem, ωSum) =>
            TimeM.tick 1
            return some (ωSum + (kRem : ℝ) * f 0)) :=
  rfl

/-- Combine optional real costs via minimum (where `none` represents `+∞`). -/
@[expose] def optMin : Option ℝ → Option ℝ → Option ℝ
  | none, y => y
  | some x, none => some x
  | some x, some y => some (min x y)

theorem optMin_none_left (y : Option ℝ) : optMin none y = y := rfl
theorem optMin_some_none (x : ℝ) : optMin (some x) none = some x := rfl
theorem optMin_some_some (x y : ℝ) : optMin (some x) (some y) = some (min x y) := rfl

/-- Inner `ForEach E ∈ E_list` loop of Algorithm 1 for a fixed covered interval `(l, r)`. -/
@[expose] def algForExposedM (pts : Array ℝ) (intervals : List CompressedInterval)
    (isCovered : Array Bool) (containedCount : Array ℕ) (optTbl : Array (Option ℝ))
    (f : ℝ → ℝ) (l r : ℕ) : List (List (ℕ × ℕ)) → Option ℝ → TimeM ℕ (Option ℝ)
  | [], best => do
    TimeM.tick 1
    return best
  | runs :: rest, best => do
    let cand ← algEvalCandidateM pts intervals isCovered containedCount optTbl f l r runs
    TimeM.tick 1
    algForExposedM pts intervals isCovered containedCount optTbl f l r rest (optMin best cand)

/-- **Algorithm 1 (`alg:compute-opt`)**: Fill the `OPT` table over all covered intervals in
topological order, given candidate exposed parts `exposedList`. -/
@[expose] def algComputeOptAuxM (pts : Array ℝ) (intervals : List CompressedInterval)
    (isCovered : Array Bool) (containedCount : Array ℕ) (exposedList : List (List (ℕ × ℕ)))
    (f : ℝ → ℝ) : List (ℕ × ℕ) → Array (Option ℝ) → TimeM ℕ (Array (Option ℝ))
  | [], optTbl => do
    TimeM.tick 1
    return optTbl
  | (l, r) :: rest, optTbl => do
    let val ← algForExposedM pts intervals isCovered containedCount optTbl f l r exposedList none
    TimeM.tick 1
    let optTbl' := gridTableSet optTbl pts.size l r val
    algComputeOptAuxM pts intervals isCovered containedCount exposedList f rest optTbl'

/-- **Algorithm 1 (`alg:compute-opt`)** starting from an empty `OPT` table (`∞` everywhere). -/
@[expose] def algComputeOptM (pts : Array ℝ) (intervals : List CompressedInterval)
    (coveredList : List (ℕ × ℕ)) (isCovered : Array Bool) (containedCount : Array ℕ)
    (exposedList : List (List (ℕ × ℕ))) (f : ℝ → ℝ) : TimeM ℕ (Array (Option ℝ)) :=
  algComputeOptAuxM pts intervals isCovered containedCount exposedList f coveredList
    (gridTableInit pts.size none)

theorem algComputeOptAuxM_nil (pts : Array ℝ) (intervals : List CompressedInterval)
    (isCovered : Array Bool) (containedCount : Array ℕ) (exposedList : List (List (ℕ × ℕ)))
    (f : ℝ → ℝ) (optTbl : Array (Option ℝ)) :
    algComputeOptAuxM pts intervals isCovered containedCount exposedList f [] optTbl = (do
      TimeM.tick 1
      return optTbl) :=
  rfl

theorem algComputeOptAuxM_cons (pts : Array ℝ) (intervals : List CompressedInterval)
    (isCovered : Array Bool) (containedCount : Array ℕ) (exposedList : List (List (ℕ × ℕ)))
    (f : ℝ → ℝ) (l r : ℕ) (rest : List (ℕ × ℕ)) (optTbl : Array (Option ℝ)) :
    algComputeOptAuxM pts intervals isCovered containedCount exposedList f ((l, r) :: rest) optTbl =
      (do
        let val ← algForExposedM pts intervals isCovered containedCount optTbl f l r
          exposedList none
        TimeM.tick 1
        let optTbl' := gridTableSet optTbl pts.size l r val
        algComputeOptAuxM pts intervals isCovered containedCount exposedList f rest optTbl') :=
  rfl

theorem algForExposedM_time_le (pts : Array ℝ) (intervals : List CompressedInterval)
    (isCovered : Array Bool) (containedCount : Array ℕ) (optTbl : Array (Option ℝ))
    (f : ℝ → ℝ) (l r : ℕ) (exposedList : List (List (ℕ × ℕ))) (best : Option ℝ)
    (hlen : ∀ runs ∈ exposedList, runs.length ≤ intervals.length) :
    (algForExposedM pts intervals isCovered containedCount optTbl f l r exposedList best).time ≤
      exposedList.length * (5 * intervals.length + 10) + 1 := by
  induction exposedList generalizing best with
  | nil => simp [algForExposedM]
  | cons runs rest ih =>
    unfold algForExposedM
    simp only [TimeM.time_bind, TimeM.time_tick, List.length_cons]
    have hl := hlen runs List.mem_cons_self
    have hc := algEvalCandidateM_time_le pts intervals isCovered containedCount optTbl f l r runs
    have hih := ih
      (optMin best (algEvalCandidateM pts intervals isCovered containedCount optTbl f l r runs).ret)
      (fun x hx => hlen x (List.mem_cons_of_mem _ hx))
    have hmul : (rest.length + 1) * (5 * intervals.length + 10) =
        rest.length * (5 * intervals.length + 10) + (5 * intervals.length + 10) :=
      Nat.succ_mul _ _
    omega

/-- Exact running-time upper bound for Algorithm 1:
`O(|coveredList| · |exposedList| · n)`. -/
theorem algComputeOptM_time_le (pts : Array ℝ) (intervals : List CompressedInterval)
    (coveredList : List (ℕ × ℕ)) (isCovered : Array Bool) (containedCount : Array ℕ)
    (exposedList : List (List (ℕ × ℕ))) (f : ℝ → ℝ)
    (hlen : ∀ runs ∈ exposedList, runs.length ≤ intervals.length) :
    (algComputeOptM pts intervals coveredList isCovered containedCount exposedList f).time ≤
      coveredList.length * (exposedList.length * (5 * intervals.length + 10) + 2) + 1 := by
  unfold algComputeOptM
  generalize gridTableInit pts.size (none : Option ℝ) = optTbl
  induction coveredList generalizing optTbl with
  | nil => simp [algComputeOptAuxM]
  | cons p rest ih =>
    rcases p with ⟨l, r⟩
    unfold algComputeOptAuxM
    simp only [TimeM.time_bind, TimeM.time_tick, List.length_cons]
    have h1 := algForExposedM_time_le pts intervals isCovered containedCount optTbl f l r
      exposedList none hlen
    have h2 := ih (gridTableSet optTbl pts.size l r
      (algForExposedM pts intervals isCovered containedCount optTbl f l r exposedList none).ret)
    have hmul : (rest.length + 1) * (exposedList.length * (5 * intervals.length + 10) + 2) =
        rest.length * (exposedList.length * (5 * intervals.length + 10) + 2) +
        (exposedList.length * (5 * intervals.length + 10) + 2) :=
      Nat.succ_mul _ _
    omega

/-- Extract the total optimal cost `opt(ℐ)` from the `OPT` table by summing over the interval
components of `C(ℐ)` (works whether `C(ℐ)` is connected or disconnected). -/
@[expose] def sumTableComponentsM (m : ℕ) (optTbl : Array (Option ℝ)) :
    List (ℕ × ℕ) → TimeM ℕ (Option ℝ)
  | [] => do
    TimeM.tick 1
    return some 0
  | (l, r) :: rest => do
    TimeM.tick 1
    match gridTableGet optTbl m l r none, ← sumTableComponentsM m optTbl rest with
    | some v, some acc => return some (v + acc)
    | _, _ => return none

theorem sumTableComponentsM_nil (m : ℕ) (optTbl : Array (Option ℝ)) :
    sumTableComponentsM m optTbl [] = (do TimeM.tick 1; return some 0) :=
  rfl

theorem sumTableComponentsM_cons (m : ℕ) (optTbl : Array (Option ℝ))
    (l r : ℕ) (rest : List (ℕ × ℕ)) :
    sumTableComponentsM m optTbl ((l, r) :: rest) = (do
      TimeM.tick 1
      match gridTableGet optTbl m l r none, ← sumTableComponentsM m optTbl rest with
      | some v, some acc => return some (v + acc)
      | _, _ => return none) :=
  rfl

theorem sumTableComponentsM_time_le (m : ℕ) (optTbl : Array (Option ℝ)) (comps : List (ℕ × ℕ)) :
    (sumTableComponentsM m optTbl comps).time ≤ comps.length + 1 := by
  induction comps with
  | nil => simp [sumTableComponentsM]
  | cons q rest ih =>
    rcases q with ⟨l, r⟩
    unfold sumTableComponentsM
    simp only [TimeM.time_bind, TimeM.time_tick, List.length_cons]
    cases gridTableGet optTbl m l r none <;> cases (sumTableComponentsM m optTbl rest).ret <;>
      simp [TimeM.time_pure] <;> omega

/-! ### Preprocessing invariant and subroutine specifications -/

/-- Specification linking a `CompressedInstance` and precomputed covered-interval tables to the
mathematical interval set `ℐ : Finset RealInterval`. -/
structure ValidPreproc (ℐ : Finset RealInterval) (ci : CompressedInstance)
    (coveredList : List (ℕ × ℕ)) (isCovered : Array Bool) (containedCount : Array ℕ) : Prop where
  /-- Endpoint array `pts` is strictly increasing. -/
  pts_sorted : ci.pts.toList.Pairwise (· < ·)
  /-- `pts` contains all endpoints of `ℐ`. -/
  pts_eq_endpoints : ∀ x : ℝ, x ∈ ci.pts.toList ↔ x ∈ endpointsFinset ℐ
  /-- Every compressed interval in `ci.intervals` is in bounds. -/
  intervals_inBounds : ∀ I ∈ ci.intervals, I.r < ci.pts.size
  /-- `ci.intervals` has no duplicates and represents `ℐ` bijectively. -/
  intervals_nodup : ci.intervals.Nodup
  intervals_mem_iff : ∀ I : RealInterval, I ∈ ℐ ↔
    ∃ c ∈ ci.intervals, ∃ hr : c.r < ci.pts.size,
      I.startPt = ci.pts[c.l]'(lt_trans c.lt hr) ∧ I.endPt = ci.pts[c.r]'hr
  /-- Table sizes equal `m * m`. -/
  isCovered_size : isCovered.size = ci.pts.size * ci.pts.size
  containedCount_size : containedCount.size = ci.pts.size * ci.pts.size
  /-- `isCovered[l][r]` accurately decides `IsCoveredInterval ℐ [pts[l], pts[r])`. -/
  isCovered_spec : ∀ l r : ℕ, (hlr : l < r) → (hr : r < ci.pts.size) →
    gridTableGet isCovered ci.pts.size l r false = true ↔
      IsCoveredInterval ℐ ⟨ci.pts[l]'(lt_trans hlr hr), ci.pts[r]'hr,
        (List.pairwise_iff_getElem.mp pts_sorted) l r (lt_trans hlr hr) hr hlr⟩
  /-- `containedCount[l][r]` equals `|ℐ_{[pts[l], pts[r])}|`. -/
  containedCount_spec : ∀ l r : ℕ, (hlr : l < r) → (hr : r < ci.pts.size) →
    gridTableGet containedCount ci.pts.size l r 0 =
      (induced ℐ (Set.Ico (ci.pts[l]'(lt_trans hlr hr)) (ci.pts[r]'hr))).card
  /-- `coveredList` contains exactly all covered intervals `(l, r)` with no duplicates. -/
  coveredList_nodup : coveredList.Nodup
  coveredList_mem_iff : ∀ p : ℕ × ℕ, p ∈ coveredList ↔
    ∃ (hlr : p.1 < p.2) (hr : p.2 < ci.pts.size),
      IsCoveredInterval ℐ ⟨ci.pts[p.1]'(lt_trans hlr hr), ci.pts[p.2]'hr,
        (List.pairwise_iff_getElem.mp pts_sorted) p.1 p.2 (lt_trans hlr hr) hr hlr⟩
  /-- `coveredList` is in topological order with respect to proper subinterval inclusion:
  if `p` comes before `q` in `coveredList`, then `q` is not a proper subinterval of `p`. -/
  coveredList_topo : coveredList.Pairwise
    (fun p q => ¬ (p.1 ≤ q.1 ∧ q.2 ≤ p.2 ∧ (p.1 < q.1 ∨ q.2 < p.2)))

namespace ValidPreproc

/-- The `EndpointGrid` corresponding to `ci.pts`. -/
@[expose] def toGrid {ℐ ci cl ic cc} (h : ValidPreproc ℐ ci cl ic cc) : EndpointGrid :=
  ⟨ci.pts.toList, h.pts_sorted⟩

theorem toGrid_pts_getElem {ℐ ci cl ic cc} (h : ValidPreproc ℐ ci cl ic cc)
    {i : ℕ} (hi : i < ci.pts.size) :
    h.toGrid.pts[i]'hi = ci.pts[i]'hi :=
  rfl

theorem setOfRuns_decomp {ℐ ci cl ic cc} (h : ValidPreproc ℐ ci cl ic cc)
    {runs : List (ℕ × ℕ)} (hvalid : IsValidCompressedRuns ci.pts.size runs) :
    IsIntervalDecomposition (setOfRuns ci.pts runs)
      (runs.pmap (fun q (hq : q.1 < q.2 ∧ q.2 < ci.pts.size) =>
        h.toGrid.intervalOfIdx q.1 q.2 hq.1 hq.2)
        (fun q hq => (isValidCompressedRuns_iff.mp hvalid).2.2 q hq)) := by
  have hv := isValidCompressedRuns_iff.mp hvalid
  have hpw : (runs.pmap (fun q (hq : q.1 < q.2 ∧ q.2 < ci.pts.size) =>
      h.toGrid.intervalOfIdx q.1 q.2 hq.1 hq.2) (fun q hq => hv.2.2 q hq)).Pairwise
      (fun I J => I.endPt < J.startPt) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.length_pmap] at hi hj
    simp only [List.getElem_pmap]
    have hrel := List.pairwise_iff_getElem.mp hv.2.1 i j hi hj hij
    have hbi := hv.2.2 runs[i] (List.getElem_mem hi)
    have hbj := hv.2.2 runs[j] (List.getElem_mem hj)
    exact h.toGrid.getElem_lt_getElem hbi.2 (lt_trans hbj.1 hbj.2) hrel
  refine isIntervalDecomposition_iff.mpr ⟨hpw, ?_⟩
  ext x
  simp only [mem_setOfRuns, Set.mem_iUnion, exists_prop, List.mem_pmap]
  constructor
  · rintro ⟨q, hq, hx⟩
    have hbd := hv.2.2 q hq
    refine ⟨h.toGrid.intervalOfIdx q.1 q.2 hbd.1 hbd.2, ⟨q, hq, rfl⟩, ?_⟩
    rw [array_getD_eq_getElem ci.pts (lt_trans hbd.1 hbd.2),
      array_getD_eq_getElem ci.pts hbd.2] at hx
    exact hx
  · rintro ⟨_, ⟨q, hq, rfl⟩, hx⟩
    have hbd := hv.2.2 q hq
    refine ⟨q, hq, ?_⟩
    rw [array_getD_eq_getElem ci.pts (lt_trans hbd.1 hbd.2),
      array_getD_eq_getElem ci.pts hbd.2]
    exact hx

theorem compLengthM_ret_eq_intervalSetLength {ℐ ci cl ic cc} (h : ValidPreproc ℐ ci cl ic cc)
    {runs : List (ℕ × ℕ)} (hvalid : IsValidCompressedRuns ci.pts.size runs) :
    (compLengthM ci.pts runs).ret = intervalSetLength (setOfRuns ci.pts runs) := by
  have hv := isValidCompressedRuns_iff.mp hvalid
  rw [compLengthM_ret, intervalSetLength_of_decomp (h.setOfRuns_decomp hvalid)]
  congr 1
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
  have hi : i < runs.length := by simpa using hi₁
  have hbd := hv.2.2 (runs[i]'hi) (List.getElem_mem hi)
  simp only [List.getElem_map, List.getElem_pmap]
  rw [array_getD_eq_getElem ci.pts hbd.2, array_getD_eq_getElem ci.pts (lt_trans hbd.1 hbd.2)]
  rfl

end ValidPreproc

theorem compDiff_decomp {ℐ ci cl ic cc}
    (hpre : ValidPreproc ℐ ci cl ic cc)
    {l r : ℕ} (hlr : l < r) (hr : r < ci.pts.size)
    {runs : List (ℕ × ℕ)} (hvalid : IsValidCompressedRuns ci.pts.size runs)
    (hin : ∀ q ∈ runs, l ≤ q.1 ∧ q.2 ≤ r) :
    let comps := (compDiffM l r runs).ret
    (∀ q ∈ comps, l ≤ q.1 ∧ q.1 < q.2 ∧ q.2 ≤ r) ∧
    IsIntervalDecomposition ((hpre.toGrid.intervalOfIdx l r hlr hr).toSet \ setOfRuns ci.pts runs)
      (comps.pmap (fun q (hq : q.1 < q.2 ∧ q.2 < ci.pts.size) =>
        hpre.toGrid.intervalOfIdx q.1 q.2 hq.1 hq.2)
        (fun q hq => by
          have hv := isValidCompressedRuns_iff.mp hvalid
          have hspec := compDiffAuxM_spec l r runs hv.2.1 (fun q' hq' =>
            ⟨(hin q' hq').1, (hv.2.2 q' hq').1, (hin q' hq').2⟩)
          have hq' := hspec.2.2.1 q hq
          exact ⟨hq'.2.1, lt_of_le_of_lt hq'.2.2 hr⟩)) := by
  have hv := isValidCompressedRuns_iff.mp hvalid
  have hspec := compDiffAuxM_spec l r runs hv.2.1 (fun q hq =>
    ⟨(hin q hq).1, (hv.2.2 q hq).1, (hin q hq).2⟩)
  set comps := (compDiffM l r runs).ret
  refine ⟨hspec.2.2.1, ?_⟩
  have hpw : (comps.pmap (fun q (hq : q.1 < q.2 ∧ q.2 < ci.pts.size) =>
      hpre.toGrid.intervalOfIdx q.1 q.2 hq.1 hq.2)
      (fun q hq => ⟨(hspec.2.2.1 q hq).2.1, lt_of_le_of_lt (hspec.2.2.1 q hq).2.2 hr⟩)).Pairwise
      (fun I J => I.endPt < J.startPt) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.length_pmap] at hi hj
    simp only [List.getElem_pmap]
    have hrel := List.pairwise_iff_getElem.mp hspec.2.1 i j hi hj hij
    have hbi := hspec.2.2.1 comps[i] (List.getElem_mem hi)
    have hbj := hspec.2.2.1 comps[j] (List.getElem_mem hj)
    exact hpre.toGrid.getElem_lt_getElem (lt_of_le_of_lt hbi.2.2 hr)
      (lt_trans hbj.2.1 (lt_of_le_of_lt hbj.2.2 hr)) hrel
  refine isIntervalDecomposition_iff.mpr ⟨hpw, ?_⟩
  have hE_mask : setOfRuns ci.pts runs =
      hpre.toGrid.setOfMask (Finset.univ.filter fun k =>
        ∃ q ∈ runs, q.1 ≤ k.val ∧ k.val < q.2) := by
    ext x
    rw [hpre.toGrid.mem_setOfMask, mem_setOfRuns]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨q, hq, hx⟩
      have hbd := hv.2.2 q hq
      rw [array_getD_eq_getElem ci.pts (lt_trans hbd.1 hbd.2),
        array_getD_eq_getElem ci.pts hbd.2] at hx
      have hx' : x ∈ hpre.toGrid.setOfMask (hpre.toGrid.maskOfIdx q.1 q.2) := by
        rw [hpre.toGrid.setOfMask_maskOfIdx hbd.1 hbd.2]; exact hx
      obtain ⟨k, hk, hxk⟩ := hpre.toGrid.mem_setOfMask.mp hx'
      obtain ⟨h1k, h2k⟩ := hpre.toGrid.mem_maskOfIdx.mp hk
      exact ⟨k, ⟨q, hq, h1k, h2k⟩, hxk⟩
    · rintro ⟨k, ⟨q, hq, h1k, h2k⟩, hxk⟩
      have hbd := hv.2.2 q hq
      have hx' : x ∈ (hpre.toGrid.intervalOfIdx q.1 q.2 hbd.1 hbd.2).toSet := by
        rw [← hpre.toGrid.setOfMask_maskOfIdx hbd.1 hbd.2]
        exact hpre.toGrid.mem_setOfMask.mpr ⟨k, hpre.toGrid.mem_maskOfIdx.mpr ⟨h1k, h2k⟩, hxk⟩
      refine ⟨q, hq, ?_⟩
      rw [array_getD_eq_getElem ci.pts (lt_trans hbd.1 hbd.2),
        array_getD_eq_getElem ci.pts hbd.2]
      exact hx'
  have hComps_mask : (⋃ I ∈ comps.pmap (fun q (hq : q.1 < q.2 ∧ q.2 < ci.pts.size) =>
        hpre.toGrid.intervalOfIdx q.1 q.2 hq.1 hq.2)
        (fun q hq => ⟨(hspec.2.2.1 q hq).2.1, lt_of_le_of_lt (hspec.2.2.1 q hq).2.2 hr⟩),
        I.toSet) =
      hpre.toGrid.setOfMask (Finset.univ.filter fun k =>
        ∃ p ∈ comps, p.1 ≤ k.val ∧ k.val < p.2) := by
    ext x
    rw [hpre.toGrid.mem_setOfMask]
    simp only [Set.mem_iUnion, exists_prop, List.mem_pmap, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, hx⟩
      have hbd := hspec.2.2.1 p hp
      rw [← hpre.toGrid.setOfMask_maskOfIdx hbd.2.1 (lt_of_le_of_lt hbd.2.2 hr)] at hx
      obtain ⟨k, hk, hxk⟩ := hpre.toGrid.mem_setOfMask.mp hx
      obtain ⟨h1k, h2k⟩ := hpre.toGrid.mem_maskOfIdx.mp hk
      exact ⟨k, ⟨p, hp, h1k, h2k⟩, hxk⟩
    · rintro ⟨k, ⟨p, hp, h1k, h2k⟩, hxk⟩
      have hbd := hspec.2.2.1 p hp
      refine ⟨hpre.toGrid.intervalOfIdx p.1 p.2 hbd.2.1 (lt_of_le_of_lt hbd.2.2 hr),
        ⟨p, hp, rfl⟩, ?_⟩
      rw [← hpre.toGrid.setOfMask_maskOfIdx hbd.2.1 (lt_of_le_of_lt hbd.2.2 hr)]
      exact hpre.toGrid.mem_setOfMask.mpr ⟨k, hpre.toGrid.mem_maskOfIdx.mpr ⟨h1k, h2k⟩, hxk⟩
  rw [hComps_mask, hE_mask, ← hpre.toGrid.setOfMask_maskOfIdx hlr hr,
    ← hpre.toGrid.setOfMask_sdiff]
  congr 1
  ext k
  simp only [Finset.mem_sdiff, hpre.toGrid.mem_maskOfIdx, Finset.mem_filter, Finset.mem_univ,
    true_and, not_exists, not_and]
  simpa [comps, compDiffM, and_assoc, not_and] using hspec.2.2.2 k.val

theorem algInnerComponentsM_spec (m : ℕ) (isCovered : Array Bool)
    (containedCount : Array ℕ) (tbl : Array (Option ℝ)) (comps : List (ℕ × ℕ)) (k0 : ℕ) (ω0 : ℝ) :
    (∀ res, (algInnerComponentsM m isCovered containedCount tbl comps k0 ω0).ret = some res →
      (∀ q ∈ comps, gridTableGet isCovered m q.1 q.2 false = true ∧
        ∃ v, gridTableGet tbl m q.1 q.2 none = some v) ∧
      res.1 = k0 - (comps.map (fun q => gridTableGet containedCount m q.1 q.2 0)).sum ∧
      res.2 = ω0 + (comps.map (fun q => (gridTableGet tbl m q.1 q.2 none).getD 0)).sum) ∧
    ((∀ q ∈ comps, gridTableGet isCovered m q.1 q.2 false = true ∧
        ∃ v, gridTableGet tbl m q.1 q.2 none = some v) →
      ∃ res, (algInnerComponentsM m isCovered containedCount tbl comps k0 ω0).ret = some res) := by
  induction comps generalizing k0 ω0 with
  | nil =>
    refine ⟨fun res hres => ?_, fun _ => ⟨(k0, ω0), by simp [algInnerComponentsM]⟩⟩
    simp only [algInnerComponentsM, TimeM.ret_bind, TimeM.ret_pure, Option.some.injEq] at hres
    subst hres
    simp
  | cons q rest ih =>
    rcases q with ⟨a, b⟩
    constructor
    · intro res hres
      unfold algInnerComponentsM at hres
      simp only [TimeM.ret_bind] at hres
      by_cases hcov : gridTableGet isCovered m a b false = true
      · simp only [hcov, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hres
        cases hv : gridTableGet tbl m a b none with
        | none => simp [hv] at hres
        | some v =>
          simp only [hv] at hres
          obtain ⟨hall, hk, hω⟩ := (ih (k0 - gridTableGet containedCount m a b 0) (ω0 + v)).1
            res hres
          refine ⟨?_, ?_, ?_⟩
          · intro q' hq'
            rcases List.mem_cons.mp hq' with rfl | hq'
            · exact ⟨hcov, v, hv⟩
            · exact hall q' hq'
          · rw [hk, List.map_cons, List.sum_cons, Nat.sub_sub]
          · rw [hω, List.map_cons, List.sum_cons, hv]
            simp only [Option.getD_some]
            ring
      · have hf : gridTableGet isCovered m a b false = false := Bool.eq_false_iff.mpr hcov
        simp [hf] at hres
    · intro hall
      obtain ⟨hcov, v, hv⟩ := hall (a, b) List.mem_cons_self
      obtain ⟨res, hres⟩ := (ih (k0 - gridTableGet containedCount m a b 0) (ω0 + v)).2
        (fun q' hq' => hall q' (List.mem_cons_of_mem _ hq'))
      refine ⟨res, ?_⟩
      unfold algInnerComponentsM
      simp only [TimeM.ret_bind, hcov, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hv]
      exact hres

theorem optMin_spec (b c : Option ℝ) :
    (∀ v, optMin b c = some v → b = some v ∨ c = some v) ∧
    (∀ x, b = some x → ∃ v, optMin b c = some v ∧ v ≤ x) ∧
    (∀ y, c = some y → ∃ v, optMin b c = some v ∧ v ≤ y) := by
  cases b <;> cases c <;> simp [optMin, le_total]

theorem algForExposedM_spec (pts : Array ℝ) (intervals : List CompressedInterval)
    (isCovered : Array Bool) (containedCount : Array ℕ) (tbl : Array (Option ℝ))
    (f : ℝ → ℝ) (l r : ℕ) (es : List (List (ℕ × ℕ))) (best : Option ℝ) :
    (∀ v, (algForExposedM pts intervals isCovered containedCount tbl f l r es best).ret =
        some v → best = some v ∨ ∃ runs ∈ es,
          (algEvalCandidateM pts intervals isCovered containedCount tbl f l r runs).ret =
            some v) ∧
    (∀ runs ∈ es, ∀ y,
      (algEvalCandidateM pts intervals isCovered containedCount tbl f l r runs).ret =
        some y →
      ∃ v, (algForExposedM pts intervals isCovered containedCount tbl f l r es best).ret =
        some v ∧ v ≤ y) := by
  induction es generalizing best with
  | nil => simp [algForExposedM]
  | cons runs rest ih =>
    unfold algForExposedM
    simp only [TimeM.ret_bind]
    set cand := (algEvalCandidateM pts intervals isCovered containedCount tbl f l r runs).ret
    have hih := ih (optMin best cand)
    constructor
    · intro v hv
      rcases hih.1 v hv with hmin | ⟨r', hr', hval⟩
      · rcases (optMin_spec best cand).1 v hmin with hb | hc
        · exact Or.inl hb
        · exact Or.inr ⟨runs, List.mem_cons_self, hc⟩
      · exact Or.inr ⟨r', List.mem_cons_of_mem _ hr', hval⟩
    · intro r' hr' y hy
      rcases List.mem_cons.mp hr' with rfl | hr'
      · obtain ⟨w, hw_eq, hw_le⟩ := (optMin_spec best cand).2.2 y hy
        have hbest_le : ∀ (rs : List (List (ℕ × ℕ))) (b : Option ℝ) (x : ℝ), b = some x →
            ∃ v, (algForExposedM pts intervals isCovered containedCount tbl f l r rs b).ret =
              some v ∧ v ≤ x := by
          intro rs
          induction rs with
          | nil => intro b x hb; exact ⟨x, by simpa [algForExposedM] using hb, le_refl _⟩
          | cons r1 r2 ih2 =>
            intro b x hb
            unfold algForExposedM
            simp only [TimeM.ret_bind]
            obtain ⟨u, hu_eq, hu_le⟩ := (optMin_spec b _).2.1 x hb
            obtain ⟨v, hv_eq, hv_le⟩ := ih2 _ u hu_eq
            exact ⟨v, hv_eq, le_trans hv_le hu_le⟩
        obtain ⟨v, hv_eq, hv_le⟩ := hbest_le rest (optMin best cand) w hw_eq
        exact ⟨v, hv_eq, le_trans hv_le hw_le⟩
      · exact hih.2 r' hr' y hy

/-- Recursive state-carrying loop helper for `algLiteralLine625Step`. -/
@[expose] def algLiteralLine625StepGo (f : ℝ → ℝ) (k : ℕ) (best : Option ℝ) :
    List (ℝ × List (ℕ × ℝ)) → Option ℝ
  | [] => best
  | (lenE, comps) :: rest =>
    let (k', ω') := comps.foldl (fun (acc : ℕ × ℝ) (c : ℕ × ℝ) =>
      (acc.1 - c.1, acc.2 + c.2)) (k, f lenE)
    let ω := ω' + (k' : ℝ) * f 0
    algLiteralLine625StepGo f k' (optMin best (some ω)) rest

/-- Literal transcription of Algorithm 1's inner loop at `main.tex:625-641`, where `k ← |ℐ_C| - 1`
is initialized once *before* the `ForEach E ∈ ℰ_ℐ` loop and mutated across iterations. -/
@[expose] def algLiteralLine625Step (k0 : ℕ) (f : ℝ → ℝ)
    (candidates : List (ℝ × List (ℕ × ℝ))) : Option ℝ :=
  algLiteralLine625StepGo f k0 none candidates

theorem algLiteralLine625Step_eq (k0 : ℕ) (f : ℝ → ℝ)
    (candidates : List (ℝ × List (ℕ × ℝ))) :
    algLiteralLine625Step k0 f candidates = algLiteralLine625StepGo f k0 none candidates :=
  rfl

theorem algLiteralLine625StepGo_nil (f : ℝ → ℝ) (k : ℕ) (best : Option ℝ) :
    algLiteralLine625StepGo f k best [] = best :=
  rfl

theorem algLiteralLine625StepGo_cons (f : ℝ → ℝ) (k : ℕ) (best : Option ℝ)
    (lenE : ℝ) (comps : List (ℕ × ℝ)) (rest : List (ℝ × List (ℕ × ℝ))) :
    algLiteralLine625StepGo f k best ((lenE, comps) :: rest) =
      let (k', ω') := comps.foldl (fun (acc : ℕ × ℝ) (c : ℕ × ℝ) =>
        (acc.1 - c.1, acc.2 + c.2)) (k, f lenE)
      let ω := ω' + (k' : ℝ) * f 0
      algLiteralLine625StepGo f k' (optMin best (some ω)) rest :=
  rfl

end Papers.arxiv_2604_24237
