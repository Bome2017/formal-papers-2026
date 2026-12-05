module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Bertschinger, Henry Förster, Fabian
   Klute, Irene Parada, Patrick Schnider, Birgit Vogtenhuber, "Bowties and Hourglasses:
   Intersections of Double-Wedges (or Stabbing and Avoiding Line Segments)", arXiv:2604.23330,
   https://arxiv.org/abs/2604.23330. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import CslibFrontier.Computability.GenericRAM.Algebraic
public import Papers.arxiv_2604_23330.Defs
public import Papers.arxiv_2604_23330.RealRAMCore
public import Papers.arxiv_2604_23330.RealRAMSort
public import Papers.arxiv_2604_23330.ThreeSumGeom
public import Papers.arxiv_2604_23330.ThreeSumRAM1

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Real-RAM Row Partitioning and Sorting Gadgets (`ThreeSumRAM2`)

Defines the shared caller-saved register layout (`gbN..gbTotal`), pure list helpers
(`rowShiftList`, `prefixMaxShift`, `dedupSorted`, `SegsAtMem`, `rowAvoidSegs_getElem`), and the
first two modular `RCode 24` gadgets used in the `O(n log n)` Real-RAM reductions from `GeomBase`:

1. `rPartitionRows`: partitions `encodeGeomBase U` into three `+1`-shifted row arrays in
   `[2n+1, 5n+1)` and computes `X = max(1, max_{p ∈ U} (p.1 + 1))`.
2. `rSortRow`: invokes `rMergeSort` (`RealRAMSort`) on a row array using scratch `[5n+1, 6n+1)`.
-/

public section

namespace Papers.arxiv_2604_23330

open Cslib.GenericRAM

/-! ### Part 1: Shared Caller-Saved Register Map & Pure List Helpers -/

/-- Caller-saved register `16` holding the GeomBase instance size `n = |U|`. -/
abbrev gbN : Fin 24 := 16
/-- Caller-saved register `17` holding the current row-0 list length. -/
abbrev gbL0 : Fin 24 := 17
/-- Caller-saved register `18` holding the current row-1 list length. -/
abbrev gbL1 : Fin 24 := 18
/-- Caller-saved register `19` holding the current row-2 list length. -/
abbrev gbL2 : Fin 24 := 19
/-- Caller-saved register `20` holding the maximum shifted x-coordinate `X`. -/
abbrev gbX : Fin 24 := 20
/-- Caller-saved register `21` holding the output buffer base address `6 * n + 40`. -/
abbrev gbOutBase : Fin 24 := 21
/-- Caller-saved register `22` holding the output buffer write cursor. -/
abbrev gbOutPtr : Fin 24 := 22
/-- Caller-saved register `23` holding the total emitted segment count. -/
abbrev gbTotal : Fin 24 := 23

/-- Shifted `+1` x-coordinates of points in `U` on row `j ∈ Fin 3`. -/
@[expose] def rowShiftList (U : List (ℕ × Fin 3)) (j : Fin 3) : List ℕ :=
  (U.filter fun p ↦ decide (p.2 = j)).map fun p ↦ p.1 + 1

theorem rowShiftList_nil (j : Fin 3) : rowShiftList [] j = [] := rfl

theorem rowShiftList_append (U V : List (ℕ × Fin 3)) (j : Fin 3) :
    rowShiftList (U ++ V) j = rowShiftList U j ++ rowShiftList V j := by
  simp [rowShiftList, List.filter_append, List.map_append]

theorem rowShiftList_take_succ (U : List (ℕ × Fin 3)) {i : ℕ} (hi : i < U.length) (j : Fin 3) :
    rowShiftList (U.take (i + 1)) j =
      if U[i].2 = j then rowShiftList (U.take i) j ++ [U[i].1 + 1]
      else rowShiftList (U.take i) j := by
  rw [List.take_succ_eq_append_getElem hi, rowShiftList_append]
  by_cases h : U[i].2 = j <;> simp [rowShiftList, h]

theorem rowShiftList_length_sum (U : List (ℕ × Fin 3)) :
    (rowShiftList U 0).length + (rowShiftList U 1).length + (rowShiftList U 2).length =
      U.length := by
  induction U with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨x, y⟩
    fin_cases y <;> simp [rowShiftList] at ih ⊢ <;> omega

theorem mem_rowShiftList_iff (U : List (ℕ × Fin 3)) (j : Fin 3) (x : ℕ) :
    x ∈ rowShiftList U j ↔ ∃ a, (a, j) ∈ U ∧ x = a + 1 := by
  simp only [rowShiftList, List.mem_map, List.mem_filter, decide_eq_true_eq, Prod.exists]
  constructor
  · rintro ⟨a, y, ⟨hmem, rfl⟩, rfl⟩; exact ⟨a, hmem, rfl⟩
  · rintro ⟨a, hmem, rfl⟩; exact ⟨a, j, ⟨hmem, rfl⟩, rfl⟩

/-- Running maximum of `1` and `{p.1 + 1 | p ∈ U.take i}`. -/
@[expose] def prefixMaxShift (U : List (ℕ × Fin 3)) (i : ℕ) : ℕ :=
  (U.take i).foldl (fun acc p ↦ max acc (p.1 + 1)) 1

theorem prefixMaxShift_zero (U : List (ℕ × Fin 3)) : prefixMaxShift U 0 = 1 := rfl

theorem prefixMaxShift_succ (U : List (ℕ × Fin 3)) {i : ℕ} (hi : i < U.length) :
    prefixMaxShift U (i + 1) = max (prefixMaxShift U i) (U[i].1 + 1) := by
  simp only [prefixMaxShift, List.take_succ_eq_append_getElem hi, List.foldl_append,
    List.foldl_cons, List.foldl_nil]

theorem one_le_prefixMaxShift (U : List (ℕ × Fin 3)) (i : ℕ) : 1 ≤ prefixMaxShift U i := by
  have haux : ∀ (L : List (ℕ × Fin 3)) (init : ℕ), init ≤ L.foldl (fun acc p ↦ max acc (p.1 + 1))
      init := by
    intro L; induction L with
    | nil => intro init; exact le_rfl
    | cons p ps ih =>
      intro init; simp only [List.foldl_cons]
      exact (le_max_left init (p.1 + 1)).trans (ih _)
  exact haux (U.take i) 1

theorem mem_le_prefixMaxShift (U : List (ℕ × Fin 3)) :
    ∀ p ∈ U, p.1 + 1 ≤ prefixMaxShift U U.length := by
  have haux : ∀ (L : List (ℕ × Fin 3)) (init : ℕ) (p : ℕ × Fin 3), p ∈ L →
      p.1 + 1 ≤ L.foldl (fun acc q ↦ max acc (q.1 + 1)) init := by
    intro L; induction L with
    | nil => intro _ _ h; cases h
    | cons q qs ih =>
      intro init p hp
      simp only [List.foldl_cons]
      rcases List.mem_cons.1 hp with rfl | hm
      · have hge : ∀ (T : List (ℕ × Fin 3)) (a : ℕ),
            a ≤ T.foldl (fun acc r ↦ max acc (r.1 + 1)) a := by
          intro T; induction T with
          | nil => intro _; exact le_rfl
          | cons r rs ihr =>
            intro a; simp only [List.foldl_cons]
            exact (le_max_left a _).trans (ihr _)
        exact (le_max_right init (p.1 + 1)).trans (hge qs _)
      · exact ih _ p hm
  intro p hp
  simpa only [prefixMaxShift, List.take_length] using haux U 1 p hp

/-- Single step of in-place deduplication on a sorted `List ℕ`. -/
@[expose] def dedupStep (acc : List ℕ) (x : ℕ) : List ℕ :=
  match acc.getLast? with
  | none => [x]
  | some prev => if prev < x then acc ++ [x] else acc

@[simp] theorem dedupStep_nil (x : ℕ) : dedupStep [] x = [x] := rfl

theorem dedupStep_of_getLast?_none {acc : List ℕ} {x : ℕ} (h : acc.getLast? = none) :
    dedupStep acc x = [x] := by
  simp [dedupStep, h]

theorem dedupStep_of_getLast?_some {acc : List ℕ} {prev x : ℕ} (h : acc.getLast? = some prev) :
    dedupStep acc x = if prev < x then acc ++ [x] else acc := by
  simp [dedupStep, h]

/-- Deduplication of a sorted `List ℕ` matching the in-place Real-RAM scan `rDedupRow`. -/
@[expose] def dedupSorted (S : List ℕ) : List ℕ :=
  S.foldl dedupStep []

@[simp] theorem dedupSorted_nil : dedupSorted [] = [] := rfl
@[simp] theorem dedupSorted_singleton (x : ℕ) : dedupSorted [x] = [x] := rfl

theorem dedupSorted_take_succ (S : List ℕ) {i : ℕ} (hi : i < S.length) :
    dedupSorted (S.take (i + 1)) = dedupStep (dedupSorted (S.take i)) S[i] := by
  simp only [dedupSorted, List.take_succ_eq_append_getElem hi, List.foldl_append, List.foldl_cons,
    List.foldl_nil]

theorem dedupSorted_props (S : List ℕ) (hS : S.Pairwise (· ≤ ·)) :
    (dedupSorted S).Pairwise (· < ·) ∧
    (dedupSorted S).length ≤ S.length ∧
    (∀ x, x ∈ dedupSorted S ↔ x ∈ S) := by
  have haux : ∀ (i : ℕ) (hi : i ≤ S.length),
      let acc := dedupSorted (S.take i)
      acc.Pairwise (· < ·) ∧ acc.length ≤ i ∧
      (∀ x, x ∈ acc ↔ x ∈ S.take i) ∧
      (∀ hne : acc ≠ [], ∀ j, i ≤ j → (hj : j < S.length) → acc.getLast hne ≤ S[j]'hj) := by
    intro i
    induction i with
    | zero =>
      intro _; refine ⟨by simp [dedupSorted], by simp [dedupSorted], by simp [dedupSorted],
        fun hne ↦ absurd rfl hne⟩
    | succ i ih =>
      intro hi
      obtain ⟨hpw, hlen, hmem, hlast⟩ := ih (by omega)
      set acc := dedupSorted (S.take i)
      have hhi : i < S.length := by omega
      have hstep : dedupSorted (S.take (i + 1)) = dedupStep acc (S[i]'hhi) :=
        dedupSorted_take_succ S hhi
      have htake : S.take (i + 1) = S.take i ++ [S[i]'hhi] := List.take_succ_eq_append_getElem hhi
      cases hacc : acc with
      | nil =>
        have hEq : dedupSorted (S.take (i + 1)) = [S[i]'hhi] := by
          rw [hstep, hacc]; rfl
        rw [hEq]
        refine ⟨by simp, by simp, fun x ↦ ?_, fun _ j hj1 hj2 ↦ ?_⟩
        · rw [htake, List.mem_append, List.mem_singleton]
          have hnil : S.take i = [] := by
            cases ht : S.take i with
            | nil => rfl
            | cons a as =>
              have := (hmem a).2 (by rw [ht]; exact List.mem_cons_self)
              rw [hacc] at this; cases this
          simp [hnil]
        · simp only [List.getLast_singleton]
          rcases eq_or_lt_of_le (show i ≤ j by omega) with rfl | hlt
          · exact le_rfl
          · exact (List.pairwise_iff_getElem.1 hS) i j hhi hj2 hlt
      | cons a as =>
        have hne : acc ≠ [] := by rw [hacc]; simp
        have hgl : acc.getLast? = some (acc.getLast hne) := List.getLast?_eq_some_getLast hne
        have hle_i : acc.getLast hne ≤ S[i]'hhi := hlast hne i le_rfl hhi
        by_cases hlt : acc.getLast hne < S[i]'hhi
        · have hEq : dedupSorted (S.take (i + 1)) = acc ++ [S[i]'hhi] := by
            rw [hstep, dedupStep, hgl]; simp [hlt]
          rw [hEq]
          refine ⟨?_, ?_, fun x ↦ ?_, fun _ j hj1 hj2 ↦ ?_⟩
          · rw [List.pairwise_append]
            refine ⟨hpw, by simp, fun y hy z hz ↦ ?_⟩
            simp only [List.mem_singleton] at hz; subst hz
            have hy_le : y ≤ acc.getLast hne := by
              obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hy
              by_cases hkeq : k = acc.length - 1
              · rw [List.getLast_eq_getElem]; simp [hkeq]
              · have hklt : k < acc.length - 1 := by omega
                rw [List.getLast_eq_getElem]
                exact ((List.pairwise_iff_getElem.1 hpw) k (acc.length - 1) hk (by omega) hklt).le
            exact lt_of_le_of_lt hy_le hlt
          · simp only [List.length_append, List.length_singleton]; omega
          · rw [htake, List.mem_append, List.mem_append, hmem]
          · simp only [List.getLast_append_singleton]
            exact (List.pairwise_iff_getElem.1 hS) i j hhi hj2 (by omega)
        · have heq : acc.getLast hne = S[i]'hhi := le_antisymm hle_i (not_lt.1 hlt)
          have hEq : dedupSorted (S.take (i + 1)) = acc := by
            rw [hstep, dedupStep, hgl]; simp [hlt]
          rw [hEq]
          refine ⟨hpw, by omega, fun x ↦ ?_, fun hne' j hj1 hj2 ↦ hlast hne' j (by omega) hj2⟩
          rw [htake, List.mem_append, List.mem_singleton, hmem]
          constructor
          · exact Or.inl
          · rintro (h1 | rfl)
            · exact h1
            · rw [← heq]; exact (hmem _).1 (List.getLast_mem hne)
  obtain ⟨h1, h2, h3, _⟩ := haux S.length le_rfl
  rw [List.take_length] at h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- Predicate asserting that `L : List Segment2D` is stored contiguously as 4 reals per segment
`(p_x, p_y, q_x, q_y)` starting at `mem[base]`. -/
@[expose] def SegsAtMem (mem : ℕ → ℕ ⊕ ℝ) (base : ℕ) (L : List Segment2D) : Prop :=
  ∀ (k : ℕ) (hk : k < L.length),
    mem (base + 4 * k) = .inr (L[k].p 0) ∧
    mem (base + 4 * k + 1) = .inr (L[k].p 1) ∧
    mem (base + 4 * k + 2) = .inr (L[k].q 0) ∧
    mem (base + 4 * k + 3) = .inr (L[k].q 1)

theorem segsAtMem_append {mem : ℕ → ℕ ⊕ ℝ} {base : ℕ} {L₁ L₂ : List Segment2D} :
    SegsAtMem mem base (L₁ ++ L₂) ↔
      SegsAtMem mem base L₁ ∧ SegsAtMem mem (base + 4 * L₁.length) L₂ := by
  constructor
  · intro h
    refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · have h1 := h k (by simp; omega)
      simpa only [List.getElem_append_left hk] using h1
    · have h1 := h (L₁.length + k) (by simp; omega)
      have hidx : (L₁ ++ L₂)[L₁.length + k]'(by simp; omega) = L₂[k]'hk := by
        rw [List.getElem_append_right (by omega)]; simp
      rw [hidx] at h1
      simpa only [show base + 4 * (L₁.length + k) = base + 4 * L₁.length + 4 * k by omega] using h1
  · rintro ⟨h1, h2⟩ k hk
    by_cases hk1 : k < L₁.length
    · simpa only [List.getElem_append_left hk1] using h1 k hk1
    · have hk2 : k - L₁.length < L₂.length := by simp at hk; omega
      have hidx : (L₁ ++ L₂)[k]'hk = L₂[k - L₁.length]'hk2 := by
        rw [List.getElem_append_right (by omega)]
      rw [hidx]
      have h2' := h2 (k - L₁.length) hk2
      simpa only [show base + 4 * L₁.length + 4 * (k - L₁.length) = base + 4 * k by omega] using h2'

private theorem rowGapSegs_length' (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε ≤ 1 / 4) (X : ℕ) (y : ℝ) :
    ∀ (prev : ℕ) (rest : List ℕ) (hpw : (prev :: rest).Pairwise (· < ·))
      (hB : ∀ x ∈ prev :: rest, x ≤ X),
      (rowGapSegs ε hε0 hε4 X y prev rest hpw hB).length = rest.length + 1
  | _, [], _, _ => rfl
  | prev, nxt :: tail, hpw, hB => by
    simp only [rowGapSegs, List.length_cons]
    exact congrArg (· + 1) (rowGapSegs_length' ε hε0 hε4 X y nxt tail _ _)

/-- Element-wise coordinates of `rowAvoidSegs` matching the single-loop emitter `rEmitRowSegs`. -/
theorem rowAvoidSegs_getElem (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε ≤ 1 / 4) (X : ℕ) (y : ℝ)
    (R : List ℕ) (hpw : R.Pairwise (· < ·)) (hB : ∀ x ∈ R, 1 ≤ x ∧ x ≤ X) :
    let segs := rowAvoidSegs ε hε0 hε4 X y R hpw hB
    (∀ (k : ℕ) (hk : k < R.length),
      let leftX : ℝ := if h0 : k = 0 then -1 else (R[k - 1]'(by omega) : ℝ) + ε
      (segs[k]'(by rw [rowAvoidSegs_length]; omega)).p 0 = leftX ∧
      (segs[k]'(by rw [rowAvoidSegs_length]; omega)).p 1 = y ∧
      (segs[k]'(by rw [rowAvoidSegs_length]; omega)).q 0 = (R[k]'hk : ℝ) - ε ∧
      (segs[k]'(by rw [rowAvoidSegs_length]; omega)).q 1 = y) ∧
    (let lastLeft : ℝ := if h0 : R.length = 0 then -1 else (R[R.length - 1]'(by omega) : ℝ) + ε
     (segs[R.length]'(by rw [rowAvoidSegs_length]; omega)).p 0 = lastLeft ∧
     (segs[R.length]'(by rw [rowAvoidSegs_length]; omega)).p 1 = y ∧
     (segs[R.length]'(by rw [rowAvoidSegs_length]; omega)).q 0 = (X : ℝ) + 2 ∧
     (segs[R.length]'(by rw [rowAvoidSegs_length]; omega)).q 1 = y) := by
  have hgap : ∀ (rest : List ℕ) (prev : ℕ) (hpw' : (prev :: rest).Pairwise (· < ·))
      (hB' : ∀ x ∈ prev :: rest, x ≤ X),
      let gs := rowGapSegs ε hε0 hε4 X y prev rest hpw' hB'
      (∀ (k : ℕ) (hk : k < rest.length),
        let leftX : ℝ := if h0 : k = 0 then (prev : ℝ) + ε else (rest[k - 1]'(by omega) : ℝ) + ε
        (gs[k]'(by rw [rowGapSegs_length']; omega)).p 0 = leftX ∧
        (gs[k]'(by rw [rowGapSegs_length']; omega)).p 1 = y ∧
        (gs[k]'(by rw [rowGapSegs_length']; omega)).q 0 = (rest[k]'hk : ℝ) - ε ∧
        (gs[k]'(by rw [rowGapSegs_length']; omega)).q 1 = y) ∧
      (let lastLeft : ℝ := if h0 : rest.length = 0 then (prev : ℝ) + ε
          else (rest[rest.length - 1]'(by omega) : ℝ) + ε;
        (gs[rest.length]'(by rw [rowGapSegs_length']; omega)).p 0 = lastLeft ∧
        (gs[rest.length]'(by rw [rowGapSegs_length']; omega)).p 1 = y ∧
        (gs[rest.length]'(by rw [rowGapSegs_length']; omega)).q 0 = (X : ℝ) + 2 ∧
        (gs[rest.length]'(by rw [rowGapSegs_length']; omega)).q 1 = y) := by
    intro rest
    induction rest with
    | nil =>
      intro prev hpw' hB'
      refine ⟨fun k hk ↦ (by cases hk), ?_⟩
      simp [rowGapSegs_nil]
    | cons nxt tail ih =>
      intro prev hpw' hB'
      obtain ⟨h1, h2⟩ := ih nxt (List.pairwise_cons.1 hpw').2
        (fun x hx ↦ hB' x (List.mem_cons_of_mem prev hx))
      refine ⟨fun k hk ↦ ?_, ?_⟩
      · cases k with
        | zero => simp [rowGapSegs_cons]
        | succ k =>
          have hk' : k < tail.length := by simpa using hk
          have h1k := h1 k hk'
          cases k with
          | zero => simpa [rowGapSegs_cons] using h1k
          | succ k => simpa [rowGapSegs_cons] using h1k
      · cases tail with
        | nil => simpa [rowGapSegs_cons] using h2
        | cons z zs => simpa [rowGapSegs_cons] using h2
  cases R with
  | nil =>
    refine ⟨fun k hk ↦ (by cases hk), ?_⟩
    simp [rowAvoidSegs_nil]
  | cons x₀ rest =>
    obtain ⟨hg1, hg2⟩ := hgap rest x₀ hpw (fun x hx ↦ (hB x hx).2)
    refine ⟨fun k hk ↦ ?_, ?_⟩
    · cases k with
      | zero => simp [rowAvoidSegs_cons]
      | succ k =>
        have hk' : k < rest.length := by simpa using hk
        have h1k := hg1 k hk'
        cases k with
        | zero => simpa [rowAvoidSegs_cons] using h1k
        | succ k => simpa [rowAvoidSegs_cons] using h1k
    · cases rest with
      | nil => simpa [rowAvoidSegs_cons] using hg2
      | cons z zs => simpa [rowAvoidSegs_cons] using hg2

/-! ### Part 2: Gadget 1 — `rPartitionRows` (`O(n)`) -/

private abbrev ptI : Fin 24 := 0
private abbrev ptAddr : Fin 24 := 1
private abbrev ptB0 : Fin 24 := 2
private abbrev ptB1 : Fin 24 := 3
private abbrev ptB2 : Fin 24 := 4
private abbrev ptOneW : Fin 24 := 5
private abbrev ptTwoW : Fin 24 := 6
private abbrev ptThreeW : Fin 24 := 7
private abbrev ptFourW : Fin 24 := 8
private abbrev ptZeroW : Fin 24 := 9
private abbrev ptZeroR : Fin 24 := 10
private abbrev ptOneR : Fin 24 := 11
private abbrev ptVx : Fin 24 := 12
private abbrev ptVy : Fin 24 := 13
private abbrev ptTmp : Fin 24 := 14

private def rPartInit : RCode 24 :=
  rSeqList [
    rConstW ptZeroW 0, rLoad gbN ptZeroW,
    rConstW ptOneW 1, rConstW ptTwoW 2, rConstW ptThreeW 3, rConstW ptFourW 4,
    rWordMul ptB0 ptTwoW gbN, rWordAdd ptB0 ptB0 ptOneW,
    rWordMul ptB1 ptThreeW gbN, rWordAdd ptB1 ptB1 ptOneW,
    rWordMul ptB2 ptFourW gbN, rWordAdd ptB2 ptB2 ptOneW,
    rConstW gbL0 0, rConstW gbL1 0, rConstW gbL2 0,
    rConstQ ptZeroR 0, rConstQ ptOneR 1, rConstQ gbX 1, rConstW ptI 0]

private def rPartRow0 : RCode 24 :=
  rSeqList [rWordAdd ptTmp ptB0 gbL0, rStore ptTmp ptVx, rWordAdd gbL0 gbL0 ptOneW]

private def rPartRow1 : RCode 24 :=
  rSeqList [rWordAdd ptTmp ptB1 gbL1, rStore ptTmp ptVx, rWordAdd gbL1 gbL1 ptOneW]

private def rPartRow2 : RCode 24 :=
  rSeqList [rWordAdd ptTmp ptB2 gbL2, rStore ptTmp ptVx, rWordAdd gbL2 gbL2 ptOneW]

private def rPartDispatch : RCode 24 :=
  .branch (cRealEq ptVy ptZeroR) rPartRow0 (.branch (cRealEq ptVy ptOneR) rPartRow1 rPartRow2)

private def rPartBody : RCode 24 :=
  rSeqList [
    rWordMul ptAddr ptTwoW ptI, rWordAdd ptAddr ptAddr ptOneW, rLoad ptVx ptAddr,
    rAdd ptVx ptVx ptOneR,
    .branch (cRealLt gbX ptVx) (rCopy gbX ptVx) .skip,
    rWordAdd ptAddr ptAddr ptOneW, rLoad ptVy ptAddr,
    rPartDispatch,
    rWordAdd ptI ptI ptOneW]

private def rPartLoop : RCode 24 := .whileLoop (cWordLt ptI gbN) rPartBody

/-- Partition `encodeGeomBase U` into three `+1`-shifted row arrays `[2n+1, 5n+1)` and compute
`X = max(1, max (p.1 + 1))` in `gbX`. -/
def rPartitionRows : RCode 24 := .seq rPartInit rPartLoop

private theorem rPartInit_size : rPartInit.size = 19 := by rfl
private theorem rPartDispatch_size : rPartDispatch.size = 13 := by rfl
private theorem rPartBody_size : rPartBody.size = 23 := by rfl
private theorem rPartLoop_size : rPartLoop.size = 26 := by rfl
theorem rPartitionRows_size : rPartitionRows.size = 45 := by rfl

theorem rPartitionRows_spec {w : ℕ} {p : Program realRAM 24} (U : List (ℕ × Fin 3))
    (hAt : CodeAt p 0 rPartitionRows) (hW : 5 * U.length + 100 < 2 ^ w) :
    let n := U.length
    let L₀ := rowShiftList U 0
    let L₁ := rowShiftList U 1
    let L₂ := rowShiftList U 2
    let X := prefixMaxShift U n
    ∃ (y : Data realRAM 24) (st : ℕ),
      RRuns w p 0 rPartitionRows (Data.init (.inl 0) (encodeGeomBase U)) y st ∧
      st ≤ 19 * n + 21 ∧
      y.regs gbN = .inl n ∧
      y.regs gbL0 = .inl L₀.length ∧
      y.regs gbL1 = .inl L₁.length ∧
      y.regs gbL2 = .inl L₂.length ∧
      y.regs gbX = .inr (X : ℝ) ∧
      (∀ (t : ℕ) (ht : t < L₀.length), y.mem (2 * n + 1 + t) = .inr (L₀[t]'ht : ℝ)) ∧
      (∀ (t : ℕ) (ht : t < L₁.length), y.mem (3 * n + 1 + t) = .inr (L₁[t]'ht : ℝ)) ∧
      (∀ (t : ℕ) (ht : t < L₂.length), y.mem (4 * n + 1 + t) = .inr (L₂[t]'ht : ℝ)) ∧
      (∀ a, 5 * n + 1 ≤ a → y.mem a = .inl 0) := by
  intro n L₀ L₁ L₂ X
  set x0 : Data realRAM 24 := Data.init (.inl 0) (encodeGeomBase U)
  have hInitAt : CodeAt p 0 rPartInit := codeAt_seq_left hAt
  have hLoopAt : CodeAt p 19 rPartLoop := by
    simpa only [Nat.zero_add, rPartInit_size] using codeAt_seq_right hAt
  have hLoopPC : 19 + rPartLoop.size < 2 ^ w := by rw [rPartLoop_size]; omega
  -- Init block (19 instructions).
  have hInit : ∃ x1 : Data realRAM 24,
      RRuns w p 0 rPartInit x0 x1 19 ∧ x1.mem = encodeGeomBase U ∧
      x1.regs gbN = .inl n ∧ x1.regs ptOneW = .inl 1 ∧ x1.regs ptTwoW = .inl 2 ∧
      x1.regs ptB0 = .inl (2 * n + 1) ∧ x1.regs ptB1 = .inl (3 * n + 1) ∧
      x1.regs ptB2 = .inl (4 * n + 1) ∧ x1.regs gbL0 = .inl 0 ∧ x1.regs gbL1 = .inl 0 ∧
      x1.regs gbL2 = .inl 0 ∧ x1.regs ptZeroR = .inr 0 ∧ x1.regs ptOneR = .inr 1 ∧
      x1.regs gbX = .inr 1 ∧ x1.regs ptI = .inl 0 := by
    have h1 := RRuns.op (w := w) (codeAt_seq_left hInitAt) (by omega)
      (eval_constW (x := x0) (d := ptZeroW) (k := 0) (by omega))
    set s1 := x0.set ptZeroW (.inl 0)
    have hI2 := codeAt_seq_right hInitAt
    have h2 := RRuns.op (w := w) (codeAt_seq_left hI2) (by simp; omega)
      (eval_load_word (x := s1) (d := gbN) (a := ptZeroW) (addr := 0) (k := n)
        (by simp +decide [s1, Data.set, Function.update]) (by omega)
        (by simp [s1, x0, Data.set, Data.init, n]) (by omega))
    set s2 := s1.set gbN (.inl n)
    have hI3 := codeAt_seq_right hI2
    have h3 := RRuns.op (w := w) (codeAt_seq_left hI3)
      (by simp; omega)
      (eval_constW (x := s2) (d := ptOneW) (k := 1) (by omega))
    set s3 := s2.set ptOneW (.inl 1)
    have hI4 := codeAt_seq_right hI3
    have h4 := RRuns.op (w := w) (codeAt_seq_left hI4)
      (by simp; omega)
      (eval_constW (x := s3) (d := ptTwoW) (k := 2) (by omega))
    set s4 := s3.set ptTwoW (.inl 2)
    have hI5 := codeAt_seq_right hI4
    have h5 := RRuns.op (w := w) (codeAt_seq_left hI5)
      (by simp; omega)
      (eval_constW (x := s4) (d := ptThreeW) (k := 3) (by omega))
    set s5 := s4.set ptThreeW (.inl 3)
    have hI6 := codeAt_seq_right hI5
    have h6 := RRuns.op (w := w) (codeAt_seq_left hI6)
      (by simp; omega)
      (eval_constW (x := s5) (d := ptFourW) (k := 4) (by omega))
    set s6 := s5.set ptFourW (.inl 4)
    have hI7 := codeAt_seq_right hI6
    have h7 := RRuns.op (w := w) (codeAt_seq_left hI7)
      (by simp; omega)
      (eval_wordMul (x := s6) (d := ptB0) (a := ptTwoW) (b := gbN)
        (by simp +decide [s6, s5, s4, Data.set, Function.update]; rfl)
        (by simp +decide [s6, s5, s4, s3, s2, Data.set, Function.update]; rfl)
        (by omega) (by omega) (by omega))
    set s7 := s6.set ptB0 (.inl (2 * n))
    have hI8 := codeAt_seq_right hI7
    have h8 := RRuns.op (w := w) (codeAt_seq_left hI8)
      (by simp; omega)
      (eval_wordAdd (x := s7) (d := ptB0) (a := ptB0) (b := ptOneW)
        (by simp +decide [s7, Data.set, Function.update]; rfl)
        (by simp +decide [s7, s6, s5, s4, s3, Data.set, Function.update]; rfl) (by omega))
    set s8 := s7.set ptB0 (.inl (2 * n + 1))
    have hI9 := codeAt_seq_right hI8
    have h9 := RRuns.op (w := w) (codeAt_seq_left hI9)
      (by simp; omega)
      (eval_wordMul (x := s8) (d := ptB1) (a := ptThreeW) (b := gbN)
        (by simp +decide [s8, s7, s6, s5, Data.set, Function.update]; rfl)
        (by simp +decide [s8, s7, s6, s5, s4, s3, s2, Data.set, Function.update]; rfl)
        (by omega) (by omega) (by omega))
    set s9 := s8.set ptB1 (.inl (3 * n))
    have hI10 := codeAt_seq_right hI9
    have h10 := RRuns.op (w := w) (codeAt_seq_left hI10)
      (by simp; omega)
      (eval_wordAdd (x := s9) (d := ptB1) (a := ptB1) (b := ptOneW)
        (by simp +decide [s9, Data.set, Function.update]; rfl)
        (by simp +decide [s9, s8, s7, s6, s5, s4, s3, Data.set, Function.update]; rfl) (by omega))
    set s10 := s9.set ptB1 (.inl (3 * n + 1))
    have hI11 := codeAt_seq_right hI10
    have h11 := RRuns.op (w := w) (codeAt_seq_left hI11)
      (by simp; omega)
      (eval_wordMul (x := s10) (d := ptB2) (a := ptFourW) (b := gbN)
        (by simp +decide [s10, s9, s8, s7, s6, Data.set, Function.update]; rfl)
        (by simp +decide [s10, s9, s8, s7, s6, s5, s4, s3, s2, Data.set, Function.update]; rfl)
        (by omega) (by omega) (by omega))
    set s11 := s10.set ptB2 (.inl (4 * n))
    have hI12 := codeAt_seq_right hI11
    have h12 := RRuns.op (w := w) (codeAt_seq_left hI12)
      (by simp; omega)
      (eval_wordAdd (x := s11) (d := ptB2) (a := ptB2) (b := ptOneW)
        (by simp +decide [s11, Data.set, Function.update]; rfl)
        (by simp +decide [s11, s10, s9, s8, s7, s6, s5, s4, s3, Data.set, Function.update]; rfl)
        (by omega))
    set s12 := s11.set ptB2 (.inl (4 * n + 1))
    have hI13 := codeAt_seq_right hI12
    have h13 := RRuns.op (w := w) (codeAt_seq_left hI13)
      (by simp; omega)
      (eval_constW (x := s12) (d := gbL0) (k := 0) (by omega))
    set s13 := s12.set gbL0 (.inl 0)
    have hI14 := codeAt_seq_right hI13
    have h14 := RRuns.op (w := w) (codeAt_seq_left hI14)
      (by simp; omega)
      (eval_constW (x := s13) (d := gbL1) (k := 0) (by omega))
    set s14 := s13.set gbL1 (.inl 0)
    have hI15 := codeAt_seq_right hI14
    have h15 := RRuns.op (w := w) (codeAt_seq_left hI15)
      (by simp; omega)
      (eval_constW (x := s14) (d := gbL2) (k := 0) (by omega))
    set s15 := s14.set gbL2 (.inl 0)
    have hI16 := codeAt_seq_right hI15
    have h16 := RRuns.op (w := w) (codeAt_seq_left hI16)
      (by simp; omega)
      (by simpa using eval_constQ (w := w) (x := s15) (d := ptZeroR) (q := 0))
    set s16 := s15.set ptZeroR (.inr 0)
    have hI17 := codeAt_seq_right hI16
    have h17 := RRuns.op (w := w) (codeAt_seq_left hI17)
      (by simp; omega)
      (by simpa using eval_constQ (w := w) (x := s16) (d := ptOneR) (q := 1))
    set s17 := s16.set ptOneR (.inr 1)
    have hI18 := codeAt_seq_right hI17
    have h18 := RRuns.op (w := w) (codeAt_seq_left hI18)
      (by simp; omega)
      (by simpa using eval_constQ (w := w) (x := s17) (d := gbX) (q := 1))
    set s18 := s17.set gbX (.inr 1)
    have hI19 := codeAt_seq_right hI18
    have h19 := RRuns.op (w := w) hI19
      (by simp; omega)
      (eval_constW (x := s18) (d := ptI) (k := 0) (by omega))
    set s19 := s18.set ptI (.inl 0)
    refine ⟨s19, h1.seq (h2.seq (h3.seq (h4.seq (h5.seq (h6.seq (h7.seq (h8.seq (h9.seq
      (h10.seq (h11.seq (h12.seq (h13.seq (h14.seq (h15.seq (h16.seq (h17.seq
        (h18.seq h19))))))))))))))))), rfl,
      by simp +decide [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4,
        s3, s2, Data.set, Function.update],
      by simp +decide [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4,
        s3, Data.set, Function.update],
      by simp +decide [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4,
        Data.set, Function.update],
      by simp +decide [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, Data.set,
        Function.update],
      by simp +decide [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, Data.set, Function.update],
      by simp +decide [s19, s18, s17, s16, s15, s14, s13, s12, Data.set, Function.update],
      by simp +decide [s19, s18, s17, s16, s15, s14, s13, Data.set, Function.update],
      by simp +decide [s19, s18, s17, s16, s15, s14, Data.set, Function.update],
      by simp +decide [s19, s18, s17, s16, s15, Data.set, Function.update],
      by simp +decide [s19, s18, s17, s16, Data.set, Function.update],
      by simp +decide [s19, s18, s17, Data.set, Function.update],
      by simp +decide [s19, s18, Data.set, Function.update],
      by simp +decide [s19, Data.set, Function.update]⟩
  obtain ⟨x1, hR1, hx1M, hx1N, hx1OW, hx1TW, hx1B0, hx1B1, hx1B2, hx1L0, hx1L1, hx1L2,
    hx1ZR, hx1OR, hx1X, hx1I⟩ := hInit
  -- Loop invariant by induction on `rem = n - i`.
  have hLoop : ∀ (rem i : ℕ) (z : Data realRAM 24),
      i + rem = n →
      let A0 := rowShiftList (U.take i) 0
      let A1 := rowShiftList (U.take i) 1
      let A2 := rowShiftList (U.take i) 2
      z.regs gbN = .inl n → z.regs ptI = .inl i →
      z.regs ptOneW = .inl 1 → z.regs ptTwoW = .inl 2 →
      z.regs ptB0 = .inl (2 * n + 1) → z.regs ptB1 = .inl (3 * n + 1) →
      z.regs ptB2 = .inl (4 * n + 1) →
      z.regs ptZeroR = .inr 0 → z.regs ptOneR = .inr 1 →
      z.regs gbL0 = .inl A0.length → z.regs gbL1 = .inl A1.length →
      z.regs gbL2 = .inl A2.length → z.regs gbX = .inr (prefixMaxShift U i : ℝ) →
      (∀ a ≤ 2 * n, z.mem a = encodeGeomBase U a) →
      (∀ (t : ℕ) (ht : t < A0.length), z.mem (2 * n + 1 + t) = .inr (A0[t]'ht : ℝ)) →
      (∀ (t : ℕ) (ht : t < A1.length), z.mem (3 * n + 1 + t) = .inr (A1[t]'ht : ℝ)) →
      (∀ (t : ℕ) (ht : t < A2.length), z.mem (4 * n + 1 + t) = .inr (A2[t]'ht : ℝ)) →
      (∀ a, 5 * n + 1 ≤ a → z.mem a = .inl 0) →
      ∃ (y : Data realRAM 24) (st : ℕ),
        RRuns w p 19 rPartLoop z y st ∧ st ≤ 19 * rem + 2 ∧
        y.regs gbN = .inl n ∧ y.regs gbL0 = .inl L₀.length ∧
        y.regs gbL1 = .inl L₁.length ∧ y.regs gbL2 = .inl L₂.length ∧
        y.regs gbX = .inr (X : ℝ) ∧
        (∀ (t : ℕ) (ht : t < L₀.length), y.mem (2 * n + 1 + t) = .inr (L₀[t]'ht : ℝ)) ∧
        (∀ (t : ℕ) (ht : t < L₁.length), y.mem (3 * n + 1 + t) = .inr (L₁[t]'ht : ℝ)) ∧
        (∀ (t : ℕ) (ht : t < L₂.length), y.mem (4 * n + 1 + t) = .inr (L₂[t]'ht : ℝ)) ∧
        (∀ a, 5 * n + 1 ≤ a → y.mem a = .inl 0) := by
    intro rem
    induction rem with
    | zero =>
      intro i z hi A0 A1 A2 hzN hzI _ _ _ _ _ _ _ hzL0 hzL1 hzL2 hzX _ hzA0 hzA1 hzA2 hzHi
      have hieq : i = n := by omega
      subst hieq
      have hc := eval_cWordLt (w := w) hzI hzN (by omega) (by omega)
      simp only [lt_self_iff_false, decide_false] at hc
      have hT : U.take n = U := List.take_length
      simp only [A0, A1, A2, hT] at hzL0 hzL1 hzL2 hzA0 hzA1 hzA2
      exact ⟨z, 2, RRuns.while_false hLoopAt hLoopPC hc, by omega,
        hzN, hzL0, hzL1, hzL2, hzX, hzA0, hzA1, hzA2, hzHi⟩
    | succ rem ih =>
      intro i z hi A0 A1 A2 hzN hzI hzOW hzTW hzB0 hzB1 hzB2 hzZR hzOR hzL0 hzL1 hzL2 hzX
        hzIn hzA0 hzA1 hzA2 hzHi
      have hilt : i < n := by omega
      have hlenSum : A0.length + A1.length + A2.length = i := by
        simpa [A0, A1, A2, List.length_take, Nat.min_eq_left (by omega : i ≤ U.length)] using
          rowShiftList_length_sum (U.take i)
      have hc := eval_cWordLt (w := w) hzI hzN (by omega) (by omega)
      simp only [hilt, decide_true] at hc
      have hB : CodeAt p 21 rPartBody := codeAt_while_body hLoopAt
      have hs1 := RRuns.op (w := w) (codeAt_seq_left hB) (by omega)
        (eval_wordMul (x := z) (d := ptAddr) hzTW hzI (by omega) (by omega) (by omega))
      set z1 := z.set ptAddr (.inl (2 * i))
      have hB2 := codeAt_seq_right hB
      have hs2 := RRuns.op (w := w) (codeAt_seq_left hB2) (by simp; omega)
        (eval_wordAdd (x := z1) (d := ptAddr)
          (by simp +decide [z1, Data.set, Function.update]; rfl)
          (by simp +decide [z1, Data.set, Function.update, hzOW]; rfl) (by omega))
      set z2 := z1.set ptAddr (.inl (2 * i + 1))
      have hB3 := codeAt_seq_right hB2
      have hmemX : z2.mem (2 * i + 1) = .inr (U[i].1 : ℝ) := by
        have h1 := hzIn (2 * i + 1) (by omega)
        simp only [z2, z1, Data.set, h1, encodeGeomBase_x U hilt]
      have hs3 := RRuns.op (w := w) (codeAt_seq_left hB3)
        (by simp; omega)
        (eval_load_real (x := z2) (d := ptVx)
          (by simp +decide [z2, Data.set, Function.update]) (by omega) hmemX)
      set z3 := z2.set ptVx (.inr (U[i].1 : ℝ))
      have hB4 := codeAt_seq_right hB3
      have hs4 := RRuns.op (w := w) (codeAt_seq_left hB4)
        (by simp; omega)
        (eval_add (x := z3) (d := ptVx)
          (by simp +decide [z3, Data.set, Function.update]; rfl)
          (by simp +decide [z3, z2, z1, Data.set, Function.update, hzOR]; rfl))
      set vx : ℝ := ((U[i].1 + 1 : ℕ) : ℝ)
      have hvx_eq : (U[i].1 : ℝ) + 1 = vx := by simp [vx]
      set z4 := z3.set ptVx (.inr vx)
      have hs4' : RRuns w p (21 + (rWordMul ptAddr ptTwoW ptI).size +
          (rWordAdd ptAddr ptAddr ptOneW).size + (rLoad ptVx ptAddr).size)
          (rAdd ptVx ptVx ptOneR) z3 z4 1 := by
        rw [show z4 = z3.set ptVx (.inr ((U[i].1 : ℝ) + 1)) by simp [z4, hvx_eq]]; exact hs4
      have hB5 := codeAt_seq_right hB4
      set m0 : ℝ := (prefixMaxShift U i : ℝ)
      set m1 : ℝ := (prefixMaxShift U (i + 1) : ℝ)
      have hm1_max : m1 = max m0 vx := by
        simp only [m1, m0, vx, prefixMaxShift_succ U hilt, Nat.cast_max]
      have hbrX : ∃ st5, st5 ≤ 2 ∧
          RRuns w p (21 + (rWordMul ptAddr ptTwoW ptI).size +
            (rWordAdd ptAddr ptAddr ptOneW).size + (rLoad ptVx ptAddr).size +
            (rAdd ptVx ptVx ptOneR).size)
            (.branch (cRealLt gbX ptVx) (rCopy gbX ptVx) .skip)
            z4 (z4.set gbX (.inr m1)) st5 := by
        have hbrPC : 21 + (rWordMul ptAddr ptTwoW ptI).size +
            (rWordAdd ptAddr ptAddr ptOneW).size + (rLoad ptVx ptAddr).size +
            (rAdd ptVx ptVx ptOneR).size +
            (RCode.branch (cRealLt gbX ptVx) (rCopy gbX ptVx) .skip).size < 2 ^ w := by
          simp; omega
        have hcm := eval_cRealLt (w := w) (x := z4) (a := gbX) (b := ptVx)
          (by simp +decide [z4, z3, z2, z1, Data.set, Function.update, hzX]; rfl)
          (by simp +decide [z4, Data.set, Function.update]; rfl)
        by_cases hlt : m0 < vx
        · simp only [hlt, decide_true] at hcm
          have hcp := RRuns.op (w := w) (codeAt_branch_true (codeAt_seq_left hB5))
            (by simp; omega)
            (eval_copy_real (x := z4) (d := gbX) (s := ptVx)
              (by simp +decide [z4, Data.set, Function.update]; rfl))
          have hm1' : m1 = vx := by rw [hm1_max, max_eq_right hlt.le]
          exact ⟨2, le_rfl, hm1' ▸ RRuns.branch_true (codeAt_seq_left hB5) hbrPC hcm hcp⟩
        · simp only [hlt, decide_false] at hcm
          have hm1' : m1 = m0 := by rw [hm1_max, max_eq_left (not_lt.1 hlt)]
          have hset : z4.set gbX (.inr m1) = z4 := by
            ext reg
            · by_cases hr : reg = gbX
              · subst hr; simp +decide [z4, z3, z2, z1, Data.set, Function.update, hzX, hm1', m0]
              · simp +decide [Data.set, Function.update, hr]
            · rfl
          exact ⟨2, le_rfl, by
            rw [hset]; exact RRuns.branch_false (codeAt_seq_left hB5) hbrPC hcm RRuns.skip⟩
      obtain ⟨st5, hst5, hs5⟩ := hbrX
      set z5 := z4.set gbX (.inr m1)
      have hB6 := codeAt_seq_right hB5
      have hs6 := RRuns.op (w := w) (codeAt_seq_left hB6)
        (by simp; omega)
        (eval_wordAdd (x := z5) (d := ptAddr)
          (by simp +decide [z5, z4, z3, z2, Data.set, Function.update]; rfl)
          (by simp +decide [z5, z4, z3, z2, z1, Data.set, Function.update, hzOW]; rfl) (by omega))
      set z6 := z5.set ptAddr (.inl (2 * i + 2))
      have hB7 := codeAt_seq_right hB6
      have hmemY : z6.mem (2 * i + 2) = .inr (U[i].2.val : ℝ) := by
        have h1 := hzIn (2 * i + 2) (by omega)
        simp only [z6, z5, z4, z3, z2, z1, Data.set, h1, encodeGeomBase_row U hilt]
      have hs7 := RRuns.op (w := w) (codeAt_seq_left hB7)
        (by simp; omega)
        (eval_load_real (x := z6) (d := ptVy)
          (by simp +decide [z6, Data.set, Function.update]) (by omega) hmemY)
      set z7 := z6.set ptVy (.inr (U[i].2.val : ℝ))
      have hB8 := codeAt_seq_right hB7
      -- Dispatch on `U[i].2 : Fin 3`.
      set A0' := rowShiftList (U.take (i + 1)) 0
      set A1' := rowShiftList (U.take (i + 1)) 1
      set A2' := rowShiftList (U.take (i + 1)) 2
      have hDisp : ∃ (z8 : Data realRAM 24) (st8 : ℕ), st8 ≤ 8 ∧
          RRuns w p (21 + (rWordMul ptAddr ptTwoW ptI).size +
            (rWordAdd ptAddr ptAddr ptOneW).size + (rLoad ptVx ptAddr).size +
            (rAdd ptVx ptVx ptOneR).size +
            (RCode.branch (cRealLt gbX ptVx) (rCopy gbX ptVx) .skip).size +
            (rWordAdd ptAddr ptAddr ptOneW).size + (rLoad ptVy ptAddr).size)
            rPartDispatch z7 z8 st8 ∧
          z8.regs gbL0 = .inl A0'.length ∧ z8.regs gbL1 = .inl A1'.length ∧
          z8.regs gbL2 = .inl A2'.length ∧
          (∀ reg : Fin 24, reg ∉ [ptTmp, gbL0, gbL1, gbL2] → z8.regs reg = z7.regs reg) ∧
          (∀ a ≤ 2 * n, z8.mem a = encodeGeomBase U a) ∧
          (∀ (t : ℕ) (ht : t < A0'.length), z8.mem (2 * n + 1 + t) = .inr (A0'[t]'ht : ℝ)) ∧
          (∀ (t : ℕ) (ht : t < A1'.length), z8.mem (3 * n + 1 + t) = .inr (A1'[t]'ht : ℝ)) ∧
          (∀ (t : ℕ) (ht : t < A2'.length), z8.mem (4 * n + 1 + t) = .inr (A2'[t]'ht : ℝ)) ∧
          (∀ a, 5 * n + 1 ≤ a → z8.mem a = .inl 0) := by
        have hDAt : CodeAt p _ rPartDispatch := codeAt_seq_left hB8
        have hDPC : 21 + (rWordMul ptAddr ptTwoW ptI).size +
            (rWordAdd ptAddr ptAddr ptOneW).size + (rLoad ptVx ptAddr).size +
            (rAdd ptVx ptVx ptOneR).size +
            (RCode.branch (cRealLt gbX ptVx) (rCopy gbX ptVx) .skip).size +
            (rWordAdd ptAddr ptAddr ptOneW).size + (rLoad ptVy ptAddr).size +
            rPartDispatch.size < 2 ^ w := by
          rw [rPartDispatch_size]; simp; omega
        have hcz := eval_cRealEq (w := w) (x := z7) (a := ptVy) (b := ptZeroR)
          (by simp +decide [z7, Data.set, Function.update]; rfl)
          (by simp +decide [z7, z6, z5, z4, z3, z2, z1, Data.set, Function.update, hzZR]; rfl)
        have hco := eval_cRealEq (w := w) (x := z7) (a := ptVy) (b := ptOneR)
          (by simp +decide [z7, Data.set, Function.update]; rfl)
          (by simp +decide [z7, z6, z5, z4, z3, z2, z1, Data.set, Function.update, hzOR]; rfl)
        have hz7_mem : z7.mem = z.mem := rfl
        cases hy : U[i].2 using Fin.cases with
        | zero =>
          simp only [hy, Fin.val_zero, Nat.cast_zero, decide_true] at hcz
          have hTAt := codeAt_branch_true hDAt
          have hd1 := RRuns.op (w := w) (codeAt_seq_left hTAt)
            (by simp [rPartRow1, rPartRow2]; omega)
            (eval_wordAdd (x := z7) (d := ptTmp) (a := ptB0) (b := gbL0)
              (by simp +decide [z7, z6, z5, z4, z3, z2, z1, Data.set, Function.update, hzB0]; rfl)
              (by simp +decide [z7, z6, z5, z4, z3, z2, z1, Data.set, Function.update, hzL0]; rfl)
              (by omega))
          set d1 := z7.set ptTmp (.inl (2 * n + 1 + A0.length))
          have hT2 := codeAt_seq_right hTAt
          have hd2 := RRuns.op (w := w) (codeAt_seq_left hT2)
            (by simp [rPartRow1, rPartRow2]; omega)
            (eval_store_real (x := d1) (a := ptTmp) (s := ptVx)
              (by simp +decide [d1, Data.set, Function.update]; rfl) (by omega)
              (by simp +decide [d1, z7, z6, z5, z4, Data.set, Function.update]; rfl))
          set d2 := d1.write (2 * n + 1 + A0.length) (.inr vx)
          have hT3 := codeAt_seq_right hT2
          have hd3 := RRuns.op (w := w) hT3
            (by simp [rPartRow1, rPartRow2]; omega)
            (eval_wordAdd (x := d2) (d := gbL0) (a := gbL0) (b := ptOneW)
              (by simp +decide [d2, d1, z7, z6, z5, z4, z3, z2, z1, Data.write, Data.set,
                Function.update, hzL0]; rfl)
              (by simp +decide [d2, d1, z7, z6, z5, z4, z3, z2, z1, Data.write, Data.set,
                Function.update, hzOW]; rfl) (by omega))
          set d3 := d2.set gbL0 (.inl (A0.length + 1))
          have hA0' : A0' = A0 ++ [U[i].1 + 1] := by
            simp [A0', A0, rowShiftList_take_succ U hilt, hy]
          have hA1' : A1' = A1 := by simp [A1', A1, rowShiftList_take_succ U hilt, hy]
          have hA2' : A2' = A2 := by simp [A2', A2, rowShiftList_take_succ U hilt, hy]
          refine ⟨d3, 4, by omega, RRuns.branch_true hDAt hDPC hcz (hd1.seq (hd2.seq hd3)),
            by simp +decide [d3, Data.set, Function.update, hA0'],
            by simp +decide [d3, d2, d1, z7, z6, z5, z4, z3, z2, z1, Data.set, Data.write,
              Function.update, hzL1, hA1'],
            by simp +decide [d3, d2, d1, z7, z6, z5, z4, z3, z2, z1, Data.set, Data.write,
              Function.update, hzL2, hA2'],
            fun reg hreg ↦ by
              simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hreg
              simp [d3, d2, d1, Data.set, Data.write, Function.update, hreg.1, hreg.2.1],
            fun a ha ↦ by
              have hne : a ≠ 2 * n + 1 + A0.length := by omega
              simp [d3, d2, d1, Data.set, Data.write, Function.update, hne, hz7_mem, hzIn a ha],
            fun t ht ↦ ?_,
            fun t ht ↦ by
              have hne : 3 * n + 1 + t ≠ 2 * n + 1 + A0.length := by omega
              simp [d3, d2, d1, Data.set, Data.write, Function.update, hne, hz7_mem, hA1',
                hzA1 t (by simpa [hA1'] using ht)],
            fun t ht ↦ by
              have hne : 4 * n + 1 + t ≠ 2 * n + 1 + A0.length := by omega
              simp [d3, d2, d1, Data.set, Data.write, Function.update, hne, hz7_mem, hA2',
                hzA2 t (by simpa [hA2'] using ht)],
            fun a ha ↦ by
              have hne : a ≠ 2 * n + 1 + A0.length := by omega
              simp [d3, d2, d1, Data.set, Data.write, Function.update, hne, hz7_mem, hzHi a ha]⟩
          · by_cases ht0 : t < A0.length
            · have hne : 2 * n + 1 + t ≠ 2 * n + 1 + A0.length := by omega
              have hget : A0'[t]'ht = A0[t]'ht0 := by
                simp only [hA0', List.getElem_append_left ht0]
              rw [hget]
              have hz := hzA0 t ht0
              simp only [d3, d2, d1, Data.set, Data.write, Function.update, hne]
              exact hz
            · have hteq : t = A0.length := by simp [hA0'] at ht; omega
              subst hteq
              have hget : A0'[A0.length]'ht = U[i].1 + 1 := by simp [hA0']
              rw [hget]; simp [d3, d2, Data.set, Data.write, Function.update, vx]
        | succ k =>
          have hne0 : ((k.succ : Fin 3).val : ℝ) ≠ 0 := by
            fin_cases k <;> norm_num
          simp only [hy, hne0, decide_false] at hcz
          have hFAt := codeAt_branch_false hDAt
          have hFPC : 21 + (rWordMul ptAddr ptTwoW ptI).size +
              (rWordAdd ptAddr ptAddr ptOneW).size + (rLoad ptVx ptAddr).size +
              (rAdd ptVx ptVx ptOneR).size +
              (RCode.branch (cRealLt gbX ptVx) (rCopy gbX ptVx) .skip).size +
              (rWordAdd ptAddr ptAddr ptOneW).size + (rLoad ptVy ptAddr).size + 1 +
              (RCode.branch (cRealEq ptVy ptOneR) rPartRow1 rPartRow2).size < 2 ^ w := by
            simp [rPartRow1, rPartRow2]; omega
          cases k using Fin.cases with
          | zero =>
            have hy1 : U[i].2 = 1 := hy
            simp only [hy1, Fin.val_one, Nat.cast_one, decide_true] at hco
            have hTAt := codeAt_branch_true hFAt
            have hd1 := RRuns.op (w := w) (codeAt_seq_left hTAt)
              (by simp [rPartRow2]; omega)
              (eval_wordAdd (x := z7) (d := ptTmp) (a := ptB1) (b := gbL1)
                (by simp +decide [z7, z6, z5, z4, z3, z2, z1, Data.set, Function.update, hzB1]; rfl)
                (by simp +decide [z7, z6, z5, z4, z3, z2, z1, Data.set, Function.update, hzL1]; rfl)
                (by omega))
            set d1 := z7.set ptTmp (.inl (3 * n + 1 + A1.length))
            have hT2 := codeAt_seq_right hTAt
            have hd2 := RRuns.op (w := w) (codeAt_seq_left hT2)
              (by simp [rPartRow2]; omega)
              (eval_store_real (x := d1) (a := ptTmp) (s := ptVx)
                (by simp +decide [d1, Data.set, Function.update]; rfl) (by omega)
                (by simp +decide [d1, z7, z6, z5, z4, Data.set, Function.update]; rfl))
            set d2 := d1.write (3 * n + 1 + A1.length) (.inr vx)
            have hT3 := codeAt_seq_right hT2
            have hd3 := RRuns.op (w := w) hT3
              (by simp [rPartRow2]; omega)
              (eval_wordAdd (x := d2) (d := gbL1) (a := gbL1) (b := ptOneW)
                (by simp +decide [d2, d1, z7, z6, z5, z4, z3, z2, z1, Data.write, Data.set,
                  Function.update, hzL1]; rfl)
                (by simp +decide [d2, d1, z7, z6, z5, z4, z3, z2, z1, Data.write, Data.set,
                  Function.update, hzOW]; rfl) (by omega))
            set d3 := d2.set gbL1 (.inl (A1.length + 1))
            have hA0' : A0' = A0 := by simp [A0', A0, rowShiftList_take_succ U hilt, hy1]
            have hA1' : A1' = A1 ++ [U[i].1 + 1] := by
              simp [A1', A1, rowShiftList_take_succ U hilt, hy1]
            have hA2' : A2' = A2 := by simp [A2', A2, rowShiftList_take_succ U hilt, hy1]
            refine ⟨d3, 6, by omega,
              RRuns.branch_false hDAt hDPC hcz
                (RRuns.branch_true hFAt hFPC hco (hd1.seq (hd2.seq hd3))),
              by simp +decide [d3, d2, d1, z7, z6, z5, z4, z3, z2, z1, Data.set, Data.write,
                Function.update, hzL0, hA0'],
              by simp +decide [d3, Data.set, Function.update, hA1'],
              by simp +decide [d3, d2, d1, z7, z6, z5, z4, z3, z2, z1, Data.set, Data.write,
                Function.update, hzL2, hA2'],
              fun reg hreg ↦ by
                simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hreg
                simp [d3, d2, d1, Data.set, Data.write, Function.update, hreg.1, hreg.2.2.1],
              fun a ha ↦ by
                have hne : a ≠ 3 * n + 1 + A1.length := by omega
                simp [d3, d2, d1, Data.set, Data.write, Function.update, hne, hz7_mem, hzIn a ha],
              fun t ht ↦ by
                have ht0 : t < A0.length := by simpa [hA0'] using ht
                have hne : 2 * n + 1 + t ≠ 3 * n + 1 + A1.length := by omega
                have hget : A0'[t]'ht = A0[t]'ht0 := by simp [hA0']
                rw [hget]
                have hz := hzA0 t ht0
                simp only [d3, d2, d1, Data.set, Data.write, Function.update, hne]
                exact hz,
              fun t ht ↦ ?_,
              fun t ht ↦ by
                have ht2 : t < A2.length := by simpa [hA2'] using ht
                have hne : 4 * n + 1 + t ≠ 3 * n + 1 + A1.length := by omega
                have hget : A2'[t]'ht = A2[t]'ht2 := by simp [hA2']
                rw [hget]
                have hz := hzA2 t ht2
                simp only [d3, d2, d1, Data.set, Data.write, Function.update, hne]
                exact hz,
              fun a ha ↦ by
                have hne : a ≠ 3 * n + 1 + A1.length := by omega
                simp [d3, d2, d1, Data.set, Data.write, Function.update, hne, hz7_mem, hzHi a ha]⟩
            · by_cases ht1 : t < A1.length
              · have hne : 3 * n + 1 + t ≠ 3 * n + 1 + A1.length := by omega
                have hget : A1'[t]'ht = A1[t]'ht1 := by
                  simp only [hA1', List.getElem_append_left ht1]
                rw [hget]
                have hz := hzA1 t ht1
                simp only [d3, d2, d1, Data.set, Data.write, Function.update, hne]
                exact hz
              · have hteq : t = A1.length := by simp [hA1'] at ht; omega
                subst hteq
                have hget : A1'[A1.length]'ht = U[i].1 + 1 := by simp [hA1']
                rw [hget]; simp [d3, d2, Data.set, Data.write, Function.update, vx]
          | succ m =>
            have hm0 : m = 0 := Fin.eq_zero m
            subst hm0
            have hy2 : U[i].2 = 2 := hy
            have hne1 : ((2 : Fin 3).val : ℝ) ≠ 1 := by norm_num
            simp only [hy2, hne1, decide_false] at hco
            have hFFAt := codeAt_branch_false hFAt
            have hd1 := RRuns.op (w := w) (codeAt_seq_left hFFAt)
              (by simp; omega)
              (eval_wordAdd (x := z7) (d := ptTmp) (a := ptB2) (b := gbL2)
                (by simp +decide [z7, z6, z5, z4, z3, z2, z1, Data.set, Function.update, hzB2]; rfl)
                (by simp +decide [z7, z6, z5, z4, z3, z2, z1, Data.set, Function.update, hzL2]; rfl)
                (by omega))
            set d1 := z7.set ptTmp (.inl (4 * n + 1 + A2.length))
            have hFF2 := codeAt_seq_right hFFAt
            have hd2 := RRuns.op (w := w) (codeAt_seq_left hFF2)
              (by simp; omega)
              (eval_store_real (x := d1) (a := ptTmp) (s := ptVx)
                (by simp +decide [d1, Data.set, Function.update]; rfl) (by omega)
                (by simp +decide [d1, z7, z6, z5, z4, Data.set, Function.update]; rfl))
            set d2 := d1.write (4 * n + 1 + A2.length) (.inr vx)
            have hFF3 := codeAt_seq_right hFF2
            have hd3 := RRuns.op (w := w) hFF3
              (by simp; omega)
              (eval_wordAdd (x := d2) (d := gbL2) (a := gbL2) (b := ptOneW)
                (by simp +decide [d2, d1, z7, z6, z5, z4, z3, z2, z1, Data.write, Data.set,
                  Function.update, hzL2]; rfl)
                (by simp +decide [d2, d1, z7, z6, z5, z4, z3, z2, z1, Data.write, Data.set,
                  Function.update, hzOW]; rfl) (by omega))
            set d3 := d2.set gbL2 (.inl (A2.length + 1))
            have hA0' : A0' = A0 := by simp [A0', A0, rowShiftList_take_succ U hilt, hy2]
            have hA1' : A1' = A1 := by simp [A1', A1, rowShiftList_take_succ U hilt, hy2]
            have hA2' : A2' = A2 ++ [U[i].1 + 1] := by
              simp [A2', A2, rowShiftList_take_succ U hilt, hy2]
            refine ⟨d3, 7, by omega,
              RRuns.branch_false hDAt hDPC hcz
                (RRuns.branch_false hFAt hFPC hco (hd1.seq (hd2.seq hd3))),
              by simp +decide [d3, d2, d1, z7, z6, z5, z4, z3, z2, z1, Data.set, Data.write,
                Function.update, hzL0, hA0'],
              by simp +decide [d3, d2, d1, z7, z6, z5, z4, z3, z2, z1, Data.set, Data.write,
                Function.update, hzL1, hA1'],
              by simp +decide [d3, Data.set, Function.update, hA2'],
              fun reg hreg ↦ by
                simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hreg
                simp [d3, d2, d1, Data.set, Data.write, Function.update, hreg.1, hreg.2.2.2],
              fun a ha ↦ by
                have hne : a ≠ 4 * n + 1 + A2.length := by omega
                simp [d3, d2, d1, Data.set, Data.write, Function.update, hne, hz7_mem, hzIn a ha],
              fun t ht ↦ by
                have ht0 : t < A0.length := by simpa [hA0'] using ht
                have hne : 2 * n + 1 + t ≠ 4 * n + 1 + A2.length := by omega
                have hget : A0'[t]'ht = A0[t]'ht0 := by simp [hA0']
                rw [hget]
                have hz := hzA0 t ht0
                simp only [d3, d2, d1, Data.set, Data.write, Function.update, hne]
                exact hz,
              fun t ht ↦ by
                have ht1 : t < A1.length := by simpa [hA1'] using ht
                have hne : 3 * n + 1 + t ≠ 4 * n + 1 + A2.length := by omega
                have hget : A1'[t]'ht = A1[t]'ht1 := by simp [hA1']
                rw [hget]
                have hz := hzA1 t ht1
                simp only [d3, d2, d1, Data.set, Data.write, Function.update, hne]
                exact hz,
              fun t ht ↦ ?_,
              fun a ha ↦ by
                have hne : a ≠ 4 * n + 1 + A2.length := by omega
                simp [d3, d2, d1, Data.set, Data.write, Function.update, hne, hz7_mem, hzHi a ha]⟩
            · by_cases ht2 : t < A2.length
              · have hne : 4 * n + 1 + t ≠ 4 * n + 1 + A2.length := by omega
                have hget : A2'[t]'ht = A2[t]'ht2 := by
                  simp only [hA2', List.getElem_append_left ht2]
                rw [hget]
                have hz := hzA2 t ht2
                simp only [d3, d2, d1, Data.set, Data.write, Function.update, hne]
                exact hz
              · have hteq : t = A2.length := by simp [hA2'] at ht; omega
                subst hteq
                have hget : A2'[A2.length]'ht = U[i].1 + 1 := by simp [hA2']
                rw [hget]; simp [d3, d2, Data.set, Data.write, Function.update, vx]
      obtain ⟨z8, st8, hst8, hs8, hz8L0, hz8L1, hz8L2, hz8Regs, hz8In, hz8A0, hz8A1, hz8A2,
        hz8Hi⟩ :=
        hDisp
      have hB9 := codeAt_seq_right hB8
      have hs9 := RRuns.op (w := w) hB9
        (by rw [rPartDispatch_size]; simp
            omega)
        (eval_wordAdd (x := z8) (d := ptI) (a := ptI) (b := ptOneW)
          (by rw [hz8Regs ptI (by decide)]
              simp +decide [z7, z6, z5, z4, z3, z2, z1, Data.set, Function.update, hzI]; rfl)
          (by rw [hz8Regs ptOneW (by decide)]
              simp +decide [z7, z6, z5, z4, z3, z2, z1, Data.set, Function.update, hzOW]; rfl)
          (by omega))
      set z9 := z8.set ptI (.inl (i + 1))
      have hbody := hs1.seq (hs2.seq (hs3.seq (hs4'.seq (hs5.seq (hs6.seq (hs7.seq
        (hs8.seq hs9)))))))
      obtain ⟨y, stR, hRR, hstR, hyN, hyL0, hyL1, hyL2, hyX, hyA0, hyA1, hyA2, hyHi⟩ :=
        ih (i + 1) z9 (by omega)
          (by simp +decide [z9, Data.set, Function.update, hz8Regs gbN (by decide),
            z7, z6, z5, z4, z3, z2, z1, hzN])
          (by simp +decide [z9, Data.set, Function.update])
          (by simp +decide [z9, Data.set, Function.update, hz8Regs ptOneW (by decide),
            z7, z6, z5, z4, z3, z2, z1, hzOW])
          (by simp +decide [z9, Data.set, Function.update, hz8Regs ptTwoW (by decide),
            z7, z6, z5, z4, z3, z2, z1, hzTW])
          (by simp +decide [z9, Data.set, Function.update, hz8Regs ptB0 (by decide),
            z7, z6, z5, z4, z3, z2, z1, hzB0])
          (by simp +decide [z9, Data.set, Function.update, hz8Regs ptB1 (by decide),
            z7, z6, z5, z4, z3, z2, z1, hzB1])
          (by simp +decide [z9, Data.set, Function.update, hz8Regs ptB2 (by decide),
            z7, z6, z5, z4, z3, z2, z1, hzB2])
          (by simp +decide [z9, Data.set, Function.update, hz8Regs ptZeroR (by decide),
            z7, z6, z5, z4, z3, z2, z1, hzZR])
          (by simp +decide [z9, Data.set, Function.update, hz8Regs ptOneR (by decide),
            z7, z6, z5, z4, z3, z2, z1, hzOR])
          (by simp +decide [z9, Data.set, Function.update, hz8L0, A0'])
          (by simp +decide [z9, Data.set, Function.update, hz8L1, A1'])
          (by simp +decide [z9, Data.set, Function.update, hz8L2, A2'])
          (by simp +decide [z9, Data.set, Function.update, hz8Regs gbX (by decide),
            z7, z6, z5, m1])
          hz8In hz8A0 hz8A1 hz8A2 hz8Hi
      exact ⟨y, _, RRuns.while_step hLoopAt hLoopPC hc hbody hRR, by omega,
        hyN, hyL0, hyL1, hyL2, hyX, hyA0, hyA1, hyA2, hyHi⟩
  obtain ⟨y, stL, hRL, hstL, hyN, hyL0, hyL1, hyL2, hyX, hyA0, hyA1, hyA2, hyHi⟩ :=
    hLoop n 0 x1 (by omega) hx1N hx1I hx1OW hx1TW hx1B0 hx1B1 hx1B2 hx1ZR hx1OR
      (by simpa [rowShiftList] using hx1L0) (by simpa [rowShiftList] using hx1L1)
      (by simpa [rowShiftList] using hx1L2) (by simpa [prefixMaxShift_zero] using hx1X)
      (fun a _ ↦ by rw [hx1M]) (fun _ ht ↦ by cases ht) (fun _ ht ↦ by cases ht)
      (fun _ ht ↦ by cases ht)
      (fun a ha ↦ by
        rw [hx1M]
        exact encodeGeomBase_beyond U (by omega))
  have hRL' : RRuns w p (0 + rPartInit.size) rPartLoop x1 y stL := by
    simpa only [Nat.zero_add, rPartInit_size] using hRL
  exact ⟨y, 19 + stL, hR1.seq hRL', by omega, hyN, hyL0, hyL1, hyL2, hyX, hyA0, hyA1, hyA2, hyHi⟩

/-! ### Part 3: Gadget 2 — `rSortRow` (`O(n log n)` via `rMergeSort`) -/

/-- Set up `rMergeSort` for row `rowMul ∈ {2, 3, 4}` (base `rowMul * gbN + 1`, scratch
`5 * gbN + 1`, length `rLen`) and sort in place. -/
def rSortRow (rowMul : ℕ) (rLen : Fin 24) : RCode 24 :=
  rSeqList [
    rConstW msOne 1,
    rConstW msL rowMul, rWordMul msBase msL gbN, rWordAdd msBase msBase msOne,
    rConstW msL 5, rWordMul msTmp msL gbN, rWordAdd msTmp msTmp msOne,
    rCopy msN rLen,
    rMergeSort]

theorem rSortRow_size (rowMul : ℕ) (rLen : Fin 24) : (rSortRow rowMul rLen).size = 74 := by
  simp [rSortRow, rMergeSort_size]

private theorem sorted_nat_list_eq {L : List ℕ} {g : ℕ → ℝ}
    (hperm : (sliceList g 0 L.length).Perm (sliceList (fun t ↦ (L[t]?.getD 0 : ℝ)) 0 L.length))
    (hpw : (sliceList g 0 L.length).Pairwise (· ≤ ·)) :
    let S := L.mergeSort (· ≤ ·)
    S.Perm L ∧ S.Pairwise (· ≤ ·) ∧
      ∀ (t : ℕ) (ht : t < S.length), g t = (S[t]'ht : ℝ) := by
  intro S
  have hSperm : S.Perm L := List.mergeSort_perm L (· ≤ ·)
  have hSpwB : S.Pairwise (fun a b ↦ decide (a ≤ b) = true) :=
    List.pairwise_mergeSort (le := fun a b : ℕ ↦ decide (a ≤ b))
      (fun _ _ _ h1 h2 ↦ decide_eq_true (le_trans (of_decide_eq_true h1) (of_decide_eq_true h2)))
      (fun a b ↦ by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total a b) L
  have hSpw : S.Pairwise (· ≤ ·) := hSpwB.imp fun h ↦ of_decide_eq_true h
  have hSlen : S.length = L.length := hSperm.length_eq
  have hLslice : sliceList (fun t ↦ (L[t]?.getD 0 : ℝ)) 0 L.length =
    L.map (fun a : ℕ ↦ (a : ℝ)) := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      have hi : i < L.length := by simpa using h1
      rw [sliceList_getElem]; simp [hi]
  have hPermR : (sliceList g 0 L.length).Perm (S.map (fun a : ℕ ↦ (a : ℝ))) := by
    rw [hLslice] at hperm
    exact hperm.trans (hSperm.symm.map _)
  have hSpwR : (S.map (fun a : ℕ ↦ (a : ℝ))).Pairwise (· ≤ ·) := by
    rw [List.pairwise_map]
    exact hSpw.imp fun h ↦ Nat.cast_le.2 h
  have hEq : sliceList g 0 L.length = S.map (fun a : ℕ ↦ (a : ℝ)) :=
    hPermR.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2) hpw hSpwR
  refine ⟨hSperm, hSpw, fun t ht ↦ ?_⟩
  have hget := congrArg (fun M : List ℝ ↦ M[t]?) hEq
  have htL : t < L.length := by omega
  simp only [List.getElem?_eq_getElem (by simp [htL] : t < (sliceList g 0 L.length).length),
    List.getElem?_eq_getElem (by simp [ht] : t < (S.map fun a : ℕ ↦ (a : ℝ)).length),
    Option.some.injEq] at hget
  rw [sliceList_getElem] at hget
  simpa using hget

theorem rSortRow_spec {w basePC : ℕ} {p : Program realRAM 24} {rowMul : ℕ} {rLen : Fin 24}
    (hRow : rowMul = 2 ∨ rowMul = 3 ∨ rowMul = 4) (hrLen : 16 ≤ rLen.val)
    (hAt : CodeAt p basePC (rSortRow rowMul rLen))
    {n : ℕ} {L : List ℕ} {x : Data realRAM 24}
    (hLle : L.length ≤ n) (hW : basePC + 6 * n + 100 < 2 ^ w)
    (hN : x.regs gbN = .inl n) (hLen : x.regs rLen = .inl L.length)
    (hMem : ∀ (t : ℕ) (ht : t < L.length), x.mem (rowMul * n + 1 + t) = .inr (L[t]'ht : ℝ)) :
    let S := L.mergeSort (· ≤ ·)
    ∃ (y : Data realRAM 24) (st : ℕ),
      RRuns w p basePC (rSortRow rowMul rLen) x y st ∧
      st ≤ (40 * n + 13) * Nat.clog 2 (n + 2) + 13 ∧
      S.Perm L ∧ S.Pairwise (· ≤ ·) ∧
      (∀ (t : ℕ) (ht : t < S.length), y.mem (rowMul * n + 1 + t) = .inr (S[t]'ht : ℝ)) ∧
      (∀ a, (a < rowMul * n + 1 ∨ rowMul * n + 1 + L.length ≤ a) →
        (a < 5 * n + 1 ∨ 5 * n + 1 + L.length ≤ a) → y.mem a = x.mem a) ∧
      (∀ reg : Fin 24, 16 ≤ reg.val → y.regs reg = x.regs reg) := by
  intro S
  have hrm5 : rowMul ≤ 4 := by rcases hRow with rfl | rfl | rfl <;> omega
  have h1 := RRuns.op (w := w) (codeAt_seq_left hAt) (by omega)
    (eval_constW (x := x) (d := msOne) (k := 1) (by omega))
  set s1 := x.set msOne (.inl 1)
  have hA2 := codeAt_seq_right hAt
  have h2 := RRuns.op (w := w) (codeAt_seq_left hA2) (by simp; omega)
    (eval_constW (x := s1) (d := msL) (k := rowMul) (by omega))
  set s2 := s1.set msL (.inl rowMul)
  have hA3 := codeAt_seq_right hA2
  have h3 := RRuns.op (w := w) (codeAt_seq_left hA3) (by simp; omega)
    (eval_wordMul (x := s2) (d := msBase) (a := msL) (b := gbN)
      (by simp +decide [s2, Data.set, Function.update]; rfl)
      (by simp +decide [s2, s1, Data.set, Function.update, hN]; rfl)
      (by omega) (by omega) (by nlinarith))
  set s3 := s2.set msBase (.inl (rowMul * n))
  have hA4 := codeAt_seq_right hA3
  have h4 := RRuns.op (w := w) (codeAt_seq_left hA4)
    (by simp; omega)
    (eval_wordAdd (x := s3) (d := msBase) (a := msBase) (b := msOne)
      (by simp +decide [s3, Data.set, Function.update]; rfl)
      (by simp +decide [s3, s2, s1, Data.set, Function.update]; rfl) (by nlinarith))
  set s4 := s3.set msBase (.inl (rowMul * n + 1))
  have hA5 := codeAt_seq_right hA4
  have h5 := RRuns.op (w := w) (codeAt_seq_left hA5)
    (by simp; omega)
    (eval_constW (x := s4) (d := msL) (k := 5) (by omega))
  set s5 := s4.set msL (.inl 5)
  have hA6 := codeAt_seq_right hA5
  have h6 := RRuns.op (w := w) (codeAt_seq_left hA6)
    (by simp; omega)
    (eval_wordMul (x := s5) (d := msTmp) (a := msL) (b := gbN)
      (by simp +decide [s5, Data.set, Function.update]; rfl)
      (by simp +decide [s5, s4, s3, s2, s1, Data.set, Function.update, hN]; rfl)
      (by omega) (by omega) (by omega))
  set s6 := s5.set msTmp (.inl (5 * n))
  have hA7 := codeAt_seq_right hA6
  have h7 := RRuns.op (w := w) (codeAt_seq_left hA7)
    (by simp; omega)
    (eval_wordAdd (x := s6) (d := msTmp) (a := msTmp) (b := msOne)
      (by simp +decide [s6, Data.set, Function.update]; rfl)
      (by simp +decide [s6, s5, s4, s3, s2, s1, Data.set, Function.update]; rfl) (by omega))
  set s7 := s6.set msTmp (.inl (5 * n + 1))
  have hA8 := codeAt_seq_right hA7
  have hrLen_s7 : s7.regs rLen = .inl L.length := by
    have h1' : rLen ≠ msTmp := fun heq ↦ by rw [heq] at hrLen; simp at hrLen
    have h2' : rLen ≠ msL := fun heq ↦ by rw [heq] at hrLen; simp at hrLen
    have h3' : rLen ≠ msBase := fun heq ↦ by rw [heq] at hrLen; simp at hrLen
    have h4' : rLen ≠ msOne := fun heq ↦ by rw [heq] at hrLen; simp at hrLen
    simp [s7, s6, s5, s4, s3, s2, s1, Data.set, Function.update, h1', h2', h3', h4', hLen]
  have h8 := RRuns.op (w := w) (codeAt_seq_left hA8)
    (by simp; omega)
    (eval_copy_word (x := s7) (d := msN) (s := rLen) hrLen_s7 (by omega))
  set s8 := s7.set msN (.inl L.length)
  have hMSAt : CodeAt p _ rMergeSort := codeAt_seq_right hA8
  obtain ⟨y, g, stMS, hRMS, hstMS, hperm, hpw, hyMem, hyPres, hyRegs⟩ :=
    rMergeSort_spec (w := w) (x := s8) hMSAt
      (by rw [rMergeSort_size]; simp; omega)
      (baseAddr := rowMul * n + 1) (tmpAddr := 5 * n + 1) (n := L.length)
      (f := fun t ↦ (L[t]?.getD 0 : ℝ))
      (by nlinarith) (by omega) (by omega) (Or.inl (by nlinarith))
      (by simp +decide [s8, s7, s6, s5, s4, Data.set, Function.update])
      (by simp +decide [s8, s7, Data.set, Function.update])
      (by simp +decide [s8, Data.set, Function.update])
      (fun t ht ↦ by simpa [s8, s7, s6, s5, s4, s3, s2, s1, Data.set, ht] using hMem t ht)
  obtain ⟨hSperm, hSpw, hSg⟩ := sorted_nat_list_eq hperm hpw
  have hclog_le : Nat.clog 2 L.length ≤ Nat.clog 2 (n + 2) := Nat.clog_mono_right 2 (by omega)
  have hst_bound : 8 + stMS ≤ (40 * n + 13) * Nat.clog 2 (n + 2) + 13 := by
    have hmul : (40 * L.length + 13) * Nat.clog 2 L.length ≤
        (40 * n + 13) * Nat.clog 2 (n + 2) :=
      Nat.mul_le_mul (by omega) hclog_le
    omega
  have hAll : RRuns w p basePC (rSortRow rowMul rLen) x y (8 + stMS) := by
    have h := h1.seq (h2.seq (h3.seq (h4.seq (h5.seq (h6.seq (h7.seq (h8.seq hRMS)))))))
    exact (show 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + stMS))))))) = 8 + stMS by omega) ▸ h
  refine ⟨y, 8 + stMS, hAll, hst_bound, hSperm, hSpw,
    fun t ht ↦ by
      have htL : t < L.length := by rw [← hSperm.length_eq]; exact ht
      rw [hyMem t htL, hSg t ht],
    hyPres,
    fun reg hreg ↦ ?_⟩
  rw [hyRegs reg hreg]
  have h1' : reg ≠ msN := fun heq ↦ by rw [heq] at hreg; simp at hreg
  have h2' : reg ≠ msTmp := fun heq ↦ by rw [heq] at hreg; simp at hreg
  have h3' : reg ≠ msL := fun heq ↦ by rw [heq] at hreg; simp at hreg
  have h4' : reg ≠ msBase := fun heq ↦ by rw [heq] at hreg; simp at hreg
  have h5' : reg ≠ msOne := fun heq ↦ by rw [heq] at hreg; simp at hreg
  simp [s8, s7, s6, s5, s4, s3, s2, s1, Data.set, Function.update, h1', h2', h3', h4', h5']

end Papers.arxiv_2604_23330

end
