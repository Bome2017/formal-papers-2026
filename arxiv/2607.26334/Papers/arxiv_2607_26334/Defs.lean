module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Aurora Hiveley and Doron Zeilberger,
"The Combinatorics of Multi-Lane Merging", arXiv:2607.26334 (v1),
https://arxiv.org/abs/2607.26334.
Original paper copyright (c) 2026 Aurora Hiveley and Doron Zeilberger, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by or affiliation with the original authors is implied.
See Papers/arxiv_2607_26334/README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.FinCases

/-!
# Multi-Lane Arrival Sequences, End States, and Bounces

This module formalizes Section 1 and the arrival-side bounce definition of
Section 2.2 of Aurora Hiveley and Doron Zeilberger,
*"The Combinatorics of Multi-Lane Merging"*, `arXiv:2607.26334v1`.

Lanes are indexed from right to left by `Fin k` (`0` for the rightmost lane, `1` for the second
lane from the right, ..., `k - 1` for the leftmost lane), and cars in an arrival sequence of length
`n` are indexed in arrival order by `Fin n`. A car with preference `p : Fin k` inspects the
`p.val + 1` rightmost lanes `{l : Fin k | l ≤ p}` and enters the rightmost lane achieving the
minimum current occupancy among those lanes.

## Main declarations

- `Papers.arxiv_2607_26334.TwoLaneArrivalSeq`: two-lane arrival sequences of length `n`.
- `Papers.arxiv_2607_26334.ArrivalSeq`: `k`-lane arrival sequences of length `n`.
- `Papers.arxiv_2607_26334.arrivalStep`: lane chosen by a car with preference `p` given current
  lane lengths `x`.
- `Papers.arxiv_2607_26334.arrivalNextLengths`: updated lane lengths after one car merges.
- `Papers.arxiv_2607_26334.arrivalLengthsAt`: lane-length vector after the first `t` cars.
- `Papers.arxiv_2607_26334.arrivalChosenLane`: lane entered by car `t` during resolution.
- `Papers.arxiv_2607_26334.arrivalEndState`: final lane-length vector `(x_1, ..., x_k)`.
- `Papers.arxiv_2607_26334.ArrivalResolvesToEndState`: resolution of an arrival sequence to an
  end state.
- `Papers.arxiv_2607_26334.IsBounce`: bounce predicate at car `t` of an arrival sequence.
- `Papers.arxiv_2607_26334.arrivalLaneCars`: ordered list of cars occupying each lane, together
  with concrete verification of the 8-car two-lane example `11222121`.

## Source correspondence

Source file: `main.tex` (`arXiv:2607.26334v1`)

- Unlabelled Definition (`main.tex:61-63`): `Papers.arxiv_2607_26334.TwoLaneArrivalSeq`.
- `\label{ex:arrseq}` (`main.tex:65-67`): `Papers.arxiv_2607_26334.exampleArrivalSeq`,
  `Papers.arxiv_2607_26334.arrivalLaneCars_exampleArrivalSeq_right`,
  `Papers.arxiv_2607_26334.arrivalLaneCars_exampleArrivalSeq_left`,
  `Papers.arxiv_2607_26334.arrivalEndState_exampleArrivalSeq`.
- `\label{def:gen_arr_seq}` (`main.tex:81-83`): `Papers.arxiv_2607_26334.ArrivalSeq`,
  `Papers.arxiv_2607_26334.arrivalStep`, `Papers.arxiv_2607_26334.arrivalLengthsAt`.
- Unlabelled Definition (`main.tex:87-89`): `Papers.arxiv_2607_26334.arrivalEndState`,
  `Papers.arxiv_2607_26334.ArrivalResolvesToEndState`.
- Unlabelled Definition (`main.tex:176-178`): `Papers.arxiv_2607_26334.IsBounce`,
  `Papers.arxiv_2607_26334.isBounce_iff_exists_tie`.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2607_26334

/-! ### Arrival Sequences and Single-Step Merging -/

/-- A `k`-lane **arrival sequence** of length `n` assigns to each arriving car `t : Fin n` a
preference `p : Fin k`, where `p` indicates that the car considers the `p.val + 1` rightmost lanes
`{l : Fin k | l ≤ p}` and enters the rightmost lane of minimum occupancy among them. -/
abbrev ArrivalSeq (n k : ℕ) : Type := Fin n → Fin k

/-- A 2-lane **arrival sequence** of length `n` is a binary preference sequence `Fin n → Fin 2`,
where `0` prefers the right lane and `1` prefers the shorter of the two lanes (opting for the right
lane `0` in the event of a tie). -/
abbrev TwoLaneArrivalSeq (n : ℕ) : Type := ArrivalSeq n 2

/-- The finite set of `p.val + 1` rightmost lanes `{l : Fin k | l ≤ p}` inspected by a car with
preference `p : Fin k`. -/
def consideredLanes {k : ℕ} (p : Fin k) : Finset (Fin k) :=
  Finset.univ.filter (· ≤ p)

@[simp]
theorem mem_consideredLanes {k : ℕ} {p l : Fin k} :
    l ∈ consideredLanes p ↔ l ≤ p := by
  simp only [consideredLanes, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Every car's considered lane set contains its own preference index `p` and is therefore
nonempty. -/
theorem consideredLanes_nonempty {k : ℕ} (p : Fin k) : (consideredLanes p).Nonempty :=
  ⟨p, mem_consideredLanes.mpr le_rfl⟩

/-- The minimum occupancy among the `p.val + 1` rightmost lanes `{l : Fin k | l ≤ p}` for lane
lengths `x : Fin k → ℕ`. -/
def minConsideredLength {k : ℕ} (x : Fin k → ℕ) (p : Fin k) : ℕ :=
  (consideredLanes p).inf' (consideredLanes_nonempty p) x

/-- The subset of lanes among `{l : Fin k | l ≤ p}` achieving the minimum occupancy
`minConsideredLength x p`. -/
def tiedShortestLanes {k : ℕ} (x : Fin k → ℕ) (p : Fin k) : Finset (Fin k) :=
  (consideredLanes p).filter fun l ↦ x l = minConsideredLength x p

@[simp]
theorem mem_tiedShortestLanes {k : ℕ} {x : Fin k → ℕ} {p l : Fin k} :
    l ∈ tiedShortestLanes x p ↔ l ≤ p ∧ x l = minConsideredLength x p := by
  simp only [tiedShortestLanes, Finset.mem_filter, mem_consideredLanes]

/-- At least one lane in `{l : Fin k | l ≤ p}` attains `minConsideredLength x p`. -/
theorem tiedShortestLanes_nonempty {k : ℕ} (x : Fin k → ℕ) (p : Fin k) :
    (tiedShortestLanes x p).Nonempty := by
  obtain ⟨l, hl, hmin⟩ :=
    Finset.exists_mem_eq_inf' (consideredLanes_nonempty p) x
  exact ⟨l, mem_tiedShortestLanes.mpr ⟨mem_consideredLanes.mp hl, hmin.symm⟩⟩

/-- **Single-car lane choice**: given current lane occupancies `x : Fin k → ℕ` and preference
`p : Fin k`, the car scans `{l : Fin k | l ≤ p}` from right to left (`0` up to `p`), keeping the
rightmost lane achieving the minimum occupancy. -/
def arrivalStep {k : ℕ} (x : Fin k → ℕ) (p : Fin k) : Fin k :=
  ((List.finRange k).filter (· ≤ p)).foldl
    (fun best l ↦ if x l < x best then l else best)
    ⟨0, Nat.zero_lt_of_lt p.isLt⟩

private theorem foldl_best_props {k : ℕ} (x : Fin k → ℕ) :
    ∀ (L : List (Fin k)) (init : Fin k),
      (∀ l ∈ L, init ≤ l) →
      L.Pairwise (· < ·) →
      let m := L.foldl (fun best l ↦ if x l < x best then l else best) init
      (m = init ∨ m ∈ L) ∧ (∀ l ∈ init :: L, x m ≤ x l) ∧
        (∀ l ∈ init :: L, x l ≤ x m → m ≤ l) := by
  intro L
  induction L with
  | nil =>
    intro init _ _
    refine ⟨Or.inl rfl, fun l hl ↦ ?_, fun l hl _ ↦ ?_⟩
    · rcases List.mem_cons.mp hl with rfl | h
      · exact le_rfl
      · exact False.elim (List.not_mem_nil h)
    · rcases List.mem_cons.mp hl with rfl | h
      · exact le_rfl
      · exact False.elim (List.not_mem_nil h)
  | cons a tl ih =>
    intro init hinit hpw
    rw [List.pairwise_cons] at hpw
    simp only [List.foldl_cons]
    by_cases hxa : x a < x init
    · rw [ite_eq_left hxa]
      have hatl : ∀ l ∈ tl, a ≤ l := fun l hl ↦ (hpw.1 l hl).le
      obtain ⟨hmem, hmin, hfirst⟩ := ih a hatl hpw.2
      refine ⟨?_, ?_, ?_⟩
      · rcases hmem with hm | htl
        · rw [hm]
          exact Or.inr List.mem_cons_self
        · exact Or.inr (List.mem_cons_of_mem a htl)
      · intro l hl
        rcases List.mem_cons.mp hl with rfl | hl'
        · exact (hmin a List.mem_cons_self).trans hxa.le
        · exact hmin l hl'
      · intro l hl hxl
        rcases List.mem_cons.mp hl with rfl | hl'
        · exfalso
          have hma : x _ ≤ x a := hmin a List.mem_cons_self
          omega
        · exact hfirst l hl' hxl
    · rw [ite_eq_right hxa]
      have hinittl : ∀ l ∈ tl, init ≤ l := fun l hl ↦ hinit l (List.mem_cons_of_mem a hl)
      obtain ⟨hmem, hmin, hfirst⟩ := ih init hinittl hpw.2
      refine ⟨?_, ?_, ?_⟩
      · rcases hmem with hm | htl
        · exact Or.inl hm
        · exact Or.inr (List.mem_cons_of_mem a htl)
      · intro l hl
        rcases List.mem_cons.mp hl with hli | hl'
        · rw [hli]
          exact hmin init List.mem_cons_self
        · rcases List.mem_cons.mp hl' with hla | hl''
          · rw [hla]
            exact (hmin init List.mem_cons_self).trans (Nat.le_of_not_lt hxa)
          · exact hmin l (List.mem_cons_of_mem init hl'')
      · intro l hl hxl
        rcases List.mem_cons.mp hl with hli | hl'
        · rw [hli]
          exact hfirst init List.mem_cons_self (hli ▸ hxl)
        · rcases List.mem_cons.mp hl' with hla | hl''
          · rw [hla] at hxl ⊢
            have hinit_le : _ ≤ init :=
              hfirst init List.mem_cons_self ((Nat.le_of_not_lt hxa).trans hxl)
            exact hinit_le.trans (hinit a List.mem_cons_self)
          · exact hfirst l (List.mem_cons_of_mem init hl'') hxl

/-- Equivalence between the scan-based definition of `arrivalStep` and the minimum element of
`tiedShortestLanes x p`. -/
theorem arrivalStep_eq_min' {k : ℕ} (x : Fin k → ℕ) (p : Fin k) :
    arrivalStep x p = (tiedShortestLanes x p).min' (tiedShortestLanes_nonempty x p) := by
  let init : Fin k := ⟨0, Nat.zero_lt_of_lt p.isLt⟩
  let L : List (Fin k) := (List.finRange k).filter (· ≤ p)
  have hdef :
      arrivalStep x p = L.foldl (fun best l ↦ if x l < x best then l else best) init :=
    rfl
  have hinit : ∀ l ∈ L, init ≤ l := fun l _ ↦ Fin.le_def.mpr (Nat.zero_le l.val)
  have hpw : L.Pairwise (· < ·) := (List.pairwise_lt_finRange k).filter _
  obtain ⟨hmem, hmin, hfirst⟩ := foldl_best_props x L init hinit hpw
  rw [← hdef] at hmem hmin hfirst
  have hm_le_p : arrivalStep x p ≤ p := by
    rcases hmem with h0 | hL
    · rw [h0]
      exact Fin.le_def.mpr (Nat.zero_le _)
    · simp only [L, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hL
      exact hL
  have hall : ∀ l : Fin k, l ≤ p → l ∈ init :: L := by
    intro l hlp
    refine List.mem_cons_of_mem init ?_
    simp only [L, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
    exact hlp
  have hm_eq_min : x (arrivalStep x p) = minConsideredLength x p := by
    apply le_antisymm
    · rw [minConsideredLength, Finset.le_inf'_iff]
      intro l hl
      exact hmin l (hall l (mem_consideredLanes.mp hl))
    · exact Finset.inf'_le x (mem_consideredLanes.mpr hm_le_p)
  have hm_tied : arrivalStep x p ∈ tiedShortestLanes x p :=
    mem_tiedShortestLanes.mpr ⟨hm_le_p, hm_eq_min⟩
  apply le_antisymm
  · obtain ⟨l₀, hl₀⟩ : ∃ l₀, l₀ = (tiedShortestLanes x p).min' (tiedShortestLanes_nonempty x p) :=
      ⟨_, rfl⟩
    rw [← hl₀]
    have hl₀_mem : l₀ ∈ tiedShortestLanes x p := by
      rw [hl₀]
      exact Finset.min'_mem _ _
    obtain ⟨hl₀p, hxl₀⟩ := mem_tiedShortestLanes.mp hl₀_mem
    exact hfirst l₀ (hall l₀ hl₀p) (by omega)
  · exact Finset.min'_le _ _ hm_tied

/-- The chosen lane `arrivalStep x p` always belongs to `tiedShortestLanes x p`. -/
theorem arrivalStep_mem_tiedShortestLanes {k : ℕ} (x : Fin k → ℕ) (p : Fin k) :
    arrivalStep x p ∈ tiedShortestLanes x p := by
  rw [arrivalStep_eq_min']
  exact Finset.min'_mem (tiedShortestLanes x p) (tiedShortestLanes_nonempty x p)

/-- A car with preference `p` never enters a lane strictly to the left of `p`. -/
theorem arrivalStep_le {k : ℕ} (x : Fin k → ℕ) (p : Fin k) :
    arrivalStep x p ≤ p :=
  (mem_tiedShortestLanes.mp (arrivalStep_mem_tiedShortestLanes x p)).1

/-- A car preferring the rightmost lane `0` always enters lane `0`. -/
@[simp]
theorem arrivalStep_zero {k : ℕ} [NeZero k] (x : Fin k → ℕ) :
    arrivalStep x 0 = 0 :=
  le_antisymm (arrivalStep_le x 0) (Fin.zero_le _)

/-- When lane lengths `x` are weakly decreasing (`Antitone x`), the minimum occupancy among
`{l : Fin k | l ≤ p}` is attained at `p` itself. -/
@[simp]
theorem minConsideredLength_of_antitone {k : ℕ} {x : Fin k → ℕ} (hx : Antitone x) (p : Fin k) :
    minConsideredLength x p = x p := by
  apply le_antisymm
  · exact Finset.inf'_le x (mem_consideredLanes.mpr le_rfl)
  · rw [minConsideredLength, Finset.le_inf'_iff]
    intro l hl
    exact hx (mem_consideredLanes.mp hl)

/-- For weakly decreasing lane lengths `x`, the chosen lane has the same occupancy as lane `p`. -/
theorem apply_arrivalStep_of_antitone {k : ℕ} {x : Fin k → ℕ} (hx : Antitone x) (p : Fin k) :
    x (arrivalStep x p) = x p := by
  have hmem := (mem_tiedShortestLanes.mp (arrivalStep_mem_tiedShortestLanes x p)).2
  rw [minConsideredLength_of_antitone hx] at hmem
  exact hmem

/-- For weakly decreasing lane lengths `x`, every lane strictly to the right of `arrivalStep x p`
is strictly longer than lane `p`. -/
theorem lt_apply_of_lt_arrivalStep {k : ℕ} {x : Fin k → ℕ} (hx : Antitone x) {p l : Fin k}
    (hl : l < arrivalStep x p) : x p < x l := by
  have hlp : l ≤ p := hl.le.trans (arrivalStep_le x p)
  have hle : x p ≤ x l := hx hlp
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hmem : l ∈ tiedShortestLanes x p := by
    rw [mem_tiedShortestLanes, minConsideredLength_of_antitone hx]
    exact ⟨hlp, heq.symm⟩
  have hmin : arrivalStep x p ≤ l := by
    rw [arrivalStep_eq_min']
    exact Finset.min'_le _ l hmem
  exact not_lt_of_ge hmin hl

/-- Exact characterization of `arrivalStep x p` on weakly decreasing lane configurations:
`arrivalStep x p = i` iff `i ≤ p`, `x i = x p`, and every lane `l < i` satisfies `x p < x l`. -/
theorem arrivalStep_eq_iff_of_antitone {k : ℕ} {x : Fin k → ℕ} (hx : Antitone x) {p i : Fin k} :
    arrivalStep x p = i ↔ i ≤ p ∧ x i = x p ∧ ∀ l < i, x p < x l := by
  constructor
  · rintro rfl
    exact ⟨arrivalStep_le x p, apply_arrivalStep_of_antitone hx p,
      fun l hl ↦ lt_apply_of_lt_arrivalStep hx hl⟩
  · rintro ⟨hip, hxi, hlt⟩
    have himem : i ∈ tiedShortestLanes x p := by
      rw [mem_tiedShortestLanes, minConsideredLength_of_antitone hx]
      exact ⟨hip, hxi⟩
    have hle : arrivalStep x p ≤ i := by
      rw [arrivalStep_eq_min']
      exact Finset.min'_le _ i himem
    refine le_antisymm hle ?_
    by_contra hnot
    have hlt' : arrivalStep x p < i := lt_of_not_ge hnot
    have hxp : x p < x (arrivalStep x p) := hlt _ hlt'
    rw [apply_arrivalStep_of_antitone hx p] at hxp
    exact lt_irrefl _ hxp

/-- Updated lane-length configuration after a car with preference `p` merges into `x`. -/
def arrivalNextLengths {k : ℕ} (x : Fin k → ℕ) (p : Fin k) : Fin k → ℕ :=
  Function.update x (arrivalStep x p) (x (arrivalStep x p) + 1)

theorem arrivalNextLengths_def {k : ℕ} (x : Fin k → ℕ) (p : Fin k) :
    arrivalNextLengths x p =
      Function.update x (arrivalStep x p) (x (arrivalStep x p) + 1) :=
  rfl

@[simp]
theorem arrivalNextLengths_apply {k : ℕ} (x : Fin k → ℕ) (p i : Fin k) :
    arrivalNextLengths x p i =
      if i = arrivalStep x p then x (arrivalStep x p) + 1 else x i := by
  simp only [arrivalNextLengths, Function.update_apply]

/-- Single-step merging preserves weak decrease of lane lengths from right to left. -/
theorem arrivalNextLengths_antitone {k : ℕ} {x : Fin k → ℕ} (hx : Antitone x) (p : Fin k) :
    Antitone (arrivalNextLengths x p) := by
  intro a b hab
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · simp only [arrivalNextLengths_apply]
    by_cases hb : b = arrivalStep x p
    · have ha : a ≠ arrivalStep x p := by
        rw [← hb]
        exact hlt.ne
      rw [ite_eq_left hb, ite_eq_right ha]
      have hlt_x : x p < x a := lt_apply_of_lt_arrivalStep hx (hb ▸ hlt)
      rw [apply_arrivalStep_of_antitone hx p]
      omega
    · rw [ite_eq_right hb]
      by_cases ha : a = arrivalStep x p
      · rw [ite_eq_left ha]
        have hba : x b ≤ x (arrivalStep x p) := hx (ha ▸ hab)
        omega
      · rw [ite_eq_right ha]
        exact hx hab

/-- Single-step merging increments total car count across all lanes by `1`. -/
theorem sum_arrivalNextLengths {k : ℕ} (x : Fin k → ℕ) (p : Fin k) :
    ∑ i : Fin k, arrivalNextLengths x p i = (∑ i : Fin k, x i) + 1 := by
  have hmem : arrivalStep x p ∈ (Finset.univ : Finset (Fin k)) := Finset.mem_univ _
  rw [← Finset.add_sum_erase _ _ hmem]
  rw [← Finset.add_sum_erase _ x hmem]
  simp only [arrivalNextLengths_apply, ↓reduceIte]
  have hrest :
      ∑ i ∈ Finset.univ.erase (arrivalStep x p),
          (if i = arrivalStep x p then x (arrivalStep x p) + 1 else x i) =
        ∑ i ∈ Finset.univ.erase (arrivalStep x p), x i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [ite_eq_right (Finset.ne_of_mem_erase hi)]
  rw [hrest]
  omega

/-! ### Full Sequence Resolution, End States, and Bounces -/

/-- Lane-length configuration `(x_1, ..., x_k)` after resolving the first `t` cars of an arrival
sequence `A : Fin n → Fin k`. -/
def arrivalLengthsAt {n k : ℕ} (A : Fin n → Fin k) (t : Fin (n + 1)) : Fin k → ℕ :=
  Fin.induction (fun _ ↦ 0) (fun s xs ↦ arrivalNextLengths xs (A s)) t

@[simp]
theorem arrivalLengthsAt_zero {n k : ℕ} (A : Fin n → Fin k) :
    arrivalLengthsAt A 0 = fun _ ↦ 0 :=
  rfl

@[simp]
theorem arrivalLengthsAt_succ {n k : ℕ} (A : Fin n → Fin k) (t : Fin n) :
    arrivalLengthsAt A t.succ = arrivalNextLengths (arrivalLengthsAt A t.castSucc) (A t) := by
  simp only [arrivalLengthsAt, Fin.induction_succ]

/-- The lane entered by car `t : Fin n` during the resolution of `A`. -/
def arrivalChosenLane {n k : ℕ} (A : Fin n → Fin k) (t : Fin n) : Fin k :=
  arrivalStep (arrivalLengthsAt A t.castSucc) (A t)

theorem arrivalChosenLane_def {n k : ℕ} (A : Fin n → Fin k) (t : Fin n) :
    arrivalChosenLane A t = arrivalStep (arrivalLengthsAt A t.castSucc) (A t) :=
  rfl

/-- The **end state** `(x_1, ..., x_k)` to which an arrival sequence `A : Fin n → Fin k` resolves
after all `n` cars have merged. -/
def arrivalEndState {n k : ℕ} (A : Fin n → Fin k) : Fin k → ℕ :=
  arrivalLengthsAt A (Fin.last n)

theorem arrivalEndState_def {n k : ℕ} (A : Fin n → Fin k) :
    arrivalEndState A = arrivalLengthsAt A (Fin.last n) :=
  rfl

@[simp]
theorem arrivalEndState_zero {k : ℕ} (A : Fin 0 → Fin k) :
    arrivalEndState A = fun _ ↦ 0 :=
  rfl

/-- Predicate expressing that `A` resolves to the end state `x`. -/
def ArrivalResolvesToEndState {n k : ℕ} (A : Fin n → Fin k) (x : Fin k → ℕ) : Prop :=
  arrivalEndState A = x

@[simp]
theorem arrivalResolvesToEndState_iff {n k : ℕ} (A : Fin n → Fin k) (x : Fin k → ℕ) :
    ArrivalResolvesToEndState A x ↔ arrivalEndState A = x :=
  Iff.rfl

/-- At every step `t` during resolution of `A`, the lane lengths are weakly decreasing from right
to left. -/
theorem arrivalLengthsAt_antitone {n k : ℕ} (A : Fin n → Fin k) (t : Fin (n + 1)) :
    Antitone (arrivalLengthsAt A t) := by
  induction t using Fin.induction with
  | zero =>
    intro _ _ _
    exact le_rfl
  | succ s ih =>
    rw [arrivalLengthsAt_succ]
    exact arrivalNextLengths_antitone ih (A s)

/-- Every arrival sequence resolves to a weakly decreasing end state `x_1 ≥ x_2 ≥ ⋯ ≥ x_k`. -/
theorem arrivalEndState_antitone {n k : ℕ} (A : Fin n → Fin k) :
    Antitone (arrivalEndState A) :=
  arrivalLengthsAt_antitone A (Fin.last n)

/-- After `t` cars have merged, the sum of lane lengths equals `t`. -/
@[simp]
theorem sum_arrivalLengthsAt {n k : ℕ} {A : Fin n → Fin k} (hk : 0 < k) (t : Fin (n + 1)) :
    ∑ i : Fin k, arrivalLengthsAt A t i = t.val := by
  have _ : NeZero k := ⟨Nat.ne_of_gt hk⟩
  induction t using Fin.induction with
  | zero =>
    simp only [arrivalLengthsAt_zero, Finset.sum_const_zero, Fin.val_zero]
  | succ s ih =>
    rw [arrivalLengthsAt_succ, sum_arrivalNextLengths, ih, Fin.val_succ, Fin.val_castSucc]

/-- For `k > 0`, the end state of an arrival sequence of length `n` sums to `n`. -/
@[simp]
theorem sum_arrivalEndState {n k : ℕ} {A : Fin n → Fin k} (hk : 0 < k) :
    ∑ i : Fin k, arrivalEndState A i = n := by
  rw [arrivalEndState_def, sum_arrivalLengthsAt hk (Fin.last n), Fin.val_last]

/-- Appending a car `p` via `Fin.snoc` leaves all intermediate lane configurations at steps
`t.castSucc` unchanged. -/
@[simp]
theorem arrivalLengthsAt_snoc_castSucc {n k : ℕ} (A : Fin n → Fin k) (p : Fin k)
    (t : Fin (n + 1)) :
    arrivalLengthsAt (Fin.snoc A p) t.castSucc = arrivalLengthsAt A t := by
  induction t using Fin.induction with
  | zero =>
    rfl
  | succ s ih =>
    rw [← Fin.succ_castSucc, arrivalLengthsAt_succ, arrivalLengthsAt_succ, ih, Fin.snoc_castSucc]

/-- Appending a car `p` via `Fin.snoc` advances the end state by `arrivalNextLengths`. -/
@[simp]
theorem arrivalEndState_snoc {n k : ℕ} (A : Fin n → Fin k) (p : Fin k) :
    arrivalEndState (Fin.snoc A p) = arrivalNextLengths (arrivalEndState A) p := by
  rw [arrivalEndState_def, ← Fin.succ_last, arrivalLengthsAt_succ, arrivalLengthsAt_snoc_castSucc,
    Fin.snoc_last, ← arrivalEndState_def]

/-- Appending a car `p` leaves the lane choices of the first `n` cars unchanged. -/
@[simp]
theorem arrivalChosenLane_snoc_castSucc {n k : ℕ} (A : Fin n → Fin k) (p : Fin k) (t : Fin n) :
    arrivalChosenLane (Fin.snoc A p) t.castSucc = arrivalChosenLane A t := by
  rw [arrivalChosenLane_def, arrivalChosenLane_def, arrivalLengthsAt_snoc_castSucc,
    Fin.snoc_castSucc]

/-- The final car in `Fin.snoc A p` chooses `arrivalStep (arrivalEndState A) p`. -/
@[simp]
theorem arrivalChosenLane_snoc_last {n k : ℕ} (A : Fin n → Fin k) (p : Fin k) :
    arrivalChosenLane (Fin.snoc A p) (Fin.last n) = arrivalStep (arrivalEndState A) p := by
  rw [arrivalChosenLane_def, arrivalLengthsAt_snoc_castSucc, Fin.snoc_last, ← arrivalEndState_def]

/-- A **bounce** occurs at car `t` of `A` when car `t` has preference `A t > 0` (1-indexed `i > 1`)
and enters a lane strictly further to the right (`arrivalChosenLane A t < A t`) because of a tie
between lane lengths. -/
def IsBounce {n k : ℕ} (A : Fin n → Fin k) (t : Fin n) : Prop :=
  arrivalChosenLane A t < A t

@[simp]
theorem isBounce_iff {n k : ℕ} (A : Fin n → Fin k) (t : Fin n) :
    IsBounce A t ↔ arrivalChosenLane A t < A t :=
  Iff.rfl

instance instDecidableIsBounce {n k : ℕ} (A : Fin n → Fin k) (t : Fin n) :
    Decidable (IsBounce A t) :=
  inferInstanceAs (Decidable (arrivalChosenLane A t < A t))

/-- A bounce occurs at car `t` if and only if car `t` has preference `A t > 0` and at least one
lane strictly to the right of `A t` is tied in length with lane `A t` when car `t` arrives. -/
theorem isBounce_iff_exists_tie {n k : ℕ} (A : Fin n → Fin k) (t : Fin n) :
    IsBounce A t ↔
      0 < (A t).val ∧
        ∃ l < A t, arrivalLengthsAt A t.castSucc l = arrivalLengthsAt A t.castSucc (A t) := by
  have hx := arrivalLengthsAt_antitone A t.castSucc
  constructor
  · intro hb
    rw [isBounce_iff] at hb
    refine ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) hb, arrivalChosenLane A t, hb, ?_⟩
    exact apply_arrivalStep_of_antitone hx (A t)
  · rintro ⟨_, l, hl, htie⟩
    rw [isBounce_iff, arrivalChosenLane_def]
    by_contra hge
    have hle : A t ≤ arrivalStep (arrivalLengthsAt A t.castSucc) (A t) := le_of_not_gt hge
    have heq : arrivalStep (arrivalLengthsAt A t.castSucc) (A t) = A t :=
      le_antisymm (arrivalStep_le _ _) hle
    have hlt : arrivalLengthsAt A t.castSucc (A t) < arrivalLengthsAt A t.castSucc l :=
      lt_apply_of_lt_arrivalStep hx (heq.symm ▸ hl)
    exact absurd htie hlt.ne'

/-- Appending a car `p` leaves the bounce status of the first `n` cars unchanged. -/
theorem isBounce_snoc_castSucc {n k : ℕ} (A : Fin n → Fin k) (p : Fin k) (t : Fin n) :
    IsBounce (Fin.snoc A p) t.castSucc ↔ IsBounce A t := by
  rw [isBounce_iff, isBounce_iff, arrivalChosenLane_snoc_castSucc, Fin.snoc_castSucc]

/-! ### Ordered Lane Occupancy Lists and Fast Concrete Evaluation -/

/-- The strictly increasing list of cars (in arrival order) that merge into lane `i`. -/
def arrivalLaneCars {n k : ℕ} (A : Fin n → Fin k) (i : Fin k) : List (Fin n) :=
  (List.finRange n).filter fun t ↦ decide (arrivalChosenLane A t = i)

/-- The number of cars occupying lane `i` at time `t` equals `arrivalLengthsAt A t i`. -/
theorem card_filter_arrivalChosenLane_lt {n k : ℕ} (A : Fin n → Fin k) (t : Fin (n + 1))
    (i : Fin k) :
    (Finset.univ.filter fun s : Fin n ↦ s.val < t.val ∧ arrivalChosenLane A s = i).card =
      arrivalLengthsAt A t i := by
  induction t using Fin.induction with
  | zero =>
    simp only [Fin.val_zero, Nat.not_lt_zero, false_and, Finset.filter_false, Finset.card_empty,
      arrivalLengthsAt_zero]
  | succ r ih =>
    rw [arrivalLengthsAt_succ, arrivalNextLengths_apply, ← arrivalChosenLane_def]
    have hsplit :
        (Finset.univ.filter fun s : Fin n ↦ s.val < r.succ.val ∧ arrivalChosenLane A s = i) =
          if i = arrivalChosenLane A r then
            insert r
              (Finset.univ.filter fun s : Fin n ↦
                s.val < r.castSucc.val ∧ arrivalChosenLane A s = i)
          else
            Finset.univ.filter fun s : Fin n ↦
              s.val < r.castSucc.val ∧ arrivalChosenLane A s = i := by
      ext s
      simp only [Fin.val_succ, Fin.val_castSucc]
      by_cases hi : i = arrivalChosenLane A r
      · rw [ite_eq_left hi]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨hlt, hs⟩
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hlt' | heq
          · exact Or.inr ⟨hlt', hs⟩
          · exact Or.inl (Fin.ext heq)
        · rintro (rfl | ⟨hlt', hs⟩)
          · exact ⟨Nat.lt_succ_self _, hi.symm⟩
          · exact ⟨Nat.lt_succ_of_lt hlt', hs⟩
      · rw [ite_eq_right hi]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hlt, hs⟩
          refine ⟨?_, hs⟩
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hlt' | heq
          · exact hlt'
          · exfalso
            have hsr : s = r := Fin.ext heq
            exact hi (hsr ▸ hs.symm)
        · rintro ⟨hlt', hs⟩
          exact ⟨Nat.lt_succ_of_lt hlt', hs⟩
    rw [hsplit]
    by_cases hi : i = arrivalChosenLane A r
    · rw [ite_eq_left hi, ite_eq_left hi, Finset.card_insert_of_notMem, ih]
      · rw [hi]
      · intro hmem
        simp only [Finset.mem_filter, Finset.mem_univ, Fin.val_castSucc, true_and] at hmem
        exact lt_irrefl _ hmem.1
    · rw [ite_eq_right hi, ite_eq_right hi, ih]

/-- Total cars assigned to lane `i` across all `n` steps equals `arrivalEndState A i`. -/
theorem card_filter_arrivalChosenLane_eq {n k : ℕ} (A : Fin n → Fin k) (i : Fin k) :
    (Finset.univ.filter fun s : Fin n ↦ arrivalChosenLane A s = i).card = arrivalEndState A i := by
  have h := card_filter_arrivalChosenLane_lt A (Fin.last n) i
  rw [← arrivalEndState_def] at h
  rw [← h]
  refine congrArg Finset.card ?_
  ext s
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_last, s.isLt]

/-- The length of `arrivalLaneCars A i` equals `arrivalEndState A i`. -/
@[simp]
theorem length_arrivalLaneCars {n k : ℕ} (A : Fin n → Fin k) (i : Fin k) :
    (arrivalLaneCars A i).length = arrivalEndState A i := by
  rw [← card_filter_arrivalChosenLane_eq A i]
  have hnodup : (arrivalLaneCars A i).Nodup :=
    (List.nodup_finRange n).filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  refine congrArg Finset.card ?_
  ext s
  simp only [arrivalLaneCars, List.mem_toFinset, List.mem_filter, List.mem_finRange,
    decide_eq_true_eq, true_and, Finset.mem_filter, Finset.mem_univ]

/-- Concrete list-state step updating `L : List ℕ` at the chosen lane for preference `p : Fin k`,
avoiding nested function-closure chains during concrete kernel evaluation. -/
def arrivalListStep {k : ℕ} (L : List ℕ) (p : Fin k) : List ℕ :=
  let i := arrivalStep (fun l : Fin k ↦ L.getD l.val 0) p
  L.set i.val (L.getD i.val 0 + 1)

/-- Concrete list representation of lane lengths after the first `m` cars of `A`. -/
def arrivalLengthsList {n k : ℕ} (A : Fin n → Fin k) (m : ℕ) : List ℕ :=
  ((List.ofFn A).take m).foldl arrivalListStep (List.replicate k 0)

private theorem length_arrivalLengthsList {n k : ℕ} (A : Fin n → Fin k) (m : ℕ) :
    (arrivalLengthsList A m).length = k := by
  simp only [arrivalLengthsList]
  generalize ((List.ofFn A).take m) = ps
  have hrep : (List.replicate k 0).length = k := List.length_replicate
  revert hrep
  generalize List.replicate k 0 = L₀
  induction ps generalizing L₀ with
  | nil =>
    intro hlen
    exact hlen
  | cons p tl ih =>
    intro hlen
    apply ih
    simp only [arrivalListStep, List.length_set]
    exact hlen

/-- Agreement between `arrivalLengthsList` and `arrivalLengthsAt` at every step `t`. -/
theorem getD_arrivalLengthsList {n k : ℕ} (A : Fin n → Fin k) (t : Fin (n + 1)) (j : Fin k) :
    (arrivalLengthsList A t.val).getD j.val 0 = arrivalLengthsAt A t j := by
  revert j
  induction t using Fin.induction with
  | zero =>
    intro j
    simp only [Fin.val_zero, arrivalLengthsList, List.take_zero, List.foldl_nil,
      arrivalLengthsAt_zero]
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate, ite_eq_left j.isLt]
    rfl
  | succ r ih =>
    intro j
    simp only [Fin.val_castSucc] at ih
    have htake : (List.ofFn A).take r.succ.val = (List.ofFn A).take r.val ++ [A r] := by
      rw [Fin.val_succ, List.take_add_one]
      have hlen : r.val < (List.ofFn A).length := by
        rw [List.length_ofFn]
        exact r.isLt
      rw [List.getElem?_eq_getElem hlen, List.getElem_ofFn, Option.toList_some]
    simp only [arrivalLengthsList] at ih ⊢
    rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set Lr := ((List.ofFn A).take r.val).foldl arrivalListStep (List.replicate k 0)
    have hfun : (fun l : Fin k ↦ Lr.getD l.val 0) = arrivalLengthsAt A r.castSucc := by
      ext l
      exact ih l
    have hlenLr : Lr.length = k := length_arrivalLengthsList A r.val
    simp only [arrivalListStep, hfun, arrivalLengthsAt_succ, arrivalNextLengths_apply]
    set idx := arrivalStep (arrivalLengthsAt A r.castSucc) (A r)
    rw [List.getD_eq_getElem?_getD]
    have hj_lt : j.val < (Lr.set idx.val (Lr.getD idx.val 0 + 1)).length := by
      rw [List.length_set, hlenLr]
      exact j.isLt
    rw [List.getElem?_eq_getElem hj_lt, Option.getD_some, List.getElem_set]
    by_cases hji : idx.val = j.val
    · have hij : j = idx := Fin.ext hji.symm
      rw [ite_eq_left hji, ite_eq_left hij, ih idx]
    · have hij : j ≠ idx := fun h ↦ hji (congrArg Fin.val h.symm)
      rw [ite_eq_right hji, ite_eq_right hij]
      have hjLr : j.val < Lr.length := by
        rw [hlenLr]
        exact j.isLt
      have hget : Lr[j.val] = Lr.getD j.val 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjLr, Option.getD_some]
      rw [hget, ih j]

/-- Fast computable evaluation of `arrivalChosenLane A t` via `arrivalLengthsList`. -/
theorem arrivalChosenLane_eq_list {n k : ℕ} (A : Fin n → Fin k) (t : Fin n) :
    arrivalChosenLane A t =
      arrivalStep (fun l : Fin k ↦ (arrivalLengthsList A t.val).getD l.val 0) (A t) := by
  rw [arrivalChosenLane_def]
  refine congrArg (fun f ↦ arrivalStep f (A t)) ?_
  ext l
  exact (getD_arrivalLengthsList A t.castSucc l).symm

/-- Fast computable evaluation of `arrivalEndState A j` via `arrivalLengthsList`. -/
theorem arrivalEndState_apply_eq_list {n k : ℕ} (A : Fin n → Fin k) (j : Fin k) :
    arrivalEndState A j = (arrivalLengthsList A n).getD j.val 0 :=
  (getD_arrivalLengthsList A (Fin.last n) j).symm

/-- The 8-car 2-lane arrival sequence `A = 11222121` from Example 1,
represented in 0-indexed preferences as `![0, 0, 1, 1, 1, 0, 1, 0]`. -/
def exampleArrivalSeq : TwoLaneArrivalSeq 8 :=
  ![0, 0, 1, 1, 1, 0, 1, 0]

/-- In Example 1 (`A = 11222121`), the right lane contains cars `[1, 2, 5, 6, 8]` (0-indexed
`[0, 1, 4, 5, 7]`). -/
theorem arrivalLaneCars_exampleArrivalSeq_right :
    (arrivalLaneCars exampleArrivalSeq 0).map (fun c ↦ c.val + 1) = [1, 2, 5, 6, 8] := by
  have hfilter :
      arrivalLaneCars exampleArrivalSeq 0 =
        (List.finRange 8).filter fun t ↦
          decide
            (arrivalStep
              (fun l : Fin 2 ↦ (arrivalLengthsList exampleArrivalSeq t.val).getD l.val 0)
              (exampleArrivalSeq t) = 0) := by
    simp only [arrivalLaneCars]
    refine List.filter_congr fun t _ ↦ ?_
    rw [arrivalChosenLane_eq_list]
  rw [hfilter]
  decide

/-- In Example 1 (`A = 11222121`), the left lane contains cars `[3, 4, 7]` (0-indexed
`[2, 3, 6]`). -/
theorem arrivalLaneCars_exampleArrivalSeq_left :
    (arrivalLaneCars exampleArrivalSeq 1).map (fun c ↦ c.val + 1) = [3, 4, 7] := by
  have hfilter :
      arrivalLaneCars exampleArrivalSeq 1 =
        (List.finRange 8).filter fun t ↦
          decide
            (arrivalStep
              (fun l : Fin 2 ↦ (arrivalLengthsList exampleArrivalSeq t.val).getD l.val 0)
              (exampleArrivalSeq t) = 1) := by
    simp only [arrivalLaneCars]
    refine List.filter_congr fun t _ ↦ ?_
    rw [arrivalChosenLane_eq_list]
  rw [hfilter]
  decide

/-- Example 1 (`A = 11222121`) resolves to the end state `(5, 3)`. -/
theorem arrivalEndState_exampleArrivalSeq :
    arrivalEndState exampleArrivalSeq = ![5, 3] := by
  ext j
  rw [arrivalEndState_apply_eq_list]
  fin_cases j
  · decide
  · decide

end Papers.arxiv_2607_26334
