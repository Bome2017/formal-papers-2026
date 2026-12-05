module

/- Source paper attribution (adapted work):
   Adapted from: Hibiki Kato, Tamotsu Onozaki, Yoshitaka Saiki, and Yasumasa Sugita,
   "Finite Invariant Sets with Bridging Points in Logistic IFS", arXiv:2604.13124 (v2),
   https://arxiv.org/abs/2604.13124. Copyright (c) 2026 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# One-Dimensional Greedy $\varepsilon$-Ball Covering of Finite Trajectories

This module formalizes the one-dimensional greedy $\varepsilon$-ball covering algorithm for
computing the minimal number of closed $\varepsilon$-balls in $\mathbb{R}$ covering a finite
trajectory $S \subset \mathbb{R}$, its dual-packing optimality proof, and $n$-point stabilization:

1. **Closed $\varepsilon$-ball and length-$2\varepsilon$ interval covers on $\mathbb{R}$**:
   proves $[a, a + 2\varepsilon] = \overline{B}_\varepsilon(a + \varepsilon)$
   (`Papers.arxiv_2604_13124.Icc_add_two_mul_eq_closedBall`), defines
   `Papers.arxiv_2604_13124.IsClosedBallCover` and
   `Papers.arxiv_2604_13124.IsLengthTwoEpsIntervalCover`, proves their `(· + ε)` / `(· - ε)`
   equivalence, and defines `Papers.arxiv_2604_13124.minClosedBallCoverCard`.
2. **Greedy 1D $\varepsilon$-covering algorithm**:
   defines `Papers.arxiv_2604_13124.greedyEpsCoverLeftEndpoints`,
   `Papers.arxiv_2604_13124.greedyEpsCoverCenters`,
   `Papers.arxiv_2604_13124.greedyEpsCoverCount`, and the ascending-list scan
   `Papers.arxiv_2604_13124.greedyEpsCoverSortedList`, proving
   `Papers.arxiv_2604_13124.greedyEpsCoverSortedList_sort`.
3. **Optimality and $n$-point stabilization**:
   proves covering
   (`Papers.arxiv_2604_13124.isLengthTwoEpsIntervalCover_greedyEpsCoverLeftEndpoints`,
   `Papers.arxiv_2604_13124.isClosedBallCover_greedyEpsCoverCenters`), the pigeonhole lower bound
   (`Papers.arxiv_2604_13124.le_card_of_isClosedBallCover`), exact optimality
   (`Papers.arxiv_2604_13124.greedyEpsCoverCount_eq_minClosedBallCoverCard`), and exact $n$-point
   detection under pairwise separation
   (`Papers.arxiv_2604_13124.minClosedBallCoverCard_eq_card_of_pairwise_sep`).

## Main declarations

- `Papers.arxiv_2604_13124.Icc_add_two_mul_eq_closedBall`,
  `Papers.arxiv_2604_13124.IsClosedBallCover`,
  `Papers.arxiv_2604_13124.IsLengthTwoEpsIntervalCover`,
  `Papers.arxiv_2604_13124.exists_isClosedBallCover`,
  `Papers.arxiv_2604_13124.minClosedBallCoverCard`
- `Papers.arxiv_2604_13124.greedyEpsCoverLeftEndpoints`,
  `Papers.arxiv_2604_13124.greedyEpsCoverCenters`,
  `Papers.arxiv_2604_13124.greedyEpsCoverCount`,
  `Papers.arxiv_2604_13124.greedyEpsCoverSortedList`,
  `Papers.arxiv_2604_13124.greedyEpsCoverSortedList_sort`
- `Papers.arxiv_2604_13124.isLengthTwoEpsIntervalCover_greedyEpsCoverLeftEndpoints`,
  `Papers.arxiv_2604_13124.isClosedBallCover_greedyEpsCoverCenters`,
  `Papers.arxiv_2604_13124.le_card_of_isClosedBallCover`,
  `Papers.arxiv_2604_13124.greedyEpsCoverCount_eq_minClosedBallCoverCard`,
  `Papers.arxiv_2604_13124.minClosedBallCoverCard_eq_card_of_pairwise_sep`

## Source correspondence

- Preprint version: `arXiv:2604.13124v2`.
- `main.tex`, Section I, Section II (`fig: phase-diagram`), Section IV (`fig:phase-diagram-lt`),
  and `SI.tex`, Section III (`fig:eps-cover-greedy`, Fig. S1): minimal $\varepsilon$-ball covering
  number, 1D ascending-sort greedy $[x, x + 2\varepsilon]$ covering algorithm, exact optimality,
  and $n$-point toss-and-catch resolution.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2604_13124

open Metric Set

/-! ### 1. Closed $\varepsilon$-ball covers and minimal cover number on $\mathbb{R}$ -/

/-- In $\mathbb{R}$, $[a, a + 2\varepsilon]$ equals the closed $\varepsilon$-ball centered at
$a + \varepsilon$. -/
theorem Icc_add_two_mul_eq_closedBall (a ε : ℝ) : Icc a (a + 2 * ε) = closedBall (a + ε) ε := by
  rw [Real.closedBall_eq_Icc]; congr 1 <;> ring

/-- `C` is a closed $\varepsilon$-ball cover of `S` if every `x ∈ S` lies in
`Metric.closedBall c ε` for some `c ∈ C`. -/
def IsClosedBallCover (ε : ℝ) (S C : Finset ℝ) : Prop := (S : Set ℝ) ⊆ ⋃ c ∈ C, closedBall c ε

theorem isClosedBallCover_def (ε : ℝ) (S C : Finset ℝ) :
    IsClosedBallCover ε S C = ((S : Set ℝ) ⊆ ⋃ c ∈ C, closedBall c ε) := by rfl

@[simp, grind =] theorem isClosedBallCover_iff {ε : ℝ} {S C : Finset ℝ} :
    IsClosedBallCover ε S C ↔ ∀ x ∈ S, ∃ c ∈ C, x ∈ closedBall c ε := by
  simp [IsClosedBallCover, Set.subset_def]

/-- The empty set is covered by closed $\varepsilon$-balls centered at any `C : Finset ℝ`. -/
theorem isClosedBallCover_empty_left (ε : ℝ) (C : Finset ℝ) :
    IsClosedBallCover ε ∅ C := by simp

/-- The empty center set covers `S` if and only if `S` is empty. -/
theorem isClosedBallCover_empty_right {ε : ℝ} {S : Finset ℝ} :
    IsClosedBallCover ε S ∅ ↔ S = ∅ := by simp [Finset.eq_empty_iff_forall_notMem]

/-- Monotonicity of `IsClosedBallCover` under enlarging the radius. -/
theorem IsClosedBallCover.mono_radius {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) {S C : Finset ℝ}
    (hC : IsClosedBallCover ε₁ S C) : IsClosedBallCover ε₂ S C :=
  isClosedBallCover_iff.mpr fun x hx ↦
    let ⟨c, hc, hxc⟩ := isClosedBallCover_iff.mp hC x hx
    ⟨c, hc, closedBall_subset_closedBall hε hxc⟩

/-- For `0 ≤ ε`, every `S : Finset ℝ` is covered by closed $\varepsilon$-balls centered at `S`. -/
theorem isClosedBallCover_self {ε : ℝ} (hε : 0 ≤ ε) (S : Finset ℝ) : IsClosedBallCover ε S S :=
  isClosedBallCover_iff.mpr fun x hx ↦ ⟨x, hx, mem_closedBall_self hε⟩

/-- At radius `0`, closed-ball covering reduces to finite subset inclusion `S ⊆ C`. -/
theorem isClosedBallCover_zero_iff {S C : Finset ℝ} :
    IsClosedBallCover 0 S C ↔ S ⊆ C := by simp [Finset.subset_iff]

/-- `L` is a closed length-$2\varepsilon$ interval cover of `S` if every `x ∈ S` belongs to
$[a, a + 2\varepsilon]$ for some `a ∈ L`. -/
def IsLengthTwoEpsIntervalCover (ε : ℝ) (S L : Finset ℝ) : Prop :=
  (S : Set ℝ) ⊆ ⋃ a ∈ L, Icc a (a + 2 * ε)

theorem isLengthTwoEpsIntervalCover_def (ε : ℝ) (S L : Finset ℝ) :
    IsLengthTwoEpsIntervalCover ε S L = ((S : Set ℝ) ⊆ ⋃ a ∈ L, Icc a (a + 2 * ε)) := by rfl

@[simp, grind =] theorem isLengthTwoEpsIntervalCover_iff {ε : ℝ} {S L : Finset ℝ} :
    IsLengthTwoEpsIntervalCover ε S L ↔ ∀ x ∈ S, ∃ a ∈ L, x ∈ Icc a (a + 2 * ε) := by
  simp only [IsLengthTwoEpsIntervalCover, Set.subset_def, Set.mem_iUnion, Finset.mem_coe,
    exists_prop]

/-- Shifting left endpoints `L` by `+ ε` turns a length-$2\varepsilon$ closed interval cover of `S`
into an equivalent closed $\varepsilon$-ball cover of `S`. -/
theorem isClosedBallCover_image_add_iff (ε : ℝ) (S L : Finset ℝ) :
    IsClosedBallCover ε S (L.image (· + ε)) ↔ IsLengthTwoEpsIntervalCover ε S L := by
  simp only [isClosedBallCover_iff, isLengthTwoEpsIntervalCover_iff, Finset.mem_image,
    exists_exists_and_eq_and, Icc_add_two_mul_eq_closedBall]

/-- Shifting ball centers `C` by `- ε` turns a closed $\varepsilon$-ball cover of `S` into an
equivalent length-$2\varepsilon$ closed interval cover of `S`. -/
theorem isLengthTwoEpsIntervalCover_image_sub_iff (ε : ℝ) (S C : Finset ℝ) :
    IsLengthTwoEpsIntervalCover ε S (C.image (· - ε)) ↔ IsClosedBallCover ε S C := by
  simp only [isLengthTwoEpsIntervalCover_iff, isClosedBallCover_iff, Finset.mem_image,
    exists_exists_and_eq_and, Icc_add_two_mul_eq_closedBall, sub_add_cancel]

/-- For `0 ≤ ε`, the set of cardinalities of finite closed $\varepsilon$-ball covers of `S` is
nonempty. -/
theorem exists_isClosedBallCover {ε : ℝ} (hε : 0 ≤ ε) (S : Finset ℝ) :
    {k : ℕ | ∃ C : Finset ℝ, C.card = k ∧ IsClosedBallCover ε S C}.Nonempty :=
  ⟨S.card, S, rfl, isClosedBallCover_self hε S⟩

/-- Minimal cardinality of a finite closed $\varepsilon$-ball cover of `S` in $\mathbb{R}$. -/
def minClosedBallCoverCard (ε : ℝ) (S : Finset ℝ) : ℕ :=
  sInf {k : ℕ | ∃ C : Finset ℝ, C.card = k ∧ IsClosedBallCover ε S C}

theorem minClosedBallCoverCard_def (ε : ℝ) (S : Finset ℝ) :
    minClosedBallCoverCard ε S =
      sInf {k : ℕ | ∃ C : Finset ℝ, C.card = k ∧ IsClosedBallCover ε S C} := by rfl

/-- For `0 ≤ ε`, some closed $\varepsilon$-ball cover of `S` attains
`minClosedBallCoverCard ε S`. -/
theorem exists_finset_card_eq_minClosedBallCoverCard {ε : ℝ} (hε : 0 ≤ ε) (S : Finset ℝ) :
    ∃ C : Finset ℝ, C.card = minClosedBallCoverCard ε S ∧ IsClosedBallCover ε S C :=
  Nat.sInf_mem (exists_isClosedBallCover hε S)

/-- Every closed $\varepsilon$-ball cover `C` of `S` satisfies
`minClosedBallCoverCard ε S ≤ C.card`. -/
theorem minClosedBallCoverCard_le_of_isClosedBallCover {ε : ℝ} {S C : Finset ℝ}
    (hC : IsClosedBallCover ε S C) : minClosedBallCoverCard ε S ≤ C.card :=
  Nat.sInf_le ⟨C, rfl, hC⟩

/-- For `0 ≤ ε`, `k ≤ minClosedBallCoverCard ε S` holds iff `k ≤ C.card` for every closed
$\varepsilon$-ball cover `C` of `S`. -/
theorem le_minClosedBallCoverCard_iff {ε : ℝ} (hε : 0 ≤ ε) {S : Finset ℝ} {k : ℕ} :
    k ≤ minClosedBallCoverCard ε S ↔ ∀ C : Finset ℝ, IsClosedBallCover ε S C → k ≤ C.card := by
  refine ⟨fun hk C hC ↦ hk.trans (minClosedBallCoverCard_le_of_isClosedBallCover hC), fun hk ↦ ?_⟩
  obtain ⟨C, hcard, hC⟩ := exists_finset_card_eq_minClosedBallCoverCard hε S
  exact hcard ▸ hk C hC

/-- For `0 ≤ ε`, `minClosedBallCoverCard ε S` never exceeds `S.card`. -/
theorem minClosedBallCoverCard_le_card {ε : ℝ} (hε : 0 ≤ ε) (S : Finset ℝ) :
    minClosedBallCoverCard ε S ≤ S.card :=
  minClosedBallCoverCard_le_of_isClosedBallCover (isClosedBallCover_self hε S)

@[simp] theorem minClosedBallCoverCard_empty (ε : ℝ) : minClosedBallCoverCard ε ∅ = 0 :=
  Nat.eq_zero_of_le_zero
    (minClosedBallCoverCard_le_of_isClosedBallCover (isClosedBallCover_empty_left ε ∅))

/-- For `0 ≤ ε`, `minClosedBallCoverCard ε S = 0` if and only if `S = ∅`. -/
theorem minClosedBallCoverCard_eq_zero_iff {ε : ℝ} (hε : 0 ≤ ε) {S : Finset ℝ} :
    minClosedBallCoverCard ε S = 0 ↔ S = ∅ := by
  refine ⟨fun h0 ↦ ?_, fun hS ↦ hS ▸ minClosedBallCoverCard_empty ε⟩
  obtain ⟨C, hcard, hC⟩ := exists_finset_card_eq_minClosedBallCoverCard hε S
  rw [h0, Finset.card_eq_zero] at hcard; subst hcard
  exact isClosedBallCover_empty_right.mp hC

/-! ### 2. The greedy 1D $\varepsilon$-covering algorithm -/

private lemma card_filter_lt_of_mem {S : Finset ℝ} {m ε : ℝ} (hm : m ∈ S) :
    (S.filter fun x ↦ m < x ∧ m + 2 * ε < x).card < S.card :=
  Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨m, hm, by simp⟩)

/-- Left endpoints selected by the greedy 1D $\varepsilon$-covering procedure on `S`: while `S` is
nonempty, place $[m, m + 2\varepsilon]$ at `m = S.min' h` and recurse on uncovered points strictly
above `m` and `m + 2 * ε`. -/
def greedyEpsCoverLeftEndpoints (ε : ℝ) (S : Finset ℝ) : List ℝ :=
  if h : S.Nonempty then
    let m := S.min' h
    m :: greedyEpsCoverLeftEndpoints ε (S.filter fun x ↦ m < x ∧ m + 2 * ε < x)
  else []
termination_by S.card
decreasing_by exact card_filter_lt_of_mem (Finset.min'_mem S h)

theorem greedyEpsCoverLeftEndpoints_def (ε : ℝ) (S : Finset ℝ) :
    greedyEpsCoverLeftEndpoints ε S =
      if h : S.Nonempty then
        let m := S.min' h
        m :: greedyEpsCoverLeftEndpoints ε (S.filter fun x ↦ m < x ∧ m + 2 * ε < x)
      else [] := by rw [greedyEpsCoverLeftEndpoints]

@[simp] theorem greedyEpsCoverLeftEndpoints_empty (ε : ℝ) :
    greedyEpsCoverLeftEndpoints ε ∅ = [] := by rw [greedyEpsCoverLeftEndpoints_def]; simp

/-- Unfolding equation for `greedyEpsCoverLeftEndpoints` on a nonempty `Finset ℝ`. -/
theorem greedyEpsCoverLeftEndpoints_of_nonempty (ε : ℝ) {S : Finset ℝ} (h : S.Nonempty) :
    greedyEpsCoverLeftEndpoints ε S =
      S.min' h ::
        greedyEpsCoverLeftEndpoints ε (S.filter fun x ↦ S.min' h < x ∧ S.min' h + 2 * ε < x) := by
  rw [greedyEpsCoverLeftEndpoints_def]; simp only [h, ↓reduceDIte]

/-- When `0 ≤ ε`, the recursive step of `greedyEpsCoverLeftEndpoints` filters for
`S.min' h + 2 * ε < x`. -/
theorem greedyEpsCoverLeftEndpoints_of_nonempty_of_nonneg {ε : ℝ} (hε : 0 ≤ ε)
    {S : Finset ℝ} (h : S.Nonempty) :
    greedyEpsCoverLeftEndpoints ε S =
      S.min' h :: greedyEpsCoverLeftEndpoints ε (S.filter fun x ↦ S.min' h + 2 * ε < x) := by
  rw [greedyEpsCoverLeftEndpoints_of_nonempty ε h]; congr 2; ext x
  simp only [Finset.mem_filter, and_congr_right_iff]
  exact fun _ ↦ ⟨fun hx ↦ hx.2, fun hx ↦ ⟨by linarith, hx⟩⟩

/-- Finite set of closed $\varepsilon$-ball centers obtained by shifting greedy left endpoints by
`+ ε`. -/
def greedyEpsCoverCenters (ε : ℝ) (S : Finset ℝ) : Finset ℝ :=
  ((greedyEpsCoverLeftEndpoints ε S).map (· + ε)).toFinset

theorem greedyEpsCoverCenters_def (ε : ℝ) (S : Finset ℝ) :
    greedyEpsCoverCenters ε S = ((greedyEpsCoverLeftEndpoints ε S).map (· + ε)).toFinset := by rfl

@[simp] theorem mem_greedyEpsCoverCenters {ε : ℝ} {S : Finset ℝ} {c : ℝ} :
    c ∈ greedyEpsCoverCenters ε S ↔ ∃ a ∈ greedyEpsCoverLeftEndpoints ε S, a + ε = c := by
  simp [greedyEpsCoverCenters]

@[simp] theorem greedyEpsCoverCenters_empty (ε : ℝ) : greedyEpsCoverCenters ε ∅ = ∅ := by
  simp [greedyEpsCoverCenters]

/-- Number of intervals produced by the greedy 1D $\varepsilon$-covering procedure on `S`. -/
def greedyEpsCoverCount (ε : ℝ) (S : Finset ℝ) : ℕ := (greedyEpsCoverLeftEndpoints ε S).length

theorem greedyEpsCoverCount_def (ε : ℝ) (S : Finset ℝ) :
    greedyEpsCoverCount ε S = (greedyEpsCoverLeftEndpoints ε S).length := by rfl

@[simp] theorem greedyEpsCoverCount_empty (ε : ℝ) : greedyEpsCoverCount ε ∅ = 0 := by
  simp [greedyEpsCoverCount]

/-- Unfolding equation for `greedyEpsCoverCount` on a nonempty `Finset ℝ` when `0 ≤ ε`. -/
theorem greedyEpsCoverCount_of_nonempty_of_nonneg {ε : ℝ} (hε : 0 ≤ ε)
    {S : Finset ℝ} (h : S.Nonempty) :
    greedyEpsCoverCount ε S =
      1 + greedyEpsCoverCount ε (S.filter fun x ↦ S.min' h + 2 * ε < x) := by
  rw [greedyEpsCoverCount_def, greedyEpsCoverLeftEndpoints_of_nonempty_of_nonneg hε h,
    List.length_cons, Nat.add_comm, greedyEpsCoverCount_def]

private lemma length_dropWhile_le {α : Type*} (p : α → Bool) :
    ∀ l : List α, (l.dropWhile p).length ≤ l.length
  | [] => le_rfl
  | _ :: l => by
    simp only [List.dropWhile_cons]
    split <;> [exact (length_dropWhile_le p l).trans (Nat.le_succ _); exact le_rfl]

/-- Greedy 1D $\varepsilon$-covering scan on an ascending list: take head `a` as left endpoint,
drop all subsequent points `≤ a + 2 * ε`, and repeat. -/
def greedyEpsCoverSortedList (ε : ℝ) : List ℝ → List ℝ
  | [] => []
  | a :: tail => a :: greedyEpsCoverSortedList ε (tail.dropWhile fun x ↦ decide (x ≤ a + 2 * ε))
termination_by l => l.length
decreasing_by simpa using Nat.lt_succ_of_le (length_dropWhile_le _ tail)

@[simp] theorem greedyEpsCoverSortedList_nil (ε : ℝ) : greedyEpsCoverSortedList ε [] = [] := by
  rw [greedyEpsCoverSortedList]

@[simp] theorem greedyEpsCoverSortedList_cons (ε : ℝ) (a : ℝ) (tail : List ℝ) :
    greedyEpsCoverSortedList ε (a :: tail) =
      a :: greedyEpsCoverSortedList ε (tail.dropWhile fun x ↦ decide (x ≤ a + 2 * ε)) := by
  rw [greedyEpsCoverSortedList]

private lemma dropWhile_le_eq_filter_lt_of_pairwise (t : ℝ) :
    ∀ {l : List ℝ}, l.Pairwise (· ≤ ·) →
      (l.dropWhile fun x ↦ decide (x ≤ t)) = l.filter fun x ↦ decide (t < x)
  | [], _ => rfl
  | b :: rest, hp => by
    rw [List.pairwise_cons] at hp
    by_cases hbt : b ≤ t
    · simp [hbt, not_lt.mpr hbt, dropWhile_le_eq_filter_lt_of_pairwise t hp.2]
    · have hlt : t < b := lt_of_not_ge hbt
      rw [List.dropWhile_cons_of_neg (by simp [hbt])]; symm; rw [List.filter_eq_self]
      intro y hy; rcases List.mem_cons.mp hy with rfl | hy' <;>
        [simp [hlt]; simp [lt_of_lt_of_le hlt (hp.1 y hy')]]

/-- Running the ascending-list greedy scan on `S.sort (· ≤ ·)` yields the exact same list of left
endpoints as `greedyEpsCoverLeftEndpoints ε S`. -/
@[simp] theorem greedyEpsCoverSortedList_sort (ε : ℝ) (S : Finset ℝ) :
    greedyEpsCoverSortedList ε (S.sort (· ≤ ·)) = greedyEpsCoverLeftEndpoints ε S := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    subst hn; rcases S.eq_empty_or_nonempty with rfl | hne
    · simp
    · cases hsort : S.sort (· ≤ ·) with
      | nil =>
        exact absurd (Finset.card_eq_zero.mp
          (by simpa [hsort] using (S.length_sort (r := (· ≤ ·))).symm)) hne.ne_empty
      | cons a tail =>
        have hslt : (a :: tail).Pairwise (· < ·) := by
          have hs : (S.sort (· ≤ ·)).SortedLT := Finset.sortedLT_sort S
          rwa [hsort, List.sortedLT_iff_pairwise] at hs
        rw [List.pairwise_cons] at hslt
        have ha_mem : a ∈ S := (Finset.mem_sort (· ≤ ·)).mp (hsort ▸ List.mem_cons_self)
        have ha_min : a = S.min' hne := le_antisymm
          (Finset.le_min' S hne a fun x hx ↦ by
            rcases List.mem_cons.mp (hsort ▸ (Finset.mem_sort (· ≤ ·)).mpr hx) with rfl | hxt
            · exact le_rfl
            · exact (hslt.1 x hxt).le)
          (Finset.min'_le S a ha_mem)
        have htail_le : tail.Pairwise (· ≤ ·) := hslt.2.imp le_of_lt
        let rest := tail.dropWhile fun x ↦ decide (x ≤ a + 2 * ε)
        have hrest_eq : rest = tail.filter fun x ↦ decide (a + 2 * ε < x) :=
          dropWhile_le_eq_filter_lt_of_pairwise (a + 2 * ε) htail_le
        let S' := S.filter fun x ↦ a < x ∧ a + 2 * ε < x
        have htoFinset : rest.toFinset = S' := by
          ext x; simp only [S', hrest_eq, List.mem_toFinset, List.mem_filter, decide_eq_true_eq,
            Finset.mem_filter]
          refine ⟨fun ⟨hxt, hgt⟩ ↦ ⟨(Finset.mem_sort (· ≤ ·)).mp
              (hsort ▸ List.mem_cons_of_mem a hxt), hslt.1 x hxt, hgt⟩, fun ⟨hxS, hax, hgt⟩ ↦ ?_⟩
          rcases List.mem_cons.mp (hsort ▸ (Finset.mem_sort (· ≤ ·)).mpr hxS) with rfl | hxt
          · exact absurd hax (lt_irrefl x)
          · exact ⟨hxt, hgt⟩
        have hsort_S' : S'.sort (· ≤ ·) = rest := htoFinset ▸
          (List.toFinset_sort (· ≤ ·) (hrest_eq ▸ (hslt.2.imp ne_of_lt).filter _)).mpr
            (hrest_eq ▸ htail_le.filter _)
        rw [greedyEpsCoverSortedList_cons, greedyEpsCoverLeftEndpoints_of_nonempty ε hne, ← ha_min]
        change a :: greedyEpsCoverSortedList ε rest = a :: greedyEpsCoverLeftEndpoints ε S'
        rw [← hsort_S']; congr 1
        exact ih S'.card (card_filter_lt_of_mem ha_mem) S' rfl

/-! ### 3. Main optimality theorem and $n$-point stabilization -/

/-- Every left endpoint chosen by `greedyEpsCoverLeftEndpoints ε S` belongs to `S`. -/
theorem mem_of_mem_greedyEpsCoverLeftEndpoints {ε : ℝ} {S : Finset ℝ} {a : ℝ}
    (ha : a ∈ greedyEpsCoverLeftEndpoints ε S) : a ∈ S := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    subst hn; rcases S.eq_empty_or_nonempty with rfl | hne
    · simp at ha
    · rw [greedyEpsCoverLeftEndpoints_of_nonempty ε hne, List.mem_cons] at ha
      rcases ha with rfl | ha'
      · exact Finset.min'_mem S hne
      · exact Finset.filter_subset _ S
          (ih _ (card_filter_lt_of_mem (Finset.min'_mem S hne)) ha' rfl)

/-- Every ordered pair of greedy left endpoints satisfies both `a < b` and `a + 2 * ε < b`. -/
theorem pairwise_greedyEpsCoverLeftEndpoints (ε : ℝ) (S : Finset ℝ) :
    (greedyEpsCoverLeftEndpoints ε S).Pairwise (fun a b ↦ a < b ∧ a + 2 * ε < b) := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    subst hn; rcases S.eq_empty_or_nonempty with rfl | hne
    · simp
    · rw [greedyEpsCoverLeftEndpoints_of_nonempty ε hne, List.pairwise_cons]
      exact ⟨fun b hb ↦ (Finset.mem_filter.mp (mem_of_mem_greedyEpsCoverLeftEndpoints hb)).2,
        ih _ (card_filter_lt_of_mem (Finset.min'_mem S hne)) _ rfl⟩

/-- Successive greedy left endpoints are separated by strictly more than `2 * ε`. -/
theorem pairwise_add_two_mul_lt_greedyEpsCoverLeftEndpoints (ε : ℝ) (S : Finset ℝ) :
    (greedyEpsCoverLeftEndpoints ε S).Pairwise (fun a b ↦ a + 2 * ε < b) :=
  (pairwise_greedyEpsCoverLeftEndpoints ε S).imp fun h ↦ h.2

/-- The list of greedy left endpoints is strictly increasing. -/
theorem sortedLT_greedyEpsCoverLeftEndpoints (ε : ℝ) (S : Finset ℝ) :
    (greedyEpsCoverLeftEndpoints ε S).SortedLT :=
  List.sortedLT_iff_pairwise.mpr ((pairwise_greedyEpsCoverLeftEndpoints ε S).imp fun h ↦ h.1)

/-- The list of greedy left endpoints contains no duplicate entries. -/
theorem nodup_greedyEpsCoverLeftEndpoints (ε : ℝ) (S : Finset ℝ) :
    (greedyEpsCoverLeftEndpoints ε S).Nodup :=
  (pairwise_greedyEpsCoverLeftEndpoints ε S).imp fun h ↦ ne_of_lt h.1

@[simp] theorem card_toFinset_greedyEpsCoverLeftEndpoints (ε : ℝ) (S : Finset ℝ) :
    (greedyEpsCoverLeftEndpoints ε S).toFinset.card = greedyEpsCoverCount ε S :=
  List.toFinset_card_of_nodup (nodup_greedyEpsCoverLeftEndpoints ε S)

@[simp] theorem card_greedyEpsCoverCenters (ε : ℝ) (S : Finset ℝ) :
    (greedyEpsCoverCenters ε S).card = greedyEpsCoverCount ε S := by
  rw [greedyEpsCoverCenters_def, List.toFinset_card_of_nodup
    ((nodup_greedyEpsCoverLeftEndpoints ε S).map (add_left_injective ε)),
    List.length_map, greedyEpsCoverCount_def]

/-- Distinct greedy left endpoints lie at metric distance strictly greater than `2 * ε`. -/
theorem two_mul_lt_dist_of_mem_greedyEpsCoverLeftEndpoints {ε : ℝ} {S : Finset ℝ} {a b : ℝ}
    (ha : a ∈ greedyEpsCoverLeftEndpoints ε S)
    (hb : b ∈ greedyEpsCoverLeftEndpoints ε S) (hab : a ≠ b) : 2 * ε < dist a b := by
  have hsymm : Std.Symm (fun u v : ℝ ↦ 2 * ε < dist u v) :=
    ⟨fun u v h ↦ by simpa only [dist_comm u v] using h⟩
  have hpw : (greedyEpsCoverLeftEndpoints ε S).Pairwise (fun u v ↦ 2 * ε < dist u v) := by
    refine (pairwise_greedyEpsCoverLeftEndpoints ε S).imp fun {u v} h ↦ ?_
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr h.1)]; linarith [h.2]
  exact hpw.forall ha hb hab

/-- For `0 ≤ ε`, the closed intervals $[a, a + 2\varepsilon]$ starting at
`greedyEpsCoverLeftEndpoints ε S` cover `S`. -/
theorem isLengthTwoEpsIntervalCover_greedyEpsCoverLeftEndpoints {ε : ℝ} (hε : 0 ≤ ε)
    (S : Finset ℝ) :
    IsLengthTwoEpsIntervalCover ε S (greedyEpsCoverLeftEndpoints ε S).toFinset := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    subst hn; rcases S.eq_empty_or_nonempty with rfl | hne
    · simp
    · rw [isLengthTwoEpsIntervalCover_iff]; intro x hx
      let m := S.min' hne
      by_cases hcov : x ≤ m + 2 * ε
      · refine ⟨m, ?_, Finset.min'_le S x hx, hcov⟩
        rw [List.mem_toFinset, greedyEpsCoverLeftEndpoints_of_nonempty ε hne]
        exact List.mem_cons_self
      · have hx' : x ∈ S.filter fun y ↦ m < y ∧ m + 2 * ε < y :=
          Finset.mem_filter.mpr ⟨hx, by linarith [lt_of_not_ge hcov], lt_of_not_ge hcov⟩
        obtain ⟨a, ha, hxa⟩ := isLengthTwoEpsIntervalCover_iff.mp
          (ih _ (card_filter_lt_of_mem (Finset.min'_mem S hne)) _ rfl) x hx'
        refine ⟨a, ?_, hxa⟩
        rw [List.mem_toFinset] at ha ⊢; rw [greedyEpsCoverLeftEndpoints_of_nonempty ε hne]
        exact List.mem_cons_of_mem m ha

/-- For `0 ≤ ε`, `greedyEpsCoverCenters ε S` forms a closed $\varepsilon$-ball cover of `S`. -/
theorem isClosedBallCover_greedyEpsCoverCenters {ε : ℝ} (hε : 0 ≤ ε) (S : Finset ℝ) :
    IsClosedBallCover ε S (greedyEpsCoverCenters ε S) := by
  have himg : greedyEpsCoverCenters ε S =
      (greedyEpsCoverLeftEndpoints ε S).toFinset.image (· + ε) := by ext; simp
  rw [himg, isClosedBallCover_image_add_iff]
  exact isLengthTwoEpsIntervalCover_greedyEpsCoverLeftEndpoints hε S

/-- Dual packing / pigeonhole lower bound: every closed $\varepsilon$-ball cover `C` of `S` has
cardinality at least `greedyEpsCoverCount ε S`. -/
theorem le_card_of_isClosedBallCover {ε : ℝ} {S C : Finset ℝ} (hC : IsClosedBallCover ε S C) :
    greedyEpsCoverCount ε S ≤ C.card := by
  classical
  rw [← card_toFinset_greedyEpsCoverLeftEndpoints]
  let L := (greedyEpsCoverLeftEndpoints ε S).toFinset
  have hex : ∀ a ∈ L, ∃ c ∈ C, a ∈ closedBall c ε := fun a ha ↦
    isClosedBallCover_iff.mp hC a
      (mem_of_mem_greedyEpsCoverLeftEndpoints (List.mem_toFinset.mp ha))
  let pick : ℝ → ℝ := fun a ↦ if ha : a ∈ L then (hex a ha).choose else 0
  have hmaps : Set.MapsTo pick L C := fun a ha ↦ by
    have haL : a ∈ L := Finset.mem_coe.mp ha
    simpa only [pick, haL, ↓reduceDIte, Finset.mem_coe] using (hex a haL).choose_spec.1
  refine Finset.card_le_card_of_injOn pick hmaps fun a ha b hb hab ↦ ?_
  have haL : a ∈ L := Finset.mem_coe.mp ha; have hbL : b ∈ L := Finset.mem_coe.mp hb
  by_contra hne
  have ha_ball : a ∈ closedBall (pick a) ε := by
    simpa only [pick, haL, ↓reduceDIte] using (hex a haL).choose_spec.2
  have hb_ball : b ∈ closedBall (pick a) ε := by
    rw [hab]; simpa only [pick, hbL, ↓reduceDIte] using (hex b hbL).choose_spec.2
  have hle : dist a b ≤ 2 * ε := calc
    dist a b ≤ dist a (pick a) + dist (pick a) b := dist_triangle a (pick a) b
    _ = dist a (pick a) + dist b (pick a) := by rw [dist_comm (pick a) b]
    _ ≤ ε + ε := add_le_add (mem_closedBall.mp ha_ball) (mem_closedBall.mp hb_ball)
    _ = 2 * ε := by ring
  exact not_lt_of_ge hle (two_mul_lt_dist_of_mem_greedyEpsCoverLeftEndpoints
    (List.mem_toFinset.mp haL) (List.mem_toFinset.mp hbL) hne)

/-- Exact optimality of the one-dimensional greedy $\varepsilon$-covering algorithm: for `0 ≤ ε`,
`greedyEpsCoverCount ε S` equals `minClosedBallCoverCard ε S`. -/
theorem greedyEpsCoverCount_eq_minClosedBallCoverCard {ε : ℝ} (hε : 0 ≤ ε) (S : Finset ℝ) :
    greedyEpsCoverCount ε S = minClosedBallCoverCard ε S :=
  le_antisymm
    ((le_minClosedBallCoverCard_iff hε).mpr fun _ hC ↦ le_card_of_isClosedBallCover hC)
    (by simpa only [card_greedyEpsCoverCenters] using
      minClosedBallCoverCard_le_of_isClosedBallCover (isClosedBallCover_greedyEpsCoverCenters hε S))

/-! ### 4. Exact $n$-point stabilization under pairwise separation -/

/-- When distinct points of `S` are separated by strictly more than `2 * ε`, the greedy left
endpoints are all elements of `S` in ascending order. -/
theorem greedyEpsCoverLeftEndpoints_eq_sort_of_pairwise_sep {ε : ℝ} {S : Finset ℝ}
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2 * ε < |x - y|) :
    greedyEpsCoverLeftEndpoints ε S = S.sort (· ≤ ·) := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    subst hn; rcases S.eq_empty_or_nonempty with rfl | hne
    · simp
    · let m := S.min' hne; have hm : m ∈ S := Finset.min'_mem S hne
      have hfilter : (S.filter fun x ↦ m < x ∧ m + 2 * ε < x) = S.erase m := by
        ext x; simp only [Finset.mem_filter, Finset.mem_erase]
        refine ⟨fun ⟨hx, hmx, _⟩ ↦ ⟨ne_of_gt hmx, hx⟩, fun ⟨hxm, hx⟩ ↦ ?_⟩
        have hmx : m < x := lt_of_le_of_ne (Finset.min'_le S x hx) hxm.symm
        have hgap : 2 * ε < x - m := by
          simpa only [abs_of_pos (sub_pos.mpr hmx)] using hsep x hx m hm hxm
        exact ⟨hx, hmx, by linarith⟩
      have hsep' : ∀ x ∈ S.erase m, ∀ y ∈ S.erase m, x ≠ y → 2 * ε < |x - y| :=
        fun x hx y hy hxy ↦ hsep x (Finset.erase_subset m S hx) y (Finset.erase_subset m S hy) hxy
      rw [greedyEpsCoverLeftEndpoints_of_nonempty ε hne, hfilter,
        ih _ (Finset.card_erase_lt_of_mem hm) hsep' rfl]
      conv_rhs => rw [← Finset.insert_erase hm]
      exact (Finset.sort_insert (· ≤ ·)
        (fun b hb ↦ Finset.min'_le S b (Finset.erase_subset m S hb))
        (Finset.notMem_erase m S)).symm

/-- When distinct points of `S` are separated by strictly more than `2 * ε`, the greedy
$\varepsilon$-cover count equals `S.card`. -/
theorem greedyEpsCoverCount_eq_card_of_pairwise_sep {ε : ℝ} {S : Finset ℝ}
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2 * ε < |x - y|) :
    greedyEpsCoverCount ε S = S.card := by
  rw [greedyEpsCoverCount_def, greedyEpsCoverLeftEndpoints_eq_sort_of_pairwise_sep hsep,
    Finset.length_sort]

/-- Exact $n$-point attractor detection: if `0 ≤ ε` and distinct points of `S` lie at distance
strictly greater than `2 * ε`, then `minClosedBallCoverCard ε S = S.card`. -/
theorem minClosedBallCoverCard_eq_card_of_pairwise_sep {ε : ℝ} (hε : 0 ≤ ε) {S : Finset ℝ}
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2 * ε < |x - y|) :
    minClosedBallCoverCard ε S = S.card := by
  rw [← greedyEpsCoverCount_eq_minClosedBallCoverCard hε,
    greedyEpsCoverCount_eq_card_of_pairwise_sep hsep]

/-! ### 5. Zero-radius, singleton, and concrete three-point benchmarks -/

@[simp] theorem greedyEpsCoverLeftEndpoints_zero (S : Finset ℝ) :
    greedyEpsCoverLeftEndpoints 0 S = S.sort (· ≤ ·) :=
  greedyEpsCoverLeftEndpoints_eq_sort_of_pairwise_sep fun _ _ _ _ hxy ↦ by
    simpa using abs_pos.mpr (sub_ne_zero.mpr hxy)

@[simp] theorem greedyEpsCoverCount_zero (S : Finset ℝ) :
    greedyEpsCoverCount 0 S = S.card := by simp [greedyEpsCoverCount]

@[simp] theorem minClosedBallCoverCard_zero (S : Finset ℝ) :
    minClosedBallCoverCard 0 S = S.card := by
  rw [← greedyEpsCoverCount_eq_minClosedBallCoverCard le_rfl, greedyEpsCoverCount_zero]

@[simp] theorem greedyEpsCoverLeftEndpoints_singleton (ε x : ℝ) :
    greedyEpsCoverLeftEndpoints ε {x} = [x] := by
  have hne : ({x} : Finset ℝ).Nonempty := Finset.singleton_nonempty x
  rw [greedyEpsCoverLeftEndpoints_of_nonempty ε hne, Finset.min'_singleton]
  have hfilt : (({x} : Finset ℝ).filter fun y ↦ x < y ∧ x + 2 * ε < y) = ∅ := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
    rintro rfl hlt _; exact lt_irrefl _ hlt
  rw [hfilt, greedyEpsCoverLeftEndpoints_empty]

@[simp] theorem greedyEpsCoverCount_singleton (ε x : ℝ) :
    greedyEpsCoverCount ε {x} = 1 := by simp [greedyEpsCoverCount]

/-- For `0 ≤ ε`, covering `{x}` requires exactly one closed $\varepsilon$-ball. -/
theorem minClosedBallCoverCard_singleton {ε : ℝ} (hε : 0 ≤ ε) (x : ℝ) :
    minClosedBallCoverCard ε {x} = 1 := by
  rw [← greedyEpsCoverCount_eq_minClosedBallCoverCard hε, greedyEpsCoverCount_singleton]

/-- On `{12 / 10, 265 / 100, 355 / 100}` at radius `ε = 85 / 100`, the greedy algorithm places left
endpoints `[12 / 10, 355 / 100]`. -/
theorem greedyEpsCoverLeftEndpoints_threePointExample :
    greedyEpsCoverLeftEndpoints (85 / 100) ({12 / 10, 265 / 100, 355 / 100} : Finset ℝ) =
      [12 / 10, 355 / 100] := by
  let S : Finset ℝ := {12 / 10, 265 / 100, 355 / 100}
  have hne : S.Nonempty := ⟨12 / 10, by simp [S]⟩
  have hmin : S.min' hne = 12 / 10 := le_antisymm
    (Finset.min'_le S (12 / 10) (by simp [S]))
    (Finset.le_min' S hne (12 / 10) fun x hx ↦ by
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> norm_num)
  have hfilt : (S.filter fun x ↦ (12 : ℝ) / 10 + 2 * (85 / 100) < x) = {355 / 100} := by
    ext x; simp only [S, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨hx, hgt⟩ ↦ ?_, fun hx ↦ by subst hx; norm_num⟩
    rcases hx with rfl | rfl | rfl <;> [norm_num at hgt; norm_num at hgt; rfl]
  rw [show ({12 / 10, 265 / 100, 355 / 100} : Finset ℝ) = S from rfl,
    greedyEpsCoverLeftEndpoints_of_nonempty_of_nonneg (by norm_num) hne, hmin, hfilt,
    greedyEpsCoverLeftEndpoints_singleton]

/-- On `{12 / 10, 265 / 100, 355 / 100}` at radius `ε = 85 / 100`, the minimal closed
$\varepsilon$-ball cover cardinality equals `2`. -/
theorem minClosedBallCoverCard_threePointExample :
    minClosedBallCoverCard (85 / 100) ({12 / 10, 265 / 100, 355 / 100} : Finset ℝ) = 2 := by
  rw [← greedyEpsCoverCount_eq_minClosedBallCoverCard (by norm_num),
    greedyEpsCoverCount_def, greedyEpsCoverLeftEndpoints_threePointExample]
  rfl

/-- On `{12 / 10, 265 / 100, 355 / 100}` at fine resolution `ε = 4 / 10`, the minimal closed
$\varepsilon$-ball cover cardinality resolves all `3` points. -/
theorem minClosedBallCoverCard_threePointExample_fine :
    minClosedBallCoverCard (4 / 10) ({12 / 10, 265 / 100, 355 / 100} : Finset ℝ) = 3 := by
  let S : Finset ℝ := {12 / 10, 265 / 100, 355 / 100}
  have hcard : S.card = 3 := by
    rw [Finset.card_insert_of_notMem (by norm_num),
      Finset.card_insert_of_notMem (by norm_num), Finset.card_singleton]
  rw [show ({12 / 10, 265 / 100, 355 / 100} : Finset ℝ) = S from rfl,
    minClosedBallCoverCard_eq_card_of_pairwise_sep (by norm_num), hcard]
  intro x hx y hy hxy; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  all_goals first | exact absurd rfl hxy | norm_num

end Papers.arxiv_2604_13124

end

end
