module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan-Tino Brethouwer, Anne Buijsrogge,
   Robbert Fokkink, "Finite Stick Breaking Sequences", arXiv:2610.05067,
   https://arxiv.org/abs/2610.05067. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_05067.GreedyBET

import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# Uniqueness of the Infinite BET Sequence

This module formalizes Section 5 of Brethouwer, Buijsrogge, and Fokkink, "Finite Stick Breaking
Sequences" (`arXiv:2610.05067`), under standard Lean axioms. Specifically, it establishes that any
sequence satisfying all three strict optimality bounds `SatisfiesAllThreeBounds` is injective,
always breaks its unique longest stick, has strictly decreasing maximal stick lengths bounded in
`(1 / ((n + 1) * log 2), 1 / (n * log 2))`, and—under either eventual breadth-first tree splitting
(`IsEventuallyGreedy`) or full greedy stick-breaking (`IsGreedyStickBreaking`)—must be stick-length
equivalent to `betSeq`.

## Main declarations

* `Papers.arxiv_2610_05067.injective_of_satisfiesAllThreeBounds`: injectivity of any sequence
  satisfying `SatisfiesAllThreeBounds`.
* `Papers.arxiv_2610_05067.volume_brokenStick_eq_stickMax_of_satisfiesAllThreeBounds`,
  `Papers.arxiv_2610_05067.strictAntiOn_stickMax_of_satisfiesAllThreeBounds`: unique longest
  stick breaking at every step and strict decrease of `stickMax a n`.
* `Papers.arxiv_2610_05067.stickMax_mem_Ioo_of_satisfiesAllThreeBounds`: Lemma 7 (`eq:all3`),
  `1 / ((n + 1) * log 2) < stickMax a n < 1 / (n * log 2)`.
* `Papers.arxiv_2610_05067.IsBreadthFirstFrom`,
  `Papers.arxiv_2610_05067.IsEventuallyGreedy`: breadth-first binary tree indexing of stick
  splitting from stage `N` onward and eventual greediness.
* `Papers.arxiv_2610_05067.circleSticks_eq_image_brokenStick_of_isBreadthFirstFrom`,
  `Papers.arxiv_2610_05067.isBreadthFirstFrom_betSeq`,
  `Papers.arxiv_2610_05067.isEventuallyGreedy_betSeq`,
  `Papers.arxiv_2610_05067.isBreadthFirstFrom_one_of_isGreedyStickBreaking`: `betSeq` is
  breadth-first from step `1`, greedy sequences satisfying `SatisfiesAllThreeBounds` are
  breadth-first from step `1`, and breadth-first circle sticks form `[n, 2n)`.
* `Papers.arxiv_2610_05067.sum_descendants_stickMax`,
  `Papers.arxiv_2610_05067.stickMax_eq_logb_of_isBreadthFirstFrom`,
  `Papers.arxiv_2610_05067.stickLengths_eq_betSeq_of_isBreadthFirstFrom`,
  `Papers.arxiv_2610_05067.stickLengths_pred_eq_betSeq`,
  `Papers.arxiv_2610_05067.stickLengthEquiv_betSeq_of_isEventuallyGreedy`,
  `Papers.arxiv_2610_05067.stickLengthEquiv_betSeq_of_isGreedyStickBreaking`: Theorem 8,
  uniqueness of `betSeq` up to stick-length equivalence among eventually greedy (and greedy)
  sequences satisfying all three strict bounds.

## Source correspondence

* Section 5 (`finiteBETs.tex:533-565`):
  `volume_brokenStick_eq_stickMax_of_satisfiesAllThreeBounds`,
  `stickMax_mem_Ioo_of_satisfiesAllThreeBounds`.
* Section 5 (`finiteBETs.tex:567-574`): `IsBreadthFirstFrom`, `IsEventuallyGreedy`.
* Section 5 (`finiteBETs.tex:652-715`):
  `sum_descendants_stickMax`, `stickMax_eq_logb_of_isBreadthFirstFrom`,
  `stickLengths_eq_betSeq_of_isBreadthFirstFrom`, `stickLengths_pred_eq_betSeq`,
  `stickLengthEquiv_betSeq_of_isEventuallyGreedy`, and
  `stickLengthEquiv_betSeq_of_isGreedyStickBreaking`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_05067

open Filter
open scoped Topology

/-! ### 1. Private stick-length and tree helpers -/

private theorem injective_seqPrefix_inf {a : ℕ → UnitAddCircle} (ha : Function.Injective a)
    (n : ℕ) : Function.Injective (seqPrefix a n) :=
  fun i j h ↦ Fin.ext (ha (by simpa using h))

private theorem stickMax_mem_inf {a : ℕ → UnitAddCircle} {n : ℕ} (hn : 1 ≤ n) :
    stickMax a n ∈ stickLengths a n := by
  rw [stickMax_def, stickLengths_def]; exact tupleStickMax_mem hn (seqPrefix a n)

private theorem stickMax_le_iff_inf {a : ℕ → UnitAddCircle} {n : ℕ} (hn : 1 ≤ n) {c : ℝ} :
    stickMax a n ≤ c ↔ ∀ x ∈ stickLengths a n, x ≤ c := by
  rw [stickMax_def, stickLengths_def]; exact tupleStickMax_le_iff hn

private theorem stickLengths_one_inf (a : ℕ → UnitAddCircle) : stickLengths a 1 = {1} := by
  rw [stickLengths_def, tupleStickLengths_one]

private theorem volume_mem_stickLengths_of_mem_circleSticks {a : ℕ → UnitAddCircle}
    (ha : Function.Injective a) {n : ℕ} (hn : 1 ≤ n) {S : Set UnitAddCircle}
    (hS : S ∈ circleSticks a n) :
    (MeasureTheory.volume S).toReal ∈ stickLengths a n := by
  rw [stickLengths_def, ← map_volume_tupleCircleSticks hn (injective_seqPrefix_inf ha n),
    ← circleSticks_def]
  exact Multiset.mem_map_of_mem (fun T ↦ (MeasureTheory.volume T).toReal) hS

private theorem le_stickMax_of_mem_circleSticks {a : ℕ → UnitAddCircle}
    (ha : Function.Injective a) {n : ℕ} (hn : 1 ≤ n) {S : Set UnitAddCircle}
    (hS : S ∈ circleSticks a n) :
    (MeasureTheory.volume S).toReal ≤ stickMax a n :=
  le_stickMax_of_mem (volume_mem_stickLengths_of_mem_circleSticks ha hn hS)

private theorem stickMin_le_of_mem_circleSticks {a : ℕ → UnitAddCircle}
    (ha : Function.Injective a) {n : ℕ} (hn : 1 ≤ n) {S : Set UnitAddCircle}
    (hS : S ∈ circleSticks a n) :
    stickMin a n ≤ (MeasureTheory.volume S).toReal :=
  stickMin_le_of_mem (volume_mem_stickLengths_of_mem_circleSticks ha hn hS)

/-! ### 2. Injectivity, Unique Longest-Stick Breaking, and Lemma 7 -/

/-- Any sequence `a : ℕ → UnitAddCircle` satisfying `SatisfiesAllThreeBounds a` is injective. -/
theorem injective_of_satisfiesAllThreeBounds {a : ℕ → UnitAddCircle}
    (ha : SatisfiesAllThreeBounds a) : Function.Injective a := by
  have ha' := (satisfiesAllThreeBounds_def a).mp ha
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  intro i j hij
  let n := max i j + 1
  have hn : 1 ≤ n := by omega
  have hmin_gt := (ha' n hn).2.2
  have hmin_pos : 0 < stickMin a n := by
    have h1 : 0 < 1 / (2 * Real.log 2) := by positivity
    exact pos_of_mul_pos_right (h1.trans hmin_gt) (Nat.cast_nonneg n)
  rw [stickMin_def] at hmin_pos
  have hall_pos : ∀ L ∈ tupleStickLengths (seqPrefix a n), 0 < L := fun L hL ↦
    hmin_pos.trans_le (tupleStickMin_le_of_mem hL)
  have hinj_n := (forall_pos_tupleStickLengths_iff_injective (seqPrefix a n)).mp hall_pos
  exact Fin.mk.inj (hinj_n (a₁ := ⟨i, by omega⟩) (a₂ := ⟨j, by omega⟩) (by simpa using hij))

/-- Under `SatisfiesAllThreeBounds a`, every remaining stick at step `n ≥ 1` is strictly shorter
than `brokenStick a n`. -/
theorem volume_lt_volume_brokenStick_of_mem_erase {a : ℕ → UnitAddCircle}
    (ha : SatisfiesAllThreeBounds a) {n : ℕ} (hn : 1 ≤ n) {R : Set UnitAddCircle}
    (hR : R ∈ (circleSticks a n).erase (brokenStick a n)) :
    (MeasureTheory.volume R).toReal < (MeasureTheory.volume (brokenStick a n)).toReal := by
  have ha' := (satisfiesAllThreeBounds_def a).mp ha
  have hinj := injective_of_satisfiesAllThreeBounds ha
  obtain ⟨_, _, hcard2, hsucc, _, _, hcpos, hcsum⟩ :=
    brokenStick_and_childSticks_properties hinj hn
  obtain ⟨C₁, C₂, hne, hpair⟩ := Finset.card_eq_two.mp hcard2
  have hsum : (MeasureTheory.volume C₁).toReal + (MeasureTheory.volume C₂).toReal =
      (MeasureTheory.volume (brokenStick a n)).toReal := by
    simpa [hpair, Finset.sum_pair hne] using hcsum
  have hC₁_mem : C₁ ∈ circleSticks a (n + 1) := by
    rw [hsucc]; exact Finset.mem_union_right _ (by simp [hpair])
  have hC₂_mem : C₂ ∈ circleSticks a (n + 1) := by
    rw [hsucc]; exact Finset.mem_union_right _ (by simp [hpair])
  have hR_mem : R ∈ circleSticks a (n + 1) := by
    rw [hsucc]; exact Finset.mem_union_left _ hR
  have hmin_le : 2 * stickMin a (n + 1) ≤ (MeasureTheory.volume (brokenStick a n)).toReal := by
    have h1 := stickMin_le_of_mem_circleSticks hinj (by omega) hC₁_mem
    have h2 := stickMin_le_of_mem_circleSticks hinj (by omega) hC₂_mem
    linarith
  have hle_max : (MeasureTheory.volume R).toReal ≤ stickMax a (n + 1) :=
    le_stickMax_of_mem_circleSticks hinj (by omega) hR_mem
  have hmin_pos : 0 < stickMin a (n + 1) := stickMin_pos hinj (by omega)
  have hrat_lt : stickRatio a (n + 1) < 2 := (ha' (n + 1) (by omega)).1
  rw [stickRatio_def, div_lt_iff₀ hmin_pos] at hrat_lt
  linarith

/-- Under `SatisfiesAllThreeBounds a`, the stick broken at every step `n ≥ 1` has length equal to
`stickMax a n`. -/
theorem volume_brokenStick_eq_stickMax_of_satisfiesAllThreeBounds {a : ℕ → UnitAddCircle}
    (ha : SatisfiesAllThreeBounds a) {n : ℕ} (hn : 1 ≤ n) :
    (MeasureTheory.volume (brokenStick a n)).toReal = stickMax a n := by
  have hinj := injective_of_satisfiesAllThreeBounds ha
  have hBS_mem := brokenStick_mem hinj hn
  refine le_antisymm (le_stickMax_of_mem_circleSticks hinj hn hBS_mem) ?_
  have hM : stickMax a n ∈
      (circleSticks a n).val.map (fun S ↦ (MeasureTheory.volume S).toReal) := by
    rw [circleSticks_def, map_volume_tupleCircleSticks hn (injective_seqPrefix_inf hinj n),
      ← stickLengths_def]
    exact stickMax_mem_inf hn
  obtain ⟨S, hS_mem, hS_vol⟩ := Multiset.mem_map.mp hM
  rw [← hS_vol]
  by_cases hEq : S = brokenStick a n
  · rw [hEq]
  · exact (volume_lt_volume_brokenStick_of_mem_erase ha hn
      (Finset.mem_erase.mpr ⟨hEq, hS_mem⟩)).le

/-- Under `SatisfiesAllThreeBounds a`, the maximal stick length `n ↦ stickMax a n` is strictly
decreasing on `{n | 1 ≤ n}`. -/
theorem strictAntiOn_stickMax_of_satisfiesAllThreeBounds {a : ℕ → UnitAddCircle}
    (ha : SatisfiesAllThreeBounds a) : StrictAntiOn (stickMax a) {n | 1 ≤ n} := by
  have hinj := injective_of_satisfiesAllThreeBounds ha
  have hstep : ∀ n ≥ 1, stickMax a (n + 1) < stickMax a n := fun n hn ↦ by
    have hM : stickMax a (n + 1) ∈
        (circleSticks a (n + 1)).val.map (fun S ↦ (MeasureTheory.volume S).toReal) := by
      rw [circleSticks_def,
        map_volume_tupleCircleSticks (by omega) (injective_seqPrefix_inf hinj (n + 1)),
        ← stickLengths_def]
      exact stickMax_mem_inf (by omega)
    obtain ⟨S, hS_mem, hS_vol⟩ := Multiset.mem_map.mp hM
    rw [Finset.mem_val] at hS_mem
    rw [← hS_vol]
    obtain ⟨_, _, hcard2, hsucc, _, _, hcpos, hcsum⟩ :=
      brokenStick_and_childSticks_properties hinj hn
    rw [hsucc, Finset.mem_union] at hS_mem
    have hBS := volume_brokenStick_eq_stickMax_of_satisfiesAllThreeBounds ha hn
    rcases hS_mem with hR | hC
    · exact (volume_lt_volume_brokenStick_of_mem_erase ha hn hR).trans_eq hBS
    · obtain ⟨C₁, C₂, hne, hpair⟩ := Finset.card_eq_two.mp hcard2
      have hc1 : 0 < (MeasureTheory.volume C₁).toReal := hcpos C₁ (by simp [hpair])
      have hc2 : 0 < (MeasureTheory.volume C₂).toReal := hcpos C₂ (by simp [hpair])
      have hsum : (MeasureTheory.volume C₁).toReal + (MeasureTheory.volume C₂).toReal =
          stickMax a n := by simpa [hpair, Finset.sum_pair hne, hBS] using hcsum
      rw [hpair] at hC
      rcases Finset.mem_insert.mp hC with rfl | hC2
      · linarith
      · rw [Finset.mem_singleton.mp hC2]; linarith
  intro m hm n hn hmn
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hmn
  induction d with
  | zero => exact hstep m hm
  | succ d ih =>
    have hprev : m + d + 1 ∈ {k | 1 ≤ k} := by dsimp; omega
    exact (hstep (m + d + 1) hprev).trans (ih hprev (by omega))

/-- Lemma 7 (`eq:all3`): if `a` satisfies `SatisfiesAllThreeBounds a`, then for every `n ≥ 1` the
longest stick length satisfies `1 / ((n + 1) * log 2) < stickMax a n < 1 / (n * log 2)`. -/
theorem stickMax_mem_Ioo_of_satisfiesAllThreeBounds {a : ℕ → UnitAddCircle}
    (ha : SatisfiesAllThreeBounds a) {n : ℕ} (hn : 1 ≤ n) :
    1 / (((n + 1 : ℕ) : ℝ) * Real.log 2) < stickMax a n ∧
      stickMax a n < 1 / ((n : ℝ) * Real.log 2) := by
  have ha' := (satisfiesAllThreeBounds_def a).mp ha
  have hinj := injective_of_satisfiesAllThreeBounds ha
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hupper : stickMax a n < 1 / ((n : ℝ) * Real.log 2) := by
    have hmax := (ha' n hn).2.1
    have h1 := (lt_div_iff₀ hlog2).mp hmax
    rw [lt_div_iff₀ (mul_pos hn_pos hlog2)]
    linarith [show stickMax a n * ((n : ℝ) * Real.log 2) = (n : ℝ) * stickMax a n * Real.log 2 by
      ring]
  have hlower : 1 / (((n + 1 : ℕ) : ℝ) * Real.log 2) < stickMax a n := by
    have hmin := (ha' (n + 1) (by omega)).2.2
    have h2min : 1 / (((n + 1 : ℕ) : ℝ) * Real.log 2) < 2 * stickMin a (n + 1) := by
      rw [div_lt_iff₀ (mul_pos hn1_pos hlog2)]
      have h1 : 1 < ((n + 1 : ℕ) : ℝ) * (2 * stickMin a (n + 1)) * Real.log 2 := by
        have hm2 := mul_lt_mul_of_pos_left hmin (mul_pos zero_lt_two hlog2)
        have hlhs : 2 * Real.log 2 * (1 / (2 * Real.log 2)) = 1 := by field_simp
        rw [hlhs] at hm2
        linarith [show 2 * Real.log 2 * (((n + 1 : ℕ) : ℝ) * stickMin a (n + 1)) =
          ((n + 1 : ℕ) : ℝ) * (2 * stickMin a (n + 1)) * Real.log 2 by ring]
      linarith [show ((n + 1 : ℕ) : ℝ) * (2 * stickMin a (n + 1)) * Real.log 2 =
        2 * stickMin a (n + 1) * (((n + 1 : ℕ) : ℝ) * Real.log 2) by ring]
    exact h2min.trans_le (two_mul_stickMin_succ_le_stickMax hinj hn)
  exact ⟨hlower, hupper⟩

/-! ### 3. Breadth-First Splitting Trees and Eventual Greediness -/

/-- A sequence `a : ℕ → UnitAddCircle` satisfies breadth-first binary-tree indexing from step
`N` onward if for every `n ≥ N`, splitting `brokenStick a n` produces `brokenStick a (2 * n)` and
`brokenStick a (2 * n + 1)`. -/
def IsBreadthFirstFrom (a : ℕ → UnitAddCircle) (N : ℕ) : Prop :=
  ∀ n ≥ N, childSticks a n = {brokenStick a (2 * n), brokenStick a (2 * n + 1)}

/-- Unfolding identity for `IsBreadthFirstFrom`. -/
theorem isBreadthFirstFrom_def (a : ℕ → UnitAddCircle) (N : ℕ) :
    IsBreadthFirstFrom a N ↔
      ∀ n ≥ N, childSticks a n = {brokenStick a (2 * n), brokenStick a (2 * n + 1)} := by rfl

/-- A stick-breaking sequence `a : ℕ → UnitAddCircle` is eventually greedy if it is injective and
its splitting tree has breadth-first indexing from some step `N ≥ 1` onward. -/
def IsEventuallyGreedy (a : ℕ → UnitAddCircle) : Prop :=
  Function.Injective a ∧ ∃ N ≥ 1, IsBreadthFirstFrom a N

/-- Unfolding identity for `IsEventuallyGreedy`. -/
theorem isEventuallyGreedy_def (a : ℕ → UnitAddCircle) :
    IsEventuallyGreedy a ↔ Function.Injective a ∧ ∃ N ≥ 1, IsBreadthFirstFrom a N := by rfl

/-- The BET sequence `betSeq` has breadth-first splitting from step `1`. -/
theorem isBreadthFirstFrom_betSeq : IsBreadthFirstFrom betSeq 1 :=
  fun _ hn ↦ childSticks_betSeq hn

/-- The BET sequence `betSeq` is eventually greedy. -/
theorem isEventuallyGreedy_betSeq : IsEventuallyGreedy betSeq :=
  ⟨injective_betSeq, 1, le_rfl, isBreadthFirstFrom_betSeq⟩

/-! ### 4. From Strict Optimality and Greediness to Breadth-First Indexing -/

private theorem brokenStick_injective_of_satisfiesAllThreeBounds {a : ℕ → UnitAddCircle}
    (ha : SatisfiesAllThreeBounds a) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (heq : brokenStick a m = brokenStick a n) : m = n := by
  have hvol : stickMax a m = stickMax a n := by
    rw [← volume_brokenStick_eq_stickMax_of_satisfiesAllThreeBounds ha hm,
      ← volume_brokenStick_eq_stickMax_of_satisfiesAllThreeBounds ha hn, heq]
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · exact absurd hvol (strictAntiOn_stickMax_of_satisfiesAllThreeBounds ha hm hn hlt).ne'
  · rfl
  · exact absurd hvol (strictAntiOn_stickMax_of_satisfiesAllThreeBounds ha hn hm hgt).ne

private theorem brokenStick_notMem_circleSticks_of_lt {a : ℕ → UnitAddCircle}
    (ha : SatisfiesAllThreeBounds a) {m r : ℕ} (hm : 1 ≤ m) (hmr : m < r) :
    brokenStick a m ∉ circleSticks a r := by
  intro hmem
  have hinj := injective_of_satisfiesAllThreeBounds ha
  have hle : stickMax a m ≤ stickMax a r := by
    rw [← volume_brokenStick_eq_stickMax_of_satisfiesAllThreeBounds ha hm]
    exact le_stickMax_of_mem_circleSticks hinj (by omega) hmem
  have hr : 1 ≤ r := by omega
  exact absurd hle
    (not_le_of_gt (strictAntiOn_stickMax_of_satisfiesAllThreeBounds ha hm hr hmr))

private theorem exists_brokenIndex_of_mem_circleSticks {a : ℕ → UnitAddCircle}
    (ha : SatisfiesAllThreeBounds a) {N : ℕ} (hN : 1 ≤ N) {S : Set UnitAddCircle}
    (hS : S ∈ circleSticks a N) : ∃ m ≥ N, S = brokenStick a m := by
  have ha' := (satisfiesAllThreeBounds_def a).mp ha
  have hinj := injective_of_satisfiesAllThreeBounds ha
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let v := (MeasureTheory.volume S).toReal
  have hv_pos : 0 < v := by
    have hv_mem := volume_mem_stickLengths_of_mem_circleSticks hinj hN hS
    rw [stickLengths_def] at hv_mem
    exact pos_of_mem_tupleStickLengths (injective_seqPrefix_inf hinj N) hv_mem
  let K := max N (Nat.ceil (1 / (v * Real.log 2)) + 1)
  have hKN : N ≤ K := le_max_left _ _
  have hK_gt : 1 / (v * Real.log 2) < (K : ℝ) := by
    have hc := Nat.le_ceil (1 / (v * Real.log 2))
    have h1 : (Nat.ceil (1 / (v * Real.log 2)) + 1 : ℕ) ≤ K := le_max_right _ _
    have h1r : ((Nat.ceil (1 / (v * Real.log 2)) : ℝ) + 1) ≤ (K : ℝ) := by exact_mod_cast h1
    linarith
  by_contra! hnever
  have hstay : ∀ d : ℕ, d ≤ K - N → S ∈ circleSticks a (N + d) := by
    intro d hd
    induction d with
    | zero => simpa using hS
    | succ d ih =>
      have hSd := ih (by omega)
      have hne : S ≠ brokenStick a (N + d) := hnever (N + d) (by omega)
      rw [show N + (d + 1) = (N + d) + 1 by omega, circleSticks_succ_eq hinj (by omega),
        Finset.mem_union]
      exact Or.inl (Finset.mem_erase.mpr ⟨hne, hSd⟩)
  have hSK : S ∈ circleSticks a K := by simpa [Nat.add_sub_of_le hKN] using hstay (K - N) le_rfl
  have hv_le : v ≤ stickMax a K := le_stickMax_of_mem_circleSticks hinj (by omega) hSK
  have hmax_lt := (ha' K (by omega)).2.1
  have hmul_lt : (K : ℝ) * v < 1 / Real.log 2 :=
    (mul_le_mul_of_nonneg_left hv_le (Nat.cast_nonneg K)).trans_lt hmax_lt
  have hmul_gt : 1 / Real.log 2 < (K : ℝ) * v := by
    have h1 := (div_lt_iff₀ (mul_pos hv_pos hlog2)).mp hK_gt
    rw [div_lt_iff₀ hlog2]
    linarith [show (K : ℝ) * v * Real.log 2 = (K : ℝ) * (v * Real.log 2) by ring]
  linarith

private theorem childSticks_notMem_circleSticks_of_le {a : ℕ → UnitAddCircle}
    (ha : SatisfiesAllThreeBounds a) {r q : ℕ} (hr : 1 ≤ r) (hrq : r ≤ q)
    {C : Set UnitAddCircle} (hCq : C ∈ childSticks a q) : C ∉ circleSticks a r := by
  intro hCr
  have hinj := injective_of_satisfiesAllThreeBounds ha
  have hnot_q : C ∉ circleSticks a q := by
    intro hC_in_q
    obtain ⟨_, _, hcard2, _, hdisj, _, hcpos, hcsum⟩ :=
      brokenStick_and_childSticks_properties hinj (by omega : 1 ≤ q)
    obtain ⟨C₁, C₂, hne, hpair⟩ := Finset.card_eq_two.mp hcard2
    have hc1 : 0 < (MeasureTheory.volume C₁).toReal := hcpos C₁ (by simp [hpair])
    have hc2 : 0 < (MeasureTheory.volume C₂).toReal := hcpos C₂ (by simp [hpair])
    have hsum : (MeasureTheory.volume C₁).toReal + (MeasureTheory.volume C₂).toReal =
        (MeasureTheory.volume (brokenStick a q)).toReal := by
      simpa [hpair, Finset.sum_pair hne] using hcsum
    have hC_ne : C ≠ brokenStick a q := by
      intro heq
      rw [hpair] at hCq
      rcases Finset.mem_insert.mp hCq with rfl | h2
      · linarith [congrArg (fun S ↦ (MeasureTheory.volume S).toReal) heq]
      · rw [Finset.mem_singleton.mp h2] at heq
        linarith [congrArg (fun S ↦ (MeasureTheory.volume S).toReal) heq]
    exact Finset.disjoint_right.mp hdisj hCq (Finset.mem_erase.mpr ⟨hC_ne, hC_in_q⟩)
  have hex_broken : ∀ d : ℕ, C ∈ circleSticks a r → C ∉ circleSticks a (r + d) →
      ∃ p : ℕ, r ≤ p ∧ p < r + d ∧ C = brokenStick a p := by
    intro d
    induction d with
    | zero => intro h1 h2; exact absurd h1 h2
    | succ d ih =>
      intro h1 h2
      by_cases hmid : C ∈ circleSticks a (r + d)
      · rw [show r + (d + 1) = (r + d) + 1 by omega, circleSticks_succ_eq hinj (by omega),
          Finset.mem_union] at h2
        push Not at h2
        by_cases heq : C = brokenStick a (r + d)
        · exact ⟨r + d, by omega, by omega, heq⟩
        · exact absurd (Finset.mem_erase.mpr ⟨heq, hmid⟩) h2.1
      · obtain ⟨p, hp1, hp2, hp3⟩ := ih h1 hmid
        exact ⟨p, hp1, by omega, hp3⟩
  obtain ⟨p, hp1, hp2, rfl⟩ :=
    hex_broken (q - r) hCr (by rwa [Nat.add_sub_of_le hrq])
  have hmem_succ : brokenStick a p ∈ circleSticks a (q + 1) := by
    rw [circleSticks_succ_eq hinj (by omega : 1 ≤ q), Finset.mem_union]
    exact Or.inr hCq
  exact brokenStick_notMem_circleSticks_of_lt ha (by omega : 1 ≤ p) (by omega : p < q + 1)
    hmem_succ

private theorem childSticks_disjoint_of_lt {a : ℕ → UnitAddCircle}
    (ha : SatisfiesAllThreeBounds a) {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (h12 : n₁ < n₂) :
    Disjoint (childSticks a n₁) (childSticks a n₂) := by
  have hinj := injective_of_satisfiesAllThreeBounds ha
  rw [Finset.disjoint_left]
  intro C hC1 hC2
  have hmem1 : C ∈ circleSticks a (n₁ + 1) := by
    rw [circleSticks_succ_eq hinj hn₁, Finset.mem_union]; exact Or.inr hC1
  exact childSticks_notMem_circleSticks_of_le ha (by omega) (by omega : n₁ + 1 ≤ n₂) hC2 hmem1

/-- Under `SatisfiesAllThreeBounds a` and `IsBreadthFirstFrom a N` (`1 ≤ N`), for every `n ≥ N`
the circle sticks after `n` breakpoints are precisely `brokenStick a m` for `m ∈ Ico n (2 * n)`. -/
theorem circleSticks_eq_image_brokenStick_of_isBreadthFirstFrom {a : ℕ → UnitAddCircle}
    (ha : SatisfiesAllThreeBounds a) {N : ℕ} (hN : 1 ≤ N) (hbf : IsBreadthFirstFrom a N)
    {n : ℕ} (hn : N ≤ n) :
    circleSticks a n = (Finset.Ico n (2 * n)).image (brokenStick a) := by
  have hinj := injective_of_satisfiesAllThreeBounds ha
  have hsub : circleSticks a n ⊆ (Finset.Ico n (2 * n)).image (brokenStick a) := by
    intro S hS
    obtain ⟨m, hmn, rfl⟩ := exists_brokenIndex_of_mem_circleSticks ha (by omega) hS
    have hm_lt : m < 2 * n := by
      by_contra! hm2n
      let q := m / 2
      have hqN : N ≤ q := by omega
      have hqn : n ≤ q := by omega
      have hq_cases : m = 2 * q ∨ m = 2 * q + 1 := by omega
      have hchild : brokenStick a m ∈ childSticks a q := by
        rw [hbf q hqN, Finset.mem_insert, Finset.mem_singleton]
        rcases hq_cases with h_even | h_odd
        · simp [h_even]
        · simp [h_odd]
      exact childSticks_notMem_circleSticks_of_le ha (by omega) hqn hchild hS
    exact Finset.mem_image_of_mem (brokenStick a) (Finset.mem_Ico.mpr ⟨hmn, hm_lt⟩)
  have hcard_le :
      ((Finset.Ico n (2 * n)).image (brokenStick a)).card ≤ (circleSticks a n).card := by
    rw [circleSticks_def, card_tupleCircleSticks (by omega) (injective_seqPrefix_inf hinj n)]
    exact Finset.card_image_le.trans (by simp [Nat.card_Ico]; omega)
  exact Finset.eq_of_subset_of_card_le hsub hcard_le

private theorem greedy_step_children_of_circleSticks {a : ℕ → UnitAddCircle}
    (hg : IsGreedyStickBreaking a) (ha : SatisfiesAllThreeBounds a) {n : ℕ} (hn : 1 ≤ n)
    (hPn : circleSticks a n = (Finset.Ico n (2 * n)).image (brokenStick a)) :
    childSticks a n = {brokenStick a (2 * n), brokenStick a (2 * n + 1)} ∧
      circleSticks a (n + 1) = (Finset.Ico (n + 1) (2 * (n + 1))).image (brokenStick a) := by
  have hg' := (isGreedyStickBreaking_def a).mp hg
  have hinj := hg'.1
  have hwindow : ∀ r : ℕ, n ≤ r → r ≤ 2 * n →
      circleSticks a r =
        (Finset.Ico r (2 * n)).image (brokenStick a) ∪
          (Finset.Ico n r).biUnion (childSticks a) := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih_r =>
      intro hnr hr2n
      rcases eq_or_lt_of_le hnr with rfl | hnr_lt
      · simp [hPn]
      · obtain ⟨r₀, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
        have hprev := ih_r r₀ (Nat.lt_succ_self r₀) (by omega) (by omega)
        have hnot_biU : brokenStick a r₀ ∉ (Finset.Ico n r₀).biUnion (childSticks a) := by
          rw [Finset.mem_biUnion]
          rintro ⟨k, hk, hk_ch⟩
          have hk_bounds := Finset.mem_Ico.mp hk
          have hck := ih_r k (by omega) hk_bounds.1 (by omega)
          have hmem_k : brokenStick a r₀ ∈ circleSticks a k := by
            rw [hck, Finset.mem_union]
            exact Or.inl (Finset.mem_image_of_mem _ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩))
          have hne_k : brokenStick a r₀ ≠ brokenStick a k := fun heq ↦ by
            have := brokenStick_injective_of_satisfiesAllThreeBounds ha
              (by omega : 1 ≤ r₀) (by omega : 1 ≤ k) heq
            omega
          exact Finset.disjoint_right.mp
            (brokenStick_and_childSticks_properties hinj (by omega : 1 ≤ k)).2.2.2.2.1
            hk_ch (Finset.mem_erase.mpr ⟨hne_k, hmem_k⟩)
        have her_eq : (circleSticks a r₀).erase (brokenStick a r₀) =
            (Finset.Ico (r₀ + 1) (2 * n)).image (brokenStick a) ∪
              (Finset.Ico n r₀).biUnion (childSticks a) := by
          rw [hprev, Finset.erase_union_distrib, Finset.erase_eq_of_notMem hnot_biU]
          congr 1
          ext S
          simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_Ico]
          constructor
          · rintro ⟨hne, m, ⟨hm1, hm2⟩, rfl⟩
            have hne_m : m ≠ r₀ := fun h ↦ hne (h ▸ rfl)
            exact ⟨m, ⟨by omega, hm2⟩, rfl⟩
          · rintro ⟨m, ⟨hm1, hm2⟩, rfl⟩
            refine ⟨fun heq ↦ ?_, m, ⟨by omega, hm2⟩, rfl⟩
            have := brokenStick_injective_of_satisfiesAllThreeBounds ha
              (by omega : 1 ≤ m) (by omega : 1 ≤ r₀) heq
            omega
        rw [circleSticks_succ_eq hinj (by omega : 1 ≤ r₀), her_eq, Finset.union_assoc]
        congr 1
        have hIco_r : Finset.Ico n (r₀ + 1) = insert r₀ (Finset.Ico n r₀) := by
          ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hIco_r, Finset.biUnion_insert, Finset.union_comm]
  have hcs2n : circleSticks a (2 * n) = (Finset.Ico n (2 * n)).biUnion (childSticks a) := by
    have hw := hwindow (2 * n) (by omega) le_rfl
    simpa using hw
  have hchild_le : ∀ {k₁ k₂ : ℕ}, n ≤ k₁ → k₁ < k₂ → k₂ < 2 * n →
      ∀ C ∈ childSticks a k₁, ∀ D ∈ childSticks a k₂,
        (MeasureTheory.volume D).toReal ≤ (MeasureTheory.volume C).toReal := by
    intro k₁ k₂ hk1 h12 hk2 C hC D hD
    have hwk2 := hwindow k₂ (by omega) (by omega)
    have hC_mem : C ∈ circleSticks a k₂ := by
      rw [hwk2, Finset.mem_union]
      exact Or.inr (Finset.mem_biUnion.mpr ⟨k₁, Finset.mem_Ico.mpr ⟨hk1, h12⟩, hC⟩)
    have hwk1 := hwindow k₁ (by omega) (by omega)
    have hBS_mem_k1 : brokenStick a k₂ ∈ circleSticks a k₁ := by
      rw [hwk1, Finset.mem_union]
      exact Or.inl (Finset.mem_image_of_mem _ (Finset.mem_Ico.mpr ⟨by omega, hk2⟩))
    have hBS_ne_k1 : brokenStick a k₂ ≠ brokenStick a k₁ := fun heq ↦ by
      have := brokenStick_injective_of_satisfiesAllThreeBounds ha
        (by omega : 1 ≤ k₂) (by omega : 1 ≤ k₁) heq
      omega
    have hBS_not_ch1 : brokenStick a k₂ ∉ childSticks a k₁ :=
      Finset.disjoint_left.mp
        (brokenStick_and_childSticks_properties hinj (by omega : 1 ≤ k₁)).2.2.2.2.1
        (Finset.mem_erase.mpr ⟨hBS_ne_k1, hBS_mem_k1⟩)
    have hC_ne : C ≠ brokenStick a k₂ := fun heq ↦ hBS_not_ch1 (heq ▸ hC)
    exact ((hg'.2 k₂ (by omega)).2 D hD C (Finset.mem_erase.mpr ⟨hC_ne, hC_mem⟩)).1
  have hBS2n_mem : brokenStick a (2 * n) ∈ childSticks a n := by
    by_contra hnot
    have hmem2n : brokenStick a (2 * n) ∈ circleSticks a (2 * n) :=
      brokenStick_mem hinj (by omega)
    rw [hcs2n, Finset.mem_biUnion] at hmem2n
    obtain ⟨k, hk, hBS_ch⟩ := hmem2n
    have hk_bounds := Finset.mem_Ico.mp hk
    have hnk : n < k := by
      rcases eq_or_lt_of_le hk_bounds.1 with rfl | hlt
      · exact absurd hBS_ch hnot
      · exact hlt
    have hne_ch : (childSticks a n).Nonempty :=
      Finset.card_pos.mp (by rw [card_childSticks hinj hn]; omega)
    obtain ⟨C, hC⟩ := hne_ch
    have hle := hchild_le le_rfl hnk hk_bounds.2 C hC (brokenStick a (2 * n)) hBS_ch
    have hC_mem2n : C ∈ circleSticks a (2 * n) := by
      rw [hcs2n, Finset.mem_biUnion]
      exact ⟨n, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, hC⟩
    have hC_ne2n : C ≠ brokenStick a (2 * n) := fun heq ↦
      Finset.disjoint_left.mp (childSticks_disjoint_of_lt ha hn hnk) hC (heq ▸ hBS_ch)
    have hlt := volume_lt_volume_brokenStick_of_mem_erase ha (by omega : 1 ≤ 2 * n)
      (Finset.mem_erase.mpr ⟨hC_ne2n, hC_mem2n⟩)
    linarith
  have hcard_er : ((childSticks a n).erase (brokenStick a (2 * n))).card = 1 := by
    have := Finset.card_erase_add_one hBS2n_mem
    rw [card_childSticks hinj hn] at this
    omega
  obtain ⟨C', hC'_er⟩ := Finset.card_eq_one.mp hcard_er
  have hC'_mem_er : C' ∈ (childSticks a n).erase (brokenStick a (2 * n)) := by
    rw [hC'_er]; exact Finset.mem_singleton_self C'
  have hC'_ne : C' ≠ brokenStick a (2 * n) := (Finset.mem_erase.mp hC'_mem_er).1
  have hC'_ch : C' ∈ childSticks a n := (Finset.mem_erase.mp hC'_mem_er).2
  have hch_pair : childSticks a n = {brokenStick a (2 * n), C'} := by
    rw [← Finset.insert_erase hBS2n_mem, hC'_er]
  have hC'_eq : brokenStick a (2 * n + 1) = C' := by
    by_contra hne
    have hC'_mem2n : C' ∈ circleSticks a (2 * n) := by
      rw [hcs2n, Finset.mem_biUnion]
      exact ⟨n, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, hC'_ch⟩
    have hC'_mem_er2n : C' ∈ (circleSticks a (2 * n)).erase (brokenStick a (2 * n)) :=
      Finset.mem_erase.mpr ⟨hC'_ne, hC'_mem2n⟩
    have hC'_mem_succ : C' ∈ circleSticks a (2 * n + 1) := by
      rw [circleSticks_succ_eq hinj (by omega : 1 ≤ 2 * n), Finset.mem_union]
      exact Or.inl hC'_mem_er2n
    have hlt := volume_lt_volume_brokenStick_of_mem_erase ha (by omega : 1 ≤ 2 * n + 1)
      (Finset.mem_erase.mpr ⟨Ne.symm hne, hC'_mem_succ⟩)
    have hBS2n1_mem : brokenStick a (2 * n + 1) ∈ circleSticks a (2 * n + 1) :=
      brokenStick_mem hinj (by omega)
    rw [circleSticks_succ_eq hinj (by omega : 1 ≤ 2 * n), Finset.mem_union] at hBS2n1_mem
    rcases hBS2n1_mem with h_old | h_new
    · have hmem2n := Finset.mem_of_mem_erase h_old
      rw [hcs2n, Finset.mem_biUnion] at hmem2n
      obtain ⟨k, hk, hBS_ch⟩ := hmem2n
      have hk_bounds := Finset.mem_Ico.mp hk
      rcases eq_or_lt_of_le hk_bounds.1 with rfl | hlt_k
      · rw [hch_pair, Finset.mem_insert, Finset.mem_singleton] at hBS_ch
        rcases hBS_ch with h2n | hC'
        · have := brokenStick_injective_of_satisfiesAllThreeBounds ha
            (by omega : 1 ≤ 2 * n + 1) (by omega : 1 ≤ 2 * n) h2n
          omega
        · exact hne hC'
      · have hle := hchild_le le_rfl hlt_k hk_bounds.2 C' hC'_ch (brokenStick a (2 * n + 1)) hBS_ch
        linarith
    · have hle :=
        ((hg'.2 (2 * n) (by omega)).2 (brokenStick a (2 * n + 1)) h_new C' hC'_mem_er2n).1
      linarith
  have hch_eq : childSticks a n = {brokenStick a (2 * n), brokenStick a (2 * n + 1)} := by
    rw [hch_pair, hC'_eq]
  refine ⟨hch_eq, ?_⟩
  rw [circleSticks_succ_eq hinj hn, hPn, hch_eq]
  ext S
  simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_image, Finset.mem_Ico,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (⟨hne, m, ⟨hm1, hm2⟩, rfl⟩ | (rfl | rfl))
    · have hmn : m ≠ n := fun h ↦ hne (h ▸ rfl)
      exact ⟨m, ⟨by omega, by omega⟩, rfl⟩
    · exact ⟨2 * n, ⟨by omega, by omega⟩, rfl⟩
    · exact ⟨2 * n + 1, ⟨by omega, by omega⟩, rfl⟩
  · rintro ⟨m, ⟨hm1, hm2⟩, rfl⟩
    rcases (by omega : m < 2 * n ∨ m = 2 * n ∨ m = 2 * n + 1) with hm_lt | rfl | rfl
    · left
      refine ⟨fun heq ↦ ?_, m, ⟨by omega, hm_lt⟩, rfl⟩
      have := brokenStick_injective_of_satisfiesAllThreeBounds ha
        (by omega : 1 ≤ m) hn heq
      omega
    · right; left; rfl
    · right; right; rfl

/-- Under `SatisfiesAllThreeBounds a`, every greedy stick-breaking sequence satisfies breadth-first
binary tree splitting `IsBreadthFirstFrom a 1` from step `1` onward. -/
theorem isBreadthFirstFrom_one_of_isGreedyStickBreaking {a : ℕ → UnitAddCircle}
    (hg : IsGreedyStickBreaking a) (ha : SatisfiesAllThreeBounds a) : IsBreadthFirstFrom a 1 := by
  have hinj := ((isGreedyStickBreaking_def a).mp hg).1
  have hP : ∀ n : ℕ, 1 ≤ n → circleSticks a n = (Finset.Ico n (2 * n)).image (brokenStick a) := by
    intro n
    induction n with
    | zero => intro hn; omega
    | succ n ih =>
      intro hn1
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · have hcard1 : (circleSticks a 1).card = 1 := by
          rw [circleSticks_def]
          exact card_tupleCircleSticks le_rfl (injective_seqPrefix_inf hinj 1)
        obtain ⟨S, hS⟩ := Finset.card_eq_one.mp hcard1
        have hmem1 := brokenStick_mem hinj le_rfl
        rw [hS, Finset.mem_singleton] at hmem1
        rw [hS, ← hmem1]
        ext T
        simp only [Finset.mem_singleton, Finset.mem_image, Finset.mem_Ico]
        exact ⟨fun hT ↦ ⟨1, by omega, hT.symm⟩, fun ⟨m, hm, hT⟩ ↦ by
          have hm1 : m = 1 := by omega
          subst hm1; exact hT.symm⟩
      · exact (greedy_step_children_of_circleSticks hg ha hn (ih hn)).2
  intro n hn
  exact (greedy_step_children_of_circleSticks hg ha hn (hP n hn)).1

/-! ### 5. Descendant Sum, Riemann-Sum Limit, Downward Gluing, and Theorem 8 -/

private theorem sum_range_two_mul (f : ℕ → ℝ) (M : ℕ) :
    ∑ j ∈ Finset.range (2 * M), f j = ∑ j ∈ Finset.range M, (f (2 * j) + f (2 * j + 1)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show 2 * (M + 1) = (2 * M + 1) + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

/-- Descendant sum identity: under `SatisfiesAllThreeBounds a` and
`IsBreadthFirstFrom a N` (`1 ≤ N`), for every `n ≥ N` and generation `k : ℕ`,
`stickMax a n = ∑ j < 2 ^ k, stickMax a (2 ^ k * n + j)`. -/
theorem sum_descendants_stickMax {a : ℕ → UnitAddCircle} (ha : SatisfiesAllThreeBounds a)
    {N : ℕ} (hN : 1 ≤ N) (hbf : IsBreadthFirstFrom a N) {n : ℕ} (hn : N ≤ n) (k : ℕ) :
    stickMax a n = ∑ j ∈ Finset.range (2 ^ k), stickMax a (2 ^ k * n + j) := by
  have hinj := injective_of_satisfiesAllThreeBounds ha
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ih, pow_succ', mul_assoc, sum_range_two_mul]
    refine Finset.sum_congr rfl (fun j _ ↦ ?_)
    let m := 2 ^ k * n + j
    have hpow_ge : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 zero_lt_two
    have hmN : N ≤ m := by dsimp [m]; nlinarith
    have hm1 : 1 ≤ m := hN.trans hmN
    have hne : brokenStick a (2 * m) ≠ brokenStick a (2 * m + 1) := fun heq ↦ by
      have := brokenStick_injective_of_satisfiesAllThreeBounds ha
        (by omega : 1 ≤ 2 * m) (by omega : 1 ≤ 2 * m + 1) heq
      omega
    have hsum := sum_volume_childSticks hinj hm1
    rw [hbf m hmN, Finset.sum_pair hne,
      volume_brokenStick_eq_stickMax_of_satisfiesAllThreeBounds ha hm1,
      volume_brokenStick_eq_stickMax_of_satisfiesAllThreeBounds ha (by omega : 1 ≤ 2 * m),
      volume_brokenStick_eq_stickMax_of_satisfiesAllThreeBounds ha (by omega : 1 ≤ 2 * m + 1)]
      at hsum
    have h2m : 2 * (2 ^ k * n + j) = 2 * (2 ^ k * n) + 2 * j := by ring
    have h2m1 : 2 * (2 ^ k * n) + 2 * j + 1 = 2 * (2 ^ k * n) + (2 * j + 1) := by ring
    dsimp [m] at hsum
    rw [h2m, h2m1] at hsum
    exact hsum.symm

/-- Exact logarithmic formula (`stickMax a n = log₂((n + 1) / n)`) for every `n ≥ N` under
`SatisfiesAllThreeBounds a` and `IsBreadthFirstFrom a N`. -/
theorem stickMax_eq_logb_of_isBreadthFirstFrom {a : ℕ → UnitAddCircle}
    (ha : SatisfiesAllThreeBounds a) {N : ℕ} (hN : 1 ≤ N) (hbf : IsBreadthFirstFrom a N)
    {n : ℕ} (hn : N ≤ n) :
    stickMax a n = Real.logb 2 (((n + 1 : ℕ) : ℝ) / (n : ℝ)) := by
  have hn1 : 1 ≤ n := hN.trans hn
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let lo : ℕ → ℝ := fun k ↦
    ∑ j ∈ Finset.range (2 ^ k), (1 : ℝ) / (((2 ^ k * n + j + 1 : ℕ) : ℝ) * Real.log 2)
  let hi : ℕ → ℝ := fun k ↦
    ∑ j ∈ Finset.range (2 ^ k), (1 : ℝ) / (((2 ^ k * n + j : ℕ) : ℝ) * Real.log 2)
  have hlo_le : ∀ k : ℕ, lo k ≤ stickMax a n := fun k ↦ by
    rw [sum_descendants_stickMax ha hN hbf hn k]
    refine Finset.sum_le_sum (fun j _ ↦ ?_)
    have hpow_ge : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 zero_lt_two
    have hm1 : 1 ≤ 2 ^ k * n + j := by nlinarith
    exact (stickMax_mem_Ioo_of_satisfiesAllThreeBounds ha hm1).1.le
  have hle_hi : ∀ k : ℕ, stickMax a n ≤ hi k := fun k ↦ by
    rw [sum_descendants_stickMax ha hN hbf hn k]
    refine Finset.sum_le_sum (fun j _ ↦ ?_)
    have hpow_ge : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 zero_lt_two
    have hm1 : 1 ≤ 2 ^ k * n + j := by nlinarith
    exact (stickMax_mem_Ioo_of_satisfiesAllThreeBounds ha hm1).2.le
  have hlo_eq : ∀ k : ℕ,
      lo k = harmonicDiff (2 ^ k * (n + 1)) (2 ^ k * n) / Real.log 2 := fun k ↦ by
    have hadd : 2 ^ k * (n + 1) = 2 ^ k * n + 2 ^ k := by ring
    rw [hadd, harmonicDiff_add_right, Finset.sum_div]
    refine Finset.sum_congr rfl (fun j _ ↦ ?_)
    rw [div_div]
    have hj_eq : 2 ^ k * n + j + 1 = 2 ^ k * n + 1 + j := by omega
    rw [hj_eq]
  have hhi_sub_lo : ∀ k : ℕ,
      hi k - lo k =
        (1 : ℝ) / (((2 ^ k * n : ℕ) : ℝ) * Real.log 2) -
          (1 : ℝ) / (((2 ^ k * (n + 1) : ℕ) : ℝ) * Real.log 2) := fun k ↦ by
    dsimp [hi, lo]
    rw [← Finset.sum_sub_distrib]
    have hsub := Finset.sum_range_sub'
      (fun m : ℕ ↦ (1 : ℝ) / (((2 ^ k * n + m : ℕ) : ℝ) * Real.log 2)) (2 ^ k)
    have hcongr : ∑ j ∈ Finset.range (2 ^ k),
        ((1 : ℝ) / (((2 ^ k * n + j : ℕ) : ℝ) * Real.log 2) -
          (1 : ℝ) / (((2 ^ k * n + j + 1 : ℕ) : ℝ) * Real.log 2)) =
        ∑ j ∈ Finset.range (2 ^ k),
          ((1 : ℝ) / (((2 ^ k * n + j : ℕ) : ℝ) * Real.log 2) -
            (1 : ℝ) / (((2 ^ k * n + (j + 1) : ℕ) : ℝ) * Real.log 2)) := by
      refine Finset.sum_congr rfl (fun j _ ↦ ?_)
      have hj_eq : 2 ^ k * n + j + 1 = 2 ^ k * n + (j + 1) := by omega
      rw [hj_eq]
    have hmul_eq : 2 ^ k * n + 2 ^ k = 2 ^ k * (n + 1) := by ring
    rw [hcongr, hsub, Nat.add_zero, hmul_eq]
  have htend_mul : ∀ c : ℕ, 1 ≤ c →
      Filter.Tendsto (fun k : ℕ ↦ 2 ^ k * c) Filter.atTop Filter.atTop := fun c hc ↦ by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨b, fun k hk ↦ ?_⟩
    have h1 : b ≤ 2 ^ k := hk.trans (Nat.le_of_lt Nat.lt_two_pow_self)
    exact h1.trans (Nat.le_mul_of_pos_right _ hc)
  have htend_harm : Filter.Tendsto
      (fun k : ℕ ↦ harmonicDiff (2 ^ k * (n + 1)) (2 ^ k * n)) Filter.atTop
      (nhds (Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)))) := by
    have h1 := Real.tendsto_harmonic_sub_log.comp (htend_mul (n + 1) (by omega))
    have h2 := Real.tendsto_harmonic_sub_log.comp (htend_mul n hn1)
    have hcomb := (h1.sub h2).add (tendsto_const_nhds (x := Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ))))
    rw [sub_self, zero_add] at hcomb
    refine hcomb.congr (fun k ↦ ?_)
    have h2k_ne : ((2 ^ k : ℕ) : ℝ) ≠ 0 := by positivity
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    have hn1_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    simp only [Function.comp_apply, Nat.cast_mul]
    rw [harmonicDiff_def, Real.log_mul h2k_ne hn1_ne, Real.log_mul h2k_ne hn_ne,
      Real.log_div hn1_ne hn_ne]
    ring
  have htend_lo : Filter.Tendsto lo Filter.atTop
      (nhds (Real.logb 2 (((n + 1 : ℕ) : ℝ) / (n : ℝ)))) := by
    have ht := (htend_harm.div_const (Real.log 2)).congr (fun k ↦ (hlo_eq k).symm)
    simpa [Real.logb] using ht
  have htend_inv : ∀ c : ℕ, 1 ≤ c →
      Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / (((2 ^ k * c : ℕ) : ℝ) * Real.log 2))
        Filter.atTop (nhds 0) := fun c hc ↦ by
    have ht1 : Filter.Tendsto (fun k : ℕ ↦ (((2 ^ k * c : ℕ) : ℝ) * Real.log 2)⁻¹)
        Filter.atTop (nhds 0) := by
      refine tendsto_inv_atTop_zero.comp ?_
      exact (tendsto_natCast_atTop_atTop.comp (htend_mul c hc)).atTop_mul_const hlog2
    simpa [one_div] using ht1
  have htend_hi : Filter.Tendsto hi Filter.atTop
      (nhds (Real.logb 2 (((n + 1 : ℕ) : ℝ) / (n : ℝ)))) := by
    have hdiff_tend : Filter.Tendsto (fun k ↦ hi k - lo k) Filter.atTop (nhds (0 - 0)) :=
      ((htend_inv n hn1).sub (htend_inv (n + 1) (by omega))).congr (fun k ↦ (hhi_sub_lo k).symm)
    have hsum := htend_lo.add hdiff_tend
    rw [sub_self, add_zero] at hsum
    exact hsum.congr (fun k ↦ by ring)
  exact le_antisymm
    (ge_of_tendsto htend_hi (Filter.Eventually.of_forall hle_hi))
    (le_of_tendsto htend_lo (Filter.Eventually.of_forall hlo_le))

/-- Under `SatisfiesAllThreeBounds a` and `IsBreadthFirstFrom a N` (`1 ≤ N`), `stickLengths a n`
equals `stickLengths betSeq n` for all `n ≥ N`. -/
theorem stickLengths_eq_betSeq_of_isBreadthFirstFrom {a : ℕ → UnitAddCircle}
    (ha : SatisfiesAllThreeBounds a) {N : ℕ} (hN : 1 ≤ N) (hbf : IsBreadthFirstFrom a N)
    {n : ℕ} (hn : N ≤ n) :
    stickLengths a n = stickLengths betSeq n := by
  have hinj := injective_of_satisfiesAllThreeBounds ha
  have hn1 : 1 ≤ n := hN.trans hn
  have hcs := circleSticks_eq_image_brokenStick_of_isBreadthFirstFrom ha hN hbf hn
  have hinjOn : Set.InjOn (brokenStick a) (Finset.Ico n (2 * n) : Set ℕ) := by
    intro i hi j hj hij
    have hi_b := Finset.mem_Ico.mp (Finset.mem_coe.mp hi)
    have hj_b := Finset.mem_Ico.mp (Finset.mem_coe.mp hj)
    exact brokenStick_injective_of_satisfiesAllThreeBounds ha
      (by omega : 1 ≤ i) (by omega : 1 ≤ j) hij
  rw [stickLengths_def, ← map_volume_tupleCircleSticks hn1 (injective_seqPrefix_inf hinj n),
    ← circleSticks_def, hcs, Finset.image_val_of_injOn hinjOn, Multiset.map_map,
    stickLengths_betSeq hn1]
  refine Multiset.map_congr rfl (fun m hm ↦ ?_)
  have hm_b := Finset.mem_Ico.mp (Finset.mem_val.mp hm)
  have hm_ge : N ≤ m := hn.trans hm_b.1
  change (MeasureTheory.volume (brokenStick a m)).toReal =
    Real.logb 2 (((m + 1 : ℕ) : ℝ) / (m : ℝ))
  rw [volume_brokenStick_eq_stickMax_of_satisfiesAllThreeBounds ha (hN.trans hm_ge),
    stickMax_eq_logb_of_isBreadthFirstFrom ha hN hbf hm_ge]

/-- Downward gluing lemma: if `a` satisfies `SatisfiesAllThreeBounds a` and agrees with `betSeq`
in stick-length multiset at step `n + 1` (`1 ≤ n`), then
`stickLengths a n = stickLengths betSeq n`. -/
theorem stickLengths_pred_eq_betSeq {a : ℕ → UnitAddCircle} (ha : SatisfiesAllThreeBounds a)
    {n : ℕ} (hn : 1 ≤ n) (hsucc : stickLengths a (n + 1) = stickLengths betSeq (n + 1)) :
    stickLengths a n = stickLengths betSeq n := by
  have ha' := (satisfiesAllThreeBounds_def a).mp ha
  have hinj := injective_of_satisfiesAllThreeBounds ha
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  let ℓ : ℕ → ℝ := fun m ↦ Real.logb 2 (((m + 1 : ℕ) : ℝ) / (m : ℝ))
  have hℓ_anti : ∀ {i j : ℕ}, 1 ≤ i → i < j → ℓ j < ℓ i := by
    intro i j hi hij
    have hi_pos : (0 : ℝ) < i := by exact_mod_cast hi
    have hj_pos : (0 : ℝ) < j := by exact_mod_cast (hi.trans hij.le)
    refine Real.logb_lt_logb one_lt_two (by positivity) ?_
    rw [div_lt_div_iff₀ hj_pos hi_pos]
    push_cast
    linarith [show (i : ℝ) < j by exact_mod_cast hij]
  have hinj_snoc : Function.Injective (Fin.snoc (seqPrefix a n) (a n)) := by
    rw [← seqPrefix_succ]; exact injective_seqPrefix_inf hinj (n + 1)
  obtain ⟨L, hL_mem, p₁, _, p₂, _, hsum, hsplit⟩ :=
    exists_split_tupleStickLengths_snoc hn hinj_snoc
  rw [← stickLengths_def] at hL_mem
  have hS_a : stickLengths betSeq (n + 1) = (stickLengths a n).erase L + {p₁, p₂} := by
    rw [← hsucc, stickLengths_def a (n + 1), seqPrefix_succ, hsplit, ← stickLengths_def]
  have hIco_split : Finset.Ico (n + 1) (2 * (n + 1)) =
      Finset.Ico (n + 1) (2 * n) ∪ {2 * n, 2 * n + 1} := by
    ext m; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    omega
  have hIco_disj : Disjoint (Finset.Ico (n + 1) (2 * n)) {2 * n, 2 * n + 1} := by
    rw [Finset.disjoint_right]
    intro m hm hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    simp only [Finset.mem_Ico] at hmem
    omega
  have hpair_val : ({2 * n, 2 * n + 1} : Finset ℕ).val = {2 * n, 2 * n + 1} := by
    have hne : (2 * n : ℕ) ∉ ({2 * n + 1} : Finset ℕ) := Finset.notMem_singleton.mpr (by omega)
    rw [← Finset.cons_eq_insert (2 * n) {2 * n + 1} hne, Finset.cons_val, Finset.singleton_val]
    rfl
  have hS_bet : stickLengths betSeq (n + 1) =
      (Finset.Ico (n + 1) (2 * n)).val.map ℓ + {ℓ (2 * n), ℓ (2 * n + 1)} := by
    rw [stickLengths_betSeq (by omega : 1 ≤ n + 1), hIco_split,
      ← Finset.disjUnion_eq_union _ _ hIco_disj, Finset.disjUnion_val, Multiset.map_add,
      hpair_val]
    simp [ℓ]
  have h2n_lt : (n : ℝ) * ℓ (2 * n) < 1 / (2 * Real.log 2) := by
    dsimp [ℓ]
    have h1_lt : (1 : ℝ) < (((2 * n + 1 : ℕ) : ℝ) / ((2 * n : ℕ) : ℝ)) := by
      rw [one_lt_div (by positivity)]; push_cast; linarith
    have hlog_lt : Real.log (((2 * n + 1 : ℕ) : ℝ) / ((2 * n : ℕ) : ℝ)) <
        1 / (2 * (n : ℝ)) := by
      have hsub := Real.log_lt_sub_one_of_pos (by positivity) h1_lt.ne'
      have heq : (((2 * n + 1 : ℕ) : ℝ) / ((2 * n : ℕ) : ℝ)) - 1 = 1 / (2 * (n : ℝ)) := by
        push_cast; field_simp; ring
      linarith
    rw [Real.logb, ← mul_div_assoc, div_lt_iff₀ hlog2]
    have hmul := mul_lt_mul_of_pos_left hlog_lt hn_pos
    have hrhs : (n : ℝ) * (1 / (2 * (n : ℝ))) = 1 / 2 := by field_simp
    have hlhs : 1 / (2 * Real.log 2) * Real.log 2 = 1 / 2 := by field_simp
    linarith
  have h2n1_lt : (n : ℝ) * ℓ (2 * n + 1) < 1 / (2 * Real.log 2) := by
    have hlt := hℓ_anti (by omega : 1 ≤ 2 * n) (by omega : 2 * n < 2 * n + 1)
    nlinarith
  have hnot_er : ∀ x : ℝ, (n : ℝ) * x < 1 / (2 * Real.log 2) →
      x ∉ (stickLengths a n).erase L := by
    intro x hx_lt hx_mem
    have hmin_gt := (ha' n hn).2.2
    have hmin_le := stickMin_le_of_mem (Multiset.mem_of_mem_erase hx_mem)
    nlinarith
  have hmem_pair : ∀ x ∈ stickLengths betSeq (n + 1),
      (n : ℝ) * x < 1 / (2 * Real.log 2) → x = p₁ ∨ x = p₂ := by
    intro x hx_S hx_lt
    rw [hS_a, Multiset.mem_add] at hx_S
    rcases hx_S with hx_er | hx_p
    · exact absurd hx_er (hnot_er x hx_lt)
    · simpa using hx_p
  have hx1_mem : ℓ (2 * n) ∈ stickLengths betSeq (n + 1) := by rw [hS_bet]; simp
  have hx2_mem : ℓ (2 * n + 1) ∈ stickLengths betSeq (n + 1) := by rw [hS_bet]; simp
  have hne_12 : ℓ (2 * n + 1) ≠ ℓ (2 * n) :=
    (hℓ_anti (by omega : 1 ≤ 2 * n) (by omega : 2 * n < 2 * n + 1)).ne
  have hpair_eq : ({p₁, p₂} : Multiset ℝ) = {ℓ (2 * n), ℓ (2 * n + 1)} := by
    rcases hmem_pair _ hx1_mem h2n_lt with rfl | rfl <;>
      rcases hmem_pair _ hx2_mem h2n1_lt with h | h
    · exact absurd h hne_12
    · rw [h]
    · rw [h, Multiset.pair_comm]
    · exact absurd h hne_12
  have hsum_eq : p₁ + p₂ = ℓ (2 * n) + ℓ (2 * n + 1) := by
    simpa using congrArg Multiset.sum hpair_eq
  have hmerge : ℓ (2 * n) + ℓ (2 * n + 1) = ℓ n := by
    dsimp [ℓ]
    rw [← Real.logb_mul (by positivity) (by positivity)]
    congr 1; push_cast; field_simp; ring
  have her_eq : (stickLengths a n).erase L = (Finset.Ico (n + 1) (2 * n)).val.map ℓ := by
    have hcomb : (stickLengths a n).erase L + {ℓ (2 * n), ℓ (2 * n + 1)} =
        (Finset.Ico (n + 1) (2 * n)).val.map ℓ + {ℓ (2 * n), ℓ (2 * n + 1)} := by
      have heq := hS_a.symm.trans hS_bet
      rwa [hpair_eq] at heq
    exact add_right_cancel hcomb
  have ha_eq : stickLengths a n = (Finset.Ico (n + 1) (2 * n)).val.map ℓ + {ℓ n} := by
    rw [← Multiset.cons_erase hL_mem, ← Multiset.singleton_add, add_comm, her_eq,
      ← hsum, hsum_eq, hmerge]
  have hIco_n : Finset.Ico n (2 * n) = insert n (Finset.Ico (n + 1) (2 * n)) := by
    ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  have hn_not : n ∉ Finset.Ico (n + 1) (2 * n) := by simp
  rw [ha_eq, stickLengths_betSeq hn, hIco_n, ← Finset.cons_eq_insert _ _ hn_not,
    Finset.cons_val, Multiset.map_cons, add_comm, Multiset.singleton_add]

/-- Theorem 8: `betSeq` is the unique eventually greedy stick-breaking sequence (up to
stick-length equivalence `StickLengthEquiv`) satisfying all three strict bounds
`SatisfiesAllThreeBounds`. -/
theorem stickLengthEquiv_betSeq_of_isEventuallyGreedy {a : ℕ → UnitAddCircle}
    (hev : IsEventuallyGreedy a) (ha : SatisfiesAllThreeBounds a) : StickLengthEquiv a betSeq := by
  obtain ⟨_, N, hN, hbf⟩ := hev
  rw [stickLengthEquiv_def]
  intro n hn
  rcases le_or_gt N n with hNn | hnN
  · exact stickLengths_eq_betSeq_of_isBreadthFirstFrom ha hN hbf hNn
  · have hdown : ∀ d : ℕ, ∀ m : ℕ, 1 ≤ m → m + d = N →
        stickLengths a m = stickLengths betSeq m := by
      intro d
      induction d with
      | zero =>
        intro m _ hEq; subst hEq
        exact stickLengths_eq_betSeq_of_isBreadthFirstFrom ha hN hbf le_rfl
      | succ d ih =>
        intro m hm hEq
        have hsucc := ih (m + 1) (by omega) (by omega)
        exact stickLengths_pred_eq_betSeq ha hm hsucc
    exact hdown (N - n) n hn (by omega)

/-- Corollary of Theorem 8: `betSeq` is the unique greedy stick-breaking sequence (up to
stick-length equivalence `StickLengthEquiv`) satisfying all three strict bounds
`SatisfiesAllThreeBounds`. -/
theorem stickLengthEquiv_betSeq_of_isGreedyStickBreaking {a : ℕ → UnitAddCircle}
    (hg : IsGreedyStickBreaking a) (ha : SatisfiesAllThreeBounds a) : StickLengthEquiv a betSeq :=
  stickLengthEquiv_betSeq_of_isEventuallyGreedy
    ⟨((isGreedyStickBreaking_def a).mp hg).1, 1, le_rfl,
      isBreadthFirstFrom_one_of_isGreedyStickBreaking hg ha⟩ ha

end Papers.arxiv_2610_05067
