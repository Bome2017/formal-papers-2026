module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnav Garg, "Impartial Combinatorial Games
   and the Nuclear Escalation Ladder", arXiv:2606.29015, https://arxiv.org/abs/2606.29015.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_29015.Defs

import Mathlib.Data.Nat.ModEq

/-!
# Single-Ladder Misère Analysis, Design Corollaries, Worked Examples, and Periodicity

This module formalizes Section 4 of Arnav Garg, *"Impartial Combinatorial
Games and the Nuclear Escalation Ladder"* (`arXiv:2606.29015`, formalized from
`escalation.tex`), built under standard Lean axioms on top of
`Papers.arxiv_2606_29015.Defs`:

1. **Deterrence periodicity**:
   - Exact characterization of misère P-positions for contiguous escalation sets `{1, ..., m}`
     (`1 ≤ m`) in both unbounded distance coordinates (`singleTheaterSubtractionGame m`,
     `r ≡ 1 [MOD m + 1]`), bounded distance coordinates (`singleTheaterGame m N`), and upward
     rung coordinates (`singleTheaterRungGame m N`, `N - n ≡ 1 [MOD m + 1]`), together with
     remainder (`% (m + 1) = 1`), misère N-position duals, and the explicit winning move
     `j = (r - 1) % (m + 1) ∈ escalationSet m` from every non-terminal misère N-position.
2. **Status-quo stability and ladder design**:
   - Exact characterization of status-quo stability at rung `0` (and distance `Fin.last N`) as
     `N ≡ 1 [MOD m + 1]`, stability-flip theorems under lengthening `N ↦ N + 1`, and a concrete
     non-monotonicity witness in escalation granularity `m` at `N = 10` (`m = 1, 2, 3`).
3. **Worked single-ladder tables**:
   - Complete rung-by-rung misère classification tables and status-quo outcomes for
     `(m = 1, N = 12)`, `(m = 2, N = 10)` (Europe theater), and `(m = 3, N = 12)`.
4. **Non-contiguous escalation sets and Guy–Smith ultimate periodicity**:
   - Exact normal-play Grundy sequence (`r % 2`) and misère P-position sequence (`r % 2 = 1`) for
     the flexible-response jump set `S = {1, 3}` (bounded and unbounded), proof that the misère
     P-positions of `S = {1, 4}` cannot occupy any single congruence class `r ≡ a [MOD d]`, and
     Guy–Smith ultimate periodicity corollaries for arbitrary finite escalation sets `S : Finset ℕ`.

## Main declarations

- `deterrence_periodicity_distance_unbounded`, `singleTheaterSubtractionGame_miserePPositions_eq`,
  `deterrence_periodicity_distance`, `deterrence_periodicity_rung`,
  `deterrence_winningMove_unbounded`, `deterrence_winningMove_distance`
- `statusQuo_isMiserePPosition_iff`, `statusQuo_distance_isMiserePPosition_iff`,
  `statusQuo_lengthen_flip_to_N`, `statusQuo_lengthen_flip_to_P`,
  `statusQuo_nonmonotone_in_granularity`
- `example_m1_isMiserePPosition_iff`, `example_m1_table`,
  `example_m2_isMiserePPosition_iff`, `example_m2_isMiserePPosition_iff_mem`, `example_m2_table`,
  `example_m3_isMiserePPosition_iff`, `example_m3_isMiserePPosition_iff_mem`, `example_m3_table`
- `flexibleResponse_grundy`, `flexibleResponse_isMiserePPosition_iff`,
  `subtractionGame_pair_one_four_not_single_congruence`,
  `escalationFinset_grundy_ultimatelyPeriodic`,
  `escalationFinset_isMiserePPosition_ultimatelyPeriodic`,
  `escalationFinset_grundy_and_misere_ultimatelyPeriodic`

## Source correspondence

- `escalation.tex`:
  - : `singleTheaterSubtractionGame_step_one_not_modEq`,
    `singleTheaterSubtractionGame_step_two_modEq`, `deterrence_periodicity_distance_unbounded`,
    `singleTheaterSubtractionGame_miserePPositions_eq`, `deterrence_periodicity_distance`,
    `deterrence_periodicity_rung`, `deterrence_periodicity_distance_unbounded_mod`,
    `deterrence_periodicity_distance_mod`, `deterrence_periodicity_rung_mod`,
    `deterrence_periodicity_distance_unbounded_isMisereNPosition_iff`,
    `deterrence_periodicity_distance_isMisereNPosition_iff`,
    `deterrence_periodicity_rung_isMisereNPosition_iff`, `deterrence_winningMove_unbounded`,
    `deterrence_winningMove_distance`.
  - : `statusQuo_isMiserePPosition_iff`,
    `statusQuo_isMiserePPosition_iff_mod`, `statusQuo_isMisereNPosition_iff`,
    `statusQuo_distance_isMiserePPosition_iff`.
  - : `statusQuo_lengthen_flip_to_N`, `statusQuo_lengthen_flip_to_P`,
    `statusQuo_nonmonotone_in_granularity`.
  - : `example_m1_isMiserePPosition_iff`, `example_m1_table`,
    `example_m1_statusQuo_isMisereNPosition`.
  - : `example_m2_isMiserePPosition_iff`, `example_m2_isMiserePPosition_iff_mem`,
    `example_m2_table`, `example_m2_statusQuo_isMiserePPosition`.
  - : `example_m3_isMiserePPosition_iff`, `example_m3_isMiserePPosition_iff_mem`,
    `example_m3_table`, `example_m3_statusQuo_isMisereNPosition`.
  - Section 4.3 (non-contiguous escalation sets & Guy–Smith periodicity):
    `flexibleResponse_grundy`, `flexibleResponse_isPPosition_iff`,
    `flexibleResponse_isMiserePPosition_iff`, `flexibleResponse_bounded_grundy`,
    `flexibleResponse_bounded_isMiserePPosition_iff`,
    `subtractionGame_pair_one_four_not_single_congruence`,
    `escalationFinset_grundy_ultimatelyPeriodic`,
    `escalationFinset_isMiserePPosition_ultimatelyPeriodic`,
    `escalationFinset_grundy_and_misere_ultimatelyPeriodic`.

## Formalization Notes

None.
-/

public section

open Function Relation Set

namespace Papers.arxiv_2606_29015

private lemma modEq_one_iff_mod_eq_one {m r : ℕ} (hm : 1 ≤ m) :
    r ≡ 1 [MOD m + 1] ↔ r % (m + 1) = 1 := by
  rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 1 < m + 1)]

/-! ### 1. Deterrence Periodicity -/

section DeterrencePeriodicity

/-- Inductive step (I) of deterrence periodicity: from any state `r ≡ 1 [MOD m + 1]` in
`singleTheaterSubtractionGame m`, no legal escalation step lands on a state congruent to `1`
modulo `m + 1`. -/
theorem singleTheaterSubtractionGame_step_one_not_modEq {m r r' : ℕ}
    (hr : r ≡ 1 [MOD m + 1]) (hadj : (singleTheaterSubtractionGame m).Adj r r') :
    ¬ r' ≡ 1 [MOD m + 1] := by
  obtain ⟨d, hd1, hdm, hdr, rfl⟩ := singleTheaterSubtractionGame_adj_iff.mp hadj
  intro hr'
  have hsum : (r - d) + d ≡ 1 + d [MOD m + 1] := hr'.add_right d
  rw [Nat.sub_add_cancel hdr] at hsum
  have h1d : 1 + d ≡ 1 + 0 [MOD m + 1] := hsum.symm.trans hr
  have hd0 : d % (m + 1) = 0 := Nat.ModEq.add_left_cancel' 1 h1d
  rw [Nat.mod_eq_of_lt (by omega)] at hd0
  omega

/-- Inductive step (II) of deterrence periodicity: from any positive state `1 ≤ r` with
`¬ r ≡ 1 [MOD m + 1]`, the step `j = (r - 1) % (m + 1)` belongs to `escalationSet m`, defines a
legal move `r → r - j` in `singleTheaterSubtractionGame m` with `1 ≤ r - j`, and lands on a state
congruent to `1` modulo `m + 1`. -/
theorem singleTheaterSubtractionGame_step_two_modEq {m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r)
    (hne : ¬ r ≡ 1 [MOD m + 1]) :
    let j := (r - 1) % (m + 1)
    j ∈ escalationSet m ∧ j ≤ r ∧ 1 ≤ r - j ∧
      (singleTheaterSubtractionGame m).Adj r (r - j) ∧ r - j ≡ 1 [MOD m + 1] := by
  dsimp only
  set j := (r - 1) % (m + 1)
  have hj0 : j ≠ 0 := by
    intro h0
    apply hne
    have hdiv : (r - 1) % (m + 1) = 0 % (m + 1) := by simpa [j] using h0
    have hmod : r - 1 ≡ 0 [MOD m + 1] := hdiv
    have hadd := hmod.add_right 1
    simpa [Nat.sub_add_cancel hr] using hadd
  have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Nat.mod_lt (r - 1) (Nat.succ_pos m))
  have hj_mem : j ∈ escalationSet m := (mem_escalationSet_iff m j).mpr ⟨hj1, hjm⟩
  have hj_le_sub : j ≤ r - 1 := Nat.mod_le (r - 1) (m + 1)
  have hjr : j ≤ r := le_trans hj_le_sub (Nat.sub_le r 1)
  have hrj1 : 1 ≤ r - j := by omega
  have hadj : (singleTheaterSubtractionGame m).Adj r (r - j) :=
    singleTheaterSubtractionGame_adj_iff.mpr ⟨j, hj1, hjm, hjr, rfl⟩
  have hcongr : r - j ≡ 1 [MOD m + 1] := by
    have hdecomp : r - j = (m + 1) * ((r - 1) / (m + 1)) + 1 := by
      have hdiv := (Nat.div_add_mod (r - 1) (m + 1)).symm
      dsimp only [j]
      omega
    rw [modEq_one_iff_mod_eq_one hm, hdecomp, Nat.mul_add_mod,
      Nat.mod_eq_of_lt (by omega : 1 < m + 1)]
  exact ⟨hj_mem, hjr, hrj1, hadj, hcongr⟩

/-- **Deterrence Periodicity (Unbounded Distance Form).** For `1 ≤ m`, a state `r : ℕ` is a misère
P-position in `singleTheaterSubtractionGame m` if and only if `r ≡ 1 [MOD m + 1]`. -/
theorem deterrence_periodicity_distance_unbounded {m : ℕ} (hm : 1 ≤ m) (r : ℕ) :
    (singleTheaterSubtractionGame m).IsMiserePPosition
        singleTheaterSubtractionGame_wellFounded_flip r ↔
      r ≡ 1 [MOD m + 1] := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    rcases r with _ | _ | r
    · refine iff_of_false ?_ ?_
      · exact (Digraph.isMisereNPosition_iff_not_isMiserePPosition.mp
          (singleTheaterSubtractionGame_zero_isMisereNPosition m))
      · rw [modEq_one_iff_mod_eq_one hm, Nat.zero_mod]
        exact Nat.zero_ne_one
    · change (singleTheaterSubtractionGame m).IsMiserePPosition
          singleTheaterSubtractionGame_wellFounded_flip 1 ↔ 1 ≡ 1 [MOD m + 1]
      refine iff_of_true ?_ (Nat.ModEq.refl 1)
      rw [singleTheaterSubtractionGame_isMiserePPosition_iff_of_ne_zero hm one_ne_zero]
      intro r' hadj
      obtain ⟨d, hd1, _, hdr, rfl⟩ := singleTheaterSubtractionGame_adj_iff.mp hadj
      have hd_eq : d = 1 := by omega
      subst hd_eq
      exact singleTheaterSubtractionGame_zero_isMisereNPosition m
    · set s := r + 2
      constructor
      · intro hsP
        by_contra hne
        obtain ⟨_, _, _, hadj, hcongr⟩ :=
          singleTheaterSubtractionGame_step_two_modEq hm (by omega : 1 ≤ s) hne
        have hlt : s - (s - 1) % (m + 1) < s := singleTheaterSubtractionGame_lt_of_adj hadj
        have hsubP : (singleTheaterSubtractionGame m).IsMiserePPosition
            singleTheaterSubtractionGame_wellFounded_flip (s - (s - 1) % (m + 1)) :=
          (ih _ hlt).mpr hcongr
        have hsN : (singleTheaterSubtractionGame m).IsMisereNPosition
            singleTheaterSubtractionGame_wellFounded_flip s :=
          (singleTheaterSubtractionGame_isMisereNPosition_iff_zero_or_exists hm).mpr
            (.inr ⟨_, hadj, hsubP⟩)
        exact Digraph.isMisereNPosition_iff_not_isMiserePPosition.mp hsN hsP
      · intro hcongr
        rw [singleTheaterSubtractionGame_isMiserePPosition_iff_of_ne_zero hm (by omega)]
        intro s' hadj
        have hlt : s' < s := singleTheaterSubtractionGame_lt_of_adj hadj
        have hne : ¬ s' ≡ 1 [MOD m + 1] :=
          singleTheaterSubtractionGame_step_one_not_modEq hcongr hadj
        exact Digraph.isMisereNPosition_iff_not_isMiserePPosition.mpr ((ih s' hlt).not.mpr hne)

/-- Set equality characterizing all misère P-positions of `singleTheaterSubtractionGame m` for
`1 ≤ m` as `{r : ℕ | r ≡ 1 [MOD m + 1]}`. -/
theorem singleTheaterSubtractionGame_miserePPositions_eq {m : ℕ} (hm : 1 ≤ m) :
    {r : ℕ | (singleTheaterSubtractionGame m).IsMiserePPosition
        singleTheaterSubtractionGame_wellFounded_flip r} =
      {r : ℕ | r ≡ 1 [MOD m + 1]} := by
  ext r
  exact deterrence_periodicity_distance_unbounded hm r

/-- **Deterrence Periodicity (Bounded Distance Form).** For `1 ≤ m`, a state `r : Fin (N + 1)` is a
misère P-position in `singleTheaterGame m N` if and only if `r.1 ≡ 1 [MOD m + 1]`. -/
theorem deterrence_periodicity_distance {m N : ℕ} (hm : 1 ≤ m) (r : Fin (N + 1)) :
    (singleTheaterGame m N).IsMiserePPosition singleTheaterGame_wellFounded_flip r ↔
      r.1 ≡ 1 [MOD m + 1] := by
  rw [singleTheaterGame_isMiserePPosition_iff, deterrence_periodicity_distance_unbounded hm]

/-- **Deterrence Periodicity (Upward Rung Form).** For `1 ≤ m`, rung `n : Fin (N + 1)` is a
misère P-position in `singleTheaterRungGame m N` if and only if `N - n.1 ≡ 1 [MOD m + 1]`. -/
theorem deterrence_periodicity_rung {m N : ℕ} (hm : 1 ≤ m) (n : Fin (N + 1)) :
    (singleTheaterRungGame m N).IsMiserePPosition singleTheaterRungGame_wellFounded_flip n ↔
      N - n.1 ≡ 1 [MOD m + 1] := by
  rw [singleTheaterRungGame_isMiserePPosition_iff, deterrence_periodicity_distance hm,
    distanceOfRung_val]

/-- Remainder form (`r % (m + 1) = 1`) of `deterrence_periodicity_distance_unbounded`. -/
theorem deterrence_periodicity_distance_unbounded_mod {m : ℕ} (hm : 1 ≤ m) (r : ℕ) :
    (singleTheaterSubtractionGame m).IsMiserePPosition
        singleTheaterSubtractionGame_wellFounded_flip r ↔
      r % (m + 1) = 1 := by
  rw [deterrence_periodicity_distance_unbounded hm, modEq_one_iff_mod_eq_one hm]

/-- Remainder form (`r.1 % (m + 1) = 1`) of `deterrence_periodicity_distance`. -/
theorem deterrence_periodicity_distance_mod {m N : ℕ} (hm : 1 ≤ m) (r : Fin (N + 1)) :
    (singleTheaterGame m N).IsMiserePPosition singleTheaterGame_wellFounded_flip r ↔
      r.1 % (m + 1) = 1 := by
  rw [deterrence_periodicity_distance hm, modEq_one_iff_mod_eq_one hm]

/-- Remainder form (`(N - n.1) % (m + 1) = 1`) of `deterrence_periodicity_rung`. -/
theorem deterrence_periodicity_rung_mod {m N : ℕ} (hm : 1 ≤ m) (n : Fin (N + 1)) :
    (singleTheaterRungGame m N).IsMiserePPosition singleTheaterRungGame_wellFounded_flip n ↔
      (N - n.1) % (m + 1) = 1 := by
  rw [deterrence_periodicity_rung hm, modEq_one_iff_mod_eq_one hm]

/-- Misère N-position dual on unbounded distances: `r` is a misère N-position in
`singleTheaterSubtractionGame m` iff `r % (m + 1) ≠ 1`. -/
theorem deterrence_periodicity_distance_unbounded_isMisereNPosition_iff {m : ℕ} (hm : 1 ≤ m)
    (r : ℕ) :
    (singleTheaterSubtractionGame m).IsMisereNPosition
        singleTheaterSubtractionGame_wellFounded_flip r ↔
      r % (m + 1) ≠ 1 := by
  rw [Digraph.isMisereNPosition_iff_not_isMiserePPosition,
    deterrence_periodicity_distance_unbounded_mod hm]

/-- Misère N-position dual on bounded distances: `r : Fin (N + 1)` is a misère N-position in
`singleTheaterGame m N` iff `r.1 % (m + 1) ≠ 1`. -/
theorem deterrence_periodicity_distance_isMisereNPosition_iff {m N : ℕ} (hm : 1 ≤ m)
    (r : Fin (N + 1)) :
    (singleTheaterGame m N).IsMisereNPosition singleTheaterGame_wellFounded_flip r ↔
      r.1 % (m + 1) ≠ 1 := by
  rw [Digraph.isMisereNPosition_iff_not_isMiserePPosition, deterrence_periodicity_distance_mod hm]

/-- Misère N-position dual on upward rungs: `n : Fin (N + 1)` is a misère N-position in
`singleTheaterRungGame m N` iff `(N - n.1) % (m + 1) ≠ 1`. -/
theorem deterrence_periodicity_rung_isMisereNPosition_iff {m N : ℕ} (hm : 1 ≤ m)
    (n : Fin (N + 1)) :
    (singleTheaterRungGame m N).IsMisereNPosition singleTheaterRungGame_wellFounded_flip n ↔
      (N - n.1) % (m + 1) ≠ 1 := by
  rw [Digraph.isMisereNPosition_iff_not_isMiserePPosition, deterrence_periodicity_rung_mod hm]

/-- **Explicit Winning Move (Unbounded Distance Form).** From any positive distance `r` with
`¬ r ≡ 1 [MOD m + 1]` (necessarily `2 ≤ r`), subtracting `j = (r - 1) % (m + 1) ∈ escalationSet m`
is a legal move in `singleTheaterSubtractionGame m` to a positive misère P-position `r - j`. -/
theorem deterrence_winningMove_unbounded {m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r)
    (hne : ¬ r ≡ 1 [MOD m + 1]) :
    let j := (r - 1) % (m + 1)
    j ∈ escalationSet m ∧ j ≤ r ∧ 1 ≤ r - j ∧
      (singleTheaterSubtractionGame m).Adj r (r - j) ∧
      (singleTheaterSubtractionGame m).IsMiserePPosition
        singleTheaterSubtractionGame_wellFounded_flip (r - j) := by
  obtain ⟨hmem, hjr, hrj1, hadj, hcongr⟩ := singleTheaterSubtractionGame_step_two_modEq hm hr hne
  exact ⟨hmem, hjr, hrj1, hadj, (deterrence_periodicity_distance_unbounded hm _).mpr hcongr⟩

/-- **Explicit Winning Move (Bounded Distance Form).** From any positive state `r : Fin (N + 1)`
with `¬ r.1 ≡ 1 [MOD m + 1]`, subtracting `j = (r.1 - 1) % (m + 1) ∈ escalationSet m` is a legal
move in `singleTheaterGame m N` landing on a positive misère P-position. -/
theorem deterrence_winningMove_distance {m N : ℕ} (hm : 1 ≤ m) {r : Fin (N + 1)} (hr : 1 ≤ r.1)
    (hne : ¬ r.1 ≡ 1 [MOD m + 1]) :
    let j := (r.1 - 1) % (m + 1)
    let r' : Fin (N + 1) := ⟨r.1 - j, Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.2⟩
    j ∈ escalationSet m ∧ j ≤ r.1 ∧ 1 ≤ r'.1 ∧
      (singleTheaterGame m N).Adj r r' ∧
      (singleTheaterGame m N).IsMiserePPosition singleTheaterGame_wellFounded_flip r' := by
  obtain ⟨hmem, hjr, hrj1, hadj, hP⟩ := deterrence_winningMove_unbounded hm hr hne
  obtain ⟨d, hd1, hdm, hdr, heq⟩ := singleTheaterSubtractionGame_adj_iff.mp hadj
  refine ⟨hmem, hjr, hrj1, singleTheaterGame_adj_iff.mpr ⟨d, hd1, hdm, hdr, heq⟩, ?_⟩
  rw [singleTheaterGame_isMiserePPosition_iff]
  exact hP

end DeterrencePeriodicity

/-! ### 2. Status-Quo Stability and Ladder Design -/

section StatusQuoAndDesign

/-- **Status-Quo Stability (Rung Form).** For `1 ≤ m`, the status-quo rung `0` in
`singleTheaterRungGame m N` is a misère P-position if and only if `N ≡ 1 [MOD m + 1]`. -/
theorem statusQuo_isMiserePPosition_iff {m N : ℕ} (hm : 1 ≤ m) :
    (singleTheaterRungGame m N).IsMiserePPosition singleTheaterRungGame_wellFounded_flip 0 ↔
      N ≡ 1 [MOD m + 1] := by
  simpa using deterrence_periodicity_rung hm (0 : Fin (N + 1))

/-- Remainder form (`N % (m + 1) = 1`) of `statusQuo_isMiserePPosition_iff`. -/
theorem statusQuo_isMiserePPosition_iff_mod {m N : ℕ} (hm : 1 ≤ m) :
    (singleTheaterRungGame m N).IsMiserePPosition singleTheaterRungGame_wellFounded_flip 0 ↔
      N % (m + 1) = 1 := by
  rw [statusQuo_isMiserePPosition_iff hm, modEq_one_iff_mod_eq_one hm]

/-- Misère N-position characterization of the status-quo rung `0`: the initiator wins under optimal
play if and only if `N % (m + 1) ≠ 1`. -/
theorem statusQuo_isMisereNPosition_iff {m N : ℕ} (hm : 1 ≤ m) :
    (singleTheaterRungGame m N).IsMisereNPosition singleTheaterRungGame_wellFounded_flip 0 ↔
      N % (m + 1) ≠ 1 := by
  rw [Digraph.isMisereNPosition_iff_not_isMiserePPosition, statusQuo_isMiserePPosition_iff_mod hm]

/-- **Status-Quo Stability (Distance Form).** For `1 ≤ m`, the maximal-distance state `Fin.last N`
in `singleTheaterGame m N` is a misère P-position if and only if `N ≡ 1 [MOD m + 1]`. -/
theorem statusQuo_distance_isMiserePPosition_iff {m N : ℕ} (hm : 1 ≤ m) :
    (singleTheaterGame m N).IsMiserePPosition singleTheaterGame_wellFounded_flip (Fin.last N) ↔
      N ≡ 1 [MOD m + 1] := by
  simpa using deterrence_periodicity_distance hm (Fin.last N)

/-- **Ladder Lengthening (`P → N`).** If `1 ≤ m` and `N ≡ 1 [MOD m + 1]`, the status-quo rung `0`
is a misère P-position on ladder `N` and flips to a misère N-position on ladder `N + 1`. -/
theorem statusQuo_lengthen_flip_to_N {m N : ℕ} (hm : 1 ≤ m) (hN : N ≡ 1 [MOD m + 1]) :
    (singleTheaterRungGame m N).IsMiserePPosition singleTheaterRungGame_wellFounded_flip 0 ∧
      (singleTheaterRungGame m (N + 1)).IsMisereNPosition
        singleTheaterRungGame_wellFounded_flip 0 := by
  refine ⟨(statusQuo_isMiserePPosition_iff hm).mpr hN, ?_⟩
  rw [statusQuo_isMisereNPosition_iff hm]
  have hmod : N % (m + 1) = 1 := (modEq_one_iff_mod_eq_one hm).mp hN
  rw [Nat.add_mod, hmod, Nat.mod_eq_of_lt (by omega : 1 < m + 1)]
  rcases eq_or_lt_of_le hm with rfl | hm2
  · decide
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega

/-- **Ladder Lengthening (`N → P`).** If `1 ≤ m` and `N ≡ 0 [MOD m + 1]`, the status-quo rung `0`
is a misère N-position on ladder `N` and flips to a misère P-position on ladder `N + 1`. -/
theorem statusQuo_lengthen_flip_to_P {m N : ℕ} (hm : 1 ≤ m) (hN : N ≡ 0 [MOD m + 1]) :
    (singleTheaterRungGame m N).IsMisereNPosition singleTheaterRungGame_wellFounded_flip 0 ∧
      (singleTheaterRungGame m (N + 1)).IsMiserePPosition
        singleTheaterRungGame_wellFounded_flip 0 := by
  refine ⟨?_, (statusQuo_isMiserePPosition_iff hm).mpr ?_⟩
  · rw [statusQuo_isMisereNPosition_iff hm]
    have hmod : N % (m + 1) = 0 := by
      simpa [Nat.ModEq, Nat.zero_mod] using hN
    omega
  · simpa using hN.add_right 1

/-- **Non-Monotonicity in Escalation Granularity.** At ladder length `N = 10`, the status-quo rung
`0` is a misère N-position for `m = 1`, a misère P-position for `m = 2`, and again a misère
N-position for `m = 3`. -/
theorem statusQuo_nonmonotone_in_granularity :
    (singleTheaterRungGame 1 10).IsMisereNPosition singleTheaterRungGame_wellFounded_flip 0 ∧
      (singleTheaterRungGame 2 10).IsMiserePPosition singleTheaterRungGame_wellFounded_flip 0 ∧
      (singleTheaterRungGame 3 10).IsMisereNPosition singleTheaterRungGame_wellFounded_flip 0 := by
  rw [statusQuo_isMisereNPosition_iff (m := 1) (N := 10) (by decide),
    statusQuo_isMiserePPosition_iff_mod (m := 2) (N := 10) (by decide),
    statusQuo_isMisereNPosition_iff (m := 3) (N := 10) (by decide)]
  decide

end StatusQuoAndDesign

/-! ### 3. Worked Examples -/

section WorkedExamples

/-- **Worked Example (`m = 1, N = 12`).** Rung `n : Fin 13` is a misère P-position in
`singleTheaterRungGame 1 12` if and only if the distance `12 - n.1` is odd. -/
theorem example_m1_isMiserePPosition_iff (n : Fin 13) :
    (singleTheaterRungGame 1 12).IsMiserePPosition singleTheaterRungGame_wellFounded_flip n ↔
      Odd (12 - n.1) := by
  rw [deterrence_periodicity_rung_mod (by decide), Nat.odd_iff]

/-- Full 13-rung misère classification table (`n = 0..12`) for `m = 1, N = 12`. -/
theorem example_m1_table :
    let G := singleTheaterRungGame 1 12
    let hwf := singleTheaterRungGame_wellFounded_flip (m := 1) (N := 12)
    G.IsMisereNPosition hwf 12 ∧ G.IsMiserePPosition hwf 11 ∧
      G.IsMisereNPosition hwf 10 ∧ G.IsMiserePPosition hwf 9 ∧
      G.IsMisereNPosition hwf 8 ∧ G.IsMiserePPosition hwf 7 ∧
      G.IsMisereNPosition hwf 6 ∧ G.IsMiserePPosition hwf 5 ∧
      G.IsMisereNPosition hwf 4 ∧ G.IsMiserePPosition hwf 3 ∧
      G.IsMisereNPosition hwf 2 ∧ G.IsMiserePPosition hwf 1 ∧
      G.IsMisereNPosition hwf 0 := by
  dsimp only
  simp only [deterrence_periodicity_rung_mod (m := 1) (N := 12) (by decide),
    deterrence_periodicity_rung_isMisereNPosition_iff (m := 1) (N := 12) (by decide)]
  decide

/-- At `m = 1, N = 12`, the status-quo rung `0` is a misère N-position. -/
theorem example_m1_statusQuo_isMisereNPosition :
    (singleTheaterRungGame 1 12).IsMisereNPosition singleTheaterRungGame_wellFounded_flip 0 := by
  rw [statusQuo_isMisereNPosition_iff (by decide)]
  decide

/-- **Worked Example (`m = 2, N = 10`, Europe theater).** Rung `n : Fin 11` is a misère P-position
in `singleTheaterRungGame 2 10` if and only if `(10 - n.1) % 3 = 1`. -/
theorem example_m2_isMiserePPosition_iff (n : Fin 11) :
    (singleTheaterRungGame 2 10).IsMiserePPosition singleTheaterRungGame_wellFounded_flip n ↔
      (10 - n.1) % 3 = 1 :=
  deterrence_periodicity_rung_mod (by decide) n

/-- Explicit rung set for `m = 2, N = 10`: `n : Fin 11` is a misère P-position if and only if
`n.1 ∈ ({9, 6, 3, 0} : Set ℕ)`. -/
theorem example_m2_isMiserePPosition_iff_mem (n : Fin 11) :
    (singleTheaterRungGame 2 10).IsMiserePPosition singleTheaterRungGame_wellFounded_flip n ↔
      n.1 ∈ ({9, 6, 3, 0} : Set ℕ) := by
  rw [example_m2_isMiserePPosition_iff n]
  have hn : n.1 < 11 := n.2
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

/-- Full 11-rung misère classification table (`n = 0..10`) for `m = 2, N = 10`. -/
theorem example_m2_table :
    let G := singleTheaterRungGame 2 10
    let hwf := singleTheaterRungGame_wellFounded_flip (m := 2) (N := 10)
    G.IsMisereNPosition hwf 10 ∧ G.IsMiserePPosition hwf 9 ∧
      G.IsMisereNPosition hwf 8 ∧ G.IsMisereNPosition hwf 7 ∧
      G.IsMiserePPosition hwf 6 ∧ G.IsMisereNPosition hwf 5 ∧
      G.IsMisereNPosition hwf 4 ∧ G.IsMiserePPosition hwf 3 ∧
      G.IsMisereNPosition hwf 2 ∧ G.IsMisereNPosition hwf 1 ∧
      G.IsMiserePPosition hwf 0 := by
  dsimp only
  simp only [deterrence_periodicity_rung_mod (m := 2) (N := 10) (by decide),
    deterrence_periodicity_rung_isMisereNPosition_iff (m := 2) (N := 10) (by decide)]
  decide

/-- At `m = 2, N = 10`, the status-quo rung `0` is a misère P-position. -/
theorem example_m2_statusQuo_isMiserePPosition :
    (singleTheaterRungGame 2 10).IsMiserePPosition singleTheaterRungGame_wellFounded_flip 0 := by
  rw [statusQuo_isMiserePPosition_iff_mod (by decide)]

/-- **Worked Example (`m = 3, N = 12`).** Rung `n : Fin 13` is a misère P-position in
`singleTheaterRungGame 3 12` if and only if `(12 - n.1) % 4 = 1`. -/
theorem example_m3_isMiserePPosition_iff (n : Fin 13) :
    (singleTheaterRungGame 3 12).IsMiserePPosition singleTheaterRungGame_wellFounded_flip n ↔
      (12 - n.1) % 4 = 1 :=
  deterrence_periodicity_rung_mod (by decide) n

/-- Explicit rung set for `m = 3, N = 12`: `n : Fin 13` is a misère P-position if and only if
`n.1 ∈ ({11, 7, 3} : Set ℕ)`. -/
theorem example_m3_isMiserePPosition_iff_mem (n : Fin 13) :
    (singleTheaterRungGame 3 12).IsMiserePPosition singleTheaterRungGame_wellFounded_flip n ↔
      n.1 ∈ ({11, 7, 3} : Set ℕ) := by
  rw [example_m3_isMiserePPosition_iff n]
  have hn : n.1 < 13 := n.2
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

/-- Full 13-rung misère classification table (`n = 0..12`) for `m = 3, N = 12`. -/
theorem example_m3_table :
    let G := singleTheaterRungGame 3 12
    let hwf := singleTheaterRungGame_wellFounded_flip (m := 3) (N := 12)
    G.IsMisereNPosition hwf 12 ∧ G.IsMiserePPosition hwf 11 ∧
      G.IsMisereNPosition hwf 10 ∧ G.IsMisereNPosition hwf 9 ∧
      G.IsMisereNPosition hwf 8 ∧ G.IsMiserePPosition hwf 7 ∧
      G.IsMisereNPosition hwf 6 ∧ G.IsMisereNPosition hwf 5 ∧
      G.IsMisereNPosition hwf 4 ∧ G.IsMiserePPosition hwf 3 ∧
      G.IsMisereNPosition hwf 2 ∧ G.IsMisereNPosition hwf 1 ∧
      G.IsMisereNPosition hwf 0 := by
  dsimp only
  simp only [deterrence_periodicity_rung_mod (m := 3) (N := 12) (by decide),
    deterrence_periodicity_rung_isMisereNPosition_iff (m := 3) (N := 12) (by decide)]
  decide

/-- At `m = 3, N = 12`, the status-quo rung `0` is a misère N-position. -/
theorem example_m3_statusQuo_isMisereNPosition :
    (singleTheaterRungGame 3 12).IsMisereNPosition singleTheaterRungGame_wellFounded_flip 0 := by
  rw [statusQuo_isMisereNPosition_iff (by decide)]
  decide

end WorkedExamples

/-! ### 4. Non-Contiguous Escalation Sets and Guy–Smith Ultimate Periodicity -/

section NonContiguousAndGuySmith

/-- **Flexible-Response Normal-Play Grundy Sequence (`S = {1, 3}`).** Every heap size `r : ℕ` in
`Digraph.subtractionGame {1, 3}` has normal-play Grundy value `r % 2`. -/
@[simp, grind =]
theorem flexibleResponse_grundy (r : ℕ) :
    (Digraph.subtractionGame ({1, 3} : Set ℕ)).grundy Digraph.subtractionGame_wellFounded_flip
        Digraph.subtractionGame_isOutLocallyFinite r =
      r % 2 := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    refine Digraph.grundy_eq_iff.mpr ⟨fun r' hadj ↦ ?_, fun b hb ↦ ?_⟩
    · have hlt : r' < r := Digraph.subtractionGame_lt_of_adj hadj
      rw [ih r' hlt]
      obtain ⟨d, hd, _, hdr, rfl⟩ := Digraph.subtractionGame_adj_iff.mp hadj
      rcases (by simpa using hd : d = 1 ∨ d = 3) with rfl | rfl <;> omega
    · have hodd : r % 2 = 1 := by omega
      have hb0 : b = 0 := by omega
      have hr1 : 1 ≤ r := by omega
      subst hb0
      have hadj : (Digraph.subtractionGame ({1, 3} : Set ℕ)).Adj r (r - 1) :=
        Digraph.subtractionGame_adj_iff.mpr ⟨1, by simp, le_rfl, hr1, rfl⟩
      refine ⟨r - 1, hadj, ?_⟩
      rw [ih (r - 1) (by omega)]
      omega

/-- **Flexible-Response Normal-Play P-Positions (`S = {1, 3}`).** A heap size `r : ℕ` is a
normal-play P-position in `Digraph.subtractionGame {1, 3}` if and only if `r % 2 = 0`. -/
theorem flexibleResponse_isPPosition_iff (r : ℕ) :
    (Digraph.subtractionGame ({1, 3} : Set ℕ)).IsPPosition
        Digraph.subtractionGame_wellFounded_flip r ↔
      r % 2 = 0 := by
  rw [← Digraph.grundy_eq_zero_iff_isPPosition (hfin := Digraph.subtractionGame_isOutLocallyFinite),
    flexibleResponse_grundy]

/-- **Flexible-Response Misère P-Positions (`S = {1, 3}`).** A heap size `r : ℕ` is a misère
P-position in `Digraph.subtractionGame {1, 3}` if and only if `r % 2 = 1`. -/
theorem flexibleResponse_isMiserePPosition_iff (r : ℕ) :
    (Digraph.subtractionGame ({1, 3} : Set ℕ)).IsMiserePPosition
        Digraph.subtractionGame_wellFounded_flip r ↔
      r % 2 = 1 := by
  refine Digraph.isMiserePPosition_iff_of_kernel Digraph.subtractionGame_wellFounded_flip
    (K := fun u : ℕ ↦ u % 2 = 1) ?_ ?_ ?_ r
  · intro s hs hmod
    have hlt := (Digraph.subtractionGame_isSink_iff.mp hs) 1 (by simp) le_rfl
    omega
  · intro s t hs hst
    obtain ⟨d, hd, _, hds, rfl⟩ := Digraph.subtractionGame_adj_iff.mp hst
    rcases (by simpa using hd : d = 1 ∨ d = 3) with rfl | rfl <;> omega
  · intro s hns hne
    have hspos : 1 ≤ s := by
      by_contra h0
      have hs0 : s = 0 := by omega
      subst hs0
      exact hns Digraph.subtractionGame_isSink_zero
    exact ⟨s - 1, Digraph.subtractionGame_adj_iff.mpr ⟨1, by simp, le_rfl, hspos, rfl⟩, by omega⟩

/-- Bounded horizon Grundy value for the flexible-response game `S = {1, 3}`. -/
theorem flexibleResponse_bounded_grundy (N : ℕ) (r : Fin (N + 1)) :
    (Digraph.boundedSubtractionGame ({1, 3} : Set ℕ) N).grundy
        Digraph.boundedSubtractionGame_wellFounded_flip
        Digraph.boundedSubtractionGame_isOutLocallyFinite r =
      r.1 % 2 := by
  rw [Digraph.boundedSubtractionGame_grundy_eq, flexibleResponse_grundy]

/-- Bounded horizon misère P-positions for the flexible-response game `S = {1, 3}`. -/
theorem flexibleResponse_bounded_isMiserePPosition_iff (N : ℕ) (r : Fin (N + 1)) :
    (Digraph.boundedSubtractionGame ({1, 3} : Set ℕ) N).IsMiserePPosition
        Digraph.boundedSubtractionGame_wellFounded_flip r ↔
      r.1 % 2 = 1 := by
  rw [Digraph.boundedSubtractionGame_isMiserePPosition_iff, flexibleResponse_isMiserePPosition_iff]

/-- **Non-Single-Congruence Witness (`S = {1, 4}`).** The misère P-positions of the non-contiguous
subtraction game `Digraph.subtractionGame {1, 4}` (which occur at `r % 5 = 1` or `r % 5 = 3`)
cannot be described by any single congruence class `r ≡ a [MOD d]` (`d ≥ 1`). -/
theorem subtractionGame_pair_one_four_not_single_congruence :
    ¬ ∃ d ≥ 1, ∃ a : ℕ, ∀ r : ℕ,
      (Digraph.subtractionGame ({1, 4} : Set ℕ)).IsMiserePPosition
          Digraph.subtractionGame_wellFounded_flip r ↔
        r ≡ a [MOD d] := by
  rintro ⟨d, -, a, h⟩
  have h1 : 1 ≡ a [MOD d] :=
    (h 1).mp ((Digraph.subtractionGame_pair_one_four_isMiserePPosition_iff 1).mpr (by decide))
  have h3 : 3 ≡ a [MOD d] :=
    (h 3).mp ((Digraph.subtractionGame_pair_one_four_isMiserePPosition_iff 3).mpr (by decide))
  have h5 : 5 ≡ a [MOD d] := ((h3.trans h1.symm).add_right 2).trans h3
  have h5_loss := (Digraph.subtractionGame_pair_one_four_isMiserePPosition_iff 5).mp ((h 5).mpr h5)
  revert h5_loss
  decide

/-- **Guy–Smith Normal-Play Ultimate Periodicity.** For every finite escalation step set
`S : Finset ℕ`, the normal-play Grundy sequence of `Digraph.subtractionGame (S : Set ℕ)` is
ultimately periodic with a positive period `p ≥ 1`. -/
theorem escalationFinset_grundy_ultimatelyPeriodic (S : Finset ℕ) :
    ∃ n₀ p : ℕ, 1 ≤ p ∧ ∀ r ≥ n₀,
      (Digraph.subtractionGame (S : Set ℕ)).grundy Digraph.subtractionGame_wellFounded_flip
          Digraph.subtractionGame_isOutLocallyFinite (r + p) =
        (Digraph.subtractionGame (S : Set ℕ)).grundy Digraph.subtractionGame_wellFounded_flip
          Digraph.subtractionGame_isOutLocallyFinite r :=
  Digraph.exists_grundy_periodic_subtractionGame_finset S

/-- **Guy–Smith Misère-Play Ultimate Periodicity.** For every finite escalation step set
`S : Finset ℕ`, the misère P-position predicate of `Digraph.subtractionGame (S : Set ℕ)` is
ultimately periodic with a positive period `q ≥ 1`. -/
theorem escalationFinset_isMiserePPosition_ultimatelyPeriodic (S : Finset ℕ) :
    ∃ m₀ q : ℕ, 1 ≤ q ∧ ∀ r ≥ m₀,
      ((Digraph.subtractionGame (S : Set ℕ)).IsMiserePPosition
          Digraph.subtractionGame_wellFounded_flip (r + q) ↔
        (Digraph.subtractionGame (S : Set ℕ)).IsMiserePPosition
          Digraph.subtractionGame_wellFounded_flip r) :=
  Digraph.exists_isMiserePPosition_periodic_subtractionGame_finset S

/-- **Simultaneous Guy–Smith Ultimate Periodicity.** For every finite escalation step set
`S : Finset ℕ`, there exist a threshold `N₀ : ℕ` and a common positive period `P ≥ 1` simultaneously
governing both the normal-play Grundy sequence and the misère P-position predicate of
`Digraph.subtractionGame (S : Set ℕ)`. -/
theorem escalationFinset_grundy_and_misere_ultimatelyPeriodic (S : Finset ℕ) :
    ∃ N₀ P : ℕ, 1 ≤ P ∧
      (∀ r ≥ N₀,
        (Digraph.subtractionGame (S : Set ℕ)).grundy Digraph.subtractionGame_wellFounded_flip
            Digraph.subtractionGame_isOutLocallyFinite (r + P) =
          (Digraph.subtractionGame (S : Set ℕ)).grundy Digraph.subtractionGame_wellFounded_flip
            Digraph.subtractionGame_isOutLocallyFinite r) ∧
      (∀ r ≥ N₀,
        ((Digraph.subtractionGame (S : Set ℕ)).IsMiserePPosition
            Digraph.subtractionGame_wellFounded_flip (r + P) ↔
          (Digraph.subtractionGame (S : Set ℕ)).IsMiserePPosition
            Digraph.subtractionGame_wellFounded_flip r)) :=
  Digraph.exists_grundy_and_isMiserePPosition_periodic_subtractionGame_of_bdd (M := S.sup id)
    fun _ hdS _ ↦ Finset.le_sup (f := id) (Finset.mem_coe.mp hdS)

end NonContiguousAndGuySmith

end Papers.arxiv_2606_29015
