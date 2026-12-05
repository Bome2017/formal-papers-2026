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

public import PaperLib.Combinatorics.ImpartialGame.SubtractionExt
public import Mathlib.Algebra.PresentedMonoid.Basic
public import Mathlib.Data.Fin.Rev

/-!
# Nuclear Escalation Ladder Games, Firebreaks, Misère Presentation, and Extensions

This module defines the combinatorial game models and algebraic/partizan/loopy extensions from
Arnav Garg, *"Impartial Combinatorial Games and the Nuclear Escalation Ladder"* (`arXiv:2606.29015`,
formalized from `escalation.tex`), built under standard Lean axioms
on top of `PaperLib.Combinatorics.ImpartialGame.Subtraction`, `Mathlib.Algebra.PresentedMonoid`,
and `PaperLib.SetTheory.Game.Impartial`:

1. **Ladder reindexing**:
   - The involutive rung/distance correspondence `distanceOfRung` and `rungDistanceEquiv` on
     `Fin (N + 1)` exchanging rung `n` and distance `r = N - n`, and the contiguous escalation step
     set `escalationSet m = Set.Icc 1 m`.
2. **Single-theater escalation game and terminal misère labelling**:
   - Bounded distance-indexed game `singleTheaterGame m N`, upward rung-indexed game
     `singleTheaterRungGame m N`, explicit reindexing isomorphism `singleTheaterRungIso m N`,
     unbounded subtraction game `singleTheaterSubtractionGame m`, exact normal/misère/Grundy
     agreement between bounded and unbounded versions, and the terminal misère recursion theorems.
3. **Multi-theater escalation games and firebreaks**:
   - Bounded and unbounded $k$-theater disjunctive sums `multiTheaterGame m N` and
     `multiTheaterSubtractionGame m`, exact agreement on Grundy values, P-positions, and misère
     P-positions, state-dependent firebreak games `firebreakGame m N r_f S_f` with Grundy
     additivity in multi-theater sums, and a concrete stability-flip witness at
     `m = 2, N = 4, r_f = 3, S_f = {1}`.
4. **Presentation for the $m = 2$ misère quotient and Section 7
   extensions**:
   - Commutative monoid presentation `MisereTwoPresented` on generators `genA, genB` subject to
     `a^2 = 1`, `b^3 = b`, and `ab = ba`.
   - Partizan asymmetric subtraction pre-games `partizanSubtractionPGame S_L S_R r` (with concrete
     non-impartiality and Conway value witnesses, noting that for `S_L = {1, 2}`, `S_R = {1}`,
     `r = 2` the position is Conway-equivalent to `{0 | *}`, strictly between `0` and `1`), and
     the loopy de-escalation digraph `deescalationDigraph m_up m_down N` with its `0 → 1 → 0`
     cycle witnessing failure of acyclicity and reverse well-foundedness.

## Main declarations

- `distanceOfRung`, `rungDistanceEquiv`, `escalationSet`
- `singleTheaterGame`, `singleTheaterRungGame`, `singleTheaterRungIso`,
  `singleTheaterSubtractionGame`, `singleTheaterGame_zero_isMisereNPosition`,
  `singleTheaterSubtractionGame_zero_isMisereNPosition`
- `multiTheaterGame`, `multiTheaterSubtractionGame`, `firebreakStepRule`, `firebreakGame`,
  `firebreak_stability_flip_witness`
- `misereTwoRel`, `MisereTwoPresented`, `genA`, `genB`, `instCommMonoidMisereTwoPresented`,
  `partizanSubtractionPGame`, `deescalationDigraph`

## Source correspondence

- `escalation.tex`:
  - : `distanceOfRung`, `rungDistanceEquiv`, `escalationSet`.
  - : `singleTheaterGame`, `singleTheaterRungGame`, `singleTheaterRungIso`,
    `singleTheaterSubtractionGame`.
  - : `singleTheaterGame_zero_isMisereNPosition`,
    `singleTheaterGame_isMiserePPosition_iff_of_ne_zero`,
    `singleTheaterGame_isMisereNPosition_iff_zero_or_exists`,
    `singleTheaterSubtractionGame_zero_isMisereNPosition`,
    `singleTheaterSubtractionGame_isMiserePPosition_iff_of_ne_zero`,
    `singleTheaterSubtractionGame_isMisereNPosition_iff_zero_or_exists`.
  - : `multiTheaterGame`, `multiTheaterSubtractionGame`, `firebreakStepRule`,
    `firebreakGame`, `firebreak_stability_flip_witness`.
  - : `misereTwoRel`, `MisereTwoPresented`, `genA`, `genB`, `genA_sq`,
    `genB_cube`, `genA_comm_genB`, `instCommMonoidMisereTwoPresented`.
  - : `partizanSubtractionPGame`, `deescalationDigraph`.

## Formalization Notes

None.
-/

@[expose] public section

open Function Relation Set

namespace Papers.arxiv_2606_29015

/-! ### 1. Ladder Reindexing and Escalation Step Set -/

section Reindexing

/-- Reindex a ladder rung `n : Fin (N + 1)` by its distance `N - n` to the threshold `N`. -/
def distanceOfRung {N : ℕ} (n : Fin (N + 1)) : Fin (N + 1) := n.rev

/-- Definitional unfolding of `distanceOfRung`. -/
lemma distanceOfRung_def {N : ℕ} (n : Fin (N + 1)) : distanceOfRung n = n.rev := rfl

/-- Underlying natural-number distance `(distanceOfRung n).1 = N - n.1`. -/
@[simp, grind =]
theorem distanceOfRung_val {N : ℕ} (n : Fin (N + 1)) : (distanceOfRung n).1 = N - n.1 := by
  rw [distanceOfRung_def, Fin.val_rev]
  omega

/-- The status-quo rung `0` corresponds to maximal distance `Fin.last N`. -/
@[simp, grind =]
theorem distanceOfRung_zero (N : ℕ) : distanceOfRung (0 : Fin (N + 1)) = Fin.last N :=
  Fin.rev_zero N

/-- The threshold rung `Fin.last N` corresponds to distance `0`. -/
@[simp, grind =]
theorem distanceOfRung_last (N : ℕ) : distanceOfRung (Fin.last N) = 0 :=
  Fin.rev_last N

/-- Reindexing between rungs and distances is involutive. -/
@[simp, grind =]
theorem distanceOfRung_distanceOfRung {N : ℕ} (n : Fin (N + 1)) :
    distanceOfRung (distanceOfRung n) = n :=
  Fin.rev_rev n

/-- `distanceOfRung` is an involution on `Fin (N + 1)`. -/
theorem distanceOfRung_involutive (N : ℕ) :
    Involutive (distanceOfRung : Fin (N + 1) → Fin (N + 1)) :=
  distanceOfRung_distanceOfRung

/-- The involutive bijection `Fin (N + 1) ≃ Fin (N + 1)` exchanging rungs and threshold distances.
-/
def rungDistanceEquiv (N : ℕ) : Fin (N + 1) ≃ Fin (N + 1) := Fin.revPerm

/-- Definitional unfolding of `rungDistanceEquiv`. -/
lemma rungDistanceEquiv_def (N : ℕ) : rungDistanceEquiv N = Fin.revPerm := rfl

/-- Application of `rungDistanceEquiv` evaluates to `distanceOfRung`. -/
@[simp, grind =]
theorem rungDistanceEquiv_apply {N : ℕ} (n : Fin (N + 1)) :
    rungDistanceEquiv N n = distanceOfRung n := rfl

/-- `rungDistanceEquiv` is self-inverse. -/
@[simp, grind =]
theorem rungDistanceEquiv_symm (N : ℕ) : (rungDistanceEquiv N).symm = rungDistanceEquiv N := rfl

/-- The contiguous escalation step set `{1, ..., m}` of granularity `m`. -/
def escalationSet (m : ℕ) : Set ℕ := Set.Icc 1 m

/-- Definitional unfolding of `escalationSet`. -/
lemma escalationSet_def (m : ℕ) : escalationSet m = Set.Icc 1 m := rfl

/-- Membership characterization for `escalationSet m`. -/
@[simp, grind =]
theorem mem_escalationSet_iff (m d : ℕ) : d ∈ escalationSet m ↔ 1 ≤ d ∧ d ≤ m := Set.mem_Icc

/-- Zero is never an admissible escalation step. -/
theorem zero_notMem_escalationSet (m : ℕ) : 0 ∉ escalationSet m := by
  simp

end Reindexing

/-! ### 2. Single-Theater Escalation Game, Rung Isomorphism, and Misère Terminal Labelling -/

section SingleTheater

/-- The bounded single-theater escalation game on `{0, ..., N}` indexed by distance `r` to the
threshold, permitting moves `r ↦ r - d` for `d ∈ {1, ..., m}` with `d ≤ r`. -/
def singleTheaterGame (m N : ℕ) : Digraph (Fin (N + 1)) :=
  Digraph.boundedSubtractionGame (escalationSet m) N

/-- Definitional unfolding of `singleTheaterGame`. -/
lemma singleTheaterGame_def (m N : ℕ) :
    singleTheaterGame m N = Digraph.boundedSubtractionGame (escalationSet m) N := rfl

/-- Adjacency characterization in `singleTheaterGame m N`. -/
@[simp, grind =]
theorem singleTheaterGame_adj_iff {m N : ℕ} {r r' : Fin (N + 1)} :
    (singleTheaterGame m N).Adj r r' ↔
      ∃ d, 1 ≤ d ∧ d ≤ m ∧ d ≤ r.1 ∧ r'.1 = r.1 - d := by
  rw [singleTheaterGame_def, Digraph.boundedSubtractionGame_adj_iff]
  simp only [mem_escalationSet_iff]
  exact ⟨fun ⟨d, ⟨h1, hm⟩, _, hr, heq⟩ ↦ ⟨d, h1, hm, hr, heq⟩,
    fun ⟨d, h1, hm, hr, heq⟩ ↦ ⟨d, ⟨h1, hm⟩, h1, hr, heq⟩⟩

/-- Set-membership form of adjacency in `singleTheaterGame m N`. -/
theorem singleTheaterGame_adj_iff_mem {m N : ℕ} {r r' : Fin (N + 1)} :
    (singleTheaterGame m N).Adj r r' ↔
      ∃ d ∈ escalationSet m, d ≤ r.1 ∧ r'.1 = r.1 - d := by
  simp only [singleTheaterGame_adj_iff, mem_escalationSet_iff]
  exact ⟨fun ⟨d, h1, hm, hr, heq⟩ ↦ ⟨d, ⟨h1, hm⟩, hr, heq⟩,
    fun ⟨d, ⟨h1, hm⟩, hr, heq⟩ ↦ ⟨d, h1, hm, hr, heq⟩⟩

/-- Every legal move in `singleTheaterGame m N` strictly decreases the distance to threshold. -/
theorem singleTheaterGame_lt_of_adj {m N : ℕ} {r r' : Fin (N + 1)}
    (h : (singleTheaterGame m N).Adj r r') : r' < r :=
  Digraph.boundedSubtractionGame_lt_of_adj h

/-- Reverse-move well-foundedness of `singleTheaterGame m N`. -/
theorem singleTheaterGame_wellFounded_flip {m N : ℕ} :
    WellFounded (flip (singleTheaterGame m N).Adj) :=
  Digraph.boundedSubtractionGame_wellFounded_flip

/-- Out-local finiteness of `singleTheaterGame m N`. -/
theorem singleTheaterGame_isOutLocallyFinite {m N : ℕ} :
    (singleTheaterGame m N).IsOutLocallyFinite :=
  Digraph.boundedSubtractionGame_isOutLocallyFinite

/-- The nuclear threshold `0` is a sink in `singleTheaterGame m N`. -/
@[simp]
theorem singleTheaterGame_isSink_zero {m N : ℕ} : (singleTheaterGame m N).IsSink 0 :=
  Digraph.boundedSubtractionGame_isSink_zero

/-- For `1 ≤ m`, `0` is the unique sink of `singleTheaterGame m N`. -/
theorem singleTheaterGame_isSink_iff {m N : ℕ} (hm : 1 ≤ m) {r : Fin (N + 1)} :
    (singleTheaterGame m N).IsSink r ↔ r = 0 := by
  refine ⟨fun h ↦ Fin.ext ?_, fun hr ↦ hr ▸ singleTheaterGame_isSink_zero⟩
  rw [singleTheaterGame_def, Digraph.boundedSubtractionGame_isSink_iff] at h
  have hlt := h 1 ((mem_escalationSet_iff m 1).mpr ⟨le_rfl, hm⟩) le_rfl
  rw [Fin.val_zero]
  omega

/-- The upward rung-indexed single-theater game on `{0, ..., N}`, where `n` escalates to `n'` iff
`n'.1 = n.1 + d` for some `d ∈ {1, ..., m}`. -/
def singleTheaterRungGame (m N : ℕ) : Digraph (Fin (N + 1)) where
  Adj n n' := ∃ d ∈ escalationSet m, n'.1 = n.1 + d

/-- Definitional unfolding of `singleTheaterRungGame`. -/
lemma singleTheaterRungGame_def (m N : ℕ) :
    singleTheaterRungGame m N = ⟨fun n n' ↦ ∃ d ∈ escalationSet m, n'.1 = n.1 + d⟩ := rfl

/-- Adjacency characterization in `singleTheaterRungGame m N`. -/
@[simp, grind =]
theorem singleTheaterRungGame_adj_iff {m N : ℕ} {n n' : Fin (N + 1)} :
    (singleTheaterRungGame m N).Adj n n' ↔ ∃ d, 1 ≤ d ∧ d ≤ m ∧ n'.1 = n.1 + d := by
  change (∃ d ∈ escalationSet m, n'.1 = n.1 + d) ↔ _
  simp only [mem_escalationSet_iff]
  exact ⟨fun ⟨d, ⟨h1, hm⟩, heq⟩ ↦ ⟨d, h1, hm, heq⟩,
    fun ⟨d, h1, hm, heq⟩ ↦ ⟨d, ⟨h1, hm⟩, heq⟩⟩

/-- Set-membership form of adjacency in `singleTheaterRungGame m N`. -/
theorem singleTheaterRungGame_adj_iff_mem {m N : ℕ} {n n' : Fin (N + 1)} :
    (singleTheaterRungGame m N).Adj n n' ↔ ∃ d ∈ escalationSet m, n'.1 = n.1 + d := .rfl

/-- Explicit digraph isomorphism induced by `rungDistanceEquiv N` (`n ↦ N - n`) identifying the
upward rung-indexed escalation game with the distance-indexed subtraction game. -/
def singleTheaterRungIso (m N : ℕ) :
    (singleTheaterRungGame m N).Iso (singleTheaterGame m N) where
  toEquiv := rungDistanceEquiv N
  map_rel_iff' := by
    intro n n'
    simp only [rungDistanceEquiv_apply, distanceOfRung_val, singleTheaterGame_adj_iff,
      singleTheaterRungGame_adj_iff]
    refine exists_congr fun d ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
    have hn : n.1 ≤ N := Nat.le_of_lt_succ n.2
    have hn' : n'.1 ≤ N := Nat.le_of_lt_succ n'.2
    omega

/-- Forward evaluation of `singleTheaterRungIso`. -/
@[simp, grind =]
theorem singleTheaterRungIso_apply (m N : ℕ) (n : Fin (N + 1)) :
    singleTheaterRungIso m N n = distanceOfRung n := rfl

/-- Inverse evaluation of `singleTheaterRungIso`. -/
@[simp, grind =]
theorem singleTheaterRungIso_symm_apply (m N : ℕ) (r : Fin (N + 1)) :
    (singleTheaterRungIso m N).symm r = distanceOfRung r := rfl

/-- Reverse-move well-foundedness of `singleTheaterRungGame m N`. -/
theorem singleTheaterRungGame_wellFounded_flip {m N : ℕ} :
    WellFounded (flip (singleTheaterRungGame m N).Adj) :=
  Digraph.Iso.wellFounded_flip (singleTheaterRungIso m N).symm singleTheaterGame_wellFounded_flip

/-- Out-local finiteness of `singleTheaterRungGame m N`. -/
theorem singleTheaterRungGame_isOutLocallyFinite {m N : ℕ} :
    (singleTheaterRungGame m N).IsOutLocallyFinite :=
  (Digraph.Iso.isOutLocallyFinite_iff (singleTheaterRungIso m N)).mpr
    singleTheaterGame_isOutLocallyFinite

/-- The threshold rung `Fin.last N` is a sink in `singleTheaterRungGame m N`. -/
@[simp]
theorem singleTheaterRungGame_isSink_last {m N : ℕ} :
    (singleTheaterRungGame m N).IsSink (Fin.last N) := by
  rw [← distanceOfRung_zero N, ← singleTheaterRungIso_symm_apply m N 0]
  exact (Digraph.Iso.isSink_iff (singleTheaterRungIso m N).symm).mpr singleTheaterGame_isSink_zero

/-- For `1 ≤ m`, `Fin.last N` is the unique sink of `singleTheaterRungGame m N`. -/
theorem singleTheaterRungGame_isSink_iff {m N : ℕ} (hm : 1 ≤ m) {n : Fin (N + 1)} :
    (singleTheaterRungGame m N).IsSink n ↔ n = Fin.last N := by
  rw [← Digraph.Iso.isSink_iff (singleTheaterRungIso m N), singleTheaterRungIso_apply,
    singleTheaterGame_isSink_iff hm]
  exact ⟨fun h ↦ by simpa using congrArg distanceOfRung h, fun h ↦ by simp [h]⟩

/-- Grundy values transfer along `singleTheaterRungIso`. -/
theorem singleTheaterRungGame_grundy_eq {m N : ℕ} (n : Fin (N + 1)) :
    (singleTheaterRungGame m N).grundy singleTheaterRungGame_wellFounded_flip
        singleTheaterRungGame_isOutLocallyFinite n =
      (singleTheaterGame m N).grundy singleTheaterGame_wellFounded_flip
        singleTheaterGame_isOutLocallyFinite (distanceOfRung n) :=
  (Digraph.Iso.grundy_eq (singleTheaterRungIso m N) singleTheaterRungGame_wellFounded_flip
    singleTheaterRungGame_isOutLocallyFinite singleTheaterGame_wellFounded_flip
    singleTheaterGame_isOutLocallyFinite n).symm

/-- Normal-play P-positions transfer across `singleTheaterRungIso`. -/
theorem singleTheaterRungGame_isPPosition_iff {m N : ℕ} (n : Fin (N + 1)) :
    (singleTheaterRungGame m N).IsPPosition singleTheaterRungGame_wellFounded_flip n ↔
      (singleTheaterGame m N).IsPPosition singleTheaterGame_wellFounded_flip
        (distanceOfRung n) :=
  (Digraph.Iso.isPPosition_iff (singleTheaterRungIso m N) singleTheaterRungGame_wellFounded_flip
    singleTheaterGame_wellFounded_flip n).symm

/-- Normal-play N-positions transfer across `singleTheaterRungIso`. -/
theorem singleTheaterRungGame_isNPosition_iff {m N : ℕ} (n : Fin (N + 1)) :
    (singleTheaterRungGame m N).IsNPosition singleTheaterRungGame_wellFounded_flip n ↔
      (singleTheaterGame m N).IsNPosition singleTheaterGame_wellFounded_flip
        (distanceOfRung n) :=
  (Digraph.Iso.isNPosition_iff (singleTheaterRungIso m N) singleTheaterRungGame_wellFounded_flip
    singleTheaterGame_wellFounded_flip n).symm

/-- Misère P-positions transfer across `singleTheaterRungIso`. -/
theorem singleTheaterRungGame_isMiserePPosition_iff {m N : ℕ} (n : Fin (N + 1)) :
    (singleTheaterRungGame m N).IsMiserePPosition singleTheaterRungGame_wellFounded_flip n ↔
      (singleTheaterGame m N).IsMiserePPosition singleTheaterGame_wellFounded_flip
        (distanceOfRung n) :=
  (Digraph.Iso.isMiserePPosition_iff (singleTheaterRungIso m N)
    singleTheaterRungGame_wellFounded_flip singleTheaterGame_wellFounded_flip n).symm

/-- Misère N-positions transfer across `singleTheaterRungIso`. -/
theorem singleTheaterRungGame_isMisereNPosition_iff {m N : ℕ} (n : Fin (N + 1)) :
    (singleTheaterRungGame m N).IsMisereNPosition singleTheaterRungGame_wellFounded_flip n ↔
      (singleTheaterGame m N).IsMisereNPosition singleTheaterGame_wellFounded_flip
        (distanceOfRung n) :=
  (Digraph.Iso.isMisereNPosition_iff (singleTheaterRungIso m N)
    singleTheaterRungGame_wellFounded_flip singleTheaterGame_wellFounded_flip n).symm

/-- The unbounded single-theater subtraction game on `ℕ` with escalation step set `{1, ..., m}`.
-/
def singleTheaterSubtractionGame (m : ℕ) : Digraph ℕ :=
  Digraph.subtractionGame (escalationSet m)

/-- Definitional unfolding of `singleTheaterSubtractionGame`. -/
lemma singleTheaterSubtractionGame_def (m : ℕ) :
    singleTheaterSubtractionGame m = Digraph.subtractionGame (escalationSet m) := rfl

/-- Adjacency characterization in `singleTheaterSubtractionGame m`. -/
@[simp, grind =]
theorem singleTheaterSubtractionGame_adj_iff {m r r' : ℕ} :
    (singleTheaterSubtractionGame m).Adj r r' ↔
      ∃ d, 1 ≤ d ∧ d ≤ m ∧ d ≤ r ∧ r' = r - d := by
  rw [singleTheaterSubtractionGame_def, Digraph.subtractionGame_adj_iff]
  simp only [mem_escalationSet_iff]
  exact ⟨fun ⟨d, ⟨h1, hm⟩, _, hr, heq⟩ ↦ ⟨d, h1, hm, hr, heq⟩,
    fun ⟨d, h1, hm, hr, heq⟩ ↦ ⟨d, ⟨h1, hm⟩, h1, hr, heq⟩⟩

/-- Set-membership form of adjacency in `singleTheaterSubtractionGame m`. -/
theorem singleTheaterSubtractionGame_adj_iff_mem {m r r' : ℕ} :
    (singleTheaterSubtractionGame m).Adj r r' ↔
      ∃ d ∈ escalationSet m, d ≤ r ∧ r' = r - d := by
  simp only [singleTheaterSubtractionGame_adj_iff, mem_escalationSet_iff]
  exact ⟨fun ⟨d, h1, hm, hr, heq⟩ ↦ ⟨d, ⟨h1, hm⟩, hr, heq⟩,
    fun ⟨d, ⟨h1, hm⟩, hr, heq⟩ ↦ ⟨d, h1, hm, hr, heq⟩⟩

/-- Every legal move in `singleTheaterSubtractionGame m` strictly decreases the state. -/
theorem singleTheaterSubtractionGame_lt_of_adj {m r r' : ℕ}
    (h : (singleTheaterSubtractionGame m).Adj r r') : r' < r :=
  Digraph.subtractionGame_lt_of_adj h

/-- Reverse-move well-foundedness of `singleTheaterSubtractionGame m`. -/
theorem singleTheaterSubtractionGame_wellFounded_flip {m : ℕ} :
    WellFounded (flip (singleTheaterSubtractionGame m).Adj) :=
  Digraph.subtractionGame_wellFounded_flip

/-- Out-local finiteness of `singleTheaterSubtractionGame m`. -/
theorem singleTheaterSubtractionGame_isOutLocallyFinite {m : ℕ} :
    (singleTheaterSubtractionGame m).IsOutLocallyFinite :=
  Digraph.subtractionGame_isOutLocallyFinite

/-- Threshold `0` is a sink in `singleTheaterSubtractionGame m`. -/
@[simp]
theorem singleTheaterSubtractionGame_isSink_zero {m : ℕ} :
    (singleTheaterSubtractionGame m).IsSink 0 :=
  Digraph.subtractionGame_isSink_zero

/-- For `1 ≤ m`, `0` is the unique sink of `singleTheaterSubtractionGame m`. -/
theorem singleTheaterSubtractionGame_isSink_iff {m : ℕ} (hm : 1 ≤ m) {r : ℕ} :
    (singleTheaterSubtractionGame m).IsSink r ↔ r = 0 :=
  Digraph.subtractionGame_Icc_isSink_iff hm

/-- Grundy values of `singleTheaterGame m N` agree with `singleTheaterSubtractionGame m`. -/
@[simp, grind =]
theorem singleTheaterGame_grundy_eq {m N : ℕ} (r : Fin (N + 1)) :
    (singleTheaterGame m N).grundy singleTheaterGame_wellFounded_flip
        singleTheaterGame_isOutLocallyFinite r =
      (singleTheaterSubtractionGame m).grundy singleTheaterSubtractionGame_wellFounded_flip
        singleTheaterSubtractionGame_isOutLocallyFinite r.1 :=
  Digraph.boundedSubtractionGame_grundy_eq r

/-- Normal-play P-positions of `singleTheaterGame m N` agree with `singleTheaterSubtractionGame m`.
-/
@[simp, grind =]
theorem singleTheaterGame_isPPosition_iff {m N : ℕ} (r : Fin (N + 1)) :
    (singleTheaterGame m N).IsPPosition singleTheaterGame_wellFounded_flip r ↔
      (singleTheaterSubtractionGame m).IsPPosition
        singleTheaterSubtractionGame_wellFounded_flip r.1 :=
  Digraph.boundedSubtractionGame_isPPosition_iff r

/-- Normal-play N-positions of `singleTheaterGame m N` agree with `singleTheaterSubtractionGame m`.
-/
@[simp, grind =]
theorem singleTheaterGame_isNPosition_iff {m N : ℕ} (r : Fin (N + 1)) :
    (singleTheaterGame m N).IsNPosition singleTheaterGame_wellFounded_flip r ↔
      (singleTheaterSubtractionGame m).IsNPosition
        singleTheaterSubtractionGame_wellFounded_flip r.1 :=
  Digraph.boundedSubtractionGame_isNPosition_iff r

/-- Misère P-positions of `singleTheaterGame m N` agree with `singleTheaterSubtractionGame m`. -/
@[simp, grind =]
theorem singleTheaterGame_isMiserePPosition_iff {m N : ℕ} (r : Fin (N + 1)) :
    (singleTheaterGame m N).IsMiserePPosition singleTheaterGame_wellFounded_flip r ↔
      (singleTheaterSubtractionGame m).IsMiserePPosition
        singleTheaterSubtractionGame_wellFounded_flip r.1 :=
  Digraph.boundedSubtractionGame_isMiserePPosition_iff r

/-- Misère N-positions of `singleTheaterGame m N` agree with `singleTheaterSubtractionGame m`. -/
@[grind =]
theorem singleTheaterGame_isMisereNPosition_iff {m N : ℕ} (r : Fin (N + 1)) :
    (singleTheaterGame m N).IsMisereNPosition singleTheaterGame_wellFounded_flip r ↔
      (singleTheaterSubtractionGame m).IsMisereNPosition
        singleTheaterSubtractionGame_wellFounded_flip r.1 :=
  Digraph.boundedSubtractionGame_isMisereNPosition_iff r

/-- Under misère play, threshold `0` in `singleTheaterGame m N` is a misère N-position. -/
theorem singleTheaterGame_zero_isMisereNPosition (m N : ℕ) :
    (singleTheaterGame m N).IsMisereNPosition singleTheaterGame_wellFounded_flip 0 :=
  Digraph.isMisereNPosition_of_isSink singleTheaterGame_isSink_zero

/-- For non-terminal `r ≠ 0` (`1 ≤ m`) in `singleTheaterGame m N`, `r` is a misère P-position iff
every legal move leads to a misère N-position. -/
theorem singleTheaterGame_isMiserePPosition_iff_of_ne_zero {m N : ℕ} (hm : 1 ≤ m)
    {r : Fin (N + 1)} (hr : r ≠ 0) :
    (singleTheaterGame m N).IsMiserePPosition singleTheaterGame_wellFounded_flip r ↔
      ∀ r' : Fin (N + 1), (singleTheaterGame m N).Adj r r' →
        (singleTheaterGame m N).IsMisereNPosition singleTheaterGame_wellFounded_flip r' := by
  rw [Digraph.isMiserePPosition_iff_forall_isMisereNPosition]
  have hns : ¬ (singleTheaterGame m N).IsSink r := (singleTheaterGame_isSink_iff hm).not.mpr hr
  exact and_iff_right hns

/-- For `1 ≤ m`, `r` is a misère N-position in `singleTheaterGame m N` iff `r = 0` or some legal
move leads to a misère P-position. -/
theorem singleTheaterGame_isMisereNPosition_iff_zero_or_exists {m N : ℕ} (hm : 1 ≤ m)
    {r : Fin (N + 1)} :
    (singleTheaterGame m N).IsMisereNPosition singleTheaterGame_wellFounded_flip r ↔
      r = 0 ∨ ∃ r' : Fin (N + 1), (singleTheaterGame m N).Adj r r' ∧
        (singleTheaterGame m N).IsMiserePPosition singleTheaterGame_wellFounded_flip r' := by
  rw [Digraph.isMisereNPosition_iff, singleTheaterGame_isSink_iff hm]

/-- Under misère play, threshold `0` in `singleTheaterSubtractionGame m` is a misère N-position. -/
theorem singleTheaterSubtractionGame_zero_isMisereNPosition (m : ℕ) :
    (singleTheaterSubtractionGame m).IsMisereNPosition
      singleTheaterSubtractionGame_wellFounded_flip 0 :=
  Digraph.isMisereNPosition_of_isSink singleTheaterSubtractionGame_isSink_zero

/-- For non-terminal `r ≠ 0` (`1 ≤ m`) in `singleTheaterSubtractionGame m`, `r` is a misère
P-position iff every legal move leads to a misère N-position. -/
theorem singleTheaterSubtractionGame_isMiserePPosition_iff_of_ne_zero {m : ℕ} (hm : 1 ≤ m)
    {r : ℕ} (hr : r ≠ 0) :
    (singleTheaterSubtractionGame m).IsMiserePPosition
        singleTheaterSubtractionGame_wellFounded_flip r ↔
      ∀ r' : ℕ, (singleTheaterSubtractionGame m).Adj r r' →
        (singleTheaterSubtractionGame m).IsMisereNPosition
          singleTheaterSubtractionGame_wellFounded_flip r' := by
  rw [Digraph.isMiserePPosition_iff_forall_isMisereNPosition]
  have hns : ¬ (singleTheaterSubtractionGame m).IsSink r :=
    (singleTheaterSubtractionGame_isSink_iff hm).not.mpr hr
  exact and_iff_right hns

/-- For `1 ≤ m`, `r` is a misère N-position in `singleTheaterSubtractionGame m` iff `r = 0` or some
legal move leads to a misère P-position. -/
theorem singleTheaterSubtractionGame_isMisereNPosition_iff_zero_or_exists {m : ℕ} (hm : 1 ≤ m)
    {r : ℕ} :
    (singleTheaterSubtractionGame m).IsMisereNPosition
        singleTheaterSubtractionGame_wellFounded_flip r ↔
      r = 0 ∨ ∃ r' : ℕ, (singleTheaterSubtractionGame m).Adj r r' ∧
        (singleTheaterSubtractionGame m).IsMiserePPosition
          singleTheaterSubtractionGame_wellFounded_flip r' := by
  rw [Digraph.isMisereNPosition_iff, singleTheaterSubtractionGame_isSink_iff hm]

end SingleTheater

/-! ### 3. Multi-Theater Escalation Game and Firebreak Ladders -/

section MultiTheaterAndFirebreaks

/-- The bounded `k`-theater escalation game on `∀ i : Fin k, Fin (N i + 1)`, defined as the
disjunctive sum of single-theater bounded games. -/
def multiTheaterGame {k : ℕ} (m N : Fin k → ℕ) : Digraph (∀ i : Fin k, Fin (N i + 1)) :=
  Digraph.piCartesianSum (fun i ↦ singleTheaterGame (m i) (N i))

/-- Definitional unfolding of `multiTheaterGame`. -/
lemma multiTheaterGame_def {k : ℕ} (m N : Fin k → ℕ) :
    multiTheaterGame m N = Digraph.piCartesianSum (fun i ↦ singleTheaterGame (m i) (N i)) := rfl

/-- Adjacency characterization in `multiTheaterGame m N`. -/
@[grind =]
theorem multiTheaterGame_adj_iff {k : ℕ} {m N : Fin k → ℕ}
    {r r' : ∀ i : Fin k, Fin (N i + 1)} :
    (multiTheaterGame m N).Adj r r' ↔
      ∃ i : Fin k, (singleTheaterGame (m i) (N i)).Adj (r i) (r' i) ∧
        ∀ j : Fin k, j ≠ i → r' j = r j :=
  Digraph.piCartesianSum_adj _ r r'

/-- Reverse-move well-foundedness of `multiTheaterGame m N`. -/
theorem multiTheaterGame_wellFounded_flip {k : ℕ} {m N : Fin k → ℕ} :
    WellFounded (flip (multiTheaterGame m N).Adj) :=
  Digraph.piCartesianSum_wellFounded_flip_fin fun _ ↦ singleTheaterGame_wellFounded_flip

/-- Out-local finiteness of `multiTheaterGame m N`. -/
theorem multiTheaterGame_isOutLocallyFinite {k : ℕ} {m N : Fin k → ℕ} :
    (multiTheaterGame m N).IsOutLocallyFinite :=
  Digraph.piCartesianSum_isOutLocallyFinite_fin fun _ ↦ singleTheaterGame_isOutLocallyFinite

/-- The all-threshold state `0` is a sink in `multiTheaterGame m N`. -/
@[simp]
theorem multiTheaterGame_isSink_zero {k : ℕ} {m N : Fin k → ℕ} :
    (multiTheaterGame m N).IsSink (0 : ∀ i : Fin k, Fin (N i + 1)) := by
  intro r' ⟨i, hi, _⟩
  exact singleTheaterGame_isSink_zero (r' i) hi

/-- When `1 ≤ m i` in every theater, `0` is the unique sink of `multiTheaterGame m N`. -/
theorem multiTheaterGame_isSink_iff {k : ℕ} {m N : Fin k → ℕ} (hm : ∀ i : Fin k, 1 ≤ m i)
    {r : ∀ i : Fin k, Fin (N i + 1)} :
    (multiTheaterGame m N).IsSink r ↔ r = 0 := by
  refine ⟨fun hs ↦ funext fun i ↦ ?_, fun hr ↦ hr ▸ multiTheaterGame_isSink_zero⟩
  refine (singleTheaterGame_isSink_iff (hm i)).mp fun t hit ↦ ?_
  exact hs (Function.update r i t)
    ⟨i, by simpa using hit, fun j hj ↦ Function.update_of_ne hj t r⟩

/-- The unbounded `k`-theater subtraction game on `Fin k → ℕ`. -/
def multiTheaterSubtractionGame {k : ℕ} (m : Fin k → ℕ) : Digraph (Fin k → ℕ) :=
  Digraph.piCartesianSum (fun i ↦ singleTheaterSubtractionGame (m i))

/-- Definitional unfolding of `multiTheaterSubtractionGame`. -/
lemma multiTheaterSubtractionGame_def {k : ℕ} (m : Fin k → ℕ) :
    multiTheaterSubtractionGame m =
      Digraph.piCartesianSum (fun i ↦ singleTheaterSubtractionGame (m i)) := rfl

/-- Adjacency characterization in `multiTheaterSubtractionGame m`. -/
@[grind =]
theorem multiTheaterSubtractionGame_adj_iff {k : ℕ} {m : Fin k → ℕ} {r r' : Fin k → ℕ} :
    (multiTheaterSubtractionGame m).Adj r r' ↔
      ∃ i : Fin k, (singleTheaterSubtractionGame (m i)).Adj (r i) (r' i) ∧
        ∀ j : Fin k, j ≠ i → r' j = r j :=
  Digraph.piCartesianSum_adj _ r r'

/-- Reverse-move well-foundedness of `multiTheaterSubtractionGame m`. -/
theorem multiTheaterSubtractionGame_wellFounded_flip {k : ℕ} {m : Fin k → ℕ} :
    WellFounded (flip (multiTheaterSubtractionGame m).Adj) :=
  Digraph.piCartesianSum_wellFounded_flip_fin fun _ ↦ singleTheaterSubtractionGame_wellFounded_flip

/-- Out-local finiteness of `multiTheaterSubtractionGame m`. -/
theorem multiTheaterSubtractionGame_isOutLocallyFinite {k : ℕ} {m : Fin k → ℕ} :
    (multiTheaterSubtractionGame m).IsOutLocallyFinite :=
  Digraph.piCartesianSum_isOutLocallyFinite_fin fun _ ↦
    singleTheaterSubtractionGame_isOutLocallyFinite

/-- The all-threshold state `0` is a sink in `multiTheaterSubtractionGame m`. -/
@[simp]
theorem multiTheaterSubtractionGame_isSink_zero {k : ℕ} {m : Fin k → ℕ} :
    (multiTheaterSubtractionGame m).IsSink (0 : Fin k → ℕ) := by
  intro r' ⟨i, hi, _⟩
  exact singleTheaterSubtractionGame_isSink_zero (r' i) hi

/-- When `1 ≤ m i` in every theater, `0` is the unique sink of `multiTheaterSubtractionGame m`. -/
theorem multiTheaterSubtractionGame_isSink_iff {k : ℕ} {m : Fin k → ℕ} (hm : ∀ i : Fin k, 1 ≤ m i)
    {r : Fin k → ℕ} :
    (multiTheaterSubtractionGame m).IsSink r ↔ r = 0 := by
  refine ⟨fun hs ↦ funext fun i ↦ ?_, fun hr ↦ hr ▸ multiTheaterSubtractionGame_isSink_zero⟩
  refine (singleTheaterSubtractionGame_isSink_iff (hm i)).mp fun t hit ↦ ?_
  exact hs (Function.update r i t)
    ⟨i, by simpa using hit, fun j hj ↦ Function.update_of_ne hj t r⟩

private lemma multiTheaterSubtractionGame_mem_box_of_adj {k : ℕ} {m N : Fin k → ℕ}
    {x y : Fin k → ℕ} (hx : x ∈ {z : Fin k → ℕ | ∀ i, z i ≤ N i})
    (hadj : (multiTheaterSubtractionGame m).Adj x y) :
    y ∈ {z : Fin k → ℕ | ∀ i, z i ≤ N i} := by
  obtain ⟨i, hi, hrest⟩ := multiTheaterSubtractionGame_adj_iff.mp hadj
  intro j
  rcases eq_or_ne j i with rfl | hji
  · exact le_trans (le_of_lt (singleTheaterSubtractionGame_lt_of_adj hi)) (hx j)
  · rw [hrest j hji]; exact hx j

private def multiTheaterGameIsoInduce {k : ℕ} (m N : Fin k → ℕ) :
    (multiTheaterGame m N).Iso
      ((multiTheaterSubtractionGame m).induce {z : Fin k → ℕ | ∀ i, z i ≤ N i}) where
  toFun r := ⟨fun i ↦ (r i).1, fun i ↦ Nat.le_of_lt_succ (r i).2⟩
  invFun x := fun i ↦ ⟨x.1 i, Nat.lt_succ_of_le (x.2 i)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by
    intro r r'
    simp only [Equiv.coe_fn_mk, Digraph.induce_adj, multiTheaterGame_adj_iff,
      multiTheaterSubtractionGame_adj_iff]
    refine exists_congr fun i ↦ and_congr ?_ ?_
    · simp only [singleTheaterGame_adj_iff, singleTheaterSubtractionGame_adj_iff]
    · exact forall_congr' fun j ↦ imp_congr_right fun _ ↦ Fin.ext_iff.symm

/-- Grundy values of `multiTheaterGame m N` agree with `multiTheaterSubtractionGame m`. -/
@[simp, grind =]
theorem multiTheaterGame_grundy_eq {k : ℕ} {m N : Fin k → ℕ} (r : ∀ i : Fin k, Fin (N i + 1)) :
    (multiTheaterGame m N).grundy multiTheaterGame_wellFounded_flip
        multiTheaterGame_isOutLocallyFinite r =
      (multiTheaterSubtractionGame m).grundy multiTheaterSubtractionGame_wellFounded_flip
        multiTheaterSubtractionGame_isOutLocallyFinite (fun i ↦ (r i).1) := by
  let S : Set (Fin k → ℕ) := {z | ∀ i, z i ≤ N i}
  let hwfI := Digraph.Induce.wellFounded_flip
    (multiTheaterSubtractionGame_wellFounded_flip (m := m)) S
  let hfinI := Digraph.Induce.isOutLocallyFinite
    (multiTheaterSubtractionGame_isOutLocallyFinite (m := m)) S
  rw [← Digraph.Iso.grundy_eq (multiTheaterGameIsoInduce m N) multiTheaterGame_wellFounded_flip
    multiTheaterGame_isOutLocallyFinite hwfI hfinI r]
  exact Digraph.Induce.grundy_eq multiTheaterSubtractionGame_wellFounded_flip
    multiTheaterSubtractionGame_isOutLocallyFinite
    (fun {_ _} ↦ multiTheaterSubtractionGame_mem_box_of_adj) hwfI hfinI
    (multiTheaterGameIsoInduce m N r)

/-- Normal-play P-positions of `multiTheaterGame m N` agree with `multiTheaterSubtractionGame m`.
-/
@[simp, grind =]
theorem multiTheaterGame_isPPosition_iff {k : ℕ} {m N : Fin k → ℕ}
    (r : ∀ i : Fin k, Fin (N i + 1)) :
    (multiTheaterGame m N).IsPPosition multiTheaterGame_wellFounded_flip r ↔
      (multiTheaterSubtractionGame m).IsPPosition
        multiTheaterSubtractionGame_wellFounded_flip (fun i ↦ (r i).1) := by
  let S : Set (Fin k → ℕ) := {z | ∀ i, z i ≤ N i}
  let hwfI := Digraph.Induce.wellFounded_flip
    (multiTheaterSubtractionGame_wellFounded_flip (m := m)) S
  rw [← Digraph.Iso.isPPosition_iff (multiTheaterGameIsoInduce m N)
    multiTheaterGame_wellFounded_flip hwfI r]
  exact Digraph.Induce.isPPosition_iff multiTheaterSubtractionGame_wellFounded_flip
    (fun {_ _} ↦ multiTheaterSubtractionGame_mem_box_of_adj) hwfI
    (multiTheaterGameIsoInduce m N r)

/-- Normal-play N-positions of `multiTheaterGame m N` agree with `multiTheaterSubtractionGame m`.
-/
@[simp, grind =]
theorem multiTheaterGame_isNPosition_iff {k : ℕ} {m N : Fin k → ℕ}
    (r : ∀ i : Fin k, Fin (N i + 1)) :
    (multiTheaterGame m N).IsNPosition multiTheaterGame_wellFounded_flip r ↔
      (multiTheaterSubtractionGame m).IsNPosition
        multiTheaterSubtractionGame_wellFounded_flip (fun i ↦ (r i).1) := by
  rw [Digraph.isNPosition_iff_not_isPPosition, Digraph.isNPosition_iff_not_isPPosition,
    multiTheaterGame_isPPosition_iff]

/-- Misère P-positions of `multiTheaterGame m N` agree with `multiTheaterSubtractionGame m`. -/
@[simp, grind =]
theorem multiTheaterGame_isMiserePPosition_iff {k : ℕ} {m N : Fin k → ℕ}
    (r : ∀ i : Fin k, Fin (N i + 1)) :
    (multiTheaterGame m N).IsMiserePPosition multiTheaterGame_wellFounded_flip r ↔
      (multiTheaterSubtractionGame m).IsMiserePPosition
        multiTheaterSubtractionGame_wellFounded_flip (fun i ↦ (r i).1) := by
  let S : Set (Fin k → ℕ) := {z | ∀ i, z i ≤ N i}
  let hwfI := Digraph.Induce.wellFounded_flip
    (multiTheaterSubtractionGame_wellFounded_flip (m := m)) S
  rw [← Digraph.Iso.isMiserePPosition_iff (multiTheaterGameIsoInduce m N)
    multiTheaterGame_wellFounded_flip hwfI r]
  exact Digraph.Induce.isMiserePPosition_iff multiTheaterSubtractionGame_wellFounded_flip
    (fun {_ _} ↦ multiTheaterSubtractionGame_mem_box_of_adj) hwfI
    (multiTheaterGameIsoInduce m N r)

/-- Misère N-positions of `multiTheaterGame m N` agree with `multiTheaterSubtractionGame m`. -/
@[grind =]
theorem multiTheaterGame_isMisereNPosition_iff {k : ℕ} {m N : Fin k → ℕ}
    (r : ∀ i : Fin k, Fin (N i + 1)) :
    (multiTheaterGame m N).IsMisereNPosition multiTheaterGame_wellFounded_flip r ↔
      (multiTheaterSubtractionGame m).IsMisereNPosition
        multiTheaterSubtractionGame_wellFounded_flip (fun i ↦ (r i).1) := by
  rw [Digraph.isMisereNPosition_iff_not_isMiserePPosition,
    Digraph.isMisereNPosition_iff_not_isMiserePPosition, multiTheaterGame_isMiserePPosition_iff]

/-- State-dependent step rule with a firebreak at distance `r_f`, replacing `escalationSet m` by
`S_f` at `r = r_f`. -/
def firebreakStepRule (m r_f : ℕ) (S_f : Set ℕ) : ℕ → Set ℕ :=
  fun r ↦ if r = r_f then S_f else escalationSet m

/-- Definitional unfolding of `firebreakStepRule`. -/
lemma firebreakStepRule_def (m r_f : ℕ) (S_f : Set ℕ) (r : ℕ) :
    firebreakStepRule m r_f S_f r = if r = r_f then S_f else escalationSet m := rfl

/-- Evaluation of `firebreakStepRule` at the firebreak state `r_f`. -/
@[simp, grind =]
theorem firebreakStepRule_self (m r_f : ℕ) (S_f : Set ℕ) :
    firebreakStepRule m r_f S_f r_f = S_f := ite_eq_left rfl

/-- Evaluation of `firebreakStepRule` away from the firebreak state `r_f`. -/
theorem firebreakStepRule_of_ne (m r_f : ℕ) (S_f : Set ℕ) {r : ℕ} (h : r ≠ r_f) :
    firebreakStepRule m r_f S_f r = escalationSet m := ite_eq_right h

/-- The bounded single-theater firebreak game on `{0, ..., N}` with step rule
`firebreakStepRule m r_f S_f`. -/
def firebreakGame (m N r_f : ℕ) (S_f : Set ℕ) : Digraph (Fin (N + 1)) :=
  Digraph.boundedStateSubtractionGame (firebreakStepRule m r_f S_f) N

/-- Definitional unfolding of `firebreakGame`. -/
lemma firebreakGame_def (m N r_f : ℕ) (S_f : Set ℕ) :
    firebreakGame m N r_f S_f =
      Digraph.boundedStateSubtractionGame (firebreakStepRule m r_f S_f) N := rfl

/-- Adjacency characterization in `firebreakGame m N r_f S_f`. -/
@[simp, grind =]
theorem firebreakGame_adj_iff {m N r_f : ℕ} {S_f : Set ℕ} {r r' : Fin (N + 1)} :
    (firebreakGame m N r_f S_f).Adj r r' ↔
      ∃ d ∈ firebreakStepRule m r_f S_f r.1, 1 ≤ d ∧ d ≤ r.1 ∧ r'.1 = r.1 - d :=
  Digraph.boundedStateSubtractionGame_adj_iff

/-- Reverse-move well-foundedness of `firebreakGame m N r_f S_f`. -/
theorem firebreakGame_wellFounded_flip {m N r_f : ℕ} {S_f : Set ℕ} :
    WellFounded (flip (firebreakGame m N r_f S_f).Adj) :=
  Digraph.boundedStateSubtractionGame_wellFounded_flip

/-- Out-local finiteness of `firebreakGame m N r_f S_f`. -/
theorem firebreakGame_isOutLocallyFinite {m N r_f : ℕ} {S_f : Set ℕ} :
    (firebreakGame m N r_f S_f).IsOutLocallyFinite :=
  Digraph.boundedStateSubtractionGame_isOutLocallyFinite

/-- Threshold `0` is a sink in `firebreakGame m N r_f S_f`. -/
@[simp]
theorem firebreakGame_isSink_zero {m N r_f : ℕ} {S_f : Set ℕ} :
    (firebreakGame m N r_f S_f).IsSink 0 :=
  Digraph.boundedStateSubtractionGame_isSink_zero

/-- Reverse-move well-foundedness of a `Fin k`-indexed disjunctive sum of firebreak games. -/
theorem firebreakGame_piCartesianSum_wellFounded_flip {k : ℕ} {m N r_f : Fin k → ℕ}
    {S_f : Fin k → Set ℕ} :
    WellFounded (flip (Digraph.piCartesianSum fun i : Fin k ↦
      firebreakGame (m i) (N i) (r_f i) (S_f i)).Adj) :=
  Digraph.piCartesianSum_wellFounded_flip_fin fun _ ↦ firebreakGame_wellFounded_flip

/-- Out-local finiteness of a `Fin k`-indexed disjunctive sum of firebreak games. -/
theorem firebreakGame_piCartesianSum_isOutLocallyFinite {k : ℕ} {m N r_f : Fin k → ℕ}
    {S_f : Fin k → Set ℕ} :
    (Digraph.piCartesianSum fun i : Fin k ↦
      firebreakGame (m i) (N i) (r_f i) (S_f i)).IsOutLocallyFinite :=
  Digraph.piCartesianSum_isOutLocallyFinite_fin fun _ ↦ firebreakGame_isOutLocallyFinite

/-- **Nim-Sum Additivity for Multi-Theater Firebreak Ladders.** The Grundy value of a state tuple
in a disjunctive sum of firebreak games equals the bitwise XOR of its component Grundy values. -/
theorem firebreakGame_piCartesianSum_grundy {k : ℕ} (m N r_f : Fin k → ℕ) (S_f : Fin k → Set ℕ)
    (r : ∀ i : Fin k, Fin (N i + 1)) :
    (Digraph.piCartesianSum fun i : Fin k ↦
      firebreakGame (m i) (N i) (r_f i) (S_f i)).grundy
        firebreakGame_piCartesianSum_wellFounded_flip
        firebreakGame_piCartesianSum_isOutLocallyFinite r =
      (List.ofFn fun i : Fin k ↦
        (firebreakGame (m i) (N i) (r_f i) (S_f i)).grundy
          firebreakGame_wellFounded_flip firebreakGame_isOutLocallyFinite (r i)).foldr
        (· ^^^ ·) 0 :=
  Digraph.piCartesianSum_grundy_fin (fun _ ↦ firebreakGame_wellFounded_flip)
    (fun _ ↦ firebreakGame_isOutLocallyFinite) _ _ r

/-- A firebreak placed strictly above the horizon `N < r_f` leaves the bounded single-theater game
identical to `singleTheaterGame m N`. -/
theorem firebreakGame_eq_singleTheaterGame_of_lt {m N r_f : ℕ} {S_f : Set ℕ} (h : N < r_f) :
    firebreakGame m N r_f S_f = singleTheaterGame m N := by
  ext r r'
  simp only [firebreakGame_adj_iff, singleTheaterGame_adj_iff]
  have hne : r.1 ≠ r_f := by have := r.2; omega
  rw [firebreakStepRule_of_ne _ _ _ hne]
  simp only [mem_escalationSet_iff]
  exact ⟨fun ⟨d, ⟨h1, hm⟩, _, hr, heq⟩ ↦ ⟨d, h1, hm, hr, heq⟩,
    fun ⟨d, h1, hm, hr, heq⟩ ↦ ⟨d, ⟨h1, hm⟩, h1, hr, heq⟩⟩

/-- Binary disjunctive sum of a firebreak game with any well-founded out-locally finite game
digraph satisfies Nim-sum Grundy additivity. -/
theorem firebreakGame_cartSum_grundy {W : Type*} {H : Digraph W}
    (hwfH : WellFounded (flip H.Adj)) (hfinH : H.IsOutLocallyFinite)
    (m N r_f : ℕ) (S_f : Set ℕ) (r : Fin (N + 1)) (w : W) :
    ((firebreakGame m N r_f S_f).cartSum H).grundy
        (Digraph.cartSum_wellFounded_flip firebreakGame_wellFounded_flip hwfH)
        (Digraph.IsOutLocallyFinite.cartSum firebreakGame_isOutLocallyFinite hfinH) (r, w) =
      (firebreakGame m N r_f S_f).grundy firebreakGame_wellFounded_flip
          firebreakGame_isOutLocallyFinite r ^^^ H.grundy hwfH hfinH w :=
  Digraph.grundy_cartSum r w

/-- **Concrete Firebreak Stability-Flip Witness (`m = 2, N = 4, r_f = 3, S_f = {1}`).** Without
the firebreak, `r = 4` is a misère P-position and `r = 3` is a misère N-position; forcing a
single-step move `3 → 2` at the firebreak `r_f = 3` flips `r = 3` to a misère P-position and
flips the status quo `r = 4` to a misère N-position. -/
theorem firebreak_stability_flip_witness :
    let G0 := singleTheaterGame 2 4
    let Gf := firebreakGame 2 4 3 ({1} : Set ℕ)
    G0.IsMiserePPosition singleTheaterGame_wellFounded_flip 4 ∧
      G0.IsMisereNPosition singleTheaterGame_wellFounded_flip 3 ∧
      (∀ r' : Fin 5, Gf.Adj 3 r' ↔ r' = 2) ∧
      Gf.IsMisereNPosition firebreakGame_wellFounded_flip 2 ∧
      Gf.IsMiserePPosition firebreakGame_wellFounded_flip 3 ∧
      Gf.IsMisereNPosition firebreakGame_wellFounded_flip 4 := by
  dsimp only
  have hP4_0 : (singleTheaterGame 2 4).IsMiserePPosition singleTheaterGame_wellFounded_flip 4 := by
    rw [singleTheaterGame_isMiserePPosition_iff]
    exact (Digraph.subtractionGame_Icc_isMiserePPosition_iff (m := 2) (by decide) 4).mpr
      (by decide)
  have hN3_0 : (singleTheaterGame 2 4).IsMisereNPosition singleTheaterGame_wellFounded_flip 3 := by
    rw [singleTheaterGame_isMisereNPosition_iff,
      Digraph.isMisereNPosition_iff_not_isMiserePPosition]
    intro h3
    have hmod := (Digraph.subtractionGame_Icc_isMiserePPosition_iff (m := 2) (by decide) 3).mp h3
    revert hmod; decide
  have hN0 : (firebreakGame 2 4 3 ({1} : Set ℕ)).IsMisereNPosition
      firebreakGame_wellFounded_flip 0 :=
    Digraph.isMisereNPosition_of_isSink firebreakGame_isSink_zero
  have hP1 : (firebreakGame 2 4 3 ({1} : Set ℕ)).IsMiserePPosition
      firebreakGame_wellFounded_flip 1 := by
    rw [Digraph.isMiserePPosition_iff]
    refine ⟨fun hs ↦ hs 0 ?_, fun r' hr' ↦ ?_⟩
    · rw [firebreakGame_adj_iff, firebreakStepRule_of_ne _ _ _ (by decide)]
      exact ⟨1, (mem_escalationSet_iff 2 1).mpr ⟨le_rfl, by decide⟩, le_rfl, le_rfl, rfl⟩
    · rw [firebreakGame_adj_iff] at hr'
      obtain ⟨d, _, hd1, hdr, heq⟩ := hr'
      have h1 : (1 : Fin 5).1 = 1 := rfl
      rw [h1] at hdr heq
      have h0 : r' = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
      subst h0
      exact Digraph.isMisereNPosition_iff_not_isMiserePPosition.mp hN0
  have hN2 : (firebreakGame 2 4 3 ({1} : Set ℕ)).IsMisereNPosition
      firebreakGame_wellFounded_flip 2 := by
    rw [Digraph.isMisereNPosition_iff]
    refine .inr ⟨1, ?_, hP1⟩
    rw [firebreakGame_adj_iff, firebreakStepRule_of_ne _ _ _ (by decide)]
    exact ⟨1, (mem_escalationSet_iff 2 1).mpr ⟨le_rfl, by decide⟩, le_rfl, by decide, rfl⟩
  have hadj3 : ∀ r' : Fin 5,
      (firebreakGame 2 4 3 ({1} : Set ℕ)).Adj 3 r' ↔ r' = 2 := by
    intro r'
    have h3 : (3 : Fin 5).1 = 3 := rfl
    rw [firebreakGame_adj_iff, h3, firebreakStepRule_self]
    constructor
    · rintro ⟨d, hd, _, _, heq⟩
      rw [Set.mem_singleton_iff] at hd; subst hd
      exact Fin.ext (by omega)
    · rintro rfl
      exact ⟨1, Set.mem_singleton 1, le_rfl, by decide, rfl⟩
  have hP3 : (firebreakGame 2 4 3 ({1} : Set ℕ)).IsMiserePPosition
      firebreakGame_wellFounded_flip 3 := by
    rw [Digraph.isMiserePPosition_iff]
    refine ⟨fun hs ↦ hs 2 ((hadj3 2).mpr rfl), fun r' hr' ↦ ?_⟩
    rw [(hadj3 r').mp hr']
    exact Digraph.isMisereNPosition_iff_not_isMiserePPosition.mp hN2
  have hN4 : (firebreakGame 2 4 3 ({1} : Set ℕ)).IsMisereNPosition
      firebreakGame_wellFounded_flip 4 := by
    rw [Digraph.isMisereNPosition_iff]
    refine .inr ⟨3, ?_, hP3⟩
    rw [firebreakGame_adj_iff, firebreakStepRule_of_ne _ _ _ (by decide)]
    exact ⟨1, (mem_escalationSet_iff 2 1).mpr ⟨le_rfl, by decide⟩, le_rfl, by decide, rfl⟩
  exact ⟨hP4_0, hN3_0, hadj3, hN2, hP3, hN4⟩

end MultiTheaterAndFirebreaks

/-! ### 4. Misère Quotient Presentation for `m = 2` and Section 7 Extensions -/

section MiserePresentationAndExtensions

/-- Defining relations on `FreeMonoid Bool` (`false` for `a`, `true` for `b`) for the commutative
monoid presentation $\langle a, b \mid a^2 = 1,\, b^3 = b \rangle$ of the `m = 2` misère quotient.
-/
def misereTwoRel (x y : FreeMonoid Bool) : Prop :=
  (x = FreeMonoid.of false * FreeMonoid.of false ∧ y = 1) ∨
    (x = FreeMonoid.of true * FreeMonoid.of true * FreeMonoid.of true ∧ y = FreeMonoid.of true) ∨
    (x = FreeMonoid.of false * FreeMonoid.of true ∧ y = FreeMonoid.of true * FreeMonoid.of false)

/-- Definitional unfolding of `misereTwoRel`. -/
lemma misereTwoRel_def (x y : FreeMonoid Bool) :
    misereTwoRel x y =
      ((x = FreeMonoid.of false * FreeMonoid.of false ∧ y = 1) ∨
        (x = FreeMonoid.of true * FreeMonoid.of true * FreeMonoid.of true ∧
          y = FreeMonoid.of true) ∨
        (x = FreeMonoid.of false * FreeMonoid.of true ∧
          y = FreeMonoid.of true * FreeMonoid.of false)) := rfl

/-- Characterization of `misereTwoRel`. -/
@[simp, grind =]
theorem misereTwoRel_iff {x y : FreeMonoid Bool} :
    misereTwoRel x y ↔
      (x = FreeMonoid.of false * FreeMonoid.of false ∧ y = 1) ∨
        (x = FreeMonoid.of true * FreeMonoid.of true * FreeMonoid.of true ∧
          y = FreeMonoid.of true) ∨
        (x = FreeMonoid.of false * FreeMonoid.of true ∧
          y = FreeMonoid.of true * FreeMonoid.of false) := .rfl

/-- The presented monoid $\langle a, b \mid a^2 = 1,\, b^3 = b,\, ab = ba \rangle$. -/
abbrev MisereTwoPresented := PresentedMonoid misereTwoRel

/-- Generator `a` (representing a heap of distance `1`) in `MisereTwoPresented`. -/
def genA : MisereTwoPresented := PresentedMonoid.of misereTwoRel false

/-- Generator `b` (representing a heap of distance `2`) in `MisereTwoPresented`. -/
def genB : MisereTwoPresented := PresentedMonoid.of misereTwoRel true

/-- Definitional unfolding of `genA`. -/
lemma genA_def : genA = PresentedMonoid.of misereTwoRel false := rfl

/-- Definitional unfolding of `genB`. -/
lemma genB_def : genB = PresentedMonoid.of misereTwoRel true := rfl

/-- The defining relation `a * a = 1` in `MisereTwoPresented`. -/
theorem genA_mul_genA : genA * genA = 1 :=
  PresentedMonoid.mk_eq_mk_of_rel (Or.inl ⟨rfl, rfl⟩)

/-- The defining relation `a^2 = 1` in `MisereTwoPresented`. -/
theorem genA_sq : genA ^ 2 = 1 := by
  rw [pow_two]
  exact genA_mul_genA

/-- The defining relation `b^3 = b` in `MisereTwoPresented`. -/
theorem genB_cube : genB ^ 3 = genB := by
  rw [pow_three, ← mul_assoc]
  exact PresentedMonoid.mk_eq_mk_of_rel (Or.inr (Or.inl ⟨rfl, rfl⟩))

/-- Commutativity of the generators `a * b = b * a` in `MisereTwoPresented`. -/
theorem genA_comm_genB : genA * genB = genB * genA :=
  PresentedMonoid.mk_eq_mk_of_rel (Or.inr (Or.inr ⟨rfl, rfl⟩))

/-- `MisereTwoPresented` is a commutative monoid. -/
instance instCommMonoidMisereTwoPresented : CommMonoid MisereTwoPresented :=
  { (inferInstance : Monoid MisereTwoPresented) with
    mul_comm := by
      have hgen : ∀ (b : Bool) (u : FreeMonoid Bool),
          PresentedMonoid.of misereTwoRel b * PresentedMonoid.mk misereTwoRel u =
            PresentedMonoid.mk misereTwoRel u * PresentedMonoid.of misereTwoRel b := by
        intro b u
        induction u with
        | one => simp
        | of c =>
          change PresentedMonoid.of misereTwoRel b * PresentedMonoid.of misereTwoRel c =
            PresentedMonoid.of misereTwoRel c * PresentedMonoid.of misereTwoRel b
          cases b <;> cases c
          · rfl
          · exact genA_comm_genB
          · exact genA_comm_genB.symm
          · rfl
        | mul u₁ u₂ ih₁ ih₂ =>
          rw [map_mul, ← mul_assoc, ih₁, mul_assoc, ih₂, ← mul_assoc]
      have hmk : ∀ u v : FreeMonoid Bool,
          PresentedMonoid.mk misereTwoRel u * PresentedMonoid.mk misereTwoRel v =
            PresentedMonoid.mk misereTwoRel v * PresentedMonoid.mk misereTwoRel u := by
        intro u v
        induction u with
        | one => simp
        | of b => exact hgen b v
        | mul u₁ u₂ ih₁ ih₂ =>
          rw [map_mul, mul_assoc, ih₂, ← mul_assoc, ih₁, mul_assoc]
      intro x y
      induction x using PresentedMonoid.inductionOn with | _ u => ?_
      induction y using PresentedMonoid.inductionOn with | _ v => ?_
      exact hmk u v }

/-- Partizan asymmetric subtraction pre-game `partizanSubtractionPGame S_L S_R r` in
`SetTheory.PGame.{0}`, where Left moves `r ↦ r - d` for `d ∈ S_L` (`1 ≤ d ≤ r`) and Right moves
`r ↦ r - d` for `d ∈ S_R` (`1 ≤ d ≤ r`). -/
def partizanSubtractionPGame (S_L S_R : Set ℕ) : ℕ → SetTheory.PGame.{0} :=
  wellFounded_lt.fix fun r ih ↦
    SetTheory.PGame.mk
      {d : ℕ // d ∈ S_L ∧ 1 ≤ d ∧ d ≤ r}
      {d : ℕ // d ∈ S_R ∧ 1 ≤ d ∧ d ≤ r}
      (fun d ↦ ih (r - d.1) (by have := d.2.2.1; have := d.2.2.2; omega))
      (fun d ↦ ih (r - d.1) (by have := d.2.2.1; have := d.2.2.2; omega))

/-- Recursive unfolding of `partizanSubtractionPGame`. -/
theorem partizanSubtractionPGame_def (S_L S_R : Set ℕ) (r : ℕ) :
    partizanSubtractionPGame S_L S_R r =
      SetTheory.PGame.mk
        {d : ℕ // d ∈ S_L ∧ 1 ≤ d ∧ d ≤ r}
        {d : ℕ // d ∈ S_R ∧ 1 ≤ d ∧ d ≤ r}
        (fun d ↦ partizanSubtractionPGame S_L S_R (r - d.1))
        (fun d ↦ partizanSubtractionPGame S_L S_R (r - d.1)) :=
  wellFounded_lt.fix_eq _ r

/-- Left moves of `partizanSubtractionPGame S_L S_R r`. -/
@[simp, grind =]
theorem leftMoves_partizanSubtractionPGame (S_L S_R : Set ℕ) (r : ℕ) :
    (partizanSubtractionPGame S_L S_R r).LeftMoves = {d : ℕ // d ∈ S_L ∧ 1 ≤ d ∧ d ≤ r} := by
  rw [partizanSubtractionPGame_def, SetTheory.PGame.leftMoves_mk]

/-- Right moves of `partizanSubtractionPGame S_L S_R r`. -/
@[simp, grind =]
theorem rightMoves_partizanSubtractionPGame (S_L S_R : Set ℕ) (r : ℕ) :
    (partizanSubtractionPGame S_L S_R r).RightMoves = {d : ℕ // d ∈ S_R ∧ 1 ≤ d ∧ d ≤ r} := by
  rw [partizanSubtractionPGame_def, SetTheory.PGame.rightMoves_mk]

private lemma partizanSubtractionPGame_zero_equiv (S_L S_R : Set ℕ) :
    (partizanSubtractionPGame S_L S_R 0).Equiv 0 := by
  rw [partizanSubtractionPGame_def, SetTheory.PGame.equiv_zero_iff]
  constructor
  · intro i; obtain ⟨d, _, hd1, hd0⟩ := i; omega
  · intro j; obtain ⟨d, _, hd1, hd0⟩ := j; omega

private lemma partizanSubtractionPGame_one_equiv_star :
    (partizanSubtractionPGame ({1, 2} : Set ℕ) ({1} : Set ℕ) 1).Equiv SetTheory.PGame.star := by
  have h0 := partizanSubtractionPGame_zero_equiv ({1, 2} : Set ℕ) ({1} : Set ℕ)
  have h1def : partizanSubtractionPGame ({1, 2} : Set ℕ) ({1} : Set ℕ) 1 =
      SetTheory.PGame.mk
        {d : ℕ // d ∈ ({1, 2} : Set ℕ) ∧ 1 ≤ d ∧ d ≤ 1}
        {d : ℕ // d ∈ ({1} : Set ℕ) ∧ 1 ≤ d ∧ d ≤ 1}
        (fun d ↦ partizanSubtractionPGame ({1, 2} : Set ℕ) ({1} : Set ℕ) (1 - d.1))
        (fun d ↦ partizanSubtractionPGame ({1, 2} : Set ℕ) ({1} : Set ℕ) (1 - d.1)) :=
    partizanSubtractionPGame_def _ _ 1
  have hrel : SetTheory.PGame.Relabelling
      (SetTheory.PGame.mk
        {d : ℕ // d ∈ ({1, 2} : Set ℕ) ∧ 1 ≤ d ∧ d ≤ 1}
        {d : ℕ // d ∈ ({1} : Set ℕ) ∧ 1 ≤ d ∧ d ≤ 1}
        (fun d ↦ partizanSubtractionPGame ({1, 2} : Set ℕ) ({1} : Set ℕ) (1 - d.1))
        (fun d ↦ partizanSubtractionPGame ({1, 2} : Set ℕ) ({1} : Set ℕ) (1 - d.1)))
      (SetTheory.PGame.mk PUnit PUnit
        (fun _ ↦ partizanSubtractionPGame ({1, 2} : Set ℕ) ({1} : Set ℕ) 0)
        (fun _ ↦ partizanSubtractionPGame ({1, 2} : Set ℕ) ({1} : Set ℕ) 0)) := by
    refine SetTheory.PGame.Relabelling.mk
      ⟨fun _ ↦ PUnit.unit, fun _ ↦ ⟨1, Set.mem_insert 1 _, le_rfl, le_rfl⟩, ?_, fun _ ↦ rfl⟩
      ⟨fun _ ↦ PUnit.unit, fun _ ↦ ⟨1, Set.mem_singleton 1, le_rfl, le_rfl⟩, ?_, fun _ ↦ rfl⟩
      (fun d ↦ ?_) (fun _ ↦ SetTheory.PGame.Relabelling.refl _)
    · intro ⟨d, hd, hd1, hdr⟩
      rcases Set.mem_insert_iff.mp hd with rfl | hd2
      · rfl
      · rw [Set.mem_singleton_iff] at hd2; omega
    · intro ⟨d, hd, _, _⟩
      rw [Set.mem_singleton_iff] at hd; subst hd; rfl
    · obtain ⟨d, hd, hd1, hdr⟩ := d
      have hd_eq : d = 1 := by
        rcases Set.mem_insert_iff.mp hd with rfl | hd2
        · rfl
        · rw [Set.mem_singleton_iff] at hd2; omega
      subst hd_eq
      exact SetTheory.PGame.Relabelling.refl _
  have heq : (SetTheory.PGame.mk PUnit PUnit
      (fun _ ↦ partizanSubtractionPGame ({1, 2} : Set ℕ) ({1} : Set ℕ) 0)
      (fun _ ↦ partizanSubtractionPGame ({1, 2} : Set ℕ) ({1} : Set ℕ) 0)).Equiv
      SetTheory.PGame.star := by
    rw [SetTheory.PGame.star_def, SetTheory.PGame.equiv_iff_le_and_ge]
    constructor <;> refine SetTheory.PGame.le_of_forall_lf (fun _ ↦ ?_) (fun _ ↦ ?_)
    · exact SetTheory.PGame.lf_of_le_moveLeft (y := SetTheory.PGame.mk PUnit PUnit _ _)
        (i := PUnit.unit) h0.le
    · exact SetTheory.PGame.lf_of_moveRight_le (x := SetTheory.PGame.mk PUnit PUnit _ _)
        (j := PUnit.unit) h0.le
    · exact SetTheory.PGame.lf_of_le_moveLeft (y := SetTheory.PGame.mk PUnit PUnit _ _)
        (i := PUnit.unit) h0.ge
    · exact SetTheory.PGame.lf_of_moveRight_le (x := SetTheory.PGame.mk PUnit PUnit _ _)
        (j := PUnit.unit) h0.ge
  exact (h1def ▸ hrel.equiv).trans heq

/-- For `S_L = {1, 2}` and `S_R = {1}`, `partizanSubtractionPGame S_L S_R 2` is strictly positive
(`0 < x`), yet strictly less than `1` (`x < 1`), and Conway-equivalent to Conway's `↑ = {0 | *}`.
-/
theorem partizanSubtractionPGame_two_bounds_and_equiv_up :
    let x := partizanSubtractionPGame ({1, 2} : Set ℕ) ({1} : Set ℕ) 2
    let up : SetTheory.PGame.{0} :=
      SetTheory.PGame.mk PUnit PUnit (fun _ ↦ 0) (fun _ ↦ SetTheory.PGame.star)
    0 < x ∧ x < 1 ∧ x.Equiv up ∧ ¬ x.Equiv 1 := by
  dsimp only
  set S_L : Set ℕ := {1, 2}
  set S_R : Set ℕ := {1}
  set x := partizanSubtractionPGame S_L S_R 2
  let up : SetTheory.PGame.{0} :=
    SetTheory.PGame.mk PUnit PUnit (fun _ ↦ 0) (fun _ ↦ SetTheory.PGame.star)
  have h0 := partizanSubtractionPGame_zero_equiv S_L S_R
  have h1 := partizanSubtractionPGame_one_equiv_star
  have hxdef : x = SetTheory.PGame.mk
      {d : ℕ // d ∈ S_L ∧ 1 ≤ d ∧ d ≤ 2}
      {d : ℕ // d ∈ S_R ∧ 1 ≤ d ∧ d ≤ 2}
      (fun d ↦ partizanSubtractionPGame S_L S_R (2 - d.1))
      (fun d ↦ partizanSubtractionPGame S_L S_R (2 - d.1)) :=
    partizanSubtractionPGame_def S_L S_R 2
  have h0_lt_x : 0 < x := by
    rw [hxdef, SetTheory.PGame.zero_lt_iff]
    refine ⟨fun j ↦ ?_, ⟨⟨2, Set.mem_insert_of_mem 1 (Set.mem_singleton 2),
      by decide, le_rfl⟩, ?_⟩⟩
    · obtain ⟨d, hd, _, _⟩ := j
      rw [Set.mem_singleton_iff] at hd; subst hd
      change SetTheory.PGame.LF 0 (partizanSubtractionPGame S_L S_R 1)
      exact ((SetTheory.PGame.Equiv.refl 0).lf_congr h1).mpr
        SetTheory.PGame.fuzzy_star_zero.symm.1
    · change 0 ≤ partizanSubtractionPGame S_L S_R 0
      exact h0.ge
  have hx_lt_one : x < 1 := by
    rw [SetTheory.PGame.lt_iff_le_and_lf]
    refine ⟨?_, ?_⟩
    · rw [hxdef]
      refine SetTheory.PGame.le_of_forall_lf (fun i ↦ ?_) (fun j ↦ j.elim)
      obtain ⟨d, hd, hd1, hd2⟩ := i
      rcases Set.mem_insert_iff.mp hd with rfl | hd2'
      · change SetTheory.PGame.LF (partizanSubtractionPGame S_L S_R 1) 1
        exact (h1.lf_congr (SetTheory.PGame.Equiv.refl 1)).mpr
          SetTheory.PGame.star_lt_one.not_ge
      · rw [Set.mem_singleton_iff] at hd2'; subst hd2'
        change SetTheory.PGame.LF (partizanSubtractionPGame S_L S_R 0) 1
        exact (h0.lf_congr (SetTheory.PGame.Equiv.refl 1)).mpr
          SetTheory.PGame.zero_lt_one.not_ge
    · rw [hxdef]
      let j1 : {d : ℕ // d ∈ S_R ∧ 1 ≤ d ∧ d ≤ 2} :=
        ⟨1, Set.mem_singleton 1, le_rfl, by decide⟩
      refine SetTheory.PGame.lf_of_moveRight_le
        (x := SetTheory.PGame.mk _ _ _ _) (j := j1) ?_
      change partizanSubtractionPGame S_L S_R 1 ≤ 1
      exact h1.le.trans SetTheory.PGame.star_lt_one.le
  have h0_le_up : 0 ≤ up := by
    rw [SetTheory.PGame.zero_le_iff]
    intro _
    exact SetTheory.PGame.fuzzy_star_zero.symm.1
  have hx_equiv_up : x.Equiv up := by
    rw [SetTheory.PGame.equiv_iff_le_and_ge]
    refine ⟨?_, ?_⟩
    · rw [hxdef]
      refine SetTheory.PGame.le_of_forall_lf (fun i ↦ ?_) (fun _ ↦ ?_)
      · obtain ⟨d, hd, _, _⟩ := i
        rcases Set.mem_insert_iff.mp hd with rfl | hd2'
        · change SetTheory.PGame.LF (partizanSubtractionPGame S_L S_R 1) up
          refine (h1.lf_congr (SetTheory.PGame.Equiv.refl up)).mpr ?_
          exact SetTheory.PGame.lf_of_moveRight_le (x := SetTheory.PGame.star)
            (j := PUnit.unit) h0_le_up
        · rw [Set.mem_singleton_iff] at hd2'; subst hd2'
          change SetTheory.PGame.LF (partizanSubtractionPGame S_L S_R 0) up
          exact (h0.lf_congr (SetTheory.PGame.Equiv.refl up)).mpr
            (SetTheory.PGame.lf_of_le_moveLeft (y := up) (i := PUnit.unit) le_rfl)
      · change SetTheory.PGame.LF (SetTheory.PGame.mk _ _ _ _) SetTheory.PGame.star
        intro hstar
        let j1 : {d : ℕ // d ∈ S_R ∧ 1 ≤ d ∧ d ≤ 2} :=
          ⟨1, Set.mem_singleton 1, le_rfl, by decide⟩
        have hlf := SetTheory.PGame.lf_moveRight_of_le hstar j1
        change SetTheory.PGame.LF SetTheory.PGame.star (partizanSubtractionPGame S_L S_R 1) at hlf
        exact hlf h1.le
    · rw [hxdef]
      refine SetTheory.PGame.le_of_forall_lf (fun _ ↦ ?_) (fun j ↦ ?_)
      · change SetTheory.PGame.LF 0 _
        rw [← hxdef]
        exact h0_lt_x.not_ge
      · obtain ⟨d, hd, _, _⟩ := j
        rw [Set.mem_singleton_iff] at hd; subst hd
        change SetTheory.PGame.LF up (partizanSubtractionPGame S_L S_R 1)
        refine ((SetTheory.PGame.Equiv.refl up).lf_congr h1).mpr fun hstar ↦ ?_
        have hlf : SetTheory.PGame.LF SetTheory.PGame.star SetTheory.PGame.star :=
          SetTheory.PGame.lf_moveRight_of_le hstar PUnit.unit
        exact SetTheory.PGame.lf_irrefl SetTheory.PGame.star hlf
  exact ⟨h0_lt_x, hx_lt_one, hx_equiv_up, SetTheory.PGame.not_equiv_of_lt hx_lt_one⟩

/-- For `S_L = {1, 2}` and `S_R = {1}`, `partizanSubtractionPGame S_L S_R 2` is not impartial. -/
theorem partizanSubtractionPGame_two_not_isImpartial :
    ¬ SetTheory.PGame.IsImpartial
      (partizanSubtractionPGame ({1, 2} : Set ℕ) ({1} : Set ℕ) 2) := by
  intro himp
  exact SetTheory.PGame.IsImpartial.not_zero_lt _
    partizanSubtractionPGame_two_bounds_and_equiv_up.1

/-- For `S_L = {1}` and `S_R = {2}`, `partizanSubtractionPGame S_L S_R 1` is Conway-equivalent to
`1 : SetTheory.PGame.{0}` and is not impartial. -/
theorem partizanSubtractionPGame_one_two_equiv_one :
    let x := partizanSubtractionPGame ({1} : Set ℕ) ({2} : Set ℕ) 1
    x.Equiv 1 ∧ ¬ SetTheory.PGame.IsImpartial x := by
  dsimp only
  set S_L : Set ℕ := {1}
  set S_R : Set ℕ := {2}
  set x := partizanSubtractionPGame S_L S_R 1
  have h0 := partizanSubtractionPGame_zero_equiv S_L S_R
  have hxdef : x = SetTheory.PGame.mk
      {d : ℕ // d ∈ S_L ∧ 1 ≤ d ∧ d ≤ 1}
      {d : ℕ // d ∈ S_R ∧ 1 ≤ d ∧ d ≤ 1}
      (fun d ↦ partizanSubtractionPGame S_L S_R (1 - d.1))
      (fun d ↦ partizanSubtractionPGame S_L S_R (1 - d.1)) :=
    partizanSubtractionPGame_def S_L S_R 1
  have heq : x.Equiv 1 := by
    rw [hxdef, SetTheory.PGame.equiv_iff_le_and_ge]
    constructor
    · refine SetTheory.PGame.le_of_forall_lf (fun i ↦ ?_) (fun j ↦ j.elim)
      obtain ⟨d, hd, _, _⟩ := i
      rw [Set.mem_singleton_iff] at hd; subst hd
      change SetTheory.PGame.LF (partizanSubtractionPGame S_L S_R 0) 1
      exact (h0.lf_congr (SetTheory.PGame.Equiv.refl 1)).mpr
        SetTheory.PGame.zero_lt_one.not_ge
    · refine SetTheory.PGame.le_of_forall_lf (fun _ ↦ ?_) (fun j ↦ ?_)
      · let i1 : {d : ℕ // d ∈ S_L ∧ 1 ≤ d ∧ d ≤ 1} :=
          ⟨1, Set.mem_singleton 1, le_rfl, le_rfl⟩
        exact SetTheory.PGame.lf_of_le_moveLeft
          (y := SetTheory.PGame.mk _ _ _ _) (i := i1) h0.ge
      · obtain ⟨d, hd, _, hd1⟩ := j
        rw [Set.mem_singleton_iff] at hd; omega
  refine ⟨heq, fun himp ↦ ?_⟩
  have hpos : (0 : SetTheory.PGame.{0}) < x :=
    ((SetTheory.PGame.Equiv.refl 0).lt_congr heq).mpr SetTheory.PGame.zero_lt_one
  exact SetTheory.PGame.IsImpartial.not_zero_lt x hpos

/-- The loopy escalation-and-de-escalation digraph on `{0, ..., N}`, permitting downward escalation
steps `1 ≤ d ≤ m_up` (`r'.1 + d = r.1`) and upward de-escalation steps `1 ≤ d ≤ m_down`
(`r'.1 = r.1 + d`). -/
def deescalationDigraph (m_up m_down N : ℕ) : Digraph (Fin (N + 1)) where
  Adj r r' :=
    (∃ d ∈ escalationSet m_up, r'.1 + d = r.1) ∨
      (∃ d ∈ escalationSet m_down, r'.1 = r.1 + d)

/-- Definitional unfolding of `deescalationDigraph`. -/
lemma deescalationDigraph_def (m_up m_down N : ℕ) :
    deescalationDigraph m_up m_down N =
      ⟨fun r r' ↦ (∃ d ∈ escalationSet m_up, r'.1 + d = r.1) ∨
        (∃ d ∈ escalationSet m_down, r'.1 = r.1 + d)⟩ := rfl

/-- Adjacency characterization in `deescalationDigraph m_up m_down N`. -/
@[simp, grind =]
theorem deescalationDigraph_adj_iff {m_up m_down N : ℕ} {r r' : Fin (N + 1)} :
    (deescalationDigraph m_up m_down N).Adj r r' ↔
      (∃ d, 1 ≤ d ∧ d ≤ m_up ∧ r'.1 + d = r.1) ∨
        (∃ d, 1 ≤ d ∧ d ≤ m_down ∧ r'.1 = r.1 + d) := by
  change (∃ d ∈ escalationSet m_up, r'.1 + d = r.1) ∨
      (∃ d ∈ escalationSet m_down, r'.1 = r.1 + d) ↔ _
  simp only [mem_escalationSet_iff]
  exact or_congr
    ⟨fun ⟨d, ⟨h1, hm⟩, heq⟩ ↦ ⟨d, h1, hm, heq⟩,
      fun ⟨d, h1, hm, heq⟩ ↦ ⟨d, ⟨h1, hm⟩, heq⟩⟩
    ⟨fun ⟨d, ⟨h1, hm⟩, heq⟩ ↦ ⟨d, h1, hm, heq⟩,
      fun ⟨d, h1, hm, heq⟩ ↦ ⟨d, ⟨h1, hm⟩, heq⟩⟩

/-- De-escalation moves `0 → 1` in `deescalationDigraph m_up m_down N` when `1 ≤ m_down` and
`1 ≤ N`. -/
theorem deescalationDigraph_adj_zero_one {m_up m_down N : ℕ} (hdown : 1 ≤ m_down) (hN : 1 ≤ N) :
    (deescalationDigraph m_up m_down N).Adj 0 1 := by
  rw [deescalationDigraph_adj_iff]
  refine .inr ⟨1, le_rfl, hdown, ?_⟩
  have h1 : (1 : Fin (N + 1)).1 = 1 := by
    change 1 % (N + 1) = 1
    exact Nat.mod_eq_of_lt (by omega)
  rw [Fin.val_zero, h1]

/-- Escalation moves `1 → 0` in `deescalationDigraph m_up m_down N` when `1 ≤ m_up` and
`1 ≤ N`. -/
theorem deescalationDigraph_adj_one_zero {m_up m_down N : ℕ} (hup : 1 ≤ m_up) (hN : 1 ≤ N) :
    (deescalationDigraph m_up m_down N).Adj 1 0 := by
  rw [deescalationDigraph_adj_iff]
  refine .inl ⟨1, le_rfl, hup, ?_⟩
  have h1 : (1 : Fin (N + 1)).1 = 1 := by
    change 1 % (N + 1) = 1
    exact Nat.mod_eq_of_lt (by omega)
  rw [Fin.val_zero, h1]

/-- For `1 ≤ m_up`, `1 ≤ m_down`, `1 ≤ N`, `deescalationDigraph m_up m_down N` contains the 2-cycle
`0 → 1 → 0`, hence is not acyclic. -/
theorem deescalationDigraph_not_isAcyclic {m_up m_down N : ℕ}
    (hup : 1 ≤ m_up) (hdown : 1 ≤ m_down) (hN : 1 ≤ N) :
    ¬ (deescalationDigraph m_up m_down N).IsAcyclic := by
  intro hacyc
  have h01 := deescalationDigraph_adj_zero_one (m_up := m_up) hdown hN
  have h10 := deescalationDigraph_adj_one_zero (m_down := m_down) hup hN
  exact hacyc 0 ((TransGen.single h01).tail h10)

/-- For `1 ≤ m_up`, `1 ≤ m_down`, `1 ≤ N`, `deescalationDigraph m_up m_down N` does not have a
well-founded reverse move relation. -/
theorem deescalationDigraph_not_wellFounded_flip {m_up m_down N : ℕ}
    (hup : 1 ≤ m_up) (hdown : 1 ≤ m_down) (hN : 1 ≤ N) :
    ¬ WellFounded (flip (deescalationDigraph m_up m_down N).Adj) := fun hwf ↦
  deescalationDigraph_not_isAcyclic hup hdown hN (Digraph.isAcyclic_of_wellFounded_flip hwf)

end MiserePresentationAndExtensions

end Papers.arxiv_2606_29015
