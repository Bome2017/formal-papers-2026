module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaping Mao, Meiqin Wei, Gang Yang, "A
   complete solution to the biased Alon-Krivelevich-Spencer-Szabó criterion problem for the
   discrepancy game", arXiv:2606.13309, https://arxiv.org/abs/2606.13309. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.Defs
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Ring

/-!
# Biased `(p : q)`-Discrepancy Game, Strategy Equivalence, and Hypergraph Specializations

This module formalizes the two-player biased `(p : q)`-discrepancy game on finite boards and finite
hypergraphs under standard Lean axioms, together with deterministic strategy functions,
divisibility and incomplete-round bridges, the signed biased edge discrepancy `D_e`, and concrete
non-vacuity and sharpness witnesses.

In each complete round of the `(p : q)`-game on a finite vertex board, Balancer moves first and
claims `p` previously unclaimed vertices as a single `p`-subset, after which Unbalancer claims `q`
previously unclaimed vertices. When `(p + q)` divides the board cardinality, play terminates in an
exact partition of the board after an integral number of complete rounds. When `(p + q)` does not
divide the board cardinality, the full game includes at most one final incomplete round on the
remaining `< p + q` vertices.

## Main declarations

- `Papers.arxiv_2606_13309.BalancerWinsComplete`,
  `Papers.arxiv_2606_13309.BalancerComplete`: inductive winning relation and initial-state game
  predicate for the complete-round `(p : q)`-game on a finite board.
- `Papers.arxiv_2606_13309.ReachableCompleteState`: states `(B, U)` reachable from `(∅, ∅)` via
  complete `(p : q)`-rounds, together with disjointness, board-inclusion, and modularity invariants.
- `Papers.arxiv_2606_13309.BalancerWins`, `Papers.arxiv_2606_13309.BalancerGameWins`: inductive
  winning relation and initial-state game predicate for the full `(p : q)`-game including a
  possible final incomplete round.
- `Papers.arxiv_2606_13309.BalancerStrategy`,
  `Papers.arxiv_2606_13309.balancerComplete_iff_exists_strategy`,
  `Papers.arxiv_2606_13309.balancerGameWins_iff_exists_strategy`: explicit deterministic strategy
  functions for Balancer and exact equivalences with both inductive game formulations.
- `Papers.arxiv_2606_13309.balancerComplete_iff_balancerGameWins_of_dvd`,
  `Papers.arxiv_2606_13309.balancerWins_of_balancerWinsComplete`,
  `Papers.arxiv_2606_13309.balancerGameWins_of_balancerComplete`: equivalence of the complete and
  full games when `(p + q) ∣ board.card`, and reduction of the full game with a final incomplete
  round to the complete-round game.
- `Papers.arxiv_2606_13309.edgeDiscrepancy`,
  `Papers.arxiv_2606_13309.edgeDiscrepancy_eq_sub_mul_card`,
  `Papers.arxiv_2606_13309.edgeDiscrepancy_bounds_iff_density_bounds`: signed biased discrepancy
  `D_e = q |B ∩ e| - p |U ∩ e|`, its partition identity `(p + q) |B ∩ e| - p |e|`, and the real
  equivalence with target-density deviation around `p / (p + q)`.
- `Papers.arxiv_2606_13309.HypergraphBalancerComplete`,
  `Papers.arxiv_2606_13309.HypergraphBalancerWins`,
  `Papers.arxiv_2606_13309.hyperedgeFinsets`: specializations of the complete-round and full
  `(p : q)`-games to `Hypergraph V` with `V(H).Finite`.

## Source correspondence

- Abstract and Section 1 (`biased.tex`, lines 86–110, 235–258): definition of the `(p : q)`-biased
  discrepancy game in complete rounds, simultaneous `p`-set moves, and signed discrepancy `D_e` in
  Eq. (1.1) (`biased.tex:245-249`), together with the density-deviation reformulation in Theorem 1.4
  (`biased.tex`, lines 295–304).
- Section 2 (`biased.tex`, lines 631–646): round-by-round unclaimed vertex sets
  `X_i = V \ (B_i ∪ U_i)`, step transitions, and terminal partition when `(p + q) ∣ |V|`.
- Section 3 (`biased.tex`, lines 1524–1530): analysis of the possible final incomplete round when
  `(p + q) ∤ |V|` and perturbation bounds on claimed edge intersections.

## Formalization Notes

None.
-/

public section

open scoped Hypergraph

namespace Papers.arxiv_2606_13309

/-! ### Complete-round `(p : q)`-game on a finite board -/

section CompleteGame

variable {V : Type*} [DecidableEq V]

/-- Inductive winning predicate from a current claimed-vertex state `(B, U)` in the complete-round
`(p : q)`-game on `board` with terminal objective `P`. Play stops as soon as fewer than `p + q`
unclaimed vertices remain on `board`; otherwise Balancer claims a `p`-subset `S` of the unclaimed
vertices and Unbalancer responds with any `q`-subset `T` of the remaining unclaimed vertices. -/
inductive BalancerWinsComplete (p q : ℕ) (board : Finset V) (P : Finset V → Finset V → Prop) :
    Finset V → Finset V → Prop
  | terminal {B U : Finset V} (hEnd : (board \ (B ∪ U)).card < p + q) (hWin : P B U) :
      BalancerWinsComplete p q board P B U
  | step {B U S : Finset V} (hp : 0 < p) (hq : 0 < q)
      (hAvail : p + q ≤ (board \ (B ∪ U)).card)
      (hSSub : S ⊆ board \ (B ∪ U)) (hSCard : S.card = p)
      (hNext : ∀ T ⊆ (board \ (B ∪ U)) \ S, T.card = q →
        BalancerWinsComplete p q board P (B ∪ S) (U ∪ T)) :
      BalancerWinsComplete p q board P B U

/-- Balancer wins the complete-round `(p : q)`-game on `board` for objective `P` starting from the
initial unclaimed configuration `(∅, ∅)`. -/
def BalancerComplete (p q : ℕ) (board : Finset V) (P : Finset V → Finset V → Prop) : Prop :=
  BalancerWinsComplete p q board P ∅ ∅

/-- Definitional unfolding of `BalancerComplete`. -/
lemma balancerComplete_def (p q : ℕ) (board : Finset V) (P : Finset V → Finset V → Prop) :
    BalancerComplete p q board P = BalancerWinsComplete p q board P ∅ ∅ := by rfl

/-- Unfolding equivalence for `BalancerComplete`. -/
@[simp, grind =]
theorem balancerComplete_iff {p q : ℕ} {board : Finset V} {P : Finset V → Finset V → Prop} :
    BalancerComplete p q board P ↔ BalancerWinsComplete p q board P ∅ ∅ := by rfl

/-- Whenever at least `p + q` unclaimed vertices remain and Balancer claims a `p`-subset `S`,
Unbalancer has at least one legal `q`-subset response `T`, so the universal continuation hypothesis
in a complete round is never vacuous. -/
theorem exists_unbalancer_response {p q : ℕ} {board B U S : Finset V}
    (hAvail : p + q ≤ (board \ (B ∪ U)).card)
    (hSSub : S ⊆ board \ (B ∪ U)) (hSCard : S.card = p) :
    ∃ T ⊆ (board \ (B ∪ U)) \ S, T.card = q := by
  have hRem : q ≤ ((board \ (B ∪ U)) \ S).card := by
    rw [Finset.card_sdiff_of_subset hSSub, hSCard]; omega
  exact Finset.exists_subset_card_eq hRem

private lemma sdiff_union_step (board B U S T : Finset V) :
    board \ ((B ∪ S) ∪ (U ∪ T)) = ((board \ (B ∪ U)) \ S) \ T := by
  ext x; simp only [Finset.mem_sdiff, Finset.mem_union]; grind

private lemma card_remaining_after_step {p q : ℕ} {board B U S T : Finset V}
    (hSSub : S ⊆ board \ (B ∪ U)) (hSCard : S.card = p)
    (hTSub : T ⊆ (board \ (B ∪ U)) \ S) (hTCard : T.card = q) :
    (board \ ((B ∪ S) ∪ (U ∪ T))).card = (board \ (B ∪ U)).card - (p + q) := by
  rw [sdiff_union_step, Finset.card_sdiff_of_subset hTSub, Finset.card_sdiff_of_subset hSSub,
    hSCard, hTCard, Nat.sub_sub]

private lemma step_preserves_partition_sub {board B U S T : Finset V}
    (hB : B ⊆ board) (hU : U ⊆ board) (hDisj : Disjoint B U)
    (hSSub : S ⊆ board \ (B ∪ U)) (hTSub : T ⊆ (board \ (B ∪ U)) \ S) :
    B ∪ S ⊆ board ∧ U ∪ T ⊆ board ∧ Disjoint (B ∪ S) (U ∪ T) := by
  refine ⟨Finset.union_subset hB (hSSub.trans Finset.sdiff_subset),
    Finset.union_subset hU (hTSub.trans (Finset.sdiff_subset.trans Finset.sdiff_subset)), ?_⟩
  rw [Finset.disjoint_left] at hDisj ⊢
  intro x hxBS hxUT
  rcases Finset.mem_union.mp hxBS with hxB | hxS <;>
    rcases Finset.mem_union.mp hxUT with hxU | hxT
  · exact hDisj hxB hxU
  · have hx := hTSub hxT; simp [hxB] at hx
  · have hx := hSSub hxS; simp [hxU] at hx
  · have hx := hTSub hxT; simp [hxS] at hx

private lemma union_eq_of_subset_of_sdiff_empty {board B U : Finset V}
    (hB : B ⊆ board) (hU : U ⊆ board) (hEmpty : board \ (B ∪ U) = ∅) :
    B ∪ U = board := by
  apply Finset.Subset.antisymm (Finset.union_subset hB hU)
  intro x hx
  by_contra hxBU
  have hmem : x ∈ board \ (B ∪ U) := Finset.mem_sdiff.mpr ⟨hx, hxBU⟩
  rw [hEmpty] at hmem
  exact Finset.notMem_empty x hmem

/-- States `(B, U)` reachable from `(∅, ∅)` by an arbitrary sequence of legal complete `(p : q)`
rounds on `board`. -/
inductive ReachableCompleteState (p q : ℕ) (board : Finset V) : Finset V → Finset V → Prop
  | init : ReachableCompleteState p q board ∅ ∅
  | step {B U S T : Finset V}
      (hReach : ReachableCompleteState p q board B U)
      (hAvail : p + q ≤ (board \ (B ∪ U)).card)
      (hSSub : S ⊆ board \ (B ∪ U)) (hSCard : S.card = p)
      (hTSub : T ⊆ (board \ (B ∪ U)) \ S) (hTCard : T.card = q) :
      ReachableCompleteState p q board (B ∪ S) (U ∪ T)

/-- Every state `(B, U)` reachable by complete rounds satisfies `B ⊆ board`, `U ⊆ board`, and
`Disjoint B U`. -/
theorem ReachableCompleteState.partition_sub {p q : ℕ} {board B U : Finset V}
    (h : ReachableCompleteState p q board B U) :
    B ⊆ board ∧ U ⊆ board ∧ Disjoint B U := by
  induction h with
  | init => simp
  | step _ _ hSSub _ hTSub _ ih =>
    exact step_preserves_partition_sub ih.1 ih.2.1 ih.2.2 hSSub hTSub

/-- After `r` complete rounds, `B` has `r * p` vertices, `U` has `r * q` vertices, and
`(board \ (B ∪ U)).card + r * (p + q) = board.card`. -/
theorem ReachableCompleteState.exists_round_counts {p q : ℕ} {board B U : Finset V}
    (h : ReachableCompleteState p q board B U) :
    ∃ r : ℕ, B.card = r * p ∧ U.card = r * q ∧
      (board \ (B ∪ U)).card + r * (p + q) = board.card := by
  induction h with
  | init => exact ⟨0, by simp, by simp, by simp⟩
  | @step B U S T _ _ hSSub hSCard hTSub hTCard ih =>
    obtain ⟨r, hBCard, hUCard, _⟩ := ih
    have hDisjBS : Disjoint B S := Finset.disjoint_left.mpr fun x hxB hxS ↦ by
      have hx := hSSub hxS; simp [hxB] at hx
    have hDisjUT : Disjoint U T := Finset.disjoint_left.mpr fun x hxU hxT ↦ by
      have hx := hTSub hxT; simp [hxU] at hx
    have hRem := card_remaining_after_step hSSub hSCard hTSub hTCard
    refine ⟨r + 1, ?_, ?_, ?_⟩
    · rw [Finset.card_union_of_disjoint hDisjBS, hBCard, hSCard, Nat.succ_mul]
    · rw [Finset.card_union_of_disjoint hDisjUT, hUCard, hTCard, Nat.succ_mul]
    · rw [hRem, Nat.succ_mul]; omega

/-- When `(p + q) ∣ board.card`, `(p + q)` divides the number of remaining unclaimed vertices at
every state reachable by complete rounds. -/
theorem ReachableCompleteState.dvd_card_remaining {p q : ℕ} {board B U : Finset V}
    (h : ReachableCompleteState p q board B U) (hdvd : (p + q) ∣ board.card) :
    (p + q) ∣ (board \ (B ∪ U)).card := by
  obtain ⟨r, _, _, hSum⟩ := h.exists_round_counts
  have hEq : (board \ (B ∪ U)).card = board.card - r * (p + q) := by omega
  rw [hEq]
  exact Nat.dvd_sub hdvd (Nat.dvd_mul_left (p + q) r)

/-- When `(p + q) ∣ board.card`, any reachable terminal state of the complete-round game exhausts
all vertices of `board` and forms a disjoint partition `B ∪ U = board`. -/
theorem ReachableCompleteState.union_eq_board_of_dvd_of_lt {p q : ℕ} {board B U : Finset V}
    (h : ReachableCompleteState p q board B U) (hdvd : (p + q) ∣ board.card)
    (hEnd : (board \ (B ∪ U)).card < p + q) :
    board \ (B ∪ U) = ∅ ∧ B ∪ U = board ∧ Disjoint B U := by
  have hSub := h.partition_sub
  have hZero := Nat.eq_zero_of_dvd_of_lt (h.dvd_card_remaining hdvd) hEnd
  have hEmpty : board \ (B ∪ U) = ∅ := Finset.card_eq_zero.mp hZero
  exact ⟨hEmpty, union_eq_of_subset_of_sdiff_empty hSub.1 hSub.2.1 hEmpty, hSub.2.2⟩

/-- Monotonicity of `BalancerWinsComplete` in the terminal objective `P`. -/
theorem BalancerWinsComplete.mono {p q : ℕ} {board : Finset V}
    {P Q : Finset V → Finset V → Prop} (hPQ : ∀ B U, P B U → Q B U)
    {B U : Finset V} (h : BalancerWinsComplete p q board P B U) :
    BalancerWinsComplete p q board Q B U := by
  induction h with
  | terminal hEnd hWin => exact .terminal hEnd (hPQ _ _ hWin)
  | step hp hq hAvail hSSub hSCard _ ih =>
    exact .step hp hq hAvail hSSub hSCard fun T hTSub hTCard ↦ ih T hTSub hTCard

/-- State-aware monotonicity of `BalancerWinsComplete`: along plays starting from a disjoint
sub-partition `(B, U)` of `board`, every terminal state `(B', U')` preserves inclusion in `board`,
disjointness, and the remainder `(board \ (B' ∪ U')).card = (board \ (B ∪ U)).card % (p + q)`. -/
theorem BalancerWinsComplete.mono_with_invariants {p q : ℕ} {board : Finset V}
    {P Q : Finset V → Finset V → Prop} {B U : Finset V}
    (h : BalancerWinsComplete p q board P B U)
    (hB : B ⊆ board) (hU : U ⊆ board) (hDisj : Disjoint B U)
    (hPQ : ∀ B' U', B ⊆ B' → U ⊆ U' → B' ⊆ board → U' ⊆ board → Disjoint B' U' →
      (board \ (B' ∪ U')).card < p + q →
      (board \ (B' ∪ U')).card = (board \ (B ∪ U)).card % (p + q) →
      P B' U' → Q B' U') :
    BalancerWinsComplete p q board Q B U := by
  induction h with
  | @terminal B' U' hEnd hWin =>
    exact .terminal hEnd (hPQ B' U' Finset.Subset.rfl Finset.Subset.rfl hB hU hDisj hEnd
      (Nat.mod_eq_of_lt hEnd).symm hWin)
  | @step B₀ U₀ S hp hq hAvail hSSub hSCard _ ih =>
    refine .step hp hq hAvail hSSub hSCard fun T hTSub hTCard ↦ ?_
    have hSub := step_preserves_partition_sub hB hU hDisj hSSub hTSub
    have hMod : (board \ ((B₀ ∪ S) ∪ (U₀ ∪ T))).card % (p + q) =
        (board \ (B₀ ∪ U₀)).card % (p + q) := by
      rw [card_remaining_after_step hSSub hSCard hTSub hTCard, ← Nat.mod_eq_sub_mod hAvail]
    exact ih T hTSub hTCard hSub.1 hSub.2.1 hSub.2.2 fun B' U' hBB' hUU' hB' hU' hD' hEnd hMod' ↦
      hPQ B' U' (Finset.subset_union_left.trans hBB') (Finset.subset_union_left.trans hUU')
        hB' hU' hD' hEnd (hMod'.trans hMod)

/-- Monotonicity of `BalancerComplete` in the terminal objective `P`. -/
theorem BalancerComplete.mono {p q : ℕ} {board : Finset V}
    {P Q : Finset V → Finset V → Prop} (hPQ : ∀ B U, P B U → Q B U)
    (h : BalancerComplete p q board P) :
    BalancerComplete p q board Q := by
  exact BalancerWinsComplete.mono hPQ h

/-- When `(p + q) ∣ board.card`, strengthening the terminal predicate of `BalancerComplete` need
only consider genuine disjoint partitions `B ∪ U = board`. -/
theorem BalancerComplete.mono_partition {p q : ℕ} {board : Finset V}
    (hdvd : (p + q) ∣ board.card) {P Q : Finset V → Finset V → Prop}
    (hPQ : ∀ B U, B ∪ U = board → Disjoint B U → P B U → Q B U)
    (h : BalancerComplete p q board P) :
    BalancerComplete p q board Q := by
  refine BalancerWinsComplete.mono_with_invariants h (Finset.empty_subset _)
    (Finset.empty_subset _) (by simp) fun B U _ _ hB hU hDisj _ hMod hWin ↦ ?_
  have hZero : (board \ (B ∪ U)).card = 0 := by simpa [Nat.mod_eq_zero_of_dvd hdvd] using hMod
  exact hPQ B U (union_eq_of_subset_of_sdiff_empty hB hU (Finset.card_eq_zero.mp hZero)) hDisj hWin

/-- Potential/invariant induction principle for `BalancerWinsComplete`: if an invariant `Inv` holds
at `(B₀, U₀)`, can be preserved across a single complete `(p : q)`-round whenever at least `p + q`
vertices remain unclaimed, and implies `P` at terminal states, then Balancer wins the complete-round
game from `(B₀, U₀)`. -/
theorem BalancerWinsComplete.of_invariant {p q : ℕ} (hp : 0 < p) (hq : 0 < q) {board : Finset V}
    {P Inv : Finset V → Finset V → Prop} {B₀ U₀ : Finset V}
    (hB₀ : B₀ ⊆ board) (hU₀ : U₀ ⊆ board) (hDisj₀ : Disjoint B₀ U₀) (hInit : Inv B₀ U₀)
    (hStep : ∀ B U, B ⊆ board → U ⊆ board → Disjoint B U →
      p + q ≤ (board \ (B ∪ U)).card → Inv B U →
      ∃ S ⊆ board \ (B ∪ U), S.card = p ∧
        ∀ T ⊆ (board \ (B ∪ U)) \ S, T.card = q → Inv (B ∪ S) (U ∪ T))
    (hTerm : ∀ B U, B ⊆ board → U ⊆ board → Disjoint B U →
      (board \ (B ∪ U)).card < p + q →
      (board \ (B ∪ U)).card = (board \ (B₀ ∪ U₀)).card % (p + q) →
      Inv B U → P B U) :
    BalancerWinsComplete p q board P B₀ U₀ := by
  suffices hAux : ∀ k B U, (board \ (B ∪ U)).card = k →
      k % (p + q) = (board \ (B₀ ∪ U₀)).card % (p + q) →
      B ⊆ board → U ⊆ board → Disjoint B U → Inv B U →
      BalancerWinsComplete p q board P B U from
    hAux _ B₀ U₀ rfl rfl hB₀ hU₀ hDisj₀ hInit
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro B U hk hMod hB hU hDisj hInv
    by_cases hEnd : k < p + q
    · have hEnd' : (board \ (B ∪ U)).card < p + q := hk ▸ hEnd
      have hRemEq : (board \ (B ∪ U)).card = (board \ (B₀ ∪ U₀)).card % (p + q) := by
        rw [hk, ← Nat.mod_eq_of_lt hEnd, hMod]
      exact .terminal hEnd' (hTerm B U hB hU hDisj hEnd' hRemEq hInv)
    · have hAvail : p + q ≤ (board \ (B ∪ U)).card := by omega
      obtain ⟨S, hSSub, hSCard, hNextInv⟩ := hStep B U hB hU hDisj hAvail hInv
      refine .step hp hq hAvail hSSub hSCard fun T hTSub hTCard ↦ ?_
      have hSub := step_preserves_partition_sub hB hU hDisj hSSub hTSub
      have hRem := card_remaining_after_step hSSub hSCard hTSub hTCard
      have hMod' : (k - (p + q)) % (p + q) = (board \ (B₀ ∪ U₀)).card % (p + q) := by
        rw [← Nat.mod_eq_sub_mod (hk ▸ hAvail), hMod]
      exact ih (k - (p + q)) (by omega) (B ∪ S) (U ∪ T) (by rw [hRem, hk]) hMod'
        hSub.1 hSub.2.1 hSub.2.2 (hNextInv T hTSub hTCard)

/-- Invariant induction principle for `BalancerComplete` from `(∅, ∅)`. -/
theorem BalancerComplete.of_invariant {p q : ℕ} (hp : 0 < p) (hq : 0 < q) {board : Finset V}
    {P Inv : Finset V → Finset V → Prop} (hInit : Inv ∅ ∅)
    (hStep : ∀ B U, B ⊆ board → U ⊆ board → Disjoint B U →
      p + q ≤ (board \ (B ∪ U)).card → Inv B U →
      ∃ S ⊆ board \ (B ∪ U), S.card = p ∧
        ∀ T ⊆ (board \ (B ∪ U)) \ S, T.card = q → Inv (B ∪ S) (U ∪ T))
    (hTerm : ∀ B U, B ⊆ board → U ⊆ board → Disjoint B U →
      (board \ (B ∪ U)).card < p + q →
      (board \ (B ∪ U)).card = board.card % (p + q) →
      Inv B U → P B U) :
    BalancerComplete p q board P := by
  exact BalancerWinsComplete.of_invariant hp hq (Finset.empty_subset _) (Finset.empty_subset _)
    (by simp) hInit hStep fun B U hB hU hDisj hEnd hMod hInv ↦
      hTerm B U hB hU hDisj hEnd (by simpa using hMod) hInv

/-- Invariant induction principle for `BalancerComplete` when `(p + q) ∣ board.card`: at terminal
states, the invariant is evaluated directly on exact disjoint partitions `B ∪ U = board`. -/
theorem BalancerComplete.of_invariant_div {p q : ℕ} (hp : 0 < p) (hq : 0 < q) {board : Finset V}
    (hdvd : (p + q) ∣ board.card) {P Inv : Finset V → Finset V → Prop} (hInit : Inv ∅ ∅)
    (hStep : ∀ B U, B ⊆ board → U ⊆ board → Disjoint B U →
      p + q ≤ (board \ (B ∪ U)).card → Inv B U →
      ∃ S ⊆ board \ (B ∪ U), S.card = p ∧
        ∀ T ⊆ (board \ (B ∪ U)) \ S, T.card = q → Inv (B ∪ S) (U ∪ T))
    (hTerm : ∀ B U, B ∪ U = board → Disjoint B U → Inv B U → P B U) :
    BalancerComplete p q board P := by
  refine BalancerComplete.of_invariant hp hq hInit hStep fun B U hB hU hDisj _ hMod hInv ↦ ?_
  have hZero : (board \ (B ∪ U)).card = 0 := by simpa [Nat.mod_eq_zero_of_dvd hdvd] using hMod
  exact hTerm B U (union_eq_of_subset_of_sdiff_empty hB hU (Finset.card_eq_zero.mp hZero))
    hDisj hInv

end CompleteGame

/-! ### Full `(p : q)`-game on a finite board (including final incomplete round) -/

section FullGame

variable {V : Type*} [DecidableEq V]

/-- Inductive winning predicate from a current claimed-vertex state `(B, U)` in the full `(p : q)`
game on `board`, accounting for all four regimes of the unclaimed set `X = board \ (B ∪ U)`:
1. `done`: `X = ∅`, the board is exhausted and `P B U` holds;
2. `final_balancer`: `1 ≤ |X| ≤ p`, Balancer claims all remaining vertices `X` in the final
   incomplete round and `P (B ∪ X) U` holds;
3. `final_split`: `p < |X| < p + q`, Balancer claims a `p`-subset `S ⊆ X` and Unbalancer claims
   all remaining vertices `X \ S`, achieving `P (B ∪ S) (U ∪ (X \ S))`;
4. `step`: `p + q ≤ |X|`, Balancer claims a `p`-subset `S ⊆ X` and wins against every `q`-subset
   response `T ⊆ X \ S` of Unbalancer. -/
inductive BalancerWins (p q : ℕ) (board : Finset V) (P : Finset V → Finset V → Prop) :
    Finset V → Finset V → Prop
  | done {B U : Finset V} (hEmpty : board \ (B ∪ U) = ∅) (hWin : P B U) :
      BalancerWins p q board P B U
  | final_balancer {B U : Finset V} (hp : 0 < p) (hq : 0 < q)
      (hPos : (board \ (B ∪ U)).Nonempty) (hLe : (board \ (B ∪ U)).card ≤ p)
      (hWin : P (B ∪ (board \ (B ∪ U))) U) :
      BalancerWins p q board P B U
  | final_split {B U S : Finset V} (hp : 0 < p) (hq : 0 < q)
      (hGt : p < (board \ (B ∪ U)).card) (hLt : (board \ (B ∪ U)).card < p + q)
      (hSSub : S ⊆ board \ (B ∪ U)) (hSCard : S.card = p)
      (hWin : P (B ∪ S) (U ∪ ((board \ (B ∪ U)) \ S))) :
      BalancerWins p q board P B U
  | step {B U S : Finset V} (hp : 0 < p) (hq : 0 < q)
      (hAvail : p + q ≤ (board \ (B ∪ U)).card)
      (hSSub : S ⊆ board \ (B ∪ U)) (hSCard : S.card = p)
      (hNext : ∀ T ⊆ (board \ (B ∪ U)) \ S, T.card = q →
        BalancerWins p q board P (B ∪ S) (U ∪ T)) :
      BalancerWins p q board P B U

/-- Balancer wins the full `(p : q)`-game on `board` for objective `P` starting from `(∅, ∅)`. -/
def BalancerGameWins (p q : ℕ) (board : Finset V) (P : Finset V → Finset V → Prop) : Prop :=
  BalancerWins p q board P ∅ ∅

/-- Definitional unfolding of `BalancerGameWins`. -/
lemma balancerGameWins_def (p q : ℕ) (board : Finset V) (P : Finset V → Finset V → Prop) :
    BalancerGameWins p q board P = BalancerWins p q board P ∅ ∅ := by rfl

/-- Unfolding equivalence for `BalancerGameWins`. -/
@[simp, grind =]
theorem balancerGameWins_iff {p q : ℕ} {board : Finset V} {P : Finset V → Finset V → Prop} :
    BalancerGameWins p q board P ↔ BalancerWins p q board P ∅ ∅ := by rfl

private lemma final_balancer_partition {board B U : Finset V}
    (hB : B ⊆ board) (hU : U ⊆ board) (hDisj : Disjoint B U) :
    (B ∪ (board \ (B ∪ U))) ∪ U = board ∧ Disjoint (B ∪ (board \ (B ∪ U))) U := by
  refine ⟨Finset.Subset.antisymm
    (Finset.union_subset (Finset.union_subset hB Finset.sdiff_subset) hU) fun x hx ↦ ?_, ?_⟩
  · simp only [Finset.mem_union, Finset.mem_sdiff]; grind
  · rw [Finset.disjoint_left] at hDisj ⊢
    intro x hxBX hxU
    rcases Finset.mem_union.mp hxBX with hxB | hxX
    · exact hDisj hxB hxU
    · simp [hxU] at hxX

private lemma final_split_partition {board B U S : Finset V}
    (hB : B ⊆ board) (hU : U ⊆ board) (hDisj : Disjoint B U) (hSSub : S ⊆ board \ (B ∪ U)) :
    (B ∪ S) ∪ (U ∪ ((board \ (B ∪ U)) \ S)) = board ∧
      Disjoint (B ∪ S) (U ∪ ((board \ (B ∪ U)) \ S)) := by
  have hSub := step_preserves_partition_sub hB hU hDisj hSSub Finset.Subset.rfl
  refine ⟨Finset.Subset.antisymm (Finset.union_subset hSub.1 hSub.2.1) fun x hx ↦ ?_, hSub.2.2⟩
  simp only [Finset.mem_union, Finset.mem_sdiff]; grind

/-- Monotonicity of `BalancerWins` in the terminal objective `P`. -/
theorem BalancerWins.mono {p q : ℕ} {board : Finset V}
    {P Q : Finset V → Finset V → Prop} (hPQ : ∀ B U, P B U → Q B U)
    {B U : Finset V} (h : BalancerWins p q board P B U) :
    BalancerWins p q board Q B U := by
  induction h with
  | done hEmpty hWin => exact .done hEmpty (hPQ _ _ hWin)
  | final_balancer hp hq hPos hLe hWin => exact .final_balancer hp hq hPos hLe (hPQ _ _ hWin)
  | final_split hp hq hGt hLt hSSub hSCard hWin =>
    exact .final_split hp hq hGt hLt hSSub hSCard (hPQ _ _ hWin)
  | step hp hq hAvail hSSub hSCard _ ih =>
    exact .step hp hq hAvail hSSub hSCard fun T hTSub hTCard ↦ ih T hTSub hTCard

/-- Partition-aware monotonicity of `BalancerWins`: from any disjoint sub-partition `(B, U)` of
`board`, every terminal outcome `(B', U')` of the full game forms an exact disjoint partition
`B' ∪ U' = board`. -/
theorem BalancerWins.mono_partition {p q : ℕ} {board : Finset V}
    {P Q : Finset V → Finset V → Prop} {B U : Finset V}
    (h : BalancerWins p q board P B U)
    (hB : B ⊆ board) (hU : U ⊆ board) (hDisj : Disjoint B U)
    (hPQ : ∀ B' U', B ⊆ B' → U ⊆ U' → B' ∪ U' = board → Disjoint B' U' → P B' U' → Q B' U') :
    BalancerWins p q board Q B U := by
  induction h with
  | @done B' U' hEmpty hWin =>
    exact .done hEmpty (hPQ B' U' Finset.Subset.rfl Finset.Subset.rfl
      (union_eq_of_subset_of_sdiff_empty hB hU hEmpty) hDisj hWin)
  | @final_balancer B' U' hp hq hPos hLe hWin =>
    have hPart := final_balancer_partition hB hU hDisj
    exact .final_balancer hp hq hPos hLe
      (hPQ _ _ Finset.subset_union_left Finset.Subset.rfl hPart.1 hPart.2 hWin)
  | @final_split B' U' S hp hq hGt hLt hSSub hSCard hWin =>
    have hPart := final_split_partition hB hU hDisj hSSub
    exact .final_split hp hq hGt hLt hSSub hSCard
      (hPQ _ _ Finset.subset_union_left Finset.subset_union_left hPart.1 hPart.2 hWin)
  | @step B₀ U₀ S hp hq hAvail hSSub hSCard _ ih =>
    refine .step hp hq hAvail hSSub hSCard fun T hTSub hTCard ↦ ?_
    have hSub := step_preserves_partition_sub hB hU hDisj hSSub hTSub
    exact ih T hTSub hTCard hSub.1 hSub.2.1 hSub.2.2 fun B' U' hBB' hUU' hPart hD' hWin ↦
      hPQ B' U' (Finset.subset_union_left.trans hBB') (Finset.subset_union_left.trans hUU')
        hPart hD' hWin

/-- Monotonicity of `BalancerGameWins` in the terminal objective `P`. -/
theorem BalancerGameWins.mono {p q : ℕ} {board : Finset V}
    {P Q : Finset V → Finset V → Prop} (hPQ : ∀ B U, P B U → Q B U)
    (h : BalancerGameWins p q board P) :
    BalancerGameWins p q board Q := by
  exact BalancerWins.mono hPQ h

/-- Partition-aware monotonicity of `BalancerGameWins`: every terminal configuration `(B, U)` of
`BalancerGameWins` satisfies `B ∪ U = board` and `Disjoint B U`. -/
theorem BalancerGameWins.mono_partition {p q : ℕ} {board : Finset V}
    {P Q : Finset V → Finset V → Prop}
    (hPQ : ∀ B U, B ∪ U = board → Disjoint B U → P B U → Q B U)
    (h : BalancerGameWins p q board P) :
    BalancerGameWins p q board Q := by
  exact BalancerWins.mono_partition h (Finset.empty_subset _) (Finset.empty_subset _) (by simp)
    fun B U _ _ hPart hDisj hWin ↦ hPQ B U hPart hDisj hWin

/-- Invariant induction principle for `BalancerWins` on the full `(p : q)`-game. -/
theorem BalancerWins.of_invariant {p q : ℕ} (hp : 0 < p) (hq : 0 < q) {board : Finset V}
    {P Inv : Finset V → Finset V → Prop} {B₀ U₀ : Finset V}
    (hB₀ : B₀ ⊆ board) (hU₀ : U₀ ⊆ board) (hDisj₀ : Disjoint B₀ U₀) (hInit : Inv B₀ U₀)
    (hStep : ∀ B U, B ⊆ board → U ⊆ board → Disjoint B U →
      p + q ≤ (board \ (B ∪ U)).card → Inv B U →
      ∃ S ⊆ board \ (B ∪ U), S.card = p ∧
        ∀ T ⊆ (board \ (B ∪ U)) \ S, T.card = q → Inv (B ∪ S) (U ∪ T))
    (hDone : ∀ B U, B ∪ U = board → Disjoint B U → Inv B U → P B U)
    (hFinalBal : ∀ B U, B ⊆ board → U ⊆ board → Disjoint B U →
      (board \ (B ∪ U)).Nonempty → (board \ (B ∪ U)).card ≤ p → Inv B U →
      P (B ∪ (board \ (B ∪ U))) U)
    (hFinalSplit : ∀ B U, B ⊆ board → U ⊆ board → Disjoint B U →
      p < (board \ (B ∪ U)).card → (board \ (B ∪ U)).card < p + q → Inv B U →
      ∃ S ⊆ board \ (B ∪ U), S.card = p ∧ P (B ∪ S) (U ∪ ((board \ (B ∪ U)) \ S))) :
    BalancerWins p q board P B₀ U₀ := by
  suffices hAux : ∀ k B U, (board \ (B ∪ U)).card = k →
      B ⊆ board → U ⊆ board → Disjoint B U → Inv B U →
      BalancerWins p q board P B U from
    hAux _ B₀ U₀ rfl hB₀ hU₀ hDisj₀ hInit
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro B U hk hB hU hDisj hInv
    by_cases hk0 : k = 0
    · have hEmpty : board \ (B ∪ U) = ∅ := Finset.card_eq_zero.mp (hk.trans hk0)
      exact .done hEmpty (hDone B U (union_eq_of_subset_of_sdiff_empty hB hU hEmpty) hDisj hInv)
    · by_cases hLe : k ≤ p
      · have hPos : (board \ (B ∪ U)).Nonempty := Finset.card_pos.mp (by omega)
        have hLe' : (board \ (B ∪ U)).card ≤ p := hk ▸ hLe
        exact .final_balancer hp hq hPos hLe' (hFinalBal B U hB hU hDisj hPos hLe' hInv)
      · by_cases hLt : k < p + q
        · have hGt' : p < (board \ (B ∪ U)).card := by omega
          have hLt' : (board \ (B ∪ U)).card < p + q := hk ▸ hLt
          obtain ⟨S, hSSub, hSCard, hWin⟩ := hFinalSplit B U hB hU hDisj hGt' hLt' hInv
          exact .final_split hp hq hGt' hLt' hSSub hSCard hWin
        · have hAvail : p + q ≤ (board \ (B ∪ U)).card := by omega
          obtain ⟨S, hSSub, hSCard, hNextInv⟩ := hStep B U hB hU hDisj hAvail hInv
          refine .step hp hq hAvail hSSub hSCard fun T hTSub hTCard ↦ ?_
          have hSub := step_preserves_partition_sub hB hU hDisj hSSub hTSub
          have hRem := card_remaining_after_step hSSub hSCard hTSub hTCard
          exact ih (k - (p + q)) (by omega) (B ∪ S) (U ∪ T) (by rw [hRem, hk])
            hSub.1 hSub.2.1 hSub.2.2 (hNextInv T hTSub hTCard)

/-- Invariant induction principle for `BalancerGameWins` starting from `(∅, ∅)`. -/
theorem BalancerGameWins.of_invariant {p q : ℕ} (hp : 0 < p) (hq : 0 < q) {board : Finset V}
    {P Inv : Finset V → Finset V → Prop} (hInit : Inv ∅ ∅)
    (hStep : ∀ B U, B ⊆ board → U ⊆ board → Disjoint B U →
      p + q ≤ (board \ (B ∪ U)).card → Inv B U →
      ∃ S ⊆ board \ (B ∪ U), S.card = p ∧
        ∀ T ⊆ (board \ (B ∪ U)) \ S, T.card = q → Inv (B ∪ S) (U ∪ T))
    (hDone : ∀ B U, B ∪ U = board → Disjoint B U → Inv B U → P B U)
    (hFinalBal : ∀ B U, B ⊆ board → U ⊆ board → Disjoint B U →
      (board \ (B ∪ U)).Nonempty → (board \ (B ∪ U)).card ≤ p → Inv B U →
      P (B ∪ (board \ (B ∪ U))) U)
    (hFinalSplit : ∀ B U, B ⊆ board → U ⊆ board → Disjoint B U →
      p < (board \ (B ∪ U)).card → (board \ (B ∪ U)).card < p + q → Inv B U →
      ∃ S ⊆ board \ (B ∪ U), S.card = p ∧ P (B ∪ S) (U ∪ ((board \ (B ∪ U)) \ S))) :
    BalancerGameWins p q board P := by
  exact BalancerWins.of_invariant hp hq (Finset.empty_subset _) (Finset.empty_subset _)
    (by simp) hInit hStep hDone hFinalBal hFinalSplit

end FullGame

/-! ### Explicit deterministic strategy functions and equivalence theorems -/

section StrategyEquivalence

variable {V : Type*} [DecidableEq V]

/-- A deterministic state-based strategy for Balancer in the `(p : q)`-game on `board`: at any
claimed-vertex configuration `(B, U)`, `choose B U` selects a subset of the remaining unclaimed
vertices `X = board \ (B ∪ U)` of cardinality `min p |X|` (so it picks a `p`-subset whenever
`p ≤ |X|`, in particular during every complete round and `final_split` round, and claims all of `X`
when `|X| ≤ p`). -/
structure BalancerStrategy (p q : ℕ) (board : Finset V) where
  /-- Balancer's deterministic move selection at state `(B, U)`. -/
  choose : Finset V → Finset V → Finset V
  /-- Every chosen move consists exclusively of previously unclaimed vertices on `board`. -/
  choose_subset : ∀ B U : Finset V, choose B U ⊆ board \ (B ∪ U)
  /-- Balancer claims `min p |board \ (B ∪ U)|` vertices. -/
  choose_card : ∀ B U : Finset V, (choose B U).card = min p (board \ (B ∪ U)).card

namespace BalancerStrategy

/-- Whenever at least `p` unclaimed vertices remain on `board`, `σ.choose B U` has cardinality
`p`. -/
theorem choose_card_of_le {p q : ℕ} {board : Finset V} (σ : BalancerStrategy p q board)
    {B U : Finset V} (h : p ≤ (board \ (B ∪ U)).card) :
    (σ.choose B U).card = p := by
  rw [σ.choose_card, Nat.min_eq_left h]

/-- Whenever at most `p` unclaimed vertices remain on `board`, `σ.choose B U` claims the entire
remaining vertex set `board \ (B ∪ U)`. -/
theorem choose_eq_sdiff_of_le {p q : ℕ} {board : Finset V} (σ : BalancerStrategy p q board)
    {B U : Finset V} (h : (board \ (B ∪ U)).card ≤ p) :
    σ.choose B U = board \ (B ∪ U) := by
  apply Finset.eq_of_subset_of_card_le (σ.choose_subset B U)
  rw [σ.choose_card, Nat.min_eq_right h]

/-- Every `(p : q)`-game board admits at least one legal `BalancerStrategy`. -/
instance instNonempty (p q : ℕ) (board : Finset V) : Nonempty (BalancerStrategy p q board) := by
  classical
  have hEx : ∀ B U : Finset V,
      ∃ S ⊆ board \ (B ∪ U), S.card = min p (board \ (B ∪ U)).card :=
    fun B U ↦ Finset.exists_subset_card_eq (Nat.min_le_right p _)
  exact ⟨⟨fun B U ↦ Classical.choose (hEx B U),
    fun B U ↦ (Classical.choose_spec (hEx B U)).1,
    fun B U ↦ (Classical.choose_spec (hEx B U)).2⟩⟩

/-- Terminal states `(B', U')` reachable from `(B, U)` when Balancer plays according to `σ` in the
complete-round `(p : q)`-game against arbitrary legal `q`-subset responses by Unbalancer. -/
inductive ReachableCompleteTerminal {p q : ℕ} {board : Finset V}
    (σ : BalancerStrategy p q board) : Finset V → Finset V → Finset V → Finset V → Prop
  | terminal {B U : Finset V} (hEnd : (board \ (B ∪ U)).card < p + q) :
      σ.ReachableCompleteTerminal B U B U
  | step {B U T B' U' : Finset V}
      (hAvail : p + q ≤ (board \ (B ∪ U)).card)
      (hTSub : T ⊆ (board \ (B ∪ U)) \ σ.choose B U) (hTCard : T.card = q)
      (hNext : σ.ReachableCompleteTerminal (B ∪ σ.choose B U) (U ∪ T) B' U') :
      σ.ReachableCompleteTerminal B U B' U'

/-- Strategy `σ` guarantees terminal objective `P` in the complete-round `(p : q)`-game if `P`
holds at every terminal state reachable from `(∅, ∅)` under `σ`. -/
def GuaranteesComplete {p q : ℕ} {board : Finset V} (σ : BalancerStrategy p q board)
    (P : Finset V → Finset V → Prop) : Prop :=
  ∀ B U : Finset V, σ.ReachableCompleteTerminal ∅ ∅ B U → P B U

/-- Definitional unfolding of `BalancerStrategy.GuaranteesComplete`. -/
lemma guaranteesComplete_def {p q : ℕ} {board : Finset V} (σ : BalancerStrategy p q board)
    (P : Finset V → Finset V → Prop) :
    σ.GuaranteesComplete P = ∀ B U : Finset V, σ.ReachableCompleteTerminal ∅ ∅ B U → P B U := by rfl

/-- Terminal states `(B', U')` reachable from `(B, U)` when Balancer plays according to `σ` in the
full `(p : q)`-game (including a possible final incomplete round) against arbitrary legal responses
by Unbalancer. -/
inductive ReachableTerminal {p q : ℕ} {board : Finset V}
    (σ : BalancerStrategy p q board) : Finset V → Finset V → Finset V → Finset V → Prop
  | done {B U : Finset V} (hEmpty : board \ (B ∪ U) = ∅) :
      σ.ReachableTerminal B U B U
  | final_balancer {B U : Finset V}
      (hPos : (board \ (B ∪ U)).Nonempty) (hLe : (board \ (B ∪ U)).card ≤ p) :
      σ.ReachableTerminal B U (B ∪ σ.choose B U) U
  | final_split {B U : Finset V}
      (hGt : p < (board \ (B ∪ U)).card) (hLt : (board \ (B ∪ U)).card < p + q) :
      σ.ReachableTerminal B U (B ∪ σ.choose B U) (U ∪ ((board \ (B ∪ U)) \ σ.choose B U))
  | step {B U T B' U' : Finset V}
      (hAvail : p + q ≤ (board \ (B ∪ U)).card)
      (hTSub : T ⊆ (board \ (B ∪ U)) \ σ.choose B U) (hTCard : T.card = q)
      (hNext : σ.ReachableTerminal (B ∪ σ.choose B U) (U ∪ T) B' U') :
      σ.ReachableTerminal B U B' U'

/-- Strategy `σ` guarantees terminal objective `P` in the full `(p : q)`-game if `P` holds at every
terminal state reachable from `(∅, ∅)` under `σ`. -/
def Guarantees {p q : ℕ} {board : Finset V} (σ : BalancerStrategy p q board)
    (P : Finset V → Finset V → Prop) : Prop :=
  ∀ B U : Finset V, σ.ReachableTerminal ∅ ∅ B U → P B U

/-- Definitional unfolding of `BalancerStrategy.Guarantees`. -/
lemma guarantees_def {p q : ℕ} {board : Finset V} (σ : BalancerStrategy p q board)
    (P : Finset V → Finset V → Prop) :
    σ.Guarantees P = ∀ B U : Finset V, σ.ReachableTerminal ∅ ∅ B U → P B U := by rfl

/-- Every terminal state reached under `σ` in the full game from `(∅, ∅)` forms a disjoint
partition of `board`. -/
theorem ReachableTerminal.partition {p q : ℕ} {board : Finset V}
    {σ : BalancerStrategy p q board} {B U : Finset V}
    (h : σ.ReachableTerminal ∅ ∅ B U) :
    B ∪ U = board ∧ Disjoint B U := by
  suffices hAux : ∀ B₀ U₀ B U, σ.ReachableTerminal B₀ U₀ B U →
      B₀ ⊆ board → U₀ ⊆ board → Disjoint B₀ U₀ → B ∪ U = board ∧ Disjoint B U from
    hAux ∅ ∅ B U h (Finset.empty_subset _) (Finset.empty_subset _) (by simp)
  intro B₀ U₀ B U hr
  induction hr with
  | done hEmpty =>
    intro hB₀ hU₀ hDisj₀
    exact ⟨union_eq_of_subset_of_sdiff_empty hB₀ hU₀ hEmpty, hDisj₀⟩
  | final_balancer _ hLe =>
    intro hB₀ hU₀ hDisj₀
    rw [σ.choose_eq_sdiff_of_le hLe]
    exact final_balancer_partition hB₀ hU₀ hDisj₀
  | final_split _ _ =>
    intro hB₀ hU₀ hDisj₀
    exact final_split_partition hB₀ hU₀ hDisj₀ (σ.choose_subset _ _)
  | step _ hTSub _ _ ih =>
    intro hB₀ hU₀ hDisj₀
    have hSub := step_preserves_partition_sub hB₀ hU₀ hDisj₀ (σ.choose_subset _ _) hTSub
    exact ih hSub.1 hSub.2.1 hSub.2.2

end BalancerStrategy

private lemma exists_goodMove_complete {p q : ℕ} (board : Finset V)
    (P : Finset V → Finset V → Prop) (B U : Finset V) :
    ∃ S : Finset V,
      S ⊆ board \ (B ∪ U) ∧
      S.card = min p (board \ (B ∪ U)).card ∧
      (BalancerWinsComplete p q board P B U →
        p + q ≤ (board \ (B ∪ U)).card →
        ∀ T ⊆ (board \ (B ∪ U)) \ S, T.card = q →
          BalancerWinsComplete p q board P (B ∪ S) (U ∪ T)) := by
  by_cases hw : BalancerWinsComplete p q board P B U
  · by_cases hAvail : p + q ≤ (board \ (B ∪ U)).card
    · cases hw with
      | terminal hEnd => omega
      | @step _ _ S _ _ _ hSSub hSCard hNext =>
        refine ⟨S, hSSub, ?_, fun _ _ ↦ hNext⟩
        rw [hSCard, Nat.min_eq_left (by omega)]
    · obtain ⟨S, hSSub, hSCard⟩ :=
        Finset.exists_subset_card_eq (s := board \ (B ∪ U)) (Nat.min_le_right p _)
      exact ⟨S, hSSub, hSCard, fun _ hA ↦ (hAvail hA).elim⟩
  · obtain ⟨S, hSSub, hSCard⟩ :=
      Finset.exists_subset_card_eq (s := board \ (B ∪ U)) (Nat.min_le_right p _)
    exact ⟨S, hSSub, hSCard, fun hw' ↦ (hw hw').elim⟩

/-- Equivalence between the inductive complete-round winning predicate `BalancerWinsComplete` from
any state `(B₀, U₀)` and existence of an explicit deterministic `BalancerStrategy`. -/
theorem balancerWinsComplete_iff_exists_strategy {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (board : Finset V) (P : Finset V → Finset V → Prop) (B₀ U₀ : Finset V) :
    BalancerWinsComplete p q board P B₀ U₀ ↔
      ∃ σ : BalancerStrategy p q board,
        ∀ B U : Finset V, σ.ReachableCompleteTerminal B₀ U₀ B U → P B U := by
  constructor
  · intro hw₀
    classical
    let hEx := exists_goodMove_complete (p := p) (q := q) board P
    let σ : BalancerStrategy p q board :=
      ⟨fun B U ↦ Classical.choose (hEx B U),
       fun B U ↦ (Classical.choose_spec (hEx B U)).1,
       fun B U ↦ (Classical.choose_spec (hEx B U)).2.1⟩
    refine ⟨σ, ?_⟩
    suffices hRun : ∀ B₁ U₁ B U, σ.ReachableCompleteTerminal B₁ U₁ B U →
        BalancerWinsComplete p q board P B₁ U₁ → P B U from
      fun B U hr ↦ hRun B₀ U₀ B U hr hw₀
    intro B₁ U₁ B U hr
    induction hr with
    | terminal hEnd =>
      intro hw
      cases hw with
      | terminal _ hWin => exact hWin
      | step _ _ hAvail _ _ _ => omega
    | @step B₁ U₁ T B U hAvail hTSub hTCard _ ih =>
      intro hw
      exact ih ((Classical.choose_spec (hEx B₁ U₁)).2.2 hw hAvail T hTSub hTCard)
  · rintro ⟨σ, hGuar⟩
    suffices hAux : ∀ k B₁ U₁, (board \ (B₁ ∪ U₁)).card = k →
        (∀ B U, σ.ReachableCompleteTerminal B₁ U₁ B U → P B U) →
        BalancerWinsComplete p q board P B₁ U₁ from
      hAux _ B₀ U₀ rfl hGuar
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro B₁ U₁ hk hG
      by_cases hEnd : k < p + q
      · have hEnd' : (board \ (B₁ ∪ U₁)).card < p + q := hk ▸ hEnd
        exact .terminal hEnd' (hG B₁ U₁ (.terminal hEnd'))
      · have hAvail : p + q ≤ (board \ (B₁ ∪ U₁)).card := by omega
        have hSCard : (σ.choose B₁ U₁).card = p := σ.choose_card_of_le (by omega)
        refine .step hp hq hAvail (σ.choose_subset B₁ U₁) hSCard fun T hTSub hTCard ↦ ?_
        have hRem := card_remaining_after_step (σ.choose_subset B₁ U₁) hSCard hTSub hTCard
        exact ih (k - (p + q)) (by omega) (B₁ ∪ σ.choose B₁ U₁) (U₁ ∪ T) (by rw [hRem, hk])
          fun B U hr ↦ hG B U (.step hAvail hTSub hTCard hr)

/-- Balancer wins the complete-round `(p : q)`-game on `board` (`0 < p`, `0 < q`) if and only if
there exists a deterministic `BalancerStrategy` guaranteeing `P` at all reachable complete-game
terminal states. -/
theorem balancerComplete_iff_exists_strategy {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (board : Finset V) (P : Finset V → Finset V → Prop) :
    BalancerComplete p q board P ↔
      ∃ σ : BalancerStrategy p q board, σ.GuaranteesComplete P := by
  exact balancerWinsComplete_iff_exists_strategy hp hq board P ∅ ∅

private lemma exists_goodMove_full {p q : ℕ} (hp : 0 < p) (board : Finset V)
    (P : Finset V → Finset V → Prop) (B U : Finset V) :
    ∃ S : Finset V,
      S ⊆ board \ (B ∪ U) ∧
      S.card = min p (board \ (B ∪ U)).card ∧
      (BalancerWins p q board P B U →
        ((p < (board \ (B ∪ U)).card ∧ (board \ (B ∪ U)).card < p + q →
            P (B ∪ S) (U ∪ ((board \ (B ∪ U)) \ S))) ∧
         (p + q ≤ (board \ (B ∪ U)).card →
            ∀ T ⊆ (board \ (B ∪ U)) \ S, T.card = q →
              BalancerWins p q board P (B ∪ S) (U ∪ T)))) := by
  by_cases hw : BalancerWins p q board P B U
  · by_cases hAvail : p + q ≤ (board \ (B ∪ U)).card
    · cases hw with
      | done hEmpty =>
        have h0 : (board \ (B ∪ U)).card = 0 := Finset.card_eq_zero.mpr hEmpty; omega
      | final_balancer _ _ _ hLe _ => omega
      | final_split _ _ _ hLt _ _ _ => omega
      | @step _ _ S _ _ _ hSSub hSCard hNext =>
        refine ⟨S, hSSub, ?_, fun _ ↦ ⟨fun _ ↦ by omega, fun _ ↦ hNext⟩⟩
        rw [hSCard, Nat.min_eq_left (by omega)]
    · by_cases hGt : p < (board \ (B ∪ U)).card
      · cases hw with
        | done hEmpty =>
          have h0 : (board \ (B ∪ U)).card = 0 := Finset.card_eq_zero.mpr hEmpty; omega
        | final_balancer _ _ _ hLe _ => omega
        | @final_split _ _ S _ _ _ _ hSSub hSCard hWin =>
          refine ⟨S, hSSub, ?_, fun _ ↦ ⟨fun _ ↦ hWin, fun hA ↦ (hAvail hA).elim⟩⟩
          rw [hSCard, Nat.min_eq_left (by omega)]
        | step _ _ hA _ _ _ => exact (hAvail hA).elim
      · obtain ⟨S, hSSub, hSCard⟩ :=
          Finset.exists_subset_card_eq (s := board \ (B ∪ U)) (Nat.min_le_right p _)
        exact ⟨S, hSSub, hSCard, fun _ ↦ ⟨fun h ↦ (hGt h.1).elim, fun hA ↦ (hAvail hA).elim⟩⟩
  · obtain ⟨S, hSSub, hSCard⟩ :=
      Finset.exists_subset_card_eq (s := board \ (B ∪ U)) (Nat.min_le_right p _)
    exact ⟨S, hSSub, hSCard, fun hw' ↦ (hw hw').elim⟩

/-- Equivalence between the inductive full-game winning predicate `BalancerWins` from `(B₀, U₀)`
and existence of an explicit deterministic `BalancerStrategy`. -/
theorem balancerWins_iff_exists_strategy {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (board : Finset V) (P : Finset V → Finset V → Prop) (B₀ U₀ : Finset V) :
    BalancerWins p q board P B₀ U₀ ↔
      ∃ σ : BalancerStrategy p q board,
        ∀ B U : Finset V, σ.ReachableTerminal B₀ U₀ B U → P B U := by
  constructor
  · intro hw₀
    classical
    let hEx := exists_goodMove_full (q := q) hp board P
    let σ : BalancerStrategy p q board :=
      ⟨fun B U ↦ Classical.choose (hEx B U),
       fun B U ↦ (Classical.choose_spec (hEx B U)).1,
       fun B U ↦ (Classical.choose_spec (hEx B U)).2.1⟩
    refine ⟨σ, ?_⟩
    suffices hRun : ∀ B₁ U₁ B U, σ.ReachableTerminal B₁ U₁ B U →
        BalancerWins p q board P B₁ U₁ → P B U from
      fun B U hr ↦ hRun B₀ U₀ B U hr hw₀
    intro B₁ U₁ B U hr
    induction hr with
    | @done B₁ U₁ hEmpty =>
      intro hw
      have h0 : (board \ (B₁ ∪ U₁)).card = 0 := Finset.card_eq_zero.mpr hEmpty
      cases hw with
      | done _ hWin => exact hWin
      | final_balancer _ _ hPos _ _ => exact absurd (Finset.card_pos.mpr hPos) (by omega)
      | final_split _ _ hGt _ _ _ _ => omega
      | step _ _ hAvail _ _ _ => omega
    | @final_balancer B₁ U₁ hPos hLe =>
      intro hw
      have hPos' : 0 < (board \ (B₁ ∪ U₁)).card := Finset.card_pos.mpr hPos
      cases hw with
      | done hEmpty =>
        have h0 : (board \ (B₁ ∪ U₁)).card = 0 := Finset.card_eq_zero.mpr hEmpty
        omega
      | final_balancer _ _ _ _ hWin => simpa [σ.choose_eq_sdiff_of_le hLe] using hWin
      | final_split _ _ hGt _ _ _ _ => omega
      | step _ _ hAvail _ _ _ => omega
    | @final_split B₁ U₁ hGt hLt =>
      intro hw
      exact ((Classical.choose_spec (hEx B₁ U₁)).2.2 hw).1 ⟨hGt, hLt⟩
    | @step B₁ U₁ T B U hAvail hTSub hTCard _ ih =>
      intro hw
      exact ih (((Classical.choose_spec (hEx B₁ U₁)).2.2 hw).2 hAvail T hTSub hTCard)
  · rintro ⟨σ, hGuar⟩
    suffices hAux : ∀ k B₁ U₁, (board \ (B₁ ∪ U₁)).card = k →
        (∀ B U, σ.ReachableTerminal B₁ U₁ B U → P B U) →
        BalancerWins p q board P B₁ U₁ from
      hAux _ B₀ U₀ rfl hGuar
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro B₁ U₁ hk hG
      by_cases hk0 : k = 0
      · have hEmpty : board \ (B₁ ∪ U₁) = ∅ := Finset.card_eq_zero.mp (hk.trans hk0)
        exact .done hEmpty (hG B₁ U₁ (.done hEmpty))
      · by_cases hLe : k ≤ p
        · have hPos : (board \ (B₁ ∪ U₁)).Nonempty := Finset.card_pos.mp (by omega)
          have hLe' : (board \ (B₁ ∪ U₁)).card ≤ p := hk ▸ hLe
          have hWin := hG (B₁ ∪ σ.choose B₁ U₁) U₁ (.final_balancer hPos hLe')
          rw [σ.choose_eq_sdiff_of_le hLe'] at hWin
          exact .final_balancer hp hq hPos hLe' hWin
        · by_cases hLt : k < p + q
          · have hGt' : p < (board \ (B₁ ∪ U₁)).card := by omega
            have hLt' : (board \ (B₁ ∪ U₁)).card < p + q := hk ▸ hLt
            have hSCard : (σ.choose B₁ U₁).card = p := σ.choose_card_of_le (by omega)
            exact .final_split hp hq hGt' hLt' (σ.choose_subset B₁ U₁) hSCard
              (hG _ _ (.final_split hGt' hLt'))
          · have hAvail : p + q ≤ (board \ (B₁ ∪ U₁)).card := by omega
            have hSCard : (σ.choose B₁ U₁).card = p := σ.choose_card_of_le (by omega)
            refine .step hp hq hAvail (σ.choose_subset B₁ U₁) hSCard fun T hTSub hTCard ↦ ?_
            have hRem := card_remaining_after_step (σ.choose_subset B₁ U₁) hSCard hTSub hTCard
            exact ih (k - (p + q)) (by omega) (B₁ ∪ σ.choose B₁ U₁) (U₁ ∪ T) (by rw [hRem, hk])
              fun B U hr ↦ hG B U (.step hAvail hTSub hTCard hr)

/-- Balancer wins the full `(p : q)`-game on `board` (`0 < p`, `0 < q`) if and only if there exists
a deterministic `BalancerStrategy` guaranteeing `P` at all reachable terminal states. -/
theorem balancerGameWins_iff_exists_strategy {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (board : Finset V) (P : Finset V → Finset V → Prop) :
    BalancerGameWins p q board P ↔
      ∃ σ : BalancerStrategy p q board, σ.Guarantees P := by
  exact balancerWins_iff_exists_strategy hp hq board P ∅ ∅

end StrategyEquivalence

/-! ### Divisibility and incomplete-round bridges -/

section Bridges

variable {V : Type*} [DecidableEq V]

/-- From any configuration `(B, U)` where `(p + q)` divides `(board \ (B ∪ U)).card` (`0 < p`,
`0 < q`), the complete-round game and the full game have identical winning states. -/
theorem balancerWinsComplete_iff_balancerWins_of_dvd {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    {board B U : Finset V} (hdvd : (p + q) ∣ (board \ (B ∪ U)).card)
    (P : Finset V → Finset V → Prop) :
    BalancerWinsComplete p q board P B U ↔ BalancerWins p q board P B U := by
  constructor
  · intro hw
    induction hw with
    | @terminal B' U' hEnd hWin =>
      have hZero : (board \ (B' ∪ U')).card = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hEnd
      exact .done (Finset.card_eq_zero.mp hZero) hWin
    | step hp hq hAvail hSSub hSCard _ ih =>
      refine .step hp hq hAvail hSSub hSCard fun T hTSub hTCard ↦ ih T hTSub hTCard ?_
      rw [card_remaining_after_step hSSub hSCard hTSub hTCard]
      exact Nat.dvd_sub hdvd (dvd_refl _)
  · intro hw
    induction hw with
    | @done B' U' hEmpty hWin =>
      have hEnd : (board \ (B' ∪ U')).card < p + q := by rw [hEmpty, Finset.card_empty]; omega
      exact .terminal hEnd hWin
    | @final_balancer B' U' _ _ hPos hLe _ =>
      have hPos' : 0 < (board \ (B' ∪ U')).card := Finset.card_pos.mpr hPos
      have hZero := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
      omega
    | final_split _ _ hGt hLt _ _ _ =>
      have hZero := Nat.eq_zero_of_dvd_of_lt hdvd hLt
      omega
    | step hp hq hAvail hSSub hSCard _ ih =>
      refine .step hp hq hAvail hSSub hSCard fun T hTSub hTCard ↦ ih T hTSub hTCard ?_
      rw [card_remaining_after_step hSSub hSCard hTSub hTCard]
      exact Nat.dvd_sub hdvd (dvd_refl _)

/-- When `(p + q) ∣ board.card` (`0 < p`, `0 < q`), the complete-round game `BalancerComplete` is
equivalent to the full game `BalancerGameWins`. -/
theorem balancerComplete_iff_balancerGameWins_of_dvd {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    {board : Finset V} (hdvd : (p + q) ∣ board.card)
    (P : Finset V → Finset V → Prop) :
    BalancerComplete p q board P ↔ BalancerGameWins p q board P := by
  apply balancerWinsComplete_iff_balancerWins_of_dvd hp hq _ P
  simpa using hdvd

/-- Incomplete-round bridge: if `0 < p`, `0 < q`, `(B, U)` is a disjoint sub-partition of `board`,
and Balancer wins the complete-round game for an intermediate objective `P'` such that extending
any complete-round terminal configuration `(B₀, U₀)` to an exact partition `(B₁, U₁)` of `board`
with `|B₁ \ B₀| ≤ p` and `|U₁ \ U₀| < q` implies `P B₁ U₁`, then Balancer wins the full game for
`P` from `(B, U)`. -/
theorem balancerWins_of_balancerWinsComplete {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    {board : Finset V} {P' P : Finset V → Finset V → Prop} {B U : Finset V}
    (hB : B ⊆ board) (hU : U ⊆ board) (hDisj : Disjoint B U)
    (hw : BalancerWinsComplete p q board P' B U)
    (hBridge : ∀ ⦃B₀ U₀ B₁ U₁ : Finset V⦄, P' B₀ U₀ → B₀ ⊆ B₁ → U₀ ⊆ U₁ →
      B₁ ∪ U₁ = board → Disjoint B₁ U₁ → (B₁ \ B₀).card ≤ p → (U₁ \ U₀).card < q → P B₁ U₁) :
    BalancerWins p q board P B U := by
  induction hw with
  | @terminal B₀ U₀ hEnd hWin =>
    by_cases hX0 : (board \ (B₀ ∪ U₀)).card = 0
    · have hEmpty : board \ (B₀ ∪ U₀) = ∅ := Finset.card_eq_zero.mp hX0
      have hPart := union_eq_of_subset_of_sdiff_empty hB hU hEmpty
      exact .done hEmpty (hBridge hWin Finset.Subset.rfl Finset.Subset.rfl hPart hDisj
        (by simp) (by simpa using hq))
    · by_cases hLe : (board \ (B₀ ∪ U₀)).card ≤ p
      · have hPos : (board \ (B₀ ∪ U₀)).Nonempty := Finset.card_pos.mp (by omega)
        have hPart := final_balancer_partition hB hU hDisj
        have hDisjBX : Disjoint B₀ (board \ (B₀ ∪ U₀)) :=
          Finset.disjoint_left.mpr fun x hxB hxX ↦ by simp [hxB] at hxX
        refine .final_balancer hp hq hPos hLe
          (hBridge hWin Finset.subset_union_left Finset.Subset.rfl hPart.1 hPart.2 ?_
            (by simpa using hq))
        rw [Finset.union_sdiff_cancel_left hDisjBX]; exact hLe
      · have hGt : p < (board \ (B₀ ∪ U₀)).card := by omega
        obtain ⟨S, hSSub, hSCard⟩ :=
          Finset.exists_subset_card_eq (s := board \ (B₀ ∪ U₀)) (by omega : p ≤ _)
        have hPart := final_split_partition hB hU hDisj hSSub
        have hDisjBS : Disjoint B₀ S := Finset.disjoint_left.mpr fun x hxB hxS ↦ by
          have hxX := hSSub hxS; simp [hxB] at hxX
        have hDisjUX : Disjoint U₀ ((board \ (B₀ ∪ U₀)) \ S) :=
          Finset.disjoint_left.mpr fun x hxU hxXS ↦ by simp [hxU] at hxXS
        refine .final_split hp hq hGt hEnd hSSub hSCard
          (hBridge hWin Finset.subset_union_left Finset.subset_union_left hPart.1 hPart.2 ?_ ?_)
        · rw [Finset.union_sdiff_cancel_left hDisjBS, hSCard]
        · rw [Finset.union_sdiff_cancel_left hDisjUX, Finset.card_sdiff_of_subset hSSub, hSCard]
          omega
  | @step B₀ U₀ S _ _ hAvail hSSub hSCard _ ih =>
    refine .step hp hq hAvail hSSub hSCard fun T hTSub hTCard ↦ ?_
    have hSub := step_preserves_partition_sub hB hU hDisj hSSub hTSub
    exact ih T hTSub hTCard hSub.1 hSub.2.1 hSub.2.2

/-- Initial-state form of the incomplete-round bridge from `BalancerComplete` to
`BalancerGameWins`. -/
theorem balancerGameWins_of_balancerComplete {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    {board : Finset V} {P' P : Finset V → Finset V → Prop}
    (hw : BalancerComplete p q board P')
    (hBridge : ∀ ⦃B₀ U₀ B₁ U₁ : Finset V⦄, P' B₀ U₀ → B₀ ⊆ B₁ → U₀ ⊆ U₁ →
      B₁ ∪ U₁ = board → Disjoint B₁ U₁ → (B₁ \ B₀).card ≤ p → (U₁ \ U₀).card < q → P B₁ U₁) :
    BalancerGameWins p q board P := by
  exact balancerWins_of_balancerWinsComplete hp hq (Finset.empty_subset _) (Finset.empty_subset _)
    (by simp) hw hBridge

end Bridges

/-! ### Signed biased edge discrepancy `D_e` -/

section Discrepancy

variable {V : Type*} [DecidableEq V]

/-- The signed `(p : q)`-biased discrepancy `D_e = q |B ∩ e| - p |U ∩ e|` of a finite set `e` with
respect to claimed vertex sets `B` (Balancer) and `U` (Unbalancer). -/
def edgeDiscrepancy (p q : ℕ) (B U e : Finset V) : ℤ :=
  (q : ℤ) * (B ∩ e).card - (p : ℤ) * (U ∩ e).card

/-- Definitional unfolding of `edgeDiscrepancy`. -/
lemma edgeDiscrepancy_def (p q : ℕ) (B U e : Finset V) :
    edgeDiscrepancy p q B U e = (q : ℤ) * (B ∩ e).card - (p : ℤ) * (U ∩ e).card := by rfl

/-- At the start of the game `(∅, ∅)`, every edge has discrepancy `0`. -/
@[simp, grind =]
theorem edgeDiscrepancy_empty_claims (p q : ℕ) (e : Finset V) :
    edgeDiscrepancy p q ∅ ∅ e = 0 := by
  simp [edgeDiscrepancy]

/-- An empty edge always has discrepancy `0`. -/
@[simp, grind =]
theorem edgeDiscrepancy_empty_edge (p q : ℕ) (B U : Finset V) :
    edgeDiscrepancy p q B U ∅ = 0 := by
  simp [edgeDiscrepancy]

/-- In the unbiased `(1 : 1)`-game, `edgeDiscrepancy 1 1 B U e = |B ∩ e| - |U ∩ e|`. -/
@[simp]
theorem edgeDiscrepancy_one_one (B U e : Finset V) :
    edgeDiscrepancy 1 1 B U e = ((B ∩ e).card : ℤ) - ((U ∩ e).card : ℤ) := by
  simp [edgeDiscrepancy]

/-- Single-step update formula for `edgeDiscrepancy`: claiming disjoint sets `S` (Balancer) and `T`
(Unbalancer) changes `D_e` by `q |S ∩ e| - p |T ∩ e|`. -/
theorem edgeDiscrepancy_union (p q : ℕ) {B U S T : Finset V}
    (hBS : Disjoint B S) (hUT : Disjoint U T) (e : Finset V) :
    edgeDiscrepancy p q (B ∪ S) (U ∪ T) e =
      edgeDiscrepancy p q B U e + (q : ℤ) * (S ∩ e).card - (p : ℤ) * (T ∩ e).card := by
  have hBSe : Disjoint (B ∩ e) (S ∩ e) :=
    hBS.mono Finset.inter_subset_left Finset.inter_subset_left
  have hUTe : Disjoint (U ∩ e) (T ∩ e) :=
    hUT.mono Finset.inter_subset_left Finset.inter_subset_left
  rw [edgeDiscrepancy_def, edgeDiscrepancy_def, Finset.union_inter_distrib_right,
    Finset.union_inter_distrib_right, Finset.card_union_of_disjoint hBSe,
    Finset.card_union_of_disjoint hUTe]
  push_cast; ring

/-- Extension formula for `edgeDiscrepancy` when `B₀ ⊆ B₁` and `U₀ ⊆ U₁`. -/
theorem edgeDiscrepancy_of_subset (p q : ℕ) {B₀ B₁ U₀ U₁ : Finset V}
    (hB : B₀ ⊆ B₁) (hU : U₀ ⊆ U₁) (e : Finset V) :
    edgeDiscrepancy p q B₁ U₁ e =
      edgeDiscrepancy p q B₀ U₀ e +
        (q : ℤ) * ((B₁ \ B₀) ∩ e).card - (p : ℤ) * ((U₁ \ U₀) ∩ e).card := by
  conv_lhs => rw [← Finset.union_sdiff_of_subset hB, ← Finset.union_sdiff_of_subset hU]
  exact edgeDiscrepancy_union p q Finset.disjoint_sdiff Finset.disjoint_sdiff e

/-- Perturbation bounds on `edgeDiscrepancy` across a final incomplete round where Balancer claims
at most `p` additional vertices and Unbalancer claims fewer than `q` additional vertices. -/
theorem edgeDiscrepancy_perturbation_bounds {p q : ℕ} (hq : 0 < q)
    {B₀ B₁ U₀ U₁ : Finset V} (hB : B₀ ⊆ B₁) (hU : U₀ ⊆ U₁)
    (hBCard : (B₁ \ B₀).card ≤ p) (hUCard : (U₁ \ U₀).card < q) (e : Finset V) :
    edgeDiscrepancy p q B₀ U₀ e - (p : ℤ) * ((q - 1 : ℕ) : ℤ) ≤ edgeDiscrepancy p q B₁ U₁ e ∧
      edgeDiscrepancy p q B₁ U₁ e ≤ edgeDiscrepancy p q B₀ U₀ e + (p : ℤ) * (q : ℤ) := by
  have hBe : ((B₁ \ B₀) ∩ e).card ≤ p :=
    (Finset.card_le_card Finset.inter_subset_left).trans hBCard
  have hUe : ((U₁ \ U₀) ∩ e).card ≤ q - 1 := by
    have h1 := Finset.card_le_card (s := (U₁ \ U₀) ∩ e) Finset.inter_subset_left; omega
  rw [edgeDiscrepancy_of_subset p q hB hU e]
  have hMulB : (q : ℤ) * ((B₁ \ B₀) ∩ e).card ≤ (p : ℤ) * (q : ℤ) :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hBe) (Nat.cast_nonneg q)).trans_eq (mul_comm _ _)
  have hMulU : (p : ℤ) * ((U₁ \ U₀) ∩ e).card ≤ (p : ℤ) * ((q - 1 : ℕ) : ℤ) :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hUe) (Nat.cast_nonneg p)
  have hNonnegB : 0 ≤ (q : ℤ) * ((B₁ \ B₀) ∩ e).card :=
    mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hNonnegU : 0 ≤ (p : ℤ) * ((U₁ \ U₀) ∩ e).card :=
    mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  constructor <;> omega

/-- Partition identity for `edgeDiscrepancy`: when `B ∪ U = board` is a disjoint partition of
`board` and `e ⊆ board`, `q |B ∩ e| - p |U ∩ e| = (p + q) |B ∩ e| - p |e|`. -/
theorem edgeDiscrepancy_eq_sub_mul_card (p q : ℕ) {board B U e : Finset V}
    (hPart : B ∪ U = board) (hDisj : Disjoint B U) (he : e ⊆ board) :
    edgeDiscrepancy p q B U e = ((p + q : ℕ) : ℤ) * (B ∩ e).card - (p : ℤ) * e.card := by
  have heEq : (B ∩ e) ∪ (U ∩ e) = e := by
    rw [← Finset.union_inter_distrib_right, hPart, Finset.inter_eq_right.mpr he]
  have hDisjE : Disjoint (B ∩ e) (U ∩ e) :=
    hDisj.mono Finset.inter_subset_left Finset.inter_subset_left
  have hCard : e.card = (B ∩ e).card + (U ∩ e).card := by
    conv_lhs => rw [← heEq]
    exact Finset.card_union_of_disjoint hDisjE
  rw [edgeDiscrepancy_def, hCard]
  push_cast; ring

/-- Dividing `edgeDiscrepancy p q B U e` by `p + q` on a partition of `board` gives Balancer's
exact share deviation `|B ∩ e| - (p / (p + q)) |e|`. -/
theorem cast_edgeDiscrepancy_div_eq {p q : ℕ} (hpq : 0 < p + q) {board B U e : Finset V}
    (hPart : B ∪ U = board) (hDisj : Disjoint B U) (he : e ⊆ board) :
    (edgeDiscrepancy p q B U e : ℝ) / ((p : ℝ) + (q : ℝ)) =
      ((B ∩ e).card : ℝ) - (p : ℝ) / ((p : ℝ) + (q : ℝ)) * (e.card : ℝ) := by
  have hpqR : ((p : ℝ) + (q : ℝ)) ≠ 0 := by exact_mod_cast hpq.ne'
  rw [edgeDiscrepancy_eq_sub_mul_card p q hPart hDisj he]
  push_cast
  rw [sub_div, mul_div_cancel_left₀ _ hpqR, mul_div_right_comm]

/-- Equivalence between two-sided bounds `-L⁻ ≤ D_e ≤ L⁺` on `edgeDiscrepancy` and normalized
density-deviation bounds `-(L⁻ / (p + q)) ≤ |B ∩ e| - (p / (p + q)) |e| ≤ L⁺ / (p + q)` when
`B ∪ U = board` is a disjoint partition and `0 < p + q`. -/
theorem edgeDiscrepancy_bounds_iff_density_bounds {p q : ℕ} (hpq : 0 < p + q)
    {board B U e : Finset V} (hPart : B ∪ U = board) (hDisj : Disjoint B U) (he : e ⊆ board)
    (Lminus Lplus : ℝ) :
    (-Lminus ≤ (edgeDiscrepancy p q B U e : ℝ) ∧
        (edgeDiscrepancy p q B U e : ℝ) ≤ Lplus) ↔
      (-(Lminus / ((p : ℝ) + (q : ℝ))) ≤
          ((B ∩ e).card : ℝ) - (p : ℝ) / ((p : ℝ) + (q : ℝ)) * (e.card : ℝ) ∧
        ((B ∩ e).card : ℝ) - (p : ℝ) / ((p : ℝ) + (q : ℝ)) * (e.card : ℝ) ≤
          Lplus / ((p : ℝ) + (q : ℝ))) := by
  have hpqPos : (0 : ℝ) < (p : ℝ) + (q : ℝ) := by exact_mod_cast hpq
  rw [← cast_edgeDiscrepancy_div_eq hpq hPart hDisj he]
  constructor
  · rintro ⟨hLow, hHigh⟩
    refine ⟨?_, div_le_div_of_nonneg_right hHigh hpqPos.le⟩
    rw [← neg_div]; exact div_le_div_of_nonneg_right hLow hpqPos.le
  · rintro ⟨hLow, hHigh⟩
    rw [← neg_div] at hLow
    exact ⟨(div_le_div_iff_of_pos_right hpqPos).mp hLow,
      (div_le_div_iff_of_pos_right hpqPos).mp hHigh⟩

end Discrepancy

/-! ### Hypergraph specializations (`Hypergraph V`) -/

section HypergraphGame

variable {V : Type*}

/-- The cardinality of the finite vertex board `hV.toFinset` of a hypergraph `H` equals
`H.order`. -/
@[simp]
theorem card_vertexFinset_eq_order (H : Hypergraph V) (hV : V(H).Finite) :
    hV.toFinset.card = H.order :=
  (Set.ncard_eq_toFinset_card V(H) hV).symm

/-- Finite-set representation of the hyperedge family `E(H)` of a hypergraph `H` with finite vertex
set `hV : V(H).Finite`. -/
noncomputable def hyperedgeFinsets (H : Hypergraph V) (hV : V(H).Finite) : Finset (Finset V) :=
  @Finset.filter (Finset V) (fun e : Finset V ↦ (e : Set V) ∈ E(H))
    (Classical.decPred _) hV.toFinset.powerset

/-- A finset `e` belongs to `hyperedgeFinsets H hV` if and only if `(e : Set V) ∈ E(H)`. -/
@[simp, grind =]
theorem mem_hyperedgeFinsets_iff {H : Hypergraph V} {hV : V(H).Finite} {e : Finset V} :
    e ∈ hyperedgeFinsets H hV ↔ (e : Set V) ∈ E(H) := by
  simp only [hyperedgeFinsets, @Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_powerset]
  exact ⟨fun h ↦ h.2, fun he ↦ ⟨fun _ hx ↦ (hV.mem_toFinset).mpr
    (H.mem_vertexSet_of_mem_edgeSet he hx), he⟩⟩

/-- Every finset hyperedge in `hyperedgeFinsets H hV` is a subset of `hV.toFinset`. -/
theorem subset_toFinset_of_mem_hyperedgeFinsets {H : Hypergraph V} {hV : V(H).Finite}
    {e : Finset V} (he : e ∈ hyperedgeFinsets H hV) :
    e ⊆ hV.toFinset :=
  fun _ hx ↦ (hV.mem_toFinset).mpr
    (H.mem_vertexSet_of_mem_edgeSet (mem_hyperedgeFinsets_iff.mp he) hx)

/-- The number of finset hyperedges in `hyperedgeFinsets H hV` equals `H.size`. -/
@[simp]
theorem card_hyperedgeFinsets (H : Hypergraph V) (hV : V(H).Finite) :
    (hyperedgeFinsets H hV).card = H.size := by
  have hImg : E(H) =
      (fun e : Finset V ↦ (e : Set V)) '' (hyperedgeFinsets H hV : Set (Finset V)) := by
    ext s
    simp only [Set.mem_image, Finset.mem_coe, mem_hyperedgeFinsets_iff]
    refine ⟨fun hs ↦ ?_, fun ⟨_, he, hEq⟩ ↦ hEq ▸ he⟩
    have hsf : s.Finite := H.finite_of_mem_edgeSet hV hs
    exact ⟨hsf.toFinset, by simpa using hs, Set.Finite.coe_toFinset hsf⟩
  rw [Hypergraph.size_def, hImg, Set.ncard_image_of_injective _ Finset.coe_injective,
    Set.ncard_coe_finset]

/-- In a hypergraph satisfying `H.HasNonemptyEdges`, every `e ∈ hyperedgeFinsets H hV` is
nonempty. -/
theorem nonempty_of_mem_hyperedgeFinsets {H : Hypergraph V} {hV : V(H).Finite}
    (hne : H.HasNonemptyEdges) {e : Finset V} (he : e ∈ hyperedgeFinsets H hV) :
    e.Nonempty :=
  Finset.coe_nonempty.mp (hne (e : Set V) (mem_hyperedgeFinsets_iff.mp he))

/-- In a hypergraph satisfying `H.HasNonemptyEdges`, every `e ∈ hyperedgeFinsets H hV` has positive
cardinality. -/
theorem card_pos_of_mem_hyperedgeFinsets {H : Hypergraph V} {hV : V(H).Finite}
    (hne : H.HasNonemptyEdges) {e : Finset V} (he : e ∈ hyperedgeFinsets H hV) :
    0 < e.card :=
  Finset.card_pos.mpr (nonempty_of_mem_hyperedgeFinsets hne he)

/-- In an `r`-uniform hypergraph `H.IsUniform r`, every `e ∈ hyperedgeFinsets H hV` has cardinality
`r`. -/
theorem card_eq_of_isUniform_of_mem_hyperedgeFinsets {H : Hypergraph V} {hV : V(H).Finite} {r : ℕ}
    (hu : H.IsUniform r) {e : Finset V} (he : e ∈ hyperedgeFinsets H hV) :
    e.card = r := by
  rw [← Set.ncard_coe_finset]
  exact hu.ncard_eq (mem_hyperedgeFinsets_iff.mp he)

section DecidableVertices

variable [DecidableEq V]

/-- Complete-round `(p : q)`-game winning predicate for Balancer on a hypergraph `H` with finite
vertex set `hV : V(H).Finite`. -/
def HypergraphBalancerComplete (p q : ℕ) (H : Hypergraph V) (hV : V(H).Finite)
    (P : Finset V → Finset V → Prop) : Prop :=
  BalancerComplete p q hV.toFinset P

/-- Definitional unfolding of `HypergraphBalancerComplete`. -/
lemma hypergraphBalancerComplete_def (p q : ℕ) (H : Hypergraph V) (hV : V(H).Finite)
    (P : Finset V → Finset V → Prop) :
    HypergraphBalancerComplete p q H hV P = BalancerComplete p q hV.toFinset P := by rfl

/-- Unfolding equivalence for `HypergraphBalancerComplete`. -/
@[simp, grind =]
theorem hypergraphBalancerComplete_iff {p q : ℕ} {H : Hypergraph V} {hV : V(H).Finite}
    {P : Finset V → Finset V → Prop} :
    HypergraphBalancerComplete p q H hV P ↔ BalancerComplete p q hV.toFinset P := by rfl

/-- Full `(p : q)`-game winning predicate (including any final incomplete round) for Balancer on a
hypergraph `H` with finite vertex set `hV : V(H).Finite`. -/
def HypergraphBalancerWins (p q : ℕ) (H : Hypergraph V) (hV : V(H).Finite)
    (P : Finset V → Finset V → Prop) : Prop :=
  BalancerGameWins p q hV.toFinset P

/-- Definitional unfolding of `HypergraphBalancerWins`. -/
lemma hypergraphBalancerWins_def (p q : ℕ) (H : Hypergraph V) (hV : V(H).Finite)
    (P : Finset V → Finset V → Prop) :
    HypergraphBalancerWins p q H hV P = BalancerGameWins p q hV.toFinset P := by rfl

/-- Unfolding equivalence for `HypergraphBalancerWins`. -/
@[simp, grind =]
theorem hypergraphBalancerWins_iff {p q : ℕ} {H : Hypergraph V} {hV : V(H).Finite}
    {P : Finset V → Finset V → Prop} :
    HypergraphBalancerWins p q H hV P ↔ BalancerGameWins p q hV.toFinset P := by rfl

/-- Monotonicity of `HypergraphBalancerComplete` in the terminal objective `P`. -/
theorem HypergraphBalancerComplete.mono {p q : ℕ} {H : Hypergraph V} {hV : V(H).Finite}
    {P Q : Finset V → Finset V → Prop} (hPQ : ∀ B U, P B U → Q B U)
    (h : HypergraphBalancerComplete p q H hV P) :
    HypergraphBalancerComplete p q H hV Q := by
  exact BalancerComplete.mono hPQ h

/-- Monotonicity of `HypergraphBalancerWins` in the terminal objective `P`. -/
theorem HypergraphBalancerWins.mono {p q : ℕ} {H : Hypergraph V} {hV : V(H).Finite}
    {P Q : Finset V → Finset V → Prop} (hPQ : ∀ B U, P B U → Q B U)
    (h : HypergraphBalancerWins p q H hV P) :
    HypergraphBalancerWins p q H hV Q := by
  exact BalancerGameWins.mono hPQ h

/-- Invariant induction principle for `HypergraphBalancerComplete`. -/
theorem HypergraphBalancerComplete.of_invariant {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    {H : Hypergraph V} {hV : V(H).Finite} {P Inv : Finset V → Finset V → Prop}
    (hInit : Inv ∅ ∅)
    (hStep : ∀ B U, B ⊆ hV.toFinset → U ⊆ hV.toFinset → Disjoint B U →
      p + q ≤ (hV.toFinset \ (B ∪ U)).card → Inv B U →
      ∃ S ⊆ hV.toFinset \ (B ∪ U), S.card = p ∧
        ∀ T ⊆ (hV.toFinset \ (B ∪ U)) \ S, T.card = q → Inv (B ∪ S) (U ∪ T))
    (hTerm : ∀ B U, B ⊆ hV.toFinset → U ⊆ hV.toFinset → Disjoint B U →
      (hV.toFinset \ (B ∪ U)).card < p + q →
      (hV.toFinset \ (B ∪ U)).card = H.order % (p + q) →
      Inv B U → P B U) :
    HypergraphBalancerComplete p q H hV P := by
  exact BalancerComplete.of_invariant hp hq hInit hStep fun B U hB hU hDisj hEnd hMod hInv ↦
    hTerm B U hB hU hDisj hEnd (by simpa using hMod) hInv

/-- Invariant induction principle for `HypergraphBalancerComplete` when `(p + q) ∣ H.order`. -/
theorem HypergraphBalancerComplete.of_invariant_div {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    {H : Hypergraph V} {hV : V(H).Finite} (hdvd : (p + q) ∣ H.order)
    {P Inv : Finset V → Finset V → Prop} (hInit : Inv ∅ ∅)
    (hStep : ∀ B U, B ⊆ hV.toFinset → U ⊆ hV.toFinset → Disjoint B U →
      p + q ≤ (hV.toFinset \ (B ∪ U)).card → Inv B U →
      ∃ S ⊆ hV.toFinset \ (B ∪ U), S.card = p ∧
        ∀ T ⊆ (hV.toFinset \ (B ∪ U)) \ S, T.card = q → Inv (B ∪ S) (U ∪ T))
    (hTerm : ∀ B U, B ∪ U = hV.toFinset → Disjoint B U → Inv B U → P B U) :
    HypergraphBalancerComplete p q H hV P := by
  exact BalancerComplete.of_invariant_div hp hq (by simpa using hdvd) hInit hStep hTerm

/-- Invariant induction principle for `HypergraphBalancerWins`. -/
theorem HypergraphBalancerWins.of_invariant {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    {H : Hypergraph V} {hV : V(H).Finite} {P Inv : Finset V → Finset V → Prop}
    (hInit : Inv ∅ ∅)
    (hStep : ∀ B U, B ⊆ hV.toFinset → U ⊆ hV.toFinset → Disjoint B U →
      p + q ≤ (hV.toFinset \ (B ∪ U)).card → Inv B U →
      ∃ S ⊆ hV.toFinset \ (B ∪ U), S.card = p ∧
        ∀ T ⊆ (hV.toFinset \ (B ∪ U)) \ S, T.card = q → Inv (B ∪ S) (U ∪ T))
    (hDone : ∀ B U, B ∪ U = hV.toFinset → Disjoint B U → Inv B U → P B U)
    (hFinalBal : ∀ B U, B ⊆ hV.toFinset → U ⊆ hV.toFinset → Disjoint B U →
      (hV.toFinset \ (B ∪ U)).Nonempty → (hV.toFinset \ (B ∪ U)).card ≤ p → Inv B U →
      P (B ∪ (hV.toFinset \ (B ∪ U))) U)
    (hFinalSplit : ∀ B U, B ⊆ hV.toFinset → U ⊆ hV.toFinset → Disjoint B U →
      p < (hV.toFinset \ (B ∪ U)).card → (hV.toFinset \ (B ∪ U)).card < p + q → Inv B U →
      ∃ S ⊆ hV.toFinset \ (B ∪ U), S.card = p ∧
        P (B ∪ S) (U ∪ ((hV.toFinset \ (B ∪ U)) \ S))) :
    HypergraphBalancerWins p q H hV P := by
  exact BalancerGameWins.of_invariant hp hq hInit hStep hDone hFinalBal hFinalSplit

/-- Strategy characterization of `HypergraphBalancerComplete`. -/
theorem hypergraphBalancerComplete_iff_exists_strategy {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (H : Hypergraph V) (hV : V(H).Finite) (P : Finset V → Finset V → Prop) :
    HypergraphBalancerComplete p q H hV P ↔
      ∃ σ : BalancerStrategy p q hV.toFinset, σ.GuaranteesComplete P := by
  exact balancerComplete_iff_exists_strategy hp hq hV.toFinset P

/-- Strategy characterization of `HypergraphBalancerWins`. -/
theorem hypergraphBalancerWins_iff_exists_strategy {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (H : Hypergraph V) (hV : V(H).Finite) (P : Finset V → Finset V → Prop) :
    HypergraphBalancerWins p q H hV P ↔
      ∃ σ : BalancerStrategy p q hV.toFinset, σ.Guarantees P := by
  exact balancerGameWins_iff_exists_strategy hp hq hV.toFinset P

/-- Divisibility bridge on a finite hypergraph `H`: when `(p + q) ∣ H.order` (`0 < p`, `0 < q`),
`HypergraphBalancerComplete` and `HypergraphBalancerWins` are equivalent. -/
theorem hypergraphBalancerComplete_iff_wins_of_dvd {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (H : Hypergraph V) (hV : V(H).Finite) (hdvd : (p + q) ∣ H.order)
    (P : Finset V → Finset V → Prop) :
    HypergraphBalancerComplete p q H hV P ↔ HypergraphBalancerWins p q H hV P := by
  exact balancerComplete_iff_balancerGameWins_of_dvd hp hq (by simpa using hdvd) P

/-- Incomplete-round bridge on a finite hypergraph `H` from `HypergraphBalancerComplete` to
`HypergraphBalancerWins`. -/
theorem hypergraphBalancerWins_of_complete {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    {H : Hypergraph V} {hV : V(H).Finite} {P' P : Finset V → Finset V → Prop}
    (hw : HypergraphBalancerComplete p q H hV P')
    (hBridge : ∀ ⦃B₀ U₀ B₁ U₁ : Finset V⦄, P' B₀ U₀ → B₀ ⊆ B₁ → U₀ ⊆ U₁ →
      B₁ ∪ U₁ = hV.toFinset → Disjoint B₁ U₁ →
      (B₁ \ B₀).card ≤ p → (U₁ \ U₀).card < q → P B₁ U₁) :
    HypergraphBalancerWins p q H hV P := by
  exact balancerGameWins_of_balancerComplete hp hq hw hBridge

end DecidableVertices

end HypergraphGame

/-! ### Concrete non-vacuity and sharpness witnesses on `Fin 2` and `Fin 3` -/

section NonVacuityWitnesses

/-- Positive non-vacuity witness on `Fin 2`: on the `2`-uniform hypergraph with single edge
`{0, 1}`, `(1 + 1) ∣ H.order` holds and Balancer wins both the complete-round and full `(1 : 1)`
games forcing zero discrepancy `edgeDiscrepancy 1 1 B U e = 0` on every hyperedge. -/
theorem exists_hypergraph_fin_two_balancerWins_zero_discrepancy :
    ∃ (H : Hypergraph (Fin 2)) (hV : V(H).Finite),
      H.HasNonemptyEdges ∧ H.IsUniform 2 ∧ (1 + 1) ∣ H.order ∧
      HypergraphBalancerComplete 1 1 H hV
        (fun B U ↦ ∀ e ∈ hyperedgeFinsets H hV, edgeDiscrepancy 1 1 B U e = 0) ∧
      HypergraphBalancerWins 1 1 H hV
        (fun B U ↦ ∀ e ∈ hyperedgeFinsets H hV, edgeDiscrepancy 1 1 B U e = 0) := by
  let H : Hypergraph (Fin 2) :=
    { vertexSet := Set.univ
      edgeSet := {Set.univ}
      subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ }
  let hV : V(H).Finite := Set.finite_univ
  have hOrder : H.order = 2 := by simp [H, Hypergraph.order_def]
  have hVuniv : hV.toFinset = (Finset.univ : Finset (Fin 2)) := by
    ext x; simp [H]
  have hComplete : HypergraphBalancerComplete 1 1 H hV
      (fun B U ↦ ∀ e ∈ hyperedgeFinsets H hV, edgeDiscrepancy 1 1 B U e = 0) := by
    rw [hypergraphBalancerComplete_iff, balancerComplete_iff, hVuniv]
    refine .step (S := {0}) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    intro T hTSub hTCard
    have hT : T = {1} := by
      apply Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) (by simp [hTCard])
      have hx' := hTSub hx; fin_cases x <;> simp_all
    subst hT
    refine .terminal (by decide) fun e he ↦ ?_
    have heUniv : e = Finset.univ := by
      have heSet : (e : Set (Fin 2)) = Set.univ := by
        simpa [H] using mem_hyperedgeFinsets_iff.mp he
      ext x; simpa using Set.ext_iff.mp heSet x
    subst heUniv; decide
  refine ⟨H, hV, ?_, ?_, ⟨1, hOrder⟩, hComplete,
    (hypergraphBalancerComplete_iff_wins_of_dvd (by decide) (by decide) H hV ⟨1, hOrder⟩ _).mp
      hComplete⟩
  · rw [Hypergraph.hasNonemptyEdges_iff_empty_notMem]
    intro hMem
    have hEq : (∅ : Set (Fin 2)) = Set.univ := by simpa [H] using hMem
    exact Set.notMem_empty (0 : Fin 2) (hEq ▸ Set.mem_univ 0)
  · rintro e rfl
    exact ⟨Set.finite_univ, by simp⟩

/-- Negative sharpness witness on `Fin 2`: in the `(1 : 1)`-game on `Fin 2`, Balancer cannot force
zero discrepancy on the singleton edge `{0}`, because every play partitions `Fin 2` into `|B| = 1`
and `|U| = 1`, giving `edgeDiscrepancy 1 1 B U {0} ∈ {-1, 1}`. -/
theorem not_balancerGameWins_fin_two_singleton_zero :
    ¬ BalancerGameWins 1 1 (Finset.univ : Finset (Fin 2))
        (fun B U ↦ edgeDiscrepancy 1 1 B U {0} = 0) := by
  intro hw
  have hwPart : BalancerGameWins 1 1 (Finset.univ : Finset (Fin 2))
      (fun B U ↦ B ∪ U = Finset.univ ∧ Disjoint B U ∧ edgeDiscrepancy 1 1 B U {0} = 0) :=
    BalancerGameWins.mono_partition (fun _ _ hPart hDisj h0 ↦ ⟨hPart, hDisj, h0⟩) hw
  obtain ⟨σ, hGuar⟩ :=
    (balancerGameWins_iff_exists_strategy (by decide) (by decide) _ _).mp hwPart
  have hSCard : (σ.choose ∅ ∅).card = 1 := σ.choose_card_of_le (by decide)
  obtain ⟨T, hTSub, hTCard⟩ :=
    exists_unbalancer_response (p := 1) (q := 1) (board := Finset.univ) (B := ∅) (U := ∅)
      (by decide) (σ.choose_subset ∅ ∅) hSCard
  have hEmpty : (Finset.univ : Finset (Fin 2)) \ ((∅ ∪ σ.choose ∅ ∅) ∪ (∅ ∪ T)) = ∅ := by
    apply Finset.card_eq_zero.mp
    rw [card_remaining_after_step (σ.choose_subset ∅ ∅) hSCard hTSub hTCard]; decide
  obtain ⟨hPart, hDisj, hZero⟩ :=
    hGuar _ _ (.step (by decide) hTSub hTCard (.done hEmpty))
  have hEq := edgeDiscrepancy_eq_sub_mul_card 1 1 hPart hDisj (Finset.subset_univ {0})
  have hCard0 : ({0} : Finset (Fin 2)).card = 1 := rfl
  rw [hZero, hCard0] at hEq
  omega

/-- Concrete `final_split` witness on `Fin 2`: in the `(1 : 2)`-game on `Fin 2` (`1 < 2 < 1 + 2`),
Balancer claims `{0}` in the single incomplete round, leaving `{1}` for Unbalancer and achieving
`edgeDiscrepancy 1 2 B U Finset.univ = 1`. -/
theorem balancerGameWins_fin_two_final_split :
    BalancerGameWins 1 2 (Finset.univ : Finset (Fin 2))
      (fun B U ↦ edgeDiscrepancy 1 2 B U Finset.univ = 1) := by
  exact .final_split (S := {0}) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

/-- Concrete biased `(2 : 1)` witness on `Fin 3`: on the `2`-uniform hypergraph `K_3` on `Fin 3`,
`(2 + 1) ∣ H.order` holds and Balancer wins both the complete-round and full `(2 : 1)`-games with
bounded discrepancy `|D_e| ≤ 2` on every hyperedge. -/
theorem exists_hypergraph_fin_three_biased_two_one_wins :
    ∃ (H : Hypergraph (Fin 3)) (hV : V(H).Finite),
      H.HasNonemptyEdges ∧ H.IsUniform 2 ∧ (2 + 1) ∣ H.order ∧
      HypergraphBalancerComplete 2 1 H hV
        (fun B U ↦ ∀ e ∈ hyperedgeFinsets H hV,
          -2 ≤ edgeDiscrepancy 2 1 B U e ∧ edgeDiscrepancy 2 1 B U e ≤ 2) ∧
      HypergraphBalancerWins 2 1 H hV
        (fun B U ↦ ∀ e ∈ hyperedgeFinsets H hV,
          -2 ≤ edgeDiscrepancy 2 1 B U e ∧ edgeDiscrepancy 2 1 B U e ≤ 2) := by
  let e₀₁ : Finset (Fin 3) := {0, 1}
  let e₁₂ : Finset (Fin 3) := {1, 2}
  let e₀₂ : Finset (Fin 3) := {0, 2}
  let H : Hypergraph (Fin 3) :=
    { vertexSet := Set.univ
      edgeSet := {(e₀₁ : Set (Fin 3)), (e₁₂ : Set (Fin 3)), (e₀₂ : Set (Fin 3))}
      subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ }
  let hV : V(H).Finite := Set.finite_univ
  have hOrder : H.order = 3 := by simp [H, Hypergraph.order_def]
  have hVuniv : hV.toFinset = (Finset.univ : Finset (Fin 3)) := by ext x; simp [H]
  have hComplete : HypergraphBalancerComplete 2 1 H hV
      (fun B U ↦ ∀ e ∈ hyperedgeFinsets H hV,
        -2 ≤ edgeDiscrepancy 2 1 B U e ∧ edgeDiscrepancy 2 1 B U e ≤ 2) := by
    rw [hypergraphBalancerComplete_iff, balancerComplete_iff, hVuniv]
    refine .step (S := {0, 1}) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    intro T hTSub hTCard
    have hT : T = {2} := by
      apply Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) (by simp [hTCard])
      have hx' := hTSub hx; fin_cases x <;> simp_all
    subst hT
    refine .terminal (by decide) fun e he ↦ ?_
    have heCases : e = e₀₁ ∨ e = e₁₂ ∨ e = e₀₂ := by
      have heSet := mem_hyperedgeFinsets_iff.mp he
      simp only [H, Set.mem_insert_iff, Set.mem_singleton_iff, Finset.coe_inj] at heSet
      exact heSet
    rcases heCases with rfl | rfl | rfl <;> decide
  refine ⟨H, hV, ?_, ?_, ⟨1, hOrder⟩, hComplete,
    (hypergraphBalancerComplete_iff_wins_of_dvd (by decide) (by decide) H hV ⟨1, hOrder⟩ _).mp
      hComplete⟩
  · rw [Hypergraph.hasNonemptyEdges_iff_empty_notMem]
    rintro (h | h | h) <;> exact Finset.coe_nonempty.mpr (by decide) |>.ne_empty h.symm
  · rintro e (rfl | rfl | rfl)
    · exact ⟨e₀₁.finite_toSet, by rw [Set.ncard_coe_finset]; decide⟩
    · exact ⟨e₁₂.finite_toSet, by rw [Set.ncard_coe_finset]; decide⟩
    · exact ⟨e₀₂.finite_toSet, by rw [Set.ncard_coe_finset]; decide⟩

/-- Concrete `final_balancer` witness on `Fin 3` when `(1 + 1) ∤ H.order`: in the `(1 : 1)`-game on
`Fin 3`, Balancer plays one complete round followed by a final incomplete round claiming the last
remaining vertex (via `balancerGameWins_of_balancerComplete`), guaranteeing `|B| = 2` and `|U| = 1`
for every play. -/
theorem balancerGameWins_fin_three_incomplete_round :
    BalancerGameWins 1 1 (Finset.univ : Finset (Fin 3))
      (fun B U ↦ B ∪ U = Finset.univ ∧ Disjoint B U ∧ B.card = 2 ∧ U.card = 1) := by
  have hComp : BalancerComplete 1 1 (Finset.univ : Finset (Fin 3))
      (fun B₀ U₀ ↦ B₀.card = 1 ∧ U₀.card = 1) := by
    refine .step (S := {0}) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    intro T hTSub hTCard
    have hRem := card_remaining_after_step (p := 1) (q := 1)
      (board := (Finset.univ : Finset (Fin 3))) (B := ∅) (U := ∅) (S := {0}) (T := T)
      (by decide) (by decide) hTSub hTCard
    exact .terminal (by rw [hRem]; decide) ⟨by decide, by simpa using hTCard⟩
  refine balancerGameWins_of_balancerComplete (by decide) (by decide) hComp ?_
  intro B₀ U₀ B₁ U₁ hCard hB₀₁ hU₀₁ hPart hDisj _ hUSdiff
  have hUeq : U₁ = U₀ := Finset.Subset.antisymm
    (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp (by omega))) hU₀₁
  have hSum : B₁.card + U₁.card = 3 := by
    have hUniv : (Finset.univ : Finset (Fin 3)).card = 3 := by decide
    rw [← Finset.card_union_of_disjoint hDisj, hPart, hUniv]
  have hU1 : U₁.card = 1 := by rw [hUeq]; exact hCard.2
  exact ⟨hPart, hDisj, by omega, hU1⟩

end NonVacuityWitnesses

end Papers.arxiv_2606_13309
