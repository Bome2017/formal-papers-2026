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

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2606_29015.Defs

import Batteries.Data.Nat.Bitwise
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.ZMod.Basic

/-!
# Misère Sums, Quotient Finiteness, and the Order-Six Monoid for `m = 2`

This module formalizes Section 6 of Arnav Garg, *"Impartial Combinatorial
Games and the Nuclear Escalation Ladder"* (`arXiv:2606.29015`, formalized from
`escalation.tex`), under standard Lean axioms on top of
`Papers.arxiv_2606_29015.Defs`:

1. **Two-theater failure of normal-play Nim-sum under misère play**:
   - On both `multiTheaterSubtractionGame ![2, 2]` at `![1, 1]` and
     `multiTheaterGame ![2, 2] ![N₁, N₂]` (`1 ≤ N₁`, `1 ≤ N₂`) at `(1, 1)`: the component
     normal-play Grundy values are `1` and `1` (`1 ^^^ 1 = 0`, normal-play P-position), yet `(0, 0)`
     is a misère N-position, `(0, 1)` and `(1, 0)` are misère P-positions, the legal options of
     `(1, 1)` are exactly `{(0, 1), (1, 0)}`, and `(1, 1)` is a misère N-position.
2. **Unconditional proof of misère tractability**:
   - Part (1): single-theater misère P-positions are `r ≡ 1 [MOD m + 1]` for `1 ≤ m`.
   - Part (2): finiteness of the Plambeck–Siegel misère quotient for every `m : ℕ` (both
     unbounded and bounded), reduction of multi-theater misère stability to product membership in
     the finite commutative monoid `(singleTheaterSubtractionGame m).MisereQuotient _`,
     heterogeneous Bouton tame misère characterization, and computable `DecidablePred` instances.
3. **Structure of the `m = 2` misère quotient**:
   - Exact formula and `5 × 5` backward-induction table for `twoStepHeapOutcome p q`, parity
     identities `(i)`–`(ii)` (with sharpness at `q = 0`), congruence reduction `(iii)` for all
     `r : ℕ`, explicit monoid isomorphism
     `MisereQuotientTwo ≃* MisereTwoPresented`, universal property, order `6`, six distinct
     elements `{1, quotA, quotB, quotA * quotB, quotB ^ 2, quotA * quotB ^ 2}`, loss set
     `{quotA, quotB ^ 2}`, nontrivial idempotent `quotB ^ 2` witnessing failure of the group
     property, bounded ladder equivalence for `2 ≤ N`, and the order-`2` contrast at `N = 1`.

## Main declarations

- `example_counter_unbounded`, `example_counter_bounded`
- `singleTheater_misere_tractability_part1`, `singleTheaterGame_misere_tractability_part1`,
  `finite_misereQuotient_singleTheaterSubtractionGame`, `finite_misereQuotient_singleTheaterGame`,
  `multiTheaterSubtractionGame_isMiserePPosition_iff_prod_mem_misereLossSet`,
  `multiTheaterGame_isMiserePPosition_iff_prod_mem_misereLossSet`,
  `multiTheaterSubtractionGame_isMiserePPosition_iff`,
  `multiTheaterGame_isMiserePPosition_iff_xor`,
  `instDecidablePredMultiTheaterSubtractionGameIsMiserePPosition`,
  `instDecidablePredMultiTheaterGameIsMiserePPosition`
- `MisereQuotientTwo`, `quotA`, `quotB`, `misereLossSetTwo`, `twoStepHeapOutcome`,
  `twoStepHeapOutcome_iff`, `twoStepHeapOutcome_table`, `twoStepHeapOutcome_add_two_left`,
  `twoStepHeapOutcome_add_two_right`, `misereEquiv_mod_three`, `posToMisereQuotient_two_mod_three`,
  `misereQuotientTwoEquivPresented`, `misereQuotientTwo_universal`, `card_misereQuotientTwo`,
  `misereQuotientTwo_univ_eq`, `misereLossSetTwo_eq`, `quotB_sq_idem`,
  `not_forall_isUnit_misereQuotientTwo`, `boundedMisereQuotientTwoEquivPresented`,
  `card_misereQuotient_singleTheaterGame_two_one`

## Source correspondence

- `escalation.tex`:
  - : `example_counter_unbounded`, `example_counter_bounded`.
  - : `singleTheater_misere_tractability_part1`,
    `singleTheaterGame_misere_tractability_part1`,
    `finite_misereQuotient_singleTheaterSubtractionGame`, `finite_misereQuotient_singleTheaterGame`,
    `multiTheaterSubtractionGame_isMiserePPosition_iff_prod_mem_misereLossSet`,
    `multiTheaterGame_isMiserePPosition_iff_prod_mem_misereLossSet`,
    `multiTheaterGame_isMiserePPosition_iff_prod_mem_misereLossSet_unbounded`,
    `multiTheaterSubtractionGame_isMiserePPosition_iff`,
    `multiTheaterGame_isMiserePPosition_iff_xor`.
  - : `MisereQuotientTwo`, `quotA`, `quotB`, `misereLossSetTwo`,
    `twoStepHeapOutcome`, `twoStepHeapOutcome_iff`, `twoStepHeapOutcome_table`,
    `twoStepHeapOutcome_add_two_left`, `twoStepHeapOutcome_add_two_right`,
    `misereEquiv_mod_three`, `posToMisereQuotient_two_mod_three`, `quotA_sq`, `quotB_cube`,
    `misereQuotientTwoEquivPresented`, `misereQuotientTwo_universal`, `card_misereQuotientTwo`,
    `misereQuotientTwo_elements_nodup`, `misereQuotientTwo_univ_eq`, `misereLossSetTwo_eq`,
    `card_misereLossSetTwo`, `quotB_sq_idem`, `quotB_sq_ne_one`, `not_isUnit_quotB_sq`,
    `not_forall_isUnit_misereQuotientTwo`, `twoStepHeap_toMisereQuotient_mem`,
    `boundedMisereQuotientTwoEquivPresented`, `card_boundedMisereQuotientTwo`,
    `boundedMisereLossSetTwo_eq`, `card_misereQuotient_singleTheaterGame_two_one`.

## Formalization Notes

None.
-/

public section

open Function Relation Set

namespace Papers.arxiv_2606_29015

/-! ### 1. Two-Theater Counterexample to Nim-Sum Under Misère Play -/

section Counterexample

private lemma fin_two_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> [exact .inl rfl; exact .inr rfl]

private lemma fin_two_subtraction_adj {a b : ℕ} (ha : a ≤ 1) (hb : b ≤ 1) (r' : Fin 2 → ℕ) :
    (multiTheaterSubtractionGame ![2, 2]).Adj ![a, b] r' ↔
      (a = 1 ∧ r' = ![0, b]) ∨ (b = 1 ∧ r' = ![a, 0]) := by
  rw [multiTheaterSubtractionGame_adj_iff]
  constructor
  · rintro ⟨i, hi, hrest⟩
    rcases fin_two_cases i with rfl | rfl
    · rw [singleTheaterSubtractionGame_adj_iff] at hi
      obtain ⟨d, hd1, _, hdr, heq⟩ := hi
      change d ≤ a at hdr; change r' 0 = a - d at heq
      have hda : d = 1 ∧ a = 1 := by omega
      refine .inl ⟨hda.2, funext fun j ↦ ?_⟩
      rcases fin_two_cases j with rfl | rfl
      · change r' 0 = 0; omega
      · exact hrest 1 (by decide)
    · rw [singleTheaterSubtractionGame_adj_iff] at hi
      obtain ⟨d, hd1, _, hdr, heq⟩ := hi
      change d ≤ b at hdr; change r' 1 = b - d at heq
      have hdb : d = 1 ∧ b = 1 := by omega
      refine .inr ⟨hdb.2, funext fun j ↦ ?_⟩
      rcases fin_two_cases j with rfl | rfl
      · exact hrest 0 (by decide)
      · change r' 1 = 0; omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · refine ⟨0, singleTheaterSubtractionGame_adj_iff.mpr ⟨1, le_rfl, by decide, le_rfl, rfl⟩,
        fun j hj ↦ by rcases fin_two_cases j with rfl | rfl <;> [exact (hj rfl).elim; rfl]⟩
    · refine ⟨1, singleTheaterSubtractionGame_adj_iff.mpr ⟨1, le_rfl, by decide, le_rfl, rfl⟩,
        fun j hj ↦ by rcases fin_two_cases j with rfl | rfl <;> [rfl; exact (hj rfl).elim]⟩

/-- **Unbounded Two-Theater Counterexample to Normal-Play Nim-Sum Under Misère Play.**
In `multiTheaterSubtractionGame ![2, 2]` (`S = {1, 2}` in both theaters), `(1, 1)` has component
normal-play Grundy values `1` and `1` with Nim-sum `1 ^^^ 1 = 0` and is a normal-play P-position.
Under misère play, `(0, 0)` is a misère N-position, `(0, 1)` and `(1, 0)` are misère P-positions,
the legal options of `(1, 1)` are exactly `{(0, 1), (1, 0)}`, and `(1, 1)` is a misère N-position,
refuting the normal-play Nim-sum rule. -/
theorem example_counter_unbounded :
    let G := multiTheaterSubtractionGame ![2, 2]
    let hwf := multiTheaterSubtractionGame_wellFounded_flip (m := ![2, 2])
    let hfin := multiTheaterSubtractionGame_isOutLocallyFinite (m := ![2, 2])
    let g1 := (singleTheaterSubtractionGame 2).grundy
      singleTheaterSubtractionGame_wellFounded_flip
      singleTheaterSubtractionGame_isOutLocallyFinite 1
    g1 = 1 ∧
      g1 ^^^ g1 = 0 ∧
      G.grundy hwf hfin ![1, 1] = 0 ∧
      G.IsPPosition hwf ![1, 1] ∧
      G.IsMisereNPosition hwf ![0, 0] ∧
      G.IsMiserePPosition hwf ![0, 1] ∧
      G.IsMiserePPosition hwf ![1, 0] ∧
      (∀ r' : Fin 2 → ℕ, G.Adj ![1, 1] r' ↔ r' = ![0, 1] ∨ r' = ![1, 0]) ∧
      G.IsMisereNPosition hwf ![1, 1] ∧
      ¬ G.IsMiserePPosition hwf ![1, 1] := by
  dsimp only
  let G := multiTheaterSubtractionGame ![2, 2]
  let hwf := multiTheaterSubtractionGame_wellFounded_flip (m := ![2, 2])
  let hfin := multiTheaterSubtractionGame_isOutLocallyFinite (m := ![2, 2])
  have hg1 : (singleTheaterSubtractionGame 2).grundy
      singleTheaterSubtractionGame_wellFounded_flip
      singleTheaterSubtractionGame_isOutLocallyFinite 1 = 1 :=
    Digraph.subtractionGame_Icc_grundy 2 1
  have hg_pair : G.grundy hwf hfin ![1, 1] = 0 := by
    have hpi : (Digraph.piCartesianSum fun i : Fin 2 ↦
        singleTheaterSubtractionGame (![2, 2] i)).grundy hwf hfin ![1, 1] =
        (List.ofFn fun i : Fin 2 ↦ (singleTheaterSubtractionGame (![2, 2] i)).grundy
          singleTheaterSubtractionGame_wellFounded_flip
          singleTheaterSubtractionGame_isOutLocallyFinite (![1, 1] i)).foldr (· ^^^ ·) 0 :=
      Digraph.piCartesianSum_grundy_fin (fun _ ↦ singleTheaterSubtractionGame_wellFounded_flip)
        (fun _ ↦ singleTheaterSubtractionGame_isOutLocallyFinite) hwf hfin ![1, 1]
    change (Digraph.piCartesianSum fun i : Fin 2 ↦
        singleTheaterSubtractionGame (![2, 2] i)).grundy hwf hfin ![1, 1] = 0
    rw [hpi, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
    dsimp only [Fin.isValue, Matrix.cons_val_zero, Fin.succ_zero_eq_one, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, List.foldr_cons, List.foldr_nil]
    rw [hg1]; decide
  have hP11 : G.IsPPosition hwf ![1, 1] :=
    (Digraph.grundy_eq_zero_iff_isPPosition (hfin := hfin)).mp hg_pair
  have hN00 : G.IsMisereNPosition hwf ![0, 0] := by
    have h0 : (![0, 0] : Fin 2 → ℕ) = 0 := by ext i; rcases fin_two_cases i with rfl | rfl <;> rfl
    rw [h0]
    exact Digraph.isMisereNPosition_of_isSink
      (multiTheaterSubtractionGame_isSink_zero (m := ![2, 2]))
  have hadj01 : ∀ r' : Fin 2 → ℕ, G.Adj ![0, 1] r' ↔ r' = ![0, 0] := by
    intro r'
    simp [G, fin_two_subtraction_adj (Nat.zero_le 1) le_rfl r']
  have hadj10 : ∀ r' : Fin 2 → ℕ, G.Adj ![1, 0] r' ↔ r' = ![0, 0] := by
    intro r'
    simp [G, fin_two_subtraction_adj le_rfl (Nat.zero_le 1) r']
  have hP01 : G.IsMiserePPosition hwf ![0, 1] := by
    rw [Digraph.isMiserePPosition_iff_exists_and_forall]
    exact ⟨⟨![0, 0], (hadj01 ![0, 0]).mpr rfl⟩, fun r' hr' ↦
      (hadj01 r').mp hr' ▸ Digraph.isMisereNPosition_iff_not_isMiserePPosition.mp hN00⟩
  have hP10 : G.IsMiserePPosition hwf ![1, 0] := by
    rw [Digraph.isMiserePPosition_iff_exists_and_forall]
    exact ⟨⟨![0, 0], (hadj10 ![0, 0]).mpr rfl⟩, fun r' hr' ↦
      (hadj10 r').mp hr' ▸ Digraph.isMisereNPosition_iff_not_isMiserePPosition.mp hN00⟩
  have hadj11 : ∀ r' : Fin 2 → ℕ, G.Adj ![1, 1] r' ↔ r' = ![0, 1] ∨ r' = ![1, 0] := by
    intro r'
    simp [G, fin_two_subtraction_adj le_rfl le_rfl r']
  have hN11 : G.IsMisereNPosition hwf ![1, 1] :=
    Digraph.isMisereNPosition_iff.mpr (.inr ⟨![0, 1], (hadj11 ![0, 1]).mpr (.inl rfl), hP01⟩)
  have hnP11 : ¬ G.IsMiserePPosition hwf ![1, 1] :=
    Digraph.isMisereNPosition_iff_not_isMiserePPosition.mp hN11
  exact ⟨hg1, by rw [hg1]; decide, hg_pair, hP11, hN00, hP01, hP10, hadj11, hN11, hnP11⟩

/-- **Bounded Two-Theater Counterexample to Normal-Play Nim-Sum Under Misère Play.**
For all horizons `1 ≤ N₁` and `1 ≤ N₂`, in `multiTheaterGame ![2, 2] ![N₁, N₂]` the joint state
`(1, 1)` has normal-play Grundy value `0` (hence is a normal-play P-position), whereas `(0, 0)` is
a misère N-position, `(0, 1)` and `(1, 0)` are misère P-positions, the legal options of `(1, 1)`
are `{(0, 1), (1, 0)}`, and `(1, 1)` is a misère N-position. -/
theorem example_counter_bounded {N₁ N₂ : ℕ} (hN₁ : 1 ≤ N₁) (hN₂ : 1 ≤ N₂) :
    let G := multiTheaterGame ![2, 2] ![N₁, N₂]
    let hwf := multiTheaterGame_wellFounded_flip (m := ![2, 2]) (N := ![N₁, N₂])
    let hfin := multiTheaterGame_isOutLocallyFinite (m := ![2, 2]) (N := ![N₁, N₂])
    let s00 : ∀ i : Fin 2, Fin (![N₁, N₂] i + 1) := fun i ↦ ⟨![0, 0] i, by fin_cases i <;> simp⟩
    let s01 : ∀ i : Fin 2, Fin (![N₁, N₂] i + 1) :=
      fun i ↦ ⟨![0, 1] i, by fin_cases i <;> dsimp <;> omega⟩
    let s10 : ∀ i : Fin 2, Fin (![N₁, N₂] i + 1) :=
      fun i ↦ ⟨![1, 0] i, by fin_cases i <;> dsimp <;> omega⟩
    let s11 : ∀ i : Fin 2, Fin (![N₁, N₂] i + 1) :=
      fun i ↦ ⟨![1, 1] i, by fin_cases i <;> dsimp <;> omega⟩
    (singleTheaterGame 2 N₁).grundy singleTheaterGame_wellFounded_flip
        singleTheaterGame_isOutLocallyFinite ⟨1, by omega⟩ = 1 ∧
      (singleTheaterGame 2 N₂).grundy singleTheaterGame_wellFounded_flip
        singleTheaterGame_isOutLocallyFinite ⟨1, by omega⟩ = 1 ∧
      G.grundy hwf hfin s11 = 0 ∧
      G.IsPPosition hwf s11 ∧
      G.IsMisereNPosition hwf s00 ∧
      G.IsMiserePPosition hwf s01 ∧
      G.IsMiserePPosition hwf s10 ∧
      (∀ r' : ∀ i : Fin 2, Fin (![N₁, N₂] i + 1), G.Adj s11 r' ↔ r' = s01 ∨ r' = s10) ∧
      G.IsMisereNPosition hwf s11 ∧
      ¬ G.IsMiserePPosition hwf s11 := by
  dsimp only
  let G := multiTheaterGame ![2, 2] ![N₁, N₂]
  let hwf := multiTheaterGame_wellFounded_flip (m := ![2, 2]) (N := ![N₁, N₂])
  let hfin := multiTheaterGame_isOutLocallyFinite (m := ![2, 2]) (N := ![N₁, N₂])
  let s00 : ∀ i : Fin 2, Fin (![N₁, N₂] i + 1) := fun i ↦ ⟨![0, 0] i, by fin_cases i <;> simp⟩
  let s01 : ∀ i : Fin 2, Fin (![N₁, N₂] i + 1) :=
    fun i ↦ ⟨![0, 1] i, by fin_cases i <;> dsimp <;> omega⟩
  let s10 : ∀ i : Fin 2, Fin (![N₁, N₂] i + 1) :=
    fun i ↦ ⟨![1, 0] i, by fin_cases i <;> dsimp <;> omega⟩
  let s11 : ∀ i : Fin 2, Fin (![N₁, N₂] i + 1) :=
    fun i ↦ ⟨![1, 1] i, by fin_cases i <;> dsimp <;> omega⟩
  have hval00 : (fun i : Fin 2 ↦ (s00 i).1) = ![0, 0] := by ext i; fin_cases i <;> rfl
  have hval01 : (fun i : Fin 2 ↦ (s01 i).1) = ![0, 1] := by ext i; fin_cases i <;> rfl
  have hval10 : (fun i : Fin 2 ↦ (s10 i).1) = ![1, 0] := by ext i; fin_cases i <;> rfl
  have hval11 : (fun i : Fin 2 ↦ (s11 i).1) = ![1, 1] := by ext i; fin_cases i <;> rfl
  obtain ⟨_, _, hg_pair, hP11, hN00, hP01, hP10, _, hN11, hnP11⟩ := example_counter_unbounded
  have hgN1 : (singleTheaterGame 2 N₁).grundy singleTheaterGame_wellFounded_flip
      singleTheaterGame_isOutLocallyFinite ⟨1, by omega⟩ = 1 :=
    Digraph.boundedSubtractionGame_Icc_grundy 2 N₁ ⟨1, by omega⟩
  have hgN2 : (singleTheaterGame 2 N₂).grundy singleTheaterGame_wellFounded_flip
      singleTheaterGame_isOutLocallyFinite ⟨1, by omega⟩ = 1 :=
    Digraph.boundedSubtractionGame_Icc_grundy 2 N₂ ⟨1, by omega⟩
  have hg_s11 : G.grundy hwf hfin s11 = 0 := by
    change (multiTheaterGame ![2, 2] ![N₁, N₂]).grundy _ _ s11 = 0
    rw [multiTheaterGame_grundy_eq, hval11]; exact hg_pair
  have hPs11 : G.IsPPosition hwf s11 := (multiTheaterGame_isPPosition_iff s11).mpr (hval11 ▸ hP11)
  have hNs00 : G.IsMisereNPosition hwf s00 :=
    (multiTheaterGame_isMisereNPosition_iff s00).mpr (hval00 ▸ hN00)
  have hPs01 : G.IsMiserePPosition hwf s01 :=
    (multiTheaterGame_isMiserePPosition_iff s01).mpr (hval01 ▸ hP01)
  have hPs10 : G.IsMiserePPosition hwf s10 :=
    (multiTheaterGame_isMiserePPosition_iff s10).mpr (hval10 ▸ hP10)
  have hNs11 : G.IsMisereNPosition hwf s11 :=
    (multiTheaterGame_isMisereNPosition_iff s11).mpr (hval11 ▸ hN11)
  have hnPs11 : ¬ G.IsMiserePPosition hwf s11 :=
    Digraph.isMisereNPosition_iff_not_isMiserePPosition.mp hNs11
  have hadj11 : ∀ r' : ∀ i : Fin 2, Fin (![N₁, N₂] i + 1), G.Adj s11 r' ↔ r' = s01 ∨ r' = s10 := by
    intro r'
    rw [multiTheaterGame_adj_iff]
    constructor
    · rintro ⟨i, hi, hrest⟩
      rcases fin_two_cases i with rfl | rfl
      · rw [singleTheaterGame_adj_iff] at hi
        obtain ⟨d, hd1, _, hdr, heq⟩ := hi
        change d ≤ 1 at hdr; change (r' 0).1 = 1 - d at heq
        left; ext j; rcases fin_two_cases j with rfl | rfl
        · change (r' 0).1 = 0; omega
        · exact congrArg Fin.val (hrest 1 (by decide))
      · rw [singleTheaterGame_adj_iff] at hi
        obtain ⟨d, hd1, _, hdr, heq⟩ := hi
        change d ≤ 1 at hdr; change (r' 1).1 = 1 - d at heq
        right; ext j; rcases fin_two_cases j with rfl | rfl
        · exact congrArg Fin.val (hrest 0 (by decide))
        · change (r' 1).1 = 0; omega
    · rintro (rfl | rfl)
      · refine ⟨0, singleTheaterGame_adj_iff.mpr ⟨1, le_rfl, by decide, le_rfl, rfl⟩,
          fun j hj ↦ by rcases fin_two_cases j with rfl | rfl <;> [exact (hj rfl).elim; rfl]⟩
      · refine ⟨1, singleTheaterGame_adj_iff.mpr ⟨1, le_rfl, by decide, le_rfl, rfl⟩,
          fun j hj ↦ by rcases fin_two_cases j with rfl | rfl <;> [rfl; exact (hj rfl).elim]⟩
  exact ⟨hgN1, hgN2, hg_s11, hPs11, hNs00, hPs01, hPs10, hadj11, hNs11, hnPs11⟩

end Counterexample

/-! ### 2. Unconditional Misère Tractability, Quotient Finiteness, and Decidability -/

section Tractability

/-- **Single-Theater Misère Deterrence Periodicity (Unbounded).** For `1 ≤ m`, a state `r : ℕ`
in `singleTheaterSubtractionGame m` is a misère P-position iff `r ≡ 1 [MOD m + 1]`. -/
theorem singleTheater_misere_tractability_part1 {m : ℕ} (hm : 1 ≤ m) (r : ℕ) :
    (singleTheaterSubtractionGame m).IsMiserePPosition
      singleTheaterSubtractionGame_wellFounded_flip r ↔ r ≡ 1 [MOD m + 1] :=
  Digraph.subtractionGame_Icc_isMiserePPosition_iff hm r

/-- **Single-Theater Misère Deterrence Periodicity (Bounded).** For `1 ≤ m`, a position
`r : Fin (N + 1)` in `singleTheaterGame m N` is a misère P-position iff `r.1 ≡ 1 [MOD m + 1]`. -/
theorem singleTheaterGame_misere_tractability_part1 {m N : ℕ} (hm : 1 ≤ m) (r : Fin (N + 1)) :
    (singleTheaterGame m N).IsMiserePPosition singleTheaterGame_wellFounded_flip r ↔
      r.1 ≡ 1 [MOD m + 1] :=
  Digraph.boundedSubtractionGame_Icc_isMiserePPosition_iff hm r

/-- **Finiteness of the Unbounded Single-Theater Misère Quotient.** For every `m : ℕ`, the
Plambeck–Siegel misère quotient of `singleTheaterSubtractionGame m` is finite. -/
theorem finite_misereQuotient_singleTheaterSubtractionGame (m : ℕ) :
    Finite ((singleTheaterSubtractionGame m).MisereQuotient
      singleTheaterSubtractionGame_wellFounded_flip) :=
  Digraph.finite_misereQuotient_subtractionGame_Icc m

/-- **Finiteness of the Bounded Single-Theater Misère Quotient.** For all `m N : ℕ`, the
Plambeck–Siegel misère quotient of `singleTheaterGame m N` is finite. -/
theorem finite_misereQuotient_singleTheaterGame (m N : ℕ) :
    Finite ((singleTheaterGame m N).MisereQuotient singleTheaterGame_wellFounded_flip) :=
  Digraph.finite_misereQuotient_boundedSubtractionGame_Icc m N

private lemma toMisereQuotient_tupleToMultiset_eq_prod {V : Type*} {G : Digraph V}
    (hwf : WellFounded (flip G.Adj)) {k : ℕ} (r : Fin k → V) :
    G.toMisereQuotient hwf (Multiplicative.ofAdd (Digraph.tupleToMultiset r)) =
      ∏ i : Fin k, G.posToMisereQuotient hwf (r i) := by
  induction k with
  | zero =>
    rw [Digraph.tupleToMultiset_zero, Fin.prod_univ_zero]
    rfl
  | succ k ih =>
    rw [Digraph.tupleToMultiset_succ, ← Multiset.singleton_add, ofAdd_add, map_mul,
      Digraph.toMisereQuotient_ofAdd_singleton, ih (fun i ↦ r i.succ), Fin.prod_univ_succ]

/-- **Multi-Theater Unbounded Misère Stability via Finite Monoid Product.** For all `k m : ℕ`
and `r : Fin k → ℕ`, `r` is a misère P-position in `multiTheaterSubtractionGame (fun _ ↦ m)` iff
the product of the images `posToMisereQuotient (r i)` in the finite commutative monoid
`(singleTheaterSubtractionGame m).MisereQuotient _` belongs to
`(singleTheaterSubtractionGame m).misereLossSet _`. -/
theorem multiTheaterSubtractionGame_isMiserePPosition_iff_prod_mem_misereLossSet {k m : ℕ}
    (r : Fin k → ℕ) :
    (multiTheaterSubtractionGame (fun _ : Fin k ↦ m)).IsMiserePPosition
        multiTheaterSubtractionGame_wellFounded_flip r ↔
      (∏ i : Fin k, (singleTheaterSubtractionGame m).posToMisereQuotient
          singleTheaterSubtractionGame_wellFounded_flip (r i)) ∈
        (singleTheaterSubtractionGame m).misereLossSet
          singleTheaterSubtractionGame_wellFounded_flip := by
  have h := Digraph.piCartesianSum_isMiserePPosition_iff_multisetSum
    (G := singleTheaterSubtractionGame m)
    singleTheaterSubtractionGame_wellFounded_flip
    (multiTheaterSubtractionGame_wellFounded_flip (m := fun _ : Fin k ↦ m)) r
  exact h.trans <|
    (Digraph.toMisereQuotient_mem_misereLossSet_iff).symm.trans <| by
      rw [toMisereQuotient_tupleToMultiset_eq_prod]

/-- **Multi-Theater Homogeneous Bounded Misère Stability via Finite Monoid Product.** For all
`k m N : ℕ` and `r : Fin k → Fin (N + 1)`, `r` is a misère P-position in
`multiTheaterGame (fun _ ↦ m) (fun _ ↦ N)` iff the product of `posToMisereQuotient (r i)` in
`(singleTheaterGame m N).MisereQuotient _` belongs to `(singleTheaterGame m N).misereLossSet _`. -/
theorem multiTheaterGame_isMiserePPosition_iff_prod_mem_misereLossSet {k m N : ℕ}
    (r : Fin k → Fin (N + 1)) :
    (multiTheaterGame (fun _ : Fin k ↦ m) (fun _ : Fin k ↦ N)).IsMiserePPosition
        multiTheaterGame_wellFounded_flip r ↔
      (∏ i : Fin k, (singleTheaterGame m N).posToMisereQuotient
          singleTheaterGame_wellFounded_flip (r i)) ∈
        (singleTheaterGame m N).misereLossSet singleTheaterGame_wellFounded_flip := by
  have h := Digraph.piCartesianSum_isMiserePPosition_iff_multisetSum
    (G := singleTheaterGame m N)
    singleTheaterGame_wellFounded_flip
    (multiTheaterGame_wellFounded_flip (m := fun _ : Fin k ↦ m) (N := fun _ : Fin k ↦ N)) r
  exact h.trans <|
    (Digraph.toMisereQuotient_mem_misereLossSet_iff).symm.trans <| by
      rw [toMisereQuotient_tupleToMultiset_eq_prod]

/-- **Multi-Theater Bounded Misère Stability via the Unbounded Finite Monoid.** For any `k m : ℕ`,
arbitrary per-theater horizons `N : Fin k → ℕ`, and `r : ∀ i : Fin k, Fin (N i + 1)`, `r` is a
misère P-position in `multiTheaterGame (fun _ ↦ m) N` iff the product of
`(singleTheaterSubtractionGame m).posToMisereQuotient _ (r i).1` lies in
`(singleTheaterSubtractionGame m).misereLossSet _`. -/
theorem multiTheaterGame_isMiserePPosition_iff_prod_mem_misereLossSet_unbounded {k m : ℕ}
    {N : Fin k → ℕ} (r : ∀ i : Fin k, Fin (N i + 1)) :
    (multiTheaterGame (fun _ : Fin k ↦ m) N).IsMiserePPosition
        multiTheaterGame_wellFounded_flip r ↔
      (∏ i : Fin k, (singleTheaterSubtractionGame m).posToMisereQuotient
          singleTheaterSubtractionGame_wellFounded_flip (r i).1) ∈
        (singleTheaterSubtractionGame m).misereLossSet
          singleTheaterSubtractionGame_wellFounded_flip := by
  rw [multiTheaterGame_isMiserePPosition_iff,
    multiTheaterSubtractionGame_isMiserePPosition_iff_prod_mem_misereLossSet]

/-- **Heterogeneous Multi-Theater Tame Misère Theorem (Unbounded).** For every `k : ℕ`, arbitrary
escalation bounds `m : Fin k → ℕ`, and `r : Fin k → ℕ`, `r` is a misère P-position in
`multiTheaterSubtractionGame m` iff the bitwise XOR of `r i % (m i + 1)` equals `1` when all
`r i % (m i + 1) ≤ 1`, and equals `0` otherwise. -/
theorem multiTheaterSubtractionGame_isMiserePPosition_iff {k : ℕ} (m : Fin k → ℕ)
    (r : Fin k → ℕ) :
    (multiTheaterSubtractionGame m).IsMiserePPosition
        multiTheaterSubtractionGame_wellFounded_flip r ↔
      (if ∀ i : Fin k, r i % (m i + 1) ≤ 1 then
        (List.ofFn fun i : Fin k ↦ r i % (m i + 1)).foldr (· ^^^ ·) 0 = 1
      else
        (List.ofFn fun i : Fin k ↦ r i % (m i + 1)).foldr (· ^^^ ·) 0 = 0) := by
  have htame : ∀ i : Fin k, (singleTheaterSubtractionGame (m i)).IsMisereTame
      singleTheaterSubtractionGame_wellFounded_flip
      singleTheaterSubtractionGame_isOutLocallyFinite :=
    fun i ↦ Digraph.subtractionGame_Icc_isMisereTame (m i)
  have hg : ∀ i : Fin k,
      (singleTheaterSubtractionGame (m i)).grundy singleTheaterSubtractionGame_wellFounded_flip
        singleTheaterSubtractionGame_isOutLocallyFinite (r i) = r i % (m i + 1) :=
    fun i ↦ Digraph.subtractionGame_Icc_grundy (m i) (r i)
  have hmain := Digraph.piCartesianSum_isMiserePPosition_iff_of_isMisereTame htame
    (multiTheaterSubtractionGame_wellFounded_flip (m := m)) r
  refine hmain.trans ?_
  have hlist : (List.ofFn fun i : Fin k ↦ (singleTheaterSubtractionGame (m i)).grundy
      singleTheaterSubtractionGame_wellFounded_flip
      singleTheaterSubtractionGame_isOutLocallyFinite (r i)) =
      List.ofFn fun i : Fin k ↦ r i % (m i + 1) := by
    congr 1
    ext i
    exact hg i
  have hcond : (∀ i : Fin k, (singleTheaterSubtractionGame (m i)).grundy
      singleTheaterSubtractionGame_wellFounded_flip
      singleTheaterSubtractionGame_isOutLocallyFinite (r i) ≤ 1) ↔
      (∀ i : Fin k, r i % (m i + 1) ≤ 1) := by
    refine forall_congr' fun i ↦ ?_
    rw [hg i]
  by_cases h1 : ∀ i : Fin k, r i % (m i + 1) ≤ 1
  · rw [ite_eq_left (hcond.mpr h1), ite_eq_left h1, hlist]
  · rw [ite_eq_right (hcond.not.mpr h1), ite_eq_right h1, hlist]

/-- **Heterogeneous Multi-Theater Tame Misère Theorem (Bounded).** For every `k : ℕ`, arbitrary
escalation bounds `m : Fin k → ℕ` and horizons `N : Fin k → ℕ`, and `r : ∀ i, Fin (N i + 1)`,
`r` is a misère P-position in `multiTheaterGame m N` iff the bitwise XOR of `(r i).1 % (m i + 1)`
equals `1` when all `(r i).1 % (m i + 1) ≤ 1`, and equals `0` otherwise. -/
theorem multiTheaterGame_isMiserePPosition_iff_xor {k : ℕ} (m N : Fin k → ℕ)
    (r : ∀ i : Fin k, Fin (N i + 1)) :
    (multiTheaterGame m N).IsMiserePPosition multiTheaterGame_wellFounded_flip r ↔
      (if ∀ i : Fin k, (r i).1 % (m i + 1) ≤ 1 then
        (List.ofFn fun i : Fin k ↦ (r i).1 % (m i + 1)).foldr (· ^^^ ·) 0 = 1
      else
        (List.ofFn fun i : Fin k ↦ (r i).1 % (m i + 1)).foldr (· ^^^ ·) 0 = 0) := by
  rw [multiTheaterGame_isMiserePPosition_iff]
  exact multiTheaterSubtractionGame_isMiserePPosition_iff m (fun i ↦ (r i).1)

/-- Computable decidability of misère P-positions for unbounded multi-theater escalation games. -/
instance instDecidablePredMultiTheaterSubtractionGameIsMiserePPosition {k : ℕ} (m : Fin k → ℕ) :
    DecidablePred ((multiTheaterSubtractionGame m).IsMiserePPosition
      multiTheaterSubtractionGame_wellFounded_flip) :=
  fun r ↦ decidable_of_iff' _ (multiTheaterSubtractionGame_isMiserePPosition_iff m r)

/-- Computable decidability of misère P-positions for bounded multi-theater escalation games. -/
instance instDecidablePredMultiTheaterGameIsMiserePPosition {k : ℕ} (m N : Fin k → ℕ) :
    DecidablePred ((multiTheaterGame m N).IsMiserePPosition multiTheaterGame_wellFounded_flip) :=
  fun r ↦ decidable_of_iff' _ (multiTheaterGame_isMiserePPosition_iff_xor m N r)

end Tractability

/-! ### 3. The `m = 2` Misère Quotient Monoid and Isomorphism with `⟨a, b | a^2 = 1, b^3 = b⟩` -/

section MisereQuotientMTwo

/-- The Plambeck–Siegel misère quotient monoid of `singleTheaterSubtractionGame 2` (`S = {1, 2}`).
-/
abbrev MisereQuotientTwo : Type :=
  (singleTheaterSubtractionGame 2).MisereQuotient singleTheaterSubtractionGame_wellFounded_flip

/-- Generator `quotA` in `MisereQuotientTwo`, the class of a single heap of size `1`. -/
@[expose] noncomputable def quotA : MisereQuotientTwo :=
  (singleTheaterSubtractionGame 2).posToMisereQuotient
    singleTheaterSubtractionGame_wellFounded_flip 1

/-- Definitional unfolding of `quotA`. -/
lemma quotA_def :
    quotA = (singleTheaterSubtractionGame 2).posToMisereQuotient
      singleTheaterSubtractionGame_wellFounded_flip 1 := rfl

/-- Generator `quotB` in `MisereQuotientTwo`, the class of a single heap of size `2`. -/
@[expose] noncomputable def quotB : MisereQuotientTwo :=
  (singleTheaterSubtractionGame 2).posToMisereQuotient
    singleTheaterSubtractionGame_wellFounded_flip 2

/-- Definitional unfolding of `quotB`. -/
lemma quotB_def :
    quotB = (singleTheaterSubtractionGame 2).posToMisereQuotient
      singleTheaterSubtractionGame_wellFounded_flip 2 := rfl

/-- The losing subset `misereLossSetTwo ⊆ MisereQuotientTwo`. -/
@[expose] def misereLossSetTwo : Set MisereQuotientTwo :=
  (singleTheaterSubtractionGame 2).misereLossSet singleTheaterSubtractionGame_wellFounded_flip

/-- Definitional unfolding of `misereLossSetTwo`. -/
lemma misereLossSetTwo_def :
    misereLossSetTwo = (singleTheaterSubtractionGame 2).misereLossSet
      singleTheaterSubtractionGame_wellFounded_flip := rfl

/-- The misère P-position outcome `twoStepHeapOutcome p q` of `p` heaps of size `1` and `q` heaps
of size `2` in `(singleTheaterSubtractionGame 2).multisetSum`. -/
@[expose] def twoStepHeapOutcome (p q : ℕ) : Prop :=
  (singleTheaterSubtractionGame 2).multisetSum.IsMiserePPosition
    (Digraph.multisetSum_wellFounded_flip singleTheaterSubtractionGame_wellFounded_flip)
    (Multiset.replicate p 1 + Multiset.replicate q 2)

/-- Definitional unfolding of `twoStepHeapOutcome`. -/
lemma twoStepHeapOutcome_def (p q : ℕ) :
    twoStepHeapOutcome p q =
      (singleTheaterSubtractionGame 2).multisetSum.IsMiserePPosition
        (Digraph.multisetSum_wellFounded_flip singleTheaterSubtractionGame_wellFounded_flip)
        (Multiset.replicate p 1 + Multiset.replicate q 2) := rfl

private lemma multisetGrundyXor_two_replicate_one (p : ℕ) :
    (singleTheaterSubtractionGame 2).multisetGrundyXor
      singleTheaterSubtractionGame_wellFounded_flip
      singleTheaterSubtractionGame_isOutLocallyFinite (Multiset.replicate p 1) = p % 2 := by
  induction p with
  | zero => rfl
  | succ p ih =>
    have hg1 : (singleTheaterSubtractionGame 2).grundy
        singleTheaterSubtractionGame_wellFounded_flip
        singleTheaterSubtractionGame_isOutLocallyFinite 1 = 1 :=
      Digraph.subtractionGame_Icc_grundy 2 1
    rw [Multiset.replicate_succ, Digraph.multisetGrundyXor_cons, ih, hg1]
    rcases Nat.mod_two_eq_zero_or_one p with h | h <;> (rw [h, Nat.add_mod, h]; decide)

private lemma multisetGrundyXor_two_replicate_two (q : ℕ) :
    (singleTheaterSubtractionGame 2).multisetGrundyXor
      singleTheaterSubtractionGame_wellFounded_flip
      singleTheaterSubtractionGame_isOutLocallyFinite (Multiset.replicate q 2) =
      2 * (q % 2) := by
  induction q with
  | zero => rfl
  | succ q ih =>
    have hg2 : (singleTheaterSubtractionGame 2).grundy
        singleTheaterSubtractionGame_wellFounded_flip
        singleTheaterSubtractionGame_isOutLocallyFinite 2 = 2 :=
      Digraph.subtractionGame_Icc_grundy 2 2
    rw [Multiset.replicate_succ, Digraph.multisetGrundyXor_cons, ih, hg2]
    rcases Nat.mod_two_eq_zero_or_one q with h | h <;> (rw [h, Nat.add_mod, h]; decide)

/-- Exact closed-form characterization of `twoStepHeapOutcome p q` for all `p, q : ℕ`:
`p` heaps of size `1` and `q` heaps of size `2` form a misère P-position iff either `q = 0` and
`p` is odd, or `p` is even and `q ≥ 2` is even. -/
theorem twoStepHeapOutcome_iff (p q : ℕ) :
    twoStepHeapOutcome p q ↔ (q = 0 ∧ p % 2 = 1) ∨ (p % 2 = 0 ∧ 2 ≤ q ∧ q % 2 = 0) := by
  have htame := Digraph.multisetSum_isMiserePPosition_iff_of_isMisereTame
    (G := singleTheaterSubtractionGame 2)
    (Digraph.subtractionGame_Icc_isMisereTame 2)
    (Multiset.replicate p 1 + Multiset.replicate q 2)
  rw [twoStepHeapOutcome_def, htame]
  have hxor : (singleTheaterSubtractionGame 2).multisetGrundyXor
      singleTheaterSubtractionGame_wellFounded_flip
      singleTheaterSubtractionGame_isOutLocallyFinite
      (Multiset.replicate p 1 + Multiset.replicate q 2) = (p % 2) ^^^ (2 * (q % 2)) := by
    rw [Digraph.multisetGrundyXor_add, multisetGrundyXor_two_replicate_one,
      multisetGrundyXor_two_replicate_two]
  have hle : (∀ u ∈ Multiset.replicate p 1 + Multiset.replicate q 2,
      (singleTheaterSubtractionGame 2).grundy singleTheaterSubtractionGame_wellFounded_flip
        singleTheaterSubtractionGame_isOutLocallyFinite u ≤ 1) ↔ q = 0 := by
    constructor
    · intro h
      by_contra hq0
      have h2le := h 2 (Multiset.mem_add.mpr (.inr (Multiset.mem_replicate.mpr ⟨hq0, rfl⟩)))
      have hg2 : (singleTheaterSubtractionGame 2).grundy
          singleTheaterSubtractionGame_wellFounded_flip
          singleTheaterSubtractionGame_isOutLocallyFinite 2 = 2 :=
        Digraph.subtractionGame_Icc_grundy 2 2
      omega
    · rintro rfl u hu
      rw [Multiset.replicate_zero, add_zero, Multiset.mem_replicate] at hu
      rcases hu with ⟨_, rfl⟩
      have hg1 : (singleTheaterSubtractionGame 2).grundy
          singleTheaterSubtractionGame_wellFounded_flip
          singleTheaterSubtractionGame_isOutLocallyFinite 1 = 1 :=
        Digraph.subtractionGame_Icc_grundy 2 1
      omega
  by_cases hq : q = 0
  · rw [ite_eq_left (hle.mpr hq), hxor, hq]
    rcases Nat.mod_two_eq_zero_or_one p with hp | hp <;> (rw [hp]; decide)
  · rw [ite_eq_right (hle.not.mpr hq), hxor]
    rcases Nat.mod_two_eq_zero_or_one p with hp | hp <;>
      rcases Nat.mod_two_eq_zero_or_one q with hq2 | hq2 <;> rw [hp, hq2]
    · change 0 = 0 ↔ (q = 0 ∧ 0 = 1) ∨ (0 = 0 ∧ 2 ≤ q ∧ 0 = 0)
      exact ⟨fun _ ↦ .inr ⟨rfl, by omega, rfl⟩, fun _ ↦ rfl⟩
    · change 2 = 0 ↔ (q = 0 ∧ 0 = 1) ∨ (0 = 0 ∧ 2 ≤ q ∧ 1 = 0)
      exact ⟨fun h ↦ (by cases h), fun h ↦ h.elim (fun h1 ↦ (hq h1.1).elim)
        fun h1 ↦ (by cases h1.2.2)⟩
    · change 1 = 0 ↔ (q = 0 ∧ 1 = 1) ∨ (1 = 0 ∧ 2 ≤ q ∧ 0 = 0)
      exact ⟨fun h ↦ (by cases h), fun h ↦ h.elim (fun h1 ↦ (hq h1.1).elim)
        fun h1 ↦ (by cases h1.1)⟩
    · change 3 = 0 ↔ (q = 0 ∧ 1 = 1) ∨ (1 = 0 ∧ 2 ≤ q ∧ 1 = 0)
      exact ⟨fun h ↦ (by cases h), fun h ↦ h.elim (fun h1 ↦ (hq h1.1).elim)
        fun h1 ↦ (by cases h1.1)⟩

/-- Computable decidability of `twoStepHeapOutcome`. -/
instance instDecidableRelTwoStepHeapOutcome : DecidableRel twoStepHeapOutcome :=
  fun p q ↦ decidable_of_iff' _ (twoStepHeapOutcome_iff p q)

/-- Full `5 × 5` backward-induction outcome table for `twoStepHeapOutcome p q` (`0 ≤ p, q ≤ 4`). -/
theorem twoStepHeapOutcome_table :
    (¬ twoStepHeapOutcome 0 0 ∧ ¬ twoStepHeapOutcome 0 1 ∧ twoStepHeapOutcome 0 2 ∧
      ¬ twoStepHeapOutcome 0 3 ∧ twoStepHeapOutcome 0 4) ∧
    (twoStepHeapOutcome 1 0 ∧ ¬ twoStepHeapOutcome 1 1 ∧ ¬ twoStepHeapOutcome 1 2 ∧
      ¬ twoStepHeapOutcome 1 3 ∧ ¬ twoStepHeapOutcome 1 4) ∧
    (¬ twoStepHeapOutcome 2 0 ∧ ¬ twoStepHeapOutcome 2 1 ∧ twoStepHeapOutcome 2 2 ∧
      ¬ twoStepHeapOutcome 2 3 ∧ twoStepHeapOutcome 2 4) ∧
    (twoStepHeapOutcome 3 0 ∧ ¬ twoStepHeapOutcome 3 1 ∧ ¬ twoStepHeapOutcome 3 2 ∧
      ¬ twoStepHeapOutcome 3 3 ∧ ¬ twoStepHeapOutcome 3 4) ∧
    (¬ twoStepHeapOutcome 4 0 ∧ ¬ twoStepHeapOutcome 4 1 ∧ twoStepHeapOutcome 4 2 ∧
      ¬ twoStepHeapOutcome 4 3 ∧ twoStepHeapOutcome 4 4) := by
  decide

/-- Period-`2` invariance in the number of size-`1` heaps: `twoStepHeapOutcome (p + 2) q` holds
iff `twoStepHeapOutcome p q` holds. -/
theorem twoStepHeapOutcome_add_two_left (p q : ℕ) :
    twoStepHeapOutcome (p + 2) q ↔ twoStepHeapOutcome p q := by
  simp only [twoStepHeapOutcome_iff, Nat.add_mod_right]

/-- Period-`2` invariance in the number of size-`2` heaps when `1 ≤ q`:
`twoStepHeapOutcome p (q + 2)` holds iff `twoStepHeapOutcome p q` holds. -/
theorem twoStepHeapOutcome_add_two_right (p : ℕ) {q : ℕ} (hq : 1 ≤ q) :
    twoStepHeapOutcome p (q + 2) ↔ twoStepHeapOutcome p q := by
  simp only [twoStepHeapOutcome_iff, Nat.add_mod_right]
  omega

/-- Sharpness of `1 ≤ q` in `twoStepHeapOutcome_add_two_right`: adding two heaps of size `2` to
`(0, 0)` flips the outcome from N-position to P-position. -/
theorem twoStepHeapOutcome_zero_two_not_iff_zero_zero :
    twoStepHeapOutcome 0 2 ∧ ¬ twoStepHeapOutcome 0 0 ∧
      ¬ (twoStepHeapOutcome 0 2 ↔ twoStepHeapOutcome 0 0) := by
  decide

/-- For every heap size `r : ℕ`, `{r}` and `{r % 3}` are Plambeck–Siegel misère-equivalent in
`singleTheaterSubtractionGame 2`. -/
theorem misereEquiv_mod_three (r : ℕ) :
    (singleTheaterSubtractionGame 2).misereEquiv
      singleTheaterSubtractionGame_wellFounded_flip {r} {r % 3} := by
  intro Z
  have hr := Digraph.multisetSum_isMiserePPosition_iff_of_isMisereTame
    (G := singleTheaterSubtractionGame 2) (Digraph.subtractionGame_Icc_isMisereTame 2) ({r} + Z)
  have hrm := Digraph.multisetSum_isMiserePPosition_iff_of_isMisereTame
    (G := singleTheaterSubtractionGame 2) (Digraph.subtractionGame_Icc_isMisereTame 2)
    ({r % 3} + Z)
  rw [hr, hrm]
  have hgr : (singleTheaterSubtractionGame 2).grundy
      singleTheaterSubtractionGame_wellFounded_flip
      singleTheaterSubtractionGame_isOutLocallyFinite r =
      (singleTheaterSubtractionGame 2).grundy
        singleTheaterSubtractionGame_wellFounded_flip
        singleTheaterSubtractionGame_isOutLocallyFinite (r % 3) := by
    have h1 : (singleTheaterSubtractionGame 2).grundy
        singleTheaterSubtractionGame_wellFounded_flip
        singleTheaterSubtractionGame_isOutLocallyFinite r = r % 3 :=
      Digraph.subtractionGame_Icc_grundy 2 r
    have h2 : (singleTheaterSubtractionGame 2).grundy
        singleTheaterSubtractionGame_wellFounded_flip
        singleTheaterSubtractionGame_isOutLocallyFinite (r % 3) = (r % 3) % 3 :=
      Digraph.subtractionGame_Icc_grundy 2 (r % 3)
    rw [h1, h2, Nat.mod_mod]
  have hxor : (singleTheaterSubtractionGame 2).multisetGrundyXor
      singleTheaterSubtractionGame_wellFounded_flip
      singleTheaterSubtractionGame_isOutLocallyFinite ({r} + Z) =
      (singleTheaterSubtractionGame 2).multisetGrundyXor
        singleTheaterSubtractionGame_wellFounded_flip
        singleTheaterSubtractionGame_isOutLocallyFinite ({r % 3} + Z) := by
    rw [Digraph.multisetGrundyXor_add, Digraph.multisetGrundyXor_add,
      Digraph.multisetGrundyXor_singleton, Digraph.multisetGrundyXor_singleton, hgr]
  have hcond : (∀ u ∈ ({r} : Multiset ℕ) + Z, (singleTheaterSubtractionGame 2).grundy
      singleTheaterSubtractionGame_wellFounded_flip
      singleTheaterSubtractionGame_isOutLocallyFinite u ≤ 1) ↔
      (∀ u ∈ ({r % 3} : Multiset ℕ) + Z, (singleTheaterSubtractionGame 2).grundy
        singleTheaterSubtractionGame_wellFounded_flip
        singleTheaterSubtractionGame_isOutLocallyFinite u ≤ 1) := by
    simp only [Multiset.mem_add, Multiset.mem_singleton]
    refine ⟨fun h u hu ↦ hu.elim (fun hu0 ↦ hu0 ▸ hgr ▸ h r (.inl rfl)) fun huZ ↦ h u (.inr huZ),
      fun h u hu ↦ hu.elim (fun hu0 ↦ hu0 ▸ hgr.symm ▸ h (r % 3) (.inl rfl))
        fun huZ ↦ h u (.inr huZ)⟩
  rw [hxor]
  by_cases h1 : ∀ u ∈ ({r} : Multiset ℕ) + Z, (singleTheaterSubtractionGame 2).grundy
      singleTheaterSubtractionGame_wellFounded_flip
      singleTheaterSubtractionGame_isOutLocallyFinite u ≤ 1
  · rw [ite_eq_left h1, ite_eq_left (hcond.mp h1)]
  · rw [ite_eq_right h1, ite_eq_right (hcond.not.mp h1)]

/-- Every heap size `r : ℕ` has the same image as `r % 3` in `MisereQuotientTwo`. -/
theorem posToMisereQuotient_two_mod_three (r : ℕ) :
    (singleTheaterSubtractionGame 2).posToMisereQuotient
        singleTheaterSubtractionGame_wellFounded_flip r =
      (singleTheaterSubtractionGame 2).posToMisereQuotient
        singleTheaterSubtractionGame_wellFounded_flip (r % 3) := by
  rw [← Digraph.toMisereQuotient_ofAdd_singleton, ← Digraph.toMisereQuotient_ofAdd_singleton,
    Digraph.toMisereQuotient_ofAdd_eq_iff]
  exact misereEquiv_mod_three r

private def mulFinThree (y₁ y₂ : Fin 3) : Fin 3 :=
  if y₁ = 0 then y₂ else if y₂ = 0 then y₁ else if y₁ = y₂ then 2 else 1

@[ext]
private structure ModelTwo where
  fst : ZMod 2
  snd : Fin 3
  deriving DecidableEq

private def modelTwoEquiv : ModelTwo ≃ ZMod 2 × Fin 3 where
  toFun m := (m.fst, m.snd)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance : Fintype ModelTwo := Fintype.ofEquiv (ZMod 2 × Fin 3) modelTwoEquiv.symm

private instance : One ModelTwo := ⟨⟨0, 0⟩⟩

private instance : Mul ModelTwo := ⟨fun u v ↦ ⟨u.fst + v.fst, mulFinThree u.snd v.snd⟩⟩

private instance : CommMonoid ModelTwo where
  mul_assoc a b c := by revert a b c; decide
  one_mul a := by revert a; decide
  mul_one a := by revert a; decide
  mul_comm a b := by revert a b; decide

private lemma zmod_two_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide

private lemma fin_three_cases (y : Fin 3) : y = 0 ∨ y = 1 ∨ y = 2 := by revert y; decide

private def modelTwoLoss : Set ModelTwo := {⟨1, 0⟩, ⟨0, 2⟩}

private instance : DecidablePred (· ∈ modelTwoLoss) := fun m ↦ by
  change Decidable (m = ⟨1, 0⟩ ∨ m = ⟨0, 2⟩)
  infer_instance

private lemma modelTwoLoss_sep :
    ∀ q₁ q₂ : ModelTwo, (∀ r : ModelTwo, q₁ * r ∈ modelTwoLoss ↔ q₂ * r ∈ modelTwoLoss) →
      q₁ = q₂ := by decide

private def heapToModelTwo (r : ℕ) : ModelTwo :=
  if r % 3 = 1 then ⟨1, 0⟩ else if r % 3 = 2 then ⟨0, 1⟩ else ⟨0, 0⟩

private lemma heapToModelTwo_one : heapToModelTwo 1 = ⟨1, 0⟩ := by decide

private lemma heapToModelTwo_two : heapToModelTwo 2 = ⟨0, 1⟩ := by decide

private def multisetToModelTwo : Multiplicative (Multiset ℕ) →* ModelTwo where
  toFun m := (m.toAdd.map heapToModelTwo).prod
  map_one' := rfl
  map_mul' m₁ m₂ := by simp [Multiset.map_add, Multiset.prod_add]

private lemma multisetToModelTwo_singleton (r : ℕ) :
    multisetToModelTwo (Multiplicative.ofAdd {r}) = heapToModelTwo r := by
  change (({r} : Multiset ℕ).map heapToModelTwo).prod = heapToModelTwo r
  simp

private lemma multisetToModelTwo_surj : Function.Surjective multisetToModelTwo := by
  rintro ⟨x, y⟩
  rcases zmod_two_cases x with rfl | rfl <;> rcases fin_three_cases y with rfl | rfl | rfl
  · exact ⟨Multiplicative.ofAdd 0, rfl⟩
  · exact ⟨Multiplicative.ofAdd {2}, by rw [multisetToModelTwo_singleton]; decide⟩
  · exact ⟨Multiplicative.ofAdd ({2} + {2}), by
      rw [ofAdd_add, map_mul, multisetToModelTwo_singleton]; decide⟩
  · exact ⟨Multiplicative.ofAdd {1}, by rw [multisetToModelTwo_singleton]; decide⟩
  · exact ⟨Multiplicative.ofAdd ({1} + {2}), by
      rw [ofAdd_add, map_mul, multisetToModelTwo_singleton, multisetToModelTwo_singleton]; decide⟩
  · exact ⟨Multiplicative.ofAdd ({1} + ({2} + {2})), by
      rw [ofAdd_add, ofAdd_add, map_mul, map_mul, multisetToModelTwo_singleton,
        multisetToModelTwo_singleton]; decide⟩

private def modelTwoVal (m : ModelTwo) : ℕ :=
  m.fst.val + (if m.snd = 1 then 2 else 0)

private lemma modelTwoVal_mul_a :
    ∀ m : ModelTwo, 1 ^^^ modelTwoVal m = modelTwoVal (⟨1, 0⟩ * m) := by decide

private lemma modelTwoVal_mul_b :
    ∀ m : ModelTwo, 2 ^^^ modelTwoVal m = modelTwoVal (⟨0, 1⟩ * m) := by decide

private lemma modelTwoLoss_iff_val :
    ∀ m : ModelTwo,
      (if m.snd = 0 then modelTwoVal m = 1 else modelTwoVal m = 0) ↔ m ∈ modelTwoLoss := by
  decide

private lemma modelTwo_snd_eq_zero_mul (u v : ModelTwo) :
    (u * v).snd = 0 ↔ u.snd = 0 ∧ v.snd = 0 := by revert u v; decide

private lemma multisetToModelTwo_invariant (M : Multiset ℕ) :
    ((multisetToModelTwo (Multiplicative.ofAdd M)).snd = 0 ↔
        ∀ u ∈ M, (singleTheaterSubtractionGame 2).grundy
          singleTheaterSubtractionGame_wellFounded_flip
          singleTheaterSubtractionGame_isOutLocallyFinite u ≤ 1) ∧
      (singleTheaterSubtractionGame 2).multisetGrundyXor
        singleTheaterSubtractionGame_wellFounded_flip
        singleTheaterSubtractionGame_isOutLocallyFinite M =
        modelTwoVal (multisetToModelTwo (Multiplicative.ofAdd M)) := by
  induction M using Multiset.induction_on with
  | empty =>
    refine ⟨⟨fun _ u hu ↦ False.elim (Multiset.notMem_zero u hu), fun _ ↦ rfl⟩, rfl⟩
  | cons u C ih =>
    have hmul : multisetToModelTwo (Multiplicative.ofAdd (u ::ₘ C)) =
        heapToModelTwo u * multisetToModelTwo (Multiplicative.ofAdd C) := by
      rw [← Multiset.singleton_add, ofAdd_add, map_mul, multisetToModelTwo_singleton]
    have hgu : (singleTheaterSubtractionGame 2).grundy
        singleTheaterSubtractionGame_wellFounded_flip
        singleTheaterSubtractionGame_isOutLocallyFinite u = u % 3 :=
      Digraph.subtractionGame_Icc_grundy 2 u
    have hu_cases : u % 3 = 0 ∨ u % 3 = 1 ∨ u % 3 = 2 := by omega
    constructor
    · rw [hmul, modelTwo_snd_eq_zero_mul, ih.1]
      have husnd : (heapToModelTwo u).snd = 0 ↔
          (singleTheaterSubtractionGame 2).grundy singleTheaterSubtractionGame_wellFounded_flip
            singleTheaterSubtractionGame_isOutLocallyFinite u ≤ 1 := by
        rw [hgu]
        rcases hu_cases with h | h | h <;> simp [heapToModelTwo, h]
      rw [husnd]
      exact ⟨fun ⟨hu1, hC⟩ v hv ↦ (Multiset.mem_cons.mp hv).elim (fun hvu ↦ hvu ▸ hu1) (hC v),
        fun h ↦ ⟨h u (Multiset.mem_cons_self u C), fun v hv ↦ h v (Multiset.mem_cons_of_mem hv)⟩⟩
    · rw [Digraph.multisetGrundyXor_cons, hgu, ih.2, hmul]
      rcases hu_cases with h | h | h
      · have h1 : heapToModelTwo u = 1 := by simp [heapToModelTwo, h]; rfl
        rw [h, h1, one_mul, Nat.zero_xor]
      · have ha : heapToModelTwo u = ⟨1, 0⟩ := by simp [heapToModelTwo, h]
        rw [h, ha, modelTwoVal_mul_a]
      · have hb : heapToModelTwo u = ⟨0, 1⟩ := by simp [heapToModelTwo, h]
        rw [h, hb, modelTwoVal_mul_b]

private lemma multisetToModelTwo_hp (M : Multiset ℕ) :
    (singleTheaterSubtractionGame 2).multisetSum.IsMiserePPosition
        (Digraph.multisetSum_wellFounded_flip singleTheaterSubtractionGame_wellFounded_flip) M ↔
      multisetToModelTwo (Multiplicative.ofAdd M) ∈ modelTwoLoss := by
  have h := Digraph.multisetSum_isMiserePPosition_iff_of_isMisereTame
    (G := singleTheaterSubtractionGame 2) (Digraph.subtractionGame_Icc_isMisereTame 2) M
  rw [h]
  obtain ⟨hsnd, hval⟩ := multisetToModelTwo_invariant M
  rw [hval, ← modelTwoLoss_iff_val]
  by_cases h1 : ∀ u ∈ M, (singleTheaterSubtractionGame 2).grundy
      singleTheaterSubtractionGame_wellFounded_flip
      singleTheaterSubtractionGame_isOutLocallyFinite u ≤ 1
  · rw [ite_eq_left h1, ite_eq_left (hsnd.mpr h1)]
  · rw [ite_eq_right h1, ite_eq_right (hsnd.not.mpr h1)]

private noncomputable def misereQuotientTwoEquivModelTwo : MisereQuotientTwo ≃* ModelTwo :=
  Digraph.MisereQuotient.mulEquivOfReduced (singleTheaterSubtractionGame 2)
    singleTheaterSubtractionGame_wellFounded_flip multisetToModelTwo multisetToModelTwo_surj
    modelTwoLoss_sep multisetToModelTwo_hp

private lemma misereQuotientTwoEquivModelTwo_quotA :
    misereQuotientTwoEquivModelTwo quotA = ⟨1, 0⟩ := by
  have h := Digraph.MisereQuotient.mulEquivOfReduced_toMisereQuotient
    (singleTheaterSubtractionGame 2) singleTheaterSubtractionGame_wellFounded_flip
    multisetToModelTwo multisetToModelTwo_surj modelTwoLoss_sep multisetToModelTwo_hp
    (Multiplicative.ofAdd {1})
  change misereQuotientTwoEquivModelTwo
      ((singleTheaterSubtractionGame 2).toMisereQuotient
        singleTheaterSubtractionGame_wellFounded_flip (Multiplicative.ofAdd {1})) =
    multisetToModelTwo (Multiplicative.ofAdd {1}) at h
  have hq : quotA = (singleTheaterSubtractionGame 2).toMisereQuotient
      singleTheaterSubtractionGame_wellFounded_flip (Multiplicative.ofAdd {1}) := by
    rw [quotA_def, Digraph.toMisereQuotient_ofAdd_singleton]
  rw [hq, h, multisetToModelTwo_singleton, heapToModelTwo_one]

private lemma misereQuotientTwoEquivModelTwo_quotB :
    misereQuotientTwoEquivModelTwo quotB = ⟨0, 1⟩ := by
  have h := Digraph.MisereQuotient.mulEquivOfReduced_toMisereQuotient
    (singleTheaterSubtractionGame 2) singleTheaterSubtractionGame_wellFounded_flip
    multisetToModelTwo multisetToModelTwo_surj modelTwoLoss_sep multisetToModelTwo_hp
    (Multiplicative.ofAdd {2})
  change misereQuotientTwoEquivModelTwo
      ((singleTheaterSubtractionGame 2).toMisereQuotient
        singleTheaterSubtractionGame_wellFounded_flip (Multiplicative.ofAdd {2})) =
    multisetToModelTwo (Multiplicative.ofAdd {2}) at h
  have hq : quotB = (singleTheaterSubtractionGame 2).toMisereQuotient
      singleTheaterSubtractionGame_wellFounded_flip (Multiplicative.ofAdd {2}) := by
    rw [quotB_def, Digraph.toMisereQuotient_ofAdd_singleton]
  rw [hq, h, multisetToModelTwo_singleton, heapToModelTwo_two]

private def presentedToModelTwo : MisereTwoPresented →* ModelTwo :=
  PresentedMonoid.lift (fun b ↦ if b then ⟨0, 1⟩ else ⟨1, 0⟩) (by
    intro a b h
    rw [misereTwoRel_iff] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [map_mul, map_one, FreeMonoid.lift_eval_of, Bool.false_eq_true, ↓reduceIte] <;>
      decide)

private def modelTwoToPresentedFn (m : ModelTwo) : MisereTwoPresented :=
  match m.fst.val, m.snd.val with
  | 0, 0 => 1
  | 1, 0 => genA
  | 0, 1 => genB
  | 1, 1 => genA * genB
  | 0, 2 => genB ^ 2
  | _, _ => genA * genB ^ 2

private lemma modelTwoToPresentedFn_mul_genA (m : ModelTwo) :
    modelTwoToPresentedFn (⟨1, 0⟩ * m) = genA * modelTwoToPresentedFn m := by
  rcases m with ⟨x, y⟩
  rcases zmod_two_cases x with rfl | rfl <;> rcases fin_three_cases y with rfl | rfl | rfl
  · change genA = genA * 1; rw [mul_one]
  · change genA * genB = genA * genB; rfl
  · change genA * genB ^ 2 = genA * genB ^ 2; rfl
  · change 1 = genA * genA; exact genA_mul_genA.symm
  · change genB = genA * (genA * genB); rw [← mul_assoc, genA_mul_genA, one_mul]
  · change genB ^ 2 = genA * (genA * genB ^ 2); rw [← mul_assoc, genA_mul_genA, one_mul]

private lemma modelTwoToPresentedFn_mul_genB (m : ModelTwo) :
    modelTwoToPresentedFn (⟨0, 1⟩ * m) = genB * modelTwoToPresentedFn m := by
  rcases m with ⟨x, y⟩
  rcases zmod_two_cases x with rfl | rfl <;> rcases fin_three_cases y with rfl | rfl | rfl
  · change genB = genB * 1; rw [mul_one]
  · change genB ^ 2 = genB * genB; rw [pow_two]
  · change genB = genB * genB ^ 2; rw [← pow_succ', genB_cube]
  · change genA * genB = genB * genA; exact genA_comm_genB
  · change genA * genB ^ 2 = genB * (genA * genB); rw [mul_left_comm, ← pow_two]
  · change genA * genB = genB * (genA * genB ^ 2); rw [mul_left_comm, ← pow_succ', genB_cube]

private def modelTwoToPresented : ModelTwo →* MisereTwoPresented where
  toFun := modelTwoToPresentedFn
  map_one' := rfl
  map_mul' m₁ m₂ := by
    rcases m₁ with ⟨x₁, y₁⟩
    rcases zmod_two_cases x₁ with rfl | rfl <;> rcases fin_three_cases y₁ with rfl | rfl | rfl
    · change modelTwoToPresentedFn (1 * m₂) = 1 * modelTwoToPresentedFn m₂; rw [one_mul, one_mul]
    · exact modelTwoToPresentedFn_mul_genB m₂
    · have hbb : (⟨0, 2⟩ : ModelTwo) = ⟨0, 1⟩ * ⟨0, 1⟩ := by decide
      have hB2 : modelTwoToPresentedFn ⟨0, 2⟩ = genB * genB := pow_two genB
      calc
        modelTwoToPresentedFn (⟨0, 2⟩ * m₂)
            = modelTwoToPresentedFn (⟨0, 1⟩ * (⟨0, 1⟩ * m₂)) := by rw [hbb, mul_assoc]
        _ = genB * (genB * modelTwoToPresentedFn m₂) := by
          rw [modelTwoToPresentedFn_mul_genB, modelTwoToPresentedFn_mul_genB]
        _ = modelTwoToPresentedFn ⟨0, 2⟩ * modelTwoToPresentedFn m₂ := by rw [hB2, mul_assoc]
    · exact modelTwoToPresentedFn_mul_genA m₂
    · have hab : (⟨1, 1⟩ : ModelTwo) = ⟨1, 0⟩ * ⟨0, 1⟩ := by decide
      have hAB : modelTwoToPresentedFn ⟨1, 1⟩ = genA * genB := rfl
      calc
        modelTwoToPresentedFn (⟨1, 1⟩ * m₂)
            = modelTwoToPresentedFn (⟨1, 0⟩ * (⟨0, 1⟩ * m₂)) := by rw [hab, mul_assoc]
        _ = genA * (genB * modelTwoToPresentedFn m₂) := by
          rw [modelTwoToPresentedFn_mul_genA, modelTwoToPresentedFn_mul_genB]
        _ = modelTwoToPresentedFn ⟨1, 1⟩ * modelTwoToPresentedFn m₂ := by rw [hAB, mul_assoc]
    · have hab2 : (⟨1, 2⟩ : ModelTwo) = ⟨1, 0⟩ * (⟨0, 1⟩ * ⟨0, 1⟩) := by decide
      have hAB2 : modelTwoToPresentedFn ⟨1, 2⟩ = genA * (genB * genB) := by
        change genA * genB ^ 2 = genA * (genB * genB); rw [pow_two]
      calc
        modelTwoToPresentedFn (⟨1, 2⟩ * m₂)
            = modelTwoToPresentedFn (⟨1, 0⟩ * (⟨0, 1⟩ * (⟨0, 1⟩ * m₂))) := by
          rw [hab2, mul_assoc, mul_assoc]
        _ = genA * (genB * (genB * modelTwoToPresentedFn m₂)) := by
          rw [modelTwoToPresentedFn_mul_genA, modelTwoToPresentedFn_mul_genB,
            modelTwoToPresentedFn_mul_genB]
        _ = modelTwoToPresentedFn ⟨1, 2⟩ * modelTwoToPresentedFn m₂ := by
          rw [hAB2, mul_assoc, mul_assoc]

private def presentedEquivModelTwo : MisereTwoPresented ≃* ModelTwo where
  toFun := presentedToModelTwo
  invFun := modelTwoToPresented
  map_mul' := presentedToModelTwo.map_mul
  left_inv x := by
    have hcomp : modelTwoToPresented.comp presentedToModelTwo =
        MonoidHom.id MisereTwoPresented := by
      apply PresentedMonoid.ext; intro b; cases b
      · change modelTwoToPresentedFn (presentedToModelTwo genA) = genA
        have ha : presentedToModelTwo genA = ⟨1, 0⟩ := PresentedMonoid.lift_of _ _
        rw [ha]; rfl
      · change modelTwoToPresentedFn (presentedToModelTwo genB) = genB
        have hb : presentedToModelTwo genB = ⟨0, 1⟩ := PresentedMonoid.lift_of _ _
        rw [hb]; rfl
    exact congrArg (fun (f : MisereTwoPresented →* MisereTwoPresented) ↦ f x) hcomp
  right_inv m := by
    have ha : presentedToModelTwo genA = ⟨1, 0⟩ := PresentedMonoid.lift_of _ _
    have hb : presentedToModelTwo genB = ⟨0, 1⟩ := PresentedMonoid.lift_of _ _
    rcases m with ⟨x, y⟩
    rcases zmod_two_cases x with rfl | rfl <;> rcases fin_three_cases y with rfl | rfl | rfl
    · change presentedToModelTwo 1 = 1; exact map_one _
    · exact hb
    · change presentedToModelTwo (genB ^ 2) = ⟨0, 2⟩; rw [map_pow, hb]; decide
    · exact ha
    · change presentedToModelTwo (genA * genB) = ⟨1, 1⟩; rw [map_mul, ha, hb]; decide
    · change presentedToModelTwo (genA * genB ^ 2) = ⟨1, 2⟩; rw [map_mul, map_pow, ha, hb]; decide

/-- **Monoid Isomorphism for the `m = 2` Misère Quotient.** `MisereQuotientTwo` is canonically
isomorphic to `MisereTwoPresented` (`⟨a, b | a^2 = 1, b^3 = b, ab = ba⟩`), sending `quotA` to
`genA` and `quotB` to `genB`. -/
noncomputable def misereQuotientTwoEquivPresented :
    MisereQuotientTwo ≃* MisereTwoPresented :=
  misereQuotientTwoEquivModelTwo.trans presentedEquivModelTwo.symm

/-- `misereQuotientTwoEquivPresented` maps `quotA` to `genA`. -/
@[simp]
theorem misereQuotientTwoEquivPresented_quotA :
    misereQuotientTwoEquivPresented quotA = genA := by
  change presentedEquivModelTwo.symm (misereQuotientTwoEquivModelTwo quotA) = genA
  rw [misereQuotientTwoEquivModelTwo_quotA]
  rfl

/-- `misereQuotientTwoEquivPresented` maps `quotB` to `genB`. -/
@[simp]
theorem misereQuotientTwoEquivPresented_quotB :
    misereQuotientTwoEquivPresented quotB = genB := by
  change presentedEquivModelTwo.symm (misereQuotientTwoEquivModelTwo quotB) = genB
  rw [misereQuotientTwoEquivModelTwo_quotB]
  rfl

/-- `misereQuotientTwoEquivPresented.symm` maps `genA` to `quotA`. -/
@[simp]
theorem misereQuotientTwoEquivPresented_symm_genA :
    misereQuotientTwoEquivPresented.symm genA = quotA := by
  rw [← misereQuotientTwoEquivPresented_quotA, MulEquiv.symm_apply_apply]

/-- `misereQuotientTwoEquivPresented.symm` maps `genB` to `quotB`. -/
@[simp]
theorem misereQuotientTwoEquivPresented_symm_genB :
    misereQuotientTwoEquivPresented.symm genB = quotB := by
  rw [← misereQuotientTwoEquivPresented_quotB, MulEquiv.symm_apply_apply]

/-- The defining relation `quotA ^ 2 = 1` in `MisereQuotientTwo`. -/
theorem quotA_sq : quotA ^ 2 = 1 := by
  apply misereQuotientTwoEquivPresented.injective
  simp [genA_sq]

/-- The defining relation `quotA * quotA = 1` in `MisereQuotientTwo`. -/
theorem quotA_mul_quotA : quotA * quotA = 1 := by
  rw [← pow_two, quotA_sq]

/-- The defining relation `quotB ^ 3 = quotB` in `MisereQuotientTwo`. -/
theorem quotB_cube : quotB ^ 3 = quotB := by
  apply misereQuotientTwoEquivPresented.injective
  simp [genB_cube]

/-- **Universal Property of `MisereQuotientTwo`.** For any commutative monoid `M` and elements
`x, y : M` satisfying `x ^ 2 = 1` and `y ^ 3 = y`, there exists a unique monoid homomorphism
`φ : MisereQuotientTwo →* M` sending `quotA ↦ x` and `quotB ↦ y`. -/
theorem misereQuotientTwo_universal {M : Type*} [CommMonoid M] (x y : M)
    (hx : x ^ 2 = 1) (hy : y ^ 3 = y) :
    ∃! φ : MisereQuotientTwo →* M, φ quotA = x ∧ φ quotB = y := by
  let ψ : MisereTwoPresented →* M :=
    PresentedMonoid.lift (fun b ↦ if b then y else x) (by
      intro a b h
      rw [misereTwoRel_iff] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [← pow_two, hx]
      · simp only [map_mul, FreeMonoid.lift_eval_of, ↓reduceIte]
        calc
          y * y * y = y * (y * y) := mul_assoc y y y
          _ = y * y ^ 2 := by rw [pow_two]
          _ = y ^ 3 := (pow_succ' y 2).symm
          _ = y := hy
      · simp [mul_comm])
  refine ⟨ψ.comp misereQuotientTwoEquivPresented.toMonoidHom, ?_, fun φ' hφ' ↦ ?_⟩
  · constructor
    · change ψ (misereQuotientTwoEquivPresented quotA) = x
      rw [misereQuotientTwoEquivPresented_quotA]
      exact PresentedMonoid.lift_of _ _
    · change ψ (misereQuotientTwoEquivPresented quotB) = y
      rw [misereQuotientTwoEquivPresented_quotB]
      exact PresentedMonoid.lift_of _ _
  · have hcomp : φ'.comp misereQuotientTwoEquivPresented.symm.toMonoidHom = ψ := by
      apply PresentedMonoid.ext
      intro b
      cases b
      · change φ' (misereQuotientTwoEquivPresented.symm genA) = ψ genA
        rw [misereQuotientTwoEquivPresented_symm_genA, hφ'.1]
        have hψA : ψ genA = x := PresentedMonoid.lift_of _ _
        exact hψA.symm
      · change φ' (misereQuotientTwoEquivPresented.symm genB) = ψ genB
        rw [misereQuotientTwoEquivPresented_symm_genB, hφ'.2]
        have hψB : ψ genB = y := PresentedMonoid.lift_of _ _
        exact hψB.symm
    ext q
    have hq := congrArg (fun (f : MisereTwoPresented →* M) ↦ f (misereQuotientTwoEquivPresented q))
      hcomp
    simpa using hq

/-- `MisereQuotientTwo` has order six. -/
theorem card_misereQuotientTwo : Nat.card MisereQuotientTwo = 6 := by
  rw [Nat.card_congr misereQuotientTwoEquivModelTwo.toEquiv, Nat.card_eq_fintype_card]
  exact Fintype.card_congr modelTwoEquiv

/-- The six canonical monomials `1, quotA, quotB, quotA * quotB, quotB ^ 2, quotA * quotB ^ 2`
are pairwise distinct in `MisereQuotientTwo`. -/
theorem misereQuotientTwo_elements_nodup :
    ([1, quotA, quotB, quotA * quotB, quotB ^ 2, quotA * quotB ^ 2] :
      List MisereQuotientTwo).Nodup := by
  refine List.Nodup.of_map misereQuotientTwoEquivModelTwo ?_
  simp only [List.map_cons, List.map_nil, map_one, map_mul, map_pow,
    misereQuotientTwoEquivModelTwo_quotA, misereQuotientTwoEquivModelTwo_quotB]
  decide

/-- `MisereQuotientTwo` consists of the six elements
`{1, quotA, quotB, quotA * quotB, quotB ^ 2, quotA * quotB ^ 2}`. -/
theorem misereQuotientTwo_univ_eq :
    (Set.univ : Set MisereQuotientTwo) =
      {1, quotA, quotB, quotA * quotB, quotB ^ 2, quotA * quotB ^ 2} := by
  ext q
  simp only [Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff, true_iff]
  have ha := misereQuotientTwoEquivModelTwo_quotA
  have hb := misereQuotientTwoEquivModelTwo_quotB
  have hb2 : (⟨0, 1⟩ : ModelTwo) ^ 2 = ⟨0, 2⟩ := by decide
  have hab : (⟨1, 0⟩ : ModelTwo) * ⟨0, 1⟩ = ⟨1, 1⟩ := by decide
  have hab2 : (⟨1, 0⟩ : ModelTwo) * ⟨0, 1⟩ ^ 2 = ⟨1, 2⟩ := by decide
  rcases hq : misereQuotientTwoEquivModelTwo q with ⟨x, y⟩
  rcases zmod_two_cases x with rfl | rfl <;> rcases fin_three_cases y with rfl | rfl | rfl
  · left; apply misereQuotientTwoEquivModelTwo.injective; rw [hq, map_one]; rfl
  · right; right; left; apply misereQuotientTwoEquivModelTwo.injective; exact hq.trans hb.symm
  · right; right; right; right; left; apply misereQuotientTwoEquivModelTwo.injective
    rw [hq, map_pow, hb, hb2]
  · right; left; apply misereQuotientTwoEquivModelTwo.injective; exact hq.trans ha.symm
  · right; right; right; left; apply misereQuotientTwoEquivModelTwo.injective
    rw [hq, map_mul, ha, hb, hab]
  · right; right; right; right; right; apply misereQuotientTwoEquivModelTwo.injective
    rw [hq, map_mul, map_pow, ha, hb, hab2]

/-- Every two-step heap multiset `replicate p 1 + replicate q 2` evaluates to
`quotA ^ p * quotB ^ q` and lies in the six-element monoid
`{1, quotA, quotB, quotA * quotB, quotB ^ 2, quotA * quotB ^ 2}`. -/
theorem twoStepHeap_toMisereQuotient_mem (p q : ℕ) :
    (singleTheaterSubtractionGame 2).toMisereQuotient
        singleTheaterSubtractionGame_wellFounded_flip
        (Multiplicative.ofAdd (Multiset.replicate p 1 + Multiset.replicate q 2)) =
      quotA ^ p * quotB ^ q ∧
      quotA ^ p * quotB ^ q ∈
        ({1, quotA, quotB, quotA * quotB, quotB ^ 2, quotA * quotB ^ 2} :
          Set MisereQuotientTwo) := by
  have hp : ∀ n : ℕ, (singleTheaterSubtractionGame 2).toMisereQuotient
      singleTheaterSubtractionGame_wellFounded_flip
      (Multiplicative.ofAdd (Multiset.replicate n 1)) = quotA ^ n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Multiset.replicate_succ, ← Multiset.singleton_add, ofAdd_add, map_mul,
        Digraph.toMisereQuotient_ofAdd_singleton, ← quotA_def, ih, pow_succ']
  have hq : ∀ n : ℕ, (singleTheaterSubtractionGame 2).toMisereQuotient
      singleTheaterSubtractionGame_wellFounded_flip
      (Multiplicative.ofAdd (Multiset.replicate n 2)) = quotB ^ n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Multiset.replicate_succ, ← Multiset.singleton_add, ofAdd_add, map_mul,
        Digraph.toMisereQuotient_ofAdd_singleton, ← quotB_def, ih, pow_succ']
  refine ⟨?_, ?_⟩
  · rw [ofAdd_add, map_mul, hp p, hq q]
  · rw [← misereQuotientTwo_univ_eq]
    exact Set.mem_univ _

/-- The losing subset of `MisereQuotientTwo` is exactly `{quotA, quotB ^ 2}`. -/
theorem misereLossSetTwo_eq : misereLossSetTwo = {quotA, quotB ^ 2} := by
  have ha := misereQuotientTwoEquivModelTwo_quotA
  have hb := misereQuotientTwoEquivModelTwo_quotB
  have hb2 : misereQuotientTwoEquivModelTwo (quotB ^ 2) = ⟨0, 2⟩ := by rw [map_pow, hb]; decide
  ext q
  rw [misereLossSetTwo_def]
  have hmem := Digraph.MisereQuotient.mem_misereLossSet_iff_mulEquivOfReduced
    (singleTheaterSubtractionGame 2) singleTheaterSubtractionGame_wellFounded_flip
    multisetToModelTwo multisetToModelTwo_surj modelTwoLoss_sep multisetToModelTwo_hp q
  change q ∈ (singleTheaterSubtractionGame 2).misereLossSet
      singleTheaterSubtractionGame_wellFounded_flip ↔
    misereQuotientTwoEquivModelTwo q ∈ modelTwoLoss at hmem
  rw [hmem]
  simp only [modelTwoLoss, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (h | h)
    · left; exact misereQuotientTwoEquivModelTwo.injective (h.trans ha.symm)
    · right; exact misereQuotientTwoEquivModelTwo.injective (h.trans hb2.symm)
  · rintro (rfl | rfl)
    · exact .inl ha
    · exact .inr hb2

/-- The two losing classes `quotA` and `quotB ^ 2` are distinct. -/
theorem quotA_ne_quotB_sq : quotA ≠ quotB ^ 2 := by
  intro h
  have h' := congrArg misereQuotientTwoEquivModelTwo h
  rw [misereQuotientTwoEquivModelTwo_quotA, map_pow, misereQuotientTwoEquivModelTwo_quotB] at h'
  revert h'; decide

/-- The losing subset `misereLossSetTwo` has cardinality `2`. -/
theorem card_misereLossSetTwo : Nat.card misereLossSetTwo = 2 := by
  rw [misereLossSetTwo_eq, Nat.card_coe_set_eq, Set.ncard_pair quotA_ne_quotB_sq]

/-- The class `quotB ^ 2` is an idempotent in `MisereQuotientTwo`. -/
theorem quotB_sq_idem : (quotB ^ 2) * (quotB ^ 2) = quotB ^ 2 := by
  apply misereQuotientTwoEquivModelTwo.injective
  rw [map_mul, map_pow, misereQuotientTwoEquivModelTwo_quotB]
  decide

/-- The idempotent `quotB ^ 2` is nontrivial (`quotB ^ 2 ≠ 1`). -/
theorem quotB_sq_ne_one : quotB ^ 2 ≠ 1 := by
  intro h
  have h' := congrArg misereQuotientTwoEquivModelTwo h
  rw [map_pow, misereQuotientTwoEquivModelTwo_quotB, map_one] at h'
  revert h'; decide

/-- `quotB ^ 2` is not a unit in `MisereQuotientTwo`. -/
theorem not_isUnit_quotB_sq : ¬ IsUnit (quotB ^ 2) := by
  rintro ⟨u, hu⟩
  have hinv : (quotB ^ 2) * (u⁻¹ : Units MisereQuotientTwo) = 1 := by
    rw [← hu]
    exact u.mul_inv
  have h1 : quotB ^ 2 = 1 := by
    calc
      quotB ^ 2 = (quotB ^ 2) * ((quotB ^ 2) * (u⁻¹ : Units MisereQuotientTwo)) := by
        rw [hinv, mul_one]
      _ = ((quotB ^ 2) * (quotB ^ 2)) * (u⁻¹ : Units MisereQuotientTwo) := (mul_assoc _ _ _).symm
      _ = (quotB ^ 2) * (u⁻¹ : Units MisereQuotientTwo) := by rw [quotB_sq_idem]
      _ = 1 := hinv
  exact quotB_sq_ne_one h1

/-- `MisereQuotientTwo` is not a group: not every element is a unit. -/
theorem not_forall_isUnit_misereQuotientTwo : ¬ ∀ q : MisereQuotientTwo, IsUnit q :=
  fun h ↦ not_isUnit_quotB_sq (h (quotB ^ 2))

private def boundedMultisetToModelTwo (N : ℕ) :
    Multiplicative (Multiset (Fin (N + 1))) →* ModelTwo where
  toFun m := (m.toAdd.map (fun r : Fin (N + 1) ↦ heapToModelTwo r.1)).prod
  map_one' := rfl
  map_mul' m₁ m₂ := by simp [Multiset.map_add, Multiset.prod_add]

private lemma boundedMultisetToModelTwo_singleton {N : ℕ} (r : Fin (N + 1)) :
    boundedMultisetToModelTwo N (Multiplicative.ofAdd {r}) = heapToModelTwo r.1 := by
  change (({r} : Multiset (Fin (N + 1))).map (fun x ↦ heapToModelTwo x.1)).prod = heapToModelTwo r.1
  simp

private lemma boundedMultisetToModelTwo_surj {N : ℕ} (hN : 2 ≤ N) :
    Function.Surjective (boundedMultisetToModelTwo N) := by
  let p1 : Fin (N + 1) := ⟨1, by omega⟩
  let p2 : Fin (N + 1) := ⟨2, by omega⟩
  have hp1 : heapToModelTwo p1.1 = ⟨1, 0⟩ := heapToModelTwo_one
  have hp2 : heapToModelTwo p2.1 = ⟨0, 1⟩ := heapToModelTwo_two
  rintro ⟨x, y⟩
  rcases zmod_two_cases x with rfl | rfl <;> rcases fin_three_cases y with rfl | rfl | rfl
  · exact ⟨Multiplicative.ofAdd 0, rfl⟩
  · exact ⟨Multiplicative.ofAdd {p2}, by rw [boundedMultisetToModelTwo_singleton, hp2]⟩
  · exact ⟨Multiplicative.ofAdd ({p2} + {p2}), by
      rw [ofAdd_add, map_mul, boundedMultisetToModelTwo_singleton, hp2]; decide⟩
  · exact ⟨Multiplicative.ofAdd {p1}, by rw [boundedMultisetToModelTwo_singleton, hp1]⟩
  · exact ⟨Multiplicative.ofAdd ({p1} + {p2}), by
      rw [ofAdd_add, map_mul, boundedMultisetToModelTwo_singleton,
        boundedMultisetToModelTwo_singleton, hp1, hp2]; decide⟩
  · exact ⟨Multiplicative.ofAdd ({p1} + ({p2} + {p2})), by
      rw [ofAdd_add, ofAdd_add, map_mul, map_mul, boundedMultisetToModelTwo_singleton,
        boundedMultisetToModelTwo_singleton, hp1, hp2]; decide⟩

private lemma boundedMultisetToModelTwo_hp (N : ℕ) (M : Multiset (Fin (N + 1))) :
    (singleTheaterGame 2 N).multisetSum.IsMiserePPosition
        (Digraph.multisetSum_wellFounded_flip singleTheaterGame_wellFounded_flip) M ↔
      boundedMultisetToModelTwo N (Multiplicative.ofAdd M) ∈ modelTwoLoss := by
  have htame : (singleTheaterGame 2 N).IsMisereTame singleTheaterGame_wellFounded_flip
      singleTheaterGame_isOutLocallyFinite :=
    Digraph.boundedSubtractionGame_Icc_isMisereTame 2 N
  have hg : ∀ r : Fin (N + 1), (singleTheaterGame 2 N).grundy singleTheaterGame_wellFounded_flip
      singleTheaterGame_isOutLocallyFinite r =
      (singleTheaterSubtractionGame 2).grundy singleTheaterSubtractionGame_wellFounded_flip
        singleTheaterSubtractionGame_isOutLocallyFinite r.1 :=
    fun r ↦ singleTheaterGame_grundy_eq r
  have hmap : boundedMultisetToModelTwo N (Multiplicative.ofAdd M) =
      multisetToModelTwo (Multiplicative.ofAdd (M.map Fin.val)) := by
    change (M.map (fun r : Fin (N + 1) ↦ heapToModelTwo r.1)).prod =
      ((M.map Fin.val).map heapToModelTwo).prod
    rw [Multiset.map_map]; rfl
  have hxor : (singleTheaterGame 2 N).multisetGrundyXor singleTheaterGame_wellFounded_flip
      singleTheaterGame_isOutLocallyFinite M =
      (singleTheaterSubtractionGame 2).multisetGrundyXor
        singleTheaterSubtractionGame_wellFounded_flip
        singleTheaterSubtractionGame_isOutLocallyFinite (M.map Fin.val) := by
    rw [Digraph.multisetGrundyXor_def, Digraph.multisetGrundyXor_def]
    simp [hg]
  have hle : (∀ u ∈ M, (singleTheaterGame 2 N).grundy singleTheaterGame_wellFounded_flip
      singleTheaterGame_isOutLocallyFinite u ≤ 1) ↔
      (∀ v ∈ M.map Fin.val, (singleTheaterSubtractionGame 2).grundy
        singleTheaterSubtractionGame_wellFounded_flip
        singleTheaterSubtractionGame_isOutLocallyFinite v ≤ 1) := by
    simp only [Multiset.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, hg]
  have hbm := Digraph.multisetSum_isMiserePPosition_iff_of_isMisereTame
    (G := singleTheaterGame 2 N) htame M
  have hsm := Digraph.multisetSum_isMiserePPosition_iff_of_isMisereTame
    (G := singleTheaterSubtractionGame 2) (Digraph.subtractionGame_Icc_isMisereTame 2)
    (M.map Fin.val)
  rw [hbm, hmap, ← multisetToModelTwo_hp (M.map Fin.val), hsm, hxor]
  by_cases h1 : ∀ u ∈ M, (singleTheaterGame 2 N).grundy singleTheaterGame_wellFounded_flip
      singleTheaterGame_isOutLocallyFinite u ≤ 1
  · rw [ite_eq_left h1, ite_eq_left (hle.mp h1)]
  · rw [ite_eq_right h1, ite_eq_right (hle.not.mp h1)]

private noncomputable def boundedMisereQuotientTwoEquivModelTwo {N : ℕ} (hN : 2 ≤ N) :
    (singleTheaterGame 2 N).MisereQuotient singleTheaterGame_wellFounded_flip ≃* ModelTwo :=
  Digraph.MisereQuotient.mulEquivOfReduced (singleTheaterGame 2 N)
    singleTheaterGame_wellFounded_flip (boundedMultisetToModelTwo N)
    (boundedMultisetToModelTwo_surj hN) modelTwoLoss_sep (boundedMultisetToModelTwo_hp N)

private lemma boundedMisereQuotientTwoEquivModelTwo_one {N : ℕ} (hN : 2 ≤ N) :
    boundedMisereQuotientTwoEquivModelTwo hN ((singleTheaterGame 2 N).posToMisereQuotient
      singleTheaterGame_wellFounded_flip ⟨1, by omega⟩) = ⟨1, 0⟩ := by
  have h := Digraph.MisereQuotient.mulEquivOfReduced_toMisereQuotient
    (singleTheaterGame 2 N) singleTheaterGame_wellFounded_flip (boundedMultisetToModelTwo N)
    (boundedMultisetToModelTwo_surj hN) modelTwoLoss_sep (boundedMultisetToModelTwo_hp N)
    (Multiplicative.ofAdd {⟨1, by omega⟩})
  change boundedMisereQuotientTwoEquivModelTwo hN
      ((singleTheaterGame 2 N).toMisereQuotient singleTheaterGame_wellFounded_flip
        (Multiplicative.ofAdd {⟨1, by omega⟩})) =
    boundedMultisetToModelTwo N (Multiplicative.ofAdd {⟨1, by omega⟩}) at h
  rw [← Digraph.toMisereQuotient_ofAdd_singleton, h, boundedMultisetToModelTwo_singleton]
  exact heapToModelTwo_one

private lemma boundedMisereQuotientTwoEquivModelTwo_two {N : ℕ} (hN : 2 ≤ N) :
    boundedMisereQuotientTwoEquivModelTwo hN ((singleTheaterGame 2 N).posToMisereQuotient
      singleTheaterGame_wellFounded_flip ⟨2, by omega⟩) = ⟨0, 1⟩ := by
  have h := Digraph.MisereQuotient.mulEquivOfReduced_toMisereQuotient
    (singleTheaterGame 2 N) singleTheaterGame_wellFounded_flip (boundedMultisetToModelTwo N)
    (boundedMultisetToModelTwo_surj hN) modelTwoLoss_sep (boundedMultisetToModelTwo_hp N)
    (Multiplicative.ofAdd {⟨2, by omega⟩})
  change boundedMisereQuotientTwoEquivModelTwo hN
      ((singleTheaterGame 2 N).toMisereQuotient singleTheaterGame_wellFounded_flip
        (Multiplicative.ofAdd {⟨2, by omega⟩})) =
    boundedMultisetToModelTwo N (Multiplicative.ofAdd {⟨2, by omega⟩}) at h
  rw [← Digraph.toMisereQuotient_ofAdd_singleton, h, boundedMultisetToModelTwo_singleton]
  exact heapToModelTwo_two

/-- **Bounded Ladder `m = 2` Misère Quotient Isomorphism (`2 ≤ N`).** For every horizon `N ≥ 2`,
the Plambeck–Siegel misère quotient of `singleTheaterGame 2 N` is isomorphic to
`MisereTwoPresented`, sending `⟨1, _⟩` to `genA` and `⟨2, _⟩` to `genB`. -/
noncomputable def boundedMisereQuotientTwoEquivPresented {N : ℕ} (hN : 2 ≤ N) :
    (singleTheaterGame 2 N).MisereQuotient singleTheaterGame_wellFounded_flip ≃*
      MisereTwoPresented :=
  (boundedMisereQuotientTwoEquivModelTwo hN).trans presentedEquivModelTwo.symm

/-- `boundedMisereQuotientTwoEquivPresented` maps position `1` to `genA`. -/
@[simp]
theorem boundedMisereQuotientTwoEquivPresented_one {N : ℕ} (hN : 2 ≤ N) :
    boundedMisereQuotientTwoEquivPresented hN ((singleTheaterGame 2 N).posToMisereQuotient
      singleTheaterGame_wellFounded_flip ⟨1, by omega⟩) = genA := by
  change presentedEquivModelTwo.symm (boundedMisereQuotientTwoEquivModelTwo hN
    ((singleTheaterGame 2 N).posToMisereQuotient
      singleTheaterGame_wellFounded_flip ⟨1, by omega⟩)) = genA
  rw [boundedMisereQuotientTwoEquivModelTwo_one hN]
  rfl

/-- `boundedMisereQuotientTwoEquivPresented` maps position `2` to `genB`. -/
@[simp]
theorem boundedMisereQuotientTwoEquivPresented_two {N : ℕ} (hN : 2 ≤ N) :
    boundedMisereQuotientTwoEquivPresented hN ((singleTheaterGame 2 N).posToMisereQuotient
      singleTheaterGame_wellFounded_flip ⟨2, by omega⟩) = genB := by
  change presentedEquivModelTwo.symm (boundedMisereQuotientTwoEquivModelTwo hN
    ((singleTheaterGame 2 N).posToMisereQuotient
      singleTheaterGame_wellFounded_flip ⟨2, by omega⟩)) = genB
  rw [boundedMisereQuotientTwoEquivModelTwo_two hN]
  rfl

/-- For every horizon `N ≥ 2`, the misère quotient of `singleTheaterGame 2 N` has order `6`. -/
theorem card_boundedMisereQuotientTwo {N : ℕ} (hN : 2 ≤ N) :
    Nat.card ((singleTheaterGame 2 N).MisereQuotient singleTheaterGame_wellFounded_flip) = 6 := by
  rw [Nat.card_congr (boundedMisereQuotientTwoEquivModelTwo hN).toEquiv, Nat.card_eq_fintype_card]
  exact Fintype.card_congr modelTwoEquiv

/-- For every horizon `N ≥ 2`, the losing subset of `(singleTheaterGame 2 N).MisereQuotient _`
equals `{a_N, b_N ^ 2}` of cardinality `2`. -/
theorem boundedMisereLossSetTwo_eq {N : ℕ} (hN : 2 ≤ N) :
    let a_N := (singleTheaterGame 2 N).posToMisereQuotient
      singleTheaterGame_wellFounded_flip ⟨1, by omega⟩
    let b_N := (singleTheaterGame 2 N).posToMisereQuotient
      singleTheaterGame_wellFounded_flip ⟨2, by omega⟩
    (singleTheaterGame 2 N).misereLossSet singleTheaterGame_wellFounded_flip = {a_N, b_N ^ 2} ∧
      a_N ≠ b_N ^ 2 ∧
      Nat.card ((singleTheaterGame 2 N).misereLossSet singleTheaterGame_wellFounded_flip) = 2 := by
  dsimp only
  let a_N := (singleTheaterGame 2 N).posToMisereQuotient
    singleTheaterGame_wellFounded_flip ⟨1, by omega⟩
  let b_N := (singleTheaterGame 2 N).posToMisereQuotient
    singleTheaterGame_wellFounded_flip ⟨2, by omega⟩
  have ha := boundedMisereQuotientTwoEquivModelTwo_one hN
  have hb := boundedMisereQuotientTwoEquivModelTwo_two hN
  have hb2 : boundedMisereQuotientTwoEquivModelTwo hN (b_N ^ 2) = ⟨0, 2⟩ := by
    rw [map_pow, hb]; decide
  have hset : (singleTheaterGame 2 N).misereLossSet singleTheaterGame_wellFounded_flip =
      {a_N, b_N ^ 2} := by
    ext q
    have hmem := Digraph.MisereQuotient.mem_misereLossSet_iff_mulEquivOfReduced
      (singleTheaterGame 2 N) singleTheaterGame_wellFounded_flip (boundedMultisetToModelTwo N)
      (boundedMultisetToModelTwo_surj hN) modelTwoLoss_sep (boundedMultisetToModelTwo_hp N) q
    change q ∈ (singleTheaterGame 2 N).misereLossSet singleTheaterGame_wellFounded_flip ↔
      boundedMisereQuotientTwoEquivModelTwo hN q ∈ modelTwoLoss at hmem
    rw [hmem]
    simp only [modelTwoLoss, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun h ↦ h.elim
        (fun h1 ↦ .inl ((boundedMisereQuotientTwoEquivModelTwo hN).injective (h1.trans ha.symm)))
        (fun h2 ↦ .inr ((boundedMisereQuotientTwoEquivModelTwo hN).injective (h2.trans hb2.symm))),
      fun h ↦ h.elim (fun h1 ↦ h1 ▸ .inl ha) (fun h2 ↦ h2 ▸ .inr hb2)⟩
  have hne : a_N ≠ b_N ^ 2 := fun h ↦ by
    have h' := congrArg (boundedMisereQuotientTwoEquivModelTwo hN) h
    rw [ha, hb2] at h'; revert h'; decide
  exact ⟨hset, hne, by rw [hset, Nat.card_coe_set_eq, Set.ncard_pair hne]⟩

private def boundedOneToZModTwo :
    Multiplicative (Multiset (Fin 2)) →* Multiplicative (ZMod 2) where
  toFun m := Multiplicative.ofAdd (m.toAdd.map fun r : Fin 2 ↦ (r.1 : ZMod 2)).sum
  map_one' := rfl
  map_mul' m₁ m₂ := by simp [Multiset.map_add, Multiset.sum_add, ofAdd_add]

private lemma boundedOneToZModTwo_invariant (M : Multiset (Fin 2)) :
    (singleTheaterGame 2 1).multisetGrundyXor singleTheaterGame_wellFounded_flip
        singleTheaterGame_isOutLocallyFinite M < 2 ∧
      (((singleTheaterGame 2 1).multisetGrundyXor singleTheaterGame_wellFounded_flip
        singleTheaterGame_isOutLocallyFinite M : ℕ) : ZMod 2) =
        (boundedOneToZModTwo (Multiplicative.ofAdd M)).toAdd := by
  induction M using Multiset.induction_on with
  | empty => exact ⟨by decide, rfl⟩
  | cons u C ih =>
    have hgu : (singleTheaterGame 2 1).grundy singleTheaterGame_wellFounded_flip
        singleTheaterGame_isOutLocallyFinite u = u.1 :=
      (Digraph.boundedSubtractionGame_Icc_grundy 2 1 u).trans (Nat.mod_eq_of_lt (by omega))
    have hsum : (boundedOneToZModTwo (Multiplicative.ofAdd (u ::ₘ C))).toAdd =
        (u.1 : ZMod 2) + (boundedOneToZModTwo (Multiplicative.ofAdd C)).toAdd := by
      simp [boundedOneToZModTwo]
    rw [Digraph.multisetGrundyXor_cons, hgu, hsum, ← ih.2]
    rcases fin_two_cases u with rfl | rfl
    · simpa using ih.1
    · change 1 ^^^ _ < 2 ∧ _
      rcases (by omega : (singleTheaterGame 2 1).multisetGrundyXor
          singleTheaterGame_wellFounded_flip singleTheaterGame_isOutLocallyFinite C = 0 ∨
          (singleTheaterGame 2 1).multisetGrundyXor singleTheaterGame_wellFounded_flip
          singleTheaterGame_isOutLocallyFinite C = 1) with hC | hC <;>
        (rw [hC]; exact ⟨by decide, by decide⟩)

/-- **Bounded `N = 1` Contrast.** When the ladder horizon is `N = 1` (so distance `2` is absent),
the misère quotient of `singleTheaterGame 2 1` has order `2` rather than `6`. -/
theorem card_misereQuotient_singleTheaterGame_two_one :
    Nat.card ((singleTheaterGame 2 1).MisereQuotient singleTheaterGame_wellFounded_flip) = 2 := by
  let P : Set (Multiplicative (ZMod 2)) := {Multiplicative.ofAdd (1 : ZMod 2)}
  have hsurj : Function.Surjective boundedOneToZModTwo := by
    intro q; induction q with | ofAdd x => ?_
    rcases zmod_two_cases x with rfl | rfl
    · exact ⟨Multiplicative.ofAdd 0, rfl⟩
    · exact ⟨Multiplicative.ofAdd {1}, by simp [boundedOneToZModTwo]⟩
  have hsep : ∀ q₁ q₂ : Multiplicative (ZMod 2),
      (∀ r : Multiplicative (ZMod 2), q₁ * r ∈ P ↔ q₂ * r ∈ P) → q₁ = q₂ := by
    intro q₁ q₂ h; induction q₁ with | ofAdd a => ?_; induction q₂ with | ofAdd b => ?_
    have h0 : ∀ r : ZMod 2, a + r = 1 ↔ b + r = 1 := fun r ↦ by
      simpa only [P, Set.mem_singleton_iff, ← ofAdd_add, EmbeddingLike.apply_eq_iff_eq] using
        h (Multiplicative.ofAdd r)
    have ha : ∀ x y : ZMod 2, (∀ r : ZMod 2, x + r = 1 ↔ y + r = 1) → x = y := by decide
    exact congrArg Multiplicative.ofAdd (ha a b h0)
  have hp : ∀ M : Multiset (Fin 2),
      (singleTheaterGame 2 1).multisetSum.IsMiserePPosition
          (Digraph.multisetSum_wellFounded_flip singleTheaterGame_wellFounded_flip) M ↔
        boundedOneToZModTwo (Multiplicative.ofAdd M) ∈ P := by
    intro M
    have htame : (singleTheaterGame 2 1).IsMisereTame singleTheaterGame_wellFounded_flip
        singleTheaterGame_isOutLocallyFinite :=
      Digraph.boundedSubtractionGame_Icc_isMisereTame 2 1
    have hle : ∀ u ∈ M, (singleTheaterGame 2 1).grundy singleTheaterGame_wellFounded_flip
        singleTheaterGame_isOutLocallyFinite u ≤ 1 := fun u _ ↦ by
      have hgu : (singleTheaterGame 2 1).grundy singleTheaterGame_wellFounded_flip
          singleTheaterGame_isOutLocallyFinite u = u.1 % 3 :=
        Digraph.boundedSubtractionGame_Icc_grundy 2 1 u
      have hu : u.1 < 2 := u.2; omega
    have hsum := Digraph.multisetSum_isMiserePPosition_iff_of_isMisereTame
      (G := singleTheaterGame 2 1) htame M
    obtain ⟨hlt, hcast⟩ := boundedOneToZModTwo_invariant M
    rw [hsum, ite_eq_left hle]
    simp only [P, Set.mem_singleton_iff, ← Multiplicative.toAdd.injective.eq_iff, toAdd_ofAdd,
      ← hcast]
    rcases (by omega : (singleTheaterGame 2 1).multisetGrundyXor
        singleTheaterGame_wellFounded_flip singleTheaterGame_isOutLocallyFinite M = 0 ∨
        (singleTheaterGame 2 1).multisetGrundyXor singleTheaterGame_wellFounded_flip
        singleTheaterGame_isOutLocallyFinite M = 1) with h0 | h1
    · rw [h0]; exact ⟨fun h ↦ (by cases h), fun h ↦ (by revert h; decide)⟩
    · rw [h1]; exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  let e := Digraph.MisereQuotient.mulEquivOfReduced (singleTheaterGame 2 1)
    singleTheaterGame_wellFounded_flip boundedOneToZModTwo hsurj hsep hp
  rw [Nat.card_congr e.toEquiv, Nat.card_congr Multiplicative.toAdd]
  exact Nat.card_zmod 2

end MisereQuotientMTwo

end Papers.arxiv_2606_29015
