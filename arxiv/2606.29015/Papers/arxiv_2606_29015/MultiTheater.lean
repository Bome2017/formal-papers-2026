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
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fin.VecNotation

import Batteries.Data.Nat.Bitwise
import Mathlib.Data.Nat.Bitwise

/-!
# Multi-Theater Normal-Play Nim-Sum Analysis of the Escalation Ladder

This module formalizes Section 5 ("Multi-theater analysis") of Arnav Garg, *"Impartial
Combinatorial Games and the Nuclear Escalation Ladder"* (`arXiv:2606.29015`, formalized from
`escalation.tex`), under standard Lean axioms on top of
`Papers.arxiv_2606_29015.Defs` and `PaperLib.Combinatorics.ImpartialGame.Subtraction`:

1. **Component Grundy values and reachability**:
   - Ergonomic Grundy accessors `singleTheaterSubtractionGrundy` and `singleTheaterGrundy`,
     exact modular formulas `r % (m + 1)` and `r.1 % (m + 1)`, lower-value reachability for
     all `v < G(r)` (`v ∈ Finset.range (G(r))`), and non-preservation along every legal move on
     both `singleTheaterSubtractionGame` and `singleTheaterGame`, together with the rung-indexed
     Grundy formula `(N - n.1) % (m + 1)`.
2. **Multi-theater Nim-sum stability**:
   - The finite bitwise XOR operator `nimSumFin` with zero, succ, length-1, length-2, and
     single-coordinate update XOR laws, and the exact normal-play Grundy and P/N-position
     characterizations on both `multiTheaterGame m N` and `multiTheaterSubtractionGame m`, the
     rung-indexed multi-theater game `multiTheaterRungGame m N`, and explicit winning-move
     existence from any nonzero Nim-sum state reducing the Nim-sum to `0`.
3. **Non-additivity and non-dominance**:
   - Concrete witnesses and functional impossibility theorems showing that normal-play stability
     is determined by neither the sum of threshold distances `∑ i, r_i`, the sum of component
     Grundy values `∑ i, G_i(r_i)`, the minimum remaining distance `min_i r_i`, nor the maximum
     escalation rung `max_i n_i`.
4. **Europe and the Pacific**:
   - Full component Grundy tables for Europe (`N₁ = 10`, `m₁ = 2`) and the Pacific
     (`N₂ = 8`, `m₂ = 3`), evaluation at rungs `(3, 2)` / distances `(7, 6)` with Nim-sum
     `1 ⊕ 2 = 3 ≠ 0`, exact characterization of all winning moves as `(5, 6)` and `(7, 5)`,
     and verification that the smaller step (`1 < 2`) occurs in the less escalated theater
     (`n₂ = 2 < 3 = n₁`).

## Main declarations

- `singleTheaterSubtractionGrundy`, `singleTheaterSubtractionGrundy_eq_mod`,
  `singleTheaterSubtractionGrundy_ne_of_adj`, `singleTheaterSubtractionGame_exists_adj_grundy_eq`,
  `singleTheaterGrundy`, `singleTheaterGrundy_eq_mod`, `singleTheaterGrundy_ne_of_adj`,
  `singleTheaterGame_exists_adj_grundy_eq`
- `nimSumFin`, `nimSumFin_zero`, `nimSumFin_succ`, `nimSumFin_one`, `nimSumFin_two`,
  `nimSumFin_update`, `multiTheaterGame_grundy_eq_nimSum`,
  `multiTheaterGame_isPPosition_iff_nimSum_grundy`, `multiTheaterGame_isPPosition_iff_nimSum_mod`,
  `multiTheaterSubtractionGame_grundy_eq_nimSum`,
  `multiTheaterSubtractionGame_isPPosition_iff_nimSum_mod`, `multiTheaterRungGame`,
  `multiTheaterRungIso`, `multiTheaterRungGame_isPPosition_iff_nimSum_mod`,
  `multiTheaterGame_exists_winning_move_of_nimSum_ne_zero`
- `twoTheaterState`, `multiTheater_nonAdditivity_witness`,
  `multiTheater_isPPosition_not_factor_sum_distance`,
  `multiTheater_isPPosition_not_factor_sum_grundy`, `multiTheater_nonDominance_witness`,
  `multiTheater_isPPosition_not_factor_min_distance`,
  `multiTheater_isPPosition_not_factor_max_rung`
- `europe_grundy_table`, `pacific_grundy_table`, `europe_pacific_state_analysis`,
  `europe_pacific_winning_moves_iff`, `europe_pacific_winning_steps_comparison`

## Source correspondence

- `escalation.tex`:
  - : `singleTheaterSubtractionGrundy`, `singleTheaterGrundy`,
    `singleTheaterSubtractionGrundy_eq_mod`, `singleTheaterGrundy_eq_mod`,
    `singleTheaterSubtractionGame_exists_adj_grundy_eq`,
    `singleTheaterGame_exists_adj_grundy_eq`, `singleTheaterSubtractionGrundy_ne_of_adj`,
    `singleTheaterGrundy_ne_of_adj`.
  - : `nimSumFin`, `nimSumFin_update`, `multiTheaterGame_grundy_eq_nimSum`,
    `nimSumFin_singleTheaterGrundy_eq_mod`, `multiTheaterGame_isPPosition_iff_nimSum_grundy`,
    `multiTheaterGame_isPPosition_iff_nimSum_mod`, `multiTheaterSubtractionGame_grundy_eq_nimSum`,
    `multiTheaterSubtractionGame_isPPosition_iff_nimSum_grundy`,
    `multiTheaterSubtractionGame_isPPosition_iff_nimSum_mod`,
    `multiTheaterRungGame_isPPosition_iff_nimSum_mod`,
    `multiTheaterGame_exists_winning_move_of_nimSum_ne_zero`,
    `multiTheaterSubtractionGame_exists_winning_move_of_nimSum_ne_zero`.
  - : `multiTheater_nonAdditivity_witness`,
    `multiTheater_isPPosition_not_factor_sum_distance`,
    `multiTheater_isPPosition_not_factor_sum_grundy`, `multiTheater_nonDominance_witness`,
    `multiTheater_isPPosition_not_factor_min_distance`,
    `multiTheater_isPPosition_not_factor_max_rung`.
  - : `europe_grundy_table`, `pacific_grundy_table`,
    `europe_pacific_state_analysis`, `europe_pacific_winning_moves_iff`,
    `europe_pacific_subtraction_winning_moves_iff`, `europe_pacific_winning_steps_comparison`.

## Formalization Notes

None.
-/

@[expose] public section

open Function Relation Set

namespace Papers.arxiv_2606_29015

/-! ### 1. Component Grundy Values and Reachability -/

section ComponentGrundy

private lemma digraph_grundy_congr_eq {V : Type*} {G H : Digraph V} (h : G = H)
    (hwfG : WellFounded (flip G.Adj)) (hfinG : G.IsOutLocallyFinite)
    (hwfH : WellFounded (flip H.Adj)) (hfinH : H.IsOutLocallyFinite) (v : V) :
    G.grundy hwfG hfinG v = H.grundy hwfH hfinH v := by
  subst h
  exact Digraph.grundy_congr v

/-- Normal-play Grundy value of state `r : ℕ` in the unbounded single-theater subtraction game
`singleTheaterSubtractionGame m`. -/
noncomputable def singleTheaterSubtractionGrundy (m r : ℕ) : ℕ :=
  (singleTheaterSubtractionGame m).grundy
    singleTheaterSubtractionGame_wellFounded_flip
    singleTheaterSubtractionGame_isOutLocallyFinite r

/-- Definitional unfolding of `singleTheaterSubtractionGrundy`. -/
lemma singleTheaterSubtractionGrundy_def (m r : ℕ) :
    singleTheaterSubtractionGrundy m r =
      (singleTheaterSubtractionGame m).grundy
        singleTheaterSubtractionGame_wellFounded_flip
        singleTheaterSubtractionGame_isOutLocallyFinite r := rfl

/-- Exact modular formula for the Grundy function of `singleTheaterSubtractionGame m`:
`G(r) = r % (m + 1)`. -/
@[simp, grind =]
theorem singleTheaterSubtractionGame_grundy_eq_mod (m r : ℕ) :
    (singleTheaterSubtractionGame m).grundy
        singleTheaterSubtractionGame_wellFounded_flip
        singleTheaterSubtractionGame_isOutLocallyFinite r = r % (m + 1) := by
  have hdef : singleTheaterSubtractionGame m = Digraph.subtractionGame (Set.Icc 1 m) := by
    rw [singleTheaterSubtractionGame_def, escalationSet_def]
  exact (digraph_grundy_congr_eq hdef _ _ _ _ r).trans (Digraph.subtractionGame_Icc_grundy m r)

/-- Exact modular formula for `singleTheaterSubtractionGrundy m r`: `G(r) = r % (m + 1)`. -/
@[simp, grind =]
theorem singleTheaterSubtractionGrundy_eq_mod (m r : ℕ) :
    singleTheaterSubtractionGrundy m r = r % (m + 1) := by
  rw [singleTheaterSubtractionGrundy_def, singleTheaterSubtractionGame_grundy_eq_mod]

/-- No legal move in `singleTheaterSubtractionGame m` preserves the component Grundy value. -/
theorem singleTheaterSubtractionGame_grundy_ne_of_adj {m r r' : ℕ}
    (hadj : (singleTheaterSubtractionGame m).Adj r r') :
    (singleTheaterSubtractionGame m).grundy
        singleTheaterSubtractionGame_wellFounded_flip
        singleTheaterSubtractionGame_isOutLocallyFinite r' ≠
      (singleTheaterSubtractionGame m).grundy
        singleTheaterSubtractionGame_wellFounded_flip
        singleTheaterSubtractionGame_isOutLocallyFinite r :=
  Digraph.grundy_ne_of_adj hadj

/-- No legal move in `singleTheaterSubtractionGame m` preserves `singleTheaterSubtractionGrundy`. -/
theorem singleTheaterSubtractionGrundy_ne_of_adj {m r r' : ℕ}
    (hadj : (singleTheaterSubtractionGame m).Adj r r') :
    singleTheaterSubtractionGrundy m r' ≠ singleTheaterSubtractionGrundy m r :=
  singleTheaterSubtractionGame_grundy_ne_of_adj hadj

/-- Reachability in `singleTheaterSubtractionGame m`: for every `r` and every `v < G(r)`, there is
a legal move `r → r'` with `G(r') = v`. -/
theorem singleTheaterSubtractionGame_exists_adj_grundy_eq {m r v : ℕ}
    (hv : v < singleTheaterSubtractionGrundy m r) :
    ∃ r' : ℕ, (singleTheaterSubtractionGame m).Adj r r' ∧
      singleTheaterSubtractionGrundy m r' = v := by
  simp only [singleTheaterSubtractionGrundy_def] at hv ⊢
  exact Digraph.exists_adj_grundy_eq hv

/-- Finset-range form of reachability in `singleTheaterSubtractionGame m`: every
`v ∈ Finset.range (G(r))` is attained by a legal move `r → r'`. -/
theorem singleTheaterSubtractionGame_exists_adj_grundy_eq_of_mem_range {m r v : ℕ}
    (hv : v ∈ Finset.range (singleTheaterSubtractionGrundy m r)) :
    ∃ r' : ℕ, (singleTheaterSubtractionGame m).Adj r r' ∧
      singleTheaterSubtractionGrundy m r' = v :=
  singleTheaterSubtractionGame_exists_adj_grundy_eq (Finset.mem_range.mp hv)

/-- Normal-play P-position characterization in `singleTheaterSubtractionGame m`: `r` is a
normal-play P-position if and only if `r % (m + 1) = 0`. -/
theorem singleTheaterSubtractionGame_isPPosition_iff_mod_eq_zero (m r : ℕ) :
    (singleTheaterSubtractionGame m).IsPPosition
        singleTheaterSubtractionGame_wellFounded_flip r ↔ r % (m + 1) = 0 := by
  rw [← Digraph.grundy_eq_zero_iff_isPPosition
      (hfin := singleTheaterSubtractionGame_isOutLocallyFinite),
    singleTheaterSubtractionGame_grundy_eq_mod]

/-- Normal-play Grundy value of state `r : Fin (N + 1)` in the bounded single-theater escalation
game `singleTheaterGame m N`. -/
noncomputable def singleTheaterGrundy (m N : ℕ) (r : Fin (N + 1)) : ℕ :=
  (singleTheaterGame m N).grundy
    singleTheaterGame_wellFounded_flip
    singleTheaterGame_isOutLocallyFinite r

/-- Definitional unfolding of `singleTheaterGrundy`. -/
lemma singleTheaterGrundy_def (m N : ℕ) (r : Fin (N + 1)) :
    singleTheaterGrundy m N r =
      (singleTheaterGame m N).grundy
        singleTheaterGame_wellFounded_flip
        singleTheaterGame_isOutLocallyFinite r := rfl

/-- Agreement between bounded and unbounded single-theater Grundy accessors. -/
theorem singleTheaterGrundy_eq_subtraction (m N : ℕ) (r : Fin (N + 1)) :
    singleTheaterGrundy m N r = singleTheaterSubtractionGrundy m r.1 :=
  singleTheaterGame_grundy_eq r

/-- Exact modular formula for the raw `Digraph.grundy` of `singleTheaterGame m N`. -/
theorem singleTheaterGame_grundy_eq_mod (m N : ℕ) (r : Fin (N + 1)) :
    (singleTheaterGame m N).grundy
        singleTheaterGame_wellFounded_flip
        singleTheaterGame_isOutLocallyFinite r = r.1 % (m + 1) := by
  rw [singleTheaterGame_grundy_eq, singleTheaterSubtractionGame_grundy_eq_mod]

/-- Exact modular formula for `singleTheaterGrundy m N r`: `G(r) = r.1 % (m + 1)`. -/
@[simp, grind =]
theorem singleTheaterGrundy_eq_mod (m N : ℕ) (r : Fin (N + 1)) :
    singleTheaterGrundy m N r = r.1 % (m + 1) := by
  rw [singleTheaterGrundy_eq_subtraction, singleTheaterSubtractionGrundy_eq_mod]

/-- No legal move in `singleTheaterGame m N` preserves the component Grundy value. -/
theorem singleTheaterGame_grundy_ne_of_adj {m N : ℕ} {r r' : Fin (N + 1)}
    (hadj : (singleTheaterGame m N).Adj r r') :
    (singleTheaterGame m N).grundy
        singleTheaterGame_wellFounded_flip
        singleTheaterGame_isOutLocallyFinite r' ≠
      (singleTheaterGame m N).grundy
        singleTheaterGame_wellFounded_flip
        singleTheaterGame_isOutLocallyFinite r :=
  Digraph.grundy_ne_of_adj hadj

/-- No legal move in `singleTheaterGame m N` preserves `singleTheaterGrundy`. -/
theorem singleTheaterGrundy_ne_of_adj {m N : ℕ} {r r' : Fin (N + 1)}
    (hadj : (singleTheaterGame m N).Adj r r') :
    singleTheaterGrundy m N r' ≠ singleTheaterGrundy m N r :=
  singleTheaterGame_grundy_ne_of_adj hadj

/-- Reachability in `singleTheaterGame m N`: for every `r : Fin (N + 1)` and every
`v < singleTheaterGrundy m N r`, there is a legal move `r → r'` with `G(r') = v`. -/
theorem singleTheaterGame_exists_adj_grundy_eq {m N : ℕ} {r : Fin (N + 1)} {v : ℕ}
    (hv : v < singleTheaterGrundy m N r) :
    ∃ r' : Fin (N + 1), (singleTheaterGame m N).Adj r r' ∧ singleTheaterGrundy m N r' = v := by
  simp only [singleTheaterGrundy_def] at hv ⊢
  exact Digraph.exists_adj_grundy_eq hv

/-- Finset-range form of reachability in `singleTheaterGame m N`: every
`v ∈ Finset.range (singleTheaterGrundy m N r)` is attained by a legal move `r → r'`. -/
theorem singleTheaterGame_exists_adj_grundy_eq_of_mem_range {m N : ℕ} {r : Fin (N + 1)} {v : ℕ}
    (hv : v ∈ Finset.range (singleTheaterGrundy m N r)) :
    ∃ r' : Fin (N + 1), (singleTheaterGame m N).Adj r r' ∧ singleTheaterGrundy m N r' = v :=
  singleTheaterGame_exists_adj_grundy_eq (Finset.mem_range.mp hv)

/-- Normal-play P-position characterization in `singleTheaterGame m N`: `r` is a normal-play
P-position if and only if `r.1 % (m + 1) = 0`. -/
theorem singleTheaterGame_isPPosition_iff_mod_eq_zero (m N : ℕ) (r : Fin (N + 1)) :
    (singleTheaterGame m N).IsPPosition singleTheaterGame_wellFounded_flip r ↔
      r.1 % (m + 1) = 0 := by
  rw [singleTheaterGame_isPPosition_iff, singleTheaterSubtractionGame_isPPosition_iff_mod_eq_zero]

/-- Exact modular formula for the rung-indexed game `singleTheaterRungGame m N`:
`G(n) = (N - n.1) % (m + 1)`. -/
theorem singleTheaterRungGame_grundy_eq_mod (m N : ℕ) (n : Fin (N + 1)) :
    (singleTheaterRungGame m N).grundy singleTheaterRungGame_wellFounded_flip
        singleTheaterRungGame_isOutLocallyFinite n = (N - n.1) % (m + 1) := by
  rw [singleTheaterRungGame_grundy_eq, singleTheaterGame_grundy_eq_mod, distanceOfRung_val]

end ComponentGrundy

/-! ### 2. `nimSumFin` API and Multi-Theater Nim-Sum Stability -/

section MultiTheaterNimSum

/-- Bitwise exclusive-or (Nim-sum) of a `Fin k`-indexed family `f : Fin k → ℕ`. -/
def nimSumFin {k : ℕ} (f : Fin k → ℕ) : ℕ :=
  (List.ofFn f).foldr (· ^^^ ·) 0

/-- Definitional unfolding of `nimSumFin`. -/
lemma nimSumFin_def {k : ℕ} (f : Fin k → ℕ) :
    nimSumFin f = (List.ofFn f).foldr (· ^^^ ·) 0 := rfl

/-- Extensionality congruence for `nimSumFin`. -/
theorem nimSumFin_congr {k : ℕ} {f g : Fin k → ℕ} (h : ∀ i : Fin k, f i = g i) :
    nimSumFin f = nimSumFin g := by
  rw [funext h]

/-- The Nim-sum of an empty `Fin 0` family is `0`. -/
@[simp, grind =]
theorem nimSumFin_zero (f : Fin 0 → ℕ) : nimSumFin f = 0 := rfl

/-- Inductive splitting of `nimSumFin` on `Fin (k + 1)` at index `0`. -/
@[simp, grind =]
theorem nimSumFin_succ {k : ℕ} (f : Fin (k + 1) → ℕ) :
    nimSumFin f = f 0 ^^^ nimSumFin (fun i : Fin k ↦ f i.succ) := by
  rw [nimSumFin_def, List.ofFn_succ, List.foldr_cons, nimSumFin_def]

/-- The Nim-sum of a single-theater `Fin 1` family is its sole entry `f 0`. -/
theorem nimSumFin_one (f : Fin 1 → ℕ) : nimSumFin f = f 0 := by
  simp

/-- The Nim-sum of a two-theater pair `![a, b]` equals `a ^^^ b`. -/
theorem nimSumFin_two (a b : ℕ) : nimSumFin ![a, b] = a ^^^ b := by
  simp

/-- Component evaluation of `nimSumFin` on `Fin 2`. -/
theorem nimSumFin_two_apply (f : Fin 2 → ℕ) : nimSumFin f = f 0 ^^^ f 1 := by
  rw [nimSumFin_succ, nimSumFin_one]
  rfl

/-- If every entry of `f` is `0`, then `nimSumFin f = 0`. -/
theorem nimSumFin_eq_zero_of_forall_eq_zero {k : ℕ} {f : Fin k → ℕ} (h : ∀ i : Fin k, f i = 0) :
    nimSumFin f = 0 := by
  induction k with
  | zero => exact nimSumFin_zero f
  | succ k ih => rw [nimSumFin_succ, h 0, ih fun i ↦ h i.succ, Nat.zero_xor]

/-- Single-coordinate update XOR law for `nimSumFin`: updating coordinate `j` to `v` changes the
Nim-sum by `f j ^^^ v`. -/
theorem nimSumFin_update {k : ℕ} (f : Fin k → ℕ) (j : Fin k) (v : ℕ) :
    nimSumFin (Function.update f j v) = nimSumFin f ^^^ f j ^^^ v := by
  induction k with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    refine Fin.cases ?_ ?_ j
    · rw [nimSumFin_succ, nimSumFin_succ, Function.update_self]
      have htail :
          (fun i : Fin k ↦ Function.update f 0 v i.succ) = fun i : Fin k ↦ f i.succ :=
        funext fun i ↦ Function.update_of_ne (Fin.succ_ne_zero i) v f
      rw [htail, Nat.xor_comm (f 0), Nat.xor_xor_cancel_right, Nat.xor_comm]
    · intro j'
      rw [nimSumFin_succ, nimSumFin_succ, Function.update_of_ne (Fin.succ_ne_zero j').symm]
      have htail : (fun m : Fin k ↦ Function.update f j'.succ v m.succ) =
          Function.update (fun m : Fin k ↦ f m.succ) j' v := by
        ext m
        rcases eq_or_ne m j' with rfl | hmj
        · simp
        · simp [Function.update_of_ne hmj, Function.update_of_ne (Fin.succ_inj.ne.mpr hmj)]
      rw [htail, ih (fun m : Fin k ↦ f m.succ) j', Nat.xor_assoc (f 0), Nat.xor_assoc (f 0),
        Nat.xor_assoc]

/-- Any target value `c < nimSumFin f` can be achieved by decreasing a single coordinate of `f`. -/
theorem exists_update_lt_nimSumFin_eq {k : ℕ} {f : Fin k → ℕ} {c : ℕ}
    (hc : c < nimSumFin f) :
    ∃ j : Fin k, ∃ v < f j, nimSumFin (Function.update f j v) = c := by
  induction k generalizing c with
  | zero =>
    rw [nimSumFin_zero] at hc
    exact (Nat.not_lt_zero c hc).elim
  | succ k ih =>
    rw [nimSumFin_succ] at hc
    rcases Nat.lt_xor_cases hc with hleft | hright
    · refine ⟨0, c ^^^ nimSumFin (fun i : Fin k ↦ f i.succ), hleft, ?_⟩
      rw [nimSumFin_succ, Function.update_self]
      have htail : (fun i : Fin k ↦ Function.update f 0
          (c ^^^ nimSumFin (fun i : Fin k ↦ f i.succ)) i.succ) =
          fun i : Fin k ↦ f i.succ :=
        funext fun i ↦ Function.update_of_ne (Fin.succ_ne_zero i) _ f
      rw [htail, Nat.xor_xor_cancel_right]
    · obtain ⟨j', v, hv, hupd⟩ := ih (f := fun i : Fin k ↦ f i.succ) hright
      refine ⟨j'.succ, v, hv, ?_⟩
      rw [nimSumFin_succ, Function.update_of_ne (Fin.succ_ne_zero j').symm]
      have htail : (fun i : Fin k ↦ Function.update f j'.succ v i.succ) =
          Function.update (fun i : Fin k ↦ f i.succ) j' v := by
        ext i
        rcases eq_or_ne i j' with rfl | hij
        · simp
        · simp [Function.update_of_ne hij, Function.update_of_ne (Fin.succ_inj.ne.mpr hij)]
      rw [htail, hupd, Nat.xor_comm (f 0), Nat.xor_xor_cancel_right]

/-- Whenever `nimSumFin f ≠ 0`, some coordinate `j` satisfies `f j ^^^ nimSumFin f < f j`. -/
theorem exists_xor_nimSumFin_lt {k : ℕ} {f : Fin k → ℕ} (h : nimSumFin f ≠ 0) :
    ∃ j : Fin k, f j ^^^ nimSumFin f < f j := by
  obtain ⟨j, v, hv, hupd⟩ := exists_update_lt_nimSumFin_eq (Nat.pos_of_ne_zero h)
  rw [nimSumFin_update] at hupd
  have hv_eq : v = f j ^^^ nimSumFin f := by
    have h1 := congrArg ((nimSumFin f ^^^ f j) ^^^ ·) hupd
    rw [Nat.xor_zero, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor,
      Nat.xor_comm (nimSumFin f)] at h1
    exact h1
  exact ⟨j, hv_eq ▸ hv⟩

/-- **Multi-Theater Grundy Formula (`multiTheaterGame`).** The normal-play Grundy value of a joint
state `r` equals the Nim-sum of its component Grundy values. -/
theorem multiTheaterGame_grundy_eq_nimSum {k : ℕ} (m N : Fin k → ℕ)
    (r : ∀ i : Fin k, Fin (N i + 1)) :
    (multiTheaterGame m N).grundy
        multiTheaterGame_wellFounded_flip
        multiTheaterGame_isOutLocallyFinite r =
      nimSumFin (fun i ↦ singleTheaterGrundy (m i) (N i) (r i)) := by
  have hpi := Digraph.piCartesianSum_grundy_fin
    (D := fun i ↦ singleTheaterGame (m i) (N i))
    (fun _ ↦ singleTheaterGame_wellFounded_flip)
    (fun _ ↦ singleTheaterGame_isOutLocallyFinite)
    (Digraph.piCartesianSum_wellFounded_flip_fin fun _ ↦ singleTheaterGame_wellFounded_flip)
    (Digraph.piCartesianSum_isOutLocallyFinite_fin fun _ ↦ singleTheaterGame_isOutLocallyFinite)
    r
  exact (digraph_grundy_congr_eq (multiTheaterGame_def m N) _ _ _ _ r).trans hpi

/-- Rewriting the component Nim-sum into modular residue form `r_i % (m_i + 1)`. -/
theorem nimSumFin_singleTheaterGrundy_eq_mod {k : ℕ} (m N : Fin k → ℕ)
    (r : ∀ i : Fin k, Fin (N i + 1)) :
    nimSumFin (fun i ↦ singleTheaterGrundy (m i) (N i) (r i)) =
      nimSumFin (fun i ↦ (r i).1 % (m i + 1)) :=
  nimSumFin_congr fun i ↦ singleTheaterGrundy_eq_mod (m i) (N i) (r i)

/-- **Multi-Theater Grundy Formula (`multiTheaterGame`, Modular Form).** -/
theorem multiTheaterGame_grundy_eq_nimSum_mod {k : ℕ} (m N : Fin k → ℕ)
    (r : ∀ i : Fin k, Fin (N i + 1)) :
    (multiTheaterGame m N).grundy
        multiTheaterGame_wellFounded_flip
        multiTheaterGame_isOutLocallyFinite r =
      nimSumFin (fun i ↦ (r i).1 % (m i + 1)) := by
  rw [multiTheaterGame_grundy_eq_nimSum, nimSumFin_singleTheaterGrundy_eq_mod]

/-- **Multi-Theater Nim-Sum Stability (`multiTheaterGame`, Grundy Form).** A joint state `r` is a
normal-play P-position if and only if the Nim-sum of its component Grundy values is `0`. -/
theorem multiTheaterGame_isPPosition_iff_nimSum_grundy {k : ℕ} (m N : Fin k → ℕ)
    (r : ∀ i : Fin k, Fin (N i + 1)) :
    (multiTheaterGame m N).IsPPosition multiTheaterGame_wellFounded_flip r ↔
      nimSumFin (fun i ↦ singleTheaterGrundy (m i) (N i) (r i)) = 0 := by
  rw [← Digraph.grundy_eq_zero_iff_isPPosition (hfin := multiTheaterGame_isOutLocallyFinite),
    multiTheaterGame_grundy_eq_nimSum]

/-- **Multi-Theater Nim-Sum Stability (`multiTheaterGame`, Congruence Form).** A joint state `r`
is a normal-play P-position if and only if `⊕_i (r_i % (m_i + 1)) = 0`. -/
theorem multiTheaterGame_isPPosition_iff_nimSum_mod {k : ℕ} (m N : Fin k → ℕ)
    (r : ∀ i : Fin k, Fin (N i + 1)) :
    (multiTheaterGame m N).IsPPosition multiTheaterGame_wellFounded_flip r ↔
      nimSumFin (fun i ↦ (r i).1 % (m i + 1)) = 0 := by
  rw [multiTheaterGame_isPPosition_iff_nimSum_grundy, nimSumFin_singleTheaterGrundy_eq_mod]

/-- Characterization of normal-play N-positions in `multiTheaterGame m N` via nonzero Grundy
Nim-sum. -/
theorem multiTheaterGame_isNPosition_iff_nimSum_ne_zero {k : ℕ} (m N : Fin k → ℕ)
    (r : ∀ i : Fin k, Fin (N i + 1)) :
    (multiTheaterGame m N).IsNPosition multiTheaterGame_wellFounded_flip r ↔
      nimSumFin (fun i ↦ singleTheaterGrundy (m i) (N i) (r i)) ≠ 0 := by
  rw [Digraph.isNPosition_iff_not_isPPosition, multiTheaterGame_isPPosition_iff_nimSum_grundy]

/-- Characterization of normal-play N-positions in `multiTheaterGame m N` via nonzero modular
Nim-sum. -/
theorem multiTheaterGame_isNPosition_iff_nimSum_mod_ne_zero {k : ℕ} (m N : Fin k → ℕ)
    (r : ∀ i : Fin k, Fin (N i + 1)) :
    (multiTheaterGame m N).IsNPosition multiTheaterGame_wellFounded_flip r ↔
      nimSumFin (fun i ↦ (r i).1 % (m i + 1)) ≠ 0 := by
  rw [Digraph.isNPosition_iff_not_isPPosition, multiTheaterGame_isPPosition_iff_nimSum_mod]

/-- Every legal move from a zero-Nim-sum state in `multiTheaterGame m N` yields a nonzero Nim-sum.
-/
theorem multiTheaterGame_nimSum_ne_zero_of_adj {k : ℕ} {m N : Fin k → ℕ}
    {r r' : ∀ i : Fin k, Fin (N i + 1)}
    (hs : nimSumFin (fun i ↦ singleTheaterGrundy (m i) (N i) (r i)) = 0)
    (hadj : (multiTheaterGame m N).Adj r r') :
    nimSumFin (fun i ↦ singleTheaterGrundy (m i) (N i) (r' i)) ≠ 0 := by
  rw [← multiTheaterGame_grundy_eq_nimSum] at hs ⊢
  exact hs ▸ Digraph.grundy_ne_of_adj hadj

/-- Explicit winning-move existence in `multiTheaterGame m N`: from any state with nonzero Nim-sum,
there is a legal move in a single theater reducing the Nim-sum to `0` (hence reaching a P-position).
-/
theorem multiTheaterGame_exists_winning_move_of_nimSum_ne_zero {k : ℕ} {m N : Fin k → ℕ}
    {r : ∀ i : Fin k, Fin (N i + 1)}
    (hs : nimSumFin (fun i ↦ singleTheaterGrundy (m i) (N i) (r i)) ≠ 0) :
    ∃ r' : ∀ i : Fin k, Fin (N i + 1),
      (multiTheaterGame m N).Adj r r' ∧
        nimSumFin (fun i ↦ singleTheaterGrundy (m i) (N i) (r' i)) = 0 ∧
        (multiTheaterGame m N).IsPPosition multiTheaterGame_wellFounded_flip r' := by
  obtain ⟨j, hj⟩ := exists_xor_nimSumFin_lt hs
  obtain ⟨rj', hadjj, hgj⟩ := singleTheaterGame_exists_adj_grundy_eq hj
  let r' : ∀ i : Fin k, Fin (N i + 1) := Function.update r j rj'
  have hadj : (multiTheaterGame m N).Adj r r' :=
    multiTheaterGame_adj_iff.mpr
      ⟨j, by simpa [r'] using hadjj, fun i hi ↦ Function.update_of_ne hi rj' r⟩
  have hfun : (fun i : Fin k ↦ singleTheaterGrundy (m i) (N i) (r' i)) =
      Function.update (fun i : Fin k ↦ singleTheaterGrundy (m i) (N i) (r i)) j
        (singleTheaterGrundy (m j) (N j) (r j) ^^^
          nimSumFin (fun i ↦ singleTheaterGrundy (m i) (N i) (r i))) := by
    ext i
    rcases eq_or_ne i j with rfl | hij
    · simpa [r'] using hgj
    · simp [r', Function.update_of_ne hij]
  have hnim : nimSumFin (fun i ↦ singleTheaterGrundy (m i) (N i) (r' i)) = 0 := by
    rw [hfun, nimSumFin_update, Nat.xor_assoc,
      ← Nat.xor_assoc (singleTheaterGrundy (m j) (N j) (r j)),
      Nat.xor_self, Nat.zero_xor, Nat.xor_self]
  exact ⟨r', hadj, hnim, (multiTheaterGame_isPPosition_iff_nimSum_grundy m N r').mpr hnim⟩

/-- **Multi-Theater Grundy Formula (`multiTheaterSubtractionGame`).** -/
theorem multiTheaterSubtractionGame_grundy_eq_nimSum {k : ℕ} (m : Fin k → ℕ)
    (r : Fin k → ℕ) :
    (multiTheaterSubtractionGame m).grundy
        multiTheaterSubtractionGame_wellFounded_flip
        multiTheaterSubtractionGame_isOutLocallyFinite r =
      nimSumFin (fun i ↦ singleTheaterSubtractionGrundy (m i) (r i)) := by
  have hpi := Digraph.piCartesianSum_grundy_fin
    (D := fun i ↦ singleTheaterSubtractionGame (m i))
    (fun _ ↦ singleTheaterSubtractionGame_wellFounded_flip)
    (fun _ ↦ singleTheaterSubtractionGame_isOutLocallyFinite)
    (Digraph.piCartesianSum_wellFounded_flip_fin fun _ ↦
      singleTheaterSubtractionGame_wellFounded_flip)
    (Digraph.piCartesianSum_isOutLocallyFinite_fin fun _ ↦
      singleTheaterSubtractionGame_isOutLocallyFinite)
    r
  exact (digraph_grundy_congr_eq (multiTheaterSubtractionGame_def m) _ _ _ _ r).trans hpi

/-- Rewriting the unbounded component Nim-sum into modular residue form `r_i % (m_i + 1)`. -/
theorem nimSumFin_singleTheaterSubtractionGrundy_eq_mod {k : ℕ} (m : Fin k → ℕ)
    (r : Fin k → ℕ) :
    nimSumFin (fun i ↦ singleTheaterSubtractionGrundy (m i) (r i)) =
      nimSumFin (fun i ↦ r i % (m i + 1)) :=
  nimSumFin_congr fun i ↦ singleTheaterSubtractionGrundy_eq_mod (m i) (r i)

/-- **Multi-Theater Grundy Formula (`multiTheaterSubtractionGame`, Modular Form).** -/
theorem multiTheaterSubtractionGame_grundy_eq_nimSum_mod {k : ℕ} (m : Fin k → ℕ)
    (r : Fin k → ℕ) :
    (multiTheaterSubtractionGame m).grundy
        multiTheaterSubtractionGame_wellFounded_flip
        multiTheaterSubtractionGame_isOutLocallyFinite r =
      nimSumFin (fun i ↦ r i % (m i + 1)) := by
  rw [multiTheaterSubtractionGame_grundy_eq_nimSum, nimSumFin_singleTheaterSubtractionGrundy_eq_mod]

/-- **Multi-Theater Nim-Sum Stability (`multiTheaterSubtractionGame`, Grundy Form).** -/
theorem multiTheaterSubtractionGame_isPPosition_iff_nimSum_grundy {k : ℕ} (m : Fin k → ℕ)
    (r : Fin k → ℕ) :
    (multiTheaterSubtractionGame m).IsPPosition
        multiTheaterSubtractionGame_wellFounded_flip r ↔
      nimSumFin (fun i ↦ singleTheaterSubtractionGrundy (m i) (r i)) = 0 := by
  rw [← Digraph.grundy_eq_zero_iff_isPPosition
      (hfin := multiTheaterSubtractionGame_isOutLocallyFinite),
    multiTheaterSubtractionGame_grundy_eq_nimSum]

/-- **Multi-Theater Nim-Sum Stability (`multiTheaterSubtractionGame`, Congruence Form).** -/
theorem multiTheaterSubtractionGame_isPPosition_iff_nimSum_mod {k : ℕ} (m : Fin k → ℕ)
    (r : Fin k → ℕ) :
    (multiTheaterSubtractionGame m).IsPPosition
        multiTheaterSubtractionGame_wellFounded_flip r ↔
      nimSumFin (fun i ↦ r i % (m i + 1)) = 0 := by
  rw [multiTheaterSubtractionGame_isPPosition_iff_nimSum_grundy,
    nimSumFin_singleTheaterSubtractionGrundy_eq_mod]

/-- Characterization of normal-play N-positions in `multiTheaterSubtractionGame m` via nonzero
Grundy Nim-sum. -/
theorem multiTheaterSubtractionGame_isNPosition_iff_nimSum_ne_zero {k : ℕ} (m : Fin k → ℕ)
    (r : Fin k → ℕ) :
    (multiTheaterSubtractionGame m).IsNPosition
        multiTheaterSubtractionGame_wellFounded_flip r ↔
      nimSumFin (fun i ↦ singleTheaterSubtractionGrundy (m i) (r i)) ≠ 0 := by
  rw [Digraph.isNPosition_iff_not_isPPosition,
    multiTheaterSubtractionGame_isPPosition_iff_nimSum_grundy]

/-- Characterization of normal-play N-positions in `multiTheaterSubtractionGame m` via nonzero
modular Nim-sum. -/
theorem multiTheaterSubtractionGame_isNPosition_iff_nimSum_mod_ne_zero {k : ℕ} (m : Fin k → ℕ)
    (r : Fin k → ℕ) :
    (multiTheaterSubtractionGame m).IsNPosition
        multiTheaterSubtractionGame_wellFounded_flip r ↔
      nimSumFin (fun i ↦ r i % (m i + 1)) ≠ 0 := by
  rw [Digraph.isNPosition_iff_not_isPPosition,
    multiTheaterSubtractionGame_isPPosition_iff_nimSum_mod]

/-- Every legal move from a zero-Nim-sum state in `multiTheaterSubtractionGame m` yields a nonzero
Nim-sum. -/
theorem multiTheaterSubtractionGame_nimSum_ne_zero_of_adj {k : ℕ} {m : Fin k → ℕ}
    {r r' : Fin k → ℕ}
    (hs : nimSumFin (fun i ↦ singleTheaterSubtractionGrundy (m i) (r i)) = 0)
    (hadj : (multiTheaterSubtractionGame m).Adj r r') :
    nimSumFin (fun i ↦ singleTheaterSubtractionGrundy (m i) (r' i)) ≠ 0 := by
  rw [← multiTheaterSubtractionGame_grundy_eq_nimSum] at hs ⊢
  exact hs ▸ Digraph.grundy_ne_of_adj hadj

/-- Explicit winning-move existence in `multiTheaterSubtractionGame m`: from any state with nonzero
Nim-sum, there is a legal move reducing the Nim-sum to `0` (hence reaching a P-position). -/
theorem multiTheaterSubtractionGame_exists_winning_move_of_nimSum_ne_zero {k : ℕ} {m : Fin k → ℕ}
    {r : Fin k → ℕ}
    (hs : nimSumFin (fun i ↦ singleTheaterSubtractionGrundy (m i) (r i)) ≠ 0) :
    ∃ r' : Fin k → ℕ,
      (multiTheaterSubtractionGame m).Adj r r' ∧
        nimSumFin (fun i ↦ singleTheaterSubtractionGrundy (m i) (r' i)) = 0 ∧
        (multiTheaterSubtractionGame m).IsPPosition
          multiTheaterSubtractionGame_wellFounded_flip r' := by
  obtain ⟨j, hj⟩ := exists_xor_nimSumFin_lt hs
  obtain ⟨rj', hadjj, hgj⟩ := singleTheaterSubtractionGame_exists_adj_grundy_eq hj
  let r' : Fin k → ℕ := Function.update r j rj'
  have hadj : (multiTheaterSubtractionGame m).Adj r r' :=
    multiTheaterSubtractionGame_adj_iff.mpr
      ⟨j, by simpa [r'] using hadjj, fun i hi ↦ Function.update_of_ne hi rj' r⟩
  have hfun : (fun i : Fin k ↦ singleTheaterSubtractionGrundy (m i) (r' i)) =
      Function.update (fun i : Fin k ↦ singleTheaterSubtractionGrundy (m i) (r i)) j
        (singleTheaterSubtractionGrundy (m j) (r j) ^^^
          nimSumFin (fun i ↦ singleTheaterSubtractionGrundy (m i) (r i))) := by
    ext i
    rcases eq_or_ne i j with rfl | hij
    · simpa [r'] using hgj
    · simp [r', Function.update_of_ne hij]
  have hnim : nimSumFin (fun i ↦ singleTheaterSubtractionGrundy (m i) (r' i)) = 0 := by
    rw [hfun, nimSumFin_update, Nat.xor_assoc,
      ← Nat.xor_assoc (singleTheaterSubtractionGrundy (m j) (r j)), Nat.xor_self,
      Nat.zero_xor, Nat.xor_self]
  exact ⟨r', hadj, hnim,
    (multiTheaterSubtractionGame_isPPosition_iff_nimSum_grundy m r').mpr hnim⟩

/-- The upward rung-indexed `k`-theater escalation game on `∀ i : Fin k, Fin (N i + 1)`, defined
as the disjunctive sum of `singleTheaterRungGame (m i) (N i)`. -/
def multiTheaterRungGame {k : ℕ} (m N : Fin k → ℕ) : Digraph (∀ i : Fin k, Fin (N i + 1)) :=
  Digraph.piCartesianSum (fun i ↦ singleTheaterRungGame (m i) (N i))

/-- Definitional unfolding of `multiTheaterRungGame`. -/
lemma multiTheaterRungGame_def {k : ℕ} (m N : Fin k → ℕ) :
    multiTheaterRungGame m N =
      Digraph.piCartesianSum (fun i ↦ singleTheaterRungGame (m i) (N i)) := rfl

/-- Adjacency characterization in `multiTheaterRungGame m N`. -/
@[grind =]
theorem multiTheaterRungGame_adj_iff {k : ℕ} {m N : Fin k → ℕ}
    {n n' : ∀ i : Fin k, Fin (N i + 1)} :
    (multiTheaterRungGame m N).Adj n n' ↔
      ∃ i : Fin k, (singleTheaterRungGame (m i) (N i)).Adj (n i) (n' i) ∧
        ∀ j : Fin k, j ≠ i → n' j = n j :=
  Digraph.piCartesianSum_adj _ n n'

/-- Reverse-move well-foundedness of `multiTheaterRungGame m N`. -/
theorem multiTheaterRungGame_wellFounded_flip {k : ℕ} {m N : Fin k → ℕ} :
    WellFounded (flip (multiTheaterRungGame m N).Adj) :=
  Digraph.piCartesianSum_wellFounded_flip_fin fun _ ↦ singleTheaterRungGame_wellFounded_flip

/-- Out-local finiteness of `multiTheaterRungGame m N`. -/
theorem multiTheaterRungGame_isOutLocallyFinite {k : ℕ} {m N : Fin k → ℕ} :
    (multiTheaterRungGame m N).IsOutLocallyFinite :=
  Digraph.piCartesianSum_isOutLocallyFinite_fin fun _ ↦ singleTheaterRungGame_isOutLocallyFinite

/-- Componentwise rung-to-distance digraph isomorphism identifying `multiTheaterRungGame m N` with
`multiTheaterGame m N`. -/
def multiTheaterRungIso {k : ℕ} (m N : Fin k → ℕ) :
    (multiTheaterRungGame m N).Iso (multiTheaterGame m N) where
  toFun n i := distanceOfRung (n i)
  invFun r i := distanceOfRung (r i)
  left_inv n := funext fun i ↦ distanceOfRung_distanceOfRung (n i)
  right_inv r := funext fun i ↦ distanceOfRung_distanceOfRung (r i)
  map_rel_iff' := by
    intro n n'
    simp only [Equiv.coe_fn_mk, multiTheaterRungGame_adj_iff, multiTheaterGame_adj_iff]
    refine exists_congr fun i ↦ and_congr ?_ ?_
    · exact (singleTheaterRungIso (m i) (N i)).map_rel_iff'
    · refine forall_congr' fun j ↦ imp_congr_right fun _ ↦ ?_
      exact ⟨fun h ↦ (distanceOfRung_involutive (N j)).injective h, fun h ↦ h ▸ rfl⟩

/-- Forward evaluation of `multiTheaterRungIso`. -/
@[simp, grind =]
theorem multiTheaterRungIso_apply {k : ℕ} (m N : Fin k → ℕ)
    (n : ∀ i : Fin k, Fin (N i + 1)) (i : Fin k) :
    multiTheaterRungIso m N n i = distanceOfRung (n i) := rfl

/-- Inverse evaluation of `multiTheaterRungIso`. -/
@[simp, grind =]
theorem multiTheaterRungIso_symm_apply {k : ℕ} (m N : Fin k → ℕ)
    (r : ∀ i : Fin k, Fin (N i + 1)) (i : Fin k) :
    (multiTheaterRungIso m N).symm r i = distanceOfRung (r i) := rfl

/-- **Rung-Indexed Multi-Theater Grundy Formula.** The normal-play Grundy value at joint rung
profile `n` equals `⊕_i ((N_i - n_i) % (m_i + 1))`. -/
theorem multiTheaterRungGame_grundy_eq_nimSum_mod {k : ℕ} (m N : Fin k → ℕ)
    (n : ∀ i : Fin k, Fin (N i + 1)) :
    (multiTheaterRungGame m N).grundy
        multiTheaterRungGame_wellFounded_flip
        multiTheaterRungGame_isOutLocallyFinite n =
      nimSumFin (fun i ↦ (N i - (n i).1) % (m i + 1)) := by
  rw [← Digraph.Iso.grundy_eq (multiTheaterRungIso m N) multiTheaterRungGame_wellFounded_flip
      multiTheaterRungGame_isOutLocallyFinite multiTheaterGame_wellFounded_flip
      multiTheaterGame_isOutLocallyFinite n,
    multiTheaterGame_grundy_eq_nimSum_mod]
  exact nimSumFin_congr fun i ↦ by rw [multiTheaterRungIso_apply, distanceOfRung_val]

/-- **Rung-Indexed Multi-Theater Nim-Sum Corollary.** A joint rung configuration `n` is a
normal-play P-position in `multiTheaterRungGame m N` if and only if
`⊕_i ((N_i - n_i) % (m_i + 1)) = 0`. -/
theorem multiTheaterRungGame_isPPosition_iff_nimSum_mod {k : ℕ} (m N : Fin k → ℕ)
    (n : ∀ i : Fin k, Fin (N i + 1)) :
    (multiTheaterRungGame m N).IsPPosition multiTheaterRungGame_wellFounded_flip n ↔
      nimSumFin (fun i ↦ (N i - (n i).1) % (m i + 1)) = 0 := by
  rw [← Digraph.grundy_eq_zero_iff_isPPosition (hfin := multiTheaterRungGame_isOutLocallyFinite),
    multiTheaterRungGame_grundy_eq_nimSum_mod]

/-- **Rung-Reindexed Stability Corollary on `multiTheaterGame m N`.** -/
theorem multiTheaterGame_distanceOfRung_isPPosition_iff {k : ℕ} (m N : Fin k → ℕ)
    (n : ∀ i : Fin k, Fin (N i + 1)) :
    (multiTheaterGame m N).IsPPosition multiTheaterGame_wellFounded_flip
        (fun i ↦ distanceOfRung (n i)) ↔
      nimSumFin (fun i ↦ (N i - (n i).1) % (m i + 1)) = 0 := by
  rw [multiTheaterGame_isPPosition_iff_nimSum_mod]
  simp only [distanceOfRung_val]

end MultiTheaterNimSum

/-! ### 3. Non-Additivity and Non-Dominance of Joint Stability -/

section NonAdditivityAndNonDominance

/-- Dependent two-theater state constructor `(a, b) : ∀ i : Fin 2, Fin (N i + 1)`. -/
def twoTheaterState {N : Fin 2 → ℕ} (a : Fin (N 0 + 1)) (b : Fin (N 1 + 1)) :
    ∀ i : Fin 2, Fin (N i + 1)
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b

/-- Definitional unfolding of `twoTheaterState`. -/
lemma twoTheaterState_def {N : Fin 2 → ℕ} (a : Fin (N 0 + 1)) (b : Fin (N 1 + 1)) (i : Fin 2) :
    twoTheaterState (N := N) a b i = match i with | ⟨0, _⟩ => a | ⟨1, _⟩ => b := rfl

/-- Evaluation of `twoTheaterState` at theater `0`. -/
@[simp, grind =]
theorem twoTheaterState_zero {N : Fin 2 → ℕ} (a : Fin (N 0 + 1)) (b : Fin (N 1 + 1)) :
    twoTheaterState (N := N) a b 0 = a := rfl

/-- Evaluation of `twoTheaterState` at theater `1`. -/
@[simp, grind =]
theorem twoTheaterState_one {N : Fin 2 → ℕ} (a : Fin (N 0 + 1)) (b : Fin (N 1 + 1)) :
    twoTheaterState (N := N) a b 1 = b := rfl

/-- Extensionality for `twoTheaterState` in terms of coordinates `0` and `1`. -/
theorem twoTheaterState_eq_iff {N : Fin 2 → ℕ} {a : Fin (N 0 + 1)} {b : Fin (N 1 + 1)}
    {r : ∀ i : Fin 2, Fin (N i + 1)} :
    r = twoTheaterState (N := N) a b ↔ r 0 = a ∧ r 1 = b := by
  refine ⟨fun h ↦ by subst h; exact ⟨rfl, rfl⟩, fun ⟨h0, h1⟩ ↦ funext fun i ↦ ?_⟩
  fin_cases i
  · exact h0
  · exact h1

private lemma fin2_sup' (f : Fin 2 → ℕ) :
    Finset.univ.sup' Finset.univ_nonempty f = max (f 0) (f 1) := by
  refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) (max_le ?_ ?_)
  · fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact Finset.le_sup' f (Finset.mem_univ 0)
  · exact Finset.le_sup' f (Finset.mem_univ 1)

/-- **Non-Additivity Witness.** For `k = 2`, `m = ![2, 2]`, `N = ![10, 10]`, the states `(1, 1)` and
`(2, 0)` share both total threshold distance `2` and Grundy sum `2`, yet `(1, 1)` is a normal-play
P-position while `(2, 0)` is a normal-play N-position. -/
theorem multiTheater_nonAdditivity_witness :
    let m : Fin 2 → ℕ := ![2, 2]
    let N : Fin 2 → ℕ := ![10, 10]
    let r₁ := twoTheaterState (N := N) 1 1
    let r₂ := twoTheaterState (N := N) 2 0
    (∑ i : Fin 2, (r₁ i).1) = 2 ∧
      (∑ i : Fin 2, (r₂ i).1) = 2 ∧
      (∑ i : Fin 2, singleTheaterGrundy (m i) (N i) (r₁ i)) = 2 ∧
      (∑ i : Fin 2, singleTheaterGrundy (m i) (N i) (r₂ i)) = 2 ∧
      (multiTheaterGame m N).IsPPosition multiTheaterGame_wellFounded_flip r₁ ∧
      (multiTheaterGame m N).IsNPosition multiTheaterGame_wellFounded_flip r₂ := by
  dsimp only
  have hP : (multiTheaterGame ![2, 2] ![10, 10]).IsPPosition multiTheaterGame_wellFounded_flip
      (twoTheaterState (N := ![10, 10]) 1 1) := by
    rw [multiTheaterGame_isPPosition_iff_nimSum_mod, nimSumFin_two_apply]
    decide
  have hN : (multiTheaterGame ![2, 2] ![10, 10]).IsNPosition multiTheaterGame_wellFounded_flip
      (twoTheaterState (N := ![10, 10]) 2 0) := by
    rw [multiTheaterGame_isNPosition_iff_nimSum_mod_ne_zero, nimSumFin_two_apply]
    decide
  refine ⟨by decide, by decide, ?_, ?_, hP, hN⟩
  · simp [Fin.sum_univ_two]
  · simp [Fin.sum_univ_two]

/-- **Impossibility of Sum-of-Distances Determinacy.** No function of the sum of remaining
distances `∑ i, r_i` determines normal-play P-position stability. -/
theorem multiTheater_isPPosition_not_factor_sum_distance :
    ¬ ∃ f : ℕ → Prop, ∀ r : ∀ i : Fin 2, Fin ((![10, 10] i) + 1),
      (multiTheaterGame ![2, 2] ![10, 10]).IsPPosition multiTheaterGame_wellFounded_flip r ↔
        f (∑ i : Fin 2, (r i).1) := by
  rintro ⟨f, hf⟩
  obtain ⟨hd1, hd2, _, _, hP, hN⟩ := multiTheater_nonAdditivity_witness
  have hf1 : f 2 := hd1 ▸ (hf (twoTheaterState (N := ![10, 10]) 1 1)).mp hP
  have hf2 : ¬ f 2 := by
    rw [← hd2, ← hf (twoTheaterState (N := ![10, 10]) 2 0)]
    exact (Digraph.isNPosition_iff_not_isPPosition).mp hN
  exact hf2 hf1

/-- **Impossibility of Sum-of-Grundy-Values Determinacy.** No function of the sum of component
Grundy values `∑ i, G_i(r_i)` determines normal-play P-position stability. -/
theorem multiTheater_isPPosition_not_factor_sum_grundy :
    ¬ ∃ f : ℕ → Prop, ∀ r : ∀ i : Fin 2, Fin ((![10, 10] i) + 1),
      (multiTheaterGame ![2, 2] ![10, 10]).IsPPosition multiTheaterGame_wellFounded_flip r ↔
        f (∑ i : Fin 2, singleTheaterGrundy (![2, 2] i) (![10, 10] i) (r i)) := by
  rintro ⟨f, hf⟩
  obtain ⟨_, _, hg1, hg2, hP, hN⟩ := multiTheater_nonAdditivity_witness
  have hf1 : f 2 := hg1 ▸ (hf (twoTheaterState (N := ![10, 10]) 1 1)).mp hP
  have hf2 : ¬ f 2 := by
    rw [← hg2, ← hf (twoTheaterState (N := ![10, 10]) 2 0)]
    exact (Digraph.isNPosition_iff_not_isPPosition).mp hN
  exact hf2 hf1

/-- **Impossibility of Sum-of-Distances Determinacy (Unbounded Subtraction Form).** -/
theorem multiTheaterSubtraction_isPPosition_not_factor_sum_distance :
    ¬ ∃ f : ℕ → Prop, ∀ r : Fin 2 → ℕ,
      (multiTheaterSubtractionGame ![2, 2]).IsPPosition
          multiTheaterSubtractionGame_wellFounded_flip r ↔
        f (∑ i : Fin 2, r i) := by
  rintro ⟨f, hf⟩
  have hP : (multiTheaterSubtractionGame ![2, 2]).IsPPosition
      multiTheaterSubtractionGame_wellFounded_flip ![1, 1] := by
    rw [multiTheaterSubtractionGame_isPPosition_iff_nimSum_mod, nimSumFin_two_apply]
    decide
  have hN : ¬ (multiTheaterSubtractionGame ![2, 2]).IsPPosition
      multiTheaterSubtractionGame_wellFounded_flip ![2, 0] := by
    rw [multiTheaterSubtractionGame_isPPosition_iff_nimSum_mod, nimSumFin_two_apply]
    decide
  have hf1 : f 2 := (show (∑ i : Fin 2, ![1, 1] i) = 2 by decide) ▸ (hf ![1, 1]).mp hP
  have hf2 : ¬ f 2 := (show (∑ i : Fin 2, ![2, 0] i) = 2 by decide) ▸ (hf ![2, 0]).not.mp hN
  exact hf2 hf1

/-- **Impossibility of Sum-of-Grundy-Values Determinacy (Unbounded Subtraction Form).** -/
theorem multiTheaterSubtraction_isPPosition_not_factor_sum_grundy :
    ¬ ∃ f : ℕ → Prop, ∀ r : Fin 2 → ℕ,
      (multiTheaterSubtractionGame ![2, 2]).IsPPosition
          multiTheaterSubtractionGame_wellFounded_flip r ↔
        f (∑ i : Fin 2, singleTheaterSubtractionGrundy (![2, 2] i) (r i)) := by
  rintro ⟨f, hf⟩
  have hP : (multiTheaterSubtractionGame ![2, 2]).IsPPosition
      multiTheaterSubtractionGame_wellFounded_flip ![1, 1] := by
    rw [multiTheaterSubtractionGame_isPPosition_iff_nimSum_mod, nimSumFin_two_apply]
    decide
  have hN : ¬ (multiTheaterSubtractionGame ![2, 2]).IsPPosition
      multiTheaterSubtractionGame_wellFounded_flip ![2, 0] := by
    rw [multiTheaterSubtractionGame_isPPosition_iff_nimSum_mod, nimSumFin_two_apply]
    decide
  have hg1 : (∑ i : Fin 2, singleTheaterSubtractionGrundy (![2, 2] i) (![1, 1] i)) = 2 := by
    simp [Fin.sum_univ_two]
  have hg2 : (∑ i : Fin 2, singleTheaterSubtractionGrundy (![2, 2] i) (![2, 0] i)) = 2 := by
    simp [Fin.sum_univ_two]
  exact (hg2 ▸ (hf ![2, 0]).not.mp hN) (hg1 ▸ (hf ![1, 1]).mp hP)

/-- **Non-Dominance by Most Dangerous Theater Witness.** For `k = 2`, `m = ![2, 2]`,
`N = ![10, 10]`, the states `(1, 1)` and `(1, 2)` share both minimum remaining distance `1` and
maximum escalation rung `9`, yet `(1, 1)` is a normal-play P-position while `(1, 2)` is a
normal-play N-position. -/
theorem multiTheater_nonDominance_witness :
    let m : Fin 2 → ℕ := ![2, 2]
    let N : Fin 2 → ℕ := ![10, 10]
    let r₁ := twoTheaterState (N := N) 1 1
    let r₃ := twoTheaterState (N := N) 1 2
    Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (r₁ i).1) = 1 ∧
      Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (r₃ i).1) = 1 ∧
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (distanceOfRung (r₁ i)).1) = 9 ∧
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (distanceOfRung (r₃ i)).1) = 9 ∧
      (multiTheaterGame m N).IsPPosition multiTheaterGame_wellFounded_flip r₁ ∧
      (multiTheaterGame m N).IsNPosition multiTheaterGame_wellFounded_flip r₃ := by
  dsimp only
  have hP : (multiTheaterGame ![2, 2] ![10, 10]).IsPPosition multiTheaterGame_wellFounded_flip
      (twoTheaterState (N := ![10, 10]) 1 1) := by
    rw [multiTheaterGame_isPPosition_iff_nimSum_mod, nimSumFin_two_apply]
    decide
  have hN : (multiTheaterGame ![2, 2] ![10, 10]).IsNPosition multiTheaterGame_wellFounded_flip
      (twoTheaterState (N := ![10, 10]) 1 2) := by
    rw [multiTheaterGame_isNPosition_iff_nimSum_mod_ne_zero, nimSumFin_two_apply]
    decide
  refine ⟨by decide, by decide, ?_, ?_, hP, hN⟩
  · rw [fin2_sup', twoTheaterState_zero, twoTheaterState_one, distanceOfRung_val,
      distanceOfRung_val]
    decide
  · rw [fin2_sup', twoTheaterState_zero, twoTheaterState_one, distanceOfRung_val,
      distanceOfRung_val]
    decide

/-- **Impossibility of Minimum-Distance Dominance.** No function of the minimum distance
`min_i r_i` to the nuclear threshold determines normal-play P-position stability. -/
theorem multiTheater_isPPosition_not_factor_min_distance :
    ¬ ∃ f : ℕ → Prop, ∀ r : ∀ i : Fin 2, Fin ((![10, 10] i) + 1),
      (multiTheaterGame ![2, 2] ![10, 10]).IsPPosition multiTheaterGame_wellFounded_flip r ↔
        f (Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (r i).1)) := by
  rintro ⟨f, hf⟩
  obtain ⟨hm1, hm3, _, _, hP, hN⟩ := multiTheater_nonDominance_witness
  have hf1 : f 1 := hm1 ▸ (hf (twoTheaterState (N := ![10, 10]) 1 1)).mp hP
  have hf3 : ¬ f 1 := by
    rw [← hm3, ← hf (twoTheaterState (N := ![10, 10]) 1 2)]
    exact (Digraph.isNPosition_iff_not_isPPosition).mp hN
  exact hf3 hf1

/-- **Impossibility of Maximum-Rung Dominance.** No function of the maximum escalation rung
`max_i n_i` determines normal-play P-position stability. -/
theorem multiTheater_isPPosition_not_factor_max_rung :
    ¬ ∃ f : ℕ → Prop, ∀ r : ∀ i : Fin 2, Fin ((![10, 10] i) + 1),
      (multiTheaterGame ![2, 2] ![10, 10]).IsPPosition multiTheaterGame_wellFounded_flip r ↔
        f (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (distanceOfRung (r i)).1)) := by
  rintro ⟨f, hf⟩
  obtain ⟨_, _, hn1, hn3, hP, hN⟩ := multiTheater_nonDominance_witness
  have hf1 : f 9 := hn1 ▸ (hf (twoTheaterState (N := ![10, 10]) 1 1)).mp hP
  have hf3 : ¬ f 9 := by
    rw [← hn3, ← hf (twoTheaterState (N := ![10, 10]) 1 2)]
    exact (Digraph.isNPosition_iff_not_isPPosition).mp hN
  exact hf3 hf1

end NonAdditivityAndNonDominance

/-! ### 4. Worked Two-Theater Example: Europe and the Pacific -/

section EuropeAndPacific

/-- Full component Grundy table for the Europe theater (`N₁ = 10`, `m₁ = 2`, `G₁(r) = r % 3`) across
all states `r ∈ {0, ..., 10}`. -/
theorem europe_grundy_table :
    (∀ r : Fin 11, singleTheaterGrundy 2 10 r = ![0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1] r) ∧
      (List.finRange 11).map (singleTheaterGrundy 2 10) =
        [0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1] := by
  have hfun : singleTheaterGrundy 2 10 = fun r : Fin 11 ↦ r.1 % 3 :=
    funext (singleTheaterGrundy_eq_mod 2 10)
  rw [hfun]
  refine ⟨fun r ↦ ?_, by decide⟩
  fin_cases r <;> decide

/-- Full component Grundy table for the Pacific theater (`N₂ = 8`, `m₂ = 3`, `G₂(r) = r % 4`) across
all states `r ∈ {0, ..., 8}`. -/
theorem pacific_grundy_table :
    (∀ r : Fin 9, singleTheaterGrundy 3 8 r = ![0, 1, 2, 3, 0, 1, 2, 3, 0] r) ∧
      (List.finRange 9).map (singleTheaterGrundy 3 8) =
        [0, 1, 2, 3, 0, 1, 2, 3, 0] := by
  have hfun : singleTheaterGrundy 3 8 = fun r : Fin 9 ↦ r.1 % 4 :=
    funext (singleTheaterGrundy_eq_mod 3 8)
  rw [hfun]
  refine ⟨fun r ↦ ?_, by decide⟩
  fin_cases r <;> decide

/-- State analysis of Europe (`N₁ = 10, m₁ = 2`) and the Pacific (`N₂ = 8, m₂ = 3`) at rungs
`n = (3, 2)` and remaining distances `r = (7, 6)`: `G₁(7) = 1`, `G₂(6) = 2`,
Nim-sum `1 ⊕ 2 = 3 ≠ 0`, and the joint state is a normal-play N-position. -/
theorem europe_pacific_state_analysis :
    let m : Fin 2 → ℕ := ![2, 3]
    let N : Fin 2 → ℕ := ![10, 8]
    let n := twoTheaterState (N := N) 3 2
    let r := twoTheaterState (N := N) 7 6
    (∀ i : Fin 2, distanceOfRung (n i) = r i) ∧
      singleTheaterGrundy 2 10 7 = 1 ∧
      singleTheaterGrundy 3 8 6 = 2 ∧
      nimSumFin (fun i ↦ singleTheaterGrundy (m i) (N i) (r i)) = 3 ∧
      nimSumFin (fun i ↦ singleTheaterGrundy (m i) (N i) (r i)) ≠ 0 ∧
      (multiTheaterGame m N).IsNPosition multiTheaterGame_wellFounded_flip r ∧
      (multiTheaterRungGame m N).IsNPosition multiTheaterRungGame_wellFounded_flip n ∧
      (multiTheaterSubtractionGame m).IsNPosition
        multiTheaterSubtractionGame_wellFounded_flip ![7, 6] := by
  dsimp only
  have hdist : ∀ i : Fin 2,
      distanceOfRung (twoTheaterState (N := ![10, 8]) 3 2 i) =
        twoTheaterState (N := ![10, 8]) 7 6 i := by
    intro i
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · exact Fin.ext (by rw [twoTheaterState_zero, twoTheaterState_zero, distanceOfRung_val]; decide)
    · exact Fin.ext (by rw [twoTheaterState_one, twoTheaterState_one, distanceOfRung_val]; decide)
  have hnim : nimSumFin (fun i ↦ singleTheaterGrundy (![2, 3] i) (![10, 8] i)
      (twoTheaterState (N := ![10, 8]) 7 6 i)) = 3 := by
    rw [nimSumFin_singleTheaterGrundy_eq_mod, nimSumFin_two_apply]
    decide
  have hnim_ne : nimSumFin (fun i ↦ singleTheaterGrundy (![2, 3] i) (![10, 8] i)
      (twoTheaterState (N := ![10, 8]) 7 6 i)) ≠ 0 := by
    rw [hnim]
    decide
  have hN_dist : (multiTheaterGame ![2, 3] ![10, 8]).IsNPosition
      multiTheaterGame_wellFounded_flip (twoTheaterState (N := ![10, 8]) 7 6) := by
    rw [multiTheaterGame_isNPosition_iff_nimSum_ne_zero]
    exact hnim_ne
  have hN_rung : (multiTheaterRungGame ![2, 3] ![10, 8]).IsNPosition
      multiTheaterRungGame_wellFounded_flip (twoTheaterState (N := ![10, 8]) 3 2) := by
    rw [Digraph.isNPosition_iff_not_isPPosition, multiTheaterRungGame_isPPosition_iff_nimSum_mod,
      nimSumFin_two_apply]
    decide
  have hN_sub : (multiTheaterSubtractionGame ![2, 3]).IsNPosition
      multiTheaterSubtractionGame_wellFounded_flip ![7, 6] := by
    rw [multiTheaterSubtractionGame_isNPosition_iff_nimSum_mod_ne_zero, nimSumFin_two_apply]
    decide
  exact ⟨hdist, by simp, by simp, hnim, hnim_ne, hN_dist, hN_rung, hN_sub⟩

/-- **Exact Winning-Move Characterization.** From joint state `(7, 6)` in
`multiTheaterGame ![2, 3] ![10, 8]`, a joint state `r'` is a legal option that is a normal-play
P-position if and only if `r' = (5, 6)` (escalating Europe by `2` rungs) or `r' = (7, 5)`
(escalating the Pacific by `1` rung). -/
theorem europe_pacific_winning_moves_iff :
    let m : Fin 2 → ℕ := ![2, 3]
    let N : Fin 2 → ℕ := ![10, 8]
    let r := twoTheaterState (N := N) 7 6
    ∀ r' : ∀ i : Fin 2, Fin (N i + 1),
      ((multiTheaterGame m N).Adj r r' ∧
          (multiTheaterGame m N).IsPPosition multiTheaterGame_wellFounded_flip r') ↔
        r' = twoTheaterState (N := N) 5 6 ∨ r' = twoTheaterState (N := N) 7 5 := by
  dsimp only
  intro r'
  constructor
  · rintro ⟨hadj, hP⟩
    rw [multiTheaterGame_adj_iff] at hadj
    rw [multiTheaterGame_isPPosition_iff_nimSum_mod, nimSumFin_two_apply] at hP
    change (r' 0).1 % 3 ^^^ (r' 1).1 % 4 = 0 at hP
    have hmod : (r' 0).1 % 3 = (r' 1).1 % 4 := by
      have h1 := congrArg (· ^^^ ((r' 1).1 % 4)) hP
      simpa only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.zero_xor] using h1
    obtain ⟨i, hi, hrest⟩ := hadj
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · have hr1 : r' 1 = twoTheaterState (N := ![10, 8]) 7 6 1 := hrest 1 (by decide)
      rw [twoTheaterState_one] at hr1
      have hr1_val : (r' 1).1 = 6 := by rw [hr1]; rfl
      rw [singleTheaterGame_adj_iff] at hi
      obtain ⟨d, hd1, hd2, _, heq⟩ := hi
      change d ≤ 2 at hd2
      have hr0_val : (r' 0).1 = 7 - d := by simpa using heq
      have hr0_eq : (r' 0).1 = 5 := by omega
      refine .inl (twoTheaterState_eq_iff.mpr ⟨Fin.ext ?_, hr1⟩)
      simpa using hr0_eq
    · have hr0 : r' 0 = twoTheaterState (N := ![10, 8]) 7 6 0 := hrest 0 (by decide)
      rw [twoTheaterState_zero] at hr0
      have hr0_val : (r' 0).1 = 7 := by rw [hr0]; rfl
      rw [singleTheaterGame_adj_iff] at hi
      obtain ⟨d, hd1, hd3, _, heq⟩ := hi
      change d ≤ 3 at hd3
      have hr1_val : (r' 1).1 = 6 - d := by simpa using heq
      have hr1_eq : (r' 1).1 = 5 := by omega
      refine .inr (twoTheaterState_eq_iff.mpr ⟨hr0, Fin.ext ?_⟩)
      simpa using hr1_eq
  · rintro (rfl | rfl)
    · refine ⟨multiTheaterGame_adj_iff.mpr ⟨0, ?_, fun j hj ↦ ?_⟩, ?_⟩
      · rw [singleTheaterGame_adj_iff]
        exact ⟨2, by decide, by decide, by decide, rfl⟩
      · fin_cases j
        · exact (hj rfl).elim
        · rfl
      · rw [multiTheaterGame_isPPosition_iff_nimSum_mod, nimSumFin_two_apply]
        decide
    · refine ⟨multiTheaterGame_adj_iff.mpr ⟨1, ?_, fun j hj ↦ ?_⟩, ?_⟩
      · rw [singleTheaterGame_adj_iff]
        exact ⟨1, le_rfl, by decide, by decide, rfl⟩
      · fin_cases j
        · rfl
        · exact (hj rfl).elim
      · rw [multiTheaterGame_isPPosition_iff_nimSum_mod, nimSumFin_two_apply]
        decide

/-- Unbounded subtraction-game counterpart of `europe_pacific_winning_moves_iff`. -/
theorem europe_pacific_subtraction_winning_moves_iff :
    ∀ r' : Fin 2 → ℕ,
      ((multiTheaterSubtractionGame ![2, 3]).Adj ![7, 6] r' ∧
          (multiTheaterSubtractionGame ![2, 3]).IsPPosition
            multiTheaterSubtractionGame_wellFounded_flip r') ↔
        r' = ![5, 6] ∨ r' = ![7, 5] := by
  intro r'
  constructor
  · rintro ⟨hadj, hP⟩
    rw [multiTheaterSubtractionGame_adj_iff] at hadj
    rw [multiTheaterSubtractionGame_isPPosition_iff_nimSum_mod, nimSumFin_two_apply] at hP
    change r' 0 % 3 ^^^ r' 1 % 4 = 0 at hP
    have hmod : r' 0 % 3 = r' 1 % 4 := by
      have h1 := congrArg (· ^^^ (r' 1 % 4)) hP
      simpa only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.zero_xor] using h1
    obtain ⟨i, hi, hrest⟩ := hadj
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · have hr1 : r' 1 = 6 := by simpa using hrest 1 (by decide)
      change (singleTheaterSubtractionGame 2).Adj 7 (r' 0) at hi
      rw [singleTheaterSubtractionGame_adj_iff] at hi
      obtain ⟨d, hd1, hd2, _, heq⟩ := hi
      have hr0 : r' 0 = 5 := by omega
      refine .inl (funext fun j ↦ ?_)
      fin_cases j
      · exact hr0
      · exact hr1
    · have hr0 : r' 0 = 7 := by simpa using hrest 0 (by decide)
      change (singleTheaterSubtractionGame 3).Adj 6 (r' 1) at hi
      rw [singleTheaterSubtractionGame_adj_iff] at hi
      obtain ⟨d, hd1, hd3, _, heq⟩ := hi
      have hr1 : r' 1 = 5 := by omega
      refine .inr (funext fun j ↦ ?_)
      fin_cases j
      · exact hr0
      · exact hr1
  · rintro (rfl | rfl)
    · refine ⟨multiTheaterSubtractionGame_adj_iff.mpr ⟨0, ?_, fun j hj ↦ ?_⟩, ?_⟩
      · rw [singleTheaterSubtractionGame_adj_iff]
        exact ⟨2, by decide, le_rfl, by decide, rfl⟩
      · fin_cases j
        · exact (hj rfl).elim
        · rfl
      · rw [multiTheaterSubtractionGame_isPPosition_iff_nimSum_mod, nimSumFin_two_apply]
        decide
    · refine ⟨multiTheaterSubtractionGame_adj_iff.mpr ⟨1, ?_, fun j hj ↦ ?_⟩, ?_⟩
      · rw [singleTheaterSubtractionGame_adj_iff]
        exact ⟨1, le_rfl, by decide, by decide, rfl⟩
      · fin_cases j
        · rfl
        · exact (hj rfl).elim
      · rw [multiTheaterSubtractionGame_isPPosition_iff_nimSum_mod, nimSumFin_two_apply]
        decide

/-- **Smaller Winning Step in the Less Escalated Theater.** At rungs `n = (3, 2)` (so
`n₂ = 2 < 3 = n₁`), the two winning moves are escalating Europe by `2` rungs (`7 ↦ 5`, `n₁' = 5`,
equalizing Grundy values at `2 ⊕ 2 = 0`) and escalating the Pacific by `1` rung (`6 ↦ 5`, `n₂' = 3`,
equalizing Grundy values at `1 ⊕ 1 = 0`), with the smaller step (`1 < 2`) occurring in the less
escalated Pacific theater. -/
theorem europe_pacific_winning_steps_comparison :
    let m : Fin 2 → ℕ := ![2, 3]
    let N : Fin 2 → ℕ := ![10, 8]
    let n := twoTheaterState (N := N) 3 2
    let r := twoTheaterState (N := N) 7 6
    let rEur := twoTheaterState (N := N) 5 6
    let rPac := twoTheaterState (N := N) 7 5
    (n 1).1 < (n 0).1 ∧
      (r 1).1 - (rPac 1).1 < (r 0).1 - (rEur 0).1 ∧
      singleTheaterGrundy (m 0) (N 0) (rEur 0) = 2 ∧
      singleTheaterGrundy (m 1) (N 1) (rPac 1) = 1 ∧
      nimSumFin (fun i ↦ singleTheaterGrundy (m i) (N i) (rEur i)) = 0 ∧
      nimSumFin (fun i ↦ singleTheaterGrundy (m i) (N i) (rPac i)) = 0 ∧
      (multiTheaterGame m N).Adj r rEur ∧
      (multiTheaterGame m N).IsPPosition multiTheaterGame_wellFounded_flip rEur ∧
      (multiTheaterGame m N).Adj r rPac ∧
      (multiTheaterGame m N).IsPPosition multiTheaterGame_wellFounded_flip rPac := by
  dsimp only
  have hwin := europe_pacific_winning_moves_iff
  have hEur := (hwin (twoTheaterState (N := ![10, 8]) 5 6)).mpr (.inl rfl)
  have hPac := (hwin (twoTheaterState (N := ![10, 8]) 7 5)).mpr (.inr rfl)
  refine ⟨by decide, by decide, ?_, ?_, ?_, ?_, hEur.1, hEur.2, hPac.1, hPac.2⟩
  · rw [singleTheaterGrundy_eq_mod, twoTheaterState_zero]; decide
  · rw [singleTheaterGrundy_eq_mod, twoTheaterState_one]; decide
  · rw [nimSumFin_singleTheaterGrundy_eq_mod, nimSumFin_two_apply]; decide
  · rw [nimSumFin_singleTheaterGrundy_eq_mod, nimSumFin_two_apply]; decide

end EuropeAndPacific

end Papers.arxiv_2606_29015
