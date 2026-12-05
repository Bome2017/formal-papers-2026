module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alvin Chiu, David Eppstein, Michael T.
   Goodrich, Songyu Liu, "Layer-Respecting Linear Graph Layouts", arXiv:2607.06968,
   https://arxiv.org/abs/2607.06968. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Nat.Factorial.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Layered Dynamic Programming Framework and Timed Combinators

This module develops the shared `Cslib.Algorithms.Lean.TimeM`-instrumented dynamic programming
engine and combinatorial subroutines used by all five drawing styles in Sections 3.1–3.4 and the
Appendix of Chiu, Eppstein, Goodrich, and Liu, *Layer-Respecting Linear Graph Layouts*
(`arXiv:2607.06968`, `main.tex`).

## Cost Model

Every elementary loop iteration and array/table update is explicitly charged in `TimeM ℕ`:
- `dpSolveM` charges each state initialization, each DP transition `(s_{i-1}, s_i)` plus its
  `stepCostM` evaluation, each argmin comparison, and each O(1) backpointer extension.
- `permsM`, `assignmentsM`, and `productListM` charge every element insertion and pair emission.
- `withinCrossCountM` and `betweenCrossCountM` charge `1` tick per edge pair inspected.
- `bucketVertsM`, `bucketEdgesM`, and `writeRanksM` charge `1` tick per vertex, adjacency-list
  entry, and rank-table write.

## Main definitions

- `LayerPath`, `dpSolveM`: generic layered dynamic programming solver with O(1) snoc-backtracking.
- `buildTableM`: sequential layer-indexed `TimeM` table constructor.
- `permsM`, `assignmentsM`, `productListM`: timed enumerators for permutations, finite functions,
  and Cartesian products.
- `withinCrossCountM`, `betweenCrossCountM`: timed edge-pair crossing counters.
- `bucketVertsM`, `bucketEdgesM`, `writeRanksM`: timed layer/edge preprocessing and rank-table
  construction.

## Main results

- `dpSolveM_correct`, `dpSolveM_time_le`: global optimality and `O((C₀ + C₁ + 1) * S^2 * H)`
  runtime bound for `dpSolveM`.
- `permsM_length`, `permsM_mem_iff`, `permsM_time_le`: exact permutation enumeration in time
  `O((k + 1) * k!)`.
- `assignmentsM_length`, `assignmentsM_mem_of_forall`, `assignmentsM_time_le`: exact function
  enumeration in time `O(d^m)`.
- `withinCrossCountM_ret_eq_withinPairCount`, `betweenCrossCountM_ret_eq_betweenPairCount`: exact
  agreement of timed pair counters with `withinPairCount` and `betweenPairCount`.
- `bucketVertsM_spec`, `bucketEdgesM_spec`, `bucketEdgesM_time_le`: exact layer/edge extraction
  in `O(w * n)` time.
-/

public section

namespace Papers.arxiv_2607_06968

open Cslib.Algorithms.Lean
open Cslib.Algorithms.Lean.TimeM

/-! ### Generic layered dynamic programming engine -/

section LayeredDP

/-- A partial state path through layers `0, 1, ..., k` stored as an O(1)-extensible snoc-list. -/
inductive LayerPath {H : ℕ} (State : Fin H → Type) : (k : ℕ) → k < H → Type
  | base (h0 : 0 < H) (s : State ⟨0, h0⟩) : LayerPath State 0 h0
  | snoc {k : ℕ} {hk : k < H} (prev : LayerPath State k hk) (hk1 : k + 1 < H)
      (s : State ⟨k + 1, hk1⟩) : LayerPath State (k + 1) hk1

/-- The state at the final layer `k` of a `LayerPath`. -/
def LayerPath.head {H : ℕ} {State : Fin H → Type} :
    {k : ℕ} → {hk : k < H} → LayerPath State k hk → State ⟨k, hk⟩
  | 0, _, .base _ s => s
  | _ + 1, _, .snoc _ _ s => s

/-- Retrieve the state at any layer `j ≤ k` of a `LayerPath`. -/
def LayerPath.get {H : ℕ} {State : Fin H → Type} :
    {k : ℕ} → {hk : k < H} → LayerPath State k hk → (j : Fin H) → j.val ≤ k → State j
  | 0, h0, .base _ s, j, hj =>
      cast (congrArg State (Fin.ext (by dsimp only; omega))) s
  | k + 1, hk1, .snoc prev _ s, j, hj =>
      if heq : j.val = k + 1 then
        cast (congrArg State (Fin.ext (by dsimp only; omega))) s
      else
        prev.get j (by omega)

/-- Convert a complete path through layer `H - 1` into a full state sequence
`∀ j : Fin H, State j`. -/
def LayerPath.toSeq {H : ℕ} (hH : 0 < H) {State : Fin H → Type}
    (p : LayerPath State (H - 1) (by omega)) (j : Fin H) : State j :=
  p.get j (by omega)

/-- Validity of a `LayerPath`: every state lies in the allowed list `states j`. -/
def LayerPath.Valid {H : ℕ} {State : Fin H → Type}
    (states : ∀ i : Fin H, List (State i)) :
    {k : ℕ} → {hk : k < H} → LayerPath State k hk → Prop
  | 0, _, .base h0 s => s ∈ states ⟨0, h0⟩
  | _ + 1, _, .snoc prev hk1 s => prev.Valid states ∧ s ∈ states ⟨_ + 1, hk1⟩

/-- Total additive cost of a `LayerPath` under `baseCost` and `stepCost`. -/
def LayerPath.cost {H : ℕ} (hH : 0 < H) {State : Fin H → Type}
    (baseCost : State ⟨0, hH⟩ → ℕ)
    (stepCost : ∀ i : Fin (H - 1), State ⟨i.val, by omega⟩ → State ⟨i.val + 1, by omega⟩ → ℕ) :
    {k : ℕ} → {hk : k < H} → LayerPath State k hk → ℕ
  | 0, _, .base _ s => baseCost s
  | k + 1, hk1, .snoc prev _ s =>
      prev.cost hH baseCost stepCost + stepCost ⟨k, by omega⟩ prev.head s

/-- Construct the `LayerPath` prefix of length `k` from a full sequence `seq`. -/
def LayerPath.ofSeq {H : ℕ} {State : Fin H → Type} (seq : ∀ j : Fin H, State j) :
    (k : ℕ) → (hk : k < H) → LayerPath State k hk
  | 0, hk => .base hk (seq ⟨0, hk⟩)
  | k + 1, hk => .snoc (LayerPath.ofSeq seq k (by omega)) hk (seq ⟨k + 1, hk⟩)

theorem LayerPath.ofSeq_head {H : ℕ} {State : Fin H → Type} (seq : ∀ j : Fin H, State j) :
    ∀ (k : ℕ) (hk : k < H), (LayerPath.ofSeq seq k hk).head = seq ⟨k, hk⟩
  | 0, _ => rfl
  | _ + 1, _ => rfl

theorem LayerPath.ofSeq_valid {H : ℕ} {State : Fin H → Type}
    (states : ∀ i : Fin H, List (State i)) (seq : ∀ j : Fin H, State j)
    (hseq : ∀ j, seq j ∈ states j) :
    ∀ (k : ℕ) (hk : k < H), (LayerPath.ofSeq seq k hk).Valid states
  | 0, hk => hseq ⟨0, hk⟩
  | k + 1, hk => ⟨LayerPath.ofSeq_valid states seq hseq k (by omega), hseq ⟨k + 1, hk⟩⟩

private lemma LayerPath.get_head {H : ℕ} {State : Fin H → Type} :
    ∀ {k : ℕ} {hk : k < H} (p : LayerPath State k hk), p.get ⟨k, hk⟩ le_rfl = p.head
  | 0, _, .base _ _ => rfl
  | _ + 1, _, .snoc _ _ _ => by simp [LayerPath.get, LayerPath.head]

private lemma LayerPath.get_snoc_lt {H : ℕ} {State : Fin H → Type}
    {k : ℕ} {hk : k < H} (prev : LayerPath State k hk) (hk1 : k + 1 < H)
    (s : State ⟨k + 1, hk1⟩) (j : Fin H) (hj : j.val ≤ k) :
    (LayerPath.snoc prev hk1 s).get j (by omega) = prev.get j hj := by
  have hne : j.val ≠ k + 1 := by omega
  simp [LayerPath.get, hne]

private lemma LayerPath.valid_get {H : ℕ} {State : Fin H → Type}
    (states : ∀ i : Fin H, List (State i)) :
    ∀ {k : ℕ} {hk : k < H} (p : LayerPath State k hk), p.Valid states →
      ∀ (j : Fin H) (hj : j.val ≤ k), p.get j hj ∈ states j
  | 0, h0, .base _ s, hv, j, hj => by
      have hjeq : j = ⟨0, h0⟩ := Fin.ext (by dsimp only; omega)
      subst hjeq
      exact hv
  | k + 1, hk1, .snoc prev _ s, hv, j, hj => by
      rcases hv with ⟨hvprev, hvs⟩
      by_cases heq : j.val = k + 1
      · have hjeq : j = ⟨k + 1, hk1⟩ := Fin.ext heq
        subst hjeq
        simpa [LayerPath.get] using hvs
      · rw [LayerPath.get_snoc_lt prev hk1 s j (by omega)]
        exact prev.valid_get states hvprev j (by omega)

theorem LayerPath.toSeq_mem {H : ℕ} (hH : 0 < H) {State : Fin H → Type}
    {states : ∀ i : Fin H, List (State i)} {p : LayerPath State (H - 1) (by omega)}
    (hv : p.Valid states) (j : Fin H) : p.toSeq hH j ∈ states j :=
  p.valid_get states hv j (by omega)

private lemma LayerPath.cost_eq_sum {H : ℕ} (hH : 0 < H) {State : Fin H → Type}
    (baseCost : State ⟨0, hH⟩ → ℕ)
    (stepCost : ∀ i : Fin (H - 1), State ⟨i.val, by omega⟩ → State ⟨i.val + 1, by omega⟩ → ℕ) :
    ∀ {k : ℕ} {hk : k < H} (p : LayerPath State k hk),
      p.cost hH baseCost stepCost =
        baseCost (p.get ⟨0, hH⟩ (Nat.zero_le k)) +
        ∑ i : Fin k, stepCost ⟨i.val, by omega⟩
          (p.get ⟨i.val, by omega⟩ (by dsimp only; omega))
          (p.get ⟨i.val + 1, by omega⟩ (by dsimp only; omega))
  | 0, _, .base _ s => by
      simp [LayerPath.cost, LayerPath.get]
  | k + 1, hk1, .snoc prev _ s => by
      simp only [LayerPath.cost, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
      rw [LayerPath.cost_eq_sum hH baseCost stepCost prev]
      have h0 : (LayerPath.snoc prev hk1 s).get ⟨0, hH⟩ (Nat.zero_le (k + 1)) =
          prev.get ⟨0, hH⟩ (Nat.zero_le k) :=
        LayerPath.get_snoc_lt prev hk1 s ⟨0, hH⟩ (Nat.zero_le k)
      have hprev_sum : ∀ i : Fin k,
          stepCost ⟨i.val, by omega⟩
            ((LayerPath.snoc prev hk1 s).get ⟨i.val, by omega⟩ (by dsimp only; omega))
            ((LayerPath.snoc prev hk1 s).get ⟨i.val + 1, by omega⟩ (by dsimp only; omega)) =
          stepCost ⟨i.val, by omega⟩
            (prev.get ⟨i.val, by omega⟩ (by dsimp only; omega))
            (prev.get ⟨i.val + 1, by omega⟩ (by dsimp only; omega)) := by
        intro i
        rw [LayerPath.get_snoc_lt prev hk1 s ⟨i.val, by omega⟩ (by dsimp only; omega),
          LayerPath.get_snoc_lt prev hk1 s ⟨i.val + 1, by omega⟩ (by dsimp only; omega)]
      have hlast1 : (LayerPath.snoc prev hk1 s).get ⟨k, by omega⟩ (by dsimp only; omega) =
          prev.head := by
        rw [LayerPath.get_snoc_lt prev hk1 s ⟨k, by omega⟩ le_rfl, LayerPath.get_head]
      have hlast2 : (LayerPath.snoc prev hk1 s).get ⟨k + 1, hk1⟩ le_rfl = s :=
        LayerPath.get_head (LayerPath.snoc prev hk1 s)
      rw [h0, hlast1, hlast2, Finset.sum_congr rfl (fun i _ ↦ hprev_sum i), add_assoc]

theorem LayerPath.cost_toSeq {H : ℕ} (hH : 0 < H) {State : Fin H → Type}
    (baseCost : State ⟨0, hH⟩ → ℕ)
    (stepCost : ∀ i : Fin (H - 1), State ⟨i.val, by omega⟩ → State ⟨i.val + 1, by omega⟩ → ℕ)
    (p : LayerPath State (H - 1) (by omega)) :
    p.cost hH baseCost stepCost =
      baseCost (p.toSeq hH ⟨0, hH⟩) +
      ∑ i : Fin (H - 1), stepCost i (p.toSeq hH ⟨i.val, by omega⟩)
        (p.toSeq hH ⟨i.val + 1, by omega⟩) :=
  p.cost_eq_sum hH baseCost stepCost

theorem LayerPath.ofSeq_cost {H : ℕ} (hH : 0 < H) {State : Fin H → Type}
    (baseCost : State ⟨0, hH⟩ → ℕ)
    (stepCost : ∀ i : Fin (H - 1), State ⟨i.val, by omega⟩ → State ⟨i.val + 1, by omega⟩ → ℕ)
    (seq : ∀ j : Fin H, State j) :
    (LayerPath.ofSeq seq (H - 1) (by omega)).cost hH baseCost stepCost =
      baseCost (seq ⟨0, hH⟩) +
      ∑ i : Fin (H - 1), stepCost i (seq ⟨i.val, by omega⟩) (seq ⟨i.val + 1, by omega⟩) := by
  have hget : ∀ (k : ℕ) (hk : k < H) (j : Fin H) (hj : j.val ≤ k),
      (LayerPath.ofSeq seq k hk).get j hj = seq j := by
    intro k
    induction k with
    | zero =>
        intro hk j hj
        have hjeq : j = ⟨0, hk⟩ := Fin.ext (by dsimp only; omega)
        subst hjeq
        rfl
    | succ k ih =>
        intro hk j hj
        by_cases heq : j.val = k + 1
        · have hjeq : j = ⟨k + 1, hk⟩ := Fin.ext heq
          subst hjeq
          simp [LayerPath.ofSeq, LayerPath.get]
        · rw [LayerPath.ofSeq, LayerPath.get_snoc_lt _ hk _ j (by omega)]
          exact ih (by omega) j (by omega)
  rw [LayerPath.cost_toSeq]
  unfold LayerPath.toSeq
  rw [hget (H - 1) (by omega) ⟨0, hH⟩ (Nat.zero_le _)]
  congr 1
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  rw [hget (H - 1) (by omega) ⟨i.val, by omega⟩ (by omega),
    hget (H - 1) (by omega) ⟨i.val + 1, by omega⟩ (by omega)]

/-- Initialize the layer-0 DP table in `TimeM ℕ`. -/
def dpInitM {H : ℕ} (hH : 0 < H) {State : Fin H → Type}
    (baseCostM : State ⟨0, hH⟩ → TimeM ℕ ℕ) :
    List (State ⟨0, hH⟩) → TimeM ℕ (List (ℕ × LayerPath State 0 hH))
  | [] => do ✓ (pure [])
  | s :: ss => do
      ✓ (do
        let c ← baseCostM s
        let rest ← dpInitM hH baseCostM ss
        pure ((c, LayerPath.base hH s) :: rest))

private lemma dpInitM_time_le {H : ℕ} (hH : 0 < H) {State : Fin H → Type}
    (baseCostM : State ⟨0, hH⟩ → TimeM ℕ ℕ) {C₀ : ℕ}
    (ss : List (State ⟨0, hH⟩)) (hC₀ : ∀ s ∈ ss, (baseCostM s).time ≤ C₀) :
    (dpInitM hH baseCostM ss).time ≤ 1 + ss.length * (1 + C₀) := by
  induction ss with
  | nil => simp [dpInitM]
  | cons s ss ih =>
      simp only [dpInitM, List.length_cons, time_bind, time_tick, time_pure, add_zero]
      have hs := hC₀ s List.mem_cons_self
      have hih := ih (fun x hx ↦ hC₀ x (List.mem_cons_of_mem s hx))
      nlinarith

private lemma dpInitM_spec {H : ℕ} (hH : 0 < H) {State : Fin H → Type}
    (baseCostM : State ⟨0, hH⟩ → TimeM ℕ ℕ)
    (stepCost : ∀ i : Fin (H - 1), State ⟨i.val, by omega⟩ → State ⟨i.val + 1, by omega⟩ → ℕ)
    (states : ∀ i : Fin H, List (State i)) (ss : List (State ⟨0, hH⟩))
    (hsub : ∀ s ∈ ss, s ∈ states ⟨0, hH⟩) :
    let tbl := (dpInitM hH baseCostM ss).ret
    tbl.length = ss.length ∧
    (∀ entry ∈ tbl, entry.2.Valid states ∧
      entry.1 = entry.2.cost hH (fun s ↦ (baseCostM s).ret) stepCost) ∧
    (∀ s ∈ ss, ∃ entry ∈ tbl, entry.2.head = s ∧ entry.1 = (baseCostM s).ret) := by
  induction ss with
  | nil =>
      refine ⟨rfl, fun _ h ↦ False.elim (List.not_mem_nil h),
        fun _ h ↦ False.elim (List.not_mem_nil h)⟩
  | cons s ss ih =>
      simp only [dpInitM, ret_bind, ret_pure]
      obtain ⟨hlen, hval, hcov⟩ := ih (fun x hx ↦ hsub x (List.mem_cons_of_mem s hx))
      refine ⟨by simp [hlen], ?_, ?_⟩
      · intro entry hentry
        rcases List.mem_cons.mp hentry with rfl | hentry'
        · exact ⟨hsub s List.mem_cons_self, rfl⟩
        · exact hval entry hentry'
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ⟨((baseCostM x).ret, LayerPath.base hH x), List.mem_cons_self, rfl, rfl⟩
        · obtain ⟨entry, hm, hh, hc⟩ := hcov x hx'
          exact ⟨entry, List.mem_cons_of_mem _ hm, hh, hc⟩

/-- Scan the previous layer's DP table to find the minimum-cost predecessor for state `s`. -/
def bestPredAuxM {H : ℕ} {State : Fin H → Type} {k : ℕ} {hk : k < H} (hk1 : k + 1 < H)
    (stepCostM : State ⟨k, hk⟩ → State ⟨k + 1, hk1⟩ → TimeM ℕ ℕ)
    (s : State ⟨k + 1, hk1⟩) :
    List (ℕ × LayerPath State k hk) → (ℕ × LayerPath State (k + 1) hk1) →
      TimeM ℕ (ℕ × LayerPath State (k + 1) hk1)
  | [], best => do ✓ (pure best)
  | (cPrev, pPrev) :: rest, best => do
      ✓ (do
        let sc ← stepCostM pPrev.head s
        let cand := cPrev + sc
        let best' := if cand < best.1 then (cand, LayerPath.snoc pPrev hk1 s) else best
        bestPredAuxM hk1 stepCostM s rest best')

private lemma bestPredAuxM_time_le {H : ℕ} {State : Fin H → Type} {k : ℕ} {hk : k < H}
    (hk1 : k + 1 < H) (stepCostM : State ⟨k, hk⟩ → State ⟨k + 1, hk1⟩ → TimeM ℕ ℕ)
    (s : State ⟨k + 1, hk1⟩) {C₁ : ℕ}
    (rest : List (ℕ × LayerPath State k hk))
    (hC₁ : ∀ e ∈ rest, (stepCostM e.2.head s).time ≤ C₁)
    (best : ℕ × LayerPath State (k + 1) hk1) :
    (bestPredAuxM hk1 stepCostM s rest best).time ≤ 1 + rest.length * (1 + C₁) := by
  induction rest generalizing best with
  | nil => simp [bestPredAuxM]
  | cons e rest ih =>
      rcases e with ⟨cPrev, pPrev⟩
      simp only [bestPredAuxM, List.length_cons, time_bind, time_tick]
      have hs := hC₁ (cPrev, pPrev) List.mem_cons_self
      have hih := ih (fun x hx ↦ hC₁ x (List.mem_cons_of_mem _ hx))
        (if cPrev + (stepCostM pPrev.head s).ret < best.1 then
          (cPrev + (stepCostM pPrev.head s).ret, LayerPath.snoc pPrev hk1 s) else best)
      nlinarith

private lemma bestPredAuxM_spec {H : ℕ} (hH : 0 < H) {State : Fin H → Type}
    {k : ℕ} {hk : k < H} (hk1 : k + 1 < H)
    (baseCost : State ⟨0, hH⟩ → ℕ)
    (stepCostM : ∀ i : Fin (H - 1),
      State ⟨i.val, by omega⟩ → State ⟨i.val + 1, by omega⟩ → TimeM ℕ ℕ)
    (states : ∀ i : Fin H, List (State i))
    (s : State ⟨k + 1, hk1⟩) (hs : s ∈ states ⟨k + 1, hk1⟩)
    (rest : List (ℕ × LayerPath State k hk))
    (hrest : ∀ e ∈ rest, e.2.Valid states ∧
      e.1 = e.2.cost hH baseCost (fun i a b ↦ (stepCostM i a b).ret))
    (best : ℕ × LayerPath State (k + 1) hk1)
    (hbest_head : best.2.head = s)
    (hbest_valid : best.2.Valid states)
    (hbest_cost : best.1 = best.2.cost hH baseCost (fun i a b ↦ (stepCostM i a b).ret)) :
    let res := (bestPredAuxM hk1 (stepCostM ⟨k, by omega⟩) s rest best).ret
    res.2.head = s ∧
    res.2.Valid states ∧
    res.1 = res.2.cost hH baseCost (fun i a b ↦ (stepCostM i a b).ret) ∧
    res.1 ≤ best.1 ∧
    (∀ e ∈ rest, res.1 ≤ e.1 + (stepCostM ⟨k, by omega⟩ e.2.head s).ret) := by
  induction rest generalizing best with
  | nil =>
      refine ⟨hbest_head, hbest_valid, hbest_cost, le_rfl,
        fun _ h ↦ False.elim (List.not_mem_nil h)⟩
  | cons e rest ih =>
      rcases e with ⟨cPrev, pPrev⟩
      simp only [bestPredAuxM, ret_bind]
      obtain ⟨hp_val, hp_cost⟩ := hrest (cPrev, pPrev) List.mem_cons_self
      let cand := cPrev + (stepCostM ⟨k, by omega⟩ pPrev.head s).ret
      let best' := if cand < best.1 then (cand, LayerPath.snoc pPrev hk1 s) else best
      have hb'_head : best'.2.head = s := by
        dsimp only [best']
        split_ifs <;> [rfl; exact hbest_head]
      have hb'_val : best'.2.Valid states := by
        dsimp only [best']
        split_ifs
        · exact ⟨hp_val, hs⟩
        · exact hbest_valid
      have hb'_cost : best'.1 = best'.2.cost hH baseCost (fun i a b ↦ (stepCostM i a b).ret) := by
        dsimp only [best']
        split_ifs
        · dsimp only at hp_cost; simp [cand, LayerPath.cost, hp_cost]
        · exact hbest_cost
      have hb'_le_best : best'.1 ≤ best.1 := by
        dsimp only [best']
        split_ifs with hlt <;> omega
      have hb'_le_cand : best'.1 ≤ cand := by
        dsimp only [best']
        split_ifs with hlt <;> omega
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih (fun x hx ↦ hrest x (List.mem_cons_of_mem _ hx))
        best' hb'_head hb'_val hb'_cost
      refine ⟨h1, h2, h3, h4.trans hb'_le_best, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact h4.trans hb'_le_cand
      · exact h5 x hx'

/-- Compute the optimal predecessor in `prevTable` for a single state `s` at layer `k + 1`. -/
def bestPredM {H : ℕ} {State : Fin H → Type} {k : ℕ} {hk : k < H} (hk1 : k + 1 < H)
    (stepCostM : State ⟨k, hk⟩ → State ⟨k + 1, hk1⟩ → TimeM ℕ ℕ)
    (prevTable : List (ℕ × LayerPath State k hk)) (hprev : prevTable ≠ [])
    (s : State ⟨k + 1, hk1⟩) : TimeM ℕ (ℕ × LayerPath State (k + 1) hk1) :=
  match prevTable, hprev with
  | (c₀, p₀) :: rest, _ => do
      ✓ (do
        let sc₀ ← stepCostM p₀.head s
        bestPredAuxM hk1 stepCostM s rest (c₀ + sc₀, LayerPath.snoc p₀ hk1 s))

private lemma bestPredM_time_le {H : ℕ} {State : Fin H → Type} {k : ℕ} {hk : k < H}
    (hk1 : k + 1 < H) (stepCostM : State ⟨k, hk⟩ → State ⟨k + 1, hk1⟩ → TimeM ℕ ℕ)
    (s : State ⟨k + 1, hk1⟩) {C₁ : ℕ}
    (prevTable : List (ℕ × LayerPath State k hk)) (hprev : prevTable ≠ [])
    (hC₁ : ∀ e ∈ prevTable, (stepCostM e.2.head s).time ≤ C₁) :
    (bestPredM hk1 stepCostM prevTable hprev s).time ≤ 1 + prevTable.length * (1 + C₁) := by
  cases prevTable with
  | nil => exact False.elim (hprev rfl)
  | cons e rest =>
      rcases e with ⟨c₀, p₀⟩
      simp only [bestPredM, List.length_cons, time_bind, time_tick]
      have h0 := hC₁ (c₀, p₀) List.mem_cons_self
      have haux := bestPredAuxM_time_le hk1 stepCostM s rest
        (fun x hx ↦ hC₁ x (List.mem_cons_of_mem _ hx))
        (c₀ + (stepCostM p₀.head s).ret, LayerPath.snoc p₀ hk1 s)
      nlinarith

private lemma bestPredM_spec {H : ℕ} (hH : 0 < H) {State : Fin H → Type}
    {k : ℕ} {hk : k < H} (hk1 : k + 1 < H)
    (baseCost : State ⟨0, hH⟩ → ℕ)
    (stepCostM : ∀ i : Fin (H - 1),
      State ⟨i.val, by omega⟩ → State ⟨i.val + 1, by omega⟩ → TimeM ℕ ℕ)
    (states : ∀ i : Fin H, List (State i))
    (prevTable : List (ℕ × LayerPath State k hk)) (hprev : prevTable ≠ [])
    (hprev_inv : ∀ e ∈ prevTable, e.2.Valid states ∧
      e.1 = e.2.cost hH baseCost (fun i a b ↦ (stepCostM i a b).ret))
    (s : State ⟨k + 1, hk1⟩) (hs : s ∈ states ⟨k + 1, hk1⟩) :
    let res := (bestPredM hk1 (stepCostM ⟨k, by omega⟩) prevTable hprev s).ret
    res.2.head = s ∧
    res.2.Valid states ∧
    res.1 = res.2.cost hH baseCost (fun i a b ↦ (stepCostM i a b).ret) ∧
    (∀ e ∈ prevTable, res.1 ≤ e.1 + (stepCostM ⟨k, by omega⟩ e.2.head s).ret) := by
  cases prevTable with
  | nil => exact False.elim (hprev rfl)
  | cons e rest =>
      rcases e with ⟨c₀, p₀⟩
      simp only [bestPredM, ret_bind]
      obtain ⟨h0_val, h0_cost⟩ := hprev_inv (c₀, p₀) List.mem_cons_self
      let best₀ : ℕ × LayerPath State (k + 1) hk1 :=
        (c₀ + (stepCostM ⟨k, by omega⟩ p₀.head s).ret, LayerPath.snoc p₀ hk1 s)
      obtain ⟨h1, h2, h3, h4, h5⟩ := bestPredAuxM_spec hH hk1 baseCost stepCostM states s hs rest
        (fun x hx ↦ hprev_inv x (List.mem_cons_of_mem _ hx)) best₀ rfl ⟨h0_val, hs⟩
        (by dsimp only at h0_cost; simp [best₀, LayerPath.cost, h0_cost])
      refine ⟨h1, h2, h3, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact h4
      · exact h5 x hx'

/-- Advance the DP table from layer `k` to layer `k + 1`. -/
def dpStepM {H : ℕ} {State : Fin H → Type} {k : ℕ} {hk : k < H} (hk1 : k + 1 < H)
    (stepCostM : State ⟨k, hk⟩ → State ⟨k + 1, hk1⟩ → TimeM ℕ ℕ)
    (prevTable : List (ℕ × LayerPath State k hk)) (hprev : prevTable ≠ []) :
    List (State ⟨k + 1, hk1⟩) → TimeM ℕ (List (ℕ × LayerPath State (k + 1) hk1))
  | [] => do ✓ (pure [])
  | s :: ss => do
      ✓ (do
        let entry ← bestPredM hk1 stepCostM prevTable hprev s
        let rest ← dpStepM hk1 stepCostM prevTable hprev ss
        pure (entry :: rest))

private lemma dpStepM_time_le {H : ℕ} {State : Fin H → Type} {k : ℕ} {hk : k < H}
    (hk1 : k + 1 < H) (stepCostM : State ⟨k, hk⟩ → State ⟨k + 1, hk1⟩ → TimeM ℕ ℕ)
    {C₁ : ℕ} (prevTable : List (ℕ × LayerPath State k hk)) (hprev : prevTable ≠ [])
    (currStates : List (State ⟨k + 1, hk1⟩))
    (hC₁ : ∀ e ∈ prevTable, ∀ s ∈ currStates, (stepCostM e.2.head s).time ≤ C₁) :
    (dpStepM hk1 stepCostM prevTable hprev currStates).time ≤
      1 + currStates.length * (2 + prevTable.length * (1 + C₁)) := by
  induction currStates with
  | nil => simp [dpStepM]
  | cons s ss ih =>
      simp only [dpStepM, List.length_cons, time_bind, time_tick, time_pure, add_zero]
      have hbp := bestPredM_time_le hk1 stepCostM s prevTable hprev
        (fun e he ↦ hC₁ e he s List.mem_cons_self)
      have hih := ih (fun e he x hx ↦ hC₁ e he x (List.mem_cons_of_mem s hx))
      nlinarith

private lemma dpStepM_spec {H : ℕ} (hH : 0 < H) {State : Fin H → Type}
    {k : ℕ} {hk : k < H} (hk1 : k + 1 < H)
    (baseCost : State ⟨0, hH⟩ → ℕ)
    (stepCostM : ∀ i : Fin (H - 1),
      State ⟨i.val, by omega⟩ → State ⟨i.val + 1, by omega⟩ → TimeM ℕ ℕ)
    (states : ∀ i : Fin H, List (State i))
    (prevTable : List (ℕ × LayerPath State k hk)) (hprev : prevTable ≠ [])
    (hprev_inv : ∀ e ∈ prevTable, e.2.Valid states ∧
      e.1 = e.2.cost hH baseCost (fun i a b ↦ (stepCostM i a b).ret))
    (currStates : List (State ⟨k + 1, hk1⟩))
    (hsub : ∀ s ∈ currStates, s ∈ states ⟨k + 1, hk1⟩) :
    let tbl := (dpStepM hk1 (stepCostM ⟨k, by omega⟩) prevTable hprev currStates).ret
    tbl.length = currStates.length ∧
    (∀ entry ∈ tbl, entry.2.Valid states ∧
      entry.1 = entry.2.cost hH baseCost (fun i a b ↦ (stepCostM i a b).ret)) ∧
    (∀ s ∈ currStates, ∃ entry ∈ tbl, entry.2.head = s ∧
      ∀ e ∈ prevTable, entry.1 ≤ e.1 + (stepCostM ⟨k, by omega⟩ e.2.head s).ret) := by
  induction currStates with
  | nil =>
      refine ⟨rfl, fun _ h ↦ False.elim (List.not_mem_nil h),
        fun _ h ↦ False.elim (List.not_mem_nil h)⟩
  | cons s ss ih =>
      simp only [dpStepM, ret_bind, ret_pure]
      obtain ⟨hhead, hval, hcost, hmin⟩ := bestPredM_spec hH hk1 baseCost stepCostM states
        prevTable hprev hprev_inv s (hsub s List.mem_cons_self)
      obtain ⟨hlen, hval_rest, hcov_rest⟩ := ih (fun x hx ↦ hsub x (List.mem_cons_of_mem s hx))
      refine ⟨by simp [hlen], ?_, ?_⟩
      · intro entry hentry
        rcases List.mem_cons.mp hentry with rfl | hentry'
        · exact ⟨hval, hcost⟩
        · exact hval_rest entry hentry'
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ⟨_, List.mem_cons_self, hhead, hmin⟩
        · obtain ⟨entry, hm, hh, hle⟩ := hcov_rest x hx'
          exact ⟨entry, List.mem_cons_of_mem _ hm, hh, hle⟩

private lemma dpInitM_length {H : ℕ} (hH : 0 < H) {State : Fin H → Type}
    (baseCostM : State ⟨0, hH⟩ → TimeM ℕ ℕ) (ss : List (State ⟨0, hH⟩)) :
    (dpInitM hH baseCostM ss).ret.length = ss.length := by
  induction ss with
  | nil => rfl
  | cons s ss ih => simp [dpInitM, ih]

private lemma dpStepM_length {H : ℕ} {State : Fin H → Type} {k : ℕ} {hk : k < H}
    (hk1 : k + 1 < H) (stepCostM : State ⟨k, hk⟩ → State ⟨k + 1, hk1⟩ → TimeM ℕ ℕ)
    (prevTable : List (ℕ × LayerPath State k hk)) (hprev : prevTable ≠ [])
    (currStates : List (State ⟨k + 1, hk1⟩)) :
    (dpStepM hk1 stepCostM prevTable hprev currStates).ret.length = currStates.length := by
  induction currStates with
  | nil => rfl
  | cons s ss ih => simp [dpStepM, ih]

/-- Run the layered DP from layer `0` up to layer `k` (`k < H`). -/
def dpRunM {H : ℕ} (hH : 0 < H) {State : Fin H → Type}
    (states : ∀ i : Fin H, List (State i))
    (hne : ∀ i : Fin H, states i ≠ [])
    (baseCostM : State ⟨0, hH⟩ → TimeM ℕ ℕ)
    (stepCostM : ∀ i : Fin (H - 1),
      State ⟨i.val, by omega⟩ → State ⟨i.val + 1, by omega⟩ → TimeM ℕ ℕ) :
    (k : ℕ) → (hk : k < H) → TimeM ℕ {tbl : List (ℕ × LayerPath State k hk) // tbl ≠ []}
  | 0, hk =>
      let m := dpInitM hH baseCostM (states ⟨0, hk⟩)
      ⟨⟨m.ret, fun hnil ↦ by
        have hlen := dpInitM_length hH baseCostM (states ⟨0, hk⟩)
        rw [hnil, List.length_nil] at hlen
        exact hne ⟨0, hk⟩ (List.eq_nil_of_length_eq_zero hlen.symm)⟩, m.time⟩
  | k + 1, hk1 => do
      let prev ← dpRunM hH states hne baseCostM stepCostM k (by omega)
      let m := dpStepM hk1 (stepCostM ⟨k, by omega⟩) prev.1 prev.2 (states ⟨k + 1, hk1⟩)
      ⟨⟨m.ret, fun hnil ↦ by
        have hlen := dpStepM_length hk1 (stepCostM ⟨k, by omega⟩) prev.1 prev.2
          (states ⟨k + 1, hk1⟩)
        rw [hnil, List.length_nil] at hlen
        exact hne ⟨k + 1, hk1⟩ (List.eq_nil_of_length_eq_zero hlen.symm)⟩, m.time⟩

private lemma dpRunM_spec {H : ℕ} (hH : 0 < H) {State : Fin H → Type}
    (states : ∀ i : Fin H, List (State i))
    (hne : ∀ i : Fin H, states i ≠ [])
    (baseCostM : State ⟨0, hH⟩ → TimeM ℕ ℕ)
    (stepCostM : ∀ i : Fin (H - 1),
      State ⟨i.val, by omega⟩ → State ⟨i.val + 1, by omega⟩ → TimeM ℕ ℕ) :
    ∀ (k : ℕ) (hk : k < H),
      let tbl := (dpRunM hH states hne baseCostM stepCostM k hk).ret.1
      tbl.length = (states ⟨k, hk⟩).length ∧
      (∀ entry ∈ tbl, entry.2.Valid states ∧
        entry.1 = entry.2.cost hH (fun s ↦ (baseCostM s).ret) (fun i a b ↦ (stepCostM i a b).ret)) ∧
      (∀ q : LayerPath State k hk, q.Valid states →
        ∃ entry ∈ tbl, entry.2.head = q.head ∧
          entry.1 ≤ q.cost hH (fun s ↦ (baseCostM s).ret) (fun i a b ↦ (stepCostM i a b).ret))
  | 0, hk => by
      simp only [dpRunM]
      obtain ⟨hlen, hval, hcov⟩ := dpInitM_spec hH baseCostM (fun i a b ↦ (stepCostM i a b).ret)
        states (states ⟨0, hk⟩) (fun _ h ↦ h)
      refine ⟨hlen, hval, ?_⟩
      intro q hq
      cases q with
      | base _ s =>
          obtain ⟨entry, hm, hh, hc⟩ := hcov s hq
          exact ⟨entry, hm, hh, le_of_eq hc⟩
  | k + 1, hk1 => by
      simp only [dpRunM, ret_bind]
      obtain ⟨_, hprev_val, hprev_opt⟩ := dpRunM_spec hH states hne baseCostM stepCostM k (by omega)
      set prev := (dpRunM hH states hne baseCostM stepCostM k (by omega)).ret
      obtain ⟨hlen, hval, hcov⟩ := dpStepM_spec hH hk1 (fun s ↦ (baseCostM s).ret)
        stepCostM states prev.1 prev.2 hprev_val (states ⟨k + 1, hk1⟩) (fun _ h ↦ h)
      refine ⟨hlen, hval, ?_⟩
      intro q hq
      cases q with
      | snoc qPrev _ s =>
          obtain ⟨hqPrev, hs⟩ := hq
          obtain ⟨ePrev, hePrev_mem, hePrev_head, hePrev_le⟩ := hprev_opt qPrev hqPrev
          obtain ⟨entry, hm, hh, hmin⟩ := hcov s hs
          refine ⟨entry, hm, hh, ?_⟩
          have hstep := hmin ePrev hePrev_mem
          rw [hePrev_head] at hstep
          simp only [LayerPath.cost]
          omega

private lemma dpRunM_time_le {H : ℕ} (hH : 0 < H) {State : Fin H → Type}
    (states : ∀ i : Fin H, List (State i))
    (hne : ∀ i : Fin H, states i ≠ [])
    (baseCostM : State ⟨0, hH⟩ → TimeM ℕ ℕ)
    (stepCostM : ∀ i : Fin (H - 1),
      State ⟨i.val, by omega⟩ → State ⟨i.val + 1, by omega⟩ → TimeM ℕ ℕ)
    {S C₀ C₁ : ℕ} (hS1 : 1 ≤ S) (hS : ∀ i, (states i).length ≤ S)
    (hC₀ : ∀ s ∈ states ⟨0, hH⟩, (baseCostM s).time ≤ C₀)
    (hC₁ : ∀ (i : Fin (H - 1)) (a : State ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le H 1)⟩),
      a ∈ states ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le H 1)⟩ →
      ∀ (b : State ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩),
        b ∈ states ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ →
        (stepCostM i a b).time ≤ C₁) :
    ∀ (k : ℕ) (hk : k < H),
      (dpRunM hH states hne baseCostM stepCostM k hk).time ≤
        (1 + S * (1 + C₀)) + k * (1 + S * (2 + S * (1 + C₁)))
  | 0, hk => by
      simp only [dpRunM, zero_mul, add_zero]
      have h0 := dpInitM_time_le hH baseCostM (states ⟨0, hk⟩) hC₀
      have hlen := hS ⟨0, hk⟩
      nlinarith
  | k + 1, hk1 => by
      simp only [dpRunM, time_bind]
      have hih := dpRunM_time_le hH states hne baseCostM stepCostM hS1 hS hC₀ hC₁ k (by omega)
      set prev := (dpRunM hH states hne baseCostM stepCostM k (by omega)).ret
      have hprev_spec := dpRunM_spec hH states hne baseCostM stepCostM k (by omega)
      have hprev_len : prev.1.length ≤ S := by
        rw [hprev_spec.1]
        exact hS ⟨k, by omega⟩
      have hcurr_len : (states ⟨k + 1, hk1⟩).length ≤ S := hS ⟨k + 1, hk1⟩
      have hstep := dpStepM_time_le hk1 (stepCostM ⟨k, by omega⟩) prev.1 prev.2
        (states ⟨k + 1, hk1⟩) (fun e he s hs ↦ by
          have hv : e.2.Valid states := (hprev_spec.2.1 e he).1
          have hhead : e.2.head ∈ states ⟨k, _⟩ := by
            rw [← LayerPath.get_head e.2]
            exact e.2.valid_get states hv ⟨k, by omega⟩ le_rfl
          exact hC₁ ⟨k, by omega⟩ e.2.head hhead s hs)
      have hstep' : (dpStepM hk1 (stepCostM ⟨k, by omega⟩) prev.1 prev.2
          (states ⟨k + 1, hk1⟩)).time ≤ 1 + S * (2 + S * (1 + C₁)) := by
        have h1 : prev.1.length * (1 + C₁) ≤ S * (1 + C₁) := Nat.mul_le_mul_right _ hprev_len
        have h2 : (states ⟨k + 1, hk1⟩).length * (2 + prev.1.length * (1 + C₁)) ≤
            S * (2 + S * (1 + C₁)) :=
          Nat.mul_le_mul hcurr_len (by omega)
        omega
      have hmul : (k + 1) * (1 + S * (2 + S * (1 + C₁))) =
          k * (1 + S * (2 + S * (1 + C₁))) + (1 + S * (2 + S * (1 + C₁))) := by ring
      omega

/-- Extract a minimum-cost entry from a nonempty list in `TimeM ℕ`. -/
def minEntryAuxM {α : Type*} : List (ℕ × α) → (ℕ × α) → TimeM ℕ (ℕ × α)
  | [], best => do ✓ (pure best)
  | e :: rest, best => do
      ✓ (minEntryAuxM rest (if e.1 < best.1 then e else best))

/-- Find the minimum-cost entry of a nonempty list of `(cost, payload)` pairs. -/
def minEntryM {α : Type*} (xs : List (ℕ × α)) (hxs : xs ≠ []) : TimeM ℕ (ℕ × α) :=
  match xs, hxs with
  | e :: rest, _ => do ✓ (minEntryAuxM rest e)

private lemma minEntryAuxM_time {α : Type*} (xs : List (ℕ × α)) (best : ℕ × α) :
    (minEntryAuxM xs best).time = xs.length + 1 := by
  induction xs generalizing best with
  | nil => simp [minEntryAuxM]
  | cons e rest ih =>
      simp only [minEntryAuxM, List.length_cons, time_bind, time_tick, ih]
      omega

private lemma minEntryAuxM_spec {α : Type*} (xs : List (ℕ × α)) (best : ℕ × α) :
    let res := (minEntryAuxM xs best).ret
    (res = best ∨ res ∈ xs) ∧ res.1 ≤ best.1 ∧ ∀ e ∈ xs, res.1 ≤ e.1 := by
  induction xs generalizing best with
  | nil =>
      exact ⟨Or.inl rfl, le_rfl, fun _ h ↦ False.elim (List.not_mem_nil h)⟩
  | cons e rest ih =>
      simp only [minEntryAuxM, ret_bind]
      let best' := if e.1 < best.1 then e else best
      have hb'1 : best' = best ∨ best' = e := by
        dsimp only [best']; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
      have hb'2 : best'.1 ≤ best.1 := by dsimp only [best']; split_ifs <;> omega
      have hb'3 : best'.1 ≤ e.1 := by dsimp only [best']; split_ifs <;> omega
      obtain ⟨hmem, hle1, hle2⟩ := ih best'
      refine ⟨?_, hle1.trans hb'2, ?_⟩
      · rcases hmem with heq | hm
        · rw [heq]
          rcases hb'1 with h | h
          · exact Or.inl h
          · exact Or.inr (h ▸ List.mem_cons_self)
        · exact Or.inr (List.mem_cons_of_mem e hm)
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hle1.trans hb'3
        · exact hle2 x hx'

private lemma minEntryM_time {α : Type*} (xs : List (ℕ × α)) (hxs : xs ≠ []) :
    (minEntryM xs hxs).time = xs.length + 1 := by
  cases xs with
  | nil => exact False.elim (hxs rfl)
  | cons e rest =>
      simp only [minEntryM, List.length_cons, time_bind, time_tick, minEntryAuxM_time]
      omega

private lemma minEntryM_spec {α : Type*} (xs : List (ℕ × α)) (hxs : xs ≠ []) :
    let res := (minEntryM xs hxs).ret
    res ∈ xs ∧ ∀ e ∈ xs, res.1 ≤ e.1 := by
  cases xs with
  | nil => exact False.elim (hxs rfl)
  | cons e rest =>
      simp only [minEntryM, ret_bind]
      obtain ⟨hmem, hle1, hle2⟩ := minEntryAuxM_spec rest e
      refine ⟨?_, ?_⟩
      · rcases hmem with heq | hm
        · rw [heq]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem e hm
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hle1
        · exact hle2 x hx'

/-- Generic layered dynamic programming solver: returns `(bestCost, bestSeq)` minimizing
`baseCost (seq 0) + ∑ i, stepCost i (seq i) (seq (i + 1))` over all valid state sequences. -/
def dpSolveM {H : ℕ} (hH : 0 < H) {State : Fin H → Type}
    (states : ∀ i : Fin H, List (State i))
    (hne : ∀ i : Fin H, states i ≠ [])
    (baseCostM : State ⟨0, hH⟩ → TimeM ℕ ℕ)
    (stepCostM : ∀ i : Fin (H - 1),
      State ⟨i.val, by omega⟩ → State ⟨i.val + 1, by omega⟩ → TimeM ℕ ℕ) :
    TimeM ℕ (ℕ × (∀ i : Fin H, State i)) := do
  let finalTbl ← dpRunM hH states hne baseCostM stepCostM (H - 1) (by omega)
  let best ← minEntryM finalTbl.1 finalTbl.2
  pure (best.1, best.2.toSeq hH)

/-- Global optimality and validity of `dpSolveM`. -/
theorem dpSolveM_correct {H : ℕ} (hH : 0 < H) {State : Fin H → Type}
    (states : ∀ i : Fin H, List (State i))
    (hne : ∀ i : Fin H, states i ≠ [])
    (baseCostM : State ⟨0, hH⟩ → TimeM ℕ ℕ)
    (stepCostM : ∀ i : Fin (H - 1),
      State ⟨i.val, by omega⟩ → State ⟨i.val + 1, by omega⟩ → TimeM ℕ ℕ) :
    let res := (dpSolveM hH states hne baseCostM stepCostM).ret
    (∀ i : Fin H, res.2 i ∈ states i) ∧
    res.1 = (baseCostM (res.2 ⟨0, hH⟩)).ret +
      ∑ i : Fin (H - 1), (stepCostM i (res.2 ⟨i.val, by omega⟩) (res.2 ⟨i.val + 1, by omega⟩)).ret ∧
    ∀ seq : (∀ i : Fin H, State i), (∀ i, seq i ∈ states i) →
      res.1 ≤ (baseCostM (seq ⟨0, hH⟩)).ret +
        ∑ i : Fin (H - 1),
          (stepCostM i (seq ⟨i.val, by omega⟩) (seq ⟨i.val + 1, by omega⟩)).ret := by
  simp only [dpSolveM, ret_bind, ret_pure]
  set finalTbl := (dpRunM hH states hne baseCostM stepCostM (H - 1) (by omega)).ret
  obtain ⟨_, hval, hopt⟩ := dpRunM_spec hH states hne baseCostM stepCostM (H - 1) (by omega)
  obtain ⟨hbest_mem, hbest_min⟩ := minEntryM_spec finalTbl.1 finalTbl.2
  obtain ⟨hbest_val, hbest_cost⟩ := hval _ hbest_mem
  refine ⟨fun j ↦ LayerPath.toSeq_mem hH hbest_val j, ?_, ?_⟩
  · rw [hbest_cost, LayerPath.cost_toSeq]
  · intro seq hseq
    let q := LayerPath.ofSeq seq (H - 1) (by omega)
    have hq_val : q.Valid states := LayerPath.ofSeq_valid states seq hseq (H - 1) (by omega)
    obtain ⟨entry, hentry_mem, _, hentry_le⟩ := hopt q hq_val
    have hle1 := hbest_min entry hentry_mem
    have hq_cost := LayerPath.ofSeq_cost hH (fun s ↦ (baseCostM s).ret)
      (fun i a b ↦ (stepCostM i a b).ret) seq
    dsimp only [q] at hentry_le
    omega

/-- Explicit `O((C₀ + C₁ + 1) * S^2 * H)` runtime bound for `dpSolveM`. -/
theorem dpSolveM_time_le {H : ℕ} (hH : 0 < H) {State : Fin H → Type}
    (states : ∀ i : Fin H, List (State i))
    (hne : ∀ i : Fin H, states i ≠ [])
    (baseCostM : State ⟨0, hH⟩ → TimeM ℕ ℕ)
    (stepCostM : ∀ i : Fin (H - 1),
      State ⟨i.val, by omega⟩ → State ⟨i.val + 1, by omega⟩ → TimeM ℕ ℕ)
    {S C₀ C₁ : ℕ} (hS1 : 1 ≤ S) (hS : ∀ i, (states i).length ≤ S)
    (hC₀ : ∀ s ∈ states ⟨0, hH⟩, (baseCostM s).time ≤ C₀)
    (hC₁ : ∀ (i : Fin (H - 1)) (a : State ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le H 1)⟩),
      a ∈ states ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le H 1)⟩ →
      ∀ (b : State ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩),
        b ∈ states ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ →
        (stepCostM i a b).time ≤ C₁) :
    (dpSolveM hH states hne baseCostM stepCostM).time ≤ (C₀ + C₁ + 10) * S ^ 2 * H := by
  simp only [dpSolveM, time_bind, time_pure, add_zero]
  have hrun := dpRunM_time_le hH states hne baseCostM stepCostM hS1 hS hC₀ hC₁ (H - 1) (by omega)
  set finalTbl := (dpRunM hH states hne baseCostM stepCostM (H - 1) (by omega)).ret
  have hmin_t : (minEntryM finalTbl.1 finalTbl.2).time ≤ S + 1 := by
    rw [minEntryM_time, (dpRunM_spec hH states hne baseCostM stepCostM (H - 1) (by omega)).1]
    have := hS ⟨H - 1, by omega⟩
    omega
  have hS_le_sq : S ≤ S ^ 2 := by nlinarith
  have h1_le_sq : 1 ≤ S ^ 2 := by nlinarith
  have hbase : 1 + S * (1 + C₀) + (S + 1) ≤ (C₀ + 4) * S ^ 2 := by nlinarith
  have hstep : 1 + S * (2 + S * (1 + C₁)) ≤ (C₁ + 4) * S ^ 2 := by nlinarith
  have hstep_mul : (H - 1) * (1 + S * (2 + S * (1 + C₁))) ≤ (H - 1) * ((C₁ + 4) * S ^ 2) :=
    Nat.mul_le_mul_left _ hstep
  have hH_split : H = 1 + (H - 1) := by omega
  have hbase_le : (C₀ + 4) * S ^ 2 ≤ (C₀ + C₁ + 10) * S ^ 2 * 1 := by nlinarith
  have hstep_le : (H - 1) * ((C₁ + 4) * S ^ 2) ≤ (C₀ + C₁ + 10) * S ^ 2 * (H - 1) := by
    rw [mul_comm ((C₀ + C₁ + 10) * S ^ 2) (H - 1)]
    exact Nat.mul_le_mul_left (H - 1) (by nlinarith)
  calc (dpRunM hH states hne baseCostM stepCostM (H - 1) (by omega)).time +
        (minEntryM finalTbl.1 finalTbl.2).time
      ≤ (1 + S * (1 + C₀) + (S + 1)) + (H - 1) * (1 + S * (2 + S * (1 + C₁))) := by omega
    _ ≤ (C₀ + 4) * S ^ 2 + (H - 1) * ((C₁ + 4) * S ^ 2) := by omega
    _ ≤ (C₀ + C₁ + 10) * S ^ 2 * 1 + (C₀ + C₁ + 10) * S ^ 2 * (H - 1) := by omega
    _ = (C₀ + C₁ + 10) * S ^ 2 * H := by rw [← mul_add, ← hH_split]

end LayeredDP

/-! ### Timed table builder and combinatorial enumerators -/

section Combinators

/-- Helper building a dependent table over layers `0 .. k - 1` sequentially in `TimeM ℕ`. -/
def buildTableAuxM {H : ℕ} {α : Fin H → Type} (f : ∀ i : Fin H, TimeM ℕ (α i)) :
    (k : ℕ) → k ≤ H → TimeM ℕ (∀ i : Fin H, i.val < k → α i)
  | 0, _ => do ✓ (pure (fun _ h ↦ False.elim (Nat.not_lt_zero _ h)))
  | k + 1, hk => do
      ✓ (do
        let prev ← buildTableAuxM f k (by omega)
        let curr ← f ⟨k, by omega⟩
        pure (fun i hi ↦
          if heq : i.val = k then
            cast (congrArg α (Fin.ext (by dsimp only; omega))) curr
          else
            prev i (by omega)))

/-- Execute `f i` for every layer `i : Fin H` sequentially and assemble the dependent function
`∀ i : Fin H, α i`. -/
def buildTableM {H : ℕ} {α : Fin H → Type} (f : ∀ i : Fin H, TimeM ℕ (α i)) :
    TimeM ℕ (∀ i : Fin H, α i) := do
  let tbl ← buildTableAuxM f H le_rfl
  pure (fun i ↦ tbl i i.isLt)

private lemma buildTableAuxM_ret {H : ℕ} {α : Fin H → Type} (f : ∀ i : Fin H, TimeM ℕ (α i)) :
    ∀ (k : ℕ) (hk : k ≤ H) (i : Fin H) (hi : i.val < k),
      (buildTableAuxM f k hk).ret i hi = (f i).ret
  | 0, _, _, hi => False.elim (Nat.not_lt_zero _ hi)
  | k + 1, hk, i, hi => by
      simp only [buildTableAuxM, ret_bind, ret_pure]
      by_cases heq : i.val = k
      · rcases i with ⟨iv, hiv⟩
        dsimp only at heq
        subst heq
        simp
      · simp only [heq, ↓reduceDIte]
        exact buildTableAuxM_ret f k (by omega) i (by omega)

theorem buildTableM_ret {H : ℕ} {α : Fin H → Type} (f : ∀ i : Fin H, TimeM ℕ (α i))
    (i : Fin H) : (buildTableM f).ret i = (f i).ret :=
  buildTableAuxM_ret f H le_rfl i i.isLt

private lemma buildTableAuxM_time {H : ℕ} {α : Fin H → Type} (f : ∀ i : Fin H, TimeM ℕ (α i)) :
    ∀ (k : ℕ) (hk : k ≤ H),
      (buildTableAuxM f k hk).time = k + 1 + ∑ i : Fin k, (f ⟨i.val, by omega⟩).time
  | 0, _ => by simp [buildTableAuxM]
  | k + 1, hk => by
      simp only [buildTableAuxM, time_bind, time_tick, time_pure, add_zero, Fin.sum_univ_castSucc,
        Fin.val_castSucc, Fin.val_last]
      rw [buildTableAuxM_time f k (by omega)]
      omega

theorem buildTableM_time {H : ℕ} {α : Fin H → Type} (f : ∀ i : Fin H, TimeM ℕ (α i)) :
    (buildTableM f).time = H + 1 + ∑ i : Fin H, (f i).time := by
  simp only [buildTableM, time_bind, time_pure, add_zero]
  rw [buildTableAuxM_time f H le_rfl]

/-- Map a pure function over a list, ticking `1` per element. -/
def mapM {α β : Type*} (f : α → β) : List α → TimeM ℕ (List β)
  | [] => do ✓ (pure [])
  | x :: xs => do
      ✓ (do
        let rest ← mapM f xs
        pure (f x :: rest))

private lemma mapM_ret {α β : Type*} (f : α → β) (xs : List α) :
    (mapM f xs).ret = xs.map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [mapM, ih]

private lemma mapM_time {α β : Type*} (f : α → β) (xs : List α) :
    (mapM f xs).time = xs.length + 1 := by
  induction xs with
  | nil => simp [mapM]
  | cons x xs ih => simp [mapM, ih]; omega

/-- Append two lists, ticking `1` per element of the left list. -/
def appendM {α : Type*} : List α → List α → TimeM ℕ (List α)
  | [], ys => do ✓ (pure ys)
  | x :: xs, ys => do
      ✓ (do
        let rest ← appendM xs ys
        pure (x :: rest))

private lemma appendM_ret {α : Type*} (xs ys : List α) :
    (appendM xs ys).ret = xs ++ ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [appendM, ih]

private lemma appendM_time {α : Type*} (xs ys : List α) :
    (appendM xs ys).time = xs.length + 1 := by
  induction xs with
  | nil => simp [appendM]
  | cons x xs ih => simp [appendM, ih]; omega

/-- Insert `x` at every position of `ys` in `TimeM ℕ`. -/
def insertEverywhereM {α : Type*} (x : α) : List α → TimeM ℕ (List (List α))
  | [] => do ✓ (pure [[x]])
  | y :: ys => do
      ✓ (do
        let sub ← insertEverywhereM x ys
        let shifted ← mapM (fun l ↦ y :: l) sub
        pure ((x :: y :: ys) :: shifted))

private lemma insertEverywhereM_length {α : Type*} (x : α) (ys : List α) :
    (insertEverywhereM x ys).ret.length = ys.length + 1 := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
      simp [insertEverywhereM, mapM_ret, ih]

private lemma insertEverywhereM_time_le {α : Type*} (x : α) (ys : List α) :
    (insertEverywhereM x ys).time ≤ (ys.length + 1) ^ 2 := by
  induction ys with
  | nil => simp [insertEverywhereM]
  | cons y ys ih =>
      simp only [insertEverywhereM, List.length_cons, time_bind, time_tick, time_pure, add_zero,
        mapM_time, insertEverywhereM_length]
      nlinarith

private lemma insertEverywhereM_mem_iff {α : Type*} (x : α) (ys : List α) (p : List α) :
    p ∈ (insertEverywhereM x ys).ret ↔ ∃ l₁ l₂, ys = l₁ ++ l₂ ∧ p = l₁ ++ x :: l₂ := by
  induction ys generalizing p with
  | nil =>
      simp only [insertEverywhereM, ret_bind, ret_pure, List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨[], [], rfl, rfl⟩
      · rintro ⟨l₁, l₂, h1, h2⟩
        have ⟨hl1, hl2⟩ := List.append_eq_nil_iff.mp h1.symm
        subst hl1; subst hl2; exact h2
  | cons y ys ih =>
      simp only [insertEverywhereM, ret_bind, ret_pure, mapM_ret, List.mem_cons, List.mem_map]
      constructor
      · rintro (rfl | ⟨q, hq, rfl⟩)
        · exact ⟨[], y :: ys, rfl, rfl⟩
        · obtain ⟨l₁, l₂, h1, h2⟩ := (ih q).mp hq
          exact ⟨y :: l₁, l₂, by simp [h1], by simp [h2]⟩
      · rintro ⟨l₁, l₂, h1, h2⟩
        cases l₁ with
        | nil =>
            simp only [List.nil_append] at h1 h2
            left; rw [h2, ← h1]
        | cons z zs =>
            simp only [List.cons_append, List.cons.injEq] at h1
            rcases h1 with ⟨rfl, hzs⟩
            right
            refine ⟨zs ++ x :: l₂, (ih _).mpr ⟨zs, l₂, hzs, rfl⟩, ?_⟩
            simpa using h2.symm

/-- Timed `flatMap` over a list. -/
def flatMapM {α β : Type*} (f : α → TimeM ℕ (List β)) : List α → TimeM ℕ (List β)
  | [] => do ✓ (pure [])
  | x :: xs => do
      ✓ (do
        let fx ← f x
        let rest ← flatMapM f xs
        appendM fx rest)

private lemma flatMapM_ret {α β : Type*} (f : α → TimeM ℕ (List β)) (xs : List α) :
    (flatMapM f xs).ret = xs.flatMap (fun x ↦ (f x).ret) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [flatMapM, appendM_ret, ih]

private lemma flatMapM_time_le {α β : Type*} (f : α → TimeM ℕ (List β)) (xs : List α)
    {T L : ℕ} (hT : ∀ x ∈ xs, (f x).time ≤ T) (hL : ∀ x ∈ xs, (f x).ret.length ≤ L) :
    (flatMapM f xs).time ≤ 1 + xs.length * (2 + T + L) := by
  induction xs with
  | nil => simp [flatMapM]
  | cons x xs ih =>
      simp only [flatMapM, List.length_cons, time_bind, time_tick, appendM_time]
      have hxT := hT x List.mem_cons_self
      have hxL := hL x List.mem_cons_self
      have hih := ih (fun y hy ↦ hT y (List.mem_cons_of_mem x hy))
        (fun y hy ↦ hL y (List.mem_cons_of_mem x hy))
      nlinarith

/-- Enumerate all `xs.length!` permutations of a list `xs` in `TimeM ℕ`. -/
def permsM {α : Type*} : List α → TimeM ℕ (List (List α))
  | [] => do ✓ (pure [[]])
  | x :: xs => do
      ✓ (do
        let ps ← permsM xs
        flatMapM (insertEverywhereM x) ps)

theorem permsM_mem_iff {α : Type*} (xs p : List α) :
    p ∈ (permsM xs).ret ↔ p.Perm xs := by
  induction xs generalizing p with
  | nil =>
      simp [permsM, List.perm_nil]
  | cons x xs ih =>
      simp only [permsM, ret_bind, flatMapM_ret, List.mem_flatMap, insertEverywhereM_mem_iff, ih]
      constructor
      · rintro ⟨q, hq, l₁, l₂, rfl, rfl⟩
        exact (List.perm_middle.trans (List.Perm.cons x (List.Perm.refl _))).trans
          (List.Perm.cons x hq)
      · intro hp
        have hx : x ∈ p := hp.symm.subset List.mem_cons_self
        obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hx
        have hq : (l₁ ++ l₂).Perm xs := by
          have h1 : (x :: (l₁ ++ l₂)).Perm (l₁ ++ x :: l₂) := List.perm_middle.symm
          exact (List.perm_cons x).mp (h1.trans hp)
        exact ⟨l₁ ++ l₂, hq, l₁, l₂, rfl, rfl⟩

theorem permsM_length {α : Type*} (xs : List α) :
    (permsM xs).ret.length = xs.length.factorial := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [permsM, ret_bind, flatMapM_ret, List.length_flatMap, List.length_cons,
        Nat.factorial_succ]
      have hlen_each : ∀ q ∈ (permsM xs).ret,
          (insertEverywhereM x q).ret.length = xs.length + 1 := by
        intro q hq
        rw [insertEverywhereM_length, ((permsM_mem_iff xs q).mp hq).length_eq]
      rw [List.map_congr_left hlen_each, List.map_const', List.sum_replicate, nsmul_eq_mul,
        Nat.cast_id, ih, mul_comm]

theorem permsM_time_le {α : Type*} (xs : List α) :
    (permsM xs).time ≤ 6 * (xs.length + 1) ^ 2 * xs.length.factorial := by
  induction xs with
  | nil => simp [permsM]
  | cons x xs ih =>
      simp only [permsM, List.length_cons, time_bind, time_tick, Nat.factorial_succ]
      have hT : ∀ q ∈ (permsM xs).ret,
          (insertEverywhereM x q).time ≤ (xs.length + 1) ^ 2 := by
        intro q hq
        have hql : q.length = xs.length := ((permsM_mem_iff xs q).mp hq).length_eq
        simpa [hql] using insertEverywhereM_time_le x q
      have hL : ∀ q ∈ (permsM xs).ret,
          (insertEverywhereM x q).ret.length ≤ xs.length + 1 := by
        intro q hq
        rw [insertEverywhereM_length, ((permsM_mem_iff xs q).mp hq).length_eq]
      have hfm := flatMapM_time_le (insertEverywhereM x) (permsM xs).ret hT hL
      rw [permsM_length] at hfm
      have hfac : 1 ≤ xs.length.factorial := Nat.factorial_pos _
      set k := xs.length
      set F := k.factorial
      have hk1 : 1 ≤ (k + 1) ^ 2 := by nlinarith
      have hk_le : k + 1 ≤ (k + 1) ^ 2 := by nlinarith
      have h1 : 1 + F * (2 + (k + 1) ^ 2 + (k + 1)) ≤ 5 * (k + 1) ^ 2 * F := by
        have ha : 1 ≤ (k + 1) ^ 2 * F := by nlinarith
        have hb : 2 + (k + 1) ^ 2 + (k + 1) ≤ 4 * (k + 1) ^ 2 := by omega
        have hc : F * (2 + (k + 1) ^ 2 + (k + 1)) ≤ F * (4 * (k + 1) ^ 2) :=
          Nat.mul_le_mul_left F hb
        nlinarith
      have h2 : 6 * (k + 1) ^ 2 * F + 5 * (k + 1) ^ 2 * F + 1 ≤
          6 * (k + 1 + 1) ^ 2 * ((k + 1) * F) := by
        have hsq : (k + 1) ^ 2 ≤ (k + 1 + 1) ^ 2 := by nlinarith
        have h12 : 12 * (k + 1) ^ 2 * F ≤ 6 * (k + 1 + 1) ^ 2 * ((k + 1) * F) := by
          have : 2 * (k + 1) ^ 2 ≤ (k + 1 + 1) ^ 2 * (k + 1) := by nlinarith
          nlinarith
        nlinarith
      omega

/-- Enumerate all `vals.length ^ m` functions `Fin m → β` in `TimeM ℕ`. -/
def assignmentsM {β : Type*} (vals : List β) : (m : ℕ) → TimeM ℕ (List (Fin m → β))
  | 0 => do ✓ (pure [fun i ↦ Fin.elim0 i])
  | m + 1 => do
      ✓ (do
        let rest ← assignmentsM vals m
        flatMapM (fun v ↦ mapM (fun f ↦ Fin.cons v f) rest) vals)

theorem assignmentsM_length {β : Type*} (vals : List β) :
    ∀ m : ℕ, (assignmentsM vals m).ret.length = vals.length ^ m
  | 0 => rfl
  | m + 1 => by
      simp only [assignmentsM, ret_bind, flatMapM_ret, List.length_flatMap, mapM_ret,
        List.length_map, assignmentsM_length vals m]
      rw [List.map_const', List.sum_replicate, nsmul_eq_mul, Nat.cast_id, pow_succ']

theorem assignmentsM_mem_of_forall {β : Type*} (vals : List β) :
    ∀ {m : ℕ} (f : Fin m → β), (∀ i : Fin m, f i ∈ vals) → f ∈ (assignmentsM vals m).ret
  | 0, f, _ => by
      simp only [assignmentsM, ret_bind, ret_pure, List.mem_singleton]
      funext i; exact Fin.elim0 i
  | m + 1, f, hf => by
      simp only [assignmentsM, ret_bind, flatMapM_ret, List.mem_flatMap, mapM_ret, List.mem_map]
      exact ⟨f 0, hf 0, Fin.tail f, assignmentsM_mem_of_forall vals (Fin.tail f)
        (fun i ↦ hf i.succ), Fin.cons_self_tail f⟩

theorem assignmentsM_time_le {β : Type*} (vals : List β) (hvals : 2 ≤ vals.length) :
    ∀ m : ℕ, (assignmentsM vals m).time ≤ 16 * vals.length ^ m
  | 0 => by simp [assignmentsM]
  | m + 1 => by
      simp only [assignmentsM, time_bind, time_tick, pow_succ']
      have hih := assignmentsM_time_le vals hvals m
      have hT : ∀ v ∈ vals,
          (mapM (fun f : Fin m → β ↦ (Fin.cons v f : Fin (m + 1) → β))
            (assignmentsM vals m).ret).time ≤ vals.length ^ m + 1 := by
        intro v _; rw [mapM_time, assignmentsM_length]
      have hL : ∀ v ∈ vals,
          (mapM (fun f : Fin m → β ↦ (Fin.cons v f : Fin (m + 1) → β))
            (assignmentsM vals m).ret).ret.length ≤ vals.length ^ m := by
        intro v _; rw [mapM_ret, List.length_map, assignmentsM_length]
      have hfm := flatMapM_time_le _ vals hT hL
      have hpow : 1 ≤ vals.length ^ m := Nat.one_le_pow m vals.length (by omega)
      have hd : vals.length * 1 ≤ vals.length * vals.length ^ m :=
        Nat.mul_le_mul_left _ hpow
      have h2d : 2 * vals.length ^ m ≤ vals.length * vals.length ^ m :=
        Nat.mul_le_mul_right _ hvals
      nlinarith

/-- Compute the Cartesian product `as × bs` in `TimeM ℕ`. -/
def productListM {α β : Type*} (as : List α) (bs : List β) : TimeM ℕ (List (α × β)) :=
  flatMapM (fun a ↦ mapM (fun b ↦ (a, b)) bs) as

theorem productListM_length {α β : Type*} (as : List α) (bs : List β) :
    (productListM as bs).ret.length = as.length * bs.length := by
  simp only [productListM, flatMapM_ret, List.length_flatMap, mapM_ret, List.length_map]
  rw [List.map_const', List.sum_replicate, nsmul_eq_mul, Nat.cast_id]

theorem productListM_mem_iff {α β : Type*} (as : List α) (bs : List β) (p : α × β) :
    p ∈ (productListM as bs).ret ↔ p.1 ∈ as ∧ p.2 ∈ bs := by
  rcases p with ⟨a, b⟩
  simp only [productListM, flatMapM_ret, List.mem_flatMap, mapM_ret, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨a', ha', b', hb', rfl, rfl⟩; exact ⟨ha', hb'⟩
  · rintro ⟨ha, hb⟩; exact ⟨a, ha, b, hb, rfl, rfl⟩

theorem productListM_time_le {α β : Type*} (as : List α) (bs : List β) :
    (productListM as bs).time ≤ 1 + as.length * (3 + 2 * bs.length) := by
  have hfm := flatMapM_time_le (fun a : α ↦ mapM (fun b : β ↦ (a, b)) bs) as
    (T := bs.length + 1) (L := bs.length)
    (fun _ _ ↦ by rw [mapM_time])
    (fun _ _ ↦ by rw [mapM_ret, List.length_map])
  simpa [productListM, two_mul, add_assoc, add_left_comm, add_comm] using hfm

end Combinators

end Papers.arxiv_2607_06968
