module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peng Li, Yangjing Long, "An Explicit
   $O(r\log r)$ Threshold for Attaining the Semple--Steel Bound with $r$-State Characters",
   arXiv:2606.06905, https://arxiv.org/abs/2606.06905. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Set.Card

import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Fintype.Pi

/-!
# Short Rotational Transition Systems (`lem:short-transition`)

This module formalizes rotational transition systems on finite trees of maximum degree at most
three and the union-bound proof of the logarithmic transition-path length bound from Section 4 of
Peng Li and Yangjing Long, *An Explicit $O(r\log r)$ Threshold for Attaining the Semple--Steel
Bound with $r$-State Characters* (`arXiv:2606.06905`, 2026-06-05 manuscript):

1. **Rotational cyclic-order transition rule**: `neighborFrame` enumerates the three neighbors of
   each degree-three vertex; `transitionNext` shifts the incoming neighbor by `+1` or `+2` in
   `Fin 3` according to `σ : {v : V // (H.neighborSet v).ncard = 3} → Fin 2` and stops (`none`)
   when degree `< 3`.
2. **One-step properties and unique predecessor**: `transitionNext_adj`,
   `exists_transitionNext_of_ncard_eq_three`, `transitionNext_eq_none_of_ncard_lt_three`,
   `transitionNext_unique_pred`, `existsUnique_choice_of_distinct_adj`, `transitionStep`, and
   `transitionBranchAt`.
3. **Deterministic transition walks (`transitionWalk`, `transitionEndpoint`, `transitionEdges`)**:
   every directed edge `H.Adj u v` determines a simple path starting with `u ~ v`, terminating at a
   vertex of degree `< 3`, and traversing at most `2 * L` directed branches per edge when lengths
   are bounded by `L`.
4. **Short transition theorem**: `exists_short_transition`
   proves under standard Lean axioms that every finite tree `H` on `N = Nat.card V` vertices with
   maximum degree at most three admits a choice `σ` whose every transition walk has length at most
   `2 * Nat.clog 2 (N + 1)`.

## Main declarations

* `Papers.arxiv_2606_06905.neighborFrame`, `Papers.arxiv_2606_06905.transitionNext`,
  `Papers.arxiv_2606_06905.transitionNext_adj`,
  `Papers.arxiv_2606_06905.exists_transitionNext_of_ncard_eq_three`,
  `Papers.arxiv_2606_06905.transitionNext_eq_none_of_ncard_lt_three`,
  `Papers.arxiv_2606_06905.transitionNext_unique_pred`,
  `Papers.arxiv_2606_06905.existsUnique_choice_of_distinct_adj`.
* `Papers.arxiv_2606_06905.transitionStep`, `Papers.arxiv_2606_06905.transitionBranchAt`,
  `Papers.arxiv_2606_06905.transitionStep_unique_pred`,
  `Papers.arxiv_2606_06905.transitionBranchAt_unique_pred`.
* `Papers.arxiv_2606_06905.FollowsWalk`, `Papers.arxiv_2606_06905.transitionEndpoint`,
  `Papers.arxiv_2606_06905.transitionWalk`, `Papers.arxiv_2606_06905.transitionEdges`,
  `Papers.arxiv_2606_06905.ncard_directedEdges_mem_transitionWalk_le`.
* `Papers.arxiv_2606_06905.exists_cyclicOrderChoice_forall_followsWalk_length_le`,
  `Papers.arxiv_2606_06905.exists_short_transition`,
  `Papers.arxiv_2606_06905.exists_short_transition_with_load`.

## Source correspondence

* `2026-06-05_v39_SIAMDM_orlogr_article.tex`:
  * Section 4 (`\label{lem:short-transition}`, lines 193–217): `transitionNext`,
    `transitionWalk`, `transitionEndpoint`, `transitionEdges`, `transitionNext_unique_pred`,
    `exists_short_transition`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_06905

open SimpleGraph

/-! ### 1. Cyclic-Order Frames and One-Step Transition Rule -/

section OneStep

variable {V : Type*} (H : SimpleGraph V)

/-- Canonical bijection between the three neighbors of a degree-three vertex of `H` and
`Fin 3`. -/
noncomputable def neighborFrame (v : {v : V // (H.neighborSet v).ncard = 3}) :
    H.neighborSet v.1 ≃ Fin 3 := by
  classical
  have hfin : (H.neighborSet v.1).Finite := Set.finite_of_ncard_ne_zero (by rw [v.2]; omega)
  let inst : Fintype (H.neighborSet v.1) := hfin.fintype
  have hcard : Fintype.card (H.neighborSet v.1) = 3 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, v.2]
  exact Fintype.equivFinOfCardEq hcard

/-- One-step rotational transition rule determined by `σ` at degree-three vertices of `H`. -/
noncomputable def transitionNext (σ : {v : V // (H.neighborSet v).ncard = 3} → Fin 2)
    (u v : V) : Option V := by
  classical
  exact if hv : (H.neighborSet v).ncard = 3 then
    if hu : H.Adj v u then
      let e := neighborFrame H ⟨v, hv⟩
      let shift : Fin 3 := if σ ⟨v, hv⟩ = 0 then 1 else 2
      some (e.symm (e ⟨u, hu⟩ + shift)).1
    else none
  else none

variable {H}

/-- Characterization of `transitionNext H σ u v = some w`. -/
theorem transitionNext_eq_some_iff {σ : {v : V // (H.neighborSet v).ncard = 3} → Fin 2}
    {u v w : V} :
    transitionNext H σ u v = some w ↔
      ∃ (hv : (H.neighborSet v).ncard = 3) (hu : H.Adj v u) (hw : H.Adj v w),
        neighborFrame H ⟨v, hv⟩ ⟨w, hw⟩ =
          neighborFrame H ⟨v, hv⟩ ⟨u, hu⟩ + if σ ⟨v, hv⟩ = 0 then (1 : Fin 3) else 2 := by
  classical
  rw [transitionNext]
  by_cases hv : (H.neighborSet v).ncard = 3
  · by_cases hu : H.Adj v u
    · conv_lhs => simp only [hv, hu, ↓reduceDIte, Option.some.injEq]
      constructor
      · intro h
        have hw : H.Adj v w := h ▸ ((neighborFrame H ⟨v, hv⟩).symm _).2
        refine ⟨hv, hu, hw, ?_⟩
        have hsub : (neighborFrame H ⟨v, hv⟩).symm
            (neighborFrame H ⟨v, hv⟩ ⟨u, hu⟩ +
              if σ ⟨v, hv⟩ = 0 then (1 : Fin 3) else 2) = ⟨w, hw⟩ := Subtype.ext h
        exact ((Equiv.symm_apply_eq (neighborFrame H ⟨v, hv⟩)).mp hsub).symm
      · rintro ⟨_, _, hw, heq⟩
        have hsub := congrArg (fun x ↦ ((neighborFrame H ⟨v, hv⟩).symm x).1) heq
        simpa using hsub.symm
    · conv_lhs => simp only [hv, hu, ↓reduceDIte]
      exact ⟨fun h ↦ by simp at h, fun ⟨_, hu', _⟩ ↦ (hu hu').elim⟩
  · conv_lhs => simp only [hv, ↓reduceDIte]
    exact ⟨fun h ↦ by simp at h, fun ⟨hv', _⟩ ↦ (hv hv').elim⟩

/-- Explicit evaluation of `transitionNext` at a degree-three vertex along an incident edge. -/
@[simp]
theorem transitionNext_of_ncard_eq_three
    (σ : {v : V // (H.neighborSet v).ncard = 3} → Fin 2) {u v : V}
    (hv : (H.neighborSet v).ncard = 3) (hu : H.Adj v u) :
    transitionNext H σ u v =
      some ((neighborFrame H ⟨v, hv⟩).symm
        (neighborFrame H ⟨v, hv⟩ ⟨u, hu⟩ + if σ ⟨v, hv⟩ = 0 then (1 : Fin 3) else 2)).1 := by
  rw [transitionNext_eq_some_iff]
  exact ⟨hv, hu, ((neighborFrame H ⟨v, hv⟩).symm _).2, by simp⟩

/-- A valid transition step from `(u, v)` to `w` produces a neighbor `w ≠ u` of `v`. -/
theorem transitionNext_adj {σ : {v : V // (H.neighborSet v).ncard = 3} → Fin 2} {u v w : V}
    (h : transitionNext H σ u v = some w) : H.Adj v w ∧ w ≠ u := by
  obtain ⟨hv, hu, hw, heq⟩ := transitionNext_eq_some_iff.mp h
  refine ⟨hw, fun hwu ↦ ?_⟩
  subst hwu
  have hzero : (0 : Fin 3) = if σ ⟨v, hv⟩ = 0 then 1 else 2 :=
    add_left_cancel (a := neighborFrame H ⟨v, hv⟩ ⟨w, hw⟩) (by simpa using heq)
  revert hzero; split_ifs <;> decide

/-- Any successful transition `transitionNext H σ u v = some w` requires `H.Adj v u`. -/
theorem transitionNext_incoming_adj {σ : {v : V // (H.neighborSet v).ncard = 3} → Fin 2}
    {u v w : V} (h : transitionNext H σ u v = some w) : H.Adj v u :=
  (transitionNext_eq_some_iff.mp h).2.1

/-- Any successful transition occurs at a degree-three vertex `v`. -/
theorem ncard_neighborSet_eq_three_of_transitionNext_eq_some
    {σ : {v : V // (H.neighborSet v).ncard = 3} → Fin 2} {u v w : V}
    (h : transitionNext H σ u v = some w) : (H.neighborSet v).ncard = 3 :=
  (transitionNext_eq_some_iff.mp h).1

/-- Entering a degree-three vertex along any incident edge always produces a next vertex. -/
theorem exists_transitionNext_of_ncard_eq_three
    (σ : {v : V // (H.neighborSet v).ncard = 3} → Fin 2) {u v : V}
    (hv : (H.neighborSet v).ncard = 3) (hu : H.Adj u v) :
    ∃ w : V, transitionNext H σ u v = some w :=
  ⟨_, transitionNext_of_ncard_eq_three σ hv hu.symm⟩

/-- Characterization of `transitionNext H σ u v = none`. -/
@[simp]
theorem transitionNext_eq_none_iff {σ : {v : V // (H.neighborSet v).ncard = 3} → Fin 2}
    {u v : V} :
    transitionNext H σ u v = none ↔ (H.neighborSet v).ncard ≠ 3 ∨ ¬H.Adj v u := by
  classical
  rw [transitionNext]
  by_cases hv : (H.neighborSet v).ncard = 3 <;> by_cases hu : H.Adj v u <;> simp [hv, hu]

/-- At any vertex whose degree is not three, `transitionNext` returns `none`. -/
theorem transitionNext_eq_none_of_ncard_ne_three
    (σ : {v : V // (H.neighborSet v).ncard = 3} → Fin 2) {u v : V}
    (hv : (H.neighborSet v).ncard ≠ 3) : transitionNext H σ u v = none :=
  transitionNext_eq_none_iff.mpr (Or.inl hv)

/-- At any vertex of degree less than three, the transition terminates (`none`). -/
theorem transitionNext_eq_none_of_ncard_lt_three
    (σ : {v : V // (H.neighborSet v).ncard = 3} → Fin 2) {u v : V}
    (hv : (H.neighborSet v).ncard < 3) : transitionNext H σ u v = none :=
  transitionNext_eq_none_of_ncard_ne_three σ (Nat.ne_of_lt hv)

/-- Unique predecessor property: at most one incoming neighbor `u` transitions out of `v` to a
given neighbor `w`. -/
theorem transitionNext_unique_pred (σ : {v : V // (H.neighborSet v).ncard = 3} → Fin 2)
    {u₁ u₂ v w : V} (h₁ : transitionNext H σ u₁ v = some w)
    (h₂ : transitionNext H σ u₂ v = some w) : u₁ = u₂ := by
  obtain ⟨hv, hu₁, hw₁, heq₁⟩ := transitionNext_eq_some_iff.mp h₁
  obtain ⟨_, hu₂, hw₂, heq₂⟩ := transitionNext_eq_some_iff.mp h₂
  have hsub :
      neighborFrame H ⟨v, hv⟩ ⟨u₁, hu₁⟩ = neighborFrame H ⟨v, hv⟩ ⟨u₂, hu₂⟩ :=
    add_right_cancel (heq₁.symm.trans heq₂)
  exact congrArg Subtype.val ((neighborFrame H ⟨v, hv⟩).injective hsub)

/-- Given a degree-three vertex `v` and two distinct neighbors `u ≠ w`, a unique value
`b : Fin 2` makes `σ` route `(u, v)` to `w`. -/
theorem existsUnique_choice_of_distinct_adj {v u w : V} (hv : (H.neighborSet v).ncard = 3)
    (hu : H.Adj v u) (hw : H.Adj v w) (huw : u ≠ w) :
    ∃! b : Fin 2, ∀ σ : {v : V // (H.neighborSet v).ncard = 3} → Fin 2,
      transitionNext H σ u v = some w ↔ σ ⟨v, hv⟩ = b := by
  let e := neighborFrame H ⟨v, hv⟩
  have hij : e ⟨u, hu⟩ ≠ e ⟨w, hw⟩ := fun h ↦ huw (congrArg Subtype.val (e.injective h))
  have hdisj : e ⟨w, hw⟩ = e ⟨u, hu⟩ + 1 ∨ e ⟨w, hw⟩ = e ⟨u, hu⟩ + 2 := by
    revert hij
    generalize e ⟨u, hu⟩ = i
    generalize e ⟨w, hw⟩ = j
    intro hij
    fin_cases i <;> fin_cases j <;> simp_all
  have hmain : ∀ b : Fin 2,
      e ⟨w, hw⟩ = e ⟨u, hu⟩ + (if b = 0 then (1 : Fin 3) else 2) →
      ∃! c : Fin 2, ∀ σ : {v : V // (H.neighborSet v).ncard = 3} → Fin 2,
        transitionNext H σ u v = some w ↔ σ ⟨v, hv⟩ = c := by
    intro b hb
    refine ⟨b, fun σ ↦ ?_, fun c hc ↦ ?_⟩
    · rw [transitionNext_eq_some_iff]
      refine ⟨fun ⟨_, _, _, heq⟩ ↦ ?_, fun hσ ↦ ⟨hv, hu, hw, hσ ▸ hb⟩⟩
      have hshift :
          (if σ ⟨v, hv⟩ = 0 then (1 : Fin 3) else 2) = if b = 0 then 1 else 2 :=
        add_left_cancel (heq.symm.trans hb)
      revert hshift
      generalize σ ⟨v, hv⟩ = s
      fin_cases s <;> fin_cases b <;> decide
    · have hlhs : transitionNext H (fun _ ↦ b) u v = some w := by
        rw [transitionNext_eq_some_iff]
        exact ⟨hv, hu, hw, hb⟩
      exact ((hc (fun _ ↦ b)).mp hlhs).symm
  rcases hdisj with h1 | h2
  · exact hmain 0 (by simpa using h1)
  · exact hmain 1 (by simpa using h2)

/-- Two cyclic-order choices producing the same transition `u → v → w` agree at `v`. -/
theorem choice_eq_of_transitionNext_eq_some
    {σ₁ σ₂ : {v : V // (H.neighborSet v).ncard = 3} → Fin 2} {u v w : V}
    (h₁ : transitionNext H σ₁ u v = some w) (h₂ : transitionNext H σ₂ u v = some w)
    (hv : (H.neighborSet v).ncard = 3) : σ₁ ⟨v, hv⟩ = σ₂ ⟨v, hv⟩ := by
  obtain ⟨_, hu, hw, heq₁⟩ := transitionNext_eq_some_iff.mp h₁
  obtain ⟨_, _, _, heq₂⟩ := transitionNext_eq_some_iff.mp h₂
  have hsum :
      (if σ₁ ⟨v, hv⟩ = 0 then (1 : Fin 3) else 2) =
        if σ₂ ⟨v, hv⟩ = 0 then 1 else 2 :=
    add_left_cancel (heq₁.symm.trans heq₂)
  revert hsum
  generalize σ₁ ⟨v, hv⟩ = b₁
  generalize σ₂ ⟨v, hv⟩ = b₂
  fin_cases b₁ <;> fin_cases b₂ <;> decide

end OneStep

/-! ### 2. Directed Edge Step and Iterated Transition Branches -/

section DirectedBranch

variable {V : Type*} {H : SimpleGraph V}

/-- Directed-edge transition map sending `(u, v)` to `some (v, w)` when
`transitionNext H σ u v = some w`, and `none` otherwise. -/
noncomputable def transitionStep (H : SimpleGraph V)
    (σ : {v : V // (H.neighborSet v).ncard = 3} → Fin 2)
    (b : {b : V × V // H.Adj b.1 b.2}) : Option {b : V × V // H.Adj b.1 b.2} :=
  match h : transitionNext H σ b.1.1 b.1.2 with
  | none => none
  | some w => some ⟨(b.1.2, w), (transitionNext_adj h).1⟩

/-- Characterization of `transitionStep H σ b = none`. -/
@[simp]
theorem transitionStep_eq_none_iff {σ : {v : V // (H.neighborSet v).ncard = 3} → Fin 2}
    {b : {b : V × V // H.Adj b.1 b.2}} :
    transitionStep H σ b = none ↔ transitionNext H σ b.1.1 b.1.2 = none := by
  rw [transitionStep]
  split <;> simp_all

/-- Characterization of `transitionStep H σ b = some c`. -/
@[simp]
theorem transitionStep_eq_some_iff {σ : {v : V // (H.neighborSet v).ncard = 3} → Fin 2}
    {b c : {b : V × V // H.Adj b.1 b.2}} :
    transitionStep H σ b = some c ↔
      c.1.1 = b.1.2 ∧ transitionNext H σ b.1.1 b.1.2 = some c.1.2 := by
  rw [transitionStep]
  split
  · rename_i hnone
    simp [hnone]
  · rename_i w hw
    simp only [Option.some.injEq, Subtype.ext_iff, Prod.ext_iff]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.symm, by rw [← h2, hw]⟩, fun ⟨h1, h2⟩ ↦ ⟨h1.symm, ?_⟩⟩
    rw [hw, Option.some.injEq] at h2
    exact h2

/-- Unique predecessor property for directed edges under `transitionStep`. -/
theorem transitionStep_unique_pred (σ : {v : V // (H.neighborSet v).ncard = 3} → Fin 2)
    {b₁ b₂ c : {b : V × V // H.Adj b.1 b.2}}
    (h₁ : transitionStep H σ b₁ = some c) (h₂ : transitionStep H σ b₂ = some c) :
    b₁ = b₂ := by
  obtain ⟨hb₁, hn₁⟩ := transitionStep_eq_some_iff.mp h₁
  obtain ⟨hb₂, hn₂⟩ := transitionStep_eq_some_iff.mp h₂
  have hmid : b₁.1.2 = b₂.1.2 := hb₁.symm.trans hb₂
  have hfst : b₁.1.1 = b₂.1.1 :=
    transitionNext_unique_pred σ (hb₁ ▸ hn₁) (hb₂ ▸ hn₂)
  exact Subtype.ext (Prod.ext hfst hmid)

/-- Iterated directed branch reached after `j` transition steps starting from `b`. -/
noncomputable def transitionBranchAt (H : SimpleGraph V)
    (σ : {v : V // (H.neighborSet v).ncard = 3} → Fin 2) :
    {b : V × V // H.Adj b.1 b.2} → ℕ → Option {b : V × V // H.Adj b.1 b.2}
  | b, 0 => some b
  | b, j + 1 => (transitionStep H σ b).bind fun b' ↦ transitionBranchAt H σ b' j

@[simp]
theorem transitionBranchAt_zero (σ : {v : V // (H.neighborSet v).ncard = 3} → Fin 2)
    (b : {b : V × V // H.Adj b.1 b.2}) : transitionBranchAt H σ b 0 = some b := by rfl

@[simp]
theorem transitionBranchAt_succ (σ : {v : V // (H.neighborSet v).ncard = 3} → Fin 2)
    (b : {b : V × V // H.Adj b.1 b.2}) (j : ℕ) :
    transitionBranchAt H σ b (j + 1) =
      (transitionStep H σ b).bind fun b' ↦ transitionBranchAt H σ b' j := by rfl

theorem transitionBranchAt_succ_of_some (σ : {v : V // (H.neighborSet v).ncard = 3} → Fin 2)
    {b b' : {b : V × V // H.Adj b.1 b.2}} (h : transitionStep H σ b = some b') (j : ℕ) :
    transitionBranchAt H σ b (j + 1) = transitionBranchAt H σ b' j := by
  simp [h]

/-- For each step count `j`, at most one starting directed edge `b` reaches `c` at step `j`. -/
theorem transitionBranchAt_unique_pred (σ : {v : V // (H.neighborSet v).ncard = 3} → Fin 2)
    {b₁ b₂ c : {b : V × V // H.Adj b.1 b.2}} {j : ℕ}
    (h₁ : transitionBranchAt H σ b₁ j = some c)
    (h₂ : transitionBranchAt H σ b₂ j = some c) : b₁ = b₂ := by
  induction j generalizing b₁ b₂ with
  | zero =>
    simp only [transitionBranchAt_zero, Option.some.injEq] at h₁ h₂
    exact h₁.trans h₂.symm
  | succ j ih =>
    simp only [transitionBranchAt_succ, Option.bind_eq_some_iff] at h₁ h₂
    obtain ⟨b₁', hstep₁, hb₁'⟩ := h₁
    obtain ⟨b₂', hstep₂, hb₂'⟩ := h₂
    have heq' : b₁' = b₂' := ih hb₁' hb₂'
    subst heq'
    exact transitionStep_unique_pred σ hstep₁ hstep₂

end DirectedBranch

/-! ### 3. Walks Following a Transition System -/

section FollowsWalk

variable {V : Type*} (H : SimpleGraph V)

/-- Predicate stating that a walk in `H` follows the transition rule `σ` at every internal
vertex. -/
def FollowsWalk (σ : {v : V // (H.neighborSet v).ncard = 3} → Fin 2) :
    ∀ {a b : V}, H.Walk a b → Prop
  | _, _, .nil => True
  | _, _, .cons _ .nil => True
  | u, _, .cons (v := v) _ (.cons (v := w) hvw p) =>
      transitionNext H σ u v = some w ∧ FollowsWalk σ (.cons hvw p)

@[simp]
theorem followsWalk_nil (σ : {v : V // (H.neighborSet v).ncard = 3} → Fin 2) (a : V) :
    FollowsWalk H σ (.nil : H.Walk a a) := by simp [FollowsWalk]

@[simp]
theorem followsWalk_singleton (σ : {v : V // (H.neighborSet v).ncard = 3} → Fin 2) {a b : V}
    (hab : H.Adj a b) : FollowsWalk H σ (.cons hab .nil) := by simp [FollowsWalk]

@[simp]
theorem followsWalk_cons_cons (σ : {v : V // (H.neighborSet v).ncard = 3} → Fin 2)
    {u v w z : V} (huv : H.Adj u v) (hvw : H.Adj v w) (p : H.Walk w z) :
    FollowsWalk H σ (.cons huv (.cons hvw p)) ↔
      transitionNext H σ u v = some w ∧ FollowsWalk H σ (.cons hvw p) := by
  simp [FollowsWalk]

variable {H}

/-- Consecutive edges of any walk following `σ` are distinct. -/
theorem followsWalk_isChain_ne {σ : {v : V // (H.neighborSet v).ncard = 3} → Fin 2}
    {a b : V} (w : H.Walk a b) (hw : FollowsWalk H σ w) : List.IsChain (· ≠ ·) w.edges := by
  induction w with
  | nil => simp
  | @cons u v z huv tail ih =>
    cases tail with
    | nil => simp
    | @cons _ w _ hvw p =>
      rw [followsWalk_cons_cons] at hw
      simp only [Walk.edges_cons, List.isChain_cons_cons]
      refine ⟨fun heq ↦ ?_, ih hw.2⟩
      have hne : w ≠ u := (transitionNext_adj hw.1).2
      rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact huv.ne rfl
      · exact hne rfl

/-- In a tree `H`, every walk following `σ` is a simple path. -/
theorem FollowsWalk.isPath (hH : H.IsTree) {σ : {v : V // (H.neighborSet v).ncard = 3} → Fin 2}
    {a b : V} {w : H.Walk a b} (hw : FollowsWalk H σ w) : w.IsPath :=
  (hH.isAcyclic.isPath_iff_isChain w).mpr (followsWalk_isChain_ne w hw)

/-- At every internal index `j` (`j + 2 ≤ p.length`), a walk following `σ` transitions from
`(p.getVert j, p.getVert (j + 1))` to `p.getVert (j + 2)`. -/
theorem transitionNext_getVert_of_followsWalk
    {σ : {v : V // (H.neighborSet v).ncard = 3} → Fin 2} {a b : V} {p : H.Walk a b}
    (hp : FollowsWalk H σ p) {j : ℕ} (hj : j + 2 ≤ p.length) :
    transitionNext H σ (p.getVert j) (p.getVert (j + 1)) = some (p.getVert (j + 2)) := by
  induction p generalizing j with
  | nil => simp at hj
  | @cons u v z huv tail ih =>
    cases tail with
    | nil => simp at hj
    | @cons _ w _ hvw q =>
      rw [followsWalk_cons_cons] at hp
      cases j with
      | zero => simpa using hp.1
      | succ j' =>
        rw [Walk.length_cons] at hj
        simpa using ih hp.2 (by omega)

private def walkTake {a b : V} : ∀ (_w : H.Walk a b) (_k : ℕ), Σ c : V, H.Walk a c
  | .nil, _ => ⟨a, .nil⟩
  | .cons _ _, 0 => ⟨a, .nil⟩
  | .cons huv tail, k + 1 =>
    let res := walkTake tail k
    ⟨res.1, .cons huv res.2⟩

private lemma walkTake_length {a b : V} (w : H.Walk a b) (k : ℕ) :
    (walkTake w k).2.length = min k w.length := by
  induction w generalizing k with
  | nil => simp [walkTake]
  | cons _ tail ih =>
    cases k with
    | zero => simp [walkTake]
    | succ k' => simp [walkTake, ih k']

private lemma followsWalk_walkTake {σ : {v : V // (H.neighborSet v).ncard = 3} → Fin 2}
    {a b : V} (w : H.Walk a b) (k : ℕ) (hw : FollowsWalk H σ w) :
    FollowsWalk H σ (walkTake w k).2 := by
  induction w generalizing k with
  | nil => simp [walkTake]
  | cons huv tail ih =>
    cases k with
    | zero => simp [walkTake]
    | succ k' =>
      cases tail with
      | nil => simp [walkTake]
      | cons hvw q =>
        cases k' with
        | zero => simp [walkTake]
        | succ k'' =>
          rw [followsWalk_cons_cons] at hw
          exact ⟨hw.1, ih (k'' + 1) hw.2⟩

end FollowsWalk

/-! ### 4. Deterministic Transition Walks -/

section TransitionWalk

variable {V : Type*}

private noncomputable def transitionWalkAux (H : SimpleGraph V)
    (σ : {v : V // (H.neighborSet v).ncard = 3} → Fin 2) :
    ℕ → ∀ (u v : V), H.Adj u v → Σ w : V, H.Walk u w
  | 0, _, v, huv => ⟨v, .cons huv .nil⟩
  | fuel + 1, u, v, huv =>
    match h : transitionNext H σ u v with
    | none => ⟨v, .cons huv .nil⟩
    | some z =>
      let hvz : H.Adj v z := (transitionNext_adj h).1
      let res := transitionWalkAux H σ fuel v z hvz
      ⟨res.1, .cons huv res.2⟩

private lemma transitionWalkAux_succ_of_none (H : SimpleGraph V)
    (σ : {v : V // (H.neighborSet v).ncard = 3} → Fin 2) (fuel : ℕ) {u v : V}
    (huv : H.Adj u v) (hnone : transitionNext H σ u v = none) :
    transitionWalkAux H σ (fuel + 1) u v huv = ⟨v, .cons huv .nil⟩ := by
  rw [transitionWalkAux]
  split <;> simp_all

private lemma transitionWalkAux_succ_of_some (H : SimpleGraph V)
    (σ : {v : V // (H.neighborSet v).ncard = 3} → Fin 2) (fuel : ℕ) {u v z : V}
    (huv : H.Adj u v) (hsome : transitionNext H σ u v = some z) (hvz : H.Adj v z) :
    transitionWalkAux H σ (fuel + 1) u v huv =
      ⟨(transitionWalkAux H σ fuel v z hvz).1,
        .cons huv (transitionWalkAux H σ fuel v z hvz).2⟩ := by
  rw [transitionWalkAux]
  split
  · simp_all
  · rename_i z' hz'
    obtain rfl : z' = z := Option.some.inj (hz'.symm.trans hsome)
    rfl

private lemma transitionWalkAux_exists_cons_tail (H : SimpleGraph V)
    (σ : {v : V // (H.neighborSet v).ncard = 3} → Fin 2) (fuel : ℕ) {u v : V}
    (huv : H.Adj u v) :
    ∃ tail : H.Walk v (transitionWalkAux H σ fuel u v huv).1,
      (transitionWalkAux H σ fuel u v huv).2 = .cons huv tail := by
  cases fuel with
  | zero => exact ⟨.nil, rfl⟩
  | succ fuel' =>
    rcases h : transitionNext H σ u v with _ | z
    · rw [transitionWalkAux_succ_of_none H σ fuel' huv h]; exact ⟨.nil, rfl⟩
    · have hvz : H.Adj v z := (transitionNext_adj h).1
      rw [transitionWalkAux_succ_of_some H σ fuel' huv h hvz]
      exact ⟨(transitionWalkAux H σ fuel' v z hvz).2, rfl⟩

private lemma transitionWalkAux_followsWalk (H : SimpleGraph V)
    (σ : {v : V // (H.neighborSet v).ncard = 3} → Fin 2) (fuel : ℕ) {u v : V}
    (huv : H.Adj u v) : FollowsWalk H σ (transitionWalkAux H σ fuel u v huv).2 := by
  induction fuel generalizing u v with
  | zero => simp [transitionWalkAux]
  | succ fuel' ih =>
    rcases h : transitionNext H σ u v with _ | z
    · rw [transitionWalkAux_succ_of_none H σ fuel' huv h]; exact followsWalk_singleton H σ huv
    · have hvz : H.Adj v z := (transitionNext_adj h).1
      rw [transitionWalkAux_succ_of_some H σ fuel' huv h hvz]
      obtain ⟨tail, htail⟩ := transitionWalkAux_exists_cons_tail H σ fuel' hvz
      have hih := ih hvz
      dsimp only
      rw [htail] at hih ⊢
      exact ⟨h, hih⟩

private lemma transitionWalkAux_stabilize (H : SimpleGraph V)
    (σ : {v : V // (H.neighborSet v).ncard = 3} → Fin 2) {f₁ f₂ : ℕ} (hf : f₁ ≤ f₂)
    {u v : V} (huv : H.Adj u v) (hlen : (transitionWalkAux H σ f₁ u v huv).2.length ≤ f₁) :
    transitionWalkAux H σ f₁ u v huv = transitionWalkAux H σ f₂ u v huv := by
  induction f₁ generalizing f₂ u v with
  | zero =>
    obtain ⟨tail, htail⟩ := transitionWalkAux_exists_cons_tail H σ 0 huv
    rw [htail, Walk.length_cons] at hlen
    omega
  | succ f₁ ih =>
    obtain ⟨f₂', rfl⟩ : ∃ f₂', f₂ = f₂' + 1 := ⟨f₂ - 1, by omega⟩
    rcases h : transitionNext H σ u v with _ | z
    · rw [transitionWalkAux_succ_of_none H σ f₁ huv h,
        transitionWalkAux_succ_of_none H σ f₂' huv h]
    · have hvz : H.Adj v z := (transitionNext_adj h).1
      rw [transitionWalkAux_succ_of_some H σ f₁ huv h hvz] at hlen
      rw [Walk.length_cons] at hlen
      have hlen' : (transitionWalkAux H σ f₁ v z hvz).2.length ≤ f₁ :=
        Nat.le_of_succ_le_succ hlen
      have heq := ih (f₂ := f₂') (by omega) hvz hlen'
      rw [transitionWalkAux_succ_of_some H σ f₁ huv h hvz,
        transitionWalkAux_succ_of_some H σ f₂' huv h hvz, heq]

private lemma transitionWalkAux_terminal_none (H : SimpleGraph V)
    (σ : {v : V // (H.neighborSet v).ncard = 3} → Fin 2) {fuel : ℕ} {u v : V}
    (huv : H.Adj u v) (hlen : (transitionWalkAux H σ fuel u v huv).2.length ≤ fuel) :
    ∃ x : V, H.Adj x (transitionWalkAux H σ fuel u v huv).1 ∧
      transitionNext H σ x (transitionWalkAux H σ fuel u v huv).1 = none := by
  induction fuel generalizing u v with
  | zero =>
    obtain ⟨tail, htail⟩ := transitionWalkAux_exists_cons_tail H σ 0 huv
    rw [htail, Walk.length_cons] at hlen
    omega
  | succ fuel' ih =>
    rcases h : transitionNext H σ u v with _ | z
    · rw [transitionWalkAux_succ_of_none H σ fuel' huv h]
      exact ⟨u, huv, h⟩
    · have hvz : H.Adj v z := (transitionNext_adj h).1
      rw [transitionWalkAux_succ_of_some H σ fuel' huv h hvz] at hlen ⊢
      have hlen' : (transitionWalkAux H σ fuel' v z hvz).2.length ≤ fuel' := by simpa using hlen
      exact ih hvz hlen'

private lemma mem_edges_transitionWalkAux_iff (H : SimpleGraph V)
    (σ : {v : V // (H.neighborSet v).ncard = 3} → Fin 2) (fuel : ℕ) {u v : V}
    (huv : H.Adj u v) {e : Sym2 V} :
    e ∈ (transitionWalkAux H σ fuel u v huv).2.edges ↔
      ∃ j < (transitionWalkAux H σ fuel u v huv).2.length,
        ∃ c : {b : V × V // H.Adj b.1 b.2},
          transitionBranchAt H σ ⟨(u, v), huv⟩ j = some c ∧ s(c.1.1, c.1.2) = e := by
  induction fuel generalizing u v with
  | zero =>
    simp only [transitionWalkAux, Walk.edges_cons, Walk.edges_nil, List.mem_singleton,
      Walk.length_cons, Walk.length_nil, zero_add, Nat.lt_one_iff]
    refine ⟨fun h ↦ ⟨0, rfl, ⟨(u, v), huv⟩, rfl, h.symm⟩, fun ⟨j, hj, c, hc, hce⟩ ↦ ?_⟩
    subst hj
    simp only [transitionBranchAt_zero, Option.some.injEq] at hc
    subst hc
    exact hce.symm
  | succ fuel' ih =>
    rcases h : transitionNext H σ u v with _ | z
    · rw [transitionWalkAux_succ_of_none H σ fuel' huv h]
      simp only [Walk.edges_cons, Walk.edges_nil, List.mem_singleton, Walk.length_cons,
        Walk.length_nil, zero_add, Nat.lt_one_iff]
      refine ⟨fun h ↦ ⟨0, rfl, ⟨(u, v), huv⟩, rfl, h.symm⟩, fun ⟨j, hj, c, hc, hce⟩ ↦ ?_⟩
      subst hj
      simp only [transitionBranchAt_zero, Option.some.injEq] at hc
      subst hc
      exact hce.symm
    · have hvz : H.Adj v z := (transitionNext_adj h).1
      have hstep : transitionStep H σ ⟨(u, v), huv⟩ = some ⟨(v, z), hvz⟩ := by simp [h]
      rw [transitionWalkAux_succ_of_some H σ fuel' huv h hvz]
      dsimp only
      rw [Walk.edges_cons, List.mem_cons, Walk.length_cons, ih hvz]
      constructor
      · rintro (rfl | ⟨j, hj, c, hc, hce⟩)
        · exact ⟨0, by omega, ⟨(u, v), huv⟩, rfl, rfl⟩
        · refine ⟨j + 1, by omega, c, ?_, hce⟩
          rwa [transitionBranchAt_succ_of_some σ hstep]
      · rintro ⟨j, hj, c, hc, hce⟩
        cases j with
        | zero =>
          simp only [transitionBranchAt_zero, Option.some.injEq] at hc
          subst hc
          exact Or.inl hce.symm
        | succ j' =>
          rw [transitionBranchAt_succ_of_some σ hstep] at hc
          exact Or.inr ⟨j', by omega, c, hc, hce⟩

/-- The terminal vertex reached by following `σ` starting at directed edge `(u, v)`. -/
noncomputable def transitionEndpoint (H : SimpleGraph V)
    (σ : {v : V // (H.neighborSet v).ncard = 3} → Fin 2) {u v : V} (huv : H.Adj u v) : V :=
  (transitionWalkAux H σ (Nat.card V) u v huv).1

/-- The deterministic transition walk in `H` starting with directed edge `(u, v)` under `σ`. -/
noncomputable def transitionWalk (H : SimpleGraph V)
    (σ : {v : V // (H.neighborSet v).ncard = 3} → Fin 2) {u v : V} (huv : H.Adj u v) :
    H.Walk u (transitionEndpoint H σ huv) :=
  (transitionWalkAux H σ (Nat.card V) u v huv).2

/-- The list of undirected edges traversed by `transitionWalk H σ huv`. -/
noncomputable def transitionEdges (H : SimpleGraph V)
    (σ : {v : V // (H.neighborSet v).ncard = 3} → Fin 2) {u v : V} (huv : H.Adj u v) :
    List (Sym2 V) :=
  (transitionWalk H σ huv).edges

/-- Definitional characterization of `transitionEdges`. -/
theorem transitionEdges_def (H : SimpleGraph V)
    (σ : {v : V // (H.neighborSet v).ncard = 3} → Fin 2) {u v : V} (huv : H.Adj u v) :
    transitionEdges H σ huv = (transitionWalk H σ huv).edges := by rfl

section WalkProperties

variable {H : SimpleGraph V} (σ : {v : V // (H.neighborSet v).ncard = 3} → Fin 2)
  {u v : V} (huv : H.Adj u v)

/-- Every deterministic transition walk follows the rule `σ`. -/
theorem followsWalk_transitionWalk : FollowsWalk H σ (transitionWalk H σ huv) :=
  transitionWalkAux_followsWalk H σ (Nat.card V) huv

/-- In a tree `H`, every deterministic transition walk is a simple path. -/
theorem transitionWalk_isPath (hH : H.IsTree) : (transitionWalk H σ huv).IsPath :=
  (followsWalk_transitionWalk σ huv).isPath hH

/-- In a tree `H`, `transitionWalk H σ huv` coincides with `hH.uniquePath`. -/
theorem transitionWalk_eq_uniquePath (hH : H.IsTree) :
    transitionWalk H σ huv = hH.uniquePath u (transitionEndpoint H σ huv) :=
  hH.uniquePath_eq_of_isPath (transitionWalk_isPath σ huv hH)

/-- Every deterministic transition walk has length at least `1`. -/
theorem transitionWalk_length_pos : 1 ≤ (transitionWalk H σ huv).length := by
  obtain ⟨tail, htail⟩ := transitionWalkAux_exists_cons_tail H σ (Nat.card V) huv
  change 1 ≤ (transitionWalkAux H σ (Nat.card V) u v huv).2.length
  rw [htail, Walk.length_cons]
  omega

/-- Every deterministic transition walk is non-nil. -/
theorem transitionWalk_not_nil : ¬(transitionWalk H σ huv).Nil := by
  intro hnil
  have := transitionWalk_length_pos σ huv
  rw [Walk.length_eq_zero_iff.mpr hnil] at this
  omega

/-- The second vertex of `transitionWalk H σ huv` is `v`. -/
@[simp]
theorem transitionWalk_snd : (transitionWalk H σ huv).snd = v := by
  obtain ⟨tail, htail⟩ := transitionWalkAux_exists_cons_tail H σ (Nat.card V) huv
  change (transitionWalkAux H σ (Nat.card V) u v huv).2.snd = v
  rw [htail, Walk.snd_cons]

/-- The vertex `v` belongs to the support of `transitionWalk H σ huv`. -/
theorem snd_mem_support_transitionWalk : v ∈ (transitionWalk H σ huv).support := by
  obtain ⟨tail, htail⟩ := transitionWalkAux_exists_cons_tail H σ (Nat.card V) huv
  change v ∈ (transitionWalkAux H σ (Nat.card V) u v huv).2.support
  rw [htail, Walk.support_cons, List.mem_cons]
  exact Or.inr tail.start_mem_support

/-- In a tree `H`, `u` does not lie on `hH.uniquePath v (transitionEndpoint H σ huv)`. -/
theorem fst_notMem_support_uniquePath_snd_transitionEndpoint (hH : H.IsTree) :
    u ∉ (hH.uniquePath v (transitionEndpoint H σ huv)).support := by
  obtain ⟨tail, htail⟩ := transitionWalkAux_exists_cons_tail H σ (Nat.card V) huv
  have hp : (transitionWalk H σ huv).IsPath := transitionWalk_isPath σ huv hH
  change (transitionWalkAux H σ (Nat.card V) u v huv).2.IsPath at hp
  rw [htail, Walk.cons_isPath_iff] at hp
  have huniq : tail = hH.uniquePath v (transitionEndpoint H σ huv) :=
    hH.uniquePath_eq_of_isPath hp.1
  rw [← huniq]
  exact hp.2

/-- In a tree `H`, `transitionEndpoint H σ huv ≠ u`. -/
theorem transitionEndpoint_ne_fst (hH : H.IsTree) : transitionEndpoint H σ huv ≠ u := by
  intro heq
  have hmem := (hH.uniquePath v (transitionEndpoint H σ huv)).end_mem_support
  have hmem' : u ∈ (hH.uniquePath v (transitionEndpoint H σ huv)).support :=
    (congrArg (· ∈ (hH.uniquePath v (transitionEndpoint H σ huv)).support) heq).mp hmem
  exact fst_notMem_support_uniquePath_snd_transitionEndpoint σ huv hH hmem'

/-- The penultimate vertex of `transitionWalk H σ huv` is adjacent to `transitionEndpoint`. -/
theorem adj_penultimate_transitionWalk :
    H.Adj (transitionWalk H σ huv).penultimate (transitionEndpoint H σ huv) :=
  Walk.adj_penultimate (transitionWalk_not_nil σ huv)

private lemma transitionWalk_length_le_natCard [Finite V] (hH : H.IsTree) :
    (transitionWalk H σ huv).length ≤ Nat.card V := by
  classical
  have hfinV : Fintype V := Fintype.ofFinite V
  have hlt := (transitionWalk_isPath σ huv hH).length_lt
  rw [← Nat.card_eq_fintype_card] at hlt
  exact Nat.le_of_lt hlt

/-- When `transitionNext H σ u v = none`, the transition walk terminates immediately at `v`. -/
@[simp]
theorem transitionEndpoint_of_none [Finite V] (hH : H.IsTree)
    (hnone : transitionNext H σ u v = none) : transitionEndpoint H σ huv = v := by
  have : Nonempty V := hH.connected.nonempty
  have hpos : 0 < Nat.card V := Nat.card_pos
  obtain ⟨k, hk⟩ : ∃ k, Nat.card V = k + 1 := ⟨Nat.card V - 1, by omega⟩
  rw [transitionEndpoint, hk, transitionWalkAux_succ_of_none H σ k huv hnone]

/-- When `transitionNext H σ u v = none`, `transitionWalk` consists of `[s(u, v)]`. -/
@[simp]
theorem transitionWalk_edges_of_none [Finite V] (hH : H.IsTree)
    (hnone : transitionNext H σ u v = none) :
    (transitionWalk H σ huv).edges = [s(u, v)] := by
  have : Nonempty V := hH.connected.nonempty
  have hpos : 0 < Nat.card V := Nat.card_pos
  obtain ⟨k, hk⟩ : ∃ k, Nat.card V = k + 1 := ⟨Nat.card V - 1, by omega⟩
  change (transitionWalkAux H σ (Nat.card V) u v huv).2.edges = [s(u, v)]
  rw [hk, transitionWalkAux_succ_of_none H σ k huv hnone]
  rfl

/-- When `transitionNext H σ u v = none`, `transitionWalk` has support `[u, v]`. -/
@[simp]
theorem transitionWalk_support_of_none [Finite V] (hH : H.IsTree)
    (hnone : transitionNext H σ u v = none) :
    (transitionWalk H σ huv).support = [u, v] := by
  have : Nonempty V := hH.connected.nonempty
  have hpos : 0 < Nat.card V := Nat.card_pos
  obtain ⟨k, hk⟩ : ∃ k, Nat.card V = k + 1 := ⟨Nat.card V - 1, by omega⟩
  change (transitionWalkAux H σ (Nat.card V) u v huv).2.support = [u, v]
  rw [hk, transitionWalkAux_succ_of_none H σ k huv hnone]
  rfl

/-- When `transitionNext H σ u v = none`, `transitionWalk` has length `1`. -/
@[simp]
theorem transitionWalk_length_of_none [Finite V] (hH : H.IsTree)
    (hnone : transitionNext H σ u v = none) : (transitionWalk H σ huv).length = 1 := by
  rw [← Walk.length_edges, transitionWalk_edges_of_none σ huv hH hnone]
  rfl

private lemma transitionWalkAux_unfold_some [Finite V] (hH : H.IsTree) {z : V}
    (hsome : transitionNext H σ u v = some z) (hvz : H.Adj v z) :
    transitionWalkAux H σ (Nat.card V) u v huv =
      let res := transitionWalkAux H σ (Nat.card V) v z hvz
      ⟨res.1, .cons huv res.2⟩ := by
  classical
  have hfinV : Fintype V := Fintype.ofFinite V
  have : Nonempty V := hH.connected.nonempty
  have hpos : 0 < Nat.card V := Nat.card_pos
  obtain ⟨k, hk⟩ : ∃ k, Nat.card V = k + 1 := ⟨Nat.card V - 1, by omega⟩
  have hstab : transitionWalkAux H σ k v z hvz =
      transitionWalkAux H σ (Nat.card V) v z hvz := by
    by_contra hne
    have hlt_k : k < (transitionWalkAux H σ k v z hvz).2.length := by
      by_contra hle
      exact hne (transitionWalkAux_stabilize H σ (by omega) hvz (Nat.le_of_not_lt hle))
    have hpath_k : (transitionWalkAux H σ k v z hvz).2.IsPath :=
      (transitionWalkAux_followsWalk H σ k hvz).isPath hH
    have hk_lt : (transitionWalkAux H σ k v z hvz).2.length < Nat.card V := by
      simpa [Nat.card_eq_fintype_card] using hpath_k.length_lt
    omega
  conv_lhs => rw [hk, transitionWalkAux_succ_of_some H σ k huv hsome hvz]
  dsimp only
  rw [hstab]

private lemma walk_snd_eq_copy {a : V} {p q : Σ w : V, H.Walk a w} (hpq : p = q)
    (h1 : p.1 = q.1) : p.2 = q.2.copy rfl h1.symm := by
  subst hpq
  simp

/-- When `transitionNext H σ u v = some z`, `transitionEndpoint` shifts to `(v, z)`. -/
theorem transitionEndpoint_of_some [Finite V] (hH : H.IsTree) {z : V}
    (hsome : transitionNext H σ u v = some z) (hvz : H.Adj v z) :
    transitionEndpoint H σ huv = transitionEndpoint H σ hvz := by
  rw [transitionEndpoint, transitionEndpoint,
    transitionWalkAux_unfold_some σ huv hH hsome hvz]

/-- When `transitionNext H σ u v = some z`, `transitionWalk` prepends `huv` to the walk from
`(v, z)`. -/
theorem transitionWalk_eq_copy_cons_of_some [Finite V] (hH : H.IsTree) {z : V}
    (hsome : transitionNext H σ u v = some z) (hvz : H.Adj v z) :
    transitionWalk H σ huv =
      (Walk.cons huv (transitionWalk H σ hvz)).copy rfl
        (transitionEndpoint_of_some σ huv hH hsome hvz).symm :=
  walk_snd_eq_copy (transitionWalkAux_unfold_some σ huv hH hsome hvz)
    (transitionEndpoint_of_some σ huv hH hsome hvz)

/-- When `transitionNext H σ u v = some z`, the edge list of `transitionWalk` prepends
`s(u, v)`. -/
@[simp]
theorem transitionWalk_edges_of_some [Finite V] (hH : H.IsTree) {z : V}
    (hsome : transitionNext H σ u v = some z) (hvz : H.Adj v z) :
    (transitionWalk H σ huv).edges = s(u, v) :: (transitionWalk H σ hvz).edges := by
  rw [transitionWalk_eq_copy_cons_of_some σ huv hH hsome hvz, Walk.edges_copy, Walk.edges_cons]

/-- When `transitionNext H σ u v = some z`, the support of `transitionWalk` prepends `u`. -/
@[simp]
theorem transitionWalk_support_of_some [Finite V] (hH : H.IsTree) {z : V}
    (hsome : transitionNext H σ u v = some z) (hvz : H.Adj v z) :
    (transitionWalk H σ huv).support = u :: (transitionWalk H σ hvz).support := by
  rw [transitionWalk_eq_copy_cons_of_some σ huv hH hsome hvz, Walk.support_copy, Walk.support_cons]

/-- When `transitionNext H σ u v = some z`, the length of `transitionWalk` increases by `1`. -/
@[simp]
theorem transitionWalk_length_of_some [Finite V] (hH : H.IsTree) {z : V}
    (hsome : transitionNext H σ u v = some z) (hvz : H.Adj v z) :
    (transitionWalk H σ huv).length = (transitionWalk H σ hvz).length + 1 := by
  rw [transitionWalk_eq_copy_cons_of_some σ huv hH hsome hvz, Walk.length_copy, Walk.length_cons]

/-- The terminal vertex `transitionEndpoint H σ huv` never has degree three in `H`. -/
theorem ncard_neighborSet_transitionEndpoint_ne_three [Finite V] (hH : H.IsTree) :
    (H.neighborSet (transitionEndpoint H σ huv)).ncard ≠ 3 := by
  have hlen : (transitionWalk H σ huv).length ≤ Nat.card V :=
    transitionWalk_length_le_natCard σ huv hH
  obtain ⟨x, hxadj, hxnone⟩ := transitionWalkAux_terminal_none H σ huv hlen
  rcases transitionNext_eq_none_iff.mp hxnone with hdeg | hnadj
  · exact hdeg
  · exact (hnadj hxadj.symm).elim

/-- If every vertex of `H` has degree at most three, then the terminal vertex
`transitionEndpoint H σ huv` has degree strictly less than three. -/
theorem ncard_neighborSet_transitionEndpoint_lt_three [Finite V] (hH : H.IsTree)
    (hdeg : ∀ x : V, (H.neighborSet x).ncard ≤ 3) :
    (H.neighborSet (transitionEndpoint H σ huv)).ncard < 3 := by
  have hne := ncard_neighborSet_transitionEndpoint_ne_three σ huv hH
  have hle := hdeg (transitionEndpoint H σ huv)
  omega

/-- An undirected edge `e` lies on `transitionWalk H σ huv` iff some `j < length` iterated
branch `transitionBranchAt H σ ⟨(u, v), huv⟩ j` realizes an orientation of `e`. -/
theorem mem_edges_transitionWalk_iff_exists_transitionBranchAt {e : Sym2 V} :
    e ∈ (transitionWalk H σ huv).edges ↔
      ∃ j < (transitionWalk H σ huv).length,
        ∃ c : {b : V × V // H.Adj b.1 b.2},
          transitionBranchAt H σ ⟨(u, v), huv⟩ j = some c ∧ s(c.1.1, c.1.2) = e :=
  mem_edges_transitionWalkAux_iff H σ (Nat.card V) huv

end WalkProperties

/-- If every transition walk of `(H, σ)` has length at most `L`, then at most `2 * L` directed
edges of `H` traverse any given undirected edge `e ∈ H.edgeSet`. -/
theorem ncard_directedEdges_mem_transitionWalk_le [Finite V] {H : SimpleGraph V}
    (σ : {v : V // (H.neighborSet v).ncard = 3} → Fin 2) {L : ℕ}
    (hlen : ∀ ⦃u v : V⦄ (huv : H.Adj u v), (transitionWalk H σ huv).length ≤ L)
    {e : Sym2 V} (he : e ∈ H.edgeSet) :
    {b : {b : V × V // H.Adj b.1 b.2} | e ∈ (transitionWalk H σ b.2).edges}.ncard ≤ 2 * L := by
  classical
  have hfinV : Fintype V := Fintype.ofFinite V
  induction e using Sym2.ind with | _ x y =>
  have hxy : H.Adj x y := he
  let c₁ : {b : V × V // H.Adj b.1 b.2} := ⟨(x, y), hxy⟩
  let c₂ : {b : V × V // H.Adj b.1 b.2} := ⟨(y, x), hxy.symm⟩
  let S₁ : Set {b : V × V // H.Adj b.1 b.2} :=
    {b | ∃ j : Fin L, transitionBranchAt H σ b j.1 = some c₁}
  let S₂ : Set {b : V × V // H.Adj b.1 b.2} :=
    {b | ∃ j : Fin L, transitionBranchAt H σ b j.1 = some c₂}
  have hsub : {b : {b : V × V // H.Adj b.1 b.2} |
      s(x, y) ∈ (transitionWalk H σ b.2).edges} ⊆ S₁ ∪ S₂ := by
    intro b hb
    obtain ⟨j, hj, c, hc, hce⟩ :=
      (mem_edges_transitionWalk_iff_exists_transitionBranchAt σ b.2).mp hb
    have hjL : j < L := Nat.lt_of_lt_of_le hj (hlen b.2)
    rcases Sym2.eq_iff.mp hce with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact Or.inl ⟨⟨j, hjL⟩, (Subtype.ext (Prod.ext hx hy) : c = c₁) ▸ hc⟩
    · exact Or.inr ⟨⟨j, hjL⟩, (Subtype.ext (Prod.ext hx hy) : c = c₂) ▸ hc⟩
  have hcard_target : ∀ c : {b : V × V // H.Adj b.1 b.2},
      {b : {b : V × V // H.Adj b.1 b.2} |
        ∃ j : Fin L, transitionBranchAt H σ b j.1 = some c}.ncard ≤ L := by
    intro c
    let f : {b : {b : V × V // H.Adj b.1 b.2} |
        ∃ j : Fin L, transitionBranchAt H σ b j.1 = some c} → Fin L :=
      fun b ↦ Classical.choose b.2
    have hf_inj : Function.Injective f := by
      intro b₁ b₂ hfeq
      have hb₁ := Classical.choose_spec b₁.2
      have hb₂ := Classical.choose_spec b₂.2
      change transitionBranchAt H σ b₁.1 (f b₁).1 = some c at hb₁
      change transitionBranchAt H σ b₂.1 (f b₂).1 = some c at hb₂
      rw [hfeq] at hb₁
      exact Subtype.ext (transitionBranchAt_unique_pred σ hb₁ hb₂)
    have hnat := Nat.card_le_card_of_injective f hf_inj
    rwa [Nat.card_coe_set_eq, Nat.card_fin] at hnat
  calc
    {b : {b : V × V // H.Adj b.1 b.2} | s(x, y) ∈ (transitionWalk H σ b.2).edges}.ncard
      ≤ (S₁ ∪ S₂).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ S₁.ncard + S₂.ncard := Set.ncard_union_le S₁ S₂
    _ ≤ L + L := Nat.add_le_add (hcard_target c₁) (hcard_target c₂)
    _ = 2 * L := (two_mul L).symm

end TransitionWalk

/-! ### 5. Existence of Short Transition Systems (`lem:short-transition`) -/

section ShortTransitionTheorem

variable {V : Type*}

private lemma card_followsWalk_mul_pow_le [Finite V] {H : SimpleGraph V} {a b : V}
    (p : H.Walk a b) (hp : p.IsPath) {m : ℕ} (hm : p.length = m + 1) :
    Nat.card {σ : {v : V // (H.neighborSet v).ncard = 3} → Fin 2 // FollowsWalk H σ p} *
        2 ^ m ≤
      Nat.card ({v : V // (H.neighborSet v).ncard = 3} → Fin 2) := by
  classical
  have hfinV : Fintype V := Fintype.ofFinite V
  let Deg3 := {v : V // (H.neighborSet v).ncard = 3}
  let Choice := Deg3 → Fin 2
  by_cases hne : Nonempty {σ : Choice // FollowsWalk H σ p}
  · obtain ⟨⟨σ₀, hσ₀⟩⟩ := hne
    have hv_deg : ∀ i : Fin m, (H.neighborSet (p.getVert (i.1 + 1))).ncard = 3 := fun i ↦ by
      have hnext := transitionNext_getVert_of_followsWalk hσ₀ (j := i.1) (by omega)
      exact ncard_neighborSet_eq_three_of_transitionNext_eq_some hnext
    let d : Fin m → Deg3 := fun i ↦ ⟨p.getVert (i.1 + 1), hv_deg i⟩
    have hd_inj : Function.Injective d := by
      intro i₁ i₂ heq
      have hval : p.getVert (i₁.1 + 1) = p.getVert (i₂.1 + 1) := congrArg Subtype.val heq
      have hidx := ((Walk.IsPath.getVert_injOn_iff p).mpr hp)
        (show i₁.1 + 1 ≤ p.length by omega) (show i₂.1 + 1 ≤ p.length by omega) hval
      exact Fin.ext (by omega)
    have hpin : ∀ (σ : Choice), FollowsWalk H σ p → ∀ i : Fin m, σ (d i) = σ₀ (d i) :=
      fun σ hσ i ↦ choice_eq_of_transitionNext_eq_some
        (transitionNext_getVert_of_followsWalk hσ (j := i.1) (by omega))
        (transitionNext_getVert_of_followsWalk hσ₀ (j := i.1) (by omega)) (hv_deg i)
    let Φ : {σ : Choice // FollowsWalk H σ p} × (Fin m → Fin 2) → Choice :=
      fun ⟨σ, f⟩ v ↦ if h : ∃ i : Fin m, d i = v then f (Classical.choose h) else σ.1 v
    have hΦ_inj : Function.Injective Φ := by
      rintro ⟨⟨σ₁, hσ₁⟩, f₁⟩ ⟨⟨σ₂, hσ₂⟩, f₂⟩ heq
      have hf : f₁ = f₂ := by
        funext i
        have hdi : ∃ j : Fin m, d j = d i := ⟨i, rfl⟩
        have hch : Classical.choose hdi = i := hd_inj (Classical.choose_spec hdi)
        simpa only [Φ, hdi, ↓reduceDIte, hch] using congrFun heq (d i)
      have hσ : σ₁ = σ₂ := by
        funext v
        by_cases hv : ∃ i : Fin m, d i = v
        · obtain ⟨i, rfl⟩ := hv
          exact (hpin σ₁ hσ₁ i).trans (hpin σ₂ hσ₂ i).symm
        · simpa only [Φ, hv, ↓reduceDIte] using congrFun heq v
      subst hf
      exact congrArg (fun x ↦ (x, f₁)) (Subtype.ext hσ)
    have hle := Nat.card_le_card_of_injective Φ hΦ_inj
    rw [Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_fin] at hle
    exact hle
  · have : IsEmpty {σ : Choice // FollowsWalk H σ p} := not_nonempty_iff.mp hne
    simp

private lemma sq_lt_pow_two_clog (N : ℕ) : N * N < 2 ^ (2 * Nat.clog 2 (N + 1)) := by
  have h1 : N * N < (N + 1) * (N + 1) := by
    rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega
  have h2 : N + 1 ≤ 2 ^ Nat.clog 2 (N + 1) := Nat.le_pow_clog (by decide) (N + 1)
  have h3 : (N + 1) * (N + 1) ≤ 2 ^ Nat.clog 2 (N + 1) * 2 ^ Nat.clog 2 (N + 1) :=
    Nat.mul_le_mul h2 h2
  have hpow : 2 ^ Nat.clog 2 (N + 1) * 2 ^ Nat.clog 2 (N + 1) =
      2 ^ (2 * Nat.clog 2 (N + 1)) := by
    rw [← pow_add, two_mul]
  exact lt_of_lt_of_le h1 (h3.trans_eq hpow)

private lemma ne_of_isPath_pos {H : SimpleGraph V} {a c : V} {p : H.Walk a c} (hp : p.IsPath)
    (hlen : 0 < p.length) : a ≠ c := by
  rintro rfl
  rw [Walk.length_eq_zero_iff.mpr (Walk.isPath_iff_nil.mp hp)] at hlen
  omega

/-- Every finite tree `H` admits a rotational cyclic-order choice `σ` such that every walk
following `σ` has length at most `2 * Nat.clog 2 (Nat.card V + 1)`. -/
theorem exists_cyclicOrderChoice_forall_followsWalk_length_le [Finite V] {H : SimpleGraph V}
    (hH : H.IsTree) :
    ∃ σ : {v : V // (H.neighborSet v).ncard = 3} → Fin 2,
      ∀ ⦃a b : V⦄ (w : H.Walk a b), FollowsWalk H σ w →
        w.length ≤ 2 * Nat.clog 2 (Nat.card V + 1) := by
  classical
  have hfinV : Fintype V := Fintype.ofFinite V
  let Deg3 := {v : V // (H.neighborSet v).ncard = 3}
  let Choice := Deg3 → Fin 2
  let L := 2 * Nat.clog 2 (Nat.card V + 1)
  let ℓ := L + 1
  let badPairs : Finset (V × V) :=
    Finset.univ.filter fun q : V × V ↦ q.1 ≠ q.2 ∧ (hH.uniquePath q.1 q.2).length = ℓ
  let badChoicesFor : V × V → Finset Choice := fun q ↦
    Finset.univ.filter fun σ : Choice ↦ FollowsWalk H σ (hH.uniquePath q.1 q.2)
  let badChoices : Finset Choice := badPairs.biUnion badChoicesFor
  have hpair_card : ∀ q ∈ badPairs,
      (badChoicesFor q).card * 2 ^ L ≤ Fintype.card Choice := by
    intro q hq
    rw [Finset.mem_filter] at hq
    have hmul := card_followsWalk_mul_pow_le (hH.uniquePath q.1 q.2)
      (hH.uniquePath_isPath q.1 q.2) hq.2.2
    have hsub : (badChoicesFor q).card =
        Nat.card {σ : Choice // FollowsWalk H σ (hH.uniquePath q.1 q.2)} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rwa [hsub, ← Nat.card_eq_fintype_card]
  have hsum_card : badChoices.card * 2 ^ L ≤ badPairs.card * Fintype.card Choice := by
    calc
      badChoices.card * 2 ^ L ≤ (∑ q ∈ badPairs, (badChoicesFor q).card) * 2 ^ L :=
        Nat.mul_le_mul_right _ Finset.card_biUnion_le
      _ = ∑ q ∈ badPairs, (badChoicesFor q).card * 2 ^ L := Finset.sum_mul ..
      _ ≤ ∑ _q ∈ badPairs, Fintype.card Choice := Finset.sum_le_sum hpair_card
      _ = badPairs.card * Fintype.card Choice := by simp
  have hbadPairs_lt : badPairs.card < 2 ^ L := by
    have hle : badPairs.card ≤ Fintype.card (V × V) := by
      simpa using Finset.card_le_univ badPairs
    have hcard_vv : Fintype.card (V × V) = Nat.card V * Nat.card V := by
      rw [Fintype.card_prod, Nat.card_eq_fintype_card]
    exact lt_of_le_of_lt (hle.trans_eq hcard_vv) (sq_lt_pow_two_clog (Nat.card V))
  have hlt_total : badChoices.card * 2 ^ L < Fintype.card Choice * 2 ^ L := by
    have hpos : 0 < Fintype.card Choice := Fintype.card_pos
    have hmul_lt := Nat.mul_lt_mul_of_pos_right hbadPairs_lt hpos
    rw [mul_comm (2 ^ L) (Fintype.card Choice)] at hmul_lt
    exact lt_of_le_of_lt hsum_card hmul_lt
  have hbad_lt : badChoices.card < (Finset.univ : Finset Choice).card := by
    rw [Finset.card_univ]
    exact Nat.lt_of_mul_lt_mul_right hlt_total
  obtain ⟨σ, -, hσ_not_bad⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad_lt
  refine ⟨σ, fun a b w hw ↦ ?_⟩
  by_contra hgt
  have hge : ℓ ≤ w.length := by omega
  let c := (walkTake w ℓ).1
  let p : H.Walk a c := (walkTake w ℓ).2
  have hp_len : p.length = ℓ := by
    rw [walkTake_length]
    exact Nat.min_eq_left hge
  have hp_follows : FollowsWalk H σ p := followsWalk_walkTake w ℓ hw
  have hp_path : p.IsPath := hp_follows.isPath hH
  have huniq : p = hH.uniquePath a c := hH.uniquePath_eq_of_isPath hp_path
  have hac : a ≠ c := ne_of_isPath_pos hp_path (by omega)
  have hmem_pairs : (a, c) ∈ badPairs := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hac, ?_⟩
    rw [← huniq, hp_len]
  have hmem_for : σ ∈ badChoicesFor (a, c) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rwa [← huniq]
  exact hσ_not_bad (Finset.mem_biUnion.mpr ⟨(a, c), hmem_pairs, hmem_for⟩)

/-- **Short transition lemma**: every finite tree `H` on
`N = Nat.card V` vertices with maximum degree at most three admits a rotational cyclic-order
choice `σ` such that every deterministic transition walk has length at most
`2 * Nat.clog 2 (N + 1)` internal edges. -/
theorem exists_short_transition [Finite V] {H : SimpleGraph V} (hH : H.IsTree)
    (_hdeg : ∀ v : V, (H.neighborSet v).ncard ≤ 3) :
    ∃ σ : {v : V // (H.neighborSet v).ncard = 3} → Fin 2,
      ∀ ⦃u v : V⦄ (huv : H.Adj u v),
        (transitionWalk H σ huv).length ≤ 2 * Nat.clog 2 (Nat.card V + 1) := by
  obtain ⟨σ, hσ⟩ := exists_cyclicOrderChoice_forall_followsWalk_length_le hH
  exact ⟨σ, fun u v huv ↦ hσ (transitionWalk H σ huv) (followsWalk_transitionWalk σ huv)⟩

/-- Bundled short-transition corollary giving simultaneously the length bound on `transitionEdges`,
the `< 3` degree bound at every terminal endpoint, and the `2 * L` load bound on directed
branches traversing any edge of `H`. -/
theorem exists_short_transition_with_load [Finite V] {H : SimpleGraph V} (hH : H.IsTree)
    (hdeg : ∀ v : V, (H.neighborSet v).ncard ≤ 3) :
    ∃ σ : {v : V // (H.neighborSet v).ncard = 3} → Fin 2,
      (∀ ⦃u v : V⦄ (huv : H.Adj u v),
        (transitionEdges H σ huv).length ≤ 2 * Nat.clog 2 (Nat.card V + 1)) ∧
      (∀ ⦃u v : V⦄ (huv : H.Adj u v),
        (H.neighborSet (transitionEndpoint H σ huv)).ncard < 3) ∧
      (∀ ⦃e : Sym2 V⦄, e ∈ H.edgeSet →
        {b : {b : V × V // H.Adj b.1 b.2} | e ∈ transitionEdges H σ b.2}.ncard ≤
          2 * (2 * Nat.clog 2 (Nat.card V + 1))) := by
  obtain ⟨σ, hlen⟩ := exists_short_transition hH hdeg
  refine ⟨σ, fun u v huv ↦ ?_, fun u v huv ↦ ?_, fun e he ↦ ?_⟩
  · rw [transitionEdges_def, Walk.length_edges]
    exact hlen huv
  · exact ncard_neighborSet_transitionEndpoint_lt_three σ huv hH hdeg
  · exact ncard_directedEdges_mem_transitionWalk_le σ hlen he

end ShortTransitionTheorem

end Papers.arxiv_2606_06905
