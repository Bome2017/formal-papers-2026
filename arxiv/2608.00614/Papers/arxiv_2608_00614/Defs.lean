module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Long Duc Nguyen, Tuyen Van Kieu, Khanh Van
   To, "Compact SAT and MaxSAT Encodings for Business-to-Business Meeting Scheduling with
   Idle-Time Balancing", arXiv:2608.00614, https://arxiv.org/abs/2608.00614. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.Digraph.Connectivity
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Logic.Relation
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# B2B Meeting Scheduling: Problem Definition, Idle-Time Objective, and Precedence Closure

This module formalizes Section 3 and the precedence-closure theory of Section 4.3 of
Long Duc Nguyen, Tuyen Van Kieu, and Khanh Van To, *Compact SAT and MaxSAT Encodings for
Business-to-Business Meeting Scheduling with Idle-Time Balancing* (`arXiv:2608.00614`).

## Main definitions

* `B2BInstance`: a business-to-business meeting scheduling instance `(M, P, h, K, π, D⁰, E)`.
* `B2BInstance.IsFeasibleOn`, `B2BInstance.IsFeasible`: schedule feasibility conditions
  (`eq:participant`, `eq:capacity`, `eq:precedence`).
* `B2BInstance.firstSlot`, `B2BInstance.lastSlot`, `B2BInstance.internalIdle`: participant
  span endpoints and internal idle-slot counts `I_p(S)` (`eq:internal-idle`).
* `B2BInstance.idleRange`, `B2BInstance.aggregateIdle`: idle-time range objective `Δ_I(S)`
  (`eq:idle-range`) and aggregate idle time `I_Σ(S)`.
* `PrecRel`, `B2BInstance.directRelations`, `B2BInstance.closureRelations`: direct precedence
  triples `R_E` and longest-path transitive closure triples `R_{E*}`.

## Main results

* `B2BInstance.capacity_iff_extendableToLocations`: equivalence between slot capacity `≤ K`
  and existence of an interchangeable location assignment.
* `B2BInstance.card_busyParticipantsAt_eq_two_mul`: the implied constraint that the number of
  participants busy in any slot is twice the number of meetings in that slot (hence even and
  at most `2 * K`).
* `B2BInstance.internalIdle_eq_card_unoccupied_span`: under participant non-overlap, `I_p(S)`
  equals the number of unoccupied slots strictly inside `[F_p(S), L_p(S)]`.
* `B2BInstance.closure_equivalence`: Proposition 2 (`prop:closure-equivalence`), proving that
  for acyclic `E`, `Direct-E` and `Closure-E*` represent the exact same meeting schedules.
* `isAcyclic_of_schedule_order`: any arc set following a fixed schedule is acyclic.
-/

public section

namespace Papers.arxiv_2608_00614

universe u v

/-! ### Directed Walks, Acyclicity, and Longest Path Lengths -/

section DigraphClosure

variable {M : Type u}

/-- `HasWalkOfLen G i j d` holds when there is a directed walk of `d` arcs from `i` to `j`
in `G`. -/
@[expose] def HasWalkOfLen (G : Digraph M) : ℕ → M → M → Prop
  | 0, i, j => i = j
  | d + 1, i, j => ∃ k, G.Adj i k ∧ HasWalkOfLen G d k j

/-- A digraph `G` is acyclic when no vertex can reach itself along a nonempty directed walk. -/
@[expose] def IsAcyclic (G : Digraph M) : Prop :=
  ∀ v, ¬ Relation.TransGen G.Adj v v

/-- Every directed walk of positive length yields a transitive-closure edge. -/
theorem transGen_of_hasWalkOfLen {G : Digraph M} {d : ℕ} {i j : M}
    (hd : 1 ≤ d) (h : HasWalkOfLen G d i j) : Relation.TransGen G.Adj i j := by
  induction d generalizing i with
  | zero => omega
  | succ d ih =>
    rcases h with ⟨k, hik, hkj⟩
    cases d with
    | zero =>
      subst hkj
      exact Relation.TransGen.single hik
    | succ d' =>
      exact Relation.TransGen.head hik (ih (by omega) hkj)

/-- Concatenation of directed walks adds their arc lengths. -/
theorem HasWalkOfLen.trans {G : Digraph M} {d₁ d₂ : ℕ} {i j k : M}
    (h₁ : HasWalkOfLen G d₁ i j) (h₂ : HasWalkOfLen G d₂ j k) :
    HasWalkOfLen G (d₁ + d₂) i k := by
  induction d₁ generalizing i with
  | zero =>
    subst h₁
    simpa using h₂
  | succ d₁ ih =>
    rcases h₁ with ⟨m, him, hmj⟩
    rw [Nat.succ_add]
    exact ⟨m, him, ih hmj⟩

/-- Every transitive-closure edge is witnessed by a directed walk of length at least `1`. -/
theorem exists_hasWalkOfLen_of_transGen {G : Digraph M} {i j : M}
    (h : Relation.TransGen G.Adj i j) : ∃ d, 1 ≤ d ∧ HasWalkOfLen G d i j := by
  induction h with
  | single hab => exact ⟨1, le_rfl, _, hab, rfl⟩
  | tail _ hbc ih =>
    rcases ih with ⟨d, hd, hwalk⟩
    exact ⟨d + 1, by omega, hwalk.trans ⟨_, hbc, rfl⟩⟩

/-- Extract a vertex list of length `d + 1` witnessing `HasWalkOfLen G d i j`. -/
theorem exists_chain_of_hasWalkOfLen {G : Digraph M} {d : ℕ} {i j : M}
    (h : HasWalkOfLen G d i j) :
    ∃ p : List M, p.length = d + 1 ∧ p.head? = some i ∧ p.getLast? = some j ∧
      p.IsChain G.Adj := by
  induction d generalizing i with
  | zero =>
    subst h
    exact ⟨[i], rfl, rfl, rfl, List.isChain_singleton i⟩
  | succ d ih =>
    rcases h with ⟨k, hik, hkj⟩
    rcases ih hkj with ⟨p, hlen, hhead, hlast, hchain⟩
    cases p with
    | nil => simp at hhead
    | cons x xs =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      refine ⟨i :: x :: xs, by simp only [List.length_cons] at hlen ⊢; omega, rfl, ?_, ?_⟩
      · simpa using hlast
      · exact List.isChain_cons_cons.mpr ⟨hik, hchain⟩

/-- Convert a vertex chain of length `d + 1` into `HasWalkOfLen G d i j`. -/
theorem hasWalkOfLen_of_chain {G : Digraph M} {p : List M} {i j : M}
    (hhead : p.head? = some i) (hlast : p.getLast? = some j) (hchain : p.IsChain G.Adj) :
    HasWalkOfLen G (p.length - 1) i j := by
  induction p generalizing i with
  | nil => simp at hhead
  | cons x xs ih =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    cases xs with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      exact hlast
    | cons y ys =>
      rw [List.isChain_cons_cons] at hchain
      have hlast' : (y :: ys).getLast? = some j := by simpa using hlast
      have hsub := ih (i := y) rfl hlast' hchain.2
      simpa [HasWalkOfLen] using ⟨y, hchain.1, hsub⟩

/-- Reachability along a suffix of a chain. -/
private theorem transGen_of_chain_getElem {G : Digraph M} {p : List M} (hchain : p.IsChain G.Adj)
    {a b : ℕ} (hab : a < b) (hb : b < p.length) :
    Relation.TransGen G.Adj p[a] p[b] := by
  induction b with
  | zero => omega
  | succ b ih =>
    have hstep : G.Adj p[b] p[b + 1] := List.isChain_iff_getElem.mp hchain b (by omega)
    by_cases hEq : a = b
    · subst hEq
      exact Relation.TransGen.single hstep
    · exact Relation.TransGen.tail (ih (by omega) (by omega)) hstep

/-- In an acyclic digraph, every vertex chain is duplicate-free, hence a `Digraph.IsDipath`. -/
theorem isDipath_of_isAcyclic_chain {G : Digraph M} (hacyc : IsAcyclic G) {p : List M} {i j : M}
    (hhead : p.head? = some i) (hlast : p.getLast? = some j) (hchain : p.IsChain G.Adj) :
    G.IsDipath i j p := by
  refine ⟨?_, hhead, hlast, hchain⟩
  rw [List.nodup_iff_injective_getElem]
  intro a b hab
  simp only at hab
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have htg := transGen_of_chain_getElem hchain hlt b.isLt
    rw [hab] at htg
    exact hacyc p[b.1] htg
  · have htg := transGen_of_chain_getElem hchain hgt a.isLt
    rw [← hab] at htg
    exact hacyc p[a.1] htg

/-- In a finite acyclic digraph, every directed walk has length strictly less than `|M|`. -/
theorem length_lt_card_of_isAcyclic [Fintype M] {G : Digraph M} (hacyc : IsAcyclic G)
    {d : ℕ} {i j : M} (hwalk : HasWalkOfLen G d i j) : d < Fintype.card M := by
  rcases exists_chain_of_hasWalkOfLen hwalk with ⟨p, hlen, hhead, hlast, hchain⟩
  have hdipath := isDipath_of_isAcyclic_chain hacyc hhead hlast hchain
  have hle : p.length ≤ Fintype.card M := hdipath.1.length_le_card
  omega

/-- Decidability of `HasWalkOfLen` on a finite digraph. -/
instance instDecidableHasWalkOfLen [Fintype M] [DecidableEq M] (G : Digraph M)
    [DecidableRel G.Adj] : ∀ (d : ℕ) (i j : M), Decidable (HasWalkOfLen G d i j)
  | 0, i, j => inferInstanceAs (Decidable (i = j))
  | d + 1, i, j =>
    have : ∀ k, Decidable (HasWalkOfLen G d k j) := fun k ↦ instDecidableHasWalkOfLen G d k j
    Fintype.decidableExistsFintype (p := fun k ↦ G.Adj i k ∧ HasWalkOfLen G d k j)

/-- In a finite digraph, `Relation.TransGen G.Adj i j` holds iff there is a walk of length in
`[1, |M|]`. -/
theorem transGen_iff_exists_walk_le_card [Fintype M] (G : Digraph M) (i j : M) :
    Relation.TransGen G.Adj i j ↔ ∃ d ∈ Finset.Icc 1 (Fintype.card M), HasWalkOfLen G d i j := by
  constructor
  · intro h
    rcases exists_hasWalkOfLen_of_transGen h with ⟨d, hd, hwalk⟩
    -- Take the shortest walk of length ≥ 1; by pigeonhole it has length ≤ |M|.
    classical
    let P : ℕ → Prop := fun n ↦ 1 ≤ n ∧ HasWalkOfLen G n i j
    have hP : ∃ n, P n := ⟨d, hd, hwalk⟩
    let d₀ := Nat.find hP
    have hd₀ : 1 ≤ d₀ ∧ HasWalkOfLen G d₀ i j := Nat.find_spec hP
    refine ⟨d₀, Finset.mem_Icc.mpr ⟨hd₀.1, ?_⟩, hd₀.2⟩
    by_contra hgt
    push Not at hgt
    rcases exists_chain_of_hasWalkOfLen hd₀.2 with ⟨p, hlen, hhead, hlast, hchain⟩
    have hnotnodup : ¬ p.Nodup := by
      intro hnodup
      have := hnodup.length_le_card
      omega
    -- Drop the head or find a repeated vertex to shorten the walk.
    -- If p.length > |M| + 1, then p.tail has length > |M|, so p.tail has a duplicate,
    -- yielding a strictly shorter walk of length ≥ 1.
    have htail_len : Fintype.card M < p.tail.length := by
      rw [List.length_tail]
      omega
    have htail_notnodup : ¬ p.tail.Nodup := by
      intro hnodup
      have := hnodup.length_le_card
      omega
    rw [List.nodup_iff_injective_getElem] at htail_notnodup
    unfold Function.Injective at htail_notnodup
    push Not at htail_notnodup
    rcases htail_notnodup with ⟨a, b, hab, hne⟩
    wlog hlt : a.1 < b.1 generalizing a b
    · exact this b a hab.symm hne.symm (lt_of_le_of_ne (Nat.le_of_not_lt hlt)
        (Fin.val_ne_of_ne hne).symm)
    cases p with
    | nil => simp at hlen
    | cons x xs =>
      simp only [List.tail_cons] at htail_len a b hab hlt
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      have hxs_ne : xs ≠ [] := by
        intro hemp
        subst hemp
        simp at htail_len
      have hxs_last : xs.getLast? = some j := by
        rwa [List.getLast?_cons_of_ne_nil hxs_ne] at hlast
      have hx_adj : G.Adj x (xs[0]'(List.length_pos_of_ne_nil hxs_ne)) := by
        cases xs with
        | nil => exact absurd rfl hxs_ne
        | cons y ys => exact (List.isChain_cons_cons.mp hchain).1
      have hxs_chain : xs.IsChain G.Adj := (List.isChain_cons.mp hchain).2
      -- Build shortened list: x :: (xs.take (a.1 + 1) ++ xs.drop (b.1 + 1))
      let q : List M := x :: (xs.take (a.1 + 1) ++ xs.drop (b.1 + 1))
      have ha_lt : a.1 < xs.length := a.isLt
      have hb_lt : b.1 < xs.length := b.isLt
      have hxs_len : xs.length = d₀ := by
        simp only [List.length_cons] at hlen
        omega
      have hq_len : q.length = d₀ + 1 - (b.1 - a.1) := by
        simp only [q, List.length_cons, List.length_append, List.length_take, List.length_drop]
        omega
      have hq_head : q.head? = some x := rfl
      have hq_last : q.getLast? = some j := by
        have hdrop_cases : xs.drop (b.1 + 1) = [] ∨ xs.drop (b.1 + 1) ≠ [] := em _
        rcases hdrop_cases with hdrop_nil | hdrop_ne
        · have hb_last : b.1 + 1 = xs.length := by
            have := List.drop_eq_nil_iff.mp hdrop_nil
            omega
          have htake_ne : xs.take (a.1 + 1) ≠ [] := by
            intro hnil
            have := congrArg List.length hnil
            simp only [List.length_take, List.length_nil] at this
            omega
          have hlast_take : (xs.take (a.1 + 1)).getLast? = some xs[a.1] := by
            rw [List.getLast?_eq_getElem?]
            simp only [List.length_take]
            have hmin : min (a.1 + 1) xs.length = a.1 + 1 := Nat.min_eq_left (by omega)
            rw [hmin, Nat.add_sub_cancel, List.getElem?_take_of_lt (by omega)]
            simp
          have hlast_xs : xs.getLast? = some xs[b.1] := by
            rw [List.getLast?_eq_getElem?]
            have hb_eq : xs.length - 1 = b.1 := by omega
            rw [hb_eq]
            simp
          have hxs_b : xs[b.1] = j := Option.some.inj (hlast_xs.symm.trans hxs_last)
          simp only [q, hdrop_nil, List.append_nil, List.getLast?_cons_of_ne_nil htake_ne]
          rw [hlast_take, hab, hxs_b]
        · simp only [q]
          rw [List.getLast?_cons_of_ne_nil (by simp [hdrop_ne])]
          rw [List.getLast?_append_of_ne_nil _ hdrop_ne]
          rw [List.getLast?_drop]
          have hnotle : ¬ xs.length ≤ b.1 + 1 := by
            intro hle
            exact hdrop_ne (List.drop_eq_nil_iff.mpr hle)
          simp only [hnotle, ↓reduceIte]
          exact hxs_last
      have hq_chain : q.IsChain G.Adj := by
        rw [List.isChain_iff_getElem]
        intro idx hidx
        have hxs_get : ∀ r (hr : r + 1 < xs.length), G.Adj xs[r] xs[r + 1] :=
          List.isChain_iff_getElem.mp hxs_chain
        have htake_len : (xs.take (a.1 + 1)).length = a.1 + 1 :=
          List.length_take_of_le (by omega)
        cases idx with
        | zero =>
          simp only [q, List.getElem_cons_zero, List.getElem_cons_succ]
          rw [List.getElem_append_left (by omega)]
          simpa using hx_adj
        | succ r =>
          simp only [q, List.getElem_cons_succ]
          by_cases hr1 : r + 1 < a.1 + 1
          · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
            simpa using hxs_get r (by omega)
          · by_cases hr2 : r = a.1
            · subst hr2
              rw [List.getElem_append_left (by omega)]
              rw [List.getElem_append_right (by omega)]
              simp only [htake_len, Nat.sub_self, List.getElem_take, List.getElem_drop,
                Nat.add_zero]
              rw [hab]
              exact hxs_get b.1 (by
                simp only [q, List.length_cons, List.length_append, htake_len,
                  List.length_drop] at hidx
                omega)
            · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
              simp only [htake_len, List.getElem_drop]
              have hshift : b.1 + 1 + (r + 1 - (a.1 + 1)) = (b.1 + 1 + (r - (a.1 + 1))) + 1 := by
                omega
              have hlt_xs : b.1 + 1 + (r - (a.1 + 1)) + 1 < xs.length := by
                simp only [q, List.length_cons, List.length_append, htake_len,
                  List.length_drop] at hidx
                omega
              simpa only [hshift] using hxs_get (b.1 + 1 + (r - (a.1 + 1))) hlt_xs
      have hwalk_q := hasWalkOfLen_of_chain hq_head hq_last hq_chain
      have hq_pos : 1 ≤ q.length - 1 := by omega
      have hq_lt : q.length - 1 < d₀ := by omega
      exact Nat.find_min hP hq_lt ⟨hq_pos, hwalk_q⟩
  · rintro ⟨d, hd, hwalk⟩
    exact transGen_of_hasWalkOfLen (Finset.mem_Icc.mp hd).1 hwalk

/-- Decidability of reachability `Relation.TransGen G.Adj i j` on a finite digraph. -/
scoped instance instDecidableTransGen [Fintype M] [DecidableEq M] (G : Digraph M)
    [DecidableRel G.Adj] (i j : M) : Decidable (Relation.TransGen G.Adj i j) :=
  decidable_of_iff (∃ d ∈ Finset.Icc 1 (Fintype.card M), HasWalkOfLen G d i j)
    (transGen_iff_exists_walk_le_card G i j).symm

/-- Decidability of `IsAcyclic G` on a finite digraph. -/
instance instDecidableIsAcyclic [Fintype M] [DecidableEq M] (G : Digraph M)
    [DecidableRel G.Adj] : Decidable (IsAcyclic G) :=
  Fintype.decidableForallFintype

/-- The maximum number of arcs `ℓ_{ij}` on a directed path from `i` to `j` in a finite digraph
(meaningful when `G` is acyclic and `i` reaches `j`; returns `0` when unreachable). -/
@[expose] def maxPathLen [Fintype M] [DecidableEq M] (G : Digraph M) [DecidableRel G.Adj]
    (i j : M) : ℕ :=
  ((Finset.Icc 1 (Fintype.card M)).filter (fun d ↦ HasWalkOfLen G d i j)).sup id

/-- Every walk of length `d ≥ 1` in a finite acyclic digraph has length at most `maxPathLen`. -/
theorem le_maxPathLen_of_hasWalkOfLen [Fintype M] [DecidableEq M] {G : Digraph M}
    [DecidableRel G.Adj] (hacyc : IsAcyclic G) {d : ℕ} {i j : M}
    (hd : 1 ≤ d) (hwalk : HasWalkOfLen G d i j) : d ≤ maxPathLen G i j := by
  have hlt := length_lt_card_of_isAcyclic hacyc hwalk
  have hmem : d ∈ (Finset.Icc 1 (Fintype.card M)).filter (fun k ↦ HasWalkOfLen G k i j) := by
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hd, le_of_lt hlt⟩, hwalk⟩
  exact Finset.le_sup (f := id) hmem

/-- Every simple dipath with at least one arc has arc count at most `maxPathLen`. -/
theorem le_maxPathLen_of_isDipath [Fintype M] [DecidableEq M] {G : Digraph M}
    [DecidableRel G.Adj] (hacyc : IsAcyclic G) {i j : M} {p : List M}
    (hp : G.IsDipath i j p) (hlen : 2 ≤ p.length) : p.length - 1 ≤ maxPathLen G i j := by
  have hwalk := hasWalkOfLen_of_chain hp.2.1 hp.2.2.1 hp.2.2.2
  exact le_maxPathLen_of_hasWalkOfLen hacyc (by omega) hwalk

/-- In a finite digraph, if `i` reaches `j`, then `maxPathLen G i j` is at least `1`
and is attained by an actual directed walk. -/
theorem maxPathLen_spec [Fintype M] [DecidableEq M] {G : Digraph M} [DecidableRel G.Adj]
    {i j : M} (hreach : Relation.TransGen G.Adj i j) :
    1 ≤ maxPathLen G i j ∧ HasWalkOfLen G (maxPathLen G i j) i j := by
  have hne : ((Finset.Icc 1 (Fintype.card M)).filter (fun d ↦ HasWalkOfLen G d i j)).Nonempty := by
    rcases (transGen_iff_exists_walk_le_card G i j).mp hreach with ⟨d, hd, hwalk⟩
    exact ⟨d, Finset.mem_filter.mpr ⟨hd, hwalk⟩⟩
  rcases Finset.exists_mem_eq_sup _ hne id with ⟨d, hdmem, hdeq⟩
  rw [Finset.mem_filter, Finset.mem_Icc] at hdmem
  have hEq : maxPathLen G i j = d := hdeq
  rw [hEq]
  exact ⟨hdmem.1.1, hdmem.2⟩

/-- In an acyclic digraph, any direct arc `(i, j)` has `1 ≤ maxPathLen G i j`. -/
theorem one_le_maxPathLen_of_adj [Fintype M] [DecidableEq M] {G : Digraph M} [DecidableRel G.Adj]
    (hacyc : IsAcyclic G) {i j : M} (hadj : G.Adj i j) : 1 ≤ maxPathLen G i j :=
  le_maxPathLen_of_hasWalkOfLen hacyc le_rfl ⟨j, hadj, rfl⟩

/-- Any digraph whose arcs strictly increase along a schedule `S : M → ℕ` is acyclic
(Section 6, Stress-100 acyclicity property). -/
theorem isAcyclic_of_schedule_order {G : Digraph M} {S : M → ℕ}
    (hS : ∀ i j, G.Adj i j → S i < S j) : IsAcyclic G := by
  have htrans : ∀ i j, Relation.TransGen G.Adj i j → S i < S j := by
    intro i j h
    induction h with
    | single hab => exact hS _ _ hab
    | tail _ hbc ih => exact lt_trans ih (hS _ _ hbc)
  intro v hv
  exact lt_irrefl (S v) (htrans v v hv)

/-- Summing strict precedence inequalities along a walk of length `d` gives `S i + d ≤ S j`. -/
theorem schedule_add_walk_le {G : Digraph M} {S : M → ℕ}
    (hS : ∀ a b, G.Adj a b → S a < S b) {d : ℕ} {i j : M}
    (hwalk : HasWalkOfLen G d i j) : S i + d ≤ S j := by
  induction d generalizing i with
  | zero =>
    subst hwalk
    simp
  | succ d ih =>
    rcases hwalk with ⟨k, hik, hkj⟩
    have h1 : S i < S k := hS i k hik
    have h2 : S k + d ≤ S j := ih hkj
    omega

end DigraphClosure

/-! ### Precedence Relations -/

/-- A distance-labeled precedence relation `(i, j, d)` requiring `S(i) + d ≤ S(j)`. -/
@[ext] structure PrecRel (M : Type u) where
  /-- The predecessor meeting `i`. -/
  pred : M
  /-- The successor meeting `j`. -/
  succ : M
  /-- The minimum slot gap `d` between `pred` and `succ`. -/
  dist : ℕ
deriving DecidableEq

/-- A schedule `S : M → ℕ` satisfies a finite set of distance-labeled precedence relations `R`
when `S(i) + d ≤ S(j)` for every `(i, j, d) ∈ R`. -/
@[expose] def SatisfiesRelations {M : Type u} (R : Finset (PrecRel M)) (S : M → ℕ) : Prop :=
  ∀ r ∈ R, S r.pred + r.dist ≤ S r.succ

/-! ### B2B Meeting Scheduling Instances -/

/-- A Business-to-Business (B2B) meeting scheduling instance `(M, P, h, K, π, D⁰, E)` as defined
in Section 3 of `arXiv:2608.00614`. -/
@[ext] structure B2BInstance (M : Type u) (P : Type v)
    [Fintype M] [DecidableEq M] [Fintype P] [DecidableEq P] where
  /-- Number of ordered time slots `h`, with slot set `T = {1, ..., h}`. -/
  numSlots : ℕ
  /-- Number of interchangeable locations `K`. -/
  capacity : ℕ
  /-- The two participants `π(m) ⊆ P` involved in meeting `m`. -/
  participants : M → Finset P
  /-- Every meeting involves exactly two participants: `|π(m)| = 2`. -/
  card_participants : ∀ m, (participants m).card = 2
  /-- Initial allowed slot domain `D_m^0 ⊆ T` for each meeting `m`. -/
  initDomain : M → Finset ℕ
  /-- Every initial domain is a subset of `T = {1, ..., h}`. -/
  initDomain_subset : ∀ m, initDomain m ⊆ Finset.Icc 1 numSlots
  /-- Directed input precedence graph `E ⊆ M × M`. -/
  prec : Digraph M

namespace B2BInstance

variable {M : Type u} {P : Type v}
variable [Fintype M] [DecidableEq M] [Fintype P] [DecidableEq P]

/-- The ordered set of time slots `T = {1, ..., h}`. -/
@[expose] def slots (inst : B2BInstance M P) : Finset ℕ :=
  Finset.Icc 1 inst.numSlots

/-- Slot `0` is never a valid time slot in `T = {1, ..., h}`. -/
@[simp] theorem not_mem_slots_zero (inst : B2BInstance M P) : 0 ∉ inst.slots := by
  simp [slots]

/-- The number of available time slots `|T|` equals `inst.numSlots`. -/
@[simp] theorem card_slots (inst : B2BInstance M P) : inst.slots.card = inst.numSlots := by
  rw [slots, Nat.card_Icc]
  omega

/-- The set `M_p = {m ∈ M : p ∈ π(m)}` of meetings involving participant `p`. -/
@[expose] def participantMeetings (inst : B2BInstance M P) (p : P) : Finset M :=
  Finset.univ.filter fun m ↦ p ∈ inst.participants m

/-- Membership characterization for `M_p`. -/
@[simp] theorem mem_participantMeetings (inst : B2BInstance M P) {p : P} {m : M} :
    m ∈ inst.participantMeetings p ↔ p ∈ inst.participants m := by
  simp [participantMeetings]

/-- Handshaking identity: since every meeting involves exactly two participants,
`∑_{p ∈ P} |M_p| = 2 |M|`. -/
theorem sum_card_participantMeetings (inst : B2BInstance M P) :
    ∑ p : P, (inst.participantMeetings p).card = 2 * Fintype.card M := by
  calc
    ∑ p : P, (inst.participantMeetings p).card
        = ∑ p : P, ∑ m : M, if p ∈ inst.participants m then 1 else 0 := by
          congr 1; ext p; rw [participantMeetings, Finset.card_filter]
    _ = ∑ m : M, ∑ p : P, if p ∈ inst.participants m then 1 else 0 := Finset.sum_comm
    _ = ∑ m : M, (inst.participants m).card := by
          congr 1; ext m; rw [← Finset.card_filter]; simp
    _ = ∑ _m : M, 2 := by congr 1; ext m; exact inst.card_participants m
    _ = 2 * Fintype.card M := by simp [mul_comm]

/-- The set `P★ = {p ∈ P : |M_p| ≥ 2}` of participants with at least two meetings. -/
@[expose] def activeParticipants (inst : B2BInstance M P) : Finset P :=
  Finset.univ.filter fun p ↦ 2 ≤ (inst.participantMeetings p).card

/-- Membership characterization for `P★`. -/
@[simp] theorem mem_activeParticipants (inst : B2BInstance M P) {p : P} :
    p ∈ inst.activeParticipants ↔ 2 ≤ (inst.participantMeetings p).card := by
  simp [activeParticipants]

omit [DecidableEq M] in
/-- The set of meetings scheduled at slot `t` under `S`. -/
@[expose] def meetingsAt (S : M → ℕ) (t : ℕ) : Finset M :=
  Finset.univ.filter fun m ↦ S m = t

omit [DecidableEq M] in
/-- Membership characterization for `meetingsAt`. -/
@[simp] theorem mem_meetingsAt {S : M → ℕ} {t : ℕ} {m : M} :
    m ∈ meetingsAt S t ↔ S m = t := by
  simp [meetingsAt]

/-- Participant non-overlap constraint (`eq:participant`): two distinct meetings sharing a
participant cannot share a slot. -/
@[expose] def SatisfiesParticipantNonOverlap (inst : B2BInstance M P) (S : M → ℕ) : Prop :=
  ∀ m m', m ≠ m' → ¬ Disjoint (inst.participants m) (inst.participants m') → S m ≠ S m'

/-- Location capacity constraint (`eq:capacity`): at most `K` meetings occupy any slot `t ∈ T`. -/
@[expose] def SatisfiesCapacity (inst : B2BInstance M P) (S : M → ℕ) : Prop :=
  ∀ t ∈ inst.slots, (meetingsAt S t).card ≤ inst.capacity

/-- Direct precedence constraint (`eq:precedence`): `S(i) < S(j)` for all `(i, j) ∈ E`. -/
@[expose] def SatisfiesPrecedence (inst : B2BInstance M P) (S : M → ℕ) : Prop :=
  ∀ i j, inst.prec.Adj i j → S i < S j

/-- A schedule `S : M → ℕ` is feasible with respect to slot domains `D` when it respects `D`,
participant non-overlap (`eq:participant`), capacity (`eq:capacity`), and precedence
(`eq:precedence`). -/
@[expose] def IsFeasibleOn (inst : B2BInstance M P) (D : M → Finset ℕ) (S : M → ℕ) : Prop :=
  (∀ m, S m ∈ D m) ∧ inst.SatisfiesParticipantNonOverlap S ∧
    inst.SatisfiesCapacity S ∧ inst.SatisfiesPrecedence S

/-- A schedule `S : M → ℕ` is feasible for `inst` (`IsFeasibleOn inst inst.initDomain S`). -/
@[expose] def IsFeasible (inst : B2BInstance M P) (S : M → ℕ) : Prop :=
  inst.IsFeasibleOn inst.initDomain S

/-- Every feasible schedule maps each meeting into `T = {1, ..., h}`. -/
theorem mem_slots_of_isFeasible {inst : B2BInstance M P} {S : M → ℕ}
    (hS : inst.IsFeasible S) (m : M) : S m ∈ inst.slots :=
  inst.initDomain_subset m (hS.1 m)

/-- Under participant non-overlap, a schedule is injective on each participant's meetings `M_p`. -/
theorem injOn_participantMeetings {inst : B2BInstance M P} {S : M → ℕ}
    (hno : inst.SatisfiesParticipantNonOverlap S) (p : P) :
    Set.InjOn S (inst.participantMeetings p : Set M) := by
  intro m hm m' hm' hEq
  by_contra hne
  have hp1 : p ∈ inst.participants m := (mem_participantMeetings inst).mp hm
  have hp2 : p ∈ inst.participants m' := (mem_participantMeetings inst).mp hm'
  have hnd : ¬ Disjoint (inst.participants m) (inst.participants m') :=
    Finset.not_disjoint_iff.mpr ⟨p, hp1, hp2⟩
  exact hno m m' hne hnd hEq

/-- Existence of a conflict-free location assignment `loc : M → Fin K` extending `S`. -/
@[expose] def ExtendableToLocations (inst : B2BInstance M P) (S : M → ℕ) : Prop :=
  ∃ loc : M → Fin inst.capacity, ∀ m m', m ≠ m' → S m = S m' → loc m ≠ loc m'

/-- A slot schedule with `S(m) ∈ T` satisfies the capacity condition (`eq:capacity`) if and only
if it extends to a conflict-free assignment of the `K` interchangeable locations
(Section 3, `main.tex:87`). -/
theorem capacity_iff_extendableToLocations (inst : B2BInstance M P) {S : M → ℕ}
    (hslots : ∀ m, S m ∈ inst.slots) :
    inst.SatisfiesCapacity S ↔ inst.ExtendableToLocations S := by
  constructor
  · intro hcap
    have h_emb : ∀ t ∈ inst.slots, Nonempty (meetingsAt S t ↪ Fin inst.capacity) := by
      intro t ht
      have hle : Fintype.card (meetingsAt S t) ≤ Fintype.card (Fin inst.capacity) := by
        rw [Fintype.card_coe, Fintype.card_fin]
        exact hcap t ht
      exact Function.Embedding.nonempty_of_card_le hle
    classical
    let f (t : {t // t ∈ inst.slots}) : meetingsAt S t.1 ↪ Fin inst.capacity :=
      Classical.choice (h_emb t.1 t.2)
    refine ⟨fun m ↦ f ⟨S m, hslots m⟩ ⟨m, (mem_meetingsAt).mpr rfl⟩, ?_⟩
    intro m m' hne hEq hloc
    have hcongr : ∀ t₁ t₂ (ht₁ : t₁ ∈ inst.slots) (ht₂ : t₂ ∈ inst.slots)
        (hm₁ : m ∈ meetingsAt S t₁) (hm₂ : m ∈ meetingsAt S t₂),
        t₁ = t₂ → f ⟨t₁, ht₁⟩ ⟨m, hm₁⟩ = f ⟨t₂, ht₂⟩ ⟨m, hm₂⟩ := by
      rintro t₁ _ ht₁ ht₂ hm₁ hm₂ rfl
      rfl
    have hloc' :
        f ⟨S m', hslots m'⟩ ⟨m, (mem_meetingsAt).mpr hEq⟩ =
          f ⟨S m', hslots m'⟩ ⟨m', (mem_meetingsAt).mpr rfl⟩ :=
      (hcongr (S m) (S m') (hslots m) (hslots m') ((mem_meetingsAt).mpr rfl)
        ((mem_meetingsAt).mpr hEq) hEq).symm.trans hloc
    have hinj := (f ⟨S m', hslots m'⟩).injective hloc'
    exact hne (congrArg Subtype.val hinj)
  · rintro ⟨loc, hloc⟩ t _
    have hinj : Set.InjOn loc (meetingsAt S t : Set M) := by
      intro m hm m' hm' heq
      by_contra hne
      have hSm : S m = t := (mem_meetingsAt).mp hm
      have hSm' : S m' = t := (mem_meetingsAt).mp hm'
      exact hloc m m' hne (hSm.trans hSm'.symm) heq
    calc
      (meetingsAt S t).card = ((meetingsAt S t).image loc).card :=
        (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (Fin inst.capacity)).card :=
        Finset.card_le_card (Finset.subset_univ _)
      _ = inst.capacity := Fintype.card_fin inst.capacity

/-- The set of participants occupied in slot `t` under schedule `S`. -/
@[expose] def busyParticipantsAt (inst : B2BInstance M P) (S : M → ℕ) (t : ℕ) : Finset P :=
  (meetingsAt S t).biUnion inst.participants

/-- Implied constraint from Section 4.2 (`main.tex:152`, Bofill et al.): under participant
non-overlap, the number of busy participants in slot `t` equals `2 * |{m : S(m) = t}|`
(in particular it is always even). -/
theorem card_busyParticipantsAt_eq_two_mul (inst : B2BInstance M P) {S : M → ℕ}
    (hno : inst.SatisfiesParticipantNonOverlap S) (t : ℕ) :
    (inst.busyParticipantsAt S t).card = 2 * (meetingsAt S t).card := by
  have hdisj : Set.PairwiseDisjoint (meetingsAt S t : Set M) inst.participants := by
    intro m hm m' hm' hne
    by_contra hnd
    have hSm : S m = t := (mem_meetingsAt).mp hm
    have hSm' : S m' = t := (mem_meetingsAt).mp hm'
    exact hno m m' hne hnd (hSm.trans hSm'.symm)
  rw [busyParticipantsAt, Finset.card_biUnion hdisj]
  simp [inst.card_participants, mul_comm]

/-! ### Participant Span and Internal Idle-Time Objective -/

/-- First occupied slot `F_p(S) = min_{m ∈ M_p} S(m)` for a participant with `|M_p| ≥ 1`. -/
@[expose] def firstSlot (inst : B2BInstance M P) (S : M → ℕ) (p : P)
    (hp : (inst.participantMeetings p).Nonempty) : ℕ :=
  ((inst.participantMeetings p).image S).min' (hp.image S)

/-- Last occupied slot `L_p(S) = max_{m ∈ M_p} S(m)` for a participant with `|M_p| ≥ 1`. -/
@[expose] def lastSlot (inst : B2BInstance M P) (S : M → ℕ) (p : P)
    (hp : (inst.participantMeetings p).Nonempty) : ℕ :=
  ((inst.participantMeetings p).image S).max' (hp.image S)

/-- Every meeting of `p` occurs at or after `F_p(S)`. -/
theorem firstSlot_le (inst : B2BInstance M P) (S : M → ℕ) {p : P}
    (hp : (inst.participantMeetings p).Nonempty) {m : M} (hm : m ∈ inst.participantMeetings p) :
    inst.firstSlot S p hp ≤ S m :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem S hm)

/-- Every meeting of `p` occurs at or before `L_p(S)`. -/
theorem le_lastSlot (inst : B2BInstance M P) (S : M → ℕ) {p : P}
    (hp : (inst.participantMeetings p).Nonempty) {m : M} (hm : m ∈ inst.participantMeetings p) :
    S m ≤ inst.lastSlot S p hp :=
  Finset.le_max' _ _ (Finset.mem_image_of_mem S hm)

/-- There exists a meeting of `p` scheduled at `F_p(S)`. -/
theorem exists_mem_eq_firstSlot (inst : B2BInstance M P) (S : M → ℕ) {p : P}
    (hp : (inst.participantMeetings p).Nonempty) :
    ∃ m ∈ inst.participantMeetings p, S m = inst.firstSlot S p hp :=
  Finset.mem_image.mp (Finset.min'_mem _ (hp.image S))

/-- There exists a meeting of `p` scheduled at `L_p(S)`. -/
theorem exists_mem_eq_lastSlot (inst : B2BInstance M P) (S : M → ℕ) {p : P}
    (hp : (inst.participantMeetings p).Nonempty) :
    ∃ m ∈ inst.participantMeetings p, S m = inst.lastSlot S p hp :=
  Finset.mem_image.mp (Finset.max'_mem _ (hp.image S))

/-- `F_p(S) ≤ L_p(S)` for any participant with `|M_p| ≥ 1`. -/
theorem firstSlot_le_lastSlot (inst : B2BInstance M P) (S : M → ℕ) {p : P}
    (hp : (inst.participantMeetings p).Nonempty) :
    inst.firstSlot S p hp ≤ inst.lastSlot S p hp := by
  have ⟨m, hm⟩ := hp
  exact le_trans (inst.firstSlot_le S hp hm) (inst.le_lastSlot S hp hm)

/-- Under participant non-overlap, the span `L_p(S) - F_p(S) + 1` is at least `|M_p|`, so the
subtraction in `eq:internal-idle` never underflows in `ℕ`. -/
theorem card_participantMeetings_le_span (inst : B2BInstance M P) {S : M → ℕ}
    (hno : inst.SatisfiesParticipantNonOverlap S) {p : P}
    (hp : (inst.participantMeetings p).Nonempty) :
    (inst.participantMeetings p).card ≤
      inst.lastSlot S p hp - inst.firstSlot S p hp + 1 := by
  have hsub : (inst.participantMeetings p).image S ⊆
      Finset.Icc (inst.firstSlot S p hp) (inst.lastSlot S p hp) := by
    intro t ht
    rcases Finset.mem_image.mp ht with ⟨m, hm, rfl⟩
    exact Finset.mem_Icc.mpr ⟨inst.firstSlot_le S hp hm, inst.le_lastSlot S hp hm⟩
  have hcard_img : ((inst.participantMeetings p).image S).card =
      (inst.participantMeetings p).card :=
    Finset.card_image_of_injOn (inst.injOn_participantMeetings hno p)
  have hle := Finset.card_le_card hsub
  rw [hcard_img, Nat.card_Icc] at hle
  have hfl := inst.firstSlot_le_lastSlot S hp
  omega

/-- Internal idle-slot count `I_p(S)` (`eq:internal-idle`). -/
@[expose] def internalIdle (inst : B2BInstance M P) (S : M → ℕ) (p : P) : ℕ :=
  if h : 2 ≤ (inst.participantMeetings p).card then
    have hp : (inst.participantMeetings p).Nonempty := Finset.card_pos.mp (by omega)
    inst.lastSlot S p hp - inst.firstSlot S p hp + 1 - (inst.participantMeetings p).card
  else
    0

/-- When `|M_p| ≤ 1`, `I_p(S) = 0`. -/
theorem internalIdle_eq_zero_of_card_le_one (inst : B2BInstance M P) (S : M → ℕ) {p : P}
    (hp : (inst.participantMeetings p).card ≤ 1) : inst.internalIdle S p = 0 := by
  have hnot : ¬ 2 ≤ (inst.participantMeetings p).card := by omega
  simp [internalIdle, hnot]

/-- When `|M_p| ≥ 2`, `I_p(S) = L_p(S) - F_p(S) + 1 - |M_p|`. -/
theorem internalIdle_eq_of_two_le_card (inst : B2BInstance M P) (S : M → ℕ) {p : P}
    (h2 : 2 ≤ (inst.participantMeetings p).card) :
    inst.internalIdle S p =
      inst.lastSlot S p (Finset.card_pos.mp (by omega)) -
        inst.firstSlot S p (Finset.card_pos.mp (by omega)) + 1 -
        (inst.participantMeetings p).card := by
  simp [internalIdle, h2]

/-- Exact characterization of `I_p(S)` (`main.tex:92`): under participant non-overlap, for any
participant with `|M_p| ≥ 1`, `I_p(S)` equals the number of unoccupied slots inside the span
`[F_p(S), L_p(S)]` (equivalently strictly inside `(F_p(S), L_p(S))`). -/
theorem internalIdle_eq_card_unoccupied_span (inst : B2BInstance M P) {S : M → ℕ}
    (hno : inst.SatisfiesParticipantNonOverlap S) {p : P}
    (hp : (inst.participantMeetings p).Nonempty) :
    inst.internalIdle S p =
      (Finset.Icc (inst.firstSlot S p hp) (inst.lastSlot S p hp) \
        (inst.participantMeetings p).image S).card := by
  have hsub : (inst.participantMeetings p).image S ⊆
      Finset.Icc (inst.firstSlot S p hp) (inst.lastSlot S p hp) := by
    intro t ht
    rcases Finset.mem_image.mp ht with ⟨m, hm, rfl⟩
    exact Finset.mem_Icc.mpr ⟨inst.firstSlot_le S hp hm, inst.le_lastSlot S hp hm⟩
  have hcard_img : ((inst.participantMeetings p).image S).card =
      (inst.participantMeetings p).card :=
    Finset.card_image_of_injOn (inst.injOn_participantMeetings hno p)
  rw [Finset.card_sdiff_of_subset hsub, hcard_img, Nat.card_Icc]
  have hfl := inst.firstSlot_le_lastSlot S hp
  by_cases h2 : 2 ≤ (inst.participantMeetings p).card
  · rw [inst.internalIdle_eq_of_two_le_card S h2]
    omega
  · have h1 : (inst.participantMeetings p).card = 1 := by
      have := Finset.card_pos.mpr hp
      omega
    rw [inst.internalIdle_eq_zero_of_card_le_one S (by omega)]
    rcases Finset.card_eq_one.mp h1 with ⟨m, hm⟩
    have hfl_eq : inst.firstSlot S p hp = inst.lastSlot S p hp := by
      simp [firstSlot, lastSlot, hm]
    omega

/-- Under participant non-overlap, for `p ∈ P★`, `I_p(S) ≥ k` iff `F_p(S) + |M_p| + k - 1 ≤ L_p(S)`
(the algebraic core of `eq:span-threshold`). -/
theorem le_internalIdle_iff_add_le_lastSlot (inst : B2BInstance M P) {S : M → ℕ}
    (hno : inst.SatisfiesParticipantNonOverlap S) {p : P}
    (hp : p ∈ inst.activeParticipants) (k : ℕ) (hk : 1 ≤ k) :
    k ≤ inst.internalIdle S p ↔
      inst.firstSlot S p (Finset.card_pos.mp (by
        have := (mem_activeParticipants inst).mp hp; omega)) +
        (inst.participantMeetings p).card + k - 1 ≤
        inst.lastSlot S p (Finset.card_pos.mp (by
          have := (mem_activeParticipants inst).mp hp; omega)) := by
  have h2 : 2 ≤ (inst.participantMeetings p).card := (mem_activeParticipants inst).mp hp
  have hne : (inst.participantMeetings p).Nonempty := Finset.card_pos.mp (by omega)
  have hspan := inst.card_participantMeetings_le_span hno hne
  have hfl := inst.firstSlot_le_lastSlot S hne
  rw [inst.internalIdle_eq_of_two_le_card S h2]
  omega

/-- Idle-time range objective `Δ_I(S) = max_{p ∈ P★} I_p(S) - min_{p ∈ P★} I_p(S)`
(`eq:idle-range`, and `0` when `|P★| ≤ 1`). -/
@[expose] def idleRange (inst : B2BInstance M P) (S : M → ℕ) : ℕ :=
  if h : inst.activeParticipants.Nonempty then
    (inst.activeParticipants.image (inst.internalIdle S)).max' (h.image _) -
      (inst.activeParticipants.image (inst.internalIdle S)).min' (h.image _)
  else
    0

/-- Explicit max-minus-min formula for `idleRange` when `P★` is nonempty. -/
theorem idleRange_eq_max'_sub_min' (inst : B2BInstance M P) (S : M → ℕ)
    (hne : inst.activeParticipants.Nonempty) :
    inst.idleRange S =
      (inst.activeParticipants.image (inst.internalIdle S)).max' (hne.image _) -
        (inst.activeParticipants.image (inst.internalIdle S)).min' (hne.image _) := by
  simp [idleRange, hne]

/-- When `|P★| ≤ 1`, `Δ_I(S) = 0`. -/
theorem idleRange_eq_zero_of_card_le_one (inst : B2BInstance M P) (S : M → ℕ)
    (hcard : inst.activeParticipants.card ≤ 1) : inst.idleRange S = 0 := by
  by_cases hne : inst.activeParticipants.Nonempty
  · have h1 : inst.activeParticipants.card = 1 := by
      have := Finset.card_pos.mpr hne
      omega
    rcases Finset.card_eq_one.mp h1 with ⟨p, hp⟩
    simp [idleRange, hp]
  · simp [idleRange, hne]

/-- Aggregate internal idle time `I_Σ(S) = ∑_{p ∈ P} I_p(S)` (`main.tex:108`). -/
@[expose] def aggregateIdle (inst : B2BInstance M P) (S : M → ℕ) : ℕ :=
  ∑ p : P, inst.internalIdle S p

/-! ### Direct Precedence (`Direct-E`) and Transitive Closure (`Closure-E*`) -/

/-- The direct precedence relation set `R_E = {(i, j, 1) : (i, j) ∈ E}`. -/
@[expose] def directRelations (inst : B2BInstance M P) [DecidableRel inst.prec.Adj] :
    Finset (PrecRel M) :=
  (Finset.univ.filter fun e : M × M ↦ inst.prec.Adj e.1 e.2).image
    fun e ↦ ⟨e.1, e.2, 1⟩

/-- Membership characterization for `directRelations`. -/
theorem mem_directRelations (inst : B2BInstance M P) [DecidableRel inst.prec.Adj]
    {r : PrecRel M} :
    r ∈ inst.directRelations ↔ inst.prec.Adj r.pred r.succ ∧ r.dist = 1 := by
  simp only [directRelations, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Prod.exists]
  constructor
  · rintro ⟨a, b, hab, rfl⟩
    exact ⟨hab, rfl⟩
  · rintro ⟨hadj, hdist⟩
    refine ⟨r.pred, r.succ, hadj, ?_⟩
    cases r
    simpa using hdist.symm

/-- The transitive-closure precedence relation set `R_{E*} = {(i, j, ℓ_{ij}) : i ⇝ j}`. -/
@[expose] def closureRelations (inst : B2BInstance M P) [DecidableRel inst.prec.Adj] :
    Finset (PrecRel M) :=
  (Finset.univ.filter fun e : M × M ↦ Relation.TransGen inst.prec.Adj e.1 e.2).image
    fun e ↦ ⟨e.1, e.2, maxPathLen inst.prec e.1 e.2⟩

/-- Membership characterization for `closureRelations`. -/
theorem mem_closureRelations (inst : B2BInstance M P) [DecidableRel inst.prec.Adj]
    {r : PrecRel M} :
    r ∈ inst.closureRelations ↔
      Relation.TransGen inst.prec.Adj r.pred r.succ ∧
        r.dist = maxPathLen inst.prec r.pred r.succ := by
  simp only [closureRelations, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Prod.exists]
  constructor
  · rintro ⟨a, b, hab, rfl⟩
    exact ⟨hab, rfl⟩
  · rintro ⟨hreach, hdist⟩
    refine ⟨r.pred, r.succ, hreach, ?_⟩
    cases r
    simpa using hdist.symm

/-- A schedule satisfies `R_E` if and only if it satisfies the direct precedence constraint
(`eq:precedence`). -/
theorem satisfiesRelations_directRelations_iff (inst : B2BInstance M P)
    [DecidableRel inst.prec.Adj] (S : M → ℕ) :
    SatisfiesRelations inst.directRelations S ↔ inst.SatisfiesPrecedence S := by
  constructor
  · intro h i j hij
    have hrel : (⟨i, j, 1⟩ : PrecRel M) ∈ inst.directRelations :=
      (inst.mem_directRelations).mpr ⟨hij, rfl⟩
    have hle := h ⟨i, j, 1⟩ hrel
    dsimp only at hle
    omega
  · intro h r hr
    rcases (inst.mem_directRelations).mp hr with ⟨hadj, hdist⟩
    have hlt := h r.pred r.succ hadj
    omega

/-- **Proposition 2 (`prop:closure-equivalence`)**: For acyclic `E`, `Direct-E` (`R_E`) and
`Closure-E*` (`R_{E*}`) represent exactly the same meeting schedules. -/
theorem closure_equivalence (inst : B2BInstance M P) [DecidableRel inst.prec.Adj]
    (hacyc : IsAcyclic inst.prec) (S : M → ℕ) :
    SatisfiesRelations inst.directRelations S ↔ SatisfiesRelations inst.closureRelations S := by
  rw [inst.satisfiesRelations_directRelations_iff]
  constructor
  · intro hprec r hr
    rcases (inst.mem_closureRelations).mp hr with ⟨hreach, hdist⟩
    have hspec := maxPathLen_spec hreach
    rw [hdist]
    exact schedule_add_walk_le hprec hspec.2
  · intro hclos i j hij
    have hreach : Relation.TransGen inst.prec.Adj i j := Relation.TransGen.single hij
    have hmem : (⟨i, j, maxPathLen inst.prec i j⟩ : PrecRel M) ∈ inst.closureRelations :=
      (inst.mem_closureRelations).mpr ⟨hreach, rfl⟩
    have hle := hclos _ hmem
    dsimp only at hle
    have hge := one_le_maxPathLen_of_adj hacyc hij
    omega

/-- Corollary of Proposition 2: feasibility with `Direct-E` is equivalent to feasibility with
`Closure-E*` for acyclic `E` on any active domains `A`. -/
theorem isFeasibleOn_iff_closure (inst : B2BInstance M P) [DecidableRel inst.prec.Adj]
    (hacyc : IsAcyclic inst.prec) (A : M → Finset ℕ) (S : M → ℕ) :
    inst.IsFeasibleOn A S ↔
      (∀ m, S m ∈ A m) ∧ inst.SatisfiesParticipantNonOverlap S ∧
        inst.SatisfiesCapacity S ∧ SatisfiesRelations inst.closureRelations S := by
  rw [IsFeasibleOn, ← inst.satisfiesRelations_directRelations_iff,
    inst.closure_equivalence hacyc]

end B2BInstance

end Papers.arxiv_2608_00614
