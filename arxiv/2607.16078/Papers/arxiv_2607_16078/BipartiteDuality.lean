module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominik Scheder, Johannes Tantow, "Solving
   Stackelberg Vertex Cover on trees using split and join", arXiv:2607.16078,
   https://arxiv.org/abs/2607.16078. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Papers.arxiv_2607_16078.Defs
import CslibFrontier.Algorithms.Lean.MaxFlow.Basic
import CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith

/-!
# Weighted Bipartite Vertex Cover Strong Duality and Dual Integrality

This module establishes the linear-programming duality and integrality theorems for weighted
minimum vertex cover on finite bipartite graphs used in Section 2.3 of Dominik Scheder and
Johannes Tantow, *Solving Stackelberg Vertex Cover on trees using split and join*
(`arXiv:2607.16078`).

## Main definitions

* `Papers.arxiv_2607_16078.IsDualFeasible`: feasible dual edge-weighting `y : Sym2 V → ℝ≥0`
  for the weighted vertex cover LP (`∑_{e ∋ v} y(e) ≤ c(v)`).
* `Papers.arxiv_2607_16078.IsNatDualFeasible`: integral dual edge-weighting `y : Sym2 V → ℕ`.

## Main results

* `Papers.arxiv_2607_16078.weak_duality_vc`: weak LP duality
  `∑_{e ∈ E} y(e) ≤ ∑_{v ∈ X} c(v)` for any dual-feasible `y` and vertex cover `X`.
* `Papers.arxiv_2607_16078.complementary_slackness_vc`: when weak duality holds with equality,
  every `v ∈ X` has a tight dual sum and every edge with `y(e) > 0` meets `X` in exactly one
  endpoint.
* `Papers.arxiv_2607_16078.exists_optimal_dual_real`: strong LP duality and LP integrality
  for weighted vertex cover on finite bipartite graphs (`c : V → ℝ≥0`), proved via
  `Matrix.exists_isGreatest_isLeast_dotProduct_of_nonneg` and bipartite threshold rounding.
* `Papers.arxiv_2607_16078.exists_optimal_dual_nat`: existence of an integral optimal dual
  solution `y : Sym2 V → ℕ` for natural-number vertex weights on finite bipartite graphs, proved
  via `Cslib.Algorithms.Lean.MaxFlow.Network.exists_maxFlow_eq_minCut`.
-/

public section

namespace Papers.arxiv_2607_16078

open scoped ENNReal NNReal BigOperators

/-! ### Dual Feasibility, Weak Duality, and Complementary Slackness -/

section WeakDuality

variable {V : Type*}

/-- A dual solution `y : Sym2 V → ℝ≥0` for weighted vertex cover on `(G, c)` assigns
nonnegative weights supported on `G.edgeSet` whose incident sum at every vertex `v` is at most
`c v`. -/
structure IsDualFeasible [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : V → ℝ≥0) (y : Sym2 V → ℝ≥0) : Prop where
  /-- Only edges of `G` carry positive dual weight. -/
  support_subset : ∀ e, y e ≠ 0 → e ∈ G.edgeSet
  /-- At every vertex `v`, the sum of incident dual weights is at most `c v`. -/
  vertex_le : ∀ v : V, ∑ e ∈ G.incidenceFinset v, y e ≤ c v

/-- Integral dual feasibility for `y : Sym2 V → ℕ` and integer vertex weights `c : V → ℕ`. -/
structure IsNatDualFeasible [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : V → ℕ) (y : Sym2 V → ℕ) : Prop where
  /-- Only edges of `G` carry positive dual weight. -/
  support_subset : ∀ e, y e ≠ 0 → e ∈ G.edgeSet
  /-- At every vertex `v`, the sum of incident dual weights is at most `c v`. -/
  vertex_le : ∀ v : V, ∑ e ∈ G.incidenceFinset v, y e ≤ c v

private lemma sum_incidenceFinset_eq_sum_neighborFinset {M : Type*} [AddCommMonoid M]
    [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) (y : Sym2 V → M) :
    ∑ e ∈ G.incidenceFinset v, y e = ∑ w ∈ G.neighborFinset v, y s(v, w) := by
  symm
  refine Finset.sum_nbij (fun w => s(v, w)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro w hw
    rw [SimpleGraph.mem_incidenceFinset, SimpleGraph.mk'_mem_incidenceSet_left_iff]
    exact (G.mem_neighborFinset v w).mp hw
  · intro w₁ _ w₂ _ h
    simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
    rcases h with ⟨_, h⟩ | ⟨rfl, rfl⟩
    · exact h
    · rfl
  · intro e he
    rw [Finset.mem_coe, SimpleGraph.mem_incidenceFinset] at he
    induction e using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mk'_mem_incidenceSet_iff] at he
      rcases he.2 with rfl | rfl
      · exact ⟨b, Finset.mem_coe.mpr ((G.mem_neighborFinset v b).mpr he.1), rfl⟩
      · exact ⟨a, Finset.mem_coe.mpr ((G.mem_neighborFinset v a).mpr he.1.symm), Sym2.eq_swap⟩

/-- Double-counting identity relating vertex-incidence sums over `X` to edge weights weighted by
the number of endpoints of `e` in `X`. -/
theorem sum_incidence_eq_sum_edges_mul_card [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (X : Finset V) (y : Sym2 V → ℝ≥0) :
    ∑ v ∈ X, ∑ e ∈ G.incidenceFinset v, y e =
      ∑ e ∈ G.edgeFinset, ((X.filter fun v => v ∈ e).card : ℝ≥0) * y e := by
  have h1 :
      ∑ v ∈ X, ∑ e ∈ G.incidenceFinset v, y e =
        ∑ v ∈ X, ∑ e ∈ G.edgeFinset, if v ∈ e then y e else 0 := by
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [SimpleGraph.incidenceFinset_eq_filter, Finset.sum_filter]
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

/-- Every edge of `G` has at least one endpoint in any vertex cover `X`. -/
theorem one_le_card_endpoints_of_isVertexCover {G : SimpleGraph V} {X : Finset V}
    [DecidableEq V] (hX : G.IsVertexCover (X : Set V)) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    1 ≤ (X.filter fun v => v ∈ e).card := by
  induction e using Sym2.ind with
  | _ u v =>
    have hadj : G.Adj u v := he
    rcases hX hadj with hu | hv
    · exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hu, by simp⟩⟩
    · exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hv, by simp⟩⟩

/-- Weak duality for weighted vertex cover: for any dual-feasible `y` and any vertex cover `X`,
`∑_{e ∈ E} y(e) ≤ ∑_{v ∈ X} c(v)`. -/
theorem weak_duality_vc [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {c : V → ℝ≥0} {y : Sym2 V → ℝ≥0} (hy : IsDualFeasible G c y)
    {X : Finset V} (hX : G.IsVertexCover (X : Set V)) :
    ∑ e ∈ G.edgeFinset, y e ≤ ∑ v ∈ X, c v := by
  calc
    ∑ e ∈ G.edgeFinset, y e
        ≤ ∑ e ∈ G.edgeFinset, ((X.filter fun v => v ∈ e).card : ℝ≥0) * y e := by
          refine Finset.sum_le_sum fun e he => ?_
          have h1 : (1 : ℝ≥0) ≤ ((X.filter fun v => v ∈ e).card : ℝ≥0) := by
            exact_mod_cast one_le_card_endpoints_of_isVertexCover hX
              (SimpleGraph.mem_edgeFinset.mp he)
          exact le_mul_of_one_le_left bot_le h1
    _ = ∑ v ∈ X, ∑ e ∈ G.incidenceFinset v, y e :=
        (sum_incidence_eq_sum_edges_mul_card G X y).symm
    _ ≤ ∑ v ∈ X, c v := Finset.sum_le_sum fun v _ => hy.vertex_le v

/-- Complementary slackness for weighted vertex cover: if `∑_{e ∈ E} y(e) = ∑_{v ∈ X} c(v)` for
dual-feasible `y` and vertex cover `X`, then:
(1) every `v ∈ X` satisfies `∑_{e ∋ v} y(e) = c(v)`, and
(2) every edge `{u, v}` with `y s(u, v) > 0` has exactly one endpoint in `X`. -/
theorem complementary_slackness_vc [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {c : V → ℝ≥0} {y : Sym2 V → ℝ≥0} (hy : IsDualFeasible G c y)
    {X : Finset V} (hX : G.IsVertexCover (X : Set V))
    (heq : ∑ e ∈ G.edgeFinset, y e = ∑ v ∈ X, c v) :
    (∀ v ∈ X, ∑ e ∈ G.incidenceFinset v, y e = c v) ∧
    (∀ u v, G.Adj u v → 0 < y s(u, v) → (u ∈ X ∧ v ∉ X) ∨ (u ∉ X ∧ v ∈ X)) := by
  have hle_e : ∀ e ∈ G.edgeFinset, y e ≤ ((X.filter fun w => w ∈ e).card : ℝ≥0) * y e := by
    intro e he
    have h1 : (1 : ℝ≥0) ≤ ((X.filter fun w => w ∈ e).card : ℝ≥0) := by
      exact_mod_cast one_le_card_endpoints_of_isVertexCover hX (SimpleGraph.mem_edgeFinset.mp he)
    exact le_mul_of_one_le_left bot_le h1
  have hstep1 :
      ∑ e ∈ G.edgeFinset, y e ≤
        ∑ e ∈ G.edgeFinset, ((X.filter fun v => v ∈ e).card : ℝ≥0) * y e :=
    Finset.sum_le_sum hle_e
  have hstep2 : ∑ v ∈ X, ∑ e ∈ G.incidenceFinset v, y e ≤ ∑ v ∈ X, c v :=
    Finset.sum_le_sum fun v _ => hy.vertex_le v
  have hmid := sum_incidence_eq_sum_edges_mul_card G X y
  have heq1 :
      ∑ e ∈ G.edgeFinset, y e =
        ∑ e ∈ G.edgeFinset, ((X.filter fun v => v ∈ e).card : ℝ≥0) * y e := by
    apply le_antisymm hstep1
    rw [← hmid]
    exact hstep2.trans_eq heq.symm
  have heq2 : ∑ v ∈ X, ∑ e ∈ G.incidenceFinset v, y e = ∑ v ∈ X, c v := by
    apply le_antisymm hstep2
    rw [hmid, ← heq1, heq]
  constructor
  · intro v hv
    exact (Finset.sum_eq_sum_iff_of_le (fun w _ => hy.vertex_le w)).mp heq2 v hv
  · intro u v hadj hypos
    have hmem : s(u, v) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hadj
    have hcard_eq :
        y s(u, v) = ((X.filter fun w => w ∈ s(u, v)).card : ℝ≥0) * y s(u, v) :=
      (Finset.sum_eq_sum_iff_of_le hle_e).mp heq1 s(u, v) hmem
    have hcard1 : (X.filter fun w => w ∈ s(u, v)).card = 1 := by
      have h1 : (1 : ℝ≥0) * y s(u, v) =
          ((X.filter fun w => w ∈ s(u, v)).card : ℝ≥0) * y s(u, v) := by
        simpa only [one_mul] using hcard_eq
      have h2 := mul_right_cancel₀ hypos.ne' h1
      exact_mod_cast h2.symm
    rcases hX hadj with hu | hv
    · have huX : u ∈ X := Finset.mem_coe.mp hu
      by_cases hvX : v ∈ X
      · exfalso
        have hpair : ({u, v} : Finset V) ⊆ X.filter (fun w => w ∈ s(u, v)) := by
          intro w hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨huX, by simp⟩
          · exact Finset.mem_filter.mpr ⟨hvX, by simp⟩
        have h2le : 2 ≤ (X.filter fun w => w ∈ s(u, v)).card := by
          rw [← Finset.card_pair hadj.ne]
          exact Finset.card_le_card hpair
        omega
      · exact Or.inl ⟨huX, hvX⟩
    · have hvX : v ∈ X := Finset.mem_coe.mp hv
      by_cases huX : u ∈ X
      · exfalso
        have hpair : ({u, v} : Finset V) ⊆ X.filter (fun w => w ∈ s(u, v)) := by
          intro w hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨huX, by simp⟩
          · exact Finset.mem_filter.mpr ⟨hvX, by simp⟩
        have h2le : 2 ≤ (X.filter fun w => w ∈ s(u, v)).card := by
          rw [← Finset.card_pair hadj.ne]
          exact Finset.card_le_card hpair
        omega
      · exact Or.inr ⟨huX, hvX⟩

end WeakDuality

/-! ### Bipartite Threshold Rounding and Real Strong Duality -/

section RealDuality

/-- Piecewise-midpoint integral of `f` across consecutive intervals of a list `L`. -/
private noncomputable def intervalAvg (f : ℝ → ℝ) : List ℝ → ℝ
  | a :: b :: rest => (b - a) * f ((a + b) / 2) + intervalAvg f (b :: rest)
  | _ => 0

private lemma intervalAvg_sum {ι : Type*} (s : Finset ι) (w : ι → ℝ) (g : ι → ℝ → ℝ) :
    ∀ L : List ℝ,
      intervalAvg (fun t => ∑ i ∈ s, w i * g i t) L =
        ∑ i ∈ s, w i * intervalAvg (g i) L
  | [] => by simp [intervalAvg]
  | [_] => by simp [intervalAvg]
  | a :: b :: rest => by
    simp only [intervalAvg, intervalAvg_sum s w g (b :: rest), Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

private lemma intervalAvg_ge_mul {f : ℝ → ℝ} {M : ℝ} (hf : ∀ t, M ≤ f t) :
    ∀ {L : List ℝ}, L.IsChain (· < ·) → ∀ a b : ℝ,
      L.head? = some a → L.getLast? = some b → M * (b - a) ≤ intervalAvg f L
  | [], _, _, _, hhead, _ => by simp at hhead
  | [x], _, a, b, hhead, hlast => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast
    rw [← hhead, ← hlast]
    simp [intervalAvg]
  | x :: y :: rest, hL, a, b, hhead, hlast => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    obtain rfl : x = a := hhead
    rw [List.isChain_cons_cons] at hL
    have hlast' : (y :: rest).getLast? = some b := by simpa using hlast
    have ih := intervalAvg_ge_mul hf hL.2 y b rfl hlast'
    have hxy : 0 ≤ y - x := sub_nonneg.mpr hL.1.le
    have hstep : M * (y - x) ≤ (y - x) * f ((x + y) / 2) := by
      nlinarith [hf ((x + y) / 2)]
    simp only [intervalAvg]
    linarith

private lemma lt_of_isChain_lt_mem {a : ℝ} {rest : List ℝ} (hL : (a :: rest).IsChain (· < ·))
    {z : ℝ} (hz : z ∈ rest) : a < z := by
  induction rest generalizing a with
  | nil => simp at hz
  | cons y ys ih =>
    rw [List.isChain_cons_cons] at hL
    rcases List.mem_cons.mp hz with rfl | hys
    · exact hL.1
    · exact hL.1.trans (ih hL.2 hys)

private lemma intervalAvg_indicator_le_zero {α : ℝ} :
    ∀ {L : List ℝ}, L.IsChain (· < ·) → (∀ x ∈ L, α ≤ x) →
      intervalAvg (fun t => if t ≤ α then (1 : ℝ) else 0) L = 0
  | [], _, _ => rfl
  | [_], _, _ => rfl
  | x :: y :: rest, hL, hall => by
    rw [List.isChain_cons_cons] at hL
    have hx : α ≤ x := hall x List.mem_cons_self
    have hnot : ¬((x + y) / 2 ≤ α) := by linarith [hL.1]
    have htail : ∀ z ∈ y :: rest, α ≤ z := fun z hz => hall z (List.mem_cons_of_mem x hz)
    simp [intervalAvg, hnot, intervalAvg_indicator_le_zero hL.2 htail]

private lemma intervalAvg_indicator_le {α : ℝ} :
    ∀ {L : List ℝ} (a : ℝ), L.IsChain (· < ·) → L.head? = some a → α ∈ L →
      intervalAvg (fun t => if t ≤ α then (1 : ℝ) else 0) L = α - a
  | [], _, _, hhead, _ => by simp at hhead
  | [x], a, _, hhead, hmem => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    rw [List.mem_singleton] at hmem
    rw [← hhead, hmem]
    simp [intervalAvg]
  | x :: y :: rest, a, hL, hhead, hmem => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    obtain rfl : x = a := hhead
    rw [List.isChain_cons_cons] at hL
    rcases List.mem_cons.mp hmem with rfl | htail
    · have hnot : ¬((α + y) / 2 ≤ α) := by linarith [hL.1]
      have hge : ∀ z ∈ y :: rest, α ≤ z := fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hys
        · exact hL.1.le
        · exact (hL.1.trans (lt_of_isChain_lt_mem hL.2 hys)).le
      simp [intervalAvg, hnot, intervalAvg_indicator_le_zero hL.2 hge]
    · have hya : y ≤ α := by
        rcases List.mem_cons.mp htail with rfl | hys
        · exact le_rfl
        · exact (lt_of_isChain_lt_mem hL.2 hys).le
      have hmid : (x + y) / 2 ≤ α := by linarith [hL.1]
      have ih := intervalAvg_indicator_le y hL.2 rfl htail
      rw [intervalAvg, ite_eq_left hmid, mul_one, ih]
      ring

private lemma intervalAvg_indicator_lt_all {β : ℝ} :
    ∀ {L : List ℝ} (a b : ℝ), L.IsChain (· < ·) → L.head? = some a → L.getLast? = some b →
      β ≤ a → intervalAvg (fun t => if β < t then (1 : ℝ) else 0) L = b - a
  | [], _, _, _, hhead, _, _ => by simp at hhead
  | [x], a, b, _, hhead, hlast, _ => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast
    rw [← hhead, ← hlast]
    simp [intervalAvg]
  | x :: y :: rest, a, b, hL, hhead, hlast, hβ => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    obtain rfl : x = a := hhead
    rw [List.isChain_cons_cons] at hL
    have hlast' : (y :: rest).getLast? = some b := by simpa using hlast
    have hmid : β < (x + y) / 2 := by linarith [hL.1]
    have ih := intervalAvg_indicator_lt_all y b hL.2 rfl hlast' (hβ.trans hL.1.le)
    rw [intervalAvg, ite_eq_left hmid, mul_one, ih]
    ring

private lemma intervalAvg_indicator_lt {β : ℝ} :
    ∀ {L : List ℝ} (b : ℝ), L.IsChain (· < ·) → L.getLast? = some b → β ∈ L →
      intervalAvg (fun t => if β < t then (1 : ℝ) else 0) L = b - β
  | [], _, _, hlast, _ => by simp at hlast
  | [x], b, _, hlast, hmem => by
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast
    rw [List.mem_singleton] at hmem
    rw [← hlast, hmem]
    simp [intervalAvg]
  | x :: y :: rest, b, hL, hlast, hmem => by
    rw [List.isChain_cons_cons] at hL
    have hlast' : (y :: rest).getLast? = some b := by simpa using hlast
    rcases List.mem_cons.mp hmem with rfl | htail
    · have hmid : β < (β + y) / 2 := by linarith [hL.1]
      have hrest := intervalAvg_indicator_lt_all y b hL.2 rfl hlast' hL.1.le
      rw [intervalAvg, ite_eq_left hmid, mul_one, hrest]
      ring
    · have hyβ : y ≤ β := by
        rcases List.mem_cons.mp htail with rfl | hys
        · exact le_rfl
        · exact (lt_of_isChain_lt_mem hL.2 hys).le
      have hnot : ¬(β < (x + y) / 2) := by linarith [hL.1]
      have ih := intervalAvg_indicator_lt b hL.2 hlast' htail
      rw [intervalAvg, ite_eq_right hnot, mul_zero, zero_add, ih]

/-- Bipartite vertex-cover LP integrality (threshold rounding): every fractional vertex cover
`x : V → ℝ` of a bipartite graph dominates an integral vertex cover of weight at most
`∑ v, c v * x v`. -/
private theorem exists_vc_le_fractional {V : Type*} [Fintype V]
    {G : SimpleGraph V} {s t : Set V} (hBip : G.IsBipartiteWith s t) (c : V → ℝ≥0)
    (x : V → ℝ) (hx0 : ∀ v, 0 ≤ x v) (hxEdge : ∀ u v, G.Adj u v → 1 ≤ x u + x v) :
    ∃ X : Finset V, G.IsVertexCover (X : Set V) ∧
      (∑ v ∈ X, (c v : ℝ)) ≤ ∑ v : V, (c v : ℝ) * x v := by
  classical
  let x' : V → ℝ := fun v => min (x v) 1
  have hx'0 : ∀ v, 0 ≤ x' v := fun v => le_min (hx0 v) zero_le_one
  have hx'1 : ∀ v, x' v ≤ 1 := fun v => min_le_right _ _
  have hx'le : ∀ v, x' v ≤ x v := fun v => min_le_left _ _
  have hx'Edge : ∀ u v, G.Adj u v → 1 ≤ x' u + x' v := by
    intro u v huv
    have h := hxEdge u v huv
    simp only [x', min_def]
    split_ifs <;> linarith [hx0 u, hx0 v]
  let thresh : V → ℝ := fun v => if v ∈ s then x' v else 1 - x' v
  let pts : Finset ℝ := insert 0 (insert 1 (Finset.univ.image thresh))
  let L : List ℝ := pts.sort (· ≤ ·)
  have hmemL : ∀ r : ℝ, r ∈ L ↔ r ∈ pts := fun r => Finset.mem_sort (· ≤ ·)
  have hpairLT : L.Pairwise (· < ·) := pts.sortedLT_sort.pairwise
  have hchain : L.IsChain (· < ·) := hpairLT.isChain
  have h0in : (0 : ℝ) ∈ L := (hmemL 0).mpr (Finset.mem_insert_self _ _)
  have h1in : (1 : ℝ) ∈ L :=
    (hmemL 1).mpr (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hpts_ge0 : ∀ r ∈ pts, 0 ≤ r := by
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr1
    · exact le_rfl
    · rcases Finset.mem_insert.mp hr1 with rfl | hr2
      · exact zero_le_one
      · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hr2
        dsimp only [thresh]
        split_ifs
        · exact hx'0 v
        · linarith [hx'1 v]
  have hpts_le1 : ∀ r ∈ pts, r ≤ 1 := by
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr1
    · exact zero_le_one
    · rcases Finset.mem_insert.mp hr1 with rfl | hr2
      · exact le_rfl
      · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hr2
        dsimp only [thresh]
        split_ifs
        · exact hx'1 v
        · linarith [hx'0 v]
  have hLne : L ≠ [] := List.ne_nil_of_mem h0in
  have hhead0 : L.head? = some 0 := by
    cases hL : L with
    | nil => exact absurd hL hLne
    | cons a rest =>
      rw [List.head?_cons, Option.some.injEq]
      have ha0 : 0 ≤ a := hpts_ge0 a ((hmemL a).mp (hL ▸ List.mem_cons_self))
      have h0a : a ≤ 0 := by
        rw [hL] at h0in hchain
        rcases List.mem_cons.mp h0in with rfl | hrest
        · exact le_rfl
        · exact (lt_of_isChain_lt_mem hchain hrest).le
      linarith
  have hlast1 : L.getLast? = some 1 := by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr hLne)
    rw [hb, Option.some.injEq]
    have hbmem : b ∈ L := List.mem_of_getLast? hb
    have hb1 : b ≤ 1 := hpts_le1 b ((hmemL b).mp hbmem)
    have h1b : 1 ≤ b := by
      have hp : L.Pairwise (· ≤ ·) := hpairLT.imp le_of_lt
      have hlast_eq : L = L.dropLast ++ [b] := by
        have hgl : L.getLast hLne = b := by
          rw [List.getLast?_eq_some_getLast hLne, Option.some.injEq] at hb
          exact hb
        rw [← hgl]
        exact (List.dropLast_append_getLast hLne).symm
      rw [hlast_eq] at h1in hp
      rcases List.mem_append.mp h1in with hpre | hsing
      · exact (List.pairwise_append.mp hp).2.2 1 hpre b List.mem_cons_self
      · rw [List.mem_singleton] at hsing
        exact hsing.le
    linarith
  let cutCover : ℝ → Finset V := fun θ =>
    Finset.univ.filter fun v => if v ∈ s then θ ≤ x' v else 1 - x' v < θ
  have hcutCover : ∀ θ : ℝ, G.IsVertexCover (cutCover θ : Set V) := by
    intro θ u v huv
    rcases hBip.mem_of_adj huv with ⟨hu, hv⟩ | ⟨hv, hu⟩
    · have hvn : v ∉ s := Set.disjoint_right.mp hBip.disjoint hv
      by_cases hθ : θ ≤ x' u
      · left; exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hu, hθ]⟩)
      · right
        have hlt : 1 - x' v < θ := by linarith [hx'Edge u v huv]
        exact Finset.mem_coe.mpr
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hvn, hlt]⟩)
    · have hun : u ∉ s := Set.disjoint_right.mp hBip.disjoint hv
      by_cases hθ : θ ≤ x' v
      · right
        exact Finset.mem_coe.mpr
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hu, hθ]⟩)
      · left
        have hlt : 1 - x' u < θ := by linarith [hx'Edge u v huv]
        exact Finset.mem_coe.mpr
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hun, hlt]⟩)
  let f : ℝ → ℝ := fun θ => ∑ v ∈ cutCover θ, (c v : ℝ)
  have hf_eq : ∀ θ, f θ = ∑ v : V, (c v : ℝ) *
      (if v ∈ s then if θ ≤ x' v then 1 else 0 else if 1 - x' v < θ then 1 else 0) := by
    intro θ
    dsimp only [f, cutCover]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> ring
  have havg_eq : intervalAvg f L = ∑ v : V, (c v : ℝ) * x' v := by
    have hfun : f = fun θ => ∑ v : V, (c v : ℝ) *
        (if v ∈ s then if θ ≤ x' v then 1 else 0 else if 1 - x' v < θ then 1 else 0) :=
      funext hf_eq
    rw [hfun, intervalAvg_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    congr 1
    have htv : thresh v ∈ L :=
      (hmemL _).mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩)))
    by_cases hvs : v ∈ s
    · have htv' : x' v ∈ L := by simpa [thresh, hvs] using htv
      have hfn : (fun t => if v ∈ s then if t ≤ x' v then (1 : ℝ) else 0
          else if 1 - x' v < t then 1 else 0) = (fun t => if t ≤ x' v then 1 else 0) :=
        funext fun t => ite_eq_left hvs
      rw [hfn, intervalAvg_indicator_le 0 hchain hhead0 htv', sub_zero]
    · have htv' : 1 - x' v ∈ L := by simpa [thresh, hvs] using htv
      have hfn : (fun t => if v ∈ s then if t ≤ x' v then (1 : ℝ) else 0
          else if 1 - x' v < t then 1 else 0) = (fun t => if 1 - x' v < t then 1 else 0) :=
        funext fun t => ite_eq_right hvs
      rw [hfn, intervalAvg_indicator_lt 1 hchain hlast1 htv']
      ring
  obtain ⟨X, hXmin⟩ := exists_isMinVertexCover G (fun v => (c v : ℝ≥0∞))
  refine ⟨X, hXmin.isCover, ?_⟩
  let M : ℝ := ∑ v ∈ X, (c v : ℝ)
  have hMle : ∀ θ, M ≤ f θ := by
    intro θ
    have hle := hXmin.min_le (cutCover θ) (hcutCover θ)
    rw [vcWeight_coe_eq_sum, vcWeight_coe_eq_sum] at hle
    have hnn : ∑ v ∈ X, c v ≤ ∑ v ∈ cutCover θ, c v := ENNReal.coe_le_coe.mp hle
    have hreal : ((∑ v ∈ X, c v : ℝ≥0) : ℝ) ≤ ((∑ v ∈ cutCover θ, c v : ℝ≥0) : ℝ) := hnn
    simpa only [M, f, NNReal.coe_sum] using hreal
  have hbound := intervalAvg_ge_mul hMle hchain 0 1 hhead0 hlast1
  rw [sub_zero, mul_one, havg_eq] at hbound
  refine hbound.trans (Finset.sum_le_sum fun v _ => ?_)
  exact mul_le_mul_of_nonneg_left (hx'le v) (NNReal.coe_nonneg (c v))

/-- **Strong LP duality for weighted vertex cover on finite bipartite graphs** (Section 2.3):
for any finite bipartite graph `G` and nonnegative real vertex weights `c : V → ℝ≥0`, there
exists a dual-feasible edge weighting `y : Sym2 V → ℝ≥0` with
`∑_{e ∈ E} y(e) = vcOptNNReal G c`. -/
theorem exists_optimal_dual_real {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hBip : G.IsBipartite) (c : V → ℝ≥0) :
    ∃ y : Sym2 V → ℝ≥0, IsDualFeasible G c y ∧ ∑ e ∈ G.edgeFinset, y e = vcOptNNReal G c := by
  classical
  open Matrix in
  obtain ⟨s, t, hst⟩ := hBip.exists_isBipartiteWith
  let A : Matrix V G.edgeFinset ℝ := Matrix.of fun v e => if v ∈ e.1 then 1 else 0
  let b : V → ℝ := fun v => (c v : ℝ)
  let obj : G.edgeFinset → ℝ := fun _ => 1
  have hP : ∃ y : G.edgeFinset → ℝ, 0 ≤ y ∧ A *ᵥ y ≤ b := by
    refine ⟨0, le_rfl, fun v => ?_⟩
    simp only [Matrix.mulVec_zero, Pi.zero_apply, b]
    exact NNReal.coe_nonneg (c v)
  have hD : ∃ x : V → ℝ, 0 ≤ x ∧ obj ≤ x ᵥ* A := by
    refine ⟨fun _ => 1, fun _ => zero_le_one, fun e => ?_⟩
    simp only [obj, Matrix.vecMul, dotProduct, A, Matrix.of_apply, one_mul]
    rcases e with ⟨e0, he0⟩
    have hex : ∃ u v, G.Adj u v ∧ e0 = s(u, v) := by
      refine Sym2.ind (fun u v h => ⟨u, v, SimpleGraph.mem_edgeFinset.mp h, rfl⟩) e0 he0
    obtain ⟨u, v, _, rfl⟩ := hex
    calc
      (1 : ℝ) = if u ∈ s(u, v) then (1 : ℝ) else 0 := by simp
      _ ≤ ∑ w : V, if w ∈ s(u, v) then (1 : ℝ) else 0 :=
          Finset.single_le_sum (f := fun w => if w ∈ s(u, v) then (1 : ℝ) else 0)
            (fun w _ => by split_ifs <;> norm_num) (Finset.mem_univ u)
  obtain ⟨val, ⟨⟨y0, ⟨hy0_nonneg, hy0_le⟩, hy0_eq⟩, _⟩, ⟨⟨x0, ⟨hx0_nonneg, hx0_ge⟩, hx0_eq⟩, _⟩⟩ :=
    Matrix.exists_isGreatest_isLeast_dotProduct_of_nonneg A b obj hP hD
  have hxEdge : ∀ u v, G.Adj u v → 1 ≤ x0 u + x0 v := by
    intro u v huv
    let e : G.edgeFinset := ⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr huv⟩
    have hge := hx0_ge e
    simp only [obj, Matrix.vecMul, dotProduct, A, Matrix.of_apply, e] at hge
    have hsum :
        (∑ w : V, x0 w * if w ∈ s(u, v) then (1 : ℝ) else 0) = x0 u + x0 v := by
      have hpair : ({u, v} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hpair]
      · rw [Finset.sum_pair huv.ne]
        simp
      · intro w _ hwnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hwnot
        have hnotmem : w ∉ s(u, v) := by simp [hwnot.1, hwnot.2]
        simp [hnotmem]
    linarith
  obtain ⟨X, hXcov, hXle⟩ := exists_vc_le_fractional hst c x0 hx0_nonneg hxEdge
  let y : Sym2 V → ℝ≥0 := fun e =>
    if h : e ∈ G.edgeFinset then ⟨y0 ⟨e, h⟩, hy0_nonneg ⟨e, h⟩⟩ else 0
  have hyFeas : IsDualFeasible G c y := by
    refine ⟨fun e hne => ?_, fun v => ?_⟩
    · by_contra hnot
      have hnot' : e ∉ G.edgeFinset := fun h => hnot (SimpleGraph.mem_edgeFinset.mp h)
      exact hne (by simp [y, hnot'])
    · have hle := hy0_le v
      simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply, b] at hle
      rw [← NNReal.coe_le_coe, NNReal.coe_sum]
      refine le_trans (le_of_eq ?_) hle
      have h1 :
          ∑ e ∈ G.incidenceFinset v, (y e : ℝ) =
            ∑ e ∈ G.edgeFinset, if v ∈ e then (y e : ℝ) else 0 := by
        rw [SimpleGraph.incidenceFinset_eq_filter, Finset.sum_filter]
      rw [h1, ← Finset.sum_attach G.edgeFinset]
      refine Finset.sum_congr rfl fun e _ => ?_
      simp only [y, e.2, ↓reduceDIte]
      split_ifs
      · simp only [one_mul]; rfl
      · simp
  have hsum_y : (∑ e ∈ G.edgeFinset, (y e : ℝ)) = val := by
    rw [← Finset.sum_attach G.edgeFinset, ← hy0_eq]
    simp only [dotProduct, obj, one_mul]
    refine Finset.sum_congr rfl fun e _ => by simp only [y, e.2, ↓reduceDIte]; rfl
  have hxdot : x0 ⬝ᵥ b = ∑ v : V, (c v : ℝ) * x0 v := by
    simp only [dotProduct, b]
    refine Finset.sum_congr rfl fun v _ => mul_comm _ _
  have hx0_eq' : x0 ⬝ᵥ b = val := hx0_eq
  have hXle_y : ∑ v ∈ X, c v ≤ ∑ e ∈ G.edgeFinset, y e := by
    rw [← NNReal.coe_le_coe, NNReal.coe_sum, NNReal.coe_sum, hsum_y, ← hx0_eq', hxdot]
    exact hXle
  have hy_le_opt : ∑ e ∈ G.edgeFinset, y e ≤ vcOptNNReal G c := by
    obtain ⟨Xopt, hXopt⟩ := exists_isMinVertexCover G (fun v => (c v : ℝ≥0∞))
    have hopt_eq : vcOptNNReal G c = ∑ v ∈ Xopt, c v := by
      rw [← ENNReal.coe_inj, coe_vcOptNNReal, ← hXopt.vcWeight_eq_vcOpt, vcWeight_coe_eq_sum]
    rw [hopt_eq]
    exact weak_duality_vc hyFeas hXopt.isCover
  have hopt_le_X : vcOptNNReal G c ≤ ∑ v ∈ X, c v := by
    rw [← ENNReal.coe_le_coe, coe_vcOptNNReal, ← vcWeight_coe_eq_sum]
    exact vcOpt_le_of_isVertexCover (c := fun v => (c v : ℝ≥0∞)) hXcov
  exact ⟨y, hyFeas, le_antisymm hy_le_opt (hopt_le_X.trans hXle_y)⟩

end RealDuality

/-! ### Integral Dual Existence via Max-Flow / Min-Cut -/

section NatDuality

open Cslib.Algorithms.Lean.MaxFlow

/-- Vertices of the auxiliary `s`-`t` flow network for weighted bipartite vertex cover:
`none` = source, `some none` = sink, `some (some v)` = graph vertex `v`. -/
private abbrev FlowVert (V : Type*) := Option (Option V)

/-- **Integral optimal dual for integer-weighted bipartite vertex cover** (Section 2.3):
for any finite bipartite graph `G` and weights `c : V → ℕ`, there exists an integral dual
solution `y : Sym2 V → ℕ` with `∑_{e ∈ E} y(e) = vcOptNat G c`. -/
theorem exists_optimal_dual_nat {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hBip : G.IsBipartite) (c : V → ℕ) :
    ∃ y : Sym2 V → ℕ, IsNatDualFeasible G c y ∧ ∑ e ∈ G.edgeFinset, y e = vcOptNat G c := by
  classical
  obtain ⟨s, t, hst⟩ := hBip.exists_isBipartiteWith
  let M : ℕ := (∑ v : V, c v) + 1
  let N : Network (FlowVert V) := {
    s := none
    t := some none
    cap := fun a b =>
      match a, b with
      | none, some (some u) => if u ∈ s then c u else 0
      | some (some v), some none => if v ∈ t then c v else 0
      | some (some u), some (some v) => if u ∈ s ∧ v ∈ t ∧ G.Adj u v then M else 0
      | _, _ => 0
  }
  have hst_ne : N.s ≠ N.t := by simp [N]
  obtain ⟨f, S, _, hSmin, hval⟩ := Network.exists_maxFlow_eq_minCut (N := N) hst_ne
  -- Show `cutCapacity S < M` so `S` cuts no cross-edge `(u, v)` with `u ∈ s, v ∈ t, G.Adj u v`.
  have hcut_src : N.IsCut {N.s} := ⟨Finset.mem_singleton_self _, by simp [N]⟩
  have hcap_src : N.cutCapacity {N.s} < M := by
    have hle : N.cutCapacity {N.s} ≤ ∑ v : V, c v := by
      simp only [Network.cutCapacity, Finset.sum_singleton]
      have hsub :
          ∑ b ∈ Finset.univ \ ({N.s} : Finset (FlowVert V)), N.cap N.s b ≤
            ∑ b : FlowVert V, N.cap N.s b :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      refine hsub.trans ?_
      rw [Fintype.sum_option, Fintype.sum_option]
      simp only [N, zero_add]
      exact Finset.sum_le_sum fun u _ => by split_ifs <;> omega
    omega
  have hcap_S_lt : N.cutCapacity S < M :=
    lt_of_le_of_lt (hSmin.2 {N.s} hcut_src) hcap_src
  -- Every cross-edge `(u, v)` with `u ∈ s, v ∈ t, G.Adj u v` cannot leave `S`.
  have hno_cross : ∀ u v, u ∈ s → v ∈ t → G.Adj u v →
      ¬((some (some u) : FlowVert V) ∈ S ∧ (some (some v) : FlowVert V) ∉ S) := by
    intro u v hus hvt hadj ⟨huS, hvS⟩
    have hMle : M ≤ N.cutCapacity S := by
      have h1 : N.cap (some (some u)) (some (some v)) ≤
          ∑ b ∈ Finset.univ \ S, N.cap (some (some u)) b :=
        Finset.single_le_sum (f := fun b => N.cap (some (some u)) b)
          (fun _ _ => Nat.zero_le _) (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvS⟩)
      have h2 : ∑ b ∈ Finset.univ \ S, N.cap (some (some u)) b ≤ N.cutCapacity S :=
        Finset.single_le_sum (f := fun a => ∑ b ∈ Finset.univ \ S, N.cap a b)
          (fun _ _ => Nat.zero_le _) huS
      have hcap_eq : N.cap (some (some u)) (some (some v)) = M := by
        simp [N, hus, hvt, hadj]
      omega
    omega
  -- Extract the vertex cover `X` from the min-cut `S`.
  let X : Finset V := Finset.univ.filter fun v =>
    (v ∈ s ∧ (some (some v) : FlowVert V) ∉ S) ∨ (v ∈ t ∧ (some (some v) : FlowVert V) ∈ S)
  have hXcov : G.IsVertexCover (X : Set V) := by
    intro u v huv
    rcases hst.mem_of_adj huv with ⟨hus, hvt⟩ | ⟨hut, hvs⟩
    · by_cases huS : (some (some u) : FlowVert V) ∈ S
      · right
        have hvS : (some (some v) : FlowVert V) ∈ S := by
          by_contra hvnot
          exact hno_cross u v hus hvt huv ⟨huS, hvnot⟩
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨hvt, hvS⟩⟩)
      · left
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨hus, huS⟩⟩)
    · by_cases hvS : (some (some v) : FlowVert V) ∈ S
      · left
        have huS : (some (some u) : FlowVert V) ∈ S := by
          by_contra hunot
          exact hno_cross v u hvs hut huv.symm ⟨hvS, hunot⟩
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨hut, huS⟩⟩)
      · right
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨hvs, hvS⟩⟩)
  -- Relate `cutCapacity S` to `∑ v ∈ X, c v`.
  have hcap_eq_X : N.cutCapacity S = ∑ v ∈ X, c v := by
    have hsrcS : (none : FlowVert V) ∈ S := hSmin.1.1
    have hsnkS : (some none : FlowVert V) ∉ S := hSmin.1.2
    have hsum_split : N.cutCapacity S =
        (∑ b ∈ Finset.univ \ S, N.cap none b) +
        (∑ a ∈ S.erase none, ∑ b ∈ Finset.univ \ S, N.cap a b) := by
      rw [Network.cutCapacity, ← Finset.add_sum_erase S _ hsrcS]
    have hpart1 : (∑ b ∈ Finset.univ \ S, N.cap none b) =
        ∑ u : V, if u ∈ s ∧ (some (some u) : FlowVert V) ∉ S then c u else 0 := by
      have hfilt : (Finset.univ \ S : Finset (FlowVert V)) = Finset.univ.filter (· ∉ S) := by
        ext x; simp
      rw [hfilt, Finset.sum_filter, Fintype.sum_option, Fintype.sum_option]
      simp only [N, hsrcS, not_true_eq_false, ↓reduceIte, zero_add]
      have hsnk0 : (if (some none : FlowVert V) ∉ S then (0 : ℕ) else 0) = 0 := by simp
      rw [hsnk0, zero_add]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases h1 : u ∈ s <;> by_cases h2 : (some (some u) : FlowVert V) ∈ S <;> simp [h1, h2]
    have hpart2 : (∑ a ∈ S.erase none, ∑ b ∈ Finset.univ \ S, N.cap a b) =
        ∑ v : V, if v ∈ t ∧ (some (some v) : FlowVert V) ∈ S then c v else 0 := by
      have hinner : ∀ v : V, (some (some v) : FlowVert V) ∈ S →
          ∑ b ∈ Finset.univ \ S, N.cap (some (some v)) b = if v ∈ t then c v else 0 := by
        intro v hvS
        rw [Finset.sum_eq_single (some none)]
        · intro b hb hne
          rcases b with _ | _ | w
          · simp [N]
          · exact absurd rfl hne
          · have hwS : (some (some w) : FlowVert V) ∉ S := (Finset.mem_sdiff.mp hb).2
            simp only [N]
            split_ifs with hcond
            · exact absurd ⟨hvS, hwS⟩ (hno_cross v w hcond.1 hcond.2.1 hcond.2.2)
            · rfl
        · intro hnot
          exact absurd (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hsnkS⟩) hnot
      have h1 :
          ∑ a ∈ S.erase none, ∑ b ∈ Finset.univ \ S, N.cap a b =
            ∑ a : FlowVert V,
              if a ∈ S.erase none then ∑ b ∈ Finset.univ \ S, N.cap a b else 0 := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [h1, Fintype.sum_option, Fintype.sum_option]
      have hsnk_not : (some none : FlowVert V) ∉ S.erase none := fun h =>
        hsnkS (Finset.mem_of_mem_erase h)
      simp only [Finset.notMem_erase, ↓reduceIte, hsnk_not, zero_add]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hvmem : (some (some v) : FlowVert V) ∈ S.erase none ↔
          (some (some v) : FlowVert V) ∈ S := by
        simp [Finset.mem_erase]
      by_cases hvS : (some (some v) : FlowVert V) ∈ S
      · simp [hvmem, hvS, hinner v hvS]
      · simp [hvmem, hvS]
    rw [hsum_split, hpart1, hpart2, ← Finset.sum_add_distrib]
    have hXsum : ∑ v ∈ X, c v = ∑ v : V, if v ∈ X then c v else 0 := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [hXsum]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hdisj : ¬(v ∈ s ∧ v ∈ t) := fun ⟨h1, h2⟩ => Set.disjoint_left.mp hst.disjoint h1 h2
    by_cases hvs : v ∈ s <;> by_cases hvt : v ∈ t <;>
      by_cases hvS : (some (some v) : FlowVert V) ∈ S <;>
      simp [X, hvs, hvt, hvS] at hdisj ⊢
  -- Define integral edge dual `y : Sym2 V → ℕ` from the flow `f` on `s × t` edges.
  let y : Sym2 V → ℕ := fun e =>
    Sym2.lift ⟨fun u v =>
      if u ∈ s ∧ v ∈ t ∧ G.Adj u v then f (some (some u)) (some (some v))
      else if v ∈ s ∧ u ∈ t ∧ G.Adj u v then f (some (some v)) (some (some u))
      else 0, by
      intro u v
      dsimp only
      have hdisj_uv : ¬((u ∈ s ∧ v ∈ t ∧ G.Adj u v) ∧ (v ∈ s ∧ u ∈ t ∧ G.Adj v u)) := by
        rintro ⟨⟨hus, _, _⟩, ⟨_, hut, _⟩⟩
        exact Set.disjoint_left.mp hst.disjoint hus hut
      by_cases h1 : u ∈ s ∧ v ∈ t ∧ G.Adj u v
      · have h2 : ¬(v ∈ s ∧ u ∈ t ∧ G.Adj v u) := fun h => hdisj_uv ⟨h1, h⟩
        have h1' : u ∈ s ∧ v ∈ t ∧ G.Adj v u := ⟨h1.1, h1.2.1, h1.2.2.symm⟩
        rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left h1']
      · by_cases h2 : v ∈ s ∧ u ∈ t ∧ G.Adj v u
        · have h1' : ¬(u ∈ s ∧ v ∈ t ∧ G.Adj v u) := fun h =>
            h1 ⟨h.1, h.2.1, h.2.2.symm⟩
          have h2' : v ∈ s ∧ u ∈ t ∧ G.Adj u v := ⟨h2.1, h2.2.1, h2.2.2.symm⟩
          rw [ite_eq_right h1, ite_eq_left h2', ite_eq_left h2]
        · have h1' : ¬(u ∈ s ∧ v ∈ t ∧ G.Adj v u) := fun h =>
            h1 ⟨h.1, h.2.1, h.2.2.symm⟩
          have h2' : ¬(v ∈ s ∧ u ∈ t ∧ G.Adj u v) := fun h =>
            h2 ⟨h.1, h.2.1, h.2.2.symm⟩
          rw [ite_eq_right h1, ite_eq_right h2', ite_eq_right h2, ite_eq_right h1']⟩ e
  have hy_edge : ∀ u v, u ∈ s → v ∈ t → G.Adj u v →
      y s(u, v) = f (some (some u)) (some (some v)) := by
    intro u v hus hvt hadj
    simp [y, hus, hvt, hadj]
  -- Flow zero on all zero-capacity arcs.
  have hf_zero : ∀ a b, N.cap a b = 0 → f a b = 0 := fun a b h =>
    Nat.le_zero.mp (h ▸ f.le_cap a b)
  -- Check `IsNatDualFeasible G c y`.
  have hyFeas : IsNatDualFeasible G c y := by
    refine ⟨fun e hne => ?_, fun v => ?_⟩
    · induction e using Sym2.ind with
      | _ u w =>
        simp only [y, Sym2.lift_mk] at hne
        split_ifs at hne with h1 h2
        · exact h1.2.2
        · exact h2.2.2
        · exact absurd rfl hne
    · by_cases hvs : v ∈ s
      · have hvt : v ∉ t := Set.disjoint_left.mp hst.disjoint hvs
        have hcons := f.conserve (some (some v)) (by simp [N]) (by simp [N])
        have hin : ∑ a : FlowVert V, f a (some (some v)) = f none (some (some v)) := by
          rw [Finset.sum_eq_single none]
          · intro a _ ha
            apply hf_zero
            rcases a with _ | _ | u
            · exact absurd rfl ha
            · simp [N]
            · simp [N, hvt]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hout : ∑ b : FlowVert V, f (some (some v)) b =
            ∑ w ∈ G.neighborFinset v, f (some (some v)) (some (some w)) := by
          rw [Fintype.sum_option, Fintype.sum_option]
          have h0 : f (some (some v)) none = 0 := hf_zero _ _ (by simp [N])
          have h1 : f (some (some v)) (some none) = 0 := hf_zero _ _ (by simp [N, hvt])
          rw [h0, h1, zero_add, zero_add]
          rw [← Finset.sum_subset (Finset.subset_univ (G.neighborFinset v))]
          intro w _ hwnot
          apply hf_zero
          have hna : ¬G.Adj v w := fun h => hwnot ((G.mem_neighborFinset v w).mpr h)
          simp [N, hna]
        have hinc : ∑ e ∈ G.incidenceFinset v, y e =
            ∑ w ∈ G.neighborFinset v, f (some (some v)) (some (some w)) := by
          rw [sum_incidenceFinset_eq_sum_neighborFinset]
          refine Finset.sum_congr rfl fun w hw => ?_
          have hadj : G.Adj v w := (G.mem_neighborFinset v w).mp hw
          have hwt : w ∈ t := hst.mem_of_mem_adj hvs hadj
          exact hy_edge v w hvs hwt hadj
        have hcap := f.le_cap none (some (some v))
        simp only [N, hvs, ↓reduceIte] at hcap
        rw [hinc, ← hout, ← hcons, hin]
        exact hcap
      · by_cases hvt : v ∈ t
        · have hcons := f.conserve (some (some v)) (by simp [N]) (by simp [N])
          have hout : ∑ b : FlowVert V, f (some (some v)) b =
              f (some (some v)) (some none) := by
            rw [Finset.sum_eq_single (some none)]
            · intro b _ hb
              apply hf_zero
              rcases b with _ | _ | w
              · simp [N]
              · exact absurd rfl hb
              · simp [N, hvs]
            · intro h; exact absurd (Finset.mem_univ _) h
          have hin : ∑ a : FlowVert V, f a (some (some v)) =
              ∑ u ∈ G.neighborFinset v, f (some (some u)) (some (some v)) := by
            rw [Fintype.sum_option, Fintype.sum_option]
            have h0 : f none (some (some v)) = 0 := hf_zero _ _ (by simp [N, hvs])
            have h1 : f (some none) (some (some v)) = 0 := hf_zero _ _ (by simp [N])
            rw [h0, h1, zero_add, zero_add]
            rw [← Finset.sum_subset (Finset.subset_univ (G.neighborFinset v))]
            intro u _ hunot
            apply hf_zero
            have hna : ¬G.Adj u v := fun h => hunot ((G.mem_neighborFinset v u).mpr h.symm)
            simp [N, hna]
          have hinc : ∑ e ∈ G.incidenceFinset v, y e =
              ∑ u ∈ G.neighborFinset v, f (some (some u)) (some (some v)) := by
            rw [sum_incidenceFinset_eq_sum_neighborFinset]
            refine Finset.sum_congr rfl fun u hu => ?_
            have hadj : G.Adj v u := (G.mem_neighborFinset v u).mp hu
            have hus : u ∈ s := hst.mem_of_mem_adj' hvt hadj.symm
            simpa only [Sym2.eq_swap] using hy_edge u v hus hvt hadj.symm
          have hcap := f.le_cap (some (some v)) (some none)
          simp only [N, hvt, ↓reduceIte] at hcap
          rw [hinc, ← hin, hcons, hout]
          exact hcap
        · have hempty : G.incidenceFinset v = ∅ := by
            ext e
            simp only [SimpleGraph.mem_incidenceFinset, Finset.notMem_empty, iff_false]
            induction e using Sym2.ind with
            | _ a b =>
              rw [SimpleGraph.mk'_mem_incidenceSet_iff]
              rintro ⟨hadj, rfl | rfl⟩
              · rcases hst.mem_of_adj hadj with ⟨h1, _⟩ | ⟨h2, _⟩
                · exact hvs h1
                · exact hvt h2
              · rcases hst.mem_of_adj hadj with ⟨_, h2⟩ | ⟨_, h1⟩
                · exact hvt h2
                · exact hvs h1
          simp [hempty]
  -- Show `∑ e ∈ G.edgeFinset, y e = f.value = cutCapacity S = ∑ v ∈ X, c v`.
  have hsum_y_eq_val : ((∑ e ∈ G.edgeFinset, y e : ℕ) : ℤ) = f.value := by
    have hfin : ∑ a : FlowVert V, (f a none : ℤ) = 0 := by
      refine Finset.sum_eq_zero fun a _ => ?_
      have h0 : f a none = 0 := hf_zero a none (by rcases a with _ | _ | u <;> simp [N])
      rw [h0]
      rfl
    have hval_eq : f.value = ∑ u : V, (f none (some (some u)) : ℤ) := by
      rw [Network.Flow.value, Network.Flow.netOut]
      change (∑ b : FlowVert V, (f none b : ℤ)) - (∑ a : FlowVert V, (f a none : ℤ)) = _
      rw [hfin, sub_zero, Fintype.sum_option, Fintype.sum_option]
      have h0 : f none none = 0 := hf_zero _ _ (by simp [N])
      have h1 : f none (some none) = 0 := hf_zero _ _ (by simp [N])
      simp [h0, h1]
    have hnat_eq : ∑ e ∈ G.edgeFinset, y e = ∑ u : V, f none (some (some u)) := by
      have hdouble :
          ∑ e ∈ G.edgeFinset, y e =
            ∑ u ∈ Finset.univ.filter (· ∈ s), ∑ e ∈ G.incidenceFinset u, y e := by
        have h1 :
            ∑ u ∈ Finset.univ.filter (· ∈ s), ∑ e ∈ G.incidenceFinset u, y e =
              ∑ u ∈ Finset.univ.filter (· ∈ s), ∑ e ∈ G.edgeFinset, if u ∈ e then y e else 0 := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [SimpleGraph.incidenceFinset_eq_filter, Finset.sum_filter]
        rw [h1, Finset.sum_comm]
        symm
        refine Finset.sum_congr rfl fun e he => ?_
        have hed : e ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp he
        induction e using Sym2.ind with
        | _ a b =>
          have hadj : G.Adj a b := hed
          rcases hst.mem_of_adj hadj with ⟨has, hbt⟩ | ⟨hat, hbs⟩
          · have hbn : b ∉ s := Set.disjoint_right.mp hst.disjoint hbt
            rw [Finset.sum_eq_single a]
            · simp
            · intro w hw hwa
              have hws : w ∈ s := (Finset.mem_filter.mp hw).2
              have hnot : w ∉ s(a, b) := by
                simp only [Sym2.mem_iff, not_or]
                exact ⟨hwa, fun h => hbn (h ▸ hws)⟩
              simp [hnot]
            · intro hna
              exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, has⟩) hna
          · have han : a ∉ s := Set.disjoint_right.mp hst.disjoint hat
            rw [Finset.sum_eq_single b]
            · simp
            · intro w hw hwb
              have hws : w ∈ s := (Finset.mem_filter.mp hw).2
              have hnot : w ∉ s(a, b) := by
                simp only [Sym2.mem_iff, not_or]
                exact ⟨fun h => han (h ▸ hws), hwb⟩
              simp [hnot]
            · intro hnb
              exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbs⟩) hnb
      rw [hdouble, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter (· ∈ s)))]
      · refine Finset.sum_congr rfl fun u hu => ?_
        have hus : u ∈ s := (Finset.mem_filter.mp hu).2
        have hut : u ∉ t := Set.disjoint_left.mp hst.disjoint hus
        have hcons := f.conserve (some (some u)) (by simp [N]) (by simp [N])
        have hin : ∑ a : FlowVert V, f a (some (some u)) = f none (some (some u)) := by
          rw [Finset.sum_eq_single none]
          · intro a _ ha
            apply hf_zero
            rcases a with _ | _ | w
            · exact absurd rfl ha
            · simp [N]
            · simp [N, hut]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hout : ∑ b : FlowVert V, f (some (some u)) b =
            ∑ w ∈ G.neighborFinset u, f (some (some u)) (some (some w)) := by
          rw [Fintype.sum_option, Fintype.sum_option]
          have h0 : f (some (some u)) none = 0 := hf_zero _ _ (by simp [N])
          have h1 : f (some (some u)) (some none) = 0 := hf_zero _ _ (by simp [N, hut])
          rw [h0, h1, zero_add, zero_add]
          rw [← Finset.sum_subset (Finset.subset_univ (G.neighborFinset u))]
          intro w _ hwnot
          apply hf_zero
          have hna : ¬G.Adj u w := fun h => hwnot ((G.mem_neighborFinset u w).mpr h)
          simp [N, hna]
        have hinc : ∑ e ∈ G.incidenceFinset u, y e =
            ∑ w ∈ G.neighborFinset u, f (some (some u)) (some (some w)) := by
          rw [sum_incidenceFinset_eq_sum_neighborFinset]
          refine Finset.sum_congr rfl fun w hw => ?_
          have hadj : G.Adj u w := (G.mem_neighborFinset u w).mp hw
          exact hy_edge u w hus (hst.mem_of_mem_adj hus hadj) hadj
        rw [hinc, ← hout, ← hcons, hin]
      · intro u _ hunot
        have huns : u ∉ s := fun h => hunot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        exact hf_zero _ _ (by simp [N, huns])
    rw [hval_eq, hnat_eq, Nat.cast_sum]
  have hsum_eq_X : ∑ e ∈ G.edgeFinset, y e = ∑ v ∈ X, c v := by
    have hz : ((∑ e ∈ G.edgeFinset, y e : ℕ) : ℤ) = ((∑ v ∈ X, c v : ℕ) : ℤ) := by
      rw [hsum_y_eq_val, hval, hcap_eq_X]
    exact_mod_cast hz
  have hy_real : IsDualFeasible G (fun v => (c v : ℝ≥0)) (fun e => (y e : ℝ≥0)) := by
    refine ⟨fun e hne => hyFeas.support_subset e (by exact_mod_cast hne), fun v => ?_⟩
    have hv := hyFeas.vertex_le v
    exact_mod_cast hv
  have hopt_eq : ∑ e ∈ G.edgeFinset, y e = vcOptNat G c := by
    apply le_antisymm
    · obtain ⟨Xopt, hXopt⟩ := exists_isMinVertexCover G (fun v => (c v : ℝ≥0∞))
      have hopt_val : vcOptNat G c = ∑ v ∈ Xopt, c v := by
        have h1 := vcOptNat_eq_vcOpt G c
        rw [← hXopt.vcWeight_eq_vcOpt, vcWeight_eq_sum] at h1
        have h2 : ((vcOptNat G c : ℕ) : ℝ≥0∞) = ((∑ v ∈ Xopt, c v : ℕ) : ℝ≥0∞) := by
          simpa [Nat.cast_sum] using h1
        exact_mod_cast h2
      rw [hopt_val]
      have hwd := weak_duality_vc hy_real hXopt.isCover
      exact_mod_cast hwd
    · rw [hsum_eq_X]
      exact vcOptNat_le_of_isVertexCover hXcov
  exact ⟨y, hyFeas, hopt_eq⟩

end NatDuality

end Papers.arxiv_2607_16078
