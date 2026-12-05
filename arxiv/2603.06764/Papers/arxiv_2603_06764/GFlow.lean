module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fedor Kuyanov, Aleks Kissinger, "Efficient
   Classical Simulation of Low-Rank-Width Quantum Circuits Using ZX-Calculus", arXiv:2603.06764,
   https://arxiv.org/abs/2603.06764. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.DFS.TopologicalSort
public import Papers.arxiv_2603_06764.RankDecomposition

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Papers.arxiv_2603_06764.ZXCalculus

/-!
# Extended GFlow and the `rw-flow` Rank-Width Upper Bound

Formalization of Section 2.2 (`\label{gflow-subsection}`, Definition `ext-gflow-definition`),
Section 3.1 (`\label{rw-flow-subsection}`, Lemma `gflow-rw-lemma`), and Appendix A.1
(`\label{rw-flow-appendix}`, `main.tex:446-492`) of Fedor Kuyanov and Aleks Kissinger, *Efficient
Classical Simulation of Low-Rank-Width Quantum Circuits Using ZX-Calculus* (`arXiv:2603.06764`),
under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2603_06764.OpenGraph`: an open graph `(G, I, O)` with input and output subsets.
* `Papers.arxiv_2603_06764.PauliPlane`: the three Pauli measurement planes `XY`, `XZ`, `YZ`.
* `Papers.arxiv_2603_06764.oddNeighborhood`: the odd neighborhood
  `Odd(S) = {u ∈ V | |N(u) ∩ S| ≡ 1 (mod 2)}`.
* `Papers.arxiv_2603_06764.ExtendedGFlow`: extended gflow `(g, ≺, λ)` on an open graph
  (`\label{ext-gflow-definition}`, `main.tex:124-135`).
* `Papers.arxiv_2603_06764.IsLinearExtension`: permutation `p` satisfying `p_i ⊁ p_j` for
  `i < j`.
* `Papers.arxiv_2603_06764.rwFlowOrder`: explicit computable linear extension of `≺` constructed
  via `Cslib.Algorithms.Lean.DFS.topologicalSort`.

## Main results

* `Papers.arxiv_2603_06764.isLinearExtension_rwFlowOrder`: `rwFlowOrder` computes a valid linear
  extension of the extended gflow's partial order.
* `Papers.arxiv_2603_06764.gflow_rw_lemma`: Lemma `gflow-rw-lemma` (`main.tex:185-188`): any
  linear extension `p` of an extended gflow `(g, ≺, λ)` gives a linear rank-decomposition of `G`
  of width at most `|O|`.
* `Papers.arxiv_2603_06764.exists_linear_rankDecomposition_of_gflow`: produces an explicit linear
  `RankDecomposition` of width `≤ |O|` and `flops ≤ 4 |V| · 2^{|O|}`.
* `Papers.arxiv_2603_06764.rankwidth_le_card_outputs_of_gflow`: `G.rankwidth ≤ |O|`.
-/

public section

namespace Papers.arxiv_2603_06764

open Matrix Submodule

/-! ### Open graphs, Pauli planes, odd neighborhoods, and extended gflow (Section 2.2) -/

/-- An **open graph** `(G, I, O)` (`main.tex:122`): an undirected simple graph `G` together with
distinguished finite sets of input vertices `I` and output vertices `O`. -/
@[ext]
structure OpenGraph (V : Type*) where
  /-- Underlying simple undirected graph. -/
  graph : SimpleGraph V
  /-- Input vertices `I ⊆ V`. -/
  inputs : Finset V
  /-- Output vertices `O ⊆ V`. -/
  outputs : Finset V

/-- The three Pauli measurement planes `XY`, `XZ`, `YZ` (`main.tex:122, 126`). -/
inductive PauliPlane where
  | XY
  | XZ
  | YZ
  deriving DecidableEq, Repr

/-- The **odd neighborhood** `Odd(S) := {u ∈ V | |N(u) ∩ S| ≡ 1 (mod 2)}`
(Definition `ext-gflow-definition`, `main.tex:134`). -/
noncomputable def oddNeighborhood {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    Finset V :=
  let _ := Classical.decRel G.Adj
  Finset.univ.filter fun u => Odd (S.filter fun w => G.Adj u w).card

theorem mem_oddNeighborhood_iff {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (u : V) :
    u ∈ oddNeighborhood G S ↔ Odd (S.filter fun w => G.Adj u w).card := by
  unfold oddNeighborhood
  dsimp only
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine iff_of_eq (congrArg (fun s : Finset V => Odd s.card) ?_)
  ext w
  simp

theorem mem_oddNeighborhood_iff_sum_zmod2 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) (u : V) :
    u ∈ oddNeighborhood G S ↔
      (∑ w ∈ S, if G.Adj u w then (1 : ZMod 2) else 0) = 1 := by
  rw [mem_oddNeighborhood_iff]
  have hsum : (∑ w ∈ S, if G.Adj u w then (1 : ZMod 2) else 0) =
      ((S.filter fun w => G.Adj u w).card : ZMod 2) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hsum]
  have h2 : (2 : ZMod 2) = 0 := rfl
  rcases Nat.even_or_odd' (S.filter fun w => G.Adj u w).card with ⟨m, hm | hm⟩
  · rw [hm]
    have h0 : ((2 * m : ℕ) : ZMod 2) = 0 := by push_cast; simp [h2]
    rw [h0]
    simp [Nat.not_odd_iff_even]
  · rw [hm]
    have h1 : ((2 * m + 1 : ℕ) : ZMod 2) = 1 := by push_cast; simp [h2]
    rw [h1]
    simp [Odd]

/-- An **extended gflow** `(g, ≺, λ)` on an open graph `(G, I, O)`
(Definition `ext-gflow-definition`, `main.tex:124-135`). -/
structure ExtendedGFlow {V : Type*} [Fintype V] (OG : OpenGraph V) where
  /-- Correction function `g : V \ O → P(V \ I) \ {∅}`. -/
  corr : {v : V // v ∉ OG.outputs} → Finset V
  /-- Each correction set `g(i)` is nonempty. -/
  corr_nonempty : ∀ v, (corr v).Nonempty
  /-- Each correction set `g(i)` avoids input vertices `I`. -/
  corr_subset_compl_inputs : ∀ v w, w ∈ corr v → w ∉ OG.inputs
  /-- Strict partial order `≺` over `V`. -/
  lt : V → V → Prop
  /-- Irreflexivity of `≺`. -/
  lt_irrefl : ∀ v, ¬ lt v v
  /-- Transitivity of `≺`. -/
  lt_trans : ∀ {a b c}, lt a b → lt b c → lt a c
  /-- Measurement plane assignment `λ : V \ O → {XY, XZ, YZ}`. -/
  plane : {v : V // v ∉ OG.outputs} → PauliPlane
  /-- Condition 1: if `j ∈ g(i)` then `j = i` or `i ≺ j`. -/
  corr_order : ∀ (v : {v : V // v ∉ OG.outputs}) {w : V}, w ∈ corr v → w = v.1 ∨ lt v.1 w
  /-- Condition 2: if `j ∈ Odd(g(i))` then `j = i` or `i ≺ j`. -/
  odd_order : ∀ (v : {v : V // v ∉ OG.outputs}) {w : V},
    w ∈ oddNeighborhood OG.graph (corr v) → w = v.1 ∨ lt v.1 w
  /-- Condition 3: if `λ(i) = XY` then `i ∉ g(i)` and `i ∈ Odd(g(i))`. -/
  xy_cond : ∀ v, plane v = .XY → v.1 ∉ corr v ∧ v.1 ∈ oddNeighborhood OG.graph (corr v)
  /-- Condition 4: if `λ(i) = XZ` then `i ∈ g(i)` and `i ∈ Odd(g(i))`. -/
  xz_cond : ∀ v, plane v = .XZ → v.1 ∈ corr v ∧ v.1 ∈ oddNeighborhood OG.graph (corr v)
  /-- Condition 5: if `λ(i) = YZ` then `i ∈ g(i)` and `i ∉ Odd(g(i))`. -/
  yz_cond : ∀ v, plane v = .YZ → v.1 ∈ corr v ∧ v.1 ∉ oddNeighborhood OG.graph (corr v)

/-! ### Linear extensions via `Cslib` topological sort (`rw-flow`, Section 3.1) -/

/-- A vertex permutation `p : Fin n ≃ V` is a **linear extension** of `lt` if `p_i ⊁ p_j` for all
`i < j` (equivalently, `p a ≺ p b → a < b`), matching `main.tex:183, 187`. -/
def IsLinearExtension {V : Type*} {n : ℕ} (lt : V → V → Prop) (p : Fin n ≃ V) : Prop :=
  ∀ i j : Fin n, i < j → ¬ lt (p j) (p i)

theorem IsLinearExtension.index_lt {V : Type*} {n : ℕ} {lt : V → V → Prop}
    {p : Fin n ≃ V} (hp : IsLinearExtension lt p) (hirr : ∀ v, ¬ lt v v)
    {a b : Fin n} (hab : lt (p a) (p b)) : a < b := by
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exact hlt
  · exact absurd hab (hirr _)
  · exact absurd hab (hp b a hgt)

/-- Transfer `IsLinearExtension` across a `finCongr` index cast `Fin m ≃ Fin n`. -/
theorem IsLinearExtension.finCongr {V : Type*} {m n : ℕ} {lt : V → V → Prop}
    {p : Fin n ≃ V} (h : m = n) (hp : IsLinearExtension lt p) :
    IsLinearExtension lt ((_root_.finCongr h).trans p) := fun i j hij =>
  hp (_root_.finCongr h i) (_root_.finCongr h j) hij

/-- Adjacency list of the directed graph induced by a decidable relation `lt` on `Fin n`. -/
def orderAdjList {n : ℕ} (lt : Fin n → Fin n → Prop) [DecidableRel lt] (u : Fin n) :
    List (Fin n) :=
  (List.finRange n).filter fun v => decide (lt u v)

/-- Computable `rw-flow` linear ordering of `Fin n` for a strict partial order `lt`, constructed via
`Cslib.Algorithms.Lean.DFS.topologicalSort` (`main.tex:183`). -/
def rwFlowOrderList {n : ℕ} (lt : Fin n → Fin n → Prop) [DecidableRel lt] : List (Fin n) :=
  Cslib.Algorithms.Lean.DFS.topologicalSort (orderAdjList lt) (List.finRange n)

/-- `rw-flow` permutation `Fin n ≃ Fin n` obtained by topological sort of `lt`. -/
noncomputable def rwFlowOrder {n : ℕ} (lt : Fin n → Fin n → Prop) [DecidableRel lt] :
    Fin n ≃ Fin n :=
  let l := rwFlowOrderList lt
  have hlen : l.length = n := Cslib.Algorithms.Lean.DFS.length_topologicalSort_finRange _
  have hnd : l.Nodup := Cslib.Algorithms.Lean.DFS.nodup_topologicalSort List.mem_finRange
  let f : Fin n → Fin n := fun i => l.get ⟨i.1, by omega⟩
  have hinj : Function.Injective f := fun i j hij => by
    have hidx := (List.nodup_iff_injective_get.mp hnd) hij
    exact Fin.ext (Fin.mk.inj hidx)
  Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)

private lemma idxOf_lt_of_sublist_nodup {α : Type*} [DecidableEq α] :
    ∀ {l : List α} {a b : α}, l.Nodup → List.Sublist [a, b] l → l.idxOf a < l.idxOf b
  | [], _, _, _, h => by simp at h
  | x :: l, a, b, hl, h => by
    rw [List.nodup_cons] at hl
    rcases List.sublist_cons_iff.mp h with h | ⟨r, hr, hrl⟩
    · have ha : x ≠ a := fun hxa => hl.1 (hxa ▸ h.subset List.mem_cons_self)
      have hb : x ≠ b := fun hxb => hl.1 (hxb ▸ h.subset (by simp))
      rw [List.idxOf_cons_ne _ ha, List.idxOf_cons_ne _ hb]
      exact Nat.succ_lt_succ (idxOf_lt_of_sublist_nodup hl.2 h)
    · obtain ⟨hxa, rfl⟩ : x = a ∧ r = [b] := by simpa using hr.symm
      subst hxa
      have hb : x ≠ b := fun hxb => hl.1 (hxb ▸ List.singleton_sublist.mp hrl)
      rw [List.idxOf_cons_self, List.idxOf_cons_ne _ hb]
      exact Nat.succ_pos _

/-- `rwFlowOrder` computes a valid linear extension for every strict partial order `lt` on `Fin n`
(`main.tex:183`). -/
theorem isLinearExtension_rwFlowOrder {n : ℕ} {lt : Fin n → Fin n → Prop} [DecidableRel lt]
    (hirr : ∀ v, ¬ lt v v) (htrans : ∀ {a b c}, lt a b → lt b c → lt a c) :
    IsLinearExtension lt (rwFlowOrder lt) := by
  have hacyc : Relation.Acyclic (Cslib.Algorithms.Lean.DFS.Edge (orderAdjList lt)) := by
    refine ⟨fun v hv => ?_⟩
    have hlt : ∀ {a b}, Relation.TransGen (Cslib.Algorithms.Lean.DFS.Edge (orderAdjList lt)) a b →
        lt a b := by
      intro a b hab
      induction hab with
      | single h =>
        simp only [Cslib.Algorithms.Lean.DFS.Edge, orderAdjList, List.mem_filter,
          List.mem_finRange, true_and, decide_eq_true_eq] at h
        exact h
      | tail _ hbc ih =>
        simp only [Cslib.Algorithms.Lean.DFS.Edge, orderAdjList, List.mem_filter,
          List.mem_finRange, true_and, decide_eq_true_eq] at hbc
        exact htrans ih hbc
    exact hirr v (hlt hv)
  have htop : Cslib.Algorithms.Lean.DFS.IsTopologicalOrder (orderAdjList lt) (rwFlowOrderList lt) :=
    (Cslib.Algorithms.Lean.DFS.isTopologicalOrder_topologicalSort_iff List.mem_finRange).mpr hacyc
  intro i j hij hji
  have hedge : Cslib.Algorithms.Lean.DFS.Edge (orderAdjList lt)
      (rwFlowOrder lt j) (rwFlowOrder lt i) := by
    simp only [Cslib.Algorithms.Lean.DFS.Edge, orderAdjList, List.mem_filter, List.mem_finRange,
      true_and, decide_eq_true_eq]
    exact hji
  have hsub := htop.sublist _ _ hedge
  have hlt_idx := idxOf_lt_of_sublist_nodup htop.nodup hsub
  have hget_idx : ∀ k : Fin n, (rwFlowOrderList lt).idxOf (rwFlowOrder lt k) = k.val := fun k => by
    have hlen : (rwFlowOrderList lt).length = n :=
      Cslib.Algorithms.Lean.DFS.length_topologicalSort_finRange _
    change (rwFlowOrderList lt).idxOf ((rwFlowOrderList lt)[k.1]'(by omega)) = k.1
    exact List.Nodup.idxOf_getElem htop.nodup k.1 (by omega)
  rw [hget_idx j, hget_idx i] at hlt_idx
  exact absurd hlt_idx (not_lt_of_gt hij)

/-- Every strict partial order on a finite type `V` admits a linear extension `Fin |V| ≃ V`. -/
theorem exists_isLinearExtension {V : Type*} [Fintype V] {lt : V → V → Prop}
    (hirr : ∀ v, ¬ lt v v) (htrans : ∀ {a b c}, lt a b → lt b c → lt a c) :
    ∃ p : Fin (Fintype.card V) ≃ V, IsLinearExtension lt p := by
  classical
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let lt' : Fin (Fintype.card V) → Fin (Fintype.card V) → Prop :=
    fun a b => lt (e.symm a) (e.symm b)
  let p : Fin (Fintype.card V) ≃ V := (rwFlowOrder lt').trans e.symm
  refine ⟨p, ?_⟩
  have hlin := isLinearExtension_rwFlowOrder (lt := lt') (fun v => hirr (e.symm v))
    (fun h1 h2 => htrans h1 h2)
  intro i j hij
  exact hlin i j hij

/-! ### Proof of Lemma `gflow-rw-lemma` (Appendix A.1, `main.tex:446-492`) -/

private lemma cutRank_eq_finrank_rowSpan {V : Type*} [Finite V] (G : SimpleGraph V) (S : Set V) :
    G.cutRank S =
      Module.finrank (ZMod 2)
        (Submodule.span (ZMod 2) (Set.range (G.cutMatrix (ZMod 2) Sᶜ).row)) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rw [← G.cutRank_compl_set S, SimpleGraph.cutRank_def,
    SimpleGraph.cutRankOver_eq_matrix_rank, Matrix.rank_eq_finrank_span_row]

private lemma finrank_restrict_add_one {V : Type*} [Finite V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V) (v : V) (hv : v ∉ S) :
    let T_after : Set V := (insert v S)ᶜ
    let M_tilde : Matrix T_after S (ZMod 2) :=
      Matrix.of fun r c => if G.Adj r.1 c.1 then 1 else 0
    G.cutRank S ≤
        Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range M_tilde.row)) + 1 ∧
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range M_tilde.row)) ≤
        G.cutRank (insert v S) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  intro T_after M_tilde
  have hS_sub : S ⊆ insert v S := Set.subset_insert v S
  have hT_sub : T_after ⊆ Sᶜ := fun w hw hS => hw (Set.mem_insert_of_mem v hS)
  -- Identify `G.cutRank S` with the row-span of `M_prev` (rows `Sᶜ = insert v T_after`, cols `S`).
  let M_prev : Matrix (Sᶜ : Set V) S (ZMod 2) :=
    Matrix.of fun r c => if G.Adj r.1 c.1 then 1 else 0
  let M_next : Matrix T_after (insert v S : Set V) (ZMod 2) :=
    Matrix.of fun r c => if G.Adj r.1 c.1 then 1 else 0
  have hrank_prev : G.cutRank S =
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range M_prev.row)) := by
    rw [cutRank_eq_finrank_rowSpan]
    let ec : ((Sᶜ : Set V)ᶜ : Set V) ≃ S :=
      { toFun := fun x => ⟨x.1, not_not.mp x.2⟩
        invFun := fun x => ⟨x.1, not_not.mpr x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hsub : (G.cutMatrix (ZMod 2) Sᶜ).submatrix (Equiv.refl _) ec.symm = M_prev := by
      ext r c; simp [M_prev, ec]
    rw [← Matrix.rank_eq_finrank_span_row, ← Matrix.rank_eq_finrank_span_row, ← hsub,
      Matrix.rank_submatrix]
  have hrank_next : G.cutRank (insert v S) =
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range M_next.row)) := by
    rw [cutRank_eq_finrank_rowSpan]
    let ec : (T_afterᶜ : Set V) ≃ (insert v S : Set V) :=
      { toFun := fun x => ⟨x.1, not_not.mp x.2⟩
        invFun := fun x => ⟨x.1, not_not.mpr x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hsub : (G.cutMatrix (ZMod 2) T_after).submatrix (Equiv.refl _) ec.symm = M_next := by
      ext r c; simp [M_next, ec]
    rw [← Matrix.rank_eq_finrank_span_row, ← Matrix.rank_eq_finrank_span_row, ← hsub,
      Matrix.rank_submatrix]
  constructor
  · -- `M_prev` is `M_tilde` plus one extra row `v`.
    rw [hrank_prev]
    have hle : Submodule.span (ZMod 2) (Set.range M_prev.row) ≤
        Submodule.span (ZMod 2) (Set.range M_tilde.row) ⊔
          Submodule.span (ZMod 2) {M_prev.row ⟨v, hv⟩} := by
      rw [Submodule.span_le]
      rintro _ ⟨⟨r, hr⟩, rfl⟩
      by_cases hrv : r = v
      · subst hrv
        exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
      · have hrT : r ∈ T_after := fun h => by
          rcases Set.mem_insert_iff.mp h with rfl | hS
          · exact hrv rfl
          · exact hr hS
        have hrow : M_prev.row ⟨r, hr⟩ = M_tilde.row ⟨r, hrT⟩ := by
          ext c; simp [M_prev, M_tilde]
        rw [hrow]
        exact Submodule.mem_sup_left (Submodule.subset_span ⟨⟨r, hrT⟩, rfl⟩)
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq
      (Submodule.span (ZMod 2) (Set.range M_tilde.row))
      (Submodule.span (ZMod 2) {M_prev.row ⟨v, hv⟩})
    have h1 : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {M_prev.row ⟨v, hv⟩}) ≤ 1 := by
      simpa using finrank_span_le_card ({M_prev.row ⟨v, hv⟩} : Set (S → ZMod 2))
    have hm := Submodule.finrank_mono hle
    omega
  · -- `M_tilde` is obtained from `M_next` by projecting off column `v`.
    rw [hrank_next]
    let π : (↑(insert v S) → ZMod 2) →ₗ[ZMod 2] (↑S → ZMod 2) :=
      LinearMap.funLeft (ZMod 2) (ZMod 2) (Set.inclusion hS_sub)
    have hmap : Submodule.span (ZMod 2) (Set.range M_tilde.row) =
        Submodule.map π (Submodule.span (ZMod 2) (Set.range M_next.row)) := by
      rw [Submodule.map_span, ← Set.range_comp]
      rfl
    rw [hmap]
    exact Submodule.finrank_map_le _ _

/-- Key induction step of Lemma `gflow-rw-lemma` (`main.tex:447-455`): moving a non-output vertex
`p_k ∉ O` from left to right does not increase the prefix cut-rank: `r_k ≤ r_{k+1}`. -/
theorem prefixCutRank_step_le_of_not_mem_outputs {V : Type*} [Fintype V]
    {OG : OpenGraph V} (F : ExtendedGFlow OG) {p : Fin (Fintype.card V) ≃ V}
    (hp : IsLinearExtension F.lt p) {k : ℕ} (hk : k < Fintype.card V)
    (hnotO : p ⟨k, hk⟩ ∉ OG.outputs) :
    prefixCutRank OG.graph p k ≤ prefixCutRank OG.graph p (k + 1) := by
  classical
  let G := OG.graph
  let v : V := p ⟨k, hk⟩
  let S : Set V := prefixSet p k
  have hv_notS : v ∉ S := by
    simp only [S, mem_prefixSet_iff, v, Equiv.symm_apply_apply]
    omega
  have hS_succ : prefixSet p (k + 1) = insert v S := by
    ext w
    simp only [mem_prefixSet_iff, Set.mem_insert_iff, S, v]
    constructor
    · intro h
      by_cases hwk : (p.symm w).val = k
      · left; exact (p.symm.injective (Fin.ext (by simp [hwk]))).symm
      · right; omega
    · rintro (rfl | h)
      · simp
      · omega
  rw [prefixCutRank_eq, prefixCutRank_eq, hS_succ]
  let T_after : Set V := (insert v S)ᶜ
  let M_tilde : Matrix T_after S (ZMod 2) :=
    Matrix.of fun r c => if G.Adj r.1 c.1 then 1 else 0
  let M_prev : Matrix (Sᶜ : Set V) S (ZMod 2) :=
    Matrix.of fun r c => if G.Adj r.1 c.1 then 1 else 0
  let M_next : Matrix T_after (insert v S : Set V) (ZMod 2) :=
    Matrix.of fun r c => if G.Adj r.1 c.1 then 1 else 0
  have hrank_prev : G.cutRank S =
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range M_prev.row)) := by
    rw [cutRank_eq_finrank_rowSpan]
    let ec : ((Sᶜ : Set V)ᶜ : Set V) ≃ S :=
      { toFun := fun x => ⟨x.1, not_not.mp x.2⟩
        invFun := fun x => ⟨x.1, not_not.mpr x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hsub : (G.cutMatrix (ZMod 2) Sᶜ).submatrix (Equiv.refl _) ec.symm = M_prev := by
      ext r c; simp [M_prev, ec]
    rw [← Matrix.rank_eq_finrank_span_row, ← Matrix.rank_eq_finrank_span_row, ← hsub,
      Matrix.rank_submatrix]
  have hrank_next : G.cutRank (insert v S) =
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range M_next.row)) := by
    rw [cutRank_eq_finrank_rowSpan]
    let ec : (T_afterᶜ : Set V) ≃ (insert v S : Set V) :=
      { toFun := fun x => ⟨x.1, not_not.mp x.2⟩
        invFun := fun x => ⟨x.1, not_not.mpr x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hsub : (G.cutMatrix (ZMod 2) T_after).submatrix (Equiv.refl _) ec.symm = M_next := by
      ext r c; simp [M_next, ec]
    rw [← Matrix.rank_eq_finrank_span_row, ← Matrix.rank_eq_finrank_span_row, ← hsub,
      Matrix.rank_submatrix]
  let vSub : {x : V // x ∉ OG.outputs} := ⟨v, hnotO⟩
  let g_v : Finset V := F.corr vSub
  -- Every `w ∈ g_v` has index `≥ k` (i.e., `w ∉ S`).
  have hg_notS : ∀ w ∈ g_v, w ∉ S := fun w hw hwS => by
    rcases F.corr_order vSub hw with rfl | hlt
    · exact hv_notS hwS
    · have hidx := hp.index_lt F.lt_irrefl (a := ⟨k, hk⟩) (b := p.symm w) (by simpa [v] using hlt)
      have hwS' : (p.symm w).val < k := (mem_prefixSet_iff p k w).mp hwS
      exact absurd hidx (not_lt_of_gt hwS')
  -- Every `u ∈ S` satisfies `u ∉ Odd(g_v)`, so `∑ w ∈ g_v, A_{w, u} = 0` in `ZMod 2`.
  have hodd_zero : ∀ u ∈ S, (∑ w ∈ g_v, if G.Adj w u then (1 : ZMod 2) else 0) = 0 := by
    intro u huS
    have hu_not_odd : u ∉ oddNeighborhood G g_v := fun hodd => by
      rcases F.odd_order vSub hodd with rfl | hlt
      · exact hv_notS huS
      · have hidx := hp.index_lt F.lt_irrefl (a := ⟨k, hk⟩) (b := p.symm u) (by simpa [v] using hlt)
        have huS' : (p.symm u).val < k := (mem_prefixSet_iff p k u).mp huS
        exact absurd hidx (not_lt_of_gt huS')
    rw [mem_oddNeighborhood_iff_sum_zmod2] at hu_not_odd
    have hcomm : (∑ w ∈ g_v, if G.Adj w u then (1 : ZMod 2) else 0) =
        ∑ w ∈ g_v, if G.Adj u w then (1 : ZMod 2) else 0 :=
      Finset.sum_congr rfl fun w _ => by simp [G.adj_comm]
    rw [hcomm]
    have hs := ∑ w ∈ g_v, if G.Adj u w then (1 : ZMod 2) else 0
    rcases zmod2_eq_zero_or_one (∑ w ∈ g_v, if G.Adj u w then (1 : ZMod 2) else 0) with h0 | h1
    · exact h0
    · exact absurd h1 hu_not_odd
  -- Split on the Pauli measurement plane `λ(v) ∈ {XY, XZ, YZ}`.
  cases hpl : F.plane vSub with
  | XY =>
    -- Case 1 (`λ(v) = XY`): `v ∉ g(v)` and `v ∈ Odd(g(v))`.
    -- Summing the rows of `M_next` indexed by `g(v) ⊆ T_after` produces the unit vector `e_v`,
    -- which lies in `ker(π|_{rowSpan M_next})`, giving `rk(M_tilde) + 1 ≤ rk(M_next)`.
    obtain ⟨hv_not_g, hv_odd⟩ := F.xy_cond vSub hpl
    have hg_sub_T : ∀ w ∈ g_v, w ∈ T_after := fun w hw hmem => by
      rcases Set.mem_insert_iff.mp hmem with rfl | hwS
      · exact hv_not_g hw
      · exact hg_notS w hw hwS
    let W := Submodule.span (ZMod 2) (Set.range M_next.row)
    let π : (↑(insert v S) → ZMod 2) →ₗ[ZMod 2] (↑S → ZMod 2) :=
      LinearMap.funLeft (ZMod 2) (ZMod 2) (Set.inclusion (Set.subset_insert v S))
    let f : W →ₗ[ZMod 2] (↑S → ZMod 2) := π.domRestrict W
    -- Build the row combination `z := ∑ w ∈ g_v, M_next.row w ∈ W`.
    let z : ↑(insert v S) → ZMod 2 :=
      ∑ w ∈ g_v.attach, M_next.row ⟨w.1, hg_sub_T w.1 w.2⟩
    have hzW : z ∈ W := Submodule.sum_mem _ fun w _ =>
      Submodule.subset_span ⟨⟨w.1, hg_sub_T w.1 w.2⟩, rfl⟩
    have hz_S : ∀ c : S, z ⟨c.1, Set.mem_insert_of_mem v c.2⟩ = 0 := fun c => by
      simp only [z, Finset.sum_apply, Matrix.row_apply, M_next, Matrix.of_apply]
      rw [Finset.sum_attach (f := fun w => if G.Adj w c.1 then (1 : ZMod 2) else 0)]
      exact hodd_zero c.1 c.2
    have hz_v : z ⟨v, Set.mem_insert v S⟩ = 1 := by
      simp only [z, Finset.sum_apply, Matrix.row_apply, M_next, Matrix.of_apply]
      rw [Finset.sum_attach (f := fun w => if G.Adj w v then (1 : ZMod 2) else 0)]
      have hcomm : (∑ w ∈ g_v, if G.Adj w v then (1 : ZMod 2) else 0) =
          ∑ w ∈ g_v, if G.Adj v w then (1 : ZMod 2) else 0 :=
        Finset.sum_congr rfl fun w _ => by simp [G.adj_comm]
      rw [hcomm]
      exact (mem_oddNeighborhood_iff_sum_zmod2 G g_v v).mp hv_odd
    have hz_ker : (⟨z, hzW⟩ : W) ∈ LinearMap.ker f := by
      rw [LinearMap.mem_ker]
      ext c
      exact hz_S c
    have hz_ne0 : (⟨z, hzW⟩ : W) ≠ 0 := fun h0 => by
      have hval := congrFun (congrArg Subtype.val h0) ⟨v, Set.mem_insert v S⟩
      simp only [ZeroMemClass.coe_zero, Pi.zero_apply] at hval
      rw [hz_v] at hval
      exact one_ne_zero hval
    have hker_pos : 1 ≤ Module.finrank (ZMod 2) (LinearMap.ker f) := by
      have hnt : Nontrivial (LinearMap.ker f) := ⟨⟨⟨z, hzW⟩, hz_ker⟩, 0, by
        intro h; exact hz_ne0 (congrArg Subtype.val h)⟩
      exact Module.finrank_pos
    have hrange_eq : LinearMap.range f = Submodule.span (ZMod 2) (Set.range M_tilde.row) := by
      have hmap : LinearMap.range f = Submodule.map π W := by
        ext y; simp [f, Submodule.mem_map]
      rw [hmap, Submodule.map_span, ← Set.range_comp]
      rfl
    have hrn := LinearMap.finrank_range_add_finrank_ker f
    rw [hrange_eq] at hrn
    have hstep : G.cutRank S ≤
        Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range M_tilde.row)) + 1 :=
      (finrank_restrict_add_one G S v hv_notS).1
    rw [hrank_next]
    change G.cutRank S ≤ Module.finrank (ZMod 2) W
    omega
  | XZ | YZ =>
    -- Case 2 (`λ(v) ∈ {XZ, YZ}`): `v ∈ g(v)`, so row `v` of `M_prev` equals the sum of rows in
    -- `g(v) \ {v} ⊆ T_after`, giving `rk(M_prev) = rk(M_tilde) ≤ rk(M_next)`.
    have hv_mem_g : v ∈ g_v := by
      first
      | exact (F.xz_cond vSub hpl).1
      | exact (F.yz_cond vSub hpl).1
    let g' : Finset V := g_v.erase v
    have hg'_sub_T : ∀ w ∈ g', w ∈ T_after := fun w hw hmem => by
      have hw' := Finset.mem_erase.mp hw
      rcases Set.mem_insert_iff.mp hmem with rfl | hwS
      · exact hw'.1 rfl
      · exact hg_notS w hw'.2 hwS
    have hrow_v : M_prev.row ⟨v, hv_notS⟩ =
        ∑ w ∈ g'.attach, M_tilde.row ⟨w.1, hg'_sub_T w.1 w.2⟩ := by
      ext c
      simp only [Matrix.row_apply, M_prev, M_tilde, Matrix.of_apply, Finset.sum_apply]
      rw [Finset.sum_attach (f := fun w => if G.Adj w c.1 then (1 : ZMod 2) else 0)]
      have hsum := hodd_zero c.1 c.2
      rw [← Finset.add_sum_erase g_v
        (fun w => if G.Adj w c.1 then (1 : ZMod 2) else 0) hv_mem_g] at hsum
      rcases zmod2_eq_zero_or_one (if G.Adj v c.1 then (1 : ZMod 2) else 0) with h1 | h1 <;>
        rcases zmod2_eq_zero_or_one
          (∑ w ∈ g', if G.Adj w c.1 then (1 : ZMod 2) else 0) with h2 | h2 <;>
        simp_all [g', show (1 : ZMod 2) + 1 = 0 by decide]
    have hspan_le : Submodule.span (ZMod 2) (Set.range M_prev.row) ≤
        Submodule.span (ZMod 2) (Set.range M_tilde.row) := by
      rw [Submodule.span_le]
      rintro _ ⟨⟨r, hr⟩, rfl⟩
      by_cases hrv : r = v
      · subst hrv
        rw [hrow_v]
        exact Submodule.sum_mem _ fun w _ =>
          Submodule.subset_span ⟨⟨w.1, hg'_sub_T w.1 w.2⟩, rfl⟩
      · have hrT : r ∈ T_after := fun h => by
          rcases Set.mem_insert_iff.mp h with rfl | hS
          · exact hrv rfl
          · exact hr hS
        have hrow : M_prev.row ⟨r, hr⟩ = M_tilde.row ⟨r, hrT⟩ := by
          ext c; simp [M_prev, M_tilde]
        rw [hrow]
        exact Submodule.subset_span ⟨⟨r, hrT⟩, rfl⟩
    rw [hrank_prev]
    exact (Submodule.finrank_mono hspan_le).trans (finrank_restrict_add_one G S v hv_notS).2

/-- **Lemma `gflow-rw-lemma`** (`\label{gflow-rw-lemma}`, `main.tex:185-188`, proof in
Appendix A.1, `main.tex:446-492`): let `(G, I, O)` be an open graph, `(g, ≺, λ)` an extended gflow
of `(G, I, O)`, and `p` a permutation of vertices satisfying `p_i ⊁ p_j` for all `i < j`. Then the
linear rank-decomposition induced by `p` has width at most `|O|`. -/
theorem gflow_rw_lemma {V : Type*} [Fintype V] {OG : OpenGraph V}
    (F : ExtendedGFlow OG) {p : Fin (Fintype.card V) ≃ V}
    (hp : IsLinearExtension F.lt p) :
    linearWidth OG.graph p ≤ OG.outputs.card := by
  classical
  let n := Fintype.card V
  -- Induct from right to left (`k = n` down to `0`):
  -- `r_k ≤ |{j : Fin n | k ≤ j.val ∧ p j ∈ OG.outputs}|`.
  have hbound : ∀ d (k : ℕ), k + d = n →
      prefixCutRank OG.graph p k ≤
        (Finset.univ.filter fun j : Fin n => k ≤ j.val ∧ p j ∈ OG.outputs).card := by
    intro d
    induction d with
    | zero =>
      intro k hk
      have hkn : k = n := by omega
      subst hkn
      have huniv : prefixSet p n = Set.univ := by
        ext v
        simp only [mem_prefixSet_iff, Set.mem_univ, iff_true]
        exact (p.symm v).2
      rw [prefixCutRank_eq, huniv, OG.graph.cutRank_univ]
      exact Nat.zero_le _
    | succ d ih =>
      intro k hk
      have hk_lt : k < n := by omega
      have hih := ih (k + 1) (by omega)
      by_cases hO : p ⟨k, hk_lt⟩ ∈ OG.outputs
      · -- `p_k ∈ O`: `r_k ≤ r_{k+1} + 1` and the suffix output count increases by `1`.
        have hstep : prefixCutRank OG.graph p k ≤ prefixCutRank OG.graph p (k + 1) + 1 := by
          have hv_notS : p ⟨k, hk_lt⟩ ∉ prefixSet p k := by
            simp only [mem_prefixSet_iff, Equiv.symm_apply_apply]; omega
          have hS_succ : prefixSet p (k + 1) = insert (p ⟨k, hk_lt⟩) (prefixSet p k) := by
            ext w
            simp only [mem_prefixSet_iff, Set.mem_insert_iff]
            constructor
            · intro h
              by_cases hwk : (p.symm w).val = k
              · left; exact (p.symm.injective (Fin.ext (by simp [hwk]))).symm
              · right; omega
            · rintro (rfl | h)
              · simp
              · omega
          rw [prefixCutRank_eq, prefixCutRank_eq, hS_succ]
          have h12 := finrank_restrict_add_one OG.graph (prefixSet p k) (p ⟨k, hk_lt⟩) hv_notS
          omega
        have hcard :
            (Finset.univ.filter fun j : Fin n => k ≤ j.val ∧ p j ∈ OG.outputs).card =
              (Finset.univ.filter fun j : Fin n => k + 1 ≤ j.val ∧ p j ∈ OG.outputs).card + 1 := by
          have hins : (Finset.univ.filter fun j : Fin n => k ≤ j.val ∧ p j ∈ OG.outputs) =
              insert ⟨k, hk_lt⟩
                (Finset.univ.filter fun j : Fin n => k + 1 ≤ j.val ∧ p j ∈ OG.outputs) := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff]
            constructor
            · rintro ⟨hge, hjO⟩
              by_cases heq : j.val = k
              · exact Or.inl heq
              · exact Or.inr ⟨by omega, hjO⟩
            · rintro (rfl | ⟨hge, hjO⟩)
              · exact ⟨le_rfl, hO⟩
              · exact ⟨by omega, hjO⟩
          rw [hins, Finset.card_insert_of_notMem (by simp)]
        omega
      · -- `p_k ∉ O`: `r_k ≤ r_{k+1}` by `prefixCutRank_step_le_of_not_mem_outputs`.
        have hstep := prefixCutRank_step_le_of_not_mem_outputs F hp hk_lt hO
        have hsub : (Finset.univ.filter fun j : Fin n => k + 1 ≤ j.val ∧ p j ∈ OG.outputs) ⊆
            (Finset.univ.filter fun j : Fin n => k ≤ j.val ∧ p j ∈ OG.outputs) := by
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          exact ⟨by omega, hj.2⟩
        exact hstep.trans (hih.trans (Finset.card_le_card hsub))
  rw [linearWidth_le_iff]
  intro i hi
  have h1 := hbound (n - i) i (by omega)
  have h2 : (Finset.univ.filter fun j : Fin n => i ≤ j.val ∧ p j ∈ OG.outputs).card ≤
      OG.outputs.card :=
    Finset.card_le_card_of_injOn p (fun _ hj => (Finset.mem_filter.mp hj).2.2)
      (fun _ _ _ _ h => p.injective h)
  exact h1.trans h2

/-- Full statement of Lemma `gflow-rw-lemma` producing a genuine linear `RankDecomposition` of `G`
with width `≤ |O|` and `flops ≤ 4 |V| · 2^{|O|}` (`main.tex:185-188`). -/
theorem exists_linear_rankDecomposition_of_gflow {V : Type*} [Fintype V] [Nonempty V]
    {OG : OpenGraph V} (F : ExtendedGFlow OG) :
    ∃ (I : Type) (_ : Fintype I) (D : RankDecomposition OG.graph I),
      D.IsLinear ∧ D.width ≤ OG.outputs.card ∧
        D.flops ≤ 4 * Fintype.card V * 2 ^ OG.outputs.card := by
  obtain ⟨p, hp⟩ := exists_isLinearExtension F.lt_irrefl F.lt_trans
  obtain ⟨I, instI, D, hlin, hw, hfl⟩ := exists_linear_rankDecomposition_of_perm OG.graph p
  have hle := gflow_rw_lemma F hp
  refine ⟨I, instI, D, hlin, hw ▸ hle, ?_⟩
  exact hfl.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hle))

/-- Any open graph `(G, I, O)` admitting an extended gflow satisfies `G.rankwidth ≤ |O|`. -/
theorem rankwidth_le_card_outputs_of_gflow {V : Type*} [Fintype V] {OG : OpenGraph V}
    (F : ExtendedGFlow OG) :
    OG.graph.rankwidth ≤ OG.outputs.card := by
  obtain ⟨p, hp⟩ := exists_isLinearExtension F.lt_irrefl F.lt_trans
  exact (rankwidth_le_linearWidth OG.graph p).trans (gflow_rw_lemma F hp)

end Papers.arxiv_2603_06764
