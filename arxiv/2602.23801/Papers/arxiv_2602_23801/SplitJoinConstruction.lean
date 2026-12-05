module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinbu Cheng, Xinqi Huang, Hong Liu, Bin
   Wang, Zhifei Yan, "Colour diversity in spanning structures under Dirac-type conditions",
   arXiv:2602.23801 (v1), https://arxiv.org/abs/2602.23801v1. Original paper copyright (c) 2026 the
   authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2602_23801.ForestDefs

import PaperLib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.NumberTheory.Real.Irrational
import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Split-Join Graph and Non-Extendable Linear Forest Construction

Explicit extremal graph construction, linear-forest intersection upper bounds, integrality
witnesses, and finite benchmarks for Proposition `\label{Prop:construction}` in Sections 1 and 4
of `arXiv:2602.23801v1` (*Colour diversity in spanning structures under Dirac-type conditions* by
Xinbu Cheng, Xinqi Huang, Hong Liu, Bin Wang, and Zhifei Yan).

## Main declarations

- **Threshold ceiling bounds**: `Papers.arxiv_2602_23801.exists_nat_ceil_bounds`.
- **Split-join graph & linear-forest obstruction**:
  `Papers.arxiv_2602_23801.splitJoinGraph`,
  `Papers.arxiv_2602_23801.degree_splitJoinGraph_of_lt`,
  `Papers.arxiv_2602_23801.degree_splitJoinGraph_of_le`,
  `Papers.arxiv_2602_23801.le_degree_splitJoinGraph`,
  `Papers.arxiv_2602_23801.isHamiltonian_splitJoinGraph`,
  `Papers.arxiv_2602_23801.splitJoinPathB`,
  `Papers.arxiv_2602_23801.isLinearForestSubgraph_splitJoinPathB`,
  `Papers.arxiv_2602_23801.ncard_edgeSet_splitJoinPathB`,
  `Papers.arxiv_2602_23801.ncard_toSubgraph_inter_splitJoinPathB_le`,
  `Papers.arxiv_2602_23801.ncard_splitJoinPathB_mem_edges_le`,
  `Papers.arxiv_2602_23801.exists_graph_linearForest_hamiltonianCycle_inter_le`.
- **Integrality & clique-forest witnesses**:
  `Papers.arxiv_2602_23801.prop_construction_clique_forest_lt`,
  `Papers.arxiv_2602_23801.prop_construction_noninteger_witness`.
- **Benchmarks**: `Papers.arxiv_2602_23801.prop_construction_fin4_witness`,
  `Papers.arxiv_2602_23801.splitJoinGraph_five_three_benchmark`,
  `Papers.arxiv_2602_23801.not_isHamiltonian_splitJoinGraph_five_two`.

## Source correspondence

- Section 1 and Section 4 (`\label{sec:badconstruction}`, proof of
  `\ref{Prop:construction}`): `splitJoinGraph`, `splitJoinPathB`,
  `ncard_toSubgraph_inter_splitJoinPathB_le`,
  `exists_graph_linearForest_hamiltonianCycle_inter_le`.

## Formalization Notes

In `arXiv:2602.23801v1`, `\label{Prop:construction}` states exact real-valued edge counts `c n`
for arbitrary `1 / 2 < c < 1`, and its proof places a linear forest `F` with `c n` edges inside a
clique `G[B]` of order `|B| = c n`. For irrational `c ∈ (1 / 2, 1)` (such as `c = √2 / 2`), `c n`
is never an integer for `n ≥ 1` (`prop_construction_noninteger_witness`). Even when `c n = b ∈ ℕ`,
any linear forest supported inside a vertex set `B` of cardinality `b ≥ 1` has at most `b - 1`
edges (`prop_construction_clique_forest_lt`). Using `b = ⌈c n⌉₊` on `splitJoinGraph n ⌈c n⌉₊`
gives the sharp bound `2 ⌈c n⌉₊ - n < (2 c - 1) n + 2`, reducing to `(2 c - 1) n` whenever
`c n ∈ ℕ`.
-/

public section

namespace Papers.arxiv_2602_23801

open SimpleGraph

/-! ### 1. Threshold Helper Bounds -/

/-- For `1 / 2 < c < 1`, all sufficiently large `n` satisfy `3 ≤ n`, `1 ≤ ⌈c * n⌉₊ < n`,
`n < 2 * ⌈c * n⌉₊`, and `⌈c * n⌉₊ < c * n + 1`. -/
theorem exists_nat_ceil_bounds {c : ℝ} (hc1 : 1 / 2 < c) (hc2 : c < 1) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      3 ≤ n ∧ 1 ≤ ⌈c * (n : ℝ)⌉₊ ∧ ⌈c * (n : ℝ)⌉₊ < n ∧ n < 2 * ⌈c * (n : ℝ)⌉₊ ∧
        (⌈c * (n : ℝ)⌉₊ : ℝ) < c * (n : ℝ) + 1 := by
  refine ⟨max 3 (⌊(1 - c)⁻¹⌋₊ + 1), fun n hn ↦ ?_⟩
  have hn3 : 3 ≤ n := (le_max_left _ _).trans hn
  have hnFloor : ⌊(1 - c)⁻¹⌋₊ + 1 ≤ n := (le_max_right _ _).trans hn
  have h1c : 0 < 1 - c := sub_pos.mpr hc2
  have hInvLt : (1 - c)⁻¹ < (n : ℝ) :=
    (Nat.lt_floor_add_one (1 - c)⁻¹).trans_le (by exact_mod_cast hnFloor)
  have hSubGt : 1 < (1 - c) * (n : ℝ) := by
    have := mul_lt_mul_of_pos_left hInvLt h1c; rwa [mul_inv_cancel₀ h1c.ne'] at this
  have hcnLe : c * (n : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; linarith
  have hbLe : ⌈c * (n : ℝ)⌉₊ ≤ n - 1 := Nat.ceil_le.mpr hcnLe
  have hbLt : ⌈c * (n : ℝ)⌉₊ < n := by omega
  have hcnPos : 0 < c * (n : ℝ) := by positivity
  have hHalfLt : (n : ℝ) < 2 * (⌈c * (n : ℝ)⌉₊ : ℝ) := by
    linarith [show (n : ℝ) < 2 * (c * (n : ℝ)) by nlinarith, Nat.le_ceil (c * (n : ℝ))]
  have hnLt2b : n < 2 * ⌈c * (n : ℝ)⌉₊ := by exact_mod_cast hHalfLt
  exact ⟨hn3, by omega, hbLt, hnLt2b, Nat.ceil_lt_add_one hcnPos.le⟩

/-! ### 2. Split-Join Graph and Linear-Forest Obstruction -/

section SplitJoinGraph

/-- The split-join graph on `Fin n` with clique-side threshold `b`: distinct vertices `u` and `v`
are adjacent iff `u.val < b` or `v.val < b`. For `b ≤ n`, `{u | u.val < b}` induces a clique,
`{u | b ≤ u.val}` induces an independent set, and all edges between the two parts are present. -/
def splitJoinGraph (n b : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ (u.val < b ∨ v.val < b)
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl _ h := h.1 rfl

lemma splitJoinGraph_def (n b : ℕ) : splitJoinGraph n b =
    SimpleGraph.mk (fun u v : Fin n ↦ u ≠ v ∧ (u.val < b ∨ v.val < b))
      ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩ ⟨fun _ h ↦ h.1 rfl⟩ := (rfl)

@[simp, grind =]
theorem splitJoinGraph_adj {n b : ℕ} {u v : Fin n} :
    (splitJoinGraph n b).Adj u v ↔ u ≠ v ∧ (u.val < b ∨ v.val < b) := Iff.rfl

/-- Decidable adjacency on `splitJoinGraph`. -/
instance instDecidableRelSplitJoinGraph (n b : ℕ) :
    DecidableRel (splitJoinGraph n b).Adj := fun u v ↦
  decidable_of_iff (u ≠ v ∧ (u.val < b ∨ v.val < b)) splitJoinGraph_adj.symm

/-- The subset `{x : Fin n | x.val < b}` forms a clique in `splitJoinGraph n b`. -/
theorem isClique_splitJoinGraph_lt (n b : ℕ) :
    (splitJoinGraph n b).IsClique {x : Fin n | x.val < b} :=
  fun _ hu _ _ huv ↦ ⟨huv, .inl hu⟩

/-- Any vertex `u : Fin n` with `u.val < b` is adjacent to all other vertices of `Fin n`, so its
degree in `splitJoinGraph n b` is `n - 1`. -/
theorem degree_splitJoinGraph_of_lt {n b : ℕ} {u : Fin n} (hu : u.val < b) :
    (splitJoinGraph n b).degree u = n - 1 := by
  have hEq : (splitJoinGraph n b).neighborFinset u = Finset.univ.erase u := by
    ext v
    simp only [mem_neighborFinset, splitJoinGraph_adj, hu, true_or, and_true,
      Finset.mem_erase, Finset.mem_univ, ne_eq, eq_comm]
  rw [← card_neighborFinset_eq_degree, hEq, Finset.card_erase_of_mem (Finset.mem_univ u),
    Finset.card_fin]

/-- For `b ≤ n`, any vertex `u : Fin n` in the independent part `b ≤ u.val` has degree `b` in
`splitJoinGraph n b`. -/
theorem degree_splitJoinGraph_of_le {n b : ℕ} (hbn : b ≤ n) {u : Fin n} (hu : b ≤ u.val) :
    (splitJoinGraph n b).degree u = b := by
  have hEq : (splitJoinGraph n b).neighborFinset u = Finset.univ.image (Fin.castLE hbn) := by
    ext v
    simp only [mem_neighborFinset, splitJoinGraph_adj, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun ⟨_, hlt⟩ ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
    · have hv : v.val < b := hlt.elim (fun h ↦ absurd h (Nat.not_lt.mpr hu)) id
      exact ⟨⟨v.val, hv⟩, rfl⟩
    · subst hi
      exact ⟨fun heq ↦ by have := congrArg Fin.val heq; dsimp at this; omega, .inr i.isLt⟩
  rw [← card_neighborFinset_eq_degree, hEq,
    Finset.card_image_of_injective _
      (fun (a c : Fin b) hij ↦ Fin.ext (congrArg (Fin.val : Fin n → ℕ) hij)),
    Finset.card_fin]

/-- For `b < n`, every vertex of `splitJoinGraph n b` has degree at least `b`. -/
theorem le_degree_splitJoinGraph {n b : ℕ} (hbn : b < n) (u : Fin n) :
    b ≤ (splitJoinGraph n b).degree u := by
  by_cases hu : u.val < b
  · rw [degree_splitJoinGraph_of_lt hu]; omega
  · rw [degree_splitJoinGraph_of_le hbn.le (Nat.not_lt.mp hu)]

/-- When `3 ≤ n` and `n ≤ 2 * b`, `splitJoinGraph n b` satisfies Dirac's condition and is
Hamiltonian. -/
theorem isHamiltonian_splitJoinGraph {n b : ℕ} (hn : 3 ≤ n) (hb : n ≤ 2 * b) :
    (splitJoinGraph n b).IsHamiltonian := by
  refine isHamiltonian_of_dirac (by simpa using hn) fun u ↦ ?_
  rw [Fintype.card_fin]
  by_cases hbn : b < n
  · have hdeg := le_degree_splitJoinGraph hbn u; omega
  · have hu : u.val < b := u.isLt.trans_le (Nat.not_lt.mp hbn)
    rw [degree_splitJoinGraph_of_lt hu]; omega

/-- The path subgraph on the clique side `B = {x : Fin n | x.val < b}` of `splitJoinGraph n b`,
joining consecutive indices `0 — 1 — ⋯ — (b - 1)`. -/
def splitJoinPathB (n b : ℕ) : (splitJoinGraph n b).Subgraph where
  verts := {x : Fin n | x.val < b}
  Adj u v := u.val < b ∧ v.val < b ∧ (u.val + 1 = v.val ∨ v.val + 1 = u.val)
  adj_sub h := splitJoinGraph_adj.mpr ⟨fun heq ↦ by have := congrArg Fin.val heq; omega, .inl h.1⟩
  edge_vert h := h.1
  symm.symm _ _ h := ⟨h.2.1, h.1, h.2.2.symm⟩

lemma splitJoinPathB_def (n b : ℕ) : splitJoinPathB n b =
    { verts := {x : Fin n | x.val < b}
      Adj := fun u v ↦ u.val < b ∧ v.val < b ∧ (u.val + 1 = v.val ∨ v.val + 1 = u.val)
      adj_sub := fun h ↦
        splitJoinGraph_adj.mpr ⟨fun heq ↦ by have := congrArg Fin.val heq; omega, .inl h.1⟩
      edge_vert := fun h ↦ h.1
      symm := ⟨fun _ _ h ↦ ⟨h.2.1, h.1, h.2.2.symm⟩⟩ } := (rfl)

@[simp]
theorem splitJoinPathB_verts (n b : ℕ) :
    (splitJoinPathB n b).verts = {x : Fin n | x.val < b} := (rfl)

@[simp, grind =]
theorem splitJoinPathB_adj {n b : ℕ} {u v : Fin n} :
    (splitJoinPathB n b).Adj u v ↔
      u.val < b ∧ v.val < b ∧ (u.val + 1 = v.val ∨ v.val + 1 = u.val) := Iff.rfl

/-- The path subgraph `splitJoinPathB n b` is a linear forest for all `n` and `b`. -/
theorem isLinearForestSubgraph_splitJoinPathB (n b : ℕ) :
    IsLinearForestSubgraph (splitJoinPathB n b) := by
  refine isLinearForestSubgraph_iff_isAcyclic_and_ncard.mpr ⟨?_, fun w ↦ ?_⟩
  · refine isAcyclic_of_forall_adj_le_eq (fun x : (splitJoinPathB n b).verts ↦ x.1.val)
      fun v u₁ u₂ hu₁ hu₂ hle₁ hle₂ ↦ ?_
    change (splitJoinPathB n b).Adj v.1 u₁.1 at hu₁
    change (splitJoinPathB n b).Adj v.1 u₂.1 at hu₂
    rw [splitJoinPathB_adj] at hu₁ hu₂
    exact Subtype.ext (Fin.ext (by omega))
  · have hSub : (splitJoinPathB n b).neighborSet w ⊆
        {u : Fin n | u.val + 1 = w.val} ∪ {u : Fin n | w.val + 1 = u.val} := by
      intro u hu
      rw [Subgraph.mem_neighborSet, splitJoinPathB_adj] at hu
      exact hu.2.2.elim .inr .inl
    have h₁ : ({u : Fin n | u.val + 1 = w.val}).ncard ≤ 1 :=
      (Set.ncard_le_one (Set.toFinite _)).mpr fun x hx y hy ↦ by
        simp only [Set.mem_ofPred_eq] at hx hy; exact Fin.ext (by omega)
    have h₂ : ({u : Fin n | w.val + 1 = u.val}).ncard ≤ 1 :=
      (Set.ncard_le_one (Set.toFinite _)).mpr fun x hx y hy ↦ by
        simp only [Set.mem_ofPred_eq] at hx hy; exact Fin.ext (by omega)
    exact ((Set.ncard_le_ncard hSub (Set.toFinite _)).trans (Set.ncard_union_le _ _)).trans
      (Nat.add_le_add h₁ h₂)

/-- For `1 ≤ b ≤ n`, the linear forest `splitJoinPathB n b` has `b - 1` edges. -/
theorem ncard_edgeSet_splitJoinPathB {n b : ℕ} (hb1 : 1 ≤ b) (hbn : b ≤ n) :
    (splitJoinPathB n b).edgeSet.ncard = b - 1 := by
  let f : Fin (b - 1) → Sym2 (Fin n) := fun i ↦ s(⟨i.val, by omega⟩, ⟨i.val + 1, by omega⟩)
  have hfInj : Function.Injective f := fun i j hij ↦ by
    dsimp [f] at hij
    rw [Sym2.eq_iff] at hij
    rcases hij with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) h1)
    · have := congrArg (Fin.val : Fin n → ℕ) h1
      have := congrArg (Fin.val : Fin n → ℕ) h2
      dsimp at *; omega
  have hRange : Set.range f = (splitJoinPathB n b).edgeSet := by
    ext e
    refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun he ↦ ?_⟩
    · subst hi; rw [Subgraph.mem_edgeSet, splitJoinPathB_adj]; dsimp; omega
    · induction e using Sym2.ind with | h u v =>
      rw [Subgraph.mem_edgeSet, splitJoinPathB_adj] at he
      obtain ⟨_, _, huv | hvu⟩ := he
      · exact ⟨⟨u.val, by omega⟩, by simp [f, huv]⟩
      · refine ⟨⟨v.val, by omega⟩, ?_⟩
        dsimp [f]; rw [Sym2.eq_swap]; congr 1; exact Fin.ext (by dsimp; omega)
  rw [← hRange, Set.ncard_range_of_injective hfInj, Nat.card_fin]

private lemma ncard_edgeSet_of_isHamiltonianCycle {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {u : V} {p : G.Walk u u} (hp : p.IsHamiltonianCycle) :
    p.edgeSet.ncard = Fintype.card V := by
  rw [← p.coe_edges_toFinset, Set.ncard_coe_finset,
    List.toFinset_card_of_nodup hp.isCycle.edges_nodup, Walk.length_edges, hp.length_eq]

private lemma hamiltonianCycle_splitJoinGraph_inter_aux {n b : ℕ} (hbn : b ≤ n)
    {u : Fin n} {p : (splitJoinGraph n b).Walk u u} (hp : p.IsHamiltonianCycle)
    {F : (splitJoinGraph n b).Subgraph} (hF : F.verts ⊆ {x : Fin n | x.val < b}) :
    n ≤ 2 * b ∧ (p.toSubgraph.edgeSet ∩ F.edgeSet).ncard ≤ 2 * b - n := by
  classical
  let H := p.toSubgraph
  let EA : Set (Sym2 (Fin n)) := {e ∈ H.edgeSet | ∃ x : Fin n, b ≤ x.val ∧ x ∈ e}
  let S := Σ x : {x : Fin n // b ≤ x.val}, H.neighborSet x.1
  let φ : S → EA := fun ⟨x, y⟩ ↦
    ⟨s(x.1, y.1), H.mem_edgeSet.mpr y.2, x.1, x.2, Sym2.mem_mk_left _ _⟩
  have hφBij : Function.Bijective φ := by
    refine ⟨fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ heq ↦ ?_, fun ⟨e, heH, x, hxb, hxe⟩ ↦ ?_⟩
    · have hSym := congrArg Subtype.val heq
      dsimp [φ] at hSym
      rw [Sym2.eq_iff] at hSym
      have hy₂ : y₂.1.val < b :=
        (H.adj_sub y₂.2).2.elim (fun h ↦ absurd h (Nat.not_lt.mpr x₂.2)) id
      rcases hSym with ⟨hx, hy⟩ | ⟨hxy, _⟩
      · have hx' : x₁ = x₂ := Subtype.ext hx
        subst hx'
        exact congrArg (Sigma.mk x₁) (Subtype.ext hy)
      · have hx₁ := x₁.2; rw [hxy] at hx₁; omega
    · induction e using Sym2.ind with | h v w =>
      rw [Subgraph.mem_edgeSet] at heH
      rw [Sym2.mem_iff] at hxe
      rcases hxe with rfl | rfl
      · exact ⟨⟨⟨x, hxb⟩, ⟨w, heH⟩⟩, rfl⟩
      · exact ⟨⟨⟨x, hxb⟩, ⟨v, heH.symm⟩⟩, Subtype.ext Sym2.eq_swap⟩
  let _ : Fintype {x : Fin n // b ≤ x.val} := Fintype.ofFinite _
  let _ : ∀ x : {x : Fin n // b ≤ x.val}, Fintype (H.neighborSet x.1) :=
    fun _ ↦ Fintype.ofFinite _
  have hCardEA : EA.ncard = Fintype.card S := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofBijective φ hφBij),
      Nat.card_eq_fintype_card]
  have hCardN : ∀ x : {x : Fin n // b ≤ x.val}, Fintype.card (H.neighborSet x.1) = 2 := fun x ↦ by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact hp.isCycle.ncard_neighborSet_toSubgraph_eq_two (hp.mem_support x.1)
  have hCardA : Fintype.card {x : Fin n // b ≤ x.val} = n - b :=
    (Fintype.card_congr
      ({ toFun := fun x ↦ ⟨x.1.val - b, by have := x.1.isLt; have := x.2; omega⟩
         invFun := fun i ↦ ⟨⟨b + i.val, by have := i.isLt; omega⟩, by dsimp; omega⟩
         left_inv := fun x ↦ Subtype.ext (Fin.ext (by have := x.2; dsimp; omega))
         right_inv := fun i ↦ Fin.ext (by dsimp; omega) } :
        {x : Fin n // b ≤ x.val} ≃ Fin (n - b))).trans (Fintype.card_fin _)
  rw [Fintype.card_sigma, Finset.sum_congr rfl (fun x _ ↦ hCardN x), Finset.sum_const,
    Finset.card_univ, hCardA, smul_eq_mul, mul_comm] at hCardEA
  have hDisj : Disjoint EA (H.edgeSet ∩ F.edgeSet) :=
    Set.disjoint_left.mpr fun _ ⟨_, x, hxb, hxe⟩ ⟨_, heF⟩ ↦
      Nat.not_lt.mpr hxb (hF (F.mem_verts_of_mem_edge heF hxe))
  have hSub : EA ∪ (H.edgeSet ∩ F.edgeSet) ⊆ H.edgeSet :=
    Set.union_subset (fun _ h ↦ h.1) Set.inter_subset_left
  have hBnd := (Set.ncard_union_eq hDisj (Set.toFinite _) (Set.toFinite _)).symm.trans_le
    (Set.ncard_le_ncard hSub (Set.toFinite _))
  have hCardH : H.edgeSet.ncard = n := by
    rw [Walk.edgeSet_toSubgraph, ncard_edgeSet_of_isHamiltonianCycle hp, Fintype.card_fin]
  dsimp [H] at hCardEA hBnd hCardH
  omega

/-- If `splitJoinGraph n b` (`b ≤ n`) admits a Hamilton cycle, then `n ≤ 2 * b`. -/
theorem le_two_mul_of_isHamiltonianCycle_splitJoinGraph {n b : ℕ} (hbn : b ≤ n)
    {u : Fin n} {p : (splitJoinGraph n b).Walk u u} (hp : p.IsHamiltonianCycle) :
    n ≤ 2 * b :=
  (hamiltonianCycle_splitJoinGraph_inter_aux hbn hp (splitJoinPathB_verts n b).le).1

/-- Every Hamilton cycle in `splitJoinGraph n b` (`b ≤ n`) shares at most `2 * b - n` edges with
any subgraph `F` supported inside `{x : Fin n | x.val < b}`. -/
theorem ncard_toSubgraph_inter_le_of_verts_subset {n b : ℕ} (hbn : b ≤ n)
    {u : Fin n} {p : (splitJoinGraph n b).Walk u u} (hp : p.IsHamiltonianCycle)
    {F : (splitJoinGraph n b).Subgraph} (hF : F.verts ⊆ {x : Fin n | x.val < b}) :
    (p.toSubgraph.edgeSet ∩ F.edgeSet).ncard ≤ 2 * b - n :=
  (hamiltonianCycle_splitJoinGraph_inter_aux hbn hp hF).2

/-- Every Hamilton cycle `p` in `splitJoinGraph n b` (`b ≤ n`) satisfies
`(p.toSubgraph.edgeSet ∩ (splitJoinPathB n b).edgeSet).ncard ≤ 2 * b - n`. -/
theorem ncard_toSubgraph_inter_splitJoinPathB_le {n b : ℕ} (hbn : b ≤ n)
    {u : Fin n} {p : (splitJoinGraph n b).Walk u u} (hp : p.IsHamiltonianCycle) :
    (p.toSubgraph.edgeSet ∩ (splitJoinPathB n b).edgeSet).ncard ≤ 2 * b - n :=
  ncard_toSubgraph_inter_le_of_verts_subset hbn hp (splitJoinPathB_verts n b).le

/-- Every Hamilton cycle `p` in `splitJoinGraph n b` (`b ≤ n`) contains at most `2 * b - n` edges
of `splitJoinPathB n b`. -/
theorem ncard_splitJoinPathB_mem_edges_le {n b : ℕ} (hbn : b ≤ n)
    {u : Fin n} {p : (splitJoinGraph n b).Walk u u} (hp : p.IsHamiltonianCycle) :
    {e ∈ (splitJoinPathB n b).edgeSet | e ∈ p.edges}.ncard ≤ 2 * b - n := by
  have hEq : {e ∈ (splitJoinPathB n b).edgeSet | e ∈ p.edges} =
      p.toSubgraph.edgeSet ∩ (splitJoinPathB n b).edgeSet := by
    ext e; simp [and_comm]
  rw [hEq]
  exact ncard_toSubgraph_inter_splitJoinPathB_le hbn hp

/-- For `1 / 2 < c < 1` and all sufficiently large `n`, `G := splitJoinGraph n ⌈c * n⌉₊` and
`F := splitJoinPathB n ⌈c * n⌉₊` satisfy `δ(G) ≥ c * n`, `G.IsHamiltonian`,
`IsLinearForestSubgraph F`, `|E(F)| = ⌈c * n⌉₊ - 1 ≥ c * n - 1`, and every Hamilton cycle `p` in
`G` shares at most `2 * ⌈c * n⌉₊ - n < (2 * c - 1) * n + 2` edges with `F` (and at most
`(2 * c - 1) * n` whenever `c * n` is an integer). -/
theorem exists_graph_linearForest_hamiltonianCycle_inter_le {c : ℝ} (hc1 : 1 / 2 < c)
    (hc2 : c < 1) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      let G := splitJoinGraph n ⌈c * (n : ℝ)⌉₊
      let F := splitJoinPathB n ⌈c * (n : ℝ)⌉₊
      (∀ v : Fin n, c * (n : ℝ) ≤ (G.degree v : ℝ)) ∧
        G.IsHamiltonian ∧
        IsLinearForestSubgraph F ∧
        F.edgeSet.ncard = ⌈c * (n : ℝ)⌉₊ - 1 ∧
        c * (n : ℝ) - 1 ≤ (F.edgeSet.ncard : ℝ) ∧
        ∀ {u : Fin n} (p : G.Walk u u), p.IsHamiltonianCycle →
          ((F.edgeSet ∩ p.edgeSet).ncard : ℝ) ≤ 2 * (⌈c * (n : ℝ)⌉₊ : ℝ) - (n : ℝ) ∧
            ((F.edgeSet ∩ p.edgeSet).ncard : ℝ) < (2 * c - 1) * (n : ℝ) + 2 ∧
            ((∃ k : ℕ, c * (n : ℝ) = (k : ℝ)) →
              ((F.edgeSet ∩ p.edgeSet).ncard : ℝ) ≤ (2 * c - 1) * (n : ℝ)) := by
  obtain ⟨n₀, hn₀⟩ := exists_nat_ceil_bounds hc1 hc2
  refine ⟨n₀, fun n hn ↦ ?_⟩
  obtain ⟨hn3, hb1, hbLt, hnLt2b, hbCeilLt⟩ := hn₀ n hn
  let b := ⌈c * (n : ℝ)⌉₊
  have hFCard : (splitJoinPathB n b).edgeSet.ncard = b - 1 :=
    ncard_edgeSet_splitJoinPathB hb1 hbLt.le
  refine ⟨fun v ↦ (Nat.le_ceil _).trans (by exact_mod_cast le_degree_splitJoinGraph hbLt v),
    isHamiltonian_splitJoinGraph hn3 hnLt2b.le,
    isLinearForestSubgraph_splitJoinPathB n b, hFCard, ?_, fun p hp ↦ ?_⟩
  · rw [hFCard, Nat.cast_sub hb1, Nat.cast_one]
    linarith [Nat.le_ceil (c * (n : ℝ))]
  · have hInterNat : ((splitJoinPathB n b).edgeSet ∩ p.edgeSet).ncard ≤ 2 * b - n := by
      rw [Set.inter_comm, ← Walk.edgeSet_toSubgraph]
      exact ncard_toSubgraph_inter_splitJoinPathB_le hbLt.le hp
    have hInterReal :
        (((splitJoinPathB n b).edgeSet ∩ p.edgeSet).ncard : ℝ) ≤ 2 * (b : ℝ) - (n : ℝ) := by
      have hCast : ((2 * b - n : ℕ) : ℝ) = 2 * (b : ℝ) - (n : ℝ) := by
        rw [Nat.cast_sub hnLt2b.le, Nat.cast_mul, Nat.cast_ofNat]
      exact hCast ▸ (by exact_mod_cast hInterNat)
    refine ⟨hInterReal, ?_, fun ⟨k, hk⟩ ↦ ?_⟩
    · have hStrict : 2 * (b : ℝ) - (n : ℝ) < (2 * c - 1) * (n : ℝ) + 2 := by
        dsimp [b]; linarith
      exact hInterReal.trans_lt hStrict
    · have hbEq : (b : ℝ) = c * (n : ℝ) := by
        dsimp [b]; rw [hk, Nat.ceil_natCast]
      linarith

end SplitJoinGraph

/-! ### 3. Integrality and Clique-Forest Witnesses -/

section ErrataWitnesses

/-- Every linear forest `F` supported inside a vertex set `B` of finite cardinality `b ≥ 1` (in
particular inside a clique `B` of size `b`) has at most `b - 1` edges, strictly fewer than `b`. -/
theorem prop_construction_clique_forest_lt {V : Type*} [Finite V] {G : SimpleGraph V}
    {B : Set V} {b : ℕ} (hb : 1 ≤ b) (hB : B.ncard = b) {F : G.Subgraph}
    (hF : IsLinearForestSubgraph F) (hFB : F.verts ⊆ B) :
    F.edgeSet.ncard ≤ b - 1 ∧ F.edgeSet.ncard < b := by
  rcases F.verts.eq_empty_or_nonempty with hEmpty | ⟨v, hv⟩
  · have hEdgeEmpty : F.edgeSet = ∅ := by
      ext e; simp only [Set.mem_empty_iff_false, iff_false]
      intro he
      induction e using Sym2.ind with | h x _ =>
      exact Set.notMem_empty x (hEmpty ▸ F.edge_vert he)
    rw [hEdgeEmpty, Set.ncard_empty]; omega
  · have hEdgeEq : F.coe.edgeSet.ncard = F.edgeSet.ncard := by
      rw [← F.image_coe_edgeSet_coe,
        Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
    have hVertLe : Nat.card F.verts ≤ b := by
      rw [Nat.card_coe_set_eq, ← hB]
      exact Set.ncard_le_ncard hFB (Set.toFinite B)
    have hCompPos : 1 ≤ Nat.card F.coe.ConnectedComponent := by
      have : Nonempty F.coe.ConnectedComponent := ⟨F.coe.connectedComponentMk ⟨v, hv⟩⟩
      exact Nat.one_le_iff_ne_zero.mpr (Nat.card_ne_zero.mpr ⟨inferInstance, inferInstance⟩)
    have hSum := hF.isAcyclic.ncard_edgeSet_add_card_connectedComponent
    omega

/-- Non-integrality witness for `c = √2 / 2 ∈ (1 / 2, 1)`: for **every** `n ≥ 1` and **every**
simple graph `G`, no subgraph `F` of `G` satisfies `(F.edgeSet.ncard : ℝ) = c * n`. -/
theorem prop_construction_noninteger_witness :
    let c : ℝ := Real.sqrt 2 / 2
    1 / 2 < c ∧ c < 1 ∧
      ∀ ⦃n : ℕ⦄, 1 ≤ n → ∀ {V : Type*} (G : SimpleGraph V) (F : G.Subgraph),
        (F.edgeSet.ncard : ℝ) ≠ c * (n : ℝ) := by
  have hSq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hNonneg : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  refine ⟨by nlinarith, by nlinarith, fun n hn _ _ F hEq ↦ ?_⟩
  have hnNe : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let q : ℚ := (2 * (F.edgeSet.ncard : ℚ)) / (n : ℚ)
  have hRat : (q : ℝ) = Real.sqrt 2 := by push_cast [q]; rw [div_eq_iff hnNe]; linarith
  exact irrational_sqrt_two ⟨q, hRat⟩

end ErrataWitnesses

/-! ### 4. Concrete Finite Benchmarks -/

section Benchmarks

/-- Finite small-order threshold benchmark for `c = 3 / 4 ∈ (1 / 2, 1)` and `n = 4` (showing
`n₀ > 4` in `exists_graph_linearForest_hamiltonianCycle_inter_le`): every graph `G` on `Fin 4`
with `δ(G) ≥ c * n = 3` equals `⊤`, and every linear forest `F` in `G` with `c * n = 3` edges
is contained in a Hamilton cycle of `G` sharing all `3 > 2 = (2 * c - 1) * n` edges of `F`. -/
theorem prop_construction_fin4_witness :
    let c : ℝ := 3 / 4
    let n : ℕ := 4
    1 / 2 < c ∧ c < 1 ∧
      ∀ (G : SimpleGraph (Fin 4)) [DecidableRel G.Adj],
        (∀ v : Fin 4, c * (n : ℝ) ≤ (G.degree v : ℝ)) →
          G = ⊤ ∧
            ∀ F : G.Subgraph, IsLinearForestSubgraph F → (F.edgeSet.ncard : ℝ) = c * (n : ℝ) →
              ∃ (u : Fin 4) (p : G.Walk u u), p.IsHamiltonianCycle ∧
                F.edgeSet ⊆ p.edgeSet ∧
                (2 * c - 1) * (n : ℝ) < ((F.edgeSet ∩ p.edgeSet).ncard : ℝ) := by
  refine ⟨by norm_num, by norm_num, fun G _ hDeg ↦ ?_⟩
  have hDegNat : ∀ v : Fin 4, 3 ≤ G.degree v := fun v ↦ by
    have hv := hDeg v; norm_num at hv; exact_mod_cast hv
  have hTop : G = ⊤ := by
    rw [eq_top_iff_forall_ne_adj]; intro u v huv; by_contra hNotAdj
    have hSub : G.neighborFinset u ⊆ (Finset.univ.erase v).erase u := fun w hw ↦ by
      rw [mem_neighborFinset] at hw
      refine Finset.mem_erase.mpr
        ⟨(G.ne_of_adj hw).symm, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
      rintro rfl; exact hNotAdj hw
    have hCard := card_neighborFinset_eq_degree G u ▸ Finset.card_le_card hSub
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv, Finset.mem_univ u⟩),
      Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_fin] at hCard
    have := hDegNat u; omega
  refine ⟨hTop, fun F hFLin hFReal ↦ ?_⟩
  have hFCard : F.edgeSet.ncard = 3 := by norm_num at hFReal; exact_mod_cast hFReal
  have hEdgeCoe : F.coe.edgeSet.ncard = 3 := by
    rw [← hFCard, ← F.image_coe_edgeSet_coe,
      Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
  have hVertNonempty : F.verts.Nonempty := by
    obtain ⟨e, he⟩ := Set.nonempty_of_ncard_ne_zero (by omega : F.edgeSet.ncard ≠ 0)
    induction e using Sym2.ind with | h a _ =>
    exact ⟨a, F.edge_vert he⟩
  obtain ⟨v₀, hv₀⟩ := hVertNonempty
  have hCompPos : 1 ≤ Nat.card F.coe.ConnectedComponent := by
    have : Nonempty F.coe.ConnectedComponent := ⟨F.coe.connectedComponentMk ⟨v₀, hv₀⟩⟩
    exact Nat.one_le_iff_ne_zero.mpr (Nat.card_ne_zero.mpr ⟨inferInstance, inferInstance⟩)
  have hVertLe : F.verts.ncard ≤ 4 :=
    (Set.ncard_le_ncard (Set.subset_univ F.verts) (Set.toFinite _)).trans_eq
      (by rw [Set.ncard_univ, Nat.card_fin])
  have hSum := hFLin.isAcyclic.ncard_edgeSet_add_card_connectedComponent
  rw [Nat.card_coe_set_eq] at hSum
  have hVertEq4 : F.verts.ncard = 4 := by omega
  have hCompEq1 : Nat.card F.coe.ConnectedComponent = 1 := by omega
  have hSpan : F.IsSpanning := by
    have hUniv : F.verts = Set.univ :=
      Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
        (by rw [Set.ncard_univ, Nat.card_fin, hVertEq4])
    exact fun x ↦ hUniv ▸ Set.mem_univ x
  obtain ⟨P, hPF⟩ :=
    exists_pathForest_of_subgraph (isSpanningLinearForest_iff.mpr ⟨hSpan, hFLin⟩) hCompEq1
  let q := P.path 0
  have hqPath : q.IsPath := P.isPath 0
  have hqCov : ∀ x : Fin 4, x ∈ q.support := fun x ↦ by
    obtain ⟨i, hi⟩ := P.cover x; obtain rfl := Fin.eq_zero i; exact hi
  have hqLen : q.length = 3 := by simpa using (hqPath.isHamiltonian_of_mem hqCov).length_eq
  have huvNe : P.startPt 0 ≠ P.endPt 0 := fun hEq ↦ by
    have h0 : q.getVert 0 = q.getVert q.length := by
      rw [Walk.getVert_zero, Walk.getVert_length]; exact hEq
    have := hqPath.getVert_injOn (show 0 ≤ q.length from Nat.zero_le _)
      (show q.length ≤ q.length from le_rfl) h0
    omega
  have hAdj : G.Adj (P.endPt 0) (P.startPt 0) :=
    (eq_top_iff_forall_ne_adj.mp hTop) _ _ huvNe.symm
  have hNotMemEdges : s(P.endPt 0, P.startPt 0) ∉ q.edges := fun hMem ↦ by
    have hSubAdj : q.toSubgraph.Adj (P.startPt 0) (P.endPt 0) :=
      Walk.adj_toSubgraph_iff_mem_edges.mpr (Sym2.eq_swap ▸ hMem)
    have hEndEq : q.snd = P.endPt 0 := hqPath.snd_of_toSubgraph_adj hSubAdj
    have hInj := hqPath.getVert_injOn (show 1 ≤ q.length by omega)
      (show q.length ≤ q.length from le_rfl) (hEndEq.trans (Walk.getVert_length q).symm)
    omega
  let cyc : G.Walk (P.endPt 0) (P.endPt 0) := Walk.cons hAdj q
  have hCyc : cyc.IsCycle := (Walk.cons_isCycle_iff q hAdj).mpr ⟨hqPath, hNotMemEdges⟩
  have hHamCyc : cyc.IsHamiltonianCycle :=
    Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨hCyc, by simp [cyc, hqLen]⟩
  have hSubEdge : F.edgeSet ⊆ cyc.edgeSet := fun e he ↦ by
    rw [← hPF, P.mem_edgeSet_toSubgraph] at he
    obtain ⟨i, hi⟩ := he; obtain rfl := Fin.eq_zero i
    exact Walk.edgeSet_cons hAdj q ▸ Set.mem_insert_of_mem _ hi
  refine ⟨P.endPt 0, cyc, hHamCyc, hSubEdge, ?_⟩
  rw [Set.inter_eq_self_of_subset_left hSubEdge, hFCard]; norm_num

/-- Concrete `n = 5, b = 3` (`c = 3 / 5`) benchmark for `splitJoinGraph`: `splitJoinGraph 5 3` is
Hamiltonian with minimum degree `3`, `splitJoinPathB 5 3` is a `2`-edge linear forest, and every
Hamilton cycle shares at most `1 < 2` edge with `splitJoinPathB 5 3`. -/
theorem splitJoinGraph_five_three_benchmark :
    (splitJoinGraph 5 3).IsHamiltonian ∧
      (∀ v : Fin 5, 3 ≤ (splitJoinGraph 5 3).degree v) ∧
      IsLinearForestSubgraph (splitJoinPathB 5 3) ∧
      (splitJoinPathB 5 3).edgeSet.ncard = 2 ∧
      ∀ {u : Fin 5} (p : (splitJoinGraph 5 3).Walk u u), p.IsHamiltonianCycle →
        (p.toSubgraph.edgeSet ∩ (splitJoinPathB 5 3).edgeSet).ncard ≤ 1 :=
  ⟨isHamiltonian_splitJoinGraph (by decide) (by decide),
    le_degree_splitJoinGraph (by decide),
    isLinearForestSubgraph_splitJoinPathB 5 3,
    ncard_edgeSet_splitJoinPathB (by decide) (by decide),
    fun _ hp ↦ ncard_toSubgraph_inter_splitJoinPathB_le (by decide) hp⟩

/-- Negative Hamiltonicity benchmark: `splitJoinGraph 5 2` (`2 * b < n`) is not Hamiltonian. -/
theorem not_isHamiltonian_splitJoinGraph_five_two : ¬ (splitJoinGraph 5 2).IsHamiltonian := by
  intro hHam
  obtain ⟨_, p, hp⟩ := hHam (by decide)
  have := le_two_mul_of_isHamiltonianCycle_splitJoinGraph (by decide : 2 ≤ 5) hp
  omega

end Benchmarks

end Papers.arxiv_2602_23801
