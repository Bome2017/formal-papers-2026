module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julia Baligacs, Bartłomiej Bosek, Paweł
   Putra, Marek Sokołowski, Anna Zych-Pawlewicz, "A tight lower bound for malicious online
   bipartite matching with limited recourse budget", arXiv:2608.22524,
   https://arxiv.org/abs/2608.22524. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_22524.IncidenceGraph
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Cycle Subdivision and Girth Lower Bound (Section 3.2)

This module formalizes the cycle-subdivision girth lemma (`lem:girth_subdivide`) of Section 3.2
(`sec:construct_G`) of Baligács, Bosek, Putra, Sokołowski, and Zych-Pawlewicz (`arXiv:2608.22524`):

## Main definitions

- `IsEdgeMatching`: predicate stating that a set of edges `D ⊆ Sym2 V` is pairwise non-incident.
- `cycleNext`: the cyclic successor permutation `V ≃ V` induced by a Hamiltonian cycle `H`.
- `subdivideCycleGraph`: the graph on `V × Fin s` obtained by subdividing each cycle edge
  `{u, next u}` exactly `s - 1` times while keeping all chord edges between original vertices.

## Main results

- `two_mul_girth_subdivideCycleGraph_ge`, `lem_girth_subdivide`: Lemma (`lem:girth_subdivide`)
  showing `girth(G') ≥ ((s + 1) / 2) * girth(G)` when subdividing edges of a Hamiltonian cycle
  whose chords form a matching.
-/

public section

namespace Papers.arxiv_2608_22524

open Finset SimpleGraph

/-! ### Edge matchings and cycle subdivision (`lem:girth_subdivide`) -/

/-- A set of edges `D` in a graph is a matching if no two distinct edges share a vertex. -/
def IsEdgeMatching {V : Type*} (D : Set (Sym2 V)) : Prop :=
  ∀ e₁ ∈ D, ∀ e₂ ∈ D, ∀ v : V, v ∈ e₁ → v ∈ e₂ → e₁ = e₂

/-- Introduction lemma for `IsEdgeMatching`. -/
theorem IsEdgeMatching.mk {V : Type*} {D : Set (Sym2 V)}
    (h : ∀ e₁ ∈ D, ∀ e₂ ∈ D, ∀ v : V, v ∈ e₁ → v ∈ e₂ → e₁ = e₂) :
    IsEdgeMatching D :=
  h

/-- Elimination lemma for `IsEdgeMatching`: two edges in a matching sharing a vertex are equal. -/
theorem IsEdgeMatching.eq_of_mem {V : Type*} {D : Set (Sym2 V)} (h : IsEdgeMatching D)
    {e₁ e₂ : Sym2 V} (h₁ : e₁ ∈ D) (h₂ : e₂ ∈ D) {v : V} (hv₁ : v ∈ e₁) (hv₂ : v ∈ e₂) :
    e₁ = e₂ :=
  h e₁ h₁ e₂ h₂ v hv₁ hv₂

/-- Construct a cyclic successor bijection `V ≃ V` from a Hamiltonian cycle `H`. -/
noncomputable def cycleNext {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {a : V} (H : G.Walk a a) (hH : H.IsHamiltonianCycle) : V ≃ V := by
  have hcyc : H.IsCycle := hH.isCycle
  have hpos : 0 < H.length := by have := hcyc.three_le_length; omega
  have hlen : H.length = Fintype.card V :=
    (SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mp hH).2
  have hinj : Function.Injective (fun i : Fin H.length ↦ H.getVert i.val) :=
    fun i j hij ↦ Fin.ext (hcyc.getVert_injOn' (Nat.le_sub_one_of_lt i.isLt)
      (Nat.le_sub_one_of_lt j.isLt) hij)
  have hbij : Function.Bijective (fun i : Fin H.length ↦ H.getVert i.val) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by rw [Fintype.card_fin, hlen]⟩
  let e : Fin H.length ≃ V := Equiv.ofBijective _ hbij
  let rot : Fin H.length ≃ Fin H.length :=
    { toFun := fun i ↦ ⟨(i.val + 1) % H.length, Nat.mod_lt _ hpos⟩
      invFun := fun i ↦ ⟨(i.val + H.length - 1) % H.length, Nat.mod_lt _ hpos⟩
      left_inv := fun i ↦ Fin.ext (by
        dsimp only
        by_cases hlast : i.val + 1 = H.length
        · simp [hlast, Nat.mod_eq_of_lt (show H.length - 1 < H.length by omega)]
          omega
        · have hlt : i.val + 1 < H.length := by omega
          rw [Nat.mod_eq_of_lt hlt,
            show i.val + 1 + H.length - 1 = H.length + i.val by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt i.isLt])
      right_inv := fun i ↦ Fin.ext (by
        dsimp only
        by_cases h0 : i.val = 0
        · simp [h0, Nat.mod_eq_of_lt (show H.length - 1 < H.length by omega),
            show H.length - 1 + 1 = H.length by omega]
        · have hlt : i.val - 1 < H.length := by have := i.isLt; omega
          rw [show i.val + H.length - 1 = H.length + (i.val - 1) by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt hlt,
            show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt i.isLt]) }
  exact e.symm.trans (rot.trans e)

/-- Properties of `cycleNext H hH`: adjacency, no fixed points or 2-cycles, and exact edge
characterization of `H`. -/
theorem cycleNext_spec {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {a : V} (H : G.Walk a a) (hH : H.IsHamiltonianCycle) :
    (∀ u : V, G.Adj u (cycleNext H hH u)) ∧
    (∀ u : V, cycleNext H hH u ≠ u) ∧
    (∀ u : V, cycleNext H hH (cycleNext H hH u) ≠ u) ∧
    (∀ u v : V, s(u, v) ∈ H.edges ↔ v = cycleNext H hH u ∨ u = cycleNext H hH v) := by
  have hcyc : H.IsCycle := hH.isCycle
  have h3 : 3 ≤ H.length := hcyc.three_le_length
  have hpos : 0 < H.length := by omega
  have hlen : H.length = Fintype.card V :=
    (SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mp hH).2
  have hinj : Function.Injective (fun i : Fin H.length ↦ H.getVert i.val) :=
    fun i j hij ↦ Fin.ext (hcyc.getVert_injOn' (Nat.le_sub_one_of_lt i.isLt)
      (Nat.le_sub_one_of_lt j.isLt) hij)
  have hbij : Function.Bijective (fun i : Fin H.length ↦ H.getVert i.val) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by rw [Fintype.card_fin, hlen]⟩
  have hnext_getVert : ∀ i : Fin H.length,
      cycleNext H hH (H.getVert i.val) = H.getVert ((i.val + 1) % H.length) := by
    intro i
    unfold cycleNext
    have hsym : (Equiv.ofBijective (fun j : Fin H.length ↦ H.getVert j.val) hbij).symm
        (H.getVert i.val) = i :=
      Equiv.symm_apply_apply _ i
    simp [Equiv.trans_apply, hsym]
  have hget_mod : ∀ i : Fin H.length,
      H.getVert ((i.val + 1) % H.length) = H.getVert (i.val + 1) := by
    intro i
    by_cases hlast : i.val + 1 = H.length
    · simp [hlast]
    · rw [Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u
    obtain ⟨i, rfl⟩ := hbij.2 u
    rw [hnext_getVert i, hget_mod i]
    exact H.adj_getVert_succ i.isLt
  · intro u
    obtain ⟨i, rfl⟩ := hbij.2 u
    rw [hnext_getVert i]
    intro heq
    have hfin : (⟨(i.val + 1) % H.length, Nat.mod_lt _ hpos⟩ : Fin H.length) = i := hinj heq
    have hval : (i.val + 1) % H.length = i.val := congrArg Fin.val hfin
    by_cases hlast : i.val + 1 = H.length
    · rw [hlast, Nat.mod_self] at hval; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hval; omega
  · intro u
    obtain ⟨i, rfl⟩ := hbij.2 u
    rw [hnext_getVert i, hnext_getVert ⟨(i.val + 1) % H.length, Nat.mod_lt _ hpos⟩]
    intro heq
    have hfin : (⟨((i.val + 1) % H.length + 1) % H.length, Nat.mod_lt _ hpos⟩ : Fin H.length) =
        i := hinj heq
    have hval : ((i.val + 1) % H.length + 1) % H.length = i.val := congrArg Fin.val hfin
    have hmod : ((i.val + 1) % H.length + 1) % H.length = (i.val + 2) % H.length := by
      rw [Nat.mod_add_mod, show i.val + 1 + 1 = i.val + 2 by omega]
    rw [hmod] at hval
    by_cases hlt : i.val + 2 < H.length
    · rw [Nat.mod_eq_of_lt hlt] at hval; omega
    · have hsub : i.val + 2 = H.length + (i.val + 2 - H.length) := by omega
      rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hval; omega
  · intro u v
    constructor
    · intro hmem
      rw [List.mem_iff_getElem] at hmem
      rcases hmem with ⟨i, hi, heq⟩
      have hilt : i < H.length := by rwa [SimpleGraph.Walk.length_edges] at hi
      rw [SimpleGraph.Walk.getElem_edges hi] at heq
      have hsym : s(H.getVert i, H.getVert (i + 1)) = s(u, v) := heq
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · left; rw [hnext_getVert ⟨i, hilt⟩, hget_mod ⟨i, hilt⟩]
      · right; rw [hnext_getVert ⟨i, hilt⟩, hget_mod ⟨i, hilt⟩]
    · rintro (rfl | rfl)
      · obtain ⟨i, rfl⟩ := hbij.2 u
        rw [hnext_getVert i, hget_mod i]
        have hi : i.val < H.edges.length := by rw [SimpleGraph.Walk.length_edges]; exact i.isLt
        rw [← SimpleGraph.Walk.getElem_edges hi]
        exact List.getElem_mem hi
      · obtain ⟨i, rfl⟩ := hbij.2 v
        rw [hnext_getVert i, hget_mod i, Sym2.eq_swap]
        have hi : i.val < H.edges.length := by rw [SimpleGraph.Walk.length_edges]; exact i.isLt
        rw [← SimpleGraph.Walk.getElem_edges hi]
        exact List.getElem_mem hi

/-- The graph obtained from `G` by subdividing each cycle edge `{u, next u}` exactly `s - 1`
times (replacing it with a path of length `s` through `(u, 0), (u, 1), ..., (u, s - 1),
(next u, 0)`), while preserving all chord edges between original vertices `(u, 0)`. -/
def subdivideCycleGraph {V : Type*} (G : SimpleGraph V) (next : V ≃ V) (s : ℕ) :
    SimpleGraph (V × Fin s) where
  Adj x y :=
    (x.1 = y.1 ∧ (x.2.val + 1 = y.2.val ∨ y.2.val + 1 = x.2.val)) ∨
    (y.1 = next x.1 ∧ x.1 ≠ y.1 ∧ x.2.val = s - 1 ∧ y.2.val = 0) ∨
    (x.1 = next y.1 ∧ x.1 ≠ y.1 ∧ y.2.val = s - 1 ∧ x.2.val = 0) ∨
    (x.2.val = 0 ∧ y.2.val = 0 ∧ G.Adj x.1 y.1 ∧ y.1 ≠ next x.1 ∧ x.1 ≠ next y.1)
  symm := ⟨fun x y h ↦ by
    rcases h with ⟨h1, h2 | h2⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ |
        ⟨h1, h2, h3, h4, h5⟩
    · exact Or.inl ⟨h1.symm, Or.inr h2⟩
    · exact Or.inl ⟨h1.symm, Or.inl h2⟩
    · exact Or.inr (Or.inr (Or.inl ⟨h1, h2.symm, h3, h4⟩))
    · exact Or.inr (Or.inl ⟨h1, h2.symm, h3, h4⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨h2, h1, h3.symm, h5, h4⟩))⟩
  loopless := ⟨fun x hx ↦ by
    rcases hx with ⟨_, h | h⟩ | ⟨_, hne, _, _⟩ | ⟨_, hne, _, _⟩ | ⟨_, _, hadj, _, _⟩
    · omega
    · omega
    · exact hne rfl
    · exact hne rfl
    · exact G.loopless.irrefl x.1 hadj⟩

theorem subdivideCycleGraph_adj_iff {V : Type*} (G : SimpleGraph V) (next : V ≃ V) (s : ℕ)
    (x y : V × Fin s) :
    (subdivideCycleGraph G next s).Adj x y ↔
      (x.1 = y.1 ∧ (x.2.val + 1 = y.2.val ∨ y.2.val + 1 = x.2.val)) ∨
      (y.1 = next x.1 ∧ x.1 ≠ y.1 ∧ x.2.val = s - 1 ∧ y.2.val = 0) ∨
      (x.1 = next y.1 ∧ x.1 ≠ y.1 ∧ y.2.val = s - 1 ∧ x.2.val = 0) ∨
      (x.2.val = 0 ∧ y.2.val = 0 ∧ G.Adj x.1 y.1 ∧ y.1 ≠ next x.1 ∧ x.1 ≠ next y.1) :=
  Iff.rfl

/-- For `s = 1`, subdividing `0` times yields a graph isomorphic to `G`. -/
def subdivideCycleGraphOneIso {V : Type*} (G : SimpleGraph V) (next : V ≃ V)
    (hnext_adj : ∀ u, G.Adj u (next u)) :
    subdivideCycleGraph G next 1 ≃g G where
  toEquiv :=
    { toFun := Prod.fst
      invFun := fun v ↦ (v, ⟨0, Nat.one_pos⟩)
      left_inv := fun ⟨v, j⟩ ↦ Prod.ext rfl (Fin.ext (by dsimp; omega))
      right_inv := fun _ ↦ rfl }
  map_rel_iff' := by
    intro ⟨u, j⟩ ⟨v, k⟩
    have hj : j.val = 0 := by omega
    have hk : k.val = 0 := by omega
    change G.Adj u v ↔ (subdivideCycleGraph G next 1).Adj (u, j) (v, k)
    simp only [subdivideCycleGraph_adj_iff, hj, hk]
    constructor
    · intro hadj
      by_cases h1 : v = next u
      · exact Or.inr (Or.inl ⟨h1, hadj.ne, trivial, trivial⟩)
      · by_cases h2 : u = next v
        · exact Or.inr (Or.inr (Or.inl ⟨h2, hadj.ne, trivial, trivial⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨trivial, trivial, hadj, h1, h2⟩))
    · rintro (⟨_, h | h⟩ | ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩ | ⟨_, _, hadj, _, _⟩)
      · omega
      · omega
      · exact hnext_adj u
      · exact (hnext_adj v).symm
      · exact hadj

/-- Build a walk in `G` from a sequence of adjacent vertices `f 0, f 1, ..., f n`. -/
private def walkOfSeq {V : Type*} {G : SimpleGraph V} :
    ∀ (n : ℕ) (f : ℕ → V), (∀ i < n, G.Adj (f i) (f (i + 1))) → G.Walk (f 0) (f n)
  | 0, _, _ => .nil
  | n + 1, f, hadj =>
    (walkOfSeq n f (fun i hi ↦ hadj i (Nat.lt_succ_of_lt hi))).concat (hadj n (Nat.lt_succ_self n))

private theorem walkOfSeq_length {V : Type*} {G : SimpleGraph V} :
    ∀ (n : ℕ) (f : ℕ → V) (hadj : ∀ i < n, G.Adj (f i) (f (i + 1))),
      (walkOfSeq n f hadj).length = n
  | 0, _, _ => rfl
  | n + 1, f, hadj => by
    simp [walkOfSeq, walkOfSeq_length n f _]

private theorem walkOfSeq_support {V : Type*} {G : SimpleGraph V} :
    ∀ (n : ℕ) (f : ℕ → V) (hadj : ∀ i < n, G.Adj (f i) (f (i + 1))),
      (walkOfSeq n f hadj).support = (List.range (n + 1)).map f
  | 0, f, _ => by simp [walkOfSeq]
  | n + 1, f, hadj => by
    simp [walkOfSeq, walkOfSeq_support n f _, List.range_succ]

/-- Arithmetic and matching-counting core of `lem:girth_subdivide`: given a cyclic sequence of
indices `idx[0] = 0 < idx[1] < ... < idx[g] = L` (`g ≥ 3`) whose consecutive gaps are either
`1` (corresponding to chord edges in a matching) or `s` (subdivided cycle edges), we have
`(s + 1) * g ≤ 2 * L`. -/
private theorem two_mul_length_ge_of_idx_seq {V : Type*} {G : SimpleGraph V} {next : V ≃ V}
    (hmatch : IsEdgeMatching {e ∈ G.edgeSet | ∀ u v, e = s(u, v) → v ≠ next u ∧ u ≠ next v})
    {s L g : ℕ} (hs2 : 2 ≤ s) (hg3 : 3 ≤ g)
    (idx : List ℕ) (hidx_len : idx.length = g + 1)
    (hidx_zero : idx[0]'(by omega) = 0)
    (hidx_last : idx[g]'(by omega) = L)
    (hidx_strict : ∀ {i j : ℕ} (hi : i < idx.length) (hj : j < idx.length),
      i < j → idx[i]'hi < idx[j]'hj)
    (f : ℕ → V) (hf0 : f 0 = f g)
    (hf_adj : ∀ r < g, G.Adj (f r) (f (r + 1)))
    (hf_inj : ∀ {r₁ r₂ : ℕ}, r₁ < g → r₂ < g → f r₁ = f r₂ → r₁ = r₂)
    (hgap : ∀ (r : ℕ) (hr : r < g),
      (idx[r + 1]'(by omega) = idx[r]'(by omega) + 1 ∧
        f (r + 1) ≠ next (f r) ∧ f r ≠ next (f (r + 1))) ∨
      idx[r + 1]'(by omega) = idx[r]'(by omega) + s) :
    (s + 1) * g ≤ 2 * L := by
  classical
  let isChordStep : Fin g → Prop := fun r ↦
    idx[r.val + 1]'(by omega) = idx[r.val]'(by omega) + 1
  let D_steps := Finset.univ.filter isChordStep
  let H_steps := Finset.univ.filter (fun r : Fin g ↦ ¬ isChordStep r)
  have hD_edge : ∀ r ∈ D_steps,
      s(f r.val, f (r.val + 1)) ∈
        {e ∈ G.edgeSet | ∀ u v, e = s(u, v) → v ≠ next u ∧ u ≠ next v} := by
    intro r hr
    have hcr : isChordStep r := (mem_filter.mp hr).2
    have hne_s : idx[r.val + 1]'(by omega) ≠ idx[r.val]'(by omega) + s := by
      dsimp only [isChordStep] at hcr; omega
    have hchord : f (r.val + 1) ≠ next (f r.val) ∧ f r.val ≠ next (f (r.val + 1)) := by
      rcases hgap r.val r.isLt with ⟨_, h1, h2⟩ | heq
      · exact ⟨h1, h2⟩
      · exact (hne_s heq).elim
    refine ⟨hf_adj r.val r.isLt, fun u v heq ↦ ?_⟩
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hchord.1, hchord.2⟩
    · exact ⟨hchord.2, hchord.1⟩
  let shift : Fin g → Fin g := fun r ↦ ⟨(r.val + 1) % g, Nat.mod_lt _ (by omega)⟩
  have hshift_inj : Function.Injective shift := by
    intro r₁ r₂ h
    have hval : (r₁.val + 1) % g = (r₂.val + 1) % g := congrArg Fin.val h
    by_cases h1 : r₁.val + 1 = g <;> by_cases h2 : r₂.val + 1 = g
    · exact Fin.ext (by omega)
    · rw [h1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hval; omega
    · rw [h2, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hval; omega
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval
      exact Fin.ext (by omega)
  have hshift_maps : ∀ r ∈ D_steps, shift r ∈ H_steps := by
    intro r hr
    rw [mem_filter]
    refine ⟨mem_univ _, fun hshift_D ↦ ?_⟩
    have he1 := hD_edge r hr
    have he2 := hD_edge (shift r) (mem_filter.mpr ⟨mem_univ _, hshift_D⟩)
    have hcommon : f (r.val + 1) = f (shift r).val := by
      by_cases hlast : r.val + 1 = g
      · have hs0 : (shift r).val = 0 := by simp [shift, hlast]
        rw [hlast, hs0, hf0]
      · have hs1 : (shift r).val = r.val + 1 := Nat.mod_eq_of_lt (by omega)
        rw [hs1]
    have hedge_eq := hmatch _ he1 _ he2 (f (r.val + 1))
      (Sym2.mem_mk_right _ _) (by rw [hcommon]; exact Sym2.mem_mk_left _ _)
    rw [Sym2.eq_iff] at hedge_eq
    rcases hedge_eq with ⟨heq1, _⟩ | ⟨heq2, _⟩
    · exact G.loopless.irrefl _ (heq1 ▸ hcommon ▸ hf_adj r.val r.isLt)
    · by_cases hlast : r.val + 1 = g
      · have hs0 : (shift r).val = 0 := by simp [shift, hlast]
        rw [hs0] at heq2
        have := hf_inj r.isLt (by omega : 1 < g) heq2
        omega
      · have hs1 : (shift r).val = r.val + 1 := Nat.mod_eq_of_lt (by omega)
        rw [hs1] at heq2
        by_cases hlast2 : r.val + 2 = g
        · rw [show r.val + 1 + 1 = g by omega, ← hf0] at heq2
          have := hf_inj r.isLt (by omega : 0 < g) heq2
          omega
        · have := hf_inj r.isLt (by omega : r.val + 1 + 1 < g) heq2
          omega
  have hD_le_H : D_steps.card ≤ H_steps.card := by
    have hsub : D_steps.image shift ⊆ H_steps := by
      intro y hy
      rcases mem_image.mp hy with ⟨r, hr, rfl⟩
      exact hshift_maps r hr
    calc
      D_steps.card = (D_steps.image shift).card :=
        (Finset.card_image_of_injective D_steps hshift_inj).symm
      _ ≤ H_steps.card := Finset.card_le_card hsub
  have hdisj : Disjoint D_steps H_steps :=
    Finset.disjoint_filter.mpr (fun _ _ h1 h2 ↦ h2 h1)
  have hunion : D_steps ∪ H_steps = Finset.univ := by
    ext r; simp only [D_steps, H_steps, mem_union, mem_filter, mem_univ, true_and]; tauto
  have hsum_card : D_steps.card + H_steps.card = g := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have htele : ∀ (n : ℕ) (hn : n ≤ g),
      ∑ r ∈ Finset.range n,
        (if h : r < g then idx[r + 1]'(by omega) - idx[r]'(by omega) else 0) =
        idx[n]'(by omega) := by
    intro n
    induction n with
    | zero => intro _; simp [hidx_zero]
    | succ m ih =>
      intro hm
      rw [Finset.sum_range_succ, ih (by omega)]
      simp only [show m < g by omega, ↓reduceDIte]
      have hlt := hidx_strict (by omega : m < idx.length) (by omega : m + 1 < idx.length)
        (Nat.lt_succ_self m)
      omega
  have hL_eq_sum : L = ∑ r : Fin g, (idx[r.val + 1]'(by omega) - idx[r.val]'(by omega)) := by
    have h1 := htele g le_rfl
    rw [hidx_last] at h1
    rw [← h1, ← Fin.sum_univ_eq_sum_range (fun r ↦
      if h : r < g then idx[r + 1]'(by omega) - idx[r]'(by omega) else 0)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [r.isLt]
  have hL_eq_counts : L = D_steps.card + s * H_steps.card := by
    rw [hL_eq_sum, ← hunion, Finset.sum_union hdisj]
    have hsumD : ∑ r ∈ D_steps, (idx[r.val + 1]'(by omega) - idx[r.val]'(by omega)) =
        D_steps.card := by
      calc
        ∑ r ∈ D_steps, (idx[r.val + 1]'(by omega) - idx[r.val]'(by omega))
            = ∑ _r ∈ D_steps, 1 := Finset.sum_congr rfl fun r hr ↦ by
              have hcr : idx[r.val + 1]'(by omega) = idx[r.val]'(by omega) + 1 :=
                (mem_filter.mp hr).2
              omega
        _ = D_steps.card := by simp
    have hsumH : ∑ r ∈ H_steps, (idx[r.val + 1]'(by omega) - idx[r.val]'(by omega)) =
        s * H_steps.card := by
      calc
        ∑ r ∈ H_steps, (idx[r.val + 1]'(by omega) - idx[r.val]'(by omega))
            = ∑ _r ∈ H_steps, s := Finset.sum_congr rfl fun r hr ↦ by
              have hncr : ¬ isChordStep r := (mem_filter.mp hr).2
              rcases hgap r.val r.isLt with ⟨h1, _⟩ | hs_eq
              · exact (hncr h1).elim
              · omega
        _ = s * H_steps.card := by simp [mul_comm]
    rw [hsumD, hsumH]
  nlinarith

/-- Core cycle-length lower bound for `lem:girth_subdivide`: every cycle `Q` in
`subdivideCycleGraph G next s` (`s ≥ 1`) satisfies `(s + 1) * G.girth ≤ 2 * Q.length`
when the chords of `G` outside `next` form a matching. -/
theorem two_mul_length_ge_of_subdivideCycleGraph {V : Type*}
    {G : SimpleGraph V} {next : V ≃ V}
    (hnext_adj : ∀ u, G.Adj u (next u))
    (hnext2_ne : ∀ u, next (next u) ≠ u)
    (hmatch : IsEdgeMatching {e ∈ G.edgeSet | ∀ u v, e = s(u, v) → v ≠ next u ∧ u ≠ next v})
    {s : ℕ} (hs : 1 ≤ s) {w₀ : V × Fin s}
    {Q : (subdivideCycleGraph G next s).Walk w₀ w₀} (hQ : Q.IsCycle) :
    (s + 1) * G.girth ≤ 2 * Q.length := by
  classical
  let G' := subdivideCycleGraph G next s
  by_cases hs1 : s = 1
  · subst hs1
    let iso := subdivideCycleGraphOneIso G next hnext_adj
    have hQ' : (Q.map iso.toHom).IsCycle :=
      (SimpleGraph.Walk.isCycle_map_iff_of_injective iso.injective).mpr hQ
    have hle := hQ'.girth_le_length
    rw [SimpleGraph.Walk.length_map] at hle
    omega
  · have hs2 : 2 ≤ s := by omega
    -- Step 1: `Q` must contain at least one original vertex `(v₀, 0)`.
    have hex_orig : ∃ v₀ : V, (v₀, ⟨0, by omega⟩) ∈ Q.support := by
      by_contra hno
      have hpos_all : ∀ i : Fin Q.length, 0 < (Q.getVert i.val).2.val := by
        intro i
        by_contra h0
        have hval0 : (Q.getVert i.val).2 = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
        apply hno
        refine ⟨(Q.getVert i.val).1, ?_⟩
        have hmem := Q.getVert_mem_support i.val
        rwa [← hval0]
      have hne_fin : (Finset.univ : Finset (Fin Q.length)).Nonempty :=
        ⟨⟨0, by have := hQ.three_le_length; omega⟩, mem_univ _⟩
      obtain ⟨imax, _, himax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin Q.length))
        (fun i : Fin Q.length ↦ (Q.getVert i.val).2.val) hne_fin
      have hlen3 : 3 ≤ Q.length := hQ.three_le_length
      let prevIdx : Fin Q.length := ⟨(imax.val + Q.length - 1) % Q.length,
        Nat.mod_lt _ (by omega)⟩
      let nextIdx : Fin Q.length := ⟨(imax.val + 1) % Q.length,
        Nat.mod_lt _ (by omega)⟩
      have hadj_pair : ∀ (j : Fin Q.length),
          G'.Adj (Q.getVert imax.val) (Q.getVert j.val) →
          (Q.getVert j.val).1 = (Q.getVert imax.val).1 ∧
          (Q.getVert j.val).2.val + 1 = (Q.getVert imax.val).2.val := by
        intro j hadj
        have hp1 := hpos_all imax
        have hp2 := hpos_all j
        have hle := himax j (mem_univ j)
        rw [subdivideCycleGraph_adj_iff] at hadj
        rcases hadj with ⟨h1, h2 | h2⟩ | ⟨_, _, _, h0⟩ | ⟨_, _, _, h0⟩ | ⟨h0, _, _, _, _⟩
        · omega
        · exact ⟨h1.symm, h2⟩
        · omega
        · omega
        · omega
      have hadj_next : G'.Adj (Q.getVert imax.val) (Q.getVert nextIdx.val) := by
        have h1 := Q.adj_getVert_succ imax.isLt
        by_cases hlast : imax.val + 1 = Q.length
        · have hnext0 : nextIdx.val = 0 := by simp [nextIdx, hlast]
          rw [hnext0, SimpleGraph.Walk.getVert_zero]
          rwa [hlast, SimpleGraph.Walk.getVert_length] at h1
        · have hnext : nextIdx.val = imax.val + 1 := Nat.mod_eq_of_lt (by omega)
          rwa [hnext]
      have hadj_prev : G'.Adj (Q.getVert imax.val) (Q.getVert prevIdx.val) := by
        by_cases h0 : imax.val = 0
        · have hprev : prevIdx.val = Q.length - 1 := by
            simp only [prevIdx, h0, zero_add]; exact Nat.mod_eq_of_lt (by omega)
          have h1 := Q.adj_getVert_succ (show Q.length - 1 < Q.length by omega)
          rw [show Q.length - 1 + 1 = Q.length by omega, SimpleGraph.Walk.getVert_length] at h1
          rw [h0, SimpleGraph.Walk.getVert_zero, hprev]; exact h1.symm
        · have hprev : prevIdx.val = imax.val - 1 := by
            simp only [prevIdx, show imax.val + Q.length - 1 = Q.length + (imax.val - 1) by omega,
              Nat.add_mod_left]
            exact Nat.mod_eq_of_lt (by omega)
          have h1 := Q.adj_getVert_succ (show imax.val - 1 < Q.length by omega)
          rw [show imax.val - 1 + 1 = imax.val by omega] at h1
          rw [hprev]; exact h1.symm
      have hp := hadj_pair prevIdx hadj_prev
      have hn := hadj_pair nextIdx hadj_next
      have hv_eq : Q.getVert prevIdx.val = Q.getVert nextIdx.val :=
        Prod.ext (hp.1.trans hn.1.symm) (Fin.ext (by omega))
      have hidx_eq : prevIdx = nextIdx :=
        Fin.ext (hQ.getVert_injOn' (Nat.le_sub_one_of_lt prevIdx.isLt)
          (Nat.le_sub_one_of_lt nextIdx.isLt) hv_eq)
      have hval := congrArg Fin.val hidx_eq
      dsimp only [prevIdx, nextIdx] at hval
      by_cases h0 : imax.val = 0
      · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval
        omega
      · by_cases hlast : imax.val + 1 = Q.length
        · rw [show imax.val + Q.length - 1 = Q.length + (imax.val - 1) by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt (by omega), hlast, Nat.mod_self] at hval
          omega
        · rw [show imax.val + Q.length - 1 = Q.length + (imax.val - 1) by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval
          omega
    -- Step 2: Rotate `Q` to start at `(v₀, 0)`.
    obtain ⟨v₀, hv₀_mem⟩ := hex_orig
    let Q₁ : G'.Walk (v₀, ⟨0, by omega⟩) (v₀, ⟨0, by omega⟩) :=
      Q.rotate (v₀, ⟨0, by omega⟩) hv₀_mem
    have hQ₁ : Q₁.IsCycle := (SimpleGraph.Walk.isCycle_rotate hv₀_mem).mpr hQ
    have hQ₁_len : Q₁.length = Q.length :=
      SimpleGraph.Walk.length_rotate Q (v₀, ⟨0, by omega⟩) hv₀_mem
    rw [← hQ₁_len]
    set L := Q₁.length
    have hL3 : 3 ≤ L := hQ₁.three_le_length
    -- Step 3: Analyze the exact macro-step from any index `a < L` with `(Q₁.getVert a).2 = 0`.
    have hstep_from_orig : ∀ (a : ℕ), a < L → (Q₁.getVert a).2.val = 0 →
        let u := (Q₁.getVert a).1
        -- Case 1: Chord step of length 1
        ((Q₁.getVert (a + 1)).2.val = 0 ∧
          G.Adj u (Q₁.getVert (a + 1)).1 ∧
          (Q₁.getVert (a + 1)).1 ≠ next u ∧ u ≠ next (Q₁.getVert (a + 1)).1) ∨
        -- Case 2: Forward subdivided `next`-edge of length `s`
        (a + s ≤ L ∧ (∀ (m : ℕ), 1 ≤ m → (hms : m < s) →
            Q₁.getVert (a + m) = (u, ⟨m, hms⟩)) ∧
          Q₁.getVert (a + s) = (next u, ⟨0, by omega⟩)) ∨
        -- Case 3: Backward subdivided `next`-edge of length `s`
        (a + s ≤ L ∧ (∀ (m : ℕ) (hm1 : 1 ≤ m), m < s →
            Q₁.getVert (a + m) = (next.symm u, ⟨s - m, by omega⟩)) ∧
          Q₁.getVert (a + s) = (next.symm u, ⟨0, by omega⟩)) := by
      intro a ha ha0
      dsimp only
      set u := (Q₁.getVert a).1
      have hQa : Q₁.getVert a = (u, ⟨0, by omega⟩) := Prod.ext rfl (Fin.ext ha0)
      have hadj0 : G'.Adj (u, ⟨0, by omega⟩) (Q₁.getVert (a + 1)) := by
        rw [← hQa]; exact Q₁.adj_getVert_succ ha
      rw [subdivideCycleGraph_adj_iff] at hadj0
      rcases hadj0 with ⟨h1, h2 | h2⟩ | ⟨_, _, hs0, _⟩ | ⟨h1, _, hsm1, _⟩ |
          ⟨_, h0, hadjG, hne1, hne2⟩
      · -- Forward: `Q₁.getVert (a + 1) = (u, 1)`.
        right; left
        have hfwd : ∀ (m : ℕ), 1 ≤ m → (hms : m < s) →
            a + m < L ∧ Q₁.getVert (a + m) = (u, ⟨m, hms⟩) := by
          intro m
          induction m using Nat.strong_induction_on with
          | ind m ih =>
            intro hm1 hms
            by_cases hm1' : m = 1
            · subst hm1'
              have hq1 : Q₁.getVert (a + 1) = (u, ⟨1, hms⟩) :=
                Prod.ext h1.symm (Fin.ext (by dsimp at h2 ⊢; omega))
              refine ⟨?_, hq1⟩
              by_contra hge
              have heqL : a + 1 = L := by omega
              have hL0 : (Q₁.getVert L).2.val = 0 := by simp [L]
              rw [← heqL, hq1] at hL0
              simp at hL0
            · obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
              obtain ⟨har_lt, har_eq⟩ := ih r (by omega) (by omega) (by omega)
              have hadjr : G'.Adj (u, ⟨r, by omega⟩) (Q₁.getVert (a + r + 1)) := by
                rw [← har_eq]; exact Q₁.adj_getVert_succ har_lt
              have hne_prev : Q₁.getVert (a + r - 1) ≠ Q₁.getVert (a + r + 1) :=
                hQ₁.getVert_sub_one_ne_getVert_add_one (by omega)
              have hprev_eq : Q₁.getVert (a + r - 1) = (u, ⟨r - 1, by omega⟩) := by
                by_cases hr1 : r = 1
                · subst hr1; simpa using hQa
                · have hidx : a + r - 1 = a + (r - 1) := by omega
                  rw [hidx]
                  exact (ih (r - 1) (by omega) (by omega) (by omega)).2
              rw [subdivideCycleGraph_adj_iff] at hadjr
              have hqnext : Q₁.getVert (a + (r + 1)) = (u, ⟨r + 1, hms⟩) := by
                rw [show a + (r + 1) = a + r + 1 by omega]
                rcases hadjr with ⟨hx1, hx2 | hx2⟩ | ⟨_, _, hsm, _⟩ | ⟨_, _, _, h0⟩ |
                    ⟨h0, _, _, _, _⟩
                · have hx2' : r + 1 = (Q₁.getVert (a + r + 1)).2.val := hx2
                  exact Prod.ext hx1.symm (Fin.ext (by dsimp; omega))
                · exfalso
                  have hx2' : (Q₁.getVert (a + r + 1)).2.val + 1 = r := hx2
                  apply hne_prev
                  rw [hprev_eq]
                  exact Prod.ext hx1 (Fin.ext (by dsimp; omega))
                · have hsm' : r = s - 1 := hsm; omega
                · dsimp at h0; omega
                · dsimp at h0; omega
              refine ⟨?_, hqnext⟩
              by_contra hge
              have heqL : a + (r + 1) = L := by omega
              have hL0 : (Q₁.getVert L).2.val = 0 := by simp [L]
              rw [← heqL, hqnext] at hL0
              simp at hL0
        obtain ⟨hlast_lt, hlast_eq⟩ := hfwd (s - 1) (by omega) (by omega)
        have hstep_last : Q₁.getVert (a + s) = (next u, ⟨0, by omega⟩) := by
          have hadjl : G'.Adj (u, ⟨s - 1, by omega⟩) (Q₁.getVert (a + (s - 1) + 1)) := by
            rw [← hlast_eq]; exact Q₁.adj_getVert_succ hlast_lt
          have hne_prev : Q₁.getVert (a + (s - 1) - 1) ≠ Q₁.getVert (a + (s - 1) + 1) :=
            hQ₁.getVert_sub_one_ne_getVert_add_one (by omega)
          have hprev_eq : Q₁.getVert (a + (s - 1) - 1) = (u, ⟨s - 2, by omega⟩) := by
            by_cases hs2' : s = 2
            · subst hs2'; simpa using hQa
            · have hidx : a + (s - 1) - 1 = a + (s - 2) := by omega
              rw [hidx]
              exact (hfwd (s - 2) (by omega) (by omega)).2
          rw [show a + s = a + (s - 1) + 1 by omega]
          rw [subdivideCycleGraph_adj_iff] at hadjl
          rcases hadjl with ⟨hx1, hx2 | hx2⟩ | ⟨hx1, _, _, hx0⟩ | ⟨_, _, _, h0⟩ |
              ⟨h0, _, _, _, _⟩
          · have hx2' : s - 1 + 1 = (Q₁.getVert (a + (s - 1) + 1)).2.val := hx2
            have := (Q₁.getVert (a + (s - 1) + 1)).2.isLt; omega
          · exfalso
            have hx2' : (Q₁.getVert (a + (s - 1) + 1)).2.val + 1 = s - 1 := hx2
            apply hne_prev
            rw [hprev_eq]
            exact Prod.ext hx1 (Fin.ext (by dsimp; omega))
          · exact Prod.ext hx1 (Fin.ext hx0)
          · dsimp at h0; omega
          · dsimp at h0; omega
        exact ⟨by omega, fun m hm1 hms ↦ (hfwd m hm1 hms).2, hstep_last⟩
      · dsimp at h2; omega
      · dsimp at hs0; omega
      · -- Backward: `Q₁.getVert (a + 1) = (next.symm u, s - 1)`.
        right; right
        have hu_sym : (Q₁.getVert (a + 1)).1 = next.symm u :=
          (Equiv.eq_symm_apply next).mpr h1.symm
        have hbwd : ∀ (m : ℕ) (hm1 : 1 ≤ m), m < s →
            a + m < L ∧ Q₁.getVert (a + m) = (next.symm u, ⟨s - m, by omega⟩) := by
          intro m
          induction m using Nat.strong_induction_on with
          | ind m ih =>
            intro hm1 hms
            by_cases hm1' : m = 1
            · subst hm1'
              have hq1 : Q₁.getVert (a + 1) = (next.symm u, ⟨s - 1, by omega⟩) :=
                Prod.ext hu_sym (Fin.ext hsm1)
              refine ⟨?_, hq1⟩
              by_contra hge
              have heqL : a + 1 = L := by omega
              have hL0 : (Q₁.getVert L).2.val = 0 := by simp [L]
              rw [← heqL, hq1] at hL0
              simp at hL0; omega
            · obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
              obtain ⟨har_lt, har_eq⟩ := ih r (by omega) (by omega) (by omega)
              have hadjr : G'.Adj (next.symm u, ⟨s - r, by omega⟩) (Q₁.getVert (a + r + 1)) := by
                rw [← har_eq]; exact Q₁.adj_getVert_succ har_lt
              have hne_prev : Q₁.getVert (a + r - 1) ≠ Q₁.getVert (a + r + 1) :=
                hQ₁.getVert_sub_one_ne_getVert_add_one (by omega)
              have hqnext : Q₁.getVert (a + (r + 1)) = (next.symm u, ⟨s - (r + 1), by omega⟩) := by
                rw [show a + (r + 1) = a + r + 1 by omega]
                rw [subdivideCycleGraph_adj_iff] at hadjr
                rcases hadjr with ⟨hx1, hx2 | hx2⟩ | ⟨hx1, _, hsm, hx0⟩ | ⟨_, _, _, h0⟩ |
                    ⟨h0, _, _, _, _⟩
                · exfalso
                  have hx2' : s - r + 1 = (Q₁.getVert (a + r + 1)).2.val := hx2
                  by_cases hr1 : r = 1
                  · subst hr1
                    have := (Q₁.getVert (a + 1 + 1)).2.isLt; omega
                  · apply hne_prev
                    have hidx : a + r - 1 = a + (r - 1) := by omega
                    rw [hidx, (ih (r - 1) (by omega) (by omega) (by omega)).2]
                    exact Prod.ext hx1 (Fin.ext (by dsimp; omega))
                · have hx2' : (Q₁.getVert (a + r + 1)).2.val + 1 = s - r := hx2
                  exact Prod.ext hx1.symm (Fin.ext (by dsimp; omega))
                · exfalso
                  have hsm' : s - r = s - 1 := hsm
                  have hr1 : r = 1 := by omega
                  subst hr1
                  apply hne_prev
                  simp only [add_tsub_cancel_right, hQa]
                  exact (Prod.ext (by simpa using hx1) (Fin.ext hx0)).symm
                · have h0' : s - r = 0 := h0; omega
                · have h0' : s - r = 0 := h0; omega
              refine ⟨?_, hqnext⟩
              by_contra hge
              have heqL : a + (r + 1) = L := by omega
              have hL0 : (Q₁.getVert L).2.val = 0 := by simp [L]
              rw [← heqL, hqnext] at hL0
              simp at hL0; omega
        obtain ⟨hlast_lt, hlast_eq⟩ := hbwd (s - 1) (by omega) (by omega)
        have hstep_last : Q₁.getVert (a + s) = (next.symm u, ⟨0, by omega⟩) := by
          have hadjl : G'.Adj (next.symm u, ⟨s - (s - 1), by omega⟩)
              (Q₁.getVert (a + (s - 1) + 1)) := by
            rw [← hlast_eq]; exact Q₁.adj_getVert_succ hlast_lt
          have hne_prev : Q₁.getVert (a + (s - 1) - 1) ≠ Q₁.getVert (a + (s - 1) + 1) :=
            hQ₁.getVert_sub_one_ne_getVert_add_one (by omega)
          rw [show a + s = a + (s - 1) + 1 by omega]
          rw [subdivideCycleGraph_adj_iff] at hadjl
          rcases hadjl with ⟨hx1, hx2 | hx2⟩ | ⟨hx1, _, hsm, hx0⟩ | ⟨_, _, _, h0⟩ |
              ⟨h0, _, _, _, _⟩
          · exfalso
            have hx2' : s - (s - 1) + 1 = (Q₁.getVert (a + (s - 1) + 1)).2.val := hx2
            by_cases hs2' : s = 2
            · subst hs2'
              have := (Q₁.getVert (a + 1 + 1)).2.isLt; omega
            · apply hne_prev
              have hidx : a + (s - 1) - 1 = a + (s - 2) := by omega
              rw [hidx, (hbwd (s - 2) (by omega) (by omega)).2]
              exact Prod.ext hx1 (Fin.ext (by dsimp; omega))
          · have hx2' : (Q₁.getVert (a + (s - 1) + 1)).2.val + 1 = s - (s - 1) := hx2
            exact Prod.ext hx1.symm (Fin.ext (by dsimp; omega))
          · exfalso
            have hs2' : s = 2 := by dsimp at hsm; omega
            subst hs2'
            apply hne_prev
            simp only [Nat.reduceSub, add_tsub_cancel_right, hQa]
            exact (Prod.ext (by simpa using hx1) (Fin.ext hx0)).symm
          · dsimp at h0; omega
          · dsimp at h0; omega
        exact ⟨by omega, fun m hm1 hms ↦ (hbwd m hm1 hms).2, hstep_last⟩
      · -- Chord step of length 1.
        left
        exact ⟨h0, hadjG, hne1, hne2⟩
    -- Step 4: Collect all indices `idx` in `[0, L]` with `.2.val = 0`.
    let idx : List ℕ := (List.range (L + 1)).filter (fun i ↦ (Q₁.getVert i).2.val = 0)
    have hidx_mem : ∀ i : ℕ, i ∈ idx ↔ i ≤ L ∧ (Q₁.getVert i).2.val = 0 := by
      intro i
      simp [idx]
    have hidx_sorted : idx.Pairwise (· < ·) :=
      (List.pairwise_lt_range).filter _
    have h0_mem : 0 ∈ idx := (hidx_mem 0).mpr ⟨Nat.zero_le L, by simp⟩
    have hL_mem : L ∈ idx := (hidx_mem L).mpr ⟨le_rfl, by simp [L]⟩
    have hidx_len2 : 2 ≤ idx.length := by
      have hnd := hidx_sorted.imp ne_of_lt
      have hsub : ({0, L} : Finset ℕ) ⊆ idx.toFinset := by
        intro x hx
        rw [List.mem_toFinset]
        rcases mem_insert.mp hx with rfl | hx'
        · exact h0_mem
        · rw [mem_singleton.mp hx']; exact hL_mem
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_pair (by omega : 0 ≠ L), List.toFinset_card_of_nodup hnd] at hcard
      exact hcard
    have hidx_strict : ∀ {i j : ℕ} (hi : i < idx.length) (hj : j < idx.length),
        i < j → idx[i]'hi < idx[j]'hj :=
      fun hi hj hij ↦ List.pairwise_iff_getElem.mp hidx_sorted _ _ hi hj hij
    have hidx_zero : idx[0]'(by omega) = 0 := by
      have hle : idx[0]'(by omega) ≤ 0 := by
        rcases List.mem_iff_getElem.mp h0_mem with ⟨j, hj, hjeq⟩
        by_cases hj0 : j = 0
        · subst hj0; omega
        · have := hidx_strict (by omega : 0 < idx.length) hj (by omega)
          omega
      omega
    have hidx_last : idx[idx.length - 1]'(by omega) = L := by
      have hge : L ≤ idx[idx.length - 1]'(by omega) := by
        rcases List.mem_iff_getElem.mp hL_mem with ⟨j, hj, hjeq⟩
        by_cases hjlast : j = idx.length - 1
        · subst hjlast; omega
        · have := hidx_strict hj (by omega : idx.length - 1 < idx.length) (by omega)
          omega
      have hle : idx[idx.length - 1]'(by omega) ≤ L :=
        ((hidx_mem _).mp (List.getElem_mem _)).1
      omega
    -- Step 5: Characterize the transition `idx[r] → idx[r + 1]` for every `r < g`.
    let g := idx.length - 1
    have hg_pos : 1 ≤ g := by omega
    have hgap_spec : ∀ (r : ℕ) (hr : r < g),
        let a := idx[r]'(by omega)
        let b := idx[r + 1]'(by omega)
        let u := (Q₁.getVert a).1
        let v := (Q₁.getVert b).1
        G.Adj u v ∧
        ((b = a + 1 ∧ v ≠ next u ∧ u ≠ next v) ∨
         (b = a + s ∧ (v = next u ∨ u = next v))) := by
      intro r hr
      dsimp only
      set a := idx[r]'(by omega)
      set b := idx[r + 1]'(by omega)
      have ha_mem := (hidx_mem a).mp (List.getElem_mem _)
      have hb_mem := (hidx_mem b).mp (List.getElem_mem _)
      have hab : a < b := hidx_strict (by omega) (by omega) (Nat.lt_succ_self r)
      have ha_lt : a < L := lt_of_lt_of_le hab hb_mem.1
      -- No index strictly between `a` and `b` belongs to `idx`.
      have hno_between : ∀ t, a < t → t < b → (Q₁.getVert t).2.val ≠ 0 := by
        intro t hat htb ht0
        have ht_mem : t ∈ idx := (hidx_mem t).mpr ⟨le_trans (Nat.le_of_lt htb) hb_mem.1, ht0⟩
        rcases List.mem_iff_getElem.mp ht_mem with ⟨j, hj, hjeq⟩
        by_cases hjr : j ≤ r
        · rcases lt_or_eq_of_le hjr with hlt | rfl
          · have := hidx_strict hj (by omega) hlt; omega
          · omega
        · have hjge : r + 1 ≤ j := by omega
          rcases lt_or_eq_of_le hjge with hlt | rfl
          · have := hidx_strict (by omega) hj hlt; omega
          · omega
      -- Helper: if `a + d ≤ L`, `(Q₁.getVert (a + d)).2.val = 0`, and no `1 ≤ m < d` has `.2 = 0`,
      -- then `b = a + d`.
      have hb_eq_of : ∀ d : ℕ, 1 ≤ d → a + d ≤ L → (Q₁.getVert (a + d)).2.val = 0 →
          (∀ m, 1 ≤ m → m < d → (Q₁.getVert (a + m)).2.val ≠ 0) → b = a + d := by
        intro d hd1 hdL hd0 hmid
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hmid (b - a) (by omega) (by omega)
            (by simpa [show a + (b - a) = b by omega] using hb_mem.2)
        · exact hno_between (a + d) (by omega) hgt hd0
      rcases hstep_from_orig a ha_lt ha_mem.2 with
        ⟨h1_0, hadjG, hne1, hne2⟩ | ⟨hasL, hmid, hlast⟩ | ⟨hasL, hmid, hlast⟩
      · have hbe : b = a + 1 := hb_eq_of 1 le_rfl (by omega) h1_0 (fun _ hm1 hm2 ↦ by omega)
        rw [hbe]
        exact ⟨hadjG, Or.inl ⟨rfl, hne1, hne2⟩⟩
      · have hbe : b = a + s := hb_eq_of s (by omega) hasL (by rw [hlast]) (fun m hm1 hms ↦ by
          rw [hmid m hm1 hms]; dsimp; omega)
        rw [hbe, hlast]
        exact ⟨hnext_adj _, Or.inr ⟨rfl, Or.inl rfl⟩⟩
      · have hbe : b = a + s := hb_eq_of s (by omega) hasL (by rw [hlast]) (fun m hm1 hms ↦ by
          rw [hmid m hm1 hms]; dsimp; omega)
        rw [hbe, hlast]
        refine ⟨by simpa using (hnext_adj (next.symm (Q₁.getVert a).1)).symm,
          Or.inr ⟨rfl, Or.inr (by simp)⟩⟩
    -- Step 6: Show `g ≥ 3` and build the contracted cycle `Q*` in `G` of length `g`.
    let f : ℕ → V := fun r ↦
      if hr : r < idx.length then (Q₁.getVert (idx[r]'hr)).1 else v₀
    have hf0 : f 0 = v₀ := by
      simp [f, show 0 < idx.length by omega, hidx_zero]
    have hfg : f g = v₀ := by
      have hL_eq : Q₁.getVert L = (v₀, ⟨0, by omega⟩) := by simp [L]
      simp [f, show g < idx.length by omega, show idx[g]'(by omega) = L from hidx_last, hL_eq]
    have hf_adj : ∀ r < g, G.Adj (f r) (f (r + 1)) := by
      intro r hr
      simp only [f, show r < idx.length by omega, show r + 1 < idx.length by omega, ↓reduceDIte]
      exact (hgap_spec r hr).1
    have hf_inj : ∀ {r₁ r₂ : ℕ}, r₁ < g → r₂ < g → f r₁ = f r₂ → r₁ = r₂ := by
      intro r₁ r₂ hr₁ hr₂ hfeq
      have h1 : idx[r₁]'(by omega) < L := by
        have := hidx_strict (by omega : r₁ < idx.length) (by omega : g < idx.length) hr₁
        rwa [show idx[g]'(by omega) = L from hidx_last] at this
      have h2 : idx[r₂]'(by omega) < L := by
        have := hidx_strict (by omega : r₂ < idx.length) (by omega : g < idx.length) hr₂
        rwa [show idx[g]'(by omega) = L from hidx_last] at this
      have h0_1 := ((hidx_mem _).mp (List.getElem_mem (by omega : r₁ < idx.length))).2
      have h0_2 := ((hidx_mem _).mp (List.getElem_mem (by omega : r₂ < idx.length))).2
      have hv_eq : Q₁.getVert (idx[r₁]'(by omega)) = Q₁.getVert (idx[r₂]'(by omega)) := by
        simp only [f, show r₁ < idx.length by omega, show r₂ < idx.length by omega,
          ↓reduceDIte] at hfeq
        exact Prod.ext hfeq (Fin.ext (h0_1.trans h0_2.symm))
      have hidx_eq : idx[r₁]'(by omega) = idx[r₂]'(by omega) :=
        hQ₁.getVert_injOn' (Nat.le_sub_one_of_lt h1) (Nat.le_sub_one_of_lt h2) hv_eq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := hidx_strict (by omega : r₁ < idx.length) (by omega : r₂ < idx.length) hlt; omega
      · have := hidx_strict (by omega : r₂ < idx.length) (by omega : r₁ < idx.length) hgt; omega
    have hg3 : 3 ≤ g := by
      by_contra hg_lt
      have hg12 : g = 1 ∨ g = 2 := by omega
      rcases hg12 with hg1 | hg2
      · have h01 := hf_adj 0 (by omega)
        rw [hf0, zero_add, show (1 : ℕ) = g by omega, hfg] at h01
        exact G.loopless.irrefl v₀ h01
      · -- `g = 2`: `f 0 → f 1 → f 0` gives a contradiction!
        have hsp0 := hgap_spec 0 (by omega)
        have hsp1 := hgap_spec 1 (by omega)
        dsimp only [Nat.zero_add, Nat.reduceAdd] at hsp0 hsp1
        have ha0 : idx[0]'(by omega) = 0 := hidx_zero
        have ha2 : idx[2]'(by omega) = L := by
          have : idx.length - 1 = 2 := hg2
          simpa [this] using hidx_last
        have hq0 : (Q₁.getVert (idx[0]'(by omega))).1 = v₀ := by simp [ha0]
        have hq2 : (Q₁.getVert (idx[2]'(by omega))).1 = v₀ := by simp [ha2, L]
        rcases hsp0.2 with ⟨hb1, hne1, hne2⟩ | ⟨hb1, hor0⟩ <;>
            rcases hsp1.2 with ⟨hb2, hne1', hne2'⟩ | ⟨hb2, hor1⟩
        · omega
        · rw [hq0] at hne1 hne2; rw [hq2] at hor1
          rcases hor1 with h | h
          · exact hne2 h
          · exact hne1 h
        · rw [hq0] at hor0; rw [hq2] at hne1' hne2'
          rcases hor0 with h | h
          · exact hne2' h
          · exact hne1' h
        · -- Both steps are subdivided `next`-edges of length `s`, so `L = 2s`.
          have hL2s : L = 2 * s := by omega
          have hidx1_eq : idx[1]'(by omega) = s := by omega
          have h0_lt : 0 < L := by omega
          have h0_0 : (Q₁.getVert 0).2.val = 0 := by simp
          rcases hstep_from_orig 0 h0_lt h0_0 with
            ⟨h1_0, _, _, _⟩ | ⟨_, hmid0, hlast0⟩ | ⟨_, hmid0, hlast0⟩
          · -- Contradicts `idx[1] = s ≥ 2` since `1 ∈ idx`.
            have h1in : 1 ∈ idx := (hidx_mem 1).mpr ⟨by omega, h1_0⟩
            rcases List.mem_iff_getElem.mp h1in with ⟨j, hj, hjeq⟩
            have : j = 1 := by
              by_cases hj0 : j = 0
              · subst hj0; omega
              · by_cases hj1 : j = 1
                · exact hj1
                · have := hidx_strict (by omega : 1 < idx.length) hj (by omega); omega
            subst this; omega
          · -- Step 0 is forward: `Q₁.getVert 1 = (v₀, 1)`, `Q₁.getVert s = (next v₀, 0)`.
            have hqv1 : Q₁.getVert 1 = (v₀, ⟨1, by omega⟩) := by
              simpa using hmid0 1 le_rfl hs2
            have hqvs : Q₁.getVert s = (next v₀, ⟨0, by omega⟩) := by
              simpa using hlast0
            rcases hstep_from_orig s (by omega) (by rw [hqvs]) with
              ⟨h1_0, _, _, _⟩ | ⟨_, _, hlast1⟩ | ⟨_, hmid1, _⟩
            · have hs1in : s + 1 ∈ idx := (hidx_mem (s + 1)).mpr ⟨by omega, h1_0⟩
              rcases List.mem_iff_getElem.mp hs1in with ⟨j, hj, hjeq⟩
              have hj2 : j = 2 := by
                by_cases hle1 : j ≤ 1
                · rcases lt_or_eq_of_le hle1 with hlt | rfl
                  · have : j = 0 := by omega
                    subst this; omega
                  · omega
                · omega
              subst hj2; omega
            · -- Forward again: `Q₁.getVert (s + s) = (next (next v₀), 0)`, contradicting `= v₀`!
              have hq2s : Q₁.getVert (s + s) = (next (next v₀), ⟨0, by omega⟩) := by
                simpa [hqvs] using hlast1
              have h2sL : s + s = L := by omega
              rw [h2sL] at hq2s
              have hL_eq : Q₁.getVert L = (v₀, ⟨0, by omega⟩) := by simp [L]
              exact hnext2_ne v₀ (congrArg Prod.fst (hq2s.symm.trans hL_eq))
            · -- Backward: `Q₁.getVert (s + (s - 1)) = (v₀, 1) = Q₁.getVert 1`!
              have hqback : Q₁.getVert (s + (s - 1)) = (v₀, ⟨1, by omega⟩) := by
                have := hmid1 (s - 1) (by omega) (by omega)
                rw [hqvs] at this
                simpa [show s - (s - 1) = 1 by omega] using this
              have hinj1 := hQ₁.getVert_injOn' (by omega : 1 ≤ L - 1)
                (by omega : s + (s - 1) ≤ L - 1) (hqv1.trans hqback.symm)
              omega
          · -- Step 0 is backward: `getVert 1 = (next.symm v₀, s - 1)`.
            have hqv1 : Q₁.getVert 1 = (next.symm v₀, ⟨s - 1, by omega⟩) := by
              simpa using hmid0 1 le_rfl hs2
            have hqvs : Q₁.getVert s = (next.symm v₀, ⟨0, by omega⟩) := by
              simpa using hlast0
            rcases hstep_from_orig s (by omega) (by rw [hqvs]) with
              ⟨h1_0, _, _, _⟩ | ⟨_, hmid1, _⟩ | ⟨_, _, hlast1⟩
            · have hs1in : s + 1 ∈ idx := (hidx_mem (s + 1)).mpr ⟨by omega, h1_0⟩
              rcases List.mem_iff_getElem.mp hs1in with ⟨j, hj, hjeq⟩
              have hj2 : j = 2 := by
                by_cases hle1 : j ≤ 1
                · rcases lt_or_eq_of_le hle1 with hlt | rfl
                  · have : j = 0 := by omega
                    subst this; omega
                  · omega
                · omega
              subst hj2; omega
            · -- Forward: `Q₁.getVert (s + (s - 1)) = (next.symm v₀, s - 1) = Q₁.getVert 1`!
              have hqfwd : Q₁.getVert (s + (s - 1)) = (next.symm v₀, ⟨s - 1, by omega⟩) := by
                have := hmid1 (s - 1) (by omega) (by omega)
                rw [hqvs] at this
                exact this
              have hinj1 := hQ₁.getVert_injOn' (by omega : 1 ≤ L - 1)
                (by omega : s + (s - 1) ≤ L - 1) (hqv1.trans hqfwd.symm)
              omega
            · -- Backward again: `next.symm (next.symm v₀) = v₀`, contradicting `hnext2_ne`!
              have hq2s : Q₁.getVert (s + s) = (next.symm (next.symm v₀), ⟨0, by omega⟩) := by
                simpa [hqvs] using hlast1
              have h2sL : s + s = L := by omega
              rw [h2sL] at hq2s
              have hL_eq : Q₁.getVert L = (v₀, ⟨0, by omega⟩) := by simp [L]
              have hsym2 : next.symm (next.symm v₀) = v₀ :=
                congrArg Prod.fst (hq2s.symm.trans hL_eq)
              have hne := hnext2_ne (next.symm (next.symm v₀))
              rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hne
              exact hne hsym2.symm
    -- Construct the cycle `Qstar : G.Walk v₀ v₀` of length `g`.
    let Qstar : G.Walk v₀ v₀ := (walkOfSeq g f hf_adj).copy hf0 hfg
    have hQstar_len : Qstar.length = g := by
      simp [Qstar, walkOfSeq_length]
    have hQstar_cyc : Qstar.IsCycle := by
      rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
      refine ⟨?_, by rw [hQstar_len]; exact hg3⟩
      rw [SimpleGraph.Walk.isPath_def]
      have hsup : Qstar.support = (List.range (g + 1)).map f := by
        simp [Qstar, walkOfSeq_support]
      have htail_sup : Qstar.tail.support = ((List.range g).map (fun i ↦ f (i + 1))) := by
        have hnot_nil : ¬ Qstar.Nil := by
          cases hQ : Qstar
          · rw [hQ] at hQstar_len; simp at hQstar_len; omega
          · simp
        rw [SimpleGraph.Walk.support_tail_of_not_nil _ hnot_nil, hsup,
          List.range_succ_eq_map, List.map_cons, List.tail_cons, List.map_map]
        rfl
      rw [htail_sup, List.nodup_map_iff_inj_on List.nodup_range]
      intro i hi j hj hij
      rw [List.mem_range] at hi hj
      by_cases hi' : i + 1 = g <;> by_cases hj' : j + 1 = g
      · omega
      · exfalso
        rw [hi', hfg, ← hf0] at hij
        have := hf_inj (by omega) (by omega) hij
        omega
      · exfalso
        rw [hj', hfg, ← hf0] at hij
        have := hf_inj (by omega) (by omega) hij
        omega
      · have := hf_inj (by omega) (by omega) hij
        omega
    have hgirth_le : G.girth ≤ g := by
      simpa [hQstar_len] using hQstar_cyc.girth_le_length
    have hgap' : ∀ (r : ℕ) (hr : r < g),
        (idx[r + 1]'(by omega) = idx[r]'(by omega) + 1 ∧
          f (r + 1) ≠ next (f r) ∧ f r ≠ next (f (r + 1))) ∨
        idx[r + 1]'(by omega) = idx[r]'(by omega) + s := by
      intro r hr
      have hsp := (hgap_spec r hr).2
      have hfr : f r = (Q₁.getVert (idx[r]'(by omega))).1 := by
        simp [f, show r < idx.length by omega]
      have hfr1 : f (r + 1) = (Q₁.getVert (idx[r + 1]'(by omega))).1 := by
        simp [f, show r + 1 < idx.length by omega]
      rcases hsp with ⟨h1, h2, h3⟩ | ⟨hs_eq, _⟩
      · left; rw [hfr, hfr1]; exact ⟨h1, h2, h3⟩
      · right; exact hs_eq
    have hlen_ge := two_mul_length_ge_of_idx_seq hmatch hs2 hg3 idx (by omega) hidx_zero
      (by simpa [g] using hidx_last) hidx_strict f (hf0.trans hfg.symm) hf_adj hf_inj hgap'
    exact le_trans (Nat.mul_le_mul_left (s + 1) hgirth_le) hlen_ge

/-- If `G` contains a cycle (e.g. a Hamiltonian cycle) and `s ≥ 1`, then
`subdivideCycleGraph G next s` is not acyclic. -/
theorem not_isAcyclic_subdivideCycleGraph {V : Type*} [Finite V]
    {G : SimpleGraph V} {next : V ≃ V}
    (hnext_ne : ∀ u, next u ≠ u) (hnext2_ne : ∀ u, next (next u) ≠ u)
    {s : ℕ} (hs : 1 ≤ s) [Nonempty V] :
    ¬ (subdivideCycleGraph G next s).IsAcyclic := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let G' := subdivideCycleGraph G next s
  -- Every vertex in `G'` has degree at least `2`, so `2 * |V'| ≤ 2 * |E'|`, hence `|V'| ≤ |E'|`.
  have hdeg2 : ∀ x : V × Fin s, 2 ≤ G'.degree x := by
    intro ⟨u, j⟩
    by_cases hs1 : s = 1
    · subst hs1
      have hj0 : j = ⟨0, Nat.one_pos⟩ := Fin.ext (by omega)
      subst hj0
      have h1 : (next u, ⟨0, Nat.one_pos⟩) ∈ G'.neighborFinset (u, ⟨0, Nat.one_pos⟩) := by
        rw [SimpleGraph.mem_neighborFinset, subdivideCycleGraph_adj_iff]
        exact Or.inr (Or.inl ⟨rfl, (hnext_ne u).symm, rfl, rfl⟩)
      have h2 : (next.symm u, ⟨0, Nat.one_pos⟩) ∈ G'.neighborFinset (u, ⟨0, Nat.one_pos⟩) := by
        rw [SimpleGraph.mem_neighborFinset, subdivideCycleGraph_adj_iff]
        refine Or.inr (Or.inr (Or.inl ⟨by simp, ?_, rfl, rfl⟩))
        intro heq
        exact hnext_ne (next.symm u) (by rw [Equiv.apply_symm_apply]; exact heq)
      have hne : (next u, (⟨0, Nat.one_pos⟩ : Fin 1)) ≠ (next.symm u, ⟨0, Nat.one_pos⟩) := by
        intro h
        have h1' : next u = next.symm u := congrArg Prod.fst h
        exact hnext2_ne (next.symm u) (by rw [Equiv.apply_symm_apply, h1'])
      have hsub : ({(next u, ⟨0, Nat.one_pos⟩), (next.symm u, ⟨0, Nat.one_pos⟩)} :
          Finset (V × Fin 1)) ⊆ G'.neighborFinset (u, ⟨0, Nat.one_pos⟩) := by
        intro z hz
        rcases mem_insert.mp hz with rfl | hz'
        · exact h1
        · rw [mem_singleton.mp hz']; exact h2
      have hcard := Finset.card_le_card hsub
      rwa [Finset.card_pair hne] at hcard
    · have hs2 : 2 ≤ s := by omega
      by_cases hj0 : j.val = 0
      · have h1 : (u, ⟨1, by omega⟩) ∈ G'.neighborFinset (u, j) := by
          rw [SimpleGraph.mem_neighborFinset, subdivideCycleGraph_adj_iff]
          exact Or.inl ⟨rfl, Or.inl (by dsimp; omega)⟩
        have h2 : (next.symm u, ⟨s - 1, by omega⟩) ∈ G'.neighborFinset (u, j) := by
          rw [SimpleGraph.mem_neighborFinset, subdivideCycleGraph_adj_iff]
          refine Or.inr (Or.inr (Or.inl ⟨by simp, ?_, rfl, hj0⟩))
          intro heq
          exact hnext_ne (next.symm u) (by rw [Equiv.apply_symm_apply]; exact heq)
        have hne : (u, (⟨1, by omega⟩ : Fin s)) ≠ (next.symm u, ⟨s - 1, by omega⟩) := by
          intro h
          have hu : u = next.symm u := congrArg Prod.fst h
          exact hnext_ne (next.symm u) (by rw [Equiv.apply_symm_apply]; exact hu)
        have hsub : ({(u, ⟨1, by omega⟩), (next.symm u, ⟨s - 1, by omega⟩)} :
            Finset (V × Fin s)) ⊆ G'.neighborFinset (u, j) := by
          intro z hz
          rcases mem_insert.mp hz with rfl | hz'
          · exact h1
          · rw [mem_singleton.mp hz']; exact h2
        have hcard := Finset.card_le_card hsub
        rwa [Finset.card_pair hne] at hcard
      · by_cases hjl : j.val = s - 1
        · have h1 : (u, ⟨j.val - 1, by omega⟩) ∈ G'.neighborFinset (u, j) := by
            rw [SimpleGraph.mem_neighborFinset, subdivideCycleGraph_adj_iff]
            exact Or.inl ⟨rfl, Or.inr (by dsimp; omega)⟩
          have h2 : (next u, ⟨0, by omega⟩) ∈ G'.neighborFinset (u, j) := by
            rw [SimpleGraph.mem_neighborFinset, subdivideCycleGraph_adj_iff]
            exact Or.inr (Or.inl ⟨rfl, (hnext_ne u).symm, hjl, rfl⟩)
          have hne : (u, (⟨j.val - 1, by omega⟩ : Fin s)) ≠ (next u, ⟨0, by omega⟩) :=
            fun h ↦ hnext_ne u (congrArg Prod.fst h).symm
          have hsub : ({(u, ⟨j.val - 1, by omega⟩), (next u, ⟨0, by omega⟩)} :
              Finset (V × Fin s)) ⊆ G'.neighborFinset (u, j) := by
            intro z hz
            rcases mem_insert.mp hz with rfl | hz'
            · exact h1
            · rw [mem_singleton.mp hz']; exact h2
          have hcard := Finset.card_le_card hsub
          rwa [Finset.card_pair hne] at hcard
        · have h1 : (u, ⟨j.val - 1, by omega⟩) ∈ G'.neighborFinset (u, j) := by
            rw [SimpleGraph.mem_neighborFinset, subdivideCycleGraph_adj_iff]
            exact Or.inl ⟨rfl, Or.inr (by dsimp; omega)⟩
          have h2 : (u, ⟨j.val + 1, by omega⟩) ∈ G'.neighborFinset (u, j) := by
            rw [SimpleGraph.mem_neighborFinset, subdivideCycleGraph_adj_iff]
            exact Or.inl ⟨rfl, Or.inl rfl⟩
          have hne : (u, (⟨j.val - 1, by omega⟩ : Fin s)) ≠ (u, ⟨j.val + 1, by omega⟩) := by
            intro h
            have := congrArg (fun p : V × Fin s ↦ p.2.val) h
            dsimp at this; omega
          have hsub : ({(u, ⟨j.val - 1, by omega⟩), (u, ⟨j.val + 1, by omega⟩)} :
              Finset (V × Fin s)) ⊆ G'.neighborFinset (u, j) := by
            intro z hz
            rcases mem_insert.mp hz with rfl | hz'
            · exact h1
            · rw [mem_singleton.mp hz']; exact h2
          have hcard := Finset.card_le_card hsub
          rwa [Finset.card_pair hne] at hcard
  have : Nonempty (V × Fin s) := ⟨⟨Classical.arbitrary V, ⟨0, by omega⟩⟩⟩
  have hsum : 2 * Fintype.card (V × Fin s) ≤ 2 * G'.edgeFinset.card := by
    rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
    calc
      2 * Fintype.card (V × Fin s) = ∑ _x : V × Fin s, 2 := by simp [mul_comm]
      _ ≤ ∑ x : V × Fin s, G'.degree x := Finset.sum_le_sum fun x _ ↦ hdeg2 x
  have hle_ncard : Nat.card (V × Fin s) ≤ G'.edgeSet.ncard := by
    rw [Nat.card_eq_fintype_card, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
    omega
  obtain ⟨v, c, hc⟩ := SimpleGraph.exists_isCycle_of_card_le hle_ncard
  exact fun hacyc ↦ hacyc c hc

/-- Girth lower bound for `subdivideCycleGraph G next s` in `ℕ`
(`2 * girth(G') ≥ (s + 1) * girth(G)`). -/
theorem two_mul_girth_subdivideCycleGraph_ge {V : Type*} [Finite V] [Nonempty V]
    {G : SimpleGraph V} {next : V ≃ V}
    (hnext_adj : ∀ u, G.Adj u (next u))
    (hnext_ne : ∀ u, next u ≠ u)
    (hnext2_ne : ∀ u, next (next u) ≠ u)
    (hmatch : IsEdgeMatching {e ∈ G.edgeSet | ∀ u v, e = s(u, v) → v ≠ next u ∧ u ≠ next v})
    {s : ℕ} (hs : 1 ≤ s) :
    (s + 1) * G.girth ≤ 2 * (subdivideCycleGraph G next s).girth := by
  have hnot : ¬ (subdivideCycleGraph G next s).IsAcyclic :=
    not_isAcyclic_subdivideCycleGraph hnext_ne hnext2_ne hs
  obtain ⟨w₀, Q, hQ, hQlen⟩ := SimpleGraph.exists_girth_eq_length.mpr hnot
  rw [hQlen]
  exact two_mul_length_ge_of_subdivideCycleGraph hnext_adj hnext2_ne hmatch hs hQ

/-- **Lemma (`lem:girth_subdivide`)**: Let `G` have a Hamiltonian cycle `H` such that its
chords `D = E(G) \ E(H)` form a matching. For any integer `s ≥ 1`, let `G'` be obtained from `G`
by subdividing each edge of `H` exactly `s - 1` times. Then
`girth(G') ≥ ((s + 1) / 2) * girth(G)`. -/
theorem lem_girth_subdivide {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {a : V} {H : G.Walk a a}
    (hH : H.IsHamiltonianCycle)
    (hmatch : IsEdgeMatching (chordFinset G H : Set (Sym2 V)))
    (s : ℕ) (hs : 1 ≤ s) :
    ((s + 1 : ℝ) / 2) * (G.girth : ℝ) ≤
      ((subdivideCycleGraph G (cycleNext H hH) s).girth : ℝ) := by
  have hne : Nonempty V := ⟨a⟩
  obtain ⟨hadj, hne1, hne2, hedges⟩ := cycleNext_spec H hH
  have hmatch' : IsEdgeMatching
      {e ∈ G.edgeSet | ∀ u v, e = s(u, v) → v ≠ cycleNext H hH u ∧ u ≠ cycleNext H hH v} := by
    intro e₁ he₁ e₂ he₂ v hv₁ hv₂
    have hmem : ∀ e, e ∈ {e ∈ G.edgeSet |
        ∀ u w, e = s(u, w) → w ≠ cycleNext H hH u ∧ u ≠ cycleNext H hH w} →
        e ∈ (chordFinset G H : Set (Sym2 V)) := by
      intro e he
      rw [Finset.mem_coe, mem_chordFinset]
      refine ⟨he.1, ?_⟩
      induction e using Sym2.ind with
      | _ u w =>
        intro hHmem
        rcases (hedges u w).mp hHmem with h1 | h2
        · exact (he.2 u w rfl).1 h1
        · exact (he.2 u w rfl).2 h2
    exact hmatch e₁ (hmem e₁ he₁) e₂ (hmem e₂ he₂) v hv₁ hv₂
  have hnat := two_mul_girth_subdivideCycleGraph_ge hadj hne1 hne2 hmatch' hs
  have hreal : ((s + 1 : ℝ) * (G.girth : ℝ)) ≤
      2 * ((subdivideCycleGraph G (cycleNext H hH) s).girth : ℝ) := by
    exact_mod_cast hnat
  linarith

end Papers.arxiv_2608_22524
