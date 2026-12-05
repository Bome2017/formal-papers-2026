module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weichan Liu, Bjarne Schülke, Xin Zhang,
   "Bootstrap percolation of extension hypergraphs", arXiv:2604.04607 (v1),
   https://arxiv.org/abs/2604.04607v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.Uniform
public import Mathlib.Combinatorics.SimpleGraph.Copy

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max

/-!
# Bootstrap Percolation of Extension Hypergraphs: Core Definitions

Foundational definitions for the `F`-bootstrap percolation process of `k`-extensions `F^{(k)}(G)`,
unlabelled copy counts `c(F, H)`, running times `τ_F(H)` and `M_F(n)`, isomorphism invariance
under ambient vertex bijections, and greedy disjoint selection helpers.

## Main declarations

* `Papers.arxiv_2604_04607.ExtVertex`, `extEdge`, `kExtension`: the `k`-extension
  `F^{(k)}(G)` of a finite simple graph `G` (for `2 ≤ k`).
* `Papers.arxiv_2604_04607.Subhypergraph`, `copyCount`, `insertEdge`,
  `copyCount_insertEdge_gt_iff`: explicit subhypergraphs `(verts, edges)` and unlabelled copy
  count `c(F, H)` with its single-edge completion characterization.
* `Papers.arxiv_2604_04607.bootstrapStep`, `bootstrapProcess`, `bootstrapProcess_stabilizes`,
  `runningTime`, `maxRunningTime`: the `F`-bootstrap percolation process `(H_i)_{i ≥ 0}`,
  stabilization time `τ_F(H)`, and maximum running time `M_F(n)`.
* `Papers.arxiv_2604_04607.copyCount_mapEquiv`, `bootstrapProcess_mapEquiv`,
  `runningTime_mapEquiv`, `runningTime_le_maxRunningTime`: invariance under vertex relabelling.

## Source correspondence

- `main.tex` (`arXiv:2604.04607v1`):
  - Section 1 (`F^{(k)}(G)`, `c(F, H)`, `(H_i)_{i ≥ 0}`, `τ_F(H)`, `M_F(n)`): `ExtVertex`,
    `extEdge`, `kExtension`, `copyCount`, `bootstrapStep`, `bootstrapProcess`, `runningTime`,
    `maxRunningTime`.

## Formalization Notes

None.
-/

@[expose] public section

open TauCeti Finset

namespace Papers.arxiv_2604_04607

/-! ### Helper lemmas for greedy disjoint finset and matching selection -/

section DisjointHelpers

variable {V α : Type*}

/-- From any ambient finset `A` of cardinality at least `∑ i ∈ I, sz i`, we can choose pairwise
disjoint subsets `f i ⊆ A` of sizes `sz i`. -/
theorem exists_pairwiseDisjoint_finsets (A : Finset V) (I : Finset α)
    (sz : α → ℕ) (hsz : ∑ i ∈ I, sz i ≤ #A) :
    ∃ f : α → Finset V,
      (∀ i ∈ I, f i ⊆ A ∧ #(f i) = sz i) ∧ (I : Set α).PairwiseDisjoint f := by
  classical
  induction I using Finset.induction generalizing A with
  | empty => exact ⟨fun _ ↦ ∅, fun _ hi ↦ (Finset.notMem_empty _ hi).elim, by simp⟩
  | insert b s hb ih =>
    rw [Finset.sum_insert hb] at hsz
    obtain ⟨Sb, hSb_sub, hSb_card⟩ :=
      Finset.exists_subset_card_eq (le_trans (Nat.le_add_right _ _) hsz)
    have hrem : ∑ i ∈ s, sz i ≤ #(A \ Sb) := by
      rw [Finset.card_sdiff_of_subset hSb_sub, hSb_card]; omega
    obtain ⟨g, hg_mem, hg_disj⟩ := ih (A \ Sb) hrem
    refine ⟨fun i ↦ if i = b then Sb else g i, fun i hi ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
    · rcases Finset.mem_insert.mp hi with rfl | his
      · simp [hSb_sub, hSb_card]
      · have hne : i ≠ b := fun h ↦ hb (h ▸ his)
        simp only [hne, ↓reduceIte]
        exact ⟨(hg_mem i his).1.trans Finset.sdiff_subset, (hg_mem i his).2⟩
    · rw [Function.onFun]
      rcases Finset.mem_insert.mp hx with rfl | hxs <;>
        rcases Finset.mem_insert.mp hy with rfl | hys
      · exact (hxy rfl).elim
      · simp only [show y ≠ x from fun h ↦ hb (h ▸ hys), ↓reduceIte]
        exact (Finset.sdiff_disjoint.mono_left (hg_mem y hys).1).symm
      · simp only [show x ≠ y from fun h ↦ hb (h ▸ hxs), ↓reduceIte]
        exact Finset.sdiff_disjoint.mono_left (hg_mem x hxs).1
      · simp only [show x ≠ b from fun h ↦ hb (h ▸ hxs),
          show y ≠ b from fun h ↦ hb (h ▸ hys), ↓reduceIte]
        exact hg_disj hxs hys hxy

/-- Given a family of pairwise disjoint nonempty finsets `M` (a matching) and a forbidden
finset `B`, if `#B < #M` then at least one member of `M` is disjoint from `B`. -/
theorem exists_mem_disjoint_of_card_gt (M : Finset (Finset V))
    (hM : (M : Set (Finset V)).PairwiseDisjoint id)
    (hne : ∀ u ∈ M, u.Nonempty) (B : Finset V) (hcard : #B < #M) :
    ∃ u ∈ M, Disjoint u B := by
  classical
  have ⟨v₀⟩ : Nonempty V := by
    obtain ⟨u, huM⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt hcard)
    exact ⟨(hne u huM).choose⟩
  by_contra hnone; push Not at hnone
  have hinter : ∀ u : Finset V, ∃ v : V, u ∈ M → v ∈ u ∧ v ∈ B := fun u ↦ by
    by_cases hu : u ∈ M
    · obtain ⟨v, hv⟩ := Finset.not_disjoint_iff_nonempty_inter.mp (hnone u hu)
      exact ⟨v, fun _ ↦ Finset.mem_inter.mp hv⟩
    · exact ⟨v₀, fun h ↦ (hu h).elim⟩
  let f : Finset V → V := fun u ↦ (hinter u).choose
  have hf_mem : ∀ u ∈ M, f u ∈ u ∧ f u ∈ B := fun u hu ↦ (hinter u).choose_spec hu
  have hf_inj : Set.InjOn f M := fun u hu v hv heq ↦ by
    by_contra huv
    exact Finset.disjoint_left.mp (hM hu hv huv) (hf_mem u hu).1 (heq ▸ (hf_mem v hv).1)
  have hle : #M ≤ #B := Finset.card_le_card_of_injOn f (fun u hu ↦ (hf_mem u hu).2) hf_inj
  omega

/-- From matchings `M i` of size strictly exceeding `#B + #I * r` (where every set in `M i` has
cardinality at most `r` and is nonempty), we can greedily select pairwise disjoint sets `f i ∈ M i`
all disjoint from `B`. -/
theorem exists_pairwiseDisjoint_from_matchings (B : Finset V) (I : Finset α)
    (r : ℕ) (M : α → Finset (Finset V))
    (hM_disj : ∀ i ∈ I, (M i : Set (Finset V)).PairwiseDisjoint id)
    (hM_card : ∀ i ∈ I, ∀ u ∈ M i, u.Nonempty ∧ #u ≤ r)
    (hM_size : ∀ i ∈ I, #B + #I * r < #(M i)) :
    ∃ f : α → Finset V,
      (∀ i ∈ I, f i ∈ M i ∧ Disjoint (f i) B) ∧ (I : Set α).PairwiseDisjoint f := by
  classical
  induction I using Finset.induction generalizing B with
  | empty => exact ⟨fun _ ↦ ∅, fun _ hi ↦ (Finset.notMem_empty _ hi).elim, by simp⟩
  | insert b s hb ih =>
    have hb_self := Finset.mem_insert_self b s
    obtain ⟨ub, hub_mem, hub_disj⟩ := exists_mem_disjoint_of_card_gt (M b)
      (hM_disj b hb_self) (fun u hu ↦ (hM_card b hb_self u hu).1) B
      (by have := hM_size b hb_self; omega)
    have hrem : ∀ i ∈ s, #(B ∪ ub) + #s * r < #(M i) := fun i his ↦ by
      have hi := hM_size i (Finset.mem_insert_of_mem his)
      have hbu : #(B ∪ ub) ≤ #B + r :=
        (Finset.card_union_le B ub).trans (Nat.add_le_add_left (hM_card b hb_self ub hub_mem).2 _)
      rw [Finset.card_insert_of_notMem hb, Nat.add_mul, Nat.one_mul] at hi
      omega
    obtain ⟨g, hg_mem, hg_disj⟩ := ih (B ∪ ub)
      (fun i his ↦ hM_disj i (Finset.mem_insert_of_mem his))
      (fun i his u hu ↦ hM_card i (Finset.mem_insert_of_mem his) u hu) hrem
    refine ⟨fun i ↦ if i = b then ub else g i, fun i hi ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
    · rcases Finset.mem_insert.mp hi with rfl | his
      · simp [hub_mem, hub_disj]
      · simp only [show i ≠ b from fun h ↦ hb (h ▸ his), ↓reduceIte]
        exact ⟨(hg_mem i his).1, (Finset.disjoint_union_right.mp (hg_mem i his).2).1⟩
    · rw [Function.onFun]
      rcases Finset.mem_insert.mp hx with rfl | hxs <;>
        rcases Finset.mem_insert.mp hy with rfl | hys
      · exact (hxy rfl).elim
      · simp only [show y ≠ x from fun h ↦ hb (h ▸ hys), ↓reduceIte]
        exact (Finset.disjoint_union_right.mp (hg_mem y hys).2).2.symm
      · simp only [show x ≠ y from fun h ↦ hb (h ▸ hxs), ↓reduceIte]
        exact (Finset.disjoint_union_right.mp (hg_mem x hxs).2).2
      · simp only [show x ≠ b from fun h ↦ hb (h ▸ hxs),
          show y ≠ b from fun h ↦ hb (h ▸ hys), ↓reduceIte]
        exact hg_disj hxs hys hxy

/-- Variant of `exists_pairwiseDisjoint_from_matchings` that also works when `r = 0` (i.e. when
sets in `M i` can be empty, as for `k = 2`), simply picking an arbitrary element `∅ ∈ M i`. -/
theorem exists_pairwiseDisjoint_from_matchings_zero (B : Finset V) (I : Finset α)
    (M : α → Finset (Finset V)) (hM_empty : ∀ i ∈ I, ∅ ∈ M i) :
    ∃ f : α → Finset V,
      (∀ i ∈ I, f i ∈ M i ∧ Disjoint (f i) B) ∧ (I : Set α).PairwiseDisjoint f :=
  ⟨fun _ ↦ ∅, fun i hi ↦ ⟨hM_empty i hi, Finset.disjoint_empty_left B⟩,
    fun _ _ _ _ _ ↦ Finset.disjoint_empty_left _⟩

end DisjointHelpers

/-! ### The `k`-extension `F^{(k)}(G)` -/

section KExtension

variable {U : Type*}

/-- The vertex type `V(G) ⊕ (E(G) × Fin (k - 2))` of the `k`-extension `F^{(k)}(G)`. -/
abbrev ExtVertex (G : SimpleGraph U) (k : ℕ) [Fintype G.edgeSet] : Type _ :=
  U ⊕ (↥G.edgeFinset × Fin (k - 2))

/-- For an edge `e ∈ G.edgeFinset`, the `k`-element hyperedge of `F^{(k)}(G)` extending `e` by
its `k - 2` dedicated new vertices. -/
def extEdge (G : SimpleGraph U) (k : ℕ) [DecidableEq U] [Fintype G.edgeSet] (e : ↥G.edgeFinset) :
    Finset (ExtVertex G k) :=
  e.1.toFinset.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
    (Finset.univ : Finset (Fin (k - 2))).map
      ⟨fun i ↦ Sum.inr (e, i), fun _ _ h ↦ (Prod.ext_iff.mp (Sum.inr.inj h)).2⟩

/-- Definitional unfolding of `extEdge`. -/
lemma extEdge_def (G : SimpleGraph U) (k : ℕ) [DecidableEq U] [Fintype G.edgeSet]
    (e : ↥G.edgeFinset) :
    extEdge G k e =
      e.1.toFinset.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
        (Finset.univ : Finset (Fin (k - 2))).map
          ⟨fun i ↦ Sum.inr (e, i), fun _ _ h ↦ (Prod.ext_iff.mp (Sum.inr.inj h)).2⟩ := rfl

lemma extEdge_card (G : SimpleGraph U) {k : ℕ} (hk : 2 ≤ k) [DecidableEq U] [Fintype G.edgeSet]
    (e : ↥G.edgeFinset) : #(extEdge G k e) = k := by
  rw [extEdge_def, Finset.card_union_of_disjoint]
  · rw [Finset.card_map, Finset.card_map, Finset.card_univ, Fintype.card_fin,
      Sym2.card_toFinset_of_not_isDiag e.1 (G.not_isDiag_of_mem_edgeSet (G.mem_edgeFinset.mp e.2))]
    omega
  · rw [Finset.disjoint_left]; intro _ hx₁ hx₂
    rcases Finset.mem_map.mp hx₁ with ⟨_, _, rfl⟩
    rcases Finset.mem_map.mp hx₂ with ⟨_, _, h⟩; cases h

lemma extEdge_injective (G : SimpleGraph U) (k : ℕ) [DecidableEq U] [Fintype G.edgeSet] :
    Function.Injective (extEdge G k) := fun e₁ e₂ h ↦ by
  ext u
  have hmem : Sum.inl u ∈ extEdge G k e₁ ↔ Sum.inl u ∈ extEdge G k e₂ := by rw [h]
  simpa [extEdge_def, Sym2.mem_toFinset] using hmem

/-- The **`k`-extension** `F^{(k)}(G)` of a finite simple graph `G` (for `2 ≤ k`), obtained by
enlarging each graph edge with `k - 2` dedicated new vertices. -/
def kExtension (G : SimpleGraph U) (k : ℕ) (hk : 2 ≤ k) [DecidableEq U] [Fintype G.edgeSet] :
    UniformHypergraph k (ExtVertex G k) where
  edges := Finset.univ.map ⟨extEdge G k, extEdge_injective G k⟩
  edge_card _ he := by rcases Finset.mem_map.mp he with ⟨e, _, rfl⟩; exact extEdge_card G hk e

/-- Definitional unfolding of `kExtension`. -/
lemma kExtension_def (G : SimpleGraph U) (k : ℕ) (hk : 2 ≤ k) [DecidableEq U]
    [Fintype G.edgeSet] :
    kExtension G k hk =
      ⟨Finset.univ.map ⟨extEdge G k, extEdge_injective G k⟩, fun _ he ↦ by
        rcases Finset.mem_map.mp he with ⟨e, _, rfl⟩; exact extEdge_card G hk e⟩ := rfl

@[simp, grind =]
lemma mem_kExtension_edges_iff (G : SimpleGraph U) {k : ℕ} (hk : 2 ≤ k) [DecidableEq U]
    [Fintype G.edgeSet] {f : Finset (ExtVertex G k)} :
    f ∈ (kExtension G k hk).edges ↔ ∃ e : ↥G.edgeFinset, extEdge G k e = f := by
  simp [kExtension_def]

lemma card_extVertex [Fintype U] (G : SimpleGraph U) (k : ℕ) [Fintype G.edgeSet] :
    Fintype.card (ExtVertex G k) = Fintype.card U + #G.edgeFinset * (k - 2) := by
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]

@[simp, grind =]
lemma card_kExtension_edges (G : SimpleGraph U) {k : ℕ} (hk : 2 ≤ k) [DecidableEq U]
    [Fintype G.edgeSet] :
    #(kExtension G k hk).edges = #G.edgeFinset := by simp [kExtension_def]

@[simp]
lemma mem_extEdge_left_iff (G : SimpleGraph U) (k : ℕ) [DecidableEq U] [Fintype G.edgeSet]
    {e : ↥G.edgeFinset} {u : U} : Sum.inl u ∈ extEdge G k e ↔ u ∈ e.1 := by
  simp [extEdge_def, Sym2.mem_toFinset]

@[simp]
lemma mem_extEdge_right_iff (G : SimpleGraph U) (k : ℕ) [DecidableEq U] [Fintype G.edgeSet]
    {e e' : ↥G.edgeFinset} {i : Fin (k - 2)} : Sum.inr (e', i) ∈ extEdge G k e ↔ e' = e := by
  simp only [extEdge_def, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk,
    Finset.mem_univ, true_and, reduceCtorEq, and_false, exists_false, false_or]
  exact ⟨fun ⟨_, hj⟩ ↦ (Prod.ext_iff.mp (Sum.inr.inj hj)).1.symm,
    fun h ↦ ⟨i, congrArg (fun x ↦ Sum.inr (x, i)) h.symm⟩⟩

end KExtension

/-! ### Subhypergraphs, copies `c(F, H)`, and the bootstrap percolation process -/

section Percolation

/-- A subhypergraph of `H : UniformHypergraph k V`, storing an explicit vertex subset `verts` and
edge subset `edges ⊆ H.edges` supported on `verts` so isolated vertices are tracked faithfully. -/
@[ext]
structure Subhypergraph (k : ℕ) {V : Type*} (H : UniformHypergraph k V) where
  /-- The vertex set of the subhypergraph. -/
  verts : Finset V
  /-- The hyperedge set of the subhypergraph. -/
  edges : Finset (Finset V)
  /-- Every hyperedge of the subhypergraph belongs to `H`. -/
  edges_subset : edges ⊆ H.edges
  /-- Every hyperedge of the subhypergraph is contained in `verts`. -/
  edge_subset_verts : ∀ e ∈ edges, e ⊆ verts

/-- Finite enumeration of subhypergraphs of `H` via `(verts, edges)`. -/
noncomputable instance instFintypeSubhypergraph {k : ℕ} {V : Type*} [Fintype V]
    (H : UniformHypergraph k V) : Fintype (Subhypergraph k H) := by
  classical
  exact Fintype.ofEquiv
    { p : Finset V × Finset (Finset V) // p.2 ⊆ H.edges ∧ ∀ e ∈ p.2, e ⊆ p.1 }
    { toFun := fun ⟨⟨v, e⟩, hs, hv⟩ ↦ ⟨v, e, hs, hv⟩
      invFun := fun s ↦ ⟨⟨s.verts, s.edges⟩, s.edges_subset, s.edge_subset_verts⟩
      left_inv := fun ⟨⟨_, _⟩, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _, _⟩ ↦ rfl }

/-- Pull a hyperedge `p` of a subhypergraph `S` back into `Finset ↥S.verts`. -/
def pullSubhypergraphEdge {k : ℕ} {V : Type*} {H : UniformHypergraph k V}
    (S : Subhypergraph k H) (p : { f : Finset V // f ∈ S.edges }) : Finset ↥S.verts :=
  p.1.attach.map
    ⟨fun x : { v : V // v ∈ p.1 } ↦ ⟨x.1, S.edge_subset_verts p.1 p.2 x.2⟩,
      fun _ _ h ↦ Subtype.ext (congrArg (fun z : ↥S.verts ↦ z.1) h)⟩

private lemma mem_pullSubhypergraphEdge_iff {k : ℕ} {V : Type*} {H : UniformHypergraph k V}
    (S : Subhypergraph k H) (p : { f : Finset V // f ∈ S.edges }) (x : ↥S.verts) :
    x ∈ pullSubhypergraphEdge S p ↔ x.1 ∈ p.1 := by
  rw [pullSubhypergraphEdge, Finset.mem_map]
  exact ⟨fun ⟨⟨_, ha⟩, _, h⟩ ↦ (congrArg Subtype.val h : _ = x.1) ▸ ha,
    fun hx ↦ ⟨⟨x.1, hx⟩, Finset.mem_attach _ _, rfl⟩⟩

private lemma pullSubhypergraphEdge_map_val {k : ℕ} {V : Type*} {H : UniformHypergraph k V}
    (S : Subhypergraph k H) (p : { f : Finset V // f ∈ S.edges }) :
    (pullSubhypergraphEdge S p).map ⟨Subtype.val, Subtype.val_injective⟩ = p.1 := by
  ext v
  rw [Finset.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (mem_pullSubhypergraphEdge_iff S p x).mp hx
  · intro hv
    exact ⟨⟨v, S.edge_subset_verts p.1 p.2 hv⟩,
      (mem_pullSubhypergraphEdge_iff S p _).mpr hv, rfl⟩

lemma pullSubhypergraphEdge_injective {k : ℕ} {V : Type*} {H : UniformHypergraph k V}
    (S : Subhypergraph k H) : Function.Injective (pullSubhypergraphEdge S) := fun p₁ p₂ h ↦ by
  have h1 := pullSubhypergraphEdge_map_val S p₁
  have h2 := pullSubhypergraphEdge_map_val S p₂
  rw [h] at h1
  exact Subtype.ext (h1.symm.trans h2)

/-- View a subhypergraph `S` of `H` as a `UniformHypergraph k ↥S.verts`. -/
def Subhypergraph.toUniform {k : ℕ} {V : Type*} {H : UniformHypergraph k V}
    (S : Subhypergraph k H) : UniformHypergraph k ↥S.verts where
  edges := S.edges.attach.map ⟨pullSubhypergraphEdge S, pullSubhypergraphEdge_injective S⟩
  edge_card _ he := by
    rcases Finset.mem_map.mp he with ⟨p, _, rfl⟩
    dsimp only [Function.Embedding.coeFn_mk, pullSubhypergraphEdge]
    rw [Finset.card_map, Finset.card_attach]
    exact H.edge_card p.1 (S.edges_subset p.2)

/-- Definitional characterization of edges in `Subhypergraph.toUniform`. -/
lemma Subhypergraph.mem_toUniform_edges_iff {k : ℕ} {V : Type*} {H : UniformHypergraph k V}
    (S : Subhypergraph k H) {e : Finset ↥S.verts} :
    e ∈ S.toUniform.edges ↔ e.map ⟨Subtype.val, Subtype.val_injective⟩ ∈ S.edges := by
  change e ∈ S.edges.attach.map ⟨pullSubhypergraphEdge S, pullSubhypergraphEdge_injective S⟩ ↔ _
  rw [Finset.mem_map]
  constructor
  · rintro ⟨p, _, rfl⟩; dsimp only [Function.Embedding.coeFn_mk]
    rw [pullSubhypergraphEdge_map_val]; exact p.2
  · intro he
    refine ⟨⟨e.map ⟨Subtype.val, Subtype.val_injective⟩, he⟩, Finset.mem_attach _ _, ?_⟩
    ext ⟨v, hv⟩; dsimp only [Function.Embedding.coeFn_mk]
    rw [mem_pullSubhypergraphEdge_iff, Finset.mem_map]
    exact ⟨fun ⟨x, hx, hxv⟩ ↦ Subtype.ext hxv ▸ hx, fun h ↦ ⟨⟨v, hv⟩, h, rfl⟩⟩

/-- Push a subhypergraph of `H` along an edge inclusion `H.edges ⊆ H'.edges`. -/
def Subhypergraph.mono {k : ℕ} {V : Type*} {H H' : UniformHypergraph k V}
    (S : Subhypergraph k H) (h : H.edges ⊆ H'.edges) : Subhypergraph k H' where
  verts := S.verts
  edges := S.edges
  edges_subset := S.edges_subset.trans h
  edge_subset_verts := S.edge_subset_verts

@[simp]
lemma Subhypergraph.mono_verts {k : ℕ} {V : Type*} {H H' : UniformHypergraph k V}
    (S : Subhypergraph k H) (h : H.edges ⊆ H'.edges) : (S.mono h).verts = S.verts := rfl

@[simp]
lemma Subhypergraph.mono_edges {k : ℕ} {V : Type*} {H H' : UniformHypergraph k V}
    (S : Subhypergraph k H) (h : H.edges ⊆ H'.edges) : (S.mono h).edges = S.edges := rfl

lemma Subhypergraph.mono_toUniform {k : ℕ} {V : Type*} {H H' : UniformHypergraph k V}
    (S : Subhypergraph k H) (h : H.edges ⊆ H'.edges) :
    (S.mono h).toUniform = S.toUniform := by
  ext e
  change e ∈ (S.mono h).toUniform.edges ↔ e ∈ S.toUniform.edges
  rw [Subhypergraph.mem_toUniform_edges_iff, Subhypergraph.mono_edges]
  exact (Subhypergraph.mem_toUniform_edges_iff S (e := e)).symm

/-- Push forward a subhypergraph along an ambient vertex bijection `eV : V₁ ≃ V₂`. -/
def Subhypergraph.mapEquiv {k : ℕ} {V₁ V₂ : Type*} (eV : V₁ ≃ V₂)
    {H : UniformHypergraph k V₁} (S : Subhypergraph k H) :
    Subhypergraph k (H.mapEquiv eV) where
  verts := S.verts.map eV.toEmbedding
  edges := S.edges.map (Finset.mapEmbedding eV.toEmbedding).toEmbedding
  edges_subset f hf := by
    rcases Finset.mem_map.mp hf with ⟨g, hg, rfl⟩
    change g.map eV.toEmbedding ∈ (H.mapEquiv eV).edges
    exact UniformHypergraph.map_mem_mapEquiv_edges_iff.mpr (S.edges_subset hg)
  edge_subset_verts f hf v hv := by
    rcases Finset.mem_map.mp hf with ⟨g, hg, rfl⟩
    change v ∈ g.map eV.toEmbedding at hv
    rcases Finset.mem_map.mp hv with ⟨x, hx, rfl⟩
    exact Finset.mem_map.mpr ⟨x, S.edge_subset_verts g hg hx, rfl⟩

@[simp]
lemma Subhypergraph.mapEquiv_verts {k : ℕ} {V₁ V₂ : Type*} (eV : V₁ ≃ V₂)
    {H : UniformHypergraph k V₁} (S : Subhypergraph k H) :
    (S.mapEquiv eV).verts = S.verts.map eV.toEmbedding := rfl

@[simp]
lemma Subhypergraph.mapEquiv_edges {k : ℕ} {V₁ V₂ : Type*} (eV : V₁ ≃ V₂)
    {H : UniformHypergraph k V₁} (S : Subhypergraph k H) :
    (S.mapEquiv eV).edges = S.edges.map (Finset.mapEmbedding eV.toEmbedding).toEmbedding := rfl

lemma Subhypergraph.mapEquiv_symm_mapEquiv {k : ℕ} {V₁ V₂ : Type*} (eV : V₁ ≃ V₂)
    {H : UniformHypergraph k V₁} (S : Subhypergraph k H) :
    ((S.mapEquiv eV).mapEquiv eV.symm).verts = S.verts ∧
      ((S.mapEquiv eV).mapEquiv eV.symm).edges = S.edges := by
  constructor
  · ext v
    simp only [Subhypergraph.mapEquiv_verts, Finset.mem_map, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, h⟩ ↦ (by simpa using h) ▸ hx,
      fun hv ↦ ⟨eV v, ⟨v, hv, rfl⟩, eV.symm_apply_apply v⟩⟩
  · ext f
    simp only [Subhypergraph.mapEquiv_edges, Finset.mem_map]
    constructor
    · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
      have hEq : (Finset.mapEmbedding eV.symm.toEmbedding).toEmbedding
          ((Finset.mapEmbedding eV.toEmbedding).toEmbedding g) = g := by
        ext x; simp
      rwa [hEq]
    · intro hf
      refine ⟨Finset.mapEmbedding eV.toEmbedding f, ⟨f, hf, rfl⟩, ?_⟩
      ext x; simp

/-- Ambient vertex bijections preserve the uniform isomorphism class of subhypergraphs. -/
lemma Subhypergraph.isIso_mapEquiv {k : ℕ} {U V₁ V₂ : Type*} (eV : V₁ ≃ V₂)
    {F : UniformHypergraph k U} {H : UniformHypergraph k V₁} (S : Subhypergraph k H) :
    F.IsIso (S.mapEquiv eV).toUniform ↔ F.IsIso S.toUniform := by
  let hbij : ↥S.verts ≃ ↥(S.mapEquiv eV).verts :=
    { toFun := fun x ↦ ⟨eV x.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y ↦ ⟨eV.symm y.1, by
        rcases Finset.mem_map.mp y.2 with ⟨x, hx, hxy⟩
        have hEq : eV.symm y.1 = x := by rw [← hxy]; exact eV.symm_apply_apply x
        exact hEq ▸ hx⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (eV.symm_apply_apply x)
      right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (eV.apply_symm_apply y) }
  have hIso : S.toUniform.Iso (S.mapEquiv eV).toUniform :=
    { toEquiv := hbij
      mem_edges_iff := fun e _ ↦ by
        rw [Subhypergraph.mem_toUniform_edges_iff, Subhypergraph.mem_toUniform_edges_iff,
          Subhypergraph.mapEquiv_edges]
        have hEq : (e.map hbij.toEmbedding).map ⟨Subtype.val, Subtype.val_injective⟩ =
            (e.map ⟨Subtype.val, Subtype.val_injective⟩).map eV.toEmbedding := by
          ext v
          simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
          constructor
          · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
            exact ⟨x.1, ⟨x, hx, rfl⟩, rfl⟩
          · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
            exact ⟨hbij x, ⟨x, hx, rfl⟩, rfl⟩
        rw [hEq, Finset.mem_map]
        exact ⟨fun h ↦ ⟨_, h, rfl⟩, fun ⟨g, hg, hge⟩ ↦
          Finset.map_injective eV.toEmbedding hge ▸ hg⟩ }
  exact ⟨fun h ↦ h.trans (UniformHypergraph.isIso_iff.mpr ⟨hIso.symm⟩),
    fun h ↦ h.trans (UniformHypergraph.isIso_iff.mpr ⟨hIso⟩)⟩

/-- Add a single `k`-element edge `e` to a `k`-uniform hypergraph `H` (`H ∪ e`). -/
def insertEdge {k : ℕ} {V : Type*} [DecidableEq V] (H : UniformHypergraph k V)
    {e : Finset V} (he : #e = k) : UniformHypergraph k V where
  edges := insert e H.edges
  edge_card f hf := (Finset.mem_insert.mp hf).elim (fun h ↦ h ▸ he) (H.edge_card f)

/-- Definitional unfolding of `insertEdge`. -/
lemma insertEdge_def {k : ℕ} {V : Type*} [DecidableEq V] (H : UniformHypergraph k V)
    {e : Finset V} (he : #e = k) :
    insertEdge H he = ⟨insert e H.edges, fun f hf ↦
      (Finset.mem_insert.mp hf).elim (fun h ↦ h ▸ he) (H.edge_card f)⟩ := rfl

@[simp, grind =]
lemma mem_insertEdge_edges_iff {k : ℕ} {V : Type*} [DecidableEq V] (H : UniformHypergraph k V)
    {e f : Finset V} (he : #e = k) : f ∈ (insertEdge H he).edges ↔ f = e ∨ f ∈ H.edges :=
  Finset.mem_insert

lemma edges_subset_insertEdge {k : ℕ} {V : Type*} [DecidableEq V] (H : UniformHypergraph k V)
    {e : Finset V} (he : #e = k) : H.edges ⊆ (insertEdge H he).edges :=
  Finset.subset_insert e H.edges

/-- Adding the same edge using two different `DecidableEq` instances yields the same hypergraph. -/
lemma insertEdge_decEq_eq {k : ℕ} {V : Type*} (d₁ d₂ : DecidableEq V) (H : UniformHypergraph k V)
    {e : Finset V} (he : #e = k) :
    @insertEdge k V d₁ H e he = @insertEdge k V d₂ H e he := by
  ext f
  exact (@mem_insertEdge_edges_iff k V d₁ H e f he).trans
    (@mem_insertEdge_edges_iff k V d₂ H e f he).symm

lemma insertEdge_mapEquiv {k : ℕ} {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    (eV : V₁ ≃ V₂) (H : UniformHypergraph k V₁) {e : Finset V₁} (he : #e = k) :
    (insertEdge H he).mapEquiv eV =
      insertEdge (H.mapEquiv eV) (e := e.map eV.toEmbedding) (by simpa using he) := by
  ext f
  rw [UniformHypergraph.mem_mapEquiv_edges_iff, mem_insertEdge_edges_iff,
    mem_insertEdge_edges_iff, UniformHypergraph.mem_mapEquiv_edges_iff]
  constructor
  · rintro (hf | hf)
    · left; ext y; simp [← hf]
    · exact Or.inr hf
  · rintro (rfl | hf)
    · left; ext x; simp
    · exact Or.inr hf

/-- The number of unlabelled copies `c(F, H)` of a `k`-uniform hypergraph `F` in `H`:
the number of subhypergraphs `S` of `H` whose induced uniform hypergraph `S.toUniform` is
isomorphic to `F`. -/
noncomputable def copyCount {k : ℕ} {U V : Type*} [Fintype V]
    (F : UniformHypergraph k U) (H : UniformHypergraph k V) : ℕ := by
  classical
  exact #(Finset.univ.filter fun S : Subhypergraph k H ↦ F.IsIso S.toUniform)

/-- Definitional unfolding of `copyCount`. -/
lemma copyCount_def {k : ℕ} {U V : Type*} [Fintype V]
    (F : UniformHypergraph k U) (H : UniformHypergraph k V) :
    copyCount F H = by
      classical
      exact #(Finset.univ.filter fun S : Subhypergraph k H ↦ F.IsIso S.toUniform) := rfl

lemma copyCount_mapEquiv {k : ℕ} {U V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (eV : V₁ ≃ V₂) (F : UniformHypergraph k U) (H : UniformHypergraph k V₁) :
    copyCount F (H.mapEquiv eV) = copyCount F H := by
  classical
  rw [copyCount_def, copyCount_def]
  refine (Finset.card_bij (fun S _ ↦ S.mapEquiv eV) (fun S hS ↦ ?_) (fun S₁ _ S₂ _ h ↦ ?_)
    (fun S' hS' ↦ ?_)).symm
  · rw [Finset.mem_filter] at hS ⊢
    exact ⟨Finset.mem_univ _, (Subhypergraph.isIso_mapEquiv eV S).mpr hS.2⟩
  · refine Subhypergraph.ext ?_ ?_
    · have hv : (S₁.mapEquiv eV).verts = (S₂.mapEquiv eV).verts := congrArg Subhypergraph.verts h
      ext x
      have hx : eV x ∈ (S₁.mapEquiv eV).verts ↔ eV x ∈ (S₂.mapEquiv eV).verts := by rw [hv]
      simpa using hx
    · have he : (S₁.mapEquiv eV).edges = (S₂.mapEquiv eV).edges := congrArg Subhypergraph.edges h
      ext f
      have hf : f.map eV.toEmbedding ∈ (S₁.mapEquiv eV).edges ↔
          f.map eV.toEmbedding ∈ (S₂.mapEquiv eV).edges := by rw [he]
      simpa [Subhypergraph.mapEquiv_edges] using hf
  · rw [Finset.mem_filter] at hS'
    have hinv : (S'.mapEquiv eV.symm).edges ⊆ H.edges := fun f hf ↦ by
      rw [Subhypergraph.mapEquiv_edges] at hf
      rcases Finset.mem_map.mp hf with ⟨g, hg, rfl⟩
      exact UniformHypergraph.mem_mapEquiv_edges_iff.mp (S'.edges_subset hg)
    let S : Subhypergraph k H := ⟨(S'.mapEquiv eV.symm).verts, (S'.mapEquiv eV.symm).edges,
      hinv, (S'.mapEquiv eV.symm).edge_subset_verts⟩
    have hS_eq : S.mapEquiv eV = S' := by
      refine Subhypergraph.ext ?_ ?_
      · ext y
        simp only [S, Subhypergraph.mapEquiv_verts, Finset.mem_map, Equiv.coe_toEmbedding]
        exact ⟨fun ⟨_, ⟨z, hz, rfl⟩, h⟩ ↦ (by simpa using h) ▸ hz,
          fun hy ↦ ⟨eV.symm y, ⟨y, hy, rfl⟩, eV.apply_symm_apply y⟩⟩
      · ext g
        simp only [S, Subhypergraph.mapEquiv_edges, Finset.mem_map]
        constructor
        · rintro ⟨_, ⟨h, hh, rfl⟩, rfl⟩
          have hEq : (Finset.mapEmbedding eV.toEmbedding).toEmbedding
              ((Finset.mapEmbedding eV.symm.toEmbedding).toEmbedding h) = h := by
            ext z; simp
          rwa [hEq]
        · intro hg
          refine ⟨Finset.mapEmbedding eV.symm.toEmbedding g, ⟨g, hg, rfl⟩, ?_⟩
          ext z; simp
    have hS_iso : F.IsIso S.toUniform := (Subhypergraph.isIso_mapEquiv eV S).mp (hS_eq ▸ hS'.2)
    exact ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS_iso⟩, hS_eq⟩

/-- Adding an edge `e ∉ H.edges` strictly increases `c(F, H)` iff there exists a copy `S` of `F`
in `H ∪ {e}` containing `e`. -/
theorem copyCount_insertEdge_gt_iff {k : ℕ} {U V : Type*} [Fintype V] [DecidableEq V]
    (F : UniformHypergraph k U) (H : UniformHypergraph k V) {e : Finset V} (he : #e = k)
    (heH : e ∉ H.edges) :
    copyCount F H < copyCount F (insertEdge H he) ↔
      ∃ S : Subhypergraph k (insertEdge H he), e ∈ S.edges ∧ F.IsIso S.toUniform := by
  classical
  let A : Finset (Subhypergraph k H) :=
    Finset.univ.filter fun S : Subhypergraph k H ↦ F.IsIso S.toUniform
  let B : Finset (Subhypergraph k (insertEdge H he)) :=
    Finset.univ.filter fun S : Subhypergraph k (insertEdge H he) ↦ F.IsIso S.toUniform
  let hsub : H.edges ⊆ (insertEdge H he).edges := edges_subset_insertEdge H he
  let ι : Subhypergraph k H ↪ Subhypergraph k (insertEdge H he) :=
    ⟨fun S ↦ S.mono hsub, fun _ _ h ↦ Subhypergraph.ext
      (congrArg (fun S : Subhypergraph k (insertEdge H he) ↦ S.verts) h)
      (congrArg (fun S : Subhypergraph k (insertEdge H he) ↦ S.edges) h)⟩
  have hmap_sub : A.map ι ⊆ B := fun S' hS' ↦ by
    rcases Finset.mem_map.mp hS' with ⟨S, hSA, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    change F.IsIso (S.mono hsub).toUniform
    rw [S.mono_toUniform hsub]
    exact (Finset.mem_filter.mp hSA).2
  have heq_count : copyCount F H = #(A.map ι) := by
    rw [copyCount_def, Finset.card_map]
  have heq_B : copyCount F (insertEdge H he) = #B := by rw [copyCount_def]
  rw [heq_count, heq_B]
  constructor
  · intro hlt
    obtain ⟨S, hSB, hSnot⟩ := Finset.exists_of_ssubset
      (Finset.ssubset_iff_subset_ne.mpr ⟨hmap_sub, fun hEq ↦ hlt.ne (congrArg Finset.card hEq)⟩)
    refine ⟨S, ?_, (Finset.mem_filter.mp hSB).2⟩
    by_contra heS
    have hsubH : S.edges ⊆ H.edges := fun f hf ↦ by
      have hf' := S.edges_subset hf
      rw [mem_insertEdge_edges_iff] at hf'
      exact hf'.resolve_left fun hfe ↦ heS (hfe ▸ hf)
    let S₀ : Subhypergraph k H := ⟨S.verts, S.edges, hsubH, S.edge_subset_verts⟩
    exact hSnot (Finset.mem_map.mpr ⟨S₀,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hSB).2⟩,
      Subhypergraph.ext rfl rfl⟩)
  · rintro ⟨S, heS, hFiso⟩
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset hmap_sub).mpr
      ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hFiso⟩, fun hmem ↦ ?_⟩)
    rcases Finset.mem_map.mp hmem with ⟨S₀, _, hEq⟩
    exact heH (S₀.edges_subset (by change e ∈ (ι S₀).edges; rw [hEq]; exact heS))

/-- One step of the `F`-bootstrap percolation process on `H : UniformHypergraph k V`, adding all
`k`-subsets `e ∉ H.edges` whose addition creates a new copy of `F`. -/
noncomputable def bootstrapStep {k : ℕ} {U V : Type*} [Fintype V]
    (F : UniformHypergraph k U) (H : UniformHypergraph k V) : UniformHypergraph k V where
  edges := by
    classical
    exact H.edges ∪ (Finset.univ.powersetCard k).filter fun e ↦
      ∃ he : #e = k, copyCount F H < copyCount F (insertEdge H he)
  edge_card f hf := by
    classical
    rcases Finset.mem_union.mp hf with hfH | hfNew
    · exact H.edge_card f hfH
    · exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hfNew).1).2

/-- Definitional membership characterization for `(bootstrapStep F H).edges`. -/
lemma mem_bootstrapStep_edges_iff {k : ℕ} {U V : Type*} [Fintype V]
    (F : UniformHypergraph k U) (H : UniformHypergraph k V) {e : Finset V} :
    e ∈ (bootstrapStep F H).edges ↔
      e ∈ H.edges ∨
        (∃ he : #e = k, by classical exact copyCount F H < copyCount F (insertEdge H he)) := by
  classical
  simp only [bootstrapStep, Finset.mem_union, Finset.mem_filter, Finset.mem_powersetCard,
    Finset.subset_univ, true_and]
  exact or_congr_right ⟨fun ⟨_, he, hlt⟩ ↦ ⟨he, hlt⟩, fun ⟨he, hlt⟩ ↦ ⟨he, he, hlt⟩⟩

lemma edges_subset_bootstrapStep {k : ℕ} {U V : Type*} [Fintype V]
    (F : UniformHypergraph k U) (H : UniformHypergraph k V) :
    H.edges ⊆ (bootstrapStep F H).edges := fun _ he ↦
  (mem_bootstrapStep_edges_iff F H).mpr (Or.inl he)

/-- An embedding-free characterization of `e ∈ (bootstrapStep F H).edges` in terms of
subhypergraphs of `H ∪ {e}` isomorphic to `F`. -/
lemma mem_bootstrapStep_edges_iff_subhypergraph {k : ℕ} {U V : Type*} [Fintype V] [DecidableEq V]
    (F : UniformHypergraph k U) (H : UniformHypergraph k V) {e : Finset V} :
    e ∈ (bootstrapStep F H).edges ↔
      e ∈ H.edges ∨ (e ∉ H.edges ∧ ∃ he : #e = k,
        ∃ S : Subhypergraph k (insertEdge H he), e ∈ S.edges ∧ F.IsIso S.toUniform) := by
  rw [mem_bootstrapStep_edges_iff]
  have hcongr : ∀ he : #e = k,
      (copyCount F H < copyCount F (@insertEdge k V (Classical.decEq V) H e he)) ↔
      (copyCount F H < copyCount F (insertEdge H he)) := fun he ↦ by
    rw [insertEdge_decEq_eq (Classical.decEq V) _ H he]
  constructor
  · rintro (heH | ⟨he, hlt⟩)
    · exact Or.inl heH
    · by_cases heH : e ∈ H.edges
      · exact Or.inl heH
      · exact Or.inr ⟨heH, he, (copyCount_insertEdge_gt_iff F H he heH).mp ((hcongr he).mp hlt)⟩
  · rintro (heH | ⟨heH, he, S, heS, hIso⟩)
    · exact Or.inl heH
    · exact Or.inr
        ⟨he, (hcongr he).mpr ((copyCount_insertEdge_gt_iff F H he heH).mpr ⟨S, heS, hIso⟩)⟩

lemma bootstrapStep_mapEquiv {k : ℕ} {U V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (eV : V₁ ≃ V₂) (F : UniformHypergraph k U) (H : UniformHypergraph k V₁) :
    bootstrapStep F (H.mapEquiv eV) = (bootstrapStep F H).mapEquiv eV := by
  classical
  ext f
  rw [mem_bootstrapStep_edges_iff]
  nth_rw 2 [UniformHypergraph.mem_mapEquiv_edges_iff]
  rw [mem_bootstrapStep_edges_iff, UniformHypergraph.mem_mapEquiv_edges_iff]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨hf, hlt⟩
    have hf' : #(f.map eV.symm.toEmbedding) = k := by simpa using hf
    refine ⟨hf', ?_⟩
    rw [← copyCount_mapEquiv eV F H]
    have hins : (insertEdge H hf').mapEquiv eV =
        insertEdge (H.mapEquiv eV) (e := f) hf := by
      rw [insertEdge_mapEquiv eV H hf']
      congr 1; ext v; simp
    rw [← copyCount_mapEquiv eV F (insertEdge H hf'), hins]
    exact hlt
  · rintro ⟨hf', hlt⟩
    have hf : #f = k := by simpa using hf'
    refine ⟨hf, ?_⟩
    rw [copyCount_mapEquiv eV F H]
    have hins : (insertEdge H hf').mapEquiv eV =
        insertEdge (H.mapEquiv eV) (e := f) hf := by
      rw [insertEdge_mapEquiv eV H hf']
      congr 1; ext v; simp
    rw [← hins, copyCount_mapEquiv]
    exact hlt

/-- The `F`-bootstrap percolation process `(H_i)_{i ≥ 0}` starting from `H_0 = H`. -/
noncomputable def bootstrapProcess {k : ℕ} {U V : Type*} [Fintype V]
    (F : UniformHypergraph k U) (H : UniformHypergraph k V) : ℕ → UniformHypergraph k V
  | 0 => H
  | i + 1 => bootstrapStep F (bootstrapProcess F H i)

@[simp]
lemma bootstrapProcess_zero {k : ℕ} {U V : Type*} [Fintype V]
    (F : UniformHypergraph k U) (H : UniformHypergraph k V) :
    bootstrapProcess F H 0 = H := rfl

lemma bootstrapProcess_succ {k : ℕ} {U V : Type*} [Fintype V]
    (F : UniformHypergraph k U) (H : UniformHypergraph k V) (i : ℕ) :
    bootstrapProcess F H (i + 1) = bootstrapStep F (bootstrapProcess F H i) := rfl

lemma bootstrapProcess_edges_mono {k : ℕ} {U V : Type*} [Fintype V]
    (F : UniformHypergraph k U) (H : UniformHypergraph k V) :
    Monotone (fun i ↦ (bootstrapProcess F H i).edges) := fun _ _ hij ↦ by
  induction hij with
  | refl => exact Subset.rfl
  | step _ ih => exact ih.trans (edges_subset_bootstrapStep F _)

lemma bootstrapProcess_mapEquiv {k : ℕ} {U V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (eV : V₁ ≃ V₂) (F : UniformHypergraph k U) (H : UniformHypergraph k V₁) (i : ℕ) :
    bootstrapProcess F (H.mapEquiv eV) i = (bootstrapProcess F H i).mapEquiv eV := by
  induction i with
  | zero => rfl
  | succ i ih => rw [bootstrapProcess_succ, ih, bootstrapStep_mapEquiv, ← bootstrapProcess_succ]

/-- Every finite `F`-bootstrap percolation process stabilizes within `#(Finset.univ.powersetCard k)`
steps. -/
theorem bootstrapProcess_stabilizes {k : ℕ} {U V : Type*} [Fintype V]
    (F : UniformHypergraph k U) (H : UniformHypergraph k V) :
    ∃ t : ℕ, bootstrapProcess F H t = bootstrapProcess F H (t + 1) := by
  classical
  by_contra hno
  push Not at hno
  have hstrict : StrictMono (fun i ↦ #(bootstrapProcess F H i).edges) :=
    strictMono_nat_of_lt_succ fun i ↦ Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨edges_subset_bootstrapStep F _, fun heq ↦ hno i (UniformHypergraph.ext heq)⟩)
  have hle : #(bootstrapProcess F H ((Fintype.card V).choose k + 1)).edges ≤
      (Fintype.card V).choose k := (bootstrapProcess F H _).card_edges_le
  have hge : (Fintype.card V).choose k + 1 ≤
      #(bootstrapProcess F H ((Fintype.card V).choose k + 1)).edges :=
    hstrict.id_le ((Fintype.card V).choose k + 1)
  omega

/-- The **running time** `τ_F(H)` of the `F`-process starting with `H`: the smallest `t ≥ 0`
satisfying `H_t = H_{t + 1}`. -/
noncomputable def runningTime {k : ℕ} {U V : Type*} [Fintype V]
    (F : UniformHypergraph k U) (H : UniformHypergraph k V) : ℕ := by
  classical
  exact Nat.find (bootstrapProcess_stabilizes F H)

/-- Definitional unfolding of `runningTime`. -/
lemma runningTime_def {k : ℕ} {U V : Type*} [Fintype V]
    (F : UniformHypergraph k U) (H : UniformHypergraph k V) :
    runningTime F H =
      @Nat.find (fun t ↦ bootstrapProcess F H t = bootstrapProcess F H (t + 1))
        (Classical.decPred _) (bootstrapProcess_stabilizes F H) := rfl

lemma bootstrapProcess_runningTime {k : ℕ} {U V : Type*} [Fintype V]
    (F : UniformHypergraph k U) (H : UniformHypergraph k V) :
    bootstrapProcess F H (runningTime F H) =
      bootstrapProcess F H (runningTime F H + 1) := by
  classical exact Nat.find_spec (bootstrapProcess_stabilizes F H)

lemma bootstrapProcess_strict_of_lt_runningTime {k : ℕ} {U V : Type*} [Fintype V]
    (F : UniformHypergraph k U) (H : UniformHypergraph k V) {m : ℕ}
    (hm : m < runningTime F H) :
    bootstrapProcess F H m ≠ bootstrapProcess F H (m + 1) := by
  classical exact Nat.find_min (bootstrapProcess_stabilizes F H) hm

lemma runningTime_le_of_eq {k : ℕ} {U V : Type*} [Fintype V]
    (F : UniformHypergraph k U) (H : UniformHypergraph k V) {m : ℕ}
    (hm : bootstrapProcess F H m = bootstrapProcess F H (m + 1)) :
    runningTime F H ≤ m := by
  classical exact Nat.find_le hm

lemma bootstrapProcess_eq_of_runningTime_le {k : ℕ} {U V : Type*} [Fintype V]
    (F : UniformHypergraph k U) (H : UniformHypergraph k V) {m : ℕ}
    (hm : runningTime F H ≤ m) :
    bootstrapProcess F H m = bootstrapProcess F H (m + 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction d with
  | zero => simpa using bootstrapProcess_runningTime F H
  | succ d ih =>
    have hstep := ih (Nat.le_add_right _ _)
    rw [show runningTime F H + (d + 1) = runningTime F H + d + 1 by omega,
      bootstrapProcess_succ]
    rw [hstep]
    rfl

lemma bootstrapProcess_eq_runningTime_of_le {k : ℕ} {U V : Type*} [Fintype V]
    (F : UniformHypergraph k U) (H : UniformHypergraph k V) {m : ℕ}
    (hm : runningTime F H ≤ m) :
    bootstrapProcess F H m = bootstrapProcess F H (runningTime F H) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show runningTime F H + (d + 1) = runningTime F H + d + 1 by omega,
      ← bootstrapProcess_eq_of_runningTime_le F H (Nat.le_add_right _ _)]
    exact ih (Nat.le_add_right _ _)

lemma runningTime_mapEquiv {k : ℕ} {U V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (eV : V₁ ≃ V₂) (F : UniformHypergraph k U) (H : UniformHypergraph k V₁) :
    runningTime F (H.mapEquiv eV) = runningTime F H := by
  apply le_antisymm
  · refine runningTime_le_of_eq _ _ ?_
    rw [bootstrapProcess_mapEquiv, bootstrapProcess_mapEquiv, bootstrapProcess_runningTime]
  · refine runningTime_le_of_eq _ _ ?_
    have hinv : (H.mapEquiv eV).mapEquiv eV.symm = H := by
      rw [UniformHypergraph.mapEquiv_trans, Equiv.self_trans_symm, UniformHypergraph.mapEquiv_id]
    calc bootstrapProcess F H (runningTime F (H.mapEquiv eV))
        = bootstrapProcess F ((H.mapEquiv eV).mapEquiv eV.symm)
            (runningTime F (H.mapEquiv eV)) := by rw [hinv]
      _ = (bootstrapProcess F (H.mapEquiv eV)
            (runningTime F (H.mapEquiv eV))).mapEquiv eV.symm :=
          bootstrapProcess_mapEquiv eV.symm F _ _
      _ = (bootstrapProcess F (H.mapEquiv eV)
            (runningTime F (H.mapEquiv eV) + 1)).mapEquiv eV.symm := by
          rw [bootstrapProcess_runningTime]
      _ = bootstrapProcess F ((H.mapEquiv eV).mapEquiv eV.symm)
            (runningTime F (H.mapEquiv eV) + 1) :=
          (bootstrapProcess_mapEquiv eV.symm F _ _).symm
      _ = bootstrapProcess F H (runningTime F (H.mapEquiv eV) + 1) := by rw [hinv]

/-- When `G` has no edges, `F^{(k)}(G)`-bootstrap percolation stabilizes at step `0`. -/
lemma runningTime_eq_zero_of_edgeFinset_empty {U V : Type*} [DecidableEq U] [Fintype V]
    {G : SimpleGraph U} [Fintype G.edgeSet] {k : ℕ} (hk : 2 ≤ k)
    (hG : G.edgeFinset = ∅) (H : UniformHypergraph k V) :
    runningTime (kExtension G k hk) H = 0 := by
  classical
  refine Nat.le_zero.mp (runningTime_le_of_eq (kExtension G k hk) H ?_)
  rw [bootstrapProcess_zero, bootstrapProcess_succ]
  refine UniformHypergraph.ext (Finset.ext fun f ↦
    ⟨fun hf ↦ edges_subset_bootstrapStep _ H hf, fun hf ↦ ?_⟩)
  rw [mem_bootstrapStep_edges_iff_subhypergraph] at hf
  rcases hf with hfH | ⟨_, _, S, hfS, hIso⟩
  · exact hfH
  · obtain ⟨φ⟩ := UniformHypergraph.isIso_iff.mp hIso
    have hsub : f ⊆ S.verts := S.edge_subset_verts f hfS
    let f₀ : Finset ↥S.verts := f.subtype (· ∈ S.verts)
    have hf₀_map : f₀.map ⟨Subtype.val, Subtype.val_injective⟩ = f := by
      ext v
      simp only [f₀, Finset.mem_map, Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨x, hx, hxv⟩ ↦ hxv ▸ Finset.mem_subtype.mp hx,
        fun hv ↦ ⟨⟨v, hsub hv⟩, Finset.mem_subtype.mpr hv, rfl⟩⟩
    have hf₀_mem : f₀ ∈ S.toUniform.edges := by
      rw [S.mem_toUniform_edges_iff, hf₀_map]
      exact hfS
    have hpre : f₀.map φ.symm.toEquiv.toEmbedding ∈ (kExtension G k hk).edges :=
      φ.symm.map_mem_edges_iff.mpr hf₀_mem
    rcases (mem_kExtension_edges_iff G hk).mp hpre with ⟨e, _⟩
    exact False.elim (Finset.notMem_empty e.1 (hG ▸ e.2))

end Percolation

end Papers.arxiv_2604_04607

end

public section

open TauCeti Finset

namespace Papers.arxiv_2604_04607

section MaxRunningTime

private noncomputable local instance instFintypeUniformHypergraph {k : ℕ} {V : Type*}
    [Fintype V] : Fintype (UniformHypergraph k V) := by
  classical
  exact Fintype.ofEquiv { E : Finset (Finset V) // ∀ e ∈ E, #e = k }
    { toFun := fun ⟨E, h⟩ ↦ ⟨E, h⟩
      invFun := fun H ↦ ⟨H.edges, H.edge_card⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

private noncomputable local instance instNonemptyUniformHypergraph {k : ℕ} {V : Type*} :
    Nonempty (UniformHypergraph k V) := ⟨UniformHypergraph.empty k V⟩

/-- The **maximum running time** `M_F(n)` over all `k`-uniform hypergraphs on `n` vertices. -/
noncomputable def maxRunningTime {k : ℕ} {U : Type*}
    (F : UniformHypergraph k U) (n : ℕ) : ℕ := by
  classical
  exact ((Finset.univ : Finset (UniformHypergraph k (Fin n))).image
    (runningTime F)).max' (Finset.univ_nonempty.image _)

private lemma maxRunningTime_def {k : ℕ} {U : Type*}
    (F : UniformHypergraph k U) (n : ℕ) :
    maxRunningTime F n = by
      classical
      exact ((Finset.univ : Finset (UniformHypergraph k (Fin n))).image
        (runningTime F)).max' (Finset.univ_nonempty.image _) := rfl

lemma le_maxRunningTime {k n : ℕ} {U : Type*}
    (F : UniformHypergraph k U) (H : UniformHypergraph k (Fin n)) :
    runningTime F H ≤ maxRunningTime F n := by
  classical
  rw [maxRunningTime_def]
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ H))

lemma runningTime_le_maxRunningTime {k n : ℕ} {U V : Type*} [Fintype V]
    (F : UniformHypergraph k U) (H : UniformHypergraph k V) (hcard : Fintype.card V = n) :
    runningTime F H ≤ maxRunningTime F n := by
  let eV : V ≃ Fin n := Fintype.equivFinOfCardEq hcard
  rw [← runningTime_mapEquiv eV F H]
  exact le_maxRunningTime F (H.mapEquiv eV)

lemma maxRunningTime_le_of_forall {k n C : ℕ} {U : Type*}
    (F : UniformHypergraph k U)
    (hC : ∀ H : UniformHypergraph k (Fin n), runningTime F H ≤ C) :
    maxRunningTime F n ≤ C := by
  classical
  rw [maxRunningTime_def]
  refine Finset.max'_le _ _ _ fun x hx ↦ ?_
  rcases Finset.mem_image.mp hx with ⟨H, _, rfl⟩
  exact hC H

end MaxRunningTime

end Papers.arxiv_2604_04607
