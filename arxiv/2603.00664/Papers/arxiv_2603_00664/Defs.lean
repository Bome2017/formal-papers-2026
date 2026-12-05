module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vrushali Shinde, Lata Kadam, "On the
   Transversal Coalition in r-Uniform Hypergraphs", arXiv:2603.00664,
   https://arxiv.org/abs/2603.00664. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.TransversalCoalitionBound
public import PaperLib.Combinatorics.ExtremalGraphTheory.HypergraphTuran

import Mathlib.Data.Finset.Card

/-!
# Canonical Carriers and Hypergraph Families for `arXiv:2603.00664`

Defines and provides basic APIs for the uniform hypergraph families studied in Vrushali Shinde and
Lata Kadam, *On the Transversal Coalition in $r$-Uniform Hypergraphs* (`arXiv:2603.00664`), built
strictly on canonical `Hypergraph` and `TauCeti.UniformHypergraph` carriers:

- Complete `r`-uniform hypergraphs via `TauCeti.UniformHypergraph.complete r V`.
- Complete bipartite `r`-uniform hypergraphs `completeBipartiteUniform r U W` (`K^r(U, W)`) and
  star hypergraphs `completeBipartiteUniform r Unit W` (`K_{1,n}^r`).
- Complete `r`-partite `r`-uniform hypergraphs via `TauCeti.UniformHypergraph.completeMultipartite`.
- `r`-uniform linear paths (`IsLinearPathHypergraph`, `linearPathHypergraph`) and linear cycles
  (`IsLinearCycleHypergraph`, `linearCycleHypergraph`), together with isomorphism universality
  reducing arbitrary linear paths/cycles to their canonical models.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2603.00664`, compiled lines
1–300):
- Lines 57–70: transversal, transversal coalition, `trc`-partition, and $C_\tau(H)$ (imported
  from `PaperLib.Combinatorics.Hypergraph.TransversalCoalition`).
- Lines 95–107: complete `r`-uniform hypergraph `TauCeti.UniformHypergraph.complete`.
- Lines 108–138: complete bipartite `r`-uniform hypergraph and star (`completeBipartiteUniform`).
- Lines 139–158: complete `r`-partite `r`-uniform hypergraph (`completeMultipartite`).
- Lines 161–260: `r`-uniform linear paths and linear cycles (`IsLinearPathHypergraph`,
  `linearPathHypergraph`, `IsLinearCycleHypergraph`, `linearCycleHypergraph`).

## Formalization Notes

None in definitions; Theorem 5 and Theorem 6 discrepancies and repaired statements are formalized
in `Papers.arxiv-2603.00664.PathsAndCycles` and documented in `README.md#formalization-notes`.
-/

public section

open scoped Finset Hypergraph

namespace Papers.arxiv_2603_00664

section UniformHelpers

private lemma mem_toHypergraph_edgeSet_complete_iff {V : Type*} [Fintype V] {r : ℕ} {e : Set V} :
    e ∈ E((TauCeti.UniformHypergraph.complete r V).toHypergraph) ↔ e.ncard = r := by
  classical
  rw [TauCeti.UniformHypergraph.toHypergraph_edgeSet]
  constructor
  · rintro ⟨f, hf, rfl⟩
    rw [TauCeti.UniformHypergraph.mem_edges_complete] at hf
    simpa [Set.ncard_coe_finset] using hf
  · intro he
    let f : Finset V := e.toFinite.toFinset
    have hfe : (f : Set V) = e := e.toFinite.coe_toFinset
    refine ⟨f, (TauCeti.UniformHypergraph.mem_edges_complete).mpr ?_, hfe⟩
    rw [← Set.ncard_coe_finset, hfe, he]

/-- A subset `T : Set V` is a vertex cover of
`(TauCeti.UniformHypergraph.complete r V).toHypergraph` iff `(Set.univ \ T).ncard < r`. -/
theorem isVertexCover_complete_iff {V : Type*} [Fintype V] {r : ℕ} {T : Set V} :
    (TauCeti.UniformHypergraph.complete r V).toHypergraph.IsVertexCover T ↔
      (Set.univ \ T).ncard < r := by
  classical
  rw [Hypergraph.isVertexCover_iff]
  constructor
  · intro hcov
    by_contra hge
    have hle : r ≤ (Set.univ \ T).ncard := by omega
    obtain ⟨e, hesub, hecard⟩ := Set.exists_subset_card_eq hle
    have heE : e ∈ E((TauCeti.UniformHypergraph.complete r V).toHypergraph) :=
      mem_toHypergraph_edgeSet_complete_iff.mpr hecard
    obtain ⟨x, hxe, hxT⟩ := hcov e heE
    exact (hesub hxe).2 hxT
  · intro hlt e he
    have hecard : e.ncard = r := mem_toHypergraph_edgeSet_complete_iff.mp he
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hesub : e ⊆ Set.univ \ T := fun x hxe ↦ ⟨Set.mem_univ x, fun hxT ↦ by
      have hm : x ∈ e ∩ T := ⟨hxe, hxT⟩
      rw [hemp] at hm
      exact hm⟩
    have := Set.ncard_le_ncard hesub (Set.toFinite _)
    omega

end UniformHelpers

section CompleteBipartite

/-- The **complete bipartite `r`-uniform hypergraph** `K^r(U, W)` on `U ⊕ W`: hyperedges are the
`r`-element subsets intersecting both `U` and `W`. -/
def completeBipartiteUniform (r : ℕ) (U W : Type*) [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] : TauCeti.UniformHypergraph r (U ⊕ W) where
  edges := (Finset.univ.powersetCard r).filter fun e ↦
    (∃ u : U, Sum.inl u ∈ e) ∧ (∃ w : W, Sum.inr w ∈ e)
  edge_card _ he := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2

/-- Definitional unfolding of `(completeBipartiteUniform r U W).edges`. -/
lemma completeBipartiteUniform_edges_def (r : ℕ) (U W : Type*) [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] :
    (completeBipartiteUniform r U W).edges =
      (Finset.univ.powersetCard r).filter fun e ↦
        (∃ u : U, Sum.inl u ∈ e) ∧ (∃ w : W, Sum.inr w ∈ e) := by
  unfold completeBipartiteUniform; rfl

/-- Edge membership characterization for `completeBipartiteUniform`. -/
@[simp]
theorem mem_edges_completeBipartiteUniform_iff {r : ℕ} {U W : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] {e : Finset (U ⊕ W)} :
    e ∈ (completeBipartiteUniform r U W).edges ↔
      e.card = r ∧ (∃ u : U, Sum.inl u ∈ e) ∧ (∃ w : W, Sum.inr w ∈ e) := by
  simp [completeBipartiteUniform_edges_def]

/-- Hyperedge membership characterization on `(completeBipartiteUniform r U W).toHypergraph`. -/
@[simp]
theorem mem_toHypergraph_edgeSet_completeBipartiteUniform_iff {r : ℕ} {U W : Type*}
    [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W] {e : Set (U ⊕ W)} :
    e ∈ E((completeBipartiteUniform r U W).toHypergraph) ↔
      e.ncard = r ∧ (∃ u : U, Sum.inl u ∈ e) ∧ (∃ w : W, Sum.inr w ∈ e) := by
  classical
  rw [TauCeti.UniformHypergraph.toHypergraph_edgeSet]
  constructor
  · rintro ⟨f, hf, rfl⟩
    rw [mem_edges_completeBipartiteUniform_iff] at hf
    simpa [Set.ncard_coe_finset] using hf
  · rintro ⟨hcard, ⟨u, hu⟩, ⟨w, hw⟩⟩
    let f : Finset (U ⊕ W) := e.toFinite.toFinset
    have hfe : (f : Set (U ⊕ W)) = e := e.toFinite.coe_toFinset
    refine ⟨f, mem_edges_completeBipartiteUniform_iff.mpr ⟨?_, ⟨u, ?_⟩, ⟨w, ?_⟩⟩, hfe⟩
    · rw [← Set.ncard_coe_finset, hfe, hcard]
    · exact e.toFinite.mem_toFinset.mpr hu
    · exact e.toFinite.mem_toFinset.mpr hw

private def completeBipartiteUniform_commEquiv (r : ℕ) (U W : Type*) [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] :
    V((completeBipartiteUniform r U W).toHypergraph) ≃
      V((completeBipartiteUniform r W U).toHypergraph) where
  toFun x := ⟨Equiv.sumComm U W x.1, by simp [TauCeti.UniformHypergraph.toHypergraph_vertexSet]⟩
  invFun y := ⟨(Equiv.sumComm U W).symm y.1, by
    simp [TauCeti.UniformHypergraph.toHypergraph_vertexSet]⟩
  left_inv x := Subtype.ext (by simp)
  right_inv y := Subtype.ext (by simp)

/-- Canonical hypergraph isomorphism swapping the two sides of `completeBipartiteUniform`. -/
noncomputable def completeBipartiteUniform_commIso (r : ℕ) (U W : Type*) [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] :
    (completeBipartiteUniform r U W).toHypergraph.Iso
      (completeBipartiteUniform r W U).toHypergraph where
  toEquiv := completeBipartiteUniform_commEquiv r U W
  map_edgeSet' := by
    classical
    ext f
    simp only [Set.mem_image, mem_toHypergraph_edgeSet_completeBipartiteUniform_iff]
    constructor
    · rintro ⟨e, ⟨hc, ⟨u, hu⟩, ⟨w, hw⟩⟩, rfl⟩
      have hmap_eq : Hypergraph.mapSet (completeBipartiteUniform_commEquiv r U W) e =
          Equiv.sumComm U W '' e := by
        ext z
        simp only [Hypergraph.mem_mapSet_iff, completeBipartiteUniform_commEquiv, Equiv.coe_fn_mk,
          Set.mem_image, Subtype.exists, TauCeti.UniformHypergraph.toHypergraph_vertexSet]
        simp
      rw [hmap_eq, Set.ncard_image_of_injective e (Equiv.sumComm U W).injective]
      exact ⟨hc, ⟨w, Sum.inr w, hw, rfl⟩, ⟨u, Sum.inl u, hu, rfl⟩⟩
    · rintro ⟨hc, ⟨w, hw⟩, ⟨u, hu⟩⟩
      refine ⟨(Equiv.sumComm U W).symm '' f, ⟨?_, ⟨u, Sum.inr u, hu, rfl⟩,
        ⟨w, Sum.inl w, hw, rfl⟩⟩, ?_⟩
      · rw [Set.ncard_image_of_injective f (Equiv.sumComm U W).symm.injective, hc]
      · ext z
        simp only [Hypergraph.mem_mapSet_iff, completeBipartiteUniform_commEquiv, Equiv.coe_fn_mk,
          Set.mem_image, Subtype.exists, TauCeti.UniformHypergraph.toHypergraph_vertexSet]
        rcases z with w' | u' <;> simp

/-- Swapping `U` and `W` preserves the transversal coalition number of
`completeBipartiteUniform`. -/
theorem transversalCoalitionNumber_completeBipartiteUniform_comm (r : ℕ) (U W : Type*)
    [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W] :
    (completeBipartiteUniform r U W).toHypergraph.transversalCoalitionNumber =
      (completeBipartiteUniform r W U).toHypergraph.transversalCoalitionNumber :=
  (completeBipartiteUniform_commIso r U W).transversalCoalitionNumber_eq
    (Set.toFinite _) (Set.toFinite _)

end CompleteBipartite

section CompleteMultipartite

private lemma mem_toHypergraph_edgeSet_completeMultipartite_iff {r : ℕ} (s : Fin r → ℕ)
    {e : Set (Σ i : Fin r, Fin (s i))} :
    e ∈ E((TauCeti.UniformHypergraph.completeMultipartite s).toHypergraph) ↔
      ∃ g : (i : Fin r) → Fin (s i),
        Set.range (fun i : Fin r ↦ (⟨i, g i⟩ : Σ k : Fin r, Fin (s k))) = e := by
  classical
  rw [TauCeti.UniformHypergraph.toHypergraph_edgeSet]
  constructor
  · rintro ⟨f, hf, rfl⟩
    rw [TauCeti.UniformHypergraph.mem_completeMultipartite_edges_iff] at hf
    obtain ⟨g, rfl⟩ := hf
    refine ⟨g, ?_⟩
    ext x
    simp
  · rintro ⟨g, rfl⟩
    refine ⟨Finset.univ.image fun i : Fin r ↦ (⟨i, g i⟩ : Σ k, Fin (s k)),
      (TauCeti.UniformHypergraph.mem_completeMultipartite_edges_iff s).mpr ⟨g, rfl⟩, ?_⟩
    ext x
    simp

/-- When all parts `Fin (s i)` are nonempty, `T` is a vertex cover of `completeMultipartite s` iff
`T` contains at least one full part `U_i`. -/
theorem isVertexCover_completeMultipartite_iff {r : ℕ} {s : Fin r → ℕ} (hs : ∀ i, 1 ≤ s i)
    {T : Set (Σ i : Fin r, Fin (s i))} :
    (TauCeti.UniformHypergraph.completeMultipartite s).toHypergraph.IsVertexCover T ↔
      ∃ i : Fin r, ∀ j : Fin (s i), (⟨i, j⟩ : Σ k, Fin (s k)) ∈ T := by
  rw [Hypergraph.isVertexCover_iff]
  constructor
  · intro hcov
    by_contra hno
    push Not at hno
    choose g hg using hno
    obtain ⟨x, hxrange, hxT⟩ := hcov (Set.range fun i ↦ (⟨i, g i⟩ : Σ k, Fin (s k)))
      ((mem_toHypergraph_edgeSet_completeMultipartite_iff s).mpr ⟨g, rfl⟩)
    obtain ⟨i, rfl⟩ := hxrange
    exact hg i hxT
  · rintro ⟨i, hi⟩ e he
    obtain ⟨g, rfl⟩ := (mem_toHypergraph_edgeSet_completeMultipartite_iff s).mp he
    have _ := hs i
    exact ⟨⟨i, g i⟩, ⟨i, rfl⟩, hi (g i)⟩

end CompleteMultipartite

section LinearPathsAndCycles

/-- Cyclic successor on `Fin n` without requiring `[NeZero n]`. -/
def finNext {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.1 + 1) % n, Nat.mod_lt _ (Fin.pos i)⟩

/-- Definitional unfolding of `finNext`. -/
lemma finNext_def {n : ℕ} (i : Fin n) :
    finNext i = ⟨(i.1 + 1) % n, Nat.mod_lt _ (Fin.pos i)⟩ := by
  unfold finNext; rfl

@[simp]
theorem finNext_val {n : ℕ} (i : Fin n) : (finNext i).1 = (i.1 + 1) % n := by
  rw [finNext_def]

/-- `finNext` is injective on `Fin n`. -/
theorem finNext_injective (n : ℕ) : Function.Injective (finNext (n := n)) := by
  intro i j hij
  have hv : (i.1 + 1) % n = (j.1 + 1) % n := congrArg Fin.val hij
  have hn : 0 < n := Fin.pos i
  rcases Nat.lt_or_ge (i.1 + 1) n with hi | hi <;>
    rcases Nat.lt_or_ge (j.1 + 1) n with hj | hj
  · rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hv
    exact Fin.ext (by omega)
  · have hj' : j.1 + 1 = n := by omega
    rw [Nat.mod_eq_of_lt hi, hj', Nat.mod_self] at hv
    omega
  · have hi' : i.1 + 1 = n := by omega
    rw [hi', Nat.mod_self, Nat.mod_eq_of_lt hj] at hv
    omega
  · have hi' : i.1 + 1 = n := by omega
    have hj' : j.1 + 1 = n := by omega
    exact Fin.ext (by omega)

/-- A hypergraph `H` is an **`r`-uniform linear path of length `n`** (`P_n`) if `H` is `r`-uniform
and admits an ordering `e : Fin n → Set V` of its hyperedges spanning `V(H)` such that consecutive
edges intersect in a single vertex and non-consecutive edges are disjoint. -/
def IsLinearPathHypergraph {V : Type*} (H : Hypergraph V) (r n : ℕ) : Prop :=
  H.IsUniform r ∧
  ∃ e : Fin n → Set V,
    Pairwise (fun i j ↦ e i ≠ e j) ∧
    E(H) = Set.range e ∧
    V(H) = ⋃ i, e i ∧
    (∀ i j : Fin n, i.1 + 1 = j.1 → (e i ∩ e j).ncard = 1) ∧
    (∀ i j : Fin n, i.1 + 1 < j.1 → Disjoint (e i) (e j))

/-- Definitional unfolding of `IsLinearPathHypergraph`. -/
lemma isLinearPathHypergraph_def {V : Type*} (H : Hypergraph V) (r n : ℕ) :
    IsLinearPathHypergraph H r n ↔
      H.IsUniform r ∧
      ∃ e : Fin n → Set V,
        Pairwise (fun i j ↦ e i ≠ e j) ∧
        E(H) = Set.range e ∧
        V(H) = ⋃ i, e i ∧
        (∀ i j : Fin n, i.1 + 1 = j.1 → (e i ∩ e j).ncard = 1) ∧
        (∀ i j : Fin n, i.1 + 1 < j.1 → Disjoint (e i) (e j)) := by
  unfold IsLinearPathHypergraph; rfl

/-- The `i`-th edge of the canonical `r`-uniform linear path `P_n` on
`Fin (n + 1) ⊕ (Fin n × Fin (r - 2))`. -/
def linearPathEdge (r n : ℕ) (i : Fin n) :
    Set (Fin (n + 1) ⊕ (Fin n × Fin (r - 2))) :=
  {Sum.inl i.castSucc, Sum.inl i.succ} ∪ Set.range (fun j : Fin (r - 2) ↦ Sum.inr (i, j))

/-- Definitional unfolding of `linearPathEdge`. -/
lemma linearPathEdge_def (r n : ℕ) (i : Fin n) :
    linearPathEdge r n i =
      {Sum.inl i.castSucc, Sum.inl i.succ} ∪ Set.range (fun j : Fin (r - 2) ↦ Sum.inr (i, j)) := by
  unfold linearPathEdge; rfl

@[simp]
theorem mem_linearPathEdge_iff {r n : ℕ} {i : Fin n}
    {v : Fin (n + 1) ⊕ (Fin n × Fin (r - 2))} :
    v ∈ linearPathEdge r n i ↔
      v = Sum.inl i.castSucc ∨ v = Sum.inl i.succ ∨
        ∃ j : Fin (r - 2), v = Sum.inr (i, j) := by
  rw [linearPathEdge_def]
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, eq_comm]
  tauto

/-- Canonical `r`-uniform linear path `P_n` on `Fin (n + 1) ⊕ (Fin n × Fin (r - 2))`. -/
def linearPathHypergraph (r n : ℕ) :
    Hypergraph (Fin (n + 1) ⊕ (Fin n × Fin (r - 2))) where
  vertexSet := Set.univ
  edgeSet := Set.range (linearPathEdge r n)
  subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _

@[simp]
theorem linearPathHypergraph_vertexSet (r n : ℕ) :
    V(linearPathHypergraph r n) = Set.univ := by
  unfold linearPathHypergraph; rfl

@[simp]
theorem linearPathHypergraph_edgeSet (r n : ℕ) :
    E(linearPathHypergraph r n) = Set.range (linearPathEdge r n) := by
  unfold linearPathHypergraph; rfl

/-- `linearPathHypergraph r n` satisfies `IsLinearPathHypergraph` for `2 ≤ r` and `1 ≤ n`. -/
theorem isLinearPathHypergraph_linearPathHypergraph {r n : ℕ} (hr : 2 ≤ r) (hn : 1 ≤ n) :
    IsLinearPathHypergraph (linearPathHypergraph r n) r n := by
  rw [isLinearPathHypergraph_def]
  have hcard_edge : ∀ i : Fin n, (linearPathEdge r n i).ncard = r := fun i ↦ by
    rw [linearPathEdge_def, Set.ncard_union_eq]
    · have hne : (Sum.inl i.castSucc : Fin (n + 1) ⊕ (Fin n × Fin (r - 2))) ≠
          Sum.inl i.succ := by
        intro h; have := Sum.inl.inj h; exact absurd (congrArg Fin.val this) (by simp)
      have hpair : ({Sum.inl i.castSucc, Sum.inl i.succ} :
          Set (Fin (n + 1) ⊕ (Fin n × Fin (r - 2)))).ncard = 2 := by
        rw [Set.ncard_pair hne]
      have hinj : Function.Injective (fun j : Fin (r - 2) ↦
          (Sum.inr (i, j) : Fin (n + 1) ⊕ (Fin n × Fin (r - 2)))) := fun j₁ j₂ h ↦ by
        have := Sum.inr.inj h; exact (Prod.mk.inj this).2
      rw [hpair, Set.ncard_range_of_injective hinj, Nat.card_fin]
      omega
    · rw [Set.disjoint_left]; intro x hx1 hx2
      rcases hx1 with rfl | rfl <;> rcases hx2 with ⟨j, h⟩ <;> simp at h
  refine ⟨fun e he ↦ ?_, linearPathEdge r n, ?_, linearPathHypergraph_edgeSet r n, ?_, ?_, ?_⟩
  · obtain ⟨i, rfl⟩ := (linearPathHypergraph_edgeSet r n) ▸ he
    exact ⟨Set.toFinite _, hcard_edge i⟩
  · intro i j hij heq
    have hmem : Sum.inl i.castSucc ∈ linearPathEdge r n j := heq ▸ by simp
    rw [mem_linearPathEdge_iff] at hmem
    rcases hmem with h | h | ⟨_, h⟩
    · have := congrArg Fin.val (Sum.inl.inj h); exact hij (Fin.ext (by simpa using this))
    · have hj : i.1 = j.1 + 1 := by simpa using congrArg Fin.val (Sum.inl.inj h)
      have hmem2 : Sum.inl j.castSucc ∈ linearPathEdge r n i := heq.symm ▸ by simp
      rw [mem_linearPathEdge_iff] at hmem2
      rcases hmem2 with h2 | h2 | ⟨_, h2⟩
      · have hv := congrArg Fin.val (Sum.inl.inj h2)
        simp only [Fin.val_castSucc] at hv; omega
      · have hv := congrArg Fin.val (Sum.inl.inj h2)
        simp only [Fin.val_castSucc, Fin.val_succ] at hv; omega
      · simp at h2
    · simp at h
  · rw [linearPathHypergraph_vertexSet]
    ext v; simp only [Set.mem_univ, Set.mem_iUnion, true_iff]
    rcases v with k | ⟨i, j⟩
    · by_cases hkn : k.1 < n
      · refine ⟨⟨k.1, hkn⟩, ?_⟩; rw [mem_linearPathEdge_iff]; left; congr 1
      · refine ⟨⟨n - 1, by omega⟩, ?_⟩
        rw [mem_linearPathEdge_iff]; right; left; congr 1
        ext; simp only [Fin.val_succ]; have := k.2; omega
    · exact ⟨i, mem_linearPathEdge_iff.mpr (Or.inr (Or.inr ⟨j, rfl⟩))⟩
  · intro i j hij
    have hinter : linearPathEdge r n i ∩ linearPathEdge r n j = {Sum.inl i.succ} := by
      ext v
      simp only [Set.mem_inter_iff, mem_linearPathEdge_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hi, hj⟩
        rcases hi with rfl | rfl | ⟨k, rfl⟩
        · rcases hj with h | h | ⟨_, h⟩
          · have hv := congrArg Fin.val (Sum.inl.inj h)
            simp only [Fin.val_castSucc] at hv; omega
          · have hv := congrArg Fin.val (Sum.inl.inj h)
            simp only [Fin.val_castSucc, Fin.val_succ] at hv; omega
          · simp at h
        · rfl
        · rcases hj with h | h | ⟨m, h⟩
          · simp at h
          · simp at h
          · have := (Prod.mk.inj (Sum.inr.inj h)).1
            exact absurd (congrArg Fin.val this) (by omega)
      · rintro rfl
        refine ⟨Or.inr (Or.inl rfl), Or.inl ?_⟩
        congr 1; ext; simp only [Fin.val_succ, Fin.val_castSucc]; omega
    rw [hinter, Set.ncard_singleton]
  · intro i j hij
    rw [Set.disjoint_left]
    intro v hvi hvj
    rw [mem_linearPathEdge_iff] at hvi hvj
    rcases hvi with rfl | rfl | ⟨_, rfl⟩
    · rcases hvj with h | h | ⟨_, h⟩
      · have hv := congrArg Fin.val (Sum.inl.inj h)
        simp only [Fin.val_castSucc] at hv; omega
      · have hv := congrArg Fin.val (Sum.inl.inj h)
        simp only [Fin.val_castSucc, Fin.val_succ] at hv; omega
      · simp at h
    · rcases hvj with h | h | ⟨_, h⟩
      · have hv := congrArg Fin.val (Sum.inl.inj h)
        simp only [Fin.val_succ, Fin.val_castSucc] at hv; omega
      · have hv := congrArg Fin.val (Sum.inl.inj h)
        simp only [Fin.val_succ] at hv; omega
      · simp at h
    · rcases hvj with h | h | ⟨_, h⟩
      · simp at h
      · simp at h
      · have := congrArg Fin.val (Prod.mk.inj (Sum.inr.inj h)).1; omega

/-- A hypergraph `H` is an **`r`-uniform linear cycle of length `n`** (`C_n`) if `3 ≤ n`, `H` is
`r`-uniform, and `E(H)` is enumerated by `n` distinct edges `e : Fin n → Set V` spanning `V(H)`
with consecutive intersections of size `1`, pairwise disjoint adjacent intersections (distinct
cycle vertices), and disjoint non-consecutive edges. -/
def IsLinearCycleHypergraph {V : Type*} (H : Hypergraph V) (r n : ℕ) : Prop :=
  3 ≤ n ∧
  H.IsUniform r ∧
  ∃ e : Fin n → Set V,
    Pairwise (fun i j ↦ e i ≠ e j) ∧
    E(H) = Set.range e ∧
    V(H) = ⋃ i, e i ∧
    (∀ i : Fin n, (e i ∩ e (finNext i)).ncard = 1) ∧
    (∀ i j : Fin n, j ≠ i → j ≠ finNext i → i ≠ finNext j → Disjoint (e i) (e j)) ∧
    (∀ i : Fin n, Disjoint (e i ∩ e (finNext i)) (e (finNext i) ∩ e (finNext (finNext i))))

/-- Definitional unfolding of `IsLinearCycleHypergraph`. -/
lemma isLinearCycleHypergraph_def {V : Type*} (H : Hypergraph V) (r n : ℕ) :
    IsLinearCycleHypergraph H r n ↔
      3 ≤ n ∧
      H.IsUniform r ∧
      ∃ e : Fin n → Set V,
        Pairwise (fun i j ↦ e i ≠ e j) ∧
        E(H) = Set.range e ∧
        V(H) = ⋃ i, e i ∧
        (∀ i : Fin n, (e i ∩ e (finNext i)).ncard = 1) ∧
        (∀ i j : Fin n, j ≠ i → j ≠ finNext i → i ≠ finNext j → Disjoint (e i) (e j)) ∧
        (∀ i : Fin n,
          Disjoint (e i ∩ e (finNext i)) (e (finNext i) ∩ e (finNext (finNext i)))) := by
  unfold IsLinearCycleHypergraph; rfl

/-- The `i`-th edge of the canonical `r`-uniform linear cycle `C_n` on
`Fin n ⊕ (Fin n × Fin (r - 2))`. -/
def linearCycleEdge (r n : ℕ) (i : Fin n) :
    Set (Fin n ⊕ (Fin n × Fin (r - 2))) :=
  {Sum.inl i, Sum.inl (finNext i)} ∪ Set.range (fun j : Fin (r - 2) ↦ Sum.inr (i, j))

/-- Definitional unfolding of `linearCycleEdge`. -/
lemma linearCycleEdge_def (r n : ℕ) (i : Fin n) :
    linearCycleEdge r n i =
      {Sum.inl i, Sum.inl (finNext i)} ∪ Set.range (fun j : Fin (r - 2) ↦ Sum.inr (i, j)) := by
  unfold linearCycleEdge; rfl

@[simp]
theorem mem_linearCycleEdge_iff {r n : ℕ} {i : Fin n}
    {v : Fin n ⊕ (Fin n × Fin (r - 2))} :
    v ∈ linearCycleEdge r n i ↔
      v = Sum.inl i ∨ v = Sum.inl (finNext i) ∨ ∃ j : Fin (r - 2), v = Sum.inr (i, j) := by
  rw [linearCycleEdge_def]
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, eq_comm]
  tauto

/-- Canonical `r`-uniform linear cycle `C_n` on `Fin n ⊕ (Fin n × Fin (r - 2))`. -/
def linearCycleHypergraph (r n : ℕ) :
    Hypergraph (Fin n ⊕ (Fin n × Fin (r - 2))) where
  vertexSet := Set.univ
  edgeSet := Set.range (linearCycleEdge r n)
  subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _

@[simp]
theorem linearCycleHypergraph_vertexSet (r n : ℕ) :
    V(linearCycleHypergraph r n) = Set.univ := by
  unfold linearCycleHypergraph; rfl

@[simp]
theorem linearCycleHypergraph_edgeSet (r n : ℕ) :
    E(linearCycleHypergraph r n) = Set.range (linearCycleEdge r n) := by
  unfold linearCycleHypergraph; rfl

private lemma finNext_ne_self {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : finNext i ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  rw [finNext_val] at hv
  rcases Nat.lt_or_ge (i.1 + 1) n with hi | hi
  · rw [Nat.mod_eq_of_lt hi] at hv; omega
  · have : i.1 + 1 = n := by omega
    rw [this, Nat.mod_self] at hv; omega

private lemma finNext_finNext_ne_self {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    finNext (finNext i) ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  rw [finNext_val, finNext_val, Nat.mod_add_mod, Nat.add_assoc] at hv
  rcases Nat.lt_or_ge (i.1 + 2) n with hi | hi
  · rw [Nat.mod_eq_of_lt hi] at hv; omega
  · rw [Nat.mod_eq_sub_mod hi, Nat.mod_eq_of_lt (by omega)] at hv; omega

/-- `linearCycleHypergraph r n` satisfies `IsLinearCycleHypergraph` for `2 ≤ r` and `3 ≤ n`. -/
theorem isLinearCycleHypergraph_linearCycleHypergraph {r n : ℕ} (hr : 2 ≤ r) (hn : 3 ≤ n) :
    IsLinearCycleHypergraph (linearCycleHypergraph r n) r n := by
  rw [isLinearCycleHypergraph_def]
  have hcard_edge : ∀ i : Fin n, (linearCycleEdge r n i).ncard = r := fun i ↦ by
    rw [linearCycleEdge_def, Set.ncard_union_eq]
    · have hne : (Sum.inl i : Fin n ⊕ (Fin n × Fin (r - 2))) ≠ Sum.inl (finNext i) :=
        fun h ↦ (finNext_ne_self (by omega) i) (Sum.inl.inj h).symm
      have hpair : ({Sum.inl i, Sum.inl (finNext i)} :
          Set (Fin n ⊕ (Fin n × Fin (r - 2)))).ncard = 2 := Set.ncard_pair hne
      have hinj : Function.Injective (fun j : Fin (r - 2) ↦
          (Sum.inr (i, j) : Fin n ⊕ (Fin n × Fin (r - 2)))) := fun j₁ j₂ h ↦
        (Prod.mk.inj (Sum.inr.inj h)).2
      rw [hpair, Set.ncard_range_of_injective hinj, Nat.card_fin]; omega
    · rw [Set.disjoint_left]; intro x hx1 hx2
      rcases hx1 with rfl | rfl <;> rcases hx2 with ⟨j, h⟩ <;> simp at h
  refine ⟨hn, fun e he ↦ ?_, linearCycleEdge r n, ?_, linearCycleHypergraph_edgeSet r n,
      ?_, ?_, ?_, ?_⟩
  · obtain ⟨i, rfl⟩ := (linearCycleHypergraph_edgeSet r n) ▸ he
    exact ⟨Set.toFinite _, hcard_edge i⟩
  · intro i j hij heq
    have h1 : Sum.inl i ∈ linearCycleEdge r n j := heq ▸ by simp
    have h2 : Sum.inl (finNext i) ∈ linearCycleEdge r n j := heq ▸ by simp
    rw [mem_linearCycleEdge_iff] at h1 h2
    rcases h1 with h1 | h1 | ⟨_, h1⟩
    · exact hij (Sum.inl.inj h1)
    · rcases h2 with h2 | h2 | ⟨_, h2⟩
      · have hji : j = finNext i := (Sum.inl.inj h2).symm
        exact finNext_finNext_ne_self hn j (by rw [← Sum.inl.inj h1, hji])
      · exact hij (finNext_injective n (Sum.inl.inj h2))
      · simp at h2
    · simp at h1
  · rw [linearCycleHypergraph_vertexSet]
    ext v; simp only [Set.mem_univ, Set.mem_iUnion, true_iff]
    rcases v with i | ⟨i, j⟩
    · exact ⟨i, mem_linearCycleEdge_iff.mpr (Or.inl rfl)⟩
    · exact ⟨i, mem_linearCycleEdge_iff.mpr (Or.inr (Or.inr ⟨j, rfl⟩))⟩
  · intro i
    have hinter : linearCycleEdge r n i ∩ linearCycleEdge r n (finNext i) =
        {Sum.inl (finNext i)} := by
      ext v
      simp only [Set.mem_inter_iff, mem_linearCycleEdge_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hi, hni⟩
        rcases hi with rfl | rfl | ⟨k, rfl⟩
        · rcases hni with h | h | ⟨_, h⟩
          · exact absurd (Sum.inl.inj h) (finNext_ne_self (by omega) i).symm
          · exact absurd (Sum.inl.inj h).symm (finNext_finNext_ne_self hn i)
          · simp at h
        · rfl
        · rcases hni with h | h | ⟨_, h⟩
          · simp at h
          · simp at h
          · exact absurd (Prod.mk.inj (Sum.inr.inj h)).1 (finNext_ne_self (by omega) i).symm
      · rintro rfl
        exact ⟨Or.inr (Or.inl rfl), Or.inl rfl⟩
    rw [hinter, Set.ncard_singleton]
  · intro i j hji hjni hinj
    rw [Set.disjoint_left]
    intro v hvi hvj
    rw [mem_linearCycleEdge_iff] at hvi hvj
    rcases hvi with rfl | rfl | ⟨_, rfl⟩
    · rcases hvj with h | h | ⟨_, h⟩
      · exact hji (Sum.inl.inj h).symm
      · exact hinj (Sum.inl.inj h)
      · simp at h
    · rcases hvj with h | h | ⟨_, h⟩
      · exact hjni (Sum.inl.inj h).symm
      · exact hji (finNext_injective n (Sum.inl.inj h)).symm
      · simp at h
    · rcases hvj with h | h | ⟨_, h⟩
      · simp at h
      · simp at h
      · exact hji (Prod.mk.inj (Sum.inr.inj h)).1.symm
  · intro i
    have h1 : linearCycleEdge r n i ∩ linearCycleEdge r n (finNext i) =
        {Sum.inl (finNext i)} := by
      ext v
      simp only [Set.mem_inter_iff, mem_linearCycleEdge_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hi, hni⟩
        rcases hi with rfl | rfl | ⟨_, rfl⟩
        · rcases hni with h | h | ⟨_, h⟩
          · exact absurd (Sum.inl.inj h) (finNext_ne_self (by omega) i).symm
          · exact absurd (Sum.inl.inj h).symm (finNext_finNext_ne_self hn i)
          · simp at h
        · rfl
        · rcases hni with h | h | ⟨_, h⟩
          · simp at h
          · simp at h
          · exact absurd (Prod.mk.inj (Sum.inr.inj h)).1 (finNext_ne_self (by omega) i).symm
      · rintro rfl; exact ⟨Or.inr (Or.inl rfl), Or.inl rfl⟩
    have h2 : linearCycleEdge r n (finNext i) ∩ linearCycleEdge r n (finNext (finNext i)) =
        {Sum.inl (finNext (finNext i))} := by
      ext v
      simp only [Set.mem_inter_iff, mem_linearCycleEdge_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hi, hni⟩
        rcases hi with rfl | rfl | ⟨_, rfl⟩
        · rcases hni with h | h | ⟨_, h⟩
          · exact absurd (Sum.inl.inj h) (finNext_ne_self (by omega) (finNext i)).symm
          · exact absurd (Sum.inl.inj h).symm (finNext_finNext_ne_self hn (finNext i))
          · simp at h
        · rfl
        · rcases hni with h | h | ⟨_, h⟩
          · simp at h
          · simp at h
          · exact absurd (Prod.mk.inj (Sum.inr.inj h)).1
              (finNext_ne_self (by omega) (finNext i)).symm
      · rintro rfl; exact ⟨Or.inr (Or.inl rfl), Or.inl rfl⟩
    rw [h1, h2, Set.disjoint_singleton]
    intro h
    exact finNext_ne_self (by omega) (finNext i) (Sum.inl.inj h).symm

end LinearPathsAndCycles

end Papers.arxiv_2603_00664
