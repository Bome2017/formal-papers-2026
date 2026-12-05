module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthekeyan Chandrasekaran, Krishna
   Kalathur, "Polynomial-time Stable Matching in Network Hypergraphs", arXiv:2608.24728 (v1),
   https://arxiv.org/abs/2608.24728. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.Kernel
public import PaperLib.Combinatorics.Digraph.KernelPerfect
public import PaperLib.Combinatorics.Hypergraph.Defs
public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic

/-!
# Stable Hypergraph Matching and Digraph Kernel Correspondence

This module formalizes Section 2 of *Polynomial-time Stable Matching in Network Hypergraphs*
(`arXiv:2608.24728v1`), together with the super-orientation property of conflict preference graphs
and the 5-vertex, 10-hyperedge running example from Figures 2 and 3:

1. **Hypergraphic preference systems**: `IncEdge H i`, `HypergraphicPreferenceSystem H`,
   `P.Prefers i e f` (`f < e` in `pref i`, representing `e ≻_i f`), and `P.WeaklyPrefers i e f`
   (`f ≤ e` in `pref i`, representing `e ⪰_i f`), with singleton hyperedges `{i} ∈ E(H)` ranked as
   least preferred at `i` and nonemptiness of all hyperedges in `E(H)`.
2. **Stable matchings and fractional stable matchings**: `upperContourFinset`, `IsStableMatching`,
   `IsFractionalStableMatching`, `sum_inc_eq_one`, and `pairwiseDisjoint_of_charVec` for `charVec`.
3. **Digraph stable sets, absorbing sets, kernels, and Csáji's correspondence**:
   `IsUndirectedStableSet`, `IsAbsorbingSet`, `IsDigraphKernel`, `conflictGraph H`,
   `conflictPreferenceGraph P`, `toSimpleGraphInclusive_conflictPreferenceGraph`, the three-way arc
   direction characterization, and `isStableMatching_charVec_iff_isDigraphKernel` /
   `isStableMatching_charVec_iff_isKernelSet`.
4. **Running example from Figures 2 and 3**: `fig2Hypergraph`, `fig2PreferenceSystem`, and
   `fig2Kernel = {f₂, f₄}`, with `isKernelSet_fig2Kernel`, `isStableMatching_fig2Kernel`, and
   `not_isChordal_conflictGraph_fig2Hypergraph`.
-/

@[expose] public section

open Hypergraph
open scoped Finset

namespace Papers.arxiv_2608_24728

/-! ### 1. Hypergraphic Preference Systems -/

section HypergraphicPreferenceSystem
variable {V : Type*}

/-- The type of hyperedges of `H` incident to a vertex `i : V`, corresponding to
`δ(i) = {e ∈ E(H) : i ∈ e}`. -/
abbrev IncEdge (H : Hypergraph V) (i : V) := {e : E(H) // i ∈ (e : Set V)}

/-- Extensionality for incident hyperedges `IncEdge H i`. -/
@[ext] theorem IncEdge.ext {H : Hypergraph V} {i : V} {e f : IncEdge H i}
    (h : (e.1 : Set V) = (f.1 : Set V)) : e = f := Subtype.ext (Subtype.ext h)

/-- A *hypergraphic preference system* `(H, ≻)` on a hypergraph `H = (V, E)` consists of:
- a strict linear order `pref i` on the incident hyperedges `IncEdge H i` at each vertex `i : V`,
  where `f < e` in `pref i` means `e ≻_i f` (`e` is strictly preferred over `f` at `i`) and
  `f ≤ e` in `pref i` means `e ⪰_i f`;
- the singleton hyperedge `e_i = {i} ∈ E(H)` for every vertex `i : V`;
- the condition that every `e ∈ δ(i)` is weakly preferred to `{i}` (`{i} ≤ e` in `pref i`);
- the standard standing hypergraph condition that every hyperedge in `E(H)` is nonempty. -/
structure HypergraphicPreferenceSystem (H : Hypergraph V) where
  /-- The preference linear order on incident hyperedges `δ(i)` at each vertex `i : V`, ordered so
  that larger elements are more preferred (`f < e` means `e ≻_i f`). -/
  pref : ∀ i : V, LinearOrder (IncEdge H i)
  /-- Every singleton `{i}` belongs to the hyperedge set `E(H)`. -/
  singleton_mem : ∀ i : V, ({i} : Set V) ∈ E(H)
  /-- Every incident hyperedge `e ∈ δ(i)` is weakly preferred to the singleton hyperedge `{i}`. -/
  singleton_le : ∀ (i : V) (e : IncEdge H i),
    @LE.le (IncEdge H i) (pref i).toLE ⟨⟨{i}, singleton_mem i⟩, Set.mem_singleton i⟩ e
  /-- Every hyperedge of `H` is nonempty (`e.Nonempty` for all `e ∈ E(H)`). -/
  hasNonemptyEdges : H.HasNonemptyEdges := by intro e he; aesop

namespace HypergraphicPreferenceSystem
variable {H : Hypergraph V}

/-- Every hyperedge `e : E(H)` of a hypergraphic preference system is a nonempty subset of `V`. -/
theorem nonempty_of_mem (P : HypergraphicPreferenceSystem H) (e : E(H)) : (e : Set V).Nonempty :=
  P.hasNonemptyEdges e.1 e.2
/-- The singleton hyperedge `e_i = {i} ∈ E(H)` associated with vertex `i : V`. -/
abbrev singletonEdge (P : HypergraphicPreferenceSystem H) (i : V) : E(H) :=
  ⟨{i}, P.singleton_mem i⟩
/-- Coercion of `P.singletonEdge i` to `Set V` is `{i}`. -/
@[simp] theorem coe_singletonEdge (P : HypergraphicPreferenceSystem H) (i : V) :
    (P.singletonEdge i : Set V) = {i} := rfl
/-- The singleton hyperedge `e_i = {i}` viewed as an incident hyperedge in `IncEdge H i`. -/
abbrev singletonIncEdge (P : HypergraphicPreferenceSystem H) (i : V) : IncEdge H i :=
  ⟨P.singletonEdge i, Set.mem_singleton i⟩
/-- Underlying hyperedge of `P.singletonIncEdge i`. -/
@[simp] theorem singletonIncEdge_coe (P : HypergraphicPreferenceSystem H) (i : V) :
    (P.singletonIncEdge i).1 = P.singletonEdge i := rfl
/-- Because every singleton `{i}` belongs to `E(H)`, the vertex set `V(H)` of any hypergraph
carrying a hypergraphic preference system is `Set.univ`. -/
theorem vertexSet_eq_univ (P : HypergraphicPreferenceSystem H) : V(H) = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun i ↦
    H.mem_vertexSet_of_mem_edgeSet (P.singleton_mem i) (Set.mem_singleton i)

/-- Strict preference `e ≻_i f` at vertex `i : V` (encoded as `f < e` in `P.pref i`). -/
def Prefers (P : HypergraphicPreferenceSystem H) (i : V) (e f : IncEdge H i) : Prop :=
  @LT.lt (IncEdge H i) (P.pref i).toLT f e
/-- Weak preference `e ⪰_i f` at vertex `i : V` (encoded as `f ≤ e` in `P.pref i`). -/
def WeaklyPrefers (P : HypergraphicPreferenceSystem H) (i : V) (e f : IncEdge H i) : Prop :=
  @LE.le (IncEdge H i) (P.pref i).toLE f e
/-- Definitional unfolding of `HypergraphicPreferenceSystem.Prefers`. -/
@[simp] theorem prefers_iff (P : HypergraphicPreferenceSystem H) (i : V) (e f : IncEdge H i) :
    P.Prefers i e f ↔ @LT.lt (IncEdge H i) (P.pref i).toLT f e := Iff.rfl
/-- Definitional unfolding of `HypergraphicPreferenceSystem.WeaklyPrefers`. -/
@[simp] theorem weaklyPrefers_iff (P : HypergraphicPreferenceSystem H) (i : V) (e f : IncEdge H i) :
    P.WeaklyPrefers i e f ↔ @LE.le (IncEdge H i) (P.pref i).toLE f e := Iff.rfl
/-- Strict preference `P.Prefers i` is irreflexive. -/
theorem prefers_irrefl (P : HypergraphicPreferenceSystem H) (i : V) (e : IncEdge H i) :
    ¬ P.Prefers i e e := @lt_irrefl (IncEdge H i) (P.pref i).toPreorder e
/-- Strict preference `P.Prefers i` is transitive. -/
theorem prefers_trans (P : HypergraphicPreferenceSystem H) (i : V) {e f g : IncEdge H i}
    (hef : P.Prefers i e f) (hfg : P.Prefers i f g) : P.Prefers i e g :=
  @lt_trans (IncEdge H i) (P.pref i).toPreorder g f e hfg hef
/-- Strict preference `P.Prefers i` is asymmetric. -/
theorem prefers_asymm (P : HypergraphicPreferenceSystem H) (i : V) {e f : IncEdge H i}
    (hef : P.Prefers i e f) : ¬ P.Prefers i f e :=
  @lt_asymm (IncEdge H i) (P.pref i).toPreorder f e hef
/-- Trichotomy of strict preference `P.Prefers i` on incident hyperedges at `i`. -/
theorem prefers_trichotomy (P : HypergraphicPreferenceSystem H) (i : V) (e f : IncEdge H i) :
    P.Prefers i e f ∨ e = f ∨ P.Prefers i f e := by
  rcases @lt_trichotomy (IncEdge H i) (P.pref i) f e with hfe | rfl | hef
  exacts [.inl hfe, .inr (.inl rfl), .inr (.inr hef)]
/-- Weak preference `P.WeaklyPrefers i` is reflexive. -/
theorem weaklyPrefers_refl (P : HypergraphicPreferenceSystem H) (i : V) (e : IncEdge H i) :
    P.WeaklyPrefers i e e := @le_refl (IncEdge H i) (P.pref i).toPreorder e
/-- Weak preference `P.WeaklyPrefers i` is antisymmetric. -/
theorem weaklyPrefers_antisymm (P : HypergraphicPreferenceSystem H) (i : V) {e f : IncEdge H i}
    (hef : P.WeaklyPrefers i e f) (hfe : P.WeaklyPrefers i f e) : e = f :=
  @le_antisymm (IncEdge H i) (P.pref i).toPartialOrder e f hfe hef
/-- Weak preference `P.WeaklyPrefers i` is transitive. -/
theorem weaklyPrefers_trans (P : HypergraphicPreferenceSystem H) (i : V) {e f g : IncEdge H i}
    (hef : P.WeaklyPrefers i e f) (hfg : P.WeaklyPrefers i f g) : P.WeaklyPrefers i e g :=
  @le_trans (IncEdge H i) (P.pref i).toPreorder g f e hfg hef
/-- Weak preference `e ⪰_i f` holds if and only if either `e ≻_i f` or `e = f`. -/
theorem weaklyPrefers_iff_prefers_or_eq (P : HypergraphicPreferenceSystem H) (i : V)
    (e f : IncEdge H i) : P.WeaklyPrefers i e f ↔ P.Prefers i e f ∨ e = f := by
  change @LE.le (IncEdge H i) (P.pref i).toLE f e ↔
    @LT.lt (IncEdge H i) (P.pref i).toLT f e ∨ e = f
  rw [@le_iff_lt_or_eq (IncEdge H i) (P.pref i).toPartialOrder f e, eq_comm]
/-- Every incident hyperedge `e ∈ δ(i)` is weakly preferred to the singleton `P.singletonIncEdge i`.
-/
theorem weaklyPrefers_singletonIncEdge (P : HypergraphicPreferenceSystem H) (i : V)
    (e : IncEdge H i) : P.WeaklyPrefers i e (P.singletonIncEdge i) := P.singleton_le i e

end HypergraphicPreferenceSystem
end HypergraphicPreferenceSystem

/-! ### 2. Stable Matchings and Fractional Stable Matchings -/

section StableMatching
variable {V : Type*} {H : Hypergraph V}

/-- The finset of hyperedges in `E(H)` incident to a vertex `v : V`, corresponding to `δ(v)`. -/
noncomputable def incFinset (H : Hypergraph V) [Fintype E(H)] (v : V) : Finset E(H) := by
  classical exact Finset.univ.filter fun e' : E(H) ↦ v ∈ (e' : Set V)
/-- Membership in `incFinset H v` holds iff `v ∈ (e' : Set V)`. -/
@[simp] theorem mem_incFinset_iff [Fintype E(H)] {v : V} {e' : E(H)} :
    e' ∈ incFinset H v ↔ v ∈ (e' : Set V) := by classical simp [incFinset]

/-- The upper contour finset `{e' ∈ δ(v) : e' ⪰_v e}` of incident hyperedges at vertex `v` weakly
preferred to `e` (where `hve : v ∈ e`). -/
noncomputable def HypergraphicPreferenceSystem.upperContourFinset [Fintype E(H)]
    (P : HypergraphicPreferenceSystem H) (v : V) (e : E(H)) (hve : v ∈ (e : Set V)) :
    Finset E(H) := by
  classical exact Finset.univ.filter fun e' : E(H) ↦
    ∃ hve' : v ∈ (e' : Set V), P.WeaklyPrefers v (⟨e', hve'⟩ : IncEdge H v) (⟨e, hve⟩ : IncEdge H v)
/-- Membership characterization for `HypergraphicPreferenceSystem.upperContourFinset`. -/
@[simp] theorem HypergraphicPreferenceSystem.mem_upperContourFinset_iff [Fintype E(H)]
    (P : HypergraphicPreferenceSystem H) (v : V) (e : E(H)) (hve : v ∈ (e : Set V))
    (e' : E(H)) : e' ∈ P.upperContourFinset v e hve ↔
      ∃ hve' : v ∈ (e' : Set V),
        P.WeaklyPrefers v (⟨e', hve'⟩ : IncEdge H v) (⟨e, hve⟩ : IncEdge H v) := by
  classical simp [HypergraphicPreferenceSystem.upperContourFinset]
/-- Every hyperedge `e` with `v ∈ e` belongs to its own upper contour finset at `v`. -/
theorem HypergraphicPreferenceSystem.self_mem_upperContourFinset [Fintype E(H)]
    (P : HypergraphicPreferenceSystem H) (v : V) (e : E(H)) (hve : v ∈ (e : Set V)) :
    e ∈ P.upperContourFinset v e hve :=
  (P.mem_upperContourFinset_iff v e hve e).mpr ⟨hve, P.weaklyPrefers_refl v ⟨e, hve⟩⟩
/-- At the singleton hyperedge `e_v = {v}`, the upper contour finset is the full incident finset
`δ(v)`. -/
@[simp] theorem HypergraphicPreferenceSystem.upperContourFinset_singletonEdge [Fintype E(H)]
    (P : HypergraphicPreferenceSystem H) (v : V) :
    P.upperContourFinset v (P.singletonEdge v) (Set.mem_singleton v) = incFinset H v := by
  refine Finset.ext fun e' ↦ ?_
  rw [P.mem_upperContourFinset_iff, mem_incFinset_iff]
  exact ⟨fun ⟨hve', _⟩ ↦ hve', fun hve' ↦ ⟨hve', P.weaklyPrefers_singletonIncEdge v ⟨e', hve'⟩⟩⟩

/-- A vector `x : E(H) → ℝ` is a *stable matching* of a hypergraphic preference system `P` if
`x ∈ {0, 1}^{E(H)}` and for every hyperedge `e ∈ E(H)`, there exists a vertex `v ∈ e` such that
`∑_{e' ∈ δ(v), e' ⪰_v e} x_{e'} = 1`. -/
def IsStableMatching [Fintype E(H)] (P : HypergraphicPreferenceSystem H) (x : E(H) → ℝ) : Prop :=
  (∀ e : E(H), x e = 0 ∨ x e = 1) ∧
    ∀ e : E(H), ∃ (v : V) (hve : v ∈ (e : Set V)), ∑ e' ∈ P.upperContourFinset v e hve, x e' = 1
/-- A vector `x : E(H) → ℝ` is a *fractional stable matching* of a hypergraphic preference system
`P` if `x ∈ [0, 1]^{E(H)}` and for every hyperedge `e ∈ E(H)`, there exists a vertex `v ∈ e` such
that `∑_{e' ∈ δ(v), e' ⪰_v e} x_{e'} = 1`. -/
def IsFractionalStableMatching [Fintype E(H)] (P : HypergraphicPreferenceSystem H)
    (x : E(H) → ℝ) : Prop :=
  (∀ e : E(H), 0 ≤ x e ∧ x e ≤ 1) ∧
    ∀ e : E(H), ∃ (v : V) (hve : v ∈ (e : Set V)), ∑ e' ∈ P.upperContourFinset v e hve, x e' = 1
/-- Every integral stable matching is a fractional stable matching. -/
theorem IsStableMatching.isFractionalStableMatching [Fintype E(H)]
    {P : HypergraphicPreferenceSystem H} {x : E(H) → ℝ} (hx : IsStableMatching P x) :
    IsFractionalStableMatching P x := by
  refine ⟨fun e ↦ ?_, hx.2⟩
  rcases hx.1 e with h0 | h1 <;> [rw [h0]; rw [h1]] <;> exact ⟨by norm_num, by norm_num⟩
/-- Applying the stable-matching equation to the singleton hyperedge `e_v = {v}` shows that any
fractional stable matching `x` satisfies `∑_{e' ∈ δ(v)} x_{e'} = 1` at every vertex `v : V`. -/
theorem IsFractionalStableMatching.sum_inc_eq_one [Fintype E(H)]
    {P : HypergraphicPreferenceSystem H} {x : E(H) → ℝ} (hx : IsFractionalStableMatching P x)
    (v : V) : ∑ e' ∈ incFinset H v, x e' = 1 := by
  obtain ⟨w, hw, hsum⟩ := hx.2 (P.singletonEdge v)
  have hwv : w = v := Set.mem_singleton_iff.mp hw
  subst hwv; simpa using hsum
/-- Applying the stable-matching equation to the singleton hyperedge `e_v = {v}` shows that any
stable matching `x` satisfies `∑_{e' ∈ δ(v)} x_{e'} = 1` at every vertex `v : V`. -/
theorem IsStableMatching.sum_inc_eq_one [Fintype E(H)]
    {P : HypergraphicPreferenceSystem H} {x : E(H) → ℝ} (hx : IsStableMatching P x) (v : V) :
    ∑ e' ∈ incFinset H v, x e' = 1 :=
  IsFractionalStableMatching.sum_inc_eq_one (IsStableMatching.isFractionalStableMatching hx) v

/-- The real characteristic vector `χ^K : α → ℝ` of a subset `K : Set α`, taking value `1` on `K`
and `0` outside `K`. -/
noncomputable def charVec {α : Type*} (K : Set α) (e : α) : ℝ :=
  @ite ℝ (e ∈ K) (Classical.propDecidable (e ∈ K)) 1 0
/-- `charVec K e = 1` when `e ∈ K`. -/
@[simp] theorem charVec_apply_of_mem {α : Type*} {K : Set α} {e : α} (he : e ∈ K) :
    charVec K e = 1 := by simp [charVec, he]
/-- `charVec K e = 0` when `e ∉ K`. -/
@[simp] theorem charVec_apply_of_notMem {α : Type*} {K : Set α} {e : α} (he : e ∉ K) :
    charVec K e = 0 := by simp [charVec, he]
/-- Every coordinate of `charVec K` is `0` or `1`. -/
@[simp] theorem charVec_eq_zero_or_one {α : Type*} (K : Set α) (e : α) :
    charVec K e = 0 ∨ charVec K e = 1 := by
  by_cases he : e ∈ K
  exacts [.inr (charVec_apply_of_mem he), .inl (charVec_apply_of_notMem he)]

private theorem sum_charVec_eq_card_filter {α : Type*} (s : Finset α) (K : Set α)
    [DecidablePred (· ∈ K)] : ∑ e' ∈ s, charVec K e' = ((s.filter (· ∈ K)).card : ℝ) := by
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun e' _ ↦ ?_
  by_cases he' : e' ∈ K <;> simp [he']

private theorem sum_charVec_eq_one_iff {α : Type*} (s : Finset α) (K : Set α) :
    ∑ e' ∈ s, charVec K e' = 1 ↔ ∃ f ∈ s, f ∈ K ∧ ∀ g ∈ s, g ∈ K → g = f := by
  classical
  rw [sum_charVec_eq_card_filter, Nat.cast_eq_one, Finset.card_eq_one]
  constructor
  · rintro ⟨f, hf⟩
    have hf_mem : f ∈ s.filter (· ∈ K) := by rw [hf]; exact Finset.mem_singleton_self f
    rw [Finset.mem_filter] at hf_mem
    refine ⟨f, hf_mem.1, hf_mem.2, fun g hgs hgK ↦ ?_⟩
    have hg_mem : g ∈ s.filter (· ∈ K) := Finset.mem_filter.mpr ⟨hgs, hgK⟩
    rwa [hf, Finset.mem_singleton] at hg_mem
  · rintro ⟨f, hfs, hfK, huniq⟩
    refine ⟨f, Finset.ext fun g ↦ ?_⟩
    simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun ⟨hgs, hgK⟩ ↦ huniq g hgs hgK, fun hgf ↦ hgf ▸ ⟨hfs, hfK⟩⟩

/-- When `charVec K` is a stable matching of `P`, every vertex `v : V` belongs to a unique
hyperedge in `K`. -/
theorem IsStableMatching.existsUnique_mem_of_charVec [Fintype E(H)]
    {P : HypergraphicPreferenceSystem H} {K : Set E(H)} (hK : IsStableMatching P (charVec K))
    (v : V) : ∃! e : E(H), v ∈ (e : Set V) ∧ e ∈ K := by
  have hsum := IsStableMatching.sum_inc_eq_one hK v
  rw [sum_charVec_eq_one_iff] at hsum
  obtain ⟨f, hfs, hfK, huniq⟩ := hsum
  rw [mem_incFinset_iff] at hfs
  exact ⟨f, ⟨hfs, hfK⟩, fun g ⟨hgv, hgK⟩ ↦ huniq g (mem_incFinset_iff.mpr hgv) hgK⟩
/-- When `charVec K` is a stable matching of `P`, the hyperedges in `K` are pairwise
vertex-disjoint (forming a matching of `H`). -/
theorem IsStableMatching.pairwiseDisjoint_of_charVec [Fintype E(H)]
    {P : HypergraphicPreferenceSystem H} {K : Set E(H)} (hK : IsStableMatching P (charVec K)) :
    K.PairwiseDisjoint (fun e : E(H) ↦ (e : Set V)) := by
  intro e he f hf hef
  change Disjoint (e : Set V) (f : Set V)
  rw [Set.disjoint_left]
  intro v hve hvf
  obtain ⟨g, -, huniq⟩ := IsStableMatching.existsUnique_mem_of_charVec hK v
  exact hef ((huniq e ⟨hve, he⟩).trans (huniq f ⟨hvf, hf⟩).symm)

end StableMatching

/-! ### 3. Digraph Stable Sets, Absorbing Sets, and Kernels -/

section DigraphKernels
variable {α : Type*}

/-- A subset `K ⊆ V(D)` of a digraph `D` is *stable* if no two distinct vertices `u, v ∈ K` are
adjacent in the underlying undirected simple graph `D.toSimpleGraphInclusive`. -/
def IsUndirectedStableSet (D : Digraph α) (K : Set α) : Prop :=
  D.toSimpleGraphInclusive.IsIndepSet K
/-- Definitional unfolding of `IsUndirectedStableSet`. -/
@[simp] theorem isUndirectedStableSet_iff (D : Digraph α) (K : Set α) :
    IsUndirectedStableSet D K ↔ D.toSimpleGraphInclusive.IsIndepSet K := Iff.rfl
/-- A subset `K ⊆ V(D)` of a digraph `D` is *absorbing* if for every vertex `u ∈ V(D) \ K`, there
exists a vertex `k ∈ K` such that `(u, k)` is an arc of `D`. -/
def IsAbsorbingSet (D : Digraph α) (K : Set α) : Prop := ∀ u ∉ K, ∃ k ∈ K, D.Adj u k
/-- A subset `K ⊆ V(D)` of a digraph `D` is a *kernel* if it is stable and absorbing. -/
def IsDigraphKernel (D : Digraph α) (K : Set α) : Prop :=
  IsUndirectedStableSet D K ∧ IsAbsorbingSet D K
/-- In a loopless digraph `D`, `IsUndirectedStableSet D K` coincides with `D.IsStableSet K`. -/
theorem isUndirectedStableSet_iff_isStableSet {D : Digraph α} (hD : D.IsLoopless) {K : Set α} :
    IsUndirectedStableSet D K ↔ D.IsStableSet K :=
  hD.isStableSet_iff_isIndepSet_toSimpleGraphInclusive.symm
/-- In a loopless digraph `D`, `IsUndirectedStableSet D K` coincides with `D.IsIndepSet K`. -/
theorem isUndirectedStableSet_iff_isIndepSet {D : Digraph α} (hD : D.IsLoopless) {K : Set α} :
    IsUndirectedStableSet D K ↔ D.IsIndepSet K :=
  hD.isIndepSet_iff_toSimpleGraphInclusive.symm
/-- A subset `K` is absorbing in `D` if and only if its closed in-neighborhood
`D.closedInNeighborSet K` is `Set.univ`. -/
theorem isAbsorbingSet_iff_closedInNeighborSet_eq_univ {D : Digraph α} {K : Set α} :
    IsAbsorbingSet D K ↔ D.closedInNeighborSet K = Set.univ := by
  simp only [IsAbsorbingSet, Set.eq_univ_iff_forall, Digraph.mem_closedInNeighborSet_iff,
    or_iff_not_imp_left]
/-- In a loopless digraph `D`, `IsDigraphKernel D K` coincides with `D.IsKernelSet K`. -/
theorem isDigraphKernel_iff_isKernelSet {D : Digraph α} (hD : D.IsLoopless) {K : Set α} :
    IsDigraphKernel D K ↔ D.IsKernelSet K := by
  rw [IsDigraphKernel, Digraph.isKernelSet_iff, isUndirectedStableSet_iff_isIndepSet hD,
    isAbsorbingSet_iff_closedInNeighborSet_eq_univ]

end DigraphKernels

/-! ### 4. Conflict Graph, Conflict Preference Graph, and Csáji's Correspondence -/

section ConflictGraphsAndKernelCorrespondence
variable {V : Type*} {H : Hypergraph V}

/-- The *conflict graph* `G_H` of a hypergraph `H`: the simple graph on vertex set `E(H)` in which
two distinct hyperedges `e, f ∈ E(H)` are adjacent if and only if `(e ∩ f).Nonempty`. -/
def conflictGraph (H : Hypergraph V) : SimpleGraph E(H) := H.lineGraph
/-- Adjacency characterization for `conflictGraph H`. -/
@[simp] theorem conflictGraph_adj_iff {e f : E(H)} :
    (conflictGraph H).Adj e f ↔ e ≠ f ∧ ((e : Set V) ∩ (f : Set V)).Nonempty := Iff.rfl

/-- The *conflict preference graph* `D_{H, ≻}` of a hypergraphic preference system `P`: the
digraph on vertex set `E(H)` with an arc `(e, f)` whenever there exists a vertex `v ∈ e ∩ f` that
strictly prefers `f` over `e` (`f ≻_v e`). -/
def conflictPreferenceGraph (P : HypergraphicPreferenceSystem H) : Digraph E(H) where
  Adj e f := ∃ (v : V) (hve : v ∈ (e : Set V)) (hvf : v ∈ (f : Set V)),
    P.Prefers v (⟨f, hvf⟩ : IncEdge H v) (⟨e, hve⟩ : IncEdge H v)
/-- Adjacency characterization for `conflictPreferenceGraph P`. -/
@[simp] theorem conflictPreferenceGraph_adj_iff (P : HypergraphicPreferenceSystem H) (e f : E(H)) :
    (conflictPreferenceGraph P).Adj e f ↔
      ∃ (v : V) (hve : v ∈ (e : Set V)) (hvf : v ∈ (f : Set V)),
        P.Prefers v (⟨f, hvf⟩ : IncEdge H v) (⟨e, hve⟩ : IncEdge H v) := Iff.rfl
/-- The conflict preference graph `conflictPreferenceGraph P` is loopless. -/
theorem isLoopless_conflictPreferenceGraph (P : HypergraphicPreferenceSystem H) :
    (conflictPreferenceGraph P).IsLoopless := by
  rintro e ⟨v, hve₁, _, hpref⟩
  exact P.prefers_irrefl v ⟨e, hve₁⟩ hpref

/-- The inclusive underlying simple graph of `conflictPreferenceGraph P` is the conflict graph
`conflictGraph H` (expressing that `D_{H, ≻}` is a super-orientation of `G_H`). -/
@[simp] theorem toSimpleGraphInclusive_conflictPreferenceGraph
    (P : HypergraphicPreferenceSystem H) :
    (conflictPreferenceGraph P).toSimpleGraphInclusive = conflictGraph H := by
  ext e f
  simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
  change (e ≠ f ∧ ((conflictPreferenceGraph P).Adj e f ∨ (conflictPreferenceGraph P).Adj f e)) ↔
    (e ≠ f ∧ ((e : Set V) ∩ (f : Set V)).Nonempty)
  refine and_congr_right fun hne ↦ ⟨?_, ?_⟩
  · rintro (⟨v, hve, hvf, _⟩ | ⟨v, hvf, hve, _⟩) <;> exact ⟨v, hve, hvf⟩
  · rintro ⟨v, hve, hvf⟩
    rcases P.prefers_trichotomy v ⟨f, hvf⟩ ⟨e, hve⟩ with hfe | heq | hef
    exacts [.inl ⟨v, hve, hvf, hfe⟩, (hne (congrArg Subtype.val heq).symm).elim,
      .inr ⟨v, hvf, hve, hef⟩]

/-- Two hyperedges `e, f` are adjacent in `conflictGraph H` if and only if at least one of the
arcs `(e, f)` or `(f, e)` is present in `conflictPreferenceGraph P`. -/
theorem conflictGraph_adj_iff_conflictPreferenceGraph_adj_or (P : HypergraphicPreferenceSystem H)
    {e f : E(H)} : (conflictGraph H).Adj e f ↔
      (conflictPreferenceGraph P).Adj e f ∨ (conflictPreferenceGraph P).Adj f e := by
  rw [← toSimpleGraphInclusive_conflictPreferenceGraph P]
  simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  rcases h with hadj | hadj
  exacts [(isLoopless_conflictPreferenceGraph P).ne_of_adj hadj,
    ((isLoopless_conflictPreferenceGraph P).ne_of_adj hadj).symm]

/-- For intersecting hyperedges `e, f ∈ E(H)`, only the arc `(e, f)` is present in
`conflictPreferenceGraph P` if and only if all common vertices `v ∈ e ∩ f` strictly prefer `f` to
`e`. -/
theorem conflictPreferenceGraph_only_arc_iff_forall_prefers (P : HypergraphicPreferenceSystem H)
    {e f : E(H)} (hne : ((e : Set V) ∩ (f : Set V)).Nonempty) :
    ((conflictPreferenceGraph P).Adj e f ∧ ¬ (conflictPreferenceGraph P).Adj f e) ↔
      ∀ (v : V) (hve : v ∈ (e : Set V)) (hvf : v ∈ (f : Set V)),
        P.Prefers v (⟨f, hvf⟩ : IncEdge H v) (⟨e, hve⟩ : IncEdge H v) := by
  constructor
  · rintro ⟨hadj, hnadj⟩ v hve hvf
    have hef : e ≠ f := (isLoopless_conflictPreferenceGraph P).ne_of_adj hadj
    rcases P.prefers_trichotomy v ⟨f, hvf⟩ ⟨e, hve⟩ with hfe | heq | hfe'
    exacts [hfe, (hef (congrArg Subtype.val heq).symm).elim, (hnadj ⟨v, hvf, hve, hfe'⟩).elim]
  · intro hall
    obtain ⟨v₀, hve₀, hvf₀⟩ := hne
    refine ⟨⟨v₀, hve₀, hvf₀, hall v₀ hve₀ hvf₀⟩, fun ⟨w, hwf, hwe, hpref⟩ ↦ ?_⟩
    exact P.prefers_asymm w (hall w hwe hwf) hpref

/-- For intersecting hyperedges `e, f ∈ E(H)`, only the reverse arc `(f, e)` is present in
`conflictPreferenceGraph P` if and only if all common vertices `v ∈ e ∩ f` strictly prefer `e` to
`f`. -/
theorem conflictPreferenceGraph_only_reverse_arc_iff_forall_prefers
    (P : HypergraphicPreferenceSystem H) {e f : E(H)}
    (hne : ((e : Set V) ∩ (f : Set V)).Nonempty) :
    (¬ (conflictPreferenceGraph P).Adj e f ∧ (conflictPreferenceGraph P).Adj f e) ↔
      ∀ (v : V) (hve : v ∈ (e : Set V)) (hvf : v ∈ (f : Set V)),
        P.Prefers v (⟨e, hve⟩ : IncEdge H v) (⟨f, hvf⟩ : IncEdge H v) := by
  rw [and_comm]
  have hne' : ((f : Set V) ∩ (e : Set V)).Nonempty := Set.inter_comm (e : Set V) (f : Set V) ▸ hne
  rw [conflictPreferenceGraph_only_arc_iff_forall_prefers P hne']
  exact ⟨fun h v hve hvf ↦ h v hvf hve, fun h v hvf hve ↦ h v hve hvf⟩

/-- Arcs in both directions `(e, f)` and `(f, e)` are present in `conflictPreferenceGraph P` if and
only if one common vertex prefers `f` to `e` and another common vertex prefers `e` to `f`. -/
theorem conflictPreferenceGraph_both_arcs_iff (P : HypergraphicPreferenceSystem H) (e f : E(H)) :
    ((conflictPreferenceGraph P).Adj e f ∧ (conflictPreferenceGraph P).Adj f e) ↔
      (∃ (v : V) (hve : v ∈ (e : Set V)) (hvf : v ∈ (f : Set V)),
        P.Prefers v (⟨f, hvf⟩ : IncEdge H v) (⟨e, hve⟩ : IncEdge H v)) ∧
      (∃ (w : V) (hwe : w ∈ (e : Set V)) (hwf : w ∈ (f : Set V)),
        P.Prefers w (⟨e, hwe⟩ : IncEdge H w) (⟨f, hwf⟩ : IncEdge H w)) := by
  simp only [conflictPreferenceGraph_adj_iff]
  exact and_congr_right' ⟨fun ⟨w, hwf, hwe, h⟩ ↦ ⟨w, hwe, hwf, h⟩,
    fun ⟨w, hwe, hwf, h⟩ ↦ ⟨w, hwf, hwe, h⟩⟩

/-- **Csáji's correspondence (`IsDigraphKernel` form).** For any hypergraphic preference system `P`
and subset `K ⊆ E(H)`, the characteristic vector `charVec K` is a stable matching of `P` if and
only if `K` is a kernel of `conflictPreferenceGraph P`. -/
theorem isStableMatching_charVec_iff_isDigraphKernel [Fintype E(H)]
    (P : HypergraphicPreferenceSystem H) (K : Set E(H)) :
    IsStableMatching P (charVec K) ↔ IsDigraphKernel (conflictPreferenceGraph P) K := by
  constructor
  · intro hsm
    refine ⟨?_, ?_⟩
    · rw [IsUndirectedStableSet, toSimpleGraphInclusive_conflictPreferenceGraph]
      intro e₁ he₁ e₂ he₂ hne hadj
      obtain ⟨v, hve₁, hve₂⟩ := hadj.2
      exact Set.disjoint_left.mp
        (IsStableMatching.pairwiseDisjoint_of_charVec hsm he₁ he₂ hne) hve₁ hve₂
    · intro e heK
      obtain ⟨v, hve, hsum⟩ := hsm.2 e
      rw [sum_charVec_eq_one_iff] at hsum
      obtain ⟨f, hfs, hfK, -⟩ := hsum
      obtain ⟨hvf, hweak⟩ := (P.mem_upperContourFinset_iff v e hve f).mp hfs
      rcases (P.weaklyPrefers_iff_prefers_or_eq v ⟨f, hvf⟩ ⟨e, hve⟩).mp hweak with hpref | heq
      · exact ⟨f, hfK, v, hve, hvf, hpref⟩
      · have hfe : f = e := congrArg Subtype.val heq
        exact (heK (hfe ▸ hfK)).elim
  · rintro ⟨hstab, habs⟩
    rw [IsUndirectedStableSet, toSimpleGraphInclusive_conflictPreferenceGraph] at hstab
    refine ⟨charVec_eq_zero_or_one K, fun e ↦ ?_⟩
    by_cases heK : e ∈ K
    · obtain ⟨v, hve⟩ := P.nonempty_of_mem e
      refine ⟨v, hve, (sum_charVec_eq_one_iff _ _).mpr ?_⟩
      refine ⟨e, P.self_mem_upperContourFinset v e hve, heK, fun g hgs hgK ↦ ?_⟩
      obtain ⟨hvg, _⟩ := (P.mem_upperContourFinset_iff v e hve g).mp hgs
      by_contra hge
      exact hstab hgK heK hge ⟨hge, ⟨v, hvg, hve⟩⟩
    · obtain ⟨f, hfK, v, hve, hvf, hpref⟩ := habs e heK
      have hf_mem : f ∈ P.upperContourFinset v e hve :=
        (P.mem_upperContourFinset_iff v e hve f).mpr
          ⟨hvf, (P.weaklyPrefers_iff_prefers_or_eq v ⟨f, hvf⟩ ⟨e, hve⟩).mpr (.inl hpref)⟩
      refine ⟨v, hve, (sum_charVec_eq_one_iff _ _).mpr ⟨f, hf_mem, hfK, fun g hgs hgK ↦ ?_⟩⟩
      obtain ⟨hvg, _⟩ := (P.mem_upperContourFinset_iff v e hve g).mp hgs
      by_contra hgf
      exact hstab hgK hfK hgf ⟨hgf, ⟨v, hvg, hvf⟩⟩

/-- **Csáji's correspondence (`Digraph.IsKernelSet` form).** For any hypergraphic preference system
`P` and subset `K ⊆ E(H)`, the characteristic vector `charVec K` is a stable matching of `P` if and
only if `K` satisfies `(conflictPreferenceGraph P).IsKernelSet K`. -/
theorem isStableMatching_charVec_iff_isKernelSet [Fintype E(H)]
    (P : HypergraphicPreferenceSystem H) (K : Set E(H)) :
    IsStableMatching P (charVec K) ↔ (conflictPreferenceGraph P).IsKernelSet K :=
  (isStableMatching_charVec_iff_isDigraphKernel P K).trans
    (isDigraphKernel_iff_isKernelSet (isLoopless_conflictPreferenceGraph P))

end ConflictGraphsAndKernelCorrespondence

/-! ### 5. Concrete Running Example from Figures 2 and 3 -/

section RunningExample

/-- Hyperedge `f₁ = {u₁, u₂, u₃}` (`{0, 1, 2}`) in the Figure 2 running example. -/
abbrev fig2_f1 : Set (Fin 5) := {0, 1, 2}
/-- Hyperedge `f₂ = {u₁, u₂, u₅}` (`{0, 1, 4}`) in the Figure 2 running example. -/
abbrev fig2_f2 : Set (Fin 5) := {0, 1, 4}
/-- Hyperedge `f₃ = {u₄, u₅}` (`{3, 4}`) in the Figure 2 running example. -/
abbrev fig2_f3 : Set (Fin 5) := {3, 4}
/-- Hyperedge `f₄ = {u₃, u₄}` (`{2, 3}`) in the Figure 2 running example. -/
abbrev fig2_f4 : Set (Fin 5) := {2, 3}
/-- Hyperedge `f₅ = {u₂, u₃}` (`{1, 2}`) in the Figure 2 running example. -/
abbrev fig2_f5 : Set (Fin 5) := {1, 2}

/-- The 5-vertex, 10-hyperedge hypergraph `H` from Figure 2, with vertex set `Fin 5`
(`u₁ = 0, u₂ = 1, u₃ = 2, u₄ = 3, u₅ = 4`), non-singleton hyperedges `f₁, …, f₅`, and singleton
hyperedges `e_i = {i}` for `i : Fin 5`. -/
def fig2Hypergraph : Hypergraph (Fin 5) where
  vertexSet := Set.univ
  edgeSet := {fig2_f1, fig2_f2, fig2_f3, fig2_f4, fig2_f5, {0}, {1}, {2}, {3}, {4}}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

/-- `f₁` as an element of `E(fig2Hypergraph)`. -/
abbrev fig2Edge_f1 : E(fig2Hypergraph) := ⟨fig2_f1, by simp [fig2Hypergraph]⟩
/-- `f₂` as an element of `E(fig2Hypergraph)`. -/
abbrev fig2Edge_f2 : E(fig2Hypergraph) := ⟨fig2_f2, by simp [fig2Hypergraph]⟩
/-- `f₃` as an element of `E(fig2Hypergraph)`. -/
abbrev fig2Edge_f3 : E(fig2Hypergraph) := ⟨fig2_f3, by simp [fig2Hypergraph]⟩
/-- `f₄` as an element of `E(fig2Hypergraph)`. -/
abbrev fig2Edge_f4 : E(fig2Hypergraph) := ⟨fig2_f4, by simp [fig2Hypergraph]⟩
/-- `f₅` as an element of `E(fig2Hypergraph)`. -/
abbrev fig2Edge_f5 : E(fig2Hypergraph) := ⟨fig2_f5, by simp [fig2Hypergraph]⟩
/-- Every singleton `{i}` (`i : Fin 5`) belongs to `E(fig2Hypergraph)`. -/
theorem fig2_singleton_mem (i : Fin 5) : ({i} : Set (Fin 5)) ∈ E(fig2Hypergraph) := by
  fin_cases i <;> simp [fig2Hypergraph]
/-- The singleton hyperedge `e_i = {i}` as an element of `E(fig2Hypergraph)`. -/
def fig2Edge_e (i : Fin 5) : E(fig2Hypergraph) := ⟨{i}, fig2_singleton_mem i⟩

/-- Numerical preference score at each vertex `i : Fin 5` encoding the Figure 2 rankings:
- `u₁ = 0`: `f₂ ≻ f₁ ≻ e₁` (scores `2 > 1 > 0`);
- `u₂ = 1`: `f₂ ≻ f₅ ≻ f₁ ≻ e₂` (scores `3 > 2 > 1 > 0`);
- `u₃ = 2`: `f₁ ≻ f₄ ≻ f₅ ≻ e₃` (scores `3 > 2 > 1 > 0`);
- `u₄ = 3`: `f₄ ≻ f₃ ≻ e₄` (scores `2 > 1 > 0`);
- `u₅ = 4`: `f₃ ≻ f₂ ≻ e₅` (scores `2 > 1 > 0`). -/
noncomputable def fig2Score (i : Fin 5) (e : Set (Fin 5)) : ℕ := by
  classical exact match i with
  | 0 => if (4 : Fin 5) ∈ e then 2 else if (2 : Fin 5) ∈ e then 1 else 0
  | 1 =>
    if (4 : Fin 5) ∈ e then 3 else if (0 : Fin 5) ∈ e then 1 else if (2 : Fin 5) ∈ e then 2 else 0
  | 2 =>
    if (0 : Fin 5) ∈ e then 3 else if (3 : Fin 5) ∈ e then 2 else if (1 : Fin 5) ∈ e then 1 else 0
  | 3 => if (2 : Fin 5) ∈ e then 2 else if (4 : Fin 5) ∈ e then 1 else 0
  | 4 => if (3 : Fin 5) ∈ e then 2 else if (0 : Fin 5) ∈ e then 1 else 0
/-- At each vertex `i : Fin 5`, `fig2Score i` is injective on incident hyperedges
`IncEdge fig2Hypergraph i`. -/
theorem fig2Score_injective (i : Fin 5) :
    Function.Injective (fun e : IncEdge fig2Hypergraph i ↦ fig2Score i e.1.1) := by
  rintro ⟨⟨e₁, he₁⟩, hi₁⟩ ⟨⟨e₂, he₂⟩, hi₂⟩ hscore
  apply IncEdge.ext; change e₁ = e₂
  change i ∈ e₁ at hi₁; change i ∈ e₂ at hi₂; dsimp only at hscore
  simp only [fig2Hypergraph, Set.mem_insert_iff, Set.mem_singleton_iff] at he₁ he₂
  fin_cases i <;>
    (rcases he₁ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hi₁ <;>
      rcases he₂ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | rfl | (exfalso; simp [fig2Score] at hi₂ hscore))
/-- Every singleton hyperedge `{i}` has score `0` at vertex `i`. -/
theorem fig2Score_singleton (i : Fin 5) : fig2Score i {i} = 0 := by fin_cases i <;> simp [fig2Score]
/-- Every hyperedge of `fig2Hypergraph` is nonempty. -/
theorem fig2_hasNonemptyEdges : fig2Hypergraph.HasNonemptyEdges := by
  rintro e (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  exacts [⟨0, by simp⟩, ⟨0, by simp⟩, ⟨3, by simp⟩, ⟨2, by simp⟩, ⟨1, by simp⟩,
    ⟨0, by simp⟩, ⟨1, by simp⟩, ⟨2, by simp⟩, ⟨3, by simp⟩, ⟨4, by simp⟩]

/-- The hypergraphic preference system `(H, ≻)` on `fig2Hypergraph` from Figure 2. -/
noncomputable def fig2PreferenceSystem : HypergraphicPreferenceSystem fig2Hypergraph where
  pref i := LinearOrder.lift' (fun e : IncEdge fig2Hypergraph i ↦ fig2Score i e.1.1)
    (fig2Score_injective i)
  singleton_mem := fig2_singleton_mem
  singleton_le i e := by
    change fig2Score i {i} ≤ fig2Score i e.1.1
    rw [fig2Score_singleton i]; exact Nat.zero_le _
  hasNonemptyEdges := fig2_hasNonemptyEdges
/-- Canonical `Fintype` instance on the hyperedge subtype `E(fig2Hypergraph)`. -/
noncomputable instance instFintypeEdgeSetFig2Hypergraph : Fintype E(fig2Hypergraph) :=
  Fintype.ofFinite E(fig2Hypergraph)
/-- The subset `K = {f₂, f₄}` of `E(fig2Hypergraph)` from Figure 3. -/
def fig2Kernel : Set E(fig2Hypergraph) := {fig2Edge_f2, fig2Edge_f4}

/-- `K = {f₂, f₄}` is a kernel of the conflict preference graph of `fig2PreferenceSystem`
(Figure 3). -/
theorem isKernelSet_fig2Kernel :
    (conflictPreferenceGraph fig2PreferenceSystem).IsKernelSet fig2Kernel := by
  rw [Digraph.isKernelSet_iff_sdiff]
  refine ⟨?_, ?_⟩
  · intro e₁ he₁ e₂ he₂ hadj
    rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl <;>
      rcases hadj with ⟨v, hv₁, hv₂, hpref⟩
    · exact fig2PreferenceSystem.prefers_irrefl v _ hpref
    · fin_cases v <;> simp at hv₁ hv₂
    · fin_cases v <;> simp at hv₁ hv₂
    · exact fig2PreferenceSystem.prefers_irrefl v _ hpref
  · rintro ⟨e, he⟩ heK
    have hnot : e ≠ fig2_f2 ∧ e ≠ fig2_f4 := by
      simp only [fig2Kernel, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at heK
      exact ⟨fun h ↦ heK.1 (Subtype.ext h), fun h ↦ heK.2 (Subtype.ext h)⟩
    have hp : ∀ i (a b : IncEdge fig2Hypergraph i),
        fig2Score i b.1.1 < fig2Score i a.1.1 → fig2PreferenceSystem.Prefers i a b :=
      fun _ _ _ h ↦ h
    simp only [fig2Hypergraph, Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨fig2Edge_f2, .inl rfl, 0, by simp, by simp, hp 0 _ _ (by simp [fig2Score])⟩
    · exact (hnot.1 rfl).elim
    · exact ⟨fig2Edge_f4, .inr rfl, 3, by simp, by simp, hp 3 _ _ (by simp [fig2Score])⟩
    · exact (hnot.2 rfl).elim
    · exact ⟨fig2Edge_f2, .inl rfl, 1, by simp, by simp, hp 1 _ _ (by simp [fig2Score])⟩
    · exact ⟨fig2Edge_f2, .inl rfl, 0, by simp, by simp, hp 0 _ _ (by simp [fig2Score])⟩
    · exact ⟨fig2Edge_f2, .inl rfl, 1, by simp, by simp, hp 1 _ _ (by simp [fig2Score])⟩
    · exact ⟨fig2Edge_f4, .inr rfl, 2, by simp, by simp, hp 2 _ _ (by simp [fig2Score])⟩
    · exact ⟨fig2Edge_f4, .inr rfl, 3, by simp, by simp, hp 3 _ _ (by simp [fig2Score])⟩
    · exact ⟨fig2Edge_f2, .inl rfl, 4, by simp, by simp, hp 4 _ _ (by simp [fig2Score])⟩

/-- By Csáji's correspondence, the characteristic vector `charVec fig2Kernel` of `K = {f₂, f₄}` is a
stable matching of `fig2PreferenceSystem`. -/
theorem isStableMatching_fig2Kernel :
    IsStableMatching fig2PreferenceSystem (charVec fig2Kernel) :=
  (isStableMatching_charVec_iff_isKernelSet fig2PreferenceSystem fig2Kernel).mpr
    isKernelSet_fig2Kernel

private def fig2CycleMap : Fin 4 → E(fig2Hypergraph)
  | 0 => fig2Edge_f1 | 1 => fig2Edge_f2 | 2 => fig2Edge_f3 | 3 => fig2Edge_f4

private theorem fig2CycleMap_injective : Function.Injective fig2CycleMap := by
  intro i j hij
  have hval := Set.ext_iff.mp (congrArg (fun e : E(fig2Hypergraph) ↦ (e : Set (Fin 5))) hij)
  have h0 := hval 0; have h2 := hval 2; have h4 := hval 4
  fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; simp [fig2CycleMap] at h0 h2 h4)

private def fig2CycleEmbedding :
    SimpleGraph.cycleGraph 4 ↪g conflictGraph fig2Hypergraph where
  toFun := fig2CycleMap
  inj' := fig2CycleMap_injective
  map_rel_iff' {i j} := by
    have hne : ∀ (a b : Fin 4), a ≠ b → fig2CycleMap a ≠ fig2CycleMap b :=
      fun _ _ ↦ fig2CycleMap_injective.ne
    simp only [conflictGraph_adj_iff, Set.Nonempty, Set.mem_inter_iff]
    fin_cases i <;> fin_cases j
    · simp
    · exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨hne 0 1 (by decide), 0, by simp [fig2CycleMap]⟩⟩
    · exact ⟨fun ⟨_, v, h₁, h₂⟩ ↦ by fin_cases v <;> simp [fig2CycleMap] at h₁ h₂,
        fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨hne 0 3 (by decide), 2, by simp [fig2CycleMap]⟩⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨hne 1 0 (by decide), 0, by simp [fig2CycleMap]⟩⟩
    · simp
    · exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨hne 1 2 (by decide), 4, by simp [fig2CycleMap]⟩⟩
    · exact ⟨fun ⟨_, v, h₁, h₂⟩ ↦ by fin_cases v <;> simp [fig2CycleMap] at h₁ h₂,
        fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun ⟨_, v, h₁, h₂⟩ ↦ by fin_cases v <;> simp [fig2CycleMap] at h₁ h₂,
        fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨hne 2 1 (by decide), 4, by simp [fig2CycleMap]⟩⟩
    · simp
    · exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨hne 2 3 (by decide), 3, by simp [fig2CycleMap]⟩⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨hne 3 0 (by decide), 2, by simp [fig2CycleMap]⟩⟩
    · exact ⟨fun ⟨_, v, h₁, h₂⟩ ↦ by fin_cases v <;> simp [fig2CycleMap] at h₁ h₂,
        fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨hne 3 2 (by decide), 3, by simp [fig2CycleMap]⟩⟩
    · simp

/-- The conflict graph `conflictGraph fig2Hypergraph` is not chordal because `C = {f₁, f₂, f₃, f₄}`
induces a chordless `4`-cycle (Figure 3a). -/
theorem not_isChordal_conflictGraph_fig2Hypergraph :
    ¬ (conflictGraph fig2Hypergraph).IsChordal := by
  intro hch
  exact (SimpleGraph.isChordal_iff_forall_isEmpty_cycleGraph_embedding.mp hch 4 (by decide)).false
    fig2CycleEmbedding

end RunningExample

end Papers.arxiv_2608_24728
