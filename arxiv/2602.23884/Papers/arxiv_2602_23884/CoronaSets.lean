module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandor E. Tuñón-Andrés,
   Alejandro Estrada-Moreno, and Juan A. Rodríguez-Velázquez, "The Equidistant Dimension of
   Corona Product Graphs", arXiv:2602.23884 (v1), https://arxiv.org/abs/2602.23884. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.EquidistantDimension

import Mathlib.Tactic.FinCases

/-!
# Structural Properties of Distance-Equalizer Sets in Corona Product Graphs

Lean 4 formalization of the foundational structural results on distance-equalizer sets in the
Frucht--Harary corona `G.corona H` from `arXiv:2602.23884`
(`arXiv:2602.23884`
`Results_on_the_equidistant_dimention_of_corona_product_graphs_v5.6.tex`,
Section `\label{Sec:MainResults}`, lines 220--470).

## Main declarations

- **Single-vertex base case**: `equidistantDim_corona_of_subsingleton`.
- **Corona lift lower bound**: `inter_coronaLiftSet_singleton_nonempty`,
  `card_le_equidistantDim_corona`.
- **Empty-bisector constraints**: `mem_or_mem_of_bisector_eq_empty`,
  `fiber_subset_or_subset_of_bisector_eq_empty`.
- **Base slice and fiber support**: `baseSlice`, `baseSlice_def`, `mem_baseSlice_iff`,
  `fiberSupport`, `fiberSupport_def`, `mem_fiberSupport_iff`,
  `isVertexCover_baseSlice_of_isDistanceEqualizerSet`,
  `isVertexCover_fiberSupport_of_isDistanceEqualizerSet`,
  `baseSlice_union_fiberSupport_eq_univ`.
- **Forward-equalized pairs and concrete example**: `IsForwardEqualizedPair`,
  `isForwardEqualizedPair_def`, `isForwardEqualizedPair_iff`,
  `Connected.isForwardEqualizedPair_iff_dist`, `isForwardEqualizedPair_univ_right`, `fig1Graph`,
  `fig1Graph_adj`, `fig1Graph_forwardEqualizedPair`, `fig1Graph_not_forwardEqualizedPair`.
- **Characterization of lifted pairs**: `coronaLiftPair`, `coronaLiftPair_def`,
  `mem_coronaLiftPair_inl`, `mem_coronaLiftPair_inr`, `baseSlice_coronaLiftPair`,
  `fiberSupport_coronaLiftPair`, `encard_coronaLiftPair`, `ncard_coronaLiftPair`,
  `isDistanceEqualizerSet_coronaLiftPair_iff`.
- **Fiber-uniform optimal sets and non-uniform witness**:
  `exists_optimal_fiber_uniform_distanceEqualizerSet`, `eq_coronaLiftPair_of_fiber_uniform`,
  `ncard_eq_of_fiber_uniform`, `c3CoronaP2_nonuniform_optimal`.
- **Order-invariance**: `equidistantDim_corona_eq_of_card_eq`.

## Source correspondence

`arXiv:2602.23884`
`Results_on_the_equidistant_dimention_of_corona_product_graphs_v5.6.tex`:
- Remark (line 220, $K_1 \odot H$): `equidistantDim_corona_of_subsingleton`.
- `\label{lemmaLowerBound}`: `inter_coronaLiftSet_singleton_nonempty`,
  `card_le_equidistantDim_corona`.
- `\label{includedHi}`: `mem_or_mem_of_bisector_eq_empty`,
  `fiber_subset_or_subset_of_bisector_eq_empty`.
- `\label{def_LU}` & `\label{vertxcovsets}`: `baseSlice`, `fiberSupport`,
  `isVertexCover_baseSlice_of_isDistanceEqualizerSet`,
  `isVertexCover_fiberSupport_of_isDistanceEqualizerSet`,
  `baseSlice_union_fiberSupport_eq_univ`.
- `\label{Def:ForwardResvPair}` & `\label{Fig:ForwardResvPair}`: `IsForwardEqualizedPair`,
  `Connected.isForwardEqualizedPair_iff_dist`, `isForwardEqualizedPair_univ_right`, `fig1Graph`,
  `fig1Graph_forwardEqualizedPair`, `fig1Graph_not_forwardEqualizedPair`.
- `\label{disteqGenralcond}`: `coronaLiftPair`, `isDistanceEqualizerSet_coronaLiftPair_iff`.
- `\label{structHindep}` & `\label{fig:C3xP2}`:
  `exists_optimal_fiber_uniform_distanceEqualizerSet`, `eq_coronaLiftPair_of_fiber_uniform`,
  `ncard_eq_of_fiber_uniform`, `c3CoronaP2_nonuniform_optimal`.
- Order-invariance proposition (lines 456--470): `equidistantDim_corona_eq_of_card_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2602_23884

open SimpleGraph

section CoronaSets

variable {V W : Type*}

/-! ### 1. Single-Vertex Base Remark and Lower Bound -/

/-- When the base vertex type `V` is a nonempty subsingleton and `W` is nonempty, the unique base
vertex is universal in `G.corona H`, so `(G.corona H).equidistantDim = 1`. -/
theorem equidistantDim_corona_of_subsingleton [Subsingleton V] [Nonempty V] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) : (G.corona H).equidistantDim = 1 := by
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨w⟩ := ‹Nonempty W›
  have hnt : Nontrivial (V ⊕ (V × W)) := ⟨⟨Sum.inl v, Sum.inr (v, w), Sum.inl_ne_inr⟩⟩
  have huniv : (G.corona H).IsUniversal (Sum.inl v) := by
    rintro (u | ⟨u, z⟩) hne
    · exact absurd (congrArg Sum.inl (Subsingleton.elim v u)) hne
    · exact corona_adj_inl_inr.mpr (Subsingleton.elim v u)
  exact huniv.equidistantDim_eq_one

private lemma edist_corona_add_one_ne_self {G : SimpleGraph V} (hG : G.Connected)
    (u v : V) : G.edist u v ≠ G.edist u v + 1 := by
  rw [← (hG u v).coe_dist_eq_edist]
  intro h
  have hnat : G.dist u v = G.dist u v + 1 := by exact_mod_cast h
  omega

private lemma edist_corona_add_one_ne_add_two {G : SimpleGraph V} (hG : G.Connected)
    (u v : V) : G.edist u v + 1 ≠ G.edist u v + 2 := by
  rw [← (hG u v).coe_dist_eq_edist]
  intro h
  have hnat : G.dist u v + 1 = G.dist u v + 2 := by exact_mod_cast h
  omega

/-- If `G` is connected and `W` is nonempty, then every distance-equalizer set `S` of
`G.corona H` meets the closed neighborhood lift `coronaLiftSet W {v}` at each `v : V`. -/
theorem inter_coronaLiftSet_singleton_nonempty [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.Connected)
    {S : Set (V ⊕ (V × W))} (hS : (G.corona H).IsDistanceEqualizerSet S) (v : V) :
    (S ∩ coronaLiftSet W {v}).Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty, Set.eq_empty_iff_forall_notMem] at hemp
  obtain ⟨w⟩ := ‹Nonempty W›
  have hv_notin : Sum.inl v ∉ S := fun h ↦
    hemp (Sum.inl v) ⟨h, (mem_coronaLiftSet_inl W).mpr rfl⟩
  have hvw_notin : Sum.inr (v, w) ∉ S := fun h ↦
    hemp (Sum.inr (v, w)) ⟨h, (mem_coronaLiftSet_inr W).mpr rfl⟩
  obtain ⟨x, hxS, hxbis⟩ := hS hv_notin hvw_notin Sum.inl_ne_inr
  have hx_not : x ∉ coronaLiftSet W ({v} : Set V) := fun h ↦ hemp x ⟨hxS, h⟩
  rcases x with u | ⟨u, z⟩
  · have hdist : G.edist u v = G.edist u v + 1 := by
      simpa [mem_bisector_iff, edist_corona_inl_inl, edist_corona_inl_inr] using hxbis
    exact edist_corona_add_one_ne_self hG u v hdist
  · have huv : u ≠ v := by simpa [mem_coronaLiftSet_inr] using hx_not
    have hdist : G.edist u v + 1 = G.edist u v + 2 := by
      simpa [mem_bisector_iff, edist_corona_inr_inl, edist_corona_inr_inr_of_ne G H huv]
        using hxbis
    exact edist_corona_add_one_ne_add_two hG u v hdist

/-- For a connected finite graph `G` and nonempty type `W`, the equidistant dimension of
`G.corona H` is at least `Fintype.card V`. -/
theorem card_le_equidistantDim_corona [Fintype V] [Nonempty W]
    {G : SimpleGraph V} (hG : G.Connected) (H : SimpleGraph W) :
    (Fintype.card V : ℕ∞) ≤ (G.corona H).equidistantDim := by
  obtain ⟨S, hScard, hS⟩ := (G.corona H).equidistantDim_exists
  rw [← hScard]
  let f : V → V ⊕ (V × W) := fun v ↦ (inter_coronaLiftSet_singleton_nonempty hG hS v).choose
  have hf_mem : ∀ v : V, f v ∈ S ∧ f v ∈ coronaLiftSet W ({v} : Set V) := fun v ↦
    (inter_coronaLiftSet_singleton_nonempty hG hS v).choose_spec
  have hf_inj : Function.Injective f := by
    intro u v huv
    have hu := (hf_mem u).2
    have hv := (hf_mem v).2
    rw [huv] at hu
    rcases hfx : f v with a | ⟨a, w⟩
    · rw [hfx, mem_coronaLiftSet_inl, Set.mem_singleton_iff] at hu hv
      exact hu.symm.trans hv
    · rw [hfx, mem_coronaLiftSet_inr, Set.mem_singleton_iff] at hu hv
      exact hu.symm.trans hv
  have hsub : f '' Set.univ ⊆ S := by
    rintro _ ⟨v, -, rfl⟩
    exact (hf_mem v).1
  calc (Fintype.card V : ℕ∞)
      = (Set.univ : Set V).encard := by rw [Set.encard_univ, ENat.card_eq_coe_fintype_card]
    _ = (f '' Set.univ).encard := (hf_inj.encard_image Set.univ).symm
    _ ≤ S.encard := Set.encard_le_encard hsub

/-! ### 2. Bisector Characterization on Corona Products and Empty-Bisector Constraints -/

private lemma edist_add_two_le_two_iff {x : ℕ∞} : x + 2 ≤ 2 ↔ x = 0 := by
  cases x with
  | top => simp
  | coe n =>
    norm_cast
    omega

private lemma edist_add_one_eq_iff {x y : ℕ∞} : x + 1 = y + 1 ↔ x = y := by
  cases x with
  | top => cases y <;> simp [eq_comm]
  | coe a =>
    cases y with
    | top => simp
    | coe b => norm_cast; omega

private lemma edist_add_two_eq_iff {x y : ℕ∞} : x + 2 = y + 2 ↔ x = y := by
  cases x with
  | top => cases y <;> simp [eq_comm]
  | coe a =>
    cases y with
    | top => simp
    | coe b => norm_cast; omega

private lemma bisector_corona_inl_inl (G : SimpleGraph V) (H : SimpleGraph W) (u v : V) :
    (G.corona H).bisector (Sum.inl u) (Sum.inl v) = coronaLiftSet W (G.bisector u v) := by
  ext (a | ⟨a, w⟩)
  · simp [mem_bisector_iff, edist_corona_inl_inl]
  · simp only [mem_bisector_iff, edist_corona_inr_inl, mem_coronaLiftSet_inr]
    exact edist_add_one_eq_iff

private lemma bisector_corona_inr_inr_of_ne (G : SimpleGraph V) (H : SimpleGraph W)
    {u v : V} (huv : u ≠ v) (w₁ w₂ : W) :
    (G.corona H).bisector (Sum.inr (u, w₁)) (Sum.inr (v, w₂)) =
      coronaLiftSet W (G.bisector u v) := by
  ext (a | ⟨a, z⟩)
  · simp only [mem_bisector_iff, edist_corona_inl_inr, mem_coronaLiftSet_inl]
    exact edist_add_one_eq_iff
  · by_cases hau : a = u
    · subst hau
      simp only [mem_bisector_iff, edist_corona_inr_inr_same,
        edist_corona_inr_inr_of_ne G H huv, mem_coronaLiftSet_inr, edist_self]
      refine iff_of_false (fun h ↦ ?_) (fun h ↦ huv (edist_eq_zero_iff.mp h.symm))
      have hle : G.edist a v + 2 ≤ 2 := h ▸ min_le_right _ _
      exact huv (edist_eq_zero_iff.mp (edist_add_two_le_two_iff.mp hle))
    · by_cases hav : a = v
      · subst hav
        simp only [mem_bisector_iff, edist_corona_inr_inr_of_ne G H hau,
          edist_corona_inr_inr_same, mem_coronaLiftSet_inr, edist_self]
        refine iff_of_false (fun h ↦ ?_) (fun h ↦ huv (edist_eq_zero_iff.mp h).symm)
        have hle : G.edist a u + 2 ≤ 2 := h.symm ▸ min_le_right _ _
        exact hau (edist_eq_zero_iff.mp (edist_add_two_le_two_iff.mp hle))
      · simp only [mem_bisector_iff, edist_corona_inr_inr_of_ne G H hau,
          edist_corona_inr_inr_of_ne G H hav, mem_coronaLiftSet_inr]
        exact edist_add_two_eq_iff

/-- If `G` is connected and `u ≠ v` have empty bisector in `G`, then any distance-equalizer set
`S` of `G.corona H` contains at least one of `Sum.inl u` or `Sum.inl v`. -/
theorem mem_or_mem_of_bisector_eq_empty {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Connected) {S : Set (V ⊕ (V × W))} (hS : (G.corona H).IsDistanceEqualizerSet S)
    {u v : V} (hne : u ≠ v) (hbis : G.bisector u v = ∅) :
    Sum.inl u ∈ S ∨ Sum.inl v ∈ S := by
  by_contra hnot
  push Not at hnot
  obtain ⟨x, -, hxbis⟩ := hS hnot.1 hnot.2 (fun h ↦ hne (Sum.inl.inj h))
  rw [(hG.corona H).mem_bisector_iff_dist] at hxbis
  rcases x with a | ⟨a, w⟩
  · rw [hG.dist_corona_inl_inl, hG.dist_corona_inl_inl, ← hG.mem_bisector_iff_dist, hbis] at hxbis
    exact Set.notMem_empty a hxbis
  · rw [hG.dist_corona_inr_inl, hG.dist_corona_inr_inl, add_left_inj 1,
      ← hG.mem_bisector_iff_dist, hbis] at hxbis
    exact Set.notMem_empty a hxbis

/-- If `G` is connected and `u ≠ v` have empty bisector in `G`, then any distance-equalizer set
`S` of `G.corona H` contains the entire fiber over `u` or the entire fiber over `v`. -/
theorem fiber_subset_or_subset_of_bisector_eq_empty {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Connected) {S : Set (V ⊕ (V × W))} (hS : (G.corona H).IsDistanceEqualizerSet S)
    {u v : V} (hne : u ≠ v) (hbis : G.bisector u v = ∅) :
    (∀ w : W, Sum.inr (u, w) ∈ S) ∨ (∀ w : W, Sum.inr (v, w) ∈ S) := by
  by_contra hnot
  push Not at hnot
  obtain ⟨⟨w₁, hw₁⟩, ⟨w₂, hw₂⟩⟩ := hnot
  have hne' : (Sum.inr (u, w₁) : V ⊕ (V × W)) ≠ Sum.inr (v, w₂) := fun h ↦
    hne (Prod.mk.inj (Sum.inr.inj h)).1
  obtain ⟨x, -, hxbis⟩ := hS hw₁ hw₂ hne'
  rw [(hG.corona H).mem_bisector_iff_dist] at hxbis
  rcases x with a | ⟨a, z⟩
  · rw [hG.dist_corona_inl_inr, hG.dist_corona_inl_inr, add_left_inj 1,
      ← hG.mem_bisector_iff_dist, hbis] at hxbis
    exact Set.notMem_empty a hxbis
  · by_cases hau : a = u
    · subst hau
      rw [dist_corona_inr_inr_same, hG.dist_corona_inr_inr_of_ne H hne] at hxbis
      have hle : (min (H.edist z w₁) 2).toNat ≤ 2 := by
        cases hmin : min (H.edist z w₁) 2 with
        | top => simp
        | coe n =>
          have h2 : min (H.edist z w₁) 2 ≤ 2 := min_le_right _ _
          rw [hmin] at h2
          exact_mod_cast h2
      have hpos : 0 < G.dist a v := hG.pos_dist_of_ne hne
      omega
    · by_cases hav : a = v
      · subst hav
        rw [hG.dist_corona_inr_inr_of_ne H hau, dist_corona_inr_inr_same] at hxbis
        have hle : (min (H.edist z w₂) 2).toNat ≤ 2 := by
          cases hmin : min (H.edist z w₂) 2 with
          | top => simp
          | coe n =>
            have h2 : min (H.edist z w₂) 2 ≤ 2 := min_le_right _ _
            rw [hmin] at h2
            exact_mod_cast h2
        have hpos : 0 < G.dist a u := hG.pos_dist_of_ne hau
        omega
      · rw [hG.dist_corona_inr_inr_of_ne H hau, hG.dist_corona_inr_inr_of_ne H hav,
          add_left_inj 2, ← hG.mem_bisector_iff_dist, hbis] at hxbis
        exact Set.notMem_empty a hxbis

/-! ### 3. Base Slice, Fiber Support, and Empty-Bisector Vertex Covers -/

/-- The base slice `baseSlice W S` (`L(S)`): the set of base vertices `v` with `Sum.inl v ∈ S`. -/
def baseSlice (W : Type*) (S : Set (V ⊕ (V × W))) : Set V := Sum.inl ⁻¹' S

/-- Definitional expansion of `baseSlice`. -/
lemma baseSlice_def (W : Type*) (S : Set (V ⊕ (V × W))) :
    baseSlice W S = Sum.inl ⁻¹' S := rfl

@[simp, grind =] lemma mem_baseSlice_iff {S : Set (V ⊕ (V × W))} {v : V} :
    v ∈ baseSlice W S ↔ Sum.inl v ∈ S := Iff.rfl

/-- The fiber support `fiberSupport W S` (`U(S)`): the set of base vertices `v` whose fiber meets
`S`. -/
def fiberSupport (W : Type*) (S : Set (V ⊕ (V × W))) : Set V :=
  {v : V | ∃ w : W, Sum.inr (v, w) ∈ S}

/-- Definitional expansion of `fiberSupport`. -/
lemma fiberSupport_def (W : Type*) (S : Set (V ⊕ (V × W))) :
    fiberSupport W S = {v : V | ∃ w : W, Sum.inr (v, w) ∈ S} := rfl

@[simp, grind =] lemma mem_fiberSupport_iff {S : Set (V ⊕ (V × W))} {v : V} :
    v ∈ fiberSupport W S ↔ ∃ w : W, Sum.inr (v, w) ∈ S := Iff.rfl

/-- For a connected graph `G`, the base slice `baseSlice W S` of any distance-equalizer set `S` of
`G.corona H` is a vertex cover of `G.emptyBisectorGraph`. -/
theorem isVertexCover_baseSlice_of_isDistanceEqualizerSet
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.Connected)
    {S : Set (V ⊕ (V × W))} (hS : (G.corona H).IsDistanceEqualizerSet S) :
    G.emptyBisectorGraph.IsVertexCover (baseSlice W S) := by
  intro u v hadj
  obtain ⟨hne, hbis⟩ := emptyBisectorGraph_adj.mp hadj
  exact mem_or_mem_of_bisector_eq_empty hG hS hne hbis

/-- For a connected graph `G` and nonempty `W`, the fiber support `fiberSupport W S` of any
distance-equalizer set `S` of `G.corona H` is a vertex cover of `G.emptyBisectorGraph`. -/
theorem isVertexCover_fiberSupport_of_isDistanceEqualizerSet [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.Connected)
    {S : Set (V ⊕ (V × W))} (hS : (G.corona H).IsDistanceEqualizerSet S) :
    G.emptyBisectorGraph.IsVertexCover (fiberSupport W S) := by
  intro u v hadj
  obtain ⟨hne, hbis⟩ := emptyBisectorGraph_adj.mp hadj
  obtain ⟨w₀⟩ := ‹Nonempty W›
  rcases fiber_subset_or_subset_of_bisector_eq_empty hG hS hne hbis with hu | hv
  · exact Or.inl ⟨w₀, hu w₀⟩
  · exact Or.inr ⟨w₀, hv w₀⟩

/-- For a connected graph `G` and nonempty `W`, the base slice and fiber support of any
distance-equalizer set `S` of `G.corona H` cover `Set.univ`. -/
theorem baseSlice_union_fiberSupport_eq_univ [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.Connected)
    {S : Set (V ⊕ (V × W))} (hS : (G.corona H).IsDistanceEqualizerSet S) :
    baseSlice W S ∪ fiberSupport W S = Set.univ := by
  refine Set.eq_univ_iff_forall.mpr fun v ↦ ?_
  obtain ⟨x, hxS, hxv⟩ := inter_coronaLiftSet_singleton_nonempty hG hS v
  rcases x with u | ⟨u, w⟩
  · rw [mem_coronaLiftSet_inl, Set.mem_singleton_iff] at hxv
    exact Or.inl (hxv ▸ hxS)
  · rw [mem_coronaLiftSet_inr, Set.mem_singleton_iff] at hxv
    exact Or.inr ⟨w, hxv ▸ hxS⟩

/-! ### 4. Forward-Equalized Pairs and Concrete Asymmetry Witness -/

/-- A pair `(X, Y)` of subsets of `V` is a **forward-equalized pair** of `G` if `X ∪ Y = Set.univ`
and for every `u ∈ X \ Y` and `v ∈ Y \ X`, there exists `w : V` with
`G.edist w u = G.edist w v + 1`. -/
def IsForwardEqualizedPair (G : SimpleGraph V) (X Y : Set V) : Prop :=
  X ∪ Y = Set.univ ∧ ∀ ⦃u v : V⦄, u ∈ X \ Y → v ∈ Y \ X → ∃ w : V, G.edist w u = G.edist w v + 1

/-- Definitional expansion of `IsForwardEqualizedPair`. -/
lemma isForwardEqualizedPair_def (G : SimpleGraph V) (X Y : Set V) :
    IsForwardEqualizedPair G X Y =
      (X ∪ Y = Set.univ ∧
        ∀ ⦃u v : V⦄, u ∈ X \ Y → v ∈ Y \ X → ∃ w : V, G.edist w u = G.edist w v + 1) := rfl

@[grind =] lemma isForwardEqualizedPair_iff {G : SimpleGraph V} {X Y : Set V} :
    IsForwardEqualizedPair G X Y ↔
      X ∪ Y = Set.univ ∧
        ∀ ⦃u v : V⦄, u ∈ X \ Y → v ∈ Y \ X → ∃ w : V, G.edist w u = G.edist w v + 1 := Iff.rfl

/-- On a connected graph, `IsForwardEqualizedPair` can be expressed using `ℕ`-valued `G.dist`. -/
theorem Connected.isForwardEqualizedPair_iff_dist {G : SimpleGraph V} (hG : G.Connected)
    (X Y : Set V) : IsForwardEqualizedPair G X Y ↔
      X ∪ Y = Set.univ ∧
        ∀ ⦃u v : V⦄, u ∈ X \ Y → v ∈ Y \ X → ∃ w : V, G.dist w u = G.dist w v + 1 := by
  refine and_congr_right fun _ ↦
    forall₄_congr fun u v _ _ ↦ exists_congr fun w ↦ ?_
  rw [← (hG w u).coe_dist_eq_edist, ← (hG w v).coe_dist_eq_edist, ← Nat.cast_one,
    ← Nat.cast_add, Nat.cast_inj]

/-- Pairing any subset `X` with `Set.univ` always yields a forward-equalized pair. -/
theorem isForwardEqualizedPair_univ_right (G : SimpleGraph V) (X : Set V) :
    IsForwardEqualizedPair G X Set.univ := by
  refine ⟨Set.union_univ X, fun _ _ hu _ ↦ ?_⟩
  simp at hu

/-- The 6-vertex graph (vertices `1..6` shifted to `0..5`) with edges
`{0-1, 0-2, 0-3, 1-2, 1-3, 2-3, 2-4, 2-5}` illustrating asymmetry of forward-equalized pairs. -/
def fig1Graph : SimpleGraph (Fin 6) where
  Adj u v :=
    (min u v = 0 ∧ (max u v = 1 ∨ max u v = 2 ∨ max u v = 3)) ∨
    (min u v = 1 ∧ (max u v = 2 ∨ max u v = 3)) ∨
    (min u v = 2 ∧ (max u v = 3 ∨ max u v = 4 ∨ max u v = 5))
  symm := ⟨fun u v h ↦ by simpa [min_comm, max_comm] using h⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp at h⟩

/-- Adjacency characterization of `fig1Graph`. -/
lemma fig1Graph_adj (u v : Fin 6) :
    fig1Graph.Adj u v ↔
      (min u v = 0 ∧ (max u v = 1 ∨ max u v = 2 ∨ max u v = 3)) ∨
      (min u v = 1 ∧ (max u v = 2 ∨ max u v = 3)) ∨
      (min u v = 2 ∧ (max u v = 3 ∨ max u v = 4 ∨ max u v = 5)) := Iff.rfl

/-- Adjacency in `fig1Graph` is decidable. -/
instance instDecidableRelFig1GraphAdj : DecidableRel fig1Graph.Adj := fun u v ↦
  decidable_of_iff' _ (fig1Graph_adj u v)

private lemma fig1Graph_adj_two_of_ne {x : Fin 6} (hx : x ≠ 2) : fig1Graph.Adj 2 x := by
  fin_cases x <;> first | exact (hx rfl).elim | decide

private lemma fig1Graph_edist_eq_two {u v : Fin 6} (hne : u ≠ v) (hnadj : ¬ fig1Graph.Adj u v) :
    fig1Graph.edist u v = 2 := by
  have hu2 : u ≠ 2 := fun h ↦ hnadj (h ▸ fig1Graph_adj_two_of_ne (h ▸ hne.symm))
  have hv2 : v ≠ 2 := fun h ↦ hnadj ((h ▸ fig1Graph_adj_two_of_ne (h ▸ hne)).symm)
  exact edist_eq_two_iff.mpr ⟨hne, hnadj, ⟨2, (fig1Graph_adj_two_of_ne hu2).symm,
    (fig1Graph_adj_two_of_ne hv2).symm⟩⟩

/-- In `fig1Graph`, `({0, 1, 2, 4, 5}, {0, 1, 2, 3})` is a forward-equalized pair. -/
theorem fig1Graph_forwardEqualizedPair :
    IsForwardEqualizedPair fig1Graph {0, 1, 2, 4, 5} {0, 1, 2, 3} := by
  refine ⟨by ext x; fin_cases x <;> simp, fun u v hu hv ↦ ?_⟩
  have huv : (u = 4 ∨ u = 5) ∧ v = 3 := by
    revert hu hv; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    fin_cases u <;> fin_cases v <;> simp
  refine ⟨0, ?_⟩
  have h03 : fig1Graph.edist 0 3 = 1 := edist_eq_one_iff_adj.mpr (by decide)
  rcases huv with ⟨rfl | rfl, rfl⟩
  · rw [h03, fig1Graph_edist_eq_two (by decide) (by decide)]; rfl
  · rw [h03, fig1Graph_edist_eq_two (by decide) (by decide)]; rfl

/-- In `fig1Graph`, the swapped pair `({0, 1, 2, 3}, {0, 1, 2, 4, 5})` is not forward-equalized. -/
theorem fig1Graph_not_forwardEqualizedPair :
    ¬ IsForwardEqualizedPair fig1Graph {0, 1, 2, 3} {0, 1, 2, 4, 5} := by
  intro ⟨_, hfwd⟩
  obtain ⟨w, hw⟩ := hfwd (u := 3) (v := 4) (by simp) (by simp)
  fin_cases w <;> dsimp at hw
  · rw [edist_eq_one_iff_adj.mpr (by decide : fig1Graph.Adj 0 3),
      fig1Graph_edist_eq_two (by decide) (by decide)] at hw
    cases hw
  · rw [edist_eq_one_iff_adj.mpr (by decide : fig1Graph.Adj 1 3),
      fig1Graph_edist_eq_two (by decide) (by decide)] at hw
    cases hw
  · rw [edist_eq_one_iff_adj.mpr (by decide : fig1Graph.Adj 2 3),
      edist_eq_one_iff_adj.mpr (by decide : fig1Graph.Adj 2 4)] at hw
    cases hw
  · rw [edist_self, fig1Graph_edist_eq_two (by decide) (by decide)] at hw
    cases hw
  · rw [fig1Graph_edist_eq_two (by decide) (by decide), edist_self] at hw
    cases hw
  · rw [fig1Graph_edist_eq_two (by decide) (by decide),
      fig1Graph_edist_eq_two (by decide) (by decide)] at hw
    cases hw

/-! ### 5. Characterization of Lifted Pairs `coronaLiftPair W X Y` -/

/-- The lifted vertex subset `coronaLiftPair W X Y` in `V ⊕ (V × W)` placing `Y` on the base and
full fibers `X ×ˢ Set.univ` on the corona copies. -/
def coronaLiftPair (W : Type*) (X Y : Set V) : Set (V ⊕ (V × W)) :=
  Sum.inl '' Y ∪ Sum.inr '' (X ×ˢ Set.univ)

/-- Definitional expansion of `coronaLiftPair`. -/
lemma coronaLiftPair_def (W : Type*) (X Y : Set V) :
    coronaLiftPair W X Y = Sum.inl '' Y ∪ Sum.inr '' (X ×ˢ Set.univ) := rfl

@[simp, grind =] lemma mem_coronaLiftPair_inl {X Y : Set V} {u : V} :
    Sum.inl u ∈ coronaLiftPair W X Y ↔ u ∈ Y := by
  simp [coronaLiftPair]

@[simp, grind =] lemma mem_coronaLiftPair_inr {X Y : Set V} {p : V × W} :
    Sum.inr p ∈ coronaLiftPair W X Y ↔ p.1 ∈ X := by
  simp [coronaLiftPair]

/-- The base slice of `coronaLiftPair W X Y` is `Y`. -/
theorem baseSlice_coronaLiftPair (X Y : Set V) :
    baseSlice W (coronaLiftPair W X Y) = Y := by
  ext v; simp

/-- When `W` is nonempty, the fiber support of `coronaLiftPair W X Y` is `X`. -/
theorem fiberSupport_coronaLiftPair [Nonempty W] (X Y : Set V) :
    fiberSupport W (coronaLiftPair W X Y) = X := by
  ext v; simp

/-- Cardinality (`ncard`) of `coronaLiftPair W X Y` for finite `V` and `W`. -/
theorem ncard_coronaLiftPair [Finite V] [Finite W] (X Y : Set V) :
    (coronaLiftPair W X Y).ncard = X.ncard * Nat.card W + Y.ncard := by
  rw [coronaLiftPair_def]
  have hdisj : Disjoint (Sum.inl '' Y : Set (V ⊕ (V × W)))
      (Sum.inr '' (X ×ˢ (Set.univ : Set W))) := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, _, rfl⟩ ⟨_, _, h⟩
    exact Sum.inl_ne_inr h.symm
  rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective Y Sum.inl_injective,
    Set.ncard_image_of_injective _ Sum.inr_injective,
    Set.ncard_prod, Set.ncard_univ, add_comm]

/-- Extended cardinality (`encard`) of `coronaLiftPair W X Y` for finite `V` and `W`. -/
theorem encard_coronaLiftPair [Finite V] [Finite W] (X Y : Set V) :
    (coronaLiftPair W X Y).encard = X.encard * (Nat.card W : ℕ∞) + Y.encard := by
  rw [← (Set.toFinite (coronaLiftPair W X Y)).cast_ncard_eq, ncard_coronaLiftPair,
    ← (Set.toFinite X).cast_ncard_eq, ← (Set.toFinite Y).cast_ncard_eq]
  push_cast
  rfl

private lemma coronaLiftPair_inter_liftSet_nonempty [Nonempty W] {X Y : Set V}
    (hXY : X ∪ Y = Set.univ) (k : V) :
    (coronaLiftPair W X Y ∩ coronaLiftSet W {k}).Nonempty := by
  have hk : k ∈ X ∪ Y := hXY.symm ▸ Set.mem_univ k
  rcases hk with hkX | hkY
  · obtain ⟨w₀⟩ := ‹Nonempty W›
    exact ⟨Sum.inr (k, w₀), mem_coronaLiftPair_inr.mpr hkX, (mem_coronaLiftSet_inr W).mpr rfl⟩
  · exact ⟨Sum.inl k, mem_coronaLiftPair_inl.mpr hkY, (mem_coronaLiftSet_inl W).mpr rfl⟩

private lemma exists_bisector_mem_of_not_mem_vertexCover {G : SimpleGraph V} {C : Set V}
    (hC : G.emptyBisectorGraph.IsVertexCover C) {u v : V} (hu : u ∉ C) (hv : v ∉ C)
    (huv : u ≠ v) : (G.bisector u v).Nonempty := by
  have hnadj : ¬ G.emptyBisectorGraph.Adj u v := fun hadj ↦
    (hC hadj).elim hu hv
  rw [emptyBisectorGraph_adj, not_and] at hnadj
  exact Set.nonempty_iff_ne_empty.mpr (hnadj huv)

private lemma mem_bisector_corona_inl_inr_of_edist_eq_add_one [Nonempty W] {G : SimpleGraph V}
    {H : SimpleGraph W} {u v k : V} {w₂ : W} (hdist : G.edist k u = G.edist k v + 1)
    {X Y : Set V} (hXY : X ∪ Y = Set.univ) (hvX : v ∉ X) :
    (coronaLiftPair W X Y ∩
      (G.corona H).bisector (Sum.inl u) (Sum.inr (v, w₂))).Nonempty := by
  by_cases hkY : k ∈ Y
  · refine ⟨Sum.inl k, mem_coronaLiftPair_inl.mpr hkY, ?_⟩
    rw [mem_bisector_iff, edist_corona_inl_inl, edist_corona_inl_inr, hdist]
  · have hkX : k ∈ X := ((Set.mem_union _ _ _).mp (hXY.symm ▸ Set.mem_univ k)).elim
      id (fun h ↦ (hkY h).elim)
    have hkv : k ≠ v := fun h ↦ hvX (h ▸ hkX)
    obtain ⟨w₀⟩ := ‹Nonempty W›
    refine ⟨Sum.inr (k, w₀), mem_coronaLiftPair_inr.mpr hkX, ?_⟩
    rw [mem_bisector_iff, edist_corona_inr_inl, edist_corona_inr_inr_of_ne G H hkv,
      hdist, add_assoc, one_add_one_eq_two]

/-- For a connected graph `G`, nonempty `W`, and vertex covers `X, Y` of `G.emptyBisectorGraph`,
the lifted set `coronaLiftPair W X Y` is a distance-equalizer set of `G.corona H` if and only if
`(X, Y)` is a forward-equalized pair of `G`. -/
theorem isDistanceEqualizerSet_coronaLiftPair_iff [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.Connected)
    {X Y : Set V} (hX : G.emptyBisectorGraph.IsVertexCover X)
    (hY : G.emptyBisectorGraph.IsVertexCover Y) :
    (G.corona H).IsDistanceEqualizerSet (coronaLiftPair W X Y) ↔
      IsForwardEqualizedPair G X Y := by
  refine ⟨fun hS ↦ ⟨?_, fun u v hu hv ↦ ?_⟩, fun ⟨hXY, hfwd⟩ x y hx hy hxy ↦ ?_⟩
  · have hunion := baseSlice_union_fiberSupport_eq_univ hG hS
    rw [baseSlice_coronaLiftPair, fiberSupport_coronaLiftPair, Set.union_comm] at hunion
    exact hunion
  · obtain ⟨w₀⟩ := ‹Nonempty W›
    have hu_not : Sum.inl u ∉ coronaLiftPair W X Y := by simp [hu.2]
    have hv_not : Sum.inr (v, w₀) ∉ coronaLiftPair W X Y := by simp [hv.2]
    obtain ⟨z, hzS, hzbis⟩ := hS hu_not hv_not Sum.inl_ne_inr
    rcases z with a | ⟨a, w₁⟩
    · refine ⟨a, ?_⟩
      simpa [mem_bisector_iff, edist_corona_inl_inl, edist_corona_inl_inr] using hzbis
    · have haX : a ∈ X := mem_coronaLiftPair_inr.mp hzS
      have hav : a ≠ v := fun h ↦ hv.2 (h ▸ haX)
      rw [mem_bisector_iff, edist_corona_inr_inl, edist_corona_inr_inr_of_ne G H hav,
        ← (hG a u).coe_dist_eq_edist, ← (hG a v).coe_dist_eq_edist] at hzbis
      have hnat : G.dist a u + 1 = G.dist a v + 2 := by exact_mod_cast hzbis
      refine ⟨a, ?_⟩
      rw [← (hG a u).coe_dist_eq_edist, ← (hG a v).coe_dist_eq_edist]
      exact_mod_cast (by omega : G.dist a u = G.dist a v + 1)
  · rcases x with u | ⟨u, w₁⟩ <;> rcases y with v | ⟨v, w₂⟩
    · have huY : u ∉ Y := fun h ↦ hx (mem_coronaLiftPair_inl.mpr h)
      have hvY : v ∉ Y := fun h ↦ hy (mem_coronaLiftPair_inl.mpr h)
      have huv : u ≠ v := fun h ↦ hxy (congrArg Sum.inl h)
      obtain ⟨k, hk⟩ := exists_bisector_mem_of_not_mem_vertexCover hY huY hvY huv
      obtain ⟨z, hzS, hzk⟩ := coronaLiftPair_inter_liftSet_nonempty (W := W) hXY k
      refine ⟨z, hzS, ?_⟩
      rw [bisector_corona_inl_inl]
      rcases z with a | ⟨a, w⟩
      · rw [mem_coronaLiftSet_inl, Set.mem_singleton_iff] at hzk
        exact (mem_coronaLiftSet_inl W).mpr (hzk ▸ hk)
      · rw [mem_coronaLiftSet_inr, Set.mem_singleton_iff] at hzk
        exact (mem_coronaLiftSet_inr W).mpr (hzk ▸ hk)
    · have huY : u ∉ Y := fun h ↦ hx (mem_coronaLiftPair_inl.mpr h)
      have hvX : v ∉ X := fun h ↦ hy (mem_coronaLiftPair_inr.mpr h)
      have huX : u ∈ X := ((Set.mem_union _ _ _).mp (hXY.symm ▸ Set.mem_univ u)).elim
        id (fun h ↦ (huY h).elim)
      have hvY : v ∈ Y := ((Set.mem_union _ _ _).mp (hXY.symm ▸ Set.mem_univ v)).elim
        (fun h ↦ (hvX h).elim) id
      obtain ⟨k, hk⟩ := hfwd ⟨huX, huY⟩ ⟨hvY, hvX⟩
      exact mem_bisector_corona_inl_inr_of_edist_eq_add_one hk hXY hvX
    · have huX : u ∉ X := fun h ↦ hx (mem_coronaLiftPair_inr.mpr h)
      have hvY : v ∉ Y := fun h ↦ hy (mem_coronaLiftPair_inl.mpr h)
      have huY : u ∈ Y := ((Set.mem_union _ _ _).mp (hXY.symm ▸ Set.mem_univ u)).elim
        (fun h ↦ (huX h).elim) id
      have hvX : v ∈ X := ((Set.mem_union _ _ _).mp (hXY.symm ▸ Set.mem_univ v)).elim
        id (fun h ↦ (hvY h).elim)
      obtain ⟨k, hk⟩ := hfwd ⟨hvX, hvY⟩ ⟨huY, huX⟩
      rw [bisector_comm]
      exact mem_bisector_corona_inl_inr_of_edist_eq_add_one hk hXY huX
    · have huX : u ∉ X := fun h ↦ hx (mem_coronaLiftPair_inr.mpr h)
      have hvX : v ∉ X := fun h ↦ hy (mem_coronaLiftPair_inr.mpr h)
      by_cases huv : u = v
      · subst huv
        have huY : u ∈ Y := ((Set.mem_union _ _ _).mp (hXY.symm ▸ Set.mem_univ u)).elim
          (fun h ↦ (huX h).elim) id
        refine ⟨Sum.inl u, mem_coronaLiftPair_inl.mpr huY, ?_⟩
        rw [mem_bisector_iff, edist_corona_inl_inr, edist_corona_inl_inr]
      · obtain ⟨k, hk⟩ := exists_bisector_mem_of_not_mem_vertexCover hX huX hvX huv
        obtain ⟨z, hzS, hzk⟩ := coronaLiftPair_inter_liftSet_nonempty (W := W) hXY k
        refine ⟨z, hzS, ?_⟩
        rw [bisector_corona_inr_inr_of_ne G H huv]
        rcases z with a | ⟨a, w⟩
        · rw [mem_coronaLiftSet_inl, Set.mem_singleton_iff] at hzk
          exact (mem_coronaLiftSet_inl W).mpr (hzk ▸ hk)
        · rw [mem_coronaLiftSet_inr, Set.mem_singleton_iff] at hzk
          exact (mem_coronaLiftSet_inr W).mpr (hzk ▸ hk)

/-! ### 6. Fiber-Uniform Optimal Distance-Equalizer Sets and Non-Uniform Witness -/

private lemma edist_corona_inl_add_one_of_not_mem_fiber (G : SimpleGraph V) (H : SimpleGraph W)
    (i : V) (u : W) :
    ∀ x : V ⊕ (V × W), (∀ w : W, x ≠ Sum.inr (i, w)) →
      (G.corona H).edist (Sum.inr (i, u)) x = (G.corona H).edist (Sum.inl i) x + 1
  | .inl _, _ => by rw [edist_corona_inr_inl, edist_corona_inl_inl]
  | .inr (a, z), hx => by
    have hai : i ≠ a := fun h ↦ hx z (by rw [h])
    rw [edist_corona_inr_inr_of_ne G H hai, edist_corona_inl_inr, add_assoc, one_add_one_eq_two]

private lemma edist_corona_inr_indep_of_not_mem_fiber (G : SimpleGraph V) (H : SimpleGraph W)
    (i : V) (w₁ w₂ : W) :
    ∀ z : V ⊕ (V × W), (∀ w : W, z ≠ Sum.inr (i, w)) →
      (G.corona H).edist z (Sum.inr (i, w₁)) = (G.corona H).edist z (Sum.inr (i, w₂))
  | .inl _, _ => by rw [edist_corona_inl_inr, edist_corona_inl_inr]
  | .inr (a, wz), hz => by
    have hai : a ≠ i := fun h ↦ hz wz (by rw [h])
    rw [edist_corona_inr_inr_of_ne G H hai, edist_corona_inr_inr_of_ne G H hai]

private lemma swap_fiber_isDistanceEqualizerSet [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.Connected) {S : Finset (V ⊕ (V × W))}
    (hS : (G.corona H).IsDistanceEqualizerSet (S : Set _))
    {i : V} (u : W) {w₀ : W} (hw₀S : Sum.inr (i, w₀) ∉ S) :
    (G.corona H).IsDistanceEqualizerSet
      ((insert (Sum.inl i) (S.erase (Sum.inr (i, u))) : Finset _) : Set _) := by
  let S' : Finset (V ⊕ (V × W)) := insert (Sum.inl i) (S.erase (Sum.inr (i, u)))
  have hiS' : Sum.inl i ∈ S' := Finset.mem_insert_self _ _
  have hsub : ∀ z : V ⊕ (V × W), z ∈ S → z ≠ Sum.inr (i, u) → z ∈ S' := fun z hzS hzu ↦
    Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hzu, hzS⟩)
  intro x y hxS' hyS' hxy
  have hx_inl : x ≠ Sum.inl i := fun h ↦ by rw [h] at hxS'; exact hxS' hiS'
  have hy_inl : y ≠ Sum.inl i := fun h ↦ by rw [h] at hyS'; exact hyS' hiS'
  by_cases hxf : ∃ wx : W, x = Sum.inr (i, wx) <;>
    by_cases hyf : ∃ wy : W, y = Sum.inr (i, wy)
  · obtain ⟨wx, rfl⟩ := hxf
    obtain ⟨wy, rfl⟩ := hyf
    refine ⟨Sum.inl i, hiS', ?_⟩
    rw [mem_bisector_iff, edist_corona_inl_inr, edist_corona_inl_inr]
  · obtain ⟨wx, rfl⟩ := hxf
    push Not at hyf
    have hyS : y ∉ (S : Set _) := fun h ↦ hyS' (hsub y h (fun heq ↦ hyf u heq))
    have hy_dist_ne : (G.corona H).edist (Sum.inl i) y ≠ 0 :=
      edist_eq_zero_iff.not.mpr hy_inl.symm
    by_cases hy1 : (G.corona H).edist (Sum.inl i) y = 1
    · refine ⟨Sum.inl i, hiS', ?_⟩
      rw [mem_bisector_iff, edist_corona_inl_inr, edist_self, zero_add, hy1]
    · have hge2 : (2 : ℕ∞) ≤ (G.corona H).edist (Sum.inl i) y := by
        have hgt1 : (1 : ℕ∞) < (G.corona H).edist (Sum.inl i) y :=
          lt_of_le_of_ne (Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hy_dist_ne))
            (Ne.symm hy1)
        exact le_of_eq_of_le one_add_one_eq_two.symm (Order.add_one_le_of_lt hgt1)
      have hw₀_set : (Sum.inr (i, w₀) : V ⊕ (V × W)) ∉ (S : Set (V ⊕ (V × W))) := by
        simpa using hw₀S
      have hne' : (Sum.inr (i, w₀) : V ⊕ (V × W)) ≠ y := fun h ↦ hyf w₀ h.symm
      obtain ⟨z, hzS, hzbis⟩ := hS hw₀_set hyS hne'
      have hzf : ∀ w : W, z ≠ Sum.inr (i, w) := by
        rintro w rfl
        have hz1 : (G.corona H).edist (Sum.inr (i, w)) (Sum.inr (i, w₀)) ≤ 2 := by
          rw [edist_corona_inr_inr_same]; exact min_le_right _ _
        have hz2 : (3 : ℕ∞) ≤ (G.corona H).edist (Sum.inr (i, w)) y := by
          rw [edist_corona_inl_add_one_of_not_mem_fiber G H i w y hyf]
          calc (3 : ℕ∞) = 2 + 1 := by norm_num
            _ ≤ (G.corona H).edist (Sum.inl i) y + 1 := add_le_add hge2 le_rfl
        rw [mem_bisector_iff] at hzbis
        have h32 : (3 : ℕ∞) ≤ 2 := (hz2.trans_eq hzbis.symm).trans hz1
        cases h32.not_gt (by norm_num)
      refine ⟨z, hsub z hzS (hzf u), ?_⟩
      rw [mem_bisector_iff] at hzbis ⊢
      rwa [edist_corona_inr_indep_of_not_mem_fiber G H i wx w₀ z hzf]
  · obtain ⟨wy, rfl⟩ := hyf
    push Not at hxf
    have hxS : x ∉ (S : Set _) := fun h ↦ hxS' (hsub x h (fun heq ↦ hxf u heq))
    have hx_dist_ne : (G.corona H).edist (Sum.inl i) x ≠ 0 :=
      edist_eq_zero_iff.not.mpr hx_inl.symm
    by_cases hx1 : (G.corona H).edist (Sum.inl i) x = 1
    · refine ⟨Sum.inl i, hiS', ?_⟩
      rw [mem_bisector_iff, edist_corona_inl_inr, edist_self, zero_add, hx1]
    · have hge2 : (2 : ℕ∞) ≤ (G.corona H).edist (Sum.inl i) x := by
        have hgt1 : (1 : ℕ∞) < (G.corona H).edist (Sum.inl i) x :=
          lt_of_le_of_ne (Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hx_dist_ne))
            (Ne.symm hx1)
        exact le_of_eq_of_le one_add_one_eq_two.symm (Order.add_one_le_of_lt hgt1)
      have hw₀_set : (Sum.inr (i, w₀) : V ⊕ (V × W)) ∉ (S : Set (V ⊕ (V × W))) := by
        simpa using hw₀S
      have hne' : x ≠ Sum.inr (i, w₀) := fun h ↦ hxf w₀ h
      obtain ⟨z, hzS, hzbis⟩ := hS hxS hw₀_set hne'
      have hzf : ∀ w : W, z ≠ Sum.inr (i, w) := by
        rintro w rfl
        have hz1 : (G.corona H).edist (Sum.inr (i, w)) (Sum.inr (i, w₀)) ≤ 2 := by
          rw [edist_corona_inr_inr_same]; exact min_le_right _ _
        have hz2 : (3 : ℕ∞) ≤ (G.corona H).edist (Sum.inr (i, w)) x := by
          rw [edist_corona_inl_add_one_of_not_mem_fiber G H i w x hxf]
          calc (3 : ℕ∞) = 2 + 1 := by norm_num
            _ ≤ (G.corona H).edist (Sum.inl i) x + 1 := add_le_add hge2 le_rfl
        rw [mem_bisector_iff] at hzbis
        have h32 : (3 : ℕ∞) ≤ 2 := (hz2.trans_eq hzbis).trans hz1
        cases h32.not_gt (by norm_num)
      refine ⟨z, hsub z hzS (hzf u), ?_⟩
      rw [mem_bisector_iff] at hzbis ⊢
      rwa [edist_corona_inr_indep_of_not_mem_fiber G H i wy w₀ z hzf]
  · push Not at hxf hyf
    have hxS : x ∉ (S : Set _) := fun h ↦ hxS' (hsub x h (fun heq ↦ hxf u heq))
    have hyS : y ∉ (S : Set _) := fun h ↦ hyS' (hsub y h (fun heq ↦ hyf u heq))
    obtain ⟨z, hzS, hzbis⟩ := hS hxS hyS hxy
    by_cases hzu : z = Sum.inr (i, u)
    · subst hzu
      refine ⟨Sum.inl i, hiS', ?_⟩
      rw [mem_bisector_iff, edist_corona_inl_add_one_of_not_mem_fiber G H i u x hxf,
        edist_corona_inl_add_one_of_not_mem_fiber G H i u y hyf] at hzbis
      have hc := hG.corona H
      rw [hc.mem_bisector_iff_dist]
      rw [← (hc (Sum.inl i) x).coe_dist_eq_edist,
        ← (hc (Sum.inl i) y).coe_dist_eq_edist] at hzbis
      have hnat : (G.corona H).dist (Sum.inl i) x + 1 =
          (G.corona H).dist (Sum.inl i) y + 1 := by exact_mod_cast hzbis
      omega
    · exact ⟨z, hsub z hzS hzu, hzbis⟩

/-- For finite `V, W` and connected `G`, there exists a minimum-cardinality distance-equalizer
set `S` of `G.corona H` which is fiber-uniform: every fiber `{v} × W` is either disjoint from `S`
or contained in `S`. -/
theorem exists_optimal_fiber_uniform_distanceEqualizerSet [Finite V] [Finite W]
    {G : SimpleGraph V} (hG : G.Connected) (H : SimpleGraph W) :
    ∃ S : Finset (V ⊕ (V × W)),
      (G.corona H).IsDistanceEqualizerSet (S : Set _) ∧
      (S.card : ℕ∞) = (G.corona H).equidistantDim ∧
      ∀ v : V, (∀ w : W, Sum.inr (v, w) ∉ S) ∨ (∀ w : W, Sum.inr (v, w) ∈ S) := by
  classical
  let P : ℕ → Prop := fun n ↦
    ∃ S : Finset (V ⊕ (V × W)),
      (G.corona H).IsDistanceEqualizerSet (S : Set _) ∧
      (S.card : ℕ∞) = (G.corona H).equidistantDim ∧
      (S.filter (fun x ↦ x.isRight = true)).card = n
  have hex : ∃ n, P n := by
    obtain ⟨S₀, hS₀_deq, hS₀_card⟩ :=
      exists_finset_isDistanceEqualizerSet_card_eq_equidistantDim (G.corona H)
    exact ⟨(S₀.filter (fun x ↦ x.isRight = true)).card, S₀, hS₀_deq, hS₀_card, rfl⟩
  let n₀ := Nat.find hex
  obtain ⟨S, hS_deq, hS_card, hS_cnt⟩ := Nat.find_spec hex
  refine ⟨S, hS_deq, hS_card, fun i ↦ ?_⟩
  by_contra hnot
  push Not at hnot
  obtain ⟨⟨u, huS⟩, ⟨w₀, hw₀S⟩⟩ := hnot
  let S' : Finset (V ⊕ (V × W)) := insert (Sum.inl i) (S.erase (Sum.inr (i, u)))
  have hS'_deq : (G.corona H).IsDistanceEqualizerSet (S' : Set _) :=
    swap_fiber_isDistanceEqualizerSet hG hS_deq u hw₀S
  have hle : (G.corona H).equidistantDim ≤ (S'.card : ℕ∞) := by
    simpa [Set.encard_coe_eq_coe_finsetCard] using hS'_deq.equidistantDim_le
  by_cases hiS : Sum.inl i ∈ S
  · have hi_er : Sum.inl i ∈ S.erase (Sum.inr (i, u)) :=
      Finset.mem_erase.mpr ⟨Sum.inl_ne_inr, hiS⟩
    have hcard_lt : S'.card < S.card := by
      dsimp [S']
      rw [Finset.insert_eq_of_mem hi_er]
      exact Finset.card_erase_lt_of_mem huS
    have hlt : (S'.card : ℕ∞) < (G.corona H).equidistantDim := by
      rw [← hS_card]
      exact_mod_cast hcard_lt
    exact (hle.trans_lt hlt).false
  · have hi_er : Sum.inl i ∉ S.erase (Sum.inr (i, u)) := fun h ↦
      hiS (Finset.mem_erase.mp h).2
    have hcard_eq : S'.card = S.card := by
      dsimp [S']
      rw [Finset.card_insert_of_notMem hi_er, Finset.card_erase_of_mem huS]
      have hpos : 0 < S.card := Finset.card_pos.mpr ⟨_, huS⟩
      omega
    have hS'_card : (S'.card : ℕ∞) = (G.corona H).equidistantDim := by
      rw [hcard_eq, hS_card]
    have hfil_eq : S'.filter (fun x ↦ x.isRight = true) =
        (S.filter (fun x ↦ x.isRight = true)).erase (Sum.inr (i, u)) := by
      ext z
      simp only [S', Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
      rcases z with a | p
      · simp
      · simp [Sum.inr_ne_inl]
    have hu_fil : Sum.inr (i, u) ∈ S.filter (fun x ↦ x.isRight = true) :=
      Finset.mem_filter.mpr ⟨huS, rfl⟩
    have hcnt_lt : (S'.filter (fun x ↦ x.isRight = true)).card < n₀ := by
      dsimp [n₀]
      rw [hfil_eq, ← hS_cnt]
      exact Finset.card_erase_lt_of_mem hu_fil
    exact Nat.find_min hex hcnt_lt ⟨S', hS'_deq, hS'_card, rfl⟩

/-- Any fiber-uniform subset `S` of `V ⊕ (V × W)` equals
`coronaLiftPair W (fiberSupport W S) (baseSlice W S)`. -/
theorem eq_coronaLiftPair_of_fiber_uniform {S : Set (V ⊕ (V × W))}
    (hunif : ∀ v : V, (∀ w : W, Sum.inr (v, w) ∉ S) ∨ (∀ w : W, Sum.inr (v, w) ∈ S)) :
    S = coronaLiftPair W (fiberSupport W S) (baseSlice W S) := by
  ext (v | ⟨v, w⟩)
  · simp
  · simp only [mem_coronaLiftPair_inr, mem_fiberSupport_iff]
    refine ⟨fun h ↦ ⟨w, h⟩, fun ⟨w', hw'⟩ ↦ ?_⟩
    rcases hunif v with hno | hall
    · exact absurd hw' (hno w')
    · exact hall w

/-- For finite `V` and `W`, any fiber-uniform subset `S` of `V ⊕ (V × W)` has cardinality
`(fiberSupport W S).ncard * Nat.card W + (baseSlice W S).ncard`. -/
theorem ncard_eq_of_fiber_uniform [Finite V] [Finite W] {S : Set (V ⊕ (V × W))}
    (hunif : ∀ v : V, (∀ w : W, Sum.inr (v, w) ∉ S) ∨ (∀ w : W, Sum.inr (v, w) ∈ S)) :
    S.ncard = (fiberSupport W S).ncard * Nat.card W + (baseSlice W S).ncard := by
  nth_rw 1 [eq_coronaLiftPair_of_fiber_uniform hunif]
  exact ncard_coronaLiftPair _ _

private lemma edist_c3_eq_one {u v : Fin 3} (huv : u ≠ v) : (cycleGraph 3).edist u v = 1 := by
  rw [cycleGraph_three_eq_top, edist_top_of_ne huv]

private lemma edist_p2_zero_one : (pathGraph 2).edist 0 1 = 1 :=
  edist_eq_one_iff_adj.mpr (by decide)

private def c3Dist1 : Fin 3 ⊕ (Fin 3 × Fin 2) → ℕ
  | .inl 0 => 1
  | .inl 1 => 0
  | .inl 2 => 1
  | .inr (0, _) => 2
  | .inr (1, _) => 1
  | .inr (2, _) => 2

private def c3Dist2 : Fin 3 ⊕ (Fin 3 × Fin 2) → ℕ
  | .inl 0 => 1
  | .inl 1 => 1
  | .inl 2 => 0
  | .inr (0, _) => 2
  | .inr (1, _) => 2
  | .inr (2, _) => 1

private def c3Dist00 : Fin 3 ⊕ (Fin 3 × Fin 2) → ℕ
  | .inl 0 => 1
  | .inl 1 => 2
  | .inl 2 => 2
  | .inr (0, 0) => 0
  | .inr (0, 1) => 1
  | .inr (1, _) => 3
  | .inr (2, _) => 3

private lemma c3CoronaP2_edist_inl1 (x : Fin 3 ⊕ (Fin 3 × Fin 2)) :
    ((cycleGraph 3).corona (pathGraph 2)).edist (Sum.inl 1) x = (c3Dist1 x : ℕ∞) := by
  rcases x with a | ⟨a, w⟩
  · rw [edist_corona_inl_inl, cycleGraph_three_eq_top, edist_top]
    fin_cases a <;> simp [c3Dist1]
  · rw [edist_corona_inl_inr, cycleGraph_three_eq_top, edist_top]
    fin_cases a <;> simp [c3Dist1, one_add_one_eq_two]

private lemma c3CoronaP2_edist_inl2 (x : Fin 3 ⊕ (Fin 3 × Fin 2)) :
    ((cycleGraph 3).corona (pathGraph 2)).edist (Sum.inl 2) x = (c3Dist2 x : ℕ∞) := by
  rcases x with a | ⟨a, w⟩
  · rw [edist_corona_inl_inl, cycleGraph_three_eq_top, edist_top]
    fin_cases a <;> simp [c3Dist2]
  · rw [edist_corona_inl_inr, cycleGraph_three_eq_top, edist_top]
    fin_cases a <;> simp [c3Dist2, one_add_one_eq_two]

private lemma c3CoronaP2_edist_inr00 (x : Fin 3 ⊕ (Fin 3 × Fin 2)) :
    ((cycleGraph 3).corona (pathGraph 2)).edist (Sum.inr (0, 0)) x = (c3Dist00 x : ℕ∞) := by
  rcases x with a | ⟨a, w⟩
  · rw [edist_corona_inr_inl, cycleGraph_three_eq_top, edist_top]
    fin_cases a <;> simp [c3Dist00, one_add_one_eq_two]
  · fin_cases a <;> dsimp
    · rw [edist_corona_inr_inr_same]
      fin_cases w <;> dsimp
      · simp [c3Dist00]
      · simp [edist_p2_zero_one, c3Dist00]
    · rw [edist_corona_inr_inr_of_ne (cycleGraph 3) (pathGraph 2) (by decide),
        edist_c3_eq_one (by decide)]
      norm_num [c3Dist00]
    · rw [edist_corona_inr_inr_of_ne (cycleGraph 3) (pathGraph 2) (by decide),
        edist_c3_eq_one (by decide)]
      norm_num [c3Dist00]

private lemma c3CoronaP2_pair_witness (x y : Fin 3 ⊕ (Fin 3 × Fin 2))
    (hx1 : x ≠ Sum.inl 1) (hx2 : x ≠ Sum.inl 2) (hx0 : x ≠ Sum.inr (0, 0))
    (hy1 : y ≠ Sum.inl 1) (hy2 : y ≠ Sum.inl 2) (hy0 : y ≠ Sum.inr (0, 0))
    (hxy : x ≠ y) :
    c3Dist1 x = c3Dist1 y ∨ c3Dist2 x = c3Dist2 y ∨ c3Dist00 x = c3Dist00 y := by
  rcases x with a | ⟨a, wa⟩ <;> rcases y with b | ⟨b, wb⟩
  · revert hx1 hx2 hy1 hy2 hxy; fin_cases a <;> fin_cases b <;> decide
  · revert hx1 hx2 hy0 hxy; fin_cases a <;> fin_cases b <;> fin_cases wb <;> decide
  · revert hx0 hy1 hy2 hxy; fin_cases a <;> fin_cases wa <;> fin_cases b <;> decide
  · revert hx0 hy0 hxy; fin_cases a <;> fin_cases wa <;> fin_cases b <;> fin_cases wb <;> decide

/-- On `(cycleGraph 3).corona (pathGraph 2)`, the 3-element set
`S = {Sum.inl 1, Sum.inl 2, Sum.inr (0, 0)}` is a minimum distance-equalizer set
(with `equidistantDim = 3`) that fails fiber uniformity at base vertex `0`. -/
theorem c3CoronaP2_nonuniform_optimal :
    let G := (cycleGraph 3).corona (pathGraph 2)
    let S : Finset (Fin 3 ⊕ (Fin 3 × Fin 2)) := {Sum.inl 1, Sum.inl 2, Sum.inr (0, 0)}
    G.IsDistanceEqualizerSet (S : Set _) ∧
    (S.card : ℕ∞) = G.equidistantDim ∧
    G.equidistantDim = 3 ∧
    ¬ ((∀ w : Fin 2, (Sum.inr (0, w) : Fin 3 ⊕ (Fin 3 × Fin 2)) ∉ S) ∨
        (∀ w : Fin 2, (Sum.inr (0, w) : Fin 3 ⊕ (Fin 3 × Fin 2)) ∈ S)) := by
  intro G S
  have hS_deq : G.IsDistanceEqualizerSet (S : Set _) := by
    intro x y hx hy hxy
    have hmem1 : (Sum.inl 1 : Fin 3 ⊕ (Fin 3 × Fin 2)) ∈
        (S : Set (Fin 3 ⊕ (Fin 3 × Fin 2))) := by simp [S]
    have hmem2 : (Sum.inl 2 : Fin 3 ⊕ (Fin 3 × Fin 2)) ∈
        (S : Set (Fin 3 ⊕ (Fin 3 × Fin 2))) := by simp [S]
    have hmem00 : (Sum.inr (0, 0) : Fin 3 ⊕ (Fin 3 × Fin 2)) ∈
        (S : Set (Fin 3 ⊕ (Fin 3 × Fin 2))) := by simp [S]
    have hx1 : x ≠ Sum.inl 1 := fun h ↦ hx (h ▸ hmem1)
    have hx2 : x ≠ Sum.inl 2 := fun h ↦ hx (h ▸ hmem2)
    have hx0 : x ≠ Sum.inr (0, 0) := fun h ↦ hx (h ▸ hmem00)
    have hy1 : y ≠ Sum.inl 1 := fun h ↦ hy (h ▸ hmem1)
    have hy2 : y ≠ Sum.inl 2 := fun h ↦ hy (h ▸ hmem2)
    have hy0 : y ≠ Sum.inr (0, 0) := fun h ↦ hy (h ▸ hmem00)
    rcases c3CoronaP2_pair_witness x y hx1 hx2 hx0 hy1 hy2 hy0 hxy with h | h | h
    · exact ⟨Sum.inl 1, hmem1, by
        rw [mem_bisector_iff, c3CoronaP2_edist_inl1, c3CoronaP2_edist_inl1, h]⟩
    · exact ⟨Sum.inl 2, hmem2, by
        rw [mem_bisector_iff, c3CoronaP2_edist_inl2, c3CoronaP2_edist_inl2, h]⟩
    · exact ⟨Sum.inr (0, 0), hmem00, by
        rw [mem_bisector_iff, c3CoronaP2_edist_inr00, c3CoronaP2_edist_inr00, h]⟩
  have hS_card : S.card = 3 := by decide
  have hconn : (cycleGraph 3).Connected := by
    rw [cycleGraph_three_eq_top]; exact connected_top
  have hdim_eq : G.equidistantDim = 3 := by
    refine le_antisymm ?_ ?_
    · simpa [Set.encard_coe_eq_coe_finsetCard, hS_card] using hS_deq.equidistantDim_le
    · simpa using card_le_equidistantDim_corona hconn (pathGraph 2)
  refine ⟨hS_deq, ?_, hdim_eq, ?_⟩
  · rw [hdim_eq, hS_card]; norm_num
  · rintro (hno | hall)
    · exact hno 0 (by simp [S])
    · exact (by decide : (Sum.inr (0, 1) : Fin 3 ⊕ (Fin 3 × Fin 2)) ∉ S) (hall 1)

/-! ### 7. Order-Invariance of the Corona Equidistant Dimension -/

private lemma equidistantDim_corona_le_of_card_eq {W₁ W₂ : Type*} [Finite V] [Finite W₁]
    [Finite W₂] {G : SimpleGraph V} (hG : G.Connected)
    (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂) (hcard : Nat.card W₁ = Nat.card W₂) :
    (G.corona H₂).equidistantDim ≤ (G.corona H₁).equidistantDim := by
  rcases isEmpty_or_nonempty W₁ with hE₁ | hN₁
  · have h0 : Nat.card W₂ = 0 := by rw [← hcard, Nat.card_of_isEmpty]
    have hE₂ : IsEmpty W₂ := by
      by_contra hne
      rw [not_isEmpty_iff] at hne
      exact absurd h0 Nat.card_pos.ne'
    let e : H₁ ≃g H₂ :=
      { toEquiv := Equiv.equivOfIsEmpty W₁ W₂
        map_rel_iff' := fun {a} ↦ (IsEmpty.false a).elim }
    exact (Iso.coronaCongr (Iso.refl (G := G)) e).equidistantDim_eq.symm.le
  · have hpos : 0 < Nat.card W₂ := by rw [← hcard]; exact Nat.card_pos
    have hN₂ : Nonempty W₂ := by
      by_contra hemp
      rw [not_nonempty_iff] at hemp
      rw [Nat.card_of_isEmpty] at hpos
      exact lt_irrefl 0 hpos
    obtain ⟨S, hS_deq, hS_card, hS_unif⟩ :=
      exists_optimal_fiber_uniform_distanceEqualizerSet hG H₁
    let X := fiberSupport W₁ (S : Set (V ⊕ (V × W₁)))
    let Y := baseSlice W₁ (S : Set (V ⊕ (V × W₁)))
    have hX : G.emptyBisectorGraph.IsVertexCover X :=
      isVertexCover_fiberSupport_of_isDistanceEqualizerSet hG hS_deq
    have hY : G.emptyBisectorGraph.IsVertexCover Y :=
      isVertexCover_baseSlice_of_isDistanceEqualizerSet hG hS_deq
    have hSeq : (S : Set (V ⊕ (V × W₁))) = coronaLiftPair W₁ X Y :=
      eq_coronaLiftPair_of_fiber_uniform hS_unif
    have hfwd : IsForwardEqualizedPair G X Y :=
      (isDistanceEqualizerSet_coronaLiftPair_iff hG hX hY).mp (hSeq ▸ hS_deq)
    have hS₂_deq : (G.corona H₂).IsDistanceEqualizerSet (coronaLiftPair W₂ X Y) :=
      (isDistanceEqualizerSet_coronaLiftPair_iff hG hX hY).mpr hfwd
    calc (G.corona H₂).equidistantDim
        ≤ (coronaLiftPair W₂ X Y).encard := hS₂_deq.equidistantDim_le
      _ = X.encard * (Nat.card W₂ : ℕ∞) + Y.encard := encard_coronaLiftPair X Y
      _ = X.encard * (Nat.card W₁ : ℕ∞) + Y.encard := by rw [hcard]
      _ = (coronaLiftPair W₁ X Y).encard := (encard_coronaLiftPair X Y).symm
      _ = (S : Set (V ⊕ (V × W₁))).encard := by rw [hSeq]
      _ = (S.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard S
      _ = (G.corona H₁).equidistantDim := hS_card

/-- For a finite connected graph `G` and finite graphs `H₁`, `H₂` of the same order, the
equidistant dimension of `G.corona H₁` equals that of `G.corona H₂`. -/
theorem equidistantDim_corona_eq_of_card_eq {W₁ W₂ : Type*} [Finite V] [Finite W₁] [Finite W₂]
    {G : SimpleGraph V} (hG : G.Connected) (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂)
    (hcard : Nat.card W₁ = Nat.card W₂) :
    (G.corona H₁).equidistantDim = (G.corona H₂).equidistantDim :=
  le_antisymm
    (equidistantDim_corona_le_of_card_eq hG H₂ H₁ hcard.symm)
    (equidistantDim_corona_le_of_card_eq hG H₁ H₂ hcard)

end CoronaSets

end Papers.arxiv_2602_23884
