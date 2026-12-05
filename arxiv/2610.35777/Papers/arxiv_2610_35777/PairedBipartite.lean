/-
Formalization of "P-stable degree sequence regions for bipartite and directed graphs"
by Péter L. Erdős, Gábor Lippner, Na'ama Nevo, and Lajos Soukup.
Source: https://arxiv.org/abs/2610.35777
Copyright (c) 2026 Péter L. Erdős, Gábor Lippner, Na'ama Nevo, and Lajos Soukup.
Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/).
Modifications: adapted and formalized in Lean 4 (AI-generated formalization).
This formalization is provided without warranties of any kind, and no endorsement
by the original authors or copyright holders is implied.
-/

module

public import Papers.arxiv_2610_35777.Defs

/-!
# Partially Paired Bipartite Graphs and Digraph Correspondence

Partially paired bipartite graphs (PPBGs), canonical representation of loopless directed graphs,
uniqueness up to digraph isomorphism, active-vertex representations for loopless digraphs without
isolated vertices, and equivalence between `F`-free bipartite graphicality and digraphic degree
sequences.

### Formalization conventions

- In `\label{th:biject}`, every PPBG represents a loopless digraph (`RepresentsDigraph.isLoopless`).
  Conversely, every loopless digraph is represented by a PPBG on `(X, X)`
  (`exists_representsDigraph_of_isLoopless`), and every loopless digraph without isolated vertices
  admits the positive-bidegree PPBG representation on active out- and in-degree classes
  (`exists_active_representsDigraph_of_isNoIsolatedDigraph`).

## Main declarations

In `namespace Papers.«arxiv-2610.35777»`:

- `IsPartialMatching`, `relabelMatching`, `IsFFreeBipartite`, `PartiallyPairedBipartiteGraph`
- `RepresentsDigraph`, `UnpairedRight`, `ppbgToDigraph`, `representsDigraph_ppbgToDigraph`,
  `iso_of_representsDigraph`, `exists_representsDigraph_of_isLoopless`,
  `exists_active_representsDigraph_of_isNoIsolatedDigraph`
- `fFreeRealizations`, `IsFFreeGraphic`, `ppbgOutDeg`, `ppbgInDeg`,
  `isFFreeGraphic_iff_isDigraphic`, `isBipartiteGraphic_and_not_isFFreeGraphic_fin3`

## Source correspondence

- `paper2-arXiv.tex`, `\label{sec:direct}`:
  - `\label{th:biject}`, `\label{th:Berg}`: `IsPartialMatching`, `IsFFreeBipartite`,
    `PartiallyPairedBipartiteGraph`, `RepresentsDigraph`, `representsDigraph_iff_card_eq`,
    `ppbgToDigraph`, `representsDigraph_ppbgToDigraph`, `iso_of_representsDigraph`,
    `exists_representsDigraph_of_isLoopless`,
    `exists_active_representsDigraph_of_isNoIsolatedDigraph`, `fFreeRealizations`,
    `IsFFreeGraphic`, `isFFreeGraphic_iff_isDigraphic`,
    `isBipartiteGraphic_and_not_isFFreeGraphic_fin3`.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2610_35777

open SimpleGraph
/-! ### 4. Partially Paired Bipartite Graphs (PPBGs) and Digraph Correspondence -/

section PPBG
variable {U W U' W' X X₁ X₂ : Type*}

/-- A set `F : Set (U × W)` is a *partial matching* if its pairs are pairwise vertex-disjoint. -/
def IsPartialMatching (F : Set (U × W)) : Prop :=
  (∀ ⦃u : U⦄ ⦃w₁ w₂ : W⦄, (u, w₁) ∈ F → (u, w₂) ∈ F → w₁ = w₂) ∧
    ∀ ⦃u₁ u₂ : U⦄ ⦃w : W⦄, (u₁, w) ∈ F → (u₂, w) ∈ F → u₁ = u₂
lemma isPartialMatching_def (F : Set (U × W)) :
    IsPartialMatching F ↔
      (∀ ⦃u : U⦄ ⦃w₁ w₂ : W⦄, (u, w₁) ∈ F → (u, w₂) ∈ F → w₁ = w₂) ∧
        ∀ ⦃u₁ u₂ : U⦄ ⦃w : W⦄, (u₁, w) ∈ F → (u₂, w) ∈ F → u₁ = u₂ := Iff.rfl
@[grind =] theorem isPartialMatching_iff (F : Set (U × W)) :
    IsPartialMatching F ↔
      (∀ ⦃u : U⦄ ⦃w₁ w₂ : W⦄, (u, w₁) ∈ F → (u, w₂) ∈ F → w₁ = w₂) ∧
        ∀ ⦃u₁ u₂ : U⦄ ⦃w : W⦄, (u₁, w) ∈ F → (u₂, w) ∈ F → u₁ = u₂ := Iff.rfl
@[simp] theorem isPartialMatching_empty : IsPartialMatching (∅ : Set (U × W)) :=
  ⟨fun _ _ _ h ↦ False.elim h, fun _ _ _ h ↦ False.elim h⟩
theorem IsPartialMatching.anti {F₁ F₂ : Set (U × W)} (hsub : F₁ ⊆ F₂) (hF₂ : IsPartialMatching F₂) :
    IsPartialMatching F₁ :=
  ⟨fun _ _ _ h₁ h₂ ↦ hF₂.1 (hsub h₁) (hsub h₂), fun _ _ _ h₁ h₂ ↦ hF₂.2 (hsub h₁) (hsub h₂)⟩

/-- At most one vertex in `W` is paired with any given `u : U` in a partial matching `F`. -/
theorem IsPartialMatching.ncard_right_le_one {F : Set (U × W)} (hF : IsPartialMatching F)
    (u : U) : {w : W | (u, w) ∈ F}.ncard ≤ 1 := by
  by_cases hne : {w : W | (u, w) ∈ F}.Nonempty
  · obtain ⟨w₀, hw₀⟩ := hne
    have heq : {w : W | (u, w) ∈ F} = {w₀} := by
      ext w; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun hw ↦ hF.1 hw hw₀, fun hw ↦ hw ▸ hw₀⟩
    rw [heq, Set.ncard_singleton]
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.ncard_empty]; omega

/-- At most one vertex in `U` is paired with any given `w : W` in a partial matching `F`. -/
theorem IsPartialMatching.ncard_left_le_one {F : Set (U × W)} (hF : IsPartialMatching F)
    (w : W) : {u : U | (u, w) ∈ F}.ncard ≤ 1 := by
  by_cases hne : {u : U | (u, w) ∈ F}.Nonempty
  · obtain ⟨u₀, hu₀⟩ := hne
    have heq : {u : U | (u, w) ∈ F} = {u₀} := by
      ext u; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun hu ↦ hF.2 hu hu₀, fun hu ↦ hu ▸ hu₀⟩
    rw [heq, Set.ncard_singleton]
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.ncard_empty]; omega

/-- In a partial matching `F ⊆ U × W` on finite classes, `F.ncard ≤ min |U| |W|`. -/
theorem IsPartialMatching.ncard_le_min [Fintype U] [Fintype W] {F : Set (U × W)}
    (hF : IsPartialMatching F) : F.ncard ≤ min (Fintype.card U) (Fintype.card W) := by
  classical
  let Ffin : Finset (U × W) := univ.filter (· ∈ F)
  have hFc : F.ncard = Ffin.card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext p; simp [Ffin]
  rw [hFc]
  refine le_min ?_ ?_
  · rw [← Finset.card_image_of_injOn (f := Prod.fst) (by
      rintro ⟨u₁, w₁⟩ h₁ ⟨u₂, w₂⟩ h₂ (rfl : u₁ = u₂)
      exact Prod.ext rfl (hF.1 (mem_filter.mp h₁).2 (mem_filter.mp h₂).2))]
    exact Finset.card_le_univ _
  · rw [← Finset.card_image_of_injOn (f := Prod.snd) (by
      rintro ⟨u₁, w₁⟩ h₁ ⟨u₂, w₂⟩ h₂ (rfl : w₁ = w₂)
      exact Prod.ext (hF.2 (mem_filter.mp h₁).2 (mem_filter.mp h₂).2) rfl)]
    exact Finset.card_le_univ _

/-- Relabeling a forbidden subset `F : Set (U × W)` along `eU : U' ≃ U` and `eW : W' ≃ W`. -/
def relabelMatching (eU : U' ≃ U) (eW : W' ≃ W) (F : Set (U × W)) : Set (U' × W') :=
  Equiv.prodCongr eU eW ⁻¹' F

@[simp] theorem mem_relabelMatching_iff (eU : U' ≃ U) (eW : W' ≃ W) (F : Set (U × W))
    (p : U' × W') : p ∈ relabelMatching eU eW F ↔ (eU p.1, eW p.2) ∈ F := Iff.rfl
@[simp] theorem relabelMatching_empty (eU : U' ≃ U) (eW : W' ≃ W) :
    relabelMatching eU eW (∅ : Set (U × W)) = ∅ := rfl
@[simp] theorem relabelMatching_symm_apply (eU : U' ≃ U) (eW : W' ≃ W) (F : Set (U × W)) :
    relabelMatching eU.symm eW.symm (relabelMatching eU eW F) = F := by ext ⟨u, w⟩; simp
@[simp] theorem isPartialMatching_relabelMatching_iff (eU : U' ≃ U) (eW : W' ≃ W)
    (F : Set (U × W)) : IsPartialMatching (relabelMatching eU eW F) ↔ IsPartialMatching F :=
  ⟨fun h ↦ ⟨fun u _ _ h₁ h₂ ↦ eW.symm.injective
      (h.1 (u := eU.symm u) (by simpa using h₁) (by simpa using h₂)),
    fun _ _ w h₁ h₂ ↦ eU.symm.injective
      (h.2 (w := eW.symm w) (by simpa using h₁) (by simpa using h₂))⟩,
   fun h ↦ ⟨fun _ _ _ h₁ h₂ ↦ eW.injective (h.1 h₁ h₂),
    fun _ _ _ h₁ h₂ ↦ eU.injective (h.2 h₁ h₂)⟩⟩
@[simp] theorem ncard_relabelMatching (eU : U' ≃ U) (eW : W' ≃ W) (F : Set (U × W)) :
    (relabelMatching eU eW F).ncard = F.ncard := by
  have heq : relabelMatching eU eW F = (Equiv.prodCongr eU eW).symm '' F := by
    ext ⟨u', w'⟩
    simp only [mem_relabelMatching_iff, Set.mem_image, Prod.exists, Equiv.prodCongr_symm,
      Equiv.prodCongr_apply, Prod.map_apply, Prod.mk.injEq]
    exact ⟨fun h ↦ ⟨eU u', eW w', h, eU.symm_apply_apply u', eW.symm_apply_apply w'⟩,
      fun ⟨a, b, hab, ha, hb⟩ ↦ by subst ha hb; simpa using hab⟩
  rw [heq, Set.ncard_image_of_injective _ (Equiv.prodCongr eU eW).symm.injective]

/-- A pair `(G, F)` is an *`F`-free bipartite graph* (or *partially paired bipartite graph*, PPBG)
on `(U, W)` if `G` is bipartite on `(U, W)`, `F` is a partial matching, and `G` avoids `F`. -/
def IsFFreeBipartite (G : SimpleGraph (U ⊕ W)) (F : Set (U × W)) : Prop :=
  IsBipartiteOn G ∧ IsPartialMatching F ∧ ∀ ⦃u : U⦄ ⦃w : W⦄, (u, w) ∈ F → ¬ G.Adj (.inl u) (.inr w)

lemma isFFreeBipartite_def (G : SimpleGraph (U ⊕ W)) (F : Set (U × W)) :
    IsFFreeBipartite G F ↔
      IsBipartiteOn G ∧ IsPartialMatching F ∧
        ∀ ⦃u : U⦄ ⦃w : W⦄, (u, w) ∈ F → ¬ G.Adj (.inl u) (.inr w) := Iff.rfl
@[grind =] theorem isFFreeBipartite_iff (G : SimpleGraph (U ⊕ W)) (F : Set (U × W)) :
    IsFFreeBipartite G F ↔
      IsBipartiteOn G ∧ IsPartialMatching F ∧
        ∀ ⦃u : U⦄ ⦃w : W⦄, (u, w) ∈ F → ¬ G.Adj (.inl u) (.inr w) := Iff.rfl
theorem IsFFreeBipartite.isBipartiteOn {G : SimpleGraph (U ⊕ W)} {F : Set (U × W)}
    (h : IsFFreeBipartite G F) : IsBipartiteOn G := h.1
theorem IsFFreeBipartite.isPartialMatching {G : SimpleGraph (U ⊕ W)} {F : Set (U × W)}
    (h : IsFFreeBipartite G F) : IsPartialMatching F := h.2.1
theorem IsFFreeBipartite.not_adj_of_mem {G : SimpleGraph (U ⊕ W)} {F : Set (U × W)}
    (h : IsFFreeBipartite G F) {u : U} {w : W} (huw : (u, w) ∈ F) : ¬ G.Adj (.inl u) (.inr w) :=
  h.2.2 huw
@[simp] theorem isFFreeBipartite_empty_iff (G : SimpleGraph (U ⊕ W)) :
    IsFFreeBipartite G ∅ ↔ IsBipartiteOn G := by simp [isFFreeBipartite_iff]
@[simp] theorem isFFreeBipartite_relabel_iff (eU : U' ≃ U) (eW : W' ≃ W) (G : SimpleGraph (U ⊕ W))
    (F : Set (U × W)) :
    IsFFreeBipartite (relabelBipartite eU eW G) (relabelMatching eU eW F) ↔
      IsFFreeBipartite G F := by
  simp only [isFFreeBipartite_iff, isBipartiteOn_relabelBipartite_iff,
    isPartialMatching_relabelMatching_iff, mem_relabelMatching_iff, relabelBipartite_adj_inl_inr]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h u w huw ↦ ?_, fun h _ _ huw ↦ h huw⟩
  simpa using h (u := eU.symm u) (w := eW.symm w) (by simpa using huw)

/-- Bundled partially paired bipartite graph `(G, F)` on vertex classes `(U, W)`. -/
@[ext]
structure PartiallyPairedBipartiteGraph (U W : Type*) where
  /-- The underlying bipartite simple graph on `U ⊕ W`. -/
  graph : SimpleGraph (U ⊕ W)
  /-- The forbidden partial matching `F ⊆ U × W`. -/
  forbidden : Set (U × W)
  /-- Proof that `(graph, forbidden)` is an `F`-free bipartite graph. -/
  isFFreeBipartite : IsFFreeBipartite graph forbidden

/-- A partially paired bipartite graph `(G, F)` *represents* a directed graph `D` on `X` if there
exist injections `iU : U ↪ X` and `iW : W ↪ X` jointly covering `X` such that `iU u = iW w` iff
`(u, w) ∈ F`, and the arcs of `D` are precisely `(iU u, iW w)` for edges `(.inl u, .inr w)` of `G`.
-/
def RepresentsDigraph (G : SimpleGraph (U ⊕ W)) (F : Set (U × W)) (D : Digraph X) : Prop :=
  IsFFreeBipartite G F ∧
    ∃ (iU : U ↪ X) (iW : W ↪ X),
      Set.range iU ∪ Set.range iW = Set.univ ∧
      (∀ u w, iU u = iW w ↔ (u, w) ∈ F) ∧
      ∀ x y : X, D.Adj x y ↔ ∃ u w, iU u = x ∧ iW w = y ∧ G.Adj (.inl u) (.inr w)

lemma representsDigraph_def (G : SimpleGraph (U ⊕ W)) (F : Set (U × W)) (D : Digraph X) :
    RepresentsDigraph G F D ↔
      IsFFreeBipartite G F ∧
        ∃ (iU : U ↪ X) (iW : W ↪ X),
          Set.range iU ∪ Set.range iW = Set.univ ∧
          (∀ u w, iU u = iW w ↔ (u, w) ∈ F) ∧
          ∀ x y : X, D.Adj x y ↔ ∃ u w, iU u = x ∧ iW w = y ∧ G.Adj (.inl u) (.inr w) := Iff.rfl

/-- Every digraph represented by a PPBG is loopless. -/
theorem RepresentsDigraph.isLoopless {G : SimpleGraph (U ⊕ W)} {F : Set (U × W)} {D : Digraph X}
    (h : RepresentsDigraph G F D) : D.IsLoopless := by
  rcases h with ⟨hGF, iU, iW, -, hF, hadj⟩
  intro x hxx; obtain ⟨u, w, rfl, hw, huv⟩ := (hadj x x).mp hxx
  exact hGF.not_adj_of_mem ((hF u w).mp hw.symm) huv

/-- Inclusion-exclusion equivalence between `Set.range iU ∪ Set.range iW = Set.univ` and
`|X| = |U| + |W| - |F|` for injections `iU : U ↪ X` and `iW : W ↪ X` with overlap `F`. -/
theorem range_union_eq_univ_iff_card_eq [Fintype U] [Fintype W] [Fintype X]
    (iU : U ↪ X) (iW : W ↪ X) {F : Set (U × W)} (hF : ∀ u w, iU u = iW w ↔ (u, w) ∈ F) :
    Set.range iU ∪ Set.range iW = Set.univ ↔
      Fintype.card X = Fintype.card U + Fintype.card W - F.ncard := by
  classical
  let SU : Finset X := univ.map iU
  let SW : Finset X := univ.map iW
  let Ffin : Finset (U × W) := univ.filter (· ∈ F)
  have hFncard : F.ncard = Ffin.card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext p; simp [Ffin]
  have hinter : (SU ∩ SW).card = Ffin.card := by
    symm; refine Finset.card_bij (fun p _ ↦ iU p.1)
      (fun ⟨u, w⟩ hp ↦ mem_inter.mpr ⟨mem_map_of_mem iU (mem_univ u),
        (hF u w).mpr (mem_filter.mp hp).2 ▸ mem_map_of_mem iW (mem_univ w)⟩)
      (fun ⟨u₁, w₁⟩ hp₁ ⟨u₂, w₂⟩ hp₂ heq ↦ ?_) (fun x hx ↦ ?_)
    · have hu : u₁ = u₂ := iU.injective heq
      subst hu
      have hw₁ := (hF u₁ w₁).mpr (mem_filter.mp hp₁).2
      have hw₂ := (hF u₁ w₂).mpr (mem_filter.mp hp₂).2
      exact Prod.ext rfl (iW.injective (hw₁.symm.trans hw₂))
    · obtain ⟨u, -, rfl⟩ := mem_map.mp (mem_inter.mp hx).1
      obtain ⟨w, -, hw⟩ := mem_map.mp (mem_inter.mp hx).2
      exact ⟨(u, w), mem_filter.mpr ⟨mem_univ _, (hF u w).mp hw.symm⟩, rfl⟩
  have hunion_card : (SU ∪ SW).card = Fintype.card U + Fintype.card W - F.ncard := by
    have hadd := Finset.card_union_add_card_inter SU SW
    have hSU : SU.card = Fintype.card U := by simp [SU]
    have hSW : SW.card = Fintype.card W := by simp [SW]
    have hle : (SU ∩ SW).card ≤ SW.card := Finset.card_le_card Finset.inter_subset_right
    omega
  have hset : Set.range iU ∪ Set.range iW = (↑(SU ∪ SW) : Set X) := by ext x; simp [SU, SW]
  rw [hset, ← Finset.coe_univ, Finset.coe_inj, ← Finset.card_eq_iff_eq_univ, hunion_card, eq_comm]

/-- On finite types, `RepresentsDigraph G F D` implies `|X| = |U| + |W| - |F|`. -/
theorem RepresentsDigraph.card_eq [Fintype U] [Fintype W] [Fintype X]
    {G : SimpleGraph (U ⊕ W)} {F : Set (U × W)} {D : Digraph X} (h : RepresentsDigraph G F D) :
    Fintype.card X = Fintype.card U + Fintype.card W - F.ncard := by
  rcases h with ⟨-, iU, iW, huniv, hF, -⟩
  exact (range_union_eq_univ_iff_card_eq iU iW hF).mp huniv

/-- Equivalence on finite types between `RepresentsDigraph` and the cardinality condition
`|X| = |U| + |W| - |F|`. -/
theorem representsDigraph_iff_card_eq [Fintype U] [Fintype W] [Fintype X]
    (G : SimpleGraph (U ⊕ W)) (F : Set (U × W)) (D : Digraph X) :
    RepresentsDigraph G F D ↔
      IsFFreeBipartite G F ∧
        ∃ (iU : U ↪ X) (iW : W ↪ X),
          Fintype.card X = Fintype.card U + Fintype.card W - F.ncard ∧
          (∀ u w, iU u = iW w ↔ (u, w) ∈ F) ∧
          ∀ x y : X, D.Adj x y ↔ ∃ u w, iU u = x ∧ iW w = y ∧ G.Adj (.inl u) (.inr w) := by
  rw [representsDigraph_def]
  refine and_congr_right fun _ ↦ exists_congr fun iU ↦ exists_congr fun iW ↦
    ⟨fun ⟨huniv, hF, hadj⟩ ↦ ⟨(range_union_eq_univ_iff_card_eq iU iW hF).mp huniv, hF, hadj⟩,
     fun ⟨hcard, hF, hadj⟩ ↦ ⟨(range_union_eq_univ_iff_card_eq iU iW hF).mpr hcard, hF, hadj⟩⟩

/-- Right-class vertices `w : W` not incident to any pair in `F`. -/
@[ext]
structure UnpairedRight {U : Type*} (W : Type*) (F : Set (U × W)) where
  /-- The underlying vertex in `W`. -/
  val : W
  /-- Proof that `val` is unpaired with every `u : U` in `F`. -/
  not_mem : ∀ u : U, (u, val) ∉ F
/-- Canonical equivalence between `UnpairedRight W F` and `{w : W // ∀ u : U, (u, w) ∉ F}`. -/
def unpairedRightEquivSubtype (U W : Type*) (F : Set (U × W)) :
    UnpairedRight W F ≃ {w : W // ∀ u : U, (u, w) ∉ F} where
  toFun w := ⟨w.val, w.not_mem⟩
  invFun w := ⟨w.1, w.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
/-- Finite instance on `UnpairedRight W F` when `W` is a `Fintype`. -/
noncomputable instance instFintypeUnpairedRight [Fintype W] (F : Set (U × W)) :
    Fintype (UnpairedRight W F) := by
  classical
  exact Fintype.ofEquiv {w : W // ∀ u : U, (u, w) ∉ F} (unpairedRightEquivSubtype U W F).symm
/-- `Finite` instance on `UnpairedRight W F` when `W` is `Finite`. -/
instance instFiniteUnpairedRight [Finite W] (F : Set (U × W)) : Finite (UnpairedRight W F) :=
  Finite.of_injective UnpairedRight.val fun _ _ h ↦ UnpairedRight.ext h
/-- Decidable equality on `UnpairedRight W F` inherited from `W`. -/
instance instDecidableEqUnpairedRight [DecidableEq W] (F : Set (U × W)) :
    DecidableEq (UnpairedRight W F) :=
  fun a b ↦ decidable_of_iff (a.val = b.val) UnpairedRight.ext_iff.symm

/-- For a partial matching `F` on finite classes, `UnpairedRight W F` has size `|W| - |F|`. -/
theorem card_unpairedRight [Finite U] [Fintype W] {F : Set (U × W)} (hF : IsPartialMatching F) :
    Fintype.card (UnpairedRight W F) = Fintype.card W - F.ncard := by
  classical
  let _ : Fintype U := Fintype.ofFinite U
  have h1 : Fintype.card (UnpairedRight W F) =
      #(univ.filter fun w : W ↦ ∀ u : U, (u, w) ∉ F) := by
    rw [Fintype.card_congr (unpairedRightEquivSubtype U W F), Fintype.card_subtype]
  let Ffin : Finset (U × W) := univ.filter (· ∈ F)
  have hFc : F.ncard = Ffin.card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext p; simp [Ffin]
  have h2 : Ffin.card = #(univ.filter fun w : W ↦ ¬ ∀ u : U, (u, w) ∉ F) := by
    refine Finset.card_bij (fun p _ ↦ p.2)
      (fun ⟨u, w⟩ hp ↦ mem_filter.mpr ⟨mem_univ w, fun h ↦ h u (mem_filter.mp hp).2⟩)
      (fun ⟨u₁, w₁⟩ hp₁ ⟨u₂, w₂⟩ hp₂ heq ↦ ?_) (fun w hw ↦ ?_)
    · dsimp only at heq; subst heq
      exact Prod.ext (hF.2 (mem_filter.mp hp₁).2 (mem_filter.mp hp₂).2) rfl
    · have hnot := (mem_filter.mp hw).2; push Not at hnot
      obtain ⟨u, hu⟩ := hnot
      exact ⟨(u, w), mem_filter.mpr ⟨mem_univ _, hu⟩, rfl⟩
  have hsum := Finset.card_filter_add_card_filter_not (s := (univ : Finset W))
    (fun w : W ↦ ∀ u : U, (u, w) ∉ F)
  rw [Finset.card_univ] at hsum; omega

/-- Canonical left embedding `U ↪ U ⊕ UnpairedRight W F`. -/
def ppbgInl (F : Set (U × W)) : U ↪ U ⊕ UnpairedRight W F := ⟨Sum.inl, Sum.inl_injective⟩

/-- Canonical right embedding `W ↪ U ⊕ UnpairedRight W F` sending a paired `w` to its unique
`F`-partner in `U` and an unpaired `w` to `.inr ⟨w, _⟩`. -/
noncomputable def ppbgInr {F : Set (U × W)} (hF : IsPartialMatching F) :
    W ↪ U ⊕ UnpairedRight W F where
  toFun w := by
    classical exact if h : ∃ u : U, (u, w) ∈ F then .inl h.choose
      else .inr ⟨w, fun u hu ↦ h ⟨u, hu⟩⟩
  inj' w₁ w₂ heq := by
    classical
    dsimp only at heq
    by_cases h₁ : ∃ u : U, (u, w₁) ∈ F <;> by_cases h₂ : ∃ u : U, (u, w₂) ∈ F <;>
      simp only [h₁, h₂, ↓reduceDIte, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at heq
    · exact hF.1 h₁.choose_spec (heq ▸ h₂.choose_spec)
    · exact congrArg UnpairedRight.val heq

@[simp] theorem ppbgInl_apply (F : Set (U × W)) (u : U) : ppbgInl F u = .inl u := rfl
theorem ppbgInr_of_mem {F : Set (U × W)} (hF : IsPartialMatching F) {u : U} {w : W}
    (huw : (u, w) ∈ F) : ppbgInr hF w = .inl u := by
  classical
  have hex : ∃ u' : U, (u', w) ∈ F := ⟨u, huw⟩
  change (if h : ∃ u' : U, (u', w) ∈ F then Sum.inl h.choose
    else Sum.inr (UnpairedRight.mk w fun u hu ↦ h ⟨u, hu⟩)) = Sum.inl u
  simp only [hex, ↓reduceDIte, Sum.inl.injEq]
  exact hF.2 hex.choose_spec huw
theorem ppbgInr_of_not_mem {F : Set (U × W)} (hF : IsPartialMatching F) {w : W}
    (hw : ∀ u : U, (u, w) ∉ F) : ppbgInr hF w = .inr ⟨w, hw⟩ := by
  classical
  have hno : ¬ ∃ u : U, (u, w) ∈ F := fun ⟨u, hu⟩ ↦ hw u hu
  change (if h : ∃ u' : U, (u', w) ∈ F then Sum.inl h.choose
    else Sum.inr (UnpairedRight.mk w fun u hu ↦ h ⟨u, hu⟩)) = Sum.inr (UnpairedRight.mk w hw)
  simp only [hno, ↓reduceDIte]
theorem ppbgInl_eq_ppbgInr_iff {F : Set (U × W)} (hF : IsPartialMatching F) (u : U)
    (w : W) : ppbgInl F u = ppbgInr hF w ↔ (u, w) ∈ F := by
  refine ⟨fun heq ↦ ?_, fun huw ↦ (ppbgInr_of_mem hF huw).symm⟩
  by_cases hw : ∃ u' : U, (u', w) ∈ F
  · obtain ⟨u', hu'⟩ := hw
    rw [ppbgInl_apply, ppbgInr_of_mem hF hu'] at heq
    exact Sum.inl.inj heq ▸ hu'
  · rw [ppbgInl_apply, ppbgInr_of_not_mem hF (fun u' hu' ↦ hw ⟨u', hu'⟩)] at heq; cases heq
theorem range_ppbgInl_union_range_ppbgInr {F : Set (U × W)} (hF : IsPartialMatching F) :
    Set.range (ppbgInl F) ∪ Set.range (ppbgInr hF) = Set.univ := by
  ext x; simp only [Set.mem_union, Set.mem_range, Set.mem_univ, iff_true]
  cases x with
  | inl u => exact Or.inl ⟨u, rfl⟩
  | inr w => exact Or.inr ⟨w.val, ppbgInr_of_not_mem hF w.not_mem⟩

/-- Canonical digraph on `U ⊕ UnpairedRight W F` represented by `(G, F)`. -/
def ppbgToDigraph (G : SimpleGraph (U ⊕ W)) {F : Set (U × W)} (hF : IsPartialMatching F) :
    Digraph (U ⊕ UnpairedRight W F) where
  Adj x y := ∃ u w, ppbgInl F u = x ∧ ppbgInr hF w = y ∧ G.Adj (.inl u) (.inr w)

@[simp] theorem ppbgToDigraph_adj_inl_ppbgInr (G : SimpleGraph (U ⊕ W)) {F : Set (U × W)}
    (hF : IsPartialMatching F) (u : U) (w : W) :
    (ppbgToDigraph G hF).Adj (.inl u) (ppbgInr hF w) ↔ G.Adj (.inl u) (.inr w) :=
  ⟨fun ⟨_, _, hu', hw', hadj⟩ ↦ by
    cases Sum.inl.inj hu'; cases (ppbgInr hF).injective hw'; exact hadj,
   fun hadj ↦ ⟨u, w, rfl, rfl, hadj⟩⟩
@[simp] theorem not_ppbgToDigraph_adj_inr_left (G : SimpleGraph (U ⊕ W)) {F : Set (U × W)}
    (hF : IsPartialMatching F) (w : UnpairedRight W F) (y : U ⊕ UnpairedRight W F) :
    ¬ (ppbgToDigraph G hF).Adj (.inr w) y := by rintro ⟨_, -, hu, -, -⟩; cases hu

/-- Every `F`-free bipartite graph `(G, F)` represents its canonical digraph `ppbgToDigraph G hF`.
-/
theorem representsDigraph_ppbgToDigraph {G : SimpleGraph (U ⊕ W)} {F : Set (U × W)}
    (hGF : IsFFreeBipartite G F) :
    RepresentsDigraph G F (ppbgToDigraph G hGF.isPartialMatching) :=
  ⟨hGF, ppbgInl F, ppbgInr hGF.isPartialMatching,
    range_ppbgInl_union_range_ppbgInr hGF.isPartialMatching,
    ppbgInl_eq_ppbgInr_iff hGF.isPartialMatching, fun _ _ ↦ Iff.rfl⟩

theorem isLoopless_ppbgToDigraph {G : SimpleGraph (U ⊕ W)} {F : Set (U × W)}
    (hGF : IsFFreeBipartite G F) : (ppbgToDigraph G hGF.isPartialMatching).IsLoopless :=
  (representsDigraph_ppbgToDigraph hGF).isLoopless

/-- Any digraph `D` represented by `(G, F)` is canonically isomorphic to `ppbgToDigraph G hF`. -/
theorem iso_ppbgToDigraph_of_representsDigraph {G : SimpleGraph (U ⊕ W)} {F : Set (U × W)}
    {D : Digraph X} (h : RepresentsDigraph G F D) :
    Nonempty ((ppbgToDigraph G h.1.isPartialMatching).Iso D) := by
  rcases h with ⟨hGF, iU, iW, huniv, hF, hadj⟩
  let hPM := hGF.isPartialMatching
  let φ : U ⊕ UnpairedRight W F → X := fun x ↦ match x with | .inl u => iU u | .inr w => iW w.val
  have hφ_bij : Function.Bijective φ := by
    refine ⟨fun x₁ x₂ heq ↦ ?_, fun x ↦ ?_⟩
    · cases x₁ with
      | inl u₁ => cases x₂ with
        | inl u₂ => exact congrArg Sum.inl (iU.injective heq)
        | inr w₂ => exact (w₂.not_mem u₁ ((hF u₁ w₂.val).mp heq)).elim
      | inr w₁ => cases x₂ with
        | inl u₂ => exact (w₁.not_mem u₂ ((hF u₂ w₁.val).mp heq.symm)).elim
        | inr w₂ => exact congrArg Sum.inr (UnpairedRight.ext (iW.injective heq))
    · have hx : x ∈ Set.range iU ∪ Set.range iW := huniv.symm ▸ Set.mem_univ x
      rcases hx with ⟨u, rfl⟩ | ⟨w, rfl⟩
      · exact ⟨.inl u, rfl⟩
      · by_cases hw : ∃ u : U, (u, w) ∈ F
        · obtain ⟨u, hu⟩ := hw; exact ⟨.inl u, (hF u w).mpr hu⟩
        · exact ⟨.inr ⟨w, fun u hu ↦ hw ⟨u, hu⟩⟩, rfl⟩
  have hφ_inr : ∀ w : W, φ (ppbgInr hPM w) = iW w := fun w ↦ by
    by_cases hw : ∃ u : U, (u, w) ∈ F
    · obtain ⟨u, hu⟩ := hw; rw [ppbgInr_of_mem hPM hu]; exact (hF u w).mpr hu
    · rw [ppbgInr_of_not_mem hPM (fun u hu ↦ hw ⟨u, hu⟩)]
  refine ⟨⟨Equiv.ofBijective φ hφ_bij, fun {x y} ↦ ?_⟩⟩
  change D.Adj (φ x) (φ y) ↔ (ppbgToDigraph G hPM).Adj x y
  rw [hadj]
  refine ⟨fun ⟨u, w, hu, hw, huv⟩ ↦ ⟨u, w, hφ_bij.1 hu, hφ_bij.1 ((hφ_inr w).trans hw), huv⟩, ?_⟩
  rintro ⟨u, w, hu, hw, huv⟩
  subst hu; subst hw
  exact ⟨u, w, rfl, (hφ_inr w).symm, huv⟩

/-- **Uniqueness half of the PPBG--digraph correspondence**: any two digraphs represented by the
same partially paired bipartite graph `(G, F)` are isomorphic. -/
theorem iso_of_representsDigraph {G : SimpleGraph (U ⊕ W)} {F : Set (U × W)}
    {D₁ : Digraph X₁} {D₂ : Digraph X₂}
    (h₁ : RepresentsDigraph G F D₁) (h₂ : RepresentsDigraph G F D₂) : Nonempty (D₁.Iso D₂) := by
  obtain ⟨e₁⟩ := iso_ppbgToDigraph_of_representsDigraph h₁
  obtain ⟨e₂⟩ := iso_ppbgToDigraph_of_representsDigraph h₂
  exact ⟨e₁.symm.trans e₂⟩

/-- **Universal loopless digraph representation**: every loopless digraph `D : Digraph X` is
represented by a partially paired bipartite graph on `(X, X)` with diagonal forbidden matching. -/
theorem exists_representsDigraph_of_isLoopless {D : Digraph X} (hD : D.IsLoopless) :
    ∃ (G : SimpleGraph (X ⊕ X)) (F : Set (X × X)), RepresentsDigraph G F D := by
  classical
  let G : SimpleGraph (X ⊕ X) := ofBiadjMatrix (Matrix.of fun u w ↦ if D.Adj u w then 1 else 0)
  refine ⟨G, {p | p.1 = p.2}, ⟨isBipartiteOn_ofBiadjMatrix _,
    ⟨fun _ _ _ h₁ h₂ ↦ h₁.symm.trans h₂, fun _ _ _ h₁ h₂ ↦ h₁.trans h₂.symm⟩,
    fun u w (huw : u = w) ↦ by subst huw; simp [G, hD.not_adj_self u]⟩,
    (Equiv.refl X).toEmbedding, (Equiv.refl X).toEmbedding,
    by ext x; simp, fun _ _ ↦ Iff.rfl, fun x y ↦ ?_⟩
  simp only [Equiv.refl_toEmbedding, Function.Embedding.refl_apply, G, ofBiadjMatrix_adj_inl_inr,
    Matrix.of_apply, ite_eq_left_iff, zero_ne_one, imp_false, not_not]
  exact ⟨fun h ↦ ⟨x, y, rfl, rfl, h⟩, fun ⟨_, _, rfl, rfl, h⟩ ↦ h⟩

/-- **Active-vertex PPBG representation**: every loopless digraph `D : Digraph X` without isolated
vertices is represented by a PPBG `(G, F)` on its positive out-degree class
`U = {x : X // ∃ y, D.Adj x y}` and positive in-degree class `W = {x : X // ∃ y, D.Adj y x}`,
in which every vertex of `U` and `W` has positive degree in `G`. -/
theorem exists_active_representsDigraph_of_isNoIsolatedDigraph {D : Digraph X}
    (hD : IsNoIsolatedDigraph D) :
    let U := {x : X // ∃ y, D.Adj x y}
    let W := {x : X // ∃ y, D.Adj y x}
    ∃ (G : SimpleGraph (U ⊕ W)) (F : Set (U × W)),
      RepresentsDigraph G F D ∧
        (∀ u : U, ∃ w : W, G.Adj (.inl u) (.inr w)) ∧
        ∀ w : W, ∃ u : U, G.Adj (.inl u) (.inr w) := by
  classical
  intro U W
  let G : SimpleGraph (U ⊕ W) :=
    ofBiadjMatrix (Matrix.of fun (u : U) (w : W) ↦ if D.Adj u.1 w.1 then 1 else 0)
  refine ⟨G, {p | p.1.1 = p.2.1}, ⟨⟨isBipartiteOn_ofBiadjMatrix _,
    ⟨fun _ _ _ h₁ h₂ ↦ Subtype.ext (h₁.symm.trans h₂),
     fun _ _ _ h₁ h₂ ↦ Subtype.ext (h₁.trans h₂.symm)⟩,
    fun u w (huw : u.1 = w.1) ↦ by simp [G, huw, hD.1.not_adj_self w.1]⟩,
    ⟨Subtype.val, Subtype.val_injective⟩, ⟨Subtype.val, Subtype.val_injective⟩, ?_,
    fun _ _ ↦ Iff.rfl, ?_⟩,
    fun u ↦ let ⟨y, hy⟩ := u.2; ⟨⟨y, u.1, hy⟩, by simp [G, hy]⟩,
    fun w ↦ let ⟨y, hy⟩ := w.2; ⟨⟨y, w.1, hy⟩, by simp [G, hy]⟩⟩
  · ext x; simp only [Set.mem_union, Set.mem_range, Set.mem_univ, iff_true]
    exact (hD.2 x).imp (fun h ↦ ⟨⟨x, h⟩, rfl⟩) (fun h ↦ ⟨⟨x, h⟩, rfl⟩)
  · intro x y
    simp only [Function.Embedding.coeFn_mk, G, ofBiadjMatrix_adj_inl_inr, Matrix.of_apply,
      ite_eq_left_iff, zero_ne_one, imp_false, not_not]
    exact ⟨fun hxy ↦ ⟨⟨x, y, hxy⟩, ⟨y, x, hxy⟩, rfl, rfl, hxy⟩,
      fun ⟨_, _, hu, hw, hxy⟩ ↦ hu ▸ hw ▸ hxy⟩

@[simp] theorem outDegree_ppbgToDigraph_inl [Fintype U] [Fintype W] (G : SimpleGraph (U ⊕ W))
    {F : Set (U × W)} (hF : IsPartialMatching F) (u : U) :
    (ppbgToDigraph G hF).outDegree (.inl u) = leftDeg G u := by
  rw [Digraph.outDegree_def, leftDeg_def]
  have heq : (ppbgToDigraph G hF).outNeighborSet (.inl u) =
      ppbgInr hF '' {w : W | G.Adj (.inl u) (.inr w)} := by
    ext y; simp only [Digraph.mem_outNeighborSet_iff, Set.mem_image, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, w, hu', hw, hadj⟩ ↦ by cases Sum.inl.inj hu'; exact ⟨w, hadj, hw⟩,
      fun ⟨w, hadj, hw⟩ ↦ ⟨u, w, rfl, hw, hadj⟩⟩
  rw [heq, Set.ncard_image_of_injective _ (ppbgInr hF).injective]

@[simp] theorem outDegree_ppbgToDigraph_inr [Fintype U] [Fintype W] (G : SimpleGraph (U ⊕ W))
    {F : Set (U × W)} (hF : IsPartialMatching F) (w : UnpairedRight W F) :
    (ppbgToDigraph G hF).outDegree (.inr w) = 0 :=
  Digraph.outDegree_eq_zero_iff.mpr (not_ppbgToDigraph_adj_inr_left G hF w)

@[simp] theorem inDegree_ppbgToDigraph_ppbgInr [Fintype U] [Fintype W] (G : SimpleGraph (U ⊕ W))
    {F : Set (U × W)} (hF : IsPartialMatching F) (w : W) :
    (ppbgToDigraph G hF).inDegree (ppbgInr hF w) = rightDeg G w := by
  rw [Digraph.inDegree_def, rightDeg_def]
  have heq : (ppbgToDigraph G hF).inNeighborSet (ppbgInr hF w) =
      Sum.inl '' {u : U | G.Adj (.inl u) (.inr w)} := by
    ext x; simp only [Digraph.mem_inNeighborSet_iff, Set.mem_image, Set.mem_ofPred_eq]
    exact ⟨fun ⟨u, _, hu, hw', hadj⟩ ↦ by cases (ppbgInr hF).injective hw'; exact ⟨u, hadj, hu⟩,
      fun ⟨u, hadj, hu⟩ ↦ ⟨u, w, hu, rfl, hadj⟩⟩
  rw [heq, Set.ncard_image_of_injective _ Sum.inl_injective]

theorem inDegree_ppbgToDigraph_inl_of_unpaired [Fintype U] [Fintype W] (G : SimpleGraph (U ⊕ W))
    {F : Set (U × W)} (hF : IsPartialMatching F) {u : U} (hu : ∀ w : W, (u, w) ∉ F) :
    (ppbgToDigraph G hF).inDegree (.inl u) = 0 :=
  Digraph.inDegree_eq_zero_iff.mpr fun _ ⟨_, w, _, hw, _⟩ ↦
    hu w ((ppbgInl_eq_ppbgInr_iff hF u w).mp hw.symm)

/-! ### 5. `F`-Free Realizations and Digraphic Equivalence -/

/-- The set `𝒢(C, D, F)` of all labeled `F`-free bipartite realizations of `(C, D)` on `(U, W)`. -/
def fFreeRealizations (C : U → ℕ) (D : W → ℕ) (F : Set (U × W)) : Set (SimpleGraph (U ⊕ W)) :=
  {G | IsFFreeBipartite G F ∧ leftDeg G = C ∧ rightDeg G = D}

/-- A triple `(C, D, F)` is *`F`-free graphic* if `fFreeRealizations C D F` is nonempty. -/
def IsFFreeGraphic (C : U → ℕ) (D : W → ℕ) (F : Set (U × W)) : Prop :=
  (fFreeRealizations C D F).Nonempty

lemma fFreeRealizations_def (C : U → ℕ) (D : W → ℕ) (F : Set (U × W)) :
    fFreeRealizations C D F = {G | IsFFreeBipartite G F ∧ leftDeg G = C ∧ rightDeg G = D} := rfl
@[simp, grind =] theorem mem_fFreeRealizations_iff {C : U → ℕ} {D : W → ℕ} {F : Set (U × W)}
    {G : SimpleGraph (U ⊕ W)} :
    G ∈ fFreeRealizations C D F ↔ IsFFreeBipartite G F ∧ leftDeg G = C ∧ rightDeg G = D := Iff.rfl
lemma isFFreeGraphic_def (C : U → ℕ) (D : W → ℕ) (F : Set (U × W)) :
    IsFFreeGraphic C D F ↔ (fFreeRealizations C D F).Nonempty := Iff.rfl
theorem isFFreeGraphic_iff (C : U → ℕ) (D : W → ℕ) (F : Set (U × W)) :
    IsFFreeGraphic C D F ↔ ∃ G : SimpleGraph (U ⊕ W),
      IsFFreeBipartite G F ∧ leftDeg G = C ∧ rightDeg G = D := Iff.rfl
@[simp] theorem fFreeRealizations_empty (C : U → ℕ) (D : W → ℕ) :
    fFreeRealizations C D ∅ = bipartiteRealizations C D := by ext G; simp
@[simp] theorem isFFreeGraphic_empty (C : U → ℕ) (D : W → ℕ) :
    IsFFreeGraphic C D ∅ ↔ IsBipartiteGraphic C D := by
  simp [isFFreeGraphic_def, isBipartiteGraphic_def]
theorem fFreeRealizations_subset_bipartiteRealizations (C : U → ℕ) (D : W → ℕ) (F : Set (U × W)) :
    fFreeRealizations C D F ⊆ bipartiteRealizations C D :=
  fun _ ⟨hGF, hC, hD⟩ ↦ ⟨hGF.isBipartiteOn, hC, hD⟩
theorem IsFFreeGraphic.isBipartiteGraphic {C : U → ℕ} {D : W → ℕ} {F : Set (U × W)}
    (h : IsFFreeGraphic C D F) : IsBipartiteGraphic C D :=
  h.mono (fFreeRealizations_subset_bipartiteRealizations C D F)
theorem IsFFreeGraphic.isPartialMatching {C : U → ℕ} {D : W → ℕ} {F : Set (U × W)}
    (h : IsFFreeGraphic C D F) : IsPartialMatching F := by
  rcases h with ⟨_, hGF, -, -⟩; exact hGF.isPartialMatching
theorem fFreeRealizations_finite [Finite U] [Finite W] (C : U → ℕ) (D : W → ℕ) (F : Set (U × W)) :
    (fFreeRealizations C D F).Finite := Set.toFinite _
theorem ncard_fFreeRealizations_pos_iff [Finite U] [Finite W] (C : U → ℕ) (D : W → ℕ)
    (F : Set (U × W)) : 0 < (fFreeRealizations C D F).ncard ↔ IsFFreeGraphic C D F :=
  Set.ncard_pos (fFreeRealizations_finite C D F)

/-- Relabeling `(U, W)` preserves the cardinality of `fFreeRealizations`. -/
theorem ncard_fFreeRealizations_comp_equiv (eU : U' ≃ U) (eW : W' ≃ W)
    (C : U → ℕ) (D : W → ℕ) (F : Set (U × W)) :
    (fFreeRealizations (C ∘ eU) (D ∘ eW) (relabelMatching eU eW F)).ncard =
      (fFreeRealizations C D F).ncard := by
  have himg : fFreeRealizations (C ∘ eU) (D ∘ eW) (relabelMatching eU eW F) =
      relabelBipartite eU eW '' fFreeRealizations C D F := by
    ext G'; simp only [mem_fFreeRealizations_iff, Set.mem_image]
    refine ⟨fun ⟨hGF', hC, hD⟩ ↦ ⟨relabelBipartite eU.symm eW.symm G',
      ⟨by simpa using (isFFreeBipartite_relabel_iff eU.symm eW.symm G' _).mpr hGF',
        by ext u; simpa [leftDeg_relabelBipartite] using congrFun hC (eU.symm u),
        by ext w; simpa [rightDeg_relabelBipartite] using congrFun hD (eW.symm w)⟩,
      relabelBipartite_apply_symm eU eW G'⟩, ?_⟩
    rintro ⟨G, ⟨hGF, rfl, rfl⟩, rfl⟩
    exact ⟨(isFFreeBipartite_relabel_iff eU eW G F).mpr hGF,
      leftDeg_relabelBipartite eU eW G, rightDeg_relabelBipartite eU eW G⟩
  rw [himg, Set.ncard_image_of_injective]
  intro G₁ G₂ h; simpa using congrArg (relabelBipartite eU.symm eW.symm) h

/-- `F`-free graphicality is invariant under simultaneous relabeling of `U`, `W`, and `F`. -/
@[simp, grind =] theorem isFFreeGraphic_comp_equiv (eU : U' ≃ U) (eW : W' ≃ W)
    (C : U → ℕ) (D : W → ℕ) (F : Set (U × W)) :
    IsFFreeGraphic (C ∘ eU) (D ∘ eW) (relabelMatching eU eW F) ↔ IsFFreeGraphic C D F := by
  refine ⟨fun ⟨G', hGF', hC, hD⟩ ↦ ⟨relabelBipartite eU.symm eW.symm G',
    by simpa using (isFFreeBipartite_relabel_iff eU.symm eW.symm G' _).mpr hGF',
    by ext u; simpa [leftDeg_relabelBipartite] using congrFun hC (eU.symm u),
    by ext w; simpa [rightDeg_relabelBipartite] using congrFun hD (eW.symm w)⟩, ?_⟩
  rintro ⟨G, hGF, rfl, rfl⟩
  exact ⟨relabelBipartite eU eW G, (isFFreeBipartite_relabel_iff eU eW G F).mpr hGF,
    leftDeg_relabelBipartite eU eW G, rightDeg_relabelBipartite eU eW G⟩

/-- Out-degree function on `U ⊕ UnpairedRight W F` induced by `C : U → ℕ`. -/
def ppbgOutDeg (C : U → ℕ) (F : Set (U × W)) : U ⊕ UnpairedRight W F → ℕ
  | .inl u => C u
  | .inr _ => 0
/-- In-degree function on `U ⊕ UnpairedRight W F` induced by `D : W → ℕ` and `F`. -/
noncomputable def ppbgInDeg (D : W → ℕ) (F : Set (U × W)) : U ⊕ UnpairedRight W F → ℕ
  | .inl u => by classical exact if h : ∃ w : W, (u, w) ∈ F then D h.choose else 0
  | .inr w => D w.val
@[simp] theorem ppbgOutDeg_inl (C : U → ℕ) (F : Set (U × W)) (u : U) :
    ppbgOutDeg C F (.inl u) = C u := rfl
@[simp] theorem ppbgOutDeg_inr (C : U → ℕ) (F : Set (U × W)) (w : UnpairedRight W F) :
    ppbgOutDeg C F (.inr w) = 0 := rfl
@[simp] theorem ppbgInDeg_inr (D : W → ℕ) (F : Set (U × W)) (w : UnpairedRight W F) :
    ppbgInDeg D F (.inr w) = D w.val := rfl
theorem ppbgInDeg_inl_of_mem {F : Set (U × W)} (hF : IsPartialMatching F) (D : W → ℕ)
    {u : U} {w : W} (huw : (u, w) ∈ F) : ppbgInDeg D F (.inl u) = D w := by
  classical
  have hex : ∃ w' : W, (u, w') ∈ F := ⟨w, huw⟩
  simp only [ppbgInDeg, hex, ↓reduceDIte]
  exact congrArg D (hF.1 hex.choose_spec huw)
theorem ppbgInDeg_inl_of_not_mem (D : W → ℕ) {F : Set (U × W)} {u : U}
    (hu : ∀ w : W, (u, w) ∉ F) : ppbgInDeg D F (.inl u) = 0 := by
  classical
  have hno : ¬ ∃ w' : W, (u, w') ∈ F := fun ⟨w, hw⟩ ↦ hu w hw
  simp only [ppbgInDeg, hno, ↓reduceDIte]
@[simp] theorem ppbgInDeg_ppbgInr {F : Set (U × W)} (hF : IsPartialMatching F) (D : W → ℕ)
    (w : W) : ppbgInDeg D F (ppbgInr hF w) = D w := by
  by_cases hw : ∃ u : U, (u, w) ∈ F
  · obtain ⟨u, hu⟩ := hw; rw [ppbgInr_of_mem hF hu, ppbgInDeg_inl_of_mem hF D hu]
  · rw [ppbgInr_of_not_mem hF (fun u hu ↦ hw ⟨u, hu⟩), ppbgInDeg_inr]

/-- **Exact `F`-free graphicality--digraphic equivalence**: for any partial matching `F ⊆ U × W`
on finite classes, `(C, D)` has an `F`-free bipartite realization iff
`(ppbgOutDeg C F, ppbgInDeg D F)` is digraphic on `U ⊕ UnpairedRight W F`. -/
theorem isFFreeGraphic_iff_isDigraphic [Fintype U] [Fintype W] (C : U → ℕ) (D : W → ℕ)
    {F : Set (U × W)} (hF : IsPartialMatching F) :
    IsFFreeGraphic C D F ↔ Digraph.IsDigraphic (ppbgOutDeg C F) (ppbgInDeg D F) := by
  classical
  constructor
  · rintro ⟨G, hGF, rfl, rfl⟩
    refine ⟨ppbgToDigraph G hF, isLoopless_ppbgToDigraph hGF, ?_, ?_⟩
    · rintro (u | w) <;> [exact outDegree_ppbgToDigraph_inl G hF u;
        exact outDegree_ppbgToDigraph_inr G hF w]
    · rintro (u | w)
      · by_cases hu : ∃ w : W, (u, w) ∈ F
        · obtain ⟨w, huw⟩ := hu
          rw [← ppbgInr_of_mem hF huw, inDegree_ppbgToDigraph_ppbgInr,
            ppbgInDeg_ppbgInr hF (rightDeg G) w]
        · rw [inDegree_ppbgToDigraph_inl_of_unpaired G hF (fun w hw ↦ hu ⟨w, hw⟩),
            ppbgInDeg_inl_of_not_mem (rightDeg G) (fun w hw ↦ hu ⟨w, hw⟩)]
      · simpa [ppbgInr_of_not_mem hF w.not_mem] using inDegree_ppbgToDigraph_ppbgInr G hF w.val
  · rintro ⟨D₀, hloop, hout, hin⟩
    let G : SimpleGraph (U ⊕ W) :=
      ofBiadjMatrix (Matrix.of fun u w ↦ if D₀.Adj (.inl u) (ppbgInr hF w) then 1 else 0)
    refine ⟨G, ⟨isBipartiteOn_ofBiadjMatrix _, hF, fun u w huw ↦ ?_⟩, ?_, ?_⟩
    · rw [ofBiadjMatrix_adj_inl_inr, Matrix.of_apply, ppbgInr_of_mem hF huw]
      simp [hloop.not_adj_self (.inl u)]
    · ext u
      have hout_u : C u = D₀.outDegree (.inl u) := (hout (.inl u)).symm
      rw [hout_u, Digraph.outDegree_def, leftDeg_def]
      have heq : D₀.outNeighborSet (.inl u) =
          ppbgInr hF '' {w : W | G.Adj (.inl u) (.inr w)} := by
        ext y; simp only [Digraph.mem_outNeighborSet_iff, Set.mem_image, Set.mem_ofPred_eq, G,
          ofBiadjMatrix_adj_inl_inr, Matrix.of_apply, ite_eq_left_iff, zero_ne_one, imp_false,
          not_not]
        refine ⟨fun hadj ↦ ?_, fun ⟨w, hadj, hw⟩ ↦ hw ▸ hadj⟩
        cases y with
        | inl u' =>
          by_cases hu' : ∃ w : W, (u', w) ∈ F
          · obtain ⟨w, hu'w⟩ := hu'
            exact ⟨w, ppbgInr_of_mem hF hu'w ▸ hadj, ppbgInr_of_mem hF hu'w⟩
          · have hin0 := (hin (.inl u')).trans (ppbgInDeg_inl_of_not_mem D (fun w hw ↦ hu' ⟨w, hw⟩))
            exact ((Digraph.inDegree_eq_zero_iff.mp hin0) (.inl u) hadj).elim
        | inr w =>
          exact ⟨w.val, ppbgInr_of_not_mem hF w.not_mem ▸ hadj, ppbgInr_of_not_mem hF w.not_mem⟩
      rw [heq, Set.ncard_image_of_injective _ (ppbgInr hF).injective]
    · ext w
      rw [← ppbgInDeg_ppbgInr hF D w, ← hin (ppbgInr hF w), Digraph.inDegree_def, rightDeg_def]
      have heq : D₀.inNeighborSet (ppbgInr hF w) =
          Sum.inl '' {u : U | G.Adj (.inl u) (.inr w)} := by
        ext x; simp only [Digraph.mem_inNeighborSet_iff, Set.mem_image, Set.mem_ofPred_eq, G,
          ofBiadjMatrix_adj_inl_inr, Matrix.of_apply, ite_eq_left_iff, zero_ne_one, imp_false,
          not_not]
        refine ⟨fun hadj ↦ ?_, fun ⟨u, hadj, hu⟩ ↦ hu ▸ hadj⟩
        cases x with
        | inl u => exact ⟨u, hadj, rfl⟩
        | inr w' =>
          have hout0 : D₀.outDegree (.inr w') = 0 := hout (.inr w')
          exact ((Digraph.outDegree_eq_zero_iff.mp hout0) (ppbgInr hF w) hadj).elim
      rw [heq, Set.ncard_image_of_injective _ Sum.inl_injective]

end PPBG


/-! ### 7. Concrete Sanity and Sharpness Witnesses on `Fin 3` -/

section Witnesses

/-- Concrete benchmark on `Fin 3 × Fin 3`: `(![2, 2, 1], ![2, 2, 1])` is a graphic `(3, 3)`-bidegree
sequence (`F = ∅`), whereas for the partial matching `F₀ = {(0, 0), (1, 1)}` of size `2` it has no
`F₀`-free realization. -/
theorem isBipartiteGraphic_and_not_isFFreeGraphic_fin3 :
    let C : Fin 3 → ℕ := ![2, 2, 1]
    let D : Fin 3 → ℕ := ![2, 2, 1]
    let F₀ : Set (Fin 3 × Fin 3) := {(0, 0), (1, 1)}
    IsBidegreeSeq C D ∧ IsBipartiteGraphic C D ∧ IsPartialMatching F₀ ∧ F₀.ncard = 2 ∧
      ¬ IsFFreeGraphic C D F₀ := by
  intro C D F₀
  have hCD : IsBidegreeSeq C D :=
    ⟨fun i ↦ by fin_cases i <;> decide, fun j ↦ by fin_cases j <;> decide, by decide⟩
  have hC : Antitone C := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [C]
  have hBip : IsBipartiteGraphic C D := by
    rw [isBipartiteGraphic_iff_zverovich hCD hC]; intro k hk
    have := hk.1; have := hk.2.1
    interval_cases k <;> simp [Matrix.isDropIndex_iff, C, D, sum_filter, Fin.sum_univ_three] at hk ⊢
  have hPM : IsPartialMatching F₀ :=
    ⟨fun u w₁ w₂ h₁ h₂ ↦ by fin_cases u <;> fin_cases w₁ <;> fin_cases w₂ <;> simp_all [F₀],
     fun u₁ u₂ w h₁ h₂ ↦ by fin_cases u₁ <;> fin_cases u₂ <;> fin_cases w <;> simp_all [F₀]⟩
  have hcard : F₀.ncard = 2 := by
    have heq : F₀ = (↑({(0, 0), (1, 1)} : Finset (Fin 3 × Fin 3)) : Set (Fin 3 × Fin 3)) := by
      ext p; simp [F₀]
    rw [heq, Set.ncard_coe_finset]; decide
  refine ⟨hCD, hBip, hPM, hcard, ?_⟩
  rintro ⟨G, hGF, hleft, hright⟩
  have h00 : ¬ G.Adj (.inl 0) (.inr 0) := hGF.not_adj_of_mem (by simp [F₀])
  have h11 : ¬ G.Adj (.inl 1) (.inr 1) := hGF.not_adj_of_mem (by simp [F₀])
  classical
  have hl0 : #(univ.filter fun w : Fin 3 ↦ G.Adj (.inl 0) (.inr w)) = 2 :=
    (leftDeg_eq_card_filter G 0).symm.trans (congrFun hleft 0)
  have hl1 : #(univ.filter fun w : Fin 3 ↦ G.Adj (.inl 1) (.inr w)) = 2 :=
    (leftDeg_eq_card_filter G 1).symm.trans (congrFun hleft 1)
  have hr2 : #(univ.filter fun u : Fin 3 ↦ G.Adj (.inl u) (.inr 2)) = 1 :=
    (rightDeg_eq_card_filter G 2).symm.trans (congrFun hright 2)
  have hadj02 : G.Adj (.inl 0) (.inr 2) := by
    by_contra hno
    have hsub : (univ.filter fun w : Fin 3 ↦ G.Adj (.inl 0) (.inr w)) ⊆ {1} := fun w hw ↦ by
      have hw' := (mem_filter.mp hw).2; fin_cases w <;> simp_all
    have := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton 1); omega
  have hadj12 : G.Adj (.inl 1) (.inr 2) := by
    by_contra hno
    have hsub : (univ.filter fun w : Fin 3 ↦ G.Adj (.inl 1) (.inr w)) ⊆ {0} := fun w hw ↦ by
      have hw' := (mem_filter.mp hw).2; fin_cases w <;> simp_all
    have := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton 0); omega
  have hsub2 : ({0, 1} : Finset (Fin 3)) ⊆ univ.filter fun u : Fin 3 ↦ G.Adj (.inl u) (.inr 2) := by
    intro u hu; rcases mem_insert.mp hu with rfl | hu'
    · simp [hadj02]
    · rw [mem_singleton.mp hu']; simp [hadj12]
  have hle2 := Finset.card_le_card hsub2
  have hc2 : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
  omega


end Witnesses

end Papers.arxiv_2610_35777
