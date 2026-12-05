/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zsuzsanna Jankó, Attila Joó, "Well-order
   a flame", arXiv:2602.01184v1, https://arxiv.org/abs/2602.01184. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Network.Flame
public import PaperLib.Combinatorics.Network.PymLinking

/-!
# Rooted Digraphs, Contractions, and Directed Walk Edge Sets (arXiv:2602.01184v1, Section 2)

Develops the Section 2 digraph, contraction, and directed-walk edge-set and restriction-lifting
infrastructure for Jankó–Joó (*Well-order a flame*, `arXiv:2602.01184v1`) on
`DirectedMultigraph V E` and `TauCeti.ArrowWalk`.

## Main declarations

- **Rooted digraphs, subdigraphs, and in-cuts**: `restrict`, `inCut`, `inEdgesAt`,
  `inCut_singleton_eq_inEdgesAt`.
- **Set and root contraction**: `ContractVert`, `contractMap`, `contractSet`, `contractToRoot`,
  `isLoopless_contractSet`, `isRooted_contractSet`, `isLoopless_contractToRoot`,
  `isRooted_contractToRoot`.
- **Directed walk edge sets and subdigraph lifting**: `edgeSet`, `edgeFinset`, `lastEdge`,
  `mapRestrict`, `liftRestrict`.

## Source correspondence

`Well-order_a_flame.tex` (`arXiv:2602.01184v1`, Section 2,
lines 174–200):
- Digraphs, subdigraphs, in-cuts $\delta_D(X)$, $\delta_D(v)$, and rootedness: `restrict`,
  `inCut`, `inEdgesAt`.
- Vertex-set contraction and contraction to root: `ContractVert`, `contractMap`, `contractSet`,
  `contractToRoot`.
- Finite directed paths, edge sets, and restriction walks: `edgeSet`, `edgeFinset`, `lastEdge`,
  `mapRestrict`, `liftRestrict`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_01184

open DirectedMultigraph TauCeti TauCeti.ArrowWalk

/-! ### 1. Rooted Digraphs, Spanning Subdigraphs, and In-Cuts -/

section RootedAndInCut

variable {V E : Type*}

theorem isRooted_tgt_ne {G : DirectedMultigraph V E} {r : V} (hr : G.IsRooted r) (e : E) :
    G.tgt e ≠ r := hr e

/-- The spanning subdigraph `(V, F)` of `G` obtained by restricting to edge subset `F : Set E`. -/
def restrict (G : DirectedMultigraph V E) (F : Set E) : DirectedMultigraph V F where
  src e := G.src e.1
  tgt e := G.tgt e.1

@[simp, grind =]
theorem restrict_src (G : DirectedMultigraph V E) (F : Set E) (e : F) :
    (restrict G F).src e = G.src e.1 := rfl

@[simp, grind =]
theorem restrict_tgt (G : DirectedMultigraph V E) (F : Set E) (e : F) :
    (restrict G F).tgt e = G.tgt e.1 := rfl

/-- Restricting a loopless directed multigraph to an edge subset preserves looplessness. -/
theorem isLoopless_restrict {G : DirectedMultigraph V E} (hG : G.IsLoopless) (F : Set E) :
    (restrict G F).IsLoopless := by
  rw [isLoopless_def] at hG ⊢; exact fun e ↦ hG e.1

/-- Restricting an `r`-rooted directed multigraph to an edge subset preserves rootedness at `r`. -/
theorem isRooted_restrict {G : DirectedMultigraph V E} {r : V} (hr : G.IsRooted r) (F : Set E) :
    (restrict G F).IsRooted r := by
  rw [isRooted_iff] at hr ⊢; exact fun e ↦ hr e.1

/-- The in-cut `δ_F(X)` of edges in `F` whose tail lies outside `X` and whose head lies in `X`. -/
def inCut (G : DirectedMultigraph V E) (F : Set E) (X : Set V) : Set E :=
  {e ∈ F | G.src e ∉ X ∧ G.tgt e ∈ X}

theorem inCut_def (G : DirectedMultigraph V E) (F : Set E) (X : Set V) :
    inCut G F X = {e ∈ F | G.src e ∉ X ∧ G.tgt e ∈ X} := rfl

@[simp, grind =]
theorem mem_inCut {G : DirectedMultigraph V E} {F : Set E} {X : Set V} {e : E} :
    e ∈ inCut G F X ↔ e ∈ F ∧ G.src e ∉ X ∧ G.tgt e ∈ X := Iff.rfl

@[simp] theorem inCut_empty (G : DirectedMultigraph V E) (X : Set V) :
    inCut G ∅ X = ∅ := by ext e; simp

@[simp] theorem inCut_empty_right (G : DirectedMultigraph V E) (F : Set E) :
    inCut G F ∅ = ∅ := by ext e; simp

@[simp] theorem inCut_univ (G : DirectedMultigraph V E) (F : Set E) :
    inCut G F Set.univ = ∅ := by ext e; simp

theorem inCut_subset (G : DirectedMultigraph V E) (F : Set E) (X : Set V) :
    inCut G F X ⊆ F := fun _ he ↦ he.1

theorem inCut_mono {G : DirectedMultigraph V E} {F₁ F₂ : Set E} (h : F₁ ⊆ F₂) (X : Set V) :
    inCut G F₁ X ⊆ inCut G F₂ X := fun _ he ↦ ⟨h he.1, he.2⟩

theorem inCut_insert (G : DirectedMultigraph V E) (e : E) (F : Set E) (X : Set V) :
    inCut G (insert e F) X =
      (by
        classical
        exact if G.src e ∉ X ∧ G.tgt e ∈ X then insert e (inCut G F X) else inCut G F X) := by
  classical
  ext a; split_ifs with ha <;> simp only [mem_inCut, Set.mem_insert_iff]
  · exact ⟨fun ⟨h, hst⟩ ↦ h.elim Or.inl fun haF ↦ Or.inr ⟨haF, hst⟩,
      fun h ↦ h.elim (fun he ↦ ⟨Or.inl he, he ▸ ha⟩) fun ⟨haF, hst⟩ ↦ ⟨Or.inr haF, hst⟩⟩
  · exact ⟨fun ⟨h, hst⟩ ↦ ⟨h.elim (fun he ↦ (ha (he ▸ hst)).elim) id, hst⟩,
      fun ⟨haF, hst⟩ ↦ ⟨Or.inr haF, hst⟩⟩

theorem inCut_sdiff (G : DirectedMultigraph V E) (F₁ F₂ : Set E) (X : Set V) :
    inCut G (F₁ \ F₂) X = inCut G F₁ X \ inCut G F₂ X := by
  ext e; simp only [mem_inCut, Set.mem_sdiff]; tauto

theorem inCut_union (G : DirectedMultigraph V E) (F₁ F₂ : Set E) (X : Set V) :
    inCut G (F₁ ∪ F₂) X = inCut G F₁ X ∪ inCut G F₂ X := by
  ext e; simp only [mem_inCut, Set.mem_union]; tauto

theorem inCut_sdiff_singleton_of_src_mem {G : DirectedMultigraph V E} {F : Set E} {X : Set V}
    {e : E} (he : G.src e ∈ X) : inCut G (F \ {e}) X = inCut G F X := by
  ext a; simp only [mem_inCut, Set.mem_sdiff, Set.mem_singleton_iff]
  exact ⟨fun ⟨⟨h, _⟩, hst⟩ ↦ ⟨h, hst⟩, fun ⟨h, h1, h2⟩ ↦ ⟨⟨h, fun hae ↦ h1 (hae ▸ he)⟩, h1, h2⟩⟩

theorem inCut_sUnion_subset (G : DirectedMultigraph V E) (F : Set E) (ℱ : Set (Set V)) :
    inCut G F (⋃₀ ℱ) ⊆ ⋃ T ∈ ℱ, inCut G F T := by
  rintro e ⟨heF, hsrc, T, hT, htgt⟩
  exact Set.mem_iUnion₂.mpr ⟨T, hT, heF, fun hs ↦ hsrc ⟨T, hT, hs⟩, htgt⟩

theorem inCut_sInter_subset (G : DirectedMultigraph V E) (F : Set E) (ℱ : Set (Set V)) :
    inCut G F (⋂₀ ℱ) ⊆ ⋃ T ∈ ℱ, inCut G F T := by
  rintro e ⟨heF, hsrc, htgt⟩
  simp only [Set.mem_sInter, not_forall] at hsrc
  obtain ⟨T, hT, hs⟩ := hsrc
  exact Set.mem_iUnion₂.mpr ⟨T, hT, heF, hs, htgt T hT⟩

/-- The set `δ_F(v)` of edges in `F` whose target is `v`. -/
def inEdgesAt (G : DirectedMultigraph V E) (F : Set E) (v : V) : Set E :=
  {e ∈ F | G.tgt e = v}

theorem inEdgesAt_def (G : DirectedMultigraph V E) (F : Set E) (v : V) :
    inEdgesAt G F v = {e ∈ F | G.tgt e = v} := rfl

@[simp, grind =]
theorem mem_inEdgesAt {G : DirectedMultigraph V E} {F : Set E} {v : V} {e : E} :
    e ∈ inEdgesAt G F v ↔ e ∈ F ∧ G.tgt e = v := Iff.rfl

@[simp] theorem inEdgesAt_empty (G : DirectedMultigraph V E) (v : V) :
    inEdgesAt G ∅ v = ∅ := by ext e; simp

theorem inEdgesAt_subset (G : DirectedMultigraph V E) (F : Set E) (v : V) :
    inEdgesAt G F v ⊆ F := fun _ he ↦ he.1

theorem inEdgesAt_mono {G : DirectedMultigraph V E} {F₁ F₂ : Set E} (h : F₁ ⊆ F₂) (v : V) :
    inEdgesAt G F₁ v ⊆ inEdgesAt G F₂ v := fun _ he ↦ ⟨h he.1, he.2⟩

theorem inCut_singleton_subset_inEdgesAt (G : DirectedMultigraph V E) (F : Set E) (v : V) :
    inCut G F {v} ⊆ inEdgesAt G F v := fun _ he ↦ ⟨he.1, he.2.2⟩

/-- For a loopless digraph, `inCut G F {v}` coincides with `inEdgesAt G F v`. -/
theorem inCut_singleton_eq_inEdgesAt {G : DirectedMultigraph V E} (hG : G.IsLoopless)
    (F : Set E) (v : V) : inCut G F {v} = inEdgesAt G F v := by
  ext e; simp only [mem_inCut, Set.mem_singleton_iff, mem_inEdgesAt]
  exact ⟨fun ⟨heF, _, ht⟩ ↦ ⟨heF, ht⟩, fun ⟨heF, ht⟩ ↦ ⟨heF, fun hs ↦ hG e (hs.trans ht.symm), ht⟩⟩

/-- An `r`-rooted directed multigraph has no edges entering `r`. -/
theorem isRooted_inEdgesAt_eq_empty {G : DirectedMultigraph V E} {r : V} (hr : G.IsRooted r)
    (F : Set E) : inEdgesAt G F r = ∅ := by
  ext e; simp only [mem_inEdgesAt, Set.mem_empty_iff_false, iff_false, not_and]
  exact fun _ ↦ isRooted_tgt_ne hr e

end RootedAndInCut

/-! ### 2. Contraction of a Vertex Set and Contraction to the Root -/

section Contraction

variable {V E : Type*}

/-- Vertex type `(V \ U) ∪ {u}` obtained by contracting `U` to `u`. -/
abbrev ContractVert (U : Set V) (u : V) : Type _ :=
  {x : V // x ∉ U ∨ x = u}

/-- Canonical surjection `V → ContractVert U u` sending every vertex in `U` to `u`. -/
noncomputable def contractMap (U : Set V) (u x : V) : ContractVert U u := by
  classical exact if hx : x ∈ U then ⟨u, Or.inr rfl⟩ else ⟨x, Or.inl hx⟩

@[simp] theorem contractMap_mem {U : Set V} (u : V) {x : V} (hx : x ∈ U) :
    contractMap U u x = ⟨u, Or.inr rfl⟩ := by classical simp [contractMap, hx]

@[simp] theorem contractMap_notMem {U : Set V} (u : V) {x : V} (hx : x ∉ U) :
    contractMap U u x = ⟨x, Or.inl hx⟩ := by classical simp [contractMap, hx]

@[simp] theorem contractMap_self (U : Set V) (u : V) :
    contractMap U u u = ⟨u, Or.inr rfl⟩ := by
  classical
  by_cases hu : u ∈ U
  · exact contractMap_mem u hu
  · exact Subtype.ext (congrArg Subtype.val (contractMap_notMem u hu))

theorem contractMap_eq_contracted_iff {U : Set V} {u : V} (hu : u ∈ U) (x : V) :
    contractMap U u x = ⟨u, Or.inr rfl⟩ ↔ x ∈ U :=
  ⟨fun h ↦ by_contra fun hx ↦ by
      rw [contractMap_notMem u hx] at h
      have hval : x = u := congrArg Subtype.val h
      exact hx (hval ▸ hu),
    contractMap_mem u⟩

/-- Digraph obtained by contracting a vertex set `U` to `u`, deleting edges with both endpoints
in `U`. -/
noncomputable def contractSet (G : DirectedMultigraph V E) (U : Set V) (u : V) :
    DirectedMultigraph (ContractVert U u) {e : E // ¬ (G.src e ∈ U ∧ G.tgt e ∈ U)} where
  src e := contractMap U u (G.src e.1)
  tgt e := contractMap U u (G.tgt e.1)

@[simp, grind =]
theorem contractSet_src (G : DirectedMultigraph V E) (U : Set V) (u : V)
    (e : {e : E // ¬ (G.src e ∈ U ∧ G.tgt e ∈ U)}) :
    (contractSet G U u).src e = contractMap U u (G.src e.1) := rfl

@[simp, grind =]
theorem contractSet_tgt (G : DirectedMultigraph V E) (U : Set V) (u : V)
    (e : {e : E // ¬ (G.src e ∈ U ∧ G.tgt e ∈ U)}) :
    (contractSet G U u).tgt e = contractMap U u (G.tgt e.1) := rfl

/-- Contracting `U` to `u ∈ U` preserves looplessness. -/
theorem isLoopless_contractSet {G : DirectedMultigraph V E} (hG : G.IsLoopless)
    {U : Set V} {u : V} (hu : u ∈ U) : (contractSet G U u).IsLoopless := by
  rw [isLoopless_def] at hG ⊢
  rintro ⟨e, he⟩ hloop
  simp only [contractSet_src, contractSet_tgt] at hloop
  by_cases hs : G.src e ∈ U <;> by_cases ht : G.tgt e ∈ U
  · exact he ⟨hs, ht⟩
  · rw [contractMap_mem u hs, contractMap_notMem u ht] at hloop
    have hval : u = G.tgt e := congrArg Subtype.val hloop
    exact ht (hval ▸ hu)
  · rw [contractMap_notMem u hs, contractMap_mem u ht] at hloop
    have hval : G.src e = u := congrArg Subtype.val hloop
    exact hs (hval ▸ hu)
  · rw [contractMap_notMem u hs, contractMap_notMem u ht] at hloop
    exact hG e (congrArg Subtype.val hloop)

/-- Contracting `U` to `u ∈ U` with `r ∉ U` preserves rootedness at `r`. -/
theorem isRooted_contractSet {G : DirectedMultigraph V E} {r : V} (hr : G.IsRooted r)
    {U : Set V} {u : V} (hrU : r ∉ U) (hu : u ∈ U) :
    (contractSet G U u).IsRooted ⟨r, Or.inl hrU⟩ := by
  rw [isRooted_iff] at hr ⊢
  rintro ⟨e, _⟩ htgt
  simp only [contractSet_tgt] at htgt
  by_cases ht : G.tgt e ∈ U
  · rw [contractMap_mem u ht] at htgt
    have hval : u = r := congrArg Subtype.val htgt
    exact hrU (hval ▸ hu)
  · rw [contractMap_notMem u ht] at htgt
    exact hr e (congrArg Subtype.val htgt)

/-- Preimages under `contractMap` transfer in-cuts from `contractSet G U u` to `G`. -/
theorem inCut_contractSet_image (G : DirectedMultigraph V E) (U : Set V) (u : V)
    {X : Set (ContractVert U u)} (huX : ⟨u, Or.inr rfl⟩ ∈ X) :
    Subtype.val '' inCut (contractSet G U u) Set.univ X =
      inCut G Set.univ (contractMap U u ⁻¹' X) := by
  ext e
  simp only [Set.mem_image, mem_inCut, Set.mem_univ, true_and, contractSet_src, contractSet_tgt,
    Set.mem_preimage, Subtype.exists]
  exact ⟨fun ⟨_, _, ⟨h1, h2⟩, rfl⟩ ↦ ⟨h1, h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨e, fun ⟨hs, _⟩ ↦ h1 (by rwa [contractMap_mem u hs]), ⟨h1, h2⟩, rfl⟩⟩

/-- Incoming edges at the contracted vertex of `contractSet G U u` equal `inCut G Set.univ U`. -/
theorem inEdgesAt_contractSet_image {G : DirectedMultigraph V E} (hG : G.IsLoopless)
    {U : Set V} {u : V} (hu : u ∈ U) :
    Subtype.val '' inEdgesAt (contractSet G U u) Set.univ ⟨u, Or.inr rfl⟩ = inCut G Set.univ U := by
  rw [← inCut_singleton_eq_inEdgesAt (isLoopless_contractSet hG hu) Set.univ
    ⟨u, Or.inr rfl⟩, inCut_contractSet_image G U u (Set.mem_singleton _)]
  congr 1; ext x; simp [contractMap_eq_contracted_iff hu x]

/-- Digraph obtained by contracting `U` to the root `r` and deleting all resulting edges entering
`r`; surviving edges are precisely those whose head lies outside `U`. -/
noncomputable def contractToRoot (G : DirectedMultigraph V E) (U : Set V) (r : V) :
    DirectedMultigraph (ContractVert U r) {e : E // G.tgt e ∉ U} where
  src e := contractMap U r (G.src e.1)
  tgt e := ⟨G.tgt e.1, Or.inl e.2⟩

@[simp, grind =]
theorem contractToRoot_src (G : DirectedMultigraph V E) (U : Set V) (r : V)
    (e : {e : E // G.tgt e ∉ U}) :
    (contractToRoot G U r).src e = contractMap U r (G.src e.1) := rfl

@[simp, grind =]
theorem contractToRoot_tgt (G : DirectedMultigraph V E) (U : Set V) (r : V)
    (e : {e : E // G.tgt e ∉ U}) :
    (contractToRoot G U r).tgt e = ⟨G.tgt e.1, Or.inl e.2⟩ := rfl

/-- An edge survives contraction to root `r ∈ U` iff it does not have both endpoints in `U` and
its contracted target is not `r`. -/
theorem contractToRoot_edge_iff (G : DirectedMultigraph V E) {U : Set V} {r : V} (hr : r ∈ U)
    (e : E) :
    G.tgt e ∉ U ↔
      ¬ (G.src e ∈ U ∧ G.tgt e ∈ U) ∧ contractMap U r (G.tgt e) ≠ ⟨r, Or.inr rfl⟩ := by
  rw [ne_eq, contractMap_eq_contracted_iff hr]; tauto

/-- Contracting `U` containing `r` to `r` preserves looplessness. -/
theorem isLoopless_contractToRoot {G : DirectedMultigraph V E} (hG : G.IsLoopless)
    {U : Set V} {r : V} (hr : r ∈ U) : (contractToRoot G U r).IsLoopless := by
  rw [isLoopless_def] at hG ⊢
  rintro ⟨e, he⟩ hloop
  simp only [contractToRoot_src, contractToRoot_tgt] at hloop
  by_cases hs : G.src e ∈ U
  · rw [contractMap_mem r hs] at hloop
    have hval : r = G.tgt e := congrArg Subtype.val hloop
    exact he (hval ▸ hr)
  · rw [contractMap_notMem r hs] at hloop
    exact hG e (congrArg Subtype.val hloop)

/-- Contracting `U` containing `r` to `r` yields a digraph rooted at `r`. -/
theorem isRooted_contractToRoot (G : DirectedMultigraph V E) {U : Set V} {r : V} (hr : r ∈ U) :
    (contractToRoot G U r).IsRooted ⟨r, Or.inr rfl⟩ := by
  rw [isRooted_iff]
  rintro ⟨e, he⟩ htgt
  have hval : G.tgt e = r := congrArg Subtype.val htgt
  exact he (hval.symm ▸ hr)

/-- Preimages under `contractMap` transfer in-cuts from `contractToRoot G U r` to `G`. -/
theorem inCut_contractToRoot_image (G : DirectedMultigraph V E) (U : Set V) (r : V)
    {X : Set (ContractVert U r)} (hrX : ⟨r, Or.inr rfl⟩ ∉ X) :
    Subtype.val '' inCut (contractToRoot G U r) Set.univ X =
      inCut G Set.univ (contractMap U r ⁻¹' X) := by
  ext e
  simp only [Set.mem_image, mem_inCut, Set.mem_univ, true_and, contractToRoot_src,
    contractToRoot_tgt, Set.mem_preimage, Subtype.exists]
  constructor
  · rintro ⟨a, ha, ⟨h1, h2⟩, rfl⟩; rw [contractMap_notMem r ha]; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    have heU : G.tgt e ∉ U := fun htU ↦ hrX (by rwa [← contractMap_mem r htU])
    refine ⟨e, heU, ⟨h1, ?_⟩, rfl⟩
    rwa [← contractMap_notMem r heU]

end Contraction

/-! ### 3. Directed Walk Edge Sets, Segments, and In-Cut Edges -/

section DirectedMultigraphWalk

variable {V E : Type*}

private theorem arrowHom_sigma_inj {G : DirectedMultigraph V E} :
    Function.Injective (fun a : Σ x y, G.ArrowHom x y ↦ a.2.2.1) := by
  rintro ⟨x₁, y₁, e₁, hx₁, hy₁⟩ ⟨x₂, y₂, e₂, hx₂, hy₂⟩ h
  dsimp at h; subst h
  obtain rfl : x₁ = x₂ := hx₁.symm.trans hx₂
  obtain rfl : y₁ = y₂ := hy₁.symm.trans hy₂
  rfl

theorem mem_arrows_iff_mem_walkEdges {G : DirectedMultigraph V E} {s t : V}
    {p : ArrowWalk G.ArrowHom s t} {a : Σ x y, G.ArrowHom x y} :
    a ∈ p.arrows ↔ a.2.2.1 ∈ G.walkEdges p := by
  rw [DirectedMultigraph.walkEdges_def, List.mem_map]
  exact ⟨fun ha ↦ ⟨a, ha, rfl⟩, fun ⟨b, hb, h⟩ ↦ arrowHom_sigma_inj h ▸ hb⟩

/-- Every simple directed path traverses each edge at most once. -/
theorem isPath_nodup_walkEdges {G : DirectedMultigraph V E} {s t : V}
    {p : ArrowWalk G.ArrowHom s t} (hp : p.IsPath) : (G.walkEdges p).Nodup :=
  hp.nodup_arrows.map arrowHom_sigma_inj

/-- Set of edges of `G` traversed by a walk `p`. -/
def edgeSet {G : DirectedMultigraph V E} {s t : V} (p : ArrowWalk G.ArrowHom s t) : Set E :=
  {e : E | e ∈ G.walkEdges p}

theorem edgeSet_def {G : DirectedMultigraph V E} {s t : V} (p : ArrowWalk G.ArrowHom s t) :
    (edgeSet p) = {e : E | e ∈ G.walkEdges p} := rfl

@[simp, grind =] theorem mem_edgeSet {G : DirectedMultigraph V E} {s t : V}
    {p : ArrowWalk G.ArrowHom s t} {e : E} : e ∈ (edgeSet p) ↔ e ∈ G.walkEdges p := Iff.rfl

@[simp] theorem edgeSet_nil (G : DirectedMultigraph V E) (s : V) :
    (edgeSet (nil s : ArrowWalk G.ArrowHom s s)) = ∅ := by ext e; simp

@[simp] theorem edgeSet_cons {G : DirectedMultigraph V E} {s t x : V}
    (p : ArrowWalk G.ArrowHom s t) (e : G.ArrowHom t x) :
    (edgeSet (p.cons e)) = insert e.1 (edgeSet p) := by ext a; simp; tauto

@[simp] theorem edgeSet_comp {G : DirectedMultigraph V E} {s t x : V}
    (p : ArrowWalk G.ArrowHom s t) (q : ArrowWalk G.ArrowHom t x) :
    (edgeSet (p.comp q)) = (edgeSet p) ∪ (edgeSet q) := by ext a; simp

/-- The edge set of any directed walk (and in particular any simple path) is finite. -/
theorem edgeSet_finite {G : DirectedMultigraph V E} {s t : V} (p : ArrowWalk G.ArrowHom s t) :
    (edgeSet p).Finite :=
  (G.walkEdges p).finite_toSet

/-- Finset of edges of `G` traversed by a walk `p`. -/
def edgeFinset [DecidableEq E] {G : DirectedMultigraph V E} {s t : V}
    (p : ArrowWalk G.ArrowHom s t) : Finset E :=
  (G.walkEdges p).toFinset

theorem edgeFinset_def [DecidableEq E] {G : DirectedMultigraph V E} {s t : V}
    (p : ArrowWalk G.ArrowHom s t) : (edgeFinset p) = (G.walkEdges p).toFinset := rfl

@[simp, grind =] theorem mem_edgeFinset [DecidableEq E] {G : DirectedMultigraph V E} {s t : V}
    {p : ArrowWalk G.ArrowHom s t} {e : E} : e ∈ (edgeFinset p) ↔ e ∈ (edgeSet p) := by
  simp [edgeFinset]

@[simp] theorem coe_edgeFinset [DecidableEq E] {G : DirectedMultigraph V E} {s t : V}
    (p : ArrowWalk G.ArrowHom s t) : ((edgeFinset p) : Set E) = (edgeSet p) := by
  ext e; simp

theorem isPath_card_edgeFinset [DecidableEq E] {G : DirectedMultigraph V E} {s t : V}
    {p : ArrowWalk G.ArrowHom s t} (hp : p.IsPath) : (edgeFinset p).card = p.length := by
  rw [edgeFinset, List.toFinset_card_of_nodup (isPath_nodup_walkEdges hp),
    DirectedMultigraph.walkEdges_def, List.length_map, length_arrows]

/-- Final edge of a walk between distinct vertices. -/
def lastEdge {G : DirectedMultigraph V E} {s t : V}
    (p : ArrowWalk G.ArrowHom s t) (hst : s ≠ t) : E :=
  (TauCeti.ArrowSubgraph.lastArrow hst p).2.2.1

@[simp] theorem lastEdge_cons {G : DirectedMultigraph V E} {s u t : V}
    (q : ArrowWalk G.ArrowHom s u) (e : G.ArrowHom u t) (hst : s ≠ t) :
    lastEdge (q.cons e) hst = e.1 := by
  rw [lastEdge, TauCeti.ArrowSubgraph.lastArrow_cons]

@[simp] theorem lastEdge_tgt {G : DirectedMultigraph V E} {s t : V}
    (p : ArrowWalk G.ArrowHom s t) (hst : s ≠ t) : G.tgt (lastEdge p hst) = t := by
  cases p with
  | nil => exact (hst rfl).elim
  | @cons u _ q e =>
    change G.ArrowHom u t at e; change ArrowWalk G.ArrowHom s u at q
    rw [lastEdge_cons]; exact e.2.2

theorem lastEdge_mem_edgeSet {G : DirectedMultigraph V E} {s t : V}
    (p : ArrowWalk G.ArrowHom s t) (hst : s ≠ t) : lastEdge p hst ∈ (edgeSet p) := by
  rw [mem_edgeSet, DirectedMultigraph.walkEdges_def, List.mem_map]
  exact ⟨_, TauCeti.ArrowSubgraph.lastArrow_mem_arrows hst p, rfl⟩

/-- In a simple path from `s` to `t ≠ s`, an edge of the path has target `t` iff it is the
final edge of the path. -/
theorem isPath_mem_edgeSet_tgt_eq_iff_eq_lastEdge {G : DirectedMultigraph V E} {s t : V}
    (hst : s ≠ t) {p : ArrowWalk G.ArrowHom s t} (hp : p.IsPath) {e : E} (he : e ∈ (edgeSet p)) :
    G.tgt e = t ↔ e = lastEdge p hst := by
  refine ⟨fun ht ↦ ?_, fun h ↦ h ▸ lastEdge_tgt p hst⟩
  cases p with
  | nil => simp at he
  | @cons u _ q a =>
    change ArrowWalk G.ArrowHom s u at q; change G.ArrowHom u t at a
    simp only [edgeSet_cons, Set.mem_insert_iff] at he
    rcases he with rfl | hq
    · simp
    · exfalso; apply hp.target_notMem_vertices_of_cons
      rw [vertices_eq_cons_map_target_arrows]
      rw [mem_edgeSet, DirectedMultigraph.walkEdges_def, List.mem_map] at hq
      obtain ⟨b, hb, hbe⟩ := hq
      have hbt : b.2.1 = t := b.2.2.2.2.symm.trans (hbe.symm ▸ ht)
      exact List.mem_cons_of_mem _ (hbt ▸ List.mem_map_of_mem (f := fun c ↦ c.2.1) hb)

theorem src_mem_vertices_of_mem_edgeSet {G : DirectedMultigraph V E} {s t : V}
    {p : ArrowWalk G.ArrowHom s t} {e : E} (he : e ∈ (edgeSet p)) : G.src e ∈ p.vertices := by
  rw [mem_edgeSet, ← mem_arrows_iff_mem_walkEdges (a := ⟨G.src e, G.tgt e, ⟨e, rfl, rfl⟩⟩)] at he
  exact source_mem_vertices_of_mem_arrows p he

theorem tgt_mem_vertices_of_mem_edgeSet {G : DirectedMultigraph V E} {s t : V}
    {p : ArrowWalk G.ArrowHom s t} {e : E} (he : e ∈ (edgeSet p)) : G.tgt e ∈ p.vertices := by
  rw [mem_edgeSet, DirectedMultigraph.walkEdges_def, List.mem_map] at he
  obtain ⟨a, ha, rfl⟩ := he
  rw [vertices_eq_cons_map_target_arrows]
  exact List.mem_cons_of_mem _ (a.2.2.2.2.symm ▸ List.mem_map_of_mem (f := fun b ↦ b.2.1) ha)

/-- Split a walk at any edge `e ∈ (edgeSet p)` into prefix, single-edge walk, and suffix. -/
theorem exists_eq_comp_cons_comp_of_mem_edgeSet {G : DirectedMultigraph V E} {s t : V}
    {p : ArrowWalk G.ArrowHom s t} {e : E} (he : e ∈ (edgeSet p)) :
    ∃ (p₁ : ArrowWalk G.ArrowHom s (G.src e)) (p₂ : ArrowWalk G.ArrowHom (G.tgt e) t),
      p = p₁.comp (((nil (G.src e)).cons ⟨e, rfl, rfl⟩).comp p₂) := by
  rw [mem_edgeSet, ← mem_arrows_iff_mem_walkEdges (a := ⟨G.src e, G.tgt e, ⟨e, rfl, rfl⟩⟩)] at he
  exact exists_eq_comp_cons_comp_of_mem_arrows he

/-- Push a walk in `restrict G F` forward to a walk in `G`. -/
def mapRestrict {G : DirectedMultigraph V E} {F : Set E} {s t : V}
    (p : ArrowWalk (restrict G F).ArrowHom s t) : ArrowWalk G.ArrowHom s t :=
  @Prefunctor.mapPath V ⟨(restrict G F).ArrowHom⟩ V ⟨G.ArrowHom⟩
    (@Prefunctor.mk V ⟨(restrict G F).ArrowHom⟩ V ⟨G.ArrowHom⟩ id fun e ↦ ⟨e.1.1, e.2⟩) s t p

@[simp] theorem mapRestrict_nil (G : DirectedMultigraph V E) (F : Set E) (s : V) :
    mapRestrict (nil s : ArrowWalk (restrict G F).ArrowHom s s) = nil s := rfl

@[simp] theorem mapRestrict_cons {G : DirectedMultigraph V E} {F : Set E} {s t x : V}
    (p : ArrowWalk (restrict G F).ArrowHom s t) (e : (restrict G F).ArrowHom t x) :
    mapRestrict (p.cons e) = (mapRestrict p).cons ⟨e.1.1, e.2⟩ := rfl

@[simp] theorem vertices_mapRestrict {G : DirectedMultigraph V E} {F : Set E} {s t : V}
    (p : ArrowWalk (restrict G F).ArrowHom s t) : (mapRestrict p).vertices = p.vertices :=
  vertices_mapPath_of_obj_eq_id _ rfl p

@[simp] theorem isPath_mapRestrict {G : DirectedMultigraph V E} {F : Set E} {s t : V}
    {p : ArrowWalk (restrict G F).ArrowHom s t} : (mapRestrict p).IsPath ↔ p.IsPath := by
  simp only [isPath_def, vertices_mapRestrict]

@[simp] theorem edgeSet_mapRestrict {G : DirectedMultigraph V E} {F : Set E} {s t : V}
    (p : ArrowWalk (restrict G F).ArrowHom s t) :
    (edgeSet (mapRestrict p)) = Subtype.val '' (edgeSet p) := by
  induction p with
  | nil => simp
  | @cons u x q e ih =>
    change ArrowWalk (restrict G F).ArrowHom s u at q; change (restrict G F).ArrowHom u x at e
    simp [ih, Set.image_insert_eq]

theorem edgeSet_mapRestrict_subset {G : DirectedMultigraph V E} {F : Set E} {s t : V}
    (p : ArrowWalk (restrict G F).ArrowHom s t) : (edgeSet (mapRestrict p)) ⊆ F := by
  rw [edgeSet_mapRestrict]; rintro _ ⟨a, -, rfl⟩; exact a.2

/-- Lift a walk in `G` whose edges lie in `F` to a walk in `restrict G F`. -/
def liftRestrict {G : DirectedMultigraph V E} {F : Set E} :
    ∀ {s t : V} (p : ArrowWalk G.ArrowHom s t), (edgeSet p) ⊆ F →
      ArrowWalk (restrict G F).ArrowHom s t
  | s, _, .nil _, _ => nil s
  | _, _, .cons p e, hp =>
    (liftRestrict p fun a ha ↦ hp (by simp [ha])).cons ⟨⟨e.1, hp (by simp)⟩, e.2⟩

@[simp] theorem mapRestrict_liftRestrict {G : DirectedMultigraph V E} {F : Set E} {s t : V}
    (p : ArrowWalk G.ArrowHom s t) (hp : (edgeSet p) ⊆ F) :
    mapRestrict (liftRestrict p hp) = p := by
  induction p with
  | nil => change mapRestrict (liftRestrict (nil s) hp) = nil s; simp [liftRestrict]
  | @cons u x q e ih =>
    change ArrowWalk G.ArrowHom s u at q; change G.ArrowHom u x at e
    change mapRestrict (liftRestrict (q.cons e) hp) = q.cons e
    simp only [liftRestrict, mapRestrict_cons]; congr 1; exact ih _

@[simp] theorem isPath_liftRestrict {G : DirectedMultigraph V E} {F : Set E} {s t : V}
    {p : ArrowWalk G.ArrowHom s t} (hp : (edgeSet p) ⊆ F) :
    (liftRestrict p hp).IsPath ↔ p.IsPath := by
  simp only [isPath_def, ← vertices_mapRestrict, mapRestrict_liftRestrict]

theorem disjoint_edgeSet_mapRestrict_iff {G : DirectedMultigraph V E} {F : Set E}
    {s₁ t₁ s₂ t₂ : V} {p₁ : ArrowWalk (restrict G F).ArrowHom s₁ t₁}
    {p₂ : ArrowWalk (restrict G F).ArrowHom s₂ t₂} :
    Disjoint (edgeSet (mapRestrict p₁)) (edgeSet (mapRestrict p₂)) ↔
      Disjoint (edgeSet p₁) (edgeSet p₂) := by
  rw [edgeSet_mapRestrict, edgeSet_mapRestrict]
  exact Set.disjoint_image_iff Subtype.val_injective

theorem disjoint_edgeSet_liftRestrict_iff {G : DirectedMultigraph V E} {F : Set E}
    {s₁ t₁ s₂ t₂ : V} {p₁ : ArrowWalk G.ArrowHom s₁ t₁} {p₂ : ArrowWalk G.ArrowHom s₂ t₂}
    (hp₁ : (edgeSet p₁) ⊆ F) (hp₂ : (edgeSet p₂) ⊆ F) :
    Disjoint (edgeSet (liftRestrict p₁ hp₁)) (edgeSet (liftRestrict p₂ hp₂)) ↔
      Disjoint (edgeSet p₁) (edgeSet p₂) := by
  rw [← disjoint_edgeSet_mapRestrict_iff, mapRestrict_liftRestrict, mapRestrict_liftRestrict]

end DirectedMultigraphWalk

end Papers.arxiv_2602_01184
