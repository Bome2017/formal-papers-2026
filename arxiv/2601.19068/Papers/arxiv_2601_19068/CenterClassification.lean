module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaoliang Tang, Hehui Wu, Junchi Zhang,
   "The linear Turán number of the 3-graph $P_5$", arXiv:2601.19068 (v1),
   https://arxiv.org/abs/2601.19068. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_19068.ExtremalGraph

/-!
# Center Invariants, Loose Star Characterizations, and Small-`γ` Classification

First part of Section 3.1 of `arXiv:2601.19068v1` (`main.tex` lines 460–632): isomorphism
invariance of center invariants, loose star characterizations (`main.tex:468`), concrete center
counts (`\label{exmps}`, `main.tex:471–531`), and the classification of connected linear `3`-graphs
with `γ(U) ∈ {2, 3}` (`\label{gammaUleq3}`, `main.tex:532–632`).

## Main declarations

- `Papers.arxiv_2601_19068.isCenter_iff_forall_mem_edges`,
  `Papers.arxiv_2601_19068.isStarSubgraph_iff_exists_isCenter`,
  `Papers.arxiv_2601_19068.isStarSubgraph_iff_not_embeds_p3_c3`: `1`-center and loose-star
  characterizations.
- `Papers.arxiv_2601_19068.card_centers_looseStarUniform_one`,
  `Papers.arxiv_2601_19068.twoCenters_loosePath_four_eq`,
  `Papers.arxiv_2601_19068.centerPairs_loosePath_four_eq`,
  `Papers.arxiv_2601_19068.centerPairs_looseCycle_four_eq`,
  `Papers.arxiv_2601_19068.card_centerPairs_looseCycle_four_ne_one`: concrete center counts and
  `C_4` counterexample/repair.
- `Papers.arxiv_2601_19068.maxDisjointCenterPairs_le_three`,
  `Papers.arxiv_2601_19068.maxDisjointCenterPairs_eq_three_iff`,
  `Papers.arxiv_2601_19068.maxDisjointCenterPairs_eq_two_iff`,
  `Papers.arxiv_2601_19068.four_nonIso_connected_gamma_eq_two`: `γ(U) ≤ 3` bound and sharp
  classification for `γ(U) ∈ {2, 3}`.

## Source correspondence

- `main.tex` (`arXiv:2601.19068v1`):
  - Lines 460–470: `isCenter_iff_forall_mem_edges`, `isStarSubgraph_iff_exists_isCenter`,
    `isStarSubgraph_iff_not_embeds_p3_c3`.
  - Lines 471–531 (Example 3.3, Figure 3 `\label{fsp}`):
    `card_centers_looseStarUniform_one`, `card_centerPairs_looseStarUniform_three`,
    `card_twoCenters_looseStarUniform_three`, `twoCenters_loosePath_four_eq`,
    `centerPairs_loosePath_four_eq`, `centerPairs_looseCycle_four_eq`.
  - Lines 532–632 (Proposition 3.4): `maxDisjointCenterPairs_le_three`,
    `maxDisjointCenterPairs_eq_three_iff`, `maxDisjointCenterPairs_eq_two_iff`,
    `two_le_maxDisjointCenterPairs_classify`.

## Formalization Notes

- In `main.tex:472` (Example 3.3), `C_4` (Figure 3) has `2` center pairs
  (`{0, 4}` and `{2, 6}`), not `1`; witnessed by `card_centerPairs_looseCycle_four_ne_one` and
  repaired by `centerPairs_looseCycle_four_eq` (see `README.md#formalization-notes` #1).
- In `main.tex:533` (Proposition 3.4), `P_3` also satisfies `γ(P_3) = 2` alongside `P_2`,
  `L_{14}`, and `C_4`; witnessed by `four_nonIso_connected_gamma_eq_two` and repaired by
  `maxDisjointCenterPairs_eq_two_iff` (see `README.md#formalization-notes` #2).
-/

public section

namespace Papers.arxiv_2601_19068

open Finset TauCeti TauCeti.UniformHypergraph

/-! ### 1. Isomorphism Invariance and Loose Star Characterizations -/

section IsoAndStars

variable {U₀ V : Type*}

private lemma iso_symm_apply_apply {r : ℕ} {F : UniformHypergraph r U₀}
    {H : UniformHypergraph r V} (φ : F.Iso H) (u : U₀) : φ.symm (φ u) = u := by
  rw [← φ.symm.coe_toEquiv, φ.symm_toEquiv, ← φ.coe_toEquiv]; exact φ.toEquiv.symm_apply_apply u

private lemma iso_apply_symm_apply {r : ℕ} {F : UniformHypergraph r U₀}
    {H : UniformHypergraph r V} (φ : F.Iso H) (v : V) : φ (φ.symm v) = v := by
  rw [← φ.coe_toEquiv, ← φ.symm.coe_toEquiv, φ.symm_toEquiv]; exact φ.toEquiv.apply_symm_apply v

private lemma iso_adj_imp {F : UniformHypergraph 3 U₀} {H : UniformHypergraph 3 V} (φ : F.Iso H)
    {x y : U₀} (h : F.toHypergraph.Adj x y) : H.toHypergraph.Adj (φ x) (φ y) := by
  rcases h with ⟨s, hs, hx, hy⟩; rw [toHypergraph_edgeSet] at hs; rcases hs with ⟨e, he, rfl⟩
  refine ⟨↑(e.map φ.toEquiv.toEmbedding),
    coe_mem_toHypergraph_edgeSet.mpr (φ.map_mem_edges_iff.mpr he), ?_, ?_⟩ <;>
    (rw [Finset.mem_coe, ← φ.coe_toEquiv]; exact mem_map_of_mem φ.toEquiv.toEmbedding ‹_›)

private lemma iso_isLinearPathSeq_imp [DecidableEq U₀] [DecidableEq V]
    {F : UniformHypergraph 3 U₀} {H : UniformHypergraph 3 V} (φ : F.Iso H) {m : ℕ}
    {w : Fin (2 * m + 1) → U₀} (hw : IsLinearPathSeq F m w) : IsLinearPathSeq H m (φ ∘ w) := by
  rw [isLinearPathSeq_def] at hw ⊢; refine ⟨φ.injective.comp hw.1, fun j ↦ ?_⟩
  simpa only [map_insert, map_singleton, Function.Embedding.coeFn_mk, φ.coe_toEquiv,
    Function.comp_apply] using φ.map_mem_edges_iff.mpr (hw.2 j)

/-- Hypergraph isomorphisms preserve and reflect `k`-centers. -/
theorem Iso.isKCenter_iff [DecidableEq U₀] [DecidableEq V]
    {F : UniformHypergraph 3 U₀} {H : UniformHypergraph 3 V} (φ : F.Iso H) {k : ℕ} {u : U₀} :
    IsKCenter H k (φ u) ↔ IsKCenter F k u := by
  simp only [isKCenter_iff_not_succ]
  refine ⟨fun h w hw h0 ↦ h (φ ∘ w) (iso_isLinearPathSeq_imp φ hw) (by simpa using congrArg φ h0),
    fun h w hw h0 ↦ h (φ.symm ∘ w) (iso_isLinearPathSeq_imp φ.symm hw) ?_⟩
  change φ.symm (w ⟨0, _⟩) = u; rw [h0, iso_symm_apply_apply]

/-- Hypergraph isomorphisms preserve and reflect `1`-centers (`IsCenter`). -/
theorem Iso.isCenter_iff [DecidableEq U₀] [DecidableEq V]
    {F : UniformHypergraph 3 U₀} {H : UniformHypergraph 3 V} (φ : F.Iso H) {u : U₀} :
    IsCenter H (φ u) ↔ IsCenter F u := by
  rw [isCenter_def, isCenter_def]; exact Iso.isKCenter_iff φ

private lemma map_symm_map_toEquiv {F : UniformHypergraph 3 U₀} {H : UniformHypergraph 3 V}
    (φ : F.Iso H) (p : Finset U₀) :
    (p.map φ.toEquiv.toEmbedding).map φ.symm.toEquiv.toEmbedding = p := by
  ext u; rw [mem_map_equiv, mem_map_equiv, φ.symm_toEquiv, Equiv.symm_symm, Equiv.symm_apply_apply]

private lemma iso_isCenterPair_map_imp [DecidableEq U₀] [DecidableEq V]
    {F : UniformHypergraph 3 U₀} {H : UniformHypergraph 3 V} (φ : F.Iso H) {p : Finset U₀}
    (hp : IsCenterPair F p) : IsCenterPair H (p.map φ.toEquiv.toEmbedding) := by
  rw [isCenterPair_def] at hp ⊢; rcases hp with ⟨hcard, hadj, hcov⟩
  refine ⟨by rw [card_map, hcard], fun x hx y hy hxy hxy_adj ↦ ?_, fun e he ↦ ?_⟩
  · rw [mem_map_equiv] at hx hy; have h := iso_adj_imp φ.symm hxy_adj
    rw [← φ.symm.coe_toEquiv, φ.symm_toEquiv] at h
    exact hadj _ hx _ hy (φ.toEquiv.symm.injective.ne hxy) h
  · rcases hcov _ (φ.symm.map_mem_edges_iff.mpr he) with ⟨u, hu⟩
    rcases mem_inter.mp hu with ⟨hue, hup⟩
    rw [mem_map_equiv, φ.symm_toEquiv, Equiv.symm_symm] at hue
    exact ⟨φ.toEquiv u, mem_inter.mpr ⟨hue, mem_map_of_mem φ.toEquiv.toEmbedding hup⟩⟩

/-- Hypergraph isomorphisms preserve and reflect center pairs under `Finset.map`. -/
theorem Iso.isCenterPair_map_iff [DecidableEq U₀] [DecidableEq V]
    {F : UniformHypergraph 3 U₀} {H : UniformHypergraph 3 V} (φ : F.Iso H) {p : Finset U₀} :
    IsCenterPair H (p.map φ.toEquiv.toEmbedding) ↔ IsCenterPair F p :=
  ⟨fun h ↦ map_symm_map_toEquiv φ p ▸ iso_isCenterPair_map_imp φ.symm h, iso_isCenterPair_map_imp φ⟩

/-- Isomorphic `3`-uniform hypergraphs have equal numbers of center pairs. -/
theorem Iso.card_centerPairs_eq [Fintype U₀] [DecidableEq U₀] [Fintype V] [DecidableEq V]
    {F : UniformHypergraph 3 U₀} {H : UniformHypergraph 3 V} (φ : F.Iso H) :
    #(centerPairs F) = #(centerPairs H) :=
  Finset.card_bij (fun p _ ↦ p.map φ.toEquiv.toEmbedding)
    (fun _ hp ↦ mem_centerPairs_iff.mpr (iso_isCenterPair_map_imp φ (mem_centerPairs_iff.mp hp)))
    (fun _ _ _ _ heq ↦ Finset.map_injective φ.toEquiv.toEmbedding heq)
    (fun q hq ↦ ⟨q.map φ.symm.toEquiv.toEmbedding,
      mem_centerPairs_iff.mpr (iso_isCenterPair_map_imp φ.symm (mem_centerPairs_iff.mp hq)),
      by simpa [φ.symm_symm] using map_symm_map_toEquiv φ.symm q⟩)

/-- Unbundled hypergraph isomorphism preserves `#(centerPairs ·)`. -/
theorem IsIso.card_centerPairs_eq [Fintype U₀] [DecidableEq U₀] [Fintype V] [DecidableEq V]
    {F : UniformHypergraph 3 U₀} {H : UniformHypergraph 3 V} (h : F.IsIso H) :
    #(centerPairs F) = #(centerPairs H) := by
  rcases isIso_iff.mp h with ⟨φ⟩; exact Iso.card_centerPairs_eq φ

/-- Isomorphic `3`-uniform hypergraphs have equal numbers of `2`-centers. -/
theorem Iso.card_twoCenters_eq [Fintype U₀] [DecidableEq U₀] [Fintype V] [DecidableEq V]
    {F : UniformHypergraph 3 U₀} {H : UniformHypergraph 3 V} (φ : F.Iso H) :
    #(twoCenters F) = #(twoCenters H) :=
  Finset.card_bij (fun u _ ↦ φ u)
    (fun _ hu ↦ mem_twoCenters_iff.mpr ((Iso.isKCenter_iff φ).mpr (mem_twoCenters_iff.mp hu)))
    (fun _ _ _ _ h ↦ φ.injective h)
    (fun v hv ↦ ⟨φ.symm v, mem_twoCenters_iff.mpr ((Iso.isKCenter_iff φ.symm).mpr
      (mem_twoCenters_iff.mp hv)), iso_apply_symm_apply φ v⟩)

/-- Unbundled hypergraph isomorphism preserves `#(twoCenters ·)`. -/
theorem IsIso.card_twoCenters_eq [Fintype U₀] [DecidableEq U₀] [Fintype V] [DecidableEq V]
    {F : UniformHypergraph 3 U₀} {H : UniformHypergraph 3 V} (h : F.IsIso H) :
    #(twoCenters F) = #(twoCenters H) := by
  rcases isIso_iff.mp h with ⟨φ⟩; exact Iso.card_twoCenters_eq φ

private lemma iso_maxDisjointCenterPairs_le [Fintype U₀] [DecidableEq U₀]
    [Fintype V] [DecidableEq V] {F : UniformHypergraph 3 U₀} {H : UniformHypergraph 3 V}
    (φ : F.Iso H) : maxDisjointCenterPairs F ≤ maxDisjointCenterPairs H := by
  obtain ⟨M, hsub, hdisj, hcard⟩ := exists_eq_maxDisjointCenterPairs F
  let f : Finset U₀ ↪ Finset V := (Finset.mapEmbedding φ.toEquiv.toEmbedding).toEmbedding
  rw [← hcard, ← card_map f]
  refine le_maxDisjointCenterPairs_of_pairwiseDisjoint
    (fun q hq ↦ by
      rcases mem_map.mp hq with ⟨p, hp, rfl⟩; exact iso_isCenterPair_map_imp φ (hsub p hp))
    fun q₁ hq₁ q₂ hq₂ hne ↦ Finset.disjoint_left.mpr fun b hb₁ hb₂ ↦ ?_
  rcases mem_map.mp hq₁ with ⟨p₁, hp₁, rfl⟩; rcases mem_map.mp hq₂ with ⟨p₂, hp₂, rfl⟩
  rcases mem_map.mp hb₁ with ⟨a₁, ha₁, rfl⟩; rcases mem_map.mp hb₂ with ⟨a₂, ha₂, heq⟩
  cases φ.toEquiv.injective heq
  exact Finset.disjoint_left.mp (hdisj hp₁ hp₂ fun h ↦ hne (congrArg f h)) ha₁ ha₂

/-- Bundled hypergraph isomorphisms preserve `maxDisjointCenterPairs` (`γ`). -/
theorem Iso.maxDisjointCenterPairs_eq [Fintype U₀] [DecidableEq U₀] [Fintype V] [DecidableEq V]
    {F : UniformHypergraph 3 U₀} {H : UniformHypergraph 3 V} (φ : F.Iso H) :
    maxDisjointCenterPairs F = maxDisjointCenterPairs H :=
  le_antisymm (iso_maxDisjointCenterPairs_le φ) (iso_maxDisjointCenterPairs_le φ.symm)

/-- Isomorphic `3`-uniform hypergraphs have equal `maxDisjointCenterPairs` (`γ`). -/
theorem IsIso.maxDisjointCenterPairs_eq [Fintype U₀] [DecidableEq U₀] [Fintype V] [DecidableEq V]
    {F : UniformHypergraph 3 U₀} {H : UniformHypergraph 3 V} (h : F.IsIso H) :
    maxDisjointCenterPairs F = maxDisjointCenterPairs H := by
  rcases isIso_iff.mp h with ⟨φ⟩; exact Iso.maxDisjointCenterPairs_eq φ

/-- Along any `Relation.ReflTransGen R` chain from `u` satisfying `P` to `v` violating `P`, there
exists an `R`-step crossing the boundary of `P`. -/
lemma exists_adj_boundary {α : Type*} {R : α → α → Prop} {P : α → Prop} {u v : α}
    (hr : Relation.ReflTransGen R u v) (hu : P u) (hv : ¬ P v) :
    ∃ a b : α, P a ∧ ¬ P b ∧ R a b := by
  classical
  induction hr with
  | refl => exact absurd hu hv
  | @tail a b _ hadj ih => exact if ha : P a then ⟨a, b, ha, hv, hadj⟩ else ih ha

/-- In a connected `3`-uniform hypergraph with `u ≠ v`, `v` belongs to some hyperedge. -/
lemma exists_mem_edges_of_ne_of_isConnected {U : UniformHypergraph 3 V}
    (hconn : U.toHypergraph.IsConnected) {u v : V} (hne : u ≠ v) :
    ∃ e ∈ U.edges, v ∈ e := by
  cases (hconn.2 (by simp : u ∈ _) (by simp : v ∈ _)).2.2 with
  | refl => exact absurd rfl hne
  | tail _ hadj =>
    rcases hadj with ⟨s, hs, _, hv⟩; rw [toHypergraph_edgeSet] at hs
    rcases hs with ⟨e, he, rfl⟩; exact ⟨e, he, hv⟩

/-- Decomposition of a `3`-edge `e` containing `x` as `{x, a, b}` with `a, b, x` distinct. -/
lemma exists_other_two_of_mem_edge [DecidableEq V] {U : UniformHypergraph 3 V}
    {e : Finset V} (he : e ∈ U.edges) {x : V} (hx : x ∈ e) :
    ∃ a b : V, a ≠ b ∧ a ≠ x ∧ b ≠ x ∧ e = {x, a, b} := by
  obtain ⟨a, b, hab, heq⟩ := card_eq_two.mp
    (by rw [card_erase_of_mem hx, U.edge_card e he] : #(e.erase x) = 2)
  exact ⟨a, b, hab, ne_of_mem_erase (heq ▸ mem_insert_self a {b}),
    ne_of_mem_erase (heq ▸ mem_insert_of_mem (mem_singleton_self b)),
    by rw [← insert_erase hx, heq]⟩

/-- Decomposition of a `3`-edge `e` containing distinct `x ≠ y` as `{x, z, y}`. -/
lemma exists_third_of_two_mem_edge [DecidableEq V] {U : UniformHypergraph 3 V}
    {e : Finset V} (he : e ∈ U.edges) {x y : V} (hxy : x ≠ y) (hx : x ∈ e) (hy : y ∈ e) :
    ∃ z : V, z ≠ x ∧ z ≠ y ∧ e = {x, z, y} := by
  have hy' : y ∈ e.erase x := mem_erase.mpr ⟨hxy.symm, hy⟩
  obtain ⟨z, hz_eq⟩ := card_eq_one.mp (by
    rw [card_erase_of_mem hy', card_erase_of_mem hx, U.edge_card e he] :
      #((e.erase x).erase y) = 1)
  have hz : z ∈ (e.erase x).erase y := hz_eq ▸ mem_singleton_self z
  refine ⟨z, ne_of_mem_erase (mem_of_mem_erase hz), ne_of_mem_erase hz, ?_⟩
  rw [show e = insert x (insert y {z}) by rw [← hz_eq, insert_erase hy', insert_erase hx]]
  ext w; simp only [mem_insert, mem_singleton]; tauto

/-- Indexing into a duplicate-free list of length `n` defines an injective map `Fin n → V`. -/
lemma fun_inj_of_nodup {n : ℕ} {L : List V} (hlen : L.length = n) (hnd : L.Nodup) :
    Function.Injective (fun i : Fin n ↦ L[i.1]'(hlen ▸ i.2)) := fun {_ _} hij ↦
  Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hij)

/-- Two distinct hyperedges `{v₀, v₁, v₂}` and `{v₂, v₃, v₄}` in a linear `3`-graph form an ordered
`P_2` starting at `v₀`. -/
lemma mk_linearPathSeq_two [DecidableEq V] {U : UniformHypergraph 3 V} (hlin : U.IsLinear)
    {e₁ e₂ : Finset V} (he₁ : e₁ ∈ U.edges) (he₂ : e₂ ∈ U.edges) (hne : e₁ ≠ e₂)
    {v₀ v₁ v₂ v₃ v₄ : V} (h₀₁ : v₀ ≠ v₁) (h₀₂ : v₀ ≠ v₂) (h₁₂ : v₁ ≠ v₂)
    (h₂₃ : v₂ ≠ v₃) (h₂₄ : v₂ ≠ v₄) (h₃₄ : v₃ ≠ v₄)
    (he₁_eq : e₁ = {v₀, v₁, v₂}) (he₂_eq : e₂ = {v₂, v₃, v₄}) :
    ∃ w : Fin 5 → V, IsLinearPathSeq U 2 w ∧ w 0 = v₀ := by
  have hdisj : ∀ z ∈ e₂, z ∈ e₁ → z = v₂ := fun z h₂ h₁ ↦ by_contra fun hzv₂ ↦
    hne (hlin.eq_of_pair_subset he₁ he₂ hzv₂ h₁ (by rw [he₁_eq]; simp)
      h₂ (by rw [he₂_eq]; simp))
  have hv₃ : v₃ ∉ e₁ := fun h ↦ h₂₃ (hdisj v₃ (by rw [he₂_eq]; simp) h).symm
  have hv₄ : v₄ ∉ e₁ := fun h ↦ h₂₄ (hdisj v₄ (by rw [he₂_eq]; simp) h).symm
  have hnd : ([v₀, v₁, v₂, v₃, v₄] : List V).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨h₀₁, h₀₂, fun h ↦ hv₃ (h ▸ by rw [he₁_eq]; simp),
        fun h ↦ hv₄ (h ▸ by rw [he₁_eq]; simp)⟩,
      ⟨h₁₂, fun h ↦ hv₃ (h ▸ by rw [he₁_eq]; simp),
        fun h ↦ hv₄ (h ▸ by rw [he₁_eq]; simp)⟩, ⟨h₂₃, h₂₄⟩, h₃₄⟩
  refine ⟨fun i ↦ [v₀, v₁, v₂, v₃, v₄][i.1],
    (isLinearPathSeq_def U 2 _).mpr ⟨fun_inj_of_nodup rfl hnd, fun j ↦ ?_⟩, rfl⟩
  fin_cases j <;> [exact he₁_eq ▸ he₁; exact he₂_eq ▸ he₂]

/-- In a connected linear `3`-uniform hypergraph, `u₀` is a `1`-center iff `u₀` belongs to every
hyperedge. -/
theorem isCenter_iff_forall_mem_edges [DecidableEq V] {U : UniformHypergraph 3 V}
    (hlin : U.IsLinear) (hconn : U.toHypergraph.IsConnected) (u₀ : V) :
    IsCenter U u₀ ↔ ∀ e ∈ U.edges, u₀ ∈ e := by
  rw [isCenter_def, isKCenter_iff_not_succ]
  refine ⟨fun hcent e he ↦ by_contra fun hu₀_not ↦ ?_, fun hall w hw h0 ↦ ?_⟩
  · obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [U.edge_card e he]; decide)
    let P : V → Prop := fun z ↦ z = u₀ ∨ ∃ f ∈ U.edges, u₀ ∈ f ∧ z ∈ f
    have build : ∀ {x : V} {e₂ : Finset V}, e₂ ∈ U.edges → u₀ ∉ e₂ → x ∈ e₂ → P x → False := by
      rintro x e₂ he₂ hu₀_not₂ hxe₂ (rfl | ⟨e₁, he₁, hu₀e₁, hxe₁⟩)
      · exact hu₀_not₂ hxe₂
      · have hxu₀ : x ≠ u₀ := fun h ↦ hu₀_not₂ (h ▸ hxe₂)
        obtain ⟨w₁, hw₁u, hw₁x, he₁_eq⟩ := exists_third_of_two_mem_edge he₁ hxu₀.symm hu₀e₁ hxe₁
        obtain ⟨c, d, hcd, hcx, hdx, he₂_eq⟩ := exists_other_two_of_mem_edge he₂ hxe₂
        obtain ⟨w, hw, hw0⟩ := mk_linearPathSeq_two hlin he₁ he₂ (fun h ↦ hu₀_not₂ (h ▸ hu₀e₁))
          hw₁u.symm hxu₀.symm hw₁x hcx.symm hdx.symm hcd he₁_eq he₂_eq
        exact hcent w hw hw0
    by_cases hPv : P v
    · exact build he hu₀_not hv hPv
    · obtain ⟨x, y, hPx, hnotPy, ⟨s, hs, hxs, hys⟩⟩ := exists_adj_boundary
        (hconn.2 (by simp : u₀ ∈ _) (by simp : v ∈ _)).2.2 (Or.inl rfl) hPv
      rw [toHypergraph_edgeSet] at hs; rcases hs with ⟨e₂, he₂, rfl⟩
      exact build he₂ (fun hu₀e₂ ↦ hnotPy (Or.inr ⟨e₂, he₂, hu₀e₂, hys⟩)) hxs hPx
  · rw [isLinearPathSeq_def] at hw; rcases hw with ⟨hinj, hed⟩
    have he₀ : ({w 0, w 1, w 2} : Finset V) ∈ U.edges := hed 0
    have he₁ : ({w 2, w 3, w 4} : Finset V) ∈ U.edges := hed 1
    have hu₀_e₁ : w 0 ∈ ({w 2, w 3, w 4} : Finset V) := (h0 : w 0 = u₀) ▸ hall _ he₁
    have heq := hlin.eq_of_pair_subset he₀ he₁ (hinj.ne (by decide : (0 : Fin 5) ≠ 2))
      (by simp) (by simp) hu₀_e₁ (by simp)
    have hw3 : w 3 ∈ ({w 0, w 1, w 2} : Finset V) := heq ▸ (by simp : w 3 ∈ {w 2, w 3, w 4})
    simp only [mem_insert, mem_singleton] at hw3
    rcases hw3 with h | h | h <;> exact absurd (hinj h) (by decide)

private lemma isIso_looseStarUniform_of_forall_mem_edges [Finite V]
    {U : UniformHypergraph 3 V} (hlin : U.IsLinear) (hconn : U.toHypergraph.IsConnected)
    {u₀ : V} (hall : ∀ e ∈ U.edges, u₀ ∈ e) : U.IsIso (looseStarUniform 3 #U.edges) := by
  classical
  cases nonempty_fintype V; set k := #U.edges
  have hdisj : (U.edges : Set (Finset V)).PairwiseDisjoint (fun e ↦ e \ {u₀}) :=
    fun e₁ he₁ e₂ he₂ hne ↦ Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne <|
      hlin.eq_of_pair_subset he₁ he₂ (mem_singleton.not.mp (mem_sdiff.mp hx₁).2)
        (mem_sdiff.mp hx₁).1 (hall e₁ he₁) (mem_sdiff.mp hx₂).1 (hall e₂ he₂)
  have hcard_sdiff : ∀ e ∈ U.edges, #(e \ {u₀}) = 2 := fun e he ↦ by
    rw [card_sdiff_of_subset (singleton_subset_iff.mpr (hall e he)), U.edge_card e he,
      card_singleton]
  let eqE : Fin k ≃ ↥U.edges := (Fintype.equivFinOfCardEq (by simp [k])).symm
  have hexP : ∀ j : Fin k, ∃ _ : Fin 2 ≃ ↥((eqE j).1 \ {u₀}), True := fun j ↦
    ⟨(Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard_sdiff _ (eqE j).2])).symm, trivial⟩
  choose pairEq _ using hexP
  let g : Option (Fin k × Fin 2) → V | none => u₀ | some (j, r) => (pairEq j r).1
  have hginj : Function.Injective g := by
    rintro (_ | ⟨j₁, r₁⟩) (_ | ⟨j₂, r₂⟩) h; · rfl
    · exact absurd h.symm (mem_singleton.not.mp (mem_sdiff.mp (pairEq j₂ r₂).2).2)
    · exact absurd h (mem_singleton.not.mp (mem_sdiff.mp (pairEq j₁ r₁).2).2)
    · dsimp [g] at h
      have hj : j₁ = j₂ := by_contra fun hjne ↦
        Finset.disjoint_left.mp (hdisj (eqE j₁).2 (eqE j₂).2
          (Subtype.coe_ne_coe.mpr (eqE.injective.ne hjne)))
          (pairEq j₁ r₁).2 (h ▸ (pairEq j₂ r₂).2)
      subst hj; exact congrArg some (Prod.ext rfl ((pairEq j₁).injective (Subtype.ext h)))
  have hgsurj : Function.Surjective g := fun v ↦ by
    by_cases hvu : v = u₀; · exact ⟨none, hvu.symm⟩
    obtain ⟨e, he, hve⟩ := exists_mem_edges_of_ne_of_isConnected hconn (Ne.symm hvu)
    let j := eqE.symm ⟨e, he⟩
    have hvs : v ∈ (eqE j).1 \ {u₀} := by
      rw [eqE.apply_symm_apply]; exact mem_sdiff.mpr ⟨hve, mem_singleton.not.mpr hvu⟩
    exact ⟨some (j, (pairEq j).symm ⟨v, hvs⟩),
      congrArg Subtype.val ((pairEq j).apply_symm_apply ⟨v, hvs⟩)⟩
  let ψ : Fin (1 + (3 - 1) * k) ≃ Option (Fin k × Fin 2) :=
    { toFun := fun x ↦ if hx : x.1 = 0 then none else
        some (⟨(x.1 - 1) / 2, by have := x.2; omega⟩, ⟨(x.1 - 1) % 2, by omega⟩)
      invFun := fun
        | none => ⟨0, by omega⟩
        | some (j, r) => ⟨1 + 2 * j.1 + r.1, by have := j.2; have := r.2; omega⟩
      left_inv := fun x ↦ by
        by_cases hx : x.1 = 0 <;> simp only [hx, ↓reduceDIte]
        · exact Fin.ext hx.symm
        · exact Fin.ext (by dsimp; omega)
      right_inv := by
        rintro (_ | ⟨j, r⟩); · simp
        have hne : 1 + 2 * j.1 + r.1 ≠ 0 := by omega
        simp only [hne, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq]
        exact ⟨Fin.ext (by dsimp; have := r.2; omega), Fin.ext (by dsimp; have := r.2; omega)⟩ }
  let φ : Fin (1 + (3 - 1) * k) ≃ V := ψ.trans (Equiv.ofBijective g ⟨hginj, hgsurj⟩)
  have hφ : ∀ x, φ x = g (ψ x) := fun _ ↦ rfl
  have hedge_map : ∀ j : Fin k, (looseStarEdge 3 k j).map φ.toEmbedding = (eqE j).1 := fun j ↦ by
    ext v; simp only [mem_map, Equiv.toEmbedding_apply, hφ]
    refine ⟨fun ⟨x, hx, hv⟩ ↦ ?_, fun hv ↦ ?_⟩
    · subst hv
      rcases (mem_looseStarEdge_iff (by decide)).mp hx with hx0 | ⟨h1, h2⟩
      · simp only [ψ, Equiv.coe_fn_mk, hx0, ↓reduceDIte, g]; exact hall _ (eqE j).2
      · have hx0 : x.1 ≠ 0 := by omega
        simp only [ψ, Equiv.coe_fn_mk, hx0, ↓reduceDIte, g]
        rw [show (⟨(x.1 - 1) / 2, _⟩ : Fin k) = j from Fin.ext (by dsimp; omega)]
        exact (mem_sdiff.mp (pairEq j _).2).1
    · by_cases hvu : v = u₀
      · subst hvu
        exact ⟨⟨0, by omega⟩, (mem_looseStarEdge_iff (by decide)).mpr (Or.inl rfl),
          by simp [ψ, g]⟩
      · have hvs : v ∈ (eqE j).1 \ {u₀} := mem_sdiff.mpr ⟨hv, mem_singleton.not.mpr hvu⟩
        let r : Fin 2 := (pairEq j).symm ⟨v, hvs⟩
        refine ⟨ψ.symm (some (j, r)), (mem_looseStarEdge_iff (by decide)).mpr
          (Or.inr ⟨by simp only [ψ, Equiv.coe_fn_symm_mk]; omega,
            by simp only [ψ, Equiv.coe_fn_symm_mk]; have := r.2; omega⟩), ?_⟩
        rw [ψ.apply_symm_apply]; exact congrArg Subtype.val ((pairEq j).apply_symm_apply ⟨v, hvs⟩)
  refine (isIso_iff.mpr ⟨⟨φ, fun e _ ↦ ?_⟩⟩).symm; rw [mem_edges_looseStarUniform_iff]
  exact ⟨fun ⟨j, h⟩ ↦ h ▸ (hedge_map j).symm ▸ (eqE j).2, fun he ↦
    ⟨eqE.symm ⟨e.map φ.toEmbedding, he⟩, Finset.map_injective φ.toEmbedding
      (by rw [hedge_map, eqE.apply_symm_apply])⟩⟩

/-- A connected linear `3`-uniform hypergraph on a finite vertex type `V` is a loose star iff it
admits a `1`-center. -/
theorem isStarSubgraph_iff_exists_isCenter [Finite V] [DecidableEq V]
    {U : UniformHypergraph 3 V} (hlin : U.IsLinear) (hconn : U.toHypergraph.IsConnected) :
    IsStarSubgraph U ↔ ∃ u : V, IsCenter U u := by
  rw [isStarSubgraph_def]
  refine ⟨fun ⟨k, hiso⟩ ↦ ?_, fun ⟨u₀, hu₀⟩ ↦ ⟨#U.edges,
    isIso_looseStarUniform_of_forall_mem_edges hlin hconn
      ((isCenter_iff_forall_mem_edges hlin hconn u₀).mp hu₀)⟩⟩
  rcases isIso_iff.mp hiso.symm with ⟨φ⟩
  refine ⟨φ ⟨0, by omega⟩, (Iso.isCenter_iff φ).mpr
    ((isCenter_iff_forall_mem_edges (isLinear_looseStarUniform (by decide) k)
      (isConnected_looseStarUniform (by decide) k) _).mpr fun e he ↦ ?_)⟩
  rcases mem_edges_looseStarUniform_iff.mp he with ⟨j, rfl⟩
  exact (mem_looseStarEdge_iff (by decide)).mpr (Or.inl rfl)

/-- Explicit hyperedge set of the `3`-uniform loose `3`-cycle `C_3`. -/
lemma edges_looseCycle_three :
    (looseCycle 3 3).edges = {{0, 1, 2}, {2, 3, 4}, {4, 5, 0}} :=
  edges_looseCycle_three_three

/-- A connected linear `3`-uniform hypergraph on a finite vertex type is a loose star iff it embeds
neither `P_3` (`loosePath 3 3`) nor `C_3` (`looseCycle 3 3`). -/
theorem isStarSubgraph_iff_not_embeds_p3_c3 [Finite V] [DecidableEq V]
    {U : UniformHypergraph 3 V} (hlin : U.IsLinear) (hconn : U.toHypergraph.IsConnected) :
    IsStarSubgraph U ↔ ¬ (loosePath 3 3).Embeds U ∧ ¬ (looseCycle 3 3).Embeds U := by
  rw [isStarSubgraph_iff_exists_isCenter hlin hconn]
  refine ⟨fun ⟨u₀, hu₀⟩ ↦ ?_, fun ⟨hnp3, hnc3⟩ ↦ ?_⟩
  · have hall := (isCenter_iff_forall_mem_edges hlin hconn u₀).mp hu₀
    refine ⟨fun hp3 ↦ ?_, fun hc3 ↦ ?_⟩
    · rcases (exists_isLinearPathSeq_iff_embeds_loosePath U 3).mpr hp3 with ⟨w, hw⟩
      rcases (isLinearPathSeq_def U 3 w).mp hw with ⟨hinj, hed⟩
      have hu0 := hall _ (hed 0); have hu2 := hall _ (hed 2)
      dsimp at hu0 hu2; simp only [mem_insert, mem_singleton] at hu0 hu2
      rcases hu0 with rfl | rfl | rfl <;> rcases hu2 with h | h | h <;>
        exact absurd (hinj h) (by decide)
    · rcases embeds_iff.mp hc3 with ⟨f, hf⟩; rcases isEmbed_iff.mp hf with ⟨hinj, hhom⟩
      have hm : ∀ (a b c : Fin 6), ({a, b, c} : Finset (Fin 6)) ∈ (looseCycle 3 3).edges →
          u₀ ∈ ({f a, f b, f c} : Finset V) := fun a b c he ↦
        hall _ (by simpa [image_insert] using hhom.image_mem he)
      have hu0 := hm 0 1 2 (by rw [edges_looseCycle_three]; simp)
      have hu1 := hm 2 3 4 (by rw [edges_looseCycle_three]; simp)
      have hu2 := hm 4 5 0 (by rw [edges_looseCycle_three]; simp)
      simp only [mem_insert, mem_singleton] at hu0 hu1 hu2
      rcases hu0 with rfl | rfl | rfl <;> rcases hu1 with h1 | h1 | h1 <;>
        rcases hu2 with h2 | h2 | h2
      all_goals first | exact absurd (hinj h1) (by decide) | exact absurd (hinj h2) (by decide)
  · by_contra hnostar; push Not at hnostar
    have hno_all : ∀ u : V, ∃ e ∈ U.edges, u ∉ e := fun u ↦ by_contra fun h ↦ by
      push Not at h; exact hnostar u ((isCenter_iff_forall_mem_edges hlin hconn u).mpr h)
    rcases hconn.1 with ⟨v₀, _⟩; obtain ⟨e₁, he₁, _⟩ := hno_all v₀
    obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by rw [U.edge_card e₁ he₁]; decide)
    obtain ⟨e_bad, he_bad, hx₀_not⟩ := hno_all x₀
    obtain ⟨z₀, hz₀⟩ := Finset.card_pos.mp (by rw [U.edge_card e_bad he_bad]; decide)
    obtain ⟨e₂, he₂, he₂₁, ⟨x, hxe⟩⟩ : ∃ e₂ ∈ U.edges, e₂ ≠ e₁ ∧ (e₁ ∩ e₂).Nonempty := by
      by_cases hz_in : z₀ ∈ e₁
      · exact ⟨e_bad, he_bad, fun h ↦ hx₀_not (h ▸ hx₀), ⟨z₀, mem_inter.mpr ⟨hz_in, hz₀⟩⟩⟩
      · obtain ⟨a, b, ha, hnb, ⟨s, hs, has, hbs⟩⟩ := exists_adj_boundary
          (hconn.2 (by simp : x₀ ∈ _) (by simp : z₀ ∈ _)).2.2 hx₀ hz_in
        rw [toHypergraph_edgeSet] at hs; rcases hs with ⟨e₂, he₂, rfl⟩
        exact ⟨e₂, he₂, fun h ↦ hnb (h ▸ hbs), ⟨a, mem_inter.mpr ⟨ha, has⟩⟩⟩
    rcases mem_inter.mp hxe with ⟨hxe₁, hxe₂⟩; obtain ⟨f_bad, hf_bad, hx_not_f⟩ := hno_all x
    let Sx : V → Prop := fun z ↦ ∃ e ∈ U.edges, x ∈ e ∧ z ∈ e
    obtain ⟨q₀, hq₀⟩ := Finset.card_pos.mp (by rw [U.edge_card f_bad hf_bad]; decide)
    obtain ⟨e₃, he₃, hx_not_e₃, a, hae₃, ⟨g₂, hg₂, hxg₂, hag₂⟩⟩ :
        ∃ e₃ ∈ U.edges, x ∉ e₃ ∧ ∃ a ∈ e₃, Sx a := by
      by_cases hq_sx : Sx q₀
      · exact ⟨f_bad, hf_bad, hx_not_f, q₀, hq₀, hq_sx⟩
      · obtain ⟨a, b, ha, hnb, ⟨s, hs, has, hbs⟩⟩ := exists_adj_boundary
          (hconn.2 (by simp : x ∈ _) (by simp : q₀ ∈ _)).2.2 ⟨e₁, he₁, hxe₁, hxe₁⟩ hq_sx
        rw [toHypergraph_edgeSet] at hs; rcases hs with ⟨e₃, he₃, rfl⟩
        exact ⟨e₃, he₃, fun hxe₃ ↦ hnb ⟨e₃, he₃, hxe₃, hbs⟩, a, has, ha⟩
    obtain ⟨g₁, hg₁, hg₁₂, hxg₁⟩ : ∃ g₁ ∈ U.edges, g₁ ≠ g₂ ∧ x ∈ g₁ :=
      if h1 : e₁ = g₂ then ⟨e₂, he₂, h1 ▸ he₂₁, hxe₂⟩ else ⟨e₁, he₁, h1, hxe₁⟩
    have hax : a ≠ x := fun h ↦ hx_not_e₃ (h ▸ hae₃)
    have hg₂₃ : g₂ ≠ e₃ := fun h ↦ hx_not_e₃ (h ▸ hxg₂)
    have hg₁₃ : g₁ ≠ e₃ := fun h ↦ hx_not_e₃ (h ▸ hxg₁)
    obtain ⟨b₁, hb₁x, hb₁a, hg₂_eq⟩ := exists_third_of_two_mem_edge hg₂ hax.symm hxg₂ hag₂
    have hdisj₁₂ : ∀ z ∈ g₂, z ∈ g₁ → z = x := fun z hz₂ hz₁ ↦ by_contra fun hzx ↦
      hg₁₂ (hlin.eq_of_pair_subset hg₁ hg₂ hzx hz₁ hxg₁ hz₂ hxg₂)
    have hdisj₂₃ : ∀ z ∈ e₃, z ∈ g₂ → z = a := fun z hz₃ hz₂ ↦ by_contra fun hza ↦
      hg₂₃ (hlin.eq_of_pair_subset hg₂ he₃ hza hz₂ hag₂ hz₃ hae₃)
    by_cases h_inter : (g₁ ∩ e₃).Nonempty
    · rcases h_inter with ⟨y, hy⟩; rcases mem_inter.mp hy with ⟨hyg₁, hye₃⟩
      have hyx : y ≠ x := fun h ↦ hx_not_e₃ (h ▸ hye₃)
      have hya : y ≠ a := fun h ↦ hyx (hdisj₁₂ y (h ▸ hag₂) hyg₁)
      obtain ⟨c, hca, hcy, he₃_eq⟩ := exists_third_of_two_mem_edge he₃ hya.symm hae₃ hye₃
      obtain ⟨d, hdy, hdx, hg₁_eq⟩ := exists_third_of_two_mem_edge hg₁ hyx hyg₁ hxg₁
      have hdisj₁₃ : ∀ z ∈ e₃, z ∈ g₁ → z = y := fun z hz₃ hz₁ ↦ by_contra fun hzy ↦
        hg₁₃ (hlin.eq_of_pair_subset hg₁ he₃ hzy hz₁ hyg₁ hz₃ hye₃)
      have hb₁_g₁ : b₁ ∉ g₁ := fun h ↦ hb₁x (hdisj₁₂ b₁ (by rw [hg₂_eq]; simp) h)
      have hb₁_e₃ : b₁ ∉ e₃ := fun h ↦ hb₁a (hdisj₂₃ b₁ h (by rw [hg₂_eq]; simp))
      have hc_g₂ : c ∉ g₂ := fun h ↦ hca (hdisj₂₃ c (by rw [he₃_eq]; simp) h)
      have hc_g₁ : c ∉ g₁ := fun h ↦ hcy (hdisj₁₃ c (by rw [he₃_eq]; simp) h)
      have hd_g₂ : d ∉ g₂ := fun h ↦ hdx (hdisj₁₂ d h (by rw [hg₁_eq]; simp))
      have hnd : ([x, b₁, a, c, y, d] : List V).Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
          not_false_eq_true, List.nodup_nil, and_true]
        exact ⟨⟨hb₁x.symm, hax.symm, fun h ↦ hc_g₂ (h ▸ by rw [hg₂_eq]; simp), hyx.symm, hdx.symm⟩,
          ⟨hb₁a, fun h ↦ hb₁_e₃ (h ▸ by rw [he₃_eq]; simp),
            fun h ↦ hb₁_e₃ (h ▸ by rw [he₃_eq]; simp), fun h ↦ hb₁_g₁ (h ▸ by rw [hg₁_eq]; simp)⟩,
          ⟨hca.symm, hya.symm, fun h ↦ hd_g₂ (h ▸ by rw [hg₂_eq]; simp)⟩,
          ⟨hcy, fun h ↦ hc_g₁ (h ▸ by rw [hg₁_eq]; simp)⟩, hdy.symm⟩
      let f : Fin 6 → V := fun i ↦ [x, b₁, a, c, y, d][i.1]
      refine hnc3 (embeds_iff.mpr ⟨f, isEmbed_iff.mpr ⟨fun_inj_of_nodup rfl hnd,
        isHom_iff.mpr fun e he ↦ ?_⟩⟩)
      rw [edges_looseCycle_three] at he; simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl | rfl <;>
        [simpa [f, image_insert] using hg₂_eq ▸ hg₂;
         simpa [f, image_insert] using he₃_eq ▸ he₃;
         simpa [f, image_insert] using hg₁_eq ▸ hg₁]
    · rw [Finset.not_nonempty_iff_eq_empty] at h_inter
      obtain ⟨p₁, p₂, hp₁₂, hp₁x, hp₂x, hg₁_eq⟩ := exists_other_two_of_mem_edge hg₁ hxg₁
      obtain ⟨c₁, c₂, hc₁₂, hc₁a, hc₂a, he₃_eq⟩ := exists_other_two_of_mem_edge he₃ hae₃
      have hdisj₁₃ : ∀ z ∈ g₁, z ∉ e₃ := fun z hz₁ hz₃ ↦
        notMem_empty z (h_inter ▸ mem_inter.mpr ⟨hz₁, hz₃⟩)
      have hp₁_g₂ : p₁ ∉ g₂ := fun h ↦ hp₁x (hdisj₁₂ p₁ h (by rw [hg₁_eq]; simp))
      have hp₂_g₂ : p₂ ∉ g₂ := fun h ↦ hp₂x (hdisj₁₂ p₂ h (by rw [hg₁_eq]; simp))
      have hp₁_e₃ : p₁ ∉ e₃ := hdisj₁₃ p₁ (by rw [hg₁_eq]; simp)
      have hp₂_e₃ : p₂ ∉ e₃ := hdisj₁₃ p₂ (by rw [hg₁_eq]; simp)
      have hc₁_g₂ : c₁ ∉ g₂ := fun h ↦ hc₁a (hdisj₂₃ c₁ (by rw [he₃_eq]; simp) h)
      have hc₂_g₂ : c₂ ∉ g₂ := fun h ↦ hc₂a (hdisj₂₃ c₂ (by rw [he₃_eq]; simp) h)
      have hnd : ([p₁, p₂, x, b₁, a, c₁, c₂] : List V).Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
          not_false_eq_true, List.nodup_nil, and_true]
        exact ⟨⟨hp₁₂, hp₁x, fun h ↦ hp₁_g₂ (h ▸ by rw [hg₂_eq]; simp),
            fun h ↦ hp₁_g₂ (h ▸ by rw [hg₂_eq]; simp), fun h ↦ hp₁_e₃ (h ▸ by rw [he₃_eq]; simp),
            fun h ↦ hp₁_e₃ (h ▸ by rw [he₃_eq]; simp)⟩,
          ⟨hp₂x, fun h ↦ hp₂_g₂ (h ▸ by rw [hg₂_eq]; simp),
            fun h ↦ hp₂_g₂ (h ▸ by rw [hg₂_eq]; simp), fun h ↦ hp₂_e₃ (h ▸ by rw [he₃_eq]; simp),
            fun h ↦ hp₂_e₃ (h ▸ by rw [he₃_eq]; simp)⟩,
          ⟨hb₁x.symm, hax.symm, fun h ↦ hc₁_g₂ (h ▸ by rw [hg₂_eq]; simp),
            fun h ↦ hc₂_g₂ (h ▸ by rw [hg₂_eq]; simp)⟩,
          ⟨hb₁a, fun h ↦ hc₁_g₂ (h ▸ by rw [hg₂_eq]; simp),
            fun h ↦ hc₂_g₂ (h ▸ by rw [hg₂_eq]; simp)⟩, ⟨hc₁a.symm, hc₂a.symm⟩, hc₁₂⟩
      refine hnp3 ((exists_isLinearPathSeq_iff_embeds_loosePath U 3).mp
        ⟨fun i ↦ [p₁, p₂, x, b₁, a, c₁, c₂][i.1],
          (isLinearPathSeq_def U 3 _).mpr ⟨fun_inj_of_nodup rfl hnd, fun j ↦ ?_⟩⟩)
      fin_cases j
      · change {p₁, p₂, x} ∈ U.edges
        rwa [show ({p₁, p₂, x} : Finset V) = {x, p₁, p₂} by
          ext z; simp only [mem_insert, mem_singleton]; tauto, ← hg₁_eq]
      · exact hg₂_eq ▸ hg₂
      · exact he₃_eq ▸ he₃

/-- A `3`-uniform loose star `U` on a finite vertex type `V` has `Fintype.card V = 2 * #U.edges + 1`
vertices. -/
theorem IsStarSubgraph.card_eq_two_mul_card_edges_add_one [Fintype V]
    {U : UniformHypergraph 3 V} (h : IsStarSubgraph U) :
    Fintype.card V = 2 * #U.edges + 1 := by
  rcases (isStarSubgraph_def U).mp h with ⟨k, hiso⟩; rcases isIso_iff.mp hiso with ⟨φ⟩
  have he : #U.edges = k := by
    rw [φ.card_edges_eq, card_edges_looseStarUniform (by decide) k]
  have hv : Fintype.card V = 1 + 2 * k := by simpa using Fintype.card_congr φ.toEquiv
  omega

/-- A `3`-uniform loose star `U` on a finite vertex type `V` satisfies
`2 * #U.edges + 1 ≤ Fintype.card V`. -/
theorem IsStarSubgraph.two_mul_card_edges_add_one_le_card [Fintype V]
    {U : UniformHypergraph 3 V} (h : IsStarSubgraph U) :
    2 * #U.edges + 1 ≤ Fintype.card V :=
  h.card_eq_two_mul_card_edges_add_one.symm.le

private lemma card_and_edges_le_of_embeds [Fintype U₀] [Fintype V] [DecidableEq V]
    {F : UniformHypergraph 3 U₀} {U : UniformHypergraph 3 V} (hemb : F.Embeds U) :
    Fintype.card U₀ ≤ Fintype.card V ∧ #F.edges ≤ #U.edges := by
  rcases embeds_iff.mp hemb with ⟨f, hf⟩; rcases isEmbed_iff.mp hf with ⟨hinj, hhom⟩
  let emb : U₀ ↪ V := ⟨f, hinj⟩
  exact ⟨Fintype.card_le_of_injective f hinj, Finset.card_le_card_of_injOn (fun e ↦ e.map emb)
    (fun e he ↦ Finset.mem_coe.mpr (by
      dsimp only; rw [Finset.map_eq_image]; exact hhom.image_mem he))
    (fun _ _ _ _ heq ↦ Finset.map_injective emb heq)⟩

/-- Connected linear non-star `3`-graphs on a finite vertex type have at least `3` hyperedges. -/
theorem three_le_card_edges_of_not_isStarSubgraph [Finite V]
    {U : UniformHypergraph 3 V} (hlin : U.IsLinear) (hconn : U.toHypergraph.IsConnected)
    (hns : ¬ IsStarSubgraph U) : 3 ≤ #U.edges := by
  classical
  cases nonempty_fintype V
  rw [isStarSubgraph_iff_not_embeds_p3_c3 hlin hconn, not_and_or, not_not, not_not] at hns
  rcases hns with hp3 | hc3
  · have h := (card_and_edges_le_of_embeds hp3).2; rwa [card_edges_loosePath (by decide) 3] at h
  · have h := (card_and_edges_le_of_embeds hc3).2
    rwa [card_edges_looseCycle (by decide) (by decide)] at h

/-- Connected linear non-star `3`-graphs on a finite vertex type have at least `6` vertices. -/
theorem six_le_card_of_not_isStarSubgraph [Fintype V]
    {U : UniformHypergraph 3 V} (hlin : U.IsLinear) (hconn : U.toHypergraph.IsConnected)
    (hns : ¬ IsStarSubgraph U) : 6 ≤ Fintype.card V := by
  classical
  rw [isStarSubgraph_iff_not_embeds_p3_c3 hlin hconn, not_and_or, not_not, not_not] at hns
  rcases hns with hp3 | hc3 <;> [have h := (card_and_edges_le_of_embeds hp3).1;
    have h := (card_and_edges_le_of_embeds hc3).1] <;> (simp at h; omega)

end IsoAndStars

/-! ### 2. Concrete Center Invariants -/

section Example33

private lemma looseStarEdge_eq {k : ℕ} (j : Fin k) (s : Finset (Fin (1 + (3 - 1) * k)))
    (h : ∀ v, (v.1 = 0 ∨ 1 + (3 - 1) * j.1 ≤ v.1 ∧ v.1 < 1 + (3 - 1) * j.1 + (3 - 1)) ↔ v ∈ s) :
    looseStarEdge 3 k j = s := by ext v; rw [mem_looseStarEdge_iff (by decide), h]

private lemma loosePathEdge_eq {k : ℕ} (j : Fin k) (s : Finset (Fin (1 + (3 - 1) * k)))
    (h : ∀ v, ((3 - 1) * j.1 ≤ v.1 ∧ v.1 < (3 - 1) * j.1 + 3) ↔ v ∈ s) :
    loosePathEdge 3 k j = s := by ext v; rw [mem_loosePathEdge_iff, h]

private lemma edges_looseStarUniform_one : (looseStarUniform 3 1).edges = {{0, 1, 2}} := by
  rw [looseStarUniform_def, show (univ : Finset (Fin 1)) = {0} by decide,
    image_singleton, looseStarEdge_eq 0 {0, 1, 2} (fun v ↦ by fin_cases v <;> decide)]

/-- Explicit hyperedge set of the `3`-uniform loose `4`-path `P_4`. -/
lemma edges_loosePath_four :
    (loosePath 3 4).edges = {{0, 1, 2}, {2, 3, 4}, {4, 5, 6}, {6, 7, 8}} := by
  rw [loosePath_def, show (univ : Finset (Fin 4)) = {0, 1, 2, 3} by decide]
  simp only [image_insert, image_singleton]
  rw [loosePathEdge_eq 0 {0, 1, 2} (fun v ↦ by fin_cases v <;> decide),
    loosePathEdge_eq 1 {2, 3, 4} (fun v ↦ by fin_cases v <;> decide),
    loosePathEdge_eq 2 {4, 5, 6} (fun v ↦ by fin_cases v <;> decide),
    loosePathEdge_eq 3 {6, 7, 8} (fun v ↦ by fin_cases v <;> decide)]

private lemma overlappingCycleEdge_three_four_eq (i : ℕ) (hi : i < 4) :
    overlappingCycleEdge 3 1 4 i =
      if i = 0 then {0, 1, 2} else if i = 1 then {2, 3, 4} else
      if i = 2 then {4, 5, 6} else {6, 7, 0} := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
    (ext v; rw [mem_overlappingCycleEdge_iff]; fin_cases v <;> decide)

/-- Explicit hyperedge set of the `3`-uniform loose `4`-cycle `C_4`. -/
lemma edges_looseCycle_four :
    (looseCycle 3 4).edges = {{0, 1, 2}, {2, 3, 4}, {4, 5, 6}, {6, 7, 0}} := by
  ext e; rw [mem_looseCycle_edges_iff]; simp only [mem_insert, mem_singleton]
  constructor
  · rintro ⟨_, j, hj, rfl⟩
    rw [overlappingCycleEdge_three_four_eq j hj]
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> simp
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨by decide, 0, by decide, (overlappingCycleEdge_three_four_eq 0 (by decide)).symm⟩
    · exact ⟨by decide, 1, by decide, (overlappingCycleEdge_three_four_eq 1 (by decide)).symm⟩
    · exact ⟨by decide, 2, by decide, (overlappingCycleEdge_three_four_eq 2 (by decide)).symm⟩
    · exact ⟨by decide, 3, by decide, (overlappingCycleEdge_three_four_eq 3 (by decide)).symm⟩

private lemma not_isKCenter_two_of_wit {n : ℕ} (U : UniformHypergraph 3 (Fin n))
    {E : Finset (Finset (Fin n))} (hE : U.edges = E) (L : List (Fin n))
    (h : L.length = 7 ∧ L.Nodup ∧
      ∀ hlen : L.length = 7,
        ({L[0]'(by omega), L[1]'(by omega), L[2]'(by omega)} : Finset (Fin n)) ∈ E ∧
        ({L[2]'(by omega), L[3]'(by omega), L[4]'(by omega)} : Finset (Fin n)) ∈ E ∧
        ({L[4]'(by omega), L[5]'(by omega), L[6]'(by omega)} : Finset (Fin n)) ∈ E) :
    ¬ IsKCenter U 2 (L[0]'(by have := h.1; omega)) := by
  rcases h with ⟨hlen, hnd, hed⟩; rcases hed hlen with ⟨he0, he1, he2⟩
  rw [isKCenter_iff_not_succ]; intro hc
  refine hc (fun i ↦ L[i.1]'(hlen ▸ i.2))
    ((isLinearPathSeq_def U 3 _).mpr ⟨fun_inj_of_nodup hlen hnd, fun j ↦ ?_⟩) rfl
  rw [hE]; fin_cases j <;> assumption

/-- A single `3`-edge (`looseStarUniform 3 1`) has `3` `1`-centers and no center pairs. -/
theorem card_centers_looseStarUniform_one :
    Set.ncard {v | IsCenter (looseStarUniform 3 1) v} = 3 ∧
      centerPairs (looseStarUniform 3 1) = ∅ := by
  have hall : ∀ v : Fin (1 + (3 - 1) * 1), IsCenter (looseStarUniform 3 1) v := fun v ↦ by
    rw [isCenter_iff_forall_mem_edges (isLinear_looseStarUniform (by decide) 1)
      (isConnected_looseStarUniform (by decide) 1), edges_looseStarUniform_one]
    intro e he; rw [mem_singleton.mp he]; fin_cases v <;> decide
  refine ⟨by rw [show {v | IsCenter (looseStarUniform 3 1) v} = Set.univ from
    Set.eq_univ_iff_forall.mpr hall, Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_fin], eq_empty_of_forall_notMem ?_⟩
  intro p hp; rcases (isCenterPair_def _ _).mp (mem_centerPairs_iff.mp hp) with ⟨hcard, hadj, _⟩
  obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp hcard
  refine hadj x (by simp) y (by simp) hxy ⟨↑({0, 1, 2} : Finset (Fin (1 + (3 - 1) * 1))),
    coe_mem_toHypergraph_edgeSet.mpr (by rw [edges_looseStarUniform_one]; simp), ?_, ?_⟩ <;>
    (rw [Finset.mem_coe]; first | (fin_cases x <;> decide) | (fin_cases y <;> decide))

/-- For `k ≥ 3`, the `3`-uniform loose star `looseStarUniform 3 k` has no center pairs. -/
theorem centerPairs_looseStarUniform_of_three_le {k : ℕ} (hk : 3 ≤ k) :
    centerPairs (looseStarUniform 3 k) = ∅ := by
  refine eq_empty_of_forall_notMem fun p hp ↦ ?_
  rcases (isCenterPair_def _ _).mp (mem_centerPairs_iff.mp hp) with ⟨hcard, hadj, hcov⟩
  obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp hcard
  have hmem_iff : ∀ (j : Fin k) (v : Fin (1 + (3 - 1) * k)),
      v ∈ looseStarEdge 3 k j ↔ v.1 = 0 ∨ v.1 = 1 + 2 * j.1 ∨ v.1 = 2 + 2 * j.1 := by
    intro j v; rw [mem_looseStarEdge_iff (by decide)]; omega
  have hadj_not : ∀ j : Fin k, ¬ (x ∈ looseStarEdge 3 k j ∧ y ∈ looseStarEdge 3 k j) :=
    fun j ⟨hx, hy⟩ ↦ hadj x (by simp) y (by simp) hxy ⟨_, coe_mem_toHypergraph_edgeSet.mpr
      (mem_edges_looseStarUniform_iff.mpr ⟨j, rfl⟩), hx, hy⟩
  by_cases hx0 : x.1 = 0
  · have hy0 : y.1 ≠ 0 := fun h ↦ hxy (Fin.ext (hx0.trans h.symm))
    let j : Fin k := ⟨(y.1 - 1) / 2, by have := y.2; omega⟩
    exact hadj_not j ⟨(hmem_iff j x).mpr (Or.inl hx0),
      (hmem_iff j y).mpr (Or.inr (by dsimp [j]; omega))⟩
  · by_cases hy0 : y.1 = 0
    · let j : Fin k := ⟨(x.1 - 1) / 2, by have := x.2; omega⟩
      exact hadj_not j ⟨(hmem_iff j x).mpr (Or.inr (by dsimp [j]; omega)),
        (hmem_iff j y).mpr (Or.inl hy0)⟩
    · have hcov_j : ∀ j : Fin k, (x.1 - 1) / 2 = j.1 ∨ (y.1 - 1) / 2 = j.1 := fun j ↦ by
        rcases hcov (looseStarEdge 3 k j)
            (mem_edges_looseStarUniform_iff.mpr ⟨j, rfl⟩) with ⟨z, hz⟩
        rcases mem_inter.mp hz with ⟨hze, hzp⟩; rw [hmem_iff] at hze
        rcases mem_insert.mp hzp with rfl | hzy
        · exact Or.inl (by omega)
        · rw [mem_singleton.mp hzy] at hze; exact Or.inr (by omega)
      have h0 := hcov_j ⟨0, by omega⟩; have h1 := hcov_j ⟨1, by omega⟩
      have h2 := hcov_j ⟨2, by omega⟩; dsimp at h0 h1 h2; omega

/-- For `k ≥ 3`, the `3`-uniform loose star `looseStarUniform 3 k` has `γ = 0`. -/
theorem maxDisjointCenterPairs_looseStarUniform_of_three_le {k : ℕ} (hk : 3 ≤ k) :
    maxDisjointCenterPairs (looseStarUniform 3 k) = 0 := by
  obtain ⟨M, hsub, _, hcard⟩ := exists_eq_maxDisjointCenterPairs (looseStarUniform 3 k)
  have hM : M = ∅ := eq_empty_of_forall_notMem fun p hp ↦ by
    have hm := mem_centerPairs_iff.mpr (hsub p hp)
    rw [centerPairs_looseStarUniform_of_three_le hk] at hm; exact notMem_empty p hm
  rw [← hcard, hM, card_empty]

/-- `S_3` (`looseStarUniform 3 3`) has `0` center pairs. -/
theorem card_centerPairs_looseStarUniform_three : #(centerPairs (looseStarUniform 3 3)) = 0 := by
  rw [centerPairs_looseStarUniform_of_three_le (by decide), card_empty]

/-- `S_3` (`looseStarUniform 3 3`) has `7` `2`-centers. -/
theorem card_twoCenters_looseStarUniform_three : #(twoCenters (looseStarUniform 3 3)) = 7 := by
  have hnp3 := ((isStarSubgraph_iff_not_embeds_p3_c3 (isLinear_looseStarUniform (by decide) 3)
    (isConnected_looseStarUniform (by decide) 3)).mp
    ((isStarSubgraph_def _).mpr ⟨3, isIso_refl _⟩)).1
  rw [eq_univ_iff_forall.mpr fun v ↦ mem_twoCenters_iff.mpr (isKCenter_iff_not_succ.mpr
    fun w hw _ ↦ hnp3 ((exists_isLinearPathSeq_iff_embeds_loosePath _ 3).mp ⟨w, hw⟩))]; decide

private def witP4 : Fin 9 → List (Fin 9) :=
  ![[0, 1, 2, 3, 4, 5, 6], [1, 0, 2, 3, 4, 5, 6], [2, 3, 4, 5, 6, 7, 8],
    [3, 2, 4, 5, 6, 7, 8], [0, 1, 2, 3, 4, 5, 6], [5, 6, 4, 3, 2, 1, 0],
    [6, 5, 4, 3, 2, 1, 0], [7, 8, 6, 5, 4, 3, 2], [8, 7, 6, 5, 4, 3, 2]]

/-- The unique `2`-center of `P_4` (`loosePath 3 4`) is its middle shared vertex `4`. -/
theorem twoCenters_loosePath_four_eq : twoCenters (loosePath 3 4) = {4} := by
  ext v; rw [mem_twoCenters_iff, mem_singleton]
  by_cases hv4 : v = 4
  · subst hv4; refine iff_of_true (isKCenter_iff_not_succ.mpr fun w hw h0 ↦ ?_) rfl
    rcases (isLinearPathSeq_def _ _ _).mp hw with ⟨hinj, hed⟩
    have he0 : ({w 0, w 1, w 2} : Finset (Fin 9)) ∈ _ := hed 0
    have he1 : ({w 2, w 3, w 4} : Finset (Fin 9)) ∈ _ := hed 1
    have he2 : ({w 4, w 5, w 6} : Finset (Fin 9)) ∈ _ := hed 2
    rw [edges_loosePath_four] at he0 he1 he2; have h0' : w 0 = 4 := h0
    have he01 : ({w 0, w 1, w 2} : Finset (Fin 9)) ≠ {w 2, w 3, w 4} := fun h ↦
      (by simp [hinj.ne (by decide : (3 : Fin 7) ≠ 0), hinj.ne (by decide : (3 : Fin 7) ≠ 1),
        hinj.ne (by decide : (3 : Fin 7) ≠ 2)] : w 3 ∉ ({w 0, w 1, w 2} : Finset _)) (h ▸ by simp)
    have he12 : ({w 2, w 3, w 4} : Finset (Fin 9)) ≠ {w 4, w 5, w 6} := fun h ↦
      (by simp [hinj.ne (by decide : (5 : Fin 7) ≠ 2), hinj.ne (by decide : (5 : Fin 7) ≠ 3),
        hinj.ne (by decide : (5 : Fin 7) ≠ 4)] : w 5 ∉ ({w 2, w 3, w 4} : Finset _)) (h ▸ by simp)
    have hw0_in : (4 : Fin 9) ∈ ({w 0, w 1, w 2} : Finset (Fin 9)) := h0' ▸ by simp
    have h02 : w 0 ≠ w 2 := hinj.ne (by decide); have h24 : w 2 ≠ w 4 := hinj.ne (by decide)
    have hw2_0 : w 2 ∈ ({w 0, w 1, w 2} : Finset _) := by simp
    have hw2_1 : w 2 ∈ ({w 2, w 3, w 4} : Finset _) := by simp
    have hw4_1 : w 4 ∈ ({w 2, w 3, w 4} : Finset _) := by simp
    have hw4_2 : w 4 ∈ ({w 4, w 5, w 6} : Finset _) := by simp
    simp only [mem_insert, mem_singleton] at he0 he1 he2
    rcases he0 with h_e0 | h_e0 | h_e0 | h_e0 <;>
      (rw [h_e0] at hw0_in hw2_0 he01; try exact absurd hw0_in (by decide)) <;>
      rcases he1 with h_e1 | h_e1 | h_e1 | h_e1 <;>
      (rw [h_e1] at he01 hw2_1 hw4_1 he12; try exact absurd rfl he01) <;>
      rcases he2 with h_e2 | h_e2 | h_e2 | h_e2 <;>
      (rw [h_e2] at he12 hw4_2; try exact absurd rfl he12)
    all_goals
      revert h0' h02 h24 hw2_0 hw2_1 hw4_1 hw4_2
      generalize w 0 = a0; generalize w 2 = a2; generalize w 4 = a4; revert a0 a2 a4; decide
  · refine iff_of_false ?_ hv4
    let f := not_isKCenter_two_of_wit _ edges_loosePath_four
    fin_cases v
    all_goals first
      | exact absurd (by decide) hv4
      | exact f (witP4 0) (by decide) | exact f (witP4 1) (by decide)
      | exact f (witP4 2) (by decide) | exact f (witP4 3) (by decide)
      | exact f (witP4 5) (by decide) | exact f (witP4 6) (by decide)
      | exact f (witP4 7) (by decide) | exact f (witP4 8) (by decide)

/-- `P_4` (`loosePath 3 4`) has `1` `2`-center. -/
theorem card_twoCenters_loosePath_four : #(twoCenters (loosePath 3 4)) = 1 := by
  rw [twoCenters_loosePath_four_eq]; decide

private def tripleMemB {n : ℕ} (x : Fin n) (t : Fin n × Fin n × Fin n) : Bool :=
  x == t.1 || x == t.2.1 || x == t.2.2

private lemma tripleMemB_iff {n : ℕ} {x : Fin n} {t : Fin n × Fin n × Fin n} :
    tripleMemB x t = true ↔ x = t.1 ∨ x = t.2.1 ∨ x = t.2.2 := by
  simp [tripleMemB, Bool.or_eq_true, beq_iff_eq, or_assoc]

private lemma edges_mem_triples {n : ℕ} {U : UniformHypergraph 3 (Fin n)}
    (L : List (Fin n × Fin n × Fin n))
    (h : ∀ e ∈ U.edges, e ∈ L.map fun t ↦ ({t.1, t.2.1, t.2.2} : Finset (Fin n))) :
    ∀ e ∈ U.edges, ∃ t ∈ L, e = {t.1, t.2.1, t.2.2} := fun e he ↦ by
  rcases List.mem_map.mp (h e he) with ⟨t, ht, rfl⟩; exact ⟨t, ht, rfl⟩

private lemma isCenterPair_of_triples {n : ℕ} {U : UniformHypergraph 3 (Fin n)}
    (L : List (Fin n × Fin n × Fin n)) (hsub : ∀ e ∈ U.edges, ∃ t ∈ L, e = {t.1, t.2.1, t.2.2})
    {x y : Fin n} (hxy : x ≠ y) (hok : (L.all fun t ↦ !(tripleMemB x t && tripleMemB y t) &&
      (tripleMemB x t || tripleMemB y t)) = true) : IsCenterPair U {x, y} := by
  rw [isCenterPair_pair_iff hxy]; have hall := List.all_eq_true.mp hok
  refine ⟨fun ⟨s, hs, hx, hy⟩ ↦ ?_, fun e he ↦ ?_⟩
  · rw [toHypergraph_edgeSet] at hs; rcases hs with ⟨e, he, rfl⟩; obtain ⟨t, htL, rfl⟩ := hsub e he
    simp only [Finset.mem_coe, mem_insert, mem_singleton] at hx hy
    have ht := hall t htL; rw [tripleMemB_iff.mpr hx, tripleMemB_iff.mpr hy] at ht
    exact absurd ht (by decide)
  · obtain ⟨t, htL, rfl⟩ := hsub e he; have ht := hall t htL
    simp only [Bool.and_eq_true, Bool.or_eq_true, tripleMemB_iff, mem_insert, mem_singleton] at ht ⊢
    exact ht.2

private lemma disjoint_pair_of_ne {α : Type*} [DecidableEq α] {a b c d : α}
    (h1 : a ≠ c) (h2 : a ≠ d) (h3 : b ≠ c) (h4 : b ≠ d) : Disjoint ({a, b} : Finset α) {c, d} :=
  disjoint_left.mpr fun _ hz1 hz2 ↦ by
    rcases mem_insert.mp hz1 with rfl | hb' <;> rcases mem_insert.mp hz2 with rfl | hd'
    · exact h1 rfl
    · exact h2 (mem_singleton.mp hd')
    · exact h3 (mem_singleton.mp hb').symm
    · exact h4 ((mem_singleton.mp hb').symm.trans (mem_singleton.mp hd'))

private lemma two_le_gamma_of_pairs {α : Type*} [Fintype α] [DecidableEq α]
    {U : UniformHypergraph 3 α} (a₁ b₁ a₂ b₂ : α) (hnd : ([a₁, b₁, a₂, b₂] : List α).Nodup)
    (hp₁ : IsCenterPair U {a₁, b₁}) (hp₂ : IsCenterPair U {a₂, b₂}) :
    2 ≤ maxDisjointCenterPairs U := by
  simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at hnd
  rcases hnd with ⟨⟨_, h13, h14⟩, ⟨h23, h24⟩, _⟩; have hd12 := disjoint_pair_of_ne h13 h14 h23 h24
  have hne12 : ({a₁, b₁} : Finset α) ≠ {a₂, b₂} := fun h ↦
    disjoint_left.mp hd12 (mem_insert_self a₁ _) (by rw [← h]; exact mem_insert_self a₁ _)
  rw [← card_pair hne12]
  refine le_maxDisjointCenterPairs_of_pairwiseDisjoint (fun p hp ↦ ?_) fun p hp q hq hne ↦ ?_
  · rcases mem_insert.mp hp with rfl | hp' <;> [exact hp₁; exact mem_singleton.mp hp' ▸ hp₂]
  · simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;>
      first | exact absurd rfl hne | exact hd12 | exact hd12.symm

private lemma three_le_gamma_of_pairs {α : Type*} [Fintype α] [DecidableEq α]
    {U : UniformHypergraph 3 α} (a₁ b₁ a₂ b₂ a₃ b₃ : α)
    (hnd : ([a₁, b₁, a₂, b₂, a₃, b₃] : List α).Nodup) (hp₁ : IsCenterPair U {a₁, b₁})
    (hp₂ : IsCenterPair U {a₂, b₂}) (hp₃ : IsCenterPair U {a₃, b₃}) :
    3 ≤ maxDisjointCenterPairs U := by
  simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at hnd
  rcases hnd with ⟨⟨_, h13, h14, h15, h16⟩, ⟨h23, h24, h25, h26⟩, ⟨_, h35, h36⟩, ⟨h45, h46⟩, _⟩
  have hd12 := disjoint_pair_of_ne h13 h14 h23 h24; have hd13 := disjoint_pair_of_ne h15 h16 h25 h26
  have hd23 := disjoint_pair_of_ne h35 h36 h45 h46
  have hne12 : ({a₁, b₁} : Finset α) ≠ {a₂, b₂} := fun h ↦
    disjoint_left.mp hd12 (mem_insert_self a₁ _) (by rw [← h]; exact mem_insert_self a₁ _)
  have hne13 : ({a₁, b₁} : Finset α) ≠ {a₃, b₃} := fun h ↦
    disjoint_left.mp hd13 (mem_insert_self a₁ _) (by rw [← h]; exact mem_insert_self a₁ _)
  have hne23 : ({a₂, b₂} : Finset α) ≠ {a₃, b₃} := fun h ↦
    disjoint_left.mp hd23 (mem_insert_self a₂ _) (by rw [← h]; exact mem_insert_self a₂ _)
  rw [show 3 = ({{a₁, b₁}, {a₂, b₂}, {a₃, b₃}} : Finset (Finset α)).card by
    rw [card_insert_of_notMem (by simp [hne12, hne13]), card_pair hne23]]
  refine le_maxDisjointCenterPairs_of_pairwiseDisjoint (fun p hp ↦ ?_) fun p hp q hq hne ↦ ?_
  · simp only [mem_insert, mem_singleton] at hp; rcases hp with rfl | rfl | rfl <;> assumption
  · simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
      first | exact absurd rfl hne | exact hd12 | exact hd13 | exact hd23 |
        exact hd12.symm | exact hd13.symm | exact hd23.symm

/-- The unique center pair of `P_4` (`loosePath 3 4`) is `{2, 6}`. -/
theorem centerPairs_loosePath_four_eq : centerPairs (loosePath 3 4) = {{2, 6}} := by
  have hsub := edges_mem_triples (U := loosePath 3 4) [(0, 1, 2), (2, 3, 4), (4, 5, 6), (6, 7, 8)]
    (by rw [edges_loosePath_four]; intro e he; simp only [mem_insert, mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl <;> simp)
  ext p; rw [mem_centerPairs_iff, mem_singleton]
  refine ⟨fun hp ↦ ?_, fun h ↦ h ▸ isCenterPair_of_triples _ hsub (by decide) (by decide)⟩
  rcases (isCenterPair_def _ _).mp hp with ⟨hcard, _, hcov⟩
  obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp hcard
  rw [edges_loosePath_four] at hcov
  simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq] at hcov
  revert hxy hcov; fin_cases x <;> fin_cases y <;> decide

/-- `P_4` (`loosePath 3 4`) has `1` center pair. -/
theorem card_centerPairs_loosePath_four : #(centerPairs (loosePath 3 4)) = 1 := by
  rw [centerPairs_loosePath_four_eq]; decide

private def witC4 : Fin 8 → List (Fin 8) :=
  ![[0, 1, 2, 3, 4, 5, 6], [1, 0, 2, 3, 4, 5, 6], [2, 3, 4, 5, 6, 7, 0],
    [3, 2, 4, 5, 6, 7, 0], [4, 5, 6, 7, 0, 1, 2], [5, 4, 6, 7, 0, 1, 2],
    [6, 7, 0, 1, 2, 3, 4], [7, 6, 0, 1, 2, 3, 4]]

/-- `C_4` (`looseCycle 3 4`) has `0` `2`-centers. -/
theorem card_twoCenters_looseCycle_four : #(twoCenters (looseCycle 3 4)) = 0 := by
  rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro v hv
  have hv' : ¬ IsKCenter (looseCycle 3 4) 2 v := by
    let f := not_isKCenter_two_of_wit _ edges_looseCycle_four
    fin_cases v
    all_goals first
      | exact f (witC4 0) (by decide) | exact f (witC4 1) (by decide)
      | exact f (witC4 2) (by decide) | exact f (witC4 3) (by decide)
      | exact f (witC4 4) (by decide) | exact f (witC4 5) (by decide)
      | exact f (witC4 6) (by decide) | exact f (witC4 7) (by decide)
  exact hv' (mem_twoCenters_iff.mp hv)

/-- The center pairs of `C_4` (`looseCycle 3 4`) are `{0, 4}` and `{2, 6}`. -/
theorem centerPairs_looseCycle_four_eq :
    centerPairs (looseCycle 3 4) = {{0, 4}, {2, 6}} := by
  have hsub := edges_mem_triples (U := looseCycle 3 4)
    [(0, 1, 2), (2, 3, 4), (4, 5, 6), (6, 7, 0)]
    (by rw [edges_looseCycle_four]; intro e he; simp only [mem_insert, mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl <;> simp)
  ext p; rw [mem_centerPairs_iff, mem_insert, mem_singleton]
  refine ⟨fun hp ↦ ?_, fun h ↦ ?_⟩
  · rcases (isCenterPair_def _ _).mp hp with ⟨hcard, hadj, hcov⟩
    obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp hcard
    have hnot : ∀ e ∈ (looseCycle 3 4).edges, ¬ (x ∈ e ∧ y ∈ e) := fun e he ⟨hx, hy⟩ ↦
      hadj x (by simp) y (by simp) hxy ⟨e, coe_mem_toHypergraph_edgeSet.mpr he, hx, hy⟩
    rw [edges_looseCycle_four] at hcov hnot
    simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq] at hcov hnot
    revert hxy hcov hnot; fin_cases x <;> fin_cases y <;> decide
  · rcases h with rfl | rfl <;> exact isCenterPair_of_triples _ hsub (by decide) (by decide)

/-- `C_4` (`looseCycle 3 4`) has `2` center pairs, `{0, 4}` and `{2, 6}`. -/
theorem card_centerPairs_looseCycle_four : #(centerPairs (looseCycle 3 4)) = 2 := by
  rw [centerPairs_looseCycle_four_eq]; decide

/-- Discrepancy witness for `C_4`: `#(centerPairs (looseCycle 3 4)) ≠ 1`. -/
theorem card_centerPairs_looseCycle_four_ne_one :
    #(centerPairs (looseCycle 3 4)) ≠ 1 := by
  rw [card_centerPairs_looseCycle_four]; decide

/-- `C_4` (`looseCycle 3 4`) has `γ(C_4) = 2` via disjoint center pairs `{0, 4}` and
`{2, 6}`. -/
theorem maxDisjointCenterPairs_looseCycle_four :
    maxDisjointCenterPairs (looseCycle 3 4) = 2 := by
  refine le_antisymm ?_ (two_le_gamma_of_pairs 0 4 2 6 (by decide)
    (mem_centerPairs_iff.mp (by rw [centerPairs_looseCycle_four_eq]; simp))
    (mem_centerPairs_iff.mp (by rw [centerPairs_looseCycle_four_eq]; simp)))
  obtain ⟨M, hsub, _, hcard⟩ := exists_eq_maxDisjointCenterPairs (looseCycle 3 4)
  exact hcard ▸ (card_le_card fun p hp ↦ mem_centerPairs_iff.mpr (hsub p hp)).trans_eq
    card_centerPairs_looseCycle_four

end Example33

/-! ### 3. Classification of Connected Linear `3`-Graphs with `γ(U) ∈ {2, 3}` -/

section Proposition34

variable {V : Type*}

/-- Every hyperedge of a `3`-uniform hypergraph intersects each center pair in `1` vertex. -/
lemma card_inter_eq_one_of_isCenterPair [DecidableEq V] {U : UniformHypergraph 3 V}
    {p e : Finset V} (hp : IsCenterPair U p) (he : e ∈ U.edges) : #(e ∩ p) = 1 := by
  rcases (isCenterPair_def U p).mp hp with ⟨_, hadj, hcov⟩
  have hge : 1 ≤ #(e ∩ p) := card_pos.mpr (hcov e he)
  have hle : #(e ∩ p) ≤ 1 := card_le_one.mpr fun x hx y hy ↦ by_contra fun hxy ↦
    hadj x (mem_inter.mp hx).2 y (mem_inter.mp hy).2 hxy
      ⟨e, coe_mem_toHypergraph_edgeSet.mpr he, (mem_inter.mp hx).1, (mem_inter.mp hy).1⟩
  omega

private lemma maxDisjointCenterPairs_le_three_of_edges_nonempty [Fintype V] [DecidableEq V]
    {U : UniformHypergraph 3 V} (hne : U.edges.Nonempty) : maxDisjointCenterPairs U ≤ 3 := by
  rcases hne with ⟨e, he⟩; obtain ⟨M, hsub, hdisj, hcard⟩ := exists_eq_maxDisjointCenterPairs U
  have hdisj' : (↑M : Set (Finset V)).PairwiseDisjoint (fun p ↦ e ∩ p) :=
    fun p hp q hq hpq ↦ (hdisj hp hq hpq).mono inter_subset_right inter_subset_right
  have hsum : #(M.biUnion (fun p ↦ e ∩ p)) = #M := by
    rw [card_biUnion hdisj', sum_congr rfl fun p hp ↦
      card_inter_eq_one_of_isCenterPair (hsub p hp) he, sum_const, smul_eq_mul, mul_one]
  calc maxDisjointCenterPairs U = #M := hcard.symm
    _ = #(M.biUnion (fun p ↦ e ∩ p)) := hsum.symm
    _ ≤ #e := card_le_card (biUnion_subset.mpr fun _ _ ↦ inter_subset_left)
    _ = 3 := U.edge_card e he

/-- Every connected `3`-uniform hypergraph on a finite vertex type satisfies
`maxDisjointCenterPairs U ≤ 3`. -/
theorem maxDisjointCenterPairs_le_three [Fintype V] [DecidableEq V]
    {U : UniformHypergraph 3 V} (hconn : U.toHypergraph.IsConnected) :
    maxDisjointCenterPairs U ≤ 3 := by
  by_cases hne : U.edges.Nonempty; · exact maxDisjointCenterPairs_le_three_of_edges_nonempty hne
  rw [not_nonempty_iff_eq_empty] at hne
  obtain ⟨M, hsub, _, hcard⟩ := exists_eq_maxDisjointCenterPairs U
  have hM : M = ∅ := eq_empty_of_forall_notMem fun p hp ↦ by
    obtain ⟨x, y, hxy, _⟩ := card_eq_two.mp ((isCenterPair_def U p).mp (hsub p hp)).1
    obtain ⟨e, he, _⟩ := exists_mem_edges_of_ne_of_isConnected hconn hxy
    exact notMem_empty e (hne ▸ he)
  rw [← hcard, hM, card_empty]; decide

/-- Explicit hyperedge set of the `3`-uniform loose `2`-path `P_2`. -/
lemma edges_loosePath_two : (loosePath 3 2).edges = {{0, 1, 2}, {2, 3, 4}} := by
  rw [loosePath_def, show (univ : Finset (Fin 2)) = {0, 1} by decide, image_insert, image_singleton,
    loosePathEdge_eq 0 {0, 1, 2} (fun v ↦ by fin_cases v <;> decide),
    loosePathEdge_eq 1 {2, 3, 4} (fun v ↦ by fin_cases v <;> decide)]

/-- Explicit hyperedge set of the `3`-uniform loose `3`-path `P_3`. -/
lemma edges_loosePath_three : (loosePath 3 3).edges = {{0, 1, 2}, {2, 3, 4}, {4, 5, 6}} := by
  rw [loosePath_def, show (univ : Finset (Fin 3)) = {0, 1, 2} by decide]
  simp only [image_insert, image_singleton]
  rw [loosePathEdge_eq 0 {0, 1, 2} (fun v ↦ by fin_cases v <;> decide),
    loosePathEdge_eq 1 {2, 3, 4} (fun v ↦ by fin_cases v <;> decide),
    loosePathEdge_eq 2 {4, 5, 6} (fun v ↦ by fin_cases v <;> decide)]

/-- `C_3` (`looseCycle 3 3`) achieves `γ(C_3) = 3`. -/
theorem maxDisjointCenterPairs_looseCycle_three :
    maxDisjointCenterPairs (looseCycle 3 3) = 3 := by
  have hsub := edges_mem_triples (U := looseCycle 3 3) [(0, 1, 2), (2, 3, 4), (4, 5, 0)]
    (by rw [edges_looseCycle_three]; decide)
  exact le_antisymm
    (maxDisjointCenterPairs_le_three (isConnected_looseCycle (by decide) (by decide)))
    (three_le_gamma_of_pairs 0 3 1 4 2 5 (by decide)
      (isCenterPair_of_triples _ hsub (by decide) (by decide))
      (isCenterPair_of_triples _ hsub (by decide) (by decide))
      (isCenterPair_of_triples _ hsub (by decide) (by decide)))

/-- `L_{16}` (`graphL16`) achieves `γ(L_{16}) = 3`. -/
theorem maxDisjointCenterPairs_graphL16 : maxDisjointCenterPairs graphL16 = 3 := by
  have hsub := edges_mem_triples (U := graphL16) [(0, 1, 2), (0, 3, 4), (2, 3, 5), (1, 4, 5)]
    (by rw [edges_graphL16]; decide)
  exact le_antisymm
    (maxDisjointCenterPairs_le_three_of_edges_nonempty ⟨{0, 1, 2}, by rw [edges_graphL16]; simp⟩)
    (three_le_gamma_of_pairs 0 5 1 3 2 4 (by decide)
      (isCenterPair_of_triples _ hsub (by decide) (by decide))
      (isCenterPair_of_triples _ hsub (by decide) (by decide))
      (isCenterPair_of_triples _ hsub (by decide) (by decide)))

/-- `C_3` and `L_{16}` are non-isomorphic (`3` edges vs. `4` edges). -/
theorem not_isIso_looseCycle_three_graphL16 :
    ¬ (looseCycle 3 3).IsIso graphL16 := by
  intro h; rcases isIso_iff.mp h with ⟨φ⟩; have h1 := φ.card_edges_eq
  rw [card_edges_looseCycle (by decide) (by decide), card_edges_graphL16] at h1
  omega

private lemma maxDisjointCenterPairs_le_two_of_ne_six [Fintype V] [DecidableEq V]
    {U : UniformHypergraph 3 V} (hconn : U.toHypergraph.IsConnected) (hgt : 1 < Fintype.card V)
    (hne6 : Fintype.card V ≠ 6) : maxDisjointCenterPairs U ≤ 2 := by
  have hle3 := maxDisjointCenterPairs_le_three hconn; by_contra hgt3
  obtain ⟨M, hsub, hdisj, hcard⟩ := exists_eq_maxDisjointCenterPairs U
  have hM3 : #M = 3 := by omega
  have hbi_card : #(M.biUnion id) = 6 := by
    rw [card_biUnion hdisj,
      sum_congr rfl fun p hp ↦ (show #(id p) = 2 from ((isCenterPair_def U p).mp (hsub p hp)).1),
      sum_const, hM3, smul_eq_mul]
  have hbi_univ : M.biUnion id = univ := eq_univ_iff_forall.mpr fun v ↦ by
    obtain ⟨u, huv⟩ := Fintype.exists_ne_of_one_lt_card hgt v
    obtain ⟨e, he, hve⟩ := exists_mem_edges_of_ne_of_isConnected hconn huv
    have hdisj' : (↑M : Set (Finset V)).PairwiseDisjoint (fun p ↦ e ∩ p) :=
      fun p hp q hq hpq ↦ (hdisj hp hq hpq).mono inter_subset_right inter_subset_right
    have h1 : #(M.biUnion (fun p ↦ e ∩ p)) = 3 := by
      rw [card_biUnion hdisj', sum_congr rfl fun p hp ↦
        card_inter_eq_one_of_isCenterPair (hsub p hp) he, sum_const, hM3, smul_eq_mul]
    have h2 : M.biUnion (fun p ↦ e ∩ p) = e :=
      eq_of_subset_of_card_le (biUnion_subset.mpr fun _ _ ↦ inter_subset_left)
        (by rw [h1, U.edge_card e he])
    exact biUnion_subset.mpr (fun p hp _ hx ↦ mem_biUnion.mpr ⟨p, hp, (mem_inter.mp hx).2⟩)
      (h2 ▸ hve)
  exact hne6 (by rw [← card_univ, ← hbi_univ, hbi_card])

/-- Every `3`-uniform loose path `loosePath 3 k` is connected. -/
theorem isConnected_loosePath_three (k : ℕ) : (loosePath 3 k).toHypergraph.IsConnected :=
  ((isLooseHypertree_iff_isLooseForest_and_isConnected (by decide) _).mp
    (isLooseHypertree_loosePath (by decide) k)).2

/-- `P_2` (`loosePath 3 2`) achieves `γ(P_2) = 2`. -/
theorem maxDisjointCenterPairs_loosePath_two : maxDisjointCenterPairs (loosePath 3 2) = 2 := by
  have hsub := edges_mem_triples (U := loosePath 3 2) [(0, 1, 2), (2, 3, 4)]
    (by rw [edges_loosePath_two]; intro e he; simp only [mem_insert, mem_singleton] at he
        rcases he with rfl | rfl <;> simp)
  exact le_antisymm
    (maxDisjointCenterPairs_le_two_of_ne_six (isConnected_loosePath_three 2) (by decide)
      (by decide))
    (two_le_gamma_of_pairs 0 3 1 4 (by decide)
      (isCenterPair_of_triples _ hsub (by decide) (by decide))
      (isCenterPair_of_triples _ hsub (by decide) (by decide)))

/-- Every `3`-uniform loose star `looseStarUniform 3 k` satisfies
`maxDisjointCenterPairs (looseStarUniform 3 k) ≤ 2`. -/
theorem maxDisjointCenterPairs_looseStarUniform_le_two (k : ℕ) :
    maxDisjointCenterPairs (looseStarUniform 3 k) ≤ 2 := by
  classical
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ 3 ≤ k) with rfl | rfl | rfl | hk3
  · obtain ⟨M, hsub, _, hcard⟩ := exists_eq_maxDisjointCenterPairs (looseStarUniform 3 0)
    have hM : M = ∅ := eq_empty_of_forall_notMem fun p hp ↦ by
      have h2 := ((isCenterPair_def _ _).mp (hsub p hp)).1
      have hle : #p ≤ Fintype.card (Fin (1 + (3 - 1) * 0)) := card_le_univ p; simp at hle; omega
    rw [← hcard, hM, card_empty]; decide
  · obtain ⟨M, hsub, _, hcard⟩ := exists_eq_maxDisjointCenterPairs (looseStarUniform 3 1)
    have hM : M = ∅ := eq_empty_of_forall_notMem fun p hp ↦ by
      have hm := mem_centerPairs_iff.mpr (hsub p hp)
      rw [card_centers_looseStarUniform_one.2] at hm; exact notMem_empty p hm
    rw [← hcard, hM, card_empty]; decide
  · rw [IsIso.maxDisjointCenterPairs_eq (looseStarUniform_two_isIso_loosePath_two (by decide)),
      maxDisjointCenterPairs_loosePath_two]
  · rw [maxDisjointCenterPairs_looseStarUniform_of_three_le hk3]; decide

/-- `P_3` (`loosePath 3 3`) achieves `γ(P_3) = 2`. -/
theorem maxDisjointCenterPairs_loosePath_three : maxDisjointCenterPairs (loosePath 3 3) = 2 := by
  have hsub := edges_mem_triples (U := loosePath 3 3) [(0, 1, 2), (2, 3, 4), (4, 5, 6)]
    (by rw [edges_loosePath_three]; intro e he; simp only [mem_insert, mem_singleton] at he
        rcases he with rfl | rfl | rfl <;> simp)
  exact le_antisymm
    (maxDisjointCenterPairs_le_two_of_ne_six (isConnected_loosePath_three 3) (by decide)
      (by decide))
    (two_le_gamma_of_pairs 0 4 2 6 (by decide)
      (isCenterPair_of_triples _ hsub (by decide) (by decide))
      (isCenterPair_of_triples _ hsub (by decide) (by decide)))

/-- `L_{14}` (`graphL14`) achieves `γ(L_{14}) = 2`. -/
theorem maxDisjointCenterPairs_graphL14 : maxDisjointCenterPairs graphL14 = 2 := by
  have hsub := edges_mem_triples (U := graphL14) [(0, 1, 2), (2, 3, 4), (4, 5, 6), (0, 3, 6)]
    (by rw [edges_graphL14]; intro e he; simp only [mem_insert, mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl <;> simp)
  exact le_antisymm
    (maxDisjointCenterPairs_le_two_of_ne_six isConnected_graphL14 (by decide) (by decide))
    (two_le_gamma_of_pairs 0 4 2 6 (by decide)
      (isCenterPair_of_triples _ hsub (by decide) (by decide))
      (isCenterPair_of_triples _ hsub (by decide) (by decide)))

private lemma isIso_of_list [DecidableEq V] {n : ℕ}
    {U : UniformHypergraph 3 V} (H : UniformHypergraph 3 (Fin n))
    (L : List V) (hlen : L.length = n) (hnd : L.Nodup) (hmem : ∀ v : V, v ∈ L)
    (hcard : #U.edges ≤ #H.edges)
    (hedges : ∀ e ∈ H.edges, e.image (fun i : Fin n ↦ L[i.1]'(hlen ▸ i.2)) ∈ U.edges) :
    U.IsIso H := by
  let f : Fin n → V := fun i ↦ L[i.1]'(hlen ▸ i.2)
  have hinj : Function.Injective f := fun_inj_of_nodup hlen hnd
  have hsurj : Function.Surjective f := fun v ↦ by
    obtain ⟨k, hk, hkv⟩ := List.mem_iff_getElem.mp (hmem v); exact ⟨⟨k, hlen ▸ hk⟩, hkv⟩
  let φ : Fin n ≃ V := Equiv.ofBijective f ⟨hinj, hsurj⟩
  let mapEmb := (Finset.mapEmbedding φ.toEmbedding).toEmbedding
  have heq_edges : H.edges.map mapEmb = U.edges := eq_of_subset_of_card_le
    (fun e' he' ↦ by
      rcases mem_map.mp he' with ⟨e, he, rfl⟩; change e.map φ.toEmbedding ∈ U.edges
      rw [show φ.toEmbedding = ⟨f, hinj⟩ from rfl, map_eq_image]; exact hedges e he)
    (by rw [card_map]; exact hcard)
  refine (isIso_iff.mpr ⟨⟨φ, fun e _ ↦ ?_⟩⟩).symm; rw [← heq_edges]
  exact ⟨fun he ↦ mem_map_of_mem mapEmb he,
    fun he ↦ by rcases mem_map.mp he with ⟨e₀, he₀, heq⟩; exact mapEmb.injective heq ▸ he₀⟩

private lemma normalize_bipartite_four [DecidableEq V] {R : V → V → Prop} {a₀ a₁ b₀ b₁ : V}
    (ha : a₀ ≠ a₁) (hb : b₀ ≠ b₁) (hr₀ : R a₀ b₀ ∨ R a₀ b₁) (hr₁ : R a₁ b₀ ∨ R a₁ b₁)
    (hc₀ : R a₀ b₀ ∨ R a₁ b₀) (hc₁ : R a₀ b₁ ∨ R a₁ b₁) :
    ∃ x₀ x₁ y₀ y₁ : V, x₀ ≠ x₁ ∧ y₀ ≠ y₁ ∧
      ({x₀, x₁} : Finset V) = {a₀, a₁} ∧ ({y₀, y₁} : Finset V) = {b₀, b₁} ∧
      ((R x₀ y₀ ∧ R x₁ y₁ ∧ ¬ R x₀ y₁ ∧ ¬ R x₁ y₀) ∨
       (R x₀ y₀ ∧ R x₀ y₁ ∧ R x₁ y₁ ∧ ¬ R x₁ y₀) ∨
       (R x₀ y₀ ∧ R x₀ y₁ ∧ R x₁ y₁ ∧ R x₁ y₀)) := by
  classical
  have hswap : ∀ u v : V, ({v, u} : Finset V) = {u, v} := fun u v ↦ by ext z; simp [or_comm]
  have aux : ∀ (u₀ u₁ v₀ v₁ : V), u₀ ≠ u₁ → v₀ ≠ v₁ →
      ({u₀, u₁} : Finset V) = {a₀, a₁} → ({v₀, v₁} : Finset V) = {b₀, b₁} →
      R u₀ v₀ → (R u₁ v₀ ∨ R u₁ v₁) → (R u₀ v₁ ∨ R u₁ v₁) →
      ∃ x₀ x₁ y₀ y₁ : V, x₀ ≠ x₁ ∧ y₀ ≠ y₁ ∧
        ({x₀, x₁} : Finset V) = {a₀, a₁} ∧ ({y₀, y₁} : Finset V) = {b₀, b₁} ∧
        ((R x₀ y₀ ∧ R x₁ y₁ ∧ ¬ R x₀ y₁ ∧ ¬ R x₁ y₀) ∨
         (R x₀ y₀ ∧ R x₀ y₁ ∧ R x₁ y₁ ∧ ¬ R x₁ y₀) ∨
         (R x₀ y₀ ∧ R x₀ y₁ ∧ R x₁ y₁ ∧ R x₁ y₀)) := by
    intro u₀ u₁ v₀ v₁ hu hv hpU hpV h00 hu1 hv1
    by_cases h11 : R u₁ v₁
    · by_cases h01 : R u₀ v₁ <;> by_cases h10 : R u₁ v₀
      · exact ⟨u₀, u₁, v₀, v₁, hu, hv, hpU, hpV, Or.inr (Or.inr ⟨h00, h01, h11, h10⟩)⟩
      · exact ⟨u₀, u₁, v₀, v₁, hu, hv, hpU, hpV, Or.inr (Or.inl ⟨h00, h01, h11, h10⟩)⟩
      · exact ⟨u₁, u₀, v₁, v₀, hu.symm, hv.symm, (hswap _ _).trans hpU,
          (hswap _ _).trans hpV, Or.inr (Or.inl ⟨h11, h10, h00, h01⟩)⟩
      · exact ⟨u₀, u₁, v₀, v₁, hu, hv, hpU, hpV, Or.inl ⟨h00, h11, h01, h10⟩⟩
    · exact ⟨u₀, u₁, v₁, v₀, hu, hv.symm, hpU, (hswap _ _).trans hpV,
        Or.inr (Or.inl ⟨hv1.resolve_right h11, h00, hu1.resolve_right h11, h11⟩)⟩
  exact hr₀.elim (aux a₀ a₁ b₀ b₁ ha hb rfl rfl · hr₁ hc₁)
    (aux a₀ a₁ b₁ b₀ ha hb.symm rfl (hswap _ _) · hr₁.symm hc₀)

/-- Cyclic permutation `{b, c, a} = {a, b, c}` for `3`-element `Finset`s. -/
lemma triple_perm_120 [DecidableEq V] (a b c : V) : ({b, c, a} : Finset V) = {a, b, c} := by
  ext z; simp only [mem_insert, mem_singleton]; tauto

/-- Transposition `{a, c, b} = {a, b, c}` for `3`-element `Finset`s. -/
lemma triple_perm_021 [DecidableEq V] (a b c : V) : ({a, c, b} : Finset V) = {a, b, c} := by
  ext z; simp only [mem_insert, mem_singleton]; tauto

/-- Reversal `{c, b, a} = {a, b, c}` for `3`-element `Finset`s. -/
lemma triple_perm_210 [DecidableEq V] (a b c : V) : ({c, b, a} : Finset V) = {a, b, c} := by
  ext z; simp only [mem_insert, mem_singleton]; tauto

/-- Cyclic permutation `{c, a, b} = {a, b, c}` for `3`-element `Finset`s. -/
lemma triple_perm_201 [DecidableEq V] (a b c : V) : ({c, a, b} : Finset V) = {a, b, c} := by
  ext z; simp only [mem_insert, mem_singleton]; tauto

private lemma triple_perm_102 [DecidableEq V] (a b c : V) : ({b, a, c} : Finset V) = {a, b, c} := by
  ext z; simp only [mem_insert, mem_singleton]; tauto
private lemma card_pair_le_two {α : Type*} [DecidableEq α] (a b : α) :
    #({a, b} : Finset α) ≤ 2 := (card_insert_le a {b}).trans (by simp)

/-- Exhaustive isomorphism classification of connected linear `3`-uniform hypergraphs satisfying
`2 ≤ maxDisjointCenterPairs U`: `U` is isomorphic to `C_3`, `L_{16}`, `P_2`, `P_3`, `L_{14}`, or
`C_4`. -/
theorem two_le_maxDisjointCenterPairs_classify [Fintype V] [DecidableEq V]
    {U : UniformHypergraph 3 V} (hlin : U.IsLinear) (hconn : U.toHypergraph.IsConnected)
    (h2 : 2 ≤ maxDisjointCenterPairs U) :
    U.IsIso (looseCycle 3 3) ∨ U.IsIso graphL16 ∨
      U.IsIso (loosePath 3 2) ∨ U.IsIso (loosePath 3 3) ∨
      U.IsIso graphL14 ∨ U.IsIso (looseCycle 3 4) := by
  obtain ⟨M, hsub, hdisj, hcard⟩ := exists_eq_maxDisjointCenterPairs U
  obtain ⟨P₁, hP₁M, P₂, hP₂M, hP₁₂_ne⟩ := one_lt_card.mp (by omega : 1 < #M)
  have hP₁ : IsCenterPair U P₁ := hsub P₁ hP₁M; have hP₂ : IsCenterPair U P₂ := hsub P₂ hP₂M
  have hdisj₁₂ : Disjoint P₁ P₂ := hdisj hP₁M hP₂M hP₁₂_ne
  obtain ⟨a₀, a₁, ha, hP₁_eq⟩ := card_eq_two.mp ((isCenterPair_def U P₁).mp hP₁).1
  obtain ⟨b₀, b₁, hb, hP₂_eq⟩ := card_eq_two.mp ((isCenterPair_def U P₂).mp hP₂).1
  let Rset : Finset V := univ \ (P₁ ∪ P₂)
  have hedge_decomp : ∀ e ∈ U.edges, ∃ x ∈ P₁, ∃ y ∈ P₂, ∃ r ∈ Rset, e = {x, y, r} := fun e he ↦ by
    obtain ⟨x, hx_eq⟩ := card_eq_one.mp (card_inter_eq_one_of_isCenterPair hP₁ he)
    obtain ⟨y, hy_eq⟩ := card_eq_one.mp (card_inter_eq_one_of_isCenterPair hP₂ he)
    have hx : x ∈ e ∩ P₁ := hx_eq ▸ mem_singleton_self x
    have hy : y ∈ e ∩ P₂ := hy_eq ▸ mem_singleton_self y
    have hxy : x ≠ y := disjoint_iff_ne.mp hdisj₁₂ x (mem_inter.mp hx).2 y (mem_inter.mp hy).2
    obtain ⟨r, hrx, hry, he_eq⟩ := exists_third_of_two_mem_edge he hxy
      (mem_inter.mp hx).1 (mem_inter.mp hy).1
    exact ⟨x, (mem_inter.mp hx).2, y, (mem_inter.mp hy).2, r, mem_sdiff.mpr ⟨mem_univ r,
      fun h ↦ (mem_union.mp h).elim
        (fun hr₁ ↦ hrx (mem_singleton.mp (hx_eq ▸ mem_inter.mpr ⟨by rw [he_eq]; simp, hr₁⟩)))
        (fun hr₂ ↦ hry (mem_singleton.mp (hy_eq ▸ mem_inter.mpr ⟨by rw [he_eq]; simp, hr₂⟩)))⟩,
      he_eq.trans (triple_perm_021 x y r)⟩
  have hcov_all : ∀ v : V, ∃ e ∈ U.edges, v ∈ e := fun v ↦
    if hv : v = a₀ then hv ▸ exists_mem_edges_of_ne_of_isConnected hconn ha.symm
    else exists_mem_edges_of_ne_of_isConnected hconn (Ne.symm hv)
  let rel : V → V → Prop := fun x y ↦ ∃ e ∈ U.edges, x ∈ e ∧ y ∈ e
  have hrow : ∀ x ∈ P₁, rel x b₀ ∨ rel x b₁ := fun x hx ↦ by
    obtain ⟨e, he, hxe⟩ := hcov_all x
    obtain ⟨x', hx'P, y', hy'P, _, _, he_eq⟩ := hedge_decomp e he
    have hxx' : x = x' := card_le_one.mp (card_inter_eq_one_of_isCenterPair hP₁ he).le
      x (mem_inter.mpr ⟨hxe, hx⟩) x' (mem_inter.mpr ⟨by rw [he_eq]; simp, hx'P⟩)
    subst hxx'; rw [hP₂_eq, mem_insert, mem_singleton] at hy'P
    rcases hy'P with rfl | rfl <;>
      [exact Or.inl ⟨e, he, hxe, by rw [he_eq]; simp⟩;
       exact Or.inr ⟨e, he, hxe, by rw [he_eq]; simp⟩]
  have hcol : ∀ y ∈ P₂, rel a₀ y ∨ rel a₁ y := fun y hy ↦ by
    obtain ⟨e, he, hye⟩ := hcov_all y
    obtain ⟨x', hx'P, y', hy'P, _, _, he_eq⟩ := hedge_decomp e he
    have hyy' : y = y' := card_le_one.mp (card_inter_eq_one_of_isCenterPair hP₂ he).le
      y (mem_inter.mpr ⟨hye, hy⟩) y' (mem_inter.mpr ⟨by rw [he_eq]; simp, hy'P⟩)
    subst hyy'; rw [hP₁_eq, mem_insert, mem_singleton] at hx'P
    rcases hx'P with rfl | rfl <;>
      [exact Or.inl ⟨e, he, by rw [he_eq]; simp, hye⟩;
       exact Or.inr ⟨e, he, by rw [he_eq]; simp, hye⟩]
  obtain ⟨x₀, x₁, y₀, y₁, hx, hy, hxP, hyP, hpat⟩ := normalize_bipartite_four ha hb
    (hrow a₀ (by rw [hP₁_eq]; simp)) (hrow a₁ (by rw [hP₁_eq]; simp))
    (hcol b₀ (by rw [hP₂_eq]; simp)) (hcol b₁ (by rw [hP₂_eq]; simp))
  have hP₁' : P₁ = {x₀, x₁} := hP₁_eq.trans hxP.symm
  have hP₂' : P₂ = {y₀, y₁} := hP₂_eq.trans hyP.symm
  have hxy_ne : ∀ u ∈ P₁, ∀ v ∈ P₂, u ≠ v := fun u hu v hv ↦ disjoint_iff_ne.mp hdisj₁₂ u hu v hv
  have hxr_ne : ∀ u ∈ P₁, ∀ r ∈ Rset, u ≠ r := fun u hu r hr h ↦
    (mem_sdiff.mp hr).2 (mem_union_left _ (h ▸ hu))
  have hyr_ne : ∀ v ∈ P₂, ∀ r ∈ Rset, v ≠ r := fun v hv r hr h ↦
    (mem_sdiff.mp hr).2 (mem_union_right _ (h ▸ hv))
  have hx₀P : x₀ ∈ P₁ := by rw [hP₁']; simp
  have hx₁P : x₁ ∈ P₁ := by rw [hP₁']; simp
  have hy₀P : y₀ ∈ P₂ := by rw [hP₂']; simp
  have hy₁P : y₁ ∈ P₂ := by rw [hP₂']; simp
  have hnd_base : ∀ (LR : List V), LR.Nodup → (∀ r ∈ LR, r ∈ Rset) →
      ([x₀, x₁, y₀, y₁] ++ LR).Nodup := fun LR hLR hmemR ↦ by
    refine List.nodup_append.mpr ⟨?_, hLR, fun u hu r hr hur ↦ ?_⟩
    · simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨⟨hx, hxy_ne _ hx₀P _ hy₀P, hxy_ne _ hx₀P _ hy₁P⟩,
        ⟨hxy_ne _ hx₁P _ hy₀P, hxy_ne _ hx₁P _ hy₁P⟩, hy⟩
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl <;>
        first | exact hxr_ne _ hx₀P _ (hmemR r hr) hur | exact hxr_ne _ hx₁P _ (hmemR r hr) hur |
          exact hyr_ne _ hy₀P _ (hmemR r hr) hur | exact hyr_ne _ hy₁P _ (hmemR r hr) hur
  have get_r : ∀ {u v : V}, u ∈ P₁ → v ∈ P₂ → rel u v →
      ∃ r ∈ Rset, ({u, v, r} : Finset V) ∈ U.edges ∧
        ∀ e ∈ U.edges, u ∈ e → v ∈ e → e = {u, v, r} := by
    intro u v hu hv ⟨e, he, hue, hve⟩
    obtain ⟨x', hx'P, y', hy'P, r, hrR, he_eq⟩ := hedge_decomp e he
    have hux' : u = x' := card_le_one.mp (card_inter_eq_one_of_isCenterPair hP₁ he).le
      u (mem_inter.mpr ⟨hue, hu⟩) x' (mem_inter.mpr ⟨by rw [he_eq]; simp, hx'P⟩)
    have hvy' : v = y' := card_le_one.mp (card_inter_eq_one_of_isCenterPair hP₂ he).le
      v (mem_inter.mpr ⟨hve, hv⟩) y' (mem_inter.mpr ⟨by rw [he_eq]; simp, hy'P⟩)
    subst hux' hvy'
    exact ⟨r, hrR, he_eq ▸ he, fun f hf huf hvf ↦ he_eq ▸
      hlin.eq_of_pair_subset hf he (hxy_ne u hu v hv) huf hvf hue hve⟩
  have hr_ne : ∀ {z u w r s : V}, u ≠ w → r ∈ Rset → z ∈ P₁ ∪ P₂ → w ∈ P₁ ∪ P₂ →
      z ≠ w → ({z, u, r} : Finset V) ∈ U.edges → ({z, w, s} : Finset V) ∈ U.edges → r ≠ s := by
    intro z u w r s huw hr hz hw hzw he₁ he₂ hrs; subst hrs
    have hzr : z ≠ r := fun h ↦ (mem_sdiff.mp hr).2 (h ▸ hz)
    have hwr : w ≠ r := fun h ↦ (mem_sdiff.mp hr).2 (h ▸ hw)
    have heq := hlin.eq_of_pair_subset he₁ he₂ hzr (by simp) (by simp) (by simp) (by simp)
    have hw_in : w ∈ ({z, u, r} : Finset V) := heq ▸ (by simp : w ∈ {z, w, r})
    simp only [mem_insert, mem_singleton] at hw_in
    rcases hw_in with h | h | h <;> [exact hzw h.symm; exact huw h.symm; exact hwr h]
  have mk_iso : ∀ {n : ℕ} (H : UniformHypergraph 3 (Fin n)) (L LR : List V)
      (E₀ : Finset (Finset V)), (hlen : L.length = n) → LR.Nodup → (∀ r ∈ LR, r ∈ Rset) →
      (∀ z, L.count z = ([x₀, x₁, y₀, y₁] ++ LR).count z) → U.edges ⊆ E₀ →
      (∀ e ∈ E₀, ∀ v ∈ e, v ∈ L) → #E₀ ≤ #H.edges →
      (∀ e ∈ H.edges, e.image (fun i : Fin n ↦ L[i.1]'(hlen ▸ i.2)) ∈ U.edges) → U.IsIso H :=
    fun H L LR _ hlen hLR hmR hcnt hE_sub hcovE hcard hedges ↦
      isIso_of_list H L hlen ((List.perm_iff_count.mpr hcnt).nodup_iff.mpr (hnd_base LR hLR hmR))
        (fun v ↦ by obtain ⟨e, he, hv⟩ := hcov_all v; exact hcovE e (hE_sub he) v hv)
        ((card_le_card hE_sub).trans hcard) hedges
  rcases hpat with ⟨h00, h11, hn01, hn10⟩ | ⟨h00, h01, h11, hn10⟩ | ⟨h00, h01, h11, h10⟩
  · obtain ⟨r₁, hr₁R, he₁, huniq₁⟩ := get_r hx₀P hy₀P h00
    obtain ⟨r₂, hr₂R, he₂, huniq₂⟩ := get_r hx₁P hy₁P h11
    have hE_sub : U.edges ⊆ {{x₀, y₀, r₁}, {x₁, y₁, r₂}} := fun e he ↦ by
      obtain ⟨x', hx'P, y', hy'P, _, _, he_eq⟩ := hedge_decomp e he
      rw [hP₁', mem_insert, mem_singleton] at hx'P; rw [hP₂', mem_insert, mem_singleton] at hy'P
      rcases hx'P with rfl | rfl <;> rcases hy'P with rfl | rfl
      · simp [huniq₁ e he (by rw [he_eq]; simp) (by rw [he_eq]; simp)]
      · exact absurd ⟨e, he, by rw [he_eq]; simp, by rw [he_eq]; simp⟩ hn01
      · exact absurd ⟨e, he, by rw [he_eq]; simp, by rw [he_eq]; simp⟩ hn10
      · simp [huniq₂ e he (by rw [he_eq]; simp) (by rw [he_eq]; simp)]
    have hr₁₂ : r₁ = r₂ := by_contra fun hne_r ↦ by
      obtain ⟨p, q, hp_in, hq_not, ⟨s, hs, hps, hqs⟩⟩ := exists_adj_boundary
        (hconn.2 (by simp : x₀ ∈ _) (by simp : x₁ ∈ _)).2.2
        (by simp : x₀ ∈ ({x₀, y₀, r₁} : Finset V))
        (by simp [hx.symm, hxy_ne x₁ hx₁P y₀ hy₀P, hxr_ne x₁ hx₁P r₁ hr₁R])
      rw [toHypergraph_edgeSet] at hs; rcases hs with ⟨e, he, rfl⟩
      rcases mem_insert.mp (hE_sub he) with rfl | he2
      · exact hq_not hqs
      · rw [mem_singleton.mp he2] at hps
        simp only [Finset.mem_coe, mem_insert, mem_singleton] at hp_in hps
        rcases hp_in with hp' | hp' | hp' <;> rw [hp'] at hps <;> rcases hps with h | h | h
        all_goals first
          | exact hx h | exact hxy_ne x₀ hx₀P y₁ hy₁P h | exact hxr_ne x₀ hx₀P r₂ hr₂R h
          | exact hxy_ne x₁ hx₁P y₀ hy₀P h.symm | exact hy h | exact hyr_ne y₀ hy₀P r₂ hr₂R h
          | exact hxr_ne x₁ hx₁P r₁ hr₁R h.symm | exact hyr_ne y₁ hy₁P r₁ hr₁R h.symm
          | exact hne_r h
    subst hr₁₂
    refine Or.inr (Or.inr (Or.inl (mk_iso (loosePath 3 2) [x₀, y₀, r₁, x₁, y₁] [r₁] _ rfl
      (by simp) (by simp [hr₁R]) (fun z ↦ by
        simp only [List.cons_append, List.nil_append, List.count_cons, List.count_nil]; omega)
      hE_sub (by simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]; simp)
      (by rw [card_edges_loosePath (by decide) 2]; exact card_pair_le_two _ _) fun e he ↦ ?_)))
    rw [edges_loosePath_two] at he; simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl <;>
      [simpa [image_insert] using he₁; simpa [image_insert, triple_perm_201] using he₂]
  · obtain ⟨r₁, hr₁R, he₁, huniq₁⟩ := get_r hx₀P hy₀P h00
    obtain ⟨r₂, hr₂R, he₂, huniq₂⟩ := get_r hx₀P hy₁P h01
    obtain ⟨r₃, hr₃R, he₃, huniq₃⟩ := get_r hx₁P hy₁P h11
    have hr₁₂ : r₁ ≠ r₂ := hr_ne hy hr₁R (mem_union_left _ hx₀P) (mem_union_right _ hy₁P)
      (hxy_ne _ hx₀P _ hy₁P) he₁ he₂
    have hr₂₃ : r₂ ≠ r₃ := hr_ne hx hr₂R (mem_union_right _ hy₁P) (mem_union_left _ hx₁P)
      (hxy_ne _ hx₁P _ hy₁P).symm (triple_perm_102 x₀ y₁ r₂ ▸ he₂) (triple_perm_102 x₁ y₁ r₃ ▸ he₃)
    have hE_sub : U.edges ⊆ {{x₀, y₀, r₁}, {x₀, y₁, r₂}, {x₁, y₁, r₃}} := fun e he ↦ by
      obtain ⟨x', hx'P, y', hy'P, _, _, he_eq⟩ := hedge_decomp e he
      rw [hP₁', mem_insert, mem_singleton] at hx'P; rw [hP₂', mem_insert, mem_singleton] at hy'P
      rcases hx'P with rfl | rfl <;> rcases hy'P with rfl | rfl
      · simp [huniq₁ e he (by rw [he_eq]; simp) (by rw [he_eq]; simp)]
      · simp [huniq₂ e he (by rw [he_eq]; simp) (by rw [he_eq]; simp)]
      · exact absurd ⟨e, he, by rw [he_eq]; simp, by rw [he_eq]; simp⟩ hn10
      · simp [huniq₃ e he (by rw [he_eq]; simp) (by rw [he_eq]; simp)]
    have hcard3 : #({{x₀, y₀, r₁}, {x₀, y₁, r₂}, {x₁, y₁, r₃}} : Finset (Finset V)) ≤ 3 :=
      (card_insert_le _ _).trans (Nat.succ_le_succ (card_pair_le_two _ _))
    by_cases hr₁₃ : r₁ = r₃
    · subst hr₁₃
      refine Or.inl (mk_iso (looseCycle 3 3) [x₀, y₀, r₁, x₁, y₁, r₂] [r₁, r₂] _ rfl
        (by simp [hr₁₂]) (by simp [hr₁R, hr₂R]) (fun z ↦ by
          simp only [List.cons_append, List.nil_append, List.count_cons, List.count_nil]; omega)
        hE_sub (by simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]; simp)
        (by rwa [card_edges_looseCycle (by decide) (by decide)]) fun e he ↦ ?_)
      rw [edges_looseCycle_three] at he; simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl | rfl <;>
        [simpa [image_insert] using he₁; simpa [image_insert, triple_perm_201] using he₃;
         simpa [image_insert, triple_perm_120] using he₂]
    · refine Or.inr (Or.inr (Or.inr (Or.inl (mk_iso (loosePath 3 3) [y₀, r₁, x₀, r₂, y₁, r₃, x₁]
        [r₁, r₂, r₃] _ rfl (by simp [hr₁₂, hr₁₃, hr₂₃]) (by simp [hr₁R, hr₂R, hr₃R]) (fun z ↦ by
          simp only [List.cons_append, List.nil_append, List.count_cons, List.count_nil]; omega)
        hE_sub (by simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]; simp)
        (by rwa [card_edges_loosePath (by decide) 3]) fun e he ↦ ?_))))
      rw [edges_loosePath_three] at he; simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl | rfl <;>
        [simpa [image_insert, triple_perm_120] using he₁;
         simpa [image_insert, triple_perm_021] using he₂;
         simpa [image_insert, triple_perm_120] using he₃]
  · obtain ⟨r₁, hr₁R, he₁, huniq₁⟩ := get_r hx₀P hy₀P h00
    obtain ⟨r₂, hr₂R, he₂, huniq₂⟩ := get_r hx₀P hy₁P h01
    obtain ⟨r₃, hr₃R, he₃, huniq₃⟩ := get_r hx₁P hy₁P h11
    obtain ⟨r₄, hr₄R, he₄, huniq₄⟩ := get_r hx₁P hy₀P h10
    have hr₁₂ : r₁ ≠ r₂ := hr_ne hy hr₁R (mem_union_left _ hx₀P) (mem_union_right _ hy₁P)
      (hxy_ne _ hx₀P _ hy₁P) he₁ he₂
    have hr₂₃ : r₂ ≠ r₃ := hr_ne hx hr₂R (mem_union_right _ hy₁P) (mem_union_left _ hx₁P)
      (hxy_ne _ hx₁P _ hy₁P).symm (triple_perm_102 x₀ y₁ r₂ ▸ he₂) (triple_perm_102 x₁ y₁ r₃ ▸ he₃)
    have hr₃₄ : r₃ ≠ r₄ := hr_ne hy.symm hr₃R (mem_union_left _ hx₁P) (mem_union_right _ hy₀P)
      (hxy_ne _ hx₁P _ hy₀P) he₃ he₄
    have hr₄₁ : r₄ ≠ r₁ := hr_ne hx.symm hr₄R (mem_union_right _ hy₀P) (mem_union_left _ hx₀P)
      (hxy_ne _ hx₀P _ hy₀P).symm (triple_perm_102 x₁ y₀ r₄ ▸ he₄) (triple_perm_102 x₀ y₀ r₁ ▸ he₁)
    have hE_sub : U.edges ⊆ {{x₀, y₀, r₁}, {x₀, y₁, r₂}, {x₁, y₁, r₃}, {x₁, y₀, r₄}} :=
      fun e he ↦ by
        obtain ⟨x', hx'P, y', hy'P, _, _, he_eq⟩ := hedge_decomp e he
        rw [hP₁', mem_insert, mem_singleton] at hx'P; rw [hP₂', mem_insert, mem_singleton] at hy'P
        rcases hx'P with rfl | rfl <;> rcases hy'P with rfl | rfl
        · simp [huniq₁ e he (by rw [he_eq]; simp) (by rw [he_eq]; simp)]
        · simp [huniq₂ e he (by rw [he_eq]; simp) (by rw [he_eq]; simp)]
        · simp [huniq₄ e he (by rw [he_eq]; simp) (by rw [he_eq]; simp)]
        · simp [huniq₃ e he (by rw [he_eq]; simp) (by rw [he_eq]; simp)]
    have hcard4 :
        #({{x₀, y₀, r₁}, {x₀, y₁, r₂}, {x₁, y₁, r₃}, {x₁, y₀, r₄}} : Finset (Finset V)) ≤ 4 :=
      (card_insert_le _ _).trans (Nat.succ_le_succ
        ((card_insert_le _ _).trans (Nat.succ_le_succ (card_pair_le_two _ _))))
    by_cases h13 : r₁ = r₃ <;> by_cases h24 : r₂ = r₄
    · subst h13 h24
      refine Or.inr (Or.inl (mk_iso graphL16 [x₀, y₀, r₁, y₁, r₂, x₁] [r₁, r₂] _ rfl
        (by simp [hr₁₂]) (by simp [hr₁R, hr₂R]) (fun z ↦ by
          simp only [List.cons_append, List.nil_append, List.count_cons, List.count_nil]; omega)
        hE_sub (by simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]; simp)
        (by rw [card_edges_graphL16]; exact hcard4) fun e he ↦ ?_))
      rw [edges_graphL16] at he; simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl <;>
        [simpa [image_insert] using he₁; simpa [image_insert] using he₂;
         simpa [image_insert, triple_perm_210] using he₃;
         simpa [image_insert, triple_perm_120] using he₄]
    · subst h13
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (mk_iso graphL14 [x₀, r₂, y₁, r₁, x₁, r₄, y₀]
        [r₁, r₂, r₄] _ rfl (by simp [hr₁₂, hr₄₁.symm, h24]) (by simp [hr₁R, hr₂R, hr₄R])
        (fun z ↦ by
          simp only [List.cons_append, List.nil_append, List.count_cons, List.count_nil]; omega)
        hE_sub (by simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]; simp)
        (by rw [card_edges_graphL14]; exact hcard4) fun e he ↦ ?_)))))
      rw [edges_graphL14] at he; simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl <;>
        [simpa [image_insert, triple_perm_021] using he₂;
         simpa [image_insert, triple_perm_120] using he₃;
         simpa [image_insert, triple_perm_021] using he₄;
         simpa [image_insert, triple_perm_021] using he₁]
    · subst h24
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (mk_iso graphL14 [x₀, r₁, y₀, r₂, x₁, r₃, y₁]
        [r₁, r₂, r₃] _ rfl (by simp [hr₁₂, h13, hr₂₃]) (by simp [hr₁R, hr₂R, hr₃R]) (fun z ↦ by
          simp only [List.cons_append, List.nil_append, List.count_cons, List.count_nil]; omega)
        hE_sub (by simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]; simp)
        (by rw [card_edges_graphL14]; exact hcard4) fun e he ↦ ?_)))))
      rw [edges_graphL14] at he; simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl <;>
        [simpa [image_insert, triple_perm_021] using he₁;
         simpa [image_insert, triple_perm_120] using he₄;
         simpa [image_insert, triple_perm_021] using he₃;
         simpa [image_insert, triple_perm_021] using he₂]
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (mk_iso (looseCycle 3 4)
        [x₀, r₁, y₀, r₄, x₁, r₃, y₁, r₂] [r₁, r₂, r₃, r₄] _ rfl
        (by simp [hr₁₂, h13, hr₄₁.symm, hr₂₃, h24, hr₃₄]) (by simp [hr₁R, hr₂R, hr₃R, hr₄R])
        (fun z ↦ by
          simp only [List.cons_append, List.nil_append, List.count_cons, List.count_nil]; omega)
        hE_sub (by simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]; simp)
        (by rwa [card_edges_looseCycle (by decide) (by decide)])
        fun e he ↦ ?_)))))
      rw [edges_looseCycle_four] at he; simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl <;>
        [simpa [image_insert, triple_perm_021] using he₁;
         simpa [image_insert, triple_perm_120] using he₄;
         simpa [image_insert, triple_perm_021] using he₃;
         simpa [image_insert, triple_perm_120] using he₂]

/-- A connected linear `3`-uniform hypergraph on a finite vertex type satisfies
`maxDisjointCenterPairs U = 3` iff it is isomorphic to `C_3` (`looseCycle 3 3`) or `L_{16}`
(`graphL16`). -/
theorem maxDisjointCenterPairs_eq_three_iff [Fintype V] [DecidableEq V]
    {U : UniformHypergraph 3 V} (hlin : U.IsLinear) (hconn : U.toHypergraph.IsConnected) :
    maxDisjointCenterPairs U = 3 ↔ U.IsIso (looseCycle 3 3) ∨ U.IsIso graphL16 := by
  refine ⟨fun h3 ↦ ?_, fun h ↦ by
    rcases h with h | h <;> rw [IsIso.maxDisjointCenterPairs_eq h]
    exacts [maxDisjointCenterPairs_looseCycle_three, maxDisjointCenterPairs_graphL16]⟩
  rcases two_le_maxDisjointCenterPairs_classify hlin hconn (by omega) with h | h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr h
  all_goals
    exfalso; have := IsIso.maxDisjointCenterPairs_eq h; rw [h3] at this
    simp only [maxDisjointCenterPairs_loosePath_two, maxDisjointCenterPairs_loosePath_three,
      maxDisjointCenterPairs_graphL14, maxDisjointCenterPairs_looseCycle_four] at this
    omega

/-- A connected linear `3`-uniform hypergraph on a finite vertex type satisfies
`maxDisjointCenterPairs U = 2` iff it is isomorphic to `P_2`, `P_3`, `L_{14}`, or `C_4`. -/
theorem maxDisjointCenterPairs_eq_two_iff [Fintype V] [DecidableEq V]
    {U : UniformHypergraph 3 V} (hlin : U.IsLinear) (hconn : U.toHypergraph.IsConnected) :
    maxDisjointCenterPairs U = 2 ↔ U.IsIso (loosePath 3 2) ∨ U.IsIso (loosePath 3 3) ∨
      U.IsIso graphL14 ∨ U.IsIso (looseCycle 3 4) := by
  refine ⟨fun h2 ↦ ?_, fun h ↦ ?_⟩
  · rcases two_le_maxDisjointCenterPairs_classify hlin hconn (by omega) with h | h | h | h | h | h
    · exfalso; have := IsIso.maxDisjointCenterPairs_eq h
      rw [h2, maxDisjointCenterPairs_looseCycle_three] at this; omega
    · exfalso; have := IsIso.maxDisjointCenterPairs_eq h
      rw [h2, maxDisjointCenterPairs_graphL16] at this; omega
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  · rcases h with h | h | h | h <;> rw [IsIso.maxDisjointCenterPairs_eq h]
    exacts [maxDisjointCenterPairs_loosePath_two, maxDisjointCenterPairs_loosePath_three,
      maxDisjointCenterPairs_graphL14, maxDisjointCenterPairs_looseCycle_four]

private lemma not_isIso_of_card_or_edges {U₀ : Type*} [Fintype U₀] [Fintype V]
    {F : UniformHypergraph 3 U₀} {H : UniformHypergraph 3 V}
    (h : Fintype.card U₀ ≠ Fintype.card V ∨ #F.edges ≠ #H.edges) : ¬ F.IsIso H := fun hiso ↦ by
  rcases isIso_iff.mp hiso with ⟨φ⟩
  exact h.elim (· (Fintype.card_congr φ.toEquiv)) (· φ.card_edges_eq)

/-- Discrepancy witness for `γ = 2`: `P_2`, `P_3`, `L_{14}`, `C_4` are linear, connected, have
`maxDisjointCenterPairs = 2`, and are pairwise non-isomorphic. -/
theorem four_nonIso_connected_gamma_eq_two :
    (loosePath 3 2).IsLinear ∧ (loosePath 3 2).toHypergraph.IsConnected ∧
      maxDisjointCenterPairs (loosePath 3 2) = 2 ∧
    (loosePath 3 3).IsLinear ∧ (loosePath 3 3).toHypergraph.IsConnected ∧
      maxDisjointCenterPairs (loosePath 3 3) = 2 ∧
    graphL14.IsLinear ∧ graphL14.toHypergraph.IsConnected ∧ maxDisjointCenterPairs graphL14 = 2 ∧
    (looseCycle 3 4).IsLinear ∧ (looseCycle 3 4).toHypergraph.IsConnected ∧
      maxDisjointCenterPairs (looseCycle 3 4) = 2 ∧
    ¬ (loosePath 3 2).IsIso (loosePath 3 3) ∧ ¬ (loosePath 3 2).IsIso graphL14 ∧
    ¬ (loosePath 3 2).IsIso (looseCycle 3 4) ∧ ¬ (loosePath 3 3).IsIso graphL14 ∧
    ¬ (loosePath 3 3).IsIso (looseCycle 3 4) ∧
    ¬ graphL14.IsIso (looseCycle 3 4) := by
  let ni {U₀ V₀ : Type} [Fintype U₀] [Fintype V₀]
      {F : UniformHypergraph 3 U₀} {H : UniformHypergraph 3 V₀}
      (h : Fintype.card U₀ ≠ Fintype.card V₀ ∨ #F.edges ≠ #H.edges) : ¬ F.IsIso H :=
    not_isIso_of_card_or_edges h
  exact ⟨isLinear_toHypergraph_iff.mp (isLooseHypertree_loosePath (by decide) 2).isLinear,
    isConnected_loosePath_three 2, maxDisjointCenterPairs_loosePath_two,
    isLinear_toHypergraph_iff.mp (isLooseHypertree_loosePath (by decide) 3).isLinear,
    isConnected_loosePath_three 3, maxDisjointCenterPairs_loosePath_three,
    isLinear_graphL14, isConnected_graphL14, maxDisjointCenterPairs_graphL14,
    isLinear_toHypergraph_iff.mp (looseCycle_isLinear (by decide) (by decide)),
    isConnected_looseCycle (by decide) (by decide),
    maxDisjointCenterPairs_looseCycle_four, ni (Or.inl (by decide)), ni (Or.inl (by decide)),
    ni (Or.inl (by decide)),
    ni (Or.inr (by rw [card_edges_loosePath (by decide) 3, card_edges_graphL14]; decide)),
    ni (Or.inl (by decide)), ni (Or.inl (by decide))⟩

end Proposition34

end Papers.arxiv_2601_19068
