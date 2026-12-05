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

public import Papers.arxiv_2604_04607.Centers

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Bootstrap Percolation of Extension Hypergraphs: Almost-Full Degree and Real Steps

Hypergraph links, one- and two-step almost-full-degree observations (`Observation 3.1`), existence
of real steps (`Observation 3.2`), and reusable finite-graph and disjoint-set helpers.

## Main declarations

* `Papers.arxiv_2604_04607.hyperLink`, `card_hyperLink_eq_codegree`: vertex link of a subset `S`
  and its identification with `UniformHypergraph.codegree`.
* `Papers.arxiv_2604_04607.obs_almostFullDegree_one`,
  `Papers.arxiv_2604_04607.obs_almostFullDegree_two`: one-step and two-step completion of center
  edges with disjoint `(k - 2)`-sets.
* `Papers.arxiv_2604_04607.obs_oneThirdRealStep`: at least one of three consecutive steps up to
  `runningTime` introduces a new center pair into `E(𝒞(H_·))`.

## Source correspondence

- `main.tex` (`arXiv:2604.04607v1`):
  - Section 3, Observation 3.1 (`obs:almostfulldegree`): `obs_almostFullDegree_one`,
    `obs_almostFullDegree_two`.
  - Section 3, Observation 3.2 (`obs:1/3realstep`): `obs_oneThirdRealStep`.

## Formalization Notes

None.
-/

public section

open TauCeti Finset

namespace Papers.arxiv_2604_04607

/-! ### Hypergraph links and codegrees -/

section HyperLink

/-- The link `{x ∈ V \ S : insert x S ∈ H.edges}` of a vertex subset `S` in `H`. -/
noncomputable def hyperLink {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph k V) (S : Finset V) : Finset V :=
  Finset.univ.filter fun x ↦ x ∉ S ∧ insert x S ∈ H.edges

/-- Definitional unfolding of `hyperLink`. -/
lemma hyperLink_def {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph k V) (S : Finset V) :
    hyperLink H S = Finset.univ.filter fun x ↦ x ∉ S ∧ insert x S ∈ H.edges := by rfl

/-- Membership characterization for `hyperLink`. -/
@[simp]
lemma mem_hyperLink_iff {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph k V} {S : Finset V} {x : V} :
    x ∈ hyperLink H S ↔ x ∉ S ∧ insert x S ∈ H.edges := by
  simp [hyperLink_def]

/-- For a `(k - 1)`-element subset `S` (with `1 ≤ k`), the link size `#(hyperLink H S)` equals
the codegree `H.codegree S`. -/
lemma card_hyperLink_eq_codegree {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph k V) {S : Finset V} (hk : 1 ≤ k) (hS : #S = k - 1) :
    #(hyperLink H S) = H.codegree S := by
  rw [UniformHypergraph.codegree_def]
  refine Finset.card_bij (fun x _ ↦ insert x S) ?_ ?_ ?_
  · intro x hx
    rcases mem_hyperLink_iff.mp hx with ⟨_, hx_edge⟩
    exact Finset.mem_filter.mpr ⟨hx_edge, Finset.subset_insert x S⟩
  · intro x hx _ _ hxy
    have hxS : x ∉ S := (mem_hyperLink_iff.mp hx).1
    have hx_in : x ∈ insert _ S := hxy ▸ Finset.mem_insert_self x S
    exact (Finset.mem_insert.mp hx_in).resolve_right hxS
  · intro e he
    rcases Finset.mem_filter.mp he with ⟨heH, hSe⟩
    have hcard_diff : #(e \ S) = 1 := by
      rw [Finset.card_sdiff_of_subset hSe, H.edge_card e heH, hS]
      omega
    obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hcard_diff
    have hx_diff : x ∈ e \ S := hx_eq ▸ Finset.mem_singleton_self x
    have hx_S : x ∉ S := (Finset.mem_sdiff.mp hx_diff).2
    have he_eq : insert x S = e := by
      rw [← Finset.singleton_union, ← hx_eq, Finset.sdiff_union_of_subset hSe]
    refine ⟨x, mem_hyperLink_iff.mpr ⟨hx_S, he_eq ▸ heH⟩, he_eq⟩

end HyperLink

/-! ### Reusable finite-graph, disjoint-set, and marked-copy helpers -/

section Helpers

/-- The number of edges of any finite simple graph on `U` is at most `(Fintype.card U).choose 2`.
-/
lemma card_edgeFinset_le_choose_two {U : Type*} [Fintype U]
    (G : SimpleGraph U) [Fintype G.edgeSet] :
    #G.edgeFinset ≤ (Fintype.card U).choose 2 := by
  classical
  calc #G.edgeFinset
      ≤ #(⊤ : SimpleGraph U).edgeFinset := Finset.card_le_card fun e he ↦ by
        induction e using Sym2.ind with | _ u v
        simpa using (G.mem_edgeFinset.mp he).ne
    _ = (Fintype.card U).choose 2 := SimpleGraph.card_edgeFinset_top_eq_card_choose_two

/-- Select pairwise disjoint finsets `f i` of sizes `sz i` avoiding both `forbid i` and `B`. -/
lemma exists_pairwiseDisjoint_finsets_avoid {V α : Type*} [Fintype V]
    (I : Finset α) (forbid : α → Finset V) (B : Finset V) (sz : α → ℕ)
    (hsz : ∀ i ∈ I, #(forbid i) + #B + ∑ j ∈ I, sz j ≤ Fintype.card V) :
    ∃ f : α → Finset V,
      (∀ i ∈ I, Disjoint (f i) (forbid i) ∧ Disjoint (f i) B ∧ #(f i) = sz i) ∧
        (I : Set α).PairwiseDisjoint f := by
  classical
  induction I using Finset.induction generalizing B with
  | empty => exact ⟨fun _ ↦ ∅, fun _ hi ↦ (Finset.notMem_empty _ hi).elim, by simp⟩
  | insert b s hb ih =>
    have hcard_avail : sz b ≤ #(Finset.univ \ (forbid b ∪ B)) := by
      have hb_bound := hsz b (Finset.mem_insert_self b s)
      rw [Finset.sum_insert hb] at hb_bound
      have hsub : forbid b ∪ B ⊆ Finset.univ := Finset.subset_univ _
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ]
      have hcu : #(forbid b ∪ B) ≤ #(forbid b) + #B := Finset.card_union_le _ _
      omega
    obtain ⟨Sb, hSb_sub, hSb_card⟩ := Finset.exists_subset_card_eq hcard_avail
    have hSb_forbid : Disjoint Sb (forbid b) := by
      rw [Finset.disjoint_left]
      intro v hv hv_f
      exact ((Finset.mem_sdiff.mp (hSb_sub hv)).2) (Finset.mem_union_left B hv_f)
    have hSb_B : Disjoint Sb B := by
      rw [Finset.disjoint_left]
      intro v hv hv_B
      exact ((Finset.mem_sdiff.mp (hSb_sub hv)).2) (Finset.mem_union_right (forbid b) hv_B)
    have hrem : ∀ i ∈ s, #(forbid i) + #(B ∪ Sb) + ∑ j ∈ s, sz j ≤ Fintype.card V :=
      fun i his ↦ by
        have hi := hsz i (Finset.mem_insert_of_mem his)
        rw [Finset.sum_insert hb] at hi
        have hcu : #(B ∪ Sb) ≤ #B + #Sb := Finset.card_union_le _ _
        omega
    obtain ⟨g, hg_mem, hg_disj⟩ := ih (B ∪ Sb) hrem
    refine ⟨fun i ↦ if i = b then Sb else g i, fun i hi ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
    · rcases Finset.mem_insert.mp hi with rfl | his
      · simp [hSb_forbid, hSb_B, hSb_card]
      · have hne : i ≠ b := fun h ↦ hb (h ▸ his)
        simp only [hne, ↓reduceIte]
        have hgi := hg_mem i his
        exact ⟨hgi.1, (Finset.disjoint_union_right.mp hgi.2.1).1, hgi.2.2⟩
    · rw [Function.onFun]
      rcases Finset.mem_insert.mp hx with rfl | hxs <;>
        rcases Finset.mem_insert.mp hy with rfl | hys
      · exact (hxy rfl).elim
      · simp only [show y ≠ x from fun h ↦ hb (h ▸ hys), ↓reduceIte]
        exact (Finset.disjoint_union_right.mp (hg_mem y hys).2.1).2.symm
      · simp only [show x ≠ y from fun h ↦ hb (h ▸ hxs), ↓reduceIte]
        exact (Finset.disjoint_union_right.mp (hg_mem x hxs).2.1).2
      · simp only [show x ≠ b from fun h ↦ hb (h ▸ hxs),
          show y ≠ b from fun h ↦ hb (h ▸ hys), ↓reduceIte]
        exact hg_disj hxs hys hxy

/-- Injectivity of `MarkedCopy.extVertex` in both edge and coordinate arguments. -/
lemma extVertex_pair_inj {U V : Type*} [DecidableEq U] {G : SimpleGraph U}
    [Fintype G.edgeSet] {k : ℕ} {hk : 2 ≤ k} {H : UniformHypergraph k V}
    (F : MarkedCopy G k hk H) {e₁ e₂ : ↥G.edgeFinset} {i₁ i₂ : Fin (k - 2)}
    (h : F.extVertex e₁ i₁ = F.extVertex e₂ i₂) : e₁ = e₂ ∧ i₁ = i₂ := by
  have heq : (e₁, i₁) = (e₂, i₂) := F.extVertex_injective h
  exact Prod.ext_iff.mp heq

/-- Edge image of a copy constructed via `markedCopyOfCenter`. -/
lemma markedCopyOfCenter_edgeImage_eq {U V : Type*} [DecidableEq U] [Fintype U]
    [DecidableEq V] {G : SimpleGraph U} [Fintype G.edgeSet] {k : ℕ} (hk : 2 ≤ k)
    {H : UniformHypergraph k V} (π : U → V) (hπ : Function.Injective π)
    (y : ↥G.edgeFinset → Finset V) (hy_card : ∀ e, #(y e) = k - 2)
    (hy_disj_center : ∀ e, Disjoint (y e) (Finset.univ.image π))
    (hy_disj : (Set.univ : Set ↥G.edgeFinset).PairwiseDisjoint y)
    (hy_edges : ∀ e, e.1.toFinset.image π ∪ y e ∈ H.edges) (e : ↥G.edgeFinset) :
    (markedCopyOfCenter hk π hπ y hy_card hy_disj_center hy_disj hy_edges).edgeImage e =
      e.1.toFinset.image π ∪ y e := by
  let F := markedCopyOfCenter hk π hπ y hy_card hy_disj_center hy_disj hy_edges
  have himg_sub : (Finset.univ : Finset (Fin (k - 2))).image (F.extVertex e) ⊆ y e := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
    exact markedCopyOfCenter_extVertex_mem hk π hπ y hy_card hy_disj_center hy_disj hy_edges e i
  have himg_eq : (Finset.univ : Finset (Fin (k - 2))).image (F.extVertex e) = y e := by
    refine Finset.eq_of_subset_of_card_le himg_sub ?_
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (extVertex_pair_inj F h).2),
      Finset.card_univ, Fintype.card_fin, hy_card e]
  ext v
  rw [MarkedCopy.mem_edgeImage_iff, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rcases z with u | ⟨e', i⟩
    · left
      exact ⟨u, Sym2.mem_toFinset.mpr ((mem_extEdge_left_iff G k).mp hz),
        markedCopyOfCenter_centerVertex hk π hπ y hy_card hy_disj_center hy_disj hy_edges u⟩
    · right
      have hee' : e' = e := (mem_extEdge_right_iff G k).mp hz
      subst hee'
      exact markedCopyOfCenter_extVertex_mem hk π hπ y hy_card hy_disj_center hy_disj hy_edges e' i
  · rintro (⟨u, hu, rfl⟩ | hvy)
    · exact ⟨Sum.inl u, (mem_extEdge_left_iff G k).mpr (Sym2.mem_toFinset.mp hu),
        markedCopyOfCenter_centerVertex hk π hπ y hy_card hy_disj_center hy_disj hy_edges u⟩
    · rw [← himg_eq, Finset.mem_image] at hvy
      rcases hvy with ⟨i, _, rfl⟩
      exact ⟨Sum.inr (e, i), (mem_extEdge_right_iff G k).mpr rfl, rfl⟩

/-- Every graph edge `e : ↥G.edgeFinset` has `e.1.toFinset = {a, b}` for some `a ≠ b`. -/
lemma edge_toFinset_eq_two {U : Type*} [DecidableEq U] {G : SimpleGraph U}
    [Fintype G.edgeSet] (e : ↥G.edgeFinset) :
    ∃ a b : U, a ≠ b ∧ e.1.toFinset = {a, b} := by
  obtain ⟨e', he'⟩ := e
  induction e' using Sym2.ind with | _ a b
  have hne : a ≠ b := G.not_isDiag_of_mem_edgeSet (G.mem_edgeFinset.mp he')
  refine ⟨a, b, hne, ?_⟩
  ext x
  simp [Sym2.mem_toFinset, Finset.mem_insert, Finset.mem_singleton]

/-- Every graph edge `e : ↥G.edgeFinset` has `e.1 = s(a, b)` for some `a ≠ b`. -/
lemma edge_eq_pair {U : Type*} {G : SimpleGraph U}
    [Fintype G.edgeSet] (e : ↥G.edgeFinset) :
    ∃ a b : U, a ≠ b ∧ e.1 = s(a, b) := by
  rcases e with ⟨e', he'⟩
  induction e' using Sym2.ind with | _ a b
  exact ⟨a, b, G.not_isDiag_of_mem_edgeSet (G.mem_edgeFinset.mp he'), rfl⟩

/-- Two edges of `G` with equal `toFinset` are equal. -/
lemma edge_inj_of_toFinset_eq {U : Type*} [DecidableEq U] {G : SimpleGraph U}
    [Fintype G.edgeSet] {e₁ e₂ : ↥G.edgeFinset} (h : e₁.1.toFinset = e₂.1.toFinset) :
    e₁ = e₂ := by
  obtain ⟨a₁, b₁, h₁, he₁⟩ := edge_eq_pair e₁
  obtain ⟨a₂, b₂, h₂, he₂⟩ := edge_eq_pair e₂
  apply Subtype.ext
  rw [he₁, he₂] at h ⊢
  have ha : a₁ ∈ ({a₂, b₂} : Finset U) := by
    have : a₁ ∈ (s(a₁, b₁) : Sym2 U).toFinset := by simp [Sym2.mem_toFinset]
    rw [h] at this
    simpa [Sym2.mem_toFinset] using this
  have hb : b₁ ∈ ({a₂, b₂} : Finset U) := by
    have : b₁ ∈ (s(a₁, b₁) : Sym2 U).toFinset := by simp [Sym2.mem_toFinset]
    rw [h] at this
    simpa [Sym2.mem_toFinset] using this
  rcases Finset.mem_insert.mp ha with rfl | ha' <;>
    rcases Finset.mem_insert.mp hb with hb' | hb'
  · exact (h₁ hb'.symm).elim
  · rw [Finset.mem_singleton.mp hb']
  · rw [Finset.mem_singleton.mp ha', hb']; exact Sym2.eq_swap
  · exact (h₁ ((Finset.mem_singleton.mp ha').trans (Finset.mem_singleton.mp hb').symm)).elim

/-- Given an endpoint `p ∈ e.1` of a graph edge `e`, return the other endpoint `q ≠ p`. -/
lemma exists_other_endpoint {U : Type*} [DecidableEq U] {G : SimpleGraph U}
    [Fintype G.edgeSet] (e : ↥G.edgeFinset) {p : U} (hp : p ∈ e.1) :
    ∃ q : U, q ≠ p ∧ e.1.toFinset = {p, q} := by
  obtain ⟨a, b, hab, he⟩ := edge_toFinset_eq_two e
  have hp_mem : p ∈ ({a, b} : Finset U) := he ▸ Sym2.mem_toFinset.mpr hp
  rcases Finset.mem_insert.mp hp_mem with rfl | hp_b
  · exact ⟨b, hab.symm, he⟩
  · rw [Finset.mem_singleton.mp hp_b]
    exact ⟨a, hab, by rw [he, Finset.pair_comm]⟩

/-- Given distinct `u₀, v₀ ∈ U` and distinct `i, j ∈ Fin n` (`Fintype.card U = n`), there exists
an equivalence `σ : U ≃ Fin n` sending `u₀ ↦ i` and `v₀ ↦ j`. -/
lemma exists_equiv_map_two {U : Type*} [Fintype U] {u₀ v₀ : U} (huv : u₀ ≠ v₀)
    {n : ℕ} (hn : Fintype.card U = n) {i j : Fin n} (hij : i ≠ j) :
    ∃ σ : U ≃ Fin n, σ u₀ = i ∧ σ v₀ = j := by
  classical
  let σ₀ : U ≃ Fin n := Fintype.equivFinOfCardEq hn
  let σ₁ : U ≃ Fin n := σ₀.trans (Equiv.swap (σ₀ u₀) i)
  have h1 : σ₁ u₀ = i := by simp [σ₁]
  have h1ne : σ₁ v₀ ≠ i := fun h ↦ huv (σ₁.injective (h1.trans h.symm))
  let σ : U ≃ Fin n := σ₁.trans (Equiv.swap (σ₁ v₀) j)
  refine ⟨σ, ?_, ?_⟩
  · simp only [σ, Equiv.trans_apply, h1]
    exact Equiv.swap_apply_of_ne_of_ne h1ne.symm hij
  · simp [σ]

end Helpers

/-! ### Observations 3.1 and 3.2 -/

section Observations

/-- **Observation 3.1 (part 1)**: Given a copy `F` of `F^{(k)}(G)` in `H_m`, an edge `e` of `G`,
and a `(k - 2)`-set `w` disjoint from `V(F)`, adding `w` to the center pair of `e` produces a
hyperedge in `H_{m + 1}`. -/
theorem obs_almostFullDegree_one {U V : Type*} [DecidableEq U] [DecidableEq V]
    [Fintype V] {G : SimpleGraph U} [Fintype G.edgeSet] {k m : ℕ} (hk : 2 ≤ k)
    (H : UniformHypergraph k V)
    (F : MarkedCopy G k hk (bootstrapProcess (kExtension G k hk) H m))
    {e : ↥G.edgeFinset} {w : Finset V} (hw_card : #w = k - 2)
    (hw_disj : Disjoint w F.sub.verts) :
    e.1.toFinset.image F.centerVertex ∪ w ∈
      (bootstrapProcess (kExtension G k hk) H (m + 1)).edges := by
  classical
  have hfinU : Finite U := Finite.of_injective (fun u ↦ F.iso (Sum.inl u))
    (fun _ _ h ↦ Sum.inl.inj (F.iso.injective h))
  let _instFintypeU : Fintype U := Fintype.ofFinite U
  let H_m := bootstrapProcess (kExtension G k hk) H m
  let f : Finset V := e.1.toFinset.image F.centerVertex ∪ w
  change f ∈ (bootstrapStep (kExtension G k hk) H_m).edges
  by_cases hfH : f ∈ H_m.edges
  · exact edges_subset_bootstrapStep (kExtension G k hk) H_m hfH
  · have hdisj_ew : Disjoint (e.1.toFinset.image F.centerVertex) w := by
      refine Disjoint.symm (hw_disj.mono_right ?_)
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨u, _, rfl⟩
      exact F.centerVertex_mem_verts u
    have hf_card : #f = k := by
      have he2 : #e.1.toFinset = 2 :=
        Sym2.card_toFinset_of_not_isDiag e.1
          (G.not_isDiag_of_mem_edgeSet (G.mem_edgeFinset.mp e.2))
      rw [show f = e.1.toFinset.image F.centerVertex ∪ w from rfl,
        Finset.card_union_of_disjoint hdisj_ew,
        Finset.card_image_of_injective _ F.centerVertex_injective, he2, hw_card]
      omega
    rw [mem_bootstrapStep_edges_iff_subhypergraph]
    right
    refine ⟨hfH, hf_card, ?_⟩
    let y : ↥G.edgeFinset → Finset V := fun e' ↦
      if e' = e then w else (Finset.univ : Finset (Fin (k - 2))).image (F.extVertex e')
    have hy_card : ∀ e' : ↥G.edgeFinset, #(y e') = k - 2 := fun e' ↦ by
      by_cases he' : e' = e
      · simp [y, he', hw_card]
      · simp only [y, he', ↓reduceIte]
        rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (extVertex_pair_inj F h).2),
          Finset.card_univ, Fintype.card_fin]
    have hy_disj_center : ∀ e' : ↥G.edgeFinset,
        Disjoint (y e') (Finset.univ.image F.centerVertex) := fun e' ↦ by
      rw [Finset.disjoint_left]
      intro v hv hv_c
      rcases Finset.mem_image.mp hv_c with ⟨u, _, rfl⟩
      by_cases he' : e' = e
      · simp only [y, he', ↓reduceIte] at hv
        exact Finset.disjoint_left.mp hw_disj hv (F.centerVertex_mem_verts u)
      · simp only [y, he', ↓reduceIte, Finset.mem_image, Finset.mem_univ, true_and] at hv
        rcases hv with ⟨i, hi⟩
        exact F.centerVertex_ne_extVertex u e' i hi.symm
    have hy_disj : (Set.univ : Set ↥G.edgeFinset).PairwiseDisjoint y := fun e₁ _ e₂ _ hne ↦ by
      rw [Function.onFun, Finset.disjoint_left]
      intro v hv₁ hv₂
      by_cases h1 : e₁ = e
      · subst h1
        have h2 : e₂ ≠ e₁ := hne.symm
        simp only [y, ↓reduceIte, h2] at hv₁ hv₂
        rcases Finset.mem_image.mp hv₂ with ⟨i, _, rfl⟩
        exact Finset.disjoint_left.mp hw_disj hv₁ (F.extVertex_mem_verts e₂ i)
      · by_cases h2 : e₂ = e
        · subst h2
          simp only [y, h1, ↓reduceIte] at hv₁ hv₂
          rcases Finset.mem_image.mp hv₁ with ⟨i, _, rfl⟩
          exact Finset.disjoint_left.mp hw_disj hv₂ (F.extVertex_mem_verts e₁ i)
        · simp only [y, h1, h2, ↓reduceIte, Finset.mem_image, Finset.mem_univ, true_and]
            at hv₁ hv₂
          rcases hv₁ with ⟨i₁, hi₁⟩
          rcases hv₂ with ⟨i₂, hi₂⟩
          exact hne (extVertex_pair_inj F (hi₁.trans hi₂.symm)).1
    have hy_edges : ∀ e' : ↥G.edgeFinset,
        e'.1.toFinset.image F.centerVertex ∪ y e' ∈ (insertEdge H_m hf_card).edges := fun e' ↦ by
      by_cases he' : e' = e
      · subst he'
        simp only [y, ↓reduceIte]
        exact (mem_insertEdge_edges_iff H_m hf_card).mpr (Or.inl rfl)
      · simp only [y, he', ↓reduceIte]
        have hF_edge : e'.1.toFinset.image F.centerVertex ∪
            (Finset.univ : Finset (Fin (k - 2))).image (F.extVertex e') = F.edgeImage e' := by
          ext v
          rw [Finset.mem_union, Finset.mem_image, Finset.mem_image, MarkedCopy.mem_edgeImage_iff]
          constructor
          · rintro (⟨u, hu, rfl⟩ | ⟨i, _, rfl⟩)
            · exact ⟨Sum.inl u, (mem_extEdge_left_iff G k).mpr (Sym2.mem_toFinset.mp hu), rfl⟩
            · exact ⟨Sum.inr (e', i), (mem_extEdge_right_iff G k).mpr rfl, rfl⟩
          · rintro ⟨z, hz, rfl⟩
            rcases z with u | ⟨e'', i⟩
            · left
              exact ⟨u, Sym2.mem_toFinset.mpr ((mem_extEdge_left_iff G k).mp hz), rfl⟩
            · right
              have hee'' : e'' = e' := (mem_extEdge_right_iff G k).mp hz
              subst hee''
              exact ⟨i, Finset.mem_univ i, rfl⟩
        rw [hF_edge]
        exact edges_subset_insertEdge H_m hf_card (F.edgeImage_mem_edges e')
    let F' := markedCopyOfCenter hk F.centerVertex F.centerVertex_injective
      y hy_card hy_disj_center hy_disj hy_edges
    refine ⟨F'.sub, ?_, UniformHypergraph.isIso_iff.mpr ⟨F'.iso⟩⟩
    have hf_eq : F'.edgeImage e = f := by
      rw [markedCopyOfCenter_edgeImage_eq]
      simp [y, f]
    exact Eq.mp (congrArg (· ∈ F'.sub.edges) hf_eq) (F'.edgeImage_mem_sub_edges e)

/-- **Observation 3.1 (part 2)**: Given a copy `F` of `F^{(k)}(G)` in `H_m`, an edge `e` of `G`,
and a `(k - 2)`-set `w'` disjoint from `V(C(F))` (and sufficiently large `|V|`), adding `w'` to
the center pair of `e` produces a hyperedge in `H_{m + 2}`. -/
theorem obs_almostFullDegree_two {U V : Type*} [DecidableEq U] [Fintype U] [DecidableEq V]
    [Fintype V] {G : SimpleGraph U} [Fintype G.edgeSet] {k m : ℕ} (hk : 2 ≤ k)
    (H : UniformHypergraph k V)
    (hn : Fintype.card U + 2 * (Fintype.card U).choose 2 * (k - 2) + (k - 2) ≤ Fintype.card V)
    (F : MarkedCopy G k hk (bootstrapProcess (kExtension G k hk) H m))
    {e : ↥G.edgeFinset} {w' : Finset V} (hw'_card : #w' = k - 2)
    (hw'_disj : Disjoint w' F.centerGraph.verts) :
    e.1.toFinset.image F.centerVertex ∪ w' ∈
      (bootstrapProcess (kExtension G k hk) H (m + 2)).edges := by
  classical
  let A : Finset V := Finset.univ \ (F.sub.verts ∪ w')
  have hsum : ∑ _e' : ↥G.edgeFinset, (k - 2) ≤ #A := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    have h1 := F.card_sub_verts_le
    have h2 := card_edgeFinset_le_choose_two G
    have h3 : #(F.sub.verts ∪ w') ≤ #F.sub.verts + #w' := Finset.card_union_le _ _
    have h4 : #G.edgeFinset * (k - 2) ≤ (Fintype.card U).choose 2 * (k - 2) :=
      Nat.mul_le_mul_right _ h2
    have h5 : 2 * (Fintype.card U).choose 2 * (k - 2) =
        (Fintype.card U).choose 2 * (k - 2) + (Fintype.card U).choose 2 * (k - 2) := by
      rw [Nat.two_mul, Nat.add_mul]
    omega
  obtain ⟨u, hu_mem, hu_disj⟩ :=
    exists_pairwiseDisjoint_finsets A (Finset.univ : Finset ↥G.edgeFinset) (fun _ ↦ k - 2) hsum
  have hu_card : ∀ e' : ↥G.edgeFinset, #(u e') = k - 2 := fun e' ↦
    (hu_mem e' (Finset.mem_univ e')).2
  have hu_disj_F : ∀ e' : ↥G.edgeFinset, Disjoint (u e') F.sub.verts := fun e' ↦ by
    rw [Finset.disjoint_left]
    intro v hv hv_F
    have hvA : v ∈ Finset.univ \ (F.sub.verts ∪ w') := (hu_mem e' (Finset.mem_univ e')).1 hv
    exact (Finset.mem_sdiff.mp hvA).2 (Finset.mem_union_left w' hv_F)
  have hu_disj_w' : ∀ e' : ↥G.edgeFinset, Disjoint (u e') w' := fun e' ↦ by
    rw [Finset.disjoint_left]
    intro v hv hv_w'
    have hvA : v ∈ Finset.univ \ (F.sub.verts ∪ w') := (hu_mem e' (Finset.mem_univ e')).1 hv
    exact (Finset.mem_sdiff.mp hvA).2 (Finset.mem_union_right F.sub.verts hv_w')
  have hu_disj_center : ∀ e' : ↥G.edgeFinset,
      Disjoint (u e') (Finset.univ.image F.centerVertex) := fun e' ↦ by
    refine (hu_disj_F e').mono_right ?_
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨x, _, rfl⟩
    exact F.centerVertex_mem_verts x
  have hu_edges : ∀ e' : ↥G.edgeFinset,
      e'.1.toFinset.image F.centerVertex ∪ u e' ∈
        (bootstrapProcess (kExtension G k hk) H (m + 1)).edges := fun e' ↦
    obs_almostFullDegree_one hk H F (hu_card e') (hu_disj_F e')
  let F' : MarkedCopy G k hk (bootstrapProcess (kExtension G k hk) H (m + 1)) :=
    markedCopyOfCenter hk F.centerVertex F.centerVertex_injective u hu_card hu_disj_center
      (fun x _ y _ hxy ↦ hu_disj (Finset.mem_univ x) (Finset.mem_univ y) hxy) hu_edges
  have hw'_disj_F' : Disjoint w' F'.sub.verts := by
    rw [Finset.disjoint_left]
    intro v hv_w' hv_F'
    have hv_F'' := (markedCopyOfCenter_sub_verts hk F.centerVertex F.centerVertex_injective u
      hu_card hu_disj_center
      (fun x _ y _ hxy ↦ hu_disj (Finset.mem_univ x) (Finset.mem_univ y) hxy)
      hu_edges).mp hv_F'
    rcases hv_F'' with ⟨x, rfl⟩ | ⟨e', hve'⟩
    · exact Finset.disjoint_left.mp hw'_disj hv_w' (F.mem_centerGraph_verts_iff.mpr ⟨x, rfl⟩)
    · exact Finset.disjoint_left.mp (hu_disj_w' e') hve' hv_w'
  have hres := obs_almostFullDegree_one hk H F' hw'_card hw'_disj_F' (e := e)
  have hcenter : F'.centerVertex = F.centerVertex := by
    funext x
    exact markedCopyOfCenter_centerVertex hk F.centerVertex F.centerVertex_injective u
      hu_card hu_disj_center _ hu_edges x
  simpa [hcenter, Nat.add_assoc] using hres

/-- **Observation 3.2**: For any `3 ≤ m ≤ runningTime`, at least one of the three steps `m - 2`,
`m - 1`, or `m` introduces a new center pair into `E(𝒞(H_·))`. -/
theorem obs_oneThirdRealStep {U V : Type*} [DecidableEq U] [Fintype U] [DecidableEq V] [Fintype V]
    {G : SimpleGraph U} [Fintype G.edgeSet] {k : ℕ} (hk : 2 ≤ k)
    (H : UniformHypergraph k V) {m : ℕ} (hm3 : 3 ≤ m)
    (hm_lt : m ≤ runningTime (kExtension G k hk) H)
    (hn : 2 * (Fintype.card U + (Fintype.card U).choose 2 * (k - 2)) +
      (Fintype.card U).choose 2 * (k - 2) ≤ Fintype.card V) :
    (centerEdges G k hk (bootstrapProcess (kExtension G k hk) H (m - 2)) \
      centerEdges G k hk (bootstrapProcess (kExtension G k hk) H (m - 3))).Nonempty ∨
    (centerEdges G k hk (bootstrapProcess (kExtension G k hk) H (m - 1)) \
      centerEdges G k hk (bootstrapProcess (kExtension G k hk) H (m - 2))).Nonempty ∨
    (centerEdges G k hk (bootstrapProcess (kExtension G k hk) H m) \
      centerEdges G k hk (bootstrapProcess (kExtension G k hk) H (m - 1))).Nonempty := by
  classical
  by_contra hnone
  push Not at hnone
  rcases hnone with ⟨h2, h1, h0⟩
  have hsub2 : centerEdges G k hk (bootstrapProcess (kExtension G k hk) H (m - 2)) ⊆
      centerEdges G k hk (bootstrapProcess (kExtension G k hk) H (m - 3)) :=
    Finset.sdiff_eq_empty_iff_subset.mp h2
  have hsub1 : centerEdges G k hk (bootstrapProcess (kExtension G k hk) H (m - 1)) ⊆
      centerEdges G k hk (bootstrapProcess (kExtension G k hk) H (m - 2)) :=
    Finset.sdiff_eq_empty_iff_subset.mp h1
  have hsub0 : centerEdges G k hk (bootstrapProcess (kExtension G k hk) H m) ⊆
      centerEdges G k hk (bootstrapProcess (kExtension G k hk) H (m - 1)) :=
    Finset.sdiff_eq_empty_iff_subset.mp h0
  have hsub_all : centerEdges G k hk (bootstrapProcess (kExtension G k hk) H m) ⊆
      centerEdges G k hk (bootstrapProcess (kExtension G k hk) H (m - 3)) :=
    hsub0.trans (hsub1.trans hsub2)
  have hm_pred : m - 1 < runningTime (kExtension G k hk) H := by omega
  have hne : bootstrapProcess (kExtension G k hk) H (m - 1) ≠
      bootstrapProcess (kExtension G k hk) H m := by
    have hlt := bootstrapProcess_strict_of_lt_runningTime (kExtension G k hk) H hm_pred
    rwa [show m - 1 + 1 = m by omega] at hlt
  have hmono : (bootstrapProcess (kExtension G k hk) H (m - 1)).edges ⊆
      (bootstrapProcess (kExtension G k hk) H m).edges :=
    bootstrapProcess_edges_mono (kExtension G k hk) H (by omega)
  have hssub : (bootstrapProcess (kExtension G k hk) H (m - 1)).edges ⊂
      (bootstrapProcess (kExtension G k hk) H m).edges :=
    Finset.ssubset_iff_subset_ne.mpr ⟨hmono, fun h ↦ hne (UniformHypergraph.ext h)⟩
  obtain ⟨f, hf_m, hf_not⟩ := Finset.exists_of_ssubset hssub
  have hm_eq : bootstrapProcess (kExtension G k hk) H m =
      bootstrapStep (kExtension G k hk) (bootstrapProcess (kExtension G k hk) H (m - 1)) := by
    nth_rw 1 [show m = (m - 1) + 1 by omega]
    rw [bootstrapProcess_succ]
  rw [hm_eq, mem_bootstrapStep_edges_iff_subhypergraph] at hf_m
  rcases hf_m with hf_old | ⟨_, hf_card, S, hfS, hS_iso⟩
  · exact (hf_not hf_old).elim
  · have hS_sub : S.edges ⊆ (bootstrapProcess (kExtension G k hk) H m).edges := by
      intro g hg
      have hg' := S.edges_subset hg
      rw [mem_insertEdge_edges_iff] at hg'
      rcases hg' with rfl | hg_old
      · exact hm_eq ▸ (mem_bootstrapStep_edges_iff_subhypergraph _ _).mpr
          (Or.inr ⟨hf_not, hf_card, S, hfS, hS_iso⟩)
      · exact hmono hg_old
    let S_m : Subhypergraph k (bootstrapProcess (kExtension G k hk) H m) :=
      ⟨S.verts, S.edges, hS_sub, S.edge_subset_verts⟩
    have hS_m_toUniform : S_m.toUniform = S.toUniform := by
      ext g
      change g ∈ S_m.toUniform.edges ↔ g ∈ S.toUniform.edges
      rw [Subhypergraph.mem_toUniform_edges_iff, Subhypergraph.mem_toUniform_edges_iff]
    obtain ⟨iso⟩ := UniformHypergraph.isIso_iff.mp (hS_m_toUniform ▸ hS_iso)
    let F : MarkedCopy G k hk (bootstrapProcess (kExtension G k hk) H m) := ⟨S_m, iso⟩
    obtain ⟨e₀, he₀⟩ := F.exists_edgeImage_eq_of_mem_sub_edges hfS
    have hpair : ∀ e : ↥G.edgeFinset, ∃ (F_e : MarkedCopy G k hk
        (bootstrapProcess (kExtension G k hk) H (m - 3))) (e'_e : ↥G.edgeFinset),
        (e'_e).1.toFinset.image F_e.centerVertex = e.1.toFinset.image F.centerVertex := by
      intro e
      have hp_F : e.1.toFinset.map ⟨F.centerVertex, F.centerVertex_injective⟩ ∈
          F.centerGraph.edgeFinset :=
        F.mem_centerGraph_edgeFinset_iff.mpr ⟨e, rfl⟩
      have hp_m3 : e.1.toFinset.map ⟨F.centerVertex, F.centerVertex_injective⟩ ∈
          centerEdges G k hk (bootstrapProcess (kExtension G k hk) H (m - 3)) :=
        hsub_all (mem_centerEdges_iff_markedCopy.mpr ⟨F, hp_F⟩)
      obtain ⟨F_e, hp_Fe⟩ := mem_centerEdges_iff_markedCopy.mp hp_m3
      obtain ⟨e'_e, he'_e⟩ := F_e.mem_centerGraph_edgeFinset_iff.mp hp_Fe
      refine ⟨F_e, e'_e, ?_⟩
      simpa [Finset.map_eq_image] using he'_e
    let F_choice : ↥G.edgeFinset → MarkedCopy G k hk
        (bootstrapProcess (kExtension G k hk) H (m - 3)) := fun e ↦ (hpair e).choose
    let e'_choice : ↥G.edgeFinset → ↥G.edgeFinset := fun e ↦ (hpair e).choose_spec.choose
    have he'_eq : ∀ e : ↥G.edgeFinset,
        (e'_choice e).1.toFinset.image (F_choice e).centerVertex =
          e.1.toFinset.image F.centerVertex := fun e ↦ (hpair e).choose_spec.choose_spec
    have hsz : ∀ e ∈ (Finset.univ : Finset ↥G.edgeFinset),
        #(F_choice e).sub.verts + #F.sub.verts +
          ∑ _ ∈ (Finset.univ : Finset ↥G.edgeFinset), (k - 2) ≤ Fintype.card V := fun e _ ↦ by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul]
      have h1 := (F_choice e).card_sub_verts_le
      have h2 := F.card_sub_verts_le
      have h3 : #G.edgeFinset * (k - 2) ≤ (Fintype.card U).choose 2 * (k - 2) :=
        Nat.mul_le_mul_right _ (card_edgeFinset_le_choose_two G)
      omega
    obtain ⟨u, hu_mem, hu_disj⟩ := exists_pairwiseDisjoint_finsets_avoid
      (Finset.univ : Finset ↥G.edgeFinset) (fun e ↦ (F_choice e).sub.verts) F.sub.verts
      (fun _ ↦ k - 2) hsz
    have hu_card : ∀ e : ↥G.edgeFinset, #(u e) = k - 2 := fun e ↦
      (hu_mem e (Finset.mem_univ e)).2.2
    have hu_disj_center : ∀ e : ↥G.edgeFinset,
        Disjoint (u e) (Finset.univ.image F.centerVertex) := fun e ↦ by
      refine (hu_mem e (Finset.mem_univ e)).2.1.mono_right ?_
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨x, _, rfl⟩
      exact F.centerVertex_mem_verts x
    have hu_edges : ∀ e : ↥G.edgeFinset,
        e.1.toFinset.image F.centerVertex ∪ u e ∈
          (bootstrapProcess (kExtension G k hk) H (m - 2)).edges := fun e ↦ by
      have hstep := obs_almostFullDegree_one hk H (F_choice e) (e := e'_choice e)
        (hu_card e) (hu_mem e (Finset.mem_univ e)).1
      rw [he'_eq e, show m - 3 + 1 = m - 2 by omega] at hstep
      exact hstep
    let F_tilde : MarkedCopy G k hk (bootstrapProcess (kExtension G k hk) H (m - 2)) :=
      markedCopyOfCenter hk F.centerVertex F.centerVertex_injective u hu_card hu_disj_center
        (fun x _ y _ hxy ↦ hu_disj (Finset.mem_univ x) (Finset.mem_univ y) hxy) hu_edges
    let w₀ : Finset V := (Finset.univ : Finset (Fin (k - 2))).image (F.extVertex e₀)
    have hw₀_card : #w₀ = k - 2 := by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (extVertex_pair_inj F h).2),
        Finset.card_univ, Fintype.card_fin]
    have hw₀_disj : Disjoint w₀ F_tilde.sub.verts := by
      rw [Finset.disjoint_left]
      intro v hv_w hv_F
      rcases Finset.mem_image.mp hv_w with ⟨i, _, rfl⟩
      have hv_F' := (markedCopyOfCenter_sub_verts hk F.centerVertex F.centerVertex_injective u
        hu_card hu_disj_center
        (fun x _ y _ hxy ↦ hu_disj (Finset.mem_univ x) (Finset.mem_univ y) hxy)
        hu_edges).mp hv_F
      rcases hv_F' with ⟨x, hx⟩ | ⟨e, hve⟩
      · exact F.centerVertex_ne_extVertex x e₀ i hx
      · exact Finset.disjoint_left.mp (hu_mem e (Finset.mem_univ e)).2.1 hve
          (F.extVertex_mem_verts e₀ i)
    have hf_eq : e₀.1.toFinset.image F_tilde.centerVertex ∪ w₀ = f := by
      rw [← he₀]
      have hcenter : F_tilde.centerVertex = F.centerVertex := by
        funext x
        exact markedCopyOfCenter_centerVertex hk F.centerVertex F.centerVertex_injective u
          hu_card hu_disj_center _ hu_edges x
      rw [hcenter]
      ext v
      rw [Finset.mem_union, Finset.mem_image, Finset.mem_image, MarkedCopy.mem_edgeImage_iff]
      constructor
      · rintro (⟨x, hx, rfl⟩ | ⟨i, _, rfl⟩)
        · exact ⟨Sum.inl x, (mem_extEdge_left_iff G k).mpr (Sym2.mem_toFinset.mp hx), rfl⟩
        · exact ⟨Sum.inr (e₀, i), (mem_extEdge_right_iff G k).mpr rfl, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        rcases z with x | ⟨e', i⟩
        · left; exact ⟨x, Sym2.mem_toFinset.mpr ((mem_extEdge_left_iff G k).mp hz), rfl⟩
        · right
          have hee' : e' = e₀ := (mem_extEdge_right_iff G k).mp hz
          subst hee'
          exact ⟨i, Finset.mem_univ i, rfl⟩
    have hfinal := obs_almostFullDegree_one hk H F_tilde hw₀_card hw₀_disj (e := e₀)
    rw [hf_eq, show m - 2 + 1 = m - 1 by omega] at hfinal
    exact hf_not hfinal

end Observations

end Papers.arxiv_2604_04607
