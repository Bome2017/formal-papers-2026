module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
A. O. Ivanov, A. A. Tuzhilin, "Minimal Fillings of Finite Metric Spaces and Convex Polyhedra",
arXiv:2607.27211, https://arxiv.org/abs/2607.27211. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2607_27211.TreePolytopes

/-!
# Inclusion in the 2-Cut Polyhedron, Vertex Preservation, and Main Convex Hull Theorem

This module formalizes the core results of Section 3 (and the main theorem in Section 1) of
A. O. Ivanov and A. A. Tuzhilin, *Minimal Fillings of Finite Metric Spaces and Convex Polyhedra*
(`arXiv:2607.27211`):

1. **Assertion 2**: `treeCutPolytope_subset_allTwoCutsPolytope`
   (`W_G ⊆ T_n`), proved by induction on `|M|` using moustache pruning and the coordinate
   identity `x_{m₁ m₂} = 1/2` at every moustache `{m₁, m₂}`.
2. **Assertion 3**:
   `extremePoints_treeCutPolytope_subset_extremePoints_allTwoCutsPolytope`, proving that every
   extreme point of `W_G` is an extreme point of `T_n` via block-triangular slack lifting.
3. **Main Theorem**: `allBinaryTreesVertices` (`V = ⋃_G V_G`) and
   `extremePoints_convexHull_allBinaryTreesVertices` (`(convexHull ℝ V).extremePoints ℝ = V`),
   together with concrete non-vacuity checks for `Fin 2` and `Fin 3`.

## Main declarations

- `treeCutPolytope_subset_allTwoCutsPolytope`: Assertion 2.
- `extremePoints_treeCutPolytope_subset_extremePoints_allTwoCutsPolytope`: Assertion 3.
- `allBinaryTreesVertices`, `extremePoints_convexHull_allBinaryTreesVertices`: Main Theorem.
- `exists_mem_allBinaryTreesVertices_fin2`, `exists_mem_allBinaryTreesVertices_fin3`.

## Source correspondence

Corresponds to `T-poly-art-eng.tex`:
- `\label{ass:subset}` (lines 256–268): `treeCutPolytope_subset_allTwoCutsPolytope`.
- `\label{ass:vertices}` (lines 270–297):
  `extremePoints_treeCutPolytope_subset_extremePoints_allTwoCutsPolytope`.
- `\label{thm:all_conv}` (lines 122–124, 301–307): `allBinaryTreesVertices`,
  `extremePoints_convexHull_allBinaryTreesVertices`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix
open Convex LinearProgramming Matrix SimpleGraph

namespace Papers.arxiv_2607_27211

/-! ### Inclusion of Tree Polyhedra: `W_G ⊆ T_n` -/

section SubsetPolytope

private lemma notMem_support_of_isPath_of_degree_eq_one {V : Type*} {G : SimpleGraph V}
    {x a b : V} [Fintype (G.neighborSet x)] (hx : G.degree x = 1)
    (hxa : x ≠ a) (hxb : x ≠ b) {p : G.Walk a b} (hp : p.IsPath) : x ∉ p.support := by
  induction p with
  | nil => simp only [Walk.support_nil, List.mem_singleton]; exact hxa
  | @cons u c b hadj q ih =>
    simp only [Walk.support_cons, List.mem_cons]; rintro (rfl | hmem)
    · exact hxa rfl
    · by_cases hxc : x = c
      · subst hxc
        cases q with
        | nil => exact hxb rfl
        | @cons x d b hadj₂ q₂ =>
          obtain ⟨w, -, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hx
          have hnodup := hp.support_nodup; rw [Walk.support_cons, List.nodup_cons] at hnodup
          exact hnodup.1 (List.mem_cons_of_mem x
            (((huniq u hadj.symm).trans (huniq d hadj₂).symm) ▸ Walk.start_mem_support q₂))
      · exact ih hxc hxb hp.of_cons hmem

private lemma mem_edges_uniquePath_third_edge_of_moustache {M V : Type*} [Finite V]
    {G : SimpleGraph V} {ι : M ↪ V} (hG : IsBinaryTree G ι) {u w : V} {m₁ m₂ : M}
    (hm : IsMoustache G ι u m₁ m₂)
    (hw : ∀ z : V, G.Adj u z → z ≠ ι m₁ → z ≠ ι m₂ → z = w)
    {c : M} (hc1 : c ≠ m₁) (hc2 : c ≠ m₂) :
    s(w, u) ∈ (hG.isTree.uniquePath (ι m₁) (ι c)).edges := by
  classical
  let _ := Fintype.ofFinite V
  rw [hG.uniquePath_apply_of_adj (m := m₁) (w := ι c)
    hm.adj_left (fun h ↦ hc1 (ι.injective h))]
  generalize hq : hG.isTree.uniquePath u (ι c) = q
  have hqp : q.IsPath := hq ▸ hG.isTree.uniquePath_isPath u (ι c)
  cases q with
  | nil =>
    exact False.elim (hm.notMem_range hG ⟨c, rfl⟩)
  | @cons _ z _ huz q' =>
    have hz1 : z ≠ ι m₁ := fun h ↦
      notMem_support_of_isPath_of_degree_eq_one (hG.degree_eq_one_apply m₁)
        hm.adj_left.ne (fun h' ↦ hc1 (ι.injective h'.symm)) hqp
        (by simp [Walk.support_cons, ← h])
    have hz2 : z ≠ ι m₂ := fun h ↦
      notMem_support_of_isPath_of_degree_eq_one (hG.degree_eq_one_apply m₂)
        hm.adj_right.ne (fun h' ↦ hc2 (ι.injective h'.symm)) hqp
        (by simp [Walk.support_cons, ← h])
    have hzw : z = w := hw z huz hz1 hz2
    subst hzw
    simp [Walk.edges_cons, Sym2.eq_swap]

private lemma not_mem_edges_uniquePath_third_edge_of_moustache {M V : Type*} [Finite V]
    {G : SimpleGraph V} {ι : M ↪ V} (hG : IsBinaryTree G ι) {u w : V} {m₁ m₂ : M}
    (hm : IsMoustache G ι u m₁ m₂)
    (hw : ∀ z : V, G.Adj u z → z ≠ ι m₁ → z ≠ ι m₂ → z = w)
    {a b : M} (ha1 : a ≠ m₁) (ha2 : a ≠ m₂) (hb1 : b ≠ m₁) (hb2 : b ≠ m₂) :
    s(w, u) ∉ (hG.isTree.uniquePath (ι a) (ι b)).edges := by
  classical
  let _ := Fintype.ofFinite V
  intro hmem
  have hex_two : ∀ {x y : V} (p : G.Walk x y), p.IsPath → u ≠ x → u ≠ y → u ∈ p.support →
      ∃ z₁ z₂ : V, z₁ ≠ z₂ ∧ s(u, z₁) ∈ p.edges ∧ s(u, z₂) ∈ p.edges := by
    intro x y p
    induction p with
    | nil =>
      simp only [Walk.support_nil, List.mem_singleton]
      intro _ hux _ h; exact False.elim (hux h)
    | @cons p₀ c d hadj q ih =>
      intro hp hup hupd hsupp
      simp only [Walk.support_cons, List.mem_cons] at hsupp
      rcases hsupp with rfl | hsupp_q
      · exact False.elim (hup rfl)
      · by_cases huc : u = c
        · subst huc
          cases q with
          | nil => exact False.elim (hupd rfl)
          | @cons u z d hadj₂ q₂ =>
            obtain ⟨_, hp₀_notMem⟩ := (Walk.cons_isPath_iff hadj (Walk.cons hadj₂ q₂)).mp hp
            refine ⟨p₀, z, fun h ↦ hp₀_notMem (by simp [h]), ?_, ?_⟩
            · simp [Walk.edges_cons, Sym2.eq_swap]
            · simp [Walk.edges_cons]
        · obtain ⟨z₁, z₂, hz_ne, h1, h2⟩ := ih hp.of_cons huc hupd hsupp_q
          exact ⟨z₁, z₂, hz_ne, List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩
  let p := hG.isTree.uniquePath (ι a) (ι b)
  have hp : p.IsPath := hG.isTree.uniquePath_isPath (ι a) (ι b)
  obtain ⟨z₁, z₂, hz_ne, h1, h2⟩ := hex_two p hp
    (fun h ↦ hm.notMem_range hG ⟨a, h.symm⟩) (fun h ↦ hm.notMem_range hG ⟨b, h.symm⟩)
    (Walk.snd_mem_support_of_mem_edges p hmem)
  have hz₁_adj : G.Adj u z₁ := p.adj_of_mem_edges h1
  have hz₂_adj : G.Adj u z₂ := p.adj_of_mem_edges h2
  by_cases h1m1 : z₁ = ι m₁
  · exact notMem_support_of_isPath_of_degree_eq_one (hG.degree_eq_one_apply m₁)
      (fun h ↦ ha1 (ι.injective h.symm)) (fun h ↦ hb1 (ι.injective h.symm)) hp
      (h1m1 ▸ Walk.snd_mem_support_of_mem_edges p h1)
  · by_cases h1m2 : z₁ = ι m₂
    · exact notMem_support_of_isPath_of_degree_eq_one (hG.degree_eq_one_apply m₂)
        (fun h ↦ ha2 (ι.injective h.symm)) (fun h ↦ hb2 (ι.injective h.symm)) hp
        (h1m2 ▸ Walk.snd_mem_support_of_mem_edges p h1)
    · by_cases h2m1 : z₂ = ι m₁
      · exact notMem_support_of_isPath_of_degree_eq_one (hG.degree_eq_one_apply m₁)
          (fun h ↦ ha1 (ι.injective h.symm)) (fun h ↦ hb1 (ι.injective h.symm)) hp
          (h2m1 ▸ Walk.snd_mem_support_of_mem_edges p h2)
      · by_cases h2m2 : z₂ = ι m₂
        · exact notMem_support_of_isPath_of_degree_eq_one (hG.degree_eq_one_apply m₂)
            (fun h ↦ ha2 (ι.injective h.symm)) (fun h ↦ hb2 (ι.injective h.symm)) hp
            (h2m2 ▸ Walk.snd_mem_support_of_mem_edges p h2)
        · exact hz_ne ((hw z₁ hz₁_adj h1m1 h1m2).trans (hw z₂ hz₂_adj h2m1 h2m2).symm)

private lemma cutMatrix_leaf_row_dot_local {M V : Type*} [Fintype M] [DecidableEq M] [Finite V]
    {G : SimpleGraph V} {ι : M ↪ V} (hG : IsBinaryTree G ι) (m : M)
    (x : (⊤ : SimpleGraph M).edgeSet → ℝ) :
    ∃ e : G.edgeSet, (cutMatrix hG *ᵥ x) e =
      ∑ f : (⊤ : SimpleGraph M).edgeSet, if m ∈ f.1 then x f else 0 := by
  classical
  obtain ⟨e, he_mem, _⟩ := hG.existsUnique_mem_edge m
  refine ⟨e, ?_⟩
  simp only [Matrix.mulVec, dotProduct, cutMatrix_apply]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  have hiff : (hG.edgeCut e).CrossesEdge f ↔ m ∈ f.1 := by
    rcases f with ⟨f, hf⟩
    induction f using Sym2.inductionOn with | _ a b =>
      simp only [TwoCut.crossesEdge_mk, Sym2.mem_iff]
      rw [hG.crosses_edgeCut_of_mem_edge he_mem]
      constructor
      · rintro (⟨rfl, _⟩ | ⟨rfl, _⟩)
        exacts [Or.inl rfl, Or.inr rfl]
      · rintro (rfl | rfl)
        · exact Or.inl ⟨rfl, fun h ↦ by simp [h] at hf⟩
        · exact Or.inr ⟨rfl, fun h ↦ by simp [h] at hf⟩
  by_cases h₁ : (hG.edgeCut e).CrossesEdge f
  · have h₂ : m ∈ f.1 := hiff.mp h₁
    simp only [h₁, h₂, ↓reduceIte, one_mul]
  · have h₂ : m ∉ f.1 := fun h ↦ h₁ (hiff.mpr h)
    simp only [h₁, h₂, ↓reduceIte, zero_mul]

private lemma moustache_pair_eq_half_of_mem_treeCutPolytope {M V : Type*} [Fintype M] [Finite V]
    {G : SimpleGraph V} {ι : M ↪ V} (hG : IsBinaryTree G ι)
    {x : (⊤ : SimpleGraph M).edgeSet → ℝ} (hx : x ∈ treeCutPolytope hG)
    {u : V} {m₁ m₂ : M} (hm : IsMoustache G ι u m₁ m₂) :
    x ⟨s(m₁, m₂), by simp [hm.ne]⟩ = 1 / 2 := by
  classical
  let _ := Fintype.ofFinite V
  obtain ⟨hAx, _⟩ := (mem_treeCutPolytope_iff hG).mp hx
  have hdeg3 : G.degree u = 3 := by simpa [ncard_neighborSet] using hm.ncard_neighborSet
  have hsub_card : ((G.neighborFinset u) \ {ι m₁, ι m₂}).card = 1 := by
    have hsub : ({ι m₁, ι m₂} : Finset V) ⊆ G.neighborFinset u := fun w hw ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      exacts [(mem_neighborFinset G u _).mpr hm.adj_left.symm,
        (mem_neighborFinset G u _).mpr hm.adj_right.symm]
    have hpair : ({ι m₁, ι m₂} : Finset V).card = 2 :=
      Finset.card_pair (fun h ↦ hm.ne (ι.injective h))
    rw [Finset.card_sdiff_of_subset hsub, card_neighborFinset_eq_degree, hdeg3, hpair]
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hsub_card
  have hw_uniq : ∀ z : V, G.Adj u z → z ≠ ι m₁ → z ≠ ι m₂ → z = w := fun z huz hz1 hz2 ↦ by
    have hz_mem : z ∈ G.neighborFinset u \ {ι m₁, ι m₂} :=
      Finset.mem_sdiff.mpr ⟨(mem_neighborFinset G u z).mpr huz, by simp [hz1, hz2]⟩
    rw [hw, Finset.mem_singleton] at hz_mem
    exact hz_mem
  have hw_mem : w ∈ (G.neighborFinset u) \ {ι m₁, ι m₂} := by simp [hw]
  rw [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton, not_or]
    at hw_mem
  let e₃ : G.edgeSet := ⟨s(w, u), hw_mem.1.symm⟩
  have h_e₃ :
      (cutMatrix hG *ᵥ x) e₃ =
        ∑ f : (⊤ : SimpleGraph M).edgeSet,
          if (m₁ ∈ f.1 ∧ m₂ ∉ f.1) ∨ (m₂ ∈ f.1 ∧ m₁ ∉ f.1) then x f else 0 := by
    simp only [Matrix.mulVec, dotProduct, cutMatrix_apply]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    have hxor : (hG.edgeCut e₃).CrossesEdge f ↔
        ((m₁ ∈ f.1 ∧ m₂ ∉ f.1) ∨ (m₂ ∈ f.1 ∧ m₁ ∉ f.1)) := by
      rcases f with ⟨f, hf⟩; induction f using Sym2.inductionOn with | _ a b =>
        simp only [TwoCut.crossesEdge_mk, Sym2.mem_iff]
        rw [hG.crosses_edgeCut_iff_mem_edges_uniquePath]
        have hne1 : e₃.1 ≠ s(ι m₁, u) := fun h ↦ by
          simp only [e₃, Sym2.eq_iff] at h
          rcases h with ⟨h', _⟩ | ⟨_, h'⟩
          · exact hw_mem.2.1 h'
          · exact hm.adj_left.ne h'.symm
        have hne2 : e₃.1 ≠ s(ι m₂, u) := fun h ↦ by
          simp only [e₃, Sym2.eq_iff] at h
          rcases h with ⟨h', _⟩ | ⟨_, h'⟩
          · exact hw_mem.2.2 h'
          · exact hm.adj_right.ne h'.symm
        constructor
        · intro he3
          by_cases ha1 : a = m₁
          · rw [ha1] at he3 ⊢
            have hb2 : b ≠ m₂ := fun hb2 ↦ by
              rw [hb2, hG.uniquePath_moustache_endpoints hm] at he3
              simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil,
                or_false] at he3
              rcases he3 with h | h
              · exact hne1 h
              · exact hne2 (by rwa [Sym2.eq_swap])
            exact Or.inl ⟨Or.inl rfl, not_or.mpr ⟨hm.ne.symm, hb2.symm⟩⟩
          · by_cases hb1 : b = m₁
            · rw [hb1] at he3 ⊢
              have ha2 : a ≠ m₂ := fun ha2 ↦ by
                have hrev : hG.isTree.uniquePath (ι m₂) (ι m₁) =
                    (hG.isTree.uniquePath (ι m₁) (ι m₂)).reverse :=
                  (hG.isTree.uniquePath_eq_of_isPath
                    (hG.isTree.uniquePath_isPath (ι m₁) (ι m₂)).reverse).symm
                rw [ha2, hrev, Walk.edges_reverse, List.mem_reverse,
                  hG.uniquePath_moustache_endpoints hm] at he3
                simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil,
                  or_false] at he3
                rcases he3 with h | h
                · exact hne1 h
                · exact hne2 (by rwa [Sym2.eq_swap])
              exact Or.inl ⟨Or.inr rfl, not_or.mpr ⟨ha2.symm, hm.ne.symm⟩⟩
            · by_cases ha2 : a = m₂
              · rw [ha2]
                exact Or.inr ⟨Or.inl rfl, not_or.mpr ⟨hm.ne, fun h ↦ hb1 h.symm⟩⟩
              · by_cases hb2 : b = m₂
                · rw [hb2]
                  exact Or.inr ⟨Or.inr rfl, not_or.mpr ⟨fun h ↦ ha1 h.symm, hm.ne⟩⟩
                · exact False.elim
                    (not_mem_edges_uniquePath_third_edge_of_moustache hG hm hw_uniq
                      ha1 ha2 hb1 hb2 he3)
        · rintro (⟨(rfl | rfl), hm2_not⟩ | ⟨(rfl | rfl), hm1_not⟩)
          · simp only [not_or] at hm2_not
            exact mem_edges_uniquePath_third_edge_of_moustache hG hm hw_uniq
              (fun h ↦ hf (by simp [h])) (fun h ↦ hm2_not.2 h.symm)
          · simp only [not_or] at hm2_not
            have hrev : e₃.1 ∈ ((hG.isTree.uniquePath (ι m₁) (ι a)).reverse).edges := by
              rw [Walk.edges_reverse, List.mem_reverse]
              exact mem_edges_uniquePath_third_edge_of_moustache hG hm hw_uniq
                (fun h ↦ hf (by simp [h])) (fun h ↦ hm2_not.1 h.symm)
            rwa [hG.isTree.uniquePath_reverse] at hrev
          · simp only [not_or] at hm1_not
            have hw_uniq' : ∀ z : V, G.Adj u z → z ≠ ι m₂ → z ≠ ι m₁ → z = w :=
              fun z huz h2 h1 ↦ hw_uniq z huz h1 h2
            exact mem_edges_uniquePath_third_edge_of_moustache hG hm.symm hw_uniq'
              (fun h ↦ hf (by simp [h])) (fun h ↦ hm1_not.2 h.symm)
          · simp only [not_or] at hm1_not
            have hw_uniq' : ∀ z : V, G.Adj u z → z ≠ ι m₂ → z ≠ ι m₁ → z = w :=
              fun z huz h2 h1 ↦ hw_uniq z huz h1 h2
            have hrev : e₃.1 ∈ ((hG.isTree.uniquePath (ι m₂) (ι a)).reverse).edges := by
              rw [Walk.edges_reverse, List.mem_reverse]
              exact mem_edges_uniquePath_third_edge_of_moustache hG hm.symm hw_uniq'
                (fun h ↦ hf (by simp [h])) (fun h ↦ hm1_not.1 h.symm)
            rwa [hG.isTree.uniquePath_reverse] at hrev
    by_cases h₁ : (hG.edgeCut e₃).CrossesEdge f
    · have h₂ := hxor.mp h₁
      simp only [h₁, h₂, ↓reduceIte, one_mul]
    · have h₂ : ¬((m₁ ∈ f.1 ∧ m₂ ∉ f.1) ∨ (m₂ ∈ f.1 ∧ m₁ ∉ f.1)) := fun h ↦ h₁ (hxor.mpr h)
      simp only [h₁, ↓reduceIte, zero_mul]
      exact (ite_eq_right h₂).symm
  obtain ⟨e₁, he₁_dot⟩ := cutMatrix_leaf_row_dot_local hG m₁ x
  obtain ⟨e₂, he₂_dot⟩ := cutMatrix_leaf_row_dot_local hG m₂ x
  have h1_val : (∑ f : (⊤ : SimpleGraph M).edgeSet, if m₁ ∈ f.1 then x f else 0) = 1 := by
    rw [← he₁_dot, congrFun hAx e₁, Pi.one_apply]
  have h2_val : (∑ f : (⊤ : SimpleGraph M).edgeSet, if m₂ ∈ f.1 then x f else 0) = 1 := by
    rw [← he₂_dot, congrFun hAx e₂, Pi.one_apply]
  have h3_val :
      (∑ f : (⊤ : SimpleGraph M).edgeSet,
        if (m₁ ∈ f.1 ∧ m₂ ∉ f.1) ∨ (m₂ ∈ f.1 ∧ m₁ ∉ f.1) then x f else 0) = 1 := by
    rw [← h_e₃, congrFun hAx e₃, Pi.one_apply]
  let f₀ : (⊤ : SimpleGraph M).edgeSet := ⟨s(m₁, m₂), by simp [hm.ne]⟩
  have hcomb :
      (∑ f : (⊤ : SimpleGraph M).edgeSet,
        ((if m₁ ∈ f.1 then x f else 0) + (if m₂ ∈ f.1 then x f else 0) -
          (if (m₁ ∈ f.1 ∧ m₂ ∉ f.1) ∨ (m₂ ∈ f.1 ∧ m₁ ∉ f.1) then x f else 0))) =
      ∑ f : (⊤ : SimpleGraph M).edgeSet, if f = f₀ then 2 * x f₀ else 0 := by
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    have hf_iff : m₁ ∈ f.1 ∧ m₂ ∈ f.1 ↔ f = f₀ := by
      rcases f with ⟨f, hf⟩; induction f using Sym2.inductionOn with | _ a b =>
        simp only [f₀, Subtype.ext_iff, Sym2.mem_iff, Sym2.eq_iff]
        constructor
        · rintro ⟨rfl | rfl, rfl | rfl⟩
          · exact False.elim (hm.ne rfl)
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · exact False.elim (hm.ne rfl)
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨Or.inl rfl, Or.inr rfl⟩
          · exact ⟨Or.inr rfl, Or.inl rfl⟩
    by_cases h1 : m₁ ∈ f.1 <;> by_cases h2 : m₂ ∈ f.1
    · have hfeq : f = f₀ := hf_iff.mp ⟨h1, h2⟩
      subst hfeq
      simp only [h1, h2, not_true_eq_false, and_false, or_self, ↓reduceIte]
      ring
    · have hfne : f ≠ f₀ := fun h ↦ h2 (hf_iff.mpr h).2
      simp [h1, h2, hfne]
    · have hfne : f ≠ f₀ := fun h ↦ h1 (hf_iff.mpr h).1
      simp [h1, h2, hfne]
    · have hfne : f ≠ f₀ := fun h ↦ h1 (hf_iff.mpr h).1
      simp [h1, h2, hfne]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, h1_val, h2_val, h3_val,
    Finset.sum_ite_eq'] at hcomb
  simp only [Finset.mem_univ, ↓reduceIte] at hcomb
  change (1 : ℝ) + 1 - 1 = 2 * x ⟨s(m₁, m₂), _⟩ at hcomb
  linarith

private lemma mem_allTwoCutsPolytope_of_mem_treeCutPolytope_aux :
    ∀ (n : ℕ) {M V : Type*} [Fintype M] [Finite V] {G : SimpleGraph V} {ι : M ↪ V}
      (hG : IsBinaryTree G ι),
      Fintype.card M = n + 2 →
      ∀ {x : (⊤ : SimpleGraph M).edgeSet → ℝ}, x ∈ treeCutPolytope hG →
        x ∈ allTwoCutsPolytope M
  | 0, M, V, _, _, G, ι, hG, hcard, x, hx => by
    classical
    let _ := Fintype.ofFinite V
    obtain ⟨hAx, hx0⟩ := (mem_treeCutPolytope_iff hG).mp hx
    rw [mem_allTwoCutsPolytope_iff]
    refine ⟨fun q ↦ ?_, hx0⟩
    have hcardE : Fintype.card G.edgeSet = 1 := by
      have h := hG.card_edgeSet; omega
    have hcardQ : Fintype.card (TwoCut M) = 1 := by
      rw [card_twoCut (by omega), hcard]; norm_num
    have hsurj : Function.Surjective hG.edgeCut :=
      (Fintype.bijective_iff_injective_and_card hG.edgeCut).mpr
        ⟨hG.edgeCut_injective, hcardE.trans hcardQ.symm⟩ |>.2
    obtain ⟨e, rfl⟩ := hsurj q
    have hrow := congrFun hAx e
    simpa [Matrix.mulVec, dotProduct, cutMatrix_apply, allTwoCutsMatrix_apply] using hrow.ge
  | n + 1, M, V, _, _, G, ι, hG, hcard, x, hx => by
    classical
    obtain ⟨hAx, hx0⟩ := (mem_treeCutPolytope_iff hG).mp hx
    rw [mem_allTwoCutsPolytope_iff]
    refine ⟨fun q ↦ ?_, hx0⟩
    by_cases hsame : ∃ (u : V) (m₁ m₂ : M), IsMoustache G ι u m₁ m₂ ∧ ¬q.Crosses m₁ m₂
    · obtain ⟨u, m₁, m₂, hm, hnc⟩ := hsame
      let hG' := hG.prune_moustache hm
      let M' := {m : M // m ≠ m₁ ∧ m ≠ m₂} ⊕ Unit
      have hcardM' : Fintype.card M' = n + 2 := by
        have hp := card_prune_boundary hm.ne; dsimp only [M'] at hp ⊢; omega
      let x'_fn : M' → M' → ℝ := fun p q' ↦
        match p, q' with
        | .inl a, .inl b =>
          if hab : a.1 ≠ b.1 then x ⟨s(a.1, b.1), by simpa using hab⟩ else 0
        | .inl a, .inr () =>
          x ⟨s(a.1, m₁), by simp [a.2.1]⟩ + x ⟨s(a.1, m₂), by simp [a.2.2]⟩
        | .inr (), .inl b =>
          x ⟨s(b.1, m₁), by simp [b.2.1]⟩ + x ⟨s(b.1, m₂), by simp [b.2.2]⟩
        | .inr (), .inr () => 0
      let x' : (⊤ : SimpleGraph M').edgeSet → ℝ := fun f' ↦
        Sym2.lift ⟨x'_fn, fun p q' ↦ by
          cases p with
          | inl a => cases q' with
            | inl b =>
              dsimp only [x'_fn]
              by_cases hab : a.1 ≠ b.1
              · have hba : b.1 ≠ a.1 := hab.symm
                rw [dite_eq_left hab, dite_eq_left hba]
                congr 1
                exact Subtype.ext Sym2.eq_swap
              · have hba : ¬(b.1 ≠ a.1) := fun h ↦ hab h.symm
                rw [dite_eq_right hab, dite_eq_right hba]
            | inr u0 => cases u0; rfl
          | inr u0 => cases u0; cases q' with
            | inl b => rfl
            | inr u1 => cases u1; rfl⟩ f'.1
      have hx'_inl_inl : ∀ (a b : {m : M // m ≠ m₁ ∧ m ≠ m₂}) (hab : a ≠ b),
          x' ⟨s(.inl a, .inl b), fun h ↦ hab (Sum.inl.inj h)⟩ =
            x ⟨s(a.1, b.1), by simpa [Subtype.ext_iff] using hab⟩ := fun a b hab ↦ by
        have hab' : a.1 ≠ b.1 := fun h ↦ hab (Subtype.ext h)
        change x'_fn (.inl a) (.inl b) = _
        dsimp only [x'_fn]
        exact dite_eq_left hab'
      have hx'_inl_inr : ∀ a : {m : M // m ≠ m₁ ∧ m ≠ m₂},
          x' ⟨s(.inl a, .inr ()), by simp⟩ =
            x ⟨s(a.1, m₁), by simp [a.2.1]⟩ + x ⟨s(a.1, m₂), by simp [a.2.2]⟩ := fun _ ↦ rfl
      have hx'_mem : x' ∈ treeCutPolytope hG' := by
        rw [mem_treeCutPolytope_iff]
        refine ⟨funext fun e' ↦ ?_, fun f' ↦ ?_⟩
        · simp only [Matrix.mulVec, dotProduct, cutMatrix_apply, Pi.one_apply]
          rw [sum_edgeSet_sumUnit]
          have h_inl :
              (∑ f : (⊤ : SimpleGraph {m : M // m ≠ m₁ ∧ m ≠ m₂}).edgeSet,
                (if (hG'.edgeCut e').CrossesEdge ⟨f.1.map Sum.inl, by
                  rcases f with ⟨f, hf⟩; induction f using Sym2.inductionOn with | _ a b =>
                    simp only [Sym2.map_mk] at hf ⊢
                    exact fun h ↦ hf (Sum.inl.inj h)⟩ then (1 : ℝ) else 0) *
                  x' ⟨f.1.map Sum.inl, by
                    rcases f with ⟨f, hf⟩; induction f using Sym2.inductionOn with | _ a b =>
                      simp only [Sym2.map_mk] at hf ⊢
                      exact fun h ↦ hf (Sum.inl.inj h)⟩) =
              ∑ f : (⊤ : SimpleGraph {m : M // m ≠ m₁ ∧ m ≠ m₂}).edgeSet,
                (if (hG.edgeCut (hm.pruneEdgeMap e')).CrossesEdge ⟨f.1.map Subtype.val, by
                  rcases f with ⟨f, hf⟩; induction f using Sym2.inductionOn with | _ a b =>
                    simp only [Sym2.map_mk] at hf ⊢
                    exact fun h ↦ hf (Subtype.ext h)⟩ then (1 : ℝ) else 0) *
                  x ⟨f.1.map Subtype.val, by
                    rcases f with ⟨f, hf⟩; induction f using Sym2.inductionOn with | _ a b =>
                      simp only [Sym2.map_mk] at hf ⊢
                      exact fun h ↦ hf (Subtype.ext h)⟩ := by
            refine Finset.sum_congr rfl fun f _ ↦ ?_
            rcases f with ⟨f, hf⟩; induction f using Sym2.inductionOn with | _ a b =>
              have hab : a ≠ b := by simpa using hf
              have hc : (hG.edgeCut (hm.pruneEdgeMap e')).CrossesEdge ⟨s(a.1, b.1), by
                    simpa [Subtype.ext_iff] using hab⟩ ↔
                  (hG'.edgeCut e').CrossesEdge ⟨(s(a, b) : Sym2 _).map Sum.inl, by
                    simp only [Sym2.map_mk]
                    exact fun h ↦ hab (Sum.inl.inj h)⟩ :=
                (hG.crosses_edgeCut_pruneEdgeMap_inl_inl hm e' a b).symm
              have hxv : x' ⟨(s(a, b) : Sym2 _).map Sum.inl, by
                    simp only [Sym2.map_mk]
                    exact fun h ↦ hab (Sum.inl.inj h)⟩ =
                  x ⟨s(a.1, b.1), by simpa [Subtype.ext_iff] using hab⟩ := hx'_inl_inl a b hab
              simp only [Sym2.map_mk] at hc hxv ⊢
              rw [hxv]
              by_cases h1 : (hG'.edgeCut e').CrossesEdge ⟨s(Sum.inl a, Sum.inl b), by
                simp [Sum.inl.injEq, hab]⟩
              · have h2 : (hG.edgeCut (hm.pruneEdgeMap e')).CrossesEdge
                    ⟨s(a.1, b.1), by simpa [Subtype.ext_iff] using hab⟩ := hc.mpr h1
                simp only [h1, h2, ↓reduceIte]
              · have h2 : ¬(hG.edgeCut (hm.pruneEdgeMap e')).CrossesEdge
                    ⟨s(a.1, b.1), by simpa [Subtype.ext_iff] using hab⟩ := fun h ↦ h1 (hc.mp h)
                simp only [h1, h2, ↓reduceIte]
          have h_inr :
              (∑ a : {m : M // m ≠ m₁ ∧ m ≠ m₂},
                (if (hG'.edgeCut e').CrossesEdge ⟨s(.inl a, .inr ()), by simp⟩
                  then (1 : ℝ) else 0) * x' ⟨s(.inl a, .inr ()), by simp⟩) =
              (∑ a : {m : M // m ≠ m₁ ∧ m ≠ m₂},
                (if (hG.edgeCut (hm.pruneEdgeMap e')).CrossesEdge ⟨s(a.1, m₁), by simp [a.2.1]⟩
                  then (1 : ℝ) else 0) * x ⟨s(a.1, m₁), by simp [a.2.1]⟩) +
              (∑ a : {m : M // m ≠ m₁ ∧ m ≠ m₂},
                (if (hG.edgeCut (hm.pruneEdgeMap e')).CrossesEdge ⟨s(a.1, m₂), by simp [a.2.2]⟩
                  then (1 : ℝ) else 0) * x ⟨s(a.1, m₂), by simp [a.2.2]⟩) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            have hc1 : (hG.edgeCut (hm.pruneEdgeMap e')).CrossesEdge ⟨s(a.1, m₁), by simp [a.2.1]⟩ ↔
                (hG'.edgeCut e').CrossesEdge ⟨s(.inl a, .inr ()), by simp⟩ :=
              (hG.crosses_edgeCut_pruneEdgeMap_inl_inr hm e' a).symm
            have hc2 : (hG.edgeCut (hm.pruneEdgeMap e')).CrossesEdge ⟨s(a.1, m₂), by simp [a.2.2]⟩ ↔
                (hG'.edgeCut e').CrossesEdge ⟨s(.inl a, .inr ()), by simp⟩ :=
              (hG.crosses_edgeCut_pruneEdgeMap_inl_inr_right hm e' a).symm
            rw [hx'_inl_inr a]
            by_cases hc : (hG'.edgeCut e').CrossesEdge ⟨s(.inl a, .inr ()), by simp⟩
            · have h1 : (hG.edgeCut (hm.pruneEdgeMap e')).CrossesEdge
                  ⟨s(a.1, m₁), by simp [a.2.1]⟩ := hc1.mpr hc
              have h2 : (hG.edgeCut (hm.pruneEdgeMap e')).CrossesEdge
                  ⟨s(a.1, m₂), by simp [a.2.2]⟩ := hc2.mpr hc
              simp only [hc, h1, h2, ↓reduceIte]
              ring
            · have h1 : ¬(hG.edgeCut (hm.pruneEdgeMap e')).CrossesEdge
                  ⟨s(a.1, m₁), by simp [a.2.1]⟩ := fun h ↦ hc (hc1.mp h)
              have h2 : ¬(hG.edgeCut (hm.pruneEdgeMap e')).CrossesEdge
                  ⟨s(a.1, m₂), by simp [a.2.2]⟩ := fun h ↦ hc (hc2.mp h)
              simp only [hc, h1, h2, ↓reduceIte]
              ring
          have h_pair0 :
              (if (hG.edgeCut (hm.pruneEdgeMap e')).CrossesEdge ⟨s(m₁, m₂), by simp [hm.ne]⟩
                then (1 : ℝ) else 0) * x ⟨s(m₁, m₂), by simp [hm.ne]⟩ = 0 := by
            have hp0 := hG.not_crosses_edgeCut_pruneEdgeMap_pair hm e'
            change (if (hG.edgeCut (hm.pruneEdgeMap e')).Crosses m₁ m₂ then (1 : ℝ) else 0) * _ = 0
            simp [hp0]
          have hrow := congrFun hAx (hm.pruneEdgeMap e')
          simp only [Matrix.mulVec, dotProduct, cutMatrix_apply, Pi.one_apply] at hrow
          rw [sum_edgeSet_split_pair hm.ne, h_pair0, add_zero] at hrow
          linarith
        · rcases f' with ⟨f', hf'⟩; induction f' using Sym2.inductionOn with | _ p q' =>
            cases p with
            | inl a => cases q' with
              | inl b =>
                have hab : a ≠ b := by simpa using hf'
                rw [hx'_inl_inl a b hab]; exact hx0 _
              | inr u0 =>
                cases u0; rw [hx'_inl_inr a]; exact add_nonneg (hx0 _) (hx0 _)
            | inr u0 =>
              cases u0; cases q' with
              | inl b =>
                have hswap : (⟨s(.inr (), .inl b), hf'⟩ : (⊤ : SimpleGraph M').edgeSet) =
                    ⟨s(.inl b, .inr ()), by simp⟩ := Subtype.ext Sym2.eq_swap
                rw [hswap, hx'_inl_inr b]; exact add_nonneg (hx0 _) (hx0 _)
              | inr u1 => cases u1; simp at hf'
      obtain ⟨S, hS, hSc, rfl⟩ := q.exists_compl_eq
      rw [TwoCut.crosses_mk'] at hnc
      have hnc' : m₁ ∈ S ↔ m₂ ∈ S := by tauto
      let S' : Finset M' := Finset.univ.filter fun p : M' ↦
        match p with
        | .inl a => a.1 ∈ S
        | .inr () => m₁ ∈ S
      have hS'_ne : S'.Nonempty ∧ S'ᶜ.Nonempty := by
        by_cases hm1 : m₁ ∈ S
        · have hm2 : m₂ ∈ S := hnc'.mp hm1
          obtain ⟨y, hy⟩ := hSc; rw [Finset.mem_compl] at hy
          exact ⟨⟨.inr (), by simp [S', hm1]⟩,
            ⟨.inl ⟨y, fun h ↦ hy (h ▸ hm1), fun h ↦ hy (h ▸ hm2)⟩, by simp [S', hy]⟩⟩
        · have hm2 : m₂ ∉ S := fun h ↦ hm1 (hnc'.mpr h)
          obtain ⟨y, hy⟩ := hS
          exact ⟨⟨.inl ⟨y, fun h ↦ hm1 (h ▸ hy), fun h ↦ hm2 (h ▸ hy)⟩, by simp [S', hy]⟩,
            ⟨.inr (), by simp [S', hm1]⟩⟩
      let q' : TwoCut M' := TwoCut.mk' S' hS'_ne.1 hS'_ne.2
      have hq_inl_inl : ∀ a b : {m : M // m ≠ m₁ ∧ m ≠ m₂},
          q'.Crosses (.inl a) (.inl b) ↔ (TwoCut.mk' S hS hSc).Crosses a.1 b.1 := fun a b ↦ by
        simp [q', S']
      have hq_inl_m₁ : ∀ a : {m : M // m ≠ m₁ ∧ m ≠ m₂},
          q'.Crosses (.inl a) (.inr ()) ↔ (TwoCut.mk' S hS hSc).Crosses a.1 m₁ := fun a ↦ by
        simp [q', S']
      have hq_inl_m₂ : ∀ a : {m : M // m ≠ m₁ ∧ m ≠ m₂},
          q'.Crosses (.inl a) (.inr ()) ↔ (TwoCut.mk' S hS hSc).Crosses a.1 m₂ := fun a ↦ by
        simp [q', S', hnc']
      have hq_pair : ¬(TwoCut.mk' S hS hSc).Crosses m₁ m₂ := by simp [hnc']
      have hB_eq :
          (allTwoCutsMatrix M *ᵥ x) (TwoCut.mk' S hS hSc) =
            (allTwoCutsMatrix M' *ᵥ x') q' := by
        simp only [Matrix.mulVec, dotProduct, allTwoCutsMatrix_apply]
        rw [sum_edgeSet_split_pair hm.ne, sum_edgeSet_sumUnit]
        have hp0 :
            (if (TwoCut.mk' S hS hSc).CrossesEdge ⟨s(m₁, m₂), by simp [hm.ne]⟩
              then (1 : ℝ) else 0) * x ⟨s(m₁, m₂), by simp [hm.ne]⟩ = 0 := by
          change (if (TwoCut.mk' S hS hSc).Crosses m₁ m₂ then (1 : ℝ) else 0) * _ = 0
          simp [hq_pair]
        have h_inl :
            (∑ f : (⊤ : SimpleGraph {m : M // m ≠ m₁ ∧ m ≠ m₂}).edgeSet,
              (if (TwoCut.mk' S hS hSc).CrossesEdge ⟨f.1.map Subtype.val, by
                rcases f with ⟨f, hf⟩; induction f using Sym2.inductionOn with | _ a b =>
                  simp only [Sym2.map_mk] at hf ⊢
                  exact fun h ↦ hf (Subtype.ext h)⟩ then (1 : ℝ) else 0) *
                x ⟨f.1.map Subtype.val, by
                  rcases f with ⟨f, hf⟩; induction f using Sym2.inductionOn with | _ a b =>
                    simp only [Sym2.map_mk] at hf ⊢
                    exact fun h ↦ hf (Subtype.ext h)⟩) =
            ∑ f : (⊤ : SimpleGraph {m : M // m ≠ m₁ ∧ m ≠ m₂}).edgeSet,
              (if q'.CrossesEdge ⟨f.1.map Sum.inl, by
                rcases f with ⟨f, hf⟩; induction f using Sym2.inductionOn with | _ a b =>
                  simp only [Sym2.map_mk] at hf ⊢
                  exact fun h ↦ hf (Sum.inl.inj h)⟩ then (1 : ℝ) else 0) *
                x' ⟨f.1.map Sum.inl, by
                  rcases f with ⟨f, hf⟩; induction f using Sym2.inductionOn with | _ a b =>
                    simp only [Sym2.map_mk] at hf ⊢
                    exact fun h ↦ hf (Sum.inl.inj h)⟩ := by
          refine Finset.sum_congr rfl fun f _ ↦ ?_
          rcases f with ⟨f, hf⟩; induction f using Sym2.inductionOn with | _ a b =>
            have hab : a ≠ b := by simpa using hf
            have hc : (TwoCut.mk' S hS hSc).CrossesEdge ⟨s(a.1, b.1), by
                  simpa [Subtype.ext_iff] using hab⟩ ↔
                q'.CrossesEdge ⟨(s(a, b) : Sym2 _).map Sum.inl, by
                  simp only [Sym2.map_mk]
                  exact fun h ↦ hab (Sum.inl.inj h)⟩ :=
              (hq_inl_inl a b).symm
            simp only [Sym2.map_mk] at hc ⊢
            rw [hx'_inl_inl a b hab]
            by_cases h1 : (TwoCut.mk' S hS hSc).CrossesEdge
              ⟨s(a.1, b.1), by simpa [Subtype.ext_iff] using hab⟩
            · have h2 : q'.CrossesEdge ⟨s(Sum.inl a, Sum.inl b),
                fun h ↦ hab (Sum.inl.inj h)⟩ := hc.mp h1
              simp only [h1, h2, ↓reduceIte]
            · have h2 : ¬q'.CrossesEdge ⟨s(Sum.inl a, Sum.inl b),
                fun h ↦ hab (Sum.inl.inj h)⟩ := fun h ↦ h1 (hc.mpr h)
              simp only [h1, h2, ↓reduceIte]
        have h_inr :
            (∑ a : {m : M // m ≠ m₁ ∧ m ≠ m₂},
              (if (TwoCut.mk' S hS hSc).CrossesEdge ⟨s(a.1, m₁), by simp [a.2.1]⟩
                then (1 : ℝ) else 0) * x ⟨s(a.1, m₁), by simp [a.2.1]⟩) +
            (∑ a : {m : M // m ≠ m₁ ∧ m ≠ m₂},
              (if (TwoCut.mk' S hS hSc).CrossesEdge ⟨s(a.1, m₂), by simp [a.2.2]⟩
                then (1 : ℝ) else 0) * x ⟨s(a.1, m₂), by simp [a.2.2]⟩) =
            ∑ a : {m : M // m ≠ m₁ ∧ m ≠ m₂},
              (if q'.CrossesEdge ⟨s(.inl a, .inr ()), by simp⟩ then (1 : ℝ) else 0) *
                x' ⟨s(.inl a, .inr ()), by simp⟩ := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          have hc1 : (TwoCut.mk' S hS hSc).CrossesEdge ⟨s(a.1, m₁), by simp [a.2.1]⟩ ↔
              q'.CrossesEdge ⟨s(.inl a, .inr ()), by simp⟩ := (hq_inl_m₁ a).symm
          have hc2 : (TwoCut.mk' S hS hSc).CrossesEdge ⟨s(a.1, m₂), by simp [a.2.2]⟩ ↔
              q'.CrossesEdge ⟨s(.inl a, .inr ()), by simp⟩ := (hq_inl_m₂ a).symm
          rw [hx'_inl_inr a]
          by_cases hc : q'.CrossesEdge ⟨s(.inl a, .inr ()), by simp⟩
          · have h1 : (TwoCut.mk' S hS hSc).CrossesEdge ⟨s(a.1, m₁), by simp [a.2.1]⟩ :=
              hc1.mpr hc
            have h2 : (TwoCut.mk' S hS hSc).CrossesEdge ⟨s(a.1, m₂), by simp [a.2.2]⟩ :=
              hc2.mpr hc
            simp only [hc, h1, h2, ↓reduceIte]
            ring
          · have h1 : ¬(TwoCut.mk' S hS hSc).CrossesEdge ⟨s(a.1, m₁), by simp [a.2.1]⟩ :=
              fun h ↦ hc (hc1.mp h)
            have h2 : ¬(TwoCut.mk' S hS hSc).CrossesEdge ⟨s(a.1, m₂), by simp [a.2.2]⟩ :=
              fun h ↦ hc (hc2.mp h)
            simp only [hc, h1, h2, ↓reduceIte]
            ring
        rw [hp0, add_zero, add_assoc, h_inl, h_inr]
      have hih := ((mem_allTwoCutsPolytope_iff M').mp
        (mem_allTwoCutsPolytope_of_mem_treeCutPolytope_aux n hG' hcardM' hx'_mem)).1 q'
      linarith
    · push Not at hsame
      have h4 : 4 ≤ Fintype.card M := by
        by_contra hlt
        have hcard3 : Fintype.card M = 3 := by omega
        obtain ⟨S, hS, hSc, rfl⟩ := q.exists_compl_eq
        have hScard : S.card + Sᶜ.card = 3 := by
          rw [Finset.card_add_card_compl S, hcard3]
        have hex_pair : ∃ a b : M, a ≠ b ∧ ¬(TwoCut.mk' S hS hSc).Crosses a b := by
          by_cases hS2 : 2 ≤ S.card
          · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
            exact ⟨a, b, hab, by simp [ha, hb]⟩
          · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < Sᶜ.card)
            rw [Finset.mem_compl] at ha hb
            exact ⟨a, b, hab, by simp [ha, hb]⟩
        obtain ⟨a, b, hab, hnc⟩ := hex_pair
        obtain ⟨u, m₁, m₂, hm⟩ := hG.exists_moustache (by omega : 3 ≤ Fintype.card M)
        let _ := Fintype.ofFinite V
        have h_all_adj : ∀ m : M, G.Adj (ι m) u := fun m ↦ by
          obtain ⟨w, hmw, _⟩ := degree_eq_one_iff_existsUnique_adj.mp (hG.degree_eq_one_apply m)
          have hwu : w = u := by
            by_contra hwu
            have hw_leaf : w ∈ Set.range ι := by
              by_contra hw_int
              have hB_card : (Finset.univ.map ι).card = 3 := by simp [hcard3]
              have hu_mem : u ∈ (Finset.univ.map ι)ᶜ := by
                rw [Finset.mem_compl, Finset.mem_map]; rintro ⟨m', _, hm'⟩
                exact hm.notMem_range hG ⟨m', hm'⟩
              have hw_mem : w ∈ (Finset.univ.map ι)ᶜ := by
                rw [Finset.mem_compl, Finset.mem_map]; rintro ⟨m', _, hm'⟩
                exact hw_int ⟨m', hm'⟩
              have hv4 := hG.card_verts_add_two
              have hc1 : (Finset.univ.map ι)ᶜ.card = 1 := by
                have := Finset.card_add_card_compl (Finset.univ.map ι); omega
              exact hwu (Finset.card_le_one.mp hc1.le w hw_mem u hu_mem)
            obtain ⟨m', rfl⟩ := hw_leaf
            have h1 : G.degree (ι m) = 1 := hG.degree_eq_one_apply m
            have h2 : G.degree (ι m') = 1 := hG.degree_eq_one_apply m'
            have hwalk_imp :
                ∀ {x y : V} (p : G.Walk x y), y = u → x = ι m ∨ x = ι m' → False := by
              intro x y p
              induction p with
              | nil =>
                rintro rfl (rfl | rfl)
                · exact hm.notMem_range hG ⟨m, rfl⟩
                · exact hm.notMem_range hG ⟨m', rfl⟩
              | @cons x z y hxz q' ih =>
                rintro rfl (rfl | rfl)
                · obtain ⟨_, -, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp h1
                  have hz_eq : z = ι m' := (huniq z hxz).trans (huniq (ι m') hmw).symm
                  exact ih rfl (Or.inr hz_eq)
                · obtain ⟨_, -, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp h2
                  have hz_eq : z = ι m := (huniq z hxz).trans (huniq (ι m) hmw.symm).symm
                  exact ih rfl (Or.inl hz_eq)
            obtain ⟨p⟩ := hG.isTree.connected (ι m) u
            exact hwalk_imp p rfl (Or.inl rfl)
          exact hwu ▸ hmw
        have hm_ab : IsMoustache G ι u a b :=
          ⟨hab, hm.ncard_neighborSet, h_all_adj a, h_all_adj b⟩
        exact hnc (hsame u a b hm_ab)
      obtain ⟨u₁, m₁, m₁', u₂, m₂, m₂', hu_ne, hm₁, hm₂⟩ :=
        hG.exists_two_disjoint_moustaches h4
      have hdisj := hG.disjoint_pairs_of_isMoustache_ne hu_ne hm₁ hm₂
      let f₁ : (⊤ : SimpleGraph M).edgeSet := ⟨s(m₁, m₁'), by simp [hm₁.ne]⟩
      let f₂ : (⊤ : SimpleGraph M).edgeSet := ⟨s(m₂, m₂'), by simp [hm₂.ne]⟩
      have hf_ne : f₁ ≠ f₂ := fun h ↦ by
        have h' := congrArg Subtype.val h
        simp only [f₁, f₂, Sym2.eq_iff] at h'
        rcases h' with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hdisj.1 h1
        · exact hdisj.2.1 h1
      have hx_f₁ : x f₁ = 1 / 2 := moustache_pair_eq_half_of_mem_treeCutPolytope hG hx hm₁
      have hx_f₂ : x f₂ = 1 / 2 := moustache_pair_eq_half_of_mem_treeCutPolytope hG hx hm₂
      have hq_f₁ : q.CrossesEdge f₁ := hsame u₁ m₁ m₁' hm₁
      have hq_f₂ : q.CrossesEdge f₂ := hsame u₂ m₂ m₂' hm₂
      simp only [Matrix.mulVec, dotProduct, allTwoCutsMatrix_apply]
      have hle :
          (∑ f ∈ ({f₁, f₂} : Finset (⊤ : SimpleGraph M).edgeSet),
            (if q.CrossesEdge f then (1 : ℝ) else 0) * x f) ≤
          ∑ f : (⊤ : SimpleGraph M).edgeSet,
            (if q.CrossesEdge f then (1 : ℝ) else 0) * x f :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun f _ _ ↦ by
          split_ifs
          · exact mul_nonneg zero_le_one (hx0 f)
          · simp
      rw [Finset.sum_pair hf_ne] at hle
      simp only [hq_f₁, hq_f₂, ↓reduceIte, one_mul, hx_f₁, hx_f₂] at hle
      linarith

/-- **Inclusion of tree polyhedra.** For any binary tree `(G, ι)` connecting
a finite set `M`, the tree polyhedron `W_G` is contained in the all-2-cuts polyhedron `T_n`. -/
theorem treeCutPolytope_subset_allTwoCutsPolytope {M V : Type*} [Fintype M] [Finite V]
    {G : SimpleGraph V} {ι : M ↪ V} (hG : IsBinaryTree G ι) :
    treeCutPolytope hG ⊆ allTwoCutsPolytope M := by
  have h2 := hG.two_le_card
  exact fun _ hx ↦ mem_allTwoCutsPolytope_of_mem_treeCutPolytope_aux (Fintype.card M - 2) hG
    (by omega) hx

end SubsetPolytope

/-! ### Vertex Inclusion and Main Theorem -/

section MainTheorem

/-- **Extreme-point inclusion.** Every vertex (extreme point) of `W_G` is
a vertex (extreme point) of `T_n`. -/
theorem extremePoints_treeCutPolytope_subset_extremePoints_allTwoCutsPolytope {M V : Type*}
    [Fintype M] [Finite V] {G : SimpleGraph V} {ι : M ↪ V} (hG : IsBinaryTree G ι) :
    (treeCutPolytope hG).extremePoints ℝ ⊆ (allTwoCutsPolytope M).extremePoints ℝ := by
  classical
  let _ := Fintype.ofFinite V
  intro v hv
  obtain ⟨hv0, s, _, hlin, _, hzero⟩ :=
    (mem_extremePoints_isPrimalFeasible_iff (1 : G.edgeSet → ℝ) (cutMatrix_rank_eq hG) v).mp hv
  have hv_T : v ∈ allTwoCutsPolytope M := treeCutPolytope_subset_allTwoCutsPolytope hG hv.1
  rw [allTwoCutsPolytope_def, mem_extremePoints_ineqGePolyhedron_iff_slack]
  let B := allTwoCutsMatrix M
  let y : TwoCut M → ℝ := B *ᵥ v - 1
  let z : (⊤ : SimpleGraph M).edgeSet ⊕ TwoCut M → ℝ := Sum.elim v y
  have hz_mem : z ∈ slackPolyhedron B 1 := elim_mem_slackPolyhedron_of_mem hv_T
  obtain ⟨hzA, hz0⟩ := (mem_slackPolyhedron_iff.mp hz_mem)
  let s_slack : Finset ((⊤ : SimpleGraph M).edgeSet ⊕ TwoCut M) :=
    s.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
      (Finset.univ.filter fun q : TwoCut M ↦ q ∉ Set.range hG.edgeCut).map
        ⟨Sum.inr, Sum.inr_injective⟩
  have hzero_slack : ∀ idx ∉ s_slack, z idx = 0 := by
    intro idx hidx
    simp only [s_slack, Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
      true_and, not_or, not_exists, Function.Embedding.coeFn_mk] at hidx
    cases idx with
    | inl f =>
      exact hzero f fun hf ↦ hidx.1 f ⟨hf, rfl⟩
    | inr q =>
      have hq_rng : q ∈ Set.range hG.edgeCut := by
        by_contra hq_not
        exact hidx.2 q ⟨hq_not, rfl⟩
      obtain ⟨e, rfl⟩ := hq_rng
      have hrow_B : (B *ᵥ v) (hG.edgeCut e) = (cutMatrix hG *ᵥ v) e := by
        simp [B, Matrix.mulVec, dotProduct, cutMatrix_apply, allTwoCutsMatrix_apply]
      have hrow_A : (cutMatrix hG *ᵥ v) e = 1 := congrFun hv.1.mulVec_eq e
      simp [z, y, hrow_B, hrow_A]
  have hlin_slack : LinearIndependent ℝ (fun idx : s_slack ↦ (slackMatrix B).col idx.1) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc_row : ∀ q : TwoCut M,
        (∑ idx : s_slack, c idx * (slackMatrix B).col idx.1 q) = 0 := fun q ↦ by
      have h := congrFun hc q
      simpa using h
    have hc_inl : ∀ j : s,
        c ⟨.inl j.1, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨j.1, j.2, rfl⟩)⟩ = 0 := by
      have hsum_A :
          (∑ j : s,
            c ⟨.inl j.1, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨j.1, j.2, rfl⟩)⟩ •
              (cutMatrix hG).col j.1) = 0 := by
        ext e
        have hq := hc_row (hG.edgeCut e)
        let φ : s ↪ s_slack :=
          ⟨fun j ↦ ⟨.inl j.1, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨j.1, j.2, rfl⟩)⟩,
           fun a b hab ↦ Subtype.ext (Sum.inl.inj (congrArg Subtype.val hab))⟩
        have hsub_zero : ∀ idx ∈ (Finset.univ : Finset s_slack),
            idx ∉ Finset.univ.map φ → c idx * (slackMatrix B).col idx.1 (hG.edgeCut e) = 0 := by
          intro idx _ hnot
          have hmem := idx.2
          simp only [s_slack, Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
            true_and, Function.Embedding.coeFn_mk] at hmem
          rcases hmem with ⟨f, hf, hidx⟩ | ⟨q, hq_not, hidx⟩
          · exact False.elim
              (hnot (Finset.mem_map.mpr ⟨⟨f, hf⟩, Finset.mem_univ _, Subtype.ext hidx⟩))
          · have hcol0 : (slackMatrix B).col idx.1 (hG.edgeCut e) = 0 := by
              rw [← hidx]
              simp [slackMatrix_def, Matrix.fromCols_apply_inr,
                (show hG.edgeCut e ≠ q from fun h ↦ hq_not ⟨e, h⟩)]
            rw [hcol0, mul_zero]
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map φ)) hsub_zero,
          Finset.sum_map] at hq
        simp only [φ, B, slackMatrix_def, cutMatrix_apply,
          Finset.sum_apply, Pi.smul_apply, Matrix.col_apply,
          smul_eq_mul] at hq ⊢
        exact hq
      exact Fintype.linearIndependent_iff.mp hlin _ hsum_A
    intro idx
    rcases idx with ⟨idx, hidx⟩
    have hmem := hidx
    simp only [s_slack, Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
      true_and, Function.Embedding.coeFn_mk] at hmem
    rcases hmem with ⟨f, hf, hidx_eq⟩ | ⟨q, hq_not, hidx_eq⟩
    · subst hidx_eq
      exact hc_inl ⟨f, hf⟩
    · subst hidx_eq
      have hq := hc_row q
      have hsingle :
          (∑ idx' : s_slack, c idx' * (slackMatrix B).col idx'.1 q) =
            c ⟨.inr q, hidx⟩ * (slackMatrix B).col (.inr q) q := by
        refine Finset.sum_eq_single (⟨.inr q, hidx⟩ : s_slack) (fun idx' _ hne ↦ ?_) (fun hnot ↦
          False.elim (hnot (Finset.mem_univ _)))
        rcases idx' with ⟨idx', hidx'⟩
        cases idx' with
        | inl f =>
          have hmem' := hidx'
          simp only [s_slack, Finset.mem_union, Finset.mem_map,
            Function.Embedding.coeFn_mk] at hmem'
          rcases hmem' with ⟨f', hf', hf_eq⟩ | ⟨_, _, hcontra⟩
          · have hff' : f = f' := (Sum.inl.inj hf_eq).symm
            subst hff'
            have hc0 := hc_inl ⟨f, hf'⟩
            have heq_sub : (⟨.inl f, hidx'⟩ : s_slack) =
                ⟨.inl f, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨f, hf', rfl⟩)⟩ := rfl
            rw [heq_sub, hc0, zero_mul]
          · exact False.elim (Sum.inr_ne_inl hcontra)
        | inr q' =>
          have hqq' : q' ≠ q := fun h ↦ hne (Subtype.ext (congrArg Sum.inr h))
          simp [slackMatrix_def, Matrix.fromCols_apply_inr, hqq'.symm]
      rw [hsingle] at hq
      simp only [slackMatrix_def, Matrix.col_apply, Matrix.fromCols_apply_inr, Matrix.neg_apply,
        Matrix.one_apply_eq, mul_neg, mul_one, neg_eq_zero] at hq
      exact hq
  have hsum_slack : (∑ j ∈ s_slack, z j • (slackMatrix B).col j) = 1 := by
    rw [← hzA]
    ext q
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, Matrix.col_apply,
      smul_eq_mul]
    rw [← Finset.sum_subset (Finset.subset_univ s_slack) fun j _ hnot ↦ by
      rw [hzero_slack j hnot, mul_zero]]
    refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  exact mem_extremePoints_isPrimalFeasible_of_colBasis hz0 s_slack hlin_slack hsum_slack hzero_slack

/-- The union `V = ⋃_G V_G` of the vertex sets of the tree polyhedra `W_G` over all binary trees
`(G, ι)` connecting a finite set `M` (realized on the canonical vertex type
`M ⊕ Fin (Fintype.card M - 2)`). -/
def allBinaryTreesVertices (M : Type*) [Fintype M] :
    Set ((⊤ : SimpleGraph M).edgeSet → ℝ) :=
  ⋃ (G : SimpleGraph (M ⊕ Fin (Fintype.card M - 2)))
    (hG : IsBinaryTree G ⟨Sum.inl, Sum.inl_injective⟩),
    (treeCutPolytope hG).extremePoints ℝ

/-- **Main Theorem.** For any finite set `M`, the union `V = ⋃_G V_G` of
the vertex sets of the tree polyhedra `W_G` over all binary trees connecting `M` is extremal, i.e.,
`V` coincides with the extreme-point set of its convex hull `convexHull ℝ V`. -/
theorem extremePoints_convexHull_allBinaryTreesVertices (M : Type*) [Fintype M] :
    (convexHull ℝ (allBinaryTreesVertices M)).extremePoints ℝ = allBinaryTreesVertices M := by
  refine extremePoints_convexHull_eq_of_subset ?_ (convex_allTwoCutsPolytope M) ?_
  · rintro v hv
    rw [allBinaryTreesVertices, Set.mem_iUnion] at hv
    obtain ⟨G, hv⟩ := hv
    rw [Set.mem_iUnion] at hv
    obtain ⟨hG, hvG⟩ := hv
    exact treeCutPolytope_subset_allTwoCutsPolytope hG hvG.1
  · rintro v hv
    rw [allBinaryTreesVertices, Set.mem_iUnion] at hv
    obtain ⟨G, hv⟩ := hv
    rw [Set.mem_iUnion] at hv
    obtain ⟨hG, hvG⟩ := hv
    exact extremePoints_treeCutPolytope_subset_extremePoints_allTwoCutsPolytope hG hvG

private lemma mem_extremePoints_of_subsingleton_set {E : Type*} [AddCommGroup E] [Module ℝ E]
    {P : Set E} (hsub : ∀ x ∈ P, ∀ y ∈ P, x = y) {x₀ : E} (hx₀ : x₀ ∈ P) :
    x₀ ∈ P.extremePoints ℝ := by
  rw [mem_extremePoints_iff_forall_Ioo]
  exact ⟨hx₀, fun x hx y hy _ _ _ ↦ ⟨hsub x hx x₀ hx₀, hsub y hy x₀ hx₀⟩⟩

/-- Concrete non-vacuity check: for `M = Fin 2`, `allBinaryTreesVertices (Fin 2)` is nonempty and
equals `(convexHull ℝ (allBinaryTreesVertices (Fin 2))).extremePoints ℝ`. -/
theorem exists_mem_allBinaryTreesVertices_fin2 :
    (allBinaryTreesVertices (Fin 2)).Nonempty ∧
      (convexHull ℝ (allBinaryTreesVertices (Fin 2))).extremePoints ℝ =
        allBinaryTreesVertices (Fin 2) := by
  classical
  obtain ⟨G, hG⟩ := IsBinaryTree.exists_of_two_le_card (Fin 2) (by decide)
  obtain ⟨x₀, hx₀⟩ := exists_mem_treeCutPolytope hG
  have huniq : ∀ x ∈ treeCutPolytope hG, ∀ y ∈ treeCutPolytope hG, x = y := by
    intro x hx y hy
    obtain ⟨hxA, _⟩ := (mem_treeCutPolytope_iff hG).mp hx
    obtain ⟨hyA, _⟩ := (mem_treeCutPolytope_iff hG).mp hy
    obtain ⟨e₁, he₁⟩ := cutMatrix_leaf_row_dot_local hG (0 : Fin 2) x
    obtain ⟨e₂, he₂⟩ := cutMatrix_leaf_row_dot_local hG (0 : Fin 2) y
    have hsum :
        (∑ f : (⊤ : SimpleGraph (Fin 2)).edgeSet, if (0 : Fin 2) ∈ f.1 then x f else 0) =
        ∑ f : (⊤ : SimpleGraph (Fin 2)).edgeSet, if (0 : Fin 2) ∈ f.1 then y f else 0 := by
      rw [← he₁, ← he₂, congrFun hxA e₁, congrFun hyA e₂]
      rfl
    let f01 : (⊤ : SimpleGraph (Fin 2)).edgeSet := ⟨s(0, 1), by decide⟩
    have heq01 : ∀ g : (⊤ : SimpleGraph (Fin 2)).edgeSet, g = f01 := by
      intro g
      rcases g with ⟨g, hg⟩; induction g using Sym2.inductionOn with | _ u v =>
        fin_cases u <;> fin_cases v
        · simp at hg
        · exact Subtype.ext (show s(_, _) = s(0, 1) by decide)
        · exact Subtype.ext (show s(_, _) = s(0, 1) by decide)
        · simp at hg
    have h1 : (∑ g : (⊤ : SimpleGraph (Fin 2)).edgeSet,
        if (0 : Fin 2) ∈ g.1 then x g else 0) = x f01 := by
      rw [← Finset.sum_subset (Finset.subset_univ ({f01} : Finset _))]
      · simp [f01]
      · intro g _ hnot
        exact False.elim (hnot (Finset.mem_singleton.mpr (heq01 g)))
    have h2 : (∑ g : (⊤ : SimpleGraph (Fin 2)).edgeSet,
        if (0 : Fin 2) ∈ g.1 then y g else 0) = y f01 := by
      rw [← Finset.sum_subset (Finset.subset_univ ({f01} : Finset _))]
      · simp [f01]
      · intro g _ hnot
        exact False.elim (hnot (Finset.mem_singleton.mpr (heq01 g)))
    ext f
    rw [heq01 f, ← h1, ← h2, hsum]
  have hx_ext : x₀ ∈ (treeCutPolytope hG).extremePoints ℝ :=
    mem_extremePoints_of_subsingleton_set huniq hx₀
  refine ⟨⟨x₀, ?_⟩, extremePoints_convexHull_allBinaryTreesVertices (Fin 2)⟩
  rw [allBinaryTreesVertices, Set.mem_iUnion]
  refine ⟨G, ?_⟩
  rw [Set.mem_iUnion]
  exact ⟨hG, hx_ext⟩

/-- Concrete non-vacuity check: for `M = Fin 3`, `allBinaryTreesVertices (Fin 3)` is nonempty and
equals `(convexHull ℝ (allBinaryTreesVertices (Fin 3))).extremePoints ℝ`. -/
theorem exists_mem_allBinaryTreesVertices_fin3 :
    (allBinaryTreesVertices (Fin 3)).Nonempty ∧
      (convexHull ℝ (allBinaryTreesVertices (Fin 3))).extremePoints ℝ =
        allBinaryTreesVertices (Fin 3) := by
  classical
  obtain ⟨G, hG⟩ := IsBinaryTree.exists_of_two_le_card (Fin 3) (by decide)
  obtain ⟨x₀, hx₀⟩ := exists_mem_treeCutPolytope hG
  have hval : ∀ x ∈ treeCutPolytope hG, ∀ f : (⊤ : SimpleGraph (Fin 3)).edgeSet, x f = 1 / 2 := by
    intro x hx
    obtain ⟨hxA, _⟩ := (mem_treeCutPolytope_iff hG).mp hx
    have hrow : ∀ m : Fin 3,
        (∑ g : (⊤ : SimpleGraph (Fin 3)).edgeSet, if m ∈ g.1 then x g else 0) = 1 := fun m ↦ by
      obtain ⟨e, he⟩ := cutMatrix_leaf_row_dot_local hG m x
      rw [← he, congrFun hxA e, Pi.one_apply]
    let f01 : (⊤ : SimpleGraph (Fin 3)).edgeSet := ⟨s(0, 1), by decide⟩
    let f02 : (⊤ : SimpleGraph (Fin 3)).edgeSet := ⟨s(0, 2), by decide⟩
    let f12 : (⊤ : SimpleGraph (Fin 3)).edgeSet := ⟨s(1, 2), by decide⟩
    have hr0 := hrow 0
    have hr1 := hrow 1
    have hr2 := hrow 2
    have hs0 : (∑ g : (⊤ : SimpleGraph (Fin 3)).edgeSet, if (0 : Fin 3) ∈ g.1 then x g else 0) =
        x f01 + x f02 := by
      rw [← Finset.sum_subset (Finset.subset_univ ({f01, f02} : Finset _))]
      · rw [Finset.sum_pair (by decide)]
        simp [f01, f02]
      · intro g _ hnot
        simp only [Finset.mem_insert, Finset.mem_singleton] at hnot
        rcases g with ⟨g, hg⟩; induction g using Sym2.inductionOn with | _ u v =>
          fin_cases u <;> fin_cases v
          · simp at hg
          · exact False.elim (hnot (Or.inl (Subtype.ext (show s(_, _) = s(0, 1) by decide))))
          · exact False.elim (hnot (Or.inr (Subtype.ext (show s(_, _) = s(0, 2) by decide))))
          · exact False.elim (hnot (Or.inl (Subtype.ext (show s(_, _) = s(0, 1) by decide))))
          · simp at hg
          · simp
          · exact False.elim (hnot (Or.inr (Subtype.ext (show s(_, _) = s(0, 2) by decide))))
          · simp
          · simp at hg
    have hs1 : (∑ g : (⊤ : SimpleGraph (Fin 3)).edgeSet, if (1 : Fin 3) ∈ g.1 then x g else 0) =
        x f01 + x f12 := by
      rw [← Finset.sum_subset (Finset.subset_univ ({f01, f12} : Finset _))]
      · rw [Finset.sum_pair (by decide)]
        simp [f01, f12]
      · intro g _ hnot
        simp only [Finset.mem_insert, Finset.mem_singleton] at hnot
        rcases g with ⟨g, hg⟩; induction g using Sym2.inductionOn with | _ u v =>
          fin_cases u <;> fin_cases v
          · simp at hg
          · exact False.elim (hnot (Or.inl (Subtype.ext (show s(_, _) = s(0, 1) by decide))))
          · simp
          · exact False.elim (hnot (Or.inl (Subtype.ext (show s(_, _) = s(0, 1) by decide))))
          · simp at hg
          · exact False.elim (hnot (Or.inr (Subtype.ext (show s(_, _) = s(1, 2) by decide))))
          · simp
          · exact False.elim (hnot (Or.inr (Subtype.ext (show s(_, _) = s(1, 2) by decide))))
          · simp at hg
    have hs2 : (∑ g : (⊤ : SimpleGraph (Fin 3)).edgeSet, if (2 : Fin 3) ∈ g.1 then x g else 0) =
        x f02 + x f12 := by
      rw [← Finset.sum_subset (Finset.subset_univ ({f02, f12} : Finset _))]
      · rw [Finset.sum_pair (by decide)]
        simp [f02, f12]
      · intro g _ hnot
        simp only [Finset.mem_insert, Finset.mem_singleton] at hnot
        rcases g with ⟨g, hg⟩; induction g using Sym2.inductionOn with | _ u v =>
          fin_cases u <;> fin_cases v
          · simp at hg
          · simp
          · exact False.elim (hnot (Or.inl (Subtype.ext (show s(_, _) = s(0, 2) by decide))))
          · simp
          · simp at hg
          · exact False.elim (hnot (Or.inr (Subtype.ext (show s(_, _) = s(1, 2) by decide))))
          · exact False.elim (hnot (Or.inl (Subtype.ext (show s(_, _) = s(0, 2) by decide))))
          · exact False.elim (hnot (Or.inr (Subtype.ext (show s(_, _) = s(1, 2) by decide))))
          · simp at hg
    rw [hs0] at hr0; rw [hs1] at hr1; rw [hs2] at hr2
    intro f
    rcases f with ⟨f, hf⟩; induction f using Sym2.inductionOn with | _ u v =>
      fin_cases u <;> fin_cases v
      · simp at hf
      · have h : (⟨s(_, _), hf⟩ : (⊤ : SimpleGraph (Fin 3)).edgeSet) = f01 :=
          Subtype.ext (show s(_, _) = s(0, 1) by decide)
        rw [h]; linarith
      · have h : (⟨s(_, _), hf⟩ : (⊤ : SimpleGraph (Fin 3)).edgeSet) = f02 :=
          Subtype.ext (show s(_, _) = s(0, 2) by decide)
        rw [h]; linarith
      · have h : (⟨s(_, _), hf⟩ : (⊤ : SimpleGraph (Fin 3)).edgeSet) = f01 :=
          Subtype.ext (show s(_, _) = s(0, 1) by decide)
        rw [h]; linarith
      · simp at hf
      · have h : (⟨s(_, _), hf⟩ : (⊤ : SimpleGraph (Fin 3)).edgeSet) = f12 :=
          Subtype.ext (show s(_, _) = s(1, 2) by decide)
        rw [h]; linarith
      · have h : (⟨s(_, _), hf⟩ : (⊤ : SimpleGraph (Fin 3)).edgeSet) = f02 :=
          Subtype.ext (show s(_, _) = s(0, 2) by decide)
        rw [h]; linarith
      · have h : (⟨s(_, _), hf⟩ : (⊤ : SimpleGraph (Fin 3)).edgeSet) = f12 :=
          Subtype.ext (show s(_, _) = s(1, 2) by decide)
        rw [h]; linarith
      · simp at hf
  have hx_ext : x₀ ∈ (treeCutPolytope hG).extremePoints ℝ :=
    mem_extremePoints_of_subsingleton_set
      (fun x hx y hy ↦ funext fun f ↦ (hval x hx f).trans (hval y hy f).symm) hx₀
  refine ⟨⟨x₀, ?_⟩, extremePoints_convexHull_allBinaryTreesVertices (Fin 3)⟩
  rw [allBinaryTreesVertices, Set.mem_iUnion]
  refine ⟨G, ?_⟩
  rw [Set.mem_iUnion]
  exact ⟨hG, hx_ext⟩

end MainTheorem

end Papers.arxiv_2607_27211
