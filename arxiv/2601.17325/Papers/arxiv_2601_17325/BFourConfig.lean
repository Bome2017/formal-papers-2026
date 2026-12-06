module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajat Adak, Pragya Verma, "Bounds on Linear
   Turán Number for Trees", arXiv:2601.17325 (arXiv:2601.17325v4),
   https://arxiv.org/abs/2601.17325. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Hypergraph.LinearBerge
public import PaperLib.Combinatorics.Hypergraph.LooseForest
import PaperLib.Combinatorics.Hypergraph.LinearTuran

/-!
# Four-Edge Hypertree Configuration `B_4^r` (`arXiv:2601.17325v4`)

This module formalizes the `5`-vertex, `4`-edge tree $B_4$ obtained by attaching a pendant edge
to a leaf of the `3`-star $S_3$, its `r`-uniform expansion $B_4^r$ (`bFourHypergraph`, depicted on
the left of Figure 1 in `arXiv:2601.17325v4`), its linearity and loose hypertree properties, and
its subhypergraph embedding characterization inside linear `r`-uniform host hypergraphs, proved
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2601_17325.bFourGraph`, `Papers.arxiv_2601_17325.card_edgeSet_bFourGraph`,
  `Papers.arxiv_2601_17325.connected_bFourGraph`, `Papers.arxiv_2601_17325.isTree_bFourGraph`
- `Papers.arxiv_2601_17325.bFourHypergraph`,
  `Papers.arxiv_2601_17325.isLinear_bFourHypergraph`,
  `Papers.arxiv_2601_17325.isLooseHypertree_bFourHypergraph`,
  `Papers.arxiv_2601_17325.card_edges_bFourHypergraph`,
  `Papers.arxiv_2601_17325.embeds_bFourHypergraph_iff`

## Source correspondence

- `main.tex` (`arXiv:2601.17325v4`):
  - Section 1.2 (lines 111–143 and Figure 1 left, configuration $B_4^r$): `bFourGraph`,
    `isTree_bFourGraph`, `bFourHypergraph`, `isLinear_bFourHypergraph`,
    `isLooseHypertree_bFourHypergraph`, `card_edges_bFourHypergraph`,
    `embeds_bFourHypergraph_iff`.
-/

public section

namespace Papers.arxiv_2601_17325

open Finset SimpleGraph TauCeti TauCeti.UniformHypergraph

/-- The `5`-vertex, `4`-edge tree `B_4` obtained by attaching a pendant edge `{3, 4}` to the leaf
`3` of the `3`-star centered at `0` on `{0, 1, 2, 3}`. -/
@[expose]
def bFourGraph : SimpleGraph (Fin 5) where
  Adj i j :=
    s(i, j) = s(0, 1) ∨ s(i, j) = s(0, 2) ∨ s(i, j) = s(0, 3) ∨ s(i, j) = s(3, 4)
  symm := ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩
  loopless := ⟨fun i h ↦ by fin_cases i <;> simp at h⟩

/-- Decidability of adjacency in `bFourGraph`. -/
instance instDecidableRelBFourGraphAdj : DecidableRel bFourGraph.Adj := fun i j ↦
  inferInstanceAs (Decidable
    (s(i, j) = s(0, 1) ∨ s(i, j) = s(0, 2) ∨ s(i, j) = s(0, 3) ∨ s(i, j) = s(3, 4)))

@[simp]
lemma bFourGraph_adj_iff {i j : Fin 5} :
    bFourGraph.Adj i j ↔
      s(i, j) = s(0, 1) ∨ s(i, j) = s(0, 2) ∨ s(i, j) = s(0, 3) ∨ s(i, j) = s(3, 4) := by
  rfl

private lemma bFourGraph_adj_0_1 : bFourGraph.Adj 0 1 := Or.inl rfl
private lemma bFourGraph_adj_0_2 : bFourGraph.Adj 0 2 := Or.inr (Or.inl rfl)
private lemma bFourGraph_adj_0_3 : bFourGraph.Adj 0 3 := Or.inr (Or.inr (Or.inl rfl))
private lemma bFourGraph_adj_3_4 : bFourGraph.Adj 3 4 := Or.inr (Or.inr (Or.inr rfl))

/-- `bFourGraph` has `4` edges. -/
theorem card_edgeSet_bFourGraph : Fintype.card bFourGraph.edgeSet = 4 := by
  let e : Fin 4 → bFourGraph.edgeSet := fun i ↦ match i with
    | 0 => ⟨s(0, 1), bFourGraph.mem_edgeSet.mpr bFourGraph_adj_0_1⟩
    | 1 => ⟨s(0, 2), bFourGraph.mem_edgeSet.mpr bFourGraph_adj_0_2⟩
    | 2 => ⟨s(0, 3), bFourGraph.mem_edgeSet.mpr bFourGraph_adj_0_3⟩
    | 3 => ⟨s(3, 4), bFourGraph.mem_edgeSet.mpr bFourGraph_adj_3_4⟩
  refine (Fintype.card_of_bijective (f := e) ⟨?_, ?_⟩).symm.trans (Fintype.card_fin 4)
  · intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [e]
  · rintro ⟨s, hs⟩
    refine Sym2.ind (fun u v huv ↦ ?_) s hs
    rcases bFourGraph_adj_iff.mp (bFourGraph.mem_edgeSet.mp huv) with h | h | h | h
    · exact ⟨0, Subtype.ext h.symm⟩
    · exact ⟨1, Subtype.ext h.symm⟩
    · exact ⟨2, Subtype.ext h.symm⟩
    · exact ⟨3, Subtype.ext h.symm⟩

/-- `bFourGraph` is connected. -/
theorem connected_bFourGraph : bFourGraph.Connected := by
  refine Connected.mk fun u v ↦ ?_
  have h0 : ∀ w : Fin 5, bFourGraph.Reachable 0 w := by
    intro w
    fin_cases w
    · exact Reachable.refl 0
    · exact bFourGraph_adj_0_1.reachable
    · exact bFourGraph_adj_0_2.reachable
    · exact bFourGraph_adj_0_3.reachable
    · exact bFourGraph_adj_0_3.reachable.trans bFourGraph_adj_3_4.reachable
  exact (h0 u).symm.trans (h0 v)

/-- `bFourGraph` is a tree. -/
theorem isTree_bFourGraph : bFourGraph.IsTree := by
  rw [isTree_iff_connected_and_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_fin, card_edgeSet_bFourGraph]
  exact ⟨connected_bFourGraph, rfl⟩

private lemma expansion_inl_mem_iff {W : Type*} [DecidableEq W] {F : SimpleGraph W} {r : ℕ}
    {e : F.edgeSet} {w : W} :
    (Sum.inl w : W ⊕ F.edgeSet × Fin (r - 2)) ∈
        (e.1.toFinset.map Function.Embedding.inl ∪
          univ.map ⟨fun i : Fin (r - 2) ↦ Sum.inr (e, i),
            fun _ _ h ↦ (Prod.ext_iff.mp (Sum.inr.inj h)).2⟩) ↔
      w ∈ e.1 := by
  simp

private lemma expansion_inr_mem_iff {W : Type*} [DecidableEq W] {F : SimpleGraph W} {r : ℕ}
    {e e' : F.edgeSet} {i : Fin (r - 2)} :
    (Sum.inr (e', i) : W ⊕ F.edgeSet × Fin (r - 2)) ∈
        (e.1.toFinset.map Function.Embedding.inl ∪
          univ.map ⟨fun j : Fin (r - 2) ↦ Sum.inr (e, j),
            fun _ _ h ↦ (Prod.ext_iff.mp (Sum.inr.inj h)).2⟩) ↔
      e' = e := by
  rw [mem_union, mem_map, mem_map]
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inr ⟨i, mem_univ i, h ▸ rfl⟩⟩
  rcases h with ⟨_, _, hw⟩ | ⟨_, _, hj⟩
  · exact nomatch hw
  · exact (Prod.ext_iff.mp (Sum.inr.inj hj)).1.symm

/-- The `r`-uniform expansion $B_4^r$ (`2 ≤ r`) of `bFourGraph`. -/
def bFourHypergraph (r : ℕ) (hr : 2 ≤ r) :
    UniformHypergraph r (Fin 5 ⊕ bFourGraph.edgeSet × Fin (r - 2)) :=
  expansionHypergraph bFourGraph r hr

lemma bFourHypergraph_def (r : ℕ) (hr : 2 ≤ r) :
    bFourHypergraph r hr = expansionHypergraph bFourGraph r hr := by
  rfl

/-- `bFourHypergraph r hr` is linear. -/
theorem isLinear_bFourHypergraph (r : ℕ) (hr : 2 ≤ r) : (bFourHypergraph r hr).IsLinear := by
  rw [bFourHypergraph_def]
  exact isLinear_expansionHypergraph _ r hr

/-- `bFourHypergraph r hr` is a loose hypertree. -/
theorem isLooseHypertree_bFourHypergraph (r : ℕ) (hr : 2 ≤ r) :
    (bFourHypergraph r hr).IsLooseHypertree := by
  rw [bFourHypergraph_def]
  exact isLooseHypertree_expansionHypergraph isTree_bFourGraph

@[simp]
theorem card_edges_bFourHypergraph (r : ℕ) (hr : 2 ≤ r) :
    #(bFourHypergraph r hr).edges = 4 := by
  rw [bFourHypergraph_def, card_edges_expansionHypergraph, card_edgeSet_bFourGraph]

/-- In a linear `r`-uniform hypergraph `H` (`2 ≤ r`), `bFourHypergraph r hr` embeds into `H` if
and only if `H` contains three pairwise distinct hyperedges `e₁, e₂, e₃` sharing a common vertex
`v` together with a fourth hyperedge `f` disjoint from `e₁` and `e₂` and intersecting `e₃`. -/
theorem embeds_bFourHypergraph_iff {V : Type*} [DecidableEq V] {r : ℕ} (hr : 2 ≤ r)
    {H : UniformHypergraph r V} (hH : H.IsLinear) :
    (bFourHypergraph r hr).Embeds H ↔
      ∃ e₁ ∈ H.edges, ∃ e₂ ∈ H.edges, ∃ e₃ ∈ H.edges, ∃ f ∈ H.edges,
        e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧ e₂ ≠ e₃ ∧
        (∃ v : V, v ∈ e₁ ∧ v ∈ e₂ ∧ v ∈ e₃) ∧
        Disjoint e₁ f ∧ Disjoint e₂ f ∧ (e₃ ∩ f).Nonempty := by
  rw [bFourHypergraph_def]
  let B := bFourGraph
  let s01 : B.edgeSet := ⟨s(0, 1), B.mem_edgeSet.mpr (by rw [bFourGraph_adj_iff]; simp)⟩
  let s02 : B.edgeSet := ⟨s(0, 2), B.mem_edgeSet.mpr (by rw [bFourGraph_adj_iff]; simp)⟩
  let s03 : B.edgeSet := ⟨s(0, 3), B.mem_edgeSet.mpr (by rw [bFourGraph_adj_iff]; simp)⟩
  let s34 : B.edgeSet := ⟨s(3, 4), B.mem_edgeSet.mpr (by rw [bFourGraph_adj_iff]; simp)⟩
  have hB_cases : ∀ e : B.edgeSet, e = s01 ∨ e = s02 ∨ e = s03 ∨ e = s34 := by
    rintro ⟨s, hs⟩
    refine Sym2.ind (fun a b hab ↦ ?_) s hs
    rcases bFourGraph_adj_iff.mp (B.mem_edgeSet.mp hab) with h | h | h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Or.inl (Subtype.ext h))
    · exact Or.inr (Or.inr (Or.inl (Subtype.ext h)))
    · exact Or.inr (Or.inr (Or.inr (Subtype.ext h)))
  constructor
  · intro hemb
    rcases embeds_iff.mp hemb with ⟨φ, hφ⟩
    rcases isEmbed_iff.mp hφ with ⟨hφinj, hφhom⟩
    let E01 : Finset (Fin 5 ⊕ B.edgeSet × Fin (r - 2)) :=
      s01.1.toFinset.map Function.Embedding.inl ∪
        univ.map ⟨fun i : Fin (r - 2) ↦ Sum.inr (s01, i),
          fun _ _ h ↦ (Prod.ext_iff.mp (Sum.inr.inj h)).2⟩
    let E02 : Finset (Fin 5 ⊕ B.edgeSet × Fin (r - 2)) :=
      s02.1.toFinset.map Function.Embedding.inl ∪
        univ.map ⟨fun i : Fin (r - 2) ↦ Sum.inr (s02, i),
          fun _ _ h ↦ (Prod.ext_iff.mp (Sum.inr.inj h)).2⟩
    let E03 : Finset (Fin 5 ⊕ B.edgeSet × Fin (r - 2)) :=
      s03.1.toFinset.map Function.Embedding.inl ∪
        univ.map ⟨fun i : Fin (r - 2) ↦ Sum.inr (s03, i),
          fun _ _ h ↦ (Prod.ext_iff.mp (Sum.inr.inj h)).2⟩
    let E34 : Finset (Fin 5 ⊕ B.edgeSet × Fin (r - 2)) :=
      s34.1.toFinset.map Function.Embedding.inl ∪
        univ.map ⟨fun i : Fin (r - 2) ↦ Sum.inr (s34, i),
          fun _ _ h ↦ (Prod.ext_iff.mp (Sum.inr.inj h)).2⟩
    have hE01 : E01.image φ ∈ H.edges := (isHom_iff.mp hφhom) E01
      (mem_edges_expansionHypergraph_iff.mpr ⟨s01, rfl⟩)
    have hE02 : E02.image φ ∈ H.edges := (isHom_iff.mp hφhom) E02
      (mem_edges_expansionHypergraph_iff.mpr ⟨s02, rfl⟩)
    have hE03 : E03.image φ ∈ H.edges := (isHom_iff.mp hφhom) E03
      (mem_edges_expansionHypergraph_iff.mpr ⟨s03, rfl⟩)
    have hE34 : E34.image φ ∈ H.edges := (isHom_iff.mp hφhom) E34
      (mem_edges_expansionHypergraph_iff.mpr ⟨s34, rfl⟩)
    have hdisj_img : ∀ (a b : B.edgeSet) (A C : Finset (Fin 5 ⊕ B.edgeSet × Fin (r - 2))),
        a ≠ b → (∀ x : Fin 5, ¬ (x ∈ a.1 ∧ x ∈ b.1)) →
        A = a.1.toFinset.map Function.Embedding.inl ∪
          univ.map ⟨fun i : Fin (r - 2) ↦ Sum.inr (a, i),
            fun _ _ h ↦ (Prod.ext_iff.mp (Sum.inr.inj h)).2⟩ →
        C = b.1.toFinset.map Function.Embedding.inl ∪
          univ.map ⟨fun i : Fin (r - 2) ↦ Sum.inr (b, i),
            fun _ _ h ↦ (Prod.ext_iff.mp (Sum.inr.inj h)).2⟩ →
        Disjoint (A.image φ) (C.image φ) := by
      intro a b A C hab hno rfl rfl
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      rcases mem_image.mp hy1 with ⟨z₁, hz₁, rfl⟩
      rcases mem_image.mp hy2 with ⟨z₂, hz₂, hfz⟩
      obtain hzeq : z₂ = z₁ := hφinj hfz
      subst hzeq
      cases z₂ with
      | inl x =>
          exact hno x ⟨expansion_inl_mem_iff.mp hz₁, expansion_inl_mem_iff.mp hz₂⟩
      | inr p =>
          exact hab ((expansion_inr_mem_iff.mp hz₁).symm.trans
            (expansion_inr_mem_iff.mp hz₂))
    refine ⟨E01.image φ, hE01, E02.image φ, hE02, E03.image φ, hE03, E34.image φ, hE34,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hEq
      have hm : φ (Sum.inl 1) ∈ E02.image φ := by
        rw [← hEq]
        exact mem_image_of_mem φ (expansion_inl_mem_iff.mpr (by simp [s01]))
      rcases mem_image.mp hm with ⟨z, hz, hfz⟩
      obtain rfl := hφinj hfz
      have hz1 : (1 : Fin 5) ∈ s02.1 := expansion_inl_mem_iff.mp hz
      simp [s02] at hz1
    · intro hEq
      have hm : φ (Sum.inl 1) ∈ E03.image φ := by
        rw [← hEq]
        exact mem_image_of_mem φ (expansion_inl_mem_iff.mpr (by simp [s01]))
      rcases mem_image.mp hm with ⟨z, hz, hfz⟩
      obtain rfl := hφinj hfz
      have hz1 : (1 : Fin 5) ∈ s03.1 := expansion_inl_mem_iff.mp hz
      simp [s03] at hz1
    · intro hEq
      have hm : φ (Sum.inl 2) ∈ E03.image φ := by
        rw [← hEq]
        exact mem_image_of_mem φ (expansion_inl_mem_iff.mpr (by simp [s02]))
      rcases mem_image.mp hm with ⟨z, hz, hfz⟩
      obtain rfl := hφinj hfz
      have hz2 : (2 : Fin 5) ∈ s03.1 := expansion_inl_mem_iff.mp hz
      simp [s03] at hz2
    · refine ⟨φ (Sum.inl 0),
        mem_image_of_mem φ (expansion_inl_mem_iff.mpr (by simp [s01])),
        mem_image_of_mem φ (expansion_inl_mem_iff.mpr (by simp [s02])),
        mem_image_of_mem φ (expansion_inl_mem_iff.mpr (by simp [s03]))⟩
    · exact hdisj_img s01 s34 E01 E34 (by decide)
        (fun x hx ↦ by fin_cases x <;> simp [s01, s34] at hx) rfl rfl
    · exact hdisj_img s02 s34 E02 E34 (by decide)
        (fun x hx ↦ by fin_cases x <;> simp [s02, s34] at hx) rfl rfl
    · exact ⟨φ (Sum.inl 3), mem_inter.mpr
        ⟨mem_image_of_mem φ (expansion_inl_mem_iff.mpr (by simp [s03])),
          mem_image_of_mem φ (expansion_inl_mem_iff.mpr (by simp [s34]))⟩⟩
  · rintro ⟨e₁, he₁, e₂, he₂, e₃, he₃, f, hf,
      h12, h13, h23, ⟨v, hv1, hv2, hv3⟩, hdisj1, hdisj2, u, hu⟩
    rcases mem_inter.mp hu with ⟨hue3, huf⟩
    have hvf : v ∉ f := Finset.disjoint_left.mp hdisj1 hv1
    have huv : u ≠ v := fun hEq ↦ hvf (hEq ▸ huf)
    have hf_ne_e3 : f ≠ e₃ := fun hEq ↦ hvf (hEq ▸ hv3)
    have hinter_e3_f : e₃ ∩ f = {u} := by
      apply eq_singleton_iff_unique_mem.mpr
      refine ⟨mem_inter.mpr ⟨hue3, huf⟩, fun w hw ↦ ?_⟩
      exact card_le_one.mp (hH.card_inter_le_one he₃ hf hf_ne_e3.symm) w hw u
        (mem_inter.mpr ⟨hue3, huf⟩)
    have hdisj_star : ∀ {a b : Finset V}, a ∈ H.edges → b ∈ H.edges → a ≠ b →
        v ∈ a → v ∈ b → Disjoint (a.erase v) (b.erase v) := by
      intro a b ha hb hab hva hvb
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have hxv : x ≠ v := (mem_erase.mp hx1).1
      exact hab (hH.eq_of_pair_subset ha hb hxv.symm
        hva (mem_erase.mp hx1).2 hvb (mem_erase.mp hx2).2)
    have hd12 : Disjoint (e₁.erase v) (e₂.erase v) := hdisj_star he₁ he₂ h12 hv1 hv2
    have hd13 : Disjoint (e₁.erase v) (e₃.erase v) := hdisj_star he₁ he₃ h13 hv1 hv3
    have hd23 : Disjoint (e₂.erase v) (e₃.erase v) := hdisj_star he₂ he₃ h23 hv2 hv3
    have hc1 : #(e₁.erase v) = r - 1 := by rw [card_erase_of_mem hv1, H.edge_card e₁ he₁]
    have hc2 : #(e₂.erase v) = r - 1 := by rw [card_erase_of_mem hv2, H.edge_card e₂ he₂]
    have hc3 : #(e₃.erase v) = r - 1 := by rw [card_erase_of_mem hv3, H.edge_card e₃ he₃]
    have hcf : #(f.erase u) = r - 1 := by rw [card_erase_of_mem huf, H.edge_card f hf]
    obtain ⟨w₁, hw₁⟩ := card_pos.mp (by omega : 0 < #(e₁.erase v))
    obtain ⟨w₂, hw₂⟩ := card_pos.mp (by omega : 0 < #(e₂.erase v))
    obtain ⟨w₄, hw₄⟩ := card_pos.mp (by omega : 0 < #(f.erase u))
    have hc_r1 : Fintype.card (Fin (r - 2)) = Fintype.card ↥((e₁.erase v).erase w₁) := by
      rw [Fintype.card_fin, Fintype.card_coe, card_erase_of_mem hw₁, hc1]; omega
    have hc_r2 : Fintype.card (Fin (r - 2)) = Fintype.card ↥((e₂.erase v).erase w₂) := by
      rw [Fintype.card_fin, Fintype.card_coe, card_erase_of_mem hw₂, hc2]; omega
    have hue3' : u ∈ e₃.erase v := mem_erase.mpr ⟨huv, hue3⟩
    have hc_r3 : Fintype.card (Fin (r - 2)) = Fintype.card ↥((e₃.erase v).erase u) := by
      rw [Fintype.card_fin, Fintype.card_coe, card_erase_of_mem hue3', hc3]; omega
    have hc_r4 : Fintype.card (Fin (r - 2)) = Fintype.card ↥((f.erase u).erase w₄) := by
      rw [Fintype.card_fin, Fintype.card_coe, card_erase_of_mem hw₄, hcf]; omega
    let ψ₁ : Fin (r - 2) ≃ ↥((e₁.erase v).erase w₁) := Fintype.equivOfCardEq hc_r1
    let ψ₂ : Fin (r - 2) ≃ ↥((e₂.erase v).erase w₂) := Fintype.equivOfCardEq hc_r2
    let ψ₃ : Fin (r - 2) ≃ ↥((e₃.erase v).erase u) := Fintype.equivOfCardEq hc_r3
    let ψ₄ : Fin (r - 2) ≃ ↥((f.erase u).erase w₄) := Fintype.equivOfCardEq hc_r4
    let φInl : Fin 5 → V := fun x ↦ match x with
      | 0 => v | 1 => w₁ | 2 => w₂ | 3 => u | 4 => w₄
    let φInr : B.edgeSet × Fin (r - 2) → V := fun p ↦
      if p.1 = s01 then (ψ₁ p.2).1
      else if p.1 = s02 then (ψ₂ p.2).1
      else if p.1 = s03 then (ψ₃ p.2).1
      else (ψ₄ p.2).1
    let φ : Fin 5 ⊕ B.edgeSet × Fin (r - 2) → V := Sum.elim φInl φInr
    have hs12 : s02 ≠ s01 := by decide
    have hs13 : s03 ≠ s01 := by decide
    have hs23 : s03 ≠ s02 := by decide
    have hs14 : s34 ≠ s01 := by decide
    have hs24 : s34 ≠ s02 := by decide
    have hs34 : s34 ≠ s03 := by decide
    have hw₁_e1 : w₁ ∈ e₁.erase v := hw₁
    have hw₂_e2 : w₂ ∈ e₂.erase v := hw₂
    have hw₄_f : w₄ ∈ f.erase u := hw₄
    have hv_not_f : v ∉ f.erase u := fun hm ↦ hvf (mem_erase.mp hm).2
    have hu_not_e1 : u ∉ e₁.erase v := fun hm ↦
      Finset.disjoint_left.mp hdisj1 (mem_erase.mp hm).2 huf
    have hu_not_e2 : u ∉ e₂.erase v := fun hm ↦
      Finset.disjoint_left.mp hdisj2 (mem_erase.mp hm).2 huf
    have e3u_disj_f : Disjoint ((e₃.erase v).erase u) (f.erase u) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have hxi : x ∈ e₃ ∩ f := mem_inter.mpr
        ⟨(mem_erase.mp (mem_erase.mp hx1).2).2, (mem_erase.mp hx2).2⟩
      rw [hinter_e3_f, mem_singleton] at hxi
      exact (mem_erase.mp hx1).1 hxi
    have e1_disj_f : Disjoint (e₁.erase v) (f.erase u) :=
      hdisj1.mono (Finset.erase_subset v e₁) (Finset.erase_subset u f)
    have e2_disj_f : Disjoint (e₂.erase v) (f.erase u) :=
      hdisj2.mono (Finset.erase_subset v e₂) (Finset.erase_subset u f)
    have e3u_disj_e1 : Disjoint (e₁.erase v) ((e₃.erase v).erase u) :=
      hd13.mono_right (Finset.erase_subset u (e₃.erase v))
    have e3u_disj_e2 : Disjoint (e₂.erase v) ((e₃.erase v).erase u) :=
      hd23.mono_right (Finset.erase_subset u (e₃.erase v))
    let bucket : Fin 5 ⊕ B.edgeSet × Fin (r - 2) → Fin 6 := fun z ↦ match z with
      | Sum.inl 0 => 0
      | Sum.inl 1 => 1
      | Sum.inl 2 => 2
      | Sum.inl 3 => 3
      | Sum.inl 4 => 5
      | Sum.inr (e, _) =>
          if e = s01 then 1 else if e = s02 then 2 else if e = s03 then 4 else 5
    have hbucket_mem : ∀ z,
        ((bucket z).1 = 0 → φ z = v) ∧
        ((bucket z).1 = 1 → φ z ∈ e₁.erase v) ∧
        ((bucket z).1 = 2 → φ z ∈ e₂.erase v) ∧
        ((bucket z).1 = 3 → φ z = u) ∧
        ((bucket z).1 = 4 → φ z ∈ (e₃.erase v).erase u) ∧
        ((bucket z).1 = 5 → φ z ∈ f.erase u) := by
      intro z
      rcases z with x | ⟨e, i⟩
      · fin_cases x <;>
          simp [bucket, φ, φInl, hw₁_e1, hw₂_e2, hw₄_f]
      · rcases hB_cases e with rfl | rfl | rfl | rfl
        · simp [bucket, φ, φInr, (mem_erase.mp (ψ₁ i).2).2]
        · simp [bucket, φ, φInr, hs12, (mem_erase.mp (ψ₂ i).2).2]
        · simp [bucket, φ, φInr, hs13, hs23, (ψ₃ i).2]
        · simp [bucket, φ, φInr, hs14, hs24, hs34, (mem_erase.mp (ψ₄ i).2).2]
    have hbucket_eq : ∀ z₁ z₂, φ z₁ = φ z₂ → bucket z₁ = bucket z₂ := by
      intro z₁ z₂ hEq
      have hdisj_b : ∀ {a b}, bucket a < bucket b → φ a = φ b → False := by
        intro a b hlt h
        have hma := hbucket_mem a
        have hmb := hbucket_mem b
        have hlt' : (bucket a).1 < (bucket b).1 := hlt
        have hb₁ : (bucket a).1 ≤ 5 := Nat.le_of_lt_succ (bucket a).2
        have hb₂ : (bucket b).1 ≤ 5 := Nat.le_of_lt_succ (bucket b).2
        interval_cases ha0 : (bucket a).1 <;> interval_cases hb0 : (bucket b).1 <;>
          first
          | exact (mem_erase.mp (hmb.2.1 rfl)).1 (h ▸ hma.1 rfl)
          | exact (mem_erase.mp (hmb.2.2.1 rfl)).1 (h ▸ hma.1 rfl)
          | exact huv.symm ((hma.1 rfl).symm.trans (h.trans (hmb.2.2.2.1 rfl)))
          | exact (mem_erase.mp (mem_erase.mp (hmb.2.2.2.2.1 rfl)).2).1 (h ▸ hma.1 rfl)
          | exact hv_not_f ((hma.1 rfl) ▸ h ▸ hmb.2.2.2.2.2 rfl)
          | exact Finset.disjoint_left.mp hd12 (hma.2.1 rfl) (h ▸ hmb.2.2.1 rfl)
          | exact hu_not_e1 ((hmb.2.2.2.1 rfl) ▸ h ▸ hma.2.1 rfl)
          | exact Finset.disjoint_left.mp e3u_disj_e1 (hma.2.1 rfl) (h ▸ hmb.2.2.2.2.1 rfl)
          | exact Finset.disjoint_left.mp e1_disj_f (hma.2.1 rfl) (h ▸ hmb.2.2.2.2.2 rfl)
          | exact hu_not_e2 ((hmb.2.2.2.1 rfl) ▸ h ▸ hma.2.2.1 rfl)
          | exact Finset.disjoint_left.mp e3u_disj_e2 (hma.2.2.1 rfl) (h ▸ hmb.2.2.2.2.1 rfl)
          | exact Finset.disjoint_left.mp e2_disj_f (hma.2.2.1 rfl) (h ▸ hmb.2.2.2.2.2 rfl)
          | exact (mem_erase.mp (hmb.2.2.2.2.1 rfl)).1 (h ▸ hma.2.2.2.1 rfl)
          | exact (mem_erase.mp (hmb.2.2.2.2.2 rfl)).1 (h ▸ hma.2.2.2.1 rfl)
          | exact Finset.disjoint_left.mp e3u_disj_f (hma.2.2.2.2.1 rfl) (h ▸ hmb.2.2.2.2.2 rfl)
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
      · exact hdisj_b hlt hEq
      · exact hdisj_b hlt hEq.symm
    have hφinj : Function.Injective φ := by
      intro z₁ z₂ hEq
      have hbeq := hbucket_eq z₁ z₂ hEq
      rcases z₁ with x₁ | ⟨e₁', i₁⟩ <;> rcases z₂ with x₂ | ⟨e₂', i₂⟩
      · fin_cases x₁ <;> fin_cases x₂ <;> simp [bucket] at hbeq ⊢
      · rcases hB_cases e₂' with rfl | rfl | rfl | rfl <;> fin_cases x₁
        all_goals
          simp only [bucket, ↓reduceIte, hs12, hs13, hs23, hs14, hs24, hs34] at hbeq
          first
          | exact absurd hbeq (by decide)
          | exact False.elim ((mem_erase.mp (ψ₁ i₂).2).1 hEq.symm)
          | exact False.elim ((mem_erase.mp (ψ₂ i₂).2).1 hEq.symm)
          | exact False.elim ((mem_erase.mp (ψ₄ i₂).2).1 hEq.symm)
      · rcases hB_cases e₁' with rfl | rfl | rfl | rfl <;> fin_cases x₂
        all_goals
          simp only [bucket, ↓reduceIte, hs12, hs13, hs23, hs14, hs24, hs34] at hbeq
          first
          | exact absurd hbeq (by decide)
          | exact False.elim ((mem_erase.mp (ψ₁ i₁).2).1 hEq)
          | exact False.elim ((mem_erase.mp (ψ₂ i₁).2).1 hEq)
          | exact False.elim ((mem_erase.mp (ψ₄ i₁).2).1 hEq)
      · rcases hB_cases e₁' with rfl | rfl | rfl | rfl <;>
          rcases hB_cases e₂' with rfl | rfl | rfl | rfl <;>
          simp only [bucket, ↓reduceIte, hs12, hs13, hs23, hs14, hs24, hs34] at hbeq
        all_goals
          first
          | exact absurd hbeq (by decide)
          | simp only [φ, φInr, Sum.elim_inr, hs12, hs13, hs23, hs14, hs24, hs34, ↓reduceIte]
              at hEq
        · exact congrArg Sum.inr (Prod.ext rfl (ψ₁.injective (Subtype.ext hEq)))
        · exact congrArg Sum.inr (Prod.ext rfl (ψ₂.injective (Subtype.ext hEq)))
        · exact congrArg Sum.inr (Prod.ext rfl (ψ₃.injective (Subtype.ext hEq)))
        · exact congrArg Sum.inr (Prod.ext rfl (ψ₄.injective (Subtype.ext hEq)))
    have himg_eq : ∀ {a : B.edgeSet} {x₀ x₁ : Fin 5} {v₀ v₁ : V} {E : Finset V}
        {ψ : Fin (r - 2) ≃ ↥((E.erase v₀).erase v₁)},
        a.1 = s(x₀, x₁) → v₀ ∈ E → v₁ ∈ E.erase v₀ →
        φ (Sum.inl x₀) = v₀ → φ (Sum.inl x₁) = v₁ →
        (∀ i : Fin (r - 2), φ (Sum.inr (a, i)) = (ψ i).1) →
        ((a.1.toFinset.map Function.Embedding.inl ∪
          univ.map ⟨fun i : Fin (r - 2) ↦ Sum.inr (a, i),
            fun _ _ h ↦ (Prod.ext_iff.mp (Sum.inr.inj h)).2⟩).image φ) = E := by
      intro a x₀ x₁ v₀ v₁ E ψ ha hv₀ hv₁ hφ₀ hφ₁ hφψ
      ext z; simp only [mem_image]; constructor
      · rintro ⟨w, hw, rfl⟩
        rcases w with x | ⟨e', i⟩
        · have hx : x ∈ a.1 := expansion_inl_mem_iff.mp hw
          rw [ha, Sym2.mem_iff] at hx
          rcases hx with rfl | rfl
          · exact hφ₀ ▸ hv₀
          · exact hφ₁ ▸ (mem_erase.mp hv₁).2
        · have he' : e' = a := expansion_inr_mem_iff.mp hw
          subst he'
          rw [hφψ i]
          exact (mem_erase.mp (mem_erase.mp (ψ i).2).2).2
      · intro hz
        by_cases hzv : z = v₀
        · subst hzv
          exact ⟨Sum.inl x₀, expansion_inl_mem_iff.mpr (by rw [ha]; simp), hφ₀⟩
        · by_cases hzw : z = v₁
          · subst hzw
            exact ⟨Sum.inl x₁, expansion_inl_mem_iff.mpr (by rw [ha]; simp), hφ₁⟩
          · obtain ⟨i, hi⟩ := ψ.surjective ⟨z, mem_erase.mpr ⟨hzw, mem_erase.mpr ⟨hzv, hz⟩⟩⟩
            exact ⟨Sum.inr (a, i), expansion_inr_mem_iff.mpr rfl,
              (hφψ i).trans (congrArg Subtype.val hi)⟩
    refine embeds_iff.mpr ⟨φ, isEmbed_iff.mpr ⟨hφinj, isHom_iff.mpr fun g hg ↦ ?_⟩⟩
    rcases mem_edges_expansionHypergraph_iff.mp hg with ⟨e, rfl⟩
    rcases hB_cases e with rfl | rfl | rfl | rfl
    · exact (himg_eq (a := s01) (x₀ := 0) (x₁ := 1) (ψ := ψ₁) rfl hv1 hw₁ rfl rfl
        (fun i ↦ by simp [φ, φInr])).symm ▸ he₁
    · exact (himg_eq (a := s02) (x₀ := 0) (x₁ := 2) (ψ := ψ₂) rfl hv2 hw₂ rfl rfl
        (fun i ↦ by simp [φ, φInr, hs12])).symm ▸ he₂
    · exact (himg_eq (a := s03) (x₀ := 0) (x₁ := 3) (ψ := ψ₃) rfl hv3 hue3' rfl rfl
        (fun i ↦ by simp [φ, φInr, hs13, hs23])).symm ▸ he₃
    · exact (himg_eq (a := s34) (x₀ := 3) (x₁ := 4) (ψ := ψ₄) rfl huf hw₄ rfl rfl
        (fun i ↦ by simp [φ, φInr, hs14, hs24, hs34])).symm ▸ hf

end Papers.arxiv_2601_17325
