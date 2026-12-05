module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajat Adak, Pragya Verma, "Bounds on Linear
   Turán Number for Trees", arXiv:2601.17325 (arXiv:2601.17325v4),
   https://arxiv.org/abs/2601.17325. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Hypergraph.LinearTuran
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
public import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Preliminaries, Star and Path Expansions, and Steiner Counting (`arXiv:2601.17325v4`)

This module formalizes the Section 1 graph Turán preliminary, linear star and path expansions,
exact linear Turán number of $P_2^r$, Steiner `2`-design counting identities, and the affine plane
$S(2, 3, 9)$ witness for Rajat Adak and Pragya Verma, *Bounds on Linear Turán Number for Trees*
(`arXiv:2601.17325v4`), proved under standard Lean axioms:

1. **Turán's theorem**: `turan_extremalNumber_eq`, `turan_extremalNumber_le`,
   `turan_card_edgeFinset_le`, `turan_card_edgeFinset_eq_iff`, and
   `turan_free_card_edgeFinset_eq_iff`.
2. **Star and path expansion configurations**:
   - `starHypergraph` ($S_k^r$): `isLinear_starHypergraph`, `isLooseHypertree_starHypergraph`,
     `card_edges_starHypergraph`, and `embeds_starHypergraph_iff`.
   - `pathHypergraph` ($P_k^r$): `isLinear_pathHypergraph`, `isLooseHypertree_pathHypergraph`,
     `card_edges_pathHypergraph`, `embeds_pathHypergraph_two_iff`,
     `linearExtremalNumber_pathHypergraph_two`,
     `linearExtremalNumber_pathHypergraph_two_eq_floor`, and
     `exists_edges_of_embeds_pathHypergraph_four`.
3. **Steiner system counting**: `steiner_card_edges_eq`, `steiner_card_edges_real_eq`,
   `steiner_degree_eq`, and `steiner_degree_real_eq`.
4. **Affine plane $S(2, 3, 9)$ witness**: `hesseBlocks`, `hesseBlocks_isBIBD`, and
   `hesseHypergraph`.

## Main declarations

- `Papers.arxiv_2601_17325.turan_extremalNumber_eq`,
  `Papers.arxiv_2601_17325.turan_extremalNumber_le`,
  `Papers.arxiv_2601_17325.turan_card_edgeFinset_le`,
  `Papers.arxiv_2601_17325.turan_card_edgeFinset_eq_iff`,
  `Papers.arxiv_2601_17325.turan_free_card_edgeFinset_eq_iff`
- `Papers.arxiv_2601_17325.starHypergraph`, `Papers.arxiv_2601_17325.embeds_starHypergraph_iff`
- `Papers.arxiv_2601_17325.pathHypergraph`,
  `Papers.arxiv_2601_17325.embeds_pathHypergraph_two_iff`,
  `Papers.arxiv_2601_17325.linearExtremalNumber_pathHypergraph_two`,
  `Papers.arxiv_2601_17325.linearExtremalNumber_pathHypergraph_two_eq_floor`,
  `Papers.arxiv_2601_17325.exists_edges_of_embeds_pathHypergraph_four`
- `Papers.arxiv_2601_17325.steiner_card_edges_eq`,
  `Papers.arxiv_2601_17325.steiner_card_edges_real_eq`,
  `Papers.arxiv_2601_17325.steiner_degree_eq`,
  `Papers.arxiv_2601_17325.steiner_degree_real_eq`
- `Papers.arxiv_2601_17325.hesseBlocks`, `Papers.arxiv_2601_17325.hesseBlocks_isBIBD`,
  `Papers.arxiv_2601_17325.hesseHypergraph`

## Source correspondence

- `main.tex` (`arXiv:2601.17325v4`):
  - Section 1 (`\label{th:Turan}`, lines 88–90): `turan_extremalNumber_eq`,
    `turan_extremalNumber_le`, `turan_card_edgeFinset_le`, `turan_card_edgeFinset_eq_iff`,
    `turan_free_card_edgeFinset_eq_iff`.
  - Section 1.2 (lines 101 and 111, $S_k^r$, $P_k^r$, $ex_r^{\mathrm{lin}}(n, P_2^r) =
    \lfloor n / r \rfloor$): `starHypergraph`, `embeds_starHypergraph_iff`, `pathHypergraph`,
    `embeds_pathHypergraph_two_iff`, `linearExtremalNumber_pathHypergraph_two`,
    `linearExtremalNumber_pathHypergraph_two_eq_floor`,
    `exists_edges_of_embeds_pathHypergraph_four`.
  - Section 1.3 (Lemma `\label{steinercount}`, lines 180–198): `steiner_card_edges_eq`,
    `steiner_card_edges_real_eq`, `steiner_degree_eq`, `steiner_degree_real_eq`.
-/

public section

namespace Papers.arxiv_2601_17325

open Finset SimpleGraph TauCeti TauCeti.UniformHypergraph

/-! ### 1. Turán's Theorem -/

section Turan

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}

/-- Exact Turán extremal number for $K_{r+1}$ (`1 ≤ r`):
`SimpleGraph.extremalNumber n (⊤ : SimpleGraph (Fin (r + 1))) = #(turanGraph n r).edgeFinset`. -/
theorem turan_extremalNumber_eq (n : ℕ) (hr : 1 ≤ r) :
    SimpleGraph.extremalNumber n (⊤ : SimpleGraph (Fin (r + 1))) =
      #(turanGraph n r).edgeFinset := by
  have : Nontrivial (Fin (r + 1)) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩⟩
  convert SimpleGraph.extremalNumber_top (n := n) (α := Fin (r + 1))
  simp

/-- Turán's inequality $ex(n, K_{r+1}) \le |E(T(n, r))|$ for `1 ≤ r`. -/
theorem turan_extremalNumber_le (n : ℕ) (hr : 1 ≤ r) :
    SimpleGraph.extremalNumber n (⊤ : SimpleGraph (Fin (r + 1))) ≤ #(turanGraph n r).edgeFinset :=
  (turan_extremalNumber_eq n hr).le

/-- Every `(r + 1)`-clique-free simple graph `G` on a finite vertex type `V` has at most as many
edges as the `r`-partite Turán graph `turanGraph (Fintype.card V) r`. -/
theorem turan_card_edgeFinset_le (hG : G.CliqueFree (r + 1)) :
    #G.edgeFinset ≤ #(turanGraph (Fintype.card V) r).edgeFinset := by
  simpa [SimpleGraph.turanNumber] using hG.card_edgeFinset_le

/-- For `1 ≤ r`, an `(r + 1)`-clique-free simple graph `G` on `V` attains
`#G.edgeFinset = #(turanGraph (Fintype.card V) r).edgeFinset` if and only if `G` is isomorphic to
`turanGraph (Fintype.card V) r`. -/
theorem turan_card_edgeFinset_eq_iff (hr : 1 ≤ r) (hG : G.CliqueFree (r + 1)) :
    #G.edgeFinset = #(turanGraph (Fintype.card V) r).edgeFinset ↔
      Nonempty (G ≃g turanGraph (Fintype.card V) r) := by
  have hmax : G.IsTuranMaximal r ↔ #G.edgeFinset = SimpleGraph.turanNumber (Fintype.card V) r :=
    ⟨fun hm ↦ ((isTuranMaximal_iff_nonempty_iso_turanGraph hr).mp hm).some.card_edgeFinset_eq,
     fun heq ↦ ⟨hG, fun _ _ hH ↦ heq ▸ hH.card_edgeFinset_le⟩⟩
  rw [← hmax]
  exact isTuranMaximal_iff_nonempty_iso_turanGraph hr

/-- Extremal-number form of Turán's uniqueness characterization (`1 ≤ r`): `G` is $K_{r+1}$-free
and attains `extremalNumber |V| K_{r+1}` edges if and only if `G ≃g turanGraph |V| r`. -/
theorem turan_free_card_edgeFinset_eq_iff (hr : 1 ≤ r) :
    ((⊤ : SimpleGraph (Fin (r + 1))).Free G ∧
        #G.edgeFinset =
          SimpleGraph.extremalNumber (Fintype.card V) (⊤ : SimpleGraph (Fin (r + 1)))) ↔
      Nonempty (G ≃g turanGraph (Fintype.card V) r) := by
  have : Nontrivial (Fin (r + 1)) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩⟩
  convert SimpleGraph.card_edgeFinset_eq_extremalNumber_top_iff_nonempty_iso_turanGraph
    (α := Fin (r + 1)) (G := G)
  simp

end Turan

/-! ### 2. Star and Path Expansions (`S_k^r` and `P_k^r`) -/

section StarsAndPaths

private lemma card_starGraph_edgeSet (k : ℕ) :
    Fintype.card (SimpleGraph.starGraph (0 : Fin (k + 1))).edgeSet = k := by
  let f : Fin k → (SimpleGraph.starGraph (0 : Fin (k + 1))).edgeSet := fun j ↦
    ⟨s(0, j.succ), (SimpleGraph.starGraph (0 : Fin (k + 1))).mem_edgeSet.mpr
      (SimpleGraph.starGraph_adj.mpr ⟨(Fin.succ_ne_zero j).symm, Or.inl rfl⟩)⟩
  refine (Fintype.card_of_bijective (f := f) ⟨?_, ?_⟩).symm.trans (Fintype.card_fin k)
  · intro j₁ j₂ hEq
    have hm : j₁.succ ∈ (f j₂).1 := by rw [← hEq]; simp [f]
    simpa [f, Fin.succ_ne_zero] using hm
  · rintro ⟨s, hs⟩
    refine Sym2.ind (fun a b hs ↦ ?_) s hs
    rcases SimpleGraph.starGraph_adj.mp
      ((SimpleGraph.starGraph (0 : Fin (k + 1))).mem_edgeSet.mp hs) with ⟨hab, rfl | rfl⟩
    · exact ⟨b.pred hab.symm, Subtype.ext (by simp [f])⟩
    · exact ⟨a.pred hab, Subtype.ext (by simp [f, Sym2.eq_swap])⟩

private lemma card_pathGraph_edgeSet (k : ℕ) :
    Fintype.card (SimpleGraph.pathGraph (k + 1)).edgeSet = k := by
  let f : Fin k → (SimpleGraph.pathGraph (k + 1)).edgeSet := fun j ↦
    ⟨s(j.castSucc, j.succ), (SimpleGraph.pathGraph (k + 1)).mem_edgeSet.mpr
      (SimpleGraph.pathGraph_adj.mpr (Or.inl (by simp)))⟩
  refine (Fintype.card_of_bijective (f := f) ⟨?_, ?_⟩).symm.trans (Fintype.card_fin k)
  · intro j₁ j₂ hEq
    have hm1 : j₁.castSucc ∈ (f j₂).1 := by rw [← hEq]; simp [f]
    have hm2 : j₁.succ ∈ (f j₂).1 := by rw [← hEq]; simp [f]
    simp only [f, Sym2.mem_iff, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at hm1 hm2
    omega
  · rintro ⟨s, hs⟩
    refine Sym2.ind (fun a b hs ↦ ?_) s hs
    rcases SimpleGraph.pathGraph_adj.mp
      ((SimpleGraph.pathGraph (k + 1)).mem_edgeSet.mp hs) with hab | hba
    · refine ⟨⟨a.1, by omega⟩, Subtype.ext (Sym2.ext fun x ↦ ?_)⟩
      simp only [f, Sym2.mem_iff, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
      omega
    · refine ⟨⟨b.1, by omega⟩, Subtype.ext (Sym2.ext fun x ↦ ?_)⟩
      simp only [f, Sym2.mem_iff, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
      omega

private lemma isTree_pathGraph (k : ℕ) : (SimpleGraph.pathGraph (k + 1)).IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_fin, card_pathGraph_edgeSet]
  exact ⟨SimpleGraph.connected_pathGraph_add_one k, by omega⟩

private lemma expansion_edge_inl_mem_iff {W : Type*} [DecidableEq W] {F : SimpleGraph W} {r : ℕ}
    {e : F.edgeSet} {w : W} :
    (Sum.inl w : W ⊕ F.edgeSet × Fin (r - 2)) ∈
        (e.1.toFinset.map Function.Embedding.inl ∪
          univ.map ⟨fun i : Fin (r - 2) ↦ Sum.inr (e, i),
            fun _ _ h ↦ (Prod.ext_iff.mp (Sum.inr.inj h)).2⟩) ↔
      w ∈ e.1 := by
  simp

private lemma expansion_edge_inr_mem_iff {W : Type*} [DecidableEq W] {F : SimpleGraph W} {r : ℕ}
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

/-- The `r`-uniform `k`-edge linear star hypergraph $S_k^r$ (`2 ≤ r`), obtained as the `r`-uniform
expansion of `SimpleGraph.starGraph (0 : Fin (k + 1))`. -/
def starHypergraph (k r : ℕ) (hr : 2 ≤ r) :
    UniformHypergraph r (Fin (k + 1) ⊕ (SimpleGraph.starGraph (0 : Fin (k + 1))).edgeSet ×
      Fin (r - 2)) :=
  expansionHypergraph (SimpleGraph.starGraph (0 : Fin (k + 1))) r hr

lemma starHypergraph_def (k r : ℕ) (hr : 2 ≤ r) :
    starHypergraph k r hr =
      expansionHypergraph (SimpleGraph.starGraph (0 : Fin (k + 1))) r hr := by
  rfl

/-- Every `r`-uniform star expansion `starHypergraph k r hr` is linear. -/
theorem isLinear_starHypergraph (k r : ℕ) (hr : 2 ≤ r) : (starHypergraph k r hr).IsLinear := by
  rw [starHypergraph_def]
  exact isLinear_expansionHypergraph _ r hr

/-- Every `r`-uniform star expansion `starHypergraph k r hr` is a loose hypertree. -/
theorem isLooseHypertree_starHypergraph (k r : ℕ) (hr : 2 ≤ r) :
    (starHypergraph k r hr).IsLooseHypertree := by
  rw [starHypergraph_def]
  exact isLooseHypertree_expansionHypergraph (SimpleGraph.isTree_starGraph 0)

@[simp]
theorem card_edges_starHypergraph (k r : ℕ) (hr : 2 ≤ r) :
    #(starHypergraph k r hr).edges = k := by
  rw [starHypergraph_def, card_edges_expansionHypergraph, card_starGraph_edgeSet]

/-- For `2 ≤ r`, `1 ≤ k`, and any linear `r`-uniform hypergraph `H`, `starHypergraph k r hr`
embeds into `H` if and only if some vertex of `H` has degree at least `k`. -/
theorem embeds_starHypergraph_iff {V : Type*} [DecidableEq V] {k r : ℕ} (hr : 2 ≤ r)
    (hk : 1 ≤ k) {H : UniformHypergraph r V} (hH : H.IsLinear) :
    (starHypergraph k r hr).Embeds H ↔ ∃ v : V, k ≤ H.degree v := by
  rw [starHypergraph_def]
  exact embeds_expansionHypergraph_starGraph_iff hr hk hH

/-- The `r`-uniform `k`-edge linear path hypergraph $P_k^r$ (`2 ≤ r`), obtained as the `r`-uniform
expansion of `SimpleGraph.pathGraph (k + 1)`. -/
def pathHypergraph (k r : ℕ) (hr : 2 ≤ r) :
    UniformHypergraph r (Fin (k + 1) ⊕ (SimpleGraph.pathGraph (k + 1)).edgeSet × Fin (r - 2)) :=
  expansionHypergraph (SimpleGraph.pathGraph (k + 1)) r hr

lemma pathHypergraph_def (k r : ℕ) (hr : 2 ≤ r) :
    pathHypergraph k r hr = expansionHypergraph (SimpleGraph.pathGraph (k + 1)) r hr := by
  rfl

/-- Every `r`-uniform path expansion `pathHypergraph k r hr` is linear. -/
theorem isLinear_pathHypergraph (k r : ℕ) (hr : 2 ≤ r) : (pathHypergraph k r hr).IsLinear := by
  rw [pathHypergraph_def]
  exact isLinear_expansionHypergraph _ r hr

/-- Every `r`-uniform path expansion `pathHypergraph k r hr` is a loose hypertree. -/
theorem isLooseHypertree_pathHypergraph (k r : ℕ) (hr : 2 ≤ r) :
    (pathHypergraph k r hr).IsLooseHypertree := by
  rw [pathHypergraph_def]
  exact isLooseHypertree_expansionHypergraph (isTree_pathGraph k)

@[simp]
theorem card_edges_pathHypergraph (k r : ℕ) (hr : 2 ≤ r) :
    #(pathHypergraph k r hr).edges = k := by
  rw [pathHypergraph_def, card_edges_expansionHypergraph, card_pathGraph_edgeSet]

/-- In a linear `r`-uniform hypergraph `H` (`2 ≤ r`), `pathHypergraph 2 r hr` embeds into `H` if
and only if `H` contains two distinct intersecting hyperedges. -/
theorem embeds_pathHypergraph_two_iff {V : Type*} [DecidableEq V] {r : ℕ} (hr : 2 ≤ r)
    {H : UniformHypergraph r V} (hH : H.IsLinear) :
    (pathHypergraph 2 r hr).Embeds H ↔
      ∃ e₁ ∈ H.edges, ∃ e₂ ∈ H.edges, e₁ ≠ e₂ ∧ (e₁ ∩ e₂).Nonempty := by
  rw [pathHypergraph_def]
  let P2 := SimpleGraph.pathGraph 3
  let edge01 : P2.edgeSet := ⟨s(0, 1), P2.mem_edgeSet.mpr (by decide)⟩
  let edge12 : P2.edgeSet := ⟨s(1, 2), P2.mem_edgeSet.mpr (by decide)⟩
  have hedge01_ne : edge01 ≠ edge12 := by decide
  have hedge_cases : ∀ e : P2.edgeSet, e = edge01 ∨ e = edge12 := by
    rintro ⟨s, hs⟩
    refine Sym2.ind (fun a b hab ↦ ?_) s hs
    have hadj : P2.Adj a b := P2.mem_edgeSet.mp hab
    rcases SimpleGraph.pathGraph_adj.mp hadj with h | h
    · by_cases ha : a.1 = 0
      · exact Or.inl (Subtype.ext (Sym2.ext fun x ↦ by
          simp only [edge01, Sym2.mem_iff, Fin.ext_iff]; omega))
      · exact Or.inr (Subtype.ext (Sym2.ext fun x ↦ by
          simp only [edge12, Sym2.mem_iff, Fin.ext_iff]; omega))
    · by_cases hb : b.1 = 0
      · exact Or.inl (Subtype.ext (Sym2.ext fun x ↦ by
          simp only [edge01, Sym2.mem_iff, Fin.ext_iff]; omega))
      · exact Or.inr (Subtype.ext (Sym2.ext fun x ↦ by
          simp only [edge12, Sym2.mem_iff, Fin.ext_iff]; omega))
  constructor
  · intro hemb
    rcases embeds_iff.mp hemb with ⟨f, hf⟩
    rcases isEmbed_iff.mp hf with ⟨hfinj, hfhom⟩
    let E01 : Finset (Fin 3 ⊕ P2.edgeSet × Fin (r - 2)) :=
      edge01.1.toFinset.map Function.Embedding.inl ∪
        univ.map ⟨fun i : Fin (r - 2) ↦ Sum.inr (edge01, i),
          fun _ _ h ↦ (Prod.ext_iff.mp (Sum.inr.inj h)).2⟩
    let E12 : Finset (Fin 3 ⊕ P2.edgeSet × Fin (r - 2)) :=
      edge12.1.toFinset.map Function.Embedding.inl ∪
        univ.map ⟨fun i : Fin (r - 2) ↦ Sum.inr (edge12, i),
          fun _ _ h ↦ (Prod.ext_iff.mp (Sum.inr.inj h)).2⟩
    have hE01 : E01 ∈ (expansionHypergraph P2 r hr).edges :=
      mem_edges_expansionHypergraph_iff.mpr ⟨edge01, rfl⟩
    have hE12 : E12 ∈ (expansionHypergraph P2 r hr).edges :=
      mem_edges_expansionHypergraph_iff.mpr ⟨edge12, rfl⟩
    refine ⟨E01.image f, (isHom_iff.mp hfhom) E01 hE01,
      E12.image f, (isHom_iff.mp hfhom) E12 hE12, ?_, ?_⟩
    · intro hEq
      have hmem0 : f (Sum.inl 0) ∈ E12.image f := by
        rw [← hEq]
        exact mem_image_of_mem f (expansion_edge_inl_mem_iff.mpr (by simp [edge01]))
      rcases mem_image.mp hmem0 with ⟨z, hz, hfz⟩
      obtain rfl := hfinj hfz
      have hz0 : (0 : Fin 3) ∈ edge12.1 := expansion_edge_inl_mem_iff.mp hz
      simp [edge12] at hz0
    · exact ⟨f (Sum.inl 1), mem_inter.mpr
        ⟨mem_image_of_mem f (expansion_edge_inl_mem_iff.mpr (by simp [edge01])),
          mem_image_of_mem f (expansion_edge_inl_mem_iff.mpr (by simp [edge12]))⟩⟩
  · rintro ⟨e₁, he₁, e₂, he₂, hne, v, hv⟩
    rcases mem_inter.mp hv with ⟨hve₁, hve₂⟩
    have hinter : e₁ ∩ e₂ = {v} := by
      apply eq_singleton_iff_unique_mem.mpr
      refine ⟨mem_inter.mpr ⟨hve₁, hve₂⟩, fun w hw ↦ ?_⟩
      exact card_le_one.mp (hH.card_inter_le_one he₁ he₂ hne) w hw v
        (mem_inter.mpr ⟨hve₁, hve₂⟩)
    have hcard1 : #(e₁.erase v) = r - 1 := by rw [card_erase_of_mem hve₁, H.edge_card e₁ he₁]
    have hcard2 : #(e₂.erase v) = r - 1 := by rw [card_erase_of_mem hve₂, H.edge_card e₂ he₂]
    obtain ⟨u₀, hu₀⟩ := card_pos.mp (by omega : 0 < #(e₁.erase v))
    obtain ⟨u₂, hu₂⟩ := card_pos.mp (by omega : 0 < #(e₂.erase v))
    have hu₀_ne : u₀ ≠ v := (mem_erase.mp hu₀).1
    have hu₂_ne : u₂ ≠ v := (mem_erase.mp hu₂).1
    have hu₀_e1 : u₀ ∈ e₁ := (mem_erase.mp hu₀).2
    have hu₂_e2 : u₂ ∈ e₂ := (mem_erase.mp hu₂).2
    have hdisj : Disjoint (e₁.erase v) (e₂.erase v) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have hxinter : x ∈ e₁ ∩ e₂ := mem_inter.mpr ⟨(mem_erase.mp hx1).2, (mem_erase.mp hx2).2⟩
      rw [hinter, mem_singleton] at hxinter
      exact (mem_erase.mp hx1).1 hxinter
    have hcard_rem1 : Fintype.card (Fin (r - 2)) = Fintype.card ↥((e₁.erase v).erase u₀) := by
      rw [Fintype.card_fin, Fintype.card_coe, card_erase_of_mem hu₀, hcard1]; omega
    have hcard_rem2 : Fintype.card (Fin (r - 2)) = Fintype.card ↥((e₂.erase v).erase u₂) := by
      rw [Fintype.card_fin, Fintype.card_coe, card_erase_of_mem hu₂, hcard2]; omega
    let ψ₁ : Fin (r - 2) ≃ ↥((e₁.erase v).erase u₀) := Fintype.equivOfCardEq hcard_rem1
    let ψ₂ : Fin (r - 2) ≃ ↥((e₂.erase v).erase u₂) := Fintype.equivOfCardEq hcard_rem2
    let fInl : Fin 3 → V := fun x ↦ match x with | 0 => u₀ | 1 => v | 2 => u₂
    let fInr : P2.edgeSet × Fin (r - 2) → V := fun p ↦
      if p.1 = edge01 then (ψ₁ p.2).1 else (ψ₂ p.2).1
    let f : Fin 3 ⊕ P2.edgeSet × Fin (r - 2) → V := Sum.elim fInl fInr
    have hu₀_ne_u₂ : u₀ ≠ u₂ := fun hEq ↦
      Finset.disjoint_left.mp hdisj hu₀ (hEq ▸ hu₂)
    have hpsi1_mem : ∀ i : Fin (r - 2), (ψ₁ i).1 ∈ e₁.erase v := fun i ↦
      (mem_erase.mp (ψ₁ i).2).2
    have hpsi2_mem : ∀ i : Fin (r - 2), (ψ₂ i).1 ∈ e₂.erase v := fun i ↦
      (mem_erase.mp (ψ₂ i).2).2
    have hfinj : Function.Injective f := by
      rintro (x | ⟨ex, ix⟩) (y | ⟨ey, iy⟩) hEq
      · fin_cases x <;> fin_cases y <;> simp only [f, Sum.elim_inl, fInl] at hEq ⊢
        · exact absurd hEq hu₀_ne
        · exact absurd hEq hu₀_ne_u₂
        · exact absurd hEq.symm hu₀_ne
        · exact absurd hEq hu₂_ne.symm
        · exact absurd hEq.symm hu₀_ne_u₂
        · exact absurd hEq hu₂_ne
      · dsimp [f, fInr] at hEq
        split_ifs at hEq with hey
        · have hm := (ψ₁ iy).2
          fin_cases x <;> dsimp [fInl] at hEq
          · exact False.elim ((mem_erase.mp hm).1 hEq.symm)
          · exact False.elim ((mem_erase.mp (hpsi1_mem iy)).1 hEq.symm)
          · exact False.elim (Finset.disjoint_left.mp hdisj (hpsi1_mem iy) (hEq ▸ hu₂))
        · have hm := (ψ₂ iy).2
          fin_cases x <;> dsimp [fInl] at hEq
          · exact False.elim (Finset.disjoint_left.mp hdisj hu₀ (hEq ▸ hpsi2_mem iy))
          · exact False.elim ((mem_erase.mp (hpsi2_mem iy)).1 hEq.symm)
          · exact False.elim ((mem_erase.mp hm).1 hEq.symm)
      · dsimp [f, fInr] at hEq
        split_ifs at hEq with hex
        · have hm := (ψ₁ ix).2
          fin_cases y <;> dsimp [fInl] at hEq
          · exact False.elim ((mem_erase.mp hm).1 hEq)
          · exact False.elim ((mem_erase.mp (hpsi1_mem ix)).1 hEq)
          · exact False.elim (Finset.disjoint_left.mp hdisj (hpsi1_mem ix) (hEq.symm ▸ hu₂))
        · have hm := (ψ₂ ix).2
          fin_cases y <;> dsimp [fInl] at hEq
          · exact False.elim (Finset.disjoint_left.mp hdisj hu₀ (hEq.symm ▸ hpsi2_mem ix))
          · exact False.elim ((mem_erase.mp (hpsi2_mem ix)).1 hEq)
          · exact False.elim ((mem_erase.mp hm).1 hEq)
      · dsimp [f, fInr] at hEq
        rcases hedge_cases ex with rfl | rfl <;> rcases hedge_cases ey with rfl | rfl
        · simp only [↓reduceIte] at hEq
          exact congrArg Sum.inr (Prod.ext rfl (ψ₁.injective (Subtype.ext hEq)))
        · simp only [↓reduceIte, hedge01_ne.symm] at hEq
          exact False.elim (Finset.disjoint_left.mp hdisj (hpsi1_mem ix) (hEq ▸ hpsi2_mem iy))
        · simp only [↓reduceIte, hedge01_ne.symm] at hEq
          exact False.elim (Finset.disjoint_left.mp hdisj (hpsi1_mem iy) (hEq.symm ▸ hpsi2_mem ix))
        · simp only [hedge01_ne.symm, ↓reduceIte] at hEq
          exact congrArg Sum.inr (Prod.ext rfl (ψ₂.injective (Subtype.ext hEq)))
    refine embeds_iff.mpr ⟨f, isEmbed_iff.mpr ⟨hfinj, isHom_iff.mpr fun g hg ↦ ?_⟩⟩
    rcases mem_edges_expansionHypergraph_iff.mp hg with ⟨e, rfl⟩
    rcases hedge_cases e with rfl | rfl
    · suffices hImg : ((edge01.1.toFinset.map Function.Embedding.inl ∪
          univ.map ⟨fun i : Fin (r - 2) ↦ Sum.inr (edge01, i),
            fun _ _ h ↦ (Prod.ext_iff.mp (Sum.inr.inj h)).2⟩).image f) = e₁ by
        rwa [hImg]
      ext z; simp only [mem_image]; constructor
      · rintro ⟨w, hw, rfl⟩
        rcases w with x | ⟨e', i⟩
        · have hx : x ∈ edge01.1 := expansion_edge_inl_mem_iff.mp hw
          fin_cases x
          · exact hu₀_e1
          · exact hve₁
          · simp [edge01] at hx
        · have he' : e' = edge01 := expansion_edge_inr_mem_iff.mp hw
          subst he'
          exact (mem_erase.mp (hpsi1_mem i)).2
      · intro hz
        by_cases hzv : z = v
        · subst hzv
          exact ⟨Sum.inl 1, expansion_edge_inl_mem_iff.mpr (by simp [edge01]), rfl⟩
        · by_cases hzu : z = u₀
          · subst hzu
            exact ⟨Sum.inl 0, expansion_edge_inl_mem_iff.mpr (by simp [edge01]), rfl⟩
          · obtain ⟨i, hi⟩ := ψ₁.surjective ⟨z, mem_erase.mpr ⟨hzu, mem_erase.mpr ⟨hzv, hz⟩⟩⟩
            exact ⟨Sum.inr (edge01, i), expansion_edge_inr_mem_iff.mpr rfl, by
              simpa [f, fInr] using congrArg Subtype.val hi⟩
    · suffices hImg : ((edge12.1.toFinset.map Function.Embedding.inl ∪
          univ.map ⟨fun i : Fin (r - 2) ↦ Sum.inr (edge12, i),
            fun _ _ h ↦ (Prod.ext_iff.mp (Sum.inr.inj h)).2⟩).image f) = e₂ by
        rwa [hImg]
      ext z; simp only [mem_image]; constructor
      · rintro ⟨w, hw, rfl⟩
        rcases w with x | ⟨e', i⟩
        · have hx : x ∈ edge12.1 := expansion_edge_inl_mem_iff.mp hw
          fin_cases x
          · simp [edge12] at hx
          · exact hve₂
          · exact hu₂_e2
        · have he' : e' = edge12 := expansion_edge_inr_mem_iff.mp hw
          subst he'
          exact (mem_erase.mp (hpsi2_mem i)).2
      · intro hz
        by_cases hzv : z = v
        · subst hzv
          exact ⟨Sum.inl 1, expansion_edge_inl_mem_iff.mpr (by simp [edge12]), rfl⟩
        · by_cases hzu : z = u₂
          · subst hzu
            exact ⟨Sum.inl 2, expansion_edge_inl_mem_iff.mpr (by simp [edge12]), rfl⟩
          · obtain ⟨i, hi⟩ := ψ₂.surjective ⟨z, mem_erase.mpr ⟨hzu, mem_erase.mpr ⟨hzv, hz⟩⟩⟩
            exact ⟨Sum.inr (edge12, i), expansion_edge_inr_mem_iff.mpr rfl, by
              simpa [f, fInr, hedge01_ne.symm] using congrArg Subtype.val hi⟩

/-- For `2 ≤ r` and every `n : ℕ`, the linear Turán number of `pathHypergraph 2 r hr` equals
`n / r`. -/
theorem linearExtremalNumber_pathHypergraph_two (r : ℕ) (hr : 2 ≤ r) (n : ℕ) :
    linearExtremalNumber (pathHypergraph 2 r hr) n = n / r := by
  apply le_antisymm
  · have hnot_empty : ¬ (pathHypergraph 2 r hr).Embeds (empty r (Fin n)) := by
      rw [embeds_pathHypergraph_two_iff hr isLinear_empty]; simp
    rcases exists_isLinear_not_embeds_card_edges_eq_linearExtremalNumber hnot_empty with
      ⟨H, hlin, hfree, hEq⟩
    rw [← hEq]
    rw [embeds_pathHypergraph_two_iff hr hlin] at hfree
    push Not at hfree
    have hdisj : (H.edges : Set (Finset (Fin n))).PairwiseDisjoint id :=
      fun e₁ he₁ e₂ he₂ hne ↦ by
        change Disjoint e₁ e₂
        rw [Finset.disjoint_iff_inter_eq_empty]
        exact hfree e₁ he₁ e₂ he₂ hne
    have hsum : #H.edges * r ≤ n := by
      calc #H.edges * r = ∑ _e ∈ H.edges, r := by rw [sum_const, smul_eq_mul]
        _ = ∑ e ∈ H.edges, #e := sum_congr rfl fun e he ↦ (H.edge_card e he).symm
        _ = #(H.edges.biUnion id) := (card_biUnion hdisj).symm
        _ ≤ #(univ : Finset (Fin n)) := card_le_card (subset_univ _)
        _ = n := card_fin n
    exact (Nat.le_div_iff_mul_le (by omega)).mpr hsum
  · let q := n / r
    let mkBlock : Fin q → Finset (Fin n) := fun j ↦
      (univ : Finset (Fin r)).map ⟨fun i : Fin r ↦ ⟨r * j.1 + i.1, by
        have hj : j.1 + 1 ≤ q := j.2
        have hqr : q * r ≤ n := Nat.div_mul_le_self n r
        nlinarith [i.2]⟩, fun _ _ h ↦ Fin.ext (by
          have hv := congrArg Fin.val h; dsimp at hv; omega)⟩
    have hmk_inj : Function.Injective mkBlock := fun j₁ j₂ hEq ↦ by
      have h0 : (⟨r * j₁.1 + 0, by
          have hj : j₁.1 + 1 ≤ q := j₁.2
          have hqr : q * r ≤ n := Nat.div_mul_le_self n r
          nlinarith⟩ : Fin n) ∈ mkBlock j₂ := by
        rw [← hEq]; exact mem_map.mpr ⟨⟨0, by omega⟩, mem_univ _, rfl⟩
      rcases mem_map.mp h0 with ⟨i, _, hi⟩
      have hv : r * j₂.1 + i.1 = r * j₁.1 := by
        have hv0 : r * j₂.1 + i.1 = r * j₁.1 + 0 := congrArg Fin.val hi
        omega
      have hi_lt : i.1 < r := i.2
      by_contra hne
      have hne' : j₁.1 ≠ j₂.1 := Fin.val_ne_of_ne hne
      rcases lt_or_gt_of_ne hne' with h | h <;> nlinarith
    have hdisj : Pairwise fun j₁ j₂ : Fin q ↦ Disjoint (mkBlock j₁) (mkBlock j₂) := by
      intro j₁ j₂ hne
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      rcases mem_map.mp hx₁ with ⟨i₁, _, rfl⟩
      rcases mem_map.mp hx₂ with ⟨i₂, _, hEq⟩
      have hv : r * j₂.1 + i₂.1 = r * j₁.1 + i₁.1 := congrArg Fin.val hEq
      have hne' : j₁.1 ≠ j₂.1 := Fin.val_ne_of_ne hne
      rcases lt_or_gt_of_ne hne' with hlt | hlt <;> nlinarith [i₁.2, i₂.2]
    let H : UniformHypergraph r (Fin n) :=
      { edges := univ.map ⟨mkBlock, hmk_inj⟩
        edge_card := fun e he ↦ by
          rcases mem_map.mp he with ⟨j, _, rfl⟩
          simp [mkBlock] }
    have hmatch : ∀ e₁ ∈ H.edges, ∀ e₂ ∈ H.edges, e₁ ≠ e₂ → Disjoint e₁ e₂ := by
      intro e₁ he₁ e₂ he₂ hne
      rcases mem_map.mp he₁ with ⟨j₁, _, rfl⟩
      rcases mem_map.mp he₂ with ⟨j₂, _, rfl⟩
      exact hdisj (fun h ↦ hne (congrArg mkBlock h))
    have hlin : H.IsLinear := by
      rw [isLinear_iff_card_inter_le_one]
      intro e₁ he₁ e₂ he₂ hne
      have hinter_eq : e₁ ∩ e₂ = ∅ :=
        Finset.disjoint_iff_inter_eq_empty.mp (hmatch e₁ he₁ e₂ he₂ hne)
      rw [hinter_eq, card_empty]
      omega
    have hfree : ¬ (pathHypergraph 2 r hr).Embeds H := by
      rw [embeds_pathHypergraph_two_iff hr hlin]
      rintro ⟨e₁, he₁, e₂, he₂, hne, x, hx⟩
      exact Finset.disjoint_left.mp (hmatch e₁ he₁ e₂ he₂ hne)
        (mem_inter.mp hx).1 (mem_inter.mp hx).2
    refine le_linearExtremalNumber_of_exists ⟨H, hlin, hfree, ?_⟩
    simp [H, q]

/-- Real-floor form of the linear Turán number of $P_2^r$: for `2 ≤ r` and every `n : ℕ`,
`linearExtremalNumber (pathHypergraph 2 r hr) n = ⌊(n : ℝ) / r⌋₊`. -/
theorem linearExtremalNumber_pathHypergraph_two_eq_floor (r : ℕ) (hr : 2 ≤ r) (n : ℕ) :
    linearExtremalNumber (pathHypergraph 2 r hr) n = ⌊(n : ℝ) / r⌋₊ := by
  rw [linearExtremalNumber_pathHypergraph_two r hr n]
  symm
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  rw [Nat.floor_eq_iff (div_nonneg (Nat.cast_nonneg n) hrpos.le)]
  refine ⟨(le_div_iff₀ hrpos).mpr ?_, (div_lt_iff₀ hrpos).mpr ?_⟩
  · exact_mod_cast Nat.div_mul_le_self n r
  · have hlt : n < (n / r + 1) * r := by
      have hdiv := Nat.div_add_mod n r
      have hmod := Nat.mod_lt n (by omega : 0 < r)
      nlinarith
    exact_mod_cast hlt

/-- If `pathHypergraph 4 r hr` embeds into `H` (`2 ≤ r`), then there exist hyperedges
`e₁, e₃, e₄ ∈ H.edges` and a vertex `v` such that `e₃ ≠ e₄`, `v ∈ e₃`, `v ∈ e₄`, `v ∉ e₁`, and
`e₁` is disjoint from both `e₃` and `e₄`. -/
theorem exists_edges_of_embeds_pathHypergraph_four {V : Type*} [DecidableEq V] {r : ℕ}
    (hr : 2 ≤ r) {H : UniformHypergraph r V} (hemb : (pathHypergraph 4 r hr).Embeds H) :
    ∃ e₁ ∈ H.edges, ∃ e₃ ∈ H.edges, ∃ e₄ ∈ H.edges, ∃ v : V,
      e₃ ≠ e₄ ∧ v ∈ e₃ ∧ v ∈ e₄ ∧ v ∉ e₁ ∧ Disjoint e₁ e₃ ∧ Disjoint e₁ e₄ := by
  rw [pathHypergraph_def] at hemb
  let P4 := SimpleGraph.pathGraph 5
  let s01 : P4.edgeSet := ⟨s(0, 1), P4.mem_edgeSet.mpr (by decide)⟩
  let s23 : P4.edgeSet := ⟨s(2, 3), P4.mem_edgeSet.mpr (by decide)⟩
  let s34 : P4.edgeSet := ⟨s(3, 4), P4.mem_edgeSet.mpr (by decide)⟩
  let E01 : Finset (Fin 5 ⊕ P4.edgeSet × Fin (r - 2)) :=
    s01.1.toFinset.map Function.Embedding.inl ∪
      univ.map ⟨fun i : Fin (r - 2) ↦ Sum.inr (s01, i),
        fun _ _ h ↦ (Prod.ext_iff.mp (Sum.inr.inj h)).2⟩
  let E23 : Finset (Fin 5 ⊕ P4.edgeSet × Fin (r - 2)) :=
    s23.1.toFinset.map Function.Embedding.inl ∪
      univ.map ⟨fun i : Fin (r - 2) ↦ Sum.inr (s23, i),
        fun _ _ h ↦ (Prod.ext_iff.mp (Sum.inr.inj h)).2⟩
  let E34 : Finset (Fin 5 ⊕ P4.edgeSet × Fin (r - 2)) :=
    s34.1.toFinset.map Function.Embedding.inl ∪
      univ.map ⟨fun i : Fin (r - 2) ↦ Sum.inr (s34, i),
        fun _ _ h ↦ (Prod.ext_iff.mp (Sum.inr.inj h)).2⟩
  rcases embeds_iff.mp hemb with ⟨f, hf⟩
  rcases isEmbed_iff.mp hf with ⟨hfinj, hfhom⟩
  have hE01 : E01.image f ∈ H.edges := (isHom_iff.mp hfhom) E01
    (mem_edges_expansionHypergraph_iff.mpr ⟨s01, rfl⟩)
  have hE23 : E23.image f ∈ H.edges := (isHom_iff.mp hfhom) E23
    (mem_edges_expansionHypergraph_iff.mpr ⟨s23, rfl⟩)
  have hE34 : E34.image f ∈ H.edges := (isHom_iff.mp hfhom) E34
    (mem_edges_expansionHypergraph_iff.mpr ⟨s34, rfl⟩)
  refine ⟨E01.image f, hE01, E23.image f, hE23, E34.image f, hE34, f (Sum.inl 3),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hEq
    have hm : f (Sum.inl 2) ∈ E34.image f := by
      rw [← hEq]
      exact mem_image_of_mem f (expansion_edge_inl_mem_iff.mpr (by simp [s23]))
    rcases mem_image.mp hm with ⟨z, hz, hfz⟩
    obtain rfl := hfinj hfz
    have hz2 : (2 : Fin 5) ∈ s34.1 := expansion_edge_inl_mem_iff.mp hz
    simp [s34] at hz2
  · exact mem_image_of_mem f (expansion_edge_inl_mem_iff.mpr (by simp [s23]))
  · exact mem_image_of_mem f (expansion_edge_inl_mem_iff.mpr (by simp [s34]))
  · intro hm
    rcases mem_image.mp hm with ⟨z, hz, hfz⟩
    obtain rfl := hfinj hfz
    have hz3 : (3 : Fin 5) ∈ s01.1 := expansion_edge_inl_mem_iff.mp hz
    simp [s01] at hz3
  · rw [Finset.disjoint_left]
    intro y hy1 hy2
    rcases mem_image.mp hy1 with ⟨z₁, hz₁, rfl⟩
    rcases mem_image.mp hy2 with ⟨z₂, hz₂, hfz⟩
    obtain hzeq : z₂ = z₁ := hfinj hfz
    subst hzeq
    cases z₂ with
    | inl x =>
        have hx1 : x ∈ s01.1 := expansion_edge_inl_mem_iff.mp hz₁
        have hx2 : x ∈ s23.1 := expansion_edge_inl_mem_iff.mp hz₂
        fin_cases x <;> simp [s01, s23] at hx1 hx2
    | inr p =>
        have h1 : p.1 = s01 := expansion_edge_inr_mem_iff.mp hz₁
        have h2 : p.1 = s23 := expansion_edge_inr_mem_iff.mp hz₂
        exact absurd (h1.symm.trans h2) (by decide)
  · rw [Finset.disjoint_left]
    intro y hy1 hy2
    rcases mem_image.mp hy1 with ⟨z₁, hz₁, rfl⟩
    rcases mem_image.mp hy2 with ⟨z₂, hz₂, hfz⟩
    obtain hzeq : z₂ = z₁ := hfinj hfz
    subst hzeq
    cases z₂ with
    | inl x =>
        have hx1 : x ∈ s01.1 := expansion_edge_inl_mem_iff.mp hz₁
        have hx2 : x ∈ s34.1 := expansion_edge_inl_mem_iff.mp hz₂
        fin_cases x <;> simp [s01, s34] at hx1 hx2
    | inr p =>
        have h1 : p.1 = s01 := expansion_edge_inr_mem_iff.mp hz₁
        have h2 : p.1 = s34 := expansion_edge_inr_mem_iff.mp hz₂
        exact absurd (h1.symm.trans h2) (by decide)

end StarsAndPaths

/-! ### 3. Steiner System Counting -/

section SteinerCounting

private lemma two_mul_choose_two_eq (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
  rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd]

/-- In any `r`-uniform hypergraph `H` (`2 ≤ r`) whose hyperedge family forms a Steiner `2`-design
`S(2, r, n)` (`H.edges.IsBIBD n r 1`), `#H.edges = n.choose 2 / r.choose 2` and
`#H.edges = (n * (n - 1)) / (r * (r - 1))`. -/
theorem steiner_card_edges_eq {V : Type*} [Fintype V] {r n : ℕ} (hr : 2 ≤ r)
    {H : UniformHypergraph r V} (hB : H.edges.IsBIBD n r 1) :
    #H.edges = n.choose 2 / r.choose 2 ∧ #H.edges = (n * (n - 1)) / (r * (r - 1)) := by
  have hmul : #H.edges * r.choose 2 = n.choose 2 := card_edges_mul_choose_of_isBIBD hB
  have hpos_ch : 0 < r.choose 2 := Nat.choose_pos hr
  have h1 : #H.edges = n.choose 2 / r.choose 2 := by
    rw [← hmul, Nat.mul_div_cancel _ hpos_ch]
  have hmul2 : #H.edges * (r * (r - 1)) = n * (n - 1) := by
    have h2 : 2 * (#H.edges * r.choose 2) = 2 * n.choose 2 := congrArg (2 * ·) hmul
    rw [← mul_assoc, mul_comm 2 #H.edges, mul_assoc, two_mul_choose_two_eq,
      two_mul_choose_two_eq] at h2
    exact h2
  have hpos_mul : 0 < r * (r - 1) := Nat.mul_pos (by omega) (by omega)
  have h2 : #H.edges = (n * (n - 1)) / (r * (r - 1)) := by
    rw [← hmul2, Nat.mul_div_cancel _ hpos_mul]
  exact ⟨h1, h2⟩

/-- Real-valued hyperedge count in a Steiner `2`-design `S(2, r, n)` (`2 ≤ r`):
`(#H.edges : ℝ) = (n.choose 2 : ℝ) / (r.choose 2 : ℝ)` and
`(#H.edges : ℝ) = ((n : ℝ) * ((n : ℝ) - 1)) / ((r : ℝ) * ((r : ℝ) - 1))`. -/
theorem steiner_card_edges_real_eq {V : Type*} [Fintype V] {r n : ℕ} (hr : 2 ≤ r)
    {H : UniformHypergraph r V} (hB : H.edges.IsBIBD n r 1) :
    (#H.edges : ℝ) = (n.choose 2 : ℝ) / (r.choose 2 : ℝ) ∧
      (#H.edges : ℝ) = ((n : ℝ) * ((n : ℝ) - 1)) / ((r : ℝ) * ((r : ℝ) - 1)) := by
  have hmul : #H.edges * r.choose 2 = n.choose 2 := card_edges_mul_choose_of_isBIBD hB
  have hpos_ch : (0 : ℝ) < (r.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos hr
  have h1 : (#H.edges : ℝ) = (n.choose 2 : ℝ) / (r.choose 2 : ℝ) := by
    rw [eq_div_iff hpos_ch.ne']
    exact_mod_cast hmul
  have hpos_r : (0 : ℝ) < (r : ℝ) * ((r : ℝ) - 1) := by
    have hr1 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    nlinarith
  have h2 : (#H.edges : ℝ) = ((n : ℝ) * ((n : ℝ) - 1)) / ((r : ℝ) * ((r : ℝ) - 1)) := by
    rw [eq_div_iff hpos_r.ne']
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hc : #H.edges = 0 := by
        have hpos_ch' : 0 < r.choose 2 := Nat.choose_pos hr
        have h0 : #H.edges * r.choose 2 = 0 := by simpa using hmul
        exact (Nat.mul_eq_zero.mp h0).resolve_right hpos_ch'.ne'
      simp [hc]
    · have hmul2 : #H.edges * (r * (r - 1)) = n * (n - 1) := by
        have h2' : 2 * (#H.edges * r.choose 2) = 2 * n.choose 2 := congrArg (2 * ·) hmul
        rw [← mul_assoc, mul_comm 2 #H.edges, mul_assoc, two_mul_choose_two_eq,
          two_mul_choose_two_eq] at h2'
        exact h2'
      have hm : (#H.edges : ℝ) * ((r : ℝ) * ((r - 1 : ℕ) : ℝ)) =
          (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by
        exact_mod_cast hmul2
      rwa [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_sub hn, Nat.cast_one] at hm
  exact ⟨h1, h2⟩

/-- In any `r`-uniform hypergraph `H` (`2 ≤ r`) whose hyperedge family forms a Steiner `2`-design
`S(2, r, n)`, every vertex `v : V` has degree `(n - 1) / (r - 1)`. -/
theorem steiner_degree_eq {V : Type*} [Fintype V] [DecidableEq V] {r n : ℕ} (hr : 2 ≤ r)
    {H : UniformHypergraph r V} (hB : H.edges.IsBIBD n r 1) (v : V) :
    H.degree v = (n - 1) / (r - 1) := by
  have hmul := degree_mul_sub_one_of_isBIBD hB v
  rw [← hmul, Nat.mul_div_cancel _ (by omega : 0 < r - 1)]

/-- Real-valued vertex degree in a Steiner `2`-design `S(2, r, n)` (`2 ≤ r`): every vertex `v : V`
satisfies `(H.degree v : ℝ) = ((n : ℝ) - 1) / ((r : ℝ) - 1)`. -/
theorem steiner_degree_real_eq {V : Type*} [Fintype V] [DecidableEq V] {r n : ℕ} (hr : 2 ≤ r)
    {H : UniformHypergraph r V} (hB : H.edges.IsBIBD n r 1) (v : V) :
    (H.degree v : ℝ) = ((n : ℝ) - 1) / ((r : ℝ) - 1) := by
  have hn : 1 ≤ n := hB.card_ground ▸ Fintype.card_pos_iff.mpr ⟨v⟩
  have hpos_r : (0 : ℝ) < (r : ℝ) - 1 := by
    have hr' : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  rw [eq_div_iff hpos_r.ne']
  have hm : (H.degree v : ℝ) * ((r - 1 : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) := by
    exact_mod_cast degree_mul_sub_one_of_isBIBD hB v
  rwa [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_sub hn, Nat.cast_one] at hm

end SteinerCounting

/-! ### 4. Concrete Affine Plane Witness `S(2, 3, 9)` -/

section HesseAffinePlane

/-- Explicit list of the `12` affine lines of $\mathrm{AG}(2, 3)$ on `Fin (3 ^ 2)`. -/
def hesseRawLines : List (List (Fin (3 ^ 2))) :=
  [[0, 1, 2], [3, 4, 5], [6, 7, 8],
   [0, 3, 6], [1, 4, 7], [2, 5, 8],
   [0, 4, 8], [1, 5, 6], [2, 3, 7],
   [0, 5, 7], [1, 3, 8], [2, 4, 6]]

lemma hesseRawLines_def :
    hesseRawLines =
      ([[0, 1, 2], [3, 4, 5], [6, 7, 8],
        [0, 3, 6], [1, 4, 7], [2, 5, 8],
        [0, 4, 8], [1, 5, 6], [2, 3, 7],
        [0, 5, 7], [1, 3, 8], [2, 4, 6]] : List (List (Fin (3 ^ 2)))) := by
  rfl

/-- The `12` lines of the affine plane $\mathrm{AG}(2, 3)$ on `Fin (3 ^ 2)`, forming a concrete
Steiner system $S(2, 3, 9)$. -/
def hesseBlocks : Finset (Finset (Fin (3 ^ 2))) :=
  (hesseRawLines.map List.toFinset).toFinset

lemma hesseBlocks_def :
    hesseBlocks = (hesseRawLines.map List.toFinset).toFinset := by
  rfl

private lemma hesseRawLines_nodup_len :
    ∀ L ∈ hesseRawLines, L.Nodup ∧ L.length = 3 := by
  rw [hesseRawLines_def]
  decide

private lemma hesseRawLines_pair_count :
    ∀ x : Fin (3 ^ 2), ∀ y : Fin (3 ^ 2), x ≠ y →
      (hesseRawLines.filter (fun L ↦ decide (x ∈ L ∧ y ∈ L))).length = 1 := by
  rw [hesseRawLines_def]
  decide

lemma triple_mem_hesseBlocks {a b c : Fin (3 ^ 2)}
    (h : [a, b, c] ∈ hesseRawLines) :
    ({a, b, c} : Finset (Fin (3 ^ 2))) ∈ hesseBlocks := by
  rw [hesseBlocks_def, List.mem_toFinset, List.mem_map]
  refine ⟨[a, b, c], h, ?_⟩
  simp

/-- `hesseBlocks` is a `(9, 3, 1)` balanced incomplete block design (`S(2, 3, 9)`). -/
theorem hesseBlocks_isBIBD : hesseBlocks.IsBIBD (3 ^ 2) 3 1 := by
  rw [Finset.isBIBD_iff]
  refine ⟨Fintype.card_fin (3 ^ 2), Nat.one_pos, ?_, ?_⟩
  · intro B hB
    rw [hesseBlocks_def, List.mem_toFinset, List.mem_map] at hB
    obtain ⟨L, hL, rfl⟩ := hB
    obtain ⟨hnodup, hlen⟩ := hesseRawLines_nodup_len L hL
    rw [List.toFinset_card_of_nodup hnodup, hlen]
  · intro T hT
    obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp hT
    obtain ⟨L₀, hL₀⟩ := List.length_eq_one_iff.mp (hesseRawLines_pair_count x y hxy)
    have hL₀_mem : L₀ ∈ hesseRawLines ∧ x ∈ L₀ ∧ y ∈ L₀ := by
      have hm : L₀ ∈ hesseRawLines.filter (fun L ↦ decide (x ∈ L ∧ y ∈ L)) := by
        rw [hL₀]; exact List.mem_singleton_self L₀
      simpa using hm
    suffices hEq : hesseBlocks.filter ({x, y} ⊆ ·) = {L₀.toFinset} by
      simp [hEq]
    ext B
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hB, hsub⟩
      rw [hesseBlocks_def, List.mem_toFinset, List.mem_map] at hB
      obtain ⟨L, hL, rfl⟩ := hB
      have hxL : x ∈ L := List.mem_toFinset.mp (hsub (by simp))
      have hyL : y ∈ L := List.mem_toFinset.mp (hsub (by simp))
      have hLf : L ∈ hesseRawLines.filter (fun M ↦ decide (x ∈ M ∧ y ∈ M)) :=
        List.mem_filter.mpr ⟨hL, decide_eq_true ⟨hxL, hyL⟩⟩
      rw [hL₀, List.mem_singleton] at hLf
      rw [hLf]
    · rintro rfl
      refine ⟨?_, ?_⟩
      · rw [hesseBlocks_def, List.mem_toFinset, List.mem_map]
        exact ⟨L₀, hL₀_mem.1, rfl⟩
      · intro z hz
        rw [List.mem_toFinset]
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact hL₀_mem.2.1
        · exact hL₀_mem.2.2

/-- The `3`-uniform hypergraph on `Fin (3 ^ 2)` associated to `hesseBlocks` (`S(2, 3, 9)`). -/
def hesseHypergraph : UniformHypergraph 3 (Fin (3 ^ 2)) :=
  ofBIBD hesseBlocks_isBIBD

lemma hesseHypergraph_def : hesseHypergraph = ofBIBD hesseBlocks_isBIBD := by
  rfl

@[simp]
lemma edges_hesseHypergraph : hesseHypergraph.edges = hesseBlocks := by
  rw [hesseHypergraph_def, edges_ofBIBD]

end HesseAffinePlane

end Papers.arxiv_2601_17325
