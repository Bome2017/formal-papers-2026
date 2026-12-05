module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prateek R. Srivastava, "A Ten-Vertex
   Counterexample to a Conjecture on Unstable Graphs", arXiv:2608.15281,
   https://arxiv.org/abs/2608.15281. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_15281.Defs

import PaperLib.Combinatorics.SimpleGraph.PendantPruning

/-!
# Complete Enumeration of Simple Cycles in the Ten-Vertex Graph

Formalizes the second half of Section 2 of `arXiv:2608.15281`:

1. Pendant elimination for vertices `8` and `9` (`7` and `8` in `0`-based indexing) and the
   pendant path `5, 7, 9` (`4, 6, 8`), showing that none of `{6, 7, 8}` can lie on any simple
   cycle of `tenVertexGraph`.
2. Reduction after deleting `{6, 7, 8}` (`{7, 8, 9}`) to the theta graph on
   `{0, 1, 2, 3, 4, 5, 9}` (`{1, 2, 3, 4, 5, 6, 10}`), consisting of the three internally disjoint
   paths between `3` (`4`) and `9` (`10`):
   `thetaPath1` (`4, 2, 1, 10`, length `3`), `thetaPath2` (`4, 3, 6, 10`, length `3`), and
   `thetaPath3` (`4, 5, 10`, length `2`).
3. Proof that every simple cycle of `tenVertexGraph` is the union of two of these three paths,
   so `tenVertexGraph.allSimpleCycles` consists of exactly three simple cycles of lengths
   `{5, 5, 6}` (`3 + 3 = 6`, `3 + 2 = 5`, `3 + 2 = 5`).

## Main declarations

- `Papers.arxiv_2608_15281.thetaPath1`,
  `Papers.arxiv_2608_15281.thetaPath2`,
  `Papers.arxiv_2608_15281.thetaPath3`
- `Papers.arxiv_2608_15281.thetaPath1Edges`,
  `Papers.arxiv_2608_15281.thetaPath2Edges`,
  `Papers.arxiv_2608_15281.thetaPath3Edges`,
  `Papers.arxiv_2608_15281.tenVertexEdges_sdiff_pendant_eq_theta`
- `Papers.arxiv_2608_15281.thetaCycle12`,
  `Papers.arxiv_2608_15281.thetaCycle13`,
  `Papers.arxiv_2608_15281.thetaCycle23`
- `Papers.arxiv_2608_15281.simpleCycle_eq_thetaCycle`,
  `Papers.arxiv_2608_15281.allSimpleCycles_tenVertexGraph`,
  `Papers.arxiv_2608_15281.card_allSimpleCycles_tenVertexGraph`,
  `Papers.arxiv_2608_15281.lengths_allSimpleCycles_tenVertexGraph`,
  `Papers.arxiv_2608_15281.simpleCycle_length_eq_five_or_six`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2608.15281`), Abstract (line 26)
and Section 2 (lines 97–109): leaf and pendant-path elimination (`7, 8, 9`), theta-graph reduction
to three internally disjoint paths from `4` to `10` of lengths `3, 3, 2`, and exact enumeration of
the three simple cycles of lengths `3 + 3 = 6`, `3 + 2 = 5`, `3 + 2 = 5`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_15281

open Finset Function SimpleGraph

/-! ### 1. Pendant and Pendant-Path Elimination -/

private lemma notMem_cycle_edges_of_degree_eq_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v : V} (hdeg : G.degree v = 1)
    (γ : G.SimpleCycle) {e : Sym2 V} (he : e ∈ γ.edges) : v ∉ e := by
  classical
  intro hv
  obtain ⟨u, c, hc, rfl⟩ := γ.exists_ofWalk_eq
  have hec : e ∈ c.edges := (SimpleCycle.mem_edges_ofWalk_iff c hc e).mp he
  have hvc : v ∈ c.support := by
    induction e using Sym2.ind with
    | _ a b =>
      rcases Sym2.mem_iff.mp hv with rfl | rfl
      · exact c.fst_mem_support_of_mem_edges hec
      · exact c.snd_mem_support_of_mem_edges hec
  have h2 := SimpleGraph.two_le_degree_of_mem_cycle_support hc hvc
  omega

private lemma cycle_edges_subset_tenVertexEdges (γ : tenVertexGraph.SimpleCycle) :
    γ.edges ⊆ tenVertexEdges := by
  intro e he
  rw [← edgeFinset_tenVertexGraph, mem_edgeFinset]
  exact γ.edges_subset_edgeSet he

private lemma notMem_cycle_edges_7 (γ : tenVertexGraph.SimpleCycle) {e : Sym2 (Fin 10)}
    (he : e ∈ γ.edges) : (7 : Fin 10) ∉ e :=
  notMem_cycle_edges_of_degree_eq_one degree_tenVertexGraph_7 γ he

private lemma notMem_cycle_edges_8 (γ : tenVertexGraph.SimpleCycle) {e : Sym2 (Fin 10)}
    (he : e ∈ γ.edges) : (8 : Fin 10) ∉ e :=
  notMem_cycle_edges_of_degree_eq_one degree_tenVertexGraph_8 γ he

private lemma pair_6_8_notMem_cycle (γ : tenVertexGraph.SimpleCycle) :
    s((6 : Fin 10), 8) ∉ γ.edges :=
  fun h ↦ notMem_cycle_edges_8 γ h (by simp)

private lemma pair_7_9_notMem_cycle (γ : tenVertexGraph.SimpleCycle) :
    s((7 : Fin 10), 9) ∉ γ.edges :=
  fun h ↦ notMem_cycle_edges_7 γ h (by simp)

private lemma notMem_cycle_edges_6 (γ : tenVertexGraph.SimpleCycle) {e : Sym2 (Fin 10)}
    (he : e ∈ γ.edges) : (6 : Fin 10) ∉ e := by
  intro hv
  have hcard2 := γ.card_edges_incident_of_mem ⟨e, he, hv⟩
  have hsub : (γ.edges.filter fun e' ↦ (6 : Fin 10) ∈ e') ⊆ {s(4, 6)} := by
    intro e' he'
    rw [Finset.mem_filter] at he'
    have he'_ten : e' ∈ tenVertexEdges := cycle_edges_subset_tenVertexEdges γ he'.1
    have hcases : ∀ x ∈ tenVertexEdges, (6 : Fin 10) ∈ x →
        x = s(4, 6) ∨ x = s(6, 8) := by
      decide
    rcases hcases e' he'_ten he'.2 with rfl | rfl
    · exact Finset.mem_singleton_self _
    · exact (pair_6_8_notMem_cycle γ he'.1).elim
  have hle := Finset.card_le_card hsub
  rw [hcard2, Finset.card_singleton] at hle
  omega

private lemma pair_4_6_notMem_cycle (γ : tenVertexGraph.SimpleCycle) :
    s((4 : Fin 10), 6) ∉ γ.edges :=
  fun h ↦ notMem_cycle_edges_6 γ h (by simp)

/-- None of the vertices `{6, 7, 8}` (`{7, 8, 9}` in `1`-based indexing) belongs to any edge of
any simple cycle of `tenVertexGraph`. -/
theorem notMem_simpleCycle_edges_pendantVertices (γ : tenVertexGraph.SimpleCycle)
    {e : Sym2 (Fin 10)} (he : e ∈ γ.edges) :
    (6 : Fin 10) ∉ e ∧ (7 : Fin 10) ∉ e ∧ (8 : Fin 10) ∉ e :=
  ⟨notMem_cycle_edges_6 γ he, notMem_cycle_edges_7 γ he, notMem_cycle_edges_8 γ he⟩

/-! ### 2. Theta-Graph Paths and Decomposition -/

/-- First path `4, 2, 1, 10` (`3 → 1 → 0 → 9`, length `3`) from `3` to `9` in `tenVertexGraph`. -/
def thetaPath1 : tenVertexGraph.Walk 3 9 :=
  Walk.cons (by decide : tenVertexGraph.Adj 3 1)
    (Walk.cons (by decide : tenVertexGraph.Adj 1 0)
      (Walk.cons (by decide : tenVertexGraph.Adj 0 9) Walk.nil))

/-- Second path `4, 3, 6, 10` (`3 → 2 → 5 → 9`, length `3`) from `3` to `9` in `tenVertexGraph`. -/
def thetaPath2 : tenVertexGraph.Walk 3 9 :=
  Walk.cons (by decide : tenVertexGraph.Adj 3 2)
    (Walk.cons (by decide : tenVertexGraph.Adj 2 5)
      (Walk.cons (by decide : tenVertexGraph.Adj 5 9) Walk.nil))

/-- Third path `4, 5, 10` (`3 → 4 → 9`, length `2`) from `3` to `9` in `tenVertexGraph`. -/
def thetaPath3 : tenVertexGraph.Walk 3 9 :=
  Walk.cons (by decide : tenVertexGraph.Adj 3 4)
    (Walk.cons (by decide : tenVertexGraph.Adj 4 9) Walk.nil)

@[simp]
theorem length_thetaPath1 : thetaPath1.length = 3 := by rfl

@[simp]
theorem length_thetaPath2 : thetaPath2.length = 3 := by rfl

@[simp]
theorem length_thetaPath3 : thetaPath3.length = 2 := by rfl

/-- `thetaPath1` is a simple path. -/
theorem thetaPath1_isPath : thetaPath1.IsPath := Walk.IsPath.mk' (by decide)

/-- `thetaPath2` is a simple path. -/
theorem thetaPath2_isPath : thetaPath2.IsPath := Walk.IsPath.mk' (by decide)

/-- `thetaPath3` is a simple path. -/
theorem thetaPath3_isPath : thetaPath3.IsPath := Walk.IsPath.mk' (by decide)

/-- `thetaPath1`, `thetaPath2`, and `thetaPath3` are pairwise internally disjoint, meeting only at
their common endpoints `3` and `9` (`4` and `10` in `{1, ..., 10}`). -/
theorem thetaPaths_internallyDisjoint :
    thetaPath1.support.toFinset ∩ thetaPath2.support.toFinset = {3, 9} ∧
      thetaPath1.support.toFinset ∩ thetaPath3.support.toFinset = {3, 9} ∧
      thetaPath2.support.toFinset ∩ thetaPath3.support.toFinset = {3, 9} := by
  decide

/-- Edge set of the first path `4, 2, 1, 10` (`3 - 1 - 0 - 9`, length `3`). -/
def thetaPath1Edges : Finset (Sym2 (Fin 10)) :=
  {s(3, 1), s(1, 0), s(0, 9)}

/-- Edge set of the second path `4, 3, 6, 10` (`3 - 2 - 5 - 9`, length `3`). -/
def thetaPath2Edges : Finset (Sym2 (Fin 10)) :=
  {s(3, 2), s(2, 5), s(5, 9)}

/-- Edge set of the third path `4, 5, 10` (`3 - 4 - 9`, length `2`). -/
def thetaPath3Edges : Finset (Sym2 (Fin 10)) :=
  {s(3, 4), s(4, 9)}

/-- Deleting the three edges incident to `{6, 7, 8}` (`{7, 8, 9}` in `{1, ..., 10}`) leaves
precisely the union of the three theta-graph path edge sets. -/
theorem tenVertexEdges_sdiff_pendant_eq_theta :
    tenVertexEdges \ {s(4, 6), s(6, 8), s(7, 9)} =
      thetaPath1Edges ∪ thetaPath2Edges ∪ thetaPath3Edges := by
  decide

private lemma mem_cycle_edges_iff_of_degree_two (γ : tenVertexGraph.SimpleCycle) {v : Fin 10}
    {e₁ e₂ : Sym2 (Fin 10)} (hne : e₁ ≠ e₂) (hv₁ : v ∈ e₁) (hv₂ : v ∈ e₂)
    (honly : ∀ e ∈ γ.edges, v ∈ e → e = e₁ ∨ e = e₂) :
    e₁ ∈ γ.edges ↔ e₂ ∈ γ.edges := by
  have dir : ∀ {a b : Sym2 (Fin 10)}, a ≠ b → v ∈ a →
      (∀ e ∈ γ.edges, v ∈ e → e = a ∨ e = b) → a ∈ γ.edges → b ∈ γ.edges := by
    intro a b hab hva hall ha
    by_contra hb
    have hcard2 := γ.card_edges_incident_of_mem ⟨a, ha, hva⟩
    have hsub : (γ.edges.filter fun e ↦ v ∈ e) ⊆ {a} := by
      intro e he
      rw [Finset.mem_filter] at he
      rcases hall e he.1 he.2 with rfl | rfl
      · exact Finset.mem_singleton_self _
      · exact (hb he.1).elim
    have hle := Finset.card_le_card hsub
    rw [hcard2, Finset.card_singleton] at hle
    omega
  exact ⟨dir hne hv₁ honly, dir hne.symm hv₂ (fun e he hv ↦ (honly e he hv).symm)⟩

private lemma path1_edge_iff_3_1 (γ : tenVertexGraph.SimpleCycle) :
    (s((3 : Fin 10), 1) ∈ γ.edges ↔ s((1 : Fin 10), 0) ∈ γ.edges) ∧
      (s((1 : Fin 10), 0) ∈ γ.edges ↔ s((0 : Fin 10), 9) ∈ γ.edges) := by
  have h1 : ∀ e ∈ tenVertexEdges, (1 : Fin 10) ∈ e → e = s(3, 1) ∨ e = s(1, 0) := by decide
  have h0 : ∀ e ∈ tenVertexEdges, (0 : Fin 10) ∈ e → e = s(1, 0) ∨ e = s(0, 9) := by decide
  refine ⟨mem_cycle_edges_iff_of_degree_two (v := 1) γ (by decide) (by simp) (by simp)
      (fun e he hv ↦ h1 e (cycle_edges_subset_tenVertexEdges γ he) hv),
    mem_cycle_edges_iff_of_degree_two (v := 0) γ (by decide) (by simp) (by simp)
      (fun e he hv ↦ h0 e (cycle_edges_subset_tenVertexEdges γ he) hv)⟩

private lemma path2_edge_iff_3_2 (γ : tenVertexGraph.SimpleCycle) :
    (s((3 : Fin 10), 2) ∈ γ.edges ↔ s((2 : Fin 10), 5) ∈ γ.edges) ∧
      (s((2 : Fin 10), 5) ∈ γ.edges ↔ s((5 : Fin 10), 9) ∈ γ.edges) := by
  have h2 : ∀ e ∈ tenVertexEdges, (2 : Fin 10) ∈ e → e = s(3, 2) ∨ e = s(2, 5) := by decide
  have h5 : ∀ e ∈ tenVertexEdges, (5 : Fin 10) ∈ e → e = s(2, 5) ∨ e = s(5, 9) := by decide
  refine ⟨mem_cycle_edges_iff_of_degree_two (v := 2) γ (by decide) (by simp) (by simp)
      (fun e he hv ↦ h2 e (cycle_edges_subset_tenVertexEdges γ he) hv),
    mem_cycle_edges_iff_of_degree_two (v := 5) γ (by decide) (by simp) (by simp)
      (fun e he hv ↦ h5 e (cycle_edges_subset_tenVertexEdges γ he) hv)⟩

private lemma path3_edge_iff_3_4 (γ : tenVertexGraph.SimpleCycle) :
    s((3 : Fin 10), 4) ∈ γ.edges ↔ s((4 : Fin 10), 9) ∈ γ.edges := by
  have h4 : ∀ e ∈ tenVertexEdges, (4 : Fin 10) ∈ e →
      e = s(3, 4) ∨ e = s(4, 9) ∨ e = s(4, 6) := by decide
  refine mem_cycle_edges_iff_of_degree_two (v := 4) γ (by decide) (by simp) (by simp) ?_
  intro e he hv
  rcases h4 e (cycle_edges_subset_tenVertexEdges γ he) hv with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact (pair_4_6_notMem_cycle γ he).elim

private lemma cycle_edges_theta_cases (γ : tenVertexGraph.SimpleCycle) :
    γ.edges = thetaPath1Edges ∪ thetaPath2Edges ∨
      γ.edges = thetaPath1Edges ∪ thetaPath3Edges ∨
      γ.edges = thetaPath2Edges ∪ thetaPath3Edges := by
  have hp1 := path1_edge_iff_3_1 γ
  have hp2 := path2_edge_iff_3_2 γ
  have hp3 := path3_edge_iff_3_4 γ
  have hcov : ∀ e ∈ tenVertexEdges,
      e = s(4, 6) ∨ e = s(6, 8) ∨ e = s(7, 9) ∨
        e ∈ thetaPath1Edges ∪ thetaPath2Edges ∪ thetaPath3Edges := by
    decide
  have hsub_union : γ.edges ⊆ thetaPath1Edges ∪ thetaPath2Edges ∪ thetaPath3Edges := by
    intro e he
    rcases hcov e (cycle_edges_subset_tenVertexEdges γ he) with rfl | rfl | rfl | hmem
    · exact (pair_4_6_notMem_cycle γ he).elim
    · exact (pair_6_8_notMem_cycle γ he).elim
    · exact (pair_7_9_notMem_cycle γ he).elim
    · exact hmem
  have hne : γ.edges.Nonempty := by
    rw [← Finset.card_pos, ← γ.length_def]
    have h3 := γ.three_le_length
    omega
  have hex3 : ∃ e ∈ γ.edges, (3 : Fin 10) ∈ e := by
    obtain ⟨e₀, he₀⟩ := hne
    have hmem := hsub_union he₀
    simp only [thetaPath1Edges, thetaPath2Edges, thetaPath3Edges, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with ((rfl | rfl | rfl) | (rfl | rfl | rfl)) | (rfl | rfl)
    · exact ⟨s(3, 1), he₀, by simp⟩
    · exact ⟨s(3, 1), hp1.1.mpr he₀, by simp⟩
    · exact ⟨s(3, 1), hp1.1.mpr (hp1.2.mpr he₀), by simp⟩
    · exact ⟨s(3, 2), he₀, by simp⟩
    · exact ⟨s(3, 2), hp2.1.mpr he₀, by simp⟩
    · exact ⟨s(3, 2), hp2.1.mpr (hp2.2.mpr he₀), by simp⟩
    · exact ⟨s(3, 4), he₀, by simp⟩
    · exact ⟨s(3, 4), hp3.mpr he₀, by simp⟩
  have hcard3 := γ.card_edges_incident_of_mem hex3
  have h3_only : ∀ e ∈ tenVertexEdges, (3 : Fin 10) ∈ e →
      e = s(3, 1) ∨ e = s(3, 2) ∨ e = s(3, 4) := by decide
  have hfilt : γ.edges.filter (fun e ↦ (3 : Fin 10) ∈ e) =
      ({s(3, 1), s(3, 2), s(3, 4)} : Finset (Sym2 (Fin 10))).filter (· ∈ γ.edges) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨he, hv⟩
      exact ⟨h3_only e (cycle_edges_subset_tenVertexEdges γ he) hv, he⟩
    · rintro ⟨rfl | rfl | rfl, he⟩ <;> exact ⟨he, by simp⟩
  rw [hfilt] at hcard3
  have hpair_eq : ∀ (b₁ b₂ b₃ : Bool),
      (({s(3, 1), s(3, 2), s(3, 4)} : Finset (Sym2 (Fin 10))).filter
        (fun e ↦ if e = s(3, 1) then b₁ else if e = s(3, 2) then b₂ else b₃)).card = 2 →
      (b₁ = true ∧ b₂ = true ∧ b₃ = false) ∨
        (b₁ = true ∧ b₂ = false ∧ b₃ = true) ∨
        (b₁ = false ∧ b₂ = true ∧ b₃ = true) := by
    decide
  classical
  have hb := hpair_eq
    (decide (s((3 : Fin 10), 1) ∈ γ.edges))
    (decide (s((3 : Fin 10), 2) ∈ γ.edges))
    (decide (s((3 : Fin 10), 4) ∈ γ.edges))
    (by
      convert hcard3 using 2
      ext e
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      refine and_congr_right fun he ↦ ?_
      rcases he with rfl | rfl | rfl
      · simp
      · simp [show s((3 : Fin 10), 2) ≠ s(3, 1) by decide]
      · simp [show s((3 : Fin 10), 4) ≠ s(3, 1) by decide,
          show s((3 : Fin 10), 4) ≠ s(3, 2) by decide])
  simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hb
  rcases hb with ⟨h1, h2, hn3⟩ | ⟨h1, hn2, h3⟩ | ⟨hn1, h2, h3⟩
  · left
    ext e
    constructor
    · intro he
      rcases Finset.mem_union.mp (hsub_union he) with h12 | h3mem
      · exact h12
      · exfalso
        simp only [thetaPath3Edges, Finset.mem_insert, Finset.mem_singleton] at h3mem
        rcases h3mem with rfl | rfl
        · exact hn3 he
        · exact hn3 (hp3.mpr he)
    · intro he
      simp only [thetaPath1Edges, thetaPath2Edges, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton] at he
      rcases he with (rfl | rfl | rfl) | (rfl | rfl | rfl)
      · exact h1
      · exact hp1.1.mp h1
      · exact hp1.2.mp (hp1.1.mp h1)
      · exact h2
      · exact hp2.1.mp h2
      · exact hp2.2.mp (hp2.1.mp h2)
  · right; left
    ext e
    constructor
    · intro he
      rcases Finset.mem_union.mp (hsub_union he) with h12 | h3mem
      · rcases Finset.mem_union.mp h12 with h1mem | h2mem
        · exact Finset.mem_union_left _ h1mem
        · exfalso
          simp only [thetaPath2Edges, Finset.mem_insert, Finset.mem_singleton] at h2mem
          rcases h2mem with rfl | rfl | rfl
          · exact hn2 he
          · exact hn2 (hp2.1.mpr he)
          · exact hn2 (hp2.1.mpr (hp2.2.mpr he))
      · exact Finset.mem_union_right _ h3mem
    · intro he
      simp only [thetaPath1Edges, thetaPath3Edges, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton] at he
      rcases he with (rfl | rfl | rfl) | (rfl | rfl)
      · exact h1
      · exact hp1.1.mp h1
      · exact hp1.2.mp (hp1.1.mp h1)
      · exact h3
      · exact hp3.mp h3
  · right; right
    ext e
    constructor
    · intro he
      rcases Finset.mem_union.mp (hsub_union he) with h12 | h3mem
      · rcases Finset.mem_union.mp h12 with h1mem | h2mem
        · exfalso
          simp only [thetaPath1Edges, Finset.mem_insert, Finset.mem_singleton] at h1mem
          rcases h1mem with rfl | rfl | rfl
          · exact hn1 he
          · exact hn1 (hp1.1.mpr he)
          · exact hn1 (hp1.1.mpr (hp1.2.mpr he))
        · exact Finset.mem_union_left _ h2mem
      · exact Finset.mem_union_right _ h3mem
    · intro he
      simp only [thetaPath2Edges, thetaPath3Edges, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton] at he
      rcases he with (rfl | rfl | rfl) | (rfl | rfl)
      · exact h2
      · exact hp2.1.mp h2
      · exact hp2.2.mp (hp2.1.mp h2)
      · exact h3
      · exact hp3.mp h3

/-! ### 3. Exact Enumeration of the Three Simple Cycles -/

private def thetaWalk12 : tenVertexGraph.Walk 3 3 :=
  thetaPath1.append thetaPath2.reverse

private lemma thetaWalk12_isCycle : thetaWalk12.IsCycle :=
  (Walk.cons_isCycle_iff _ _).mpr ⟨Walk.IsPath.mk' (by decide), by decide⟩

private def thetaWalk13 : tenVertexGraph.Walk 3 3 :=
  thetaPath1.append thetaPath3.reverse

private lemma thetaWalk13_isCycle : thetaWalk13.IsCycle :=
  (Walk.cons_isCycle_iff _ _).mpr ⟨Walk.IsPath.mk' (by decide), by decide⟩

private def thetaWalk23 : tenVertexGraph.Walk 3 3 :=
  thetaPath2.append thetaPath3.reverse

private lemma thetaWalk23_isCycle : thetaWalk23.IsCycle :=
  (Walk.cons_isCycle_iff _ _).mpr ⟨Walk.IsPath.mk' (by decide), by decide⟩

/-- The `6`-cycle formed by combining `thetaPath1` and `thetaPath2` in `tenVertexGraph`. -/
def thetaCycle12 : tenVertexGraph.SimpleCycle :=
  SimpleCycle.ofWalk thetaWalk12 thetaWalk12_isCycle

/-- The `5`-cycle formed by combining `thetaPath1` and `thetaPath3` in `tenVertexGraph`. -/
def thetaCycle13 : tenVertexGraph.SimpleCycle :=
  SimpleCycle.ofWalk thetaWalk13 thetaWalk13_isCycle

/-- The `5`-cycle formed by combining `thetaPath2` and `thetaPath3` in `tenVertexGraph`. -/
def thetaCycle23 : tenVertexGraph.SimpleCycle :=
  SimpleCycle.ofWalk thetaWalk23 thetaWalk23_isCycle

@[simp]
theorem length_thetaCycle12 : thetaCycle12.length = 6 := by
  rw [thetaCycle12, SimpleCycle.length_ofWalk]; rfl

@[simp]
theorem length_thetaCycle13 : thetaCycle13.length = 5 := by
  rw [thetaCycle13, SimpleCycle.length_ofWalk]; rfl

@[simp]
theorem length_thetaCycle23 : thetaCycle23.length = 5 := by
  rw [thetaCycle23, SimpleCycle.length_ofWalk]; rfl

/-- The edge set of `thetaCycle12` is `thetaPath1Edges ∪ thetaPath2Edges`. -/
theorem edges_thetaCycle12 :
    thetaCycle12.edges = thetaPath1Edges ∪ thetaPath2Edges := by
  ext e
  simp only [thetaCycle12, SimpleCycle.mem_edges_ofWalk_iff, thetaWalk12, thetaPath1, thetaPath2,
    thetaPath1Edges, thetaPath2Edges, Walk.reverse_cons, Walk.reverse_nil, Walk.nil_append,
    Walk.cons_append, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil,
    or_false, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  simp only [Sym2.eq_swap (a := (9 : Fin 10)) (b := 5),
    Sym2.eq_swap (a := (5 : Fin 10)) (b := 2),
    Sym2.eq_swap (a := (2 : Fin 10)) (b := 3)]
  tauto

/-- The edge set of `thetaCycle13` is `thetaPath1Edges ∪ thetaPath3Edges`. -/
theorem edges_thetaCycle13 :
    thetaCycle13.edges = thetaPath1Edges ∪ thetaPath3Edges := by
  ext e
  simp only [thetaCycle13, SimpleCycle.mem_edges_ofWalk_iff, thetaWalk13, thetaPath1, thetaPath3,
    thetaPath1Edges, thetaPath3Edges, Walk.reverse_cons, Walk.reverse_nil, Walk.nil_append,
    Walk.cons_append, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil,
    or_false, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  simp only [Sym2.eq_swap (a := (9 : Fin 10)) (b := 4),
    Sym2.eq_swap (a := (4 : Fin 10)) (b := 3)]
  tauto

/-- The edge set of `thetaCycle23` is `thetaPath2Edges ∪ thetaPath3Edges`. -/
theorem edges_thetaCycle23 :
    thetaCycle23.edges = thetaPath2Edges ∪ thetaPath3Edges := by
  ext e
  simp only [thetaCycle23, SimpleCycle.mem_edges_ofWalk_iff, thetaWalk23, thetaPath2, thetaPath3,
    thetaPath2Edges, thetaPath3Edges, Walk.reverse_cons, Walk.reverse_nil, Walk.nil_append,
    Walk.cons_append, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil,
    or_false, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  simp only [Sym2.eq_swap (a := (9 : Fin 10)) (b := 4),
    Sym2.eq_swap (a := (4 : Fin 10)) (b := 3)]
  tauto

private lemma thetaCycle12_ne_13 : thetaCycle12 ≠ thetaCycle13 := fun h ↦ by
  have hlen := congrArg SimpleCycle.length h
  simp at hlen

private lemma thetaCycle12_ne_23 : thetaCycle12 ≠ thetaCycle23 := fun h ↦ by
  have hlen := congrArg SimpleCycle.length h
  simp at hlen

private lemma thetaCycle13_ne_23 : thetaCycle13 ≠ thetaCycle23 := fun h ↦ by
  have hed := congrArg SimpleCycle.edges h
  rw [edges_thetaCycle13, edges_thetaCycle23] at hed
  have hmem : s((3 : Fin 10), 1) ∈ thetaPath1Edges ∪ thetaPath3Edges := by
    simp [thetaPath1Edges]
  rw [hed] at hmem
  revert hmem; decide

/-- Every unoriented simple cycle of `tenVertexGraph` is one of `thetaCycle12`, `thetaCycle13`, or
`thetaCycle23`. -/
theorem simpleCycle_eq_thetaCycle (γ : tenVertexGraph.SimpleCycle) :
    γ = thetaCycle12 ∨ γ = thetaCycle13 ∨ γ = thetaCycle23 := by
  rcases cycle_edges_theta_cases γ with h | h | h
  · left; exact SimpleCycle.ext (h.trans edges_thetaCycle12.symm)
  · right; left; exact SimpleCycle.ext (h.trans edges_thetaCycle13.symm)
  · right; right; exact SimpleCycle.ext (h.trans edges_thetaCycle23.symm)

/-- The complete finset of unoriented simple cycles of `tenVertexGraph` is
`{thetaCycle12, thetaCycle13, thetaCycle23}`. -/
theorem allSimpleCycles_tenVertexGraph :
    tenVertexGraph.allSimpleCycles = {thetaCycle12, thetaCycle13, thetaCycle23} := by
  ext γ
  simp only [mem_allSimpleCycles, Finset.mem_insert, Finset.mem_singleton, true_iff]
  exact simpleCycle_eq_thetaCycle γ

/-- `tenVertexGraph` has exactly three unoriented simple cycles. -/
theorem card_allSimpleCycles_tenVertexGraph :
    tenVertexGraph.allSimpleCycles.card = 3 := by
  rw [allSimpleCycles_tenVertexGraph, Finset.card_insert_of_notMem,
    Finset.card_pair thetaCycle13_ne_23]
  simp [thetaCycle12_ne_13, thetaCycle12_ne_23]

/-- The multiset of simple-cycle lengths of `tenVertexGraph` is `{5, 5, 6}`. -/
theorem lengths_allSimpleCycles_tenVertexGraph :
    tenVertexGraph.allSimpleCycles.val.map SimpleCycle.length = ({5, 5, 6} : Multiset ℕ) := by
  have hnodup : ({thetaCycle12, thetaCycle13, thetaCycle23} : Finset _).val =
      (thetaCycle12 ::ₘ thetaCycle13 ::ₘ {thetaCycle23} : Multiset _) := by
    rw [Finset.insert_val_of_notMem (by simp [thetaCycle12_ne_13, thetaCycle12_ne_23]),
      Finset.insert_val_of_notMem (by simp [thetaCycle13_ne_23]), Finset.singleton_val]
  rw [allSimpleCycles_tenVertexGraph, hnodup]
  simp only [Multiset.map_cons, Multiset.map_singleton, length_thetaCycle12,
    length_thetaCycle13, length_thetaCycle23]
  decide

/-- Every simple cycle of `tenVertexGraph` has length `5` or `6`. -/
theorem simpleCycle_length_eq_five_or_six (γ : tenVertexGraph.SimpleCycle) :
    γ.length = 5 ∨ γ.length = 6 := by
  rcases simpleCycle_eq_thetaCycle γ with rfl | rfl | rfl
  · exact Or.inr length_thetaCycle12
  · exact Or.inl length_thetaCycle13
  · exact Or.inl length_thetaCycle23

end Papers.arxiv_2608_15281
