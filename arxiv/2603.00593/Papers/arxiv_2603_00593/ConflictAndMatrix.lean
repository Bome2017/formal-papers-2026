module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: András London, "Edge partitions into
   induced-$2K_2$-free bipartite graphs", arXiv:2603.00593 (v1),
   https://arxiv.org/abs/2603.00593v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_00593.Separations
public import PaperLib.Combinatorics.GaleRyser.Basic
public import PaperLib.Combinatorics.GaleRyser.Lonesum
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

import PaperLib.Combinatorics.StructuralDecomposition.SudokuPermMatrix

/-!
# Host-Induced `2K₂` Conflict Graph, Crown Worked Example, and Matrix Viewpoint

Formalizes Sections 7, 7.1, and 8 of András London,
*Edge partitions into induced-$2K_2$-free bipartite graphs* (`arXiv:2603.00593v1`), strictly inside
`namespace Papers.arxiv_2603_00593` and strictly under standard Lean axioms.

## Main declarations

- **Section 7 (`sec:conflict`, `prop:conflict-lb`, `rem:conflict-not-characterization`)**:
  `hostConflictGraph`, `hostConflictGraph_def`, `hostConflictGraph_adj`,
  `hostConflictGraph_adj_iff_of_isBipartiteWith`, `isIndepSet_edgeSet_of_isChainGraph`,
  `colorable_hostConflictGraph_of_hasFerrersPartition`,
  `chromaticNumber_hostConflictGraph_le_ferrersPartitionNum`, `k22EdgeZero`, `k22EdgeOne`,
  `hostConflictGraph_not_characterization_K22`.
- **Section 7.1 (Worked example `H_4 = crownGraph 4`)**:
  `crownUpperGraph`, `crownLowerGraph`, `crownUpperGraph_neighborSet_antitone`,
  `crownLowerGraph_neighborSet_antitone`, `isChainGraph_crownUpperGraph`,
  `isChainGraph_crownLowerGraph`, `chromaticNumber_hostConflictGraph_crownGraph`,
  `chromaticNumber_hostConflictGraph_eq_ferrersPartitionNum_crownGraph`,
  `crownGraph_four_worked_example`.
- **Section 8 (`sec:matrix`, `rem:matrix`, `J - I` split, `thm:Kmn-minus-matching` matrix form)**:
  `biadjMatrix`, `biadjMatrix_apply`, `isZeroOneValued_biadjMatrix`, `bipartiteGraphOfMatrix`,
  `IsPermutableFerrersMatrix`, `isPermutableFerrersMatrix_iff_not_hasAlternatingTwoByTwo`,
  `isPermutableFerrersMatrix_iff_exists_rowPrefix`, `isChainGraph_iff_isPermutableFerrersMatrix`,
  `HasMatrixFerrersPartition`, `matrixFerrersPartitionNum`,
  `ferrersPartitionNum_eq_matrixFerrersPartitionNum`, `crownVertexEquiv`, `crownSumGraph`,
  `crownSumGraphIso`, `crownBiadjMatrix`, `biadjMatrix_crownSumGraph`,
  `biadjMatrix_crownSumGraph_four`, `strictUpperMatrix`, `strictLowerMatrix`,
  `hasMatrixFerrersPartition_crownBiadjMatrix_two`, `matrixFerrersPartitionNum_crownBiadjMatrix`,
  `IsPartialPermMatrix`, `matrixFerrersPartitionNum_allOnes_sub_partialPermMatrix`.
- **Non-vacuity witnesses**: `nonvacuity_matrix_three_three`, `nonvacuity_matrix_crown_four`.

## Source correspondence

- `2K2free_LA_ars_revised_v2__1_.tex`:
  Section 7 (`sec:conflict`, `prop:conflict-lb`, `rem:conflict-not-characterization`),
  Section 7.1 (worked example `H_4`), and Section 8 (`sec:matrix`, `rem:matrix`, `J - I` split,
  matrix restatement of `thm:Kmn-minus-matching`).

## Formalization notes

None for the declarations in this module.
-/

@[expose] public section

namespace Papers.arxiv_2603_00593

open SimpleGraph

/-! ### 1. Host-Induced `2K₂` Conflict Graph (`sec:conflict`) -/

section HostConflictGraph

variable {V : Type*}

/-- The **host-induced `2K₂` conflict graph** `C_host(G)` on `G.edgeSet`: two edges `e, f` are
adjacent iff they are distinct and form a `2`-edge induced matching in `G`. -/
def hostConflictGraph (G : SimpleGraph V) : SimpleGraph G.edgeSet where
  Adj e f := e ≠ f ∧ G.IsInducedMatching ({e.1, f.1} : Set (Sym2 V))
  symm := ⟨fun _ _ ⟨hne, hm⟩ ↦ ⟨hne.symm, by rwa [Set.pair_comm]⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

lemma hostConflictGraph_def (G : SimpleGraph V) :
    (hostConflictGraph G).Adj =
      fun e f ↦ e ≠ f ∧ G.IsInducedMatching ({e.1, f.1} : Set (Sym2 V)) := rfl

@[simp, grind =]
lemma hostConflictGraph_adj {G : SimpleGraph V} {e f : G.edgeSet} :
    (hostConflictGraph G).Adj e f ↔ e ≠ f ∧ G.IsInducedMatching ({e.1, f.1} : Set (Sym2 V)) :=
  Iff.rfl

/-- Bipartite characterization of adjacency in `hostConflictGraph G`: when
`G.IsBipartiteWith U W`, edges `s(u, w)` and `s(u', w')` with `u, u' ∈ U` and `w, w' ∈ W` are
adjacent in `hostConflictGraph G` iff `u ≠ u'`, `w ≠ w'`, and `¬ G.Adj u w' ∧ ¬ G.Adj u' w`. -/
theorem hostConflictGraph_adj_iff_of_isBipartiteWith {G : SimpleGraph V} {U W : Set V}
    (hbip : G.IsBipartiteWith U W) {u u' w w' : V} (hu : u ∈ U) (hu' : u' ∈ U)
    (hw : w ∈ W) (hw' : w' ∈ W) (he : s(u, w) ∈ G.edgeSet) (hf : s(u', w') ∈ G.edgeSet) :
    (hostConflictGraph G).Adj ⟨s(u, w), he⟩ ⟨s(u', w'), hf⟩ ↔
      u ≠ u' ∧ w ≠ w' ∧ ¬ G.Adj u w' ∧ ¬ G.Adj u' w := by
  rw [hostConflictGraph_adj]
  refine ⟨fun ⟨hne, hm⟩ ↦ ?_, fun ⟨huu', hww', hnc1, hnc2⟩ ↦ ?_⟩
  · have hne' : s(u, w) ≠ s(u', w') := fun h ↦ hne (Subtype.ext h)
    have h1 : s(u, w) ∈ ({s(u, w), s(u', w')} : Set (Sym2 V)) := Set.mem_insert _ _
    have h2 : s(u', w') ∈ ({s(u, w), s(u', w')} : Set (Sym2 V)) :=
      Set.mem_insert_of_mem _ (Set.mem_singleton _)
    exact ⟨fun h ↦ hm.not_mem_of_ne h1 h2 hne' (Sym2.mem_mk_left u w) (h ▸ Sym2.mem_mk_left u' w'),
      fun h ↦ hm.not_mem_of_ne h1 h2 hne' (Sym2.mem_mk_right u w) (h ▸ Sym2.mem_mk_right u' w'),
      hm.not_adj h1 h2 hne' (Sym2.mem_mk_left u w) (Sym2.mem_mk_right u' w'),
      hm.not_adj h2 h1 hne'.symm (Sym2.mem_mk_left u' w') (Sym2.mem_mk_right u w)⟩
  · have hne : (⟨s(u, w), he⟩ : G.edgeSet) ≠ ⟨s(u', w'), hf⟩ := fun heq ↦ by
      rcases Sym2.eq_iff.mp (congrArg Subtype.val heq) with ⟨h, _⟩ | ⟨h, _⟩
      exacts [huu' h, Set.disjoint_left.mp hbip.disjoint hu (h ▸ hw')]
    have hcross : ∀ ⦃x⦄, x ∈ s(u, w) → ∀ ⦃y⦄, y ∈ s(u', w') → x ≠ y ∧ ¬ G.Adj x y := fun x hx y hy ↦
      by
        rcases Sym2.mem_iff.mp hx with rfl | rfl <;> rcases Sym2.mem_iff.mp hy with rfl | rfl
        exacts [⟨huu', fun h ↦ Set.disjoint_left.mp hbip.disjoint hu' (hbip.mem_of_mem_adj hu h)⟩,
          ⟨fun h ↦ Set.disjoint_left.mp hbip.disjoint hu (h ▸ hw'), hnc1⟩,
          ⟨fun h ↦ Set.disjoint_left.mp hbip.disjoint hu' (h ▸ hw), fun h ↦ hnc2 h.symm⟩,
          ⟨hww', fun h ↦ Set.disjoint_right.mp hbip.disjoint hw' (hbip.mem_of_mem_adj' hw h.symm)⟩]
    refine ⟨hne, fun a ha ↦ (Set.mem_insert_iff.mp ha).elim (· ▸ he)
        (fun ha ↦ (Set.mem_singleton_iff.mp ha) ▸ hf), fun a ha b hb hab x hx y hy ↦ ?_⟩
    rcases Set.mem_insert_iff.mp ha with rfl | ha <;> rcases Set.mem_insert_iff.mp hb with rfl | hb
    · exact absurd rfl hab
    · rw [Set.mem_singleton_iff.mp hb] at hy; exact hcross hx hy
    · rw [Set.mem_singleton_iff.mp ha] at hx
      obtain ⟨hne', hnadj⟩ := hcross hy hx; exact ⟨hne'.symm, fun h ↦ hnadj h.symm⟩
    · exact absurd ((Set.mem_singleton_iff.mp ha).trans (Set.mem_singleton_iff.mp hb).symm) hab

/-- Every chain (Ferrers) subgraph `H ≤ G` has its edge set forming an independent set of
`hostConflictGraph G`. -/
theorem isIndepSet_edgeSet_of_isChainGraph {G H : SimpleGraph V}
    (hle : H ≤ G) (hH : H.IsChainGraph) :
    (hostConflictGraph G).IsIndepSet {e : G.edgeSet | e.1 ∈ H.edgeSet} := fun _ he _ hf hne hadj ↦
  hne (Subtype.ext (isInducedMatching_subsingleton_inter_of_isChainGraph hle hH hadj.2
    ⟨Set.mem_insert _ _, he⟩ ⟨Set.mem_insert_of_mem _ (Set.mem_singleton _), hf⟩))

/-- Any Ferrers `k`-partition of `G` induces a proper `k`-coloring of `hostConflictGraph G`. -/
theorem colorable_hostConflictGraph_of_hasFerrersPartition {G : SimpleGraph V} {k : ℕ}
    (hpart : HasFerrersPartition G k) : (hostConflictGraph G).Colorable k := by
  obtain ⟨_, H, hle, hchain, -, hsup⟩ := hpart
  have hex : ∀ e : G.edgeSet, ∃ i : Fin k, e.1 ∈ (H i).edgeSet := fun ⟨e, he⟩ ↦ by
    induction e using Sym2.ind with | _ u v => exact iSup_adj.mp (hsup.symm ▸ (he : G.Adj u v))
  refine ⟨Coloring.mk (fun e ↦ (hex e).choose) fun {e f} hadj hcol ↦
    isIndepSet_edgeSet_of_isChainGraph (hle (hex e).choose) (hchain (hex e).choose)
      (hex e).choose_spec (hcol ▸ (hex f).choose_spec) hadj.1 hadj⟩

/-- Conflict-graph chromatic lower bound: for every finite graph `G` (in particular every finite
bipartite graph), `χ(C_host(G)) ≤ fp(G)`. -/
theorem chromaticNumber_hostConflictGraph_le_ferrersPartitionNum [Finite V] (G : SimpleGraph V) :
    (hostConflictGraph G).chromaticNumber ≤ ferrersPartitionNum G :=
  (colorable_hostConflictGraph_of_hasFerrersPartition
    (hasFerrersPartition_ferrersPartitionNum G)).chromaticNumber_le

/-- The edge `s(.inl 0, .inr 0)` of `K_{2,2}` (`completeBipartiteGraph (Fin 2) (Fin 2)`). -/
def k22EdgeZero : (completeBipartiteGraph (Fin 2) (Fin 2)).edgeSet := ⟨s(.inl 0, .inr 0), by simp⟩

/-- The opposite edge `s(.inl 1, .inr 1)` of `K_{2,2}` (`completeBipartiteGraph (Fin 2) (Fin 2)`).
-/
def k22EdgeOne : (completeBipartiteGraph (Fin 2) (Fin 2)).edgeSet := ⟨s(.inl 1, .inr 1), by simp⟩

@[simp, grind =]
lemma k22EdgeZero_val : k22EdgeZero.1 = s(Sum.inl (0 : Fin 2), Sum.inr (0 : Fin 2)) := rfl

@[simp, grind =]
lemma k22EdgeOne_val : k22EdgeOne.1 = s(Sum.inl (1 : Fin 2), Sum.inr (1 : Fin 2)) := rfl

/-- Non-sufficiency of the conflict graph on `K_{2,2}`: the two opposite edges `k22EdgeZero` and
`k22EdgeOne` are non-adjacent in `hostConflictGraph` (forming an independent set), yet their
edge-induced subgraph contains an induced `2K₂` and is not a chain graph. -/
theorem hostConflictGraph_not_characterization_K22 :
    ¬ (hostConflictGraph (completeBipartiteGraph (Fin 2) (Fin 2))).Adj k22EdgeZero k22EdgeOne ∧
      (hostConflictGraph (completeBipartiteGraph (Fin 2) (Fin 2))).IsIndepSet
        ({k22EdgeZero, k22EdgeOne} : Set (completeBipartiteGraph (Fin 2) (Fin 2)).edgeSet) ∧
      Nonempty (twoK2Graph ↪g
        subgraphOfEdges (completeBipartiteGraph (Fin 2) (Fin 2))
          {k22EdgeZero.1, k22EdgeOne.1}) ∧
      ¬ (subgraphOfEdges (completeBipartiteGraph (Fin 2) (Fin 2))
          {k22EdgeZero.1, k22EdgeOne.1}).IsChainGraph := by
  have hnadj : ¬ (hostConflictGraph (completeBipartiteGraph (Fin 2) (Fin 2))).Adj
      k22EdgeZero k22EdgeOne := fun ⟨hne, hm⟩ ↦
    hm.not_adj (Set.mem_insert _ _) (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      (fun h ↦ hne (Subtype.ext h)) (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _) (by simp)
  have hind : (hostConflictGraph (completeBipartiteGraph (Fin 2) (Fin 2))).IsIndepSet
      ({k22EdgeZero, k22EdgeOne} : Set _) := fun a ha b hb hne hadj ↦ by
    rcases Set.mem_insert_iff.mp ha with rfl | ha <;> rcases Set.mem_insert_iff.mp hb with rfl | hb
    exacts [hne rfl, hnadj (Set.mem_singleton_iff.mp hb ▸ hadj),
      hnadj ((Set.mem_singleton_iff.mp ha ▸ hadj).symm),
      hne ((Set.mem_singleton_iff.mp ha).trans (Set.mem_singleton_iff.mp hb).symm)]
  have hemb : twoK2Graph ↪g subgraphOfEdges (completeBipartiteGraph (Fin 2) (Fin 2))
      {k22EdgeZero.1, k22EdgeOne.1} :=
    twoK2GraphEmbedding (v₀ := Sum.inl (0 : Fin 2)) (v₁ := Sum.inr (0 : Fin 2))
      (v₂ := Sum.inl (1 : Fin 2)) (v₃ := Sum.inr (1 : Fin 2))
      ⟨by simp, Set.mem_insert _ _⟩ ⟨by simp, Set.mem_insert_of_mem _ (Set.mem_singleton _)⟩
      (by simp) (by simp) (by simp) (by simp)
  exact ⟨hnadj, hind, ⟨hemb⟩, fun hch ↦ hch.isEmpty_twoK2Graph_embedding.false hemb⟩

end HostConflictGraph

/-! ### 2. Worked Example: Crown Graph `H_4` (Section 7.1) -/

section CrownWorkedExample

/-- The strictly upper-index Ferrers part `G⁺ = (U, V, E⁺)` of `crownGraph n`
(`E⁺ = {u_i v_j : i < j}`). -/
def crownUpperGraph (n : ℕ) : SimpleGraph (Fin 2 × Fin n) where
  Adj u v := (u.1 = 0 ∧ v.1 = 1 ∧ u.2 < v.2) ∨ (u.1 = 1 ∧ v.1 = 0 ∧ v.2 < u.2)
  symm := ⟨fun _ _ h ↦ h.elim (fun ⟨h1, h2, h3⟩ ↦ Or.inr ⟨h2, h1, h3⟩)
    (fun ⟨h1, h2, h3⟩ ↦ Or.inl ⟨h2, h1, h3⟩)⟩
  loopless := ⟨fun _ h ↦ h.elim (fun ⟨_, _, h3⟩ ↦ lt_irrefl _ h3) (fun ⟨_, _, h3⟩ ↦ lt_irrefl _ h3)⟩

/-- The strictly lower-index Ferrers part `G⁻ = (U, V, E⁻)` of `crownGraph n`
(`E⁻ = {u_i v_j : j < i}`). -/
def crownLowerGraph (n : ℕ) : SimpleGraph (Fin 2 × Fin n) where
  Adj u v := (u.1 = 0 ∧ v.1 = 1 ∧ v.2 < u.2) ∨ (u.1 = 1 ∧ v.1 = 0 ∧ u.2 < v.2)
  symm := ⟨fun _ _ h ↦ h.elim (fun ⟨h1, h2, h3⟩ ↦ Or.inr ⟨h2, h1, h3⟩)
    (fun ⟨h1, h2, h3⟩ ↦ Or.inl ⟨h2, h1, h3⟩)⟩
  loopless := ⟨fun _ h ↦ h.elim (fun ⟨_, _, h3⟩ ↦ lt_irrefl _ h3) (fun ⟨_, _, h3⟩ ↦ lt_irrefl _ h3)⟩

@[simp, grind =]
lemma crownUpperGraph_adj {n : ℕ} {u v : Fin 2 × Fin n} :
    (crownUpperGraph n).Adj u v ↔
      (u.1 = 0 ∧ v.1 = 1 ∧ u.2 < v.2) ∨ (u.1 = 1 ∧ v.1 = 0 ∧ v.2 < u.2) := Iff.rfl

@[simp, grind =]
lemma crownLowerGraph_adj {n : ℕ} {u v : Fin 2 × Fin n} :
    (crownLowerGraph n).Adj u v ↔
      (u.1 = 0 ∧ v.1 = 1 ∧ v.2 < u.2) ∨ (u.1 = 1 ∧ v.1 = 0 ∧ u.2 < v.2) := Iff.rfl

/-- `crownUpperGraph n` is a spanning subgraph of `crownGraph n`. -/
theorem crownUpperGraph_le_crownGraph (n : ℕ) : crownUpperGraph n ≤ crownGraph n := fun _ _ h ↦
  h.elim (fun ⟨h1, h2, h3⟩ ↦ ⟨by simp [h1, h2], ne_of_lt h3⟩)
    (fun ⟨h1, h2, h3⟩ ↦ ⟨by simp [h1, h2], ne_of_gt h3⟩)

/-- `crownLowerGraph n` is a spanning subgraph of `crownGraph n`. -/
theorem crownLowerGraph_le_crownGraph (n : ℕ) : crownLowerGraph n ≤ crownGraph n := fun _ _ h ↦
  h.elim (fun ⟨h1, h2, h3⟩ ↦ ⟨by simp [h1, h2], ne_of_gt h3⟩)
    (fun ⟨h1, h2, h3⟩ ↦ ⟨by simp [h1, h2], ne_of_lt h3⟩)

/-- In `G⁺ = crownUpperGraph n`, `i₁ ≤ i₂ → N_{G⁺}(u_{i₂}) ⊆ N_{G⁺}(u_{i₁})`. -/
theorem crownUpperGraph_neighborSet_antitone (n : ℕ) {i₁ i₂ : Fin n} (hle : i₁ ≤ i₂) :
    (crownUpperGraph n).neighborSet (0, i₂) ⊆ (crownUpperGraph n).neighborSet (0, i₁) := by
  intro w hw; rcases hw with ⟨_, hw1, hlt⟩ | ⟨h01, _, _⟩
  · exact Or.inl ⟨rfl, hw1, lt_of_le_of_lt hle hlt⟩
  · simp at h01

/-- In `G⁻ = crownLowerGraph n`, `j₁ ≤ j₂ → N_{G⁻}(v_{j₂}) ⊆ N_{G⁻}(v_{j₁})`. -/
theorem crownLowerGraph_neighborSet_antitone (n : ℕ) {j₁ j₂ : Fin n} (hle : j₁ ≤ j₂) :
    (crownLowerGraph n).neighborSet (1, j₂) ⊆ (crownLowerGraph n).neighborSet (1, j₁) := by
  intro u hu; rcases hu with ⟨h10, _, _⟩ | ⟨_, hu0, hlt⟩
  · simp at h10
  · exact Or.inr ⟨rfl, hu0, lt_of_le_of_lt hle hlt⟩

/-- `crownUpperGraph n` is a chain (Ferrers) graph. -/
theorem isChainGraph_crownUpperGraph (n : ℕ) : (crownUpperGraph n).IsChainGraph := by
  rw [isChainGraph_iff_nested_left_of_isBipartiteWith
    ⟨(isBipartiteWith_crownGraph n).disjoint,
      fun _ _ h ↦ (isBipartiteWith_crownGraph n).mem_of_adj (crownUpperGraph_le_crownGraph n h)⟩
    (crownLeft_union_crownRight n)]
  rintro ⟨a, i₁⟩ ha ⟨b, i₂⟩ hb
  have ha0 : a = 0 := ha; have hb0 : b = 0 := hb; subst ha0; subst hb0
  exact (le_total i₁ i₂).elim (fun h ↦ Or.inr (crownUpperGraph_neighborSet_antitone n h))
    (fun h ↦ Or.inl (crownUpperGraph_neighborSet_antitone n h))

/-- `crownLowerGraph n` is a chain (Ferrers) graph. -/
theorem isChainGraph_crownLowerGraph (n : ℕ) : (crownLowerGraph n).IsChainGraph := by
  rw [isChainGraph_iff_nested_right_of_isBipartiteWith
    ⟨(isBipartiteWith_crownGraph n).disjoint,
      fun _ _ h ↦ (isBipartiteWith_crownGraph n).mem_of_adj (crownLowerGraph_le_crownGraph n h)⟩
    (crownLeft_union_crownRight n)]
  rintro ⟨a, j₁⟩ ha ⟨b, j₂⟩ hb
  have ha1 : a = 1 := ha; have hb1 : b = 1 := hb; subst ha1; subst hb1
  exact (le_total j₁ j₂).elim (fun h ↦ Or.inr (crownLowerGraph_neighborSet_antitone n h))
    (fun h ↦ Or.inl (crownLowerGraph_neighborSet_antitone n h))

/-- `E⁺` and `E⁻` are edge-disjoint. -/
theorem disjoint_edgeSet_crownUpperGraph_crownLowerGraph (n : ℕ) :
    Disjoint (crownUpperGraph n).edgeSet (crownLowerGraph n).edgeSet :=
  Set.disjoint_left.mpr fun e hp hm ↦ by
    induction e using Sym2.ind with
    | _ u v =>
      rcases hp with ⟨hu, _, hlt⟩ | ⟨hu, _, hlt⟩ <;> rcases hm with ⟨hu', _, hgt⟩ | ⟨hu', _, hgt⟩
      exacts [lt_asymm hlt hgt, absurd (hu.symm.trans hu') (by decide),
        absurd (hu'.symm.trans hu) (by decide), lt_asymm hlt hgt]

/-- `E(H_n) = E⁺ ∪ E⁻`. -/
theorem crownUpperGraph_sup_crownLowerGraph (n : ℕ) :
    crownUpperGraph n ⊔ crownLowerGraph n = crownGraph n := by
  ext u v; simp only [sup_adj]
  refine ⟨fun h ↦ h.elim (fun hp ↦ crownUpperGraph_le_crownGraph n hp)
    (fun hm ↦ crownLowerGraph_le_crownGraph n hm), fun huv ↦ ?_⟩
  rcases (isBipartiteWith_crownGraph n).mem_of_adj huv with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;>
    rcases lt_or_gt_of_ne huv.2 with hlt | hgt
  exacts [Or.inl (Or.inl ⟨hu, hv, hlt⟩), Or.inr (Or.inl ⟨hu, hv, hgt⟩),
    Or.inr (Or.inr ⟨hu, hv, hlt⟩), Or.inl (Or.inr ⟨hu, hv, hgt⟩)]

/-- For every `2 ≤ n`, `(hostConflictGraph (crownGraph n)).chromaticNumber = 2`. -/
theorem chromaticNumber_hostConflictGraph_crownGraph {n : ℕ} (hn : 2 ≤ n) :
    (hostConflictGraph (crownGraph n)).chromaticNumber = 2 := by
  have hle : (hostConflictGraph (crownGraph n)).chromaticNumber ≤ 2 :=
    (chromaticNumber_hostConflictGraph_le_ferrersPartitionNum (crownGraph n)).trans_eq
      (by rw [ferrersPartitionNum_crownGraph_of_two_le hn]; rfl)
  let u₀ : Fin 2 × Fin n := (0, ⟨0, by omega⟩); let u₁ : Fin 2 × Fin n := (0, ⟨1, by omega⟩)
  let v₀ : Fin 2 × Fin n := (1, ⟨0, by omega⟩); let v₁ : Fin 2 × Fin n := (1, ⟨1, by omega⟩)
  have he₁ : s(u₀, v₁) ∈ (crownGraph n).edgeSet := ⟨by simp [u₀, v₁], by simp [u₀, v₁, Fin.ext_iff]⟩
  have he₂ : s(u₁, v₀) ∈ (crownGraph n).edgeSet := ⟨by simp [u₁, v₀], by simp [u₁, v₀, Fin.ext_iff]⟩
  have hadj : (hostConflictGraph (crownGraph n)).Adj ⟨s(u₀, v₁), he₁⟩ ⟨s(u₁, v₀), he₂⟩ := by
    rw [hostConflictGraph_adj_iff_of_isBipartiteWith (isBipartiteWith_crownGraph n)
      (show u₀ ∈ crownLeft n from rfl) (show u₁ ∈ crownLeft n from rfl)
      (show v₁ ∈ crownRight n from rfl) (show v₀ ∈ crownRight n from rfl) he₁ he₂]
    exact ⟨by simp [u₀, u₁, Fin.ext_iff], by simp [v₀, v₁, Fin.ext_iff],
      by simp [u₀, v₀], by simp [u₁, v₁]⟩
  exact le_antisymm hle (two_le_chromaticNumber_of_adj hadj)

/-- Tightness of the conflict-graph chromatic lower bound on `crownGraph n` (`2 ≤ n`):
`χ(C_host(H_n)) = fp(H_n)`. -/
theorem chromaticNumber_hostConflictGraph_eq_ferrersPartitionNum_crownGraph {n : ℕ} (hn : 2 ≤ n) :
    (hostConflictGraph (crownGraph n)).chromaticNumber = ferrersPartitionNum (crownGraph n) := by
  rw [chromaticNumber_hostConflictGraph_crownGraph hn, ferrersPartitionNum_crownGraph_of_two_le hn]
  rfl

/-- Worked example `H_4`: explicit `E⁺` / `E⁻` Ferrers partition of `crownGraph 4`, nested
neighborhoods `N_{G⁺}(u_0) ⊇ N_{G⁺}(u_1) ⊇ N_{G⁺}(u_2) ⊇ N_{G⁺}(u_3)` and
`N_{G⁻}(v_0) ⊇ N_{G⁻}(v_1) ⊇ N_{G⁻}(v_2) ⊇ N_{G⁻}(v_3)`, and tightness
`χ(C_host(H_4)) = fp(H_4) = 2`. -/
theorem crownGraph_four_worked_example :
    crownUpperGraph 4 ≤ crownGraph 4 ∧ crownLowerGraph 4 ≤ crownGraph 4 ∧
      Disjoint (crownUpperGraph 4).edgeSet (crownLowerGraph 4).edgeSet ∧
      crownUpperGraph 4 ⊔ crownLowerGraph 4 = crownGraph 4 ∧
      (crownUpperGraph 4).IsChainGraph ∧ (crownLowerGraph 4).IsChainGraph ∧
      (crownUpperGraph 4).neighborSet (0, 3) ⊆ (crownUpperGraph 4).neighborSet (0, 2) ∧
      (crownUpperGraph 4).neighborSet (0, 2) ⊆ (crownUpperGraph 4).neighborSet (0, 1) ∧
      (crownUpperGraph 4).neighborSet (0, 1) ⊆ (crownUpperGraph 4).neighborSet (0, 0) ∧
      (crownLowerGraph 4).neighborSet (1, 3) ⊆ (crownLowerGraph 4).neighborSet (1, 2) ∧
      (crownLowerGraph 4).neighborSet (1, 2) ⊆ (crownLowerGraph 4).neighborSet (1, 1) ∧
      (crownLowerGraph 4).neighborSet (1, 1) ⊆ (crownLowerGraph 4).neighborSet (1, 0) ∧
      ferrersPartitionNum (crownGraph 4) = 2 ∧
      (hostConflictGraph (crownGraph 4)).chromaticNumber = 2 ∧
      (hostConflictGraph (crownGraph 4)).chromaticNumber = ferrersPartitionNum (crownGraph 4) :=
  ⟨crownUpperGraph_le_crownGraph 4, crownLowerGraph_le_crownGraph 4,
    disjoint_edgeSet_crownUpperGraph_crownLowerGraph 4, crownUpperGraph_sup_crownLowerGraph 4,
    isChainGraph_crownUpperGraph 4, isChainGraph_crownLowerGraph 4,
    crownUpperGraph_neighborSet_antitone 4 (by decide),
    crownUpperGraph_neighborSet_antitone 4 (by decide),
    crownUpperGraph_neighborSet_antitone 4 (by decide),
    crownLowerGraph_neighborSet_antitone 4 (by decide),
    crownLowerGraph_neighborSet_antitone 4 (by decide),
    crownLowerGraph_neighborSet_antitone 4 (by decide),
    ferrersPartitionNum_crownGraph (by decide),
    chromaticNumber_hostConflictGraph_crownGraph (by decide),
    chromaticNumber_hostConflictGraph_eq_ferrersPartitionNum_crownGraph (by decide)⟩

end CrownWorkedExample

/-! ### 3. Matrix Viewpoint (`sec:matrix`) -/

section MatrixViewpoint

/-- The `{0, 1}`-valued bipartite adjacency matrix of a graph on `Fin m ⊕ Fin n`. -/
noncomputable def biadjMatrix {m n : ℕ} (G : SimpleGraph (Fin m ⊕ Fin n)) :
    Matrix (Fin m) (Fin n) ℕ := by
  classical
  exact Matrix.of fun i j ↦ if G.Adj (.inl i) (.inr j) then 1 else 0

@[simp, grind =]
lemma biadjMatrix_apply {m n : ℕ} (G : SimpleGraph (Fin m ⊕ Fin n)) (i : Fin m) (j : Fin n)
    [Decidable (G.Adj (.inl i) (.inr j))] :
    biadjMatrix G i j = if G.Adj (.inl i) (.inr j) then 1 else 0 := by
  dsimp [biadjMatrix]; split_ifs <;> rfl

/-- Entry `1` criterion for `biadjMatrix`. -/
theorem biadjMatrix_eq_one_iff {m n : ℕ} (G : SimpleGraph (Fin m ⊕ Fin n))
    (i : Fin m) (j : Fin n) : biadjMatrix G i j = 1 ↔ G.Adj (.inl i) (.inr j) := by
  classical
  simp [biadjMatrix_apply]

/-- Entry `0` criterion for `biadjMatrix`. -/
theorem biadjMatrix_eq_zero_iff {m n : ℕ} (G : SimpleGraph (Fin m ⊕ Fin n))
    (i : Fin m) (j : Fin n) : biadjMatrix G i j = 0 ↔ ¬ G.Adj (.inl i) (.inr j) := by
  classical
  simp [biadjMatrix_apply]

/-- Every bipartite adjacency matrix `biadjMatrix G` is `{0, 1}`-valued. -/
theorem isZeroOneValued_biadjMatrix {m n : ℕ} (G : SimpleGraph (Fin m ⊕ Fin n)) :
    (biadjMatrix G).IsZeroOneValued := by
  classical
  intro i j; rw [biadjMatrix_apply]; split_ifs <;> simp

/-- The bipartite graph on `Fin m ⊕ Fin n` whose edges correspond to the `1`-entries of
`A : Matrix (Fin m) (Fin n) ℕ`. -/
def bipartiteGraphOfMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) :
    SimpleGraph (Fin m ⊕ Fin n) where
  Adj | .inl i, .inr j => A i j = 1 | .inr j, .inl i => A i j = 1 | _, _ => False
  symm := ⟨fun x y h ↦ by cases x <;> cases y <;> exact h⟩
  loopless := ⟨fun x h ↦ by cases x <;> exact h⟩

@[simp, grind =]
lemma bipartiteGraphOfMatrix_adj_inl_inr {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ)
    (i : Fin m) (j : Fin n) : (bipartiteGraphOfMatrix A).Adj (.inl i) (.inr j) ↔ A i j = 1 :=
  Iff.rfl

@[simp, grind =]
lemma bipartiteGraphOfMatrix_adj_inr_inl {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ)
    (j : Fin n) (i : Fin m) : (bipartiteGraphOfMatrix A).Adj (.inr j) (.inl i) ↔ A i j = 1 :=
  Iff.rfl

@[simp]
lemma bipartiteGraphOfMatrix_adj_inl_inl {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ)
    (i₁ i₂ : Fin m) : ¬ (bipartiteGraphOfMatrix A).Adj (.inl i₁) (.inl i₂) := id

@[simp]
lemma bipartiteGraphOfMatrix_adj_inr_inr {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ)
    (j₁ j₂ : Fin n) : ¬ (bipartiteGraphOfMatrix A).Adj (.inr j₁) (.inr j₂) := id

/-- Every `bipartiteGraphOfMatrix A` is a subgraph of `completeBipartiteGraph (Fin m) (Fin n)`. -/
theorem bipartiteGraphOfMatrix_le_completeBipartiteGraph {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) :
    bipartiteGraphOfMatrix A ≤ completeBipartiteGraph (Fin m) (Fin n) := fun x y hxy ↦ by
  cases x <;> cases y <;> simp_all

/-- Round-trip identity `biadjMatrix (bipartiteGraphOfMatrix A) = A` for `{0, 1}`-valued `A`. -/
theorem biadjMatrix_bipartiteGraphOfMatrix {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℕ}
    (hA : A.IsZeroOneValued) : biadjMatrix (bipartiteGraphOfMatrix A) = A := by
  classical
  ext i j; rw [biadjMatrix_apply, bipartiteGraphOfMatrix_adj_inl_inr]
  rcases hA i j with h | h <;> simp [h]

/-- Round-trip identity `bipartiteGraphOfMatrix (biadjMatrix G) = G` for bipartite subgraphs of
`completeBipartiteGraph (Fin m) (Fin n)`. -/
theorem bipartiteGraphOfMatrix_biadjMatrix {m n : ℕ} {G : SimpleGraph (Fin m ⊕ Fin n)}
    (hle : G ≤ completeBipartiteGraph (Fin m) (Fin n)) :
    bipartiteGraphOfMatrix (biadjMatrix G) = G := by
  ext x y; rcases x with i | j <;> rcases y with i' | j'
  · exact iff_of_false id fun h ↦ by simpa using hle h
  · exact biadjMatrix_eq_one_iff G i j'
  · rw [bipartiteGraphOfMatrix_adj_inr_inl, biadjMatrix_eq_one_iff, adj_comm]
  · exact iff_of_false id fun h ↦ by simpa using hle h

/-- A `{0, 1}`-valued `m × n` matrix `A` is a **permutable Ferrers matrix** if some row and column
permutations put `A` into canonical Ferrers form `Matrix.ferrersMatrix m c`. -/
def IsPermutableFerrersMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) : Prop :=
  A.IsZeroOneValued ∧
    ∃ (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)) (c : Fin n → ℕ),
      A.submatrix σ τ = Matrix.ferrersMatrix m c

lemma isPermutableFerrersMatrix_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) :
    IsPermutableFerrersMatrix A ↔
      A.IsZeroOneValued ∧
        ∃ (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)) (c : Fin n → ℕ),
          A.submatrix σ τ = Matrix.ferrersMatrix m c := Iff.rfl

/-- **Alternating-free characterization of permutable Ferrers matrices**: `A` is a permutable
Ferrers matrix iff it is `{0, 1}`-valued and has no alternating `2 × 2` submatrix. -/
theorem isPermutableFerrersMatrix_iff_not_hasAlternatingTwoByTwo {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℕ} :
    IsPermutableFerrersMatrix A ↔ A.IsZeroOneValued ∧ ¬ A.HasAlternatingTwoByTwo := by
  refine ⟨fun ⟨h01, σ, τ, c, hEq⟩ ↦ ⟨h01, fun halt ↦ ?_⟩, fun ⟨h01, hno⟩ ↦ ?_⟩
  · rw [← Matrix.hasAlternatingTwoByTwo_submatrix_equiv_iff σ τ, hEq] at halt
    exact Matrix.not_hasAlternatingTwoByTwo_ferrersMatrix m c halt
  · refine ⟨h01, A.monotonePermRows, A.monotonePermCols, A.monotoneSubmatrix.colSum,
      Matrix.eq_ferrersMatrix_of_antitone_rowSum_not_hasAlternatingTwoByTwo h01.monotoneSubmatrix
        A.isMonotoneLineSum_monotoneSubmatrix.1 fun h ↦ hno
          ((Matrix.hasAlternatingTwoByTwo_submatrix_equiv_iff
            A.monotonePermRows A.monotonePermCols).mp h)⟩

/-- Row-prefix characterization: a `{0, 1}`-valued matrix is a permutable Ferrers matrix iff
its rows and columns can be permuted so that each row `i` is a prefix of ones. -/
theorem isPermutableFerrersMatrix_iff_exists_rowPrefix {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℕ} :
    IsPermutableFerrersMatrix A ↔
      A.IsZeroOneValued ∧
        ∃ (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)) (r : Fin m → ℕ),
          A.submatrix σ τ = Matrix.of fun i j ↦ if j.1 < r i then 1 else 0 := by
  rw [isPermutableFerrersMatrix_iff_not_hasAlternatingTwoByTwo]
  refine ⟨fun ⟨h01, hno⟩ ↦ ?_, fun ⟨h01, σ, τ, r, hEq⟩ ↦ ⟨h01, fun halt ↦ ?_⟩⟩
  · refine ⟨h01, A.monotonePermRows, A.monotonePermCols, A.monotoneSubmatrix.rowSum, ?_⟩
    have hTeq : Matrix.transpose A.monotoneSubmatrix =
        Matrix.ferrersMatrix n (Matrix.transpose A.monotoneSubmatrix).colSum :=
      Matrix.eq_ferrersMatrix_of_antitone_rowSum_not_hasAlternatingTwoByTwo
        (fun j i ↦ h01.monotoneSubmatrix i j) A.isMonotoneLineSum_monotoneSubmatrix.2 fun h ↦
          hno ((Matrix.hasAlternatingTwoByTwo_submatrix_equiv_iff
            A.monotonePermRows A.monotonePermCols).mp
              (Matrix.hasAlternatingTwoByTwo_transpose_iff.mp h))
    ext i j
    have hij := congrFun (congrFun hTeq j) i
    rw [Matrix.colSum_transpose, Matrix.ferrersMatrix_apply] at hij
    exact hij
  · rw [← Matrix.hasAlternatingTwoByTwo_submatrix_equiv_iff σ τ, hEq,
      ← Matrix.hasAlternatingTwoByTwo_transpose_iff] at halt
    have hT : Matrix.transpose (Matrix.of fun (i : Fin m) (j : Fin n) ↦
        if j.1 < r i then 1 else 0) = Matrix.ferrersMatrix n r := by
      ext j i; simp [Matrix.ferrersMatrix_apply]
    exact Matrix.not_hasAlternatingTwoByTwo_ferrersMatrix n r (hT ▸ halt)

private lemma isBipartiteWith_finSum {m n : ℕ} {G : SimpleGraph (Fin m ⊕ Fin n)}
    (hle : G ≤ completeBipartiteGraph (Fin m) (Fin n)) :
    G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) where
  disjoint := Set.disjoint_left.mpr fun _ ⟨_, h1⟩ ⟨_, h2⟩ ↦ by cases h1.trans h2.symm
  mem_of_adj := fun {x y} hxy ↦ by
    rcases x with i | j <;> rcases y with i' | j'
    exacts [absurd (hle hxy) (by simp), Or.inl ⟨⟨i, rfl⟩, ⟨j', rfl⟩⟩,
      Or.inr ⟨⟨j, rfl⟩, ⟨i', rfl⟩⟩, absurd (hle hxy) (by simp)]

private lemma range_inl_union_range_inr_fin (m n : ℕ) :
    (Set.range (Sum.inl : Fin m → Fin m ⊕ Fin n)) ∪ Set.range Sum.inr = Set.univ := by
  ext (i | j) <;> simp

/-- **Graph--matrix Ferrers equivalence**: a bipartite graph `G ≤ completeBipartiteGraph (Fin m)
(Fin n)` is a chain (Ferrers) graph iff `biadjMatrix G` is a permutable Ferrers matrix. -/
theorem isChainGraph_iff_isPermutableFerrersMatrix {m n : ℕ} {G : SimpleGraph (Fin m ⊕ Fin n)}
    (hle : G ≤ completeBipartiteGraph (Fin m) (Fin n)) :
    G.IsChainGraph ↔ IsPermutableFerrersMatrix (biadjMatrix G) := by
  rw [isPermutableFerrersMatrix_iff_not_hasAlternatingTwoByTwo,
    and_iff_right (isZeroOneValued_biadjMatrix G)]
  refine ⟨fun hG halt ↦ ?_, fun hno ↦ ?_⟩
  · obtain ⟨i₁, i₂, j₁, j₂, h11, h12, h21, h22⟩ := Matrix.hasAlternatingTwoByTwo_iff_diag.mp halt
    rw [biadjMatrix_eq_one_iff] at h11 h22; rw [biadjMatrix_eq_zero_iff] at h12 h21
    exact hG.isEmpty_twoK2Graph_embedding.false (twoK2GraphEmbedding h11 h22
      (fun h ↦ by simpa using hle h) h12 (fun h ↦ h21 h.symm) (fun h ↦ by simpa using hle h))
  · rw [isChainGraph_iff_nested_left_of_isBipartiteWith
      (isBipartiteWith_finSum hle) (range_inl_union_range_inr_fin m n)]
    rintro _ ⟨i₁, rfl⟩ _ ⟨i₂, rfl⟩
    by_contra hncmp; push Not at hncmp
    obtain ⟨w₁, hw₁₁, hw₁₂⟩ := Set.not_subset.mp hncmp.1
    obtain ⟨w₂, hw₂₂, hw₂₁⟩ := Set.not_subset.mp hncmp.2
    rcases w₁ with _ | j₁; · exact absurd (hle hw₁₁) (by simp)
    rcases w₂ with _ | j₂; · exact absurd (hle hw₂₂) (by simp)
    exact hno (Matrix.hasAlternatingTwoByTwo_iff_diag.mpr ⟨i₁, i₂, j₁, j₂,
      (biadjMatrix_eq_one_iff G i₁ j₁).mpr hw₁₁, (biadjMatrix_eq_zero_iff G i₁ j₂).mpr hw₂₁,
      (biadjMatrix_eq_zero_iff G i₂ j₁).mpr hw₁₂, (biadjMatrix_eq_one_iff G i₂ j₂).mpr hw₂₂⟩)

/-- Dual graph--matrix Ferrers equivalence for `{0, 1}`-valued matrices. -/
theorem isChainGraph_bipartiteGraphOfMatrix_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℕ}
    (hA : A.IsZeroOneValued) :
    (bipartiteGraphOfMatrix A).IsChainGraph ↔ IsPermutableFerrersMatrix A := by
  rw [isChainGraph_iff_isPermutableFerrersMatrix
    (bipartiteGraphOfMatrix_le_completeBipartiteGraph A), biadjMatrix_bipartiteGraphOfMatrix hA]

/-- A matrix `A : Matrix (Fin m) (Fin n) ℕ` admits a **matrix Ferrers `k`-partition** (`1 ≤ k`)
if `A` is the entrywise sum of `k` pairwise entrywise-disjoint permutable Ferrers `{0, 1}`
matrices. -/
def HasMatrixFerrersPartition {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) (k : ℕ) : Prop :=
  1 ≤ k ∧ ∃ B : Fin k → Matrix (Fin m) (Fin n) ℕ,
    (∀ r, IsPermutableFerrersMatrix (B r)) ∧
    Pairwise (fun r s ↦ Matrix.AreDisjointBinary (B r) (B s)) ∧
    (∑ r : Fin k, B r) = A

lemma hasMatrixFerrersPartition_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) (k : ℕ) :
    HasMatrixFerrersPartition A k ↔
      1 ≤ k ∧ ∃ B : Fin k → Matrix (Fin m) (Fin n) ℕ,
        (∀ r, IsPermutableFerrersMatrix (B r)) ∧
        Pairwise (fun r s ↦ Matrix.AreDisjointBinary (B r) (B s)) ∧
        (∑ r : Fin k, B r) = A := Iff.rfl

/-- Minimum `k ≥ 1` such that the `1`-entries of `A` can be partitioned into `k` disjoint
permutable Ferrers matrices. -/
noncomputable def matrixFerrersPartitionNum {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) : ℕ :=
  sInf {k : ℕ | HasMatrixFerrersPartition A k}

lemma matrixFerrersPartitionNum_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) :
    matrixFerrersPartitionNum A = sInf {k : ℕ | HasMatrixFerrersPartition A k} := rfl

private lemma sum_eq_one_iff_exists_of_pairwise_disjoint {m n k : ℕ}
    {B : Fin k → Matrix (Fin m) (Fin n) ℕ} (h01 : ∀ r, (B r).IsZeroOneValued)
    (hdisj : Pairwise fun r s ↦ Matrix.AreDisjointBinary (B r) (B s)) (i : Fin m) (j : Fin n) :
    (∑ r : Fin k, B r) i j = 1 ↔ ∃ r : Fin k, B r i j = 1 := by
  rw [Matrix.sum_apply]
  refine ⟨fun hsum ↦ ?_, fun ⟨r, hr⟩ ↦ ?_⟩
  · by_contra hnone; push Not at hnone
    have : ∑ r : Fin k, B r i j = 0 :=
      Finset.sum_eq_zero fun r _ ↦ (h01 r i j).resolve_right (hnone r)
    omega
  · rw [Finset.sum_eq_single r
      (fun s _ hsr ↦ (Matrix.areDisjointBinary_iff_imp_eq_zero (h01 s)).mp (hdisj hsr.symm) i j hr)
      (fun h ↦ absurd (Finset.mem_univ r) h)]
    exact hr

/-- Equivalence between graph Ferrers `k`-partitions of `G ≤ completeBipartiteGraph (Fin m) (Fin n)`
and matrix Ferrers `k`-partitions of `biadjMatrix G`. -/
theorem hasFerrersPartition_iff_hasMatrixFerrersPartition {m n : ℕ}
    {G : SimpleGraph (Fin m ⊕ Fin n)} (hle : G ≤ completeBipartiteGraph (Fin m) (Fin n)) (k : ℕ) :
    HasFerrersPartition G k ↔ HasMatrixFerrersPartition (biadjMatrix G) k := by
  refine ⟨fun ⟨hk, H, hHle, hHch, hHdisj, hHsup⟩ ↦ ?_, fun ⟨hk, B, hBfer, hBdisj, hBsum⟩ ↦ ?_⟩
  · let B : Fin k → Matrix (Fin m) (Fin n) ℕ := fun r ↦ biadjMatrix (H r)
    have hBfer : ∀ r, IsPermutableFerrersMatrix (B r) := fun r ↦
      (isChainGraph_iff_isPermutableFerrersMatrix ((hHle r).trans hle)).mp (hHch r)
    have hBdisj : Pairwise fun r s ↦ Matrix.AreDisjointBinary (B r) (B s) :=
      fun r s hrs i j ⟨hr1, hs1⟩ ↦
        (Set.disjoint_left.mp (hHdisj hrs)) (a := s(Sum.inl i, Sum.inr j))
          ((biadjMatrix_eq_one_iff (H r) i j).mp hr1) ((biadjMatrix_eq_one_iff (H s) i j).mp hs1)
    refine ⟨hk, B, hBfer, hBdisj, ?_⟩
    ext i j
    by_cases hadj : G.Adj (.inl i) (.inr j)
    · obtain ⟨r, hr⟩ := iSup_adj.mp (hHsup.symm ▸ hadj)
      exact ((sum_eq_one_iff_exists_of_pairwise_disjoint (fun s ↦ (hBfer s).1) hBdisj i j).mpr
        ⟨r, (biadjMatrix_eq_one_iff (H r) i j).mpr hr⟩).trans
          ((biadjMatrix_eq_one_iff G i j).mpr hadj).symm
    · rw [Matrix.sum_apply, (biadjMatrix_eq_zero_iff G i j).mpr hadj]
      exact Finset.sum_eq_zero fun r _ ↦
        (biadjMatrix_eq_zero_iff (H r) i j).mpr fun h ↦ hadj (hHle r h)
  · have hsum1 := sum_eq_one_iff_exists_of_pairwise_disjoint (fun s ↦ (hBfer s).1) hBdisj
    refine hasFerrersPartition_of_edgePartition hk (fun r ↦ bipartiteGraphOfMatrix (B r))
      (fun r x y hxy ↦ by
        rw [← bipartiteGraphOfMatrix_biadjMatrix hle, ← hBsum]
        rcases x with i | j <;> rcases y with i' | j'
        exacts [False.elim hxy, (hsum1 i j').mpr ⟨r, hxy⟩, (hsum1 i' j).mpr ⟨r, hxy⟩,
          False.elim hxy])
      (fun r ↦ (isChainGraph_bipartiteGraphOfMatrix_iff (hBfer r).1).mpr (hBfer r))
      (fun r s hrs x y ⟨h1, h2⟩ ↦ by
        rcases x with i | j <;> rcases y with i' | j'
        exacts [False.elim h1, hBdisj hrs i j' ⟨h1, h2⟩, hBdisj hrs i' j ⟨h1, h2⟩, False.elim h1])
      (fun x y hxy ↦ by
        rw [← bipartiteGraphOfMatrix_biadjMatrix hle, ← hBsum] at hxy
        rcases x with i | j <;> rcases y with i' | j'
        exacts [False.elim hxy, (hsum1 i j').mp hxy, (hsum1 i' j).mp hxy, False.elim hxy])

/-- Matrix characterization of `fp(G)`: for every bipartite graph
`G ≤ completeBipartiteGraph (Fin m) (Fin n)`, `fp(G)` equals the minimum number of disjoint
permutable Ferrers summands of `biadjMatrix G`. -/
theorem ferrersPartitionNum_eq_matrixFerrersPartitionNum {m n : ℕ}
    {G : SimpleGraph (Fin m ⊕ Fin n)} (hle : G ≤ completeBipartiteGraph (Fin m) (Fin n)) :
    ferrersPartitionNum G = matrixFerrersPartitionNum (biadjMatrix G) := by
  simp only [ferrersPartitionNum_def, matrixFerrersPartitionNum_def]
  congr 1; ext k; exact hasFerrersPartition_iff_hasMatrixFerrersPartition hle k

/-- Dual matrix-to-graph identity: `matrixFerrersPartitionNum A = fp(bipartiteGraphOfMatrix A)`. -/
theorem matrixFerrersPartitionNum_eq_ferrersPartitionNum {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℕ} (hA : A.IsZeroOneValued) :
    matrixFerrersPartitionNum A = ferrersPartitionNum (bipartiteGraphOfMatrix A) := by
  rw [ferrersPartitionNum_eq_matrixFerrersPartitionNum
    (bipartiteGraphOfMatrix_le_completeBipartiteGraph A), biadjMatrix_bipartiteGraphOfMatrix hA]

/-- `matrixFerrersPartitionNum A ≤ k ↔ HasMatrixFerrersPartition A k` for `{0, 1}`-valued `A`. -/
theorem matrixFerrersPartitionNum_le_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℕ}
    (hA : A.IsZeroOneValued) {k : ℕ} :
    matrixFerrersPartitionNum A ≤ k ↔ HasMatrixFerrersPartition A k := by
  rw [matrixFerrersPartitionNum_eq_ferrersPartitionNum hA, ferrersPartitionNum_le_iff,
    hasFerrersPartition_iff_hasMatrixFerrersPartition
      (bipartiteGraphOfMatrix_le_completeBipartiteGraph A) k, biadjMatrix_bipartiteGraphOfMatrix hA]

/-- `matrixFerrersPartitionNum A = 1 ↔ IsPermutableFerrersMatrix A` for `{0, 1}`-valued `A`. -/
theorem matrixFerrersPartitionNum_eq_one_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℕ}
    (hA : A.IsZeroOneValued) :
    matrixFerrersPartitionNum A = 1 ↔ IsPermutableFerrersMatrix A := by
  rw [matrixFerrersPartitionNum_eq_ferrersPartitionNum hA, ferrersPartitionNum_eq_one_iff,
    isChainGraph_bipartiteGraphOfMatrix_iff hA]

/-! #### Matrix `J - I` split for the crown graph `H_n` (Sections 7.1 & 8) -/

/-- Canonical vertex bijection `(Fin n ⊕ Fin n) ≃ (Fin 2 × Fin n)` identifying left vertices with
`(0, i)` and right vertices with `(1, j)`. -/
def crownVertexEquiv (n : ℕ) : (Fin n ⊕ Fin n) ≃ (Fin 2 × Fin n) where
  toFun | .inl i => (0, i) | .inr j => (1, j)
  invFun p := if p.1 = 0 then .inl p.2 else .inr p.2
  left_inv | .inl _ => rfl | .inr _ => rfl
  right_inv p := by rcases p with ⟨a, i⟩; fin_cases a <;> rfl

/-- The crown graph `crownGraph n` transported onto `Fin n ⊕ Fin n` via `crownVertexEquiv n`. -/
def crownSumGraph (n : ℕ) : SimpleGraph (Fin n ⊕ Fin n) :=
  (crownGraph n).comap (crownVertexEquiv n)

/-- Graph isomorphism `crownSumGraph n ≃g crownGraph n`. -/
def crownSumGraphIso (n : ℕ) : crownSumGraph n ≃g crownGraph n where
  toEquiv := crownVertexEquiv n
  map_rel_iff' := Iff.rfl

/-- `crownSumGraph n` is a spanning subgraph of `completeBipartiteGraph (Fin n) (Fin n)`. -/
theorem crownSumGraph_le_completeBipartiteGraph (n : ℕ) :
    crownSumGraph n ≤ completeBipartiteGraph (Fin n) (Fin n) := fun x y hxy ↦ by
  rcases x with i | j <;> rcases y with i' | j'
  exacts [absurd hxy.1 (by simp [crownVertexEquiv]), by simp, by simp,
    absurd hxy.1 (by simp [crownVertexEquiv])]

/-- The `n × n` matrix `J - I` (`0` on the diagonal, `1` off the diagonal). -/
def crownBiadjMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℕ :=
  Matrix.of fun i j ↦ if i = j then 0 else 1

@[simp, grind =]
lemma crownBiadjMatrix_apply (n : ℕ) (i j : Fin n) :
    crownBiadjMatrix n i j = if i = j then 0 else 1 := rfl

/-- `crownBiadjMatrix n` is `{0, 1}`-valued. -/
theorem isZeroOneValued_crownBiadjMatrix (n : ℕ) : (crownBiadjMatrix n).IsZeroOneValued :=
  fun i j ↦ by simp only [crownBiadjMatrix_apply]; split_ifs <;> simp

/-- `crownBiadjMatrix n` equals the entrywise difference `J - I`. -/
theorem crownBiadjMatrix_eq_allOnes_sub_one (n : ℕ) :
    crownBiadjMatrix n = Matrix.of (fun (_ _ : Fin n) ↦ (1 : ℕ)) - 1 := by
  ext i j; simp only [crownBiadjMatrix_apply, Matrix.sub_apply, Matrix.of_apply, Matrix.one_apply]
  split_ifs <;> rfl

/-- The bipartite adjacency matrix of `crownGraph n` (via `crownVertexEquiv n`) equals `J - I`. -/
theorem biadjMatrix_crownSumGraph (n : ℕ) :
    biadjMatrix (crownSumGraph n) = crownBiadjMatrix n := by
  classical
  ext i j; rw [biadjMatrix_apply, crownBiadjMatrix_apply]
  by_cases hij : i = j <;> simp [crownSumGraph, crownVertexEquiv, hij]

/-- The `4 × 4` bipartite adjacency matrix of `crownGraph 4` equals the explicit `J - I`
matrix with `0` on the diagonal and `1` off the diagonal. -/
theorem biadjMatrix_crownSumGraph_four :
    biadjMatrix (crownSumGraph 4) =
      Matrix.of ![![0, 1, 1, 1], ![1, 0, 1, 1], ![1, 1, 0, 1], ![1, 1, 1, 0]] := by
  rw [biadjMatrix_crownSumGraph]; ext i j; fin_cases i <;> fin_cases j <;> decide

/-- The strictly upper-triangular `{0, 1}` matrix (`1` at `i < j`, `0` otherwise). -/
def strictUpperMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℕ :=
  Matrix.of fun i j ↦ if i < j then 1 else 0

/-- The strictly lower-triangular `{0, 1}` matrix (`1` at `j < i`, `0` otherwise). -/
def strictLowerMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℕ :=
  Matrix.of fun i j ↦ if j < i then 1 else 0

@[simp, grind =]
lemma strictUpperMatrix_apply (n : ℕ) (i j : Fin n) :
    strictUpperMatrix n i j = if i < j then 1 else 0 := rfl

@[simp, grind =]
lemma strictLowerMatrix_apply (n : ℕ) (i j : Fin n) :
    strictLowerMatrix n i j = if j < i then 1 else 0 := rfl

/-- `strictUpperMatrix n` is the biadjacency matrix of `crownUpperGraph n`. -/
theorem biadjMatrix_crownUpperGraph (n : ℕ) :
    biadjMatrix ((crownUpperGraph n).comap (crownVertexEquiv n)) = strictUpperMatrix n := by
  classical
  ext i j; rw [biadjMatrix_apply, strictUpperMatrix_apply]
  by_cases h : i < j <;> simp [crownVertexEquiv, h]

/-- `strictLowerMatrix n` is the biadjacency matrix of `crownLowerGraph n`. -/
theorem biadjMatrix_crownLowerGraph (n : ℕ) :
    biadjMatrix ((crownLowerGraph n).comap (crownVertexEquiv n)) = strictLowerMatrix n := by
  classical
  ext i j; rw [biadjMatrix_apply, strictLowerMatrix_apply]
  by_cases h : j < i <;> simp [crownVertexEquiv, h]

/-- `strictUpperMatrix n` is already a canonical Ferrers matrix (`Matrix.ferrersMatrix n Fin.val`).
-/
theorem isPermutableFerrersMatrix_strictUpperMatrix (n : ℕ) :
    IsPermutableFerrersMatrix (strictUpperMatrix n) :=
  ⟨fun i j ↦ by simp only [strictUpperMatrix_apply]; split_ifs <;> simp,
    Equiv.refl _, Equiv.refl _, fun j ↦ j.1, by ext i j; simp [Matrix.ferrersMatrix_apply]⟩

/-- Reversing rows puts `strictLowerMatrix n` into canonical Ferrers form. -/
theorem isPermutableFerrersMatrix_strictLowerMatrix (n : ℕ) :
    IsPermutableFerrersMatrix (strictLowerMatrix n) := by
  let revPerm : Equiv.Perm (Fin n) := ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
  refine ⟨fun i j ↦ by simp only [strictLowerMatrix_apply]; split_ifs <;> simp,
    revPerm, Equiv.refl _, fun j ↦ n - 1 - j.1, ?_⟩
  ext i j; simp only [Matrix.submatrix_apply, strictLowerMatrix_apply, Matrix.ferrersMatrix_apply,
    Equiv.refl_apply]
  have hiff : j < revPerm i ↔ i.1 < n - 1 - j.1 := by
    change j.1 < (Fin.rev i).1 ↔ i.1 < n - 1 - j.1; rw [Fin.val_rev]; omega
  by_cases h : j < revPerm i <;> [simp [h, hiff.mp h]; simp [h, mt hiff.mpr h]]

/-- Entrywise split `strictUpperMatrix n + strictLowerMatrix n = crownBiadjMatrix n` (`J - I`). -/
theorem strictUpperMatrix_add_strictLowerMatrix (n : ℕ) :
    strictUpperMatrix n + strictLowerMatrix n = crownBiadjMatrix n := by
  ext i j; simp only [Matrix.add_apply, strictUpperMatrix_apply, strictLowerMatrix_apply,
    crownBiadjMatrix_apply]
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · simp [hlt, ne_of_lt hlt, not_lt.mpr (le_of_lt hlt)]
  · simp
  · simp [hgt, ne_of_gt hgt, not_lt.mpr (le_of_lt hgt)]

/-- Explicit `2`-part matrix Ferrers partition of `J - I` via its strictly upper- and strictly
lower-triangular parts. -/
theorem hasMatrixFerrersPartition_crownBiadjMatrix_two (n : ℕ) :
    HasMatrixFerrersPartition (crownBiadjMatrix n) 2 := by
  let B : Fin 2 → Matrix (Fin n) (Fin n) ℕ | 0 => strictUpperMatrix n | 1 => strictLowerMatrix n
  refine ⟨by decide, B, fun r ↦ by
      fin_cases r
      exacts [isPermutableFerrersMatrix_strictUpperMatrix n,
        isPermutableFerrersMatrix_strictLowerMatrix n],
    fun r s hrs i j ⟨h1, h2⟩ ↦ ?_,
    by rw [Fin.sum_univ_two]; exact strictUpperMatrix_add_strictLowerMatrix n⟩
  have hdisj : ¬ (strictUpperMatrix n i j = 1 ∧ strictLowerMatrix n i j = 1) := by
    simp only [strictUpperMatrix_apply, strictLowerMatrix_apply, ite_eq_left_iff, zero_ne_one,
      imp_false, not_not]
    exact fun ⟨h1', h2'⟩ ↦ lt_asymm h1' h2'
  fin_cases r <;> fin_cases s
  exacts [hrs rfl, hdisj ⟨h1, h2⟩, hdisj ⟨h2, h1⟩, hrs rfl]

/-- For `2 ≤ n`, `crownBiadjMatrix n` is not a single permutable Ferrers matrix. -/
theorem not_isPermutableFerrersMatrix_crownBiadjMatrix {n : ℕ} (hn : 2 ≤ n) :
    ¬ IsPermutableFerrersMatrix (crownBiadjMatrix n) := by
  rw [isPermutableFerrersMatrix_iff_not_hasAlternatingTwoByTwo]
  rintro ⟨_, hno⟩
  exact hno (Matrix.hasAlternatingTwoByTwo_iff_diag.mpr
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩,
      by simp [Fin.ext_iff], by simp, by simp, by simp [Fin.ext_iff]⟩)

/-- For every `2 ≤ n`, `matrixFerrersPartitionNum (crownBiadjMatrix n) = 2` (matching
`fp(H_n) = 2` on the `J - I` biadjacency matrix). -/
theorem matrixFerrersPartitionNum_crownBiadjMatrix {n : ℕ} (hn : 2 ≤ n) :
    matrixFerrersPartitionNum (crownBiadjMatrix n) = 2 := by
  rw [← biadjMatrix_crownSumGraph n,
    ← ferrersPartitionNum_eq_matrixFerrersPartitionNum (crownSumGraph_le_completeBipartiteGraph n),
    ferrersPartitionNum_congr (crownSumGraphIso n)]
  exact ferrersPartitionNum_crownGraph_of_two_le hn

/-! #### Matrix restatement of `thm:Kmn-minus-matching` (Section 8) -/

/-- A `{0, 1}`-valued matrix `P : Matrix (Fin m) (Fin n) ℕ` is a **partial permutation matrix** if
every row sum and every column sum is at most `1`. -/
def IsPartialPermMatrix {m n : ℕ} (P : Matrix (Fin m) (Fin n) ℕ) : Prop :=
  P.IsZeroOneValued ∧ (∀ i, P.rowSum i ≤ 1) ∧ (∀ j, P.colSum j ≤ 1)

lemma isPartialPermMatrix_def {m n : ℕ} (P : Matrix (Fin m) (Fin n) ℕ) :
    IsPartialPermMatrix P ↔ P.IsZeroOneValued ∧ (∀ i, P.rowSum i ≤ 1) ∧ (∀ j, P.colSum j ≤ 1) :=
  Iff.rfl

private lemma sum_le_one_iff_unique_of_zero_one {k : ℕ} {f : Fin k → ℕ}
    (hf : ∀ x, f x = 0 ∨ f x = 1) :
    (∑ x : Fin k, f x) ≤ 1 ↔ ∀ x y, f x = 1 → f y = 1 → x = y := by
  refine ⟨fun hle x y hx hy ↦ ?_, fun huniq ↦ ?_⟩
  · by_contra hne
    have h2 := Finset.sum_le_sum_of_subset (f := f) (Finset.subset_univ ({x, y} : Finset (Fin k)))
    rw [Finset.sum_pair hne, hx, hy] at h2; omega
  · by_cases hex : ∃ x₀, f x₀ = 1
    · obtain ⟨x₀, hx₀⟩ := hex
      rw [Finset.sum_eq_single x₀
        (fun x _ hx ↦ (hf x).resolve_right fun h1 ↦ hx (huniq x x₀ h1 hx₀))
        (fun h ↦ absurd (Finset.mem_univ x₀) h), hx₀]
    · push Not at hex
      rw [Finset.sum_eq_zero fun x _ ↦ (hf x).resolve_right (hex x)]; exact Nat.zero_le 1

/-- Characterization of `IsPartialPermMatrix`: a `{0, 1}`-valued matrix with at most one `1` per
row and at most one `1` per column. -/
theorem isPartialPermMatrix_iff_unique {m n : ℕ} {P : Matrix (Fin m) (Fin n) ℕ} :
    IsPartialPermMatrix P ↔
      P.IsZeroOneValued ∧
        (∀ i j₁ j₂, P i j₁ = 1 → P i j₂ = 1 → j₁ = j₂) ∧
        (∀ i₁ i₂ j, P i₁ j = 1 → P i₂ j = 1 → i₁ = i₂) := by
  refine and_congr_right fun h01 ↦ and_congr
    (forall_congr' fun i ↦ sum_le_one_iff_unique_of_zero_one fun j ↦ h01 i j) ?_
  refine (forall_congr' fun j ↦ sum_le_one_iff_unique_of_zero_one fun i ↦ h01 i j).trans
    ⟨fun h i₁ i₂ j ↦ h j i₁ i₂, fun h j i₁ i₂ ↦ h i₁ i₂ j⟩

/-- Matrix threshold for complements of partial permutation matrices: for any partial permutation
matrix `P : Matrix (Fin m) (Fin n) ℕ` with `t = ∑ i, ∑ j, P i j` ones, the complementary matrix
`A = Matrix.of (fun i j ↦ 1 - P i j)` has `matrixFerrersPartitionNum A = if t ≤ 1 then 1 else 2`.
-/
theorem matrixFerrersPartitionNum_allOnes_sub_partialPermMatrix {m n : ℕ}
    {P : Matrix (Fin m) (Fin n) ℕ} (hP : IsPartialPermMatrix P) :
    matrixFerrersPartitionNum (Matrix.of fun i j ↦ 1 - P i j) =
      if (∑ i : Fin m, ∑ j : Fin n, P i j) ≤ 1 then 1 else 2 := by
  obtain ⟨hP01, hrow, hcol⟩ := isPartialPermMatrix_iff_unique.mp hP
  let A : Matrix (Fin m) (Fin n) ℕ := Matrix.of fun i j ↦ 1 - P i j
  have hA01 : A.IsZeroOneValued := fun i j ↦ by
    simp only [A, Matrix.of_apply]; rcases hP01 i j with h | h <;> simp [h]
  let S : Finset (Fin m × Fin n) := Finset.univ.filter fun p ↦ P p.1 p.2 = 1
  let f : Fin m × Fin n → Sym2 (Fin m ⊕ Fin n) := fun p ↦ s(.inl p.1, .inr p.2)
  have hf_inj : Function.Injective f := fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq ↦ by
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2)
    · cases h1
  let M : Finset (Sym2 (Fin m ⊕ Fin n)) := S.image f
  have hcard : M.card = ∑ i : Fin m, ∑ j : Fin n, P i j := calc
    M.card = S.card := Finset.card_image_of_injective S hf_inj
    _ = ∑ p : Fin m × Fin n, if P p.1 p.2 = 1 then 1 else 0 := by simp [S]
    _ = ∑ p : Fin m × Fin n, P p.1 p.2 := Finset.sum_congr rfl fun p _ ↦ by
      rcases hP01 p.1 p.2 with h | h <;> simp [h]
    _ = ∑ i : Fin m, ∑ j : Fin n, P i j := Fintype.sum_prod_type' (fun i j ↦ P i j)
  have hM : (completeBipartiteGraph (Fin m) (Fin n)).IsEdgeMatching
      (∑ i : Fin m, ∑ j : Fin n, P i j) M := by
    rw [isEdgeMatching_iff_isMatchingSet, isMatchingSet_iff]
    refine ⟨⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ ?_⟩, hcard⟩
    · obtain ⟨⟨i, j⟩, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he); simp [f]
    · obtain ⟨⟨i₁, j₁⟩, hp₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he₁)
      obtain ⟨⟨i₂, j₂⟩, hp₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he₂)
      have h1 : P i₁ j₁ = 1 := (Finset.mem_filter.mp hp₁).2
      have h2 : P i₂ j₂ = 1 := (Finset.mem_filter.mp hp₂).2
      refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
      rcases Sym2.mem_iff.mp hx₁ with rfl | rfl <;> rcases Sym2.mem_iff.mp hx₂ with h | h
      · obtain rfl := Sum.inl.inj h; exact hne (by rw [hrow i₁ j₁ j₂ h1 h2])
      · cases h
      · cases h
      · obtain rfl := Sum.inr.inj h; exact hne (by rw [hcol i₁ i₂ j₁ h1 h2])
  have hGeq : bipartiteGraphOfMatrix A =
      (completeBipartiteGraph (Fin m) (Fin n)).deleteEdges (M : Set (Sym2 (Fin m ⊕ Fin n))) := by
    have hmem : ∀ i j, s(Sum.inl i, Sum.inr j) ∈ M ↔ P i j = 1 := fun i j ↦
      ⟨fun hm ↦ by
        obtain ⟨⟨i', j'⟩, hp', heq⟩ := Finset.mem_image.mp hm
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hf_inj heq); exact (Finset.mem_filter.mp hp').2,
      fun h1 ↦ Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, rfl⟩⟩
    ext x y; rcases x with i | j <;> rcases y with i' | j'
    · simp
    · simp only [bipartiteGraphOfMatrix_adj_inl_inr, deleteEdges_adj, completeBipartiteGraph_adj,
        Sum.isLeft_inl, Sum.isRight_inr, and_self, Sum.isLeft_inr, Sum.isRight_inl, Finset.mem_coe,
        hmem, A, Matrix.of_apply]
      rcases hP01 i j' with h | h <;> simp [h]
    · simp only [bipartiteGraphOfMatrix_adj_inr_inl, deleteEdges_adj, completeBipartiteGraph_adj,
        Sum.isLeft_inr, Sum.isRight_inl, and_self, Sum.isLeft_inl, Sum.isRight_inr, Finset.mem_coe,
        Sym2.eq_swap, hmem, A, Matrix.of_apply]
      rcases hP01 i' j with h | h <;> simp [h]
    · simp
  change matrixFerrersPartitionNum A = _
  rw [matrixFerrersPartitionNum_eq_ferrersPartitionNum hA01, hGeq]
  exact ferrersPartitionNum_completeBipartiteGraph_deleteEdges hM

end MatrixViewpoint

/-! ### 4. Non-Vacuity Witnesses -/

section NonVacuity

/-- Concrete `3 × 3` matrix non-vacuity witness: partial permutation matrices of ranks `1` and `2`
give complementary matrices with `matrixFerrersPartitionNum` equal to `1` and `2`, respectively,
and `crownBiadjMatrix 3` has `matrixFerrersPartitionNum = 2`. -/
theorem nonvacuity_matrix_three_three :
    let P₁ : Matrix (Fin 3) (Fin 3) ℕ := Matrix.of ![![1, 0, 0], ![0, 0, 0], ![0, 0, 0]]
    let P₂ : Matrix (Fin 3) (Fin 3) ℕ := Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 0, 0]]
    IsPartialPermMatrix P₁ ∧ matrixFerrersPartitionNum (Matrix.of fun i j ↦ 1 - P₁ i j) = 1 ∧
      IsPartialPermMatrix P₂ ∧ matrixFerrersPartitionNum (Matrix.of fun i j ↦ 1 - P₂ i j) = 2 ∧
      matrixFerrersPartitionNum (crownBiadjMatrix 3) = 2 := by
  dsimp only
  let P₁ : Matrix (Fin 3) (Fin 3) ℕ := Matrix.of ![![1, 0, 0], ![0, 0, 0], ![0, 0, 0]]
  let P₂ : Matrix (Fin 3) (Fin 3) ℕ := Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 0, 0]]
  have hP₁ : IsPartialPermMatrix P₁ := ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> decide,
    fun i ↦ by fin_cases i <;> decide, fun j ↦ by fin_cases j <;> decide⟩
  have hP₂ : IsPartialPermMatrix P₂ := ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> decide,
    fun i ↦ by fin_cases i <;> decide, fun j ↦ by fin_cases j <;> decide⟩
  refine ⟨hP₁, ?_, hP₂, ?_, matrixFerrersPartitionNum_crownBiadjMatrix (by decide)⟩
  · rw [matrixFerrersPartitionNum_allOnes_sub_partialPermMatrix hP₁]
    simp [show (∑ i : Fin 3, ∑ j : Fin 3, P₁ i j) = 1 by decide]
  · rw [matrixFerrersPartitionNum_allOnes_sub_partialPermMatrix hP₂]
    simp [show (∑ i : Fin 3, ∑ j : Fin 3, P₂ i j) = 2 by decide]

/-- Concrete `4 × 4` matrix and `H_4` non-vacuity witness: `biadjMatrix (crownSumGraph 4)` equals
`J - I`, splits into strictly upper and lower Ferrers matrices, is not a single permutable Ferrers
matrix, and achieves `matrixFerrersPartitionNum = fp(H_4) = χ(C_host(H_4)) = 2`. -/
theorem nonvacuity_matrix_crown_four :
    biadjMatrix (crownSumGraph 4) = crownBiadjMatrix 4 ∧
      strictUpperMatrix 4 + strictLowerMatrix 4 = crownBiadjMatrix 4 ∧
      IsPermutableFerrersMatrix (strictUpperMatrix 4) ∧
      IsPermutableFerrersMatrix (strictLowerMatrix 4) ∧
      ¬ IsPermutableFerrersMatrix (crownBiadjMatrix 4) ∧
      HasMatrixFerrersPartition (crownBiadjMatrix 4) 2 ∧
      matrixFerrersPartitionNum (crownBiadjMatrix 4) = 2 ∧
      (hostConflictGraph (crownGraph 4)).chromaticNumber = 2 :=
  ⟨biadjMatrix_crownSumGraph 4, strictUpperMatrix_add_strictLowerMatrix 4,
    isPermutableFerrersMatrix_strictUpperMatrix 4, isPermutableFerrersMatrix_strictLowerMatrix 4,
    not_isPermutableFerrersMatrix_crownBiadjMatrix (by decide),
    hasMatrixFerrersPartition_crownBiadjMatrix_two 4,
    matrixFerrersPartitionNum_crownBiadjMatrix (by decide),
    chromaticNumber_hostConflictGraph_crownGraph (by decide)⟩

end NonVacuity

end Papers.arxiv_2603_00593
