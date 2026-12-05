module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peng Li, Yangjing Long, "An Explicit
   $O(r\log r)$ Threshold for Attaining the Semple--Steel Bound with $r$-State Characters",
   arXiv:2606.06905, https://arxiv.org/abs/2606.06905. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.UnrootedPhylogeny.CharacterThreshold
import PaperLib.Combinatorics.SimpleGraph.HajnalSzemeredi

/-!
# Conflict-Graph Packing and Linked-Certificate Bridges (`sec:preliminaries` & `sec:packing`)

This module formalizes Sections 2 and 3 of Peng Li and Yangjing Long, *An Explicit
$O(r\log r)$ Threshold for Attaining the Semple--Steel Bound with $r$-State Characters*
(`arXiv:2606.06905`, 2026-06-05 manuscript), using standard Lean axioms:

1. **Linked-certificate bridges and 5-leaf witnesses (`def:linked-certificate`,
   `thm:linked-definitive`)**:
   `fiveLeafTree_isBinary`, `fiveLeaf_linked_cert_definitive`,
   `linkedCertificate_definesByQuartets`, `fiveLeafLiteralCert`,
   `fiveLeaf_literal_linked_counterexample`, and `fiveLeaf_non_vacuity`.
2. **Same-side support, conflict graph, and routing width (`def:conflict`)**:
   `sameSideEdges`, `not_mem_sameSideEdges_self`, `conflictGraph`, `maxSupportCard`,
   `maxLoadCard`, `routingWidth`, and `maxDegree_conflictGraph_le`.
3. **Conflict-graph packing criterion (`thm:routing-packing`)**:
   `definesByRStateCharacters_empty_of_card_le_three` ($m = 0$, $|X| \le 3$),
   `definesByRStateCharacters_of_routingWidth_le`, and
   `minDefiningCharacters_eq_of_routingWidth_le`,
   with concrete witnesses on `clawGraph 3` ($m = 0$) and `quartetTree` ($m = 1, r = 2$).

## Source correspondence

* `2026-06-05_v39_SIAMDM_orlogr_article.tex`:
  * Section 2 (`\label{def:linked-certificate}`, lines 125–135):
    `linkedCertificate_definesByQuartets`, `fiveLeafTree_isBinary`,
    `fiveLeaf_linked_cert_definitive`, `fiveLeafLiteralCert`,
    `fiveLeaf_literal_linked_counterexample`, `fiveLeaf_non_vacuity`.
  * Section 2 (`\label{def:conflict}`, lines 137–157):
    `sameSideEdges`, `not_mem_sameSideEdges_self`, `conflictGraph`, `maxSupportCard`,
    `maxLoadCard`, `routingWidth`, `maxDegree_conflictGraph_le`.
  * Section 3 (`\label{thm:routing-packing}`, lines 163–189):
    `definesByRStateCharacters_empty_of_card_le_three`,
    `definesByRStateCharacters_of_routingWidth_le`,
    `minDefiningCharacters_eq_of_routingWidth_le`.

## Formalization Notes

* Section 2 (`\label{def:linked-certificate}`, lines 125–135):
  The literal prose of `def:linked-certificate` omits the exclusivity condition that `q_e` does
  not distinguish an adjacent edge `f`; `fiveLeaf_literal_linked_counterexample` witnesses that
  `fiveLeafBadCert` / `fiveLeafLiteralCert` satisfies edge-distinguishing and 3-label overlap on
  adjacent internal edges yet fails exclusivity (`IsLinkedQuartetCertificate`) and fails quartet
  definitiveness (`DefinesByQuartets`) on `(fiveLeafTree, fiveLeafEmb)`.
-/

public section

namespace Papers.arxiv_2606_06905

open SimpleGraph

/-! ### 1. Linked-Certificate and Five-Leaf Bridges -/

section LinkedBridges

/-- `fiveLeafTree` with leaf embedding `fiveLeafEmb` is a finite binary phylogenetic
`Fin 5`-tree. -/
theorem fiveLeafTree_isBinary :
    fiveLeafTree.IsBinaryPhylogeneticXTree fiveLeafEmb :=
  isBinaryPhylogeneticXTree_fiveLeafTree

/-- `fiveLeafGoodCert` is a linked edge-quartet certificate on `(fiveLeafTree, fiveLeafEmb)` and
therefore defines `(fiveLeafTree, fiveLeafEmb)` by quartets. -/
theorem fiveLeaf_linked_cert_definitive :
    fiveLeafTree.IsLinkedQuartetCertificate fiveLeafEmb fiveLeafGoodCert ∧
      fiveLeafTree.DefinesByQuartets fiveLeafEmb (Set.range fiveLeafGoodCert) :=
  ⟨isLinkedQuartetCertificate_fiveLeafGoodCert,
    isLinkedQuartetCertificate_fiveLeafGoodCert.definesByQuartets
      isBinaryPhylogeneticXTree_fiveLeafTree⟩

/-- **Linked-certificate definitiveness (`thm:linked-definitive`)**: any linked edge-quartet
certificate on a finite binary phylogenetic `X`-tree `(T, leaf)` defines `(T, leaf)` among all
finite phylogenetic `X`-trees. -/
theorem linkedCertificate_definesByQuartets {V X : Type*} [Finite V] [Finite X] [DecidableEq X]
    {T : SimpleGraph V} {leaf : X ↪ V} (hT : T.IsBinaryPhylogeneticXTree leaf)
    {q : T.internalEdgeSet → Quartet X} (hq : T.IsLinkedQuartetCertificate leaf q) :
    T.DefinesByQuartets leaf (Set.range q) :=
  hq.definesByQuartets hT

private lemma fiveLeaf_mem_internalEdgeSet_iff (e : Sym2 (Fin 8)) :
    e ∈ fiveLeafTree.internalEdgeSet ↔ e = s(0, 1) ∨ e = s(1, 2) := by
  rw [mem_internalEdgeSet_iff]
  induction e using Sym2.ind with | _ u v =>
  constructor
  · rintro ⟨hedge, hnt⟩
    rw [mem_edgeSet, fiveLeafTree_def] at hedge
    have hnot : ∀ i : Fin 5, fiveLeafEmb i ∉ s(u, v) := fun i hmem ↦
      hnt _ hmem (isBinaryPhylogeneticXTree_fiveLeafTree.isTerminalVertex_leaf i)
    have h0 := hnot 0; have h1 := hnot 1; have h2 := hnot 2
    have h3 := hnot 3; have h4 := hnot 4
    simp only [fiveLeafEmb_apply, Sym2.mem_iff] at h0 h1 h2 h3 h4
    fin_cases u <;> fin_cases v <;> simp_all
  · rintro (he | he) <;> rw [he]
    · refine ⟨(fiveLeafTree_def 0 1).mpr (by decide), fun w hw htw ↦ ?_⟩
      obtain ⟨i, hi⟩ :=
        (isBinaryPhylogeneticXTree_fiveLeafTree.isTerminalVertex_iff_mem_range w).mp htw
      rw [fiveLeafEmb_apply] at hi
      rcases Sym2.mem_iff.mp hw with rfl | rfl <;> fin_cases i <;> cases hi
    · refine ⟨(fiveLeafTree_def 1 2).mpr (by decide), fun w hw htw ↦ ?_⟩
      obtain ⟨i, hi⟩ :=
        (isBinaryPhylogeneticXTree_fiveLeafTree.isTerminalVertex_iff_mem_range w).mp htw
      rw [fiveLeafEmb_apply] at hi
      rcases Sym2.mem_iff.mp hw with rfl | rfl <;> fin_cases i <;> cases hi

private lemma fiveLeaf_delete_adj {u v x y : Fin 8}
    (hadj : fiveLeafTree.Adj x y) (hne : s(x, y) ≠ s(u, v)) :
    (fiveLeafTree.deleteEdges {s(u, v)}).Adj x y :=
  deleteEdges_adj.mpr ⟨hadj, fun h ↦ hne (Set.mem_singleton_iff.mp h)⟩

private lemma fiveLeaf_splitSide_12 :
    (3 : Fin 8) ∈ isTree_fiveLeafTree.splitSide 1 2 ∧
      (4 : Fin 8) ∈ isTree_fiveLeafTree.splitSide 1 2 ∧
      (5 : Fin 8) ∈ isTree_fiveLeafTree.splitSide 1 2 ∧
      (6 : Fin 8) ∈ isTree_fiveLeafTree.splitSide 2 1 ∧
      (7 : Fin 8) ∈ isTree_fiveLeafTree.splitSide 2 1 := by
  have h12 : fiveLeafTree.Adj 1 2 := (fiveLeafTree_def 1 2).mpr (by decide)
  have h10 : fiveLeafTree.Adj 1 0 := (fiveLeafTree_def 1 0).mpr (by decide)
  have h03 : fiveLeafTree.Adj 0 3 := (fiveLeafTree_def 0 3).mpr (by decide)
  have h04 : fiveLeafTree.Adj 0 4 := (fiveLeafTree_def 0 4).mpr (by decide)
  have h15 : fiveLeafTree.Adj 1 5 := (fiveLeafTree_def 1 5).mpr (by decide)
  have h26 : fiveLeafTree.Adj 2 6 := (fiveLeafTree_def 2 6).mpr (by decide)
  have h27 : fiveLeafTree.Adj 2 7 := (fiveLeafTree_def 2 7).mpr (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← (isTree_fiveLeafTree.reachable_deleteEdges_singleton_iff_mem_splitSide h12 _).1]
    exact (fiveLeaf_delete_adj h10 (by decide)).reachable.trans
      (fiveLeaf_delete_adj h03 (by decide)).reachable
  · rw [← (isTree_fiveLeafTree.reachable_deleteEdges_singleton_iff_mem_splitSide h12 _).1]
    exact (fiveLeaf_delete_adj h10 (by decide)).reachable.trans
      (fiveLeaf_delete_adj h04 (by decide)).reachable
  · rw [← (isTree_fiveLeafTree.reachable_deleteEdges_singleton_iff_mem_splitSide h12 _).1]
    exact (fiveLeaf_delete_adj h15 (by decide)).reachable
  · rw [← (isTree_fiveLeafTree.reachable_deleteEdges_singleton_iff_mem_splitSide h12 _).2]
    exact (fiveLeaf_delete_adj h26 (by decide)).reachable
  · rw [← (isTree_fiveLeafTree.reachable_deleteEdges_singleton_iff_mem_splitSide h12 _).2]
    exact (fiveLeaf_delete_adj h27 (by decide)).reachable

private lemma fiveLeaf_splitSide_01 :
    (3 : Fin 8) ∈ isTree_fiveLeafTree.splitSide 0 1 ∧
      (4 : Fin 8) ∈ isTree_fiveLeafTree.splitSide 0 1 ∧
      (5 : Fin 8) ∈ isTree_fiveLeafTree.splitSide 1 0 ∧
      (6 : Fin 8) ∈ isTree_fiveLeafTree.splitSide 1 0 ∧
      (7 : Fin 8) ∈ isTree_fiveLeafTree.splitSide 1 0 := by
  have h01 : fiveLeafTree.Adj 0 1 := (fiveLeafTree_def 0 1).mpr (by decide)
  have h03 : fiveLeafTree.Adj 0 3 := (fiveLeafTree_def 0 3).mpr (by decide)
  have h04 : fiveLeafTree.Adj 0 4 := (fiveLeafTree_def 0 4).mpr (by decide)
  have h15 : fiveLeafTree.Adj 1 5 := (fiveLeafTree_def 1 5).mpr (by decide)
  have h12 : fiveLeafTree.Adj 1 2 := (fiveLeafTree_def 1 2).mpr (by decide)
  have h26 : fiveLeafTree.Adj 2 6 := (fiveLeafTree_def 2 6).mpr (by decide)
  have h27 : fiveLeafTree.Adj 2 7 := (fiveLeafTree_def 2 7).mpr (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← (isTree_fiveLeafTree.reachable_deleteEdges_singleton_iff_mem_splitSide h01 _).1]
    exact (fiveLeaf_delete_adj h03 (by decide)).reachable
  · rw [← (isTree_fiveLeafTree.reachable_deleteEdges_singleton_iff_mem_splitSide h01 _).1]
    exact (fiveLeaf_delete_adj h04 (by decide)).reachable
  · rw [← (isTree_fiveLeafTree.reachable_deleteEdges_singleton_iff_mem_splitSide h01 _).2]
    exact (fiveLeaf_delete_adj h15 (by decide)).reachable
  · rw [← (isTree_fiveLeafTree.reachable_deleteEdges_singleton_iff_mem_splitSide h01 _).2]
    exact (fiveLeaf_delete_adj h12 (by decide)).reachable.trans
      (fiveLeaf_delete_adj h26 (by decide)).reachable
  · rw [← (isTree_fiveLeafTree.reachable_deleteEdges_singleton_iff_mem_splitSide h01 _).2]
    exact (fiveLeaf_delete_adj h12 (by decide)).reachable.trans
      (fiveLeaf_delete_adj h27 (by decide)).reachable

/-- Explicit non-exclusive certificate on `fiveLeafTree`: `s(0, 1) ↦ 01 | 23` and
`s(1, 2) ↦ 01 | 34`. -/
noncomputable def fiveLeafLiteralCert : fiveLeafTree.internalEdgeSet → Quartet (Fin 5) := fun e ↦
  if e.1 = s(0, 1) then
    Quartet.ofFour (0 : Fin 5) 1 2 3 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  else
    Quartet.ofFour (0 : Fin 5) 1 3 4 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)

@[simp]
theorem fiveLeafLiteralCert_apply_zero_one {e : fiveLeafTree.internalEdgeSet} (he : e.1 = s(0, 1)) :
    fiveLeafLiteralCert e =
      Quartet.ofFour (0 : Fin 5) 1 2 3 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) := by
  dsimp only [fiveLeafLiteralCert]
  exact ite_eq_left_iff.mpr fun h ↦ (h he).elim

@[simp]
theorem fiveLeafLiteralCert_apply_one_two {e : fiveLeafTree.internalEdgeSet} (he : e.1 = s(1, 2)) :
    fiveLeafLiteralCert e =
      Quartet.ofFour (0 : Fin 5) 1 3 4 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) := by
  have hne : e.1 ≠ s(0, 1) := by rw [he]; decide
  dsimp only [fiveLeafLiteralCert]
  exact ite_eq_right_iff.mpr fun h ↦ (hne h).elim

/-- **Five-leaf literal-linkedness counterexample**: bridges `fiveLeafBadCert` and verifies on
`fiveLeafLiteralCert` that satisfying edge-distinguishing, quartet display, and 3-label overlap on
adjacent internal edges does not suffice for `IsLinkedQuartetCertificate` (exclusivity fails) or
`DefinesByQuartets` on `(fiveLeafTree, fiveLeafEmb)`. -/
theorem fiveLeaf_literal_linked_counterexample :
    (¬fiveLeafTree.IsLinkedQuartetCertificate fiveLeafEmb fiveLeafBadCert ∧
        ¬fiveLeafTree.DefinesByQuartets fiveLeafEmb (Set.range fiveLeafBadCert)) ∧
      ((∀ e : fiveLeafTree.internalEdgeSet,
          fiveLeafTree.DistinguishesEdge fiveLeafEmb (fiveLeafLiteralCert e) e.1) ∧
        (∀ e : fiveLeafTree.internalEdgeSet,
          fiveLeafTree.DisplaysQuartet fiveLeafEmb (fiveLeafLiteralCert e)) ∧
        (∀ {e f : fiveLeafTree.internalEdgeSet}, AreAdjacentEdges e.1 f.1 →
          ((fiveLeafLiteralCert e).labels ∩ (fiveLeafLiteralCert f).labels).card = 3) ∧
        ¬fiveLeafTree.IsLinkedQuartetCertificate fiveLeafEmb fiveLeafLiteralCert ∧
        ¬fiveLeafTree.DefinesByQuartets fiveLeafEmb (Set.range fiveLeafLiteralCert)) := by
  have h01 : fiveLeafTree.Adj 0 1 := (fiveLeafTree_def 0 1).mpr (by decide)
  have h12 : fiveLeafTree.Adj 1 2 := (fiveLeafTree_def 1 2).mpr (by decide)
  obtain ⟨hs01_3, hs01_4, hs01_5, hs01_6, hs01_7⟩ := fiveLeaf_splitSide_01
  obtain ⟨hs12_3, hs12_4, hs12_5, hs12_6, hs12_7⟩ := fiveLeaf_splitSide_12
  have hdist01 : fiveLeafTree.DistinguishesEdge fiveLeafEmb
      (Quartet.ofFour (0 : Fin 5) 1 2 3 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)) s(0, 1) := by
    refine isTree_fiveLeafTree.distinguishesEdge_ofFour_of_mem_splitSide
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h01 ?_ ?_ ?_ ?_
    all_goals simp only [fiveLeafEmb_apply]; assumption
  have hdist12 : fiveLeafTree.DistinguishesEdge fiveLeafEmb
      (Quartet.ofFour (0 : Fin 5) 1 3 4 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)) s(1, 2) := by
    refine isTree_fiveLeafTree.distinguishesEdge_ofFour_of_mem_splitSide
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h12 ?_ ?_ ?_ ?_
    all_goals simp only [fiveLeafEmb_apply]; assumption
  have hdist01_bad : fiveLeafTree.DistinguishesEdge fiveLeafEmb
      (Quartet.ofFour (0 : Fin 5) 1 3 4 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)) s(0, 1) := by
    refine isTree_fiveLeafTree.distinguishesEdge_ofFour_of_mem_splitSide
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h01 ?_ ?_ ?_ ?_
    all_goals simp only [fiveLeafEmb_apply]; assumption
  have hdist_all : ∀ e : fiveLeafTree.internalEdgeSet,
      fiveLeafTree.DistinguishesEdge fiveLeafEmb (fiveLeafLiteralCert e) e.1 := fun e ↦ by
    rcases (fiveLeaf_mem_internalEdgeSet_iff e.1).mp e.2 with he | he <;> rw [he]
    · simpa [he] using hdist01
    · simpa [he] using hdist12
  have hcards : ∀ {e f : fiveLeafTree.internalEdgeSet}, AreAdjacentEdges e.1 f.1 →
      ((fiveLeafLiteralCert e).labels ∩ (fiveLeafLiteralCert f).labels).card = 3 := by
    intro e f hadj
    rw [areAdjacentEdges_iff] at hadj
    rcases (fiveLeaf_mem_internalEdgeSet_iff e.1).mp e.2 with he | he <;>
      rcases (fiveLeaf_mem_internalEdgeSet_iff f.1).mp f.2 with hf | hf
    · exact (hadj.1 (he.trans hf.symm)).elim
    · simp only [fiveLeafLiteralCert_apply_zero_one he, fiveLeafLiteralCert_apply_one_two hf]
      decide
    · simp only [fiveLeafLiteralCert_apply_one_two he, fiveLeafLiteralCert_apply_zero_one hf]
      decide
    · exact (hadj.1 (he.trans hf.symm)).elim
  have hnot_cert : ¬fiveLeafTree.IsLinkedQuartetCertificate fiveLeafEmb fiveLeafLiteralCert := by
    intro hcert
    let e₀ : fiveLeafTree.internalEdgeSet :=
      ⟨s(0, 1), (fiveLeaf_mem_internalEdgeSet_iff _).mpr (Or.inl rfl)⟩
    let e₁ : fiveLeafTree.internalEdgeSet :=
      ⟨s(1, 2), (fiveLeaf_mem_internalEdgeSet_iff _).mpr (Or.inr rfl)⟩
    have hadj : AreAdjacentEdges e₁.1 e₀.1 :=
      areAdjacentEdges_iff.mpr ⟨by decide, 1, Sym2.mem_mk_left 1 2, Sym2.mem_mk_right 0 1⟩
    have hnot := hcert.not_distinguishes_adj hadj
    rw [fiveLeafLiteralCert_apply_one_two rfl] at hnot
    exact hnot hdist01_bad
  have hnot_def : ¬fiveLeafTree.DefinesByQuartets fiveLeafEmb (Set.range fiveLeafLiteralCert) := by
    let leafR : Fin 5 ↪ Fin 8 := (Equiv.swap (2 : Fin 5) 4).toEmbedding.trans fiveLeafEmb
    have hleafR0 : leafR 0 = 3 := by simp [leafR, fiveLeafEmb_apply, Equiv.swap_apply_def]
    have hleafR1 : leafR 1 = 4 := by simp [leafR, fiveLeafEmb_apply, Equiv.swap_apply_def]
    have hleafR2 : leafR 2 = 7 := by simp [leafR, fiveLeafEmb_apply]
    have hleafR3 : leafR 3 = 6 := by simp [leafR, fiveLeafEmb_apply, Equiv.swap_apply_def]
    have hleafR4 : leafR 4 = 5 := by simp [leafR, fiveLeafEmb_apply]
    have hrange : Set.range leafR = Set.range fiveLeafEmb := by
      ext v
      exact ⟨fun ⟨x, hx⟩ ↦ ⟨Equiv.swap 2 4 x, hx⟩,
        fun ⟨x, hx⟩ ↦ ⟨Equiv.swap 2 4 x, by simp [leafR, hx]⟩⟩
    have hbin : fiveLeafTree.IsBinaryPhylogeneticXTree leafR := by
      refine ⟨⟨isTree_fiveLeafTree, fun v ↦ ?_,
        isBinaryPhylogeneticXTree_fiveLeafTree.three_le_ncard_neighborSet_of_not_terminal⟩,
        isBinaryPhylogeneticXTree_fiveLeafTree.ncard_neighborSet_eq_three_of_not_terminal⟩
      rw [isBinaryPhylogeneticXTree_fiveLeafTree.isTerminalVertex_iff_mem_range v, hrange]
    have hdisp_0123 : fiveLeafTree.DisplaysQuartet leafR
        (Quartet.ofFour (0 : Fin 5) 1 2 3 (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)) := by
      refine (isTree_fiveLeafTree.distinguishesEdge_ofFour_of_mem_splitSide
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h01 ?_ ?_ ?_ ?_
        ).displaysQuartet isTree_fiveLeafTree
      · rw [hleafR0]; exact hs01_3
      · rw [hleafR1]; exact hs01_4
      · rw [hleafR2]; exact hs01_7
      · rw [hleafR3]; exact hs01_6
    have hdisp_0134 : fiveLeafTree.DisplaysQuartet leafR
        (Quartet.ofFour (0 : Fin 5) 1 3 4 (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)) := by
      refine (isTree_fiveLeafTree.distinguishesEdge_ofFour_of_mem_splitSide
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h01 ?_ ?_ ?_ ?_
        ).displaysQuartet isTree_fiveLeafTree
      · rw [hleafR0]; exact hs01_3
      · rw [hleafR1]; exact hs01_4
      · rw [hleafR3]; exact hs01_6
      · rw [hleafR4]; exact hs01_5
    intro hdef
    obtain ⟨iso⟩ := hdef.nonempty_xTreeIso hbin.toIsPhylogeneticXTree (by
      rintro q ⟨e, rfl⟩
      rcases (fiveLeaf_mem_internalEdgeSet_iff e.1).mp e.2 with he | he
      · rw [fiveLeafLiteralCert_apply_zero_one he]; exact hdisp_0123
      · rw [fiveLeafLiteralCert_apply_one_two he]; exact hdisp_0134)
    have hdisp_12 : fiveLeafTree.DisplaysQuartet fiveLeafEmb
        (Quartet.ofFour (0 : Fin 5) 2 3 4 (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)) := by
      refine (isTree_fiveLeafTree.distinguishesEdge_ofFour_of_mem_splitSide
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h12 ?_ ?_ ?_ ?_
        ).displaysQuartet isTree_fiveLeafTree
      · simpa [fiveLeafEmb_apply] using hs12_3
      · simpa [fiveLeafEmb_apply] using hs12_5
      · simpa [fiveLeafEmb_apply] using hs12_6
      · simpa [fiveLeafEmb_apply] using hs12_7
    have hdisp_R := (iso.displaysQuartet_iff).mp hdisp_12
    rw [displaysQuartet_ofFour_iff_disjoint_pathSubgraph isTree_fiveLeafTree] at hdisp_R
    have h1_in1 : (1 : Fin 8) ∈
        (isTree_fiveLeafTree.pathSubgraph (leafR 0) (leafR 2)).verts := by
      rw [hleafR0, hleafR2, IsTree.mem_verts_pathSubgraph_iff]
      let w : fiveLeafTree.Walk (3 : Fin 8) 7 :=
        Walk.cons ((fiveLeafTree_def 3 0).mpr (by decide))
          (Walk.cons h01 (Walk.cons h12 (Walk.cons ((fiveLeafTree_def 2 7).mpr (by decide))
            Walk.nil)))
      have hw : w.IsPath := by
        rw [Walk.isPath_def]
        simp only [w, Walk.support_cons, Walk.support_nil]
        decide
      rw [← isTree_fiveLeafTree.uniquePath_eq_of_isPath hw]
      simp [w]
    have h1_in2 : (1 : Fin 8) ∈
        (isTree_fiveLeafTree.pathSubgraph (leafR 3) (leafR 4)).verts := by
      rw [hleafR3, hleafR4, IsTree.mem_verts_pathSubgraph_iff]
      let w : fiveLeafTree.Walk (6 : Fin 8) 5 :=
        Walk.cons ((fiveLeafTree_def 6 2).mpr (by decide))
          (Walk.cons h12.symm (Walk.cons ((fiveLeafTree_def 1 5).mpr (by decide)) Walk.nil))
      have hw : w.IsPath := by
        rw [Walk.isPath_def]
        simp only [w, Walk.support_cons, Walk.support_nil]
        decide
      rw [← isTree_fiveLeafTree.uniquePath_eq_of_isPath hw]
      simp [w]
    exact Set.disjoint_left.mp hdisp_R h1_in1 h1_in2
  exact ⟨⟨not_isLinkedQuartetCertificate_fiveLeafBadCert,
      not_definesByQuartets_range_fiveLeafBadCert⟩,
    hdist_all, fun e ↦ (hdist_all e).displaysQuartet isTree_fiveLeafTree,
    hcards, hnot_cert, hnot_def⟩

/-- Non-vacuity witness for linked quartet certificates on `(fiveLeafTree, fiveLeafEmb)`:
a genuine binary phylogenetic `Fin 5`-tree with two internal edges and a valid linked certificate
defining it. -/
theorem fiveLeaf_non_vacuity :
    fiveLeafTree.IsBinaryPhylogeneticXTree fiveLeafEmb ∧
      Fintype.card (Fin 5) = 5 ∧
      fiveLeafTree.internalEdgeSet.ncard = 2 ∧
      fiveLeafTree.IsLinkedQuartetCertificate fiveLeafEmb fiveLeafGoodCert ∧
      fiveLeafTree.DefinesByQuartets fiveLeafEmb (Set.range fiveLeafGoodCert) := by
  refine ⟨fiveLeafTree_isBinary, Fintype.card_fin 5, ?_,
    fiveLeaf_linked_cert_definitive.1, fiveLeaf_linked_cert_definitive.2⟩
  have h5 := fiveLeafTree_isBinary.ncard_internalEdgeSet_add_three
    (by decide : 3 ≤ Fintype.card (Fin 5))
  rw [Fintype.card_fin] at h5
  omega

end LinkedBridges

/-! ### 2. Same-Side Support, Conflict Graph, and Routing Width (`def:conflict`) -/

section ConflictGraph

variable {V X : Type*}

private lemma finite_internalEdgeSet [Finite V] (T : SimpleGraph V) :
    Finite T.internalEdgeSet := by
  have : Finite (Sym2 V) :=
    Finite.of_surjective (fun p : V × V ↦ s(p.1, p.2)) Sym2.mk_surjective
  exact Subtype.finite

private lemma pathSubgraph_pair_eq_subtreeHull {T : SimpleGraph V} (hT : T.IsTree)
    {leaf : X ↪ V} {a b : X} (hab : a ≠ b) :
    hT.pathSubgraph (leaf a) (leaf b) = T.subtreeHull (leaf '' (s(a, b) : Set X)) := by
  have himg : leaf '' (s(a, b) : Set X) = {leaf a, leaf b} := by
    ext v
    simp [Sym2.coe_mk]
  have hnt : ({leaf a, leaf b} : Set V).Nontrivial :=
    ⟨leaf a, Set.mem_insert _ _, leaf b, by simp, fun h ↦ hab (leaf.injective h)⟩
  have hdiff : ({leaf a, leaf b} : Set V) \ {leaf a} = {leaf b} := by
    ext z
    simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨hz, hza⟩ ↦ hz.elim (fun h ↦ (hza h).elim) id,
      fun hz ↦ ⟨Or.inr hz, hz ▸ fun h ↦ hab (leaf.injective h.symm)⟩⟩
  rw [himg, hT.subtreeHull_eq_biSup_diff_pathSubgraph hnt (Set.mem_insert _ _), hdiff,
    iSup_singleton]

private lemma subtreeHull_sym2_image_eq {T : SimpleGraph V} (hT : T.IsTree)
    {leaf : X ↪ V} {p : Sym2 X} (hp : ¬p.IsDiag) :
    T.subtreeHull (leaf '' (p : Set X)) = hT.pathSubgraph (leaf p.out.1) (leaf p.out.2) := by
  have hp_eq : p = s(p.out.1, p.out.2) := p.out_eq.symm
  have hne : p.out.1 ≠ p.out.2 := by rwa [hp_eq, Sym2.mk_isDiag_iff] at hp
  conv_lhs => rw [hp_eq]
  exact (pathSubgraph_pair_eq_subtreeHull hT hne).symm

/-- The same-side support `S(e)` of `q e`: the finset of internal edges `f ∈ E⁰(T)` lying on
either same-side path `P_T(a_e, b_e)` or `P_T(c_e, d_e)` for `q e = a_e b_e | c_e d_e`. -/
noncomputable def sameSideEdges [Finite V] {T : SimpleGraph V} (hT : T.IsTree) (leaf : X ↪ V)
    (q : T.internalEdgeSet → Quartet X) (e : T.internalEdgeSet) : Finset T.internalEdgeSet := by
  classical
  have : Finite T.internalEdgeSet := finite_internalEdgeSet T
  exact (Set.toFinite {f : T.internalEdgeSet |
    ∃ a b c d : X, (q e).toSym2 = s(s(a, b), s(c, d)) ∧
      (f.1 ∈ (hT.pathSubgraph (leaf a) (leaf b)).edgeSet ∨
        f.1 ∈ (hT.pathSubgraph (leaf c) (leaf d)).edgeSet)}).toFinset

/-- Definitional set characterization of `sameSideEdges`. -/
theorem sameSideEdges_def [Finite V] {T : SimpleGraph V} (hT : T.IsTree) (leaf : X ↪ V)
    (q : T.internalEdgeSet → Quartet X) (e : T.internalEdgeSet) :
    (sameSideEdges hT leaf q e : Set T.internalEdgeSet) =
      {f : T.internalEdgeSet |
        ∃ a b c d : X, (q e).toSym2 = s(s(a, b), s(c, d)) ∧
          (f.1 ∈ (hT.pathSubgraph (leaf a) (leaf b)).edgeSet ∨
            f.1 ∈ (hT.pathSubgraph (leaf c) (leaf d)).edgeSet)} := by
  classical
  dsimp only [sameSideEdges]
  exact Set.Finite.coe_toFinset _

/-- Membership characterization of `sameSideEdges`. -/
theorem mem_sameSideEdges_iff [Finite V] {T : SimpleGraph V} (hT : T.IsTree) (leaf : X ↪ V)
    (q : T.internalEdgeSet → Quartet X) {e f : T.internalEdgeSet} :
    f ∈ sameSideEdges hT leaf q e ↔
      ∃ a b c d : X, (q e).toSym2 = s(s(a, b), s(c, d)) ∧
        (f.1 ∈ (hT.pathSubgraph (leaf a) (leaf b)).edgeSet ∨
          f.1 ∈ (hT.pathSubgraph (leaf c) (leaf d)).edgeSet) := by
  rw [← Finset.mem_coe, sameSideEdges_def]
  rfl

/-- Subtree-hull characterization of `sameSideEdges`. -/
theorem mem_sameSideEdges_iff_subtreeHull [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    (leaf : X ↪ V) (q : T.internalEdgeSet → Quartet X) {e f : T.internalEdgeSet} :
    f ∈ sameSideEdges hT leaf q e ↔
      ∃ p₁ p₂ : Sym2 X, (q e).toSym2 = s(p₁, p₂) ∧
        (f.1 ∈ (T.subtreeHull (leaf '' (p₁ : Set X))).edgeSet ∨
          f.1 ∈ (T.subtreeHull (leaf '' (p₂ : Set X))).edgeSet) := by
  rw [mem_sameSideEdges_iff]
  constructor
  · rintro ⟨a, b, c, d, hq, hf⟩
    have hp₁ : ¬s(a, b).IsDiag := (q e).not_isDiag_mem _ (hq ▸ Sym2.mem_mk_left _ _)
    have hp₂ : ¬s(c, d).IsDiag := (q e).not_isDiag_mem _ (hq ▸ Sym2.mem_mk_right _ _)
    have hab : a ≠ b := by rwa [Sym2.mk_isDiag_iff] at hp₁
    have hcd : c ≠ d := by rwa [Sym2.mk_isDiag_iff] at hp₂
    refine ⟨s(a, b), s(c, d), hq, ?_⟩
    rwa [← pathSubgraph_pair_eq_subtreeHull hT hab, ← pathSubgraph_pair_eq_subtreeHull hT hcd]
  · rintro ⟨p₁, p₂, hq, hf⟩
    have hp₁ : ¬p₁.IsDiag := (q e).not_isDiag_mem _ (hq ▸ Sym2.mem_mk_left _ _)
    have hp₂ : ¬p₂.IsDiag := (q e).not_isDiag_mem _ (hq ▸ Sym2.mem_mk_right _ _)
    have hp₁_eq : s(p₁.out.1, p₁.out.2) = p₁ := p₁.out_eq
    have hp₂_eq : s(p₂.out.1, p₂.out.2) = p₂ := p₂.out_eq
    refine ⟨p₁.out.1, p₁.out.2, p₂.out.1, p₂.out.2, by rw [hq, hp₁_eq, hp₂_eq], ?_⟩
    rwa [subtreeHull_sym2_image_eq hT hp₁, subtreeHull_sym2_image_eq hT hp₂] at hf

private lemma not_mem_edgeSet_pathSubgraph_of_reachable_deleteEdges {T : SimpleGraph V}
    (hT : T.IsTree) {e : Sym2 V} {u v : V}
    (hreach : (T.deleteEdges {e}).Reachable u v) :
    e ∉ (hT.pathSubgraph u v).edgeSet := by
  classical
  intro he_sub
  have he_path : e ∈ (hT.uniquePath u v).edges := by
    simpa [IsTree.pathSubgraph_def, Walk.edgeSet_toSubgraph] using he_sub
  obtain ⟨w⟩ := hreach
  let wT : T.Walk u v := w.map (Hom.ofLE (deleteEdges_le {e}))
  have he_wT : e ∉ wT.edges := by
    intro he_in
    rw [Walk.edges_map] at he_in
    rcases List.mem_map.mp he_in with ⟨e', he', he'_eq⟩
    have hw_del := w.edges_subset_edgeSet he'
    rw [edgeSet_deleteEdges] at hw_del
    have he_eq : e = e' := by simpa [Hom.ofLE] using he'_eq.symm
    exact hw_del.2 (he_eq ▸ Set.mem_singleton e)
  have huniq : hT.uniquePath u v = wT.toPath.val :=
    (hT.uniquePath_eq_of_isPath wT.toPath.property).symm
  rw [huniq] at he_path
  exact he_wT (Walk.edges_bypass_subset_edges wT he_path)

/-- If `q e` distinguishes the internal edge `e`, then `e ∉ sameSideEdges hT leaf q e`. -/
theorem not_mem_sameSideEdges_self [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    (leaf : X ↪ V) (q : T.internalEdgeSet → Quartet X) {e : T.internalEdgeSet}
    (hdist : T.DistinguishesEdge leaf (q e) e.1) :
    e ∉ sameSideEdges hT leaf q e := by
  rw [mem_sameSideEdges_iff]
  rintro ⟨a, b, c, d, hq, hf | hf⟩
  · have hr := (hdist.2 s(a, b) s(c, d) hq).1 a (Sym2.mem_mk_left a b) b (Sym2.mem_mk_right a b)
    exact not_mem_edgeSet_pathSubgraph_of_reachable_deleteEdges hT hr hf
  · have hr := (hdist.2 s(a, b) s(c, d) hq).2.1 c (Sym2.mem_mk_left c d)
      d (Sym2.mem_mk_right c d)
    exact not_mem_edgeSet_pathSubgraph_of_reachable_deleteEdges hT hr hf

/-- The conflict graph `Γ(Q)` on vertex set `E⁰(T)`: distinct internal edges `e ≠ f` are adjacent
iff `f ∈ sameSideEdges hT leaf q e` or `e ∈ sameSideEdges hT leaf q f`. -/
noncomputable def conflictGraph [Finite V] {T : SimpleGraph V} (hT : T.IsTree) (leaf : X ↪ V)
    (q : T.internalEdgeSet → Quartet X) : SimpleGraph T.internalEdgeSet where
  Adj e f := e ≠ f ∧ (f ∈ sameSideEdges hT leaf q e ∨ e ∈ sameSideEdges hT leaf q f)
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional characterization of `conflictGraph`. -/
theorem conflictGraph_def [Finite V] {T : SimpleGraph V} (hT : T.IsTree) (leaf : X ↪ V)
    (q : T.internalEdgeSet → Quartet X) :
    conflictGraph hT leaf q =
      { Adj := fun e f ↦ e ≠ f ∧ (f ∈ sameSideEdges hT leaf q e ∨ e ∈ sameSideEdges hT leaf q f)
        symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.symm⟩⟩
        loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ } := by
  rfl

/-- Adjacency characterization in `conflictGraph`. -/
@[simp]
theorem conflictGraph_adj [Finite V] {T : SimpleGraph V} (hT : T.IsTree) (leaf : X ↪ V)
    (q : T.internalEdgeSet → Quartet X) {e f : T.internalEdgeSet} :
    (conflictGraph hT leaf q).Adj e f ↔
      e ≠ f ∧ (f ∈ sameSideEdges hT leaf q e ∨ e ∈ sameSideEdges hT leaf q f) := by
  rfl

/-- When `q` distinguishes both `e` and `f`, `e ≠ f` is automatic from `f ∈ S(e)` or `e ∈ S(f)`. -/
theorem conflictGraph_adj_iff_of_distinguishes [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    (leaf : X ↪ V) {q : T.internalEdgeSet → Quartet X} {e f : T.internalEdgeSet}
    (he : T.DistinguishesEdge leaf (q e) e.1) (hf : T.DistinguishesEdge leaf (q f) f.1) :
    (conflictGraph hT leaf q).Adj e f ↔
      f ∈ sameSideEdges hT leaf q e ∨ e ∈ sameSideEdges hT leaf q f := by
  rw [conflictGraph_adj]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun hEq ↦ ?_, h⟩⟩
  rcases h with hfe | hef
  · exact not_mem_sameSideEdges_self hT leaf q he (hEq ▸ hfe)
  · exact not_mem_sameSideEdges_self hT leaf q hf (hEq ▸ hef)

/-- The maximum same-side support cardinality `σ(Q) = max_{e ∈ E⁰(T)} |S(e)|`. -/
noncomputable def maxSupportCard [Finite V] {T : SimpleGraph V} (hT : T.IsTree) (leaf : X ↪ V)
    (q : T.internalEdgeSet → Quartet X) : ℕ := by
  classical
  have : Finite T.internalEdgeSet := finite_internalEdgeSet T
  let _ : Fintype T.internalEdgeSet := Fintype.ofFinite T.internalEdgeSet
  exact Finset.univ.sup fun e : T.internalEdgeSet ↦ (sameSideEdges hT leaf q e).card

/-- Definitional characterization of `maxSupportCard`. -/
theorem maxSupportCard_def [Finite V] {T : SimpleGraph V} (hT : T.IsTree) (leaf : X ↪ V)
    (q : T.internalEdgeSet → Quartet X) [Fintype T.internalEdgeSet] :
    maxSupportCard hT leaf q =
      Finset.univ.sup fun e : T.internalEdgeSet ↦ (sameSideEdges hT leaf q e).card := by
  classical
  dsimp only [maxSupportCard]
  congr 1
  ext x
  simp

/-- Every `sameSideEdges` finset has cardinality at most `maxSupportCard`. -/
theorem card_sameSideEdges_le_maxSupportCard [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    (leaf : X ↪ V) (q : T.internalEdgeSet → Quartet X) (e : T.internalEdgeSet) :
    (sameSideEdges hT leaf q e).card ≤ maxSupportCard hT leaf q := by
  classical
  have : Finite T.internalEdgeSet := finite_internalEdgeSet T
  let _ : Fintype T.internalEdgeSet := Fintype.ofFinite T.internalEdgeSet
  rw [maxSupportCard_def]
  exact Finset.le_sup (f := fun x : T.internalEdgeSet ↦ (sameSideEdges hT leaf q x).card)
    (Finset.mem_univ e)

/-- Upper bound for `maxSupportCard` from a uniform pointwise bound on `sameSideEdges`. -/
theorem maxSupportCard_le_of_forall_card_le [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    (leaf : X ↪ V) (q : T.internalEdgeSet → Quartet X) {k : ℕ}
    (hk : ∀ e : T.internalEdgeSet, (sameSideEdges hT leaf q e).card ≤ k) :
    maxSupportCard hT leaf q ≤ k := by
  classical
  have : Finite T.internalEdgeSet := finite_internalEdgeSet T
  let _ : Fintype T.internalEdgeSet := Fintype.ofFinite T.internalEdgeSet
  rw [maxSupportCard_def]
  exact Finset.sup_le fun e _ ↦ hk e

/-- The maximum same-side load `λ(Q) = max_{f ∈ E⁰(T)} |{e ∈ E⁰(T) : f ∈ S(e)}|`. -/
noncomputable def maxLoadCard [Finite V] {T : SimpleGraph V} (hT : T.IsTree) (leaf : X ↪ V)
    (q : T.internalEdgeSet → Quartet X) : ℕ := by
  classical
  have : Finite T.internalEdgeSet := finite_internalEdgeSet T
  let _ : Fintype T.internalEdgeSet := Fintype.ofFinite T.internalEdgeSet
  exact Finset.univ.sup fun f : T.internalEdgeSet ↦
    ({e : T.internalEdgeSet | f ∈ sameSideEdges hT leaf q e}).ncard

/-- Definitional characterization of `maxLoadCard`. -/
theorem maxLoadCard_def [Finite V] {T : SimpleGraph V} (hT : T.IsTree) (leaf : X ↪ V)
    (q : T.internalEdgeSet → Quartet X) [Fintype T.internalEdgeSet] :
    maxLoadCard hT leaf q =
      Finset.univ.sup fun f : T.internalEdgeSet ↦
        ({e : T.internalEdgeSet | f ∈ sameSideEdges hT leaf q e}).ncard := by
  classical
  dsimp only [maxLoadCard]
  congr 1
  ext x
  simp

/-- For each internal edge `f`, at most `maxLoadCard` internal edges contain `f` in their
same-side support. -/
theorem ncard_load_le_maxLoadCard [Finite V] {T : SimpleGraph V} (hT : T.IsTree) (leaf : X ↪ V)
    (q : T.internalEdgeSet → Quartet X) (f : T.internalEdgeSet) :
    ({e : T.internalEdgeSet | f ∈ sameSideEdges hT leaf q e}).ncard ≤ maxLoadCard hT leaf q := by
  classical
  have : Finite T.internalEdgeSet := finite_internalEdgeSet T
  let _ : Fintype T.internalEdgeSet := Fintype.ofFinite T.internalEdgeSet
  rw [maxLoadCard_def]
  exact Finset.le_sup
    (f := fun y : T.internalEdgeSet ↦
      ({e : T.internalEdgeSet | y ∈ sameSideEdges hT leaf q e}).ncard)
    (Finset.mem_univ f)

/-- Upper bound for `maxLoadCard` from a uniform pointwise load bound. -/
theorem maxLoadCard_le_of_forall_ncard_le [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    (leaf : X ↪ V) (q : T.internalEdgeSet → Quartet X) {k : ℕ}
    (hk : ∀ f : T.internalEdgeSet,
      ({e : T.internalEdgeSet | f ∈ sameSideEdges hT leaf q e}).ncard ≤ k) :
    maxLoadCard hT leaf q ≤ k := by
  classical
  have : Finite T.internalEdgeSet := finite_internalEdgeSet T
  let _ : Fintype T.internalEdgeSet := Fintype.ofFinite T.internalEdgeSet
  rw [maxLoadCard_def]
  exact Finset.sup_le fun f _ ↦ hk f

/-- The routing width `ρ(Q) = σ(Q) + λ(Q)` of a certificate `q`. -/
noncomputable def routingWidth [Finite V] {T : SimpleGraph V} (hT : T.IsTree) (leaf : X ↪ V)
    (q : T.internalEdgeSet → Quartet X) : ℕ :=
  maxSupportCard hT leaf q + maxLoadCard hT leaf q

/-- Definitional characterization of `routingWidth`. -/
theorem routingWidth_def [Finite V] {T : SimpleGraph V} (hT : T.IsTree) (leaf : X ↪ V)
    (q : T.internalEdgeSet → Quartet X) :
    routingWidth hT leaf q = maxSupportCard hT leaf q + maxLoadCard hT leaf q := by
  rfl

/-- Every vertex in `conflictGraph hT leaf q` has neighbor set of cardinality at most
`routingWidth hT leaf q`. -/
theorem ncard_neighborSet_conflictGraph_le [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    (leaf : X ↪ V) (q : T.internalEdgeSet → Quartet X) (e : T.internalEdgeSet) :
    ((conflictGraph hT leaf q).neighborSet e).ncard ≤ routingWidth hT leaf q := by
  have : Finite T.internalEdgeSet := finite_internalEdgeSet T
  have hsub : (conflictGraph hT leaf q).neighborSet e ⊆
      (sameSideEdges hT leaf q e : Set T.internalEdgeSet) ∪
        {f : T.internalEdgeSet | e ∈ sameSideEdges hT leaf q f} := fun f hf ↦ by
    rw [mem_neighborSet, conflictGraph_adj] at hf
    exact hf.2
  have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
  have h2 := Set.ncard_union_le (sameSideEdges hT leaf q e : Set T.internalEdgeSet)
    {f : T.internalEdgeSet | e ∈ sameSideEdges hT leaf q f}
  have h3 :
      (sameSideEdges hT leaf q e : Set T.internalEdgeSet).ncard ≤ maxSupportCard hT leaf q := by
    rw [Set.ncard_coe_finset]
    exact card_sameSideEdges_le_maxSupportCard hT leaf q e
  have h4 : ({f : T.internalEdgeSet | e ∈ sameSideEdges hT leaf q f}).ncard ≤
      maxLoadCard hT leaf q :=
    ncard_load_le_maxLoadCard hT leaf q e
  rw [routingWidth_def]
  omega

/-- Every vertex in `conflictGraph hT leaf q` has degree at most `routingWidth hT leaf q`. -/
theorem degree_conflictGraph_le [Finite V] {T : SimpleGraph V} (hT : T.IsTree) (leaf : X ↪ V)
    (q : T.internalEdgeSet → Quartet X) [Fintype T.internalEdgeSet]
    [DecidableRel (conflictGraph hT leaf q).Adj] (e : T.internalEdgeSet) :
    (conflictGraph hT leaf q).degree e ≤ routingWidth hT leaf q := by
  rw [← SimpleGraph.ncard_neighborSet]
  exact ncard_neighborSet_conflictGraph_le hT leaf q e

/-- The maximum degree of `conflictGraph hT leaf q` is at most `routingWidth hT leaf q`. -/
theorem maxDegree_conflictGraph_le [Finite V] {T : SimpleGraph V} (hT : T.IsTree) (leaf : X ↪ V)
    (q : T.internalEdgeSet → Quartet X) [Fintype T.internalEdgeSet]
    [DecidableRel (conflictGraph hT leaf q).Adj] :
    (conflictGraph hT leaf q).maxDegree ≤ routingWidth hT leaf q :=
  SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun e ↦ degree_conflictGraph_le hT leaf q e

end ConflictGraph

/-! ### 3. Conflict-Graph Packing Criterion (`thm:routing-packing`) & Witnesses -/

section RoutingPacking

variable {V X : Type*}

/-- Boundary case `m = 0` (`|X| ≤ 3`): the empty character collection `∅` defines `(T, leaf)`
using `r`-state characters. -/
theorem definesByRStateCharacters_empty_of_card_le_three [Finite V] [Fintype X] [DecidableEq X]
    {T : SimpleGraph V} {leaf : X ↪ V} (hT : T.IsBinaryPhylogeneticXTree leaf)
    (hX : Fintype.card X ≤ 3) (r : ℕ) :
    T.DefinesByRStateCharacters leaf r ∅ := by
  rw [definesByRStateCharacters_def]
  refine ⟨⟨fun _ h ↦ (Finset.notMem_empty _ h).elim, fun {V'} _ {T'} {leaf'} hT' _ ↦ ?_⟩,
    fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
  refine hT.nonempty_xTreeIso_of_forall_displaysQuartet hT' fun q _ ↦ ?_
  exfalso
  have h4 := q.card_labels
  have hle : q.labels.card ≤ Fintype.card X := q.labels.card_le_univ
  omega

/-- On a finite binary phylogenetic `X`-tree with `|X| ≤ 3`, `minDefiningCharacters T leaf r = 0`.
-/
@[simp]
theorem minDefiningCharacters_eq_zero_of_card_le_three [Finite V] [Fintype X] [DecidableEq X]
    {T : SimpleGraph V} {leaf : X ↪ V} (hT : T.IsBinaryPhylogeneticXTree leaf)
    (hX : Fintype.card X ≤ 3) (r : ℕ) :
    minDefiningCharacters T leaf r = 0 := by
  rw [minDefiningCharacters_def]
  exact Nat.eq_zero_of_le_zero (Nat.sInf_le
    ⟨∅, definesByRStateCharacters_empty_of_card_le_three hT hX r, Finset.card_empty⟩)

/-- **Conflict-graph packing criterion (`thm:routing-packing`)**: if `r ≥ 2`, `q = r - 1`,
`m = |X| - 3 = |E⁰(T)|`, and `q_cert` is a linked edge-quartet certificate whose routing width
satisfies `routingWidth hT.isTree leaf q_cert + 1 ≤ (m + q - 1) / q`, then `(T, leaf)` is defined
by exactly `(m + q - 1) / q` characters each having at most `r` states. -/
theorem definesByRStateCharacters_of_routingWidth_le [Finite V] [Fintype X] [DecidableEq X]
    {T : SimpleGraph V} {leaf : X ↪ V} (hT : T.IsBinaryPhylogeneticXTree leaf)
    (hX : 3 ≤ Fintype.card X) {r : ℕ} (hr : 2 ≤ r)
    {q_cert : T.internalEdgeSet → Quartet X} (hcert : T.IsLinkedQuartetCertificate leaf q_cert)
    (hk : routingWidth hT.isTree leaf q_cert + 1 ≤
      (Fintype.card X - 3 + (r - 1) - 1) / (r - 1)) :
    ∃ C : Finset (Finpartition (Finset.univ : Finset X)),
      T.DefinesByRStateCharacters leaf r C ∧
        C.card = (Fintype.card X - 3 + (r - 1) - 1) / (r - 1) := by
  classical
  let q := r - 1
  let m := Fintype.card X - 3
  let k := (m + q - 1) / q
  have hq : 1 ≤ q := by omega
  have hk_pos : 1 ≤ k := by dsimp only [k, m, q]; omega
  by_cases hm0 : m = 0
  · exfalso
    have hk0 : k = 0 := by
      dsimp only [k, hm0]
      exact Nat.div_eq_of_lt (by omega)
    omega
  · have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero hm0
    have : Finite T.internalEdgeSet := finite_internalEdgeSet T
    let _ : Fintype T.internalEdgeSet := Fintype.ofFinite T.internalEdgeSet
    have hm_card : Fintype.card T.internalEdgeSet = m := by
      have hnc := hT.ncard_internalEdgeSet_add_three hX
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      dsimp only [m]
      omega
    have hk_le_m : k ≤ m := by
      have hqm : m ≤ q * m := Nat.le_mul_of_pos_left m hq
      have hlt : m + q - 1 < q * (m + 1) := by
        rw [mul_add, mul_one]
        omega
      exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul hlt)
    have hm_le_kq : m ≤ k * q := by
      have hdiv := Nat.div_add_mod (m + q - 1) q
      have hmod : (m + q - 1) % q < q := Nat.mod_lt _ hq
      change q * k + (m + q - 1) % q = m + q - 1 at hdiv
      rw [mul_comm k q]
      omega
    have hk_div_pos : 1 ≤ m / k := by
      calc 1 = k / k := (Nat.div_self hk_pos).symm
        _ ≤ m / k := Nat.div_le_div_right hk_le_m
    have hceil_le_q : (m + k - 1) / k ≤ q := by
      have hlt : m + k - 1 < k * (q + 1) := by
        rw [mul_add, mul_one]
        omega
      exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul hlt)
    let Γ := conflictGraph hT.isTree leaf q_cert
    have hΔ : Γ.maxDegree < k :=
      lt_of_le_of_lt (maxDegree_conflictGraph_le hT.isTree leaf q_cert) hk
    obtain ⟨B, hdisj, hcov, hindep, _, hlo, hhi⟩ :=
      SimpleGraph.exists_equitable_indepSet_partition_of_maxDegree_lt hΔ
    let B_edges : Fin k → Set (Sym2 V) := fun i ↦ Subtype.val '' (B i : Set T.internalEdgeSet)
    let χ : Fin k → Finpartition (Finset.univ : Finset X) := fun i ↦
      edgeCutCharacter T leaf (B_edges i)
    let C : Finset (Finpartition (Finset.univ : Finset X)) := Finset.univ.image χ
    have hB_edges_disj : ∀ {i j : Fin k}, i ≠ j → Disjoint (B_edges i) (B_edges j) := by
      intro i j hij
      rw [Set.disjoint_left]
      rintro _ ⟨e₁, he₁, rfl⟩ ⟨e₂, he₂, heq⟩
      have hEq : e₁ = e₂ := Subtype.ext heq.symm
      exact Finset.disjoint_left.mp (hdisj trivial trivial hij) he₁ (hEq ▸ he₂)
    have hB_edges_nonempty : ∀ i : Fin k, ((B_edges i) ∩ T.edgeSet).Nonempty := fun i ↦ by
      have hcard_pos : 0 < (B i).card := by
        have := hlo i
        rw [hm_card] at this
        omega
      obtain ⟨e, he⟩ := Finset.card_pos.mp hcard_pos
      exact ⟨e.1, ⟨e, he, rfl⟩, (mem_internalEdgeSet_iff.mp e.2).1⟩
    have hχ_inj : Function.Injective χ := fun i j heq ↦ by
      by_contra hij
      exact edgeCutCharacter_ne_of_disjoint_nonempty hT.toIsPhylogeneticXTree
        (hB_edges_disj hij) (Or.inl (hB_edges_nonempty i)) heq
    have hcardC : C.card = k := by
      rw [Finset.card_image_of_injective _ hχ_inj, Finset.card_univ, Fintype.card_fin]
    have hC_r : ∀ ψ ∈ C, ψ.parts.card ≤ r := fun ψ hψ ↦ by
      rcases Finset.mem_image.mp hψ with ⟨i, _, rfl⟩
      have hle : (χ i).parts.card ≤ (B_edges i).ncard + 1 :=
        card_parts_edgeCutCharacter_le hT.isTree leaf (B_edges i)
      have hnc : (B_edges i).ncard = (B i).card := by
        dsimp only [B_edges]
        rw [Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]
      have hBi_le : (B i).card ≤ q := by
        have := hhi i
        rw [hm_card] at this
        exact this.trans hceil_le_q
      omega
    have hC_def : T.DefinesByCharacters leaf C := by
      refine ⟨fun ψ hψ ↦ ?_, fun {V'} _ {T'} {leaf'} hT' hC' ↦ ?_⟩
      · rcases Finset.mem_image.mp hψ with ⟨i, _, rfl⟩
        exact isConvexCharacter_edgeCutCharacter hT.isTree leaf (B_edges i)
      · refine hcert.nonempty_xTreeIso hT hT' fun e ↦ ?_
        have he_univ : e ∈ Finset.univ.biUnion B := hcov.symm ▸ Finset.mem_univ e
        obtain ⟨i, _, heB⟩ := Finset.mem_biUnion.mp he_univ
        have hχi' : T'.IsConvexCharacter leaf' (χ i) :=
          hC' (χ i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
        have havoid : ∀ p₁ p₂ : Sym2 X, (q_cert e).toSym2 = s(p₁, p₂) →
            Disjoint (T.subtreeHull (leaf '' (p₁ : Set X))).edgeSet (B_edges i) := by
          intro p₁ p₂ hqp
          rw [Set.disjoint_left]
          rintro _ hx ⟨f, hfB, rfl⟩
          have hf_mem : f ∈ sameSideEdges hT.isTree leaf q_cert e :=
            (mem_sameSideEdges_iff_subtreeHull hT.isTree leaf q_cert).mpr ⟨p₁, p₂, hqp, Or.inl hx⟩
          by_cases hfe : f = e
          · subst hfe
            exact not_mem_sameSideEdges_self hT.isTree leaf q_cert (hcert.distinguishes f) hf_mem
          · have hnotAdj := hindep i (Finset.mem_coe.mpr heB) (Finset.mem_coe.mpr hfB) (Ne.symm hfe)
            exact hnotAdj
              ((conflictGraph_adj hT.isTree leaf q_cert).mpr ⟨Ne.symm hfe, Or.inl hf_mem⟩)
        exact displaysQuartet_of_isConvexCharacter_edgeCutCharacter (B := B_edges i) hT.isTree
          (hcert.distinguishes e) ⟨e, heB, rfl⟩ havoid hχi'
    exact ⟨C, (definesByRStateCharacters_def T leaf r C).mpr ⟨hC_def, hC_r⟩, hcardC⟩

/-- Exact Semple–Steel attainment under the routing-width packing hypothesis:
`minDefiningCharacters T leaf r = (|X| - 3 + (r - 1) - 1) / (r - 1)`. -/
theorem minDefiningCharacters_eq_of_routingWidth_le [Finite V] [Fintype X] [DecidableEq X]
    {T : SimpleGraph V} {leaf : X ↪ V} (hT : T.IsBinaryPhylogeneticXTree leaf)
    (hX : 3 ≤ Fintype.card X) {r : ℕ} (hr : 2 ≤ r)
    {q_cert : T.internalEdgeSet → Quartet X} (hcert : T.IsLinkedQuartetCertificate leaf q_cert)
    (hk : routingWidth hT.isTree leaf q_cert + 1 ≤
      (Fintype.card X - 3 + (r - 1) - 1) / (r - 1)) :
    minDefiningCharacters T leaf r = (Fintype.card X - 3 + (r - 1) - 1) / (r - 1) := by
  obtain ⟨C, hC_def, hC_card⟩ :=
    definesByRStateCharacters_of_routingWidth_le hT hX hr hcert hk
  refine le_antisymm ?_ (semple_steel_lower_bound_minDefiningCharacters hT hr hX)
  rw [minDefiningCharacters_def, ← hC_card]
  exact Nat.sInf_le ⟨C, hC_def, rfl⟩

/-- Combined boundary and packing equality: `minDefiningCharacters T leaf r` equals
`⌈(|X| - 3) / (r - 1)⌉` whenever `|X| = 3` (`m = 0`) or
`routingWidth + 1 ≤ ⌈(|X| - 3) / (r - 1)⌉`. -/
theorem minDefiningCharacters_eq_of_card_eq_three_or_routingWidth_le
    [Finite V] [Fintype X] [DecidableEq X]
    {T : SimpleGraph V} {leaf : X ↪ V} (hT : T.IsBinaryPhylogeneticXTree leaf)
    (hX : 3 ≤ Fintype.card X) {r : ℕ} (hr : 2 ≤ r)
    {q_cert : T.internalEdgeSet → Quartet X} (hcert : T.IsLinkedQuartetCertificate leaf q_cert)
    (hcond : Fintype.card X = 3 ∨
      routingWidth hT.isTree leaf q_cert + 1 ≤
        (Fintype.card X - 3 + (r - 1) - 1) / (r - 1)) :
    minDefiningCharacters T leaf r = (Fintype.card X - 3 + (r - 1) - 1) / (r - 1) := by
  rcases hcond with h3 | hk
  · have hdiv0 : (Fintype.card X - 3 + (r - 1) - 1) / (r - 1) = 0 := by
      rw [h3]
      exact Nat.div_eq_of_lt (by omega)
    rw [hdiv0]
    exact minDefiningCharacters_eq_zero_of_card_le_three hT (by omega) r
  · exact minDefiningCharacters_eq_of_routingWidth_le hT hX hr hcert hk

/-- Concrete `m = 0` (`|X| = 3`) non-vacuity witness on `clawGraph 3`:
`minDefiningCharacters (clawGraph 3) (clawLeaf 3) r = 0` for every `r : ℕ`. -/
theorem minDefiningCharacters_clawGraph_three (r : ℕ) :
    (clawGraph 3).DefinesByRStateCharacters (clawLeaf 3) r ∅ ∧
      minDefiningCharacters (clawGraph 3) (clawLeaf 3) r = 0 :=
  ⟨definesByRStateCharacters_empty_of_card_le_three isBinaryPhylogeneticXTree_clawGraph_three
      (by decide) r,
    minDefiningCharacters_eq_zero_of_card_le_three isBinaryPhylogeneticXTree_clawGraph_three
      (by decide) r⟩

private lemma quartetTree_mem_internalEdgeSet_iff (e : Sym2 (Fin 6)) :
    e ∈ quartetTree.internalEdgeSet ↔ e = s(0, 1) := by
  rw [mem_internalEdgeSet_iff]
  induction e using Sym2.ind with | _ u v =>
  constructor
  · rintro ⟨hedge, hnt⟩
    rw [mem_edgeSet, quartetTree_def] at hedge
    have hnot : ∀ i : Fin 4, quartetLeaf i ∉ s(u, v) := fun i hmem ↦
      hnt _ hmem (isBinaryPhylogeneticXTree_quartetTree.isTerminalVertex_leaf i)
    have h0 := hnot 0; have h1 := hnot 1; have h2 := hnot 2; have h3 := hnot 3
    simp only [quartetLeaf_apply, Sym2.mem_iff] at h0 h1 h2 h3
    fin_cases u <;> fin_cases v <;> simp_all
  · rintro he
    rw [he]
    refine ⟨(quartetTree_def 0 1).mpr (by decide), fun w hw htw ↦ ?_⟩
    obtain ⟨i, hi⟩ :=
      (isBinaryPhylogeneticXTree_quartetTree.isTerminalVertex_iff_mem_range w).mp htw
    rw [quartetLeaf_apply] at hi
    rcases Sym2.mem_iff.mp hw with rfl | rfl <;> fin_cases i <;> cases hi

/-- Concrete `m = 1` (`|X| = 4, r = 2`) non-vacuity witness for `thm:routing-packing`: on
`quartetTree`, the constant certificate `01 | 23` is linked with `routingWidth = 0`, attaining
`minDefiningCharacters quartetTree quartetLeaf 2 = 1`. -/
theorem quartetTree_routingPacking_witness :
    let q_cert : quartetTree.internalEdgeSet → Quartet (Fin 4) := fun _ ↦
      Quartet.ofFour (0 : Fin 4) 1 2 3 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
    quartetTree.IsLinkedQuartetCertificate quartetLeaf q_cert ∧
      routingWidth isTree_quartetTree quartetLeaf q_cert = 0 ∧
      minDefiningCharacters quartetTree quartetLeaf 2 = 1 := by
  let q₀ : Quartet (Fin 4) :=
    Quartet.ofFour (0 : Fin 4) 1 2 3 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  let q_cert : quartetTree.internalEdgeSet → Quartet (Fin 4) := fun _ ↦ q₀
  have hcert : quartetTree.IsLinkedQuartetCertificate quartetLeaf q_cert := by
    rw [isLinkedQuartetCertificate_def]
    refine ⟨fun e ↦ ?_, fun {e f} hadj ↦ ?_, fun {e f} hadj ↦ ?_⟩
    · have he := (quartetTree_mem_internalEdgeSet_iff e.1).mp e.2
      rw [he]
      have h01 : quartetTree.Adj 0 1 := (quartetTree_def 0 1).mpr (by decide)
      have h02 : quartetTree.Adj 0 2 := (quartetTree_def 0 2).mpr (by decide)
      have h03 : quartetTree.Adj 0 3 := (quartetTree_def 0 3).mpr (by decide)
      have h14 : quartetTree.Adj 1 4 := (quartetTree_def 1 4).mpr (by decide)
      have h15 : quartetTree.Adj 1 5 := (quartetTree_def 1 5).mpr (by decide)
      exact isTree_quartetTree.distinguishesEdge_ofFour_of_mem_splitSide
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h01
        (isTree_quartetTree.mem_splitSide_of_adj_ne h01 h02 (by decide))
        (isTree_quartetTree.mem_splitSide_of_adj_ne h01 h03 (by decide))
        (isTree_quartetTree.mem_splitSide_of_adj_ne h01.symm h14 (by decide))
        (isTree_quartetTree.mem_splitSide_of_adj_ne h01.symm h15 (by decide))
    · exfalso
      rw [areAdjacentEdges_iff] at hadj
      have he := (quartetTree_mem_internalEdgeSet_iff e.1).mp e.2
      have hf := (quartetTree_mem_internalEdgeSet_iff f.1).mp f.2
      exact hadj.1 (he.trans hf.symm)
    · exfalso
      rw [areAdjacentEdges_iff] at hadj
      have he := (quartetTree_mem_internalEdgeSet_iff e.1).mp e.2
      have hf := (quartetTree_mem_internalEdgeSet_iff f.1).mp f.2
      exact hadj.1 (he.trans hf.symm)
  have hnot_mem : ∀ e f : quartetTree.internalEdgeSet,
      f ∉ sameSideEdges isTree_quartetTree quartetLeaf q_cert e := by
    intro e f hf
    have he := (quartetTree_mem_internalEdgeSet_iff e.1).mp e.2
    have hf' := (quartetTree_mem_internalEdgeSet_iff f.1).mp f.2
    have hfe : f = e := Subtype.ext (hf'.trans he.symm)
    subst hfe
    exact not_mem_sameSideEdges_self isTree_quartetTree quartetLeaf q_cert
      (hcert.distinguishes f) hf
  have hsupp : maxSupportCard isTree_quartetTree quartetLeaf q_cert = 0 :=
    Nat.eq_zero_of_le_zero (maxSupportCard_le_of_forall_card_le isTree_quartetTree quartetLeaf
      q_cert fun e ↦ by
        have hem : sameSideEdges isTree_quartetTree quartetLeaf q_cert e = ∅ :=
          Finset.eq_empty_iff_forall_notMem.mpr fun f ↦ hnot_mem e f
        rw [hem, Finset.card_empty])
  have hload : maxLoadCard isTree_quartetTree quartetLeaf q_cert = 0 :=
    Nat.eq_zero_of_le_zero (maxLoadCard_le_of_forall_ncard_le isTree_quartetTree quartetLeaf
      q_cert fun f ↦ by
        have hem : {e : quartetTree.internalEdgeSet |
            f ∈ sameSideEdges isTree_quartetTree quartetLeaf q_cert e} = ∅ :=
          Set.eq_empty_iff_forall_notMem.mpr fun e ↦ hnot_mem e f
        rw [hem, Set.ncard_empty])
  have hwidth : routingWidth isTree_quartetTree quartetLeaf q_cert = 0 := by
    rw [routingWidth_def, hsupp, hload]
  refine ⟨hcert, hwidth, ?_⟩
  have hmin := minDefiningCharacters_eq_of_routingWidth_le isBinaryPhylogeneticXTree_quartetTree
    (r := 2) (by decide) (by decide) hcert (by rw [hwidth]; decide)
  simp [hmin]

end RoutingPacking

end Papers.arxiv_2606_06905
