module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hitesh Kumar, Bojan Mohar, Shivaramakrishna
   Pragada, "An improved bound for the strong clique index of graphs", arXiv:2607.02698,
   https://arxiv.org/abs/2607.02698. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BlockDesign.GolaySteiner
public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import PaperLib.Combinatorics.SimpleGraph.StrongClique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Small Counterexamples to the Cubic Edge Degree-Diameter Conjecture

This module formalizes the finite counterexamples to the cubic edge degree-diameter conjecture
`h_3(Δ) ≤ Δ^3 - Δ^2 + Δ + 2` (`SimpleGraph.EdgeDegDiamPowerThreeConjecture`):
1. The **Odd graph** `O_4 = KG(7, 3)` (`oddGraphFour`), a `4`-regular graph on `35` vertices with
   `70` edges whose line graph satisfies `ediam(L(O_4)) ≤ 3` (equivalently `L(O_4)^3 = ⊤`),
   yielding `h_3(4) ≥ 71 > 54 = 4^3 - 4^2 + 4 + 2`.
2. The **Large Witt graph** (`largeWittGraph`) on the `759` octads of a Steiner system
   `S(5, 8, 24)` and the **Truncated Witt graph** `W` (`truncatedWittGraphOfDesign` and
   `truncatedWittGraph` on `BlockDesign.golayOctads`), a `15`-regular graph on `506` vertices with
   `3795` edges whose line graph satisfies `ediam(L(W)) ≤ 3` (equivalently `L(W)^3 = ⊤`) via the
   octad intersection and sextet properties of `S(5, 8, 24)`, yielding
   `h_3(15) ≥ 3796 > 3167 = 15^3 - 15^2 + 15 + 2`.

All proofs rely solely on standard Lean axioms.

## Main Definitions

* `Papers.«arxiv-2607.02698».oddGraphFour`: the Odd graph `O_4 = KG(7, 3)`.
* `Papers.«arxiv-2607.02698».largeWittGraph`: the Large Witt graph on the blocks of a set system
  `B : Finset (Finset V)`, with adjacency given by disjointness of distinct blocks.
* `Papers.«arxiv-2607.02698».truncatedWittGraphOfDesign`: the Truncated Witt graph on the blocks
  of `B` avoiding a fixed point `p : V`.
* `Papers.«arxiv-2607.02698».truncatedWittGraph`: the canonical Truncated Witt graph built from
  the Golay octads `BlockDesign.golayOctads` avoiding `0 : Fin 24`.

## Main Results

* `Papers.«arxiv-2607.02698».ediam_lineGraph_oddGraphFour_le_three` and
  `Papers.«arxiv-2607.02698».lineGraph_oddGraphFour_graphPower_three_eq_top`: the line graph of
  `O_4` has extended diameter at most `3`, i.e., `L(O_4)^3` is complete.
* `Papers.«arxiv-2607.02698».seventy_one_le_edgeDegDiamNum_three_four` and
  `Papers.«arxiv-2607.02698».not_edgeDegDiamPowerThreeConjecture_of_oddGraphFour`:
  `71 ≤ h_3(4)` and disproof of `SimpleGraph.EdgeDegDiamPowerThreeConjecture` at `Δ = 4`.
* `Papers.«arxiv-2607.02698».truncatedWittGraphOfDesignIsoInduce`: canonical graph isomorphism
  identifying `truncatedWittGraphOfDesign B p` with the induced subgraph of `largeWittGraph B` on
  blocks not containing `p`.
* `Papers.«arxiv-2607.02698».ediam_lineGraph_truncatedWittGraph_le_three` and
  `Papers.«arxiv-2607.02698».lineGraph_truncatedWittGraph_graphPower_three_eq_top`: the line graph
  of the Truncated Witt graph `W` has extended diameter at most `3`, i.e., `L(W)^3` is complete.
* `Papers.«arxiv-2607.02698».threeThousandSevenNinetySix_le_edgeDegDiamNum_three_fifteen` and
  `Papers.«arxiv-2607.02698».not_edgeDegDiamPowerThreeConjecture`:
  `3796 ≤ h_3(15)` and disproof of `SimpleGraph.EdgeDegDiamPowerThreeConjecture` at `Δ = 15`.

## Source correspondence

Corresponds to `arXiv:2607.02698v1` (`line_graph.tex`):
* `\label{section:counterexample_power_3}` (`line_graph.tex`, lines 388–475): `oddGraphFour`,
  `largeWittGraph`, `truncatedWittGraphOfDesign`, `truncatedWittGraph`.
* `\label{lemma:diam_3_O_4}` (`line_graph.tex`, lines 392–418):
  `ediam_lineGraph_oddGraphFour_le_three`, `lineGraph_oddGraphFour_graphPower_three_eq_top`,
  `seventy_one_le_edgeDegDiamNum_three_four`,
  `not_edgeDegDiamPowerThreeConjecture_of_oddGraphFour`.
* `\label{lemma:diam_W}` (`line_graph.tex`, lines 426–474):
  `ediam_lineGraph_truncatedWittGraph_le_three`,
  `lineGraph_truncatedWittGraph_graphPower_three_eq_top`,
  `threeThousandSevenNinetySix_le_edgeDegDiamNum_three_fifteen`,
  `not_edgeDegDiamPowerThreeConjecture`.
-/

public section

namespace Papers.arxiv_2607_02698

open scoped Finset

/-! ### Shared Line-Graph Distance and Regular Graph Counting Helpers -/

private lemma lineGraph_edist_le_one_of_mem_both {V : Type*} {G : SimpleGraph V}
    {e₁ e₂ : G.edgeSet} {x : V} (hx₁ : x ∈ (e₁ : Sym2 V)) (hx₂ : x ∈ (e₂ : Sym2 V)) :
    G.lineGraph.edist e₁ e₂ ≤ 1 := by
  by_cases hne : e₁ = e₂
  · subst hne
    simp
  · exact SimpleGraph.edist_le_one_iff_adj_or_eq.mpr
      (Or.inl (SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨hne, x, hx₁, hx₂⟩))

private lemma lineGraph_edist_le_three_of_common_neighbor {V : Type*} {G : SimpleGraph V}
    {e₁ e₂ : G.edgeSet} {u v z : V} (hu : u ∈ (e₁ : Sym2 V)) (hv : v ∈ (e₂ : Sym2 V))
    (huz : G.Adj u z) (hzv : G.Adj z v) :
    G.lineGraph.edist e₁ e₂ ≤ 3 := by
  let g₁ : G.edgeSet := ⟨s(u, z), G.mem_edgeSet.mpr huz⟩
  let g₂ : G.edgeSet := ⟨s(z, v), G.mem_edgeSet.mpr hzv⟩
  have hd₁ : G.lineGraph.edist e₁ g₁ ≤ 1 :=
    lineGraph_edist_le_one_of_mem_both hu (Sym2.mem_mk_left u z)
  have hd₂ : G.lineGraph.edist g₁ g₂ ≤ 1 :=
    lineGraph_edist_le_one_of_mem_both (Sym2.mem_mk_right u z) (Sym2.mem_mk_left z v)
  have hd₃ : G.lineGraph.edist g₂ e₂ ≤ 1 :=
    lineGraph_edist_le_one_of_mem_both (Sym2.mem_mk_right z v) hv
  calc
    G.lineGraph.edist e₁ e₂
      ≤ G.lineGraph.edist e₁ g₂ + G.lineGraph.edist g₂ e₂ := SimpleGraph.edist_triangle
    _ ≤ (G.lineGraph.edist e₁ g₁ + G.lineGraph.edist g₁ g₂) + G.lineGraph.edist g₂ e₂ :=
        add_le_add SimpleGraph.edist_triangle le_rfl
    _ ≤ (1 + 1) + 1 := add_le_add (add_le_add hd₁ hd₂) hd₃
    _ = 3 := rfl

private lemma maxDegree_eq_of_isRegularOfDegree {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    G.maxDegree = d := by
  refine le_antisymm ?_ ?_
  · exact G.maxDegree_le_of_forall_degree_le d fun v ↦ (hreg v).le
  · obtain ⟨v⟩ := ‹Nonempty V›
    exact (hreg v).symm.trans_le (G.degree_le_maxDegree v)

private lemma two_mul_card_edgeFinset_of_isRegularOfDegree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    2 * G.edgeFinset.card = Fintype.card V * d := by
  rw [← G.sum_degrees_eq_twice_card_edges]
  simp_rw [hreg.degree_eq]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

private lemma ncard_edgeSet_eq_card_edgeFinset {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.edgeSet.ncard = G.edgeFinset.card := by
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset]

private lemma union_inter_union_eq_four_inter {V : Type*} [DecidableEq V]
    (A B C D : Finset V) :
    (A ∪ B) ∩ (C ∪ D) = ((A ∩ C) ∪ (A ∩ D)) ∪ ((B ∩ C) ∪ (B ∩ D)) := by
  ext x
  simp only [Finset.mem_inter, Finset.mem_union]
  tauto

private lemma card_union_inter_union_le_sum_four {V : Type*} [DecidableEq V]
    (A B C D : Finset V) :
    #((A ∪ B) ∩ (C ∪ D)) ≤ #(A ∩ C) + #(A ∩ D) + #(B ∩ C) + #(B ∩ D) := by
  rw [union_inter_union_eq_four_inter]
  calc
    #(((A ∩ C) ∪ (A ∩ D)) ∪ ((B ∩ C) ∪ (B ∩ D)))
      ≤ #((A ∩ C) ∪ (A ∩ D)) + #((B ∩ C) ∪ (B ∩ D)) := Finset.card_union_le _ _
    _ ≤ (#(A ∩ C) + #(A ∩ D)) + (#(B ∩ C) + #(B ∩ D)) :=
        add_le_add (Finset.card_union_le _ _) (Finset.card_union_le _ _)
    _ = #(A ∩ C) + #(A ∩ D) + #(B ∩ C) + #(B ∩ D) := by omega

/-! ### The Odd Graph `O_4 = KG(7, 3)` and Counterexample at `Δ = 4` -/

/-- The Odd graph `O_4 = KG(7, 3)`, whose vertices are the `3`-element subsets of `Fin 7` and
whose edges join disjoint `3`-subsets. -/
abbrev oddGraphFour : SimpleGraph {s : Finset (Fin 7) // s.card = 3} :=
  SimpleGraph.kneserGraph (Fin 7) 3

/-- The Odd graph `O_4 = KG(7, 3)` has `35` vertices. -/
theorem card_verts_oddGraphFour :
    Fintype.card {s : Finset (Fin 7) // s.card = 3} = 35 := by
  rw [SimpleGraph.card_finset_card_eq, Fintype.card_fin]
  decide

/-- The Odd graph `O_4 = KG(7, 3)` is `4`-regular: for any `3`-subset `s` of `Fin 7`, its
neighbors are the `3`-subsets of `Fin 7 \ s`, of which there are `4.choose 3 = 4`. -/
theorem isRegularOfDegree_oddGraphFour : oddGraphFour.IsRegularOfDegree 4 := by
  intro s
  rw [← oddGraphFour.card_neighborFinset_eq_degree]
  let complSet : Finset (Fin 7) := Finset.univ \ s.1
  have hcompl_card : #complSet = 4 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ s.1), Finset.card_univ, Fintype.card_fin,
      s.2]
  let emb : {t : Finset (Fin 7) // t ∈ complSet.powersetCard 3} ↪
      {t : Finset (Fin 7) // t.card = 3} :=
    ⟨fun t ↦ ⟨t.1, (Finset.mem_powersetCard.mp t.2).2⟩,
      fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  have hneigh : oddGraphFour.neighborFinset s = (complSet.powersetCard 3).attach.map emb := by
    ext t
    simp only [SimpleGraph.mem_neighborFinset, oddGraphFour,
      SimpleGraph.kneserGraph_adj_iff_disjoint (by decide : 1 ≤ 3), Finset.mem_map,
      Finset.mem_attach, true_and, emb]
    constructor
    · intro hdisj
      have hsub : t.1 ⊆ complSet := by
        intro x hx
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_right.mp hdisj hx⟩
      exact ⟨⟨t.1, Finset.mem_powersetCard.mpr ⟨hsub, t.2⟩⟩, Subtype.ext rfl⟩
    · rintro ⟨⟨u, hu⟩, hEq⟩
      have hut : u = t.1 := congrArg Subtype.val hEq
      have hsub : t.1 ⊆ complSet := hut ▸ (Finset.mem_powersetCard.mp hu).1
      exact Finset.disjoint_right.mpr fun x hxu hxs ↦ (Finset.mem_sdiff.mp (hsub hxu)).2 hxs
  rw [hneigh, Finset.card_map, Finset.card_attach, Finset.card_powersetCard, hcompl_card]
  decide

/-- The maximum degree of `O_4` is `4`. -/
theorem maxDegree_oddGraphFour : oddGraphFour.maxDegree = 4 := by
  have hne : Nonempty {s : Finset (Fin 7) // s.card = 3} := by
    rw [← Fintype.card_pos_iff, card_verts_oddGraphFour]
    decide
  exact maxDegree_eq_of_isRegularOfDegree isRegularOfDegree_oddGraphFour

/-- The Odd graph `O_4` has `70` edges (`2 * |E(O_4)| = 35 * 4 = 140`). -/
theorem card_edgeFinset_oddGraphFour : oddGraphFour.edgeFinset.card = 70 := by
  have h := two_mul_card_edgeFinset_of_isRegularOfDegree isRegularOfDegree_oddGraphFour
  rw [card_verts_oddGraphFour] at h
  omega

/-- Set-cardinality form of the edge count `|E(O_4)| = 70`. -/
theorem ncard_edgeSet_oddGraphFour : oddGraphFour.edgeSet.ncard = 70 := by
  rw [ncard_edgeSet_eq_card_edgeFinset, card_edgeFinset_oddGraphFour]

private lemma oddGraphFour_edist_le_three_of_two_le_inter
    {e₁ e₂ : oddGraphFour.edgeSet}
    {U V : {s : Finset (Fin 7) // s.card = 3}}
    (hU : U ∈ (e₁ : Sym2 {s : Finset (Fin 7) // s.card = 3}))
    (hV : V ∈ (e₂ : Sym2 {s : Finset (Fin 7) // s.card = 3}))
    (hinter : 2 ≤ #(U.1 ∩ V.1)) :
    oddGraphFour.lineGraph.edist e₁ e₂ ≤ 3 := by
  have hle3 : #(U.1 ∩ V.1) ≤ 3 :=
    (Finset.card_le_card Finset.inter_subset_left).trans_eq U.2
  have hcases : #(U.1 ∩ V.1) = 3 ∨ #(U.1 ∩ V.1) = 2 := by omega
  rcases hcases with h3 | h2
  · have hUV_val : U.1 = V.1 := by
      have hIU : U.1 ∩ V.1 = U.1 :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [U.2, h3])
      have hIV : U.1 ∩ V.1 = V.1 :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [V.2, h3])
      exact hIU.symm.trans hIV
    have hUV : U = V := Subtype.ext hUV_val
    subst hUV
    exact (lineGraph_edist_le_one_of_mem_both hU hV).trans (by decide)
  · have hunion_card : #(U.1 ∪ V.1) = 4 := by
      have h := Finset.card_union_add_card_inter U.1 V.1
      rw [U.2, V.2, h2] at h
      omega
    let Wset : Finset (Fin 7) := Finset.univ \ (U.1 ∪ V.1)
    have hW_card : #Wset = 3 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin, hunion_card]
    let W : {s : Finset (Fin 7) // s.card = 3} := ⟨Wset, hW_card⟩
    have hUW : oddGraphFour.Adj U W := by
      rw [oddGraphFour, SimpleGraph.kneserGraph_adj_iff_disjoint (by decide : 1 ≤ 3)]
      exact Finset.disjoint_right.mpr fun x hxW hxU ↦
        (Finset.mem_sdiff.mp hxW).2 (Finset.mem_union_left _ hxU)
    have hWV : oddGraphFour.Adj W V := by
      rw [oddGraphFour, SimpleGraph.kneserGraph_adj_iff_disjoint (by decide : 1 ≤ 3)]
      exact Finset.disjoint_left.mpr fun x hxW hxV ↦
        (Finset.mem_sdiff.mp hxW).2 (Finset.mem_union_right _ hxV)
    exact lineGraph_edist_le_three_of_common_neighbor hU hV hUW hWV

/-- The line graph of the Odd graph `O_4 = KG(7, 3)` has extended diameter at most `3`. -/
theorem ediam_lineGraph_oddGraphFour_le_three : oddGraphFour.lineGraph.ediam ≤ 3 := by
  rw [SimpleGraph.ediam_le_iff]
  intro e₁ e₂
  rcases e₁ with ⟨s₁, hs₁⟩
  rcases e₂ with ⟨s₂, hs₂⟩
  induction s₁ using Sym2.ind with
  | _ A B =>
    induction s₂ using Sym2.ind with
    | _ C D =>
      have hAB_adj : oddGraphFour.Adj A B := oddGraphFour.mem_edgeSet.mp hs₁
      have hCD_adj : oddGraphFour.Adj C D := oddGraphFour.mem_edgeSet.mp hs₂
      have hAB_card : #(A.1 ∪ B.1) = 6 := by
        rw [Finset.card_union_of_disjoint hAB_adj.2, A.2, B.2]
      have hCD_card : #(C.1 ∪ D.1) = 6 := by
        rw [Finset.card_union_of_disjoint hCD_adj.2, C.2, D.2]
      have hall_le : #((A.1 ∪ B.1) ∪ (C.1 ∪ D.1)) ≤ 7 := by
        simpa [Fintype.card_fin] using Finset.card_le_univ ((A.1 ∪ B.1) ∪ (C.1 ∪ D.1))
      have hinter_ge : 5 ≤ #((A.1 ∪ B.1) ∩ (C.1 ∪ D.1)) := by
        have h := Finset.card_union_add_card_inter (A.1 ∪ B.1) (C.1 ∪ D.1)
        rw [hAB_card, hCD_card] at h
        omega
      have hsum_ge : 5 ≤ #(A.1 ∩ C.1) + #(A.1 ∩ D.1) + #(B.1 ∩ C.1) + #(B.1 ∩ D.1) :=
        hinter_ge.trans (card_union_inter_union_le_sum_four A.1 B.1 C.1 D.1)
      have hex : 2 ≤ #(A.1 ∩ C.1) ∨ 2 ≤ #(A.1 ∩ D.1) ∨
          2 ≤ #(B.1 ∩ C.1) ∨ 2 ≤ #(B.1 ∩ D.1) := by omega
      rcases hex with hAC | hAD | hBC | hBD
      · exact oddGraphFour_edist_le_three_of_two_le_inter
          (Sym2.mem_mk_left A B) (Sym2.mem_mk_left C D) hAC
      · exact oddGraphFour_edist_le_three_of_two_le_inter
          (Sym2.mem_mk_left A B) (Sym2.mem_mk_right C D) hAD
      · exact oddGraphFour_edist_le_three_of_two_le_inter
          (Sym2.mem_mk_right A B) (Sym2.mem_mk_left C D) hBC
      · exact oddGraphFour_edist_le_three_of_two_le_inter
          (Sym2.mem_mk_right A B) (Sym2.mem_mk_right C D) hBD

/-- Equivalently, the third distance power `L(O_4)^3` of the line graph of `O_4` is complete. -/
theorem lineGraph_oddGraphFour_graphPower_three_eq_top :
    oddGraphFour.lineGraph.graphPower 3 = ⊤ :=
  (SimpleGraph.lineGraph_graphPower_eq_top_iff_ediam_le (by decide : 1 ≤ 3)).mpr
    ediam_lineGraph_oddGraphFour_le_three

/-- Lower bound `71 ≤ h_3(4)` witnessed by the Odd graph `O_4`. -/
theorem seventy_one_le_edgeDegDiamNum_three_four :
    71 ≤ SimpleGraph.edgeDegDiamNum 3 4 := by
  have h := SimpleGraph.ncard_edgeSet_add_one_le_edgeDegDiamNum_of_ediam_le oddGraphFour
    (by decide : 1 ≤ 3) maxDegree_oddGraphFour.le ediam_lineGraph_oddGraphFour_le_three
  rwa [ncard_edgeSet_oddGraphFour] at h

/-- Strict violation `4^3 - 4^2 + 4 + 2 = 54 < 71 ≤ h_3(4)` of the conjectured cubic bound at
`Δ = 4`. -/
theorem edgeDegDiamNum_three_four_gt_conjecture_bound :
    4 ^ 3 - 4 ^ 2 + 4 + 2 < SimpleGraph.edgeDegDiamNum 3 4 :=
  lt_of_lt_of_le (by decide : 4 ^ 3 - 4 ^ 2 + 4 + 2 < 71)
    seventy_one_le_edgeDegDiamNum_three_four

/-- Disproof of `SimpleGraph.EdgeDegDiamPowerThreeConjecture` via `O_4` at `Δ = 4`. -/
theorem not_edgeDegDiamPowerThreeConjecture_of_oddGraphFour :
    ¬ SimpleGraph.EdgeDegDiamPowerThreeConjecture := by
  rw [SimpleGraph.edgeDegDiamPowerThreeConjecture_iff]
  intro hconj
  exact not_le_of_gt edgeDegDiamNum_three_four_gt_conjecture_bound (hconj 4 (by decide))

/-! ### The Large Witt Graph, Truncated Witt Graph `W`, and Counterexample at `Δ = 15` -/

/-- The **Large Witt graph** associated with a family of blocks `B : Finset (Finset V)`: vertices
are blocks `O ∈ B`, and two distinct blocks are adjacent if and only if they are disjoint. -/
def largeWittGraph {V : Type*} (B : Finset (Finset V)) :
    SimpleGraph {O : Finset V // O ∈ B} where
  Adj O₁ O₂ := Disjoint O₁.1 O₂.1 ∧ O₁ ≠ O₂
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.2 rfl⟩

/-- Definitional unfolding of `largeWittGraph` adjacency. -/
theorem largeWittGraph_def {V : Type*} (B : Finset (Finset V)) :
    (largeWittGraph B).Adj = fun O₁ O₂ ↦ Disjoint O₁.1 O₂.1 ∧ O₁ ≠ O₂ := by
  unfold largeWittGraph
  rfl

/-- Simp characterization of adjacency in `largeWittGraph B`. -/
@[simp]
theorem largeWittGraph_adj {V : Type*} {B : Finset (Finset V)}
    (O₁ O₂ : {O : Finset V // O ∈ B}) :
    (largeWittGraph B).Adj O₁ O₂ ↔ Disjoint O₁.1 O₂.1 ∧ O₁ ≠ O₂ := by
  unfold largeWittGraph
  rfl

/-- Decidable adjacency on `largeWittGraph B` when `V` has decidable equality. -/
scoped instance instDecidableRelLargeWittGraphAdj {V : Type*} [DecidableEq V]
    (B : Finset (Finset V)) : DecidableRel (largeWittGraph B).Adj :=
  fun O₁ O₂ ↦ decidable_of_iff (Disjoint O₁.1 O₂.1 ∧ O₁ ≠ O₂) (largeWittGraph_adj O₁ O₂).symm

/-- When every block in `B` is nonempty, disjointness alone characterizes adjacency in
`largeWittGraph B` (since a nonempty finset cannot be disjoint from itself). -/
theorem largeWittGraph_adj_iff_disjoint {V : Type*} {B : Finset (Finset V)}
    (hne : ∀ O ∈ B, O.Nonempty) (O₁ O₂ : {O : Finset V // O ∈ B}) :
    (largeWittGraph B).Adj O₁ O₂ ↔ Disjoint O₁.1 O₂.1 := by
  rw [largeWittGraph_adj]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun hEq ↦ ?_⟩⟩
  subst hEq
  have hemp : O₁.1 = ∅ := Disjoint.eq_bot_of_self h
  obtain ⟨x, hx⟩ := hne O₁.1 O₁.2
  rw [hemp] at hx
  exact Finset.notMem_empty x hx

/-- For any Steiner system `S(5, 8, 24)`, `largeWittGraph B` has `759` vertices. -/
private lemma card_verts_largeWittGraph_of_isTDesign {V : Type*} [Fintype V]
    {B : Finset (Finset V)} (hB : B.IsTDesign 5 24 8 1) :
    Fintype.card {O : Finset V // O ∈ B} = 759 := by
  rw [Fintype.card_coe, BlockDesign.s5824_card_blocks hB]

/-- For the Golay octad design `BlockDesign.golayOctads`, `largeWittGraph` has `759` vertices. -/
theorem card_verts_largeWittGraph_golayOctads :
    Fintype.card {O : Finset (Fin 24) // O ∈ BlockDesign.golayOctads} = 759 :=
  card_verts_largeWittGraph_of_isTDesign BlockDesign.isTDesign_golayOctads

/-- For any Steiner system `S(5, 8, 24)`, `largeWittGraph B` is `30`-regular. -/
theorem isRegularOfDegree_largeWittGraph_of_isTDesign {V : Type*} [Fintype V] [DecidableEq V]
    {B : Finset (Finset V)} (hB : B.IsTDesign 5 24 8 1) :
    (largeWittGraph B).IsRegularOfDegree 30 := by
  have hne : ∀ O ∈ B, O.Nonempty := fun O hO ↦
    Finset.card_pos.mp (by rw [hB.card_block hO]; decide)
  intro O
  rw [← (largeWittGraph B).card_neighborFinset_eq_degree]
  let emb : {O' : Finset V // O' ∈ B.filter (Disjoint O.1 ·)} ↪ {O' : Finset V // O' ∈ B} :=
    ⟨fun O' ↦ ⟨O'.1, (Finset.mem_filter.mp O'.2).1⟩,
      fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  have hneigh : (largeWittGraph B).neighborFinset O =
      (B.filter (Disjoint O.1 ·)).attach.map emb := by
    ext O'
    simp only [SimpleGraph.mem_neighborFinset, largeWittGraph_adj_iff_disjoint hne,
      Finset.mem_map, Finset.mem_attach, true_and, emb]
    constructor
    · intro hdisj
      exact ⟨⟨O'.1, Finset.mem_filter.mpr ⟨O'.2, hdisj⟩⟩, Subtype.ext rfl⟩
    · rintro ⟨⟨U, hU⟩, hEq⟩
      have hUO' : U = O'.1 := congrArg Subtype.val hEq
      exact hUO' ▸ (Finset.mem_filter.mp hU).2
  rw [hneigh, Finset.card_map, Finset.card_attach,
    BlockDesign.s5824_card_filter_disjoint hB O.2]

/-- The Large Witt graph on `BlockDesign.golayOctads` is `30`-regular. -/
theorem isRegularOfDegree_largeWittGraph_golayOctads :
    (largeWittGraph BlockDesign.golayOctads).IsRegularOfDegree 30 :=
  isRegularOfDegree_largeWittGraph_of_isTDesign BlockDesign.isTDesign_golayOctads

/-- The **Truncated Witt graph** associated with a block design `B : Finset (Finset V)` and a
fixed point `p : V`: vertices are blocks `O ∈ B` with `p ∉ O`, and distinct blocks are adjacent
iff they are disjoint. -/
def truncatedWittGraphOfDesign {V : Type*} (B : Finset (Finset V)) (p : V) :
    SimpleGraph {O : Finset V // O ∈ B ∧ p ∉ O} where
  Adj O₁ O₂ := Disjoint O₁.1 O₂.1 ∧ O₁ ≠ O₂
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.2 rfl⟩

/-- Definitional unfolding of `truncatedWittGraphOfDesign` adjacency. -/
theorem truncatedWittGraphOfDesign_def {V : Type*} (B : Finset (Finset V)) (p : V) :
    (truncatedWittGraphOfDesign B p).Adj = fun O₁ O₂ ↦ Disjoint O₁.1 O₂.1 ∧ O₁ ≠ O₂ := by
  unfold truncatedWittGraphOfDesign
  rfl

/-- Simp characterization of adjacency in `truncatedWittGraphOfDesign B p`. -/
@[simp]
theorem truncatedWittGraphOfDesign_adj {V : Type*} {B : Finset (Finset V)} {p : V}
    (O₁ O₂ : {O : Finset V // O ∈ B ∧ p ∉ O}) :
    (truncatedWittGraphOfDesign B p).Adj O₁ O₂ ↔ Disjoint O₁.1 O₂.1 ∧ O₁ ≠ O₂ := by
  unfold truncatedWittGraphOfDesign
  rfl

/-- Decidable adjacency on `truncatedWittGraphOfDesign B p` when `V` has decidable equality. -/
scoped instance instDecidableRelTruncatedWittGraphOfDesignAdj {V : Type*} [DecidableEq V]
    (B : Finset (Finset V)) (p : V) : DecidableRel (truncatedWittGraphOfDesign B p).Adj :=
  fun O₁ O₂ ↦
    decidable_of_iff (Disjoint O₁.1 O₂.1 ∧ O₁ ≠ O₂) (truncatedWittGraphOfDesign_adj O₁ O₂).symm

/-- Canonical graph isomorphism between `truncatedWittGraphOfDesign B p` and the subgraph of
`largeWittGraph B` induced by the octads not containing `p`. -/
def truncatedWittGraphOfDesignIsoInduce {V : Type*} (B : Finset (Finset V)) (p : V) :
    truncatedWittGraphOfDesign B p ≃g
      (largeWittGraph B).induce {O : {O : Finset V // O ∈ B} | p ∉ O.1} where
  toFun O := ⟨⟨O.1, O.2.1⟩, O.2.2⟩
  invFun O := ⟨O.1.1, ⟨O.1.2, O.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' {O₁ O₂} := by
    change (largeWittGraph B).Adj ⟨O₁.1, O₁.2.1⟩ ⟨O₂.1, O₂.2.1⟩ ↔
      (truncatedWittGraphOfDesign B p).Adj O₁ O₂
    rw [largeWittGraph_adj, truncatedWittGraphOfDesign_adj]
    simp [Subtype.ext_iff]

/-- Simp evaluation of `truncatedWittGraphOfDesignIsoInduce` on underlying finsets. -/
@[simp]
theorem truncatedWittGraphOfDesignIsoInduce_apply_val {V : Type*} (B : Finset (Finset V))
    (p : V) (O : {O : Finset V // O ∈ B ∧ p ∉ O}) :
    ((truncatedWittGraphOfDesignIsoInduce B p O).1 : Finset V) = O.1 := by
  unfold truncatedWittGraphOfDesignIsoInduce
  rfl

/-- When every block in `B` is nonempty, adjacency in `truncatedWittGraphOfDesign B p` is
equivalent to disjointness of the underlying blocks. -/
theorem truncatedWittGraphOfDesign_adj_iff_disjoint {V : Type*} {B : Finset (Finset V)} {p : V}
    (hne : ∀ O ∈ B, O.Nonempty) (O₁ O₂ : {O : Finset V // O ∈ B ∧ p ∉ O}) :
    (truncatedWittGraphOfDesign B p).Adj O₁ O₂ ↔ Disjoint O₁.1 O₂.1 := by
  rw [truncatedWittGraphOfDesign_adj]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun hEq ↦ ?_⟩⟩
  subst hEq
  have hemp : O₁.1 = ∅ := Disjoint.eq_bot_of_self h
  obtain ⟨x, hx⟩ := hne O₁.1 O₁.2.1
  rw [hemp] at hx
  exact Finset.notMem_empty x hx

/-- The canonical **Truncated Witt graph** `W` built from the Golay Steiner system
`BlockDesign.golayOctads` on `Fin 24` by deleting all octads containing `0 : Fin 24`. -/
def truncatedWittGraph :
    SimpleGraph {O : Finset (Fin 24) // O ∈ BlockDesign.golayOctads ∧ (0 : Fin 24) ∉ O} :=
  truncatedWittGraphOfDesign BlockDesign.golayOctads 0

/-- Definitional unfolding of `truncatedWittGraph`. -/
theorem truncatedWittGraph_def :
    truncatedWittGraph = truncatedWittGraphOfDesign BlockDesign.golayOctads 0 := by
  unfold truncatedWittGraph
  rfl

/-- Simp characterization of adjacency in `truncatedWittGraph`. -/
@[simp]
theorem truncatedWittGraph_adj
    (O₁ O₂ : {O : Finset (Fin 24) // O ∈ BlockDesign.golayOctads ∧ (0 : Fin 24) ∉ O}) :
    truncatedWittGraph.Adj O₁ O₂ ↔ Disjoint O₁.1 O₂.1 ∧ O₁ ≠ O₂ := by
  rw [truncatedWittGraph_def, truncatedWittGraphOfDesign_adj]

/-- Decidable adjacency on `truncatedWittGraph`. -/
scoped instance instDecidableRelTruncatedWittGraphAdj : DecidableRel truncatedWittGraph.Adj :=
  fun O₁ O₂ ↦ decidable_of_iff (Disjoint O₁.1 O₂.1 ∧ O₁ ≠ O₂) (truncatedWittGraph_adj O₁ O₂).symm

/-- For any Steiner system `S(5, 8, 24)` and point `p : V`, `truncatedWittGraphOfDesign B p`
has `506` vertices. -/
theorem card_verts_truncatedWittGraphOfDesign {V : Type*} [Fintype V] [DecidableEq V]
    {B : Finset (Finset V)} (hB : B.IsTDesign 5 24 8 1) (p : V) :
    Fintype.card {O : Finset V // O ∈ B ∧ p ∉ O} = 506 := by
  let e : {O : Finset V // O ∈ B ∧ p ∉ O} ≃ {O : Finset V // O ∈ B.filter (p ∉ ·)} :=
    { toFun := fun O ↦ ⟨O.1, Finset.mem_filter.mpr O.2⟩
      invFun := fun O ↦ ⟨O.1, Finset.mem_filter.mp O.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_coe, BlockDesign.s5824_card_filter_notMem hB p]

/-- The Truncated Witt graph `W` has `506` vertices. -/
theorem card_verts_truncatedWittGraph :
    Fintype.card {O : Finset (Fin 24) // O ∈ BlockDesign.golayOctads ∧ (0 : Fin 24) ∉ O} = 506 :=
  card_verts_truncatedWittGraphOfDesign BlockDesign.isTDesign_golayOctads 0

/-- For any Steiner system `S(5, 8, 24)` and point `p : V`, `truncatedWittGraphOfDesign B p` is
`15`-regular. -/
theorem isRegularOfDegree_truncatedWittGraphOfDesign {V : Type*} [Fintype V] [DecidableEq V]
    {B : Finset (Finset V)} (hB : B.IsTDesign 5 24 8 1) (p : V) :
    (truncatedWittGraphOfDesign B p).IsRegularOfDegree 15 := by
  have hne : ∀ O ∈ B, O.Nonempty := fun O hO ↦
    Finset.card_pos.mp (by rw [hB.card_block hO]; decide)
  intro O
  rw [← (truncatedWittGraphOfDesign B p).card_neighborFinset_eq_degree]
  let filt : Finset (Finset V) := (B.filter (p ∉ ·)).filter (Disjoint O.1 ·)
  let emb : {O' : Finset V // O' ∈ filt} ↪ {O' : Finset V // O' ∈ B ∧ p ∉ O'} :=
    ⟨fun O' ↦ ⟨O'.1, Finset.mem_filter.mp (Finset.mem_filter.mp O'.2).1⟩,
      fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  have hneigh : (truncatedWittGraphOfDesign B p).neighborFinset O = filt.attach.map emb := by
    ext O'
    simp only [SimpleGraph.mem_neighborFinset, truncatedWittGraphOfDesign_adj_iff_disjoint hne,
      Finset.mem_map, Finset.mem_attach, true_and, emb]
    constructor
    · intro hdisj
      exact ⟨⟨O'.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr O'.2, hdisj⟩⟩, Subtype.ext rfl⟩
    · rintro ⟨⟨U, hU⟩, hEq⟩
      have hUO' : U = O'.1 := congrArg Subtype.val hEq
      exact hUO' ▸ (Finset.mem_filter.mp hU).2
  rw [hneigh, Finset.card_map, Finset.card_attach]
  exact BlockDesign.s5824_card_filter_notMem_disjoint hB O.2.1 O.2.2

/-- The Truncated Witt graph `W` is `15`-regular. -/
theorem isRegularOfDegree_truncatedWittGraph : truncatedWittGraph.IsRegularOfDegree 15 := by
  intro O
  have h := isRegularOfDegree_truncatedWittGraphOfDesign BlockDesign.isTDesign_golayOctads 0 O
  rw [← SimpleGraph.ncard_neighborSet] at h ⊢
  simpa [truncatedWittGraph_def] using h

/-- For any Steiner system `S(5, 8, 24)` and point `p : V`, `truncatedWittGraphOfDesign B p` has
maximum degree `15`. -/
theorem maxDegree_truncatedWittGraphOfDesign {V : Type*} [Fintype V] [DecidableEq V]
    {B : Finset (Finset V)} (hB : B.IsTDesign 5 24 8 1) (p : V) :
    (truncatedWittGraphOfDesign B p).maxDegree = 15 := by
  have hne : Nonempty {O : Finset V // O ∈ B ∧ p ∉ O} := by
    rw [← Fintype.card_pos_iff, card_verts_truncatedWittGraphOfDesign hB p]
    decide
  exact maxDegree_eq_of_isRegularOfDegree (isRegularOfDegree_truncatedWittGraphOfDesign hB p)

/-- The maximum degree of `truncatedWittGraph` is `15`. -/
theorem maxDegree_truncatedWittGraph : truncatedWittGraph.maxDegree = 15 := by
  have hne : Nonempty
      {O : Finset (Fin 24) // O ∈ BlockDesign.golayOctads ∧ (0 : Fin 24) ∉ O} := by
    rw [← Fintype.card_pos_iff, card_verts_truncatedWittGraph]
    decide
  exact maxDegree_eq_of_isRegularOfDegree isRegularOfDegree_truncatedWittGraph

/-- For any Steiner system `S(5, 8, 24)` and point `p : V`, `truncatedWittGraphOfDesign B p` has
`3795` edges (`2 * |E(W)| = 506 * 15 = 7590`). -/
theorem card_edgeFinset_truncatedWittGraphOfDesign {V : Type*} [Fintype V] [DecidableEq V]
    {B : Finset (Finset V)} (hB : B.IsTDesign 5 24 8 1) (p : V) :
    (truncatedWittGraphOfDesign B p).edgeFinset.card = 3795 := by
  have h := two_mul_card_edgeFinset_of_isRegularOfDegree
    (isRegularOfDegree_truncatedWittGraphOfDesign hB p)
  rw [card_verts_truncatedWittGraphOfDesign hB p] at h
  omega

/-- The Truncated Witt graph `W` has `3795` edges. -/
theorem card_edgeFinset_truncatedWittGraph : truncatedWittGraph.edgeFinset.card = 3795 := by
  have h := two_mul_card_edgeFinset_of_isRegularOfDegree isRegularOfDegree_truncatedWittGraph
  rw [card_verts_truncatedWittGraph] at h
  omega

/-- Set-cardinality form of the edge count of `truncatedWittGraphOfDesign B p`. -/
theorem ncard_edgeSet_truncatedWittGraphOfDesign {V : Type*} [Fintype V]
    {B : Finset (Finset V)} (hB : B.IsTDesign 5 24 8 1) (p : V) :
    (truncatedWittGraphOfDesign B p).edgeSet.ncard = 3795 := by
  classical
  rw [ncard_edgeSet_eq_card_edgeFinset, card_edgeFinset_truncatedWittGraphOfDesign hB p]

/-- Set-cardinality form of the edge count `|E(W)| = 3795`. -/
theorem ncard_edgeSet_truncatedWittGraph : truncatedWittGraph.edgeSet.ncard = 3795 := by
  rw [ncard_edgeSet_eq_card_edgeFinset, card_edgeFinset_truncatedWittGraph]

private lemma truncatedWitt_edist_le_three_of_three_le_inter
    {V : Type*} [Fintype V] [DecidableEq V] {B : Finset (Finset V)}
    (hB : B.IsTDesign 5 24 8 1) {p : V}
    {e₁ e₂ : (truncatedWittGraphOfDesign B p).edgeSet}
    {U W : {O : Finset V // O ∈ B ∧ p ∉ O}}
    (hU : U ∈ (e₁ : Sym2 {O : Finset V // O ∈ B ∧ p ∉ O}))
    (hW : W ∈ (e₂ : Sym2 {O : Finset V // O ∈ B ∧ p ∉ O}))
    (hinter : 3 ≤ #(U.1 ∩ W.1)) :
    (truncatedWittGraphOfDesign B p).lineGraph.edist e₁ e₂ ≤ 3 := by
  have hne : ∀ O ∈ B, O.Nonempty := fun O hO ↦
    Finset.card_pos.mp (by rw [hB.card_block hO]; decide)
  have hmem := BlockDesign.s5824_card_inter_mem hB U.2.1 W.2.1
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  have hcases : #(U.1 ∩ W.1) = 4 ∨ #(U.1 ∩ W.1) = 8 := by omega
  rcases hcases with h4 | h8
  · obtain ⟨Z, hZB, hpZ, hZU, hZW⟩ :=
      BlockDesign.s5824_exists_disjoint_octad_of_card_inter_eq_four hB U.2.1 W.2.1 h4 p
    let Zv : {O : Finset V // O ∈ B ∧ p ∉ O} := ⟨Z, ⟨hZB, hpZ⟩⟩
    have hUZ : (truncatedWittGraphOfDesign B p).Adj U Zv :=
      (truncatedWittGraphOfDesign_adj_iff_disjoint hne U Zv).mpr hZU.symm
    have hZW' : (truncatedWittGraphOfDesign B p).Adj Zv W :=
      (truncatedWittGraphOfDesign_adj_iff_disjoint hne Zv W).mpr hZW
    exact lineGraph_edist_le_three_of_common_neighbor hU hW hUZ hZW'
  · have hUW_val : U.1 = W.1 :=
      BlockDesign.s5824_eq_of_five_le_card_inter hB U.2.1 W.2.1 (by omega)
    have hUW : U = W := Subtype.ext hUW_val
    subst hUW
    exact (lineGraph_edist_le_one_of_mem_both hU hW).trans (by decide)

/-- Sextet diameter theorem for any Steiner system `S(5, 8, 24)`: the line graph of
`truncatedWittGraphOfDesign B p` has extended diameter at most `3`. -/
theorem ediam_lineGraph_truncatedWittGraphOfDesign_le_three
    {V : Type*} [Fintype V] {B : Finset (Finset V)}
    (hB : B.IsTDesign 5 24 8 1) (p : V) :
    (truncatedWittGraphOfDesign B p).lineGraph.ediam ≤ 3 := by
  classical
  rw [SimpleGraph.ediam_le_iff]
  intro e₁ e₂
  rcases e₁ with ⟨s₁, hs₁⟩
  rcases e₂ with ⟨s₂, hs₂⟩
  induction s₁ using Sym2.ind with
  | _ A B' =>
    induction s₂ using Sym2.ind with
    | _ C D =>
      have hAB_adj : (truncatedWittGraphOfDesign B p).Adj A B' :=
        (truncatedWittGraphOfDesign B p).mem_edgeSet.mp hs₁
      have hCD_adj : (truncatedWittGraphOfDesign B p).Adj C D :=
        (truncatedWittGraphOfDesign B p).mem_edgeSet.mp hs₂
      have hAB_card : #(A.1 ∪ B'.1) = 16 := by
        rw [Finset.card_union_of_disjoint hAB_adj.1,
          hB.card_block A.2.1, hB.card_block B'.2.1]
      have hCD_card : #(C.1 ∪ D.1) = 16 := by
        rw [Finset.card_union_of_disjoint hCD_adj.1,
          hB.card_block C.2.1, hB.card_block D.2.1]
      have hsub : (A.1 ∪ B'.1) ∪ (C.1 ∪ D.1) ⊆ Finset.univ.erase p := by
        intro x hx
        rw [Finset.mem_erase]
        refine ⟨?_, Finset.mem_univ x⟩
        rintro rfl
        simp only [Finset.mem_union] at hx
        rcases hx with (hA | hB') | (hC | hD)
        · exact A.2.2 hA
        · exact B'.2.2 hB'
        · exact C.2.2 hC
        · exact D.2.2 hD
      have herase_card : #(Finset.univ.erase p) = 23 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ, hB.card_ground]
      have hall_le : #((A.1 ∪ B'.1) ∪ (C.1 ∪ D.1)) ≤ 23 :=
        (Finset.card_le_card hsub).trans_eq herase_card
      have hinter_ge : 9 ≤ #((A.1 ∪ B'.1) ∩ (C.1 ∪ D.1)) := by
        have h := Finset.card_union_add_card_inter (A.1 ∪ B'.1) (C.1 ∪ D.1)
        rw [hAB_card, hCD_card] at h
        omega
      have hsum_ge : 9 ≤ #(A.1 ∩ C.1) + #(A.1 ∩ D.1) + #(B'.1 ∩ C.1) + #(B'.1 ∩ D.1) :=
        hinter_ge.trans (card_union_inter_union_le_sum_four A.1 B'.1 C.1 D.1)
      have hex : 3 ≤ #(A.1 ∩ C.1) ∨ 3 ≤ #(A.1 ∩ D.1) ∨
          3 ≤ #(B'.1 ∩ C.1) ∨ 3 ≤ #(B'.1 ∩ D.1) := by omega
      rcases hex with hAC | hAD | hBC | hBD
      · exact truncatedWitt_edist_le_three_of_three_le_inter hB
          (Sym2.mem_mk_left A B') (Sym2.mem_mk_left C D) hAC
      · exact truncatedWitt_edist_le_three_of_three_le_inter hB
          (Sym2.mem_mk_left A B') (Sym2.mem_mk_right C D) hAD
      · exact truncatedWitt_edist_le_three_of_three_le_inter hB
          (Sym2.mem_mk_right A B') (Sym2.mem_mk_left C D) hBC
      · exact truncatedWitt_edist_le_three_of_three_le_inter hB
          (Sym2.mem_mk_right A B') (Sym2.mem_mk_right C D) hBD

/-- Equivalently, for any Steiner system `S(5, 8, 24)`, the third distance power of the line
graph of `truncatedWittGraphOfDesign B p` is complete. -/
theorem lineGraph_truncatedWittGraphOfDesign_graphPower_three_eq_top
    {V : Type*} [Fintype V] {B : Finset (Finset V)}
    (hB : B.IsTDesign 5 24 8 1) (p : V) :
    (truncatedWittGraphOfDesign B p).lineGraph.graphPower 3 = ⊤ :=
  (SimpleGraph.lineGraph_graphPower_eq_top_iff_ediam_le (by decide : 1 ≤ 3)).mpr
    (ediam_lineGraph_truncatedWittGraphOfDesign_le_three hB p)

/-- The line graph of the Truncated Witt graph `W` (`truncatedWittGraph`) has extended diameter
at most `3`. -/
theorem ediam_lineGraph_truncatedWittGraph_le_three :
    truncatedWittGraph.lineGraph.ediam ≤ 3 := by
  rw [truncatedWittGraph_def]
  exact ediam_lineGraph_truncatedWittGraphOfDesign_le_three BlockDesign.isTDesign_golayOctads 0

/-- Equivalently, the third distance power `L(W)^3` of the line graph of `truncatedWittGraph` is
complete. -/
theorem lineGraph_truncatedWittGraph_graphPower_three_eq_top :
    truncatedWittGraph.lineGraph.graphPower 3 = ⊤ := by
  rw [truncatedWittGraph_def]
  exact lineGraph_truncatedWittGraphOfDesign_graphPower_three_eq_top
    BlockDesign.isTDesign_golayOctads 0

/-- Lower bound `3796 ≤ h_3(15)` witnessed by the Truncated Witt graph `W`. -/
theorem threeThousandSevenNinetySix_le_edgeDegDiamNum_three_fifteen :
    3796 ≤ SimpleGraph.edgeDegDiamNum 3 15 := by
  have h := SimpleGraph.ncard_edgeSet_add_one_le_edgeDegDiamNum_of_ediam_le truncatedWittGraph
    (by decide : 1 ≤ 3) maxDegree_truncatedWittGraph.le
    ediam_lineGraph_truncatedWittGraph_le_three
  rwa [ncard_edgeSet_truncatedWittGraph] at h

/-- Strict violation `15^3 - 15^2 + 15 + 2 = 3167 < 3796 ≤ h_3(15)` of the conjectured cubic
bound at `Δ = 15`. -/
theorem edgeDegDiamNum_three_fifteen_gt_conjecture_bound :
    15 ^ 3 - 15 ^ 2 + 15 + 2 < SimpleGraph.edgeDegDiamNum 3 15 :=
  lt_of_lt_of_le (by decide : 15 ^ 3 - 15 ^ 2 + 15 + 2 < 3796)
    threeThousandSevenNinetySix_le_edgeDegDiamNum_three_fifteen

/-- Disproof of `SimpleGraph.EdgeDegDiamPowerThreeConjecture` via the Truncated Witt graph `W` at
`Δ = 15`. -/
theorem not_edgeDegDiamPowerThreeConjecture :
    ¬ SimpleGraph.EdgeDegDiamPowerThreeConjecture := by
  rw [SimpleGraph.edgeDegDiamPowerThreeConjecture_iff]
  intro hconj
  exact not_le_of_gt edgeDegDiamNum_three_fifteen_gt_conjecture_bound (hconj 15 (by decide))

end Papers.arxiv_2607_02698
