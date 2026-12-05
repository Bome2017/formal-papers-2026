module

public import Papers.arxiv_2608_07319.ReachabilityAndCounts

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo Chen, Jinbo Geng, Zerui Wu,
   "Reachability under arc crossing changes", arXiv:2608.07319,
   https://arxiv.org/abs/2608.07319v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Examples with Zero, One, and Two Source States

This module formalizes Subsection 3.4 (`Examples with zero, one, and two sources`) from Bo Chen,
Jinbo Geng, and Zerui Wu, *Reachability under Arc Crossing Changes* (`arXiv:2608.07319`,
`reachability_under_arc_crossing_changes.tex`), realizing all
three source-count regimes permitted by `KnotShadow.card_sourceFinset_le_two` and
`KnotShadow.card_scc_arcStateDigraph`:

1. **Zero source states**: the
   connected sum of two trefoil shadows `KnotShadow.twoTrefoilShadow` ($s = 6$, word
   $012012345345$), whose alternating marked words both contain forbidden five-occurrence blocks,
   yielding $S = \emptyset$, two sink strong components of size $32$, and a condensation digraph
   with no directed arrows.
2. **One source state**: the
   $11$-crossing R1-reduced shadow `KnotShadow.elevenCrossingShadow` obtained by inserting two
   figure-eight blocks into a trefoil word, having unique source `KnotShadow.elevenSourceState` of
   parity $1$, three strong components of sizes $1, 1023, 1024$, a single condensation arrow
   $\{\alpha\} \to N_1$, and $N_0$ isolated.
3. **Two source states**: the
   $4$-crossing figure-eight shadow `KnotShadow.figureEight`, whose two alternating states both
   avoid forbidden five-occurrence blocks and share parity $0$, yielding four strong components of
   sizes $1, 1, 6, 8$, arrows from both sources to $N_0$, and $N_1$ isolated.

## Main declarations

* `Papers.arxiv_2608_07319.KnotShadow.diagram_over_evenUnderAltState`,
  `Papers.arxiv_2608_07319.KnotShadow.diagram_over_oddUnderAltState`.
* `Papers.arxiv_2608_07319.KnotShadow.twoTrefoilShadow`,
  `Papers.arxiv_2608_07319.KnotShadow.isR1Reduced_twoTrefoilShadow`,
  `Papers.arxiv_2608_07319.KnotShadow.hasForbiddenFiveBlock_twoTrefoilShadow_even`,
  `Papers.arxiv_2608_07319.KnotShadow.hasForbiddenFiveBlock_twoTrefoilShadow_odd`,
  `Papers.arxiv_2608_07319.KnotShadow.sourceFinset_twoTrefoilShadow_eq_empty`,
  `Papers.arxiv_2608_07319.KnotShadow.card_scc_twoTrefoilShadow`,
  `Papers.arxiv_2608_07319.KnotShadow.card_finset_sinkSCC_twoTrefoilShadow`,
  `Papers.arxiv_2608_07319.KnotShadow.condensation_twoTrefoilShadow_no_arrows`.
* `Papers.arxiv_2608_07319.KnotShadow.elevenCrossingShadow`,
  `Papers.arxiv_2608_07319.KnotShadow.isR1Reduced_elevenCrossingShadow`,
  `Papers.arxiv_2608_07319.KnotShadow.elevenSourceState`,
  `Papers.arxiv_2608_07319.KnotShadow.elevenSourceState_eq_evenUnderAltState`,
  `Papers.arxiv_2608_07319.KnotShadow.stateParity_elevenSourceState`,
  `Papers.arxiv_2608_07319.KnotShadow.not_hasForbiddenFiveBlock_elevenSourceState`,
  `Papers.arxiv_2608_07319.KnotShadow.hasForbiddenFiveBlock_elevenSourceState_add_allOnesState`,
  `Papers.arxiv_2608_07319.KnotShadow.sourceFinset_elevenCrossingShadow`,
  `Papers.arxiv_2608_07319.KnotShadow.sourceParityFinset_elevenCrossingShadow_zero`,
  `Papers.arxiv_2608_07319.KnotShadow.sourceParityFinset_elevenCrossingShadow_one`,
  `Papers.arxiv_2608_07319.KnotShadow.card_scc_elevenCrossingShadow`,
  `Papers.arxiv_2608_07319.KnotShadow.card_finset_toSCC_elevenSourceState`,
  `Papers.arxiv_2608_07319.KnotShadow.card_finset_sinkSCC_elevenCrossingShadow_one`,
  `Papers.arxiv_2608_07319.KnotShadow.card_finset_sinkSCC_elevenCrossingShadow_zero`,
  `Papers.arxiv_2608_07319.KnotShadow.condensation_adj_toSCC_elevenSourceState_iff`,
  `Papers.arxiv_2608_07319.KnotShadow.condensation_isolated_sinkSCC_elevenCrossingShadow_zero`.
* `Papers.arxiv_2608_07319.KnotShadow.not_hasForbiddenFiveBlock_figureEight_even`,
  `Papers.arxiv_2608_07319.KnotShadow.not_hasForbiddenFiveBlock_figureEight_odd`,
  `Papers.arxiv_2608_07319.KnotShadow.sourceFinset_figureEight`,
  `Papers.arxiv_2608_07319.KnotShadow.card_sourceFinset_figureEight`,
  `Papers.arxiv_2608_07319.KnotShadow.stateParity_figureEight_evenUnderAltState`,
  `Papers.arxiv_2608_07319.KnotShadow.stateParity_figureEight_oddUnderAltState`,
  `Papers.arxiv_2608_07319.KnotShadow.sourceParityFinset_figureEight_zero`,
  `Papers.arxiv_2608_07319.KnotShadow.sourceParityFinset_figureEight_one`,
  `Papers.arxiv_2608_07319.KnotShadow.card_scc_figureEight`,
  `Papers.arxiv_2608_07319.KnotShadow.card_finset_toSCC_figureEight_even`,
  `Papers.arxiv_2608_07319.KnotShadow.card_finset_toSCC_figureEight_odd`,
  `Papers.arxiv_2608_07319.KnotShadow.card_finset_sinkSCC_figureEight_zero`,
  `Papers.arxiv_2608_07319.KnotShadow.card_finset_sinkSCC_figureEight_one`,
  `Papers.arxiv_2608_07319.KnotShadow.condensation_adj_toSCC_figureEight_even_iff`,
  `Papers.arxiv_2608_07319.KnotShadow.condensation_adj_toSCC_figureEight_odd_iff`,
  `Papers.arxiv_2608_07319.KnotShadow.condensation_isolated_sinkSCC_figureEight_one`.

## Source correspondence

* `reachability_under_arc_crossing_changes.tex`
  (lines 839–964):
  * `\label{ex:no-source}`, `\label{fig:no-source-condensation}` (lines 844–875):
    `KnotShadow.twoTrefoilShadow`, `KnotShadow.isR1Reduced_twoTrefoilShadow`,
    `KnotShadow.hasForbiddenFiveBlock_twoTrefoilShadow_even`,
    `KnotShadow.hasForbiddenFiveBlock_twoTrefoilShadow_odd`,
    `KnotShadow.sourceFinset_twoTrefoilShadow_eq_empty`,
    `KnotShadow.card_scc_twoTrefoilShadow`, `KnotShadow.card_finset_sinkSCC_twoTrefoilShadow`,
    `KnotShadow.condensation_twoTrefoilShadow_no_arrows`.
  * `\label{ex:one-source}`, `\label{fig:one-source-condensation}` (lines 877–928):
    `KnotShadow.elevenCrossingShadow`, `KnotShadow.isR1Reduced_elevenCrossingShadow`,
    `KnotShadow.elevenSourceState`, `KnotShadow.elevenSourceState_eq_evenUnderAltState`,
    `KnotShadow.stateParity_elevenSourceState`,
    `KnotShadow.not_hasForbiddenFiveBlock_elevenSourceState`,
    `KnotShadow.hasForbiddenFiveBlock_elevenSourceState_add_allOnesState`,
    `KnotShadow.sourceFinset_elevenCrossingShadow`,
    `KnotShadow.sourceParityFinset_elevenCrossingShadow_zero`,
    `KnotShadow.sourceParityFinset_elevenCrossingShadow_one`,
    `KnotShadow.card_scc_elevenCrossingShadow`,
    `KnotShadow.card_finset_toSCC_elevenSourceState`,
    `KnotShadow.card_finset_sinkSCC_elevenCrossingShadow_one`,
    `KnotShadow.card_finset_sinkSCC_elevenCrossingShadow_zero`,
    `KnotShadow.condensation_adj_toSCC_elevenSourceState_iff`,
    `KnotShadow.condensation_isolated_sinkSCC_elevenCrossingShadow_zero`.
  * `\label{ex:figure-eight}`, `\label{fig:figure-eight-condensation}` (lines 930–964):
    `KnotShadow.not_hasForbiddenFiveBlock_figureEight_even`,
    `KnotShadow.not_hasForbiddenFiveBlock_figureEight_odd`,
    `KnotShadow.sourceFinset_figureEight`, `KnotShadow.card_sourceFinset_figureEight`,
    `KnotShadow.stateParity_figureEight_evenUnderAltState`,
    `KnotShadow.stateParity_figureEight_oddUnderAltState`,
    `KnotShadow.sourceParityFinset_figureEight_zero`,
    `KnotShadow.sourceParityFinset_figureEight_one`,
    `KnotShadow.card_scc_figureEight`, `KnotShadow.card_finset_toSCC_figureEight_even`,
    `KnotShadow.card_finset_toSCC_figureEight_odd`,
    `KnotShadow.card_finset_sinkSCC_figureEight_zero`,
    `KnotShadow.card_finset_sinkSCC_figureEight_one`,
    `KnotShadow.condensation_adj_toSCC_figureEight_even_iff`,
    `KnotShadow.condensation_adj_toSCC_figureEight_odd_iff`,
    `KnotShadow.condensation_isolated_sinkSCC_figureEight_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_07319

open TauCeti

namespace KnotShadow

section AlternatingHelpers
variable {s : ℕ}

/-- In the even-undercrossing alternating diagram of `G`, position `r` is an overcrossing if and
only if `r.val` is odd. -/
theorem diagram_over_evenUnderAltState (G : KnotShadow s) (r : Fin (2 * s)) :
    (G.diagram G.evenUnderAltState).over r = !decide (Even r.val) := by
  have h := (G.mem_selectedSet_iff_over_eq_false G.evenUnderAltState r).symm.trans
    (G.mem_selectedSet_evenUnderAltState r)
  cases ho : (G.diagram G.evenUnderAltState).over r <;> simp [ho] at h <;> simp [h]

/-- In the odd-undercrossing alternating diagram of `G`, position `r` is an overcrossing if and
only if `r.val` is even. -/
theorem diagram_over_oddUnderAltState (G : KnotShadow s) (r : Fin (2 * s)) :
    (G.diagram G.oddUnderAltState).over r = decide (Even r.val) := by
  rw [oddUnderAltState_def, diagram_add_allOnesState, BasedOrientedGaussCode.over_switchAll,
    diagram_over_evenUnderAltState, Bool.not_not]

private lemma condensation_isolated_sinkSCC_of_sourceParityFinset_eq_empty {G : KnotShadow s}
    (hR1 : G.IsR1Reduced) (hs : 3 < s) {ε : ZMod 2}
    (hzero : G.sourceParityFinset ε = ∅) (C : G.arcStateDigraph.SCC) :
    ¬ G.arcStateDigraph.condensation.Adj C (G.sinkSCC hR1 hs ε) ∧
      ¬ G.arcStateDigraph.condensation.Adj (G.sinkSCC hR1 hs ε) C := by
  refine ⟨fun hadj ↦ ?_, (G.isSink_sinkSCC hR1 hs ε).not_adj C⟩
  obtain ⟨δ, -, ⟨rfl, -⟩ | ⟨α, hα, rfl, -⟩⟩ := G.scc_carrier_classification hR1 hs C
  · exact (G.isSink_sinkSCC hR1 hs δ).not_adj _ hadj
  · have hε : G.sinkSCC hR1 hs ε = G.sinkSCC hR1 hs δ :=
      (G.condensation_adj_toSCC_iff hR1 hs hα).mp hadj
    have hδ : ε = δ := G.sinkSCC_injective hR1 hs hε
    have hmem : α ∈ G.sourceParityFinset ε := by
      rw [hδ]; exact G.mem_sourceParityFinset_iff.mpr (G.mem_sourceParitySet_iff.mp hα)
    rw [hzero] at hmem
    exact Finset.notMem_empty α hmem

end AlternatingHelpers

/-! ### Example 3.9: Zero Source States (Connected Sum of Two Trefoil Shadows) -/

section TwoTrefoilExample

private def twoTrefoilWord : Fin (2 * 6) → Fin 6 :=
  ![0, 1, 2, 0, 1, 2, 3, 4, 5, 3, 4, 5]

private def twoTrefoilPartnerPerm : Equiv.Perm (Fin (2 * 6)) where
  toFun := ![3, 4, 5, 0, 1, 2, 9, 10, 11, 6, 7, 8]
  invFun := ![3, 4, 5, 0, 1, 2, 9, 10, 11, 6, 7, 8]
  left_inv := by decide
  right_inv := by decide

private def twoTrefoilFaceLab (p : Fin 12 × Bool) : Fin 8 :=
  if p.2 then (![1, 3, 1, 2, 1, 4, 5, 7, 5, 6, 5, 4] : Fin 12 → Fin 8) p.1
  else (![0, 2, 0, 4, 0, 3, 0, 6, 0, 4, 0, 7] : Fin 12 → Fin 8) p.1

private def twoTrefoilFaceRep : Fin 8 → Fin 12 × Bool :=
  ![(0, false), (0, true), (1, false), (1, true), (3, false), (6, true), (7, false), (7, true)]

/-- The $6$-crossing connected sum of two trefoil knot shadows with occurrence word
$W = 012012345345$. -/
def twoTrefoilShadow : KnotShadow 6 where
  word := twoTrefoilWord
  partner := ⟨twoTrefoilPartnerPerm, isPerfectMatching_iff.mpr ⟨by decide, by decide⟩⟩
  baseSign := ![1, -1, 1, 1, -1, 1]
  word_eq_iff := by intro r r'; fin_cases r <;> (revert r'; decide)
  isPlanar_base := BasedOrientedGaussCode.isPlanar_of_visitFaceColoring (by decide)
    twoTrefoilFaceLab twoTrefoilFaceRep (B := 6) (by decide) (by decide)
    (by intro p; obtain ⟨r, b⟩ := p; fin_cases b <;> (revert r; decide))

@[simp, grind =] theorem twoTrefoilShadow_word_apply (r : Fin 12) :
    twoTrefoilShadow.word r = (![0, 1, 2, 0, 1, 2, 3, 4, 5, 3, 4, 5] : Fin 12 → Fin 6) r := by
  rfl

@[simp, grind =] theorem twoTrefoilShadow_partner_apply (r : Fin 12) :
    twoTrefoilShadow.partner.val r =
      (![3, 4, 5, 0, 1, 2, 9, 10, 11, 6, 7, 8] : Fin 12 → Fin 12) r := by rfl

@[simp, grind =] theorem twoTrefoilShadow_baseSign_apply (i : Fin 6) :
    twoTrefoilShadow.baseSign i = (![1, -1, 1, 1, -1, 1] : Fin 6 → ℤˣ) i := by rfl

@[simp, grind =] theorem twoTrefoilShadow_firstOcc (i : Fin 6) :
    twoTrefoilShadow.firstOcc i = (![0, 1, 2, 6, 7, 8] : Fin 6 → Fin 12) i := by
  apply twoTrefoilShadow.baseDiagram.visitDataEquiv.injective
  rw [BasedOrientedGaussCode.visitDataEquiv_apply, BasedOrientedGaussCode.visitDataEquiv_apply,
    baseDiagram_visit, word_firstOcc, baseDiagram_over_firstOcc, baseDiagram_over]
  fin_cases i <;> decide

@[simp, grind =] theorem twoTrefoilShadow_secondOcc (i : Fin 6) :
    twoTrefoilShadow.secondOcc i = (![3, 4, 5, 9, 10, 11] : Fin 6 → Fin 12) i := by
  rw [← twoTrefoilShadow.partner_firstOcc i, twoTrefoilShadow_firstOcc i]
  fin_cases i <;> decide

/-- The connected sum of two trefoil shadows $W = 012012345345$ is R1-reduced. -/
theorem isR1Reduced_twoTrefoilShadow : twoTrefoilShadow.IsR1Reduced := by
  rw [isR1Reduced_iff]
  intro r
  simp only [twoTrefoilShadow_word_apply]
  revert r
  decide

/-- The even-undercrossing alternating state on `twoTrefoilShadow` contains the forbidden
five-occurrence block $\mathrm{O}_1\mathrm{U}_2\mathrm{O}_0\mathrm{U}_1\mathrm{O}_2$ starting at
position `1`. -/
theorem hasForbiddenFiveBlock_twoTrefoilShadow_even :
    twoTrefoilShadow.HasForbiddenFiveBlock twoTrefoilShadow.evenUnderAltState := by
  rw [twoTrefoilShadow.hasForbiddenFiveBlock_iff_diagram]
  refine ⟨1, ?_⟩
  simp only [twoTrefoilShadow_word_apply, diagram_over_evenUnderAltState]
  decide

/-- The odd-undercrossing alternating state on `twoTrefoilShadow` contains the forbidden
five-occurrence block $\mathrm{O}_0\mathrm{U}_1\mathrm{O}_2\mathrm{U}_0\mathrm{O}_1$ starting at
position `0`. -/
theorem hasForbiddenFiveBlock_twoTrefoilShadow_odd :
    twoTrefoilShadow.HasForbiddenFiveBlock twoTrefoilShadow.oddUnderAltState := by
  rw [twoTrefoilShadow.hasForbiddenFiveBlock_iff_diagram]
  refine ⟨0, ?_⟩
  simp only [twoTrefoilShadow_word_apply, diagram_over_oddUnderAltState]
  decide

/-- `twoTrefoilShadow` has no source states in `twoTrefoilShadow.arcStateDigraph`. -/
theorem sourceFinset_twoTrefoilShadow_eq_empty : twoTrefoilShadow.sourceFinset = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro α hα
  have hAlt : twoTrefoilShadow.IsAlternatingState α :=
    (Finset.mem_filter.mp (twoTrefoilShadow.sourceFinset_subset_alternatingStates hα)).2
  have hno : ¬ twoTrefoilShadow.HasForbiddenFiveBlock α :=
    ((twoTrefoilShadow.isSource_arcStateDigraph_iff isR1Reduced_twoTrefoilShadow α).mp
      (twoTrefoilShadow.mem_sourceFinset_iff.mp hα)).2
  rcases (twoTrefoilShadow.isAlternatingState_iff_eq_even_or_odd (by decide) α).mp hAlt with
    rfl | rfl
  · exact hno hasForbiddenFiveBlock_twoTrefoilShadow_even
  · exact hno hasForbiddenFiveBlock_twoTrefoilShadow_odd

/-- `twoTrefoilShadow` has no source states in either parity class `ε`. -/
theorem sourceParityFinset_twoTrefoilShadow_eq_empty (ε : ZMod 2) :
    twoTrefoilShadow.sourceParityFinset ε = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro α hα
  have hmem : α ∈ twoTrefoilShadow.sourceFinset :=
    twoTrefoilShadow.mem_sourceFinset_iff.mpr
      (twoTrefoilShadow.mem_sourceParityFinset_iff.mp hα).2
  rw [sourceFinset_twoTrefoilShadow_eq_empty] at hmem
  exact Finset.notMem_empty α hmem

/-- The condensation digraph of `twoTrefoilShadow.arcStateDigraph` has exactly `2` strongly
connected components. -/
theorem card_scc_twoTrefoilShadow :
    Fintype.card twoTrefoilShadow.arcStateDigraph.SCC = 2 := by
  rw [twoTrefoilShadow.card_scc_arcStateDigraph isR1Reduced_twoTrefoilShadow (by decide),
    sourceFinset_twoTrefoilShadow_eq_empty, Finset.card_empty]

/-- Each of the two sink strong components of `twoTrefoilShadow.arcStateDigraph` has cardinality
`32`. -/
theorem card_finset_sinkSCC_twoTrefoilShadow (ε : ZMod 2) :
    (twoTrefoilShadow.sinkSCC isR1Reduced_twoTrefoilShadow (by decide) ε).finset.card = 32 := by
  rw [twoTrefoilShadow.card_finset_sinkSCC isR1Reduced_twoTrefoilShadow (by decide) ε,
    sourceParityFinset_twoTrefoilShadow_eq_empty ε, Finset.card_empty]
  norm_num

/-- The condensation digraph of `twoTrefoilShadow.arcStateDigraph` has no directed arrows: both
parity classes are isolated sink components. -/
theorem condensation_twoTrefoilShadow_no_arrows :
    ∀ C₁ C₂ : twoTrefoilShadow.arcStateDigraph.SCC,
      ¬ twoTrefoilShadow.arcStateDigraph.condensation.Adj C₁ C₂ := by
  intro C₁ C₂
  obtain ⟨ε, -, ⟨rfl, -⟩ | ⟨α, hα, -⟩⟩ :=
    twoTrefoilShadow.scc_carrier_classification isR1Reduced_twoTrefoilShadow (by decide) C₁
  · exact (twoTrefoilShadow.isSink_sinkSCC isR1Reduced_twoTrefoilShadow (by decide) ε).not_adj C₂
  · have hmem : α ∈ twoTrefoilShadow.sourceFinset :=
      twoTrefoilShadow.mem_sourceFinset_iff.mpr (twoTrefoilShadow.mem_sourceParitySet_iff.mp hα).2
    rw [sourceFinset_twoTrefoilShadow_eq_empty] at hmem
    exact (Finset.notMem_empty α hmem).elim

end TwoTrefoilExample

/-! ### Example 3.10: One Source State (11-Crossing Shadow) -/

section ElevenCrossingExample

private def elevenCrossingWord : Fin (2 * 11) → Fin 11 :=
  ![0, 1, 2, 0, 1, 3, 4, 5, 6, 4, 3, 6, 5, 2, 7, 8, 9, 10, 8, 7, 10, 9]

private def elevenCrossingPartnerPerm : Equiv.Perm (Fin (2 * 11)) where
  toFun := ![3, 4, 13, 0, 1, 10, 9, 12, 11, 6, 5, 8, 7, 2, 19, 18, 21, 20, 15, 14, 17, 16]
  invFun := ![3, 4, 13, 0, 1, 10, 9, 12, 11, 6, 5, 8, 7, 2, 19, 18, 21, 20, 15, 14, 17, 16]
  left_inv := by decide
  right_inv := by decide

private def elevenCrossingFaceLab (p : Fin 22 × Bool) : Fin 13 :=
  if p.2 then
    (![1, 3, 1, 2, 1, 5, 1, 3, 6, 5, 6, 7, 1, 4, 9, 4, 0, 10, 9, 10, 11, 4] :
      Fin 22 → Fin 13) p.1
  else
    (![0, 2, 0, 4, 0, 3, 6, 7, 8, 7, 1, 3, 8, 3, 0, 10, 11, 12, 11, 4, 0, 12] :
      Fin 22 → Fin 13) p.1

private def elevenCrossingFaceRep : Fin 13 → Fin 22 × Bool :=
  ![(0, false), (0, true), (1, false), (1, true), (3, false), (5, true), (6, false),
    (7, false), (8, false), (14, true), (15, false), (16, false), (17, false)]

/-- The $11$-crossing R1-reduced classical knot shadow obtained by inserting two figure-eight
blocks into a trefoil occurrence word. -/
def elevenCrossingShadow : KnotShadow 11 where
  word := elevenCrossingWord
  partner := ⟨elevenCrossingPartnerPerm, isPerfectMatching_iff.mpr ⟨by decide, by decide⟩⟩
  baseSign := ![1, -1, 1, 1, -1, -1, 1, 1, -1, -1, 1]
  word_eq_iff := by intro r r'; fin_cases r <;> (revert r'; decide)
  isPlanar_base := BasedOrientedGaussCode.isPlanar_of_visitFaceColoring (by decide)
    elevenCrossingFaceLab elevenCrossingFaceRep (B := 6)
    (by intro p; obtain ⟨r, b⟩ := p; fin_cases b <;> (revert r; decide))
    (by decide)
    (by intro p; obtain ⟨r, b⟩ := p; fin_cases b <;> (revert r; decide))

@[simp, grind =] theorem elevenCrossingShadow_word_apply (r : Fin 22) :
    elevenCrossingShadow.word r =
      (![0, 1, 2, 0, 1, 3, 4, 5, 6, 4, 3, 6, 5, 2, 7, 8, 9, 10, 8, 7, 10, 9] :
        Fin 22 → Fin 11) r := by rfl

@[simp, grind =] theorem elevenCrossingShadow_partner_apply (r : Fin 22) :
    elevenCrossingShadow.partner.val r =
      (![3, 4, 13, 0, 1, 10, 9, 12, 11, 6, 5, 8, 7, 2, 19, 18, 21, 20, 15, 14, 17, 16] :
        Fin 22 → Fin 22) r := by rfl

@[simp, grind =] theorem elevenCrossingShadow_baseSign_apply (i : Fin 11) :
    elevenCrossingShadow.baseSign i = (![1, -1, 1, 1, -1, -1, 1, 1, -1, -1, 1] :
      Fin 11 → ℤˣ) i := by rfl

@[simp, grind =] theorem elevenCrossingShadow_firstOcc (i : Fin 11) :
    elevenCrossingShadow.firstOcc i =
      (![0, 1, 2, 5, 6, 7, 8, 14, 15, 16, 17] : Fin 11 → Fin 22) i := by
  apply elevenCrossingShadow.baseDiagram.visitDataEquiv.injective
  rw [BasedOrientedGaussCode.visitDataEquiv_apply, BasedOrientedGaussCode.visitDataEquiv_apply,
    baseDiagram_visit, word_firstOcc, baseDiagram_over_firstOcc, baseDiagram_over]
  fin_cases i <;> decide

@[simp, grind =] theorem elevenCrossingShadow_secondOcc (i : Fin 11) :
    elevenCrossingShadow.secondOcc i =
      (![3, 4, 13, 10, 9, 12, 11, 19, 18, 21, 20] : Fin 11 → Fin 22) i := by
  rw [← elevenCrossingShadow.partner_firstOcc i, elevenCrossingShadow_firstOcc i]
  fin_cases i <;> decide

/-- The $11$-crossing knot shadow `elevenCrossingShadow` is R1-reduced. -/
theorem isR1Reduced_elevenCrossingShadow : elevenCrossingShadow.IsR1Reduced := by
  rw [isR1Reduced_iff]
  intro r
  simp only [elevenCrossingShadow_word_apply]
  revert r
  decide

/-- The alternating state $\alpha = (0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1)$ serving as the unique
source of `elevenCrossingShadow.arcStateDigraph`. -/
def elevenSourceState : Fin 11 → ZMod 2 := ![0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1]

theorem elevenSourceState_def :
    elevenSourceState = (![0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1] : Fin 11 → ZMod 2) := by rfl

@[simp, grind =] theorem elevenSourceState_apply (i : Fin 11) :
    elevenSourceState i = (![0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1] : Fin 11 → ZMod 2) i := by rfl

/-- `elevenSourceState` coincides with `elevenCrossingShadow.evenUnderAltState`. -/
theorem elevenSourceState_eq_evenUnderAltState :
    elevenSourceState = elevenCrossingShadow.evenUnderAltState := by
  funext i
  rw [elevenSourceState_apply, evenUnderAltState_def]
  dsimp only
  rw [elevenCrossingShadow_firstOcc]
  fin_cases i <;> decide

/-- `elevenSourceState` has state parity $p(\alpha) = 1$. -/
theorem stateParity_elevenSourceState : stateParity elevenSourceState = 1 := by
  rw [stateParity_def, elevenSourceState_def]
  decide

/-- The marked occurrence word of `elevenSourceState` on `elevenCrossingShadow` contains no
forbidden five-occurrence block. -/
theorem not_hasForbiddenFiveBlock_elevenSourceState :
    ¬ elevenCrossingShadow.HasForbiddenFiveBlock elevenSourceState := by
  rw [elevenSourceState_eq_evenUnderAltState,
    elevenCrossingShadow.hasForbiddenFiveBlock_iff_diagram, not_exists]
  intro r
  simp only [elevenCrossingShadow_word_apply, diagram_over_evenUnderAltState]
  revert r
  decide

/-- The complementary alternating state `elevenSourceState + allOnesState 11` begins with the
forbidden five-occurrence block $\mathrm{O}_0\mathrm{U}_1\mathrm{O}_2\mathrm{U}_0\mathrm{O}_1$.
-/
theorem hasForbiddenFiveBlock_elevenSourceState_add_allOnesState :
    elevenCrossingShadow.HasForbiddenFiveBlock (elevenSourceState + allOnesState 11) := by
  rw [elevenSourceState_eq_evenUnderAltState, ← oddUnderAltState_def,
    elevenCrossingShadow.hasForbiddenFiveBlock_iff_diagram]
  refine ⟨0, ?_⟩
  simp only [elevenCrossingShadow_word_apply, diagram_over_oddUnderAltState]
  decide

/-- `elevenSourceState` is the unique source state of `elevenCrossingShadow.arcStateDigraph`. -/
theorem sourceFinset_elevenCrossingShadow :
    elevenCrossingShadow.sourceFinset = {elevenSourceState} := by
  ext α
  rw [Finset.mem_singleton, elevenCrossingShadow.mem_sourceFinset_iff,
    elevenCrossingShadow.isSource_arcStateDigraph_iff isR1Reduced_elevenCrossingShadow]
  constructor
  · rintro ⟨hAlt, hno⟩
    rcases (elevenCrossingShadow.isAlternatingState_iff_eq_even_or_odd (by decide) α).mp hAlt
      with rfl | rfl
    · exact elevenSourceState_eq_evenUnderAltState.symm
    · rw [oddUnderAltState_def, ← elevenSourceState_eq_evenUnderAltState] at hno
      exact (hno hasForbiddenFiveBlock_elevenSourceState_add_allOnesState).elim
  · rintro rfl
    exact ⟨elevenSourceState_eq_evenUnderAltState ▸
      elevenCrossingShadow.isAlternatingState_evenUnderAltState,
      not_hasForbiddenFiveBlock_elevenSourceState⟩

/-- `elevenCrossingShadow` has no source states of parity `0`. -/
theorem sourceParityFinset_elevenCrossingShadow_zero :
    elevenCrossingShadow.sourceParityFinset 0 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro α hα
  obtain ⟨hpar, hsrc⟩ := elevenCrossingShadow.mem_sourceParityFinset_iff.mp hα
  have hmem : α ∈ elevenCrossingShadow.sourceFinset :=
    elevenCrossingShadow.mem_sourceFinset_iff.mpr hsrc
  rw [sourceFinset_elevenCrossingShadow, Finset.mem_singleton] at hmem
  rw [hmem, stateParity_elevenSourceState] at hpar
  exact absurd hpar (by decide)

/-- The parity-`1` source finset of `elevenCrossingShadow` is `{elevenSourceState}`. -/
theorem sourceParityFinset_elevenCrossingShadow_one :
    elevenCrossingShadow.sourceParityFinset 1 = {elevenSourceState} := by
  ext α
  rw [elevenCrossingShadow.mem_sourceParityFinset_iff, Finset.mem_singleton,
    ← elevenCrossingShadow.mem_sourceFinset_iff, sourceFinset_elevenCrossingShadow,
    Finset.mem_singleton]
  exact ⟨And.right, fun h ↦ ⟨h ▸ stateParity_elevenSourceState, h⟩⟩

/-- The condensation digraph of `elevenCrossingShadow.arcStateDigraph` has `3` strongly connected
components. -/
theorem card_scc_elevenCrossingShadow :
    Fintype.card elevenCrossingShadow.arcStateDigraph.SCC = 3 := by
  rw [elevenCrossingShadow.card_scc_arcStateDigraph isR1Reduced_elevenCrossingShadow (by decide),
    sourceFinset_elevenCrossingShadow, Finset.card_singleton]

/-- The singleton source strong component `{elevenSourceState}` has cardinality `1`. -/
theorem card_finset_toSCC_elevenSourceState :
    (elevenCrossingShadow.arcStateDigraph.toSCC elevenSourceState).finset.card = 1 := by
  have hsrc : elevenCrossingShadow.arcStateDigraph.IsSource elevenSourceState :=
    elevenCrossingShadow.mem_sourceFinset_iff.mp
      (sourceFinset_elevenCrossingShadow ▸ Finset.mem_singleton_self _)
  rw [elevenCrossingShadow.finset_toSCC_of_isSource hsrc, Finset.card_singleton]

/-- The parity-`1` sink strong component of `elevenCrossingShadow.arcStateDigraph` has cardinality
`1023`. -/
theorem card_finset_sinkSCC_elevenCrossingShadow_one :
    (elevenCrossingShadow.sinkSCC isR1Reduced_elevenCrossingShadow (by decide) 1).finset.card =
      1023 := by
  rw [elevenCrossingShadow.card_finset_sinkSCC isR1Reduced_elevenCrossingShadow (by decide) 1,
    sourceParityFinset_elevenCrossingShadow_one, Finset.card_singleton]
  norm_num

/-- The parity-`0` sink strong component of `elevenCrossingShadow.arcStateDigraph` has cardinality
`1024`. -/
theorem card_finset_sinkSCC_elevenCrossingShadow_zero :
    (elevenCrossingShadow.sinkSCC isR1Reduced_elevenCrossingShadow (by decide) 0).finset.card =
      1024 := by
  rw [elevenCrossingShadow.card_finset_sinkSCC isR1Reduced_elevenCrossingShadow (by decide) 0,
    sourceParityFinset_elevenCrossingShadow_zero, Finset.card_empty]
  norm_num

/-- In the condensation digraph of `elevenCrossingShadow.arcStateDigraph`, the unique outgoing
arrow from `{elevenSourceState}` enters the parity-`1` sink component `N₁`. -/
theorem condensation_adj_toSCC_elevenSourceState_iff
    (C : elevenCrossingShadow.arcStateDigraph.SCC) :
    elevenCrossingShadow.arcStateDigraph.condensation.Adj
        (elevenCrossingShadow.arcStateDigraph.toSCC elevenSourceState) C ↔
      C = elevenCrossingShadow.sinkSCC isR1Reduced_elevenCrossingShadow (by decide) 1 := by
  have hα : elevenSourceState ∈ elevenCrossingShadow.sourceParitySet 1 := by
    rw [← elevenCrossingShadow.coe_sourceParityFinset,
      sourceParityFinset_elevenCrossingShadow_one, Finset.coe_singleton, Set.mem_singleton_iff]
  exact elevenCrossingShadow.condensation_adj_toSCC_iff
    isR1Reduced_elevenCrossingShadow (by decide) hα

/-- In the condensation digraph of `elevenCrossingShadow.arcStateDigraph`, the parity-`0` sink
component `N₀` is isolated. -/
theorem condensation_isolated_sinkSCC_elevenCrossingShadow_zero
    (C : elevenCrossingShadow.arcStateDigraph.SCC) :
    ¬ elevenCrossingShadow.arcStateDigraph.condensation.Adj C
        (elevenCrossingShadow.sinkSCC isR1Reduced_elevenCrossingShadow (by decide) 0) ∧
      ¬ elevenCrossingShadow.arcStateDigraph.condensation.Adj
        (elevenCrossingShadow.sinkSCC isR1Reduced_elevenCrossingShadow (by decide) 0) C :=
  condensation_isolated_sinkSCC_of_sourceParityFinset_eq_empty
    isR1Reduced_elevenCrossingShadow (by decide) sourceParityFinset_elevenCrossingShadow_zero C

end ElevenCrossingExample

/-! ### Example 3.11: Two Source States (Figure-Eight Shadow) -/

section FigureEightExample

private lemma figureEight_evenUnderAltState_eq :
    figureEight.evenUnderAltState = ![0, 1, 0, 1] := by
  funext i
  rw [evenUnderAltState_def]
  dsimp only
  rw [figureEight_firstOcc]
  fin_cases i <;> decide

/-- The even-undercrossing alternating state on `figureEight` avoids forbidden five-occurrence
blocks. -/
theorem not_hasForbiddenFiveBlock_figureEight_even :
    ¬ figureEight.HasForbiddenFiveBlock figureEight.evenUnderAltState := by
  rw [figureEight.hasForbiddenFiveBlock_iff_diagram, not_exists]
  intro r
  simp only [figureEight_word_apply, diagram_over_evenUnderAltState]
  revert r
  decide

/-- The odd-undercrossing alternating state on `figureEight` avoids forbidden five-occurrence
blocks. -/
theorem not_hasForbiddenFiveBlock_figureEight_odd :
    ¬ figureEight.HasForbiddenFiveBlock figureEight.oddUnderAltState := by
  rw [figureEight.hasForbiddenFiveBlock_iff_diagram, not_exists]
  intro r
  simp only [figureEight_word_apply, diagram_over_oddUnderAltState]
  revert r
  decide

/-- Both alternating states on `figureEight` are source states in `figureEight.arcStateDigraph`.
-/
theorem sourceFinset_figureEight :
    figureEight.sourceFinset =
      {figureEight.evenUnderAltState, figureEight.oddUnderAltState} := by
  ext α
  rw [Finset.mem_insert, Finset.mem_singleton, figureEight.mem_sourceFinset_iff,
    figureEight.isSource_arcStateDigraph_iff isR1Reduced_figureEight]
  constructor
  · rintro ⟨hAlt, -⟩
    exact (figureEight.isAlternatingState_iff_eq_even_or_odd (by decide) α).mp hAlt
  · rintro (rfl | rfl)
    · exact ⟨figureEight.isAlternatingState_evenUnderAltState,
        not_hasForbiddenFiveBlock_figureEight_even⟩
    · exact ⟨figureEight.isAlternatingState_oddUnderAltState,
        not_hasForbiddenFiveBlock_figureEight_odd⟩

/-- `figureEight.arcStateDigraph` has exactly `2` source states. -/
theorem card_sourceFinset_figureEight : figureEight.sourceFinset.card = 2 := by
  rw [sourceFinset_figureEight,
    Finset.card_pair (figureEight.evenUnderAltState_ne_oddUnderAltState (by decide))]

/-- The even-undercrossing alternating state on `figureEight` has state parity `0`. -/
theorem stateParity_figureEight_evenUnderAltState :
    stateParity figureEight.evenUnderAltState = 0 := by
  rw [figureEight_evenUnderAltState_eq, stateParity_def]
  decide

/-- The odd-undercrossing alternating state on `figureEight` also has state parity `0`. -/
theorem stateParity_figureEight_oddUnderAltState :
    stateParity figureEight.oddUnderAltState = 0 := by
  rw [oddUnderAltState_def, stateParity_add_allOnesState,
    stateParity_figureEight_evenUnderAltState]
  decide

/-- Both source states of `figureEight.arcStateDigraph` belong to the parity-`0` class. -/
theorem sourceParityFinset_figureEight_zero :
    figureEight.sourceParityFinset 0 =
      {figureEight.evenUnderAltState, figureEight.oddUnderAltState} := by
  ext α
  rw [figureEight.mem_sourceParityFinset_iff, Finset.mem_insert, Finset.mem_singleton,
    ← figureEight.mem_sourceFinset_iff, sourceFinset_figureEight, Finset.mem_insert,
    Finset.mem_singleton]
  refine ⟨And.right, fun h ↦ ⟨?_, h⟩⟩
  rcases h with rfl | rfl
  · exact stateParity_figureEight_evenUnderAltState
  · exact stateParity_figureEight_oddUnderAltState

/-- `figureEight.arcStateDigraph` has no source states of parity `1`. -/
theorem sourceParityFinset_figureEight_one : figureEight.sourceParityFinset 1 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro α hα
  obtain ⟨hpar, hsrc⟩ := figureEight.mem_sourceParityFinset_iff.mp hα
  have hmem : α ∈ figureEight.sourceFinset := figureEight.mem_sourceFinset_iff.mpr hsrc
  rw [sourceFinset_figureEight, Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl
  · rw [stateParity_figureEight_evenUnderAltState] at hpar; exact absurd hpar (by decide)
  · rw [stateParity_figureEight_oddUnderAltState] at hpar; exact absurd hpar (by decide)

/-- The condensation digraph of `figureEight.arcStateDigraph` has `4` strongly connected
components. -/
theorem card_scc_figureEight : Fintype.card figureEight.arcStateDigraph.SCC = 4 := by
  rw [figureEight.card_scc_arcStateDigraph isR1Reduced_figureEight (by decide),
    card_sourceFinset_figureEight]

/-- The source component of `figureEight.evenUnderAltState` is a singleton of cardinality `1`. -/
theorem card_finset_toSCC_figureEight_even :
    (figureEight.arcStateDigraph.toSCC figureEight.evenUnderAltState).finset.card = 1 := by
  have hsrc : figureEight.arcStateDigraph.IsSource figureEight.evenUnderAltState :=
    figureEight.mem_sourceFinset_iff.mp (sourceFinset_figureEight ▸ Finset.mem_insert_self _ _)
  rw [figureEight.finset_toSCC_of_isSource hsrc, Finset.card_singleton]

/-- The source component of `figureEight.oddUnderAltState` is a singleton of cardinality `1`. -/
theorem card_finset_toSCC_figureEight_odd :
    (figureEight.arcStateDigraph.toSCC figureEight.oddUnderAltState).finset.card = 1 := by
  have hsrc : figureEight.arcStateDigraph.IsSource figureEight.oddUnderAltState :=
    figureEight.mem_sourceFinset_iff.mp
      (sourceFinset_figureEight ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  rw [figureEight.finset_toSCC_of_isSource hsrc, Finset.card_singleton]

/-- The parity-`0` sink strong component of `figureEight.arcStateDigraph` has cardinality `6`. -/
theorem card_finset_sinkSCC_figureEight_zero :
    (figureEight.sinkSCC isR1Reduced_figureEight (by decide) 0).finset.card = 6 := by
  rw [figureEight.card_finset_sinkSCC isR1Reduced_figureEight (by decide) 0,
    sourceParityFinset_figureEight_zero,
    Finset.card_pair (figureEight.evenUnderAltState_ne_oddUnderAltState (by decide))]
  norm_num

/-- The parity-`1` sink strong component of `figureEight.arcStateDigraph` has cardinality `8`. -/
theorem card_finset_sinkSCC_figureEight_one :
    (figureEight.sinkSCC isR1Reduced_figureEight (by decide) 1).finset.card = 8 := by
  rw [figureEight.card_finset_sinkSCC isR1Reduced_figureEight (by decide) 1,
    sourceParityFinset_figureEight_one, Finset.card_empty]
  norm_num

/-- In the condensation digraph of `figureEight.arcStateDigraph`, the unique outgoing arrow from
`{figureEight.evenUnderAltState}` enters the parity-`0` sink component `N₀`. -/
theorem condensation_adj_toSCC_figureEight_even_iff (C : figureEight.arcStateDigraph.SCC) :
    figureEight.arcStateDigraph.condensation.Adj
        (figureEight.arcStateDigraph.toSCC figureEight.evenUnderAltState) C ↔
      C = figureEight.sinkSCC isR1Reduced_figureEight (by decide) 0 := by
  have hα : figureEight.evenUnderAltState ∈ figureEight.sourceParitySet 0 := by
    rw [← figureEight.coe_sourceParityFinset, sourceParityFinset_figureEight_zero]
    exact Finset.mem_insert_self _ _
  exact figureEight.condensation_adj_toSCC_iff isR1Reduced_figureEight (by decide) hα

/-- In the condensation digraph of `figureEight.arcStateDigraph`, the unique outgoing arrow from
`{figureEight.oddUnderAltState}` enters the parity-`0` sink component `N₀`. -/
theorem condensation_adj_toSCC_figureEight_odd_iff (C : figureEight.arcStateDigraph.SCC) :
    figureEight.arcStateDigraph.condensation.Adj
        (figureEight.arcStateDigraph.toSCC figureEight.oddUnderAltState) C ↔
      C = figureEight.sinkSCC isR1Reduced_figureEight (by decide) 0 := by
  have hα : figureEight.oddUnderAltState ∈ figureEight.sourceParitySet 0 := by
    rw [← figureEight.coe_sourceParityFinset, sourceParityFinset_figureEight_zero]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  exact figureEight.condensation_adj_toSCC_iff isR1Reduced_figureEight (by decide) hα

/-- In the condensation digraph of `figureEight.arcStateDigraph`, the parity-`1` sink component
`N₁` is isolated. -/
theorem condensation_isolated_sinkSCC_figureEight_one (C : figureEight.arcStateDigraph.SCC) :
    ¬ figureEight.arcStateDigraph.condensation.Adj C
        (figureEight.sinkSCC isR1Reduced_figureEight (by decide) 1) ∧
      ¬ figureEight.arcStateDigraph.condensation.Adj
        (figureEight.sinkSCC isR1Reduced_figureEight (by decide) 1) C :=
  condensation_isolated_sinkSCC_of_sourceParityFinset_eq_empty
    isR1Reduced_figureEight (by decide) sourceParityFinset_figureEight_one C

end FigureEightExample

end KnotShadow
end Papers.arxiv_2608_07319
