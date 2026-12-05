module

public import Papers.arxiv_2608_07319.StrongComponents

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
# Directed Reachability, Weak Components, and Condensation Enumeration

This module formalizes directed reachability of binary states and knot diagrams, the
weak-component classification, and the
condensation vertex count, sink sizes, and relative source parity
on R1-reduced classical knot shadows with $s > 3$ crossings from Bo Chen, Jinbo Geng, and Zerui Wu,
*Reachability under Arc Crossing Changes* (`arXiv:2608.07319`,
`reachability_under_arc_crossing_changes.tex`):

1. **Directed reachability of states and knot diagrams**: necessary
   and sufficient parity and non-source criteria for reflexive-transitive, distinct-endpoint, and
   positive-length reachability in both `KnotShadow.arcStateDigraph` and
   `KnotShadow.diagramArcDigraph`.
2. **Weakly connected components**: equivalence of weak connectivity in $A_G$
   with equality of `stateParity`, canonical bijection `KnotShadow.wccEquivZModTwo` onto
   $\mathbb{Z}/2\mathbb{Z}$, exact weak-component count $2$, and carrier size $2^{s-1}$ for each
   weak component $V_\varepsilon$.
3. **Condensation vertex count, sink sizes, and relative source parity**: explicit bijection
`KnotShadow.sccEquivSumSources` between
   `G.arcStateDigraph.SCC` and $(\mathbb{Z}/2\mathbb{Z}) \oplus S$, exact condensation size $2 + r$,
   sink sizes $|N_\varepsilon| = 2^{s-1} - |S_\varepsilon|$, and the parity relation between two
   distinct source states according as $s$ is even or odd.

## Main declarations

* `Papers.arxiv_2608_07319.KnotShadow.reflTransGen_arcStateDigraph_iff`,
  `Papers.arxiv_2608_07319.KnotShadow.reachable_another_state_iff`,
  `Papers.arxiv_2608_07319.KnotShadow.transGen_arcStateDigraph_iff`,
  `Papers.arxiv_2608_07319.KnotShadow.reflTransGen_diagramArcDigraph_iff`,
  `Papers.arxiv_2608_07319.KnotShadow.reachable_another_diagram_iff`,
  `Papers.arxiv_2608_07319.KnotShadow.transGen_diagramArcDigraph_iff`.
* `Papers.arxiv_2608_07319.KnotShadow.toWCC_eq_iff_stateParity_eq`,
  `Papers.arxiv_2608_07319.KnotShadow.wccEquivZModTwo`,
  `Papers.arxiv_2608_07319.KnotShadow.wccEquivZModTwo_toWCC`,
  `Papers.arxiv_2608_07319.KnotShadow.card_wcc_arcStateDigraph`,
  `Papers.arxiv_2608_07319.KnotShadow.carrier_wccEquivZModTwo_symm`,
  `Papers.arxiv_2608_07319.KnotShadow.finset_wccEquivZModTwo_symm`,
  `Papers.arxiv_2608_07319.KnotShadow.card_finset_wccEquivZModTwo_symm`.
* `Papers.arxiv_2608_07319.KnotShadow.sccEquivSumSources`,
  `Papers.arxiv_2608_07319.KnotShadow.sccEquivSumSources_symm_inl`,
  `Papers.arxiv_2608_07319.KnotShadow.sccEquivSumSources_symm_inr`,
  `Papers.arxiv_2608_07319.KnotShadow.sccEquivSumSources_sinkSCC`,
  `Papers.arxiv_2608_07319.KnotShadow.sccEquivSumSources_toSCC_of_mem_sourceFinset`,
  `Papers.arxiv_2608_07319.KnotShadow.card_scc_arcStateDigraph`,
  `Papers.arxiv_2608_07319.KnotShadow.card_finset_sinkSCC`,
  `Papers.arxiv_2608_07319.KnotShadow.stateParity_sources_eq_iff_even`,
  `Papers.arxiv_2608_07319.KnotShadow.stateParity_sources_ne_iff_odd`.

## Source correspondence

* `reachability_under_arc_crossing_changes.tex`
  (lines 144–153 and 782–807):
  * `\label{thm:intro-diagrams}` (lines 144–153):
    `KnotShadow.reflTransGen_arcStateDigraph_iff`, `KnotShadow.reachable_another_state_iff`,
    `KnotShadow.transGen_arcStateDigraph_iff`, `KnotShadow.reflTransGen_diagramArcDigraph_iff`,
    `KnotShadow.reachable_another_diagram_iff`, `KnotShadow.transGen_diagramArcDigraph_iff`.
  * `\label{cor:weak}` (lines 782–791):
    `KnotShadow.toWCC_eq_iff_stateParity_eq`, `KnotShadow.wccEquivZModTwo`,
    `KnotShadow.wccEquivZModTwo_toWCC`, `KnotShadow.card_wcc_arcStateDigraph`,
    `KnotShadow.carrier_wccEquivZModTwo_symm`, `KnotShadow.finset_wccEquivZModTwo_symm`,
    `KnotShadow.card_finset_wccEquivZModTwo_symm`.
  * `\label{cor:source-sink-parity}` (lines 793–807):
    `KnotShadow.sccEquivSumSources`, `KnotShadow.sccEquivSumSources_symm_inl`,
    `KnotShadow.sccEquivSumSources_symm_inr`, `KnotShadow.sccEquivSumSources_sinkSCC`,
    `KnotShadow.sccEquivSumSources_toSCC_of_mem_sourceFinset`,
    `KnotShadow.card_scc_arcStateDigraph`, `KnotShadow.card_finset_sinkSCC`,
    `KnotShadow.stateParity_sources_eq_iff_even`, `KnotShadow.stateParity_sources_ne_iff_odd`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_07319

open TauCeti

private lemma zmod2_eq_zero_or_one'' (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide

private lemma natCast_zmod2_eq_zero_iff_even (n : ℕ) : (n : ZMod 2) = 0 ↔ Even n := by
  have hval : (n : ZMod 2) = 0 ↔ (n : ZMod 2).val = 0 :=
    ⟨fun h ↦ by rw [h]; rfl, fun h ↦ ZMod.val_injective 2 h⟩
  rw [hval, ZMod.val_natCast, Nat.even_iff]

namespace KnotShadow

/-! ### Part 2: Directed Reachability of States and Knot Diagrams -/

section DiagramReachability
variable {s : ℕ}

/-- Reflexive-transitive reachability in `G.arcStateDigraph` on an R1-reduced shadow $G$ with
$s > 3$ crossings: $\alpha$ reaches $\alpha'$ in zero or more arc crossing changes if and only if
$\alpha = \alpha'$ or $\alpha, \alpha'$ share the same `stateParity` and $\alpha'$ is not a source.
-/
theorem reflTransGen_arcStateDigraph_iff {G : KnotShadow s} (hR1 : G.IsR1Reduced) (hs : 3 < s)
    {α α' : Fin s → ZMod 2} :
    Relation.ReflTransGen G.arcStateDigraph.Adj α α' ↔
      α = α' ∨ (stateParity α = stateParity α' ∧ ¬ G.arcStateDigraph.IsSource α') := by
  constructor
  · intro h
    by_cases heq : α = α'
    · exact .inl heq
    · exact .inr ⟨stateParity_eq_of_reflTransGen h, fun hsrc ↦ heq (hsrc.eq_of_reflTransGen h)⟩
  · rintro (rfl | ⟨hpar, hnsrc⟩)
    · exact .refl
    · let ε := stateParity α'
      have hα'_scc : G.arcStateDigraph.toSCC α' = G.sinkSCC hR1 hs ε :=
        (G.toSCC_eq_sinkSCC_iff hR1 hs).mpr (G.mem_nonSourceParitySet_iff.mpr ⟨rfl, hnsrc⟩)
      by_cases hsrc : G.arcStateDigraph.IsSource α
      · have hα_src : α ∈ G.sourceParitySet ε := G.mem_sourceParitySet_iff.mpr ⟨hpar, hsrc⟩
        have hadj := (G.condensation_adj_toSCC_iff hR1 hs hα_src).mpr rfl
        have hle : G.arcStateDigraph.toSCC α ≤ G.arcStateDigraph.toSCC α' := by
          rw [hα'_scc]
          exact Digraph.reflTransGen_condensation_iff_le.mp (.single hadj)
        exact Digraph.toSCC_le_iff.mp hle
      · have hα_scc : G.arcStateDigraph.toSCC α = G.sinkSCC hR1 hs ε :=
          (G.toSCC_eq_sinkSCC_iff hR1 hs).mpr (G.mem_nonSourceParitySet_iff.mpr ⟨hpar, hsrc⟩)
        exact (Digraph.toSCC_eq_iff.mp (hα_scc.trans hα'_scc.symm)).1

/-- Distinct-state reachability criterion on an R1-reduced shadow $G$ with $s > 3$ crossings: for
$\alpha \ne \alpha'$, $\alpha$ reaches $\alpha'$ in `G.arcStateDigraph` if and only if
`stateParity α = stateParity α'` and $\alpha'$ is not a source. -/
theorem reachable_another_state_iff {G : KnotShadow s} (hR1 : G.IsR1Reduced) (hs : 3 < s)
    {α α' : Fin s → ZMod 2} (hne : α ≠ α') :
    Relation.ReflTransGen G.arcStateDigraph.Adj α α' ↔
      stateParity α = stateParity α' ∧ ¬ G.arcStateDigraph.IsSource α' := by
  rw [G.reflTransGen_arcStateDigraph_iff hR1 hs, or_iff_right hne]

/-- Positive-length reachability criterion in `G.arcStateDigraph` on an R1-reduced shadow $G$ with
$s > 3$ crossings: $\alpha$ reaches $\alpha'$ in one or more arc crossing changes if and only if
`stateParity α = stateParity α'` and $\alpha'$ is not a source. -/
theorem transGen_arcStateDigraph_iff {G : KnotShadow s} (hR1 : G.IsR1Reduced) (hs : 3 < s)
    {α α' : Fin s → ZMod 2} :
    Relation.TransGen G.arcStateDigraph.Adj α α' ↔
      stateParity α = stateParity α' ∧ ¬ G.arcStateDigraph.IsSource α' := by
  constructor
  · intro h
    obtain ⟨u, -, hu⟩ := Relation.TransGen.tail'_iff.mp h
    exact ⟨stateParity_eq_of_transGen h, fun hsrc ↦ hsrc.not_adj u hu⟩
  · rintro ⟨hpar, hnsrc⟩
    by_cases hne : α ≠ α'
    · have hrt := (G.reachable_another_state_iff hR1 hs hne).mpr ⟨hpar, hnsrc⟩
      exact (Relation.reflTransGen_iff_eq_or_transGen.mp hrt).resolve_left hne.symm
    · push Not at hne
      subst hne
      have hmem : α ∈ G.nonSourceParityFinset (stateParity α) :=
        G.mem_nonSourceParityFinset_iff.mpr ⟨rfl, hnsrc⟩
      have hcard6 := G.six_le_card_nonSourceParityFinset hs (stateParity α)
      have herase_pos : 0 < ((G.nonSourceParityFinset (stateParity α)).erase α).card := by
        have hc := Finset.card_erase_add_one hmem
        omega
      obtain ⟨β, hβ_er⟩ := Finset.card_pos.mp herase_pos
      obtain ⟨hβα, hβ_mem⟩ := Finset.mem_erase.mp hβ_er
      obtain ⟨hβ_par, hβ_nsrc⟩ := G.mem_nonSourceParityFinset_iff.mp hβ_mem
      have h₁ : Relation.TransGen G.arcStateDigraph.Adj α β :=
        (Relation.reflTransGen_iff_eq_or_transGen.mp
          ((G.reachable_another_state_iff hR1 hs hβα.symm).mpr
            ⟨hβ_par.symm, hβ_nsrc⟩)).resolve_left hβα
      have h₂ : Relation.TransGen G.arcStateDigraph.Adj β α :=
        (Relation.reflTransGen_iff_eq_or_transGen.mp
          ((G.reachable_another_state_iff hR1 hs hβα).mpr
            ⟨hβ_par, hnsrc⟩)).resolve_left hβα.symm
      exact h₁.trans h₂

private lemma reflTransGen_diagramArcDigraph_iff_state {G : KnotShadow s} {D D' : G.Diagram} :
    Relation.ReflTransGen G.diagramArcDigraph.Adj D D' ↔
      Relation.ReflTransGen G.arcStateDigraph.Adj
        (G.stateEquivDiagram.symm D) (G.stateEquivDiagram.symm D') := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ hadj ih => exact ih.tail ((G.diagramArcDigraph_adj _ _).mp hadj)
  · intro h
    have hlift : ∀ {α β : Fin s → ZMod 2}, Relation.ReflTransGen G.arcStateDigraph.Adj α β →
        Relation.ReflTransGen G.diagramArcDigraph.Adj
          (G.stateEquivDiagram α) (G.stateEquivDiagram β) := by
      intro α β hαβ
      induction hαβ with
      | refl => exact .refl
      | tail _ hxy ih =>
        refine ih.tail ((G.diagramArcDigraph_adj _ _).mpr ?_)
        rwa [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    simpa only [Equiv.apply_symm_apply] using hlift h

private lemma transGen_diagramArcDigraph_iff_state {G : KnotShadow s} {D D' : G.Diagram} :
    Relation.TransGen G.diagramArcDigraph.Adj D D' ↔
      Relation.TransGen G.arcStateDigraph.Adj
        (G.stateEquivDiagram.symm D) (G.stateEquivDiagram.symm D') := by
  constructor
  · intro h
    induction h with
    | single hadj => exact .single ((G.diagramArcDigraph_adj _ _).mp hadj)
    | tail _ hadj ih => exact ih.tail ((G.diagramArcDigraph_adj _ _).mp hadj)
  · intro h
    have hlift : ∀ {α β : Fin s → ZMod 2}, Relation.TransGen G.arcStateDigraph.Adj α β →
        Relation.TransGen G.diagramArcDigraph.Adj
          (G.stateEquivDiagram α) (G.stateEquivDiagram β) := by
      intro α β hαβ
      induction hαβ with
      | single hxy =>
        refine .single ((G.diagramArcDigraph_adj _ _).mpr ?_)
        rwa [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      | tail _ hxy ih =>
        refine ih.tail ((G.diagramArcDigraph_adj _ _).mpr ?_)
        rwa [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    simpa only [Equiv.apply_symm_apply] using hlift h

/-- Reflexive-transitive reachability of knot diagrams on an R1-reduced shadow $G$ with $s > 3$
crossings: $D$ transforms into $D'$ in zero or more arc crossing changes if and only if $D = D'$ or
$D$ and $D'$ share the same `diagramParity` and $D'$ is not a source diagram. -/
theorem reflTransGen_diagramArcDigraph_iff {G : KnotShadow s} (hR1 : G.IsR1Reduced) (hs : 3 < s)
    {D D' : G.Diagram} :
    Relation.ReflTransGen G.diagramArcDigraph.Adj D D' ↔
      D = D' ∨ (G.diagramParity D = G.diagramParity D' ∧ ¬ G.IsSourceDiagram D') := by
  rw [reflTransGen_diagramArcDigraph_iff_state, G.reflTransGen_arcStateDigraph_iff hR1 hs,
    G.stateEquivDiagram.symm.injective.eq_iff, ← G.diagramParity_def, ← G.diagramParity_def,
    ← G.isSourceDiagram_iff_state]

/-- **Reachability of knot diagrams**: on an R1-reduced classical knot shadow $G$ with $s > 3$
crossings, a diagram $D$ on $G$ can be transformed into another diagram $D' \ne D$ on $G$ by a
sequence of arc crossing changes if and only if $D$ and $D'$ have the same state parity and $D'$ is
not a source diagram. -/
theorem reachable_another_diagram_iff {G : KnotShadow s} (hR1 : G.IsR1Reduced) (hs : 3 < s)
    {D D' : G.Diagram} (hne : D ≠ D') :
    Relation.ReflTransGen G.diagramArcDigraph.Adj D D' ↔
      G.diagramParity D = G.diagramParity D' ∧ ¬ G.IsSourceDiagram D' := by
  rw [G.reflTransGen_diagramArcDigraph_iff hR1 hs, or_iff_right hne]

/-- Positive-length reachability of knot diagrams on an R1-reduced shadow $G$ with $s > 3$
crossings: $D$ transforms into $D'$ by one or more arc crossing changes if and only if $D$ and $D'$
have the same state parity and $D'$ is not a source diagram. -/
theorem transGen_diagramArcDigraph_iff {G : KnotShadow s} (hR1 : G.IsR1Reduced) (hs : 3 < s)
    {D D' : G.Diagram} :
    Relation.TransGen G.diagramArcDigraph.Adj D D' ↔
      G.diagramParity D = G.diagramParity D' ∧ ¬ G.IsSourceDiagram D' := by
  rw [transGen_diagramArcDigraph_iff_state, G.transGen_arcStateDigraph_iff hR1 hs,
    ← G.diagramParity_def, ← G.diagramParity_def, ← G.isSourceDiagram_iff_state]

end DiagramReachability

/-! ### Part 3: Weakly Connected Components -/

section WeakComponents
variable {s : ℕ}

/-- On an R1-reduced shadow $G$ with $s > 3$ crossings, two states lie in the same weakly connected
component of `G.arcStateDigraph` if and only if they have the same `stateParity`. -/
theorem toWCC_eq_iff_stateParity_eq {G : KnotShadow s} (hR1 : G.IsR1Reduced) (hs : 3 < s)
    {α β : Fin s → ZMod 2} :
    G.arcStateDigraph.toWCC α = G.arcStateDigraph.toWCC β ↔ stateParity α = stateParity β := by
  refine ⟨stateParity_eq_of_toWCC_eq, fun hpar ↦ ?_⟩
  obtain ⟨γ, hγ⟩ := G.nonempty_nonSourceParitySet hs (stateParity α)
  obtain ⟨hγ_par, hγ_nsrc⟩ := G.mem_nonSourceParitySet_iff.mp hγ
  have hαγ : Relation.ReflTransGen G.arcStateDigraph.Adj α γ :=
    (G.reflTransGen_arcStateDigraph_iff hR1 hs).mpr (.inr ⟨hγ_par.symm, hγ_nsrc⟩)
  have hβγ : Relation.ReflTransGen G.arcStateDigraph.Adj β γ :=
    (G.reflTransGen_arcStateDigraph_iff hR1 hs).mpr (.inr ⟨hpar.symm.trans hγ_par.symm, hγ_nsrc⟩)
  exact (Digraph.toWCC_eq_of_reflTransGen hαγ).trans (Digraph.toWCC_eq_of_reflTransGen hβγ).symm

/-- Canonical bijection between the weakly connected components of `G.arcStateDigraph` and
$\mathbb{Z}/2\mathbb{Z}$ induced by `stateParity`, for an R1-reduced shadow $G$ with $s > 3$
crossings. -/
noncomputable def wccEquivZModTwo {G : KnotShadow s} (hR1 : G.IsR1Reduced) (hs : 3 < s) :
    G.arcStateDigraph.WCC ≃ ZMod 2 where
  toFun W := W.lift stateParity fun _ _ p _ ↦
    stateParity_eq_of_toWCC_eq (SimpleGraph.ConnectedComponent.sound p.reachable)
  invFun ε := G.arcStateDigraph.toWCC (Pi.single ⟨0, by omega⟩ ε)
  left_inv W := W.ind fun α ↦
    (G.toWCC_eq_iff_stateParity_eq hR1 hs).mpr (stateParity_single _ _)
  right_inv ε := stateParity_single _ _

@[simp, grind =] theorem wccEquivZModTwo_toWCC {G : KnotShadow s} (hR1 : G.IsR1Reduced)
    (hs : 3 < s) (α : Fin s → ZMod 2) :
    G.wccEquivZModTwo hR1 hs (G.arcStateDigraph.toWCC α) = stateParity α := by rfl

/-- On an R1-reduced shadow $G$ with $s > 3$ crossings, `G.arcStateDigraph` has exactly $2$ weakly
connected components. -/
theorem card_wcc_arcStateDigraph {G : KnotShadow s} (hR1 : G.IsR1Reduced) (hs : 3 < s) :
    Fintype.card G.arcStateDigraph.WCC = 2 := by
  rw [Fintype.card_congr (G.wccEquivZModTwo hR1 hs), ZMod.card]

/-- The weakly connected component corresponding to $\varepsilon \in \mathbb{Z}/2\mathbb{Z}$ has
carrier $V_\varepsilon$. -/
@[simp] theorem carrier_wccEquivZModTwo_symm {G : KnotShadow s} (hR1 : G.IsR1Reduced) (hs : 3 < s)
    (ε : ZMod 2) :
    ((G.wccEquivZModTwo hR1 hs).symm ε).carrier = parityStates s ε := by
  ext α
  rw [Digraph.WCC.mem_carrier, (G.wccEquivZModTwo hR1 hs).eq_symm_apply,
    G.wccEquivZModTwo_toWCC, mem_parityStates_iff]

/-- Finite-set form of `carrier_wccEquivZModTwo_symm`: the weak component of parity $\varepsilon$
has finite vertex set `parityFinset s ε`. -/
@[simp] theorem finset_wccEquivZModTwo_symm {G : KnotShadow s} (hR1 : G.IsR1Reduced) (hs : 3 < s)
    (ε : ZMod 2) :
    ((G.wccEquivZModTwo hR1 hs).symm ε).finset = parityFinset s ε := by
  rw [← Finset.coe_inj, Digraph.WCC.coe_finset, G.carrier_wccEquivZModTwo_symm hR1 hs ε,
    coe_parityFinset]

/-- Each of the two weakly connected components of `G.arcStateDigraph` on an R1-reduced shadow $G$
with $s > 3$ crossings contains $2^{s-1}$ states. -/
theorem card_finset_wccEquivZModTwo_symm {G : KnotShadow s} (hR1 : G.IsR1Reduced) (hs : 3 < s)
    (ε : ZMod 2) :
    ((G.wccEquivZModTwo hR1 hs).symm ε).finset.card = 2 ^ (s - 1) := by
  rw [G.finset_wccEquivZModTwo_symm hR1 hs ε, card_parityFinset (by omega) ε]

end WeakComponents

/-! ### Part 4: Condensation Size, Sink Sizes, and Relative Source Parity -/

section CondensationSizeAndSourceParity
variable {s : ℕ}

/-- Explicit bijection between the strongly connected components of `G.arcStateDigraph` and
$(\mathbb{Z}/2\mathbb{Z}) \oplus S$, sending the two sink components `G.sinkSCC hR1 hs ε` to
`Sum.inl ε` and each singleton source component $\{\alpha\}$ to `Sum.inr ⟨α, hα⟩`. -/
noncomputable def sccEquivSumSources {G : KnotShadow s} (hR1 : G.IsR1Reduced) (hs : 3 < s) :
    G.arcStateDigraph.SCC ≃ ZMod 2 ⊕ G.sourceFinset where
  toFun C :=
    if h : C.carrier_nonempty.some ∈ G.sourceFinset then
      Sum.inr ⟨C.carrier_nonempty.some, h⟩
    else
      Sum.inl (stateParity C.carrier_nonempty.some)
  invFun := Sum.elim (G.sinkSCC hR1 hs) (fun α ↦ G.arcStateDigraph.toSCC α.val)
  left_inv C := by
    set v := C.carrier_nonempty.some
    have hv : G.arcStateDigraph.toSCC v = C := C.carrier_nonempty.some_mem
    dsimp only
    split_ifs with h
    · exact hv
    · have hnsrc : ¬ G.arcStateDigraph.IsSource v := mt G.mem_sourceFinset_iff.mpr h
      have hsink : G.arcStateDigraph.toSCC v = G.sinkSCC hR1 hs (stateParity v) :=
        (G.toSCC_eq_sinkSCC_iff hR1 hs).mpr (G.mem_nonSourceParitySet_iff.mpr ⟨rfl, hnsrc⟩)
      exact hsink.symm.trans hv
  right_inv := by
    rintro (ε | ⟨α, hα⟩)
    · dsimp only
      have hv : (G.sinkSCC hR1 hs ε).carrier_nonempty.some ∈ G.nonSourceParitySet ε := by
        rw [← G.carrier_sinkSCC hR1 hs ε]
        exact (G.sinkSCC hR1 hs ε).carrier_nonempty.some_mem
      obtain ⟨hpar, hnsrc⟩ := G.mem_nonSourceParitySet_iff.mp hv
      split_ifs with h
      · exact (hnsrc (G.mem_sourceFinset_iff.mp h)).elim
      · exact congrArg Sum.inl hpar
    · dsimp only
      have hsrc : G.arcStateDigraph.IsSource α := G.mem_sourceFinset_iff.mp hα
      have hv_eq : (G.arcStateDigraph.toSCC α).carrier_nonempty.some = α :=
        Set.mem_singleton_iff.mp
          (G.carrier_toSCC_of_isSource hsrc ▸
            (G.arcStateDigraph.toSCC α).carrier_nonempty.some_mem)
      split_ifs with h
      · exact congrArg Sum.inr (Subtype.ext hv_eq)
      · exact (h (hv_eq.symm ▸ hα)).elim

@[simp] theorem sccEquivSumSources_symm_inl {G : KnotShadow s} (hR1 : G.IsR1Reduced) (hs : 3 < s)
    (ε : ZMod 2) :
    (G.sccEquivSumSources hR1 hs).symm (Sum.inl ε) = G.sinkSCC hR1 hs ε := by rfl

@[simp] theorem sccEquivSumSources_symm_inr {G : KnotShadow s} (hR1 : G.IsR1Reduced) (hs : 3 < s)
    (α : G.sourceFinset) :
    (G.sccEquivSumSources hR1 hs).symm (Sum.inr α) = G.arcStateDigraph.toSCC α.val := by rfl

@[simp] theorem sccEquivSumSources_sinkSCC {G : KnotShadow s} (hR1 : G.IsR1Reduced) (hs : 3 < s)
    (ε : ZMod 2) :
    G.sccEquivSumSources hR1 hs (G.sinkSCC hR1 hs ε) = Sum.inl ε := by
  apply (G.sccEquivSumSources hR1 hs).symm.injective; simp

/-- Evaluation of `G.sccEquivSumSources hR1 hs` on the component of a source state. -/
theorem sccEquivSumSources_toSCC_of_mem_sourceFinset {G : KnotShadow s} (hR1 : G.IsR1Reduced)
    (hs : 3 < s) {α : Fin s → ZMod 2} (hα : α ∈ G.sourceFinset) :
    G.sccEquivSumSources hR1 hs (G.arcStateDigraph.toSCC α) = Sum.inr ⟨α, hα⟩ := by
  apply (G.sccEquivSumSources hR1 hs).symm.injective; simp

/-- On an R1-reduced shadow $G$ with $s > 3$ crossings, the condensation digraph $\mathrm{SC}(A_G)$
has $2 + |S|$ vertices, where $|S|$ is the number of source states. -/
theorem card_scc_arcStateDigraph {G : KnotShadow s} (hR1 : G.IsR1Reduced) (hs : 3 < s) :
    Fintype.card G.arcStateDigraph.SCC = 2 + G.sourceFinset.card := by
  rw [Fintype.card_congr (G.sccEquivSumSources hR1 hs), Fintype.card_sum, ZMod.card,
    Fintype.card_coe]

/-- On an R1-reduced shadow $G$ with $s > 3$ crossings, the sink component `G.sinkSCC hR1 hs ε` has
size $2^{s-1} - |S_\varepsilon|$. -/
theorem card_finset_sinkSCC {G : KnotShadow s} (hR1 : G.IsR1Reduced) (hs : 3 < s) (ε : ZMod 2) :
    (G.sinkSCC hR1 hs ε).finset.card = 2 ^ (s - 1) - (G.sourceParityFinset ε).card := by
  rw [G.finset_sinkSCC hR1 hs ε, G.card_nonSourceParityFinset (by omega) ε]

/-- Whenever two distinct source states $\alpha_1 \ne \alpha_2$ exist on $G$, they have the same
`stateParity` if and only if $s$ is even. -/
theorem stateParity_sources_eq_iff_even {G : KnotShadow s} {α₁ α₂ : Fin s → ZMod 2}
    (h₁ : α₁ ∈ G.sourceFinset) (h₂ : α₂ ∈ G.sourceFinset) (h₁₂ : α₁ ≠ α₂) :
    stateParity α₁ = stateParity α₂ ↔ Even s := by
  have hs : 0 < s :=
    Nat.pos_of_ne_zero fun hs0 ↦ h₁₂ (by subst hs0; exact Subsingleton.elim _ _)
  have hAlt₁ : G.IsAlternatingState α₁ :=
    G.isAlternatingState_of_isSource (G.mem_sourceFinset_iff.mp h₁)
  have hAlt₂ : G.IsAlternatingState α₂ :=
    G.isAlternatingState_of_isSource (G.mem_sourceFinset_iff.mp h₂)
  have hcomp : α₂ = α₁ + allOnesState s := by
    rcases (G.isAlternatingState_iff_eq_even_or_odd hs α₁).mp hAlt₁ with rfl | rfl <;>
      rcases (G.isAlternatingState_iff_eq_even_or_odd hs α₂).mp hAlt₂ with rfl | rfl
    · exact (h₁₂ rfl).elim
    · exact G.oddUnderAltState_def
    · rw [G.oddUnderAltState_def]
      ext i
      rw [Pi.add_apply, Pi.add_apply, allOnesState_apply]
      rcases zmod2_eq_zero_or_one'' (G.evenUnderAltState i) with hx | hx <;> rw [hx] <;> decide
    · exact (h₁₂ rfl).elim
  rw [hcomp, stateParity_add_allOnesState]
  have hzero : stateParity α₁ = stateParity α₁ + (s : ZMod 2) ↔ (s : ZMod 2) = 0 :=
    ⟨fun h ↦ add_left_cancel (by simpa only [add_zero] using h.symm),
      fun h ↦ by rw [h, add_zero]⟩
  rw [hzero, natCast_zmod2_eq_zero_iff_even]

/-- Whenever two distinct source states $\alpha_1 \ne \alpha_2$ exist on $G$, they have opposite
`stateParity` if and only if $s$ is odd. -/
theorem stateParity_sources_ne_iff_odd {G : KnotShadow s} {α₁ α₂ : Fin s → ZMod 2}
    (h₁ : α₁ ∈ G.sourceFinset) (h₂ : α₂ ∈ G.sourceFinset) (h₁₂ : α₁ ≠ α₂) :
    stateParity α₁ ≠ stateParity α₂ ↔ Odd s := by
  rw [ne_eq, G.stateParity_sources_eq_iff_even h₁ h₂ h₁₂, Nat.not_even_iff_odd]

end CondensationSizeAndSourceParity

end KnotShadow
end Papers.arxiv_2608_07319
