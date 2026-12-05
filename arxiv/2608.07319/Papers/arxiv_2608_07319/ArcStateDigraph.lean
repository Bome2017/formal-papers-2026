module

public import PaperLib.Combinatorics.Digraph.Basic
public import Papers.arxiv_2608_07319.MarkedWordAndCyclicArcs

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
# Arc Crossing Changes, the State Digraph $A_G$, Outdegree $s$, and Encoding Invariance

This module formalizes Cericola's arc crossing change $\alpha \mapsto \alpha + e_i + e_j$, the
arc-crossing state digraph $A_G$ on $(\mathbb{Z}/2\mathbb{Z})^s$ and its diagram-level counterpart
on `G.Diagram`, the exact outdegree formula $\deg^+(\alpha) = s$ for $s \ge 3$, invariance of
$A_G$ up to digraph isomorphism under coordinate offset (checkerboard vs. first/second-occurrence
conventions), crossing relabeling, cyclic basepoint rotation, and orientation reversal, and the
$4$-crossing figure-eight knot shadow `KnotShadow.figureEight` from Subsection 2.2 of Bo Chen,
Jinbo Geng, and Zerui Wu, *Reachability under Arc Crossing Changes* (`arXiv:2608.07319`,
`reachability_under_arc_crossing_changes.tex`).

## Main declarations

* `Papers.arxiv_2608_07319.arcChangeState`: binary state transition
  $\alpha^{ij} = \alpha + e_i + e_j$.
* `Papers.arxiv_2608_07319.KnotShadow.selectedSet_arcChangeState`: explicit update formula for
  $\mathrm{Sel}(\alpha^{ij})$.
* `Papers.arxiv_2608_07319.KnotShadow.arcStateDigraph`,
  `Papers.arxiv_2608_07319.KnotShadow.isLoopless_arcStateDigraph`,
  `Papers.arxiv_2608_07319.KnotShadow.outDegree_arcStateDigraph`: the state digraph $A_G$,
  looplessness, and uniform outdegree $s$ for $3 \le s$.
* `Papers.arxiv_2608_07319.KnotShadow.diagramArcDigraph`,
  `Papers.arxiv_2608_07319.KnotShadow.arcStateDigraphIsoDiagram`: diagram-level digraph on
  `G.Diagram` and canonical isomorphism with $A_G$.
* `Papers.arxiv_2608_07319.KnotShadow.offsetArcStateDigraphIso`,
  `Papers.arxiv_2608_07319.KnotShadow.relabelArcStateDigraphIso`,
  `Papers.arxiv_2608_07319.KnotShadow.rotateBasepointArcStateDigraphIso`,
  `Papers.arxiv_2608_07319.KnotShadow.reverseArcStateDigraphIso`: invariance of $A_G$ up to
  digraph isomorphism under coordinate convention changes, relabeling, basepoint rotation, and
  reversal.
* `Papers.arxiv_2608_07319.KnotShadow.figureEight`,
  `Papers.arxiv_2608_07319.KnotShadow.isR1Reduced_figureEight`,
  `Papers.arxiv_2608_07319.KnotShadow.figureEight_adj_example`: the $4$-crossing figure-eight
  shadow $W = 01231032$ and the arc-change transition $(0,1,0,1) \to (0,0,1,1)$.

## Source correspondence

* `reachability_under_arc_crossing_changes.tex`
  (lines 278–410):
  * `\label{def:arc-change}`, `\label{eq:move}` (lines 278–290): `arcChangeState`,
    `KnotShadow.selectedSet_arcChangeState`.
  * `\label{def:AG}` (lines 291–300, 330–331): `KnotShadow.arcStateDigraph`,
    `KnotShadow.isLoopless_arcStateDigraph`, `KnotShadow.outDegree_arcStateDigraph`,
    `KnotShadow.diagramArcDigraph`, `KnotShadow.arcStateDigraphIsoDiagram`.
  * `\label{rem:checkerboard}`, `\label{prop:encoding}` (lines 302–326):
    `KnotShadow.selectedSetWithOffset`, `KnotShadow.offsetArcStateDigraph`,
    `KnotShadow.offsetArcStateDigraphIso`, `KnotShadow.relabel`,
    `KnotShadow.relabelArcStateDigraphIso`, `KnotShadow.rotateBasepoint`,
    `KnotShadow.rotateBasepointArcStateDigraphIso`, `KnotShadow.reverse`,
    `KnotShadow.reverseArcStateDigraphIso`.
  * `\label{fig:occurrence-encoding}` (lines 341–410): `KnotShadow.figureEight`,
    `KnotShadow.isR1Reduced_figureEight`, `KnotShadow.figureEight_adj_example`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_07319

open TauCeti

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide
private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by revert x; decide
private lemma pi_zmod2_add_self {s : ℕ} (τ : Fin s → ZMod 2) : τ + τ = 0 :=
  funext fun i ↦ zmod2_add_self (τ i)
private lemma pi_zmod2_add_cancel_right {s : ℕ} (β τ : Fin s → ZMod 2) : β + τ + τ = β := by
  rw [add_assoc, pi_zmod2_add_self, add_zero]

section ArcChangeState
variable {s : ℕ}

/-- Binary state transition $\alpha^{ij} = \alpha + e_i + e_j$ switching crossings `i` and `j`. -/
@[expose] def arcChangeState (α : Fin s → ZMod 2) (i j : Fin s) : Fin s → ZMod 2 :=
  α + Pi.single i 1 + Pi.single j 1
theorem arcChangeState_def (α : Fin s → ZMod 2) (i j : Fin s) :
    arcChangeState α i j = α + Pi.single i 1 + Pi.single j 1 := by rfl

theorem arcChangeState_comm (α : Fin s → ZMod 2) (i j : Fin s) :
    arcChangeState α i j = arcChangeState α j i := by
  rw [arcChangeState_def, arcChangeState_def]; abel

@[simp, grind =] theorem arcChangeState_self (α : Fin s → ZMod 2) (i : Fin s) :
    arcChangeState α i i = α := by
  rw [arcChangeState_def, add_assoc, ← Pi.single_add, zmod2_add_self, Pi.single_zero, add_zero]

@[simp, grind =] theorem arcChangeState_arcChangeState (α : Fin s → ZMod 2) (i j : Fin s) :
    arcChangeState (arcChangeState α i j) i j = α := by
  have h : arcChangeState (arcChangeState α i j) i j =
      arcChangeState (arcChangeState α i i) j j := by simp only [arcChangeState_def]; abel
  rw [h, arcChangeState_self, arcChangeState_self]

/-- `arcChangeState · i j` is an involution on binary states. -/
theorem arcChangeState_involutive (i j : Fin s) :
    Function.Involutive (fun α : Fin s → ZMod 2 ↦ arcChangeState α i j) :=
  fun α ↦ arcChangeState_arcChangeState α i j

@[simp] theorem arcChangeState_apply (α : Fin s → ZMod 2) (i j k : Fin s) :
    arcChangeState α i j k = α k + (if k = i then 1 else 0) + (if k = j then 1 else 0) := by
  simp [arcChangeState_def, Pi.single_apply]

@[simp] theorem arcChangeState_eq_self_iff {α : Fin s → ZMod 2} {i j : Fin s} :
    arcChangeState α i j = α ↔ i = j := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ arcChangeState_self α i⟩
  by_contra hij; have hi := congrFun h i
  simp only [arcChangeState_apply, ↓reduceIte, hij, add_zero] at hi
  rcases zmod2_eq_zero_or_one (α i) with hx | hx <;> rw [hx] at hi <;> exact absurd hi (by decide)

/-- For distinct pairs `i₁ ≠ j₁` and `i₂ ≠ j₂`, `arcChangeState α i₁ j₁ = arcChangeState α i₂ j₂`
holds iff `{i₁, j₁} = {i₂, j₂}`. -/
theorem arcChangeState_eq_arcChangeState_iff {α : Fin s → ZMod 2} {i₁ j₁ i₂ j₂ : Fin s}
    (h₁ : i₁ ≠ j₁) (h₂ : i₂ ≠ j₂) :
    arcChangeState α i₁ j₁ = arcChangeState α i₂ j₂ ↔
      ({i₁, j₁} : Finset (Fin s)) = {i₂, j₂} := by
  have hmem (a b k : Fin s) (hab : a ≠ b) :
      arcChangeState α a b k ≠ α k ↔ k ∈ ({a, b} : Finset (Fin s)) := by
    rw [arcChangeState_apply, Finset.mem_insert, Finset.mem_singleton]
    by_cases hka : k = a
    · subst hka; simp only [↓reduceIte, hab, add_zero, true_or, iff_true]
      rcases zmod2_eq_zero_or_one (α k) with hx | hx <;> rw [hx] <;> decide
    · by_cases hkb : k = b
      · subst hkb; simp only [hka, ↓reduceIte, add_zero, or_true, iff_true]
        rcases zmod2_eq_zero_or_one (α k) with hx | hx <;> rw [hx] <;> decide
      · simp [hka, hkb]
  refine ⟨fun h ↦ by ext k; rw [← hmem i₁ j₁ k h₁, ← hmem i₂ j₂ k h₂, h], fun hpair ↦ ?_⟩
  have hi₁ : i₁ ∈ ({i₂, j₂} : Finset (Fin s)) := by rw [← hpair]; simp
  have hj₁ : j₁ ∈ ({i₂, j₂} : Finset (Fin s)) := by rw [← hpair]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi₁ hj₁
  rcases hi₁ with rfl | rfl <;> rcases hj₁ with rfl | rfl
  exacts [(h₁ rfl).elim, rfl, arcChangeState_comm α _ _, (h₁ rfl).elim]

/-- Ordered-pair injectivity of `arcChangeState α` when `i₁ < j₁` and `i₂ < j₂`. -/
theorem arcChangeState_injective_of_lt {α : Fin s → ZMod 2} {i₁ j₁ i₂ j₂ : Fin s}
    (h₁ : i₁ < j₁) (h₂ : i₂ < j₂)
    (heq : arcChangeState α i₁ j₁ = arcChangeState α i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  have hpair := (arcChangeState_eq_arcChangeState_iff h₁.ne h₂.ne).mp heq
  have hi₁ : i₁ ∈ ({i₂, j₂} : Finset (Fin s)) := by rw [← hpair]; simp
  have hj₁ : j₁ ∈ ({i₂, j₂} : Finset (Fin s)) := by rw [← hpair]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi₁ hj₁
  rcases hi₁ with rfl | rfl <;> rcases hj₁ with rfl | rfl
  exacts [(h₁.ne rfl).elim, ⟨rfl, rfl⟩, (lt_asymm h₁ h₂).elim, (h₁.ne rfl).elim]

/-- Adding a constant binary offset `τ` commutes with `arcChangeState`. -/
theorem arcChangeState_add_right (β τ : Fin s → ZMod 2) (i j : Fin s) :
    arcChangeState (β + τ) i j = arcChangeState β i j + τ := by
  simp only [arcChangeState_def]; abel

end ArcChangeState

namespace KnotShadow
section ArcStateDigraph
variable {s : ℕ} (G : KnotShadow s)

/-- Explicit formula for $\mathrm{Sel}(\alpha^{ij})$ when $i \ne j$. -/
theorem selectedSet_arcChangeState (α : Fin s → ZMod 2) {i j : Fin s} (hij : i ≠ j) :
    G.selectedSet (arcChangeState α i j) =
      (G.selectedSet α \ {G.underOcc α i, G.underOcc α j}) ∪
        {G.overOcc α i, G.overOcc α j} := by
  ext r; rw [mem_selectedSet_iff, Finset.mem_union, Finset.mem_sdiff, mem_selectedSet_iff,
    Finset.mem_insert, Finset.mem_singleton, Finset.mem_insert, Finset.mem_singleton,
    arcChangeState_def]
  set k := G.word r
  by_cases hki : k = i
  · subst hki; rw [underOcc_add_single_of_ne G _ hij, underOcc_add_single_self]
    rcases (G.word_eq_iff_eq_underOcc_or_overOcc α r k).mp rfl with hr | hr <;> rw [hr] <;>
      simp [hij]
  · by_cases hkj : k = j
    · subst hkj; rw [underOcc_add_single_self, overOcc_add_single_of_ne G _ hki]
      rcases (G.word_eq_iff_eq_underOcc_or_overOcc α r k).mp rfl with hr | hr <;> rw [hr] <;>
        simp [hki]
    · rw [underOcc_add_single_of_ne G _ hkj, underOcc_add_single_of_ne G _ hki]
      refine ⟨fun hr ↦ Or.inl ⟨hr, by rw [hr]; simp [hki, hkj]⟩, fun h ↦ h.elim And.left ?_⟩
      rintro (hr | hr)
      exacts [(hki (by rw [← G.word_overOcc α i, ← hr])).elim,
        (hkj (by rw [← G.word_overOcc α j, ← hr])).elim]

/-- The **arc-crossing state digraph** $A_G$ on $(\mathbb{Z}/2\mathbb{Z})^s$. -/
def arcStateDigraph : Digraph (Fin s → ZMod 2) where
  Adj α α' := ∃ u v : Fin (2 * s), u ≠ v ∧ IsCyclicArc (G.selectedSet α) u v ∧
    α' = arcChangeState α (G.word u) (G.word v)
theorem arcStateDigraph_def : G.arcStateDigraph =
      ⟨fun α α' ↦ ∃ u v : Fin (2 * s), u ≠ v ∧ IsCyclicArc (G.selectedSet α) u v ∧
        α' = arcChangeState α (G.word u) (G.word v)⟩ := by rfl
@[simp, grind =] theorem arcStateDigraph_adj (α α' : Fin s → ZMod 2) : G.arcStateDigraph.Adj α α' ↔
      ∃ u v : Fin (2 * s), u ≠ v ∧ IsCyclicArc (G.selectedSet α) u v ∧
        α' = arcChangeState α (G.word u) (G.word v) := by rfl

/-- Computable decidability of adjacency in `G.arcStateDigraph`. -/
instance instDecidableRelArcStateDigraphAdj : DecidableRel G.arcStateDigraph.Adj :=
  fun α α' ↦ decidable_of_iff
    (∃ u v : Fin (2 * s), u ≠ v ∧
      IsCyclicArc (Finset.univ.filter fun r ↦ (G.diagram α).over r = false) u v ∧
      α' = arcChangeState α (G.word u) (G.word v))
    (by
      have hsel : G.selectedSet α = Finset.univ.filter fun r ↦ (G.diagram α).over r = false := by
        ext r; simp [mem_selectedSet_iff_over_eq_false]
      rw [arcStateDigraph_adj, hsel])

/-- When `2 ≤ s`, `u ≠ v` is automatic for every cyclic arc `(u, v)` of `G.selectedSet α`. -/
theorem arcStateDigraph_adj_of_two_le (hs : 2 ≤ s) (α α' : Fin s → ZMod 2) :
    G.arcStateDigraph.Adj α α' ↔
      ∃ u v : Fin (2 * s), IsCyclicArc (G.selectedSet α) u v ∧
        α' = arcChangeState α (G.word u) (G.word v) := by
  rw [arcStateDigraph_adj]
  have hcard : 2 ≤ (G.selectedSet α).card := by rw [G.card_selectedSet α]; exact hs
  exact exists_congr fun u ↦ exists_congr fun v ↦
    ⟨fun ⟨_, harc, hα'⟩ ↦ ⟨harc, hα'⟩, fun ⟨harc, hα'⟩ ↦ ⟨harc.ne_of_two_le_card hcard, harc, hα'⟩⟩

/-- The arc-crossing state digraph `G.arcStateDigraph` has no self-loops. -/
theorem isLoopless_arcStateDigraph : G.arcStateDigraph.IsLoopless := by
  intro α ⟨u, v, huv, harc, hα⟩
  exact (fun h ↦ huv (G.word_injOn_selectedSet α harc.left_mem harc.right_mem h))
    (arcChangeState_eq_self_iff.mp hα.symm)

/-- When `3 ≤ s`, every binary state `α` in `G.arcStateDigraph` has exact outdegree `s`. -/
theorem outDegree_arcStateDigraph (hs : 3 ≤ s) (α : Fin s → ZMod 2) :
    G.arcStateDigraph.outDegree α = s := by
  rw [Digraph.outDegree_eq_card_filter]
  let S := G.selectedSet α
  have hcardS : S.card = s := G.card_selectedSet α
  have hcard2 : 2 ≤ S.card := by omega
  let succ (u : Fin (2 * s)) : Fin (2 * s) :=
    if hu : u ∈ S then (existsUnique_isCyclicArc_right hu).choose else u
  have hsucc_arc {u : Fin (2 * s)} (hu : u ∈ S) : IsCyclicArc S u (succ u) := by
    dsimp only [succ]; simp only [hu, ↓reduceDIte]
    exact (existsUnique_isCyclicArc_right hu).choose_spec.1
  let f (u : Fin (2 * s)) : Fin s → ZMod 2 := arcChangeState α (G.word u) (G.word (succ u))
  have hfilt : (Finset.univ.filter fun α' ↦ G.arcStateDigraph.Adj α α') = S.image f := by
    ext α'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, arcStateDigraph_adj]
    refine ⟨fun ⟨u, v, _, harc, hα'⟩ ↦ ?_, fun ⟨u, hu, hfu⟩ ↦
      ⟨u, succ u, (hsucc_arc hu).ne_of_two_le_card hcard2, hsucc_arc hu, hfu.symm⟩⟩
    have hv : v = succ u := harc.eq_of_left (hsucc_arc harc.left_mem)
    exact ⟨u, harc.left_mem, by dsimp only [f]; rw [← hv, ← hα']⟩
  have hinj : Set.InjOn f S := by
    intro u₁ hu₁ u₂ hu₂ hf; rw [Finset.mem_coe] at hu₁ hu₂
    have harc₁ := hsucc_arc hu₁; have harc₂ := hsucc_arc hu₂
    have hw₁ : G.word u₁ ≠ G.word (succ u₁) := fun h ↦
      harc₁.ne_of_two_le_card hcard2 (G.word_injOn_selectedSet α hu₁ harc₁.right_mem h)
    have hw₂ : G.word u₂ ≠ G.word (succ u₂) := fun h ↦
      harc₂.ne_of_two_le_card hcard2 (G.word_injOn_selectedSet α hu₂ harc₂.right_mem h)
    have hpair_w := (arcChangeState_eq_arcChangeState_iff hw₁ hw₂).mp hf
    have hu₁_mem : G.word u₁ ∈ ({G.word u₂, G.word (succ u₂)} : Finset (Fin s)) := by
      rw [← hpair_w]; simp
    have hu₂_mem : G.word u₂ ∈ ({G.word u₁, G.word (succ u₁)} : Finset (Fin s)) := by
      rw [hpair_w]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu₁_mem hu₂_mem
    by_contra hu12
    have hu₁_eq : u₁ = succ u₂ := hu₁_mem.elim
      (fun h ↦ (hu12 (G.word_injOn_selectedSet α hu₁ hu₂ h)).elim)
      (fun h ↦ G.word_injOn_selectedSet α hu₁ harc₂.right_mem h)
    have hu₂_eq : u₂ = succ u₁ := hu₂_mem.elim
      (fun h ↦ (hu12 (G.word_injOn_selectedSet α hu₁ hu₂ h.symm)).elim)
      (fun h ↦ G.word_injOn_selectedSet α hu₂ harc₁.right_mem h)
    rw [← hu₂_eq] at harc₁; rw [← hu₁_eq] at harc₂
    have hdisj : Disjoint S (Finset.univ \ {u₁, u₂}) := by
      rw [← openCyclicInterval_union_symm hu12]
      exact Finset.disjoint_union_right.mpr ⟨harc₁.disjoint, harc₂.disjoint⟩
    have hsub : S ⊆ {u₁, u₂} := fun x hxS ↦ by
      by_contra hx
      exact Finset.disjoint_left.mp hdisj hxS (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩)
    have hle : S.card ≤ 2 := (Finset.card_le_card hsub).trans (Finset.card_insert_le u₁ {u₂})
    omega
  rw [hfilt, Finset.card_image_of_injOn hinj, hcardS]

/-- Diagram-level arc-crossing digraph on `G.Diagram`. -/
def diagramArcDigraph : Digraph G.Diagram where
  Adj D D' := G.arcStateDigraph.Adj (G.stateEquivDiagram.symm D) (G.stateEquivDiagram.symm D')
theorem diagramArcDigraph_def : G.diagramArcDigraph =
      ⟨fun D D' ↦
        G.arcStateDigraph.Adj (G.stateEquivDiagram.symm D) (G.stateEquivDiagram.symm D')⟩ := by rfl
@[simp, grind =] theorem diagramArcDigraph_adj (D D' : G.Diagram) : G.diagramArcDigraph.Adj D D' ↔
      G.arcStateDigraph.Adj (G.stateEquivDiagram.symm D) (G.stateEquivDiagram.symm D') := by rfl

/-- Canonical digraph isomorphism between `G.arcStateDigraph` and `G.diagramArcDigraph`. -/
def arcStateDigraphIsoDiagram : G.arcStateDigraph.Iso G.diagramArcDigraph where
  toEquiv := G.stateEquivDiagram
  map_rel_iff' := by intro α α'; simp
@[simp] theorem arcStateDigraphIsoDiagram_apply (α : Fin s → ZMod 2) :
    G.arcStateDigraphIsoDiagram α = G.stateEquivDiagram α := by rfl
@[simp] theorem arcStateDigraphIsoDiagram_symm_apply (D : G.Diagram) :
    G.arcStateDigraphIsoDiagram.symm D = G.stateEquivDiagram.symm D := by rfl

end ArcStateDigraph

section EncodingInvariance
variable {s : ℕ} (G : KnotShadow s)

/-- Selected undercrossing set under coordinate offset `τ : Fin s → ZMod 2`. -/
noncomputable def selectedSetWithOffset (τ β : Fin s → ZMod 2) : Finset (Fin (2 * s)) :=
  G.selectedSet (β + τ)
theorem selectedSetWithOffset_def (τ β : Fin s → ZMod 2) :
    G.selectedSetWithOffset τ β = G.selectedSet (β + τ) := by rfl
@[simp, grind =] theorem selectedSetWithOffset_apply (τ β : Fin s → ZMod 2) :
    G.selectedSetWithOffset τ β = G.selectedSet (β + τ) := by rfl

/-- Arc-crossing state digraph in coordinates offset by `τ : Fin s → ZMod 2`. -/
def offsetArcStateDigraph (τ : Fin s → ZMod 2) : Digraph (Fin s → ZMod 2) where
  Adj β β' := ∃ u v : Fin (2 * s), u ≠ v ∧ IsCyclicArc (G.selectedSetWithOffset τ β) u v ∧
    β' = arcChangeState β (G.word u) (G.word v)
theorem offsetArcStateDigraph_def (τ : Fin s → ZMod 2) : G.offsetArcStateDigraph τ =
      ⟨fun β β' ↦ ∃ u v : Fin (2 * s), u ≠ v ∧ IsCyclicArc (G.selectedSetWithOffset τ β) u v ∧
        β' = arcChangeState β (G.word u) (G.word v)⟩ := by rfl
@[simp, grind =] theorem offsetArcStateDigraph_adj (τ β β' : Fin s → ZMod 2) :
    (G.offsetArcStateDigraph τ).Adj β β' ↔
      ∃ u v : Fin (2 * s), u ≠ v ∧ IsCyclicArc (G.selectedSetWithOffset τ β) u v ∧
        β' = arcChangeState β (G.word u) (G.word v) := by rfl

/-- Affine translation `β ↦ β + τ` is a digraph isomorphism from `G.offsetArcStateDigraph τ` onto
`G.arcStateDigraph`. -/
def offsetArcStateDigraphIso (τ : Fin s → ZMod 2) :
    (G.offsetArcStateDigraph τ).Iso G.arcStateDigraph where
  toEquiv :=
    { toFun := fun β ↦ β + τ, invFun := fun α ↦ α + τ
      left_inv := fun β ↦ pi_zmod2_add_cancel_right β τ
      right_inv := fun α ↦ pi_zmod2_add_cancel_right α τ }
  map_rel_iff' := by
    intro β β'; simp only [Equiv.coe_fn_mk, arcStateDigraph_adj, offsetArcStateDigraph_adj,
      selectedSetWithOffset_apply, arcChangeState_add_right]
    exact exists_congr fun u ↦ exists_congr fun v ↦ and_congr_right fun _ ↦
      and_congr_right fun _ ↦ add_left_inj τ
@[simp] theorem offsetArcStateDigraphIso_apply (τ β : Fin s → ZMod 2) :
    G.offsetArcStateDigraphIso τ β = β + τ := by rfl
@[simp] theorem offsetArcStateDigraphIso_symm_apply (τ α : Fin s → ZMod 2) :
    (G.offsetArcStateDigraphIso τ).symm α = α + τ := by rfl

private lemma relabel_base_eq (σ : Equiv.Perm (Fin s)) :
    BasedOrientedGaussCode.mk (σ ∘ G.word) (fun r ↦ decide (G.partner.val r < r))
        (G.baseSign ∘ σ.symm) G.partner (fun r r' ↦ by simp [G.word_eq_iff])
        (fun r ↦ by
          simp only [PerfectMatching.apply_apply]
          rcases lt_or_gt_of_ne (G.partner.apply_ne r) with h | h <;> simp [h, not_lt_of_gt h]) =
      G.baseDiagram.relabel σ :=
  BasedOrientedGaussCode.ext (by ext r; simp) (by ext r; simp) (by ext i; simp)

/-- Relabel the crossing indices of `G` by `σ : Equiv.Perm (Fin s)`. -/
def relabel (σ : Equiv.Perm (Fin s)) : KnotShadow s where
  word := σ ∘ G.word
  partner := G.partner
  baseSign := G.baseSign ∘ σ.symm
  word_eq_iff r r' := by simp [G.word_eq_iff]
  isPlanar_base := by
    rw [relabel_base_eq G σ, G.baseDiagram.isPlanar_relabel_iff σ]; exact G.isPlanar_baseDiagram
theorem relabel_def (σ : Equiv.Perm (Fin s)) : G.relabel σ =
      ⟨σ ∘ G.word, G.partner, G.baseSign ∘ σ.symm, fun r r' ↦ by simp [G.word_eq_iff],
        by rw [relabel_base_eq G σ, G.baseDiagram.isPlanar_relabel_iff σ]
           exact G.isPlanar_baseDiagram⟩ := by rfl
@[simp, grind =] theorem relabel_word (σ : Equiv.Perm (Fin s)) (r : Fin (2 * s)) :
    (G.relabel σ).word r = σ (G.word r) := by rfl
@[simp, grind =] theorem relabel_partner (σ : Equiv.Perm (Fin s)) :
    (G.relabel σ).partner = G.partner := by rfl
@[simp, grind =] theorem relabel_baseSign (σ : Equiv.Perm (Fin s)) (i : Fin s) :
    (G.relabel σ).baseSign i = G.baseSign (σ.symm i) := by rfl
@[simp, grind =] theorem relabel_baseDiagram (σ : Equiv.Perm (Fin s)) :
    (G.relabel σ).baseDiagram = G.baseDiagram.relabel σ := by
  rw [baseDiagram_def]; exact relabel_base_eq G σ
@[simp] theorem firstOcc_relabel (σ : Equiv.Perm (Fin s)) (i : Fin s) :
    (G.relabel σ).firstOcc i = G.firstOcc (σ.symm i) := by
  rw [firstOcc_def, relabel_baseDiagram, BasedOrientedGaussCode.firstVisit_relabel, firstOcc_def]
@[simp] theorem secondOcc_relabel (σ : Equiv.Perm (Fin s)) (i : Fin s) :
    (G.relabel σ).secondOcc i = G.secondOcc (σ.symm i) := by
  rw [secondOcc_def, relabel_baseDiagram, BasedOrientedGaussCode.secondVisit_relabel, secondOcc_def]
@[simp] theorem selectedSet_relabel (σ : Equiv.Perm (Fin s)) (β : Fin s → ZMod 2) :
    (G.relabel σ).selectedSet β = G.selectedSet (β ∘ σ) := by
  ext r; rw [mem_selectedSet_iff, mem_selectedSet_iff, relabel_word, underOcc_def, underOcc_def,
    firstOcc_relabel, secondOcc_relabel, σ.symm_apply_apply, Function.comp_apply]

/-- Coordinate permutation `β ↦ β ∘ σ` is a digraph isomorphism from `(G.relabel σ).arcStateDigraph`
onto `G.arcStateDigraph`. -/
def relabelArcStateDigraphIso (σ : Equiv.Perm (Fin s)) :
    (G.relabel σ).arcStateDigraph.Iso G.arcStateDigraph where
  toEquiv :=
    { toFun := fun β ↦ β ∘ σ, invFun := fun α ↦ α ∘ σ.symm
      left_inv := fun β ↦ funext fun i ↦ by simp
      right_inv := fun α ↦ funext fun i ↦ by simp }
  map_rel_iff' := by
    intro β β'; simp only [Equiv.coe_fn_mk, arcStateDigraph_adj, selectedSet_relabel, relabel_word]
    refine exists_congr fun u ↦ exists_congr fun v ↦ and_congr_right fun _ ↦
      and_congr_right fun _ ↦ ⟨fun h ↦ funext fun k ↦ ?_, fun h ↦ funext fun k ↦ ?_⟩
    · have hk := congrFun h (σ.symm k)
      simpa [Function.comp_apply, arcChangeState_apply, σ.symm_apply_eq] using hk
    · have hk := congrFun h (σ k)
      simpa [Function.comp_apply, arcChangeState_apply, σ.injective.eq_iff] using hk
@[simp] theorem relabelArcStateDigraphIso_apply (σ : Equiv.Perm (Fin s)) (β : Fin s → ZMod 2) :
    G.relabelArcStateDigraphIso σ β = β ∘ σ := by rfl
@[simp] theorem relabelArcStateDigraphIso_symm_apply (σ : Equiv.Perm (Fin s)) (α : Fin s → ZMod 2) :
    (G.relabelArcStateDigraphIso σ).symm α = α ∘ σ.symm := by rfl

/-- Cyclically rotate the basepoint of `G` forward by one occurrence position along $S^1$. -/
noncomputable def rotateBasepoint : KnotShadow s :=
  toKnotShadow (BasedOrientedGaussCode.rotateBasepoint s G.baseDiagram)
    ((G.baseDiagram.isPlanar_rotateBasepoint_iff).mpr G.isPlanar_baseDiagram)
theorem rotateBasepoint_def :
    G.rotateBasepoint = toKnotShadow (BasedOrientedGaussCode.rotateBasepoint s G.baseDiagram)
      ((G.baseDiagram.isPlanar_rotateBasepoint_iff).mpr G.isPlanar_baseDiagram) := by rfl
@[simp, grind =] theorem rotateBasepoint_word (r : Fin (2 * s)) :
    G.rotateBasepoint.word r = G.word (finRotate (2 * s) r) := by
  rw [rotateBasepoint_def, toKnotShadow_word,
    BasedOrientedGaussCode.visit_rotateBasepoint, baseDiagram_visit]
@[simp, grind =] theorem rotateBasepoint_partner :
    G.rotateBasepoint.partner = PerfectMatching.congr (finRotate (2 * s)).symm G.partner := by
  rw [rotateBasepoint_def, toKnotShadow_partner,
    BasedOrientedGaussCode.partner_rotateBasepoint, baseDiagram_partner]
private noncomputable def rotateBasepointOffset : Fin s → ZMod 2 :=
  fun i ↦ if (BasedOrientedGaussCode.rotateBasepoint s G.baseDiagram).over
      ((BasedOrientedGaussCode.rotateBasepoint s G.baseDiagram).firstVisit i) then 1 else 0
private lemma selectedSet_rotateBasepoint (β : Fin s → ZMod 2) : G.rotateBasepoint.selectedSet β =
      (G.selectedSet (β + rotateBasepointOffset G)).map (finRotate (2 * s)).symm.toEmbedding := by
  let D₀ := BasedOrientedGaussCode.rotateBasepoint s G.baseDiagram
  have hτ : G.rotateBasepoint.diagram (rotateBasepointOffset G) = D₀ :=
    diagram_toKnotShadow_eq_self D₀
      ((G.baseDiagram.isPlanar_rotateBasepoint_iff).mpr G.isPlanar_baseDiagram)
  have hdiag : G.rotateBasepoint.diagram β =
      D₀.switchCrossings (Finset.univ.filter fun i ↦ (β + rotateBasepointOffset G) i = 1) := by
    have hsplit : β = rotateBasepointOffset G + (β + rotateBasepointOffset G) := by
      rw [add_comm (rotateBasepointOffset G), pi_zmod2_add_cancel_right]
    conv_lhs => rw [hsplit]; rw [G.rotateBasepoint.diagram_add, hτ]
  ext r; rw [mem_selectedSet_iff_over_eq_false, Finset.mem_map_equiv, Equiv.symm_symm,
    mem_selectedSet_iff_over_eq_false, hdiag, BasedOrientedGaussCode.over_switchCrossings,
    diagram_def, BasedOrientedGaussCode.over_switchCrossings]
  simp only [D₀, BasedOrientedGaussCode.visit_rotateBasepoint,
    BasedOrientedGaussCode.over_rotateBasepoint, baseDiagram_visit, baseDiagram_over]

/-- Digraph isomorphism between `G.rotateBasepoint.arcStateDigraph` and `G.arcStateDigraph`. -/
noncomputable def rotateBasepointArcStateDigraphIso :
    G.rotateBasepoint.arcStateDigraph.Iso G.arcStateDigraph where
  toEquiv := (G.offsetArcStateDigraphIso (rotateBasepointOffset G)).toEquiv
  map_rel_iff' := by
    intro β β'
    refine (G.offsetArcStateDigraphIso (rotateBasepointOffset G)).map_rel_iff'.trans ?_
    simp only [offsetArcStateDigraph_adj, selectedSetWithOffset_apply, arcStateDigraph_adj,
      selectedSet_rotateBasepoint]
    refine ⟨fun ⟨u, v, hne, harc, hβ'⟩ ↦ ⟨(finRotate (2 * s)).symm u, (finRotate (2 * s)).symm v,
      (finRotate (2 * s)).symm.injective.ne hne,
      (isCyclicArc_map_finRotate_symm_iff _ u v).mpr harc,
      by rwa [rotateBasepoint_word, rotateBasepoint_word, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]⟩,
      fun ⟨u', v', hne', harc', hβ'⟩ ↦ ⟨finRotate (2 * s) u', finRotate (2 * s) v',
        (finRotate (2 * s)).injective.ne hne', ?_, by rwa [← rotateBasepoint_word,
          ← rotateBasepoint_word]⟩⟩
    exact (isCyclicArc_map_finRotate_symm_iff _ _ _).mp
      (by rwa [Equiv.symm_apply_apply, Equiv.symm_apply_apply])

/-- Reverse the traversal orientation of `G` while retaining the basepoint. -/
noncomputable def reverse : KnotShadow s :=
  toKnotShadow G.baseDiagram.reverse
    ((G.baseDiagram.isPlanar_reverse_iff).mpr G.isPlanar_baseDiagram)
theorem reverse_def : G.reverse = toKnotShadow G.baseDiagram.reverse
      ((G.baseDiagram.isPlanar_reverse_iff).mpr G.isPlanar_baseDiagram) := by rfl
@[simp, grind =] theorem reverse_word (r : Fin (2 * s)) : G.reverse.word r = G.word r.rev := by
  rw [reverse_def, toKnotShadow_word, BasedOrientedGaussCode.visit_reverse, baseDiagram_visit]
@[simp, grind =] theorem reverse_partner (r : Fin (2 * s)) :
    G.reverse.partner.val r = (G.partner.val r.rev).rev := by
  rw [reverse_def, toKnotShadow_partner,
    BasedOrientedGaussCode.partner_reverse, baseDiagram_partner]
private noncomputable def reverseOffset : Fin s → ZMod 2 :=
  fun i ↦ if G.baseDiagram.reverse.over (G.baseDiagram.reverse.firstVisit i) then 1 else 0
private lemma selectedSet_reverse (β : Fin s → ZMod 2) : G.reverse.selectedSet β =
      (G.selectedSet (β + reverseOffset G)).map Fin.revPerm.toEmbedding := by
  let D₀ := G.baseDiagram.reverse
  have hD₀ : D₀.IsPlanar := (G.baseDiagram.isPlanar_reverse_iff).mpr G.isPlanar_baseDiagram
  have hτ : G.reverse.diagram (reverseOffset G) = D₀ := diagram_toKnotShadow_eq_self D₀ hD₀
  have hdiag : G.reverse.diagram β =
      D₀.switchCrossings (Finset.univ.filter fun i ↦ (β + reverseOffset G) i = 1) := by
    have hsplit : β = reverseOffset G + (β + reverseOffset G) := by
      rw [add_comm (reverseOffset G), pi_zmod2_add_cancel_right]
    conv_lhs => rw [hsplit]; rw [G.reverse.diagram_add, hτ]
  ext r; rw [mem_selectedSet_iff_over_eq_false, Finset.mem_map_equiv, Fin.revPerm_symm,
    Fin.revPerm_apply, mem_selectedSet_iff_over_eq_false, hdiag,
    BasedOrientedGaussCode.over_switchCrossings, diagram_def,
    BasedOrientedGaussCode.over_switchCrossings]
  simp only [D₀, BasedOrientedGaussCode.visit_reverse, BasedOrientedGaussCode.over_reverse,
    baseDiagram_visit, baseDiagram_over]

/-- Digraph isomorphism between `G.reverse.arcStateDigraph` and `G.arcStateDigraph`. -/
noncomputable def reverseArcStateDigraphIso : G.reverse.arcStateDigraph.Iso G.arcStateDigraph where
  toEquiv := (G.offsetArcStateDigraphIso (reverseOffset G)).toEquiv
  map_rel_iff' := by
    intro β β'
    refine (G.offsetArcStateDigraphIso (reverseOffset G)).map_rel_iff'.trans ?_
    simp only [offsetArcStateDigraph_adj, selectedSetWithOffset_apply, arcStateDigraph_adj,
      selectedSet_reverse]
    refine ⟨fun ⟨u, v, hne, harc, hβ'⟩ ↦ ⟨v.rev, u.rev, Fin.rev_injective.ne hne.symm,
      (isCyclicArc_map_revPerm_iff _ v u).mpr harc,
      by rwa [reverse_word, reverse_word, Fin.rev_rev, Fin.rev_rev, arcChangeState_comm]⟩,
      fun ⟨u', v', hne', harc', hβ'⟩ ↦ ⟨v'.rev, u'.rev, Fin.rev_injective.ne hne'.symm, ?_,
        by rwa [← reverse_word, ← reverse_word, arcChangeState_comm]⟩⟩
    exact (isCyclicArc_map_revPerm_iff _ u'.rev v'.rev).mp (by rwa [Fin.rev_rev, Fin.rev_rev])

end EncodingInvariance

section FigureEightWitness
private def figureEightWord : Fin (2 * 4) → Fin 4 := ![0, 1, 2, 3, 1, 0, 3, 2]
private def figureEightPartnerPerm : Equiv.Perm (Fin (2 * 4)) where
  toFun := ![5, 4, 7, 6, 1, 0, 3, 2]
  invFun := ![5, 4, 7, 6, 1, 0, 3, 2]
  left_inv := by decide
  right_inv := by decide
private def figureEightFaceLab (p : Fin 8 × Bool) : Fin 6 :=
  if p = (0, false) ∨ p = (6, false) ∨ p = (2, true) then 0
  else if p = (0, true) ∨ p = (4, true) then 1
  else if p = (1, false) ∨ p = (3, true) ∨ p = (5, true) then 2
  else if p = (1, true) ∨ p = (5, false) ∨ p = (7, true) then 3
  else if p = (2, false) ∨ p = (6, true) ∨ p = (4, false) then 4
  else 5
private def figureEightFaceRep : Fin 6 → Fin 8 × Bool :=
  ![(0, false), (0, true), (1, false), (1, true), (2, false), (3, false)]

/-- The classical $4$-crossing figure-eight knot shadow with occurrence word $W = 01231032$. -/
def figureEight : KnotShadow 4 where
  word := figureEightWord
  partner := ⟨figureEightPartnerPerm, isPerfectMatching_iff.mpr ⟨by decide, by decide⟩⟩
  baseSign := ![1, -1, -1, 1]
  word_eq_iff := by decide
  isPlanar_base := BasedOrientedGaussCode.isPlanar_of_visitFaceColoring (by decide)
    figureEightFaceLab figureEightFaceRep (B := 3) (by decide) (by decide) (by decide)

@[simp, grind =] theorem figureEight_word_apply (r : Fin 8) :
    figureEight.word r = (![0, 1, 2, 3, 1, 0, 3, 2] : Fin 8 → Fin 4) r := by rfl
@[simp, grind =] theorem figureEight_partner_apply (r : Fin 8) :
    figureEight.partner.val r = (![5, 4, 7, 6, 1, 0, 3, 2] : Fin 8 → Fin 8) r := by rfl
@[simp, grind =] theorem figureEight_baseSign_apply (i : Fin 4) :
    figureEight.baseSign i = (![1, -1, -1, 1] : Fin 4 → ℤˣ) i := by rfl

@[simp, grind =] theorem figureEight_firstOcc (i : Fin 4) :
    figureEight.firstOcc i = ⟨i.val, by omega⟩ := by
  apply figureEight.baseDiagram.visitDataEquiv.injective
  rw [BasedOrientedGaussCode.visitDataEquiv_apply, BasedOrientedGaussCode.visitDataEquiv_apply,
    baseDiagram_visit, word_firstOcc, baseDiagram_over_firstOcc, baseDiagram_over]
  fin_cases i <;> decide

@[simp, grind =] theorem figureEight_secondOcc (i : Fin 4) :
    figureEight.secondOcc i = (![5, 4, 7, 6] : Fin 4 → Fin 8) i := by
  rw [← figureEight.partner_firstOcc i, figureEight_firstOcc i]; fin_cases i <;> decide

/-- The figure-eight knot shadow $W = 01231032$ is R1-reduced. -/
theorem isR1Reduced_figureEight : figureEight.IsR1Reduced := by
  rw [isR1Reduced_iff]; intro r; simp only [figureEight_word_apply]; revert r; decide

/-- The arc-crossing transition $(0, 1, 0, 1) \to (0, 0, 1, 1)$ on the figure-eight shadow
$W = 01231032$. -/
theorem figureEight_adj_example : figureEight.arcStateDigraph.Adj ![0, 1, 0, 1] ![0, 0, 1, 1] := by
  have halt : (![0, 1, 0, 1] : Fin 4 → ZMod 2) = figureEight.evenUnderAltState := by
    funext i; rw [evenUnderAltState_def]; dsimp only
    rw [figureEight_firstOcc]; fin_cases i <;> decide
  rw [arcStateDigraph_adj]; refine ⟨2, 4, by decide, ?_, ?_⟩
  · rw [halt, isCyclicArc_def, mem_selectedSet_evenUnderAltState, mem_selectedSet_evenUnderAltState]
    refine ⟨by decide, by decide, Finset.disjoint_left.mpr fun x hxS hxI ↦ ?_⟩
    rw [mem_selectedSet_evenUnderAltState] at hxS; revert x hxS hxI; decide
  · rw [figureEight_word_apply, figureEight_word_apply]
    change (![0, 0, 1, 1] : Fin 4 → ZMod 2) = arcChangeState ![0, 1, 0, 1] 2 1
    funext k; fin_cases k <;> decide

end FigureEightWitness
end KnotShadow
end Papers.arxiv_2608_07319
