module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noam Benson-Tilsen, "Dynamic $(Δ+ 1)$
   Vertex Coloring", arXiv:2601.07566, https://arxiv.org/abs/2601.07566. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2601_07566/README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Set.Card
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import PaperLib.Combinatorics.SimpleGraph.Degeneracy

/-!
# Preliminaries: Graph Coloring, Dynamic Model, and Trivial $(\Delta + 1)$-Coloring

This module formalizes Section 1 (`sec:prelim`) and the trivial $O(\Delta)$ dynamic
$(\Delta + 1)$-coloring baseline of Section 3.1 (`subsec:log_dyn_d+1`) of Noam Benson-Tilsen,
*Dynamic $(\Delta + 1)$ Vertex Coloring* (`arXiv:2601.07566`).

## Main definitions

- `Papers.arxiv_2601_07566.IsProperColoring`: proper coloring predicate on a `SimpleGraph`.
- `Papers.arxiv_2601_07566.insertEdge`: edge insertion on a `SimpleGraph`.
- `Papers.arxiv_2601_07566.EdgeUpdate`: an edge insertion or deletion update.
- `Papers.arxiv_2601_07566.applyEdgeUpdate` and `applyUpdates`: dynamic graph updates.
- `Papers.arxiv_2601_07566.blankColors`: the set $\mathcal{B}_{N(v)}$ of colors unused by
  any neighbor of $v$.
- `Papers.arxiv_2601_07566.trivialEdgeInsertColor`: the trivial $O(\Delta)$-time recoloring
  step upon inserting a single edge.
- `Papers.arxiv_2601_07566.trivialDynamicStep` and `trivialDynamicColor`: the trivial dynamic
  $(\Delta + 1)$-colorer across an update sequence.

## Main results

- `Papers.arxiv_2601_07566.colorable_maxDegree_add_one`: every finite graph admits a
  $(\Delta + 1)$-coloring (via `PaperLib.Combinatorics.SimpleGraph.Degeneracy`).
- `Papers.arxiv_2601_07566.chromaticNumber_le_maxDegree_add_one`:
  $\chi(G) \le \Delta(G) + 1$.
- `Papers.arxiv_2601_07566.coloringOfDeleteEdges` and `coloringOfInduce`: edge and vertex
  deletions preserve proper colorings without recoloring.
- `Papers.arxiv_2601_07566.blankColors_nonempty`: pigeonhole existence of a blank color when
  $\deg(v) < |C|$ (in particular $\deg(v) \le \Delta$ with $|C| = \Delta + 1$).
- `Papers.arxiv_2601_07566.trivialEdgeInsertColor_valid` and
  `trivialDynamicColor_correct`: correctness and $\le 1$-recoloring-per-update bound for the
  trivial dynamic $(\Delta + 1)$-colorer.
-/

public section

namespace Papers.arxiv_2601_07566

open SimpleGraph

section StaticColoring

variable {V : Type*}

/-- Every finite simple graph `G` admits a proper `(G.maxDegree + 1)`-coloring
(`arXiv:2601.07566`, Section 1.1). -/
theorem colorable_maxDegree_add_one [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.Colorable (G.maxDegree + 1) :=
  G.isSubgraphDegenerate_maxDegree.colorable_of_finite

/-- Every finite simple graph `G` with `G.maxDegree ≤ Δ` is `(Δ + 1)`-colorable
(`arXiv:2601.07566`, Section 1.1). -/
theorem colorable_of_maxDegree_le [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ℕ} (hΔ : G.maxDegree ≤ Δ) : G.Colorable (Δ + 1) :=
  (colorable_maxDegree_add_one G).mono (Nat.add_le_add_right hΔ 1)

/-- The chromatic number of a finite simple graph is at most `G.maxDegree + 1`
(`arXiv:2601.07566`, Section 1.1). -/
theorem chromaticNumber_le_maxDegree_add_one [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : G.chromaticNumber ≤ G.maxDegree + 1 :=
  (colorable_maxDegree_add_one G).chromaticNumber_le.trans (by norm_cast)

end StaticColoring

section DynamicModel

variable {V α : Type*}

/-- Predicate asserting that `χ : V → α` is a proper vertex coloring of `G`
(`arXiv:2601.07566`, Section 1.1). -/
def IsProperColoring (G : SimpleGraph V) (χ : V → α) : Prop :=
  ∀ ⦃u v : V⦄, G.Adj u v → χ u ≠ χ v

/-- Adjacent vertices receive distinct colors under a proper coloring. -/
theorem IsProperColoring.ne_of_adj {G : SimpleGraph V} {χ : V → α}
    (h : IsProperColoring G χ) {u v : V} (hadj : G.Adj u v) : χ u ≠ χ v :=
  h hadj

/-- Constructs `IsProperColoring G χ` from an adjacency-distinctness proof. -/
theorem IsProperColoring.of_forall {G : SimpleGraph V} {χ : V → α}
    (h : ∀ ⦃u v : V⦄, G.Adj u v → χ u ≠ χ v) : IsProperColoring G χ :=
  h

/-- Packages a proper vertex coloring `χ` into a Mathlib `SimpleGraph.Coloring`. -/
def IsProperColoring.toColoring {G : SimpleGraph V} {χ : V → α}
    (h : IsProperColoring G χ) : G.Coloring α :=
  SimpleGraph.Coloring.mk χ fun hxy ↦ h hxy

/-- Evaluating `IsProperColoring.toColoring` recovers the underlying map `χ`. -/
@[simp]
theorem IsProperColoring.toColoring_apply {G : SimpleGraph V} {χ : V → α}
    (h : IsProperColoring G χ) (v : V) : h.toColoring v = χ v := by rfl

/-- Deleting edges from a graph preserves any proper coloring without recoloring
(`arXiv:2601.07566`, Section 1.2). -/
def coloringOfDeleteEdges {G : SimpleGraph V} (C : G.Coloring α) (s : Set (Sym2 V)) :
    (G.deleteEdges s).Coloring α :=
  C.comap (SimpleGraph.Hom.ofLE (SimpleGraph.deleteEdges_le s))

/-- Deleting vertices (passing to an induced subgraph on `S`) preserves any proper coloring
without recoloring (`arXiv:2601.07566`, Section 1.2). -/
def coloringOfInduce {G : SimpleGraph V} (C : G.Coloring α) (S : Set V) :
    (G.induce S).Coloring α :=
  C.comap (SimpleGraph.Embedding.induce S).toHom

/-- `coloringOfDeleteEdges` keeps the exact same vertex colors. -/
@[simp]
theorem coloringOfDeleteEdges_apply {G : SimpleGraph V} (C : G.Coloring α)
    (s : Set (Sym2 V)) (v : V) : coloringOfDeleteEdges C s v = C v := by rfl

/-- `coloringOfInduce` restricts vertex colors without modifying them. -/
@[simp]
theorem coloringOfInduce_apply {G : SimpleGraph V} (C : G.Coloring α) (S : Set V) (v : S) :
    coloringOfInduce C S v = C v.1 := by rfl

/-- Inserts the undirected edge `{u, v}` (when `u ≠ v`) into `G`
(`arXiv:2601.07566`, Section 1.2). -/
def insertEdge (G : SimpleGraph V) (u v : V) : SimpleGraph V :=
  G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}

/-- `G` is a subgraph of `insertEdge G u v`. -/
theorem le_insertEdge (G : SimpleGraph V) (u v : V) : G ≤ insertEdge G u v :=
  le_sup_left

/-- Adjacency characterization of `insertEdge`. -/
theorem insertEdge_adj {G : SimpleGraph V} {u v x y : V} :
    (insertEdge G u v).Adj x y ↔
      G.Adj x y ∨ ((x = u ∧ y = v ∨ x = v ∧ y = u) ∧ x ≠ y) := by
  simp only [insertEdge, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff,
    Sym2.eq_iff]

/-- A single dynamic edge update: either an edge insertion or an edge deletion
(`arXiv:2601.07566`, Section 1.2). -/
inductive EdgeUpdate (V : Type*) where
  /-- Insert edge `{u, v}`. -/
  | insert (u v : V)
  /-- Delete edge `{u, v}`. -/
  | delete (u v : V)

/-- Applies a single `EdgeUpdate` to a graph `G`. -/
def applyEdgeUpdate (G : SimpleGraph V) : EdgeUpdate V → SimpleGraph V
  | .insert u v => insertEdge G u v
  | .delete u v => G.deleteEdges {s(u, v)}

/-- Applies a sequence of `EdgeUpdate` operations from left to right. -/
def applyUpdates (G : SimpleGraph V) (updates : List (EdgeUpdate V)) : SimpleGraph V :=
  updates.foldl applyEdgeUpdate G

/-- Applying an empty update sequence leaves the graph unchanged. -/
@[simp]
theorem applyUpdates_nil (G : SimpleGraph V) : applyUpdates G [] = G := by rfl

/-- Applying a cons update sequence applies the head update and folds the tail. -/
@[simp]
theorem applyUpdates_cons (G : SimpleGraph V) (e : EdgeUpdate V)
    (es : List (EdgeUpdate V)) :
    applyUpdates G (e :: es) = applyUpdates (applyEdgeUpdate G e) es := by rfl

/-- Every prefix graph along `updates` has vertex degrees bounded by `Δ`
(`arXiv:2601.07566`, Section 1.2). -/
def UpdatesDegreeLe (G : SimpleGraph V) (updates : List (EdgeUpdate V)) (Δ : ℕ) : Prop :=
  ∀ k ≤ updates.length, ∀ v : V, ((applyUpdates G (updates.take k)).neighborSet v).ncard ≤ Δ

/-- For a finite graph with decidable adjacency, `(G.neighborSet v).ncard = G.degree v`. -/
theorem ncard_neighborSet_eq_degree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) : (G.neighborSet v).ncard = G.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset,
    SimpleGraph.coe_neighborFinset]

end DynamicModel

section BlankColors

variable {V C : Type*}

/-- The set `B_{N(v)}` of blank colors of `v`: colors not assigned to any neighbor of `v`
(`arXiv:2601.07566`, Section 3.1, Table 2). -/
def blankColors [Fintype V] [Fintype C] [DecidableEq C]
    (G : SimpleGraph V) [DecidableRel G.Adj] (χ : V → C) (v : V) : Finset C :=
  Finset.univ.filter fun c ↦ ∀ u ∈ G.neighborFinset v, χ u ≠ c

/-- Membership characterization for `blankColors`. -/
theorem mem_blankColors_iff [Fintype V] [Fintype C] [DecidableEq C]
    {G : SimpleGraph V} [DecidableRel G.Adj] {χ : V → C} {v : V} {c : C} :
    c ∈ blankColors G χ v ↔ ∀ u, G.Adj v u → χ u ≠ c := by
  simp only [blankColors, Finset.mem_filter, Finset.mem_univ, true_and,
    SimpleGraph.mem_neighborFinset]

/-- `blankColors` is the complement of the set of neighbor colors. -/
theorem blankColors_eq_sdiff_image [Fintype V] [Fintype C] [DecidableEq C]
    (G : SimpleGraph V) [DecidableRel G.Adj] (χ : V → C) (v : V) :
    blankColors G χ v = Finset.univ \ (G.neighborFinset v).image χ := by
  ext c
  simp only [blankColors, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
    Finset.mem_image, not_exists, not_and]

/-- Counting lower bound on the number of blank colors of `v`:
`Fintype.card C ≤ (blankColors G χ v).card + G.degree v`. -/
theorem card_le_card_blankColors_add_degree [Fintype V] [Fintype C] [DecidableEq C]
    (G : SimpleGraph V) [DecidableRel G.Adj] (χ : V → C) (v : V) :
    Fintype.card C ≤ (blankColors G χ v).card + G.degree v := by
  rw [blankColors_eq_sdiff_image, Finset.card_sdiff]
  have hsub : (G.neighborFinset v).image χ ⊆ Finset.univ := Finset.subset_univ _
  rw [Finset.inter_eq_left.mpr hsub, Finset.card_univ]
  have himg : ((G.neighborFinset v).image χ).card ≤ G.degree v := by
    simpa [SimpleGraph.card_neighborFinset_eq_degree] using
      Finset.card_image_le (f := χ) (s := G.neighborFinset v)
  have hle : ((G.neighborFinset v).image χ).card ≤ Fintype.card C :=
    Finset.card_le_univ _
  omega

/-- Pigeonhole principle: whenever `G.degree v < Fintype.card C` (in particular
`G.degree v ≤ Δ` with `|C| = Δ + 1`), `blankColors G χ v` is nonempty
(`arXiv:2601.07566`, Section 3.1). -/
theorem blankColors_nonempty [Fintype V] [Fintype C] [DecidableEq C]
    {G : SimpleGraph V} [DecidableRel G.Adj] (χ : V → C) {v : V}
    (hdeg : G.degree v < Fintype.card C) :
    (blankColors G χ v).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro hemp
  have h := card_le_card_blankColors_add_degree G χ v
  rw [hemp, Finset.card_empty, zero_add] at h
  omega

/-- Updating a vertex `v` to a color `c ∈ blankColors G χ v` produces a proper coloring
whenever all pre-existing monochromatic edges (if any) were incident to `v`. -/
theorem isProper_update_of_mem_blankColors [Fintype V] [DecidableEq V] [Fintype C]
    [DecidableEq C] {G : SimpleGraph V} [DecidableRel G.Adj] {χ : V → C} {v : V} {c : C}
    (hother : ∀ {x y : V}, G.Adj x y → x ≠ v → y ≠ v → χ x ≠ χ y)
    (hc : c ∈ blankColors G χ v) {x y : V} (hxy : G.Adj x y) :
    Function.update χ v c x ≠ Function.update χ v c y := by
  have hblank := mem_blankColors_iff.mp hc
  by_cases hx : x = v
  · subst hx
    have hy : y ≠ x := hxy.ne.symm
    simp only [Function.update_self, Function.update_of_ne hy]
    exact (hblank y hxy).symm
  · by_cases hy : y = v
    · subst hy
      simp only [Function.update_self, Function.update_of_ne hx]
      exact hblank x hxy.symm
    · simp only [Function.update_of_ne hx, Function.update_of_ne hy]
      exact hother hxy hx hy

end BlankColors

section TrivialDynamicColorer

variable {V : Type*}

/-- The trivial `O(Δ)` edge-insertion recoloring step: if `{u, v}` is inserted and creates
a color conflict (`u ≠ v` and `χ u = χ v`), recolor `u` to a blank color in `B_{N(u)}`
(`arXiv:2601.07566`, Section 3.1). -/
noncomputable def trivialEdgeInsertColor [Fintype V] {Δ : ℕ}
    (G : SimpleGraph V) (χ : V → Fin (Δ + 1)) (u v : V) : V → Fin (Δ + 1) := by
  classical
  let G' := insertEdge G u v
  exact if h : u ≠ v ∧ χ u = χ v ∧ G'.degree u ≤ Δ then
    Function.update χ u
      (blankColors_nonempty (G := G') χ (v := u)
        (by simpa [Fintype.card_fin] using Nat.lt_succ_of_le h.2.2)).choose
  else χ

/-- `trivialEdgeInsertColor` restores a proper `(Δ + 1)`-coloring after inserting `{u, v}`
when the updated graph has degree at most `Δ` at `u` (`arXiv:2601.07566`, Section 3.1). -/
theorem trivialEdgeInsertColor_valid [Fintype V] {Δ : ℕ}
    {G : SimpleGraph V} {χ : V → Fin (Δ + 1)} (hχ : IsProperColoring G χ)
    {u v : V} (hdeg : ((insertEdge G u v).neighborSet u).ncard ≤ Δ) :
    IsProperColoring (insertEdge G u v) (trivialEdgeInsertColor G χ u v) := by
  classical
  have hdeg' : (insertEdge G u v).degree u ≤ Δ := by
    rwa [← ncard_neighborSet_eq_degree]
  intro x y hxy
  unfold trivialEdgeInsertColor
  split_ifs with hcond
  · have hmem :
        (blankColors_nonempty (G := insertEdge G u v) χ (v := u)
          (by simpa [Fintype.card_fin] using Nat.lt_succ_of_le hcond.2.2)).choose ∈
        blankColors (insertEdge G u v) χ u :=
      (blankColors_nonempty (G := insertEdge G u v) χ (v := u)
        (by simpa [Fintype.card_fin] using Nat.lt_succ_of_le hcond.2.2)).choose_spec
    refine isProper_update_of_mem_blankColors (G := insertEdge G u v) (v := u) ?_ hmem hxy
    intro a b hab ha hb
    rcases insertEdge_adj.mp hab with hG | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
    · exact hχ hG
    · exact absurd rfl ha
    · exact absurd rfl hb
  · rcases insertEdge_adj.mp hxy with hG | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hne⟩
    · exact hχ hG
    · intro heq
      exact hcond ⟨hne, heq, hdeg'⟩
    · intro heq
      exact hcond ⟨hne.symm, heq.symm, hdeg'⟩

/-- `trivialEdgeInsertColor` recolors at most one vertex (`arXiv:2601.07566`, Section 3.1). -/
theorem trivialEdgeInsertColor_recolorCount_le_one [Fintype V] {Δ : ℕ}
    (G : SimpleGraph V) (χ : V → Fin (Δ + 1)) (u v : V) :
    (Finset.univ.filter fun w : V ↦ trivialEdgeInsertColor G χ u v w ≠ χ w).card ≤ 1 := by
  classical
  have hsub :
      (Finset.univ.filter fun w : V ↦ trivialEdgeInsertColor G χ u v w ≠ χ w) ⊆ {u} := by
    intro w hw
    rw [Finset.mem_filter] at hw
    rw [Finset.mem_singleton]
    by_contra hne
    apply hw.2
    unfold trivialEdgeInsertColor
    split_ifs with h
    · exact Function.update_of_ne hne _ χ
    · rfl
  exact (Finset.card_le_card hsub).trans (by simp)

/-- One step of the trivial dynamic `(Δ + 1)`-colorer, returning the updated graph, coloring,
and accumulated recoloring count. -/
noncomputable def trivialDynamicStep [Fintype V] {Δ : ℕ}
    (st : SimpleGraph V × (V → Fin (Δ + 1)) × ℕ) (e : EdgeUpdate V) :
    SimpleGraph V × (V → Fin (Δ + 1)) × ℕ := by
  classical
  match e with
  | .insert u v =>
    let χ' := trivialEdgeInsertColor st.1 st.2.1 u v
    let cost := (Finset.univ.filter fun w : V ↦ χ' w ≠ st.2.1 w).card
    exact (insertEdge st.1 u v, χ', st.2.2 + cost)
  | .delete u v =>
    exact (st.1.deleteEdges {s(u, v)}, st.2.1, st.2.2)

/-- Runs the trivial dynamic `(Δ + 1)`-colorer across a list of edge updates. -/
noncomputable def trivialDynamicColor [Fintype V] {Δ : ℕ}
    (G : SimpleGraph V) (χ : V → Fin (Δ + 1)) (updates : List (EdgeUpdate V)) :
    SimpleGraph V × (V → Fin (Δ + 1)) × ℕ :=
  updates.foldl trivialDynamicStep (G, χ, 0)

/-- The trivial dynamic colorer tracks `applyUpdates`, maintains a proper `(Δ + 1)`-coloring,
and performs at most `updates.length` recolorings in total (`arXiv:2601.07566`,
Sections 1.2 and 3.1). -/
theorem trivialDynamicColor_correct [Fintype V] {Δ : ℕ}
    (G : SimpleGraph V) (χ : V → Fin (Δ + 1)) (updates : List (EdgeUpdate V))
    (hχ : IsProperColoring G χ) (hΔ : UpdatesDegreeLe G updates Δ) :
    let res := trivialDynamicColor G χ updates
    res.1 = applyUpdates G updates ∧
    IsProperColoring res.1 res.2.1 ∧
    res.2.2 ≤ updates.length := by
  classical
  suffices ∀ (es : List (EdgeUpdate V)) (G₀ : SimpleGraph V) (χ₀ : V → Fin (Δ + 1)) (acc : ℕ),
      IsProperColoring G₀ χ₀ → UpdatesDegreeLe G₀ es Δ →
      let res := es.foldl trivialDynamicStep (G₀, χ₀, acc)
      res.1 = applyUpdates G₀ es ∧
      IsProperColoring res.1 res.2.1 ∧
      res.2.2 ≤ acc + es.length by
    simpa [trivialDynamicColor] using this updates G χ 0 hχ hΔ
  intro es
  induction es with
  | nil =>
    intro G₀ χ₀ acc hχ₀ _
    exact ⟨rfl, hχ₀, by simp⟩
  | cons e tl ih =>
    intro G₀ χ₀ acc hχ₀ hΔ₀
    have hstep_deg : ∀ v : V, ((applyEdgeUpdate G₀ e).neighborSet v).ncard ≤ Δ := by
      intro v
      have h1 := hΔ₀ 1 (by simp) v
      simpa [applyUpdates] using h1
    have htl_deg : UpdatesDegreeLe (applyEdgeUpdate G₀ e) tl Δ := by
      intro k hk v
      have hk' := hΔ₀ (k + 1) (by simpa using Nat.add_le_add_right hk 1) v
      simpa [applyUpdates, List.take_succ_cons] using hk'
    cases e with
    | insert u v =>
      have hvalid' : IsProperColoring (insertEdge G₀ u v) (trivialEdgeInsertColor G₀ χ₀ u v) :=
        trivialEdgeInsertColor_valid hχ₀ (hstep_deg u)
      have hcost :
          (Finset.univ.filter fun w : V ↦ trivialEdgeInsertColor G₀ χ₀ u v w ≠ χ₀ w).card ≤ 1 :=
        trivialEdgeInsertColor_recolorCount_le_one G₀ χ₀ u v
      have hrec := ih (insertEdge G₀ u v) (trivialEdgeInsertColor G₀ χ₀ u v)
        (acc + (Finset.univ.filter fun w : V ↦ trivialEdgeInsertColor G₀ χ₀ u v w ≠ χ₀ w).card)
        hvalid' htl_deg
      refine ⟨?_, ?_, ?_⟩
      · simpa [trivialDynamicStep, applyUpdates, applyEdgeUpdate] using hrec.1
      · simpa [trivialDynamicStep] using hrec.2.1
      · simp only [List.foldl_cons, trivialDynamicStep, List.length_cons]
        have hle := hrec.2.2
        omega
    | delete u v =>
      have hvalid' : IsProperColoring (G₀.deleteEdges {s(u, v)}) χ₀ :=
        fun x y hxy ↦ hχ₀ (SimpleGraph.deleteEdges_le _ hxy)
      have hrec := ih (G₀.deleteEdges {s(u, v)}) χ₀ acc hvalid' htl_deg
      refine ⟨?_, ?_, ?_⟩
      · simpa [trivialDynamicStep, applyUpdates, applyEdgeUpdate] using hrec.1
      · simpa [trivialDynamicStep] using hrec.2.1
      · simp only [List.foldl_cons, trivialDynamicStep, List.length_cons]
        have hle := hrec.2.2
        omega

end TrivialDynamicColorer

section Witness

/-- Non-vacuity witness for `trivialDynamicColor_correct` on a `4`-vertex graph undergoing
edge insertions and a deletion with maximum degree bound `Δ = 2`. -/
theorem witness_trivialDynamicColor :
    let updates : List (EdgeUpdate (Fin 4)) :=
      [.insert 0 1, .insert 1 2, .insert 2 3, .delete 1 2, .insert 0 3]
    let res := trivialDynamicColor (⊥ : SimpleGraph (Fin 4)) (fun _ ↦ (0 : Fin 3)) updates
    res.1 = applyUpdates (⊥ : SimpleGraph (Fin 4)) updates ∧
    IsProperColoring res.1 res.2.1 ∧
    res.2.2 ≤ updates.length := by
  classical
  refine trivialDynamicColor_correct (⊥ : SimpleGraph (Fin 4)) (fun _ ↦ (0 : Fin 3)) _
    (fun _ _ h ↦ h.elim) ?_
  intro k hk v
  have hsub :
      applyUpdates (⊥ : SimpleGraph (Fin 4))
        ([.insert 0 1, .insert 1 2, .insert 2 3, .delete 1 2, .insert 0 3].take k) ≤
      SimpleGraph.cycleGraph 4 := by
    have hmem : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by
      simp only [List.length_cons, List.length_nil] at hk
      omega
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact bot_le
    · intro x y hxy
      simp only [List.take, applyUpdates, List.foldl_cons, List.foldl_nil, applyEdgeUpdate,
        insertEdge_adj, SimpleGraph.bot_adj, false_or] at hxy
      rcases hxy with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩ <;> decide
    · intro x y hxy
      simp only [List.take, applyUpdates, List.foldl_cons, List.foldl_nil, applyEdgeUpdate,
        insertEdge_adj, SimpleGraph.bot_adj, false_or] at hxy
      rcases hxy with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩ | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩ <;> decide
    · intro x y hxy
      simp only [List.take, applyUpdates, List.foldl_cons, List.foldl_nil, applyEdgeUpdate,
        insertEdge_adj, SimpleGraph.bot_adj, false_or] at hxy
      rcases hxy with (⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩ | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩) |
        ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩ <;> decide
    · intro x y hxy
      simp only [List.take, applyUpdates, List.foldl_cons, List.foldl_nil, applyEdgeUpdate,
        SimpleGraph.deleteEdges_adj, insertEdge_adj, SimpleGraph.bot_adj, false_or] at hxy
      rcases hxy.1 with (⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩ | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩) |
        ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩ <;> decide
    · intro x y hxy
      simp only [List.take, applyUpdates, List.foldl_cons, List.foldl_nil, applyEdgeUpdate,
        SimpleGraph.deleteEdges_adj, insertEdge_adj, SimpleGraph.bot_adj, false_or] at hxy
      rcases hxy with ⟨(⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩ | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩) |
        ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩, _⟩ | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩ <;> decide
  rw [ncard_neighborSet_eq_degree]
  calc _ ≤ (SimpleGraph.cycleGraph 4).degree v := SimpleGraph.degree_le_of_le hsub
    _ ≤ 2 := by fin_cases v <;> decide

end Witness

end Papers.arxiv_2601_07566

end
