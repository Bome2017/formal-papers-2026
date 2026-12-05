/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoxue Hu, Jiangxu Kong, Yiqiao Wang,
   "Degeneracy bounds, stability, and a sharp gap for $B$-colorings", arXiv:2609.02845,
   https://arxiv.org/abs/2609.02845. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Graph.Degree
public import Papers.arxiv_2609_02845.Defs
public import TauCeti.Combinatorics.Graph.Connectivity.Component
public import TauCeti.Combinatorics.Graph.LineGraph
public import TauCeti.Combinatorics.Graph.Simple

/-!
# Multigraph $B$-Colorings, Simple-Graph Bridge, and Component Decomposition

Multigraph $B$-colorings on Mathlib's `Graph α β`, the canonical isomorphism bridge with
`SimpleGraph` via `Graph.ofSimpleGraph`, connected-component factorization of $k$-$B$-colorability,
and preservation of $K_{\Delta,\Delta}$-component absence under edge deletion, following
`arXiv:2609.02845`.

## Main declarations

- `Multigraph.IsFourCycle`, `Multigraph.AreOppositeInFourCycle`, `Multigraph.bConflictGraph`,
  `Multigraph.bConflictGraphHomOfLE`, `Multigraph.bConflictGraphIso`, `Multigraph.IsBColoring`,
  `Multigraph.isBColoring_iff_forall_bConflictGraph`, `Multigraph.IsBColorable`,
  `Multigraph.isBColorable_iff_colorable_bConflictGraph`, `Multigraph.bChromaticNumber`,
  `Multigraph.bConflictGraphOfSimpleGraphIso`, `Multigraph.isBColorable_ofSimpleGraph_iff`,
  `Multigraph.bChromaticNumber_ofSimpleGraph`,
  `Multigraph.isBColorable_iff_forall_connectedComponent`.
- `Multigraph.HasNoKDeltaDeltaComponent`, `Multigraph.HasNoKDeltaDeltaComponent.deleteEdges`.

## Source correspondence

Corresponds to
`Degeneracy_bounds_stability_and_a_sharp_gap_for_B-coloring.tex`:
- `\label{sec:intro}`: multigraph $B$-colorings, $4$-cycles, and $q_B(G)$.
- `\label{sec:mainproof}`: component decomposition and $K_{\Delta,\Delta}$-component preservation
  under edge deletion.
-/

public section

open SimpleGraph
open scoped Graph

namespace Papers.arxiv_2609_02845

namespace Multigraph

section MultigraphBColoring
variable {α β α' β' C C' : Type*}

/-- Four pairwise distinct vertices `(v₀, v₁, v₂, v₃)` and four edges `(e₀, e₁, e₂, e₃)` form
a *$4$-cycle* in a multigraph `G`. -/
def IsFourCycle (G : Graph α β) (v₀ v₁ v₂ v₃ : α) (e₀ e₁ e₂ e₃ : β) : Prop :=
  v₀ ≠ v₁ ∧ v₀ ≠ v₂ ∧ v₀ ≠ v₃ ∧ v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₂ ≠ v₃ ∧
    G.IsLink e₀ v₀ v₁ ∧ G.IsLink e₁ v₁ v₂ ∧ G.IsLink e₂ v₂ v₃ ∧ G.IsLink e₃ v₃ v₀

/-- Definitional expansion of `Multigraph.IsFourCycle`. -/
theorem isFourCycle_def (G : Graph α β) (v₀ v₁ v₂ v₃ : α) (e₀ e₁ e₂ e₃ : β) :
    IsFourCycle G v₀ v₁ v₂ v₃ e₀ e₁ e₂ e₃ =
      (v₀ ≠ v₁ ∧ v₀ ≠ v₂ ∧ v₀ ≠ v₃ ∧ v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₂ ≠ v₃ ∧
        G.IsLink e₀ v₀ v₁ ∧ G.IsLink e₁ v₁ v₂ ∧ G.IsLink e₂ v₂ v₃ ∧ G.IsLink e₃ v₃ v₀) := (rfl)

@[simp, grind =]
theorem isFourCycle_iff {G : Graph α β} {v₀ v₁ v₂ v₃ : α} {e₀ e₁ e₂ e₃ : β} :
    IsFourCycle G v₀ v₁ v₂ v₃ e₀ e₁ e₂ e₃ ↔
      v₀ ≠ v₁ ∧ v₀ ≠ v₂ ∧ v₀ ≠ v₃ ∧ v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₂ ≠ v₃ ∧
        G.IsLink e₀ v₀ v₁ ∧ G.IsLink e₁ v₁ v₂ ∧ G.IsLink e₂ v₂ v₃ ∧ G.IsLink e₃ v₃ v₀ := (Iff.rfl)

namespace IsFourCycle

variable {G H : Graph α β} {v₀ v₁ v₂ v₃ : α} {e₀ e₁ e₂ e₃ : β}

/-- The first link of a multigraph $4$-cycle. -/
theorem isLink₀ (h : IsFourCycle G v₀ v₁ v₂ v₃ e₀ e₁ e₂ e₃) : G.IsLink e₀ v₀ v₁ :=
  h.2.2.2.2.2.2.1
/-- The second link of a multigraph $4$-cycle. -/
theorem isLink₁ (h : IsFourCycle G v₀ v₁ v₂ v₃ e₀ e₁ e₂ e₃) : G.IsLink e₁ v₁ v₂ :=
  h.2.2.2.2.2.2.2.1
/-- The third link of a multigraph $4$-cycle. -/
theorem isLink₂ (h : IsFourCycle G v₀ v₁ v₂ v₃ e₀ e₁ e₂ e₃) : G.IsLink e₂ v₂ v₃ :=
  h.2.2.2.2.2.2.2.2.1
/-- The fourth link of a multigraph $4$-cycle. -/
theorem isLink₃ (h : IsFourCycle G v₀ v₁ v₂ v₃ e₀ e₁ e₂ e₃) : G.IsLink e₃ v₃ v₀ :=
  h.2.2.2.2.2.2.2.2.2

/-- Edge membership of the first edge of a $4$-cycle. -/
theorem edge_mem₀ (h : IsFourCycle G v₀ v₁ v₂ v₃ e₀ e₁ e₂ e₃) : e₀ ∈ E(G) := h.isLink₀.edge_mem
/-- Edge membership of the second edge of a $4$-cycle. -/
theorem edge_mem₁ (h : IsFourCycle G v₀ v₁ v₂ v₃ e₀ e₁ e₂ e₃) : e₁ ∈ E(G) := h.isLink₁.edge_mem
/-- Edge membership of the third edge of a $4$-cycle. -/
theorem edge_mem₂ (h : IsFourCycle G v₀ v₁ v₂ v₃ e₀ e₁ e₂ e₃) : e₂ ∈ E(G) := h.isLink₂.edge_mem
/-- Edge membership of the fourth edge of a $4$-cycle. -/
theorem edge_mem₃ (h : IsFourCycle G v₀ v₁ v₂ v₃ e₀ e₁ e₂ e₃) : e₃ ∈ E(G) := h.isLink₃.edge_mem

/-- Cyclically rotating a $4$-cycle by one step yields a $4$-cycle. -/
theorem rotate (h : IsFourCycle G v₀ v₁ v₂ v₃ e₀ e₁ e₂ e₃) :
    IsFourCycle G v₁ v₂ v₃ v₀ e₁ e₂ e₃ e₀ :=
  ⟨h.2.2.2.1, h.2.2.2.2.1, h.1.symm, h.2.2.2.2.2.1, h.2.1.symm, h.2.2.1.symm,
    h.isLink₁, h.isLink₂, h.isLink₃, h.isLink₀⟩

/-- Passing to a supergraph preserves `IsFourCycle`. -/
theorem mono (hHG : H ≤ G) (h : IsFourCycle H v₀ v₁ v₂ v₃ e₀ e₁ e₂ e₃) :
    IsFourCycle G v₀ v₁ v₂ v₃ e₀ e₁ e₂ e₃ :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    h.isLink₀.mono hHG, h.isLink₁.mono hHG, h.isLink₂.mono hHG, h.isLink₃.mono hHG⟩

private lemma ne_of_isLink_distinct {a b c d : α} (hac : a ≠ c) (had : a ≠ d)
    (he : G.IsLink e₀ a b) (hf : G.IsLink e₁ c d) : e₀ ≠ e₁ := by
  intro rfl; rcases he.left_eq_or_eq hf with h | h <;> [exact hac h; exact had h]

private theorem ne₀₁ (h : IsFourCycle G v₀ v₁ v₂ v₃ e₀ e₁ e₂ e₃) : e₀ ≠ e₁ :=
  ne_of_isLink_distinct h.1 h.2.1 h.isLink₀ h.isLink₁

private theorem ne₀₂ (h : IsFourCycle G v₀ v₁ v₂ v₃ e₀ e₁ e₂ e₃) : e₀ ≠ e₂ :=
  ne_of_isLink_distinct h.2.1 h.2.2.1 h.isLink₀ h.isLink₂

end IsFourCycle

/-- Two actual edges `e₁, e₂ : E(G)` are *opposite in a $4$-cycle* if four pairwise distinct
vertices and two connecting edges complete a $4$-cycle with `e₁.1` and `e₂.1` opposite. -/
def AreOppositeInFourCycle (G : Graph α β) (e₁ e₂ : E(G)) : Prop :=
  ∃ v₀ v₁ v₂ v₃ : α, ∃ e₁' e₃' : β, IsFourCycle G v₀ v₁ v₂ v₃ e₁.1 e₁' e₂.1 e₃'

/-- Definitional expansion of `Multigraph.AreOppositeInFourCycle`. -/
theorem areOppositeInFourCycle_def (G : Graph α β) (e₁ e₂ : E(G)) :
    AreOppositeInFourCycle G e₁ e₂ =
      (∃ v₀ v₁ v₂ v₃ : α, ∃ e₁' e₃' : β, IsFourCycle G v₀ v₁ v₂ v₃ e₁.1 e₁' e₂.1 e₃') := (rfl)

/-- Symmetry of `Multigraph.AreOppositeInFourCycle`. -/
theorem areOppositeInFourCycle_symm {G : Graph α β} {e₁ e₂ : E(G)}
    (h : AreOppositeInFourCycle G e₁ e₂) : AreOppositeInFourCycle G e₂ e₁ := by
  obtain ⟨v₀, v₁, v₂, v₃, e₁', e₃', hcyc⟩ := h; exact ⟨v₂, v₃, v₀, v₁, e₃', e₁', hcyc.rotate.rotate⟩

/-- Edges opposite in a $4$-cycle of a multigraph are distinct. -/
theorem areOppositeInFourCycle_ne {G : Graph α β} {e₁ e₂ : E(G)}
    (h : AreOppositeInFourCycle G e₁ e₂) : e₁ ≠ e₂ := by
  obtain ⟨v₀, v₁, v₂, v₃, e₁', e₃', hcyc⟩ := h; exact fun heq ↦ hcyc.ne₀₂ (congrArg Subtype.val heq)

/-- The $B$-conflict graph $\Gamma_B(G)$ on `E(G)` of a multigraph `G`. -/
def bConflictGraph (G : Graph α β) : SimpleGraph E(G) where
  Adj e₁ e₂ := G.lineGraph.Adj e₁ e₂ ∨ AreOppositeInFourCycle G e₁ e₂
  symm := ⟨fun _ _ h ↦ h.elim (fun hl ↦ Or.inl hl.symm)
    (fun ho ↦ Or.inr (areOppositeInFourCycle_symm ho))⟩
  loopless := ⟨fun e h ↦ h.elim (G.lineGraph.loopless.irrefl e)
    (fun ho ↦ areOppositeInFourCycle_ne ho rfl)⟩

@[simp, grind =]
theorem bConflictGraph_adj {G : Graph α β} {e₁ e₂ : E(G)} :
    (bConflictGraph G).Adj e₁ e₂ ↔ G.lineGraph.Adj e₁ e₂ ∨ AreOppositeInFourCycle G e₁ e₂ :=
  Iff.rfl

/-- A subgraph inclusion `H ≤ G` induces `bConflictGraph H →g bConflictGraph G`. -/
def bConflictGraphHomOfLE {G H : Graph α β} (h : H ≤ G) :
    bConflictGraph H →g bConflictGraph G where
  toFun := Set.inclusion h.edgeSet_mono
  map_rel' {e₁ e₂} hadj := by
    rw [bConflictGraph_adj] at hadj ⊢
    rcases hadj with hl | ⟨v₀, v₁, v₂, v₃, e₁', e₃', hcyc⟩
    · exact Or.inl (by simpa using (Graph.lineGraphEmbeddingOfLE h).toHom.map_adj hl)
    · exact Or.inr ⟨v₀, v₁, v₂, v₃, e₁', e₃', hcyc.mono h⟩

@[simp]
theorem bConflictGraphHomOfLE_apply {G H : Graph α β} (h : H ≤ G) (e : E(H)) :
    bConflictGraphHomOfLE h e = Set.inclusion h.edgeSet_mono e := (rfl)

private lemma areOppositeInFourCycle_map_iso {G : Graph α β} {H : Graph α' β'} (f : G.Iso H)
    {e₁ e₂ : E(G)} (ho : AreOppositeInFourCycle G e₁ e₂) :
    AreOppositeInFourCycle H (f.edgeEquiv e₁) (f.edgeEquiv e₂) := by
  obtain ⟨v₀, v₁, v₂, v₃, e₁', e₃', hv⟩ := ho
  have hinj : ∀ {x y : α} (hx : x ∈ V(G)) (hy : y ∈ V(G)), x ≠ y →
      (f.vertexEquiv ⟨x, hx⟩ : α') ≠ (f.vertexEquiv ⟨y, hy⟩ : α') :=
    fun hx hy hne h ↦ hne (congrArg Subtype.val (f.vertexEquiv.injective (Subtype.ext h)))
  exact ⟨(f.vertexEquiv ⟨v₀, hv.isLink₀.left_mem⟩).1, (f.vertexEquiv ⟨v₁, hv.isLink₁.left_mem⟩).1,
    (f.vertexEquiv ⟨v₂, hv.isLink₂.left_mem⟩).1, (f.vertexEquiv ⟨v₃, hv.isLink₃.left_mem⟩).1,
    (f.edgeEquiv ⟨e₁', hv.edge_mem₁⟩).1, (f.edgeEquiv ⟨e₃', hv.edge_mem₃⟩).1,
    hinj _ _ hv.1, hinj _ _ hv.2.1, hinj _ _ hv.2.2.1,
    hinj _ _ hv.2.2.2.1, hinj _ _ hv.2.2.2.2.1, hinj _ _ hv.2.2.2.2.2.1,
    (f.map_isLink_iff e₁ _ _).mpr hv.isLink₀,
    (f.map_isLink_iff ⟨e₁', hv.edge_mem₁⟩ _ _).mpr hv.isLink₁,
    (f.map_isLink_iff e₂ _ _).mpr hv.isLink₂,
    (f.map_isLink_iff ⟨e₃', hv.edge_mem₃⟩ _ _).mpr hv.isLink₃⟩

/-- A multigraph isomorphism induces an isomorphism of $B$-conflict graphs. -/
def bConflictGraphIso {G : Graph α β} {H : Graph α' β'} (f : G.Iso H) :
    bConflictGraph G ≃g bConflictGraph H where
  toEquiv := f.edgeEquiv
  map_rel_iff' {e₁ e₂} := by
    simp only [bConflictGraph_adj]
    refine or_congr (by simpa using f.lineGraph.map_rel_iff' (a := e₁) (b := e₂))
      ⟨fun ho ↦ by simpa using areOppositeInFourCycle_map_iso f.symm ho,
       areOppositeInFourCycle_map_iso f⟩

@[simp]
theorem bConflictGraphIso_apply {G : Graph α β} {H : Graph α' β'} (f : G.Iso H)
    (e : E(G)) : bConflictGraphIso f e = f.edgeEquiv e := (rfl)

@[simp]
theorem bConflictGraphIso_symm_apply {G : Graph α β} {H : Graph α' β'} (f : G.Iso H)
    (e : E(H)) : (bConflictGraphIso f).symm e = f.edgeEquiv.symm e := (rfl)

/-- An edge coloring `c : E(G) → C` of a multigraph `G` is a *$B$-coloring* if incident distinct
edges receive distinct colors and every $4$-cycle receives pairwise distinct colors. -/
def IsBColoring (G : Graph α β) {C : Type*} (c : E(G) → C) : Prop :=
  (∀ ⦃e₁ e₂ : E(G)⦄ ⦃x : α⦄, e₁ ≠ e₂ → G.Inc e₁ x → G.Inc e₂ x → c e₁ ≠ c e₂) ∧
    ∀ ⦃v₀ v₁ v₂ v₃ : α⦄ ⦃e₀ e₁ e₂ e₃ : β⦄ (h : IsFourCycle G v₀ v₁ v₂ v₃ e₀ e₁ e₂ e₃),
      c ⟨e₀, h.edge_mem₀⟩ ≠ c ⟨e₁, h.edge_mem₁⟩ ∧ c ⟨e₀, h.edge_mem₀⟩ ≠ c ⟨e₂, h.edge_mem₂⟩ ∧
      c ⟨e₀, h.edge_mem₀⟩ ≠ c ⟨e₃, h.edge_mem₃⟩ ∧ c ⟨e₁, h.edge_mem₁⟩ ≠ c ⟨e₂, h.edge_mem₂⟩ ∧
      c ⟨e₁, h.edge_mem₁⟩ ≠ c ⟨e₃, h.edge_mem₃⟩ ∧ c ⟨e₂, h.edge_mem₂⟩ ≠ c ⟨e₃, h.edge_mem₃⟩

/-- Definitional expansion of `Multigraph.IsBColoring`. -/
theorem isBColoring_def (G : Graph α β) (c : E(G) → C) :
    IsBColoring G c =
      ((∀ ⦃e₁ e₂ : E(G)⦄ ⦃x : α⦄, e₁ ≠ e₂ → G.Inc e₁ x → G.Inc e₂ x → c e₁ ≠ c e₂) ∧
        ∀ ⦃v₀ v₁ v₂ v₃ : α⦄ ⦃e₀ e₁ e₂ e₃ : β⦄ (h : IsFourCycle G v₀ v₁ v₂ v₃ e₀ e₁ e₂ e₃),
          c ⟨e₀, h.edge_mem₀⟩ ≠ c ⟨e₁, h.edge_mem₁⟩ ∧ c ⟨e₀, h.edge_mem₀⟩ ≠ c ⟨e₂, h.edge_mem₂⟩ ∧
          c ⟨e₀, h.edge_mem₀⟩ ≠ c ⟨e₃, h.edge_mem₃⟩ ∧ c ⟨e₁, h.edge_mem₁⟩ ≠ c ⟨e₂, h.edge_mem₂⟩ ∧
          c ⟨e₁, h.edge_mem₁⟩ ≠ c ⟨e₃, h.edge_mem₃⟩ ∧ c ⟨e₂, h.edge_mem₂⟩ ≠ c ⟨e₃, h.edge_mem₃⟩) :=
  (rfl)

/-- `c : E(G) → C` is a $B$-coloring of `G` iff it is a proper coloring of
`Multigraph.bConflictGraph G`. -/
theorem isBColoring_iff_forall_bConflictGraph {G : Graph α β} {c : E(G) → C} :
    IsBColoring G c ↔ ∀ e₁ e₂ : E(G), (bConflictGraph G).Adj e₁ e₂ → c e₁ ≠ c e₂ := by
  constructor
  · intro hc e₁ e₂ hadj; rw [bConflictGraph_adj] at hadj
    rcases hadj with hl | ⟨v₀, v₁, v₂, v₃, e₁', e₃', hcyc⟩
    · obtain ⟨hne, x, hx₁, hx₂⟩ := Graph.lineGraph_adj.mp hl; exact hc.1 hne hx₁ hx₂
    · exact (hc.2 hcyc).2.1
  · intro hc
    refine ⟨fun e₁ e₂ x hne hx₁ hx₂ ↦ hc e₁ e₂ (bConflictGraph_adj.mpr (Or.inl
      (Graph.lineGraph_adj.mpr ⟨hne, x, hx₁, hx₂⟩))), fun v₀ v₁ v₂ v₃ e₀ e₁ e₂ e₃ hcyc ↦ ?_⟩
    have hline : ∀ {a b : E(G)} {v : α}, a.1 ≠ b.1 → G.Inc a.1 v → G.Inc b.1 v → c a ≠ c b :=
      fun hne ha hb ↦ hc _ _ (bConflictGraph_adj.mpr (Or.inl (Graph.lineGraph_adj.mpr
        ⟨fun h ↦ hne (congrArg Subtype.val h), _, ha, hb⟩)))
    exact ⟨hline hcyc.ne₀₁ hcyc.isLink₀.inc_right hcyc.isLink₁.inc_left,
      hc _ _ (bConflictGraph_adj.mpr (Or.inr ⟨v₀, v₁, v₂, v₃, e₁, e₃, hcyc⟩)),
      hline hcyc.rotate.rotate.rotate.ne₀₁.symm hcyc.isLink₀.inc_left hcyc.isLink₃.inc_right,
      hline hcyc.rotate.ne₀₁ hcyc.isLink₁.inc_right hcyc.isLink₂.inc_left,
      hc _ _ (bConflictGraph_adj.mpr (Or.inr ⟨v₁, v₂, v₃, v₀, e₂, e₀, hcyc.rotate⟩)),
      hline hcyc.rotate.rotate.ne₀₁ hcyc.isLink₂.inc_right hcyc.isLink₃.inc_left⟩

/-- Turn a multigraph $B$-coloring into a coloring of `bConflictGraph G`. -/
def IsBColoring.toBConflictColoring {G : Graph α β} {c : E(G) → C} (hc : IsBColoring G c) :
    (bConflictGraph G).Coloring C :=
  Coloring.mk c fun {_ _} hadj ↦ isBColoring_iff_forall_bConflictGraph.mp hc _ _ hadj

@[simp]
theorem IsBColoring.toBConflictColoring_apply {G : Graph α β} {c : E(G) → C}
    (hc : IsBColoring G c) (e : E(G)) : hc.toBConflictColoring e = c e := (rfl)

/-- Turn a coloring of `bConflictGraph G` into a multigraph $B$-coloring of `G`. -/
theorem IsBColoring.ofBConflictColoring {G : Graph α β} (c : (bConflictGraph G).Coloring C) :
    IsBColoring G c := isBColoring_iff_forall_bConflictGraph.mpr fun _ _ hadj ↦ c.valid hadj

/-- Incident distinct edges receive distinct colors in a multigraph $B$-coloring. -/
theorem IsBColoring.inc_ne {G : Graph α β} {c : E(G) → C} (hc : IsBColoring G c)
    {e₁ e₂ : E(G)} {x : α} (hne : e₁ ≠ e₂) (hx₁ : G.Inc e₁ x) (hx₂ : G.Inc e₂ x) :
    c e₁ ≠ c e₂ := hc.1 hne hx₁ hx₂

/-- Opposite edges on a multigraph $4$-cycle receive distinct colors in a $B$-coloring. -/
theorem IsBColoring.opposite_ne {G : Graph α β} {c : E(G) → C} (hc : IsBColoring G c)
    {e₁ e₂ : E(G)} (ho : AreOppositeInFourCycle G e₁ e₂) : c e₁ ≠ c e₂ :=
  isBColoring_iff_forall_bConflictGraph.mp hc e₁ e₂ (bConflictGraph_adj.mpr (Or.inr ho))

/-- Restricting a $B$-coloring of `G` to a subgraph `H ≤ G` yields a $B$-coloring of `H`. -/
theorem IsBColoring.ofLE {G H : Graph α β} (h : H ≤ G) {c : E(G) → C} (hc : IsBColoring G c) :
    IsBColoring H (fun e ↦ c ⟨e.1, h.edgeSet_mono e.2⟩) :=
  IsBColoring.ofBConflictColoring (hc.toBConflictColoring.comp (bConflictGraphHomOfLE h))

/-- Pulling back a $B$-coloring along a multigraph isomorphism yields a $B$-coloring. -/
theorem IsBColoring.comp_iso {G : Graph α β} {H : Graph α' β'} {c : E(H) → C}
    (hc : IsBColoring H c) (f : G.Iso H) : IsBColoring G (c ∘ f.edgeEquiv) :=
  IsBColoring.ofBConflictColoring (hc.toBConflictColoring.comp (bConflictGraphIso f).toHom)

/-- Post-composing a multigraph $B$-coloring with an injective map yields a $B$-coloring. -/
theorem IsBColoring.compRight_of_injective {G : Graph α β} {c : E(G) → C}
    (hc : IsBColoring G c) {f : C → C'} (hf : Function.Injective f) : IsBColoring G (f ∘ c) :=
  isBColoring_iff_forall_bConflictGraph.mpr fun e₁ e₂ hadj heq ↦
    isBColoring_iff_forall_bConflictGraph.mp hc e₁ e₂ hadj (hf heq)

/-- A multigraph `G` is *$k$-$B$-colorable* if it admits a $B$-coloring using `Fin k`. -/
def IsBColorable (G : Graph α β) (k : ℕ) : Prop := ∃ c : E(G) → Fin k, IsBColoring G c

/-- Definitional expansion of `Multigraph.IsBColorable`. -/
theorem isBColorable_def (G : Graph α β) (k : ℕ) :
    IsBColorable G k = (∃ c : E(G) → Fin k, IsBColoring G c) := (rfl)

/-- `G` is `k`-$B$-colorable iff `bConflictGraph G` is `k`-colorable. -/
theorem isBColorable_iff_colorable_bConflictGraph {G : Graph α β} {k : ℕ} :
    IsBColorable G k ↔ (bConflictGraph G).Colorable k :=
  ⟨fun ⟨_, hc⟩ ↦ ⟨hc.toBConflictColoring⟩, fun ⟨c⟩ ↦ ⟨c, IsBColoring.ofBConflictColoring c⟩⟩

/-- A multigraph $B$-coloring into a finite palette of cardinality at most `k` yields
`IsBColorable G k`. -/
theorem IsBColoring.isBColorable_of_card_le {G : Graph α β} [Fintype C] {c : E(G) → C}
    (hc : IsBColoring G c) {k : ℕ} (hC : Fintype.card C ≤ k) : IsBColorable G k := by
  let f : C → Fin k := fun x ↦ Fin.castLE hC (Fintype.equivFin C x)
  have hf : Function.Injective f := fun x y hxy ↦
    (Fintype.equivFin C).injective (Fin.ext (by simpa [f] using congrArg Fin.val hxy))
  exact ⟨f ∘ c, hc.compRight_of_injective hf⟩

/-- Monotonicity of `Multigraph.IsBColorable` in the number of colors. -/
theorem IsBColorable.mono {G : Graph α β} {k m : ℕ} (hk : IsBColorable G k) (hkm : k ≤ m) :
    IsBColorable G m := isBColorable_iff_colorable_bConflictGraph.mpr
  ((isBColorable_iff_colorable_bConflictGraph.mp hk).mono hkm)

/-- Passing to a subgraph `H ≤ G` preserves `Multigraph.IsBColorable`. -/
theorem IsBColorable.ofLE {G H : Graph α β} (h : H ≤ G) {k : ℕ} (hk : IsBColorable G k) :
    IsBColorable H k := isBColorable_iff_colorable_bConflictGraph.mpr
  ((isBColorable_iff_colorable_bConflictGraph.mp hk).of_hom (bConflictGraphHomOfLE h))

/-- Multigraph isomorphisms preserve `Multigraph.IsBColorable`. -/
theorem isBColorable_iff_of_iso {G : Graph α β} {H : Graph α' β'} (f : G.Iso H) {k : ℕ} :
    IsBColorable G k ↔ IsBColorable H k := by
  rw [isBColorable_iff_colorable_bConflictGraph, isBColorable_iff_colorable_bConflictGraph]
  exact colorable_congr (bConflictGraphIso f)

/-- The *$B$-chromatic index* $q_B(G)$ of `G` (defaulting to `0` if not finitely $B$-colorable). -/
noncomputable def bChromaticNumber (G : Graph α β) : ℕ := sInf {k : ℕ | IsBColorable G k}

/-- Definitional expansion of `Multigraph.bChromaticNumber`. -/
theorem bChromaticNumber_def (G : Graph α β) :
    bChromaticNumber G = sInf {k : ℕ | IsBColorable G k} := (rfl)

/-- `bChromaticNumber G` equals `(bConflictGraph G).chromaticNumber.toNat`. -/
theorem bChromaticNumber_eq_chromaticNumber_toNat (G : Graph α β) :
    bChromaticNumber G = (bConflictGraph G).chromaticNumber.toNat :=
  sInf_eq_chromaticNumber_toNat (bConflictGraph G) isBColorable_iff_colorable_bConflictGraph

/-- If `G` is `k`-$B$-colorable, then `bChromaticNumber G ≤ k`. -/
theorem IsBColorable.bChromaticNumber_le {G : Graph α β} {k : ℕ} (hk : IsBColorable G k) :
    bChromaticNumber G ≤ k := Nat.sInf_le hk

/-- Every finite-edge multigraph admits a $B$-coloring with `bChromaticNumber G` colors. -/
theorem isBColorable_bChromaticNumber_of_finite (G : Graph α β) [Finite E(G)] :
    IsBColorable G (bChromaticNumber G) := by
  rw [bChromaticNumber_eq_chromaticNumber_toNat, isBColorable_iff_colorable_bConflictGraph]
  exact (bConflictGraph G).colorable_chromaticNumber_of_fintype

/-- For a finite-edge multigraph, `bChromaticNumber G ≤ k` iff `IsBColorable G k`. -/
theorem bChromaticNumber_le_iff_of_finite {G : Graph α β} [Finite E(G)] {k : ℕ} :
    bChromaticNumber G ≤ k ↔ IsBColorable G k :=
  ⟨fun h ↦ (isBColorable_bChromaticNumber_of_finite G).mono h, IsBColorable.bChromaticNumber_le⟩

/-- Multigraph isomorphisms preserve `Multigraph.bChromaticNumber`. -/
theorem bChromaticNumber_eq_of_iso {G : Graph α β} {H : Graph α' β'} (f : G.Iso H) :
    bChromaticNumber G = bChromaticNumber H := by
  rw [bChromaticNumber_eq_chromaticNumber_toNat, bChromaticNumber_eq_chromaticNumber_toNat,
    chromaticNumber_congr (bConflictGraphIso f)]

/-- For a finite-edge multigraph `G`, `H ≤ G` implies `bChromaticNumber H ≤ bChromaticNumber G`. -/
theorem bChromaticNumber_le_of_le {G H : Graph α β} [Finite E(G)] (h : H ≤ G) :
    bChromaticNumber H ≤ bChromaticNumber G :=
  IsBColorable.bChromaticNumber_le ((isBColorable_bChromaticNumber_of_finite G).ofLE h)

/-- Canonical isomorphism between `bConflictGraph (Graph.ofSimpleGraph H)` and
`Papers.«arxiv-2609.02845».bConflictGraph H`. -/
def bConflictGraphOfSimpleGraphIso (H : SimpleGraph α) :
    bConflictGraph (Graph.ofSimpleGraph H) ≃g Papers.arxiv_2609_02845.bConflictGraph H where
  toEquiv := (Graph.lineGraphOfSimpleGraphIso H).toEquiv
  map_rel_iff' {e₁ e₂} := by
    simp only [bConflictGraph_adj, Papers.arxiv_2609_02845.bConflictGraph_adj]
    refine or_congr (Graph.lineGraphOfSimpleGraphIso H).map_rel_iff' ⟨fun ho ↦ ?_, fun ho ↦ ?_⟩
    · obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, he₁, he₂, _, h₂, _, h₄⟩ :=
        areOppositeInFourCycle_iff.mp ho
      refine ⟨a, b, c, d, s(b, c), s(d, a), hab, hac, had, hbc, hbd, hcd, ?_, ?_, ?_, ?_⟩ <;>
        rw [Graph.ofSimpleGraph_isLink]
      · exact ⟨(Graph.coe_lineGraphOfSimpleGraphIso_apply H e₁).symm.trans he₁,
          (Graph.edgeSet_ofSimpleGraph H ▸ e₁.2)⟩
      · exact ⟨rfl, (H.mem_edgeSet).mpr h₂⟩
      · exact ⟨(Graph.coe_lineGraphOfSimpleGraphIso_apply H e₂).symm.trans he₂,
          (Graph.edgeSet_ofSimpleGraph H ▸ e₂.2)⟩
      · exact ⟨rfl, (H.mem_edgeSet).mpr h₄⟩
    · obtain ⟨v₀, v₁, v₂, v₃, e₁', e₃', hcyc⟩ := ho
      have h₀ := hcyc.isLink₀; have h₁ := hcyc.isLink₁
      have h₂ := hcyc.isLink₂; have h₃ := hcyc.isLink₃
      rw [Graph.ofSimpleGraph_isLink] at h₀ h₁ h₂ h₃
      exact areOppositeInFourCycle_iff.mpr ⟨v₀, v₁, v₂, v₃, hcyc.1, hcyc.2.1, hcyc.2.2.1,
        hcyc.2.2.2.1, hcyc.2.2.2.2.1, hcyc.2.2.2.2.2.1,
        (Graph.coe_lineGraphOfSimpleGraphIso_apply H e₁).trans h₀.1,
        (Graph.coe_lineGraphOfSimpleGraphIso_apply H e₂).trans h₂.1,
        (H.mem_edgeSet).mp (h₀.1 ▸ h₀.2), (H.mem_edgeSet).mp (h₁.1 ▸ h₁.2),
        (H.mem_edgeSet).mp (h₂.1 ▸ h₂.2), (H.mem_edgeSet).mp (h₃.1 ▸ h₃.2)⟩

@[simp]
theorem bConflictGraphOfSimpleGraphIso_apply (H : SimpleGraph α)
    (e : E(Graph.ofSimpleGraph H)) :
    bConflictGraphOfSimpleGraphIso H e = Graph.ofSimpleGraphEdgeSetEquiv H e :=
  Subtype.ext ((Graph.coe_lineGraphOfSimpleGraphIso_apply H e).trans
    (Graph.coe_ofSimpleGraphEdgeSetEquiv_apply H e).symm)

/-- Bridge: `Graph.ofSimpleGraph H` is `k`-$B$-colorable iff `H` is `k`-$B$-colorable. -/
theorem isBColorable_ofSimpleGraph_iff {H : SimpleGraph α} {k : ℕ} :
    IsBColorable (Graph.ofSimpleGraph H) k ↔
      Papers.arxiv_2609_02845.IsBColorable H k := by
  rw [isBColorable_iff_colorable_bConflictGraph,
    Papers.arxiv_2609_02845.isBColorable_iff_colorable_bConflictGraph]
  exact colorable_congr (bConflictGraphOfSimpleGraphIso H)

/-- Bridge: the $B$-chromatic index of `Graph.ofSimpleGraph H` equals `bChromaticNumber H`. -/
@[simp]
theorem bChromaticNumber_ofSimpleGraph (H : SimpleGraph α) :
    bChromaticNumber (Graph.ofSimpleGraph H) =
      Papers.arxiv_2609_02845.bChromaticNumber H := by
  rw [bChromaticNumber_eq_chromaticNumber_toNat,
    Papers.arxiv_2609_02845.bChromaticNumber_eq_chromaticNumber_toNat,
    chromaticNumber_congr (bConflictGraphOfSimpleGraphIso H)]

private lemma inc_reachable {G : Graph α β} {e : β} {x y : α} (hx : G.Inc e x) (hy : G.Inc e y) :
    G.Reachable x y := by
  obtain ⟨z, hxz⟩ := hx
  rcases hy.eq_or_eq_of_isLink hxz with rfl | rfl <;>
    [exact Graph.Reachable.refl hxz.left_mem; exact hxz.reachable]

private lemma component_edge_apply_eq {G : Graph α β} {k : ℕ}
    (col : ∀ C : G.ConnectedComponent, E(C.1) → Fin k) {C₁ C₂ : G.ConnectedComponent}
    (h : C₁ = C₂) (e : β) (he₁ : e ∈ E(C₁.1)) (he₂ : e ∈ E(C₂.1)) :
    col C₁ ⟨e, he₁⟩ = col C₂ ⟨e, he₂⟩ := by subst h; rfl

/-- A multigraph is `k`-$B$-colorable iff each of its connected components is `k`-$B$-colorable. -/
theorem isBColorable_iff_forall_connectedComponent {G : Graph α β} {k : ℕ} :
    IsBColorable G k ↔ ∀ C : G.ConnectedComponent, IsBColorable C.1 k := by
  refine ⟨fun hk C ↦ hk.ofLE C.property.le, fun hcomp ↦ ?_⟩
  classical
  choose col hcol using hcomp
  let edgeVtx (e : E(G)) : α := (G.exists_isLink_of_mem_edgeSet e.2).choose
  have edgeInc (e : E(G)) : G.Inc e.1 (edgeVtx e) :=
    let h := (G.exists_isLink_of_mem_edgeSet e.2).choose_spec; ⟨h.choose, h.choose_spec⟩
  let edgeComp (e : E(G)) : G.ConnectedComponent :=
    G.connectedComponentOf (edgeVtx e) (edgeInc e).vertex_mem
  have edgeMem (e : E(G)) : e.1 ∈ E((edgeComp e).1) :=
    (edgeComp e).property.isClosedSubgraph.closed (edgeInc e)
      (G.mem_vertexSet_connectedComponentOf_self (edgeInc e).vertex_mem)
  refine ⟨fun e ↦ col (edgeComp e) ⟨e.1, edgeMem e⟩,
    isBColoring_iff_forall_bConflictGraph.mpr fun e₁ e₂ hadj ↦ ?_⟩
  have hreach : G.Reachable (edgeVtx e₁) (edgeVtx e₂) := by
    rw [bConflictGraph_adj] at hadj; rcases hadj with hl | ⟨_, _, _, _, _, _, hcyc⟩
    · obtain ⟨_, _, hx₁, hx₂⟩ := Graph.lineGraph_adj.mp hl
      exact (inc_reachable (edgeInc e₁) hx₁).trans (inc_reachable hx₂ (edgeInc e₂))
    · exact ((inc_reachable (edgeInc e₁) hcyc.isLink₀.inc_left).trans
        (hcyc.isLink₀.reachable.trans hcyc.isLink₁.reachable)).trans
          (inc_reachable hcyc.isLink₂.inc_left (edgeInc e₂))
  have hcomp_eq : edgeComp e₁ = edgeComp e₂ :=
    (G.connectedComponentOf_eq_connectedComponentOf_iff
      (edgeInc e₁).vertex_mem (edgeInc e₂).vertex_mem).mpr hreach
  have he₂_mem : e₂.1 ∈ E((edgeComp e₁).1) := hcomp_eq ▸ edgeMem e₂
  rw [component_edge_apply_eq col hcomp_eq.symm e₂.1 (edgeMem e₂) he₂_mem]
  have hcl := (edgeComp e₁).property.isClosedSubgraph
  refine isBColoring_iff_forall_bConflictGraph.mp (hcol (edgeComp e₁))
    ⟨e₁.1, edgeMem e₁⟩ ⟨e₂.1, he₂_mem⟩ (bConflictGraph_adj.mpr ?_)
  rw [bConflictGraph_adj] at hadj; rcases hadj with hl | ⟨v₀, v₁, v₂, v₃, e₁', e₃', hcyc⟩
  · obtain ⟨hne, x, hx₁, hx₂⟩ := Graph.lineGraph_adj.mp hl
    have hxV : x ∈ V((edgeComp e₁).1) :=
      (G.mem_vertexSet_connectedComponentOf_iff _).mpr (inc_reachable (edgeInc e₁) hx₁)
    exact Or.inl (Graph.lineGraph_adj.mpr
      ⟨fun heq ↦ hne (Subtype.ext (congrArg (Subtype.val : E((edgeComp e₁).1) → β) heq)), x,
        (hcl.inc_congr hxV).mpr hx₁, (hcl.inc_congr hxV).mpr hx₂⟩)
  · have hv₀ : v₀ ∈ V((edgeComp e₁).1) := (G.mem_vertexSet_connectedComponentOf_iff _).mpr
      (inc_reachable (edgeInc e₁) hcyc.isLink₀.inc_left)
    have hv₁ := (hcl.mem_iff_of_isLink hcyc.isLink₀).mp hv₀
    have hv₂ := (hcl.mem_iff_of_isLink hcyc.isLink₁).mp hv₁
    have hv₃ := (hcl.mem_iff_of_isLink hcyc.isLink₂).mp hv₂
    exact Or.inr ⟨v₀, v₁, v₂, v₃, e₁', e₃', hcyc.1, hcyc.2.1, hcyc.2.2.1, hcyc.2.2.2.1,
      hcyc.2.2.2.2.1, hcyc.2.2.2.2.2.1, (hcl.isLink_congr hv₀).mpr hcyc.isLink₀,
      (hcl.isLink_congr hv₁).mpr hcyc.isLink₁, (hcl.isLink_congr hv₂).mpr hcyc.isLink₂,
      (hcl.isLink_congr hv₃).mpr hcyc.isLink₃⟩

end MultigraphBColoring

section ComponentElimination
variable {α β : Type*}

/-- Predicate asserting that no connected component of a multigraph `G` is isomorphic to the simple
complete bipartite graph $K_{\Delta,\Delta}$. -/
def HasNoKDeltaDeltaComponent (G : Graph α β) (Δ : ℕ) : Prop :=
  ∀ C : G.ConnectedComponent,
    IsEmpty (C.1.Iso (Graph.ofSimpleGraph (completeBipartiteGraph (Fin Δ) (Fin Δ))))

/-- Definitional expansion of `Multigraph.HasNoKDeltaDeltaComponent`. -/
theorem hasNoKDeltaDeltaComponent_def (G : Graph α β) (Δ : ℕ) :
    HasNoKDeltaDeltaComponent G Δ =
      (∀ C : G.ConnectedComponent,
        IsEmpty (C.1.Iso (Graph.ofSimpleGraph (completeBipartiteGraph (Fin Δ) (Fin Δ))))) := (rfl)

private lemma degree_ofSimpleGraph_completeBipartiteGraph {Δ : ℕ}
    (x : (Graph.ofSimpleGraph (completeBipartiteGraph (Fin Δ) (Fin Δ))).vertexSet) :
    (Graph.ofSimpleGraph (completeBipartiteGraph (Fin Δ) (Fin Δ))).degree x.1 = Δ := by
  classical
  rw [Graph.degree_ofSimpleGraph]
  rw [← SimpleGraph.ncard_neighborSet]
  rcases x.1 with i | j
  · rw [show (completeBipartiteGraph (Fin Δ) (Fin Δ)).neighborSet (.inl i) = Set.range .inr from
      by ext (a | b) <;> simp, Set.ncard_range_of_injective Sum.inr_injective, Nat.card_fin]
  · rw [show (completeBipartiteGraph (Fin Δ) (Fin Δ)).neighborSet (.inr j) = Set.range .inl from
      by ext (a | b) <;> simp, Set.ncard_range_of_injective Sum.inl_injective, Nat.card_fin]

/-- Deleting any edge set `F` from a loopless finite-edge multigraph of maximum degree at most
`Δ` preserves the absence of a $K_{\Delta,\Delta}$ component. -/
theorem HasNoKDeltaDeltaComponent.deleteEdges {G : Graph α β} [G.Loopless] [Finite E(G)]
    {Δ : ℕ} (hdeg : ∀ v, G.degree v ≤ Δ) (hno : HasNoKDeltaDeltaComponent G Δ) (F : Set β) :
    HasNoKDeltaDeltaComponent (G.deleteEdges F) Δ := by
  intro C
  refine ⟨fun Φ ↦ ?_⟩
  let H := G.deleteEdges F
  have hHG : H ≤ G := Graph.deleteEdges_le
  have hCG : C.1 ≤ G := C.property.le.trans hHG
  have hC_closed : C.1 ≤c G := by
    refine Graph.IsClosedSubgraph.mk' hCG fun e x hinc hxC ↦ ?_
    have hdeg_C : C.1.degree x = Δ := by
      have h := Φ.degree_eq ⟨x, hxC⟩
      have hK := degree_ofSimpleGraph_completeBipartiteGraph (Φ.vertexEquiv ⟨x, hxC⟩)
      exact (hK ▸ h).symm
    have hL_C : C.1.Loopless := Graph.Loopless.anti hCG
    have hfin_G : (G.incidenceSet x).Finite := G.finite_incidenceSet x
    have hsub : C.1.incidenceSet x ⊆ G.incidenceSet x := fun _ he ↦ he.mono hCG
    have hcard_C : (C.1.incidenceSet x).ncard = Δ := by
      rw [← hdeg_C, Graph.degree_eq_incidenceCount, Graph.incidenceCount_def]
    have hcard_G : (G.incidenceSet x).ncard ≤ Δ := by
      rw [← Graph.incidenceCount_def, ← Graph.degree_eq_incidenceCount]; exact hdeg x
    have heq : C.1.incidenceSet x = G.incidenceSet x :=
      Set.eq_of_subset_of_ncard_le hsub (hcard_C.symm ▸ hcard_G) hfin_G
    exact (heq.ge hinc).edge_mem
  obtain ⟨x₀, hx₀⟩ := C.property.nonempty
  let D : G.ConnectedComponent := G.connectedComponentOf x₀ (hCG.vertexSet_mono hx₀)
  have hsubV : V(C.1) ⊆ V(D.1) := fun y hy ↦ by
    rw [G.mem_vertexSet_connectedComponentOf_iff (hCG.vertexSet_mono hx₀)]
    have hreach := (Graph.Hom.ofLE hCG).map_reachable (C.property.connected.reachable hx₀ hy)
    simpa using hreach
  have hCD_le : C.1 ≤ D.1 := D.property.isInducedSubgraph.le_of_le_subset hCG hsubV
  have hCD_closed : C.1 ≤c D.1 := hC_closed.anti_right hCD_le D.property.le
  have hCD_eq : C.1 = D.1 :=
    D.property.connected.ext_of_isClosedSubgraph hCD_closed C.property.nonempty
  exact (hno D).elim (hCD_eq ▸ Φ)

end ComponentElimination

end Multigraph

end Papers.arxiv_2609_02845
