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

public import PaperLib.Combinatorics.EdgeColoring.Vizing
public import PaperLib.Combinatorics.SimpleGraph.Degeneracy

/-!
# Simple-Graph $B$-Colorings, Codegree, Edge Conflict Counts, Deficit, and False Twins

Foundational definitions and APIs for edge $B$-colorings of simple graphs (`SimpleGraph V`),
codegree $\Delta_2(G)$, opposite-edge counts $\gamma_G(uv)$, $B$-conflict degree $\kappa_G(uv)$,
edge deficit $D(uv)$, false twins, and complete bipartite graphs $K_{d,t}$, following Xiaoxue Hu,
Jiangxu Kong, and Yiqiao Wang, *Degeneracy bounds, stability, and a sharp gap for $B$-colorings*
(`arXiv:2609.02845`).

## Main declarations

- **Simple-graph $B$-colorings**: `AreOppositeInFourCycle`, `bConflictGraph`,
  `bConflictGraphHomOfLE`, `bConflictGraphIso`, `IsBColoring`,
  `isBColoring_iff_forall_bConflictGraph`, `IsBColorable`,
  `isBColorable_iff_colorable_bConflictGraph`, `bChromaticNumber`,
  `bChromaticNumber_eq_chromaticNumber_toNat`, `chromaticNumber_bConflictGraph_of_finite`,
  `isBColorable_bChromaticNumber_of_finite`, `bChromaticNumber_le_iff_of_finite`,
  `le_bChromaticNumber_iff_of_finite`, `bChromaticNumber_eq_of_iso`, `bChromaticNumber_le_of_le`,
  `bChromaticNumber_le_of_isContained`.
- **Codegree, conflicts, deficit, twins, $K_{d,t}$**: `maxCodegree`, `codegree_le_maxCodegree`,
  `maxCodegree_le_iff`, `maxCodegree_le_maxDegree`, `maxCodegree_eq_of_iso`, `oppositeEdgesFinset`,
  `oppositeCount`, `oppositeCount_symm`, `oppositeCount_le_mul`,
  `areOppositeInFourCycle_iff_mem_oppositeEdgesFinset`, `bConflictDegree`, `bConflictDegree_eq`,
  `bConflictDegree_le`, `edgeDeficit`, `edgeDeficit_symm`, `oppositeCount_add_edgeDeficit`,
  `edgeDeficit_ge_iff`, `IsFalseTwin`, `falseTwinSetoid`, `isDegenerate_completeBipartiteGraph`,
  `maxDegree_completeBipartiteGraph`, `bConflictGraph_completeBipartiteGraph_eq_top`,
  `bChromaticNumber_completeBipartiteGraph`.

## Source correspondence

Corresponds to
`Degeneracy_bounds_stability_and_a_sharp_gap_for_B-coloring.tex`:
- `\label{sec:intro}`: $B$-colorings, $\Gamma_B(G)$, $q_B(G)$, $\Delta_2(G)$, false twins.
- `\label{cor:deg-equality}`, `\label{sec:conclusion}`: complete bipartite graph invariants.
- `\label{sec:star}`: $\mathcal{E}_G(A_{uv}, B_{uv})$, $\gamma_G(uv)$, $\kappa_G(uv)$, $D(uv)$.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2609_02845

/-- Auxiliary helper expressing `sInf {k | P k}` as `G.chromaticNumber.toNat`. -/
theorem sInf_eq_chromaticNumber_toNat {ι : Type*} (G : SimpleGraph ι)
    {P : ℕ → Prop} (hiff : ∀ {k}, P k ↔ G.Colorable k) :
    sInf {k : ℕ | P k} = G.chromaticNumber.toNat := by
  by_cases hne : {k : ℕ | P k}.Nonempty
  · obtain ⟨m, hm⟩ := hne
    rw [(hiff.mp hm).chromaticNumber_eq_sInf, ENat.toNat_natCast]
    congr 1; ext k; exact hiff
  · have htop : G.chromaticNumber = ⊤ := by
      by_contra hnt
      obtain ⟨m, hm⟩ := chromaticNumber_ne_top_iff_exists.mp hnt
      exact hne ⟨m, hiff.mpr hm⟩
    rw [htop, ENat.toNat_top, Set.not_nonempty_iff_eq_empty.mp hne, Nat.sInf_empty]

/-! ### 1. Simple-Graph $4$-Cycles, Conflict Graph, and $B$-Colorings -/
section BColoring
variable {V W C C' : Type*}

/-- Two edges `e₁, e₂ : G.edgeSet` are *opposite in a $4$-cycle* if four distinct vertices
`a, b, c, d` form a $4$-cycle `a - b - c - d - a` with `e₁ = s(a, b)` and `e₂ = s(c, d)`. -/
def AreOppositeInFourCycle (G : SimpleGraph V) (e₁ e₂ : G.edgeSet) : Prop :=
  ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    e₁.1 = s(a, b) ∧ e₂.1 = s(c, d) ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a

/-- Definitional expansion of `AreOppositeInFourCycle`. -/
theorem areOppositeInFourCycle_def (G : SimpleGraph V) (e₁ e₂ : G.edgeSet) :
    AreOppositeInFourCycle G e₁ e₂ =
      (∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        e₁.1 = s(a, b) ∧ e₂.1 = s(c, d) ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) := (rfl)

/-- Logical characterization of `AreOppositeInFourCycle`. -/
theorem areOppositeInFourCycle_iff {G : SimpleGraph V} {e₁ e₂ : G.edgeSet} :
    AreOppositeInFourCycle G e₁ e₂ ↔
      ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        e₁.1 = s(a, b) ∧ e₂.1 = s(c, d) ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a := by
  exact Iff.rfl

/-- Symmetry of `AreOppositeInFourCycle`. -/
theorem areOppositeInFourCycle_symm {G : SimpleGraph V} {e₁ e₂ : G.edgeSet}
    (h : AreOppositeInFourCycle G e₁ e₂) : AreOppositeInFourCycle G e₂ e₁ := by
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, he₁, he₂, h₁, h₂, h₃, h₄⟩ := h
  exact ⟨c, d, a, b, hcd, hac.symm, hbc.symm, had.symm, hbd.symm, hab, he₂, he₁, h₃, h₄, h₁, h₂⟩

/-- Commutativity of `AreOppositeInFourCycle`. -/
theorem areOppositeInFourCycle_comm {G : SimpleGraph V} (e₁ e₂ : G.edgeSet) :
    AreOppositeInFourCycle G e₁ e₂ ↔ AreOppositeInFourCycle G e₂ e₁ :=
  ⟨areOppositeInFourCycle_symm, areOppositeInFourCycle_symm⟩

/-- Edges opposite in a $4$-cycle are distinct. -/
theorem areOppositeInFourCycle_ne {G : SimpleGraph V} {e₁ e₂ : G.edgeSet}
    (h : AreOppositeInFourCycle G e₁ e₂) : e₁ ≠ e₂ := by
  obtain ⟨a, b, c, d, _, hac, had, _, _, _, he₁, he₂, _⟩ := h; intro heq
  rcases Sym2.eq_iff.mp (he₁.symm.trans ((congrArg Subtype.val heq).trans he₂)) with
    ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [exact hac rfl; exact had rfl]

/-- Characterization of `AreOppositeInFourCycle` via endpoints and cross-edges. -/
theorem areOppositeInFourCycle_iff_exists_adj {G : SimpleGraph V} {e₁ e₂ : G.edgeSet} :
    AreOppositeInFourCycle G e₁ e₂ ↔ ∃ a b c d : V,
      e₁.1 = s(a, b) ∧ e₂.1 = s(c, d) ∧ a ≠ c ∧ b ≠ d ∧ G.Adj b c ∧ G.Adj d a := by
  refine ⟨fun ⟨a, b, c, d, _, hac, _, _, hbd, _, he₁, he₂, _, hbc, _, hda⟩ ↦
    ⟨a, b, c, d, he₁, he₂, hac, hbd, hbc, hda⟩, fun ⟨a, b, c, d, he₁, he₂, hac, hbd, hbc, hda⟩ ↦ ?_⟩
  have hab : G.Adj a b := (G.mem_edgeSet).mp (he₁ ▸ e₁.2)
  have hcd : G.Adj c d := (G.mem_edgeSet).mp (he₂ ▸ e₂.2)
  exact ⟨a, b, c, d, hab.ne, hac, hda.ne', hbc.ne, hbd, hcd.ne, he₁, he₂, hab, hbc, hcd, hda⟩

/-- Characterization of edges opposite to `⟨s(u, v), huv⟩` on a $4$-cycle. -/
theorem areOppositeInFourCycle_mk_iff {G : SimpleGraph V} {u v : V} (huv : G.Adj u v)
    (f : G.edgeSet) : AreOppositeInFourCycle G ⟨s(u, v), huv⟩ f ↔
      ∃ a b : V, G.Adj u a ∧ a ≠ v ∧ G.Adj v b ∧ b ≠ u ∧ f.1 = s(a, b) := by
  constructor
  · rintro ⟨a, b, c, d, _, hac, _, _, hbd, _, he₁, he₂, _, hbc', _, hda'⟩
    rw [Sym2.eq_iff] at he₁; rcases he₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨d, c, hda'.symm, hbd.symm, hbc', hac.symm, by rw [he₂, Sym2.eq_swap]⟩
    · exact ⟨c, d, hbc', hac.symm, hda'.symm, hbd.symm, he₂⟩
  · rintro ⟨a, b, hua, hav, hvb, hbu, hf⟩
    exact areOppositeInFourCycle_iff_exists_adj.mpr
      ⟨u, v, b, a, rfl, by rw [hf, Sym2.eq_swap], hbu.symm, hav.symm, hvb, hua.symm⟩

/-- Monotonicity of `AreOppositeInFourCycle` under spanning subgraphs. -/
theorem AreOppositeInFourCycle.mono {G H : SimpleGraph V} (h : H ≤ G) {e₁ e₂ : H.edgeSet}
    (hopp : AreOppositeInFourCycle H e₁ e₂) :
    AreOppositeInFourCycle G ⟨e₁.1, edgeSet_mono h e₁.2⟩ ⟨e₂.1, edgeSet_mono h e₂.2⟩ := by
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, he₁, he₂, h₁, h₂, h₃, h₄⟩ := hopp
  exact ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, he₁, he₂, h h₁, h h₂, h h₃, h h₄⟩

/-- The $B$-conflict graph $\Gamma_B(G)$ on `G.edgeSet`: incident or opposite on a $4$-cycle. -/
def bConflictGraph (G : SimpleGraph V) : SimpleGraph G.edgeSet where
  Adj e₁ e₂ := G.lineGraph.Adj e₁ e₂ ∨ AreOppositeInFourCycle G e₁ e₂
  symm := ⟨fun _ _ h ↦ h.elim (fun hl ↦ Or.inl hl.symm)
    (fun ho ↦ Or.inr (areOppositeInFourCycle_symm ho))⟩
  loopless := ⟨fun e h ↦ h.elim (G.lineGraph.loopless.irrefl e)
    (fun ho ↦ areOppositeInFourCycle_ne ho rfl)⟩

/-- Adjacency characterization for `bConflictGraph`. -/
@[simp, grind =]
theorem bConflictGraph_adj {G : SimpleGraph V} {e₁ e₂ : G.edgeSet} :
    (bConflictGraph G).Adj e₁ e₂ ↔ G.lineGraph.Adj e₁ e₂ ∨ AreOppositeInFourCycle G e₁ e₂ :=
  Iff.rfl

private lemma areOppositeInFourCycle_map_hom {G : SimpleGraph V} {H : SimpleGraph W}
    (f : H →g G) (hf : Function.Injective f) {e₁ e₂ : H.edgeSet}
    (ho : AreOppositeInFourCycle H e₁ e₂) :
    AreOppositeInFourCycle G (f.mapEdgeSet e₁) (f.mapEdgeSet e₂) := by
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, he₁, he₂, h₁, h₂, h₃, h₄⟩ := ho
  exact ⟨f a, f b, f c, f d, hf.ne hab, hf.ne hac, hf.ne had, hf.ne hbc, hf.ne hbd, hf.ne hcd,
    by simp [Hom.mapEdgeSet, he₁], by simp [Hom.mapEdgeSet, he₂],
    f.map_adj h₁, f.map_adj h₂, f.map_adj h₃, f.map_adj h₄⟩

private def bConflictGraphHomOfInjective {G : SimpleGraph V} {H : SimpleGraph W} (f : H →g G)
    (hf : Function.Injective f) : bConflictGraph H →g bConflictGraph G where
  toFun := f.mapEdgeSet
  map_rel' {e₁ e₂} hadj := by
    rw [bConflictGraph_adj] at hadj ⊢
    exact hadj.elim (fun hl ↦ Or.inl ((Copy.toLineGraphEmbedding ⟨f, hf⟩).toHom.map_adj hl))
      (fun ho ↦ Or.inr (areOppositeInFourCycle_map_hom f hf ho))

/-- A spanning subgraph inclusion `H ≤ G` induces `bConflictGraph H →g bConflictGraph G`. -/
def bConflictGraphHomOfLE {G H : SimpleGraph V} (h : H ≤ G) :
    bConflictGraph H →g bConflictGraph G where
  toFun e := ⟨e.1, edgeSet_mono h e.2⟩
  map_rel' {e₁ e₂} hadj := by
    rw [bConflictGraph_adj] at hadj ⊢
    rcases hadj with hl | ho
    · obtain ⟨hne, v, hv₁, hv₂⟩ := lineGraph_adj_iff_exists.mp hl
      exact Or.inl (lineGraph_adj_iff_exists.mpr
        ⟨fun heq ↦ hne (Subtype.ext (congrArg (Subtype.val : G.edgeSet → Sym2 V) heq)),
          v, hv₁, hv₂⟩)
    · exact Or.inr (ho.mono h)

@[simp]
theorem bConflictGraphHomOfLE_apply {G H : SimpleGraph V} (h : H ≤ G) (e : H.edgeSet) :
    bConflictGraphHomOfLE h e = ⟨e.1, edgeSet_mono h e.2⟩ := (rfl)

/-- A graph isomorphism induces an isomorphism of $B$-conflict graphs. -/
def bConflictGraphIso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    bConflictGraph G ≃g bConflictGraph H where
  toEquiv := e.mapEdgeSet
  map_rel_iff' {e₁ e₂} := by
    simp only [bConflictGraph_adj]
    refine or_congr (e.lineGraph.map_rel_iff' (a := e₁) (b := e₂)) ⟨fun ho ↦ ?_, fun ho ↦ ?_⟩
    · simpa [Iso.mapEdgeSet, Hom.mapEdgeSet, Sym2.map_map] using
        areOppositeInFourCycle_map_hom e.symm.toHom e.symm.injective ho
    · exact areOppositeInFourCycle_map_hom e.toHom e.injective ho

@[simp]
theorem bConflictGraphIso_apply {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (x : G.edgeSet) : bConflictGraphIso e x = e.mapEdgeSet x := (rfl)

@[simp]
theorem bConflictGraphIso_symm_apply {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (y : H.edgeSet) : (bConflictGraphIso e).symm y = e.mapEdgeSet.symm y := (rfl)

/-- An edge coloring `c : G.edgeSet → C` is a *$B$-coloring* if it is a proper edge coloring and
opposite edges of every $4$-cycle receive distinct colors. -/
def IsBColoring (G : SimpleGraph V) {C : Type*} (c : G.edgeSet → C) : Prop :=
  G.IsProperEdgeColoring (c : G.EdgeLabeling C) ∧
    ∀ a b c' d : V, a ≠ b → a ≠ c' → a ≠ d → b ≠ c' → b ≠ d → c' ≠ d →
      ∀ (hab : G.Adj a b) (hbc : G.Adj b c') (hcd : G.Adj c' d) (hda : G.Adj d a),
        c ⟨s(a, b), hab⟩ ≠ c ⟨s(c', d), hcd⟩ ∧ c ⟨s(b, c'), hbc⟩ ≠ c ⟨s(d, a), hda⟩

/-- Definitional expansion of `IsBColoring`. -/
theorem isBColoring_def (G : SimpleGraph V) (c : G.edgeSet → C) :
    IsBColoring G c =
      (G.IsProperEdgeColoring (c : G.EdgeLabeling C) ∧
        ∀ a b c' d : V, a ≠ b → a ≠ c' → a ≠ d → b ≠ c' → b ≠ d → c' ≠ d →
          ∀ (hab : G.Adj a b) (hbc : G.Adj b c') (hcd : G.Adj c' d) (hda : G.Adj d a),
            c ⟨s(a, b), hab⟩ ≠ c ⟨s(c', d), hcd⟩ ∧ c ⟨s(b, c'), hbc⟩ ≠ c ⟨s(d, a), hda⟩) := (rfl)

/-- `c : G.edgeSet → C` is a $B$-coloring of `G` iff it is a proper coloring of
`bConflictGraph G`. -/
theorem isBColoring_iff_forall_bConflictGraph {G : SimpleGraph V} {c : G.edgeSet → C} :
    IsBColoring G c ↔ ∀ e₁ e₂ : G.edgeSet, (bConflictGraph G).Adj e₁ e₂ → c e₁ ≠ c e₂ := by
  refine ⟨fun hc e₁ e₂ hadj ↦ ?_, fun hc ↦
    ⟨fun e₁ e₂ hl ↦ hc e₁ e₂ (bConflictGraph_adj.mpr (Or.inl hl)),
     fun a b c' d hab hac had hbc hbd hcd h₁ h₂ h₃ h₄ ↦
      ⟨hc _ _ (bConflictGraph_adj.mpr (Or.inr ⟨a, b, c', d, hab, hac, had, hbc, hbd, hcd,
          rfl, rfl, h₁, h₂, h₃, h₄⟩)),
        hc _ _ (bConflictGraph_adj.mpr (Or.inr ⟨b, c', d, a, hbc, hbd, hab.symm, hcd, hac.symm,
          had.symm, rfl, rfl, h₂, h₃, h₄, h₁⟩))⟩⟩⟩
  rw [bConflictGraph_adj] at hadj
  rcases hadj with hl | ⟨a, b, c', d, hab, hac, had, hbc, hbd, hcd, he₁, he₂, h₁, h₂, h₃, h₄⟩
  · exact hc.1 hl
  · have he₁' : e₁ = ⟨s(a, b), h₁⟩ := Subtype.ext he₁
    have he₂' : e₂ = ⟨s(c', d), h₃⟩ := Subtype.ext he₂
    rw [he₁', he₂']; exact (hc.2 a b c' d hab hac had hbc hbd hcd h₁ h₂ h₃ h₄).1

/-- Proper edge coloring extracted from a $B$-coloring. -/
theorem IsBColoring.proper {G : SimpleGraph V} {c : G.edgeSet → C} (hc : IsBColoring G c) :
    G.IsProperEdgeColoring (c : G.EdgeLabeling C) := hc.1

/-- Two distinct incident edges receive distinct colors in a $B$-coloring. -/
theorem IsBColoring.adj_ne {G : SimpleGraph V} {c : G.edgeSet → C} (hc : IsBColoring G c)
    {u v₁ v₂ : V} (h₁ : G.Adj u v₁) (h₂ : G.Adj u v₂) (hne : v₁ ≠ v₂) :
    c ⟨s(u, v₁), h₁⟩ ≠ c ⟨s(u, v₂), h₂⟩ :=
  fun heq ↦ hne (isProperEdgeColoring_iff_forall_adj.mp hc.proper u v₁ v₂ h₁ h₂ heq)

/-- Opposite edges in a $4$-cycle receive distinct colors in a $B$-coloring. -/
theorem IsBColoring.opposite_ne {G : SimpleGraph V} {c : G.edgeSet → C} (hc : IsBColoring G c)
    {e₁ e₂ : G.edgeSet} (ho : AreOppositeInFourCycle G e₁ e₂) : c e₁ ≠ c e₂ :=
  isBColoring_iff_forall_bConflictGraph.mp hc e₁ e₂ (bConflictGraph_adj.mpr (Or.inr ho))

/-- Characterization of `IsBColoring` from proper edge coloring and `AreOppositeInFourCycle`. -/
theorem IsBColoring.of_proper_and_opposite {G : SimpleGraph V} {c : G.edgeSet → C}
    (hprop : G.IsProperEdgeColoring (c : G.EdgeLabeling C))
    (hopp : ∀ ⦃e₁ e₂ : G.edgeSet⦄, AreOppositeInFourCycle G e₁ e₂ → c e₁ ≠ c e₂) :
    IsBColoring G c :=
  isBColoring_iff_forall_bConflictGraph.mpr fun _ _ hadj ↦
    (bConflictGraph_adj.mp hadj).elim (fun hl ↦ hprop hl) (fun ho ↦ hopp ho)

/-- In a $B$-coloring, all four edges of any $4$-cycle receive pairwise distinct colors. -/
theorem IsBColoring.fourCycle_pairwise_ne {G : SimpleGraph V} {c : G.edgeSet → C}
    (hc : IsBColoring G c) {a b c' d : V} (hab : a ≠ b) (hac : a ≠ c') (had : a ≠ d)
    (hbc : b ≠ c') (hbd : b ≠ d) (hcd : c' ≠ d) (h₁ : G.Adj a b) (h₂ : G.Adj b c')
    (h₃ : G.Adj c' d) (h₄ : G.Adj d a) :
    c ⟨s(a, b), h₁⟩ ≠ c ⟨s(b, c'), h₂⟩ ∧ c ⟨s(a, b), h₁⟩ ≠ c ⟨s(c', d), h₃⟩ ∧
    c ⟨s(a, b), h₁⟩ ≠ c ⟨s(d, a), h₄⟩ ∧ c ⟨s(b, c'), h₂⟩ ≠ c ⟨s(c', d), h₃⟩ ∧
    c ⟨s(b, c'), h₂⟩ ≠ c ⟨s(d, a), h₄⟩ ∧ c ⟨s(c', d), h₃⟩ ≠ c ⟨s(d, a), h₄⟩ := by
  have hopp := hc.2 a b c' d hab hac had hbc hbd hcd h₁ h₂ h₃ h₄
  have hprop := isProperEdgeColoring_iff_forall_adj.mp hc.1
  have hswap : ∀ {x y : V} (hxy : G.Adj x y), c ⟨s(x, y), hxy⟩ = c ⟨s(y, x), hxy.symm⟩ :=
    fun hxy ↦ congrArg c (Subtype.ext Sym2.eq_swap)
  exact ⟨fun heq ↦ hac (hprop b a c' h₁.symm h₂ ((hswap h₁).symm.trans heq)), hopp.1,
    fun heq ↦ hbd (hprop a b d h₁ h₄.symm (heq.trans (hswap h₄))),
    fun heq ↦ hbd (hprop c' b d h₂.symm h₃ ((hswap h₂).symm.trans heq)), hopp.2,
    fun heq ↦ hac.symm (hprop d c' a h₃.symm h₄ ((hswap h₃).symm.trans heq))⟩

/-- Turn a $B$-coloring of `G` into a vertex coloring of `bConflictGraph G`. -/
def IsBColoring.toBConflictColoring {G : SimpleGraph V} {c : G.edgeSet → C}
    (hc : IsBColoring G c) : (bConflictGraph G).Coloring C :=
  Coloring.mk c fun {_ _} hadj ↦ isBColoring_iff_forall_bConflictGraph.mp hc _ _ hadj

@[simp]
theorem IsBColoring.toBConflictColoring_apply {G : SimpleGraph V} {c : G.edgeSet → C}
    (hc : IsBColoring G c) (e : G.edgeSet) : hc.toBConflictColoring e = c e := (rfl)

/-- Turn a vertex coloring of `bConflictGraph G` into a $B$-coloring of `G`. -/
theorem IsBColoring.ofBConflictColoring {G : SimpleGraph V} (c : (bConflictGraph G).Coloring C) :
    IsBColoring G c := isBColoring_iff_forall_bConflictGraph.mpr fun _ _ hadj ↦ c.valid hadj

/-- Restricting a $B$-coloring of `G` to `H ≤ G` yields a $B$-coloring of `H`. -/
theorem IsBColoring.of_le {G H : SimpleGraph V} (h : H ≤ G) {c : G.edgeSet → C}
    (hc : IsBColoring G c) : IsBColoring H (fun e ↦ c ⟨e.1, edgeSet_mono h e.2⟩) :=
  IsBColoring.ofBConflictColoring (hc.toBConflictColoring.comp (bConflictGraphHomOfLE h))

/-- Post-composing a $B$-coloring with an injective map on colors yields a $B$-coloring. -/
theorem IsBColoring.compRight_of_injective {G : SimpleGraph V} {c : G.edgeSet → C}
    (hc : IsBColoring G c) {f : C → C'} (hf : Function.Injective f) : IsBColoring G (f ∘ c) :=
  isBColoring_iff_forall_bConflictGraph.mpr fun e₁ e₂ hadj heq ↦
    isBColoring_iff_forall_bConflictGraph.mp hc e₁ e₂ hadj (hf heq)

/-- Pulling back a $B$-coloring along an injective graph homomorphism yields a $B$-coloring. -/
theorem IsBColoring.of_hom_injective {G : SimpleGraph V} {H : SimpleGraph W}
    {c : G.edgeSet → C} (hc : IsBColoring G c) (f : H →g G) (hf : Function.Injective f) :
    IsBColoring H (c ∘ f.mapEdgeSet) :=
  IsBColoring.ofBConflictColoring (hc.toBConflictColoring.comp (bConflictGraphHomOfInjective f hf))

/-- Pulling back a $B$-coloring along a graph copy `H.Copy G` yields a $B$-coloring of `H`. -/
theorem IsBColoring.of_copy {G : SimpleGraph V} {H : SimpleGraph W} {c : G.edgeSet → C}
    (hc : IsBColoring G c) (f : H.Copy G) : IsBColoring H (c ∘ f.mapEdgeSet) :=
  hc.of_hom_injective f.toHom f.injective

/-- A simple graph `G` is *$k$-$B$-colorable* if it admits a $B$-coloring using `Fin k`. -/
def IsBColorable (G : SimpleGraph V) (k : ℕ) : Prop := ∃ c : G.edgeSet → Fin k, IsBColoring G c

/-- Definitional expansion of `IsBColorable`. -/
theorem isBColorable_def (G : SimpleGraph V) (k : ℕ) :
    IsBColorable G k = (∃ c : G.edgeSet → Fin k, IsBColoring G c) := (rfl)

/-- `G` is `k`-$B$-colorable if and only if `bConflictGraph G` is `k`-colorable. -/
theorem isBColorable_iff_colorable_bConflictGraph {G : SimpleGraph V} {k : ℕ} :
    IsBColorable G k ↔ (bConflictGraph G).Colorable k :=
  ⟨fun ⟨_, hc⟩ ↦ ⟨hc.toBConflictColoring⟩, fun ⟨c⟩ ↦ ⟨c, IsBColoring.ofBConflictColoring c⟩⟩

/-- A $B$-coloring into a finite palette of cardinality at most `k` yields `IsBColorable G k`. -/
theorem IsBColoring.isBColorable_of_card_le {G : SimpleGraph V} [Fintype C] {c : G.edgeSet → C}
    (hc : IsBColoring G c) {k : ℕ} (hC : Fintype.card C ≤ k) : IsBColorable G k := by
  let f : C → Fin k := fun x ↦ Fin.castLE hC (Fintype.equivFin C x)
  have hf : Function.Injective f := fun x y hxy ↦
    (Fintype.equivFin C).injective (Fin.ext (by simpa [f] using congrArg Fin.val hxy))
  exact ⟨f ∘ c, hc.compRight_of_injective hf⟩

/-- A $B$-coloring taking values in a finset `S` of cardinality at most `k` yields
`IsBColorable G k`. -/
theorem IsBColoring.isBColorable_of_mem_finset {G : SimpleGraph V} {S : Finset C}
    {c : G.edgeSet → C} (hc : IsBColoring G c) (hmem : ∀ e, c e ∈ S) {k : ℕ}
    (hS : S.card ≤ k) : IsBColorable G k := by
  let c' : G.edgeSet → S := fun e ↦ ⟨c e, hmem e⟩
  have hc' : IsBColoring G c' := isBColoring_iff_forall_bConflictGraph.mpr fun e₁ e₂ hadj h ↦
    isBColoring_iff_forall_bConflictGraph.mp hc e₁ e₂ hadj (congrArg Subtype.val h)
  exact hc'.isBColorable_of_card_le (by simpa using hS)

/-- Monotonicity of `IsBColorable` in the number of colors. -/
theorem IsBColorable.mono {G : SimpleGraph V} {k m : ℕ} (hk : IsBColorable G k) (hkm : k ≤ m) :
    IsBColorable G m := isBColorable_iff_colorable_bConflictGraph.mpr
  ((isBColorable_iff_colorable_bConflictGraph.mp hk).mono hkm)

/-- Passing to a spanning subgraph preserves `IsBColorable`. -/
theorem IsBColorable.of_le {G H : SimpleGraph V} (h : H ≤ G) {k : ℕ} (hk : IsBColorable G k) :
    IsBColorable H k := isBColorable_iff_colorable_bConflictGraph.mpr
  ((isBColorable_iff_colorable_bConflictGraph.mp hk).of_hom (bConflictGraphHomOfLE h))

/-- Graph isomorphisms preserve `IsBColorable`. -/
theorem isBColorable_iff_of_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {k : ℕ} :
    IsBColorable G k ↔ IsBColorable H k := by
  rw [isBColorable_iff_colorable_bConflictGraph, isBColorable_iff_colorable_bConflictGraph]
  exact colorable_congr (bConflictGraphIso e)

/-- Containment of a copy preserves `IsBColorable` contravariantly. -/
theorem IsBColorable.of_isContained {G : SimpleGraph V} {H : SimpleGraph W} (h : H ⊑ G) {k : ℕ}
    (hk : IsBColorable G k) : IsBColorable H k := isBColorable_iff_colorable_bConflictGraph.mpr
  ((isBColorable_iff_colorable_bConflictGraph.mp hk).of_hom
    (bConflictGraphHomOfInjective h.some.toHom h.some.injective))

/-- The *$B$-chromatic index* $q_B(G)$ of `G` (defaulting to `0` if not finitely $B$-colorable). -/
noncomputable def bChromaticNumber (G : SimpleGraph V) : ℕ := sInf {k : ℕ | IsBColorable G k}

/-- Definitional expansion of `bChromaticNumber`. -/
theorem bChromaticNumber_def (G : SimpleGraph V) :
    bChromaticNumber G = sInf {k : ℕ | IsBColorable G k} := (rfl)

/-- `bChromaticNumber G` equals `(bConflictGraph G).chromaticNumber.toNat`. -/
theorem bChromaticNumber_eq_chromaticNumber_toNat (G : SimpleGraph V) :
    bChromaticNumber G = (bConflictGraph G).chromaticNumber.toNat :=
  sInf_eq_chromaticNumber_toNat (bConflictGraph G) isBColorable_iff_colorable_bConflictGraph

/-- On a finite vertex type, `(bConflictGraph G).chromaticNumber = bChromaticNumber G`. -/
theorem chromaticNumber_bConflictGraph_of_finite [Finite V] (G : SimpleGraph V) :
    (bConflictGraph G).chromaticNumber = bChromaticNumber G := by
  classical
  have : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  rw [bChromaticNumber_eq_chromaticNumber_toNat]
  exact (ENat.natCast_toNat (chromaticNumber_ne_top_iff_exists.mpr
    ⟨Fintype.card G.edgeSet, (bConflictGraph G).colorable_of_fintype⟩)).symm

/-- If `G` is `k`-$B$-colorable, then `bChromaticNumber G ≤ k`. -/
theorem IsBColorable.bChromaticNumber_le {G : SimpleGraph V} {k : ℕ} (hk : IsBColorable G k) :
    bChromaticNumber G ≤ k := Nat.sInf_le hk

/-- Every finite simple graph admits a $B$-coloring with `bChromaticNumber G` colors. -/
theorem isBColorable_bChromaticNumber_of_finite [Finite V] (G : SimpleGraph V) :
    IsBColorable G (bChromaticNumber G) := by
  rw [bChromaticNumber_eq_chromaticNumber_toNat, isBColorable_iff_colorable_bConflictGraph]
  exact (bConflictGraph G).colorable_chromaticNumber_of_fintype

/-- On a finite vertex type, `bChromaticNumber G ≤ k` iff `IsBColorable G k`. -/
theorem bChromaticNumber_le_iff_of_finite [Finite V] {G : SimpleGraph V} {k : ℕ} :
    bChromaticNumber G ≤ k ↔ IsBColorable G k :=
  ⟨fun h ↦ (isBColorable_bChromaticNumber_of_finite G).mono h, IsBColorable.bChromaticNumber_le⟩

/-- On a finite vertex type, `k ≤ bChromaticNumber G` iff every $B$-coloring uses ≥ `k` colors. -/
theorem le_bChromaticNumber_iff_of_finite [Finite V] {G : SimpleGraph V} {k : ℕ} :
    k ≤ bChromaticNumber G ↔ ∀ m, IsBColorable G m → k ≤ m :=
  ⟨fun hk _ hm ↦ hk.trans hm.bChromaticNumber_le,
    fun h ↦ h (bChromaticNumber G) (isBColorable_bChromaticNumber_of_finite G)⟩

/-- Graph isomorphisms preserve `bChromaticNumber`. -/
theorem bChromaticNumber_eq_of_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    bChromaticNumber G = bChromaticNumber H := by
  rw [bChromaticNumber_eq_chromaticNumber_toNat, bChromaticNumber_eq_chromaticNumber_toNat,
    chromaticNumber_congr (bConflictGraphIso e)]

/-- On a finite vertex type, `bChromaticNumber` is monotone under `H ≤ G`. -/
theorem bChromaticNumber_le_of_le [Finite V] {G H : SimpleGraph V} (h : H ≤ G) :
    bChromaticNumber H ≤ bChromaticNumber G :=
  IsBColorable.bChromaticNumber_le ((isBColorable_bChromaticNumber_of_finite G).of_le h)

/-- Containment `H ⊑ G` into a finite graph `G` gives `bChromaticNumber H ≤ bChromaticNumber G`. -/
theorem bChromaticNumber_le_of_isContained [Finite V] {G : SimpleGraph V} {H : SimpleGraph W}
    (h : H ⊑ G) : bChromaticNumber H ≤ bChromaticNumber G :=
  IsBColorable.bChromaticNumber_le ((isBColorable_bChromaticNumber_of_finite G).of_isContained h)

end BColoring

/-! ### 2. Codegree, Edge Conflict Counts, Deficit, False Twins, and $K_{d,t}$ -/
section CodegreeAndDeficit
variable {V W : Type*}

/-- The maximum codegree $\Delta_2(G)$ of a finite simple graph `G`: maximum common neighbors of
two distinct vertices (`0` when `Fintype.card V < 2`). -/
noncomputable def maxCodegree (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] : ℕ := by
  classical exact Finset.univ.offDiag.sup fun p ↦ (G.neighborFinset p.1 ∩ G.neighborFinset p.2).card

/-- Definitional expansion of `maxCodegree`. -/
theorem maxCodegree_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] [DecidableEq V] :
    maxCodegree G =
      Finset.univ.offDiag.sup fun p ↦ (G.neighborFinset p.1 ∩ G.neighborFinset p.2).card := by
  classical rw [maxCodegree]; congr!

/-- On a subsingleton vertex type, `maxCodegree G = 0`. -/
@[simp] theorem maxCodegree_of_subsingleton (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    [Subsingleton V] : maxCodegree G = 0 := by
  classical rw [maxCodegree_def]
  have hoff : (Finset.univ : Finset V).offDiag = ∅ := by ext ⟨x, y⟩; simp [Subsingleton.elim x y]
  simp [hoff]

/-- The codegree of any two distinct vertices is at most `maxCodegree G`. -/
theorem codegree_le_maxCodegree {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    [DecidableEq V] {x y : V} (hxy : x ≠ y) :
    (G.neighborFinset x ∩ G.neighborFinset y).card ≤ maxCodegree G := by
  have hmem : (x, y) ∈ (Finset.univ : Finset V).offDiag :=
    Finset.mem_offDiag.mpr ⟨Finset.mem_univ x, Finset.mem_univ y, hxy⟩
  have hle := Finset.le_sup
    (f := fun p : V × V ↦ (G.neighborFinset p.1 ∩ G.neighborFinset p.2).card) hmem
  simpa only [← maxCodegree_def] using hle

private lemma ncard_commonNeighbors_eq_card_inter {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] [DecidableEq V] (x y : V) :
    (G.commonNeighbors x y).ncard = (G.neighborFinset x ∩ G.neighborFinset y).card := by
  rw [← Set.ncard_coe_finset]; congr 1; ext z; simp [commonNeighbors]

/-- The `Set.ncard` of common neighbors of two distinct vertices is at most `maxCodegree G`. -/
theorem ncard_commonNeighbors_le_maxCodegree {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {x y : V} (hxy : x ≠ y) : (G.commonNeighbors x y).ncard ≤ maxCodegree G := by
  classical rw [ncard_commonNeighbors_eq_card_inter]; exact codegree_le_maxCodegree hxy

/-- Characterization of upper bounds on `maxCodegree G`. -/
theorem maxCodegree_le_iff {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] [DecidableEq V]
    {k : ℕ} : maxCodegree G ≤ k ↔
      ∀ ⦃x y : V⦄, x ≠ y → (G.neighborFinset x ∩ G.neighborFinset y).card ≤ k := by
  refine ⟨fun hk _ _ hxy ↦ (codegree_le_maxCodegree hxy).trans hk, fun h ↦ ?_⟩
  rw [maxCodegree_def]; exact Finset.sup_le fun p hp ↦ h (Finset.mem_offDiag.mp hp).2.2

/-- Characterization of upper bounds on `maxCodegree G` in terms of `Set.ncard`. -/
theorem maxCodegree_le_iff_ncard {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {k : ℕ} :
    maxCodegree G ≤ k ↔ ∀ ⦃x y : V⦄, x ≠ y → (G.commonNeighbors x y).ncard ≤ k := by
  classical
  rw [maxCodegree_le_iff]
  exact forall₃_congr fun x y _ ↦ by rw [ncard_commonNeighbors_eq_card_inter]

/-- `maxCodegree G` is at most `G.maxDegree`. -/
theorem maxCodegree_le_maxDegree (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    maxCodegree G ≤ G.maxDegree := by
  classical
  rw [maxCodegree_le_iff]
  exact fun x _ _ ↦ (Finset.card_le_card Finset.inter_subset_left).trans (G.degree_le_maxDegree x)

private lemma maxCodegree_le_of_iso {A B : Type*} {GA : SimpleGraph A} {GB : SimpleGraph B}
    [Fintype A] [Fintype B] [DecidableRel GA.Adj] [DecidableRel GB.Adj] (φ : GA ≃g GB) :
    maxCodegree GA ≤ maxCodegree GB := by
  rw [maxCodegree_le_iff_ncard]; intro x y hxy
  have himg : φ '' GA.commonNeighbors x y = GB.commonNeighbors (φ x) (φ y) := by
    ext z; simp only [Set.mem_image, commonNeighbors, Set.mem_inter_iff, mem_neighborSet]
    refine ⟨fun ⟨w, ⟨hxw, hyw⟩, hw⟩ ↦ hw ▸ ⟨φ.map_adj_iff.mpr hxw, φ.map_adj_iff.mpr hyw⟩,
      fun ⟨hxz, hyz⟩ ↦ ⟨φ.symm z, ⟨φ.map_adj_iff.mp (by simpa using hxz),
        φ.map_adj_iff.mp (by simpa using hyz)⟩, φ.apply_symm_apply z⟩⟩
  rw [← Set.ncard_image_of_injective (GA.commonNeighbors x y) φ.injective, himg]
  exact ncard_commonNeighbors_le_maxCodegree (φ.injective.ne hxy)

/-- Graph isomorphisms preserve `maxCodegree`. -/
theorem maxCodegree_eq_of_iso {G : SimpleGraph V} {H : SimpleGraph W} [Fintype V] [Fintype W]
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) : maxCodegree G = maxCodegree H :=
  le_antisymm (maxCodegree_le_of_iso e) (maxCodegree_le_of_iso e.symm)

/-- The finset of edges with one endpoint in `G.neighborFinset u \ {v}` and the other in
`G.neighborFinset v \ {u}` (opposite to `s(u, v)` on a $4$-cycle when `G.Adj u v`). -/
noncomputable def oppositeEdgesFinset (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (u v : V) : Finset G.edgeSet := by
  classical exact Finset.univ.filter fun e : G.edgeSet ↦
    ∃ a ∈ G.neighborFinset u \ {v}, ∃ b ∈ G.neighborFinset v \ {u}, e.1 = s(a, b)

@[simp, grind =]
theorem mem_oppositeEdgesFinset {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] {u v : V} {f : G.edgeSet} : f ∈ oppositeEdgesFinset G u v ↔
      ∃ a b : V, G.Adj u a ∧ a ≠ v ∧ G.Adj v b ∧ b ≠ u ∧ f.1 = s(a, b) := by
  classical simp [oppositeEdgesFinset, and_assoc]

/-- Symmetry of `oppositeEdgesFinset`. -/
theorem oppositeEdgesFinset_symm (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (u v : V) :
    oppositeEdgesFinset G u v = oppositeEdgesFinset G v u := by
  ext f; simp only [mem_oppositeEdgesFinset]
  exact ⟨fun ⟨a, b, hua, hav, hvb, hbu, hf⟩ ↦ ⟨b, a, hvb, hbu, hua, hav, by rw [hf, Sym2.eq_swap]⟩,
    fun ⟨b, a, hvb, hbu, hua, hav, hf⟩ ↦ ⟨a, b, hua, hav, hvb, hbu, by rw [hf, Sym2.eq_swap]⟩⟩

/-- The number $\gamma_G(uv)$ of edges opposite to `s(u, v)` on a $4$-cycle in `G`. -/
noncomputable def oppositeCount (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (u v : V) : ℕ := (oppositeEdgesFinset G u v).card

/-- Definitional expansion of `oppositeCount`. -/
theorem oppositeCount_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (u v : V) :
    oppositeCount G u v = (oppositeEdgesFinset G u v).card := (rfl)

/-- Symmetry of `oppositeCount`. -/
theorem oppositeCount_symm (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (u v : V) :
    oppositeCount G u v = oppositeCount G v u := by
  rw [oppositeCount_def, oppositeCount_def, oppositeEdgesFinset_symm]

/-- An edge `f` is opposite to `⟨s(u, v), h⟩` on a $4$-cycle iff
`f ∈ oppositeEdgesFinset G u v`. -/
theorem areOppositeInFourCycle_iff_mem_oppositeEdgesFinset {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] {u v : V} (h : G.Adj u v) (f : G.edgeSet) :
    AreOppositeInFourCycle G ⟨s(u, v), h⟩ f ↔ f ∈ oppositeEdgesFinset G u v := by
  rw [areOppositeInFourCycle_mk_iff, mem_oppositeEdgesFinset]

private lemma card_neighborFinset_sdiff_singleton {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] [DecidableEq V] {u v : V} (h : G.Adj u v) :
    (G.neighborFinset u \ {v}).card = G.degree u - 1 := by
  rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr
    ((mem_neighborFinset G u v).mpr h)), Finset.card_singleton, card_neighborFinset_eq_degree]

/-- Every edge `u - v` has at most `(G.degree u - 1) * (G.degree v - 1)` opposite edges. -/
theorem oppositeCount_le_mul {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {u v : V} (h : G.Adj u v) : oppositeCount G u v ≤ (G.degree u - 1) * (G.degree v - 1) := by
  classical
  let g : V × V → G.edgeSet := fun p ↦
    if hp : G.Adj p.1 p.2 then ⟨s(p.1, p.2), hp⟩ else ⟨s(u, v), h⟩
  let S : Finset (V × V) := (G.neighborFinset u \ {v}) ×ˢ (G.neighborFinset v \ {u})
  have hsub : oppositeEdgesFinset G u v ⊆ S.image g := by
    intro f hf; obtain ⟨a, b, hua, hav, hvb, hbu, hfeq⟩ := mem_oppositeEdgesFinset.mp hf
    have hab : G.Adj a b := (G.mem_edgeSet).mp (hfeq ▸ f.2)
    refine Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr
      ⟨Finset.mem_sdiff.mpr ⟨(mem_neighborFinset G u a).mpr hua, Finset.notMem_singleton.mpr hav⟩,
       Finset.mem_sdiff.mpr ⟨(mem_neighborFinset G v b).mpr hvb, Finset.notMem_singleton.mpr hbu⟩⟩,
      by simp [g, hab, Subtype.ext_iff, hfeq]⟩
  exact (Finset.card_le_card hsub).trans <| (Finset.card_image_le).trans_eq <| by
    rw [Finset.card_product, card_neighborFinset_sdiff_singleton h,
      card_neighborFinset_sdiff_singleton h.symm]

/-- The number $\kappa_G(uv)$ of edges in `G` that $B$-conflict with `⟨s(u, v), h⟩`. -/
noncomputable def bConflictDegree (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    {u v : V} (h : G.Adj u v) : ℕ := by
  classical exact ((bConflictGraph G).neighborFinset ⟨s(u, v), h⟩).card

/-- Definitional expansion of `bConflictDegree`. -/
theorem bConflictDegree_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    {u v : V} (h : G.Adj u v) [Fintype ((bConflictGraph G).neighborSet ⟨s(u, v), h⟩)] :
    bConflictDegree G h = ((bConflictGraph G).neighborFinset ⟨s(u, v), h⟩).card := by
  classical rw [bConflictDegree]; congr!

private lemma bConflictDegree_eq_aux {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    [DecidableEq V] {u v : V} (h : G.Adj u v) :
    (Finset.univ.filter fun f : G.edgeSet ↦ f ≠ ⟨s(u, v), h⟩ ∧ u ∈ f.1).card =
      G.degree u - 1 := by
  rw [← card_neighborFinset_sdiff_singleton h]; symm
  refine Finset.card_bij (fun w hw ↦ ⟨s(u, w), (mem_neighborFinset G u w).mp
    (Finset.mem_sdiff.mp hw).1⟩) ?_ ?_ ?_
  · intro w hw; obtain ⟨hwmem, hwv⟩ := Finset.mem_sdiff.mp hw
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun heq ↦ ?_, Sym2.mem_mk_left u w⟩
    rcases Sym2.eq_iff.mp (congrArg Subtype.val heq) with ⟨_, rfl⟩ | ⟨_, hwu⟩
    · exact (Finset.notMem_singleton.mp hwv) rfl
    · exact ((mem_neighborFinset G u w).mp hwmem).ne hwu.symm
  · intro w₁ hw₁ _ _ heq; rcases Sym2.eq_iff.mp (congrArg Subtype.val heq) with ⟨_, h12⟩ | ⟨_, h21⟩
    · exact h12
    · exact absurd h21.symm ((mem_neighborFinset G u w₁).mp (Finset.mem_sdiff.mp hw₁).1).ne
  · intro f hf; obtain ⟨_, hne, hmem⟩ := Finset.mem_filter.mp hf
    obtain ⟨w, hfw⟩ := Sym2.mem_iff_exists.mp hmem
    exact ⟨w, Finset.mem_sdiff.mpr ⟨(mem_neighborFinset G u w).mpr ((G.mem_edgeSet).mp (hfw ▸ f.2)),
      Finset.notMem_singleton.mpr (fun hw ↦ hne (Subtype.ext (hw ▸ hfw)))⟩, Subtype.ext hfw.symm⟩

/-- Exact formula $\kappa_G(uv) = d_G(u) + d_G(v) - 2 + \gamma_G(uv)$. -/
theorem bConflictDegree_eq {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {u v : V} (h : G.Adj u v) :
    bConflictDegree G h = G.degree u + G.degree v - 2 + oppositeCount G u v := by
  classical
  let e : G.edgeSet := ⟨s(u, v), h⟩
  let S₁ : Finset G.edgeSet := Finset.univ.filter fun f : G.edgeSet ↦ f ≠ e ∧ u ∈ f.1
  let S₂ : Finset G.edgeSet := Finset.univ.filter fun f : G.edgeSet ↦ f ≠ e ∧ v ∈ f.1
  let S₃ : Finset G.edgeSet := oppositeEdgesFinset G u v
  have hset : (bConflictGraph G).neighborFinset e = S₁ ∪ S₂ ∪ S₃ := by
    ext f; rw [mem_neighborFinset, bConflictGraph_adj, lineGraph_adj_iff_exists,
      areOppositeInFourCycle_iff_mem_oppositeEdgesFinset h]
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, S₁, S₂, S₃, e]
    refine ⟨fun hx ↦ hx.elim (fun ⟨hne, w, hw₁, hw₂⟩ ↦ ?_) Or.inr, fun hx ↦ ?_⟩
    · rcases (by simpa using hw₁ : w = u ∨ w = v) with rfl | rfl <;>
        [exact Or.inl (Or.inl ⟨hne.symm, hw₂⟩); exact Or.inl (Or.inr ⟨hne.symm, hw₂⟩)]
    · rcases hx with (⟨hne, hu⟩ | ⟨hne, hv⟩) | hf <;>
        [exact Or.inl ⟨hne.symm, u, Sym2.mem_mk_left u v, hu⟩;
         exact Or.inl ⟨hne.symm, v, Sym2.mem_mk_right u v, hv⟩; exact Or.inr hf]
  have h12 : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun f hf₁ hf₂ ↦ by
    obtain ⟨_, hne, hu⟩ := Finset.mem_filter.mp hf₁; obtain ⟨w, hfw⟩ := Sym2.mem_iff_exists.mp hu
    have hv := (Finset.mem_filter.mp hf₂).2.2; rw [hfw] at hv
    rcases (by simpa using hv : v = u ∨ v = w) with hvu | rfl <;>
      [exact h.ne hvu.symm; exact hne (Subtype.ext hfw)]
  have h123 : Disjoint (S₁ ∪ S₂) S₃ := Finset.disjoint_left.mpr fun f hf₁₂ hf₃ ↦ by
    obtain ⟨a, b, hua, hav, hvb, hbu, hfeq⟩ := mem_oppositeEdgesFinset.mp hf₃
    rcases Finset.mem_union.mp hf₁₂ with hf₁ | hf₂
    · have hu := (Finset.mem_filter.mp hf₁).2.2; rw [hfeq, Sym2.mem_iff] at hu
      rcases hu with rfl | rfl <;> [exact hua.ne rfl; exact hbu rfl]
    · have hv := (Finset.mem_filter.mp hf₂).2.2; rw [hfeq, Sym2.mem_iff] at hv
      rcases hv with rfl | rfl <;> [exact hav rfl; exact hvb.ne rfl]
  have hswap : (⟨s(v, u), h.symm⟩ : G.edgeSet) = e := Subtype.ext Sym2.eq_swap
  have hcard : bConflictDegree G h = (G.degree u - 1) + (G.degree v - 1) + oppositeCount G u v := by
    rw [bConflictDegree_def, hset, Finset.card_union_of_disjoint h123,
      Finset.card_union_of_disjoint h12, bConflictDegree_eq_aux h,
      show S₂.card = G.degree v - 1 from by
        simpa only [S₂, hswap] using bConflictDegree_eq_aux h.symm, oppositeCount_def]
  have hdu := h.degree_pos_left; have hdv := h.degree_pos_right; omega

/-- Upper bound $\kappa_G(uv) \le d_G(u) d_G(v) - 1$ on the $B$-conflict degree of an edge. -/
theorem bConflictDegree_le {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {u v : V} (h : G.Adj u v) : bConflictDegree G h ≤ G.degree u * G.degree v - 1 := by
  rw [bConflictDegree_eq h]; have hdu := h.degree_pos_left; have hdv := h.degree_pos_right
  have hopp := oppositeCount_le_mul h; set a := G.degree u - 1; set b := G.degree v - 1
  rw [show G.degree u = a + 1 by omega, show G.degree v = b + 1 by omega]
  have hmul : (a + 1) * (b + 1) = a * b + a + b + 1 := by
    simp only [Nat.add_mul, Nat.mul_add, one_mul, mul_one]; omega
  omega

/-- The *edge deficit* $D(uv) = (\Delta - 1)^2 - \gamma_G(uv)$ relative to `Δ`. -/
noncomputable def edgeDeficit (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (Δ : ℕ) (u v : V) : ℕ := (Δ - 1) ^ 2 - oppositeCount G u v

/-- Definitional expansion of `edgeDeficit`. -/
theorem edgeDeficit_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (Δ : ℕ) (u v : V) :
    edgeDeficit G Δ u v = (Δ - 1) ^ 2 - oppositeCount G u v := (rfl)

/-- Symmetry of `edgeDeficit`. -/
theorem edgeDeficit_symm (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (Δ : ℕ) (u v : V) :
    edgeDeficit G Δ u v = edgeDeficit G Δ v u := by
  rw [edgeDeficit_def, edgeDeficit_def, oppositeCount_symm]

/-- Under a uniform degree bound `Δ`, `oppositeCount G u v ≤ (Δ - 1) ^ 2` for every edge `uv`. -/
theorem oppositeCount_le_sq_sub_one {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {Δ : ℕ} {u v : V} (h : G.Adj u v) (hΔ : ∀ w, G.degree w ≤ Δ) :
    oppositeCount G u v ≤ (Δ - 1) ^ 2 := (oppositeCount_le_mul h).trans <|
  (Nat.mul_le_mul (Nat.sub_le_sub_right (hΔ u) 1) (Nat.sub_le_sub_right (hΔ v) 1)).trans_eq
    (sq (Δ - 1)).symm

/-- Under uniform degree bound `Δ`, `γ_G(uv) + D(uv) = (Δ - 1)^2` for every edge `uv`. -/
theorem oppositeCount_add_edgeDeficit {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {Δ : ℕ} {u v : V} (h : G.Adj u v) (hΔ : ∀ w, G.degree w ≤ Δ) :
    oppositeCount G u v + edgeDeficit G Δ u v = (Δ - 1) ^ 2 :=
  Nat.add_sub_of_le (oppositeCount_le_sq_sub_one h hΔ)

/-- Lower-bound characterization for `edgeDeficit G Δ u v` under uniform degree bound `Δ`. -/
theorem edgeDeficit_ge_iff {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {Δ k : ℕ} {u v : V} (h : G.Adj u v) (hΔ : ∀ w, G.degree w ≤ Δ) :
    k ≤ edgeDeficit G Δ u v ↔ k + oppositeCount G u v ≤ (Δ - 1) ^ 2 := by
  rw [edgeDeficit_def, Nat.le_sub_iff_add_le (oppositeCount_le_sq_sub_one h hΔ)]

/-- Two vertices `x, y` are *false twins* if `G.neighborSet x = G.neighborSet y`. -/
def IsFalseTwin (G : SimpleGraph V) (x y : V) : Prop := G.neighborSet x = G.neighborSet y

/-- Definitional expansion of `IsFalseTwin`. -/
theorem isFalseTwin_def (G : SimpleGraph V) (x y : V) :
    IsFalseTwin G x y = (G.neighborSet x = G.neighborSet y) := (rfl)

@[simp, grind =]
theorem isFalseTwin_iff {G : SimpleGraph V} {x y : V} :
    IsFalseTwin G x y ↔ G.neighborSet x = G.neighborSet y := (Iff.rfl)

/-- False twins cannot be adjacent in a simple graph. -/
theorem IsFalseTwin.not_adj {G : SimpleGraph V} {x y : V} (h : IsFalseTwin G x y) :
    ¬ G.Adj x y := fun hadj ↦ by
  have hy : y ∈ G.neighborSet y := (isFalseTwin_iff.mp h) ▸ (hadj : y ∈ G.neighborSet x)
  exact G.loopless.irrefl y hy

/-- The equivalence relation partitioning `V` into false-twin classes. -/
def falseTwinSetoid (G : SimpleGraph V) : Setoid V where
  r := IsFalseTwin G
  iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

@[simp]
theorem falseTwinSetoid_iff (G : SimpleGraph V) (x y : V) :
    (falseTwinSetoid G).r x y ↔ IsFalseTwin G x y := (Iff.rfl)

/-- On a finite vertex type with decidable adjacency, `IsFalseTwin G` is decidable. -/
instance instDecidableRelIsFalseTwin [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] :
    DecidableRel (IsFalseTwin G) := fun x y ↦
  decidable_of_iff (∀ z : V, G.Adj x z ↔ G.Adj y z) <| by
    rw [isFalseTwin_iff, Set.ext_iff]
    rfl

/-- On a finite vertex type with decidable adjacency, `(falseTwinSetoid G).r` is decidable. -/
instance instDecidableRelFalseTwinSetoid [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] :
    DecidableRel (falseTwinSetoid G).r :=
  inferInstanceAs (DecidableRel (IsFalseTwin G))

/-- The complete bipartite graph `completeBipartiteGraph (Fin d) (Fin Δ)` is `d`-degenerate. -/
theorem isDegenerate_completeBipartiteGraph (d Δ : ℕ) :
    (completeBipartiteGraph (Fin d) (Fin Δ)).IsDegenerate d := by
  refine IsSubgraphDegenerate.isDegenerate fun S _ hSne ↦ ?_
  by_cases hr : ∃ j : Fin Δ, Sum.inr j ∈ S
  · obtain ⟨j, hj⟩ := hr; refine ⟨Sum.inr j, hj, ?_⟩
    have hsub : {w ∈ S | (completeBipartiteGraph (Fin d) (Fin Δ)).Adj (Sum.inr j) w} ⊆
        Set.range Sum.inl := by rintro (i | j') ⟨_, hadj⟩ <;> [exact ⟨i, rfl⟩; simp at hadj]
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans_eq
      (by rw [Set.ncard_range_of_injective Sum.inl_injective, Nat.card_fin])
  · obtain ⟨v, hv⟩ := hSne; refine ⟨v, hv, ?_⟩
    have hempty : {w ∈ S | (completeBipartiteGraph (Fin d) (Fin Δ)).Adj v w} = ∅ := by
      ext w; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hw hadj; rcases v with i | j
      · rcases w with i' | j' <;> [simp at hadj; exact hr ⟨j', hw⟩]
      · exact hr ⟨j, hv⟩
    rw [hempty, Set.ncard_empty]; exact Nat.zero_le _

/-- When `1 ≤ d ≤ Δ`, the maximum degree of `completeBipartiteGraph (Fin d) (Fin Δ)` is `Δ`. -/
theorem maxDegree_completeBipartiteGraph {d Δ : ℕ} (hd : 1 ≤ d) (hdΔ : d ≤ Δ)
    [DecidableRel (completeBipartiteGraph (Fin d) (Fin Δ)).Adj] :
    (completeBipartiteGraph (Fin d) (Fin Δ)).maxDegree = Δ := by
  have hdeg_inl : ∀ i : Fin d, (completeBipartiteGraph (Fin d) (Fin Δ)).degree (.inl i) = Δ := by
    intro i; rw [← ncard_neighborSet, show (completeBipartiteGraph (Fin d) (Fin Δ)).neighborSet
      (.inl i) = Set.range .inr from by ext (a | b) <;> simp,
      Set.ncard_range_of_injective Sum.inr_injective, Nat.card_fin]
  have hdeg_inr : ∀ j : Fin Δ, (completeBipartiteGraph (Fin d) (Fin Δ)).degree (.inr j) = d := by
    intro j; rw [← ncard_neighborSet, show (completeBipartiteGraph (Fin d) (Fin Δ)).neighborSet
      (.inr j) = Set.range .inl from by ext (a | b) <;> simp,
      Set.ncard_range_of_injective Sum.inl_injective, Nat.card_fin]
  refine le_antisymm (maxDegree_le_of_forall_degree_le _ _ fun v ↦ ?_)
    ((hdeg_inl ⟨0, hd⟩).symm.le.trans (degree_le_maxDegree _ _))
  rcases v with i | j <;> [rw [hdeg_inl i]; exact (hdeg_inr j).trans_le hdΔ]

/-- Every pair of distinct edges in `completeBipartiteGraph V W` $B$-conflicts
(`bConflictGraph = ⊤`). -/
@[simp]
theorem bConflictGraph_completeBipartiteGraph_eq_top (V W : Type*) :
    bConflictGraph (completeBipartiteGraph V W) = ⊤ := by
  ext e₁ e₂; simp only [top_adj, bConflictGraph_adj]
  refine ⟨fun hadj ↦ hadj.elim (fun hl ↦ hl.ne) areOppositeInFourCycle_ne, fun hne ↦ ?_⟩
  rcases e₁ with ⟨e₁, he₁⟩; rcases e₂ with ⟨e₂, he₂⟩
  obtain ⟨⟨v₁, w₁⟩, hv₁w₁⟩ := (edgeSet_completeBipartiteGraph (W₁ := V) (W₂ := W)).subset he₁
  obtain ⟨⟨v₂, w₂⟩, hv₂w₂⟩ := (edgeSet_completeBipartiteGraph (W₁ := V) (W₂ := W)).subset he₂
  dsimp only at hv₁w₁ hv₂w₂
  by_cases hv : v₁ = v₂
  · left; refine lineGraph_adj_iff_exists.mpr ⟨hne, Sum.inl v₁,
      by change Sum.inl v₁ ∈ e₁; rw [← hv₁w₁]; exact Sym2.mem_mk_left _ _,
      by change Sum.inl v₁ ∈ e₂; rw [← hv₂w₂, ← hv]; exact Sym2.mem_mk_left _ _⟩
  · by_cases hw : w₁ = w₂
    · left; refine lineGraph_adj_iff_exists.mpr ⟨hne, Sum.inr w₁,
        by change Sum.inr w₁ ∈ e₁; rw [← hv₁w₁]; exact Sym2.mem_mk_right _ _,
        by change Sum.inr w₁ ∈ e₂; rw [← hv₂w₂, ← hw]; exact Sym2.mem_mk_right _ _⟩
    · exact Or.inr ⟨.inl v₁, .inr w₁, .inl v₂, .inr w₂, Sum.inl_ne_inr,
        fun h ↦ hv (Sum.inl.inj h), Sum.inl_ne_inr, Sum.inr_ne_inl, fun h ↦ hw (Sum.inr.inj h),
        Sum.inl_ne_inr, hv₁w₁.symm, hv₂w₂.symm, by simp, by simp, by simp, by simp⟩

/-- The $B$-chromatic index of `completeBipartiteGraph (Fin d) (Fin t)` is `d * t`. -/
@[simp]
theorem bChromaticNumber_completeBipartiteGraph (d t : ℕ) :
    bChromaticNumber (completeBipartiteGraph (Fin d) (Fin t)) = d * t := by
  rw [bChromaticNumber_eq_chromaticNumber_toNat, bConflictGraph_completeBipartiteGraph_eq_top,
    chromaticNumber_top_eq_enat_card, ENat.card_coe_set_eq, encard_edgeSet_completeBipartiteGraph,
    ENat.card_eq_coe_natCard, ENat.card_eq_coe_natCard, Nat.card_fin, Nat.card_fin]; norm_cast

end CodegreeAndDeficit

end Papers.arxiv_2609_02845
