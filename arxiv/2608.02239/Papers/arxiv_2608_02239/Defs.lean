module

/- Source paper provenance (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Xiao-Chuan Liu, Boyan Xu, and Xu Yang,
"Linear Lower Bounds for the Modular Chromatic Index", arXiv:2608.02239 (v1),
https://arxiv.org/abs/2608.02239. Original preprint dedicated to the public domain under CC0 1.0
Universal (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
Section 4(b) of https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. -/

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import PaperLib.Combinatorics.EdgeColoring.Vizing

import PaperLib.Combinatorics.EdgeColoring.KernelListColoring

/-!
# Modular Edge-Colorings, Codegree Obstruction, and Pendant Completion

This module formalizes the foundational definitions, the bipartite codegree lower-bound
obstruction, and the pendant-completion lemma from Sections 1 and 2 of Xiao-Chuan Liu, Boyan Xu,
and Xu Yang, *Linear Lower Bounds for the Modular Chromatic Index* (`arXiv:2608.02239v1`,
`modk723.tex`).

## Main declarations

- **Modular edge-colorings and the mod-`k` chromatic index**:
  - `SimpleGraph.IsModEdgeColoring`, `SimpleGraph.isModEdgeColoring_def`,
    `SimpleGraph.isModEdgeColoring_iff`, `SimpleGraph.isModEdgeColoring_iff_degree`,
    `SimpleGraph.IsModEdgeColoring.compRight_of_injective`,
    `SimpleGraph.IsModEdgeColoring.pullback_of_iso`,
    `SimpleGraph.IsProperEdgeColoring.isModEdgeColoring`.
  - `SimpleGraph.ModEdgeColorable`, `SimpleGraph.modEdgeColorable_def`,
    `SimpleGraph.modEdgeColorable_iff`, `SimpleGraph.ModEdgeColorable.mono_right`,
    `SimpleGraph.Iso.modEdgeColorable_iff`, `SimpleGraph.Colorable.modEdgeColorable_of_lineGraph`,
    `SimpleGraph.IsBipartite.modEdgeColorable_maxDegree`, `SimpleGraph.exists_modEdgeColorable`.
  - `SimpleGraph.modChromaticIndex`, `SimpleGraph.modChromaticIndex_def`,
    `SimpleGraph.modEdgeColorable_modChromaticIndex`, `SimpleGraph.modChromaticIndex_le_iff`,
    `SimpleGraph.le_modChromaticIndex_iff`, `SimpleGraph.modChromaticIndex_eq_iff`,
    `SimpleGraph.Iso.modChromaticIndex_eq`, `SimpleGraph.modChromaticIndex_bot`,
    `SimpleGraph.IsBipartite.modChromaticIndex_le_maxDegree`,
    `SimpleGraph.modChromaticIndex_completeBipartiteGraph_punit_fin`.
  - `SimpleGraph.extremalModChromaticIndex`, `SimpleGraph.extremalModChromaticIndex_def`,
    `SimpleGraph.le_extremalModChromaticIndex`, `SimpleGraph.extremalModChromaticIndex_le_iff`.
  - `SimpleGraph.BotlerColucciKohayakawaBound`, `SimpleGraph.botlerColucciKohayakawaBound_def`,
    `SimpleGraph.botlerColucciKohayakawaBound_iff`,
    `SimpleGraph.botlerColucciKohayakawaBound_iff_forall_finite`,
    `SimpleGraph.BipartiteBotlerColucciKohayakawaBound`,
    `SimpleGraph.bipartiteBotlerColucciKohayakawaBound_def`,
    `SimpleGraph.bipartiteBotlerColucciKohayakawaBound_iff`,
    `SimpleGraph.bipartiteBotlerColucciKohayakawaBound_iff_forall_finite`,
    `SimpleGraph.BotlerColucciKohayakawaBound.bipartite`.
- **Key codegree obstruction**:
  - `SimpleGraph.le_modChromaticIndex_of_codegree`, `SimpleGraph.modChromaticIndex_eq_of_codegree`.
- **Pendant completion and hypothesis sharpness**:
  - `SimpleGraph.attachPendants`, `SimpleGraph.attachPendants_def`,
    `SimpleGraph.instDecidableRelAttachPendantsAdj`, `SimpleGraph.attachPendants_adj_inl_inl`,
    `SimpleGraph.attachPendants_adj_inl_inr`, `SimpleGraph.attachPendants_adj_inr_inl`,
    `SimpleGraph.attachPendants_adj_inr_inr`, `SimpleGraph.degree_attachPendants_inl`,
    `SimpleGraph.degree_attachPendants_inr`,
    `SimpleGraph.neighborFinset_attachPendants_inter_map_inl`,
    `SimpleGraph.card_neighborFinset_attachPendants_inter_map_inl`,
    `SimpleGraph.IsBipartiteWith.attachPendants`, `SimpleGraph.IsBipartite.attachPendants`.
  - `SimpleGraph.IsPendantExtensionOn`, `SimpleGraph.isPendantExtensionOn_def`,
    `SimpleGraph.isPendantExtensionOn_iff`, `SimpleGraph.isPendantExtensionOn_attachPendants`.
  - `SimpleGraph.maxDegree_attachPendants_completion`,
    `SimpleGraph.modChromaticIndex_attachPendants_completion`,
    `SimpleGraph.exists_pendantExtension_maxDegree_eq_modChromaticIndex`.
  - `SimpleGraph.pathThreeGraph`, `SimpleGraph.pathThreeGraph_def`,
    `SimpleGraph.instDecidableRelPathThreeGraphAdj`, `SimpleGraph.pathThreeGraph_adj`,
    `SimpleGraph.modChromaticIndex_le_two_of_isPendantExtensionOn_pathThreeGraph`,
    `SimpleGraph.completion_counterexample_without_card_eq`.

## Source correspondence

- `modk723.tex`, Section 1 (lines 84–95, 111):
  `IsModEdgeColoring`, `ModEdgeColorable`, `modChromaticIndex`, `extremalModChromaticIndex`, and
  `modChromaticIndex_completeBipartiteGraph_punit_fin`.
- `modk723.tex`, Conjecture 1.1 (lines 126–133): `BotlerColucciKohayakawaBound` and
  `BipartiteBotlerColucciKohayakawaBound`.
- `modk723.tex`, Lemma 2.1 (lines 263–334): `le_modChromaticIndex_of_codegree` and
  `modChromaticIndex_eq_of_codegree`.
- `modk723.tex`, Lemma 2.2 (lines 537–590): `attachPendants`, `IsPendantExtensionOn`,
  `maxDegree_attachPendants_completion`, `modChromaticIndex_attachPendants_completion`,
  `exists_pendantExtension_maxDegree_eq_modChromaticIndex`, and
  `completion_counterexample_without_card_eq`.

## Formalization Notes

- **Omitted cardinality hypothesis in Lemma 2.2 (`arXiv:2608.02239v1`, lines 537–590)**: The
  stated hypotheses omit the cardinality equality `|W| = n` (together with the standing modulus
  condition `k ≥ 2`). Its proof applies Lemma 2.1, whose condition (1) explicitly requires
  `|W| = n`, and every invocation of Lemma 2.2 in Section 2 (lines 679 and 748) constructs `W` with
  `|W| = n` and `k ≥ 2`. Without `|W| = n`, the connected bipartite path `P_3` (`pathThreeGraph`)
  with bipartition `X = {0}`, `W = {1, 2}` at `k = 2`, `n = 3` satisfies all stated hypotheses of
  Lemma 2.2 (`k + 1 ≤ n ≤ 2k`, `|W| ≥ 2`, degrees in `X` at most `2`, degrees in `W` at most `3`,
  and `1 ≥ 2(n - k) - 1` common neighbor in `X`), yet every pendant extension `G` on `W` with
  `Δ(G) = 3` satisfies `χ'_2(G) ≤ 2 < 3` (`completion_counterexample_without_card_eq`). Adding
  `W.card = n` and `2 ≤ k` yields the sharp repaired statement
  (`exists_pendantExtension_maxDegree_eq_modChromaticIndex`).
-/

@[expose] public section

namespace Papers.arxiv_2608_02239

open Finset SimpleGraph

/-! ### 1. Modular edge-colorings and the mod-`k` chromatic index -/

section ModEdgeColoring

variable {V W α β : Type*}

/-- An edge labeling `C : G.EdgeLabeling α` is a *`1 mod k` edge-coloring* of `G` if in every
color class `C.labelGraph c`, every vertex incident to at least one edge of color `c` has a finite
neighborhood of cardinality congruent to `1` modulo `k`. -/
def IsModEdgeColoring (G : SimpleGraph V) (k : ℕ) (C : G.EdgeLabeling α) : Prop :=
  ∀ (c : α) (v : V), (∃ u, (C.labelGraph c).Adj v u) →
    ((C.labelGraph c).neighborSet v).Finite ∧ ((C.labelGraph c).neighborSet v).ncard ≡ 1 [MOD k]

/-- Definitional expansion of `Papers.arxiv_2608_02239.IsModEdgeColoring`. -/
lemma isModEdgeColoring_def (G : SimpleGraph V) (k : ℕ) (C : G.EdgeLabeling α) :
    IsModEdgeColoring G k C ↔
      ∀ (c : α) (v : V), (∃ u, (C.labelGraph c).Adj v u) →
        ((C.labelGraph c).neighborSet v).Finite ∧
          ((C.labelGraph c).neighborSet v).ncard ≡ 1 [MOD k] :=
  Iff.rfl

@[simp, grind =]
theorem isModEdgeColoring_iff {G : SimpleGraph V} {k : ℕ} {C : G.EdgeLabeling α} :
    IsModEdgeColoring G k C ↔
      ∀ (c : α) (v : V), (∃ u, (C.labelGraph c).Adj v u) →
        ((C.labelGraph c).neighborSet v).Finite ∧
          ((C.labelGraph c).neighborSet v).ncard ≡ 1 [MOD k] :=
  Iff.rfl

/-- On a finite graph with decidable adjacency and decidable palette equality, `C` is a `1 mod k`
edge-coloring if and only if every nonzero degree in each color class `C.labelGraph c` is congruent
to `1` modulo `k`. -/
theorem isModEdgeColoring_iff_degree [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    [DecidableEq α] {k : ℕ} {C : G.EdgeLabeling α} :
    IsModEdgeColoring G k C ↔
      ∀ (c : α) (v : V), (C.labelGraph c).degree v ≠ 0 →
        (C.labelGraph c).degree v ≡ 1 [MOD k] := by
  have hncard : ∀ (c : α) (v : V),
      ((C.labelGraph c).neighborSet v).ncard = (C.labelGraph c).degree v := fun c v ↦ by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
  have hpos : ∀ (c : α) (v : V),
      (∃ u, (C.labelGraph c).Adj v u) ↔ (C.labelGraph c).degree v ≠ 0 := fun c v ↦ by
    rw [← Nat.pos_iff_ne_zero, degree_pos_iff_exists_adj]
  refine ⟨fun h c v hdeg ↦ ?_, fun h c v hadj ↦ ⟨Set.toFinite _, ?_⟩⟩
  · rw [← hncard c v]
    exact (h c v ((hpos c v).mpr hdeg)).2
  · rw [hncard c v]
    exact h c v ((hpos c v).mp hadj)

/-- Post-composing a `1 mod k` edge-coloring with an injective map on colors preserves the
`1 mod k` property. -/
theorem IsModEdgeColoring.compRight_of_injective {G : SimpleGraph V} {k : ℕ}
    {C : G.EdgeLabeling α} (hC : IsModEdgeColoring G k C) {f : α → β}
    (hf : Function.Injective f) :
    IsModEdgeColoring G k (C.compRight f) := by
  intro b v ⟨u, hu⟩
  obtain ⟨hvu, hcol⟩ := (EdgeLabeling.labelGraph_adj v u).mp hu
  set a : α := C ⟨s(v, u), hvu⟩
  have hfa : f a = b := hcol
  have hlg : (C.compRight f).labelGraph b = C.labelGraph a := by
    ext x y
    simp only [EdgeLabeling.labelGraph_adj, EdgeLabeling.compRight_apply, ← hfa, hf.eq_iff]
  rw [hlg]
  exact hC a v ⟨u, (EdgeLabeling.labelGraph_adj v u).mpr ⟨hvu, rfl⟩⟩

/-- Pulling back a `1 mod k` edge-coloring along a graph isomorphism yields a `1 mod k`
edge-coloring. -/
theorem IsModEdgeColoring.pullback_of_iso {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
    {C : G.EdgeLabeling α} (hC : IsModEdgeColoring G k C) (φ : H ≃g G) :
    IsModEdgeColoring H k (C.pullback φ.toHom) := by
  intro c v ⟨u, hu⟩
  have himg : φ '' ((C.pullback φ.toHom).labelGraph c).neighborSet v =
      (C.labelGraph c).neighborSet (φ v) := by
    ext w
    simp only [Set.mem_image, mem_neighborSet, EdgeLabeling.labelGraph_adj,
      EdgeLabeling.pullback_apply]
    constructor
    · rintro ⟨z, ⟨hvz, hzcol⟩, rfl⟩
      exact ⟨φ.map_rel_iff.mpr hvz, hzcol⟩
    · rintro ⟨hvw, hwcol⟩
      refine ⟨φ.symm w, ⟨?_, ?_⟩, φ.apply_symm_apply w⟩
      · exact φ.map_rel_iff.mp (by simpa [φ.apply_symm_apply] using hvw)
      · have hmap : φ.toHom.mapEdgeSet ⟨s(v, φ.symm w),
            φ.map_rel_iff.mp (by simpa [φ.apply_symm_apply] using hvw)⟩ =
            ⟨s(φ v, w), hvw⟩ := by
          ext
          simp [φ.apply_symm_apply]
        rwa [hmap]
  obtain ⟨hvz, hzcol⟩ := (EdgeLabeling.labelGraph_adj v u).mp hu
  have hadjG : (C.labelGraph c).Adj (φ v) (φ u) :=
    (EdgeLabeling.labelGraph_adj (φ v) (φ u)).mpr ⟨φ.map_rel_iff.mpr hvz, hzcol⟩
  obtain ⟨hfin, hmod⟩ := hC c (φ v) ⟨φ u, hadjG⟩
  rw [← himg] at hfin hmod
  exact ⟨(Set.finite_image_iff φ.injective.injOn).mp hfin,
    (Set.ncard_image_of_injective _ φ.injective) ▸ hmod⟩

/-- Every proper edge-coloring is a `1 mod k` edge-coloring for every modulus `k`, since every
nonempty color neighborhood is a singleton. -/
theorem IsProperEdgeColoring.isModEdgeColoring {G : SimpleGraph V} {C : G.EdgeLabeling α}
    (hC : G.IsProperEdgeColoring C) (k : ℕ) : IsModEdgeColoring G k C := by
  intro c v ⟨u, hu⟩
  obtain ⟨hvu, hucol⟩ := (EdgeLabeling.labelGraph_adj v u).mp hu
  have hns : (C.labelGraph c).neighborSet v = {u} := by
    ext w
    simp only [mem_neighborSet, EdgeLabeling.labelGraph_adj, Set.mem_singleton_iff]
    refine ⟨fun ⟨hvw, hwcol⟩ ↦ ?_, fun h ↦ h ▸ ⟨hvu, hucol⟩⟩
    exact isProperEdgeColoring_iff_forall_adj.mp hC v w u hvw hvu (hwcol.trans hucol.symm)
  rw [hns]
  exact ⟨Set.finite_singleton u, by rw [Set.ncard_singleton]⟩

end ModEdgeColoring

section ModEdgeColorable

variable {V W : Type*}

/-- A simple graph `G` is *`1 mod k` `n`-edge-colorable* if it admits a `1 mod k` edge-coloring
with palette `Fin n`. -/
def ModEdgeColorable (G : SimpleGraph V) (k n : ℕ) : Prop :=
  ∃ C : G.EdgeLabeling (Fin n), IsModEdgeColoring G k C

/-- Definitional expansion of `Papers.arxiv_2608_02239.ModEdgeColorable`. -/
lemma modEdgeColorable_def (G : SimpleGraph V) (k n : ℕ) :
    ModEdgeColorable G k n ↔ ∃ C : G.EdgeLabeling (Fin n), IsModEdgeColoring G k C :=
  Iff.rfl

@[simp, grind =]
theorem modEdgeColorable_iff {G : SimpleGraph V} {k n : ℕ} :
    ModEdgeColorable G k n ↔ ∃ C : G.EdgeLabeling (Fin n), IsModEdgeColoring G k C :=
  Iff.rfl

/-- Monotonicity of `Papers.arxiv_2608_02239.ModEdgeColorable` in the number of colors. -/
theorem ModEdgeColorable.mono_right {G : SimpleGraph V} {k m n : ℕ}
    (h : ModEdgeColorable G k m) (hmn : m ≤ n) : ModEdgeColorable G k n :=
  let ⟨C, hC⟩ := h
  ⟨C.compRight (Fin.castLE hmn), hC.compRight_of_injective (Fin.castLE_injective hmn)⟩

/-- Graph isomorphisms preserve `1 mod k` `n`-edge-colorability. -/
theorem Iso.modEdgeColorable_iff {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    {k n : ℕ} : ModEdgeColorable G k n ↔ ModEdgeColorable H k n :=
  ⟨fun ⟨C, hC⟩ ↦ ⟨C.pullback φ.symm.toHom, hC.pullback_of_iso φ.symm⟩,
    fun ⟨C, hC⟩ ↦ ⟨C.pullback φ.toHom, hC.pullback_of_iso φ⟩⟩

/-- If the line graph `G.lineGraph` is properly `n`-colorable, then `G` is `1 mod k`
`n`-edge-colorable for every `k`. -/
theorem Colorable.modEdgeColorable_of_lineGraph {G : SimpleGraph V} {n : ℕ}
    (h : G.lineGraph.Colorable n) (k : ℕ) : ModEdgeColorable G k n := by
  obtain ⟨C, hC⟩ := colorable_lineGraph_iff_exists_isProperEdgeColoring.mp h
  exact ⟨C, IsProperEdgeColoring.isModEdgeColoring hC k⟩

/-- Every finite bipartite simple graph is `1 mod k` edge-colorable with `G.maxDegree` colors, via
Kőnig's line-coloring theorem. -/
theorem IsBipartite.modEdgeColorable_maxDegree [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : G.IsBipartite) (k : ℕ) :
    ModEdgeColorable G k G.maxDegree :=
  Colorable.modEdgeColorable_of_lineGraph h.colorable_lineGraph_maxDegree k

/-- Every simple graph on a finite vertex type admits a `1 mod k` edge-coloring with finitely many
colors. -/
theorem exists_modEdgeColorable [Finite V] (G : SimpleGraph V) (k : ℕ) :
    ∃ n : ℕ, ModEdgeColorable G k n := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  exact ⟨G.maxDegree + 1,
    Colorable.modEdgeColorable_of_lineGraph G.colorable_lineGraph_maxDegree_add_one k⟩

end ModEdgeColorable

section ModChromaticIndex

variable {V W : Type*}

/-- The *mod `k` chromatic index* `χ'_k(G)` of a finite simple graph `G`: the minimum number of
colors required for a `1 mod k` edge-coloring of `G`. -/
noncomputable def modChromaticIndex [Finite V] (G : SimpleGraph V) (k : ℕ) : ℕ := by
  classical
  exact Nat.find (exists_modEdgeColorable G k)

/-- Every finite simple graph `G` admits a `1 mod k` edge-coloring with `modChromaticIndex G k`
colors. -/
theorem modEdgeColorable_modChromaticIndex [Finite V] (G : SimpleGraph V) (k : ℕ) :
    ModEdgeColorable G k (modChromaticIndex G k) := by
  classical
  exact Nat.find_spec (exists_modEdgeColorable G k)

/-- For a finite simple graph `G`, `modChromaticIndex G k ≤ n` holds if and only if `G` is
`1 mod k` `n`-edge-colorable. -/
theorem modChromaticIndex_le_iff [Finite V] {G : SimpleGraph V} {k n : ℕ} :
    modChromaticIndex G k ≤ n ↔ ModEdgeColorable G k n := by
  classical
  exact ⟨fun h ↦ (modEdgeColorable_modChromaticIndex G k).mono_right h,
    fun h ↦ Nat.find_min' (exists_modEdgeColorable G k) h⟩

/-- Characterization of `Papers.arxiv_2608_02239.modChromaticIndex` as the infimum of admissible
color counts. -/
lemma modChromaticIndex_def [Finite V] (G : SimpleGraph V) (k : ℕ) :
    modChromaticIndex G k = sInf {n : ℕ | ModEdgeColorable G k n} := by
  refine le_antisymm ?_ (Nat.sInf_le (modEdgeColorable_modChromaticIndex G k))
  have hmem : sInf {n : ℕ | ModEdgeColorable G k n} ∈ {n : ℕ | ModEdgeColorable G k n} :=
    Nat.sInf_mem (exists_modEdgeColorable G k)
  exact modChromaticIndex_le_iff.mpr hmem

/-- Lower-bound characterization of `Papers.arxiv_2608_02239.modChromaticIndex`:
`n ≤ modChromaticIndex G k` holds if and only if `G` admits no `1 mod k` edge-coloring with fewer
than `n` colors. -/
theorem le_modChromaticIndex_iff [Finite V] {G : SimpleGraph V} {k n : ℕ} :
    n ≤ modChromaticIndex G k ↔ ∀ m < n, ¬ ModEdgeColorable G k m := by
  constructor
  · intro h m hm hcol
    exact absurd (modChromaticIndex_le_iff.mpr hcol) (by omega)
  · intro h
    by_contra hlt
    exact h (modChromaticIndex G k) (by omega) (modEdgeColorable_modChromaticIndex G k)

/-- Exact-value characterization of `Papers.arxiv_2608_02239.modChromaticIndex`. -/
theorem modChromaticIndex_eq_iff [Finite V] {G : SimpleGraph V} {k n : ℕ} :
    modChromaticIndex G k = n ↔
      ModEdgeColorable G k n ∧ ∀ m < n, ¬ ModEdgeColorable G k m := by
  rw [le_antisymm_iff, modChromaticIndex_le_iff, le_modChromaticIndex_iff]

/-- Isomorphic finite simple graphs have the same mod `k` chromatic index. -/
theorem Iso.modChromaticIndex_eq [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (k : ℕ) : modChromaticIndex G k = modChromaticIndex H k := by
  simp_rw [modChromaticIndex_def, Iso.modEdgeColorable_iff φ]

/-- The edgeless graph `⊥` on any finite vertex type has mod `k` chromatic index `0`. -/
@[simp]
theorem modChromaticIndex_bot [Finite V] (k : ℕ) :
    modChromaticIndex (⊥ : SimpleGraph V) k = 0 :=
  Nat.eq_zero_of_le_zero (modChromaticIndex_le_iff.mpr
    ⟨fun e ↦ False.elim (by simpa using e.2), fun c ↦ Fin.elim0 c⟩)

/-- For every finite bipartite simple graph `G`, its mod `k` chromatic index is at most its maximum
degree `G.maxDegree`. -/
theorem IsBipartite.modChromaticIndex_le_maxDegree [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : G.IsBipartite) (k : ℕ) :
    modChromaticIndex G k ≤ G.maxDegree :=
  modChromaticIndex_le_iff.mpr (IsBipartite.modEdgeColorable_maxDegree h k)

/-- For every integer `k ≥ 2`, the star graph `K_{1, k}` (`completeBipartiteGraph PUnit (Fin k)`)
has mod `k` chromatic index exactly `k`. -/
theorem modChromaticIndex_completeBipartiteGraph_punit_fin {k : ℕ} (hk : 2 ≤ k) :
    modChromaticIndex (completeBipartiteGraph PUnit (Fin k)) k = k := by
  let G := completeBipartiteGraph PUnit (Fin k)
  refine modChromaticIndex_eq_iff.mpr ⟨?_, ?_⟩
  · let col : G.EdgeLabeling (Fin k) := EdgeLabeling.mk
      (fun x y h ↦ match x, y, h with
        | Sum.inl _, Sum.inr i, _ => i
        | Sum.inr i, Sum.inl _, _ => i
        | Sum.inl _, Sum.inl _, h => False.elim (by simp [G] at h)
        | Sum.inr _, Sum.inr _, h => False.elim (by simp [G] at h))
      (by
        rintro (u | i) (v | j) h
        · exact False.elim (by simp [G] at h)
        · rfl
        · rfl
        · exact False.elim (by simp [G] at h))
    have hprop : G.IsProperEdgeColoring col := by
      rw [isProperEdgeColoring_iff_forall_adj]
      rintro (u | i) (w₁ | j₁) (w₂ | j₂) h₁ h₂ hcol
      · exact False.elim (by simp [G] at h₁)
      · exact False.elim (by simp [G] at h₁)
      · exact False.elim (by simp [G] at h₂)
      · exact congrArg Sum.inr hcol
      · exact congrArg Sum.inl (Subsingleton.elim w₁ w₂)
      · exact False.elim (by simp [G] at h₂)
      · exact False.elim (by simp [G] at h₁)
      · exact False.elim (by simp [G] at h₁)
    exact ⟨col, IsProperEdgeColoring.isModEdgeColoring hprop k⟩
  · intro m hm ⟨C, hC⟩
    classical
    let v₀ : PUnit ⊕ Fin k := Sum.inl PUnit.unit
    let edgeOf : Fin k → G.edgeSet := fun i ↦ ⟨s(v₀, Sum.inr i), by simp [G, v₀]⟩
    have hlt : Fintype.card (Fin m) < Fintype.card (Fin k) := by simpa using hm
    obtain ⟨i, j, hij, hceq⟩ := Fintype.exists_ne_map_eq_of_card_lt (C ∘ edgeOf) hlt
    set c : Fin m := C (edgeOf i)
    have hadj_i : (C.labelGraph c).Adj v₀ (Sum.inr i) :=
      (EdgeLabeling.labelGraph_adj v₀ (Sum.inr i)).mpr ⟨by simp [v₀], rfl⟩
    have hadj_j : (C.labelGraph c).Adj v₀ (Sum.inr j) :=
      (EdgeLabeling.labelGraph_adj v₀ (Sum.inr j)).mpr ⟨by simp [v₀], hceq.symm⟩
    have hmod := isModEdgeColoring_iff_degree.mp hC c v₀
      (Nat.pos_iff_ne_zero.mp ((degree_pos_iff_exists_adj (C.labelGraph c) v₀).mpr
        ⟨Sum.inr i, hadj_i⟩))
    have hpair_sub : ({Sum.inr i, Sum.inr j} : Finset (PUnit ⊕ Fin k)) ⊆
        (C.labelGraph c).neighborFinset v₀ := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact (mem_neighborFinset (C.labelGraph c) v₀ (Sum.inr i)).mpr hadj_i
      · rw [Finset.mem_singleton.mp hx']
        exact (mem_neighborFinset (C.labelGraph c) v₀ (Sum.inr j)).mpr hadj_j
    have hdeg_ge : 2 ≤ (C.labelGraph c).degree v₀ := by
      rw [← card_neighborFinset_eq_degree]
      have hcard2 : ({Sum.inr i, Sum.inr j} : Finset (PUnit ⊕ Fin k)).card = 2 :=
        Finset.card_pair (fun h ↦ hij (Sum.inr.inj h))
      exact hcard2 ▸ Finset.card_le_card hpair_sub
    have hsub_inr : (C.labelGraph c).neighborFinset v₀ ⊆
        (Finset.univ : Finset (Fin k)).map Function.Embedding.inr := by
      intro x hx
      have hxG : G.Adj v₀ x := C.labelGraph_le ((mem_neighborFinset _ v₀ x).mp hx)
      cases x with
      | inl _ => exact False.elim (by simp [G, v₀] at hxG)
      | inr r => exact Finset.mem_map_of_mem Function.Embedding.inr (Finset.mem_univ r)
    have hdeg_le : (C.labelGraph c).degree v₀ ≤ k := by
      rw [← card_neighborFinset_eq_degree]
      exact (Finset.card_le_card hsub_inr).trans (by simp)
    have hrem : (C.labelGraph c).degree v₀ % k = 1 := by
      rw [Nat.ModEq] at hmod
      rwa [Nat.mod_eq_of_lt (by omega : 1 < k)] at hmod
    rcases eq_or_lt_of_le hdeg_le with hkeq | hklt
    · rw [hkeq, Nat.mod_self] at hrem
      omega
    · rw [Nat.mod_eq_of_lt hklt] at hrem
      omega

end ModChromaticIndex

section ExtremalAndConjecture

universe u

/-- The extremal mod `k` chromatic index `χ'_k`: the supremum in `ℕ∞` of `G.modChromaticIndex k`
over all finite simple graphs `G`. -/
noncomputable def extremalModChromaticIndex (k : ℕ) : ℕ∞ :=
  ⨆ (n : ℕ) (G : SimpleGraph (Fin n)), (modChromaticIndex G k : ℕ∞)

/-- Definitional expansion of `Papers.arxiv_2608_02239.extremalModChromaticIndex`. -/
lemma extremalModChromaticIndex_def (k : ℕ) :
    extremalModChromaticIndex k =
      ⨆ (n : ℕ) (G : SimpleGraph (Fin n)), (modChromaticIndex G k : ℕ∞) :=
  rfl

/-- For every finite simple graph `G` in any universe, `(modChromaticIndex G k : ℕ∞)` is bounded
above by `extremalModChromaticIndex k`. -/
theorem le_extremalModChromaticIndex {V : Type u} [Finite V] (G : SimpleGraph V) (k : ℕ) :
    (modChromaticIndex G k : ℕ∞) ≤ extremalModChromaticIndex k := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin V
  rw [Iso.modChromaticIndex_eq (Iso.map e G) k, extremalModChromaticIndex_def]
  exact le_iSup₂ (f := fun (m : ℕ) (H : SimpleGraph (Fin m)) ↦ (modChromaticIndex H k : ℕ∞))
    n (G.map e.toEmbedding)

/-- Upper-bound characterization of `Papers.arxiv_2608_02239.extremalModChromaticIndex`. -/
theorem extremalModChromaticIndex_le_iff {k : ℕ} {m : ℕ∞} :
    extremalModChromaticIndex k ≤ m ↔
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)), (modChromaticIndex G k : ℕ∞) ≤ m :=
  iSup₂_le_iff

/-- **Botler–Colucci–Kohayakawa Bound** (Botler, Colucci, and Kohayakawa, *J. Graph Theory* 102
(2023), 197–200): the assertion that there exists an absolute constant `C` such that
`modChromaticIndex G k ≤ k + C` for every integer `k ≥ 2` and every finite simple graph `G`. -/
def BotlerColucciKohayakawaBound : Prop :=
  ∃ C : ℕ, ∀ k : ℕ, 2 ≤ k → ∀ (n : ℕ) (G : SimpleGraph (Fin n)), modChromaticIndex G k ≤ k + C

/-- Definitional expansion of `Papers.arxiv_2608_02239.BotlerColucciKohayakawaBound`. -/
lemma botlerColucciKohayakawaBound_def :
    BotlerColucciKohayakawaBound ↔
      ∃ C : ℕ, ∀ k : ℕ, 2 ≤ k →
        ∀ (n : ℕ) (G : SimpleGraph (Fin n)), modChromaticIndex G k ≤ k + C :=
  Iff.rfl

@[simp, grind =]
theorem botlerColucciKohayakawaBound_iff :
    BotlerColucciKohayakawaBound ↔
      ∃ C : ℕ, ∀ k : ℕ, 2 ≤ k →
        ∀ (n : ℕ) (G : SimpleGraph (Fin n)), modChromaticIndex G k ≤ k + C :=
  Iff.rfl

/-- Universe-polymorphic characterization of `Papers.arxiv_2608_02239.BotlerColucciKohayakawaBound`
quantifying over all finite vertex types `V : Type u`. -/
theorem botlerColucciKohayakawaBound_iff_forall_finite :
    BotlerColucciKohayakawaBound ↔
      ∃ C : ℕ, ∀ k : ℕ, 2 ≤ k →
        ∀ (V : Type u) [Finite V] (G : SimpleGraph V), modChromaticIndex G k ≤ k + C := by
  refine ⟨fun ⟨C, hC⟩ ↦ ⟨C, fun k hk V _ G ↦ ?_⟩, fun ⟨C, hC⟩ ↦ ⟨C, fun k hk n G ↦ ?_⟩⟩
  · obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin V
    rw [Iso.modChromaticIndex_eq (Iso.map e G) k]
    exact hC k hk n (G.map e.toEmbedding)
  · rw [Iso.modChromaticIndex_eq (Iso.map (Equiv.ulift.{u}.symm) G) k]
    exact hC k hk (ULift.{u} (Fin n)) (G.map Equiv.ulift.{u}.symm.toEmbedding)

/-- **Bipartite Botler–Colucci–Kohayakawa Bound**: the restriction of
`Papers.arxiv_2608_02239.BotlerColucciKohayakawaBound` to finite simple bipartite graphs. -/
def BipartiteBotlerColucciKohayakawaBound : Prop :=
  ∃ C : ℕ, ∀ k : ℕ, 2 ≤ k →
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.IsBipartite → modChromaticIndex G k ≤ k + C

/-- Definitional expansion of `Papers.arxiv_2608_02239.BipartiteBotlerColucciKohayakawaBound`. -/
lemma bipartiteBotlerColucciKohayakawaBound_def :
    BipartiteBotlerColucciKohayakawaBound ↔
      ∃ C : ℕ, ∀ k : ℕ, 2 ≤ k →
        ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.IsBipartite → modChromaticIndex G k ≤ k + C :=
  Iff.rfl

@[simp, grind =]
theorem bipartiteBotlerColucciKohayakawaBound_iff :
    BipartiteBotlerColucciKohayakawaBound ↔
      ∃ C : ℕ, ∀ k : ℕ, 2 ≤ k →
        ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.IsBipartite → modChromaticIndex G k ≤ k + C :=
  Iff.rfl

/-- Universe-polymorphic characterization of
`Papers.arxiv_2608_02239.BipartiteBotlerColucciKohayakawaBound` quantifying over all finite vertex
types `V : Type u`. -/
theorem bipartiteBotlerColucciKohayakawaBound_iff_forall_finite :
    BipartiteBotlerColucciKohayakawaBound ↔
      ∃ C : ℕ, ∀ k : ℕ, 2 ≤ k →
        ∀ (V : Type u) [Finite V] (G : SimpleGraph V),
          G.IsBipartite → modChromaticIndex G k ≤ k + C := by
  refine ⟨fun ⟨C, hC⟩ ↦ ⟨C, fun k hk V _ G hBip ↦ ?_⟩,
    fun ⟨C, hC⟩ ↦ ⟨C, fun k hk n G hBip ↦ ?_⟩⟩
  · obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin V
    let φ := Iso.map e G
    rw [Iso.modChromaticIndex_eq φ k]
    exact hC k hk n (G.map e.toEmbedding) (hBip.of_hom φ.symm.toHom)
  · let φ := Iso.map (Equiv.ulift.{u}.symm) G
    rw [Iso.modChromaticIndex_eq φ k]
    exact hC k hk (ULift.{u} (Fin n)) (G.map Equiv.ulift.{u}.symm.toEmbedding)
      (hBip.of_hom φ.symm.toHom)

/-- The universal Botler–Colucci–Kohayakawa bound implies its bipartite specialization. -/
theorem BotlerColucciKohayakawaBound.bipartite (h : BotlerColucciKohayakawaBound) :
    BipartiteBotlerColucciKohayakawaBound :=
  let ⟨C, hC⟩ := h
  ⟨C, fun k hk n G _ ↦ hC k hk n G⟩

end ExtremalAndConjecture

/-! ### 2. Key codegree obstruction -/

section CodegreeObstruction

private lemma sum_degree_labelGraph_eq_degree {V α : Type*} [Fintype V] [Fintype α]
    [DecidableEq α] {G : SimpleGraph V} [DecidableRel G.Adj] (C : G.EdgeLabeling α) (v : V) :
    ∑ a : α, (C.labelGraph a).degree v = G.degree v := by
  classical
  simp_rw [← card_neighborFinset_eq_degree]
  have hdisj : ((Finset.univ : Finset α) : Set α).PairwiseDisjoint
      (fun a ↦ (C.labelGraph a).neighborFinset v) := by
    intro a _ b _ hab
    refine Finset.disjoint_left.mpr fun u hua hub ↦ hab ?_
    obtain ⟨hvu, ha⟩ := (EdgeLabeling.labelGraph_adj v u).mp
      ((mem_neighborFinset _ v u).mp hua)
    obtain ⟨_, hb⟩ := (EdgeLabeling.labelGraph_adj v u).mp
      ((mem_neighborFinset _ v u).mp hub)
    exact ha.symm.trans hb
  rw [← Finset.card_biUnion hdisj]
  congr 1
  ext u
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_neighborFinset,
    EdgeLabeling.labelGraph_adj]
  exact ⟨fun ⟨a, hvu, _⟩ ↦ hvu, fun hvu ↦ ⟨C ⟨s(v, u), hvu⟩, hvu, rfl⟩⟩

private lemma modEq_one_eq_one_of_le {k d : ℕ} (hk : 2 ≤ k) (hdle : d ≤ k)
    (hmod : d ≡ 1 [MOD k]) : d = 1 := by
  rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 1 < k)] at hmod
  rcases eq_or_lt_of_le hdle with rfl | hlt
  · rw [Nat.mod_self] at hmod
    omega
  · rwa [Nat.mod_eq_of_lt hlt] at hmod

private lemma modEq_one_eq_one_or_add_one {k d : ℕ} (hk : 2 ≤ k)
    (hdlt : d < 2 * k + 1) (hmod : d ≡ 1 [MOD k]) : d = 1 ∨ d = k + 1 := by
  rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 1 < k)] at hmod
  have hdiv : k * (d / k) + d % k = d := Nat.div_add_mod d k
  generalize d / k = q at hdiv
  rw [hmod] at hdiv
  rcases eq_or_ne q 0 with hq0 | hq0
  · rw [hq0, mul_zero, zero_add] at hdiv
    exact Or.inl hdiv.symm
  · rcases eq_or_ne q 1 with hq1 | hq1
    · rw [hq1, mul_one] at hdiv
      exact Or.inr hdiv.symm
    · have hge2 : 2 ≤ q := by omega
      have hge2k : 2 * k ≤ k * q := by
        calc 2 * k = k * 2 := Nat.mul_comm 2 k
          _ ≤ k * q := Nat.mul_le_mul_left k hge2
      omega

/-- **Key Codegree Obstruction (lower bound)**: if `G` is a finite simple bipartite graph with
vertex bipartition `(L, W)` such that `|W| = k + c + 1` (`2 ≤ k`, `c < k`), every `w ∈ W` has
degree `k + c + 1`, `X ⊆ L` has all vertex degrees at most `k`, and every two distinct vertices in
`W` have at least `2c + 1` common neighbors in `X`, then `k + c + 1 ≤ G.modChromaticIndex k`. -/
theorem le_modChromaticIndex_of_codegree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {L W X : Finset V} {k c : ℕ}
    (hk : 2 ≤ k) (hc : c < k)
    (hBip : G.IsBipartiteWith (L : Set V) (W : Set V))
    (hW_card : W.card = k + c + 1)
    (hW_deg : ∀ w ∈ W, G.degree w = k + c + 1)
    (hX_sub : X ⊆ L)
    (hX_deg : ∀ x ∈ X, G.degree x ≤ k)
    (h_codeg : ∀ u ∈ W, ∀ v ∈ W, u ≠ v →
      2 * c + 1 ≤ (G.neighborFinset u ∩ G.neighborFinset v ∩ X).card) :
    k + c + 1 ≤ modChromaticIndex G k := by
  rw [le_modChromaticIndex_iff]
  intro m hm hcol_m
  obtain ⟨C, hC⟩ := hcol_m.mono_right (by omega : m ≤ k + c)
  have hCdeg := isModEdgeColoring_iff_degree.mp hC
  have hX_inj : ∀ x ∈ X, ∀ u v : V,
      (hu : G.Adj u x) → (hv : G.Adj v x) →
        C ⟨s(u, x), hu⟩ = C ⟨s(v, x), hv⟩ → u = v := by
    intro x hx u v hu hv hceq
    set a : Fin (k + c) := C ⟨s(u, x), hu⟩
    have hua : u ∈ (C.labelGraph a).neighborFinset x :=
      (mem_neighborFinset _ x u).mpr ((EdgeLabeling.labelGraph_adj x u).mpr
        ⟨hu.symm, congrArg C (Subtype.ext Sym2.eq_swap)⟩)
    have hva : v ∈ (C.labelGraph a).neighborFinset x :=
      (mem_neighborFinset _ x v).mpr ((EdgeLabeling.labelGraph_adj x v).mpr
        ⟨hv.symm, (congrArg C (Subtype.ext Sym2.eq_swap)).trans hceq.symm⟩)
    have hsub : (C.labelGraph a).neighborFinset x ⊆ G.neighborFinset x := fun z hz ↦
      (mem_neighborFinset G x z).mpr (C.labelGraph_le ((mem_neighborFinset _ x z).mp hz))
    have hd_le : (C.labelGraph a).degree x ≤ k := by
      rw [← card_neighborFinset_eq_degree]
      exact (Finset.card_le_card hsub).trans
        (by rw [card_neighborFinset_eq_degree]; exact hX_deg x hx)
    have hd_pos : 0 < (C.labelGraph a).degree x := by
      rw [← card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨u, hua⟩
    have hd1 : (C.labelGraph a).degree x = 1 :=
      modEq_one_eq_one_of_le hk hd_le (hCdeg a x (Nat.pos_iff_ne_zero.mp hd_pos))
    rw [← card_neighborFinset_eq_degree] at hd1
    exact Finset.card_le_one.mp hd1.le u hua v hva
  have hex_heavy : ∀ w : W, ∃ a : Fin (k + c), (C.labelGraph a).degree w.1 = k + 1 := by
    intro ⟨w, hw⟩
    by_contra hno
    push Not at hno
    have hle1 : ∀ a : Fin (k + c), (C.labelGraph a).degree w ≤ 1 := by
      intro a
      by_cases hd0 : (C.labelGraph a).degree w = 0
      · omega
      · have hsub : (C.labelGraph a).neighborFinset w ⊆ G.neighborFinset w := fun z hz ↦
          (mem_neighborFinset G w z).mpr (C.labelGraph_le ((mem_neighborFinset _ w z).mp hz))
        have hd_le : (C.labelGraph a).degree w ≤ k + c + 1 := by
          rw [← card_neighborFinset_eq_degree]
          exact (Finset.card_le_card hsub).trans
            (by rw [card_neighborFinset_eq_degree, hW_deg w hw])
        rcases modEq_one_eq_one_or_add_one hk (by omega) (hCdeg a w hd0) with h1 | hk1
        · omega
        · exact False.elim (hno a hk1)
    have hsum := sum_degree_labelGraph_eq_degree C w
    have hsum_le : ∑ a : Fin (k + c), (C.labelGraph a).degree w ≤ k + c := by
      calc ∑ a : Fin (k + c), (C.labelGraph a).degree w
          ≤ ∑ _a : Fin (k + c), 1 := Finset.sum_le_sum fun a _ ↦ hle1 a
        _ = k + c := by simp
    rw [hW_deg w hw] at hsum
    omega
  let heavy : W → Fin (k + c) := fun w ↦ Classical.choose (hex_heavy w)
  have hheavy_spec : ∀ w : W, (C.labelGraph (heavy w)).degree w.1 = k + 1 :=
    fun w ↦ Classical.choose_spec (hex_heavy w)
  have hheavy_inj : Function.Injective heavy := by
    intro ⟨u, hu⟩ ⟨v, hv⟩ heq
    by_contra huv_sub
    have huv : u ≠ v := fun h ↦ huv_sub (Subtype.ext h)
    set a : Fin (k + c) := heavy ⟨u, hu⟩
    have hva_deg : (C.labelGraph a).degree v = k + 1 := heq ▸ hheavy_spec ⟨v, hv⟩
    have hua_deg : (C.labelGraph a).degree u = k + 1 := hheavy_spec ⟨u, hu⟩
    let Eu : Finset V := G.neighborFinset u \ (C.labelGraph a).neighborFinset u
    let Ev : Finset V := G.neighborFinset v \ (C.labelGraph a).neighborFinset v
    have hsub_u : (C.labelGraph a).neighborFinset u ⊆ G.neighborFinset u := fun z hz ↦
      (mem_neighborFinset G u z).mpr (C.labelGraph_le ((mem_neighborFinset _ u z).mp hz))
    have hsub_v : (C.labelGraph a).neighborFinset v ⊆ G.neighborFinset v := fun z hz ↦
      (mem_neighborFinset G v z).mpr (C.labelGraph_le ((mem_neighborFinset _ v z).mp hz))
    have hEu_card : Eu.card = c := by
      rw [Finset.card_sdiff_of_subset hsub_u, card_neighborFinset_eq_degree,
        card_neighborFinset_eq_degree, hW_deg u hu, hua_deg]
      omega
    have hEv_card : Ev.card = c := by
      rw [Finset.card_sdiff_of_subset hsub_v, card_neighborFinset_eq_degree,
        card_neighborFinset_eq_degree, hW_deg v hv, hva_deg]
      omega
    have hcommon_sub : G.neighborFinset u ∩ G.neighborFinset v ∩ X ⊆ Eu ∪ Ev := by
      intro x hx
      obtain ⟨huv_mem, hxX⟩ := Finset.mem_inter.mp hx
      obtain ⟨hux_mem, hvx_mem⟩ := Finset.mem_inter.mp huv_mem
      have hxL : x ∈ (L : Set V) := hX_sub hxX
      have hux_ne : u ≠ x := fun h ↦ Set.disjoint_left.mp hBip.disjoint hxL (h ▸ hu)
      by_contra hnot
      rw [Finset.mem_union, not_or] at hnot
      have hux_a : x ∈ (C.labelGraph a).neighborFinset u := by
        by_contra hna
        exact hnot.1 (Finset.mem_sdiff.mpr ⟨hux_mem, hna⟩)
      have hvx_a : x ∈ (C.labelGraph a).neighborFinset v := by
        by_contra hna
        exact hnot.2 (Finset.mem_sdiff.mpr ⟨hvx_mem, hna⟩)
      obtain ⟨hux_adj, hux_col⟩ := (EdgeLabeling.labelGraph_adj u x).mp
        ((mem_neighborFinset _ u x).mp hux_a)
      obtain ⟨hvx_adj, hvx_col⟩ := (EdgeLabeling.labelGraph_adj v x).mp
        ((mem_neighborFinset _ v x).mp hvx_a)
      have hedge_ne : s(u, x) ≠ s(v, x) := by
        intro hsym
        rw [Sym2.eq_iff] at hsym
        rcases hsym with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact huv rfl
        · exact hux_ne rfl
      exact hedge_ne (congrArg (fun w ↦ s(w, x))
        (hX_inj x hxX u v hux_adj hvx_adj (hux_col.trans hvx_col.symm)))
    have hcard_le : (G.neighborFinset u ∩ G.neighborFinset v ∩ X).card ≤ 2 * c := by
      calc (G.neighborFinset u ∩ G.neighborFinset v ∩ X).card
          ≤ (Eu ∪ Ev).card := Finset.card_le_card hcommon_sub
        _ ≤ Eu.card + Ev.card := Finset.card_union_le Eu Ev
        _ = 2 * c := by omega
    have hcard_ge := h_codeg u hu v hv huv
    omega
  have hcardW : Fintype.card W ≤ Fintype.card (Fin (k + c)) :=
    Fintype.card_le_of_injective heavy hheavy_inj
  rw [Fintype.card_coe, hW_card, Fintype.card_fin] at hcardW
  omega

/-- **Key Codegree Obstruction (exact equality)**: under the hypotheses of
`SimpleGraph.le_modChromaticIndex_of_codegree`, if `G.maxDegree = k + c + 1`, then
`G.modChromaticIndex k = k + c + 1`. -/
theorem modChromaticIndex_eq_of_codegree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {L W X : Finset V} {k c : ℕ}
    (hk : 2 ≤ k) (hc : c < k)
    (hBip : G.IsBipartiteWith (L : Set V) (W : Set V))
    (hW_card : W.card = k + c + 1)
    (hW_deg : ∀ w ∈ W, G.degree w = k + c + 1)
    (hX_sub : X ⊆ L)
    (hX_deg : ∀ x ∈ X, G.degree x ≤ k)
    (h_codeg : ∀ u ∈ W, ∀ v ∈ W, u ≠ v →
      2 * c + 1 ≤ (G.neighborFinset u ∩ G.neighborFinset v ∩ X).card)
    (hΔ : G.maxDegree = k + c + 1) :
    modChromaticIndex G k = k + c + 1 :=
  le_antisymm (hΔ ▸ IsBipartite.modChromaticIndex_le_maxDegree hBip.isBipartite k)
    (le_modChromaticIndex_of_codegree hk hc hBip hW_card hW_deg hX_sub hX_deg h_codeg)

end CodegreeObstruction

/-! ### 3. Pendant completion and hypothesis sharpness -/

section AttachPendants

/-- The simple graph obtained from `F : SimpleGraph V` by attaching `p v` new degree-one pendant
vertices adjacent solely to `Sum.inl v` for each `v : V`. -/
def attachPendants {V : Type*} (F : SimpleGraph V) (p : V → ℕ) :
    SimpleGraph (V ⊕ Σ v : V, Fin (p v)) where
  Adj
    | Sum.inl u, Sum.inl v => F.Adj u v
    | Sum.inl v, Sum.inr x => v = x.1
    | Sum.inr x, Sum.inl v => x.1 = v
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨by
    rintro (u | x) (v | y) h
    · exact h.symm
    · exact h.symm
    · exact h.symm
    · exact h⟩
  loopless := ⟨by
    rintro (u | x) h
    · exact F.loopless.irrefl u h
    · exact h⟩

/-- Definitional expansion of `Papers.arxiv_2608_02239.attachPendants` adjacency on arbitrary sum
vertices. -/
lemma attachPendants_def {V : Type*} (F : SimpleGraph V) (p : V → ℕ)
    (a b : V ⊕ Σ v : V, Fin (p v)) :
    (attachPendants F p).Adj a b ↔
      match a, b with
      | Sum.inl u, Sum.inl v => F.Adj u v
      | Sum.inl v, Sum.inr x => v = x.1
      | Sum.inr x, Sum.inl v => x.1 = v
      | Sum.inr _, Sum.inr _ => False := by
  cases a <;> cases b <;> rfl

/-- Computable decidability of adjacency in `attachPendants F p`. -/
instance instDecidableRelAttachPendantsAdj {V : Type*} (F : SimpleGraph V) (p : V → ℕ)
    [DecidableRel F.Adj] [DecidableEq V] :
    DecidableRel (attachPendants F p).Adj
  | Sum.inl u, Sum.inl v => inferInstanceAs (Decidable (F.Adj u v))
  | Sum.inl v, Sum.inr x => inferInstanceAs (Decidable (v = x.1))
  | Sum.inr x, Sum.inl v => inferInstanceAs (Decidable (x.1 = v))
  | Sum.inr _, Sum.inr _ => isFalse not_false

@[simp, grind =]
theorem attachPendants_adj_inl_inl {V : Type*} (F : SimpleGraph V) (p : V → ℕ) (u v : V) :
    (attachPendants F p).Adj (Sum.inl u) (Sum.inl v) ↔ F.Adj u v :=
  Iff.rfl

@[simp, grind =]
theorem attachPendants_adj_inl_inr {V : Type*} (F : SimpleGraph V) (p : V → ℕ) (v : V)
    (x : Σ w : V, Fin (p w)) :
    (attachPendants F p).Adj (Sum.inl v) (Sum.inr x) ↔ v = x.1 :=
  Iff.rfl

@[simp, grind =]
theorem attachPendants_adj_inr_inl {V : Type*} (F : SimpleGraph V) (p : V → ℕ)
    (x : Σ w : V, Fin (p w)) (v : V) :
    (attachPendants F p).Adj (Sum.inr x) (Sum.inl v) ↔ x.1 = v :=
  Iff.rfl

@[simp, grind =]
theorem attachPendants_adj_inr_inr {V : Type*} (F : SimpleGraph V) (p : V → ℕ)
    (x y : Σ w : V, Fin (p w)) :
    (attachPendants F p).Adj (Sum.inr x) (Sum.inr y) ↔ False :=
  Iff.rfl

/-- Each original vertex `Sum.inl v` in `attachPendants F p` has degree `F.degree v + p v`. -/
theorem degree_attachPendants_inl {V : Type*} [Fintype V] [DecidableEq V] (F : SimpleGraph V)
    [DecidableRel F.Adj] (p : V → ℕ) (v : V) :
    (attachPendants F p).degree (Sum.inl v) = F.degree v + p v := by
  let leafEmb : Fin (p v) ↪ V ⊕ Σ w : V, Fin (p w) :=
    ⟨fun i ↦ Sum.inr ⟨v, i⟩, fun i j h ↦ eq_of_heq (Sigma.mk.inj (Sum.inr.inj h)).2⟩
  have hnb : (attachPendants F p).neighborFinset (Sum.inl v) =
      (F.neighborFinset v).map Function.Embedding.inl ∪
        (Finset.univ : Finset (Fin (p v))).map leafEmb := by
    ext z
    cases z with
    | inl u => simp [leafEmb]
    | inr x =>
      rcases x with ⟨w, i⟩
      rw [mem_neighborFinset, attachPendants_adj_inl_inr]
      constructor
      · intro hvw
        subst hvw
        exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩)
      · intro hz
        rcases Finset.mem_union.mp hz with hz₁ | hz₂
        · obtain ⟨u, _, hu⟩ := Finset.mem_map.mp hz₁
          cases hu
        · obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hz₂
          exact (Sigma.mk.inj (Sum.inr.inj hj)).1
  have hdisj : Disjoint ((F.neighborFinset v).map Function.Embedding.inl)
      ((Finset.univ : Finset (Fin (p v))).map leafEmb) := by
    refine Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hz₁
    obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hz₂
    cases hi
  rw [← card_neighborFinset_eq_degree, hnb, Finset.card_union_of_disjoint hdisj,
    Finset.card_map, Finset.card_map, Finset.card_univ, Fintype.card_fin,
    card_neighborFinset_eq_degree]

/-- Every newly attached pendant vertex `Sum.inr x` in `attachPendants F p` has degree `1`. -/
theorem degree_attachPendants_inr {V : Type*} [Fintype V] [DecidableEq V] (F : SimpleGraph V)
    [DecidableRel F.Adj] (p : V → ℕ) (x : Σ v : V, Fin (p v)) :
    (attachPendants F p).degree (Sum.inr x) = 1 := by
  have hnb : (attachPendants F p).neighborFinset (Sum.inr x) = {Sum.inl x.1} := by
    ext z
    cases z with
    | inl v => simp [eq_comm]
    | inr y => simp
  rw [← card_neighborFinset_eq_degree, hnb, Finset.card_singleton]

/-- Common neighbors of `Sum.inl u` and `Sum.inl v` inside `X.map Function.Embedding.inl` in
`attachPendants F p` are the image of the common neighbors of `u` and `v` inside `X` in `F`. -/
theorem neighborFinset_attachPendants_inter_map_inl {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) [DecidableRel F.Adj] (p : V → ℕ) (X : Finset V) (u v : V) :
    (attachPendants F p).neighborFinset (Sum.inl u) ∩
        (attachPendants F p).neighborFinset (Sum.inl v) ∩
        X.map Function.Embedding.inl =
      (F.neighborFinset u ∩ F.neighborFinset v ∩ X).map Function.Embedding.inl := by
  ext z
  cases z with
  | inl x => simp [and_assoc]
  | inr y => simp

/-- Attaching pendant vertices preserves common-neighbor counts inside `X.map Embedding.inl`. -/
theorem card_neighborFinset_attachPendants_inter_map_inl {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) [DecidableRel F.Adj] (p : V → ℕ) (X : Finset V) (u v : V) :
    ((attachPendants F p).neighborFinset (Sum.inl u) ∩
        (attachPendants F p).neighborFinset (Sum.inl v) ∩
        X.map Function.Embedding.inl).card =
      (F.neighborFinset u ∩ F.neighborFinset v ∩ X).card := by
  rw [neighborFinset_attachPendants_inter_map_inl, Finset.card_map]

/-- If `F` has bipartition `(s, t)` and pendants are attached only to vertices in `t`, then
`attachPendants F p` has bipartition `((Sum.inl '' s) ∪ Set.range Sum.inr, Sum.inl '' t)` placing
all newly attached pendants on `s`'s side. -/
theorem IsBipartiteWith.attachPendants {V : Type*} {F : SimpleGraph V} {s t : Set V}
    (h : F.IsBipartiteWith s t) {p : V → ℕ} (hp : ∀ v, v ∉ t → p v = 0) :
    (attachPendants F p).IsBipartiteWith
      ((Sum.inl '' s) ∪ Set.range Sum.inr) (Sum.inl '' t) where
  disjoint := by
    refine Set.disjoint_left.mpr ?_
    rintro _ (⟨u, hu, rfl⟩ | ⟨x, rfl⟩) ⟨w, hw, hw_eq⟩
    · exact Set.disjoint_left.mp h.disjoint hu (Sum.inl.inj hw_eq ▸ hw)
    · cases hw_eq
  mem_of_adj := by
    rintro (u | ⟨w, i⟩) (v | ⟨w', j⟩) hadj
    · rcases h.mem_of_adj hadj with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact Or.inl ⟨Or.inl ⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩⟩
      · exact Or.inr ⟨⟨u, hu, rfl⟩, Or.inl ⟨v, hv, rfl⟩⟩
    · simp only [attachPendants_adj_inl_inr] at hadj
      subst hadj
      have hu : u ∈ t := by
        by_contra hnot
        have hj := j.isLt
        have hp0 := hp u hnot
        omega
      exact Or.inr ⟨⟨u, hu, rfl⟩, Or.inr ⟨⟨u, j⟩, rfl⟩⟩
    · simp only [attachPendants_adj_inr_inl] at hadj
      subst hadj
      have hw : w ∈ t := by
        by_contra hnot
        have hi := i.isLt
        have hp0 := hp w hnot
        omega
      exact Or.inl ⟨Or.inr ⟨⟨w, i⟩, rfl⟩, ⟨w, hw, rfl⟩⟩
    · simp only [attachPendants_adj_inr_inr] at hadj

/-- Attaching arbitrary pendant vertices to any bipartite graph preserves bipartiteness. -/
theorem IsBipartite.attachPendants {V : Type*} {F : SimpleGraph V} (h : F.IsBipartite)
    (p : V → ℕ) : (attachPendants F p).IsBipartite := by
  obtain ⟨c⟩ := h
  have hne : ∀ a : Fin 2, a ≠ a + 1 := by decide
  refine ⟨Coloring.mk (fun z ↦ match z with
    | Sum.inl v => c v
    | Sum.inr x => c x.1 + 1) ?_⟩
  rintro (u | x) (v | y) hadj
  · exact c.valid hadj
  · simp only [attachPendants_adj_inl_inr] at hadj
    exact hadj ▸ hne (c y.1)
  · simp only [attachPendants_adj_inr_inl] at hadj
    exact hadj ▸ (hne (c x.1)).symm
  · simp only [attachPendants_adj_inr_inr] at hadj

/-- A simple graph `G` is a *pendant extension of `F` on `W`* if `G` is isomorphic to
`F.attachPendants p` for some multiplicity function `p : V → ℕ` supported on `W`. -/
def IsPendantExtensionOn {V U : Type*} (F : SimpleGraph V) (W : Set V) (G : SimpleGraph U) :
    Prop :=
  ∃ p : V → ℕ, (∀ v, v ∉ W → p v = 0) ∧ Nonempty (G ≃g attachPendants F p)

/-- Definitional expansion of `Papers.arxiv_2608_02239.IsPendantExtensionOn`. -/
lemma isPendantExtensionOn_def {V U : Type*} (F : SimpleGraph V) (W : Set V)
    (G : SimpleGraph U) :
    IsPendantExtensionOn F W G ↔
      ∃ p : V → ℕ, (∀ v, v ∉ W → p v = 0) ∧ Nonempty (G ≃g attachPendants F p) :=
  Iff.rfl

@[simp, grind =]
theorem isPendantExtensionOn_iff {V U : Type*} {F : SimpleGraph V} {W : Set V}
    {G : SimpleGraph U} :
    IsPendantExtensionOn F W G ↔
      ∃ p : V → ℕ, (∀ v, v ∉ W → p v = 0) ∧ Nonempty (G ≃g attachPendants F p) :=
  Iff.rfl

/-- `attachPendants F p` is tautologically a pendant extension of `F` on `W` whenever `p` vanishes
outside `W`. -/
theorem isPendantExtensionOn_attachPendants {V : Type*} (F : SimpleGraph V) {W : Set V}
    {p : V → ℕ} (hp : ∀ v, v ∉ W → p v = 0) :
    IsPendantExtensionOn F W (attachPendants F p) :=
  ⟨p, hp, ⟨Iso.refl⟩⟩

end AttachPendants

section CompletionLemma

universe u

/-- Explicit maximum-degree evaluation for the canonical pendant completion attaching
`n - F.degree v` leaves to each vertex `v ∈ W`: if `F` is bipartite on `(X, W)` with `W.card = n`
and every `w ∈ W` has `F.degree w ≤ n`, then the completed graph has maximum degree `n`. -/
theorem maxDegree_attachPendants_completion {V : Type u} [Fintype V] [DecidableEq V]
    {F : SimpleGraph V} [DecidableRel F.Adj] {X W : Finset V} {n : ℕ}
    (hBip : F.IsBipartiteWith (X : Set V) (W : Set V))
    (hW_card : W.card = n)
    (hW_deg : ∀ w ∈ W, F.degree w ≤ n) :
    (attachPendants F (fun v ↦ if v ∈ W then n - F.degree v else 0)).maxDegree = n := by
  let p : V → ℕ := fun v ↦ if v ∈ W then n - F.degree v else 0
  let G := attachPendants F p
  rcases eq_or_ne n 0 with rfl | hn0
  · refine Nat.eq_zero_of_le_zero (G.maxDegree_le_of_forall_degree_le 0 fun z ↦ ?_)
    have hW_emp : W = ∅ := Finset.card_eq_zero.mp hW_card
    cases z with
    | inl v =>
      rw [degree_attachPendants_inl]
      have hpv : p v = 0 := by simp [p, hW_emp]
      have hdeg0 : F.degree v = 0 := by
        by_contra hne
        obtain ⟨u, huv⟩ := (degree_pos_iff_exists_adj F v).mp (Nat.pos_of_ne_zero hne)
        rcases hBip.mem_of_adj huv with ⟨_, huW⟩ | ⟨hvW, _⟩
        · simp [hW_emp] at huW
        · simp [hW_emp] at hvW
      omega
    | inr x =>
      have hlt := x.2.isLt
      have hp0 : p x.1 = 0 := by simp [p, hW_emp]
      omega
  · have hW_ne : W.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨w₀, hw₀⟩ := hW_ne
    apply le_antisymm
    · refine G.maxDegree_le_of_forall_degree_le n fun z ↦ ?_
      cases z with
      | inl v =>
        rw [degree_attachPendants_inl]
        by_cases hvW : v ∈ W
        · have hle := hW_deg v hvW
          simp only [p, hvW, ↓reduceIte]
          omega
        · simp only [p, hvW, ↓reduceIte, add_zero]
          by_cases hvX : v ∈ X
          · exact hW_card ▸ isBipartiteWith_degree_le hBip hvX
          · have hdeg0 : F.degree v = 0 := by
              by_contra hne
              obtain ⟨u, huv⟩ := (degree_pos_iff_exists_adj F v).mp (Nat.pos_of_ne_zero hne)
              rcases hBip.mem_of_adj huv with ⟨hvX', _⟩ | ⟨hvW', _⟩
              · exact hvX hvX'
              · exact hvW hvW'
            omega
      | inr x =>
        rw [degree_attachPendants_inr]
        omega
    · have hw₀_deg : G.degree (Sum.inl w₀) = n := by
        rw [degree_attachPendants_inl]
        have hle := hW_deg w₀ hw₀
        simp only [p, hw₀, ↓reduceIte]
        omega
      exact le_trans hw₀_deg.symm.le (G.degree_le_maxDegree (Sum.inl w₀))

/-- Explicit mod-`k` chromatic-index evaluation for the canonical pendant completion attaching
`n - F.degree v` leaves to each vertex `v ∈ W`. -/
theorem modChromaticIndex_attachPendants_completion {V : Type u} [Fintype V] [DecidableEq V]
    {F : SimpleGraph V} [DecidableRel F.Adj] {X W : Finset V} {k n : ℕ}
    (hk : 2 ≤ k) (hkn : k + 1 ≤ n) (hn2k : n ≤ 2 * k)
    (hBip : F.IsBipartiteWith (X : Set V) (W : Set V))
    (hW_card : W.card = n)
    (hX_deg : ∀ x ∈ X, F.degree x ≤ k)
    (hW_deg : ∀ w ∈ W, F.degree w ≤ n)
    (h_codeg : ∀ u ∈ W, ∀ v ∈ W, u ≠ v →
      2 * (n - k) - 1 ≤ (F.neighborFinset u ∩ F.neighborFinset v ∩ X).card) :
    modChromaticIndex (attachPendants F (fun v ↦ if v ∈ W then n - F.degree v else 0)) k = n := by
  let p : V → ℕ := fun v ↦ if v ∈ W then n - F.degree v else 0
  let G := attachPendants F p
  set c : ℕ := n - k - 1
  have hc_lt : c < k := by omega
  have hn_eq : k + c + 1 = n := by omega
  let L' : Finset (V ⊕ Σ v : V, Fin (p v)) :=
    X.map Function.Embedding.inl ∪
      (Finset.univ : Finset (Σ v : V, Fin (p v))).map Function.Embedding.inr
  let W' : Finset (V ⊕ Σ v : V, Fin (p v)) := W.map Function.Embedding.inl
  let X' : Finset (V ⊕ Σ v : V, Fin (p v)) := X.map Function.Embedding.inl
  have hp_supp : ∀ v, v ∉ (W : Set V) → p v = 0 := fun v hv ↦ by
    have hv' : v ∉ W := hv
    simp [p, hv']
  have hBip' : G.IsBipartiteWith (L' : Set (V ⊕ Σ v : V, Fin (p v)))
      (W' : Set (V ⊕ Σ v : V, Fin (p v))) := by
    have hraw := IsBipartiteWith.attachPendants hBip hp_supp
    have hL_coe : (L' : Set (V ⊕ Σ v : V, Fin (p v))) =
        (Sum.inl '' (X : Set V)) ∪ Set.range Sum.inr := by
      simp [L', Finset.coe_union, Finset.coe_map]
    have hW_coe : (W' : Set (V ⊕ Σ v : V, Fin (p v))) = Sum.inl '' (W : Set V) := by
      simp [W', Finset.coe_map]
    rwa [hL_coe, hW_coe]
  have hW'_card : W'.card = k + c + 1 := by
    rw [Finset.card_map, hW_card, hn_eq]
  have hW'_deg : ∀ w' ∈ W', G.degree w' = k + c + 1 := by
    intro w' hw'
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hw'
    rw [Function.Embedding.inl_apply, degree_attachPendants_inl]
    have hle := hW_deg w hw
    simp only [p, hw, ↓reduceIte]
    omega
  have hX'_deg : ∀ x' ∈ X', G.degree x' ≤ k := by
    intro x' hx'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hx'
    have hx_notW : x ∉ W := Set.disjoint_left.mp hBip.disjoint hx
    rw [Function.Embedding.inl_apply, degree_attachPendants_inl]
    simp only [p, hx_notW, ↓reduceIte, add_zero]
    exact hX_deg x hx
  have h_codeg' : ∀ u' ∈ W', ∀ v' ∈ W', u' ≠ v' →
      2 * c + 1 ≤ (G.neighborFinset u' ∩ G.neighborFinset v' ∩ X').card := by
    intro u' hu' v' hv' huv'
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hu'
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hv'
    have huv : u ≠ v := fun h ↦ huv' (congrArg Function.Embedding.inl h)
    rw [Function.Embedding.inl_apply, Function.Embedding.inl_apply,
      card_neighborFinset_attachPendants_inter_map_inl]
    have hge := h_codeg u hu v hv huv
    omega
  have hΔ : G.maxDegree = k + c + 1 := by
    rw [hn_eq]
    exact maxDegree_attachPendants_completion hBip hW_card hW_deg
  have hmod : modChromaticIndex G k = k + c + 1 :=
    modChromaticIndex_eq_of_codegree hk hc_lt hBip' hW'_card hW'_deg Finset.subset_union_left
      hX'_deg h_codeg' hΔ
  exact hmod.trans hn_eq

/-- **Pendant Completion Lemma** (repaired with `2 ≤ k` and `W.card = n`): if `2 ≤ k`,
`k + 1 ≤ n ≤ 2 * k`, and `F` is a finite simple bipartite graph with bipartition `(X, W)` such that
`W.card = n`, every vertex in `X` has degree at most `k`, every vertex in `W` has degree at most
`n`, and every two distinct vertices in `W` share at least `2 * (n - k) - 1` common neighbors in
`X`, then there exists a finite simple bipartite pendant extension `G` of `F` on `W` satisfying
`G.maxDegree = n` and `G.modChromaticIndex k = n`. -/
theorem exists_pendantExtension_maxDegree_eq_modChromaticIndex {V : Type u} [Fintype V]
    [DecidableEq V] {F : SimpleGraph V} [DecidableRel F.Adj] {X W : Finset V} {k n : ℕ}
    (hk : 2 ≤ k) (hkn : k + 1 ≤ n) (hn2k : n ≤ 2 * k)
    (hBip : F.IsBipartiteWith (X : Set V) (W : Set V))
    (hW_card : W.card = n)
    (hX_deg : ∀ x ∈ X, F.degree x ≤ k)
    (hW_deg : ∀ w ∈ W, F.degree w ≤ n)
    (h_codeg : ∀ u ∈ W, ∀ v ∈ W, u ≠ v →
      2 * (n - k) - 1 ≤ (F.neighborFinset u ∩ F.neighborFinset v ∩ X).card) :
    ∃ (U : Type u) (_ : Fintype U) (G : SimpleGraph U) (_ : DecidableRel G.Adj),
      G.IsBipartite ∧ IsPendantExtensionOn F (W : Set V) G ∧
        G.maxDegree = n ∧ modChromaticIndex G k = n := by
  let p : V → ℕ := fun v ↦ if v ∈ W then n - F.degree v else 0
  refine ⟨V ⊕ Σ v : V, Fin (p v), inferInstance, attachPendants F p, inferInstance,
    IsBipartite.attachPendants hBip.isBipartite p,
    isPendantExtensionOn_attachPendants F (fun v hv ↦ by
      have hv' : v ∉ W := hv
      simp [p, hv']),
    maxDegree_attachPendants_completion hBip hW_card hW_deg,
    modChromaticIndex_attachPendants_completion hk hkn hn2k hBip hW_card hX_deg hW_deg h_codeg⟩

end CompletionLemma

section PathThreeCounterexample

universe u

/-- The 3-vertex path graph `P_3` on `Fin 3` with center `0` and leaves `1` and `2` (edges
`{0, 1}` and `{0, 2}`). -/
def pathThreeGraph : SimpleGraph (Fin 3) where
  Adj u v := (u = 0 ∧ (v = 1 ∨ v = 2)) ∨ ((u = 1 ∨ u = 2) ∧ v = 0)
  symm := ⟨fun _ _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩)
    (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)⟩
  loopless := ⟨fun u ↦ by fin_cases u <;> decide⟩

/-- Definitional expansion of `SimpleGraph.pathThreeGraph` adjacency. -/
lemma pathThreeGraph_def (u v : Fin 3) :
    pathThreeGraph.Adj u v ↔
      (u = 0 ∧ (v = 1 ∨ v = 2)) ∨ ((u = 1 ∨ u = 2) ∧ v = 0) :=
  Iff.rfl

/-- Computable decidability of adjacency in `SimpleGraph.pathThreeGraph`. -/
instance instDecidableRelPathThreeGraphAdj : DecidableRel pathThreeGraph.Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable ((u = 0 ∧ (v = 1 ∨ v = 2)) ∨ ((u = 1 ∨ u = 2) ∧ v = 0)))

@[simp, grind =]
theorem pathThreeGraph_adj (u v : Fin 3) :
    pathThreeGraph.Adj u v ↔
      (u = 0 ∧ (v = 1 ∨ v = 2)) ∨ ((u = 1 ∨ u = 2) ∧ v = 0) :=
  Iff.rfl

private lemma degree_pathThreeGraph_zero : pathThreeGraph.degree 0 = 2 := by decide

private lemma degree_pathThreeGraph_one : pathThreeGraph.degree 1 = 1 := by decide

private lemma degree_pathThreeGraph_two : pathThreeGraph.degree 2 = 1 := by decide

private lemma modEdgeColorable_attachPendants_pathThreeGraph {p : Fin 3 → ℕ}
    (hp0 : p 0 = 0) (hp1 : p 1 ≤ 2) (hp2 : p 2 ≤ 2) :
    ModEdgeColorable (attachPendants pathThreeGraph p) 2 2 := by
  let H := attachPendants pathThreeGraph p
  let f : (Fin 3 ⊕ Σ v : Fin 3, Fin (p v)) → (Fin 3 ⊕ Σ v : Fin 3, Fin (p v)) → Fin 2
    | Sum.inl u, Sum.inl v => if u = 1 ∨ v = 1 then 0 else 1
    | Sum.inl v, Sum.inr _ => if v = 1 then (if p 1 = 1 then 1 else 0) else
        (if p 2 = 1 then 0 else 1)
    | Sum.inr _, Sum.inl v => if v = 1 then (if p 1 = 1 then 1 else 0) else
        (if p 2 = 1 then 0 else 1)
    | Sum.inr _, Sum.inr _ => 0
  have hf_symm : ∀ x y, f y x = f x y := by
    rintro (u | x) (v | y)
    · simp only [f, or_comm]
    · rfl
    · rfl
    · rfl
  let C : H.EdgeLabeling (Fin 2) :=
    EdgeLabeling.mk (fun x y _ ↦ f x y) (fun x y _ ↦ hf_symm x y)
  have hmk : ∀ x y (h : H.Adj x y), C ⟨s(x, y), h⟩ = f x y :=
    fun x y h ↦ EdgeLabeling.get_mk (fun x y _ ↦ f x y) (fun x y _ ↦ hf_symm x y) x y h
  have hadj_C : ∀ (c : Fin 2) x y, (C.labelGraph c).Adj x y ↔ H.Adj x y ∧ f x y = c := by
    intro c x y
    rw [EdgeLabeling.labelGraph_adj]
    exact ⟨fun ⟨h, hc⟩ ↦ ⟨h, (hmk x y h).symm.trans hc⟩,
      fun ⟨h, hc⟩ ↦ ⟨h, (hmk x y h).trans hc⟩⟩
  refine ⟨C, isModEdgeColoring_iff_degree.mpr fun c z hdeg_ne ↦ ?_⟩
  have hsum : (C.labelGraph 0).degree z + (C.labelGraph 1).degree z = H.degree z := by
    have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
    rw [← sum_degree_labelGraph_eq_degree C z, huniv, Finset.sum_pair (by decide)]
  have hc01 : c = 0 ∨ c = 1 := (by decide : ∀ a : Fin 2, a = 0 ∨ a = 1) c
  cases z with
  | inr x =>
    have hHz : H.degree (Sum.inr x) = 1 := degree_attachPendants_inr pathThreeGraph p x
    rw [hHz] at hsum
    have hdeg1 : (C.labelGraph c).degree (Sum.inr x) = 1 := by
      rcases hc01 with rfl | rfl <;> omega
    rw [hdeg1]
  | inl u =>
    have hu012 : u = 0 ∨ u = 1 ∨ u = 2 := (by decide : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2) u
    rcases hu012 with rfl | rfl | rfl
    · have hH0 : H.degree (Sum.inl 0) = 2 := by
        rw [degree_attachPendants_inl, degree_pathThreeGraph_zero, hp0]
      have hd0 : 0 < (C.labelGraph 0).degree (Sum.inl 0) :=
        (degree_pos_iff_exists_adj _ _).mpr ⟨Sum.inl 1,
          (hadj_C 0 (Sum.inl 0) (Sum.inl 1)).mpr
            ⟨(attachPendants_adj_inl_inl pathThreeGraph p 0 1).mpr (by decide), rfl⟩⟩
      have hd1 : 0 < (C.labelGraph 1).degree (Sum.inl 0) :=
        (degree_pos_iff_exists_adj _ _).mpr ⟨Sum.inl 2,
          (hadj_C 1 (Sum.inl 0) (Sum.inl 2)).mpr
            ⟨(attachPendants_adj_inl_inl pathThreeGraph p 0 2).mpr (by decide), rfl⟩⟩
      rw [hH0] at hsum
      have hdeg1 : (C.labelGraph c).degree (Sum.inl 0) = 1 := by
        rcases hc01 with rfl | rfl <;> omega
      rw [hdeg1]
    · have hH1 : H.degree (Sum.inl 1) = 1 + p 1 := by
        rw [degree_attachPendants_inl, degree_pathThreeGraph_one]
      by_cases hp1_eq : p 1 = 1
      · have hd0 : 0 < (C.labelGraph 0).degree (Sum.inl 1) :=
          (degree_pos_iff_exists_adj _ _).mpr ⟨Sum.inl 0,
            (hadj_C 0 (Sum.inl 1) (Sum.inl 0)).mpr
              ⟨(attachPendants_adj_inl_inl pathThreeGraph p 1 0).mpr (by decide), rfl⟩⟩
        have hd1 : 0 < (C.labelGraph 1).degree (Sum.inl 1) :=
          (degree_pos_iff_exists_adj _ _).mpr ⟨Sum.inr ⟨1, ⟨0, by omega⟩⟩,
            (hadj_C 1 (Sum.inl 1) (Sum.inr ⟨1, ⟨0, by omega⟩⟩)).mpr
              ⟨rfl, by simp [f, hp1_eq]⟩⟩
        rw [hH1, hp1_eq] at hsum
        have hdeg1 : (C.labelGraph c).degree (Sum.inl 1) = 1 := by
          rcases hc01 with rfl | rfl <;> omega
        rw [hdeg1]
      · have hd1_zero : (C.labelGraph 1).degree (Sum.inl 1) = 0 := by
          by_contra hne
          obtain ⟨y, hy⟩ := (degree_pos_iff_exists_adj _ _).mp (Nat.pos_of_ne_zero hne)
          obtain ⟨hy_adj, hy_col⟩ := (hadj_C 1 (Sum.inl 1) y).mp hy
          cases y with
          | inl w => simp [f] at hy_col
          | inr x => simp [f, hp1_eq] at hy_col
        rcases hc01 with rfl | rfl
        · rw [hH1, hd1_zero, add_zero] at hsum
          rw [Nat.ModEq, hsum]
          omega
        · exact False.elim (hdeg_ne hd1_zero)
    · have hH2 : H.degree (Sum.inl 2) = 1 + p 2 := by
        rw [degree_attachPendants_inl, degree_pathThreeGraph_two]
      by_cases hp2_eq : p 2 = 1
      · have hd0 : 0 < (C.labelGraph 0).degree (Sum.inl 2) :=
          (degree_pos_iff_exists_adj _ _).mpr ⟨Sum.inr ⟨2, ⟨0, by omega⟩⟩,
            (hadj_C 0 (Sum.inl 2) (Sum.inr ⟨2, ⟨0, by omega⟩⟩)).mpr
              ⟨rfl, by simp [f, hp2_eq]⟩⟩
        have hd1 : 0 < (C.labelGraph 1).degree (Sum.inl 2) :=
          (degree_pos_iff_exists_adj _ _).mpr ⟨Sum.inl 0,
            (hadj_C 1 (Sum.inl 2) (Sum.inl 0)).mpr
              ⟨(attachPendants_adj_inl_inl pathThreeGraph p 2 0).mpr (by decide), rfl⟩⟩
        rw [hH2, hp2_eq] at hsum
        have hdeg1 : (C.labelGraph c).degree (Sum.inl 2) = 1 := by
          rcases hc01 with rfl | rfl <;> omega
        rw [hdeg1]
      · have hd0_zero : (C.labelGraph 0).degree (Sum.inl 2) = 0 := by
          by_contra hne
          obtain ⟨y, hy⟩ := (degree_pos_iff_exists_adj _ _).mp (Nat.pos_of_ne_zero hne)
          obtain ⟨hy_adj, hy_col⟩ := (hadj_C 0 (Sum.inl 2) y).mp hy
          cases y with
          | inl w =>
            have hw0 : w = 0 := by
              simp only [H, attachPendants_adj_inl_inl, pathThreeGraph_adj] at hy_adj
              rcases hy_adj with ⟨h20, _⟩ | ⟨_, hw⟩
              · exact False.elim ((by decide : (2 : Fin 3) ≠ 0) h20)
              · exact hw
            subst hw0
            simp [f] at hy_col
          | inr x =>
            have hne1 : (2 : Fin 3) ≠ 1 := by decide
            simp [f, hne1, hp2_eq] at hy_col
        rcases hc01 with rfl | rfl
        · exact False.elim (hdeg_ne hd0_zero)
        · rw [hH2, hd0_zero, zero_add] at hsum
          rw [Nat.ModEq, hsum]
          omega

/-- Every pendant extension `G` of `pathThreeGraph` on `{1, 2}` having maximum degree `3` satisfies
`G.modChromaticIndex 2 ≤ 2`. -/
theorem modChromaticIndex_le_two_of_isPendantExtensionOn_pathThreeGraph {U : Type u} [Fintype U]
    (G : SimpleGraph U) [DecidableRel G.Adj]
    (hExt : IsPendantExtensionOn pathThreeGraph (({1, 2} : Finset (Fin 3)) : Set (Fin 3)) G)
    (hΔ : G.maxDegree = 3) :
    modChromaticIndex G 2 ≤ 2 := by
  obtain ⟨p, hp, ⟨φ⟩⟩ := hExt
  have hp0 : p 0 = 0 := hp 0 (by decide)
  have hmaxH : (attachPendants pathThreeGraph p).maxDegree = 3 :=
    φ.maxDegree_eq.symm.trans hΔ
  have hp1 : p 1 ≤ 2 := by
    have hle := (attachPendants pathThreeGraph p).degree_le_maxDegree (Sum.inl 1)
    rw [degree_attachPendants_inl, degree_pathThreeGraph_one, hmaxH] at hle
    omega
  have hp2 : p 2 ≤ 2 := by
    have hle := (attachPendants pathThreeGraph p).degree_le_maxDegree (Sum.inl 2)
    rw [degree_attachPendants_inl, degree_pathThreeGraph_two, hmaxH] at hle
    omega
  rw [Iso.modChromaticIndex_eq φ 2, modChromaticIndex_le_iff]
  exact modEdgeColorable_attachPendants_pathThreeGraph hp0 hp1 hp2

/-- **Sharpness of `W.card = n` in Pendant Completion**: on the connected bipartite graph
`pathThreeGraph` (`P_3`) with bipartition `X = {0}` and `W = {1, 2}` at `k = 2` and `n = 3`,
`X` is nonempty, `2 ≤ W.card`, and all degree and common-neighbor conditions hold, yet every
pendant extension `G` on `W` with `G.maxDegree = 3` satisfies `G.modChromaticIndex 2 ≤ 2` (and so
cannot satisfy both `G.maxDegree = 3` and `G.modChromaticIndex 2 = 3`). -/
theorem completion_counterexample_without_card_eq :
    let X : Finset (Fin 3) := {0}
    let W : Finset (Fin 3) := {1, 2}
    pathThreeGraph.Connected ∧
      pathThreeGraph.IsBipartiteWith (X : Set (Fin 3)) (W : Set (Fin 3)) ∧
      X.Nonempty ∧
      2 ≤ W.card ∧
      (∀ x ∈ X, pathThreeGraph.degree x ≤ 2) ∧
      (∀ w ∈ W, pathThreeGraph.degree w ≤ 3) ∧
      (∀ u ∈ W, ∀ v ∈ W, u ≠ v →
        2 * (3 - 2) - 1 ≤
          (pathThreeGraph.neighborFinset u ∩
            pathThreeGraph.neighborFinset v ∩ X).card) ∧
      (∀ {U : Type u} [Fintype U] (G : SimpleGraph U) [DecidableRel G.Adj],
        IsPendantExtensionOn pathThreeGraph (W : Set (Fin 3)) G →
          G.maxDegree = 3 → modChromaticIndex G 2 ≤ 2) ∧
      (∀ {U : Type u} [Fintype U] (G : SimpleGraph U) [DecidableRel G.Adj],
        IsPendantExtensionOn pathThreeGraph (W : Set (Fin 3)) G →
          ¬ (G.maxDegree = 3 ∧ modChromaticIndex G 2 = 3)) := by
  dsimp only
  refine ⟨?_, ?_, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
  · refine (connected_iff_exists_forall_reachable pathThreeGraph).mpr ⟨0, fun w ↦ ?_⟩
    fin_cases w
    · exact Reachable.refl 0
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
  · refine ⟨Finset.disjoint_coe.mpr (by decide), ?_⟩
    intro u v hadj
    fin_cases u <;> fin_cases v <;> simp_all
  · intro x hx
    rw [Finset.mem_singleton.mp hx, degree_pathThreeGraph_zero]
  · intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw2
    · rw [degree_pathThreeGraph_one]; decide
    · rw [Finset.mem_singleton.mp hw2, degree_pathThreeGraph_two]; decide
  · intro u hu v hv huv
    fin_cases u <;> fin_cases v <;> revert hu hv huv <;> decide
  · intro U _ G _ hExt hΔ
    exact modChromaticIndex_le_two_of_isPendantExtensionOn_pathThreeGraph G hExt hΔ
  · intro U _ G _ hExt ⟨hΔ, hmod⟩
    have hle := modChromaticIndex_le_two_of_isPendantExtensionOn_pathThreeGraph G hExt hΔ
    omega

end PathThreeCounterexample

end Papers.arxiv_2608_02239
