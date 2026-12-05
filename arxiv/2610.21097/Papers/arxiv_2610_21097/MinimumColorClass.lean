module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yonglei Chen, Yan Cao, "Decomposing
   multigraphs into two Class I subgraphs with prescribed maximum degrees", arXiv:2610.21097,
   https://arxiv.org/abs/2610.21097. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.EdgeColoring.KempePaths

import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Minimum Color Classes and Threshold Decompositions

This module formalizes the core definitions and preliminary lemmas on edge decompositions into two
Class I spanning subgraphs with prescribed maximum degrees, missing-color sets, minimum color
classes, Kempe-chain rigidity, threshold decompositions, and endpoint degree bounds on minimum
color-class edges, under standard Lean axioms.

## Main declarations

1. **Class I decompositions**:
   - `Papers.arxiv_2610_21097.HasClassOneDecomp`,
     `Papers.arxiv_2610_21097.hasClassOneDecomp_def`,
     `Papers.arxiv_2610_21097.hasClassOneDecomp_iff`,
     `Papers.arxiv_2610_21097.hasClassOneDecomp_comm`.

2. **Missing colors and minimum color classes**:
   - `Papers.arxiv_2610_21097.missingColors`,
     `Papers.arxiv_2610_21097.mem_missingColors`,
     `Papers.arxiv_2610_21097.card_missingColors_add_incidenceCount`,
     `Papers.arxiv_2610_21097.incidenceCount_le_of_edgeColoring`,
     `Papers.arxiv_2610_21097.missingColors_nonempty_of_incidenceCount_lt`.
   - `Papers.arxiv_2610_21097.lastColor`,
     `Papers.arxiv_2610_21097.lastColor_val`,
     `Papers.arxiv_2610_21097.colorClassFinset`,
     `Papers.arxiv_2610_21097.mem_colorClassFinset`,
     `Papers.arxiv_2610_21097.IsMinLastColorClass`,
     `Papers.arxiv_2610_21097.isMinLastColorClass_def`,
     `Papers.arxiv_2610_21097.isMinLastColorClass_iff`,
     `Papers.arxiv_2610_21097.exists_isMinLastColorClass`.

3. **Minimum color class rigidity, threshold decomposition, and endpoint degree bounds**:
   - `Papers.arxiv_2610_21097.colorClassFinset_nonempty_of_isMinLastColorClass`,
     `Papers.arxiv_2610_21097.minClass_rigidity`.
   - `Papers.arxiv_2610_21097.exists_classOne_decomp_of_disjoint_missingColors`,
     `Papers.arxiv_2610_21097.exists_classOne_decomp_of_chi_eq_maxIncidenceCount`.
   - `Papers.arxiv_2610_21097.incidenceCount_bounds_of_mem_minClass`,
     `Papers.arxiv_2610_21097.incidenceCount_le_sub_one_of_mem_minClass`.

## Source correspondence

Corresponds to `conjecture_4_1_26_10_14.tex` (`arXiv:2610.21097`):
- Section 1: `HasClassOneDecomp`.
- Section 2:
  `colorClassFinset_nonempty_of_isMinLastColorClass` and `minClass_rigidity`.
- Section 2:
  `exists_classOne_decomp_of_disjoint_missingColors`.
- Section 2:
  `incidenceCount_bounds_of_mem_minClass` and `incidenceCount_le_sub_one_of_mem_minClass`.
- Section 3 (`k = 0` case of `\label{thm:conjecture4.1}`):
  `exists_classOne_decomp_of_chi_eq_maxIncidenceCount`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Set
open scoped Graph

namespace Papers.arxiv_2610_21097

/-! ### 1. Class I Spanning Subgraph Decompositions -/

section ClassOneDecomp

/-- A multigraph `G` admits a Class I decomposition with maximum degrees `(p, q)` if `G` has two
edge-disjoint spanning Class I subgraphs `H_p` and `H_q` partitioning `E(G)` with
`H_p.maxIncidenceCount = p` and `H_q.maxIncidenceCount = q`. -/
noncomputable def HasClassOneDecomp {α β : Type*} (G : Graph α β) (p q : ℕ) : Prop :=
  ∃ H_p H_q : Graph α β,
    H_p ≤s G ∧ H_q ≤s G ∧
    Disjoint E(H_p) E(H_q) ∧ E(H_p) ∪ E(H_q) = E(G) ∧
    H_p.IsClassOne ∧ H_q.IsClassOne ∧
    H_p.maxIncidenceCount = p ∧ H_q.maxIncidenceCount = q

/-- Definitional expansion of `HasClassOneDecomp`. -/
theorem hasClassOneDecomp_def {α β : Type*} (G : Graph α β) (p q : ℕ) :
    HasClassOneDecomp G p q =
      (∃ H_p H_q : Graph α β,
        H_p ≤s G ∧ H_q ≤s G ∧
        Disjoint E(H_p) E(H_q) ∧ E(H_p) ∪ E(H_q) = E(G) ∧
        H_p.IsClassOne ∧ H_q.IsClassOne ∧
        H_p.maxIncidenceCount = p ∧ H_q.maxIncidenceCount = q) :=
  rfl

/-- Logical characterization of `HasClassOneDecomp`. -/
@[simp, grind =]
theorem hasClassOneDecomp_iff {α β : Type*} (G : Graph α β) (p q : ℕ) :
    HasClassOneDecomp G p q ↔
      ∃ H_p H_q : Graph α β,
        H_p ≤s G ∧ H_q ≤s G ∧
        Disjoint E(H_p) E(H_q) ∧ E(H_p) ∪ E(H_q) = E(G) ∧
        H_p.IsClassOne ∧ H_q.IsClassOne ∧
        H_p.maxIncidenceCount = p ∧ H_q.maxIncidenceCount = q :=
  Iff.rfl

/-- Symmetry of `HasClassOneDecomp` in the prescribed maximum degrees `p` and `q`. -/
theorem hasClassOneDecomp_comm {α β : Type*} (G : Graph α β) (p q : ℕ) :
    HasClassOneDecomp G p q ↔ HasClassOneDecomp G q p := by
  refine ⟨fun ⟨Hp, Hq, hpG, hqG, hdisj, hunion, hcp, hcq, hdp, hdq⟩ ↦
    ⟨Hq, Hp, hqG, hpG, hdisj.symm, Set.union_comm E(Hp) E(Hq) ▸ hunion, hcq, hcp, hdq, hdp⟩, ?_⟩
  rintro ⟨Hq, Hp, hqG, hpG, hdisj, hunion, hcq, hcp, hdq, hdp⟩
  exact ⟨Hp, Hq, hpG, hqG, hdisj.symm, Set.union_comm E(Hq) E(Hp) ▸ hunion, hcp, hcq, hdp, hdq⟩

end ClassOneDecomp

/-! ### 2. Missing Colors and Minimum Color Classes -/

section MissingAndColorClass

/-- The finset of colors in `Fin r` missing at vertex `v` under the proper `r`-edge-coloring
`θ`. -/
noncomputable def missingColors {α β : Type*} (G : Graph α β) {r : ℕ}
    (θ : G.EdgeColoring (Fin r)) (v : α) : Finset (Fin r) := by
  classical
  exact Finset.univ.filter fun c : Fin r ↦ ∀ e : E(G), G.Inc e v → θ e ≠ c

/-- Membership characterization for `missingColors`. -/
@[simp, grind =]
theorem mem_missingColors {α β : Type*} (G : Graph α β) {r : ℕ}
    (θ : G.EdgeColoring (Fin r)) (v : α) (c : Fin r) :
    c ∈ missingColors G θ v ↔ ∀ e : E(G), G.Inc e v → θ e ≠ c := by
  classical
  simp [missingColors]

/-- On a finite-edge multigraph, the number of missing colors at `v` plus `G.incidenceCount v`
equals the total number of colors `r`. -/
theorem card_missingColors_add_incidenceCount {α β : Type*} (G : Graph α β) [Finite E(G)]
    {r : ℕ} (θ : G.EdgeColoring (Fin r)) (v : α) :
    (missingColors G θ v).card + G.incidenceCount v = r := by
  classical
  have : Fintype E(G) := Fintype.ofFinite E(G)
  let incEdges : Finset E(G) := Finset.univ.filter fun e : E(G) ↦ G.Inc e v
  let present : Finset (Fin r) := incEdges.image θ
  have hcomp : missingColors G θ v = Finset.univ \ present := by
    ext c
    simp only [missingColors, present, incEdges, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_sdiff, Finset.mem_image, not_exists, not_and]
  have hsum : (missingColors G θ v).card + present.card = r := by
    rw [hcomp, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ present),
      Finset.card_univ, Fintype.card_fin]
  have hinj : Set.InjOn θ (incEdges : Set E(G)) := by
    intro e₁ he₁ e₂ he₂ hcol
    rw [Finset.mem_coe, Finset.mem_filter] at he₁ he₂
    exact θ.injOn_incidenceSet v he₁.2 he₂.2 hcol
  have hpres : present.card = incEdges.card := Finset.card_image_of_injOn hinj
  rw [hpres, G.card_filter_inc_eq_incidenceCount v] at hsum
  exact hsum

/-- A proper `r`-edge-coloring uses at least `G.incidenceCount v` colors at every vertex `v`. -/
theorem incidenceCount_le_of_edgeColoring {α β : Type*} (G : Graph α β)
    {r : ℕ} (θ : G.EdgeColoring (Fin r)) (v : α) :
    G.incidenceCount v ≤ r := by
  simpa using θ.incidenceCount_le_card v

/-- On a finite-edge multigraph, if `G.incidenceCount v < r`, then `v` misses at least one color
in `Fin r`. -/
theorem missingColors_nonempty_of_incidenceCount_lt {α β : Type*} (G : Graph α β) [Finite E(G)]
    {r : ℕ} (θ : G.EdgeColoring (Fin r)) {v : α} (hv : G.incidenceCount v < r) :
    (missingColors G θ v).Nonempty := by
  have hsum := card_missingColors_add_incidenceCount G θ v
  exact Finset.card_pos.mp (by omega)

/-- The distinguished last color `r - 1` in `Fin r` when `0 < r`. -/
def lastColor (r : ℕ) (hr : 0 < r) : Fin r := ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩

/-- The underlying natural number of `lastColor r hr` is `r - 1`. -/
@[simp]
theorem lastColor_val (r : ℕ) (hr : 0 < r) : (lastColor r hr : ℕ) = r - 1 :=
  rfl

/-- The finset of edges of `G` receiving color `c` under the proper edge coloring `θ`. -/
noncomputable def colorClassFinset {α β : Type*} (G : Graph α β) [Finite E(G)] {ι : Type*}
    (θ : G.EdgeColoring ι) (c : ι) : Finset E(G) := by
  classical
  have : Fintype E(G) := Fintype.ofFinite E(G)
  exact Finset.univ.filter fun e : E(G) ↦ θ e = c

/-- Membership characterization for `colorClassFinset`. -/
@[simp, grind =]
theorem mem_colorClassFinset {α β : Type*} (G : Graph α β) [Finite E(G)] {ι : Type*}
    (θ : G.EdgeColoring ι) (c : ι) (e : E(G)) :
    e ∈ colorClassFinset G θ c ↔ θ e = c := by
  classical
  simp [colorClassFinset]

/-- A proper `r`-edge-coloring `φ` has a minimum last color class if its `(lastColor r hr)`-color
class has cardinality at most that of every color class of every proper `r`-edge-coloring of `G`.
-/
def IsMinLastColorClass {α β : Type*} (G : Graph α β) [Finite E(G)] {r : ℕ} (hr : 0 < r)
    (φ : G.EdgeColoring (Fin r)) : Prop :=
  ∀ (ψ : G.EdgeColoring (Fin r)) (c : Fin r),
    (colorClassFinset G φ (lastColor r hr)).card ≤ (colorClassFinset G ψ c).card

/-- Definitional expansion of `IsMinLastColorClass`. -/
theorem isMinLastColorClass_def {α β : Type*} (G : Graph α β) [Finite E(G)] {r : ℕ} (hr : 0 < r)
    (φ : G.EdgeColoring (Fin r)) :
    IsMinLastColorClass G hr φ =
      (∀ (ψ : G.EdgeColoring (Fin r)) (c : Fin r),
        (colorClassFinset G φ (lastColor r hr)).card ≤ (colorClassFinset G ψ c).card) :=
  rfl

/-- Logical characterization of `IsMinLastColorClass`. -/
@[simp, grind =]
theorem isMinLastColorClass_iff {α β : Type*} (G : Graph α β) [Finite E(G)] {r : ℕ} (hr : 0 < r)
    (φ : G.EdgeColoring (Fin r)) :
    IsMinLastColorClass G hr φ ↔
      ∀ (ψ : G.EdgeColoring (Fin r)) (c : Fin r),
        (colorClassFinset G φ (lastColor r hr)).card ≤ (colorClassFinset G ψ c).card :=
  Iff.rfl

/-- Every finite-edge multigraph with chromatic index `r > 0` admits a proper `r`-edge-coloring
whose last color class has minimum cardinality among all color classes of all proper
`r`-edge-colorings. -/
theorem exists_isMinLastColorClass {α β : Type*} (G : Graph α β) [Finite E(G)]
    {r : ℕ} (hr : 0 < r) (hχ : G.lineGraph.chromaticNumber = (r : ℕ∞)) :
    ∃ φ : G.EdgeColoring (Fin r), IsMinLastColorClass G hr φ := by
  classical
  obtain ⟨ψ₀⟩ := SimpleGraph.chromaticNumber_le_iff_colorable.mp hχ.le
  let S : Set ℕ :=
    {m : ℕ | ∃ (ψ : G.EdgeColoring (Fin r)) (c : Fin r), (colorClassFinset G ψ c).card = m}
  have hS_ne : S.Nonempty := ⟨_, ψ₀, lastColor r hr, rfl⟩
  obtain ⟨ψ₁, c₁, hcard⟩ := Nat.sInf_mem hS_ne
  let σ := Equiv.swap c₁ (lastColor r hr)
  let φ : G.EdgeColoring (Fin r) := G.lineGraph.recolorOfEquiv σ ψ₁
  have hclass : colorClassFinset G φ (lastColor r hr) = colorClassFinset G ψ₁ c₁ := by
    ext e
    simp only [mem_colorClassFinset]
    change σ (ψ₁ e) = lastColor r hr ↔ ψ₁ e = c₁
    rw [Equiv.swap_apply_eq_iff]
    simp
  refine ⟨φ, fun ψ c ↦ ?_⟩
  rw [hclass, hcard]
  exact Nat.sInf_le ⟨ψ, c, rfl⟩

end MissingAndColorClass

/-! ### 3. Minimum Color Class Rigidity -/

section MinClassRigidity

private def recolorEdge {α β ι : Type*} {G : Graph α β} [DecidableEq E(G)]
    (θ : G.EdgeColoring ι) (e₀ : E(G)) {u v : α} (hlink : G.IsLink e₀ u v) {c : ι}
    (hu : ∀ e : E(G), G.Inc e u → θ e ≠ c) (hv : ∀ e : E(G), G.Inc e v → θ e ≠ c) :
    G.EdgeColoring ι :=
  Graph.EdgeColoring.mk (fun e ↦ if e = e₀ then c else θ e) (by
    intro e₁ e₂ w hne he₁ he₂
    split_ifs with h1 h2
    · exact (hne (h1.trans h2.symm)).elim
    · subst e₁
      intro hcol
      rcases he₁.eq_or_eq_of_isLink hlink with rfl | rfl
      · exact hu e₂ he₂ hcol.symm
      · exact hv e₂ he₂ hcol.symm
    · subst e₂
      intro hcol
      rcases he₂.eq_or_eq_of_isLink hlink with rfl | rfl
      · exact hu e₁ he₁ hcol
      · exact hv e₁ he₁ hcol
    · exact θ.ne_of_inc hne he₁ he₂)

@[simp]
private lemma recolorEdge_apply {α β ι : Type*} {G : Graph α β} [DecidableEq E(G)]
    (θ : G.EdgeColoring ι) (e₀ : E(G)) {u v : α} (hlink : G.IsLink e₀ u v) {c : ι}
    (hu : ∀ e : E(G), G.Inc e u → θ e ≠ c) (hv : ∀ e : E(G), G.Inc e v → θ e ≠ c)
    (e : E(G)) :
    recolorEdge θ e₀ hlink hu hv e = if e = e₀ then c else θ e := by
  rw [recolorEdge, Graph.EdgeColoring.coe_mk]

/-- In a finite-edge multigraph of chromatic index `r > 0`, the last color class of any
proper `r`-edge-coloring is nonempty. -/
theorem colorClassFinset_nonempty_of_chromaticNumber {α β : Type*} (G : Graph α β)
    [Finite E(G)] {r : ℕ} (hr : 0 < r) {φ : G.EdgeColoring (Fin r)}
    (hχ : G.lineGraph.chromaticNumber = (r : ℕ∞)) :
    (colorClassFinset G φ (lastColor r hr)).Nonempty := by
  classical
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  have hne : ∀ e : E(G), φ e ≠ lastColor r hr := by
    intro e he
    have : e ∈ colorClassFinset G φ (lastColor r hr) := (mem_colorClassFinset G φ _ e).mpr he
    rw [hempty] at this
    exact Finset.notMem_empty e this
  let S : Finset (Fin r) := Finset.univ.erase (lastColor r hr)
  have hScard : S.card = r - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ (lastColor r hr)), Finset.card_univ,
      Fintype.card_fin]
  let equiv : ↥S ≃ Fin (r - 1) := Fintype.equivFinOfCardEq (by simp [hScard])
  let ψ : G.EdgeColoring (Fin (r - 1)) :=
    Graph.EdgeColoring.mk
      (fun e ↦ equiv ⟨φ e, Finset.mem_erase.mpr ⟨hne e, Finset.mem_univ _⟩⟩)
      (fun e₁ e₂ w hne' he₁ he₂ hcol ↦
        φ.ne_of_inc hne' he₁ he₂ (Subtype.ext_iff.mp (equiv.injective hcol)))
  have hle : G.lineGraph.chromaticNumber ≤ ((r - 1 : ℕ) : ℕ∞) :=
    SimpleGraph.chromaticNumber_le_iff_colorable.mpr ⟨ψ⟩
  rw [hχ, Nat.cast_le] at hle
  omega

private lemma disjoint_missingColors_of_mem_minClass {α β : Type*} (G : Graph α β) [Finite E(G)]
    {r : ℕ} (hr : 0 < r) {φ : G.EdgeColoring (Fin r)} (hmin : IsMinLastColorClass G hr φ)
    {θ : G.EdgeColoring (Fin r)}
    (hcard : (colorClassFinset G θ (lastColor r hr)).card =
      (colorClassFinset G φ (lastColor r hr)).card)
    {e₀ : E(G)} (he₀ : e₀ ∈ colorClassFinset G θ (lastColor r hr))
    {u v : α} (hlink : G.IsLink e₀ u v) :
    Disjoint (missingColors G θ u) (missingColors G θ v) := by
  classical
  rw [Finset.disjoint_left]
  intro a hau hav
  have hθe₀ : θ e₀ = lastColor r hr := (mem_colorClassFinset G θ _ e₀).mp he₀
  have hau' : ∀ e : E(G), G.Inc e u → θ e ≠ a := (mem_missingColors G θ u a).mp hau
  have hav' : ∀ e : E(G), G.Inc e v → θ e ≠ a := (mem_missingColors G θ v a).mp hav
  have ha_ne : a ≠ lastColor r hr := (hθe₀ ▸ hau' e₀ hlink.inc_left).symm
  let θ' := recolorEdge θ e₀ hlink hau' hav'
  have hclass' : colorClassFinset G θ' (lastColor r hr) =
      (colorClassFinset G θ (lastColor r hr)).erase e₀ := by
    ext e
    simp only [mem_colorClassFinset, θ', recolorEdge_apply, Finset.mem_erase, ne_eq]
    split_ifs with he
    · subst he
      exact ⟨fun h ↦ (ha_ne h).elim, fun h ↦ (h.1 rfl).elim⟩
    · exact ⟨fun h ↦ ⟨he, h⟩, fun h ↦ h.2⟩
  have hmin' := hmin θ' (lastColor r hr)
  rw [hclass', Finset.card_erase_of_mem he₀, hcard] at hmin'
  have hpos : 0 < (colorClassFinset G φ (lastColor r hr)).card :=
    hcard ▸ Finset.card_pos.mpr ⟨e₀, he₀⟩
  omega

/-- Rigidity of minimum last color classes: for any proper `r`-edge-coloring `θ` whose last color
class has minimum cardinality and any edge `e₀` of color `lastColor r hr` with endpoints `u, v`:
(i) `u` and `v` have disjoint missing-color sets,
(ii) `r + 1 ≤ G.incidenceCount u + G.incidenceCount v`, and
(iii) for any `a` missing at `u` and `b` missing at `v`, `u` and `v` are reachable in the `(a, b)`
two-color subgraph of `θ`. -/
theorem minClass_rigidity {α β : Type*} (G : Graph α β) [Finite E(G)]
    {r : ℕ} (hr : 0 < r) {φ : G.EdgeColoring (Fin r)} (hmin : IsMinLastColorClass G hr φ)
    {θ : G.EdgeColoring (Fin r)}
    (hcard : (colorClassFinset G θ (lastColor r hr)).card =
      (colorClassFinset G φ (lastColor r hr)).card)
    {e₀ : E(G)} (he₀ : e₀ ∈ colorClassFinset G θ (lastColor r hr))
    {u v : α} (hlink : G.IsLink e₀ u v) :
    Disjoint (missingColors G θ u) (missingColors G θ v) ∧
      r + 1 ≤ G.incidenceCount u + G.incidenceCount v ∧
      ∀ a ∈ missingColors G θ u, ∀ b ∈ missingColors G θ v,
        (G.colorPairSubgraph θ a b).Reachable u v := by
  classical
  have hdisj : Disjoint (missingColors G θ u) (missingColors G θ v) :=
    disjoint_missingColors_of_mem_minClass G hr hmin hcard he₀ hlink
  have hθe₀ : θ e₀ = lastColor r hr := (mem_colorClassFinset G θ _ e₀).mp he₀
  have hlast_u : lastColor r hr ∉ missingColors G θ u := by
    rw [mem_missingColors, not_forall]
    exact ⟨e₀, fun h ↦ (h hlink.inc_left) hθe₀⟩
  have hlast_v : lastColor r hr ∉ missingColors G θ v := by
    rw [mem_missingColors, not_forall]
    exact ⟨e₀, fun h ↦ (h hlink.inc_right) hθe₀⟩
  have hsub : missingColors G θ u ∪ missingColors G θ v ⊆
      Finset.univ.erase (lastColor r hr) := by
    intro c hc
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    rintro rfl
    rcases Finset.mem_union.mp hc with hu | hv
    · exact hlast_u hu
    · exact hlast_v hv
  have hcard_erase : (Finset.univ.erase (lastColor r hr)).card = r - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ (lastColor r hr)), Finset.card_univ,
      Fintype.card_fin]
  have hcard_union : (missingColors G θ u).card + (missingColors G θ v).card ≤ r - 1 := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_card hsub).trans hcard_erase.le
  have hsum_u := card_missingColors_add_incidenceCount G θ u
  have hsum_v := card_missingColors_add_incidenceCount G θ v
  have hdeg_sum : r + 1 ≤ G.incidenceCount u + G.incidenceCount v := by omega
  refine ⟨hdisj, hdeg_sum, fun a ha b hb ↦ ?_⟩
  by_contra hnreach
  have ha_last : a ≠ lastColor r hr := fun h ↦ hlast_u (h ▸ ha)
  have hb_last : b ≠ lastColor r hr := fun h ↦ hlast_v (h ▸ hb)
  let θ' := θ.kempeSwapComponent a b u
  have hclass' : colorClassFinset G θ' (lastColor r hr) =
      colorClassFinset G θ (lastColor r hr) := by
    ext e
    simp only [mem_colorClassFinset]
    exact Set.ext_iff.mp
      (θ.kempeSwapComponent_colorClass_eq_of_ne a b u ha_last.symm hb_last.symm) e
  have he₀' : e₀ ∈ colorClassFinset G θ' (lastColor r hr) := hclass' ▸ he₀
  have hcard' : (colorClassFinset G θ' (lastColor r hr)).card =
      (colorClassFinset G φ (lastColor r hr)).card := by
    rw [hclass', hcard]
  have hdisj' := disjoint_missingColors_of_mem_minClass G hr hmin hcard' he₀' hlink
  have hbu' : b ∈ missingColors G θ' u := by
    rw [mem_missingColors]
    exact θ.kempeSwapComponent_missing_self_of_missing a b hlink.left_mem
      ((mem_missingColors G θ u a).mp ha)
  have hbv' : b ∈ missingColors G θ' v := by
    rw [mem_missingColors, θ.kempeSwapComponent_missing_of_not_reachable a b hnreach b]
    exact (mem_missingColors G θ v b).mp hb
  exact Finset.disjoint_left.mp hdisj' hbu' hbv'

end MinClassRigidity

/-! ### 4. Threshold Decomposition and Class I Base Case -/

section ThresholdDecomp

private lemma restrict_colorSubset_isClassOne {α β : Type*} (G : Graph α β)
    [Finite V(G)] [Finite E(G)] {r d : ℕ} (ψ : G.EdgeColoring (Fin r))
    (S : Finset (Fin r)) (hcard : S.card = d) {x : α}
    (hdisj : Disjoint S (missingColors G ψ x)) :
    let H := G.restrict {e : β | ∃ he : e ∈ E(G), ψ ⟨e, he⟩ ∈ S}
    H ≤s G ∧ H.IsClassOne ∧ H.maxIncidenceCount = d := by
  classical
  intro H
  have hHG : H ≤ G := G.restrict_le
  have hspan : H ≤s G := ⟨hHG, rfl⟩
  have hfinVH : Finite V(H) := ‹Finite V(G)›
  have hfinEH : Finite E(H) := Set.finite_coe_iff.mpr
    ((Set.finite_coe_iff.mp ‹Finite E(G)›).subset hHG.edgeSet_mono)
  have : Fintype E(H) := Fintype.ofFinite E(H)
  let equiv : ↥S ≃ Fin d := Fintype.equivFinOfCardEq (by simp [hcard])
  let cH : H.EdgeColoring (Fin d) := Graph.EdgeColoring.mk
    (fun e : E(H) ↦ equiv ⟨ψ ⟨e.1, e.2.1⟩, e.2.2.2⟩) (by
      intro e₁ e₂ w hne he₁ he₂ hcol
      have hneG : (⟨e₁.1, e₁.2.1⟩ : E(G)) ≠ ⟨e₂.1, e₂.2.1⟩ :=
        fun h ↦ hne (Subtype.ext (Subtype.mk.inj h))
      exact ψ.ne_of_inc hneG (he₁.mono hHG) (he₂.mono hHG)
        (Subtype.ext_iff.mp (equiv.injective hcol)))
  let incEdgesH : Finset E(H) := Finset.univ.filter fun e : E(H) ↦ H.Inc e x
  have hsub : S ⊆ incEdgesH.image (fun e : E(H) ↦ ψ ⟨e.1, e.2.1⟩) := by
    intro c hc
    have hnot : c ∉ missingColors G ψ x := Finset.disjoint_left.mp hdisj hc
    rw [mem_missingColors, not_forall] at hnot
    obtain ⟨e, henot⟩ := hnot
    rw [not_imp, not_ne_iff] at henot
    have heH : e.1 ∈ E(H) := ⟨e.2, e.2, henot.2 ▸ hc⟩
    have hincH : H.Inc e.1 x := Graph.restrict_inc.mpr ⟨henot.1, e.2, henot.2 ▸ hc⟩
    exact Finset.mem_image.mpr ⟨⟨e.1, heH⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hincH⟩, henot.2⟩
  have hd_inc : d ≤ H.incidenceCount x := by
    rw [← hcard, ← H.card_filter_inc_eq_incidenceCount x]
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have hd_max : d ≤ H.maxIncidenceCount :=
    hd_inc.trans (H.incidenceCount_le_maxIncidenceCount x)
  obtain ⟨hmax, hclass⟩ := H.isClassOne_of_nonempty_edgeColoring_of_le ⟨cH⟩ hd_max
  exact ⟨hspan, hclass, hmax⟩

/-- Threshold lemma: if a proper `(p + q)`-edge-coloring `ψ` of `G` has two vertices `x, y` with
disjoint missing-color sets and incidence counts at least `p` and `q` respectively, then `G`
admits a Class I decomposition with maximum degrees `(p, q)`. -/
theorem exists_classOne_decomp_of_disjoint_missingColors {α β : Type*} (G : Graph α β)
    [Finite V(G)] [Finite E(G)] {p q : ℕ}
    (ψ : G.EdgeColoring (Fin (p + q))) {x y : α}
    (hdisj : Disjoint (missingColors G ψ x) (missingColors G ψ y))
    (hx : p ≤ G.incidenceCount x) (hy : q ≤ G.incidenceCount y) :
    HasClassOneDecomp G p q := by
  classical
  let X := missingColors G ψ x
  let Y := missingColors G ψ y
  let U : Finset (Fin (p + q)) := Finset.univ \ X
  have hYU : Y ⊆ U := Finset.subset_sdiff.mpr ⟨Finset.subset_univ Y, hdisj.symm⟩
  have hsum_x := card_missingColors_add_incidenceCount G ψ x
  have hsum_y := card_missingColors_add_incidenceCount G ψ y
  have hY_le : Y.card ≤ p := by dsimp only [Y]; omega
  have hU_card : U.card + X.card = p + q := by
    dsimp only [U]
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ X), Finset.card_univ,
      Fintype.card_fin]
  have hsub_card : p - Y.card ≤ (U \ Y).card := by
    have hUY := Finset.card_sdiff_add_card_eq_card hYU
    dsimp only [U, X, Y] at hU_card hUY ⊢
    omega
  obtain ⟨R, hRUY, hRcard⟩ := Finset.exists_subset_card_eq hsub_card
  let S := Y ∪ R
  have hdisj_YR : Disjoint Y R := by
    rw [Finset.disjoint_left]
    intro c hcY hcR
    exact (Finset.mem_sdiff.mp (hRUY hcR)).2 hcY
  have hScard : S.card = p := by
    rw [Finset.card_union_of_disjoint hdisj_YR, hRcard]
    omega
  have hSU : S ⊆ U := Finset.union_subset hYU (hRUY.trans Finset.sdiff_subset)
  have hdisj_SX : Disjoint S X := by
    rw [Finset.disjoint_left]
    intro c hcS hcX
    exact (Finset.mem_sdiff.mp (hSU hcS)).2 hcX
  let T : Finset (Fin (p + q)) := Finset.univ \ S
  have hTcard : T.card = q := by
    have hTS := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
    rw [Finset.card_univ, Fintype.card_fin, hScard] at hTS
    dsimp only [T]
    omega
  have hYT : Disjoint Y T := by
    rw [Finset.disjoint_left]
    intro c hcY hcT
    exact (Finset.mem_sdiff.mp hcT).2 (Finset.subset_union_left hcY)
  obtain ⟨hp_span, hp_c1, hp_max⟩ := restrict_colorSubset_isClassOne G ψ S hScard hdisj_SX
  obtain ⟨hq_span, hq_c1, hq_max⟩ := restrict_colorSubset_isClassOne G ψ T hTcard hYT.symm
  let Ep : Set β := {e : β | ∃ he : e ∈ E(G), ψ ⟨e, he⟩ ∈ S}
  let Eq : Set β := {e : β | ∃ he : e ∈ E(G), ψ ⟨e, he⟩ ∈ T}
  refine ⟨G.restrict Ep, G.restrict Eq, hp_span, hq_span, ?_, ?_, hp_c1, hq_c1, hp_max, hq_max⟩
  · rw [Set.disjoint_left]
    rintro e ⟨he, _, hS⟩ ⟨_, _, hT⟩
    exact (Finset.mem_sdiff.mp hT).2 hS
  · ext e
    simp only [Set.mem_union, Graph.edgeSet_restrict, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Ep, Eq]
    refine ⟨?_, fun he ↦ ?_⟩
    · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
    · by_cases hS : ψ ⟨e, he⟩ ∈ S
      · exact Or.inl ⟨he, he, hS⟩
      · exact Or.inr ⟨he, he, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hS⟩⟩

/-- Base case (`k = 0`): if `G` is Class I (`χ'(G) = Δ(G)`) and `p + q = Δ(G)` with `p, q > 0`,
then `G` admits a Class I decomposition with maximum degrees `(p, q)`. -/
theorem exists_classOne_decomp_of_chi_eq_maxIncidenceCount {α β : Type*} (G : Graph α β)
    [Finite V(G)] [Finite E(G)]
    (hχ : G.lineGraph.chromaticNumber = (G.maxIncidenceCount : ℕ∞))
    {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hpq : p + q = G.maxIncidenceCount) :
    HasClassOneDecomp G p q := by
  classical
  have hχ' : G.lineGraph.chromaticNumber = ((p + q : ℕ) : ℕ∞) := hpq ▸ hχ
  obtain ⟨ψ⟩ := SimpleGraph.chromaticNumber_le_iff_colorable.mp hχ'.le
  have hneV : V(G).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have hmax0 : G.maxIncidenceCount = 0 := by simp [G.maxIncidenceCount_def, h]
    omega
  obtain ⟨z, _, hz⟩ := (hneV.image G.incidenceCount).csSup_mem
    ((Set.finite_coe_iff.mp ‹Finite V(G)›).image G.incidenceCount)
  have hinc_z : G.incidenceCount z = p + q := hz.trans hpq.symm
  have hmiss_z : missingColors G ψ z = ∅ := by
    have hsum := card_missingColors_add_incidenceCount G ψ z
    exact Finset.card_eq_zero.mp (by omega)
  have hdisj : Disjoint (missingColors G ψ z) (missingColors G ψ z) := by
    rw [hmiss_z]
    exact Finset.disjoint_empty_left _
  exact exists_classOne_decomp_of_disjoint_missingColors G ψ (x := z) (y := z) hdisj
    (by omega) (by omega)

end ThresholdDecomp

/-! ### 5. Endpoint Degree Bounds on Minimum Color Class Edges -/

section MiddleBounds

private lemma reindex_decomp {α β : Type*} (G : Graph α β) [Finite V(G)] [Finite E(G)]
    {r p q : ℕ} (hr : p + q = r)
    (θ : G.EdgeColoring (Fin r)) {x y : α}
    (hdisj : Disjoint (missingColors G θ x) (missingColors G θ y))
    (hx : p ≤ G.incidenceCount x) (hy : q ≤ G.incidenceCount y) :
    HasClassOneDecomp G p q := by
  let equiv := finCongr hr.symm
  let ψ : G.EdgeColoring (Fin (p + q)) := G.lineGraph.recolorOfEquiv equiv θ
  have hdisj' : Disjoint (missingColors G ψ x) (missingColors G ψ y) := by
    rw [Finset.disjoint_left]
    intro c hcx hcy
    rw [mem_missingColors] at hcx hcy
    have hcx' : equiv.symm c ∈ missingColors G θ x := by
      rw [mem_missingColors]
      intro e hex hcol
      exact hcx e hex (by simp [ψ, equiv, hcol])
    have hcy' : equiv.symm c ∈ missingColors G θ y := by
      rw [mem_missingColors]
      intro e hey hcol
      exact hcy e hey (by simp [ψ, equiv, hcol])
    exact Finset.disjoint_left.mp hdisj hcx' hcy'
  exact exists_classOne_decomp_of_disjoint_missingColors G ψ hdisj' hx hy

private lemma exists_inc_of_notMem_missingColors {α β : Type*} {G : Graph α β} {r : ℕ}
    {θ : G.EdgeColoring (Fin r)} {v : α} {c : Fin r} (hc : c ∉ missingColors G θ v) :
    ∃ e : E(G), G.Inc e v ∧ θ e = c := by
  rw [mem_missingColors, not_forall] at hc
  obtain ⟨e, he⟩ := hc
  rw [not_imp, not_ne_iff] at he
  exact ⟨e, he⟩

private lemma card_le_incidenceCount_of_forall_exists_inc {α β ι : Type*} (G : Graph α β)
    [Finite E(G)] (θ : G.EdgeColoring ι) (x : α) (S : Finset ι)
    (hS : ∀ c ∈ S, ∃ e : E(G), G.Inc e x ∧ θ e = c) :
    S.card ≤ G.incidenceCount x := by
  classical
  have : Fintype E(G) := Fintype.ofFinite E(G)
  let incEdges : Finset E(G) := Finset.univ.filter fun e : E(G) ↦ G.Inc e x
  have hsub : S ⊆ incEdges.image θ := by
    intro c hc
    obtain ⟨e, hex, hce⟩ := hS c hc
    exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hex⟩, hce⟩
  rw [← G.card_filter_inc_eq_incidenceCount x]
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

private lemma middle_step_contradiction {α β : Type*} (G : Graph α β)
    [Finite V(G)] [Finite E(G)] [G.Loopless] {k p q : ℕ}
    (hk : 1 ≤ k) (hpq : p + q = G.maxIncidenceCount + k) (hpq_le : p ≤ q)
    (hno : ¬ HasClassOneDecomp G p q)
    (hr : 0 < G.maxIncidenceCount + k)
    (φ : G.EdgeColoring (Fin (G.maxIncidenceCount + k)))
    (hmin : IsMinLastColorClass G hr φ)
    {e₀ : E(G)} (he₀ : e₀ ∈ colorClassFinset G φ (lastColor (G.maxIncidenceCount + k) hr))
    {u v : α} (hlink : G.IsLink e₀ u v)
    (hu_le : G.incidenceCount u ≤ p - 1) (hv_ge : q ≤ G.incidenceCount v) :
    False := by
  classical
  let r := G.maxIncidenceCount + k
  obtain ⟨hdisj_uv, _, hreach_uv⟩ := minClass_rigidity G hr hmin rfl he₀ hlink
  have huv_ne : u ≠ v := hlink.ne
  have hv_lt : G.incidenceCount v < r := by
    have := G.incidenceCount_le_maxIncidenceCount v
    omega
  obtain ⟨β, hβB⟩ := missingColors_nonempty_of_incidenceCount_lt G φ hv_lt
  have hβ_notA : β ∉ missingColors G φ u := Finset.disjoint_right.mp hdisj_uv hβB
  obtain ⟨e₁, he₁u, hφe₁⟩ := exists_inc_of_notMem_missingColors hβ_notA
  obtain ⟨x, hlink₁⟩ := he₁u
  have hxv : x ≠ v := by
    rintro rfl
    exact (mem_missingColors G φ x β).mp hβB e₁ hlink₁.inc_right hφe₁
  have hx_forall : ∀ c ∈ insert β (missingColors G φ u), ∃ e : E(G), G.Inc e x ∧ φ e = c := by
    intro c hc
    rcases Finset.mem_insert.mp hc with rfl | hcA
    · exact ⟨e₁, hlink₁.inc_right, hφe₁⟩
    · have hcβ : c ≠ β := fun h ↦ hβ_notA (h ▸ hcA)
      exact φ.exists_inc_edge_of_missing_of_reachable hcβ huv_ne (hreach_uv c hcA β hβB)
        ((mem_missingColors G φ u c).mp hcA) hlink₁ hφe₁ hxv
  have hsum_u := card_missingColors_add_incidenceCount G φ u
  have hx_ge : q + 2 ≤ G.incidenceCount x := by
    have hle := card_le_incidenceCount_of_forall_exists_inc G φ x
      (insert β (missingColors G φ u)) hx_forall
    rw [Finset.card_insert_of_notMem hβ_notA] at hle
    omega
  have hdisj_xv : Disjoint (missingColors G φ x) (missingColors G φ v) := by
    rw [Finset.disjoint_left]
    intro γ hγx hγB
    have hγβ : γ ≠ β := fun h ↦ (mem_missingColors G φ x γ).mp hγx e₁ hlink₁.inc_right
      (hφe₁.trans h.symm)
    obtain ⟨α, hαA⟩ := Finset.card_pos.mp (by omega : 0 < (missingColors G φ u).card)
    have hαγ : α ≠ γ := fun h ↦ Finset.disjoint_left.mp hdisj_uv hαA (h ▸ hγB)
    have hαβ : α ≠ β := fun h ↦ hβ_notA (h ▸ hαA)
    have hφe₀ : φ e₀ = lastColor r hr := (mem_colorClassFinset G φ _ e₀).mp he₀
    have hα_last : α ≠ lastColor r hr :=
      fun h ↦ (mem_missingColors G φ u α).mp hαA e₀ hlink.inc_left (hφe₀.trans h.symm)
    have hγ_last : γ ≠ lastColor r hr :=
      fun h ↦ (mem_missingColors G φ v γ).mp hγB e₀ hlink.inc_right (hφe₀.trans h.symm)
    obtain ⟨e_α, he_αx, hφe_α⟩ :=
      hx_forall α (Finset.mem_insert_of_mem hαA)
    have hxu : x ≠ u := fun h ↦ (mem_missingColors G φ u α).mp hαA e_α (h ▸ he_αx) hφe_α
    have hnreach : ¬ (G.colorPairSubgraph φ α γ).Reachable u x :=
      φ.not_reachable_of_missing hαγ huv_ne (hreach_uv α hαA γ hγB)
        ((mem_missingColors G φ u α).mp hαA) hxu hxv
        ((mem_missingColors G φ x γ).mp hγx) ((mem_missingColors G φ v γ).mp hγB)
    let φ₁ := φ.kempeSwapComponent α γ u
    have hφ₁_last : colorClassFinset G φ₁ (lastColor r hr) =
        colorClassFinset G φ (lastColor r hr) := by
      ext e
      simp only [mem_colorClassFinset]
      exact Set.ext_iff.mp
        (φ.kempeSwapComponent_colorClass_eq_of_ne α γ u hα_last.symm hγ_last.symm) e
    have hγ_φ₁_u : ∀ e : E(G), G.Inc e u → φ₁ e ≠ γ :=
      φ.kempeSwapComponent_missing_self_of_missing α γ hlink.left_mem
        ((mem_missingColors G φ u α).mp hαA)
    have hγ_φ₁_x : ∀ e : E(G), G.Inc e x → φ₁ e ≠ γ :=
      (φ.kempeSwapComponent_missing_of_not_reachable α γ hnreach γ).mpr
        ((mem_missingColors G φ x γ).mp hγx)
    have hβ_φ₁_v : ∀ e : E(G), G.Inc e v → φ₁ e ≠ β :=
      (φ.kempeSwapComponent_missing_of_ne α γ u v hαβ.symm hγβ.symm).mpr
        ((mem_missingColors G φ v β).mp hβB)
    have hφ₁_e₁ : φ₁ e₁ = β := by
      rw [φ.kempeSwapComponent_apply_of_ne α γ u (hφe₁ ▸ hαβ.symm) (hφe₁ ▸ hγβ.symm), hφe₁]
    let φ₂ := recolorEdge φ₁ e₁ hlink₁ hγ_φ₁_u hγ_φ₁_x
    have hβ_φ₂_u : ∀ e : E(G), G.Inc e u → φ₂ e ≠ β := by
      intro e heu
      rw [recolorEdge_apply]
      split_ifs with he
      · exact hγβ
      · by_cases hca : φ e = α
        · rw [φ.kempeSwapComponent_apply_of_inc_reachable_left α γ heu
            (Graph.Reachable.refl hlink.left_mem) hca]
          exact hγβ
        · by_cases hcg : φ e = γ
          · rw [φ.kempeSwapComponent_apply_of_inc_reachable_right α γ heu
              (Graph.Reachable.refl hlink.left_mem) hcg]
            exact hαβ
          · rw [φ.kempeSwapComponent_apply_of_ne α γ u hca hcg]
            exact hφe₁ ▸ φ.ne_of_inc he heu hlink₁.inc_left
    have hβ_φ₂_v : ∀ e : E(G), G.Inc e v → φ₂ e ≠ β := by
      intro e hev
      rw [recolorEdge_apply]
      split_ifs with he
      · exact hγβ
      · exact hβ_φ₁_v e hev
    let φ₃ := recolorEdge φ₂ e₀ hlink hβ_φ₂_u hβ_φ₂_v
    have hβ_last : β ≠ lastColor r hr :=
      fun h ↦ (mem_missingColors G φ v β).mp hβB e₀ hlink.inc_right (hφe₀.trans h.symm)
    have hclass₃ : colorClassFinset G φ₃ (lastColor r hr) =
        (colorClassFinset G φ (lastColor r hr)).erase e₀ := by
      rw [← hφ₁_last]
      ext e
      simp only [mem_colorClassFinset, recolorEdge_apply, φ₃, φ₂, Finset.mem_erase, ne_eq]
      split_ifs with h0 h1
      · subst h0
        exact ⟨fun h ↦ (hβ_last h).elim, fun h ↦ (h.1 rfl).elim⟩
      · subst h1
        exact ⟨fun h ↦ (hγ_last h).elim, fun h ↦ (hβ_last (hφ₁_e₁.symm.trans h.2)).elim⟩
      · exact ⟨fun h ↦ ⟨h0, h⟩, fun h ↦ h.2⟩
    have hmin₃ := hmin φ₃ (lastColor r hr)
    change (colorClassFinset G φ (lastColor r hr)).card ≤
      (colorClassFinset G φ₃ (lastColor r hr)).card at hmin₃
    rw [hclass₃, Finset.card_erase_of_mem he₀] at hmin₃
    have hpos : 0 < (colorClassFinset G φ (lastColor r hr)).card :=
      Finset.card_pos.mpr ⟨e₀, he₀⟩
    dsimp only [r] at hmin₃ hpos
    omega
  exact hno (reindex_decomp G hpq φ hdisj_xv (by omega) hv_ge)

/-- Under the minimal counterexample setup (`k ≥ 1`, `p + q = Δ(G) + k`, `p ≤ q`, and no Class I
decomposition with degrees `(p, q)`), any edge `e₀` in the minimum last color class of `φ` with
endpoints `u, v` ordered by `d_G(u) ≤ d_G(v)` satisfies `p + 2 ≤ d_G(u) ≤ d_G(v) ≤ q - 1`. -/
theorem incidenceCount_bounds_of_mem_minClass {α β : Type*} (G : Graph α β)
    [Finite V(G)] [Finite E(G)] [G.Loopless] {k p q : ℕ}
    (hk : 1 ≤ k) (hpq : p + q = G.maxIncidenceCount + k) (hpq_le : p ≤ q)
    (hno : ¬ HasClassOneDecomp G p q)
    (hr : 0 < G.maxIncidenceCount + k)
    (φ : G.EdgeColoring (Fin (G.maxIncidenceCount + k)))
    (hmin : IsMinLastColorClass G hr φ)
    {e₀ : E(G)} (he₀ : e₀ ∈ colorClassFinset G φ (lastColor (G.maxIncidenceCount + k) hr))
    {u v : α} (hlink : G.IsLink e₀ u v)
    (huv : G.incidenceCount u ≤ G.incidenceCount v) :
    p + 2 ≤ G.incidenceCount u ∧ G.incidenceCount u ≤ G.incidenceCount v ∧
      G.incidenceCount v ≤ q - 1 := by
  obtain ⟨hdisj, hsum, _⟩ := minClass_rigidity G hr hmin rfl he₀ hlink
  have hnot_both : ¬ (p ≤ G.incidenceCount u ∧ q ≤ G.incidenceCount v) :=
    fun ⟨hu, hv⟩ ↦ hno (reindex_decomp G hpq φ hdisj hu hv)
  by_cases hv_le : G.incidenceCount v ≤ q - 1
  · exact ⟨by omega, huv, hv_le⟩
  · have hu_le : G.incidenceCount u ≤ p - 1 := by omega
    have hv_ge : q ≤ G.incidenceCount v := by omega
    exact (middle_step_contradiction G hk hpq hpq_le hno hr φ hmin he₀ hlink hu_le
      hv_ge).elim

/-- Symmetric endpoint bound: under the minimal counterexample setup, every endpoint `w` of an
edge `e₀` in the minimum last color class of `φ` satisfies `d_G(w) ≤ q - 1`. -/
theorem incidenceCount_le_sub_one_of_mem_minClass {α β : Type*} (G : Graph α β)
    [Finite V(G)] [Finite E(G)] [G.Loopless] {k p q : ℕ}
    (hk : 1 ≤ k) (hpq : p + q = G.maxIncidenceCount + k) (hpq_le : p ≤ q)
    (hno : ¬ HasClassOneDecomp G p q)
    (hr : 0 < G.maxIncidenceCount + k)
    (φ : G.EdgeColoring (Fin (G.maxIncidenceCount + k)))
    (hmin : IsMinLastColorClass G hr φ)
    {e₀ : E(G)} (he₀ : e₀ ∈ colorClassFinset G φ (lastColor (G.maxIncidenceCount + k) hr))
    {w : α} (hw : G.Inc e₀ w) :
    G.incidenceCount w ≤ q - 1 := by
  obtain ⟨z, hlink⟩ := hw
  rcases le_total (G.incidenceCount w) (G.incidenceCount z) with hwz | hzw
  · exact hwz.trans (incidenceCount_bounds_of_mem_minClass G hk hpq hpq_le hno hr φ
      hmin he₀ hlink hwz).2.2
  · exact (incidenceCount_bounds_of_mem_minClass G hk hpq hpq_le hno hr φ hmin
      he₀ hlink.symm hzw).2.2

end MiddleBounds

end Papers.arxiv_2610_21097
