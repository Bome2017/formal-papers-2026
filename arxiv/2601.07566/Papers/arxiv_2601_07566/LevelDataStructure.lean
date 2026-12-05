module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noam Benson-Tilsen, "Dynamic $(Δ+ 1)$
   Vertex Coloring", arXiv:2601.07566, https://arxiv.org/abs/2601.07566. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2601_07566/README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2601_07566.Preliminaries
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Level Data Structure, Invariants 3.1–3.2, and the Subpalette Lemma (Lemma 3.3)

This module formalizes the level data structure of Table 2 (`tab:objects`), Invariants 3.1 and
3.2 (`inv:down`, `inv:up`), and Lemma 3.3 (`lemma:subpalette`) of Noam Benson-Tilsen,
*Dynamic $(\Delta + 1)$ Vertex Coloring* (`arXiv:2601.07566`, Section 3.1). The neighbor and
color sets are polymorphic over any `[LinearOrder α]` level type so they are shared directly by
both Section 3.1 (`α = ℕ`, levels `{4, ..., L}`) and Section 3.2
(`α = ℤ`, levels `{-1, ..., L}`).

## Main definitions

- `Papers.arxiv_2601_07566.downNeighbors`, `upNeighbors`, `sameLevelNeighbors`:
  $\mathcal{L}(v)$, $\mathcal{H}(v)$, $\mathcal{S}(v)$ (Table 2).
- `Papers.arxiv_2601_07566.upColors`, `downColorPreimage`, `uniqueDownColors`,
  `multiDownColors`, `subpalette`: $\mathcal{C}_{\mathcal{H}(v)}$, $\mathcal{U}_{\mathcal{L}(v)}$,
  $\mathcal{M}_{\mathcal{L}(v)}$, $\mathcal{D}_{N(v)}$ (Table 2).
- `Papers.arxiv_2601_07566.InvDown`, `InvDownLiteral`, `InvUp`: Invariants 3.1 and 3.2.

## Main results

- `Papers.arxiv_2601_07566.sameLevelNeighbors_subset_upNeighbors`: Table 2 Footnote 1.
- `Papers.arxiv_2601_07566.multiDownColors_sdiff_upColors` and
  `counterexample_footnote2_multiDownColors`: exact repair and counterexample for Table 2
  Footnote 2.
- `Papers.arxiv_2601_07566.two_mul_card_subpalette_ge`,
  `card_subpalette_ge_half_down_add_one`, `lemma_subpalette_of_invDown`, and
  `lemma_subpalette_top_level`: sharp proof of Lemma 3.3 (`lemma:subpalette`).
- `Papers.arxiv_2601_07566.not_invDownLiteral_of_nonempty` and
  `counterexample_subpalette_not_omega_delta`: refutations of unexempted literal Invariant 3.1
  and the uniform $\Omega(\Delta)$ bound on $|\mathcal{D}_{N(v)}|$.
-/

public section

namespace Papers.arxiv_2601_07566

open SimpleGraph

section LevelObjects

variable {V C α : Type*}

/-- Down-neighbors `L(v) = {u ∈ N(v) | ℓ(u) < ℓ(v)}` (`arXiv:2601.07566`, Table 2). -/
def downNeighbors [Fintype V] [LinearOrder α]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ : V → α) (v : V) : Finset V :=
  (G.neighborFinset v).filter fun u ↦ ℓ u < ℓ v

/-- Up-neighbors `H(v) = {u ∈ N(v) | ℓ(u) ≥ ℓ(v)}` (`arXiv:2601.07566`, Table 2). -/
def upNeighbors [Fintype V] [LinearOrder α]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ : V → α) (v : V) : Finset V :=
  (G.neighborFinset v).filter fun u ↦ ℓ v ≤ ℓ u

/-- Same-level neighbors `S(v) = {u ∈ N(v) | ℓ(u) = ℓ(v)}` (`arXiv:2601.07566`, Table 2). -/
def sameLevelNeighbors [Fintype V] [LinearOrder α]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ : V → α) (v : V) : Finset V :=
  (G.neighborFinset v).filter fun u ↦ ℓ u = ℓ v

/-- Membership characterization for `downNeighbors`. -/
theorem mem_downNeighbors_iff [Fintype V] [LinearOrder α]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ℓ : V → α} {v u : V} :
    u ∈ downNeighbors G ℓ v ↔ G.Adj v u ∧ ℓ u < ℓ v := by
  simp only [downNeighbors, Finset.mem_filter, SimpleGraph.mem_neighborFinset]

/-- Membership characterization for `upNeighbors`. -/
theorem mem_upNeighbors_iff [Fintype V] [LinearOrder α]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ℓ : V → α} {v u : V} :
    u ∈ upNeighbors G ℓ v ↔ G.Adj v u ∧ ℓ v ≤ ℓ u := by
  simp only [upNeighbors, Finset.mem_filter, SimpleGraph.mem_neighborFinset]

/-- Membership characterization for `sameLevelNeighbors`. -/
theorem mem_sameLevelNeighbors_iff [Fintype V] [LinearOrder α]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ℓ : V → α} {v u : V} :
    u ∈ sameLevelNeighbors G ℓ v ↔ G.Adj v u ∧ ℓ u = ℓ v := by
  simp only [sameLevelNeighbors, Finset.mem_filter, SimpleGraph.mem_neighborFinset]

/-- Table 2 Footnote 1: `S(v) ⊆ H(v)` (`arXiv:2601.07566`, Table 2). -/
theorem sameLevelNeighbors_subset_upNeighbors [Fintype V] [LinearOrder α]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ : V → α) (v : V) :
    sameLevelNeighbors G ℓ v ⊆ upNeighbors G ℓ v := by
  intro u hu
  rw [mem_sameLevelNeighbors_iff] at hu
  exact mem_upNeighbors_iff.mpr ⟨hu.1, le_of_eq hu.2.symm⟩

/-- `L(v)` and `H(v)` are disjoint. -/
theorem downNeighbors_disjoint_upNeighbors [Fintype V] [LinearOrder α]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ : V → α) (v : V) :
    Disjoint (downNeighbors G ℓ v) (upNeighbors G ℓ v) := by
  rw [Finset.disjoint_left]
  intro u hlo hhi
  rw [mem_downNeighbors_iff] at hlo
  rw [mem_upNeighbors_iff] at hhi
  exact not_lt_of_ge hhi.2 hlo.2

/-- `L(v) ∪ H(v) = N(v)`. -/
theorem downNeighbors_union_upNeighbors [Fintype V] [DecidableEq V] [LinearOrder α]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ : V → α) (v : V) :
    downNeighbors G ℓ v ∪ upNeighbors G ℓ v = G.neighborFinset v := by
  ext u
  simp only [Finset.mem_union, mem_downNeighbors_iff, mem_upNeighbors_iff,
    SimpleGraph.mem_neighborFinset]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  · intro h
    rcases lt_or_ge (ℓ u) (ℓ v) with hlt | hge
    · exact Or.inl ⟨h, hlt⟩
    · exact Or.inr ⟨h, hge⟩

/-- `|L(v)| + |H(v)| = deg(v)`. -/
theorem card_downNeighbors_add_card_upNeighbors [Fintype V] [LinearOrder α]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ : V → α) (v : V) :
    (downNeighbors G ℓ v).card + (upNeighbors G ℓ v).card = G.degree v := by
  classical
  rw [← Finset.card_union_of_disjoint (downNeighbors_disjoint_upNeighbors G ℓ v),
    downNeighbors_union_upNeighbors, SimpleGraph.card_neighborFinset_eq_degree]

/-- `L(v) ∪ S(v) = {u ∈ N(v) | ℓ(u) ≤ ℓ(v)}`. -/
theorem downNeighbors_union_sameLevelNeighbors [Fintype V] [DecidableEq V] [LinearOrder α]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ : V → α) (v : V) :
    downNeighbors G ℓ v ∪ sameLevelNeighbors G ℓ v =
      (G.neighborFinset v).filter fun u ↦ ℓ u ≤ ℓ v := by
  ext u
  simp only [Finset.mem_union, mem_downNeighbors_iff, mem_sameLevelNeighbors_iff,
    Finset.mem_filter, SimpleGraph.mem_neighborFinset, le_iff_lt_or_eq]
  tauto

/-- Colors `C_{H(v)}` assigned to at least one up-neighbor of `v` (`arXiv:2601.07566`, Table 2). -/
def upColors [Fintype V] [DecidableEq C] [LinearOrder α]
    (G : SimpleGraph V) [DecidableRel G.Adj] (χ : V → C) (ℓ : V → α) (v : V) : Finset C :=
  (upNeighbors G ℓ v).image χ

/-- Membership characterization for `upColors`. -/
theorem mem_upColors_iff [Fintype V] [DecidableEq C] [LinearOrder α]
    {G : SimpleGraph V} [DecidableRel G.Adj] {χ : V → C} {ℓ : V → α} {v : V} {c : C} :
    c ∈ upColors G χ ℓ v ↔ ∃ u ∈ upNeighbors G ℓ v, χ u = c := by
  simp only [upColors, Finset.mem_image]

/-- Down-neighbors of `v` currently colored with `c`. -/
def downColorPreimage [Fintype V] [DecidableEq C] [LinearOrder α]
    (G : SimpleGraph V) [DecidableRel G.Adj] (χ : V → C) (ℓ : V → α)
    (v : V) (c : C) : Finset V :=
  (downNeighbors G ℓ v).filter fun u ↦ χ u = c

/-- Membership characterization for `downColorPreimage`. -/
theorem mem_downColorPreimage_iff [Fintype V] [DecidableEq C] [LinearOrder α]
    {G : SimpleGraph V} [DecidableRel G.Adj] {χ : V → C} {ℓ : V → α}
    {v u : V} {c : C} :
    u ∈ downColorPreimage G χ ℓ v c ↔ G.Adj v u ∧ ℓ u < ℓ v ∧ χ u = c := by
  simp only [downColorPreimage, Finset.mem_filter, mem_downNeighbors_iff, and_assoc]

/-- Colors `U_{L(v)}` assigned to exactly one down-neighbor of `v`
(`arXiv:2601.07566`, Table 2). -/
def uniqueDownColors [Fintype V] [Fintype C] [DecidableEq C] [LinearOrder α]
    (G : SimpleGraph V) [DecidableRel G.Adj] (χ : V → C) (ℓ : V → α) (v : V) : Finset C :=
  Finset.univ.filter fun c ↦ (downColorPreimage G χ ℓ v c).card = 1

/-- Membership characterization for `uniqueDownColors`. -/
theorem mem_uniqueDownColors_iff [Fintype V] [Fintype C] [DecidableEq C] [LinearOrder α]
    {G : SimpleGraph V} [DecidableRel G.Adj] {χ : V → C} {ℓ : V → α} {v : V} {c : C} :
    c ∈ uniqueDownColors G χ ℓ v ↔ (downColorPreimage G χ ℓ v c).card = 1 := by
  simp only [uniqueDownColors, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Colors `M_{L(v)}` assigned to at least two down-neighbors of `v`
(`arXiv:2601.07566`, Table 2). -/
def multiDownColors [Fintype V] [Fintype C] [DecidableEq C] [LinearOrder α]
    (G : SimpleGraph V) [DecidableRel G.Adj] (χ : V → C) (ℓ : V → α) (v : V) : Finset C :=
  Finset.univ.filter fun c ↦ 2 ≤ (downColorPreimage G χ ℓ v c).card

/-- Subpalette `D_{N(v)} = C \ C_{H(v)} \ M_{L(v)}` of colors used by no up-neighbor and
at most one down-neighbor of `v` (`arXiv:2601.07566`, Table 2). -/
def subpalette [Fintype V] [Fintype C] [DecidableEq C] [LinearOrder α]
    (G : SimpleGraph V) [DecidableRel G.Adj] (χ : V → C) (ℓ : V → α) (v : V) : Finset C :=
  (Finset.univ \ upColors G χ ℓ v) \ multiDownColors G χ ℓ v

/-- Membership characterization for `subpalette`: a color `c` belongs to `D_{N(v)}` iff no
up-neighbor has color `c` and at most one down-neighbor has color `c`. -/
theorem mem_subpalette_iff [Fintype V] [Fintype C] [DecidableEq C] [LinearOrder α]
    {G : SimpleGraph V} [DecidableRel G.Adj] {χ : V → C} {ℓ : V → α} {v : V} {c : C} :
    c ∈ subpalette G χ ℓ v ↔
      c ∉ upColors G χ ℓ v ∧ (downColorPreimage G χ ℓ v c).card ≤ 1 := by
  simp only [subpalette, multiDownColors, Finset.mem_sdiff, Finset.mem_univ, true_and,
    Finset.mem_filter, not_le]
  exact and_congr_right fun _ ↦ by omega

/-- Table 2 Footnote 2 (repaired): `M_{L(v)} \ C_{H(v)} = C \ B_{N(v)} \ C_{H(v)} \ U_{L(v)}`
(`arXiv:2601.07566`, Table 2 Footnote 2). -/
theorem multiDownColors_sdiff_upColors [Fintype V] [Fintype C] [DecidableEq C] [LinearOrder α]
    (G : SimpleGraph V) [DecidableRel G.Adj] (χ : V → C) (ℓ : V → α) (v : V) :
    multiDownColors G χ ℓ v \ upColors G χ ℓ v =
      (((Finset.univ \ blankColors G χ v) \ upColors G χ ℓ v) \
        uniqueDownColors G χ ℓ v) := by
  ext c
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, multiDownColors, uniqueDownColors,
    Finset.mem_filter, mem_blankColors_iff, mem_upColors_iff, not_forall, not_exists, not_and]
  constructor
  · rintro ⟨hge, hno_up⟩
    have hpos : 0 < (downColorPreimage G χ ℓ v c).card := by omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
    simp only [downColorPreimage, Finset.mem_filter, mem_downNeighbors_iff] at hu
    refine ⟨⟨⟨u, hu.1.1, by simp [hu.2]⟩, hno_up⟩, by omega⟩
  · rintro ⟨⟨⟨u, hadj, hcu⟩, hno_up⟩, hne1⟩
    push Not at hcu
    have hlo : u ∈ downNeighbors G ℓ v := by
      rw [mem_downNeighbors_iff]
      refine ⟨hadj, ?_⟩
      by_contra hnot
      push Not at hnot
      exact hno_up u (mem_upNeighbors_iff.mpr ⟨hadj, hnot⟩) hcu
    have hmem : u ∈ downColorPreimage G χ ℓ v c :=
      Finset.mem_filter.mpr ⟨hlo, hcu⟩
    have hpos : 0 < (downColorPreimage G χ ℓ v c).card := Finset.card_pos.mpr ⟨u, hmem⟩
    exact ⟨by omega, hno_up⟩

/-- Exact disjoint decomposition `D_{N(v)} = B_{N(v)} ∪ (U_{L(v)} \ C_{H(v)})`. -/
theorem subpalette_eq_blank_union_unique [Fintype V] [Fintype C] [DecidableEq C] [LinearOrder α]
    (G : SimpleGraph V) [DecidableRel G.Adj] (χ : V → C) (ℓ : V → α) (v : V) :
    subpalette G χ ℓ v =
      blankColors G χ v ∪ (uniqueDownColors G χ ℓ v \ upColors G χ ℓ v) := by
  ext c
  simp only [mem_subpalette_iff, Finset.mem_union, Finset.mem_sdiff, mem_blankColors_iff,
    uniqueDownColors, Finset.mem_filter, Finset.mem_univ, true_and, mem_upColors_iff,
    not_exists, not_and]
  constructor
  · rintro ⟨hno_up, hle1⟩
    by_cases h0 : (downColorPreimage G χ ℓ v c).card = 0
    · left
      intro u hadj hcu
      rcases lt_or_ge (ℓ u) (ℓ v) with hlt | hge
      · have hmem : u ∈ downColorPreimage G χ ℓ v c :=
          Finset.mem_filter.mpr ⟨mem_downNeighbors_iff.mpr ⟨hadj, hlt⟩, hcu⟩
        have hpos := Finset.card_pos.mpr ⟨u, hmem⟩
        omega
      · exact hno_up u (mem_upNeighbors_iff.mpr ⟨hadj, hge⟩) hcu
    · right
      exact ⟨by omega, hno_up⟩
  · rintro (hblank | ⟨h1, hno_up⟩)
    · refine ⟨fun u hu ↦ hblank u (mem_upNeighbors_iff.mp hu).1, ?_⟩
      have hemp : downColorPreimage G χ ℓ v c = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro u hu
        simp only [downColorPreimage, Finset.mem_filter, mem_downNeighbors_iff] at hu
        exact hblank u hu.1.1 hu.2
      simp [hemp]
    · exact ⟨hno_up, by omega⟩

/-- Counterexample to the literal equality in Table 2 Footnote 2 (`arXiv:2601.07566`, Table 2):
when a color `c` is shared by two down-neighbors and one up-neighbor, `c ∈ M_{L(v)}` but
`c ∉ C \ B_{N(v)} \ C_{H(v)} \ U_{L(v)}`. -/
theorem counterexample_footnote2_multiDownColors :
    let G : SimpleGraph (Fin 4) := SimpleGraph.fromRel fun a b ↦ a = 0 ∨ b = 0
    let ℓ : Fin 4 → ℕ := fun | 0 => 5 | 1 => 4 | 2 => 4 | 3 => 6
    let χ : Fin 4 → Fin 4 := fun | 0 => 1 | 1 => 0 | 2 => 0 | 3 => 0
    multiDownColors G χ ℓ 0 ≠
      (((Finset.univ \ blankColors G χ 0) \ upColors G χ ℓ 0) \
        uniqueDownColors G χ ℓ 0) := by
  intro G ℓ χ heq
  have hmem : (0 : Fin 4) ∈ multiDownColors G χ ℓ 0 := by
    simp only [multiDownColors, Finset.mem_filter, Finset.mem_univ, true_and]
    have hsub : ({1, 2} : Finset (Fin 4)) ⊆ downColorPreimage G χ ℓ 0 0 := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl <;>
        exact Finset.mem_filter.mpr ⟨mem_downNeighbors_iff.mpr ⟨by decide, by decide⟩, rfl⟩
    exact le_trans (by decide : 2 ≤ ({1, 2} : Finset (Fin 4)).card) (Finset.card_le_card hsub)
  have hnot : (0 : Fin 4) ∉
      (((Finset.univ \ blankColors G χ 0) \ upColors G χ ℓ 0) \
        uniqueDownColors G χ ℓ 0) := by
    simp only [Finset.mem_sdiff, not_and, not_not]
    intro h
    exfalso
    exact h.2 (mem_upColors_iff.mpr
      ⟨3, mem_upNeighbors_iff.mpr ⟨by decide, by decide⟩, rfl⟩)
  exact hnot (heq ▸ hmem)

end LevelObjects

section SubpaletteLemma

variable {V C α : Type*}

/-- Core double-counting step in the proof of Lemma 3.3 (`arXiv:2601.07566`, `lemma:subpalette`):
`2 * |M_{L(v)}| + |U_{L(v)}| ≤ |L(v)|`. -/
theorem two_mul_card_multiDownColors_add_unique_le [Fintype V] [Fintype C] [DecidableEq C]
    [LinearOrder α] (G : SimpleGraph V) [DecidableRel G.Adj]
    (χ : V → C) (ℓ : V → α) (v : V) :
    2 * (multiDownColors G χ ℓ v).card + (uniqueDownColors G χ ℓ v).card ≤
      (downNeighbors G ℓ v).card := by
  have hdisj : Disjoint (multiDownColors G χ ℓ v) (uniqueDownColors G χ ℓ v) := by
    rw [Finset.disjoint_left]
    intro c hm hu
    simp only [multiDownColors, uniqueDownColors, Finset.mem_filter, Finset.mem_univ,
      true_and] at hm hu
    omega
  have hfiber :
      (downNeighbors G ℓ v).card =
        ∑ c : C, (downColorPreimage G χ ℓ v c).card := by
    simpa [downColorPreimage] using
      (Finset.card_eq_sum_card_fiberwise (f := χ) (s := downNeighbors G ℓ v)
        (t := (Finset.univ : Finset C)) (fun _ _ ↦ Finset.mem_univ _))
  have hsub :
      multiDownColors G χ ℓ v ∪ uniqueDownColors G χ ℓ v ⊆ (Finset.univ : Finset C) :=
    Finset.subset_univ _
  have h1 :
      2 * (multiDownColors G χ ℓ v).card ≤
        ∑ c ∈ multiDownColors G χ ℓ v, (downColorPreimage G χ ℓ v c).card := by
    calc
      2 * (multiDownColors G χ ℓ v).card
          = ∑ _c ∈ multiDownColors G χ ℓ v, 2 := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ c ∈ multiDownColors G χ ℓ v, (downColorPreimage G χ ℓ v c).card :=
        Finset.sum_le_sum fun c hc ↦ (Finset.mem_filter.mp hc).2
  have h2 :
      (uniqueDownColors G χ ℓ v).card =
        ∑ c ∈ uniqueDownColors G χ ℓ v, (downColorPreimage G χ ℓ v c).card := by
    calc
      (uniqueDownColors G χ ℓ v).card
          = ∑ _c ∈ uniqueDownColors G χ ℓ v, 1 := by simp
      _ = ∑ c ∈ uniqueDownColors G χ ℓ v, (downColorPreimage G χ ℓ v c).card :=
        Finset.sum_congr rfl fun c hc ↦ ((Finset.mem_filter.mp hc).2).symm
  calc
    2 * (multiDownColors G χ ℓ v).card + (uniqueDownColors G χ ℓ v).card
        ≤ (∑ c ∈ multiDownColors G χ ℓ v, (downColorPreimage G χ ℓ v c).card) +
          (∑ c ∈ uniqueDownColors G χ ℓ v, (downColorPreimage G χ ℓ v c).card) := by omega
    _ = ∑ c ∈ multiDownColors G χ ℓ v ∪ uniqueDownColors G χ ℓ v,
          (downColorPreimage G χ ℓ v c).card := (Finset.sum_union hdisj).symm
    _ ≤ ∑ c : C, (downColorPreimage G χ ℓ v c).card :=
      Finset.sum_le_sum_of_subset hsub
    _ = (downNeighbors G ℓ v).card := hfiber.symm

/-- Sharp unconditional integer lower bound for Lemma 3.3 (`lemma:subpalette`,
`arXiv:2601.07566`): whenever `G.degree v < Fintype.card C` (in particular `G.degree v ≤ Δ`
and `|C| = Δ + 1`), `2 * |D_{N(v)}| ≥ |L(v)| + |U_{L(v)}| + 2`. -/
theorem two_mul_card_subpalette_ge [Fintype V] [Fintype C] [DecidableEq C] [LinearOrder α]
    {G : SimpleGraph V} [DecidableRel G.Adj] (χ : V → C) (ℓ : V → α) {v : V}
    (hdeg : G.degree v < Fintype.card C) :
    (downNeighbors G ℓ v).card + (uniqueDownColors G χ ℓ v).card + 2 ≤
      2 * (subpalette G χ ℓ v).card := by
  have hpart := card_downNeighbors_add_card_upNeighbors G ℓ v
  have hup_img : (upColors G χ ℓ v).card ≤ (upNeighbors G ℓ v).card :=
    Finset.card_image_le
  have hup_le : (upColors G χ ℓ v).card ≤ Fintype.card C := Finset.card_le_univ _
  have hsdiff1 :
      (Finset.univ \ upColors G χ ℓ v).card = Fintype.card C - (upColors G χ ℓ v).card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ]
  have hsdiff2 :
      (Finset.univ \ upColors G χ ℓ v).card - (multiDownColors G χ ℓ v).card ≤
        (subpalette G χ ℓ v).card := by
    rw [subpalette]
    exact Finset.le_card_sdiff _ _
  have hmulti := two_mul_card_multiDownColors_add_unique_le G χ ℓ v
  omega

/-- Real-valued subpalette lower bound (repaired Lemma 3.3 core, `arXiv:2601.07566`):
`|D_{N(v)}| ≥ |L(v)| / 2 + 1` whenever `G.degree v < Fintype.card C`. -/
theorem card_subpalette_ge_half_down_add_one [Fintype V] [Fintype C] [DecidableEq C]
    [LinearOrder α] {G : SimpleGraph V} [DecidableRel G.Adj]
    (χ : V → C) (ℓ : V → α) {v : V}
    (hdeg : G.degree v < Fintype.card C) :
    ((downNeighbors G ℓ v).card : ℝ) / 2 + 1 ≤ ((subpalette G χ ℓ v).card : ℝ) := by
  have h := two_mul_card_subpalette_ge χ ℓ hdeg
  have hcast :
      ((downNeighbors G ℓ v).card : ℝ) + ((uniqueDownColors G χ ℓ v).card : ℝ) + 2 ≤
        2 * ((subpalette G χ ℓ v).card : ℝ) := by exact_mod_cast h
  have hu_nonneg : (0 : ℝ) ≤ ((uniqueDownColors G χ ℓ v).card : ℝ) := Nat.cast_nonneg _
  linarith

/-- Whenever `G.degree v < Fintype.card C`, the subpalette `D_{N(v)}` is nonempty. -/
theorem subpalette_nonempty [Fintype V] [Fintype C] [DecidableEq C] [LinearOrder α]
    {G : SimpleGraph V} [DecidableRel G.Adj] (χ : V → C) (ℓ : V → α) {v : V}
    (hdeg : G.degree v < Fintype.card C) :
    (subpalette G χ ℓ v).Nonempty := by
  have h := two_mul_card_subpalette_ge χ ℓ hdeg
  exact Finset.card_pos.mp (by omega)

/-- Fan-out at most `1` (`arXiv:2601.07566`, Section 3.1): for any `c ∈ D_{N(v)}`, no
up-neighbor of `v` has color `c` and at most one down-neighbor of `v` has color `c`. -/
theorem fanout_le_one_of_mem_subpalette [Fintype V] [Fintype C] [DecidableEq C] [LinearOrder α]
    {G : SimpleGraph V} [DecidableRel G.Adj] {χ : V → C} {ℓ : V → α} {v : V}
    {c : C} (hc : c ∈ subpalette G χ ℓ v) :
    (∀ u ∈ upNeighbors G ℓ v, χ u ≠ c) ∧
    (downColorPreimage G χ ℓ v c).card ≤ 1 := by
  rw [mem_subpalette_iff] at hc
  refine ⟨fun u hu hcu ↦ hc.1 (mem_upColors_iff.mpr ⟨u, hu, hcu⟩), hc.2⟩

/-- Repaired Invariant 3.1 (`inv:down`, `arXiv:2601.07566`, Section 3.1): for every vertex `v`
above the base level (`4 < ℓ v`), the number of down-neighbors is at least `β ^ (ℓ v - 5)`. -/
def InvDown [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (β : ℕ) (ℓ : V → ℕ) : Prop :=
  ∀ v : V, 4 < ℓ v → β ^ (ℓ v - 5) ≤ (downNeighbors G ℓ v).card

/-- Characterization of `InvDown`. -/
theorem invDown_iff [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {β : ℕ} {ℓ : V → ℕ} :
    InvDown G β ℓ ↔ ∀ v : V, 4 < ℓ v → β ^ (ℓ v - 5) ≤ (downNeighbors G ℓ v).card :=
  Iff.rfl

/-- Literal (unexempted) Invariant 3.1 (`inv:down`, `arXiv:2601.07566`, Section 3.1) requiring
`β ^ (ℓ v - 5) ≤ |L(v)|` for every `v ∈ V` without exempting base-level vertices. -/
def InvDownLiteral [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (β : ℕ)
    (ℓ : V → ℤ) : Prop :=
  ∀ v : V, ((β : ℝ) ^ (ℓ v - 5)) ≤ ((downNeighbors G ℓ v).card : ℝ)

/-- Invariant 3.2 (`inv:up`, `arXiv:2601.07566`, Section 3.1): for every vertex `v`, the number
of down- and same-level neighbors is at most `β ^ (ℓ v)`. -/
def InvUp [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (β : ℕ) (ℓ : V → ℕ) : Prop :=
  ∀ v : V, ((G.neighborFinset v).filter fun u ↦ ℓ u ≤ ℓ v).card ≤ β ^ (ℓ v)

/-- Characterization of `InvUp`. -/
theorem invUp_iff [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {β : ℕ} {ℓ : V → ℕ} :
    InvUp G β ℓ ↔ ∀ v : V, ((G.neighborFinset v).filter fun u ↦ ℓ u ≤ ℓ v).card ≤ β ^ (ℓ v) :=
  Iff.rfl

/-- Unexempted literal Invariant 3.1 is unsatisfiable on every nonempty finite graph for every
`β > 0`, because a vertex minimizing `ℓ` has zero down-neighbors while `β ^ (ℓ v - 5) > 0`
(`arXiv:2601.07566`, Section 3.1 `inv:down`). -/
theorem not_invDownLiteral_of_nonempty [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {β : ℕ} (hβ : 0 < β) (ℓ : V → ℤ) :
    ¬ InvDownLiteral G β ℓ := by
  intro hinv
  obtain ⟨v, _, hvmin⟩ := Finset.exists_min_image Finset.univ ℓ Finset.univ_nonempty
  have hemp : downNeighbors G ℓ v = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro u hu
    have hlt : ℓ u < ℓ v := (mem_downNeighbors_iff.mp hu).2
    have hle : ℓ v ≤ ℓ u := hvmin u (Finset.mem_univ u)
    omega
  have hv := hinv v
  rw [hemp, Finset.card_empty, Nat.cast_zero] at hv
  have hpos : (0 : ℝ) < (β : ℝ) ^ (ℓ v - 5) := zpow_pos (Nat.cast_pos.mpr hβ) _
  linarith

/-- Repaired Lemma 3.3 (`lemma:subpalette`, `arXiv:2601.07566`, Section 3.1): under repaired
Invariant 3.1 (`InvDown`) and `G.degree v ≤ Δ` with `|C| = Δ + 1`, every vertex above the base
level (`4 < ℓ v`) satisfies `|D_{N(v)}| ≥ β^(ℓ(v) - 5) / 2 + 1 = Ω(β^{ℓ(v)})`. -/
theorem lemma_subpalette_of_invDown [Fintype V] [Fintype C] [DecidableEq C]
    {G : SimpleGraph V} [DecidableRel G.Adj] {β Δ : ℕ} {χ : V → C} {ℓ : V → ℕ}
    (hcard : Fintype.card C = Δ + 1) (hdown : InvDown G β ℓ) {v : V}
    (hdeg : G.degree v ≤ Δ) (hl : 4 < ℓ v) :
    ((β ^ (ℓ v - 5) : ℕ) : ℝ) / 2 + 1 ≤ ((subpalette G χ ℓ v).card : ℝ) := by
  have h1 := card_subpalette_ge_half_down_add_one (G := G) χ ℓ (v := v) (by omega)
  have h2 : ((β ^ (ℓ v - 5) : ℕ) : ℝ) ≤ ((downNeighbors G ℓ v).card : ℝ) := by
    exact_mod_cast hdown v hl
  linarith

/-- Top-level specialization of Lemma 3.3 (`lemma:subpalette`): when `Δ ≤ β^(ℓ v)` (at the top
level `L = ⌈log_β Δ⌉`), `|D_{N(v)}| ≥ Δ / (2 β^5) + 1 = Ω(Δ)`. -/
theorem lemma_subpalette_top_level [Fintype V] [Fintype C] [DecidableEq C]
    {G : SimpleGraph V} [DecidableRel G.Adj] {β Δ : ℕ} {χ : V → C} {ℓ : V → ℕ}
    (hβ : 0 < β) (hcard : Fintype.card C = Δ + 1) (hdown : InvDown G β ℓ) {v : V}
    (hdeg : G.degree v ≤ Δ) (hl : 5 ≤ ℓ v) (htop : Δ ≤ β ^ (ℓ v)) :
    (Δ : ℝ) / (2 * (β : ℝ) ^ 5) + 1 ≤ ((subpalette G χ ℓ v).card : ℝ) := by
  have h1 := lemma_subpalette_of_invDown (χ := χ) hcard hdown hdeg (by omega)
  have hpow_nat : β ^ (ℓ v) = β ^ (ℓ v - 5) * β ^ 5 := by
    rw [← pow_add, Nat.sub_add_cancel hl]
  have htop_r : (Δ : ℝ) ≤ ((β ^ (ℓ v - 5) : ℕ) : ℝ) * (β : ℝ) ^ 5 := by
    have : Δ ≤ β ^ (ℓ v - 5) * β ^ 5 := hpow_nat ▸ htop
    exact_mod_cast this
  have hβ5_pos : (0 : ℝ) < (β : ℝ) ^ 5 := pow_pos (Nat.cast_pos.mpr hβ) 5
  have hdiv : (Δ : ℝ) / (2 * (β : ℝ) ^ 5) ≤ ((β ^ (ℓ v - 5) : ℕ) : ℝ) / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  linarith

/-- Counterexample refuting the uniform `|D_{N(v)}| ∈ Ω(Δ)` claim in Lemma 3.3
(`arXiv:2601.07566`, `lemma:subpalette`): for every `β ≥ 2` and `L ≥ 5` (so `Δ = β ^ L` is
arbitrarily large), there exist a finite graph `G` with maximum degree `Δ`, a level function
`ℓ : V → {4, ..., L}` satisfying both `InvDown` and `InvUp` at every vertex, a proper
`(Δ + 1)`-coloring `χ`, and a vertex `v` with `|D_{N(v)}| = 1`. -/
theorem counterexample_subpalette_not_omega_delta {β L : ℕ} (hβ : 2 ≤ β) (hL : 5 ≤ L) :
    let Δ := β ^ L
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj)
      (ℓ : V → ℕ) (χ : V → Fin (Δ + 1)) (v : V),
      (∀ u, 4 ≤ ℓ u ∧ ℓ u ≤ L) ∧
      G.maxDegree = Δ ∧
      InvDown G β ℓ ∧
      InvUp G β ℓ ∧
      IsProperColoring G χ ∧
      (subpalette G χ ℓ v).card = 1 := by
  intro Δ
  have hΔ_pos : 0 < Δ := pow_pos (by omega) L
  have hNeZ : NeZero Δ := ⟨hΔ_pos.ne'⟩
  let r : ℕ := β ^ (L - 5)
  have hr_le : r + 1 ≤ Δ := by
    have hpow : Δ = r * β ^ 5 := by
      dsimp only [Δ, r]
      rw [← pow_add, Nat.sub_add_cancel hL]
    have hr_pos : 1 ≤ r := Nat.one_le_pow (L - 5) β (by omega)
    have hβ5 : 2 ≤ β ^ 5 := by
      calc 2 ≤ 2 ^ 5 := by decide
        _ ≤ β ^ 5 := Nat.pow_le_pow_left hβ 5
    have hmul : r * 2 ≤ r * β ^ 5 := Nat.mul_le_mul_left r hβ5
    omega
  let V := Unit ⊕ Fin Δ ⊕ Fin Δ
  let adj : V → V → Prop := fun a b ↦
    match a, b with
    | .inl (), .inr (.inl _) => True
    | .inr (.inl _), .inl () => True
    | .inr (.inl i), .inr (.inr j) => (j - i).val < r
    | .inr (.inr j), .inr (.inl i) => (j - i).val < r
    | _, _ => False
  have hadj_symm : Std.Symm adj :=
    ⟨fun a b h ↦ by
      rcases a with ⟨⟩ | (i | j) <;> rcases b with ⟨⟩ | (i' | j') <;> exact h⟩
  have hadj_loopless : Std.Irrefl adj :=
    ⟨fun a ↦ by rcases a with ⟨⟩ | (i | j) <;> simp [adj]⟩
  let G : SimpleGraph V := { Adj := adj, symm := hadj_symm, loopless := hadj_loopless }
  let instDec : DecidableRel G.Adj := fun a b ↦ by
    rcases a with ⟨⟩ | (i | j) <;> rcases b with ⟨⟩ | (i' | j') <;>
      dsimp only [G, adj] <;> infer_instance
  let ℓ : V → ℕ := fun a ↦
    match a with
    | .inl () => 4
    | .inr (.inl _) => L
    | .inr (.inr _) => 4
  let χ : V → Fin (Δ + 1) := fun a ↦
    match a with
    | .inl () => 0
    | .inr (.inl i) => i.succ
    | .inr (.inr _) => 0
  have hcard_sub_r : ∀ i : Fin Δ,
      (Finset.univ.filter fun j : Fin Δ ↦ (j - i).val < r).card = r := by
    intro i
    have hbij :
        (Finset.univ.filter fun j : Fin Δ ↦ (j - i).val < r).card = (Finset.range r).card := by
      refine Finset.card_bij (fun j _ ↦ (j - i).val) ?_ ?_ ?_
      · intro j hj
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
      · intro j₁ _ j₂ _ h
        have hsub : j₁ - i = j₂ - i := Fin.ext h
        exact sub_left_injective hsub
      · intro k hk
        have hk_lt : k < r := Finset.mem_range.mp hk
        have hk_Δ : k < Δ := by omega
        let t : Fin Δ := ⟨k, hk_Δ⟩
        refine ⟨t + i, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, add_sub_cancel_right]
          exact hk_lt
        · simp [add_sub_cancel_right, t]
    rw [hbij, Finset.card_range]
  have hcard_sub_l : ∀ j : Fin Δ,
      (Finset.univ.filter fun i : Fin Δ ↦ (j - i).val < r).card = r := by
    intro j
    have hbij :
        (Finset.univ.filter fun i : Fin Δ ↦ (j - i).val < r).card = (Finset.range r).card := by
      refine Finset.card_bij (fun i _ ↦ (j - i).val) ?_ ?_ ?_
      · intro i hi
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      · intro i₁ _ i₂ _ h
        have hsub : j - i₁ = j - i₂ := Fin.ext h
        exact sub_right_injective hsub
      · intro k hk
        have hk_lt : k < r := Finset.mem_range.mp hk
        have hk_Δ : k < Δ := by omega
        let t : Fin Δ := ⟨k, hk_Δ⟩
        refine ⟨j - t, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, sub_sub_cancel]
          exact hk_lt
        · simp [sub_sub_cancel, t]
    rw [hbij, Finset.card_range]
  have hdeg_v : G.degree (.inl ()) = Δ := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hbij : (G.neighborFinset (.inl ())).card = (Finset.univ : Finset (Fin Δ)).card := by
      refine Finset.card_bij
        (fun a _ ↦ match a with | .inr (.inl i) => i | _ => ⟨0, hΔ_pos⟩)
        ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a₁ ha₁ a₂ ha₂ h
        rw [SimpleGraph.mem_neighborFinset] at ha₁ ha₂
        rcases a₁ with ⟨⟩ | (i₁ | j₁) <;> rcases a₂ with ⟨⟩ | (i₂ | j₂)
        all_goals try exact False.elim ha₁
        all_goals try exact False.elim ha₂
        exact congrArg (Sum.inr ∘ Sum.inl) h
      · intro i _
        refine ⟨.inr (.inl i), ?_, rfl⟩
        rw [SimpleGraph.mem_neighborFinset]
        trivial
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  have hdeg_u : ∀ i : Fin Δ, G.degree (.inr (.inl i)) = 1 + r := by
    intro i
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hset : G.neighborFinset (.inr (.inl i)) =
        insert (.inl () : V)
          ((Finset.univ.filter fun j : Fin Δ ↦ (j - i).val < r).image
            (fun j ↦ .inr (.inr j))) := by
      ext a
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_image,
        Finset.mem_filter, Finset.mem_univ, true_and]
      rcases a with ⟨⟩ | (i' | j)
      · simp [G, adj]
      · simp only [G, adj, reduceCtorEq, false_or, false_iff, not_exists, not_and]
        intro _ _ h
        injection h with h'
        injection h'
      · simp only [G, adj, reduceCtorEq, false_or]
        refine ⟨fun h ↦ ⟨j, h, rfl⟩, ?_⟩
        rintro ⟨a, ha, heq⟩
        injection heq with h'
        injection h' with h''
        exact h'' ▸ ha
    rw [hset, Finset.card_insert_of_notMem (by simp),
      Finset.card_image_of_injective _ (fun _ _ h ↦ by injection h with h'; injection h'),
      hcard_sub_r i, add_comm]
  have hdeg_w : ∀ j : Fin Δ, G.degree (.inr (.inr j)) = r := by
    intro j
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hset : G.neighborFinset (.inr (.inr j)) =
        (Finset.univ.filter fun i : Fin Δ ↦ (j - i).val < r).image
          (fun i ↦ .inr (.inl i)) := by
      ext a
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
      rcases a with ⟨⟩ | (i | j')
      · simp [G, adj]
      · simp only [G, adj]
        refine ⟨fun h ↦ ⟨i, h, rfl⟩, ?_⟩
        rintro ⟨a, ha, heq⟩
        injection heq with h'
        injection h' with h''
        exact h'' ▸ ha
      · simp only [G, adj, false_iff, not_exists, not_and]
        intro _ _ h
        injection h with h'
        injection h'
    rw [hset,
      Finset.card_image_of_injective _ (fun _ _ h ↦ by injection h with h'; injection h'),
      hcard_sub_l j]
  refine ⟨V, inferInstance, inferInstance, G, instDec, ℓ, χ, .inl (), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u
    rcases u with ⟨⟩ | (i | j) <;> dsimp only [ℓ] <;> omega
  · refine le_antisymm ?_ ?_
    · refine G.maxDegree_le_of_forall_degree_le Δ fun u ↦ ?_
      rcases u with ⟨⟩ | (i | j)
      · rw [hdeg_v]
      · rw [hdeg_u i]; omega
      · rw [hdeg_w j]; omega
    · calc
        Δ = G.degree (.inl ()) := hdeg_v.symm
        _ ≤ G.maxDegree := G.degree_le_maxDegree (.inl ())
  · intro u hu
    rcases u with ⟨⟩ | (i | j)
    · simp [ℓ] at hu
    · have hall : downNeighbors G ℓ (.inr (.inl i)) = G.neighborFinset (.inr (.inl i)) := by
        ext a
        simp only [mem_downNeighbors_iff, SimpleGraph.mem_neighborFinset]
        constructor
        · exact And.left
        · intro hadj
          refine ⟨hadj, ?_⟩
          rcases a with ⟨⟩ | (i' | j')
          · dsimp only [ℓ]; omega
          · exact False.elim hadj
          · dsimp only [ℓ]; omega
      rw [hall, SimpleGraph.card_neighborFinset_eq_degree, hdeg_u i]
      dsimp only [ℓ, r]
      omega
    · simp [ℓ] at hu
  · intro u
    rcases u with ⟨⟩ | (i | j)
    · have hemp :
          ((G.neighborFinset (.inl ())).filter fun a ↦ ℓ a ≤ ℓ (.inl ())) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro a ha
        simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at ha
        rcases a with ⟨⟩ | (i' | j')
        · exact False.elim ha.1
        · dsimp only [ℓ] at ha; omega
        · exact False.elim ha.1
      rw [hemp, Finset.card_empty]
      exact Nat.zero_le _
    · calc
        ((G.neighborFinset (.inr (.inl i))).filter fun a ↦ ℓ a ≤ ℓ (.inr (.inl i))).card
            ≤ (G.neighborFinset (.inr (.inl i))).card := Finset.card_filter_le _ _
        _ = G.degree (.inr (.inl i)) := G.card_neighborFinset_eq_degree _
        _ = 1 + r := hdeg_u i
        _ ≤ β ^ (ℓ (.inr (.inl i))) := by dsimp only [ℓ]; omega
    · have hemp : ((G.neighborFinset (.inr (.inr j))).filter fun a ↦
          ℓ a ≤ ℓ (.inr (.inr j))) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro a ha
        simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at ha
        rcases a with ⟨⟩ | (i' | j')
        · exact False.elim ha.1
        · dsimp only [ℓ] at ha; omega
        · exact False.elim ha.1
      rw [hemp, Finset.card_empty]
      exact Nat.zero_le _
  · refine IsProperColoring.of_forall fun a b hab ↦ ?_
    rcases a with ⟨⟩ | (i | j) <;> rcases b with ⟨⟩ | (i' | j')
    · exact False.elim hab
    · exact (Fin.succ_ne_zero i').symm
    · exact False.elim hab
    · exact Fin.succ_ne_zero i
    · exact False.elim hab
    · exact Fin.succ_ne_zero i
    · exact False.elim hab
    · exact (Fin.succ_ne_zero i').symm
    · exact False.elim hab
  · have hsub_eq : subpalette G χ ℓ (.inl ()) = {0} := by
      ext c
      simp only [mem_subpalette_iff, mem_upColors_iff, Finset.mem_singleton]
      constructor
      · rintro ⟨hno_up, _⟩
        rcases Fin.eq_zero_or_eq_succ c with rfl | ⟨i, rfl⟩
        · rfl
        · exfalso
          apply hno_up
          refine ⟨.inr (.inl i), mem_upNeighbors_iff.mpr ⟨trivial, ?_⟩, rfl⟩
          dsimp only [ℓ]
          omega
      · rintro rfl
        refine ⟨?_, ?_⟩
        · rintro ⟨a, ha, hca⟩
          rw [mem_upNeighbors_iff] at ha
          rcases a with ⟨⟩ | (i' | j')
          · exact False.elim ha.1
          · exact Fin.succ_ne_zero i' hca
          · exact False.elim ha.1
        · have hemp : downColorPreimage G χ ℓ (.inl ()) 0 = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro a ha
            simp only [downColorPreimage, Finset.mem_filter, mem_downNeighbors_iff] at ha
            rcases a with ⟨⟩ | (i' | j')
            · exact False.elim ha.1.1
            · dsimp only [ℓ] at ha; omega
            · exact False.elim ha.1.1
          simp [hemp]
    rw [hsub_eq, Finset.card_singleton]

end SubpaletteLemma

end Papers.arxiv_2601_07566

end
