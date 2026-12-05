module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Aida Abiad and Nichola Castriota, "Spectral and Additive Combinatorial Methods for Cycles and
Absorbing Sets in Lifted-Product Quantum LDPC Codes", arXiv:2607.13666 (v1),
https://arxiv.org/abs/2607.13666. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2607_13666/README.md. -/

public import PaperLib.Combinatorics.SpectralGraph.OddCycleMoments
public import Papers.arxiv_2607_13666.GHP882Spectral
public import Papers.arxiv_2607_13666.Substructures

import Mathlib.Analysis.Complex.Norm

/-!
# Wang–Dolecek–Wesel Reduction and Spectral `(3, 3)`-Absorbing-Set Enumeration

This module formalizes §4.4 of
`main.tex` (`arXiv:2607.13666v1`), proved under standard Lean
axioms. It establishes the triangle classification in the variable-node graph `G^{VN}`, the
Wang–Dolecek–Wesel bijection between elementary `(3, 3)`-absorbing sets, three-check triangles of
`G^{VN}`, and simple `6`-cycles in girth-`≥ 6` column-weight-`3` Tanner graphs, the binomial trace
formula for `A_{VN}^k`, the triangle-count decomposition of `N_6(G)`, the closed-form Fourier
`6`-cycle and `(3, 3)`-absorbing-set formula for QC-GHP and generalized bicycle codes, and the
exact unconditional evaluation (`882` simple `6`-cycles and `882` elementary `(3, 3)`-absorbing
sets) for the `[[882, 24, d]]` QC-GHP code.

## Main declarations

- **Triangle classification & Wang–Dolecek–Wesel bijection (§4.4, Lemma 4.16)**:
  `IsSingleCheckTriangle`, `IsThreeCheckTriangle`, `isThreeCheckTriangle_iff_exists_three_checks`,
  `evenCheckDegCount_eq_zero_of_isSingleCheckTriangle`,
  `oddCheckDegCount_eq_three_of_isSingleCheckTriangle`,
  `not_isAbsorbingSet_of_isSingleCheckTriangle`,
  `isElementaryAbsorbingSet_three_three_iff_isThreeCheckTriangle`,
  `threeCheckTriangleEquivCyclesOfLengthSix`,
  `elementaryAbsorbingSetThreeThreeEquivCyclesOfLengthSix`,
  `card_elementaryAbsorbingSet_three_three_eq_cycleCount_six`.
- **Variable-node graph spectral moments (§4.4, Lemma 4.17)**:
  `adjMatrix_variableNodeGraph`, `adjMatrix_variableNodeGraph_tannerGraph`,
  `trace_adjMatrix_variableNodeGraph_pow`, `trace_transpose_mul_pow_eq_mul_transpose_pow`,
  `trace_cube_variableNodeGraph_tannerGraph`.
- **Triangle decomposition & `6`-cycle trace (§4.4, Lemma 4.18)**:
  `card_singleCheckTriangle_eq_sum_choose_three`, `card_cliqueFinset_three_variableNodeGraph`,
  `cycleCount_six_eq_trace_cube_variableNodeGraph`.
- **QC-GHP, GB & `[[882, 24, d]]` spectral absorbing-set counts (§4.4, Proposition 4.19)**:
  `qcGhp_cycleCount_six_spectral`, `qcGhp_card_elementaryAbsorbingSet_three_three`,
  `qcGhp_card_elementaryAbsorbingSet_three_three_spectral`, `qcGhp_cycleCount_six_biregular`,
  `gb_cycleCount_six_spectral`, `ghp882_spectral_trace_three`,
  `ghp882_trace_cube_variableNodeGraph`, `ghp882_sum_choose_three_degree_inr`,
  `ghp882_cycleCount_six`, `ghp882_card_elementaryAbsorbingSet_three_three`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2607.13666v1`):
- §4.4: `IsSingleCheckTriangle`,
  `IsThreeCheckTriangle`, `not_isAbsorbingSet_of_isSingleCheckTriangle`,
  `isElementaryAbsorbingSet_three_three_iff_isThreeCheckTriangle`,
  `threeCheckTriangleEquivCyclesOfLengthSix`,
  `elementaryAbsorbingSetThreeThreeEquivCyclesOfLengthSix`,
  `card_elementaryAbsorbingSet_three_three_eq_cycleCount_six`.
- §4.4: `adjMatrix_variableNodeGraph_tannerGraph`,
  `trace_adjMatrix_variableNodeGraph_pow`, `trace_transpose_mul_pow_eq_mul_transpose_pow`.
- §4.4: `card_singleCheckTriangle_eq_sum_choose_three`,
  `card_cliqueFinset_three_variableNodeGraph`, `cycleCount_six_eq_trace_cube_variableNodeGraph`.
- §4.4: `qcGhp_cycleCount_six_spectral`,
  `qcGhp_card_elementaryAbsorbingSet_three_three_spectral`, `qcGhp_cycleCount_six_biregular`,
  `gb_cycleCount_six_spectral`, `ghp882_spectral_trace_three`, `ghp882_cycleCount_six`,
  `ghp882_card_elementaryAbsorbingSet_three_three`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2607_13666

open Finset SimpleGraph
open scoped Matrix

/-! ### 1. Triangle Classification and the Wang–Dolecek–Wesel Bijection -/

section WangDolecekWesel

/-- A triangle `A ∈ (variableNodeGraph G).cliqueFinset 3` is a single-check triangle if a single
check node `c : W` is adjacent to all three vertices of `A`. -/
def IsSingleCheckTriangle {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    (G : SimpleGraph (V ⊕ W)) [DecidableRel G.Adj] (A : Finset V) : Prop :=
  A ∈ (variableNodeGraph G).cliqueFinset 3 ∧ ∃ c : W, ∀ v ∈ A, G.Adj (.inl v) (.inr c)

theorem isSingleCheckTriangle_def {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    (G : SimpleGraph (V ⊕ W)) [DecidableRel G.Adj] (A : Finset V) :
    IsSingleCheckTriangle G A =
      (A ∈ (variableNodeGraph G).cliqueFinset 3 ∧ ∃ c : W, ∀ v ∈ A, G.Adj (.inl v) (.inr c)) := by
  rfl

@[simp, grind =] theorem isSingleCheckTriangle_iff {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] (G : SimpleGraph (V ⊕ W)) [DecidableRel G.Adj] (A : Finset V) :
    IsSingleCheckTriangle G A ↔
      A ∈ (variableNodeGraph G).cliqueFinset 3 ∧ ∃ c : W, ∀ v ∈ A, G.Adj (.inl v) (.inr c) := by
  rfl

/-- Decidability of `IsSingleCheckTriangle G A`. -/
instance instDecidableIsSingleCheckTriangle {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    (G : SimpleGraph (V ⊕ W)) [DecidableRel G.Adj] (A : Finset V) :
    Decidable (IsSingleCheckTriangle G A) :=
  decidable_of_iff _ (isSingleCheckTriangle_iff G A).symm

/-- A triangle `A ∈ (variableNodeGraph G).cliqueFinset 3` is a three-check triangle if no single
check node is adjacent to all three vertices of `A`. -/
def IsThreeCheckTriangle {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    (G : SimpleGraph (V ⊕ W)) [DecidableRel G.Adj] (A : Finset V) : Prop :=
  A ∈ (variableNodeGraph G).cliqueFinset 3 ∧ ¬ ∃ c : W, ∀ v ∈ A, G.Adj (.inl v) (.inr c)

theorem isThreeCheckTriangle_def {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    (G : SimpleGraph (V ⊕ W)) [DecidableRel G.Adj] (A : Finset V) :
    IsThreeCheckTriangle G A =
      (A ∈ (variableNodeGraph G).cliqueFinset 3 ∧ ¬ ∃ c : W, ∀ v ∈ A, G.Adj (.inl v) (.inr c)) := by
  rfl

@[simp, grind =] theorem isThreeCheckTriangle_iff {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] (G : SimpleGraph (V ⊕ W)) [DecidableRel G.Adj] (A : Finset V) :
    IsThreeCheckTriangle G A ↔
      A ∈ (variableNodeGraph G).cliqueFinset 3 ∧ ¬ ∃ c : W, ∀ v ∈ A, G.Adj (.inl v) (.inr c) := by
  rfl

/-- Decidability of `IsThreeCheckTriangle G A`. -/
instance instDecidableIsThreeCheckTriangle {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    (G : SimpleGraph (V ⊕ W)) [DecidableRel G.Adj] (A : Finset V) :
    Decidable (IsThreeCheckTriangle G A) :=
  decidable_of_iff _ (isThreeCheckTriangle_iff G A).symm

private lemma checkInducedDeg_le_two_of_not_all {V W : Type*} {G : SimpleGraph (V ⊕ W)}
    [DecidableRel G.Adj] {A : Finset V} (hcard : A.card = 3)
    (hno : ¬ ∃ c : W, ∀ x ∈ A, G.Adj (.inl x) (.inr c)) (c : W) :
    checkInducedDeg G A c ≤ 2 := by
  have hle3 : checkInducedDeg G A c ≤ 3 := hcard ▸ checkInducedDeg_le_card G A c
  by_contra hgt
  have heq3 : (A.filter fun x ↦ G.Adj (.inl x) (.inr c)).card = A.card := by
    rw [← checkInducedDeg_def, hcard]; omega
  have hsub : A.filter (fun x ↦ G.Adj (.inl x) (.inr c)) = A :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) heq3.ge
  refine hno ⟨c, fun x hx ↦ ?_⟩
  rw [← hsub] at hx
  exact (Finset.mem_filter.mp hx).2

private lemma checkInducedDeg_eq_two_of_le_two {V W : Type*}
    {G : SimpleGraph (V ⊕ W)} [DecidableRel G.Adj] {A : Finset V} {c : W}
    (hle : checkInducedDeg G A c ≤ 2) {x y : V} (hx : x ∈ A) (hy : y ∈ A) (hxy : x ≠ y)
    (hxc : G.Adj (.inl x) (.inr c)) (hyc : G.Adj (.inl y) (.inr c)) :
    checkInducedDeg G A c = 2 := by
  classical
  have hsub : ({x, y} : Finset V) ⊆ A.filter fun t ↦ G.Adj (.inl t) (.inr c) := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨by assumption, by assumption⟩
  have hge : 2 ≤ checkInducedDeg G A c := by
    rw [checkInducedDeg_def, ← Finset.card_pair hxy]
    exact Finset.card_le_card hsub
  omega

/-- Under `(6 : ℕ∞) ≤ G.egirth`, `A` is a three-check triangle iff `A = {u, v, w}` for three
pairwise distinct variables whose three pairs are witnessed by three pairwise distinct checks. -/
theorem isThreeCheckTriangle_iff_exists_three_checks {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] {G : SimpleGraph (V ⊕ W)} [DecidableRel G.Adj] (hg : (6 : ℕ∞) ≤ G.egirth)
    (A : Finset V) :
    IsThreeCheckTriangle G A ↔
      ∃ u v w : V, ∃ c₁₂ c₂₃ c₁₃ : W,
        u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ A = {u, v, w} ∧
        c₁₂ ≠ c₂₃ ∧ c₁₂ ≠ c₁₃ ∧ c₂₃ ≠ c₁₃ ∧
        G.Adj (.inl u) (.inr c₁₂) ∧ G.Adj (.inl v) (.inr c₁₂) ∧
        G.Adj (.inl v) (.inr c₂₃) ∧ G.Adj (.inl w) (.inr c₂₃) ∧
        G.Adj (.inl u) (.inr c₁₃) ∧ G.Adj (.inl w) (.inr c₁₃) := by
  rw [isThreeCheckTriangle_iff, SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff]
  constructor
  · rintro ⟨⟨hclq, hcard⟩, hno⟩
    obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.mp hcard
    obtain ⟨c₁₂, hu₁₂, hv₁₂⟩ := (variableNodeGraph_adj G u v).mp (hclq (by simp) (by simp) huv) |>.2
    obtain ⟨c₂₃, hv₂₃, hw₂₃⟩ := (variableNodeGraph_adj G v w).mp (hclq (by simp) (by simp) hvw) |>.2
    obtain ⟨c₁₃, hu₁₃, hw₁₃⟩ := (variableNodeGraph_adj G u w).mp (hclq (by simp) (by simp) huw) |>.2
    refine ⟨u, v, w, c₁₂, c₂₃, c₁₃, huv, huw, hvw, rfl, ?_, ?_, ?_,
      hu₁₂, hv₁₂, hv₂₃, hw₂₃, hu₁₃, hw₁₃⟩
    · rintro rfl; exact hno ⟨c₁₂, by simp [hu₁₂, hv₁₂, hw₂₃]⟩
    · rintro rfl; exact hno ⟨c₁₂, by simp [hu₁₂, hv₁₂, hw₁₃]⟩
    · rintro rfl; exact hno ⟨c₂₃, by simp [hu₁₃, hv₂₃, hw₂₃]⟩
  · rintro ⟨u, v, w, c₁₂, c₂₃, c₁₃, huv, huw, hvw, rfl, hc12_23, _, _,
      hu₁₂, hv₁₂, hv₂₃, hw₂₃, hu₁₃, hw₁₃⟩
    refine ⟨⟨fun x hx y hy hxy ↦ ?_, Finset.card_eq_three.mpr ⟨u, v, w, huv, huw, hvw, rfl⟩⟩, ?_⟩
    · simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rw [variableNodeGraph_adj]
      refine ⟨hxy, ?_⟩
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact False.elim (hxy rfl)
      · exact ⟨c₁₂, hu₁₂, hv₁₂⟩
      · exact ⟨c₁₃, hu₁₃, hw₁₃⟩
      · exact ⟨c₁₂, hv₁₂, hu₁₂⟩
      · exact False.elim (hxy rfl)
      · exact ⟨c₂₃, hv₂₃, hw₂₃⟩
      · exact ⟨c₁₃, hw₁₃, hu₁₃⟩
      · exact ⟨c₂₃, hw₂₃, hv₂₃⟩
      · exact False.elim (hxy rfl)
    · rintro ⟨c, hc⟩
      have h1 := eq_of_adj_of_six_le_egirth hg huv (hc u (by simp)) (hc v (by simp)) hu₁₂ hv₁₂
      have h2 := eq_of_adj_of_six_le_egirth hg hvw (hc v (by simp)) (hc w (by simp)) hv₂₃ hw₂₃
      exact hc12_23 (h1.symm.trans h2)

/-- For a single-check triangle `A` under `(6 : ℕ∞) ≤ G.egirth`, every `v ∈ A` has zero
even-degree check neighbors. -/
theorem evenCheckDegCount_eq_zero_of_isSingleCheckTriangle {V W : Type*} [Fintype V]
    [DecidableEq V] [Fintype W] {G : SimpleGraph (V ⊕ W)} [DecidableRel G.Adj]
    (hg : (6 : ℕ∞) ≤ G.egirth) {A : Finset V} (hT : IsSingleCheckTriangle G A) {v : V}
    (hv : v ∈ A) : evenCheckDegCount G A v = 0 := by
  classical
  obtain ⟨hclq, c₀, hc₀⟩ := (isSingleCheckTriangle_iff G A).mp hT
  have hcard : A.card = 3 := (SimpleGraph.mem_cliqueFinset_iff.mp hclq).card_eq
  rw [evenCheckDegCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro c _ ⟨hvc, heven⟩
  by_cases hcc : c = c₀
  · subst hcc
    rw [checkInducedDeg_def, Finset.filter_true_of_mem hc₀, hcard] at heven
    exact (by decide : ¬ Even 3) heven
  · have hfilt : (A.filter fun x ↦ G.Adj (.inl x) (.inr c)) = {v} := by
      ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨hxA, hxc⟩ ↦ by
        by_contra hxv
        exact hcc (eq_of_adj_of_six_le_egirth hg hxv hxc hvc (hc₀ x hxA) (hc₀ v hv)),
        fun h ↦ h ▸ ⟨hv, hvc⟩⟩
    rw [checkInducedDeg_def, hfilt, Finset.card_singleton] at heven
    exact (by decide : ¬ Even 1) heven

/-- In a bipartite graph with constant variable degree `3` and `(6 : ℕ∞) ≤ G.egirth`, every
variable of a single-check triangle has `3` odd-degree check neighbors. -/
theorem oddCheckDegCount_eq_three_of_isSingleCheckTriangle {V W : Type*} [Fintype V]
    [DecidableEq V] [Fintype W] {G : SimpleGraph (V ⊕ W)} [DecidableRel G.Adj]
    (hB : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (hdeg : ∀ u : V, G.degree (.inl u) = 3) (hg : (6 : ℕ∞) ≤ G.egirth) {A : Finset V}
    (hT : IsSingleCheckTriangle G A) {v : V} (hv : v ∈ A) :
    oddCheckDegCount G A v = 3 := by
  have hsum := evenCheckDegCount_add_oddCheckDegCount_eq_degree G hB A v
  rw [evenCheckDegCount_eq_zero_of_isSingleCheckTriangle hg hT hv, hdeg v, zero_add] at hsum
  exact hsum

/-- Under `(6 : ℕ∞) ≤ G.egirth`, no single-check triangle is an `(a, b)`-absorbing set. -/
theorem not_isAbsorbingSet_of_isSingleCheckTriangle {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] {G : SimpleGraph (V ⊕ W)} [DecidableRel G.Adj] (hg : (6 : ℕ∞) ≤ G.egirth)
    {A : Finset V} (hT : IsSingleCheckTriangle G A) (a b : ℕ) : ¬ IsAbsorbingSet G a b A := by
  intro habs
  have hcard : A.card = 3 := (SimpleGraph.mem_cliqueFinset_iff.mp hT.1).card_eq
  obtain ⟨v, hv⟩ : A.Nonempty := Finset.card_pos.mp (by omega)
  have hlt := (isAbsorbingSet_iff G a b A).mp habs |>.2 v hv
  rw [evenCheckDegCount_eq_zero_of_isSingleCheckTriangle hg hT hv] at hlt
  exact Nat.not_lt_zero _ hlt

private lemma sum_oddChecks_checkInducedDeg {V W : Type*} [Fintype W]
    (G : SimpleGraph (V ⊕ W)) [DecidableRel G.Adj] (A : Finset V) :
    ∑ c ∈ oddChecks G A, checkInducedDeg G A c = ∑ v ∈ A, oddCheckDegCount G A v := by
  rw [oddChecks_def, Finset.sum_filter]
  have hite : ∀ c : W,
      (if Odd (checkInducedDeg G A c) then checkInducedDeg G A c else 0) =
        ∑ v ∈ A, if G.Adj (.inl v) (.inr c) ∧ Odd (checkInducedDeg G A c) then 1 else 0 :=
    fun c ↦ by
      by_cases h : Odd (checkInducedDeg G A c)
      · simp only [h, ↓reduceIte, and_true]
        rw [checkInducedDeg_def, Finset.card_filter]
      · simp only [h, ↓reduceIte, and_false, Finset.sum_const_zero]
  simp_rw [hite, oddCheckDegCount_def, Finset.card_filter]
  exact Finset.sum_comm

/-- Wang–Dolecek–Wesel triangle equivalence: in a bipartite graph `G` with constant variable
degree `3` and `(6 : ℕ∞) ≤ G.egirth`, `A` is an elementary `(3, 3)`-absorbing set iff `A` is a
three-check triangle in `variableNodeGraph G`. -/
theorem isElementaryAbsorbingSet_three_three_iff_isThreeCheckTriangle
    {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    {G : SimpleGraph (V ⊕ W)} [DecidableRel G.Adj]
    (hB : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (hdeg : ∀ v : V, G.degree (.inl v) = 3) (hg : (6 : ℕ∞) ≤ G.egirth) (A : Finset V) :
    IsElementaryAbsorbingSet G 3 3 A ↔ IsThreeCheckTriangle G A := by
  classical
  constructor
  · intro hEA
    obtain ⟨habs, hETS⟩ := (isElementaryAbsorbingSet_iff G 3 3 A).mp hEA
    obtain ⟨htrap, hmaj⟩ := (isAbsorbingSet_iff G 3 3 A).mp habs
    obtain ⟨hcard, _⟩ := (isTrappingSet_iff G 3 3 A).mp htrap
    have hle2 := (isElementaryTrappingSet_iff_le_two G A).mp hETS
    refine (isThreeCheckTriangle_iff G A).mpr ⟨?_, ?_⟩
    · rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff]
      refine ⟨fun x hx y hy hxy ↦ ?_, hcard⟩
      rw [Finset.mem_coe] at hx hy
      have hsum := evenCheckDegCount_add_oddCheckDegCount_eq_degree G hB A x
      have hlt := hmaj x hx
      rw [hdeg x] at hsum
      have hev2 : 2 ≤ evenCheckDegCount G A x := by omega
      rw [evenCheckDegCount_def] at hev2
      obtain ⟨c₁, hc₁, c₂, hc₂, hc12⟩ := Finset.one_lt_card.mp
        (by omega : 1 < (Finset.univ.filter fun c : W ↦
          G.Adj (.inl x) (.inr c) ∧ Even (checkInducedDeg G A c)).card)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
      have hother : ∀ c : W, G.Adj (.inl x) (.inr c) → Even (checkInducedDeg G A c) →
          ∃ t ∈ A, t ≠ x ∧ G.Adj (.inl t) (.inr c) := fun c hxc hev ↦ by
        have hpos : 0 < checkInducedDeg G A c :=
          (checkInducedDeg_pos_iff G A c).mpr ⟨x, hx, hxc⟩
        have heq2 : checkInducedDeg G A c = 2 := by
          rcases (isElementaryTrappingSet_iff G A).mp hETS c hpos with h1 | h2
          · rw [h1] at hev; exact False.elim ((by decide : ¬ Even 1) hev)
          · exact h2
        rw [checkInducedDeg_def] at heq2
        obtain ⟨u₁, hu₁, u₂, hu₂, hu12⟩ := Finset.one_lt_card.mp
          (by omega : 1 < (A.filter fun v ↦ G.Adj (.inl v) (.inr c)).card)
        simp only [Finset.mem_filter] at hu₁ hu₂
        by_cases hux : u₁ = x
        · exact ⟨u₂, hu₂.1, fun h ↦ hu12 (hux.trans h.symm), hu₂.2⟩
        · exact ⟨u₁, hu₁.1, hux, hu₁.2⟩
      obtain ⟨t₁, ht₁A, ht₁x, ht₁c⟩ := hother c₁ hc₁.1 hc₁.2
      obtain ⟨t₂, ht₂A, ht₂x, ht₂c⟩ := hother c₂ hc₂.1 hc₂.2
      rw [variableNodeGraph_adj]
      refine ⟨hxy, ?_⟩
      by_cases ht₁y : t₁ = y
      · subst ht₁y; exact ⟨c₁, hc₁.1, ht₁c⟩
      · by_cases ht₂y : t₂ = y
        · subst ht₂y; exact ⟨c₂, hc₂.1, ht₂c⟩
        · have hcard_rem : ((A.erase x).erase y).card = 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, hy⟩),
              Finset.card_erase_of_mem hx, hcard]
          obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard_rem
          have ht₁z : t₁ = z := Finset.mem_singleton.mp
            (hz ▸ Finset.mem_erase.mpr ⟨ht₁y, Finset.mem_erase.mpr ⟨ht₁x, ht₁A⟩⟩)
          have ht₂z : t₂ = z := Finset.mem_singleton.mp
            (hz ▸ Finset.mem_erase.mpr ⟨ht₂y, Finset.mem_erase.mpr ⟨ht₂x, ht₂A⟩⟩)
          subst ht₁z; rw [ht₂z] at ht₂c
          exact False.elim (hc12 (eq_of_adj_of_six_le_egirth hg ht₁x.symm hc₁.1 ht₁c hc₂.1 ht₂c))
    · rintro ⟨c, hc⟩
      have hdeg3 : checkInducedDeg G A c = 3 := by
        rw [checkInducedDeg_def, Finset.filter_true_of_mem hc, hcard]
      have hle := hle2 c; omega
  · intro hT
    obtain ⟨u, v, w, c₁₂, c₂₃, c₁₃, huv, huw, hvw, hAeq, hc12_23, hc12_13, hc23_13,
      hu₁₂, hv₁₂, hv₂₃, hw₂₃, hu₁₃, hw₁₃⟩ :=
      (isThreeCheckTriangle_iff_exists_three_checks hg A).mp hT
    have hcard : A.card = 3 := hAeq ▸ Finset.card_eq_three.mpr ⟨u, v, w, huv, huw, hvw, rfl⟩
    have hETS : IsElementaryTrappingSet G A :=
      (isElementaryTrappingSet_iff_le_two G A).mpr (checkInducedDeg_le_two_of_not_all hcard hT.2)
    have hle2 := (isElementaryTrappingSet_iff_le_two G A).mp hETS
    have hdeg2 : ∀ {x y z : V} {cxy cxz : W},
        x ≠ y → x ≠ z → A = {x, y, z} → cxy ≠ cxz →
        G.Adj (.inl x) (.inr cxy) → G.Adj (.inl y) (.inr cxy) →
        G.Adj (.inl x) (.inr cxz) → G.Adj (.inl z) (.inr cxz) →
        evenCheckDegCount G A x = 2 ∧ oddCheckDegCount G A x = 1 := by
      intro x y z cxy cxz hxy hxz hA hc_ne hx_xy hy_xy hx_xz hz_xz
      have hcxy := checkInducedDeg_eq_two_of_le_two (hle2 cxy) (by simp [hA]) (by simp [hA])
        hxy hx_xy hy_xy
      have hcxz := checkInducedDeg_eq_two_of_le_two (hle2 cxz) (by simp [hA]) (by simp [hA])
        hxz hx_xz hz_xz
      have hfilt : (Finset.univ.filter fun c : W ↦
          G.Adj (.inl x) (.inr c) ∧ Even (checkInducedDeg G A c)) = {cxy, cxz} := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        refine ⟨fun ⟨hxc, hevc⟩ ↦ ?_, ?_⟩
        · have hpos := (checkInducedDeg_pos_iff G A c).mpr ⟨x, by simp [hA], hxc⟩
          have hc2 : checkInducedDeg G A c = 2 := by
            rcases (isElementaryTrappingSet_iff G A).mp hETS c hpos with h1 | h2
            · rw [h1] at hevc; exact False.elim ((by decide : ¬ Even 1) hevc)
            · exact h2
          rw [checkInducedDeg_def] at hc2
          obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp
            (by omega : 1 < (A.filter fun t ↦ G.Adj (.inl t) (.inr c)).card)
          simp only [Finset.mem_filter] at ha hb
          obtain ⟨t, htA, htx, htc⟩ : ∃ t ∈ A, t ≠ x ∧ G.Adj (.inl t) (.inr c) := by
            by_cases hax : a = x
            · exact ⟨b, hb.1, fun h ↦ hab (hax.trans h.symm), hb.2⟩
            · exact ⟨a, ha.1, hax, ha.2⟩
          simp only [hA, Finset.mem_insert, Finset.mem_singleton] at htA
          rcases htA with rfl | rfl | rfl
          · exact False.elim (htx rfl)
          · exact Or.inl (eq_of_adj_of_six_le_egirth hg hxy hxc htc hx_xy hy_xy)
          · exact Or.inr (eq_of_adj_of_six_le_egirth hg hxz hxc htc hx_xz hz_xz)
        · rintro (rfl | rfl)
          · exact ⟨hx_xy, by rw [hcxy]; decide⟩
          · exact ⟨hx_xz, by rw [hcxz]; decide⟩
      have hev : evenCheckDegCount G A x = 2 := by
        rw [evenCheckDegCount_def, hfilt, Finset.card_pair hc_ne]
      have hsum := evenCheckDegCount_add_oddCheckDegCount_eq_degree G hB A x
      rw [hev, hdeg x] at hsum
      exact ⟨hev, by omega⟩
    have hu_cnt := hdeg2 huv huw hAeq hc12_13 hu₁₂ hv₁₂ hu₁₃ hw₁₃
    have hv_cnt := hdeg2 hvw huv.symm (by ext t; simp [hAeq, or_comm, or_left_comm])
      hc12_23.symm hv₂₃ hw₂₃ hv₁₂ hu₁₂
    have hw_cnt := hdeg2 huw.symm hvw.symm (by ext t; simp [hAeq, or_comm, or_left_comm])
      hc23_13.symm hw₁₃ hu₁₃ hw₂₃ hv₂₃
    have hall_cnt : ∀ x ∈ A, evenCheckDegCount G A x = 2 ∧ oddCheckDegCount G A x = 1 := by
      intro x hx; simp only [hAeq, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hodd_card : (oddChecks G A).card = 3 := by
      have h1 : ∀ c ∈ oddChecks G A, checkInducedDeg G A c = 1 := fun c hc ↦ by
        rw [mem_oddChecks] at hc
        rcases (isElementaryTrappingSet_iff G A).mp hETS c hc.pos with h1 | h2
        · exact h1
        · rw [h2] at hc; exact False.elim ((by decide : ¬ Odd 2) hc)
      have hsum := sum_oddChecks_checkInducedDeg G A
      rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one,
        Finset.sum_congr rfl (fun x hx ↦ (hall_cnt x hx).2), Finset.sum_const,
        smul_eq_mul, mul_one, hcard] at hsum
      exact hsum
    rw [isElementaryAbsorbingSet_iff, isAbsorbingSet_iff, isTrappingSet_iff]
    exact ⟨⟨⟨hcard, hodd_card⟩, fun x hx ↦ by
      rw [(hall_cnt x hx).1, (hall_cnt x hx).2]; decide⟩, hETS⟩

/-! #### Explicit Bijection Between Three-Check Triangles and Simple `6`-Cycles -/

private noncomputable def triangleCycleEdges {V W : Type*} [Fintype W]
    (G : SimpleGraph (V ⊕ W)) [DecidableRel G.Adj] (A : Finset V) : Finset (Sym2 (V ⊕ W)) := by
  classical
  exact ((A ×ˢ (Finset.univ.filter fun c : W ↦ checkInducedDeg G A c = 2)).filter
    fun vc ↦ G.Adj (.inl vc.1) (.inr vc.2)).image fun vc ↦ s(.inl vc.1, .inr vc.2)

private noncomputable def cycleVarSet {V W : Type*} [Fintype V]
    {G : SimpleGraph (V ⊕ W)} (γ : SimpleCycle G) : Finset V := by
  classical
  exact Finset.univ.filter fun v : V ↦ ∃ e ∈ γ.edges, (.inl v : V ⊕ W) ∈ e

private lemma adj_inl_eq_inr {V W : Type*} {G : SimpleGraph (V ⊕ W)}
    (hB : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr)) {v : V} {y : V ⊕ W}
    (h : G.Adj (.inl v) y) : ∃ c : W, y = .inr c := by
  rcases y with v' | c
  · obtain ⟨_, hc⟩ := hB.mem_of_mem_adj ⟨v, rfl⟩ h; cases hc
  · exact ⟨c, rfl⟩

private lemma adj_inr_eq_inl {V W : Type*} {G : SimpleGraph (V ⊕ W)}
    (hB : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr)) {c : W} {y : V ⊕ W}
    (h : G.Adj (.inr c) y) : ∃ v : V, y = .inl v := by
  rcases y with v | c'
  · exact ⟨v, rfl⟩
  · obtain ⟨_, hv⟩ := hB.mem_of_mem_adj' ⟨c', rfl⟩ h; cases hv

private lemma six_cycle_walk_of_three_checks {V W : Type*} {G : SimpleGraph (V ⊕ W)}
    {u v w : V} {c₁₂ c₂₃ c₁₃ : W}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hc12_23 : c₁₂ ≠ c₂₃) (hc12_13 : c₁₂ ≠ c₁₃) (hc23_13 : c₂₃ ≠ c₁₃)
    (hu₁₂ : G.Adj (.inl u) (.inr c₁₂)) (hv₁₂ : G.Adj (.inl v) (.inr c₁₂))
    (hv₂₃ : G.Adj (.inl v) (.inr c₂₃)) (hw₂₃ : G.Adj (.inl w) (.inr c₂₃))
    (hu₁₃ : G.Adj (.inl u) (.inr c₁₃)) (hw₁₃ : G.Adj (.inl w) (.inr c₁₃)) :
    (Walk.cons hu₁₂ (Walk.cons hv₁₂.symm (Walk.cons hv₂₃
      (Walk.cons hw₂₃.symm (Walk.cons hw₁₃ (Walk.cons hu₁₃.symm .nil)))))).IsCycle := by
  rw [Walk.cons_isCycle_iff]
  refine ⟨Walk.IsPath.mk' ?_, ?_⟩
  · simp [huv.symm, huw.symm, hvw, hc12_23, hc12_13, hc23_13]
  · simp [Walk.edges_cons, huv, huw, hc12_23, hc12_13]

private lemma triangleCycleEdges_eq_of_three_checks {V W : Type*} [DecidableEq V] [Fintype W]
    {G : SimpleGraph (V ⊕ W)} [DecidableRel G.Adj] (hg : (6 : ℕ∞) ≤ G.egirth)
    {u v w : V} {c₁₂ c₂₃ c₁₃ : W}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hc12_23 : c₁₂ ≠ c₂₃) (_hc12_13 : c₁₂ ≠ c₁₃) (_hc23_13 : c₂₃ ≠ c₁₃)
    (hu₁₂ : G.Adj (.inl u) (.inr c₁₂)) (hv₁₂ : G.Adj (.inl v) (.inr c₁₂))
    (hv₂₃ : G.Adj (.inl v) (.inr c₂₃)) (hw₂₃ : G.Adj (.inl w) (.inr c₂₃))
    (hu₁₃ : G.Adj (.inl u) (.inr c₁₃)) (hw₁₃ : G.Adj (.inl w) (.inr c₁₃)) :
    ∀ e : Sym2 (V ⊕ W), e ∈ triangleCycleEdges G ({u, v, w} : Finset V) ↔
      e ∈ (Walk.cons hu₁₂ (Walk.cons hv₁₂.symm (Walk.cons hv₂₃
        (Walk.cons hw₂₃.symm (Walk.cons hw₁₃ (Walk.cons hu₁₃.symm .nil)))))).edges := by
  classical
  have hno_all : ¬ ∃ c : W, ∀ x ∈ ({u, v, w} : Finset V), G.Adj (.inl x) (.inr c) := by
    rintro ⟨c, hc⟩
    have h1 := eq_of_adj_of_six_le_egirth hg huv (hc u (by simp)) (hc v (by simp)) hu₁₂ hv₁₂
    have h2 := eq_of_adj_of_six_le_egirth hg hvw (hc v (by simp)) (hc w (by simp)) hv₂₃ hw₂₃
    exact hc12_23 (h1.symm.trans h2)
  have hle2 := checkInducedDeg_le_two_of_not_all
    (Finset.card_eq_three.mpr ⟨u, v, w, huv, huw, hvw, rfl⟩) hno_all
  have hc₁₂_deg := checkInducedDeg_eq_two_of_le_two (hle2 c₁₂) (by simp) (by simp) huv hu₁₂ hv₁₂
  have hc₂₃_deg := checkInducedDeg_eq_two_of_le_two (hle2 c₂₃) (by simp) (by simp) hvw hv₂₃ hw₂₃
  have hc₁₃_deg := checkInducedDeg_eq_two_of_le_two (hle2 c₁₃) (by simp) (by simp) huw hu₁₃ hw₁₃
  have hnot_w_12 : ¬ G.Adj (.inl w) (.inr c₁₂) :=
    fun hw ↦ hno_all ⟨c₁₂, by simp [hu₁₂, hv₁₂, hw]⟩
  have hnot_u_23 : ¬ G.Adj (.inl u) (.inr c₂₃) :=
    fun hu ↦ hno_all ⟨c₂₃, by simp [hu, hv₂₃, hw₂₃]⟩
  have hnot_v_13 : ¬ G.Adj (.inl v) (.inr c₁₃) :=
    fun hv ↦ hno_all ⟨c₁₃, by simp [hu₁₃, hv, hw₁₃]⟩
  have hdeg2_iff : ∀ c : W, checkInducedDeg G ({u, v, w} : Finset V) c = 2 ↔
      c = c₁₂ ∨ c = c₂₃ ∨ c = c₁₃ := fun c ↦ by
    refine ⟨fun hc2 ↦ ?_, fun h ↦ by rcases h with rfl | rfl | rfl <;> assumption⟩
    rw [checkInducedDeg_def] at hc2
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp
      (by omega : 1 < (({u, v, w} : Finset V).filter fun x ↦ G.Adj (.inl x) (.inr c)).card)
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha.1 with rfl | rfl | rfl <;> rcases hb.1 with rfl | rfl | rfl
    · exact False.elim (hab rfl)
    · exact Or.inl (eq_of_adj_of_six_le_egirth hg huv ha.2 hb.2 hu₁₂ hv₁₂)
    · exact Or.inr (Or.inr (eq_of_adj_of_six_le_egirth hg huw ha.2 hb.2 hu₁₃ hw₁₃))
    · exact Or.inl (eq_of_adj_of_six_le_egirth hg huv hb.2 ha.2 hu₁₂ hv₁₂)
    · exact False.elim (hab rfl)
    · exact Or.inr (Or.inl (eq_of_adj_of_six_le_egirth hg hvw ha.2 hb.2 hv₂₃ hw₂₃))
    · exact Or.inr (Or.inr (eq_of_adj_of_six_le_egirth hg huw hb.2 ha.2 hu₁₃ hw₁₃))
    · exact Or.inr (Or.inl (eq_of_adj_of_six_le_egirth hg hvw hb.2 ha.2 hv₂₃ hw₂₃))
    · exact False.elim (hab rfl)
  intro e
  simp only [triangleCycleEdges, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Finset.mem_univ, true_and, Prod.exists, Walk.edges_cons, Walk.edges_nil,
    List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨x, c, ⟨⟨hxA, hc2⟩, hxc⟩, rfl⟩
    have hc := (hdeg2_iff c).mp hc2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxA
    rcases hc with rfl | rfl | rfl <;> rcases hxA with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl Sym2.eq_swap)
    · exact False.elim (hnot_w_12 hxc)
    · exact False.elim (hnot_u_23 hxc)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr Sym2.eq_swap))))
    · exact False.elim (hnot_v_13 hxc)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨u, c₁₂, ⟨⟨by simp, hc₁₂_deg⟩, hu₁₂⟩, rfl⟩
    · exact ⟨v, c₁₂, ⟨⟨by simp, hc₁₂_deg⟩, hv₁₂⟩, Sym2.eq_swap⟩
    · exact ⟨v, c₂₃, ⟨⟨by simp, hc₂₃_deg⟩, hv₂₃⟩, rfl⟩
    · exact ⟨w, c₂₃, ⟨⟨by simp, hc₂₃_deg⟩, hw₂₃⟩, Sym2.eq_swap⟩
    · exact ⟨w, c₁₃, ⟨⟨by simp, hc₁₃_deg⟩, hw₁₃⟩, rfl⟩
    · exact ⟨u, c₁₃, ⟨⟨by simp, hc₁₃_deg⟩, hu₁₃⟩, Sym2.eq_swap⟩

private lemma unpack_six_cycle_bipartite {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph (V ⊕ W)} (hB : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    {γ : SimpleCycle G} (hγ : γ ∈ G.cyclesOfLength 6) :
    ∃ u v w : V, ∃ c₁₂ c₂₃ c₁₃ : W,
      ∃ (hu₁₂ : G.Adj (.inl u) (.inr c₁₂)) (hv₁₂ : G.Adj (.inl v) (.inr c₁₂))
        (hv₂₃ : G.Adj (.inl v) (.inr c₂₃)) (hw₂₃ : G.Adj (.inl w) (.inr c₂₃))
        (hu₁₃ : G.Adj (.inl u) (.inr c₁₃)) (hw₁₃ : G.Adj (.inl w) (.inr c₁₃)),
      u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ c₁₂ ≠ c₂₃ ∧ c₁₂ ≠ c₁₃ ∧ c₂₃ ≠ c₁₃ ∧
      ∃ hc : (Walk.cons hu₁₂ (Walk.cons hv₁₂.symm (Walk.cons hv₂₃
        (Walk.cons hw₂₃.symm (Walk.cons hw₁₃ (Walk.cons hu₁₃.symm .nil)))))).IsCycle,
      SimpleCycle.ofWalk _ hc = γ := by
  classical
  have hlenγ : γ.length = 6 := (SimpleGraph.mem_cyclesOfLength G 6 γ).mp hγ
  obtain ⟨u₀, w₀, hw₀, rfl⟩ := γ.exists_ofWalk_eq
  rw [SimpleCycle.length_ofWalk] at hlenγ
  obtain ⟨u, w₁, hw₁, hlen₁, hof₁⟩ :
      ∃ (u : V) (w₁ : G.Walk (.inl u) (.inl u)) (hw₁ : w₁.IsCycle),
        w₁.length = 6 ∧ SimpleCycle.ofWalk w₁ hw₁ = SimpleCycle.ofWalk w₀ hw₀ := by
    rcases u₀ with u | c₀
    · exact ⟨u, w₀, hw₀, hlenγ, rfl⟩
    · rcases w₀ with _ | ⟨hadj, p⟩
      · simp at hlenγ
      · obtain ⟨u, rfl⟩ := adj_inr_eq_inl hB hadj
        have hmem : (.inl u : V ⊕ W) ∈ (Walk.cons hadj p).support := by simp
        have hrot := SimpleCycle.ofWalk_rotate (Walk.cons hadj p) hw₀ hmem
        refine ⟨u, (Walk.cons hadj p).rotate (.inl u) hmem, hw₀.rotate hmem, ?_, hrot⟩
        have hlen_eq := congrArg SimpleCycle.length hrot
        rw [SimpleCycle.length_ofWalk, SimpleCycle.length_ofWalk] at hlen_eq
        exact hlen_eq.trans hlenγ
  rcases w₁ with _ | ⟨h₁, _ | ⟨h₂, _ | ⟨h₃, _ | ⟨h₄, _ | ⟨h₅, _ | ⟨h₆, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩
  · simp at hlen₁
  · simp at hlen₁
  · simp at hlen₁
  · simp at hlen₁
  · simp at hlen₁
  · simp at hlen₁
  · obtain ⟨c₁₂, rfl⟩ := adj_inl_eq_inr hB h₁
    obtain ⟨v, rfl⟩ := adj_inr_eq_inl hB h₂
    obtain ⟨c₂₃, rfl⟩ := adj_inl_eq_inr hB h₃
    obtain ⟨w, rfl⟩ := adj_inr_eq_inl hB h₄
    obtain ⟨c₁₃, rfl⟩ := adj_inl_eq_inr hB h₅
    have hnodup := hw₁.support_nodup
    simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
      List.mem_cons, List.not_mem_nil, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
      false_or, or_false, not_or] at hnodup
    rcases hnodup with ⟨⟨hc12_23, hc12_13⟩, ⟨hvw, hvu⟩, hc23_13, hwu, _, _⟩
    refine ⟨u, v, w, c₁₂, c₂₃, c₁₃, h₁, h₂.symm, h₃, h₄.symm, h₆.symm, h₅,
      Ne.symm hvu, Ne.symm hwu, hvw, hc12_23, hc12_13, hc23_13, hw₁, hof₁⟩
  · simp at hlen₁

private lemma cycleVarSet_ofWalk_six {V W : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph (V ⊕ W)} {u v w : V} {c₁₂ c₂₃ c₁₃ : W}
    (hu₁₂ : G.Adj (.inl u) (.inr c₁₂)) (hv₁₂ : G.Adj (.inl v) (.inr c₁₂))
    (hv₂₃ : G.Adj (.inl v) (.inr c₂₃)) (hw₂₃ : G.Adj (.inl w) (.inr c₂₃))
    (hu₁₃ : G.Adj (.inl u) (.inr c₁₃)) (hw₁₃ : G.Adj (.inl w) (.inr c₁₃))
    (hc : (Walk.cons hu₁₂ (Walk.cons hv₁₂.symm (Walk.cons hv₂₃
      (Walk.cons hw₂₃.symm (Walk.cons hw₁₃ (Walk.cons hu₁₃.symm .nil)))))).IsCycle) :
    cycleVarSet (SimpleCycle.ofWalk _ hc) = ({u, v, w} : Finset V) := by
  ext x
  simp only [cycleVarSet, Finset.mem_filter, Finset.mem_univ, true_and,
    SimpleCycle.mem_edges_ofWalk_iff, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
    List.not_mem_nil, or_false, or_and_right, exists_or, exists_eq_left, Sym2.mem_iff,
    Sum.inl.injEq, reduceCtorEq, Finset.mem_insert, Finset.mem_singleton]
  tauto

/-- In any bipartite graph `G` with `(6 : ℕ∞) ≤ G.egirth`, three-check triangles of
`variableNodeGraph G` are in canonical bijection with `G.cyclesOfLength 6`. -/
noncomputable def threeCheckTriangleEquivCyclesOfLengthSix
    {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] {G : SimpleGraph (V ⊕ W)}
    [DecidableRel G.Adj] (hB : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (hg : (6 : ℕ∞) ≤ G.egirth) :
    {A : Finset V // IsThreeCheckTriangle G A} ≃ G.cyclesOfLength 6 where
  toFun := fun ⟨A, hA⟩ ↦ by
    have hex : G.IsSimpleCycleEdgeSet (triangleCycleEdges G A) ∧
        (triangleCycleEdges G A).card = 6 := by
      obtain ⟨u, v, w, c₁₂, c₂₃, c₁₃, huv, huw, hvw, rfl, hc12_23, hc12_13, hc23_13,
        hu₁₂, hv₁₂, hv₂₃, hw₂₃, hu₁₃, hw₁₃⟩ :=
        (isThreeCheckTriangle_iff_exists_three_checks hg A).mp hA
      have hw := six_cycle_walk_of_three_checks huv huw hvw hc12_23 hc12_13 hc23_13
        hu₁₂ hv₁₂ hv₂₃ hw₂₃ hu₁₃ hw₁₃
      have hmem := triangleCycleEdges_eq_of_three_checks hg huv huw hvw hc12_23 hc12_13 hc23_13
        hu₁₂ hv₁₂ hv₂₃ hw₂₃ hu₁₃ hw₁₃
      have hedges : triangleCycleEdges G {u, v, w} = (SimpleCycle.ofWalk _ hw).edges := by
        ext e; rw [hmem, SimpleCycle.mem_edges_ofWalk_iff]
      refine ⟨(SimpleGraph.isSimpleCycleEdgeSet_iff G _).mpr ⟨.inl u, _, hw, hmem⟩, ?_⟩
      rw [hedges, ← SimpleCycle.length_def, SimpleCycle.length_ofWalk]; rfl
    exact ⟨⟨triangleCycleEdges G A, hex.1⟩,
      (SimpleGraph.mem_cyclesOfLength G 6 _).mpr (by rw [SimpleCycle.length_mk]; exact hex.2)⟩
  invFun := fun ⟨γ, hγ⟩ ↦
    ⟨cycleVarSet γ, by
      obtain ⟨u, v, w, c₁₂, c₂₃, c₁₃, hu₁₂, hv₁₂, hv₂₃, hw₂₃, hu₁₃, hw₁₃,
        huv, huw, hvw, hc12_23, hc12_13, hc23_13, hc, rfl⟩ := unpack_six_cycle_bipartite hB hγ
      rw [cycleVarSet_ofWalk_six hu₁₂ hv₁₂ hv₂₃ hw₂₃ hu₁₃ hw₁₃ hc,
        isThreeCheckTriangle_iff_exists_three_checks hg]
      exact ⟨u, v, w, c₁₂, c₂₃, c₁₃, huv, huw, hvw, rfl, hc12_23, hc12_13, hc23_13,
        hu₁₂, hv₁₂, hv₂₃, hw₂₃, hu₁₃, hw₁₃⟩⟩
  left_inv := fun ⟨A, hA⟩ ↦ by
    apply Subtype.ext; dsimp only
    obtain ⟨u, v, w, c₁₂, c₂₃, c₁₃, huv, huw, hvw, rfl, hc12_23, hc12_13, hc23_13,
      hu₁₂, hv₁₂, hv₂₃, hw₂₃, hu₁₃, hw₁₃⟩ :=
      (isThreeCheckTriangle_iff_exists_three_checks hg A).mp hA
    have hw := six_cycle_walk_of_three_checks huv huw hvw hc12_23 hc12_13 hc23_13
      hu₁₂ hv₁₂ hv₂₃ hw₂₃ hu₁₃ hw₁₃
    have hmem := triangleCycleEdges_eq_of_three_checks hg huv huw hvw hc12_23 hc12_13 hc23_13
      hu₁₂ hv₁₂ hv₂₃ hw₂₃ hu₁₃ hw₁₃
    have hsc : (⟨triangleCycleEdges G {u, v, w},
        (SimpleGraph.isSimpleCycleEdgeSet_iff G _).mpr ⟨.inl u, _, hw, hmem⟩⟩ : SimpleCycle G) =
        SimpleCycle.ofWalk _ hw := by
      apply SimpleCycle.ext; ext e
      rw [SimpleCycle.edges_mk, hmem, SimpleCycle.mem_edges_ofWalk_iff]
    rw [hsc, cycleVarSet_ofWalk_six hu₁₂ hv₁₂ hv₂₃ hw₂₃ hu₁₃ hw₁₃ hw]
  right_inv := fun ⟨γ, hγ⟩ ↦ by
    apply Subtype.ext; apply SimpleCycle.ext; dsimp only [SimpleCycle.edges_mk]
    obtain ⟨u, v, w, c₁₂, c₂₃, c₁₃, hu₁₂, hv₁₂, hv₂₃, hw₂₃, hu₁₃, hw₁₃,
      huv, huw, hvw, hc12_23, hc12_13, hc23_13, hc, rfl⟩ := unpack_six_cycle_bipartite hB hγ
    rw [cycleVarSet_ofWalk_six hu₁₂ hv₁₂ hv₂₃ hw₂₃ hu₁₃ hw₁₃ hc]
    ext e
    rw [triangleCycleEdges_eq_of_three_checks hg huv huw hvw hc12_23 hc12_13 hc23_13
      hu₁₂ hv₁₂ hv₂₃ hw₂₃ hu₁₃ hw₁₃, SimpleCycle.mem_edges_ofWalk_iff]

/-- In any bipartite graph `G` with `(6 : ℕ∞) ≤ G.egirth`, the number of three-check triangles
of `variableNodeGraph G` equals `G.cycleCount 6`. -/
theorem card_threeCheckTriangle_eq_cycleCount_six
    {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] {G : SimpleGraph (V ⊕ W)}
    [DecidableRel G.Adj] (hB : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (hg : (6 : ℕ∞) ≤ G.egirth) :
    (Finset.univ.filter fun A : Finset V ↦ IsThreeCheckTriangle G A).card = G.cycleCount 6 := by
  classical
  rw [SimpleGraph.cycleCount_def, ← Fintype.card_coe (G.cyclesOfLength 6),
    ← Fintype.card_coe (Finset.univ.filter fun A : Finset V ↦ IsThreeCheckTriangle G A)]
  exact Fintype.card_congr ((Equiv.subtypeEquivRight fun A ↦ by simp).trans
    (threeCheckTriangleEquivCyclesOfLengthSix hB hg))

/-- Wang–Dolecek–Wesel bijection: elementary `(3, 3)`-absorbing sets of a bipartite graph `G`
with constant variable degree `3` and `(6 : ℕ∞) ≤ G.egirth` are in bijection with
`G.cyclesOfLength 6`. -/
noncomputable def elementaryAbsorbingSetThreeThreeEquivCyclesOfLengthSix
    {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] {G : SimpleGraph (V ⊕ W)}
    [DecidableRel G.Adj] (hB : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (hdeg : ∀ v : V, G.degree (.inl v) = 3) (hg : (6 : ℕ∞) ≤ G.egirth) :
    {A : Finset V // IsElementaryAbsorbingSet G 3 3 A} ≃ G.cyclesOfLength 6 :=
  (Equiv.subtypeEquivRight
    (isElementaryAbsorbingSet_three_three_iff_isThreeCheckTriangle hB hdeg hg)).trans
    (threeCheckTriangleEquivCyclesOfLengthSix hB hg)

/-- In a bipartite graph `G` with constant variable degree `3` and `(6 : ℕ∞) ≤ G.egirth`, the
number of elementary `(3, 3)`-absorbing sets equals `G.cycleCount 6`. -/
theorem card_elementaryAbsorbingSet_three_three_eq_cycleCount_six
    {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph (V ⊕ W)} [DecidableRel G.Adj]
    (hB : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (hdeg : ∀ v : V, G.degree (.inl v) = 3) (hg : (6 : ℕ∞) ≤ G.egirth) :
    (Finset.univ.filter fun A : Finset V ↦ IsElementaryAbsorbingSet G 3 3 A).card =
      G.cycleCount 6 := by
  classical
  have hcongr : (Finset.univ.filter fun A : Finset V ↦ IsElementaryAbsorbingSet G 3 3 A) =
      (Finset.univ.filter fun A : Finset V ↦ IsThreeCheckTriangle G A) := by
    ext A; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact isElementaryAbsorbingSet_three_three_iff_isThreeCheckTriangle hB hdeg hg A
  rw [hcongr, card_threeCheckTriangle_eq_cycleCount_six hB hg]

end WangDolecekWesel

/-! ### 2. Spectral Description of the Variable-Node Graph -/

section VariableNodeTrace

/-- Adjacency matrix identity `A_{VN} = B Bᵀ - γ I` for a bipartite graph `G` on `V ⊕ W` with
constant left-vertex degree `γ` and `(6 : ℕ∞) ≤ G.egirth`. -/
theorem adjMatrix_variableNodeGraph {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    {G : SimpleGraph (V ⊕ W)} [DecidableRel G.Adj]
    (hB : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    {γ : ℕ} (hdeg : ∀ v : V, G.degree (.inl v) = γ) (hg : (6 : ℕ∞) ≤ G.egirth) :
    (variableNodeGraph G).adjMatrix ℝ =
      bipartiteBiadjMatrix G ℝ * (bipartiteBiadjMatrix G ℝ)ᵀ -
        (γ : ℝ) • (1 : Matrix V V ℝ) := by
  ext u v
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  have hprod : (∑ c : W, bipartiteBiadjMatrix G ℝ u c * (bipartiteBiadjMatrix G ℝ)ᵀ c v) =
      ((Finset.univ.filter fun c : W ↦ G.Adj (.inl u) (.inr c) ∧ G.Adj (.inl v) (.inr c)).card :
        ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    by_cases h1 : G.Adj (.inl u) (.inr c) <;> by_cases h2 : G.Adj (.inl v) (.inr c) <;>
      simp [h1, h2]
  rw [hprod]
  by_cases huv : u = v
  · subst huv
    simp only [SimpleGraph.adjMatrix_apply, SimpleGraph.irrefl, ↓reduceIte, Matrix.one_apply_eq,
      mul_one, and_self]
    have hcard : (Finset.univ.filter fun c : W ↦ G.Adj (.inl u) (.inr c)).card = γ := by
      rw [← hdeg u, ← G.card_neighborFinset_eq_degree, filter_inl_neighborFinset_eq hB u,
        Finset.card_map]
    rw [hcard, sub_self]
  · simp only [SimpleGraph.adjMatrix_apply, Matrix.one_apply_ne huv, mul_zero, sub_zero]
    have hle1 := card_commonChecks_le_one_of_six_le_egirth hg huv
    by_cases hadj : (variableNodeGraph G).Adj u v
    · simp only [hadj, ↓reduceIte]
      obtain ⟨c, hc⟩ := (variableNodeGraph_adj G u v).mp hadj |>.2
      have hpos : 1 ≤ (Finset.univ.filter fun c : W ↦
          G.Adj (.inl u) (.inr c) ∧ G.Adj (.inl v) (.inr c)).card :=
        Finset.card_pos.mpr ⟨c, by simp [hc]⟩
      have heq1 : (Finset.univ.filter fun c : W ↦
          G.Adj (.inl u) (.inr c) ∧ G.Adj (.inl v) (.inr c)).card = 1 := by omega
      rw [heq1, Nat.cast_one]
    · simp only [hadj, ↓reduceIte]
      have hemp : (Finset.univ.filter fun c : W ↦
          G.Adj (.inl u) (.inr c) ∧ G.Adj (.inl v) (.inr c)) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun c _ hc ↦
          hadj ((variableNodeGraph_adj G u v).mpr ⟨huv, c, hc⟩)
      rw [hemp, Finset.card_empty, Nat.cast_zero]

/-- For `H : Matrix W V (ZMod 2)` whose Tanner graph has constant variable degree `γ` and
`(6 : ℕ∞) ≤ egirth`, the adjacency matrix of `variableNodeGraph (tannerGraph H)` equals
`Hᵀ H - γ I`. -/
theorem adjMatrix_variableNodeGraph_tannerGraph {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] {H : Matrix W V (ZMod 2)} {γ : ℕ}
    (hdeg : ∀ v : V, (tannerGraph H).degree (.inl v) = γ)
    (hg : (6 : ℕ∞) ≤ (tannerGraph H).egirth) :
    (variableNodeGraph (tannerGraph H)).adjMatrix ℝ =
      (toRealMatrix H)ᵀ * toRealMatrix H - (γ : ℝ) • (1 : Matrix V V ℝ) := by
  simpa [bipartiteBiadjMatrix_tannerGraph_real] using
    adjMatrix_variableNodeGraph (isBipartiteWith_tannerGraph H) hdeg hg

/-- Binomial trace expansion `tr(A_{VN}^k) = ∑_{l=0}^k binom(k, l) (-γ)^{k-l} tr((Hᵀ H)^l)` for a
parity-check matrix `H` with constant variable degree `γ` and `(6 : ℕ∞) ≤ egirth`. -/
theorem trace_adjMatrix_variableNodeGraph_pow {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] {H : Matrix W V (ZMod 2)} {γ : ℕ}
    (hdeg : ∀ v : V, (tannerGraph H).degree (.inl v) = γ)
    (hg : (6 : ℕ∞) ≤ (tannerGraph H).egirth) (k : ℕ) :
    (((variableNodeGraph (tannerGraph H)).adjMatrix ℝ) ^ k).trace =
      ∑ l ∈ Finset.range (k + 1),
        ((k.choose l : ℝ) * (-(γ : ℝ)) ^ (k - l) *
          (((toRealMatrix H)ᵀ * toRealMatrix H) ^ l).trace) := by
  rw [adjMatrix_variableNodeGraph_tannerGraph hdeg hg]
  let M : Matrix V V ℝ := (toRealMatrix H)ᵀ * toRealMatrix H
  have hsub : M - (γ : ℝ) • (1 : Matrix V V ℝ) = M + (-(γ : ℝ)) • (1 : Matrix V V ℝ) := by
    rw [sub_eq_add_neg, ← neg_smul]
  rw [hsub, ((Commute.one_right M).smul_right (-(γ : ℝ))).add_pow, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hmul_nat : ∀ (A : Matrix V V ℝ) (n : ℕ), A * (n : Matrix V V ℝ) = (n : ℝ) • A :=
    fun A n ↦ by ext i j; simp [Matrix.mul_apply, Matrix.natCast_apply, mul_comm]
  rw [smul_pow, one_pow, Matrix.mul_smul, Matrix.mul_one, hmul_nat, smul_smul,
    Matrix.trace_smul, smul_eq_mul]

/-- Cyclic trace invariance `tr((Hᵀ H)^l) = tr((H Hᵀ)^l)` for `1 ≤ l`. -/
theorem trace_transpose_mul_pow_eq_mul_transpose_pow {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (H : Matrix W V (ZMod 2)) {l : ℕ} (hl : 1 ≤ l) :
    (((toRealMatrix H)ᵀ * toRealMatrix H) ^ l).trace =
      ((toRealMatrix H * (toRealMatrix H)ᵀ) ^ l).trace :=
  (trace_bipartite_mul_transpose_pow_eq_trace_transpose_mul (toRealMatrix H) hl).symm

/-- Zeroth-power trace `tr((Hᵀ H)^0) = |V|`. -/
theorem trace_transpose_mul_pow_zero {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    (H : Matrix W V (ZMod 2)) :
    (((toRealMatrix H)ᵀ * toRealMatrix H) ^ 0).trace = (Fintype.card V : ℝ) := by
  simp

/-- Cubic trace expansion `tr(A_{VN}^3) = tr((H Hᵀ)^3) - 3γ tr((H Hᵀ)^2) + 3γ² tr(H Hᵀ) - γ³ |V|`
for `H : Matrix W V (ZMod 2)` with constant variable degree `γ` and `(6 : ℕ∞) ≤ egirth`. -/
theorem trace_cube_variableNodeGraph_tannerGraph {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {H : Matrix W V (ZMod 2)} {γ : ℕ}
    (hdeg : ∀ v : V, (tannerGraph H).degree (.inl v) = γ)
    (hg : (6 : ℕ∞) ≤ (tannerGraph H).egirth) :
    (((variableNodeGraph (tannerGraph H)).adjMatrix ℝ) ^ 3).trace =
      ((toRealMatrix H * (toRealMatrix H)ᵀ) ^ 3).trace -
        3 * (γ : ℝ) * ((toRealMatrix H * (toRealMatrix H)ᵀ) ^ 2).trace +
        3 * (γ : ℝ) ^ 2 * ((toRealMatrix H * (toRealMatrix H)ᵀ) ^ 1).trace -
        (γ : ℝ) ^ 3 * (Fintype.card V : ℝ) := by
  rw [trace_adjMatrix_variableNodeGraph_pow hdeg hg 3]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  rw [trace_transpose_mul_pow_zero H,
    trace_transpose_mul_pow_eq_mul_transpose_pow H (by decide : 1 ≤ 1),
    trace_transpose_mul_pow_eq_mul_transpose_pow H (by decide : 1 ≤ 2),
    trace_transpose_mul_pow_eq_mul_transpose_pow H (by decide : 1 ≤ 3)]
  have hc0 : (Nat.choose 3 0 : ℝ) = 1 := by norm_num
  have hc1 : (Nat.choose 3 1 : ℝ) = 3 := by norm_num
  have hc2 : (Nat.choose 3 2 : ℝ) = 3 := by norm_num
  have hc3 : (Nat.choose 3 3 : ℝ) = 1 := by norm_num
  rw [hc0, hc1, hc2, hc3]; ring

end VariableNodeTrace

/-! ### 3. Triangles in `G^{VN}` and `6`-Cycle Enumeration -/

section VariableNodeTriangles

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]

/-- In a bipartite graph `G` with `(6 : ℕ∞) ≤ G.egirth`, the number of single-check triangles in
`variableNodeGraph G` equals `∑ c : W, (G.degree (.inr c)).choose 3`. -/
theorem card_singleCheckTriangle_eq_sum_choose_three {G : SimpleGraph (V ⊕ W)}
    [DecidableRel G.Adj] (hB : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (hg : (6 : ℕ∞) ≤ G.egirth) :
    (Finset.univ.filter fun A : Finset V ↦ IsSingleCheckTriangle G A).card =
      ∑ c : W, (G.degree (.inr c)).choose 3 := by
  classical
  let nbrV : W → Finset V := fun c ↦ Finset.univ.filter fun v : V ↦ G.Adj (.inl v) (.inr c)
  have hcard_nbr : ∀ c : W, (nbrV c).card = G.degree (.inr c) := fun c ↦ by
    rw [← G.card_neighborFinset_eq_degree, filter_inr_neighborFinset_eq hB c, Finset.card_map]
  have hbiU : (Finset.univ.filter fun A : Finset V ↦ IsSingleCheckTriangle G A) =
      Finset.univ.biUnion (fun c : W ↦ (nbrV c).powersetCard 3) := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_powersetCard, isSingleCheckTriangle_iff, SimpleGraph.mem_cliqueFinset_iff,
      SimpleGraph.isNClique_iff]
    refine ⟨fun ⟨⟨_, hcard⟩, c, hc⟩ ↦ ⟨c, fun v hv ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ v, hc v hv⟩, hcard⟩, fun ⟨c, hsub, hcard⟩ ↦ ?_⟩
    have hadj : ∀ v ∈ A, G.Adj (.inl v) (.inr c) := fun v hv ↦ (Finset.mem_filter.mp (hsub hv)).2
    refine ⟨⟨fun u hu v hv huv ↦ ?_, hcard⟩, c, hadj⟩
    rw [Finset.mem_coe] at hu hv
    exact (variableNodeGraph_adj G u v).mpr ⟨huv, c, hadj u hu, hadj v hv⟩
  have hdisj : ((Finset.univ : Finset W) : Set W).PairwiseDisjoint
      (fun c : W ↦ (nbrV c).powersetCard 3) := by
    intro c₁ _ c₂ _ hc12
    rw [Function.onFun, Finset.disjoint_left]
    intro A hA₁ hA₂
    rw [Finset.mem_powersetCard] at hA₁ hA₂
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
    exact hc12 (eq_of_adj_of_six_le_egirth hg huv
      (Finset.mem_filter.mp (hA₁.1 hu)).2 (Finset.mem_filter.mp (hA₁.1 hv)).2
      (Finset.mem_filter.mp (hA₂.1 hu)).2 (Finset.mem_filter.mp (hA₂.1 hv)).2)
  rw [hbiU, Finset.card_biUnion hdisj]
  exact Finset.sum_congr rfl fun c _ ↦ by rw [Finset.card_powersetCard, hcard_nbr c]

/-- In a bipartite graph `G` with `(6 : ℕ∞) ≤ G.egirth`, the total number of triangles in
`variableNodeGraph G` equals `G.cycleCount 6 + ∑ c : W, (G.degree (.inr c)).choose 3`. -/
theorem card_cliqueFinset_three_variableNodeGraph {G : SimpleGraph (V ⊕ W)}
    [DecidableRel G.Adj] (hB : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (hg : (6 : ℕ∞) ≤ G.egirth) :
    ((variableNodeGraph G).cliqueFinset 3).card =
      G.cycleCount 6 + ∑ c : W, (G.degree (.inr c)).choose 3 := by
  have hpart : ((variableNodeGraph G).cliqueFinset 3).card =
      (Finset.univ.filter fun A : Finset V ↦ IsThreeCheckTriangle G A).card +
      (Finset.univ.filter fun A : Finset V ↦ IsSingleCheckTriangle G A).card := by
    have h1 : (Finset.univ.filter fun A : Finset V ↦ IsThreeCheckTriangle G A) =
        ((variableNodeGraph G).cliqueFinset 3).filter
          (fun A ↦ ¬ ∃ c : W, ∀ v ∈ A, G.Adj (.inl v) (.inr c)) := by
      ext A; simp [isThreeCheckTriangle_iff]
    have h2 : (Finset.univ.filter fun A : Finset V ↦ IsSingleCheckTriangle G A) =
        ((variableNodeGraph G).cliqueFinset 3).filter
          (fun A ↦ ∃ c : W, ∀ v ∈ A, G.Adj (.inl v) (.inr c)) := by
      ext A; simp [isSingleCheckTriangle_iff]
    rw [h1, h2, add_comm]
    exact (Finset.card_filter_add_card_filter_not _).symm
  rw [hpart, card_threeCheckTriangle_eq_cycleCount_six hB hg,
    card_singleCheckTriangle_eq_sum_choose_three hB hg]

/-- In a bipartite graph `G` with `(6 : ℕ∞) ≤ G.egirth`, the simple `6`-cycle count satisfies
`G.cycleCount 6 = (1 / 6) * tr(A_{VN}^3) - ∑ c : W, (G.degree (.inr c)).choose 3`. -/
theorem cycleCount_six_eq_trace_cube_variableNodeGraph {G : SimpleGraph (V ⊕ W)}
    [DecidableRel G.Adj] (hB : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (hg : (6 : ℕ∞) ≤ G.egirth) :
    (G.cycleCount 6 : ℝ) =
      (1 / 6 : ℝ) * (((variableNodeGraph G).adjMatrix ℝ) ^ 3).trace -
        ∑ c : W, ((G.degree (.inr c)).choose 3 : ℝ) := by
  have htr := SimpleGraph.trace_adjMatrix_cube_eq_six_mul_cycleCount (variableNodeGraph G)
  rw [SimpleGraph.cycleCount_three_eq_card_cliqueFinset_three,
    card_cliqueFinset_three_variableNodeGraph hB hg] at htr
  push_cast at htr
  linarith

end VariableNodeTriangles

/-! ### 4. Spectral `(3, 3)`-Absorbing-Set Count for QC-GHP and Generalized Bicycle Codes -/

section QCGHPAbsorbingSpectral

/-- Spectral `6`-cycle count for QC-GHP codes: for a QC-GHP `X`-Tanner graph over `ZMod ℓ` with
constant variable degree `γ` and `(6 : ℕ∞) ≤ egirth`, `cycleCount 6` is given in closed form by
the traces of `M_j`, `M_j^2`, `M_j^3` and the check-degree correction `∑ c, binom(deg(c), 3)`. -/
theorem qcGhp_cycleCount_six_spectral {r₁ n₁ ℓ : ℕ} [NeZero ℓ]
    (H₁ : Matrix (Fin r₁) (Fin n₁) (AddMonoidAlgebra (ZMod 2) (ZMod ℓ)))
    (b : AddMonoidAlgebra (ZMod 2) (ZMod ℓ)) {γ : ℕ}
    (hdeg : ∀ v : (Fin n₁ × ZMod ℓ) ⊕ (Fin r₁ × ZMod ℓ),
      (tannerGraph (qcGhpHX H₁ b)).degree (.inl v) = γ)
    (hg : (6 : ℕ∞) ≤ (tannerGraph (qcGhpHX H₁ b)).egirth) :
    ((tannerGraph (qcGhpHX H₁ b)).cycleCount 6 : ℝ) =
      (1 / 6 : ℝ) *
        ((∑ j : ZMod ℓ, RCLike.re ((qcGhpFourierGram H₁ b j ^ 3).trace)) -
          3 * (γ : ℝ) * (∑ j : ZMod ℓ, RCLike.re ((qcGhpFourierGram H₁ b j ^ 2).trace)) +
          3 * (γ : ℝ) ^ 2 * (∑ j : ZMod ℓ, RCLike.re ((qcGhpFourierGram H₁ b j ^ 1).trace)) -
          (γ : ℝ) ^ 3 * (((n₁ + r₁) * ℓ : ℕ) : ℝ)) -
        ∑ c : Fin r₁ × ZMod ℓ,
          (((tannerGraph (qcGhpHX H₁ b)).degree (.inr c)).choose 3 : ℝ) := by
  rw [cycleCount_six_eq_trace_cube_variableNodeGraph
      (isBipartiteWith_tannerGraph (qcGhpHX H₁ b)) hg,
    trace_cube_variableNodeGraph_tannerGraph hdeg hg,
    qcGhp_spectral_trace H₁ b 3, qcGhp_spectral_trace H₁ b 2, qcGhp_spectral_trace H₁ b 1]
  have hcard : Fintype.card ((Fin n₁ × ZMod ℓ) ⊕ (Fin r₁ × ZMod ℓ)) = (n₁ + r₁) * ℓ := by
    simp [ZMod.card, add_mul]
  rw [hcard]

/-- For a QC-GHP `X`-Tanner graph over `ZMod ℓ` with constant variable degree `3` and
`(6 : ℕ∞) ≤ egirth`, the number of elementary `(3, 3)`-absorbing sets equals `cycleCount 6`. -/
theorem qcGhp_card_elementaryAbsorbingSet_three_three {r₁ n₁ ℓ : ℕ} [NeZero ℓ]
    (H₁ : Matrix (Fin r₁) (Fin n₁) (AddMonoidAlgebra (ZMod 2) (ZMod ℓ)))
    (b : AddMonoidAlgebra (ZMod 2) (ZMod ℓ))
    (hdeg : ∀ v : (Fin n₁ × ZMod ℓ) ⊕ (Fin r₁ × ZMod ℓ),
      (tannerGraph (qcGhpHX H₁ b)).degree (.inl v) = 3)
    (hg : (6 : ℕ∞) ≤ (tannerGraph (qcGhpHX H₁ b)).egirth) :
    (Finset.univ.filter fun A : Finset ((Fin n₁ × ZMod ℓ) ⊕ (Fin r₁ × ZMod ℓ)) ↦
        IsElementaryAbsorbingSet (tannerGraph (qcGhpHX H₁ b)) 3 3 A).card =
      (tannerGraph (qcGhpHX H₁ b)).cycleCount 6 :=
  card_elementaryAbsorbingSet_three_three_eq_cycleCount_six
    (isBipartiteWith_tannerGraph (qcGhpHX H₁ b)) hdeg hg

/-- Closed-form Fourier count of elementary `(3, 3)`-absorbing sets for a QC-GHP `X`-Tanner graph
over `ZMod ℓ` with constant variable degree `3` and `(6 : ℕ∞) ≤ egirth`. -/
theorem qcGhp_card_elementaryAbsorbingSet_three_three_spectral {r₁ n₁ ℓ : ℕ} [NeZero ℓ]
    (H₁ : Matrix (Fin r₁) (Fin n₁) (AddMonoidAlgebra (ZMod 2) (ZMod ℓ)))
    (b : AddMonoidAlgebra (ZMod 2) (ZMod ℓ))
    (hdeg : ∀ v : (Fin n₁ × ZMod ℓ) ⊕ (Fin r₁ × ZMod ℓ),
      (tannerGraph (qcGhpHX H₁ b)).degree (.inl v) = 3)
    (hg : (6 : ℕ∞) ≤ (tannerGraph (qcGhpHX H₁ b)).egirth) :
    ((Finset.univ.filter fun A : Finset ((Fin n₁ × ZMod ℓ) ⊕ (Fin r₁ × ZMod ℓ)) ↦
        IsElementaryAbsorbingSet (tannerGraph (qcGhpHX H₁ b)) 3 3 A).card : ℝ) =
      (1 / 6 : ℝ) *
        ((∑ j : ZMod ℓ, RCLike.re ((qcGhpFourierGram H₁ b j ^ 3).trace)) -
          9 * (∑ j : ZMod ℓ, RCLike.re ((qcGhpFourierGram H₁ b j ^ 2).trace)) +
          27 * (∑ j : ZMod ℓ, RCLike.re ((qcGhpFourierGram H₁ b j ^ 1).trace)) -
          27 * (((n₁ + r₁) * ℓ : ℕ) : ℝ)) -
        ∑ c : Fin r₁ × ZMod ℓ,
          (((tannerGraph (qcGhpHX H₁ b)).degree (.inr c)).choose 3 : ℝ) := by
  rw [qcGhp_card_elementaryAbsorbingSet_three_three H₁ b hdeg hg,
    qcGhp_cycleCount_six_spectral H₁ b hdeg hg]
  norm_num

/-- Check-triangle correction `r₁ * ℓ * k.choose 3` for a `(γ, k)`-biregular QC-GHP code over
`ZMod ℓ`. -/
theorem qcGhp_sum_choose_three_biregular {r₁ n₁ ℓ : ℕ} [NeZero ℓ]
    {H₁ : Matrix (Fin r₁) (Fin n₁) (AddMonoidAlgebra (ZMod 2) (ZMod ℓ))}
    {b : AddMonoidAlgebra (ZMod 2) (ZMod ℓ)} {γ k : ℕ}
    (hreg : IsBiregular (tannerGraph (qcGhpHX H₁ b)) γ k) :
    ∑ c : Fin r₁ × ZMod ℓ, ((tannerGraph (qcGhpHX H₁ b)).degree (.inr c)).choose 3 =
      r₁ * ℓ * k.choose 3 := by
  simp [hreg.degree_inr, ZMod.card, mul_assoc]

/-- Spectral `6`-cycle count for a `(γ, k)`-biregular QC-GHP code over `ZMod ℓ` with
`(6 : ℕ∞) ≤ egirth`. -/
theorem qcGhp_cycleCount_six_biregular {r₁ n₁ ℓ : ℕ} [NeZero ℓ]
    {H₁ : Matrix (Fin r₁) (Fin n₁) (AddMonoidAlgebra (ZMod 2) (ZMod ℓ))}
    {b : AddMonoidAlgebra (ZMod 2) (ZMod ℓ)} {γ k : ℕ}
    (hreg : IsBiregular (tannerGraph (qcGhpHX H₁ b)) γ k)
    (hg : (6 : ℕ∞) ≤ (tannerGraph (qcGhpHX H₁ b)).egirth) :
    ((tannerGraph (qcGhpHX H₁ b)).cycleCount 6 : ℝ) =
      (1 / 6 : ℝ) *
        ((∑ j : ZMod ℓ, RCLike.re ((qcGhpFourierGram H₁ b j ^ 3).trace)) -
          3 * (γ : ℝ) * (∑ j : ZMod ℓ, RCLike.re ((qcGhpFourierGram H₁ b j ^ 2).trace)) +
          3 * (γ : ℝ) ^ 2 * (∑ j : ZMod ℓ, RCLike.re ((qcGhpFourierGram H₁ b j ^ 1).trace)) -
          (γ : ℝ) ^ 3 * (((n₁ + r₁) * ℓ : ℕ) : ℝ)) -
        ((r₁ * ℓ * k.choose 3 : ℕ) : ℝ) := by
  rw [qcGhp_cycleCount_six_spectral H₁ b hreg.degree_inl hg, ← Nat.cast_sum,
    qcGhp_sum_choose_three_biregular hreg]

/-- Single-check triangle correction `ℓ * (Sa.card + Sb.card).choose 3` for generalized bicycle
codes over `ZMod ℓ`. -/
theorem gb_sum_choose_three_degree_inr {ℓ : ℕ} [NeZero ℓ] (Sa Sb : Finset (ZMod ℓ)) :
    ∑ c : ZMod ℓ, ((tannerGraph (gbHX Sa Sb)).degree (.inr c)).choose 3 =
      ℓ * (Sa.card + Sb.card).choose 3 := by
  simp [gbHX_degree_inr, ZMod.card]

/-- Generalized bicycle spectral `6`-cycle count over `ZMod ℓ` for support sets `Sa, Sb` of
cardinality `γ` under `(6 : ℕ∞) ≤ egirth`: each Fourier Gram matrix collapses to the scalar
`|a(ω^j)|² + |b(ω^j)|²` and the check-triangle correction is `ℓ * (Sa.card + Sb.card).choose 3`. -/
theorem gb_cycleCount_six_spectral {ℓ : ℕ} [NeZero ℓ] {Sa Sb : Finset (ZMod ℓ)} {γ : ℕ}
    (ha : Sa.card = γ) (hb : Sb.card = γ)
    (hg : (6 : ℕ∞) ≤ (tannerGraph (gbHX Sa Sb)).egirth) :
    ((tannerGraph (gbHX Sa Sb)).cycleCount 6 : ℝ) =
      (1 / 6 : ℝ) *
        ((∑ j : ZMod ℓ,
            (‖fourierEvalPoly (gbPoly Sa) j‖ ^ 2 + ‖fourierEvalPoly (gbPoly Sb) j‖ ^ 2) ^ 3) -
          3 * (γ : ℝ) * (∑ j : ZMod ℓ,
            (‖fourierEvalPoly (gbPoly Sa) j‖ ^ 2 + ‖fourierEvalPoly (gbPoly Sb) j‖ ^ 2) ^ 2) +
          3 * (γ : ℝ) ^ 2 * (∑ j : ZMod ℓ,
            (‖fourierEvalPoly (gbPoly Sa) j‖ ^ 2 + ‖fourierEvalPoly (gbPoly Sb) j‖ ^ 2)) -
          (γ : ℝ) ^ 3 * ((2 * ℓ : ℕ) : ℝ)) -
        ((ℓ * (Sa.card + Sb.card).choose 3 : ℕ) : ℝ) := by
  have hreg := isRegularParityCheck_gbHX ha hb
  rw [cycleCount_six_eq_trace_cube_variableNodeGraph
      (isBipartiteWith_tannerGraph (gbHX Sa Sb)) hg,
    trace_cube_variableNodeGraph_tannerGraph hreg.tannerGraph_degree_inl hg,
    gb_spectral_trace Sa Sb 3, gb_spectral_trace Sa Sb 2, gb_spectral_trace Sa Sb 1,
    ← Nat.cast_sum, gb_sum_choose_three_degree_inr Sa Sb]
  have hcard : Fintype.card (ZMod ℓ ⊕ ZMod ℓ) = 2 * ℓ := by simp [ZMod.card, two_mul]
  rw [hcard]; simp only [pow_one]

/-- Generalized bicycle `(3, 3)`-absorbing-set spectral count over `ZMod ℓ` for support sets
`Sa, Sb` of cardinality `3` under `(6 : ℕ∞) ≤ egirth`. -/
theorem gb_card_elementaryAbsorbingSet_three_three_spectral {ℓ : ℕ} [NeZero ℓ]
    {Sa Sb : Finset (ZMod ℓ)} (ha : Sa.card = 3) (hb : Sb.card = 3)
    (hg : (6 : ℕ∞) ≤ (tannerGraph (gbHX Sa Sb)).egirth) :
    ((Finset.univ.filter fun A : Finset (ZMod ℓ ⊕ ZMod ℓ) ↦
        IsElementaryAbsorbingSet (tannerGraph (gbHX Sa Sb)) 3 3 A).card : ℝ) =
      (1 / 6 : ℝ) *
        ((∑ j : ZMod ℓ,
            (‖fourierEvalPoly (gbPoly Sa) j‖ ^ 2 + ‖fourierEvalPoly (gbPoly Sb) j‖ ^ 2) ^ 3) -
          9 * (∑ j : ZMod ℓ,
            (‖fourierEvalPoly (gbPoly Sa) j‖ ^ 2 + ‖fourierEvalPoly (gbPoly Sb) j‖ ^ 2) ^ 2) +
          27 * (∑ j : ZMod ℓ,
            (‖fourierEvalPoly (gbPoly Sa) j‖ ^ 2 + ‖fourierEvalPoly (gbPoly Sb) j‖ ^ 2)) -
          27 * ((2 * ℓ : ℕ) : ℝ)) -
        ((ℓ * 20 : ℕ) : ℝ) := by
  have hreg := isRegularParityCheck_gbHX ha hb
  have hc63 : Nat.choose (3 + 3) 3 = 20 := by decide
  rw [card_elementaryAbsorbingSet_three_three_eq_cycleCount_six
      (isBipartiteWith_tannerGraph (gbHX Sa Sb)) hreg.tannerGraph_degree_inl hg,
    gb_cycleCount_six_spectral ha hb hg, ha, hb, hc63]
  norm_num

end QCGHPAbsorbingSpectral

/-! ### 5. Exact `(3, 3)`-Absorbing-Set and `6`-Cycle Count of the `[[882, 24, d]]` Code -/

section GHP882AbsorbingCount

private def fin7ToZMod7 : Fin 7 ≃ ZMod 7 where
  toFun m := (m.val : ZMod 7)
  invFun x := ⟨x.val, x.val_lt⟩
  left_inv m := Fin.ext (by simp [ZMod.val_natCast, Nat.mod_eq_of_lt m.isLt])
  right_inv x := by simp

private noncomputable def evalChar7 (w : Fin 7 → ℕ) (u : Fin 7 → ZMod 63) (v : Fin 7 → ZMod 7)
    (j : ZMod 63) (m : Fin 7) : ℂ :=
  ∑ t : Fin 7, (w t : ℂ) * (primRoot 63) ^ (j.val * (u t).val) *
    (primRoot 7) ^ ((fin7ToZMod7 m).val * (v t).val)

private lemma sum_mul_three_evalChar7 (w₁ w₂ w₃ : Fin 7 → ℕ)
    (u₁ u₂ u₃ : Fin 7 → ZMod 63) (v₁ v₂ v₃ : Fin 7 → ZMod 7) :
    ∑ j : ZMod 63, ∑ m : Fin 7,
        evalChar7 w₁ u₁ v₁ j m * evalChar7 w₂ u₂ v₂ j m * evalChar7 w₃ u₃ v₃ j m =
      ((∑ a : Fin 7, ∑ b : Fin 7, ∑ c : Fin 7,
        if u₁ a + u₂ b + u₃ c = 0 ∧ v₁ a + v₂ b + v₃ c = 0 then
          63 * 7 * w₁ a * w₂ b * w₃ c
        else 0 : ℕ) : ℂ) := by
  have hprod : ∀ (j : ZMod 63) (m : Fin 7),
      evalChar7 w₁ u₁ v₁ j m * evalChar7 w₂ u₂ v₂ j m * evalChar7 w₃ u₃ v₃ j m =
        ∑ a : Fin 7, ∑ b : Fin 7, ∑ c : Fin 7,
          ((w₁ a * w₂ b * w₃ c : ℕ) : ℂ) *
            (primRoot 63) ^ (j.val * (u₁ a + u₂ b + u₃ c).val) *
            (primRoot 7) ^ ((fin7ToZMod7 m).val * (v₁ a + v₂ b + v₃ c).val) := fun j m ↦ by
    dsimp only [evalChar7]
    rw [mul_assoc, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hF63 := isAbelianFourierMatrix_cyclicFourierMatrix_primRoot 63
    have hF7 := isAbelianFourierMatrix_cyclicFourierMatrix_primRoot 7
    have hu12 : (primRoot 63) ^ (j.val * (u₁ a).val) * (primRoot 63) ^ (j.val * (u₂ b).val) =
        (primRoot 63) ^ (j.val * (u₁ a + u₂ b).val) := by
      simpa [Matrix.cyclicFourierMatrix_apply] using (hF63.map_add_right j (u₁ a) (u₂ b)).symm
    have hu123 : (primRoot 63) ^ (j.val * (u₁ a + u₂ b).val) *
        (primRoot 63) ^ (j.val * (u₃ c).val) =
        (primRoot 63) ^ (j.val * (u₁ a + u₂ b + u₃ c).val) := by
      simpa [Matrix.cyclicFourierMatrix_apply] using
        (hF63.map_add_right j (u₁ a + u₂ b) (u₃ c)).symm
    have hv12 : (primRoot 7) ^ ((fin7ToZMod7 m).val * (v₁ a).val) *
        (primRoot 7) ^ ((fin7ToZMod7 m).val * (v₂ b).val) =
        (primRoot 7) ^ ((fin7ToZMod7 m).val * (v₁ a + v₂ b).val) := by
      simpa [Matrix.cyclicFourierMatrix_apply] using
        (hF7.map_add_right (fin7ToZMod7 m) (v₁ a) (v₂ b)).symm
    have hv123 : (primRoot 7) ^ ((fin7ToZMod7 m).val * (v₁ a + v₂ b).val) *
        (primRoot 7) ^ ((fin7ToZMod7 m).val * (v₃ c).val) =
        (primRoot 7) ^ ((fin7ToZMod7 m).val * (v₁ a + v₂ b + v₃ c).val) := by
      simpa [Matrix.cyclicFourierMatrix_apply] using
        (hF7.map_add_right (fin7ToZMod7 m) (v₁ a + v₂ b) (v₃ c)).symm
    push_cast
    rw [← hu123, ← hu12, ← hv123, ← hv12]; ring
  simp_rw [hprod]
  have hswap : ∀ f : Fin 7 → Fin 7 → Fin 7 → ZMod 63 → Fin 7 → ℂ,
      (∑ j : ZMod 63, ∑ m : Fin 7, ∑ a : Fin 7, ∑ b : Fin 7, ∑ c : Fin 7, f a b c j m) =
        ∑ a : Fin 7, ∑ b : Fin 7, ∑ c : Fin 7, ∑ j : ZMod 63, ∑ m : Fin 7, f a b c j m := by
    intro f
    rw [Finset.sum_comm]; conv_lhs => arg 2; ext m; rw [Finset.sum_comm]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    conv_lhs => arg 2; ext m; rw [Finset.sum_comm]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    conv_lhs => arg 2; ext m; rw [Finset.sum_comm]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_comm
  rw [hswap, Nat.cast_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Nat.cast_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Nat.cast_sum]; refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hfactor : ∀ (K : ℂ) (g₁ : ZMod 63 → ℂ) (g₂ : Fin 7 → ℂ),
      (∑ j : ZMod 63, ∑ m : Fin 7, K * g₁ j * g₂ m) =
        K * (∑ j : ZMod 63, g₁ j) * (∑ m : Fin 7, g₂ m) := fun K g₁ g₂ ↦ by
    simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul, ← Finset.mul_sum]
  rw [hfactor, sum_primRoot_mul_eq_ite 63]
  have hm_sum : (∑ m : Fin 7,
      (primRoot 7) ^ ((fin7ToZMod7 m).val * (v₁ a + v₂ b + v₃ c).val)) =
      if v₁ a + v₂ b + v₃ c = 0 then (7 : ℂ) else 0 := by
    rw [Equiv.sum_comp fin7ToZMod7
      (fun x : ZMod 7 ↦ (primRoot 7) ^ (x.val * (v₁ a + v₂ b + v₃ c).val)),
      sum_primRoot_mul_eq_ite 7]; norm_num
  rw [hm_sum]
  by_cases hu0 : u₁ a + u₂ b + u₃ c = 0
  · by_cases hv0 : v₁ a + v₂ b + v₃ c = 0
    · simp only [hu0, hv0, and_self, ↓reduceIte, Nat.cast_mul, Nat.cast_ofNat]; ring
    · simp only [hu0, hv0, and_false, ↓reduceIte, mul_zero, Nat.cast_zero]
  · simp only [hu0, false_and, ↓reduceIte, mul_zero, zero_mul, Nat.cast_zero]

private lemma norm_sq_three_chars (u₀ u₁ u₂ : ZMod 63) (v₀ v₁ v₂ : ZMod 7)
    (j : ZMod 63) (m : Fin 7) :
    ((‖(primRoot 63) ^ (j.val * u₀.val) * (primRoot 7) ^ ((fin7ToZMod7 m).val * v₀.val) +
        (primRoot 63) ^ (j.val * u₁.val) * (primRoot 7) ^ ((fin7ToZMod7 m).val * v₁.val) +
        (primRoot 63) ^ (j.val * u₂.val) * (primRoot 7) ^ ((fin7ToZMod7 m).val * v₂.val)‖ ^ 2 :
      ℝ) : ℂ) =
      evalChar7 ![3, 1, 1, 1, 1, 1, 1]
        ![0, u₀ - u₁, u₁ - u₀, u₀ - u₂, u₂ - u₀, u₁ - u₂, u₂ - u₁]
        ![0, v₀ - v₁, v₁ - v₀, v₀ - v₂, v₂ - v₀, v₁ - v₂, v₂ - v₁] j m := by
  have hF63 := isAbelianFourierMatrix_cyclicFourierMatrix_primRoot 63
  have hF7 := isAbelianFourierMatrix_cyclicFourierMatrix_primRoot 7
  let p63 : ZMod 63 → ℂ := fun d ↦ (primRoot 63) ^ (j.val * d.val)
  let p7 : ZMod 7 → ℂ := fun r ↦ (primRoot 7) ^ ((fin7ToZMod7 m).val * r.val)
  have hp63 : ∀ a b : ZMod 63, p63 a * star (p63 b) = p63 (a - b) := fun a b ↦ by
    simpa [p63, Matrix.cyclicFourierMatrix_apply] using (hF63.map_sub_right j a b).symm
  have hp7 : ∀ a b : ZMod 7, p7 a * star (p7 b) = p7 (a - b) := fun a b ↦ by
    simpa [p7, Matrix.cyclicFourierMatrix_apply] using (hF7.map_sub_right (fin7ToZMod7 m) a b).symm
  have hp63_0 : p63 0 = 1 := by simp [p63]
  have hp7_0 : p7 0 = 1 := by simp [p7]
  have hnorm : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := fun z ↦ by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [hnorm]
  change (p63 u₀ * p7 v₀ + p63 u₁ * p7 v₁ + p63 u₂ * p7 v₂) *
      star (p63 u₀ * p7 v₀ + p63 u₁ * p7 v₁ + p63 u₂ * p7 v₂) = _
  have hlhs : (p63 u₀ * p7 v₀ + p63 u₁ * p7 v₁ + p63 u₂ * p7 v₂) *
      star (p63 u₀ * p7 v₀ + p63 u₁ * p7 v₁ + p63 u₂ * p7 v₂) =
      (p63 u₀ * star (p63 u₀)) * (p7 v₀ * star (p7 v₀)) +
      (p63 u₁ * star (p63 u₁)) * (p7 v₁ * star (p7 v₁)) +
      (p63 u₂ * star (p63 u₂)) * (p7 v₂ * star (p7 v₂)) +
      (p63 u₀ * star (p63 u₁)) * (p7 v₀ * star (p7 v₁)) +
      (p63 u₁ * star (p63 u₀)) * (p7 v₁ * star (p7 v₀)) +
      (p63 u₀ * star (p63 u₂)) * (p7 v₀ * star (p7 v₂)) +
      (p63 u₂ * star (p63 u₀)) * (p7 v₂ * star (p7 v₀)) +
      (p63 u₁ * star (p63 u₂)) * (p7 v₁ * star (p7 v₂)) +
      (p63 u₂ * star (p63 u₁)) * (p7 v₂ * star (p7 v₁)) := by
    simp only [star_add, star_mul']; ring
  rw [hlhs]
  simp only [hp63, hp7, sub_self, hp63_0, hp7_0]
  rw [evalChar7]
  simp only [Fin.sum_univ_seven, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four]
  change (1 : ℂ) * 1 + 1 * 1 + 1 * 1 +
      p63 (u₀ - u₁) * p7 (v₀ - v₁) + p63 (u₁ - u₀) * p7 (v₁ - v₀) +
      p63 (u₀ - u₂) * p7 (v₀ - v₂) + p63 (u₂ - u₀) * p7 (v₂ - v₀) +
      p63 (u₁ - u₂) * p7 (v₁ - v₂) + p63 (u₂ - u₁) * p7 (v₂ - v₁) =
    (3 : ℕ) * p63 0 * p7 0 +
      (1 : ℕ) * p63 (u₀ - u₁) * p7 (v₀ - v₁) + (1 : ℕ) * p63 (u₁ - u₀) * p7 (v₁ - v₀) +
      (1 : ℕ) * p63 (u₀ - u₂) * p7 (v₀ - v₂) + (1 : ℕ) * p63 (u₂ - u₀) * p7 (v₂ - v₀) +
      (1 : ℕ) * p63 (u₁ - u₂) * p7 (v₁ - v₂) + (1 : ℕ) * p63 (u₂ - u₁) * p7 (v₂ - v₁)
  rw [hp63_0, hp7_0]; push_cast; ring

private def muWNat : ℕ → ℕ
  | 0 => 3
  | _ => 1

private def muUNat : ℕ → ℕ
  | 0 => 0 | 1 => 27 | 2 => 36 | 3 => 36
  | 4 => 27 | 5 => 9 | _ => 54

private def muVNat : ℕ → ℕ
  | 0 => 0 | 1 => 1 | 2 => 6 | 3 => 2
  | 4 => 5 | 5 => 1 | _ => 6

private def bUNat : ℕ → ℕ
  | 0 => 0 | 1 => 62 | 2 => 1 | 3 => 57
  | 4 => 6 | 5 => 58 | _ => 5

private def bVNat : ℕ → ℕ := fun _ ↦ 0

private def sum7Nat (f : ℕ → ℕ) : ℕ :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6

private def evalTripleSumNat (w₁ w₂ w₃ u₁ u₂ u₃ v₁ v₂ v₃ : ℕ → ℕ) : ℕ :=
  sum7Nat fun a ↦ sum7Nat fun b ↦ sum7Nat fun c ↦
    if ((u₁ a + u₂ b + u₃ c) % 63 == 0) && ((v₁ a + v₂ b + v₃ c) % 7 == 0) then
      63 * 7 * w₁ a * w₂ b * w₃ c
    else 0

private lemma sum_fin7_eq_evalTripleSumNat (w₁ w₂ w₃ u₁ u₂ u₃ v₁ v₂ v₃ : ℕ → ℕ) :
    (∑ a : Fin 7, ∑ b : Fin 7, ∑ c : Fin 7,
      if ((u₁ a.val : ZMod 63) + (u₂ b.val : ZMod 63) + (u₃ c.val : ZMod 63)) = 0 ∧
          ((v₁ a.val : ZMod 7) + (v₂ b.val : ZMod 7) + (v₃ c.val : ZMod 7)) = 0 then
        63 * 7 * w₁ a.val * w₂ b.val * w₃ c.val
      else 0) = evalTripleSumNat w₁ w₂ w₃ u₁ u₂ u₃ v₁ v₂ v₃ := by
  have hmod : ∀ a b c : ℕ,
      (((u₁ a : ZMod 63) + (u₂ b : ZMod 63) + (u₃ c : ZMod 63) = 0) ∧
        ((v₁ a : ZMod 7) + (v₂ b : ZMod 7) + (v₃ c : ZMod 7) = 0)) ↔
      (((u₁ a + u₂ b + u₃ c) % 63 == 0) && ((v₁ a + v₂ b + v₃ c) % 7 == 0)) = true :=
    fun a b c ↦ by
      simp only [Bool.and_eq_true, beq_iff_eq, ← Nat.cast_add, ZMod.natCast_eq_zero_iff,
        Nat.dvd_iff_mod_eq_zero]
  simp_rw [if_congr (hmod _ _ _) rfl rfl, Fin.sum_univ_seven]
  rfl

private lemma ghp882Mu_eq_three_chars (j : ZMod 63) (m : Fin 7) :
    ghp882Mu j m =
      (primRoot 63) ^ (j.val * (27 : ZMod 63).val) *
        (primRoot 7) ^ ((fin7ToZMod7 m).val * (0 : ZMod 7).val) +
      (primRoot 63) ^ (j.val * (0 : ZMod 63).val) *
        (primRoot 7) ^ ((fin7ToZMod7 m).val * (6 : ZMod 7).val) +
      (primRoot 63) ^ (j.val * (54 : ZMod 63).val) *
        (primRoot 7) ^ ((fin7ToZMod7 m).val * (5 : ZMod 7).val) := by
  have hne63 : primRoot 63 ≠ 0 := (isPrimitiveRoot_primRoot 63).ne_zero (by decide)
  have hp9 : (primRoot 63) ^ 9 = primRoot 7 := by
    rw [primRoot_def, primRoot_def, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [ghp882Mu_def]
  have hv27 : (27 : ZMod 63).val = 27 := by decide
  have hv54 : (54 : ZMod 63).val = 54 := by decide
  have hv0_63 : (0 : ZMod 63).val = 0 := by decide
  have hv0_7 : (0 : ZMod 7).val = 0 := by decide
  have h2 : (primRoot 63) ^ (-9 * (m.val : ℤ)) =
      (primRoot 7) ^ ((fin7ToZMod7 m).val * (6 : ZMod 7).val) := by
    rw [show (-9 * (m.val : ℤ) : ℤ) = (9 : ℤ) * (-(m.val : ℤ)) by ring, zpow_mul,
      show (9 : ℤ) = ((9 : ℕ) : ℤ) from rfl, zpow_natCast, hp9, primRoot_zpow_eq_pow_intCast 7,
      ← primRoot_pow_mul_zmod 7]
    congr 2; have hm : (m.val : ZMod 7) = fin7ToZMod7 m := rfl
    rw [show (6 : ZMod 7) = -1 by decide]; push_cast; rw [hm]; ring
  have h3 : (primRoot 63) ^ (54 * (j.val : ℤ) - 18 * (m.val : ℤ)) =
      (primRoot 63) ^ (j.val * (54 : ZMod 63).val) *
        (primRoot 7) ^ ((fin7ToZMod7 m).val * (5 : ZMod 7).val) := by
    rw [sub_eq_add_neg, zpow_add₀ hne63]
    congr 1
    · rw [hv54, mul_comm j.val 54, ← zpow_natCast]; push_cast; rfl
    · rw [show (-(18 * (m.val : ℤ)) : ℤ) = (9 : ℤ) * (-2 * (m.val : ℤ)) by ring, zpow_mul,
        show (9 : ℤ) = ((9 : ℕ) : ℤ) from rfl, zpow_natCast, hp9, primRoot_zpow_eq_pow_intCast 7,
        ← primRoot_pow_mul_zmod 7]
      congr 2; have hm : (m.val : ZMod 7) = fin7ToZMod7 m := rfl
      rw [show (5 : ZMod 7) = -2 by decide]; push_cast; rw [hm]; ring
  rw [h2, h3, hv27, hv0_63, hv0_7, mul_comm 27 j.val]; simp

private lemma fourierEvalPoly_ghp882B_eq_three_chars (j : ZMod 63) (m : Fin 7) :
    fourierEvalPoly ghp882B j =
      (primRoot 63) ^ (j.val * (0 : ZMod 63).val) *
        (primRoot 7) ^ ((fin7ToZMod7 m).val * (0 : ZMod 7).val) +
      (primRoot 63) ^ (j.val * (1 : ZMod 63).val) *
        (primRoot 7) ^ ((fin7ToZMod7 m).val * (0 : ZMod 7).val) +
      (primRoot 63) ^ (j.val * (6 : ZMod 63).val) *
        (primRoot 7) ^ ((fin7ToZMod7 m).val * (0 : ZMod 7).val) := by
  rw [ghp882B_def, fourierEvalPoly_gbPoly]
  have h01 : (0 : ZMod 63) ∉ ({1, 6} : Finset (ZMod 63)) := by decide
  have h16 : (1 : ZMod 63) ∉ ({6} : Finset (ZMod 63)) := by decide
  rw [Finset.sum_insert h01, Finset.sum_insert h16, Finset.sum_singleton]
  have hv0 : (0 : ZMod 7).val = 0 := by decide
  rw [hv0]; simp [add_assoc]

/-- Exact `k = 3` spectral moment `∑ j : ZMod 63, ∑ m : Fin 7, (|μ_{j, m}|² + |b(ω^j)|²)³ = 201096`
of the `[[882, 24, d]]` QC-GHP code, proved purely from character orthogonality. -/
theorem ghp882_spectral_trace_three :
    ∑ j : ZMod 63, ∑ m : Fin 7,
      (‖ghp882Mu j m‖ ^ 2 + ‖fourierEvalPoly ghp882B j‖ ^ 2) ^ 3 = 201096 := by
  let muW : Fin 7 → ℕ := fun i ↦ muWNat i.val
  let muU : Fin 7 → ZMod 63 := fun i ↦ (muUNat i.val : ZMod 63)
  let muV : Fin 7 → ZMod 7 := fun i ↦ (muVNat i.val : ZMod 7)
  let bU : Fin 7 → ZMod 63 := fun i ↦ (bUNat i.val : ZMod 63)
  let bV : Fin 7 → ZMod 7 := fun i ↦ (bVNat i.val : ZMod 7)
  have hmuW : (![3, 1, 1, 1, 1, 1, 1] : Fin 7 → ℕ) = muW := by funext i; fin_cases i <;> rfl
  have hmuU : (![0, (27 : ZMod 63) - 0, 0 - 27, 27 - 54, 54 - 27, 0 - 54, 54 - 0] :
      Fin 7 → ZMod 63) = muU := by funext i; fin_cases i <;> decide
  have hmuV : (![0, (0 : ZMod 7) - 6, 6 - 0, 0 - 5, 5 - 0, 6 - 5, 5 - 6] :
      Fin 7 → ZMod 7) = muV := by funext i; fin_cases i <;> decide
  have hbU : (![0, (0 : ZMod 63) - 1, 1 - 0, 0 - 6, 6 - 0, 1 - 6, 6 - 1] :
      Fin 7 → ZMod 63) = bU := by funext i; fin_cases i <;> decide
  have hbV : (![0, (0 : ZMod 7) - 0, 0 - 0, 0 - 0, 0 - 0, 0 - 0, 0 - 0] :
      Fin 7 → ZMod 7) = bV := by funext i; fin_cases i <;> decide
  have hcomplex : ((∑ j : ZMod 63, ∑ m : Fin 7,
      (‖ghp882Mu j m‖ ^ 2 + ‖fourierEvalPoly ghp882B j‖ ^ 2) ^ 3 : ℝ) : ℂ) = 201096 := by
    rw [Complex.ofReal_sum]; simp_rw [Complex.ofReal_sum]
    have hcube : ∀ (j : ZMod 63) (m : Fin 7),
        (((‖ghp882Mu j m‖ ^ 2 + ‖fourierEvalPoly ghp882B j‖ ^ 2) ^ 3 : ℝ) : ℂ) =
          evalChar7 muW muU muV j m * evalChar7 muW muU muV j m *
            evalChar7 muW muU muV j m +
          3 * (evalChar7 muW muU muV j m * evalChar7 muW muU muV j m *
            evalChar7 muW bU bV j m) +
          3 * (evalChar7 muW muU muV j m * evalChar7 muW bU bV j m *
            evalChar7 muW bU bV j m) +
          evalChar7 muW bU bV j m * evalChar7 muW bU bV j m *
            evalChar7 muW bU bV j m :=
      fun j m ↦ by
        rw [Complex.ofReal_pow, Complex.ofReal_add, ghp882Mu_eq_three_chars j m,
          fourierEvalPoly_ghp882B_eq_three_chars j m,
          norm_sq_three_chars 27 0 54 0 6 5 j m, norm_sq_three_chars 0 1 6 0 0 0 j m,
          hmuW, hmuU, hmuV, hbU, hbV]
        ring
    simp_rw [hcube, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [sum_mul_three_evalChar7 muW muW muW muU muU muU muV muV muV,
      sum_mul_three_evalChar7 muW muW muW muU muU bU muV muV bV,
      sum_mul_three_evalChar7 muW muW muW muU bU bU muV bV bV,
      sum_mul_three_evalChar7 muW muW muW bU bU bU bV bV bV,
      sum_fin7_eq_evalTripleSumNat, sum_fin7_eq_evalTripleSumNat,
      sum_fin7_eq_evalTripleSumNat, sum_fin7_eq_evalTripleSumNat]
    have h1 : evalTripleSumNat muWNat muWNat muWNat muUNat muUNat muUNat muVNat muVNat muVNat =
      41013 := by decide
    have h2 : evalTripleSumNat muWNat muWNat muWNat muUNat muUNat bUNat muVNat muVNat bVNat =
      19845 := by decide
    have h3 : evalTripleSumNat muWNat muWNat muWNat muUNat bUNat bUNat muVNat bVNat bVNat =
      19845 := by decide
    have h4 : evalTripleSumNat muWNat muWNat muWNat bUNat bUNat bUNat bVNat bVNat bVNat =
      41013 := by decide
    rw [h1, h2, h3, h4]; norm_num
  exact Complex.ofReal_injective hcomplex

/-- Cubic adjacency trace `tr(A_{VN}^3) = 58212` for the `[[882, 24, d]]` QC-GHP variable-node
graph. -/
theorem ghp882_trace_cube_variableNodeGraph :
    (((variableNodeGraph (tannerGraph (qcGhpHX ghp882H1 ghp882B))).adjMatrix ℝ) ^ 3).trace =
      58212 := by
  rw [trace_cube_variableNodeGraph_tannerGraph
      isBiregular_tannerGraph_ghp882HX.degree_inl ghp882_six_le_egirth,
    ghp882_spectral_trace 3, ghp882_spectral_trace_three,
    ghp882_spectral_trace 2, ghp882_spectral_trace_two, ghp882_spectral_trace_one]
  have hcard : Fintype.card ((Fin 7 × ZMod 63) ⊕ (Fin 7 × ZMod 63)) = 882 := by simp [ZMod.card]
  rw [hcard]; norm_num

/-- Single-check triangle count `441 * binom(6, 3) = 8820` for the `[[882, 24, d]]` QC-GHP code. -/
theorem ghp882_sum_choose_three_degree_inr :
    ∑ c : Fin 7 × ZMod 63,
      ((tannerGraph (qcGhpHX ghp882H1 ghp882B)).degree (.inr c)).choose 3 = 8820 := by
  rw [qcGhp_sum_choose_three_biregular isBiregular_tannerGraph_ghp882HX]; decide

/-- Total triangle count `#K_3(G_X^{VN}) = 9702` in the `[[882, 24, d]]` variable-node graph. -/
theorem ghp882_card_cliqueFinset_three_variableNodeGraph :
    ((variableNodeGraph (tannerGraph (qcGhpHX ghp882H1 ghp882B))).cliqueFinset 3).card = 9702 := by
  have htr := SimpleGraph.trace_adjMatrix_cube_eq_six_mul_cycleCount
    (variableNodeGraph (tannerGraph (qcGhpHX ghp882H1 ghp882B)))
  rw [SimpleGraph.cycleCount_three_eq_card_cliqueFinset_three,
    ghp882_trace_cube_variableNodeGraph] at htr
  exact_mod_cast (by linarith :
    (((variableNodeGraph (tannerGraph (qcGhpHX ghp882H1 ghp882B))).cliqueFinset 3).card : ℝ) =
      9702)

/-- Exact simple `6`-cycle count `cycleCount 6 = 882` for the `[[882, 24, d]]` QC-GHP code. -/
theorem ghp882_cycleCount_six :
    (tannerGraph (qcGhpHX ghp882H1 ghp882B)).cycleCount 6 = 882 := by
  have h := card_cliqueFinset_three_variableNodeGraph
    (isBipartiteWith_tannerGraph (qcGhpHX ghp882H1 ghp882B)) ghp882_six_le_egirth
  rw [ghp882_card_cliqueFinset_three_variableNodeGraph,
    ghp882_sum_choose_three_degree_inr] at h
  omega

/-- Exact elementary `(3, 3)`-absorbing-set count `= 882` for the `[[882, 24, d]]` QC-GHP code. -/
theorem ghp882_card_elementaryAbsorbingSet_three_three :
    (Finset.univ.filter fun A : Finset ((Fin 7 × ZMod 63) ⊕ (Fin 7 × ZMod 63)) ↦
      IsElementaryAbsorbingSet (tannerGraph (qcGhpHX ghp882H1 ghp882B)) 3 3 A).card = 882 := by
  rw [qcGhp_card_elementaryAbsorbingSet_three_three ghp882H1 ghp882B
    isBiregular_tannerGraph_ghp882HX.degree_inl ghp882_six_le_egirth, ghp882_cycleCount_six]

end GHP882AbsorbingCount

end Papers.arxiv_2607_13666
