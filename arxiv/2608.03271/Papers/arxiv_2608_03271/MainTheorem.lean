module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leyou Xu, Bo Zhou, "Proving a conjecture
   concerning chromatic number, size and least eigenvalue", arXiv:2608.03271,
   https://arxiv.org/abs/2608.03271. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_03271.AlgebraicReduction
public import Papers.arxiv_2608_03271.CliqueCase
public import Papers.arxiv_2608_03271.Defs
public import Papers.arxiv_2608_03271.NonCliqueLarge
public import Papers.arxiv_2608_03271.NonCliqueThree
public import Papers.arxiv_2608_03271.Preliminaries

import PaperLib.Combinatorics.SmallUnitDistance.MoserSpindle
import Mathlib.Basic.Real.Basic

/-!
# Main Theorem for `arXiv:2608.03271`

This module assembles the full proof of Conjecture 1 and Theorem 1 from `proofte.tex`
(`arXiv:2608.03271`), together
with concrete non-vacuity and sharpness witnesses on nontrivial finite simple graphs.

## Main declarations

- `Papers.arxiv_2608_03271.theorem_one`: for every finite simple graph `G` with
  at least one edge, `tangElphickBound G` holds and `tangElphickEq G ↔ isExtremalGraph G`.
- `Papers.arxiv_2608_03271.conjecture_one`: the Tang--Elphick
  spectral-chromatic inequality `tangElphickBound G` for every nonempty finite simple graph `G`.
- `Papers.arxiv_2608_03271.witness_completeGraph_three_sum_bot`,
  `Papers.arxiv_2608_03271.witness_completeBipartiteGraph_two_three_sum_bot`,
  `Papers.arxiv_2608_03271.witness_cycleGraph_five_sum_bot`,
  `Papers.arxiv_2608_03271.witness_moserSpindle`: concrete non-degenerate equality and strict
  inequality witnesses.

## Source correspondence

Corresponds to `proofte.tex` (`arXiv:2608.03271`):
- `\label{con,eq:main}`: `conjecture_one`.
- `\label{X}`: `theorem_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_03271

section MainTheorems

/-- **Theorem 1**: for every finite simple graph `G` with at least one edge, the
Tang--Elphick inequality `tangElphickBound G` holds, and equality `tangElphickEq G` holds if and
only if `G` is extremal (`K_χ ⊔ (n - χ)K₁`, or `χ = 2` and `K_{a,b} ⊔ (n - a - b)K₁` for some
`a, b ≥ 1`). -/
theorem theorem_one {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hne : G.edgeFinset.Nonempty) :
    tangElphickBound G ∧ (tangElphickEq G ↔ isExtremalGraph G) := by
  obtain ⟨hchi2, _, _, _, _, _, _⟩ := enclosure_of_edgeFinset_nonempty hne
  rcases eq_or_lt_of_le hchi2 with hχ2 | hχ3
  · exact ⟨tangElphickBound_of_chromaticNumber_eq_two hne hχ2.symm,
      tangElphickEq_iff_of_chromaticNumber_eq_two hne hχ2.symm⟩
  · have hω_le : G.cliqueNum ≤ G.chromaticNumber.toNat := cliqueNum_le_chromaticNumber_toNat G
    rcases eq_or_lt_of_le hω_le with hω_eq | hω_lt
    · obtain ⟨hle_sq, heq_iff⟩ := clique_case_bound_and_eq G hχ3 hω_eq
      refine ⟨(tangElphickBound_iff_leastAdjEigenvalue_sq_le_upperEigenSqBound hne hχ3).mpr
        hle_sq, ?_⟩
      rw [tangElphickEq_iff_leastAdjEigenvalue_sq_eq_upperEigenSqBound hne hχ3, heq_iff,
        isExtremalGraph_iff]
      refine ⟨fun h ↦ Or.inl h, ?_⟩
      rintro (h | ⟨h2, _⟩)
      · exact h
      · omega
    · have hlt_sq : G.leastAdjEigenvalue ^ 2 <
          upperEigenSqBound G.chromaticNumber.toNat
            ((G.edgeFinset.card - G.chromaticNumber.toNat.choose 2 : ℕ) : ℝ) := by
        rcases eq_or_lt_of_le (show 3 ≤ G.chromaticNumber.toNat by omega) with hχ3_eq | hχ4
        · rw [← hχ3_eq]
          exact nonClique_three_bound G hχ3_eq.symm (hχ3_eq ▸ hω_lt)
        · exact nonClique_four_le_bound G hχ4 hω_lt
      refine ⟨(tangElphickBound_iff_leastAdjEigenvalue_sq_le_upperEigenSqBound hne hχ3).mpr
        hlt_sq.le, ?_⟩
      rw [tangElphickEq_iff_leastAdjEigenvalue_sq_eq_upperEigenSqBound hne hχ3, isExtremalGraph_iff]
      refine ⟨fun heq ↦ absurd heq hlt_sq.ne, ?_⟩
      rintro (⟨_, hiso⟩ | ⟨h2, _⟩)
      · obtain ⟨_, _, _, _, htang⟩ := completeGraph_sum_bot_upperEigenSqBound hχ3 hiso
        have heq := (tangElphickEq_iff_leastAdjEigenvalue_sq_eq_upperEigenSqBound hne hχ3).mp htang
        exact absurd heq hlt_sq.ne
      · omega

/-- **Conjecture 1**: for every finite simple graph `G` with at least one
edge, `tangElphickBound G` holds. -/
theorem conjecture_one {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hne : G.edgeFinset.Nonempty) :
    tangElphickBound G :=
  (theorem_one G hne).1

end MainTheorems

section Witnesses

/-- Extremal equality witness (`χ = 3`): `K₃ ⊔ K₁` satisfies Theorem 1 with exact equality
`tangElphickEq` and `isExtremalGraph`. -/
theorem witness_completeGraph_three_sum_bot :
    let G := SimpleGraph.completeGraph (Fin 3) ⊕g (⊥ : SimpleGraph (Fin 1))
    G.edgeFinset.Nonempty ∧ tangElphickBound G ∧ tangElphickEq G ∧ isExtremalGraph G := by
  classical
  let G := SimpleGraph.completeGraph (Fin 3) ⊕g (⊥ : SimpleGraph (Fin 1))
  have hne : G.edgeFinset.Nonempty := ⟨s(.inl 0, .inl 1), by
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.sum_adj]
    simp⟩
  have hthm := theorem_one G hne
  have heq : tangElphickEq G := tangElphickEq_completeGraph_sum_bot (by decide) 1
  exact ⟨hne, hthm.1, heq, hthm.2.mp heq⟩

/-- Extremal equality witness (`χ = 2`): `K_{2,3} ⊔ K₁` satisfies Theorem 1 with exact equality
`tangElphickEq` and `isExtremalGraph`. -/
theorem witness_completeBipartiteGraph_two_three_sum_bot :
    let G := completeBipartiteGraph (Fin 2) (Fin 3) ⊕g (⊥ : SimpleGraph (Fin 1))
    let _ := Classical.decRel G.Adj
    G.edgeFinset.Nonempty ∧ tangElphickBound G ∧ tangElphickEq G ∧ isExtremalGraph G := by
  dsimp only
  let G := completeBipartiteGraph (Fin 2) (Fin 3) ⊕g (⊥ : SimpleGraph (Fin 1))
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  have hne : G.edgeFinset.Nonempty :=
    edgeFinset_nonempty_completeBipartiteGraph_sum_bot (by decide) (by decide) 1
  have hthm := theorem_one G hne
  have heq : tangElphickEq G :=
    tangElphickEq_completeBipartiteGraph_sum_bot (by decide) (by decide) 1
  exact ⟨hne, hthm.1, heq, hthm.2.mp heq⟩

private lemma chromaticNumber_cycleGraph_five_sum_bot :
    (SimpleGraph.cycleGraph 5 ⊕g (⊥ : SimpleGraph (Fin 1))).chromaticNumber.toNat = 3 := by
  let G := SimpleGraph.cycleGraph 5 ⊕g (⊥ : SimpleGraph (Fin 1))
  have hcol3 : G.Colorable 3 := by
    let f : Fin 5 ⊕ Fin 1 → Fin 3 := Sum.elim ![0, 1, 0, 1, 2] (fun _ ↦ 0)
    refine ⟨SimpleGraph.Coloring.mk f ?_⟩
    rintro (a | a) (b | b) hab
    · have : ∀ i j : Fin 5, (SimpleGraph.cycleGraph 5).Adj i j →
          (![0, 1, 0, 1, 2] : Fin 5 → Fin 3) i ≠ ![0, 1, 0, 1, 2] j := by decide
      exact this a b hab
    · simp [G, SimpleGraph.sum_adj] at hab
    · simp [G, SimpleGraph.sum_adj] at hab
    · simp [G, SimpleGraph.sum_adj] at hab
  have hle3 : G.chromaticNumber ≤ (3 : ℕ∞) := hcol3.chromaticNumber_le
  have h3 : (3 : ℕ∞) ≤ G.chromaticNumber := by
    have hnot2 : ¬ G.Colorable 2 := by
      rintro ⟨c⟩
      have h01 : c (.inl 0) ≠ c (.inl 1) := c.valid (by decide)
      have h12 : c (.inl 1) ≠ c (.inl 2) := c.valid (by decide)
      have h23 : c (.inl 2) ≠ c (.inl 3) := c.valid (by decide)
      have h34 : c (.inl 3) ≠ c (.inl 4) := c.valid (by decide)
      have h40 : c (.inl 4) ≠ c (.inl 0) := c.valid (by decide)
      omega
    by_contra! hlt
    have hlt_nat : G.chromaticNumber.toNat < 3 := by
      rw [← chromaticNumber_eq_cast_toNat G] at hlt
      exact_mod_cast hlt
    have hle2 : G.chromaticNumber ≤ (2 : ℕ∞) := by
      rw [← chromaticNumber_eq_cast_toNat G]
      exact_mod_cast (show G.chromaticNumber.toNat ≤ 2 by omega)
    exact hnot2 (G.chromaticNumber_le_iff_colorable.mp hle2)
  have heq : G.chromaticNumber = (3 : ℕ∞) := le_antisymm hle3 h3
  rw [heq]
  rfl

/-- Strict non-clique `χ = 3` witness: `C₅ ⊔ K₁` satisfies `tangElphickBound` strictly
(`¬ tangElphickEq` and `¬ isExtremalGraph`). -/
theorem witness_cycleGraph_five_sum_bot :
    let G := SimpleGraph.cycleGraph 5 ⊕g (⊥ : SimpleGraph (Fin 1))
    G.edgeFinset.Nonempty ∧ tangElphickBound G ∧ ¬ tangElphickEq G ∧ ¬ isExtremalGraph G := by
  classical
  let G := SimpleGraph.cycleGraph 5 ⊕g (⊥ : SimpleGraph (Fin 1))
  have hne : G.edgeFinset.Nonempty := ⟨s(.inl 0, .inl 1), by
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.sum_adj]
    decide⟩
  have hχ : G.chromaticNumber.toNat = 3 := chromaticNumber_cycleGraph_five_sum_bot
  have hω : G.cliqueNum < 3 := by
    by_contra! hle
    obtain ⟨C, hC⟩ := G.exists_isNClique_cliqueNum
    obtain ⟨T, hTC, hTcard⟩ := Finset.exists_subset_card_eq (hC.card_eq.symm ▸ hle)
    have hTcl := hC.isClique.subset hTC
    have hsub : ∀ x ∈ T, ∃ i : Fin 5, x = .inl i := fun x hx ↦ by
      rcases x with i | j
      · exact ⟨i, rfl⟩
      · obtain ⟨y, hy, hyne⟩ := Finset.exists_mem_ne (by omega : 1 < T.card) (.inr j)
        have hadj := hTcl hx hy hyne.symm
        rcases y with k | k <;> simp [G, SimpleGraph.sum_adj] at hadj
    have hno_tri : ∀ a b c : Fin 5, a ≠ b → a ≠ c → b ≠ c →
        ¬ ((SimpleGraph.cycleGraph 5).Adj a b ∧ (SimpleGraph.cycleGraph 5).Adj a c ∧
          (SimpleGraph.cycleGraph 5).Adj b c) := by decide
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hTcard
    obtain ⟨ia, rfl⟩ := hsub a (by simp)
    obtain ⟨ib, rfl⟩ := hsub b (by simp)
    obtain ⟨ic, rfl⟩ := hsub c (by simp)
    exact hno_tri ia ib ic (fun h ↦ hab (congrArg Sum.inl h))
      (fun h ↦ hac (congrArg Sum.inl h)) (fun h ↦ hbc (congrArg Sum.inl h))
      ⟨by simpa [G, SimpleGraph.sum_adj] using hTcl (by simp) (by simp) hab,
       by simpa [G, SimpleGraph.sum_adj] using hTcl (by simp) (by simp) hac,
       by simpa [G, SimpleGraph.sum_adj] using hTcl (by simp) (by simp) hbc⟩
  have hlt := nonClique_three_bound G hχ hω
  have hthm := theorem_one G hne
  have hnot_eq : ¬ tangElphickEq G := by
    rw [tangElphickEq_iff_leastAdjEigenvalue_sq_eq_upperEigenSqBound hne (by omega), hχ]
    exact hlt.ne
  exact ⟨hne, hthm.1, hnot_eq, mt hthm.2.mpr hnot_eq⟩

/-- Strict non-clique `χ = 4` witness: `SimpleGraph.moserSpindle` satisfies `tangElphickBound`
strictly (`¬ tangElphickEq` and `¬ isExtremalGraph`). -/
theorem witness_moserSpindle :
    SimpleGraph.moserSpindle.edgeFinset.Nonempty ∧
      tangElphickBound SimpleGraph.moserSpindle ∧
      ¬ tangElphickEq SimpleGraph.moserSpindle ∧
      ¬ isExtremalGraph SimpleGraph.moserSpindle := by
  have hne : SimpleGraph.moserSpindle.edgeFinset.Nonempty := Finset.card_pos.mp (by
    rw [SimpleGraph.card_edgeFinset_moserSpindle]; decide)
  have hχ : SimpleGraph.moserSpindle.chromaticNumber.toNat = 4 := by
    rw [SimpleGraph.chromaticNumber_moserSpindle]; rfl
  have hω : SimpleGraph.moserSpindle.cliqueNum < 4 := by
    by_contra! hle
    obtain ⟨C, hC⟩ := SimpleGraph.moserSpindle.exists_isNClique_cliqueNum
    obtain ⟨T, hTC, hT4⟩ := Finset.exists_subset_card_eq (hC.card_eq.symm ▸ hle)
    exact SimpleGraph.cliqueFree_four_moserSpindle T ⟨hC.isClique.subset hTC, hT4⟩
  have hlt := nonClique_four_le_bound SimpleGraph.moserSpindle (by omega) (hχ ▸ hω)
  have hthm := theorem_one SimpleGraph.moserSpindle hne
  have hnot_eq : ¬ tangElphickEq SimpleGraph.moserSpindle := by
    rw [tangElphickEq_iff_leastAdjEigenvalue_sq_eq_upperEigenSqBound hne (by omega)]
    exact hlt.ne
  exact ⟨hne, hthm.1, hnot_eq, mt hthm.2.mpr hnot_eq⟩

end Witnesses

end Papers.arxiv_2608_03271
