module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angshuman R. Goswami, Mahmood K. Shihab,
   "Some Stability Results on Graphs", arXiv:2602.03880 (v1), https://arxiv.org/abs/2602.03880v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_03880.ConvexStability
public import Papers.arxiv_2602_03880.Defs
public import Papers.arxiv_2602_03880.MonotoneSubadditive

/-!
# Main Theorems and Non-Vacuity Witnesses (`arXiv:2602.03880v1`)

This module collects the main Hyers--Ulam-type stability theorems of Goswami and Shihab
(`arXiv:2602.03880v1`) for approximately monotone, approximately subadditive, and approximately
convex weighted graphs, together with non-vacuity examples on the three-vertex path graph.

## Main declarations

- `proposition_1_1`: Proposition 1.1, equivalence between `ε`-approximate
  monotonicity and uniform approximation within `ε / 2` by a positive monotone weight.
- `theorem_1_2`: Theorem 1.2, existence of a positive subadditive weight within
  strictly less than `ε` (in fact `≤ ε / 2`) of any `ε`-approximately subadditive non-negative
  weight, alongside the subadditive minorant bound `≤ ε`.
- `theorem_1_3`: Theorem 1.3, existence of a non-negative convex weight `wHat`
  satisfying `inf_{K ∈ ℋ} w(K) - ε / 2 ≤ wHat(H) ≤ w(H) + ε / 2` for every `H ∈ ℋ`.
- `pathThreeGraph`, `pathThreeStepWeight`: concrete non-degenerate weighted graph on three
  vertices verifying joint satisfiability of the hypotheses and non-triviality of the stability
  bounds.

## Source correspondence

- Proposition 1.1 (`\label{Pp}`, `Ulam_Graph__1_.tex` lines 156--189): `proposition_1_1`.
- Theorem 1.2 (`\label{Tq}`, lines 201--268): `theorem_1_2`.
- Theorem 1.3 (`\label{Tr}`, lines 287--373): `theorem_1_3`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_03880

open SimpleGraph
open scoped Papers.arxiv_2602_03880

section HeadlineTheorems

variable {V : Type*} [Nonempty V] {G : SimpleGraph V}

/-- **Proposition 1.1**: for `0 < ε` and a non-negative weight `w` on the
non-empty subgraphs of `G`, `w` is `ε`-approximately monotone if and only if there exists a
strictly positive monotone weight `w'` satisfying `weightSupNorm (w - w') ≤ ε / 2`. -/
theorem proposition_1_1 {w : NonemptySubgraph G → ℝ} (hw : IsNonnegWeight w)
    {ε : ℝ} (hε : 0 < ε) :
    IsApproxMonotone w ε ↔
      ∃ w' : NonemptySubgraph G → ℝ,
        IsPosWeight w' ∧ IsMonotoneWeight w' ∧
          (∀ H : NonemptySubgraph G, |w H - w' H| ≤ ε / 2) ∧
          weightSupNorm (fun H ↦ w H - w' H) ≤ ε / 2 :=
  exists_monotone_close_iff_isApproxMonotone hw hε

/-- **Theorem 1.2**: for `0 < ε` and an `ε`-approximately subadditive
non-negative weight `w` on `G`, there exists a strictly positive subadditive weight `wBar`
satisfying `weightSupNorm (w - wBar) < ε` (in fact `|w(H) - wBar(H)| ≤ ε / 2` for all `H`). -/
theorem theorem_1_2 {w : NonemptySubgraph G → ℝ} (hw : IsNonnegWeight w)
    {ε : ℝ} (happrox : IsApproxSubadditive w ε) (hε : 0 < ε) :
    ∃ wBar : NonemptySubgraph G → ℝ,
      IsPosWeight wBar ∧ IsSubadditiveWeight wBar ∧
        (∀ H : NonemptySubgraph G, |w H - wBar H| ≤ ε / 2) ∧
        weightSupNorm (fun H ↦ w H - wBar H) < ε :=
  exists_subadditive_strict_close hw happrox hε

/-- **Theorem 1.3**: for `0 ≤ ε` and an `ε`-approximately convex non-negative
weight `w` on `G`, there exists a non-negative convex weight `wHat` satisfying
`inf_{K ∈ ℋ} w(K) - ε / 2 ≤ wHat(H) ≤ w(H) + ε / 2` for all `H ∈ ℋ`. -/
theorem theorem_1_3 {w : NonemptySubgraph G → ℝ} (hw : IsNonnegWeight w)
    {ε : ℝ} (hε : 0 ≤ ε) (happrox : IsApproxConvex w ε) :
    ∃ wHat : NonemptySubgraph G → ℝ,
      IsNonnegWeight wHat ∧ IsConvexWeight wHat ∧
        ∀ H : NonemptySubgraph G,
          sInf (Set.range w) - ε / 2 ≤ wHat H ∧ wHat H ≤ w H + ε / 2 :=
  exists_convex_close_of_isApproxConvex hw hε happrox

end HeadlineTheorems

section NonVacuity

/-- The path graph $P_3$ on three vertices `0 — 1 — 2`. -/
def pathThreeGraph : SimpleGraph (Fin 3) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

private lemma pathThree_adj_01 : pathThreeGraph.Adj 0 1 := by
  unfold pathThreeGraph
  simp

private lemma pathThree_adj_12 : pathThreeGraph.Adj 1 2 := by
  unfold pathThreeGraph
  simp

/-- A non-degenerate positive weight on `NonemptySubgraph pathThreeGraph` taking value `3` on
the full graph `P_3` and `1` on every proper non-empty subgraph. -/
noncomputable def pathThreeStepWeight (H : NonemptySubgraph pathThreeGraph) : ℝ := by
  classical
  exact if H = NonemptySubgraph.top pathThreeGraph then 3 else 1

private lemma pathThreeStepWeight_eq_three_or_one (H : NonemptySubgraph pathThreeGraph) :
    pathThreeStepWeight H = 3 ∨ pathThreeStepWeight H = 1 := by
  unfold pathThreeStepWeight
  split_ifs <;> simp

private lemma one_le_pathThreeStepWeight (H : NonemptySubgraph pathThreeGraph) :
    1 ≤ pathThreeStepWeight H := by
  rcases pathThreeStepWeight_eq_three_or_one H with h | h <;> linarith

private lemma pathThreeStepWeight_le_three (H : NonemptySubgraph pathThreeGraph) :
    pathThreeStepWeight H ≤ 3 := by
  rcases pathThreeStepWeight_eq_three_or_one H with h | h <;> linarith

/-- `pathThreeStepWeight` is strictly positive on every non-empty subgraph of `P_3`. -/
theorem pathThreeStepWeight_pos : IsPosWeight pathThreeStepWeight := by
  rw [isPosWeight_iff]
  intro H
  linarith [one_le_pathThreeStepWeight H]

/-- `pathThreeStepWeight` is not exact subadditive on `P_3`, witnessed by decomposing `P_3` into
its two edges `0 — 1` and `1 — 2`. -/
theorem not_isSubadditiveWeight_pathThreeStepWeight :
    ¬ IsSubadditiveWeight pathThreeStepWeight := by
  intro hsub
  let E₁ : NonemptySubgraph pathThreeGraph :=
    ⟨pathThreeGraph.subgraphOfAdj pathThree_adj_01, ⟨0, by simp⟩⟩
  let E₂ : NonemptySubgraph pathThreeGraph :=
    ⟨pathThreeGraph.subgraphOfAdj pathThree_adj_12, ⟨1, by simp⟩⟩
  have hsup : E₁.sup E₂ = NonemptySubgraph.top pathThreeGraph := by
    refine Subtype.ext (Subgraph.ext ?_ ?_)
    · ext v
      fin_cases v <;> simp [E₁, E₂]
    · ext u v
      simp only [NonemptySubgraph.val_sup, NonemptySubgraph.val_top, Subgraph.sup_adj,
        Subgraph.top_adj, SimpleGraph.subgraphOfAdj_adj, E₁, E₂]
      fin_cases u <;> fin_cases v <;>
        simp [pathThreeGraph, Sym2.rel_iff']
  have hE₁_ne : E₁ ≠ NonemptySubgraph.top pathThreeGraph := by
    intro h
    have hv : (2 : Fin 3) ∈ E₁.1.verts := by
      rw [h]
      simp
    simp [E₁] at hv
  have hE₂_ne : E₂ ≠ NonemptySubgraph.top pathThreeGraph := by
    intro h
    have hv : (0 : Fin 3) ∈ E₂.1.verts := by
      rw [h]
      simp
    simp [E₂] at hv
  have hw_top : pathThreeStepWeight (E₁.sup E₂) = 3 := by
    rw [hsup]
    unfold pathThreeStepWeight
    simp
  have hw_E₁ : pathThreeStepWeight E₁ = 1 := by
    unfold pathThreeStepWeight
    simp [hE₁_ne]
  have hw_E₂ : pathThreeStepWeight E₂ = 1 := by
    unfold pathThreeStepWeight
    simp [hE₂_ne]
  have hle := hsub.sup_le E₁ E₂
  linarith

/-- `pathThreeStepWeight` jointly satisfies `IsApproxMonotone _ 2`, `IsApproxSubadditive _ 1`,
and `IsApproxConvex _ 4` on `pathThreeGraph`. -/
theorem pathThreeStepWeight_joint_approx :
    IsPosWeight pathThreeStepWeight ∧
      IsApproxMonotone pathThreeStepWeight 2 ∧
      IsApproxSubadditive pathThreeStepWeight 1 ∧
      IsApproxConvex pathThreeStepWeight 4 := by
  refine ⟨pathThreeStepWeight_pos, ?_, ?_, ?_⟩
  · rw [isApproxMonotone_iff]
    intro H H' _
    linarith [pathThreeStepWeight_le_three H, one_le_pathThreeStepWeight H']
  · rw [isApproxSubadditive_iff]
    intro n F
    cases n with
    | zero =>
      simp
    | succ m =>
      have hsum : (2 : ℝ) ≤ ∑ i : Fin (m + 2), pathThreeStepWeight (F i) := by
        have h1 : ∑ _i : Fin (m + 2), (1 : ℝ) ≤ ∑ i : Fin (m + 2), pathThreeStepWeight (F i) :=
          Finset.sum_le_sum fun i _ ↦ one_le_pathThreeStepWeight (F i)
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_one] at h1
        have hm : (2 : ℝ) ≤ (m + 2 : ℕ) := by exact_mod_cast (by omega : 2 ≤ m + 2)
        linarith
      linarith [pathThreeStepWeight_le_three (NonemptySubgraph.iSup F)]
  · rw [isApproxConvex_iff]
    intro H₁ H H₂ _ _
    linarith [pathThreeStepWeight_le_three H,
      one_le_pathThreeStepWeight H₁, one_le_pathThreeStepWeight H₂]

end NonVacuity

end Papers.arxiv_2602_03880
