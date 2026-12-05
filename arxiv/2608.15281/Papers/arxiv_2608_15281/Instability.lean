module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prateek R. Srivastava, "A Ten-Vertex
   Counterexample to a Conjecture on Unstable Graphs", arXiv:2608.15281,
   https://arxiv.org/abs/2608.15281. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_15281.Defs

import Mathlib.Tactic.FinCases

/-!
# Twin-Freeness, Connectedness, Nonbipartiteness, and Instability of the Ten-Vertex Graph

Formalizes the first half of Section 2 of `arXiv:2608.15281`:

1. Pairwise distinctness of the ten open neighborhoods `N(v)` (`tenVertexGraph.IsTwinFree`).
2. Connectedness of `tenVertexGraph` (`tenVertexGraph.Connected`).
3. Nonbipartiteness via the explicit `5`-cycle `1, 2, 4, 5, 10, 1` (`0 → 1 → 3 → 4 → 9 → 0` in
   `0`-based indexing).
4. Verification of `β(N(v)) = N(α(v))` in all ten cases for `α = (1 6)` and `β = (2 3)`,
   establishing that `(alphaPerm, betaPerm)` is a nontrivial two-fold automorphism, that the
   induced automorphism of `tenVertexGraph.bipartiteDoubleCover` lies outside
   `tenVertexGraph.canonicalDoubleCoverAut`, and hence that `tenVertexGraph` (and its `{1, ..., 10}`
   counterpart `tenVertexGraphIcc`) is nontrivially unstable.

## Main declarations

- `Papers.arxiv_2608_15281.neighborFinset_injective_tenVertexGraph`
- `Papers.arxiv_2608_15281.isTwinFree_tenVertexGraph`
- `Papers.arxiv_2608_15281.connected_tenVertexGraph`,
  `Papers.arxiv_2608_15281.connected_tenVertexGraphIcc`
- `Papers.arxiv_2608_15281.fiveCycleWalk`,
  `Papers.arxiv_2608_15281.fiveCycleWalk_isCycle`,
  `Papers.arxiv_2608_15281.fiveCycleWalk_length`
- `Papers.arxiv_2608_15281.not_isBipartite_tenVertexGraph`
- `Papers.arxiv_2608_15281.betaPerm_image_neighborFinset_tenVertexGraph`,
  `Papers.arxiv_2608_15281.betaPerm_image_neighborSet_tenVertexGraph`
- `Papers.arxiv_2608_15281.isDoubleCoverPairAut_alphaPerm_betaPerm`,
  `Papers.arxiv_2608_15281.alphaPerm_ne_betaPerm`
- `Papers.arxiv_2608_15281.tenVertexDoubleCoverAut`,
  `Papers.arxiv_2608_15281.tenVertexDoubleCoverAut_notMem_canonicalDoubleCoverAut`
- `Papers.arxiv_2608_15281.not_isStable_tenVertexGraph`
- `Papers.arxiv_2608_15281.isNontriviallyUnstable_tenVertexGraph`,
  `Papers.arxiv_2608_15281.isNontriviallyUnstable_tenVertexGraphIcc`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2608.15281`), Section 2,
lines 67–96: open-neighborhood distinctness, connectedness, the `5`-cycle `1, 2, 4, 5, 10, 1`,
verification of `\eqref{eq:tf}` for `α = (1 6)` and `β = (2 3)`, and canonical double cover
instability.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_15281

open Finset Function SimpleGraph

/-! ### 1. Twin-Freeness, Connectedness, and Nonbipartiteness -/

/-- The ten open neighborhoods of `tenVertexGraph` are pairwise distinct. -/
theorem neighborFinset_injective_tenVertexGraph :
    Function.Injective (fun v : Fin 10 ↦ tenVertexGraph.neighborFinset v) := by
  have h : ∀ u v : Fin 10,
      tenVertexGraph.neighborFinset u = tenVertexGraph.neighborFinset v → u = v := by
    decide
  exact fun _ _ heq ↦ h _ _ heq

/-- `tenVertexGraph` is twin-free (vertex-determining). -/
theorem isTwinFree_tenVertexGraph : tenVertexGraph.IsTwinFree :=
  (SimpleGraph.isTwinFree_iff).mpr fun _ _ huv ↦
    neighborFinset_injective_tenVertexGraph
      (Finset.ext fun w ↦ by simpa [mem_neighborFinset] using Set.ext_iff.mp huv w)

/-- `tenVertexGraph` is connected. -/
theorem connected_tenVertexGraph : tenVertexGraph.Connected := by
  have h01 : tenVertexGraph.Reachable 0 1 := Adj.reachable (by decide)
  have h09 : tenVertexGraph.Reachable 0 9 := Adj.reachable (by decide)
  have h13 : tenVertexGraph.Reachable 1 3 := Adj.reachable (by decide)
  have h32 : tenVertexGraph.Reachable 3 2 := Adj.reachable (by decide)
  have h34 : tenVertexGraph.Reachable 3 4 := Adj.reachable (by decide)
  have h46 : tenVertexGraph.Reachable 4 6 := Adj.reachable (by decide)
  have h68 : tenVertexGraph.Reachable 6 8 := Adj.reachable (by decide)
  have h95 : tenVertexGraph.Reachable 9 5 := Adj.reachable (by decide)
  have h97 : tenVertexGraph.Reachable 9 7 := Adj.reachable (by decide)
  have hreach : ∀ v : Fin 10, tenVertexGraph.Reachable 0 v := fun v ↦ by
    fin_cases v
    · exact Reachable.refl 0
    · exact h01
    · exact (h01.trans h13).trans h32
    · exact h01.trans h13
    · exact (h01.trans h13).trans h34
    · exact h09.trans h95
    · exact ((h01.trans h13).trans h34).trans h46
    · exact h09.trans h97
    · exact (((h01.trans h13).trans h34).trans h46).trans h68
    · exact h09
  exact ⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩

/-- `tenVertexGraphIcc` on `{1, ..., 10}` is connected. -/
theorem connected_tenVertexGraphIcc : tenVertexGraphIcc.Connected :=
  tenVertexGraphIsoIcc.connected_iff.mp connected_tenVertexGraph

/-- The explicit `5`-cycle `1, 2, 4, 5, 10, 1` (`0 → 1 → 3 → 4 → 9 → 0`) in `tenVertexGraph`. -/
def fiveCycleWalk : tenVertexGraph.Walk 0 0 :=
  Walk.cons (by decide : tenVertexGraph.Adj 0 1)
    (Walk.cons (by decide : tenVertexGraph.Adj 1 3)
      (Walk.cons (by decide : tenVertexGraph.Adj 3 4)
        (Walk.cons (by decide : tenVertexGraph.Adj 4 9)
          (Walk.cons (by decide : tenVertexGraph.Adj 9 0) Walk.nil))))

@[simp]
theorem fiveCycleWalk_length : fiveCycleWalk.length = 5 := by rfl

/-- The walk `fiveCycleWalk` is a simple cycle. -/
theorem fiveCycleWalk_isCycle : fiveCycleWalk.IsCycle :=
  (Walk.cons_isCycle_iff _ _).mpr ⟨Walk.IsPath.mk' (by decide), by decide⟩

/-- `tenVertexGraph` is nonbipartite, witnessed by the odd cycle `fiveCycleWalk` of length `5`. -/
theorem not_isBipartite_tenVertexGraph : ¬ tenVertexGraph.IsBipartite := by
  rintro ⟨c⟩
  have hc2 := tenVertexGraph.recolorOfEquiv finTwoEquiv c
  have hodd : Odd fiveCycleWalk.length := by rw [fiveCycleWalk_length]; decide
  simpa using (hc2.odd_length_iff_not_congr fiveCycleWalk).mp hodd

/-! ### 2. Two-Fold Automorphism and Canonical Double Cover Instability -/

/-- Direct verification in all ten cases that `β(N(v)) = N(α(v))` for every vertex `v : Fin 10`. -/
theorem betaPerm_image_neighborFinset_tenVertexGraph (v : Fin 10) :
    (tenVertexGraph.neighborFinset v).image betaPerm =
      tenVertexGraph.neighborFinset (alphaPerm v) := by
  fin_cases v <;> decide

/-- `(alphaPerm, betaPerm)` is a two-fold automorphism of `tenVertexGraph`. -/
theorem isDoubleCoverPairAut_alphaPerm_betaPerm :
    tenVertexGraph.IsDoubleCoverPairAut alphaPerm betaPerm :=
  (isDoubleCoverPairAut_iff_forall_neighborFinset tenVertexGraph alphaPerm betaPerm).mpr
    betaPerm_image_neighborFinset_tenVertexGraph

/-- Set-level identity `betaPerm '' tenVertexGraph.neighborSet v =
tenVertexGraph.neighborSet (alphaPerm v)` for every vertex `v : Fin 10`. -/
theorem betaPerm_image_neighborSet_tenVertexGraph (v : Fin 10) :
    betaPerm '' tenVertexGraph.neighborSet v = tenVertexGraph.neighborSet (alphaPerm v) :=
  (isDoubleCoverPairAut_alphaPerm_betaPerm.neighborSet_apply_left v).symm

/-- The two-fold automorphism `(alphaPerm, betaPerm)` is nontrivial (`alphaPerm ≠ betaPerm`). -/
theorem alphaPerm_ne_betaPerm : alphaPerm ≠ betaPerm :=
  fun h ↦ (by decide : alphaPerm 0 ≠ betaPerm 0) (DFunLike.congr_fun h 0)

/-- The automorphism of `tenVertexGraph.bipartiteDoubleCover` induced by `(alphaPerm, betaPerm)`,
mapping `(v, 0) ↦ (α(v), 0)` and `(v, 1) ↦ (β(v), 1)`. -/
def tenVertexDoubleCoverAut :
    tenVertexGraph.bipartiteDoubleCover ≃g tenVertexGraph.bipartiteDoubleCover :=
  tenVertexGraph.doubleCoverPairAut isDoubleCoverPairAut_alphaPerm_betaPerm

lemma tenVertexDoubleCoverAut_def :
    tenVertexDoubleCoverAut =
      tenVertexGraph.doubleCoverPairAut isDoubleCoverPairAut_alphaPerm_betaPerm := by rfl

@[simp]
theorem tenVertexDoubleCoverAut_inl (v : Fin 10) :
    tenVertexDoubleCoverAut (.inl v) = .inl (alphaPerm v) := by rfl

@[simp]
theorem tenVertexDoubleCoverAut_inr (v : Fin 10) :
    tenVertexDoubleCoverAut (.inr v) = .inr (betaPerm v) := by rfl

/-- `tenVertexDoubleCoverAut` preserves the two cover classes of
`tenVertexGraph.bipartiteDoubleCover` by distinct permutations and therefore does not belong to
`tenVertexGraph.canonicalDoubleCoverAut`. -/
theorem tenVertexDoubleCoverAut_notMem_canonicalDoubleCoverAut :
    tenVertexDoubleCoverAut ∉ tenVertexGraph.canonicalDoubleCoverAut :=
  doubleCoverPairAut_notMem_canonicalDoubleCoverAut
    isDoubleCoverPairAut_alphaPerm_betaPerm alphaPerm_ne_betaPerm

/-- `tenVertexGraph` is unstable. -/
theorem not_isStable_tenVertexGraph : ¬ tenVertexGraph.IsStable :=
  not_isStable_of_isDoubleCoverPairAut_ne
    isDoubleCoverPairAut_alphaPerm_betaPerm alphaPerm_ne_betaPerm

/-- `tenVertexGraph` is nontrivially unstable (unstable, connected, nonbipartite, and
twin-free). -/
theorem isNontriviallyUnstable_tenVertexGraph : IsNontriviallyUnstable tenVertexGraph :=
  isNontriviallyUnstable_iff.mpr ⟨not_isStable_tenVertexGraph, connected_tenVertexGraph,
    not_isBipartite_tenVertexGraph, isTwinFree_tenVertexGraph⟩

/-- `tenVertexGraphIcc` on `{1, ..., 10}` is nontrivially unstable. -/
theorem isNontriviallyUnstable_tenVertexGraphIcc : IsNontriviallyUnstable tenVertexGraphIcc :=
  (isNontriviallyUnstable_iff_of_iso tenVertexGraphIsoIcc).mp isNontriviallyUnstable_tenVertexGraph

end Papers.arxiv_2608_15281
