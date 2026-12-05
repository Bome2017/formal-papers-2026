module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Shapiro, "A linear upper bound on
   zero-sum Ramsey numbers of $d$-degenerate graphs in $\mathbb{Z}_p$", arXiv:2604.10864,
   https://arxiv.org/abs/2604.10864. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_10864.Defs
public import PaperLib.Combinatorics.SimpleGraph.Degeneracy
public import Mathlib.Combinatorics.SimpleGraph.Copy

/-!
# Formalization Note and Boundary Counterexample for Lemma `\ref{lem:mono}` (`arXiv:2604.10864`)

This module records a compiling counterexample on genuine finite `SimpleGraph` carriers documenting
the boundary case $d = |V(G)|$ in the literal $|Y| = d$ statement of Lemma 3.1 (`\ref{lem:mono}`) in
Andrey Shapiro's paper *"A linear upper bound on zero-sum Ramsey numbers of $d$-degenerate graphs
in $\mathbb{Z}_p$"* (`arXiv:2604.10864`, `main.tex`, lines 352–355):

- When $d = n = 2$, $G = \mathrm{completeGraph}(\mathrm{Fin}\,2)$ is $1$-degenerate and hence
  $2$-degenerate, $H = (\bot : \mathrm{SimpleGraph}(\mathrm{Fin}\,2))$ has $|V(H)| = 2 = d$ (so the
  quantification over $d$-vertex subsets $Y \subseteq V(H)$ is non-vacuous, witnessed by
  $Y = V(H)$), and $n - |Y| = 2 - 2 = 0 \le |N_H(Y)|$ holds without natural-number truncation,
  while $\neg (G \sqsubseteq H)$.

See `Papers/arxiv_2604_10864/Blueprint.lean` for both repaired formulations
(`exists_copy_of_isDegenerate_of_card_le_jointNeighbor` and
`exists_copy_of_isDegenerate_of_card_eq_jointNeighbor`) and `README.md#formalization-notes` for
discussion.

## Main declarations

- `Papers.arxiv_2604_10864.exists_counterexample_mono_lemma_literal`

## Source correspondence

- `main.tex` (`arXiv:2604.10864`):
  - Section 3.1, Lemma 3.1 `\ref{lem:mono}` (lines 352–355):
    `exists_counterexample_mono_lemma_literal`.

## Formalization Notes

Documents the $d = |V(G)|$ boundary case of Lemma 3.1 (`\ref{lem:mono}`).
-/

public section

namespace Papers.arxiv_2604_10864

open SimpleGraph
open scoped Finset

/-- On `Fin 2`, the complete graph `G = completeGraph (Fin 2)` is `2`-degenerate and the edgeless
host graph `H = ⊥` has `|V(H)| = 2`, so `Y = Finset.univ` is a `2`-element subset and every
`Y : Finset (Fin 2)` of cardinality `2` satisfies `2 - #Y = 0 ≤ #(jointNeighborFinset H Y)`, yet
`G` does not embed as a subgraph of `H`. -/
theorem exists_counterexample_mono_lemma_literal :
    ∃ (d : ℕ) (G : SimpleGraph (Fin 2)) (H : SimpleGraph (Fin 2)),
      G.IsDegenerate d ∧
      d = Fintype.card (Fin 2) ∧
      (∃ Y : Finset (Fin 2), #Y = d) ∧
      (∀ [DecidableRel H.Adj] (Y : Finset (Fin 2)), #Y = d →
        Fintype.card (Fin 2) - #Y ≤ #(jointNeighborFinset H Y)) ∧
      ¬ (G ⊑ H) := by
  refine ⟨2, completeGraph (Fin 2), ⊥, ?_, rfl, ⟨Finset.univ, by simp⟩, ?_, ?_⟩
  · have hsub := isSubgraphDegenerate_card_sub_one_of_finite (completeGraph (Fin 2))
    rw [Nat.card_fin] at hsub
    exact hsub.isDegenerate.mono (by omega)
  · intro _ Y hY
    rw [hY, Fintype.card_fin, Nat.sub_self]
    exact Nat.zero_le _
  · refine free_bot ?_
    intro hbot
    have hadj : (completeGraph (Fin 2)).Adj 0 1 := by simp
    rw [hbot] at hadj
    exact hadj

end Papers.arxiv_2604_10864
