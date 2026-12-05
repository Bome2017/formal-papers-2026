module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiamiao Zhao, Yichen Wang, Mei Lu, "A
   generalization of Erdős-Hajnal problem on paths with equal-degree endpoints",
   arXiv:2605.03825, https://arxiv.org/abs/2605.03825. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.EqualDegreePaths
public import PaperLib.Combinatorics.ExtremalGraphTheory.EvenDegreePaths
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Papers.arxiv_2605_03825.BetaGtNConclusion
public import Papers.arxiv_2605_03825.BetaLeN

import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Theorem and Literature Context for `arXiv:2605.03825`

This module assembles the main theorem of Zhao, Wang, and Lu, *A generalization of Erdős-Hajnal
problem on paths with equal-degree endpoints* (`arXiv:2605.03825`), combining Section 3 (`β > n`,
`beta_gt_n_conclusion`) and Section 4 (`β ≤ n`, `beta_le_n_false`). It also records the
polynomial-threshold formulation, proves `SimpleGraph.ChenMaEqualDegreePathConjectureAt ℓ` for all
`ℓ ≥ 3`, and records the even-order extremal witness for the conjecture proposed in Section 5 of
`main.tex` (`SimpleGraph.EvenEqualDegreePathConjecture`).

## Main declarations

* `Papers.arxiv_2605_03825.main_theorem`, `Papers.arxiv_2605_03825.equalDegreePathFree_odd_ext`:
  Theorem `thm: main 2n+1` (`main.tex` L165–169), both with the explicit polynomial bound
  `thresholdPoly ℓ ≤ n` and with an explicit real polynomial `f : Polynomial ℝ` such that
  `(f.eval (ℓ : ℝ)) ≤ (n : ℝ)`.
* `Papers.arxiv_2605_03825.main_theorem_nonvacuous`: unconditional joint-hypothesis non-vacuity
  witness for `main_theorem`.
* `Papers.arxiv_2605_03825.chenMaEqualDegreePathConjectureAt_of_three_le`: unconditional proof of
  `SimpleGraph.ChenMaEqualDegreePathConjectureAt ℓ` for all `ℓ ≥ 3` (which lifts to arbitrary
  finite vertex types in any universe via
  `SimpleGraph.chenMaEqualDegreePathConjectureAt_iff_forall_finite`).
* `Papers.arxiv_2605_03825.completeBipartite_even_witness`: extremal `K_{n-1,n+1}` witness for
  the Section 5 even-order conjecture (`SimpleGraph.EvenEqualDegreePathConjecture` and
  `SimpleGraph.EvenEqualDegreePathConjectureAt`, re-exported from
  `PaperLib.Combinatorics.ExtremalGraphTheory.EvenDegreePaths`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2605.03825`):
* Section 1, L140–142 (`Problem [Erdős and Hajnal 1991]`):
  `SimpleGraph.ErdosHajnalEqualDegreePathThreeProblem` and
  `SimpleGraph.erdosHajnalEqualDegreePathThreeProblem_at_one_witness` (from
  `PaperLib.Combinatorics.ExtremalGraphTheory.EqualDegreePaths`).
* Section 1, L156–159 (`Conjecture [Chen and Ma 2026]`):
  `SimpleGraph.ChenMaEqualDegreePathConjectureAt`, `SimpleGraph.ChenMaEqualDegreePathConjecture`.
* Section 1, L162–169 (`thm: main 2n+1`): `main_theorem`, `equalDegreePathFree_odd_ext`,
  `chenMaEqualDegreePathConjectureAt_of_three_le`.
* Section 5, L981–982 (`Conclusion`, even-order extension for `ℓ ≥ 3`):
  `SimpleGraph.EvenEqualDegreePathConjectureAt`,
  `SimpleGraph.evenEqualDegreePathConjectureAt_iff_forall_finite`,
  `SimpleGraph.EvenEqualDegreePathConjecture` (from
  `PaperLib.Combinatorics.ExtremalGraphTheory.EvenDegreePaths`), and
  `completeBipartite_even_witness`.

## Formalization notes

See `Papers/arxiv_2605_03825/README.md` (`## Formalization Notes`), `Sec3ErrataWitness.lean`,
`Sec4Case1ErrataWitness.lean`, and `Sec4Case2ErrataWitness.lean` for four local/historical notes
(`main.tex` L140–142, L637–651, L822/L866, and L907–908).
-/

public section

namespace Papers.arxiv_2605_03825

open Finset
open SimpleGraph (IsEqualDegreePathFree isEqualDegreePathFree_def)

section MainTheorem

/-- **Main Theorem (`arXiv:2605.03825`, Theorem `thm: main 2n+1`, L165–169)**:
for any `ℓ ≥ 3` and `n ≥ thresholdPoly ℓ = (500 * ℓ) ^ 20`, every finite simple graph `G` on
`2n + 1` vertices with at least `n^2 + n` edges and no simple path of length `2ℓ + 1` joining
two distinct vertices of equal degree satisfies `#G.edgeFinset = n^2 + n` and is isomorphic to
`completeBipartiteGraph (Fin n) (Fin (n + 1))`. -/
theorem main_theorem {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {ℓ n : ℕ} (hℓ : 3 ≤ ℓ) (hn : thresholdPoly ℓ ≤ n) (hV : Fintype.card V = 2 * n + 1)
    (hE : n ^ 2 + n ≤ #G.edgeFinset) (hfree : IsEqualDegreePathFree G (2 * ℓ + 1)) :
    #G.edgeFinset = n ^ 2 + n ∧
      Nonempty (G ≃g completeBipartiteGraph (Fin n) (Fin (n + 1))) := by
  by_cases hβ : maxDupDegree G ≤ n
  · exact False.elim (beta_le_n_false hℓ hn hV hE hfree hβ)
  · exact beta_gt_n_conclusion hℓ hn hV hE hfree (not_le.mp hβ)

/-- **Joint-hypothesis non-vacuity witness for `main_theorem`**: there exist a finite vertex type
`V`, a simple graph `G` on `V`, and parameters `ℓ ≥ 3`, `n ≥ thresholdPoly ℓ` (realized explicitly
by `ℓ = 3`, `n = thresholdPoly 3`, and `G = completeBipartiteGraph (Fin n) (Fin (n + 1))`)
satisfying all hypotheses of `main_theorem` simultaneously. -/
theorem main_theorem_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj)
      (ℓ n : ℕ), 3 ≤ ℓ ∧ thresholdPoly ℓ ≤ n ∧ Fintype.card V = 2 * n + 1 ∧
      n ^ 2 + n ≤ #G.edgeFinset ∧ IsEqualDegreePathFree G (2 * ℓ + 1) := by
  classical
  refine ⟨Fin (thresholdPoly 3) ⊕ Fin (thresholdPoly 3 + 1), inferInstance,
    completeBipartiteGraph (Fin (thresholdPoly 3)) (Fin (thresholdPoly 3 + 1)),
    inferInstance, 3, thresholdPoly 3, by decide, le_rfl, ?_⟩
  have h := SimpleGraph.isEqualDegreePathFree_completeBipartite (thresholdPoly 3) 3
  exact ⟨h.1, h.2.1.ge, h.2.2⟩

/-- **Polynomial-threshold form of Theorem `thm: main 2n+1` (`arXiv:2605.03825`, L165–169)**:
there exists a real polynomial `f : Polynomial ℝ` (explicitly `(500 * X) ^ 20`) such that for
every `ℓ ≥ 3` and `n` with `f.eval (ℓ : ℝ) ≤ (n : ℝ)`, every `(2n + 1)`-vertex simple graph
with at least `n^2 + n` edges and no path of length `2ℓ + 1` between distinct equal-degree
vertices satisfies `#G.edgeFinset = n^2 + n` and
`Nonempty (G ≃g completeBipartiteGraph (Fin n) (Fin (n + 1)))`. -/
theorem equalDegreePathFree_odd_ext :
    ∃ f : Polynomial ℝ, ∀ {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
      {ℓ n : ℕ}, 3 ≤ ℓ → f.eval (ℓ : ℝ) ≤ (n : ℝ) → Fintype.card V = 2 * n + 1 →
      n ^ 2 + n ≤ #G.edgeFinset → IsEqualDegreePathFree G (2 * ℓ + 1) →
      #G.edgeFinset = n ^ 2 + n ∧
        Nonempty (G ≃g completeBipartiteGraph (Fin n) (Fin (n + 1))) := by
  refine ⟨(Polynomial.C 500 * Polynomial.X) ^ 20, ?_⟩
  intro V _ G _ ℓ n hℓ hn hV hE hfree
  have hn_nat : thresholdPoly ℓ ≤ n := by
    rw [thresholdPoly_eq]
    have heval : ((Polynomial.C 500 * Polynomial.X) ^ 20 : Polynomial ℝ).eval (ℓ : ℝ) =
        (((500 * ℓ) ^ 20 : ℕ) : ℝ) := by
      simp [Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    rw [heval] at hn
    exact_mod_cast hn
  exact main_theorem hℓ hn_nat hV hE hfree

end MainTheorem

section LiteratureContext

/-- **Confirmation of the Chen–Ma Conjecture for all `ℓ ≥ 3` (`arXiv:2605.03825`, L124, L162)**:
for every `ℓ ≥ 3`, `SimpleGraph.ChenMaEqualDegreePathConjectureAt ℓ` holds (with explicit
threshold `n₀ = thresholdPoly ℓ`; compare `SimpleGraph.isEqualDegreePathFree_completeBipartite`
for the sharp `n ^ 2 + n` witness and
`SimpleGraph.chenMaEqualDegreePathConjectureAt_iff_forall_finite` for arbitrary finite vertex types
in any universe). -/
theorem chenMaEqualDegreePathConjectureAt_of_three_le {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    SimpleGraph.ChenMaEqualDegreePathConjectureAt ℓ := by
  rw [SimpleGraph.chenMaEqualDegreePathConjectureAt_def]
  refine ⟨thresholdPoly ℓ, fun n G _ hn hfree ↦ ?_⟩
  by_contra hlt
  have hge : n ^ 2 + n ≤ #G.edgeFinset := by omega
  have hedges := (main_theorem hℓ hn (by simp) hge hfree).1
  omega

/-- **Extremal witness for the Section 5 even-order conjecture (`arXiv:2605.03825`, L981–982)**:
for every `n ≥ 1` and `ℓ : ℕ`, `completeBipartiteGraph (Fin (n - 1)) (Fin (n + 1))` has `2 * n`
vertices, `n ^ 2 - 1` edges, and no equal-degree path of odd length `2 * ℓ + 1` (compare
`SimpleGraph.EvenEqualDegreePathConjectureAt` and `SimpleGraph.EvenEqualDegreePathConjecture`). -/
theorem completeBipartite_even_witness (n ℓ : ℕ) (hn : 1 ≤ n)
    [Fintype (completeBipartiteGraph (Fin (n - 1)) (Fin (n + 1))).edgeSet]
    [DecidableRel (completeBipartiteGraph (Fin (n - 1)) (Fin (n + 1))).Adj] :
    Fintype.card (Fin (n - 1) ⊕ Fin (n + 1)) = 2 * n ∧
      #(completeBipartiteGraph (Fin (n - 1)) (Fin (n + 1))).edgeFinset = n ^ 2 - 1 ∧
      IsEqualDegreePathFree (completeBipartiteGraph (Fin (n - 1)) (Fin (n + 1))) (2 * ℓ + 1) :=
  SimpleGraph.isEqualDegreePathFree_completeBipartite_even n ℓ hn

end LiteratureContext

end Papers.arxiv_2605_03825
