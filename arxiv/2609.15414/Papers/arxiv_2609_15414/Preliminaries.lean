module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengli Li, Leyou Xu, Bo Zhou, "Large
   Complete Minors from a Cheeger Condition", arXiv:2609.15414,
   https://arxiv.org/abs/2609.15414. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.ExpanderCompleteMinor
public import PaperLib.Combinatorics.SpectralGraph.ConnectedHitting
public import PaperLib.Combinatorics.SpectralGraph.LazyWalkAvoidance
public import PaperLib.Combinatorics.SpectralGraph.RestrictedCheeger

/-!
# Preliminaries for Large Complete Minors from a Cheeger Condition

Formalization of the probabilistic and extremal graph minor preliminaries from Section 2 (together
with the square-root Cheeger minor theorem from Section 1) of:
Chengli Li, Leyou Xu, and Bo Zhou, *"Large Complete Minors from a Cheeger Condition"*,
`arXiv:2609.15414v1` (`large-complete-minors.tex`).

## Main declarations

- `Papers.arxiv_2609_15414.kn_connected_hitting`: existence of a
  logarithmic-size connected hitting set in a bounded-degree edge expander with uniform
  `K ≤ C₀ / α ^ 3` (`O(α⁻³)`) dependence.
- `Papers.arxiv_2609_15414.stationary_lazy_walk_avoid_le` and
  `Papers.arxiv_2609_15414.stationary_lazy_walk_avoid_law_le`:
  exponential avoidance upper bound for stationary lazy random walks, both for
  `SimpleGraph.lazyWalkAvoidProb` and directly for the Markov-chain path measure
  `SimpleGraph.lazyWalkLaw`.
- `Papers.arxiv_2609_15414.partial_connected_hitting`: existence
  of a connected subset of size at most `t + 1` meeting a `1 - exp (-α^3 w t / (8 N))` fraction
  of target vertex subsets.
- `Papers.arxiv_2609_15414.kostochka_thomason`: Kostochka–Thomason
  `Ω(r / sqrt (log r))` complete minor theorem under average degree at least `r ≥ 3`.
- `Papers.arxiv_2609_15414.kn_sqrt_minor`: Krivelevich–Nenadov
  `Ω(sqrt n)` complete minor theorem under linear edge expansion `h(G) ≥ ε * d` (`d ≥ 3`).

## Source correspondence

- `\label{thm:KN-basic}`: `Papers.arxiv_2609_15414.kn_sqrt_minor`
- `\label{lem:connected-hitting}`: `Papers.arxiv_2609_15414.kn_connected_hitting`
- `\label{lem:avoid}`: `Papers.arxiv_2609_15414.stationary_lazy_walk_avoid_le`,
  `Papers.arxiv_2609_15414.stationary_lazy_walk_avoid_law_le`
- `\label{cor:partial-hitting}`: `Papers.arxiv_2609_15414.partial_connected_hitting`
- `\label{thm:KT}`: `Papers.arxiv_2609_15414.kostochka_thomason`

## Formalization Notes

None.
-/

@[expose] public section

namespace SimpleGraph
export PaperLib.SimpleGraph (lazyWalkLaw lazyWalkAvoidProb hadwigerNumber)
end SimpleGraph

namespace Papers.arxiv_2609_15414

universe u

/-- **Krivelevich–Nenadov Connected Hitting-Set Lemma**: there
exists an absolute constant `C₀ > 0` such that for every `α ∈ (0, 1 / 2)`, there exist `K > 0`
with `K ≤ C₀ / α ^ 3` and `N₀ ≥ 2` such that in every `N`-vertex simple graph `H` (`N ≥ N₀`)
with `H.maxDegree ≤ d` (`d > 0`) and `H.edgeIsoperimetric ≥ α * d`, any family `W₁, ..., W_q` of
`1 ≤ q ≤ N` vertex subsets of cardinality at least `s > 0` (`s * q ≥ 2 * N`) admits a nonempty
connected hitting set `T` with `T.card ≤ K * (N / s) * Real.log (q * s / N)`. -/
theorem kn_connected_hitting :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ {α : ℝ}, 0 < α → α < 1 / 2 →
        ∃ K : ℝ, 0 < K ∧ K ≤ C₀ / α ^ 3 ∧ ∃ N₀ : ℕ, 2 ≤ N₀ ∧
          ∀ {V : Type u} [Fintype V], N₀ ≤ Fintype.card V →
            ∀ (H : SimpleGraph V) [DecidableRel H.Adj] {d : ℝ},
              0 < d → (H.maxDegree : ℝ) ≤ d → α * d ≤ H.edgeIsoperimetric →
              ∀ {s : ℝ}, 0 < s → ∀ {q : ℕ}, 1 ≤ q → q ≤ Fintype.card V →
                2 * (Fintype.card V : ℝ) ≤ s * (q : ℝ) →
                ∀ (W : Fin q → Finset V), (∀ i, s ≤ ((W i).card : ℝ)) →
                  ∃ T : Finset V,
                    T.Nonempty ∧
                    (H.induce (T : Set V)).Connected ∧
                    (∀ i, ¬ Disjoint T (W i)) ∧
                    (T.card : ℝ) ≤
                      K * ((Fintype.card V : ℝ) / s) *
                        Real.log ((q : ℝ) * s / (Fintype.card V : ℝ)) :=
  PaperLib.SimpleGraph.exists_krivelevichNenadov_connected_hitting_general

/-- **Krivelevich–Nenadov Lazy Random Walk Avoidance Bound**: in any simple
graph `H` on `N ≥ 2` vertices with `Δ = H.maxDegree ≥ 1`, the probability that a stationary lazy
random walk of length `t ≥ 1` avoids `W` is at most
`Real.exp (-H.edgeIsoperimetric ^ 3 * |W| * t / (8 * Δ ^ 3 * N))`. -/
theorem stationary_lazy_walk_avoid_le {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hcard : 2 ≤ Fintype.card V)
    (hΔ : 1 ≤ H.maxDegree) (W : Finset V) (t : ℕ) (ht : 1 ≤ t) :
    H.lazyWalkAvoidProb W t ≤
      Real.exp (-(H.edgeIsoperimetric ^ 3 * (W.card : ℝ) * (t : ℝ)) /
        (8 * (H.maxDegree : ℝ) ^ 3 * (Fintype.card V : ℝ))) :=
  PaperLib.SimpleGraph.lazyWalkAvoidProb_le H hcard hΔ W t ht

/-- **Krivelevich–Nenadov Lazy Random Walk Avoidance Bound (Path-Law Form)**: in any simple
graph `H` on `N ≥ 2` vertices with `Δ = H.maxDegree ≥ 1`,
the probability under the stationary Markov-chain path measure `H.lazyWalkLaw` that the lazy
random walk `(X_0, ..., X_t)` (`t ≥ 1`) avoids `W` is at most
`Real.exp (-H.edgeIsoperimetric ^ 3 * |W| * t / (8 * Δ ^ 3 * N))`. -/
theorem stationary_lazy_walk_avoid_law_le {V : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace V] [DiscreteMeasurableSpace V] [Nonempty V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hcard : 2 ≤ Fintype.card V)
    (hΔ : 1 ≤ H.maxDegree) (W : Finset V) (t : ℕ) (ht : 1 ≤ t) :
    H.lazyWalkLaw.real {ω : ℕ → V | ∀ j : Fin (t + 1), ω j ∉ W} ≤
      Real.exp (-(H.edgeIsoperimetric ^ 3 * (W.card : ℝ) * (t : ℝ)) /
        (8 * (H.maxDegree : ℝ) ^ 3 * (Fintype.card V : ℝ))) := by
  rw [PaperLib.SimpleGraph.lazyWalkLaw_real_avoid_eq H W t]
  exact stationary_lazy_walk_avoid_le H hcard hΔ W t ht

/-- **Partial Connected Hitting-Set Corollary**: in any simple graph
`H` on `N ≥ 2` vertices with `H.maxDegree ≤ d` and `H.edgeIsoperimetric ≥ α * d` (`d ≥ 1`, `α > 0`),
for any `q : ℕ`, sets `W₁, ..., W_q` of size at least `w ≥ 1`, and integer `t ≥ 0`, there is a
nonempty connected set `T` of size at most `t + 1` meeting at least
`q * (1 - Real.exp (-α ^ 3 * w * t / (8 * N)))` of the sets `W_i`. -/
theorem partial_connected_hitting {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hcard : 2 ≤ Fintype.card V)
    {d : ℝ} (hd : 1 ≤ d) (hΔ : (H.maxDegree : ℝ) ≤ d)
    {α : ℝ} (hα : 0 < α) (hiso : α * d ≤ H.edgeIsoperimetric)
    {q : ℕ} (W : Fin q → Finset V) {w : ℝ} (hw : 1 ≤ w) (hW : ∀ i, w ≤ ((W i).card : ℝ))
    (t : ℕ) :
    ∃ T : Finset V, T.Nonempty ∧ (H.induce (T : Set V)).Connected ∧ T.card ≤ t + 1 ∧
      (q : ℝ) * (1 - Real.exp (-(α ^ 3 * w * (t : ℝ)) / (8 * (Fintype.card V : ℝ)))) ≤
        (((Finset.univ : Finset (Fin q)).filter fun i ↦ ¬ Disjoint T (W i)).card : ℝ) :=
  PaperLib.SimpleGraph.exists_connected_meet_card_le H
    hcard (lt_of_lt_of_le zero_lt_one hd) hΔ hα hiso W hw hW t

/-- **Kostochka–Thomason Average-Degree Complete Minor Theorem**: there is an
absolute constant `c_KT > 0` such that every finite simple graph `G` with average degree
`2 * |E(G)| / |V(G)| ≥ r ≥ 3` satisfies
`c_KT * r / Real.sqrt (Real.log r) ≤ G.hadwigerNumber`. -/
theorem kostochka_thomason :
    ∃ cKT : ℝ, 0 < cKT ∧
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℝ),
        3 ≤ r → r ≤ (2 * (G.edgeFinset.card : ℝ)) / (Fintype.card V : ℝ) →
        cKT * r / Real.sqrt (Real.log r) ≤ (G.hadwigerNumber : ℝ) :=
  SimpleGraph.exists_kostochkaThomason_const_general

/-- **Krivelevich–Nenadov Square-Root Complete Minor Theorem**: for every
`ε > 0`, there exist `β > 0` and `n₀ ≥ 2` such that every `n`-vertex simple graph `G` (`n ≥ n₀`)
with maximum degree at most `d ≥ 3` and `G.edgeIsoperimetric ≥ ε * d` satisfies
`β * Real.sqrt n ≤ G.hadwigerNumber`. -/
theorem kn_sqrt_minor {ε : ℝ} (hε : 0 < ε) :
    ∃ β : ℝ, 0 < β ∧ ∃ n₀ : ℕ, 2 ≤ n₀ ∧
      ∀ {V : Type u} [Fintype V], n₀ ≤ Fintype.card V →
        ∀ (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ},
          3 ≤ d → G.maxDegree ≤ d → ε * (d : ℝ) ≤ G.edgeIsoperimetric →
          β * Real.sqrt (Fintype.card V : ℝ) ≤ (G.hadwigerNumber : ℝ) :=
  SimpleGraph.exists_krivelevichNenadov_cheeger_sqrt_minor_general hε

end Papers.arxiv_2609_15414
