# Trade-Off Invariance for Weighted Scalarizations in Multi-Objective Optimization

Lean 4 formalization of Jona Klemenc and Alessandro Scagliotti, *"Trade-off invariance for weighted scalarizations in multi-objective optimization"* (`arXiv:2606.24493v2`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Trade-off invariance for weighted scalarizations in multi-objective optimization*
- **Author(s)**: Jona Klemenc, Alessandro Scagliotti
- **Copyright**: Copyright © 2026 Jona Klemenc, Alessandro Scagliotti (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.24493 (`arXiv:2606.24493v2`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, lemmas, propositions, theorems, corollaries, and geometric remarks of `arXiv:2606.24493v2` in full abstract generality:

- Arbitrary decision set `U : Type*` with no topology, convexity, compactness, or lower semicontinuity assumptions, and extended-real objectives $f_1, \dots, f_N : U \to \mathbb{R} \cup \{+\infty\}$ (`WithTop ℝ`) with nonempty effective feasibility domain $\operatorname{dom} f \neq \emptyset$ and $N \ge 2$.
- Reusable Trade-Off Invariance Principle for anchored regularized functionals (`PaperLib.Optimization.Multiobjective.TradeoffInvariance`): proved directly from concave directional-slope countability, upper semicontinuity, Tonelli/Fubini product measure decomposition, and Lipschitz Hausdorff measure bounds.
- Open probability simplex $\Delta_N^\circ$, ray rescaling invariance, reduction to anchored coordinates, and preservation of Lebesgue-negligible sets under the ratio chart (`Papers/arxiv_2606_24493/Basic.lean`).
- Generic objective-space uniqueness for minimizers and minimizing sequences with respect to the $(N-1)$-dimensional Hausdorff/Lebesgue measure on $\Delta_N^\circ$, countable exceptional sets for $N = 2$, exposed and nondominated objective sets, and characterization and generic uniqueness of asymptotically exposed objective vectors in $\overline{Y}$ (`Papers/arxiv_2606_24493/GenericUniqueness.lean`).

## Module Map

| Source reference | Lean module & declarations |
|:--- |:--- |
| Background Trade-Off Invariance Principle & ratio-chart transport | `PaperLib/Optimization/Multiobjective/TradeoffInvariance.lean` (`Multiobjective.countable_exceptional_one_param`, `Multiobjective.volume_exceptional_multi_param`) and `PaperLib/Optimization/Multiobjective/SimplexRatioTransport.lean` (`Multiobjective.hausdorffMeasure_simplexRatioInv_image_eq_zero`, `Multiobjective.hausdorffMeasure_openSimplexSet_pos`) |
| Section 2, Lemmas 2.1–2.3 | `Papers/arxiv_2606_24493/Basic.lean`: `domain`, `openSimplex`, `weightedSum`, `valueFun`, `minimizers`, `IsMinimizingSeq`, `ray_invariance`, `reduction_to_anchored`, `negligible_normalization` |
| Section 3, Theorems 3.1–3.2, Corollary 3.3, Remarks 3–4, Definition 1, Proposition 3.4, Corollary 3.5, Remark 6 | `Papers/arxiv_2606_24493/GenericUniqueness.lean`: `objective_invariance_minimizers`, `objective_invariance_min_seq`, `bi_objective_countable_exceptional`, `exposedSet_eq_inter`, `exposedSet_subsingleton_ae`, `isEfficient_of_mem_minimizers`, `asymptoticallyExposed`, `asymptoticallyExposed_eq_closure_inter`, `asymptoticallyExposed_unique_ae`, `nondominated_of_mem_asymptoticallyExposed` |
| Root re-export | `Papers/arxiv_2606_24493.lean` |
