# A problem of intersection of balls in normed space (`arXiv:2606.27583`)

## Source & Attribution

- **Title**: *A problem of intersection of balls in normed space*
- **Author(s)**: Daniil Iliukhin
- **Copyright**: Copyright © 2026 Daniil Iliukhin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.27583 (`arXiv:2606.27583v1`); arXiv math.MG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, lemmas, and theorems in Daniil Iliukhin, *"A problem of intersection of balls in normed space"* (`arXiv:2606.27583v1`), inside `namespace Papers.arxiv_2606_27583` and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 2 (Definitions 2.1–2.2 & Open-Union Gluing)**:
  - Bridge between Mathlib's `ContractibleSpace` (homotopy equivalence to `Unit`) and existence of a homotopy from `ContinuousMap.id` to a constant map (`exists_homotopy_id_const_of_contractibleSpace`, `contractibleSpace_of_homotopy_id_const`).
  - Contractibility of Cartesian products (`contractibleSpace_setProd`) and open intervals (`contractibleSpace_Ioo`, `contractibleSpace_Ioi`, `contractibleSpace_Iio`).
  - Contractibility of the union `U ∪ V` of two open sets `U, V` in a metric space when `U`, `V`, and `U ∩ V` are contractible (`contractibleSpace_union_of_open`).
- **Lemma 3.1**: Contractibility of `Metric.ball xA rA \ Metric.closedBall xB rB` whenever `rA < rB` and the difference is nonempty in a finite-dimensional real normed space (`contractibleSpace_ball_diff_closedBall`).
- **Definition 3.2**: Cone of positive-scalar directions from `xB` through a set (`directionCone`) and the convex cone property (`ConvexConeProperty`).
- **Lemma 3.3**: Every two-dimensional real normed space satisfies `ConvexConeProperty` (`convexConeProperty_of_finrank_eq_two`).
- **Lemma 3.4**: Continuity of ray entry and exit times `rayEntryTime` and `rayExitTime` on the set of unit directions whose positive rays intersect `interior A`, together with finite-intersection `max`/`min` ray time formulas (`continuousOn_rayEntryTime`, `continuousOn_rayExitTime`, `rayEntryTime_closure_iInter_ball`, `rayExitTime_closure_iInter_ball`).
- **Theorem 3.5**: In a real normed space satisfying `ConvexConeProperty`, if `A = ⋂ i, Metric.ball (xA i) (r i)` is a finite nonempty intersection of open balls with `r i < R` and `B = Metric.closedBall xB R`, then whenever `A \ B` is nonempty, it is contractible (`contractibleSpace_iInter_ball_diff_closedBall`, and planar corollary `contractibleSpace_planar_iInter_ball_diff_closedBall`).
- **Theorem 3.6**: Preservation of ball-difference contractibility under `ℓ∞` products with `ℝ` (`hasBallDiffContractibility_prod_real`, `hasBallDiffContractibility_prod_pi_real`) and contractibility of `(⋂ i, Metric.ball (xA i) (r i)) \ Metric.closedBall xB R` (`r i < R`) in any cylindrical norm `‖(p, z)‖ = max ‖p‖ ‖z‖` on `X₂ × (Fin k → ℝ)` with `Module.finrank ℝ X₂ = 2` (`contractibleSpace_cylindrical_iInter_ball_diff_closedBall`).

## Module Map

- `Papers/arxiv_2606_27583.lean` — Root entry point re-exporting all modules below.
- `Papers/arxiv_2606_27583/HomotopyUnion.lean` — Contractibility bridges, product/interval contractibility, and open-union gluing (`contractibleSpace_union_of_open`).
- `Papers/arxiv_2606_27583/RayTimes.lean` — Ray entry/exit times (`rayEntryTime`, `rayExitTime`), continuity (Lemma 3.4), and finite ball-intersection formulas.
- `Papers/arxiv_2606_27583/SingleBallAndCone.lean` — Two-ball difference contractibility (Lemma 3.1), `directionCone` and `ConvexConeProperty` (Definition 3.2), and planar convex cone property (Lemma 3.3).
- `Papers/arxiv_2606_27583/IntersectionAndCylinders.lean` — Finite open-ball intersection minus closed ball (Theorem 3.5) and cylindrical norm extension (Theorem 3.6).

## Formalization Notes

- **Lemma 3.4 (per-ray interior intersection hypothesis)**: In the source preprint, the statement of Lemma 3.4 assumes only that $C \cap \operatorname{int} A \neq \emptyset$ (i.e., that some ray in the cone $C$ meets $\operatorname{int} A$), whereas continuity of the ray entry and exit times on $V$ fails at directions in $V$ that are tangent to $\partial A$ or disjoint from $A$. The paper's proof immediately uses the stronger condition that every considered ray meets $\operatorname{int} A$, which is also how Lemma 3.4 is applied in the proof of Theorem 3.5. Accordingly, `continuousOn_rayEntryTime` and `continuousOn_rayExitTime` assume `∀ v ∈ V, ∃ t > 0, t • v ∈ interior A`, matching the paper's proof and downstream use while generalizing the statement by dropping the finite-dimensionality assumption on the ambient space and the convexity assumption on $C$.
- **Real normed spaces**: Definition 2.1 of the preprint defines normed spaces over $\mathbb{R}$ or $\mathbb{C}$. The formalization works over real normed spaces (`[NormedAddCommGroup X] [NormedSpace ℝ X]`), since every complex normed space is a real normed space by restriction of scalars and all convexity, Hahn–Banach separation, and homothety arguments depend only on the real scalar structure. In Lemma 3.3 and Theorem 3.6, a normed plane is formalized as a two-dimensional real normed space (`Module.finrank ℝ X = 2`), matching the polar-coordinate proof in the preprint.
- **Generalization in Theorem 3.5 and gluing in Theorem 3.6**: Theorem 3.5 (`contractibleSpace_iInter_ball_diff_closedBall`) is proved directly via Hahn–Banach separation on the open convex cone of directions without assuming finite-dimensionality of the ambient space. For Theorem 3.6, the Fomenko–Fuchs open-union gluing theorem cited in Section 2 is proved in full in `Papers/arxiv_2606_27583/HomotopyUnion.lean` (`contractibleSpace_union_of_open`), and the cylindrical norm on `X₂ × (Fin k → ℝ)` is realized via Mathlib's canonical `ℓ∞` product norm `‖(p, z)‖ = max ‖p‖ ‖z‖`.
