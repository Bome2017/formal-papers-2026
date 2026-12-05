# Nagy and Pollard-Hilding-Type Stability of Hilbert-Schmidt Frames

Lean 4 formalization of the paper *Nagy and Pollard-Hilding-Type Stability of Hilbert-Schmidt Frames* (`arXiv:2609.22528`) by Jyoti, Ruchi, and Lalit Kumar Vashisht.

## Formalization Notes

Source: Jyoti, Ruchi, Lalit Kumar Vashisht, *Nagy and Pollard-Hilding-Type Stability of Hilbert-Schmidt Frames*, `arXiv:2609.22528` (`LalitKV.tex`).

None.

## Source & Attribution

- **Title**: *Nagy and Pollard-Hilding-Type Stability of Hilbert-Schmidt Frames*
- **Author(s)**: Jyoti, Ruchi, Lalit Kumar Vashisht
- **Copyright**: Copyright © 2026 Jyoti, Ruchi, Lalit Kumar Vashisht (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.22528v2 (`arXiv:2609.22528v2`); arXiv math.FA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

All definitions, auxiliary inequalities, perturbation stability theorems, remarks, and concrete $\ell^2(\mathbb{N})$ examples in Sections 2–4 of `LalitKV.tex` (`arXiv:2609.22528`) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2609_22528`.

Hilbert–Schmidt operators $\mathcal{C}_2(\mathcal{K})$ are modeled by the canonical Hilbert space `TauCeti.HilbertSchmidtOp 𝕜 K K` (`PaperLib.Analysis.OperatorIdeal.MultilinearHilbertSchmidt`), and Hilbert–Schmidt frames are formulated via generalized frames (`PaperLib.Analysis.GeneralizedFrame`) with constant fiber $\mathcal{C}_2(\mathcal{K})$.

## Module Map

- `Papers/arxiv-2609.22528.lean`: root umbrella importing all modules of the formalization.
- `Papers/arxiv-2609.22528/Preliminaries.lean`: Section 2 definitions and preliminaries — rank-one Hilbert–Schmidt operators `rankOneHS` and algebraic/trace/inner-product properties $(i)$–$(v)$, HS-frame and HS-Bessel predicates (`IsHSFrameWithBounds`, `IsHSFrame`, `IsParsevalHSFrame`, `IsHSBesselWithBound`, `IsHSBessel`), analysis/pre-frame/frame operators (`hsAnalysisOp`, `hsPreFrameOp`, `hsFrameOp`) with norm/positivity/invertibility/decomposition properties, dual and canonical dual HS-frames (`IsDualHSFrame` via `InnerProductSpace.IsDualGFramePair`, `canonicalDualHSFrame`), Young's inequality (`young_ineq`, `mul_le_eps_sq_add`, `rpow_mul_rpow_le_weighted`), Retherford's sequence stability predicates (`IsPollardHildingStableSeq`, `IsNagyStableSeq`), plus upstream reuse of `PaperLib.Analysis.NormedSpace.CasazzaChristensen` and `PaperLib.Analysis.GeneralizedFrame.Perturbation`.
- `Papers/arxiv-2609.22528/NagyStability.lean`: Section 3 Nagy-type perturbation stability for HS-frames — frame-operator stability (`IsHSFrameWithBounds.of_nagy_frame_perturbation`), optimal $\epsilon$-parameter minimization, global optimality, and asymptotic frame-bound recovery (`nagyOptimalEps`, `nagyOptimalParam`, `nagyOptimalParam_sq_le_max`, `IsHSFrameWithBounds.of_nagy_frame_perturbation_optimal`), and pre-frame-operator stability (`IsHSFrameWithBounds.of_nagy_preframe_perturbation`).
- `Papers/arxiv-2609.22528/PollardHildingStability.lean`: Section 4 Pollard–Hilding-type and mixed-power perturbation stability — $k$-power frame-operator stability (`IsHSFrameWithBounds.of_pollardHilding_frame_perturbation`), $k$-power pre-frame-operator stability (`IsHSFrameWithBounds.of_pollardHilding_preframe_perturbation`), mixed-power frame-operator stability (`IsHSFrameWithBounds.of_mixedPower_frame_perturbation`), and mixed-power pre-frame-operator stability (`IsHSFrameWithBounds.of_mixedPower_preframe_perturbation`).
- `Papers/arxiv-2609.22528/NagyExamples.lean`: concrete $\ell^2(\mathbb{N})$ Section 3 examples and separation results — canonical rank-one Parseval HS-frame `exBasisHSFrame`, perturbed family `exPerturbedHSFamily`, finite-sum norm identities, verification of Nagy-type stability (`exPerturbedHSFamily_satisfies_nagy`), non-equivalence of the frame-operator and pre-frame-operator Nagy criteria (`exPerturbedHSFamily_not_satisfies_nagy_preframe`), and operator-composition perturbations (`isHSFrameWithBounds_exBasis_comp_of_norm_sub_lt_one`).
- `Papers/arxiv-2609.22528/PollardHildingExamples.lean`: concrete $\ell^2(\mathbb{N})$ Section 4 examples — Pollard–Hilding frame-operator and composition pre-frame examples (`isHSFrameWithBounds_exPerturbed_pollardHilding_ge_one`, `isHSFrameWithBounds_exPerturbed_pollardHilding_lt_one`, `isHSFrameWithBounds_exBasis_comp_pollardHilding_ge_one`, `isHSFrameWithBounds_exBasis_comp_pollardHilding_lt_one`) and mixed-power frame-operator application (`isHSFrameWithBounds_exPerturbed_mixedPower` for Example 4.8).
