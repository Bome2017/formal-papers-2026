# Closing in on the Kernel of an Operator between Banach Spaces

Lean 4 formalization of Douglas S. Bridges, *Closing in on the kernel of an operator between Banach spaces* (`arXiv:2604.26259`, submitted 2026-05-01), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Formalization notes for Douglas S. Bridges, *Closing in on the kernel of an operator between Banach spaces* (`arXiv:2604.26259`, compiled source `close_to_the_kernel_010526.tex`, submitted 2026-05-01).

### 1. Positivity of `δ_r` in Proposition `apr20p1` (`close_to_the_kernel_010526.tex`, lines 202–235 and 300)

- **Source statement**: Proposition `apr20p1` asserts the equivalence of:
  - `(a)` there exists `r > 0` such that `δ_r ≡ inf { ‖x‖ : x ∈ X, ‖T x‖ ≥ r }` exists and is positive;
  - `(b)` `T` is normable, with positive norm;
  - `(c)` `δ_r` exists for each `r > 0` (omitting "and is positive").
- **Note**: For any nonzero unbounded linear mapping `T : X → Y` between normed spaces, the set `{ ‖x‖ : x ∈ X, ‖T x‖ ≥ r }` is nonempty and bounded below by `0` for every `r > 0`, and its infimum `δ_r = 0` exists for all `r > 0`. Thus `(c)` holds while both `(a)` and `(b)` fail.
- **Counterexample**: `Papers.arxiv_2604_26259.erratum_apr20p1_counterexample` in `Papers/arxiv_2604_26259/ExamplesAndErrata.lean` constructs the normed subspace `c₀₀ ⊆ ℓ∞(ℕ, ℝ)` of finitely supported real sequences and the nonzero linear functional `T(e_n) = n + 1`, proving that `IsGLB { ‖x‖ | r ≤ ‖T x‖ } 0` holds for every `r > 0`, while `hasPosInfNormPreimageLower T r` and `IsNormable T` both fail.
- **Amended formalization**: `Papers.arxiv_2604_26259.prop_apr20p1` in `Papers/arxiv_2604_26259/ZStability.lean` states `(c')` as `∀ r > 0, hasPosInfNormPreimageLower T r` (`δ_r` exists and is positive for every `r > 0`), under which `(a) ↔ (b) ↔ (c')` and `‖T‖ = r * δ_r⁻¹` hold.

### 2. Inverse Operator Norm in Proposition `apr21p1` (`close_to_the_kernel_010526.tex`, lines 403–404 and 437)

- **Source statement**: For a nonzero, one-one, sequentially continuous, linear mapping `T` of a separable Banach space `X` onto a Banach space `Y` and `C_r ≡ { ‖T x‖ : x ∈ X, ‖x‖ ≥ r }`, Proposition `apr21p1` concludes: *"If either condition holds, then `‖T‖ > 0` and for each `r > 0`, `δ_r` exists and equals `r ‖T‖⁻¹`."*
- **Note**: As noted in the proof (`close_to_the_kernel_010526.tex`, lines 409–413), `C_r = { ‖y‖ : y ∈ Y, ‖T⁻¹ y‖ ≥ r }`, so Proposition `apr20p1` applies to `T⁻¹` rather than `T` and yields `‖T⁻¹‖ = r δ_r⁻¹`, i.e., `δ_r = r ‖T⁻¹‖⁻¹` (which is the formula used in the proof of Theorem `apr21c1` at line 511).
- **Counterexample**: `Papers.arxiv_2604_26259.erratum_apr21p1_counterexample` in `Papers/arxiv_2604_26259/ExamplesAndErrata.lean` takes `T : ℝ →ₗ[ℝ] ℝ` defined by `T(x) = 2x`, verifying all hypotheses of Proposition `apr21p1` and showing `‖T‖ = 2`, `‖T⁻¹‖ = 1 / 2`, and `δ_1 = inf C_1 = 2 ≠ 1 / 2 = 1 * ‖T‖⁻¹`, whereas `δ_1 = 2 = 1 * ‖T⁻¹‖⁻¹`.
- **Amended formalization**: `Papers.arxiv_2604_26259.prop_apr21p1` in `Papers/arxiv_2604_26259/MainTheorem.lean` states `0 < opNormOfLinear T⁻¹` and `δ_r = r * (opNormOfLinear T⁻¹)⁻¹` for every `r > 0`.

## Source & Attribution

- **Title**: *Closing in on the kernel of an operator between Banach spaces*
- **Author(s)**: Douglas S. Bridges
- **Copyright**: Copyright © 2026 Douglas S. Bridges (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.26259 (`arXiv:2604.26259`); arXiv math.FA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every proposition, theorem, and final comment in `Papers/arxiv_2604_26259/` is proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.
- Although the source paper works in Bishop's constructive mathematics (**BISH**), its definitions (Z-stability, uniform Z-stability, well-behavedness, locatedness of subsets, and operator normability via greatest lower bounds and least upper bounds) are stated directly on Mathlib's metric, normed, and Banach spaces. Because Lean 4 works in classical logic, the constructive-only completeness and separability hypotheses (`CompleteSpace` in `apr17p2`/`apr17p3`/`apr22p1` and `SeparableSpace` in `apr21p1`/`apr21c1`) are omitted from the formal theorem signatures, so `prop_apr17p2`, `prop_apr17p3`, `prop_apr22p1`, `prop_apr21p1`, and `thm_apr21c1` hold in full classical generality.
- Two statement discrepancies in Propositions `apr20p1` and `apr21p1` are amended in the formalized statements (`prop_apr20p1` and `prop_apr21p1`) and documented with compiling counterexamples in `## Formalization Notes` and `Papers/arxiv_2604_26259/ExamplesAndErrata.lean`.

## Module & Section Map

| Source reference (`close_to_the_kernel_010526.tex`) | Lean module | Main declarations |
|:--- |:--- |:--- |
| Opening definitions & footnotes (lines 90–141) | `Papers/arxiv_2604_26259/Defs.lean` | `metricComplement`, `IsZStableAt`, `IsZStableOn`, `IsZStable`, `IsUniformlyZStableOn`, `IsUniformlyZStable`, `IsWellBehaved`, `IsLocated` |
| Normability & `δ_r` infimum sets (lines 207–225, 384–393, 490–495) | `Papers/arxiv_2604_26259/Defs.lean` | `IsNormable`, `opNormOfLinear`, `hasInfNormPreimageLower`, `hasPosInfNormPreimageLower`, `hasInfNormImageOuter`, `hasInfKernelDistOuter` |
| Propositions `apr17p1`, `apr17p2`, `apr17p3`, `apr22p1` (lines 133–167) | `Papers/arxiv_2604_26259/ZStability.lean` | `prop_apr17p1`, `prop_apr17p2`, `prop_apr17p3`, `prop_apr22p1` |
| Proposition `apr20p1` (lines 202–301, repaired) | `Papers/arxiv_2604_26259/ZStability.lean` | `prop_apr20p1` |
| Proposition `apr21p1` (lines 381–439, repaired) | `Papers/arxiv_2604_26259/MainTheorem.lean` | `prop_apr21p1` |
| Theorem `apr21c1` & Final Comments 1–2 (lines 487–549) | `Papers/arxiv_2604_26259/MainTheorem.lean` | `thm_apr21c1`, `thm_finite_dimensional_uniform_z_stable`, `thm_classical_uniform_z_stable` |
| Intended-domain witness & formalization notes counterexamples | `Papers/arxiv_2604_26259/ExamplesAndErrata.lean` | `nonvacuity_proj_fst`, `erratum_apr20p1_counterexample`, `erratum_apr21p1_counterexample` |
