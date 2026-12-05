# The 2D Ray Tracing Problem using ABCD Lenses and Mirrors is Turing Complete

Lean 4 formalization of *The 2D Ray Tracing Problem using ABCD Lenses and Mirrors is Turing Complete* by Rosemary U. Adejoh, Andreas Jakoby, Sneha Mohanty, and Christian Schindelhauer (`arXiv:2606.24218`).

## Source & Attribution

- **Title**: *The 2D Ray Tracing Problem using ABCD Lenses and Mirrors is Turing Complete*
- **Author(s)**: Rosemary U. Adejoh, Andreas Jakoby, Sneha Mohanty, Christian Schindelhauer
- **Copyright**: Copyright © 2026 Rosemary U. Adejoh, Andreas Jakoby, Sneha Mohanty, Christian Schindelhauer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.24218 (`arXiv:2606.24218`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Module Layout

Reusable paraxial ABCD ray transfer matrix theory in `SL(2, K)` is placed in `PaperLib`:

- `PaperLib/LinearAlgebra/Matrix/ABCDRayTransfer.lean`: elementary free-space and thin-lens shear matrices `spaceMatrix` (`S_d`) and `thinLensMatrix` (`T_f`), lensmaker's formula, principal-plane reduction, `LensTrain` composition, exact 1-lens and separated 2-lens characterizations, 3-lens universality, concave-lens impossibility, 18-lens fixed-focal-length universality, arbitrary-length 26-lens synthesis over `ℝ`, and the explicit `f = 1` 3-lens realizations of `M_mult`, `M_switch`, and `M_wire`.

All paper-specific declarations live inside `namespace Papers.arxiv_2606_24218` and are re-exported by `Papers/arxiv_2606_24218.lean`:

- `Papers/arxiv_2606_24218/Defs.lean`: alternating quadruple-form reversible Turing machines (`QuadRTM`) over Mathlib's canonical `Turing.Tape RTMSymbol`, base-4 rational tape encoding (`encodeTape`), two-variable linear reversible flowcharts (`TwoLRFC`, `Red2LRFC`), and geometric 2D paraxial ray tracing systems (`ParaxialRay2D`, `EdgeGadget`, `NodeGadget`, `GridRaySystem2D`).
- `Papers/arxiv_2606_24218/ABCDMatrices.lean`: 1-to-1 recalls of Section 6.1, Section 6.2 Equations (12)–(14), and Appendix A (`proposition_one_lens`, `theorem_two_lenses_repaired`, `theorem_three_universal_abcd`, `theorem_universal_lens`, `theorem_any_length`), together with counterexamples for two minor discrepancies in `Appendix-lenses.tex`.
- `Papers/arxiv_2606_24218/FlowchartEncoding.lean`: exact properties of the base-4 encoding (denominator form `m / (3 · 4^k)` with `m ≡ 2 mod 3`, strict bounds `(0, 2/3]`, non-integrality, injectivity, and all five elementary tape operations), compound `RedOp` sequences, Case-1 diagram counterexamples and repairs for `fig/cs-left.pdf` and `fig/cs-right.pdf`, embedding `Red2LRFC.toTwoLRFC`, scaling equivariance, and full step-level reversibility of `TwoLRFC` and `QuadRTM`.
- `Papers/arxiv_2606_24218/FlowchartSimulation.lean`: explicit construction `simRed2LRFC` simulating any alternating quadruple-form `QuadRTM` (with non-reentrant initial state `q₀`), coordinate-bound invariant `(-2, 2)² \ ℤ²`, Theorem 1 (`theorem_2lrfc_reversible_turing_complete`), and concrete 4-state witness `witnessRTM`.
- `Papers/arxiv_2606_24218/RayOptics2D.lean`: exact transfer proofs for all five `g = 8` edge gadgets, Case-1 counterexample for the middle-periscope shift drawing in `fig/cs-edge-ops.pdf`, and exact zero-angle-leakage 45-degree half-mirror intersection and Householder reflection (`halfMirror_hit_iff`, `halfMirror_reflection_exact`).
- `Papers/arxiv_2606_24218/RayTracing2D.lean`: collision-free orthogonal grid embedding `embedRed2LRFC` into a finite `GridRaySystem2D` and exact bidirectional simulation (`embedRed2LRFC_reachesFinishWith_iff`).
- `Papers/arxiv_2606_24218/MinskyToRTM.lean`: constructive simulation of any 2-register `Minsky.Machine (Fin q)` by an alternating quadruple-form `QuadRTM` with non-reentrant initial state (`simMinskyRTM`, `simMinskyRTM_halts_iff`), yielding unconditional undecidability of `QuadRTM` halting (`exists_undecidable_quadRTM_start_no_in`) via `PaperLib.Computability.Halting.MinskyUndecidability`.
- `Papers/arxiv_2606_24218/MainTheorem.lean`: combines all components to prove Theorem 2 (`theorem_2d_ray_tracing_simulates_rtm`), direct Minsky-machine simulation (`theorem_2d_ray_tracing_simulates_minsky`), unconditional undecidability of both `2-LRFC` halting (`theorem_2lrfc_undecidable`) and 2D ABCD ray tracing (`theorem_2d_ray_tracing_undecidable`), and an explicit `ε = 1/100` witness (`ray_tracing_witnessRTM_reaches_finish`).

## Statement Correspondence

| Source Item (`arXiv:2606.24218`) | Lean Declaration (`Papers.arxiv_2606_24218.*`) |
| --- | --- |
| Definition 1 (`03-Problemdefinition.tex:13-15`) | `ParaxialRay2D`, `GridRaySystem2D`, `GridRaySystem2D.ReachesFinish` |
| Definition 2 (`04-TuringCompleteSystem.tex:41-52`) | `AffineOp2`, `LinearCond2`, `TwoLRFC`, `TwoLRFC.step`, `TwoLRFC.HaltsWith` |
| Theorem 1 (`t:2LRC-Complete`, `04-TuringCompleteSystem.tex:63-65`) | `theorem_2lrfc_reversible_turing_complete`, `theorem_2lrfc_undecidable` |
| Definition 3 (`def:red2LRFC`, `04-TuringCompleteSystem.tex:68-79`) | `RedOp`, `Red2LRFC`, `Red2LRFC.HaltsWith` |
| Theorem 2 (`th:main-thm_rt`, `04-TuringCompleteSystem.tex:93-95`, `062-LensScape.tex:80-83`) | `theorem_2d_ray_tracing_simulates_rtm`, `theorem_2d_ray_tracing_simulates_minsky`, `theorem_2d_ray_tracing_undecidable` |
| Definition 4 (`05-2LRFC-Completeness.tex:8-33`) | `RTMSymbol`, `RTMDir`, `RTMTrans`, `QuadRTM`, `QuadRTM.step`, `QuadRTM.HaltsWith` |
| Principal-plane reduction (`061-ABCDmodel.tex:150-156`) | `principal_planes_reduction` |
| Theorem `\ref{3universalABCD}` (`061-ABCDmodel.tex:196-198`, `Appendix-lenses.tex:288-290`) | `theorem_three_universal_abcd` |
| Concave-lens obstruction (`061-ABCDmodel.tex:212`) | `concave_lens_not_universal` |
| Theorem `\ref{universallense}` (`061-ABCDmodel.tex:215-217`, `Appendix-lenses.tex:422-424`) | `theorem_universal_lens` |
| Theorem `\ref{anylength}` (`061-ABCDmodel.tex:234-236`, `Appendix-lenses.tex:483-485`) | `theorem_any_length` |
| Equations (12)–(14) (`062-LensScape.tex:54-60`) | `eq_mult_three_lens`, `eq_switch_three_lens`, `eq_wire_three_lens` |
| Proposition `\ref{proponelense}` (`Appendix-lenses.tex:7-13`) | `proposition_one_lens`, `remark_zero_lens_c_zero` |
| Theorem `\ref{twolenses}` (`Appendix-lenses.tex:83-91`) | `theorem_two_lenses_repaired`, `counterexample_two_lenses_spaceMatrix` |

## Formalization Notes

During formalization of `arXiv:2606.24218`, four minor local discrepancies were identified in the source text and diagrams (items 1–4 below, each repaired without affecting any main theorem and each formally witnessed by a counterexample proved under standard Lean axioms), together with one standard structural convention note for quadruple-form reversible Turing machines (item 5):

1. **Separated two-lens characterization (`Appendix-lenses.tex:83-91`, Theorem `\ref{twolenses}`):** The opening sentence of Theorem `\ref{twolenses}` includes the condition `$C, D \neq 0$`, which contradicts its own Cases 1 and 2 (`C = 0`). Furthermore, under the proof's separated-lens requirement `d₂ > 0` (`Appendix-lenses.tex:130, 153`), Case 2 (`C = 0, B ≠ 0`, and `A < 0 ∨ B > 0`) omits the condition `A ≠ 1`: the unit free-space matrix `S_1 = [[1, 1], [0, 1]]` satisfies literal Case 2 yet admits no separated two-lens factorization (`counterexample_two_lenses_spaceMatrix`). Adding `A ≠ 1` in Case 2 (and dropping the stray `$C, D ≠ 0$` clause) yields the exact biconditional `theorem_two_lenses_repaired`.
2. **Quarter-turn matrix entry ordering in the proof of Theorem `\ref{anylength}` (`Appendix-lenses.tex:490-491`):** The matrix product `S_{1/x + f} · T_f · S_{f(2 + fx)} · T_f · S_{1/x + f}` evaluates to `[[0, -1/x], [x, 0]]` rather than `[[0, x], [-1/x, 0]]` (`counterexample_anylength_quarter_turn_formula`). Its fourth power is still the identity matrix `I`, so the proof and statement of Theorem `\ref{anylength}` (`theorem_any_length`) hold unchanged.
3. **Missing `M_mult²` rescaling in head-movement diagrams (`05-2LRFC-Completeness.tex:115-125`, `fig/cs-left.pdf` and `fig/cs-right.pdf`):** Equations (4)–(7) in `05-2LRFC-Completeness.tex:70-79` give the exact left/right head-movement updates `((y + v)/4, 4θ - v)` and `(4y - v, (θ + v)/4)`, whereas the diagrams `fig/cs-left.pdf` and `fig/cs-right.pdf` feed the post-read state directly into the write tree without compensating for the factor of `1/4` applied to the secondary variable during reading, producing `(y/16 + v/4, 16θ - 4v)` and `(16y - 4v, θ/16 + v/4)` (`counterexample_fig_left_without_mult2`, `counterexample_fig_right_without_mult2`, yielding `(13/24, 8/3) ≠ (2/3, 2/3)` on the all-blank tape). Inserting two `M_mult` steps (`M_mult² = diag(4, 1/4)`) between the read and write sub-flowcharts restores exact equality with Equations (4)–(7) while maintaining `(-2, 2)² \ ℤ²` throughout (`applyRedOps_repairedMoveLeft`, `applyRedOps_repairedMoveRight`).
4. **Asymmetric periscope placement in `Shift up` / `Shift down` edge diagrams (`062-LensScape.tex:13-16, 69-71`, `fig/cs-edge-ops.pdf`):** Placing the asymmetric height-shifting periscope inside the middle `S_3` segment between the first and second lenses of `M_wire` results in the remaining optics `S_1 · T_1 · S_3 · T_1` mapping a pure height offset `(ε, 0)` to `(-ε, +ε)`, perturbing both `y` and `θ` (`counterexample_shift_periscope_middle`). Placing the asymmetric periscope inside the initial `S_2` segment (horizontal span `1`, optical path `2`, arms `(1 ± ε)/2`) and leaving the middle `S_3` unfolded preserves the exact grid cell span `g = 8` (`1 + 3 + 3 + 1 = 8`) and produces the exact shift `(y, θ) ↦ (y ± ε, θ)` (`applyPrimitives_shiftUp`, `applyPrimitives_shiftDown`).
5. **RTM initial-state non-reentry and alternating-state determinism (`05-2LRFC-Completeness.tex:21-33`):** Following Morita's quadruple-form RTM convention and the paper's alternating-state assumption (`05-2LRFC-Completeness.tex:33`), `QuadRTM` enforces that distinct rules sharing a source or target state are both computing rules (excluding mixed computing/head-moving transitions at the same state), and the flowchart simulation theorems (`theorem_2lrfc_reversible_turing_complete`, `theorem_2d_ray_tracing_simulates_rtm`) assume a non-reentrant initial state `∀ r ∈ M.rules, r.dst ≠ M.q0`, matching the in-degree 0 Start node of `fig/cs-rflowchart.pdf`. This condition is automatically satisfied by the universal Minsky-machine simulator `simMinskyRTM` (`simMinskyRTM_start_no_in`).
