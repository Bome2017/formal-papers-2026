# Spatial Symmetry Invariance of Solution of Kolmogorov Flow (`arXiv:2603.04447v4`)

Lean 4 formalization of Shijun Liao, *Spatial symmetry invariance of solution of Kolmogorov flow* (`arXiv:2603.04447v4`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All mathematical lemmas and theorems in Sections 2–3 and the Appendix of `symmetry-NS-8.tex` (`arXiv:2603.04447v4`) formalize cleanly under their stated hypotheses, with the following mild conventions and minor clarifications:

- **Nonzero Reynolds number (`Re ≠ 0`)**: In 2D (`KolmogorovFlow2D.lean`), the tacit PDE condition `Re ≠ 0` is stated explicitly in `IsKolmogorovFlow2D` so that `1 / Re` is well-defined.
- **Fixed-coordinate 3D orientation sign**: In 3D (`NavierStokes3D.lean`), the primed-frame symmetry $\mathbf{u}'(\mathbf{x}', t) = \mathbf{u}(\mathbf{x}, t)$ in Appendix Lemmas B–C and the Appendix Theorem is expressed in fixed coordinates using the orientation sign $\mathbf{e}_i = -\mathbf{e}'_i$ from the proof of Appendix Lemma A under inversion $x'_i = -x_i$.
- **Appendix Lemma C time interval**: The statement of Appendix Lemma C writes $t \in [t_0, \rho)$ while its proof establishes $t \in [t_0, t_0 + \rho_0)$; `ns3D_lemmaC` formalizes the intended interval `Set.Ico t₀ (t₀ + ρ)`.

## Source & Attribution

- **Title**: *Spatial symmetry invariance of solution of Kolmogorov flow*
- **Author(s)**: Shijun Liao
- **Copyright**: Copyright © 2026 Shijun Liao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.04447 (`arXiv:2603.04447v4`); DOI: https://doi.org/10.1134/S0040577926080039; Theoretical and Mathematical Physics, vol. 228, No. 2, pp. 1304-1314, 2026
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers **every** mathematical definition, lemma, and theorem in Sections 2–3 and the Appendix of `symmetry-NS-8.tex` (`arXiv:2603.04447v4`) unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), assuming smooth $2\pi$-periodic classical solutions admitting locally convergent temporal Taylor series at every $t_0 \ge 0$ (matching the paper's analyticity hypothesis). Non-mathematical prose, numerical DNS/CNS experiments reported from prior papers, and physics heuristic remarks (Remarks 1–2 and Remarks A–B) are outside theorem scope; Remark 3's initial conditions (Eqs. (38)–(39)) and Open Conjectures A and B are formalized explicitly (`KolmogorovFlowNonuniquenessConjectureA` and `NavierStokesNonuniquenessConjectureB` as `Prop` definitions).

Two mild formalization conventions are used consistently with standard PDE practice:
- In 2D (`KolmogorovFlow2D.lean`), the Reynolds number hypothesis `Re ≠ 0` is included explicitly in `IsKolmogorovFlow2D` so that `1 / Re` is unguarded, and smooth solutions $\psi$ are defined on $\mathbb{R}^2 \times \mathbb{R}$ with explicit $2\pi$-periodicity `IsPeriodic2D`.
- In 3D (`NavierStokes3D.lean`), the axis-reversal relation in Appendix Lemma A ($\mathbf{e}_i = -\mathbf{e}'_i$ under $x'_i = -x_i$) determines the orientation sign `symmSign3D T` (`-1` for coordinate inversion `rot3D` and `+1` for translation `trans3D`), so the primed-frame symmetry $\mathbf{u}'(\mathbf{x}', t) = \mathbf{u}(\mathbf{x}, t)$ is expressed in fixed coordinates as $\mathbf{u}(T\mathbf{x}, t) = \sigma(T)\mathbf{u}(\mathbf{x}, t)$.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers.arxiv_2603_04447` | Root export module re-exporting all paper modules. |
| `Papers.arxiv_2603_04447.PeriodicCalculus` | Coordinate partial derivatives (`partialCoord`, `partialCoord2`), coordinate expansions of $\Delta$, $\nabla \cdot$, and $(u \cdot \nabla) v$, scaled Taylor coefficients `taylorCoeff`, bilinear Leibniz rules, spatial commutation, and `[0, ∞)` continuation. |
| `Papers.arxiv_2603_04447.PeriodicHarmonic` | 1D periodic integration by parts, 2D and 3D periodic Liouville uniqueness ($\Delta \varphi = 0 \implies \mathrm{const}$), and involutive symmetry cancellation. |
| `Papers.arxiv_2603_04447.KolmogorovFlow2D` | 2D rotation/translation symmetries (`rot2D`, `trans2D`), biharmonic operator, Lemma 1 (`kolmogorov2D_lemma1`), 2D Kolmogorov flow PDE (`IsKolmogorovFlow2D`) and Taylor hierarchy (`kolmogorov2D_eq_psi_A`, `kolmogorov2D_taylorCoeff_pde`), Lemma 2 (`kolmogorov2D_lemma2`), Lemma 3 (`kolmogorov2D_lemma3`), Main Theorem (`kolmogorov2D_spatial_symmetry_invariance`, `kolmogorov2D_spatial_symmetry_invariance_pos`, `kolmogorov2D_spatial_symmetry_invariance_both`), Remark 3 initial data (`kolmogorovInitCond1`, `kolmogorovInitCond2`), laminar non-vacuity witness (`laminarKolmogorov2D_satisfies_hypotheses`), and Conjectures A & B. |
| `Papers.arxiv_2603_04447.NavierStokes3D` | 3D coordinate inversion/translation (`rot3D`, `trans3D`), orientation sign (`symmSign3D`), Lemma A (`ns3D_lemmaA`), 3D periodic incompressible Navier–Stokes (`IsNavierStokes3D`), pressure Poisson (`ns3D_pressure_poisson`), Taylor recurrences (`ns3D_taylorCoeff_momentum`, `ns3D_taylorCoeff_pressure`), Lemma B (`ns3D_lemmaB`), Lemma C (`ns3D_lemmaC`), Main Appendix Theorem (`ns3D_spatial_symmetry_invariance`, `ns3D_spatial_symmetry_invariance_both`), and 3D periodic shear-flow non-vacuity witness (`periodicShear3D_satisfies_symmetry_hypotheses`). |

## Verification

Built and checked against Lean `v4.36.0` (`Mathlib`, `TauCeti`, and `PaperLib.Analysis.PDE.IncompressibleFluid`):
- `lake build`
- `lake exe runLinter --no-build`
- `lake exe module-system Papers.arxiv_2603_04447`
- `lake exe axioms --module Papers.arxiv_2603_04447` (standard Lean axioms `propext`, `Classical.choice`, `Quot.sound` only)
