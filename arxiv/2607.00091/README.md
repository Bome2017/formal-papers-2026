# A Priori Integral Persistent Excitation in Conservative Polynomial ODEs with Higher-Order Interactions (`arXiv:2607.00091`)

Lean 4 formalization of Aleksandr Semenov and Alexander Fradkov, *A Priori Integral Persistent
Excitation in Conservative Polynomial ODEs with Higher-Order Interactions* (`arXiv:2607.00091`).

## Scope

All compiled definitions, assumptions, lemmas, propositions, theorems, corollaries, and proofs in
`arXiv:2607.00091` are formalized with zero `sorry`s in `Papers/arxiv_2607_00091/` and its two
supporting `PaperLib` library modules under **standard Lean axioms only** (`propext`,
`Classical.choice`, `Quot.sound`), with zero custom axioms or megatheorems:

- `Papers/arxiv_2607_00091/{Basic,ParamNondegeneracy,SingularAndErgodic,ExitTime,MainAssembly,MainTheorem,ThreeWaves,ThreeWavesFlow,ThreeWavesApplication}`
  and the root export module `Papers.arxiv_2607_00091`.
- `PaperLib.Analysis.ODE.LiouvilleVolume`: completeness of $C^1$ flows from proper
  differentiable first integrals and Liouville's volume-preservation theorem for divergence-free
  $C^1$ flows.
- `PaperLib.Analysis.ODE.NovikovYakovenko`: unconditional proof under standard Lean axioms of
  the Novikov–Yakovenko hyperplane intersection bound for autonomous polynomial ODEs (via Hilbert's
  Basis Theorem in a universal polynomial ring, rescaling to the unit cube, Grönwall energy
  uniqueness, and iterated Rolle estimates), its compact-set uniform corollary, explicit low-degree
  base cases ($d = 0$ and $n = 1, d = 1$), and three hypothesis-sharpness counterexamples.

## Module Map

- [`Papers/arxiv_2607_00091.lean`](Papers/arxiv_2607_00091/): root export module.
- [`Basic.lean`](Papers/arxiv_2607_00091/Basic.lean): affine regressor $\phi_z(t)$, finite-horizon Gram average $G_T$,
  matrix and scalar affine integral persistent excitation (Definition 1, Equations (1)–(2)),
  equivalence lemma (Lemma 1, Appendix A), polynomial vector fields, observability matrix $M(x)$
  and determinant $Q(x) = \det M(x)$, standing hypotheses `ConservativePolyODESystem`
  (Assumption 2), and sets $Z$, $W_\delta$, $H(a,b)$, $U_\varepsilon(H)$.
- [`ParamNondegeneracy.lean`](Papers/arxiv_2607_00091/ParamNondegeneracy.lean): linearly parameterized polynomial vector
  fields (Equation (4)) and Lebesgue measure-zero degenerate parameter locus (Proposition 3,
  Appendix B).
- [`SingularAndErgodic.lean`](Papers/arxiv_2607_00091/SingularAndErgodic.lean): polynomiality of $Q(x)$, containment of
  hyperplane-trapped trajectories in $Z$, $\lambda(Z) = \mu(Z) = 0$ and $\mu(W_\delta) \to 0$
  (Lemma 7, Appendix C), and existence of the full-measure invariant ergodic set $X_0 \subseteq K$
  (Proposition 8, Appendix C).
- [`ExitTime.lean`](Papers/arxiv_2607_00091/ExitTime.lean): uniform separation of Lie derivatives outside $W_\delta$
  (Lemma 9, Appendix C) and uniform exit-time bounds from hyperplane neighborhoods (Lemma 10,
  Appendix C).
- [`MainAssembly.lean`](Papers/arxiv_2607_00091/MainAssembly.lean): unit-block good/bad-block sojourn assembly
  (Appendix D, Steps 1–7) and deduction of affine IPE from hyperplane nonsticking (Corollary 5,
  Equation (6)).
- [`MainTheorem.lean`](Papers/arxiv_2607_00091/MainTheorem.lean): Euclidean `Metric.infDist` identification for
  `hyperplaneNbhd`, uniform boundary intersection bounds (Lemma 12) via Proposition 11
  (`ODE.novikovYakovenko_compact_uniform_intersections`), unit-block sojourn inequality
  (Appendix D, Steps 3–6), main nonsticking theorem (Theorem 4, `main_nonsticking`,
  `main_nonsticking_infDist`), and combined affine IPE corollary (Corollary 5,
  `main_nonsticking_and_affine_ipe`).
- [`ThreeWaves.lean`](Papers/arxiv_2607_00091/ThreeWaves.lean): real 6-dimensional three-wave interaction polynomial ODE
  (Equations (7)–(8)), zero divergence, Manley–Rowe first integrals $I_{13}^\kappa, I_{23}^\kappa$
  (Proposition 6, Equation (9)), compact invariant spectral bands $K_\kappa$ (Equation (10)), and
  exact verification $Q(z_*, \kappa^0) \ne 0$ at $z_* = (1,2,3,4,5,6)$ and
  $\kappa^0 = (1/3, 1/3, 1/3)$ (Equations (12)–(13)).
- [`ThreeWavesFlow.lean`](Papers/arxiv_2607_00091/ThreeWavesFlow.lean): complex–real ODE equivalence
  (`triad_complex_iff_real`, `triad_complex_ode_iff_real_ode`), completeness and global flow
  `triadFlow` from the coercive Manley–Rowe energy, Liouville Lebesgue-measure preservation
  (Proposition 6), positive finite band volume, `ConservativePolyODESystem 6` instantiation
  (`triadConservativeSystem` and concrete witness `triadTestConservativeSystem`), and generic
  parametric nondegeneracy (`triad_param_nondegeneracy`).
- [`ThreeWavesApplication.lean`](Papers/arxiv_2607_00091/ThreeWavesApplication.lean): application of Theorem 4 and
  Corollary 5 to the three-wave model for Lebesgue-almost all coupling parameters and initial
  conditions (Section 5.1), plus the concrete 6D instantiation at $\kappa^0 = (1/3, 1/3, 1/3)$.

### Supporting Library Modules

- `PaperLib.Analysis.ODE.LiouvilleVolume`: completeness of $C^1$ vector fields on Banach spaces
  from proper differentiable first integrals, Liouville's Jacobian determinant differential equation,
  and Haar/Lebesgue measure preservation for divergence-free $C^1$ flows.
- `PaperLib.Analysis.ODE.NovikovYakovenko`: unconditional proof under standard Lean axioms of
  the Novikov–Yakovenko (1999) hyperplane intersection bound, compact-set uniform corollary,
  explicit degree-0 and 1D-affine base cases, and sharpness counterexamples.

## Formalization Notes

Source: Aleksandr Semenov and Alexander Fradkov, *A Priori Integral Persistent Excitation in
Conservative Polynomial ODEs with Higher-Order Interactions* (`arXiv:2607.00091`).

The formalization of the three-wave interaction example (Section 5, Proposition 6, and Section 5.1)
makes explicit three tacit hypotheses that are left implicit in the preprint:

- **Nonzero coupling parameters ($\kappa_1, \kappa_2, \kappa_3 \ne 0$) in Proposition 6**:
  Proposition 6 states that the Manley–Rowe quantities $I_{13}^\kappa$ and $I_{23}^\kappa$
  (Equation (9)) are first integrals "for every fixed $\kappa$". Because their definitions divide
  by $\kappa_1, \kappa_2, \kappa_3$, `triad_first_integrals` explicitly assumes $\kappa_i \ne 0$
  for $i \in \{1, 2, 3\}$.
- **Positive coupling parameters ($\kappa_1, \kappa_2, \kappa_3 > 0$) in Proposition 6 and
  Section 5.1**: For the Manley–Rowe invariants $I_{13}^\kappa, I_{23}^\kappa$ to be coercive—so
  that the vector field is globally complete (`triad_isCompleteVectorField`, `triadFlow`,
  `triad_measurePreserving`) and the invariant spectral bands $K_\kappa$ are compact
  (`triad_band_isCompact`)—the formalization explicitly requires $\kappa_i > 0$ for
  $i \in \{1, 2, 3\}$ (mixed-sign couplings such as $\kappa = (1, 1, -1)$ can admit non-compact
  bands and finite-time blowup).
- **Admissible spectral band width ($\delta < \max(b_1 - a_2, b_2 - a_1)$) in Section 5.1**:
  To guarantee that the invariant spectral band $K_\kappa$ (Equation (10)) has positive
  6-dimensional Lebesgue volume (`triad_band_volume_pos`), the formalization explicitly assumes
  $\delta < \max(b_1 - a_2, b_2 - a_1)$ in addition to $0 < a_1 < b_1$, $0 < a_2 < b_2$, and
  $\delta > 0$.

## Source & Attribution

- **Title**: *A Priori Integral Persistent Excitation in Conservative Polynomial ODEs with Higher-Order Interactions*
- **Author(s)**: Aleksandr Semenov, Alexander Fradkov
- **Copyright**: Copyright © 2026 Aleksandr Semenov, Alexander Fradkov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.00091 (`arXiv:2607.00091`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
