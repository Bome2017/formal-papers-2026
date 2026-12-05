# A Minimal Interpretable Architecture for Zero-Shot Reconstruction of Dynamical Systems

Lean 4 (`v4.36.0`) formalization under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) of the theoretical results in `arXiv:2607.14937v1` (`cs.LG`).

## Formalization Notes

### 1. Terminal Context Boundary Condition in Theorem 4 (`thm:boundedness`)

- **Source location**: `paper.tex`, Section 4.1, Theorem 4 (Boundedness, lines 216–218) and
  Appendix B.4 (Proof of Theorem 4, lines 623–640) in `arXiv:2607.14937v1`.
- **Note**:
  In `arXiv:2607.14937v1`, the nearest-neighbor lookup
  $$\tau(\bm{z}) = \arg\min_{1 \le s \le T_C - 1} \|\bm{c}_s - \bm{z}\|_2$$
  is minimized over prefix indices $s \in \{1, \dots, T_C - 1\}$ so that the successor
  $\bm{c}_{\tau(\bm{z}) + 1}$ is defined, whereas the context distance in Appendix B.4 is defined
  over all $T_C$ context points:
  $$d_{\bm{C}}(\bm{z}) := \min_{1 \le i \le T_C} \|\bm{c}_i - \bm{z}\|_2.$$
  Appendix B.4 writes $d_{\bm{C}}(\bm{z}) = \|\bm{z} - \bm{c}_{\tau(\bm{z})}\|_2$ and deduces that
  for every $\alpha \in [0, 1]$ and arbitrary context sequence $\bm{C}_{1:T_C} \subset \mathbb{R}^N$,
  $d_{\bm{C}}(f_\alpha(\bm{z}_t)) \le d_{\bm{C}}(\bm{z}_t)$ and all orbits remain bounded. When
  the final context point $\bm{c}_{T_C}$ does not coincide with any prefix lookup point
  $\bm{c}_1, \dots, \bm{c}_{T_C - 1}$, both the non-increasing distance inequality (for
  $\alpha \in (0, 1]$) and orbit boundedness at $\alpha = 1$ fail:
  1. For $N = 1$, $T_C = 2$, $\bm{C} = (0, 1)$, $\alpha = 1$, and $\bm{z}_0 = 1$, the sole prefix
     index is $\tau(\bm{z}) = 1$ ($\bm{c}_1 = 0$, $\bm{c}_2 = 1$), so
     $f_1(z) = 1 \cdot (z - 0) + 1 = z + 1$. Thus $\bm{z}_t = t + 1$ diverges linearly, and
     $d_{\bm{C}}(f_1(\bm{z}_0)) = 1 > 0 = d_{\bm{C}}(\bm{z}_0)$.
  2. For $N = 1$, $T_C = 2$, $\bm{C} = (0, 2)$, $\alpha = 1/2 \in [0, 1]$, and $\bm{z}_0 = 2$,
     $f_{1/2}(\bm{z}_0) = \frac{1}{2}(2 - 0) + 2 = 3$, giving
     $d_{\bm{C}}(f_{1/2}(\bm{z}_0)) = 1 > 0 = d_{\bm{C}}(\bm{z}_0)$.
- **Formalized counterexamples**:
  - `Papers.arxiv_2607_14937.erratum_thm4_unbounded_at_one`
    (`Papers/arxiv-2607.14937/DynamicsAndChaos.lean`)
  - `Papers.arxiv_2607_14937.erratum_thm4_dist_increase_lt_one`
    (`Papers/arxiv-2607.14937/DynamicsAndChaos.lean`)
- **Sharp amended statements**:
  1. When $\bm{c}_{T_C} \in \{\bm{c}_1, \dots, \bm{c}_{T_C - 1}\}$ (for example, on any closed
     cycle $\bm{c}_{T_C} = \bm{c}_1$, or when defining $d_{\bm{C}}$ over the prefix lookup set
     $\{\bm{c}_1, \dots, \bm{c}_{T_C - 1}\}$), the identity
     $d_{\bm{C}}(\bm{z}) = \|\bm{z} - \bm{c}_{\tau(\bm{z})}\|_2$ holds identically, yielding
     $d_{\bm{C}}(f_\alpha(\bm{z})) \le |\alpha|\,d_{\bm{C}}(\bm{z})$ for all $\alpha \in \mathbb{R}$
     (`Papers.arxiv_2607_14937.thm_boundedness_dist_step`) and non-increasing distance plus uniform
     orbit boundedness $\|\bm{z}_t\|_2 \le \max_{1 \le s \le T_C - 1} \|\bm{c}_s\|_2 + d_{\bm{C}}(\bm{z}_0)$
     for all $\alpha \in [0, 1]$ (`Papers.arxiv_2607_14937.thm_boundedness_sufficient`).
  2. For $\alpha \in [0, 1)$ strictly less than $1$, every orbit of $f_\alpha$ remains bounded for
     *every* context sequence $\bm{C}_{1:T_C} \subset \mathbb{R}^N$ without any endpoint hypothesis
     (`Papers.arxiv_2607_14937.thm_boundedness_strict_lt_one`).

## Source & Attribution

- **Title**: *A Minimal Interpretable Architecture for Zero-Shot Reconstruction of Dynamical Systems*
- **Author(s)**: Christoph Jürgen Hemmer, Florian Plaswig, Daniel Durstewitz
- **Copyright**: Copyright © 2026 Christoph Jürgen Hemmer, Florian Plaswig, Daniel Durstewitz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.14937 (`arXiv:2607.14937v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Boundary Disclosures

Every mathematical definition, proposition, and theorem in `arXiv:2607.14937v1` (Sections 3.2–3.4,
Section 4.1, Section 4.3, Appendix A.1, Appendix A.4, and Appendix B) is formalized in
`Papers.arxiv_2607_14937` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Theoretical scope vs. empirical benchmarks**: All four main theorems (`thm:uniqueness`,
   `thm:parroting`, `thm:chaos`, `thm:boundedness`), the self-consistency parameter reduction
   (`eq:self-consistent-one-param`), closed-form one-step least-squares regression
   (`eq:linear-regression`, Appendix A.1), piecewise-affine Voronoi cell dynamics (Section 4.3),
   and the exact continuous-time ODE limit (`eq:continuous-limit`, Appendix A.4) are formalized.
   Empirical benchmarks across the $54$ dynamical systems, numerical ODE integrations (Selkov and
   Lorenz-63), and numerical Rosenstein/QR Lyapunov estimations (Sections 4.2–4.3 and
   Appendices A.2–A.3) are out of scope.
2. **Indexing convention**: Context sequences $\bm{C} = (\bm{c}_0, \dots, \bm{c}_{T_C - 1})$ are
   indexed by `Fin T_C` with $2 \le T_C$ (corresponding to $1$-based indexing $1, \dots, T_C$ in
   the source). Nearest-neighbor lookup $\tau(\bm{z})$ (`nnIndex`) ranges over prefix indices
   `Fin (T_C - 1)` so that $\bm{c}_{\tau(\bm{z}) + 1}$ is always well-defined, breaking ties by
   the smallest index (`Section B`).
3. **Theorem 4 terminal context hypothesis (`## Formalization Notes`)**: In Theorem 4 (`thm:boundedness`),
   non-increasing context distance $d_{\bm{C}}(\bm{z}_{t+1}) \le d_{\bm{C}}(\bm{z}_t)$ for
   $\alpha \in [0, 1]$ and boundedness at $\alpha = 1$ require the terminal context point
   $\bm{c}_{T_C - 1}$ to belong to the prefix lookup set $\{\bm{c}_0, \dots, \bm{c}_{T_C - 2}\}$
   (see `## Formalization Notes` for compiling counterexamples when this condition is omitted, the sharp
   amended theorem `thm_boundedness_sufficient`, and unconditional boundedness
   `thm_boundedness_strict_lt_one` for $\alpha \in [0, 1)$).
4. **Theorem 2 delay-embedding injectivity (`thm_parroting_segment`, `thm_parroting_wraparound`)**:
   Both `thm_parroting_segment` and `thm_parroting_wraparound` require `1 ≤ D`, `2 * D + 1 ≤ T_C`,
   the motif-matching hypothesis `τ(z₀) ≤ T_C - 2D - 1`, and
   `hinj : Function.Injective (delayEmbed c D _)`. Injectivity of the delay-embedded context
   ensures that smallest-index tie-breaking in `nnIndex` does not jump back early to an earlier
   duplicate $D$-vector during the sequential motif rollout.
5. **Theorem 3 strict Voronoi interior orbit hypothesis (`thm_chaos_lyapunov_neg`)**:
   While `thm_chaos_terminal_cycle` holds unconditionally for all orbits of $f_0$,
   `thm_chaos_lyapunov_neg` assumes the orbit stays within the union of strict Voronoi interiors
   `strictVoronoiInterior C hT s` (where the nearest neighbor is strictly unique), so that $f_0$ is
   locally constant in a neighborhood of every orbit point, its Fréchet derivative `fderiv` vanishes
   along the entire orbit, and `finiteTimeLyapunov` equals `⊥ < 0` in `WithBot ℝ`.

## Module Overview & Source Correspondence

| Source section & label | Module (`Papers/arxiv-2607.14937/...`) | Main declarations |
|:--- |:--- |:--- |
| Sections 3.2–3.4, 4.3 (`eq:linear-general`, `eq:tau`, `eq:dynabase`, `eq:self-consistent-one-param`) | `Defs.lean` | `ctxIdx0`, `ctxIdx1`, `orthAction`, `nnIndex`, `voronoiCell`, `recursiveAffineNN`, `dynaBase`, `dynaBase_eq_on_voronoiCell`, `dynaBase_reparam`, `selfConsistentDynaBase`, `selfConsistent_iff_beta_eq_neg_alpha`, `dynaBaseOrbit` |
| Section 3.3, Appendix B.1 (`thm:uniqueness`) | `UniquenessAndParroting.lean` | `IsOrthogonalEquivariant`, `IsTranslationEquivariant`, `scalar_of_commute_orthogonalGroup`, `eq_zero_of_fixed_orthogonalGroup`, `thm_uniqueness`, `thm_uniqueness_params`, `dynaBase_orthogonal_and_translation_equivariant` |
| Section 4.1, Appendix B.2 (`thm:parroting`) | `UniquenessAndParroting.lean` | `delayEmbed`, `contextParrotMotif`, `contextParrotStep`, `contextParrotForecast`, `thm_parroting_segment`, `thm_parroting_wraparound` |
| Section 3.4, Appendix A.1 (`eq:linear-regression`) | `UniquenessAndParroting.lean` | `oneStepMSE`, `olsGram11`, `olsGram12`, `olsGram22`, `olsRhs1`, `olsRhs2`, `thm_ols_normal_equations_iff`, `thm_ols_closed_form`, `thm_selfConsistent_ols_closed_form` |
| Section 4.1, Section 4.3, Appendix B.3 (`thm:chaos`) | `DynamicsAndChaos.lean` | `strictVoronoiInterior`, `hasFDerivAt_selfConsistentDynaBase`, `hasFDerivAt_selfConsistentDynaBase_zero`, `thm_chaos_terminal_cycle`, `logOperatorNorm`, `finiteTimeLyapunov`, `thm_chaos_lyapunov_neg` |
| Section 4.1, Appendix B.4 (`thm:boundedness`) | `DynamicsAndChaos.lean` | `contextDist`, `thm_boundedness_dist_step`, `thm_boundedness_sufficient`, `thm_boundedness_strict_lt_one`, `erratum_thm4_unbounded_at_one`, `erratum_thm4_dist_increase_lt_one`, `sawtoothContext`, `sawtooth_orbit_bounded`, `sawtooth_conjugate_doubling`, `sawtooth_lyapunov_eq_log_two` |
| Section 4.1, Appendix A.4 (`eq:continuous-limit`) | `DynamicsAndChaos.lean` | `continuousTimeFlow`, `thm_continuousTime_hasDerivAt`, `thm_continuousTime_steps_discrete`, `thm_continuousTime_limit_at_one`, `thm_continuousTime_nonexistence_nonpos` |

## Verification

- `lake build`
- `lake exe runLinter --no-build`
- `lake exe module-system 'Papers.arxiv_2607_14937'`
- `lake exe axioms --module 'Papers.arxiv_2607_14937'`
