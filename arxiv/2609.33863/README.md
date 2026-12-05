# Interactive Torus Parametrization of the One-Dimensional Fibonacci Quasicrystal (`arXiv:2609.33863`)

Lean 4 formalization of Mykhailo Koreshkov and Maryna Nesterenko, *"Interactive Torus Parametrization of the One-Dimensional Fibonacci Quasicrystal"* (`arXiv:2609.33863`, `math.DS`), adapted from `main.tex` under CC BY 4.0.

## Formalization Notes

The notes below record three mathematical discrepancies identified while formalizing Mykhailo Koreshkov and Maryna Nesterenko, *"Interactive Torus Parametrization of the One-Dimensional Fibonacci Quasicrystal"* (`arXiv:2609.33863`, compiled source `main.tex`). Each item includes a verified counterexample in [ErrataWitnesses.lean](Papers/arxiv_2609_33863/ErrataWitnesses.lean) and the sharp corrected statement proved in the formalization.

---

### 1. Squared norm of the physical and internal basis vectors (`main.tex`, Section 4, line 382)

- **Source location**: `main.tex`, line 382 (prose immediately preceding Eq. `\eqref{eq:coord_transform}`).
- **Note**: The text writes $\|e_{\mathrm{phys}}\|^2 = \|e_{\mathrm{int}}\|^2 = 1 + \tau^{-2} = 2 + \tau^{-1}$ for $\tau = (1 + \sqrt{5})/2$, $e_{\mathrm{phys}} = (1, \tau^{-1})^{\top}$, and $e_{\mathrm{int}} = (-\tau^{-1}, 1)^{\top}$. Since $\tau^2 = \tau + 1$ implies $\tau^{-2} = 1 - \tau^{-1}$, the actual squared norm is $1 + \tau^{-2} = 2 - \tau^{-1} \neq 2 + \tau^{-1}$ (note that Eq. `\eqref{eq:coord_transform}` itself uses the exact denominator $1 + \tau^{-2}$).
- **Lean counterexample**: `Papers.arxiv_2609_33863.norm_sq_fibPhysVec_ne_two_add` in [ErrataWitnesses.lean](Papers/arxiv_2609_33863/ErrataWitnesses.lean) proves `‖fibPhysVec‖ ^ 2 ≠ 2 + Real.goldenRatio⁻¹`.
- **Formalized statement**: `Papers.arxiv_2609_33863.norm_sq_fibPhysVec`, `norm_sq_fibIntVec`, and `one_add_inv_goldenRatio_sq` in [FibonacciGeometry.lean](Papers/arxiv_2609_33863/FibonacciGeometry.lean) prove `‖fibPhysVec‖ ^ 2 = ‖fibIntVec‖ ^ 2 = 1 + Real.goldenRatio⁻¹ ^ 2 = 2 - Real.goldenRatio⁻¹`.

---

### 2. Openness of `(R, ε)`-neighborhoods in the local topology (`main.tex`, Section 3, lines 286–294)

- **Source location**: `main.tex`, lines 286–294.
- **Note**: The text states that the local topology on Delone sets is defined by the *base of open sets* $U_{R,\varepsilon}(A) = \{B \mid B \cap B_R(0) \subset A + B_\varepsilon(0),\ A \cap B_R(0) \subset B + B_\varepsilon(0)\}$ using the open ball $B_R(0)$. Because $B_R(0)$ is open, a point of $B$ on the boundary sphere $\partial B_R(0)$ can enter $B_R(0)$ under an arbitrarily small perturbation in the local topology: for $A = 3\mathbb{Z} \subset \mathbb{R}$, $B = 3\mathbb{Z} \cup \{1\}$ satisfies $B \in U_{1, 1/2}(A)$ (since $1 \notin B_1(0)$), whereas for every $R', \varepsilon' > 0$ the perturbed set $C = 3\mathbb{Z} \cup \{1 - \delta\}$ with $\delta = \min(1/4, \varepsilon'/2)$ lies in $U_{R',\varepsilon'}(B)$ yet fails $C \cap B_1(0) \subset A + B_{1/2}(0)$. Thus $\{U_{R,\varepsilon}(A) \mid R > 0, \varepsilon > 0\}$ is a fundamental neighborhood basis at $A$ (generating a uniform topology) rather than a collection of open sets.
- **Lean counterexample**: `Papers.arxiv_2609_33863.localNbhd_not_isOpen` in [ErrataWitnesses.lean](Papers/arxiv_2609_33863/ErrataWitnesses.lean) proves `¬ IsOpen {B : DeloneSpace 1 (1 / 2) 3 | localClose 1 (1 / 2) threeIntDelone.1 B.1}`.
- **Formalized statement**: `Papers.arxiv_2609_33863.nhds_hasBasis_localClose` and `mem_nhds_localClose` in [DeloneHull.lean](Papers/arxiv_2609_33863/DeloneHull.lean) prove that `fun p : ℝ × ℝ ↦ {B | localClose p.1 p.2 A.1 B.1}` is a filter basis of `𝓝 A` indexed by `0 < R` and `0 < ε`.

---

### 3. Local hull versus local indistinguishability class without repetitivity (`main.tex`, Section 3, line 314)

- **Source location**: `main.tex`, line 314 (following Proposition 1, `\ref{prop:lemma1}`).
- **Note**: The text states without a repetitivity hypothesis that the local hull $X(\Lambda)$ consists of all Delone sets locally indistinguishable from $\Lambda$. While Proposition 1 (`\ref{prop:lemma1}`) correctly describes $X(\Lambda)$ via occurrence of local configurations, equality with the local indistinguishability class requires $\Lambda$ to be *repetitive* (or minimal). For the finite-local-complexity, non-repetitive Delone set $\Lambda = \mathbb{Z} \setminus \{0\} \subset \mathbb{R}$, translating $\Lambda$ by $N + 1$ shows that the full integer lattice $\mathbb{Z}$ lies in $X(\Lambda)$, yet $\mathbb{Z}$ is not locally indistinguishable from $\Lambda$ because the patch $\mathbb{Z} \cap B_{3/2}(1) = \{0, 1, 2\}$ of three consecutive unit-spaced points never occurs in $\mathbb{Z} \setminus \{0\}$.
- **Lean counterexample**: `Papers.arxiv_2609_33863.puncturedIntGrid_in_hull_not_locallyIndistinguishable` in [ErrataWitnesses.lean](Papers/arxiv_2609_33863/ErrataWitnesses.lean) proves `intGridDeloneOne ∈ localHull puncturedIntGridDelone ∧ ¬ LocallyIndistinguishable puncturedIntGridDelone.1 intGridDeloneOne.1`.
- **Formalized statement**: In [DeloneHull.lean](Papers/arxiv_2609_33863/DeloneHull.lean), `mem_localHull_iff_patches_occur` characterizes `Λ' ∈ localHull Λ` in general by every finite centered patch of `Λ'` occurring up to translation in `Λ`, and `mem_localHull_iff_locallyIndistinguishable` proves `Λ' ∈ localHull Λ ↔ LocallyIndistinguishable Λ.1 Λ'.1` under `IsRepetitive Λ.1`.

## Source & Attribution

- **Title**: *Interactive Torus Parametrization of the One-Dimensional Fibonacci Quasicrystal*
- **Authors**: Mykhailo Koreshkov, Maryna Nesterenko
- **Identifier**: `arXiv:2609.33863` (<https://arxiv.org/abs/2609.33863>, `math.DS`), compiled from `main.tex`
- **Copyright & License**: Original paper copyright (c) 2026 the author(s), licensed under Creative Commons Attribution 4.0 International (`CC BY 4.0`, <https://creativecommons.org/licenses/by/4.0/>, legal code at <https://creativecommons.org/licenses/by/4.0/legalcode>), provided without warranties.
- **Adaptation Notice**: This Lean 4 formalization is an AI-generated adapted work translating the mathematical definitions, statements, and proofs of the source paper into Lean 4. No endorsement by the original authors is implied.

## Scope

- **Mathematical scope**: Formalizes all mathematical definitions, equations, and propositions in Sections 1–4 of `arXiv:2609.33863` on canonical Mathlib Euclidean spaces (`EuclideanSpace ℝ (Fin d)`), `ℤ`-lattices (`IsZLattice`), and quotient topological groups. The interactive Python/Jupyter GUI widgets in Section 4 are software tooling rather than mathematical statements, and the discrete Fourier-sum and fast Fourier transform extensions mentioned in Section 5 are explicitly noted as future work in the source paper.
- **Source discrepancies**: Three minor mathematical discrepancies in `main.tex` are documented with formal counterexamples and sharp amended statements in `## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| [Papers/arxiv_2609_33863.lean](Papers/arxiv_2609_33863/) | Top-level barrel module importing all formalization components |
| [FibonacciGeometry.lean](Papers/arxiv_2609_33863/FibonacciGeometry.lean) | Golden ratio `τ`, metallic means `x² = m x + 1`, basis vectors `e_phys` and `e_int`, coordinate maps `(u, v) ↔ (x, y)` (Eq. 1), Voronoi window `W`, two-tile step sequences, and boundary criterion at `(1/2, 1/2)` |
| [DeloneHull.lean](Papers/arxiv_2609_33863/DeloneHull.lean) | Delone sets, patches, local indistinguishability, finite local complexity, repetitivity, local topology, compactness and translation action on `X(Λ)` (Proposition 2), patch/LI characterizations (Proposition 1), and `X(ℤ^d)` |
| [CutAndProject.lean](Papers/arxiv_2609_33863/CutAndProject.lean) | Difference sets, locally finite Dirac combs, dual lattices and density, regular cut-and-project schemes, model sets `Λ(W)`, shifted model sets `Λ_{(a,b)}`, Delone property of model sets, and Fibonacci specialization |
| [TorusParametrization.lean](Papers/arxiv_2609_33863/TorusParametrization.lean) | Quotient torus `(E_phys × E_int) / L̃` and Haar measure, density of the physical line (Proposition 3), sandwich uniqueness/existence, continuity, surjectivity, Haar-a.e. injectivity, and translation equivariance of `β : X(Λ) → 𝕋^{2d}` (Proposition 4), and singular locus |
| [FibonacciTorus.lean](Papers/arxiv_2609_33863/FibonacciTorus.lean) | Homeomorphism `ℝ^d / ℤ^d ≃ₜ X(ℤ^d)`, fundamental cell identification `[0, 1)² ≃ CapTorus`, Fibonacci torus parametrization `fibTorusParam`, and non-uniqueness of the singular fiber at `(1/2, 1/2)` |
| [ErrataWitnesses.lean](Papers/arxiv_2609_33863/ErrataWitnesses.lean) | Formal counterexamples on genuine carriers for the discrepancies in `main.tex` lines 286–294, 314, and 382 |

## Source-to-Lean Fidelity Table

| Source Location (`main.tex`) | Informal Statement | Lean Module | Lean Declaration(s) | Binder / Carrier Notes | Fidelity |
|:--- |:--- |:--- |:--- |:--- |:--- |
| Sec. 1, lines 102–148 | Cut-and-project scheme `(L̃, E_phys, E_int)` and regular model set `Λ(W)` | `CutAndProject.lean` | `CutAndProjectScheme`, `IsRegularWindow`, `modelSet`, `isDeloneSet_modelSet` | Canonical `EuclideanSpace ℝ (Fin d)` / `(Fin p)` and `IsZLattice ℝ` | Faithful |
| Sec. 1, lines 154–179 | Dirac comb `ω_X`, dual lattice `Γ*`, lattice density `1 / \|det B\|`, Delone set definition | `CutAndProject.lean`, `DeloneHull.lean` | `diracComb`, `isLocallyFiniteMeasure_diracComb_of_isUniformlyDiscrete`, `dualLattice`, `latticeDensity`, `latticeDensity_eq_inv_abs_det`, `IsDeloneWith`, `IsDeloneSet` | Canonical `Measure.sum Measure.dirac` and `ZLattice.covolume` | Faithful |
| Sec. 2, lines 234–247 | Golden ratio `τ`, metallic means `x² = m x + 1`, `e_phys`, `e_int`, Voronoi window `W`, two-tile steps | `FibonacciGeometry.lean` | `metallicMean`, `metallicMean_sq`, `fibPhysVec`, `fibIntVec`, `inner_fibPhysVec_fibIntVec`, `fibWindow`, `isRegularWindow_fibWindow1D`, `fib_staircase_next_step`, `fibTileAt`, `fibStepSeq` | Exact `Real.goldenRatio` (`τ = (1 + √5)/2`) and `EuclideanSpace ℝ (Fin 2)` | Faithful |
| Sec. 3, lines 270–282 | Inf/sup Delone characterization and local indistinguishability equivalence relation | `DeloneHull.lean` | `isDeloneSet_iff_sInf`, `LocallyIndistinguishable`, `equivalence_locallyIndistinguishable` | `sInf`/`sSup` characterization proved equivalent to `(r, R)`-Delone | Faithful |
| Sec. 3, lines 283–303 | Local topology `(R, ε)`-neighborhoods `U_{R,ε}(A)`, local hull `X(Λ)`, finite local complexity | `DeloneHull.lean` | `localClose`, `localNbhd`, `DeloneSpace`, `nhds_hasBasis_localClose`, `localHull`, `HasFiniteLocalComplexity` | Neighborhood basis formalized accurately (see `## Formalization Notes` §2) | Faithful |
| Sec. 3, Prop. 1 (`prop:lemma1`, lines 304–307, 314) | Local hull characterization by patch occurrence and LI class under repetitivity | `DeloneHull.lean` | `mem_localHull_iff_patches_occur`, `mem_localHull_iff_locallyIndistinguishable`, `IsRepetitive` | Explicit `IsRepetitive` hypothesis included for LI-class equality (see `## Formalization Notes` §3) | Faithful |
| Sec. 3, Prop. 2 (lines 309–312) | Compactness of `X(Λ)` and continuity of lifted `ℝ^d`-translation action | `DeloneHull.lean` | `instCompactSpaceDeloneSpace`, `isCompact_localHull`, `continuous_vadd_deloneSpace`, `vadd_mem_localHull` | Tychonoff product embedding `deloneEmbed` into `((Fin d → ℚ) → Icc 0 R)` | Faithful |
| Sec. 3, lines 316–319 | Local hull of `ℤ^d` is the torus `ℝ^d / ℤ^d` | `DeloneHull.lean`, `FibonacciTorus.lean` | `localHull_intGridDelone`, `intGridTorus`, `intGridTorusHomeomorph` | Explicit homeomorphism `ℝ^d ⧸ intGridAddSubgroup d ≃ₜ localHull (intGridDelone d)` | Faithful |
| Sec. 3, lines 322–335 | Shifted model sets `Λ_{(a,b)}`, quotient torus `(E_phys × E_int) / L̃`, and `[0, 1)²` fundamental cell | `CutAndProject.lean`, `TorusParametrization.lean`, `FibonacciTorus.lean` | `shiftedModelSet`, `shiftedModelSet_eq_of_sub_mem`, `CapTorus`, `fibFundamentalCell`, `fibFundamentalCellEquiv` | General `(d, p)` quotient torus and `[0, 1)²` bijection for `ℤ²` | Faithful |
| Sec. 3, Prop. 3 (`prop_moody`, lines 341–343) | Density of physical orbit `{(t, 0)_L \| t ∈ E_phys}` in `(E_phys × E_int) / L̃` | `TorusParametrization.lean` | `denseRange_torusPhysLine` | Proved from density of `π_int(L̃)` in `E_int` | Faithful |
| Sec. 3, Prop. 4 (`prop_s_b`, lines 346–356) | Continuous torus parametrization `β : X(Λ) → 𝕋^{2d}` (surjective, Haar a.e. injective, equivariant) | `TorusParametrization.lean`, `FibonacciTorus.lean` | `torusParam`, `continuous_torusParam`, `surjective_torusParam`, `ae_subsingleton_preimage_torusParam`, `torusParam_vadd`, `torusParam_vadd_base`, `fibTorusParam` | Constructed via sandwich `Λ_{(a,b)}(int W) ⊆ Λ' ⊆ Λ_{(a,b)}(cl W)` under `closure (interior W) = closure W` | Faithful |
| Sec. 3–4, lines 358–362, 450–464 | Singular locus `∂π_int⁻¹(W)` and non-uniqueness of the fiber over `(1/2, 1/2)` | `TorusParametrization.lean`, `FibonacciGeometry.lean`, `FibonacciTorus.lean` | `torusSingularSet`, `singular_of_not_subsingleton_preimage`, `torusHaarMeasure_torusSingularSet_eq_zero`, `fib_half_half_boundary_iff`, `fib_half_half_singular_fiber` | Exhibits explicit `Λ₁ ≠ Λ₂` in `X(Λ)` with `β(Λ₁) = β(Λ₂) = (1/2, 1/2)_L` | Faithful |
| Sec. 4, Eq. (1) (`eq:coord_transform`, lines 382–393) | Coordinate transformation between `(x, y)` and `(u, v)` | `FibonacciGeometry.lean` | `uvToXY`, `xyToUV`, `xyToUV_uvToXY`, `uvToXY_xyToUV`, `fibCoordEquiv`, `norm_sq_fibPhysVec` | Uses exact squared norm `1 + τ⁻² = 2 - τ⁻¹` (see `## Formalization Notes` §1) | Faithful |
