# Zombie Compositions in Assembly Algebras and an Upper Bound on the Size of Chemical Space (`arXiv:2606.21363`)

Lean 4 formalization of Vicent Ribas Ripoll, *"Zombie Compositions in Assembly Algebras and an Upper Bound on the Size of Chemical Space"* (`arXiv:2606.21363` / `arXiv:2606.21363v3`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorems or conditional conjecture hypotheses.

## Source & Attribution

- **Title**: *Zombie Compositions in Assembly Algebras and an Upper Bound on the Size of Chemical Space*
- **Author(s)**: Vicent Ribas Ripoll
- **Copyright**: Copyright © 2026 Vicent Ribas Ripoll (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.21363 (`arXiv:2606.21363` / `arXiv:2606.21363v3`, `zombie_compositions_arxiv.tex`); arXiv math.AG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical coverage**: Covers the definitions, propositions, lemmas, theorems, corollaries, algebraic remarks, and exact DP/coefficient evaluations across Sections 2–8 of `zombie_compositions_arxiv.tex` (`arXiv:2606.21363v3`):
  - Construction systems (`AssemblyAlgebra`), rooted binary assembly trees, construction complexity (`assemblyIndex`), composition morphisms, `m × N` composition matrices, assembly toric ideals (`TauCeti.toricIdeal`), semigroup-algebra quotients, affine toric varieties, depth-stratified fibers, and growth functions (Section 2).
  - Column (`toricMatroid`) and row (`blockMatroid`) vector matroids over `ℚ`, rank-nullity, circuit characterizations, building-block restriction/deletion operations, and support-separating compatibility clique complexes vs. unit-capacity partition matroids (Sections 3 and 8).
  - Analytical bounds on individual construction complexity, recursive self-joining lower bounds, stars-and-bars and size-slice upper bounds, the growth exponent $\rho = \limsup_{a \to \infty} \frac{\log \log N(a)}{a}$, exact growth exponent $\rho = \log 2$ for efficient exponentially growing depth-bounded fibers, and block-matroid constrained growth bounds (Section 4).
  - Connected typed molecular tree assembly (acyclic connected molecular trees closed under single-vertex identification, modeled by `MolGraph`) on `5` atom types (`C, N, O, S, Cl`) and `19` bond types (unconditional exact growth exponent $\rho = \log 2$, zombie emptiness, refined upper bound strictly tighter than unconstrained stars-and-bars) and the `30`-triple, `8`-family bioorthogonal click-chemistry instance on $K_{2,8,8,12}$ (Section 5 and Section 7.3).
  - Valence schemas, ceiling feasibility vs. linear composition polytopes, connected graph and weighted-multigraph soundness (`zero false positives`), full multi-residue rational Ehrhart quasi-polynomiality and leading coefficients, asymptotic convergence of $z(S)$ to the recession-cone volume complement $z_\infty$, strict conservativity $0 < z_\infty < 1$, Varsi simplex-halfspace slicing, and refined zombie-excluding growth bounds (Section 6).
  - Exact rational zombie-generator coefficients for all `19` molecular bond types (`7` efficient, `3` neutral, `9` zombie generators; Table 1), exact kernel-verified Table 2 counts $E_P(S)$ for $S \le 20$ with exact rational fractions at $S = 2, 4, 8$ (`61/190`, `802/1463`, `1099453/1562275`), and exact asymptotic rational value $z_\infty = 1045775949940091 / 1111446023688000 \in (0.9409, 0.9410)$ via Varsi's dynamic program (Section 7.1–7.2).
- **Non-theorem empirical plots**: Monte Carlo Dirichlet sampling (`3 × 10^5` samples) estimates $z_\infty \approx 94.1\%$, while this formalization verifies the exact rational value $z_\infty = 1045775949940091 / 1111446023688000 \approx 0.9409147 \in (0.9409, 0.9410)$ deterministically; fitted empirical exponents (`0.73`) and figure plots in Section 7 are numerical illustrations rather than mathematical theorems, while the analytical properties they illustrate ($0 < z_\infty < 1$, exact $E_P(S)$ for $S \le 20$, strict bound separation $N_{\mathrm{zf}}(a) < N_{\mathrm{all}}(a)$, and exact exponent $\log 2$) are proved formally.
- **Formalization adjustments**: Repairs, refutations, and implicit-convention clarifications relative to `arXiv:2606.21363v3` are documented with standalone compiling witnesses and sharp theorems in [Formalization Notes](#formalization-notes).

## Module Map (`namespace Papers.arxiv_2606_21363`)

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv-2606.21363.lean` | Top-level umbrella re-exporting all modules of the formalization. |
| `Papers/arxiv-2606.21363/ConstructionSystem.lean` | Section 2: `DesignSignature`, `AssemblyAlgebra`, `AssemblyTree`, `assemblyIndex`, `IsCompositionMorphism`, `compositionMatrix`, `assemblyToricIdeal`, `assemblyToricVariety`, `fiber`, `depthFiber`, `subDepthFiber`, `growthFunction`. |
| `Papers/arxiv-2606.21363/ToricMatroid.lean` | Sections 3 & 8: `toricMatroid`, `blockMatroid`, rank/kernel/circuit APIs, `AssemblyAlgebra.restrictBlocks`, restriction/deletion cocircuit rank theorems (Theorem 1), `IsSupportSeparating`, and `toricCompat_clique_eq_indep_iff` (Proposition 14). |
| `Papers/arxiv-2606.21363/GrowthBounds.lean` | Section 4: `individual_complexity_bounds` (Proposition 2), `doublingPartCount`, `growthFunction_lower_bound_vertex_id`, `labelledVertexIdAlgebra` (Theorem 3), `growthFunction_upper_bound_per_fiber` (Theorem 4), `growthExponent`, `growthExponent_bounds` (Corollary 5), `exact_growth_exponent_of_efficient_fiber` (Theorem 6), `IsEssentialBlock`, and `constrained_growth_upper_bound` (Theorem 8). |
| `Papers/arxiv-2606.21363/ZombiePolytope.lean` | Section 6: `ValenceSchema`, `degreeDemand`, `IsValenceFeasible`, `IsZombie`, `linearCoeff`, `compositionPolytope`, `coneSlicePolytope`, graph/multigraph soundness (Lemma 1), and stars-and-bars bounds (Theorem 12 (1)). |
| `Papers/arxiv-2606.21363/PolytopeAsymptotics.lean` | Section 6: Lattice Ehrhart leading coefficients (`ehrhart_leading_coeff`), `interior_projectedConeSimplex_nonempty`, `zombie_fraction_tendsto` (Theorem 12 (2)), `efficient_block_pos_cone_volume` (Remark 7), and `refined_growth_bound` (Theorem 12 (3)). |
| `Papers/arxiv-2606.21363/RationalEhrhart.lean` | Section 6: Full multi-residue rational Ehrhart quasi-polynomiality (`ehrhart_rationalPolytope_quasiPoly`), rational vertex decomposition (`projectedConeSimplex_eq_rational_latticePolytope`), and full Proposition 11 (`ehrhart_projectedConeSimplex`, `twoAtomSchema_ehrhart_quasiPoly`). |
| `Papers/arxiv-2606.21363/SimplexHalfspaceVolume.lean` | Sections 6–7: Normalized simplex-halfspace volume fraction `simplexHalfFrac`, same-sign base cases, coordinate permutation invariance, and zero-weight marginal reduction. |
| `Papers/arxiv-2606.21363/VarsiAlgorithm.lean` | Sections 6–7: Opposite-sign affine slicing identity (`simplexHalfFrac_slice_zero_one`), linear-time rational DP `varsiDP`, and exact evaluation `simplexHalfFrac_eq_varsiDP`. |
| `Papers/arxiv-2606.21363/MolecularSchema.lean` | Sections 6–7: `molecularSchema` (`5` atoms, `19` bonds), exact Table 1 rational coefficients (`7 / 3 / 9` partition), `keteneGraph`, mod-12 ceiling characterization, exact `z_∞ = 1045775949940091 / 1111446023688000` (`∈ (0.9409, 0.9410)`), and `0 < z_∞ < 1`. |
| `Papers/arxiv-2606.21363/MolecularTableCounts.lean` | Section 7.2: Packed polynomial dynamic program verifying exact Table 2 counts `feasibleCount molecularSchema s` for `s ≤ 20`, zombie counts, and exact Table 2 fractions and two-sided intervals at `S = 2, 4, 8`. |
| `Papers/arxiv-2606.21363/MolecularInstance.lean` | Sections 4, 5.1, 6, 7.3: Connected typed molecular tree carrier `MolGraphClass`, vertex-identification `molecularAssemblyAlgebra`, unconditional exact growth exponent $\rho = \log 2$ (Corollary 7), Corollary 9, Corollary 13 (3), and `zombieFreeMolBound < naiveMolBound`. |
| `Papers/arxiv-2606.21363/ClickInstance.lean` | Sections 5.2 & 8: Concrete `30`-triple, `8`-family bioorthogonal click system on $K_{2,8,8,12}$ (Corollary 10 + `76` incompatible independent pairs) and general impossibility counterexamples (`witness7_*`). |
| `Papers/arxiv-2606.21363/ErrataWitnessesCore.lean` | Standalone witnesses for matroid ensemble restriction, isomorphism-class collapse / `n₀ = 2` recurrence, and growth-exponent edge cases (Notes 1–3). |
| `Papers/arxiv-2606.21363/ErrataWitnessesTree.lean` | Standalone counterexamples `bGraph` and $C_3$ for centroid binary edge-assembly depth on max-degree-4 trees and cycles (Note 4). |
| `Papers/arxiv-2606.21363/ErrataWitnessesPolytope.lean` | Standalone counterexamples for ceiling vs. linear slices, Ehrhart quasi-period/degree, ceiling equality failure, and $U_{2,3}$ compatibility (Notes 5–6). |

## Formalization Notes

- **Paper**: Vicent Ribas Ripoll, *Zombie Compositions in Assembly Algebras and an Upper Bound on the Size of Chemical Space*, `arXiv:2606.21363` (`arXiv:2606.21363v3`, `zombie_compositions_arxiv.tex`).
- **Verification**: Every witness and repaired statement referenced below is proved in `Papers.arxiv_2606_21363` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Block-Matroid Restriction and Ensemble Sub-Restriction

- **Source location**: Section 3, Theorem 1 and Section 4, Theorem 8 (item (2)).
- **Formalization note**:
  1. Item (1) of Theorem 1 writes "The toric matroid of $\mathcal{S}'$ is the restriction $M^*|_{\mathrm{BB}'}$", whereas $M^*$ denotes the block (row) matroid on $\mathrm{BB}$ rather than the column matroid $M$; moreover, restricting a finite ensemble $\mathcal{X}$ to objects supported entirely on $\mathrm{BB}'$ can discard objects using excluded blocks and reduce rank strictly below $r(M^*|_{\mathrm{BB}'})$.
  2. Theorem 1 (2) and Theorem 8 (2) characterize rank preservation $r(M^*|_{\mathrm{BB}'}) = r(M^*)$ by the absence of cocircuits of $M^*$ in $\mathrm{BB} \setminus \mathrm{BB}'$ (reducing to the coloop condition for single-block deletions). `witness1_coloop_rank_drop` (`ErrataWitnessesCore.lean`) and `coupledPairBlocks_drop_no_coloop` (`ToricMatroid.lean`) illustrate why the cocircuit condition is strictly sharper than coloop absence when two or more blocks are excluded.
- **Witnesses**: `witness1_ensemble_restriction_mismatch` and `witness1_coloop_rank_drop` (`ErrataWitnessesCore.lean`), together with `coupledPairBlocks_drop_no_coloop` (`ToricMatroid.lean`).
- **Formalized statements**: `blockMatroid_restrict_eq_delete`, `blockMatroid_deleteElem_rank_lt_iff`, `blockMatroid_restrict_rank_eq_iff_spanning`, `blockMatroid_restrict_rank_eq_iff_forall_isCocircuit`, and `blockMatroid_subensemble_rank_le` (`ToricMatroid.lean`), plus `constrained_blockMatroid_rank_eq_iff_cocircuit` and `constrained_blockMatroid_singleton_compl_rank_eq_iff` (`GrowthBounds.lean`).

---

### 2. Recursive Self-Joining Lower Bound: Labelled Paths and `n₀ ≥ 2` Convention

- **Source location**: Section 4, Theorem 3.
- **Formalization note**:
  1. Theorem 3 states the recursive self-joining lower bound for labelled assembly paths $P(a)$ (with the subsequent remark noting that distinct paths can yield isomorphic objects and thus $P(a)$ does not directly bound $N(a)$). In Lean, the product and quadratic-log lower bounds are formalized for `growthFunction` under explicit disjointness `hdisj` (`growthFunction_ge_mul_prod_nu`, `growthFunction_lower_bound_vertex_id`) and instantiated on the labelled vertex-identification system `labelledVertexIdAlgebra`. For unlabelled isomorphism classes, `witness2_k2_vertex_identify_collapse`, `witness2_star_lower_bound_fails`, and `witness2_star_asymptotic_fails` confirm the collapse noted in the remark after Theorem 3.
  2. The proof of Theorem 3 substitutes $n_i = 2^i + 1$ into $n_i = 2 n_{i-1} - 1$, which implicitly assumes atomic part-count $n_0 = 2$ (or $n_0 \ge 2$; `n_0 = 1` yields $n_i = 1$ for all $i$).
- **Witnesses**: `witness2_n0_recurrence`, `witness2_k2_vertex_identify_collapse`, `witness2_star_lower_bound_fails`, and `witness2_star_asymptotic_fails` (`ErrataWitnessesCore.lean`).
- **Formalized statements**: `doublingPartCount_eq`, `growthFunction_ge_mul_prod_nu`, `growthFunction_lower_bound_vertex_id`, and `labelledVertexIdAlgebra_growthFunction_lower_bound` (`GrowthBounds.lean`), establishing the product and quadratic-log lower bounds for labelled recursive self-joining systems with $n_0 \ge 2$.

---

### 3. Growth Exponent Bounds and Sub-Doubly-Exponential Characterization

- **Source location**: Section 4, Corollary 5.
- **Formalization note**: Corollary 5 establishes $0 \le \rho \le \log 2$ and doubly-exponential sufficiency for $\rho = \log 2$. In Lean, `growthExponent_bounds` explicitly records the `IsBoundedUnder` and `IsCoboundedUnder` hypotheses under `∀ᶠ a, 2 ≤ growthFunction S a`, and `tendsto_rhoSeq_of_doubly_exponential` proves doubly-exponential sufficiency. In addition, `growthExponent_eq_log_two_iff` provides an exact `iff` characterization in terms of sub-exponentially growing bases $1 < b < 2$: `witness3_zero_growth_exponent` exhibits a single-exponential system with $\rho = 0$, and `witness3_sub_doubly_exponential_log2` exhibits a sub-doubly-exponential system $N(a) = \lceil \exp(2^a / (a + 1)) \rceil$ achieving $\rho = \log 2$ even though $\log N(a) / 2^a \to 0$.
- **Witnesses**: `witness3_zero_growth_exponent` and `witness3_sub_doubly_exponential_log2` (`ErrataWitnessesCore.lean`).
- **Formalized statements**: `growthExponent_bounds`, `growthExponent_pos_of_iterated_exp`, `tendsto_rhoSeq_of_doubly_exponential`, and `growthExponent_eq_log_two_iff` (`GrowthBounds.lean`).

---

### 4. Centroid Binary Assembly-Depth Bound on Bounded-Degree Trees

- **Source location**: Section 4, proof of Theorem 6 and proof of Corollary 7.
- **Statement discrepancy**: To pass from exponential fiber size $|\mathrm{Fib}(\alpha_S)| \ge \gamma_{\min}^S$ to the depth-bounded growth function $N(a)$, the proof asserts that every connected graph $G$ with $S$ edges admits a vertex-identification assembly tree of depth at most $\lceil \log_2 S \rceil + C$ (with $C = 2$ for trees of maximum degree $4$). Cycles such as $C_3$ do not decompose under single-vertex identification, and even among trees of maximum degree at most $4$, the rooted ternary tree family $B_k$ with $S_k = (3^{k+1} - 1)/2$ edges has exact binary vertex-identification depth $2k = \frac{2}{\log_2 3} \log_2 S_k + O(1) \approx 1.2619 \log_2 S_k$, which exceeds $\lceil \log_2 S_k \rceil + C$ for every constant $C$ (and at $k = 9$, $S_9 = 29{,}524$, requires depth $18 > \lceil \log_2 29{,}524 \rceil + 2 = 17$).
- **Counterexamples**: `bGraph_exact_depth`, `witness4_centroid_bound_fails`, `witness4_molecular_c2_counterexample`, and `witness4_cycle_not_vertex_identified` (`ErrataWitnessesTree.lean`).
- **Repaired statements**: `exact_growth_exponent_of_efficient_fiber` (`GrowthBounds.lean`), formulating the hypothesis directly on depth-bounded fibers $\mathrm{Fib}_{\le k + C}(\alpha_k)$, and `molecular_growth_exponent_eq_log_two` (`MolecularInstance.lean`), which proves $\rho = \log 2$ unconditionally for the $19$-bond molecular graph assembly system (connected typed molecular trees closed under single-vertex identification) by constructing an explicit dyadic family of pairwise non-isomorphic pure `C-C` trees of maximum degree $4$ assembled in depth at most $\log_2 S$.

---

### 5. Linear Polytope vs. Ceiling Feasibility, Ehrhart Quasi-Period/Degree, and Equality Conditions

- **Source location**: Section 6, Definition 11, Proposition 11, Theorem 12 (items (1)–(2)), and Remark 7.
- **Statement discrepancy**:
  1. `P_{\mathrm{val}}` (`compositionPolytope`, Definition 11) omits the ceilings of the valence-feasibility inequality, defining the linear relaxation $\sum_t d_t(x)/v_t \le |x| + 1$; integer points in $P_{\mathrm{val}}$ need not satisfy exact ceiling feasibility at small $S$.
  2. In Proposition 11, the inhomogeneous $+ 1$ constant term shifts the rational slice as $S$ varies, so the quasi-period can exceed $\mathrm{lcm}(v_1, \dots, v_p)$, and when all building blocks are strong zombie generators the recession slice is empty so the degree is strictly less than $m - 1$. Full degree-$m - 1$ Ehrhart quasi-polynomiality holds under `∃ j₀, IsEfficientBlock V j₀`, and the asymptotic ratio limit requires `∃ j, linearCoeff V j ≠ 0`.
  3. In Theorem 12 item (1), ceiling count equality $E_P(S) = \binom{S+m-1}{m-1}$ can fail even when $c_i \le 0$ for all $i$ (due to ceiling rounding on neutral blocks), while linear count equality holds for all $S \ge 1$ iff $c_i \le 0$ for all $i$ (`linearFeasibleCount_eq_choose_iff_all_nonpos`), and ceiling count equality holds iff $c_i \le 0$ for all $i$ when all valences equal $1$ (`feasibleCount_eq_choose_iff_of_valence_one`).
- **Counterexamples**: `witness5_slice_mismatch`, `witness5_ehrhart_period_fails`, `witness5_ehrhart_degree_fails`, and `witness5_zombie_iff_nonpos_fails` (`ErrataWitnessesPolytope.lean`).
- **Repaired statements**: `linearFeasibleCount_eq_choose_iff_all_nonpos` and `feasibleCount_eq_choose_iff_of_valence_one` (`ZombiePolytope.lean`), `ehrhart_rationalPolytope_quasiPoly` and `ehrhart_projectedConeSimplex` (`RationalEhrhart.lean`), together with `ehrhart_leading_coeff`, `zombie_fraction_tendsto`, and `efficient_block_pos_cone_volume` (`PolytopeAsymptotics.lean`).

---

### 6. Compatibility Clique Complex vs. Unit-Capacity Partition Matroids

- **Source location**: Section 8, Proposition 14.
- **Statement discrepancy**: Part (1) requires that all ensemble compositions be nonzero (equivalently, `toricMatroid` is loopless, since a zero composition vector forms a singleton clique while being dependent over $\mathbb{Q}$). Part (2) states that $\mathcal{C} = M$ holds if and only if $M$ is a partition matroid and compatibility equals non-proportionality; because partition matroids include uniform matroids $U_{k,n}$ of capacity $k \ge 2$ (such as $U_{2,3}$ realized by $(1,0), (0,1), (1,1) \in \mathbb{N}^2$, where all pairs are non-proportional and independent yet the triple is dependent), exact equality characterizes **unit-capacity** partition matroids (`Matroid.IsUnitPartitionMatroid`).
- **Counterexamples**: `witness6_partition_not_unit` (`ErrataWitnessesPolytope.lean`) and `u23Blocks_not_clique_eq_indep` (`ToricMatroid.lean`).
- **Repaired statements**: `toricMatroid_indep_of_isClique`, `cliqueNum_le_toricMatroid_rank`, and `toricCompat_clique_eq_indep_iff` (`ToricMatroid.lean`).

---

### 7. Bioorthogonal Click-Chemistry Toric Generators, Clique Stratification, and Family Deletions

- **Source location**: Section 5.2, Corollary 10 (items (2)–(4)) and Section 2, Definition 7.
- **Statement discrepancy**:
  1. Item (2) states that for $A \in \mathbb{N}^{8 \times 30}$ of rank $r = 8$, the assembly toric ideal $I_A \subset k[t_1, \dots, t_{30}]$ has $2$ generators. Evaluating partial derivatives at $(1, \dots, 1) \in V(I_A)$ maps any generating set of $I_A$ onto a spanning set of $\ker_{\mathbb{Q}}(A)$, which has dimension $30 - 8 = 22$; hence every generating set of $I_A$ has at least $22$ elements.
  2. Item (3) writes "The growth function $N_k = 30, 312, 1280, 1536, 0$ for $k = 1, \dots, 5$." Under Definition 7, the cumulative growth function $N(a)$ is monotone non-decreasing and cannot drop from $1536$ to $0$; rather, $30, 312, 1280, 1536, 0$ are the exact counts of compatible $k$-cliques of sizes $k = 1, \dots, 5$ in the compatibility graph $K_{2,8,8,12}$ (yielding cumulative depth-bounded counts $N(0) = 30$, $N(1) = 342$, and $N(a) = 3158$ for $a \ge 2$).
  3. Item (4) states that removing *any* of the $8$ click families drops both the block-matroid rank and the maximal orthogonality $\omega$. While all $8$ families are coloops of $U_{8,8}$ (so removing any family reduces the rank from $8$ to $7$), any maximum clique of size $\omega = 4$ meets at most $4$ of the $8$ families, so at least $4$ family removals leave $\omega = 4$ unchanged.
- **Counterexamples**: `witness7_toricIdeal_generators_ge_22`, `witness7_toricIdeal_not_two_generators`, `witness7_growthFunction_not_zero_at_five`, and `witness7_family_removal_preserves_cliqueNum` (`ClickInstance.lean`).
- **Repaired statements**: `clickCompositionMatrix_rank`, `clickToricIdeal_span_22` (minimal $22$-binomial generating set), `clickToricQuotient_equiv` ($\mathbb{Q}[t_1,\dots,t_{30}]/I_A \cong \mathbb{Q}[x_1,\dots,x_8]$), `clickCliqueCount_values`, `clickAssemblyAlgebra_growthFunction`, `clickBlockMatroid_eq_unif`, `clickCompatGraph_family_deletion_cliqueNum`, and `click_incompatible_indep_pairs` (`ClickInstance.lean`).
