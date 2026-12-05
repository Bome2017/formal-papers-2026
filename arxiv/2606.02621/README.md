# A Fibonacci Theorem for Collatz Trajectories via Modular Graph Structure

Formalization in Lean 4 (under standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`, with zero `sorry` and zero additional axioms) of:

- Manuel-Alejandro Reyes Jiménez, *"A Fibonacci theorem for Collatz trajectories via modular graph structure"*, `arXiv:2606.02621` (2026).

## Source & Attribution

- **Title**: *A Fibonacci theorem for Collatz trajectories via modular graph structure*
- **Author(s)**: Manuel-Alejandro Reyes Jiménez
- **Copyright**: Copyright © 2026 Manuel-Alejandro Reyes Jiménez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.02621 (`arXiv:2606.02621`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization proves every definition, lemma, proposition, theorem, corollary, and concrete example of `arXiv:2606.02621` unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Binary & Modular Encodings (`Papers.arxiv_2606_02621.BinaryEncoding`, `Papers.arxiv_2606_02621.ModularGraph`)**:
  - Accelerated Collatz map $T : \mathbb{Z} \to \mathbb{Z}$ (`collatzInt`), binary parity encoding $C^m(n)$ (`binaryEncoding`), Hamming weight $s$, partial weights $r(i)$, and corrective residue $R(C^m(n))$ (`correctiveResidue`).
  - Structural identity $2^m T^m(n) = 3^s n + R(C^m(n))$, explicit summation and recursive formulas, concrete verification for $n = 11, m = 4$, period-$2^m$ periodicity, bijection $\Phi_m : \{1, \dots, 2^m\} \simeq \{0, 1\}^m$, antisymmetry under $+2^m$, arithmetic translation laws, and the rational cycle equation $n = R(C^m(n)) / (2^m - 3^s)$.
  - Twelve-arc modular Collatz digraph $G$ on $\mathbb{Z}/6\mathbb{Z}$ (`modularGraph`), transition map $\tau(n) = (n \bmod 6, T(n) \bmod 6)$, modular levels $h_i(n)$ and encodings $H^m(n)$, length-$m$ modular paths $\mathcal{P}_m(G)$, induced paths $\mathcal{G}_m(n)$, explicit bijection $\Psi_m : \{1, \dots, 6 \cdot 2^m\} \simeq \mathcal{P}_m(G)$, period-$6 \cdot 2^m$ periodicity, and modular antisymmetry under $\mathrm{lcm}(6, 2^m) = 3 \cdot 2^m$.
- **Graph Structure & Spectral Hierarchy (`Papers.arxiv_2606_02621.GraphStructure`)**:
  - Decomposition of $G$ into three strongly connected components $V_1 = \{0\}$, $V_2 = \{3\}$, and the unique absorbing (sink) component $V_3 = \{1, 2, 4, 5\}$ (`G'`).
  - Complete classification of the six simple directed cycles of $G$ up to cyclic rotation, showing no simple cycle has length $\ge 4$.
  - Avoiding subgraphs $\mathcal{H}_v = G' \setminus \{v\}$, digraph isomorphism $\mathcal{H}_4 \cong \mathcal{H}_1$, exact characteristic polynomials, exact real spectral radii $\rho(G') = 2$, $\rho(\mathcal{H}_4) = \rho(\mathcal{H}_1) = \varphi = (1 + \sqrt{5})/2$, $\rho(\mathcal{H}_5) = \sqrt{2}$, $\rho(\mathcal{H}_2) = 1$, and strict hierarchy $1 < \sqrt{2} < \varphi < 2$.
- **Modular Paths, Cycle Separation, Flow Conservation & Fibonacci Theorem (`Papers.arxiv_2606_02621.ModularPaths`, `Papers.arxiv_2606_02621.CycleFlow`, `Papers.arxiv_2606_02621.FibonacciCounting`)**:
  - Modular path theorem for $+2^m$ and $+2^{m+1}$, separation of length-$m$ cycles by multiples of $6 \cdot 2^m$ in progressions of step $2^m$, $2$-adic level rigidity for $i \ge v_2(n) + 2$, and confinement of odd orbits from level $2$ onwards to $G'$.
  - Forced alternating descent in $\mathcal{H}_5 \setminus \{4\}$, indispensability of vertex $2$ in every positive cycle of $T$, flow conservation $n_2 = n_1 + n_4$ with unique determination of $(n_1, n_2, n_4, n_5)$ from $(m, s, n_1)$, and the quantitative lower bound $n_2 > \frac{m(1 - \log_3 2)}{2} > 0.1845\,m > 0.18\,m$.
  - Exact Fibonacci powers $A_{\mathcal{H}_4}^n$, Lucas-number trace $\mathrm{tr}(A_{\mathcal{H}_4}^n) = L_n$, entry sum $F_{n+4}$, exact Fibonacci count $F(m + 1)$ of odd integers in $\{1, \dots, 2^m\}$ avoiding vertex $4$ (and vertex $1$) during steps $2, \dots, m$, explicit verification for $m = 4$, Binet asymptotic equivalence $F(m + 1)/2^{m - 1} \sim \frac{2\varphi}{\sqrt{5}}(\varphi/2)^m \to 0$, and exponential zero-density decay across all four vertices of $G'$.

## Section-to-Module Mapping

| Source Section (the source archive) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2 (`sec2_new.tex`, `\label{sec:binary}` — binary encoding) | `Papers.arxiv_2606_02621.BinaryEncoding` | `collatzInt`, `binaryEncoding`, `correctiveResidue`, `two_pow_mul_iterate_collatzInt`, `phiEquiv`, `collatzParityBit_add_two_pow`, `iterate_collatzInt_add_mul_two_pow`, `iterate_collatzInt_eq_self_iff_rat` |
| Section 2 (`sec2_new.tex`, `\label{sec:binary}` — modular graph & $\Psi_m$) | `Papers.arxiv_2606_02621.ModularGraph` | `modularGraph`, `effectiveGraph`, `tau`, `modularLevel`, `modularEncoding`, `ModularPath`, `inducedModularPath`, `psiEquiv`, `card_modularPath`, `inducedModularPath_add_six_mul_two_pow`, `modularLevel_add_three_mul_two_pow_succ` |
| Section 3 (`sec3_new.tex`) | `Papers.arxiv_2606_02621.GraphStructure` | `isStronglyConnected_effectiveGraph`, `card_modularGraph_scc`, `isSink_scc_iff`, `modularGraph_isDirectedCycle_iff_isRotated`, `avoidingGraph`, `isoH4H1`, `charpoly_adjMatrixG'`, `charpoly_adjMatrixH4`, `realSpectralRadius_adjMatrixG'`, `realSpectralRadius_adjMatrixH4`, `spectralRadius_hierarchy` |
| Section 4 (`sec4_block_structure.tex`, `\label{sec:paths}` — paths & rigidity) | `Papers.arxiv_2606_02621.ModularPaths` | `modularLevel_add_two_pow`, `modularLevel_add_two_pow_succ`, `cycle_progression_separation`, `modularLevel_add_two_pow_of_padicValInt_le`, `modularLevel_add_mul_two_pow_of_odd`, `modularLevel_mem_effectiveVertexSet_of_odd`, `effectiveWalkFromTwo` |
| Section 4 (`sec4_block_structure.tex`, `\label{sec:paths}` — cycles & flow) | `Papers.arxiv_2606_02621.CycleFlow` | `avoidsModularVertex`, `positive_iterate_eq_self_avoiding_four_five`, `exists_modularLevel_eq_two_of_isPositiveCollatzCycle`, `cycleVertexCount`, `cycleVertexCount_two_eq_add`, `mul_one_sub_logb_div_two_lt_cycleVertexCount_two`, `numerical_lower_bound_cycleVertexCount_two` |
| Section 4 (`sec4_block_structure.tex`, `\label{sec:paths}` — Fibonacci theorem) | `Papers.arxiv_2606_02621.FibonacciCounting` | `adjMatrixH4_pow`, `trace_adjMatrixH4_pow`, `sum_adjMatrixH4_pow`, `card_odd_avoidsModularVertex_four`, `card_odd_avoidsModularVertex_one`, `example_fibonacci_four`, `isEquivalent_fib_div_two_pow`, `tendsto_fib_div_two_pow_zero`, `tendsto_avoidsModularVertex_proportion_zero` |
| Umbrella re-export | `Papers.arxiv_2606_02621` | Re-exports all modules above |
