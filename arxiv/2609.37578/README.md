# Order-Optimal Systematic Permutation Codes for Correcting $t$ Deletions (`arXiv:2609.37578v1`)

Lean 4 formalization of *Order-Optimal Systematic Permutation Codes for Correcting $t$ Deletions* by Bolin Wu, Quan D. Bui, Kai Niu, Van Khu Vu, and Shuche Wang (`arXiv:2609.37578v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external axioms or conditional hypotheses.

## Formalization Notes

- **Title**: *Order-Optimal Systematic Permutation Codes for Correcting t Deletions*
- **Author(s)**: Bolin Wu, Quan D. Bui, Kai Niu, Van Khu Vu, Shuche Wang
- **Source**: https://arxiv.org/abs/2609.37578 (`arXiv:2609.37578v1`)

None.

## Source & Attribution

- **Title**: *Order-Optimal Systematic Permutation Codes for Correcting t Deletions*
- **Author(s)**: Bolin Wu, Quan D. Bui, Kai Niu, Van Khu Vu, Shuche Wang
- **Copyright**: Copyright © 2026 Bolin Wu, Quan D. Bui, Kai Niu, Van Khu Vu, Shuche Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.37578 (`arXiv:2609.37578v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical definitions, constructions, worked examples, lemmas, propositions, theorems, and corollaries of `arXiv:2609.37578v1` (Sections 2–6 and Appendix A) are formalized inside `namespace Papers.arxiv_2609_37578` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **0-indexed vs. 1-indexed conventions**: Permutations in $\mathcal{S}_m$ are modeled on `Equiv.Perm (Fin m)` and fixed-composition multipermutations in $\mathcal{M}(\boldsymbol m)$ as subtypes of `Fin (profileLen m) → Fin k`, with explicit `+ 1` shifts wherever 1-indexed symbol or position values enter algebraic formulas (Varshamov–Tenengolts syndromes, power-sum Hamming syndromes $J_{N,d}$, and integer moments $H_{r,t}$). All logarithms use base 2 (`Real.logb 2`).
- **Algorithmic complexity statements**: Encoders, decoders, ranking/unranking maps, local algebraic fingerprints, and outer dictionary lookups are constructed as explicit Lean definitions with proved exact-recovery theorems and explicit combinatorial candidate-list cardinality bounds; Turing-machine running-time bounds ($n^{O(t)}$) are represented via these explicit finite procedures and polynomial candidate bounds rather than a machine-step cost model.

## Module Map

| Module | Paper Section | Summary |
|:--- |:--- |:--- |
| `Papers/arxiv_2609_37578/Basic.lean` | §2.1–§2.2 | SID and PID deletion models, transitivity of standardization, Ulam and pattern distances, parent enumeration, confusability graphs, and full-systematic encoders |
| `Papers/arxiv_2609_37578/SIDCodeBounds.lean` | §2.3 & App. A | One-point translocations, close-endpoint translocation counts, and the $\Omega_t(m!\log_2 m / m^{2t})$ lower bound for $M_{\mathrm{SID}}(m,t)$ |
| `Papers/arxiv_2609_37578/CodeBounds.lean` | §2.3 & App. A | Sphere-packing upper bounds, two-order one-point replacements, close-endpoint replacement sequences, PID triangle count $O_t(m! m^{5t})$, and the $\Omega_t(m!\log_2 m / m^{3t})$ lower bound for $M_{\mathrm{PID}}(m,t)$ |
| `Papers/arxiv_2609_37578/InnerPID.lean` | §3.1 | Single-PID signature syndrome $\nu_n$, residual parent-list and degree bounds, local algebraic graph fingerprinting, and the inner PID syndrome $\kappa_{n,t}$ |
| `Papers/arxiv_2609_37578/OuterChannel.lean` | §3.2 | Canonical labeled-gap words $W_n(z)$, interleaving $\mathrm{Int}_z(\mu)$, PID projection $\Theta_n$, and integer moment parent-list bound $P_{r,t}$ |
| `Papers/arxiv_2609_37578/OuterCode.lean` | §3.2 | Projected outer ball bound $A_{r,t}$, canonical greedy residual coloring, outer syndrome $\Omega_{n,r,t}$, largest class $\mathcal{A}_{n,r,t}$ with ranking/unranking, and optimal outer exponent |
| `Papers/arxiv_2609_37578/SystematicPID.lean` | §3.3 | Mixed-radix syndrome indexing, common data pattern lemma, full-systematic $t$-PID encoder and decoder, and $(7t-1)\log_2 n + O_t(1)$ redundancy |
| `Papers/arxiv_2609_37578/InnerSID.lean` | §4.1 | Canonical power-sum Hamming partition $J_{N,d}$, cyclic-successor Hamming-vs-Ulam bound, and the inner SID syndrome $\kappa_{n,t}^{\mathrm{SID}}$ |
| `Papers/arxiv_2609_37578/SystematicSID.lean` | §4.2–§4.3 | SID-to-projected-PID outer reduction $\Lambda_{\delta,E}$, base-$p$ syndrome indexing, full-systematic $t$-SID encoder and decoder, and $4t\log_2 n + O_t(1)$ redundancy |
| `Papers/arxiv_2609_37578/MultipermBase.lean` | §5.1 | Fixed-composition multipermutations $\mathcal{M}(\boldsymbol m)$, tie-preserving standardization $\mathrm{mstd}$, canonical stable lift $\mathrm{Lift}$, and profile ambiguity $B_s(\boldsymbol m)$ |
| `Papers/arxiv_2609_37578/MultipermInner.lean` | §5.2–§5.4 | Residual graph amplification, Tenengolts single-SID uniqueness on $\mathcal{M}(\boldsymbol m)$, inner multipermutation SID syndrome, and profile-sensitive and lifted inner PID syndromes |
| `Papers/arxiv_2609_37578/MultipermChannel.lean` | §5.5 | Multipermutation outer-channel compatibility (`mp:lem:outer-compatibility`), common PID data-subsequence lemma (`mp:lem:common-data-pid`), and profile ambiguity / marker bounds |
| `Papers/arxiv_2609_37578/MultipermSystematic.lean` | §5.5 | Full-systematic multipermutation SID and PID encoders/decoders and $5t\log_2 n$ / $r_{\mathrm{PID}}(\boldsymbol m,t)\log_2 n$ redundancy bounds (`mp:thm:main`) |
| `Papers/arxiv_2609_37578/RegularOuter.lean` | §5.6 | Strictly $\lambda$-regular profiles $\mathcal{M}_{k,\lambda}$ and block-monotone outer realization (`mp:lem:regular-outer-realization`) |
| `Papers/arxiv_2609_37578/RegularChannel.lean` | §5.6 | Common regular PID output (`mp:lem:regular-common-data-pid`), regular redundancy parameters, $\lambda = 1$ bridge, and PID-to-SID coincidence for $\lambda > t$ |
| `Papers/arxiv_2609_37578/RegularMultiperm.lean` | §5.6 | Strictly $\lambda$-regular systematic SID and PID encoders/decoders, `mp:thm:strict-regular`, and the $t = 2$ parameter table |
| `Papers/arxiv_2609_37578/OuterCompiler.lean` | §6.1 | Universal systematic outer-code compiler and single-deletion systematic codes (`r = 3` for SID, `r = 4` for PID; `cor:single-deletion-systematic`) |
| `Papers/arxiv_2609_37578/CompilerComparison.lean` | §6.2–§6.4 | Direct confusability-graph coloring baselines ($r = 5t+1$ and $r = 7t+1$) and quantitative marker savings (`tab:comparison-general`) |
| `Papers/arxiv_2609_37578.lean` | Umbrella | Public root module re-exporting all 18 formalization modules |
