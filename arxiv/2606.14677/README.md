# Quasilinear Equivalence Checking for Detector Error Models (`arXiv:2606.14677v1`)

## Formalization Notes

1. **Missing matching detector-scope allocation hypothesis in the Section 5 completeness criterion (`main.tex`, lines 606–624, Proposition 22 in `arXiv:2606.14677v1`)**:
   - **Source statement**: In `arXiv:2606.14677v1` Section 5 (Proposition 22), two skeleton-compatible DEM terms $t_1, t_2$ are asserted to satisfy $t_1 \sim t_2 \iff t_1 \approx t_2$ whenever:
     1. both $t_1$ and $t_2$ are observable-separated (each observable index $L_j \in \mathbb{O}$ appears in at most one scope),
     2. $t_1$ and $t_2$ have the same observable-scope allocation, and
     3. both $t_1$ and $t_2$ are detector-separated (each detector index $D_i \in \mathbb{D}$ appears in at most one scope).
   - **Note**: While each detector index appears in at most one scope of $t_1$ and at most one scope of $t_2$, the stated hypotheses do not require $t_1$ and $t_2$ to assign each detector index to the *same* scope position. Without matching detector-scope allocation (`SameDetAllocation`), a detector index can migrate between a `REPEAT` body scope and the enclosing top-level scope while preserving the unrolled global distribution.
   - **Counterexample (`Papers.arxiv_2606_14677.counterexample_mismatched_det_allocation` in `Papers/arxiv_2606_14677/Completeness.lean`)**: Take
     $$t_1 = \mathtt{REPEAT}\;2\;\{\mathtt{error}(0.1)\;D_0\}, \qquad t_2 = \mathtt{REPEAT}\;2\;\{\varepsilon\} \;;\; \mathtt{error}(0.18)\;D_0.$$
     Both terms are valid DEM terms over absolute detector indices (`DemTerm ℕ ℕ`) with probabilities $0.1, 0.18 \in [0, 0.5)$ and common skeleton $[\mathrm{node}(2, [])]$. Neither term references any observable, so both are observable-separated and share the empty observable-scope allocation; $D_0$ appears in at most one scope of each term (the repeat body of $t_1$ and the top-level scope of $t_2$), so both are detector-separated. Upon unrolling, $t_1$ yields $\mathtt{error}(0.1)\;D_0 \;;\; \mathtt{error}(0.1)\;D_0$ with fault probability $0.1 \oplus 0.1 = 0.18$, matching $\mathrm{unroll}(t_2) = (\varepsilon \;;\; \varepsilon) \;;\; \mathtt{error}(0.18)\;D_0$, so $t_1 \approx t_2$. However, their body-scope distributions differ ($\mathrm{Bern}(0.1)$ vs. $\delta_0$), so $t_1 \not\sim t_2$.
   - **Amended statement (`Papers.arxiv_2606_14677.completeness_of_separated` in `Papers/arxiv_2606_14677/Completeness.lean`)**: Adding the symmetric hypothesis `SameDetAllocation t₁ t₂` (every scope position carries the same set of detector indices in $t_1$ and $t_2$) restores the equivalence $t_1 \sim t_2 \iff t_1 \approx t_2$.

## Source & Attribution

- **Title**: *Quasilinear Equivalence Checking for Detector Error Models*
- **Author(s)**: Mathys Rennela
- **Copyright**: Copyright © 2026 Mathys Rennela (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.14677 (`arXiv:2606.14677v1`); arXiv quant-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

This formalization covers all definitions, rewriting rules, invariants, normalisation theorems, completeness criteria, and observable-coherence soundness results in `arXiv:2606.14677v1` (Sections 2–5). All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Mathematical results formalized**:
  - **Section 2 (Term language & semantics)**: DEM term grammar (`DemTerm`), probabilities in $[0, 0.5)$ with XOR-fold (`Prob`), effective target sets (`effectiveTargets`), scope distributions (`scopeDist`), Giry-monad measure correspondence (`scopeDistMeasure`, `toMeasure_scopeDist`), repeat unrolling (`DemTerm.unroll`), and decoder-equivalence (`DecoderEquiv`).
  - **Section 3 (Rewriting system $\mathcal{R}$)**: Term skeletons (`Skeleton`), scope indexing (`ScopePath`), scope-local equivalence (`ScopeEquiv`), structural congruence (`StructCong`), rewriting rules R1–R5 (`Step`), XOR-fold monoid laws (`Prob.xorFold_assoc`, `Prob.xorFold_comm`, `Prob.xorFold_zero`), soundness (`soundness_of_step`, `soundness`), and lexicographic termination (`termWeight_lt_of_step`, `wellFounded_step`, `no_infinite_reduction`).
  - **Section 4 (Normal forms, Tanner invariants & decision procedure)**: Algorithm 1 (`normalise`), local confluence (`local_confluence`), confluence (`confluence`), existence and uniqueness of normal forms modulo same-scope permutation (`normalForm_exists`, `normalForm_unique`, `normalise_eq_iff_scopeEquiv`), Walsh-Hadamard transform injectivity (`walshExpect_injective`), complete bipartite Tanner-graph invariants (`flat_scopeEquiv_iff_tannerGraph_iso`), and the repeat-count-independent decision procedure (`decideScopeEquiv`, `decideScopeEquiv_eq_true_iff`, `normalise_repeat_count_independent`).
  - **Section 5 (Completeness & adaptive QEC)**: Unrolled scope-path factorization (`scopeDist_unroll_eq_xorConvFinset`), general soundness (`decoderEquiv_of_scopeEquiv`), completeness for observable-separated and detector-separated terms with matching observable-scope and detector-scope allocations (`completeness_of_separated`, see `## Formalization Notes`), sharpness counterexamples (`counterexample_mismatched_obs_allocation`, `counterexample_mismatched_det_allocation`), observable-coherence classes (`coherenceClass`), observable and joint marginal factorizations (`obsMarginal_factors_over_coherenceClasses`, `jointDist_factors_over_coherenceClasses`), and generalised soundness for partially-adaptive pipelines (`generalised_soundness`).
- **Scope note on asymptotic complexity**: The runtime complexity analysis $O(k \lvert E \rvert \log \lvert E \rvert)$ in Corollary 20 is an informal complexity bound on an implementation of Algorithm 1; the Lean formalization establishes functional correctness (`decideScopeEquiv_eq_true_iff`) and independence of repeat-block normalisation from repetition counts (`normalise_repeat_count_independent`), without a formalized asymptotic time-complexity model.

## Module Structure

| Module | Source section(s) | Key declarations |
|:--- |:--- |:--- |
| `Papers.arxiv_2606_14677.Defs` | Section 2 (Definitions 1–7) | `Prob`, `DemTerm`, `effectiveTargets`, `scopeDist`, `toMeasure_scopeDist`, `DemTerm.unroll`, `DecoderEquiv`, `exampleTermOne_cancel_prob` |
| `Papers.arxiv_2606_14677.Rewriting` | Section 3 (Definitions 8–9, Lemma 11), Section 4 (Lemmas 13–14) | `Skeleton`, `ScopePath`, `ScopeEquiv`, `StructCong`, `Step`, `IsNormalForm`, `soundness_of_step`, `soundness`, `wellFounded_step`, `no_infinite_reduction`, `exampleTermTwo_equiv` |
| `Papers.arxiv_2606_14677.Invariants` | Section 4 (Definition 18, Theorem 19) | `walshChar`, `walshExpect`, `walshExpect_injective`, `CanonInstr`, `IsCanonicalList`, `canonList_perm_of_scopeDist_eq`, `TannerGraph`, `canonList_scopeDist_eq_iff_tannerGraph_iso` |
| `Papers.arxiv_2606_14677.NormalForm` | Section 4 (Algorithm 1, Theorem 17) | `normalise`, `ReducesModCong`, `reducesModCong_normalise`, `normalise_isNormalForm`, `normalForm_exists`, `normalForm_unique`, `normalise_eq_iff_scopeEquiv` |
| `Papers.arxiv_2606_14677.DecisionProcedure` | Section 4 (Lemma 15, Proposition 16, Theorem 19, Corollary 20) | `local_confluence`, `confluence`, `flatTermTannerGraph`, `flat_scopeEquiv_iff_tannerGraph_iso`, `decideScopeEquiv`, `decideScopeEquiv_eq_true_iff`, `normalise_repeat_count_independent`, `decideScopeEquiv_exampleTermTwo` |
| `Papers.arxiv_2606_14677.Completeness` | Section 5 (Definition 21, Proposition 22) | `scopeDist_unroll_eq_xorConvFinset`, `decoderEquiv_of_scopeEquiv`, `IsObservableSeparated`, `IsDetectorSeparated`, `SameObsAllocation`, `SameDetAllocation`, `completeness_of_separated`, `counterexample_mismatched_obs_allocation`, `counterexample_mismatched_det_allocation` |
| `Papers.arxiv_2606_14677.ObservableCoherence` | Section 5 (Lemmas 26–27, Theorem 28) | `scopeObservableGraph`, `coherenceClass`, `obsMarginal_factors_over_coherenceClasses`, `jointDist_factors_over_coherenceClasses`, `generalised_soundness`, `generalised_soundness_nonvacuous_witness` |
| `Papers.arxiv_2606_14677` | All | Root module exporting all seven sub-modules |
