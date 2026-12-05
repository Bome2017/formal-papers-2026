# Grammar-Constrained (CFL) Reachability (`arXiv:2602.23401`)

Lean 4 formalization of Faruk Alpay and Levent Sarioglu, *Grammar-Constrained (CFL) Reachability:
Subcubic Preprocessing, Indexing Trade-offs, and Structured Decoding Semantics* (`arXiv:2602.23401v1`).

All mathematical theorems in Sections 1–6 (including the unconditional de-amortized fully dynamic
all-pairs bidirected `Dyck_k` reachability bound of Theorem 4.6, a counterexample and two sharp
repairs for Lemma 3.3, and grounded circuit/query-model conditional lower bounds for Theorems 6.1
and 6.2) are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside
`namespace Papers.arxiv_2602_23401`.

## Source & Attribution

- **Title**: *Grammar-Constrained (CFL) Reachability: Subcubic Preprocessing, Indexing Trade-offs, and Structured Decoding Semantics*
- **Author(s)**: Faruk Alpay, Levent Sarioglu
- **Copyright**: Copyright © 2026 Faruk Alpay, Levent Sarioglu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.23401 (`arXiv:2602.23401v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture hypotheses (not kernel axioms):**
  - `Papers.arxiv_2602_23401.CombinatorialBMMConjecture` (Theorem 6.1, `LowerBounds.lean`) — monotone Boolean circuit formulation of the combinatorial Boolean Matrix Multiplication conjecture.
  - `Papers.arxiv_2602_23401.OMvConjecture` (Theorem 6.2, `LowerBounds.lean`) — online Boolean state-circuit formulation of the Online Matrix-Vector multiplication conjecture.

## Formalization Notes

1. **Lemma 3.3 (`main.tex:289-342`, `arXiv:2602.23401v1`) — `O(|P|)` normalization size bound and sharp repairs:**
   In `main.tex:289-296`, Lemma 3.3 states that every linear CFG can be transformed into an equivalent Terminal-Anchored Linear Normal Form (TALNF) grammar of size `O(|P|)`, asserting that unit-rule elimination incurs at most a constant-factor size increase. For arbitrary finite linear CFGs containing unit productions `A → B`, this linear size bound does not hold in general.
   - **Disproof (`LinearTALNFCounterexample.lean`):** `Papers.arxiv_2602_23401.talnf_linear_size_refutation` proves unconditionally under standard Lean axioms (using Hansel's biclique cover lemma applied to the linear family `talnfCounterexample k` generating `{a_i b_j | i < j}` with at most `3 * k` productions, as established by `talnfCounterexample_language`) that for every constant `C : ℝ`, there exists a finite linear CFG `g` whose every equivalent TALNF grammar `g'` satisfies `numProductions g' > C * grammarSize g` (matching the tight `Ω(k log k)` lower bound `talnf_counterexample_lower_bound`). Concrete non-vacuity at `k = 4` is witnessed by `talnf_counterexample_nonvacuous`.
   - **Sharp Repair 1 (`LinearTALNFGeneral.lean`):** `Papers.arxiv_2602_23401.linear_to_talnf_general` proves that every finite linear CFG `g` admits an equivalent finite-nonterminal TALNF grammar `g'` with `numProductions g' ≤ 2 * Fintype.card g.NT * totalRhsLength g + 1`.
   - **Sharp Repair 2 (`LinearTALNF.lean`):** `Papers.arxiv_2602_23401.linear_to_talnf_unit_eps_free` proves that every finite unit-free linear CFG `g` whose `ε`-productions are restricted to `g.initial` admits an equivalent finite-nonterminal TALNF grammar `g'` with `numProductions g' ≤ totalRhsLength g + 1`, recovering the exact linear bound of the terminal-chaining construction in `main.tex:298-341`.

2. **Theorem 4.6 (`main.tex:559-565`, `arXiv:2602.23401v1`) — Fixed-`k` dependence and preprocessing regime:**
   `Papers.arxiv_2602_23401.dynamicBidirectedDyck_theorem` (`DynamicDyck.lean`) proves the full unbounded de-amortized fully dynamic all-pairs bidirected `Dyck_k` reachability index unconditionally under standard Lean axioms (zero `megatheorem` axioms), combining a bipartite port-graph reduction on `(k + 1) · n` vertices with a two-regime de-amortized dynamic connectivity engine (degree-3 dart expansion + bottom-up tree clustering in Regime 1, sparsification block-pair tree in Regime 2, and staged background build with 2-for-1 replay). The explicit proved step bounds record the dependence on the fixed number `k` of parenthesis types and the `n · α(n)` static merge-closure pass:
   - Preprocessing: `≤ 37 * m₀ + (k + 1) * n * (5 * α(n) + 25) + 1` steps (`O(m₀ + (k + 1) · n · α(n))`, yielding `≤ 38 * m₀ + 1 = O(m₀)` whenever `m₀ ≥ (k + 1) * n * (5 * α(n) + 25)`).
   - Worst-case single-edge update (for arbitrary unbounded update sequences): `≤ dynDyckConst k * (n * α(n))` steps (`O(n · α(n))` for fixed `k`).
   - Query: `1` step (`O(1)`).

3. **Section 6.2 Conditional Lower Bounds (`main.tex:717-732`, `arXiv:2602.23401v1`):**
   Both conditional barriers are formalized via exact unconditional graph reductions (`boolMatMul_iff_dyck1_cfr` and `boolMatVecMul_iff_dirReach`) composed with upstream `Cslib.Computability.Circuit` and `Cslib.Algorithms.Lean.Query.FreeM`:
   - Theorem 6.1 uses monotone Boolean circuits (`monotoneSig`/`monotoneInterp`) to ground combinatorial BMM (`CombinatorialBMMConjecture`, avoiding non-combinatorial fast matrix multiplication) alongside the general De Morgan circuit inequality `bmm_boolean_complexity_le_dyck1` and zero-overhead `FreeM` reduction `eval_bmmViaDyck1` / `cost_bmmViaDyck1`.
   - Theorem 6.2 uses `Cslib.Circuits.Boolean` state-transition circuits (`DynamicTCStructure` / `OnlineOMvSolver`), proving unconditional inhabitation for every `N` and `n` (`DynamicTCStructure.exists_of_nat`, `OnlineOMvSolver.exists_of_nat`).

4. **Section 7 Empirical Grammar-Class Census (`main.tex:737-866`, `arXiv:2602.23401v1`):**
   Section 7 presents an empirical classification of 9,558 real-world JSON schemas from JSONSchemaBench (Tables 2–4 and Figures 2–3) and contains no mathematical theorems or proofs; it is therefore outside the Lean theorem formalization.

## Paper-to-Lean Correspondence

| Source Item (`main.tex`) | Lean Module | Lean Declaration(s) (in `Papers.arxiv_2602_23401`) |
| :--- | :--- | :--- |
| Def 1.1: Labeled directed graph & path (`main.tex:89-95`) | `Defs.lean` | `LabeledDigraph`, `LabeledPath`, `LabeledPath.trace`, `LabeledPath.length` |
| Def 1.2–1.3: CFG & CNF (`main.tex:98-106`) | `Defs.lean` | `ContextFreeGrammar`, `nonterminalLanguage`, `IsCNF`, `isCNF_of_cslibCNF` |
| Def 1.4–1.5: `CFR_H(s, t)` & `R_A` (`main.tex:109-123`) | `Defs.lean` | `nonterminalRel`, `cfrQuery`, `cfrQuery_iff_mem_nonterminalRel` |
| Def 2.1, Alg 1–2: `SatIndex`, `SatIndex-Build`, `ExtractPath` (`main.tex:131-189, 249-262`) | `SatIndex.lean` | `SatIndex`, `SatWitness`, `satIndexBuild`, `satExtractPath`, `satExtractPath_trace_mem`, `satExtractSteps_le` |
| Thm 2.2: Correctness of `SatIndex` (`main.tex:192-221`) | `SatIndex.lean` | `satIndexBuild_correct`, `satIndexBuild_query_correct` |
| Thm 2.3: `O(\|P\| n^3)` time, `O(\|N\| n^2)` space, `O(1)` query (`main.tex:223-246`) | `SatIndex.lean` | `satIndexBuild_bounds` |
| Def 3.1–3.2: Linear CFG & TALNF (`main.tex:276-287`) | `Defs.lean` | `IsLinearCFG`, `isLinearRule_iff`, `IsTALNF`, `IsTALNF.isLinearCFG` |
| Lem 3.3 (Counterexample): `O(\|P\|)` fails with unit rules (`main.tex:289-342`) | `LinearTALNFCounterexample.lean` | `talnfCounterexample`, `talnf_counterexample_lower_bound`, `talnf_linear_size_refutation`, `talnf_counterexample_nonvacuous` |
| Lem 3.3 (Repair 1): General linear → TALNF (`main.tex:289-342`) | `LinearTALNFGeneral.lean` | `linear_to_talnf_general` |
| Lem 3.3 (Repair 2): Unit/`ε`-free linear → `O(\|P\|)` TALNF (`main.tex:289-342`) | `LinearTALNF.lean` | `linear_to_talnf_unit_eps_free` |
| Def 3.4, Alg 3: `LinIndex` & `LinIndex-Build` (`main.tex:345-428`) | `LinIndex.lean` | `LinIndex`, `LinWitness`, `linIndexBuild`, `linIndexBuild_valid`, `linExtractPath` |
| Thm 3.5: Correctness of `LinIndex` (`main.tex:430-439`) | `LinIndex.lean` | `linIndexBuild_correct`, `linIndexBuild_query_correct` |
| Thm 3.6: `O(\|P\| m n)` & sparse `O(\|P\| n^2)` subcubic bound (`main.tex:441-467`) | `LinIndex.lean` | `linIndexBuild_bounds`, `linIndexBuild_steps_le_mn`, `linIndexBuild_sparse_bound` |
| Def 4.1, Alg 4: Witness DAG & `EmitSLP` (`main.tex:482-490, 529-543`) | `WitnessDAG.lean` | `WitnessNode`, `WitnessDAG`, `WitnessDAG.intern`, `WitnessDAG.smartConcat`, `WitnessDAG.extractPath`, `WitnessDAG.emitSLP` |
| Def 4.2, Thm 4.3: `SWDIndex` space & extraction modes (`main.tex:492-526`) | `SWDIndex.lean` | `SWDIndex`, `swdFromSatIndex`, `swdFromLinIndex`, `swdIndex_from_satIndex_theorem`, `swdIndex_from_linIndex_theorem` |
| Def 4.5: Bidirected `Dyck_k` instance (`main.tex:553-557`) | `Defs.lean` | `DyckSymbol`, `dyckGrammar`, `IsBidirectedDyck` |
| Thm 4.6: Dynamic bidirected `Dyck_k` reachability (`main.tex:559-565`) | `DynamicDyck*.lean`, `DynamicDyck.lean` | `MergeClosure`, `cfrQuery_dyck_iff_mergeClosure`, `DynConn`, `DynamicDyckIndex`, `dynamicBidirectedDyck_theorem` |
| Def 5.1–5.2: `SP-CFR` & `LinDistIndex` (`main.tex:581-597`) | `Defs.lean`, `LinDistIndex.lean` | `nonterminalDist`, `spCFR`, `LinDistIndex`, `linDistIndexBuild` |
| Thm 5.3: Subcubic `O(\|P\| n^2)` shortest accepted path index (`main.tex:602-649`) | `LinDistIndex.lean` | `linDistIndexBuild_valid`, `linDistIndexBuild_correct`, `linDistIndexBuild_queryDist_correct`, `linDistIndexBuild_bounds`, `linDistIndexBuild_sparse_bound` |
| Thm 6.1: Conditional cubic barrier for `Dyck_1`/CFL (`main.tex:720-725`) | `LowerBounds.lean` | `bmmGraph`, `boolMatMul_iff_dyck1_cfr`, `eval_bmmViaDyck1`, `cost_bmmViaDyck1`, `bmm_monotone_circuit_le_dyck1`, `bmm_boolean_complexity_le_dyck1`, `CombinatorialBMMConjecture`, `conditional_cubic_barrier_dyck1` |
| Thm 6.2: Conditional `OMv` dynamic reachability barrier (`main.tex:727-732`) | `LowerBounds.lean` | `omvGraphAdj`, `boolMatVecMul_iff_dirReach`, `DynamicTCStructure`, `OnlineOMvSolver`, `omvSolverOfDynamicTC`, `OMvConjecture`, `conditional_dynamic_tc_barrier` |
| Joint-hypothesis non-vacuity witnesses | `NonVacuity.lean` | `satIndex_and_swd_nonvacuous`, `linear_talnf_repairs_nonvacuous`, `linIndex_swd_and_linDist_nonvacuous`, `dynamicBidirectedDyck_nonvacuous`, `lowerBounds_reductions_nonvacuous` |

## Upstream Libraries Reused

- **Mathlib**: `ContextFreeGrammar`, `ContextFreeRule`, `Symbol`, `Language`, `Digraph`, `Relation.ReflTransGen`, `Relation.EqvGen`, `Finset`, `Fintype`, `ℕ∞`, `Real.rpow`, `Real.log`.
- **Cslib**: `Cslib.Circuits.Circuit`, `Cslib.Circuits.Boolean.{Op,signature,interpretation}`, `Cslib.Circuits.{complexity,complexityOn}`, `Cslib.FreeM`.
- **CslibFrontier**: `Cslib.ChomskyNormalFormGrammar`, `CslibFrontier.Foundations.Computability.ContextFreeGrammar`, `Cslib.DataStructure.DisjointSet.{Partition,UnionFind}`, `Cslib.DataStructure.DisjointSet.UnionFind.tarjan_run_correct`, `Nat.inverseAckermann`.

## Building and Checking

```bash
lake build
lake exe axioms --module Papers.arxiv_2602_23401
lake exe module-system Papers.arxiv_2602_23401
lake exe runLinter --no-build
```
