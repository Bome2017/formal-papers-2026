# IQP Circuits for 2-Forrelation (`arXiv:2604.15248`)

Lean 4 (`v4.36.0`) formalization of Quentin Buzet and André Chailloux, *"IQP circuits for
2-Forrelation"* (`arXiv:2604.15248`), proving all compiled definitions, claims, lemmas,
propositions, theorems, corollaries, and formalizable remarks unconditionally under standard Lean
axioms.

## Source & Attribution

- **Title**: *IQP circuits for 2-Forrelation*
- **Author(s)**: Quentin Buzet, André Chailloux
- **Copyright**: Copyright © 2026 Quentin Buzet, André Chailloux (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.15248 (`arXiv:2604.15248`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Axioms

All cited results used in the oracle separation — including the Jacobs–Mehraban moment bounds for
the Raz–Tal distribution (Proposition 8), Tal's level-2 Fourier growth bound for `AC⁰` circuits,
the Raz–Tal/CHLT19 level-2 pseudorandomness theorem, and the Furst–Saxe–Sipser `PH` query lower
bound (Proposition 9) — are proved unconditionally from scratch under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) on canonical `Mathlib`, `Cslib`, and `CslibFrontier`
carriers.

## Module Structure

Root entry point: `Papers/arxiv_2604_15248.lean` (re-exporting all 11 submodules in
`namespace Papers.arxiv_2604_15248`).

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2604_15248/Defs.lean` | Preliminaries (`iqpmain3.tex` §2): Hadamard transform `hadamardOp`/`hadamardTransformReal`, 2-Forrelation `forrelation`, odd/even split `forrelationOdd`/`forrelationEven`, Fourier growth `fourierGrowth`/`fourierL1`, restrictions, Frobenius and operator matrix norms, IQP circuits (`iqpState`, `IQPCircuitDesc`), `iqpOracle`, `BPPWithIQPOracle`, and `BPPIQP`. |
| `Papers/arxiv_2604_15248/QuadBent.lean` | Sections 3.1–3.4 (`2forr4.tex`): bent-postprocessed IQP acceptance formula (Proposition 1), impossibility of exact factorization for `n ≥ 1` (Proposition 2, with `n = 0` boundary witness), quadratic form `Q(x) = C(|x|, 2)` (Proposition 3), and trigonometric Fourier spectra of `σ_odd` and `σ_even` (Lemma 1, Lemma 2). |
| `Papers/arxiv_2604_15248/ForrelationIQP.lean` | Sections 3.4–3.5 (`2forr4.tex`): explicit `O(n²)`-gate single-query IQP circuits (`oddCircuitDesc`, `evenCircuitDesc`, padded even-`n` variants), Proposition 4, Proposition 5, Proposition 6, Proposition 7, **Theorem 1**, **Theorem 2**, and a concrete `n = 2` bent-function witness (`forrelation_witness_n2`). |
| `Papers/arxiv_2604_15248/FourierGrowth.lean` | Section 5 (`fourier3.tex`): restriction `ℓ₁`-norm monotonicity (**Lemma 3**), single-query IQP Fourier growth bound (**Theorem 4**), accepting-set lower bound `|F| = Ω(2^n)` (**Corollary 1**) with Section 3 tightness witness, and `d`-query IQP Fourier growth bound (**Theorem 5**) including the parallel worst-case specialization. |
| `Papers/arxiv_2604_15248/RazTalDist.lean` | Section 4.1 (`iqpmain3.tex`): Raz–Tal distribution `razTalDist`, multilinear extension, Gaussian coordinate laws and truncation tail bounds, and **Proposition 8** (`𝔼_{D_n}[Φ²] ≥ 1/(1152 n²)`, `𝔼_{U_n}[Φ²] = 2⁻ⁿ = negl(n)`). |
| `Papers/arxiv_2604_15248/RazTalWalk.lean` | Multilinear partial derivatives, exact Taylor expansion, random-restriction derivative bounds, Gaussian covariance and higher-moment bounds, and discrete Lévy maximal inequality for the Raz–Tal joint Gaussian vector. |
| `Papers/arxiv_2604_15248/RazTalPRG.lean` | Stopped Gaussian random walk telescoping analysis proving the unconditional level-2 pseudorandomness theorem `abs_expectRazTal_sub_expectUniform_le` for `razTalDist n`. |
| `Papers/arxiv_2604_15248/AC0FourierGrowth.lean` | Decision-tree `L_{1,k}` Pascal bound (`fourierGrowth_decisionTree_le`), Tal's `L_{1,2}` Fourier growth bound for unbounded fan-in `AC⁰` circuits (`fourierGrowth_two_le_of_computes`) and their restrictions, and the `AC⁰` Raz–Tal indistinguishability bound (`abs_expectRazTal_sub_expectUniform_le_of_circuit`). |
| `Papers/arxiv_2604_15248/PHLowerBound.lean` | Section 4.1 (`iqpmain3.tex`): Furst–Saxe–Sipser translation (`alternation_oracle_to_circuit`) from alternating oracle verifiers to `AC⁰` circuits, polynomial-time `PH` negligible-advantage theorem (`proposition_PH_negligible_advantage`), and **Proposition 9** (`proposition_PH_query_lower_bound`, `2^{Ω(n)}` query lower bound). |
| `Papers/arxiv_2604_15248/AmplifiedIQP.lean` | Section 4.2 (`iqpmain3.tex`): 2-Forrelation promise `SatisfiesForrelationPromise`, unary language `forrelationLanguage`, explicit `O(n⁴)`-repetition algorithm `forrelationAmpProgram`, strict oracle PPT certificate (`isOraclePPTOn_forrelationAmpProgram`), Hoeffding amplification (`forrelationLanguage_mem_BPPWithIQPOracle`), and **Remark 2** (`remark_nonadaptive_forrelationAmpProgram`). |
| `Papers/arxiv_2604_15248/OracleSeparation.lean` | Section 4.2 (`iqpmain3.tex`): countable `PH^O` stage diagonalization proving **Theorem 3** (`theorem_oracle_separation`, `theorem_oracle_separation_explicit`) and the Raz–Tal `1/poly(n)` distinguishing advantage theorem (`theorem_iqp_razTal_distinguishing`). |

## Source-to-Lean Correspondence

All declarations live in `namespace Papers.arxiv_2604_15248`.

| Paper item (`file:line`) | Lean declaration(s) |
| :--- | :--- |
| Claim 1 (`iqpmain3.tex:103-129`) | `sum_dotSign`, `sum_dotSign_even`, `sum_dotSign_odd` |
| Definition: Level-`ℓ` Fourier growth (`iqpmain3.tex:136-139`) | `fourierGrowth`, `fourierL1` |
| Definitions: IQP circuit, IQP oracle, `BPP^IQP` (`iqpmain3.tex:158-169`) | `iqpState`, `IQPCircuitDesc`, `iqpOracle`, `BPPWithIQPOracle`, `BPPIQP` |
| Proposition 1 (`introduction3d.tex:240-248`, `2forr4.tex:25-54`) | `iqp_acceptProb_of_bent`, `card_bentAcceptSet` |
| Proposition 2: Impossibility (`2forr4.tex:60-84`) | `not_exists_factorization_sign_dot` (with `n = 0` boundary witness `exists_factorization_sign_dot_zero`) |
| Definition `Q(x)` & Proposition 3 (`2forr4.tex:95-117`) | `quadForm`, `quadForm_eq_choose_two`, `quadForm_add_mod_two`, `neg_one_pow_quadForm_add` |
| Lemma 1 (`introduction3d.tex:269-271`, `2forr4.tex:139-152`) | `hadamardTransformReal_sigmaOdd`, `abs_hadamardTransformReal_sigmaOdd_of_odd`, `hadamardTransformReal_sigmaOdd_eq_one_iff` |
| Proposition 4 (`2forr4.tex:125-163`) | `oddCircuitDesc_acceptProb`, `oddAcceptBool_ofFn` |
| Lemma 2 (`2forr4.tex:176-189`) | `hadamardTransformReal_sigmaEven`, `abs_hadamardTransformReal_sigmaEven_of_odd`, `hadamardTransformReal_sigmaEven_eq_one_iff` |
| Proposition 5 (`2forr4.tex:167-199`) | `evenCircuitDesc_acceptProb`, `evenAcceptBool_ofFn` |
| Proposition 6 (`2forr4.tex:204-211`) | `forrelationSingleQueryComp_prob_odd` |
| Padding Definition & Proposition 7 (`2forr4.tex:216-235`) | `padFun`, `forrelation_padFun`, `oddCircuitDescPad_acceptProb`, `evenCircuitDescPad_acceptProb`, `forrelationSingleQueryComp_prob_even` |
| **Theorem 1** (`introduction3d.tex:200-206`, `2forr4.tex:6,237`) | `theorem_main_signed_forrelation` |
| **Theorem 2** (`introduction3d.tex:302-309`, `2forr4.tex:242-249`) | `theorem_absolute_forrelation`, `forrelation_witness_n2` |
| Raz–Tal distinguishing problem & Proposition 8 (`iqpmain3.tex:180-190`) | `razTalDist`, `proposition_JM_razTal`, `proposition_JM_uniform`, `inv_two_pow_negligible` |
| Proposition 9 (`iqpmain3.tex:194-196`) | `proposition_PH_advantage_le`, `proposition_PH_negligible_advantage`, `proposition_PH_query_lower_bound` |
| Introduction Raz–Tal Theorem (`introduction3d.tex:325-327`) | `theorem_iqp_razTal_distinguishing`, `theorem_oracle_separation`, `remark_nonadaptive_forrelationAmpProgram` |
| **Theorem 3** (`iqpmain3.tex:200-202`) | `theorem_oracle_separation`, `theorem_oracle_separation_explicit`, `forrelationLanguage_mem_BPPWithIQPOracle` |
| Remark 2 (`iqpmain3.tex:210-212`, non-adaptive IQP queries) | `remark_nonadaptive_forrelationAmpProgram` |
| Remark 3 (`iqpmain3.tex:213-215`, comparison with `BQP`) | Narrative remark comparing `BPP^IQP` with `BQP` (`BQP` is not formally defined in the paper) |
| Definition & Lemma 3 (`fourier3.tex:14-42`) | `Restriction`, `restrictFun`, `fourierL1_restrictFun_le`, `fourierGrowth_restrictFun_le` |
| **Theorem 4** (`introduction3d.tex:337-340`, `fourier3.tex:62-81`) | `singleQueryIQPProb_fourier_bound` |
| **Corollary 1** (`fourier3.tex:86-89`) | `singleQueryIQP_acceptSet_lower_bound`, `section3_acceptSet_card` |
| **Theorem 5** (`fourier3.tex:138-156`) | `dQueryIQPProb_fourier_bound`, `dQueryIQPProb_fourier_bound_parallel` |

## Upstream Libraries Reused

This formalization builds directly on canonical definitions and theorems from `Mathlib`, `Cslib`,
and `CslibFrontier`:

- **Boolean analysis & circuits**: `Cslib.BitString`, `Cslib.fourierCoeff`, `Cslib.chi`,
  `Cslib.fourierCoeff_piecewise`, `Cslib.Circuit`, `Cslib.Formula`, `Cslib.Unbounded`,
  `Cslib.DecisionTree`, and the Håstad switching lemma (`Cslib.Unbounded.exists_good_restriction_circuit`
  and `Cslib.Unbounded.restrictCircuit`).
- **Quantum states**: `Cslib.Quantum.State`, `Cslib.Quantum.State.ket`, `Cslib.Quantum.State.measure`,
  `Cslib.Quantum.State.hadamardCodes`.
- **Probability & concentration**: `Mathlib.Probability.Distributions.Gaussian.Real` (`gaussianReal`,
  `HasSubgaussianMGF`), `Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge_card_mul` (Hoeffding bound).
- **Relativized complexity & strict oracle PPT**: `Cslib.Probability.IsOraclePPTOn` (composition
  and bounded-growth iteration), `Turing.MultiTapeTM.ComputableInPolyTime`,
  `Cslib.Complexity.PHWithOracle`, `Cslib.Complexity.Alternation`, and
  `Cslib.Probability.IsOraclePPTOn.exists_fin_run_pure_false`.
