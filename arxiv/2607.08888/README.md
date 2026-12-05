# QMA Lower Bounds for Batch Verification via Approximate Degree

Lean 4 formalization of Mark Bun, Mandar Juvekar, and Samuel King,
*QMA Lower Bounds for Batch Verification via Approximate Degree* (`arXiv:2607.08888`,
DOI `10.4230/LIPIcs.APPROX/RANDOM.2026.69`).

All definitions and theorems are formalized unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero megatheorems or additional axioms. Every compiled
result in Sections 1–5 is proved, including four minor edge-case repairs documented with compiling
counterexamples in `## Formalization Notes`.

## Source & Attribution

- **Title**: *QMA Lower Bounds for Batch Verification via Approximate Degree*
- **Author(s)**: Mark Bun, Mandar Juvekar, Samuel King
- **Copyright**: Copyright © 2026 Mark Bun, Mandar Juvekar, Samuel King (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.08888 (`arXiv:2607.08888`); DOI: https://doi.org/10.4230/LIPIcs.APPROX/RANDOM.2026.69; Published (cs.CC, DOI 10.4230/LIPIcs.APPROX/RANDOM.2026.69)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

### Paper-Specific Modules (`Papers/arxiv_2607_08888/`)

- `Papers/arxiv_2607_08888.lean`: umbrella export module.
- `Papers/arxiv_2607_08888/Defs.lean`: SBQP approximation (`IsSBQPApprox`, `HasSBQPApproxDeg`),
  relaxed SBQP duals (`RelaxedSBQPDual`), and `PaperLib` recalls.
- `Papers/arxiv_2607_08888/SBQPDual.lean`: Section 3.1–3.2 SBQP dual lemma (Lemma 3.2),
  equality-case counterexamples, `and_oneSidedApproxDegree_bounds` recall (Theorem 3.3), and
  `sherstov_polynomial` (Lemma 3.4).
- `Papers/arxiv_2607_08888/SBQPLowerBound.lean`: Section 3.3 main SBQP dual construction
  (`sbqp_lb_dual`) and degree lower bound (`sbqp_lb`, Theorem 3.5).
- `Papers/arxiv_2607_08888/SBQPCorollaries.lean`: Section 3.4 large-error (`large_error_to_sbqp*`,
  Corollary 3.6) and constant-error (`const_error_to_sbqp*`, Corollary 3.7) SBQP corollaries.
- `Papers/arxiv_2607_08888/QMADTBatchVer.lean`: Section 4.1 QMA-to-SBQP reduction (Lemma 4.1),
  smooth witness–query tradeoff (Theorem 4.2), DNF batch verification upper and lower bounds
  (Corollary 4.3 / Theorem 1.1), and small-error batch verification theorem (Theorem 4.4 /
  Theorem 1.2).
- `Papers/arxiv_2607_08888/QMADTNaturalFuns.lean`: Section 4.2 QMA query lower bounds for
  $\mathrm{AND}_m \circ \mathrm{OR}_n^m$, $\mathrm{SURJ}$, and $k\mathrm{ED}$ (Theorem 4.5 /
  Theorem 1.3, plus the $m = 1$ counterexample for unconstrained $\mathrm{AND}_m \circ \mathrm{OR}_n^m$).
- `Papers/arxiv_2607_08888/QMACCPatternMatrix.lean`: Section 5.1 Linial–Shraibman recall
  (Lemma 5.1), exact and repaired QMA pattern matrix method (Lemma 5.2), and $c = 0, w = 0$
  counterexample.
- `Papers/arxiv_2607_08888/QMACCBatchVer.lean`: Section 5.2 pattern-matrix spectral norm recall
  (Lemma 5.5), communication witness–communication tradeoff (Theorem 5.6), and small-error
  communication lower bounds (Theorem 5.7).
- `Papers/arxiv_2607_08888/QMACCNaturalFuns.lean`: matching `QMA^cc` lower bounds for AND–OR,
  $\mathrm{SURJ}$, and $k\mathrm{ED}$ composed with the indexing gadget, plus non-degenerate
  joint-hypothesis witnesses.

### General `PaperLib` Modules Added

- `PaperLib/Computability/QueryComplexity/ApproximateDegreeDual.lean`: LP duality for two-sided
  and one-sided approximate degree, constant-error amplification, and block composition.
- `PaperLib/Computability/QueryComplexity/ConjunctionLower.lean` & `SmallErrorAnd.lean`:
  matching upper and lower bounds $\widetilde{\deg}_\gamma^{-}(\mathrm{AND}_m) = \Theta(\sqrt{m \log_2(1/\gamma)})$.
- `PaperLib/Computability/QueryComplexity/AndOrTree.lean`:
  $\widetilde{\deg}_{1/3}(\mathrm{AND}_m \circ \mathrm{OR}_n^m) \ge \frac{1}{12}\sqrt{mn}$.
- `PaperLib/Computability/QueryComplexity/ApproxDegBenchmarks.lean`: canonical binary encodings,
  $\mathrm{SURJ}_{N, 2^b}$, $k\mathrm{ED}_{N, 2^b}$, and disjoint-range literal embeddings.
- `PaperLib/Computability/QueryComplexity/LagrangeGridDual.lean` & `ThresholdGridDual.lean`:
  quadratic-grid Lagrange dual polynomials (Family A, Family B, and scaled outer duals) with
  exponential moment-generating-function bounds.
- `PaperLib/Computability/QueryComplexity/FrequencyDualTruncation.lean` &
  `FrequencySymmetrization.lean`: multivariate frequency-dual truncation, Sherstov reweighting,
  $S_N$ tuple symmetrization, uniform $S_N \times S_N$ power-sum reduction, and base-$B$ unary
  encoding reduction.
- `PaperLib/Computability/QueryComplexity/SurjectivityLower.lean`: unconditional proof of
  $\widetilde{\deg}_{1/3}(\mathrm{SURJ}_{2^{b+1}, 2^b}) = \Omega((2^{b+1})^{3/4})$ and boundary
  sharpness theorems.
- `PaperLib/Computability/QueryComplexity/KDistinctnessLower.lean`: unconditional proof of
  $\widetilde{\deg}_{1/3}(k\mathrm{ED}_{2^b, 2^b}) = \Omega_k((2^b)^{3/4 - 1/(4k)})$ for all
  $k \ge 2$.
- `PaperLib/Computability/QueryComplexity/MonotoneDNFOps.lean`, `DNFBoostStep.lean`, &
  `DNFLargeError.lean`: monotone DNF substitution/padding, single-stage boosting, and
  unconditional proof of Sherstov's large-error approximate degree lower bound for polynomial-size,
  constant-width DNFs.
- `PaperLib/Computability/QueryComplexity/QuantumQueryQMA.lean`: canonical `QMAQueryProtocol`,
  mixed-state acceptance polynomial, and literal bit-restriction closure.
- `PaperLib/Computability/QueryComplexity/MarriottWatrous.lean`: Marriott–Watrous witness-preserving
  QMA query amplification via spectral decomposition and coherent deferred measurement.
- `PaperLib/Computability/QueryComplexity/DNFBatchSearch.lean`: Grover-based $O(k\sqrt{m})$-query
  QMA batch verification for width-$k$ DNF formulas.
- `PaperLib/Computability/CommunicationComplexity/CommMatrixNorms.lean`: real matrix
  $\ell_1$, Frobenius, spectral, and trace norms and duality inequalities.
- `PaperLib/Computability/CommunicationComplexity/QuantumCommProtocol.lean`: canonical two-party
  `QuantumCommProtocol` with unlimited finite-dimensional shared entanglement and Yao–Kremer
  transcript decomposition.
- `PaperLib/Computability/CommunicationComplexity/QuantumCommFactorization.lean`:
  entanglement-independent Schmidt operator factorization and Linial–Shraibman Lemma 10.
- `PaperLib/Computability/CommunicationComplexity/QuantumCommAmplification.lean`: amplified QMA
  communication factorization via Bernstein majority polynomials on the acceptance operator.
- `PaperLib/Computability/CommunicationComplexity/IndexPatternMatrix.lean`: indexing gadget $g_k$,
  pattern matrix $\mathrm{PM}_k(\psi)$, and Sherstov's exact spectral-norm identity.

## Formalization Notes

During formalization of `arXiv:2607.08888`, four edge-case boundary conditions in literal compiled
statements were identified and resolved with sharp repairs and compiling counterexamples under
standard Lean axioms, and one modeling convention regarding DNF explicitness is noted below:

1. **Equality edge case in Theorem 2.1 (`prelims.tex:54-63`)**: The literal non-strict
   correlation condition $\langle f, \psi \rangle \ge \varepsilon$ permits equality, which does not
   exclude a degree-$d$ $\varepsilon$-approximation. Witnessed by
   `Papers.arxiv_2607_08888.apdeg_dual_nonstrict_counterexample` ($n = 2, d = 1, \varepsilon = 1/2$,
   $f = \mathrm{AND}_2$, $\psi = -\frac{1}{4}\chi_{\{0,1\}}$, $p(x) = \frac{1}{2}(1 + x_0 + x_1)$).
   The sharp repair requires strict correlation $\langle f, \psi \rangle > \varepsilon$, proved in
   `PaperLib.QueryComplexity.lt_signApproxDegree_iff` and `lt_oneSidedApproxDegree_iff`.
2. **Equality edge case in Lemma 3.2 (`sbqp-lower-bound.tex:12-20`)**: Likewise, the literal
   non-strict condition $\langle \varphi, f \rangle \ge 2\varepsilon$ fails at equality. Witnessed by
   `Papers.arxiv_2607_08888.sbqp_dual_nonstrict_counterexample` ($n = 2, d = 1, M^* = 1, \varepsilon = 1/4$,
   $f = \mathrm{OR}_2$, $\varphi = \frac{1}{4}\chi_{\{0,1\}}$, $p(x) = \frac{1}{4}(-3 + 3x_0 + 3x_1)$).
   The sharp repair requires strict correlation $\langle \varphi, f \rangle > 2\varepsilon$ (with
   $M^* > 0$), proved in `Papers.arxiv_2607_08888.sbqp_dual`.
3. **Parameter regime in Theorem 4.5 Part 1 (`qma-dt-batch-ver.tex:120`)**: The
   proof chooses block factor $m' = (mn)^{1/3}$, which requires $m' \le m$, i.e., $n \le m^2$.
   Without this condition the literal bound $\mathrm{QMA}^{dt}(\mathrm{AND}_m \circ \mathrm{OR}_n^m) = \Omega((mn)^{1/3})$
   fails at $m = 1$, where $\mathrm{OR}_n$ admits a $1$-query QMA protocol with witness length
   $\lceil \log_2 n \rceil$. Witnessed by
   `Papers.arxiv_2607_08888.qma_dt_lower_bounds_andOr_unconstrained_counterexample`. The sharp
   repair adds $n \le m^2$ in `Papers.arxiv_2607_08888.qma_dt_lower_bounds_andOr`, preserving
   the balanced headline corollary Theorem 1.3 Part 1,
   $\mathrm{QMA}^{dt}(\mathrm{AND}_{N} \circ \mathrm{OR}_{N^2}^{N}) = \Omega(N)$
   (`Papers.arxiv_2607_08888.qma_dt_lower_bounds_andOr_balanced`).
4. **Low-$Q$ regime in Lemma 5.2 (`qma-cc-batch-ver.tex:12-21`)**: The proof
   establishes $2 c' + w + 2 \ge Q$ and deduces $c \ge \min\{\Omega(Q/w), \Omega(Q/\log(1/\alpha))\}$,
   which requires $Q$ to dominate $w + 2$. Without a lower bound on $Q$, a zero-communication,
   zero-witness protocol can compute $F \equiv -1$ while $Q > 0$. Witnessed by
   `Papers.arxiv_2607_08888.pattern_matrix_method_unconstrained_counterexample` ($X = Y = \mathrm{Fin}\,10$,
   $F \equiv \mathrm{true}$, $\Psi = \frac{1}{500}(10 I - 5 J)$, $w = c = 0$, $Q \ge \log_2(9/8) > 0$).
   We prove both the exact bound $2 c' + w + 2 \ge Q$ (`pattern_matrix_method_exact`) and the sharp
   asymptotic bound under $Q \ge 2(w + 2)$ (`pattern_matrix_method`). All downstream communication
   theorems (`qma_cc_tradeoff_c_large`, `qma_cc_lb_small_error`) hold literally as stated by using
   the non-constancy bound $c \ge 1$ when $Q < 2(w + 2)$.
5. **Existential DNF formalization (Theorem 1.1, Theorem 2.2, and Corollary 4.3)**: The source
   paper states that the hard polynomial-size, constant-width DNF family $f_n$ is *explicit*
   (meaning a polynomial-time uniform algorithm prints a description of $f_n$ on input $n$). In
   Lean, `PaperLib.QueryComplexity.sherstov_dnf_high_large_error_apdeg` (Theorem 2.2) and
   `Papers.arxiv_2607_08888.dnf_batch_verification` (Theorem 1.1 / Corollary 4.3) formalize this
   existentially as a bounded-size ($\le n^k$), bounded-width ($k$) formula `DNF (Fin n)` without
   attaching a polynomial-time uniformity predicate to the type.

## Fidelity Table

| Source result (file:line) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| Theorem 2.1 (`prelims.tex:54-63`) | `PaperLib.QueryComplexity.lt_signApproxDegree_iff`, `PaperLib.QueryComplexity.lt_oneSidedApproxDegree_iff`, `Papers.arxiv_2607_08888.apdeg_dual_nonstrict_counterexample` | Matches `n, d, f, ε ≥ 0`; repairs non-strict correlation `≥ ε` to strict `> ε` | Exact LP duality iff for both two-sided and one-sided approximate degree | Canonical `lowDegree`, `PureHighDegree`, `l1Norm`, `innerSum`, `signApproxDegree`, `oneSidedApproxDegree` | Strict repair proved with compiling equality counterexample; standard Lean axioms | `SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes)` |
| Theorem 2.2 (`prelims.tex:120-124`) | `PaperLib.QueryComplexity.sherstov_dnf_high_large_error_apdeg` | Matches `δ > 0, c ≥ 1, n ≥ n₀` | Existential width-`k`, size-`≤ n^k` `DNF (Fin n)` with `adeg_{1-n^{-c}}(φ) > C n^{1-δ}` (without poly-time uniformity predicate) | Canonical `Cslib.Logic.PL.DNF`, `signApproxDegree` | Proved unconditionally via iterative boosting; standard Lean axioms | `FAITHFUL` |
| Theorem 2.3 (`prelims.tex:72-76`) | `PaperLib.QueryComplexity.marriott_watrous_query_amplification` | Matches `QMAQueryProtocol`, completeness `a`, soundness `b`, error `2^{-r}` | Exact witness-preserving amplification with `≤ 2 q (⌈32 r/(a-b)^2⌉ + 1)` queries | Canonical `QMAQueryProtocol` over `Cslib.Quantum` | Spectral theorem + coherent deferred measurement; standard Lean axioms | `FAITHFUL` |
| Lemma 3.2 (`sbqp-lower-bound.tex:12-20`) | `Papers.arxiv_2607_08888.sbqp_dual`, `Papers.arxiv_2607_08888.sbqp_dual_nonstrict_counterexample` | Matches `f, M* > 0, ε ≥ 0, d`; repairs non-strict `⟨φ, f⟩ ≥ 2ε` to strict `> 2ε` | No degree-`d` `(M*, ε)`-SBQP approximation exists | `IsSBQPApprox`, `HasSBQPApproxDeg`, `RelaxedSBQPDual` | Non-degenerate witnesses + compiling equality counterexample; standard Lean axioms | `SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes)` |
| Theorem 3.3 (`sbqp-lower-bound.tex:62-64`) | `Papers.arxiv_2607_08888.and_oneSidedApproxDegree_bounds` (recalling `PaperLib.QueryComplexity.and_oneSidedApproxDegree_bounds`) | Matches `m ≥ 1`, `γ ∈ [2^{-m}, 1/3]` | `(1/25) √(m log₂(1/γ)) < adeg⁻_γ(AND_m) ≤ 20 √(m log₂(1/γ))` | Canonical `oneSidedApproxDegree`, `andFun` | Proved end-to-end (Chebyshev upper bound + symmetrization/Markov–Bernstein lower bound); standard Lean axioms | `FAITHFUL` |
| Lemma 3.4 (`sbqp-lower-bound.tex:73-83`) | `Papers.arxiv_2607_08888.sherstov_polynomial` | Matches even `k : ℕ`, `z ∈ [-1, 1]^m`, `η ∈ [0, 1)` | Nonnegativity on `[-1, 1]^m` and exact binomial expectation upper bound | `sherstovPoly` | Multilinearity + falling-factorial identity; standard Lean axioms | `FAITHFUL` |
| Theorem 3.5 (`sbqp-lower-bound.tex:92-101`) | `Papers.arxiv_2607_08888.sbqp_lb_dual`, `Papers.arxiv_2607_08888.sbqp_lb` | Matches `Even k`, `k ≤ d_ψ`, `η ∈ (0, 1)`, `ε, M > 0`, Eqs. (1)–(2), `adeg_{1-η}(f) > d`, `adeg⁻_γ(AND_m) > d_ψ` | Constructs normalized relaxed SBQP dual `Φ` of degree `≥ (d+1)(d_ψ+1-k)-1` and rules out SBQP approximations | `RelaxedSBQPDual`, `HasSBQPApproxDeg`, `blockComp`, `sherstovPoly` | Generalizes `d ≥ 1` to `d : ℕ`; standard Lean axioms | `GENERALIZES` |
| Corollary 3.6 (`sbqp-lower-bound.tex:213-218`) | `Papers.arxiv_2607_08888.large_error_to_sbqp_dual`, `Papers.arxiv_2607_08888.large_error_to_sbqp` | Matches `c > 0`, `m ≥ m₀`, `d ≥ 1`, `ε ∈ [2^{-m-2}, 1/12]` (and `ε ≤ 2^{-C₁ m}` for `c < 1`), `M` upper bound, `adeg_{1-m^{-c}}(f) > d` | Degree `Ω(d √(m log₂(1/ε)))` lower bound and relaxed dual construction | `RelaxedSBQPDual`, `HasSBQPApproxDeg`, `blockComp` | Covers both `c ≥ 1` and `c < 1`; standard Lean axioms | `FAITHFUL` |
| Corollary 3.7 (`sbqp-lower-bound.tex:266-269`) | `Papers.arxiv_2607_08888.const_error_to_sbqp_dual`, `Papers.arxiv_2607_08888.const_error_to_sbqp` | Matches `m ≥ m₀`, `d ≥ 1`, `adeg_{1/3}(f) > d` | Relaxed `(2^{m-1}, 2^{-m-2}, Ω(dm))`-SBQP dual and degree lower bound | `RelaxedSBQPDual`, `HasSBQPApproxDeg`, `blockComp` | Uses normalized parity + `3^19` amplification; standard Lean axioms | `FAITHFUL` |
| Lemma 4.1 (`qma-dt-batch-ver.tex:4-6`) | `Papers.arxiv_2607_08888.qma_to_sbqp`, `Papers.arxiv_2607_08888.qma_to_sbqp_le_half` | Matches `QMAQueryProtocol n w` computing `f` with error `1/3`, `ε > 0` | `(2^{w+2}, ε)`-SBQP approximation of degree `≤ 1160 q (w + ⌈log₂(1/ε)⌉ + 2)` (`O(q max(w, log₂(1/ε)))` for `ε ≤ 1/2`) | `QMAQueryProtocol`, `HasSBQPApproxDeg` | Uses `marriott_watrous_query_amplification`; standard Lean axioms | `FAITHFUL` |
| Theorem 4.2 & Theorem 1.2 Part 1 (`qma-dt-batch-ver.tex:28-31`) | `Papers.arxiv_2607_08888.qma_dt_tradeoffs_c_big` | Matches `C_w > 0`, `m ≥ m₀`, `d ≥ 1`, `w ≤ C_w m`, `adeg_{1-1/m}(f) > d` | Query complexity `≥ c_q d √(m / max(w, 1))` | `QMAQueryProtocol`, `blockComp`, `signApproxDegree` | Covers `w = 0` via `max(w, 1)`; standard Lean axioms | `GENERALIZES` |
| Corollary 4.3 & Theorem 1.1 (`qma-dt-batch-ver.tex:51-57`) | `Papers.arxiv_2607_08888.dnf_batch_verification` | Matches `δ > 0`, `a > 0` (generalizing `a ∈ (0, 1]`), `n ≥ n₀`, `n^a ≤ m ≤ n` | Bounded-size/width `DNF (Fin n)` (existential, without poly-time uniformity predicate) with `O(k √m)`-query, `k m ⌈log₂ n⌉`-witness protocol AND `min(Ω(n^{1-δ} √(m/w)), Ω(n^{1-δ} m/w))` lower bound for `w ≤ τ' m log₂ n` | `Cslib.Logic.PL.DNF`, `QMAQueryProtocol`, `dnf_batch_qmaQueryProtocol` | Both Grover upper bound and Sherstov DNF lower bound proved under standard Lean axioms | `GENERALIZES` |
| Theorem 4.4 & Theorem 1.2 Part 2 (`qma-dt-batch-ver.tex:90-96`) | `Papers.arxiv_2607_08888.qma_dt_lb_small_error` | Part 1: `c > 0, C_w > 0, m ≥ m₀, w ≤ C_w m, adeg_{1-m^{-c}}(f) > d`. Part 2: `m ≥ m₀, w ≤ m - 3, adeg_{1/3}(f) > d` | Both parts give `P.queries ≥ c_q d` | `QMAQueryProtocol`, `blockComp`, `signApproxDegree` | Proved strictly under standard Lean axioms | `FAITHFUL` |
| Theorem 4.5 Part 1 & Theorem 1.3 Part 1 (`qma-dt-batch-ver.tex:120`) | `Papers.arxiv_2607_08888.qma_dt_lower_bounds_andOr`, `Papers.arxiv_2607_08888.qma_dt_lower_bounds_andOr_balanced`, `Papers.arxiv_2607_08888.qma_dt_lower_bounds_andOr_unconstrained_counterexample` | Matches `m, n ≥ 1`, `N₀ ≤ m n`; adds sharp `n ≤ m²` repair (counterexample at `m = 1`) | `qmaQueryComplexity (AND_m ∘ OR_n^m) ≥ C (m n)^{1/3}` and `qmaQueryComplexity (AND_N ∘ OR_{N²}^N) ≥ C N` | `qmaQueryComplexity`, `andOr_signApproxDegree_lower`, `comapLiteral` | Non-vacuity + compiling `m = 1` counterexample; standard Lean axioms | `SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes)` |
| Theorem 4.5 Part 2 & Theorem 1.3 Part 2 (`qma-dt-batch-ver.tex:121`) | `Papers.arxiv_2607_08888.qma_dt_lower_bounds_surj` | Matches `b ≥ b₀` (`N = 2^{b+1}, R = 2^b`) | `qmaQueryComplexity (SURJ_{2^{b+1}, 2^b}) ≥ C (2^{b+1})^{3/7} / b^p` | `surjFun`, `disjointRangeEmbed`, `qmaQueryComplexity` | Proved unconditionally using `bkt_surj_apdeg_lower`; standard Lean axioms | `FAITHFUL` |
| Theorem 4.5 Part 3 & Theorem 1.3 Part 3 (`qma-dt-batch-ver.tex:122`) | `Papers.arxiv_2607_08888.qma_dt_lower_bounds_kED` | Matches `k ≥ 2`, `b ≥ b₀` (`N = R = 2^b`) | `qmaQueryComplexity (kED_{2^b, 2^b}) ≥ C (2^b)^{(3k-1)/(7k-1)} / b^p` | `kEDFun`, `disjointRangeEmbed`, `qmaQueryComplexity` | Proved unconditionally using `mtz_kED_apdeg_lower`; standard Lean axioms | `FAITHFUL` |
| Lemma 5.1 (`qma-cc-batch-ver.tex:5-10`) | `Papers.arxiv_2607_08888.linial_shraibman` (recalling `PaperLib.CommunicationComplexity.linial_shraibman_factorization`) | Matches witness-free `QuantumCommProtocol X Y 0` with unlimited shared entanglement | Real matrices `A, B` with `A * B = P.acceptMatrix`, `‖A‖_F ≤ 2^c √\|X\|`, `‖B‖_F ≤ 2^c √\|Y\|` | `QuantumCommProtocol`, `frobeniusNorm` | Zero entanglement-dimension dependence; standard Lean axioms | `FAITHFUL` |
| Lemma 5.2 (`qma-cc-batch-ver.tex:12-21`) | `Papers.arxiv_2607_08888.pattern_matrix_method_exact`, `Papers.arxiv_2607_08888.pattern_matrix_method`, `Papers.arxiv_2607_08888.pattern_matrix_method_unconstrained_counterexample` | Matches `F, Ψ, ‖Ψ‖₁ = 1, α > 0, ‖Ψ‖ > 0, β 2^{w+2} ≤ α`; repairs asymptotic conclusion with `Q ≥ 2 (w + 2)` | Exact `Q ≤ 2 c' + w + 2` and asymptotic `c ≥ (1/9600) min(Q/max(w,1), Q/max(log₂(1/α),1))` | `QuantumCommProtocol`, `matrixL1Norm`, `spectralNorm` | Exact bound + compiling `c = w = 0` counterexample; standard Lean axioms | `SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes)` |
| Lemma 5.5 (`qma-cc-batch-ver.tex:67-72`) | `Papers.arxiv_2607_08888.pattern_matrix_spectral_norm` (recalling `PaperLib.CommunicationComplexity.spectralNorm_patternMatrix`) | Matches `n : ℕ, k ≥ 1, ψ : BitString n → ℝ` | Exact identity `‖PM_k(ψ)‖ = √(2^{nk} (2k)^n) max_S (\|ψ̂(S)\| k^{-\|S\|/2})` | `patternMatrix`, `spectralNorm`, `fourierCoeff` | Orthogonal idempotent proof; standard Lean axioms | `FAITHFUL` |
| Theorem 5.6 (`qma-cc-batch-ver.tex:74-77`) | `Papers.arxiv_2607_08888.qma_cc_tradeoff_c_large` | Matches `k ≥ 2, C_w > 0, m ≥ m₀, d ≥ 1, w ≤ C_w m, adeg_{1-1/m}(f) > d` | `P.comm ≥ c_cc d √(m / max(w, 1))` | `QuantumCommProtocol`, `indexGadget`, `patternMatrix` | Literally true as stated (via `comm_pos_of_depends_on_fst` for small `Q`); standard Lean axioms | `GENERALIZES` |
| Theorem 5.7 (`qma-cc-batch-ver.tex:145-151`) | `Papers.arxiv_2607_08888.qma_cc_lb_small_error` | Matches `k ≥ 2`; Part 1 (`c > 0, C_w > 0, w ≤ C_w m, adeg_{1-m^{-c}}(f) > d`), Part 2 (`w ≤ m - 4, adeg_{1/3}(f) > d`) | Both parts give `P.comm ≥ c_cc d` | `QuantumCommProtocol`, `indexGadget`, `patternMatrix` | Literally true as stated; standard Lean axioms | `FAITHFUL` |
| Matching `QMA^cc` lower bounds (`qma-cc-batch-ver.tex:165`) | `Papers.arxiv_2607_08888.qma_cc_lower_bounds_andOr`, `Papers.arxiv_2607_08888.qma_cc_lower_bounds_surj`, `Papers.arxiv_2607_08888.qma_cc_lower_bounds_kED` | Matches `k ≥ 2` (and `n ≤ m²` for AND–OR), `b ≥ b₀` | `Ω((mn)^{1/3})`, `Ω̃((2^{b+1})^{3/7})`, and `Ω̃((2^b)^{(3k-1)/(7k-1)})` communication lower bounds | `qmaCommComplexity`, `commProtocolComap`, `gadget_comapLiteral` | Lifts query reductions cleanly via `gadget_comapLiteral`; all proved unconditionally under standard Lean axioms | `FAITHFUL` |
