# Weighted Unequal Error Protection over a Rayleigh Fading Channel

Lean 4 formalization of Adeel Mahmood, *"Weighted Unequal Error Protection over a Rayleigh
Fading Channel"* (`arXiv:2602.24225v2`).

All definitions, intermediate lemmas, propositions, theorems, corollaries, algorithms, and
counterexamples are formalized inside `namespace Papers.arxiv_2602_24225` and proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external axioms or
`sorry`.

## Formalization Notes

This section records mathematical discrepancies identified during the Lean 4 formalization of
Adeel Mahmood, *"Weighted Unequal Error Protection over a Rayleigh Fading Channel"*
(`arXiv:2602.24225v2`). Only compiled statements in `arXiv:2602.24225v2` that are mathematically
false under the paper's standing assumptions are listed, together with machine-checked
counterexamples and adjusted formulations.

---

### 1. Section I (PDS SIC Cancellation) and Section III, Theorem 1

- **Location in `arXiv:2602.24225v2`**: Section I, PDS successive interference cancellation step
  (`main.tex:546`, equation
  $\mathbf{Y}^{(i+1)} = \mathbf{Y}^{(i)} - \sqrt{\alpha_i P}\, \operatorname{f}_i(\widehat{B}_i^m)$)
  and Section III, Theorem 1 (`\label{PDSfiniteblocklengthbound}`, `main.tex:735-762`, operational
  achievability of $\max_{\vec{\alpha} \in \Delta^{K-1}} G_n(\vec{\alpha})$ with $G_n$ using the
  product $\prod_{j=1}^i (1 - \mathcal{E}(n, R, \rho_j))$).
- **Note**:
  1. **Missing fading factor $H$ in SIC subtraction**: The channel output (`\label{channel_model}`, `main.tex:511, 534`) is
     $\mathbf{Y} = H \sum_{j=1}^K \sqrt{\alpha_j P}\, \mathbf{X}_j + \mathbf{Z}$,
     but the displayed SIC recursion (`main.tex:546`) subtracts
     $\sqrt{\alpha_i P}\, \operatorname{f}_i(\widehat{B}_i^m)$ without multiplying by the fading
     coefficient $H$. Whenever $H \neq 1$, even perfect decoding of layer $i$ leaves residual
     self-interference $(H - 1)\sqrt{\alpha_i P}\, \mathbf{X}_i$ of power proportional to
     $|H - 1|^2 \alpha_i P$. As a result, the unscaled SIC receiver cannot achieve
     $\max_{\vec{\alpha} \in \Delta^{K-1}} G_n(\vec{\alpha})$ in general.
  2. **Chain-rule product vs. unconditional union bound across layers**: Conditioned on $|H|^2 = \gamma$
     and the prior-success event $E_i = \bigcap_{j=1}^{i-1} \{B_j^m = \widehat{B}_j^m\}$, the proof
     at `main.tex:748-760` invokes the chain-rule product
     $\prod_{j=1}^i (1 - \mathcal{E}(n, R, \rho_j))$ under the unjustified assumption that
     conditioning on $E_i$ preserves the unconditioned complex Gaussian law of
     $(\mathbf{X}_i, \dots, \mathbf{X}_K, \mathbf{Z})$ (the layers share the same noise realization
     $\mathbf{Z}$ and codebook/decoding-failure dependence). By contrast, a genie-aided union bound
     yields the unconditionally valid lower bound $\max(0, 1 - \sum_{j=1}^i \mathcal{E}(n, R, \rho_j))$.
- **Counterexample**:
  `Papers.arxiv_2602_24225.pdsOperationalObj_unscaled_lt_sSup_pdsFiniteObj_counterexample` in
  `Papers/arxiv_2602_24225/FadingPDSCounterexample.lean` exhibits $K = 2$, $m = 8$, $n = 1$,
  $P = 10^6$, $\sigma^2 = 1000$, $\vec{d} = (51/100, 49/100)$, and
  $\vec{\alpha}^\star = (4095/4096, 1/4096)$ satisfying all standing assumptions, for which every
  power allocation $\vec{\alpha} \in \Delta^1$ and every valid measurable unscaled SIC decoder
  family (`main.tex:546`) gives strictly smaller operational objective than both $G_1(\vec{\alpha}^\star)$
  and $\sup_{\vec{\alpha} \in \Delta^1} G_1(\vec{\alpha})$.
- **Formalization**:
  In `Papers/arxiv_2602_24225/FadingPDSSIC.lean`, using CSI-scaled cancellation
  $\mathbf{Y}^{(i+1)} = \mathbf{Y}^{(i)} - H \sqrt{\alpha_i P}\, \operatorname{f}_i(\widehat{B}_i^m)$
  (`pdsSICDecodeCSI`, `pdsCSIDecodedMsg`) and the union-bound finite-blocklength objective
  $G_n^{\mathrm{union}}(\vec{\alpha}) = \sum_{i=1}^K d_i \mathbb{E}\bigl[\max\bigl(0, 1 - \sum_{j=1}^i \mathcal{E}(n, R, \rho_j)\bigr)\bigr]$
  (`pdsFiniteUnionObj`), we prove the unconditional finite-blocklength achievability lower bound
  $G_n^{\mathrm{union}}(\vec{\alpha}) \le \sum_{i=1}^K d_i \mathbb{P}(B_i = \hat{B}_i^{\mathrm{CSI}})$
  (`pdsFiniteUnionObj_le_pdsOperationalObj_csi`) and its supremum form
  (`sSup_pdsFiniteUnionObj_le_sSup_pdsOperationalObj_csi`). Moreover,
  $G_n^{\mathrm{union}}(\vec{\alpha}) \le G_n(\vec{\alpha})$ (`pdsFiniteUnionObj_le_pdsFiniteObj`),
  and in `Papers/arxiv_2602_24225/FadingPDSAsymptotics.lean` both $G_n$ and $G_n^{\mathrm{union}}$
  have the exact same Theorem 2 first-order asymptotic limit.

---

### 2. Section III, Theorem 4 — Exact Tie Locus

- **Location in `arXiv:2602.24225v2`**: Section III, Theorem 4 (`\label{K=2theorem}`,
  `main.tex:868-879`), boundary case where $0 < \theta < 2^{-R/2}$, $d_2/d_1 > \xi$, and the unique
  root $q_0 \in (q^-, q^+)$ satisfies exact equality in the comparison between the interior
  candidate $\alpha^\star(q_0)$ and the boundary point $\vec{\alpha} = (1, 0)$ (i.e., tie factor
  $\Lambda(q_0) = 1$).
- **Note**: Theorem 4 states a strict inequality condition for selecting the interior point
  $\alpha^\star = (q_0 + 2^R - 1)/(q_0 + 2^R)$ (`main.tex:874`) and says "otherwise $\alpha^\star = 1$",
  stating uniqueness of the global maximizer. On the exact tie locus $\Lambda(q_0) = 1$, however,
  the interior allocation and the boundary allocation $(1, 0)$ achieve the exact same strictly
  global maximum value, so the global maximizer is not unique (both points are optimal).
- **Counterexample**:
  `Papers.arxiv_2602_24225.pdsTwoLayer_tieLocus_counterexample` in
  `Papers/arxiv_2602_24225/PDSTwoLayer.lean` exhibits $R = 2$, $P = 3 / \ln(5/4)$,
  $\sigma^2 = 1$, $\vec{d} = (16384/32009, 15625/32009)$ (with $\theta = \ln(5/4) < 1/2 = 2^{-R/2}$
  and unique root $q_0 = 4 \in (q^-, q^+)$), where $\Lambda(4) = 1$ and **both**
  $(7/8, 1/8)$ and $(1, 0)$ are distinct global maximizers of both the unmaxed and first-order
  asymptotic PDS objectives.
- **Formalization**:
  `Papers.arxiv_2602_24225.pdsTwoLayer_theorem4` in `Papers/arxiv_2602_24225/PDSTwoLayer.lean`
  proves the complete trichotomy: unique interior maximizer when $\Lambda(q_0) > 1$, unique
  boundary maximizer $(1, 0)$ when $\Lambda(q_0) < 1$ (or when $\theta \ge 2^{-R/2}$ or
  $d_2/d_1 \le \xi$), and exact two-point optimal set
  $\{(\alpha^\star(q_0), 1 - \alpha^\star(q_0)), (1, 0)\}$ (with
  $\alpha^\star(q_0) = (q_0 + 2^R - 1)/(q_0 + 2^R)$) when $\Lambda(q_0) = 1$.

---

### 3. Section III, Theorem 7 — Empty $\mathcal{L}_p$ for $\theta > 2$

- **Location in `arXiv:2602.24225v2`**: Section III, Theorem 7 (`\label{local_maximizer_thm}`,
  `main.tex:987-1008`), equation (`\label{lspecification}`, `main.tex:1001`) defining
  $\mathcal{L}_p(\theta, R, \vec{d}) = \{1 \le j \le \ell_{\mathrm{PDS}} : H_j^-(\lambda_{\min}) \ge 1 \ge H_j^-(\lambda_{\max}(j))\}$
  and claiming that the active support index $\ell$ of Algorithm 3's (`\label{algorithmlocalmax}`, `main.tex:1169-1211`) output belongs to
  $\mathcal{L}_p(\theta, R, \vec{d})$.
- **Note**: For $\theta > 2$, we have $\ell_{\mathrm{PDS}} = 1$ (so no $j \ge 2$ satisfies
  $j \le \ell_{\mathrm{PDS}}$), while at $j = 1$ the upper multiplier endpoint
  $\lambda_{\max}(1) = 4 e^{-2} d_1 / \theta$ satisfies $c_1(\lambda_{\max}(1)) = 4 e^{-2}$ and
  hence $H_1^-(\lambda_{\max}(1)) = x_1^-(\lambda_{\max}(1)) = \theta / 2 > 1$, violating the
  upper-endpoint bracket condition $H_j^-(\lambda_{\max}(j)) \le 1$. Consequently
  $\mathcal{L}_p(\theta, R, \vec{d}) = \emptyset$ for every $\theta > 2$, whereas Algorithm 3
  unconditionally includes the single-layer boundary candidate $\vec{x}^{(1)} = (1, 0, \dots, 0)$
  (active count $\ell = 1$), which is in fact the unique global maximizer for $\theta \ge 2$ by
  Theorem 5. Thus the literal claim $\ell \in \mathcal{L}_p(\theta, R, \vec{d})$ fails for every
  $\theta > 2$.
- **Counterexample**:
  `Papers.arxiv_2602_24225.pdsLocalIndexSet_eq_empty_of_two_lt` and the concrete instance
  `Papers.arxiv_2602_24225.pdsLocalIndexSet_counterexample_fin2` (at $K = 2$, $R = 1$,
  $\theta = 3$, $\vec{d} = (3/5, 2/5)$) in `Papers/arxiv_2602_24225/PDSAlgorithms.lean` prove
  that $\mathcal{L}_p(3, 1, \vec{d}) = \emptyset$ while `pdsLocalAlgOutput` returns $(1, 0)$ with
  active support size $1$.
- **Formalization**:
  `Papers.arxiv_2602_24225.pdsLocalAlgOutput_theorem_of_le_two` proves the original claim
  $\ell \in \mathcal{L}_p(\theta, R, \vec{d})$ verbatim under the sharp threshold $\theta \le 2$,
  and `Papers.arxiv_2602_24225.pdsLocalAlgOutput_theorem` covers all $\theta > 0$ by splitting
  into $\theta \le 2$ (active support $i \le \ell$ for some
  $\ell \in \mathcal{L}_p(\theta, R, \vec{d})$) and $\theta > 2$ (returning the unique global
  maximizer $(1, 0, \dots, 0)$ with active count $1$).

---

### 4. Section V — Modified Algorithm 2 Index Set for $N_5$

- **Location in `arXiv:2602.24225v2`**: Section V (`main.tex:1617-1641`), definition of Modified
  Algorithm 2 and $N_5$, Bullet 3
  (`main.tex:1633`), and the subsequent asymptotic accuracy claim (`main.tex:1641`) that the
  candidate set includes the asymptotically optimal PDS solution so $N_5 \to N_2$ as $n \to \infty$.
- **Note**: In `v2`, Section V updated $N_5$ from Modified Algorithm 3
  to Modified Algorithm 2, but Bullet 3 (`main.tex:1633`) retained
  the local-algorithm index set $\ell \in \mathcal{L}_p(\theta, R, \vec{d})$ instead of
  Algorithm 2's full active-layer range $1 \le \ell \le \ell_{\mathrm{PDS}}$. Whenever a global
  maximizer of PDS occurs at an active support size $\ell \notin \mathcal{L}_p(\theta, R, \vec{d})$
  (in particular, when the last active layer uses the secondary Lambert branch $W_{-1}$), the
  literal Bullet 3 candidate set omits $\vec{x}^{(\ell)}$ and $N_5$ fails to converge to $N_2$.
- **Counterexample**:
  `Papers.arxiv_2602_24225.pdsApproxPerf_literal_suboptimal_fin2_v2` in
  `Papers/arxiv_2602_24225/Comparison.lean` (built on the paper's own Section III secondary-branch
  instance `pdsLocalAlgOutput_suboptimal_fin2_v2` in `PDSAlgorithms.lean` at $K = 2$, $R = 6$,
  $P = 2520$, $\sigma^2 = 1$, $\theta = 1/40$, $\vec{d} = (51/100, 49/100)$) proves that
  $2 \notin \mathcal{L}_p(\theta, R, \vec{d})$ and that the literal candidate set
  `pdsModAlg1CandSet` has strictly smaller asymptotic supremum than $N_2$, so literal $N_5$
  (`pdsApproxPerf`) cannot converge to $N_2$.
- **Formalization**:
  In `Papers/arxiv_2602_24225/Comparison.lean`, we formalize both the literal v2 candidate set
  `pdsModAlg1CandSet` (`pdsApproxPerf`)—with convergence proved in all single-layer regimes and
  whenever an optimal split lies in `pdsModAlg1CandSet`—and the sharp repaired candidate set
  `pdsModAlg1FullCandSet` (`pdsFullApproxPerf`, `pdsFullUnionApproxPerf`) ranging over
  $1 \le \ell \le \ell_{\mathrm{PDS}}$, for which `tendsto_pdsFullApproxPerf` proves unconditional
  convergence $N_5^{\mathrm{full}} \to N_2$ and $N_1 - N_5^{\mathrm{full}} \to 0$ as $n \to \infty$.

## Source & Attribution

- **Title**: *Weighted Unequal Error Protection over a Rayleigh Fading Channel*
- **Author**: Adeel Mahmood
- **Copyright**: Copyright © 2026 Adeel Mahmood (retained under CC BY 4.0)
- **Source**: [https://arxiv.org/abs/2602.24225](https://arxiv.org/abs/2602.24225) (`arXiv:2602.24225v2`)
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Warranty disclaimer**: The original work and this adaptation are provided as-is without
  warranties of any kind (see CC BY 4.0 Section 5,
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modification & non-endorsement notice**: This directory contains an AI-generated Lean 4
  formalization and accompanying documentation adapted from the original preprint
  `arXiv:2602.24225v2`. Mathematical statements and proofs have been translated and formally
  verified in Lean 4, with four mathematical discrepancies documented in `## Formalization Notes`.
  No endorsement by the original author is implied.

## Scope & Notes

- **Mathematical scope**: Every compiled mathematical definition, lemma, proposition, theorem,
  corollary, remark, and algorithm across Sections I–VII and Appendices A–M of
  `arXiv:2602.24225v2` is formalized, including all `v2` additions: the `BisectionSearch` operator
  (Definition 1, Remark 1) and midpoint convergence (`BisectionSearch.lean`), the PDS mixed-branch
  reparameterization, Lemma 9 $Q_{i,\ell}'(s) > 0$, and Algorithm 1 `ComputeRootsForIndex`
  (`\label{mixed_branch_roots}`, `PDSMixedRoots.lean`), the Algorithm 3 secondary-branch
  suboptimality instance at $K = 2, R = 6, \theta = 0.025, \vec{d} = (0.51, 0.49)$
  (`PDSAlgorithms.lean`), the ORA mixed-branch reparameterization, real-analytic extension of
  $F_\ell$, finiteness of $\Lambda_\ell^{\mathrm{ORA}}$, second-order necessary condition
  $F_\ell'(t) \ge 0$, and updated Algorithm 4 (`oraGlobalAlgOutputV2`, `ORAMixedRoots.lean`), and
  the updated Section V Modified Algorithm 2 formulation (`Comparison.lean`). Four mathematical
  discrepancies found in `arXiv:2602.24225v2` are documented with machine-checked counterexamples
  and sharp repairs in `## Formalization Notes`.
- **Non-theorem empirical plots**: The numerical curve plots and empirical percentage-backoff
  observations in Figures 1–12 (Figure 1 in Section II, Figures 2–3 in Section III, and
  Figures 4–12 in Section V) are non-theorem numerical illustrations; the underlying performance
  metrics $N_1$–$N_6$, Modified Algorithms 2 and 5, asymptotic convergence guarantees, and pairwise
  dyadic ORA partitioning monotonicity are formalized in `Comparison.lean`.
- **Open conjecture noted in `v2`**: Whereas `v2` disproves the earlier PDS global-optimality
  conjecture for Algorithm 3 via the $W_{-1}$ instance (`pdsLocalAlgOutput_suboptimal_fin2_v2`),
  Section IV still explicitly leaves open whether the locally optimal ORA Algorithm 5 recovers a
  global maximizer (using only $V_{R,\theta}^+$). Accordingly, `Comparison.lean` proves
  unconditional convergence of $N_6$ to its candidate-set limit, proves $N_6 \to N_4$ in the
  single-layer regime $\theta \ge \theta_c(R)$, for $K = 1$, and whenever a global maximizer lies
  in the candidate set, and proves unconditional convergence to $N_2$ and $N_4$ for the repaired
  Modified Algorithm 2 (`pdsFullApproxPerf`) and the global Algorithms 2 and 4
  (`pdsGlobalApproxPerf`, `oraGlobalApproxPerf`, `oraGlobalApproxPerfV2`).

## Module Overview

Root export module: `Papers/arxiv_2602_24225.lean`.

| Module | Paper Section(s) | Core Formalized Content |
|:--- |:--- |:--- |
| `Defs.lean` | Sections I–IV | Importance vectors, canonical simplices (`probSimplex`, `intSimplex`, `pdsPosSimplex`, `pdsTransformedSimplex`), SNR ratio $\theta$, PDS and ORA asymptotic objectives |
| `BisectionSearch.lean` | Section II | `bisectionSearch` root-finding operator (Definition 1, Remark 1: `\mathrm{BisectionSearch}`), uniqueness specifications under strict monotonicity/antitonicity, explicit midpoint bisection iterates and geometric convergence |
| `ErrorBounds.lean` | Section II, App. D | AWGN capacity $C(\rho)$, dispersion / total variance $V(\rho)$, Gallager exponent $E_0(\rho, \gamma)$, finite-blocklength error bound $\mathcal{E}(n, R, \rho)$, asymptotic $0$/$1$ and sequential limits |
| `LaplaceBerryEsseen.lean` | Section II, App. C | Complex Gaussian information-density characteristic function and Berry–Esseen / Fourier-smoothing estimate ($\le 1/\sqrt{n}$) for i.i.d. Laplace sums |
| `GaussianCoding.lean` | Section II, App. B | Complex AWGN channel model, random-coding ensemble, minimum-distance decoding, Gallager random-coding error exponent bound (Lemma 2, Lemma 14) |
| `GaussianNormalApprox.lean` | Section II, App. C | Complex AWGN information-density Laplace law, dispersion/variance identities, normal-approximation bound (Lemma 3, Lemma 15) and combined `blockErrorBound` achievability |
| `PDSOptimization.lean` | Section III, App. E–H, J | Definition 2, bijection $M_B : \Delta_+^{K-1} \to \mathcal{S}_K$ (Lemma 4, Remark 3), prefix-maxed/unmaxed equivalence (Corollary 1), monotonicity and active-layer structure (Theorem 3, Corollary 2) |
| `PDSBellman.lean` | Section III, App. I | Dynamic programming / Bellman value-function recursion, two-layer $q$-reparameterization, and endpoint limits of $L(q)$ and $h(q)$ |
| `PDSTwoLayer.lean` | Section III, App. I, L–M | Closed-form $K = 2$ PDS optimization trichotomy (`pdsTwoLayer_theorem4`, Theorem 4), Remark 2, Lemmas 16–18, and exact tie-locus counterexample (`pdsTwoLayer_tieLocus_counterexample`) |
| `PDSKKT.lean` | Sections III, VI | Nonlinear-programming formulation of PDS, LICQ, KKT system, Lambert-$W$ branches, single-layer threshold $\theta \ge 2$ (Theorem 5), active-layer bound $\ell_{\mathrm{PDS}}$ |
| `PDSMixedRoots.lean` | Sections III, VI | v2 PDS mixed-branch reparameterization ($\beta_{i,\ell}, t_i, F_\ell, Q_{i,\ell}, M_\ell, s_{\ell,\max}$), Lemma 9 $Q_{i,\ell}'(s) > 0$, at-most-two-roots characterization, and Algorithm 1 `ComputeRootsForIndex` exactness |
| `PDSAlgorithms.lean` | Sections III, VI | Global PDS Algorithm 2 (`pdsGlobalAlgOutput`, Theorem 6) with `bisectionSearch` / Algorithm 1 `ComputeRootsForIndex` equivalence, local PDS Algorithm 3 (`pdsLocalAlgOutput`, Theorem 7 with $\theta \le 2$ and $\theta > 2$ counterexample), v2 secondary-branch suboptimality instance (`pdsLocalAlgOutput_suboptimal_fin2_v2`), SSOSC, heuristic initializations $\vec{x}_i$ |
| `FadingPDS.lean` | Section I, App. A | Quasi-static Rayleigh fading channel ensemble, PDS codebook/signal measures, power constraint identity (Lemma 1), fading SNR distribution |
| `FadingPDSSIC.lean` | Sections I, III | PDS SINR, unscaled and CSI-scaled SIC decoders, finite-blocklength PDS objectives `pdsFiniteObj` and repaired `pdsFiniteUnionObj`, CSI union-bound achievability (amended Theorem 1) |
| `FadingPDSCounterexample.lean` | Sections I, III | Machine-checked genuine-carrier counterexample (`pdsOperationalObj_unscaled_lt_sSup_pdsFiniteObj_counterexample`) proving unscaled SIC cannot achieve $\sup G_n$ |
| `FadingPDSAsymptotics.lean` | Section III, App. D | Continuity and attainment of $G_n$ and $G_n^{\mathrm{union}}$ on $\Delta^{K-1}$, Theorem 2 convergence $\lim_{n \to \infty} \max G_n = \max G$ and matching limit for $G_n^{\mathrm{union}}$ |
| `ORAOptimization.lean` | Sections IV, VII | Definition 3, asymptotic ORA objective $T(\vec{v})$, smoothness and derivative structure, critical threshold $\theta_c(R)$, active-layer structure and strict ordering (Theorem 10), branch inverses $V_{R,\theta}^\pm$ |
| `ORAAlgorithms.lean` | Sections IV, VII | ORA NLP formulation, LICQ, KKT characterization, single-layer regime $\theta \ge \theta_c(R)$ (Theorem 11), global Algorithm 4 (`oraGlobalAlgOutput`, Theorem 12), local Algorithm 5 (`oraLocalAlgOutput`, Theorem 13), SSOSC, heuristic initializations $\vec{v}_i$ |
| `ORAMixedRoots.lean` | Sections IV, VII | v2 ORA strict convexity $t''(v) > 0$ on $(0, v_{\mathrm{int}}^*)$, `bisectionSearch` identification for Algorithm 5, mixed-branch reparameterization ($F_\ell, F_\ell', t_{\ell,\mathrm{low}}, \Lambda_\ell^{\mathrm{ORA}}$), real-analytic extension and finiteness of $\Lambda_\ell^{\mathrm{ORA}}$, Cauchy–Schwarz SONC $F_\ell'(t) \ge 0$, and updated Algorithm 4 (`oraGlobalAlgOutputV2`) |
| `FadingORA.lean` | Sections I, IV | Block-concatenated ORA random-coding ensemble, integer-grid simplex $\Delta_n^{K-1}$, finite-blocklength ORA achievability bound (Theorem 8) |
| `FadingORAAsymptotics.lean` | Section IV, App. K | Largest-remainder simplex rounding map $M_I : \Delta^{K-1} \to \Delta_n^{K-1}$ (Remark 4), varying-blocklength error limits, Theorem 9 convergence $\lim_{n \to \infty} \max_{\Delta_n^{K-1}} T_n = \max_{\Delta^{K-1}} T$ |
| `Comparison.lean` | Section V | Exact metrics $N_1$–$N_4$, v2 Modified Algorithm 2 (`pdsModAlg1CandSet`, literal counterexample `pdsApproxPerf_literal_suboptimal_fin2_v2`, repaired `pdsModAlg1FullCandSet` with unconditional `tendsto_pdsFullApproxPerf`), Modified Algorithm 5 ($N_6$), Algorithm 2/4 finite-blocklength convergence (`oraGlobalApproxPerfV2`), pairwise aggregation $\vec{d}^{(i)}$ and dyadic ORA monotonicity, joint non-vacuity check |
