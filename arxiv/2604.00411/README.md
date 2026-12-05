# Efficient DPF-Based Error-Detecting Information-Theoretic Private Information Retrieval Over Rings

## Formalization Notes

This file documents mathematical statement discrepancies in Pengzhen Ke, Liang Feng Zhang, Huaxiong
Wang, and Li-Ping Wang, *Efficient DPF-based Error-Detecting Information-Theoretic Private
Information Retrieval Over Rings* (`arXiv:2604.00411v1`, `arxiv_ver.tex`),
together with the corresponding formal repairs and compiling counterexamples in `Papers/arxiv_2604_00411/`.

### 1. Statistical-Privacy Slack in Theorem 3 (`\label{thm:verifiable}`, lines 725–731) and Theorem 7 (`\label{thm:verifiable2}`, lines 965–971)

- **Compiled statement**: Theorem 3 (`arxiv_ver.tex:725–727`) asserts that the single-key ring-based
  itED-PIR scheme $\Gamma$ is $\bigl(t, \frac{1}{|\mathbb{R}^*|}\bigr)$-verifiable
  whenever the underlying itDPF scheme $\Pi$ is $t$-private (and Corollary 1 at lines 746–753
  applies this exact bound to statistically $1$-private itDPFs). Analogously, Theorem 7
  (`arxiv_ver.tex:965–967`) asserts $\bigl(t, \frac{2^m - 1}{|\mathbb{R}^*|}\bigr)$-verifiability for
  $m$-bit entries whenever $\Pi$ is $t$-private.
- **Note**: In Section 2.1 (Remark 1, lines 360–365),
  "$t$-private" encompasses both perfect $t$-privacy and statistical $t$-privacy (statistical
  distance $\delta(\lambda)$ negligible in $\lambda$). When $\Pi$ is only statistically $t$-private,
  a coalition $V$ of at most $t$ malicious servers observes keys distributed within statistical
  distance $\delta(\lambda)$ of a $\beta$-independent marginal, so its distinguishing advantage on
  $\beta \in \mathbb{R}^*$ can increase the false-acceptance probability by up to $\delta(\lambda)$
  beyond the uniform-unit bound of Lemma 1.
- **Counterexample**: `Papers.arxiv_2604_00411.statisticalPrivacy_verifiability_slack_counterexample`
  (`Examples.lean`) constructs an explicit $2$-server, $1$-bit itDPF `biasedTwoServerDPF` over
  $\mathbb{Z}_3$ (`|\mathbb{R}^*|^{-1} = 1/2`) that is correct (`biasedTwoServerDPF_isCorrect`) and
  statistically $1$-private (`biasedTwoServerDPF_isStatisticallyPrivate`, with distance schedule
  $\varepsilon(\lambda) = \frac{1}{3} \cdot 2^{-\lambda}$), yet for every $0 < \varepsilon \le 1/3$
  an adversary controlling $V = \{0\}$ achieves false-acceptance probability
  $\frac{1}{2} + \frac{\varepsilon}{2} > \frac{1}{2}$, giving a counterexample to $(1, 1/2)$-verifiability without
  statistical-distance slack.
- **Formalization**: `BinaryScheme.lean` and `MBitScheme.lean` prove both the exact constant bound under
  perfect $t$-privacy (`ringEDPIR_isVerifiable_of_perfectPrivate`,
  `mBitRingEDPIR_isVerifiable_of_perfectPrivate`) and the quantitative bound with additive slack
  $+\,\delta(\lambda)$ under statistical $t$-privacy
  (`ringEDPIR_isVerifiable_of_statisticallyPrivateWith`,
  `mBitRingEDPIR_isVerifiable_of_statisticallyPrivateWith`, and `corollary1_boyle2022` /
  `corollary1_li2025` in `Corollaries.lean`).

### 2. Embedding Capacity Condition $2^m \le p^\tau$ and Verification Set in Appendix A (`\label{sec:mbit}`, lines 848–935)

- **Compiled statement**: Appendix A states that the generalized construction $\Gamma'$
  (`\label{fig:mbit construction}`, lines 848–897) targets databases with $m$-bit entries for
  "arbitrary positive integer $m$" (line 902), and Theorem 5 (`\label{thm:correctness2}`, lines
  906–908) states that $\Gamma'$ is correct whenever $\Pi$ is correct, without restricting $m$
  relative to the ring size $p^\tau$. In addition, step 2 of $\mathsf{Rec}$ in Fig. 4 (line 892)
  and the display of Lemma 2 (`\label{Lemma:verifiability2}`, line 925) write $\{0,1\}$ where
  $\{0,1\}^m$ is written in the proof body (lines 940–953).
- **Note**: Each server answer $a_j \in \mathbb{Z}_{p^\tau}$ and reconstructed value
  $\beta^{-1} \cdot R_{\mathrm{agg}} \in \mathbb{Z}_{p^\tau}$ can take at most $p^\tau$ distinct
  values. When $2^m > p^\tau$, by the pigeonhole principle no encoding and deterministic
  reconstruction over $\mathbb{Z}_{p^\tau}$ can recover arbitrary $m$-bit entries $x_\alpha \in \{0,1\}^m$.
- **Counterexample**: `Papers.arxiv_2604_00411.mBitRingEDPIR_not_isCorrect_of_gt` (`Examples.lean`)
  instantiates `mBitRingEDPIR` at $m = 2$, $p = 2$, $\tau = 1$ ($2^m = 4 > 2 = p^\tau$) with the
  correct $2$-server additive-sharing itDPF `additiveSharingDPF` and proves
  `¬ (mBitRingEDPIR 2 dpf).IsCorrect`.
- **Formalization**: `MBitScheme.lean` decodes $m$-bit strings via `zmodToBits m` (checking membership in
  the $m$-bit verification set $\{0, \dots, 2^m - 1\}$) and adds the sharp capacity hypothesis
  `hm : 2 ^ m ≤ p ^ τ` to `mBitRingEDPIR_isCorrect`.

### 3. Zero-Divisor Multiplicity in the Proof of Lemma 2 (`\label{Lemma:verifiability2}`, lines 957–962)

- **Compiled proof step**: In the proof of Lemma 2 (`arxiv_ver.tex:957–960`), after bounding the
  false-acceptance probability by $\sum_{\hat{x}_\alpha \in \{0,1\}^m \setminus \{x_\alpha\}} \Pr[\Delta = \beta \cdot (\hat{x}_\alpha - x_\alpha)]$,
  the text states: *"For the multiplicative group $\mathbb{R}^*$, the non-zero linear constraint has
  at most one solution ... Given that the number of solutions is at most 1 for each term, it follows
  that $v \le \frac{2^m - 1}{|\mathbb{R}^*|}$."*
- **Note**: In $\mathbb{R} = \mathbb{Z}_{p^\tau}$ with $\tau \ge 2$, the difference
  $\hat{x}_\alpha - x_\alpha \neq 0$ can be a non-unit zero divisor divisible by $p^k$ ($1 \le k < \tau$).
  When $\Delta \neq 0$ is also divisible by $p^k$ with the same $p$-adic valuation, the equation
  $\Delta = \beta \cdot (\hat{x}_\alpha - x_\alpha)$ has $p^k > 1$ solutions $\beta \in \mathbb{R}^*$
  for that single $\hat{x}_\alpha$.
- **Counterexample**: `Papers.arxiv_2604_00411.zmod4_unit_linear_two_solutions` (`Examples.lean`)
  exhibits $p = 2, \tau = 2, m = 2$, $x_0 = (0,0)$, $y = (0,1)$ (encoding $2 \in \mathbb{Z}_4$), and
  $\Delta = 2 \neq 0$, for which $\Delta = \beta \cdot (y - x_0)$ holds for both units
  $\beta = 1$ and $\beta = 3$ in $\mathbb{Z}_4^\times$ ($2 > 1$ solutions).
- **Formalization**: While individual terms in the sum can exceed $1 / |\mathbb{R}^*|$, Lemma 2's overall
  conclusion $\Pr[\text{false acceptance}] \le \frac{2^m - 1}{p^\tau - p^{\tau - 1}}$ remains true!
  In `MBitScheme.lean` (`card_stabilizer_zmod_prime_pow_le`, `card_fiber_unit_mul_zmod_prime_pow_le`,
  `card_filter_dvd_sub_le`, and `card_bad_units_mbit_le`), we prove that if $v_p(\Delta) = k < \tau$,
  each achievable target difference $\hat{x}_\alpha - x_\alpha$ must be divisible by $p^k$ (at most
  $\lfloor (2^m - 1) / p^k \rfloor$ such $\hat{x}_\alpha \neq x_\alpha$ exist in $\{0, \dots, 2^m - 1\}$),
  and each fiber of $\beta \mapsto \beta^{-1} \Delta$ has size at most $p^k$, so the total number of
  bad units $\beta \in (\mathbb{Z}_{p^\tau})^\times$ is at most
  $p^k \cdot \lfloor (2^m - 1) / p^k \rfloor \le 2^m - 1$.

## Source & Attribution

- **Title**: *Efficient DPF-based Error-Detecting Information-Theoretic Private Information Retrieval Over Rings*
- **Author(s)**: Pengzhen Ke, Liang Feng Zhang, Huaxiong Wang, Li-Ping Wang
- **Copyright**: Copyright © 2026 Pengzhen Ke, Liang Feng Zhang, Huaxiong Wang, Li-Ping Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.00411 (`arXiv:2604.00411v1`); arXiv cs.CR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes Pengzhen Ke, Liang Feng Zhang, Huaxiong Wang, and Li-Ping Wang, *Efficient DPF-based Error-Detecting Information-Theoretic Private Information Retrieval Over Rings* (`arXiv:2604.00411v1`), **strictly under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms or `megatheorem`s.

- **Main results (`BinaryScheme`, `MBitScheme`)**: All definitions, constructions, lemmas, and theorems in Sections 2–3 (`Fig. 1–3`, Theorems 1–4, Lemma 1) and Appendix A (`Fig. 4`, Theorems 5–7, Lemma 2) are formalized directly on `ZMod (p ^ τ)` using `PMF` distributions and `Computability.statisticalDistance`.
- **Concrete instantiations (`Corollaries`)**: Corollaries 1–4 (`coro:1`–`coro:4`) instantiate `ringEDPIR` parametrically over any `ItDPFScheme` matching the cited key-size and privacy hypotheses from Boyle–Gilboa–Ishai–Kolobov (2022) and Li–Ke–Zhang (2025). The existence of those external subpolynomial itDPF schemes (Table 1) is taken as explicit `ItDPFScheme` and asymptotic `keyBitLen` hypotheses rather than proved from scratch or axiomatized; unconditional $(\ell - 1)$-private additive-sharing itDPFs are additionally constructed in `Examples` to inhabit all hypotheses over genuine prime-power rings (`ZMod (2 ^ 3)` and `ZMod (3 ^ 2)`).
- **Statement discrepancies (`## Formalization Notes`)**: Documented discrepancies cover statistical-privacy verifiability slack (`\frac{1}{|\mathbb{R}^*|}` vs. `\frac{1}{|\mathbb{R}^*|} + \delta(\lambda)`), the `m`-bit database capacity condition (`2^m \le p^\tau`) and reconstruction membership check in Appendix A, and Corollary 4 parameter edge conditions (`d, t \ge 1`, `2d + 1 \ge t`); see [Formalization Notes](#formalization-notes).

## Module Map

| Module | Contents | Source Sections |
|:--- |:--- |:--- |
| [Papers/arxiv_2604_00411.lean](Papers/arxiv_2604_00411/) | Root export umbrella | All |
| [Preliminaries.lean](Papers/arxiv_2604_00411/Preliminaries.lean) | `pointFunction`, `IsNegligible`, `ItDPFScheme`, `ItEDPIRScheme`, `verExperiment`, `commComplexity`, `apirScheme` | Sec. 2 (`\label{preliminaries}`, Fig. 1–2) |
| [BinaryScheme.lean](Papers/arxiv_2604_00411/BinaryScheme.lean) | `ringEDPIR`, correctness, perfect/statistical `t`-privacy, `card_units_zmod_prime_pow`, verifiability, query/answer/communication complexity | Sec. 3 (`\label{sec:pirrv}`, Fig. 3, Thm. 1–4, Lem. 1) |
| [Corollaries.lean](Papers/arxiv_2604_00411/Corollaries.lean) | Asymptotic complexity and verifiability instantiations for Corollaries 1–4 (`c₁`, `c₂`, `subpolyExp`) | Sec. 3.2 (`\label{coro:1}`–`\label{coro:4}`, Table 2) |
| [MBitScheme.lean](Papers/arxiv_2604_00411/MBitScheme.lean) | Bit-string encoding (`bitsToNat`, `bitsToZMod`, `zmodToBits`), `mBitRingEDPIR`, correctness, `t`-privacy, `(t, (2^m - 1) / |\mathbb{R}^*|)` verifiability | Appendix A (`\label{sec:mbit}`, Fig. 4, Thm. 5–7, Lem. 2) |
| [Examples.lean](Papers/arxiv_2604_00411/Examples.lean) | Unconditional additive-sharing itDPF `additiveSharingDPF`, joint prime-power ring witnesses (`ZMod 8`, `ZMod 9`), and formalization notes counterexamples | Non-vacuity & `## Formalization Notes` |
