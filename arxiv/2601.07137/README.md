# Recovering Polynomials over Finite Fields from Noisy Character Values

Lean 4 formalization of Swastik Kopparty, *"Recovering polynomials over finite fields from noisy character values"* (`arXiv:2601.07137v1`), located in `Papers/arxiv_2601_07137/` inside `namespace Papers.arxiv_2601_07137`.

The formalization covers the Hasse-derivative and base-$\Lambda$ ($\Lambda = X^q - X$) preliminaries, the quadratic residue character recovery algorithm (`Algorithm A`, Theorem 1, `thm:A`, squarefree-core recovery, and the Section 5.6 alternate analysis), the characteristic-2 trace peeling algorithms (`Algorithm B`, `Algorithm C`, Theorem 2, `thm:B`, `thm:C`, uniqueness remark, odd-core recovery, and dual-BCH unique decoding), the theory of pseudopolynomials (`lem:pdeg-baselambda`, `lem:factormult`, `thm:pseudoSZ`, `lem:pure2`, `lem:pureb`, `lem:impure`, `lem:impureb`), the three Stepanov Weil bounds (Section 5.5), and the appendix extensions to $m$-th power residue characters (`Algorithm A_m`) and small-characteristic trace characters (`Algorithm B_p` and `Algorithm C_p`).

## Formalization Notes

This note records statement discrepancies observed relative to Swastik Kopparty, *"Recovering polynomials over finite fields from noisy character values"*, `arXiv:2601.07137v1` (`main.tex`), along with machine-checked counterexamples and adjusted formulations in Lean 4.

### 1. Missing Nonzero Hypotheses in `lem:pure2` and `lem:impure`

- **Source locations (`arXiv:2601.07137v1`, `main.tex`)**:
  - Section 5.4,  (lines 1706–1719)
  - Section 5.4,  (lines 1792–1807)
- **Note**:
  Both  and  assume parameters $c < M / 2$ (respectively $c < (1 - 2\gamma) M / 2$ with $\Delta(r_1, r_2) \leq \gamma q$), polynomials $F(X), G(X) \in \mathbb{F}_q[X]$ of degree $< cq$ that are $r$-twisted (respectively $r_1$- and $r_2$-twisted) $(h, M)$-pseudopolynomials, and $k > \frac{M}{M - 2c}(h + 1)$ (respectively $k > \frac{M}{(1 - 2\gamma)M - 2c}(h + 1)$), and conclude that there exist **nonzero** $k$-pseudopolynomials $A(X), B(X)$ of degree $< Mq$ such that $A(X) F(X) = B(X) G(X)$.

  Neither statement assumes $F(X) \neq 0$ and $G(X) \neq 0$. When $F(X) = 0$ and $G(X) = 1$ (both of which are $1$-twisted $(0, M)$-pseudopolynomials of degree $< cq$), any solution satisfying $A(X) \cdot 0 = B(X) \cdot 1$ necessarily has $B(X) = 0$, contradicting the conclusion that both $A$ and $B$ are nonzero. (By contrast, the multi-polynomial generalizations  and  only assert that $A_1, \ldots, A_m$ are *not all zero*, which remains valid even when some $F_i = 0$.)
- **Counterexamples (`Papers/arxiv_2601_07137/Errata.lean`)**:
  - `lem_pure2_counterexample` and `lem_impure_counterexample` instantiate `F = ZMod 5` ($q = 5$), $c = 1$, $h = 0$, $M = 4$, $k = 3$, $\gamma = 0$, $r = r_1 = r_2 = 1$, $F_{\mathrm{poly}} = 0$, and $G_{\mathrm{poly}} = 1$, verify all stated hypotheses (including $k < q$), and refute the existence of nonzero $A, B \in \mathbb{F}_5[X]$ satisfying $A \cdot F_{\mathrm{poly}} = B \cdot G_{\mathrm{poly}}$.
- **Adjusted formulation (`Papers/arxiv_2601_07137/TwistedRelations.lean`)**:
  - Adding the explicit nonzero hypotheses `P ≠ 0` and `Q ≠ 0` makes both conclusions hold; the amended lemmas are proved as `exists_pseudopoly_eq_mul_of_isTwistedPseudopoly` and `exists_pseudopoly_eq_mul_of_hammingDist_le`.

### 2. Missing `k ≤ q` Hypothesis in Section 5.3 Error-Locator Existence

- **Source location (`arXiv:2601.07137v1`, `main.tex`)**:
  - Section 5.3, first bullet (`lines 1643–1646`)
- **Note**:
  The claim states that for any $S \subseteq \mathbb{F}_q$ and any $c, k, M$ satisfying $|S| < \frac{c}{M} k$, there exists a nonzero polynomial $A(X) \in \mathbb{F}_q[X]$ with $\deg(A) < c q$ and $\pdeg(A) < k$ such that $\mult(A, \alpha) \geq M$ for all $\alpha \in S$. The condition $k \leq q$ is omitted (note $\pdeg(A) < q$ holds identically for every $A$, so taking $k > q$ increases $\frac{c}{M} k$ without increasing the dimension $c \cdot \min(k, q)$ of available pseudopolynomials).

  When $k > q$, $|S| < \frac{c}{M} k$ can hold even with $S = \mathbb{F}_q$ and $c = M = 1$, forcing $X^q - X \mid A$ and hence $\deg(A) \geq q = c q$ for every nonzero $A$.
- **Counterexample (`Papers/arxiv_2601_07137/Errata.lean`)**:
  - `error_locator_counterexample` instantiates `F = ZMod 2` ($q = 2$), $S = \mathbb{F}_2$ ($|S| = 2$), $c = 1$, $M = 1$, $k = 3$ (so $|S| = 2 < 3 = \frac{c}{M} k$), and proves no nonzero $A \in \mathbb{F}_2[X]$ has $\deg(A) < 2$ while vanishing on all of $\mathbb{F}_2$.
- **Adjusted formulation (`Papers/arxiv_2601_07137/Pseudopolynomials.lean`)**:
  - Adding `k ≤ Fintype.card F` makes the dimension count valid; the amended theorem is `exists_pseudopoly_vanishing_hasseDeriv`.

### 3. Algorithm $A_m$ Step 4 Modular Window, Pseudodegree, and Multiplicity Equation in Appendix B

- **Source location (`arXiv:2601.07137v1`, `main.tex`)**:
  - Appendix B, Algorithm $A_m$ Step 4 (`lines 2157–2158`) and analysis (`lines 2175, 2181–2183`)
- **Discrepancies**:
  1. Line 2175 understates $\pdeg(A_\nu) \leq e$: since the linear system `eq:linsyst-m` has auxiliary degree bound $u = 2e + (m - 1)dM$, the twisted relation yields $\pdeg(A_\nu) \leq e + 4(m - 1)dM$ and $\pdeg(B_\nu) \leq 3e + 4(m - 1)dM$.
  2. Line 2181 writes $\mu_{A_\nu} + \mu_{F_\nu} = \mu_{B_\nu} + \nu \cdot \mu_g \cdot \frac{q-1}{m}$, omitting the $+ \nu M \mu_g$ term from $G^\nu = g^{\nu(q-1)/m + \nu M}$ (or $+ M \mu_g$ when pairing $F_\nu$ with $g^{\nu(q-1)/m + M}$).
  3. Line 2158 defines the Step 4 modular uniqueness window as the open interval $\left(-\left(\frac{1}{12} - \epsilon\right) q, \left(\frac{3}{12} - \epsilon\right) q\right) \bmod q$, and line 2183 claims $[-e, 3e + O(dM)] \subseteq \left(-\left(\frac{1}{12} - \epsilon\right) q, \left(\frac{3}{12} - \epsilon\right) q\right)$ whenever $e \leq \left(\frac{1}{12} - \epsilon\right) q$. Both fail: at $e = \left(\frac{1}{12} - \epsilon\right) q$, $-e$ lies on the boundary outside the open interval, and even for $e = 0$, $F_\nu$ can contain an extraneous factor $(X - \alpha)^q$ contributing $\mu_{F_\nu} = q \equiv 0 \notin \left(0, \frac{q}{6}\right)$ when $\epsilon = \frac{1}{12}$, while for positive $e$ the negative $-\left(4(m-1)dM + \frac{7}{8}M\right)$ shift from $\mu_{A_\nu} \bmod q$ pushes $\mu_{F_\nu} - \nu \mu_g \frac{q-1}{m}$ below $-\left(\frac{1}{12} - \epsilon\right) q$.
- **Counterexample (`Papers/arxiv_2601_07137/Errata.lean`)**:
  - `algAm_step4_interval_counterexample` constructs $F = \mathrm{GF}(7^8)$ ($q = 7^8$, $m = 3$, $d = 1$, $e = 0$, $\epsilon = \frac{1}{12}$, $g = X$), checks all standing hypotheses of Appendix B (including the tight $d \leq \frac{\epsilon}{16 m^2} \sqrt{q}$ bound), refutes the inclusion claim at line 2183, and exhibits valid Step 2 solutions $F_1 = (X - 1)^q X^{(q-1)/3 + M}$ and $F_2 = X^{2(q-1)/3 + 2M}$ for which the irreducible factor $H = X - 1$ satisfies no $\mu \in \{0, 1, 2\}$ in Step 4's unshifted open window.
- **Adjusted formulation (`Papers/arxiv_2601_07137/PowerResidueRecovery.lean`)**:
  - Shifting the Step 4 modular window `InAlgAmInterval` to $\left(-\left(\frac{1}{12} - \frac{\epsilon}{2}\right) q, \left(\frac{3}{12} - \frac{\epsilon}{2}\right) q\right) \bmod q$ (width $\left(\frac{1}{3} - \epsilon\right) q$) preserves uniqueness across $\mu \in \{0, \ldots, m - 1\}$ while keeping both the negative $-\left(4(m-1)dM + \frac{7}{8}M\right)$ shift and the positive $+ O(mdM)$ remainder shift strictly inside the interval; correctness for all $d \geq 0$ is proved in `algAm_eq`.

## Source & Attribution

- **Title**: *Recovering polynomials over finite fields from noisy character values*
- **Author(s)**: Swastik Kopparty
- **Copyright**: Copyright © 2026 Swastik Kopparty (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.07137 (`arXiv:2601.07137v1`); arXiv cs.CC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Parameter & algorithm scope**:
  - **Algorithms & complexity**: `algA`, `algB`, `algC`, `algAm`, `algBp`, and `algCp` model the algebraic linear-system selection and polynomial-factor/monomial extraction steps constructively/noncomputably in Lean without Turing-machine or $\mathrm{poly}(q)$ runtime complexity bounds.
  - **Section 1 degree bounds & parity**: Theorems 1 and 2 in Section 1 state $\deg(g) \leq \epsilon \sqrt{q}$ up to constant rescaling of $\epsilon$, while Sections 3–4 (`thm:A`, `thm:B`, `thm:C`) establish recovery for $d \leq (\epsilon / 16) \sqrt{q}$ (with odd $d$ in Theorem B/C); the formalized theorems state the exact $d \leq (\epsilon / 16) \sqrt{q}$ bounds (`algA_squarefreeCore_recovery_half_eps` also records direct $e \leq (1/8 - \epsilon) q$ radius recovery at $d \leq (\epsilon / 32) \sqrt{q}$ via `ε / 2`, and `algC_oddCore_recovery` handles any $d \in \mathbb{N}$ by passing `if d % 2 = 0 then d - 1 else d` to `algC`).
  - **Section 5.3 & 5.4 omitted hypotheses**: Error-locator existence (`exists_pseudopoly_vanishing_hasseDeriv`, `Section 5.3`) requires $k \leq q$, and  /  (`Section 5.4`) require `P ≠ 0` and `Q ≠ 0` (see `## Formalization Notes` and `Errata.lean`).
  - **Section 5.6 alternate analysis**: `algA_alternate_relation` and `algA_eq_alternate` hold for $e \leq (1/32 - \epsilon) q$ (handling a smaller constant error fraction, as noted in Section 5.6) assuming $g$ has no roots in $\mathbb{F}_q$ (the proof does not even require $r(\alpha) \in \{1, -1\}$ at error points).
  - **Appendix B (`algAm`)**: `algAm_eq` holds for all $d \in \mathbb{N}$ with $d \leq \frac{\epsilon}{16 m^2} \sqrt{q}$ and $e \leq (1/12 - \epsilon) q$, shifting `InAlgAmInterval` to $\left(-\left(\frac{1}{12} - \frac{\epsilon}{2}\right) q, \left(\frac{3}{12} - \frac{\epsilon}{2}\right) q\right) \bmod q$ so that the remainder bounds $-e - O(mdM)$ and $3e + O(mdM)$ remain strictly inside the modular uniqueness window (see `## Formalization Notes` and `Errata.lean`).
  - **Appendix C (`algBp`, `algCp`)**: `algBp_eq_monomial` and `algCp_eq` use $d \leq \frac{\epsilon}{16 p} \sqrt{q}$ and $e \leq \left(\frac{1}{4p} - \epsilon\right) q$.

## Module Map

| Module | Contents & Source Correspondence |
|:--- |:--- |
| `Papers/arxiv_2601_07137.lean` | Root export importing all twelve modules of `Papers.arxiv_2601_07137`. |
| `Papers/arxiv_2601_07137/Preliminaries.lean` | Hamming distance, Hasse derivatives,  (`Section 2.1`), `exists_hasseDeriv_pow_eq_mul_sub` (`Section 3`), linear-algebra kernel existence, multiplicity vanishing. |
| `Papers/arxiv_2601_07137/Characters.lean` | `quadCharVal` & squarefree core (`Section 2.2`), `fieldTracePoly`, `fieldTraceVal` & odd-degree core (`Section 2.3`), trace Hasse derivative bounds (`Section 4`, `Appendix C`), `powCharVal` (`Appendix B`), `dualBCHCode` (`Section 1`). |
| `Papers/arxiv_2601_07137/Pseudopolynomials.lean` | `pseudoDeriv`, `pdeg`,  (`Section 5.1`, `Appendix A`), monomial equivalence,  (`Section 3`, `Section 5.2`), error-locator existence (`Section 5.3`). |
| `Papers/arxiv_2601_07137/PseudoSchwartzZippel.lean` | Prime-field Hasse-Wronskian independence, , and multiplicity-code distance (`Section 5.3`, `Section 5.7`). |
| `Papers/arxiv_2601_07137/BaseLambdaLinear.lean` | Shared finite-dimensional base-$\Lambda$ linear maps (`extCoeffPolyLM`, `extSubCoeffPolyLM`) and monic irreducible `normalizedFactors` helpers. |
| `Papers/arxiv_2601_07137/TwistedRelations.lean` | `IsTwistedPseudopoly`, `IsGuidedPseudopoly`, , , and repaired ,  (`Section 5.4`). |
| `Papers/arxiv_2601_07137/TwistedWeil.lean` | Stepanov Weil bounds for quadratic residue, $m$-th power residue, and char-$p$ trace characters (`Section 5.5`). |
| `Papers/arxiv_2601_07137/QuadCharRecovery.lean` | `algA`, `algA_eq` (, Theorem 1), `algA_squarefreeCore_recovery`, and Section 5.6 alternate analysis (`algA_eq_alternate`). |
| `Papers/arxiv_2601_07137/TraceCharTwoRecovery.lean` | `algB`, `algC`, `algB_eq_monomial`, `algC_eq` (, Theorem 2), `eq_of_algB_relation`, `algC_oddCore_recovery`, `dualBCHCode_unique_decode`. |
| `Papers/arxiv_2601_07137/PowerResidueRecovery.lean` | `algAm` and `algAm_eq` for $m$-th power residue recovery (`Appendix B`). |
| `Papers/arxiv_2601_07137/SmallCharTraceRecovery.lean` | `algBp`, `algCp`, `algBp_eq_monomial`, and `algCp_eq` for char-$p$ trace recovery (`Appendix C`). |
| `Papers/arxiv_2601_07137/Errata.lean` | Compiling counterexamples on `ZMod 5` (`Section 5.4`), `ZMod 2` (`Section 5.3`), and `GF(7^8)` (`Appendix B`). |
