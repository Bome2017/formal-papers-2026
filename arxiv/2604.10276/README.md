# Geronimus Transformation and Sobolev-Type Orthogonal Polynomials

Lean 4 formalization of the paper *Geronimus transformation and Sobolev-type orthogonal polynomials*
(`arXiv:2604.10276`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All references below are to the compiled text of `Neha_DG_STP.tex`
(`arXiv:2604.10276`, submitted 2026-04-11).

1. **Section 3, Theorem 3.1 (lines 339–398): extra lower-order terms in `{P_k^{gg}}` and sign of `C_{n-1}, C_{n-2}`**
   - *Discrepancy*:
     (a) The theorem states a five-term expansion
     `(x - a)^2 Q_n^{M,N}(x) = P_{n+2}^{gg}(x) + ∑_{k=n-2}^{n+1} α_{n+1,k} P_k^{gg}(x)`, asserting
     on line 375 that `⟨(x - a)^2 Q_n^{M,N}, P_k^{gg}⟩_{gg} = ⟨Q_n^{M,N}, (x - a)^2 P_k^{gg}⟩_S = 0`
     for `k ≤ n - 3`. However, `⟨(x - a)^2 Q_n^{M,N}, P_k^{gg}⟩_{gg}` equals
     `⟨Q_n^{M,N}, P_k^{gg}⟩_0` (using the measure shift `(x - a)^2 dμ_{gg} = dμ`), not
     `⟨Q_n^{M,N}, (x - a)^2 P_k^{gg}⟩_{gg}`; because `⟨Q_n^{M,N}, P_k^{gg}⟩_S = 0` for `k < n`,
     the true `L^2(μ)` projection coefficient for `k ≤ n - 3` is
     `-(M Q_n^{M,N}(a) P_k^{gg}(a) + N (Q_n^{M,N})'(a) (P_k^{gg})'(a)) / ‖P_k^{gg}‖_{gg}^2`,
     which is generically nonzero for `n ≥ 3` (whereas a genuine five-term truncation holds in the
     original basis `{P_k}` or in the Sobolev basis `{Q_k^{M,N}}`).
     (b) In the formulas for `α_{n+1, n-1}` and `α_{n+1, n-2}` (lines 352–357), the terms
     `P_{n-1}(a) + B_{n-1} P_{n-2}(a) - C_{n-1} P_{n-3}(a)` and
     `P_{n-2}(a) + B_{n-2} P_{n-3}(a) - C_{n-2} P_{n-4}(a)` (and their derivative counterparts)
     carry `- C_{n-1}` and `- C_{n-2}` instead of `+ C_{n-1}` and `+ C_{n-2}` from
     `P_k^{gg} = P_k + B_k P_{k-1} + C_k P_{k-2}`.
   - *Counterexample witness*: On `μ_{gg} = jacobiMeasure 0 0` (Legendre weight on `[-1, 1]`),
     `dμ(x) = (x + 2)^2 dμ_{gg}(x)` (`a = -2 ∉ [-1, 1]`, `M = N = 1`), at degree `n = 3`:
     `erratum_thm31_lower_term_nonzero`, `erratum_thm31_sign_mismatch`, and the self-contained
     witness `erratum_thm31_concrete_witness` in `Papers/arxiv-2604.10276/SobolevConnection.lean`
     verify that `⟨(X + 2)^2 Q_3^{1,1}, P_0^{gg}⟩_{gg} ≠ 0` and that the true numerator at
     `k = 2` differs from the `- C_2` expression.
   - *Amended statement*: `quad_mul_sobolev_expansion`, `quad_mul_sobolev_expansion_explicit`,
     `quad_mul_sobolev_five_term_std`, and `quad_mul_sobolev_five_term_sobolev` in
     `Papers/arxiv-2604.10276/SobolevConnection.lean`.

2. **Section 4, Proposition 4.1 (lines 554–609): positivity assumption on `M` and `N`**
   - *Discrepancy*: Proposition 4.1 states that for every `j ∈ ℕ`,
     `lim_{n → ∞} (Q_n^{M,N})^{(j)}(-1) / (P̃_n^{(α,β)})^{(j)}(-1) = j(j - 1) / ((β + j + 1)(β + j + 2))`
     without stating `M > 0` and `N > 0` (the proof on lines 588–606 assumes the `MN` determinant
     and `MN` numerator terms dominate). When `N = 0` or `M = 0`, those `MN` terms vanish identically
     and the limit shifts to `j / (β + j + 1)` (`M > 0, N = 0`), `(j - 1) / (β + j + 2)`
     (`M = 0, N > 0`), or `1` (`M = N = 0`).
   - *Counterexample witness*: `erratum_prop41_boundary_counterexample` (derived from
     `tendsto_scaledSobolevJacobiPoly_deriv_ratio_zero_right`,
     `tendsto_scaledSobolevJacobiPoly_deriv_ratio_zero_left`, and
     `tendsto_scaledSobolevJacobiPoly_deriv_ratio_zero_zero` in
     `Papers/arxiv-2604.10276/SobolevAsymptotics.lean`) proves at `α = 0, β = 1, j = 2` that the
     limit is `1 / 2` when `M = 1, N = 0`, `1 / 5` when `M = 0, N = 1`, and `1` when
     `M = N = 0`, and provides an explicit counterexample to convergence to `1 / 10` in each case.
   - *Amended statement*: `tendsto_scaledSobolevJacobiPoly_deriv_ratio`,
     `tendsto_iteratedDeriv_scaledSobolevJacobiPoly_ratio`, and
     `tendsto_monicSobolevJacobiPoly_deriv_ratio` (with explicit `0 < M` and `0 < N`), together
     with the three boundary-regime limits above in
     `Papers/arxiv-2604.10276/SobolevAsymptotics.lean`.

## Source & Attribution

- **Title**: *Geronimus transformation and Sobolev-type orthogonal polynomials*
- **Author(s)**: N. Neha
- **Copyright**: Copyright © 2026 N. Neha (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.10276v1 (`arXiv:2604.10276v1`); arXiv math.CA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions and theorems are proved completely (`sorry`-free) under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`). The formalization covers every definition, theorem,
proposition, lemma, Jacobi specialization, and Figure 1–2 benchmark asymptotic in Sections 1–4 of
`Neha_DG_STP.tex` (`arXiv:2604.10276`, submitted 2026-04-11), with
the two verified discrepancies in Theorem 3.1 and Proposition 4.1 repaired and accompanied by
compiling counterexample witnesses in `## Formalization Notes`.

## File Inventory & Source Correspondence

| Module | Source Section (`Neha_DG_STP.tex`) | Formalized Content |
|:--- |:--- |:--- |
| `Papers/arxiv-2604.10276.lean` | Sections 1–4 | Public umbrella re-exporting all six formalization modules |
| `Papers/arxiv-2604.10276/DoubleGeronimus.lean` | Sections 1–3 (lines 110–224, 247–287, 440–478) | Measure inner product, quadratic modification `(x - a)^2 dμ_{gg} = dμ`, Derevyagin–Marcellán double Geronimus inner product, `B_n` and `C_n`, Theorem 2.1 (three-term recurrence & Eq. (2.3) norm identity), Proposition 2.1 (five-term recurrence), Proposition 3.1 (quadratic connection formula) |
| `Papers/arxiv-2604.10276/DoubleGeronimusJacobi.lean` | Sections 2–3 (lines 226–244, 483–490) | Monic Jacobi polynomials `P_n^{(α, β)}`, orthogonality on `jacobiMeasure α β`, weight-shift measure identity, explicit `B_n`, `C_n`, and the three Jacobi specializations at `a = -1` (plus exact `n = 0, 1` boundary formulas) |
| `Papers/arxiv-2604.10276/SobolevPolynomials.lean` | Sections 1, 3 (lines 135–147, 289–335) | Sobolev inner product `sobolevInner`, uniqueness and constructive existence of `Q_n^{M,N}`, Christoffel–Darboux kernel derivatives `K_{n-1}^{(k,s)}`, reproducing identities, scale equivariance, Eqs. (3.1)–(3.3), `3 × 3` determinantal representation |
| `Papers/arxiv-2604.10276/SobolevConnection.lean` | Section 3 (Theorem 3.1, lines 339–438) | Repaired connection expansion of `(x - a)^2 Q_n^{M,N}` in `{P_k^{gg}}`, genuine five-term expansions in `{P_k}` and `{Q_k^{M,N}}`, Gram–Schmidt sequence `gramSchmidtMonicPoly`, Theorem 3.1 counterexample witnesses |
| `Papers/arxiv-2604.10276/JacobiAsymptotics.lean` | Section 4 (Lemmas 4.1–4.3, lines 492–552) | Lemma 4.1 (Gamma ratio scaling), Lemma 4.2 (scaled Jacobi endpoint derivatives and `L^2` norm asymptotics), Lemma 4.3 (Christoffel–Darboux kernel derivative asymptotics via Stolz–Cesàro), dominant `2 × 2` determinant asymptotic |
| `Papers/arxiv-2604.10276/SobolevAsymptotics.lean` | Section 4 (Propositions 4.1–4.2, Figures 1–2, lines 554–670) | Proposition 4.1 (`0 < M, 0 < N` derivative ratio limit + `M = 0`/`N = 0` boundary sharpness), Proposition 4.2 (Sobolev norm ratio `→ 1` for all `0 ≤ M, 0 ≤ N`), Figures 1–2 specializations (`α = 0, β = 1, j = 2`) |
| `## Formalization Notes` | Section 3 Theorem 3.1, Section 4 Proposition 4.1 | Verified formalization notes, amended statements, and compiling counterexamples |
