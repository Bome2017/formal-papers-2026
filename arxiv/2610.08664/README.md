# Algorithms for Sampling Self-Orthogonal and Totally Self-Orthogonal Codes in Odd Characteristic

Lean 4 formalization of Martin R. Albrecht, Benjamin Benčina, and Russell W. F. Lai,
*Algorithms for Sampling Self-Orthogonal and Totally Self-Orthogonal Codes in Odd Characteristic*
(`arXiv:2610.08664v1`).

## Formalization Notes

Two mathematical adjustments made during the Lean 4 formalization of Martin R. Albrecht,
Benjamin Benčina, and Russell W. F. Lai,
*Algorithms for Sampling Self-Orthogonal and Totally Self-Orthogonal Codes in Odd Characteristic*,
`arXiv:2610.08664v1` (`self-orthogonal.tex`), are documented below.

### 1. Anomalous Case `(n, k) = (2, 1)` with `q ≡ 1 (mod 4)` in `lem:prob-hull` and `cor:prob-hull`

- **Location**: `self-orthogonal.tex` (`arXiv:2610.08664v1`),
  Lemma 7 (`lem:prob-hull`, lines 243–297, specifically lines 288–291) and Corollary 9
  (`cor:prob-hull`, lines 307–309).
===
<<<SEARCH
    (`lem:algo:samplelcd`, `thm:algo:samplecode`, `cor:algo:samplehollow`, `thm:algo:sampletotal`)
    only require `p_{n,k,q}^0 ≥ 1/2`, every downstream sampling theorem in the paper holds without
    parameter restriction.

## Source & Attribution
===
    (`lem:algo:samplelcd`, `thm:algo:samplecode`, `cor:algo:samplehollow`, `thm:algo:sampletotal`)
    only require `p_{n,k,q}^0 ≥ 1/2`, every downstream sampling theorem in the paper holds without
    parameter restriction.

### 2. Branch Abort-Asymmetry Term in `cor:algo:samplehollow`

- **Location**: `self-orthogonal.tex` (`arXiv:2610.08664v1`), Corollary 30 (`cor:algo:samplehollow`,
  lines 688–692).
- **Statement in source**: For `h < k`, `SampleHollow` samples `χ ∈ {±1}` uniformly and calls
  `SampleCode(n, k, h, q, χ)`. Conditioned on not aborting, its output distribution `dist` is
  bounded in total variation distance from `dist_{n,k,q}^h` by `Δ(dist, dist_{n,k,q}^h) ≤ q^{-(k-h)/2}`.
- **Formalization**:
  - When conditioning each `SampleCode` branch individually before mixing
    (`sampleHollowBalancedMixture`, i.e., `(1/2) * condSomePMF (sampleCode ... 1) +
    (1/2) * condSomePMF (sampleCode ... (-1))`),
    `Papers.arxiv_2610_08664.tv_condSomePMF_sampleHollow_mixture_le`
    (`Papers/arxiv_2610_08664/SampleHollow.lean`) proves the exact source identity
    `Δ = ||𝒳^{+1,h}| - |𝒳^{-1,h}|| / (2 |𝒳^h|) ≤ q^{-(k-h)/2}`.
  - When conditioning `sampleHollow` jointly on not aborting (`condSomePMF (sampleHollow K n k h)`),
    the two branches `χ = 1` and `χ = -1` have slightly different abort probabilities
    `p₁ = (sampleCode K n k h 1 none).toReal` and `p₂ = (sampleCode K n k h (-1) none).toReal`,
    shifting the conditioned branch weight from `1/2` to `(1 - p₁) / ((1 - p₁) + (1 - p₂))`.
    `Papers.arxiv_2610_08664.tv_condSomePMF_sampleHollow_eq` and
    `Papers.arxiv_2610_08664.tv_condSomePMF_sampleHollow_le` establish the exact TV distance and
    the corrected bound `Δ ≤ q^{-(k-h)/2} + |p₂ - p₁| / (2 ((1 - p₁) + (1 - p₂)))`, where the
    extra abort-asymmetry term is negligible in `k`.

## Source & Attribution
- **Statement in source**: For all integers `0 ≤ k ≤ n` and every odd prime power `q`, the
  probability `p_{n,k,q}^0 = |𝒳_{n,k,q}^0| / |𝒳_{n,k,q}|` that a uniformly random `[n, k]`-linear
  code over `𝔽_q` is LCD satisfies `p_{n,k,q}^0 ≥ γ_q := 1 - 1 / (q - 1)` (and in particular
  `≥ 1/2`).
- **Source of discrepancy**: In the case `k` odd and `n` even (`N = n/2`, `K = (k-1)/2`), the
  displayed product formula on line 289 omits the factor `(1 - q^{-k}) = (1 - q^{-(2K+1)})` arising
  from the denominator of the Gaussian binomial coefficient `[n; k]_q` (which has `k = 2K + 1`
  factors, whereas `[N - 1; K]_{q^2}` cancels only the `K` even factors). The exact product formula
  is
  $$p_{n,k,q}^0 = \frac{1 - \chi_q(-1)^N q^{-N}}{1 - q^{-n}} \cdot (1 - q^{-k}) \prod_{i=1}^{K} \frac{1 - q^{-(2i-1)}}{1 - q^{-(n - k + 2i)}}$$
  (formalized in `Papers.arxiv_2610_08664.lcdProb_eq_prod_odd_even`). At `(n, k) = (2, 1)` (`N = 1`,
  `K = 0`) with `χ_q(-1) = 1` (equivalently `-1` is a square in `𝔽_q`, i.e., `q ≡ 1 (mod 4)`), line
  291 evaluates `p_{2,1,q}^0` as `(1 - q^{-1})/(1 - q^{-2}) = q/(q+1)`, omitting the extra factor
  `1 - q^{-1} = (q - 1)/q`. The true value is
  $$p_{2,1,q}^0 = \frac{q - 1}{q + 1} < 1 - \frac{1}{q - 1} = \gamma_q \qquad (\text{for all odd } q \equiv 1 \pmod{4}).$$
- **Formal counterexample**: `Papers.arxiv_2610_08664.erratum_lem_prob_hull_zmod_five`
  (`Papers/arxiv-2610.08664/LCDFactorSampling.lean`) proves over `𝔽₅ = ZMod 5` at `(n, k) = (2, 1)`
  that `p_{2,1,5}^0 = 2/3 < 3/4 = γ_5` (both for subspaces and for full-rank `1 × 2` generator
  matrices: 4 of the 6 one-dimensional subspaces of `𝔽₅²` are LCD, while `⟨(1, 2)⟩` and `⟨(1, 3)⟩`
  are self-orthogonal). More generally, `Papers.arxiv_2610_08664.lcdProb_two_one_of_isSquare_neg_one`
  proves `p_{2,1,q}^0 = (q - 1)/(q + 1) < γ_q` for every finite field of odd characteristic in which
  `-1` is a square.
- **Adjusted formulation and downstream impact**:
  - `Papers.arxiv_2610_08664.lcdFactor_le_lcdProb_iff` proves that for all `0 ≤ k ≤ n` and every
    finite field `K` of odd characteristic, `γ_q ≤ p_{n,k,q}^0` holds if and only if
    `¬ (n = 2 ∧ k = 1 ∧ IsSquare (-1 : K))` (note that for `N ≥ 2` the omitted factor `(1 - q^{-k})`
    is absorbed into the odd-power product `∏_{i=0}^{K} (1 - q^{-(2i+1)}) ≥ 1 - q/(q^2 - 1)`, so the
    argument on lines 291–296 still holds cleanly for all `N ≥ 2`).
  - `Papers.arxiv_2610_08664.one_half_le_lcdProb` proves that the weaker lower bound
    `1/2 ≤ p_{n,k,q}^0` holds unconditionally for all `0 ≤ k ≤ n` and all odd prime powers `q`
    (since `(q - 1)/(q + 1) ≥ 2/3 ≥ 1/2` for `q ≥ 5`). Because all downstream sampling failure bounds
    (`lem:algo:samplelcd`, `thm:algo:samplecode`, `cor:algo:samplehollow`, `thm:algo:sampletotal`)
    only require `p_{n,k,q}^0 ≥ 1/2`, every downstream sampling theorem in the paper holds without
    parameter restriction.

## Source & Attribution

- **Title**: *Algorithms for Sampling Self-Orthogonal and Totally Self-Orthogonal Codes in Odd Characteristic*
- **Author(s)**: Martin R. Albrecht, Benjamin Benčina, Russell W. F. Lai
- **Copyright**: Copyright © 2026 Martin R. Albrecht, Benjamin Benčina, Russell W. F. Lai (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.08664 (`arXiv:2610.08664v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Coverage

This formalization covers all mathematical definitions, constructions, algorithms (probabilistic
mass functions and deterministic linear-algebraic subroutines), propositions, lemmas, theorems,
corollaries, and remarks in `self-orthogonal.tex` (`arXiv:2610.08664v1`), together with reusable
finite-field and coding-theory prerequisites in `PaperLib/`:

- **Section 2 (Preliminaries)**: smooth affine conic point counts (`prop:conic`), Euclidean
  `Dual`/`Hull`/`Dehull` (Fig. 1), LCD and hollow code mass formulas (`prop:count:lcd`,
  `prop:count:hollow`, proved from first principles via quadratic-form point counts and Witt
  theory), Galois sesquilinear forms (`def:galois:inner`, `prop:galois:properties`), and Moore
  matrices/determinants (`def:moore`).
- **Section 3 (Sampling Codes from a Type, Uniformly)**:
  - LCD factor and adjusted formulation of the `(n, k) = (2, 1)` anomaly for `q ≡ 1 (mod 4)`
    (`lem:prob-hull`, `def:lcd-factor`, `cor:prob-hull`; see `## Formalization Notes`).
  - Variety of self-orthogonal vectors (`prop:so-variety`, `def:code:variety`,
    `lem:code:variety:nsols` proved via Warning's Second Theorem).
  - Regular and hyperbolic planes (`def:hollow:plane`, `lem:hollow:plane`, `prop:plane:hyper`),
    `FindPlane` (`def:algo:findplane`, Fig. 3, `lem:algo:findplane`), and `FindPlaneH`
    (`def:algo:findplane:hyper`, Fig. 4, `lem:algo:findplane:hyper`).
  - `SampleLCD` (`def:algo:samplelcd`, Fig. 2, `lem:algo:samplelcd`, `rem:algo:samplelcd`).
  - `SampleSelfOrthogonal` (`def:algo:sso`, Fig. 5, `lem:algo:sso`) and one-step hull-extension
    uniformity (`lem:hollow:unif`).
  - `SampleCode` (`def:algo:samplecode`, Fig. 6, `thm:algo:samplecode`), `SampleHollow`
    (`def:algo:samplehollow`, Fig. 7, `cor:algo:samplehollow`), and self-orthogonal/self-dual
    specializations.
- **Section 4 (On Total Orthogonality over Finite Extension Fields)**: coefficient projections and
  lifts (`def:coefproj`), Galois/total orthogonality of vectors and codes
  (`def:torthogonality:vectors`, `prop:torthogonality:bases`, `def:galois:hull`, Fig. 8,
  `def:totalort`, `def:totalhull`), coefficient and Moore codes (`def:coefcode`, `def:moorecode`,
  dimension TFAE), and the full characterization of total orthogonality (`prop:orthogonal`,
  `lem:orthogonal`, `thm:orthogonal`, Moore-code equivalence).
- **Section 5 (How To Sample a Total Hull & Galois Square Classes)**:
  - `SampleTotal` (`def:algo:sampletotal`, Fig. 9, `thm:algo:sampletotal`, support remark).
  - Limits of PCE over extension fields (`cor:attack`, `cor:rate`, `lem:tight`, Fig. 10 slack
    curves, non-tightness remark).
  - Galois square classes (`prop:galois:sqclass`, `prop:galois:sqclassmat`, `prop:galois:dehull`,
    Fig. 11, `def:galois:sqclass`, `prop:galois:sqclass:comput`, `cor:invariant:galois`,
    `prop:galois:sqclass:sym`, `prop:hermitian:sqclass`, and an explicit `𝔽₂₇ / 𝔽₃`
    distinguisher witness).

As in the paper, asymptotic runtime statements (`O(n^ω)`, `poly(n, k, q)`) and the supplementary
SageMath scripts in Section 6 (`hollow.py`, `galois.py`, `lincodes.py`, `util.py`) are not
formalized as Turing-machine complexity bounds; all algebraic, combinatorial, distributional,
support, abort, failure-probability, and total-variation claims of the algorithms are formalized
exact-probability statements using `PMF`.

## Module Map

### Paper Modules (`namespace Papers.arxiv_2610_08664`)

| Module | Paper Coverage |
| --- | --- |
| `Papers/arxiv-2610.08664.lean` | Umbrella re-exporting all paper modules |
| `Papers/arxiv-2610.08664/TotalOrthogonality.lean` | §2.3–2.4, §4.1–4.3: Galois forms, Moore matrices, coefficient/Moore codes, `thm:orthogonal` |
| `Papers/arxiv-2610.08664/GaloisSquareClasses.lean` | §5.3: Galois LCD codes, `DehullGalois` (Fig. 11), Galois square classes, Hermitian constancy, `𝔽₉`/`𝔽₂₇` witnesses |
| `Papers/arxiv-2610.08664/RegularPlanes.lean` | §2.1 `prop:conic`, §2.2 Fig. 1 (`Dual`/`Hull`/`Dehull`), §3.1.2 `soVariety`/`lem:code:variety:nsols`, §3.2, §3.3.2 `FindPlane`/`FindPlaneH` |
| `Papers/arxiv-2610.08664/LCDFactorSampling.lean` | §2.2 code sets, uniform `PMF`s, mass restatements (`prop:count:lcd`, `prop:count:hollow`), §3.1.1 `lem:prob-hull`/`cor:prob-hull` + `ZMod 5` counterexample & adjusted formulation |
| `Papers/arxiv-2610.08664/SampleLCD.lean` | §3.3.1 `SampleLCD`, `lem:algo:samplelcd`, `rem:algo:samplelcd`, direct algebraic LCD square-class equidistribution |
| `Papers/arxiv-2610.08664/SelfOrthogonalSampling.lean` | §3.3.3 `SampleSelfOrthogonal` (`lem:algo:sso`), §3.3.4 one-step uniformity (`lem:hollow:unif`) |
| `Papers/arxiv-2610.08664/HollowCodeSampling.lean` | §3.3.4 hollow square-class equidistribution, `SampleCode` definition, support, abort characterization, and Weierstrass failure bound |
| `Papers/arxiv-2610.08664/SampleHollow.lean` | §3.3.4 `SampleCode` conditioned uniformity (`thm:algo:samplecode`), `SampleHollow` (`cor:algo:samplehollow`), self-orthogonal & self-dual samplers, `ZMod 3`/`ZMod 5` witnesses |
| `Papers/arxiv-2610.08664/TotalHullSampling.lean` | §5.1 `SampleTotal` (`def:algo:sampletotal`, Fig. 9, `thm:algo:sampletotal`), `𝔽₉`/`𝔽₂₇` witnesses |
| `Papers/arxiv-2610.08664/PCELimits.lean` | §5.2 `cor:attack`, `cor:rate`, `lem:tight`, Fig. 10 slack curves, Galois square-class distinguisher remarks |

### Reusable `PaperLib/` Prerequisites

| Module | Contents |
| --- | --- |
| `PaperLib/FieldTheory/Finite/WarningTheorem.lean` | Warning's Second Theorem over finite fields |
| `PaperLib/FieldTheory/QuadraticForm/FinitePointCount.lean` | Smooth affine conic point count and nondegenerate quadratic-form fiber/isotropic counts in odd characteristic |
| `PaperLib/InformationTheory/Coding/EuclideanHull.lean` | LCD complements, Euclidean square class, duality formula, self-dual existence criterion, isotropic vector counts |
| `PaperLib/InformationTheory/Coding/LCDCodeMass.lean` | Typed and untyped LCD code mass formulas in odd characteristic |
| `PaperLib/InformationTheory/Coding/HollowCodeMass.lean` | Typed and untyped `h`-hollow code mass formulas in odd characteristic |
