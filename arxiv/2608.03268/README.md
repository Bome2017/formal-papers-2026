# Lean 4 Formalization of `arXiv:2608.03268`

This directory contains a Lean 4 formalization of Craig Costello and Gaurish Korpal,
*On pairs of primes with small order reciprocity* (`arXiv:2608.03268`).

## Formalization Notes

The notes below record formalization notes and statement discrepancies identified while formalizing
Craig Costello and Gaurish Korpal, *On pairs of primes with small order reciprocity*
(`arXiv:2608.03268`, compiled source `arxiv.tex`).

### 1. Index Ordering in `(p - 1, q - 1)`-Order Reciprocity (Section 1.2, line 105)

- **Source location**: `arxiv.tex`, Section 1.2 (*Open questions*),
  line 105 (and Footnote 2, citing Mathematics Stack Exchange post 3118669).
- **Note**: By Definition 1.1 (`def:main`), prime numbers $p$ and $q$ have
  $(k, k')$-order reciprocity when $\operatorname{ord}_q(p) = k$ and
  $\operatorname{ord}_p(q) = k'$. In Section 1.2, the text states that there are *"infinitely
  many prime pairs with $(p - 1, q - 1)$-order reciprocity"*. Under Definition 1.1, literal
  $(p - 1, q - 1)$-order reciprocity requires $\operatorname{ord}_q(p) = p - 1$ and
  $\operatorname{ord}_p(q) = q - 1$. Since $\operatorname{ord}_q(p) \mid q - 1$ and
  $\operatorname{ord}_p(q) \mid p - 1$ for distinct primes $p \neq q$, this implies
  $p - 1 \mid q - 1$ and $q - 1 \mid p - 1$, forcing $p = q$, for which $p \equiv 0 \pmod{p}$ is
  not invertible modulo $p$ (`orderOf (p : ZMod p) = 0`).
- **Lean nonexistence proof**: `Papers.arxiv_2608_03268.no_prime_pair_reciprocity_sub_one_self`
  in `Papers/arxiv_2608_03268/ReciprocityInfinitude.lean` proves
  `¬ ∃ p q : ℕ, HasOrderReciprocity p q (p - 1) (q - 1)`.
- **Amended formalization**: Swapping the two order components gives
  $(q - 1, p - 1)$-order reciprocity ($\operatorname{ord}_q(p) = q - 1$ and
  $\operatorname{ord}_p(q) = p - 1$, i.e., $p$ is a primitive root modulo $q$ and $q$ is a
  primitive root modulo $p$). Infinitude of such prime pairs $(p, q)$ is formalized in
  `Papers.arxiv_2608_03268.infinite_reciprocity_primitive_root_of_artin` (assuming Artin's
  primitive root conjecture `Int.ArtinPrimitiveRootConjecture`) and
  `Papers.arxiv_2608_03268.infinite_reciprocity_primitive_root_of_heathBrown` (assuming
  Heath-Brown's three-prime progression property `Nat.HeathBrownThreePrimesProperty`).

### 2. Small-Parameter Boundary `x = 2` for the MNT Family (Section 1.1, Equation 1.1)

- **Source location**: `arxiv.tex`, Section 1.1 (*A necessary
  condition for 2-cycles*), Equation (1.1) (`eq:MNT`), lines 85–89.
- **Note**: Section 1 restricts attention to large primes ($p, q \ge 2^{160}$). For the MNT
  parameterisation $p(x) = x^2 - x + 1$ and $q(x) = x^2 + 1$, every integer $x \ge 3$ for which
  $p(x)$ and $q(x)$ are prime yields $(4, 6)$-order reciprocity
  (`Papers.arxiv_2608_03268.mnt_hasOrderReciprocity`), whereas at the small boundary $x = 2$
  the prime pair $(p, q) = (3, 5)$ has $(4, 2)$-order reciprocity
  (`Papers.arxiv_2608_03268.mnt_small_case_two`).

## Source & Attribution

- **Title**: *On pairs of primes with small order reciprocity*
- **Author(s)**: Craig Costello, Gaurish Korpal
- **Copyright**: Copyright © 2026 Craig Costello, Gaurish Korpal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.03268 (`arXiv:2608.03268`); DOI: https://doi.org/10.1090/conm/840/16821; C. Costello and G. Korpal, On pairs of primes with small order reciprocity, in LuCaNT: Databases, Algorithms, and Comput (Rank #134)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions and theorems are formalized under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms:

- **Section 1 & 1.1 (`Defs.lean`)**: Formalizes `(k, k')`-order reciprocity
  (`HasOrderReciprocity`), its symmetry, divisibility, and minimal-exponent characterizations,
  cryptographic parameter ranges (`1 ≤ k, k' ≤ 50`, `5 ≤ k, k' ≤ 50`, `2 ^ 160 ≤ p`),
  pairing-friendly `2`-cycles of elliptic curves over prime fields via Mathlib's
  `WeierstrassCurve`, the Miyaji–Nakabayashi–Takano (MNT) family `p(x) = x^2 - x + 1`,
  `q(x) = x^2 + 1` yielding `(4, 6)`-order reciprocity for all `x ≥ 3` (and `(4, 2)` at `x = 2`),
  and Example 1.2 (`(p, q) = (620461, 15493)` with `(12, 12)`-order reciprocity, Hasse intervals
  over `𝔽_q` and `𝔽_{q^2}`, genus-2 Weil cofactor bounds `{375, ..., 399}`, and nonsingularity
  of `E / 𝔽_{620461} : y^2 = x^3 + 30984 x + 426966`).
- **Section 1.2 (`ReciprocityInfinitude.lean`)**: Proves unconditionally that no prime pair has
  `(2, 2)`-order reciprocity or literal `(p - 1, q - 1)`-order reciprocity (see `## Formalization Notes`),
  proves that infinitely many prime pairs have `(q - 1, p - 1)`-order reciprocity assuming either
  Artin's primitive root conjecture (`Int.ArtinPrimitiveRootConjecture`) or Heath-Brown's
  three-prime progression property (`Nat.HeathBrownThreePrimesProperty`), formalizes Open
  Questions 1–4 as explicit `Prop` definitions, and proves structural finiteness implications.
- **Section 2 & 2.1 (`Algorithms.lean`)**: Implements executable definitions of Algorithm 1
  (`reciprocity`) and Algorithm 2 (`primepairs`) and proves complete soundness, completeness, and
  duplicate-freeness (`Nodup`) theorems for both algorithms.
- **Section 2.2 & Section 3 (`ComplexityAndData.lean`)**: Formalizes deterministic operation and
  asymptotic `O((log p)^6)`, `O(N · R)`, and `O(p^2)` upper bounds for Algorithms 1 and 2, the
  `1275`-pair parameter search domain `{(k, k') | 2 ≤ k ≤ k' ≤ 51}`, its disjoint `325`-block
  `2 × 2` parallel partition, and the row-sum identities for Tables 1 and 2.
- **Supporting Library Module (`PaperLib.NumberTheory.ArtinPrimitiveRoot.Basic`)**:
  Provides reusable characterizations of primitive roots modulo primes, Artin's primitive root
  conjecture, local congruence and quadratic-reciprocity obstructions in progressions, Chinese
  Remainder constructions of admissible progressions, and Heath-Brown's three-prime progression
  property (`Nat.HeathBrownThreePrimesProperty`).

## Module Map

| Source section | Lean module | Key declarations |
|:--- |:--- |:--- |
| Section 1, Eq. (1.1), Example 1.2 | `Papers/arxiv_2608_03268/Defs.lean` | `HasOrderReciprocity`, `IsEllipticCurve2Cycle`, `mnt_hasOrderReciprocity`, `example_620461_15493_reciprocity`, `example_genus2_weil_cofactors` |
| Section 1.2 (Open questions) | `Papers/arxiv_2608_03268/ReciprocityInfinitude.lean` | `no_prime_pair_reciprocity_two_two`, `no_prime_pair_reciprocity_sub_one_self`, `infinite_reciprocity_primitive_root_of_heathBrown`, `OpenQuestion1`–`OpenQuestion4` |
| Section 2 & 2.1 (Algorithms 1–2) | `Papers/arxiv_2608_03268/Algorithms.lean` | `reciprocity`, `primepairs`, `mem_reciprocity_iff`, `reciprocity_nodup`, `mem_primepairs_iff`, `primepairs_nodup` |
| Section 2.2 & Section 3 (Database) | `Papers/arxiv_2608_03268/ComplexityAndData.lean` | `reciprocityBitCostAKS_isBigO`, `primepairsOpBound_le_mul`, `card_orderRangeSet`, `biUnion_parallelBlock_eq_orderRangeSet`, `table2RowP1_sum_eq_card` |
| Umbrella export | `Papers/arxiv_2608_03268.lean` | Re-exports all four paper modules |
