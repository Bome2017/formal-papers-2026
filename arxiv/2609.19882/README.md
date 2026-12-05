# Generalized $t$-Fine and Quasi $t$-Fine Rings (`arXiv:2609.19882`)

## Source & Attribution

- **Title**: *Generalized $t$-Fine and Quasi $t$-Fine Rings*
- **Author(s)**: Mai Hoang Bien, Peter Vassilev Danchev, Mojtaba Ramezan-Nassab
- **Copyright**: Copyright © 2026 Mai Hoang Bien, Peter Vassilev Danchev, Mojtaba Ramezan-Nassab (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.19882 (`arXiv:2609.19882`); arXiv math.RA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, examples, remarks, propositions, lemmas, theorems, corollaries, and open problems in Mai Hoang Bien, Peter Vassilev Danchev, and Mojtaba Ramezan-Nassab, *Generalized $t$-Fine and Quasi $t$-Fine Rings* (`arXiv:2609.19882`), proved completely in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero extra axioms.

All declarations live inside `namespace Papers.arxiv_2609_19882` and are stated on canonical shared carriers (`Ring`, `CommRing`, `Algebra`, `Ring.jacobson`, `IsLocalRing`, `IsSimpleRing`, `IsVonNeumannRegular`, `Matrix`, `MonoidAlgebra`, `AddMonoid.End`, `TrivSqZeroExt`, `OreLocalization.OrePolynomial`, `PowerSeries`, `Localization.AtPrime`, and `Matrix.ColFinite`).

## Section-to-Module Map

- **`Papers/arxiv_2609_19882/Defs.lean`** — Sections 1 & 2.1:
  - Core subsets $\mathcal{T}(R)$, $\mathrm{Nil}(R)$, $\mathfrak{u}(R) = 1 + \mathrm{Nil}(R)$, element predicates (`IsFineElement`, `IsTFineElement`), and ring classes (`IsFineRing`, `IsTFineRing`, `IsGeneralizedFineRing`, `IsGeneralizedTFineRing`, `IsNRRing`, `IsLocallyFiniteField`).
  - Inclusion hierarchy, von Neumann regular reduction, and separating examples (`ZMod 2`, `ℚ`, `ZMod 4`, `PowerSeries (ZMod 2)`).
  - Subsection 2.1 structure results: unit-unipotent characterizations, positivity of characteristic, unipotents being torsion, locality of the center with torsion unit group, and characterization of NR generalized $t$-fine rings.
- **`Papers/arxiv_2609_19882/FactorExtensions.lean`** — Subsection 2.1:
  - Passage across surjective homomorphisms and nil-ideal extensions.
  - Equivalence between $R$, trivial square-zero extensions $T(R, M)$, and truncated skew polynomial / Ore extensions $R[x; \sigma]/\langle x^n \rangle$.
  - Jacobson-radical quotients $R / \mathrm{J}(R)$ and counterexample $F\llbracket x \rrbracket$ showing nilness of $\mathrm{J}(R)$ is essential.
  - Characterizations of generalized $t$-fine UU and WJU rings via $R / \mathrm{J}(R) \simeq \mathbb{F}_2$ and $R / \mathrm{J}(R) \simeq \mathbb{F}_2 \text{ or } \mathbb{F}_3$.
- **`Papers/arxiv_2609_19882/FineMatrix.lean`** — Subsection 2.2:
  - Entrywise characterization of $\mathrm{J}(\mathbb{M}_n(R)) = \mathbb{M}_n(\mathrm{J}(R))$, elementary transvection units $T_{ij}(\alpha)$, block-triangular decompositions, and matrix preservation for generalized $t$-fine algebras over fields $F$ with $|F| \ge 3$ (plus unconditional matrix preservation for fine and $t$-fine rings).
- **`Papers/arxiv_2609_19882/MatrixEndo.lean`** — Subsections 2.1, 2.2 & 2.3:
  - Characterization of polynomial-identity generalized $t$-fine rings modulo $\mathrm{J}(R)$ as matrix rings over locally finite fields.
  - Matrix rings over weakly $2$-primal and commutative rings, and separating matrix examples $\mathbb{M}_n(\mathbb{Q})$ vs. $\mathbb{M}_n(\mathbb{Z}/4\mathbb{Z})$.
  - Characterizations of $t$-fine and generalized $t$-fine endomorphism rings of abelian groups ($\mathrm{End}(G)$ generalized $t$-fine for finite abelian $G$ iff $G \simeq (\mathbb{Z}_{p^k})^n$ for a prime $p$ and $k, n \ge 1$).
- **`Papers/arxiv_2609_19882/GroupRings.lean`** — Subsection 2.4:
  - Connell's augmentation-ideal criteria, necessary and sufficient conditions for group rings $RG$ (`MonoidAlgebra R G`) to be generalized $t$-fine or generalized fine, Robinson's theorem for locally solvable torsion groups, and the NR group-ring equivalence.
- **`Papers/arxiv_2609_19882/DyadicColFinite.lean`** — Section 3 (dyadic column-finite subring):
  - Construction of the recursive dyadic block-upper-triangular subring $S \le \mathrm{Matrix.ColFinite}\;\mathbb{N}\;R$, finite-scale truncation homomorphisms, block-diagonal embeddings, unit/nilpotent lifting, vanishing Jacobson radical, non-locality, fine ring structure over arbitrary fields, and torsion-unit plus quasinilpotent decompositions over locally finite fields.
- **`Papers/arxiv_2609_19882/QuasiTFine.lean`** — Section 3:
  - Quasinilpotent set $\mathcal{Q}(R)$, quasi-fine and quasi-$t$-fine element predicates, generalized quasi $t$-fine and quasi $t$-fine ring classes, separating commutative local examples ($F\llbracket x \rrbracket$ for finite $F$ and $\mathbb{Z}_{(2)}$ in characteristic $0$), center locality, nil-ideal lifting in positive characteristic, group-ring criteria, and the concluding open existence problems.
- **`Papers/arxiv_2609_19882/QuasiMatrix.lean`** — Section 3 (matrix results & dyadic bridge):
  - Full connection of the dyadic column-finite subring over a locally finite field to `IsQuasiTFineRing`, `IsGeneralizedQuasiTFineRing`, and $\mathrm{J}(S) \subsetneqq \mathcal{Q}(S)$.
  - Maximal-ideal characterization of quasinilpotent matrices over commutative rings, quasinilpotency of block upper-triangular matrices, and matrix-ring preservation for generalized quasi $t$-fine commutative $F$-algebras ($|F| \ge 3$, $\mathrm{char}(F) > 0$).
- **`Papers/arxiv_2609_19882.lean`** — Umbrella module re-exporting all eight modules above.
