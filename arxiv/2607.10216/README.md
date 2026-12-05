# Formalizing Abstract Simplicial Complexes & Stellar Subdivisions in Lean

Formalization in Lean 4 of Garett Cunningham, Daniel Zach, and Stefan Friedl, *Formalizing Abstract Simplicial Complexes & Stellar Subdivisions in Lean* (`arXiv:2607.10216v1`), under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no custom axioms.

All declarations live inside `namespace Papers.arxiv_2607_10216` and are built directly on Mathlib's `PreAbstractSimplicialComplex`, `Geometry.SimplicialComplex`, `SimpleGraph`, and `Graph`, TauCeti's `SimplicialMap`, `simplex`, `simplexBoundary`, `link`, `closedStar`, `deletion`, `join`, and `stellarSubdivision`, and PaperLib's `PreAbstractSimplicialComplex.vertices` ([`Contiguity`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/AlgebraicTopology/SimplicialComplex/Contiguity.lean)) and `PreAbstractSimplicialComplex.oneSkeleton` ([`CliqueComplex`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/AlgebraicTopology/SimplicialComplex/CliqueComplex.lean)). Three minor statement discrepancies in `main.tex` (lines 531, 538, and 677) are formally refuted by counterexamples in [`ErrataCounterexamples.lean`](Papers/arxiv_2607_10216/ErrataCounterexamples.lean) and formalized in sharp repaired form in [`JoinsAndCones.lean`](Papers/arxiv_2607_10216/JoinsAndCones.lean) and [`StellarEquivalence.lean`](Papers/arxiv_2607_10216/StellarEquivalence.lean) (see [Formalization Notes](#formalization-notes)).

## Source & Attribution

- **Title**: *Formalizing Abstract Simplicial Complexes & Stellar Subdivisions in Lean*
- **Author(s)**: Garett Cunningham, Daniel Zach, Stefan Friedl
- **Copyright**: Copyright © 2026 Garett Cunningham, Daniel Zach, Stefan Friedl (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.10216 (`arXiv:2607.10216v1`); arXiv cs.LO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Module Overview

All modules are exported through [`../arxiv-2607.10216.lean`](Papers/arxiv_2607_10216/).

| Module | Scope & Key Declarations |
| :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2607_10216/Defs.lean) | Section 2 & 2.1 foundations: `vertices_eq` and `vertices_setOf` for PaperLib's `PreAbstractSimplicialComplex.vertices`, geometric/abstract conversions (`ofGeometric`, `ofAbstract`, round-trip identities), 1-skeleton multigraph `graphOfAbstract` linked to PaperLib's `PreAbstractSimplicialComplex.oneSkeleton` (`adj_graphOfAbstract_iff_oneSkeleton_adj`), integer-valued `faceDim` and `dim`, `IsSimplicialIso`, bundled `SimplicialIso`, the non-injective monus isomorphism (`monusSimplicialIso`, `not_injective_monusSimplicialIso`), and `SimplicialCoe` (`simplicialCoe_union`). |
| [`Subcomplexes.lean`](Papers/arxiv_2607_10216/Subcomplexes.lean) | Section 2.2 operations: `link_simplicialIso`, `link_simplicialUnion`, `link_simplicialInter`, `link_simplicialCoe_image`, `link_of_face_complement`, `faceBoundary_mem_iff_subset`, `faceBoundary_subface_subcomplex`, `faceBoundary_simplicialIso`, `faceBoundary_simplicialCoe_image`, `star_simplicialIso`, `starComplement_simplicialIso`, `starComplement_simplicialCoe_image`. |
| [`JoinsAndCones.lean`](Papers/arxiv_2607_10216/JoinsAndCones.lean) | Tagged disjoint unions (`faceDisjointUnion`), `simplicialJoin` (bridged to TauCeti's sum-type join via `simplicialJoin_eq_map_join` and `simplicialJoinIsoTauCetiJoin`), associativity (`simplicialJoin_assoc`), commutativity, `simplicialJoin_simplicialIso`, `⊥` identities, distributivity over `⊔` and `⊓`, monotonicity, `dim_of_join`, `cone` (`cone_simplicialIso`, `cone_dim`), `simplicialJoinProj`, `simplicialJoin_link`, and `simplicialJoin_starComplement_left`. |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2607_10216/ErrataCounterexamples.lean) | Concrete counterexamples over `ℕ` refuting the three printed discrepancies (`erratum_simplicialJoin_simplicialUnion_right`, `erratum_simplicialJoin_simplicialInter_right`, `erratum_stellarCoe_stellarSubdivision`). |
| [`StellarEquivalence.lean`](Papers/arxiv_2607_10216/StellarEquivalence.lean) | Sections 3 & 3.1: star-boundary join decomposition (`simplicialJoinProj_link_simplexBoundary_eq`, `stellarSubdivision_eq_sup_joinProj`), `stellarWeld_faces`, `StellarMove`, `StellarEquiv` (with TauCeti bridges `isStellarMove_to_stellarMove`, `stellarEquivalent_to_stellarEquiv`), `stellarSubdivision_injective_image`, `stellarMove_exists_iso`, `stellarEquiv_iso`, and repaired `stellarCoe_stellarSubdivision`. |
| [`StellarOperations.lean`](Papers/arxiv_2607_10216/StellarOperations.lean) | Section 3.2: `simplicialJoin_stellarSubdivision_left`, `simplicialJoin_stellarSubdivision_right`, `simplicialJoin_stellarEquiv`, `combinatorialSphere` (bridged to `standardSuccSimplexBoundary`), `manifoldBoundaryFaces`, `stellarSubdivision_link_of_starComplement`, `star_boundary_is_join`, `stellarSubdivision_link_of_barycenter`, `stellarSubdivision_anticomm_link`, and joint non-vacuity theorems. |

## Verification

Build and audit the full formalization with:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2607_10216'
lake exe axioms --module 'Papers.arxiv_2607_10216'
```

## Formalization Notes

This file documents statement discrepancies encountered while formalizing Garett Cunningham, Daniel Zach, and Stefan Friedl, *Formalizing Abstract Simplicial Complexes & Stellar Subdivisions in Lean* (`arXiv:2607.10216v1`, `main.tex`). Every item below has a machine-checked counterexample on concrete complexes over `ℕ` under standard Lean axioms in [`ErrataCounterexamples.lean`](Papers/arxiv_2607_10216/ErrataCounterexamples.lean) and a repaired formalization in [`JoinsAndCones.lean`](Papers/arxiv_2607_10216/JoinsAndCones.lean) or [`StellarEquivalence.lean`](Papers/arxiv_2607_10216/StellarEquivalence.lean).

### 1. Right distributivity of join over union (`main.tex:531`)

- **Source reference**: Proposition `simplicialJoin_simplicialUnion`, first bullet (`main.tex:531`, `arXiv:2607.10216v1`).
- **Printed statement**: $K \star (L \cup Z) = (K \star Z) \cup (L \star Z)$.
- **Discrepancy**: The right-hand side transposes factors from the second bullet $(K \cup L) \star Z = (K \star Z) \cup (L \star Z)$ and evaluates to $(K \star Z) \cup (L \star Z)$ rather than $(K \star L) \cup (K \star Z)$. Whenever $L$ has a vertex not in $Z$, the face $\{(v, 1)\}$ belongs to $K \star (L \cup Z)$ (from the empty face on the left and $\{v\}$ on the right) but does not belong to $(K \star Z) \cup (L \star Z)$.
- **Counterexample**: `Papers.arxiv_2607_10216.erratum_simplicialJoin_simplicialUnion_right` (`ErrataCounterexamples.lean`) with $K = \mathrm{simplex}\{0\}$, $L = \mathrm{simplex}\{1\}$, and $Z = \bot$ over $\mathbb{N}$ (witnessed by $\{(1, (1 : \mathbb{Z}))\}$).
- **Repaired formalization**: `Papers.arxiv_2607_10216.simplicialJoin_simplicialUnion_right` (`JoinsAndCones.lean`) proves `simplicialJoin 𝕜 K (L ⊔ Z) = simplicialJoin 𝕜 K L ⊔ simplicialJoin 𝕜 K Z`.

### 2. Right distributivity of join over intersection (`main.tex:538`)

- **Source reference**: Proposition `simplicialJoin_simplicialInter`, first bullet (`main.tex:538`, `arXiv:2607.10216v1`).
- **Printed statement**: $K \star (L \cap Z) = (K \star Z) \cap (L \star Z)$.
- **Discrepancy**: As in Item 1, the right-hand side repeats the left-distributivity formula $(K \star Z) \cap (L \star Z)$ rather than $(K \star L) \cap (K \star Z)$. For $K = L = \bot$ and $Z = \mathrm{simplex}\{0\}$, the left-hand side is $\bot \star \bot = \bot$, whereas the right-hand side is $(\bot \star Z) \cap (\bot \star Z) = \bot \star Z \neq \bot$.
- **Counterexample**: `Papers.arxiv_2607_10216.erratum_simplicialJoin_simplicialInter_right` (`ErrataCounterexamples.lean`) with $K = \bot$, $L = \bot$, and $Z = \mathrm{simplex}\{0\}$ over $\mathbb{N}$ (witnessed by $\{(0, (1 : \mathbb{Z}))\}$).
- **Repaired formalization**: `Papers.arxiv_2607_10216.simplicialJoin_simplicialInter_right` (`JoinsAndCones.lean`) proves `simplicialJoin 𝕜 K (L ⊓ Z) = simplicialJoin 𝕜 K L ⊓ simplicialJoin 𝕜 K Z`.

### 3. Coercion equivariance of stellar subdivision without freshness (`main.tex:677`)

- **Source reference**: Proposition `stellarCoe_stellarSubdivision` (`main.tex:677-682`, `arXiv:2607.10216v1`).
- **Printed statement**: "Let $\varphi : E \to F$ be a simplicial coercion on $K$. Then, $\varphi(\sigma_s K) = \sigma_{\varphi(s)} \varphi(K)$."
- **Discrepancy**: In the paper's notation, $\sigma_s K$ carries $s \in K$ and a fresh barycenter $x \notin V(K)$. Because a `SimplicialCoe` $\varphi : E \to F$ on $K$ is only guaranteed to be injective on $V(K)$, it places no constraint on $\varphi(x)$: $\varphi$ may send $x$ into $V(\varphi(K))$, violating the freshness requirement $\varphi(x) \notin V(\varphi(K))$ for the stellar subdivision on the right-hand side. When $\varphi(x) \in V(\varphi(K))$, faces of $\varphi(K)$ containing $\varphi(x)$ collide with the inserted barycenter cones, so neither $\sigma_{\varphi(s)}\varphi(K)$ at $\varphi(x)$ nor $\sigma_{\varphi(s)}\varphi(K)$ at any fresh $y \notin V(\varphi(K))$ matches $\varphi(\sigma_s K)$. (In addition, ensuring $(s : \mathrm{Set}\, E) \subseteq V(K)$ makes $\varphi$ injective on $s$.)
- **Counterexample**: `Papers.arxiv_2607_10216.erratum_stellarCoe_stellarSubdivision` (`ErrataCounterexamples.lean`) with $K = \mathrm{simplex}\{0, 2\} \sqcup \mathrm{simplex}\{2, 4\}$, $s = \{0\} \in K$, $x = 1 \notin V(K)$, and $\varphi(n) = \text{if } n = 1 \text{ then } 2 \text{ else } n$, showing $\varphi(x) \in V(\varphi(K))$ and refuting equality for both $\varphi(x)$ (witnessed by $\{2, 4\}$) and every fresh $y \notin V(\varphi(K))$.
- **Repaired formalization**: `Papers.arxiv_2607_10216.stellarCoe_stellarSubdivision` and `stellarCoe_stellarSubdivision_of_mem` (`StellarEquivalence.lean`) prove `(stellarSubdivision K s x).map φ.coe = stellarSubdivision φ.image (s.image φ.coe) (φ.coe x)` under the sharp hypotheses `(s : Set E) ⊆ K.vertices` (respectively `s ∈ K`) and `φ.coe x ∉ φ.image.vertices`.
