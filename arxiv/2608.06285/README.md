# Basic zero-dimensional spaces: a unifying framework for continuity and openness

Lean 4 formalization of *Basic zero-dimensional spaces: a unifying framework for continuity and openness* (`arXiv:2608.06285`, by João Areias and Jorge Picado), verified under standard Lean axioms.

## Source & Attribution

- **Title**: *Basic zero-dimensional spaces: a unifying framework for continuity and openness*
- **Author(s)**: João Areias, Jorge Picado
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2608.06285 (`arXiv:2608.06285`); arXiv math.GN (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, proposition, lemma, theorem, corollary, remark, note, and counterexample from `Basic_Zero_Spaces.tex` is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no additional axioms.

## Module Map

### Supporting Library Modules (`PaperLib`)

- `PaperLib.Order.CompleteLattice.CoframeHom`: Coframe homomorphisms (`Order.CoframeHom`, `Order.CoframeHomClass`), closure systems (`Order.ClosureSystem`), topological closure systems, generated closure systems, and the coframe construction from a meet-closed subbasis via finite joins (Section 2.6, Proposition 2.6.1).
- `PaperLib.Order.Heyting.Semilattice`: Heyting semilattices (`HeytingSemilattice`), open and closed sets (`openSet`, `closedSet`), principal ideals (`Ideal`, `closedIdeal`, `openIdeal`), continuous maps (`IsContinuous`), nuclear ranges (`IsNuclearRange`), open nuclei (`openNucleus`), and the characterization of generalized Heyting algebras and nuclear images (Sections 2.2–2.4, Propositions 2.2.1–2.4.4).

### Paper Modules (`Papers.arxiv_2608_06285`)

- `Papers.arxiv_2608_06285`: Top-level re-export of all paper modules.
- `Papers.arxiv_2608_06285.Basic`: Basic zero-dimensional spaces (`B0Space`), the coframe structure on basic domains (`B0Space.instCoframe`), basic continuous maps (`BasicContinuousMap`), and the category `B0ds` (Section 3, Definitions 3.1 & 3.3, Propositions 3.2 & 3.4).
- `Papers.arxiv_2608_06285.Examples`: Topological characterization of basic continuity (Proposition 3.5), generation from subbases (Proposition 3.6), and constructions from zero-dimensional topological spaces, closure systems, measurable spaces, preorders, locales, and right adjoints between complete lattices (Examples 3.7).
- `Papers.arxiv_2608_06285.Images`: Basic closure (`basicClosure`), direct image `basicImage` (`f_→`), subbasis approximation (Lemma 4.1), preservation of arbitrary joins and Galois connection `basicImage ⊣ basicPreimage` (Proposition 4.2), and preimage formula (Proposition 4.3).
- `Papers.arxiv_2608_06285.ContinuousAndHeyting`: Characterization of basic continuity via preimages (Theorem 5.1), the coframe homomorphism `basicPreimageHom` (Theorem 6.1) and complement preservation (Corollary 6.2), and the b0-space structure on Heyting semilattices (Section 7, Propositions 7.1, 7.3, 7.5, 7.7, Theorem 7.4, Corollary 7.6, Remark 7.8).
- `Papers.arxiv_2608_06285.OpenMaps`: Basic open maps `IsBasicOpen` (Definition 8.1), comparison with $T_D$ spaces (Note 8.1(1)), residuation calculus (Remark 8.2), Frobenius identity (Lemma 8.3), adjointness characterizations (Theorem 8.4, Proposition 8.6), and the five-element counterexample (Remark 8.5).
- `Papers.arxiv_2608_06285.DualityAndClosedMaps`: Basic closed maps `IsBasicClosed` (Definition 10.1, Remark 10.1(1)), the involutive self-duality functor on `B0ds` (Section 10.2), the dual characterization of basic closed maps (Theorem 10.3), the duality principle (Proposition 10.4), and separation of open/closed preimage preservation (Note 10.5).
- `Papers.arxiv_2608_06285.HeytingOpenAndClosed`: Open maps and the Joyal–Tierney theorem for Heyting semilattices and locales (Remark 8.1(2), Section 9, Theorems 9.1 & 9.3, Lemma 9.2), and closed maps between Heyting lattices (Remark 10.1(2), Section 11, Theorem 11.1).
