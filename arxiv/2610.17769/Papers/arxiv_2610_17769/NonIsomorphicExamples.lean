module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamad Maassarani, "Quandles with
   isomorphic representation categories", arXiv:2610.17769 (v1),
   https://arxiv.org/abs/2610.17769. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_17769.Defs
public import Papers.arxiv_2610_17769.DualityAndQuotient
public import Papers.arxiv_2610_17769.AlexanderExamples

/-!
# Non-Isomorphic Quandles with Isomorphic Enveloping Groups and Representation Categories

Umbrella re-export of Section 2 of Mohamad Maassarani,
*"Quandles with isomorphic representation categories"* (`arXiv:2610.17769v1`):

- `Papers.arxiv_2610_17769.Defs`: `ThreeElemQuandle`, `coprimeMulAddAut`,
  `finiteAbelianAlexander`, `zmod5Two`, and `zmod5Three`.
- `Papers.arxiv_2610_17769.DualityAndQuotient`: Propositions 2.1 and 2.2 (injectivity and
  non-isomorphism of `Rack.envelRange Q`, the `3`-element non-injective witness, and dual quandles
  `Qᵐᵒᵖ`).
- `Papers.arxiv_2610_17769.AlexanderExamples`: Example 2.3 (finite abelian Alexander quandles
  `Al(A, t)`, the dual pair `Al(ZMod 5, 2)` and `Al(ZMod 5, 3)`, and the prime-modulus family
  `Al(ZMod p, t)` with `t ^ 2 ≠ 1` modulo `p`).
-/

@[expose] public section
