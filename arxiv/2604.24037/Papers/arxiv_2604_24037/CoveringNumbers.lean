module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Shu, Junxiong Jia, Deyu Meng, Zongben
   Xu, "A Limit Theory of Foundation Models: A Mathematical Approach to Understanding Emergent
   Intelligence and Scaling Laws", arXiv:2604.24037 (v1), https://arxiv.org/abs/2604.24037.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_24037.CoveringNumbers.Core
public import Papers.arxiv_2604_24037.CoveringNumbers.MLP
public import Papers.arxiv_2604_24037.CoveringNumbers.Transformer
public import Papers.arxiv_2604_24037.CoveringNumbers.Counterexamples

/-!
# Covering Numbers for General Foundation Models, MLPs, and Transformers

This umbrella re-exports the covering number formalization for Appendix C.2.2–C.2.4 of
arXiv:2604.24037v1 in Lean with standard Lean axioms:

- `Papers.«arxiv-2604.24037».CoveringNumbers.Core`: matrix $(2,1)$ and spectral norms, batch
  activations with $\|Z^\top\|_{2,\infty}$ norm, the unconditional $(2,1)$-norm linear covering
  bound via dual Sudakov minoration, recurrent layer stability, exact Hölder/Lagrangian radius
  allocation, and finite- and infinite-depth foundation model covering theorems.
- `Papers.«arxiv-2604.24037».CoveringNumbers.MLP`: dimension-free MLP stability and finite- and
  infinite-depth union covering number bounds.
- `Papers.«arxiv-2604.24037».CoveringNumbers.Transformer`: softmax $\ell_1$-Lipschitzness,
  Euclidean unit-ball row projection, self-attention and Transformer stability, finite-depth
  covering bounds, and exponentially decaying weight-bound complexity estimates.
- `Papers.«arxiv-2604.24037».CoveringNumbers.Counterexamples`: compiled counterexamples on
  genuine carriers documenting sharpness and errata in Appendix C.2.2–C.2.4.
-/
