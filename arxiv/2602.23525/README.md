# Implementing FFTs in Practice (`arXiv:2602.23525`)

Formalization in Lean 4 of the mathematical definitions, algorithms, cache-complexity recurrences,
adaptive plan algebra, signal-flow network transformations, and floating-point accuracy analysis
from Steven G. Johnson and Matteo Frigo, *Implementing FFTs in Practice*.

## Formalization Notes

Source checked: `ffts-in-practice.tex` (`arXiv:2602.23525`,
submitted 2026-02-26; originally Chapter 11 in *Fast Fourier Transforms*, ed. C. S. Burrus, Rice
University: Connexions, September 2008).

None.

## Source & Attribution

- **Title**: *Implementing FFTs in Practice*
- **Author(s)**: Steven G. Johnson, Matteo Frigo
- **Copyright**: Copyright © 2026 Steven G. Johnson, Matteo Frigo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.23525 (`arXiv:2602.23525`); Chapter 11 in Fast Fourier Transforms (C. S. Burrus, ed.), Rice University, Houston TX: Connexions, September 2008
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- **`Papers/arxiv_2602_23525.lean`**: Top-level module re-exporting all four paper modules.
- **`Papers/arxiv_2602_23525/RecursiveRadix2.lean`** (`Papers.arxiv_2602_23525.Radix2`):
  Formalizes Section 2, including the 1D DFT on arrays,
  the Cooley--Tukey composite factorization, the depth-first recursive radix-2
  DIT algorithm `recfft2` and its exact
  in-order correctness without an explicit bit-reversal pass, complex operation counts, and
  bridges to Good--Thomas prime-factor, Rader prime-size, and Bluestein chirp-$z$ reductions.
- **`Papers/arxiv_2602_23525/CacheComplexity.lean`** (`Papers.arxiv_2602_23525.Cache`):
  Formalizes Section 3, establishing the ideal-cache complexity
  $Q_b(n; Z) = \Theta(n \log_Z n)$ of blocked radix-$Z$ FFTs, the
  $\Theta(n \log(n/Z))$ recurrence bounds for depth-first recursive radix-2 FFTs, the $\Theta(n \log_Z n)$ optimality
  bounds for depth-first recursive four-step radix-$\sqrt{n}$ FFTs,
  the uniform asymptotic ratio bound comparing four-step and radix-2 cache misses, and the exact
  coarsened recursion call-count formula $2 \cdot 2^{m - b} - 1$.
- **`Papers/arxiv_2602_23525/PlanAlgebra.lean`** (`Papers.arxiv_2602_23525.Plans`):
  Formalizes Section 4, defining FFTW I/O dimensions, I/O tensors,
  `copy-i`/`copy-o`, multi-dimensional strided DFT problems, and memory-buffer execution
  semantics; verifying the canonical DFT, row/column matrix, copy, and in-place transpose
  examples; and proving exact correctness of vector-rank loop extraction and interchange, rank-1
  Cooley--Tukey DIT and DIF plan decompositions, indirect plans, in-place $p \cdot q \cdot m$
  DIT+DIF+indirect factorization without separate bit reversal, and the size-30 depth-first vs.
  breadth-first equivalence.
- **`Papers/arxiv_2602_23525/CodeletsAndAccuracy.lean`** (`Papers.arxiv_2602_23525.Accuracy`):
  Formalizes Sections 5 and 6, connecting symbolic
  codelet DAGs to network transposition and negative-constant elimination, proving the SIMD
  real/imaginary DFT splitting identity and real-input conjugate symmetry,
  establishing the worst-case $O(\log_2 n)$ $\ell_2$ forward rounding-error bound for recursive
  radix-2 FFTs, analyzing multiplicative $O(n)$ vs. Singleton additive/uncorrelated $O(\sqrt{n})$
  twiddle-factor recurrences alongside the $\Theta(\sqrt{n})$-memory two-table factorization with
  uniform $O(u)$ error, and proving Ergun's linearity and cyclic-shift self-test uniqueness theorem.

Reusable algebraic FFT factorizations (`Factorization.lean`) and weighted acyclic linear-network
transposition and sign-propagation theorems (`LinearNetwork.lean`) are housed in
`PaperLib/NumericalAnalysis/FastFourier/`.

## Scope & Verification

Every mathematical definition, algorithm, recurrence, plan identity, and error bound in the source
chapter is formalized and proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). Empirical timing benchmark curves (Figure 1 comparing FFTW and
*Numerical Recipes* runtimes) are experimental measurements rather than mathematical claims and
lie outside the formalization scope.
