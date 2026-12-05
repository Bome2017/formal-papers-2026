# Sharp Spectral Constants for Scaled $q$-Numerical Ranges (`arXiv:2608.09866v1`)

Lean 4 formalization of `arXiv:2608.09866v1` (*Sharp spectral constants for scaled $q$-numerical ranges*, by Mohamed Amine Aouichaoui and Ryan O'Loughlin).

## Formalization Notes

Formalization notes: None.

### Formalization Notes

- Formalized from `sharp_similarity_transfer_scaled_q_numerical_ranges.tex` (`arXiv:2608.09866v1`).
- In `thm_q_transfer` and `thm_q_transfer_piecewise`, the $2$-spectral-set property for the classical numerical range $W(B)$ is stated explicitly via the canonical propositional hypothesis `Matrix.CrouzeixConjecture`. An unconditional spectral-set bound with the Crouzeix--Palencia constant $1 + \sqrt{2}$ is provided in `scaledQNumericalRange_isCSpectralSet_crouzeixPalencia`.

## Source & Attribution

- **Title**: *Sharp spectral constants for scaled $q$-numerical ranges*
- **Authors**: Mohamed Amine Aouichaoui, Ryan O'Loughlin
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (Public Domain Dedication)
- **Source**: <https://arxiv.org/abs/2608.09866> (`arXiv:2608.09866v1`, 2026-08-10)
- **Source Paper License**: CC0 1.0 Universal (<https://creativecommons.org/publicdomain/zero/1.0/>; legalcode: <https://creativecommons.org/publicdomain/zero/1.0/legalcode>)
- **Disclaimer of Warranties**: As set forth in Section 4(b) of CC0 1.0 Universal, the work is offered as-is without warranties of any kind.
- **Modifications / Adaptation Notice**: These Lean 4 modules, and `README.md` are an AI-generated formalization adapted from `arXiv:2608.09866v1`. No endorsement by or affiliation with the original authors is implied.

## Scope

- Every definition, lemma, proposition, and theorem in `Papers/arxiv_2608_09866/` is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.
- The unconditional Crouzeix--Palencia bound for scaled $q$-numerical ranges (`scaledQNumericalRange_isCSpectralSet_crouzeixPalencia`), the similarity envelope theorem (`thm_similarity_envelope`), the sharp similarity amplification theorem (`thm_similarity_amplification`), the abstract transfer theorem (`thm_abstract_transfer`), and the $2 \times 2$ nilpotent sharpness lower bound (`le_universalScaledQSpectralConst`) hold unconditionally under standard Lean axioms.
- The exact determination of the universal scaled $q$-spectral constant $\mathfrak{C}_q = \max\{1, 2|q| / (1 + \sqrt{1 - |q|^2})\}$ (`thm_q_transfer` and `thm_q_transfer_piecewise`) takes Crouzeix's $2$-spectral-set conjecture explicitly as the canonical propositional hypothesis `(hCr : Matrix.CrouzeixConjecture.{u})`.

## Module Overview

- `Papers/arxiv_2608_09866/Basic.lean`:
  - Euclidean operator condition number $\kappa(S) = \|S\| \, \|S^{-1}\|$ (`condNumber`) and positive-definite spectral-power norm bounds (`posDef_l2_opNorm_rpow_eq_norm_eigs`, `posDef_condNumber_rpow_half_of_eigs_bounds`).
  - Compact-in-open containment $K \Subset U$ (`CompactSubsetOpen`).
  - Similarity-envelope distortion functions $\eta(\gamma) = \frac{2}{\gamma + \gamma^{-1}}$ (`eta`) and $\chi(r) = \frac{1 + \sqrt{1 - r^2}}{r}$ (`chi`), strict antitonicity (`eta_strictAntiOn`), inversion (`eta_chi`), and threshold equivalences (`lt_chi_iff_lt_eta`, `le_chi_iff_le_eta`).
  - Universal scaled $q$-spectral constant $\mathfrak{C}_q$ (`IsUniversalScaledQSpectralConst`, `universalScaledQSpectralConst`).
- `Papers/arxiv_2608_09866/SimilarityEnvelope.lean`:
  - Phase invariance, non-strict nesting, non-scalar strict interior nesting, and spectral interior characterization (`prop_nesting_part1`, `prop_nesting_part2_subset`, `prop_nesting_part2_interior`, `prop_nesting_part3`).
  - Kantorovich's inequality (`kantorovich_posDef`, `mul_norm_toEuclideanLin_inv_conjTranspose_le`).
  - Similarity envelope identity $\Omega_{\eta(\gamma)}(A) = \bigcup_{\kappa(S) \le \gamma} W(S^{-1} A S)$ (`thm_similarity_envelope`) and inverse threshold compact interior containment (`cor_similarity_interior_part1`, `cor_similarity_interior_part2`).
- `Papers/arxiv_2608_09866/AbstractTransfer.lean`:
  - Crouzeix--Bickel extremal pair lemma (`lem_extremal_pair`).
  - Sharp similarity amplification $\mathcal{M}_D(S^{-1} A S) = \gamma \mathcal{M}_D(A)$ (`thm_similarity_amplification`, `thm_similarity_amplification_sSup`).
  - Abstract similarity transfer theorem $\mathcal{M}_D(A) \le \max\{1, C / \gamma\}$ (`thm_abstract_transfer`).
- `Papers/arxiv_2608_09866/ScaledQTransfer.lean`:
  - General numerical-range transfer (`scaledQNumericalRange_isCSpectralSet_of_numericalRange`) and unconditional Crouzeix--Palencia transfer (`scaledQNumericalRange_isCSpectralSet_crouzeixPalencia`).
  - Sharpness lower bound via $N = \begin{pmatrix} 0 & 2 \\ 0 & 0 \end{pmatrix}$ (`le_universalScaledQSpectralConst`).
  - Main theorem (`thm_q_transfer`, `thm_q_transfer_piecewise`) evaluating $\mathfrak{C}_q$ for all $0 < |q| \le 1$.
- `Papers/arxiv_2608_09866.lean`: top-level re-export of the formalization.

## Source Correspondence

| Source (`arXiv:2608.09866v1`) | Lean declaration (`Papers.arxiv_2608_09866`) |
|:--- |:--- |
| Section 2, `\eqref{eq:eta}` | `eta`, `eta_strictAntiOn` |
| Section 2, `\eqref{eq:chi}`–`\eqref{eq:chi-identities}` | `chi`, `chi_add_inv`, `inv_chi`, `eta_chi` |
| Section 2, Proposition `prop:nesting` | `prop_nesting_part1`, `prop_nesting_part2_subset`, `prop_nesting_part2_interior`, `prop_nesting_part3` |
| Section 2, `\eqref{eq:Kantorovich}` | `kantorovich_posDef`, `mul_norm_toEuclideanLin_inv_conjTranspose_le` |
| Section 2, Theorem `thm:similarity-envelope` | `thm_similarity_envelope` |
| Section 2, Corollary `cor:similarity-interior` | `cor_similarity_interior_part1`, `cor_similarity_interior_part2` |
| Section 3, Lemma `lem:extremal-pair` | `lem_extremal_pair` |
| Section 3, Theorem `thm:similarity-amplification` | `thm_similarity_amplification`, `thm_similarity_amplification_sSup` |
| Section 3, Theorem `thm:abstract-transfer` | `thm_abstract_transfer` |
| Section 4, Definition of $\mathfrak{C}_q$ | `IsUniversalScaledQSpectralConst`, `universalScaledQSpectralConst` |
| Section 4, Theorem `thm:q-transfer` | `scaledQNumericalRange_isCSpectralSet_of_numericalRange`, `scaledQNumericalRange_isCSpectralSet_crouzeixPalencia`, `le_universalScaledQSpectralConst`, `thm_q_transfer`, `thm_q_transfer_piecewise` |
