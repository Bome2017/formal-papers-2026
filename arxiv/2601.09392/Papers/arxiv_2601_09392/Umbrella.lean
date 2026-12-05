module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Albrecht Böttcher, Ilya M. Spitkovsky, "The
   wanted extension of Fujii and Tsurumaru's formula for the spectral radius of the Bell-CHSH
   operator", arXiv:2601.09392, https://arxiv.org/abs/2601.09392. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Albrecht Böttcher, Ilya M. Spitkovsky,
"The wanted extension of Fujii and Tsurumaru's formula for the spectral radius of the Bell-CHSH
operator", arXiv:2601.09392 (v3), https://arxiv.org/abs/2601.09392. Original paper copyright (c)
2026 Albrecht Böttcher, Ilya M. Spitkovsky, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2601_09392/README.md.
-/

public import Papers.arxiv_2601_09392.BellChsh
public import Papers.arxiv_2601_09392.BlockToeplitzSpectrum
public import Papers.arxiv_2601_09392.BlockToeplitzSymbol
public import Papers.arxiv_2601_09392.FiniteSectionConvergence
public import Papers.arxiv_2601_09392.OneShiftedOperators
public import Papers.arxiv_2601_09392.SingleAngleOneShifted
public import Papers.arxiv_2601_09392.TwoAngleFiniteSection
public import Papers.arxiv_2601_09392.TwoConstantAngles

/-!
# Spectral Radius of the Bell–CHSH Operator: Extension of Fujii and Tsurumaru's Formula

This module re-exports the Lean 4 formalization of:

* **Authors**: Albrecht Böttcher and Ilya M. Spitkovsky
* **Title**: *The wanted extension of Fujii and Tsurumaru's formula for the spectral radius of the
  Bell-CHSH operator*
* **Source**: `arXiv:2601.09392v3` (`CC BY 4.0`,
  `Fujii-Tsurumaru-v3-aXv.tex`)

## Architecture

1. `Papers.arxiv_2601_09392.OneShiftedOperators` — Angle-parametrized $2 \times 2$ reflections,
   one-shifted involution pairs $A, B$ on `ℓ²(ℕ, ℂ)`, finite sections $P_n T P_n$, and the
   tridiagonal cosine Toeplitz operator $T(2s \cos\phi)$.
2. `Papers.arxiv_2601_09392.FiniteSectionConvergence` — General self-adjoint finite-section
   Hausdorff spectral convergence for compact perturbations $T = T_0 + K$ on `ℓ²(ℕ, ℂ)` with
   involutive section reversal $R_n (P_{N_n} T_0 P_{N_n}) R_n = P_{N_n} \widetilde{T}_0 P_{N_n}$
   and boundary spillover control.
3. `Papers.arxiv_2601_09392.BellChsh` — **Section 1 & Section 2**: dimension-independent
   Bell–CHSH spectral radius formula $\varrho(\mathcal{B}) = \sqrt{4 + \varrho([A_1, B_1])
   \varrho([A_2, B_2])}$, Tsirelson's $2\sqrt{2}$ bound, commutator spectral
   radius formula $\varrho([A, B]) = \sup_{\lambda \in \sigma(A+B)}
   \sqrt{\lambda^2(4-\lambda^2)}$, and the $3 \times 3$ closest-to-$\sqrt{2}$ vs. closest-to-$2$
   subtlety.
4. `SingleAngleOneShifted` — **Section 3**: outlier characterization, spectrum of constant-angle
one-shifted pairs, Fujii and
   Tsurumaru's commutator spectral radius formula, finite-section Hausdorff
   convergence for convergent angles, rational outlier example
   $(\omega, \theta) = (\pi/2, \arccos(-4/5))$, and the $\omega = \pi/2$ outlier regime.
5. `Papers.arxiv_2601_09392.BlockToeplitzSymbol` — **Section 4 (part 1)**: gap endpoints
   $\lambda_1, \lambda_2$ and strict ordering, $2 \times 2$ block Toeplitz
   operators $T(a)$ and $T(\tilde{a})$, and the compact
   perturbation decomposition $A + B = T(a) + K$.
6. `Papers.arxiv_2601_09392.BlockToeplitzSpectrum` — **Section 4 (part 2)**: essential and
   full spectra of $T(a)$ and $T(\tilde{a})$.
7. `Papers.arxiv_2601_09392.TwoAngleFiniteSection` — **Section 4 (part 3)**: finite-section
   limit spectrum $\Lambda = \sigma(A+B) \cup \sigma(T(\tilde{a}))$ and Hausdorff convergence,
   two-angle commutator spectral radius bounds, and exact
   formulas.
8. `Papers.arxiv_2601_09392.TwoConstantAngles` — **Section 5**: exclusion of $c - \gamma$ from
   $\sigma(A(\omega) + B(\theta))$, exact spectrum $\sigma(A(\omega) + B(\theta))$, discrete
   eigenvalues $\{0, 2\}$, and complete six-regime commutator spectral
   radius formula.
-/

namespace Papers.arxiv_2601_09392

end Papers.arxiv_2601_09392
