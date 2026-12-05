# Path Integral Formulation of Finite-Dimensional Quantum Mechanics in Discrete Phase Space

Lean 4 formalization of *Path integral formulation of finite-dimensional quantum mechanics in discrete phase space* by Leonardo A. Pachón and Andrés D. Gómez (`arXiv:2604.20776v2`).

## Source & Attribution

- **Title**: *Path integral formulation of finite-dimensional quantum mechanics in discrete phase space*
- **Author(s)**: Leonardo A. Pachon, Andres D. Gomez
- **Copyright**: Copyright © 2026 Leonardo A. Pachon, Andres D. Gomez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.20776 (`arXiv:2604.20776v2`); arXiv quant-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizable mathematical definitions, propositions, lemmas, and theorems from Sections 3–5 and Sections 6.1–6.2 of `arXiv:2604.20776v2` are formalized inside `namespace Papers.arxiv_2604_20776` and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Sections 1–2 review background literature and Marinov's continuous path integral; Section 6.3 (the non-stabilizer single qutrit under `Ĥ = ℏ χ (x̂² + p̂²)`, Eq. (45)) is a numerical `O(1/N)` convergence benchmark in v2 rather than a formal theorem; Sections 7–8 contain physical discussion and future directions; and the external Python numerical benchmarks noted in the paper's Code Availability section are numerical checks rather than formal theorems.

## Module Overview

| Paper Section | Lean Module | Key Formalized Contents |
|:--- |:--- |:--- |
| Section 3 | `Papers/arxiv_2604_20776/DiscreteWeyl.lean` | Discrete Fourier transform `ℱ` on `ℤ/dℤ` (Eq. (4): unitarity, `ℱ²`, `ℱ⁴ = I`), conjugate position/momentum operators `x̂` and `p̂` (Eq. (5)), Weyl clock/shift operators `Ẑ = exp(2π i x̂/d)` and `X̂ = exp(-2π i p̂/d)` (Eq. (6)), commutation `Ẑ X̂ = ω X̂ Ẑ` (Eq. (8)), generalized displacement operators `D̂(k, j)` (Eqs. (9)–(11)), discrete Weyl transform and inversion (Eqs. (12)–(14)), phase-point operators `Â(m, n)`, and discrete Wigner function `ρ_W(m, n)` (Eqs. (15)–(16)) with reality, marginals, and state reconstruction. |
| Section 4 | `Papers/arxiv_2604_20776/WignerPropagator.lean` | Twisted convolution (Proposition 1, Eq. (18)), discrete Moyal star product, Weyl-space evolution kernel `G̃_W(k', j'; k, j)` (Eq. (21)), direct and symplectic discrete Wigner propagator `G_W(m', n'; m, n)` (Theorem 1, Eq. (22)), phase-point trace identity `G_W(m', n'; m, n) = (1/d) Tr[Â(m', n') Û Â(m, n) Û†]`, reality of `G_W`, and real-valued Wigner evolution equation (Eq. (17)). |
| Section 5 | `Papers/arxiv_2604_20776/PathIntegral.lean` | Propagator composition law (Eq. (23)), `N`-slice iteration (Eq. (24)), short-time symbol expansion `U_W(m, n; τ) = exp(-i τ H_W(m, n)/ℏ) - (τ² / 2ℏ²)(H_W ⋆ H_W - H_W²) + O(τ³)` (Eqs. (25)–(26)), exactness for diagonal Hamiltonians, short-time kernel (Eq. (27)) and its equivalent midpoint form, multi-qudit discrete Marinov action `S_W[γ, ξ, t]` (Eq. (30)) and path sum (Eqs. (28)–(29)), `ξ = 0` sector non-reality and `N → ∞` uniform limit `1/d^{2n}` (Eq. (31)), and deterministic toroidal shift under strict commensurability (Eqs. (34)–(35)). |
| Sections 6.1–6.2 | `Papers/arxiv_2604_20776/QutritApplications.lean` | Single qutrit (`d = 3`) under `Ĥ = ℏ χ x̂` (Eq. (36)): initial Wigner function `W_0(m, n) = (1/3) δ_{n, 0}` (Eq. (37)), evolved Wigner function at `χ t = π` (Eq. (38)) with negativity `-1/9` at `(0, 0)` and `(2, 0)`, and `N`-step path-integral exactness. Two interacting qutrits (`d = 3, n = 2`) under `Ĥ = ℏ χ (x̂₁ ⊗ x̂₂)` (Eq. (39)): `ξ = 0` sector collapse to `1/81`, reduced density matrix `ρ̂₁(t)`, closed-form purity `Tr[ρ̂₁²(t)]` (Eq. (42)), linear entropy `S_L(t) = 8 χ² t² / 9 + O(t⁴)` (Eq. (43)), periodicity, symmetry, global maxima `2/3` at `χ t = 2π/3, 4π/3`, revival at `χ t = 2π`, and exact table values (Eq. (44)). |

## Formalization Notes

- **Odd-dimension generalization**: Whereas the source manuscript assumes `d` is an odd prime so that `ℤ/dℤ` is a field, the algebraic proofs in Sections 3–5 only require that `2` be invertible modulo `d`. The Lean formalization therefore states and proves these results for any odd dimension `d ≥ 1` (`[NeZero d] (hd : Odd d)`), strictly specializing to every odd prime.
- **Section 6.3 (`arXiv:2604.20776v2`)**: The non-stabilizer single-qutrit example `Ĥ = ℏ χ (x̂² + p̂²)` (Eq. (45)) added in v2 demonstrates empirical `O(1/N)` convergence of the time-sliced short-time propagator numerically; it is not formalized as a theorem here.
