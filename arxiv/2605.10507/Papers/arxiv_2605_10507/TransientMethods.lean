module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noe Blassel, Louis Carillo, Shiva Darshan,
   Raphael Gastaldello, Alessandra Iacobucci, Elisa Marini, Regis Santet, Xiaocheng Shang,
   Gabriel Stoltz, Urbain Vaes, "Mathematical analysis and numerical methods for the computation
   of transport coefficients in molecular dynamics", arXiv:2605.10507v1,
   https://arxiv.org/abs/2605.10507v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_10507.TransientMethods.TTCF
public import Papers.arxiv_2605_10507.TransientMethods.Relaxation
public import Papers.arxiv_2605_10507.TransientMethods.Subtraction

/-!
# Transient Methods: TTCF, Relaxation to Equilibrium, and Coupled Subtraction (§6–§7)

This umbrella module re-exports Section 6 (`\label{sec:transient}`, lines 1604–1730) of
`arXiv:2605.10507` proved under standard Lean axioms, and notes that Section 7
(`\label{sec:extensions}`, lines 1733–1750) contains purely qualitative comparisons and
perspectives without formal theorems or equations:

1. `TransientMethods.TTCF`: perturbed-generator $L^2(\pi)$ adjoint identities, finite-time and
   infinite-horizon transient time-correlation function (TTCF) formulas, $\eta \to 0$ Green–Kubo
   limit, and asymptotic unbiasedness of `ttcfEstimator` (`§6.1`, lines 1610–1647).
2. `TransientMethods.Relaxation`: transient Green–Kubo expansion for equilibrium dynamics started
   from $\widetilde{\pi}_\eta = (1 + \eta S)\pi + \mathrm{O}(\eta^2)$, deterministic pushforward
   `transientPushforward`, and exact Radon–Nikodym density plus uniform $L^2(\mu)$ remainder
   bounds for `underdampedPushforward` (`§6.2`, lines 1649–1690).
3. `TransientMethods.Subtraction`: uncoupled `transientEstimator` with $2 / (K \eta^2)$
   asymptotic variance scaling, `coupledTransientEstimator` control-variate unbiasedness,
   synchronous coupling contraction, and uniform-in-$\eta$ variance bounds (`§6.2–§7`,
   lines 1691–1750).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2605_10507

end Papers.arxiv_2605_10507
