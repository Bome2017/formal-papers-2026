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

public import Papers.arxiv_2605_10507.Systems
public import Papers.arxiv_2605_10507.EquilibriumSampling
public import Papers.arxiv_2605_10507.SamplingError
public import Papers.arxiv_2605_10507.LinearResponse
public import Papers.arxiv_2605_10507.NEMD
public import Papers.arxiv_2605_10507.FluctuationFormulas
public import Papers.arxiv_2605_10507.TransientMethods
public import Papers.arxiv_2605_10507.Instantiations

/-!
# Transport Coefficients in Molecular Dynamics (`arXiv:2605.10507`)

This module exports the complete Lean 4 formalization of `arXiv:2605.10507`
(`noneq_review.tex`, lines 128–1750) by Noé Blassel, Louis Carillo, Shiva Darshan,
Raphaël Gastaldello, Alessandra Iacobucci, Elisa Marini, Régis Santet, Xiaocheng Shang,
Gabriel Stoltz, and Urbain Vaes, proved entirely under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

* `Systems`: canonical ensembles, separable Hamiltonians, entropic switch, atom chains,
  FPUT, rotor, and Lennard–Jones potentials (§2.1–§2.2).
* `EquilibriumSampling`: overdamped/underdamped Langevin generators, weighted $L^2$ adjoints,
  BAOAB and Euler–Maruyama kernels, $L^2_0(\pi)$ semigroup decay and resolvent (§2.3).
* `SamplingError`: continuous- and discrete-time ergodic averaging bias, asymptotic variance,
  martingale/Doeblin central limit theorems, and variance reduction (§2.4–§2.5).
* `LinearResponse`: nonequilibrium perturbations, Table 2 conjugate responses, Green–Kubo
  formulas, mobility/Einstein relation, STF shear viscosity, and atom-chain thermal
  transport (§3).
* `NEMD`: NEMD error analysis, Talay–Tubaro $\mathrm{O}(\Delta t^2)$ bias, synthetic forcings,
  bulk-driven rotor chain, control variates, and stochastic Norton dynamics (§4).
* `FluctuationFormulas`: Green–Kubo error and time-step bias, control variates, Girsanov
  reweighting, generalized Einstein formulas and asymptotic variance limit, and centered
  likelihood ratio (§5).
* `TransientMethods`: TTCF, relaxation from perturbed initial distributions, underdamped
  pushforward, and coupled subtraction variance bounds (§6–§7).
* `Instantiations`: non-degenerate domain realizations and verified errata witnesses.
-/

public section

namespace Papers.arxiv_2605_10507

end Papers.arxiv_2605_10507
