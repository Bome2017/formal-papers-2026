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

public import Papers.arxiv_2605_10507.NEMD.ErrorAndSynthetic
public import Papers.arxiv_2605_10507.NEMD.RotorChain
public import Papers.arxiv_2605_10507.NEMD.ControlAndNorton

/-!
# Nonequilibrium Molecular Dynamics: Error Analysis, Synthetic Forcings, Control Variates,
# and Stochastic Norton Dynamics (§4)

This umbrella module re-exports Section 4 (`\label{sec:NEMD}`, lines 958–1248) of
`arXiv:2605.10507`:

1. `NEMD.ErrorAndSynthetic`: differential/adjoint primitives, NEMD finite-time bias and Itô
   asymptotic variance, Talay–Tubaro `O(Δt²)` linear-response bias (`§4.1`), and synthetic
   forcing invariance classes (`§4.2`).
2. `NEMD.RotorChain`: bulk-driven rotor chain conjugate response, Green–Kubo identity
   `α_{n,bulk} = 2 T κ_n`, extra bulk thermostat invariance, and concrete errata witnesses
   (`§4.2`).
3. `NEMD.ControlAndNorton`: static/ZVP control variates, coupled control variates via Grönwall
   contraction (`§4.3`), and stochastic Norton dynamics with oblique projection and dual
   linear response (`§4.4`).
-/

@[expose] public section
