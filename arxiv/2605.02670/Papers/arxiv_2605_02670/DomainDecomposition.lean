module

/- Source paper attribution (adapted work):
Title: Efficient generation of Gaussian random fields on metric graphs via domain decomposition
and mass matrix lumping
Authors: Mihály Kovács, Gyula Molnár, Máté András Száraz
Source: arXiv:2605.02670v1 (2026-05-04), https://arxiv.org/abs/2605.02670v1
Copyright: Copyright (c) 2026 Mihály Kovács, Gyula Molnár, Máté András Száraz
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2605_02670.DomainDecomposition.SchurComplement
public import Papers.arxiv_2605_02670.DomainDecomposition.ThomasAlgorithm
public import Papers.arxiv_2605_02670.DomainDecomposition.NeumannNeumannPCG

/-!
# Non-Overlapping Neumann--Neumann Domain Decomposition, Thomas Solver, and PCG

Barrel module re-exporting the domain-decomposition Schur complement, tridiagonal Thomas LU
factorization, and matrix-free Neumann--Neumann PCG formalization of `arXiv:2605.02670`
(Sections 2.4, 2.6, 3.3, and 3.4):

1. `Papers.«arxiv-2605.02670».DomainDecomposition.SchurComplement`: global interface--interior
   block partition, Schur complement $S^{(l)}$, symmetry and positive definiteness, edge-wise
   block-diagonal interior inverse $(A_{II}^{(l)})^{-1}$, and exact block Schur elimination.
2. `Papers.«arxiv-2605.02670».DomainDecomposition.ThomasAlgorithm`: tridiagonal Thomas LU
   factorization, forward/backward substitution, strict diagonal-dominance pivot positivity,
   local edge operators $A^{(l, e)}$, local Schur complement $S^{(l, e)}$, and permutation
   $P A^{(l, e)} P^T$ into tridiagonal form.
3. `Papers.«arxiv-2605.02670».DomainDecomposition.NeumannNeumannPCG`: boundary restriction and
   scatter-add assembly of $g_\Gamma^{(l)}$ and $S^{(l)}$, matrix-free Dirichlet gradient
   equivalence $\nabla J_2 \equiv \nabla J_1$, Neumann--Neumann preconditioner
   $M_{NN}^{-1}$, and preconditioned conjugate gradient convergence bounds.
-/

@[expose] public section
