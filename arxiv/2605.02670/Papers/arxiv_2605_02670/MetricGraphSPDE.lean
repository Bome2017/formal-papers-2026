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

public import Papers.arxiv_2605_02670.MetricGraphSPDE.MaternOperator
public import Papers.arxiv_2605_02670.MetricGraphSPDE.EigenbasisWeyl
public import Papers.arxiv_2605_02670.MetricGraphSPDE.GaussianField
public import Papers.arxiv_2605_02670.MetricGraphSPDE.BalakrishnanQuadrature

/-!
# Metric-Graph Whittle--Matérn SPDE, Trace-Class Covariance, and Balakrishnan--Sinc Quadrature

Barrel module re-exporting the continuous metric-graph Whittle--Matérn SPDE formalization of
`arXiv:2605.02670` (Sections 2.1--2.3 and Section 4.1):

1. `Papers.«arxiv-2605.02670».MetricGraphSPDE.MaternOperator`: Neumann--Kirchhoff Laplacian,
   continuous symmetric coercive Matérn bilinear form, and $H^2(\Gamma)$ strong domain equivalence.
2. `Papers.«arxiv-2605.02670».MetricGraphSPDE.EigenbasisWeyl`: Laplacian/Matérn eigenvalues,
   orthonormal eigenbasis, Weyl quadratic lower bound $\lambda_k \ge c k^2$, and trace-class
   summability for $\beta > 1 / 4$.
3. `Papers.«arxiv-2605.02670».MetricGraphSPDE.GaussianField`: trace-class covariance operator
   $L^{-2\beta}$, Matérn Gaussian measure on $L^2(\Gamma)$, full topological support, and
   finite-dimensional Gaussian marginals.
4. `Papers.«arxiv-2605.02670».MetricGraphSPDE.BalakrishnanQuadrature`: Balakrishnan integral
   identities, paper quadrature coefficients $(c_{\mathrm{const}}, c_I^{(l)}, c_L^{(l)})$,
   exponential convergence bounds, and quadrature-limit erratum witness.
-/

@[expose] public section
