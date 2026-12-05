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

public import Papers.arxiv_2605_02670.FEMDiscretization.Mesh
public import Papers.arxiv_2605_02670.FEMDiscretization.Assembly
public import Papers.arxiv_2605_02670.FEMDiscretization.WhiteNoise

/-!
# Metric-Graph $P_1$ Finite Element Discretization and Discrete White-Noise Generation

Barrel module re-exporting the $P_1$ metric-graph finite element discretization of
`arXiv:2605.02670` (Sections 2.4–2.5 and 3.1–3.2):

1. `Papers.«arxiv-2605.02670».FEM.edgeSubdivCount` and `globalHatForm` (from
   `FEMDiscretization.Mesh`): uniform edge mesh subdivisions, global nodal connectivity, $H^1$
   lifting of `p1HatFun`, and the global $P_1$ hat basis.
2. `Papers.«arxiv-2605.02670».FEM.consistentMassMatrix` and `lumpedMassMatrix` (from
   `FEMDiscretization.Assembly`): consistent and lumped mass matrices, stiffness matrix, shifted
   FEM operators, exact 1D $P_1$ cell integration, general edge-sum assembly, and closed-form §3.2
   stencil formulas `(6)`–`(10)` and `(15)`–`(19)`.
3. `Papers.«arxiv-2605.02670».FEM.consistentWhiteNoiseLaw` and `lumpedWhiteNoiseLaw`
   (from `FEMDiscretization.WhiteNoise`): positive definiteness, universal $1/3$ spectral
   equivalence between consistent and lumped mass matrices, sharp cell constant, Cholesky
   factorization via `TauCeti.cholesky`, and consistent/lumped white-noise laws.
-/

@[expose] public section
