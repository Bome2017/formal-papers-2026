module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jie Shen, Zuodong Wang, "Two nodally
   bound-preserving and mass-conservative discontinuous Galerkin methods for reaction-diffusion
   problems", arXiv:2611.13588 (v1), https://arxiv.org/abs/2611.13588v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_13588.Aposteriori
public import Papers.arxiv_2611_13588.AprioriEnergy
public import Papers.arxiv_2611_13588.Defs
public import Papers.arxiv_2611_13588.L2PredictionBound
public import Papers.arxiv_2611_13588.L2Scheme
public import Papers.arxiv_2611_13588.OptimalCandidate
public import Papers.arxiv_2611_13588.OptimalCandidateConvergence
public import Papers.arxiv_2611_13588.OptimalCandidateLinfty
public import Papers.arxiv_2611_13588.PDAS
public import Papers.arxiv_2611_13588.WellPosedness
public import Papers.arxiv_2611_13588.Witness

/-!
# Formalization of arXiv:2611.13588v1

Entrypoint for the Lean 4 formalization of:
Jie Shen and Zuodong Wang, *"Two nodally bound-preserving and mass-conservative discontinuous
Galerkin methods for reaction-diffusion problems"*, `arXiv:2611.13588v1` (CC BY 4.0).

Covers Sections 2–5 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
* Section 2: Broken polynomial spaces, SIPG bilinear forms, prediction step, dG-energy and $L^2$
  correction steps, well-posedness, variational inequalities, KKT / Lagrange multipliers, and PDAS
  algorithm (`Defs`, `WellPosedness`, `PDAS`).
* Section 3: Structure-preserving optimal candidate (`OptimalCandidateLinfty`, `OptimalCandidate`,
  `OptimalCandidateConvergence`), Céa-type estimate, and optimal a priori energy convergence
  for the dG-correction scheme (`AprioriEnergy`).
* Section 4: Global reliability, global efficiency, correction-norm efficiency, and patchwise local
  efficiency for the dG-correction scheme and arbitrary discrete corrections (`Aposteriori`).
* Section 5: Dual Aubin–Nitsche $L^2$ prediction bound (`L2PredictionBound`), optimal a priori
  $L^2$
  and dG-energy estimates (`thm_apriori_l2`, `cor_apriori_l2`), and a posteriori estimates
  (`thm_aposteriori_l2`, `cor_other_correction`) for the $L^2$-correction scheme (`L2Scheme`).
* Non-degeneracy witness: Joint non-vacuity of the weak solution, prediction solution,
  dG-correction solution, and $L^2$-correction solution on a heterogeneous anisotropic 2D mesh
  with mixed Dirichlet–Neumann boundary conditions (`Witness`).
-/

@[expose] public section

namespace Papers.arxiv_2611_13588

end Papers.arxiv_2611_13588

end
