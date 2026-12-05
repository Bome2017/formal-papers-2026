module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pearson W. Miller, "Optimal control of
   symmetry-breaking dynamics near criticality", arXiv:2607.16188,
   https://arxiv.org/abs/2607.16188. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_16188.SecondOrder.VariationalFormula
public import Papers.arxiv_2607_16188.SecondOrder.ModalAmplitude
public import Papers.arxiv_2607_16188.SecondOrder.ModalRegimes

/-!
# Second-Order Variational Analysis Across Control Regimes

Formalization of Appendix A (`appendix.tex`) of Pearson W. Miller, *"Optimal control of
symmetry-breaking dynamics near criticality"* (`arXiv:2607.16188`), under standard Lean axioms:

- Exact second variation of the Bolza objective along Pontryagin extremals (`secondVariation`,
  `firstVariation_solves_linearizedODE`, `secondDeriv_bolzaObjective_eq_secondVariation`).
- Complex biorthogonal modal amplitude representation (`modalAmplitude`, `modalControlForcing`,
  `spectral_reconstruction_modalAmplitude`), Duhamel convolution and slow-time critical-mode
  accumulation (`duhamel_modalAmplitude`, `duhamel_modalAmplitude_critical_slowTime`), exponential
  cutoff estimates, and quantitative $O(\varepsilon^{1/2})$ quasi-static stable-mode slaving
  (`laplace_localization_of_lipschitz`, `stable_modalAmplitude_slaving`).
- Regime-by-regime second variation analysis: strong-regime linearized LQR agreement, positive
  definiteness, and $O(\varepsilon^{1/2})$ nonlinear error bound (`strongSecondVariation`,
  `strong_secondVariation_approx_bound`, `strong_secondVariation_pos_for_small_eps`);
  intermediate-regime scalar LQR second variation and slow-time modal rescaling
  (`intermediateSecondVariation`, `secondDeriv_intermediateReducedBolza_eq`,
  `intermediate_quadratic_secondVariation_rescaled`); and weak-regime linearized solvability,
  reduced-Hamiltonian curvature, exact 1D center-manifold second variation, sufficient
  positivity conditions, and an explicit indefinite extremal witness (`weakSecondVariation`,
  `secondDeriv_weakCenterManifoldBolza_eq_weakSecondVariationScalar`,
  `weakSecondVariationScalar_indefinite_witness`).

## Source correspondence

- `appendix.tex` (lines 7–29): `SecondOrder.VariationalFormula`.
- `appendix.tex` (lines 31–90): `SecondOrder.ModalAmplitude`.
- `appendix.tex` (lines 92–167): `SecondOrder.ModalRegimes`.
-/

@[expose] public section
