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

public import Papers.arxiv_2607_16188.Asymptotics.TaylorExpansion
public import Papers.arxiv_2607_16188.Asymptotics.StrongRegime
public import Papers.arxiv_2607_16188.Asymptotics.StrongRiccati
public import Papers.arxiv_2607_16188.Asymptotics.IntermediateRegime
public import Papers.arxiv_2607_16188.Asymptotics.WeakRegime
public import Papers.arxiv_2607_16188.Asymptotics.WeakCenterManifold
public import Papers.arxiv_2607_16188.Asymptotics.WeakFeedback

/-!
# Asymptotic Analysis of First-Order Optimality Conditions (Section 3)

Umbrella module re-exporting the seven Section 3 (`\label{sec:asymptotics}`) submodules of
Pearson W. Miller, *"Optimal control of symmetry-breaking dynamics near criticality"*
(`arXiv:2607.16188`), verified under standard Lean axioms:

- `Asymptotics.TaylorExpansion`: $C^4$ half-power Taylor expansion of $r(c, u, \varepsilon)$ and
  asymptotic derivative expansions $\partial_c r$, $\partial_u r$.
- `Asymptotics.StrongRegime` & `Asymptotics.StrongRiccati`: strong control regime
  ($\chi, \zeta = O(1)$, $u = O(\varepsilon^{1/2})$), linearized Pontryagin equations, LQR
  optimality and uniqueness, matrix Riccati synthesis, and critical–stable mode coupling.
- `Asymptotics.IntermediateRegime`: intermediate control regime
  ($\chi = O(\varepsilon^{1/2})$, $\zeta = O(\varepsilon)$, $u = O(\varepsilon)$), slow-time
  rescaling, two-stage hierarchy, scalar Riccati feedback, and stable-mode slaving.
- `Asymptotics.WeakRegime`, `Asymptotics.WeakCenterManifold`, & `Asymptotics.WeakFeedback`: weak
  control regime ($\chi = O(\varepsilon)$, $\zeta = O(\varepsilon^2)$, $u = O(\varepsilon^{3/2})$),
  three-stage hierarchy, center-manifold projection, 1D Bolza tracking (with Eq. 241 terminal
  penalty erratum), level-set feedback laws, large-$\tilde{\zeta}$ intermediate-regime recovery,
  and Freidlin–Wentzell large-deviation correspondence.
-/

@[expose] public section
