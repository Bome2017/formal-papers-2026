module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michel Planat, Patrick Solé, "Second-Level
   Concavity of the Riemann Ξ Kernel", arXiv:2608.19160, https://arxiv.org/abs/2608.19160.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19160.ConeAlgebra
public import Papers.arxiv_2608_19160.ConeBarrier
public import Papers.arxiv_2608_19160.Defs
public import Papers.arxiv_2608_19160.DirectFirstTerm
public import Papers.arxiv_2608_19160.DirectTail
public import Papers.arxiv_2608_19160.DirectTailBounds
public import Papers.arxiv_2608_19160.DirectTailPoly
public import Papers.arxiv_2608_19160.EllipticConcavity
public import Papers.arxiv_2608_19160.EllipticRatio
public import Papers.arxiv_2608_19160.IntervalCert
public import Papers.arxiv_2608_19160.JacobiOrbit
public import Papers.arxiv_2608_19160.LocalCertificate
public import Papers.arxiv_2608_19160.LocalCertificateCoeffs
public import Papers.arxiv_2608_19160.PostBarrier
public import Papers.arxiv_2608_19160.ProofOne
public import Papers.arxiv_2608_19160.ProofTwo
public import Papers.arxiv_2608_19160.ThetaElliptic

/-!
# Second-Level Concavity of the Riemann $\Xi$ Kernel (`arXiv:2608.19160`)

Lean 4 formalization of Michel Planat and Patrick Solé, *Second-Level Concavity of the Riemann
$\Xi$ Kernel* (`arXiv:2608.19160`, 2026), proving the Csordas--Dimitrov conjecture
$(\log f)''(t) < 0$ for all $t > 0$ (where $s(t) = \Phi(\sqrt{t})$ and
$f(t) = s'(t)^2 - s(t) s''(t)$ for Csordas' Riemann theta kernel $\Phi$) via both complementary
proofs in the paper, entirely under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Module map

- `Papers.«arxiv-2608.19160».Defs`: Riemann theta kernel $\Phi$ linked to `riemannXiKernel` and
  `Real.jacobiTheta₃`, complex analytic extension $s(t) = \Phi(\sqrt{t})$, Laguerre expression $f$,
  curvature $\mathcal{C}$, and Proof I quantities $A_0, B_0, \mathcal{G}$.
- `Papers.«arxiv-2608.19160».IntervalCert`: certified scaled-interval arithmetic for $\pi$,
  exponentials, Horner evaluation, monotonicity enclosures, and 1D/2D adaptive bisection.
- `Papers.«arxiv-2608.19160».LocalCertificateCoeffs` and
  `Papers.«arxiv-2608.19160».LocalCertificate`: Section 3 polynomial recurrence, Cauchy tail
  estimate, and Proposition 3.1 ($\mathcal{C}(t) < -3613$ and $f(t) > 0$ on $0 \le t \le 0.022$).
- `Papers.«arxiv-2608.19160».DirectFirstTerm`, `DirectTailPoly`, `DirectTailBounds`,
  `DirectTail`, and `ProofOne`: Section 4 first-summand bounds, shifted-polynomial alternating
  tail bounds, perturbation propagation, and Proof I of Theorem 1.1.
- `Papers.«arxiv-2608.19160».ThetaElliptic`, `JacobiOrbit`, `EllipticConcavity`, and
  `EllipticRatio`: Section 5.1--5.2 theta--elliptic bridge, Jacobi's third-order ODE, Lemma 5.1,
  Definition 5.2, Proposition 5.3, elementary Riccati proof of strict log-concavity of $\rho$,
  Theorem 5.4, strict log-convexity of $\sigma$, and the invariant wedge.
- `Papers.«arxiv-2608.19160».ConeAlgebra`, `ConeBarrier`, `PostBarrier`, and `ProofTwo`:
  Sections 5.3--5.7 and Appendix A (clock-free hierarchy Lemma 5.5, quadratic cone shear,
  inward-normal derivative, compact all-contact cone barrier, finite and analytic post-barrier
  monotonicity Lemmas 5.6 and 5.7, anchor at $L = 0.80$, and Proof II of Theorem 1.1).

## Main declarations

- `Papers.«arxiv-2608.19160».csordas_dimitrov_conjecture`: Theorem 1.1
  (`deriv (deriv (fun x ↦ Real.log (laguerreF x))) t < 0` for all `t > 0`).
- `Papers.«arxiv-2608.19160».csordas_dimitrov_proofI`: Proof I (direct theta-series method).
- `Papers.«arxiv-2608.19160».csordas_dimitrov_proofII`: Proof II (Jacobi phase-space method).

## Source correspondence

- `csordas_dimitrov_arxiv.tex` (`arXiv:2608.19160`), Theorem 1.1
  (`\label{thm:main}`, `\eqref{eq:CD}`).
-/

public section

namespace Papers.arxiv_2608_19160

/-- Theorem 1.1 (Csordas--Dimitrov conjecture): for Csordas' Riemann theta kernel `Φ`,
`s(t) = Φ(√t)`, and the first Laguerre expression `f(t) = s'(t)^2 - s(t) s''(t)`, the function
`log f` is strictly concave on `(0, ∞)` with `(log f)''(t) < 0` for every `t > 0`. Both
`csordas_dimitrov_proofI` (direct theta series) and `csordas_dimitrov_proofII` (Jacobi phase
space) establish this unconditionally under standard Lean axioms. -/
theorem csordas_dimitrov_conjecture {t : ℝ} (ht : 0 < t) :
    deriv (deriv (fun x ↦ Real.log (laguerreF x))) t < 0 :=
  csordas_dimitrov_proofII ht

end Papers.arxiv_2608_19160
