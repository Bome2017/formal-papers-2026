# Symplectic Neural Operators for Learning Infinite Dimensional Hamiltonian Systems (`arXiv:2605.15881v1`)

Lean 4 formalization of the mathematical theory of **Symplectic Neural Operators (SNOs)** on
infinite-dimensional Banach and Hilbert phase spaces, following `arXiv:2605.15881v1`
(`arXiv:2605.15881v1`).

## Formalization Notes

The notes below record one mathematical statement discrepancy encountered when formalizing
Yeang Makara, Yusuke Tanaka, Takashi Matsubara, and Takaharu Yaguchi, *"Symplectic Neural
Operators for Learning Infinite Dimensional Hamiltonian Systems"*, `arXiv:2605.15881v1`
(`template.tex`).

### 1. Theorem 4.8 (`\label{nsafno}`, `template.tex:801–815`; Appendix A.6 Step 3, `template.tex:1425–1456`): Gâteaux vs. Fréchet Differentiability of $\mathcal{G}_\theta$ on $L^2(\mathbb{T}^n; \mathbb{R}^d)$

- **Compiled source statement (`arXiv:2605.15881v1`, `template.tex:801–815`)**:
  Let $\mathbb{H}_d = L^2(\mathbb{T}^n; \mathbb{R}^d)$ and
  $\mathbb{H}_m = L^2(\mathbb{T}^n; \mathbb{R}^m)$, let $K : \mathbb{H}_d \to \mathbb{H}_m$ be an
  arbitrary bounded linear operator with adjoint $K^*$, and let
  $\Phi_\theta : \mathbb{R}^m \to \mathbb{R}$ be $C^2$ with
  $\sup_z \|D^2 \Phi_\theta(z)\|_{\mathrm{op}} < \infty$. For
  $\mathcal{E}_\theta(u) = \int_{\mathbb{T}^n} \Phi_\theta((Ku)(x))\,dx$, the statement asserts both
  that $\mathcal{E}_\theta$ is Fréchet differentiable with
  $\nabla \mathcal{E}_\theta(u) = K^*(\nabla \Phi_\theta(Ku))$, and that
  $\mathcal{G}_\theta := \nabla \mathcal{E}_\theta : \mathbb{H}_d \to \mathbb{H}_d$ is Fréchet
  differentiable on $\mathbb{H}_d$ with derivative
  $D\mathcal{G}_\theta(u)h = K^*(D^2\Phi_\theta(Ku)\,(Kh)) = (K^* M_{H_\theta(u)} K)h$.
- **Note**:
  1. The first conclusion ($\mathcal{E}_\theta$ is Fréchet differentiable everywhere on
     $\mathbb{H}_d$ with $\nabla \mathcal{E}_\theta(u) = K^*(\nabla \Phi_\theta(Ku))$) and Step 4
     ($K^* M_{H_\theta(u)} K$ is a bounded self-adjoint operator on $\mathbb{H}_d$ for every
     $u \in \mathbb{H}_d$) hold unconditionally for every bounded linear operator
     $K : \mathbb{H}_d \to \mathbb{H}_m$.
  2. In Step 3 of the proof (`template.tex:1441–1445`), dominated convergence in $(x, t)$ yields
     directional (**Gâteaux**) differentiability of the Nemytskii map
     $F(v)(x) = \nabla \Phi_\theta(v(x))$ along fixed directions $t \mapsto v + t w$ as $t \to 0$,
     rather than uniform $o(\|w\|_{L^2})$ **Fréchet** differentiability as $\|w\|_{L^2} \to 0$.
     On $L^2(\mathbb{T}^n; \mathbb{R}^m)$, a nonlinear Nemytskii superposition operator with
     non-constant $D^2 \Phi_\theta$ fails to be Fréchet differentiable when $K$ does not control
     pointwise amplitudes (for instance $K = \mathrm{Id}$), because localized perturbations of large
     pointwise amplitude on sets of measure $\delta \to 0$ have $L^2$ norm $O(\sqrt{\delta}) \to 0$
     while producing an $\Omega(\sqrt{\delta})$ remainder in $L^2$.
- **Compiling Lean counterexample on genuine canonical carriers**:
  In `Papers/arxiv_2605_15881/GradientNeuralFunctional.lean`, on the canonical torus Hilbert space
  $\mathbb{H}_1 = L^2(\mathbb{T}^1; \mathbb{R}^1)$ (`Papers.arxiv_2605_15881.TorusL2Real 1 1`
  over `UnitAddTorus (Fin 1)` with Haar probability measure `volume`), taking the bounded linear
  identity operator $K = \mathrm{Id}$ and smooth scalar potential
  $\Phi_\theta(z) = \cos(z_0)$ (`Papers.arxiv_2605_15881.cosPotential`, satisfying
  `contDiff_cosPotential : ContDiff ℝ 2 cosPotential` and
  `bddAbove_hessian_cosPotential : BddAbove (Set.range fun z ↦ ‖fderiv ℝ (gradient cosPotential) z‖)`),
  theorem `Papers.arxiv_2605_15881.not_differentiableAt_neuralGradientOperator_cosPotential`
  proves `¬DifferentiableAt ℝ (neuralGradientOperator (ContinuousLinearMap.id ℝ (TorusL2Real 1 1)) cosPotential contDiff_cosPotential bddAbove_hessian_cosPotential) 0`
  using indicator perturbations of amplitude $\pi$ on shrinking arcs of Haar measure
  $1/(k+2) \to 0$.
- **Sharp formalized statements (`Papers/arxiv_2605_15881/GradientNeuralFunctional.lean`)**:
  - For **arbitrary** bounded linear $K : \mathbb{H}_d \to \mathbb{H}_m$:
    - `hasFDerivAt_neuralEnergyFunctional` and `gradient_neuralEnergyFunctional` prove full Fréchet
      differentiability of $\mathcal{E}_\theta$ and $\nabla \mathcal{E}_\theta(u) = K^*(\nabla \Phi_\theta(Ku))$;
    - `adjoint_neuralLinearizationCLM` and `isSelfAdjoint_neuralLinearizationCLM` prove bounded
      self-adjointness of $K^* M_{H_\theta(u)} K$ on $\mathbb{H}_d$;
    - `hasLineDerivAt_neuralGradientOperator` proves Gâteaux (directional) differentiability of
      $\mathcal{G}_\theta$ at every $u \in \mathbb{H}_d$ along every $h \in \mathbb{H}_d$ with
      directional derivative $K^* M_{H_\theta(u)}(Kh)$.
  - Under the **$L^2 \to L^\infty$ smoothing bound**
    `∃ C ≥ 0, ∀ h, ∀ᵐ x ∂volume, ‖K h x‖ ≤ C * ‖h‖` — which holds unconditionally for every
    finite-mode Fourier neural operator `realFiniteModeFNOCLM` as used in practice
    (`exists_ae_norm_realFiniteModeFNOCLM_le` in `Papers/arxiv_2605_15881/SelfAdjointFNO.lean`) —
    `hasFDerivAt_neuralGradientOperator_of_ae_norm_le`,
    `contDiff_one_neuralGradientOperator_of_ae_norm_le`, and
    `contDiff_two_neuralEnergyFunctional_of_ae_norm_le` (together with their unconditional
    finite-mode specializations `hasFDerivAt_neuralGradientOperator_realFiniteModeFNO`,
    `contDiff_one_neuralGradientOperator_realFiniteModeFNO`, and
    `contDiff_two_neuralEnergyFunctional_realFiniteModeFNO`) establish full Fréchet
    differentiability and $C^1$ regularity of $\mathcal{G}_\theta$ and $C^2$ regularity of
    $\mathcal{E}_\theta$ on $\mathbb{H}_d$.

## Source & Attribution

- **Title**: *Symplectic Neural Operators for Learning Infinite Dimensional Hamiltonian Systems*
- **Author(s)**: Yeang Makara, Yusuke Tanaka, Takashi Matsubara, Takaharu Yaguchi
- **Copyright**: Copyright © 2026 Yeang Makara, Yusuke Tanaka, Takashi Matsubara, Takaharu Yaguchi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.15881 (`arXiv:2605.15881v1`, formalized version `arXiv:2605.15881v1`); arXiv math.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All formalized definitions, lemmas, propositions, and theorems in both `Papers/arxiv_2605_15881/`
and the reusable symplectic geometry modules in `PaperLib/Geometry/Symplectic/` are proved under
**standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no custom or external
pillar axioms.

- **Sections 2–4 and Appendix A (complete mathematical theory)**:
  Every numbered definition, remark, proposition, lemma, and theorem in Sections 2–4 and Appendix A
  of `arXiv:2605.15881v1` (`template.tex`) is formalized on canonical infinite-dimensional Banach
  manifold, Hilbert phase space, and torus $L^2(\mathbb{T}^n)$ / $\ell^2(\mathbb{Z}^n)$ carriers,
  including a self-contained proof of Weinstein's infinite-dimensional Strong Darboux theorem on
  Banach manifolds via retracted Banach ODE flows and Moser's deformation method.
- **Explicit hypotheses in modified-Hamiltonian backward error analysis (Section 4.5 & Appendix A.7)**:
  Matching the paper's explicit formulation in Theorem 4.10
  and Section 6 (`Limitations and Future Work`), the Hamiltonian perturbation factorization
  $S_\varepsilon = \Phi_{K_\varepsilon}^1 \circ \Phi_H^\tau$ and controlled order-$m$
  Baker–Campbell–Hausdorff Lie expansion on the rollout region $\mathcal{K} \subset \mathcal{U}$ are
  represented directly as theorem hypotheses, while the Lie-algebraic closure constructing the
  modified Hamiltonian $\widetilde H_{\varepsilon,m}$ from nested Hamiltonian Lie-derivative
  commutators (`LieCommExpr`) and exact conservation of $\widetilde H_{\varepsilon,m}$ along its
  Hamiltonian flow are proved unconditionally, and joint satisfiability of all hypotheses is proved
  on an explicit non-commuting infinite-dimensional harmonic-oscillator and shear system on
  $L^2(\mathbb{T}^1; \mathbb{R}^1) \oplus_2 L^2(\mathbb{T}^1; \mathbb{R}^1)$.
- **Nemytskii Fréchet regularity in Theorem 4.8**:
  For arbitrary bounded linear $K : L^2(\mathbb{T}^n; \mathbb{R}^d) \to L^2(\mathbb{T}^n; \mathbb{R}^m)$,
  we prove unconditional Fréchet differentiability of $\mathcal{E}_\theta$, bounded self-adjointness
  of $K^* M_{H_\theta(u)} K$, and Gâteaux (directional) differentiability of
  $\mathcal{G}_\theta = \nabla \mathcal{E}_\theta$, exhibit a compiling counterexample to full
  Fréchet differentiability when $K = \mathrm{Id}$ and $\Phi_\theta(z) = \cos(z_0)$, and prove full
  Fréchet differentiability and $C^1$/$C^2$ regularity under $L^2 \to L^\infty$ smoothing of $K$
  (discharged unconditionally for finite-mode SAFNOs); see `## Formalization Notes`.
- **Empirical sections omitted**:
  Section 5 (`Experimental Result`) and Appendix B (`More detail of experiment`) report numerical
  rollout benchmarks on finite-difference discretizations of four PDEs and contain no mathematical
  theorems, propositions, or lemmas.

## Section-to-Module Mapping

### Reusable Banach & Hilbert Symplectic Geometry (`PaperLib/Geometry/Symplectic/`)

| Module | Mathematical Content |
|:--- |:--- |
| `PaperLib/Geometry/Symplectic/StrongSymplectic.lean` | Strong vs. weak nondegeneracy and symplecticity on Banach manifolds, finite-dimensional equivalence, contraction isomorphism $\mathfrak{X}(M) \simeq \Omega^1(M)$, Banach Poisson/Jacobi/Lie-derivative commutator calculus, energy conservation and symplecticity of Banach Hamiltonian flows, and $C^n$ symplectomorphism subgroups |
| `PaperLib/Geometry/Symplectic/HilbertPhaseSpace.lean` | Riesz-induced Hilbert symplectic two-forms $\omega_J(u,v) = \langle Ju, v \rangle$, Hilbert-gradient Hamiltonian vector fields $X_H = J^{-1}\nabla H$ and Poisson brackets, self-adjointness of Fréchet Hessians of $C^2$ functionals, canonical Hilbert phase space $H \oplus_2 H$, Hilbert adjoint characterization of $C^n$ symplectomorphisms, and weak-not-strong symplectic counterexample on $\ell^2(\mathbb{N}, \mathbb{R}) \oplus_2 \ell^2(\mathbb{N}, \mathbb{R})$ |
| `PaperLib/Geometry/Symplectic/StrongDarboux.lean` | Local smooth flows near rest points on Banach spaces, Banach Moser deformation lemma, flat strong Darboux theorem, and Weinstein's strong Darboux chart theorem on Banach manifolds |

### Paper Formalization (`Papers/arxiv_2605_15881/`, `namespace Papers.arxiv_2605_15881`)

| Source Section (`template.tex`) | Module | Main Formalized Results |
|:--- |:--- |:--- |
| §2 (`subsec:inf-dim-symplectic`, `subsec:inf-dim-ham-vectorfield`, `subsec:darboux-inf-dim`), §3 (`sec:learn-discrete-flow`), §4.1 (`subsec:symplectic-operators`), App. A.1–A.3 | `Papers/arxiv_2605_15881/SymplecticOperators.lean` | Definitions 2.1–2.3, Remark 2.4 (`rem:frechet-gradient-hessian`), Proposition 2.5 (energy conservation), Proposition 2.6 (flow symplecticity), Theorem 2.7 (Strong Darboux), rollout & empirical Hilbert risk, Definition 4.1 ($\mathrm{Sp}(\mathbb{P}, J)$), Proposition 4.2 (`prop:composition-sympl`), Proposition 4.3 (`prop:linear-shear`), Definition 4.4 ($C^1$ symplectomorphisms), Proposition 4.5 (`prop:nonlinear-shear`) |
| §4.2 (`Self-adjoint Fourier Neural Operators`), App. A.4 | `Papers/arxiv_2605_15881/TorusFourier.lean` | Theorem 4.6 (`uf`): unitary vector-valued Fourier transform $\mathcal{F} : L^2(\mathbb{T}^n; \mathbb{C}^m) \simeq_{\mathbb{C}} \ell^2(\mathbb{Z}^n; \mathbb{C}^m)$, integral formula, Parseval/Plancherel identities, $L^2$ Fourier series inversion, and $\mathcal{F}^{-1} = \mathcal{F}^*$; real cosine mode analysis/synthesis |
| §4.2 (`Self-adjoint Fourier Neural Operators`), App. A.5 | `Papers/arxiv_2605_15881/SelfAdjointFNO.lean` | Theorem 4.7 (`safno`): pointwise lifting and bounded frequency multipliers, $L$-layer linear SAFNO hidden recursion and self-adjointness under $W_k = W_{L-1-k}^*$ and $R_k(\xi) = R_{L-1-k}(\xi)^*$, non-self-adjoint-layer witness, and real finite-mode SAFNO $L^2 \to L^\infty$ smoothing |
| §4.3 (`Gradient Neural Functional`), App. A.6 | `Papers/arxiv_2605_15881/GradientNeuralFunctional.lean` | Theorem 4.8 (`nsafno`): unconditional Fréchet differentiability and gradient formula $\nabla\mathcal{E}_\theta(u) = K^*(\nabla\Phi_\theta(Ku))$, self-adjointness of $K^* M_{H_\theta(u)} K$, Gâteaux differentiability of $\mathcal{G}_\theta$, counterexample on $L^2(\mathbb{T}^1; \mathbb{R}^1)$ for $K = \mathrm{Id}$ and $\Phi_\theta(z) = \cos(z_0)$, and sharp $L^2 \to L^\infty$ smoothing $C^1$/$C^2$ Fréchet repair |
| §4.4 (`subsec:arch-sympno`) | `Papers/arxiv_2605_15881/SymplecticNeuralOperator.lean` | Definition 4.9 (`def:sympno`): upper/lower gradient shear blocks $\mathcal{T}^{\mathrm{up}}_\theta, \mathcal{T}^{\mathrm{low}}_\vartheta$, $L$-layer alternating $\mathrm{SNO}_\Theta$, structure-preserving $C^1$ symplectomorphism and rollout theorems, finite-mode torus SNO specialization, and concrete non-identity infinite-dimensional torus SNO witness |
| §4.5 (`Long-time Stability`), App. A.7 | `Papers/arxiv_2605_15881/BCHModifiedHamiltonian.lean`, `Papers/arxiv_2605_15881/ModifiedHamiltonian.lean` | Lemma A.1 (`lem1`: $[\mathcal{L}_F, \mathcal{L}_G] = \mathcal{L}_{\{G,F\}}$), formal BCH commutator expressions (`LieCommExpr`) and Lemma A.2 (`lem2`), Theorem 4.10 (`thm:sno_modified_hamiltonian`: modified-Hamiltonian drift $O(n\varepsilon^{m+1})$ and $O(\varepsilon)$ energy stability for $0 \le n \le c\varepsilon^{-m}$), and infinite-dimensional non-commuting torus rollout witness |
