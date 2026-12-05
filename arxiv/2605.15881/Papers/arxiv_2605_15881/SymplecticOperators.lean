module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yeang Makara, Yusuke Tanaka, Takashi
   Matsubara, Takaharu Yaguchi, "Symplectic Neural Operators for Learning Infinite Dimensional
   Hamiltonian Systems", arXiv:2605.15881 (v1), https://arxiv.org/abs/2605.15881v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Symplectic.HilbertPhaseSpace
public import PaperLib.Geometry.Symplectic.StrongDarboux
public import PaperLib.Geometry.Symplectic.StrongSymplectic
public import TauCeti.Analysis.Calculus.Gradient

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Infinite-Dimensional Hamiltonian Systems and Symplectic Shear Operators

This module formalizes infinite-dimensional symplectic geometry, discrete flow learning, and
linear and nonlinear symplectic shear operators on Hilbert phase spaces, under standard Lean
axioms:

1. **Infinite-dimensional Hamiltonian dynamics**: weak vs strong symplecticity on Banach
   manifolds, finite-dimensional coincidence and `ℓ²(ℕ) ⊕₂ ℓ²(ℕ)` separation, Riesz factorization,
   unique strong Hamiltonian vector fields, Hilbert-gradient equations and Fréchet Hessian
   self-adjointness, energy conservation, Banach flow symplecticity, and strong Darboux charts.
2. **Discrete-time flow learning**: $n$-step `rollout` and `empiricalHilbertRisk`.
3. **Symplectic operators**: `linearSymplecticSubgroup J` ($\mathrm{Sp}(\mathbb{P}, J)$) with
   $S^* J S = J$ and explicit closure under composition and inversion; bounded linear shears
   `linearLowerShear` and `linearUpperShear` with block adjoints and sharp self-adjointness
   equivalences; $C^1$ symplectomorphisms; and $C^1$-map and $C^2$-potential nonlinear shears.

## Main declarations

* `Papers.arxiv_2605_15881.weak_iff_strong_symplectic_finiteDim`,
  `exists_weak_not_strong_hilbertSymplecticForm`, `existsUnique_hamiltonianVectorField_strong`,
  `hilbert_hamiltonianVectorField_eq`, `adjoint_fderiv_gradient_eq_self`, `energy_conservation`,
  `hamiltonianFlow_symplectic_local`, `strong_darboux_banach`, `rollout`, `empiricalHilbertRisk`.
* `Papers.arxiv_2605_15881.IsLinearSymplectic`, `isLinearSymplectic_iff_adjoint_comp`,
  `linearSymplecticSubgroup`, `linearLowerShear`, `linearUpperShear`,
  `isLinearSymplectic_linearLowerShear_iff`, `isLinearSymplectic_linearUpperShear_iff`.
* `Papers.arxiv_2605_15881.nonlinearLowerShearOfMap`, `nonlinearUpperShearOfMap`,
  `nonlinearLowerShear`, `nonlinearUpperShear`, `isSymplectomorphism_nonlinearLowerShear`,
  `isSymplectomorphism_nonlinearUpperShear`,
  `isSymplectomorphism_nonlinearLowerShear_of_contDiff`,
  `isSymplectomorphism_nonlinearUpperShear_of_contDiff`.

## Source correspondence

* `arXiv:2605.15881v1`, Section 2 (`\label{sec:inf-dim-hamiltonian}`, `template.tex`
  lines 297–444):
  `strong_implies_weak_symplectic`, `weak_iff_strong_symplectic_finiteDim`,
  `exists_weak_not_strong_hilbertSymplecticForm`, `hilbertSymplecticForm_flat_eq_riesz_comp`,
  `hilbertSymplecticForm_isStronglySymplectic`, `canonicalHilbertPhaseJ_apply`,
  `canonicalHilbertPhaseForm_eval₂`, `existsUnique_hamiltonianVectorField_strong`,
  `hilbert_hamiltonianVectorField_eq`, `adjoint_fderiv_gradient_eq_self`, `energy_conservation`,
  `hamiltonianFlow_symplectic_local`, `hamiltonianFlow_symplectic_global`,
  `strong_darboux_banach`.
* `arXiv:2605.15881v1`, Section 3 (`\label{sec:learn-discrete-flow}`, `template.tex`
  lines 446–515):
  `rollout`, `empiricalHilbertRisk`.
* `arXiv:2605.15881v1`, Section 4.1 (`\label{subsec:symplectic-operators}`, lines 518–600) and
  Appendix A.1–A.3 (lines 1080–1148): `IsLinearSymplectic`, `isLinearSymplectic_iff_adjoint_comp`,
  `linearSymplecticSubgroup`, `IsLinearSymplectic.comp`,
  `IsLinearSymplectic.symm`, `linearLowerShear`, `linearUpperShear`,
  `isLinearSymplectic_linearLowerShear`,
  `isLinearSymplectic_linearUpperShear`, `isSymplectomorphism_c1_iff_eval₂_mfderiv`,
  `isSymplectomorphism_c1_hilbert_iff`, `nonlinearLowerShearOfMap`, `nonlinearUpperShearOfMap`,
  `nonlinearLowerShear`, `nonlinearUpperShear`, `isSymplectomorphism_nonlinearLowerShear`,
  `isSymplectomorphism_nonlinearUpperShear`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2605_15881

open TauCeti SymplecticGeometry Bundle Finset
open scoped ContDiff InnerProductSpace Manifold Topology

/-! ### 1. Infinite-Dimensional Hamiltonian Systems -/

section BanachAndHilbertSymplectic
variable {E Mdl M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace Mdl]
  {I : ModelWithCorners ℝ E Mdl} [TopologicalSpace M] [ChartedSpace Mdl M] [IsManifold I ∞ M]

/-- Strong nondegeneracy of a smooth two-form on a Banach manifold implies weak nondegeneracy. -/
theorem strong_implies_weak_nondegenerate {σ : SmoothTwoForm I M}
    (hσ : σ.IsStronglyNondegenerate) : σ.IsNondegenerate := hσ.isNondegenerate

/-- Strong symplecticity of a smooth two-form on a Banach manifold implies weak symplecticity. -/
theorem strong_implies_weak_symplectic {σ : SmoothTwoForm I M}
    (hσ : σ.IsStronglySymplectic) : σ.IsSymplectic := hσ.isSymplectic

/-- In finite dimensions, weak and strong nondegeneracy of a smooth two-form coincide. -/
theorem weak_iff_strong_nondegenerate_finiteDim [FiniteDimensional ℝ E] (σ : SmoothTwoForm I M) :
    σ.IsNondegenerate ↔ σ.IsStronglyNondegenerate :=
  σ.isStronglyNondegenerate_iff_isNondegenerate.symm

/-- In finite dimensions, weak and strong symplecticity of a smooth two-form coincide. -/
theorem weak_iff_strong_symplectic_finiteDim [FiniteDimensional ℝ E] (σ : SmoothTwoForm I M) :
    σ.IsSymplectic ↔ σ.IsStronglySymplectic :=
  σ.isStronglySymplectic_iff_isSymplectic.symm

/-- On $\ell^2(\mathbb{N}) \oplus_2 \ell^2(\mathbb{N})$, there exists a weakly symplectic two-form
that is neither strongly nondegenerate nor strongly symplectic. -/
theorem exists_weak_not_strong_hilbertSymplecticForm :
    ∃ σ : SmoothTwoForm 𝓘(ℝ, CanonicalPhaseSpace (lp (fun _ : ℕ ↦ ℝ) 2))
        (CanonicalPhaseSpace (lp (fun _ : ℕ ↦ ℝ) 2)),
      σ.IsSymplectic ∧ ¬σ.IsStronglyNondegenerate ∧ ¬σ.IsStronglySymplectic :=
  ⟨ell2WeakSmoothTwoForm, isSymplectic_ell2WeakSmoothTwoForm,
    not_isStronglyNondegenerate_ell2WeakSmoothTwoForm,
    not_isStronglySymplectic_ell2WeakSmoothTwoForm⟩

/-- On strongly nondegenerate $(M, \sigma)$, every $H : M \to \mathbb{R}$ admits a unique $X_H$
satisfying $\iota_{X_H}\sigma = dH$. -/
theorem existsUnique_hamiltonianVectorField_strong {σ : SmoothTwoForm I M}
    (hσ : σ.IsStronglyNondegenerate) (H : M → ℝ) :
    ∃! X : (x : M) → TangentSpace I x, σ.IsHamiltonianVectorField H X :=
  ⟨σ.hamiltonianVectorField H, hσ.isHamiltonianVectorField_hamiltonianVectorField H,
    fun _ hX ↦ hσ.isHamiltonianVectorField_iff_eq.mp hX⟩

/-- **Energy conservation**: if $\dot u = X(u)$ on preconnected $s \subseteq \mathbb{R}$ for any
two-form $\sigma$ (weak or strong) with $\iota_X\sigma = dH$ and $H$ is differentiable along $u$,
then $H(u(t))$ is constant on $s$. -/
theorem energy_conservation {σ : SmoothTwoForm I M} {H : M → ℝ}
    {X : (x : M) → TangentSpace I x} (hX : σ.IsHamiltonianVectorField H X) {u : ℝ → M}
    {s : Set ℝ} (hs : IsPreconnected s) (hu : IsMIntegralCurveOn u X s)
    (hH : ∀ t ∈ s, MDifferentiableAt I 𝓘(ℝ) H (u t)) {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    H (u t) = H (u t₀) :=
  hX.apply_eq_of_isMIntegralCurveOn hs hu hH ht₀ ht

/-- **Energy conservation on a strong symplectic manifold** along any integral curve $u$ of
`σ.hamiltonianVectorField H` on a preconnected interval $s \subseteq \mathbb{R}$. -/
theorem energy_conservation_strong {σ : SmoothTwoForm I M} (hσ : σ.IsStronglyNondegenerate)
    {H : M → ℝ} {u : ℝ → M} {s : Set ℝ} (hs : IsPreconnected s)
    (hu : IsMIntegralCurveOn u (σ.hamiltonianVectorField H) s)
    (hH : ∀ t ∈ s, MDifferentiableAt I 𝓘(ℝ) H (u t)) {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    H (u t) = H (u t₀) :=
  hσ.apply_eq_of_isMIntegralCurveOn hs hu hH ht₀ ht

/-- **Local symplecticity of Banach Hamiltonian flows**: on boundaryless $(M, \sigma)$ with closed
$\sigma$, any $C^2$ local flow $\Phi$ of a differentiable Hamiltonian field $X$ for $H \in C^2$ on
open $D \subseteq \mathbb{R} \times M$ satisfies $((\Phi^t)^*\sigma)_x = \sigma_x$ on preconnected
$J \ni 0$ with $J \times \{x\} \subseteq D$. -/
theorem hamiltonianFlow_symplectic_local [I.Boundaryless] {σ : SmoothTwoForm I M}
    (hσ : σ.IsClosed) {H : M → ℝ} {X : (x : M) → TangentSpace I x} {Φ : ℝ → M → M}
    {D : Set (ℝ × M)} {J : Set ℝ} {x : M} (hH : ContMDiff I 𝓘(ℝ) 2 H)
    (hX : σ.IsHamiltonianVectorField H X)
    (hXd : MDifferentiable I I.tangent (fun y ↦ (X y : TangentBundle I M))) (hD : IsOpen D)
    (hΦ_zero : ∀ z, (0, z) ∈ D → Φ 0 z = z)
    (hΦ_smooth : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I 2 (Function.uncurry Φ) D)
    (hΦ_semiflow : ∀ s z, (s, z) ∈ D → (0, Φ s z) ∈ D ∧
      ∀ᶠ u in 𝓝 s, (fun y ↦ Φ u y) =ᶠ[𝓝 z] fun y ↦ Φ (u - s) (Φ s y))
    (hΦ_vel : ∀ t z, (t, z) ∈ D → HasMFDerivAt 𝓘(ℝ, ℝ) I (fun u ↦ Φ u z) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (X (Φ t z))))
    (hJ : IsPreconnected J) (hJ0 : (0 : ℝ) ∈ J) (hJD : ∀ t ∈ J, (t, x) ∈ D) {t : ℝ} (ht : t ∈ J) :
    TauCeti.mpullback I I (Φ t) σ.1 x = σ.1 x :=
  σ.mpullback_eq_of_isHamiltonianVectorField_localFlow hσ hH hX hXd hD hΦ_zero hΦ_smooth
    hΦ_semiflow hΦ_vel hJ hJ0 hJD ht

/-- **Global symplecticity of Banach Hamiltonian flows**: on boundaryless $(M, \sigma)$ with
closed $\sigma$, any jointly $C^2$ global flow $\Phi$ of a differentiable Hamiltonian field $X$
for $H \in C^2$ satisfies $(\Phi^t)^*\sigma = \sigma$ for all $t \in \mathbb{R}$. -/
theorem hamiltonianFlow_symplectic_global [I.Boundaryless] {σ : SmoothTwoForm I M}
    (hσ : σ.IsClosed) {H : M → ℝ} {X : (x : M) → TangentSpace I x} {Φ : ℝ → M → M}
    (hH : ContMDiff I 𝓘(ℝ) 2 H) (hX : σ.IsHamiltonianVectorField H X)
    (hXd : MDifferentiable I I.tangent (fun y ↦ (X y : TangentBundle I M)))
    (hΦ_zero : ∀ x, Φ 0 x = x) (hΦ_add : ∀ t s x, Φ (t + s) x = Φ t (Φ s x))
    (hΦ_smooth : ContMDiff (𝓘(ℝ, ℝ).prod I) I 2 (Function.uncurry Φ))
    (hΦ_vel : ∀ t x, HasMFDerivAt 𝓘(ℝ, ℝ) I (fun u ↦ Φ u x) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (X (Φ t x)))) (t : ℝ) :
    TauCeti.mpullback I I (Φ t) σ.1 = σ.1 :=
  σ.mpullback_eq_of_isHamiltonianVectorField_flow hσ hH hX hXd hΦ_zero hΦ_add hΦ_smooth hΦ_vel t

/-- **Local symplecticity of the canonical Hamiltonian flow** on boundaryless strong symplectic
$(M, \sigma)$ for $H \in C^2$. -/
theorem hamiltonianFlow_symplectic_strong_local [CompleteSpace E] [I.Boundaryless]
    {σ : SmoothTwoForm I M} (hσ : σ.IsStronglySymplectic) {H : M → ℝ} {Φ : ℝ → M → M}
    {D : Set (ℝ × M)} {J : Set ℝ} {x : M} (hH : ContMDiff I 𝓘(ℝ) 2 H) (hD : IsOpen D)
    (hΦ_zero : ∀ z, (0, z) ∈ D → Φ 0 z = z)
    (hΦ_smooth : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I 2 (Function.uncurry Φ) D)
    (hΦ_semiflow : ∀ s z, (s, z) ∈ D → (0, Φ s z) ∈ D ∧
      ∀ᶠ u in 𝓝 s, (fun y ↦ Φ u y) =ᶠ[𝓝 z] fun y ↦ Φ (u - s) (Φ s y))
    (hΦ_vel : ∀ t z, (t, z) ∈ D → HasMFDerivAt 𝓘(ℝ, ℝ) I (fun u ↦ Φ u z) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (σ.hamiltonianVectorField H (Φ t z))))
    (hJ : IsPreconnected J) (hJ0 : (0 : ℝ) ∈ J) (hJD : ∀ t ∈ J, (t, x) ∈ D) {t : ℝ} (ht : t ∈ J) :
    TauCeti.mpullback I I (Φ t) σ.1 x = σ.1 x :=
  hσ.isStronglyNondegenerate.mpullback_eq_of_hamiltonianVectorField_localFlow hσ.isClosed hH hD
    hΦ_zero hΦ_smooth hΦ_semiflow hΦ_vel hJ hJ0 hJD ht

/-- **Global symplecticity of the canonical Hamiltonian flow** on boundaryless strong symplectic
$(M, \sigma)$ for $H \in C^2$. -/
theorem hamiltonianFlow_symplectic_strong_global [CompleteSpace E] [I.Boundaryless]
    {σ : SmoothTwoForm I M} (hσ : σ.IsStronglySymplectic) {H : M → ℝ} {Φ : ℝ → M → M}
    (hH : ContMDiff I 𝓘(ℝ) 2 H) (hΦ_zero : ∀ x, Φ 0 x = x)
    (hΦ_add : ∀ t s x, Φ (t + s) x = Φ t (Φ s x))
    (hΦ_smooth : ContMDiff (𝓘(ℝ, ℝ).prod I) I 2 (Function.uncurry Φ))
    (hΦ_vel : ∀ t x, HasMFDerivAt 𝓘(ℝ, ℝ) I (fun u ↦ Φ u x) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (σ.hamiltonianVectorField H (Φ t x)))) (t : ℝ) :
    TauCeti.mpullback I I (Φ t) σ.1 = σ.1 :=
  hσ.isStronglyNondegenerate.mpullback_eq_of_hamiltonianVectorField_flow hσ.isClosed hH hΦ_zero
    hΦ_add hΦ_smooth hΦ_vel t

/-- **Strong Darboux theorem on Banach manifolds**: around every $x$ of boundaryless strong
symplectic $(M, \sigma)$, a smooth chart centered at $x$ pulls $\sigma$ back from $\sigma_x$. -/
theorem strong_darboux_banach [CompleteSpace E] [BoundarylessManifold I M]
    {σ : SmoothTwoForm I M} (hσ : σ.IsStronglySymplectic) (x : M) :
    ∃ chart : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞,
      x ∈ chart.source ∧ chart x = 0 ∧ ∀ y ∈ chart.source, ∀ v w : TangentSpace I y,
        SmoothBundleForm.eval₂ σ y v w =
          SmoothBundleForm.eval₂ σ x (mvfderiv I chart y v) (mvfderiv I chart y w) :=
  SmoothTwoForm.exists_strongDarbouxChart hσ.isClosed (hσ.isStronglyNondegenerate x)

end BanachAndHilbertSymplectic

section HilbertSymplecticDetails
variable {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P]

/-- Pointwise evaluation $\omega_J(u, v) = \langle J u, v\rangle$ on a real Hilbert space $P$. -/
theorem hilbertSymplecticForm_eval₂ (J : P →L[ℝ] P) (hJ : ContinuousLinearMap.adjoint J = -J)
    (x u v : P) : SmoothBundleForm.eval₂ (hilbertSmoothTwoForm J hJ) x u v = ⟪J u, v⟫_ℝ :=
  eval₂_hilbertSmoothTwoForm J hJ x u v

/-- Riesz factorization $\omega_J^\flat = \mathcal{R} \circ J$ of the flat bundle map on $P$. -/
theorem hilbertSymplecticForm_flat_eq_riesz_comp (J : P →L[ℝ] P)
    (hJ : ContinuousLinearMap.adjoint J = -J) (x : P) :
    ((hilbertSmoothTwoForm J hJ).flat x : P →L[ℝ] P →L[ℝ] ℝ) =
      (InnerProductSpace.toDual ℝ P).toContinuousLinearEquiv.toContinuousLinearMap ∘L J :=
  flat_hilbertSmoothTwoForm J hJ x

/-- For skew-adjoint invertible $J : P \to P$, $\omega_J$ is strongly symplectic. -/
theorem hilbertSymplecticForm_isStronglySymplectic (J : P →L[ℝ] P)
    (hJ : ContinuousLinearMap.adjoint J = -J) (hJ_inv : J.IsInvertible) :
    (hilbertSmoothTwoForm J hJ).IsStronglySymplectic :=
  isStronglySymplectic_hilbertSmoothTwoForm J hJ hJ_inv

/-- Canonical complex structure $J(q, p) = (-p, q)$ on $H \oplus_2 H$. -/
theorem canonicalHilbertPhaseJ_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (q p : H) : canonicalPhaseJ H (WithLp.toLp 2 (q, p)) = WithLp.toLp 2 (-p, q) :=
  canonicalPhaseJ_apply H (WithLp.toLp 2 (q, p))

/-- Canonical symplectic form $\langle q, p'\rangle - \langle p, q'\rangle$ on $H \oplus_2 H$. -/
theorem canonicalHilbertPhaseForm_eval₂ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (x u v : CanonicalPhaseSpace H) :
    SmoothBundleForm.eval₂ (canonicalPhaseSmoothTwoForm H) x u v =
      ⟪u.ofLp.1, v.ofLp.2⟫_ℝ - ⟪u.ofLp.2, v.ofLp.1⟫_ℝ :=
  eval₂_canonicalPhaseSmoothTwoForm H x u v

/-- The canonical Hilbert phase space $(H \oplus_2 H, \omega)$ is strongly symplectic. -/
theorem canonicalHilbertPhaseForm_isStronglySymplectic (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] :
    (canonicalPhaseSmoothTwoForm H).IsStronglySymplectic :=
  isStronglySymplectic_canonicalPhaseSmoothTwoForm H

/-- Riesz representation $DH(u)[v] = \langle \nabla H(u), v\rangle$ of the Fréchet derivative. -/
theorem fderiv_real_apply_eq_inner_gradient {H : P → ℝ} {u : P} (hH : DifferentiableAt ℝ H u)
    (v : P) : fderiv ℝ H u v = ⟪gradient H u, v⟫_ℝ := by
  have hf := congrArg (fun φ : StrongDual ℝ P ↦ φ v) hH.hasGradientAt.hasFDerivAt.fderiv
  simp only [InnerProductSpace.toDual_apply_apply] at hf; exact hf

/-- On $(P, \omega_J)$ with skew-adjoint invertible $J$, $J X_H(u) = \nabla H(u)$. -/
theorem hilbert_apply_hamiltonianVectorField_eq_gradient (J : P →L[ℝ] P)
    (hJ : ContinuousLinearMap.adjoint J = -J) (hJ_inv : J.IsInvertible) {H : P → ℝ} {u : P}
    (hH : DifferentiableAt ℝ H u) :
    J ((hilbertSmoothTwoForm J hJ).hamiltonianVectorField H u) = gradient H u :=
  apply_hamiltonianVectorField_hilbertSmoothTwoForm J hJ hJ_inv hH

/-- On $(P, \omega_J)$ with skew-adjoint invertible $J$, $X_H(u) = J^{-1} \nabla H(u)$. -/
theorem hilbert_hamiltonianVectorField_eq (J : P →L[ℝ] P)
    (hJ : ContinuousLinearMap.adjoint J = -J) (hJ_inv : J.IsInvertible) {H : P → ℝ} {u : P}
    (hH : DifferentiableAt ℝ H u) :
    ((hilbertSmoothTwoForm J hJ).hamiltonianVectorField H u : P) = J.inverse (gradient H u) :=
  hamiltonianVectorField_hilbertSmoothTwoForm J hJ hJ_inv hH

/-- **Fréchet Hessian self-adjointness**: if $V : P \to \mathbb{R}$ is $C^2$ at $q$, its Hessian
$D(\nabla V)(q) : P \to P$ is bounded and self-adjoint. -/
theorem adjoint_fderiv_gradient_eq_self {V : P → ℝ} {q : P} (hV : ContDiffAt ℝ 2 V q) :
    ContinuousLinearMap.adjoint (fderiv ℝ (gradient V) q) = fderiv ℝ (gradient V) q :=
  isSelfAdjoint_fderiv_gradient hV

end HilbertSymplecticDetails

/-! ### 2. Discrete-Time Rollout and Empirical Hilbert Risk -/

section DiscreteFlowLearning

/-- Multi-step rollout $\hat u_n = \mathcal{N}^n(u_0)$ of a one-step flow operator. -/
def rollout {α : Type*} (N : α → α) (n : ℕ) (u₀ : α) : α := N^[n] u₀

theorem rollout_def {α : Type*} (N : α → α) (n : ℕ) (u₀ : α) : rollout N n u₀ = N^[n] u₀ := by rfl
@[simp] theorem rollout_zero {α : Type*} (N : α → α) (u₀ : α) : rollout N 0 u₀ = u₀ := by rfl
@[simp] theorem rollout_succ {α : Type*} (N : α → α) (n : ℕ) (u₀ : α) :
    rollout N (n + 1) u₀ = N (rollout N n u₀) := by exact Function.iterate_succ_apply' N n u₀
theorem rollout_add {α : Type*} (N : α → α) (m n : ℕ) (u₀ : α) :
    rollout N (m + n) u₀ = rollout N m (rollout N n u₀) := by
  exact Function.iterate_add_apply N m n u₀

/-- Empirical squared Hilbert-norm risk
$\frac{1}{N} \sum_{i=1}^N \|\mathcal{N}(u^{(i)}) - v^{(i)}\|_{\mathbb{P}}^2$ on $N$ pairs. -/
def empiricalHilbertRisk {P : Type*} [SeminormedAddCommGroup P] {N : ℕ}
    (model : P → P) (data : Fin N → P × P) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, ‖model (data i).1 - (data i).2‖ ^ 2

theorem empiricalHilbertRisk_def {P : Type*} [SeminormedAddCommGroup P] {N : ℕ}
    (model : P → P) (data : Fin N → P × P) :
    empiricalHilbertRisk model data =
      (N : ℝ)⁻¹ * ∑ i : Fin N, ‖model (data i).1 - (data i).2‖ ^ 2 := by rfl

/-- Empirical squared Hilbert risk is nonnegative. -/
theorem empiricalHilbertRisk_nonneg {P : Type*} [SeminormedAddCommGroup P] {N : ℕ}
    (model : P → P) (data : Fin N → P × P) : 0 ≤ empiricalHilbertRisk model data :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) (sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Empirical squared Hilbert risk vanishes when the model interpolates every training pair. -/
theorem empiricalHilbertRisk_eq_zero_of_interpolates {P : Type*} [SeminormedAddCommGroup P]
    {N : ℕ} (model : P → P) (data : Fin N → P × P)
    (h : ∀ i : Fin N, model (data i).1 = (data i).2) : empiricalHilbertRisk model data = 0 := by
  simp [empiricalHilbertRisk, h]

end DiscreteFlowLearning

/-! ### 3. Linear Symplectic Operators and Linear Shears -/

section LinearSymplecticOperators
variable {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P]

/-- A bounded invertible linear operator $S : P \simeq_L P$ is **linear symplectic** for
$J : P \to_L P$ if $\langle J(S u), S v\rangle = \langle J u, v\rangle$ for all $u, v \in P$. -/
def IsLinearSymplectic (J : P →L[ℝ] P) (S : P ≃L[ℝ] P) : Prop :=
  ∀ u v : P, ⟪J (S u), S v⟫_ℝ = ⟪J u, v⟫_ℝ

theorem isLinearSymplectic_def (J : P →L[ℝ] P) (S : P ≃L[ℝ] P) :
    IsLinearSymplectic J S = ∀ u v : P, ⟪J (S u), S v⟫_ℝ = ⟪J u, v⟫_ℝ := by rfl
@[simp] theorem isLinearSymplectic_iff (J : P →L[ℝ] P) (S : P ≃L[ℝ] P) :
    IsLinearSymplectic J S ↔ ∀ u v : P, ⟪J (S u), S v⟫_ℝ = ⟪J u, v⟫_ℝ := by rfl

/-- The identity bounded linear equivalence belongs to $\mathrm{Sp}(P, J)$. -/
theorem IsLinearSymplectic.refl (J : P →L[ℝ] P) :
    IsLinearSymplectic J (ContinuousLinearEquiv.refl ℝ P) := fun _ _ ↦ rfl

variable [CompleteSpace P]

/-- **Hilbert-adjoint characterization**: $S \in \mathrm{Sp}(P, J)$ iff $S^* J S = J$. -/
theorem isLinearSymplectic_iff_adjoint_comp (J : P →L[ℝ] P) (S : P ≃L[ℝ] P) :
    IsLinearSymplectic J S ↔ ContinuousLinearMap.adjoint S.toContinuousLinearMap ∘L J ∘L
      S.toContinuousLinearMap = J := by
  rw [isLinearSymplectic_iff]
  refine ⟨fun h ↦ ContinuousLinearMap.ext fun u ↦ ext_inner_right ℝ fun v ↦ ?_, fun h u v ↦ ?_⟩
  · simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left] using h u v
  · simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left] using
      congrArg (fun T : P →L[ℝ] P ↦ ⟪T u, v⟫_ℝ) h

/-- For skew-adjoint $J$, $S \in \mathrm{Sp}(P, J)$ iff `S.toDiffeomorph` preserves $\omega_J$. -/
theorem isLinearSymplectic_iff_isSymplectomorphism (J : P →L[ℝ] P)
    (hJ : ContinuousLinearMap.adjoint J = -J) (S : P ≃L[ℝ] P) :
    IsLinearSymplectic J S ↔ (hilbertSmoothTwoForm J hJ).IsSymplectomorphism S.toDiffeomorph := by
  rw [isLinearSymplectic_iff_adjoint_comp,
    isSymplectomorphism_toDiffeomorph_hilbertSmoothTwoForm_iff]

/-- **Closure under composition**: $(ST)^* J (ST) = T^* (S^* J S) T = J$. -/
theorem IsLinearSymplectic.comp {J : P →L[ℝ] P} {S T : P ≃L[ℝ] P}
    (hS : IsLinearSymplectic J S) (hT : IsLinearSymplectic J T) :
    IsLinearSymplectic J (T.trans S) := by
  rw [isLinearSymplectic_iff_adjoint_comp] at hS hT ⊢
  have hcoe : (T.trans S).toContinuousLinearMap =
      S.toContinuousLinearMap ∘L T.toContinuousLinearMap := rfl
  calc
    ContinuousLinearMap.adjoint (T.trans S).toContinuousLinearMap ∘L J ∘L
        (T.trans S).toContinuousLinearMap
      = (ContinuousLinearMap.adjoint T.toContinuousLinearMap ∘L
          ContinuousLinearMap.adjoint S.toContinuousLinearMap) ∘L J ∘L
          (S.toContinuousLinearMap ∘L T.toContinuousLinearMap) := by
        rw [hcoe, ContinuousLinearMap.adjoint_comp]
    _ = ContinuousLinearMap.adjoint T.toContinuousLinearMap ∘L
          (ContinuousLinearMap.adjoint S.toContinuousLinearMap ∘L J ∘L
            S.toContinuousLinearMap) ∘L T.toContinuousLinearMap := by
        ext x; simp [ContinuousLinearMap.comp_apply]
    _ = ContinuousLinearMap.adjoint T.toContinuousLinearMap ∘L J ∘L T.toContinuousLinearMap := by
        rw [hS]
    _ = J := hT

/-- **Closure under inversion**: $(S^{-1})^* J S^{-1} = (S^{-1})^* (S^* J S) S^{-1} = J$. -/
theorem IsLinearSymplectic.symm {J : P →L[ℝ] P} {S : P ≃L[ℝ] P} (hS : IsLinearSymplectic J S) :
    IsLinearSymplectic J S.symm := by
  rw [isLinearSymplectic_iff_adjoint_comp] at hS ⊢
  have hadj : ContinuousLinearMap.adjoint S.symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.adjoint S.toContinuousLinearMap = ContinuousLinearMap.id ℝ P := by
    rw [← ContinuousLinearMap.adjoint_comp, S.coe_comp_coe_symm, ContinuousLinearMap.adjoint_id]
  calc
    ContinuousLinearMap.adjoint S.symm.toContinuousLinearMap ∘L J ∘L S.symm.toContinuousLinearMap
      = ContinuousLinearMap.adjoint S.symm.toContinuousLinearMap ∘L
          (ContinuousLinearMap.adjoint S.toContinuousLinearMap ∘L J ∘L
            S.toContinuousLinearMap) ∘L S.symm.toContinuousLinearMap := by nth_rw 1 [← hS]
    _ = (ContinuousLinearMap.adjoint S.symm.toContinuousLinearMap ∘L
          ContinuousLinearMap.adjoint S.toContinuousLinearMap) ∘L J ∘L
          (S.toContinuousLinearMap ∘L S.symm.toContinuousLinearMap) := by
        ext x; simp [ContinuousLinearMap.comp_apply]
    _ = ContinuousLinearMap.id ℝ P ∘L J ∘L ContinuousLinearMap.id ℝ P := by
        rw [hadj, S.coe_comp_coe_symm]
    _ = J := by ext x; simp

/-- The **linear symplectic group** $\mathrm{Sp}(P, J)$ as a subgroup of $P \simeq_L P$. -/
def linearSymplecticSubgroup (J : P →L[ℝ] P) : Subgroup (P ≃L[ℝ] P) where
  carrier := {S | IsLinearSymplectic J S}
  one_mem' := IsLinearSymplectic.refl J
  mul_mem' hS hT := hS.comp hT
  inv_mem' hS := hS.symm

@[simp] theorem mem_linearSymplecticSubgroup_iff (J : P →L[ℝ] P) (S : P ≃L[ℝ] P) :
    S ∈ linearSymplecticSubgroup J ↔ IsLinearSymplectic J S := by rfl
end LinearSymplecticOperators

private def phaseFromProd (H : Type*) [SeminormedAddCommGroup H] [NormedSpace ℝ H] :
    (H × H) ≃L[ℝ] CanonicalPhaseSpace H := (WithLp.prodContinuousLinearEquiv 2 ℝ H H).symm

section LinearShearOperators
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private def linearLowerShearCLM (A : H →L[ℝ] H) :
    CanonicalPhaseSpace H →L[ℝ] CanonicalPhaseSpace H :=
  (phaseFromProd H).toContinuousLinearMap ∘L
    (WithLp.fstL 2 ℝ H H).prod (WithLp.sndL 2 ℝ H H + A ∘L WithLp.fstL 2 ℝ H H)

private def linearUpperShearCLM (B : H →L[ℝ] H) :
    CanonicalPhaseSpace H →L[ℝ] CanonicalPhaseSpace H :=
  (phaseFromProd H).toContinuousLinearMap ∘L
    (WithLp.fstL 2 ℝ H H + B ∘L WithLp.sndL 2 ℝ H H).prod (WithLp.sndL 2 ℝ H H)

/-- Bounded invertible **lower linear shear** $S_A(q, p) = (q, p + A q)$ with inverse $S_{-A}$. -/
def linearLowerShear (A : H →L[ℝ] H) : CanonicalPhaseSpace H ≃L[ℝ] CanonicalPhaseSpace H :=
  ContinuousLinearEquiv.equivOfInverse (linearLowerShearCLM A) (linearLowerShearCLM (-A))
    (fun u ↦ WithLp.ofLp_injective 2 <| Prod.ext rfl (by
      change u.ofLp.2 + A u.ofLp.1 + (-A) u.ofLp.1 = u.ofLp.2; simp))
    (fun u ↦ WithLp.ofLp_injective 2 <| Prod.ext rfl (by
      change u.ofLp.2 + (-A) u.ofLp.1 + A u.ofLp.1 = u.ofLp.2; simp))

@[simp] theorem linearLowerShear_apply (A : H →L[ℝ] H) (u : CanonicalPhaseSpace H) :
    linearLowerShear A u = WithLp.toLp 2 (u.ofLp.1, u.ofLp.2 + A u.ofLp.1) := by rfl
@[simp] theorem linearLowerShear_symm (A : H →L[ℝ] H) :
    (linearLowerShear A).symm = linearLowerShear (-A) := by ext u; rfl

/-- Bounded invertible **upper linear shear** $T_B(q, p) = (q + B p, p)$ with inverse $T_{-B}$. -/
def linearUpperShear (B : H →L[ℝ] H) : CanonicalPhaseSpace H ≃L[ℝ] CanonicalPhaseSpace H :=
  ContinuousLinearEquiv.equivOfInverse (linearUpperShearCLM B) (linearUpperShearCLM (-B))
    (fun u ↦ WithLp.ofLp_injective 2 <| Prod.ext (by
      change u.ofLp.1 + B u.ofLp.2 + (-B) u.ofLp.2 = u.ofLp.1; simp) rfl)
    (fun u ↦ WithLp.ofLp_injective 2 <| Prod.ext (by
      change u.ofLp.1 + (-B) u.ofLp.2 + B u.ofLp.2 = u.ofLp.1; simp) rfl)

@[simp] theorem linearUpperShear_apply (B : H →L[ℝ] H) (u : CanonicalPhaseSpace H) :
    linearUpperShear B u = WithLp.toLp 2 (u.ofLp.1 + B u.ofLp.2, u.ofLp.2) := by rfl
@[simp] theorem linearUpperShear_symm (B : H →L[ℝ] H) :
    (linearUpperShear B).symm = linearUpperShear (-B) := by ext u; rfl

/-- Hilbert block adjoint of the lower linear shear: $S_A^* = T_{A^*}$. -/
theorem adjoint_linearLowerShear [CompleteSpace H] (A : H →L[ℝ] H) :
    ContinuousLinearMap.adjoint (linearLowerShear A).toContinuousLinearMap =
      (linearUpperShear (ContinuousLinearMap.adjoint A)).toContinuousLinearMap := by
  rw [eq_comm, ContinuousLinearMap.eq_adjoint_iff]; intro u v
  change ⟪linearUpperShear (ContinuousLinearMap.adjoint A) u, v⟫_ℝ = ⟪u, linearLowerShear A v⟫_ℝ
  rw [linearUpperShear_apply, linearLowerShear_apply, WithLp.prod_inner_apply,
    WithLp.prod_inner_apply]
  simp only [inner_add_left, inner_add_right, ContinuousLinearMap.adjoint_inner_left]; ring

/-- Hilbert block adjoint of the upper linear shear: $T_B^* = S_{B^*}$. -/
theorem adjoint_linearUpperShear [CompleteSpace H] (B : H →L[ℝ] H) :
    ContinuousLinearMap.adjoint (linearUpperShear B).toContinuousLinearMap =
      (linearLowerShear (ContinuousLinearMap.adjoint B)).toContinuousLinearMap := by
  rw [eq_comm, ContinuousLinearMap.eq_adjoint_iff]; intro u v
  change ⟪linearLowerShear (ContinuousLinearMap.adjoint B) u, v⟫_ℝ = ⟪u, linearUpperShear B v⟫_ℝ
  rw [linearLowerShear_apply, linearUpperShear_apply, WithLp.prod_inner_apply,
    WithLp.prod_inner_apply]
  simp only [inner_add_left, inner_add_right, ContinuousLinearMap.adjoint_inner_left]; ring

private theorem adjoint_comp_J_comp_linearLowerShear_apply [CompleteSpace H] (A : H →L[ℝ] H)
    (u : CanonicalPhaseSpace H) :
    (ContinuousLinearMap.adjoint (linearLowerShear A).toContinuousLinearMap ∘L
        (canonicalPhaseJ H).toContinuousLinearEquiv.toContinuousLinearMap ∘L
        (linearLowerShear A).toContinuousLinearMap) u =
      WithLp.toLp 2 (-u.ofLp.2 + (ContinuousLinearMap.adjoint A u.ofLp.1 - A u.ofLp.1),
        u.ofLp.1) := by
  rw [adjoint_linearLowerShear]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, linearLowerShear_apply,
    canonicalPhaseJ_apply, linearUpperShear_apply, neg_add_rev]
  exact WithLp.ofLp_injective 2 <| Prod.ext (by abel_nf) rfl

private theorem adjoint_comp_J_comp_linearUpperShear_apply [CompleteSpace H] (B : H →L[ℝ] H)
    (u : CanonicalPhaseSpace H) :
    (ContinuousLinearMap.adjoint (linearUpperShear B).toContinuousLinearMap ∘L
        (canonicalPhaseJ H).toContinuousLinearEquiv.toContinuousLinearMap ∘L
        (linearUpperShear B).toContinuousLinearMap) u =
      WithLp.toLp 2 (-u.ofLp.2,
        u.ofLp.1 + (B u.ofLp.2 - ContinuousLinearMap.adjoint B u.ofLp.2)) := by
  rw [adjoint_linearUpperShear]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, linearUpperShear_apply,
    canonicalPhaseJ_apply, linearLowerShear_apply, map_neg]
  exact WithLp.ofLp_injective 2 <| Prod.ext rfl (by abel_nf)

/-- **Sharp characterization of linear lower-shear symplecticity**: $S_A \in \mathrm{Sp}$ iff
$A^* = A$. -/
theorem isLinearSymplectic_linearLowerShear_iff [CompleteSpace H] (A : H →L[ℝ] H) :
    IsLinearSymplectic (canonicalPhaseJ H).toContinuousLinearEquiv.toContinuousLinearMap
        (linearLowerShear A) ↔ ContinuousLinearMap.adjoint A = A := by
  rw [isLinearSymplectic_iff_adjoint_comp]
  refine ⟨fun h ↦ ContinuousLinearMap.ext fun q ↦ ?_, fun hA ↦ ?_⟩
  · have hq := congrArg (fun u : CanonicalPhaseSpace H ↦ u.ofLp.1)
      (congrArg (fun L : CanonicalPhaseSpace H →L[ℝ] CanonicalPhaseSpace H ↦
        L (WithLp.toLp 2 (q, 0))) h)
    rw [adjoint_comp_J_comp_linearLowerShear_apply] at hq
    change -(0 : H) + (ContinuousLinearMap.adjoint A q - A q) = -(0 : H) at hq
    simpa [sub_eq_zero] using hq
  · ext u; rw [adjoint_comp_J_comp_linearLowerShear_apply, hA, sub_self, add_zero]; rfl

/-- **Sharp characterization of linear upper-shear symplecticity**: $T_B \in \mathrm{Sp}$ iff
$B^* = B$. -/
theorem isLinearSymplectic_linearUpperShear_iff [CompleteSpace H] (B : H →L[ℝ] H) :
    IsLinearSymplectic (canonicalPhaseJ H).toContinuousLinearEquiv.toContinuousLinearMap
        (linearUpperShear B) ↔ ContinuousLinearMap.adjoint B = B := by
  rw [isLinearSymplectic_iff_adjoint_comp]
  refine ⟨fun h ↦ ContinuousLinearMap.ext fun p ↦ ?_, fun hB ↦ ?_⟩
  · have hp := congrArg (fun u : CanonicalPhaseSpace H ↦ u.ofLp.2)
      (congrArg (fun L : CanonicalPhaseSpace H →L[ℝ] CanonicalPhaseSpace H ↦
        L (WithLp.toLp 2 (0, p))) h)
    rw [adjoint_comp_J_comp_linearUpperShear_apply] at hp
    change (0 : H) + (B p - ContinuousLinearMap.adjoint B p) = (0 : H) at hp
    exact (sub_eq_zero.mp (by simpa using hp)).symm
  · ext u; rw [adjoint_comp_J_comp_linearUpperShear_apply, hB, sub_self, add_zero]; rfl

/-- **Symplecticity of lower linear shears**: if $A^* = A$, then $S_A \in \mathrm{Sp}$. -/
theorem isLinearSymplectic_linearLowerShear [CompleteSpace H] {A : H →L[ℝ] H}
    (hA : ContinuousLinearMap.adjoint A = A) :
    IsLinearSymplectic (canonicalPhaseJ H).toContinuousLinearEquiv.toContinuousLinearMap
      (linearLowerShear A) := (isLinearSymplectic_linearLowerShear_iff A).mpr hA

/-- **Symplecticity of upper linear shears**: if $B^* = B$, then $T_B \in \mathrm{Sp}$. -/
theorem isLinearSymplectic_linearUpperShear [CompleteSpace H] {B : H →L[ℝ] H}
    (hB : ContinuousLinearMap.adjoint B = B) :
    IsLinearSymplectic (canonicalPhaseJ H).toContinuousLinearEquiv.toContinuousLinearMap
      (linearUpperShear B) := (isLinearSymplectic_linearUpperShear_iff B).mpr hB
end LinearShearOperators

/-! ### 4. Nonlinear Symplectomorphisms and Nonlinear Shear Operators -/

section NonlinearSymplecticMaps

/-- **Hilbert phase-space characterization of $C^1$ symplectomorphisms**: $\Phi : P \simeq_m^1 P$
preserves $\omega_J$ iff $(D\Phi(u))^* J D\Phi(u) = J$ for every $u \in P$. -/
theorem isSymplectomorphism_c1_hilbert_iff {P : Type*} [NormedAddCommGroup P]
    [InnerProductSpace ℝ P] [CompleteSpace P] (J : P →L[ℝ] P)
    (hJ : ContinuousLinearMap.adjoint J = -J) (Φ : P ≃ₘ^1⟮𝓘(ℝ, P), 𝓘(ℝ, P)⟯ P) :
    (hilbertSmoothTwoForm J hJ).IsSymplectomorphism Φ ↔
      ∀ u : P, ContinuousLinearMap.adjoint (fderiv ℝ Φ u) ∘L J ∘L fderiv ℝ Φ u = J :=
  isSymplectomorphism_hilbertSmoothTwoForm_iff J hJ Φ

variable {E Mdl M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace Mdl]
  {I : ModelWithCorners ℝ E Mdl} [TopologicalSpace M] [ChartedSpace Mdl M] [IsManifold I ∞ M]

/-- **Derivative characterization of $C^1$ symplectomorphisms** on a smooth Banach manifold:
$\Phi^*\sigma = \sigma$ iff $\sigma_{\Phi(x)}(D\Phi(x)v, D\Phi(x)w) = \sigma_x(v, w)$ on $TM$. -/
theorem isSymplectomorphism_c1_iff_eval₂_mfderiv (σ : SmoothTwoForm I M) (Φ : M ≃ₘ^1⟮I, I⟯ M) :
    σ.IsSymplectomorphism Φ ↔ ∀ x (v w : TangentSpace I x),
      SmoothBundleForm.eval₂ σ (Φ x) (mfderiv I I Φ x v) (mfderiv I I Φ x w) =
        SmoothBundleForm.eval₂ σ x v w := σ.isSymplectomorphism_iff_eval₂_mfderiv

/-- Composition of two $C^1$ symplectomorphisms is a $C^1$ symplectomorphism. -/
theorem isSymplectomorphism_c1_comp {σ : SmoothTwoForm I M} {Φ Ψ : M ≃ₘ^1⟮I, I⟯ M}
    (hΦ : σ.IsSymplectomorphism Φ) (hΨ : σ.IsSymplectomorphism Ψ) :
    σ.IsSymplectomorphism (Φ.trans Ψ) := hΦ.trans hΨ one_ne_zero

/-- Inverse of a $C^1$ symplectomorphism is a $C^1$ symplectomorphism. -/
theorem isSymplectomorphism_c1_symm {σ : SmoothTwoForm I M} {Φ : M ≃ₘ^1⟮I, I⟯ M}
    (hΦ : σ.IsSymplectomorphism Φ) : σ.IsSymplectomorphism Φ.symm := hΦ.symm one_ne_zero

/-- Every $n$-fold iterate $\Phi^n$ of a $C^1$ symplectomorphism is a $C^1$ symplectomorphism. -/
theorem isSymplectomorphism_c1_iterate {σ : SmoothTwoForm I M} {Φ : M ≃ₘ^1⟮I, I⟯ M}
    (hΦ : σ.IsSymplectomorphism Φ) (n : ℕ) :
    σ.IsSymplectomorphism (Φ ^ n) := (σ.symplectomorphismSubgroup 1 one_ne_zero).pow_mem hΦ n

/-- Pointwise rollout $\mathrm{rollout}\ \Phi\ n$ equals $\Phi^n$ and preserves $\sigma$. -/
theorem isSymplectomorphism_c1_rollout {σ : SmoothTwoForm I M} {Φ : M ≃ₘ^1⟮I, I⟯ M}
    (hΦ : σ.IsSymplectomorphism Φ) (n : ℕ) :
    (⇑(Φ ^ n) = rollout (⇑Φ) n) ∧ σ.IsSymplectomorphism (Φ ^ n) :=
  ⟨Diffeomorph.coe_pow Φ n, isSymplectomorphism_c1_iterate hΦ n⟩

end NonlinearSymplecticMaps

section NonlinearShearOperators
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private def nonlinearLowerShearFun (F : H → H) (u : CanonicalPhaseSpace H) :
    CanonicalPhaseSpace H :=
  phaseFromProd H (WithLp.fstL 2 ℝ H H u, WithLp.sndL 2 ℝ H H u + F (WithLp.fstL 2 ℝ H H u))

private theorem contDiff_nonlinearLowerShearFun {F : H → H} (hF : ContDiff ℝ 1 F) :
    ContDiff ℝ 1 (nonlinearLowerShearFun F) :=
  (phaseFromProd H).contDiff.comp <| (WithLp.fstL 2 ℝ H H).contDiff.prodMk <|
    (WithLp.sndL 2 ℝ H H).contDiff.add (hF.comp (WithLp.fstL 2 ℝ H H).contDiff)

private def nonlinearUpperShearFun (G : H → H) (u : CanonicalPhaseSpace H) :
    CanonicalPhaseSpace H :=
  phaseFromProd H (WithLp.fstL 2 ℝ H H u + G (WithLp.sndL 2 ℝ H H u), WithLp.sndL 2 ℝ H H u)

private theorem contDiff_nonlinearUpperShearFun {G : H → H} (hG : ContDiff ℝ 1 G) :
    ContDiff ℝ 1 (nonlinearUpperShearFun G) :=
  (phaseFromProd H).contDiff.comp <|
    ((WithLp.fstL 2 ℝ H H).contDiff.add (hG.comp (WithLp.sndL 2 ℝ H H).contDiff)).prodMk
      (WithLp.sndL 2 ℝ H H).contDiff

/-- General $C^1$ **nonlinear lower shear** $(q, p) \mapsto (q, p + F(q))$ on $H \oplus_2 H$ for a
$C^1$ map $F : H \to H$, with explicit $C^1$ inverse $(q, p) \mapsto (q, p - F(q))$. -/
def nonlinearLowerShearOfMap (F : H → H) (hF : ContDiff ℝ 1 F) :
    CanonicalPhaseSpace H ≃ₘ^1⟮𝓘(ℝ, CanonicalPhaseSpace H), 𝓘(ℝ, CanonicalPhaseSpace H)⟯
      CanonicalPhaseSpace H where
  toEquiv :=
    { toFun := nonlinearLowerShearFun F, invFun := nonlinearLowerShearFun (-F)
      left_inv u := WithLp.ofLp_injective 2 <| Prod.ext rfl (by
        change u.ofLp.2 + F u.ofLp.1 + (-F u.ofLp.1) = u.ofLp.2; abel)
      right_inv u := WithLp.ofLp_injective 2 <| Prod.ext rfl (by
        change u.ofLp.2 + (-F u.ofLp.1) + F u.ofLp.1 = u.ofLp.2; abel) }
  contMDiff_toFun := (contDiff_nonlinearLowerShearFun hF).contMDiff
  contMDiff_invFun := (contDiff_nonlinearLowerShearFun hF.neg).contMDiff

@[simp] theorem nonlinearLowerShearOfMap_apply (F : H → H) (hF : ContDiff ℝ 1 F)
    (u : CanonicalPhaseSpace H) :
    nonlinearLowerShearOfMap F hF u = WithLp.toLp 2 (u.ofLp.1, u.ofLp.2 + F u.ofLp.1) := by rfl
@[simp] theorem nonlinearLowerShearOfMap_symm_apply (F : H → H) (hF : ContDiff ℝ 1 F)
    (u : CanonicalPhaseSpace H) :
    (nonlinearLowerShearOfMap F hF).symm u = WithLp.toLp 2 (u.ofLp.1, u.ofLp.2 - F u.ofLp.1) := by
  exact WithLp.ofLp_injective 2 <| Prod.ext rfl (sub_eq_add_neg u.ofLp.2 (F u.ofLp.1)).symm

/-- General $C^1$ **nonlinear upper shear** $(q, p) \mapsto (q + G(p), p)$ on $H \oplus_2 H$ for a
$C^1$ map $G : H \to H$, with explicit $C^1$ inverse $(q, p) \mapsto (q - G(p), p)$. -/
def nonlinearUpperShearOfMap (G : H → H) (hG : ContDiff ℝ 1 G) :
    CanonicalPhaseSpace H ≃ₘ^1⟮𝓘(ℝ, CanonicalPhaseSpace H), 𝓘(ℝ, CanonicalPhaseSpace H)⟯
      CanonicalPhaseSpace H where
  toEquiv :=
    { toFun := nonlinearUpperShearFun G, invFun := nonlinearUpperShearFun (-G)
      left_inv u := WithLp.ofLp_injective 2 <| Prod.ext (by
        change u.ofLp.1 + G u.ofLp.2 + (-G u.ofLp.2) = u.ofLp.1; abel) rfl
      right_inv u := WithLp.ofLp_injective 2 <| Prod.ext (by
        change u.ofLp.1 + (-G u.ofLp.2) + G u.ofLp.2 = u.ofLp.1; abel) rfl }
  contMDiff_toFun := (contDiff_nonlinearUpperShearFun hG).contMDiff
  contMDiff_invFun := (contDiff_nonlinearUpperShearFun hG.neg).contMDiff

@[simp] theorem nonlinearUpperShearOfMap_apply (G : H → H) (hG : ContDiff ℝ 1 G)
    (u : CanonicalPhaseSpace H) :
    nonlinearUpperShearOfMap G hG u = WithLp.toLp 2 (u.ofLp.1 + G u.ofLp.2, u.ofLp.2) := by rfl
@[simp] theorem nonlinearUpperShearOfMap_symm_apply (G : H → H) (hG : ContDiff ℝ 1 G)
    (u : CanonicalPhaseSpace H) :
    (nonlinearUpperShearOfMap G hG).symm u = WithLp.toLp 2 (u.ofLp.1 - G u.ofLp.2, u.ofLp.2) := by
  exact WithLp.ofLp_injective 2 <| Prod.ext (sub_eq_add_neg u.ofLp.1 (G u.ofLp.2)).symm rfl

/-- Fréchet derivative of `nonlinearLowerShearOfMap F hF` at $u = (q, p)$ equals $S_{DF(q)}$. -/
theorem fderiv_nonlinearLowerShearOfMap (F : H → H) (hF : ContDiff ℝ 1 F)
    (u : CanonicalPhaseSpace H) :
    fderiv ℝ (nonlinearLowerShearOfMap F hF) u =
      (linearLowerShear (fderiv ℝ F u.ofLp.1)).toContinuousLinearMap := by
  have hdF : DifferentiableAt ℝ F (WithLp.fstL 2 ℝ H H u) :=
    hF.differentiable one_ne_zero (WithLp.fstL 2 ℝ H H u)
  exact ((phaseFromProd H).hasFDerivAt.comp u <|
    (WithLp.fstL 2 ℝ H H).hasFDerivAt.prodMk <| (WithLp.sndL 2 ℝ H H).hasFDerivAt.add
      (hdF.hasFDerivAt.comp u (WithLp.fstL 2 ℝ H H).hasFDerivAt)).fderiv

/-- Fréchet derivative of `nonlinearUpperShearOfMap G hG` at $u = (q, p)$ equals $T_{DG(p)}$. -/
theorem fderiv_nonlinearUpperShearOfMap (G : H → H) (hG : ContDiff ℝ 1 G)
    (u : CanonicalPhaseSpace H) :
    fderiv ℝ (nonlinearUpperShearOfMap G hG) u =
      (linearUpperShear (fderiv ℝ G u.ofLp.2)).toContinuousLinearMap := by
  have hdG : DifferentiableAt ℝ G (WithLp.sndL 2 ℝ H H u) :=
    hG.differentiable one_ne_zero (WithLp.sndL 2 ℝ H H u)
  exact ((phaseFromProd H).hasFDerivAt.comp u <|
    ((WithLp.fstL 2 ℝ H H).hasFDerivAt.add
      (hdG.hasFDerivAt.comp u (WithLp.sndL 2 ℝ H H).hasFDerivAt)).prodMk
        (WithLp.sndL 2 ℝ H H).hasFDerivAt).fderiv

/-- $(q, p) \mapsto (q, p + F(q))$ is symplectic on $H \oplus_2 H$ iff $DF(q)$ is self-adjoint. -/
theorem isSymplectomorphism_nonlinearLowerShearOfMap_iff [CompleteSpace H] (F : H → H)
    (hF : ContDiff ℝ 1 F) :
    (canonicalPhaseSmoothTwoForm H).IsSymplectomorphism (nonlinearLowerShearOfMap F hF) ↔
      ∀ q : H, ContinuousLinearMap.adjoint (fderiv ℝ F q) = fderiv ℝ F q := by
  rw [canonicalPhaseSmoothTwoForm_def, isSymplectomorphism_c1_hilbert_iff]
  refine ⟨fun h q ↦ ?_, fun h u ↦ ?_⟩
  · have hq := h (WithLp.toLp 2 (q, 0)); rw [fderiv_nonlinearLowerShearOfMap] at hq
    exact (isLinearSymplectic_linearLowerShear_iff (fderiv ℝ F q)).mp
      ((isLinearSymplectic_iff_adjoint_comp _ _).mpr hq)
  · rw [fderiv_nonlinearLowerShearOfMap]
    exact (isLinearSymplectic_iff_adjoint_comp _ _).mp
      (isLinearSymplectic_linearLowerShear (h u.ofLp.1))

/-- Pointwise self-adjoint $DF(q)$ makes $(q, p) \mapsto (q, p + F(q))$ symplectic. -/
theorem isSymplectomorphism_nonlinearLowerShearOfMap [CompleteSpace H] {F : H → H}
    (hF : ContDiff ℝ 1 F)
    (hSA : ∀ q : H, ContinuousLinearMap.adjoint (fderiv ℝ F q) = fderiv ℝ F q) :
    (canonicalPhaseSmoothTwoForm H).IsSymplectomorphism (nonlinearLowerShearOfMap F hF) :=
  (isSymplectomorphism_nonlinearLowerShearOfMap_iff F hF).mpr hSA

/-- $(q, p) \mapsto (q + G(p), p)$ is symplectic on $H \oplus_2 H$ iff $DG(p)$ is self-adjoint. -/
theorem isSymplectomorphism_nonlinearUpperShearOfMap_iff [CompleteSpace H] (G : H → H)
    (hG : ContDiff ℝ 1 G) :
    (canonicalPhaseSmoothTwoForm H).IsSymplectomorphism (nonlinearUpperShearOfMap G hG) ↔
      ∀ p : H, ContinuousLinearMap.adjoint (fderiv ℝ G p) = fderiv ℝ G p := by
  rw [canonicalPhaseSmoothTwoForm_def, isSymplectomorphism_c1_hilbert_iff]
  refine ⟨fun h p ↦ ?_, fun h u ↦ ?_⟩
  · have hp := h (WithLp.toLp 2 (0, p)); rw [fderiv_nonlinearUpperShearOfMap] at hp
    exact (isLinearSymplectic_linearUpperShear_iff (fderiv ℝ G p)).mp
      ((isLinearSymplectic_iff_adjoint_comp _ _).mpr hp)
  · rw [fderiv_nonlinearUpperShearOfMap]
    exact (isLinearSymplectic_iff_adjoint_comp _ _).mp
      (isLinearSymplectic_linearUpperShear (h u.ofLp.2))

/-- Pointwise self-adjoint $DG(p)$ makes $(q, p) \mapsto (q + G(p), p)$ symplectic. -/
theorem isSymplectomorphism_nonlinearUpperShearOfMap [CompleteSpace H] {G : H → H}
    (hG : ContDiff ℝ 1 G)
    (hSA : ∀ p : H, ContinuousLinearMap.adjoint (fderiv ℝ G p) = fderiv ℝ G p) :
    (canonicalPhaseSmoothTwoForm H).IsSymplectomorphism (nonlinearUpperShearOfMap G hG) :=
  (isSymplectomorphism_nonlinearUpperShearOfMap_iff G hG).mpr hSA

/-- **Potential nonlinear lower shear** $\Phi_V(q, p) = (q, p + \nabla V(q))$ for $C^2$ $V$. -/
def nonlinearLowerShear [CompleteSpace H] (V : H → ℝ) (hV : ContDiff ℝ 2 V) :
    CanonicalPhaseSpace H ≃ₘ^1⟮𝓘(ℝ, CanonicalPhaseSpace H), 𝓘(ℝ, CanonicalPhaseSpace H)⟯
      CanonicalPhaseSpace H :=
  nonlinearLowerShearOfMap (gradient V) (hV.gradient_right (by norm_num))

@[simp] theorem nonlinearLowerShear_apply [CompleteSpace H] (V : H → ℝ) (hV : ContDiff ℝ 2 V)
    (u : CanonicalPhaseSpace H) :
    nonlinearLowerShear V hV u = WithLp.toLp 2 (u.ofLp.1, u.ofLp.2 + gradient V u.ofLp.1) := by
  rfl
@[simp] theorem nonlinearLowerShear_symm_apply [CompleteSpace H] (V : H → ℝ) (hV : ContDiff ℝ 2 V)
    (u : CanonicalPhaseSpace H) :
    (nonlinearLowerShear V hV).symm u =
      WithLp.toLp 2 (u.ofLp.1, u.ofLp.2 - gradient V u.ofLp.1) :=
  nonlinearLowerShearOfMap_symm_apply (gradient V) (hV.gradient_right (by norm_num)) u

/-- **Potential nonlinear upper shear** $\Psi_W(q, p) = (q + \nabla W(p), p)$ for $C^2$ $W$. -/
def nonlinearUpperShear [CompleteSpace H] (W : H → ℝ) (hW : ContDiff ℝ 2 W) :
    CanonicalPhaseSpace H ≃ₘ^1⟮𝓘(ℝ, CanonicalPhaseSpace H), 𝓘(ℝ, CanonicalPhaseSpace H)⟯
      CanonicalPhaseSpace H :=
  nonlinearUpperShearOfMap (gradient W) (hW.gradient_right (by norm_num))

@[simp] theorem nonlinearUpperShear_apply [CompleteSpace H] (W : H → ℝ) (hW : ContDiff ℝ 2 W)
    (u : CanonicalPhaseSpace H) :
    nonlinearUpperShear W hW u = WithLp.toLp 2 (u.ofLp.1 + gradient W u.ofLp.2, u.ofLp.2) := by
  rfl
@[simp] theorem nonlinearUpperShear_symm_apply [CompleteSpace H] (W : H → ℝ) (hW : ContDiff ℝ 2 W)
    (u : CanonicalPhaseSpace H) :
    (nonlinearUpperShear W hW).symm u =
      WithLp.toLp 2 (u.ofLp.1 - gradient W u.ofLp.2, u.ofLp.2) :=
  nonlinearUpperShearOfMap_symm_apply (gradient W) (hW.gradient_right (by norm_num)) u

/-- **Symplecticity of potential nonlinear lower shears** under Hessian self-adjointness. -/
theorem isSymplectomorphism_nonlinearLowerShear [CompleteSpace H] (V : H → ℝ)
    (hV : ContDiff ℝ 2 V) (hSA : ∀ q : H,
      ContinuousLinearMap.adjoint (fderiv ℝ (gradient V) q) = fderiv ℝ (gradient V) q) :
    (canonicalPhaseSmoothTwoForm H).IsSymplectomorphism (nonlinearLowerShear V hV) :=
  isSymplectomorphism_nonlinearLowerShearOfMap (hV.gradient_right (by norm_num)) hSA

/-- **Symplecticity of potential nonlinear upper shears** under Hessian self-adjointness. -/
theorem isSymplectomorphism_nonlinearUpperShear [CompleteSpace H] (W : H → ℝ)
    (hW : ContDiff ℝ 2 W) (hSA : ∀ p : H,
      ContinuousLinearMap.adjoint (fderiv ℝ (gradient W) p) = fderiv ℝ (gradient W) p) :
    (canonicalPhaseSmoothTwoForm H).IsSymplectomorphism (nonlinearUpperShear W hW) :=
  isSymplectomorphism_nonlinearUpperShearOfMap (hW.gradient_right (by norm_num)) hSA

/-- Unconditional corollary: for any $C^2$ functional $V : H \to \mathbb{R}$, $\Phi_V$ is
symplectic via automatic Fréchet Hessian self-adjointness. -/
theorem isSymplectomorphism_nonlinearLowerShear_of_contDiff [CompleteSpace H] (V : H → ℝ)
    (hV : ContDiff ℝ 2 V) :
    (canonicalPhaseSmoothTwoForm H).IsSymplectomorphism (nonlinearLowerShear V hV) :=
  isSymplectomorphism_nonlinearLowerShear V hV fun q ↦
    isSelfAdjoint_fderiv_gradient (hV.contDiffAt (x := q))

/-- Unconditional corollary: for any $C^2$ functional $W : H \to \mathbb{R}$, $\Psi_W$ is
symplectic via automatic Fréchet Hessian self-adjointness. -/
theorem isSymplectomorphism_nonlinearUpperShear_of_contDiff [CompleteSpace H] (W : H → ℝ)
    (hW : ContDiff ℝ 2 W) :
    (canonicalPhaseSmoothTwoForm H).IsSymplectomorphism (nonlinearUpperShear W hW) :=
  isSymplectomorphism_nonlinearUpperShear W hW fun p ↦
    isSelfAdjoint_fderiv_gradient (hW.contDiffAt (x := p))

end NonlinearShearOperators
end Papers.arxiv_2605_15881
end
