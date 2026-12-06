/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeongbin Jo, "Fourier-Diagonalized Natural
   Gradients and Sobolev Mirror Descent", arXiv:2607.01634, https://arxiv.org/abs/2607.01634.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NaturalGradient.EuclideanBessel
public import PaperLib.Optimization.NaturalGradient.EuclideanSobolevDuality
public import PaperLib.Optimization.NaturalGradient.PeriodicSobolevDuality
public import PaperLib.Optimization.NaturalGradient.SobolevMirror

/-!
# Sections 2.1–2.4: Fenchel Duality, Sobolev Mirror Descent, and Low-Pass Filtering

Formalization of Sections 2.1–2.4 of Jeongbin Jo, *Fourier-Diagonalized Natural Gradients and
Sobolev Mirror Descent* (`arXiv:2607.01634`):

- **Section 2.1 (Fenchel Duality)**: mirror map $y = \nabla \Phi(x)$, Fenchel conjugate
  $\Phi^*(y) = \sup_{x \in \mathcal{X}} (\langle x, y \rangle - \Phi(x))$, inverse mirror map
  $x = \nabla \Phi^*(y) = (\nabla \Phi)^{-1}(y)$, and two-step mirror descent updates.
- **Section 2.2 (Infinite-Dimensional Sobolev Spaces)**: Sobolev distance-generating function
  $\Phi_s(u) = \frac{1}{2} \|u\|_{H^s}^2 = \frac{1}{2} \int_{\widehat{\Omega}}
  (1 + |\omega|^2)^s |\widehat{u}(\omega)|^2 \, d\mu(\omega)$ on both the torus $\mathbb{T}^d$
  ($\widehat{\Omega} = \mathbb{Z}^d$) and whole space $\mathbb{R}^d$ / $E$ ($\widehat{\Omega} = E$),
  with Fréchet derivative $\nabla \Phi_s(u) = (I - \Delta)^s u$.
- **Section 2.3 (Exact Fourier Implementation)**: dual update $y_{t+1} = (I - \Delta)^s u_t -
  \alpha \nabla J(u_t)$, frequency division $\widehat{u}_{t+1}(\omega) =
  (1 + |\omega|^2)^{-s} \widehat{y}_{t+1}(\omega)$, and single-step / $t$-step trajectory
  equivalence $u_{t+1} = u_t - \alpha (I - \Delta)^{-s} \nabla J(u_t)$ alongside variational
  Bregman optimality.
- **Section 2.4 (Low-Pass Spectral Filtering & FNO Truncation)**: unit DC gain, strict monotone
  high-frequency decay of $(1 + |\omega|^2)^{-s}$, $L^2$ non-amplification contraction, and
  $\mathcal{O}(K^{-2s})$ band-limited Fourier truncation bounds.

## Main declarations

- `Papers.arxiv_2607_01634.mirrorMap_injective_of_strictConvex`,
  `Papers.arxiv_2607_01634.fenchelConjugate_attainment`,
  `Papers.arxiv_2607_01634.inverseMirrorMap_fderiv_of_strictConvex`,
  `Papers.arxiv_2607_01634.inverseMirrorMap_fderiv`,
  `Papers.arxiv_2607_01634.quadraticMirrorDescent_equivalence`:
  general Banach-space Fenchel duality and mirror descent equivalence (Section 2.1).
- `Papers.arxiv_2607_01634.periodicSobolevMirrorSystem`,
  `Papers.arxiv_2607_01634.periodicSobolevMirrorUpdate_fourier`,
  `Papers.arxiv_2607_01634.periodicSobolevMirrorTrajectory_eq`:
  periodic $\mathbb{T}^d$ Sobolev mirror map, conjugate, Fourier division, and trajectory
  equivalence (Sections 2.2–2.3).
- `Papers.arxiv_2607_01634.angularSobolevMirrorSystem`,
  `Papers.arxiv_2607_01634.angularSobolevMirrorUpdate_fourier_ae`,
  `Papers.arxiv_2607_01634.angularSobolevMirrorTrajectory_eq`,
  `Papers.arxiv_2607_01634.euclideanSobolevMirrorTrajectory_eq`:
  whole-space $\mathbb{R}^d$ / $E$ Sobolev mirror map, conjugate, Fourier division, and trajectory
  equivalence (Sections 2.2–2.3).
- `Papers.arxiv_2607_01634.besselLowPass_filter_laws`,
  `Papers.arxiv_2607_01634.sobolevInverseMirror_L2_contraction`,
  `Papers.arxiv_2607_01634.sobolevInverseMirror_fno_truncation`:
  radial Bessel low-pass filter properties and $\mathcal{O}(K^{-2s})$ truncation bounds
  (Section 2.4).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Optimization Real Set Topology
open scoped ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2607_01634

section FenchelMirrorDuality

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Strict convexity of `Φ : X → ℝ` makes the mirror map `x ↦ ∇Φ(x)` injective on `X`. -/
theorem mirrorMap_injective_of_strictConvex {Φ : X → ℝ} (hstrict : StrictConvexOn ℝ Set.univ Φ)
    {y' : X →L[ℝ] ℝ} {x₁ x₂ : X} (h₁ : HasFDerivAt Φ y' x₁) (h₂ : HasFDerivAt Φ y' x₂) :
    x₁ = x₂ :=
  Optimization.eq_of_strictConvexOn_of_hasFDerivAt hstrict h₁ h₂

/-- Fenchel–Young inequality and exact Legendre–Fenchel attainment at `y = ∇Φ(x)`. -/
theorem fenchelConjugate_attainment {B : X →L[ℝ] Y →L[ℝ] ℝ} {Φ : X → ℝ}
    (hconv : ConvexOn ℝ Set.univ Φ) {x : X} {y : Y} (hderiv : HasFDerivAt Φ (B.flip y) x) :
    Optimization.realBilinFenchelConjugate B Φ y = B x y - Φ x ∧
      ∀ z : X, B z y ≤ Φ z + Optimization.realBilinFenchelConjugate B Φ y := by
  have hreal := Optimization.realBilinFenchelConjugate_eq_of_hasFDerivAt hconv hderiv
  refine ⟨hreal, fun z ↦ ?_⟩
  have hfy := Optimization.bilin_le_add_bilinFenchelConjugate B Φ z y
  rw [Optimization.bilinFenchelConjugate_eq_of_hasFDerivAt hconv hderiv, ← EReal.coe_add,
    EReal.coe_le_coe_iff] at hfy
  linarith

/-- Inverse mirror map differentiability `∇Φ*(y₀) = (∇Φ)⁻¹(y₀)` under bare strict convexity
(`StrictConvexOn ℝ Set.univ Φ`) and continuity of the inverse mirror map `invMirror` at `y₀`
(without assuming global `μ`-strong convexity):
1. `invMirror y` is the unique primal point `x` satisfying `∇Φ(x) = y` for `y ∈ U`.
2. `realBilinFenchelConjugate B Φ` is Fréchet differentiable at `y₀` with derivative
   `B (invMirror y₀)`. -/
theorem inverseMirrorMap_fderiv_of_strictConvex {B : X →L[ℝ] Y →L[ℝ] ℝ} {Φ : X → ℝ}
    (hstrict : StrictConvexOn ℝ Set.univ Φ) {U : Set Y} {y₀ : Y} (hU : U ∈ 𝓝 y₀)
    {invMirror : Y → X} (hinv : ∀ y ∈ U, HasFDerivAt Φ (B.flip y) (invMirror y))
    (hcont : ContinuousAt invMirror y₀) :
    (∀ y ∈ U, ∀ x : X, HasFDerivAt Φ (B.flip y) x → x = invMirror y) ∧
      HasFDerivAt (Optimization.realBilinFenchelConjugate B Φ) (B (invMirror y₀)) y₀ := by
  refine ⟨fun y hy x hx ↦ mirrorMap_injective_of_strictConvex hstrict hx (hinv y hy), ?_⟩
  have hy₀ : y₀ ∈ U := mem_of_mem_nhds hU
  have hconv : ConvexOn ℝ Set.univ Φ := hstrict.convexOn
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hbound : ∀ y ∈ U,
      ‖Optimization.realBilinFenchelConjugate B Φ y -
          Optimization.realBilinFenchelConjugate B Φ y₀ - B (invMirror y₀) (y - y₀)‖ ≤
        ‖B‖ * ‖invMirror y - invMirror y₀‖ * ‖y - y₀‖ := by
    intro y hy
    have hfy := (fenchelConjugate_attainment hconv (hinv y hy))
    have hfy₀ := (fenchelConjugate_attainment hconv (hinv y₀ hy₀))
    have hlow_ineq := hfy.2 (invMirror y₀)
    have hup_ineq := hfy₀.2 (invMirror y)
    have hlow : 0 ≤ Optimization.realBilinFenchelConjugate B Φ y -
        Optimization.realBilinFenchelConjugate B Φ y₀ - B (invMirror y₀) (y - y₀) := by
      have : B (invMirror y₀) y - B (invMirror y₀) y₀ = B (invMirror y₀) (y - y₀) := by
        simp [map_sub]
      linarith [hfy₀.1]
    have hup : Optimization.realBilinFenchelConjugate B Φ y -
        Optimization.realBilinFenchelConjugate B Φ y₀ - B (invMirror y₀) (y - y₀) ≤
        B (invMirror y - invMirror y₀) (y - y₀) := by
      have h1 : B (invMirror y) (y - y₀) = B (invMirror y) y - B (invMirror y) y₀ := by
        simp [map_sub]
      have h2 : B (invMirror y - invMirror y₀) (y - y₀) =
          B (invMirror y) (y - y₀) - B (invMirror y₀) (y - y₀) := by
        simp
      have h3 : B (invMirror y₀) (y - y₀) = B (invMirror y₀) y - B (invMirror y₀) y₀ := by
        simp [map_sub]
      linarith [hfy.1]
    rw [Real.norm_of_nonneg hlow]
    exact hup.trans ((le_abs_self _).trans (B.le_opNorm₂ (invMirror y - invMirror y₀) (y - y₀)))
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hnhds : ∀ᶠ h in 𝓝 (0 : Y), y₀ + h ∈ U := by
    have hadd : ContinuousAt (fun h : Y ↦ y₀ + h) 0 := continuousAt_const.add continuousAt_id
    exact hadd (by simpa using hU)
  have hnorm_tendsto : Tendsto (fun h : Y ↦ ‖B‖ * ‖invMirror (y₀ + h) - invMirror y₀‖)
      (𝓝 (0 : Y)) (𝓝 0) := by
    have hadd0 : ContinuousAt (fun h : Y ↦ y₀ + h) 0 := continuousAt_const.add continuousAt_id
    have hcomp : ContinuousAt (fun h : Y ↦ invMirror (y₀ + h)) 0 :=
      ContinuousAt.comp (by simpa using hcont) hadd0
    have hsub : Tendsto (fun h : Y ↦ ‖B‖ * ‖invMirror (y₀ + h) - invMirror y₀‖)
        (𝓝 (0 : Y)) (𝓝 (‖B‖ * ‖invMirror (y₀ + 0) - invMirror y₀‖)) :=
      ((hcomp.tendsto.sub tendsto_const_nhds).norm).const_mul ‖B‖
    simpa using hsub
  have hsmall : ∀ᶠ h in 𝓝 (0 : Y), ‖B‖ * ‖invMirror (y₀ + h) - invMirror y₀‖ ≤ c :=
    hnorm_tendsto (Iic_mem_nhds hc)
  filter_upwards [hnhds, hsmall] with h hhU hhc
  have hb := hbound (y₀ + h) hhU
  rw [add_sub_cancel_left] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right hhc (norm_nonneg h))

/-- Inverse mirror map differentiability `∇Φ*(y₀) = (∇Φ)⁻¹(y₀)` and Lipschitz regularity under
`μ`-strong convexity (`0 < μ`). -/
theorem inverseMirrorMap_fderiv {B : X →L[ℝ] Y →L[ℝ] ℝ} {Φ : X → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hstrong : StrongConvexOn Set.univ μ Φ) {U : Set Y} {y₀ : Y} (hU : U ∈ 𝓝 y₀)
    {invMirror : Y → X} (hinv : ∀ y ∈ U, HasFDerivAt Φ (B.flip y) (invMirror y)) :
    HasFDerivAt (Optimization.realBilinFenchelConjugate B Φ) (B (invMirror y₀)) y₀ ∧
      ∀ y ∈ U, ‖invMirror y - invMirror y₀‖ ≤ (‖B‖ / μ) * ‖y - y₀‖ :=
  Optimization.hasFDerivAt_realBilinFenchelConjugate_of_strongConvex hμ hstrong hU hinv

/-- Two-step mirror descent equivalence (`y_{t+1} = A x_t - α g_t`, `x_{t+1} = A⁻¹ y_{t+1} =
x_t - α A⁻¹ g_t`) and variational Bregman optimality for quadratic pairing potentials. -/
theorem quadraticMirrorDescent_equivalence {B : X →L[ℝ] Y →L[ℝ] ℝ} {A : X ≃L[ℝ] Y}
    (hSymm : ∀ u v : X, B u (A v) = B v (A u)) (hPos : ∀ u : X, 0 ≤ B u (A u))
    (α : ℝ) (x : X) (g : Y) :
    let Φ := Optimization.quadraticPairingPotential B A
    Optimization.mirrorDescentStep A A.symm α x g = x - α • A.symm g ∧
      IsMinOn (fun z : X ↦ α * B (z - x) g + Optimization.bregmanDiv B Φ A z x) Set.univ
        (Optimization.mirrorDescentStep A A.symm α x g) := by
  intro Φ
  refine ⟨Optimization.mirrorDescentStep_quadraticPairing_eq A α x g, ?_⟩
  exact Optimization.isMinOn_bregmanProx_of_hasFDerivAt
    (Optimization.convexOn_quadraticPairingPotential hSymm hPos)
    (Optimization.hasFDerivAt_quadraticPairingPotential hSymm)
    A.apply_symm_apply α x g

end FenchelMirrorDuality

section PeriodicSobolevMirror

open UnitAddTorus

variable {d : ℕ} {L : ℝ} [hL : Fact (0 < L)]

/-- Complete periodic Sobolev mirror duality package on $\mathbb{T}^d$:
1. Series formula `Φ_s(u) = (1 / 2) ∑'_k L^d (1 + |ω_k|²)^s ‖û_k‖²`.
2. Strict convexity of `Φ_s` and Fréchet derivative `DΦ_s(u) = ⟨·, (I - Δ)^s u⟩`.
3. Closed-form Fenchel conjugate `Φ_s*(y) = (1 / 2) ‖y‖_{H^{-s}}²` and inverse mirror map
   `DΦ_s*(y) = ⟨(I - Δ)^{-s} y, ·⟩`. -/
theorem periodicSobolevMirrorSystem (s : ℝ) (u : PeriodicRealSobolev d L s)
    (y : PeriodicRealSobolev d L (-s)) :
    periodicSobolevPotential d L s u =
        (1 / 2 : ℝ) * ∑' k : Fin d → ℤ,
          L ^ d * (1 + periodicFreqSq L k) ^ s * ‖u.complexCoeff k‖ ^ 2 ∧
      StrictConvexOn ℝ Set.univ (periodicSobolevPotential d L s) ∧
      HasFDerivAt (periodicSobolevPotential d L s)
        ((periodicRealDualPairing d L s).flip (periodicBesselDualEquiv d L s u)) u ∧
      Optimization.realBilinFenchelConjugate (periodicRealDualPairing d L s)
          (periodicSobolevPotential d L s) y =
        (1 / 2 : ℝ) * ‖y‖ ^ 2 ∧
      HasFDerivAt
        (Optimization.realBilinFenchelConjugate (periodicRealDualPairing d L s)
          (periodicSobolevPotential d L s))
        (periodicRealDualPairing d L s ((periodicBesselDualEquiv d L s).symm y)) y :=
  ⟨periodicSobolevPotential_eq_tsum_complex s u,
   strictConvexOn_periodicSobolevPotential s,
   hasFDerivAt_periodicSobolevPotential s u,
   realBilinFenchelConjugate_periodicSobolevPotential s y,
   hasFDerivAt_realBilinFenchelConjugate_periodicSobolevPotential s y⟩

/-- Periodic Laplacian action `(I - Δ)^1 u = u - Δ u` and Fourier symbol
`(Δ u)̂_k = -|ω_k|² û_k` on $H^{s+2}_{\mathrm{per}}([0, L]^d)$. -/
theorem periodicLaplacian_fourier_symbol (s : ℝ) (u : PeriodicRealSobolev d L (s + 2))
    (k : Fin d → ℤ) :
    (periodicBesselEquiv d L (s + 2) 1 u).copy (by ring) =
        PeriodicRealSobolev.toLower (by linarith : s ≤ s + 2) u -
          periodicLaplacianRealCLM d L s u ∧
      (periodicLaplacianRealCLM d L s u).complexCoeff k =
        (-(periodicFreqSq L k : ℂ)) * u.complexCoeff k := by
  refine ⟨periodicBesselEquiv_one_eq_sub_laplacianReal s u, ?_⟩
  rw [periodicLaplacianRealCLM_complexCoeff]

/-- Two-step periodic Sobolev mirror descent update in Fourier modes and Bregman optimality:
1. Dual update: `ŷ_{t+1, k} = (1 + |ω_k|²)^s û_{t, k} - α ĝ_{t, k}`.
2. Frequency division: `û_{t+1, k} = ŷ_{t+1, k} / (1 + |ω_k|²)^s`.
3. Primal equivalence: `u_{t+1} = u_t - α (I - Δ)^{-s} g_t`.
4. Variational Bregman optimality. -/
theorem periodicSobolevMirrorUpdate_fourier (s α : ℝ)
    (u : PeriodicRealSobolev d L s) (g : PeriodicRealSobolev d L (-s)) (k : Fin d → ℤ) :
    let yNext := periodicBesselDualEquiv d L s u - α • g
    let uNext := Optimization.mirrorDescentStep (periodicBesselDualEquiv d L s)
      (periodicBesselDualEquiv d L s).symm α u g
    yNext.complexCoeff k =
        (((1 + periodicFreqSq L k) ^ s : ℝ) : ℂ) * u.complexCoeff k - α * g.complexCoeff k ∧
      uNext.complexCoeff k =
        yNext.complexCoeff k / (((1 + periodicFreqSq L k) ^ s : ℝ) : ℂ) ∧
      uNext = u - α • (periodicBesselDualEquiv d L s).symm g ∧
      IsMinOn
        (fun z : PeriodicRealSobolev d L s ↦
          α * periodicRealDualPairing d L s (z - u) g +
            Optimization.bregmanDiv (periodicRealDualPairing d L s)
              (periodicSobolevPotential d L s) (periodicBesselDualEquiv d L s) z u)
        Set.univ uNext := by
  intro yNext uNext
  obtain ⟨h1, h2, _⟩ := periodicSobolevMirrorStep_complexCoeff s α u g k
  exact ⟨h1, h2, periodicSobolevMirrorStep_eq s α u g,
    isMinOn_periodicSobolevBregmanProx s α u g⟩

/-- Recursive $t$-step trajectory equivalence on $\mathbb{T}^d$ between two-step Sobolev mirror
descent and preconditioned natural gradient descent `u_{t+1} = u_t - α (I - Δ)^{-s} ∇J(u_t)`. -/
theorem periodicSobolevMirrorTrajectory_eq (s α : ℝ)
    (gradJ : PeriodicRealSobolev d L s → PeriodicRealSobolev d L (-s))
    (u₀ : PeriodicRealSobolev d L s) (t : ℕ) :
    Optimization.mirrorDescentTrajectory (periodicBesselDualEquiv d L s)
        (periodicBesselDualEquiv d L s).symm α gradJ u₀ (t + 1) =
      Optimization.mirrorDescentTrajectory (periodicBesselDualEquiv d L s)
          (periodicBesselDualEquiv d L s).symm α gradJ u₀ t -
        α • (periodicBesselDualEquiv d L s).symm
          (gradJ (Optimization.mirrorDescentTrajectory (periodicBesselDualEquiv d L s)
            (periodicBesselDualEquiv d L s).symm α gradJ u₀ t)) :=
  periodicSobolevMirrorTrajectory_succ s α gradJ u₀ t

end PeriodicSobolevMirror

section WholeSpaceSobolevMirror

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Complete whole-space Sobolev mirror duality package on $H^s(E)$:
1. Integral formula `Φ_s(u) = (1 / 2) ∫ ξ, (1 + ‖ξ‖²)^s ‖û(ξ)‖²`.
2. Strict convexity of `Φ_s` and Fréchet derivative `DΦ_s(u) = ⟨·, (I - Δ)^s u⟩`.
3. Closed-form Fenchel conjugate `Φ_s*(y) = (1 / 2) ‖y‖_{H^{-s}}²` and inverse mirror map
   `DΦ_s*(y) = ⟨(I - Δ)^{-s} y, ·⟩`. -/
theorem angularSobolevMirrorSystem (s : ℝ) (u : RealAngularSobolev E s)
    (y : RealAngularSobolev E (-s)) :
    RealAngularSobolev.angularSobolevPotential E s u =
        (1 / 2 : ℝ) * ∫ ξ : E, (1 + ‖ξ‖ ^ 2) ^ s * ‖u.fourier ξ‖ ^ 2 ∧
      StrictConvexOn ℝ Set.univ (RealAngularSobolev.angularSobolevPotential E s) ∧
      HasFDerivAt (RealAngularSobolev.angularSobolevPotential E s)
        ((RealAngularSobolev.angularDualPairing E s).flip
          (RealAngularSobolev.angularBesselDualEquiv E s u)) u ∧
      Optimization.realBilinFenchelConjugate (RealAngularSobolev.angularDualPairing E s)
          (RealAngularSobolev.angularSobolevPotential E s) y =
        (1 / 2 : ℝ) * ‖y‖ ^ 2 ∧
      HasFDerivAt
        (Optimization.realBilinFenchelConjugate (RealAngularSobolev.angularDualPairing E s)
          (RealAngularSobolev.angularSobolevPotential E s))
        (RealAngularSobolev.angularDualPairing E s
          ((RealAngularSobolev.angularBesselDualEquiv E s).symm y)) y :=
  ⟨RealAngularSobolev.angularSobolevPotential_eq_integral s u,
   RealAngularSobolev.strictConvexOn_angularSobolevPotential s,
   RealAngularSobolev.hasFDerivAt_angularSobolevPotential s u,
   RealAngularSobolev.realBilinFenchelConjugate_angularSobolevPotential s y,
   RealAngularSobolev.hasFDerivAt_realBilinFenchelConjugate_angularSobolevPotential s y⟩

/-- Whole-space Laplacian action `(I - Δ)^1 u = u - Δ u` and almost-everywhere Fourier symbol
`F_B[Δu](ξ) = -‖ξ‖² F_B[u](ξ)`. -/
theorem angularLaplacian_fourier_symbol (s : ℝ) (u : RealAngularSobolev E (s + 2)) :
    (RealAngularSobolev.angularBesselEquiv E (s + 2) 1 u).copy (by ring) =
        RealAngularSobolev.toLower E (by linarith : s ≤ s + 2) u -
          RealAngularSobolev.angularLaplacianCLM E s u ∧
      (((RealAngularSobolev.angularLaplacianCLM E s u).fourier : E → ℂ) =ᵐ[volume]
        fun ξ : E ↦ (-‖ξ‖ ^ 2 : ℝ) • u.fourier ξ) :=
  ⟨RealAngularSobolev.angularBesselEquiv_one_eq_sub_laplacian s u,
   RealAngularSobolev.angularLaplacianCLM_fourier_ae s u⟩

/-- Two-step whole-space Sobolev mirror descent update in Fourier variables (`û_{t+1}(ξ) =
(1 + ‖ξ‖²)^{-s} ŷ_{t+1}(ξ) = û_t(ξ) - α ĝ_t(ξ) / (1 + ‖ξ‖²)^s` a.e.), primal equivalence
`u_{t+1} = u_t - α (I - Δ)^{-s} g_t`, and variational Bregman optimality. -/
theorem angularSobolevMirrorUpdate_fourier_ae (s α : ℝ)
    (u : RealAngularSobolev E s) (g : RealAngularSobolev E (-s)) :
    let yNext := RealAngularSobolev.angularBesselDualEquiv E s u - α • g
    let uNext := Optimization.mirrorDescentStep (RealAngularSobolev.angularBesselDualEquiv E s)
      (RealAngularSobolev.angularBesselDualEquiv E s).symm α u g
    ((uNext.fourier : E → ℂ) =ᵐ[volume]
        fun ξ : E ↦ ((1 + ‖ξ‖ ^ 2) ^ (-s) : ℝ) • yNext.fourier ξ) ∧
      ((uNext.fourier : E → ℂ) =ᵐ[volume]
        fun ξ : E ↦ u.fourier ξ - α • (g.fourier ξ / (((1 + ‖ξ‖ ^ 2) ^ s : ℝ) : ℂ))) ∧
      uNext = u - α • (RealAngularSobolev.angularBesselDualEquiv E s).symm g ∧
      IsMinOn
        (fun z : RealAngularSobolev E s ↦
          α * RealAngularSobolev.angularDualPairing E s (z - u) g +
            Optimization.bregmanDiv (RealAngularSobolev.angularDualPairing E s)
              (RealAngularSobolev.angularSobolevPotential E s)
              (RealAngularSobolev.angularBesselDualEquiv E s) z u)
        Set.univ uNext := by
  intro yNext uNext
  obtain ⟨h1, h2⟩ := RealAngularSobolev.angularSobolevMirrorStep_fourier_ae s α u g
  exact ⟨h1, h2, RealAngularSobolev.angularSobolevMirrorStep_eq s α u g,
    RealAngularSobolev.isMinOn_angularSobolevBregmanProx s α u g⟩

/-- Recursive $t$-step trajectory equivalence on $H^s(E)$ between two-step Sobolev mirror descent
and preconditioned natural gradient descent `u_{t+1} = u_t - α (I - Δ)^{-s} ∇J(u_t)`. -/
theorem angularSobolevMirrorTrajectory_eq (s α : ℝ)
    (gradJ : RealAngularSobolev E s → RealAngularSobolev E (-s))
    (u₀ : RealAngularSobolev E s) (t : ℕ) :
    Optimization.mirrorDescentTrajectory (RealAngularSobolev.angularBesselDualEquiv E s)
        (RealAngularSobolev.angularBesselDualEquiv E s).symm α gradJ u₀ (t + 1) =
      Optimization.mirrorDescentTrajectory (RealAngularSobolev.angularBesselDualEquiv E s)
          (RealAngularSobolev.angularBesselDualEquiv E s).symm α gradJ u₀ t -
        α • (RealAngularSobolev.angularBesselDualEquiv E s).symm
          (gradJ (Optimization.mirrorDescentTrajectory
            (RealAngularSobolev.angularBesselDualEquiv E s)
            (RealAngularSobolev.angularBesselDualEquiv E s).symm α gradJ u₀ t)) :=
  RealAngularSobolev.angularSobolevMirrorTrajectory_succ s α gradJ u₀ t

/-- Concrete $\mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`) specialization of the Sobolev mirror
descent trajectory equivalence. -/
theorem euclideanSobolevMirrorTrajectory_eq (d : ℕ) (s α : ℝ)
    (gradJ : RealAngularSobolev (EuclideanSpace ℝ (Fin d)) s →
      RealAngularSobolev (EuclideanSpace ℝ (Fin d)) (-s))
    (u₀ : RealAngularSobolev (EuclideanSpace ℝ (Fin d)) s) (t : ℕ) :
    Optimization.mirrorDescentTrajectory
        (RealAngularSobolev.angularBesselDualEquiv (EuclideanSpace ℝ (Fin d)) s)
        (RealAngularSobolev.angularBesselDualEquiv (EuclideanSpace ℝ (Fin d)) s).symm
        α gradJ u₀ (t + 1) =
      Optimization.mirrorDescentTrajectory
          (RealAngularSobolev.angularBesselDualEquiv (EuclideanSpace ℝ (Fin d)) s)
          (RealAngularSobolev.angularBesselDualEquiv (EuclideanSpace ℝ (Fin d)) s).symm
          α gradJ u₀ t -
        α • (RealAngularSobolev.angularBesselDualEquiv (EuclideanSpace ℝ (Fin d)) s).symm
          (gradJ (Optimization.mirrorDescentTrajectory
            (RealAngularSobolev.angularBesselDualEquiv (EuclideanSpace ℝ (Fin d)) s)
            (RealAngularSobolev.angularBesselDualEquiv (EuclideanSpace ℝ (Fin d)) s).symm
            α gradJ u₀ t)) :=
  angularSobolevMirrorTrajectory_eq s α gradJ u₀ t

end WholeSpaceSobolevMirror

section LowPassFilteringAndTruncation

/-- Analytical low-pass spectral filter properties of `ψ_s(r) = (1 + r ^ 2) ^ (-s)` (`0 < s`):
1. Unit DC gain `ψ_s(0) = 1` and low-frequency limit `lim_{r → 0} ψ_s(r) = 1`.
2. Strict high-frequency damping `0 < ψ_s(r) < 1` for every `r ≠ 0`.
3. Strict monotone decrease as frequency magnitude `r ≥ 0` grows.
4. High-frequency vanishing `lim_{r → +∞} ψ_s(r) = 0`. -/
theorem besselLowPass_filter_laws {s : ℝ} (hs : 0 < s) :
    Optimization.besselLowPassFilter s 0 = 1 ∧
      Tendsto (Optimization.besselLowPassFilter s) (𝓝 0) (𝓝 1) ∧
      (∀ r : ℝ, 0 < Optimization.besselLowPassFilter s r) ∧
      (∀ r : ℝ, r ≠ 0 → Optimization.besselLowPassFilter s r < 1) ∧
      StrictAntiOn (Optimization.besselLowPassFilter s) (Set.Ici 0) ∧
      Tendsto (Optimization.besselLowPassFilter s) atTop (𝓝 0) :=
  ⟨Optimization.besselLowPassFilter_zero s,
   Optimization.tendsto_besselLowPassFilter_nhds_zero s,
   Optimization.besselLowPassFilter_pos s,
   fun _ hr ↦ Optimization.besselLowPassFilter_lt_one hs hr,
   Optimization.besselLowPassFilter_strictAntiOn hs,
   Optimization.tendsto_besselLowPassFilter_atTop hs⟩

/-- Non-amplifying $L^2$ contraction `‖(I - Δ)^{-s} g‖_{L^2} ≤ ‖g‖_{L^2}` (`0 ≤ s`) on both the
torus $\mathbb{T}^d$ and whole space $E$. -/
theorem sobolevInverseMirror_L2_contraction {s : ℝ} (hs : 0 ≤ s) :
    (∀ (d : ℕ) (L : ℝ) [Fact (0 < L)] (g : UnitAddTorus.PeriodicRealSobolev d L 0),
      ‖UnitAddTorus.PeriodicRealSobolev.toLower (by linarith : 0 ≤ 2 * s)
          ((UnitAddTorus.periodicBesselEquiv d L (2 * s) s).symm (g.copy (by ring)))‖ ≤ ‖g‖) ∧
      (∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
          [MeasurableSpace E] [BorelSpace E] (g : RealAngularSobolev E 0),
        ‖RealAngularSobolev.toLower E (by linarith : 0 ≤ 2 * s)
            ((RealAngularSobolev.angularBesselEquiv E (2 * s) s).symm
              (g.copy (by ring)))‖ ≤ ‖g‖) :=
  ⟨fun _ _ _ g ↦ UnitAddTorus.norm_periodicBesselInv_toLower_le hs g,
   fun _ _ _ _ _ _ g ↦ RealAngularSobolev.norm_angularBesselInv_toLower_le hs g⟩

/-- FNO band-limited spectral truncation comparison: the difference between the continuous Sobolev
inverse mirror map `(I - Δ)^{-s} g` and its Fourier truncation `P_{\le K} (I - Δ)^{-s} g`
decays at rate `(1 + K²)^{-s} ‖g‖_{L²}` (`0 ≤ s`, `0 ≤ K`) on both $\mathbb{T}^d$ and $E$. -/
theorem sobolevInverseMirror_fno_truncation {s : ℝ} (hs : 0 ≤ s) {K : ℝ} (hK : 0 ≤ K) :
    (∀ (d : ℕ) (L : ℝ) [Fact (0 < L)] (g : UnitAddTorus.PeriodicRealSobolev d L 0),
      let u := (UnitAddTorus.periodicBesselEquiv d L (2 * s) s).symm (g.copy (by ring))
      let uL2 := UnitAddTorus.PeriodicRealSobolev.toLower (by linarith : 0 ≤ 2 * s) u
      ‖uL2 - UnitAddTorus.periodicRealFreqTrunc d L 0 K uL2‖ ≤
        (1 + K ^ 2) ^ (-s) * ‖g‖) ∧
      (∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
          [MeasurableSpace E] [BorelSpace E] (g : RealAngularSobolev E 0),
        let u := (RealAngularSobolev.angularBesselEquiv E (2 * s) s).symm (g.copy (by ring))
        let uL2 := RealAngularSobolev.toLower E (by linarith : 0 ≤ 2 * s) u
        ‖uL2 - RealAngularSobolev.angularFreqTrunc E 0 K uL2‖ ≤
          (1 + K ^ 2) ^ (-s) * ‖g‖) :=
  ⟨fun _ _ _ g ↦ UnitAddTorus.norm_sub_periodicRealFreqTrunc_besselInv_le hs K g,
   fun _ _ _ _ _ _ g ↦ RealAngularSobolev.norm_sub_angularFreqTrunc_besselInv_le hs hK g⟩

/-- Non-degenerate intended-domain witness in $H^s(\mathbb{R})$ verifying joint satisfiability of
the whole-space Sobolev mirror potential, Fenchel conjugate, and mirror step identities. -/
theorem sobolevMirror_gaussian_witness (s α : ℝ) :
    let u := angularGaussian s
    let g := angularGaussian (-s)
    u ≠ 0 ∧ g ≠ 0 ∧
      RealAngularSobolev.angularSobolevPotential ℝ s u = (1 / 2 : ℝ) * ‖u‖ ^ 2 ∧
      Optimization.realBilinFenchelConjugate (RealAngularSobolev.angularDualPairing ℝ s)
          (RealAngularSobolev.angularSobolevPotential ℝ s) g = (1 / 2 : ℝ) * ‖g‖ ^ 2 ∧
      Optimization.mirrorDescentStep (RealAngularSobolev.angularBesselDualEquiv ℝ s)
          (RealAngularSobolev.angularBesselDualEquiv ℝ s).symm α u g =
        u - α • (RealAngularSobolev.angularBesselDualEquiv ℝ s).symm g :=
  ⟨angularGaussian_ne_zero s,
   angularGaussian_ne_zero (-s),
   RealAngularSobolev.angularSobolevPotential_eq_half_norm_sq s (angularGaussian s),
   RealAngularSobolev.realBilinFenchelConjugate_angularSobolevPotential s (angularGaussian (-s)),
   RealAngularSobolev.angularSobolevMirrorStep_eq s α (angularGaussian s) (angularGaussian (-s))⟩

end LowPassFilteringAndTruncation

end Papers.arxiv_2607_01634
