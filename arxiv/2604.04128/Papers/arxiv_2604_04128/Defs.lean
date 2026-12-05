module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Jiménez-López, V. J.
   García-Garrido, "Quantization of Lagrangian Descriptors", arXiv:2604.04128,
   https://arxiv.org/abs/2604.04128. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Geometry.Symplectic.Hamiltonian.Basic
public import TauCeti.Geometry.Symplectic.StandardCompatible

/-!
# Definitions for Quantization of Lagrangian Descriptors

Core definitions for classical and quantum Lagrangian descriptors, natural Hamiltonian actions,
Lefschetz thimble expectation values, transverse invariant-manifold coordinates, and the 1-DoF
Hamiltonian saddle spectral decomposition.

## Main declarations

* `Papers.arxiv_2604_04128.hamiltonianFlowField`: Hamiltonian vector field on canonical phase
  space `V × V` induced by `TauCeti.stdSymplecticForm`.
* `Papers.arxiv_2604_04128.lagrangianDescriptor`: Classical Lagrangian descriptor functional
  `∫ t in (t₀ - T)..(t₀ + T), F (x t) t`.
* `Papers.arxiv_2604_04128.ldHalfNormIntegrand`: The `M_{1/2}` velocity-norm integrand
  `∑ i, |f x i| ^ (1 / 2 : ℝ)`.
* `Papers.arxiv_2604_04128.naturalHamiltonian` and
  `Papers.arxiv_2604_04128.configAction`: Natural mechanical Hamiltonian with mass matrix `M`
  and configuration-space action on `[-T, T]`.
* `Papers.arxiv_2604_04128.actionDifference`,
  `Papers.arxiv_2604_04128.thimbleExpectation`,
  `Papers.arxiv_2604_04128.transverseCoord`, and
  `Papers.arxiv_2604_04128.manifoldBroadening`: Path-integral thimble expectation and
  root-mean-square invariant manifold broadening.
* `Papers.arxiv_2604_04128.saddleHamiltonian`,
  `Papers.arxiv_2604_04128.unstableManifold`,
  `Papers.arxiv_2604_04128.stableManifold`,
  `Papers.arxiv_2604_04128.saddleConfigAction`,
  `Papers.arxiv_2604_04128.saddleSturmLiouvilleOp`,
  `Papers.arxiv_2604_04128.saddleWavenumber`,
  `Papers.arxiv_2604_04128.saddleEigenmode`,
  `Papers.arxiv_2604_04128.saddleModeVariance`,
  `Papers.arxiv_2604_04128.saddleThimbleMeasure`,
  `Papers.arxiv_2604_04128.saddleTransverseMode`, and
  `Papers.arxiv_2604_04128.saddleTransverseFluct`: 1-DoF saddle model and Dirichlet
  spectral-thimble objects.

## Source correspondence

* `final_version.tex` (`arXiv:2604.04128`):
  * Section 2, Eqs. (1)–(3).
  * Section 3, Eqs. (4)–(14) (`\label{eq:hamiltonian}` = Eq. (4),
    `\label{eq:deltaS}` = Eq. (7), `\label{eq:thimble_decomposition}` = Eq. (9),
    `\label{eq:quantum_expec}` = Eq. (10)).
  * Section 4, Eqs. (15)–(35) (`\label{eq:saddle}` = Eq. (15),
    `\label{eq:operator_saddle}` = Eq. (21), `\label{eq:spectral_expasion}` = Eq. (22),
    `\label{eq:width}` = Eq. (33), `\label{eq:ratio}` = Eq. (34)).
-/

@[expose] public section

namespace Papers.arxiv_2604_04128

open MeasureTheory ProbabilityTheory TauCeti

section ClassicalLD

/-- The Hamiltonian vector field on canonical phase space `V × V` with respect to
`TauCeti.stdSymplecticForm`. -/
noncomputable def hamiltonianFlowField {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (H : V × V → ℝ) (x : V × V) : V × V :=
  (stdSymplecticForm (V := V)).hamiltonianVectorField H x

theorem hamiltonianFlowField_def {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (H : V × V → ℝ) (x : V × V) :
    hamiltonianFlowField H x = (stdSymplecticForm (V := V)).hamiltonianVectorField H x :=
  rfl

/-- Classical Lagrangian descriptor `ℒ(x, t₀, T) = ∫_{t₀ - T}^{t₀ + T} F(x(t), t) dt` along a
trajectory `x : ℝ → S` with observable `F : S → ℝ → ℝ`, reference time `t₀`, and horizon `T`. -/
noncomputable def lagrangianDescriptor {S : Type*} (F : S → ℝ → ℝ) (x : ℝ → S)
    (t₀ T : ℝ) : ℝ :=
  ∫ t in (t₀ - T)..(t₀ + T), F (x t) t

theorem lagrangianDescriptor_def {S : Type*} (F : S → ℝ → ℝ) (x : ℝ → S) (t₀ T : ℝ) :
    lagrangianDescriptor F x t₀ T = ∫ t in (t₀ - T)..(t₀ + T), F (x t) t :=
  rfl

/-- The `M_{1/2}` velocity-norm integrand `∑ i, |f(x)_i|^{1/2}` on a finite-index state space. -/
noncomputable def ldHalfNormIntegrand {ι : Type*} [Fintype ι] {X : Type*}
    (f : X → ι → ℝ) (x : X) : ℝ :=
  ∑ i : ι, |f x i| ^ ((1 : ℝ) / 2)

theorem ldHalfNormIntegrand_def {ι : Type*} [Fintype ι] {X : Type*}
    (f : X → ι → ℝ) (x : X) :
    ldHalfNormIntegrand f x = ∑ i : ι, |f x i| ^ ((1 : ℝ) / 2) :=
  rfl

end ClassicalLD

section PathIntegralFormalism

/-- Natural mechanical Hamiltonian `H(q, p) = (1 / 2) pᵀ M⁻¹ p + V(q)` for a mass matrix `M` and
potential `V` on configuration space `Fin n → ℝ`. -/
noncomputable def naturalHamiltonian {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (V : (Fin n → ℝ) → ℝ) (qp : (Fin n → ℝ) × (Fin n → ℝ)) : ℝ :=
  (1 / 2 : ℝ) * dotProduct qp.2 (M⁻¹.mulVec qp.2) + V qp.1

theorem naturalHamiltonian_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (V : (Fin n → ℝ) → ℝ) (qp : (Fin n → ℝ) × (Fin n → ℝ)) :
    naturalHamiltonian M V qp =
      (1 / 2 : ℝ) * dotProduct qp.2 (M⁻¹.mulVec qp.2) + V qp.1 :=
  rfl

/-- Configuration-space action `S[q] = ∫_{-T}^{T} ((1 / 2) q̇(t)ᵀ M q̇(t) - V(q(t))) dt` over
`[-T, T]`. -/
noncomputable def configAction {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (V : (Fin n → ℝ) → ℝ) (q qDot : ℝ → Fin n → ℝ) (T : ℝ) : ℝ :=
  ∫ t in (-T)..T, ((1 / 2 : ℝ) * dotProduct (qDot t) (M.mulVec (qDot t)) - V (q t))

theorem configAction_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (V : (Fin n → ℝ) → ℝ) (q qDot : ℝ → Fin n → ℝ) (T : ℝ) :
    configAction M V q qDot T =
      ∫ t in (-T)..T, ((1 / 2 : ℝ) * dotProduct (qDot t) (M.mulVec (qDot t)) - V (q t)) :=
  rfl

/-- Action difference functional `ΔS[η; q_cl] = S[q_cl + η] - S[q_cl]` for a fluctuation `η`
around a reference trajectory `q_cl`. -/
noncomputable def actionDifference {P : Type*} [Add P] (S : P → ℝ) (qCl η : P) : ℝ :=
  S (qCl + η) - S qCl

@[simp]
theorem actionDifference_apply {P : Type*} [Add P] (S : P → ℝ) (qCl η : P) :
    actionDifference S qCl η = S (qCl + η) - S qCl :=
  rfl

/-- Normalized quantum expectation value over a finite collection of Lefschetz thimbles with
integer intersection weights `n_σ`, complex thimble weights `w_σ(y)`, and observable `O_σ(y)`. -/
noncomputable def thimbleExpectation {ι Y : Type*} [MeasurableSpace Y]
    (s : Finset ι) (μ : Measure Y) (n : ι → ℤ) (w : ι → Y → ℂ) (obs : ι → Y → ℂ) : ℂ :=
  (∑ σ ∈ s, (n σ : ℂ) * ∫ y, obs σ y * w σ y ∂μ) /
    (∑ σ ∈ s, (n σ : ℂ) * ∫ y, w σ y ∂μ)

theorem thimbleExpectation_def {ι Y : Type*} [MeasurableSpace Y]
    (s : Finset ι) (μ : Measure Y) (n : ι → ℤ) (w : ι → Y → ℂ) (obs : ι → Y → ℂ) :
    thimbleExpectation s μ n w obs =
      (∑ σ ∈ s, (n σ : ℂ) * ∫ y, obs σ y * w σ y ∂μ) /
        (∑ σ ∈ s, (n σ : ℂ) * ∫ y, w σ y ∂μ) :=
  rfl

/-- Normalized transverse coordinate `u(x, t) = g(x, t) / ‖∇_x g(x, t)‖` for a level-set function
`g : V → ℝ → ℝ` on an inner product space `V`. -/
noncomputable def transverseCoord {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (g : V → ℝ → ℝ) (x : V) (t : ℝ) : ℝ :=
  g x t / ‖fderiv ℝ (fun z ↦ g z t) x‖

theorem transverseCoord_def {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (g : V → ℝ → ℝ) (x : V) (t : ℝ) :
    transverseCoord g x t = g x t / ‖fderiv ℝ (fun z ↦ g z t) x‖ :=
  rfl

/-- Root-mean-square broadening `σ_rms = √((1 / (2T)) ∫_{-T}^{T} σ_u²(t) dt)` of an invariant
manifold over `[-T, T]`. -/
noncomputable def manifoldBroadening (sigmaSqU : ℝ → ℝ) (T : ℝ) : ℝ :=
  Real.sqrt ((1 / (2 * T)) * ∫ t in (-T)..T, sigmaSqU t)

theorem manifoldBroadening_def (sigmaSqU : ℝ → ℝ) (T : ℝ) :
    manifoldBroadening sigmaSqU T =
      Real.sqrt ((1 / (2 * T)) * ∫ t in (-T)..T, sigmaSqU t) :=
  rfl

end PathIntegralFormalism

section SaddleSystem

/-- Linearized 1-DoF Hamiltonian saddle `H(q, p) = (λ / 2) (p² - q²)` with rate `λ`. -/
noncomputable def saddleHamiltonian (lam : ℝ) (qp : ℝ × ℝ) : ℝ :=
  (lam / 2) * (qp.2 ^ 2 - qp.1 ^ 2)

@[simp]
theorem saddleHamiltonian_apply (lam q p : ℝ) :
    saddleHamiltonian lam (q, p) = (lam / 2) * (p ^ 2 - q ^ 2) :=
  rfl

/-- Unstable invariant manifold `𝒲^u = {(q, p) ∈ ℝ² | p = q}` of the 1-DoF saddle. -/
def unstableManifold : Set (ℝ × ℝ) :=
  {qp | qp.2 = qp.1}

@[simp]
theorem mem_unstableManifold_iff (qp : ℝ × ℝ) :
    qp ∈ unstableManifold ↔ qp.2 = qp.1 :=
  Iff.rfl

/-- Stable invariant manifold `𝒲^s = {(q, p) ∈ ℝ² | p = -q}` of the 1-DoF saddle. -/
def stableManifold : Set (ℝ × ℝ) :=
  {qp | qp.2 = -qp.1}

@[simp]
theorem mem_stableManifold_iff (qp : ℝ × ℝ) :
    qp ∈ stableManifold ↔ qp.2 = -qp.1 :=
  Iff.rfl

/-- Configuration-space action `S[q, q̇] = ∫_{-T}^{T} ((1 / (2λ)) q̇(t)² + (λ / 2) q(t)²) dt`
of the 1-DoF Hamiltonian saddle. -/
noncomputable def saddleConfigAction (lam T : ℝ) (q qDot : ℝ → ℝ) : ℝ :=
  ∫ t in (-T)..T, ((1 / (2 * lam)) * (qDot t) ^ 2 + (lam / 2) * (q t) ^ 2)

theorem saddleConfigAction_def (lam T : ℝ) (q qDot : ℝ → ℝ) :
    saddleConfigAction lam T q qDot =
      ∫ t in (-T)..T, ((1 / (2 * lam)) * (qDot t) ^ 2 + (lam / 2) * (q t) ^ 2) :=
  rfl

/-- Sturm-Liouville differential operator `𝒪(ϕ)(t) = -ϕ''(t) + λ² ϕ(t)` associated with saddle
fluctuations. -/
def saddleSturmLiouvilleOp (lam : ℝ) (phiDDot phi : ℝ → ℝ) (t : ℝ) : ℝ :=
  -phiDDot t + lam ^ 2 * phi t

@[simp]
theorem saddleSturmLiouvilleOp_apply (lam : ℝ) (phiDDot phi : ℝ → ℝ) (t : ℝ) :
    saddleSturmLiouvilleOp lam phiDDot phi t = -phiDDot t + lam ^ 2 * phi t :=
  rfl

/-- Dirichlet wavenumber `k_n = n π / (2T)` for mode index `n : ℕ` on `[-T, T]`. -/
noncomputable def saddleWavenumber (T : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) * Real.pi / (2 * T)

theorem saddleWavenumber_def (T : ℝ) (n : ℕ) :
    saddleWavenumber T n = (n : ℝ) * Real.pi / (2 * T) :=
  rfl

/-- Normalized Dirichlet eigenfunction `ϕ_n(t) = (1 / √T) sin(k_n (t + T))` of `𝒪` on `[-T, T]`. -/
noncomputable def saddleEigenmode (T : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  (1 / Real.sqrt T) * Real.sin (saddleWavenumber T n * (t + T))

theorem saddleEigenmode_def (T : ℝ) (n : ℕ) (t : ℝ) :
    saddleEigenmode T n t =
      (1 / Real.sqrt T) * Real.sin (saddleWavenumber T n * (t + T)) :=
  rfl

/-- Time derivative `ϕ̇_n(t) = (k_n / √T) cos(k_n (t + T))` of the `n`-th Dirichlet eigenmode. -/
noncomputable def saddleModeDeriv (T : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  (saddleWavenumber T n / Real.sqrt T) * Real.cos (saddleWavenumber T n * (t + T))

theorem saddleModeDeriv_def (T : ℝ) (n : ℕ) (t : ℝ) :
    saddleModeDeriv T n t =
      (saddleWavenumber T n / Real.sqrt T) * Real.cos (saddleWavenumber T n * (t + T)) :=
  rfl

/-- Variance `σ_n² = λ / (k_n² + λ²)` of the `n`-th Lefschetz thimble mode coordinate `y_n`. -/
noncomputable def saddleModeVariance (lam T : ℝ) (n : ℕ) : ℝ :=
  lam / (saddleWavenumber T n ^ 2 + lam ^ 2)

theorem saddleModeVariance_def (lam T : ℝ) (n : ℕ) :
    saddleModeVariance lam T n = lam / (saddleWavenumber T n ^ 2 + lam ^ 2) :=
  rfl

/-- Product Gaussian measure `⨂_{i=0}^{N-1} 𝒩(0, σ_{i+1}²)` on `Fin N → ℝ` governing the
`N`-mode steepest-descent thimble variables `(y_1, ..., y_N)`. -/
noncomputable def saddleThimbleMeasure (N : ℕ) (lam T : ℝ) : Measure (Fin N → ℝ) :=
  Measure.pi fun i : Fin N ↦ gaussianReal 0 (Real.toNNReal (saddleModeVariance lam T (i + 1)))

theorem saddleThimbleMeasure_def (N : ℕ) (lam T : ℝ) :
    saddleThimbleMeasure N lam T =
      Measure.pi fun i : Fin N ↦
        gaussianReal 0 (Real.toNNReal (saddleModeVariance lam T (i + 1))) :=
  rfl

/-- Mode projection `a_n^∓(t) = (1 / λ) ϕ̇_n(t) ∓ ϕ_n(t)` along the transverse direction to the
unstable (`sign = -1`) or stable (`sign = 1`) saddle manifold. -/
noncomputable def saddleTransverseMode (lam T : ℝ) (sign : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  (1 / lam) * saddleModeDeriv T n t + sign * saddleEigenmode T n t

theorem saddleTransverseMode_def (lam T : ℝ) (sign : ℝ) (n : ℕ) (t : ℝ) :
    saddleTransverseMode lam T sign n t =
      (1 / lam) * saddleModeDeriv T n t + sign * saddleEigenmode T n t :=
  rfl

/-- Complexified transverse fluctuation
`δu(y, t) = (e^{iπ/4} / √2) ∑_{i=0}^{N-1} y_i a_{i+1}(t)` truncated to `N` modes. -/
noncomputable def saddleTransverseFluct (N : ℕ) (lam T : ℝ) (sign : ℝ)
    (y : Fin N → ℝ) (t : ℝ) : ℂ :=
  (Complex.exp (Complex.I * Real.pi / 4) / Real.sqrt 2) *
    ∑ i : Fin N, (y i : ℂ) * (saddleTransverseMode lam T sign (i + 1) t : ℂ)

theorem saddleTransverseFluct_def (N : ℕ) (lam T : ℝ) (sign : ℝ)
    (y : Fin N → ℝ) (t : ℝ) :
    saddleTransverseFluct N lam T sign y t =
      (Complex.exp (Complex.I * Real.pi / 4) / Real.sqrt 2) *
        ∑ i : Fin N, (y i : ℂ) * (saddleTransverseMode lam T sign (i + 1) t : ℂ) :=
  rfl

end SaddleSystem

end Papers.arxiv_2604_04128
