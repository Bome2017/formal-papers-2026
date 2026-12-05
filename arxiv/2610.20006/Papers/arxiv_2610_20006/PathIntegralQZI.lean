module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Behtash, Syo Kamata,
   "Multi-Instantons and Exact-WKB Stokes Jumps in Multi-Well Quantum Mechanics",
   arXiv:2610.20006 (v1), https://arxiv.org/abs/2610.20006v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Papers.arxiv_2610_20006.Quantization
public import TauCeti.Analysis.Complex.LaplaceTransform
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Path-Integral Quasi-Zero-Mode Reduction, Laplace Factorization, and Gamma/Hankel Periods

This module formalizes the path-integral quasi-zero-mode (QZI) reduction of Section 5 and
Appendices B.1--B.3 of Behtash and Kamata (`arXiv:2610.20006v1`):

1. **Collective projector, Gram matrix, and parametrix Neumann series** (Sec. 5.2): finite-rank
   biorthogonal projectors $P_R, Q_R = 1 - P_R$ built from localized modes and the inverse Gram
   matrix, Neumann-series invertibility of a near-identity normal operator from a two-sided
   parametrix error bound, and the balanced cutoff $\ell_{\mathrm{cut}} = R/3$ whose error bound
   vanishes as $R \to \infty$.
2. **Harmonic oscillator propagator, Gel'fand--Yaglom ODE, and tail-overlap interaction**
   (Sec. 5.3, App. B.2--B.3): the Gel'fand--Yaglom solution $y(\tau) = \sinh(\omega\tau)/\omega$,
   exact Mehler propagator factorization, cancellation of the arbitrary reference frequency
   $\omega_{\mathrm{ref}}$ in the relative zero-point shift
   $\varrho_r = (\omega_r - \omega_{\mathrm{ref}})/2$ and spectral variable
   $\mu_v(s_\epsilon) = 1/2 - \epsilon/\omega_v$, exact Euclidean stress-energy, tail Wronskian,
   interaction action variation $\partial S_{\mathrm{int}}/\partial\tau = -\mathcal{H}_E$, and
   post-Laplace QZI stationarity.
3. **Laplace factorization, cutoff analyticity, and Gamma/Hankel periods** (Sec. 5.4--5.5,
   App. B.4): entire short-time cutoff differences via truncated Laplace transforms, Fubini
   Laplace convolution factorization, exact exponential substitution $z = \Lambda e^{-\omega\tau}$
   to the lower incomplete Gamma function $\gamma(\mu, M)$ and its semiclassical limit
   $M \to \infty$, and the raw repulsive, attractive, and Hankel periods with Euler reflection
   $J_{H,v} = 2\pi i / (\omega_v \Lambda^{\mu_v} \Gamma(1 - \mu_v))$.

## Main declarations

* `Papers.arxiv_2610_20006.gramMatrix`, `Papers.arxiv_2610_20006.collectiveProjector`,
  `Papers.arxiv_2610_20006.normalProjector`: finite-rank biorthogonal collective and normal
  projectors (`eq:GramMatrixPhysics`, `eq:ProjectorExplicit`).
* `Papers.arxiv_2610_20006.isUnit_of_parametrix_norm_lt_one`,
  `Papers.arxiv_2610_20006.parametrixBound`,
  `Papers.arxiv_2610_20006.parametrix_exponents_balanced`,
  `Papers.arxiv_2610_20006.tendsto_parametrixBound_third`: Neumann-series invertibility and
  cutoff optimization at $\ell_{\mathrm{cut}} = R / 3$ (`eq:parametrixError`).
* `Papers.arxiv_2610_20006.gelfandYaglomSol`, `Papers.arxiv_2610_20006.mehlerPropagator`,
  `Papers.arxiv_2610_20006.mehlerPropagator_mul_sqrt_one_sub`: Gel'fand--Yaglom ODE and exact
  Mehler propagator factorization (`eq:MehlerExact`, `eq:MehlerAsymptotic`).
* `Papers.arxiv_2610_20006.relZeroPoint`, `Papers.arxiv_2610_20006.spectralLaplaceVar`,
  `Papers.arxiv_2610_20006.qziMu`, `Papers.arxiv_2610_20006.qziMu_at_spectralPole`:
  reference frequency cancellation (`eq:rhoDef`, `eq:KernelProduct`, `eq:sEnergyRelation`,
  `eq:muHarmonicDerivation`).
* `Papers.arxiv_2610_20006.tailLeft`, `Papers.arxiv_2610_20006.tailRight`,
  `Papers.arxiv_2610_20006.tailSum`, `Papers.arxiv_2610_20006.euclideanStress_tailSum`,
  `Papers.arxiv_2610_20006.tailWronskian_eq`,
  `Papers.arxiv_2610_20006.hasDerivAt_tailInteraction`,
  `Papers.arxiv_2610_20006.qzi_stationary_point`: exact tail overlap, Euclidean stress-energy,
  Wronskian, and QZI stationarity (`eq:tails`, `eq:EuclideanStress`, `eq:actionVariation`,
  `eq:tailInteraction`, `eq:appWronskian`, `eq:QZICriticalInfinityPhysics`).
* `Papers.arxiv_2610_20006.laplace_sub_eq_intervalIntegral_of_eqOn_Ioi`,
  `Papers.arxiv_2610_20006.differentiable_laplace_cutoff_diff`,
  `Papers.arxiv_2610_20006.laplace_convolution_eq_mul`: entire short-time cutoff difference and
  Laplace convolution factorization (`eq:LaplaceFactorization`, `eq:appBionIntegral`).
* `Papers.arxiv_2610_20006.integral_Ioi_exp_qzi_eq_lowerIncompleteGamma`,
  `Papers.arxiv_2610_20006.tendsto_repPeriodCutoff_atTop`: exponential change of variables to
  the lower incomplete Gamma function and its $M \to \infty$ limit (`eq:ychange`,
  `eq:GammaReduction`, `eq:incompleteGamma`, `eq:JT`).
* `Papers.arxiv_2610_20006.rawRepPeriod`, `Papers.arxiv_2610_20006.rawAttPeriod`,
  `Papers.arxiv_2610_20006.rawHankelPeriod`, `Papers.arxiv_2610_20006.rawHankelPeriod_eq`:
  raw repulsive/attractive/Hankel periods and Euler reflection identity (`eq:JT`, `eq:JNplus`,
  `eq:JNminus`, `eq:HankelLoop`, `eq:rawHankelReflection`).

## Source correspondence

Corresponds to `arXiv:2610.20006v1`, `ddp_qmi_matching_final_v1.tex`:
- Section 5.2 (`subsec:collectiveNormal`), Eqs. `eq:GramMatrixPhysics`, `eq:ProjectorExplicit`,
  `eq:parametrixError`;
- Section 5.3 (`subsec:QZIaction`), Eqs. `eq:tails`, `eq:MehlerAsymptotic`, `eq:rhoDef`,
  `eq:EuclideanStress`, `eq:actionVariation`, `eq:tailInteraction`, `eq:KernelProduct`,
  `eq:QZICriticalInfinityPhysics`;
- Section 5.4 (`subsec:laplaceFactorization`), Eqs. `eq:LaplaceFactorization`, `eq:sEnergyRelation`,
  `eq:muHarmonicDerivation`;
- Section 5.5 (`subsec:gammaPeriods`), Eqs. `eq:ychange`, `eq:GammaReduction`, `eq:incompleteGamma`,
  `eq:JT`, `eq:JNplus`, `eq:JNminus`;
- Section 6.1 (`subsec:weberMatching`), Eqs. `eq:HankelLoop`, `eq:rawHankelReflection`;
- Appendices B.2--B.4 (`app:harmonic`, `app:tail`, `app:dwExample`), Eqs. `eq:MehlerExact`,
  `eq:appWronskian`, `eq:appBionIntegral`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_20006

open Filter Finset MeasureTheory Set
open scoped Complex Topology

/-! ### Part 1: Collective projector, Gram matrix, and parametrix Neumann series -/

section CollectiveProjector

variable {R : Type*} [CommRing R] {V : Type*} [AddCommGroup V] [Module R V]

/-- Finite-rank Gram matrix $G_{ij} = \langle \Psi_i, \Phi_j \rangle$ built from localized right
modes `Φ` and dual linear functionals `Ψ` (`eq:GramMatrixPhysics`). -/
def gramMatrix {m : ℕ} (Φ : Fin m → V) (Ψ : Fin m → (V →ₗ[R] R)) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j ↦ Ψ i (Φ j)

theorem gramMatrix_def {m : ℕ} (Φ : Fin m → V) (Ψ : Fin m → (V →ₗ[R] R)) :
    gramMatrix Φ Ψ = Matrix.of fun i j ↦ Ψ i (Φ j) := rfl

@[simp]
theorem gramMatrix_apply {m : ℕ} (Φ : Fin m → V) (Ψ : Fin m → (V →ₗ[R] R)) (i j : Fin m) :
    gramMatrix Φ Ψ i j = Ψ i (Φ j) := rfl

/-- Explicit finite-rank collective projector
$P_R f = \sum_{i,j=1}^m (G^{-1})_{ij} \langle \Psi_j, f \rangle \Phi_i$
(`eq:ProjectorExplicit`). -/
def collectiveProjector {m : ℕ} (Φ : Fin m → V) (Ψ : Fin m → (V →ₗ[R] R))
    (G_inv : Matrix (Fin m) (Fin m) R) : V →ₗ[R] V where
  toFun f := ∑ i : Fin m, ∑ j : Fin m, (G_inv i j) • (Ψ j f) • Φ i
  map_add' f g := by
    simp only [map_add, add_smul, smul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [map_smul, smul_eq_mul, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul, smul_smul, smul_smul]
    congr 1
    ring

theorem collectiveProjector_def {m : ℕ} (Φ : Fin m → V) (Ψ : Fin m → (V →ₗ[R] R))
    (G_inv : Matrix (Fin m) (Fin m) R) (f : V) :
    collectiveProjector Φ Ψ G_inv f =
      ∑ i : Fin m, ∑ j : Fin m, (G_inv i j) • (Ψ j f) • Φ i := rfl

/-- Complementary normal-fluctuation projector $Q_R = 1 - P_R$ (`eq:ProjectorExplicit`). -/
def normalProjector {m : ℕ} (Φ : Fin m → V) (Ψ : Fin m → (V →ₗ[R] R))
    (G_inv : Matrix (Fin m) (Fin m) R) : V →ₗ[R] V :=
  LinearMap.id - collectiveProjector Φ Ψ G_inv

theorem normalProjector_def {m : ℕ} (Φ : Fin m → V) (Ψ : Fin m → (V →ₗ[R] R))
    (G_inv : Matrix (Fin m) (Fin m) R) :
    normalProjector Φ Ψ G_inv = LinearMap.id - collectiveProjector Φ Ψ G_inv := rfl

/-- The collective projector fixes every localized right mode $\Phi_k$ (`eq:ProjectorExplicit`). -/
theorem collectiveProjector_apply_mode {m : ℕ} (Φ : Fin m → V) (Ψ : Fin m → (V →ₗ[R] R))
    (G_inv : Matrix (Fin m) (Fin m) R) (hG : G_inv * gramMatrix Φ Ψ = 1) (k : Fin m) :
    collectiveProjector Φ Ψ G_inv (Φ k) = Φ k := by
  rw [collectiveProjector_def]
  have hterm : ∀ i : Fin m,
      (∑ j : Fin m, (G_inv i j) • (Ψ j (Φ k)) • Φ i) =
        (if i = k then (1 : R) else 0) • Φ i := by
    intro i
    have hmul : (∑ j : Fin m, G_inv i j * Ψ j (Φ k)) = if i = k then (1 : R) else 0 := by
      have h := congrFun (congrFun hG i) k
      simpa [Matrix.mul_apply, gramMatrix_apply, Matrix.one_apply] using h
    rw [← hmul, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul]
  simp_rw [hterm, ite_smul, one_smul, zero_smul]
  simp

/-- The normal projector annihilates every localized right mode $\Phi_k$. -/
theorem normalProjector_apply_mode {m : ℕ} (Φ : Fin m → V) (Ψ : Fin m → (V →ₗ[R] R))
    (G_inv : Matrix (Fin m) (Fin m) R) (hG : G_inv * gramMatrix Φ Ψ = 1) (k : Fin m) :
    normalProjector Φ Ψ G_inv (Φ k) = 0 := by
  rw [normalProjector_def, LinearMap.sub_apply, LinearMap.id_apply,
    collectiveProjector_apply_mode Φ Ψ G_inv hG k, sub_self]

/-- Idempotency $P_R^2 = P_R$ of the collective projector (`eq:ProjectorExplicit`). -/
theorem collectiveProjector_idempotent {m : ℕ} (Φ : Fin m → V) (Ψ : Fin m → (V →ₗ[R] R))
    (G_inv : Matrix (Fin m) (Fin m) R) (hG : G_inv * gramMatrix Φ Ψ = 1) :
    (collectiveProjector Φ Ψ G_inv).comp (collectiveProjector Φ Ψ G_inv) =
      collectiveProjector Φ Ψ G_inv := by
  ext f
  simp only [LinearMap.comp_apply]
  rw [collectiveProjector_def Φ Ψ G_inv f, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, map_smul, collectiveProjector_apply_mode Φ Ψ G_inv hG i]

/-- Idempotency $Q_R^2 = Q_R$ of the normal projector. -/
theorem normalProjector_idempotent {m : ℕ} (Φ : Fin m → V) (Ψ : Fin m → (V →ₗ[R] R))
    (G_inv : Matrix (Fin m) (Fin m) R) (hG : G_inv * gramMatrix Φ Ψ = 1) :
    (normalProjector Φ Ψ G_inv).comp (normalProjector Φ Ψ G_inv) =
      normalProjector Φ Ψ G_inv := by
  rw [normalProjector_def, LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.comp_sub,
    LinearMap.id_comp, LinearMap.comp_id, collectiveProjector_idempotent Φ Ψ G_inv hG]
  ext f
  simp

/-- Orthogonality $P_R Q_R = 0$ of the collective and normal projectors. -/
theorem collectiveProjector_comp_normalProjector {m : ℕ} (Φ : Fin m → V)
    (Ψ : Fin m → (V →ₗ[R] R)) (G_inv : Matrix (Fin m) (Fin m) R)
    (hG : G_inv * gramMatrix Φ Ψ = 1) :
    (collectiveProjector Φ Ψ G_inv).comp (normalProjector Φ Ψ G_inv) = 0 := by
  rw [normalProjector_def, LinearMap.comp_sub, LinearMap.comp_id,
    collectiveProjector_idempotent Φ Ψ G_inv hG, sub_self]

/-- Orthogonality $Q_R P_R = 0$ of the normal and collective projectors. -/
theorem normalProjector_comp_collectiveProjector {m : ℕ} (Φ : Fin m → V)
    (Ψ : Fin m → (V →ₗ[R] R)) (G_inv : Matrix (Fin m) (Fin m) R)
    (hG : G_inv * gramMatrix Φ Ψ = 1) :
    (normalProjector Φ Ψ G_inv).comp (collectiveProjector Φ Ψ G_inv) = 0 := by
  rw [normalProjector_def, LinearMap.sub_comp, LinearMap.id_comp,
    collectiveProjector_idempotent Φ Ψ G_inv hG, sub_self]

end CollectiveProjector

section ParametrixNeumann

/-- Neumann-series invertibility from a two-sided parametrix error bound: if
$\|N A_R - 1\| + \|A_R N - 1\| < 1$ in a complete normed ring, then $N$ is a unit
(`eq:parametrixError`). -/
theorem isUnit_of_parametrix_norm_lt_one {A : Type*} [NormedRing A] [CompleteSpace A]
    {N A_R : A} (h : ‖N * A_R - 1‖ + ‖A_R * N - 1‖ < 1) :
    IsUnit N := by
  have hR : ‖1 - N * A_R‖ < 1 := by
    rw [norm_sub_rev]
    linarith [norm_nonneg (A_R * N - 1)]
  have hL : ‖1 - A_R * N‖ < 1 := by
    rw [norm_sub_rev]
    linarith [norm_nonneg (N * A_R - 1)]
  let uR : Aˣ := Units.oneSub (1 - N * A_R) hR
  let uL : Aˣ := Units.oneSub (1 - A_R * N) hL
  have huR : (uR : A) = N * A_R := by
    change 1 - (1 - N * A_R) = N * A_R
    abel
  have huL : (uL : A) = A_R * N := by
    change 1 - (1 - A_R * N) = A_R * N
    abel
  rw [isUnit_iff_exists_and_exists]
  refine ⟨⟨A_R * (↑(uR⁻¹) : A), ?_⟩, ⟨(↑(uL⁻¹) : A) * A_R, ?_⟩⟩
  · rw [← mul_assoc, ← huR, Units.mul_inv]
  · rw [mul_assoc, ← huL, Units.inv_mul]

/-- Schematic two-sided parametrix error bound
$C(\ell^{-1} + e^{-\omega \ell} + e^{-\omega (R - 2\ell)})$ (`eq:parametrixError`). -/
noncomputable def parametrixBound (C ω R ℓ : ℝ) : ℝ :=
  C * (ℓ⁻¹ + Real.exp (-ω * ℓ) + Real.exp (-ω * (R - 2 * ℓ)))

theorem parametrixBound_def (C ω R ℓ : ℝ) :
    parametrixBound C ω R ℓ =
      C * (ℓ⁻¹ + Real.exp (-ω * ℓ) + Real.exp (-ω * (R - 2 * ℓ))) := rfl

/-- At the balanced cutoff $\ell_{\mathrm{cut}} = R / 3$, the two exponential error exponents
coincide (`eq:parametrixError`). -/
theorem parametrix_exponents_balanced (ω R : ℝ) :
    ω * (R / 3) = ω * (R - 2 * (R / 3)) := by
  ring

/-- Simplified parametrix error bound at $\ell_{\mathrm{cut}} = R / 3$ (`eq:parametrixError`). -/
theorem parametrixBound_third (C ω R : ℝ) :
    parametrixBound C ω R (R / 3) = C * (3 / R + 2 * Real.exp (-ω * R / 3)) := by
  rw [parametrixBound_def]
  have h1 : (R / 3)⁻¹ = 3 / R := by rw [inv_div]
  have h2 : -ω * (R / 3) = -ω * R / 3 := by ring
  have h3 : -ω * (R - 2 * (R / 3)) = -ω * R / 3 := by ring
  rw [h1, h2, h3]
  ring

/-- As the minimal separation $R \to \infty$ with $\omega > 0$, the balanced parametrix error bound
tends to $0$ (`eq:parametrixError`). -/
theorem tendsto_parametrixBound_third (C : ℝ) {ω : ℝ} (hω : 0 < ω) :
    Tendsto (fun R : ℝ ↦ parametrixBound C ω R (R / 3)) atTop (𝓝 0) := by
  simp_rw [parametrixBound_third]
  have hinv : Tendsto (fun R : ℝ ↦ 3 / R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hexpArg : Tendsto (fun R : ℝ ↦ -ω * R / 3) atTop atBot := by
    have hmul : Tendsto (fun R : ℝ ↦ (-(ω / 3)) * R) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
    refine hmul.congr fun R ↦ by ring
  have hexp : Tendsto (fun R : ℝ ↦ 2 * Real.exp (-ω * R / 3)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp hexpArg).const_mul (2 : ℝ)
  simpa using (hinv.add hexp).const_mul C

/-- For sufficiently large separation $R$ and any $\omega > 0$, the balanced parametrix bound
becomes strictly smaller than $1$, ensuring Neumann-series invertibility (`eq:parametrixError`). -/
theorem eventually_parametrixBound_third_lt_one (C : ℝ) {ω : ℝ} (hω : 0 < ω) :
    ∀ᶠ R : ℝ in atTop, parametrixBound C ω R (R / 3) < 1 :=
  (tendsto_parametrixBound_third C hω).eventually (gt_mem_nhds zero_lt_one)

end ParametrixNeumann

/-! ### Part 2: Harmonic oscillator propagator, Gel'fand--Yaglom, and tail-overlap interaction -/

section HarmonicAndTails

/-- Gel'fand--Yaglom solution $y(\tau) = \sinh(\omega \tau) / \omega$ of
$\ddot y = \omega^2 y$, $y(0) = 0$, $\dot y(0) = 1$ (`eq:MehlerExact`). -/
noncomputable def gelfandYaglomSol (ω τ : ℝ) : ℝ :=
  Real.sinh (ω * τ) / ω

theorem gelfandYaglomSol_def (ω τ : ℝ) :
    gelfandYaglomSol ω τ = Real.sinh (ω * τ) / ω := rfl

@[simp]
theorem gelfandYaglomSol_zero (ω : ℝ) :
    gelfandYaglomSol ω 0 = 0 := by
  simp [gelfandYaglomSol_def]

theorem hasDerivAt_gelfandYaglomSol {ω : ℝ} (hω : ω ≠ 0) (τ : ℝ) :
    HasDerivAt (gelfandYaglomSol ω) (Real.cosh (ω * τ)) τ := by
  have h1 : HasDerivAt (fun t : ℝ ↦ ω * t) ω τ := by
    simpa using (hasDerivAt_id τ).const_mul ω
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.sinh (ω * t)) (Real.cosh (ω * τ) * ω) τ :=
    (Real.hasDerivAt_sinh (ω * τ)).comp τ h1
  have h3 : HasDerivAt (fun t : ℝ ↦ Real.sinh (ω * t) / ω) ((Real.cosh (ω * τ) * ω) / ω) τ :=
    h2.div_const ω
  have heq : (fun t : ℝ ↦ Real.sinh (ω * t) / ω) = gelfandYaglomSol ω := rfl
  rw [heq, mul_div_cancel_right₀ _ hω] at h3
  exact h3

/-- Initial velocity $\dot y(0) = 1$ of the Gel'fand--Yaglom solution (`eq:MehlerExact`). -/
theorem deriv_gelfandYaglomSol_zero {ω : ℝ} (hω : ω ≠ 0) :
    deriv (gelfandYaglomSol ω) 0 = 1 := by
  simpa using (hasDerivAt_gelfandYaglomSol hω 0).deriv

/-- Second-order linear ODE $\ddot y(\tau) = \omega^2 y(\tau)$ for the Gel'fand--Yaglom solution
(`eq:MehlerExact`). -/
theorem deriv_deriv_gelfandYaglomSol {ω : ℝ} (hω : ω ≠ 0) (τ : ℝ) :
    deriv (deriv (gelfandYaglomSol ω)) τ = ω ^ 2 * gelfandYaglomSol ω τ := by
  have hd : deriv (gelfandYaglomSol ω) = fun t ↦ Real.cosh (ω * t) :=
    funext fun t ↦ (hasDerivAt_gelfandYaglomSol hω t).deriv
  rw [hd]
  have h1 : HasDerivAt (fun t : ℝ ↦ ω * t) ω τ := by
    simpa using (hasDerivAt_id τ).const_mul ω
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.cosh (ω * t)) (Real.sinh (ω * τ) * ω) τ :=
    (Real.hasDerivAt_cosh (ω * τ)).comp τ h1
  rw [h2.deriv, gelfandYaglomSol_def]
  field_simp [hω]

/-- Diagonal Euclidean harmonic oscillator Mehler propagator
$K(0, 0; \tau) = \sqrt{\omega / (2 \pi \hbar \sinh(\omega \tau))}$ (`eq:MehlerExact`). -/
noncomputable def mehlerPropagator (ω ℏ τ : ℝ) : ℝ :=
  Real.sqrt (ω / (2 * Real.pi * ℏ * Real.sinh (ω * τ)))

theorem mehlerPropagator_def (ω ℏ τ : ℝ) :
    mehlerPropagator ω ℏ τ = Real.sqrt (ω / (2 * Real.pi * ℏ * Real.sinh (ω * τ))) := rfl

/-- Exact algebraic factorization of the diagonal Mehler propagator into its ground-state decay
and excited-state correction factor (`eq:MehlerAsymptotic`). -/
theorem mehlerPropagator_mul_sqrt_one_sub {ω ℏ τ : ℝ} (hω : 0 < ω) (hℏ : 0 < ℏ) (hτ : 0 < τ) :
    mehlerPropagator ω ℏ τ * Real.sqrt (1 - Real.exp (-2 * ω * τ)) =
      Real.sqrt (ω / (Real.pi * ℏ)) * Real.exp (-ω * τ / 2) := by
  have hωτ : 0 < ω * τ := mul_pos hω hτ
  have hsinh_pos : 0 < Real.sinh (ω * τ) := Real.sinh_pos_iff.mpr hωτ
  have hexp_lt : Real.exp (-2 * ω * τ) < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith
  have h1sub_pos : 0 < 1 - Real.exp (-2 * ω * τ) := sub_pos.mpr hexp_lt
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsinh_id : 2 * Real.sinh (ω * τ) = Real.exp (ω * τ) * (1 - Real.exp (-2 * ω * τ)) := by
    rw [Real.sinh_eq]
    have hmul : Real.exp (ω * τ) * Real.exp (-2 * ω * τ) = Real.exp (-(ω * τ)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc 2 * ((Real.exp (ω * τ) - Real.exp (-(ω * τ))) / 2)
        = Real.exp (ω * τ) - Real.exp (-(ω * τ)) := by ring
      _ = Real.exp (ω * τ) - Real.exp (ω * τ) * Real.exp (-2 * ω * τ) := by rw [hmul]
      _ = Real.exp (ω * τ) * (1 - Real.exp (-2 * ω * τ)) := by ring
  have hrad : ω / (2 * Real.pi * ℏ * Real.sinh (ω * τ)) * (1 - Real.exp (-2 * ω * τ)) =
      (ω / (Real.pi * ℏ)) * (Real.exp (-ω * τ / 2)) ^ 2 := by
    have hsq : (Real.exp (-ω * τ / 2)) ^ 2 = (Real.exp (ω * τ))⁻¹ := by
      rw [← Real.exp_nat_mul, ← Real.exp_neg]
      congr 1
      ring
    rw [hsq]
    have hden : 2 * Real.pi * ℏ * Real.sinh (ω * τ) =
        Real.pi * ℏ * (Real.exp (ω * τ) * (1 - Real.exp (-2 * ω * τ))) := by
      calc 2 * Real.pi * ℏ * Real.sinh (ω * τ)
          = Real.pi * ℏ * (2 * Real.sinh (ω * τ)) := by ring
        _ = Real.pi * ℏ * (Real.exp (ω * τ) * (1 - Real.exp (-2 * ω * τ))) := by rw [hsinh_id]
    rw [hden]
    have h1sub_ne : 1 - Real.exp (-2 * ω * τ) ≠ 0 := h1sub_pos.ne'
    rw [div_mul_eq_mul_div, ← mul_assoc (Real.pi * ℏ), mul_div_mul_right _ _ h1sub_ne,
      div_mul_eq_div_div, div_eq_mul_inv]
  rw [mehlerPropagator_def, ← Real.sqrt_mul (by positivity), hrad,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (Real.exp_pos _).le]

/-- Relative zero-point energy shift $\varrho = (\omega - \omega_{\mathrm{ref}}) / 2$
(`eq:rhoDef`). -/
noncomputable def relZeroPoint (ω ω_ref : ℝ) : ℝ :=
  (ω - ω_ref) / 2

theorem relZeroPoint_def (ω ω_ref : ℝ) :
    relZeroPoint ω ω_ref = (ω - ω_ref) / 2 := rfl

/-- Splitting the product of ground-state factors against an arbitrary reference frequency
$\omega_{\mathrm{ref}}$ (`eq:KernelProduct`). -/
theorem prod_exp_neg_half_eq_ref_mul {ι : Type*} (s : Finset ι) (ω τ : ι → ℝ) (ω_ref : ℝ) :
    (∏ r ∈ s, Real.exp (-(ω r) * (τ r) / 2)) =
      Real.exp (-ω_ref * (∑ r ∈ s, τ r) / 2) *
        ∏ r ∈ s, Real.exp (-(relZeroPoint (ω r) ω_ref) * (τ r)) := by
  rw [← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add]
  congr 1
  rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [relZeroPoint_def]
  ring

/-- Spectral Laplace pole location $s_\epsilon = \omega_{\mathrm{ref}} / 2 - \epsilon$
(`eq:sEnergyRelation`). -/
noncomputable def spectralLaplaceVar (ω_ref ε : ℂ) : ℂ :=
  ω_ref / 2 - ε

theorem spectralLaplaceVar_def (ω_ref ε : ℂ) :
    spectralLaplaceVar ω_ref ε = ω_ref / 2 - ε := rfl

/-- Single-separation QZI parameter $\mu(s) = (s + \varrho) / \omega$ (`eq:oneGapIntegralTau`). -/
noncomputable def qziMu (ω s ϱ : ℂ) : ℂ :=
  (s + ϱ) / ω

theorem qziMu_def (ω s ϱ : ℂ) :
    qziMu ω s ϱ = (s + ϱ) / ω := rfl

/-- Exact cancellation of the reference frequency $\omega_{\mathrm{ref}}$ at the spectral pole:
$\mu_v(s_\epsilon) = 1 / 2 - \epsilon / \omega_v$ (`eq:muHarmonicDerivation`). -/
theorem qziMu_at_spectralPole {ω : ℂ} (hω : ω ≠ 0) (ω_ref ε : ℂ) :
    qziMu ω (spectralLaplaceVar ω_ref ε) ((ω - ω_ref) / 2) = 1 / 2 - ε / ω := by
  rw [qziMu_def, spectralLaplaceVar_def]
  field_simp [hω]
  ring

/-- Left exponentially decaying tail $\xi_-(\sigma) = \alpha_- e^{-\omega \sigma}$ (`eq:tails`). -/
noncomputable def tailLeft (α_m ω σ : ℝ) : ℝ :=
  α_m * Real.exp (-ω * σ)

theorem tailLeft_def (α_m ω σ : ℝ) :
    tailLeft α_m ω σ = α_m * Real.exp (-ω * σ) := rfl

/-- Right exponentially decaying tail $\xi_+(\sigma) = \alpha_+ e^{\omega (\sigma - \tau)}$
(`eq:tails`). -/
noncomputable def tailRight (α_p ω τ σ : ℝ) : ℝ :=
  α_p * Real.exp (ω * (σ - τ))

theorem tailRight_def (α_p ω τ σ : ℝ) :
    tailRight α_p ω τ σ = α_p * Real.exp (ω * (σ - τ)) := rfl

/-- Combined linearized tail profile $\xi(\sigma) = \xi_-(\sigma) + \xi_+(\sigma)$ (`eq:tails`). -/
noncomputable def tailSum (α_m α_p ω τ σ : ℝ) : ℝ :=
  tailLeft α_m ω σ + tailRight α_p ω τ σ

theorem tailSum_def (α_m α_p ω τ σ : ℝ) :
    tailSum α_m α_p ω τ σ = tailLeft α_m ω σ + tailRight α_p ω τ σ := rfl

/-- The tail overlap product $\xi_-(\sigma)\xi_+(\sigma) = \alpha_- \alpha_+ e^{-\omega\tau}$ is
independent of the matching point $\sigma$ (`eq:tails`). -/
theorem tailLeft_mul_tailRight (α_m α_p ω τ σ : ℝ) :
    tailLeft α_m ω σ * tailRight α_p ω τ σ = α_m * α_p * Real.exp (-ω * τ) := by
  rw [tailLeft_def, tailRight_def]
  calc α_m * Real.exp (-ω * σ) * (α_p * Real.exp (ω * (σ - τ)))
      = α_m * α_p * (Real.exp (-ω * σ) * Real.exp (ω * (σ - τ))) := by ring
    _ = α_m * α_p * Real.exp (-ω * τ) := by
      rw [← Real.exp_add]
      congr 2
      ring

theorem hasDerivAt_tailLeft (α_m ω σ : ℝ) :
    HasDerivAt (tailLeft α_m ω) (-ω * tailLeft α_m ω σ) σ := by
  have h1 : HasDerivAt (fun s : ℝ ↦ -ω * s) (-ω) σ := by
    simpa using (hasDerivAt_id σ).const_mul (-ω)
  have h2 : HasDerivAt (fun s : ℝ ↦ α_m * Real.exp (-ω * s))
      (α_m * (Real.exp (-ω * σ) * (-ω))) σ :=
    ((Real.hasDerivAt_exp (-ω * σ)).comp σ h1).const_mul α_m
  have hval : α_m * (Real.exp (-ω * σ) * (-ω)) = -ω * tailLeft α_m ω σ := by
    rw [tailLeft_def]
    ring
  rw [hval] at h2
  exact h2

theorem hasDerivAt_tailRight (α_p ω τ σ : ℝ) :
    HasDerivAt (tailRight α_p ω τ) (ω * tailRight α_p ω τ σ) σ := by
  have h1 : HasDerivAt (fun s : ℝ ↦ ω * (s - τ)) ω σ := by
    simpa using ((hasDerivAt_id σ).sub_const τ).const_mul ω
  have h2 : HasDerivAt (fun s : ℝ ↦ α_p * Real.exp (ω * (s - τ)))
      (α_p * (Real.exp (ω * (σ - τ)) * ω)) σ :=
    (h1.exp).const_mul α_p
  have hval : α_p * (Real.exp (ω * (σ - τ)) * ω) = ω * tailRight α_p ω τ σ := by
    rw [tailRight_def]
    ring
  rw [hval] at h2
  exact h2

/-- Exact Euclidean stress-energy in the quadratic overlap region:
$\mathcal{H}_E = \tfrac{1}{2}\dot\xi^2 - \tfrac{1}{2}\omega^2\xi^2
= -2\omega^2 \alpha_- \alpha_+ e^{-\omega\tau}$, independent of $\sigma$
(`eq:EuclideanStress`). -/
theorem euclideanStress_tailSum (α_m α_p ω τ σ : ℝ) :
    (1 / 2 : ℝ) * (deriv (tailSum α_m α_p ω τ) σ) ^ 2 -
        (1 / 2 : ℝ) * ω ^ 2 * (tailSum α_m α_p ω τ σ) ^ 2 =
      -2 * ω ^ 2 * α_m * α_p * Real.exp (-ω * τ) := by
  have hd : deriv (tailSum α_m α_p ω τ) σ =
      -ω * tailLeft α_m ω σ + ω * tailRight α_p ω τ σ :=
    ((hasDerivAt_tailLeft α_m ω σ).add (hasDerivAt_tailRight α_p ω τ σ)).deriv
  rw [hd, tailSum_def]
  have hov := tailLeft_mul_tailRight α_m α_p ω τ σ
  linear_combination (-2 * ω ^ 2) * hov

/-- Exact tail Wronskian giving the leading two-profile interaction action:
$\dot\xi_-(\sigma)\xi_+(\sigma) - \xi_-(\sigma)\dot\xi_+(\sigma)
= -2\omega \alpha_- \alpha_+ e^{-\omega\tau}$, independent of $\sigma$
(`eq:appWronskian`, `eq:tailInteraction`). -/
theorem tailWronskian_eq (α_m α_p ω τ σ : ℝ) :
    deriv (tailLeft α_m ω) σ * tailRight α_p ω τ σ -
        tailLeft α_m ω σ * deriv (tailRight α_p ω τ) σ =
      -2 * ω * α_m * α_p * Real.exp (-ω * τ) := by
  rw [(hasDerivAt_tailLeft α_m ω σ).deriv, (hasDerivAt_tailRight α_p ω τ σ).deriv]
  have hov := tailLeft_mul_tailRight α_m α_p ω τ σ
  linear_combination (-2 * ω) * hov

/-- Variation of the tail interaction action with respect to separation satisfies
$\partial S_{\mathrm{int}} / \partial \tau = -\mathcal{H}_E$
(`eq:actionVariation`, `eq:tailInteraction`). -/
theorem hasDerivAt_tailInteraction (α_m α_p ω τ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ -2 * ω * α_m * α_p * Real.exp (-ω * t))
      (-(-2 * ω ^ 2 * α_m * α_p * Real.exp (-ω * τ))) τ := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -ω * t) (-ω) τ := by
    simpa using (hasDerivAt_id τ).const_mul (-ω)
  have h2 : HasDerivAt (fun t : ℝ ↦ -2 * ω * α_m * α_p * Real.exp (-ω * t))
      (-2 * ω * α_m * α_p * (Real.exp (-ω * τ) * (-ω))) τ :=
    ((Real.hasDerivAt_exp (-ω * τ)).comp τ h1).const_mul (-2 * ω * α_m * α_p)
  have hval : -2 * ω * α_m * α_p * (Real.exp (-ω * τ) * (-ω)) =
      -(-2 * ω ^ 2 * α_m * α_p * Real.exp (-ω * τ)) := by ring
  rw [hval] at h2
  exact h2

/-- Derivative of the single-separation post-Laplace QZI exponent
$W(\tau) = \omega \mu \tau + \lambda \Lambda e^{-\omega \tau}$
(`eq:QZICriticalInfinityPhysics`). -/
theorem hasDerivAt_qziExponent (ω μ lam Λ τ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ω * μ * t + lam * Λ * Real.exp (-ω * t))
      (ω * (μ - lam * Λ * Real.exp (-ω * τ))) τ := by
  have hlin : HasDerivAt (fun t : ℝ ↦ ω * μ * t) (ω * μ) τ := by
    simpa using (hasDerivAt_id τ).const_mul (ω * μ)
  have hmul : HasDerivAt (fun t : ℝ ↦ -ω * t) (-ω) τ := by
    simpa using (hasDerivAt_id τ).const_mul (-ω)
  have hexp : HasDerivAt (fun t : ℝ ↦ lam * Λ * Real.exp (-ω * t))
      (lam * Λ * (Real.exp (-ω * τ) * (-ω))) τ :=
    ((Real.hasDerivAt_exp (-ω * τ)).comp τ hmul).const_mul (lam * Λ)
  have hsum := hlin.add hexp
  have hval : ω * μ + lam * Λ * (Real.exp (-ω * τ) * (-ω)) =
      ω * (μ - lam * Λ * Real.exp (-ω * τ)) := by ring
  rw [hval] at hsum
  exact hsum

/-- Stationarity of the single-separation post-Laplace QZI exponent is equivalent to
$\lambda \Lambda e^{-\omega\tau} = \mu$ for $\omega \ne 0$
(`eq:QZICriticalInfinityPhysics`). -/
theorem qzi_stationary_point {ω : ℝ} (hω : ω ≠ 0) (μ lam Λ τ : ℝ) :
    deriv (fun t : ℝ ↦ ω * μ * t + lam * Λ * Real.exp (-ω * t)) τ = 0 ↔
      lam * Λ * Real.exp (-ω * τ) = μ := by
  rw [(hasDerivAt_qziExponent ω μ lam Λ τ).deriv, mul_eq_zero]
  constructor
  · rintro (h | h)
    · exact absurd h hω
    · linarith
  · intro h
    right
    linarith

/-- For sign parameter $\lambda^2 = 1$, the QZI stationarity equation takes the form
$\Lambda e^{-\omega \tau} = \lambda \mu$ (`eq:QZICriticalInfinityPhysics`). -/
theorem qzi_stationary_point_sign {ω : ℝ} (hω : ω ≠ 0) {lam : ℝ} (hlam : lam ^ 2 = 1)
    (μ Λ τ : ℝ) :
    deriv (fun t : ℝ ↦ ω * μ * t + lam * Λ * Real.exp (-ω * t)) τ = 0 ↔
      Λ * Real.exp (-ω * τ) = lam * μ := by
  rw [qzi_stationary_point hω μ lam Λ τ]
  constructor
  · intro h
    calc Λ * Real.exp (-ω * τ)
        = lam ^ 2 * (Λ * Real.exp (-ω * τ)) := by rw [hlam, one_mul]
      _ = lam * (lam * Λ * Real.exp (-ω * τ)) := by ring
      _ = lam * μ := by rw [h]
  · intro h
    calc lam * Λ * Real.exp (-ω * τ)
        = lam * (Λ * Real.exp (-ω * τ)) := by ring
      _ = lam * (lam * μ) := by rw [h]
      _ = lam ^ 2 * μ := by ring
      _ = μ := by rw [hlam, one_mul]

end HarmonicAndTails

/-! ### Part 3: Laplace factorization, entire cutoff difference, and Gamma/Hankel periods -/

section LaplaceAndGamma

/-- If two functions $f, g : \mathbb{R} \to \mathbb{C}$ agree on $(T_0, \infty)$ ($0 \le T_0$)
and have convergent Laplace integrals on $(0, \infty)$ at $s$, then their Laplace transforms differ
by the finite-interval integral $\int_0^{T_0} (f(T) - g(T)) e^{-sT}\,dT$. -/
theorem laplace_sub_eq_intervalIntegral_of_eqOn_Ioi {f g : ℝ → ℂ} {T₀ : ℝ} (hT₀ : 0 ≤ T₀)
    {s : ℂ} (hEq : Set.EqOn f g (Ioi T₀))
    (hf : IntegrableOn (fun T : ℝ ↦ f T * cexp (-s * T)) (Ioi 0))
    (hg : IntegrableOn (fun T : ℝ ↦ g T * cexp (-s * T)) (Ioi 0)) :
    (∫ T in Ioi (0 : ℝ), f T * cexp (-s * T)) - (∫ T in Ioi (0 : ℝ), g T * cexp (-s * T)) =
      ∫ T in (0 : ℝ)..T₀, (f T - g T) * cexp (-s * T) := by
  have hsub_int : IntegrableOn (fun T : ℝ ↦ (f T - g T) * cexp (-s * T)) (Ioi 0) := by
    have hsub := hf.sub hg
    refine hsub.congr_fun (fun T _ ↦ ?_) measurableSet_Ioi
    exact (sub_mul (f T) (g T) (cexp (-s * T))).symm
  have htail_int : IntegrableOn (fun T : ℝ ↦ (f T - g T) * cexp (-s * T)) (Ioi T₀) :=
    hsub_int.mono_set (Ioi_subset_Ioi hT₀)
  have htail_zero : ∫ T in Ioi T₀, (f T - g T) * cexp (-s * T) = 0 := by
    calc ∫ T in Ioi T₀, (f T - g T) * cexp (-s * T)
        = ∫ _T in Ioi T₀, (0 : ℂ) := by
          refine setIntegral_congr_fun measurableSet_Ioi fun T hT ↦ ?_
          rw [hEq hT, sub_self, zero_mul]
      _ = 0 := by simp
  calc (∫ T in Ioi (0 : ℝ), f T * cexp (-s * T)) - (∫ T in Ioi (0 : ℝ), g T * cexp (-s * T))
      = ∫ T in Ioi (0 : ℝ), (f T * cexp (-s * T) - g T * cexp (-s * T)) :=
        (integral_sub hf hg).symm
    _ = ∫ T in Ioi (0 : ℝ), (f T - g T) * cexp (-s * T) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun T _ ↦ (sub_mul _ _ _).symm
    _ = (∫ T in (0 : ℝ)..T₀, (f T - g T) * cexp (-s * T)) +
          ∫ T in Ioi T₀, (f T - g T) * cexp (-s * T) :=
        (intervalIntegral.integral_interval_add_Ioi hsub_int htail_int).symm
    _ = ∫ T in (0 : ℝ)..T₀, (f T - g T) * cexp (-s * T) := by
        rw [htail_zero, add_zero]

/-- The short-time cutoff difference $\int_0^{T_0} (f(T) - g(T)) e^{-sT}\,dT$ is an entire
function of the Laplace variable $s \in \mathbb{C}$. -/
theorem differentiable_laplace_cutoff_diff (f g : ℝ → ℂ) (T₀ : ℝ) :
    Differentiable ℂ fun s : ℂ ↦ ∫ T in (0 : ℝ)..T₀, (f T - g T) * cexp (-s * T) :=
  TauCeti.differentiable_intervalIntegral_mul_cexp_neg_mul (f := fun T ↦ f T - g T)

/-- Laplace convolution factorization on $(0, \infty)$:
$\int_0^\infty \left(\int_0^T f(\tau) g(T - \tau)\,d\tau\right) e^{-sT}\,dT
= \left(\int_0^\infty f(\tau) e^{-s\tau}\,d\tau\right)
  \left(\int_0^\infty g(\tau) e^{-s\tau}\,d\tau\right)$
(`eq:LaplaceFactorization`, `eq:appBionIntegral`). -/
theorem laplace_convolution_eq_mul {f g : ℝ → ℂ} {s : ℂ}
    (hf : IntegrableOn (fun τ : ℝ ↦ f τ * cexp (-s * τ)) (Ioi 0))
    (hg : IntegrableOn (fun τ : ℝ ↦ g τ * cexp (-s * τ)) (Ioi 0)) :
    (∫ T in Ioi (0 : ℝ), (∫ τ in (0 : ℝ)..T, f τ * g (T - τ)) * cexp (-s * T)) =
      (∫ τ in Ioi (0 : ℝ), f τ * cexp (-s * τ)) *
        (∫ τ in Ioi (0 : ℝ), g τ * cexp (-s * τ)) := by
  let F : ℝ → ℂ := (Ioi (0 : ℝ)).indicator (fun τ ↦ f τ * cexp (-s * τ))
  let G : ℝ → ℂ := (Ioi (0 : ℝ)).indicator (fun τ ↦ g τ * cexp (-s * τ))
  have hF : Integrable F volume := (integrable_indicator_iff measurableSet_Ioi).mpr hf
  have hG : Integrable G volume := (integrable_indicator_iff measurableSet_Ioi).mpr hg
  have hFG : Integrable (fun p : ℝ × ℝ ↦ F p.1 * G p.2) (volume.prod volume) :=
    hF.mul_prod hG
  have hmp : MeasurePreserving (fun p : ℝ × ℝ ↦ (p.1, -p.1 + p.2))
      (volume.prod volume) (volume.prod volume) :=
    measurePreserving_prod_neg_add volume volume
  let H : ℝ × ℝ → ℂ := fun p ↦ F p.1 * G (-p.1 + p.2)
  have hH_int : Integrable H (volume.prod volume) :=
    hmp.integrable_comp_of_integrable hFG
  have hprod_eq : (∫ p : ℝ × ℝ, H p ∂(volume.prod volume)) =
      (∫ τ in Ioi (0 : ℝ), f τ * cexp (-s * τ)) *
        (∫ τ in Ioi (0 : ℝ), g τ * cexp (-s * τ)) := by
    calc (∫ p : ℝ × ℝ, H p ∂(volume.prod volume))
        = ∫ p : ℝ × ℝ, F p.1 * G p.2 ∂(volume.prod volume) :=
          hmp.integral_comp' (f := (MeasurableEquiv.shearAddRight ℝ).symm)
            (g := fun p : ℝ × ℝ ↦ F p.1 * G p.2)
      _ = (∫ x : ℝ, F x) * (∫ y : ℝ, G y) := integral_prod_mul F G
      _ = (∫ τ in Ioi (0 : ℝ), f τ * cexp (-s * τ)) *
            (∫ τ in Ioi (0 : ℝ), g τ * cexp (-s * τ)) := by
          rw [integral_indicator measurableSet_Ioi, integral_indicator measurableSet_Ioi]
  rw [← hprod_eq, integral_prod_symm H hH_int]
  have houter : (∫ T : ℝ, ∫ τ : ℝ, H (τ, T)) =
      ∫ T in Ioi (0 : ℝ), ∫ τ : ℝ, H (τ, T) := by
    rw [← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (Filter.Eventually.of_forall fun T ↦ ?_)
    by_cases hT : T ∈ Ioi (0 : ℝ)
    · rw [Set.indicator_of_mem hT]
    · rw [Set.indicator_of_notMem hT]
      have hzero : ∀ τ : ℝ, H (τ, T) = 0 := by
        intro τ
        dsimp only [H, F, G]
        by_cases hτ : τ ∈ Ioi (0 : ℝ)
        · have hnot : -τ + T ∉ Ioi (0 : ℝ) := by
            simp only [Set.mem_Ioi, not_lt] at hT hτ ⊢
            linarith
          rw [Set.indicator_of_notMem hnot, mul_zero]
        · rw [Set.indicator_of_notMem hτ, zero_mul]
      simp_rw [hzero]
      simp
  rw [houter]
  refine setIntegral_congr_fun measurableSet_Ioi fun T hT ↦ ?_
  have hinner : (∫ τ : ℝ, H (τ, T)) =
      ∫ τ in Ioo (0 : ℝ) T, (f τ * g (T - τ)) * cexp (-s * T) := by
    rw [← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_)
    by_cases hτ : τ ∈ Ioo (0 : ℝ) T
    · have h1 : τ ∈ Ioi (0 : ℝ) := hτ.1
      have h2 : -τ + T ∈ Ioi (0 : ℝ) := by
        simp only [Set.mem_Ioi]
        linarith [hτ.2]
      dsimp only [H, F, G]
      rw [Set.indicator_of_mem hτ, Set.indicator_of_mem h1, Set.indicator_of_mem h2]
      have harg : -τ + T = T - τ := by ring
      rw [harg]
      have hexp : cexp (-s * τ) * cexp (-s * ((T - τ : ℝ) : ℂ)) = cexp (-s * T) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      calc (f τ * cexp (-s * τ)) * (g (T - τ) * cexp (-s * ((T - τ : ℝ) : ℂ)))
          = (f τ * g (T - τ)) * (cexp (-s * τ) * cexp (-s * ((T - τ : ℝ) : ℂ))) := by ring
        _ = (f τ * g (T - τ)) * cexp (-s * T) := by rw [hexp]
    · rw [Set.indicator_of_notMem hτ]
      dsimp only [H, F, G]
      simp only [Set.mem_Ioo, not_and_or, not_lt] at hτ
      rcases hτ with hle | hge
      · have hnot : τ ∉ Ioi (0 : ℝ) := by
          simp only [Set.mem_Ioi, not_lt]
          exact hle
        rw [Set.indicator_of_notMem hnot, zero_mul]
      · have hnot : -τ + T ∉ Ioi (0 : ℝ) := by
          simp only [Set.mem_Ioi, not_lt]
          linarith
        rw [Set.indicator_of_notMem hnot, mul_zero]
  rw [hinner, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (le_of_lt hT),
    intervalIntegral.integral_mul_const]

/-- Exact exponential change of variables $z = \Lambda e^{-\omega \tau}$ reducing the truncated
large-separation repulsive QZI integral to the lower incomplete Gamma function
(`eq:ychange`, `eq:GammaReduction`, `eq:incompleteGamma`). -/
theorem integral_Ioi_exp_qzi_eq_lowerIncompleteGamma {ω Λ μ M : ℝ}
    (hω : 0 < ω) (hΛ : 0 < Λ) (hμ : 0 < μ) (hM : 0 < M) :
    IntegrableOn (fun τ : ℝ ↦ Real.exp (-ω * μ * τ - Λ * Real.exp (-ω * τ)))
        (Ioi (Real.log (Λ / M) / ω)) ∧
      (∫ τ in Ioi (Real.log (Λ / M) / ω),
        Real.exp (-ω * μ * τ - Λ * Real.exp (-ω * τ))) =
      (Λ ^ (-μ) / ω) * TauCeti.lowerIncompleteGamma μ M := by
  have hint : IntegrableOn (fun τ : ℝ ↦ Real.exp (-ω * μ * τ - Λ * Real.exp (-ω * τ)))
      (Ioi (Real.log (Λ / M) / ω)) := by
    refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (mul_pos hω hμ)) _).mono'
      ((Continuous.aestronglyMeasurable (by fun_prop)).restrict) ?_
    refine Eventually.of_forall fun τ ↦ ?_
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, sub_eq_add_neg, Real.exp_add,
      show -ω * μ * τ = -(ω * μ) * τ by ring]
    exact mul_le_of_le_one_right (Real.exp_pos _).le
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hΛ.le (Real.exp_pos _).le)))
  suffices heq : (∫ τ in Ioi (Real.log (Λ / M) / ω),
      Real.exp (-ω * μ * τ - Λ * Real.exp (-ω * τ))) =
      (Λ ^ (-μ) / ω) * TauCeti.lowerIncompleteGamma μ M from ⟨hint, heq⟩
  let φ : ℝ → ℝ := fun τ ↦ Λ * Real.exp (-ω * τ)
  let τ₀ : ℝ := Real.log (Λ / M) / ω
  have hφ_deriv : ∀ τ ∈ Ioi τ₀, HasDerivWithinAt φ (-ω * φ τ) (Ioi τ₀) τ := by
    intro τ _
    have h1 : HasDerivAt (fun t : ℝ ↦ -ω * t) (-ω) τ := by
      simpa using (hasDerivAt_id τ).const_mul (-ω)
    have h2 : HasDerivAt φ (Λ * (Real.exp (-ω * τ) * (-ω))) τ :=
      ((Real.hasDerivAt_exp (-ω * τ)).comp τ h1).const_mul Λ
    have h2' : HasDerivAt φ (-ω * φ τ) τ := by
      convert h2 using 1
      dsimp only [φ]
      ring
    exact h2'.hasDerivWithinAt
  have hφ_inj : Set.InjOn φ (Ioi τ₀) := by
    intro x _ y _ hxy
    dsimp only [φ] at hxy
    have h1 : Real.exp (-ω * x) = Real.exp (-ω * y) := mul_left_cancel₀ hΛ.ne' hxy
    have h2 : -ω * x = -ω * y := Real.exp_injective h1
    exact mul_left_cancel₀ (neg_ne_zero.mpr hω.ne') h2
  have hφ_image : φ '' Ioi τ₀ = Ioo (0 : ℝ) M := by
    ext z
    simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo]
    constructor
    · rintro ⟨τ, hτ, rfl⟩
      refine ⟨mul_pos hΛ (Real.exp_pos _), ?_⟩
      have hmul : Real.log (Λ / M) < ω * τ := by
        have := (div_lt_iff₀ hω).mp hτ
        linarith
      have hexp : Λ / M < Real.exp (ω * τ) := by
        have := Real.exp_lt_exp.mpr hmul
        rwa [Real.exp_log (div_pos hΛ hM)] at this
      dsimp only [φ]
      rw [show -ω * τ = -(ω * τ) by ring, Real.exp_neg, ← div_eq_mul_inv,
        div_lt_iff₀ (Real.exp_pos _)]
      have h' := (div_lt_iff₀ hM).mp hexp
      linarith
    · rintro ⟨hz0, hzM⟩
      refine ⟨Real.log (Λ / z) / ω, ?_, ?_⟩
      · have hdiv : Λ / M < Λ / z := div_lt_div_of_pos_left hΛ hz0 hzM
        have hlog : Real.log (Λ / M) < Real.log (Λ / z) :=
          Real.log_lt_log (div_pos hΛ hM) hdiv
        exact div_lt_div_of_pos_right hlog hω
      · dsimp only [φ]
        have harg : -ω * (Real.log (Λ / z) / ω) = -Real.log (Λ / z) := by
          field_simp [hω.ne']
        rw [harg, Real.exp_neg, Real.exp_log (div_pos hΛ hz0)]
        field_simp [hΛ.ne', hz0.ne']
  have hcov := integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioi hφ_deriv hφ_inj (fun z : ℝ ↦ z ^ (μ - 1) * Real.exp (-z))
  rw [hφ_image] at hcov
  have hlhs : ∫ z in Ioo (0 : ℝ) M, z ^ (μ - 1) * Real.exp (-z) =
      TauCeti.lowerIncompleteGamma μ M := by
    rw [TauCeti.lowerIncompleteGamma_eq_integral hM.le,
      intervalIntegral.integral_of_le hM.le, integral_Ioc_eq_integral_Ioo]
  rw [hlhs] at hcov
  have hcongr : (∫ τ in Ioi τ₀, |-ω * φ τ| • (φ τ ^ (μ - 1) * Real.exp (-φ τ))) =
      (ω * Λ ^ μ) * ∫ τ in Ioi τ₀, Real.exp (-ω * μ * τ - Λ * Real.exp (-ω * τ)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ ?_
    have hφ_pos : 0 < φ τ := mul_pos hΛ (Real.exp_pos _)
    have habs : |-ω * φ τ| = ω * φ τ := by
      rw [abs_mul, abs_neg, abs_of_pos hω, abs_of_pos hφ_pos]
    rw [smul_eq_mul, habs]
    have hpow : φ τ * φ τ ^ (μ - 1) = φ τ ^ μ := by
      have h1 : φ τ ^ (1 : ℝ) * φ τ ^ (μ - 1) = φ τ ^ (1 + (μ - 1)) :=
        (Real.rpow_add hφ_pos 1 (μ - 1)).symm
      simpa using h1
    have hφpow : φ τ ^ μ = Λ ^ μ * Real.exp (-ω * μ * τ) := by
      dsimp only [φ]
      rw [Real.mul_rpow hΛ.le (Real.exp_pos _).le, ← Real.exp_mul]
      congr 2
      ring
    have hexp_split : Real.exp (-ω * μ * τ - Λ * Real.exp (-ω * τ)) =
        Real.exp (-ω * μ * τ) * Real.exp (-φ τ) := by
      dsimp only [φ]
      rw [sub_eq_add_neg, Real.exp_add]
    rw [hexp_split]
    calc ω * φ τ * (φ τ ^ (μ - 1) * Real.exp (-φ τ))
        = ω * (φ τ * φ τ ^ (μ - 1)) * Real.exp (-φ τ) := by ring
      _ = ω * φ τ ^ μ * Real.exp (-φ τ) := by rw [hpow]
      _ = ω * (Λ ^ μ * Real.exp (-ω * μ * τ)) * Real.exp (-φ τ) := by rw [hφpow]
      _ = ω * Λ ^ μ * (Real.exp (-ω * μ * τ) * Real.exp (-φ τ)) := by ring
  rw [hcongr] at hcov
  have hΛpow_pos : 0 < Λ ^ μ := Real.rpow_pos_of_pos hΛ μ
  have hcoef_ne : ω * Λ ^ μ ≠ 0 := mul_ne_zero hω.ne' hΛpow_pos.ne'
  have hneg : Λ ^ (-μ) = (Λ ^ μ)⁻¹ := Real.rpow_neg hΛ.le μ
  calc (∫ τ in Ioi τ₀, Real.exp (-ω * μ * τ - Λ * Real.exp (-ω * τ)))
      = (ω * Λ ^ μ)⁻¹ * ((ω * Λ ^ μ) *
          ∫ τ in Ioi τ₀, Real.exp (-ω * μ * τ - Λ * Real.exp (-ω * τ))) := by
        rw [inv_mul_cancel_left₀ hcoef_ne]
    _ = (ω * Λ ^ μ)⁻¹ * TauCeti.lowerIncompleteGamma μ M := by rw [← hcov]
    _ = (Λ ^ (-μ) / ω) * TauCeti.lowerIncompleteGamma μ M := by
        rw [hneg]
        field_simp [hω.ne', hΛpow_pos.ne']

/-- Semiclassical limit $M \to \infty$ of the truncated repulsive QZI integral, recovering the
full Gamma period $\Lambda^{-\mu} \Gamma(\mu) / \omega$ (`eq:incompleteGamma`, `eq:JT`). -/
theorem tendsto_repPeriodCutoff_atTop {ω Λ μ : ℝ} (hω : 0 < ω) (hΛ : 0 < Λ) (hμ : 0 < μ) :
    Tendsto (fun M : ℝ ↦
      ∫ τ in Ioi (Real.log (Λ / M) / ω), Real.exp (-ω * μ * τ - Λ * Real.exp (-ω * τ)))
      atTop (𝓝 ((Λ ^ (-μ) / ω) * Real.Gamma μ)) := by
  refine ((TauCeti.tendsto_lowerIncompleteGamma_atTop hμ).const_mul (Λ ^ (-μ) / ω)).congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with M hM
  exact (integral_Ioi_exp_qzi_eq_lowerIncompleteGamma hω hΛ hμ hM).2.symm

/-- Raw repulsive single-separation QZI period
$J_v^{\mathrm{rep}} = \omega^{-1}\Lambda^{-\mu}\Gamma(\mu)$ (`eq:JT`). -/
noncomputable def rawRepPeriod (ω Λ μ : ℂ) : ℂ :=
  ω⁻¹ * Λ ^ (-μ) * Complex.Gamma μ

theorem rawRepPeriod_def (ω Λ μ : ℂ) :
    rawRepPeriod ω Λ μ = ω⁻¹ * Λ ^ (-μ) * Complex.Gamma μ := rfl

/-- Raw attractive single-separation QZI period $J_{v,\pm}^{\mathrm{att}}$ obtained by BZJ lateral
analytic continuation onto the rays $\mathsf{c}_+$ and $\mathsf{c}_-$
(`eq:JNplus`, `eq:JNminus`). -/
noncomputable def rawAttPeriod (σ : Lateral) (ω Λ μ : ℂ) : ℂ :=
  match σ with
  | .plus => ω⁻¹ * Λ ^ (-μ) * cexp (Complex.I * Real.pi * μ) * Complex.Gamma μ
  | .minus => -ω⁻¹ * Λ ^ (-μ) * cexp (-Complex.I * Real.pi * μ) * Complex.Gamma μ

theorem rawAttPeriod_def (σ : Lateral) (ω Λ μ : ℂ) :
    rawAttPeriod σ ω Λ μ =
      match σ with
      | .plus => ω⁻¹ * Λ ^ (-μ) * cexp (Complex.I * Real.pi * μ) * Complex.Gamma μ
      | .minus => -ω⁻¹ * Λ ^ (-μ) * cexp (-Complex.I * Real.pi * μ) * Complex.Gamma μ := rfl

theorem rawAttPeriod_plus (ω Λ μ : ℂ) :
    rawAttPeriod .plus ω Λ μ =
      ω⁻¹ * Λ ^ (-μ) * cexp (Complex.I * Real.pi * μ) * Complex.Gamma μ := rfl

theorem rawAttPeriod_minus (ω Λ μ : ℂ) :
    rawAttPeriod .minus ω Λ μ =
      -ω⁻¹ * Λ ^ (-μ) * cexp (-Complex.I * Real.pi * μ) * Complex.Gamma μ := rfl

/-- Raw Hankel loop period $J_{H,v} = J_{v,+}^{\mathrm{att}} + J_{v,-}^{\mathrm{att}}$
(`eq:rawHankelReflection`). -/
noncomputable def rawHankelPeriod (ω Λ μ : ℂ) : ℂ :=
  rawAttPeriod .plus ω Λ μ + rawAttPeriod .minus ω Λ μ

theorem rawHankelPeriod_def (ω Λ μ : ℂ) :
    rawHankelPeriod ω Λ μ = rawAttPeriod .plus ω Λ μ + rawAttPeriod .minus ω Λ μ := rfl

/-- Exact Euler-reflection evaluation of the raw Hankel period:
$J_{H,v} = 2\pi i / (\omega \Lambda^\mu \Gamma(1 - \mu))$ for $\omega \ne 0$, $\Lambda \ne 0$,
and $\mu \notin \mathbb{Z}_{\le 0}$ (`eq:HankelLoop`, `eq:rawHankelReflection`). -/
theorem rawHankelPeriod_eq {ω Λ μ : ℂ} (hω : ω ≠ 0) (hΛ : Λ ≠ 0)
    (hμ : ∀ n : ℕ, μ ≠ -(n : ℂ)) :
    rawHankelPeriod ω Λ μ =
      (2 * Real.pi * Complex.I) / (ω * Λ ^ μ * Complex.Gamma (1 - μ)) := by
  have hexp_diff : cexp (Complex.I * Real.pi * μ) - cexp (-Complex.I * Real.pi * μ) =
      2 * Complex.I * Complex.sin (Real.pi * μ) := by
    rw [Complex.sin]
    have h1 : -(Real.pi * μ) * Complex.I = -Complex.I * Real.pi * μ := by ring
    have h2 : (Real.pi * μ) * Complex.I = Complex.I * Real.pi * μ := by ring
    rw [h1, h2]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination -(cexp (-Complex.I * Real.pi * μ) - cexp (Complex.I * Real.pi * μ)) * hI2
  have hcpow : Λ ^ (-μ) = (Λ ^ μ)⁻¹ := Complex.cpow_neg Λ μ
  have hcomb : rawHankelPeriod ω Λ μ =
      ω⁻¹ * (Λ ^ μ)⁻¹ * (2 * Complex.I * Complex.sin (Real.pi * μ) * Complex.Gamma μ) := by
    rw [rawHankelPeriod_def, rawAttPeriod_plus, rawAttPeriod_minus, hcpow]
    calc ω⁻¹ * (Λ ^ μ)⁻¹ * cexp (Complex.I * Real.pi * μ) * Complex.Gamma μ +
          -ω⁻¹ * (Λ ^ μ)⁻¹ * cexp (-Complex.I * Real.pi * μ) * Complex.Gamma μ
        = ω⁻¹ * (Λ ^ μ)⁻¹ *
            ((cexp (Complex.I * Real.pi * μ) - cexp (-Complex.I * Real.pi * μ)) *
              Complex.Gamma μ) := by ring
      _ = ω⁻¹ * (Λ ^ μ)⁻¹ *
            (2 * Complex.I * Complex.sin (Real.pi * μ) * Complex.Gamma μ) := by
          rw [hexp_diff]
  rw [hcomb]
  have hrefl : Complex.Gamma μ * Complex.Gamma (1 - μ) = Real.pi / Complex.sin (Real.pi * μ) :=
    Complex.Gamma_mul_Gamma_one_sub μ
  have hΛpow : Λ ^ μ ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hΛ]
    exact Complex.exp_ne_zero _
  by_cases hsin : Complex.sin (Real.pi * μ) = 0
  · have hGamma_pos : Complex.Gamma μ ≠ 0 := Complex.Gamma_ne_zero hμ
    rw [hsin, div_zero, mul_eq_zero] at hrefl
    have hG1 : Complex.Gamma (1 - μ) = 0 := hrefl.resolve_left hGamma_pos
    rw [hsin, hG1]
    simp
  · have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hG1 : Complex.Gamma (1 - μ) ≠ 0 := by
      intro hzero
      rw [hzero, mul_zero] at hrefl
      exact div_ne_zero hpi hsin hrefl.symm
    have hsin_mul : Complex.sin (Real.pi * μ) * Complex.Gamma μ =
        Real.pi / Complex.Gamma (1 - μ) := by
      have h1 : Complex.sin (Real.pi * μ) * (Complex.Gamma μ * Complex.Gamma (1 - μ)) =
          Real.pi := by
        rw [hrefl, mul_div_cancel₀ _ hsin]
      rw [eq_div_iff hG1]
      linear_combination h1
    calc ω⁻¹ * (Λ ^ μ)⁻¹ * (2 * Complex.I * Complex.sin (Real.pi * μ) * Complex.Gamma μ)
        = ω⁻¹ * (Λ ^ μ)⁻¹ * (2 * Complex.I * (Complex.sin (Real.pi * μ) * Complex.Gamma μ)) := by
          ring
      _ = ω⁻¹ * (Λ ^ μ)⁻¹ * (2 * Complex.I * (Real.pi / Complex.Gamma (1 - μ))) := by
          rw [hsin_mul]
      _ = (2 * Real.pi * Complex.I) / (ω * Λ ^ μ * Complex.Gamma (1 - μ)) := by
          field_simp [hω, hΛpow, hG1]

end LaplaceAndGamma

end Papers.arxiv_2610_20006
