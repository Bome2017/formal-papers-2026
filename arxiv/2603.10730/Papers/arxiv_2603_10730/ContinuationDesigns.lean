module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter von Schultzendorff, Jakub Wiktor
   Both, Jan Martin Nordbotten, Tor Harald Sandve, "Efficient design of continuation methods for
   hyperbolic transport problems in porous media", arXiv:2603.10730,
   https://arxiv.org/abs/2603.10730. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.RootFinding.HomotopyContinuation.Basic
public import PaperLib.NumericalAnalysis.RootFinding.HomotopyContinuation.NewtonTraceability

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Homotopy Continuation Auxiliary Designs and Curve Traceability Metrics

This module formalizes Section 3 of von Schultzendorff, Both, Nordbotten, and
Sandve (`arXiv:2603.10730v1`), specializing the coordinate-free homotopy continuation and Newton
traceability infrastructure in `NumericalAnalysis.HomotopyContinuation` to the one-dimensional
cell-centered finite-volume (CCFVM) Buckley--Leverett discretization on `Fin N → ℝ` and
`WithLp 2 ((Fin N → ℝ) × ℝ)`:

* **Homotopy Continuation Framework & Bifurcation-Free Criterion** (`\label{sec:hc}` preamble and
  Design Criteria 1--4): specialization of `convexHomotopy`, `homotopySolutionSet`,
  `homotopyStateJacobian`, and `lam_deriv_ne_zero_of_injective_jacobian` to `Fin N → ℝ`, lower-
  bidiagonal continuation Jacobian `ccfvmHomotopyJacobian` with diagonal entries
  $1/\tau + (\lambda f_{\mathrm{aux}}'(S_k) + (1 - \lambda) f'(S_k))/\Delta x \ge 1/\tau > 0$,
  injectivity for all $\lambda \in [0, 1]$, and absence of turning/fold bifurcations
  ($\dot{\lambda}(s) \ne 0$).
* **Auxiliary Problem Designs**:
  1. *Vanishing artificial diffusion* (`hcDiffusion`, `discreteDiffusionOp`): additive
     regularization equivalence, Dirichlet energy identity and positive-definiteness for
     $\beta > 0$, global tridiagonal coupling yielding $S_k^{(1)} > 0$ across all $N$ cells in a
     single Newton step from $S^{(0)} = 0$, the $\lambda \to \infty$ diffusive limit with unique
     constant steady profile $S_k = S_i$, and CFL scaling $\beta(\omega) = \omega M_{\max}$.
  2. *Flux-homotopy designs* (`hcFluxHomotopy` for linear relative permeabilities $f_{\mathrm{lin}}$
     and convex/concave hulls $f_{\mathrm{c}}$): equivalence with the CCFVM residual for the
     convex-combination flux $f_\lambda = \lambda f_{\mathrm{aux}} + (1 - \lambda) f$, and exact
     closed-form geometric front propagation $S_k^{(1)} > 0$ across all $N$ cells in one Newton
     step whenever $f_{\mathrm{aux}}(0) = 0$ and $f_{\mathrm{aux}}'(0) = \sigma_0 > 0$.
* **HC Curve Traceability Metrics**: arclength curvature
  $\kappa(s)$, Euler predictor error scaling $e \le \frac{1}{2} s_{\mathrm{tot}}^2 K / N^2$,
  closed-ball predictor admissibility, normalized progress metric $\tilde{r}(s) \in [0, 1]$,
  single-step target reachability ($\tilde{r}(s) = 1 \iff \lambda(s) + r(s)\dot{\lambda}(s) = 0$),
  and the curvature-controlled lower bound
  $\tilde{r}(s) \ge \min(1, (|\dot{\lambda}(s)|/\lambda(s))\sqrt{2\rho/K})$.

## Formalization Notes

* **Upwind flux difference sign**: In Eq. (3) of `model.tex` and Eqs. (7a), (8a) of `hc.tex`, the
  spatial flux term is printed as $(f(S_{k-1}^n) - f(S_k^n))/\Delta x$ rather than outflow minus
  inflow $(f(S_k^n) - f(S_{k-1}^n))/\Delta x$ for $\partial_t S + \partial_x f(S) = 0$. The
  outflow-minus-inflow orientation is used throughout so the discrete Jacobian diagonal is
  $1/\tau + f'(S_k)/\Delta x \ge 1/\tau > 0$.
* **Artificial diffusion sign**: Eq. (6b) of `hc.tex` prints
  $\beta (\tau^n / \Delta x)(S_{i-1}^{n+1} - 2 S_i^{n+1} + S_{i+1}^{n+1})$ without the leading
  minus sign; the dissipative sign $-\beta (\tau / \Delta x)(S_{k-1} - 2 S_k + S_{k+1})$ is
  used here so that the operator is positive semi-definite with nonnegative Dirichlet energy.
-/

public section

open Filter Metric Set PaperLib.NumericalAnalysis.HomotopyContinuation

namespace Papers.arxiv_2603_10730

noncomputable section

/-- Upstream neighbor cell index `k - 1` for a non-inlet cell `k : Fin N` (`k.val ≠ 0`). -/
@[expose] def prevCell {N : ℕ} (k : Fin N) (hk : k.val ≠ 0) : Fin N :=
  ⟨k.val - 1, Nat.lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero hk) Nat.one_pos) k.isLt⟩

/-! ### 1. Finite-Volume Homotopy Framework and Bifurcation-Free Criterion -/

/-- Upstream saturation state for cell `k : Fin N`, returning the inlet boundary saturation `S_in`
at cell `0` and `S (k - 1)` at interior cells `k ≥ 1`. -/
@[expose] def upwindState {N : ℕ} (S_in : ℝ) (S : Fin N → ℝ) (k : Fin N) : ℝ :=
  if hk : k.val = 0 then S_in else S (prevCell k hk)

theorem upwindState_def {N : ℕ} (S_in : ℝ) (S : Fin N → ℝ) (k : Fin N) :
    upwindState S_in S k = if hk : k.val = 0 then S_in else S (prevCell k hk) := rfl

@[simp]
theorem upwindState_zero {N : ℕ} [NeZero N] (S_in : ℝ) (S : Fin N → ℝ) :
    upwindState S_in S 0 = S_in := by
  simp [upwindState_def]

@[simp]
theorem upwindState_succ {N : ℕ} (S_in : ℝ) (S : Fin N → ℝ) (m : ℕ) (hm : m + 1 < N) :
    upwindState S_in S ⟨m + 1, hm⟩ = S ⟨m, Nat.lt_of_succ_lt hm⟩ := by
  simp [upwindState_def, prevCell]

/-- Implicit-Euler upwind cell-centered finite-volume (CCFVM) residual operator
`F_k(S) = (S_k - S_{prev,k}) / τ + (f(S_k) - f(S_{k-1})) / Δx` on `Fin N → ℝ`. -/
@[expose] def ccfvmResidual {N : ℕ} (f : ℝ → ℝ) (tau dx S_in : ℝ) (S_prev S : Fin N → ℝ)
    (k : Fin N) : ℝ :=
  (S k - S_prev k) / tau + (f (S k) - f (upwindState S_in S k)) / dx

theorem ccfvmResidual_def {N : ℕ} (f : ℝ → ℝ) (tau dx S_in : ℝ) (S_prev S : Fin N → ℝ)
    (k : Fin N) :
    ccfvmResidual f tau dx S_in S_prev S k =
      (S k - S_prev k) / tau + (f (S k) - f (upwindState S_in S k)) / dx := rfl

@[simp]
theorem ccfvmResidual_zero {N : ℕ} [NeZero N] (f : ℝ → ℝ) (tau dx S_in : ℝ)
    (S_prev S : Fin N → ℝ) :
    ccfvmResidual f tau dx S_in S_prev S 0 =
      (S 0 - S_prev 0) / tau + (f (S 0) - f S_in) / dx := by
  simp [ccfvmResidual_def]

@[simp]
theorem ccfvmResidual_succ {N : ℕ} (f : ℝ → ℝ) (tau dx S_in : ℝ) (S_prev S : Fin N → ℝ)
    (m : ℕ) (hm : m + 1 < N) :
    ccfvmResidual f tau dx S_in S_prev S ⟨m + 1, hm⟩ =
      (S ⟨m + 1, hm⟩ - S_prev ⟨m + 1, hm⟩) / tau +
        (f (S ⟨m + 1, hm⟩) - f (S ⟨m, Nat.lt_of_succ_lt hm⟩)) / dx := by
  simp [ccfvmResidual_def]

/-- Lower-bidiagonal linear Jacobian operator of `ccfvmResidual` with cell derivatives `df`. -/
@[expose] def ccfvmJacobianLin {N : ℕ} (df : Fin N → ℝ) (tau dx : ℝ) :
    (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ) where
  toFun v k :=
    v k / tau + (df k * v k - if hk : k.val = 0 then 0 else
      df (prevCell k hk) * v (prevCell k hk)) / dx
  map_add' u v := by ext k; dsimp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' a v := by
    ext k; dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

/-- Continuous linear map realizing the lower-bidiagonal CCFVM Jacobian on `Fin N → ℝ`. -/
@[expose] def ccfvmJacobianCLM {N : ℕ} (df : Fin N → ℝ) (tau dx : ℝ) :
    (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) :=
  (ccfvmJacobianLin df tau dx).toContinuousLinearMap

theorem ccfvmJacobianCLM_def {N : ℕ} (df : Fin N → ℝ) (tau dx : ℝ) :
    ccfvmJacobianCLM df tau dx = (ccfvmJacobianLin df tau dx).toContinuousLinearMap := rfl

@[simp]
theorem ccfvmJacobianCLM_apply {N : ℕ} (df : Fin N → ℝ) (tau dx : ℝ)
    (v : Fin N → ℝ) (k : Fin N) :
    ccfvmJacobianCLM df tau dx v k =
      v k / tau + (df k * v k - if hk : k.val = 0 then 0 else
        df (prevCell k hk) * v (prevCell k hk)) / dx := rfl

/-- Fréchet differentiability of `ccfvmResidual f tau dx S_in S_prev` at `S` with Jacobian
`ccfvmJacobianCLM (fun k ↦ df (S k)) tau dx`. -/
theorem hasFDerivAt_ccfvmResidual {N : ℕ} {f df : ℝ → ℝ} (tau dx S_in : ℝ)
    (S_prev S : Fin N → ℝ) (hf : ∀ k : Fin N, HasDerivAt f (df (S k)) (S k)) :
    HasFDerivAt (ccfvmResidual f tau dx S_in S_prev)
      (ccfvmJacobianCLM (fun k ↦ df (S k)) tau dx) S := by
  have hp : ∀ j : Fin N, HasFDerivAt (fun X : Fin N → ℝ ↦ X j)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) j) S :=
    fun j ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) j).hasFDerivAt
  have hcomp : ∀ k : Fin N, HasFDerivAt (fun X : Fin N → ℝ ↦ ccfvmResidual f tau dx S_in S_prev X k)
      ((tau⁻¹) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) k +
        (dx⁻¹) • ((df (S k)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) k -
          (if hk : k.val = 0 then (0 : (Fin N → ℝ) →L[ℝ] ℝ) else
            (df (S (prevCell k hk))) •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ)
                (prevCell k hk)))) S := by
    intro k
    have ht : HasFDerivAt (fun X : Fin N → ℝ ↦ (X k - S_prev k) / tau)
        ((tau⁻¹) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) k) S := by
      have h1 := ((hp k).sub_const (S_prev k)).const_smul tau⁻¹
      convert h1 using 1
      ext X; simp [div_eq_inv_mul]
    have hf_k : HasFDerivAt (fun X : Fin N → ℝ ↦ f (X k))
        ((df (S k)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) k) S :=
      (hf k).comp_hasFDerivAt S (hp k)
    have hf_up : HasFDerivAt (fun X : Fin N → ℝ ↦ f (upwindState S_in X k))
        (if hk : k.val = 0 then (0 : (Fin N → ℝ) →L[ℝ] ℝ) else
          (df (S (prevCell k hk))) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) (prevCell k hk)) S := by
      by_cases hk : k.val = 0
      · simp only [hk, ↓reduceDIte, upwindState_def]; exact hasFDerivAt_const (f S_in) S
      · simp only [hk, ↓reduceDIte, upwindState_def]
        exact (hf (prevCell k hk)).comp_hasFDerivAt S (hp (prevCell k hk))
    have hflux : HasFDerivAt
        (fun X : Fin N → ℝ ↦ (f (X k) - f (upwindState S_in X k)) / dx)
        ((dx⁻¹) • ((df (S k)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) k -
          (if hk : k.val = 0 then (0 : (Fin N → ℝ) →L[ℝ] ℝ) else
            (df (S (prevCell k hk))) •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ)
                (prevCell k hk)))) S := by
      have h2 := (hf_k.sub hf_up).const_smul dx⁻¹
      convert h2 using 1
      ext X; simp [div_eq_inv_mul]
    exact ht.add hflux
  convert hasFDerivAt_pi.mpr hcomp using 1
  ext v k
  simp only [ContinuousLinearMap.pi_apply, add_apply, sub_apply, smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, ccfvmJacobianCLM_apply]
  split_ifs <;> simp [div_eq_inv_mul]

/-- The continuation state Jacobian `homotopyStateJacobian` between two upwind CCFVM Jacobians
is itself lower-bidiagonal with interpolated cell slopes `λ df_aux k + (1 - λ) df k`. -/
theorem homotopyStateJacobian_ccfvm_eq {N : ℕ} (df df_aux : Fin N → ℝ) (tau dx lam : ℝ) :
    homotopyStateJacobian (ccfvmJacobianCLM df tau dx) (ccfvmJacobianCLM df_aux tau dx) lam =
      ccfvmJacobianCLM (fun k ↦ lam * df_aux k + (1 - lam) * df k) tau dx := by
  ext v k
  simp only [homotopyStateJacobian_def, add_apply,
    smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    ccfvmJacobianCLM_apply]
  split_ifs <;> ring

/-- Diagonal entries of the CCFVM continuation Jacobian equal
`1 / τ + (λ f_aux'(S_k) + (1 - λ) f'(S_k)) / Δx ≥ 1 / τ > 0` for `λ ∈ [0, 1]` and
nonnegative flux derivatives. -/
theorem homotopyStateJacobian_ccfvm_diag_ge_inv_tau {N : ℕ} {df df_aux : Fin N → ℝ}
    {tau dx lam : ℝ} (htau : 0 < tau) (hdx : 0 < dx) (hlam : lam ∈ Icc (0 : ℝ) 1)
    (hdf : ∀ k : Fin N, 0 ≤ df k) (hdf_aux : ∀ k : Fin N, 0 ≤ df_aux k) (k : Fin N) :
    homotopyStateJacobian (ccfvmJacobianCLM df tau dx)
        (ccfvmJacobianCLM df_aux tau dx) lam (Pi.single k 1) k =
      1 / tau + (lam * df_aux k + (1 - lam) * df k) / dx ∧
    1 / tau ≤ homotopyStateJacobian (ccfvmJacobianCLM df tau dx)
        (ccfvmJacobianCLM df_aux tau dx) lam (Pi.single k 1) k ∧
    0 < homotopyStateJacobian (ccfvmJacobianCLM df tau dx)
        (ccfvmJacobianCLM df_aux tau dx) lam (Pi.single k 1) k := by
  have heq : homotopyStateJacobian (ccfvmJacobianCLM df tau dx)
      (ccfvmJacobianCLM df_aux tau dx) lam (Pi.single k 1) k =
      1 / tau + (lam * df_aux k + (1 - lam) * df k) / dx := by
    rw [homotopyStateJacobian_ccfvm_eq, ccfvmJacobianCLM_apply, Pi.single_eq_same]
    split_ifs with hk
    · ring
    · have hne : prevCell k hk ≠ k := by
        intro h; have hv : k.val - 1 = k.val := congrArg Fin.val h; omega
      rw [Pi.single_eq_of_ne hne]; ring
  have hnonneg : 0 ≤ (lam * df_aux k + (1 - lam) * df k) / dx :=
    div_nonneg (add_nonneg (mul_nonneg hlam.1 (hdf_aux k))
      (mul_nonneg (sub_nonneg.mpr hlam.2) (hdf k))) hdx.le
  refine ⟨heq, ?_, ?_⟩
  · linarith
  · have htau_pos : 0 < 1 / tau := one_div_pos.mpr htau; linarith

/-- Lower-bidiagonal injectivity: for `τ, Δx > 0`, `λ ∈ [0, 1]`, and `f', f_aux' ≥ 0`, the
continuation Jacobian `homotopyStateJacobian` between CCFVM operators is injective on
`Fin N → ℝ`. -/
theorem homotopyStateJacobian_ccfvm_injective {N : ℕ} {df df_aux : Fin N → ℝ} {tau dx lam : ℝ}
    (htau : 0 < tau) (hdx : 0 < dx) (hlam : lam ∈ Icc (0 : ℝ) 1)
    (hdf : ∀ k : Fin N, 0 ≤ df k) (hdf_aux : ∀ k : Fin N, 0 ≤ df_aux k) :
    Function.Injective
      (homotopyStateJacobian (ccfvmJacobianCLM df tau dx)
        (ccfvmJacobianCLM df_aux tau dx) lam) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  ext ⟨m, hm⟩
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have hvk := congrFun hv ⟨m, hm⟩
    rw [Pi.zero_apply, homotopyStateJacobian_ccfvm_eq, ccfvmJacobianCLM_apply] at hvk
    have hdiag_info := homotopyStateJacobian_ccfvm_diag_ge_inv_tau htau hdx hlam hdf hdf_aux ⟨m, hm⟩
    have hdiag : 0 < 1 / tau + (lam * df_aux ⟨m, hm⟩ + (1 - lam) * df ⟨m, hm⟩) / dx :=
      hdiag_info.1 ▸ hdiag_info.2.2
    cases m with
    | zero =>
      simp only [↓reduceDIte] at hvk
      have hmul : (1 / tau + (lam * df_aux ⟨0, hm⟩ + (1 - lam) * df ⟨0, hm⟩) / dx) *
          v ⟨0, hm⟩ = 0 := by linear_combination hvk
      exact (mul_eq_zero.mp hmul).resolve_left hdiag.ne'
    | succ m =>
      have hne0 : (⟨m + 1, hm⟩ : Fin N).val ≠ 0 := Nat.succ_ne_zero m
      simp only [hne0, ↓reduceDIte] at hvk
      have hprev : v (prevCell ⟨m + 1, hm⟩ hne0) = 0 :=
        ih m (Nat.lt_succ_self m) (prevCell ⟨m + 1, hm⟩ hne0).isLt
      rw [hprev] at hvk
      have hmul : (1 / tau + (lam * df_aux ⟨m + 1, hm⟩ + (1 - lam) * df ⟨m + 1, hm⟩) / dx) *
          v ⟨m + 1, hm⟩ = 0 := by linear_combination hvk
      exact (mul_eq_zero.mp hmul).resolve_left hdiag.ne'

/-- Absence of turning/fold bifurcations along any smooth non-stationary CCFVM continuation curve:
for `τ, Δx > 0` and monotone fluxes `f' ≥ 0, f_aux' ≥ 0`, every solution curve `(S(s), λ(s))` with
`λ(s) ∈ [0, 1]` and `(S'(s), λ'(s)) ≠ (0, 0)` satisfies `λ'(s) ≠ 0`. -/
theorem ccfvm_lam_deriv_ne_zero_of_nonneg_deriv {N : ℕ} {f f_aux df df_aux : ℝ → ℝ}
    {tau dx S_in : ℝ} {S_prev : Fin N → ℝ} {S : ℝ → (Fin N → ℝ)} {S' : Fin N → ℝ}
    {lam : ℝ → ℝ} {lam' s : ℝ}
    (htau : 0 < tau) (hdx : 0 < dx) (hlam_mem : lam s ∈ Icc (0 : ℝ) 1)
    (hf : ∀ k : Fin N, HasDerivAt f (df (S s k)) (S s k))
    (hf_aux : ∀ k : Fin N, HasDerivAt f_aux (df_aux (S s k)) (S s k))
    (hdf : ∀ k : Fin N, 0 ≤ df (S s k)) (hdf_aux : ∀ k : Fin N, 0 ≤ df_aux (S s k))
    (hS : HasDerivAt S S' s) (hlam : HasDerivAt lam lam' s)
    (hzero : ∀ᶠ t in nhds s,
      convexHomotopy (ccfvmResidual f tau dx S_in S_prev)
        (ccfvmResidual f_aux tau dx S_in S_prev) (S t) (lam t) = 0)
    (htan : (S', lam') ≠ (0, 0)) :
    lam' ≠ 0 :=
  lam_deriv_ne_zero_of_injective_jacobian
    (hasFDerivAt_ccfvmResidual tau dx S_in S_prev (S s) hf)
    (hasFDerivAt_ccfvmResidual tau dx S_in S_prev (S s) hf_aux)
    hS hlam hzero
    (homotopyStateJacobian_ccfvm_injective htau hdx hlam_mem hdf hdf_aux)
    htan

/-! ### 2. Three Auxiliary Problem Designs (Section 3.1.1--3.1.3) -/

/-- Right-neighbor cell value under zero-flux Neumann boundary condition `S_N = S_{N-1}`. -/
@[expose] def downwindNeumannState {N : ℕ} (S : Fin N → ℝ) (k : Fin N) : ℝ :=
  if hk : k.val + 1 < N then S ⟨k.val + 1, hk⟩ else S k

theorem downwindNeumannState_def {N : ℕ} (S : Fin N → ℝ) (k : Fin N) :
    downwindNeumannState S k =
      if hk : k.val + 1 < N then S ⟨k.val + 1, hk⟩ else S k := rfl

@[simp]
theorem downwindNeumannState_lt {N : ℕ} (S : Fin N → ℝ) (k : Fin N) (hk : k.val + 1 < N) :
    downwindNeumannState S k = S ⟨k.val + 1, hk⟩ := by
  simp [downwindNeumannState_def, hk]

@[simp]
theorem downwindNeumannState_last {N : ℕ} (S : Fin N → ℝ) (k : Fin N) (hk : ¬ k.val + 1 < N) :
    downwindNeumannState S k = S k := by
  simp [downwindNeumannState_def, hk]

/-- Discrete 1D artificial diffusion operator
`D_k(S) = -β (τ / Δx) (S_{k-1} - 2 S_k + S_{k+1})` with Dirichlet inlet `S_{-1} = S_in` and
homogeneous Neumann outlet `S_N = S_{N-1}` (correcting the missing minus sign in Eq. 6b of
`hc.tex`). -/
@[expose] def discreteDiffusionOp {N : ℕ} (beta tau dx S_in : ℝ) (S : Fin N → ℝ)
    (k : Fin N) : ℝ :=
  -(beta * tau / dx) * (upwindState S_in S k - 2 * S k + downwindNeumannState S k)

theorem discreteDiffusionOp_def {N : ℕ} (beta tau dx S_in : ℝ) (S : Fin N → ℝ) (k : Fin N) :
    discreteDiffusionOp beta tau dx S_in S k =
      -(beta * tau / dx) * (upwindState S_in S k - 2 * S k + downwindNeumannState S k) := rfl

/-- Vanishing artificial diffusion continuation homotopy `H_d(S; λ) = F(S) + λ • D(S)`. -/
@[expose] def hcDiffusion {N : ℕ} (F D : (Fin N → ℝ) → (Fin N → ℝ)) (S : Fin N → ℝ)
    (lam : ℝ) : Fin N → ℝ :=
  additiveHomotopy F D S lam

theorem hcDiffusion_eq_additiveHomotopy {N : ℕ} (F D : (Fin N → ℝ) → (Fin N → ℝ))
    (S : Fin N → ℝ) (lam : ℝ) :
    hcDiffusion F D S lam = additiveHomotopy F D S lam := rfl

@[simp]
theorem hcDiffusion_zero {N : ℕ} (F D : (Fin N → ℝ) → (Fin N → ℝ)) (S : Fin N → ℝ) :
    hcDiffusion F D S 0 = F S := by
  simp [hcDiffusion, additiveHomotopy_def]

theorem hcDiffusion_eq_convexHomotopy {N : ℕ} (F D : (Fin N → ℝ) → (Fin N → ℝ))
    (S : Fin N → ℝ) (lam : ℝ) :
    hcDiffusion F D S lam = convexHomotopy F (fun X ↦ F X + D X) S lam :=
  additiveHomotopy_eq_convexHomotopy F D S lam

private def discreteLaplacianZeroInlet {N : ℕ} (S : Fin N → ℝ) (k : Fin N) : ℝ :=
  -(upwindState 0 S k - 2 * S k + downwindNeumannState S k)

private lemma sum_mul_discreteLaplacianZeroInlet :
    ∀ (M : ℕ) (S : Fin (M + 1) → ℝ),
      ∑ k : Fin (M + 1), S k * discreteLaplacianZeroInlet S k =
        S 0 ^ 2 + ∑ j : Fin M,
          (S ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ -
            S ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) ^ 2
  | 0, S => by simp [discreteLaplacianZeroInlet]; ring
  | M + 1, S => by
    let S' : Fin (M + 1) → ℝ := fun k ↦ S k.castSucc
    have ih := sum_mul_discreteLaplacianZeroInlet M S'
    rw [Fin.sum_univ_castSucc (n := M)] at ih
    rw [Fin.sum_univ_castSucc (n := M + 1), Fin.sum_univ_castSucc (n := M),
      Fin.sum_univ_castSucc (n := M)]
    have hinit : ∀ j : Fin M,
        S j.castSucc.castSucc * discreteLaplacianZeroInlet S j.castSucc.castSucc =
          S' j.castSucc * discreteLaplacianZeroInlet S' j.castSucc := by
      intro j
      have hj : j.val + 1 < M + 1 := Nat.succ_lt_succ j.isLt
      have hj' : j.val + 1 < M + 2 := Nat.lt_succ_of_lt hj
      simp only [S', discreteLaplacianZeroInlet, Fin.val_castSucc,
        downwindNeumannState_lt S' j.castSucc hj,
        downwindNeumannState_lt S j.castSucc.castSucc hj', upwindState_def, prevCell]
      split_ifs <;> rfl
    have hlast_M :
        S (Fin.last M).castSucc * discreteLaplacianZeroInlet S (Fin.last M).castSucc =
          S' (Fin.last M) * discreteLaplacianZeroInlet S' (Fin.last M) +
            S (Fin.last M).castSucc *
              (S (Fin.last M).castSucc - S (Fin.last (M + 1))) := by
      cases M with
      | zero =>
        simp [S', discreteLaplacianZeroInlet]
        ring
      | succ M =>
        have hlt : (Fin.last (M + 1)).castSucc.val + 1 < M + 3 := by simp
        have hnlt : ¬ (Fin.last (M + 1)).val + 1 < M + 2 := by simp
        simp only [S', discreteLaplacianZeroInlet,
          downwindNeumannState_lt S (Fin.last (M + 1)).castSucc hlt,
          downwindNeumannState_last S' (Fin.last (M + 1)) hnlt,
          upwindState_def, prevCell, Fin.val_castSucc, Fin.val_last, Nat.succ_ne_zero, ↓reduceDIte,
          Nat.add_sub_cancel]
        have hidx : (⟨M, Nat.lt_succ_of_lt (Nat.lt_succ_self M)⟩ : Fin (M + 2)).castSucc =
            ⟨M, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_self M))⟩ := rfl
        have hlast_eq : (⟨M + 2, hlt⟩ : Fin (M + 3)) = Fin.last (M + 2) := rfl
        rw [hidx, hlast_eq]; ring
    have hlast_M1 :
        S (Fin.last (M + 1)) * discreteLaplacianZeroInlet S (Fin.last (M + 1)) =
          S (Fin.last (M + 1)) * (S (Fin.last (M + 1)) - S (Fin.last M).castSucc) := by
      have hnlt : ¬ (Fin.last (M + 1)).val + 1 < M + 2 := by simp
      simp only [discreteLaplacianZeroInlet, downwindNeumannState_last S (Fin.last (M + 1)) hnlt,
        upwindState_def, prevCell, Fin.val_last, Nat.succ_ne_zero, ↓reduceDIte,
        Nat.add_sub_cancel]
      have hprev : (⟨M, Nat.lt_succ_of_lt (Nat.lt_succ_self M)⟩ : Fin (M + 2)) =
          (Fin.last M).castSucc := rfl
      rw [hprev]; ring
    rw [Finset.sum_congr rfl (fun j _ ↦ hinit j), hlast_M, hlast_M1]
    have hS0 : S' 0 = S 0 := rfl
    have hjumps : ∑ j : Fin M,
        (S' ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ - S' ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) ^ 2 =
        ∑ j : Fin M,
          (S ⟨j.castSucc.val + 1, Nat.succ_lt_succ j.castSucc.isLt⟩ -
            S ⟨j.castSucc.val, Nat.lt_succ_of_lt j.castSucc.isLt⟩) ^ 2 := rfl
    rw [hS0, hjumps] at ih
    have hlast_jump :
        (S ⟨(Fin.last M).val + 1, Nat.succ_lt_succ (Fin.last M).isLt⟩ -
          S ⟨(Fin.last M).val, Nat.lt_succ_of_lt (Fin.last M).isLt⟩) ^ 2 =
          (S (Fin.last (M + 1)) - S (Fin.last M).castSucc) ^ 2 := rfl
    rw [hlast_jump]
    linarith

/-- Discrete Dirichlet energy identity for `discreteDiffusionOp` with homogeneous inlet `S_in = 0`:
`∑ k, S_k D_0(S)_k = (β τ / Δx) (S_0^2 + ∑_{j=0}^{N-2} (S_{j+1} - S_j)^2)`. -/
theorem sum_mul_discreteDiffusionOp_zero_inlet {M : ℕ} (beta tau dx : ℝ)
    (S : Fin (M + 1) → ℝ) :
    ∑ k : Fin (M + 1), S k * discreteDiffusionOp beta tau dx 0 S k =
      (beta * tau / dx) *
        (S 0 ^ 2 + ∑ j : Fin M,
          (S ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ -
            S ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) ^ 2) := by
  have hterm : ∀ k : Fin (M + 1),
      S k * discreteDiffusionOp beta tau dx 0 S k =
        (beta * tau / dx) * (S k * discreteLaplacianZeroInlet S k) := by
    intro k; simp only [discreteDiffusionOp_def, discreteLaplacianZeroInlet]; ring
  simp_rw [hterm, ← Finset.mul_sum, sum_mul_discreteLaplacianZeroInlet]

/-- Positive semi-definiteness of `discreteDiffusionOp` for `β, τ ≥ 0` and `Δx > 0`. -/
theorem sum_mul_discreteDiffusionOp_nonneg {M : ℕ} {beta tau dx : ℝ}
    (hbeta : 0 ≤ beta) (htau : 0 ≤ tau) (hdx : 0 < dx) (S : Fin (M + 1) → ℝ) :
    0 ≤ ∑ k : Fin (M + 1), S k * discreteDiffusionOp beta tau dx 0 S k := by
  rw [sum_mul_discreteDiffusionOp_zero_inlet]
  exact mul_nonneg (div_nonneg (mul_nonneg hbeta htau) hdx.le)
    (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- Strict positive-definiteness of `discreteDiffusionOp` for `β, τ, Δx > 0` and `S ≠ 0`. -/
theorem sum_mul_discreteDiffusionOp_pos_of_ne_zero {M : ℕ} {beta tau dx : ℝ}
    (hbeta : 0 < beta) (htau : 0 < tau) (hdx : 0 < dx) {S : Fin (M + 1) → ℝ} (hS : S ≠ 0) :
    0 < ∑ k : Fin (M + 1), S k * discreteDiffusionOp beta tau dx 0 S k := by
  refine lt_of_le_of_ne (sum_mul_discreteDiffusionOp_nonneg hbeta.le htau.le hdx S) ?_
  intro heq
  symm at heq
  rw [sum_mul_discreteDiffusionOp_zero_inlet, mul_eq_zero] at heq
  have hc_ne : beta * tau / dx ≠ 0 := (div_pos (mul_pos hbeta htau) hdx).ne'
  have hsum0 := heq.resolve_left hc_ne
  have h0_nn : 0 ≤ S 0 ^ 2 := sq_nonneg _
  have hj_nn : 0 ≤ ∑ j : Fin M,
      (S ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ - S ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  obtain ⟨hS0_sq, hsum_j0⟩ := (add_eq_zero_iff_of_nonneg h0_nn hj_nn).mp hsum0
  have hS0 : S 0 = 0 := sq_eq_zero_iff.mp hS0_sq
  have hsteps : ∀ j : Fin M,
      S ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ = S ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ := by
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hsum_j0
    intro j
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (hall j (Finset.mem_univ j)))
  apply hS
  ext k
  obtain ⟨m, hm⟩ := k
  induction m with
  | zero => exact hS0
  | succ m ih =>
    have hm' : m < M := Nat.lt_of_succ_lt_succ hm
    exact (hsteps ⟨m, hm'⟩).trans (ih (Nat.lt_succ_of_lt hm'))

/-- Homogeneous linear part of `discreteDiffusionOp` (`S_in = 0`). -/
@[expose] def discreteDiffusionLin {N : ℕ} (beta tau dx : ℝ) : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ) where
  toFun v k := discreteDiffusionOp beta tau dx 0 v k
  map_add' u v := by
    ext k
    simp only [Pi.add_apply, discreteDiffusionOp_def, upwindState_def, downwindNeumannState_def]
    split_ifs <;> ring
  map_smul' a v := by
    ext k
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, discreteDiffusionOp_def,
      upwindState_def, downwindNeumannState_def]
    split_ifs <;> ring

/-- Tridiagonal linear Jacobian operator of `hcDiffusion` at `S = 0` with slope `df₀ = f'(0)`. -/
@[expose] def hcDiffusionZeroJacobianLin {N : ℕ} (df₀ beta tau dx lam : ℝ) :
    (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ) :=
  ccfvmJacobianLin (fun _ ↦ df₀) tau dx + lam • discreteDiffusionLin beta tau dx

/-- Continuous linear map realizing `hcDiffusionZeroJacobianLin` on `Fin N → ℝ`. -/
@[expose] def hcDiffusionZeroJacobianCLM {N : ℕ} (df₀ beta tau dx lam : ℝ) :
    (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) :=
  (hcDiffusionZeroJacobianLin df₀ beta tau dx lam).toContinuousLinearMap

private lemma hcDiffusionZeroJacobian_eq {N : ℕ} (df₀ beta tau dx lam : ℝ)
    (v : Fin N → ℝ) (k : Fin N) :
    hcDiffusionZeroJacobianCLM df₀ beta tau dx lam v k =
      (1 / tau + df₀ / dx + 2 * (lam * beta * tau / dx)) * v k -
        (if hk : k.val = 0 then 0 else
          (df₀ / dx + lam * beta * tau / dx) * v (prevCell k hk)) -
        (lam * beta * tau / dx) * downwindNeumannState v k := by
  simp only [hcDiffusionZeroJacobianCLM, hcDiffusionZeroJacobianLin,
    LinearMap.coe_toContinuousLinearMap', LinearMap.add_apply, LinearMap.smul_apply,
    ccfvmJacobianLin, discreteDiffusionLin, discreteDiffusionOp_def, upwindState_def,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs <;> ring

private lemma hcDiffusionZeroJacobian_nonneg_of_apply_nonneg {M : ℕ}
    {df₀ beta tau dx lam : ℝ} (htau : 0 < tau) (hdx : 0 < dx) (hbeta : 0 < beta)
    (hlam : 0 < lam) (hdf₀ : 0 ≤ df₀) {w : Fin (M + 1) → ℝ}
    (hw : ∀ k : Fin (M + 1), 0 ≤ hcDiffusionZeroJacobianCLM df₀ beta tau dx lam w k) :
    ∀ k : Fin (M + 1), 0 ≤ w k := by
  have ha : 0 < 1 / tau := one_div_pos.mpr htau
  have hb : 0 < df₀ / dx + lam * beta * tau / dx :=
    add_pos_of_nonneg_of_pos (div_nonneg hdf₀ hdx.le)
      (div_pos (mul_pos (mul_pos hlam hbeta) htau) hdx)
  have hd : 0 < lam * beta * tau / dx :=
    div_pos (mul_pos (mul_pos hlam hbeta) htau) hdx
  by_contra hneg
  push Not at hneg
  obtain ⟨k₀, hk₀⟩ := hneg
  obtain ⟨kmin, _, hmin⟩ := Finset.exists_min_image Finset.univ w Finset.univ_nonempty
  have hwmin : w kmin < 0 := lt_of_le_of_lt (hmin k₀ (Finset.mem_univ k₀)) hk₀
  have hge := hw kmin
  rw [hcDiffusionZeroJacobian_eq] at hge
  have hdn : w kmin ≤ downwindNeumannState w kmin := by
    rw [downwindNeumannState_def]
    split_ifs with hlt
    · exact hmin _ (Finset.mem_univ _)
    · exact le_rfl
  by_cases hk0 : kmin.val = 0
  · simp only [hk0, ↓reduceDIte] at hge; nlinarith
  · simp only [hk0, ↓reduceDIte] at hge
    have hup : w kmin ≤ w (prevCell kmin hk0) := hmin _ (Finset.mem_univ _)
    nlinarith

/-- Global tridiagonal coupling at `λ > 0`: starting from `S_prev = 0` and initial guess `S⁽⁰⁾ = 0`
with `S_in > 0`, `β > 0`, `λ > 0`, `f(0) = 0`, `f'(0) ≥ 0`, and `f(S_in) ≥ 0`, the first Newton
step `S⁽¹⁾` for `hcDiffusion` exists uniquely and satisfies `S_k⁽¹⁾ > 0` across **all** `N` cells
simultaneously, breaking the 1-cell-per-Newton-step hyperbolic barrier. -/
theorem hcDiffusion_firstNewtonStep_pos {N : ℕ} {f : ℝ → ℝ} {df₀ beta tau dx S_in lam : ℝ}
    (htau : 0 < tau) (hdx : 0 < dx) (hbeta : 0 < beta) (hlam : 0 < lam)
    (hSin : 0 < S_in) (hf0 : f 0 = 0) (hdf₀ : 0 ≤ df₀) (hfSin : 0 ≤ f S_in) :
    ∃! S₁ : Fin N → ℝ,
      hcDiffusionZeroJacobianCLM df₀ beta tau dx lam S₁ =
        -hcDiffusion (ccfvmResidual f tau dx S_in 0) (discreteDiffusionOp beta tau dx S_in) 0 lam ∧
      ∀ k : Fin N, 0 < S₁ k := by
  cases N with
  | zero =>
    refine ⟨0, ⟨by ext k; exact Fin.elim0 k, fun k ↦ Fin.elim0 k⟩,
      fun S' _ ↦ by ext k; exact Fin.elim0 k⟩
  | succ M =>
    have hinj : Function.Injective (hcDiffusionZeroJacobianLin df₀ beta tau dx lam :
        (Fin (M + 1) → ℝ) →ₗ[ℝ] Fin (M + 1) → ℝ) := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      have hlin_v : hcDiffusionZeroJacobianCLM df₀ beta tau dx lam v = 0 := hv
      have hlin_neg : hcDiffusionZeroJacobianCLM df₀ beta tau dx lam (-v) = 0 := by
        change hcDiffusionZeroJacobianLin df₀ beta tau dx lam (-v) = 0
        rw [map_neg, hv, neg_zero]
      have h1 := hcDiffusionZeroJacobian_nonneg_of_apply_nonneg htau hdx hbeta hlam hdf₀
        (fun k ↦ by rw [hlin_v]; simp)
      have h2 := hcDiffusionZeroJacobian_nonneg_of_apply_nonneg htau hdx hbeta hlam hdf₀
        (fun k ↦ by rw [hlin_neg]; simp)
      ext k; exact le_antisymm (neg_nonneg.mp (h2 k)) (h1 k)
    have hbij : Function.Bijective (hcDiffusionZeroJacobianLin df₀ beta tau dx lam :
        (Fin (M + 1) → ℝ) →ₗ[ℝ] Fin (M + 1) → ℝ) :=
      ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    let rhs : Fin (M + 1) → ℝ :=
      -hcDiffusion (ccfvmResidual f tau dx S_in 0) (discreteDiffusionOp beta tau dx S_in) 0 lam
    obtain ⟨S₁, hS₁_eq⟩ := hbij.2 rhs
    have hS₁_clm : hcDiffusionZeroJacobianCLM df₀ beta tau dx lam S₁ = rhs := hS₁_eq
    refine ⟨S₁, ⟨hS₁_clm, ?_⟩, fun S' ⟨hS'_eq, _⟩ ↦ hinj (hS'_eq.trans hS₁_clm.symm)⟩
    have ha : 0 < 1 / tau := one_div_pos.mpr htau
    have hb : 0 < df₀ / dx + lam * beta * tau / dx :=
      add_pos_of_nonneg_of_pos (div_nonneg hdf₀ hdx.le)
        (div_pos (mul_pos (mul_pos hlam hbeta) htau) hdx)
    have hd : 0 < lam * beta * tau / dx :=
      div_pos (mul_pos (mul_pos hlam hbeta) htau) hdx
    have hrhs_zero : 0 < rhs 0 := by
      simp only [rhs, hcDiffusion, additiveHomotopy_def, Pi.neg_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, ccfvmResidual_zero, Pi.zero_apply, sub_zero, zero_div, hf0,
        zero_sub, neg_div, discreteDiffusionOp_def, upwindState_zero, downwindNeumannState_def]
      split_ifs
      all_goals
        have h1 : 0 ≤ f S_in / dx := div_nonneg hfSin hdx.le
        have h2 : 0 < lam * (beta * tau / dx * S_in) :=
          mul_pos hlam (mul_pos (div_pos (mul_pos hbeta htau) hdx) hSin)
        linarith
    have hrhs_succ : ∀ m : ℕ, (hm : m + 1 < M + 1) → rhs ⟨m + 1, hm⟩ = 0 := by
      intro m hm
      have hne0 : (⟨m + 1, hm⟩ : Fin (M + 1)).val ≠ 0 := Nat.succ_ne_zero m
      simp only [rhs, hcDiffusion, additiveHomotopy_def, Pi.neg_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, ccfvmResidual_succ, Pi.zero_apply, sub_zero, zero_div, hf0,
        discreteDiffusionOp_def, upwindState_def, downwindNeumannState_def, hne0, ↓reduceDIte]
      split_ifs <;> simp
    have hnonneg : ∀ k : Fin (M + 1), 0 ≤ S₁ k := by
      refine hcDiffusionZeroJacobian_nonneg_of_apply_nonneg htau hdx hbeta hlam hdf₀ fun k ↦ ?_
      rw [hS₁_clm]
      cases k with
      | mk m hm =>
        cases m with
        | zero => exact hrhs_zero.le
        | succ m => exact (hrhs_succ m hm).ge
    have hpos0 : 0 < S₁ 0 := by
      have heq0 := congrFun hS₁_clm 0
      rw [hcDiffusionZeroJacobian_eq] at heq0
      simp only [Fin.val_zero, ↓reduceDIte] at heq0
      have hdn0 : 0 ≤ downwindNeumannState S₁ 0 := by
        rw [downwindNeumannState_def]; split_ifs <;> exact hnonneg _
      nlinarith
    intro ⟨m, hm⟩
    induction m with
    | zero => exact hpos0
    | succ m ih =>
      have heq_s := congrFun hS₁_clm ⟨m + 1, hm⟩
      rw [hcDiffusionZeroJacobian_eq] at heq_s
      have hne0 : (⟨m + 1, hm⟩ : Fin (M + 1)).val ≠ 0 := Nat.succ_ne_zero m
      simp only [hne0, ↓reduceDIte, prevCell, Nat.add_sub_cancel] at heq_s
      rw [hrhs_succ m hm] at heq_s
      have hdn_s : 0 ≤ downwindNeumannState S₁ ⟨m + 1, hm⟩ := by
        rw [downwindNeumannState_def]; split_ifs <;> exact hnonneg _
      have hprev_pos : 0 < S₁ ⟨m, Nat.lt_of_succ_lt hm⟩ := ih (Nat.lt_of_succ_lt hm)
      nlinarith

/-- Diffusive limit as `λ → ∞`: `λ⁻¹ • H_d(S; λ) → D(S)` as `λ → +∞`. -/
theorem tendsto_inv_smul_hcDiffusion {N : ℕ} (F D : (Fin N → ℝ) → (Fin N → ℝ))
    (S : Fin N → ℝ) :
    Tendsto (fun lam : ℝ ↦ lam⁻¹ • hcDiffusion F D S lam) atTop (nhds (D S)) := by
  have hev : (fun lam : ℝ ↦ lam⁻¹ • hcDiffusion F D S lam) =ᶠ[atTop]
      fun lam : ℝ ↦ lam⁻¹ • F S + D S := by
    filter_upwards [eventually_ne_atTop (0 : ℝ)] with lam hlam
    simp only [hcDiffusion, additiveHomotopy_def, smul_add, smul_smul,
      inv_mul_cancel₀ hlam, one_smul]
  have hlim : Tendsto (fun lam : ℝ ↦ lam⁻¹ • F S + D S) atTop (nhds ((0 : ℝ) • F S + D S)) :=
    (tendsto_inv_atTop_zero.smul_const (F S)).add tendsto_const_nhds
  rw [zero_smul, zero_add] at hlim
  exact hlim.congr' hev.symm

/-- Unique steady diffusive profile: for `β, τ, Δx > 0`, `D(S) = 0` with inlet `S_i` holds if and
only if `S_k = S_i` identically across all cells. -/
theorem discreteDiffusionOp_eq_zero_iff_const {N : ℕ} {beta tau dx S_i : ℝ}
    (hbeta : 0 < beta) (htau : 0 < tau) (hdx : 0 < dx) (S : Fin N → ℝ) :
    discreteDiffusionOp beta tau dx S_i S = 0 ↔ ∀ k : Fin N, S k = S_i := by
  constructor
  · intro hD
    by_cases hN0 : N = 0
    · subst hN0; intro k; exact Fin.elim0 k
    · obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN0
      let u : Fin (M + 1) → ℝ := fun k ↦ S k - S_i
      have huD : discreteDiffusionOp beta tau dx 0 u = 0 := by
        ext k
        have hDk := congrFun hD k
        simp only [u, discreteDiffusionOp_def, upwindState_def, downwindNeumannState_def,
          Pi.zero_apply] at hDk ⊢
        by_cases hk0 : k.val = 0
        · simp only [hk0, ↓reduceDIte] at hDk ⊢
          split_ifs at hDk ⊢ <;> linear_combination hDk
        · simp only [hk0, ↓reduceDIte] at hDk ⊢
          split_ifs at hDk ⊢ <;> linear_combination hDk
      have hu0 : u = 0 := by
        by_contra hne
        have hpos := sum_mul_discreteDiffusionOp_pos_of_ne_zero hbeta htau hdx hne
        simp [huD] at hpos
      intro k
      exact sub_eq_zero.mp (congrFun hu0 k)
  · intro hconst
    ext k
    simp only [discreteDiffusionOp_def, upwindState_def, downwindNeumannState_def, Pi.zero_apply]
    by_cases hk0 : k.val = 0
    · simp only [hk0, ↓reduceDIte, hconst]; split_ifs <;> ring
    · simp only [hk0, ↓reduceDIte, hconst]; split_ifs <;> ring

/-- Compiling counterexample to omitting the leading minus sign in Eq. (6b) of `hc.tex`: for
`N = 1`, `β = τ = Δx = 1`, `S_in = 0`, and `S = 1`, the unsigned diffusion stencil
`+β (τ / Δx) (S_{k-1} - 2 S_k + S_{k+1}) = -discreteDiffusionOp 1 1 1 0 S` has negative quadratic
form `-1 < 0` rather than positive-definite dissipation. -/
theorem literalDiffusionSign_neg_energy_counterexample :
    ∑ k : Fin 1, (1 : Fin 1 → ℝ) k * (-discreteDiffusionOp 1 1 1 0 (fun _ ↦ 1) k) = -1 := by
  rw [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, discreteDiffusionOp_def,
    upwindState_zero, downwindNeumannState_last (fun _ : Fin 1 ↦ (1 : ℝ)) 0 (by simp)]
  norm_num

/-- Compiling counterexample to omitting the orientation sign in Eq. (10b) of `hc.tex`: along a
decreasing-`λ` path with `λ(s) = 1/2`, `λ̇(s) = -1`, and `r(s) = 1/2`, the unsigned ratio
`r(s) λ̇(s) / λ(s)` equals `-1 ∉ [0, 1]`, whereas `normalizedConvMetric` equals `1 ∈ [0, 1]`. -/
theorem literalConvRatio_neg_counterexample :
    literalConvRatio (1 / 2) (1 / 2) (-1) = -1 ∧
      normalizedConvMetric (1 / 2) (1 / 2) (-1) = 1 := by
  norm_num [literalConvRatio_def, normalizedConvMetric_def]

/-- CFL-scaled artificial diffusion coefficient `β(ω) = ω * M_max`. -/
@[expose] def cflDiffusionCoeff (omega M_max : ℝ) : ℝ := omega * M_max

theorem cflDiffusionCoeff_def (omega M_max : ℝ) :
    cflDiffusionCoeff omega M_max = omega * M_max := rfl

theorem cflDiffusionCoeff_strictMono {M_max : ℝ} (hM : 0 < M_max) :
    StrictMono (fun omega ↦ cflDiffusionCoeff omega M_max) :=
  fun _ _ h ↦ mul_lt_mul_of_pos_right h hM

theorem cflDiffusionCoeff_nonneg {omega M_max : ℝ} (homega : 0 ≤ omega) (hM : 0 ≤ M_max) :
    0 ≤ cflDiffusionCoeff omega M_max :=
  mul_nonneg homega hM

/-! ### 2.2--2.3 Flux-Homotopy Designs (`H_lin` and `H_c`) -/

/-- Convex-combination fractional flow `f_λ(S) = λ f_aux(S) + (1 - λ) f(S)`. -/
@[expose] def convexComboFlux (f f_aux : ℝ → ℝ) (lam S : ℝ) : ℝ :=
  lam * f_aux S + (1 - lam) * f S

theorem convexComboFlux_def (f f_aux : ℝ → ℝ) (lam S : ℝ) :
    convexComboFlux f f_aux lam S = lam * f_aux S + (1 - lam) * f S := rfl

@[simp]
theorem convexComboFlux_zero (f f_aux : ℝ → ℝ) (S : ℝ) :
    convexComboFlux f f_aux 0 S = f S := by simp [convexComboFlux_def]

@[simp]
theorem convexComboFlux_one (f f_aux : ℝ → ℝ) (S : ℝ) :
    convexComboFlux f f_aux 1 S = f_aux S := by simp [convexComboFlux_def]

/-- Flux-homotopy continuation residual `H(S; λ) = λ G_aux(S) + (1 - λ) F(S)` used for both
linear relative permeabilities (`f_aux = f_lin`, Eq. 7) and convex/concave hulls
(`f_aux = f_c`, Eq. 8). -/
@[expose] def hcFluxHomotopy {N : ℕ} (f f_aux : ℝ → ℝ) (tau dx S_in : ℝ) (S_prev S : Fin N → ℝ)
    (lam : ℝ) : Fin N → ℝ :=
  convexHomotopy (ccfvmResidual f tau dx S_in S_prev) (ccfvmResidual f_aux tau dx S_in S_prev) S lam

theorem hcFluxHomotopy_def {N : ℕ} (f f_aux : ℝ → ℝ) (tau dx S_in : ℝ) (S_prev S : Fin N → ℝ)
    (lam : ℝ) :
    hcFluxHomotopy f f_aux tau dx S_in S_prev S lam =
      convexHomotopy (ccfvmResidual f tau dx S_in S_prev)
        (ccfvmResidual f_aux tau dx S_in S_prev) S lam := rfl

@[simp]
theorem hcFluxHomotopy_zero {N : ℕ} (f f_aux : ℝ → ℝ) (tau dx S_in : ℝ)
    (S_prev S : Fin N → ℝ) :
    hcFluxHomotopy f f_aux tau dx S_in S_prev S 0 = ccfvmResidual f tau dx S_in S_prev S := by
  simp [hcFluxHomotopy_def, convexHomotopy_def]

@[simp]
theorem hcFluxHomotopy_one {N : ℕ} (f f_aux : ℝ → ℝ) (tau dx S_in : ℝ)
    (S_prev S : Fin N → ℝ) :
    hcFluxHomotopy f f_aux tau dx S_in S_prev S 1 =
      ccfvmResidual f_aux tau dx S_in S_prev S := by
  simp [hcFluxHomotopy_def, convexHomotopy_def]

/-- Equivalence with interpolated flux: `hcFluxHomotopy` coincides identically with the upwind
CCFVM residual for `convexComboFlux f f_aux lam`. -/
theorem hcFluxHomotopy_eq_ccfvmResidual {N : ℕ} (f f_aux : ℝ → ℝ) (tau dx S_in : ℝ)
    (S_prev S : Fin N → ℝ) (lam : ℝ) :
    hcFluxHomotopy f f_aux tau dx S_in S_prev S lam =
      ccfvmResidual (convexComboFlux f f_aux lam) tau dx S_in S_prev S := by
  ext k
  simp only [hcFluxHomotopy_def, convexHomotopy_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    ccfvmResidual_def, convexComboFlux_def]
  ring

/-- Closed-form geometric saturation profile
`S_k⁽¹⁾ = (f_in / σ₀) (c σ₀ / (1 + c σ₀))^{k + 1}` (`c = τ / Δx`) after one Newton step from
`S⁽⁰⁾ = 0` at `λ = 1` for an auxiliary flux with `f_aux(0) = 0` and `f_aux'(0) = σ₀ > 0`. -/
@[expose] def geometricNewtonProfile (c sigma₀ f_in : ℝ) (k : ℕ) : ℝ :=
  (f_in / sigma₀) * (c * sigma₀ / (1 + c * sigma₀)) ^ (k + 1)

theorem geometricNewtonProfile_def (c sigma₀ f_in : ℝ) (k : ℕ) :
    geometricNewtonProfile c sigma₀ f_in k =
      (f_in / sigma₀) * (c * sigma₀ / (1 + c * sigma₀)) ^ (k + 1) := rfl

/-- Strict positivity of `geometricNewtonProfile` in every cell `k` when `c, σ₀, f_in > 0`. -/
theorem geometricNewtonProfile_pos {c sigma₀ f_in : ℝ} (hc : 0 < c) (hsigma : 0 < sigma₀)
    (hfin : 0 < f_in) (k : ℕ) :
    0 < geometricNewtonProfile c sigma₀ f_in k := by
  rw [geometricNewtonProfile_def]
  have h1 : 0 < f_in / sigma₀ := div_pos hfin hsigma
  have h2 : 0 < c * sigma₀ / (1 + c * sigma₀) :=
    div_pos (mul_pos hc hsigma) (by linarith [mul_pos hc hsigma])
  exact mul_pos h1 (pow_pos h2 (k + 1))

/-- Verification that `geometricNewtonProfile` solves the linearized Newton step equation
`J_aux(0) S⁽¹⁾ = -H(0; 1)` at `λ = 1` from `S_prev = 0, S⁽⁰⁾ = 0`. -/
theorem ccfvmJacobianCLM_geometricNewtonProfile {N : ℕ} {f_aux : ℝ → ℝ}
    {tau dx S_in sigma₀ : ℝ} (htau : 0 < tau) (hdx : 0 < dx) (hsigma : 0 < sigma₀)
    (hf0 : f_aux 0 = 0) :
    ccfvmJacobianCLM (fun _ : Fin N ↦ sigma₀) tau dx
      (fun k : Fin N ↦ geometricNewtonProfile (tau / dx) sigma₀ (f_aux S_in) k.val) =
      -ccfvmResidual f_aux tau dx S_in 0 0 := by
  have htau_ne : tau ≠ 0 := htau.ne'
  have hdx_ne : dx ≠ 0 := hdx.ne'
  have hsigma_ne : sigma₀ ≠ 0 := hsigma.ne'
  have hden_ne : 1 + (tau / dx) * sigma₀ ≠ 0 :=
    (by linarith [mul_pos (div_pos htau hdx) hsigma] : 0 < 1 + (tau / dx) * sigma₀).ne'
  ext ⟨m, hm⟩
  cases m with
  | zero =>
    let : NeZero N := ⟨Nat.ne_of_gt hm⟩
    have h0 : (⟨0, hm⟩ : Fin N) = 0 := rfl
    rw [h0]
    simp only [ccfvmJacobianCLM_apply, Fin.val_zero, ↓reduceDIte, Pi.neg_apply,
      ccfvmResidual_zero, Pi.zero_apply, sub_zero, zero_div, hf0, geometricNewtonProfile_def,
      zero_add, pow_one]
    field_simp [htau_ne, hdx_ne, hsigma_ne, hden_ne]
    ring
  | succ m =>
    have hne0 : (⟨m + 1, hm⟩ : Fin N).val ≠ 0 := Nat.succ_ne_zero m
    simp only [ccfvmJacobianCLM_apply, hne0, ↓reduceDIte, prevCell, Nat.add_sub_cancel,
      Pi.neg_apply, ccfvmResidual_succ, Pi.zero_apply, zero_div, hf0, sub_self,
      geometricNewtonProfile_def, pow_succ]
    field_simp [htau_ne, hdx_ne, hsigma_ne, hden_ne]
    ring

/-- Immediate multi-cell front propagation in one Newton step for non-degenerate auxiliary fluxes
(`f_lin` with `σ₀ = M⁻¹` and `f_c` with `σ₀ = σ_s`): at `λ = 1` from `S_prev = 0, S⁽⁰⁾ = 0` with
`f_aux(0) = 0`, `f_aux'(0) = σ₀ > 0`, and `f_aux(S_in) > 0`, any first Newton step `S⁽¹⁾` has the
closed-form geometric profile `S_k⁽¹⁾ = (f_aux(S_in) / σ₀) (c σ₀ / (1 + c σ₀))^{k+1} > 0`
(`c = τ / Δx`) across **all** `N` cells simultaneously. -/
theorem hcFluxHomotopy_firstNewtonStep_eq_geometric {N : ℕ} {f f_aux : ℝ → ℝ}
    {tau dx S_in sigma₀ : ℝ} {S₁ : Fin N → ℝ}
    (htau : 0 < tau) (hdx : 0 < dx) (hsigma : 0 < sigma₀)
    (hf0 : f_aux 0 = 0) (hfin : 0 < f_aux S_in)
    (hstep : ccfvmJacobianCLM (fun _ : Fin N ↦ sigma₀) tau dx S₁ =
      -hcFluxHomotopy f f_aux tau dx S_in 0 0 1) :
    (∀ k : Fin N, S₁ k = geometricNewtonProfile (tau / dx) sigma₀ (f_aux S_in) k.val) ∧
      (∀ k : Fin N, 0 < S₁ k) := by
  have hinj : Function.Injective (ccfvmJacobianCLM (fun _ : Fin N ↦ sigma₀) tau dx) := by
    have h := homotopyStateJacobian_ccfvm_injective (N := N) (df := fun _ ↦ sigma₀)
      (df_aux := fun _ ↦ sigma₀) htau hdx ⟨zero_le_one, le_rfl⟩
      (fun _ ↦ hsigma.le) (fun _ ↦ hsigma.le)
    rwa [homotopyStateJacobian_ccfvm_eq,
      show (fun _ : Fin N ↦ (1 : ℝ) * sigma₀ + (1 - 1) * sigma₀) = fun _ ↦ sigma₀ by
        ext; ring] at h
  rw [hcFluxHomotopy_one] at hstep
  have hprof : ccfvmJacobianCLM (fun _ : Fin N ↦ sigma₀) tau dx
      (fun k : Fin N ↦ geometricNewtonProfile (tau / dx) sigma₀ (f_aux S_in) k.val) =
      -ccfvmResidual f_aux tau dx S_in 0 0 :=
    ccfvmJacobianCLM_geometricNewtonProfile (N := N) htau hdx hsigma hf0
  have heq : S₁ = fun k : Fin N ↦ geometricNewtonProfile (tau / dx) sigma₀ (f_aux S_in) k.val :=
    hinj (hstep.trans hprof.symm)
  refine ⟨fun k ↦ congrFun heq k, fun k ↦ ?_⟩
  rw [congrFun heq k]
  exact geometricNewtonProfile_pos (div_pos htau hdx) hsigma hfin k.val

/-! ### 3. HC Curve Traceability Metrics (Section 3.2, Eqs. 9--10b) -/

/-- Corrector convergence predicate at tangent step `γ`: Newton iteration converges for
`H(X; λ_pred(s)(γ)) = 0` starting from `S_pred(s)(γ)` (Eq. 10a). -/
@[expose] def fvPredictorConverges {N : ℕ} (F G : (Fin N → ℝ) → (Fin N → ℝ))
    (Jinv : ℝ → (Fin N → ℝ) → (Fin N → ℝ) →L[ℝ] (Fin N → ℝ))
    (q : ℝ → WithLp 2 ((Fin N → ℝ) × ℝ)) (s γ : ℝ) : Prop :=
  ConvergesNewtonOpToRoot
    (fun X ↦ convexHomotopy F G X (WithLp.ofLp (tangentPredictor q s γ)).2)
    (Jinv (WithLp.ofLp (tangentPredictor q s γ)).2)
    (WithLp.ofLp (tangentPredictor q s γ)).1

theorem fvPredictorConverges_def {N : ℕ} (F G : (Fin N → ℝ) → (Fin N → ℝ))
    (Jinv : ℝ → (Fin N → ℝ) → (Fin N → ℝ) →L[ℝ] (Fin N → ℝ))
    (q : ℝ → WithLp 2 ((Fin N → ℝ) × ℝ)) (s γ : ℝ) :
    fvPredictorConverges F G Jinv q s γ ↔
      ConvergesNewtonOpToRoot
        (fun X ↦ convexHomotopy F G X (WithLp.ofLp (tangentPredictor q s γ)).2)
        (Jinv (WithLp.ofLp (tangentPredictor q s γ)).2)
        (WithLp.ofLp (tangentPredictor q s γ)).1 := Iff.rfl

/-- Uniform arclength predictor error scaling `e ≤ (1/2) s_tot^2 K / n^2` (Eq. 9) on
`WithLp 2 ((Fin N → ℝ) × ℝ)`. -/
theorem fv_norm_sub_tangentPredictor_div_nat_le {N : ℕ} {q : ℝ → WithLp 2 ((Fin N → ℝ) × ℝ)}
    {s sTot K : ℝ} {n : ℕ} (hn : n ≠ 0)
    (hq : ∀ t ∈ uIcc s (s + sTot / (n : ℝ)), DifferentiableAt ℝ q t)
    (hdq : ∀ t ∈ uIcc s (s + sTot / (n : ℝ)), DifferentiableAt ℝ (deriv q) t)
    (hK : ∀ t ∈ uIcc s (s + sTot / (n : ℝ)), curveCurvature q t ≤ K) :
    ‖q (s + sTot / (n : ℝ)) - tangentPredictor q s (sTot / (n : ℝ))‖ ≤
      sTot ^ 2 * K / (2 * (n : ℝ) ^ 2) :=
  norm_sub_tangentPredictor_div_nat_le hn hq hdq hK

/-- Orientation-signed representation `r̃(s) = -r(s) λ̇(s) / λ(s) ∈ [0, 1]` and single-step
target reachability `r̃(s) = 1 ↔ λ(s) + r(s) λ̇(s) = 0` when `λ(s) > 0` and `λ̇(s) < 0`
(Eq. 10b). -/
theorem fv_normalizedConvMetric_orientation_and_reachability {N : ℕ}
    (F G : (Fin N → ℝ) → (Fin N → ℝ))
    (Jinv : ℝ → (Fin N → ℝ) → (Fin N → ℝ) →L[ℝ] (Fin N → ℝ))
    (q : ℝ → WithLp 2 ((Fin N → ℝ) × ℝ)) (s : ℝ)
    (hlam : 0 < (WithLp.ofLp (q s)).2)
    (hlamDot : deriv (fun t ↦ (WithLp.ofLp (q t)).2) s < 0) :
    let lam := (WithLp.ofLp (q s)).2
    let lamDot := deriv (fun t ↦ (WithLp.ofLp (q t)).2) s
    let r := maxPredictorStep (fvPredictorConverges F G Jinv q s) (-lam / lamDot)
    normalizedConvMetric r lam lamDot = -r * lamDot / lam ∧
    normalizedConvMetric r lam lamDot ∈ Icc (0 : ℝ) 1 ∧
    (normalizedConvMetric r lam lamDot = 1 ↔ lam + r * lamDot = 0) := by
  dsimp only
  let conv := fvPredictorConverges F G Jinv q s
  let lam := (WithLp.ofLp (q s)).2
  let lamDot := deriv (fun t ↦ (WithLp.ofLp (q t)).2) s
  refine ⟨(normalizedConvMetric_eq_signedConvMetric_of_lamDot_neg conv lam hlamDot).trans
      (signedConvMetric_def _ _ _),
    normalizedConvMetric_mem_Icc_of_target_cap conv hlam hlamDot, ?_⟩
  rw [normalizedConvMetric_eq_one_iff conv hlam hlamDot]
  have hne : lamDot ≠ 0 := hlamDot.ne
  exact ⟨fun hr ↦ by rw [hr, div_mul_cancel₀ (-lam) hne, add_neg_cancel],
    fun h0 ↦ by
      have hmul : maxPredictorStep conv (-lam / lamDot) * lamDot = -lam := by linarith
      rw [← mul_div_cancel_right₀ (maxPredictorStep conv (-lam / lamDot)) hne, hmul]⟩

/-- Curvature-controlled lower bound on the normalized convergence metric (Eq. 10b): when
`λ(s) > 0`, `λ̇(s) < 0`, curvature is bounded by `K > 0`, and Newton converges from every state
inside the target corrector ball `Metric.closedBall (S(s + γ)) ρ` (`ρ > 0`), we have
`r̃(s) ≥ min 1 ((|λ̇(s)| / λ(s)) * √(2 ρ / K))`. -/
theorem fv_normalizedConvMetric_ge_min_one_sqrt {N : ℕ}
    (F G : (Fin N → ℝ) → (Fin N → ℝ))
    (Jinv : ℝ → (Fin N → ℝ) → (Fin N → ℝ) →L[ℝ] (Fin N → ℝ))
    (q : ℝ → WithLp 2 ((Fin N → ℝ) × ℝ)) {s K ρ : ℝ}
    (hK_pos : 0 < K) (hρ : 0 ≤ ρ)
    (hlam : 0 < (WithLp.ofLp (q s)).2)
    (hlamDot : deriv (fun t ↦ (WithLp.ofLp (q t)).2) s < 0)
    (hq : ∀ t ∈ uIcc s (s + min (-(WithLp.ofLp (q s)).2 /
      deriv (fun t ↦ (WithLp.ofLp (q t)).2) s) (Real.sqrt (2 * ρ / K))), DifferentiableAt ℝ q t)
    (hdq : ∀ t ∈ uIcc s (s + min (-(WithLp.ofLp (q s)).2 /
      deriv (fun t ↦ (WithLp.ofLp (q t)).2) s) (Real.sqrt (2 * ρ / K))),
      DifferentiableAt ℝ (deriv q) t)
    (hK : ∀ t ∈ uIcc s (s + min (-(WithLp.ofLp (q s)).2 /
      deriv (fun t ↦ (WithLp.ofLp (q t)).2) s) (Real.sqrt (2 * ρ / K))), curveCurvature q t ≤ K)
    (hball : ∀ γ ∈ Ioc 0 (min (-(WithLp.ofLp (q s)).2 /
      deriv (fun t ↦ (WithLp.ofLp (q t)).2) s) (Real.sqrt (2 * ρ / K))),
      (WithLp.ofLp (tangentPredictor q s γ)).1 ∈ closedBall (WithLp.ofLp (q (s + γ))).1 ρ →
        fvPredictorConverges F G Jinv q s γ) :
    min 1 ((|deriv (fun t ↦ (WithLp.ofLp (q t)).2) s| / (WithLp.ofLp (q s)).2) *
      Real.sqrt (2 * ρ / K)) ≤
      normalizedConvMetric
        (maxPredictorStep (fvPredictorConverges F G Jinv q s)
          (-(WithLp.ofLp (q s)).2 / deriv (fun t ↦ (WithLp.ofLp (q t)).2) s))
        (WithLp.ofLp (q s)).2 (deriv (fun t ↦ (WithLp.ofLp (q t)).2) s) := by
  let lam := (WithLp.ofLp (q s)).2
  let lamDot := deriv (fun t ↦ (WithLp.ofLp (q t)).2) s
  let rMax := -lam / lamDot
  let rStar := min rMax (Real.sqrt (2 * ρ / K))
  have hrMax_pos : 0 < rMax := by
    rw [show rMax = lam / (-lamDot) by simp only [rMax]; ring]
    exact div_pos hlam (neg_pos.mpr hlamDot)
  have hrStar_nonneg : 0 ≤ rStar := le_min hrMax_pos.le (Real.sqrt_nonneg _)
  have hrStar_mem : rStar ∈ admissibleStepSet (fvPredictorConverges F G Jinv q s) rMax := by
    rw [admissibleStepSet_def]
    refine ⟨⟨hrStar_nonneg, min_le_left _ _⟩, fun γ hγ ↦ ?_⟩
    have hγ_le_sqrt : |γ| ≤ Real.sqrt (2 * ρ / K) := by
      rw [abs_of_pos hγ.1]; exact hγ.2.trans (min_le_right _ _)
    have hsub_uIcc : uIcc s (s + γ) ⊆ uIcc s (s + rStar) := by
      have hγ_pos : 0 < γ := hγ.1
      have hγ_le : γ ≤ rStar := hγ.2
      rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
      exact Icc_subset_Icc_right (by linarith)
    exact hball γ hγ (fst_tangentPredictor_mem_closedBall hK_pos hρ hγ_le_sqrt
      (fun t ht ↦ hq t (hsub_uIcc ht)) (fun t ht ↦ hdq t (hsub_uIcc ht))
      (fun t ht ↦ hK t (hsub_uIcc ht)))
  have hr_ge : rStar ≤ maxPredictorStep (fvPredictorConverges F G Jinv q s) rMax := by
    rw [maxPredictorStep_def]
    exact le_csSup (bddAbove_admissibleStepSet _ rMax) hrStar_mem
  have hfactor_nonneg : 0 ≤ |lamDot| / lam := div_nonneg (abs_nonneg _) hlam.le
  have hmul : rStar * (|lamDot| / lam) ≤
      normalizedConvMetric (maxPredictorStep (fvPredictorConverges F G Jinv q s) rMax)
        lam lamDot := by
    rw [normalizedConvMetric_def, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right hr_ge hfactor_nonneg
  have hmin_eq : min 1 ((|lamDot| / lam) * Real.sqrt (2 * ρ / K)) =
      rStar * (|lamDot| / lam) := by
    rw [min_mul_of_nonneg _ _ hfactor_nonneg]
    congr 1
    · rw [abs_of_neg hlamDot]
      have hne : lamDot ≠ 0 := hlamDot.ne
      have hlam_ne : lam ≠ 0 := hlam.ne'
      dsimp only [rMax, lam, lamDot]
      field_simp [hne, hlam_ne]
      exact (div_self hne).symm
    · ring
  rw [hmin_eq]
  exact hmul

end

end Papers.arxiv_2603_10730
