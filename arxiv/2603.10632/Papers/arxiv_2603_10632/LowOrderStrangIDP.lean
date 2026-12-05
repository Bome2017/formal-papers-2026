module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Moujaes, Dmitri Kuzmin, and
   Christian Bäumer, "Realizability-preserving finite element discretizations of the M_1 model
   for dose calculation in proton therapy", arXiv:2603.10632,
   https://arxiv.org/abs/2603.10632. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors or copyright holders is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2603_10632.FiniteElementBasis
public import Papers.arxiv_2603_10632.M1MomentModel

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Low-Order GLF Discretization and Strang Splitting IDP Analysis

Global Lax--Friedrichs (GLF) boundary flux and boundary bar states, low-order semi-discrete GLF
method and its bar-state reformulation, proof that low-order bar states belong to `\mathcal{R}_1`,
exact energy integration of the scattering subproblem, explicit SSP-RK (forward Euler and Heun)
discretization of the transport subproblem under the CFL condition, and invariant-domain
preservation (IDP) of the full three-stage Strang splitting scheme.

## Main declarations

* Boundary flux & bar states: `glfBoundaryFlux`, `boundaryBarState`,
  `glfBoundaryFlux_sub_eq_boundaryBarState`, `boundaryBarState_mem_realizable`,
  `lowOrderBarState`, `lowOrderBarState_mem_realizable`.
* Semi-discrete operators & bar-state form: `scatteringDiagApply`, `lowOrderSemiDiscreteRHS`,
  `barStateTransportRHS`, `lowOrderSemiDiscreteRHS_eq_barStateForm`.
* Scattering subproblem: `scatteringStepUpdate`, `scatteringMidpointRate`,
  `hasDerivAt_scatteringExact`, `scatteringStepUpdate_mem_realizable`.
* Transport SSP-RK & Strang splitting IDP: `forwardEulerTransportStage`, `cflTimeStep`,
  `cflTimeStep_satisfies_cfl`, `forwardEulerTransportStage_mem_realizable`, `heunTransportStep`,
  `heunTransportStep_mem_realizable`, `strangStep`, `strangStep_mem_realizable`.

## Source correspondence

* `M1Dose_MCL.tex` (`\label{sec:loworder}`, and Section 4 CFL / Heun
  discretization, lines 366–369, 428–532, and 751–757 of `arXiv:2603.10632`).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace Papers.arxiv_2603_10632

/-! ### 1. GLF Boundary Flux and Low-Order Bar States -/

/-- Global Lax--Friedrichs (GLF) numerical boundary flux
`\mathcal{F}(u, \hat{u}; \mathbf{n}) = \frac{1}{2}(\mathbf{f}(u) + \mathbf{f}(\hat{u})) \cdot
\mathbf{n} - \frac{\lambda_{\max}}{2}(\hat{u} - u)`. -/
def glfBoundaryFlux {d : ℕ} (lamMax : ℝ) (u uHat : M1State d)
    (n : EuclideanSpace ℝ (Fin d)) : M1State d :=
  (1 / 2 : ℝ) • (m1FluxVec u n + m1FluxVec uHat n) - (lamMax / 2) • (uHat - u)

theorem glfBoundaryFlux_def {d : ℕ} (lamMax : ℝ) (u uHat : M1State d)
    (n : EuclideanSpace ℝ (Fin d)) :
    glfBoundaryFlux lamMax u uHat n =
      (1 / 2 : ℝ) • (m1FluxVec u n + m1FluxVec uHat n) - (lamMax / 2) • (uHat - u) := by rfl

/-- Exterior boundary bar state
`\bar{u}^\partial = \frac{u + \hat{u}}{2} - \frac{(\mathbf{f}(\hat{u}) - \mathbf{f}(u)) \cdot
\mathbf{n}}{2 \lambda_{\max}}` (`0` when `lamMax = 0`). -/
def boundaryBarState {d : ℕ} (lamMax : ℝ) (u uHat : M1State d)
    (n : EuclideanSpace ℝ (Fin d)) : M1State d :=
  if lamMax = 0 then 0
  else (1 / 2 : ℝ) • (u + uHat) - (1 / (2 * lamMax)) • (m1FluxVec uHat n - m1FluxVec u n)

theorem boundaryBarState_def {d : ℕ} (lamMax : ℝ) (u uHat : M1State d)
    (n : EuclideanSpace ℝ (Fin d)) :
    boundaryBarState lamMax u uHat n =
      if lamMax = 0 then 0
      else (1 / 2 : ℝ) • (u + uHat) - (1 / (2 * lamMax)) • (m1FluxVec uHat n - m1FluxVec u n) := by
  rfl

/-- Algebraic bar-state identity for the lumped GLF boundary integrand:
`\mathbf{f}(u) \cdot \mathbf{n} - \mathcal{F}(u, \hat{u}; \mathbf{n}) =
\lambda_{\max} (\bar{u}^\partial - u)` whenever `lamMax ≠ 0`. -/
theorem glfBoundaryFlux_sub_eq_boundaryBarState {d : ℕ} {lamMax : ℝ} (hlam : lamMax ≠ 0)
    (u uHat : M1State d) (n : EuclideanSpace ℝ (Fin d)) :
    m1FluxVec u n - glfBoundaryFlux lamMax u uHat n =
      lamMax • (boundaryBarState lamMax u uHat n - u) := by
  rw [glfBoundaryFlux_def, boundaryBarState_def, ite_eq_right hlam]
  ext
  · dsimp
    field_simp [hlam]; ring
  · dsimp
    field_simp [hlam]; ring

/-- Realizability of the exterior GLF boundary bar state `\bar{u}^\partial ∈ \mathcal{R}_1`
whenever `u, \hat{u} ∈ \mathcal{R}_1`, `0 < lamMax`, and `‖\mathbf{n}‖ ≤ lamMax`. -/
theorem boundaryBarState_mem_realizable {d : ℕ} {lamMax : ℝ} (hlam : 0 < lamMax)
    {u uHat : M1State d} (hu : IsRealizable u) (huHat : IsRealizable uHat)
    {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ ≤ lamMax) :
    IsRealizable (boundaryBarState lamMax u uHat n) := by
  rw [boundaryBarState_def, ite_eq_right hlam.ne']
  have h1 := m1State_add_scaled_flux_mem_realizable hu hlam hn
  have h2 := m1State_sub_scaled_flux_mem_realizable huHat hlam hn
  have hcombo := isRealizable_convexCombo (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1) h1 h2
  have heq :
      (1 / 2 : ℝ) • (u + uHat) - (1 / (2 * lamMax)) • (m1FluxVec uHat n - m1FluxVec u n) =
      (1 - (1 / 2 : ℝ)) • (u + (1 / lamMax) • m1FluxVec u n) +
        (1 / 2 : ℝ) • (uHat - (1 / lamMax) • m1FluxVec uHat n) := by
    ext
    · dsimp
      field_simp [hlam.ne']; ring
    · dsimp
      field_simp [hlam.ne']; ring
  rw [heq]
  exact hcombo

/-- Low-order GLF bar state
`\bar{u}_{ij} = \frac{u_i + u_j}{2} - \frac{(\mathbf{f}(u_j) - \mathbf{f}(u_i)) \cdot
\mathbf{c}_{ij}}{2 d_{ij}}` (`0` when `d_ij = 0`). -/
def lowOrderBarState {d : ℕ} (d_ij : ℝ) (c_ij : EuclideanSpace ℝ (Fin d))
    (u_i u_j : M1State d) : M1State d :=
  if d_ij = 0 then 0
  else (1 / 2 : ℝ) • (u_i + u_j) - (1 / (2 * d_ij)) • (m1FluxVec u_j c_ij - m1FluxVec u_i c_ij)

theorem lowOrderBarState_def {d : ℕ} (d_ij : ℝ) (c_ij : EuclideanSpace ℝ (Fin d))
    (u_i u_j : M1State d) :
    lowOrderBarState d_ij c_ij u_i u_j =
      if d_ij = 0 then 0
      else (1 / 2 : ℝ) • (u_i + u_j) -
        (1 / (2 * d_ij)) • (m1FluxVec u_j c_ij - m1FluxVec u_i c_ij) := by rfl

/-- Realizability of the low-order GLF bar state: if `u_i, u_j ∈ \mathcal{R}_1`, `0 < d_{ij}`,
and `‖\mathbf{c}_{ij}‖ ≤ d_{ij}`, then `\bar{u}_{ij} ∈ \mathcal{R}_1`. -/
theorem lowOrderBarState_mem_realizable {d : ℕ} {d_ij : ℝ} (hd : 0 < d_ij)
    {c_ij : EuclideanSpace ℝ (Fin d)} (hc : ‖c_ij‖ ≤ d_ij)
    {u_i u_j : M1State d} (hui : IsRealizable u_i) (huj : IsRealizable u_j) :
    IsRealizable (lowOrderBarState d_ij c_ij u_i u_j) := by
  rw [lowOrderBarState_def, ite_eq_right hd.ne']
  have h1 := m1State_add_scaled_flux_mem_realizable hui hd hc
  have h2 := m1State_sub_scaled_flux_mem_realizable huj hd hc
  have hcombo := isRealizable_convexCombo (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1) h1 h2
  have heq :
      (1 / 2 : ℝ) • (u_i + u_j) - (1 / (2 * d_ij)) • (m1FluxVec u_j c_ij - m1FluxVec u_i c_ij) =
      (1 - (1 / 2 : ℝ)) • (u_i + (1 / d_ij) • m1FluxVec u_i c_ij) +
        (1 / 2 : ℝ) • (u_j - (1 / d_ij) • m1FluxVec u_j c_ij) := by
    ext
    · dsimp
      field_simp [hd.ne']; ring
    · dsimp
      field_simp [hd.ne']; ring
  rw [heq]
  exact hcombo

/-! ### 2. Semi-Discrete Low-Order GLF Scheme and Bar-State Form -/

/-- Action of the diagonal scattering mass matrix
`\sigma_i = \mathrm{diag}(0, m_i^T, \ldots, m_i^T)` on a state
`u = (\psi^{(0)}, \boldsymbol{\psi}^{(1)})`. -/
def scatteringDiagApply {d : ℕ} (mT : ℝ) (u : M1State d) : M1State d :=
  (0, mT • u.2)

theorem scatteringDiagApply_def {d : ℕ} (mT : ℝ) (u : M1State d) :
    scatteringDiagApply mT u = (0, mT • u.2) := by rfl

/-- Interior low-order semi-discrete GLF right-hand side at node `i`:
`\sum_{j \in \mathcal{N}_i^*} [d_{ij}(u_j - u_i) - (\mathbf{f}_j - \mathbf{f}_i) \cdot
\mathbf{c}_{ij}] - \sigma_i u_i`. -/
def lowOrderSemiDiscreteRHS {d N_h : ℕ} (dMat : Fin N_h → Fin N_h → ℝ)
    (cMat : Fin N_h → Fin N_h → EuclideanSpace ℝ (Fin d)) (mT : Fin N_h → ℝ)
    (stencilPunc : Fin N_h → Finset (Fin N_h)) (u : Fin N_h → M1State d)
    (i : Fin N_h) : M1State d :=
  (∑ j ∈ stencilPunc i,
      (dMat i j • (u j - u i) - (m1FluxVec (u j) (cMat i j) - m1FluxVec (u i) (cMat i j)))) -
    scatteringDiagApply (mT i) (u i)

theorem lowOrderSemiDiscreteRHS_def {d N_h : ℕ} (dMat : Fin N_h → Fin N_h → ℝ)
    (cMat : Fin N_h → Fin N_h → EuclideanSpace ℝ (Fin d)) (mT : Fin N_h → ℝ)
    (stencilPunc : Fin N_h → Finset (Fin N_h)) (u : Fin N_h → M1State d)
    (i : Fin N_h) :
    lowOrderSemiDiscreteRHS dMat cMat mT stencilPunc u i =
      (∑ j ∈ stencilPunc i,
          (dMat i j • (u j - u i) - (m1FluxVec (u j) (cMat i j) - m1FluxVec (u i) (cMat i j)))) -
        scatteringDiagApply (mT i) (u i) := by rfl

/-- Pure transport operator in bar-state form:
`\sum_{j \in \mathcal{N}_i^*} 2 d_{ij} (\bar{u}_{ij} - u_i)`. -/
def barStateTransportRHS {d N_h : ℕ} (dMat : Fin N_h → Fin N_h → ℝ)
    (uBar : Fin N_h → Fin N_h → M1State d) (stencilPunc : Fin N_h → Finset (Fin N_h))
    (u : Fin N_h → M1State d) (i : Fin N_h) : M1State d :=
  ∑ j ∈ stencilPunc i, (2 * dMat i j) • (uBar i j - u i)

theorem barStateTransportRHS_def {d N_h : ℕ} (dMat : Fin N_h → Fin N_h → ℝ)
    (uBar : Fin N_h → Fin N_h → M1State d) (stencilPunc : Fin N_h → Finset (Fin N_h))
    (u : Fin N_h → M1State d) (i : Fin N_h) :
    barStateTransportRHS dMat uBar stencilPunc u i =
      ∑ j ∈ stencilPunc i, (2 * dMat i j) • (uBar i j - u i) := by rfl

/-- Bar-state reformulation identity: whenever `d_{ij} ≠ 0` for `j ∈ \mathcal{N}_i^*`, the
interior low-order GLF right-hand side equals
`\sum_{j \in \mathcal{N}_i^*} 2 d_{ij} (\bar{u}_{ij} - u_i) - \sigma_i u_i`. -/
theorem lowOrderSemiDiscreteRHS_eq_barStateForm {d N_h : ℕ} (dMat : Fin N_h → Fin N_h → ℝ)
    (cMat : Fin N_h → Fin N_h → EuclideanSpace ℝ (Fin d)) (mT : Fin N_h → ℝ)
    (stencilPunc : Fin N_h → Finset (Fin N_h)) (u : Fin N_h → M1State d) (i : Fin N_h)
    (hd : ∀ j ∈ stencilPunc i, dMat i j ≠ 0) :
    lowOrderSemiDiscreteRHS dMat cMat mT stencilPunc u i =
      barStateTransportRHS dMat
        (fun i j ↦ lowOrderBarState (dMat i j) (cMat i j) (u i) (u j)) stencilPunc u i -
      scatteringDiagApply (mT i) (u i) := by
  rw [lowOrderSemiDiscreteRHS_def, barStateTransportRHS_def]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hdj := hd j hj
  rw [lowOrderBarState_def, ite_eq_right hdj]
  ext
  · dsimp
    field_simp [hdj]; ring
  · dsimp
    field_simp [hdj]; ring

/-! ### 3. Scattering Subproblem Exact Integration and IDP -/

/-- Exact backward-in-energy update for the scattering subproblem `-m_i d(Su)_i/dE = -\sigma_i u_i`,
leaving the zeroth moment invariant and damping the first moment by `exp(-intRate / m_i)`. -/
def scatteringStepUpdate {d : ℕ} (m_i intRate : ℝ) (Su : M1State d) : M1State d :=
  (Su.1, Real.exp (-intRate / m_i) • Su.2)

theorem scatteringStepUpdate_def {d : ℕ} (m_i intRate : ℝ) (Su : M1State d) :
    scatteringStepUpdate m_i intRate Su = (Su.1, Real.exp (-intRate / m_i) • Su.2) := by rfl

/-- Midpoint-rule approximation `\Delta E_{1/2} (m_i^T(E_{\mathrm{mid}}) / S_i(E_{\mathrm{mid}}))`
to the scattering integral over a half-step in energy. -/
def scatteringMidpointRate (mT_mid S_mid ΔE_half : ℝ) : ℝ :=
  ΔE_half * (mT_mid / S_mid)

theorem scatteringMidpointRate_def (mT_mid S_mid ΔE_half : ℝ) :
    scatteringMidpointRate mT_mid S_mid ΔE_half = ΔE_half * (mT_mid / S_mid) := by rfl

/-- Exact ODE verification for the scattering subproblem: for continuous `r(E) = m_i^T(E) / S_i(E)`
and `m_i ≠ 0`, `y(E) = exp(-(1 / m_i) ∫_E^{E_top} r(E') dE') • y_top` satisfies the backward ODE
`-m_i (dy/dE)(E) = -r(E) • y(E)`. -/
theorem hasDerivAt_scatteringExact {d : ℕ} {m_i E_top : ℝ} (hm : m_i ≠ 0)
    {r : ℝ → ℝ} (hr : Continuous r) (y_top : EuclideanSpace ℝ (Fin d)) (E : ℝ) :
    HasDerivAt (fun e : ℝ ↦ Real.exp (-(1 / m_i) * ∫ s in e..E_top, r s) • y_top)
      ((r E / m_i) • (Real.exp (-(1 / m_i) * ∫ s in E..E_top, r s) • y_top)) E := by
  have hint : HasDerivAt (fun e : ℝ ↦ ∫ s in e..E_top, r s) (-r E) E := by
    have h1 := intervalIntegral.integral_hasDerivAt_right (hr.intervalIntegrable E_top E)
      (hr.stronglyMeasurableAtFilter volume (nhds E)) hr.continuousAt
    have h2 : (fun e : ℝ ↦ ∫ s in e..E_top, r s) = fun e ↦ -(∫ s in E_top..e, r s) :=
      funext fun e ↦ intervalIntegral.integral_symm E_top e
    rw [h2]
    exact h1.neg
  have hexp : HasDerivAt (fun e : ℝ ↦ Real.exp (-(1 / m_i) * ∫ s in e..E_top, r s))
      (Real.exp (-(1 / m_i) * ∫ s in E..E_top, r s) * (-(1 / m_i) * (-r E))) E :=
    (Real.hasDerivAt_exp _).comp E (hint.const_mul (-(1 / m_i)))
  refine (hexp.smul_const y_top).congr_deriv ?_
  rw [smul_smul]
  congr 1
  field_simp [hm]

/-- Invariant-domain preservation (IDP) of the scattering update: if `0 < m_i`, `0 ≤ intRate`,
and `(Su)_i ∈ \mathcal{R}_1`, then `scatteringStepUpdate m_i intRate (Su)_i ∈ \mathcal{R}_1`. -/
theorem scatteringStepUpdate_mem_realizable {d : ℕ} {m_i intRate : ℝ} (hm : 0 < m_i)
    (hint : 0 ≤ intRate) {Su : M1State d} (hSu : IsRealizable Su) :
    IsRealizable (scatteringStepUpdate m_i intRate Su) := by
  rcases (isRealizable_iff Su).mp hSu with ⟨hSu1, hSu2⟩
  rw [scatteringStepUpdate_def, isRealizable_iff]
  refine ⟨hSu1, ?_⟩
  have hexp_le : Real.exp (-intRate / m_i) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hint) hm.le
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  calc Real.exp (-intRate / m_i) * ‖Su.2‖ ≤ 1 * ‖Su.2‖ :=
        mul_le_mul_of_nonneg_right hexp_le (norm_nonneg _)
    _ = ‖Su.2‖ := one_mul _
    _ < Su.1 := hSu2

/-! ### 4. Transport Subproblem SSP-RK, CFL Condition, and Strang Splitting IDP -/

/-- Single backward-in-energy forward Euler stage for the homogeneous transport subproblem:
`(Su)_i^{\mathrm{SSP}} = (Su)_i + \frac{\Delta E}{m_i} \sum_{j \in \mathcal{N}_i^*}
2 d_{ij} (\bar{u}_{ij} - u_i)`, where `u_i = (1 / S_i) • (Su)_i`. -/
def forwardEulerTransportStage {d N_h : ℕ} (ΔE m_i S_i : ℝ)
    (dRow : Fin N_h → ℝ) (uBarRow : Fin N_h → M1State d)
    (stencilPunc : Finset (Fin N_h)) (Su_i : M1State d) : M1State d :=
  let u_i : M1State d := (1 / S_i) • Su_i
  Su_i + (ΔE / m_i) • ∑ j ∈ stencilPunc, (2 * dRow j) • (uBarRow j - u_i)

theorem forwardEulerTransportStage_def {d N_h : ℕ} (ΔE m_i S_i : ℝ)
    (dRow : Fin N_h → ℝ) (uBarRow : Fin N_h → M1State d)
    (stencilPunc : Finset (Fin N_h)) (Su_i : M1State d) :
    forwardEulerTransportStage ΔE m_i S_i dRow uBarRow stencilPunc Su_i =
      Su_i + (ΔE / m_i) • ∑ j ∈ stencilPunc, (2 * dRow j) • (uBarRow j - (1 / S_i) • Su_i) := by
  rfl

/-- Explicit CFL energy step size `\Delta E = \mathrm{CFL} / \max_i \lambda_i` where
`\lambda_i = \frac{2}{m_i S_i} \sum_{j \in \mathcal{N}_i^*} d_{ij}`. -/
def cflTimeStep {N : ℕ} (cfl : ℝ) (waveRate : Fin (N + 1) → ℝ) : ℝ :=
  cfl / Finset.univ.sup' Finset.univ_nonempty waveRate

theorem cflTimeStep_def {N : ℕ} (cfl : ℝ) (waveRate : Fin (N + 1) → ℝ) :
    cflTimeStep cfl waveRate = cfl / Finset.univ.sup' Finset.univ_nonempty waveRate := by rfl

/-- Verification that `cflTimeStep cfl waveRate` is strictly positive and satisfies the local
CFL condition `\Delta E \cdot \lambda_i ≤ 1` at every node `i` whenever `0 < cfl ≤ 1` and the
maximum wave rate is positive. -/
theorem cflTimeStep_satisfies_cfl {N : ℕ} {cfl : ℝ} (hcfl0 : 0 < cfl) (hcfl1 : cfl ≤ 1)
    {waveRate : Fin (N + 1) → ℝ}
    (hmax_pos : 0 < Finset.univ.sup' Finset.univ_nonempty waveRate) :
    0 < cflTimeStep cfl waveRate ∧
      ∀ i : Fin (N + 1), cflTimeStep cfl waveRate * waveRate i ≤ 1 := by
  rw [cflTimeStep_def]
  set M := Finset.univ.sup' Finset.univ_nonempty waveRate
  refine ⟨div_pos hcfl0 hmax_pos, fun i ↦ ?_⟩
  have hle_M : waveRate i ≤ M := Finset.le_sup' waveRate (Finset.mem_univ i)
  rw [div_mul_eq_mul_div, div_le_one hmax_pos]
  by_cases hwi : 0 ≤ waveRate i
  · calc cfl * waveRate i ≤ 1 * waveRate i := mul_le_mul_of_nonneg_right hcfl1 hwi
      _ = waveRate i := one_mul _
      _ ≤ M := hle_M
  · push Not at hwi
    have hneg : cfl * waveRate i < 0 := mul_neg_of_pos_of_neg hcfl0 hwi
    linarith

/-- Invariant-domain preservation (IDP) of a backward-in-energy forward Euler transport stage
under the CFL condition `(2 \Delta E / (m_i S_i)) \sum_{j \in \mathcal{N}_i^*} d_{ij} ≤ 1`:
rewriting `(Su)_i^{\mathrm{SSP}}` as a positively-scaled convex combination of `u_i ∈ \mathcal{R}_1`
and `\bar{u}_{ij} ∈ \mathcal{R}_1` proves `(Su)_i^{\mathrm{SSP}} ∈ \mathcal{R}_1`. -/
theorem forwardEulerTransportStage_mem_realizable {d N_h : ℕ} {ΔE m_i S_i : ℝ}
    (hΔE : 0 ≤ ΔE) (hm : 0 < m_i) (hS : 0 < S_i)
    {stencilPunc : Finset (Fin N_h)}
    {dRow : Fin N_h → ℝ} (hd_nonneg : ∀ j ∈ stencilPunc, 0 ≤ dRow j)
    {uBarRow : Fin N_h → M1State d}
    (hcfl : (2 * ΔE / (m_i * S_i)) * ∑ j ∈ stencilPunc, dRow j ≤ 1)
    {Su_i : M1State d} (hSu : IsRealizable Su_i)
    (huBar : ∀ j ∈ stencilPunc, IsRealizable (uBarRow j)) :
    IsRealizable (forwardEulerTransportStage ΔE m_i S_i dRow uBarRow stencilPunc Su_i) := by
  let u_i : M1State d := (1 / S_i) • Su_i
  have hui : IsRealizable u_i := isRealizable_smul (one_div_pos.mpr hS) hSu
  let α_i : ℝ := 1 - (2 * ΔE / (m_i * S_i)) * ∑ j ∈ stencilPunc, dRow j
  have hα_nonneg : 0 ≤ α_i := sub_nonneg.mpr hcfl
  have hdecomp :
      forwardEulerTransportStage ΔE m_i S_i dRow uBarRow stencilPunc Su_i =
        S_i • (α_i • u_i +
          ∑ j ∈ stencilPunc, ((2 * ΔE * dRow j) / (m_i * S_i)) • uBarRow j) := by
    rw [forwardEulerTransportStage_def]
    refine Prod.ext ?_ (PiLp.ext fun k ↦ ?_)
    · simp only [Prod.fst_add, Prod.fst_sum, Prod.fst_sub, Prod.smul_fst, smul_eq_mul, u_i, α_i]
      rw [Finset.mul_sum]
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib]
      have hs1 : (∑ x ∈ stencilPunc, ΔE / m_i * (2 * dRow x * (uBarRow x).1)) =
          (2 * ΔE / m_i) * ∑ x ∈ stencilPunc, dRow x * (uBarRow x).1 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring
      have hs2 : (∑ x ∈ stencilPunc, ΔE / m_i * (2 * dRow x * (1 / S_i * Su_i.1))) =
          ((2 * ΔE / m_i) * (1 / S_i * Su_i.1)) * ∑ x ∈ stencilPunc, dRow x := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring
      have hs3 : (∑ x ∈ stencilPunc, 2 * ΔE * dRow x / (m_i * S_i) * (uBarRow x).1) =
          (2 * ΔE / (m_i * S_i)) * ∑ x ∈ stencilPunc, dRow x * (uBarRow x).1 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring
      rw [hs1, hs2, hs3]
      field_simp [hm.ne', hS.ne']; ring
    · simp only [Prod.snd_add, Prod.snd_sum, Prod.snd_sub, Prod.smul_snd, WithLp.ofLp_add,
        WithLp.ofLp_sum, WithLp.ofLp_sub, WithLp.ofLp_smul, Finset.sum_apply, Pi.add_apply,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul, u_i, α_i]
      rw [Finset.mul_sum]
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib]
      have hs1 : (∑ x ∈ stencilPunc, ΔE / m_i * (2 * dRow x * (uBarRow x).2.ofLp k)) =
          (2 * ΔE / m_i) * ∑ x ∈ stencilPunc, dRow x * (uBarRow x).2.ofLp k := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring
      have hs2 : (∑ x ∈ stencilPunc, ΔE / m_i * (2 * dRow x * (1 / S_i * Su_i.2.ofLp k))) =
          ((2 * ΔE / m_i) * (1 / S_i * Su_i.2.ofLp k)) * ∑ x ∈ stencilPunc, dRow x := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring
      have hs3 : (∑ x ∈ stencilPunc, 2 * ΔE * dRow x / (m_i * S_i) * (uBarRow x).2.ofLp k) =
          (2 * ΔE / (m_i * S_i)) * ∑ x ∈ stencilPunc, dRow x * (uBarRow x).2.ofLp k := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring
      rw [hs1, hs2, hs3]
      field_simp [hm.ne', hS.ne']; ring
  rw [hdecomp]
  refine isRealizable_smul hS ?_
  rcases eq_or_lt_of_le hα_nonneg with hα0 | hα_pos
  · have hsum_eq : (2 * ΔE / (m_i * S_i)) * ∑ j ∈ stencilPunc, dRow j = 1 := by
      dsimp [α_i] at hα0; linarith
    have hex_pos : ∃ j ∈ stencilPunc, 0 < (2 * ΔE * dRow j) / (m_i * S_i) := by
      by_contra hnot
      push Not at hnot
      have hle0 : (2 * ΔE / (m_i * S_i)) * ∑ j ∈ stencilPunc, dRow j ≤ 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_nonpos fun j hj ↦ ?_
        have h1 := hnot j hj
        have heq : (2 * ΔE / (m_i * S_i)) * dRow j = (2 * ΔE * dRow j) / (m_i * S_i) := by ring
        linarith
      linarith
    rw [← hα0, zero_smul, zero_add]
    exact isRealizable_finsetSum
      (fun j hj ↦ div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hΔE) (hd_nonneg j hj))
        (mul_pos hm hS).le)
      hex_pos huBar
  · by_cases hsum0 : ∑ j ∈ stencilPunc, ((2 * ΔE * dRow j) / (m_i * S_i)) • uBarRow j = 0
    · have hw_zero : ∀ j ∈ stencilPunc, (2 * ΔE * dRow j) / (m_i * S_i) = 0 := fun j hj ↦ by
        have hnn : ∀ k ∈ stencilPunc,
            0 ≤ ((2 * ΔE * dRow k) / (m_i * S_i)) * (uBarRow k).1 := fun k hk ↦
          mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hΔE) (hd_nonneg k hk))
            (mul_pos hm hS).le) ((isRealizable_iff _).mp (huBar k hk)).1.le
        have hfst0 : (∑ k ∈ stencilPunc,
            ((2 * ΔE * dRow k) / (m_i * S_i)) • uBarRow k).1 = 0 := by
          rw [hsum0]; rfl
        rw [Prod.fst_sum] at hfst0
        have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hfst0 j hj
        exact (mul_eq_zero.mp hterm).resolve_right ((isRealizable_iff _).mp (huBar j hj)).1.ne'
      have hzero_vec : ∑ j ∈ stencilPunc, ((2 * ΔE * dRow j) / (m_i * S_i)) • uBarRow j = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by rw [hw_zero j hj, zero_smul]
      rw [hzero_vec, add_zero]
      exact isRealizable_smul hα_pos hui
    · have hex_pos : ∃ j ∈ stencilPunc, 0 < (2 * ΔE * dRow j) / (m_i * S_i) := by
        by_contra hnot
        push Not at hnot
        apply hsum0
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hle := hnot j hj
        have hge : 0 ≤ (2 * ΔE * dRow j) / (m_i * S_i) :=
          div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hΔE) (hd_nonneg j hj)) (mul_pos hm hS).le
        rw [le_antisymm hle hge, zero_smul]
      exact isRealizable_add (isRealizable_smul hα_pos hui)
        (isRealizable_finsetSum
          (fun j hj ↦ div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hΔE) (hd_nonneg j hj))
            (mul_pos hm hS).le)
          hex_pos huBar)

/-- Heun's second-order explicit SSP-RK transport step:
`(Su)_i^{n+1,\mathrm{Heun}} = \frac{1}{2} (Su)_i + \frac{1}{2} \mathcal{E}(\mathcal{E}(Su))_i`,
a convex combination of two forward Euler stages. -/
def heunTransportStep {d N_h : ℕ} (eulerStage : (Fin N_h → M1State d) → (Fin N_h → M1State d))
    (Su : Fin N_h → M1State d) (i : Fin N_h) : M1State d :=
  (1 / 2 : ℝ) • (Su i + eulerStage (eulerStage Su) i)

theorem heunTransportStep_def {d N_h : ℕ}
    (eulerStage : (Fin N_h → M1State d) → (Fin N_h → M1State d))
    (Su : Fin N_h → M1State d) (i : Fin N_h) :
    heunTransportStep eulerStage Su i =
      (1 / 2 : ℝ) • (Su i + eulerStage (eulerStage Su) i) := by rfl

/-- IDP property of Heun's second-order SSP-RK method: whenever each forward Euler stage
preserves nodal realizability, `heunTransportStep` preserves nodal realizability. -/
theorem heunTransportStep_mem_realizable {d N_h : ℕ}
    {eulerStage : (Fin N_h → M1State d) → (Fin N_h → M1State d)}
    (heuler : ∀ U : Fin N_h → M1State d, (∀ i, IsRealizable (U i)) →
      ∀ i, IsRealizable (eulerStage U i))
    {Su : Fin N_h → M1State d} (hSu : ∀ i, IsRealizable (Su i)) (i : Fin N_h) :
    IsRealizable (heunTransportStep eulerStage Su i) := by
  rw [heunTransportStep_def]
  have h1 := heuler Su hSu
  have h2 := heuler (eulerStage Su) h1 i
  exact isRealizable_smul (by norm_num) (isRealizable_add (hSu i) h2)

/-- Three-stage symmetric Strang splitting operator advancing `(Su)^{n+1}` to `(Su)^n`:
1. half-step scattering (`intRateHalf1`),
2. full-step transport (`transport`),
3. half-step scattering (`intRateHalf2`). -/
def strangStep {d N_h : ℕ} (m intRateHalf1 intRateHalf2 : Fin N_h → ℝ)
    (transport : (Fin N_h → M1State d) → (Fin N_h → M1State d))
    (Su : Fin N_h → M1State d) (i : Fin N_h) : M1State d :=
  let SuHalf1 : Fin N_h → M1State d := fun j ↦ scatteringStepUpdate (m j) (intRateHalf1 j) (Su j)
  let SuTrans : Fin N_h → M1State d := transport SuHalf1
  scatteringStepUpdate (m i) (intRateHalf2 i) (SuTrans i)

theorem strangStep_def {d N_h : ℕ} (m intRateHalf1 intRateHalf2 : Fin N_h → ℝ)
    (transport : (Fin N_h → M1State d) → (Fin N_h → M1State d))
    (Su : Fin N_h → M1State d) (i : Fin N_h) :
    strangStep m intRateHalf1 intRateHalf2 transport Su i =
      scatteringStepUpdate (m i) (intRateHalf2 i)
        (transport (fun j ↦ scatteringStepUpdate (m j) (intRateHalf1 j) (Su j)) i) := by rfl

/-- Invariant-domain preservation (IDP) of the full three-stage Strang splitting update:
whenever `0 < m_i`, `0 ≤ intRateHalf1_i`, `0 ≤ intRateHalf2_i`, and `transport` preserves nodal
realizability, every updated nodal state `(Su)_i^n` remains in `\mathcal{R}_1`. -/
theorem strangStep_mem_realizable {d N_h : ℕ} {m intRateHalf1 intRateHalf2 : Fin N_h → ℝ}
    (hm : ∀ i, 0 < m i) (hr1 : ∀ i, 0 ≤ intRateHalf1 i) (hr2 : ∀ i, 0 ≤ intRateHalf2 i)
    {transport : (Fin N_h → M1State d) → (Fin N_h → M1State d)}
    (htrans : ∀ U : Fin N_h → M1State d, (∀ i, IsRealizable (U i)) →
      ∀ i, IsRealizable (transport U i))
    {Su : Fin N_h → M1State d} (hSu : ∀ i, IsRealizable (Su i)) (i : Fin N_h) :
    IsRealizable (strangStep m intRateHalf1 intRateHalf2 transport Su i) := by
  rw [strangStep_def]
  have h1 : ∀ j, IsRealizable (scatteringStepUpdate (m j) (intRateHalf1 j) (Su j)) := fun j ↦
    scatteringStepUpdate_mem_realizable (hm j) (hr1 j) (hSu j)
  have h2 := htrans (fun j ↦ scatteringStepUpdate (m j) (intRateHalf1 j) (Su j)) h1 i
  exact scatteringStepUpdate_mem_realizable (hm i) (hr2 i) h2

end Papers.arxiv_2603_10632
