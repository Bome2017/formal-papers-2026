module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huu-Thinh Do, Trung B. Tran, Jing Sun, Ilya
   Kolmanovsky, "Computationally Efficient Near-Optimal Control for Current Ripple Reduction and
   Optimization of Three-Phase Motors via LMIs", arXiv:2607.01215,
   https://arxiv.org/abs/2607.01215. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.YakubovichSLemma
public import PaperLib.Optimization.Control.InvariantSet

/-!
# Core Definitions for Three-Phase PMSM Finite-Control-Set Model and Quadratic Value Functions

This module defines the physical parameters, rotor-frame continuous-time and sampled-data
dynamics, multi-level voltage-source inverter (VSI) switching set, Clarke and Park transforms,
tracking-error dynamics, finite-horizon FCS-MPC cost, and quadratic value function parameterization
for Huu-Thinh Do, Trung B. Tran, Jing Sun, and Ilya Kolmanovsky, *Computationally Efficient
Near-Optimal Control for Current Ripple Reduction and Optimization of Three-Phase Motors via LMIs*
(`arXiv:2607.01215`, Section II and Subsection III-B):

1. **Continuous-time PMSM model**: `PMSMParams`, `pmsmMatrixA`, `pmsmMatrixB`, `pmsmFluxVec`,
   `pmsmContinuousRHS`, and `IsPMSMContinuousSolution` on `EuclideanSpace ℝ (Fin 2)`.
2. **VSI switching states, Clarke transform, and Park rotation**: `switchStateSet`, `clarkeMatrix`,
   `inverterGainMatrix`, `stationaryVoltage`, `parkRotationMatrix`, and `rotorVoltage`.
3. **Sampled-data discretization and finite control set**: `pmsmDiscreteA`, `pmsmDiscreteB`,
   `pmsmDiscreteE`, `inverterFCS`, `pmsmCurrentStep`, and `pmsmAngleStep`.
4. **Tracking error dynamics, FCS-MPC, and quadratic value functions**: `pmsmErrorOffset`,
   `pmsmErrorStep`, `pmsmAugStep`, `rippleStageCost`, `fcsMpcCost`, `QuadValueParam` (with real
   vector space structure, evaluation `QuadValueParam.eval`, and homogenized block matrix
   `QuadValueParam.homogMatrix`), and quadratic sublevel sets `omegaDelta`.

## Main declarations

- `Papers.arxiv_2607_01215.PMSMParams`, `Papers.arxiv_2607_01215.pmsmMatrixA`,
  `Papers.arxiv_2607_01215.pmsmMatrixB`, `Papers.arxiv_2607_01215.pmsmFluxVec`,
  `Papers.arxiv_2607_01215.pmsmContinuousRHS`,
  `Papers.arxiv_2607_01215.IsPMSMContinuousSolution`.
- `Papers.arxiv_2607_01215.switchStateSet`, `Papers.arxiv_2607_01215.clarkeMatrix`,
  `Papers.arxiv_2607_01215.inverterGainMatrix`, `Papers.arxiv_2607_01215.stationaryVoltage`,
  `Papers.arxiv_2607_01215.parkRotationMatrix`, `Papers.arxiv_2607_01215.rotorVoltage`.
- `Papers.arxiv_2607_01215.pmsmDiscreteA`, `Papers.arxiv_2607_01215.pmsmDiscreteB`,
  `Papers.arxiv_2607_01215.pmsmDiscreteE`, `Papers.arxiv_2607_01215.inverterFCS`,
  `Papers.arxiv_2607_01215.pmsmCurrentStep`, `Papers.arxiv_2607_01215.pmsmAngleStep`.
- `Papers.arxiv_2607_01215.pmsmErrorOffset`, `Papers.arxiv_2607_01215.pmsmErrorStep`,
  `Papers.arxiv_2607_01215.pmsmAugStep`, `Papers.arxiv_2607_01215.rippleStageCost`,
  `Papers.arxiv_2607_01215.fcsMpcCost`, `Papers.arxiv_2607_01215.QuadValueParam`,
  `Papers.arxiv_2607_01215.QuadValueParam.eval`,
  `Papers.arxiv_2607_01215.QuadValueParam.homogMatrix`, `Papers.arxiv_2607_01215.omegaDelta`.

## Source correspondence

Corresponds to `root.tex` (`arXiv:2607.01215`):
- Section II-A (`\label{sec:prelim}`): `\eqref{eq:dqrmodel_CT}`, `\eqref{eq:swtState_abc}`,
  `\eqref{eq:clrkS}`, `\eqref{eq:clrk}`, `\eqref{eq:motor_discrete}`, `\eqref{eq:fcs_alpha_beta}`.
- Section II-B: `\eqref{eq:org_infty_cost}`, `\eqref{eq:error_dyna}`.
- Section III-B & III-C: `\eqref{eq:basisQuad}`, `\eqref{eq:reducedHatV}`,
  `\eqref{eq:invariant_cond}`.
- Section IV-A (`\label{subsec:numSet}`): `\eqref{eq:FCSMPC}`.
-/

@[expose] public section

noncomputable section

open Set
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator InnerProductSpace

namespace Dynamics

/-- Discrete-time state rollout along a time-varying transition `f` and input sequence `u`. -/
def stateRollout {X U : Type*} (f : ℕ → X → U → X) (x₀ : X) (u : ℕ → U) : ℕ → X
  | 0 => x₀
  | k + 1 => f k (stateRollout f x₀ u k) (u k)

@[simp]
theorem stateRollout_zero {X U : Type*} (f : ℕ → X → U → X) (x₀ : X) (u : ℕ → U) :
    stateRollout f x₀ u 0 = x₀ := rfl

theorem stateRollout_succ {X U : Type*} (f : ℕ → X → U → X) (x₀ : X) (u : ℕ → U) (k : ℕ) :
    stateRollout f x₀ u (k + 1) = f k (stateRollout f x₀ u k) (u k) := rfl

end Dynamics

namespace Papers.arxiv_2607_01215

/-! ### 1. Continuous-Time Three-Phase PMSM Model -/

/-- Physical electrical and mechanical parameters of a three-phase permanent-magnet synchronous
motor (PMSM) at constant electrical rotor speed. -/
@[ext]
structure PMSMParams where
  /-- Stator resistance $R$ ($\Omega$). -/
  R : ℝ
  /-- Direct-axis stator self-inductance $L_d$ ($\mathrm{H}$). -/
  L_d : ℝ
  /-- Quadrature-axis stator self-inductance $L_q$ ($\mathrm{H}$). -/
  L_q : ℝ
  /-- Permanent-magnet flux term $\Lambda_{\mathrm{PM}}$. -/
  Λ_PM : ℝ
  /-- Electrical rotor angular speed $\omega_{\mathrm{re}}$ ($\mathrm{rad/s}$). -/
  ω_re : ℝ

/-- Continuous-time rotor-frame state matrix $A$ of a three-phase PMSM. -/
def pmsmMatrixA (p : PMSMParams) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![-p.R / p.L_d, p.ω_re * p.L_q / p.L_d], ![-p.ω_re * p.L_d / p.L_q, -p.R / p.L_q]]

/-- Definitional expansion of `pmsmMatrixA`. -/
lemma pmsmMatrixA_def (p : PMSMParams) :
    pmsmMatrixA p =
      Matrix.of ![![-p.R / p.L_d, p.ω_re * p.L_q / p.L_d],
        ![-p.ω_re * p.L_d / p.L_q, -p.R / p.L_q]] := rfl

@[simp, grind =] lemma pmsmMatrixA_zero_zero (p : PMSMParams) : pmsmMatrixA p 0 0 = -p.R / p.L_d :=
  rfl
@[simp, grind =] lemma pmsmMatrixA_zero_one (p : PMSMParams) :
    pmsmMatrixA p 0 1 = p.ω_re * p.L_q / p.L_d := rfl
@[simp, grind =] lemma pmsmMatrixA_one_zero (p : PMSMParams) :
    pmsmMatrixA p 1 0 = -p.ω_re * p.L_d / p.L_q := rfl
@[simp, grind =] lemma pmsmMatrixA_one_one (p : PMSMParams) : pmsmMatrixA p 1 1 = -p.R / p.L_q :=
  rfl

/-- Continuous-time rotor-frame input matrix $B = \mathrm{diag}(L_d^{-1}, L_q^{-1})$. -/
def pmsmMatrixB (p : PMSMParams) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![p.L_d⁻¹, p.L_q⁻¹]

/-- Definitional expansion of `pmsmMatrixB`. -/
lemma pmsmMatrixB_def (p : PMSMParams) : pmsmMatrixB p = Matrix.diagonal ![p.L_d⁻¹, p.L_q⁻¹] := rfl

@[simp, grind =] lemma pmsmMatrixB_zero_zero (p : PMSMParams) : pmsmMatrixB p 0 0 = p.L_d⁻¹ := rfl
@[simp, grind =] lemma pmsmMatrixB_zero_one (p : PMSMParams) : pmsmMatrixB p 0 1 = 0 := rfl
@[simp, grind =] lemma pmsmMatrixB_one_zero (p : PMSMParams) : pmsmMatrixB p 1 0 = 0 := rfl
@[simp, grind =] lemma pmsmMatrixB_one_one (p : PMSMParams) : pmsmMatrixB p 1 1 = p.L_q⁻¹ := rfl

/-- Permanent-magnet flux vector $E = [0, \Lambda_{\mathrm{PM}}]^\top$ in
`EuclideanSpace ℝ (Fin 2)`. -/
def pmsmFluxVec (p : PMSMParams) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![0, p.Λ_PM]

/-- Definitional expansion of `pmsmFluxVec`. -/
lemma pmsmFluxVec_def (p : PMSMParams) : pmsmFluxVec p = WithLp.toLp 2 ![0, p.Λ_PM] := rfl

@[simp, grind =] lemma pmsmFluxVec_zero (p : PMSMParams) : (pmsmFluxVec p).ofLp 0 = 0 := rfl
@[simp, grind =] lemma pmsmFluxVec_one (p : PMSMParams) : (pmsmFluxVec p).ofLp 1 = p.Λ_PM := rfl

/-- Right-hand side $A i_{dq}^r + B u_{dq}^r + E$ of the continuous-time rotor-frame PMSM current
differential equation on `EuclideanSpace ℝ (Fin 2)`. -/
def pmsmContinuousRHS (p : PMSMParams) (i_r u_r : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (pmsmMatrixA p).toEuclideanLin i_r + (pmsmMatrixB p).toEuclideanLin u_r + pmsmFluxVec p

/-- Curried definitional expansion of `pmsmContinuousRHS`. -/
lemma pmsmContinuousRHS_def (p : PMSMParams) :
    pmsmContinuousRHS p = fun i_r u_r ↦
      (pmsmMatrixA p).toEuclideanLin i_r + (pmsmMatrixB p).toEuclideanLin u_r + pmsmFluxVec p := rfl

@[simp, grind =]
lemma pmsmContinuousRHS_apply (p : PMSMParams) (i_r u_r : EuclideanSpace ℝ (Fin 2)) :
    pmsmContinuousRHS p i_r u_r =
      (pmsmMatrixA p).toEuclideanLin i_r + (pmsmMatrixB p).toEuclideanLin u_r + pmsmFluxVec p := rfl

/-- Solution predicate for the coupled continuous-time rotor-frame PMSM differential equations
$\dot{i}_{dq}^r(t) = A i_{dq}^r(t) + B u_{dq}^r(t) + E$ and
$\dot{\theta}_{\mathrm{re}}(t) = \omega_{\mathrm{re}}$ on $\mathbb{R}$. -/
def IsPMSMContinuousSolution (p : PMSMParams) (i_r u_r : ℝ → EuclideanSpace ℝ (Fin 2))
    (θ : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, HasDerivAt i_r (pmsmContinuousRHS p (i_r t) (u_r t)) t ∧ HasDerivAt θ p.ω_re t

/-- Definitional expansion of `IsPMSMContinuousSolution`. -/
lemma isPMSMContinuousSolution_def (p : PMSMParams) (i_r u_r : ℝ → EuclideanSpace ℝ (Fin 2))
    (θ : ℝ → ℝ) :
    IsPMSMContinuousSolution p i_r u_r θ =
      (∀ t : ℝ, HasDerivAt i_r (pmsmContinuousRHS p (i_r t) (u_r t)) t ∧ HasDerivAt θ p.ω_re t) :=
  rfl

@[simp, grind =]
lemma isPMSMContinuousSolution_iff {p : PMSMParams} {i_r u_r : ℝ → EuclideanSpace ℝ (Fin 2)}
    {θ : ℝ → ℝ} :
    IsPMSMContinuousSolution p i_r u_r θ ↔
      ∀ t : ℝ, HasDerivAt i_r (pmsmContinuousRHS p (i_r t) (u_r t)) t ∧ HasDerivAt θ p.ω_re t :=
  Iff.rfl

/-! ### 2. Multi-Level VSI Switch States, Clarke Transform & Park Rotation -/

/-- Finite set $\mathbb{N}_{[0, N_{\mathrm{level}} - 1]}^3$ of three-phase discrete switch states
of an $N_{\mathrm{level}}$-level voltage-source inverter. -/
def switchStateSet (N_level : ℕ) : Finset (Fin 3 → ℕ) :=
  Fintype.piFinset fun _ : Fin 3 ↦ Finset.Icc 0 (N_level - 1)

/-- Definitional expansion of `switchStateSet`. -/
lemma switchStateSet_def (N_level : ℕ) :
    switchStateSet N_level = Fintype.piFinset fun _ : Fin 3 ↦ Finset.Icc 0 (N_level - 1) := rfl

@[simp, grind =]
lemma mem_switchStateSet {N_level : ℕ} {S_abc : Fin 3 → ℕ} :
    S_abc ∈ switchStateSet N_level ↔ ∀ j : Fin 3, S_abc j ≤ N_level - 1 := by
  simp [switchStateSet_def]

/-- Amplitude-invariant three-phase to stationary two-axis Clarke transformation matrix $T_C$. -/
def clarkeMatrix : Matrix (Fin 2) (Fin 3) ℝ :=
  (3 : ℝ)⁻¹ • Matrix.of ![![2, -1, -1], ![0, Real.sqrt 3, -Real.sqrt 3]]

/-- Definitional expansion of `clarkeMatrix`. -/
lemma clarkeMatrix_def :
    clarkeMatrix = (3 : ℝ)⁻¹ • Matrix.of ![![2, -1, -1], ![0, Real.sqrt 3, -Real.sqrt 3]] := rfl

@[simp, grind =] lemma clarkeMatrix_zero_zero : clarkeMatrix 0 0 = 2 / 3 := by
  simp only [clarkeMatrix_def, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
    smul_eq_mul]; ring
@[simp, grind =] lemma clarkeMatrix_zero_one : clarkeMatrix 0 1 = -(1 / 3) := by
  simp only [clarkeMatrix_def, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, smul_eq_mul]; ring
@[simp, grind =] lemma clarkeMatrix_zero_two : clarkeMatrix 0 2 = -(1 / 3) := by
  simp only [clarkeMatrix_def, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val, smul_eq_mul]; ring
@[simp, grind =] lemma clarkeMatrix_one_zero : clarkeMatrix 1 0 = 0 := by simp [clarkeMatrix_def]
@[simp, grind =] lemma clarkeMatrix_one_one : clarkeMatrix 1 1 = Real.sqrt 3 / 3 := by
  simp only [clarkeMatrix_def, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_one,
    Matrix.cons_val_zero, smul_eq_mul]; ring
@[simp, grind =] lemma clarkeMatrix_one_two : clarkeMatrix 1 2 = -(Real.sqrt 3 / 3) := by
  simp only [clarkeMatrix_def, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_one,
    Matrix.cons_val, smul_eq_mul]; ring

/-- Multi-level inverter gain matrix $K(N_{\mathrm{level}}) = V_{\mathrm{bus}}
(N_{\mathrm{level}} - 1)^{-1} T_C$. -/
def inverterGainMatrix (V_bus : ℝ) (N_level : ℕ) : Matrix (Fin 2) (Fin 3) ℝ :=
  (V_bus * ((N_level : ℝ) - 1)⁻¹) • clarkeMatrix

/-- Definitional expansion of `inverterGainMatrix`. -/
lemma inverterGainMatrix_def (V_bus : ℝ) (N_level : ℕ) :
    inverterGainMatrix V_bus N_level = (V_bus * ((N_level : ℝ) - 1)⁻¹) • clarkeMatrix := rfl

/-- Stationary-frame voltage vector $u_{dq} = K(N_{\mathrm{level}}) S_{abc}$ in
`EuclideanSpace ℝ (Fin 2)`. -/
def stationaryVoltage (V_bus : ℝ) (N_level : ℕ) (S_abc : Fin 3 → ℕ) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (inverterGainMatrix V_bus N_level *ᵥ fun j ↦ (S_abc j : ℝ))

/-- Curried definitional expansion of `stationaryVoltage`. -/
lemma stationaryVoltage_def (V_bus : ℝ) (N_level : ℕ) :
    stationaryVoltage V_bus N_level =
      fun S_abc ↦ WithLp.toLp 2 (inverterGainMatrix V_bus N_level *ᵥ fun j ↦ (S_abc j : ℝ)) := rfl

/-- Evaluation formula for `stationaryVoltage`. -/
lemma stationaryVoltage_apply (V_bus : ℝ) (N_level : ℕ) (S_abc : Fin 3 → ℕ) :
    stationaryVoltage V_bus N_level S_abc =
      WithLp.toLp 2 (inverterGainMatrix V_bus N_level *ᵥ fun j ↦ (S_abc j : ℝ)) := rfl

/-- Orthogonal $2 \times 2$ Park rotation matrix $\mathsf{R}(\theta)$ transforming stationary-frame
vectors into the rotor reference frame. -/
def parkRotationMatrix (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![Real.cos θ, Real.sin θ], ![-Real.sin θ, Real.cos θ]]

/-- Definitional expansion of `parkRotationMatrix`. -/
lemma parkRotationMatrix_def (θ : ℝ) :
    parkRotationMatrix θ = Matrix.of ![![Real.cos θ, Real.sin θ], ![-Real.sin θ, Real.cos θ]] := rfl

@[simp, grind =] lemma parkRotationMatrix_zero_zero (θ : ℝ) :
    parkRotationMatrix θ 0 0 = Real.cos θ := rfl
@[simp, grind =] lemma parkRotationMatrix_zero_one (θ : ℝ) :
    parkRotationMatrix θ 0 1 = Real.sin θ := rfl
@[simp, grind =] lemma parkRotationMatrix_one_zero (θ : ℝ) :
    parkRotationMatrix θ 1 0 = -Real.sin θ := rfl
@[simp, grind =] lemma parkRotationMatrix_one_one (θ : ℝ) :
    parkRotationMatrix θ 1 1 = Real.cos θ := rfl

/-- Rotor-frame voltage vector $u_{dq}^r = \mathsf{R}(\theta) u_{dq}$ obtained by applying the Park
rotation at electrical angle `θ` to stationary-frame voltage `u`. -/
def rotorVoltage (θ : ℝ) (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (parkRotationMatrix θ).toEuclideanLin u

/-- Curried definitional expansion of `rotorVoltage`. -/
lemma rotorVoltage_def (θ : ℝ) : rotorVoltage θ = (parkRotationMatrix θ).toEuclideanLin := rfl

/-- Pointwise evaluation of `rotorVoltage`. -/
lemma rotorVoltage_apply (θ : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    rotorVoltage θ u = (parkRotationMatrix θ).toEuclideanLin u := rfl

/-! ### 3. Sampled-Data Euler Discretization & Finite Control Set -/

/-- Forward-Euler discrete-time state matrix $A_d = T_s A + I$ for sampling period `T_s`. -/
def pmsmDiscreteA (p : PMSMParams) (T_s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  T_s • pmsmMatrixA p + 1

/-- Definitional expansion of `pmsmDiscreteA`. -/
lemma pmsmDiscreteA_def (p : PMSMParams) (T_s : ℝ) :
    pmsmDiscreteA p T_s = T_s • pmsmMatrixA p + 1 := rfl

@[simp, grind =] lemma pmsmDiscreteA_zero_zero (p : PMSMParams) (T_s : ℝ) :
    pmsmDiscreteA p T_s 0 0 = T_s * (-p.R / p.L_d) + 1 := by simp [pmsmDiscreteA_def]
@[simp, grind =] lemma pmsmDiscreteA_zero_one (p : PMSMParams) (T_s : ℝ) :
    pmsmDiscreteA p T_s 0 1 = T_s * (p.ω_re * p.L_q / p.L_d) := by simp [pmsmDiscreteA_def]
@[simp, grind =] lemma pmsmDiscreteA_one_zero (p : PMSMParams) (T_s : ℝ) :
    pmsmDiscreteA p T_s 1 0 = T_s * (-p.ω_re * p.L_d / p.L_q) := by simp [pmsmDiscreteA_def]
@[simp, grind =] lemma pmsmDiscreteA_one_one (p : PMSMParams) (T_s : ℝ) :
    pmsmDiscreteA p T_s 1 1 = T_s * (-p.R / p.L_q) + 1 := by simp [pmsmDiscreteA_def]

/-- Forward-Euler discrete-time input matrix $B_d = T_s B$ for sampling period `T_s`. -/
def pmsmDiscreteB (p : PMSMParams) (T_s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  T_s • pmsmMatrixB p

/-- Definitional expansion of `pmsmDiscreteB`. -/
lemma pmsmDiscreteB_def (p : PMSMParams) (T_s : ℝ) : pmsmDiscreteB p T_s = T_s • pmsmMatrixB p :=
  rfl

@[simp, grind =] lemma pmsmDiscreteB_zero_zero (p : PMSMParams) (T_s : ℝ) :
    pmsmDiscreteB p T_s 0 0 = T_s * p.L_d⁻¹ := by simp [pmsmDiscreteB_def]
@[simp, grind =] lemma pmsmDiscreteB_zero_one (p : PMSMParams) (T_s : ℝ) :
    pmsmDiscreteB p T_s 0 1 = 0 := by simp [pmsmDiscreteB_def]
@[simp, grind =] lemma pmsmDiscreteB_one_zero (p : PMSMParams) (T_s : ℝ) :
    pmsmDiscreteB p T_s 1 0 = 0 := by simp [pmsmDiscreteB_def]
@[simp, grind =] lemma pmsmDiscreteB_one_one (p : PMSMParams) (T_s : ℝ) :
    pmsmDiscreteB p T_s 1 1 = T_s * p.L_q⁻¹ := by simp [pmsmDiscreteB_def]

/-- Forward-Euler discrete-time flux vector $E_d = T_s E$ for sampling period `T_s`. -/
def pmsmDiscreteE (p : PMSMParams) (T_s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  T_s • pmsmFluxVec p

/-- Definitional expansion of `pmsmDiscreteE`. -/
lemma pmsmDiscreteE_def (p : PMSMParams) (T_s : ℝ) : pmsmDiscreteE p T_s = T_s • pmsmFluxVec p :=
  rfl

@[simp, grind =] lemma pmsmDiscreteE_zero (p : PMSMParams) (T_s : ℝ) :
    (pmsmDiscreteE p T_s).ofLp 0 = 0 := by simp [pmsmDiscreteE_def]
@[simp, grind =] lemma pmsmDiscreteE_one (p : PMSMParams) (T_s : ℝ) :
    (pmsmDiscreteE p T_s).ofLp 1 = T_s * p.Λ_PM := by simp [pmsmDiscreteE_def]

/-- Stationary-frame finite control set $\mathbb{U}$ of distinct voltage vectors generated by an
$N_{\mathrm{level}}$-level three-phase inverter over `switchStateSet N_level`. -/
def inverterFCS (V_bus : ℝ) (N_level : ℕ) : Finset (EuclideanSpace ℝ (Fin 2)) :=
  (switchStateSet N_level).image (stationaryVoltage V_bus N_level)

/-- Definitional expansion of `inverterFCS`. -/
lemma inverterFCS_def (V_bus : ℝ) (N_level : ℕ) :
    inverterFCS V_bus N_level = (switchStateSet N_level).image (stationaryVoltage V_bus N_level) :=
  rfl

@[simp, grind =]
lemma mem_inverterFCS {V_bus : ℝ} {N_level : ℕ} {u : EuclideanSpace ℝ (Fin 2)} :
    u ∈ inverterFCS V_bus N_level ↔
      ∃ S_abc ∈ switchStateSet N_level, stationaryVoltage V_bus N_level S_abc = u := by
  simp [inverterFCS_def]

/-- Sampled-data one-step rotor-frame current transition
$i_{dq}^r(k + 1) = A_d i_{dq}^r(k) + B_d \mathsf{R}(\theta_{\mathrm{re}}(k)) u_{dq}(k) + E_d$. -/
def pmsmCurrentStep (p : PMSMParams) (T_s : ℝ) (i_r : EuclideanSpace ℝ (Fin 2)) (θ : ℝ)
    (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (pmsmDiscreteA p T_s).toEuclideanLin i_r +
    (pmsmDiscreteB p T_s).toEuclideanLin (rotorVoltage θ u) + pmsmDiscreteE p T_s

/-- Curried definitional expansion of `pmsmCurrentStep`. -/
lemma pmsmCurrentStep_def (p : PMSMParams) (T_s : ℝ) :
    pmsmCurrentStep p T_s = fun i_r θ u ↦
      (pmsmDiscreteA p T_s).toEuclideanLin i_r +
        (pmsmDiscreteB p T_s).toEuclideanLin (rotorVoltage θ u) + pmsmDiscreteE p T_s := rfl

@[simp, grind =]
lemma pmsmCurrentStep_apply (p : PMSMParams) (T_s : ℝ) (i_r : EuclideanSpace ℝ (Fin 2)) (θ : ℝ)
    (u : EuclideanSpace ℝ (Fin 2)) :
    pmsmCurrentStep p T_s i_r θ u =
      (pmsmDiscreteA p T_s).toEuclideanLin i_r +
        (pmsmDiscreteB p T_s).toEuclideanLin (rotorVoltage θ u) + pmsmDiscreteE p T_s := rfl

/-- Sampled-data one-step electrical angle update
$\theta_{\mathrm{re}}(k + 1) = \theta_{\mathrm{re}}(k) + \omega_{\mathrm{re}} T_s$. -/
def pmsmAngleStep (p : PMSMParams) (T_s θ : ℝ) : ℝ := θ + p.ω_re * T_s

/-- Curried definitional expansion of `pmsmAngleStep`. -/
lemma pmsmAngleStep_def (p : PMSMParams) (T_s : ℝ) :
    pmsmAngleStep p T_s = fun θ ↦ θ + p.ω_re * T_s := rfl

@[simp, grind =]
lemma pmsmAngleStep_apply (p : PMSMParams) (T_s θ : ℝ) :
    pmsmAngleStep p T_s θ = θ + p.ω_re * T_s := rfl

/-! ### 4. Tracking Error Dynamics, FCS-MPC & Quadratic Value Parameterization -/

/-- Steady-state affine drift offset $\bar{x}_e = (A_d - I) i_{dq}^{r\star} + E_d$ in the
discrete-time current tracking error dynamics. -/
def pmsmErrorOffset (A_d : Matrix (Fin 2) (Fin 2) ℝ)
    (E_d i_star : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (A_d - 1).toEuclideanLin i_star + E_d

/-- Curried definitional expansion of `pmsmErrorOffset`. -/
lemma pmsmErrorOffset_def (A_d : Matrix (Fin 2) (Fin 2) ℝ) :
    pmsmErrorOffset A_d = fun E_d i_star ↦ (A_d - 1).toEuclideanLin i_star + E_d := rfl

@[simp, grind =]
lemma pmsmErrorOffset_apply (A_d : Matrix (Fin 2) (Fin 2) ℝ)
    (E_d i_star : EuclideanSpace ℝ (Fin 2)) :
    pmsmErrorOffset A_d E_d i_star = (A_d - 1).toEuclideanLin i_star + E_d := rfl

/-- One-step current tracking error transition
$f(\xi, \theta_{\mathrm{re}}, u) = A_d \xi + B_d \mathsf{R}(\theta_{\mathrm{re}}) u + \bar{x}_e$. -/
def pmsmErrorStep (A_d B_d : Matrix (Fin 2) (Fin 2) ℝ)
    (x_bar ξ : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  A_d.toEuclideanLin ξ + B_d.toEuclideanLin (rotorVoltage θ u) + x_bar

/-- Curried definitional expansion of `pmsmErrorStep`. -/
lemma pmsmErrorStep_def (A_d B_d : Matrix (Fin 2) (Fin 2) ℝ)
    (x_bar : EuclideanSpace ℝ (Fin 2)) :
    pmsmErrorStep A_d B_d x_bar = fun ξ θ u ↦
      A_d.toEuclideanLin ξ + B_d.toEuclideanLin (rotorVoltage θ u) + x_bar := rfl

@[simp, grind =]
lemma pmsmErrorStep_apply (A_d B_d : Matrix (Fin 2) (Fin 2) ℝ)
    (x_bar ξ : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    pmsmErrorStep A_d B_d x_bar ξ θ u =
      A_d.toEuclideanLin ξ + B_d.toEuclideanLin (rotorVoltage θ u) + x_bar := rfl

/-- Augmented state-angle transition $(\xi, \theta_{\mathrm{re}}) \mapsto
(f(\xi, \theta_{\mathrm{re}}, u), \theta_{\mathrm{re}} + \omega_{\mathrm{re}} T_s)$ on
`EuclideanSpace ℝ (Fin 2) × ℝ`. -/
def pmsmAugStep (A_d B_d : Matrix (Fin 2) (Fin 2) ℝ) (x_bar : EuclideanSpace ℝ (Fin 2))
    (ω_re T_s : ℝ) (s : EuclideanSpace ℝ (Fin 2) × ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) × ℝ :=
  (pmsmErrorStep A_d B_d x_bar s.1 s.2 u, s.2 + ω_re * T_s)

/-- Curried definitional expansion of `pmsmAugStep`. -/
lemma pmsmAugStep_def (A_d B_d : Matrix (Fin 2) (Fin 2) ℝ) (x_bar : EuclideanSpace ℝ (Fin 2))
    (ω_re T_s : ℝ) :
    pmsmAugStep A_d B_d x_bar ω_re T_s =
      fun s u ↦ (pmsmErrorStep A_d B_d x_bar s.1 s.2 u, s.2 + ω_re * T_s) := rfl

@[simp, grind =]
lemma pmsmAugStep_apply (A_d B_d : Matrix (Fin 2) (Fin 2) ℝ) (x_bar : EuclideanSpace ℝ (Fin 2))
    (ω_re T_s : ℝ) (s : EuclideanSpace ℝ (Fin 2) × ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    pmsmAugStep A_d B_d x_bar ω_re T_s s u =
      (pmsmErrorStep A_d B_d x_bar s.1 s.2 u, s.2 + ω_re * T_s) := rfl

/-- Current-ripple quadratic stage cost $\ell(\xi) = \|\xi\|_2^2$ on `EuclideanSpace ℝ (Fin 2)`. -/
def rippleStageCost (ξ : EuclideanSpace ℝ (Fin 2)) : ℝ := ‖ξ‖ ^ 2

/-- Definitional expansion of `rippleStageCost`. -/
lemma rippleStageCost_def : rippleStageCost = fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ‖ξ‖ ^ 2 := rfl

@[simp, grind =]
lemma rippleStageCost_apply (ξ : EuclideanSpace ℝ (Fin 2)) : rippleStageCost ξ = ‖ξ‖ ^ 2 := rfl

/-- Finite-horizon prediction cost $\sum_{s = 0}^{N_p} \ell(\bar{\xi}(s \mid k))$ of
finite-control-set model predictive control (FCS-MPC) over horizon `N_p`. -/
def fcsMpcCost (A_d B_d : Matrix (Fin 2) (Fin 2) ℝ) (x_bar : EuclideanSpace ℝ (Fin 2))
    (ω_re T_s : ℝ) (N_p : ℕ) (ξ₀ : EuclideanSpace ℝ (Fin 2)) (θ₀ : ℝ)
    (uBar : Fin N_p → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ s ∈ Finset.range (N_p + 1),
    rippleStageCost
      (Dynamics.stateRollout (fun _ ↦ pmsmAugStep A_d B_d x_bar ω_re T_s) (ξ₀, θ₀)
        (fun k ↦ if h : k < N_p then uBar ⟨k, h⟩ else 0) s).1

/-- Curried definitional expansion of `fcsMpcCost`. -/
lemma fcsMpcCost_def (A_d B_d : Matrix (Fin 2) (Fin 2) ℝ) (x_bar : EuclideanSpace ℝ (Fin 2))
    (ω_re T_s : ℝ) (N_p : ℕ) (ξ₀ : EuclideanSpace ℝ (Fin 2)) (θ₀ : ℝ) :
    fcsMpcCost A_d B_d x_bar ω_re T_s N_p ξ₀ θ₀ = fun uBar ↦
      ∑ s ∈ Finset.range (N_p + 1),
        rippleStageCost
          (Dynamics.stateRollout (fun _ ↦ pmsmAugStep A_d B_d x_bar ω_re T_s) (ξ₀, θ₀)
            (fun k ↦ if h : k < N_p then uBar ⟨k, h⟩ else 0) s).1 := rfl

/-- Pointwise evaluation of `fcsMpcCost`. -/
lemma fcsMpcCost_apply (A_d B_d : Matrix (Fin 2) (Fin 2) ℝ) (x_bar : EuclideanSpace ℝ (Fin 2))
    (ω_re T_s : ℝ) (N_p : ℕ) (ξ₀ : EuclideanSpace ℝ (Fin 2)) (θ₀ : ℝ)
    (uBar : Fin N_p → EuclideanSpace ℝ (Fin 2)) :
    fcsMpcCost A_d B_d x_bar ω_re T_s N_p ξ₀ θ₀ uBar =
      ∑ s ∈ Finset.range (N_p + 1),
        rippleStageCost
          (Dynamics.stateRollout (fun _ ↦ pmsmAugStep A_d B_d x_bar ω_re T_s) (ξ₀, θ₀)
            (fun k ↦ if h : k < N_p then uBar ⟨k, h⟩ else 0) s).1 := rfl

/-- Parameter tuple $\Theta = (P, q, r)$ of an angle-independent inhomogeneous quadratic value
function $\hat{V}(\xi) = \xi^\top P \xi + 2 q^\top \xi + r$ on `EuclideanSpace ℝ (Fin 2)`. -/
@[ext]
structure QuadValueParam where
  /-- Quadratic $2 \times 2$ matrix coefficient $P$. -/
  P : Matrix (Fin 2) (Fin 2) ℝ
  /-- Linear vector coefficient $q \in \mathbb{R}^2$. -/
  q : EuclideanSpace ℝ (Fin 2)
  /-- Constant scalar offset $r \in \mathbb{R}$. -/
  r : ℝ

namespace QuadValueParam

/-- Zero parameter tuple `(0, 0, 0)` on `QuadValueParam`. -/
instance instZero : Zero QuadValueParam := ⟨⟨0, 0, 0⟩⟩
/-- Componentwise addition on `QuadValueParam`. -/
instance instAdd : Add QuadValueParam := ⟨fun Θ₁ Θ₂ ↦ ⟨Θ₁.P + Θ₂.P, Θ₁.q + Θ₂.q, Θ₁.r + Θ₂.r⟩⟩
/-- Componentwise subtraction on `QuadValueParam`. -/
instance instSub : Sub QuadValueParam := ⟨fun Θ₁ Θ₂ ↦ ⟨Θ₁.P - Θ₂.P, Θ₁.q - Θ₂.q, Θ₁.r - Θ₂.r⟩⟩
/-- Componentwise negation on `QuadValueParam`. -/
instance instNeg : Neg QuadValueParam := ⟨fun Θ ↦ ⟨-Θ.P, -Θ.q, -Θ.r⟩⟩
/-- Componentwise `ℕ`-scalar multiplication on `QuadValueParam`. -/
instance instSMulNat : SMul ℕ QuadValueParam := ⟨fun n Θ ↦ ⟨n • Θ.P, n • Θ.q, n • Θ.r⟩⟩
/-- Componentwise `ℤ`-scalar multiplication on `QuadValueParam`. -/
instance instSMulInt : SMul ℤ QuadValueParam := ⟨fun z Θ ↦ ⟨z • Θ.P, z • Θ.q, z • Θ.r⟩⟩
/-- Componentwise `ℝ`-scalar multiplication on `QuadValueParam`. -/
instance instSMulReal : SMul ℝ QuadValueParam := ⟨fun c Θ ↦ ⟨c • Θ.P, c • Θ.q, c * Θ.r⟩⟩

@[simp, grind =] lemma zero_P : (0 : QuadValueParam).P = 0 := rfl
@[simp, grind =] lemma zero_q : (0 : QuadValueParam).q = 0 := rfl
@[simp, grind =] lemma zero_r : (0 : QuadValueParam).r = 0 := rfl
@[simp, grind =] lemma add_P (Θ₁ Θ₂ : QuadValueParam) : (Θ₁ + Θ₂).P = Θ₁.P + Θ₂.P := rfl
@[simp, grind =] lemma add_q (Θ₁ Θ₂ : QuadValueParam) : (Θ₁ + Θ₂).q = Θ₁.q + Θ₂.q := rfl
@[simp, grind =] lemma add_r (Θ₁ Θ₂ : QuadValueParam) : (Θ₁ + Θ₂).r = Θ₁.r + Θ₂.r := rfl
@[simp, grind =] lemma sub_P (Θ₁ Θ₂ : QuadValueParam) : (Θ₁ - Θ₂).P = Θ₁.P - Θ₂.P := rfl
@[simp, grind =] lemma sub_q (Θ₁ Θ₂ : QuadValueParam) : (Θ₁ - Θ₂).q = Θ₁.q - Θ₂.q := rfl
@[simp, grind =] lemma sub_r (Θ₁ Θ₂ : QuadValueParam) : (Θ₁ - Θ₂).r = Θ₁.r - Θ₂.r := rfl
@[simp, grind =] lemma neg_P (Θ : QuadValueParam) : (-Θ).P = -Θ.P := rfl
@[simp, grind =] lemma neg_q (Θ : QuadValueParam) : (-Θ).q = -Θ.q := rfl
@[simp, grind =] lemma neg_r (Θ : QuadValueParam) : (-Θ).r = -Θ.r := rfl
@[simp, grind =] lemma nsmul_P (n : ℕ) (Θ : QuadValueParam) : (n • Θ).P = n • Θ.P := rfl
@[simp, grind =] lemma nsmul_q (n : ℕ) (Θ : QuadValueParam) : (n • Θ).q = n • Θ.q := rfl
@[simp, grind =] lemma nsmul_r (n : ℕ) (Θ : QuadValueParam) : (n • Θ).r = n • Θ.r := rfl
@[simp, grind =] lemma zsmul_P (z : ℤ) (Θ : QuadValueParam) : (z • Θ).P = z • Θ.P := rfl
@[simp, grind =] lemma zsmul_q (z : ℤ) (Θ : QuadValueParam) : (z • Θ).q = z • Θ.q := rfl
@[simp, grind =] lemma zsmul_r (z : ℤ) (Θ : QuadValueParam) : (z • Θ).r = z • Θ.r := rfl
@[simp, grind =] lemma smul_P (c : ℝ) (Θ : QuadValueParam) : (c • Θ).P = c • Θ.P := rfl
@[simp, grind =] lemma smul_q (c : ℝ) (Θ : QuadValueParam) : (c • Θ).q = c • Θ.q := rfl
@[simp, grind =] lemma smul_r (c : ℝ) (Θ : QuadValueParam) : (c • Θ).r = c * Θ.r := rfl

/-- Additive commutative group structure on `QuadValueParam`. -/
instance instAddCommGroup : AddCommGroup QuadValueParam where
  add_assoc a b c := QuadValueParam.ext (add_assoc a.P b.P c.P) (add_assoc a.q b.q c.q)
    (add_assoc a.r b.r c.r)
  zero_add a := QuadValueParam.ext (zero_add a.P) (zero_add a.q) (zero_add a.r)
  add_zero a := QuadValueParam.ext (add_zero a.P) (add_zero a.q) (add_zero a.r)
  nsmul := (· • ·)
  nsmul_zero a := QuadValueParam.ext (zero_nsmul a.P) (zero_nsmul a.q) (zero_nsmul a.r)
  nsmul_succ n a := QuadValueParam.ext (succ_nsmul a.P n) (succ_nsmul a.q n) (succ_nsmul a.r n)
  neg_add_cancel a := QuadValueParam.ext (neg_add_cancel a.P) (neg_add_cancel a.q)
    (neg_add_cancel a.r)
  sub_eq_add_neg a b := QuadValueParam.ext (sub_eq_add_neg a.P b.P) (sub_eq_add_neg a.q b.q)
    (sub_eq_add_neg a.r b.r)
  zsmul := (· • ·)
  zsmul_zero' a := QuadValueParam.ext (zero_zsmul a.P) (zero_zsmul a.q) (zero_zsmul a.r)
  zsmul_succ' n a := QuadValueParam.ext (SubNegMonoid.zsmul_succ' n a.P)
    (SubNegMonoid.zsmul_succ' n a.q) (SubNegMonoid.zsmul_succ' n a.r)
  zsmul_neg' n a := QuadValueParam.ext (SubNegMonoid.zsmul_neg' n a.P)
    (SubNegMonoid.zsmul_neg' n a.q) (SubNegMonoid.zsmul_neg' n a.r)
  add_comm a b := QuadValueParam.ext (add_comm a.P b.P) (add_comm a.q b.q) (add_comm a.r b.r)

/-- Real vector space structure on `QuadValueParam`. -/
instance instModuleReal : Module ℝ QuadValueParam where
  one_smul _ := by ext <;> simp
  mul_smul _ _ _ := by ext <;> simp [mul_smul, mul_assoc]
  smul_zero _ := by ext <;> simp
  smul_add _ _ _ := by ext <;> simp [smul_add, mul_add]
  add_smul _ _ _ := by ext <;> simp [add_smul, add_mul]
  zero_smul _ := by ext <;> simp

/-- Evaluation $\hat{V}(\xi) = \langle \xi, P \xi \rangle + 2 \langle q, \xi \rangle + r$ of `Θ` at
`ξ : EuclideanSpace ℝ (Fin 2)`. -/
def eval (Θ : QuadValueParam) (ξ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ⟪ξ, Θ.P.toEuclideanLin ξ⟫_ℝ + 2 * ⟪Θ.q, ξ⟫_ℝ + Θ.r

/-- Curried definitional expansion of `QuadValueParam.eval`. -/
lemma eval_def (Θ : QuadValueParam) :
    Θ.eval = fun ξ ↦ ⟪ξ, Θ.P.toEuclideanLin ξ⟫_ℝ + 2 * ⟪Θ.q, ξ⟫_ℝ + Θ.r := rfl

@[simp, grind =]
lemma eval_apply (Θ : QuadValueParam) (ξ : EuclideanSpace ℝ (Fin 2)) :
    Θ.eval ξ = ⟪ξ, Θ.P.toEuclideanLin ξ⟫_ℝ + 2 * ⟪Θ.q, ξ⟫_ℝ + Θ.r := rfl

/-- Evaluating `Θ.eval` at `0` recovers the scalar constant `Θ.r`. -/
@[grind =]
theorem eval_zero_vec (Θ : QuadValueParam) : Θ.eval 0 = Θ.r := by simp

/-- Homogenized `(Fin 2 ⊕ Unit) × (Fin 2 ⊕ Unit)` block matrix associated with `Θ`. -/
def homogMatrix (Θ : QuadValueParam) : Matrix (Fin 2 ⊕ Unit) (Fin 2 ⊕ Unit) ℝ :=
  Matrix.homogQuadMatrix Θ.P Θ.q.ofLp Θ.r

/-- Definitional expansion of `QuadValueParam.homogMatrix`. -/
lemma homogMatrix_def (Θ : QuadValueParam) :
    Θ.homogMatrix = Matrix.homogQuadMatrix Θ.P Θ.q.ofLp Θ.r := rfl

@[simp, grind =] lemma homogMatrix_inl_inl (Θ : QuadValueParam) (i j : Fin 2) :
    Θ.homogMatrix (Sum.inl i) (Sum.inl j) = Θ.P i j := by simp [homogMatrix_def]
@[simp, grind =] lemma homogMatrix_inl_inr (Θ : QuadValueParam) (i : Fin 2) (u : Unit) :
    Θ.homogMatrix (Sum.inl i) (Sum.inr u) = Θ.q.ofLp i := by simp [homogMatrix_def]
@[simp, grind =] lemma homogMatrix_inr_inl (Θ : QuadValueParam) (u : Unit) (j : Fin 2) :
    Θ.homogMatrix (Sum.inr u) (Sum.inl j) = Θ.q.ofLp j := by simp [homogMatrix_def]
@[simp, grind =] lemma homogMatrix_inr_inr (Θ : QuadValueParam) (u v : Unit) :
    Θ.homogMatrix (Sum.inr u) (Sum.inr v) = Θ.r := by simp [homogMatrix_def]
@[simp, grind =] lemma add_homogMatrix (Θ₁ Θ₂ : QuadValueParam) :
    (Θ₁ + Θ₂).homogMatrix = Θ₁.homogMatrix + Θ₂.homogMatrix :=
  Matrix.homogQuadMatrix_add _ _ _ _ _ _
@[simp, grind =] lemma sub_homogMatrix (Θ₁ Θ₂ : QuadValueParam) :
    (Θ₁ - Θ₂).homogMatrix = Θ₁.homogMatrix - Θ₂.homogMatrix :=
  Matrix.homogQuadMatrix_sub _ _ _ _ _ _
@[simp, grind =] lemma smul_homogMatrix (c : ℝ) (Θ : QuadValueParam) :
    (c • Θ).homogMatrix = c • Θ.homogMatrix :=
  Matrix.homogQuadMatrix_smul _ _ _ _

end QuadValueParam

/-- Quadratic sublevel set $\Omega_\delta = \{\xi \in \mathbb{R}^2 : \hat{V}(\xi) \le \delta\}$
associated with `Θ : QuadValueParam` and level `δ : ℝ`. -/
def omegaDelta (Θ : QuadValueParam) (δ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {ξ | Θ.eval ξ ≤ δ}

/-- Definitional expansion of `omegaDelta`. -/
lemma omegaDelta_def (Θ : QuadValueParam) (δ : ℝ) : omegaDelta Θ δ = {ξ | Θ.eval ξ ≤ δ} := rfl

@[simp, grind =]
lemma mem_omegaDelta_iff {Θ : QuadValueParam} {δ : ℝ} {ξ : EuclideanSpace ℝ (Fin 2)} :
    ξ ∈ omegaDelta Θ δ ↔ Θ.eval ξ ≤ δ := Iff.rfl

end Papers.arxiv_2607_01215

end
