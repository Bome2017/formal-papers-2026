module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Öffner, Michael Redle, Davide
   Torlo, "High-order positivity-preserving well-balanced schemes: combining flux globalization
   with modified Patankar deferred correction methods", arXiv:2610.21857,
   https://arxiv.org/abs/2610.21857. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Matrix.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Flux Globalization and Well-Balanced A-WENO PCCU Discretizations

This module formalizes the general spatial discretization framework of Sections 2.1 and 2.2 of
Öffner, Redle, and Torlo (`arXiv:2610.21857`), including:
- The continuous equilibrium factorization `M(U) E(U)_x = F(U)_x - B(U) U_x` for 1-D
  nonconservative hyperbolic systems of balance laws (`e:noncons`, `e:ss`),
- The second-order path-conservative central-upwind (PCCU) numerical flux (`e:fvcu_flux`) and
  one-sided local propagation speeds (`e:wavespeeds`),
- High-order path-conservative quadratures: trapezoidal interface quadrature (`e:Bpsi_HO`) and
  five-point Newton–Cotes cell quadrature (`e:Bj_HO`),
- Recursive global source integrals `R(U_j^{E,W})` (`e:R_recurs`) and global fluxes
  `K(U_j^{E,W}) = F(U_j^{E,W}) - R(U_j^{E,W})` (`e:approxK`),
- Telescoping global-flux constancy and exact well-balancedness whenever reconstructed
  equilibrium variables are constant (including under conservative positivity limiters on `U`),
- Fifth-order alternative-WENO (A-WENO) finite-difference flux corrections `(K_{xx})_{j+1/2}`
  and `(K_{xxxx})_{j+1/2}` (`e:aweno_fluxes`, `e:corrections`), their degree-4 polynomial
  exactness, and preservation of constant steady fluxes.

All results are established under standard Lean axioms.

## Main declarations
- `NonconsBalanceSystem`: 1-D nonconservative hyperbolic system `(F, B, M, E)` with equilibrium
  factorization.
- `pccuFlux`: second-order well-balanced PCCU numerical flux (`e:fvcu_flux`).
- `pathIntegralTrap`, `cellIntegralNewtonCotes5`: path-conservative interface and cell
  quadratures (`e:Bpsi_HO`, `e:Bj_HO`).
- `recursiveGlobalSourceW`, `recursiveGlobalSourceE`, `globalFluxW`, `globalFluxE`: recursive
  global source and global flux evaluations (`e:R_recurs`, `e:approxK`).
- `globalFluxW_eq_of_const_eq`, `globalFluxE_eq_of_const_eq`, `pccuFlux_eq_of_const_eq`:
  telescoping well-balancedness of the global flux and PCCU numerical flux.
- `awenoKxx`, `awenoKxxxx`, `awenoFlux5`, `awenoFlux5_eq_of_const_fv`: fifth-order A-WENO
  flux corrections and well-balancedness.

## Source correspondence
- `PatankarWB.tex`, Section 2, Section 2.1
  (`\label{sec2.1}`, eqs. `(2.3)`–`(2.10)`), Section 2.2 (`\label{sec2.2}`, eqs. `(2.11)`–`(2.17)`),
  and Section 4 (`\label{sec4}`, lines 1067–1075).

## Formalization Notes
None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2610_21857

open scoped BigOperators

section System

/-- A 1-D nonconservative hyperbolic system of balance laws `U_t + F(U)_x = B(U) U_x` equipped
with an equilibrium factorization `F(U)_x - B(U) U_x = M(U) E(U)_x` (`e:noncons`, `e:ss`). -/
structure NonconsBalanceSystem (d : ℕ) where
  /-- Physical flux `F : ℝ^d → ℝ^d`. -/
  flux : (Fin d → ℝ) → (Fin d → ℝ)
  /-- Nonconservative matrix `B(U) ∈ ℝ^{d × d}`. -/
  nonconsMat : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ
  /-- Equilibrium factorization matrix `M(U) ∈ ℝ^{d × d}`. -/
  eqMat : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ
  /-- Vector of equilibrium variables `E(U) ∈ ℝ^d`. -/
  eqVars : (Fin d → ℝ) → (Fin d → ℝ)
  /-- Admissible state predicate (e.g. positive water height `h > 0`). -/
  admissible : (Fin d → ℝ) → Prop
  /-- Pointwise Jacobian compatibility `D_U F(U) - B(U) = M(U) D_U E(U)` on admissible states. -/
  factorization : ∀ U, admissible U →
    ∀ dU : Fin d → ℝ,
      fderiv ℝ flux U dU - (nonconsMat U).mulVec dU =
        (eqMat U).mulVec (fderiv ℝ eqVars U dU)

/-- Chain-rule steady-state equivalence (`e:ss`): along any differentiable curve `U : ℝ → ℝ^d`
lying in the admissible domain where `F` and `E` are differentiable, `F(U(x))_x - B(U(x)) U_x(x)`
equals `M(U(x)) E(U(x))_x`. In particular, constant equilibrium variables `E(U(x))_x = 0` imply
the steady balance law `F(U(x))_x = B(U(x)) U_x(x)`. -/
theorem NonconsBalanceSystem.steady_state_of_eqVars_deriv_zero {d : ℕ}
    (sys : NonconsBalanceSystem d) {U : ℝ → Fin d → ℝ} {x : ℝ}
    (hadm : sys.admissible (U x))
    (hF : DifferentiableAt ℝ sys.flux (U x))
    (hE : DifferentiableAt ℝ sys.eqVars (U x))
    (hU : DifferentiableAt ℝ U x)
    (hEx : deriv (fun ξ ↦ sys.eqVars (U ξ)) x = 0) :
    deriv (fun ξ ↦ sys.flux (U ξ)) x - (sys.nonconsMat (U x)).mulVec (deriv U x) = 0 := by
  have hcompF : HasDerivAt (fun ξ ↦ sys.flux (U ξ))
      (fderiv ℝ sys.flux (U x) (deriv U x)) x :=
    HasFDerivAt.comp_hasDerivAt x hF.hasFDerivAt hU.hasDerivAt
  have hcompE : HasDerivAt (fun ξ ↦ sys.eqVars (U ξ))
      (fderiv ℝ sys.eqVars (U x) (deriv U x)) x :=
    HasFDerivAt.comp_hasDerivAt x hE.hasFDerivAt hU.hasDerivAt
  rw [hcompF.deriv, sys.factorization (U x) hadm (deriv U x), ← hcompE.deriv, hEx,
    Matrix.mulVec_zero]

end System

section PCCUFlux

/-- One-sided right-going local propagation speed
`a^+ = max(λ_max^L, λ_max^R, 0)` (`e:wavespeeds`). -/
def waveSpeedPlus (lamMaxL lamMaxR : ℝ) : ℝ :=
  max (max lamMaxL lamMaxR) 0

/-- One-sided left-going local propagation speed
`a^- = min(λ_min^L, λ_min^R, 0)` (`e:wavespeeds`). -/
def waveSpeedMinus (lamMinL lamMinR : ℝ) : ℝ :=
  min (min lamMinL lamMinR) 0

theorem waveSpeedPlus_def (lamMaxL lamMaxR : ℝ) :
    waveSpeedPlus lamMaxL lamMaxR = max (max lamMaxL lamMaxR) 0 := rfl

theorem waveSpeedMinus_def (lamMinL lamMinR : ℝ) :
    waveSpeedMinus lamMinL lamMinR = min (min lamMinL lamMinR) 0 := rfl

@[simp]
theorem waveSpeedPlus_nonneg (lamMaxL lamMaxR : ℝ) :
    0 ≤ waveSpeedPlus lamMaxL lamMaxR :=
  le_max_right _ _

@[simp]
theorem waveSpeedMinus_nonpos (lamMinL lamMinR : ℝ) :
    waveSpeedMinus lamMinL lamMinR ≤ 0 :=
  min_le_right _ _

theorem waveSpeed_sub_nonneg (lamMaxL lamMaxR lamMinL lamMinR : ℝ) :
    0 ≤ waveSpeedPlus lamMaxL lamMaxR - waveSpeedMinus lamMinL lamMinR := by
  linarith [waveSpeedPlus_nonneg lamMaxL lamMaxR, waveSpeedMinus_nonpos lamMinL lamMinR]

/-- Second-order well-balanced path-conservative central-upwind (PCCU) numerical flux
`K^{FV}_{j+1/2}` (`e:fvcu_flux`) at an interface with one-sided speeds `aPlus`, `aMinus`, left/right
global flux evaluations `K_L = K(U_j^E)`, `K_R = K(U_{j+1}^W)`, and modified interface states
`Uhat_L = \widehat{U}_j^E`, `Uhat_R = \widehat{U}_{j+1}^W`. -/
def pccuFlux {d : ℕ} (aPlus aMinus : ℝ)
    (KL KR UhatL UhatR : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦
    (aPlus * KL i - aMinus * KR i) / (aPlus - aMinus) +
      (aPlus * aMinus / (aPlus - aMinus)) * (UhatR i - UhatL i)

theorem pccuFlux_def {d : ℕ} (aPlus aMinus : ℝ) (KL KR UhatL UhatR : Fin d → ℝ) :
    pccuFlux aPlus aMinus KL KR UhatL UhatR = fun i ↦
      (aPlus * KL i - aMinus * KR i) / (aPlus - aMinus) +
        (aPlus * aMinus / (aPlus - aMinus)) * (UhatR i - UhatL i) := rfl

@[simp]
theorem pccuFlux_apply {d : ℕ} (aPlus aMinus : ℝ) (KL KR UhatL UhatR : Fin d → ℝ) (i : Fin d) :
    pccuFlux aPlus aMinus KL KR UhatL UhatR i =
      (aPlus * KL i - aMinus * KR i) / (aPlus - aMinus) +
        (aPlus * aMinus / (aPlus - aMinus)) * (UhatR i - UhatL i) := rfl

/-- Well-balancedness of the PCCU numerical flux (`e:fvcu_flux`): whenever the left and right
global fluxes coincide (`KL = KR = K_eq`), the modified interface states match (`UhatL = UhatR`),
and `aPlus - aMinus ≠ 0`, the numerical flux reduces identically to `K_eq`. -/
theorem pccuFlux_eq_of_eq {d : ℕ} {aPlus aMinus : ℝ} (ha : aPlus - aMinus ≠ 0)
    {KL KR UhatL UhatR Keq : Fin d → ℝ}
    (hKL : KL = Keq) (hKR : KR = Keq) (hUhat : UhatL = UhatR) :
    pccuFlux aPlus aMinus KL KR UhatL UhatR = Keq := by
  ext i
  simp only [pccuFlux_apply, hKL, hKR, hUhat, sub_self, mul_zero, add_zero]
  have hnum : aPlus * Keq i - aMinus * Keq i = (aPlus - aMinus) * Keq i := by ring
  rw [hnum, mul_div_cancel_left₀ _ ha]

/-- When `Uhat_j^E = Uhat_{j+1}^W` across an interface, the numerical dissipation term in
`pccuFlux` vanishes identically (`e:smallhhat` conservation argument in Section 4). -/
theorem pccuFlux_of_uhat_eq {d : ℕ} (aPlus aMinus : ℝ)
    {KL KR UhatL UhatR : Fin d → ℝ} (hUhat : UhatL = UhatR) :
    pccuFlux aPlus aMinus KL KR UhatL UhatR =
      fun i ↦ (aPlus * KL i - aMinus * KR i) / (aPlus - aMinus) := by
  ext i
  simp [pccuFlux_apply, hUhat]

end PCCUFlux

section Quadratures

/-- Trapezoidal path-conservative interface quadrature `B_{\Psi, j+1/2}` (`e:Bpsi_HO`):
`F(U_R) - F(U_L) - (1/2) (M(U_R) + M(U_L)) (E_R - E_L)`. -/
def pathIntegralTrap {d : ℕ}
    (F : (Fin d → ℝ) → (Fin d → ℝ))
    (M : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (UL UR EL ER : Fin d → ℝ) : Fin d → ℝ :=
  F UR - F UL - ((1 / 2 : ℝ) • (M UR + M UL)).mulVec (ER - EL)

theorem pathIntegralTrap_def {d : ℕ}
    (F : (Fin d → ℝ) → (Fin d → ℝ))
    (M : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (UL UR EL ER : Fin d → ℝ) :
    pathIntegralTrap F M UL UR EL ER =
      F UR - F UL - ((1 / 2 : ℝ) • (M UR + M UL)).mulVec (ER - EL) := rfl

/-- When the reconstructed interface equilibrium variables match (`EL = ER`), the trapezoidal
path integral reduces to the exact physical flux jump `F(UR) - F(UL)` regardless of `UL, UR`. -/
theorem pathIntegralTrap_eq_flux_diff {d : ℕ}
    (F : (Fin d → ℝ) → (Fin d → ℝ))
    (M : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (UL UR : Fin d → ℝ) {EL ER : Fin d → ℝ} (hE : EL = ER) :
    pathIntegralTrap F M UL UR EL ER = F UR - F UL := by
  simp [pathIntegralTrap_def, hE]

/-- Five-point Newton–Cotes cell quadrature `B_j` (`e:Bj_HO`) using cell-center `U_C`,
quarter-cell `U_QM = U_{j-1/4}`, `U_QP = U_{j+1/4}`, and boundary `U_W = U_j^W`, `U_E = U_j^E`
states together with the corresponding equilibrium variable values `E_W, E_QM, E_C, E_QP, E_E`. -/
def cellIntegralNewtonCotes5 {d : ℕ}
    (F : (Fin d → ℝ) → (Fin d → ℝ))
    (M : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (UW UQM UC UQP UE EW EQM EC EQP EE : Fin d → ℝ) : Fin d → ℝ :=
  let MW := M UW
  let MQM := M UQM
  let MC := M UC
  let MQP := M UQP
  let ME := M UE
  let term1 := (107 : ℝ) • (ME.mulVec EW - MW.mulVec EE)
  let term2 := (2112 : ℝ) • ((MQM - MQP).mulVec EC + MC.mulVec (EQP - EQM))
  let term3 := (804 : ℝ) • ((ME - MW).mulVec EC + MC.mulVec (EW - EE))
  let term4 := (1024 : ℝ) • (MQP.mulVec EQM - MQM.mulVec EQP)
  let term5 := (945 : ℝ) • (ME.mulVec EE - MW.mulVec EW)
  let term6 := (1472 : ℝ) •
    (MQP.mulVec EE - ME.mulVec EQP + MW.mulVec EQM - MQM.mulVec EW)
  let term7 := (384 : ℝ) •
    (MQM.mulVec EE - ME.mulVec EQM + MW.mulVec EQP - MQP.mulVec EW)
  F UE - F UW - ((1 / 1890 : ℝ) • (term1 + term2 + term3 + term4 + term5 + term6 + term7))

theorem cellIntegralNewtonCotes5_def {d : ℕ}
    (F : (Fin d → ℝ) → (Fin d → ℝ))
    (M : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (UW UQM UC UQP UE EW EQM EC EQP EE : Fin d → ℝ) :
    cellIntegralNewtonCotes5 F M UW UQM UC UQP UE EW EQM EC EQP EE =
      F UE - F UW - ((1 / 1890 : ℝ) •
        ((107 : ℝ) • ((M UE).mulVec EW - (M UW).mulVec EE) +
          (2112 : ℝ) • (((M UQM) - (M UQP)).mulVec EC + (M UC).mulVec (EQP - EQM)) +
          (804 : ℝ) • (((M UE) - (M UW)).mulVec EC + (M UC).mulVec (EW - EE)) +
          (1024 : ℝ) • ((M UQP).mulVec EQM - (M UQM).mulVec EQP) +
          (945 : ℝ) • ((M UE).mulVec EE - (M UW).mulVec EW) +
          (1472 : ℝ) •
            ((M UQP).mulVec EE - (M UE).mulVec EQP + (M UW).mulVec EQM - (M UQM).mulVec EW) +
          (384 : ℝ) •
            ((M UQM).mulVec EE - (M UE).mulVec EQM + (M UW).mulVec EQP - (M UQP).mulVec EW))) :=
  rfl

/-- Exact cancellation of the 5-point Newton–Cotes quadrature (`e:Bj_HO`) at constant equilibrium
states (Section 4, lines 1071–1075): whenever `EW = EQM = EC = EQP = EE = E_eq`, all matrix-vector
brackets cancel identically (`107 + 804 + 945 - 1472 - 384 = 0` and
`-2112 + 1024 + 1472 - 384 = 0`) for **arbitrary** point values `UW, UQM, UC, UQP, UE` (in
particular, after applying the Zhang–Shu positivity limiter to `h`). Consequently,
`B_j = F(UE) - F(UW)`. -/
theorem cellIntegralNewtonCotes5_eq_flux_diff {d : ℕ}
    (F : (Fin d → ℝ) → (Fin d → ℝ))
    (M : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (UW UQM UC UQP UE : Fin d → ℝ)
    {EW EQM EC EQP EE Eeq : Fin d → ℝ}
    (hW : EW = Eeq) (hQM : EQM = Eeq) (hC : EC = Eeq) (hQP : EQP = Eeq) (hE : EE = Eeq) :
    cellIntegralNewtonCotes5 F M UW UQM UC UQP UE EW EQM EC EQP EE = F UE - F UW := by
  rw [cellIntegralNewtonCotes5_def, hW, hQM, hC, hQP, hE]
  ext i
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, sub_self,
    Matrix.mulVec_zero, add_zero, Matrix.sub_mulVec]
  ring

end Quadratures

section GlobalFluxRecursion

/-- Cellwise reconstructed state bundle on a 1-D grid indexed by `j : ℕ`, holding cell-center `UC`,
interface `UW` (`U_j^W`), `UE` (`U_j^E`), quarter-cell `UQM` (`U_{j-1/4}`), `UQP` (`U_{j+1/4}`),
and the corresponding equilibrium variable evaluations. -/
structure ReconstructedGridStates (d : ℕ) where
  /-- Cell-center conservative state `U_j`. -/
  UC : ℕ → Fin d → ℝ
  /-- West interface conservative state `U_j^W`. -/
  UW : ℕ → Fin d → ℝ
  /-- East interface conservative state `U_j^E`. -/
  UE : ℕ → Fin d → ℝ
  /-- Left quarter-cell conservative state `U_{j-1/4}`. -/
  UQM : ℕ → Fin d → ℝ
  /-- Right quarter-cell conservative state `U_{j+1/4}`. -/
  UQP : ℕ → Fin d → ℝ
  /-- Cell-center equilibrium variables `E_j`. -/
  EC : ℕ → Fin d → ℝ
  /-- West interface equilibrium variables `E_j^W`. -/
  EW : ℕ → Fin d → ℝ
  /-- East interface equilibrium variables `E_j^E`. -/
  EE : ℕ → Fin d → ℝ
  /-- Left quarter-cell equilibrium variables `E_{j-1/4}`. -/
  EQM : ℕ → Fin d → ℝ
  /-- Right quarter-cell equilibrium variables `E_{j+1/4}`. -/
  EQP : ℕ → Fin d → ℝ

/-- High-order interface path integral `B_{\Psi, j+1/2}` (`e:Bpsi_HO`) between cells `j` and
`j + 1`. -/
def gridInterfaceJump {d : ℕ}
    (F : (Fin d → ℝ) → (Fin d → ℝ))
    (M : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (G : ReconstructedGridStates d) (j : ℕ) : Fin d → ℝ :=
  pathIntegralTrap F M (G.UE j) (G.UW (j + 1)) (G.EE j) (G.EW (j + 1))

/-- High-order cell source integral `B_j` (`e:Bj_HO`) on cell `j`. -/
def gridCellSource {d : ℕ}
    (F : (Fin d → ℝ) → (Fin d → ℝ))
    (M : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (G : ReconstructedGridStates d) (j : ℕ) : Fin d → ℝ :=
  cellIntegralNewtonCotes5 F M (G.UW j) (G.UQM j) (G.UC j) (G.UQP j) (G.UE j)
    (G.EW j) (G.EQM j) (G.EC j) (G.EQP j) (G.EE j)

/-- Recursive global source integral `R(U_j^W)` and `R(U_j^E)` (`e:R_recurs`) starting from
`R(U_0^E) = 0`:
- `R(U_0^E) = 0`, `R(U_0^W) = -B_0`,
- `R(U_{j+1}^W) = R(U_j^E) + B_{\Psi, j+1/2}`,
- `R(U_{j+1}^E) = R(U_{j+1}^W) + B_{j+1}`.
Defined mutually via structural recursion on `j : ℕ`. -/
def recursiveGlobalSourcePair {d : ℕ}
    (F : (Fin d → ℝ) → (Fin d → ℝ))
    (M : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (G : ReconstructedGridStates d) : ℕ → (Fin d → ℝ) × (Fin d → ℝ)
  | 0 => (-gridCellSource F M G 0, 0)
  | j + 1 =>
    let rE_prev := (recursiveGlobalSourcePair F M G j).2
    let rW_next := rE_prev + gridInterfaceJump F M G j
    let rE_next := rW_next + gridCellSource F M G (j + 1)
    (rW_next, rE_next)

/-- West-interface recursive global source `R(U_j^W)` (`e:R_recurs`). -/
def recursiveGlobalSourceW {d : ℕ}
    (F : (Fin d → ℝ) → (Fin d → ℝ))
    (M : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (G : ReconstructedGridStates d) (j : ℕ) : Fin d → ℝ :=
  (recursiveGlobalSourcePair F M G j).1

/-- East-interface recursive global source `R(U_j^E)` (`e:R_recurs`). -/
def recursiveGlobalSourceE {d : ℕ}
    (F : (Fin d → ℝ) → (Fin d → ℝ))
    (M : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (G : ReconstructedGridStates d) (j : ℕ) : Fin d → ℝ :=
  (recursiveGlobalSourcePair F M G j).2

@[simp]
theorem recursiveGlobalSourceE_zero {d : ℕ}
    (F : (Fin d → ℝ) → (Fin d → ℝ))
    (M : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (G : ReconstructedGridStates d) :
    recursiveGlobalSourceE F M G 0 = 0 := rfl

@[simp]
theorem recursiveGlobalSourceW_succ {d : ℕ}
    (F : (Fin d → ℝ) → (Fin d → ℝ))
    (M : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (G : ReconstructedGridStates d) (j : ℕ) :
    recursiveGlobalSourceW F M G (j + 1) =
      recursiveGlobalSourceE F M G j + gridInterfaceJump F M G j := rfl

@[simp]
theorem recursiveGlobalSourceE_succ {d : ℕ}
    (F : (Fin d → ℝ) → (Fin d → ℝ))
    (M : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (G : ReconstructedGridStates d) (j : ℕ) :
    recursiveGlobalSourceE F M G (j + 1) =
      recursiveGlobalSourceW F M G (j + 1) + gridCellSource F M G (j + 1) := rfl

/-- Global flux `K(U_j^W) = F(U_j^W) - R(U_j^W)` (`e:approxK`). -/
def globalFluxW {d : ℕ}
    (F : (Fin d → ℝ) → (Fin d → ℝ))
    (M : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (G : ReconstructedGridStates d) (j : ℕ) : Fin d → ℝ :=
  F (G.UW j) - recursiveGlobalSourceW F M G j

/-- Global flux `K(U_j^E) = F(U_j^E) - R(U_j^E)` (`e:approxK`). -/
def globalFluxE {d : ℕ}
    (F : (Fin d → ℝ) → (Fin d → ℝ))
    (M : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (G : ReconstructedGridStates d) (j : ℕ) : Fin d → ℝ :=
  F (G.UE j) - recursiveGlobalSourceE F M G j

theorem globalFluxW_def {d : ℕ}
    (F : (Fin d → ℝ) → (Fin d → ℝ))
    (M : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (G : ReconstructedGridStates d) (j : ℕ) :
    globalFluxW F M G j = F (G.UW j) - recursiveGlobalSourceW F M G j := rfl

theorem globalFluxE_def {d : ℕ}
    (F : (Fin d → ℝ) → (Fin d → ℝ))
    (M : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (G : ReconstructedGridStates d) (j : ℕ) :
    globalFluxE F M G j = F (G.UE j) - recursiveGlobalSourceE F M G j := rfl

/-- Exact telescoping of `R(U_j^E)` when all equilibrium variables on `G` equal a constant vector
`Eeq`: `R(U_j^E) = F(U_j^E) - F(U_0^E)` for every cell `j`. -/
theorem recursiveGlobalSourceE_eq_of_const_eq {d : ℕ}
    (F : (Fin d → ℝ) → (Fin d → ℝ))
    (M : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (G : ReconstructedGridStates d) (Eeq : Fin d → ℝ)
    (hEC : ∀ j, G.EC j = Eeq) (hEW : ∀ j, G.EW j = Eeq) (hEE : ∀ j, G.EE j = Eeq)
    (hEQM : ∀ j, G.EQM j = Eeq) (hEQP : ∀ j, G.EQP j = Eeq) (j : ℕ) :
    recursiveGlobalSourceE F M G j = F (G.UE j) - F (G.UE 0) := by
  induction j with
  | zero => simp
  | succ k ih =>
    rw [recursiveGlobalSourceE_succ, recursiveGlobalSourceW_succ, ih]
    have hjump : gridInterfaceJump F M G k = F (G.UW (k + 1)) - F (G.UE k) :=
      pathIntegralTrap_eq_flux_diff F M (G.UE k) (G.UW (k + 1))
        ((hEE k).trans (hEW (k + 1)).symm)
    have hcell : gridCellSource F M G (k + 1) = F (G.UE (k + 1)) - F (G.UW (k + 1)) :=
      cellIntegralNewtonCotes5_eq_flux_diff F M (G.UW (k + 1)) (G.UQM (k + 1))
        (G.UC (k + 1)) (G.UQP (k + 1)) (G.UE (k + 1))
        (hEW (k + 1)) (hEQM (k + 1)) (hEC (k + 1)) (hEQP (k + 1)) (hEE (k + 1))
    rw [hjump, hcell]
    ext i
    simp only [Pi.add_apply, Pi.sub_apply]
    ring

/-- Exact telescoping of `R(U_j^W)` when all equilibrium variables on `G` equal a constant vector
`Eeq`: `R(U_j^W) = F(U_j^W) - F(U_0^E)` for every cell `j`. -/
theorem recursiveGlobalSourceW_eq_of_const_eq {d : ℕ}
    (F : (Fin d → ℝ) → (Fin d → ℝ))
    (M : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (G : ReconstructedGridStates d) (Eeq : Fin d → ℝ)
    (hEC : ∀ j, G.EC j = Eeq) (hEW : ∀ j, G.EW j = Eeq) (hEE : ∀ j, G.EE j = Eeq)
    (hEQM : ∀ j, G.EQM j = Eeq) (hEQP : ∀ j, G.EQP j = Eeq) (j : ℕ) :
    recursiveGlobalSourceW F M G j = F (G.UW j) - F (G.UE 0) := by
  cases j with
  | zero =>
    change -gridCellSource F M G 0 = F (G.UW 0) - F (G.UE 0)
    have hcell : gridCellSource F M G 0 = F (G.UE 0) - F (G.UW 0) :=
      cellIntegralNewtonCotes5_eq_flux_diff F M (G.UW 0) (G.UQM 0) (G.UC 0) (G.UQP 0) (G.UE 0)
        (hEW 0) (hEQM 0) (hEC 0) (hEQP 0) (hEE 0)
    rw [hcell]
    ext i
    simp only [Pi.neg_apply, Pi.sub_apply]
    ring
  | succ k =>
    rw [recursiveGlobalSourceW_succ,
      recursiveGlobalSourceE_eq_of_const_eq F M G Eeq hEC hEW hEE hEQM hEQP k]
    have hjump : gridInterfaceJump F M G k = F (G.UW (k + 1)) - F (G.UE k) :=
      pathIntegralTrap_eq_flux_diff F M (G.UE k) (G.UW (k + 1))
        ((hEE k).trans (hEW (k + 1)).symm)
    rw [hjump]
    ext i
    simp only [Pi.add_apply, Pi.sub_apply]
    ring

/-- Global flux `K(U_j^E)` equals `F(U_0^E)` identically across all cells `j` at equilibrium. -/
theorem globalFluxE_eq_of_const_eq {d : ℕ}
    (F : (Fin d → ℝ) → (Fin d → ℝ))
    (M : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (G : ReconstructedGridStates d) (Eeq : Fin d → ℝ)
    (hEC : ∀ j, G.EC j = Eeq) (hEW : ∀ j, G.EW j = Eeq) (hEE : ∀ j, G.EE j = Eeq)
    (hEQM : ∀ j, G.EQM j = Eeq) (hEQP : ∀ j, G.EQP j = Eeq) (j : ℕ) :
    globalFluxE F M G j = F (G.UE 0) := by
  rw [globalFluxE_def,
    recursiveGlobalSourceE_eq_of_const_eq F M G Eeq hEC hEW hEE hEQM hEQP j]
  ext i
  simp only [Pi.sub_apply]
  ring

/-- Global flux `K(U_j^W)` equals `F(U_0^E)` identically across all cells `j` at equilibrium. -/
theorem globalFluxW_eq_of_const_eq {d : ℕ}
    (F : (Fin d → ℝ) → (Fin d → ℝ))
    (M : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (G : ReconstructedGridStates d) (Eeq : Fin d → ℝ)
    (hEC : ∀ j, G.EC j = Eeq) (hEW : ∀ j, G.EW j = Eeq) (hEE : ∀ j, G.EE j = Eeq)
    (hEQM : ∀ j, G.EQM j = Eeq) (hEQP : ∀ j, G.EQP j = Eeq) (j : ℕ) :
    globalFluxW F M G j = F (G.UE 0) := by
  rw [globalFluxW_def,
    recursiveGlobalSourceW_eq_of_const_eq F M G Eeq hEC hEW hEE hEQM hEQP j]
  ext i
  simp only [Pi.sub_apply]
  ring

/-- Well-balancedness of the second-order PCCU numerical flux built from the high-order global
fluxes `globalFluxE` and `globalFluxW`: when equilibrium variables are constant across the grid
and `Uhat_j^E = Uhat_{j+1}^W`, every interface flux equals `F(U_0^E)`. -/
theorem pccuFlux_eq_of_const_eq {d : ℕ}
    (F : (Fin d → ℝ) → (Fin d → ℝ))
    (M : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (G : ReconstructedGridStates d) (Eeq : Fin d → ℝ)
    (hEC : ∀ j, G.EC j = Eeq) (hEW : ∀ j, G.EW j = Eeq) (hEE : ∀ j, G.EE j = Eeq)
    (hEQM : ∀ j, G.EQM j = Eeq) (hEQP : ∀ j, G.EQP j = Eeq)
    {aPlus aMinus : ℝ} (ha : aPlus - aMinus ≠ 0)
    {UhatE UhatW : Fin d → ℝ} (hUhat : UhatE = UhatW) (j : ℕ) :
    pccuFlux aPlus aMinus (globalFluxE F M G j) (globalFluxW F M G (j + 1)) UhatE UhatW =
      F (G.UE 0) :=
  pccuFlux_eq_of_eq ha
    (globalFluxE_eq_of_const_eq F M G Eeq hEC hEW hEE hEQM hEQP j)
    (globalFluxW_eq_of_const_eq F M G Eeq hEC hEW hEE hEQM hEQP (j + 1))
    hUhat

end GlobalFluxRecursion

section AWENOFlux5

/-- Second-derivative finite-difference correction `(K_{xx})_{j+1/2}` (`e:corrections`) computed
from the five consecutive second-order fluxes `(K_{j-3/2}^{FV}, ..., K_{j+5/2}^{FV})`. -/
def awenoKxx {d : ℕ} (dx : ℝ)
    (Km2 Km1 K0 Kp1 Kp2 : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦
    (1 / (12 * dx ^ 2)) *
      (-Km2 i + 16 * Km1 i - 30 * K0 i + 16 * Kp1 i - Kp2 i)

/-- Fourth-derivative finite-difference correction `(K_{xxxx})_{j+1/2}` (`e:corrections`) computed
from the five consecutive second-order fluxes `(K_{j-3/2}^{FV}, ..., K_{j+5/2}^{FV})`. -/
def awenoKxxxx {d : ℕ} (dx : ℝ)
    (Km2 Km1 K0 Kp1 Kp2 : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦
    (1 / dx ^ 4) *
      (Km2 i - 4 * Km1 i + 6 * K0 i - 4 * Kp1 i + Kp2 i)

/-- Fifth-order A-WENO numerical flux `K_{j+1/2}` (`e:aweno_fluxes`) combining the second-order
PCCU flux `K_0 = K_{j+1/2}^{FV}` with the high-order derivative corrections (`e:corrections`). -/
def awenoFlux5 {d : ℕ} (dx : ℝ)
    (Km2 Km1 K0 Kp1 Kp2 : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦
    K0 i - (dx ^ 2 / 24) * awenoKxx dx Km2 Km1 K0 Kp1 Kp2 i -
      (7 * dx ^ 4 / 5760) * awenoKxxxx dx Km2 Km1 K0 Kp1 Kp2 i

theorem awenoKxx_def {d : ℕ} (dx : ℝ) (Km2 Km1 K0 Kp1 Kp2 : Fin d → ℝ) :
    awenoKxx dx Km2 Km1 K0 Kp1 Kp2 = fun i ↦
      (1 / (12 * dx ^ 2)) *
        (-Km2 i + 16 * Km1 i - 30 * K0 i + 16 * Kp1 i - Kp2 i) := rfl

theorem awenoKxxxx_def {d : ℕ} (dx : ℝ) (Km2 Km1 K0 Kp1 Kp2 : Fin d → ℝ) :
    awenoKxxxx dx Km2 Km1 K0 Kp1 Kp2 = fun i ↦
      (1 / dx ^ 4) *
        (Km2 i - 4 * Km1 i + 6 * K0 i - 4 * Kp1 i + Kp2 i) := rfl

theorem awenoFlux5_def {d : ℕ} (dx : ℝ) (Km2 Km1 K0 Kp1 Kp2 : Fin d → ℝ) :
    awenoFlux5 dx Km2 Km1 K0 Kp1 Kp2 = fun i ↦
      K0 i - (dx ^ 2 / 24) * awenoKxx dx Km2 Km1 K0 Kp1 Kp2 i -
        (7 * dx ^ 4 / 5760) * awenoKxxxx dx Km2 Km1 K0 Kp1 Kp2 i := rfl

@[simp]
theorem awenoFlux5_apply {d : ℕ} (dx : ℝ) (Km2 Km1 K0 Kp1 Kp2 : Fin d → ℝ) (i : Fin d) :
    awenoFlux5 dx Km2 Km1 K0 Kp1 Kp2 i =
      K0 i - (dx ^ 2 / 24) * awenoKxx dx Km2 Km1 K0 Kp1 Kp2 i -
        (7 * dx ^ 4 / 5760) * awenoKxxxx dx Km2 Km1 K0 Kp1 Kp2 i := rfl

/-- Closed-form stencil expansion of `awenoFlux5` when `dx ≠ 0`:
`K_{j+1/2} = (13 K_{j-3/2} - 292 K_{j-1/2} + 6318 K_{j+1/2} - 292 K_{j+3/2} + 13 K_{j+5/2}) / 5760`.
The quadrature weights sum to `5760 / 5760 = 1`. -/
theorem awenoFlux5_expanded {d : ℕ} {dx : ℝ} (hdx : dx ≠ 0)
    (Km2 Km1 K0 Kp1 Kp2 : Fin d → ℝ) (i : Fin d) :
    awenoFlux5 dx Km2 Km1 K0 Kp1 Kp2 i =
      (13 * Km2 i - 292 * Km1 i + 6318 * K0 i - 292 * Kp1 i + 13 * Kp2 i) / 5760 := by
  have hdx2 : dx ^ 2 ≠ 0 := pow_ne_zero 2 hdx
  have hdx4 : dx ^ 4 ≠ 0 := pow_ne_zero 4 hdx
  simp only [awenoFlux5_apply, awenoKxx_def, awenoKxxxx_def]
  field_simp [hdx2, hdx4]
  ring

/-- Degree-4 polynomial exactness of `(K_{xx})_{j+1/2}` (`e:corrections`): for any quartic
`P(x) = c_0 + c_1 x + c_2 x^2 + c_3 x^3 + c_4 x^4` sampled at `x_0 + m dx` (`m = -2, -1, 0, 1, 2`),
`awenoKxx` equals the exact second derivative `P''(x_0) = 2 c_2 + 6 c_3 x_0 + 12 c_4 x_0^2`. -/
theorem awenoKxx_quartic_exact {dx : ℝ} (hdx : dx ≠ 0) (x0 c0 c1 c2 c3 c4 : ℝ) :
    let P : ℝ → ℝ := fun x ↦ c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3 + c4 * x ^ 4
    awenoKxx dx
      (fun _ : Fin 1 ↦ P (x0 - 2 * dx))
      (fun _ : Fin 1 ↦ P (x0 - dx))
      (fun _ : Fin 1 ↦ P x0)
      (fun _ : Fin 1 ↦ P (x0 + dx))
      (fun _ : Fin 1 ↦ P (x0 + 2 * dx)) 0 =
    2 * c2 + 6 * c3 * x0 + 12 * c4 * x0 ^ 2 := by
  have hdx2 : dx ^ 2 ≠ 0 := pow_ne_zero 2 hdx
  simp only [awenoKxx_def]
  field_simp [hdx2]
  ring

/-- Degree-4 polynomial exactness of `(K_{xxxx})_{j+1/2}` (`e:corrections`): for any quartic
`P(x) = c_0 + c_1 x + c_2 x^2 + c_3 x^3 + c_4 x^4` sampled at `x_0 + m dx` (`m = -2, -1, 0, 1, 2`),
`awenoKxxxx` equals the exact fourth derivative `P^{(4)}(x_0) = 24 c_4`. -/
theorem awenoKxxxx_quartic_exact {dx : ℝ} (hdx : dx ≠ 0) (x0 c0 c1 c2 c3 c4 : ℝ) :
    let P : ℝ → ℝ := fun x ↦ c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3 + c4 * x ^ 4
    awenoKxxxx dx
      (fun _ : Fin 1 ↦ P (x0 - 2 * dx))
      (fun _ : Fin 1 ↦ P (x0 - dx))
      (fun _ : Fin 1 ↦ P x0)
      (fun _ : Fin 1 ↦ P (x0 + dx))
      (fun _ : Fin 1 ↦ P (x0 + 2 * dx)) 0 =
    24 * c4 := by
  have hdx4 : dx ^ 4 ≠ 0 := pow_ne_zero 4 hdx
  simp only [awenoKxxxx_def]
  field_simp [hdx4]
  ring

/-- Well-balancedness of the fifth-order A-WENO flux (`e:aweno_fluxes`): whenever all five
stencil second-order PCCU fluxes equal a constant vector `Keq`, both high-order derivative
corrections vanish identically and `awenoFlux5` equals `Keq`. -/
theorem awenoFlux5_eq_of_const_fv {d : ℕ} (dx : ℝ) {Km2 Km1 K0 Kp1 Kp2 Keq : Fin d → ℝ}
    (hm2 : Km2 = Keq) (hm1 : Km1 = Keq) (h0 : K0 = Keq) (hp1 : Kp1 = Keq) (hp2 : Kp2 = Keq) :
    awenoFlux5 dx Km2 Km1 K0 Kp1 Kp2 = Keq := by
  ext i
  simp only [awenoFlux5_apply, awenoKxx_def, awenoKxxxx_def, hm2, hm1, h0, hp1, hp2]
  ring

/-- Semi-discrete spatial residual `-(1 / dx) (K_{j+1/2} - K_{j-1/2})` (`e:fd_semi_disc`) vanishes
identically whenever adjacent fifth-order A-WENO numerical fluxes coincide
(`K_{j+1/2} = K_{j-1/2}`). -/
theorem semiDiscreteResidual_eq_zero_of_flux_eq {d : ℕ} (dx : ℝ) {Km Kh : Fin d → ℝ}
    (hflux : Kh = Km) :
    (fun i ↦ -(1 / dx) * (Kh i - Km i)) = 0 := by
  ext i
  simp [hflux]

end AWENOFlux5

end Papers.arxiv_2610_21857
