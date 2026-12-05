module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mine Yurtoğlu, Dilara Yapışkan, Ebenezer
   Bonyah, Beyza Billur İskender Eroğlu, Derya Avcı, Delfim F. M. Torres, "Dynamic Analysis and
   Optimal Prevention Strategies for Monkeypox Spread Modeled via the Mittag--Leffler Kernel",
   arXiv:2602.13208 (v1), https://arxiv.org/abs/2602.13208, DOI:
   https://doi.org/10.3390/fractalfract10010044. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_13208.Feasibility
public import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Equilibrium Points and Basic Reproduction Numbers for the Monkeypox Model

Formalizes Sections 5.1 and 5.2 of the monkeypox fractional-order transmission and control study
under standard Lean axioms:

1. **Disease-free and endemic equilibrium points**: defines the uncontrolled disease-free
   equilibrium `dfePoint`, the vaccination-adjusted disease-free equilibrium `controlledDfePoint`,
   the endemic denominator `endemicDenom`, the repaired endemic equilibrium `repairedEndemicPoint`,
   and the literal printed endemic point `literalEndemicPoint`. Proves that `repairedEndemicPoint`
   is an exact zero of `controlledDrift` under force-of-infection self-consistency, while
   `literalEndemicPoint` fails to be an equilibrium whenever $\phi_r \ne 1$.
2. **Next-generation matrices and reproduction numbers**: constructs both the $2 \times 2$ human
   infected subsystem `(F0Human, V0Human)` and the full $4 \times 4$ infected subsystem
   `(F0Infected, V0Infected)` over $(E_h, I_h, E_r, I_r)$, computes their explicit products,
   characteristic polynomials, complex spectra, and spectral radii (`R0` and
   `max (R0 p α u) (R0Rodent p α)`), and proves strict monotonicity of `R0` in treatment $u_2$
   and quarantine $u_3$.

## Main declarations

- `Papers.«arxiv-2602.13208».dfePoint`, `Papers.«arxiv-2602.13208».controlledDfePoint`:
  uncontrolled and vaccination-adjusted disease-free equilibria.
- `Papers.«arxiv-2602.13208».endemicDenom`, `Papers.«arxiv-2602.13208».repairedEndemicPoint`,
  `Papers.«arxiv-2602.13208».literalEndemicPoint`: endemic equilibrium formulas and erratum
  comparison.
- `Papers.«arxiv-2602.13208».F0Human`, `Papers.«arxiv-2602.13208».V0Human`,
  `Papers.«arxiv-2602.13208».F0Infected`, `Papers.«arxiv-2602.13208».V0Infected`:
  disease-free next-generation matrices.
- `Papers.«arxiv-2602.13208».R0`, `Papers.«arxiv-2602.13208».R0Rodent`,
  `Papers.«arxiv-2602.13208».spectralRadius_F0Human_mul_inv`,
  `Papers.«arxiv-2602.13208».spectralRadius_F0Infected_mul_inv`,
  `Papers.«arxiv-2602.13208».R0_anti_controls`:
  human and rodent reproduction numbers, spectral radii, and control monotonicity.

## Source correspondence

* `Monkeypox-Spread-Control-preprint.tex`:
  - Section 5.1 (`\label{eq28}`, `\label{eq29}`, lines 1148–1206): disease-free equilibrium $E_0$
    and endemic equilibrium $E_*$.
  - Section 5.2 (`\label{eq31}`, lines 1207–1286): next-generation matrices $F, V$, spectral
    radius $R_0 = \rho(F_0 V_0^{-1})$, and decrease of $R_0$ under controls $u_2, u_3$.

## Formalization notes

- Section 5.1 (`\label{eq29}`, line 1192): $E_{r*}$ prints
  $\theta_r^\alpha / (k_4(\mu_r^\alpha + \phi_r))$, omitting $\phi_r$ in the numerator (compare
  line 1194); see `controlledDrift_repairedEndemicPoint` and
  `controlledDrift_literalEndemicPoint_ne_zero`.
- Section 5.2 (`lines 1226–1281`): rodent infection $-\beta_3^\alpha S_r I_r / N_r$ is placed in
  $V$ rather than $F$, and $R_0 = \rho(F_0 V_0^{-1})$ (line 1277) omits the rodent-cycle
  reproduction number $R_{0,r} = \alpha_3^\alpha \beta_3^\alpha / (k_4 k_5)$; see
  `spectralRadius_F0Infected_mul_inv`.
-/

public section

namespace Papers.arxiv_2602_13208

open Polynomial Set
open scoped NNReal

/-! ### Part 1: Disease-Free and Endemic Equilibrium Points -/

/-- Uncontrolled disease-free equilibrium point
$E_0 = (\theta_h^\alpha / \mu_h^\alpha, 0, 0, 0, 0, \theta_r^\alpha / \mu_r^\alpha, 0, 0)$. -/
noncomputable def dfePoint (p : MonkeypoxRates) (α : ℝ) : EuclideanSpace ℝ (Fin 8) :=
  mkCompartments (p.θh ^ α / p.μh ^ α) 0 0 0 0 (p.θr ^ α / p.μr ^ α) 0 0

/-- Coordinate `sh` of `dfePoint`. -/
@[simp] theorem sh_dfePoint (p : MonkeypoxRates) (α : ℝ) :
    sh (dfePoint p α) = p.θh ^ α / p.μh ^ α := by simp [dfePoint]
/-- Coordinate `eh` of `dfePoint`. -/
@[simp] theorem eh_dfePoint (p : MonkeypoxRates) (α : ℝ) : eh (dfePoint p α) = 0 := by
  simp [dfePoint]
/-- Coordinate `ih` of `dfePoint`. -/
@[simp] theorem ih_dfePoint (p : MonkeypoxRates) (α : ℝ) : ih (dfePoint p α) = 0 := by
  simp [dfePoint]
/-- Coordinate `qh` of `dfePoint`. -/
@[simp] theorem qh_dfePoint (p : MonkeypoxRates) (α : ℝ) : qh (dfePoint p α) = 0 := by
  simp [dfePoint]
/-- Coordinate `rh` of `dfePoint`. -/
@[simp] theorem rh_dfePoint (p : MonkeypoxRates) (α : ℝ) : rh (dfePoint p α) = 0 := by
  simp [dfePoint]
/-- Coordinate `sr` of `dfePoint`. -/
@[simp] theorem sr_dfePoint (p : MonkeypoxRates) (α : ℝ) :
    sr (dfePoint p α) = p.θr ^ α / p.μr ^ α := by simp [dfePoint]
/-- Coordinate `er` of `dfePoint`. -/
@[simp] theorem er_dfePoint (p : MonkeypoxRates) (α : ℝ) : er (dfePoint p α) = 0 := by
  simp [dfePoint]
/-- Coordinate `ir` of `dfePoint`. -/
@[simp] theorem ir_dfePoint (p : MonkeypoxRates) (α : ℝ) : ir (dfePoint p α) = 0 := by
  simp [dfePoint]

/-- Total human population at `dfePoint`. -/
@[simp] theorem totalHuman_dfePoint (p : MonkeypoxRates) (α : ℝ) :
    totalHuman (dfePoint p α) = p.θh ^ α / p.μh ^ α := by simp [totalHuman_apply]

/-- Total rodent population at `dfePoint`. -/
@[simp] theorem totalRodent_dfePoint (p : MonkeypoxRates) (α : ℝ) :
    totalRodent (dfePoint p α) = p.θr ^ α / p.μr ^ α := by simp [totalRodent_apply]

/-- `dfePoint` lies in the nonnegative orthant `nonnegRegion` for positive rates. -/
theorem dfePoint_mem_nonnegRegion {p : MonkeypoxRates} (hp : p.IsPositive) (α : ℝ) :
    dfePoint p α ∈ nonnegRegion := by
  rw [mem_nonnegRegion_iff, mem_humanNonnegRegion_iff, mem_rodentNonnegRegion_iff]
  simp only [sh_dfePoint, eh_dfePoint, ih_dfePoint, qh_dfePoint, rh_dfePoint,
    sr_dfePoint, er_dfePoint, ir_dfePoint]
  exact ⟨⟨div_nonneg (hp.θh_rpow_pos α).le (hp.μh_rpow_pos α).le, le_rfl, le_rfl, le_rfl, le_rfl⟩,
    ⟨div_nonneg (hp.θr_rpow_pos α).le (hp.μr_rpow_pos α).le, le_rfl, le_rfl⟩⟩

/-- When vaccination is inactive ($u_1 = 0$), `dfePoint` is an exact equilibrium of
`controlledDrift`. -/
theorem controlledDrift_dfePoint {p : MonkeypoxRates} (hp : p.IsPositive) (α : ℝ)
    {u : Fin 3 → ℝ} (hu0 : u 0 = 0) :
    controlledDrift p α u (dfePoint p α) = 0 := by
  have hμh : p.μh ^ α ≠ 0 := (hp.μh_rpow_pos α).ne'
  have hμr : p.μr ^ α ≠ 0 := (hp.μr_rpow_pos α).ne'
  apply compartments_ext <;>
    simp only [sh_controlledDrift, eh_controlledDrift, ih_controlledDrift, qh_controlledDrift,
      rh_controlledDrift, sr_controlledDrift, er_controlledDrift, ir_controlledDrift,
      sh_dfePoint, eh_dfePoint, ih_dfePoint, qh_dfePoint, rh_dfePoint,
      sr_dfePoint, er_dfePoint, ir_dfePoint, sh_zero, eh_zero, ih_zero, qh_zero, rh_zero,
      sr_zero, er_zero, ir_zero, hu0]
  · field_simp [hμh]; ring
  · ring
  · ring
  · ring
  · ring
  · field_simp [hμr]; ring
  · ring
  · ring

/-- For positive rates, `dfePoint` is an equilibrium of `controlledDrift` if and only if
$u_1 = 0$. -/
theorem controlledDrift_dfePoint_eq_zero_iff {p : MonkeypoxRates} (hp : p.IsPositive) (α : ℝ)
    (u : Fin 3 → ℝ) :
    controlledDrift p α u (dfePoint p α) = 0 ↔ u 0 = 0 := by
  refine ⟨fun h ↦ ?_, controlledDrift_dfePoint hp α⟩
  have hsh := congrArg sh h
  simp only [sh_controlledDrift, sh_dfePoint, ih_dfePoint, qh_dfePoint, ir_dfePoint,
    sh_zero, mul_zero, add_zero, zero_mul, zero_div, sub_zero] at hsh
  have hμh : p.μh ^ α ≠ 0 := (hp.μh_rpow_pos α).ne'
  have hcancel : p.θh ^ α - p.μh ^ α * (p.θh ^ α / p.μh ^ α) = 0 := by field_simp [hμh]; ring
  have hmul : u 0 * (p.θh ^ α / p.μh ^ α) = 0 := by linarith
  exact (mul_eq_zero.mp hmul).resolve_right (div_pos (hp.θh_rpow_pos α) (hp.μh_rpow_pos α)).ne'

/-- Vaccination-adjusted disease-free equilibrium for constant control $u = (u_1, u_2, u_3)$:
$S_h^0 = \theta_h^\alpha / (\mu_h^\alpha + u_1)$,
$R_h^0 = u_1 \theta_h^\alpha / (\mu_h^\alpha (\mu_h^\alpha + u_1))$, and
$S_r^0 = \theta_r^\alpha / \mu_r^\alpha$. -/
noncomputable def controlledDfePoint (p : MonkeypoxRates) (α : ℝ) (u : Fin 3 → ℝ) :
    EuclideanSpace ℝ (Fin 8) :=
  mkCompartments (p.θh ^ α / (p.μh ^ α + u 0)) 0 0 0
    (u 0 * p.θh ^ α / (p.μh ^ α * (p.μh ^ α + u 0))) (p.θr ^ α / p.μr ^ α) 0 0

/-- Coordinate `sh` of `controlledDfePoint`. -/
@[simp] theorem sh_controlledDfePoint (p : MonkeypoxRates) (α : ℝ) (u : Fin 3 → ℝ) :
    sh (controlledDfePoint p α u) = p.θh ^ α / (p.μh ^ α + u 0) := by simp [controlledDfePoint]
/-- Coordinate `eh` of `controlledDfePoint`. -/
@[simp] theorem eh_controlledDfePoint (p : MonkeypoxRates) (α : ℝ) (u : Fin 3 → ℝ) :
    eh (controlledDfePoint p α u) = 0 := by simp [controlledDfePoint]
/-- Coordinate `ih` of `controlledDfePoint`. -/
@[simp] theorem ih_controlledDfePoint (p : MonkeypoxRates) (α : ℝ) (u : Fin 3 → ℝ) :
    ih (controlledDfePoint p α u) = 0 := by simp [controlledDfePoint]
/-- Coordinate `qh` of `controlledDfePoint`. -/
@[simp] theorem qh_controlledDfePoint (p : MonkeypoxRates) (α : ℝ) (u : Fin 3 → ℝ) :
    qh (controlledDfePoint p α u) = 0 := by simp [controlledDfePoint]
/-- Coordinate `rh` of `controlledDfePoint`. -/
@[simp] theorem rh_controlledDfePoint (p : MonkeypoxRates) (α : ℝ) (u : Fin 3 → ℝ) :
    rh (controlledDfePoint p α u) =
      u 0 * p.θh ^ α / (p.μh ^ α * (p.μh ^ α + u 0)) := by simp [controlledDfePoint]
/-- Coordinate `sr` of `controlledDfePoint`. -/
@[simp] theorem sr_controlledDfePoint (p : MonkeypoxRates) (α : ℝ) (u : Fin 3 → ℝ) :
    sr (controlledDfePoint p α u) = p.θr ^ α / p.μr ^ α := by simp [controlledDfePoint]
/-- Coordinate `er` of `controlledDfePoint`. -/
@[simp] theorem er_controlledDfePoint (p : MonkeypoxRates) (α : ℝ) (u : Fin 3 → ℝ) :
    er (controlledDfePoint p α u) = 0 := by simp [controlledDfePoint]
/-- Coordinate `ir` of `controlledDfePoint`. -/
@[simp] theorem ir_controlledDfePoint (p : MonkeypoxRates) (α : ℝ) (u : Fin 3 → ℝ) :
    ir (controlledDfePoint p α u) = 0 := by simp [controlledDfePoint]

/-- At $u_1 = 0$, `controlledDfePoint` reduces to `dfePoint`. -/
theorem controlledDfePoint_zero (p : MonkeypoxRates) (α : ℝ) {u : Fin 3 → ℝ} (hu0 : u 0 = 0) :
    controlledDfePoint p α u = dfePoint p α := by
  apply compartments_ext <;> simp [hu0]

/-- Total human population at `controlledDfePoint` equals $\theta_h^\alpha / \mu_h^\alpha$. -/
theorem totalHuman_controlledDfePoint {p : MonkeypoxRates} (hp : p.IsPositive) (α : ℝ)
    {u : Fin 3 → ℝ} (hu0 : 0 ≤ u 0) :
    totalHuman (controlledDfePoint p α u) = p.θh ^ α / p.μh ^ α := by
  have hμh : p.μh ^ α ≠ 0 := (hp.μh_rpow_pos α).ne'
  have hden : p.μh ^ α + u 0 ≠ 0 := (add_pos_of_pos_of_nonneg (hp.μh_rpow_pos α) hu0).ne'
  simp only [totalHuman_apply, sh_controlledDfePoint, eh_controlledDfePoint,
    ih_controlledDfePoint, qh_controlledDfePoint, rh_controlledDfePoint]
  field_simp [hμh, hden]; ring

/-- Total rodent population at `controlledDfePoint` equals $\theta_r^\alpha / \mu_r^\alpha$. -/
@[simp] theorem totalRodent_controlledDfePoint (p : MonkeypoxRates) (α : ℝ) (u : Fin 3 → ℝ) :
    totalRodent (controlledDfePoint p α u) = p.θr ^ α / p.μr ^ α := by
  simp [totalRodent_apply]

/-- `controlledDfePoint` lies in `nonnegRegion` for positive rates and $u_1 \ge 0$. -/
theorem controlledDfePoint_mem_nonnegRegion {p : MonkeypoxRates} (hp : p.IsPositive) (α : ℝ)
    {u : Fin 3 → ℝ} (hu0 : 0 ≤ u 0) :
    controlledDfePoint p α u ∈ nonnegRegion := by
  have hden : 0 < p.μh ^ α + u 0 := add_pos_of_pos_of_nonneg (hp.μh_rpow_pos α) hu0
  rw [mem_nonnegRegion_iff, mem_humanNonnegRegion_iff, mem_rodentNonnegRegion_iff]
  simp only [sh_controlledDfePoint, eh_controlledDfePoint, ih_controlledDfePoint,
    qh_controlledDfePoint, rh_controlledDfePoint, sr_controlledDfePoint,
    er_controlledDfePoint, ir_controlledDfePoint]
  exact ⟨⟨div_nonneg (hp.θh_rpow_pos α).le hden.le, le_rfl, le_rfl, le_rfl,
      div_nonneg (mul_nonneg hu0 (hp.θh_rpow_pos α).le)
        (mul_nonneg (hp.μh_rpow_pos α).le hden.le)⟩,
    ⟨div_nonneg (hp.θr_rpow_pos α).le (hp.μr_rpow_pos α).le, le_rfl, le_rfl⟩⟩

/-- For all $u_1 \ge 0$, `controlledDfePoint` is an exact equilibrium of `controlledDrift`. -/
theorem controlledDrift_controlledDfePoint {p : MonkeypoxRates} (hp : p.IsPositive) (α : ℝ)
    {u : Fin 3 → ℝ} (hu0 : 0 ≤ u 0) :
    controlledDrift p α u (controlledDfePoint p α u) = 0 := by
  have hμh : p.μh ^ α ≠ 0 := (hp.μh_rpow_pos α).ne'
  have hμr : p.μr ^ α ≠ 0 := (hp.μr_rpow_pos α).ne'
  have hden : p.μh ^ α + u 0 ≠ 0 := (add_pos_of_pos_of_nonneg (hp.μh_rpow_pos α) hu0).ne'
  apply compartments_ext <;>
    simp only [sh_controlledDrift, eh_controlledDrift, ih_controlledDrift, qh_controlledDrift,
      rh_controlledDrift, sr_controlledDrift, er_controlledDrift, ir_controlledDrift,
      sh_controlledDfePoint, eh_controlledDfePoint, ih_controlledDfePoint,
      qh_controlledDfePoint, rh_controlledDfePoint, sr_controlledDfePoint,
      er_controlledDfePoint, ir_controlledDfePoint, sh_zero, eh_zero, ih_zero, qh_zero,
      rh_zero, sr_zero, er_zero, ir_zero]
  · field_simp [hden]; ring
  · ring
  · ring
  · ring
  · field_simp [hμh, hden]; ring
  · field_simp [hμr]; ring
  · ring
  · ring

/-- Common human-compartment denominator
$D_{\mathrm{end}} = k_1 k_2 k_3 (\phi_h + \mu_h^\alpha + u_1)
- \varphi^\alpha \phi_h (\alpha_2^\alpha k_2 + \alpha_1^\alpha u_3)$
appearing in the endemic equilibrium formulas. -/
noncomputable def endemicDenom (p : MonkeypoxRates) (α : ℝ) (u : Fin 3 → ℝ) (φh : ℝ) : ℝ :=
  k1 p α * k2 p α u * k3 p α * (φh + p.μh ^ α + u 0) -
    p.φ ^ α * φh * (p.α2 ^ α * k2 p α u + p.α1 ^ α * u 2)

/-- Pointwise evaluation of `endemicDenom`. -/
@[simp] theorem endemicDenom_apply (p : MonkeypoxRates) (α : ℝ) (u : Fin 3 → ℝ) (φh : ℝ) :
    endemicDenom p α u φh =
      k1 p α * k2 p α u * k3 p α * (φh + p.μh ^ α + u 0) -
        p.φ ^ α * φh * (p.α2 ^ α * k2 p α u + p.α1 ^ α * u 2) := by rfl

/-- Strict positivity of `endemicDenom` for positive rates, nonnegative controls, and
$\phi_h \ge 0$. -/
theorem endemicDenom_pos {p : MonkeypoxRates} (hp : p.IsPositive) (α : ℝ) {u : Fin 3 → ℝ}
    (hu0 : 0 ≤ u 0) (hu1 : 0 ≤ u 1) (hu2 : 0 ≤ u 2) {φh : ℝ} (hφh : 0 ≤ φh) :
    0 < endemicDenom p α u φh := by
  have hk1 := k1_pos hp α; have hk2 := k2_pos hp α hu1 hu2; have hk3 := k3_pos hp α
  have hbase : 0 < p.μh ^ α + u 0 := add_pos_of_pos_of_nonneg (hp.μh_rpow_pos α) hu0
  have hcoef :
      0 ≤ k1 p α * k2 p α u * k3 p α - p.φ ^ α * (p.α2 ^ α * k2 p α u + p.α1 ^ α * u 2) := by
    rw [show k1 p α * k2 p α u * k3 p α - p.φ ^ α * (p.α2 ^ α * k2 p α u + p.α1 ^ α * u 2) =
        p.μh ^ α * k2 p α u * k3 p α +
          p.α2 ^ α * k2 p α u * (p.τ ^ α + p.μh ^ α + p.δh ^ α) +
          p.α1 ^ α * k2 p α u * (p.τ ^ α + p.μh ^ α + p.δh ^ α) +
          p.α1 ^ α * p.φ ^ α * (p.μh ^ α + p.δh ^ α + p.γ ^ α + u 1) by
      rw [k1_apply, k2_apply, k3_apply]; ring]
    have := hp.α1_rpow_pos α; have := hp.α2_rpow_pos α; have := hp.φ_rpow_pos α
    have := hp.τ_rpow_pos α; have := hp.μh_rpow_pos α; have := hp.δh_rpow_pos α
    have := hp.γ_rpow_pos α; positivity
  rw [show endemicDenom p α u φh =
      (k1 p α * k2 p α u * k3 p α - p.φ ^ α * (p.α2 ^ α * k2 p α u + p.α1 ^ α * u 2)) * φh +
        k1 p α * k2 p α u * k3 p α * (p.μh ^ α + u 0) by rw [endemicDenom_apply]; ring]
  positivity

/-- Repaired endemic equilibrium point $E_*$ parameterized by human and rodent forces of
infection $(\phi_h, \phi_r)$, restoring the missing factor $\phi_r$ in the numerator of
$E_{r*} = \phi_r \theta_r^\alpha / (k_4 (\mu_r^\alpha + \phi_r))$. -/
noncomputable def repairedEndemicPoint (p : MonkeypoxRates) (α : ℝ) (u : Fin 3 → ℝ)
    (φh φr : ℝ) : EuclideanSpace ℝ (Fin 8) :=
  let D := endemicDenom p α u φh
  mkCompartments
    (k1 p α * k2 p α u * k3 p α * p.θh ^ α / D)
    (k2 p α u * k3 p α * φh * p.θh ^ α / D)
    (k3 p α * φh * p.θh ^ α * p.α1 ^ α / D)
    (φh * p.θh ^ α * (p.α2 ^ α * k2 p α u + p.α1 ^ α * u 2) / D)
    (p.θh ^ α * ((p.γ ^ α + u 1) * k3 p α * φh * p.α1 ^ α +
        k1 p α * k2 p α u * k3 p α * u 0 +
        p.τ ^ α * φh * (p.α2 ^ α * k2 p α u + p.α1 ^ α * u 2)) / (p.μh ^ α * D))
    (p.θr ^ α / (p.μr ^ α + φr))
    (φr * p.θr ^ α / (k4 p α * (p.μr ^ α + φr)))
    (φr * p.α3 ^ α * p.θr ^ α / (k4 p α * k5 p α * (p.μr ^ α + φr)))

/-- Coordinate `sh` of `repairedEndemicPoint`. -/
@[simp] theorem sh_repairedEndemicPoint (p : MonkeypoxRates) (α : ℝ) (u : Fin 3 → ℝ)
    (φh φr : ℝ) : sh (repairedEndemicPoint p α u φh φr) =
      k1 p α * k2 p α u * k3 p α * p.θh ^ α / endemicDenom p α u φh := by
  simp [repairedEndemicPoint]
/-- Coordinate `eh` of `repairedEndemicPoint`. -/
@[simp] theorem eh_repairedEndemicPoint (p : MonkeypoxRates) (α : ℝ) (u : Fin 3 → ℝ)
    (φh φr : ℝ) : eh (repairedEndemicPoint p α u φh φr) =
      k2 p α u * k3 p α * φh * p.θh ^ α / endemicDenom p α u φh := by
  simp [repairedEndemicPoint]
/-- Coordinate `ih` of `repairedEndemicPoint`. -/
@[simp] theorem ih_repairedEndemicPoint (p : MonkeypoxRates) (α : ℝ) (u : Fin 3 → ℝ)
    (φh φr : ℝ) : ih (repairedEndemicPoint p α u φh φr) =
      k3 p α * φh * p.θh ^ α * p.α1 ^ α / endemicDenom p α u φh := by
  simp [repairedEndemicPoint]
/-- Coordinate `qh` of `repairedEndemicPoint`. -/
@[simp] theorem qh_repairedEndemicPoint (p : MonkeypoxRates) (α : ℝ) (u : Fin 3 → ℝ)
    (φh φr : ℝ) : qh (repairedEndemicPoint p α u φh φr) =
      φh * p.θh ^ α * (p.α2 ^ α * k2 p α u + p.α1 ^ α * u 2) / endemicDenom p α u φh := by
  simp [repairedEndemicPoint]
/-- Coordinate `rh` of `repairedEndemicPoint`. -/
@[simp] theorem rh_repairedEndemicPoint (p : MonkeypoxRates) (α : ℝ) (u : Fin 3 → ℝ)
    (φh φr : ℝ) : rh (repairedEndemicPoint p α u φh φr) =
      p.θh ^ α * ((p.γ ^ α + u 1) * k3 p α * φh * p.α1 ^ α +
        k1 p α * k2 p α u * k3 p α * u 0 +
        p.τ ^ α * φh * (p.α2 ^ α * k2 p α u + p.α1 ^ α * u 2)) /
        (p.μh ^ α * endemicDenom p α u φh) := by simp [repairedEndemicPoint]
/-- Coordinate `sr` of `repairedEndemicPoint`. -/
@[simp] theorem sr_repairedEndemicPoint (p : MonkeypoxRates) (α : ℝ) (u : Fin 3 → ℝ)
    (φh φr : ℝ) : sr (repairedEndemicPoint p α u φh φr) = p.θr ^ α / (p.μr ^ α + φr) := by
  simp [repairedEndemicPoint]
/-- Coordinate `er` of `repairedEndemicPoint`. -/
@[simp] theorem er_repairedEndemicPoint (p : MonkeypoxRates) (α : ℝ) (u : Fin 3 → ℝ)
    (φh φr : ℝ) : er (repairedEndemicPoint p α u φh φr) =
      φr * p.θr ^ α / (k4 p α * (p.μr ^ α + φr)) := by simp [repairedEndemicPoint]
/-- Coordinate `ir` of `repairedEndemicPoint`. -/
@[simp] theorem ir_repairedEndemicPoint (p : MonkeypoxRates) (α : ℝ) (u : Fin 3 → ℝ)
    (φh φr : ℝ) : ir (repairedEndemicPoint p α u φh φr) =
      φr * p.α3 ^ α * p.θr ^ α / (k4 p α * k5 p α * (p.μr ^ α + φr)) := by
  simp [repairedEndemicPoint]

/-- Literal printed endemic equilibrium point $E_*$, retaining the unamended expression
$E_{r*} = \theta_r^\alpha / (k_4 (\mu_r^\alpha + \phi_r))$ without $\phi_r$ in the numerator. -/
noncomputable def literalEndemicPoint (p : MonkeypoxRates) (α : ℝ) (u : Fin 3 → ℝ)
    (φh φr : ℝ) : EuclideanSpace ℝ (Fin 8) :=
  let D := endemicDenom p α u φh
  mkCompartments
    (k1 p α * k2 p α u * k3 p α * p.θh ^ α / D)
    (k2 p α u * k3 p α * φh * p.θh ^ α / D)
    (k3 p α * φh * p.θh ^ α * p.α1 ^ α / D)
    (φh * p.θh ^ α * (p.α2 ^ α * k2 p α u + p.α1 ^ α * u 2) / D)
    (p.θh ^ α * ((p.γ ^ α + u 1) * k3 p α * φh * p.α1 ^ α +
        k1 p α * k2 p α u * k3 p α * u 0 +
        p.τ ^ α * φh * (p.α2 ^ α * k2 p α u + p.α1 ^ α * u 2)) / (p.μh ^ α * D))
    (p.θr ^ α / (p.μr ^ α + φr))
    (p.θr ^ α / (k4 p α * (p.μr ^ α + φr)))
    (φr * p.α3 ^ α * p.θr ^ α / (k4 p α * k5 p α * (p.μr ^ α + φr)))

/-- Coordinate `er` of `literalEndemicPoint`. -/
@[simp] theorem er_literalEndemicPoint (p : MonkeypoxRates) (α : ℝ) (u : Fin 3 → ℝ)
    (φh φr : ℝ) : er (literalEndemicPoint p α u φh φr) =
      p.θr ^ α / (k4 p α * (p.μr ^ α + φr)) := by simp [literalEndemicPoint]

/-- Coordinate `ir` of `literalEndemicPoint`. -/
@[simp] theorem ir_literalEndemicPoint (p : MonkeypoxRates) (α : ℝ) (u : Fin 3 → ℝ)
    (φh φr : ℝ) : ir (literalEndemicPoint p α u φh φr) =
      φr * p.α3 ^ α * p.θr ^ α / (k4 p α * k5 p α * (p.μr ^ α + φr)) := by
  simp [literalEndemicPoint]

/-- Whenever $\phi_r \ne 1$ and rates are positive, the printed $E_{r*}$ coordinate differs
from the repaired coordinate. -/
theorem er_literalEndemicPoint_ne_repaired {p : MonkeypoxRates} (hp : p.IsPositive) (α : ℝ)
    (u : Fin 3 → ℝ) (φh : ℝ) {φr : ℝ} (hφr : 0 ≤ φr) (hφr1 : φr ≠ 1) :
    er (literalEndemicPoint p α u φh φr) ≠ er (repairedEndemicPoint p α u φh φr) := by
  rw [er_literalEndemicPoint, er_repairedEndemicPoint]
  have hk4 : k4 p α ≠ 0 := (k4_pos hp α).ne'
  have hrden : p.μr ^ α + φr ≠ 0 := (add_pos_of_pos_of_nonneg (hp.μr_rpow_pos α) hφr).ne'
  intro h
  have hmul : p.θr ^ α = φr * p.θr ^ α := by
    have := congrArg (fun z ↦ z * (k4 p α * (p.μr ^ α + φr))) h
    rwa [div_mul_cancel₀ _ (mul_ne_zero hk4 hrden),
      div_mul_cancel₀ _ (mul_ne_zero hk4 hrden)] at this
  have h1 : 1 * p.θr ^ α = φr * p.θr ^ α := by simpa using hmul
  exact hφr1 (mul_right_cancel₀ (hp.θr_rpow_pos α).ne' h1).symm

/-- For positive rates and $\phi_h, \phi_r > 0$, `repairedEndemicPoint` lies in the strictly
positive interior orthant `positiveInteriorRegion`. -/
theorem repairedEndemicPoint_mem_positiveInteriorRegion {p : MonkeypoxRates}
    (hp : p.IsPositive) (α : ℝ) {u : Fin 3 → ℝ} (hu0 : 0 ≤ u 0) (hu1 : 0 ≤ u 1) (hu2 : 0 ≤ u 2)
    {φh φr : ℝ} (hφh : 0 < φh) (hφr : 0 < φr) :
    repairedEndemicPoint p α u φh φr ∈ positiveInteriorRegion := by
  have := endemicDenom_pos hp α hu0 hu1 hu2 hφh.le
  have := k1_pos hp α; have := k2_pos hp α hu1 hu2; have := k3_pos hp α
  have := k4_pos hp α; have := k5_pos hp α; have := hp.θh_rpow_pos α
  have := hp.θr_rpow_pos α; have := hp.α1_rpow_pos α; have := hp.α2_rpow_pos α
  have := hp.α3_rpow_pos α; have := hp.γ_rpow_pos α; have := hp.τ_rpow_pos α
  have := hp.μh_rpow_pos α; have := add_pos (hp.μr_rpow_pos α) hφr
  rw [mem_positiveInteriorRegion_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [sh_repairedEndemicPoint, eh_repairedEndemicPoint, ih_repairedEndemicPoint,
      qh_repairedEndemicPoint, rh_repairedEndemicPoint, sr_repairedEndemicPoint,
      er_repairedEndemicPoint, ir_repairedEndemicPoint] <;> positivity

/-- Under force-of-infection self-consistency, `repairedEndemicPoint` is an exact equilibrium
of `controlledDrift`. -/
theorem controlledDrift_repairedEndemicPoint {p : MonkeypoxRates} (hp : p.IsPositive) (α : ℝ)
    {u : Fin 3 → ℝ} (hu0 : 0 ≤ u 0) (hu1 : 0 ≤ u 1) (hu2 : 0 ≤ u 2)
    {φh φr : ℝ} (hφh : 0 ≤ φh) (hφr : 0 ≤ φr)
    (hself_h : φh * totalHuman (repairedEndemicPoint p α u φh φr) =
      p.β1 ^ α * ir (repairedEndemicPoint p α u φh φr) +
        p.β2 ^ α * ih (repairedEndemicPoint p α u φh φr))
    (hself_r : φr * totalRodent (repairedEndemicPoint p α u φh φr) =
      p.β3 ^ α * ir (repairedEndemicPoint p α u φh φr)) :
    controlledDrift p α u (repairedEndemicPoint p α u φh φr) = 0 := by
  have hD_pos := endemicDenom_pos hp α hu0 hu1 hu2 hφh
  have hD : endemicDenom p α u φh ≠ 0 := hD_pos.ne'
  have hμh : p.μh ^ α ≠ 0 := (hp.μh_rpow_pos α).ne'
  have hk1 : k1 p α ≠ 0 := (k1_pos hp α).ne'
  have hk2 : k2 p α u ≠ 0 := (k2_pos hp α hu1 hu2).ne'
  have hk3 : k3 p α ≠ 0 := (k3_pos hp α).ne'
  have hk4 : k4 p α ≠ 0 := (k4_pos hp α).ne'
  have hk5 : k5 p α ≠ 0 := (k5_pos hp α).ne'
  have hrden_pos : 0 < p.μr ^ α + φr := add_pos_of_pos_of_nonneg (hp.μr_rpow_pos α) hφr
  have hrden : p.μr ^ α + φr ≠ 0 := hrden_pos.ne'
  have hNh0 : totalHuman (repairedEndemicPoint p α u φh φr) ≠ 0 := by
    have := hp.α1_rpow_pos α; have := hp.α2_rpow_pos α; have := hp.γ_rpow_pos α
    have := hp.τ_rpow_pos α; have := hp.θh_rpow_pos α; have := hp.μh_rpow_pos α
    have := k1_pos hp α; have := k2_pos hp α hu1 hu2; have := k3_pos hp α
    rw [totalHuman_apply, sh_repairedEndemicPoint, eh_repairedEndemicPoint,
      ih_repairedEndemicPoint, qh_repairedEndemicPoint, rh_repairedEndemicPoint]
    positivity
  have hNr0 : totalRodent (repairedEndemicPoint p α u φh φr) ≠ 0 := by
    have := hp.θr_rpow_pos α; have := hp.α3_rpow_pos α
    have := k4_pos hp α; have := k5_pos hp α
    rw [totalRodent_apply, sr_repairedEndemicPoint, er_repairedEndemicPoint,
      ir_repairedEndemicPoint]
    positivity
  have hquot_h :
      (p.β1 ^ α * ir (repairedEndemicPoint p α u φh φr) +
        p.β2 ^ α * ih (repairedEndemicPoint p α u φh φr)) *
        sh (repairedEndemicPoint p α u φh φr) /
        totalHuman (repairedEndemicPoint p α u φh φr) =
        φh * sh (repairedEndemicPoint p α u φh φr) := by
    rw [← hself_h, mul_comm φh, mul_assoc, mul_div_cancel_left₀ _ hNh0]
  have hquot_r :
      p.β3 ^ α * sr (repairedEndemicPoint p α u φh φr) *
        ir (repairedEndemicPoint p α u φh φr) /
        totalRodent (repairedEndemicPoint p α u φh φr) =
        φr * sr (repairedEndemicPoint p α u φh φr) := by
    rw [show p.β3 ^ α * sr (repairedEndemicPoint p α u φh φr) *
        ir (repairedEndemicPoint p α u φh φr) =
        sr (repairedEndemicPoint p α u φh φr) *
          (p.β3 ^ α * ir (repairedEndemicPoint p α u φh φr)) by ring, ← hself_r]
    field_simp [hNr0]
  apply compartments_ext <;>
    simp only [sh_controlledDrift, eh_controlledDrift, ih_controlledDrift, qh_controlledDrift,
      rh_controlledDrift, sr_controlledDrift, er_controlledDrift, ir_controlledDrift,
      sh_zero, eh_zero, ih_zero, qh_zero, rh_zero, sr_zero, er_zero, ir_zero]
  · rw [hquot_h]; simp only [sh_repairedEndemicPoint, qh_repairedEndemicPoint]
    field_simp [hD]; rw [endemicDenom_apply]; ring
  · rw [hquot_h]; simp only [sh_repairedEndemicPoint, eh_repairedEndemicPoint]
    field_simp [hD]; rw [k1_apply]; ring
  · simp only [eh_repairedEndemicPoint, ih_repairedEndemicPoint]
    field_simp [hD]; rw [k2_apply]; ring
  · simp only [eh_repairedEndemicPoint, ih_repairedEndemicPoint, qh_repairedEndemicPoint]
    field_simp [hD]; rw [k3_apply]; ring
  · simp only [sh_repairedEndemicPoint, ih_repairedEndemicPoint, qh_repairedEndemicPoint,
      rh_repairedEndemicPoint]
    field_simp [hμh, hD]; ring
  · rw [hquot_r]; simp only [sr_repairedEndemicPoint]; field_simp [hrden]; ring
  · rw [hquot_r]; simp only [sr_repairedEndemicPoint, er_repairedEndemicPoint]
    field_simp [hk4, hrden]; rw [k4_apply]; ring
  · simp only [er_repairedEndemicPoint, ir_repairedEndemicPoint]
    field_simp [hk4, hk5, hrden]; rw [k5_apply]; ring

/-- Erratum witness for the printed formula
$E_{r*} = \theta_r^\alpha / (k_4 (\mu_r^\alpha + \phi_r))$:
for positive rates and $\phi_r \ge 0$ with $\phi_r \ne 1$, the infected-rodent component of
`controlledDrift` at `literalEndemicPoint` is strictly nonzero. -/
theorem controlledDrift_literalEndemicPoint_ne_zero {p : MonkeypoxRates} (hp : p.IsPositive)
    (α : ℝ) (u : Fin 3 → ℝ) (φh : ℝ) {φr : ℝ} (hφr : 0 ≤ φr) (hφr1 : φr ≠ 1) :
    ir (controlledDrift p α u (literalEndemicPoint p α u φh φr)) ≠ 0 ∧
      controlledDrift p α u (literalEndemicPoint p α u φh φr) ≠ 0 := by
  have hk4 : k4 p α ≠ 0 := (k4_pos hp α).ne'
  have hk5 : k5 p α ≠ 0 := (k5_pos hp α).ne'
  have hrden : p.μr ^ α + φr ≠ 0 := (add_pos_of_pos_of_nonneg (hp.μr_rpow_pos α) hφr).ne'
  have hir : ir (controlledDrift p α u (literalEndemicPoint p α u φh φr)) =
      (1 - φr) * p.α3 ^ α * p.θr ^ α / (k4 p α * (p.μr ^ α + φr)) := by
    simp only [ir_controlledDrift, er_literalEndemicPoint, ir_literalEndemicPoint]
    field_simp [hk4, hk5, hrden]; rw [k5_apply]; ring
  have hir_ne : ir (controlledDrift p α u (literalEndemicPoint p α u φh φr)) ≠ 0 := by
    rw [hir]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hφr1.symm)
      (hp.α3_rpow_pos α).ne') (hp.θr_rpow_pos α).ne') (mul_ne_zero hk4 hrden)
  exact ⟨hir_ne, fun h0 ↦ hir_ne (by rw [h0, ir_zero])⟩

/-! ### Part 2: Next-Generation Matrices and Basic Reproduction Numbers -/

/-- Human new-infection rate matrix $F_{0,h}$ at the disease-free equilibrium over $(E_h, I_h)$. -/
noncomputable def F0Human (p : MonkeypoxRates) (α : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, p.β2 ^ α; 0, 0]
/-- Pointwise evaluation of `F0Human`. -/
@[simp] theorem F0Human_apply (p : MonkeypoxRates) (α : ℝ) (i j : Fin 2) :
    F0Human p α i j = !![0, p.β2 ^ α; 0, 0] i j := by rfl

/-- Human transition/outflow matrix $V_{0,h}$ at the disease-free equilibrium over $(E_h, I_h)$. -/
noncomputable def V0Human (p : MonkeypoxRates) (α : ℝ) (u : Fin 3 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  !![k1 p α, 0; -p.α1 ^ α, k2 p α u]
/-- Pointwise evaluation of `V0Human`. -/
@[simp] theorem V0Human_apply (p : MonkeypoxRates) (α : ℝ) (u : Fin 3 → ℝ) (i j : Fin 2) :
    V0Human p α u i j = !![k1 p α, 0; -p.α1 ^ α, k2 p α u] i j := by rfl

/-- Rodent new-infection rate matrix $F_{0,r}$ at the disease-free equilibrium over $(E_r, I_r)$. -/
noncomputable def F0Rodent (p : MonkeypoxRates) (α : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, p.β3 ^ α; 0, 0]
/-- Pointwise evaluation of `F0Rodent`. -/
@[simp] theorem F0Rodent_apply (p : MonkeypoxRates) (α : ℝ) (i j : Fin 2) :
    F0Rodent p α i j = !![0, p.β3 ^ α; 0, 0] i j := by rfl

/-- Rodent transition/outflow matrix $V_{0,r}$ at the disease-free equilibrium over $(E_r, I_r)$. -/
noncomputable def V0Rodent (p : MonkeypoxRates) (α : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![k4 p α, 0; -p.α3 ^ α, k5 p α]
/-- Pointwise evaluation of `V0Rodent`. -/
@[simp] theorem V0Rodent_apply (p : MonkeypoxRates) (α : ℝ) (i j : Fin 2) :
    V0Rodent p α i j = !![k4 p α, 0; -p.α3 ^ α, k5 p α] i j := by rfl

/-- Rodent-to-human cross-infection block $F_{0,hr}$ mapping $(E_r, I_r)$ into $(E_h, I_h)$. -/
noncomputable def F0Cross (p : MonkeypoxRates) (α : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, p.β1 ^ α; 0, 0]
/-- Pointwise evaluation of `F0Cross`. -/
@[simp] theorem F0Cross_apply (p : MonkeypoxRates) (α : ℝ) (i j : Fin 2) :
    F0Cross p α i j = !![0, p.β1 ^ α; 0, 0] i j := by rfl

/-- Full four-compartment infected new-infection matrix $F_0$ at $E_0$ over
$(E_h, I_h, E_r, I_r)$. -/
noncomputable def F0Infected (p : MonkeypoxRates) (α : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (F0Human p α) (F0Cross p α) 0 (F0Rodent p α))
/-- Pointwise evaluation of `F0Infected`. -/
@[simp] theorem F0Infected_apply (p : MonkeypoxRates) (α : ℝ) (i j : Fin 4) :
    F0Infected p α i j =
      Matrix.fromBlocks (F0Human p α) (F0Cross p α) 0 (F0Rodent p α)
        (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) := by rfl

/-- Full four-compartment infected transition matrix $V_0$ at $E_0$ over
$(E_h, I_h, E_r, I_r)$. -/
noncomputable def V0Infected (p : MonkeypoxRates) (α : ℝ) (u : Fin 3 → ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (V0Human p α u) 0 0 (V0Rodent p α))
/-- Pointwise evaluation of `V0Infected`. -/
@[simp] theorem V0Infected_apply (p : MonkeypoxRates) (α : ℝ) (u : Fin 3 → ℝ) (i j : Fin 4) :
    V0Infected p α u i j =
      Matrix.fromBlocks (V0Human p α u) 0 0 (V0Rodent p α)
        (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) := by rfl

/-- Human-cycle basic reproduction number
$R_0 = \alpha_1^\alpha \beta_2^\alpha / (k_1 k_2)$. -/
noncomputable def R0 (p : MonkeypoxRates) (α : ℝ) (u : Fin 3 → ℝ) : ℝ :=
  p.α1 ^ α * p.β2 ^ α / (k1 p α * k2 p α u)
/-- Pointwise evaluation of `R0`. -/
@[simp] theorem R0_apply (p : MonkeypoxRates) (α : ℝ) (u : Fin 3 → ℝ) :
    R0 p α u = p.α1 ^ α * p.β2 ^ α / (k1 p α * k2 p α u) := by rfl
/-- Strict positivity of `R0` for positive rates and $u_2, u_3 \ge 0$. -/
theorem R0_pos {p : MonkeypoxRates} (hp : p.IsPositive) (α : ℝ) {u : Fin 3 → ℝ}
    (hu1 : 0 ≤ u 1) (hu2 : 0 ≤ u 2) : 0 < R0 p α u :=
  div_pos (mul_pos (hp.α1_rpow_pos α) (hp.β2_rpow_pos α))
    (mul_pos (k1_pos hp α) (k2_pos hp α hu1 hu2))

/-- Rodent-cycle basic reproduction number
$R_{0,r} = \alpha_3^\alpha \beta_3^\alpha / (k_4 k_5)$. -/
noncomputable def R0Rodent (p : MonkeypoxRates) (α : ℝ) : ℝ :=
  p.α3 ^ α * p.β3 ^ α / (k4 p α * k5 p α)
/-- Pointwise evaluation of `R0Rodent`. -/
@[simp] theorem R0Rodent_apply (p : MonkeypoxRates) (α : ℝ) :
    R0Rodent p α = p.α3 ^ α * p.β3 ^ α / (k4 p α * k5 p α) := by rfl
/-- Strict positivity of `R0Rodent` for positive rates. -/
theorem R0Rodent_pos {p : MonkeypoxRates} (hp : p.IsPositive) (α : ℝ) : 0 < R0Rodent p α :=
  div_pos (mul_pos (hp.α3_rpow_pos α) (hp.β3_rpow_pos α)) (mul_pos (k4_pos hp α) (k5_pos hp α))

/-- Invertibility of `V0Human` for positive rates and $u_2, u_3 \ge 0$. -/
theorem isUnit_V0Human {p : MonkeypoxRates} (hp : p.IsPositive) (α : ℝ) {u : Fin 3 → ℝ}
    (hu1 : 0 ≤ u 1) (hu2 : 0 ≤ u 2) : IsUnit (V0Human p α u) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]
  simp only [V0Human_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [show k1 p α * k2 p α u - 0 * -p.α1 ^ α = k1 p α * k2 p α u by ring]
  exact Ne.isUnit (mul_pos (k1_pos hp α) (k2_pos hp α hu1 hu2)).ne'

/-- Invertibility of `V0Rodent` for positive rates. -/
theorem isUnit_V0Rodent {p : MonkeypoxRates} (hp : p.IsPositive) (α : ℝ) :
    IsUnit (V0Rodent p α) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]
  simp only [V0Rodent_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [show k4 p α * k5 p α - 0 * -p.α3 ^ α = k4 p α * k5 p α by ring]
  exact Ne.isUnit (mul_pos (k4_pos hp α) (k5_pos hp α)).ne'

/-- Explicit formula for the human next-generation matrix $F_{0,h} V_{0,h}^{-1}$. -/
theorem F0Human_mul_V0Human_inv {p : MonkeypoxRates} (hp : p.IsPositive) (α : ℝ)
    {u : Fin 3 → ℝ} (hu1 : 0 ≤ u 1) (hu2 : 0 ≤ u 2) :
    F0Human p α * (V0Human p α u)⁻¹ = !![R0 p α u, p.β2 ^ α / k2 p α u; 0, 0] := by
  have : Invertible (V0Human p α u) := (isUnit_V0Human hp α hu1 hu2).invertible
  have hk1 : p.α1 ^ α + p.α2 ^ α + p.μh ^ α ≠ 0 := by rw [← k1_apply]; exact (k1_pos hp α).ne'
  have hk2 : p.μh ^ α + p.δh ^ α + p.γ ^ α + u 1 + u 2 ≠ 0 := by
    rw [← k2_apply]; exact (k2_pos hp α hu1 hu2).ne'
  have hmul : F0Human p α = !![R0 p α u, p.β2 ^ α / k2 p α u; 0, 0] * V0Human p α u := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [F0Human_apply, V0Human_apply, R0_apply, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp [hk1, hk2]
    ring
  rw [hmul, Matrix.mul_assoc, Matrix.mul_inv_of_invertible, Matrix.mul_one]

/-- Explicit formula for the rodent next-generation matrix $F_{0,r} V_{0,r}^{-1}$. -/
theorem F0Rodent_mul_V0Rodent_inv {p : MonkeypoxRates} (hp : p.IsPositive) (α : ℝ) :
    F0Rodent p α * (V0Rodent p α)⁻¹ = !![R0Rodent p α, p.β3 ^ α / k5 p α; 0, 0] := by
  have : Invertible (V0Rodent p α) := (isUnit_V0Rodent hp α).invertible
  have hk4 : p.μr ^ α + p.α3 ^ α ≠ 0 := by rw [← k4_apply]; exact (k4_pos hp α).ne'
  have hk5 : p.μr ^ α + p.δr ^ α ≠ 0 := by rw [← k5_apply]; exact (k5_pos hp α).ne'
  have hmul : F0Rodent p α = !![R0Rodent p α, p.β3 ^ α / k5 p α; 0, 0] * V0Rodent p α := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [F0Rodent_apply, V0Rodent_apply, R0Rodent_apply, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp [hk4, hk5]
    ring
  rw [hmul, Matrix.mul_assoc, Matrix.mul_inv_of_invertible, Matrix.mul_one]

private lemma charpoly_fin_two_eq (M : Matrix (Fin 2) (Fin 2) ℝ) :
    M.charpoly = X ^ 2 - C (M 0 0 + M 1 1) * X + C (M 0 0 * M 1 1 - M 0 1 * M 1 0) := by
  rw [Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]

/-- Characteristic polynomial of $F_{0,h} V_{0,h}^{-1}$. -/
theorem charpoly_F0Human_mul_inv {p : MonkeypoxRates} (hp : p.IsPositive) (α : ℝ)
    {u : Fin 3 → ℝ} (hu1 : 0 ≤ u 1) (hu2 : 0 ≤ u 2) :
    Matrix.charpoly (F0Human p α * (V0Human p α u)⁻¹) = X * (X - C (R0 p α u)) := by
  rw [F0Human_mul_V0Human_inv hp α hu1 hu2, charpoly_fin_two_eq]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, add_zero, mul_zero, sub_zero, map_zero]
  ring

private lemma spectralRadius_of_spectrum_pair {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    {a : ℝ} (ha : 0 ≤ a)
    (hspec : spectrum ℂ (M.map Complex.ofReal) = {(0 : ℂ), (a : ℂ)}) :
    spectralRadius ℂ (M.map Complex.ofReal) = ENNReal.ofReal a := by
  have hn : ‖(a : ℂ)‖₊ = NNReal.mk a ha :=
    NNReal.eq (by rw [coe_nnNorm, Complex.norm_real, Real.norm_of_nonneg ha]; rfl)
  rw [spectralRadius_eq_of_unital]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun z hz ↦ ?_
    rw [hspec] at hz
    rcases hz with rfl | rfl
    · simp
    · rw [hn, ← ENNReal.ofReal_eq_coe_nnreal ha]
  · have ha_mem : (a : ℂ) ∈ spectrum ℂ (M.map Complex.ofReal) := by rw [hspec]; simp
    have hle : (‖(a : ℂ)‖₊ : ENNReal) ≤
        ⨆ z ∈ spectrum ℂ (M.map Complex.ofReal), (‖z‖₊ : ENNReal) :=
      le_iSup₂ (f := fun (z : ℂ) (_ : z ∈ spectrum ℂ (M.map Complex.ofReal)) ↦ (‖z‖₊ : ENNReal))
        (a : ℂ) ha_mem
    rw [hn, ← ENNReal.ofReal_eq_coe_nnreal ha] at hle
    exact hle

/-- Complex spectrum of $F_{0,h} V_{0,h}^{-1}$ is $\{0, R_0\}$. -/
theorem spectrum_F0Human_mul_inv {p : MonkeypoxRates} (hp : p.IsPositive) (α : ℝ)
    {u : Fin 3 → ℝ} (hu1 : 0 ≤ u 1) (hu2 : 0 ≤ u 2) :
    spectrum ℂ ((F0Human p α * (V0Human p α u)⁻¹).map Complex.ofReal) =
      {(0 : ℂ), (R0 p α u : ℂ)} := by
  ext z
  have hmap : (F0Human p α * (V0Human p α u)⁻¹).map Complex.ofReal =
      (F0Human p α * (V0Human p α u)⁻¹).map (algebraMap ℝ ℂ) := rfl
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, hmap,
    Matrix.charpoly_map, Polynomial.eval_map_algebraMap, charpoly_F0Human_mul_inv hp α hu1 hu2]
  simp [mul_eq_zero, sub_eq_zero]

/-- Spectral radius of $F_{0,h} V_{0,h}^{-1}$ equals $R_0$. -/
theorem spectralRadius_F0Human_mul_inv {p : MonkeypoxRates} (hp : p.IsPositive) (α : ℝ)
    {u : Fin 3 → ℝ} (hu1 : 0 ≤ u 1) (hu2 : 0 ≤ u 2) :
    spectralRadius ℂ ((F0Human p α * (V0Human p α u)⁻¹).map Complex.ofReal) =
      ENNReal.ofReal (R0 p α u) :=
  spectralRadius_of_spectrum_pair _ (R0_pos hp α hu1 hu2).le
    (spectrum_F0Human_mul_inv hp α hu1 hu2)

/-- Invertibility of the full $4 \times 4$ infected transition matrix $V_0$. -/
theorem isUnit_V0Infected {p : MonkeypoxRates} (hp : p.IsPositive) (α : ℝ) {u : Fin 3 → ℝ}
    (hu1 : 0 ≤ u 1) (hu2 : 0 ≤ u 2) : IsUnit (V0Infected p α u) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  change IsUnit (Matrix.fromBlocks (V0Human p α u) 0 0 (V0Rodent p α)).det
  rw [Matrix.det_fromBlocks_zero₂₁]
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_V0Human hp α hu1 hu2)).mul
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_V0Rodent hp α))

/-- Explicit block decomposition of the full $4 \times 4$ next-generation matrix
$F_0 V_0^{-1}$. -/
theorem F0Infected_mul_V0Infected_inv {p : MonkeypoxRates} (hp : p.IsPositive) (α : ℝ)
    {u : Fin 3 → ℝ} (hu1 : 0 ≤ u 1) (hu2 : 0 ≤ u 2) :
    F0Infected p α * (V0Infected p α u)⁻¹ =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (F0Human p α * (V0Human p α u)⁻¹)
          (F0Cross p α * (V0Rodent p α)⁻¹) 0 (F0Rodent p α * (V0Rodent p α)⁻¹)) := by
  have : Invertible (V0Infected p α u) := (isUnit_V0Infected hp α hu1 hu2).invertible
  have : Invertible (V0Human p α u) := (isUnit_V0Human hp α hu1 hu2).invertible
  have : Invertible (V0Rodent p α) := (isUnit_V0Rodent hp α).invertible
  have hmul : F0Infected p α =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (F0Human p α * (V0Human p α u)⁻¹)
          (F0Cross p α * (V0Rodent p α)⁻¹) 0 (F0Rodent p α * (V0Rodent p α)⁻¹)) *
        V0Infected p α u := by
    change (Matrix.fromBlocks (F0Human p α) (F0Cross p α) 0 (F0Rodent p α)).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm =
      (Matrix.fromBlocks (F0Human p α * (V0Human p α u)⁻¹)
        (F0Cross p α * (V0Rodent p α)⁻¹) 0 (F0Rodent p α * (V0Rodent p α)⁻¹)).submatrix
          finSumFinEquiv.symm finSumFinEquiv.symm *
        (Matrix.fromBlocks (V0Human p α u) 0 0 (V0Rodent p α)).submatrix
          finSumFinEquiv.symm finSumFinEquiv.symm
    rw [Matrix.submatrix_mul_equiv]
    congr 1
    rw [Matrix.fromBlocks_multiply]
    simp
  rw [hmul, Matrix.mul_assoc, Matrix.mul_inv_of_invertible, Matrix.mul_one]

/-- Characteristic polynomial of the full $4 \times 4$ next-generation matrix $F_0 V_0^{-1}$. -/
theorem charpoly_F0Infected_mul_inv {p : MonkeypoxRates} (hp : p.IsPositive) (α : ℝ)
    {u : Fin 3 → ℝ} (hu1 : 0 ≤ u 1) (hu2 : 0 ≤ u 2) :
    Matrix.charpoly (F0Infected p α * (V0Infected p α u)⁻¹) =
      X ^ 2 * (X - C (R0 p α u)) * (X - C (R0Rodent p α)) := by
  rw [F0Infected_mul_V0Infected_inv hp α hu1 hu2, Matrix.charpoly_reindex,
    Matrix.charpoly_fromBlocks_zero₂₁, charpoly_F0Human_mul_inv hp α hu1 hu2]
  have hrod : Matrix.charpoly (F0Rodent p α * (V0Rodent p α)⁻¹) =
      X * (X - C (R0Rodent p α)) := by
    rw [F0Rodent_mul_V0Rodent_inv hp α, charpoly_fin_two_eq]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, add_zero, mul_zero, sub_zero, map_zero]
    ring
  rw [hrod]; ring

/-- Complex spectrum of the full $4 \times 4$ next-generation matrix $F_0 V_0^{-1}$ is
$\{0, R_0, R_{0,r}\}$. -/
theorem spectrum_F0Infected_mul_inv {p : MonkeypoxRates} (hp : p.IsPositive) (α : ℝ)
    {u : Fin 3 → ℝ} (hu1 : 0 ≤ u 1) (hu2 : 0 ≤ u 2) :
    spectrum ℂ ((F0Infected p α * (V0Infected p α u)⁻¹).map Complex.ofReal) =
      {(0 : ℂ), (R0 p α u : ℂ), (R0Rodent p α : ℂ)} := by
  ext z
  have hmap : (F0Infected p α * (V0Infected p α u)⁻¹).map Complex.ofReal =
      (F0Infected p α * (V0Infected p α u)⁻¹).map (algebraMap ℝ ℂ) := rfl
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, hmap,
    Matrix.charpoly_map, Polynomial.eval_map_algebraMap,
    charpoly_F0Infected_mul_inv hp α hu1 hu2]
  simp [mul_eq_zero, sub_eq_zero, or_assoc]

/-- Spectral radius of the full $4 \times 4$ next-generation matrix $F_0 V_0^{-1}$ equals
$\max(R_0, R_{0,r})$, strictly exceeding $R_0$ whenever $R_{0,r} > R_0$. -/
theorem spectralRadius_F0Infected_mul_inv {p : MonkeypoxRates} (hp : p.IsPositive) (α : ℝ)
    {u : Fin 3 → ℝ} (hu1 : 0 ≤ u 1) (hu2 : 0 ≤ u 2) :
    spectralRadius ℂ ((F0Infected p α * (V0Infected p α u)⁻¹).map Complex.ofReal) =
      ENNReal.ofReal (max (R0 p α u) (R0Rodent p α)) := by
  have hR0 : 0 ≤ R0 p α u := (R0_pos hp α hu1 hu2).le
  have hR0r : 0 ≤ R0Rodent p α := (R0Rodent_pos hp α).le
  have hn1 : ‖(R0 p α u : ℂ)‖₊ = NNReal.mk (R0 p α u) hR0 :=
    NNReal.eq (by rw [coe_nnNorm, Complex.norm_real, Real.norm_of_nonneg hR0]; rfl)
  have hn2 : ‖(R0Rodent p α : ℂ)‖₊ = NNReal.mk (R0Rodent p α) hR0r :=
    NNReal.eq (by rw [coe_nnNorm, Complex.norm_real, Real.norm_of_nonneg hR0r]; rfl)
  let spec := spectrum ℂ ((F0Infected p α * (V0Infected p α u)⁻¹).map Complex.ofReal)
  rw [spectralRadius_eq_of_unital]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun z hz ↦ ?_
    rw [spectrum_F0Infected_mul_inv hp α hu1 hu2] at hz
    rcases hz with rfl | rfl | rfl
    · simp
    · rw [hn1, ← ENNReal.ofReal_eq_coe_nnreal hR0]
      exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
    · rw [hn2, ← ENNReal.ofReal_eq_coe_nnreal hR0r]
      exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
  · rcases le_total (R0 p α u) (R0Rodent p α) with hle | hle
    · rw [max_eq_right hle]
      have hmem : (R0Rodent p α : ℂ) ∈ spec := by
        dsimp only [spec]; rw [spectrum_F0Infected_mul_inv hp α hu1 hu2]; simp
      have hsup : (‖(R0Rodent p α : ℂ)‖₊ : ENNReal) ≤ ⨆ z ∈ spec, (‖z‖₊ : ENNReal) :=
        le_iSup₂ (f := fun (z : ℂ) (_ : z ∈ spec) ↦ (‖z‖₊ : ENNReal)) (R0Rodent p α : ℂ) hmem
      rw [hn2, ← ENNReal.ofReal_eq_coe_nnreal hR0r] at hsup
      exact hsup
    · rw [max_eq_left hle]
      have hmem : (R0 p α u : ℂ) ∈ spec := by
        dsimp only [spec]; rw [spectrum_F0Infected_mul_inv hp α hu1 hu2]; simp
      have hsup : (‖(R0 p α u : ℂ)‖₊ : ENNReal) ≤ ⨆ z ∈ spec, (‖z‖₊ : ENNReal) :=
        le_iSup₂ (f := fun (z : ℂ) (_ : z ∈ spec) ↦ (‖z‖₊ : ENNReal)) (R0 p α u : ℂ) hmem
      rw [hn1, ← ENNReal.ofReal_eq_coe_nnreal hR0] at hsup
      exact hsup

/-- Increasing treatment $u_2$ or quarantine $u_3$ decreases `R0`, and strictly decreases `R0`
when either control increases strictly. -/
theorem R0_anti_controls {p : MonkeypoxRates} (hp : p.IsPositive) (α : ℝ)
    {u u' : Fin 3 → ℝ} (hu1 : 0 ≤ u 1) (hu2 : 0 ≤ u 2) (h1 : u 1 ≤ u' 1) (h2 : u 2 ≤ u' 2) :
    R0 p α u' ≤ R0 p α u ∧ ((u 1 < u' 1 ∨ u 2 < u' 2) → R0 p α u' < R0 p α u) := by
  have hk1 := k1_pos hp α; have hk2 := k2_pos hp α hu1 hu2
  have hk2_le : k2 p α u ≤ k2 p α u' := by simp only [k2_apply]; linarith
  have hnum : 0 < p.α1 ^ α * p.β2 ^ α := mul_pos (hp.α1_rpow_pos α) (hp.β2_rpow_pos α)
  refine ⟨div_le_div_of_nonneg_left hnum.le (mul_pos hk1 hk2)
      (mul_le_mul_of_nonneg_left hk2_le hk1.le), fun hlt ↦ ?_⟩
  have hk2_lt : k2 p α u < k2 p α u' := by
    rcases hlt with h1' | h2' <;> simp only [k2_apply] <;> linarith
  exact div_lt_div_of_pos_left hnum (mul_pos hk1 hk2) (mul_lt_mul_of_pos_left hk2_lt hk1)

/-- Closed-form exponential disease-free solution of the integer-order uncontrolled ODE system
`IsUncontrolledODESolution`: starting from $x_0 = (s_{0,h}, 0, 0, 0, 0, s_{0,r}, 0, 0)$,
$S_h(t)$ and $S_r(t)$ relax exponentially toward $\theta_h/\mu_h$ and $\theta_r/\mu_r$ while
all infected, exposed, isolated, and recovered compartments vanish identically. -/
theorem isUncontrolledODESolution_diseaseFreeExponential {p : MonkeypoxRates}
    (hp : p.IsPositive) (T s0h s0r : ℝ) :
    let x₀ := mkCompartments s0h 0 0 0 0 s0r 0 0
    let Sh : ℝ → ℝ := fun t ↦ p.θh / p.μh + (s0h - p.θh / p.μh) * Real.exp (-p.μh * t)
    let Sr : ℝ → ℝ := fun t ↦ p.θr / p.μr + (s0r - p.θr / p.μr) * Real.exp (-p.μr * t)
    let x : ℝ → EuclideanSpace ℝ (Fin 8) := fun t ↦ mkCompartments (Sh t) 0 0 0 0 (Sr t) 0 0
    IsUncontrolledODESolution p T x₀ x := by
  dsimp only
  let Sh : ℝ → ℝ := fun t ↦ p.θh / p.μh + (s0h - p.θh / p.μh) * Real.exp (-p.μh * t)
  let Sr : ℝ → ℝ := fun t ↦ p.θr / p.μr + (s0r - p.θr / p.μr) * Real.exp (-p.μr * t)
  let x : ℝ → EuclideanSpace ℝ (Fin 8) := fun t ↦ mkCompartments (Sh t) 0 0 0 0 (Sr t) 0 0
  have hSh_deriv : ∀ t : ℝ, HasDerivAt Sh (p.θh - p.μh * Sh t) t := fun t ↦ by
    have h0 := (Real.hasDerivAt_exp (-p.μh * t)).comp t ((hasDerivAt_id t).const_mul (-p.μh))
    exact ((hasDerivAt_const t (p.θh / p.μh)).add
      ((hasDerivAt_const t (s0h - p.θh / p.μh)).mul h0)).congr_deriv (by
        dsimp only [Sh]; field_simp [hp.μh_pos.ne']; ring)
  have hSr_deriv : ∀ t : ℝ, HasDerivAt Sr (p.θr - p.μr * Sr t) t := fun t ↦ by
    have h0 := (Real.hasDerivAt_exp (-p.μr * t)).comp t ((hasDerivAt_id t).const_mul (-p.μr))
    exact ((hasDerivAt_const t (p.θr / p.μr)).add
      ((hasDerivAt_const t (s0r - p.θr / p.μr)).mul h0)).congr_deriv (by
        dsimp only [Sr]; field_simp [hp.μr_pos.ne']; ring)
  let e₀ : EuclideanSpace ℝ (Fin 8) := mkCompartments 1 0 0 0 0 0 0 0
  let e₅ : EuclideanSpace ℝ (Fin 8) := mkCompartments 0 0 0 0 0 1 0 0
  have hx_eq : x = fun t ↦ Sh t • e₀ + Sr t • e₅ := funext fun t ↦ by
    ext i; fin_cases i <;> simp [x, e₀, e₅, mkCompartments_def]
  have hx_deriv : ∀ t : ℝ, HasDerivAt x (uncontrolledDrift p (x t)) t := fun t ↦
    ((((hSh_deriv t).smul_const e₀).add ((hSr_deriv t).smul_const e₅)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by rw [hx_eq]; rfl)).congr_deriv (by
        ext i; fin_cases i <;> simp [x, e₀, e₅, mkCompartments_def, uncontrolledDrift_def,
        sh_def, eh_def, ih_def, qh_def, rh_def, sr_def, er_def, ir_def])
  rw [isUncontrolledODESolution_iff]
  refine ⟨?_, ?_, fun t _ ↦ hx_deriv t⟩
  · change mkCompartments (Sh 0) 0 0 0 0 (Sr 0) 0 0 = mkCompartments s0h 0 0 0 0 s0r 0 0
    simp [Sh, Sr]
  · exact (continuous_iff_continuousAt.mpr fun t ↦ (hx_deriv t).continuousAt).continuousOn

/-- Every classical integer-order uncontrolled ODE solution `IsUncontrolledODESolution` with
nonzero population totals embeds into the controlled Atangana–Baleanu Volterra integral system at
$\alpha = 1$, $B = 1$, and $u \equiv 0$. -/
theorem IsUncontrolledODESolution.toControlledABVolterra {p : MonkeypoxRates} {T : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 8)} {x : ℝ → EuclideanSpace ℝ (Fin 8)}
    (hsol : IsUncontrolledODESolution p T x₀ x)
    (hpos : ∀ t ∈ Set.Icc 0 T, totalHuman (x t) ≠ 0 ∧ totalRodent (x t) ≠ 0) :
    IsControlledABVolterraSolution p 1 1 T 0 x₀ x := by
  rw [isUncontrolledODESolution_iff] at hsol
  rcases hsol with ⟨hx0, hx_cont, hx_deriv⟩
  have hdrift_cont : ContinuousOn (fun s ↦ controlledDrift p 1 0 (x s)) (Set.Icc 0 T) :=
    continuousOn_controlledDrift_comp (u := (0 : ℝ → Fin 3 → ℝ))
      continuousOn_const hx_cont (fun s hs ↦ (hpos s hs).1) (fun s hs ↦ (hpos s hs).2)
  rw [isControlledABVolterraSolution_iff]
  refine ⟨hx_cont, fun t ht ↦ ?_⟩
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (hx_cont.mono (Set.Icc_subset_Icc_right ht.2))
    (fun s hs ↦ by
      rw [controlledDrift_one_zero]
      exact hx_deriv s ⟨hs.1, hs.2.trans_le ht.2⟩)
    ((hdrift_cont.mono (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
  simp only [Pi.zero_apply]
  rw [MeasureTheory.abIntegral_one, inv_one, one_smul,
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le ht.1, hftc, hx0]
  abel

end Papers.arxiv_2602_13208
