module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Artiano, Hendrik Ranocha, Saurav
   Samantaray, "Asymptotic-Preserving and Well-Balanced Linearly Implicit IMEX Schemes for the
   Anelastic Limit of the Isentropic Euler Equations with Gravity", arXiv:2604.11573,
   https://arxiv.org/abs/2604.11573v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_11573.SpatialDiscretization

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Fully Discrete IMEX-RK Finite-Volume Scheme and Discrete Elliptic Lemma

Formalization of Sections 4.3 and 4.4 of Artiano, Ranocha, and Samantaray,
*Asymptotic-Preserving and Well-Balanced Linearly Implicit IMEX Schemes for the Anelastic Limit of
the Isentropic Euler Equations with Gravity* (`arXiv:2604.11573`):

- 1D penalized compressible Euler equation: `IsPenalizedEuler1D`;
- Numerical fluxes and CFL stability: `rusanovMomentumFlux` (defined via canonical
  `laxFriedrichsFlux`),
  `centralMassFlux`, `centralDensityFlux`, `rusanovWaveSpeed`, and `SatisfiesHyperbolicCFL`;
- Fully discrete $s$-stage IMEX-RK FV scheme: `IsFullyDiscreteIMEXFV` and
  `IsFullyDiscreteReformulatedIMEXFV`
  with exact equivalence (`isFullyDiscreteIMEXFV_iff_reformulated`);
- Well-balancing ingredients (`\label{lemma:wb_pressure-source}`,
  and `\label{lemma:wb_elliptic}`):
  - `wb_pressure_source`, `wb_density_source`,
  - `wb_elliptic_existence`, `wb_elliptic_unique_of_strictRowDiagDominant` (covering Dirichlet,
    periodic, and zero-order Neumann extrapolation BCs), and
    `wb_elliptic_unique_periodic_of_strictColDiagDominant`.

## Main declarations

- `Papers.arxiv_2604_11573.IsPenalizedEuler1D`, `Papers.arxiv_2604_11573.rusanovWaveSpeed`,
  `Papers.arxiv_2604_11573.rusanovMomentumFlux`, `Papers.arxiv_2604_11573.centralMassFlux`,
  `Papers.arxiv_2604_11573.centralDensityFlux`,
  `Papers.arxiv_2604_11573.SatisfiesHyperbolicCFL`.
- `Papers.arxiv_2604_11573.fullyDiscreteExplicitDensity`,
  `Papers.arxiv_2604_11573.fullyDiscreteExplicitMomentum`,
  `Papers.arxiv_2604_11573.discreteEllipticLHS`,
  `Papers.arxiv_2604_11573.IsFullyDiscreteIMEXFV`,
  `Papers.arxiv_2604_11573.IsFullyDiscreteReformulatedIMEXFV`,
  `Papers.arxiv_2604_11573.isFullyDiscreteIMEXFV_iff_reformulated`.
- `Papers.arxiv_2604_11573.wb_pressure_source`,
  `Papers.arxiv_2604_11573.wb_density_source`,
  `Papers.arxiv_2604_11573.EllipticBCKind`, `Papers.arxiv_2604_11573.applyEllipticBC`,
  `Papers.arxiv_2604_11573.wb_elliptic_existence`,
  `Papers.arxiv_2604_11573.wb_elliptic_unique_of_strictRowDiagDominant`,
  `Papers.arxiv_2604_11573.wb_elliptic_unique_periodic_of_strictColDiagDominant`.

## Source correspondence

- `ex_article.tex`:
  - Section 4: `IsPenalizedEuler1D`.
  - Section 4.3:
    `rusanovMomentumFlux`, `centralMassFlux`, `centralDensityFlux`, `SatisfiesHyperbolicCFL`,
    `IsFullyDiscreteIMEXFV`, `IsFullyDiscreteReformulatedIMEXFV`,
    `isFullyDiscreteIMEXFV_iff_reformulated`.
  - Section 4.4: `wb_pressure_source`, `wb_density_source`,
    `wb_elliptic_existence`, `wb_elliptic_unique_of_strictRowDiagDominant`,
    `wb_elliptic_unique_periodic_of_strictColDiagDominant`.

## Formalization Notes

- `\label{eq:elliptic_fd}` (`ex_article.tex:711`): the printed coefficient
  $\frac{\nu_{x_1}^2 a_{k,k}^2}{\varepsilon^2}$ on $\delta_{x_1} \tilde{\mathcal{S}}_i^k$ has an
  extra $1 / \Delta x_1$ relative to $\tilde{\mathcal{S}}_i^k$ in `\label{eq:num_source}`
  (`ex_article.tex:727`), whereas direct algebraic elimination yields
  $\frac{\nu_{x_1}\Delta t\, a_{k,k}^2}{\varepsilon^2}$ (as used at `ex_article.tex:801`);
  verified in `isFullyDiscreteIMEXFV_iff_reformulated` and `discreteEllipticLHS`.
- `\label{lemma:wb_elliptic}` (`ex_article.tex:792–794`): unconditional uniqueness of the discrete
  elliptic system for Dirichlet, periodic, and Neumann extrapolation BCs fails without a
  smallness / diagonal-dominance bound on $\alpha = \nu_{x_1}^2 a_{k,k}^2 / \varepsilon^2$; see
  `EllipticCounterexamples.lean` for explicit counterexamples.
-/

open MeasureTheory NumericalAnalysis.FiniteVolume
open scoped Real

namespace Papers.arxiv_2604_11573

public section

section FullyDiscreteDefinitions

/-- 1D physical momentum flux $F_2(\rho, q) = \frac{q^2}{\rho} + \frac{P(\rho)}{\varepsilon^2}$
in `\label{eq:1d_isen_eul_pen}`. -/
@[expose] noncomputable def physicalMomentumFlux1D (γ ε ρ q : ℝ) : ℝ :=
  q ^ 2 / ρ + isentropicPressure γ ρ / ε ^ 2

lemma physicalMomentumFlux1D_def (γ ε ρ q : ℝ) :
    physicalMomentumFlux1D γ ε ρ q = q ^ 2 / ρ + isentropicPressure γ ρ / ε ^ 2 := rfl

/-- Pointwise spatial-temporal residual of the 1D penalized compressible Euler system: mass and
penalized momentum equations. -/
@[expose] def IsPenalizedEuler1D
    (γ ε : ℝ) (φ ρeq dtρ ρ dtq q : ℝ → ℝ) (x : ℝ) : Prop :=
  dtρ x + deriv q x = 0 ∧
  dtq x + deriv (fun y ↦ physicalMomentumFlux1D γ ε (ρ y) (q y)) x +
    ρ x * deriv φ x / ε ^ 2 -
    deriv (fun y ↦ ρ y / ε ^ 2) x +
    (ρ x / ρeq x) * deriv ρeq x / ε ^ 2 +
    deriv (fun y ↦ ρ y / ε ^ 2) x -
    (ρ x / ρeq x) * deriv ρeq x / ε ^ 2 = 0

@[simp, grind =]
lemma isPenalizedEuler1D_iff
    {γ ε : ℝ} {φ ρeq dtρ ρ dtq q : ℝ → ℝ} {x : ℝ} :
    IsPenalizedEuler1D γ ε φ ρeq dtρ ρ dtq q x ↔
      dtρ x + deriv q x = 0 ∧
      dtq x + deriv (fun y ↦ physicalMomentumFlux1D γ ε (ρ y) (q y)) x +
        ρ x * deriv φ x / ε ^ 2 -
        deriv (fun y ↦ ρ y / ε ^ 2) x +
        (ρ x / ρeq x) * deriv ρeq x / ε ^ 2 +
        deriv (fun y ↦ ρ y / ε ^ 2) x -
        (ρ x / ρeq x) * deriv ρeq x / ε ^ 2 = 0 := Iff.rfl

/-- Explicit subsystem Rusanov wave speed `\label{eq:wave_speed1}` at cell interface $i + 1/2$:
$\alpha_{i+1/2} := 2 \max(|q_{i+1/2}^- / \rho_{i+1/2}^-|, |q_{i+1/2}^+ / \rho_{i+1/2}^+|)$. -/
@[expose] noncomputable def rusanovWaveSpeed (ρL qL ρR qR : ℝ) : ℝ :=
  2 * max |qL / ρL| |qR / ρR|

lemma rusanovWaveSpeed_def (ρL qL ρR qR : ℝ) :
    rusanovWaveSpeed ρL qL ρR qR = 2 * max |qL / ρL| |qR / ρR| := rfl

@[simp]
theorem rusanovWaveSpeed_zero_momentum (ρL ρR : ℝ) :
    rusanovWaveSpeed ρL 0 ρR 0 = 0 := by
  simp [rusanovWaveSpeed]

/-- Interface Rusanov-type momentum flux $\mathcal{F}_{2, i+1/2}$ built on
`NumericalAnalysis.FiniteVolume.laxFriedrichsFlux` applied to `(ρ, q) ↦ (0, physicalMomentumFlux1D)`
(giving the averaged flux $\frac{1}{2}(F_2(U^-) + F_2(U^+))$) together with the momentum-only
dissipation $-\frac{\alpha_{i+1/2}}{2}(q^+ - q^-)$. -/
@[expose] noncomputable def rusanovMomentumFlux
    (γ ε ρL qL ρR qR : ℝ) : ℝ :=
  (laxFriedrichsFlux (fun (state : ℝ × ℝ) ↦ (0, physicalMomentumFlux1D γ ε state.1 state.2))
    0 (ρL, qL) (ρR, qR)).2 -
    (rusanovWaveSpeed ρL qL ρR qR / 2) * (qR - qL)

lemma rusanovMomentumFlux_def (γ ε ρL qL ρR qR : ℝ) :
    rusanovMomentumFlux γ ε ρL qL ρR qR =
      (laxFriedrichsFlux (fun (state : ℝ × ℝ) ↦ (0, physicalMomentumFlux1D γ ε state.1 state.2))
        0 (ρL, qL) (ρR, qR)).2 -
        (rusanovWaveSpeed ρL qL ρR qR / 2) * (qR - qL) := rfl

/-- Explicit midpoint expansion matching `\label{eq:num_flux}` literally. -/
theorem rusanovMomentumFlux_eq (γ ε ρL qL ρR qR : ℝ) :
    rusanovMomentumFlux γ ε ρL qL ρR qR =
      (1 / 2 : ℝ) * (physicalMomentumFlux1D γ ε ρL qL + physicalMomentumFlux1D γ ε ρR qR) -
        (rusanovWaveSpeed ρL qL ρR qR / 2) * (qR - qL) := by
  rw [rusanovMomentumFlux_def, laxFriedrichsFlux_zero_viscosity]
  simp

/-- Central mass flux $\mathcal{G}_{1, i+1/2} = \frac{1}{2}(q_i + q_{i+1})$
across the right boundary $x_{i+1/2}$ of cell $i$. -/
@[expose] noncomputable def centralMassFlux (q : ℤ → ℝ) (i : ℤ) : ℝ :=
  (q i + q (i + 1)) / 2

lemma centralMassFlux_def (q : ℤ → ℝ) (i : ℤ) :
    centralMassFlux q i = (q i + q (i + 1)) / 2 := rfl

/-- Central density flux $\mathcal{G}_{2, i+1/2} = \frac{1}{2}(\rho_i + \rho_{i+1})$ across the
right boundary $x_{i+1/2}$ of cell $i$. -/
@[expose] noncomputable def centralDensityFlux (ρ : ℤ → ℝ) (i : ℤ) : ℝ :=
  (ρ i + ρ (i + 1)) / 2

lemma centralDensityFlux_def (ρ : ℤ → ℝ) (i : ℤ) :
    centralDensityFlux ρ i = (ρ i + ρ (i + 1)) / 2 := rfl

/-- Staggered difference of a central interface average equals the unscaled two-cell centered
difference: $\delta_{x_1} \mathcal{G}_{2,i} = \frac{1}{2}(\rho_{i+1} - \rho_{i-1})$. -/
theorem staggeredDiff_centralDensityFlux (ρ : ℤ → ℝ) (i : ℤ) :
    staggeredDiff (centralDensityFlux ρ) i = (ρ (i + 1) - ρ (i - 1)) / 2 := by
  rw [staggeredDiff_def, centralDensityFlux_def, centralDensityFlux_def, sub_add_cancel]
  ring

/-- Staggered difference of `centralMassFlux` equals $\frac{1}{2}(q_{i+1} - q_{i-1})$. -/
theorem staggeredDiff_centralMassFlux (q : ℤ → ℝ) (i : ℤ) :
    staggeredDiff (centralMassFlux q) i = (q (i + 1) - q (i - 1)) / 2 := by
  rw [staggeredDiff_def, centralMassFlux_def, centralMassFlux_def, sub_add_cancel]
  ring

/-- Hyperbolic CFL stability condition `\label{eq:ep_CFL}` for the explicit convective subsystem
with $\lambda_2 = 2 q / \rho$, expressed via canonical
`NumericalAnalysis.FiniteVolume.SatisfiesCFLCondition`. -/
@[expose] def SatisfiesHyperbolicCFL
    (dt dx ν : ℝ) (ρ q : ℤ → ℝ) (iMin iMax : ℤ) : Prop :=
  ∃ maxSpeed : ℝ,
    (∀ i ∈ Finset.Icc iMin iMax, 2 * |q i / ρ i| ≤ maxSpeed) ∧
    SatisfiesCFLCondition dt dx maxSpeed ν

lemma satisfiesHyperbolicCFL_def
    (dt dx ν : ℝ) (ρ q : ℤ → ℝ) (iMin iMax : ℤ) :
    SatisfiesHyperbolicCFL dt dx ν ρ q iMin iMax =
      (∃ maxSpeed : ℝ,
        (∀ i ∈ Finset.Icc iMin iMax, 2 * |q i / ρ i| ≤ maxSpeed) ∧
        SatisfiesCFLCondition dt dx maxSpeed ν) := rfl

@[simp, grind =]
lemma satisfiesHyperbolicCFL_iff
    {dt dx ν : ℝ} {ρ q : ℤ → ℝ} {iMin iMax : ℤ} :
    SatisfiesHyperbolicCFL dt dx ν ρ q iMin iMax ↔
      ∃ maxSpeed : ℝ,
        (∀ i ∈ Finset.Icc iMin iMax, 2 * |q i / ρ i| ≤ maxSpeed) ∧
        SatisfiesCFLCondition dt dx maxSpeed ν := Iff.rfl

/-- Cell-centered centered difference $\delta_{x_1}^{\mathrm{cen}} f_i := (f_{i+1} - f_{i-1}) / 2$
appearing in the elliptic operator of `\label{eq:elliptic_fd}` (`ex_article.tex:802`). -/
@[expose] noncomputable def centeredCellDiff (f : ℤ → ℝ) (i : ℤ) : ℝ :=
  (f (i + 1) - f (i - 1)) / 2

lemma centeredCellDiff_def (f : ℤ → ℝ) (i : ℤ) :
    centeredCellDiff f i = (f (i + 1) - f (i - 1)) / 2 := rfl

/-- Explicit stage density predictor $\hat{\rho}_i^k$ (`\label{def:fully_disc_AP}`, line 705). -/
@[expose] noncomputable def fullyDiscreteExplicitDensity
    {s : ℕ} (T : IMEXButcherTableau s) (νx₁ : ℝ)
    (ρₙ : ℤ → ℝ) (qStg : Fin s → ℤ → ℝ) (k : Fin s) (i : ℤ) : ℝ :=
  ρₙ i - ∑ ℓ ∈ Finset.univ.filter (· < k),
    T.implicit.matrix k ℓ * νx₁ * staggeredDiff (centralMassFlux (qStg ℓ)) i

lemma fullyDiscreteExplicitDensity_def
    {s : ℕ} (T : IMEXButcherTableau s) (νx₁ : ℝ)
    (ρₙ : ℤ → ℝ) (qStg : Fin s → ℤ → ℝ) (k : Fin s) (i : ℤ) :
    fullyDiscreteExplicitDensity T νx₁ ρₙ qStg k i =
      ρₙ i - ∑ ℓ ∈ Finset.univ.filter (· < k),
        T.implicit.matrix k ℓ * νx₁ * staggeredDiff (centralMassFlux (qStg ℓ)) i := rfl

/-- Explicit stage momentum predictor $\hat{q}_i^k$ (`\label{def:fully_disc_AP}`, lines 706–707). -/
@[expose] noncomputable def fullyDiscreteExplicitMomentum
    {s : ℕ} (T : IMEXButcherTableau s) (γ β ε dt dx νx₁ : ℝ)
    (φ : ℝ → ℝ) (ρeq : ℤ → ℝ) (qₙ : ℤ → ℝ)
    (ρStg : Fin s → ℤ → ℝ) (F2Stg : Fin s → ℤ → ℝ)
    (k : Fin s) (i : ℤ) : ℝ :=
  let Sgrav : Fin s → ℤ → ℝ := fun ℓ j ↦
    discreteGravSource γ β dx φ (fun m ↦ isentropicPressure γ (ρStg ℓ m)) j
  let Spen : Fin s → ℤ → ℝ := fun ℓ j ↦ discretePenalizationSource dx ρeq (ρStg ℓ) j
  qₙ i -
    ∑ ℓ ∈ Finset.univ.filter (· < k), T.explicit.matrix k ℓ *
      (νx₁ * (staggeredDiff (F2Stg ℓ) i -
          staggeredDiff (centralDensityFlux (ρStg ℓ)) i / ε ^ 2) +
        (dt / ε ^ 2) * (Sgrav ℓ i + Spen ℓ i)) -
    ∑ ℓ ∈ Finset.univ.filter (· < k), (T.implicit.matrix k ℓ / ε ^ 2) *
      (νx₁ * staggeredDiff (centralDensityFlux (ρStg ℓ)) i - dt * Spen ℓ i)

lemma fullyDiscreteExplicitMomentum_def
    {s : ℕ} (T : IMEXButcherTableau s) (γ β ε dt dx νx₁ : ℝ)
    (φ : ℝ → ℝ) (ρeq : ℤ → ℝ) (qₙ : ℤ → ℝ)
    (ρStg : Fin s → ℤ → ℝ) (F2Stg : Fin s → ℤ → ℝ)
    (k : Fin s) (i : ℤ) :
    fullyDiscreteExplicitMomentum T γ β ε dt dx νx₁ φ ρeq qₙ ρStg F2Stg k i =
      let Sgrav : Fin s → ℤ → ℝ := fun ℓ j ↦
        discreteGravSource γ β dx φ (fun m ↦ isentropicPressure γ (ρStg ℓ m)) j
      let Spen : Fin s → ℤ → ℝ := fun ℓ j ↦ discretePenalizationSource dx ρeq (ρStg ℓ) j
      qₙ i -
        ∑ ℓ ∈ Finset.univ.filter (· < k), T.explicit.matrix k ℓ *
          (νx₁ * (staggeredDiff (F2Stg ℓ) i -
              staggeredDiff (centralDensityFlux (ρStg ℓ)) i / ε ^ 2) +
            (dt / ε ^ 2) * (Sgrav ℓ i + Spen ℓ i)) -
        ∑ ℓ ∈ Finset.univ.filter (· < k), (T.implicit.matrix k ℓ / ε ^ 2) *
          (νx₁ * staggeredDiff (centralDensityFlux (ρStg ℓ)) i - dt * Spen ℓ i) := rfl

/-- Left-hand side of the discrete linear elliptic problem `\label{eq:elliptic_fd}` (with
coefficient $\frac{\nu_{x_1}\Delta t\, a_{k,k}^2}{\varepsilon^2}$ on
$\delta_{x_1}^{\mathrm{cen}} \tilde{\mathcal{S}}_i^k$, matching algebraic elimination from
`\label{def:fully_disc_AP}` and `ex_article.tex:801`):
$-\frac{\nu_{x_1}^2 a_{k,k}^2}{\varepsilon^2} \delta_{x_1}^{\mathrm{cen}}
(\delta_{x_1}^{\mathrm{cen}} \rho^k_i) + \frac{\nu_{x_1}\Delta t\, a_{k,k}^2}{\varepsilon^2}
\delta_{x_1}^{\mathrm{cen}}(\tilde{\mathcal{S}}_i^k) + \rho_i^k$. -/
@[expose] noncomputable def discreteEllipticLHS
    (ε dt dx νx₁ akk : ℝ) (ρeq ρk : ℤ → ℝ) (i : ℤ) : ℝ :=
  -(νx₁ ^ 2 * akk ^ 2 / ε ^ 2) * centeredCellDiff (centeredCellDiff ρk) i +
    (νx₁ * dt * akk ^ 2 / ε ^ 2) *
      centeredCellDiff (discretePenalizationSource dx ρeq ρk) i +
    ρk i

lemma discreteEllipticLHS_def
    (ε dt dx νx₁ akk : ℝ) (ρeq ρk : ℤ → ℝ) (i : ℤ) :
    discreteEllipticLHS ε dt dx νx₁ akk ρeq ρk i =
      -(νx₁ ^ 2 * akk ^ 2 / ε ^ 2) * centeredCellDiff (centeredCellDiff ρk) i +
        (νx₁ * dt * akk ^ 2 / ε ^ 2) *
          centeredCellDiff (discretePenalizationSource dx ρeq ρk) i +
        ρk i := rfl

/-- When $\nu_{x_1} = \Delta t / \Delta x_1$, expanding `discreteEllipticLHS` into the 5-point
stencil form of `ex_article.tex:802` with $\alpha = \nu_{x_1}^2 a_{k,k}^2 / \varepsilon^2$ and
$B_j = (\rho_{\mathrm{eq}, j+1} - \rho_{\mathrm{eq}, j-1}) / (2 \rho_{\mathrm{eq}, j})$. -/
theorem discreteEllipticLHS_eq_alpha_form
    {ε dt dx akk : ℝ} (hdx : dx ≠ 0) (ρeq ρk : ℤ → ℝ) (i : ℤ) :
    let νx₁ := dt / dx
    let α := νx₁ ^ 2 * akk ^ 2 / ε ^ 2
    let B : ℤ → ℝ := fun j ↦ (ρeq (j + 1) - ρeq (j - 1)) / (2 * ρeq j)
    discreteEllipticLHS ε dt dx νx₁ akk ρeq ρk i =
      (1 + α / 2) * ρk i -
        (α / 4) * ρk (i + 2) - (α / 4) * ρk (i - 2) +
        (α / 2) * (ρk (i + 1) * B (i + 1)) -
        (α / 2) * (ρk (i - 1) * B (i - 1)) := by
  dsimp only
  rw [discreteEllipticLHS_def, centeredCellDiff_def, centeredCellDiff_def, centeredCellDiff_def,
    centeredCellDiff_def, discretePenalizationSource_def, discretePenalizationSource_def,
    centralDiff_def, centralDiff_def, smul_eq_mul, smul_eq_mul]
  have hi2 : (i + 1 : ℤ) + 1 = i + 2 := by ring
  have hi01 : (i + 1 : ℤ) - 1 = i := by ring
  have hi02 : (i - 1 : ℤ) + 1 = i := by ring
  have him2 : (i - 1 : ℤ) - 1 = i - 2 := by ring
  rw [hi2, hi01, hi02, him2]
  field_simp [hdx]
  ring

/-- Fully discrete $s$-stage IMEX-RK FV scheme in coupled stage
mass-momentum form on cell $i$ (with $\nu_{x_1} = \Delta t / \Delta x_1$ and stage numerical
fluxes `F2Stg`). -/
@[expose] def IsFullyDiscreteIMEXFV
    {s : ℕ} (T : IMEXButcherTableau (s + 1)) (γ β ε dt dx νx₁ : ℝ)
    (φ : ℝ → ℝ) (ρeq ρₙ qₙ ρₙ₁ qₙ₁ : ℤ → ℝ)
    (ρStg qStg F2Stg : Fin (s + 1) → ℤ → ℝ)
    (i : ℤ) : Prop :=
  (∀ k : Fin (s + 1),
    ρStg k i = fullyDiscreteExplicitDensity T νx₁ ρₙ qStg k i -
      T.implicit.matrix k k * νx₁ * staggeredDiff (centralMassFlux (qStg k)) i ∧
    qStg k i = fullyDiscreteExplicitMomentum T γ β ε dt dx νx₁ φ ρeq qₙ
      ρStg F2Stg k i -
      (T.implicit.matrix k k / ε ^ 2) *
        (νx₁ * staggeredDiff (centralDensityFlux (ρStg k)) i -
          dt * discretePenalizationSource dx ρeq (ρStg k) i)) ∧
  ρₙ₁ i = ρStg (Fin.last s) i ∧
  qₙ₁ i = qStg (Fin.last s) i

lemma isFullyDiscreteIMEXFV_def
    {s : ℕ} (T : IMEXButcherTableau (s + 1)) (γ β ε dt dx νx₁ : ℝ)
    (φ : ℝ → ℝ) (ρeq ρₙ qₙ ρₙ₁ qₙ₁ : ℤ → ℝ)
    (ρStg qStg F2Stg : Fin (s + 1) → ℤ → ℝ)
    (i : ℤ) :
    IsFullyDiscreteIMEXFV T γ β ε dt dx νx₁ φ ρeq ρₙ qₙ ρₙ₁ qₙ₁ ρStg qStg F2Stg i =
      ((∀ k : Fin (s + 1),
        ρStg k i = fullyDiscreteExplicitDensity T νx₁ ρₙ qStg k i -
          T.implicit.matrix k k * νx₁ * staggeredDiff (centralMassFlux (qStg k)) i ∧
        qStg k i = fullyDiscreteExplicitMomentum T γ β ε dt dx νx₁ φ ρeq qₙ
          ρStg F2Stg k i -
          (T.implicit.matrix k k / ε ^ 2) *
            (νx₁ * staggeredDiff (centralDensityFlux (ρStg k)) i -
              dt * discretePenalizationSource dx ρeq (ρStg k) i)) ∧
      ρₙ₁ i = ρStg (Fin.last s) i ∧
      qₙ₁ i = qStg (Fin.last s) i) := rfl

@[simp, grind =]
lemma isFullyDiscreteIMEXFV_iff
    {s : ℕ} {T : IMEXButcherTableau (s + 1)} {γ β ε dt dx νx₁ : ℝ}
    {φ : ℝ → ℝ} {ρeq ρₙ qₙ ρₙ₁ qₙ₁ : ℤ → ℝ}
    {ρStg qStg F2Stg : Fin (s + 1) → ℤ → ℝ}
    {i : ℤ} :
    IsFullyDiscreteIMEXFV T γ β ε dt dx νx₁ φ ρeq ρₙ qₙ ρₙ₁ qₙ₁ ρStg qStg F2Stg i ↔
      (∀ k : Fin (s + 1),
        ρStg k i = fullyDiscreteExplicitDensity T νx₁ ρₙ qStg k i -
          T.implicit.matrix k k * νx₁ * staggeredDiff (centralMassFlux (qStg k)) i ∧
        qStg k i = fullyDiscreteExplicitMomentum T γ β ε dt dx νx₁ φ ρeq qₙ
          ρStg F2Stg k i -
          (T.implicit.matrix k k / ε ^ 2) *
            (νx₁ * staggeredDiff (centralDensityFlux (ρStg k)) i -
              dt * discretePenalizationSource dx ρeq (ρStg k) i)) ∧
      ρₙ₁ i = ρStg (Fin.last s) i ∧
      qₙ₁ i = qStg (Fin.last s) i := Iff.rfl

/-- Reformulated elliptic version of `\label{def:fully_disc_AP}` solving the linear elliptic
problem `discreteEllipticLHS` for $\rho_i^k$ and recovering $q_i^k$
explicitly. -/
@[expose] def IsFullyDiscreteReformulatedIMEXFV
    {s : ℕ} (T : IMEXButcherTableau (s + 1)) (γ β ε dt dx νx₁ : ℝ)
    (φ : ℝ → ℝ) (ρeq ρₙ qₙ ρₙ₁ qₙ₁ : ℤ → ℝ)
    (ρStg qStg F2Stg : Fin (s + 1) → ℤ → ℝ)
    (i : ℤ) : Prop :=
  (∀ k : Fin (s + 1),
    let ρHat := fun j ↦ fullyDiscreteExplicitDensity T νx₁ ρₙ qStg k j
    let qHat := fun j ↦ fullyDiscreteExplicitMomentum T γ β ε dt dx νx₁ φ ρeq qₙ
      ρStg F2Stg k j
    discreteEllipticLHS ε dt dx νx₁ (T.implicit.matrix k k) ρeq (ρStg k) i =
      ρHat i - T.implicit.matrix k k * νx₁ * staggeredDiff (centralMassFlux qHat) i ∧
    qStg k i = qHat i -
      (T.implicit.matrix k k / ε ^ 2) *
        (νx₁ * staggeredDiff (centralDensityFlux (ρStg k)) i -
          dt * discretePenalizationSource dx ρeq (ρStg k) i)) ∧
  ρₙ₁ i = ρStg (Fin.last s) i ∧
  qₙ₁ i = qStg (Fin.last s) i

lemma isFullyDiscreteReformulatedIMEXFV_def
    {s : ℕ} (T : IMEXButcherTableau (s + 1)) (γ β ε dt dx νx₁ : ℝ)
    (φ : ℝ → ℝ) (ρeq ρₙ qₙ ρₙ₁ qₙ₁ : ℤ → ℝ)
    (ρStg qStg F2Stg : Fin (s + 1) → ℤ → ℝ)
    (i : ℤ) :
    IsFullyDiscreteReformulatedIMEXFV T γ β ε dt dx νx₁ φ ρeq ρₙ qₙ ρₙ₁ qₙ₁
        ρStg qStg F2Stg i =
      ((∀ k : Fin (s + 1),
        let ρHat := fun j ↦ fullyDiscreteExplicitDensity T νx₁ ρₙ qStg k j
        let qHat := fun j ↦ fullyDiscreteExplicitMomentum T γ β ε dt dx νx₁ φ ρeq qₙ
          ρStg F2Stg k j
        discreteEllipticLHS ε dt dx νx₁ (T.implicit.matrix k k) ρeq (ρStg k) i =
          ρHat i - T.implicit.matrix k k * νx₁ * staggeredDiff (centralMassFlux qHat) i ∧
        qStg k i = qHat i -
          (T.implicit.matrix k k / ε ^ 2) *
            (νx₁ * staggeredDiff (centralDensityFlux (ρStg k)) i -
              dt * discretePenalizationSource dx ρeq (ρStg k) i)) ∧
      ρₙ₁ i = ρStg (Fin.last s) i ∧
      qₙ₁ i = qStg (Fin.last s) i) := rfl

@[simp, grind =]
lemma isFullyDiscreteReformulatedIMEXFV_iff
    {s : ℕ} {T : IMEXButcherTableau (s + 1)} {γ β ε dt dx νx₁ : ℝ}
    {φ : ℝ → ℝ} {ρeq ρₙ qₙ ρₙ₁ qₙ₁ : ℤ → ℝ}
    {ρStg qStg F2Stg : Fin (s + 1) → ℤ → ℝ}
    {i : ℤ} :
    IsFullyDiscreteReformulatedIMEXFV T γ β ε dt dx νx₁ φ ρeq ρₙ qₙ ρₙ₁ qₙ₁
        ρStg qStg F2Stg i ↔
      (∀ k : Fin (s + 1),
        let ρHat := fun j ↦ fullyDiscreteExplicitDensity T νx₁ ρₙ qStg k j
        let qHat := fun j ↦ fullyDiscreteExplicitMomentum T γ β ε dt dx νx₁ φ ρeq qₙ
          ρStg F2Stg k j
        discreteEllipticLHS ε dt dx νx₁ (T.implicit.matrix k k) ρeq (ρStg k) i =
          ρHat i - T.implicit.matrix k k * νx₁ * staggeredDiff (centralMassFlux qHat) i ∧
        qStg k i = qHat i -
          (T.implicit.matrix k k / ε ^ 2) *
            (νx₁ * staggeredDiff (centralDensityFlux (ρStg k)) i -
              dt * discretePenalizationSource dx ρeq (ρStg k) i)) ∧
      ρₙ₁ i = ρStg (Fin.last s) i ∧
      qₙ₁ i = qStg (Fin.last s) i := Iff.rfl

/-- Exact global algebraic equivalence between the coupled fully discrete IMEX-RK FV scheme and its
elliptic reformulation on all cells $j \in \mathbb{Z}$. -/
theorem isFullyDiscreteIMEXFV_iff_reformulated
    {s : ℕ} (T : IMEXButcherTableau (s + 1)) (γ β ε dt dx νx₁ : ℝ)
    (φ : ℝ → ℝ) (ρeq ρₙ qₙ ρₙ₁ qₙ₁ : ℤ → ℝ)
    (ρStg qStg F2Stg : Fin (s + 1) → ℤ → ℝ) :
    (∀ i : ℤ, IsFullyDiscreteIMEXFV T γ β ε dt dx νx₁ φ ρeq ρₙ qₙ ρₙ₁ qₙ₁
      ρStg qStg F2Stg i) ↔
    (∀ i : ℤ, IsFullyDiscreteReformulatedIMEXFV T γ β ε dt dx νx₁ φ ρeq ρₙ qₙ ρₙ₁ qₙ₁
      ρStg qStg F2Stg i) := by
  have hrel : ∀ (k : Fin (s + 1)) (i : ℤ),
      let a := T.implicit.matrix k k
      let ρHat := fullyDiscreteExplicitDensity T νx₁ ρₙ qStg k i
      let qHat := fun j ↦ fullyDiscreteExplicitMomentum T γ β ε dt dx νx₁ φ ρeq qₙ
        ρStg F2Stg k j
      let spen := fun j ↦ discretePenalizationSource dx ρeq (ρStg k) j
      (∀ j : ℤ, qStg k j = qHat j -
          (a / ε ^ 2) * (νx₁ * staggeredDiff (centralDensityFlux (ρStg k)) j - dt * spen j)) →
      ((ρStg k i = ρHat - a * νx₁ * staggeredDiff (centralMassFlux (qStg k)) i) ↔
        (discreteEllipticLHS ε dt dx νx₁ a ρeq (ρStg k) i =
          ρHat - a * νx₁ * staggeredDiff (centralMassFlux qHat) i)) := by
    intro k i a ρHat qHat spen hq_all
    have hi1 : (i + 1 : ℤ) - 1 = i := by ring
    have hi2 : (i - 1 : ℤ) + 1 = i := by ring
    have hdiff_id :
        -(νx₁ ^ 2 * a ^ 2 / ε ^ 2) * centeredCellDiff (centeredCellDiff (ρStg k)) i +
          (νx₁ * dt * a ^ 2 / ε ^ 2) * centeredCellDiff spen i +
          ρStg k i -
          (ρHat - a * νx₁ * staggeredDiff (centralMassFlux qHat) i) =
        ρStg k i - (ρHat - a * νx₁ * staggeredDiff (centralMassFlux (qStg k)) i) := by
      rw [centeredCellDiff_def, centeredCellDiff_def, centeredCellDiff_def,
        centeredCellDiff_def,
        staggeredDiff_centralMassFlux, staggeredDiff_centralMassFlux,
        hq_all (i + 1), hq_all (i - 1),
        staggeredDiff_centralDensityFlux, staggeredDiff_centralDensityFlux, hi1, hi2]
      ring
    rw [discreteEllipticLHS_def]
    constructor
    · intro hρ
      have h0 : ρStg k i - (ρHat - a * νx₁ * staggeredDiff (centralMassFlux (qStg k)) i) = 0 :=
        sub_eq_zero.mpr hρ
      rw [← hdiff_id] at h0
      exact sub_eq_zero.mp h0
    · intro hell
      have h0 : -(νx₁ ^ 2 * a ^ 2 / ε ^ 2) * centeredCellDiff (centeredCellDiff (ρStg k)) i +
          (νx₁ * dt * a ^ 2 / ε ^ 2) * centeredCellDiff spen i + ρStg k i -
          (ρHat - a * νx₁ * staggeredDiff (centralMassFlux qHat) i) = 0 :=
        sub_eq_zero.mpr hell
      rw [hdiff_id] at h0
      exact sub_eq_zero.mp h0
  constructor
  · intro h i
    refine ⟨fun k ↦ ?_, (h i).2.1, (h i).2.2⟩
    have hq_all : ∀ j : ℤ,
        qStg k j = fullyDiscreteExplicitMomentum T γ β ε dt dx νx₁ φ ρeq qₙ
          ρStg F2Stg k j -
          (T.implicit.matrix k k / ε ^ 2) *
            (νx₁ * staggeredDiff (centralDensityFlux (ρStg k)) j -
              dt * discretePenalizationSource dx ρeq (ρStg k) j) :=
      fun j ↦ ((h j).1 k).2
    exact ⟨(hrel k i hq_all).mp ((h i).1 k).1, hq_all i⟩
  · intro h i
    refine ⟨fun k ↦ ?_, (h i).2.1, (h i).2.2⟩
    have hq_all : ∀ j : ℤ,
        qStg k j = fullyDiscreteExplicitMomentum T γ β ε dt dx νx₁ φ ρeq qₙ
          ρStg F2Stg k j -
          (T.implicit.matrix k k / ε ^ 2) *
            (νx₁ * staggeredDiff (centralDensityFlux (ρStg k)) j -
              dt * discretePenalizationSource dx ρeq (ρStg k) j) :=
      fun j ↦ ((h j).1 k).2
    exact ⟨(hrel k i hq_all).mpr ((h i).1 k).1, hq_all i⟩

end FullyDiscreteDefinitions

section WellBalancingAnalysis

/-- Well-balancing Lemma `\label{lemma:wb_pressure-source}` (`ex_article.tex:748–773`):
for any piecewise linear reconstruction of the balance-preserving variable $\omega_1 = p e^{-H}$
whose slope vanishes on constants, at hydrostatic equilibrium
$\rho^\ell_j = \rho_{\mathrm{eq}}(x_j)$ and $q^\ell_j = 0$, the explicit pressure-flux and
gravitational-source discretization vanishes identically:
$\nu_{x_1} \delta_{x_1} \mathcal{F}_{2, i}^\ell + \frac{\Delta t}{\varepsilon^2}
\mathcal{S}_i^\ell = 0$. -/
theorem wb_pressure_source
    {γ C₀ ε dt dx : ℝ} (hγ : 1 < γ) (hdx : dx ≠ 0) (hε : ε ≠ 0)
    {φ : ℝ → ℝ} {slope : ℤ → ℝ} (hslope : ∀ j, slope j = 0)
    (hbase_center : ∀ j, 0 < C₀ - (γ - 1) / γ * φ (cellCenter dx j))
    (hbase_iface : ∀ j, 0 < C₀ - (γ - 1) / γ * φ (cellRightEdge dx j))
    (i : ℤ) :
    let β := gravTransformBeta γ C₀
    let ρeqAt := fun x ↦ (C₀ - (γ - 1) / γ * φ x) ^ (1 / (γ - 1))
    let w₁ := fun j ↦ (balancePreservingVar γ β φ (cellCenter dx j)
      (ρeqAt (cellCenter dx j)) 0).1
    let ρIfaceL := fun j ↦ reconstructDensity γ
      (reconstructPressure γ β φ (cellRightEdge dx j) (linearReconstructLeft dx w₁ slope j))
    let ρIfaceR := fun j ↦ reconstructDensity γ
      (reconstructPressure γ β φ (cellRightEdge dx j) (linearReconstructRight dx w₁ slope j))
    let F2 := fun j ↦ rusanovMomentumFlux γ ε (ρIfaceL j) 0 (ρIfaceR j) 0
    let S := discreteGravSource γ β dx φ
      (fun j ↦ isentropicPressure γ (ρeqAt (cellCenter dx j))) i
    (dt / dx) * staggeredDiff F2 i + (dt / ε ^ 2) * S = 0 := by
  dsimp only
  have hiface : ∀ j,
      reconstructDensity γ (reconstructPressure γ (gravTransformBeta γ C₀) φ
        (cellRightEdge dx j) (linearReconstructLeft dx
          (fun m ↦ (balancePreservingVar γ (gravTransformBeta γ C₀) φ (cellCenter dx m)
            ((C₀ - (γ - 1) / γ * φ (cellCenter dx m)) ^ (1 / (γ - 1))) 0).1)
          slope j)) =
        (C₀ - (γ - 1) / γ * φ (cellRightEdge dx j)) ^ (1 / (γ - 1)) ∧
      reconstructDensity γ (reconstructPressure γ (gravTransformBeta γ C₀) φ
        (cellRightEdge dx j) (linearReconstructRight dx
          (fun m ↦ (balancePreservingVar γ (gravTransformBeta γ C₀) φ (cellCenter dx m)
            ((C₀ - (γ - 1) / γ * φ (cellCenter dx m)) ^ (1 / (γ - 1))) 0).1)
          slope j)) =
        (C₀ - (γ - 1) / γ * φ (cellRightEdge dx j)) ^ (1 / (γ - 1)) := by
    intro j
    have hb := balancePreservingReconstruction_preserves_steadyState hγ hslope
      hbase_center hbase_iface j
    exact ⟨hb.2.2.1, hb.2.2.2⟩
  have hF2 : ∀ j, rusanovMomentumFlux γ ε
      (reconstructDensity γ (reconstructPressure γ (gravTransformBeta γ C₀) φ
        (cellRightEdge dx j) (linearReconstructLeft dx
          (fun m ↦ (balancePreservingVar γ (gravTransformBeta γ C₀) φ (cellCenter dx m)
            ((C₀ - (γ - 1) / γ * φ (cellCenter dx m)) ^ (1 / (γ - 1))) 0).1)
          slope j))) 0
      (reconstructDensity γ (reconstructPressure γ (gravTransformBeta γ C₀) φ
        (cellRightEdge dx j) (linearReconstructRight dx
          (fun m ↦ (balancePreservingVar γ (gravTransformBeta γ C₀) φ (cellCenter dx m)
            ((C₀ - (γ - 1) / γ * φ (cellCenter dx m)) ^ (1 / (γ - 1))) 0).1)
          slope j))) 0 =
      Real.exp (gravTransformH γ (gravTransformBeta γ C₀) φ (cellRightEdge dx j)) / ε ^ 2 := by
    intro j
    rw [(hiface j).1, (hiface j).2, rusanovMomentumFlux_eq, rusanovWaveSpeed_zero_momentum,
      sub_self, mul_zero, sub_zero, physicalMomentumFlux1D_def]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, zero_add]
    rw [isentropicPressure_eqDensity_eq_exp_gravTransformH hγ (hbase_iface j)]
    ring
  rw [staggeredDiff_def, hF2 i, hF2 (i - 1)]
  have hS_center :
      isentropicPressure γ ((C₀ - (γ - 1) / γ * φ (cellCenter dx i)) ^ (1 / (γ - 1))) =
        Real.exp (gravTransformH γ (gravTransformBeta γ C₀) φ (cellCenter dx i)) :=
    isentropicPressure_eqDensity_eq_exp_gravTransformH hγ (hbase_center i)
  have hL_edge : cellLeftEdge dx i = cellRightEdge dx (i - 1) := by
    rw [cellLeftEdge_def, cellRightEdge_def, Int.cast_sub, Int.cast_one]
    ring
  rw [discreteGravSource_def, hS_center, Real.exp_neg, hL_edge]
  have hexp_inv :
      -(Real.exp (gravTransformH γ (gravTransformBeta γ C₀) φ (cellCenter dx i))) *
        (Real.exp (gravTransformH γ (gravTransformBeta γ C₀) φ (cellCenter dx i)))⁻¹ = -1 := by
    rw [neg_mul, mul_inv_cancel₀ (Real.exp_pos _).ne']
  rw [hexp_inv]
  field_simp [hdx, hε]
  ring

/-- Well-balancing Lemma `\label{lemma:wb_density-source}` (`ex_article.tex:775–789`):
whenever $\rho_j^\ell = \rho_{\mathrm{eq}, j}$ with $\rho_{\mathrm{eq}, i} \neq 0$ and
$\nu_{x_1} = \Delta t / \Delta x_1$, the linear hydrostatic penalty pair cancels identically:
$\nu_{x_1} \delta_{x_1} \mathcal{G}_{2, i}^\ell - \Delta t\,\tilde{\mathcal{S}}_i^\ell = 0$. -/
theorem wb_density_source
    {dt dx : ℝ} (hdx : dx ≠ 0) {ρeq ρ : ℤ → ℝ} {i : ℤ}
    (hρ_eq : ∀ j, ρ j = ρeq j) (hρeq_ne : ρeq i ≠ 0) :
    (dt / dx) * staggeredDiff (centralDensityFlux ρ) i -
      dt * discretePenalizationSource dx ρeq ρ i = 0 := by
  rw [staggeredDiff_centralDensityFlux, discretePenalizationSource_def, centralDiff_def,
    smul_eq_mul, hρ_eq (i + 1), hρ_eq (i - 1), hρ_eq i, div_self hρeq_ne, one_mul]
  field_simp [hdx]
  ring

/-- Discrete boundary-extension operator for the 1D elliptic system on cells `0, ..., N - 1`:
Dirichlet (preserving `ρeq` outside `{0, ..., N - 1}`), Periodic (`j mod N`), or zero-order Neumann
extrapolation (clamping outside indices to `0` or `N - 1`). -/
inductive EllipticBCKind where
  | dirichlet
  | periodic
  | neumann
  deriving DecidableEq, Repr

/-- Boundary-extended density profile on `ℤ` induced by interior values `ρ : Fin N → ℝ` and
external equilibrium ghost data `ρeqGhost : ℤ → ℝ` for grid size `N > 0`. -/
@[expose] def applyEllipticBC
    (bc : EllipticBCKind) {N : ℕ} (hN : 0 < N) (ρeqGhost : ℤ → ℝ) (ρ : Fin N → ℝ)
    (j : ℤ) : ℝ :=
  match bc with
  | .dirichlet => if h : 0 ≤ j ∧ j < N then ρ ⟨j.toNat, by omega⟩ else ρeqGhost j
  | .periodic => ρ ⟨(j % N).toNat, by
      have hpos : (0 : ℤ) < N := Int.natCast_pos.mpr hN
      have hm1 : 0 ≤ j % N := Int.emod_nonneg j hpos.ne'
      have hm2 : j % N < N := Int.emod_lt_of_pos j hpos
      omega⟩
  | .neumann => ρ ⟨(max 0 (min j (N - 1))).toNat, by omega⟩

lemma applyEllipticBC_dirichlet
    {N : ℕ} (hN : 0 < N) (ρeqGhost : ℤ → ℝ) (ρ : Fin N → ℝ) (j : ℤ) :
    applyEllipticBC .dirichlet hN ρeqGhost ρ j =
      if h : 0 ≤ j ∧ j < N then ρ ⟨j.toNat, by omega⟩ else ρeqGhost j := rfl

lemma applyEllipticBC_periodic
    {N : ℕ} (hN : 0 < N) (ρeqGhost : ℤ → ℝ) (ρ : Fin N → ℝ) (j : ℤ) :
    applyEllipticBC .periodic hN ρeqGhost ρ j =
      ρ ⟨(j % N).toNat, by
        have hpos : (0 : ℤ) < N := Int.natCast_pos.mpr hN
        have hm1 : 0 ≤ j % N := Int.emod_nonneg j hpos.ne'
        have hm2 : j % N < N := Int.emod_lt_of_pos j hpos
        omega⟩ := rfl

lemma applyEllipticBC_neumann
    {N : ℕ} (hN : 0 < N) (ρeqGhost : ℤ → ℝ) (ρ : Fin N → ℝ) (j : ℤ) :
    applyEllipticBC .neumann hN ρeqGhost ρ j =
      ρ ⟨(max 0 (min j (N - 1))).toNat, by omega⟩ := rfl

/-- On interior indices `i : Fin N`, `applyEllipticBC bc hN ρeqGhost ρ i` recovers `ρ i`. -/
@[simp]
theorem applyEllipticBC_interior
    (bc : EllipticBCKind) {N : ℕ} (hN : 0 < N) (ρeqGhost : ℤ → ℝ) (ρ : Fin N → ℝ) (i : Fin N) :
    applyEllipticBC bc hN ρeqGhost ρ i = ρ i := by
  cases bc
  · simp [applyEllipticBC, i.isLt]
  · simp only [applyEllipticBC]
    have hi : ((i : ℤ) % N).toNat = i.1 := by
      have h0 : (0 : ℤ) ≤ i := Int.natCast_nonneg i.1
      have hlt : (i : ℤ) < N := Int.ofNat_lt.mpr i.isLt
      rw [Int.emod_eq_of_lt h0 hlt, Int.toNat_natCast]
    congr 1; exact Fin.ext hi
  · simp only [applyEllipticBC]
    have hi : (max (0 : ℤ) (min (i : ℤ) (N - 1))).toNat = i.1 := by
      have h0 : (0 : ℤ) ≤ i := Int.natCast_nonneg i.1
      have hlt : (i : ℤ) < N := Int.ofNat_lt.mpr i.isLt
      omega
    congr 1; exact Fin.ext hi

/-- Auxiliary bound: for the difference `d := applyEllipticBC bc ρ₁ - applyEllipticBC bc ρ₂` of two
solutions with equal boundary conditions, `|d j| ≤ M` everywhere whenever `|ρ₁ i - ρ₂ i| ≤ M`
on all interior cells `i : Fin N` and `0 ≤ M`. -/
private theorem abs_sub_applyEllipticBC_le
    (bc : EllipticBCKind) {N : ℕ} (hN : 0 < N) (ρeqGhost : ℤ → ℝ) (ρ₁ ρ₂ : Fin N → ℝ)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ i : Fin N, |ρ₁ i - ρ₂ i| ≤ M) (j : ℤ) :
    |applyEllipticBC bc hN ρeqGhost ρ₁ j - applyEllipticBC bc hN ρeqGhost ρ₂ j| ≤ M := by
  cases bc
  · simp only [applyEllipticBC]
    split_ifs with h
    · exact hM _
    · simpa [sub_self, abs_zero] using hM0
  · simp only [applyEllipticBC]
    exact hM _
  · simp only [applyEllipticBC]
    exact hM _

/-- Well-balancing Lemma `\label{lemma:wb_elliptic}` (Existence part):
when $\nu_{x_1} = \Delta t / \Delta x_1$ ($\Delta x_1 \neq 0$) and $\rho_{\mathrm{eq}, i+1},
\rho_{\mathrm{eq}, i-1} \neq 0$, the equilibrium profile $\rho_{\mathrm{eq}}$ solves the
homogeneous discrete elliptic system `discreteEllipticLHS ... ρeq ρeq i = ρeq i`. -/
theorem wb_elliptic_existence
    {ε dt dx akk : ℝ} (hdx : dx ≠ 0) {ρeq : ℤ → ℝ} {i : ℤ}
    (hρ_p1 : ρeq (i + 1) ≠ 0) (hρ_m1 : ρeq (i - 1) ≠ 0) :
    discreteEllipticLHS ε dt dx (dt / dx) akk ρeq ρeq i = ρeq i := by
  rw [discreteEllipticLHS_eq_alpha_form hdx]
  dsimp only
  have hc1 : ρeq (i + 1) * ((ρeq (i + 1 + 1) - ρeq (i + 1 - 1)) / (2 * ρeq (i + 1))) =
      (ρeq (i + 2) - ρeq i) / 2 := by
    have h1 : (i + 1 : ℤ) + 1 = i + 2 := by ring
    have h2 : (i + 1 : ℤ) - 1 = i := by ring
    rw [h1, h2]
    field_simp [hρ_p1]
  have hc2 : ρeq (i - 1) * ((ρeq (i - 1 + 1) - ρeq (i - 1 - 1)) / (2 * ρeq (i - 1))) =
      (ρeq i - ρeq (i - 2)) / 2 := by
    have h1 : (i - 1 : ℤ) + 1 = i := by ring
    have h2 : (i - 1 : ℤ) - 1 = i - 2 := by ring
    rw [h1, h2]
    field_simp [hρ_m1]
  rw [hc1, hc2]
  ring

/-- Helper: difference of `discreteEllipticLHS` on two profiles `d₁`, `d₂` satisfies the homogeneous
five-point stencil identity on the difference `v := d₁ - d₂`. -/
private theorem discreteEllipticLHS_sub_eq_alpha_form
    {ε dt dx akk : ℝ} (hdx : dx ≠ 0) (ρeq d₁ d₂ : ℤ → ℝ) (i : ℤ) :
    discreteEllipticLHS ε dt dx (dt / dx) akk ρeq d₁ i -
        discreteEllipticLHS ε dt dx (dt / dx) akk ρeq d₂ i =
      let α := (dt / dx) ^ 2 * akk ^ 2 / ε ^ 2
      let B : ℤ → ℝ := fun j ↦ (ρeq (j + 1) - ρeq (j - 1)) / (2 * ρeq j)
      let v : ℤ → ℝ := fun j ↦ d₁ j - d₂ j
      (1 + α / 2) * v i -
        (α / 4) * v (i + 2) - (α / 4) * v (i - 2) +
        (α / 2) * (v (i + 1) * B (i + 1)) -
        (α / 2) * (v (i - 1) * B (i - 1)) := by
  have h1 := discreteEllipticLHS_eq_alpha_form (ε := ε) (dt := dt) (akk := akk) hdx ρeq d₁ i
  have h2 := discreteEllipticLHS_eq_alpha_form (ε := ε) (dt := dt) (akk := akk) hdx ρeq d₂ i
  dsimp only at h1 h2 ⊢
  rw [h1, h2]
  ring

/-- Well-balancing Lemma `\label{lemma:wb_elliptic}` (Corrected Uniqueness via discrete $L^\infty$
maximum principle, holding **uniformly across all three `EllipticBCKind`s**):
under $\nu_{x_1} = \Delta t / \Delta x_1$ ($\Delta x_1 \neq 0$), if the row diagonal-dominance
condition $\frac{\alpha}{2} (|B_{i+1}| + |B_{i-1}|) < 1$ holds for every cell $i \in
\{0, \dots, N-1\}$ (where $\alpha = \frac{\nu_{x_1}^2 a_{k,k}^2}{\varepsilon^2}$ and
$B_j = \frac{\rho_{\mathrm{eq}, j+1} - \rho_{\mathrm{eq}, j-1}}{2 \rho_{\mathrm{eq}, j}}$;
in particular this holds automatically whenever $a_{k,k} = 0$, or for small $\Delta t$ / mild
equilibrium gradients), then **any** two boundary-extended solutions
$\rho_1, \rho_2 : \mathrm{Fin}\,N \to \mathbb{R}$ with identical `discreteEllipticLHS` on
$\{0, \dots, N-1\}$ coincide: $\rho_1 = \rho_2$. -/
theorem wb_elliptic_unique_of_strictRowDiagDominant
    (bc : EllipticBCKind) {N : ℕ} (hN : 0 < N)
    {ε dt dx akk : ℝ} (hdx : dx ≠ 0)
    (ρeqGhost ρeq : ℤ → ℝ) (ρ₁ ρ₂ : Fin N → ℝ)
    (hdom : ∀ i : Fin N,
      let α := (dt / dx) ^ 2 * akk ^ 2 / ε ^ 2
      let B : ℤ → ℝ := fun j ↦ (ρeq (j + 1) - ρeq (j - 1)) / (2 * ρeq j)
      (α / 2) * (|B (i + 1)| + |B (i - 1)|) < 1)
    (heq : ∀ i : Fin N,
      discreteEllipticLHS ε dt dx (dt / dx) akk ρeq
        (applyEllipticBC bc hN ρeqGhost ρ₁) i =
      discreteEllipticLHS ε dt dx (dt / dx) akk ρeq
        (applyEllipticBC bc hN ρeqGhost ρ₂) i) :
    ρ₁ = ρ₂ := by
  let α : ℝ := (dt / dx) ^ 2 * akk ^ 2 / ε ^ 2
  let B : ℤ → ℝ := fun j ↦ (ρeq (j + 1) - ρeq (j - 1)) / (2 * ρeq j)
  let d₁ : ℤ → ℝ := applyEllipticBC bc hN ρeqGhost ρ₁
  let d₂ : ℤ → ℝ := applyEllipticBC bc hN ρeqGhost ρ₂
  let v : ℤ → ℝ := fun j ↦ d₁ j - d₂ j
  have hα : 0 ≤ α := div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
  have hne : (Finset.univ : Finset (Fin N)).Nonempty :=
    ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin N))
    (fun i ↦ |ρ₁ i - ρ₂ i|) hne
  let M : ℝ := |ρ₁ i₀ - ρ₂ i₀|
  have hM0 : 0 ≤ M := abs_nonneg _
  have hM_int : ∀ i : Fin N, |ρ₁ i - ρ₂ i| ≤ M := fun i ↦ hi₀ i (Finset.mem_univ i)
  have hM_all : ∀ j : ℤ, |v j| ≤ M := fun j ↦
    abs_sub_applyEllipticBC_le bc hN ρeqGhost ρ₁ ρ₂ hM0 hM_int j
  have hdiff0 : discreteEllipticLHS ε dt dx (dt / dx) akk ρeq d₁ i₀ -
      discreteEllipticLHS ε dt dx (dt / dx) akk ρeq d₂ i₀ = 0 :=
    sub_eq_zero.mpr (heq i₀)
  have hrow := discreteEllipticLHS_sub_eq_alpha_form (ε := ε) (dt := dt) (akk := akk) hdx
    ρeq d₁ d₂ i₀
  dsimp only at hrow
  rw [hdiff0] at hrow
  have hvi₀ : v i₀ = ρ₁ i₀ - ρ₂ i₀ := by
    simp only [v, d₁, d₂, applyEllipticBC_interior]
  have hsolve : (1 + α / 2) * v i₀ =
      (α / 4) * v ((i₀ : ℤ) + 2) + (α / 4) * v ((i₀ : ℤ) - 2) -
        (α / 2) * (v ((i₀ : ℤ) + 1) * B ((i₀ : ℤ) + 1)) +
        (α / 2) * (v ((i₀ : ℤ) - 1) * B ((i₀ : ℤ) - 1)) := by
    linarith [hrow]
  have hlhs_abs : (1 + α / 2) * M = |(1 + α / 2) * v i₀| := by
    rw [abs_mul, abs_of_pos (by linarith : 0 < 1 + α / 2), hvi₀]
  have h1 : |(α / 4) * v ((i₀ : ℤ) + 2)| ≤ (α / 4) * M := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hM_all _) (by positivity)
  have h2 : |(α / 4) * v ((i₀ : ℤ) - 2)| ≤ (α / 4) * M := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hM_all _) (by positivity)
  have h3 : |(α / 2) * (v ((i₀ : ℤ) + 1) * B ((i₀ : ℤ) + 1))| ≤
      (α / 2) * (M * |B ((i₀ : ℤ) + 1)|) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hM_all _) (abs_nonneg _)) (by positivity)
  have h4 : |(α / 2) * (v ((i₀ : ℤ) - 1) * B ((i₀ : ℤ) - 1))| ≤
      (α / 2) * (M * |B ((i₀ : ℤ) - 1)|) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hM_all _) (abs_nonneg _)) (by positivity)
  have hrhs_abs :
      |(1 + α / 2) * v i₀| ≤
        (α / 2 + (α / 2) * (|B ((i₀ : ℤ) + 1)| + |B ((i₀ : ℤ) - 1)|)) * M := by
    rw [hsolve]
    have htri1 :
        |(α / 4) * v ((i₀ : ℤ) + 2) + (α / 4) * v ((i₀ : ℤ) - 2) -
            (α / 2) * (v ((i₀ : ℤ) + 1) * B ((i₀ : ℤ) + 1)) +
            (α / 2) * (v ((i₀ : ℤ) - 1) * B ((i₀ : ℤ) - 1))| ≤
          |(α / 4) * v ((i₀ : ℤ) + 2)| + |(α / 4) * v ((i₀ : ℤ) - 2)| +
            |(α / 2) * (v ((i₀ : ℤ) + 1) * B ((i₀ : ℤ) + 1))| +
            |(α / 2) * (v ((i₀ : ℤ) - 1) * B ((i₀ : ℤ) - 1))| := by
      have ha := abs_add_le
        ((α / 4) * v ((i₀ : ℤ) + 2) + (α / 4) * v ((i₀ : ℤ) - 2) -
          (α / 2) * (v ((i₀ : ℤ) + 1) * B ((i₀ : ℤ) + 1)))
        ((α / 2) * (v ((i₀ : ℤ) - 1) * B ((i₀ : ℤ) - 1)))
      have hb := abs_sub
        ((α / 4) * v ((i₀ : ℤ) + 2) + (α / 4) * v ((i₀ : ℤ) - 2))
        ((α / 2) * (v ((i₀ : ℤ) + 1) * B ((i₀ : ℤ) + 1)))
      have hc := abs_add_le ((α / 4) * v ((i₀ : ℤ) + 2)) ((α / 4) * v ((i₀ : ℤ) - 2))
      linarith
    calc
      |(α / 4) * v ((i₀ : ℤ) + 2) + (α / 4) * v ((i₀ : ℤ) - 2) -
          (α / 2) * (v ((i₀ : ℤ) + 1) * B ((i₀ : ℤ) + 1)) +
          (α / 2) * (v ((i₀ : ℤ) - 1) * B ((i₀ : ℤ) - 1))|
        ≤ |(α / 4) * v ((i₀ : ℤ) + 2)| + |(α / 4) * v ((i₀ : ℤ) - 2)| +
            |(α / 2) * (v ((i₀ : ℤ) + 1) * B ((i₀ : ℤ) + 1))| +
            |(α / 2) * (v ((i₀ : ℤ) - 1) * B ((i₀ : ℤ) - 1))| := htri1
      _ ≤ (α / 4) * M + (α / 4) * M +
            (α / 2) * (M * |B ((i₀ : ℤ) + 1)|) +
            (α / 2) * (M * |B ((i₀ : ℤ) - 1)|) := by linarith [h1, h2, h3, h4]
      _ = (α / 2 + (α / 2) * (|B ((i₀ : ℤ) + 1)| + |B ((i₀ : ℤ) - 1)|)) * M := by ring
  have hcomb : (1 - (α / 2) * (|B ((i₀ : ℤ) + 1)| + |B ((i₀ : ℤ) - 1)|)) * M ≤ 0 := by
    linarith [hlhs_abs, hrhs_abs]
  have hpos_coeff : 0 < 1 - (α / 2) * (|B ((i₀ : ℤ) + 1)| + |B ((i₀ : ℤ) - 1)|) :=
    sub_pos.mpr (hdom i₀)
  have hM_le0 : M ≤ 0 := by
    by_contra hM_pos
    push Not at hM_pos
    linarith [mul_pos hpos_coeff hM_pos]
  have hM_eq0 : M = 0 := le_antisymm hM_le0 hM0
  ext i
  have hi_le : |ρ₁ i - ρ₂ i| ≤ 0 := hM_eq0 ▸ hM_int i
  have hi_abs : |ρ₁ i - ρ₂ i| = 0 := le_antisymm hi_le (abs_nonneg _)
  exact sub_eq_zero.mp (abs_eq_zero.mp hi_abs)

/-- Column-diagonal-dominance ($L^1$ dual maximum principle) uniqueness theorem for **periodic**
boundary conditions: when `ρeq` is `N`-periodic and `∀ j : Fin N, α * |B j| < 1`, any two periodic
solutions with equal `discreteEllipticLHS` coincide. -/
theorem wb_elliptic_unique_periodic_of_strictColDiagDominant
    {N : ℕ} (hN : 0 < N) {ε dt dx akk : ℝ} (hdx : dx ≠ 0)
    (ρeq : ℤ → ℝ) (hper_eq : ∀ j : ℤ, ρeq (j + N) = ρeq j)
    (ρ₁ ρ₂ : Fin N → ℝ)
    (hdom : ∀ j : Fin N,
      let α := (dt / dx) ^ 2 * akk ^ 2 / ε ^ 2
      let B : ℤ → ℝ := fun k ↦ (ρeq (k + 1) - ρeq (k - 1)) / (2 * ρeq k)
      α * |B j| < 1)
    (heq : ∀ i : Fin N,
      discreteEllipticLHS ε dt dx (dt / dx) akk ρeq
        (applyEllipticBC .periodic hN ρeq ρ₁) i =
      discreteEllipticLHS ε dt dx (dt / dx) akk ρeq
        (applyEllipticBC .periodic hN ρeq ρ₂) i) :
    ρ₁ = ρ₂ := by
  let α : ℝ := (dt / dx) ^ 2 * akk ^ 2 / ε ^ 2
  let B : ℤ → ℝ := fun j ↦ (ρeq (j + 1) - ρeq (j - 1)) / (2 * ρeq j)
  let d₁ : ℤ → ℝ := applyEllipticBC .periodic hN ρeq ρ₁
  let d₂ : ℤ → ℝ := applyEllipticBC .periodic hN ρeq ρ₂
  let v : ℤ → ℝ := fun j ↦ d₁ j - d₂ j
  let sgn : ℤ → ℝ := fun j ↦ if 0 ≤ v j then 1 else -1
  have hα : 0 ≤ α := div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
  have hN_pos : (0 : ℤ) < N := Int.natCast_pos.mpr hN
  have hper_v : ∀ j : ℤ, v (j + N) = v j := by
    intro j
    have hm : (j + (N : ℤ)) % (N : ℤ) = j % (N : ℤ) := Int.add_emod_right j N
    simp only [v, d₁, d₂, applyEllipticBC]
    have hidx : ∀ (h1 : (((j + (N : ℤ)) % (N : ℤ)).toNat < N))
        (h2 : (j % (N : ℤ)).toNat < N),
        (⟨((j + (N : ℤ)) % (N : ℤ)).toNat, h1⟩ : Fin N) =
        (⟨(j % (N : ℤ)).toNat, h2⟩ : Fin N) := by
      intro h1 h2
      exact Fin.ext (congrArg Int.toNat hm)
    rw [hidx]
  have hper_B : ∀ j : ℤ, B (j + N) = B j := by
    intro j
    simp only [B]
    have h1 : j + (N : ℤ) + 1 = j + 1 + N := by ring
    have h2 : j + (N : ℤ) - 1 = j - 1 + N := by ring
    rw [h1, h2, hper_eq (j + 1), hper_eq (j - 1), hper_eq j]
  have hshift : ∀ (f : ℤ → ℝ), (∀ j : ℤ, f (j + N) = f j) → ∀ k : ℤ,
      ∑ i : Fin N, f ((i : ℤ) + k) = ∑ i : Fin N, f i := by
    intro f hf k
    have hmod_inv : ∀ j : ℤ, f (j % (N : ℤ)) = f j := by
      intro j
      have hdiv : j = j % (N : ℤ) + (N : ℤ) * (j / (N : ℤ)) := (Int.emod_add_mul_ediv j N).symm
      have hf_mul : ∀ (m : ℤ) (x : ℤ), f (x + (N : ℤ) * m) = f x := by
        intro m
        induction m using Int.induction_on with
        | zero => intro x; simp
        | succ m hm =>
          intro x
          have hx : x + (N : ℤ) * ((m : ℤ) + 1) = (x + (N : ℤ) * m) + N := by ring
          rw [hx, hf, hm]
        | pred m hm =>
          intro x
          have hx : (x + (N : ℤ) * (-(m : ℤ) - 1)) + N = x + (N : ℤ) * (-(m : ℤ)) := by ring
          rw [← hf (x + (N : ℤ) * (-(m : ℤ) - 1)), hx, hm]
      conv_rhs => rw [hdiv, hf_mul]
    let g : Fin N → Fin N := fun i ↦
      ⟨(((i : ℤ) + k) % N).toNat, by
        have hm1 : 0 ≤ ((i : ℤ) + k) % N := Int.emod_nonneg _ hN_pos.ne'
        have hm2 : ((i : ℤ) + k) % N < N := Int.emod_lt_of_pos _ hN_pos
        omega⟩
    have hg_bij : Function.Bijective g := by
      rw [Finite.injective_iff_bijective.symm]
      intro a b hab
      have hab_val : ((((a : ℤ) + k) % N).toNat : ℤ) = ((((b : ℤ) + k) % N).toNat : ℤ) :=
        congrArg (fun x : Fin N ↦ (x.1 : ℤ)) hab
      have ha0 : 0 ≤ ((a : ℤ) + k) % N := Int.emod_nonneg _ hN_pos.ne'
      have hb0 : 0 ≤ ((b : ℤ) + k) % N := Int.emod_nonneg _ hN_pos.ne'
      rw [Int.toNat_of_nonneg ha0, Int.toNat_of_nonneg hb0] at hab_val
      have hdvd : (N : ℤ) ∣ ((a : ℤ) - b) := by
        have h1 := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hab_val
        have h2 : ((a : ℤ) + k) - ((b : ℤ) + k) = (a : ℤ) - b := by ring
        rw [h2] at h1
        exact Int.dvd_of_emod_eq_zero h1
      have ha_lt : (a : ℤ) < N := Int.ofNat_lt.mpr a.isLt
      have hb_lt : (b : ℤ) < N := Int.ofNat_lt.mpr b.isLt
      have ha_nn : (0 : ℤ) ≤ a := Int.natCast_nonneg _
      have hb_nn : (0 : ℤ) ≤ b := Int.natCast_nonneg _
      rcases hdvd with ⟨q, hq⟩
      have hq0 : q = 0 := by
        by_contra hqn
        rcases lt_or_gt_of_ne hqn with hql | hqg
        · have : (N : ℤ) * q ≤ -(N : ℤ) := by nlinarith
          linarith
        · have : (N : ℤ) ≤ (N : ℤ) * q := by nlinarith
          linarith
      rw [hq0, mul_zero] at hq
      exact Fin.ext (by omega)
    have hfg : ∀ i : Fin N, f ((i : ℤ) + k) = f (g i : ℤ) := by
      intro i
      have h0 : 0 ≤ ((i : ℤ) + k) % N := Int.emod_nonneg _ hN_pos.ne'
      have hval : (g i : ℤ) = ((i : ℤ) + k) % N := by
        simp only [g]
        exact Int.toNat_of_nonneg h0
      rw [hval, hmod_inv]
    simp_rw [hfg]
    exact Fintype.sum_bijective g hg_bij _ _ (fun _ ↦ rfl)
  have hsum_row :
      ∑ i : Fin N, sgn i * ((1 + α / 2) * v i -
        (α / 4) * v ((i : ℤ) + 2) - (α / 4) * v ((i : ℤ) - 2) +
        (α / 2) * (v ((i : ℤ) + 1) * B ((i : ℤ) + 1)) -
        (α / 2) * (v ((i : ℤ) - 1) * B ((i : ℤ) - 1))) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hrow := discreteEllipticLHS_sub_eq_alpha_form (ε := ε) (dt := dt) (akk := akk) hdx
      ρeq d₁ d₂ i
    dsimp only at hrow
    have hdiff0 : discreteEllipticLHS ε dt dx (dt / dx) akk ρeq d₁ i -
        discreteEllipticLHS ε dt dx (dt / dx) akk ρeq d₂ i = 0 :=
      sub_eq_zero.mpr (heq i)
    rw [hdiff0] at hrow
    rw [← hrow, mul_zero]
  have hsgn_abs : ∀ j : ℤ, sgn j * v j = |v j| := by
    intro j
    simp only [sgn]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · push Not at h
      rw [neg_one_mul, abs_of_neg h]
  have hsgn_bd : ∀ (i : ℤ) (x : ℝ), sgn i * x ≤ |x| := by
    intro i x
    simp only [sgn]
    split_ifs with h
    · rw [one_mul]; exact le_abs_self x
    · rw [neg_one_mul]; exact neg_le_abs x
  have hmain_le :
      ∑ i : Fin N, (1 + α / 2) * |v i| ≤
        ∑ i : Fin N, ((α / 4) * |v ((i : ℤ) + 2)| + (α / 4) * |v ((i : ℤ) - 2)| +
          (α / 2) * (|v ((i : ℤ) + 1)| * |B ((i : ℤ) + 1)|) +
          (α / 2) * (|v ((i : ℤ) - 1)| * |B ((i : ℤ) - 1)|)) := by
    have hsum_split :
        ∑ i : Fin N, (1 + α / 2) * |v i| =
          ∑ i : Fin N, sgn i * ((α / 4) * v ((i : ℤ) + 2) + (α / 4) * v ((i : ℤ) - 2) -
            (α / 2) * (v ((i : ℤ) + 1) * B ((i : ℤ) + 1)) +
            (α / 2) * (v ((i : ℤ) - 1) * B ((i : ℤ) - 1))) := by
      have hsub0 :
          ∑ i : Fin N, (1 + α / 2) * |v i| -
            ∑ i : Fin N, sgn i * ((α / 4) * v ((i : ℤ) + 2) + (α / 4) * v ((i : ℤ) - 2) -
              (α / 2) * (v ((i : ℤ) + 1) * B ((i : ℤ) + 1)) +
              (α / 2) * (v ((i : ℤ) - 1) * B ((i : ℤ) - 1))) = 0 := by
        rw [← Finset.sum_sub_distrib]
        refine Eq.trans ?_ hsum_row
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hsi := hsgn_abs i
        linear_combination (1 + α / 2) * hsi.symm
      exact sub_eq_zero.mp hsub0
    rw [hsum_split]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have ha : sgn i * ((α / 4) * v ((i : ℤ) + 2)) ≤ (α / 4) * |v ((i : ℤ) + 2)| :=
      (hsgn_bd i _).trans_eq (by rw [abs_mul, abs_of_nonneg (by positivity)])
    have hb : sgn i * ((α / 4) * v ((i : ℤ) - 2)) ≤ (α / 4) * |v ((i : ℤ) - 2)| :=
      (hsgn_bd i _).trans_eq (by rw [abs_mul, abs_of_nonneg (by positivity)])
    have hc : -(sgn i * ((α / 2) * (v ((i : ℤ) + 1) * B ((i : ℤ) + 1)))) ≤
        (α / 2) * (|v ((i : ℤ) + 1)| * |B ((i : ℤ) + 1)|) := by
      have hneg := neg_le_abs (sgn i * ((α / 2) * (v ((i : ℤ) + 1) * B ((i : ℤ) + 1))))
      have hα2 : 0 ≤ α / 2 := by linarith
      have habs : |sgn i * ((α / 2) * (v ((i : ℤ) + 1) * B ((i : ℤ) + 1)))| =
          (α / 2) * (|v ((i : ℤ) + 1)| * |B ((i : ℤ) + 1)|) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hα2]
        have hs1 : |sgn i| = 1 := by
          simp only [sgn]; split_ifs <;> norm_num
        rw [hs1, one_mul]
      linarith
    have hd : sgn i * ((α / 2) * (v ((i : ℤ) - 1) * B ((i : ℤ) - 1))) ≤
        (α / 2) * (|v ((i : ℤ) - 1)| * |B ((i : ℤ) - 1)|) := by
      have habs := le_abs_self (sgn i * ((α / 2) * (v ((i : ℤ) - 1) * B ((i : ℤ) - 1))))
      have hα2 : 0 ≤ α / 2 := by linarith
      have heq1 : |sgn i * ((α / 2) * (v ((i : ℤ) - 1) * B ((i : ℤ) - 1)))| =
          (α / 2) * (|v ((i : ℤ) - 1)| * |B ((i : ℤ) - 1)|) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hα2]
        have hs1 : |sgn i| = 1 := by
          simp only [sgn]; split_ifs <;> norm_num
        rw [hs1, one_mul]
      linarith
    have hexpand :
        sgn i * ((α / 4) * v ((i : ℤ) + 2) + (α / 4) * v ((i : ℤ) - 2) -
          (α / 2) * (v ((i : ℤ) + 1) * B ((i : ℤ) + 1)) +
          (α / 2) * (v ((i : ℤ) - 1) * B ((i : ℤ) - 1))) =
        sgn i * ((α / 4) * v ((i : ℤ) + 2)) + sgn i * ((α / 4) * v ((i : ℤ) - 2)) -
          sgn i * ((α / 2) * (v ((i : ℤ) + 1) * B ((i : ℤ) + 1))) +
          sgn i * ((α / 2) * (v ((i : ℤ) - 1) * B ((i : ℤ) - 1))) := by ring
    rw [hexpand]
    linarith
  have hper_abs_v : ∀ j : ℤ, |v (j + N)| = |v j| := fun j ↦ by rw [hper_v j]
  have hper_vB : ∀ j : ℤ, |v (j + N)| * |B (j + N)| = |v j| * |B j| :=
    fun j ↦ by rw [hper_v j, hper_B j]
  have hs_p2 : ∑ i : Fin N, (α / 4) * |v ((i : ℤ) + 2)| = ∑ i : Fin N, (α / 4) * |v i| := by
    rw [← Finset.mul_sum, hshift (fun j ↦ |v j|) hper_abs_v 2, Finset.mul_sum]
  have hs_m2 : ∑ i : Fin N, (α / 4) * |v ((i : ℤ) - 2)| = ∑ i : Fin N, (α / 4) * |v i| := by
    have hsub : (fun i : Fin N ↦ (α / 4) * |v ((i : ℤ) - 2)|) =
        fun i : Fin N ↦ (α / 4) * |v ((i : ℤ) + (-2))| := by
      ext i; ring_nf
    rw [hsub, ← Finset.mul_sum, hshift (fun j ↦ |v j|) hper_abs_v (-2), Finset.mul_sum]
  have hs_p1 : ∑ i : Fin N, (α / 2) * (|v ((i : ℤ) + 1)| * |B ((i : ℤ) + 1)|) =
      ∑ i : Fin N, (α / 2) * (|v i| * |B i|) := by
    rw [← Finset.mul_sum, hshift (fun j ↦ |v j| * |B j|) hper_vB 1, Finset.mul_sum]
  have hs_m1 : ∑ i : Fin N, (α / 2) * (|v ((i : ℤ) - 1)| * |B ((i : ℤ) - 1)|) =
      ∑ i : Fin N, (α / 2) * (|v i| * |B i|) := by
    have hsub : (fun i : Fin N ↦ (α / 2) * (|v ((i : ℤ) - 1)| * |B ((i : ℤ) - 1)|)) =
        fun i : Fin N ↦ (α / 2) * (|v ((i : ℤ) + (-1))| * |B ((i : ℤ) + (-1))|) := by
      ext i; ring_nf
    rw [hsub, ← Finset.mul_sum, hshift (fun j ↦ |v j| * |B j|) hper_vB (-1), Finset.mul_sum]
  simp_rw [Finset.sum_add_distrib, hs_p2, hs_m2, hs_p1, hs_m1] at hmain_le
  have hsum_nonpos : ∑ i : Fin N, (1 - α * |B i|) * |v i| ≤ 0 := by
    have heq_sum :
        ∑ i : Fin N, (1 - α * |B i|) * |v i| =
          (∑ i : Fin N, (1 + α / 2) * |v i|) -
            ((∑ i : Fin N, (α / 4) * |v i|) + (∑ i : Fin N, (α / 4) * |v i|) +
              (∑ i : Fin N, (α / 2) * (|v i| * |B i|)) +
              (∑ i : Fin N, (α / 2) * (|v i| * |B i|))) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    linarith [heq_sum, hmain_le]
  have hterm_nn : ∀ i ∈ (Finset.univ : Finset (Fin N)), 0 ≤ (1 - α * |B i|) * |v i| :=
    fun i _ ↦ mul_nonneg (sub_nonneg.mpr (hdom i).le) (abs_nonneg _)
  have hsum_eq0 : ∑ i : Fin N, (1 - α * |B i|) * |v i| = 0 :=
    le_antisymm hsum_nonpos (Finset.sum_nonneg hterm_nn)
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum_eq0
  ext i
  have hi0 := hzero i (Finset.mem_univ i)
  rcases mul_eq_zero.mp hi0 with hcoeff | hvi
  · exact absurd (sub_eq_zero.mp hcoeff).symm (hdom i).ne
  · have hvi' := abs_eq_zero.mp hvi
    simp only [v, d₁, d₂, applyEllipticBC_interior] at hvi'
    exact sub_eq_zero.mp hvi'

end WellBalancingAnalysis

end

end Papers.arxiv_2604_11573
