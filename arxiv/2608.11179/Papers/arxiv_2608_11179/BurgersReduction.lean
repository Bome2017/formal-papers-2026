module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fatma Aydogmus, Mustafa Mullahasanoglu,
   "Arithmetic selection rules in dispersionless Hamiltonian systems", arXiv:2608.11179 (v1),
   https://arxiv.org/abs/2608.11179v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_11179.BinomialModel
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp

/-!
# Burgers Equation Reduction, Cole–Hopf Linearization, and Higher Burgers Hierarchy

Formalizes Section 4.2 (`\label{sec:Burgers}`, equations `\eqref{PcompositeBinom}`–
`\eqref{PurePowerLaw}`) of Fatma Aydogmus and Mustafa Mullahasanoglu,
*Arithmetic selection rules in dispersionless Hamiltonian systems* (`arXiv:2608.11179v1`).

## Main declarations

- `Papers.arxiv_2608_11179.binomialComposite_burgers_of_isBinomialHydrodynamic`,
  `Papers.arxiv_2608_11179.shiftedBinomialComposite_burgers_of_isShiftedBinomialHydrodynamic`:
  Closed scalar conservation laws $P_t = (3c P^2 + 4ab P)_x$ (`\eqref{PcompositeBinom}`) and
  $\bar{P}_t = (3c \bar{P}^2 + 4(ab - ck)\bar{P})_x$ for the composite field.
- `Papers.arxiv_2608_11179.inviscidBurgersVar`,
  `Papers.arxiv_2608_11179.IsInviscidBurgers`,
  `Papers.arxiv_2608_11179.isInviscidBurgers_iff_shiftedComposite`: Affine normalization
  $U = -3c\bar{P} - 2(ab - ck)$ transforming the composite scalar law ($c \ne 0$) into the
  inviscid Burgers equation $U_t + (U^2)_x = 0$, together with the $c = 0$ linear advection
  limit.
- `Papers.arxiv_2608_11179.IsViscousCompositeBurgers`,
  `Papers.arxiv_2608_11179.IsViscousBurgers`,
  `Papers.arxiv_2608_11179.IsHeatEquation`,
  `Papers.arxiv_2608_11179.coleHopfComposite`,
  `Papers.arxiv_2608_11179.coleHopf_heat_to_viscousCompositeBurgers`: Viscous Burgers
  regularization (`\eqref{ViscousP}`, `\eqref{ViscousBurgers}`) and Cole–Hopf transformation
  `\eqref{KfromHeat}` mapping positive solutions of the linear heat equation `\eqref{HeatEquation}`
  to solutions of `\eqref{ViscousP}` and `\eqref{ViscousBurgers}`.
- `Papers.arxiv_2608_11179.IsHigherBinomialHydrodynamic`,
  `Papers.arxiv_2608_11179.higherBinomialFlow_commutativity`,
  `Papers.arxiv_2608_11179.generalScalarBurgers_of_isHigherBinomialHydrodynamic`,
  `Papers.arxiv_2608_11179.purePowerBurgers_alpha_of_ab_zero`,
  `Papers.arxiv_2608_11179.purePowerBurgers_beta_of_c_zero`: Higher-order Hamiltonian flows
  $H = I_N$, mutual flow commutativity $\{I_M, I_N\} = 0$, generalized scalar conservation law
  $P_t = [(2N - 1)c P^N + 2N ab P^{N-1}]_x$ (`\eqref{GeneralScalarLaw}`), and pure power-law
  decouplings (`\eqref{PurePowerLaw}`).

## Source correspondence

- `\eqref{PcompositeBinom}`: `binomialComposite_burgers_of_isBinomialHydrodynamic`
- Line 419 ($U_t + (U^2)_x = 0$): `inviscidBurgersVar`, `IsInviscidBurgers`,
  `isInviscidBurgers_iff_shiftedComposite`
- `\eqref{ViscousP}`–`\eqref{HeatEquation}`: `IsViscousCompositeBurgers`, `IsViscousBurgers`,
  `IsHeatEquation`, `coleHopfComposite`, `coleHopf_heat_to_viscousCompositeBurgers`
- `\eqref{HigherHamiltonian}`–`\eqref{HigherFlowCommutativity}`: `IsHigherBinomialHydrodynamic`,
  `isHydrodynamicSystem_higherBinomial_iff`, `higherBinomialFlow_commutativity`
- `\eqref{GeneralScalarLaw}`, `\eqref{PurePowerLaw}`:
  `generalScalarBurgers_of_isHigherBinomialHydrodynamic`,
  `purePowerBurgers_alpha_of_ab_zero`, `purePowerBurgers_beta_of_c_zero`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_11179

open MeasureTheory intervalIntegral

/-! ### 1. Composite Scalar Conservation Law and Inviscid Burgers Reduction -/

private lemma contDiff_dx2_slice_burgers {φ : ℝ → ℝ → ℝ}
    (hφ : ContDiff ℝ 2 (Function.uncurry φ)) (t : ℝ) :
    ContDiff ℝ 1 (fun x ↦ dx2 φ x t) := by
  have h1 : (fun x ↦ dx2 φ x t) = fun x ↦ fderiv ℝ (Function.uncurry φ) (x, t) (1, 0) := by
    ext x
    have hfg := (hφ.differentiable two_ne_zero (x, t)).hasFDerivAt
    have hd : HasDerivAt (Function.uncurry φ ∘ fun z ↦ (z, t))
        (fderiv ℝ (Function.uncurry φ) (x, t) (1, 0)) x :=
      hfg.comp_hasDerivAt x ((hasDerivAt_id' x).prodMk (hasDerivAt_const x t))
    rw [dx2_def]
    exact hd.deriv
  rw [h1]
  exact ((hφ.fderiv_right (m := 1) (by decide)).comp
    (contDiff_id.prodMk contDiff_const)).clm_apply contDiff_const

private lemma contDiff_dx3_slice_burgers {φ : ℝ → ℝ → ℝ}
    (hφ : ContDiff ℝ 3 (Function.uncurry φ)) (t : ℝ) :
    ContDiff ℝ 1 (fun x ↦ dx (fun y ↦ dx2 φ y t) x) := by
  have hslice : ContDiff ℝ 3 (fun x ↦ φ x t) := hφ.comp (contDiff_id.prodMk contDiff_const)
  have h2 : ContDiff ℝ 2 (fun x ↦ dx2 φ x t) := by
    have heq : (fun x ↦ dx2 φ x t) = fun x ↦ fderiv ℝ (fun y ↦ φ y t) x 1 := by
      ext x
      have hf := (hslice.differentiable (by decide) x).hasFDerivAt
      rw [dx2_def]
      exact (hf.comp_hasDerivAt x (hasDerivAt_id' x)).deriv
    rw [heq]
    exact (hslice.fderiv_right (m := 2) (by decide)).clm_apply contDiff_const
  have h1 : (fun x ↦ dx (fun y ↦ dx2 φ y t) x) =
      fun x ↦ fderiv ℝ (fun y ↦ dx2 φ y t) x 1 := by
    ext x
    have hf := (h2.differentiable two_ne_zero x).hasFDerivAt
    rw [dx_def]
    exact (hf.comp_hasDerivAt x (hasDerivAt_id' x)).deriv
  rw [h1]
  exact (h2.fderiv_right (m := 1) (by decide)).clm_apply contDiff_const

/-- Closed scalar conservation law for the shifted composite field
$\bar{P}(x, t) = cuv + au + bv + k$:
$\bar{P}_t = \big(3c\bar{P}^2 + 4(ab - ck)\bar{P}\big)_x$. -/
theorem shiftedBinomialComposite_burgers_of_isShiftedBinomialHydrodynamic {a b c k : ℝ}
    {u v : ℝ → ℝ → ℝ} (hu : ContDiff ℝ 2 (Function.uncurry u))
    (hv : ContDiff ℝ 2 (Function.uncurry v))
    (hhydro : IsShiftedBinomialHydrodynamic a b c k u v) (x t : ℝ) :
    let Pbar : ℝ → ℝ → ℝ := fun y s ↦ shiftedBinomialVar a b c k (u y s) (v y s)
    dt Pbar x t =
      dx (fun y ↦ 3 * c * Pbar y t ^ 2 + 4 * (a * b - c * k) * Pbar y t) x := by
  intro Pbar
  have hflux := shiftedBinomialChargeDensity_dt_flux hu hv hhydro 1 x t
  simp only [Nat.cast_one, Nat.sub_self, pow_zero, mul_one, one_mul] at hflux
  rw [hflux, dx_def, dx_def]
  congr 1
  ext y
  rw [shiftedBinomialConservationFlux_def]
  norm_num
  ring

/-- **Composite scalar Burgers law `\eqref{PcompositeBinom}`**: along any $C^2$ solution of the
binomial hydrodynamic system `\eqref{binomequations}`, $P = cuv + au + bv$ satisfies
$P_t = (3c P^2 + 4ab P)_x$. -/
theorem binomialComposite_burgers_of_isBinomialHydrodynamic {a b c : ℝ}
    {u v : ℝ → ℝ → ℝ} (hu : ContDiff ℝ 2 (Function.uncurry u))
    (hv : ContDiff ℝ 2 (Function.uncurry v))
    (hhydro : IsBinomialHydrodynamic a b c u v) (x t : ℝ) :
    let P : ℝ → ℝ → ℝ := fun y s ↦ binomialVar a b c (u y s) (v y s)
    dt P x t = dx (fun y ↦ 3 * c * P y t ^ 2 + 4 * a * b * P y t) x := by
  have hshifted : IsShiftedBinomialHydrodynamic a b c 0 u v := by
    simpa [isBinomialHydrodynamic_iff, isShiftedBinomialHydrodynamic_iff] using hhydro
  have h := shiftedBinomialComposite_burgers_of_isShiftedBinomialHydrodynamic hu hv hshifted x t
  simpa [shiftedBinomialVar_zero, mul_assoc] using h

/-- Inviscid Burgers variable $U = -3c\bar{P} - 2(ab - ck)$ (line 417). -/
def inviscidBurgersVar (a b c k Pbar : ℝ) : ℝ :=
  -3 * c * Pbar - 2 * (a * b - c * k)

/-- Definitional unfolding of `inviscidBurgersVar`. -/
theorem inviscidBurgersVar_def (a b c k Pbar : ℝ) :
    inviscidBurgersVar a b c k Pbar = -3 * c * Pbar - 2 * (a * b - c * k) := by
  unfold inviscidBurgersVar; rfl

/-- Inviscid Burgers equation $U_t + (U^2)_x = 0$ (line 419). -/
def IsInviscidBurgers (U : ℝ → ℝ → ℝ) : Prop :=
  ∀ x t : ℝ, dt U x t + dx (fun y ↦ U y t ^ 2) x = 0

/-- Definitional unfolding of `IsInviscidBurgers`. -/
theorem isInviscidBurgers_iff (U : ℝ → ℝ → ℝ) :
    IsInviscidBurgers U ↔ ∀ x t : ℝ, dt U x t + dx (fun y ↦ U y t ^ 2) x = 0 := Iff.rfl

/-- **Inviscid Burgers reduction (line 419)**: for $c \ne 0$, $U = -3c\bar{P} - 2(ab - ck)$
satisfies $U_t + (U^2)_x = 0$ if and only if
$\bar{P}_t = \big(3c\bar{P}^2 + 4(ab - ck)\bar{P}\big)_x$. -/
theorem isInviscidBurgers_iff_shiftedComposite {a b c k : ℝ} (hc : c ≠ 0)
    {Pbar : ℝ → ℝ → ℝ} (hP : ContDiff ℝ 1 (Function.uncurry Pbar)) :
    IsInviscidBurgers (fun x t ↦ inviscidBurgersVar a b c k (Pbar x t)) ↔
      ∀ x t : ℝ, dt Pbar x t =
        dx (fun y ↦ 3 * c * Pbar y t ^ 2 + 4 * (a * b - c * k) * Pbar y t) x := by
  have h3c : -3 * c ≠ 0 := by
    intro h0; exact hc (by linarith)
  refine forall₂_congr fun x t ↦ ?_
  have hPt : HasDerivAt (fun s ↦ Pbar x s) (dt Pbar x t) t :=
    ((hP.comp (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero t).hasDerivAt
  have hUt : dt (fun y s ↦ inviscidBurgersVar a b c k (Pbar y s)) x t =
      -3 * c * dt Pbar x t := by
    rw [dt_def]
    have h0 := HasDerivAt.add_const (-2 * (a * b - c * k)) (hPt.const_mul (-3 * c))
    rw [← h0.deriv]
    congr 1
    ext s
    rw [inviscidBurgersVar_def]
    ring
  have hPx_cd : ContDiff ℝ 1 (fun y ↦ Pbar y t) :=
    hP.comp (contDiff_id.prodMk (contDiff_const (c := t)))
  have hPx : HasDerivAt (fun y ↦ Pbar y t) (dx (fun y ↦ Pbar y t) x) x :=
    (hPx_cd.differentiable one_ne_zero x).hasDerivAt
  have hU2x : dx (fun y ↦ inviscidBurgersVar a b c k (Pbar y t) ^ 2) x =
      3 * c * dx (fun y ↦ 3 * c * Pbar y t ^ 2 + 4 * (a * b - c * k) * Pbar y t) x := by
    have hdU : HasDerivAt (fun y ↦ inviscidBurgersVar a b c k (Pbar y t))
        (-3 * c * dx (fun y ↦ Pbar y t) x) x := by
      have h0 := HasDerivAt.add_const (-2 * (a * b - c * k)) (hPx.const_mul (-3 * c))
      convert h0 using 1
      ext y
      rw [inviscidBurgersVar_def]
      ring
    have hdU2 : HasDerivAt (fun y ↦ inviscidBurgersVar a b c k (Pbar y t) ^ 2)
        (2 * inviscidBurgersVar a b c k (Pbar x t) ^ 1 * (-3 * c * dx (fun y ↦ Pbar y t) x)) x :=
      hdU.pow 2
    have hdF : HasDerivAt (fun y ↦ 3 * c * Pbar y t ^ 2 + 4 * (a * b - c * k) * Pbar y t)
        (3 * c * (2 * Pbar x t ^ 1 * dx (fun y ↦ Pbar y t) x) +
          4 * (a * b - c * k) * dx (fun y ↦ Pbar y t) x) x :=
      ((hPx.pow 2).const_mul (3 * c)).add (hPx.const_mul (4 * (a * b - c * k)))
    rw [dx_def, dx_def, hdU2.deriv, hdF.deriv, inviscidBurgersVar_def, pow_one, pow_one]
    ring
  rw [hUt, hU2x]
  constructor
  · intro h
    apply mul_left_cancel₀ h3c
    linarith
  · intro h
    rw [h]
    ring

/-- **Linear advection degeneration at $c = 0$ (line 423)**: when $c = 0$, the composite
evolution reduces to the linear advection equation $\bar{P}_t = 4ab \bar{P}_x$. -/
theorem shiftedComposite_linear_advection_of_c_zero {a b k : ℝ} {u v : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) (hv : ContDiff ℝ 2 (Function.uncurry v))
    (hhydro : IsShiftedBinomialHydrodynamic a b 0 k u v) (x t : ℝ) :
    let Pbar : ℝ → ℝ → ℝ := fun y s ↦ shiftedBinomialVar a b 0 k (u y s) (v y s)
    dt Pbar x t = 4 * a * b * dx (fun y ↦ Pbar y t) x := by
  intro Pbar
  have h := shiftedBinomialComposite_burgers_of_isShiftedBinomialHydrodynamic hu hv hhydro x t
  simp only [mul_zero, zero_mul, sub_zero, zero_add] at h
  rw [h, dx_def, dx_def]
  have hP_x : ContDiff ℝ 1 (fun y ↦ Pbar y t) :=
    (contDiff_shiftedBinomialVar a b 0 k).comp
      (((hu.of_le one_le_two).comp (contDiff_id.prodMk (contDiff_const (c := t)))).prodMk
        ((hv.of_le one_le_two).comp (contDiff_id.prodMk (contDiff_const (c := t)))))
  have hd := ((hP_x.differentiable one_ne_zero x).hasDerivAt.const_mul (4 * (a * b))).deriv
  rw [hd]
  ring

/-! ### 2. Viscous Burgers Regularization and Cole–Hopf Linearization -/

/-- Viscous composite conservation law `\eqref{ViscousP}`:
$\bar{P}_t = \partial_x\big(3c\bar{P}^2 + 4(ab - ck)\bar{P}\big) + \nu \bar{P}_{xx}$. -/
def IsViscousCompositeBurgers (a b c k ν : ℝ) (Pbar : ℝ → ℝ → ℝ) : Prop :=
  ∀ x t : ℝ,
    dt Pbar x t =
      dx (fun y ↦ 3 * c * Pbar y t ^ 2 + 4 * (a * b - c * k) * Pbar y t) x +
        ν * dx (fun y ↦ dx2 Pbar y t) x

/-- Definitional unfolding of `IsViscousCompositeBurgers`. -/
theorem isViscousCompositeBurgers_iff (a b c k ν : ℝ) (Pbar : ℝ → ℝ → ℝ) :
    IsViscousCompositeBurgers a b c k ν Pbar ↔
      ∀ x t : ℝ,
        dt Pbar x t =
          dx (fun y ↦ 3 * c * Pbar y t ^ 2 + 4 * (a * b - c * k) * Pbar y t) x +
            ν * dx (fun y ↦ dx2 Pbar y t) x :=
  Iff.rfl

/-- Viscous Burgers equation `\eqref{ViscousBurgers}`: $U_t + (U^2)_x = \nu U_{xx}$. -/
def IsViscousBurgers (ν : ℝ) (U : ℝ → ℝ → ℝ) : Prop :=
  ∀ x t : ℝ, dt U x t + dx (fun y ↦ U y t ^ 2) x = ν * dx (fun y ↦ dx2 U y t) x

/-- Definitional unfolding of `IsViscousBurgers`. -/
theorem isViscousBurgers_iff (ν : ℝ) (U : ℝ → ℝ → ℝ) :
    IsViscousBurgers ν U ↔
      ∀ x t : ℝ, dt U x t + dx (fun y ↦ U y t ^ 2) x = ν * dx (fun y ↦ dx2 U y t) x :=
  Iff.rfl

/-- Linear heat equation `\eqref{HeatEquation}`: $\phi_t = \nu \phi_{xx}$. -/
def IsHeatEquation (ν : ℝ) (φ : ℝ → ℝ → ℝ) : Prop :=
  ∀ x t : ℝ, dt φ x t = ν * dx (fun y ↦ dx2 φ y t) x

/-- Definitional unfolding of `IsHeatEquation`. -/
theorem isHeatEquation_iff (ν : ℝ) (φ : ℝ → ℝ → ℝ) :
    IsHeatEquation ν φ ↔ ∀ x t : ℝ, dt φ x t = ν * dx (fun y ↦ dx2 φ y t) x :=
  Iff.rfl

/-- **Viscous Burgers equivalence (`\eqref{ViscousP}` ↔ `\eqref{ViscousBurgers}`)**: for $c \ne 0$
and $C^2$ $\bar{P}$, $U = -3c\bar{P} - 2(ab - ck)$ solves $U_t + (U^2)_x = \nu U_{xx}$ if and only
if $\bar{P}$ solves `\eqref{ViscousP}`. -/
theorem isViscousBurgers_iff_isViscousCompositeBurgers {a b c k ν : ℝ} (hc : c ≠ 0)
    {Pbar : ℝ → ℝ → ℝ} (hP : ContDiff ℝ 2 (Function.uncurry Pbar)) :
    IsViscousBurgers ν (fun x t ↦ inviscidBurgersVar a b c k (Pbar x t)) ↔
      IsViscousCompositeBurgers a b c k ν Pbar := by
  have h3c : -3 * c ≠ 0 := by intro h0; exact hc (by linarith)
  refine forall₂_congr fun x t ↦ ?_
  have hPt : HasDerivAt (fun s ↦ Pbar x s) (dt Pbar x t) t :=
    (((hP.of_le one_le_two).comp ((contDiff_const (c := x)).prodMk contDiff_id)).differentiable
      one_ne_zero t).hasDerivAt
  have hUt : dt (fun y s ↦ inviscidBurgersVar a b c k (Pbar y s)) x t =
      -3 * c * dt Pbar x t := by
    rw [dt_def]
    have h0 := HasDerivAt.add_const (-2 * (a * b - c * k)) (hPt.const_mul (-3 * c))
    rw [← h0.deriv]
    congr 1
    ext s
    rw [inviscidBurgersVar_def]
    ring
  have hPx_cd : ContDiff ℝ 1 (fun y ↦ Pbar y t) :=
    (hP.of_le one_le_two).comp (contDiff_id.prodMk (contDiff_const (c := t)))
  have hPx : HasDerivAt (fun y ↦ Pbar y t) (dx (fun y ↦ Pbar y t) x) x :=
    (hPx_cd.differentiable one_ne_zero x).hasDerivAt
  have hU2x : dx (fun y ↦ inviscidBurgersVar a b c k (Pbar y t) ^ 2) x =
      3 * c * dx (fun y ↦ 3 * c * Pbar y t ^ 2 + 4 * (a * b - c * k) * Pbar y t) x := by
    have hdU : HasDerivAt (fun y ↦ inviscidBurgersVar a b c k (Pbar y t))
        (-3 * c * dx (fun y ↦ Pbar y t) x) x := by
      have h0 := HasDerivAt.add_const (-2 * (a * b - c * k)) (hPx.const_mul (-3 * c))
      convert h0 using 1
      ext y
      rw [inviscidBurgersVar_def]
      ring
    have hdU2 : HasDerivAt (fun y ↦ inviscidBurgersVar a b c k (Pbar y t) ^ 2)
        (2 * inviscidBurgersVar a b c k (Pbar x t) ^ 1 * (-3 * c * dx (fun y ↦ Pbar y t) x)) x :=
      hdU.pow 2
    have hdF : HasDerivAt (fun y ↦ 3 * c * Pbar y t ^ 2 + 4 * (a * b - c * k) * Pbar y t)
        (3 * c * (2 * Pbar x t ^ 1 * dx (fun y ↦ Pbar y t) x) +
          4 * (a * b - c * k) * dx (fun y ↦ Pbar y t) x) x :=
      ((hPx.pow 2).const_mul (3 * c)).add (hPx.const_mul (4 * (a * b - c * k)))
    rw [dx_def, dx_def, hdU2.deriv, hdF.deriv, inviscidBurgersVar_def, pow_one, pow_one]
    ring
  have hUx_eq : (fun y ↦ dx2 (fun z s ↦ inviscidBurgersVar a b c k (Pbar z s)) y t) =
      fun y ↦ -3 * c * dx2 Pbar y t := by
    ext y
    have hPy : HasDerivAt (fun z ↦ Pbar z t) (dx2 Pbar y t) y :=
      (hPx_cd.differentiable one_ne_zero y).hasDerivAt
    rw [dx2_def]
    have h0 := HasDerivAt.add_const (-2 * (a * b - c * k)) (hPy.const_mul (-3 * c))
    rw [← h0.deriv]
    congr 1
    ext z
    rw [inviscidBurgersVar_def]
    ring
  have hUxx : dx (fun y ↦ dx2 (fun z s ↦ inviscidBurgersVar a b c k (Pbar z s)) y t) x =
      -3 * c * dx (fun y ↦ dx2 Pbar y t) x := by
    rw [hUx_eq, dx_def]
    have hcd : ContDiff ℝ 1 (fun y ↦ dx2 Pbar y t) := contDiff_dx2_slice_burgers hP t
    exact ((hcd.differentiable one_ne_zero x).hasDerivAt.const_mul (-3 * c)).deriv
  rw [hUt, hU2x, hUxx]
  constructor
  · intro h
    apply mul_left_cancel₀ h3c
    linarith
  · intro h
    rw [h]
    ring

/-- Cole–Hopf composite field `\eqref{KfromHeat}`:
$\bar{P} = \frac{1}{3c}\left(\nu \frac{\phi_x}{\phi} - 2(ab - ck)\right)$. -/
noncomputable def coleHopfComposite (a b c k ν : ℝ) (φ : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  (1 / (3 * c)) * (ν * (dx2 φ x t / φ x t) - 2 * (a * b - c * k))

/-- Standard Cole–Hopf Burgers field $U = -\nu \frac{\phi_x}{\phi}$. -/
noncomputable def coleHopfBurgers (ν : ℝ) (φ : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  -ν * (dx2 φ x t / φ x t)

/-- Identity
`inviscidBurgersVar a b c k (coleHopfComposite a b c k ν φ x t) = coleHopfBurgers ν φ x t`
when $c \ne 0$. -/
theorem inviscidBurgersVar_coleHopfComposite {a b c k ν : ℝ} (hc : c ≠ 0)
    (φ : ℝ → ℝ → ℝ) (x t : ℝ) :
    inviscidBurgersVar a b c k (coleHopfComposite a b c k ν φ x t) = coleHopfBurgers ν φ x t := by
  unfold inviscidBurgersVar coleHopfComposite coleHopfBurgers
  field_simp [hc]
  ring

/-- **Cole–Hopf theorem for Burgers equation**: if $\phi : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$
is a $C^3$ non-vanishing solution of the linear heat equation $\phi_t = \nu \phi_{xx}$
(`\eqref{HeatEquation}`), then $U = -\nu \phi_x / \phi$ solves the viscous Burgers equation
$U_t + (U^2)_x = \nu U_{xx}$ (`\eqref{ViscousBurgers}`). -/
theorem coleHopf_heat_to_viscousBurgers {ν : ℝ} {φ : ℝ → ℝ → ℝ}
    (hφ : ContDiff ℝ 3 (Function.uncurry φ)) (hφ_ne : ∀ x t : ℝ, φ x t ≠ 0)
    (hheat : IsHeatEquation ν φ) :
    IsViscousBurgers ν (coleHopfBurgers ν φ) := by
  intro x t
  have hφ2 : ContDiff ℝ 2 (Function.uncurry φ) := hφ.of_le (by decide)
  have hφ1 : ContDiff ℝ 1 (Function.uncurry φ) := hφ.of_le (by decide)
  have hφx_cd : ContDiff ℝ 2 (fun y ↦ φ y t) := hφ2.comp (contDiff_id.prodMk contDiff_const)
  have hφxx_cd : ContDiff ℝ 1 (fun y ↦ dx2 φ y t) := contDiff_dx2_slice_burgers hφ2 t
  have hφxxx_cd : ContDiff ℝ 1 (fun y ↦ dx (fun z ↦ dx2 φ z t) y) :=
    contDiff_dx3_slice_burgers hφ t
  let f0 := φ x t
  let f1 := dx2 φ x t
  let f2 := dx (fun y ↦ dx2 φ y t) x
  let f3 := dx (fun y ↦ dx (fun z ↦ dx2 φ z t) y) x
  have hf0 : f0 ≠ 0 := hφ_ne x t
  have hd_φt : HasDerivAt (fun s ↦ φ x s) (ν * f2) t := by
    have h0 : HasDerivAt (fun s ↦ φ x s) (deriv (fun s ↦ φ x s) t) t :=
      ((hφ1.comp ((contDiff_const (c := x)).prodMk contDiff_id)).differentiable
        one_ne_zero t).hasDerivAt
    have heq : deriv (fun s ↦ φ x s) t = dt φ x t := rfl
    rw [heq, hheat x t] at h0
    exact h0
  have hd_φxt : HasDerivAt (fun s ↦ dx2 φ x s) (ν * f3) t := by
    have hdx2_cd : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ dx2 φ p.1 p.2) := by
      have h1 : (fun p : ℝ × ℝ ↦ dx2 φ p.1 p.2) =
          fun p ↦ fderiv ℝ (Function.uncurry φ) p (1, 0) := by
        ext ⟨y, s⟩
        have hf := (hφ.differentiable (by decide) (y, s)).hasFDerivAt
        have hpair : HasDerivAt (fun z : ℝ ↦ (z, s)) ((1 : ℝ), (0 : ℝ)) y :=
          (hasDerivAt_id' y).prodMk (hasDerivAt_const y s)
        rw [dx2_def]
        exact (hf.comp_hasDerivAt y hpair).deriv
      rw [h1]
      exact (hφ.fderiv_right (m := 2) (by decide)).clm_apply contDiff_const
    have h0 : HasDerivAt (fun s ↦ dx2 φ x s) (deriv (fun s ↦ dx2 φ x s) t) t :=
      (((hdx2_cd.of_le one_le_two).comp
        ((contDiff_const (c := x)).prodMk contDiff_id)).differentiable one_ne_zero t).hasDerivAt
    have hcomm : deriv (fun s ↦ dx2 φ x s) t = dx (fun y ↦ dt φ y t) x :=
      dt_dx2_eq_dx_dt hφ2 x t
    have hheat_x : dx (fun y ↦ dt φ y t) x = ν * f3 := by
      have hfun : (fun y ↦ dt φ y t) = fun y ↦ ν * dx (fun z ↦ dx2 φ z t) y :=
        funext fun y ↦ hheat y t
      rw [hfun, dx_def]
      exact ((hφxxx_cd.differentiable one_ne_zero x).hasDerivAt.const_mul ν).deriv
    rw [hcomm, hheat_x] at h0
    exact h0
  have hUt : dt (coleHopfBurgers ν φ) x t = -ν * ((ν * f3 * f0 - f1 * (ν * f2)) / f0 ^ 2) := by
    rw [dt_def]
    exact ((hd_φxt.div hd_φt hf0).const_mul (-ν)).deriv
  have hUx_fun : ∀ y, dx2 (coleHopfBurgers ν φ) y t =
      -ν * ((dx (fun z ↦ dx2 φ z t) y * φ y t - dx2 φ y t ^ 2) / φ y t ^ 2) := by
    intro y
    have hy0 : φ y t ≠ 0 := hφ_ne y t
    have hd1 : HasDerivAt (fun z ↦ dx2 φ z t) (dx (fun z ↦ dx2 φ z t) y) y :=
      (hφxx_cd.differentiable one_ne_zero y).hasDerivAt
    have hd0 : HasDerivAt (fun z ↦ φ z t) (dx2 φ y t) y :=
      ((hφx_cd.of_le one_le_two).differentiable one_ne_zero y).hasDerivAt
    rw [dx2_def]
    have hq := ((hd1.div hd0 hy0).const_mul (-ν)).deriv
    convert hq using 2
    · ext z; unfold coleHopfBurgers; simp only [Pi.div_apply]
    · ring
  have hUxx : dx (fun y ↦ dx2 (coleHopfBurgers ν φ) y t) x =
      -ν * (((f3 * f0 + f2 * f1 - 2 * f1 * f2) * f0 ^ 2 -
        (f2 * f0 - f1 ^ 2) * (2 * f0 ^ 1 * f1)) / (f0 ^ 2) ^ 2) := by
    have hfun : (fun y ↦ dx2 (coleHopfBurgers ν φ) y t) =
        fun y ↦ -ν * ((dx (fun z ↦ dx2 φ z t) y * φ y t - dx2 φ y t ^ 2) / φ y t ^ 2) :=
      funext hUx_fun
    rw [hfun, dx_def]
    have hd3 : HasDerivAt (fun y ↦ dx (fun z ↦ dx2 φ z t) y) f3 x :=
      (hφxxx_cd.differentiable one_ne_zero x).hasDerivAt
    have hd2 : HasDerivAt (fun y ↦ dx2 φ y t) f2 x :=
      (hφxx_cd.differentiable one_ne_zero x).hasDerivAt
    have hd1 : HasDerivAt (fun y ↦ φ y t) f1 x :=
      ((hφx_cd.of_le one_le_two).differentiable one_ne_zero x).hasDerivAt
    have hnum : HasDerivAt (fun y ↦ dx (fun z ↦ dx2 φ z t) y * φ y t - dx2 φ y t ^ 2)
        (f3 * f0 + f2 * f1 - 2 * f1 * f2) x := by
      have h0 := (hd3.mul hd1).sub (hd2.pow 2)
      convert h0 using 1
      dsimp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, f0, f1, f2, f3]
      ring
    have hden : HasDerivAt (fun y ↦ φ y t ^ 2) (2 * f0 ^ 1 * f1) x := hd1.pow 2
    have hquot := ((hnum.div hden (pow_ne_zero 2 hf0)).const_mul (-ν)).deriv
    exact hquot
  have hU2x : dx (fun y ↦ coleHopfBurgers ν φ y t ^ 2) x =
      2 * coleHopfBurgers ν φ x t ^ 1 *
        (-ν * ((f2 * f0 - f1 ^ 2) / f0 ^ 2)) := by
    have hdU : HasDerivAt (fun y ↦ coleHopfBurgers ν φ y t)
        (dx2 (coleHopfBurgers ν φ) x t) x := by
      have hcdU : ContDiff ℝ 1 (fun y ↦ coleHopfBurgers ν φ y t) :=
        contDiff_const.mul (hφxx_cd.div (hφx_cd.of_le one_le_two) fun y ↦ hφ_ne y t)
      exact (hcdU.differentiable one_ne_zero x).hasDerivAt
    have hp : deriv (fun y ↦ coleHopfBurgers ν φ y t ^ 2) x =
        2 * coleHopfBurgers ν φ x t ^ 1 * dx2 (coleHopfBurgers ν φ) x t := by
      have hpow : (fun y ↦ coleHopfBurgers ν φ y t ^ 2) =
          (fun y ↦ coleHopfBurgers ν φ y t) ^ 2 := rfl
      rw [hpow, (hdU.pow 2).deriv]
      norm_num
    rw [dx_def, hp, hUx_fun x]
  rw [hUt, hU2x, hUxx]
  unfold coleHopfBurgers
  dsimp only [f0, f1, f2, f3]
  field_simp [hf0]
  ring

/-- **Cole–Hopf linearization of `\eqref{ViscousP}` (`\eqref{KfromHeat}` →
`\eqref{HeatEquation}`)**:
for $c \ne 0$, if $\phi$ is a $C^3$ non-vanishing solution of the heat equation
$\phi_t = \nu \phi_{xx}$, then $\bar{P} = \frac{1}{3c}\left(\nu \frac{\phi_x}{\phi} -
2(ab - ck)\right)$ solves `\eqref{ViscousP}`. -/
theorem coleHopf_heat_to_viscousCompositeBurgers {a b c k ν : ℝ} (hc : c ≠ 0)
    {φ : ℝ → ℝ → ℝ} (hφ : ContDiff ℝ 3 (Function.uncurry φ))
    (hφ_ne : ∀ x t : ℝ, φ x t ≠ 0) (hheat : IsHeatEquation ν φ) :
    IsViscousCompositeBurgers a b c k ν (coleHopfComposite a b c k ν φ) := by
  have hP_cd : ContDiff ℝ 2 (Function.uncurry (coleHopfComposite a b c k ν φ)) := by
    have hφ2 : ContDiff ℝ 2 (Function.uncurry φ) := hφ.of_le (by decide)
    have hdx2_cd : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ dx2 φ p.1 p.2) := by
      have h1 : (fun p : ℝ × ℝ ↦ dx2 φ p.1 p.2) =
          fun p ↦ fderiv ℝ (Function.uncurry φ) p (1, 0) := by
        ext ⟨y, s⟩
        have hf := (hφ.differentiable (by decide) (y, s)).hasFDerivAt
        have hpair : HasDerivAt (fun z : ℝ ↦ (z, s)) ((1 : ℝ), (0 : ℝ)) y :=
          (hasDerivAt_id' y).prodMk (hasDerivAt_const y s)
        rw [dx2_def]
        exact (hf.comp_hasDerivAt y hpair).deriv
      rw [h1]
      exact (hφ.fderiv_right (m := 2) (by decide)).clm_apply contDiff_const
    unfold coleHopfComposite
    exact contDiff_const.mul ((contDiff_const.mul (hdx2_cd.div hφ2 fun p ↦ hφ_ne p.1 p.2)).sub
      contDiff_const)
  rw [← isViscousBurgers_iff_isViscousCompositeBurgers hc hP_cd]
  have hU_eq : (fun x t ↦ inviscidBurgersVar a b c k (coleHopfComposite a b c k ν φ x t)) =
      coleHopfBurgers ν φ := by
    ext x t; exact inviscidBurgersVar_coleHopfComposite hc φ x t
  rw [hU_eq]
  exact coleHopf_heat_to_viscousBurgers hφ hφ_ne hheat

/-! ### 3. Higher-Order Hamiltonian Flows and Generalized Burgers Hierarchy -/

/-- Two-field hydrodynamic flow `\eqref{HigherTwoFieldFlow}` generated by $H = I_N = \int P^N dx$:
$u_t = N [P^{N-1}(cu + b)]_x$, $v_t = N [P^{N-1}(cv + a)]_x$. -/
def IsHigherBinomialHydrodynamic (a b c : ℝ) (N : ℕ) (u v : ℝ → ℝ → ℝ) : Prop :=
  ∀ x t : ℝ,
    dt u x t = dx (fun y ↦ (N : ℝ) *
      (binomialVar a b c (u y t) (v y t) ^ (N - 1) * (c * u y t + b))) x ∧
    dt v x t = dx (fun y ↦ (N : ℝ) *
      (binomialVar a b c (u y t) (v y t) ^ (N - 1) * (c * v y t + a))) x

/-- Definitional unfolding of `IsHigherBinomialHydrodynamic`. -/
theorem isHigherBinomialHydrodynamic_iff (a b c : ℝ) (N : ℕ) (u v : ℝ → ℝ → ℝ) :
    IsHigherBinomialHydrodynamic a b c N u v ↔
      ∀ x t : ℝ,
        dt u x t = dx (fun y ↦ (N : ℝ) *
          (binomialVar a b c (u y t) (v y t) ^ (N - 1) * (c * u y t + b))) x ∧
        dt v x t = dx (fun y ↦ (N : ℝ) *
          (binomialVar a b c (u y t) (v y t) ^ (N - 1) * (c * v y t + a))) x :=
  Iff.rfl

/-- Equivalence between `IsHydrodynamicSystem` for $H = I_N$ (`\eqref{HigherHamiltonian}`) and
the two-field flow `\eqref{HigherTwoFieldFlow}`. -/
theorem isHydrodynamicSystem_higherBinomial_iff (a b c : ℝ) (N : ℕ) (u v : ℝ → ℝ → ℝ) :
    IsHydrodynamicSystem (binomialChargeDensity a b c N) u v ↔
      IsHigherBinomialHydrodynamic a b c N u v := by
  rw [isHydrodynamicSystem_iff, isHigherBinomialHydrodynamic_iff]
  refine forall₂_congr fun x t ↦ ?_
  have h1 : (fun y ↦ deriv (fun b' ↦ binomialChargeDensity a b c N (u y t, b')) (v y t)) =
      fun y ↦ (N : ℝ) * (binomialVar a b c (u y t) (v y t) ^ (N - 1) * (c * u y t + b)) := by
    ext y
    have heq : binomialChargeDensity a b c N = shiftedBinomialChargeDensity a b c 0 N := by
      ext p; simp
    rw [heq, deriv_shiftedBinomialChargeDensity_snd]
    simp only [shiftedBinomialVar_zero]
    ring
  have h2 : (fun y ↦ deriv (fun a' ↦ binomialChargeDensity a b c N (a', v y t)) (u y t)) =
      fun y ↦ (N : ℝ) * (binomialVar a b c (u y t) (v y t) ^ (N - 1) * (c * v y t + a)) := by
    ext y
    have heq : binomialChargeDensity a b c N = shiftedBinomialChargeDensity a b c 0 N := by
      ext p; simp
    rw [heq, deriv_shiftedBinomialChargeDensity_fst]
    simp only [shiftedBinomialVar_zero]
    ring
  rw [h1, h2]

/-- **Flow commutativity `\eqref{HigherFlowCommutativity}`**: along Hamilton's flow for any
higher-order binomial Hamiltonian $H = I_N$, every charge $I_M$ is conserved and in involution:
$\frac{d}{dt} I_M = \{I_M, I_N\} = 0$. -/
theorem higherBinomialFlow_commutativity {L a b c : ℝ} (M N : ℕ) {φ π : ℝ → ℝ → ℝ}
    (hφ : ContDiff ℝ 2 (Function.uncurry φ)) (hπ : ContDiff ℝ 2 (Function.uncurry π))
    (hφ_per : ∀ t : ℝ, Function.Periodic (fun x ↦ φ x t) L)
    (hπ_per : ∀ t : ℝ, Function.Periodic (fun x ↦ π x t) L)
    (heom : IsHamiltonianEvolution (binomialChargeDensity a b c N) φ π) (t₀ : ℝ) :
    deriv (fun t ↦ chargeFunctional L (binomialChargeDensity a b c M)
      (fun x ↦ φ x t) (fun x ↦ π x t)) t₀ = 0 ∧
    functionalPoissonBracket L (binomialChargeDensity a b c M)
      (binomialChargeDensity a b c N) (fun x ↦ φ x t₀) (fun x ↦ π x t₀) = 0 := by
  have hinv : ∀ t : ℝ, functionalPoissonBracket L (binomialChargeDensity a b c M)
      (binomialChargeDensity a b c N) (fun x ↦ φ x t) (fun x ↦ π x t) = 0 := by
    intro t
    have hπ_cd : ContDiff ℝ 1 (fun x ↦ π x t) :=
      (hπ.of_le one_le_two).comp (contDiff_id.prodMk contDiff_const)
    have hv_per : Function.Periodic (dx (fun x ↦ φ x t)) L := by
      intro x
      rw [dx_def, dx_def]
      have hshift : (fun y ↦ φ y t) = fun y ↦ φ (y + L) t := funext fun y ↦ (hφ_per t y).symm
      conv_rhs => rw [hshift]
      have hd0 : HasDerivAt (fun y ↦ φ y t) (deriv (fun y ↦ φ y t) (x + L)) (x + L) :=
        ((hφ.of_le one_le_two).comp (contDiff_id.prodMk contDiff_const) |>.differentiable
          one_ne_zero (x + L)).hasDerivAt
      exact ((hd0.comp x ((hasDerivAt_id' x).add_const L)).congr_deriv (mul_one _)).deriv.symm
    exact binomialChargeDensity_poissonBracket_eq_zero M N hπ_cd
      (contDiff_dx2_slice_burgers hφ t) (hπ_per t) hv_per
  refine ⟨?_, hinv t₀⟩
  exact deriv_chargeFunctional_eq_zero_of_involution
    (contDiff_binomialChargeDensity a b c M) (contDiff_binomialChargeDensity a b c N)
    hφ hπ hφ_per hπ_per heom hinv t₀

/-- **Generalized scalar Burgers conservation law `\eqref{GeneralScalarLaw}`**: along any $C^2$
solution $(u, v)$ of the $N$-th binomial flow `\eqref{HigherTwoFieldFlow}` ($N \ge 1$), the
composite field $P = cuv + au + bv$ satisfies
$P_t = \big[(2N - 1)c P^N + 2N ab P^{N-1}\big]_x$. -/
theorem generalScalarBurgers_of_isHigherBinomialHydrodynamic {a b c : ℝ} {N : ℕ} (hN : 1 ≤ N)
    {u v : ℝ → ℝ → ℝ} (hu : ContDiff ℝ 2 (Function.uncurry u))
    (hv : ContDiff ℝ 2 (Function.uncurry v))
    (hhydro : IsHigherBinomialHydrodynamic a b c N u v) (x t : ℝ) :
    let P : ℝ → ℝ → ℝ := fun y s ↦ binomialVar a b c (u y s) (v y s)
    dt P x t = dx (fun y ↦
      (2 * (N : ℝ) - 1) * c * P y t ^ N + 2 * (N : ℝ) * a * b * P y t ^ (N - 1)) x := by
  intro P
  have hu_x : ContDiff ℝ 1 (fun y ↦ u y t) :=
    (hu.of_le one_le_two).comp (contDiff_id.prodMk contDiff_const)
  have hv_x : ContDiff ℝ 1 (fun y ↦ v y t) :=
    (hv.of_le one_le_two).comp (contDiff_id.prodMk contDiff_const)
  have hP_x : ContDiff ℝ 1 (fun y ↦ P y t) :=
    (contDiff_binomialVar a b c).comp (hu_x.prodMk hv_x)
  have hP1 : HasDerivAt (fun y ↦ P y t) (dx (fun y ↦ P y t) x) x :=
    (hP_x.differentiable one_ne_zero x).hasDerivAt
  have hdu1 : HasDerivAt (fun y ↦ u y t) (dx (fun y ↦ u y t) x) x :=
    (hu_x.differentiable one_ne_zero x).hasDerivAt
  have hdv1 : HasDerivAt (fun y ↦ v y t) (dx (fun y ↦ v y t) x) x :=
    (hv_x.differentiable one_ne_zero x).hasDerivAt
  have hd_pow : ∀ k : ℕ, HasDerivAt (fun y ↦ P y t ^ k)
      ((k : ℝ) * P x t ^ (k - 1) * dx (fun y ↦ P y t) x) x := fun k ↦ hP1.pow k
  have hdu_flux : dx (fun y ↦ (N : ℝ) * (P y t ^ (N - 1) * (c * u y t + b))) x =
      (N : ℝ) * (((N - 1 : ℕ) : ℝ) * P x t ^ (N - 2) * dx (fun y ↦ P y t) x *
          (c * u x t + b) +
        P x t ^ (N - 1) * (c * dx (fun y ↦ u y t) x)) := by
    have hd_aff : HasDerivAt (fun y ↦ c * u y t + b) (c * dx (fun y ↦ u y t) x) x :=
      HasDerivAt.add_const b (hdu1.const_mul c)
    rw [dx_def]
    have h0 := (((hd_pow (N - 1)).mul hd_aff).const_mul (N : ℝ)).deriv
    have hsub : N - 1 - 1 = N - 2 := by omega
    rw [hsub] at h0
    exact h0
  have hdv_flux : dx (fun y ↦ (N : ℝ) * (P y t ^ (N - 1) * (c * v y t + a))) x =
      (N : ℝ) * (((N - 1 : ℕ) : ℝ) * P x t ^ (N - 2) * dx (fun y ↦ P y t) x *
          (c * v x t + a) +
        P x t ^ (N - 1) * (c * dx (fun y ↦ v y t) x)) := by
    have hd_aff : HasDerivAt (fun y ↦ c * v y t + a) (c * dx (fun y ↦ v y t) x) x :=
      HasDerivAt.add_const a (hdv1.const_mul c)
    rw [dx_def]
    have h0 := (((hd_pow (N - 1)).mul hd_aff).const_mul (N : ℝ)).deriv
    have hsub : N - 1 - 1 = N - 2 := by omega
    rw [hsub] at h0
    exact h0
  have hPx : dx (fun y ↦ P y t) x =
      (c * v x t + a) * dx (fun y ↦ u y t) x + (c * u x t + b) * dx (fun y ↦ v y t) x := by
    simpa [P, shiftedBinomialVar_zero] using
      dx_shiftedBinomialVar_comp a b c 0 hu_x hv_x x
  have hprod : (c * u x t + b) * (c * v x t + a) = c * P x t + a * b := by
    simpa [P, shiftedBinomialVar_zero] using shiftedBinomial_factor_prod a b c 0 (u x t) (v x t)
  have hdt : dt P x t = (c * v x t + a) * dt u x t + (c * u x t + b) * dt v x t := by
    simpa [P, shiftedBinomialVar_zero] using
      dt_shiftedBinomialVar_comp a b c 0 (hu.of_le one_le_two) (hv.of_le one_le_two) x t
  have hrhs : dx (fun y ↦
      (2 * (N : ℝ) - 1) * c * P y t ^ N + 2 * (N : ℝ) * a * b * P y t ^ (N - 1)) x =
      ((2 * (N : ℝ) - 1) * c * ((N : ℝ) * P x t ^ (N - 1)) +
        2 * (N : ℝ) * a * b * (((N - 1 : ℕ) : ℝ) * P x t ^ (N - 2))) *
        dx (fun y ↦ P y t) x := by
    rw [dx_def]
    have h0 := (((hd_pow N).const_mul ((2 * (N : ℝ) - 1) * c)).add
      ((hd_pow (N - 1)).const_mul (2 * (N : ℝ) * a * b))).deriv
    have hsub : N - 1 - 1 = N - 2 := by omega
    rw [hsub] at h0
    convert h0 using 1
    ring
  rw [hdt, (hhydro x t).1, (hhydro x t).2, hdu_flux, hdv_flux, hrhs]
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le hN
  rw [Nat.add_comm 1 M]
  have hsub1 : M + 1 - 1 = M := Nat.add_sub_cancel M 1
  have hcast : ((M : ℕ) : ℝ) = ((M + 1 : ℕ) : ℝ) - 1 := by push_cast; ring
  rw [hsub1, hcast]
  cases M with
  | zero =>
    simp only [pow_zero, mul_one]
    rw [hPx]
    push_cast
    ring
  | succ K =>
    have hsub2 : K + 1 + 1 - 2 = K := by omega
    rw [hsub2]
    have hpow_succ : P x t ^ (K + 1) = P x t ^ K * P x t := pow_succ _ _
    have hK1 : ((K + 1 + 1 : ℕ) : ℝ) - 1 = ((K + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hK1]
    calc
      (c * v x t + a) * (((K + 1 + 1 : ℕ) : ℝ) *
          (((K + 1 : ℕ) : ℝ) * P x t ^ K * dx (fun y ↦ P y t) x * (c * u x t + b) +
          P x t ^ (K + 1) * (c * dx (fun y ↦ u y t) x))) +
        (c * u x t + b) * (((K + 1 + 1 : ℕ) : ℝ) *
          (((K + 1 : ℕ) : ℝ) * P x t ^ K * dx (fun y ↦ P y t) x * (c * v x t + a) +
          P x t ^ (K + 1) * (c * dx (fun y ↦ v y t) x)))
        = 2 * ((K + 1 + 1 : ℕ) : ℝ) * ((K + 1 : ℕ) : ℝ) *
            ((c * u x t + b) * (c * v x t + a)) * P x t ^ K * dx (fun y ↦ P y t) x +
          ((K + 1 + 1 : ℕ) : ℝ) * c * P x t ^ (K + 1) *
            ((c * v x t + a) * dx (fun y ↦ u y t) x +
              (c * u x t + b) * dx (fun y ↦ v y t) x) := by push_cast; ring
      _ = 2 * ((K + 1 + 1 : ℕ) : ℝ) * ((K + 1 : ℕ) : ℝ) *
            (c * P x t + a * b) * P x t ^ K * dx (fun y ↦ P y t) x +
          ((K + 1 + 1 : ℕ) : ℝ) * c * P x t ^ (K + 1) * dx (fun y ↦ P y t) x := by
          rw [hprod, ← hPx]
      _ = ((2 * ((K + 1 + 1 : ℕ) : ℝ) - 1) * c *
            (((K + 1 + 1 : ℕ) : ℝ) * P x t ^ (K + 1)) +
          2 * ((K + 1 + 1 : ℕ) : ℝ) * a * b *
            (((K + 1 : ℕ) : ℝ) * P x t ^ K)) * dx (fun y ↦ P y t) x := by
          rw [hpow_succ]; push_cast; ring

/-- **Pure power-law decoupling (`\eqref{PurePowerLaw}`, first equation)**: when $a = b = 0$,
$\alpha = c u v$ satisfies $\alpha_t - (2N - 1)c (\alpha^N)_x = 0$. -/
theorem purePowerBurgers_alpha_of_ab_zero {c : ℝ} {N : ℕ} (hN : 1 ≤ N)
    {u v : ℝ → ℝ → ℝ} (hu : ContDiff ℝ 2 (Function.uncurry u))
    (hv : ContDiff ℝ 2 (Function.uncurry v))
    (hhydro : IsHigherBinomialHydrodynamic 0 0 c N u v) (x t : ℝ) :
    let α : ℝ → ℝ → ℝ := fun y s ↦ c * u y s * v y s
    dt α x t - (2 * (N : ℝ) - 1) * c * dx (fun y ↦ α y t ^ N) x = 0 := by
  intro α
  have h := generalScalarBurgers_of_isHigherBinomialHydrodynamic hN hu hv hhydro x t
  have hP_eq : (fun y s ↦ binomialVar 0 0 c (u y s) (v y s)) = α := by
    ext y s; simp [α, binomialVar_def]
  rw [hP_eq] at h
  simp only [mul_zero, zero_mul, add_zero] at h
  have hα_x : ContDiff ℝ 1 (fun y ↦ α y t) :=
    (contDiff_const.mul ((hu.of_le one_le_two).comp (contDiff_id.prodMk contDiff_const))).mul
      ((hv.of_le one_le_two).comp (contDiff_id.prodMk contDiff_const))
  have hd := (((hα_x.pow N).differentiable one_ne_zero x).hasDerivAt.const_mul
    ((2 * (N : ℝ) - 1) * c)).deriv
  rw [h, dx_def, hd, ← dx_def]
  ring

/-- **Pure power-law decoupling (`\eqref{PurePowerLaw}`, second equation)**: when $c = 0$,
$\beta = a u + b v$ satisfies $\beta_t - 2 N a b (\beta^{N-1})_x = 0$. -/
theorem purePowerBurgers_beta_of_c_zero {a b : ℝ} {N : ℕ} (hN : 1 ≤ N)
    {u v : ℝ → ℝ → ℝ} (hu : ContDiff ℝ 2 (Function.uncurry u))
    (hv : ContDiff ℝ 2 (Function.uncurry v))
    (hhydro : IsHigherBinomialHydrodynamic a b 0 N u v) (x t : ℝ) :
    let β : ℝ → ℝ → ℝ := fun y s ↦ a * u y s + b * v y s
    dt β x t - 2 * (N : ℝ) * a * b * dx (fun y ↦ β y t ^ (N - 1)) x = 0 := by
  intro β
  have h := generalScalarBurgers_of_isHigherBinomialHydrodynamic hN hu hv hhydro x t
  have hP_eq : (fun y s ↦ binomialVar a b 0 (u y s) (v y s)) = β := by
    ext y s; simp [β, binomialVar_def]
  rw [hP_eq] at h
  simp only [mul_zero, zero_mul, zero_add] at h
  have hβ_x : ContDiff ℝ 1 (fun y ↦ β y t) :=
    (contDiff_const.mul ((hu.of_le one_le_two).comp (contDiff_id.prodMk contDiff_const))).add
      (contDiff_const.mul ((hv.of_le one_le_two).comp (contDiff_id.prodMk contDiff_const)))
  have hd := (((hβ_x.pow (N - 1)).differentiable one_ne_zero x).hasDerivAt.const_mul
    (2 * (N : ℝ) * a * b)).deriv
  rw [h, dx_def, hd, ← dx_def]
  ring

end Papers.arxiv_2608_11179
