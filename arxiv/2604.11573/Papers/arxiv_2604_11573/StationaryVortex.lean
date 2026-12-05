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

public import Papers.arxiv_2604_11573.Equations
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 2D Stationary Vortex Benchmark and Anelastic Incompressible Limit

Formalization of the 2D stationary vortex problem from Section 5 (`\subsection{2D vortex}`,
`ex_article.tex:1067–1090`) of Artiano, Ranocha, and Samantaray,
*Asymptotic-Preserving and Well-Balanced Linearly Implicit IMEX Schemes for the Anelastic Limit of
the Isentropic Euler Equations with Gravity* (`arXiv:2604.11573`):

- Radial coordinates centered at $(1/2, 1/2)$, gravitational potential $\phi(x) = r(x)^2$,
  piecewise affine tangential speed $u_\theta(r)$, background equilibrium density
  $\rho_0(x) = 1 - r(x)^2 / 2$, second-order centrifugal density correction
  $\rho_2(x) = \frac{1}{2} \int_0^{r(x)} \frac{u_\theta(s)^2}{s}\,ds$, and velocity field
  $\mathbf{u}(x) = (u_\theta(r)/r)(x_2 - 1/2, -(x_1 - 1/2))$.
- Global continuity of $u_\theta$ and $\mathbf{u}$ (including smoothness at the vortex center),
  positivity bounds $\rho_0(x) \ge 3/4 > 0$ on $[0, 1]^2$, and global hydrostatic balance
  `IsHydrostaticBalance 2 vortexPhi vortexRho0 x`.
- Verification of well-preparedness (`IsWellPrepared`) and the stationary anelastic incompressible
  limit (`IsAnelasticIncompressibleLimit`) across the three open smooth regions partitioning
  $[0, 1]^2$ away from the two radial interfaces $r = 1/5$ and $r = 2/5$: the inner core
  $r < 1/5$, the shear annulus $1/5 < r < 2/5$, and the outer quiescent annulus
  $2/5 < r < \sqrt{2}$ (where $0 < \rho_0$).
- Intended-domain joint non-vacuity check `vortex_nonvacuous_anelasticLimit`.
-/

public section

namespace Papers.arxiv_2604_11573

open InnerProductSpace MeasureTheory Filter Set
open scoped Gradient Topology

/-! ### 2D Vortex Geometry, Potential, and Tangential Velocity Profile -/

section VortexProfile

/-- Center $(1/2, 1/2) \in \mathbb{R}^2$ of the 2D stationary vortex. -/
@[expose] noncomputable def vortexCenter : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1 / 2, 1 / 2]

lemma vortexCenter_def :
    vortexCenter = WithLp.toLp 2 ![1 / 2, 1 / 2] := rfl

@[simp, grind =]
lemma vortexCenter_apply (i : Fin 2) :
    vortexCenter.ofLp i = 1 / 2 := by
  rw [vortexCenter_def]
  fin_cases i <;> rfl

/-- Radial distance $r(\mathbf{x}) = \|\mathbf{x} - (1/2, 1/2)\|_2$ from the vortex center. -/
@[expose] noncomputable def vortexRadius (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖x - vortexCenter‖

lemma vortexRadius_def (x : EuclideanSpace ℝ (Fin 2)) :
    vortexRadius x = ‖x - vortexCenter‖ := rfl

lemma vortexRadius_apply (x : EuclideanSpace ℝ (Fin 2)) :
    vortexRadius x = ‖x - vortexCenter‖ := rfl

/-- Nonnegativity of `vortexRadius`. -/
theorem vortexRadius_nonneg (x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ vortexRadius x := by
  rw [vortexRadius_apply]
  exact norm_nonneg _

/-- Characterization of vanishing radius: $r(\mathbf{x}) = 0 \iff \mathbf{x} = \mathbf{c}$. -/
theorem vortexRadius_eq_zero_iff (x : EuclideanSpace ℝ (Fin 2)) :
    vortexRadius x = 0 ↔ x = vortexCenter := by
  rw [vortexRadius_apply, norm_eq_zero, sub_eq_zero]

/-- Global continuity of `vortexRadius`. -/
theorem vortexRadius_continuous : Continuous vortexRadius := by
  have hfun : vortexRadius = fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x - vortexCenter‖ := by
    ext x
    exact vortexRadius_apply x
  rw [hfun]
  exact (continuous_id.sub continuous_const).norm

/-- Coordinate formula $r(\mathbf{x})^2 = (x_0 - 1/2)^2 + (x_1 - 1/2)^2$. -/
theorem vortexRadius_sq (x : EuclideanSpace ℝ (Fin 2)) :
    vortexRadius x ^ 2 = (x.ofLp 0 - 1 / 2) ^ 2 + (x.ofLp 1 - 1 / 2) ^ 2 := by
  rw [vortexRadius_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-- Explicit square-root formula $r(\mathbf{x}) = \sqrt{(x_0 - 1/2)^2 + (x_1 - 1/2)^2}$. -/
theorem vortexRadius_eq_sqrt (x : EuclideanSpace ℝ (Fin 2)) :
    vortexRadius x = Real.sqrt ((x.ofLp 0 - 1 / 2) ^ 2 + (x.ofLp 1 - 1 / 2) ^ 2) := by
  rw [← vortexRadius_sq x, Real.sqrt_sq (vortexRadius_nonneg x)]

/-- Gravitational potential $\phi(\mathbf{x}) = r(\mathbf{x})^2$. -/
@[expose] noncomputable def vortexPhi (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  vortexRadius x ^ 2

lemma vortexPhi_def (x : EuclideanSpace ℝ (Fin 2)) :
    vortexPhi x = vortexRadius x ^ 2 := rfl

lemma vortexPhi_apply (x : EuclideanSpace ℝ (Fin 2)) :
    vortexPhi x = vortexRadius x ^ 2 := rfl

/-- Squared-norm form $\phi(\mathbf{x}) = \|\mathbf{x} - \mathbf{c}\|_2^2$. -/
theorem vortexPhi_eq_norm_sq (x : EuclideanSpace ℝ (Fin 2)) :
    vortexPhi x = ‖x - vortexCenter‖ ^ 2 := rfl

/-- Coordinate form $\phi(\mathbf{x}) = (x_0 - 1/2)^2 + (x_1 - 1/2)^2$. -/
theorem vortexPhi_eq_coords (x : EuclideanSpace ℝ (Fin 2)) :
    vortexPhi x = (x.ofLp 0 - 1 / 2) ^ 2 + (x.ofLp 1 - 1 / 2) ^ 2 := by
  rw [vortexPhi_apply, vortexRadius_sq]

/-- Global continuity of `vortexPhi`. -/
theorem vortexPhi_continuous : Continuous vortexPhi := by
  have hfun : vortexPhi = fun x ↦ vortexRadius x ^ 2 := by
    ext x
    exact vortexPhi_apply x
  rw [hfun]
  exact vortexRadius_continuous.pow 2

/-- Gradient of `vortexPhi`: $\nabla \phi(\mathbf{x}) = 2 (\mathbf{x} - \mathbf{c})$. -/
theorem hasGradientAt_vortexPhi (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt vortexPhi ((2 : ℝ) • (x - vortexCenter)) x := by
  have hfun : vortexPhi = fun y ↦ ‖y - vortexCenter‖ ^ 2 := by
    ext y
    exact vortexPhi_eq_norm_sq y
  rw [hfun]
  exact TauCeti.hasGradientAt_norm_sq_sub vortexCenter x

/-- Pointwise gradient formula $\nabla \phi(\mathbf{x}) = 2 (\mathbf{x} - \mathbf{c})$. -/
theorem gradient_vortexPhi (x : EuclideanSpace ℝ (Fin 2)) :
    ∇ vortexPhi x = (2 : ℝ) • (x - vortexCenter) :=
  (hasGradientAt_vortexPhi x).gradient

/-- Differentiability of `vortexPhi` everywhere on $\mathbb{R}^2$. -/
theorem differentiableAt_vortexPhi (x : EuclideanSpace ℝ (Fin 2)) :
    DifferentiableAt ℝ vortexPhi x :=
  (hasGradientAt_vortexPhi x).differentiableAt

/-- Piecewise affine tangential velocity $u_\theta(r)$ with $r_1 = 1/5$, $r_2 = 2/5$,
$\bar{a} = 1/10$, $a_1 = \bar{a} / r_1$, $a_2 = -\bar{a} r_2 / (r_1 - r_2)$, and
$a_3 = \bar{a} / (r_1 - r_2)$. -/
@[expose] noncomputable def vortexThetaVel (r : ℝ) : ℝ :=
  let r₁ : ℝ := 1 / 5
  let r₂ : ℝ := 2 / 5
  let abar : ℝ := 1 / 10
  let a₁ : ℝ := abar / r₁
  let a₂ : ℝ := -abar * r₂ / (r₁ - r₂)
  let a₃ : ℝ := abar / (r₁ - r₂)
  if r ≤ r₁ then a₁ * r else if r ≤ r₂ then a₂ + a₃ * r else 0

lemma vortexThetaVel_def (r : ℝ) :
    vortexThetaVel r =
      let r₁ : ℝ := 1 / 5
      let r₂ : ℝ := 2 / 5
      let abar : ℝ := 1 / 10
      let a₁ : ℝ := abar / r₁
      let a₂ : ℝ := -abar * r₂ / (r₁ - r₂)
      let a₃ : ℝ := abar / (r₁ - r₂)
      if r ≤ r₁ then a₁ * r else if r ≤ r₂ then a₂ + a₃ * r else 0 := rfl

lemma vortexThetaVel_apply (r : ℝ) :
    vortexThetaVel r =
      if r ≤ 1 / 5 then (1 / 2 : ℝ) * r
      else if r ≤ 2 / 5 then 1 / 5 - (1 / 2 : ℝ) * r
      else 0 := by
  rw [vortexThetaVel_def]
  dsimp only
  split_ifs <;> ring

/-- Inner-core evaluation $u_\theta(r) = \frac{1}{2} r$ for $r \le 1/5$. -/
theorem vortexThetaVel_of_le_one_fifth {r : ℝ} (hr : r ≤ 1 / 5) :
    vortexThetaVel r = (1 / 2 : ℝ) * r := by
  rw [vortexThetaVel_apply, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hr))]

/-- Annular evaluation $u_\theta(r) = \frac{1}{5} - \frac{1}{2} r$ for $1/5 < r \le 2/5$. -/
theorem vortexThetaVel_of_one_fifth_lt_le_two_fifths {r : ℝ}
    (hr₁ : 1 / 5 < r) (hr₂ : r ≤ 2 / 5) :
    vortexThetaVel r = 1 / 5 - (1 / 2 : ℝ) * r := by
  rw [vortexThetaVel_apply,
    ite_eq_right_iff.mpr (fun h ↦ False.elim (not_le_of_gt hr₁ h)),
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h hr₂))]

/-- Outer-region vanishing $u_\theta(r) = 0$ for $2/5 < r$. -/
theorem vortexThetaVel_of_two_fifths_lt {r : ℝ} (hr : 2 / 5 < r) :
    vortexThetaVel r = 0 := by
  have h1 : ¬ (r ≤ 1 / 5) := by linarith
  have h2 : ¬ (r ≤ 2 / 5) := not_le_of_gt hr
  rw [vortexThetaVel_apply,
    ite_eq_right_iff.mpr (fun h ↦ False.elim (h1 h)),
    ite_eq_right_iff.mpr (fun h ↦ False.elim (h2 h))]

/-- Global continuity of $u_\theta$ across the transitions $r = 1/5$ and $r = 2/5$. -/
theorem vortexThetaVel_continuous : Continuous vortexThetaVel := by
  have hfun : vortexThetaVel = fun r : ℝ ↦
      if r ≤ 1 / 5 then (1 / 2 : ℝ) * r
      else if r ≤ 2 / 5 then 1 / 5 - (1 / 2 : ℝ) * r
      else 0 := by
    ext r
    exact vortexThetaVel_apply r
  rw [hfun]
  refine Continuous.if_le (by fun_prop) ?_ continuous_id continuous_const ?_
  · refine Continuous.if_le (by fun_prop) continuous_const continuous_id continuous_const ?_
    intro r hr
    rw [hr]
    norm_num
  · intro r hr
    rw [hr]
    norm_num

end VortexProfile

/-! ### Equilibrium Density, Centrifugal Correction, and Velocity Field -/

section VortexFields

/-- Background hydrostatic equilibrium density $\rho_0(\mathbf{x})$ for $\gamma = 2$, $C_0 = 1$,
and potential $\phi = \text{vortexPhi}$. -/
@[expose] noncomputable def vortexRho0 (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  anelasticEquilibriumDensity 2 1 vortexPhi x

lemma vortexRho0_def (x : EuclideanSpace ℝ (Fin 2)) :
    vortexRho0 x = anelasticEquilibriumDensity 2 1 vortexPhi x := rfl

lemma vortexRho0_apply (x : EuclideanSpace ℝ (Fin 2)) :
    vortexRho0 x = anelasticEquilibriumDensity 2 1 vortexPhi x := rfl

/-- Explicit closed form $\rho_0(\mathbf{x}) = 1 - \phi(\mathbf{x}) / 2 =
1 - r(\mathbf{x})^2 / 2$. -/
theorem vortexRho0_eq (x : EuclideanSpace ℝ (Fin 2)) :
    vortexRho0 x = 1 - vortexPhi x / 2 := by
  rw [vortexRho0_apply, anelasticEquilibriumDensity_apply]
  have hsub : (1 : ℝ) - (2 - 1) / 2 * vortexPhi x = 1 - vortexPhi x / 2 := by ring
  have hexp : (1 : ℝ) / (2 - 1) = 1 := by norm_num
  rw [hsub, hexp, Real.rpow_one]

/-- Positivity characterization: $\rho_0(\mathbf{x}) > 0 \iff r(\mathbf{x}) < \sqrt{2}$. -/
theorem vortexRho0_pos_iff (x : EuclideanSpace ℝ (Fin 2)) :
    0 < vortexRho0 x ↔ vortexRadius x < Real.sqrt 2 := by
  rw [vortexRho0_eq, vortexPhi_apply]
  constructor
  · intro h
    have hsq : vortexRadius x ^ 2 < (Real.sqrt 2) ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]
      linarith
    exact lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg 2) hsq
  · intro h
    have hsq : vortexRadius x ^ 2 < (Real.sqrt 2) ^ 2 :=
      pow_lt_pow_left₀ h (vortexRadius_nonneg x) (by norm_num)
    rw [Real.sq_sqrt (by positivity)] at hsq
    linarith

/-- Global continuity of `vortexRho0`. -/
theorem vortexRho0_continuous : Continuous vortexRho0 := by
  have hfun : vortexRho0 = fun x ↦ 1 - vortexPhi x / 2 := by
    ext x
    exact vortexRho0_eq x
  rw [hfun]
  exact continuous_const.sub (vortexPhi_continuous.div_const 2)

/-- Gradient of `vortexRho0`: $\nabla \rho_0(\mathbf{x}) = -(\mathbf{x} - \mathbf{c})$. -/
theorem hasGradientAt_vortexRho0 (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt vortexRho0 (-(x - vortexCenter)) x := by
  have hfun : vortexRho0 = fun y ↦ 1 - vortexPhi y / 2 := by
    ext y
    exact vortexRho0_eq y
  rw [hfun]
  have hd : HasDerivAt (fun u : ℝ ↦ 1 - u / 2) (-(1 / 2 : ℝ)) (vortexPhi x) := by
    have h1 : HasDerivAt (fun u : ℝ ↦ u * (1 / 2 : ℝ)) (1 * (1 / 2 : ℝ)) (vortexPhi x) :=
      HasDerivAt.mul_const (hasDerivAt_id (vortexPhi x)) (1 / 2 : ℝ)
    have h2 : (fun u : ℝ ↦ 1 - u / 2) = fun u : ℝ ↦ 1 - u * (1 / 2 : ℝ) := by
      ext u; ring
    rw [h2]
    exact ((hasDerivAt_const (vortexPhi x) (1 : ℝ)).sub h1).congr_deriv (by ring)
  have hcomp := hd.comp_hasGradientAt (g := vortexPhi) (hasGradientAt_vortexPhi x)
  have heq : (-(1 / 2 : ℝ)) • (2 : ℝ) • (x - vortexCenter) = -(x - vortexCenter) := by
    rw [← smul_assoc, smul_eq_mul]
    norm_num
  rwa [heq] at hcomp

/-- Pointwise gradient formula $\nabla \rho_0(\mathbf{x}) = -(\mathbf{x} - \mathbf{c})$. -/
theorem gradient_vortexRho0 (x : EuclideanSpace ℝ (Fin 2)) :
    ∇ vortexRho0 x = -(x - vortexCenter) :=
  (hasGradientAt_vortexRho0 x).gradient

/-- Differentiability of `vortexRho0` everywhere on $\mathbb{R}^2$. -/
theorem differentiableAt_vortexRho0 (x : EuclideanSpace ℝ (Fin 2)) :
    DifferentiableAt ℝ vortexRho0 x :=
  (hasGradientAt_vortexRho0 x).differentiableAt

/-- Second-order centrifugal density correction
$\rho_2(\mathbf{x}) = \frac{1}{2} \int_0^{r(\mathbf{x})} \frac{u_\theta(s)^2}{s}\,ds$. -/
@[expose] noncomputable def vortexRho2 (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..vortexRadius x, vortexThetaVel s ^ 2 / s

lemma vortexRho2_def (x : EuclideanSpace ℝ (Fin 2)) :
    vortexRho2 x =
      (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..vortexRadius x, vortexThetaVel s ^ 2 / s := rfl

lemma vortexRho2_apply (x : EuclideanSpace ℝ (Fin 2)) :
    vortexRho2 x =
      (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..vortexRadius x, vortexThetaVel s ^ 2 / s := rfl

/-- Total initial density $\rho(\varepsilon, \mathbf{x}) = \rho_0(\mathbf{x}) +
\varepsilon^2 \rho_2(\mathbf{x})$. -/
@[expose] noncomputable def vortexRho (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  vortexRho0 x + ε ^ 2 * vortexRho2 x

lemma vortexRho_def (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    vortexRho ε x = vortexRho0 x + ε ^ 2 * vortexRho2 x := rfl

lemma vortexRho_apply (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    vortexRho ε x = vortexRho0 x + ε ^ 2 * vortexRho2 x := rfl

/-- Stationary tangential velocity field
$\mathbf{u}(\mathbf{x}) = \frac{u_\theta(r)}{r} (x_2 - 1/2, -(x_1 - 1/2))$. -/
@[expose] noncomputable def vortexVel (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (vortexThetaVel (vortexRadius x) / vortexRadius x) •
    WithLp.toLp 2 ![(x - vortexCenter).ofLp 1, -((x - vortexCenter).ofLp 0)]

lemma vortexVel_def (x : EuclideanSpace ℝ (Fin 2)) :
    vortexVel x = (vortexThetaVel (vortexRadius x) / vortexRadius x) •
      WithLp.toLp 2 ![(x - vortexCenter).ofLp 1, -((x - vortexCenter).ofLp 0)] := rfl

lemma vortexVel_apply (x : EuclideanSpace ℝ (Fin 2)) :
    vortexVel x = (vortexThetaVel (vortexRadius x) / vortexRadius x) •
      WithLp.toLp 2 ![(x - vortexCenter).ofLp 1, -((x - vortexCenter).ofLp 0)] := rfl

end VortexFields

/-! ### Smooth Regions, Continuity, and Unit Square Positivity -/

section RegionsAndRegularity

/-- Open inner rigid-body rotation disk $r(\mathbf{x}) < 1/5$. -/
@[expose] noncomputable def vortexInnerDisk : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | vortexRadius x < 1 / 5}

lemma vortexInnerDisk_def :
    vortexInnerDisk = {x | vortexRadius x < 1 / 5} := rfl

@[simp, grind =]
lemma mem_vortexInnerDisk_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ vortexInnerDisk ↔ vortexRadius x < 1 / 5 := Iff.rfl

/-- Open intermediate shear annulus $1/5 < r(\mathbf{x}) < 2/5$. -/
@[expose] noncomputable def vortexAnnulus : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 1 / 5 < vortexRadius x ∧ vortexRadius x < 2 / 5}

lemma vortexAnnulus_def :
    vortexAnnulus = {x | 1 / 5 < vortexRadius x ∧ vortexRadius x < 2 / 5} := rfl

@[simp, grind =]
lemma mem_vortexAnnulus_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ vortexAnnulus ↔ 1 / 5 < vortexRadius x ∧ vortexRadius x < 2 / 5 := Iff.rfl

/-- Open outer quiescent annulus $2/5 < r(\mathbf{x}) < \sqrt{2}$, where $0 < \rho_0$ and which
covers the remaining part of $[0, 1]^2$ outside $r = 2/5$. -/
@[expose] noncomputable def vortexOuterRegion : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 2 / 5 < vortexRadius x ∧ vortexRadius x < Real.sqrt 2}

lemma vortexOuterRegion_def :
    vortexOuterRegion = {x | 2 / 5 < vortexRadius x ∧ vortexRadius x < Real.sqrt 2} := rfl

@[simp, grind =]
lemma mem_vortexOuterRegion_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ vortexOuterRegion ↔ 2 / 5 < vortexRadius x ∧ vortexRadius x < Real.sqrt 2 := Iff.rfl

/-- `vortexInnerDisk` is open in $\mathbb{R}^2$. -/
theorem isOpen_vortexInnerDisk : IsOpen vortexInnerDisk := by
  have hpre : vortexInnerDisk = vortexRadius ⁻¹' Set.Iio (1 / 5) := rfl
  rw [hpre]
  exact isOpen_Iio.preimage vortexRadius_continuous

/-- `vortexAnnulus` is open in $\mathbb{R}^2$. -/
theorem isOpen_vortexAnnulus : IsOpen vortexAnnulus := by
  have hpre : vortexAnnulus = vortexRadius ⁻¹' Set.Ioo (1 / 5) (2 / 5) := rfl
  rw [hpre]
  exact isOpen_Ioo.preimage vortexRadius_continuous

/-- `vortexOuterRegion` is open in $\mathbb{R}^2$. -/
theorem isOpen_vortexOuterRegion : IsOpen vortexOuterRegion := by
  have hpre : vortexOuterRegion = vortexRadius ⁻¹' Set.Ioo (2 / 5) (Real.sqrt 2) := rfl
  rw [hpre]
  exact isOpen_Ioo.preimage vortexRadius_continuous

/-- Closed-disk formula $\mathbf{u}(\mathbf{x}) = \frac{1}{2}(x_2 - 1/2, -(x_1 - 1/2))$ for
$r(\mathbf{x}) \le 1/5$, including at the vortex center. -/
theorem vortexVel_eq_inner_of_le {x : EuclideanSpace ℝ (Fin 2)} (hx : vortexRadius x ≤ 1 / 5) :
    vortexVel x = (1 / 2 : ℝ) •
      WithLp.toLp 2 ![(x - vortexCenter).ofLp 1, -((x - vortexCenter).ofLp 0)] := by
  rw [vortexVel_apply]
  by_cases h0 : vortexRadius x = 0
  · have hxc : x = vortexCenter := (vortexRadius_eq_zero_iff x).mp h0
    subst hxc
    ext i
    fin_cases i <;> simp
  · rw [vortexThetaVel_of_le_one_fifth hx]
    have hcoeff : (1 / 2 : ℝ) * vortexRadius x / vortexRadius x = 1 / 2 := by
      field_simp [h0]
    rw [hcoeff]

/-- Inner-disk formula $\mathbf{u}(\mathbf{x}) = \frac{1}{2}(x_2 - 1/2, -(x_1 - 1/2))$ on
`vortexInnerDisk`. -/
theorem vortexVel_eq_inner {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ vortexInnerDisk) :
    vortexVel x = (1 / 2 : ℝ) •
      WithLp.toLp 2 ![(x - vortexCenter).ofLp 1, -((x - vortexCenter).ofLp 0)] :=
  vortexVel_eq_inner_of_le ((mem_vortexInnerDisk_iff.mp hx).le)

/-- Outer-region vanishing $\mathbf{u}(\mathbf{x}) = 0$ on `vortexOuterRegion`. -/
theorem vortexVel_eq_zero_of_mem_outerRegion {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ vortexOuterRegion) : vortexVel x = 0 := by
  rw [vortexVel_apply, vortexThetaVel_of_two_fifths_lt (mem_vortexOuterRegion_iff.mp hx).1,
    zero_div, zero_smul]

/-- Global continuity of the velocity field `vortexVel` across all of $\mathbb{R}^2$. -/
theorem vortexVel_continuous : Continuous vortexVel := by
  let perp : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦
    WithLp.toLp 2 ![(x - vortexCenter).ofLp 1, -((x - vortexCenter).ofLp 0)]
  let w : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
    if vortexRadius x ≤ 1 / 5 then (1 / 2 : ℝ)
    else vortexThetaVel (vortexRadius x) / max (vortexRadius x) (1 / 5)
  have hvel : vortexVel = fun x ↦ w x • perp x := by
    funext x
    by_cases hx : vortexRadius x ≤ 1 / 5
    · simp only [w, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hx))]
      exact vortexVel_eq_inner_of_le hx
    · have hgt : 1 / 5 < vortexRadius x := lt_of_not_ge hx
      have hmax : max (vortexRadius x) (1 / 5) = vortexRadius x := max_eq_left hgt.le
      simp only [w, ite_eq_right_iff.mpr (fun h ↦ False.elim (hx h)), hmax]
      exact vortexVel_apply x
  have hperp : Continuous perp := by
    let toLpCLE : (Fin 2 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv
    have hp : perp = fun x ↦
        toLpCLE ![(x - vortexCenter).ofLp 1, -((x - vortexCenter).ofLp 0)] := rfl
    rw [hp]
    refine toLpCLE.continuous.comp ?_
    rw [continuous_pi_iff]
    intro i
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.comp
        (continuous_id.sub continuous_const)
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp
        (continuous_id.sub continuous_const)).neg
  have hw : Continuous w := by
    refine Continuous.if_le continuous_const ?_ vortexRadius_continuous continuous_const ?_
    · refine (vortexThetaVel_continuous.comp vortexRadius_continuous).div ?_ ?_
      · exact vortexRadius_continuous.max continuous_const
      · intro x
        exact ne_of_gt ((by positivity : (0 : ℝ) < 1 / 5).trans_le (le_max_right _ _))
    · intro x hx
      rw [hx]
      have hth : vortexThetaVel (1 / 5 : ℝ) = 1 / 10 := by
        rw [vortexThetaVel_of_le_one_fifth le_rfl]
        norm_num
      rw [hth]
      norm_num
  rw [hvel]
  exact hw.smul hperp

/-- On the unit square $[0, 1]^2$, the background density satisfies
$\rho_0(\mathbf{x}) \ge 3/4 > 0$. -/
theorem vortexRho0_pos_on_unitSquare :
    ∀ x ∈ WithLp.toLp 2 '' Set.Icc (fun _ ↦ (0 : ℝ)) (fun _ ↦ 1),
      3 / 4 ≤ vortexRho0 x ∧ 0 < vortexRho0 x := by
  rintro x ⟨p, hp, rfl⟩
  rw [vortexRho0_eq, vortexPhi_eq_coords]
  have h0 : p 0 ∈ Set.Icc (0 : ℝ) 1 := ⟨hp.1 0, hp.2 0⟩
  have h1 : p 1 ∈ Set.Icc (0 : ℝ) 1 := ⟨hp.1 1, hp.2 1⟩
  have hs0 : ((WithLp.toLp 2 p).ofLp 0 - 1 / 2) ^ 2 ≤ 1 / 4 := by
    have ha : -(1 / 2 : ℝ) ≤ p 0 - 1 / 2 := by linarith [h0.1]
    have hb : p 0 - 1 / 2 ≤ 1 / 2 := by linarith [h0.2]
    nlinarith
  have hs1 : ((WithLp.toLp 2 p).ofLp 1 - 1 / 2) ^ 2 ≤ 1 / 4 := by
    have ha : -(1 / 2 : ℝ) ≤ p 1 - 1 / 2 := by linarith [h1.1]
    have hb : p 1 - 1 / 2 ≤ 1 / 2 := by linarith [h1.2]
    nlinarith
  have hphi : ((WithLp.toLp 2 p).ofLp 0 - 1 / 2) ^ 2 +
      ((WithLp.toLp 2 p).ofLp 1 - 1 / 2) ^ 2 ≤ 1 / 2 := by linarith
  constructor <;> linarith

/-- Every point of $[0, 1]^2$ satisfies $r(\mathbf{x}) < \sqrt{2}$ (indeed
$r(\mathbf{x})^2 \le 1/2$), so the three smooth regions together with the two radial interfaces
$r = 1/5$ and $r = 2/5$ cover the entire unit square $[0, 1]^2$. -/
theorem vortexUnitSquare_covered :
    ∀ x ∈ WithLp.toLp 2 '' Set.Icc (fun _ ↦ (0 : ℝ)) (fun _ ↦ 1),
      vortexRadius x < Real.sqrt 2 ∧
        (x ∈ vortexInnerDisk ∨ vortexRadius x = 1 / 5 ∨ x ∈ vortexAnnulus ∨
          vortexRadius x = 2 / 5 ∨ x ∈ vortexOuterRegion) := by
  intro x hx
  have hpos := (vortexRho0_pos_on_unitSquare x hx).2
  have hlt : vortexRadius x < Real.sqrt 2 := (vortexRho0_pos_iff x).mp hpos
  refine ⟨hlt, ?_⟩
  rcases lt_trichotomy (vortexRadius x) (1 / 5) with h1 | h1 | h1
  · exact Or.inl (mem_vortexInnerDisk_iff.mpr h1)
  · exact Or.inr (Or.inl h1)
  · rcases lt_trichotomy (vortexRadius x) (2 / 5) with h2 | h2 | h2
    · exact Or.inr (Or.inr (Or.inl (mem_vortexAnnulus_iff.mpr ⟨h1, h2⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h2)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (mem_vortexOuterRegion_iff.mpr ⟨h2, hlt⟩))))

/-- Strict positivity $0 < \rho_0(\mathbf{x})$ holds on all three open smooth regions. -/
theorem vortexRho0_pos_on_smoothRegions :
    ∀ x ∈ vortexInnerDisk ∪ vortexAnnulus ∪ vortexOuterRegion, 0 < vortexRho0 x := by
  intro x hx
  rw [vortexRho0_pos_iff]
  have hsq2 : (2 / 5 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  rcases hx with (hx | hx) | hx
  · exact (mem_vortexInnerDisk_iff.mp hx).trans (by linarith)
  · exact (mem_vortexAnnulus_iff.mp hx).2.trans hsq2
  · exact (mem_vortexOuterRegion_iff.mp hx).2

end RegionsAndRegularity

/-! ### Hydrostatic Balance and Calculus of `vortexRho2` -/

section HydrostaticAndCentrifugal

/-- Global nonlinear hydrostatic balance `IsHydrostaticBalance 2 vortexPhi vortexRho0 x` across
all of $\mathbb{R}^2$. On $\{x \mid r(x) < \sqrt{2}\}$, this also follows directly from
`anelasticEquilibriumDensity_isHydrostaticBalance`. -/
theorem vortexRho0_isHydrostaticBalance :
    ∀ x : EuclideanSpace ℝ (Fin 2), IsHydrostaticBalance 2 vortexPhi vortexRho0 x := by
  intro x
  by_cases hx : vortexRadius x < Real.sqrt 2
  · have hbase : 0 < (1 : ℝ) - (2 - 1) / 2 * vortexPhi x := by
      have hpos := (vortexRho0_pos_iff x).mpr hx
      rw [vortexRho0_eq] at hpos
      linarith
    exact anelasticEquilibriumDensity_isHydrostaticBalance (γ := 2) (C₀ := 1)
      (by norm_num) (differentiableAt_vortexPhi x) hbase
  · rw [isHydrostaticBalance_iff]
    have hfun : (fun y ↦ isentropicPressure 2 (vortexRho0 y)) = fun y ↦ vortexRho0 y ^ 2 := by
      ext y
      rw [isentropicPressure_apply, Real.rpow_two]
    rw [hfun]
    have hsq : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * vortexRho0 x) (vortexRho0 x) := by
      simpa using hasDerivAt_pow 2 (vortexRho0 x)
    have hcomp : HasGradientAt (fun y ↦ vortexRho0 y ^ 2)
        ((2 * vortexRho0 x) • -(x - vortexCenter)) x :=
      hsq.comp_hasGradientAt (g := vortexRho0) (hasGradientAt_vortexRho0 x)
    have heq : (2 * vortexRho0 x) • -(x - vortexCenter) =
        -(vortexRho0 x • ((2 : ℝ) • (x - vortexCenter))) := by
      rw [smul_neg, mul_comm (2 : ℝ) (vortexRho0 x), mul_smul]
    rw [hcomp.gradient, gradient_vortexPhi, heq]

private noncomputable def vortexIntegrandAux (s : ℝ) : ℝ :=
  if s ≤ 1 / 5 then (1 / 4 : ℝ) * s else vortexThetaVel s ^ 2 / max s (1 / 5)

private lemma vortexThetaVel_sq_div_eq_aux (s : ℝ) :
    vortexThetaVel s ^ 2 / s = vortexIntegrandAux s := by
  by_cases hs : s ≤ 1 / 5
  · rw [vortexIntegrandAux, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hs)),
      vortexThetaVel_of_le_one_fifth hs]
    by_cases h0 : s = 0
    · subst h0; norm_num
    · field_simp [h0]; ring
  · have hgt : 1 / 5 < s := lt_of_not_ge hs
    rw [vortexIntegrandAux, ite_eq_right_iff.mpr (fun h ↦ False.elim (hs h)), max_eq_left hgt.le]

private lemma continuous_vortexThetaVel_sq_div :
    Continuous (fun s : ℝ ↦ vortexThetaVel s ^ 2 / s) := by
  have hfun : (fun s : ℝ ↦ vortexThetaVel s ^ 2 / s) = vortexIntegrandAux :=
    funext vortexThetaVel_sq_div_eq_aux
  rw [hfun]
  refine Continuous.if_le (by fun_prop) ?_ continuous_id continuous_const ?_
  · refine (vortexThetaVel_continuous.pow 2).div (continuous_id.max continuous_const) ?_
    intro s
    exact ne_of_gt ((by positivity : (0 : ℝ) < 1 / 5).trans_le (le_max_right _ _))
  · intro s hs
    rw [hs, vortexThetaVel_of_le_one_fifth le_rfl]
    norm_num

/-- Closed-form quadratic profile
$\rho_2(\mathbf{x}) = \frac{1}{16} \|\mathbf{x} - \mathbf{c}\|_2^2$ for
$r(\mathbf{x}) \le 1/5$. -/
theorem vortexRho2_eq_inner_of_le {x : EuclideanSpace ℝ (Fin 2)} (hx : vortexRadius x ≤ 1 / 5) :
    vortexRho2 x = (1 / 16 : ℝ) * ‖x - vortexCenter‖ ^ 2 := by
  rw [vortexRho2_apply]
  have hcongr : Set.EqOn (fun s ↦ vortexThetaVel s ^ 2 / s) (fun s ↦ (1 / 4 : ℝ) * s)
      (Set.uIcc 0 (vortexRadius x)) := by
    intro s hs
    dsimp only
    have hs_le : s ≤ 1 / 5 := by
      rw [Set.uIcc_of_le (vortexRadius_nonneg x)] at hs
      exact hs.2.trans hx
    rw [vortexThetaVel_sq_div_eq_aux, vortexIntegrandAux,
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h hs_le))]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul, integral_id,
    vortexRadius_apply]
  ring

/-- Global continuity of `vortexRho2`. -/
theorem vortexRho2_continuous : Continuous vortexRho2 := by
  have hfun : vortexRho2 = fun x ↦
      (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..vortexRadius x, vortexThetaVel s ^ 2 / s := by
    ext x
    exact vortexRho2_apply x
  rw [hfun]
  refine continuous_const.mul ?_
  have hint : ∀ r : ℝ, IntervalIntegrable (fun s ↦ vortexThetaVel s ^ 2 / s) volume 0 r :=
    fun r ↦ continuous_vortexThetaVel_sq_div.intervalIntegrable 0 r
  have hcont_int : Continuous (fun r : ℝ ↦ ∫ s in (0 : ℝ)..r, vortexThetaVel s ^ 2 / s) :=
    continuous_iff_continuousAt.mpr fun r ↦
      (intervalIntegral.integral_hasDerivAt_right (hint r)
        (continuous_vortexThetaVel_sq_div.stronglyMeasurableAtFilter volume (𝓝 r))
        continuous_vortexThetaVel_sq_div.continuousAt).continuousAt
  exact hcont_int.comp vortexRadius_continuous

/-- Gradient of `vortexRadius` away from `vortexCenter`:
$\nabla r(\mathbf{x}) = \frac{1}{r(\mathbf{x})} (\mathbf{x} - \mathbf{c})$. -/
theorem hasGradientAt_vortexRadius {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ vortexCenter) :
    HasGradientAt vortexRadius ((1 / vortexRadius x) • (x - vortexCenter)) x := by
  have hrpos : 0 < vortexRadius x :=
    lt_of_le_of_ne (vortexRadius_nonneg x) (Ne.symm ((vortexRadius_eq_zero_iff x).not.mpr hx))
  have hphi_ne : vortexPhi x ≠ 0 := by
    rw [vortexPhi_apply]
    exact pow_ne_zero 2 hrpos.ne'
  have hsqrt := Real.hasDerivAt_sqrt hphi_ne
  have hfun : Real.sqrt ∘ vortexPhi = vortexRadius := by
    ext y
    dsimp only [Function.comp_apply]
    rw [vortexPhi_eq_coords, vortexRadius_eq_sqrt]
  have hcomp := hsqrt.comp_hasGradientAt (g := vortexPhi) (hasGradientAt_vortexPhi x)
  have hrt : Real.sqrt (vortexPhi x) = vortexRadius x := by
    rw [vortexPhi_apply, Real.sqrt_sq hrpos.le]
  have heq : (1 / (2 * Real.sqrt (vortexPhi x))) • (2 : ℝ) • (x - vortexCenter) =
      (1 / vortexRadius x) • (x - vortexCenter) := by
    rw [hrt, ← smul_assoc, smul_eq_mul]
    congr 1
    field_simp [hrpos.ne']
  rw [heq] at hcomp
  rwa [hfun] at hcomp

/-- Radial derivative of `vortexRho2` away from `vortexCenter`:
$\nabla \rho_2(\mathbf{x}) = \frac{1}{2} \frac{u_\theta(r)^2}{r^2} (\mathbf{x} - \mathbf{c})$. -/
theorem hasGradientAt_vortexRho2_of_ne_center {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ≠ vortexCenter) :
    HasGradientAt vortexRho2
      (((1 / 2 : ℝ) * (vortexThetaVel (vortexRadius x) ^ 2 / vortexRadius x ^ 2)) •
        (x - vortexCenter)) x := by
  have hrpos : 0 < vortexRadius x :=
    lt_of_le_of_ne (vortexRadius_nonneg x) (Ne.symm ((vortexRadius_eq_zero_iff x).not.mpr hx))
  let F : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, vortexThetaVel s ^ 2 / s
  have hF_deriv : HasDerivAt F
      ((1 / 2 : ℝ) * (vortexThetaVel (vortexRadius x) ^ 2 / vortexRadius x))
      (vortexRadius x) := by
    have hint : IntervalIntegrable (fun s ↦ vortexThetaVel s ^ 2 / s) volume 0 (vortexRadius x) :=
      continuous_vortexThetaVel_sq_div.intervalIntegrable 0 (vortexRadius x)
    have hftc := intervalIntegral.integral_hasDerivAt_right hint
      (continuous_vortexThetaVel_sq_div.stronglyMeasurableAtFilter volume (𝓝 (vortexRadius x)))
      continuous_vortexThetaVel_sq_div.continuousAt
    exact hftc.const_mul (1 / 2 : ℝ)
  have hfun : vortexRho2 = F ∘ vortexRadius := by
    ext y
    exact vortexRho2_apply y
  rw [hfun]
  have hcomp := hF_deriv.comp_hasGradientAt (g := vortexRadius) (hasGradientAt_vortexRadius hx)
  have heq :
      ((1 / 2 : ℝ) * (vortexThetaVel (vortexRadius x) ^ 2 / vortexRadius x)) •
          ((1 / vortexRadius x) • (x - vortexCenter)) =
        ((1 / 2 : ℝ) * (vortexThetaVel (vortexRadius x) ^ 2 / vortexRadius x ^ 2)) •
          (x - vortexCenter) := by
    rw [← smul_assoc, smul_eq_mul]
    congr 1
    field_simp [hrpos.ne']
  rwa [heq] at hcomp

/-- Gradient of `vortexRho2` on the whole open inner disk `vortexInnerDisk` (including at
`vortexCenter`): $\nabla \rho_2(\mathbf{x}) = \frac{1}{8} (\mathbf{x} - \mathbf{c})$. -/
theorem hasGradientAt_vortexRho2_innerDisk {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ vortexInnerDisk) :
    HasGradientAt vortexRho2 ((1 / 8 : ℝ) • (x - vortexCenter)) x := by
  have hev : vortexRho2 =ᶠ[𝓝 x] fun y ↦ (1 / 16 : ℝ) * ‖y - vortexCenter‖ ^ 2 := by
    filter_upwards [isOpen_vortexInnerDisk.mem_nhds hx] with y hy
    exact vortexRho2_eq_inner_of_le ((mem_vortexInnerDisk_iff.mp hy).le)
  have hg : HasGradientAt (fun y ↦ (1 / 16 : ℝ) * ‖y - vortexCenter‖ ^ 2)
      ((1 / 8 : ℝ) • (x - vortexCenter)) x := by
    have h1 := TauCeti.hasGradientAt_norm_sq_sub vortexCenter x
    have h2 : HasDerivAt (fun u : ℝ ↦ (1 / 16 : ℝ) * u) (1 / 16 : ℝ) (‖x - vortexCenter‖ ^ 2) :=
      (HasDerivAt.const_mul (1 / 16 : ℝ) (hasDerivAt_id (‖x - vortexCenter‖ ^ 2))).congr_deriv
        (mul_one (1 / 16 : ℝ))
    have hcomp := h2.comp_hasGradientAt (g := fun y ↦ ‖y - vortexCenter‖ ^ 2) h1
    have heq :
        (1 / 16 : ℝ) • (2 : ℝ) • (x - vortexCenter) = (1 / 8 : ℝ) • (x - vortexCenter) := by
      rw [← smul_assoc, smul_eq_mul]
      norm_num
    rwa [heq] at hcomp
  exact hg.congr_of_eventuallyEq hev

end HydrostaticAndCentrifugal

/-! ### Well-Preparedness and Stationary Anelastic Incompressible Limit -/

section WellPreparedAndAnelasticLimit

private noncomputable def vortexPerp (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(x - vortexCenter).ofLp 1, -((x - vortexCenter).ofLp 0)]

private lemma vortexPerp_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    (vortexPerp x).ofLp 0 = (x - vortexCenter).ofLp 1 := rfl

private lemma vortexPerp_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    (vortexPerp x).ofLp 1 = -((x - vortexCenter).ofLp 0) := rfl

private lemma inner_sub_vortexPerp (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪x - vortexCenter, vortexPerp x⟫_ℝ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, vortexPerp_apply_zero, vortexPerp_apply_one]
  ring

private lemma hasGradientAt_mul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f g : E → ℝ} {f' g' x : E}
    (hf : HasGradientAt f f' x) (hg : HasGradientAt g g' x) :
    HasGradientAt (fun y ↦ f y * g y) (f x • g' + g x • f') x := by
  rw [hasGradientAt_iff_hasFDerivAt] at hf hg ⊢
  have hmul := hf.mul hg
  have hlin : f x • toDual ℝ E g' + g x • toDual ℝ E f' = toDual ℝ E (f x • g' + g x • f') := by
    simp only [map_add, map_smul]
  rwa [hlin] at hmul

private lemma hasGradientAt_vortexPerp_zero (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (fun y ↦ (vortexPerp y).ofLp 0) (EuclideanSpace.single 1 1) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hfun : (fun y : EuclideanSpace ℝ (Fin 2) ↦ (vortexPerp y).ofLp 0) =
      fun y ↦ (toDual ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace.single 1 1)) y -
        (1 / 2 : ℝ) := by
    ext y
    simp [vortexPerp_apply_zero, toDual_apply_apply, EuclideanSpace.inner_single_left]
  rw [hfun]
  exact (toDual ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace.single 1 1)).hasFDerivAt.sub_const
    (1 / 2 : ℝ)

private lemma hasGradientAt_vortexPerp_one (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (fun y ↦ (vortexPerp y).ofLp 1) (-EuclideanSpace.single 0 1) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hfun : (fun y : EuclideanSpace ℝ (Fin 2) ↦ (vortexPerp y).ofLp 1) =
      fun y ↦ (toDual ℝ (EuclideanSpace ℝ (Fin 2)) (-EuclideanSpace.single 0 1)) y +
        (1 / 2 : ℝ) := by
    ext y
    simp [vortexPerp_apply_one, toDual_apply_apply, EuclideanSpace.inner_single_left]
    ring
  rw [hfun]
  exact (toDual ℝ (EuclideanSpace ℝ (Fin 2)) (-EuclideanSpace.single 0 1)).hasFDerivAt.add_const
    (1 / 2 : ℝ)

private lemma divergence_congr_nhds {d : ℕ}
    {q₁ q₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (h : q₁ =ᶠ[𝓝 x] q₂) :
    divergence q₁ x = divergence q₂ x := by
  rw [divergence_apply, divergence_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : (fun y ↦ (q₁ y).ofLp i) =ᶠ[𝓝 x] fun y ↦ (q₂ y).ofLp i :=
    h.mono fun y hy ↦ by dsimp only; rw [hy]
  rw [hi.fderiv_eq]

private lemma tensorDivergence_congr_nhds {d : ℕ}
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    {u₁ u₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (h : u₁ =ᶠ[𝓝 x] u₂) :
    tensorDivergence ρ u₁ x = tensorDivergence ρ u₂ x := by
  ext j
  rw [tensorDivergence_apply, tensorDivergence_apply]
  refine divergence_congr_nhds ?_
  exact h.mono fun y hy ↦ by dsimp only; rw [hy]

private lemma divergence_smul_vortexPerp {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hf : DifferentiableAt ℝ f x) :
    divergence (fun y ↦ f y • vortexPerp y) x = ⟪∇ f x, vortexPerp x⟫_ℝ := by
  rw [divergence_apply, Fin.sum_univ_two]
  have h0 : HasGradientAt (fun y ↦ f y * (vortexPerp y).ofLp 0)
      (f x • EuclideanSpace.single 1 1 + (vortexPerp x).ofLp 0 • ∇ f x) x :=
    hasGradientAt_mul hf.hasGradientAt (hasGradientAt_vortexPerp_zero x)
  have h1 : HasGradientAt (fun y ↦ f y * (vortexPerp y).ofLp 1)
      (f x • (-EuclideanSpace.single 0 1) + (vortexPerp x).ofLp 1 • ∇ f x) x :=
    hasGradientAt_mul hf.hasGradientAt (hasGradientAt_vortexPerp_one x)
  have hf0 : (fun y ↦ (f y • vortexPerp y).ofLp 0) = fun y ↦ f y * (vortexPerp y).ofLp 0 := rfl
  have hf1 : (fun y ↦ (f y • vortexPerp y).ofLp 1) = fun y ↦ f y * (vortexPerp y).ofLp 1 := rfl
  rw [hf0, hf1, h0.fderiv_apply, h1.fderiv_apply]
  simp only [inner_add_left, inner_smul_left, inner_neg_left,
    EuclideanSpace.inner_single_right, one_mul, RCLike.conj_to_real]
  have hs0 : (EuclideanSpace.single (𝕜 := ℝ) (1 : Fin 2) 1).ofLp 0 = 0 :=
    PiLp.single_eq_of_ne (p := 2) (i := (1 : Fin 2)) (i' := (0 : Fin 2)) (by decide) (1 : ℝ)
  have hs1 : (EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 2) 1).ofLp 1 = 0 :=
    PiLp.single_eq_of_ne (p := 2) (i := (0 : Fin 2)) (i' := (1 : Fin 2)) (by decide) (1 : ℝ)
  rw [hs0, hs1, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma divergence_and_tensorDivergence_radial_vortexPerp
    {ρ₀ ω : EuclideanSpace ℝ (Fin 2) → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)}
    (hu : u₀ =ᶠ[𝓝 x] fun y ↦ ω y • vortexPerp y)
    (hρ_diff : DifferentiableAt ℝ ρ₀ x) (hω_diff : DifferentiableAt ℝ ω x)
    (hρ_rad : ⟪∇ ρ₀ x, vortexPerp x⟫_ℝ = 0) (hω_rad : ⟪∇ ω x, vortexPerp x⟫_ℝ = 0) :
    divergence (fun y ↦ ρ₀ y • u₀ y) x = 0 ∧
      tensorDivergence ρ₀ u₀ x = -(ρ₀ x * ω x ^ 2) • (x - vortexCenter) := by
  have hdiv_congr : (fun y ↦ ρ₀ y • u₀ y) =ᶠ[𝓝 x] fun y ↦ (ρ₀ y * ω y) • vortexPerp y :=
    hu.mono fun y hy ↦ by dsimp only; rw [hy, smul_smul]
  have hρω : HasGradientAt (fun y ↦ ρ₀ y * ω y) (ρ₀ x • ∇ ω x + ω x • ∇ ρ₀ x) x :=
    hasGradientAt_mul hρ_diff.hasGradientAt hω_diff.hasGradientAt
  have hdiv0 : divergence (fun y ↦ ρ₀ y • u₀ y) x = 0 := by
    rw [divergence_congr_nhds hdiv_congr, divergence_smul_vortexPerp hρω.differentiableAt,
      hρω.gradient, inner_add_left, inner_smul_left, inner_smul_left, hω_rad, hρ_rad]
    ring
  refine ⟨hdiv0, ?_⟩
  rw [tensorDivergence_congr_nhds hu]
  ext j
  rw [tensorDivergence_apply]
  have hcomp_congr :
      (fun y ↦ (ρ₀ y * (ω y • vortexPerp y).ofLp j) • (ω y • vortexPerp y)) =
        fun y ↦ ((ρ₀ y * ω y ^ 2) * (vortexPerp y).ofLp j) • vortexPerp y := by
    ext y i
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hcomp_congr]
  have hω2 : HasGradientAt (fun y ↦ ω y * ω y) (ω x • ∇ ω x + ω x • ∇ ω x) x :=
    hasGradientAt_mul hω_diff.hasGradientAt hω_diff.hasGradientAt
  have hh_eq : (fun y ↦ ρ₀ y * ω y ^ 2) = fun y ↦ ρ₀ y * (ω y * ω y) := by
    ext y; ring
  have hh : HasGradientAt (fun y ↦ ρ₀ y * ω y ^ 2)
      (ρ₀ x • (ω x • ∇ ω x + ω x • ∇ ω x) + (ω x * ω x) • ∇ ρ₀ x) x := by
    rw [hh_eq]
    exact hasGradientAt_mul hρ_diff.hasGradientAt hω2
  have hh_rad : ⟪∇ (fun y ↦ ρ₀ y * ω y ^ 2) x, vortexPerp x⟫_ℝ = 0 := by
    rw [hh.gradient, inner_add_left, inner_smul_left, inner_add_left, inner_smul_left,
      inner_smul_left, hω_rad, hρ_rad]
    ring
  have hp_diff : DifferentiableAt ℝ (fun y ↦ (vortexPerp y).ofLp j) x := by
    fin_cases j
    · exact (hasGradientAt_vortexPerp_zero x).differentiableAt
    · exact (hasGradientAt_vortexPerp_one x).differentiableAt
  have hprod := hasGradientAt_mul hh.differentiableAt.hasGradientAt hp_diff.hasGradientAt
  rw [divergence_smul_vortexPerp hprod.differentiableAt, hprod.gradient, inner_add_left,
    inner_smul_left, inner_smul_left, hh_rad, RCLike.conj_to_real, RCLike.conj_to_real,
    mul_zero, add_zero]
  have hpj : ⟪∇ (fun y ↦ (vortexPerp y).ofLp j) x, vortexPerp x⟫_ℝ =
      -((x - vortexCenter).ofLp j) := by
    have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    rcases hj with rfl | rfl
    · rw [(hasGradientAt_vortexPerp_zero x).gradient, EuclideanSpace.inner_single_left,
        RCLike.conj_to_real, one_mul, vortexPerp_apply_one]
    · rw [(hasGradientAt_vortexPerp_one x).gradient, inner_neg_left,
        EuclideanSpace.inner_single_left, RCLike.conj_to_real, one_mul, vortexPerp_apply_zero]
  rw [hpj]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  ring

private lemma isAnelasticLimit_of_vortexFormula
    {x : EuclideanSpace ℝ (Fin 2)} {ω : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : vortexVel =ᶠ[𝓝 x] fun y ↦ ω y • vortexPerp y)
    (hω_diff : DifferentiableAt ℝ ω x)
    (hω_rad : ⟪∇ ω x, vortexPerp x⟫_ℝ = 0)
    (hρ₂_grad : HasGradientAt vortexRho2 (((1 / 2 : ℝ) * ω x ^ 2) • (x - vortexCenter)) x) :
    IsAnelasticIncompressibleLimit 2 vortexPhi vortexRho0 vortexRho2 (fun _ ↦ 0) vortexVel x := by
  have hρ₀_rad : ⟪∇ vortexRho0 x, vortexPerp x⟫_ℝ = 0 := by
    rw [gradient_vortexRho0 x, inner_neg_left, inner_sub_vortexPerp x, neg_zero]
  obtain ⟨hdiv0, htdiv⟩ := divergence_and_tensorDivergence_radial_vortexPerp
    hu (differentiableAt_vortexRho0 x) hω_diff hρ₀_rad hω_rad
  rw [isAnelasticIncompressibleLimit_iff]
  refine ⟨hdiv0, ?_⟩
  have heos : (fun y ↦ vortexRho2 y * isentropicPressureDeriv 2 (vortexRho0 y)) =
      fun y ↦ vortexRho2 y * (2 * vortexRho0 y) := by
    ext y
    rw [isentropicPressureDeriv_apply]
    have hexp : (2 : ℝ) - 1 = 1 := by norm_num
    rw [hexp, Real.rpow_one]
  rw [heos]
  have h2ρ₀ : HasGradientAt (fun y ↦ 2 * vortexRho0 y) (-((2 : ℝ) • (x - vortexCenter))) x := by
    have hd : HasDerivAt (fun u : ℝ ↦ 2 * u) 2 (vortexRho0 x) :=
      (HasDerivAt.const_mul 2 (hasDerivAt_id (vortexRho0 x))).congr_deriv (mul_one 2)
    have hcomp : HasGradientAt (fun y ↦ 2 * vortexRho0 y) ((2 : ℝ) • -(x - vortexCenter)) x :=
      hd.comp_hasGradientAt (g := vortexRho0) (hasGradientAt_vortexRho0 x)
    have heq : (2 : ℝ) • -(x - vortexCenter) = -((2 : ℝ) • (x - vortexCenter)) := by
      rw [smul_neg]
    rwa [heq] at hcomp
  have hgrad_p2 :
      ∇ (fun y ↦ vortexRho2 y * (2 * vortexRho0 y)) x =
        (vortexRho0 x * ω x ^ 2) • (x - vortexCenter) - vortexRho2 x • ∇ vortexPhi x := by
    have hmul := hasGradientAt_mul hρ₂_grad h2ρ₀
    rw [hmul.gradient, gradient_vortexPhi x, smul_neg, add_comm, ← sub_eq_add_neg]
    have hcoeff : (2 * vortexRho0 x) • ((1 / 2 : ℝ) * ω x ^ 2) • (x - vortexCenter) =
        (vortexRho0 x * ω x ^ 2) • (x - vortexCenter) := by
      rw [← smul_assoc, smul_eq_mul]
      congr 1
      ring
    rw [hcoeff]
  rw [zero_add, htdiv, hgrad_p2, neg_smul]
  abel

/-- Well-preparedness of the 2D stationary vortex initial data on the inner disk
`vortexInnerDisk`. -/
theorem vortex_isWellPrepared_innerDisk :
    IsWellPrepared vortexInnerDisk vortexRho0 vortexRho (fun _ ↦ vortexVel)
      vortexRho0 vortexRho2 vortexVel (fun _ ↦ 0) := by
  rw [isWellPrepared_iff]
  refine ⟨fun ε x ↦ rfl, fun ε x ↦ by simp, fun x _ ↦ rfl, fun x hx ↦ ?_⟩
  have hev : vortexVel =ᶠ[𝓝 x] fun y ↦ (1 / 2 : ℝ) • vortexPerp y := by
    filter_upwards [isOpen_vortexInnerDisk.mem_nhds hx] with y hy
    exact vortexVel_eq_inner hy
  have hρ₀_rad : ⟪∇ vortexRho0 x, vortexPerp x⟫_ℝ = 0 := by
    rw [gradient_vortexRho0 x, inner_neg_left, inner_sub_vortexPerp x, neg_zero]
  exact (divergence_and_tensorDivergence_radial_vortexPerp hev
    (differentiableAt_vortexRho0 x) (differentiableAt_const _) hρ₀_rad
    (by simp)).1

/-- Well-preparedness of the 2D stationary vortex initial data on the shear annulus
`vortexAnnulus`. -/
theorem vortex_isWellPrepared_annulus :
    IsWellPrepared vortexAnnulus vortexRho0 vortexRho (fun _ ↦ vortexVel)
      vortexRho0 vortexRho2 vortexVel (fun _ ↦ 0) := by
  rw [isWellPrepared_iff]
  refine ⟨fun ε x ↦ rfl, fun ε x ↦ by simp, fun x _ ↦ rfl, fun x hx ↦ ?_⟩
  have hxc : x ≠ vortexCenter := by
    intro h
    have hr := (mem_vortexAnnulus_iff.mp hx).1
    rw [h, vortexRadius_apply, sub_self, norm_zero] at hr
    linarith
  have hrpos : 0 < vortexRadius x :=
    lt_of_lt_of_le (by norm_num) (mem_vortexAnnulus_iff.mp hx).1.le
  let ω : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ 1 / (5 * vortexRadius y) - 1 / 2
  have hev : vortexVel =ᶠ[𝓝 x] fun y ↦ ω y • vortexPerp y := by
    filter_upwards [isOpen_vortexAnnulus.mem_nhds hx] with y hy
    have hy_mem := mem_vortexAnnulus_iff.mp hy
    rw [vortexVel_apply, vortexThetaVel_of_one_fifth_lt_le_two_fifths hy_mem.1 hy_mem.2.le]
    have hy0 : vortexRadius y ≠ 0 := by linarith [hy_mem.1]
    have hcoeff : (1 / 5 - (1 / 2 : ℝ) * vortexRadius y) / vortexRadius y = ω y := by
      simp only [ω]
      field_simp [hy0]
    rw [hcoeff]
    rfl
  have hω_deriv : HasDerivAt (fun r : ℝ ↦ 1 / (5 * r) - 1 / 2)
      (-(1 / (5 * vortexRadius x ^ 2))) (vortexRadius x) := by
    have hfun : (fun r : ℝ ↦ 1 / (5 * r) - 1 / 2) = fun r : ℝ ↦ (1 / 5 : ℝ) * r⁻¹ - 1 / 2 := by
      ext r; ring
    rw [hfun]
    have hinv := (hasDerivAt_inv hrpos.ne').const_mul (1 / 5 : ℝ)
    exact (hinv.sub_const (1 / 2 : ℝ)).congr_deriv (by field_simp [hrpos.ne'])
  have hω_grad : HasGradientAt ω
      (-(1 / (5 * vortexRadius x ^ 2)) • (1 / vortexRadius x) • (x - vortexCenter)) x :=
    hω_deriv.comp_hasGradientAt (g := vortexRadius) (hasGradientAt_vortexRadius hxc)
  have hω_rad : ⟪∇ ω x, vortexPerp x⟫_ℝ = 0 := by
    rw [hω_grad.gradient, inner_smul_left, inner_smul_left, inner_sub_vortexPerp x]
    ring
  have hρ₀_rad : ⟪∇ vortexRho0 x, vortexPerp x⟫_ℝ = 0 := by
    rw [gradient_vortexRho0 x, inner_neg_left, inner_sub_vortexPerp x, neg_zero]
  exact (divergence_and_tensorDivergence_radial_vortexPerp hev
    (differentiableAt_vortexRho0 x) hω_grad.differentiableAt hρ₀_rad hω_rad).1

/-- Well-preparedness of the 2D stationary vortex initial data on the outer region
`vortexOuterRegion`. -/
theorem vortex_isWellPrepared_outerRegion :
    IsWellPrepared vortexOuterRegion vortexRho0 vortexRho (fun _ ↦ vortexVel)
      vortexRho0 vortexRho2 vortexVel (fun _ ↦ 0) := by
  rw [isWellPrepared_iff]
  refine ⟨fun ε x ↦ rfl, fun ε x ↦ by simp, fun x _ ↦ rfl, fun x hx ↦ ?_⟩
  have hev : vortexVel =ᶠ[𝓝 x] fun y ↦ (0 : ℝ) • vortexPerp y := by
    filter_upwards [isOpen_vortexOuterRegion.mem_nhds hx] with y hy
    rw [vortexVel_eq_zero_of_mem_outerRegion hy, zero_smul]
  have hρ₀_rad : ⟪∇ vortexRho0 x, vortexPerp x⟫_ℝ = 0 := by
    rw [gradient_vortexRho0 x, inner_neg_left, inner_sub_vortexPerp x, neg_zero]
  exact (divergence_and_tensorDivergence_radial_vortexPerp hev
    (differentiableAt_vortexRho0 x) (differentiableAt_const _) hρ₀_rad
    (by simp)).1

/-- Well-preparedness of the 2D stationary vortex initial data across
all three smooth regions `vortexInnerDisk ∪ vortexAnnulus ∪ vortexOuterRegion`. -/
theorem vortex_isWellPrepared_on_smoothRegions :
    IsWellPrepared (vortexInnerDisk ∪ vortexAnnulus ∪ vortexOuterRegion)
      vortexRho0 vortexRho (fun _ ↦ vortexVel) vortexRho0 vortexRho2 vortexVel (fun _ ↦ 0) := by
  rw [isWellPrepared_iff]
  refine ⟨fun ε x ↦ rfl, fun ε x ↦ by simp, fun x _ ↦ rfl, fun x hx ↦ ?_⟩
  rcases hx with (hx | hx) | hx
  · exact (isWellPrepared_iff.mp vortex_isWellPrepared_innerDisk).2.2.2 x hx
  · exact (isWellPrepared_iff.mp vortex_isWellPrepared_annulus).2.2.2 x hx
  · exact (isWellPrepared_iff.mp vortex_isWellPrepared_outerRegion).2.2.2 x hx

/-- Stationary anelastic incompressible limit verification on `vortexInnerDisk`. -/
theorem vortex_isAnelasticIncompressibleLimit_innerDisk :
    ∀ x ∈ vortexInnerDisk,
      IsAnelasticIncompressibleLimit 2 vortexPhi vortexRho0 vortexRho2
        (fun _ ↦ 0) vortexVel x := by
  intro x hx
  have hev : vortexVel =ᶠ[𝓝 x] fun y ↦ (1 / 2 : ℝ) • vortexPerp y := by
    filter_upwards [isOpen_vortexInnerDisk.mem_nhds hx] with y hy
    exact vortexVel_eq_inner hy
  have hρ₂ :
      HasGradientAt vortexRho2 (((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ 2) • (x - vortexCenter)) x := by
    have hbase := hasGradientAt_vortexRho2_innerDisk hx
    have heq : (1 / 8 : ℝ) • (x - vortexCenter) =
        ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ 2) • (x - vortexCenter) := by
      congr 1; norm_num
    rwa [heq] at hbase
  exact isAnelasticLimit_of_vortexFormula hev (differentiableAt_const _) (by simp) hρ₂

/-- Stationary anelastic incompressible limit verification on `vortexAnnulus`. -/
theorem vortex_isAnelasticIncompressibleLimit_annulus :
    ∀ x ∈ vortexAnnulus,
      IsAnelasticIncompressibleLimit 2 vortexPhi vortexRho0 vortexRho2
        (fun _ ↦ 0) vortexVel x := by
  intro x hx
  have hxc : x ≠ vortexCenter := by
    intro h
    have hr := (mem_vortexAnnulus_iff.mp hx).1
    rw [h, vortexRadius_apply, sub_self, norm_zero] at hr
    linarith
  have hrpos : 0 < vortexRadius x :=
    lt_of_lt_of_le (by norm_num) (mem_vortexAnnulus_iff.mp hx).1.le
  let ω : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ 1 / (5 * vortexRadius y) - 1 / 2
  have hev : vortexVel =ᶠ[𝓝 x] fun y ↦ ω y • vortexPerp y := by
    filter_upwards [isOpen_vortexAnnulus.mem_nhds hx] with y hy
    have hy_mem := mem_vortexAnnulus_iff.mp hy
    rw [vortexVel_apply, vortexThetaVel_of_one_fifth_lt_le_two_fifths hy_mem.1 hy_mem.2.le]
    have hy0 : vortexRadius y ≠ 0 := by linarith [hy_mem.1]
    have hcoeff : (1 / 5 - (1 / 2 : ℝ) * vortexRadius y) / vortexRadius y = ω y := by
      simp only [ω]
      field_simp [hy0]
    rw [hcoeff]
    rfl
  have hω_deriv : HasDerivAt (fun r : ℝ ↦ 1 / (5 * r) - 1 / 2)
      (-(1 / (5 * vortexRadius x ^ 2))) (vortexRadius x) := by
    have hfun : (fun r : ℝ ↦ 1 / (5 * r) - 1 / 2) = fun r : ℝ ↦ (1 / 5 : ℝ) * r⁻¹ - 1 / 2 := by
      ext r; ring
    rw [hfun]
    have hinv := (hasDerivAt_inv hrpos.ne').const_mul (1 / 5 : ℝ)
    exact (hinv.sub_const (1 / 2 : ℝ)).congr_deriv (by field_simp [hrpos.ne'])
  have hω_grad : HasGradientAt ω
      (-(1 / (5 * vortexRadius x ^ 2)) • (1 / vortexRadius x) • (x - vortexCenter)) x :=
    hω_deriv.comp_hasGradientAt (g := vortexRadius) (hasGradientAt_vortexRadius hxc)
  have hω_rad : ⟪∇ ω x, vortexPerp x⟫_ℝ = 0 := by
    rw [hω_grad.gradient, inner_smul_left, inner_smul_left, inner_sub_vortexPerp x]
    ring
  have hρ₂ : HasGradientAt vortexRho2 (((1 / 2 : ℝ) * ω x ^ 2) • (x - vortexCenter)) x := by
    have hx_mem := mem_vortexAnnulus_iff.mp hx
    have hbase := hasGradientAt_vortexRho2_of_ne_center hxc
    have hcoeff :
        ((1 / 2 : ℝ) * (vortexThetaVel (vortexRadius x) ^ 2 / vortexRadius x ^ 2)) •
            (x - vortexCenter) =
          ((1 / 2 : ℝ) * ω x ^ 2) • (x - vortexCenter) := by
      rw [vortexThetaVel_of_one_fifth_lt_le_two_fifths hx_mem.1 hx_mem.2.le]
      congr 1
      simp only [ω]
      field_simp [hrpos.ne']
    rwa [hcoeff] at hbase
  exact isAnelasticLimit_of_vortexFormula hev hω_grad.differentiableAt hω_rad hρ₂

/-- Stationary anelastic incompressible limit verification on `vortexOuterRegion`. -/
theorem vortex_isAnelasticIncompressibleLimit_outerRegion :
    ∀ x ∈ vortexOuterRegion,
      IsAnelasticIncompressibleLimit 2 vortexPhi vortexRho0 vortexRho2
        (fun _ ↦ 0) vortexVel x := by
  intro x hx
  have hxc : x ≠ vortexCenter := by
    intro h
    have hr := (mem_vortexOuterRegion_iff.mp hx).1
    rw [h, vortexRadius_apply, sub_self, norm_zero] at hr
    linarith
  have hev : vortexVel =ᶠ[𝓝 x] fun y ↦ (0 : ℝ) • vortexPerp y := by
    filter_upwards [isOpen_vortexOuterRegion.mem_nhds hx] with y hy
    rw [vortexVel_eq_zero_of_mem_outerRegion hy, zero_smul]
  have hρ₂ : HasGradientAt vortexRho2 (((1 / 2 : ℝ) * (0 : ℝ) ^ 2) • (x - vortexCenter)) x := by
    have hbase := hasGradientAt_vortexRho2_of_ne_center hxc
    have hcoeff :
        ((1 / 2 : ℝ) * (vortexThetaVel (vortexRadius x) ^ 2 / vortexRadius x ^ 2)) •
            (x - vortexCenter) =
          ((1 / 2 : ℝ) * (0 : ℝ) ^ 2) • (x - vortexCenter) := by
      rw [vortexThetaVel_of_two_fifths_lt (mem_vortexOuterRegion_iff.mp hx).1]
      simp
    rwa [hcoeff] at hbase
  exact isAnelasticLimit_of_vortexFormula hev (differentiableAt_const _) (by simp) hρ₂

/-- The 2D stationary vortex solves the stationary anelastic incompressible limit system
(`IsAnelasticIncompressibleLimit`, `\label{eq:ane_lim_div}`–`\label{eq:ane_lim_mom}`) at every
point of the three open smooth regions `vortexInnerDisk ∪ vortexAnnulus ∪ vortexOuterRegion`. -/
theorem vortex_isAnelasticIncompressibleLimit :
    ∀ x ∈ vortexInnerDisk ∪ vortexAnnulus ∪ vortexOuterRegion,
      IsAnelasticIncompressibleLimit 2 vortexPhi vortexRho0 vortexRho2
        (fun _ ↦ 0) vortexVel x := by
  intro x hx
  rcases hx with (hx | hx) | hx
  · exact vortex_isAnelasticIncompressibleLimit_innerDisk x hx
  · exact vortex_isAnelasticIncompressibleLimit_annulus x hx
  · exact vortex_isAnelasticIncompressibleLimit_outerRegion x hx

/-- Intended-domain joint non-vacuity check: at $\mathbf{x}_0 = (3/5, 1/2)$ inside
`vortexInnerDisk ∩ [0, 1]^2`, all vortex hypotheses hold simultaneously with nontrivial velocity
$\mathbf{u}(\mathbf{x}_0) \neq 0$, nontrivial potential $\phi(\mathbf{x}_0) \neq 0$, positive
density $\rho_0(\mathbf{x}_0) > 0$, hydrostatic balance, well-preparedness, and the stationary
anelastic incompressible limit equations. -/
theorem vortex_nonvacuous_anelasticLimit :
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 5, 1 / 2]
    x₀ ∈ vortexInnerDisk ∧
    x₀ ∈ WithLp.toLp 2 '' Set.Icc (fun _ ↦ (0 : ℝ)) (fun _ ↦ 1) ∧
    vortexVel x₀ ≠ 0 ∧
    vortexPhi x₀ ≠ 0 ∧
    0 < vortexRho0 x₀ ∧
    IsHydrostaticBalance 2 vortexPhi vortexRho0 x₀ ∧
    IsWellPrepared (vortexInnerDisk ∪ vortexAnnulus ∪ vortexOuterRegion)
      vortexRho0 vortexRho (fun _ ↦ vortexVel) vortexRho0 vortexRho2 vortexVel (fun _ ↦ 0) ∧
    IsAnelasticIncompressibleLimit 2 vortexPhi vortexRho0 vortexRho2
      (fun _ ↦ 0) vortexVel x₀ := by
  dsimp only
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 5, 1 / 2]
  have hsq : vortexRadius x₀ ^ 2 = (1 / 10 : ℝ) ^ 2 := by
    rw [vortexRadius_sq]
    have hc0 : x₀.ofLp 0 = 3 / 5 := rfl
    have hc1 : x₀.ofLp 1 = 1 / 2 := rfl
    rw [hc0, hc1]
    norm_num
  have hr : vortexRadius x₀ = 1 / 10 := by
    have hrt : Real.sqrt (vortexRadius x₀ ^ 2) = Real.sqrt ((1 / 10 : ℝ) ^ 2) := by rw [hsq]
    rwa [Real.sqrt_sq (vortexRadius_nonneg x₀), Real.sqrt_sq (by norm_num)] at hrt
  have hdisk : x₀ ∈ vortexInnerDisk := by
    rw [mem_vortexInnerDisk_iff, hr]
    norm_num
  have hbox : x₀ ∈ WithLp.toLp 2 '' Set.Icc (fun _ ↦ (0 : ℝ)) (fun _ ↦ 1) := by
    refine ⟨![3 / 5, 1 / 2], ⟨?_, ?_⟩, rfl⟩
    · intro i; fin_cases i <;> norm_num
    · intro i; fin_cases i <;> norm_num
  have hvel : vortexVel x₀ ≠ 0 := by
    intro h0
    have hcomp := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) h0
    rw [vortexVel_eq_inner hdisk] at hcomp
    have hc0 : x₀.ofLp 0 = 3 / 5 := rfl
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_zero, Pi.zero_apply,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, WithLp.ofLp_sub, Pi.sub_apply] at hcomp
    rw [hc0, vortexCenter_apply 0] at hcomp
    norm_num at hcomp
  have hphi : vortexPhi x₀ ≠ 0 := by
    rw [vortexPhi_apply, hsq]
    norm_num
  have hrho : 0 < vortexRho0 x₀ := (vortexRho0_pos_on_unitSquare x₀ hbox).2
  exact ⟨hdisk, hbox, hvel, hphi, hrho, vortexRho0_isHydrostaticBalance x₀,
    vortex_isWellPrepared_on_smoothRegions,
    vortex_isAnelasticIncompressibleLimit_innerDisk x₀ hdisk⟩

/-- Non-vacuity of the shear annulus and outer quiescent region inside $[0, 1]^2$:
$\mathbf{x}_1 = (4/5, 1/2) \in \text{vortexAnnulus} \cap [0, 1]^2$ with $\mathbf{u}(\mathbf{x}_1)
\neq 0$, and $\mathbf{x}_2 = (1, 1/2) \in \text{vortexOuterRegion} \cap [0, 1]^2$ with
$\rho_0(\mathbf{x}_2) > 0$. -/
theorem vortex_nonvacuous_annulus_and_outer :
    let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4 / 5, 1 / 2]
    let x₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1 / 2]
    x₁ ∈ vortexAnnulus ∧
    x₁ ∈ WithLp.toLp 2 '' Set.Icc (fun _ ↦ (0 : ℝ)) (fun _ ↦ 1) ∧
    vortexVel x₁ ≠ 0 ∧
    x₂ ∈ vortexOuterRegion ∧
    x₂ ∈ WithLp.toLp 2 '' Set.Icc (fun _ ↦ (0 : ℝ)) (fun _ ↦ 1) ∧
    0 < vortexRho0 x₂ := by
  dsimp only
  let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4 / 5, 1 / 2]
  let x₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1 / 2]
  have hr₁ : vortexRadius x₁ = 3 / 10 := by
    have hsq : vortexRadius x₁ ^ 2 = (3 / 10 : ℝ) ^ 2 := by
      rw [vortexRadius_sq]
      have h0 : x₁.ofLp 0 = 4 / 5 := rfl
      have h1 : x₁.ofLp 1 = 1 / 2 := rfl
      rw [h0, h1]
      norm_num
    have hrt : Real.sqrt (vortexRadius x₁ ^ 2) = Real.sqrt ((3 / 10 : ℝ) ^ 2) := by rw [hsq]
    rwa [Real.sqrt_sq (vortexRadius_nonneg x₁), Real.sqrt_sq (by norm_num)] at hrt
  have hr₂ : vortexRadius x₂ = 1 / 2 := by
    have hsq : vortexRadius x₂ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
      rw [vortexRadius_sq]
      have h0 : x₂.ofLp 0 = 1 := rfl
      have h1 : x₂.ofLp 1 = 1 / 2 := rfl
      rw [h0, h1]
      norm_num
    have hrt : Real.sqrt (vortexRadius x₂ ^ 2) = Real.sqrt ((1 / 2 : ℝ) ^ 2) := by rw [hsq]
    rwa [Real.sqrt_sq (vortexRadius_nonneg x₂), Real.sqrt_sq (by norm_num)] at hrt
  have hann : x₁ ∈ vortexAnnulus := by
    rw [mem_vortexAnnulus_iff, hr₁]
    constructor <;> norm_num
  have hbox₁ : x₁ ∈ WithLp.toLp 2 '' Set.Icc (fun _ ↦ (0 : ℝ)) (fun _ ↦ 1) := by
    refine ⟨![4 / 5, 1 / 2], ⟨?_, ?_⟩, rfl⟩
    · intro i; fin_cases i <;> norm_num
    · intro i; fin_cases i <;> norm_num
  have hvel₁ : vortexVel x₁ ≠ 0 := by
    intro h0
    have hcomp := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) h0
    rw [vortexVel_apply, hr₁,
      vortexThetaVel_of_one_fifth_lt_le_two_fifths (by norm_num) (by norm_num)] at hcomp
    have h0' : x₁.ofLp 0 = 4 / 5 := rfl
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_zero, Pi.zero_apply,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, WithLp.ofLp_sub, Pi.sub_apply] at hcomp
    rw [h0', vortexCenter_apply 0] at hcomp
    norm_num at hcomp
  have hbox₂ : x₂ ∈ WithLp.toLp 2 '' Set.Icc (fun _ ↦ (0 : ℝ)) (fun _ ↦ 1) := by
    refine ⟨![1, 1 / 2], ⟨?_, ?_⟩, rfl⟩
    · intro i; fin_cases i <;> norm_num
    · intro i; fin_cases i <;> norm_num
  have hout : x₂ ∈ vortexOuterRegion := by
    rw [mem_vortexOuterRegion_iff, hr₂]
    refine ⟨by norm_num, ?_⟩
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  exact ⟨hann, hbox₁, hvel₁, hout, hbox₂, (vortexRho0_pos_on_unitSquare x₂ hbox₂).2⟩

end WellPreparedAndAnelasticLimit

end Papers.arxiv_2604_11573
