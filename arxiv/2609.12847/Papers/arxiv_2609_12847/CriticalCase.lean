module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingbo Dou, Yunyun Hu, and Keqing Peng,
   "Classification of solutions to the Liouville equation with a nonlinear Robin boundary
   condition on the unit disk", arXiv:2609.12847, https://arxiv.org/abs/2609.12847. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_12847.Basic
public import TauCeti.Analysis.Complex.Conformal.UnitDisc.Automorphism.Parametrization
import Mathlib.Analysis.Complex.Arg
import TauCeti.Analysis.Complex.LogOneAddNormSq

/-!
# Classification of Critical Solutions (`λ = 1`) and Spherical Bubbles

Canonical boundary extension of disk automorphisms `ψ ∈ Aut(𝔻)`, explicit critical bubble
solutions `u(z) = log (2 R |ψ'(z)| / (1 + R² |ψ(z)|²))` with `R = √2 - 1`, algebraic
classification from affine normalized spinors (`Y(z) = A₀ + A₁ z`), direct PDE and boundary
verification, uniqueness modulo rotations, and equivalence with the explicit spherical bubble
representation for Jingbo Dou, Yunyun Hu, and Keqing Peng, *Classification of solutions to the
Liouville equation with a nonlinear Robin boundary condition on the unit disk*
(`arXiv:2609.12847`).

## Main declarations

- **Canonical extension of disk automorphisms and critical bubbles**:
  `Papers.arxiv_2609_12847.unitDiscAutExt`, `Papers.arxiv_2609_12847.criticalRadius`,
  `Papers.arxiv_2609_12847.criticalBubble`, `Papers.arxiv_2609_12847.sphericalBubble`,
  `Papers.arxiv_2609_12847.unitDiscAutExt_coe_unitDisc`,
  `Papers.arxiv_2609_12847.isAInfty_unitDiscAutExt`,
  `Papers.arxiv_2609_12847.deriv_unitDiscAutExt_ne_zero_of_mem_closedBall`,
  `Papers.arxiv_2609_12847.norm_unitDiscAutExt_eq_one_of_mem_sphere`,
  `Papers.arxiv_2609_12847.norm_unitDiscAutExt_lt_one_of_mem_ball`,
  `Papers.arxiv_2609_12847.holoDerivWithin_unitDiscAutExt_eq_deriv`,
  `Papers.arxiv_2609_12847.unitDiscAutExt_mul_of_mem_ball`,
  `Papers.arxiv_2609_12847.unitDiscAutExt_inv_apply_of_mem_ball`.
- **Classification from affine spinors (`λ = 1`)**:
  `Papers.arxiv_2609_12847.affine_spinor_critical_classification`.
- **Converse verification (`λ = 1`)**:
  `Papers.arxiv_2609_12847.isLiouvilleRobinSol_criticalBubble`,
  `Papers.arxiv_2609_12847.radialDeriv_comp_unitDiscAutExt_of_mem_sphere`,
  `Papers.arxiv_2609_12847.radialDeriv_log_norm_deriv_unitDiscAutExt_of_mem_sphere`.
- **Uniqueness modulo rotations**:
  `Papers.arxiv_2609_12847.criticalBubble_eq_iff_rotation`,
  `Papers.arxiv_2609_12847.criticalBubble_eq_of_rotation`,
  `Papers.arxiv_2609_12847.exists_rotation_of_criticalBubble_eq_on_ball`,
  `Papers.arxiv_2609_12847.exists_rotation_of_criticalBubble_eq_on_closedBall`.
- **Spherical bubble equivalence (Remark 1.4)**:
  `Papers.arxiv_2609_12847.criticalBubble_eq_sphericalBubble`,
  `Papers.arxiv_2609_12847.exists_sphericalBubble_of_criticalBubble`,
  `Papers.arxiv_2609_12847.exists_criticalBubble_of_sphericalBubble`.

## Source correspondence

- Theorem 1.3:
  `Papers.arxiv_2609_12847.criticalRadius`, `Papers.arxiv_2609_12847.criticalBubble`,
  `Papers.arxiv_2609_12847.affine_spinor_critical_classification` (Steps 1–2),
  `Papers.arxiv_2609_12847.isLiouvilleRobinSol_criticalBubble` (Step 3),
  `Papers.arxiv_2609_12847.criticalBubble_eq_iff_rotation` (Step 4).
- Section 3 equations `\label{h-differ-comp}` and `\label{log-differ}`:
  `Papers.arxiv_2609_12847.radialDeriv_comp_unitDiscAutExt_of_mem_sphere`,
  `Papers.arxiv_2609_12847.radialDeriv_log_norm_deriv_unitDiscAutExt_of_mem_sphere`.
- Remark 1.4 (explicit spherical bubble representation):
  `Papers.arxiv_2609_12847.sphericalBubble`,
  `Papers.arxiv_2609_12847.criticalBubble_eq_sphericalBubble`,
  `Papers.arxiv_2609_12847.exists_sphericalBubble_of_criticalBubble`,
  `Papers.arxiv_2609_12847.exists_criticalBubble_of_sphericalBubble`.

## Formalization Notes

None.
-/

public section

open Filter InnerProductSpace Metric Set Topology
open scoped ContDiff ComplexConjugate Laplacian

namespace Papers.arxiv_2609_12847

private lemma norm_one_sub_conj_mul_ne_zero_of_mem_closedBall (a : Complex.UnitDisc)
    {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    1 - (starRingEnd ℂ) (a : ℂ) * z ≠ 0 :=
  TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
    (mem_closedBall_zero_iff.mp hz) a.norm_lt_one

private lemma norm_one_sub_conj_mul_pos_of_mem_closedBall (a : Complex.UnitDisc)
    {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    0 < ‖1 - (starRingEnd ℂ) (a : ℂ) * z‖ :=
  norm_pos_iff.mpr (norm_one_sub_conj_mul_ne_zero_of_mem_closedBall a hz)

private lemma one_sub_sq_norm_unitDisc_pos (a : Complex.UnitDisc) :
    0 < 1 - ‖(a : ℂ)‖ ^ 2 :=
  TauCeti.one_sub_sq_norm_pos_of_norm_lt_one a.norm_lt_one

private lemma norm_exp_I_mul_ofReal_crit (θ : ℝ) : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
  rw [mul_comm]
  exact Complex.norm_exp_ofReal_mul_I θ

private lemma circle_exists_exp_I_mul (u : Circle) :
    ∃ θ : ℝ, (u : ℂ) = Complex.exp (Complex.I * (θ : ℂ)) := by
  refine ⟨(u : ℂ).arg, ?_⟩
  have h := Complex.norm_mul_exp_arg_mul_I (u : ℂ)
  rw [Circle.norm_coe, Complex.ofReal_one, one_mul, mul_comm] at h
  exact h.symm

/-! ### 1. Canonical boundary extension of `ψ ∈ Aut(𝔻)` and critical bubbles -/

/-- Canonical holomorphic extension of a unit-disk automorphism `ψ ∈ Aut(𝔻)` to the complex plane
away from its single pole, defined via `TauCeti.unitDiscAutEquivProd` by
`z ↦ u * (z - a) / (1 - conj a * z)`. On `closedBall 0 1` (and an open neighborhood thereof),
this is the unique holomorphic extension of `ψ`. -/
noncomputable def unitDiscAutExt (ψ : TauCeti.unitDiscAut) (z : ℂ) : ℂ :=
  let p := TauCeti.unitDiscAutEquivProd ψ
  (p.1 : ℂ) * ((z - (p.2 : ℂ)) / (1 - (starRingEnd ℂ) (p.2 : ℂ) * z))

theorem unitDiscAutExt_def (ψ : TauCeti.unitDiscAut) (z : ℂ) :
    unitDiscAutExt ψ z =
      ((TauCeti.unitDiscAutEquivProd ψ).1 : ℂ) *
        ((z - ((TauCeti.unitDiscAutEquivProd ψ).2 : ℂ)) /
          (1 - (starRingEnd ℂ) ((TauCeti.unitDiscAutEquivProd ψ).2 : ℂ) * z)) :=
  (rfl)

/-- The critical radius `R = √2 - 1 = tan (π / 8)` appearing in the `λ = 1` classification. -/
noncomputable def criticalRadius : ℝ :=
  Real.sqrt 2 - 1

theorem criticalRadius_def : criticalRadius = Real.sqrt 2 - 1 :=
  (rfl)

/-- The critical `λ = 1` Liouville-Robin bubble determined by `ψ ∈ Aut(𝔻)`:
`u(z) = log (2 R |ψ'(z)| / (1 + R² |ψ(z)|²))` where `R = √2 - 1`. -/
noncomputable def criticalBubble (ψ : TauCeti.unitDiscAut) (z : ℂ) : ℝ :=
  Real.log (2 * criticalRadius * ‖deriv (unitDiscAutExt ψ) z‖ /
    (1 + criticalRadius ^ 2 * ‖unitDiscAutExt ψ z‖ ^ 2))

theorem criticalBubble_def (ψ : TauCeti.unitDiscAut) (z : ℂ) :
    criticalBubble ψ z =
      Real.log (2 * criticalRadius * ‖deriv (unitDiscAutExt ψ) z‖ /
        (1 + criticalRadius ^ 2 * ‖unitDiscAutExt ψ z‖ ^ 2)) :=
  (rfl)

/-- Standard spherical bubble `z ↦ log (2 μ / (‖z - x₀‖² + μ²))` on `ℂ`. -/
noncomputable def sphericalBubble (x₀ : ℂ) (μ : ℝ) (z : ℂ) : ℝ :=
  Real.log (2 * μ / (‖z - x₀‖ ^ 2 + μ ^ 2))

theorem sphericalBubble_def (x₀ : ℂ) (μ : ℝ) (z : ℂ) :
    sphericalBubble x₀ μ z = Real.log (2 * μ / (‖z - x₀‖ ^ 2 + μ ^ 2)) :=
  (rfl)

/-- Positivity of `criticalRadius = √2 - 1`. -/
theorem criticalRadius_pos : 0 < criticalRadius := by
  rw [criticalRadius_def]
  have hsq : (1 : ℝ) < Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  linarith

/-- Quadratic identity `R² + 2 R - 1 = 0` satisfied by `R = √2 - 1`. -/
theorem criticalRadius_sq_add_two_mul : criticalRadius ^ 2 + 2 * criticalRadius = 1 := by
  rw [criticalRadius_def]
  linear_combination Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)

/-- Identity `1 + R² = 2 √2 R` for `R = √2 - 1`. -/
theorem one_add_criticalRadius_sq :
    1 + criticalRadius ^ 2 = 2 * Real.sqrt 2 * criticalRadius := by
  rw [criticalRadius_def]
  linear_combination -Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)

/-- Identity `1 - R² = 2 R` for `R = √2 - 1`. -/
theorem one_sub_criticalRadius_sq :
    1 - criticalRadius ^ 2 = 2 * criticalRadius := by
  linarith [criticalRadius_sq_add_two_mul]

/-- The critical radius `R = √2 - 1` satisfies the radial compatibility equation at `λ = 1`. -/
theorem radialParamEq_one_criticalRadius : radialParamEq 1 criticalRadius := by
  rw [radialParamEq_iff]
  linarith [criticalRadius_sq_add_two_mul]

/-- Explicit formula for `unitDiscAutExt` on the standard automorphism associated with `(u, a)`. -/
@[simp]
theorem unitDiscAutExt_symm_param (u : Circle) (a : Complex.UnitDisc) (z : ℂ) :
    unitDiscAutExt (TauCeti.unitDiscAutEquivProd.symm (u, a)) z =
      (u : ℂ) * ((z - (a : ℂ)) / (1 - (starRingEnd ℂ) (a : ℂ) * z)) := by
  rw [unitDiscAutExt_def, Equiv.apply_symm_apply]

/-- On the open unit disk `Complex.UnitDisc`, `unitDiscAutExt ψ` agrees with `ψ`. -/
@[simp]
theorem unitDiscAutExt_coe_unitDisc (ψ : TauCeti.unitDiscAut) (z : Complex.UnitDisc) :
    unitDiscAutExt ψ (z : ℂ) = ((ψ.1 z : Complex.UnitDisc) : ℂ) := by
  have hspec : (ψ : Equiv.Perm Complex.UnitDisc) =
      TauCeti.unitDiscStandardAutomorphismEquiv
        (TauCeti.unitDiscAutEquivProd ψ).1 (TauCeti.unitDiscAutEquivProd ψ).2 :=
    TauCeti.unitDiscAutEquivProd_eq_iff.mp rfl
  rw [unitDiscAutExt_def, hspec, TauCeti.coe_unitDiscStandardAutomorphismEquiv_apply]

/-- Pointwise complex derivative of `unitDiscAutExt ψ` wherever its denominator is nonzero. -/
theorem hasDerivAt_unitDiscAutExt (ψ : TauCeti.unitDiscAut) {z : ℂ}
    (hz : 1 - (starRingEnd ℂ) ((TauCeti.unitDiscAutEquivProd ψ).2 : ℂ) * z ≠ 0) :
    HasDerivAt (unitDiscAutExt ψ)
      (((TauCeti.unitDiscAutEquivProd ψ).1 : ℂ) *
        ((1 - (starRingEnd ℂ) ((TauCeti.unitDiscAutEquivProd ψ).2 : ℂ) *
          ((TauCeti.unitDiscAutEquivProd ψ).2 : ℂ)) /
          (1 - (starRingEnd ℂ) ((TauCeti.unitDiscAutEquivProd ψ).2 : ℂ) * z) ^ 2)) z := by
  set p := TauCeti.unitDiscAutEquivProd ψ
  have hfun : unitDiscAutExt ψ =
      fun w : ℂ ↦ (p.1 : ℂ) * ((w - (p.2 : ℂ)) / (1 - (starRingEnd ℂ) (p.2 : ℂ) * w)) :=
    funext (unitDiscAutExt_def ψ)
  rw [hfun]
  exact (TauCeti.hasDerivAt_unitDiscMoebiusFormula (p.2 : ℂ) z hz).const_mul (p.1 : ℂ)

/-- Complex derivative formula for `unitDiscAutExt ψ` on the closed unit disk. -/
theorem deriv_unitDiscAutExt_of_mem_closedBall (ψ : TauCeti.unitDiscAut) {z : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    deriv (unitDiscAutExt ψ) z =
      ((TauCeti.unitDiscAutEquivProd ψ).1 : ℂ) *
        (((1 - ‖((TauCeti.unitDiscAutEquivProd ψ).2 : ℂ)‖ ^ 2 : ℝ) : ℂ) /
          (1 - (starRingEnd ℂ) ((TauCeti.unitDiscAutEquivProd ψ).2 : ℂ) * z) ^ 2) := by
  set p := TauCeti.unitDiscAutEquivProd ψ
  have hden := norm_one_sub_conj_mul_ne_zero_of_mem_closedBall p.2 hz
  rw [(hasDerivAt_unitDiscAutExt ψ hden).deriv]
  have hconj : (starRingEnd ℂ) (p.2 : ℂ) * (p.2 : ℂ) = ((‖(p.2 : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.conj_mul', Complex.ofReal_pow]
  rw [hconj, Complex.ofReal_sub, Complex.ofReal_one]

/-- Modulus of the complex derivative of `unitDiscAutExt ψ` on the closed unit disk:
`‖ψ'(z)‖ = (1 - ‖a‖²) / ‖1 - conj a * z‖²`. -/
theorem norm_deriv_unitDiscAutExt_of_mem_closedBall (ψ : TauCeti.unitDiscAut) {z : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    ‖deriv (unitDiscAutExt ψ) z‖ =
      (1 - ‖((TauCeti.unitDiscAutEquivProd ψ).2 : ℂ)‖ ^ 2) /
        ‖1 - (starRingEnd ℂ) ((TauCeti.unitDiscAutEquivProd ψ).2 : ℂ) * z‖ ^ 2 := by
  set p := TauCeti.unitDiscAutEquivProd ψ
  rw [deriv_unitDiscAutExt_of_mem_closedBall ψ hz, norm_mul, Circle.norm_coe, one_mul,
    norm_div, Complex.norm_real, Real.norm_of_nonneg (one_sub_sq_norm_unitDisc_pos p.2).le,
    norm_pow]

/-- The derivative `deriv (unitDiscAutExt ψ) z` is nonvanishing on the closed unit disk. -/
theorem deriv_unitDiscAutExt_ne_zero_of_mem_closedBall (ψ : TauCeti.unitDiscAut) {z : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    deriv (unitDiscAutExt ψ) z ≠ 0 := by
  rw [← norm_pos_iff, norm_deriv_unitDiscAutExt_of_mem_closedBall ψ hz]
  set p := TauCeti.unitDiscAutEquivProd ψ
  exact div_pos (one_sub_sq_norm_unitDisc_pos p.2)
    (pow_pos (norm_one_sub_conj_mul_pos_of_mem_closedBall p.2 hz) 2)

/-- Positivity of `‖deriv (unitDiscAutExt ψ) z‖` on the closed unit disk. -/
theorem norm_deriv_unitDiscAutExt_pos_of_mem_closedBall (ψ : TauCeti.unitDiscAut) {z : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    0 < ‖deriv (unitDiscAutExt ψ) z‖ :=
  norm_pos_iff.mpr (deriv_unitDiscAutExt_ne_zero_of_mem_closedBall ψ hz)

/-- `unitDiscAutExt ψ` is complex analytic at every point of the closed unit disk. -/
theorem analyticAt_unitDiscAutExt_of_mem_closedBall (ψ : TauCeti.unitDiscAut) {z : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    AnalyticAt ℂ (unitDiscAutExt ψ) z := by
  set p := TauCeti.unitDiscAutEquivProd ψ
  have hfun : unitDiscAutExt ψ =
      fun w : ℂ ↦ (p.1 : ℂ) * ((w - (p.2 : ℂ)) / (1 - (starRingEnd ℂ) (p.2 : ℂ) * w)) :=
    funext (unitDiscAutExt_def ψ)
  rw [hfun]
  have hden := norm_one_sub_conj_mul_ne_zero_of_mem_closedBall p.2 hz
  exact analyticAt_const.mul
    ((analyticAt_id.sub analyticAt_const).div
      (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)) hden)

/-- `unitDiscAutExt ψ` belongs to the boundary-smooth disk algebra `A^∞(\mathbb{D})`. -/
theorem isAInfty_unitDiscAutExt (ψ : TauCeti.unitDiscAut) :
    IsAInfty (unitDiscAutExt ψ) := by
  rw [isAInfty_iff]
  refine ⟨fun z hz ↦ (analyticAt_unitDiscAutExt_of_mem_closedBall ψ
      (Metric.ball_subset_closedBall hz)).differentiableAt.differentiableWithinAt, ?_⟩
  intro z hz
  exact ((analyticAt_unitDiscAutExt_of_mem_closedBall ψ hz).contDiffAt.restrict_scalars ℝ
    ).contDiffWithinAt

/-- On the entire closed unit disk, `holoDerivWithin (unitDiscAutExt ψ) z` coincides with
`deriv (unitDiscAutExt ψ) z`. -/
theorem holoDerivWithin_unitDiscAutExt_eq_deriv (ψ : TauCeti.unitDiscAut) {z : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    holoDerivWithin (unitDiscAutExt ψ) z = deriv (unitDiscAutExt ψ) z := by
  have hdC : DifferentiableAt ℂ (unitDiscAutExt ψ) z :=
    (analyticAt_unitDiscAutExt_of_mem_closedBall ψ hz).differentiableAt
  have huniq : UniqueDiffOn ℝ (Metric.closedBall (0 : ℂ) 1) := by
    refine uniqueDiffOn_convex (convex_closedBall (0 : ℂ) 1) ?_
    rw [interior_closedBall (0 : ℂ) one_ne_zero]
    exact Metric.nonempty_ball.mpr zero_lt_one
  rw [holoDerivWithin_def, fderivWithin_eq_fderiv (huniq z hz) (hdC.restrictScalars ℝ),
    hdC.fderiv_restrictScalars ℝ]
  exact fderiv_apply_one_eq_deriv

/-- `unitDiscAutExt ψ` maps the open unit disk into itself. -/
theorem norm_unitDiscAutExt_lt_one_of_mem_ball (ψ : TauCeti.unitDiscAut) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖unitDiscAutExt ψ z‖ < 1 := by
  set zD : Complex.UnitDisc := Complex.UnitDisc.mk z (mem_ball_zero_iff.mp hz)
  have h := unitDiscAutExt_coe_unitDisc ψ zD
  simpa only [zD, Complex.UnitDisc.coe_mk] using h ▸ (ψ.1 zD).norm_lt_one

/-- `unitDiscAutExt ψ` maps the unit circle into itself. -/
theorem norm_unitDiscAutExt_eq_one_of_mem_sphere (ψ : TauCeti.unitDiscAut) {z : ℂ}
    (hz : z ∈ Metric.sphere (0 : ℂ) 1) :
    ‖unitDiscAutExt ψ z‖ = 1 := by
  set p := TauCeti.unitDiscAutEquivProd ψ
  have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
  have hden_pos := norm_one_sub_conj_mul_pos_of_mem_closedBall p.2
    (Metric.sphere_subset_closedBall hz)
  have hsq_eq : ‖z - (p.2 : ℂ)‖ ^ 2 = ‖1 - (starRingEnd ℂ) (p.2 : ℂ) * z‖ ^ 2 := by
    have hdiff := TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub z (p.2 : ℂ)
    rw [hz1, one_pow, sub_self, zero_mul] at hdiff
    linarith
  have hnorm_eq : ‖z - (p.2 : ℂ)‖ = ‖1 - (starRingEnd ℂ) (p.2 : ℂ) * z‖ := by
    nlinarith [norm_nonneg (z - (p.2 : ℂ)), hden_pos]
  rw [unitDiscAutExt_def, norm_mul, Circle.norm_coe, one_mul, norm_div, hnorm_eq,
    div_self hden_pos.ne']

/-- `unitDiscAutExt ψ` maps the closed unit disk into itself. -/
theorem mapsTo_closedBall_unitDiscAutExt (ψ : TauCeti.unitDiscAut) :
    Set.MapsTo (unitDiscAutExt ψ) (Metric.closedBall (0 : ℂ) 1) (Metric.closedBall (0 : ℂ) 1) := by
  intro z hz
  rw [mem_closedBall_zero_iff] at hz ⊢
  rcases hz.lt_or_eq with hlt | heq
  · exact (norm_unitDiscAutExt_lt_one_of_mem_ball ψ (mem_ball_zero_iff.mpr hlt)).le
  · exact (norm_unitDiscAutExt_eq_one_of_mem_sphere ψ (mem_sphere_zero_iff_norm.mpr heq)).le

/-- `unitDiscAutExt` is multiplicative (composition-compatible) on the open unit disk. -/
theorem unitDiscAutExt_mul_of_mem_ball (ψ₂ ψ₁ : TauCeti.unitDiscAut) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    unitDiscAutExt (ψ₂ * ψ₁) z = unitDiscAutExt ψ₂ (unitDiscAutExt ψ₁ z) := by
  set zD : Complex.UnitDisc := Complex.UnitDisc.mk z (mem_ball_zero_iff.mp hz)
  have h1 : unitDiscAutExt ψ₁ z = ((ψ₁.1 zD : Complex.UnitDisc) : ℂ) := by
    simpa [zD] using unitDiscAutExt_coe_unitDisc ψ₁ zD
  have h12 : unitDiscAutExt (ψ₂ * ψ₁) z = (((ψ₂ * ψ₁).1 zD : Complex.UnitDisc) : ℂ) := by
    simpa [zD] using unitDiscAutExt_coe_unitDisc (ψ₂ * ψ₁) zD
  rw [h12, h1, unitDiscAutExt_coe_unitDisc ψ₂ (ψ₁.1 zD)]
  rfl

/-- `unitDiscAutExt ψ⁻¹` is a right inverse to `unitDiscAutExt ψ` on the open unit disk. -/
theorem unitDiscAutExt_inv_apply_of_mem_ball (ψ : TauCeti.unitDiscAut) {w : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    unitDiscAutExt ψ (unitDiscAutExt ψ⁻¹ w) = w := by
  set wD : Complex.UnitDisc := Complex.UnitDisc.mk w (mem_ball_zero_iff.mp hw)
  have hinv : unitDiscAutExt ψ⁻¹ w = ((ψ⁻¹.1 wD : Complex.UnitDisc) : ℂ) := by
    simpa [wD] using unitDiscAutExt_coe_unitDisc ψ⁻¹ wD
  rw [hinv, unitDiscAutExt_coe_unitDisc ψ (ψ⁻¹.1 wD)]
  have hcancel : ψ.1 (ψ⁻¹.1 wD) = wD := ψ.1.apply_symm_apply wD
  rw [hcancel]
  rfl

/-- Explicit rational-polynomial formula for `e^{-criticalBubble ψ z}` on the closed unit disk. -/
theorem exp_neg_criticalBubble_of_mem_closedBall (ψ : TauCeti.unitDiscAut) {z : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    Real.exp (-criticalBubble ψ z) =
      (1 + criticalRadius ^ 2 * ‖unitDiscAutExt ψ z‖ ^ 2) /
        (2 * criticalRadius * ‖deriv (unitDiscAutExt ψ) z‖) := by
  have hR : 0 < criticalRadius := criticalRadius_pos
  have hd : 0 < ‖deriv (unitDiscAutExt ψ) z‖ :=
    norm_deriv_unitDiscAutExt_pos_of_mem_closedBall ψ hz
  have hden : 0 < 1 + criticalRadius ^ 2 * ‖unitDiscAutExt ψ z‖ ^ 2 := by positivity
  rw [criticalBubble_def, Real.exp_neg, Real.exp_log (div_pos (by positivity) hden), inv_div]

/-! ### 2. Steps 1–2: Algebraic classification from an affine normalized spinor at `λ = 1` -/

private lemma vecNormSq_affine_expand (A₀ A₁ : Fin 2 → ℂ) (z : ℂ) :
    vecNormSq (A₀ + z • A₁) =
      vecNormSq A₀ + ‖z‖ ^ 2 * vecNormSq A₁ + 2 * (z * hermInner A₁ A₀).re := by
  simp only [vecNormSq_def, hermInner_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

private lemma radialDeriv_vecNormSq_affine (A₀ A₁ : Fin 2 → ℂ) {z : ℂ}
    (hz : z ∈ Metric.sphere (0 : ℂ) 1) :
    radialDeriv (fun w ↦ vecNormSq (A₀ + w • A₁)) z =
      2 * vecNormSq A₁ + 2 * (z * hermInner A₁ A₀).re := by
  have hcd : ContDiff ℝ ∞ (fun w : ℂ ↦ vecNormSq (A₀ + w • A₁)) := by
    have heq : (fun w : ℂ ↦ vecNormSq (A₀ + w • A₁)) =
        fun w : ℂ ↦ vecNormSq A₀ + ‖w‖ ^ 2 * vecNormSq A₁ +
          2 * Complex.reCLM (w * hermInner A₁ A₀) := by
      ext w; exact vecNormSq_affine_expand A₀ A₁ w
    rw [heq]
    exact (contDiff_const.add ((contDiff_norm_sq ℝ).mul contDiff_const)).add
      (contDiff_const.mul (Complex.reCLM.contDiff.comp (contDiff_id.mul contDiff_const)))
  have hray1 : HasDerivWithinAt (fun r : ℝ ↦ vecNormSq (A₀ + ((r : ℂ) * z) • A₁))
      (radialDeriv (fun w ↦ vecNormSq (A₀ + w • A₁)) z) (Set.Iic 1) 1 :=
    hasDerivWithinAt_radial_of_contDiffOn (hcd.contDiffOn.of_le (by simp)) hz
  have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
  have hray_eq : (fun r : ℝ ↦ vecNormSq (A₀ + ((r : ℂ) * z) • A₁)) =
      fun r : ℝ ↦ vecNormSq A₀ + r ^ 2 * vecNormSq A₁ +
        r * (2 * (z * hermInner A₁ A₀).re) := by
    ext r
    rw [vecNormSq_affine_expand, norm_mul, Complex.norm_real, hz1, mul_one,
      Real.norm_eq_abs, sq_abs, mul_assoc, Complex.re_ofReal_mul]
    ring
  have hray2 : HasDerivAt (fun r : ℝ ↦ vecNormSq A₀ + r ^ 2 * vecNormSq A₁ +
      r * (2 * (z * hermInner A₁ A₀).re))
      (2 * vecNormSq A₁ + 2 * (z * hermInner A₁ A₀).re) 1 := by
    have h1 : HasDerivAt (fun r : ℝ ↦ r ^ 2 * vecNormSq A₁) (2 * 1 ^ 1 * vecNormSq A₁) 1 :=
      (hasDerivAt_pow 2 (1 : ℝ)).mul_const (vecNormSq A₁)
    have h2 : HasDerivAt (fun r : ℝ ↦ r * (2 * (z * hermInner A₁ A₀).re))
        (1 * (2 * (z * hermInner A₁ A₀).re)) 1 :=
      (hasDerivAt_id (1 : ℝ)).mul_const _
    convert ((hasDerivAt_const (1 : ℝ) (vecNormSq A₀)).add h1).add h2 using 1
    ring
  rw [← hray_eq] at hray2
  have huniq : UniqueDiffWithinAt ℝ (Set.Iic (1 : ℝ)) 1 := uniqueDiffWithinAt_Iic 1
  exact huniq.eq_deriv _ hray1 hray2.hasDerivWithinAt

/-- Algebraic classification for affine normalized spinors at `λ = 1`: if `Y(z) = A₀ + z • A₁`
has Wronskian determinant `det(A₁, A₀) = 1`, represents `e^{-u} = |Y|² / 2` on `closedBall 0 1`,
and satisfies the critical boundary equation `∂_r |Y|² = |Y|² - 2` on `sphere 0 1`, then there
exists `ψ ∈ Aut(𝔻)` such that `u = criticalBubble ψ` on `closedBall 0 1`. -/
theorem affine_spinor_critical_classification {u : ℂ → ℝ} {A₀ A₁ : Fin 2 → ℂ}
    (hdet : wronskianDet A₁ A₀ = 1)
    (hrep : ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      vecNormSq (A₀ + z • A₁) / 2 = Real.exp (-u z))
    (hbdy : ∀ z ∈ Metric.sphere (0 : ℂ) 1,
      radialDeriv (fun w ↦ vecNormSq (A₀ + w • A₁)) z = vecNormSq (A₀ + z • A₁) - 2) :
    ∃ ψ : TauCeti.unitDiscAut, ∀ z ∈ Metric.closedBall (0 : ℂ) 1, u z = criticalBubble ψ z := by
  have h1_sph : (1 : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := by simp
  have hdiff : vecNormSq A₀ - vecNormSq A₁ = 2 := by
    have hb := hbdy 1 h1_sph
    rw [radialDeriv_vecNormSq_affine A₀ A₁ h1_sph, vecNormSq_affine_expand A₀ A₁ 1] at hb
    simp only [norm_one, one_pow, one_mul] at hb
    linarith
  set c : ℂ := hermInner A₁ A₀
  have hgram : vecNormSq A₁ * vecNormSq A₀ - ‖c‖ ^ 2 = 1 := by
    have hg := gram_identity A₁ A₀
    rw [hdet, norm_one, one_pow] at hg
    exact hg
  set S : ℝ := vecNormSq A₀ + vecNormSq A₁
  have hS_sq : S ^ 2 = 8 + 4 * ‖c‖ ^ 2 := by
    have hA0 : vecNormSq A₀ = (S + 2) / 2 := by linarith
    have hA1 : vecNormSq A₁ = (S - 2) / 2 := by linarith
    rw [hA0, hA1] at hgram
    linarith
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hS_nonneg : 0 ≤ S := add_nonneg (vecNormSq_nonneg A₀) (vecNormSq_nonneg A₁)
  have hS_ge : 2 * Real.sqrt 2 ≤ S := by
    nlinarith [sq_nonneg ‖c‖, Real.sqrt_nonneg 2, hsq2, hS_sq]
  have hD_pos : 0 < S + 2 * Real.sqrt 2 := by
    have : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  set aC : ℂ := (-2 : ℂ) * (starRingEnd ℂ) c / ((S + 2 * Real.sqrt 2 : ℝ) : ℂ)
  have haC_norm_sq : ‖aC‖ ^ 2 = (S - 2 * Real.sqrt 2) / (S + 2 * Real.sqrt 2) := by
    have hnum : ‖(-2 : ℂ) * (starRingEnd ℂ) c‖ ^ 2 = 4 * ‖c‖ ^ 2 := by
      rw [norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_conj, mul_pow]
      ring
    have hden_norm : ‖((S + 2 * Real.sqrt 2 : ℝ) : ℂ)‖ ^ 2 = (S + 2 * Real.sqrt 2) ^ 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg hD_pos.le]
    have hfac : 4 * ‖c‖ ^ 2 = (S - 2 * Real.sqrt 2) * (S + 2 * Real.sqrt 2) := by
      linear_combination -hS_sq + 4 * hsq2
    dsimp only [aC]
    rw [norm_div, div_pow, hnum, hden_norm, hfac]
    field_simp [hD_pos.ne']
  have haC_lt_one : ‖aC‖ < 1 := by
    have hlt1 : ‖aC‖ ^ 2 < 1 := by
      rw [haC_norm_sq, div_lt_one hD_pos]
      have : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      linarith
    nlinarith [norm_nonneg aC]
  set a : Complex.UnitDisc := Complex.UnitDisc.mk aC haC_lt_one
  set ψ : TauCeti.unitDiscAut := TauCeti.unitDiscAutEquivProd.symm (1, a)
  refine ⟨ψ, fun z hz ↦ ?_⟩
  have hparam : TauCeti.unitDiscAutEquivProd ψ = (1, a) := Equiv.apply_symm_apply _ _
  have hden_pos : 0 < ‖1 - (starRingEnd ℂ) (a : ℂ) * z‖ :=
    norm_one_sub_conj_mul_pos_of_mem_closedBall a hz
  have h1ma_pos : 0 < 1 - ‖aC‖ ^ 2 := one_sub_sq_norm_unitDisc_pos a
  have h1ma_eq : 1 - ‖aC‖ ^ 2 = 4 * Real.sqrt 2 / (S + 2 * Real.sqrt 2) := by
    rw [haC_norm_sq]
    field_simp [hD_pos.ne']
    ring
  have h1pa_eq : 1 + ‖aC‖ ^ 2 = 2 * S / (S + 2 * Real.sqrt 2) := by
    rw [haC_norm_sq]
    field_simp [hD_pos.ne']
    ring
  have hpsi_norm : ‖unitDiscAutExt ψ z‖ = ‖z - aC‖ / ‖1 - (starRingEnd ℂ) aC * z‖ := by
    rw [unitDiscAutExt_symm_param, Circle.coe_one, one_mul, norm_div]
    rfl
  have hd_norm : ‖deriv (unitDiscAutExt ψ) z‖ =
      (1 - ‖aC‖ ^ 2) / ‖1 - (starRingEnd ℂ) aC * z‖ ^ 2 := by
    simpa [hparam, a] using norm_deriv_unitDiscAutExt_of_mem_closedBall ψ hz
  have hR_pos : 0 < criticalRadius := criticalRadius_pos
  have hR_sum : 1 + criticalRadius ^ 2 = 2 * Real.sqrt 2 * criticalRadius :=
    one_add_criticalRadius_sq
  have hR_diff : 1 - criticalRadius ^ 2 = 2 * criticalRadius :=
    one_sub_criticalRadius_sq
  have hexpand_num :
      ‖1 - (starRingEnd ℂ) aC * z‖ ^ 2 + criticalRadius ^ 2 * ‖z - aC‖ ^ 2 =
        (1 + criticalRadius ^ 2 * ‖aC‖ ^ 2) +
          (criticalRadius ^ 2 + ‖aC‖ ^ 2) * ‖z‖ ^ 2 -
          (1 + criticalRadius ^ 2) * (2 * ((starRingEnd ℂ) aC * z).re) := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im]
    ring
  have hre_cross : ((starRingEnd ℂ) aC * z).re =
      (-2 / (S + 2 * Real.sqrt 2)) * (z * c).re := by
    have hconj_aC : (starRingEnd ℂ) aC =
        ((-2 / (S + 2 * Real.sqrt 2) : ℝ) : ℂ) * c := by
      dsimp only [aC]
      rw [map_div₀, map_mul, map_neg, map_ofNat, Complex.conj_conj, Complex.conj_ofReal,
        Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_ofNat]
      ring
    rw [hconj_aC, mul_assoc, mul_comm c z, Complex.re_ofReal_mul]
  have hcoeff0 :
      (1 + criticalRadius ^ 2 * ‖aC‖ ^ 2) / (criticalRadius * (1 - ‖aC‖ ^ 2)) =
        vecNormSq A₀ := by
    have hA0 : vecNormSq A₀ = (S + 2) / 2 := by linarith
    have hnum_id : 1 + criticalRadius ^ 2 * ‖aC‖ ^ 2 =
        criticalRadius * ((S + 2) * (2 * Real.sqrt 2 / (S + 2 * Real.sqrt 2))) := by
      have h1 : 2 * (1 + criticalRadius ^ 2 * ‖aC‖ ^ 2) =
          (1 + criticalRadius ^ 2) * (1 + ‖aC‖ ^ 2) +
            (1 - criticalRadius ^ 2) * (1 - ‖aC‖ ^ 2) := by ring
      rw [hR_sum, hR_diff, h1pa_eq, h1ma_eq] at h1
      have h2 : 2 * (1 + criticalRadius ^ 2 * ‖aC‖ ^ 2) =
          2 * (criticalRadius * ((S + 2) * (2 * Real.sqrt 2 / (S + 2 * Real.sqrt 2)))) := by
        rw [h1]
        field_simp [hD_pos.ne']
        ring
      linarith
    rw [hA0, hnum_id, h1ma_eq]
    have hsq2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hR_pos.ne', hD_pos.ne', hsq2_ne]
    ring
  have hcoeff1 :
      (criticalRadius ^ 2 + ‖aC‖ ^ 2) / (criticalRadius * (1 - ‖aC‖ ^ 2)) =
        vecNormSq A₁ := by
    have hA1 : vecNormSq A₁ = (S - 2) / 2 := by linarith
    have hnum_id : criticalRadius ^ 2 + ‖aC‖ ^ 2 =
        criticalRadius * ((S - 2) * (2 * Real.sqrt 2 / (S + 2 * Real.sqrt 2))) := by
      have h1 : 2 * (criticalRadius ^ 2 + ‖aC‖ ^ 2) =
          (1 + criticalRadius ^ 2) * (1 + ‖aC‖ ^ 2) -
            (1 - criticalRadius ^ 2) * (1 - ‖aC‖ ^ 2) := by ring
      rw [hR_sum, hR_diff, h1pa_eq, h1ma_eq] at h1
      have h2 : 2 * (criticalRadius ^ 2 + ‖aC‖ ^ 2) =
          2 * (criticalRadius * ((S - 2) * (2 * Real.sqrt 2 / (S + 2 * Real.sqrt 2)))) := by
        rw [h1]
        field_simp [hD_pos.ne']
        ring
      linarith
    rw [hA1, hnum_id, h1ma_eq]
    have hsq2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hR_pos.ne', hD_pos.ne', hsq2_ne]
    ring
  have hcoeff_cross :
      -((1 + criticalRadius ^ 2) * (2 * ((starRingEnd ℂ) aC * z).re)) /
          (criticalRadius * (1 - ‖aC‖ ^ 2)) =
        2 * (z * c).re := by
    rw [hR_sum, hre_cross, h1ma_eq]
    have hsq2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hR_pos.ne', hD_pos.ne', hsq2_ne]
    ring
  have hmain_id :
      Real.exp (-criticalBubble ψ z) = Real.exp (-u z) := by
    rw [exp_neg_criticalBubble_of_mem_closedBall ψ hz, ← hrep z hz,
      vecNormSq_affine_expand A₀ A₁ z, hpsi_norm, hd_norm]
    have hden_ne : ‖1 - (starRingEnd ℂ) aC * z‖ ≠ 0 := hden_pos.ne'
    have hstep1 :
        (1 + criticalRadius ^ 2 * (‖z - aC‖ / ‖1 - (starRingEnd ℂ) aC * z‖) ^ 2) /
            (2 * criticalRadius * ((1 - ‖aC‖ ^ 2) / ‖1 - (starRingEnd ℂ) aC * z‖ ^ 2)) =
          (‖1 - (starRingEnd ℂ) aC * z‖ ^ 2 + criticalRadius ^ 2 * ‖z - aC‖ ^ 2) /
            (criticalRadius * (1 - ‖aC‖ ^ 2)) / 2 := by
      have hden_ne' : ‖1 - z * (starRingEnd ℂ) aC‖ ≠ 0 := by simpa [mul_comm] using hden_ne
      rw [div_pow]
      field_simp [hden_ne, hden_ne', hR_pos.ne', h1ma_pos.ne']
    rw [hstep1, hexpand_num]
    congr 1
    rw [sub_div, add_div, mul_div_right_comm, hcoeff0, hcoeff1]
    have hcross_eq :
        (1 + criticalRadius ^ 2) * (2 * ((starRingEnd ℂ) aC * z).re) /
            (criticalRadius * (1 - ‖aC‖ ^ 2)) =
          -(2 * (z * c).re) := by
      have := hcoeff_cross
      rw [neg_div] at this
      linarith
    rw [hcross_eq]
    ring
  linarith [Real.exp_injective hmain_id]

/-! ### 3. Step 3: Direct verification that every `criticalBubble ψ` solves the `λ = 1` PDE -/

/-- Boundary radial chain rule for disk automorphisms: for `h` of class `C¹` on the closed unit
disk, `ψ ∈ Aut(𝔻)`, and `z ∈ sphere 0 1`,
`radialDeriv (h ∘ unitDiscAutExt ψ) z = ‖deriv (unitDiscAutExt ψ) z‖ * radialDeriv h (ψ z)`. -/
theorem radialDeriv_comp_unitDiscAutExt_of_mem_sphere {h : ℂ → ℝ}
    (hh : ContDiffOn ℝ 1 h (Metric.closedBall (0 : ℂ) 1))
    (ψ : TauCeti.unitDiscAut) {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) 1) :
    radialDeriv (fun w ↦ h (unitDiscAutExt ψ w)) z =
      ‖deriv (unitDiscAutExt ψ) z‖ * radialDeriv h (unitDiscAutExt ψ z) := by
  set p := TauCeti.unitDiscAutEquivProd ψ
  have hz_cb : z ∈ Metric.closedBall (0 : ℂ) 1 := Metric.sphere_subset_closedBall hz
  have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
  have hψz_sph : unitDiscAutExt ψ z ∈ Metric.sphere (0 : ℂ) 1 :=
    mem_sphere_zero_iff_norm.mpr (norm_unitDiscAutExt_eq_one_of_mem_sphere ψ hz)
  have hψz_cb : unitDiscAutExt ψ z ∈ Metric.closedBall (0 : ℂ) 1 :=
    Metric.sphere_subset_closedBall hψz_sph
  have hden := norm_one_sub_conj_mul_ne_zero_of_mem_closedBall p.2 hz_cb
  have hden_pos := norm_one_sub_conj_mul_pos_of_mem_closedBall p.2 hz_cb
  have hdir : z * deriv (unitDiscAutExt ψ) z =
      (‖deriv (unitDiscAutExt ψ) z‖ : ℂ) * unitDiscAutExt ψ z := by
    rw [norm_deriv_unitDiscAutExt_of_mem_closedBall ψ hz_cb,
      deriv_unitDiscAutExt_of_mem_closedBall ψ hz_cb, unitDiscAutExt_def]
    have hzzbar : z * (starRingEnd ℂ) z = 1 := by
      rw [Complex.mul_conj', hz1, Complex.ofReal_one, one_pow]
    have hden_sq : ((‖1 - (starRingEnd ℂ) (p.2 : ℂ) * z‖ ^ 2 : ℝ) : ℂ) =
        (1 - (starRingEnd ℂ) (p.2 : ℂ) * z) * (1 - (p.2 : ℂ) * (starRingEnd ℂ) z) := by
      rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sub, map_one, map_mul, Complex.conj_conj]
    have hmul_z : (1 - (p.2 : ℂ) * (starRingEnd ℂ) z) * z = z - (p.2 : ℂ) := by
      linear_combination -(p.2 : ℂ) * hzzbar
    change z * ((p.1 : ℂ) * (((1 - ‖(p.2 : ℂ)‖ ^ 2 : ℝ) : ℂ) /
        (1 - (starRingEnd ℂ) (p.2 : ℂ) * z) ^ 2)) =
      (((1 - ‖(p.2 : ℂ)‖ ^ 2) / ‖1 - (starRingEnd ℂ) (p.2 : ℂ) * z‖ ^ 2 : ℝ) : ℂ) *
        ((p.1 : ℂ) * ((z - (p.2 : ℂ)) / (1 - (starRingEnd ℂ) (p.2 : ℂ) * z)))
    rw [Complex.ofReal_div, hden_sq]
    have hden_conj_ne : 1 - (p.2 : ℂ) * (starRingEnd ℂ) z ≠ 0 := by
      have h : (starRingEnd ℂ) (1 - (starRingEnd ℂ) (p.2 : ℂ) * z) =
          1 - (p.2 : ℂ) * (starRingEnd ℂ) z := by
        simp [map_sub, map_mul]
      rw [← h]
      exact (map_ne_zero _).mpr hden
    have hden_ne' : 1 - z * (starRingEnd ℂ) (p.2 : ℂ) ≠ 0 := by simpa [mul_comm] using hden
    have hden_conj_ne' : 1 - (starRingEnd ℂ) z * (p.2 : ℂ) ≠ 0 := by
      simpa [mul_comm] using hden_conj_ne
    have hmul_z' : z * (1 - (p.2 : ℂ) * (starRingEnd ℂ) z) = z - (p.2 : ℂ) := by
      rw [mul_comm]; exact hmul_z
    calc z * ((p.1 : ℂ) * (((1 - ‖(p.2 : ℂ)‖ ^ 2 : ℝ) : ℂ) /
            (1 - (starRingEnd ℂ) (p.2 : ℂ) * z) ^ 2))
        = (p.1 : ℂ) * ((1 - ‖(p.2 : ℂ)‖ ^ 2 : ℝ) : ℂ) *
            (z * (1 - (p.2 : ℂ) * (starRingEnd ℂ) z)) /
            (((1 - (starRingEnd ℂ) (p.2 : ℂ) * z) * (1 - (p.2 : ℂ) * (starRingEnd ℂ) z)) *
              (1 - (starRingEnd ℂ) (p.2 : ℂ) * z)) := by
          field_simp [hden, hden_ne', hden_conj_ne, hden_conj_ne']
      _ = (p.1 : ℂ) * ((1 - ‖(p.2 : ℂ)‖ ^ 2 : ℝ) : ℂ) * (z - (p.2 : ℂ)) /
            (((1 - (starRingEnd ℂ) (p.2 : ℂ) * z) * (1 - (p.2 : ℂ) * (starRingEnd ℂ) z)) *
              (1 - (starRingEnd ℂ) (p.2 : ℂ) * z)) := by
          rw [hmul_z']
      _ = (((1 - ‖(p.2 : ℂ)‖ ^ 2 : ℝ) : ℂ) /
            ((1 - (starRingEnd ℂ) (p.2 : ℂ) * z) * (1 - (p.2 : ℂ) * (starRingEnd ℂ) z))) *
            ((p.1 : ℂ) * ((z - (p.2 : ℂ)) / (1 - (starRingEnd ℂ) (p.2 : ℂ) * z))) := by
          field_simp [hden, hden_ne', hden_conj_ne, hden_conj_ne']
  have huniq : UniqueDiffOn ℝ (Metric.closedBall (0 : ℂ) 1) := by
    refine uniqueDiffOn_convex (convex_closedBall (0 : ℂ) 1) ?_
    rw [interior_closedBall (0 : ℂ) one_ne_zero]
    exact Metric.nonempty_ball.mpr zero_lt_one
  have hdh : HasFDerivWithinAt h
      (fderivWithin ℝ h (Metric.closedBall (0 : ℂ) 1) (unitDiscAutExt ψ z))
      (Metric.closedBall (0 : ℂ) 1) (unitDiscAutExt ψ z) :=
    (hh.differentiableOn one_ne_zero (unitDiscAutExt ψ z) hψz_cb).hasFDerivWithinAt
  have hdψ : HasFDerivWithinAt (unitDiscAutExt ψ)
      (fderivWithin ℝ (unitDiscAutExt ψ) (Metric.closedBall (0 : ℂ) 1) z)
      (Metric.closedBall (0 : ℂ) 1) z :=
    ((isAInfty_unitDiscAutExt ψ).contDiffOn.differentiableOn (by simp) z hz_cb).hasFDerivWithinAt
  have hcomp : HasFDerivWithinAt (fun w ↦ h (unitDiscAutExt ψ w))
      ((fderivWithin ℝ h (Metric.closedBall (0 : ℂ) 1) (unitDiscAutExt ψ z)).comp
        (fderivWithin ℝ (unitDiscAutExt ψ) (Metric.closedBall (0 : ℂ) 1) z))
      (Metric.closedBall (0 : ℂ) 1) z :=
    hdh.comp z hdψ (mapsTo_closedBall_unitDiscAutExt ψ)
  rw [radialDeriv_def, hcomp.fderivWithin (huniq z hz_cb), ContinuousLinearMap.comp_apply,
    (isAInfty_unitDiscAutExt ψ).fderivWithin_eq_smul_holoDerivWithin hz_cb z,
    holoDerivWithin_unitDiscAutExt_eq_deriv ψ hz_cb, smul_eq_mul, hdir,
    ← Complex.real_smul, map_smul, smul_eq_mul, ← radialDeriv_def]

/-- Boundary radial derivative of the log-conformal factor: for `ψ ∈ Aut(𝔻)` and `z ∈ sphere 0 1`,
`radialDeriv (fun w ↦ Real.log ‖deriv (unitDiscAutExt ψ) w‖) z = ‖deriv (unitDiscAutExt ψ) z‖ - 1`.
-/
theorem radialDeriv_log_norm_deriv_unitDiscAutExt_of_mem_sphere (ψ : TauCeti.unitDiscAut)
    {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) 1) :
    radialDeriv (fun w ↦ Real.log ‖deriv (unitDiscAutExt ψ) w‖) z =
      ‖deriv (unitDiscAutExt ψ) z‖ - 1 := by
  set p := TauCeti.unitDiscAutEquivProd ψ
  set aC : ℂ := (p.2 : ℂ)
  have hz_cb : z ∈ Metric.closedBall (0 : ℂ) 1 := Metric.sphere_subset_closedBall hz
  have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
  have hden_pos : 0 < ‖1 - (starRingEnd ℂ) aC * z‖ :=
    norm_one_sub_conj_mul_pos_of_mem_closedBall p.2 hz_cb
  have h1ma_pos : 0 < 1 - ‖aC‖ ^ 2 := one_sub_sq_norm_unitDisc_pos p.2
  have hU_open : IsOpen {w : ℂ | 1 - (starRingEnd ℂ) aC * w ≠ 0} :=
    isOpen_ne.preimage (continuous_const.sub (continuous_const.mul continuous_id))
  have hz_U : z ∈ {w : ℂ | 1 - (starRingEnd ℂ) aC * w ≠ 0} :=
    norm_one_sub_conj_mul_ne_zero_of_mem_closedBall p.2 hz_cb
  set g : ℂ → ℝ := fun w ↦ Real.log (1 - ‖aC‖ ^ 2) - Real.log (‖1 - (starRingEnd ℂ) aC * w‖ ^ 2)
  have hev : (fun w ↦ Real.log ‖deriv (unitDiscAutExt ψ) w‖) =ᶠ[𝓝 z] g := by
    filter_upwards [hU_open.mem_nhds hz_U] with w hw
    have hd : deriv (unitDiscAutExt ψ) w =
        (p.1 : ℂ) * (((1 - ‖aC‖ ^ 2 : ℝ) : ℂ) / (1 - (starRingEnd ℂ) aC * w) ^ 2) := by
      rw [(hasDerivAt_unitDiscAutExt ψ hw).deriv]
      have hconj : (starRingEnd ℂ) aC * aC = ((‖aC‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.conj_mul', Complex.ofReal_pow]
      rw [hconj, Complex.ofReal_sub, Complex.ofReal_one]
    rw [hd, norm_mul, Circle.norm_coe, one_mul, norm_div, Complex.norm_real,
      Real.norm_of_nonneg h1ma_pos.le, norm_pow,
      Real.log_div h1ma_pos.ne' (pow_ne_zero 2 (norm_ne_zero_iff.mpr hw))]
  let L : ℂ →L[ℝ] ℂ :=
    ((ContinuousLinearMap.mulLeftRight ℂ ℂ ((starRingEnd ℂ) aC) 1).restrictScalars ℝ)
  have hL_apply (w : ℂ) : L w = (starRingEnd ℂ) aC * w := by
    simp [L]
  have hlin : HasFDerivAt (fun w : ℂ ↦ 1 - (starRingEnd ℂ) aC * w) (-L) z := by
    have h1 : HasFDerivAt (fun w : ℂ ↦ (starRingEnd ℂ) aC * w) L z := by
      simpa only [← hL_apply] using L.hasFDerivAt (x := z)
    have hsub := (hasFDerivAt_const (1 : ℂ) z).fun_sub h1
    simpa only [zero_sub] using hsub
  have hq_fd : HasFDerivAt (fun w : ℂ ↦ ‖1 - (starRingEnd ℂ) aC * w‖ ^ 2)
      ((2 • innerSL ℝ (1 - (starRingEnd ℂ) aC * z)).comp (-L)) z := by
    change HasFDerivAt ((fun u : ℂ ↦ ‖u‖ ^ 2) ∘ fun w : ℂ ↦ 1 - (starRingEnd ℂ) aC * w) _ z
    exact (hasStrictFDerivAt_norm_sq (1 - (starRingEnd ℂ) aC * z)).hasFDerivAt.comp z hlin
  have hg_fd : HasFDerivAt g
      (0 - (‖1 - (starRingEnd ℂ) aC * z‖ ^ 2)⁻¹ •
        ((2 • innerSL ℝ (1 - (starRingEnd ℂ) aC * z)).comp (-L))) z :=
    (hasFDerivAt_const _ z).sub (hq_fd.log (pow_ne_zero 2 hden_pos.ne'))
  have hfd_orig : DifferentiableAt ℝ (fun w ↦ Real.log ‖deriv (unitDiscAutExt ψ) w‖) z :=
    hg_fd.differentiableAt.congr_of_eventuallyEq hev
  rw [radialDeriv_eq_fderiv_of_differentiableAt hfd_orig hz_cb, hev.fderiv_eq, hg_fd.fderiv]
  simp only [zero_sub, neg_apply, smul_apply, ContinuousLinearMap.comp_apply,
    map_neg, innerSL_apply_apply, smul_eq_mul, hL_apply]
  have hinner :
      (2 : ℝ) * ⟪1 - (starRingEnd ℂ) aC * z, (starRingEnd ℂ) aC * z⟫_ℝ =
        (1 - ‖aC‖ ^ 2) - ‖1 - (starRingEnd ℂ) aC * z‖ ^ 2 := by
    have hnorm_az : ‖(starRingEnd ℂ) aC * z‖ = ‖aC‖ := by
      rw [norm_mul, Complex.norm_conj, hz1, mul_one]
    have hsub : ‖1 - (starRingEnd ℂ) aC * z‖ ^ 2 =
        1 - 2 * ⟪(1 : ℂ), (starRingEnd ℂ) aC * z⟫_ℝ + ‖aC‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_one, one_pow, hnorm_az]
    have hlin_in : ⟪1 - (starRingEnd ℂ) aC * z, (starRingEnd ℂ) aC * z⟫_ℝ =
        ⟪(1 : ℂ), (starRingEnd ℂ) aC * z⟫_ℝ - ‖aC‖ ^ 2 := by
      rw [inner_sub_left, real_inner_self_eq_norm_sq, hnorm_az]
    linarith
  have hnsmul : (2 : ℕ) • ⟪1 - (starRingEnd ℂ) aC * z, (starRingEnd ℂ) aC * z⟫_ℝ =
      (2 : ℝ) * ⟪1 - (starRingEnd ℂ) aC * z, (starRingEnd ℂ) aC * z⟫_ℝ := by
    rw [nsmul_eq_mul, Nat.cast_ofNat]
  rw [hnsmul, hinner, norm_deriv_unitDiscAutExt_of_mem_closedBall ψ hz_cb]
  change -((‖1 - (starRingEnd ℂ) aC * z‖ ^ 2)⁻¹ *
      -(1 - ‖aC‖ ^ 2 - ‖1 - (starRingEnd ℂ) aC * z‖ ^ 2)) =
    (1 - ‖aC‖ ^ 2) / ‖1 - (starRingEnd ℂ) aC * z‖ ^ 2 - 1
  have hden2_ne : ‖1 - (starRingEnd ℂ) aC * z‖ ^ 2 ≠ 0 := pow_ne_zero 2 hden_pos.ne'
  field_simp [hden2_ne]

/-- Every critical bubble `criticalBubble ψ` (`ψ ∈ Aut(𝔻)`) is a smooth solution of the `λ = 1`
Liouville-Robin problem on the unit disk. -/
theorem isLiouvilleRobinSol_criticalBubble (ψ : TauCeti.unitDiscAut) :
    IsLiouvilleRobinSol 1 (criticalBubble ψ) := by
  have hR : 0 < criticalRadius := criticalRadius_pos
  have hrad_sol : IsLiouvilleRobinSol 1 (radialBubble criticalRadius) :=
    isLiouvilleRobinSol_radialBubble hR radialParamEq_one_criticalRadius
  have hdecomp : ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      criticalBubble ψ z =
        radialBubble criticalRadius (unitDiscAutExt ψ z) +
          Real.log ‖deriv (unitDiscAutExt ψ) z‖ := by
    intro z hz
    have hd_pos := norm_deriv_unitDiscAutExt_pos_of_mem_closedBall ψ hz
    have hden_pos : 0 < 1 + criticalRadius ^ 2 * ‖unitDiscAutExt ψ z‖ ^ 2 := by positivity
    rw [criticalBubble_def, radialBubble_def,
      Real.log_div (by positivity) hden_pos.ne',
      Real.log_mul (by positivity) hd_pos.ne',
      Real.log_div (by positivity) hden_pos.ne']
    ring
  have hd_analytic : ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      AnalyticAt ℂ (deriv (unitDiscAutExt ψ)) z := fun z hz ↦
    (analyticAt_unitDiscAutExt_of_mem_closedBall ψ hz).deriv
  have hlogd_cd : ContDiffOn ℝ ∞ (fun w ↦ Real.log ‖deriv (unitDiscAutExt ψ) w‖)
      (Metric.closedBall (0 : ℂ) 1) := by
    intro z hz
    have hnorm_cd : ContDiffAt ℝ ∞ (fun w ↦ ‖deriv (unitDiscAutExt ψ) w‖) z :=
      ((hd_analytic z hz).contDiffAt.restrict_scalars ℝ).norm ℝ
        (deriv_unitDiscAutExt_ne_zero_of_mem_closedBall ψ hz)
    exact (hnorm_cd.log (norm_deriv_unitDiscAutExt_pos_of_mem_closedBall ψ hz).ne').contDiffWithinAt
  have hrad_comp_cd : ContDiffOn ℝ ∞ (fun w ↦ radialBubble criticalRadius (unitDiscAutExt ψ w))
      (Metric.closedBall (0 : ℂ) 1) :=
    hrad_sol.contDiffOn.comp (isAInfty_unitDiscAutExt ψ).contDiffOn
      (mapsTo_closedBall_unitDiscAutExt ψ)
  have hcd : ContDiffOn ℝ ∞ (criticalBubble ψ) (Metric.closedBall (0 : ℂ) 1) :=
    (hrad_comp_cd.add hlogd_cd).congr hdecomp
  rw [isLiouvilleRobinSol_iff]
  refine ⟨hcd, ?_, ?_⟩
  · intro z hz
    have hz_cb : z ∈ Metric.closedBall (0 : ℂ) 1 := Metric.ball_subset_closedBall hz
    have hcb_nhds : Metric.closedBall (0 : ℂ) 1 ∈ 𝓝 z :=
      Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hz) Metric.ball_subset_closedBall
    set F : ℂ → ℂ := fun w ↦ (criticalRadius : ℂ) * unitDiscAutExt ψ w
    have hF_ana : AnalyticAt ℂ F z :=
      analyticAt_const.mul (analyticAt_unitDiscAutExt_of_mem_closedBall ψ hz_cb)
    have hF_deriv : deriv F z = (criticalRadius : ℂ) * deriv (unitDiscAutExt ψ) z := by
      have hd := (analyticAt_unitDiscAutExt_of_mem_closedBall ψ hz_cb
        ).differentiableAt.hasDerivAt.const_mul (criticalRadius : ℂ)
      exact hd.deriv
    have hsplit : criticalBubble ψ =ᶠ[𝓝 z]
        fun w ↦ (Real.log (2 * criticalRadius) + Real.log ‖deriv (unitDiscAutExt ψ) w‖) -
          Real.log (1 + ‖F w‖ ^ 2) := by
      filter_upwards [hcb_nhds] with w hw
      have hd_pos := norm_deriv_unitDiscAutExt_pos_of_mem_closedBall ψ hw
      have hF_norm : ‖F w‖ ^ 2 = criticalRadius ^ 2 * ‖unitDiscAutExt ψ w‖ ^ 2 := by
        dsimp only [F]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le, mul_pow]
      have hden_pos : 0 < 1 + criticalRadius ^ 2 * ‖unitDiscAutExt ψ w‖ ^ 2 := by positivity
      rw [criticalBubble_def, hF_norm, Real.log_div (by positivity) hden_pos.ne',
        Real.log_mul (by positivity) hd_pos.ne']
    have hharm_logd : Laplacian.laplacian (fun w ↦ Real.log ‖deriv (unitDiscAutExt ψ) w‖) z = 0 :=
      ((hd_analytic z hz_cb).harmonicAt_log_norm
        (deriv_unitDiscAutExt_ne_zero_of_mem_closedBall ψ hz_cb)).2.self_of_nhds
    have hcd_const : ContDiffAt ℝ 2 (fun _ : ℂ ↦ Real.log (2 * criticalRadius)) z :=
      contDiffAt_const
    have hcd_logd : ContDiffAt ℝ 2 (fun w ↦ Real.log ‖deriv (unitDiscAutExt ψ) w‖) z :=
      (hlogd_cd.contDiffAt hcb_nhds).of_le (by simp)
    have hcd_logF : ContDiffAt ℝ 2 (fun w ↦ Real.log (1 + ‖F w‖ ^ 2)) z :=
      (contDiffAt_const.add ((hF_ana.contDiffAt.restrict_scalars ℝ).norm_sq ℝ)).log (by positivity)
    have hlap : Laplacian.laplacian (criticalBubble ψ) z =
        -(4 * ‖deriv F z‖ ^ 2 / (1 + ‖F z‖ ^ 2) ^ 2) := by
      rw [(InnerProductSpace.laplacian_congr_nhds hsplit).self_of_nhds]
      have hsub := (hcd_const.add hcd_logd).laplacian_sub hcd_logF
      have hadd := hcd_const.laplacian_add hcd_logd
      change Laplacian.laplacian
        ((fun w ↦ Real.log (2 * criticalRadius) + Real.log ‖deriv (unitDiscAutExt ψ) w‖) -
          fun w ↦ Real.log (1 + ‖F w‖ ^ 2)) z = _
      rw [hsub]
      change Laplacian.laplacian
          ((fun _ : ℂ ↦ Real.log (2 * criticalRadius)) +
            fun w ↦ Real.log ‖deriv (unitDiscAutExt ψ) w‖) z -
          Laplacian.laplacian (fun w ↦ Real.log (1 + ‖F w‖ ^ 2)) z = _
      rw [hadd, InnerProductSpace.laplacian_const, Pi.zero_apply, hharm_logd, add_zero, zero_sub,
        TauCeti.laplacian_log_one_add_norm_sq_of_analyticAt hF_ana]
    have hexp2 : Real.exp (2 * criticalBubble ψ z) =
        (2 * criticalRadius * ‖deriv (unitDiscAutExt ψ) z‖ /
          (1 + criticalRadius ^ 2 * ‖unitDiscAutExt ψ z‖ ^ 2)) ^ 2 := by
      have hd_pos := norm_deriv_unitDiscAutExt_pos_of_mem_closedBall ψ hz_cb
      have hden_pos : 0 < 1 + criticalRadius ^ 2 * ‖unitDiscAutExt ψ z‖ ^ 2 := by positivity
      rw [criticalBubble_def, mul_comm, Real.exp_mul,
        Real.exp_log (div_pos (by positivity) hden_pos), Real.rpow_two]
    rw [hlap, neg_neg, hexp2, hF_deriv]
    have hF_norm : ‖F z‖ ^ 2 = criticalRadius ^ 2 * ‖unitDiscAutExt ψ z‖ ^ 2 := by
      dsimp only [F]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le, mul_pow]
    have hdF_norm : ‖(criticalRadius : ℂ) * deriv (unitDiscAutExt ψ) z‖ ^ 2 =
        criticalRadius ^ 2 * ‖deriv (unitDiscAutExt ψ) z‖ ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le, mul_pow]
    rw [hF_norm, hdF_norm, div_pow]
    ring
  · intro z hz
    have hz_cb : z ∈ Metric.closedBall (0 : ℂ) 1 := Metric.sphere_subset_closedBall hz
    have hψz_sph : unitDiscAutExt ψ z ∈ Metric.sphere (0 : ℂ) 1 :=
      mem_sphere_zero_iff_norm.mpr (norm_unitDiscAutExt_eq_one_of_mem_sphere ψ hz)
    have huniq : UniqueDiffOn ℝ (Metric.closedBall (0 : ℂ) 1) := by
      refine uniqueDiffOn_convex (convex_closedBall (0 : ℂ) 1) ?_
      rw [interior_closedBall (0 : ℂ) one_ne_zero]
      exact Metric.nonempty_ball.mpr zero_lt_one
    have hfd_eq : fderivWithin ℝ (criticalBubble ψ) (Metric.closedBall (0 : ℂ) 1) z =
        fderivWithin ℝ (fun w ↦ radialBubble criticalRadius (unitDiscAutExt ψ w) +
          Real.log ‖deriv (unitDiscAutExt ψ) w‖) (Metric.closedBall (0 : ℂ) 1) z :=
      fderivWithin_congr hdecomp (hdecomp z hz_cb)
    have hd1 : DifferentiableWithinAt ℝ
        (fun w ↦ radialBubble criticalRadius (unitDiscAutExt ψ w))
        (Metric.closedBall (0 : ℂ) 1) z :=
      hrad_comp_cd.differentiableOn (by simp) z hz_cb
    have hd2 : DifferentiableWithinAt ℝ
        (fun w ↦ Real.log ‖deriv (unitDiscAutExt ψ) w‖)
        (Metric.closedBall (0 : ℂ) 1) z :=
      hlogd_cd.differentiableOn (by simp) z hz_cb
    have hrad_sum : radialDeriv (criticalBubble ψ) z =
        radialDeriv (fun w ↦ radialBubble criticalRadius (unitDiscAutExt ψ w)) z +
          radialDeriv (fun w ↦ Real.log ‖deriv (unitDiscAutExt ψ) w‖) z := by
      rw [radialDeriv_def, hfd_eq, fderivWithin_fun_add (huniq z hz_cb) hd1 hd2,
        add_apply, ← radialDeriv_def, ← radialDeriv_def]
    rw [hrad_sum,
      radialDeriv_comp_unitDiscAutExt_of_mem_sphere (hrad_sol.contDiffOn.of_le (by simp)) ψ hz,
      radialDeriv_log_norm_deriv_unitDiscAutExt_of_mem_sphere ψ hz]
    have hbdy_rad := hrad_sol.radialDeriv_add_eq hψz_sph
    have h1 : ‖deriv (unitDiscAutExt ψ) z‖ * radialDeriv (radialBubble criticalRadius)
          (unitDiscAutExt ψ z) + (‖deriv (unitDiscAutExt ψ) z‖ - 1) + 1 =
        ‖deriv (unitDiscAutExt ψ) z‖ * Real.exp (radialBubble criticalRadius (unitDiscAutExt ψ z))
        := by
      linear_combination ‖deriv (unitDiscAutExt ψ) z‖ * hbdy_rad
    rw [h1, hdecomp z hz_cb, Real.exp_add,
      Real.exp_log (norm_deriv_unitDiscAutExt_pos_of_mem_closedBall ψ hz_cb), mul_comm]

/-! ### 4. Step 4: Uniqueness of `ψ ∈ Aut(𝔻)` modulo rotations -/

/-- Multiplying `ψ ∈ Aut(𝔻)` by a rotation `e^{iθ}` preserves `criticalBubble ψ` everywhere on the
closed unit disk. -/
theorem criticalBubble_eq_of_rotation {ψ₁ ψ₂ : TauCeti.unitDiscAut} {θ : ℝ}
    (hrot : ∀ z : Complex.UnitDisc,
      ((ψ₂.1 z : Complex.UnitDisc) : ℂ) =
        Complex.exp (Complex.I * (θ : ℂ)) * ((ψ₁.1 z : Complex.UnitDisc) : ℂ))
    {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    criticalBubble ψ₁ z = criticalBubble ψ₂ z := by
  set u₀ : Circle := ⟨Complex.exp (Complex.I * (θ : ℂ)),
    mem_sphere_zero_iff_norm.mpr (norm_exp_I_mul_ofReal_crit θ)⟩
  set p₁ := TauCeti.unitDiscAutEquivProd ψ₁
  have hmul_coe : ((u₀ * p₁.1 : Circle) : ℂ) =
      Complex.exp (Complex.I * (θ : ℂ)) * (p₁.1 : ℂ) :=
    rfl
  have hψ₂_eq : ψ₂ = TauCeti.unitDiscAutEquivProd.symm (u₀ * p₁.1, p₁.2) := by
    apply Subtype.ext
    ext w
    rw [TauCeti.coe_unitDiscAutEquivProd_symm_apply,
      TauCeti.coe_unitDiscStandardAutomorphismEquiv_apply, hrot w,
      ← unitDiscAutExt_coe_unitDisc ψ₁ w, unitDiscAutExt_def, hmul_coe, mul_assoc]
  have hparam₂ : TauCeti.unitDiscAutEquivProd ψ₂ = (u₀ * p₁.1, p₁.2) := by
    rw [hψ₂_eq, Equiv.apply_symm_apply]
  have hnorm_ext : ‖unitDiscAutExt ψ₂ z‖ = ‖unitDiscAutExt ψ₁ z‖ := by
    rw [unitDiscAutExt_def ψ₂ z, unitDiscAutExt_def ψ₁ z, hparam₂]
    simp only [norm_mul, Circle.norm_coe, one_mul, p₁]
  have hnorm_deriv : ‖deriv (unitDiscAutExt ψ₂) z‖ = ‖deriv (unitDiscAutExt ψ₁) z‖ := by
    rw [norm_deriv_unitDiscAutExt_of_mem_closedBall ψ₂ hz,
      norm_deriv_unitDiscAutExt_of_mem_closedBall ψ₁ hz, hparam₂]
  rw [criticalBubble_def, criticalBubble_def, hnorm_ext, hnorm_deriv]

/-- Uniqueness modulo rotations: if `ψ₁, ψ₂ ∈ Aut(𝔻)` define the same `criticalBubble` on the open
unit disk `ball 0 1`, then there exists `θ ∈ ℝ` such that `ψ₂ = e^{iθ} ψ₁` on `Complex.UnitDisc`
and on `closedBall 0 1`. -/
theorem exists_rotation_of_criticalBubble_eq_on_ball {ψ₁ ψ₂ : TauCeti.unitDiscAut}
    (heq : ∀ z ∈ Metric.ball (0 : ℂ) 1, criticalBubble ψ₁ z = criticalBubble ψ₂ z) :
    ∃ θ : ℝ, (∀ z : Complex.UnitDisc,
        ((ψ₂.1 z : Complex.UnitDisc) : ℂ) =
          Complex.exp (Complex.I * (θ : ℂ)) * ((ψ₁.1 z : Complex.UnitDisc) : ℂ)) ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) 1,
        unitDiscAutExt ψ₂ z = Complex.exp (Complex.I * (θ : ℂ)) * unitDiscAutExt ψ₁ z) := by
  set G : TauCeti.unitDiscAut := ψ₂ * ψ₁⁻¹
  set p := TauCeti.unitDiscAutEquivProd G
  set b : Complex.UnitDisc := p.2
  have h0_ball : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self zero_lt_one
  set z₀ : ℂ := unitDiscAutExt ψ₁⁻¹ 0
  have hz₀_ball : z₀ ∈ Metric.ball (0 : ℂ) 1 :=
    mem_ball_zero_iff.mpr (norm_unitDiscAutExt_lt_one_of_mem_ball ψ₁⁻¹ h0_ball)
  have hz₀_cb : z₀ ∈ Metric.closedBall (0 : ℂ) 1 := Metric.ball_subset_closedBall hz₀_ball
  have hψ₁z₀ : unitDiscAutExt ψ₁ z₀ = 0 := unitDiscAutExt_inv_apply_of_mem_ball ψ₁ h0_ball
  have hψ₂z₀ : unitDiscAutExt ψ₂ z₀ = unitDiscAutExt G 0 := by
    have hmul := unitDiscAutExt_mul_of_mem_ball ψ₂ ψ₁⁻¹ h0_ball
    exact hmul.symm
  have hdG0 : deriv (unitDiscAutExt G) 0 * deriv (unitDiscAutExt ψ₁) z₀ =
      deriv (unitDiscAutExt ψ₂) z₀ := by
    have hG_comp : unitDiscAutExt G ∘ unitDiscAutExt ψ₁ =ᶠ[𝓝 z₀] unitDiscAutExt ψ₂ := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hz₀_ball] with w hw
      have hmul := unitDiscAutExt_mul_of_mem_ball G ψ₁ hw
      have hcancel : G * ψ₁ = ψ₂ := by simp [G]
      rw [hcancel] at hmul
      exact hmul.symm
    have hd1 := (analyticAt_unitDiscAutExt_of_mem_closedBall ψ₁ hz₀_cb
      ).differentiableAt.hasDerivAt
    have hdG := (analyticAt_unitDiscAutExt_of_mem_closedBall G
      (Metric.ball_subset_closedBall h0_ball)).differentiableAt.hasDerivAt
    rw [← hψ₁z₀] at hdG
    have hcomp := hdG.comp z₀ hd1
    have hderiv_eq := hcomp.deriv
    rw [hψ₁z₀, hG_comp.deriv_eq] at hderiv_eq
    exact hderiv_eq.symm
  have hcrit0 := heq z₀ hz₀_ball
  have hexp0 : Real.exp (-criticalBubble ψ₁ z₀) = Real.exp (-criticalBubble ψ₂ z₀) := by
    rw [hcrit0]
  rw [exp_neg_criticalBubble_of_mem_closedBall ψ₁ hz₀_cb,
    exp_neg_criticalBubble_of_mem_closedBall ψ₂ hz₀_cb, hψ₁z₀, hψ₂z₀] at hexp0
  have hG0_norm : ‖unitDiscAutExt G 0‖ = ‖(b : ℂ)‖ := by
    rw [unitDiscAutExt_def G 0]
    simp [b, p]
  have hdG0_norm : ‖deriv (unitDiscAutExt G) 0‖ = 1 - ‖(b : ℂ)‖ ^ 2 := by
    rw [norm_deriv_unitDiscAutExt_of_mem_closedBall G (Metric.ball_subset_closedBall h0_ball)]
    simp [b, p]
  have hd2_norm : ‖deriv (unitDiscAutExt ψ₂) z₀‖ =
      ‖deriv (unitDiscAutExt G) 0‖ * ‖deriv (unitDiscAutExt ψ₁) z₀‖ := by
    rw [← hdG0, norm_mul]
  rw [hG0_norm, hd2_norm, hdG0_norm, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero] at hexp0
  have hR_pos : 0 < criticalRadius := criticalRadius_pos
  have hd1_pos : 0 < ‖deriv (unitDiscAutExt ψ₁) z₀‖ :=
    norm_deriv_unitDiscAutExt_pos_of_mem_closedBall ψ₁ hz₀_cb
  have h1mb_pos : 0 < 1 - ‖(b : ℂ)‖ ^ 2 := one_sub_sq_norm_unitDisc_pos b
  have hden1_ne : 2 * criticalRadius * ‖deriv (unitDiscAutExt ψ₁) z₀‖ ≠ 0 := by positivity
  have hden2_ne : 2 * criticalRadius * ((1 - ‖(b : ℂ)‖ ^ 2) *
      ‖deriv (unitDiscAutExt ψ₁) z₀‖) ≠ 0 := by positivity
  have hcross : 1 - ‖(b : ℂ)‖ ^ 2 = 1 + criticalRadius ^ 2 * ‖(b : ℂ)‖ ^ 2 := by
    have hmul := (div_eq_div_iff hden1_ne hden2_ne).mp hexp0
    have hcancel : (2 * criticalRadius * ‖deriv (unitDiscAutExt ψ₁) z₀‖) * (1 - ‖(b : ℂ)‖ ^ 2) =
        (2 * criticalRadius * ‖deriv (unitDiscAutExt ψ₁) z₀‖) *
          (1 + criticalRadius ^ 2 * ‖(b : ℂ)‖ ^ 2) := by
      linarith
    exact mul_left_cancel₀ hden1_ne hcancel
  have hb_zero_norm : ‖(b : ℂ)‖ = 0 := by
    have hsq0 : (1 + criticalRadius ^ 2) * ‖(b : ℂ)‖ ^ 2 = 0 := by linarith
    have h1R_pos : 0 < 1 + criticalRadius ^ 2 := by positivity
    have hsq : ‖(b : ℂ)‖ ^ 2 = 0 := (mul_eq_zero.mp hsq0).resolve_left h1R_pos.ne'
    exact sq_eq_zero_iff.mp hsq
  have hb_zero : b = 0 := Complex.UnitDisc.coe_injective (norm_eq_zero.mp hb_zero_norm)
  obtain ⟨θ, hθ⟩ := circle_exists_exp_I_mul p.1
  have hG_ext (w : ℂ) : unitDiscAutExt G w = Complex.exp (Complex.I * (θ : ℂ)) * w := by
    rw [unitDiscAutExt_def G w]
    change (p.1 : ℂ) * ((w - (b : ℂ)) / (1 - (starRingEnd ℂ) (b : ℂ) * w)) = _
    rw [hb_zero, Complex.UnitDisc.coe_zero, sub_zero, map_zero, zero_mul, sub_zero, div_one, hθ]
  have hrot_disc : ∀ z : Complex.UnitDisc,
      ((ψ₂.1 z : Complex.UnitDisc) : ℂ) =
        Complex.exp (Complex.I * (θ : ℂ)) * ((ψ₁.1 z : Complex.UnitDisc) : ℂ) := by
    intro z
    have hcancel : G * ψ₁ = ψ₂ := by simp [G]
    have hz_ball : (z : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr z.norm_lt_one
    rw [← unitDiscAutExt_coe_unitDisc ψ₂ z, ← unitDiscAutExt_coe_unitDisc ψ₁ z, ← hcancel,
      unitDiscAutExt_mul_of_mem_ball G ψ₁ hz_ball, hG_ext]
  refine ⟨θ, hrot_disc, fun z hz ↦ ?_⟩
  set u₀ : Circle := ⟨Complex.exp (Complex.I * (θ : ℂ)),
    mem_sphere_zero_iff_norm.mpr (norm_exp_I_mul_ofReal_crit θ)⟩
  set p₁ := TauCeti.unitDiscAutEquivProd ψ₁
  have hmul_coe : ((u₀ * p₁.1 : Circle) : ℂ) = Complex.exp (Complex.I * (θ : ℂ)) * (p₁.1 : ℂ) :=
    rfl
  have hψ₂_eq : ψ₂ = TauCeti.unitDiscAutEquivProd.symm (u₀ * p₁.1, p₁.2) := by
    apply Subtype.ext
    ext w
    rw [TauCeti.coe_unitDiscAutEquivProd_symm_apply,
      TauCeti.coe_unitDiscStandardAutomorphismEquiv_apply, hrot_disc w,
      ← unitDiscAutExt_coe_unitDisc ψ₁ w, unitDiscAutExt_def, hmul_coe, mul_assoc]
  rw [hψ₂_eq, unitDiscAutExt_symm_param, unitDiscAutExt_def ψ₁ z, hmul_coe, mul_assoc]

/-- Uniqueness modulo rotations when `criticalBubble ψ₁ = criticalBubble ψ₂` on `closedBall 0 1`. -/
theorem exists_rotation_of_criticalBubble_eq_on_closedBall {ψ₁ ψ₂ : TauCeti.unitDiscAut}
    (heq : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, criticalBubble ψ₁ z = criticalBubble ψ₂ z) :
    ∃ θ : ℝ, (∀ z : Complex.UnitDisc,
        ((ψ₂.1 z : Complex.UnitDisc) : ℂ) =
          Complex.exp (Complex.I * (θ : ℂ)) * ((ψ₁.1 z : Complex.UnitDisc) : ℂ)) ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) 1,
        unitDiscAutExt ψ₂ z = Complex.exp (Complex.I * (θ : ℂ)) * unitDiscAutExt ψ₁ z) :=
  exists_rotation_of_criticalBubble_eq_on_ball
    fun z hz ↦ heq z (Metric.ball_subset_closedBall hz)

/-- Exact characterization of equality of critical bubbles: two disk automorphisms
`ψ₁, ψ₂ ∈ Aut(𝔻)` define the same `criticalBubble` on `closedBall 0 1` if and only if
`ψ₂ = e^{iθ} ψ₁` for some `θ ∈ ℝ`. -/
theorem criticalBubble_eq_iff_rotation (ψ₁ ψ₂ : TauCeti.unitDiscAut) :
    (∀ z ∈ Metric.closedBall (0 : ℂ) 1, criticalBubble ψ₁ z = criticalBubble ψ₂ z) ↔
      ∃ θ : ℝ, ∀ z : Complex.UnitDisc,
        ((ψ₂.1 z : Complex.UnitDisc) : ℂ) =
          Complex.exp (Complex.I * (θ : ℂ)) * ((ψ₁.1 z : Complex.UnitDisc) : ℂ) := by
  refine ⟨fun h ↦ ?_, fun ⟨θ, hθ⟩ z hz ↦ criticalBubble_eq_of_rotation hθ hz⟩
  obtain ⟨θ, hrot, _⟩ := exists_rotation_of_criticalBubble_eq_on_closedBall h
  exact ⟨θ, hrot⟩

/-! ### 5. Remark 1.4: Equivalence with the explicit spherical bubble representation -/

/-- Converse direction of the explicit spherical bubble representation: for every `ζ ∈ ball 0 1`,
setting `denom = ‖ζ‖² - 1 + √(2 (1 + ‖ζ‖⁴))`, `x₀ = (2 / denom) • ζ`, and `μ = (1 - ‖ζ‖²) / denom`,
the spherical bubble `log (2 μ / (‖z - x₀‖² + μ²))` coincides on `closedBall 0 1` with
`criticalBubble ψ` for an explicit disk automorphism `ψ ∈ Aut(𝔻)`. -/
theorem exists_criticalBubble_of_sphericalBubble {ζ : ℂ} (hζ : ζ ∈ Metric.ball (0 : ℂ) 1) :
    let denom : ℝ := ‖ζ‖ ^ 2 - 1 + Real.sqrt (2 * (1 + ‖ζ‖ ^ 4))
    let x₀ : ℂ := ((2 / denom : ℝ) : ℂ) * ζ
    let μ : ℝ := (1 - ‖ζ‖ ^ 2) / denom
    ∃ ψ : TauCeti.unitDiscAut, ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      sphericalBubble x₀ μ z = criticalBubble ψ z := by
  intro denom x₀ μ
  have hζ_lt : ‖ζ‖ < 1 := mem_ball_zero_iff.mp hζ
  have hζ_sq_lt : ‖ζ‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg ζ) hζ_lt two_ne_zero
  set s : ℝ := Real.sqrt (2 * (1 + ‖ζ‖ ^ 4))
  have hs_sq : s ^ 2 = 2 * (1 + ‖ζ‖ ^ 4) := Real.sq_sqrt (by positivity)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_gt : 1 - ‖ζ‖ ^ 2 < s := by
    have hlt : (1 - ‖ζ‖ ^ 2) ^ 2 < s ^ 2 := by
      rw [hs_sq]
      nlinarith [sq_nonneg (1 + ‖ζ‖ ^ 2)]
    nlinarith [sub_pos.mpr hζ_sq_lt]
  have hdenom_pos : 0 < denom := by
    change 0 < ‖ζ‖ ^ 2 - 1 + s
    linarith
  have hμ_pos : 0 < μ := div_pos (sub_pos.mpr hζ_sq_lt) hdenom_pos
  have hμ_sq_add_x₀ : ‖x₀‖ ^ 2 + μ ^ 2 - 1 = 2 * μ := by
    have hx₀_norm : ‖x₀‖ ^ 2 = 4 * ‖ζ‖ ^ 2 / denom ^ 2 := by
      dsimp only [x₀]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (by norm_num) hdenom_pos.le),
        mul_pow, div_pow]
      ring
    have hμ_sq : μ ^ 2 = (1 - ‖ζ‖ ^ 2) ^ 2 / denom ^ 2 := by
      dsimp only [μ]; rw [div_pow]
    have hdenom_sq : denom ^ 2 + 2 * (1 - ‖ζ‖ ^ 2) * denom = (1 + ‖ζ‖ ^ 2) ^ 2 := by
      change (‖ζ‖ ^ 2 - 1 + s) ^ 2 + 2 * (1 - ‖ζ‖ ^ 2) * (‖ζ‖ ^ 2 - 1 + s) = (1 + ‖ζ‖ ^ 2) ^ 2
      linear_combination hs_sq
    rw [hx₀_norm, hμ_sq]
    dsimp only [μ]
    field_simp [hdenom_pos.ne']
    linarith
  -- Construct an explicit affine spinor `A₀ + z • A₁` whose squared norm is `(‖z - x₀‖² + μ²) / μ`.
  set α : ℝ := 1 / Real.sqrt μ
  have hα_pos : 0 < α := div_pos one_pos (Real.sqrt_pos.mpr hμ_pos)
  have hα_sq : α ^ 2 = 1 / μ := by
    dsimp only [α]
    rw [div_pow, one_pow, Real.sq_sqrt hμ_pos.le]
  set A₀ : Fin 2 → ℂ := ![-(α : ℂ) * x₀, (α : ℂ) * (μ : ℂ)]
  set A₁ : Fin 2 → ℂ := ![(α : ℂ), 0]
  have hdet : wronskianDet A₁ A₀ = 1 := by
    rw [wronskianDet_def]
    simp only [A₀, A₁, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      zero_mul, sub_zero]
    rw [← mul_assoc, ← sq, ← Complex.ofReal_pow, hα_sq, ← Complex.ofReal_mul,
      one_div_mul_cancel hμ_pos.ne', Complex.ofReal_one]
  have hnorm_id : ∀ z : ℂ, vecNormSq (A₀ + z • A₁) = (‖z - x₀‖ ^ 2 + μ ^ 2) / μ := by
    intro z
    rw [vecNormSq_def]
    simp only [A₀, A₁, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, add_zero]
    have h0 : -(α : ℂ) * x₀ + z * (α : ℂ) = (α : ℂ) * (z - x₀) := by ring
    rw [h0, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hα_pos.le, Real.norm_of_nonneg hμ_pos.le, mul_pow, mul_pow, hα_sq]
    field_simp [hμ_pos.ne']
  have hrep : ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      vecNormSq (A₀ + z • A₁) / 2 = Real.exp (-sphericalBubble x₀ μ z) := by
    intro z _
    have hpos : 0 < 2 * μ / (‖z - x₀‖ ^ 2 + μ ^ 2) := div_pos (by positivity) (by positivity)
    rw [hnorm_id z, sphericalBubble_def, Real.exp_neg, Real.exp_log hpos, inv_div]
    field_simp [hμ_pos.ne']
  have hbdy : ∀ z ∈ Metric.sphere (0 : ℂ) 1,
      radialDeriv (fun w ↦ vecNormSq (A₀ + w • A₁)) z = vecNormSq (A₀ + z • A₁) - 2 := by
    intro z hz
    have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
    rw [radialDeriv_vecNormSq_affine A₀ A₁ hz, vecNormSq_affine_expand A₀ A₁ z, hz1, one_pow,
      one_mul]
    have hA0 : vecNormSq A₀ = (‖x₀‖ ^ 2 + μ ^ 2) / μ := by
      simpa using hnorm_id 0
    have hA1 : vecNormSq A₁ = 1 / μ := by
      simp [A₁, vecNormSq_def, Complex.norm_real, Real.norm_of_nonneg hα_pos.le, hα_sq]
    rw [hA0, hA1]
    have hdiff : (‖x₀‖ ^ 2 + μ ^ 2) / μ - 1 / μ = 2 := by
      rw [← sub_div, div_eq_iff hμ_pos.ne']
      linarith [hμ_sq_add_x₀]
    linarith
  exact affine_spinor_critical_classification hdet hrep hbdy

/-- Direct formula connecting a disk automorphism `ψ ∈ Aut(𝔻)` with center `a ∈ 𝔻` to a
spherical bubble `log (2 μ / (‖z - x₀‖² + μ²))` on `closedBall 0 1`. -/
theorem criticalBubble_eq_sphericalBubble (ψ : TauCeti.unitDiscAut) {z : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    let a : ℂ := ((TauCeti.unitDiscAutEquivProd ψ).2 : ℂ)
    let B : ℝ := criticalRadius ^ 2 + ‖a‖ ^ 2
    let x₀ : ℂ := (((1 + criticalRadius ^ 2) / B : ℝ) : ℂ) * a
    let μ : ℝ := criticalRadius * (1 - ‖a‖ ^ 2) / B
    criticalBubble ψ z = sphericalBubble x₀ μ z := by
  intro a B x₀ μ
  set p := TauCeti.unitDiscAutEquivProd ψ
  have ha_lt : ‖a‖ < 1 := p.2.norm_lt_one
  have h1ma_pos : 0 < 1 - ‖a‖ ^ 2 := sub_pos.mpr (pow_lt_one₀ (norm_nonneg a) ha_lt two_ne_zero)
  have hR_pos : 0 < criticalRadius := criticalRadius_pos
  have hB_pos : 0 < B := by positivity
  have hμ_pos : 0 < μ := div_pos (mul_pos hR_pos h1ma_pos) hB_pos
  have hden_pos : 0 < ‖1 - (starRingEnd ℂ) a * z‖ :=
    norm_one_sub_conj_mul_pos_of_mem_closedBall p.2 hz
  have hpsi_norm : ‖unitDiscAutExt ψ z‖ = ‖z - a‖ / ‖1 - (starRingEnd ℂ) a * z‖ := by
    rw [unitDiscAutExt_def, norm_mul, Circle.norm_coe, one_mul, norm_div]
  have hd_norm : ‖deriv (unitDiscAutExt ψ) z‖ =
      (1 - ‖a‖ ^ 2) / ‖1 - (starRingEnd ℂ) a * z‖ ^ 2 :=
    norm_deriv_unitDiscAutExt_of_mem_closedBall ψ hz
  rw [criticalBubble_def, sphericalBubble_def, hpsi_norm, hd_norm]
  congr 1
  have hpoly :
      ‖1 - (starRingEnd ℂ) a * z‖ ^ 2 + criticalRadius ^ 2 * ‖z - a‖ ^ 2 =
        B * (‖z - x₀‖ ^ 2 + μ ^ 2) := by
    have hLHS :
        ‖1 - (starRingEnd ℂ) a * z‖ ^ 2 + criticalRadius ^ 2 * ‖z - a‖ ^ 2 =
          (1 + criticalRadius ^ 2 * ‖a‖ ^ 2) + B * ‖z‖ ^ 2 -
            2 * (1 + criticalRadius ^ 2) * ((starRingEnd ℂ) a * z).re := by
      dsimp only [B]
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
        Complex.conj_re, Complex.conj_im]
      ring
    have hRHS :
        ‖z - x₀‖ ^ 2 =
          ‖z‖ ^ 2 - 2 * ((1 + criticalRadius ^ 2) / B) * ((starRingEnd ℂ) a * z).re +
            ((1 + criticalRadius ^ 2) / B) ^ 2 * ‖a‖ ^ 2 := by
      dsimp only [x₀]
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.conj_re, Complex.conj_im]
      ring
    have hconst :
        B * (((1 + criticalRadius ^ 2) / B) ^ 2 * ‖a‖ ^ 2 + μ ^ 2) =
          1 + criticalRadius ^ 2 * ‖a‖ ^ 2 := by
      dsimp only [μ]
      field_simp [hB_pos.ne']
      dsimp only [B]
      ring
    have hcross : B * (2 * ((1 + criticalRadius ^ 2) / B) * ((starRingEnd ℂ) a * z).re) =
        2 * (1 + criticalRadius ^ 2) * ((starRingEnd ℂ) a * z).re := by
      field_simp [hB_pos.ne']
    rw [hLHS, hRHS]
    linarith
  have hden_ne : ‖1 - (starRingEnd ℂ) a * z‖ ≠ 0 := hden_pos.ne'
  have hquad_pos : 0 < ‖z - x₀‖ ^ 2 + μ ^ 2 := by positivity
  have hstep :
      (1 + criticalRadius ^ 2 * (‖z - a‖ / ‖1 - (starRingEnd ℂ) a * z‖) ^ 2) =
        (‖1 - (starRingEnd ℂ) a * z‖ ^ 2 + criticalRadius ^ 2 * ‖z - a‖ ^ 2) /
          ‖1 - (starRingEnd ℂ) a * z‖ ^ 2 := by
    have hden_ne' : ‖1 - z * (starRingEnd ℂ) a‖ ≠ 0 := by simpa [mul_comm] using hden_ne
    rw [div_pow]
    field_simp [hden_ne, hden_ne']
  rw [hstep, hpoly]
  dsimp only [μ]
  field_simp [hden_ne, hB_pos.ne', hquad_pos.ne']

/-- Forward direction of the explicit spherical bubble representation: every critical bubble
`criticalBubble ψ` (`ψ ∈ Aut(𝔻)`) admits a representation `log (2 μ / (‖z - x₀‖² + μ²))` with
parameter `ζ ∈ ball 0 1`, `x₀ = (2 / denom) • ζ`, and `μ = (1 - ‖ζ‖²) / denom`, where
`denom = ‖ζ‖² - 1 + √(2 (1 + ‖ζ‖⁴))`. -/
theorem exists_sphericalBubble_of_criticalBubble (ψ : TauCeti.unitDiscAut) :
    ∃ ζ ∈ Metric.ball (0 : ℂ) 1,
      let denom : ℝ := ‖ζ‖ ^ 2 - 1 + Real.sqrt (2 * (1 + ‖ζ‖ ^ 4))
      let x₀ : ℂ := ((2 / denom : ℝ) : ℂ) * ζ
      let μ : ℝ := (1 - ‖ζ‖ ^ 2) / denom
      ∀ z ∈ Metric.closedBall (0 : ℂ) 1, criticalBubble ψ z = sphericalBubble x₀ μ z := by
  set p := TauCeti.unitDiscAutEquivProd ψ
  set aC : ℂ := (p.2 : ℂ)
  have ha_lt : ‖aC‖ < 1 := p.2.norm_lt_one
  have ha_sq_lt : ‖aC‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg aC) ha_lt two_ne_zero
  have h1ma_pos : 0 < 1 - ‖aC‖ ^ 2 := sub_pos.mpr ha_sq_lt
  have hR_pos : 0 < criticalRadius := criticalRadius_pos
  have hR_diff : 1 - criticalRadius ^ 2 = 2 * criticalRadius := one_sub_criticalRadius_sq
  set B : ℝ := criticalRadius ^ 2 + ‖aC‖ ^ 2
  have hB_pos : 0 < B := by positivity
  set x₀ : ℂ := (((1 + criticalRadius ^ 2) / B : ℝ) : ℂ) * aC
  set μ : ℝ := criticalRadius * (1 - ‖aC‖ ^ 2) / B
  have hμ_pos : 0 < μ := div_pos (mul_pos hR_pos h1ma_pos) hB_pos
  have hbubble_eq : ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      criticalBubble ψ z = sphericalBubble x₀ μ z :=
    fun z hz ↦ criticalBubble_eq_sphericalBubble ψ hz
  have hrel : ‖x₀‖ ^ 2 + μ ^ 2 = 1 + 2 * μ := by
    have hx₀_sq : ‖x₀‖ ^ 2 = ((1 + criticalRadius ^ 2) / B) ^ 2 * ‖aC‖ ^ 2 := by
      dsimp only [x₀]
      rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg (by positivity) hB_pos.le), mul_pow]
    rw [hx₀_sq]
    dsimp only [μ]
    field_simp [hB_pos.ne']
    have hB_sq_diff : (1 + criticalRadius ^ 2) ^ 2 * ‖aC‖ ^ 2 +
        criticalRadius ^ 2 * (1 - ‖aC‖ ^ 2) ^ 2 - B ^ 2 =
        (1 - criticalRadius ^ 2) * (1 - ‖aC‖ ^ 2) * B := by
      dsimp only [B]; ring
    linear_combination hB_sq_diff + (1 - ‖aC‖ ^ 2) * B * hR_diff
  -- Recover `ζ ∈ ball 0 1` from `(x₀, μ)` via `ζ = x₀ / (μ + √(‖x₀‖² + μ²))`.
  set r : ℝ := Real.sqrt (‖x₀‖ ^ 2 + μ ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr_sq : r ^ 2 = ‖x₀‖ ^ 2 + μ ^ 2 := Real.sq_sqrt (by positivity)
  have hrm_pos : 0 < μ + r := by positivity
  set ζ : ℂ := ((1 / (μ + r) : ℝ) : ℂ) * x₀
  have hζ_norm_sq : ‖ζ‖ ^ 2 = (r - μ) / (r + μ) := by
    dsimp only [ζ]
    rw [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg zero_le_one hrm_pos.le), mul_pow, one_div, inv_pow]
    have hx₀_eq : ‖x₀‖ ^ 2 = (r - μ) * (r + μ) := by linear_combination -hr_sq
    rw [hx₀_eq]
    have hrm_ne : r + μ ≠ 0 := by linarith
    field_simp [hrm_pos.ne', hrm_ne]
    ring
  have hζ_lt_one : ‖ζ‖ < 1 := by
    have hlt : ‖ζ‖ ^ 2 < 1 := by
      rw [hζ_norm_sq, div_lt_one (by linarith)]
      linarith
    nlinarith [norm_nonneg ζ]
  refine ⟨ζ, mem_ball_zero_iff.mpr hζ_lt_one, ?_⟩
  dsimp only
  set denom : ℝ := ‖ζ‖ ^ 2 - 1 + Real.sqrt (2 * (1 + ‖ζ‖ ^ 4))
  have h1mζ : 1 - ‖ζ‖ ^ 2 = 2 * μ / (r + μ) := by
    rw [hζ_norm_sq]
    have hrm_ne : r + μ ≠ 0 := by linarith
    field_simp [hrm_ne]
    ring
  have hrad_val : Real.sqrt (2 * (1 + ‖ζ‖ ^ 4)) = 2 * (1 + μ) / (r + μ) := by
    have hrm_pos' : 0 < r + μ := by linarith
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (div_nonneg (by positivity) hrm_pos'.le)]
    have hζ4 : ‖ζ‖ ^ 4 = ((r - μ) / (r + μ)) ^ 2 := by
      have h4 : ‖ζ‖ ^ 4 = (‖ζ‖ ^ 2) ^ 2 := by ring
      rw [h4, hζ_norm_sq]
    rw [hζ4]
    have hr2_rel : r ^ 2 = 1 + 2 * μ := by linarith [hr_sq, hrel]
    have hrm_ne : r + μ ≠ 0 := hrm_pos'.ne'
    have hnum_eq : (r + μ) ^ 2 + (r - μ) ^ 2 = 2 * (1 + μ) ^ 2 := by
      linear_combination 2 * hr2_rel
    field_simp [hrm_ne]
    exact hnum_eq
  have hdenom_eq : denom = 2 / (r + μ) := by
    dsimp only [denom]
    rw [hrad_val, show ‖ζ‖ ^ 2 - 1 = -(1 - ‖ζ‖ ^ 2) by ring, h1mζ]
    have hrm_ne : r + μ ≠ 0 := by linarith
    field_simp [hrm_ne]
    ring
  have hx₀_eq : ((2 / denom : ℝ) : ℂ) * ζ = x₀ := by
    dsimp only [ζ]
    rw [hdenom_eq, ← mul_assoc, ← Complex.ofReal_mul]
    have hmul : 2 / (2 / (r + μ)) * (1 / (μ + r)) = 1 := by
      have hrm_ne : r + μ ≠ 0 := by linarith
      field_simp [hrm_pos.ne', hrm_ne]
      ring
    rw [hmul, Complex.ofReal_one, one_mul]
  have hμ_eq : (1 - ‖ζ‖ ^ 2) / denom = μ := by
    rw [h1mζ, hdenom_eq]
    have hrm_ne : r + μ ≠ 0 := by linarith
    field_simp [hrm_ne]
  rw [hx₀_eq, hμ_eq]
  exact hbubble_eq

end Papers.arxiv_2609_12847
