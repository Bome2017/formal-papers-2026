module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael López, "A necessary condition for
   cylindrical curves in terms of curvature and torsion", arXiv:2605.13022v1,
   https://arxiv.org/abs/2605.13022v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_13022.Defs
public import Papers.arxiv_2605_13022.FrenetCharacterization
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Geometry.DifferentialGeometry.FrenetSerretMatrix
import PaperLib.Geometry.DifferentialGeometry.Lancret
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2605_13022.FrenetFrame
import Papers.arxiv_2605_13022.SymmetryAndSphere

/-!
# Explicit Cylindrical Curve Examples: Planar Curves, Ellipse, and Viviani's Curve

This module formalizes Section 4 of Rafael López's paper `arXiv:2605.13022`, verifying the
compatibility polynomial `\eqref{eq7}`, the first-order ODE `\eqref{p1}`, and the resultant ODE
`\eqref{e1}` on explicit classical cylindrical curves under standard Lean axioms:

1. **Planar curves and the tilted ellipse** (Section 4.1): integration of `\eqref{p1}` at
   $\tau = 0$ giving `\eqref{p5}`, recovery of the cylinder radius `\eqref{k5}` in terms of
   $\kappa_{\max}$ and $\kappa_{\min}$ (yielding $\rho = b$ for an ellipse with semi-axes $a, b$),
   and an explicit tilted ellipse `tiltedEllipse` on a circular cylinder with curvature bounds
   and $\tau = 0$.
2. **Viviani's curve** (Section 4.2): explicit cylinder and sphere membership, speed, curvature,
   torsion, arc-length derivative $\kappa'(s)$ (with corrected `\eqref{31}` / L592 coefficients),
   the spherical invariant `\eqref{es}`, reduction of `\eqref{p1}` to `\eqref{31}` and
   `\eqref{eq:simplified_ODE}` with ansatz $u = 2$ and $\psi(t) = 2/(3 + \cos t)$, direct
   verification of `\eqref{eq5}` / `\eqref{eq7}` / `\eqref{e1}`, and an arc-length-parametrized
   $C^4$ witness for `Theorem \ref{t1}` with non-constant curvature and nonzero torsion.

## Main declarations

- `Papers.«arxiv-2605.13022».planar_fundamentalPsi_eq_mul_rpow`,
  `Papers.«arxiv-2605.13022».planar_fundamentalPsi_at_max`,
  `Papers.«arxiv-2605.13022».planar_cylindricalPoly_rpow_eq`,
  `Papers.«arxiv-2605.13022».planar_cylinder_radius_of_min`,
  `Papers.«arxiv-2605.13022».ellipse_radius_eq_minor_semiaxis`: planar $\tau = 0$ integration
  and ellipse cylinder-radius recovery.
- `Papers.«arxiv-2605.13022».tiltedEllipse`,
  `Papers.«arxiv-2605.13022».tiltedEllipse_mem_circularCylinder`,
  `Papers.«arxiv-2605.13022».frenetCurvature_tiltedEllipse`,
  `Papers.«arxiv-2605.13022».frenetTorsion_tiltedEllipse`: explicit planar tilted ellipse on a
  circular cylinder.
- `Papers.«arxiv-2605.13022».vivianiCurve`, `Papers.«arxiv-2605.13022».vivianiSpeed`,
  `Papers.«arxiv-2605.13022».vivianiKappa`, `Papers.«arxiv-2605.13022».vivianiTau`,
  `Papers.«arxiv-2605.13022».vivianiKappaArcDeriv`, `Papers.«arxiv-2605.13022».vivianiPsi`,
  `Papers.«arxiv-2605.13022».vivianiArcLen`: Viviani's curve and its Frenet invariants.
- `Papers.«arxiv-2605.13022».viviani_sphericalInvariant_eq`,
  `Papers.«arxiv-2605.13022».viviani_simplified_ode_31`,
  `Papers.«arxiv-2605.13022».viviani_simplified_ode_of_ode_31`,
  `Papers.«arxiv-2605.13022».viviani_simplified_ode_ansatz`,
  `Papers.«arxiv-2605.13022».viviani_eval_cylindricalPoly_eq_zero`,
  `Papers.«arxiv-2605.13022».viviani_cylindricalPsiSqODE`,
  `Papers.«arxiv-2605.13022».viviani_cylindricalElimODE_eq_zero`,
  `Papers.«arxiv-2605.13022».viviani_theorem1_witness`: spherical, simplified ODE, polynomial,
  and arc-length-reparametrized witness results for Viviani's curve.

## Source correspondence

- Section 4.1 (`cylindrical-curve-revised.tex:539-557`), `\eqref{p5}`, `\eqref{k5}`:
  `planar_fundamentalPsi_eq_mul_rpow`, `planar_fundamentalPsi_at_max`,
  `planar_cylindricalPoly_rpow_eq`, `planar_cylinder_radius_of_min`,
  `ellipse_radius_eq_minor_semiaxis`, `tiltedEllipse`.
- Section 4.2 (`cylindrical-curve-revised.tex:562-620`), `\eqref{31}`,
  `\eqref{eq:simplified_ODE}`:
  `vivianiCurve`, `vivianiSpeed`, `vivianiKappa`, `vivianiTau`, `vivianiKappaArcDeriv`,
  `vivianiPsi`, `vivianiArcLen`, `vivianiCurve_mem_circularCylinderAt`, `norm_vivianiCurve_eq`,
  `norm_deriv_vivianiCurve`, `frenetCurvature_vivianiCurve`, `frenetTorsion_vivianiCurve`,
  `hasDerivAt_vivianiKappa_div_speed`, `viviani_sphericalInvariant_eq`,
  `viviani_one_sub_cosAlpha_sq_eq`, `viviani_ode_31_of_cylindricalPsiSignODE`,
  `viviani_simplified_ode_31`, `viviani_simplified_ode_of_ode_31`,
  `viviani_simplified_ode_ansatz`, `viviani_cylindricalPsiSqODE`,
  `viviani_eval_cylindricalPoly_eq_zero`, `viviani_cylindricalElimODE_eq_zero`,
  `viviani_theorem1_witness`.
-/

public section

open InnerProductGeometry Polynomial Set WithLp
open scoped ContDiff RealInnerProductSpace

namespace Papers.arxiv_2605_13022

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Private Euclidean, Trigonometric, and Reparametrization Helpers -/

private lemma inner_toLp_vec3 (a₀ a₁ a₂ b₀ b₁ b₂ : ℝ) :
    ⟪(toLp 2 ![a₀, a₁, a₂] : ℝ³), toLp 2 ![b₀, b₁, b₂]⟫ = a₀ * b₀ + a₁ * b₁ + a₂ * b₂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm, ofLp_toLp,
    ofLp_toLp, Matrix.vec3_dotProduct]
  dsimp only [Matrix.cons_val]

private lemma norm_sq_toLp_vec3 (a₀ a₁ a₂ : ℝ) :
    ‖(toLp 2 ![a₀, a₁, a₂] : ℝ³)‖ ^ 2 = a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_toLp_vec3]
  ring

private lemma hasDerivAt_vec3 {f₀ f₁ f₂ : ℝ → ℝ} {a₀ a₁ a₂ t : ℝ}
    (h₀ : HasDerivAt f₀ a₀ t) (h₁ : HasDerivAt f₁ a₁ t) (h₂ : HasDerivAt f₂ a₂ t) :
    HasDerivAt (fun s ↦ (toLp 2 ![f₀ s, f₁ s, f₂ s] : ℝ³)) (toLp 2 ![a₀, a₁, a₂]) t := by
  rw [← hasDerivWithinAt_univ, hasDerivWithinAt_iff_hasFDerivWithinAt,
    hasFDerivWithinAt_euclidean]
  intro i
  have hclm : PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i ∘L
      ContinuousLinearMap.toSpanSingleton ℝ (toLp 2 ![a₀, a₁, a₂] : ℝ³) =
      ContinuousLinearMap.toSpanSingleton ℝ ((![a₀, a₁, a₂] : Fin 3 → ℝ) i) := by ext; simp
  rw [hclm, ← hasDerivWithinAt_iff_hasFDerivWithinAt, hasDerivWithinAt_univ]
  fin_cases i <;> assumption

private lemma contDiff_vec3 {n : ℕ∞ω} {f₀ f₁ f₂ : ℝ → ℝ}
    (h₀ : ContDiff ℝ n f₀) (h₁ : ContDiff ℝ n f₁) (h₂ : ContDiff ℝ n f₂) :
    ContDiff ℝ n (fun t ↦ (toLp 2 ![f₀ t, f₁ t, f₂ t] : ℝ³)) := by
  refine contDiff_euclidean.mpr fun i ↦ ?_
  fin_cases i <;> assumption

private lemma apply_eq_of_hasDerivAt_zero_Ioo {a b : ℝ} {f : ℝ → ℝ}
    (hf : ∀ s ∈ Ioo a b, HasDerivAt f 0 s) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Ioo a b) (ht₂ : t₂ ∈ Ioo a b) : f t₁ = f t₂ := by
  refine (convex_Ioo a b).is_const_of_fderivWithin_eq_zero
    (fun s hs ↦ (hf s hs).differentiableAt.differentiableWithinAt) (fun s hs ↦ ?_) ht₁ ht₂
  rw [fderivWithin_of_isOpen isOpen_Ioo hs]
  ext
  simp [(hf s hs).deriv]

private lemma norm_unitVec_e3 : ‖(toLp 2 ![0, 0, (1 : ℝ)] : ℝ³)‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [one_pow, norm_sq_toLp_vec3]; norm_num

private lemma three_add_cos_pos (t : ℝ) : 0 < 3 + Real.cos t := by
  linarith [Real.neg_one_le_cos t]

private lemma thirteen_add_three_cos_pos (t : ℝ) : 0 < 13 + 3 * Real.cos t := by
  linarith [Real.neg_one_le_cos t]

private lemma sqrt_three_add_cos_ne (t : ℝ) : √(3 + Real.cos t) ≠ 0 :=
  (Real.sqrt_pos.mpr (three_add_cos_pos t)).ne'

private lemma sqrt_thirteen_add_three_cos_ne (t : ℝ) : √(13 + 3 * Real.cos t) ≠ 0 :=
  (Real.sqrt_pos.mpr (thirteen_add_three_cos_pos t)).ne'

private lemma sq_sqrt_three_add_cos (t : ℝ) : √(3 + Real.cos t) ^ 2 = 3 + Real.cos t :=
  Real.sq_sqrt (three_add_cos_pos t).le

private lemma sq_sqrt_thirteen_add_three_cos (t : ℝ) :
    √(13 + 3 * Real.cos t) ^ 2 = 13 + 3 * Real.cos t :=
  Real.sq_sqrt (thirteen_add_three_cos_pos t).le

private lemma pow4_sqrt_three_add_cos (t : ℝ) :
    √(3 + Real.cos t) ^ 4 = (3 + Real.cos t) ^ 2 := by
  rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, sq_sqrt_three_add_cos]

private lemma pow6_sqrt_three_add_cos (t : ℝ) :
    √(3 + Real.cos t) ^ 6 = (3 + Real.cos t) ^ 3 := by
  rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, sq_sqrt_three_add_cos]

private lemma pow3_sq_sqrt_three_add_cos (t : ℝ) :
    (√(3 + Real.cos t) ^ 3) ^ 2 = (3 + Real.cos t) ^ 3 := by
  rw [← pow_mul, pow6_sqrt_three_add_cos]

private lemma cos_half_sq_eq (t : ℝ) : Real.cos (t / 2) ^ 2 = (1 + Real.cos t) / 2 := by
  have h := Real.cos_two_mul (t / 2)
  rw [show 2 * (t / 2) = t by ring] at h
  linarith

private lemma sin_half_sq_eq (t : ℝ) : Real.sin (t / 2) ^ 2 = (1 - Real.cos t) / 2 := by
  have h1 := cos_half_sq_eq t
  have h2 := Real.sin_sq_add_cos_sq (t / 2)
  linarith

private lemma sin_eq_two_sin_cos_half (t : ℝ) :
    Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by
  have h := Real.sin_two_mul (t / 2)
  rwa [show 2 * (t / 2) = t by ring] at h

private lemma frenetCurvature_comp_of_pos {r : ℝ → ℝ³} {φ : ℝ → ℝ} {s : ℝ}
    (hφ : ContDiffAt ℝ 2 φ s) (hφ' : 0 < deriv φ s) (hr : ContDiffAt ℝ 2 r (φ s)) :
    frenetCurvature (fun u ↦ r (φ u)) s = frenetCurvature r (φ s) := by
  let γ : ℝ → ℝ³ := fun u ↦ r (φ u)
  have hd1_ev : deriv γ =ᶠ[nhds s] fun u ↦ deriv φ u • deriv r (φ u) := by
    filter_upwards [hφ.eventually (by simp), hφ.continuousAt.eventually (hr.eventually (by simp))]
      with u hφu hru
    exact ((hru.differentiableAt (by norm_num)).hasDerivAt.scomp u
      (hφu.differentiableAt (by norm_num)).hasDerivAt).deriv
  have hd1_s : deriv γ s = deriv φ s • deriv r (φ s) := hd1_ev.self_of_nhds
  have hφ1 : HasDerivAt (deriv φ) (deriv (deriv φ) s) s :=
    ((hφ.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  have hr1 : HasDerivAt (deriv r) (deriv (deriv r) (φ s)) (φ s) :=
    ((hr.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  have hrφ1 : HasDerivAt (fun u ↦ deriv r (φ u)) (deriv φ s • deriv (deriv r) (φ s)) s :=
    hr1.scomp s (hφ.differentiableAt (by norm_num)).hasDerivAt
  have hd2_s : deriv (deriv γ) s =
      deriv (deriv φ) s • deriv r (φ s) + deriv φ s ^ 2 • deriv (deriv r) (φ s) := by
    rw [hd1_ev.deriv_eq]
    exact (hφ1.smul hrφ1).deriv.trans (by rw [smul_smul, ← sq, add_comm])
  rw [frenetCurvature_eq_norm_crossProduct_div, frenetCurvature_eq_norm_crossProduct_div,
    ← cross3_def, ← cross3_def, hd1_s, hd2_s, cross3_add_right, cross3_smul_left,
    cross3_smul_right, cross3_self, smul_zero, smul_zero, zero_add, cross3_smul_left,
    cross3_smul_right, smul_smul, norm_smul, norm_smul, Real.norm_of_nonneg hφ'.le,
    Real.norm_of_nonneg (by positivity), mul_pow]
  have hpow : deriv φ s * deriv φ s ^ 2 = deriv φ s ^ 3 := by ring
  rw [hpow, mul_div_mul_left _ _ (pow_ne_zero 3 hφ'.ne')]

private lemma frenetTorsion_comp_of_pos {r : ℝ → ℝ³} {φ : ℝ → ℝ} {s : ℝ}
    (hφ : ContDiffAt ℝ 3 φ s) (hφ' : 0 < deriv φ s) (hr : ContDiffAt ℝ 3 r (φ s))
    (hreg : deriv r (φ s) ≠ 0) (hacc : curveNormalAccel r (φ s) ≠ 0) :
    frenetTorsion (fun u ↦ r (φ u)) s = frenetTorsion r (φ s) := by
  let γ : ℝ → ℝ³ := fun u ↦ r (φ u)
  have hγ_cd : ContDiffAt ℝ 3 γ s := hr.comp s hφ
  have hφ_ev : ∀ᶠ u in nhds s, ContDiffAt ℝ 3 φ u := hφ.eventually (by simp)
  have hr_ev : ∀ᶠ u in nhds s, ContDiffAt ℝ 3 r (φ u) :=
    hφ.continuousAt.eventually (hr.eventually (by simp))
  have hd1_ev : deriv γ =ᶠ[nhds s] fun u ↦ deriv φ u • deriv r (φ u) := by
    filter_upwards [hφ_ev, hr_ev] with u hφu hru
    exact ((hru.differentiableAt (by norm_num)).hasDerivAt.scomp u
      (hφu.differentiableAt (by norm_num)).hasDerivAt).deriv
  have hd2_ev : deriv (deriv γ) =ᶠ[nhds s] fun u ↦
      deriv (deriv φ) u • deriv r (φ u) + deriv φ u ^ 2 • deriv (deriv r) (φ u) := by
    filter_upwards [hφ_ev, hr_ev, hd1_ev.eventually_nhds] with u hφu hru h1u
    rw [Filter.EventuallyEq.deriv_eq h1u]
    have hφ1u : HasDerivAt (deriv φ) (deriv (deriv φ) u) u :=
      ((hφu.derivWithin (m := 2) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
    have hr1u : HasDerivAt (deriv r) (deriv (deriv r) (φ u)) (φ u) :=
      ((hru.derivWithin (m := 2) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
    have hrφ1u : HasDerivAt (fun v ↦ deriv r (φ v)) (deriv φ u • deriv (deriv r) (φ u)) u :=
      hr1u.scomp u (hφu.differentiableAt (by norm_num)).hasDerivAt
    exact (hφ1u.smul hrφ1u).deriv.trans (by rw [smul_smul, ← sq, add_comm])
  have hd1_s : deriv γ s = deriv φ s • deriv r (φ s) := hd1_ev.self_of_nhds
  have hd2_s : deriv (deriv γ) s =
      deriv (deriv φ) s • deriv r (φ s) + deriv φ s ^ 2 • deriv (deriv r) (φ s) :=
    hd2_ev.self_of_nhds
  have hd3_s : deriv (deriv (deriv γ)) s =
      deriv (deriv (deriv φ)) s • deriv r (φ s) +
        (3 * deriv φ s * deriv (deriv φ) s) • deriv (deriv r) (φ s) +
        deriv φ s ^ 3 • deriv (deriv (deriv r)) (φ s) := by
    rw [hd2_ev.deriv_eq]
    have hφ1 : HasDerivAt (deriv φ) (deriv (deriv φ) s) s :=
      ((hφ.derivWithin (m := 2) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
    have hφ2 : HasDerivAt (deriv (deriv φ)) (deriv (deriv (deriv φ)) s) s :=
      (((hφ.derivWithin (m := 2) (by norm_num)).derivWithin (m := 1)
        (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
    have hr1 : HasDerivAt (deriv r) (deriv (deriv r) (φ s)) (φ s) :=
      ((hr.derivWithin (m := 2) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
    have hr2 : HasDerivAt (deriv (deriv r)) (deriv (deriv (deriv r)) (φ s)) (φ s) :=
      (((hr.derivWithin (m := 2) (by norm_num)).derivWithin (m := 1)
        (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
    have hrφ1 := hr1.scomp s (hφ.differentiableAt (by norm_num)).hasDerivAt
    have hrφ2 := hr2.scomp s (hφ.differentiableAt (by norm_num)).hasDerivAt
    have hsum := ((hφ2.smul hrφ1).add ((hφ1.pow 2).smul hrφ2)).deriv
    refine hsum.trans ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, smul_smul, Pi.pow_apply,
      Function.comp_apply]
    module
  have hreg_γ : deriv γ s ≠ 0 := by rw [hd1_s]; exact smul_ne_zero hφ'.ne' hreg
  have hκ_pos : 0 < frenetCurvature γ s := by
    rw [frenetCurvature_comp_of_pos (hφ.of_le (by norm_num)) hφ' (hr.of_le (by norm_num))]
    exact frenetCurvature_pos_iff.mpr ⟨hreg, hacc⟩
  have hacc_γ : curveNormalAccel γ s ≠ 0 := (frenetCurvature_pos_iff.mp hκ_pos).2
  let W : ℝ³ := cross3 (deriv r (φ s)) (deriv (deriv r) (φ s))
  have hW_γ : cross3 (deriv γ s) (deriv (deriv γ) s) = deriv φ s ^ 3 • W := by
    rw [hd1_s, hd2_s, cross3_add_right, cross3_smul_left, cross3_smul_right, cross3_self,
      smul_zero, smul_zero, zero_add, cross3_smul_left, cross3_smul_right, smul_smul]
    congr 1; ring
  have hW1 : ⟪W, deriv r (φ s)⟫ = 0 := inner_cross3_left_self _ _
  have hW2 : ⟪W, deriv (deriv r) (φ s)⟫ = 0 := inner_cross3_right_self _ _
  rw [frenetTorsion_eq_inner_crossProduct_div hγ_cd hreg_γ hacc_γ,
    frenetTorsion_eq_inner_crossProduct_div hr hreg hacc, ← cross3_def, ← cross3_def, hW_γ,
    hd3_s, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
  simp only [inner_add_right, real_inner_smul_left, real_inner_smul_right, hW1, hW2, mul_zero,
    add_zero, zero_add]
  have hc6 : deriv φ s ^ 6 ≠ 0 := pow_ne_zero 6 hφ'.ne'
  rw [show deriv φ s ^ 3 * (deriv φ s ^ 3 * ⟪W, deriv (deriv (deriv r)) (φ s)⟫) =
      deriv φ s ^ 6 * ⟪W, deriv (deriv (deriv r)) (φ s)⟫ by ring,
    show (deriv φ s ^ 3) ^ 2 * ‖W‖ ^ 2 = deriv φ s ^ 6 * ‖W‖ ^ 2 by ring,
    mul_div_mul_left _ _ hc6]

/-! ### Planar Curves and Elliptical Cylinder Sections -/

/-- For a $C^3$ unit-speed planar curve ($\tau \equiv 0$) on a circular cylinder with $\kappa > 0$
and $\psi > 0$, integrating the compatibility ODE yields $\psi(s) = C_0 \kappa(s)^{2/3}$ for a
positive constant $C_0 > 0$. -/
theorem planar_fundamentalPsi_eq_mul_rpow {r : ℝ → ℝ³} {p₀ a : ℝ³} {ρ c d : ℝ}
    (ha : ‖a‖ = 1) (hr : ContDiffOn ℝ 3 r (Ioo c d))
    (hunit : ∀ s ∈ Ioo c d, ‖deriv r s‖ = 1)
    (hcyl : ∀ s ∈ Ioo c d, r s ∈ circularCylinderAt p₀ a ρ)
    (hκ : ∀ s ∈ Ioo c d, 0 < frenetCurvature r s)
    (hτ : ∀ s ∈ Ioo c d, frenetTorsion r s = 0)
    (hψ : ∀ s ∈ Ioo c d, 0 < fundamentalPsi r a s) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ s ∈ Ioo c d, fundamentalPsi r a s = C₀ * (frenetCurvature r s) ^ ((2 : ℝ) / 3) := by
  by_cases hcd : c < d
  · let s₀ : ℝ := (c + d) / 2
    have hs₀ : s₀ ∈ Ioo c d := ⟨by dsimp [s₀]; linarith, by dsimp [s₀]; linarith⟩
    let g : ℝ → ℝ := fun t ↦
      Real.log (fundamentalPsi r a t) - ((2 : ℝ) / 3) * Real.log (frenetCurvature r t)
    have hg_zero : ∀ s ∈ Ioo c d, HasDerivAt g 0 s := fun s hs ↦ by
      have hrs : ContDiffAt ℝ 3 r s := hr.contDiffAt (isOpen_Ioo.mem_nhds hs)
      have hus_ev : ∀ᶠ t in nhds s, ‖deriv r t‖ = 1 :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) hunit
      have hκ_has := hasDerivAt_frenetCurvature hrs hus_ev (hκ s hs)
      have hψ_has : HasDerivAt (fundamentalPsi r a) (deriv (fundamentalPsi r a) s) s :=
        (hasDerivAt_fundamentalPsi (hrs.of_le (by norm_num)) (hunit s hs)).congr_deriv
          (deriv_fundamentalPsi (hrs.of_le (by norm_num)) (hunit s hs)).symm
      have hode := fundamentalPsi_sq_ode_of_mem_circularCylinderAt ha hs hcyl hr hunit (hκ s hs)
      rw [cylindricalPsiSqODE_def, hτ s hs] at hode
      have hlin : 3 * frenetCurvature r s * deriv (fundamentalPsi r a) s -
          2 * fundamentalPsi r a s * deriv (frenetCurvature r) s = 0 := by
        have h1 : (3 * frenetCurvature r s * deriv (fundamentalPsi r a) s -
            2 * fundamentalPsi r a s * deriv (frenetCurvature r) s) ^ 2 = 0 := by linarith
        exact sq_eq_zero_iff.mp h1
      have hd := (hψ_has.log (hψ s hs).ne').sub
        ((hκ_has.log (hκ s hs).ne').const_mul ((2 : ℝ) / 3))
      refine hd.congr_deriv ?_
      have hψne : fundamentalPsi r a s ≠ 0 := (hψ s hs).ne'
      have hκne : frenetCurvature r s ≠ 0 := (hκ s hs).ne'
      field_simp [hψne, hκne]
      linarith
    let C₀ : ℝ := fundamentalPsi r a s₀ / (frenetCurvature r s₀) ^ ((2 : ℝ) / 3)
    have hC₀ : 0 < C₀ := div_pos (hψ s₀ hs₀) (Real.rpow_pos_of_pos (hκ s₀ hs₀) _)
    refine ⟨C₀, hC₀, fun s hs ↦ ?_⟩
    have hconst : g s = g s₀ := apply_eq_of_hasDerivAt_zero_Ioo hg_zero hs hs₀
    have hexp_eq := congrArg Real.exp hconst
    have hexp_eval : ∀ t ∈ Ioo c d,
        Real.exp (g t) = fundamentalPsi r a t / (frenetCurvature r t) ^ ((2 : ℝ) / 3) :=
      fun t ht ↦ by
        dsimp [g]
        rw [Real.exp_sub, Real.exp_log (hψ t ht),
          show ((2 : ℝ) / 3) * Real.log (frenetCurvature r t) =
            Real.log (frenetCurvature r t) * ((2 : ℝ) / 3) by ring,
          ← Real.rpow_def_of_pos (hκ t ht)]
    rw [hexp_eval s hs, hexp_eval s₀ hs₀] at hexp_eq
    have hκpos : 0 < (frenetCurvature r s) ^ ((2 : ℝ) / 3) :=
      Real.rpow_pos_of_pos (hκ s hs) _
    exact (div_eq_iff hκpos.ne').mp hexp_eq
  · exact ⟨1, one_pos, fun s hs ↦ absurd (hs.1.trans hs.2) hcd⟩

/-- Evaluating the planar integration formula at a point $s_m$ where $\psi(s_m) = 1$ determines
$\psi(s) = (\kappa(s) / \kappa(s_m))^{2/3}$. -/
theorem planar_fundamentalPsi_at_max {r : ℝ → ℝ³} {p₀ a : ℝ³} {ρ c d sₘ κₘ : ℝ}
    (ha : ‖a‖ = 1) (hr : ContDiffOn ℝ 3 r (Ioo c d))
    (hunit : ∀ s ∈ Ioo c d, ‖deriv r s‖ = 1)
    (hcyl : ∀ s ∈ Ioo c d, r s ∈ circularCylinderAt p₀ a ρ)
    (hκ : ∀ s ∈ Ioo c d, 0 < frenetCurvature r s)
    (hτ : ∀ s ∈ Ioo c d, frenetTorsion r s = 0)
    (hψ : ∀ s ∈ Ioo c d, 0 < fundamentalPsi r a s)
    (hsₘ : sₘ ∈ Ioo c d) (hψₘ : fundamentalPsi r a sₘ = 1)
    (hκₘ : frenetCurvature r sₘ = κₘ) :
    ∀ s ∈ Ioo c d, fundamentalPsi r a s = (frenetCurvature r s / κₘ) ^ ((2 : ℝ) / 3) := by
  obtain ⟨C₀, _, hC₀⟩ := planar_fundamentalPsi_eq_mul_rpow ha hr hunit hcyl hκ hτ hψ
  have hκₘ_pos : 0 < κₘ := hκₘ ▸ hκ sₘ hsₘ
  have hm := hC₀ sₘ hsₘ
  rw [hψₘ, hκₘ] at hm
  have hC₀_eq : C₀ = (κₘ ^ ((2 : ℝ) / 3))⁻¹ := eq_inv_of_mul_eq_one_left hm.symm
  intro s hs
  rw [hC₀ s hs, hC₀_eq, inv_mul_eq_div, ← Real.div_rpow (hκ s hs).le hκₘ_pos.le]

/-- Substituting $\psi = C_0 \kappa^{2/3}$ into the degree-$8$ compatibility polynomial at
$\tau = 0$ yields the planar first-order ODE relating $\kappa'^2$ and $\kappa$. -/
theorem planar_cylindricalPoly_rpow_eq {ρ κ κ' C₀ : ℝ}
    (hρ : 0 < ρ) (hκ : 0 < κ) (hC₀ : 0 < C₀)
    (hpoly : (cylindricalPoly ρ κ κ' 0).eval (C₀ * κ ^ ((2 : ℝ) / 3)) = 0) :
    (C₀ / 9) * κ ^ (-(4 : ℝ) / 3) * κ' ^ 2 =
      (1 / ρ ^ 2) * (1 - C₀ * κ ^ ((2 : ℝ) / 3)) *
        (ρ ^ 2 * κ ^ 2 - C₀ ^ 2 * κ ^ ((4 : ℝ) / 3)) := by
  let ψ : ℝ := C₀ * κ ^ ((2 : ℝ) / 3)
  have hψ_pos : 0 < ψ := mul_pos hC₀ (Real.rpow_pos_of_pos hκ _)
  have hψ2 : ψ ^ 2 = C₀ ^ 2 * κ ^ ((4 : ℝ) / 3) := by
    dsimp [ψ]
    rw [mul_pow, ← Real.rpow_natCast (κ ^ _), ← Real.rpow_mul hκ.le]
    norm_num
  have hk_pow : κ ^ (-(4 : ℝ) / 3) * κ ^ 2 = κ ^ ((2 : ℝ) / 3) := by
    rw [← Real.rpow_natCast κ 2, ← Real.rpow_add hκ]
    norm_num
  rw [eval_cylindricalPoly] at hpoly
  have hsq0 : (ρ ^ 2 * ψ ^ 2 * κ' ^ 2 +
      κ ^ 2 * (ρ ^ 2 * κ ^ 2 - ψ ^ 2) * (ρ ^ 2 * 0 ^ 2 + 9 * ψ * (ψ - 1))) ^ 2 = 0 := by
    linarith
  have hraw := sq_eq_zero_iff.mp hsq0
  change ρ ^ 2 * ψ ^ 2 * κ' ^ 2 +
      κ ^ 2 * (ρ ^ 2 * κ ^ 2 - ψ ^ 2) * (ρ ^ 2 * 0 ^ 2 + 9 * ψ * (ψ - 1)) = 0 at hraw
  have hcleared :
      9 * ρ ^ 2 * κ ^ 2 * ψ * ((C₀ / 9) * κ ^ (-(4 : ℝ) / 3) * κ' ^ 2) =
        9 * ρ ^ 2 * κ ^ 2 * ψ * ((1 / ρ ^ 2) * (1 - ψ) * (ρ ^ 2 * κ ^ 2 - ψ ^ 2)) := by
    have h1 : 9 * ρ ^ 2 * κ ^ 2 * ψ * ((C₀ / 9) * κ ^ (-(4 : ℝ) / 3) * κ' ^ 2) =
        ρ ^ 2 * ψ * C₀ * (κ ^ (-(4 : ℝ) / 3) * κ ^ 2) * κ' ^ 2 := by ring
    rw [h1, hk_pow]
    have h2 : ρ ^ 2 * ψ * C₀ * κ ^ ((2 : ℝ) / 3) * κ' ^ 2 = ρ ^ 2 * ψ ^ 2 * κ' ^ 2 := by
      dsimp [ψ]; ring
    rw [h2]
    have h3 : 9 * ρ ^ 2 * κ ^ 2 * ψ * ((1 / ρ ^ 2) * (1 - ψ) * (ρ ^ 2 * κ ^ 2 - ψ ^ 2)) =
        -(κ ^ 2 * (ρ ^ 2 * κ ^ 2 - ψ ^ 2) * (ρ ^ 2 * 0 ^ 2 + 9 * ψ * (ψ - 1))) := by
      field_simp [hρ.ne']; ring
    rw [h3]
    linarith
  have hmul_ne : 9 * ρ ^ 2 * κ ^ 2 * ψ ≠ 0 := by positivity
  have hres := mul_left_cancel₀ hmul_ne hcleared
  rwa [hψ2] at hres

/-- Cylinder radius recovery for a non-circular planar curve ($\kappa_{\min} \neq \kappa_{\max}$):
evaluating at a curvature critical point $s_{\min}$ gives
$\rho = \kappa_{\max}^{-2/3} \kappa_{\min}^{-1/3}$. -/
theorem planar_cylinder_radius_of_min {r : ℝ → ℝ³} {p₀ a : ℝ³}
    {ρ c d sₘ s_min κₘ κ_min : ℝ}
    (hρ : 0 < ρ) (ha : ‖a‖ = 1) (hr : ContDiffOn ℝ 3 r (Ioo c d))
    (hunit : ∀ s ∈ Ioo c d, ‖deriv r s‖ = 1)
    (hcyl : ∀ s ∈ Ioo c d, r s ∈ circularCylinderAt p₀ a ρ)
    (hκ : ∀ s ∈ Ioo c d, 0 < frenetCurvature r s)
    (hτ : ∀ s ∈ Ioo c d, frenetTorsion r s = 0)
    (hψ : ∀ s ∈ Ioo c d, 0 < fundamentalPsi r a s)
    (hsₘ : sₘ ∈ Ioo c d) (hψₘ : fundamentalPsi r a sₘ = 1)
    (hκₘ : frenetCurvature r sₘ = κₘ)
    (hs_min : s_min ∈ Ioo c d) (hκ_min : frenetCurvature r s_min = κ_min)
    (hderiv : deriv (frenetCurvature r) s_min = 0) (hne : κ_min ≠ κₘ) :
    ρ = κₘ ^ (-(2 : ℝ) / 3) * κ_min ^ (-(1 : ℝ) / 3) := by
  have hκₘ_pos : 0 < κₘ := hκₘ ▸ hκ sₘ hsₘ
  have hκ_min_pos : 0 < κ_min := hκ_min ▸ hκ s_min hs_min
  let C₀ : ℝ := κₘ ^ (-(2 : ℝ) / 3)
  have hC₀_pos : 0 < C₀ := Real.rpow_pos_of_pos hκₘ_pos _
  have hψ_at := planar_fundamentalPsi_at_max ha hr hunit hcyl hκ hτ hψ hsₘ hψₘ hκₘ s_min hs_min
  have hψ_eq : fundamentalPsi r a s_min = C₀ * κ_min ^ ((2 : ℝ) / 3) := by
    rw [hψ_at, hκ_min, Real.div_rpow hκ_min_pos.le hκₘ_pos.le]
    dsimp [C₀]
    rw [show -(2 : ℝ) / 3 = -((2 : ℝ) / 3) by ring, Real.rpow_neg hκₘ_pos.le, div_eq_inv_mul]
  have hpoly := eval_fundamentalPsi_cylindricalPoly_eq_zero_of_mem_circularCylinderAt
    ha hs_min hcyl hr hunit (hκ s_min hs_min)
  rw [hκ_min, hderiv, hτ s_min hs_min, hψ_eq] at hpoly
  have hode := planar_cylindricalPoly_rpow_eq hρ hκ_min_pos hC₀_pos hpoly
  rw [zero_pow two_ne_zero, mul_zero] at hode
  have h1_ne : 1 - C₀ * κ_min ^ ((2 : ℝ) / 3) ≠ 0 := by
    intro h0
    have hpow : (κ_min / κₘ) ^ ((2 : ℝ) / 3) = 1 := by
      rw [← hκ_min, ← hψ_at, hψ_eq]; linarith
    have hpow32 := congrArg (fun x : ℝ ↦ x ^ ((3 : ℝ) / 2)) hpow
    rw [← Real.rpow_mul (div_pos hκ_min_pos hκₘ_pos).le,
      show ((2 : ℝ) / 3) * ((3 : ℝ) / 2) = 1 by norm_num, Real.rpow_one, Real.one_rpow] at hpow32
    exact hne ((div_eq_one_iff_eq hκₘ_pos.ne').mp hpow32)
  have hfac : ρ ^ 2 * κ_min ^ 2 - C₀ ^ 2 * κ_min ^ ((4 : ℝ) / 3) = 0 := by
    have hprod := mul_eq_zero.mp hode.symm
    exact hprod.resolve_left (mul_ne_zero (one_div_ne_zero (pow_ne_zero 2 hρ.ne')) h1_ne)
  have hsq : (ρ * κ_min) ^ 2 = (C₀ * κ_min ^ ((2 : ℝ) / 3)) ^ 2 := by
    rw [mul_pow, mul_pow, ← Real.rpow_natCast (κ_min ^ _), ← Real.rpow_mul hκ_min_pos.le]
    norm_num; linarith
  have hlin : ρ * κ_min = C₀ * κ_min ^ ((2 : ℝ) / 3) :=
    (sq_eq_sq₀ (mul_pos hρ hκ_min_pos).le
      (mul_pos hC₀_pos (Real.rpow_pos_of_pos hκ_min_pos _)).le).mp hsq
  have hk_shift : κ_min ^ ((2 : ℝ) / 3) / κ_min = κ_min ^ (-(1 : ℝ) / 3) := by
    rw [show -(1 : ℝ) / 3 = (2 : ℝ) / 3 - 1 by ring, Real.rpow_sub hκ_min_pos, Real.rpow_one]
  rw [← eq_div_iff hκ_min_pos.ne', mul_div_assoc, hk_shift] at hlin
  exact hlin

/-- Substituting the extreme curvatures $\kappa_{\max} = a / b^2$ and $\kappa_{\min} = b / a^2$
of an ellipse with semi-axes $a, b > 0$ into $\kappa_{\max}^{-2/3} \kappa_{\min}^{-1/3}$
recovers the minor semi-axis $b$. -/
theorem ellipse_radius_eq_minor_semiaxis {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a / b ^ 2) ^ (-(2 : ℝ) / 3) * (b / a ^ 2) ^ (-(1 : ℝ) / 3) = b := by
  have h1 : (a / b ^ 2) ^ (-(2 : ℝ) / 3) = a ^ (-(2 : ℝ) / 3) * b ^ ((4 : ℝ) / 3) := by
    rw [Real.div_rpow ha.le (pow_nonneg hb.le 2), ← Real.rpow_natCast b 2,
      ← Real.rpow_mul hb.le, div_eq_mul_inv, ← Real.rpow_neg hb.le]
    norm_num
  have h2 : (b / a ^ 2) ^ (-(1 : ℝ) / 3) = b ^ (-(1 : ℝ) / 3) * a ^ ((2 : ℝ) / 3) := by
    rw [Real.div_rpow hb.le (pow_nonneg ha.le 2), ← Real.rpow_natCast a 2,
      ← Real.rpow_mul ha.le, div_eq_mul_inv, ← Real.rpow_neg ha.le]
    norm_num
  rw [h1, h2]
  calc a ^ (-(2 : ℝ) / 3) * b ^ ((4 : ℝ) / 3) * (b ^ (-(1 : ℝ) / 3) * a ^ ((2 : ℝ) / 3))
      = (a ^ (-(2 : ℝ) / 3) * a ^ ((2 : ℝ) / 3)) * (b ^ ((4 : ℝ) / 3) * b ^ (-(1 : ℝ) / 3)) := by
          ring
    _ = a ^ ((-(2 : ℝ) / 3) + (2 : ℝ) / 3) * b ^ (((4 : ℝ) / 3) + -(1 : ℝ) / 3) := by
          rw [← Real.rpow_add ha, ← Real.rpow_add hb]
    _ = b := by norm_num

/-- Explicit tilted ellipse $\mathbf{r}(t) = (b \cos t, b \sin t, h \cos t)$ on a circular
cylinder of radius $b$ around the $z$-axis. -/
noncomputable def tiltedEllipse (b h t : ℝ) : ℝ³ :=
  toLp 2 ![b * Real.cos t, b * Real.sin t, h * Real.cos t]

/-- Definitional unfolding of `tiltedEllipse`. -/
lemma tiltedEllipse_def (b h t : ℝ) :
    tiltedEllipse b h t = toLp 2 ![b * Real.cos t, b * Real.sin t, h * Real.cos t] := by
  rfl

/-- First coordinate of `tiltedEllipse`. -/
@[simp, grind =]
lemma tiltedEllipse_apply_zero (b h t : ℝ) : (tiltedEllipse b h t).ofLp 0 = b * Real.cos t := by
  rfl

/-- Second coordinate of `tiltedEllipse`. -/
@[simp, grind =]
lemma tiltedEllipse_apply_one (b h t : ℝ) : (tiltedEllipse b h t).ofLp 1 = b * Real.sin t := by
  rfl

/-- Third coordinate of `tiltedEllipse`. -/
@[simp, grind =]
lemma tiltedEllipse_apply_two (b h t : ℝ) : (tiltedEllipse b h t).ofLp 2 = h * Real.cos t := by
  rfl

/-- Every point of `tiltedEllipse b h` lies on the vertical circular cylinder of radius $b$. -/
theorem tiltedEllipse_mem_circularCylinder (b h t : ℝ) :
    tiltedEllipse b h t ∈ circularCylinder (toLp 2 ![0, 0, 1]) b := by
  rw [mem_circularCylinder_iff, tiltedEllipse_def, norm_sq_toLp_vec3, inner_toLp_vec3]
  linear_combination b ^ 2 * Real.cos_sq_add_sin_sq t

/-- `tiltedEllipse b h` is $C^n$ for every smoothness order $n$. -/
theorem contDiff_tiltedEllipse (b h : ℝ) {n : ℕ∞ω} : ContDiff ℝ n (tiltedEllipse b h) := by
  rw [show tiltedEllipse b h =
      fun t ↦ toLp 2 ![b * Real.cos t, b * Real.sin t, h * Real.cos t] from
    funext (tiltedEllipse_def b h)]
  exact contDiff_vec3 (contDiff_const.mul Real.contDiff_cos)
    (contDiff_const.mul Real.contDiff_sin) (contDiff_const.mul Real.contDiff_cos)

private lemma deriv_tiltedEllipse (b h t : ℝ) :
    deriv (tiltedEllipse b h) t = toLp 2 ![-b * Real.sin t, b * Real.cos t, -h * Real.sin t] := by
  rw [funext (tiltedEllipse_def b h)]
  exact (hasDerivAt_vec3 (((Real.hasDerivAt_cos t).const_mul b).congr_deriv (by ring))
    ((Real.hasDerivAt_sin t).const_mul b)
    (((Real.hasDerivAt_cos t).const_mul h).congr_deriv (by ring))).deriv

private lemma deriv2_tiltedEllipse (b h t : ℝ) :
    deriv (deriv (tiltedEllipse b h)) t =
      toLp 2 ![-b * Real.cos t, -b * Real.sin t, -h * Real.cos t] := by
  rw [funext (deriv_tiltedEllipse b h)]
  exact (hasDerivAt_vec3 (((Real.hasDerivAt_sin t).const_mul (-b)).congr_deriv (by ring))
    (((Real.hasDerivAt_cos t).const_mul b).congr_deriv (by ring))
    (((Real.hasDerivAt_sin t).const_mul (-h)).congr_deriv (by ring))).deriv

private lemma deriv3_tiltedEllipse (b h t : ℝ) :
    deriv (deriv (deriv (tiltedEllipse b h))) t =
      toLp 2 ![b * Real.sin t, -b * Real.cos t, h * Real.sin t] := by
  rw [funext (deriv2_tiltedEllipse b h)]
  exact (hasDerivAt_vec3 (((Real.hasDerivAt_cos t).const_mul (-b)).congr_deriv (by ring))
    (((Real.hasDerivAt_sin t).const_mul (-b)).congr_deriv (by ring))
    (((Real.hasDerivAt_cos t).const_mul (-h)).congr_deriv (by ring))).deriv

private lemma norm_deriv_tiltedEllipse {b : ℝ} (hb : 0 < b) (h t : ℝ) :
    ‖deriv (tiltedEllipse b h) t‖ = √(b ^ 2 + h ^ 2 * Real.sin t ^ 2) := by
  refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
  rw [Real.sq_sqrt (by positivity), deriv_tiltedEllipse, norm_sq_toLp_vec3]
  linear_combination b ^ 2 * Real.sin_sq_add_cos_sq t

private lemma cross3_deriv_tiltedEllipse (b h t : ℝ) :
    cross3 (deriv (tiltedEllipse b h) t) (deriv (deriv (tiltedEllipse b h)) t) =
      toLp 2 ![-b * h, 0, b ^ 2] := by
  rw [deriv_tiltedEllipse, deriv2_tiltedEllipse]
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, cross3_apply_zero, Matrix.cons_val]
    linear_combination -(b * h) * Real.cos_sq_add_sin_sq t
  · simp only [Fin.mk_one, Fin.isValue, cross3_apply_one, Matrix.cons_val]; ring
  · simp only [Fin.reduceFinMk, Fin.isValue, cross3_apply_two, Matrix.cons_val]
    linear_combination b ^ 2 * Real.sin_sq_add_cos_sq t

private lemma norm_cross3_deriv_tiltedEllipse {b : ℝ} (hb : 0 < b) (h t : ℝ) :
    ‖cross3 (deriv (tiltedEllipse b h) t) (deriv (deriv (tiltedEllipse b h)) t)‖ =
      √(b ^ 2 + h ^ 2) * b := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, Real.sq_sqrt (by positivity), cross3_deriv_tiltedEllipse, norm_sq_toLp_vec3]
  ring

/-- Frenet curvature of `tiltedEllipse b h` at parameter $t$. -/
theorem frenetCurvature_tiltedEllipse {b : ℝ} (hb : 0 < b) (h t : ℝ) :
    frenetCurvature (tiltedEllipse b h) t =
      √(b ^ 2 + h ^ 2) * b / (√(b ^ 2 + h ^ 2 * Real.sin t ^ 2)) ^ 3 := by
  rw [frenetCurvature_eq_norm_crossProduct_div, ← cross3_def,
    norm_cross3_deriv_tiltedEllipse hb, norm_deriv_tiltedEllipse hb]

/-- `tiltedEllipse b h` has strictly positive curvature everywhere for $b > 0$. -/
theorem frenetCurvature_tiltedEllipse_pos {b : ℝ} (hb : 0 < b) (h t : ℝ) :
    0 < frenetCurvature (tiltedEllipse b h) t := by
  rw [frenetCurvature_tiltedEllipse hb]
  have h1 : 0 < √(b ^ 2 + h ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have h2 : 0 < √(b ^ 2 + h ^ 2 * Real.sin t ^ 2) := Real.sqrt_pos.mpr (by positivity)
  positivity

/-- `tiltedEllipse b h` is planar, so its Frenet torsion vanishes identically. -/
theorem frenetTorsion_tiltedEllipse {b : ℝ} (hb : 0 < b) (h t : ℝ) :
    frenetTorsion (tiltedEllipse b h) t = 0 := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp (frenetCurvature_tiltedEllipse_pos hb h t)
  rw [frenetTorsion_eq_inner_crossProduct_div (contDiff_tiltedEllipse b h).contDiffAt hreg hacc,
    ← cross3_def, cross3_deriv_tiltedEllipse, deriv3_tiltedEllipse, inner_toLp_vec3]
  have hzero : -b * h * (b * Real.sin t) + 0 * (-b * Real.cos t) + b ^ 2 * (h * Real.sin t) = 0 :=
    by ring
  rw [hzero, zero_div]

/-- Curvature of `tiltedEllipse b h` at the vertex $t = 0$ equals $\sqrt{b^2 + h^2} / b^2$. -/
theorem frenetCurvature_tiltedEllipse_zero {b : ℝ} (hb : 0 < b) (h : ℝ) :
    frenetCurvature (tiltedEllipse b h) 0 = √(b ^ 2 + h ^ 2) / b ^ 2 := by
  rw [frenetCurvature_tiltedEllipse hb, Real.sin_zero, zero_pow two_ne_zero, mul_zero, add_zero,
    Real.sqrt_sq hb.le]
  field_simp [hb.ne']

/-- Curvature of `tiltedEllipse b h` at the vertex $t = \pi / 2$ equals
$b / (\sqrt{b^2 + h^2})^2$. -/
theorem frenetCurvature_tiltedEllipse_pi_div_two {b : ℝ} (hb : 0 < b) (h : ℝ) :
    frenetCurvature (tiltedEllipse b h) (Real.pi / 2) = b / (√(b ^ 2 + h ^ 2)) ^ 2 := by
  rw [frenetCurvature_tiltedEllipse hb, Real.sin_pi_div_two, one_pow, mul_one]
  have hs : 0 < √(b ^ 2 + h ^ 2) := Real.sqrt_pos.mpr (by positivity)
  field_simp [hs.ne']

/-! ### Viviani's Curve and Verification of the Compatibility Equations -/

/-- Standard parametrization $\mathbf{r}(t) = \rho (1 + \cos t, \sin t, 2 \sin(t/2))$ of
Viviani's curve on the cylinder of radius $\rho$ and sphere of radius $2\rho$. -/
noncomputable def vivianiCurve (ρ t : ℝ) : ℝ³ :=
  toLp 2 ![ρ * (1 + Real.cos t), ρ * Real.sin t, 2 * ρ * Real.sin (t / 2)]

/-- Definitional unfolding of `vivianiCurve`. -/
lemma vivianiCurve_def (ρ t : ℝ) :
    vivianiCurve ρ t = toLp 2 ![ρ * (1 + Real.cos t), ρ * Real.sin t, 2 * ρ * Real.sin (t / 2)] :=
  by rfl

/-- First coordinate of `vivianiCurve`. -/
@[simp, grind =]
lemma vivianiCurve_apply_zero (ρ t : ℝ) : (vivianiCurve ρ t).ofLp 0 = ρ * (1 + Real.cos t) := by
  rfl

/-- Second coordinate of `vivianiCurve`. -/
@[simp, grind =]
lemma vivianiCurve_apply_one (ρ t : ℝ) : (vivianiCurve ρ t).ofLp 1 = ρ * Real.sin t := by
  rfl

/-- Third coordinate of `vivianiCurve`. -/
@[simp, grind =]
lemma vivianiCurve_apply_two (ρ t : ℝ) :
    (vivianiCurve ρ t).ofLp 2 = 2 * ρ * Real.sin (t / 2) := by
  rfl

/-- Parametric speed $v(t) = \rho \sqrt{(3 + \cos t)/2}$ of `vivianiCurve ρ`. -/
noncomputable def vivianiSpeed (ρ t : ℝ) : ℝ :=
  ρ * √((3 + Real.cos t) / 2)

/-- Definitional unfolding of `vivianiSpeed`. -/
lemma vivianiSpeed_def (ρ t : ℝ) : vivianiSpeed ρ t = ρ * √((3 + Real.cos t) / 2) := by rfl

/-- Frenet curvature $\kappa(t) = \frac{\sqrt{13 + 3\cos t}}{\rho (\sqrt{3 + \cos t})^3}$ of
`vivianiCurve ρ`. -/
noncomputable def vivianiKappa (ρ t : ℝ) : ℝ :=
  √(13 + 3 * Real.cos t) / (ρ * (√(3 + Real.cos t)) ^ 3)

/-- Definitional unfolding of `vivianiKappa`. -/
lemma vivianiKappa_def (ρ t : ℝ) :
    vivianiKappa ρ t = √(13 + 3 * Real.cos t) / (ρ * (√(3 + Real.cos t)) ^ 3) := by rfl

/-- Frenet torsion $\tau(t) = \frac{6\cos(t/2)}{\rho (13 + 3\cos t)}$ of `vivianiCurve ρ`. -/
noncomputable def vivianiTau (ρ t : ℝ) : ℝ :=
  6 * Real.cos (t / 2) / (ρ * (13 + 3 * Real.cos t))

/-- Definitional unfolding of `vivianiTau`. -/
lemma vivianiTau_def (ρ t : ℝ) :
    vivianiTau ρ t = 6 * Real.cos (t / 2) / (ρ * (13 + 3 * Real.cos t)) := by rfl

/-- Corrected arc-length derivative
$\kappa'(s) = \frac{3\sqrt{2}\sin t (5 + \cos t)}{\rho^2 (3 + \cos t)^3 \sqrt{13 + 3\cos t}}$
of the curvature of `vivianiCurve ρ`. -/
noncomputable def vivianiKappaArcDeriv (ρ t : ℝ) : ℝ :=
  3 * √2 * Real.sin t * (5 + Real.cos t) /
    (ρ ^ 2 * (3 + Real.cos t) ^ 3 * √(13 + 3 * Real.cos t))

/-- Definitional unfolding of `vivianiKappaArcDeriv`. -/
lemma vivianiKappaArcDeriv_def (ρ t : ℝ) :
    vivianiKappaArcDeriv ρ t =
      3 * √2 * Real.sin t * (5 + Real.cos t) /
        (ρ ^ 2 * (3 + Real.cos t) ^ 3 * √(13 + 3 * Real.cos t)) := by
  rfl

/-- Explicit solution $\psi(t) = \frac{2}{3 + \cos t}$ for `vivianiCurve`. -/
noncomputable def vivianiPsi (t : ℝ) : ℝ :=
  2 / (3 + Real.cos t)

/-- Definitional unfolding of `vivianiPsi`. -/
lemma vivianiPsi_def (t : ℝ) : vivianiPsi t = 2 / (3 + Real.cos t) := by rfl

/-- Arc-length function $s(t) = \int_0^t v(u)\,du$ for `vivianiCurve ρ`. -/
noncomputable def vivianiArcLen (ρ t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..t, vivianiSpeed ρ u

/-- Definitional unfolding of `vivianiArcLen`. -/
lemma vivianiArcLen_def (ρ t : ℝ) : vivianiArcLen ρ t = ∫ u in (0 : ℝ)..t, vivianiSpeed ρ u := by
  rfl

/-- `vivianiCurve ρ` lies on the circular cylinder of radius $\rho$ centered at $(\rho, 0, 0)$
with axis $(0, 0, 1)$. -/
theorem vivianiCurve_mem_circularCylinderAt (ρ t : ℝ) :
    vivianiCurve ρ t ∈ circularCylinderAt (toLp 2 ![ρ, 0, 0]) (toLp 2 ![0, 0, 1]) ρ := by
  rw [mem_circularCylinderAt_iff, vivianiCurve_def]
  have hsub : (toLp 2 ![ρ * (1 + Real.cos t), ρ * Real.sin t, 2 * ρ * Real.sin (t / 2)] : ℝ³) -
      toLp 2 ![ρ, 0, 0] =
      toLp 2 ![ρ * Real.cos t, ρ * Real.sin t, 2 * ρ * Real.sin (t / 2)] := by
    ext i; fin_cases i <;> simp; ring
  rw [hsub, norm_sq_toLp_vec3, inner_toLp_vec3]
  linear_combination ρ ^ 2 * Real.cos_sq_add_sin_sq t

/-- For $\rho \ge 0$, `vivianiCurve ρ` lies on the origin-centered sphere of radius $2\rho$. -/
theorem norm_vivianiCurve_eq {ρ : ℝ} (hρ : 0 ≤ ρ) (t : ℝ) : ‖vivianiCurve ρ t‖ = 2 * ρ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [vivianiCurve_def, norm_sq_toLp_vec3]
  have hs := sin_half_sq_eq t
  have hcs := Real.cos_sq_add_sin_sq t
  linear_combination 4 * ρ ^ 2 * hs + ρ ^ 2 * hcs

/-- `vivianiCurve ρ` is $C^n$ for every smoothness order $n$. -/
theorem contDiff_vivianiCurve (ρ : ℝ) {n : ℕ∞ω} : ContDiff ℝ n (vivianiCurve ρ) := by
  rw [show vivianiCurve ρ =
      fun t ↦ toLp 2 ![ρ * (1 + Real.cos t), ρ * Real.sin t, 2 * ρ * Real.sin (t / 2)] from
    funext (vivianiCurve_def ρ)]
  exact contDiff_vec3 (contDiff_const.mul (contDiff_const.add Real.contDiff_cos))
    (contDiff_const.mul Real.contDiff_sin)
    (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_id.div_const 2)))

private lemma deriv_vivianiCurve (ρ t : ℝ) :
    deriv (vivianiCurve ρ) t =
      toLp 2 ![-ρ * Real.sin t, ρ * Real.cos t, ρ * Real.cos (t / 2)] := by
  rw [funext (vivianiCurve_def ρ)]
  have h0 : HasDerivAt (fun u ↦ ρ * (1 + Real.cos u)) (-ρ * Real.sin t) t :=
    ((Real.hasDerivAt_cos t).const_add 1 |>.const_mul ρ).congr_deriv (by ring)
  have h1 : HasDerivAt (fun u ↦ ρ * Real.sin u) (ρ * Real.cos t) t :=
    (Real.hasDerivAt_sin t).const_mul ρ
  have h2 : HasDerivAt (fun u ↦ 2 * ρ * Real.sin (u / 2)) (ρ * Real.cos (t / 2)) t := by
    have hs := (Real.hasDerivAt_sin (t / 2)).comp t ((hasDerivAt_id t).div_const 2)
    exact (hs.const_mul (2 * ρ)).congr_deriv (by ring)
  exact (hasDerivAt_vec3 h0 h1 h2).deriv

private lemma deriv2_vivianiCurve (ρ t : ℝ) :
    deriv (deriv (vivianiCurve ρ)) t =
      toLp 2 ![-ρ * Real.cos t, -ρ * Real.sin t, -(ρ / 2) * Real.sin (t / 2)] := by
  rw [funext (deriv_vivianiCurve ρ)]
  have h0 : HasDerivAt (fun u ↦ -ρ * Real.sin u) (-ρ * Real.cos t) t :=
    ((Real.hasDerivAt_sin t).const_mul (-ρ)).congr_deriv (by ring)
  have h1 : HasDerivAt (fun u ↦ ρ * Real.cos u) (-ρ * Real.sin t) t :=
    ((Real.hasDerivAt_cos t).const_mul ρ).congr_deriv (by ring)
  have h2 : HasDerivAt (fun u ↦ ρ * Real.cos (u / 2)) (-(ρ / 2) * Real.sin (t / 2)) t := by
    have hc := (Real.hasDerivAt_cos (t / 2)).comp t ((hasDerivAt_id t).div_const 2)
    exact (hc.const_mul ρ).congr_deriv (by ring)
  exact (hasDerivAt_vec3 h0 h1 h2).deriv

private lemma deriv3_vivianiCurve (ρ t : ℝ) :
    deriv (deriv (deriv (vivianiCurve ρ))) t =
      toLp 2 ![ρ * Real.sin t, -ρ * Real.cos t, -(ρ / 4) * Real.cos (t / 2)] := by
  rw [funext (deriv2_vivianiCurve ρ)]
  have h0 : HasDerivAt (fun u ↦ -ρ * Real.cos u) (ρ * Real.sin t) t :=
    ((Real.hasDerivAt_cos t).const_mul (-ρ)).congr_deriv (by ring)
  have h1 : HasDerivAt (fun u ↦ -ρ * Real.sin u) (-ρ * Real.cos t) t :=
    ((Real.hasDerivAt_sin t).const_mul (-ρ)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun u ↦ -(ρ / 2) * Real.sin (u / 2)) (-(ρ / 4) * Real.cos (t / 2)) t := by
    have hs := (Real.hasDerivAt_sin (t / 2)).comp t ((hasDerivAt_id t).div_const 2)
    exact (hs.const_mul (-(ρ / 2))).congr_deriv (by ring)
  exact (hasDerivAt_vec3 h0 h1 h2).deriv

/-- For $\rho > 0$, `vivianiSpeed ρ t` is strictly positive everywhere. -/
theorem vivianiSpeed_pos {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) : 0 < vivianiSpeed ρ t := by
  rw [vivianiSpeed_def]
  exact mul_pos hρ (Real.sqrt_pos.mpr (div_pos (three_add_cos_pos t) zero_lt_two))

/-- Speed of `vivianiCurve ρ` at parameter $t$. -/
theorem norm_deriv_vivianiCurve {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) :
    ‖deriv (vivianiCurve ρ) t‖ = vivianiSpeed ρ t := by
  rw [vivianiSpeed_def]
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, Real.sq_sqrt (div_pos (three_add_cos_pos t) zero_lt_two).le,
    deriv_vivianiCurve, norm_sq_toLp_vec3]
  have hcs := Real.cos_sq_add_sin_sq t
  have hch := cos_half_sq_eq t
  linear_combination ρ ^ 2 * hcs + ρ ^ 2 * hch

private lemma cross3_deriv_vivianiCurve (ρ t : ℝ) :
    cross3 (deriv (vivianiCurve ρ) t) (deriv (deriv (vivianiCurve ρ)) t) =
      toLp 2 ![ρ ^ 2 * Real.sin (t / 2) * (Real.cos (t / 2) ^ 2 + 1 / 2),
        -(ρ ^ 2 * Real.cos (t / 2) ^ 3), ρ ^ 2] := by
  rw [deriv_vivianiCurve, deriv2_vivianiCurve]
  have hs2 := sin_eq_two_sin_cos_half t
  have hcs := Real.cos_sq_add_sin_sq t
  have hch := cos_half_sq_eq t
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, cross3_apply_zero, Matrix.cons_val]
    have hcos_half : Real.cos t = 2 * Real.cos (t / 2) ^ 2 - 1 := by linarith
    rw [hcos_half, hs2]; ring
  · simp only [Fin.mk_one, Fin.isValue, cross3_apply_one, Matrix.cons_val]
    have hcos_half : Real.cos t = 2 * Real.cos (t / 2) ^ 2 - 1 := by linarith
    rw [hcos_half, hs2]
    linear_combination -(ρ ^ 2 * Real.cos (t / 2)) * (Real.sin_sq_add_cos_sq (t / 2))
  · simp only [Fin.reduceFinMk, Fin.isValue, cross3_apply_two, Matrix.cons_val]
    linear_combination ρ ^ 2 * hcs

private lemma norm_cross3_deriv_vivianiCurve {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) :
    ‖cross3 (deriv (vivianiCurve ρ) t) (deriv (deriv (vivianiCurve ρ)) t)‖ =
      ρ ^ 2 * √(13 + 3 * Real.cos t) / (2 * √2) := by
  have h13 := thirteen_add_three_cos_pos t
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [cross3_deriv_vivianiCurve, norm_sq_toLp_vec3]
  simp only [div_pow, mul_pow, Real.sq_sqrt h13.le, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hch := cos_half_sq_eq t
  have hcs := Real.sin_sq_add_cos_sq (t / 2)
  set c := Real.cos (t / 2)
  have hc2 : Real.cos t = 2 * c ^ 2 - 1 := by linarith
  rw [hc2]
  linear_combination ρ ^ 4 * (c ^ 2 + 1 / 2) ^ 2 * hcs

/-- Frenet curvature of `vivianiCurve ρ` at parameter $t$. -/
theorem frenetCurvature_vivianiCurve {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) :
    frenetCurvature (vivianiCurve ρ) t = vivianiKappa ρ t := by
  rw [frenetCurvature_eq_norm_crossProduct_div, ← cross3_def, norm_cross3_deriv_vivianiCurve hρ,
    norm_deriv_vivianiCurve hρ, vivianiSpeed_def, vivianiKappa_def]
  have h3 := three_add_cos_pos t
  have hsqrt2 : (√2 : ℝ) ≠ 0 := by positivity
  have hsqrt3 : √(3 + Real.cos t) ≠ 0 := (Real.sqrt_pos.mpr h3).ne'
  rw [Real.sqrt_div h3.le, mul_pow, div_pow, show (√2 : ℝ) ^ 3 = 2 * √2 by
    rw [pow_succ, Real.sq_sqrt (by norm_num)]]
  field_simp [hρ.ne', hsqrt2, hsqrt3]

/-- For $\rho > 0$, `vivianiKappa ρ t` is strictly positive everywhere. -/
theorem vivianiKappa_pos {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) : 0 < vivianiKappa ρ t := by
  rw [vivianiKappa_def]
  have h1 : 0 < √(13 + 3 * Real.cos t) := Real.sqrt_pos.mpr (thirteen_add_three_cos_pos t)
  have h2 : 0 < √(3 + Real.cos t) := Real.sqrt_pos.mpr (three_add_cos_pos t)
  positivity

/-- Frenet torsion of `vivianiCurve ρ` at parameter $t$. -/
theorem frenetTorsion_vivianiCurve {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) :
    frenetTorsion (vivianiCurve ρ) t = vivianiTau ρ t := by
  have hκ : 0 < frenetCurvature (vivianiCurve ρ) t := by
    rw [frenetCurvature_vivianiCurve hρ]; exact vivianiKappa_pos hρ t
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  rw [frenetTorsion_eq_inner_crossProduct_div (contDiff_vivianiCurve ρ).contDiffAt hreg hacc,
    ← cross3_def, norm_cross3_deriv_vivianiCurve hρ, cross3_deriv_vivianiCurve,
    deriv3_vivianiCurve, inner_toLp_vec3, vivianiTau_def]
  have h13 := thirteen_add_three_cos_pos t
  have hch := cos_half_sq_eq t
  have hs2 := sin_eq_two_sin_cos_half t
  have hcos_half : Real.cos t = 2 * Real.cos (t / 2) ^ 2 - 1 := by linarith
  have hnum : ρ ^ 2 * Real.sin (t / 2) * (Real.cos (t / 2) ^ 2 + 1 / 2) * (ρ * Real.sin t) +
      -(ρ ^ 2 * Real.cos (t / 2) ^ 3) * (-ρ * Real.cos t) +
      ρ ^ 2 * (-(ρ / 4) * Real.cos (t / 2)) = (3 / 4 : ℝ) * ρ ^ 3 * Real.cos (t / 2) := by
    rw [hs2, hcos_half]
    linear_combination ρ ^ 3 * Real.cos (t / 2) * (1 + 2 * Real.cos (t / 2) ^ 2) *
      Real.sin_sq_add_cos_sq (t / 2)
  rw [hnum]
  simp only [div_pow, mul_pow, Real.sq_sqrt h13.le, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  field_simp [hρ.ne', h13.ne']
  ring

/-- Arc-length differentiation of `vivianiKappa ρ`: $\frac{d}{dt}\kappa(t) = v(t)\kappa'(s)$. -/
theorem hasDerivAt_vivianiKappa_div_speed {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) :
    HasDerivAt (vivianiKappa ρ) (vivianiSpeed ρ t * vivianiKappaArcDeriv ρ t) t := by
  have h3 := three_add_cos_pos t
  have h13 := thirteen_add_three_cos_pos t
  have hf_has : HasDerivAt (fun u ↦ 13 + 3 * Real.cos u) (-3 * Real.sin t) t := by
    simpa [mul_comm] using
      (((Real.hasDerivAt_cos t).const_mul 3).const_add 13).congr_deriv (by ring)
  have hg_has : HasDerivAt (fun u ↦ 3 + Real.cos u) (-Real.sin t) t :=
    ((Real.hasDerivAt_cos t).const_add 3).congr_deriv (by ring)
  have hnum_has := hf_has.sqrt h13.ne'
  have hden_has := ((hg_has.sqrt h3.ne').pow 3).const_mul ρ
  have hden_ne : ρ * (√(3 + Real.cos t)) ^ 3 ≠ 0 := by
    have hsq : 0 < √(3 + Real.cos t) := Real.sqrt_pos.mpr h3
    positivity
  have hq := (hnum_has.div hden_has hden_ne).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun u ↦ (vivianiKappa_def ρ u).symm)
  refine hq.congr_deriv ?_
  rw [vivianiSpeed_def, vivianiKappaArcDeriv_def, Real.sqrt_div h3.le]
  dsimp only [Pi.pow_apply]
  simp only [Nat.cast_ofNat, Nat.reduceSub]
  set sa := √(3 + Real.cos t)
  set sb := √(13 + 3 * Real.cos t)
  have hsa : sa ≠ 0 := sqrt_three_add_cos_ne t
  have hsb : sb ≠ 0 := sqrt_thirteen_add_three_cos_ne t
  have hsa6 : sa ^ 6 = (3 + Real.cos t) ^ 3 := pow6_sqrt_three_add_cos t
  have h5 : 5 + Real.cos t = (sb ^ 2 - sa ^ 2) / 2 := by
    rw [sq_sqrt_thirteen_add_three_cos t, sq_sqrt_three_add_cos t]; ring
  rw [h5, ← hsa6]
  field_simp [hρ.ne', hsa, hsb, (by positivity : (√2 : ℝ) ≠ 0)]
  ring

/-- Divided form `deriv (vivianiKappa ρ) t / vivianiSpeed ρ t = vivianiKappaArcDeriv ρ t`. -/
theorem deriv_vivianiKappa_div_speed {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) :
    deriv (vivianiKappa ρ) t / vivianiSpeed ρ t = vivianiKappaArcDeriv ρ t := by
  rw [(hasDerivAt_vivianiKappa_div_speed hρ t).deriv,
    mul_div_cancel_left₀ _ (vivianiSpeed_pos hρ t).ne']

/-- Spherical curve invariant for `vivianiCurve ρ`: whenever $\cos(t/2) \neq 0$,
$\kappa^{-2} + (\kappa' / (\kappa^2 \tau))^2 = 4\rho^2$. -/
theorem viviani_sphericalInvariant_eq {ρ : ℝ} (hρ : 0 < ρ) {t : ℝ}
    (hcos : Real.cos (t / 2) ≠ 0) :
    sphericalInvariant (vivianiKappa ρ t) (vivianiKappaArcDeriv ρ t) (vivianiTau ρ t) =
      4 * ρ ^ 2 := by
  rw [sphericalInvariant_def, vivianiKappa_def, vivianiKappaArcDeriv_def, vivianiTau_def]
  have h3 := three_add_cos_pos t
  have h13 := thirteen_add_three_cos_pos t
  have hsa2 : √(3 + Real.cos t) ^ 2 = 3 + Real.cos t := Real.sq_sqrt h3.le
  have hsb2 : √(13 + 3 * Real.cos t) ^ 2 = 13 + 3 * Real.cos t := Real.sq_sqrt h13.le
  have hsb_ne : √(13 + 3 * Real.cos t) ≠ 0 := (Real.sqrt_pos.mpr h13).ne'
  have hpow6 : (√(3 + Real.cos t) ^ 3) ^ 2 = (3 + Real.cos t) ^ 3 := by
    rw [← pow_mul, mul_comm 3 2, pow_mul, hsa2]
  have hterm1 : 1 / (√(13 + 3 * Real.cos t) / (ρ * √(3 + Real.cos t) ^ 3)) ^ 2 =
      ρ ^ 2 * (3 + Real.cos t) ^ 3 / (13 + 3 * Real.cos t) := by
    rw [div_pow, mul_pow, hsb2, hpow6]
    field_simp [hρ.ne', h13.ne']
  have hquot : (3 * √2 * Real.sin t * (5 + Real.cos t) /
        (ρ ^ 2 * (3 + Real.cos t) ^ 3 * √(13 + 3 * Real.cos t))) /
      ((√(13 + 3 * Real.cos t) / (ρ * √(3 + Real.cos t) ^ 3)) ^ 2 *
        (6 * Real.cos (t / 2) / (ρ * (13 + 3 * Real.cos t)))) =
      ρ * √2 * Real.sin t * (5 + Real.cos t) /
        (2 * Real.cos (t / 2) * √(13 + 3 * Real.cos t)) := by
    rw [div_pow, mul_pow, hsb2, hpow6]
    field_simp [hρ.ne', hcos, h3.ne', h13.ne', hsb_ne]
    ring
  have hterm2 : (ρ * √2 * Real.sin t * (5 + Real.cos t) /
        (2 * Real.cos (t / 2) * √(13 + 3 * Real.cos t))) ^ 2 =
      ρ ^ 2 * (1 - Real.cos t) * (5 + Real.cos t) ^ 2 / (13 + 3 * Real.cos t) := by
    simp only [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hsb2]
    have hch := cos_half_sq_eq t
    have h1c : 1 + Real.cos t ≠ 0 := fun h0 ↦ by
      have hcz : Real.cos (t / 2) ^ 2 = 0 := by rw [hch, h0, zero_div]
      exact hcos (sq_eq_zero_iff.mp hcz)
    have hsin_sq : Real.sin t ^ 2 = (1 + Real.cos t) * (1 - Real.cos t) := by
      have := Real.sin_sq_add_cos_sq t; linarith
    rw [hch, hsin_sq]
    field_simp [h1c, h13.ne']
  rw [hterm1, hquot, hterm2, ← add_div]
  have hpoly : ρ ^ 2 * (3 + Real.cos t) ^ 3 +
      ρ ^ 2 * (1 - Real.cos t) * (5 + Real.cos t) ^ 2 = 4 * ρ ^ 2 * (13 + 3 * Real.cos t) := by
    ring
  rw [hpoly, mul_div_cancel_right₀ _ h13.ne']

/-- Direct axis projection: $1 - \langle \mathbf{t}(t), (0, 0, 1) \rangle^2 = \psi(t)$ for
`vivianiCurve ρ`. -/
theorem viviani_one_sub_cosAlpha_sq_eq {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) :
    1 - ⟪curveTangent (vivianiCurve ρ) t, toLp 2 ![0, 0, 1]⟫ ^ 2 = vivianiPsi t := by
  rw [curveTangent_def, real_inner_smul_left, norm_deriv_vivianiCurve hρ, deriv_vivianiCurve,
    vivianiSpeed_def, inner_toLp_vec3, vivianiPsi_def]
  have h3 := three_add_cos_pos t
  have hch := cos_half_sq_eq t
  rw [show -ρ * Real.sin t * 0 + ρ * Real.cos t * 0 + ρ * Real.cos (t / 2) * 1 =
      ρ * Real.cos (t / 2) by ring, mul_pow, inv_pow,
    show (ρ * √((3 + Real.cos t) / 2)) ^ 2 = ρ ^ 2 * ((3 + Real.cos t) / 2) by
      rw [mul_pow, Real.sq_sqrt (div_pos h3 zero_lt_two).le],
    show (ρ * Real.cos (t / 2)) ^ 2 = ρ ^ 2 * ((1 + Real.cos t) / 2) by rw [mul_pow, hch]]
  field_simp [hρ.ne', h3.ne']
  ring

/-- `fundamentalPsi` evaluated on `vivianiCurve ρ` along $(0, 0, 1)$ equals `vivianiPsi`. -/
theorem fundamentalPsi_vivianiCurve_eq {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) :
    fundamentalPsi (vivianiCurve ρ) (toLp 2 ![0, 0, 1]) t = vivianiPsi t := by
  rw [fundamentalPsi_eq, viviani_one_sub_cosAlpha_sq_eq hρ t]

private lemma hasDerivAt_vivianiPsi (t : ℝ) :
    HasDerivAt vivianiPsi (2 * Real.sin t / (3 + Real.cos t) ^ 2) t := by
  have hden : HasDerivAt (fun u ↦ 3 + Real.cos u) (-Real.sin t) t :=
    ((Real.hasDerivAt_cos t).const_add 3).congr_deriv (by ring)
  have hq := ((hasDerivAt_const t (2 : ℝ)).div hden (three_add_cos_pos t).ne')
    |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ (vivianiPsi_def u).symm)
  refine hq.congr_deriv ?_
  ring

private lemma sq_vivianiKappa_mul_sq {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) :
    ρ ^ 2 * vivianiKappa ρ t ^ 2 = (13 + 3 * Real.cos t) / (3 + Real.cos t) ^ 3 := by
  rw [vivianiKappa_def, div_pow, mul_pow, Real.sq_sqrt (thirteen_add_three_cos_pos t).le,
    show (√(3 + Real.cos t) ^ 3) ^ 2 = (3 + Real.cos t) ^ 3 by
      rw [← pow_mul, mul_comm 3 2, pow_mul, Real.sq_sqrt (three_add_cos_pos t).le]]
  field_simp [hρ.ne']

/-- Reduction of the cylindrical signed first-order ODE to the explicit Viviani ODE matching
the sign of $\cos(t/2)$. -/
theorem viviani_ode_31_of_cylindricalPsiSignODE {ρ ψ ψdot t : ℝ} (hρ : 0 < ρ)
    (hode : cylindricalPsiSignODE ρ (vivianiKappa ρ t) (vivianiKappaArcDeriv ρ t)
      (vivianiTau ρ t) ψ (ψdot / vivianiSpeed ρ t)) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ψdot =
        2 * Real.sin t * (5 + Real.cos t) / ((3 + Real.cos t) * (13 + 3 * Real.cos t)) * ψ +
          σ * (2 * √(1 + Real.cos t) * √(3 + Real.cos t) / (13 + 3 * Real.cos t)) *
            √((13 + 3 * Real.cos t) / (3 + Real.cos t) ^ 3 - ψ ^ 2) := by
  rw [cylindricalPsiSignODE_def] at hode
  rcases hode with ⟨_, σ₀, hσ₀, heq⟩
  let sgn : ℝ := if 0 ≤ Real.cos (t / 2) then 1 else -1
  refine ⟨σ₀ * sgn, by dsimp only [sgn]; rcases hσ₀ with rfl | rfl <;> split_ifs <;> simp, ?_⟩
  have h3 := three_add_cos_pos t
  have h13 := thirteen_add_three_cos_pos t
  have h1c : 0 ≤ 1 + Real.cos t := by linarith [Real.neg_one_le_cos t]
  have hcos_sgn : Real.cos (t / 2) = sgn * √(1 + Real.cos t) / √2 := by
    have hch := cos_half_sq_eq t
    have habs : |Real.cos (t / 2)| = √(1 + Real.cos t) / √2 := by
      rw [← Real.sqrt_sq_eq_abs, hch, Real.sqrt_div h1c]
    dsimp [sgn]
    split_ifs with hge
    · rw [← abs_of_nonneg hge, habs]; ring
    · have hlt : Real.cos (t / 2) < 0 := not_le.mp hge
      rw [show Real.cos (t / 2) = -|Real.cos (t / 2)| by rw [abs_of_neg hlt]; ring, habs]; ring
  have hsp_ne : vivianiSpeed ρ t ≠ 0 := (vivianiSpeed_pos hρ t).ne'
  have h1 := congrArg (· * vivianiSpeed ρ t) heq
  rw [div_mul_cancel₀ _ hsp_ne] at h1
  rw [h1, sq_vivianiKappa_mul_sq hρ t, vivianiSpeed_def, vivianiKappa_def,
    vivianiKappaArcDeriv_def, vivianiTau_def, Real.sqrt_div h3.le, hcos_sgn]
  set sa := √(3 + Real.cos t)
  set sb := √(13 + 3 * Real.cos t)
  have hsa : sa ≠ 0 := sqrt_three_add_cos_ne t
  have hsb : sb ≠ 0 := sqrt_thirteen_add_three_cos_ne t
  have hsb2 : sb ^ 2 = 13 + 3 * Real.cos t := sq_sqrt_thirteen_add_three_cos t
  have hsa4 : sa ^ 4 = (3 + Real.cos t) ^ 2 := pow4_sqrt_three_add_cos t
  field_simp [hρ.ne', hsa, hsb, (by positivity : (√2 : ℝ) ≠ 0), h3.ne', h13.ne']
  ring_nf
  simp only [hsb2, hsa4, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

/-- `vivianiPsi` satisfies the cleared-denominator first-order ODE (`cylindricalPsiSqODE`)
for `vivianiCurve ρ`. -/
theorem viviani_cylindricalPsiSqODE {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) :
    cylindricalPsiSqODE ρ (vivianiKappa ρ t) (vivianiKappaArcDeriv ρ t)
      (vivianiTau ρ t) (vivianiPsi t) (deriv vivianiPsi t / vivianiSpeed ρ t) := by
  rw [cylindricalPsiSqODE_def, (hasDerivAt_vivianiPsi t).deriv, vivianiSpeed_def,
    vivianiKappa_def, vivianiKappaArcDeriv_def, vivianiTau_def, vivianiPsi_def]
  have h3 := three_add_cos_pos t
  have h13 := thirteen_add_three_cos_pos t
  set sa := √(3 + Real.cos t)
  set sb := √(13 + 3 * Real.cos t)
  have hsa : sa ≠ 0 := sqrt_three_add_cos_ne t
  have hsb : sb ≠ 0 := sqrt_thirteen_add_three_cos_ne t
  have hsb2 : sb ^ 2 = 13 + 3 * Real.cos t := sq_sqrt_thirteen_add_three_cos t
  have hsa2 : sa ^ 2 = 3 + Real.cos t := sq_sqrt_three_add_cos t
  have hψ' : (2 * Real.sin t / (3 + Real.cos t) ^ 2) / (ρ * √((3 + Real.cos t) / 2)) =
      2 * √2 * Real.sin t / (ρ * (3 + Real.cos t) ^ 2 * sa) := by
    rw [Real.sqrt_div h3.le, show √(3 + Real.cos t) = sa from rfl]
    field_simp [hρ.ne', h3.ne', hsa, (by positivity : (√2 : ℝ) ≠ 0)]
  have hdiff : 3 * (sb / (ρ * sa ^ 3)) *
        (2 * √2 * Real.sin t / (ρ * (3 + Real.cos t) ^ 2 * sa)) -
      2 * (2 / (3 + Real.cos t)) *
        (3 * √2 * Real.sin t * (5 + Real.cos t) / (ρ ^ 2 * (3 + Real.cos t) ^ 3 * sb)) =
      6 * √2 * Real.sin t / (ρ ^ 2 * (3 + Real.cos t) ^ 3 * sb) := by
    have h5 : 5 + Real.cos t = (sb ^ 2 - sa ^ 2) / 2 := by rw [hsb2, hsa2]; ring
    rw [h5, ← hsa2]
    field_simp [hρ.ne', hsa, hsb]
    ring
  rw [hψ', hdiff]
  simp only [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hsb2]
  have hsin_sq : Real.sin t ^ 2 = (1 + Real.cos t) * (1 - Real.cos t) := by
    have := Real.sin_sq_add_cos_sq t; linarith
  rw [show (sa ^ 3) ^ 2 = (3 + Real.cos t) ^ 3 from pow3_sq_sqrt_three_add_cos t,
    cos_half_sq_eq t]
  field_simp [hρ.ne', h3.ne', h13.ne']
  rw [hsin_sq]
  ring

/-- `vivianiPsi` satisfies the signed explicit Viviani ODE. -/
theorem viviani_simplified_ode_31 (t : ℝ) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      deriv vivianiPsi t =
        2 * Real.sin t * (5 + Real.cos t) / ((3 + Real.cos t) * (13 + 3 * Real.cos t)) *
            vivianiPsi t +
          σ * (2 * √(1 + Real.cos t) * √(3 + Real.cos t) / (13 + 3 * Real.cos t)) *
            √((13 + 3 * Real.cos t) / (3 + Real.cos t) ^ 3 - vivianiPsi t ^ 2) := by
  have hle : vivianiPsi t ^ 2 ≤ 1 ^ 2 * vivianiKappa 1 t ^ 2 := by
    rw [sq_vivianiKappa_mul_sq one_pos t, vivianiPsi_def]
    have h3 := three_add_cos_pos t
    have hle1 : Real.cos t ≤ 1 := Real.cos_le_one t
    have hdiff : (13 + 3 * Real.cos t) / (3 + Real.cos t) ^ 3 - (2 / (3 + Real.cos t)) ^ 2 =
        (1 - Real.cos t) / (3 + Real.cos t) ^ 3 := by
      field_simp [h3.ne']; ring
    linarith [show 0 ≤ (1 - Real.cos t) / (3 + Real.cos t) ^ 3 from
      div_nonneg (sub_nonneg.mpr hle1) (pow_nonneg h3.le 3)]
  exact viviani_ode_31_of_cylindricalPsiSignODE one_pos
    ((viviani_cylindricalPsiSqODE one_pos t).toSignODE (vivianiKappa_pos one_pos t).ne' hle)

/-- Under the change of variables $u(t) = \psi(t)(3 + \cos t)$, the explicit Viviani ODE
transforms into the simplified ODE
$(13 + 3\cos t)\dot{u} + u\sin t = \pm 2\sqrt{1 + \cos t}\sqrt{13 + 3\cos t - (3 + \cos t)u^2}$.
-/
theorem viviani_simplified_ode_of_ode_31 {ψ : ℝ → ℝ} {ψdot t σ : ℝ}
    (hψ : HasDerivAt ψ ψdot t)
    (hode : ψdot =
      2 * Real.sin t * (5 + Real.cos t) / ((3 + Real.cos t) * (13 + 3 * Real.cos t)) * ψ t +
        σ * (2 * √(1 + Real.cos t) * √(3 + Real.cos t) / (13 + 3 * Real.cos t)) *
          √((13 + 3 * Real.cos t) / (3 + Real.cos t) ^ 3 - ψ t ^ 2)) :
    let u : ℝ → ℝ := fun s ↦ ψ s * (3 + Real.cos s)
    (13 + 3 * Real.cos t) * deriv u t + u t * Real.sin t =
      σ * (2 * √(1 + Real.cos t) * √(13 + 3 * Real.cos t - (3 + Real.cos t) * u t ^ 2)) := by
  intro u
  have h3 := three_add_cos_pos t
  have h13 := thirteen_add_three_cos_pos t
  have hdu : deriv u t = ψdot * (3 + Real.cos t) - ψ t * Real.sin t := by
    have hdcos : HasDerivAt (fun s ↦ 3 + Real.cos s) (-Real.sin t) t :=
      ((Real.hasDerivAt_cos t).const_add 3).congr_deriv (by ring)
    have hmul := (hψ.mul hdcos).deriv
    change deriv u t = _ at hmul
    rw [hmul]; ring
  have hrad : √(3 + Real.cos t) * √((13 + 3 * Real.cos t) / (3 + Real.cos t) ^ 3 - ψ t ^ 2) *
      (3 + Real.cos t) = √(13 + 3 * Real.cos t - (3 + Real.cos t) * u t ^ 2) := by
    have hpow : √(3 + Real.cos t) * (3 + Real.cos t) = √((3 + Real.cos t) ^ 3) := by
      rw [show (3 + Real.cos t) ^ 3 = (3 + Real.cos t) * (3 + Real.cos t) ^ 2 by ring,
        Real.sqrt_mul h3.le, Real.sqrt_sq h3.le]
    rw [mul_right_comm, hpow, ← Real.sqrt_mul (pow_nonneg h3.le 3)]
    congr 1
    dsimp [u]
    field_simp [h3.ne']
  rw [hdu, hode]
  dsimp [u]
  have hsplit : (13 + 3 * Real.cos t) *
        ((2 * Real.sin t * (5 + Real.cos t) /
            ((3 + Real.cos t) * (13 + 3 * Real.cos t)) * ψ t +
          σ * (2 * √(1 + Real.cos t) * √(3 + Real.cos t) / (13 + 3 * Real.cos t)) *
            √((13 + 3 * Real.cos t) / (3 + Real.cos t) ^ 3 - ψ t ^ 2)) *
          (3 + Real.cos t) - ψ t * Real.sin t) +
        ψ t * (3 + Real.cos t) * Real.sin t =
      σ * (2 * √(1 + Real.cos t) *
        (√(3 + Real.cos t) * √((13 + 3 * Real.cos t) / (3 + Real.cos t) ^ 3 - ψ t ^ 2) *
          (3 + Real.cos t))) := by
    field_simp [h3.ne', h13.ne']
    ring
  rw [hsplit, hrad]

/-- The change of variables $u(t) = \psi(t)(3 + \cos t)$ reduces to the constant ansatz
$u(t) = 2$, which directly satisfies the simplified Viviani ODE. -/
theorem viviani_simplified_ode_ansatz :
    let u : ℝ → ℝ := fun t ↦ vivianiPsi t * (3 + Real.cos t)
    (∀ t : ℝ, u t = 2) ∧
      ∀ t : ℝ, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
        (13 + 3 * Real.cos t) * deriv u t + u t * Real.sin t =
          σ * (2 * √(1 + Real.cos t) *
            √(13 + 3 * Real.cos t - (3 + Real.cos t) * u t ^ 2)) := by
  intro u
  have hu : ∀ t : ℝ, u t = 2 := fun t ↦ by
    dsimp [u]; rw [vivianiPsi_def]; exact div_mul_cancel₀ 2 (three_add_cos_pos t).ne'
  refine ⟨hu, fun t ↦ ?_⟩
  have hdu : deriv u t = 0 := by rw [funext hu]; exact deriv_const t (2 : ℝ)
  rw [hdu, hu t, mul_zero, zero_add]
  have h1c : 0 ≤ 1 + Real.cos t := by linarith [Real.neg_one_le_cos t]
  have hrad : √(1 + Real.cos t) * √(13 + 3 * Real.cos t - (3 + Real.cos t) * 2 ^ 2) =
      |Real.sin t| := by
    rw [show 13 + 3 * Real.cos t - (3 + Real.cos t) * 2 ^ 2 = 1 - Real.cos t by ring,
      ← Real.sqrt_mul h1c, show (1 + Real.cos t) * (1 - Real.cos t) = Real.sin t ^ 2 by
        have := Real.sin_sq_add_cos_sq t; linarith,
      Real.sqrt_sq_eq_abs]
  by_cases hsin : 0 ≤ Real.sin t
  · refine ⟨1, Or.inl rfl, ?_⟩
    rw [one_mul, mul_assoc 2, hrad, abs_of_nonneg hsin, mul_comm]
  · refine ⟨-1, Or.inr rfl, ?_⟩
    rw [mul_assoc 2, hrad, abs_of_neg (not_le.mp hsin)]; ring

/-- `vivianiPsi` is a root of the degree-$8$ compatibility polynomial for `vivianiCurve ρ`. -/
theorem viviani_eval_cylindricalPoly_eq_zero {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) :
    (cylindricalPoly ρ (vivianiKappa ρ t) (vivianiKappaArcDeriv ρ t)
      (vivianiTau ρ t)).eval (vivianiPsi t) = 0 := by
  refine eval_cylindricalPoly_eq_zero_of_sq_identities ?_ (viviani_cylindricalPsiSqODE hρ t)
  rw [(hasDerivAt_vivianiPsi t).deriv, vivianiSpeed_def, vivianiPsi_def,
    sq_vivianiKappa_mul_sq hρ t]
  have h3 := three_add_cos_pos t
  have hsin_sq : Real.sin t ^ 2 = (1 + Real.cos t) * (1 - Real.cos t) := by
    have := Real.sin_sq_add_cos_sq t; linarith
  rw [div_pow, mul_pow, Real.sq_sqrt (div_pos h3 zero_lt_two).le, div_pow, div_pow, mul_pow,
    hsin_sq]
  field_simp [hρ.ne', h3.ne']
  ring

private lemma hasDerivAt_eval_cylindricalPoly_scaled {ρ v : ℝ} {κ κ₁ τ ψ : ℝ → ℝ}
    {κ'' τ' ψ' s : ℝ}
    (hκ : HasDerivAt κ (v * κ₁ s) s) (hκ₁ : HasDerivAt κ₁ (v * κ'') s)
    (hτ : HasDerivAt τ (v * τ') s) (hψ : HasDerivAt ψ (v * ψ') s) :
    HasDerivAt (fun t ↦ (cylindricalPoly ρ (κ t) (κ₁ t) (τ t)).eval (ψ t))
      (v * ((cylindricalPolyArcDeriv ρ (κ s) (κ₁ s) κ'' (τ s) τ').eval (ψ s) +
        (cylindricalPoly ρ (κ s) (κ₁ s) (τ s)).derivative.eval (ψ s) * ψ')) s := by
  have hd_diff := ((hκ.pow 2).const_mul (ρ ^ 2)).sub (hψ.pow 2)
  have hd_t1 := (((((hκ.pow 2).const_mul (4 * ρ ^ 4)).mul (hτ.pow 2)).mul
    (hψ.pow 2)).mul (hκ₁.pow 2)).mul hd_diff
  have hd_a := ((hψ.pow 2).const_mul (ρ ^ 2)).mul (hκ₁.pow 2)
  have hd_b2 := ((hτ.pow 2).const_mul (ρ ^ 2)).add ((hψ.const_mul 9).mul (hψ.sub_const 1))
  have hd_all : HasDerivAt (fun t ↦ (cylindricalPoly ρ (κ t) (κ₁ t) (τ t)).eval (ψ t)) _ s :=
    (hd_t1.sub ((hd_a.add ((hκ.pow 2).mul hd_diff |>.mul hd_b2)).pow 2)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ by
        dsimp only [Pi.sub_apply, Pi.mul_apply, Pi.add_apply, Pi.pow_apply]
        rw [eval_cylindricalPoly])
  refine hd_all.congr_deriv ?_
  rw [eval_cylindricalPolyArcDeriv, eval_derivative_cylindricalPoly_eq_sum]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    cylindricalPolyDerivCoeff_zero, cylindricalPolyDerivCoeff_one, cylindricalPolyDerivCoeff_two,
    cylindricalPolyDerivCoeff_three, cylindricalPolyDerivCoeff_four,
    cylindricalPolyDerivCoeff_five, cylindricalPolyDerivCoeff_six,
    cylindricalPolyDerivCoeff_seven, cylindricalPolyDerivCoeff_eight, cylindricalPolyCoeff_zero,
    cylindricalPolyCoeff_one, cylindricalPolyCoeff_two, cylindricalPolyCoeff_three,
    cylindricalPolyCoeff_four, cylindricalPolyCoeff_five, cylindricalPolyCoeff_six,
    cylindricalPolyCoeff_seven, cylindricalPolyCoeff_eight]
  norm_num; ring

/-- Direct verification of the eliminated resultant ODE on `vivianiCurve ρ`. -/
theorem viviani_cylindricalElimODE_eq_zero {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) :
    cylindricalElimODE ρ (vivianiKappa ρ t) (vivianiKappaArcDeriv ρ t)
      (deriv (vivianiKappaArcDeriv ρ) t / vivianiSpeed ρ t) (vivianiTau ρ t)
      (deriv (vivianiTau ρ) t / vivianiSpeed ρ t) = 0 := by
  let v := vivianiSpeed ρ t
  have hv : v ≠ 0 := (vivianiSpeed_pos hρ t).ne'
  have hdiff_κ₁ : DifferentiableAt ℝ (vivianiKappaArcDeriv ρ) t := by
    have hnum : DifferentiableAt ℝ (fun u ↦ 3 * √2 * Real.sin u * (5 + Real.cos u)) t := by
      fun_prop
    have hden_s : DifferentiableAt ℝ (fun u ↦ √(13 + 3 * Real.cos u)) t :=
      (by fun_prop : DifferentiableAt ℝ (fun u ↦ 13 + 3 * Real.cos u) t).sqrt
        (thirteen_add_three_cos_pos t).ne'
    have hden : DifferentiableAt ℝ
        (fun u ↦ ρ ^ 2 * (3 + Real.cos u) ^ 3 * √(13 + 3 * Real.cos u)) t :=
      (by fun_prop : DifferentiableAt ℝ (fun u ↦ ρ ^ 2 * (3 + Real.cos u) ^ 3) t).mul hden_s
    have hden_ne : ρ ^ 2 * (3 + Real.cos t) ^ 3 * √(13 + 3 * Real.cos t) ≠ 0 := by
      have h1 := three_add_cos_pos t
      have h2 : 0 < √(13 + 3 * Real.cos t) := Real.sqrt_pos.mpr (thirteen_add_three_cos_pos t)
      positivity
    exact (hnum.div hden hden_ne).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun u ↦ (vivianiKappaArcDeriv_def ρ u).symm)
  have hdiff_τ : DifferentiableAt ℝ (vivianiTau ρ) t := by
    have hnum : DifferentiableAt ℝ (fun u ↦ 6 * Real.cos (u / 2)) t := by fun_prop
    have hden : DifferentiableAt ℝ (fun u ↦ ρ * (13 + 3 * Real.cos u)) t := by fun_prop
    have hden_ne : ρ * (13 + 3 * Real.cos t) ≠ 0 :=
      mul_ne_zero hρ.ne' (thirteen_add_three_cos_pos t).ne'
    exact (hnum.div hden hden_ne).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun u ↦ (vivianiTau_def ρ u).symm)
  have hκ₁_has : HasDerivAt (vivianiKappaArcDeriv ρ)
      (v * (deriv (vivianiKappaArcDeriv ρ) t / v)) t := by
    rw [mul_div_cancel₀ _ hv]; exact hdiff_κ₁.hasDerivAt
  have hτ_has : HasDerivAt (vivianiTau ρ) (v * (deriv (vivianiTau ρ) t / v)) t := by
    rw [mul_div_cancel₀ _ hv]; exact hdiff_τ.hasDerivAt
  have hψ_has : HasDerivAt vivianiPsi (v * (deriv vivianiPsi t / v)) t := by
    rw [mul_div_cancel₀ _ hv]; exact (hasDerivAt_vivianiPsi t).differentiableAt.hasDerivAt
  have hpoly_d := hasDerivAt_eval_cylindricalPoly_scaled (ρ := ρ)
    (hasDerivAt_vivianiKappa_div_speed hρ t) hκ₁_has hτ_has hψ_has
  have hev0 : (fun u ↦ (cylindricalPoly ρ (vivianiKappa ρ u) (vivianiKappaArcDeriv ρ u)
      (vivianiTau ρ u)).eval (vivianiPsi u)) = fun _ ↦ (0 : ℝ) :=
    funext fun u ↦ viviani_eval_cylindricalPoly_eq_zero hρ u
  have h0 := hpoly_d.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun u ↦ congrFun hev0 u))
  have hlin : (cylindricalPolyArcDeriv ρ (vivianiKappa ρ t) (vivianiKappaArcDeriv ρ t)
        (deriv (vivianiKappaArcDeriv ρ) t / v) (vivianiTau ρ t)
        (deriv (vivianiTau ρ) t / v)).eval (vivianiPsi t) +
      (cylindricalPoly ρ (vivianiKappa ρ t) (vivianiKappaArcDeriv ρ t)
        (vivianiTau ρ t)).derivative.eval (vivianiPsi t) *
        (deriv vivianiPsi t / v) = 0 :=
    (mul_eq_zero.mp h0).resolve_left hv
  have hdiffpoly : (cylindricalDiffPoly ρ (vivianiKappa ρ t) (vivianiKappaArcDeriv ρ t)
      (deriv (vivianiKappaArcDeriv ρ) t / v) (vivianiTau ρ t)
      (deriv (vivianiTau ρ) t / v)).eval (vivianiPsi t) = 0 := by
    have hode := viviani_cylindricalPsiSqODE hρ t
    rw [cylindricalPsiSqODE_def] at hode
    rw [eval_cylindricalDiffPoly]
    set Pt := (cylindricalPolyArcDeriv ρ (vivianiKappa ρ t) (vivianiKappaArcDeriv ρ t)
      (deriv (vivianiKappaArcDeriv ρ) t / v) (vivianiTau ρ t)
      (deriv (vivianiTau ρ) t / v)).eval (vivianiPsi t)
    set Pd := (cylindricalPoly ρ (vivianiKappa ρ t) (vivianiKappaArcDeriv ρ t)
      (vivianiTau ρ t)).derivative.eval (vivianiPsi t)
    have hfac : 3 * vivianiKappa ρ t * Pt + 2 * vivianiKappaArcDeriv ρ t * vivianiPsi t * Pd =
        -(Pd * (3 * vivianiKappa ρ t * (deriv vivianiPsi t / v) -
          2 * vivianiPsi t * vivianiKappaArcDeriv ρ t)) := by
      linear_combination 3 * vivianiKappa ρ t * hlin
    rw [hfac, neg_sq, mul_pow, hode]
    ring
  rw [cylindricalElimODE_def]
  have hdeg1 : (cylindricalPoly ρ (vivianiKappa ρ t) (vivianiKappaArcDeriv ρ t)
      (vivianiTau ρ t)).natDegree ≤ 8 := by
    rw [cylindricalPoly_def]; compute_degree!
  have hdeg2 : (cylindricalDiffPoly ρ (vivianiKappa ρ t) (vivianiKappaArcDeriv ρ t)
      (deriv (vivianiKappaArcDeriv ρ) t / v) (vivianiTau ρ t)
      (deriv (vivianiTau ρ) t / v)).natDegree ≤ 16 := by
    set P := cylindricalPoly ρ (vivianiKappa ρ t) (vivianiKappaArcDeriv ρ t) (vivianiTau ρ t)
    set Pt := cylindricalPolyArcDeriv ρ (vivianiKappa ρ t) (vivianiKappaArcDeriv ρ t)
      (deriv (vivianiKappaArcDeriv ρ) t / v) (vivianiTau ρ t) (deriv (vivianiTau ρ) t / v)
    have hPd7 : P.derivative.natDegree ≤ 7 :=
      le_trans (natDegree_derivative_le (p := P)) (by omega)
    have hPt8 : Pt.natDegree ≤ 8 :=
      natDegree_cylindricalPolyArcDeriv_le _ _ _ _ _ _
    have hCX1 : (C (2 * vivianiKappaArcDeriv ρ t) * X : ℝ[X]).natDegree ≤ 1 := by compute_degree!
    have hCXd : (C (2 * vivianiKappaArcDeriv ρ t) * X * P.derivative).natDegree ≤ 8 :=
      le_trans natDegree_mul_le (by omega)
    have hA8 : (C (3 * vivianiKappa ρ t) * Pt +
        C (2 * vivianiKappaArcDeriv ρ t) * X * P.derivative).natDegree ≤ 8 :=
      le_trans (natDegree_add_le _ _) (max_le (le_trans (natDegree_C_mul_le _ _) hPt8) hCXd)
    have hA2 : ((C (3 * vivianiKappa ρ t) * Pt +
        C (2 * vivianiKappaArcDeriv ρ t) * X * P.derivative) ^ 2).natDegree ≤ 16 :=
      le_trans natDegree_pow_le (by omega)
    have hq2 : (C (4 * vivianiKappa ρ t ^ 2 * vivianiTau ρ t ^ 2) *
        (C (ρ ^ 2 * vivianiKappa ρ t ^ 2) - X ^ 2) : ℝ[X]).natDegree ≤ 2 := by
      compute_degree!
    have hPd2 : (P.derivative ^ 2).natDegree ≤ 14 := le_trans natDegree_pow_le (by omega)
    have hB16 : (C (4 * vivianiKappa ρ t ^ 2 * vivianiTau ρ t ^ 2) *
        (C (ρ ^ 2 * vivianiKappa ρ t ^ 2) - X ^ 2) * P.derivative ^ 2).natDegree ≤ 16 :=
      le_trans natDegree_mul_le (add_le_add hq2 hPd2)
    rw [cylindricalDiffPoly_def]
    exact le_trans (natDegree_sub_le _ _) (max_le hA2 hB16)
  exact resultant_eq_zero_of_common_root hdeg1 hdeg2 (Or.inl (by norm_num))
    (viviani_eval_cylindricalPoly_eq_zero hρ t) hdiffpoly

private lemma contDiff_vivianiSpeed (ρ : ℝ) {n : ℕ∞ω} : ContDiff ℝ n (vivianiSpeed ρ) := by
  rw [show vivianiSpeed ρ = fun t ↦ ρ * √((3 + Real.cos t) / 2) from
    funext (vivianiSpeed_def ρ)]
  exact contDiff_const.mul
    (((contDiff_const.add Real.contDiff_cos).div_const 2).sqrt fun t ↦
      (div_pos (three_add_cos_pos t) zero_lt_two).ne')

private lemma hasDerivAt_vivianiArcLen (ρ t : ℝ) :
    HasDerivAt (vivianiArcLen ρ) (vivianiSpeed ρ t) t := by
  have hcont : Continuous (vivianiSpeed ρ) := (contDiff_vivianiSpeed ρ (n := 0)).continuous
  have hi : IntervalIntegrable (vivianiSpeed ρ) MeasureTheory.volume 0 t :=
    hcont.intervalIntegrable 0 t
  have hm : StronglyMeasurableAtFilter (vivianiSpeed ρ) (nhds t) MeasureTheory.volume :=
    hcont.stronglyMeasurableAtFilter _ _
  exact (intervalIntegral.integral_hasDerivAt_right hi hm hcont.continuousAt)
    |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ (vivianiArcLen_def ρ u).symm)

private lemma contDiff_vivianiArcLen (ρ : ℝ) (n : ℕ) :
    ContDiff ℝ n (vivianiArcLen ρ) := by
  induction n with
  | zero =>
      change ContDiff ℝ 0 (vivianiArcLen ρ)
      rw [contDiff_zero]
      exact continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_vivianiArcLen ρ t).continuousAt
  | succ n _ =>
      rw [Nat.cast_succ, contDiff_succ_iff_hasFDerivAt]
      refine ⟨fun x ↦ (1 : ℝ →L[ℝ] ℝ).smulRight (vivianiSpeed ρ x), ?_, fun x ↦ ?_⟩
      · exact contDiff_const.smulRight (contDiff_vivianiSpeed ρ)
      · exact hasFDerivAt_iff_hasDerivAt.mpr (by simpa using hasDerivAt_vivianiArcLen ρ x)

/-- Arc-length reparametrized Viviani curve witness: for every $\rho > 0$, inverting arc length
near $t = 0$ produces a $C^4$ unit-speed curve $\gamma$ on $(-\delta, \delta)$ ($\delta > 0$)
lying on the cylinder of radius $\rho$, with strictly positive non-constant curvature,
nonvanishing torsion, and satisfying the eliminated resultant ODE and witnessed cylindrical
characterization. -/
theorem viviani_theorem1_witness {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (γ : ℝ → ℝ³) (δ : ℝ), 0 < δ ∧
      ContDiffOn ℝ 4 γ (Ioo (-δ) δ) ∧
      (∀ s ∈ Ioo (-δ) δ, ‖deriv γ s‖ = 1) ∧
      (∀ s ∈ Ioo (-δ) δ,
        γ s ∈ circularCylinderAt (toLp 2 ![ρ, 0, 0]) (toLp 2 ![0, 0, 1]) ρ) ∧
      (∀ s ∈ Ioo (-δ) δ, 0 < frenetCurvature γ s ∧ frenetTorsion γ s ≠ 0) ∧
      (∃ s₁ ∈ Ioo (-δ) δ, ∃ s₂ ∈ Ioo (-δ) δ,
        frenetCurvature γ s₁ ≠ frenetCurvature γ s₂) ∧
      (∀ s ∈ Ioo (-δ) δ,
        cylindricalElimODE ρ (frenetCurvature γ s) (deriv (frenetCurvature γ) s)
          (deriv (deriv (frenetCurvature γ)) s) (frenetTorsion γ s)
          (deriv (frenetTorsion γ) s) = 0) ∧
      (∃ ψ : ℝ → ℝ, ∀ s ∈ Ioo (-δ) δ,
        (cylindricalPoly ρ (frenetCurvature γ s) (deriv (frenetCurvature γ) s)
          (frenetTorsion γ s)).eval (ψ s) = 0 ∧
        cylindricalPsiSignODE ρ (frenetCurvature γ s) (deriv (frenetCurvature γ) s)
          (frenetTorsion γ s) (ψ s) (deriv ψ s) ∧
        cylindricalElimODE ρ (frenetCurvature γ s) (deriv (frenetCurvature γ) s)
          (deriv (deriv (frenetCurvature γ)) s) (frenetTorsion γ s)
          (deriv (frenetTorsion γ) s) = 0) := by
  let s : ℝ → ℝ := vivianiArcLen ρ
  have hs0 : s 0 = 0 := by simp [s, vivianiArcLen_def]
  have hs_cd : ContDiffAt ℝ 4 s 0 := (contDiff_vivianiArcLen ρ 4).contDiffAt
  have hs_deriv : HasDerivAt s (vivianiSpeed ρ 0) 0 := hasDerivAt_vivianiArcLen ρ 0
  have hf' := hs_deriv.hasFDerivAt_equiv (vivianiSpeed_pos hρ 0).ne'
  let inv : ℝ → ℝ := hs_cd.localInverse hf' (by norm_num)
  have hinv_cd0 : ContDiffAt ℝ 4 inv 0 := by
    rw [← hs0]; exact hs_cd.to_localInverse hf' (by norm_num)
  have hinv_0 : inv 0 = 0 := by
    simpa [hs0] using hs_cd.localInverse_apply_image hf' (by norm_num)
  have hinv_right : ∀ᶠ σ in nhds 0, s (inv σ) = σ := by
    rw [← hs0]; exact (hs_cd.hasStrictFDerivAt hf' (by norm_num)).eventually_right_inverse
  have hinv_pi : ∀ᶠ σ in nhds 0, |inv σ| < Real.pi := by
    have htend : Filter.Tendsto inv (nhds 0) (nhds 0) := by
      simpa [ContinuousAt, hinv_0] using hinv_cd0.continuousAt
    filter_upwards [htend.eventually (Metric.ball_mem_nhds 0 Real.pi_pos)] with σ hσ
    simpa [Real.dist_eq] using hσ
  have hev_all : ∀ᶠ σ in nhds (0 : ℝ),
      ContDiffAt ℝ 4 inv σ ∧ s (inv σ) = σ ∧ |inv σ| < Real.pi :=
    (hinv_cd0.eventually (by simp)).and (hinv_right.and hinv_pi)
  rcases Metric.mem_nhds_iff.mp hev_all with ⟨δ, hδ, hball⟩
  let γ : ℝ → ℝ³ := fun σ ↦ vivianiCurve ρ (inv σ)
  have hmem_ball : ∀ {σ : ℝ}, σ ∈ Ioo (-δ) δ → σ ∈ Metric.ball 0 δ := fun hσ ↦ by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]; exact hσ
  have hinv_cd : ∀ σ ∈ Ioo (-δ) δ, ContDiffAt ℝ 4 inv σ := fun σ hσ ↦ (hball (hmem_ball hσ)).1
  have hs_inv : ∀ σ ∈ Ioo (-δ) δ, s (inv σ) = σ := fun σ hσ ↦ (hball (hmem_ball hσ)).2.1
  have hinv_lt_pi : ∀ σ ∈ Ioo (-δ) δ, |inv σ| < Real.pi := fun σ hσ ↦ (hball (hmem_ball hσ)).2.2
  have hinv_deriv : ∀ σ ∈ Ioo (-δ) δ, deriv inv σ = (vivianiSpeed ρ (inv σ))⁻¹ := fun σ hσ ↦ by
    have hcomp_ev : s ∘ inv =ᶠ[nhds σ] id := by
      filter_upwards [isOpen_Ioo.mem_nhds hσ] with u hu; exact hs_inv u hu
    have hcomp_deriv : HasDerivAt (s ∘ inv) (vivianiSpeed ρ (inv σ) * deriv inv σ) σ :=
      (hasDerivAt_vivianiArcLen ρ (inv σ)).comp σ
        ((hinv_cd σ hσ).differentiableAt (by norm_num)).hasDerivAt
    have h1 := hcomp_deriv.unique ((hasDerivAt_id σ).congr_of_eventuallyEq hcomp_ev)
    exact eq_inv_of_mul_eq_one_right h1
  have hinv_deriv_pos : ∀ σ ∈ Ioo (-δ) δ, 0 < deriv inv σ := fun σ hσ ↦ by
    rw [hinv_deriv σ hσ]; exact inv_pos.mpr (vivianiSpeed_pos hρ (inv σ))
  have hγ_cd : ContDiffOn ℝ 4 γ (Ioo (-δ) δ) := fun σ hσ ↦
    ((contDiff_vivianiCurve ρ).contDiffAt.comp σ (hinv_cd σ hσ)).contDiffWithinAt
  have hγ_unit : ∀ σ ∈ Ioo (-δ) δ, ‖deriv γ σ‖ = 1 := fun σ hσ ↦ by
    have hcomp := ((contDiff_vivianiCurve ρ (n := 1)).differentiable one_ne_zero
      (inv σ)).hasDerivAt.scomp σ ((hinv_cd σ hσ).differentiableAt (by norm_num)).hasDerivAt
    rw [show (vivianiCurve ρ ∘ inv) = γ from rfl] at hcomp
    rw [hcomp.deriv, norm_smul, Real.norm_of_nonneg (hinv_deriv_pos σ hσ).le,
      hinv_deriv σ hσ, norm_deriv_vivianiCurve hρ,
      inv_mul_cancel₀ (vivianiSpeed_pos hρ (inv σ)).ne']
  have hγ_cyl : ∀ σ ∈ Ioo (-δ) δ,
      γ σ ∈ circularCylinderAt (toLp 2 ![ρ, 0, 0]) (toLp 2 ![0, 0, 1]) ρ := fun σ _ ↦
    vivianiCurve_mem_circularCylinderAt ρ (inv σ)
  have hγ_κ : ∀ σ ∈ Ioo (-δ) δ, frenetCurvature γ σ = vivianiKappa ρ (inv σ) := fun σ hσ ↦ by
    rw [← frenetCurvature_vivianiCurve hρ (inv σ)]
    exact frenetCurvature_comp_of_pos ((hinv_cd σ hσ).of_le (by norm_num))
      (hinv_deriv_pos σ hσ) (contDiff_vivianiCurve ρ).contDiffAt
  have hγ_κ_pos : ∀ σ ∈ Ioo (-δ) δ, 0 < frenetCurvature γ σ := fun σ hσ ↦ by
    rw [hγ_κ σ hσ]; exact vivianiKappa_pos hρ (inv σ)
  have hγ_τ_ne : ∀ σ ∈ Ioo (-δ) δ, frenetTorsion γ σ ≠ 0 := fun σ hσ ↦ by
    have hκv := frenetCurvature_vivianiCurve hρ (inv σ)
    have hκv_pos : 0 < frenetCurvature (vivianiCurve ρ) (inv σ) := by
      rw [hκv]; exact vivianiKappa_pos hρ (inv σ)
    obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκv_pos
    have hτ_eq : frenetTorsion γ σ = vivianiTau ρ (inv σ) := by
      rw [← frenetTorsion_vivianiCurve hρ (inv σ)]
      exact frenetTorsion_comp_of_pos ((hinv_cd σ hσ).of_le (by norm_num))
        (hinv_deriv_pos σ hσ) (contDiff_vivianiCurve ρ).contDiffAt hreg hacc
    rw [hτ_eq, vivianiTau_def]
    have hhalf : inv σ / 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
      have hlt := abs_lt.mp (hinv_lt_pi σ hσ)
      exact ⟨by linarith, by linarith⟩
    have hcos_pos : 0 < Real.cos (inv σ / 2) := Real.cos_pos_of_mem_Ioo hhalf
    have h13 := thirteen_add_three_cos_pos (inv σ)
    positivity
  have h0_mem : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ, hδ⟩
  have hs2_mem : δ / 2 ∈ Ioo (-δ) δ := ⟨by linarith, by linarith⟩
  have hnonconst : ∃ s₁ ∈ Ioo (-δ) δ, ∃ s₂ ∈ Ioo (-δ) δ,
      frenetCurvature γ s₁ ≠ frenetCurvature γ s₂ := by
    refine ⟨0, h0_mem, δ / 2, hs2_mem, ?_⟩
    rw [hγ_κ 0 h0_mem, hγ_κ (δ / 2) hs2_mem, hinv_0]
    let t₂ := inv (δ / 2)
    have ht2_ne : t₂ ≠ 0 := fun h0 ↦ by
      have h1 := hs_inv (δ / 2) hs2_mem
      change s t₂ = δ / 2 at h1
      rw [h0, hs0] at h1
      linarith
    have ht2_lt : |t₂| < Real.pi := hinv_lt_pi (δ / 2) hs2_mem
    have hcos_lt : Real.cos t₂ < 1 := by
      refine lt_of_le_of_ne (Real.cos_le_one t₂) fun hcos1 ↦ ?_
      rcases (Real.cos_eq_one_iff t₂).mp hcos1 with ⟨n, hn⟩
      rcases eq_or_ne n 0 with rfl | hn0
      · simp at hn; exact ht2_ne hn.symm
      · have habs1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
        have hpi : 2 * Real.pi ≤ |t₂| := by
          rw [← hn, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
          nlinarith [Real.pi_pos]
        linarith [Real.pi_pos]
    have hk0 : vivianiKappa ρ 0 ^ 2 = 1 / (4 * ρ ^ 2) := by
      rw [vivianiKappa_def, Real.cos_zero, mul_one,
        show (3 + 1 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
        show (13 + 3 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      field_simp [hρ.ne']; ring
    have hkt2 : 1 / (4 * ρ ^ 2) < vivianiKappa ρ t₂ ^ 2 := by
      rw [vivianiKappa_def, div_pow, mul_pow, Real.sq_sqrt (thirteen_add_three_cos_pos t₂).le,
        show (√(3 + Real.cos t₂) ^ 3) ^ 2 = (3 + Real.cos t₂) ^ 3 by
          rw [← pow_mul, mul_comm 3 2, pow_mul, Real.sq_sqrt (three_add_cos_pos t₂).le]]
      have h3 := three_add_cos_pos t₂
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have hfac : 4 * ρ ^ 2 * (13 + 3 * Real.cos t₂) -
          1 * (ρ ^ 2 * (3 + Real.cos t₂) ^ 3) =
          ρ ^ 2 * ((1 - Real.cos t₂) * (Real.cos t₂ + 5) ^ 2) := by ring
      have h5 : 0 < Real.cos t₂ + 5 := by linarith [Real.neg_one_le_cos t₂]
      have hpos : 0 < ρ ^ 2 * ((1 - Real.cos t₂) * (Real.cos t₂ + 5) ^ 2) :=
        mul_pos (pow_pos hρ 2) (mul_pos (sub_pos.mpr hcos_lt) (pow_pos h5 2))
      linarith
    intro heq
    have hsq := congrArg (· ^ 2) heq
    rw [hk0] at hsq
    exact hkt2.ne hsq
  exact ⟨γ, δ, hδ, hγ_cd, hγ_unit, hγ_cyl, fun σ hσ ↦ ⟨hγ_κ_pos σ hσ, hγ_τ_ne σ hσ⟩,
    hnonconst, theorem1_cylindricalCurve_ode norm_unitVec_e3 hγ_cyl hγ_cd hγ_unit hγ_κ_pos,
    theorem1_cylindricalCurve_exists_psi norm_unitVec_e3 hγ_cyl hγ_cd hγ_unit hγ_κ_pos⟩

end Papers.arxiv_2605_13022
