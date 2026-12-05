module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Man Jia, Xia-Zhi Hao, Ruo-Xia Yao, Fa-Ren
   Wang, S. Y. Lou, "Painleve solitons of AKNS system and irrational algebraic solitons of NLS
   equations", arXiv:2602.04498 (v3), https://arxiv.org/abs/2602.04498. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_04498.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric

/-!
# Special Painlevé IV, `F`-Equation, and Parabolic Cylinder Solutions

This module formalizes Section 3.2 of Man Jia, Xia-Zhi Hao, Ruo-Xia Yao, Fa-Ren Wang, and
S. Y. Lou, *Painlevé solitons of AKNS system and irrational algebraic solitons of NLS equations*
(`arXiv:2602.04498v3`), under standard Lean axioms.

## Main declarations
- `Papers.«arxiv-2602.04498».isFEqnAt_iff_isPainleveIVAt`: equivalence between the Case 2
  `F₂`-equation (`eq:F`) and Painlevé IV (`eq:piv`) under the transformation (`Fw`).
- `Papers.«arxiv-2602.04498».painleveIV_linear_sol`,
  `Papers.«arxiv-2602.04498».painleveIV_inv_sol`,
  `Papers.«arxiv-2602.04498».piv_w_inv_counterexample`: rational solutions of Painlevé IV and the
  counterexample to the literal `w = z⁻¹` claim in Section 3.2.
- `Papers.«arxiv-2602.04498».fEqn_linear_sol`, `Papers.«arxiv-2602.04498».fEqn_p1PIV_sol`,
  `Papers.«arxiv-2602.04498».fEqn_p2PIV_sol`, `Papers.«arxiv-2602.04498».fEqn_ratF_sol`,
  `Papers.«arxiv-2602.04498».hasDerivAt_ratF`: rational solutions of the `F`-equation seeding
  the irrational algebraic and rational solitons.
- `Papers.«arxiv-2602.04498».parabolicCylinderD`,
  `Papers.«arxiv-2602.04498».parabolicCylinderD_def`,
  `Papers.«arxiv-2602.04498».hasDerivAt_parabolicCylinderD`,
  `Papers.«arxiv-2602.04498».hasDerivAt_parabolicCylinderD_succ`,
  `Papers.«arxiv-2602.04498».parabolicCylinderD_rec`,
  `Papers.«arxiv-2602.04498».parabolicCylinderD_zero_order`,
  `Papers.«arxiv-2602.04498».parabolicCylinderD_one_order`,
  `Papers.«arxiv-2602.04498».parabolicCylinderD_two_eq`,
  `Papers.«arxiv-2602.04498».parabolicCylinderD_three_eq`,
  `Papers.«arxiv-2602.04498».parabolicCylinderD_isParabolicCylinderAt`: complex-order Weber
  parabolic cylinder function via `Complex.regularizedHGFun` and its ODE/recurrence identities.
- `Papers.«arxiv-2602.04498».riccati_isPainleveIVAt`,
  `Papers.«arxiv-2602.04498».parabolicCylinder_riccati_neg`,
  `Papers.«arxiv-2602.04498».parabolicCylinder_riccati_pos`,
  `Papers.«arxiv-2602.04498».parabolicCylinder_isFEqnAt`,
  `Papers.«arxiv-2602.04498».parabolicCylinder_pos_isFEqnAt`,
  `Papers.«arxiv-2602.04498».parabolicCylinderD_ratio_isPainleveIVAt`,
  `Papers.«arxiv-2602.04498».parabolicCylinderD_ratio_plus_isPainleveIVAt`,
  `Papers.«arxiv-2602.04498».parabolicCylinderD_isFEqnAt`,
  `Papers.«arxiv-2602.04498».parabolicCylinderD_fEqn_eq_logDeriv`: Riccati reduction of Painlevé IV
  to Weber's parabolic cylinder ODE and repaired parabolic cylinder solutions of (`eq:piv`) and
  (`eq:F`) for general complex order `ν : ℂ`.
- `Papers.«arxiv-2602.04498».eq_Dnu_literal_counterexample`,
  `Papers.«arxiv-2602.04498».eq_DF_literal_counterexample`: counterexamples refuting the literal
  printed formulas (`Dnu`) and (`DF`).

## Source correspondence
- `Fw` (`NLSE.tex:226-230`): `isFEqnAt_iff_isPainleveIVAt`.
- `cylinder` (`NLSE.tex:231-234`): `parabolicCylinderD`, `parabolicCylinderD_isParabolicCylinderAt`.
- Rational seeds (`NLSE.tex:235, 250-275`): `painleveIV_linear_sol`, `painleveIV_inv_sol`,
  `piv_w_inv_counterexample`, `fEqn_linear_sol`, `fEqn_p1PIV_sol`, `fEqn_p2PIV_sol`,
  `fEqn_ratF_sol`.
- Parabolic cylinder solutions (`NLSE.tex:279-294`): `riccati_isPainleveIVAt`,
  `parabolicCylinder_riccati_neg`, `parabolicCylinder_riccati_pos`,
  `parabolicCylinder_isFEqnAt`, `parabolicCylinder_pos_isFEqnAt`,
  `parabolicCylinderD_ratio_isPainleveIVAt`, `parabolicCylinderD_ratio_plus_isPainleveIVAt`,
  `parabolicCylinderD_isFEqnAt`, `parabolicCylinderD_fEqn_eq_logDeriv`,
  `eq_Dnu_literal_counterexample`, `eq_DF_literal_counterexample`.
-/

public section

namespace Papers.arxiv_2602_04498

open Complex Filter

/-! ### Section 1: Equivalence between the `F`-equation and Painlevé IV (`Fw`) -/

private theorem scale_factor_sq {δ₁ δ₂ : ℂ} (hδ₁ : δ₁ ^ 2 = 1) (hδ₂ : δ₂ ^ 2 = 1) :
    ((1 / 2 : ℂ) * (I * δ₂ + δ₁)) ^ 2 = (1 / 2 : ℂ) * I * δ₁ * δ₂ := by
  have hI : I ^ 2 = -1 := Complex.I_sq
  linear_combination (1 / 4 : ℂ) * hδ₁ - (1 / 4 : ℂ) * hδ₂ + (1 / 4 : ℂ) * δ₂ ^ 2 * hI

private theorem scale_factor_pow_four {δ₁ δ₂ : ℂ} (hδ₁ : δ₁ ^ 2 = 1) (hδ₂ : δ₂ ^ 2 = 1) :
    ((1 / 2 : ℂ) * (I * δ₂ + δ₁)) ^ 4 = -(1 / 4 : ℂ) := by
  have hsq := scale_factor_sq hδ₁ hδ₂
  have hI : I ^ 2 = -1 := Complex.I_sq
  calc
    ((1 / 2 : ℂ) * (I * δ₂ + δ₁)) ^ 4 = (((1 / 2 : ℂ) * (I * δ₂ + δ₁)) ^ 2) ^ 2 := by ring
    _ = ((1 / 2 : ℂ) * I * δ₁ * δ₂) ^ 2 := by rw [hsq]
    _ = -(1 / 4 : ℂ) := by
      linear_combination (1 / 4 : ℂ) * δ₁ ^ 2 * δ₂ ^ 2 * hI -
        (1 / 4 : ℂ) * δ₂ ^ 2 * hδ₁ - (1 / 4 : ℂ) * hδ₂

private theorem scale_factor_ne_zero {δ₁ δ₂ : ℂ} (hδ₁ : δ₁ ^ 2 = 1) (hδ₂ : δ₂ ^ 2 = 1) :
    (1 / 2 : ℂ) * (I * δ₂ + δ₁) ≠ 0 := by
  intro h0
  have h4 := scale_factor_pow_four hδ₁ hδ₂
  rw [h0] at h4
  norm_num at h4

private theorem idelta_add_ne_zero {δ₁ δ₂ : ℂ} (hδ₁ : δ₁ ^ 2 = 1) (hδ₂ : δ₂ ^ 2 = 1) :
    I * δ₂ + δ₁ ≠ 0 := by
  intro h0
  apply scale_factor_ne_zero hδ₁ hδ₂
  rw [h0, mul_zero]

private theorem hasDerivAt_const_mul_id (c u : ℂ) : HasDerivAt (fun x ↦ c * x) c u := by
  simpa using (hasDerivAt_id u).const_mul c

private theorem hasDerivAt_fun_sq {f : ℂ → ℂ} {f' u : ℂ} (hf : HasDerivAt f f' u) :
    HasDerivAt (fun x ↦ f x ^ 2) (2 * f u * f') u := by
  have h := hf.pow 2
  have hfun : (f ^ 2 : ℂ → ℂ) = fun x ↦ f x ^ 2 := rfl
  rw [hfun] at h
  simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using h

private theorem hasDerivAt_fun_pow_id (n : ℕ) (u : ℂ) :
    HasDerivAt (fun x : ℂ ↦ x ^ n) ((n : ℂ) * u ^ (n - 1)) u := by
  have h := (hasDerivAt_id u).pow n
  have hfun : ((id : ℂ → ℂ) ^ n) = fun x : ℂ ↦ x ^ n := rfl
  rw [hfun] at h
  simpa only [id_eq, mul_one] using h

private theorem fw_deriv_eventually {δ₁ δ₂ : ℂ} {w : ℂ → ℂ} {η : ℂ}
    (hw_diff : ∀ᶠ y in nhds ((1 / 2 : ℂ) * (I * δ₂ + δ₁) * η), DifferentiableAt ℂ w y)
    (hw_ne : w ((1 / 2 : ℂ) * (I * δ₂ + δ₁) * η) ≠ 0) :
    ∀ᶠ u in nhds η,
      HasDerivAt (fun x ↦ -2 * (I * δ₂ + δ₁) * (w ((1 / 2 : ℂ) * (I * δ₂ + δ₁) * x))⁻¹)
        (4 * ((1 / 2 : ℂ) * (I * δ₂ + δ₁)) ^ 2 *
          deriv w ((1 / 2 : ℂ) * (I * δ₂ + δ₁) * u) /
          w ((1 / 2 : ℂ) * (I * δ₂ + δ₁) * u) ^ 2) u ∧
        w ((1 / 2 : ℂ) * (I * δ₂ + δ₁) * u) ≠ 0 := by
  let c : ℂ := (1 / 2 : ℂ) * (I * δ₂ + δ₁)
  have hcont_c : Continuous (fun u : ℂ ↦ c * u) := continuous_const.mul continuous_id
  have hdiff_u : ∀ᶠ u in nhds η, DifferentiableAt ℂ w (c * u) :=
    hcont_c.continuousAt.eventually hw_diff
  have hw_cont : ContinuousAt w (c * η) := hw_diff.self_of_nhds.continuousAt
  have hne_u : ∀ᶠ u in nhds η, w (c * u) ≠ 0 :=
    hcont_c.continuousAt.eventually (hw_cont.eventually_ne hw_ne)
  filter_upwards [hdiff_u, hne_u] with u hdu hneu
  refine ⟨?_, hneu⟩
  have hcomp : HasDerivAt (fun x ↦ w (c * x)) (deriv w (c * u) * c) u :=
    hdu.hasDerivAt.comp u (hasDerivAt_const_mul_id c u)
  have hinv : HasDerivAt (fun x ↦ (w (c * x))⁻¹)
      (-(deriv w (c * u) * c) / w (c * u) ^ 2) u := hcomp.inv hneu
  have hmul := hinv.const_mul (-2 * (I * δ₂ + δ₁))
  have heq : -2 * (I * δ₂ + δ₁) * (-(deriv w (c * u) * c) / w (c * u) ^ 2) =
      4 * c ^ 2 * deriv w (c * u) / w (c * u) ^ 2 := by
    dsimp only [c]
    ring
  rw [heq] at hmul
  exact hmul

/-- Forward direction of the transformation (`Fw`): a Painlevé IV solution `w` yields a solution
`F₁ η = -2 (i δ₂ + δ₁) (w ((1/2) (i δ₂ + δ₁) η))⁻¹` of the Case 2 `F`-equation (`eq:F`). -/
theorem isFEqnAt_of_isPainleveIVAt {b A phi₀ δ₁ δ₂ : ℂ}
    (hδ₁ : δ₁ ^ 2 = 1) (hδ₂ : δ₂ ^ 2 = 1) {w : ℂ → ℂ} {η : ℂ}
    (hw_diff : ∀ᶠ y in nhds ((1 / 2 : ℂ) * (I * δ₂ + δ₁) * η), DifferentiableAt ℂ w y)
    (hpiv : IsPainleveIVAt (b * (1 + phi₀) * δ₂ * δ₁) (-32 * A ^ 2) w
      ((1 / 2 : ℂ) * (I * δ₂ + δ₁) * η)) :
    IsFEqnAt b A phi₀
      (fun u ↦ -2 * (I * δ₂ + δ₁) * (w ((1 / 2 : ℂ) * (I * δ₂ + δ₁) * u))⁻¹) η := by
  let c : ℂ := (1 / 2 : ℂ) * (I * δ₂ + δ₁)
  let z : ℂ := c * η
  let F₁ : ℂ → ℂ := fun u ↦ -2 * (I * δ₂ + δ₁) * (w (c * u))⁻¹
  rw [isPainleveIVAt_def] at hpiv
  rcases hpiv with ⟨hw_ne, w', w'', hw', hw'', hpiv_eq⟩
  have hw'_eq : deriv w z = w' := hw'.deriv
  have hcsq : c ^ 2 = (1 / 2 : ℂ) * I * δ₁ * δ₂ := scale_factor_sq hδ₁ hδ₂
  have hc4 : c ^ 4 = -(1 / 4 : ℂ) := scale_factor_pow_four hδ₁ hδ₂
  have hF₁_ne : F₁ η ≠ 0 := by
    dsimp only [F₁]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (idelta_add_ne_zero hδ₁ hδ₂)) (inv_ne_zero hw_ne)
  have hev := fw_deriv_eventually hw_diff hw_ne
  have hF₂ : HasDerivAt F₁ (4 * c ^ 2 * w' / w z ^ 2) η := by
    have h0 := hev.self_of_nhds.1
    change HasDerivAt F₁ (4 * c ^ 2 * deriv w z / w z ^ 2) η at h0
    rwa [hw'_eq] at h0
  have hderiv_ev : deriv F₁ =ᶠ[nhds η] fun u ↦ 4 * c ^ 2 * deriv w (c * u) / w (c * u) ^ 2 := by
    filter_upwards [hev] with u hu
    exact hu.1.deriv
  have hnum : HasDerivAt (fun u ↦ 4 * c ^ 2 * deriv w (c * u)) (4 * c ^ 2 * (w'' * c)) η :=
    (hw''.comp η (hasDerivAt_const_mul_id c η)).const_mul (4 * c ^ 2)
  have hden : HasDerivAt (fun u ↦ w (c * u) ^ 2) (2 * w z * (w' * c)) η :=
    hasDerivAt_fun_sq (hw'.comp η (hasDerivAt_const_mul_id c η))
  have hquot : HasDerivAt (fun u ↦ 4 * c ^ 2 * deriv w (c * u) / w (c * u) ^ 2)
      ((4 * c ^ 2 * (w'' * c) * w z ^ 2 - 4 * c ^ 2 * deriv w z * (2 * w z * (w' * c))) /
        (w z ^ 2) ^ 2) η :=
    hnum.div hden (pow_ne_zero 2 hw_ne)
  have hF₃_val : (4 * c ^ 2 * (w'' * c) * w z ^ 2 -
      4 * c ^ 2 * deriv w z * (2 * w z * (w' * c))) / (w z ^ 2) ^ 2 =
      4 * c ^ 3 * (w'' * w z - 2 * w' ^ 2) / w z ^ 3 := by
    rw [hw'_eq]
    field_simp [hw_ne]
  rw [hF₃_val] at hquot
  have hF₃ : HasDerivAt (deriv F₁) (4 * c ^ 3 * (w'' * w z - 2 * w' ^ 2) / w z ^ 3) η :=
    hquot.congr_of_eventuallyEq hderiv_ev
  rw [isFEqnAt_def]
  refine ⟨hF₁_ne, 4 * c ^ 2 * w' / w z ^ 2, 4 * c ^ 3 * (w'' * w z - 2 * w' ^ 2) / w z ^ 3,
    hF₂, hF₃, ?_⟩
  have hF₁_eq : -2 * (I * δ₂ + δ₁) * (w (1 / 2 * (I * δ₂ + δ₁) * η))⁻¹ = -4 * c / w z := by
    dsimp only [c, z]; ring
  rw [hF₁_eq]
  have hwz_ne : w z ≠ 0 := hw_ne
  have hpiv' : w'' = w' ^ 2 / (2 * w z) + (3 / 2 : ℂ) * w z ^ 3 + 4 * (c * η) * w z ^ 2 +
      2 * ((c * η) ^ 2 - b * (1 + phi₀) * δ₂ * δ₁) * w z + -32 * A ^ 2 / w z := hpiv_eq
  have hI : I ^ 2 = -1 := Complex.I_sq
  have hmul_ne : (2 * w z ^ 4 : ℂ) ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 4 hwz_ne)
  apply mul_right_cancel₀ hmul_ne
  have hLHS : -4 * c / w z * (4 * c ^ 3 * (w'' * w z - 2 * w' ^ 2) / w z ^ 3) * (2 * w z ^ 4) =
      -32 * c ^ 4 * (w'' * w z - 2 * w' ^ 2) := by
    field_simp [hwz_ne]; ring
  have hRHS : (2 * A ^ 2 * (-4 * c / w z) ^ 4 -
        (1 / 2 : ℂ) * I * (I * η ^ 2 - 2 * b - 2 * b * phi₀) * (-4 * c / w z) ^ 2 -
        4 * η * (-4 * c / w z) + (3 / 2 : ℂ) * (4 * c ^ 2 * w' / w z ^ 2) ^ 2 + 6) *
      (2 * w z ^ 4) =
      1024 * A ^ 2 * c ^ 4 - 16 * I * (I * η ^ 2 - 2 * b - 2 * b * phi₀) * c ^ 2 * w z ^ 2 +
        32 * η * c * w z ^ 3 + 48 * c ^ 4 * w' ^ 2 + 12 * w z ^ 4 := by
    field_simp [hwz_ne]; ring
  have hpiv_mul : w'' * w z * 2 =
      w' ^ 2 + 3 * w z ^ 4 + 8 * (c * η) * w z ^ 3 +
        4 * ((c * η) ^ 2 - b * (1 + phi₀) * δ₂ * δ₁) * w z ^ 2 - 64 * A ^ 2 := by
    have h := congrArg (· * (2 * w z)) hpiv'
    have hR : (w' ^ 2 / (2 * w z) + (3 / 2 : ℂ) * w z ^ 3 + 4 * (c * η) * w z ^ 2 +
        2 * ((c * η) ^ 2 - b * (1 + phi₀) * δ₂ * δ₁) * w z + -32 * A ^ 2 / w z) * (2 * w z) =
        w' ^ 2 + 3 * w z ^ 4 + 8 * (c * η) * w z ^ 3 +
          4 * ((c * η) ^ 2 - b * (1 + phi₀) * δ₂ * δ₁) * w z ^ 2 - 64 * A ^ 2 := by
      field_simp [hwz_ne]; ring
    rw [show w'' * w z * 2 = w'' * (2 * w z) by ring]
    exact h.trans hR
  rw [hLHS, hRHS, hc4]
  linear_combination
    4 * hpiv_mul +
    16 * η ^ 2 * c ^ 2 * w z ^ 2 * hI -
    32 * I * b * (1 + phi₀) * w z ^ 2 * hcsq -
    16 * b * (1 + phi₀) * δ₁ * δ₂ * w z ^ 2 * hI

/-- Converse direction of the transformation (`Fw`): a solution `F₁` of the Case 2 `F`-equation
(`eq:F`) expressed via `F₁ u = -2 (i δ₂ + δ₁) (w ((1/2) (i δ₂ + δ₁) u))⁻¹` forces `w` to satisfy
Painlevé IV (`eq:piv`). -/
theorem isPainleveIVAt_of_isFEqnAt {b A phi₀ δ₁ δ₂ : ℂ}
    (hδ₁ : δ₁ ^ 2 = 1) (hδ₂ : δ₂ ^ 2 = 1) {w : ℂ → ℂ} {η : ℂ}
    (hw_diff : ∀ᶠ y in nhds ((1 / 2 : ℂ) * (I * δ₂ + δ₁) * η), DifferentiableAt ℂ w y)
    (hF : IsFEqnAt b A phi₀
      (fun u ↦ -2 * (I * δ₂ + δ₁) * (w ((1 / 2 : ℂ) * (I * δ₂ + δ₁) * u))⁻¹) η) :
    IsPainleveIVAt (b * (1 + phi₀) * δ₂ * δ₁) (-32 * A ^ 2) w
      ((1 / 2 : ℂ) * (I * δ₂ + δ₁) * η) := by
  let c : ℂ := (1 / 2 : ℂ) * (I * δ₂ + δ₁)
  let z : ℂ := c * η
  let F₁ : ℂ → ℂ := fun u ↦ -2 * (I * δ₂ + δ₁) * (w (c * u))⁻¹
  rw [isFEqnAt_def] at hF
  rcases hF with ⟨hF₁_ne, F₂, F₃, hF₂, hF₃, hF_eq⟩
  have hc_ne : c ≠ 0 := scale_factor_ne_zero hδ₁ hδ₂
  have hcsq : c ^ 2 = (1 / 2 : ℂ) * I * δ₁ * δ₂ := scale_factor_sq hδ₁ hδ₂
  have hc4 : c ^ 4 = -(1 / 4 : ℂ) := scale_factor_pow_four hδ₁ hδ₂
  have hw_ne : w z ≠ 0 := by
    intro h0
    apply hF₁_ne
    dsimp only [z, c] at h0
    rw [h0, inv_zero, mul_zero]
  have hw' : HasDerivAt w (deriv w z) z := hw_diff.self_of_nhds.hasDerivAt
  have hev := fw_deriv_eventually hw_diff hw_ne
  have hF₂_eq : F₂ = 4 * c ^ 2 * deriv w z / w z ^ 2 :=
    hF₂.unique hev.self_of_nhds.1
  have hcont_inv : Continuous (fun y : ℂ ↦ c⁻¹ * y) := continuous_const.mul continuous_id
  have hinv_z : c⁻¹ * z = η := by
    dsimp only [z]
    rw [← mul_assoc, inv_mul_cancel₀ hc_ne, one_mul]
  have hev_y : ∀ᶠ y in nhds z,
      HasDerivAt F₁ (4 * c ^ 2 * deriv w y / w y ^ 2) (c⁻¹ * y) ∧ w y ≠ 0 := by
    have hev' : ∀ᶠ u in nhds (c⁻¹ * z),
        HasDerivAt F₁ (4 * c ^ 2 * deriv w (c * u) / w (c * u) ^ 2) u ∧ w (c * u) ≠ 0 := by
      rw [hinv_z]
      exact hev
    have h1 := hcont_inv.continuousAt.eventually hev'
    filter_upwards [h1] with y hy
    have hcy : c * (c⁻¹ * y) = y := by rw [← mul_assoc, mul_inv_cancel₀ hc_ne, one_mul]
    simpa only [hcy] using hy
  have hderiv_w_ev : deriv w =ᶠ[nhds z] fun y ↦ (4 * c ^ 2)⁻¹ * (deriv F₁ (c⁻¹ * y) * w y ^ 2) := by
    filter_upwards [hev_y] with y hy
    have hd : deriv F₁ (c⁻¹ * y) = 4 * c ^ 2 * deriv w y / w y ^ 2 := hy.1.deriv
    have h4c2 : (4 * c ^ 2 : ℂ) ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hc_ne)
    rw [hd]
    field_simp [h4c2, hy.2]
  have hcomp_F₃ : HasDerivAt (fun y ↦ deriv F₁ (c⁻¹ * y)) (F₃ * c⁻¹) z := by
    have hF₃' : HasDerivAt (deriv F₁) F₃ (c⁻¹ * z) := by rwa [hinv_z]
    exact hF₃'.comp z (hasDerivAt_const_mul_id c⁻¹ z)
  have hwsq : HasDerivAt (fun y ↦ w y ^ 2) (2 * w z * deriv w z) z :=
    hasDerivAt_fun_sq hw'
  have hprod := (hcomp_F₃.mul hwsq).const_mul (4 * c ^ 2)⁻¹
  have hw''_eq :
      (4 * c ^ 2)⁻¹ * (F₃ * c⁻¹ * w z ^ 2 + deriv F₁ (c⁻¹ * z) * (2 * w z * deriv w z)) =
        (4 * c ^ 3)⁻¹ * F₃ * w z ^ 2 + 2 * deriv w z ^ 2 / w z := by
    rw [hinv_z, hF₂.deriv, hF₂_eq]
    field_simp [hc_ne, hw_ne]
  rw [hw''_eq] at hprod
  have hprod_fun :
      (fun y ↦ (4 * c ^ 2)⁻¹ * ((fun y ↦ deriv F₁ (c⁻¹ * y)) * fun y ↦ w y ^ 2) y) =
        fun y ↦ (4 * c ^ 2)⁻¹ * (deriv F₁ (c⁻¹ * y) * w y ^ 2) := rfl
  rw [hprod_fun] at hprod
  have hw'' : HasDerivAt (deriv w)
      ((4 * c ^ 3)⁻¹ * F₃ * w z ^ 2 + 2 * deriv w z ^ 2 / w z) z :=
    hprod.congr_of_eventuallyEq hderiv_w_ev
  rw [isPainleveIVAt_def]
  refine ⟨hw_ne, deriv w z, (4 * c ^ 3)⁻¹ * F₃ * w z ^ 2 + 2 * deriv w z ^ 2 / w z,
    hw', hw'', ?_⟩
  have hF₁_eq : -2 * (I * δ₂ + δ₁) * (w (1 / 2 * (I * δ₂ + δ₁) * η))⁻¹ = -4 * c / w z := by
    dsimp only [c, z]; ring
  rw [hF₁_eq, hF₂_eq] at hF_eq
  have hI : I ^ 2 = -1 := Complex.I_sq
  have hF_mul : -8 * c * F₃ * w z ^ 3 =
      1024 * A ^ 2 * c ^ 4 - 16 * I * (I * η ^ 2 - 2 * b - 2 * b * phi₀) * c ^ 2 * w z ^ 2 +
        32 * η * c * w z ^ 3 + 48 * c ^ 4 * deriv w z ^ 2 + 12 * w z ^ 4 := by
    have h := congrArg (· * (2 * w z ^ 4)) hF_eq
    have hL : -4 * c / w z * F₃ * (2 * w z ^ 4) = -8 * c * F₃ * w z ^ 3 := by
      field_simp [hw_ne]; ring
    have hR : (2 * A ^ 2 * (-4 * c / w z) ^ 4 -
        (1 / 2 : ℂ) * I * (I * η ^ 2 - 2 * b - 2 * b * phi₀) * (-4 * c / w z) ^ 2 -
        4 * η * (-4 * c / w z) + (3 / 2 : ℂ) * (4 * c ^ 2 * deriv w z / w z ^ 2) ^ 2 + 6) *
        (2 * w z ^ 4) =
        1024 * A ^ 2 * c ^ 4 - 16 * I * (I * η ^ 2 - 2 * b - 2 * b * phi₀) * c ^ 2 * w z ^ 2 +
          32 * η * c * w z ^ 3 + 48 * c ^ 4 * deriv w z ^ 2 + 12 * w z ^ 4 := by
      field_simp [hw_ne]; ring
    linear_combination h - hL + hR
  change (4 * c ^ 3)⁻¹ * F₃ * w z ^ 2 + 2 * deriv w z ^ 2 / w z =
    deriv w z ^ 2 / (2 * w z) + (3 / 2 : ℂ) * w z ^ 3 + 4 * (c * η) * w z ^ 2 +
      2 * ((c * η) ^ 2 - b * (1 + phi₀) * δ₂ * δ₁) * w z + -32 * A ^ 2 / w z
  have hfac_ne : (-32 * c ^ 4 * w z : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 4 hc_ne)) hw_ne
  apply mul_right_cancel₀ hfac_ne
  have hLHS : ((4 * c ^ 3)⁻¹ * F₃ * w z ^ 2 + 2 * deriv w z ^ 2 / w z) * (-32 * c ^ 4 * w z) =
      -8 * c * F₃ * w z ^ 3 - 64 * c ^ 4 * deriv w z ^ 2 := by
    field_simp [hc_ne, hw_ne]; ring
  have hRHS : (deriv w z ^ 2 / (2 * w z) + (3 / 2 : ℂ) * w z ^ 3 + 4 * (c * η) * w z ^ 2 +
      2 * ((c * η) ^ 2 - b * (1 + phi₀) * δ₂ * δ₁) * w z + -32 * A ^ 2 / w z) *
      (-32 * c ^ 4 * w z) =
      -16 * c ^ 4 * (deriv w z ^ 2 + 3 * w z ^ 4 + 8 * (c * η) * w z ^ 3 +
        4 * ((c * η) ^ 2 - b * (1 + phi₀) * δ₂ * δ₁) * w z ^ 2 - 64 * A ^ 2) := by
    field_simp [hw_ne]; ring
  rw [hLHS, hRHS, hF_mul, hc4]
  linear_combination
    -16 * η ^ 2 * c ^ 2 * w z ^ 2 * hI +
    32 * I * b * (1 + phi₀) * w z ^ 2 * hcsq +
    16 * b * (1 + phi₀) * δ₁ * δ₂ * w z ^ 2 * hI

/-- Full equivalence (`Fw`) between the Case 2 `F`-equation (`eq:F`) and Painlevé IV (`eq:piv`)
for any function `w` differentiable on a neighborhood of `z = (1/2) (i δ₂ + δ₁) η`. -/
theorem isFEqnAt_iff_isPainleveIVAt {b A phi₀ δ₁ δ₂ : ℂ}
    (hδ₁ : δ₁ ^ 2 = 1) (hδ₂ : δ₂ ^ 2 = 1) {w : ℂ → ℂ} {η : ℂ}
    (hw_diff : ∀ᶠ y in nhds ((1 / 2 : ℂ) * (I * δ₂ + δ₁) * η), DifferentiableAt ℂ w y) :
    IsFEqnAt b A phi₀
        (fun u ↦ -2 * (I * δ₂ + δ₁) * (w ((1 / 2 : ℂ) * (I * δ₂ + δ₁) * u))⁻¹) η ↔
      IsPainleveIVAt (b * (1 + phi₀) * δ₂ * δ₁) (-32 * A ^ 2) w
        ((1 / 2 : ℂ) * (I * δ₂ + δ₁) * η) :=
  ⟨isPainleveIVAt_of_isFEqnAt hδ₁ hδ₂ hw_diff, isFEqnAt_of_isPainleveIVAt hδ₁ hδ₂ hw_diff⟩

/-! ### Section 2: Rational Solutions of Painlevé IV and the `F`-equation -/

/-- The linear rational solution `w(z) = -(2/3) z` solves Painlevé IV (`eq:piv`) with
`(α, β) = (0, -2/9)` for every `z ≠ 0`. -/
theorem painleveIV_linear_sol {z : ℂ} (hz : z ≠ 0) :
    IsPainleveIVAt 0 (-(2 / 9 : ℂ)) (fun u ↦ -(2 / 3 : ℂ) * u) z := by
  rw [isPainleveIVAt_def]
  have hw_ne : -(2 / 3 : ℂ) * z ≠ 0 := mul_ne_zero (by norm_num) hz
  have hw' : ∀ u : ℂ, HasDerivAt (fun x ↦ -(2 / 3 : ℂ) * x) (-(2 / 3 : ℂ)) u :=
    fun u ↦ hasDerivAt_const_mul_id (-(2 / 3 : ℂ)) u
  have hderiv : deriv (fun x ↦ -(2 / 3 : ℂ) * x) = fun _ ↦ -(2 / 3 : ℂ) := by
    funext u; exact (hw' u).deriv
  have hw'' : HasDerivAt (deriv (fun x ↦ -(2 / 3 : ℂ) * x)) 0 z := by
    rw [hderiv]; exact hasDerivAt_const z (-(2 / 3 : ℂ))
  refine ⟨hw_ne, -(2 / 3 : ℂ), 0, hw' z, hw'', ?_⟩
  field_simp [hz]
  ring

/-- The reciprocal rational solution `w(z) = z⁻¹` solves Painlevé IV (`eq:piv`) with
`(α, β) = (2, -2)` for every `z ≠ 0`. -/
theorem painleveIV_inv_sol {z : ℂ} (hz : z ≠ 0) :
    IsPainleveIVAt 2 (-2) (fun u ↦ u⁻¹) z := by
  rw [isPainleveIVAt_def]
  have hw' : ∀ {u : ℂ}, u ≠ 0 → HasDerivAt (fun x : ℂ ↦ x⁻¹) (-(u ^ 2)⁻¹) u := by
    intro u hu
    have h := (hasDerivAt_id u).inv hu
    have hfun : ((id : ℂ → ℂ)⁻¹) = fun x : ℂ ↦ x⁻¹ := rfl
    rw [hfun] at h
    simpa [neg_div, one_div] using h
  have hderiv_ev : deriv (fun x : ℂ ↦ x⁻¹) =ᶠ[nhds z] fun u ↦ -(u ^ 2)⁻¹ := by
    filter_upwards [eventually_ne_nhds hz] with u hu
    exact (hw' hu).deriv
  have hpow : HasDerivAt (fun x : ℂ ↦ x ^ 2) (2 * z) z := by
    simpa using hasDerivAt_fun_pow_id 2 z
  have hw''_aux : HasDerivAt (fun u : ℂ ↦ -(u ^ 2)⁻¹) (2 * z / (z ^ 2) ^ 2) z := by
    have h := (hpow.inv (pow_ne_zero 2 hz)).neg
    have hfun : (-(fun x : ℂ ↦ x ^ 2)⁻¹) = fun u : ℂ ↦ -(u ^ 2)⁻¹ := rfl
    rw [hfun] at h
    simpa only [neg_div, neg_neg] using h
  have hw'' : HasDerivAt (deriv (fun x : ℂ ↦ x⁻¹)) (2 / z ^ 3) z := by
    have heq : 2 * z / (z ^ 2) ^ 2 = 2 / z ^ 3 := by field_simp [hz]
    rw [heq] at hw''_aux
    exact hw''_aux.congr_of_eventuallyEq hderiv_ev
  refine ⟨inv_ne_zero hz, -(z ^ 2)⁻¹, 2 / z ^ 3, hw' hz, hw'', ?_⟩
  field_simp [hz]
  ring

/-- Under the transformation (`Fw`), the linear Painlevé IV solution `w(z) = -(2/3) z` produces
`F₁(η) = 6 / η` for every `η ≠ 0`. -/
theorem piv_linear_gives_six_div {δ₁ δ₂ η : ℂ} (hδ₁ : δ₁ ^ 2 = 1) (hδ₂ : δ₂ ^ 2 = 1) :
    -2 * (I * δ₂ + δ₁) * (-(2 / 3 : ℂ) * ((1 / 2 : ℂ) * (I * δ₂ + δ₁) * η))⁻¹ = 6 / η := by
  have hne : I * δ₂ + δ₁ ≠ 0 := idelta_add_ne_zero hδ₁ hδ₂
  by_cases hη : η = 0
  · simp [hη]
  · field_simp [hne, hη]
    ring

/-- Source erratum counterexample (`NLSE.tex:235`): the paper asserts that `w(z) = z⁻¹` yields
`F(η) = 6 ln(a η)`, `A = 1/12`, `φ₀ = -1` (corresponding to `(α, β) = (0, -2/9)`). At `z = 1`,
`w(z) = z⁻¹` fails `IsPainleveIVAt 0 (-2/9)`, and substituting `w(z) = z⁻¹` into (`Fw`) with
`δ₁ = δ₂ = 1`, `η = 1` does not equal `6 / 1` (the correct seed is `w(z) = -(2/3) z`). -/
theorem piv_w_inv_counterexample :
    ¬ IsPainleveIVAt 0 (-(2 / 9 : ℂ)) (fun z ↦ z⁻¹) 1 ∧
    -2 * (I + 1) * (((1 / 2 : ℂ) * (I + 1) * (1 : ℂ))⁻¹)⁻¹ ≠ 6 / (1 : ℂ) := by
  constructor
  · intro h
    have hsol := painleveIV_inv_sol (one_ne_zero : (1 : ℂ) ≠ 0)
    rw [isPainleveIVAt_def] at h hsol
    rcases h with ⟨_, w', w'', hw', hw'', heq⟩
    rcases hsol with ⟨_, w'₀, w''₀, hw'₀, hw''₀, heq₀⟩
    have h1 : w' = w'₀ := hw'.unique hw'₀
    have h2 : w'' = w''₀ := hw''.unique hw''₀
    rw [h1, h2] at heq
    have hdiff := heq.symm.trans heq₀
    have hcontra : (52 / 9 : ℂ) = 0 := by linear_combination hdiff
    norm_num at hcontra
  · intro h
    have hI : I ^ 2 = -1 := Complex.I_sq
    have hsim : -2 * (I + 1) * (((1 / 2 : ℂ) * (I + 1) * (1 : ℂ))⁻¹)⁻¹ = -2 * I := by
      rw [inv_inv]
      linear_combination -hI
    rw [hsim] at h
    have hre := congrArg Complex.re h
    norm_num at hre

private theorem isFEqnAt_div_of_derivs {b A phi₀ η : ℂ} {N N' N'' D D' D'' : ℂ → ℂ}
    (hN_ev : ∀ᶠ u in nhds η, HasDerivAt N (N' u) u)
    (hD_ev : ∀ᶠ u in nhds η, HasDerivAt D (D' u) u)
    (hN'' : HasDerivAt N' (N'' η) η)
    (hD'' : HasDerivAt D' (D'' η) η)
    (hN_ne : N η ≠ 0) (hD_ne : D η ≠ 0)
    (hode :
      let F₁ := N η / D η
      let F₂ := (N' η * D η - N η * D' η) / D η ^ 2
      let F₃ := ((N'' η * D η - N η * D'' η) * D η -
        2 * (N' η * D η - N η * D' η) * D' η) / D η ^ 3
      F₁ * F₃ = 2 * A ^ 2 * F₁ ^ 4 -
        (1 / 2 : ℂ) * I * (I * η ^ 2 - 2 * b - 2 * b * phi₀) * F₁ ^ 2 -
        4 * η * F₁ + (3 / 2 : ℂ) * F₂ ^ 2 + 6) :
    IsFEqnAt b A phi₀ (fun u ↦ N u / D u) η := by
  have hD_cont : ContinuousAt D η := hD_ev.self_of_nhds.continuousAt
  have hD_ne_ev : ∀ᶠ u in nhds η, D u ≠ 0 := hD_cont.eventually_ne hD_ne
  have hF_ev : ∀ᶠ u in nhds η,
      HasDerivAt (fun x ↦ N x / D x) ((N' u * D u - N u * D' u) / D u ^ 2) u := by
    filter_upwards [hN_ev, hD_ev, hD_ne_ev] with u hNu hDu hDneu
    exact hNu.div hDu hDneu
  have hderiv_ev : deriv (fun x ↦ N x / D x) =ᶠ[nhds η]
      fun u ↦ (N' u * D u - N u * D' u) / D u ^ 2 := by
    filter_upwards [hF_ev] with u hu
    exact hu.deriv
  have hnum_d : HasDerivAt (fun u ↦ N' u * D u - N u * D' u)
      (N'' η * D η + N' η * D' η - (N' η * D' η + N η * D'' η)) η :=
    (hN''.mul hD_ev.self_of_nhds).sub (hN_ev.self_of_nhds.mul hD'')
  have hden_d : HasDerivAt (fun u ↦ D u ^ 2) (2 * D η * D' η) η :=
    hasDerivAt_fun_sq hD_ev.self_of_nhds
  have hquot := hnum_d.div hden_d (pow_ne_zero 2 hD_ne)
  have hF₃_eq :
      ((N'' η * D η + N' η * D' η - (N' η * D' η + N η * D'' η)) * D η ^ 2 -
        (N' η * D η - N η * D' η) * (2 * D η * D' η)) / (D η ^ 2) ^ 2 =
      ((N'' η * D η - N η * D'' η) * D η -
        2 * (N' η * D η - N η * D' η) * D' η) / D η ^ 3 := by
    field_simp [hD_ne]
    ring
  rw [hF₃_eq] at hquot
  rw [isFEqnAt_def]
  exact ⟨div_ne_zero hN_ne hD_ne, _, _, hF_ev.self_of_nhds,
    hquot.congr_of_eventuallyEq hderiv_ev, hode⟩

private theorem feqn_phi_neg_one_coeff (b η : ℂ) :
    (1 / 2 : ℂ) * I * (I * η ^ 2 - 2 * b - 2 * b * (-1)) = -(1 / 2 : ℂ) * η ^ 2 := by
  have hI : I ^ 2 = -1 := Complex.I_sq
  linear_combination (1 / 2 : ℂ) * η ^ 2 * hI

/-- The simple rational seed `F₁(η) = 6 / η` solves the Case 2 `F`-equation (`eq:F`) with
`A = 1/12` and `φ₀ = -1` for every `η ≠ 0` and any `b : ℂ`. -/
theorem fEqn_linear_sol (b : ℂ) {η : ℂ} (hη : η ≠ 0) :
    IsFEqnAt b (1 / 12) (-1) (fun u ↦ 6 / u) η := by
  refine isFEqnAt_div_of_derivs
    (N := fun _ ↦ (6 : ℂ)) (N' := fun _ ↦ 0) (N'' := fun _ ↦ 0)
    (D := fun u ↦ u) (D' := fun _ ↦ 1) (D'' := fun _ ↦ 0)
    (Eventually.of_forall fun u ↦ hasDerivAt_const u (6 : ℂ))
    (Eventually.of_forall fun u ↦ hasDerivAt_id u)
    (hasDerivAt_const η 0) (hasDerivAt_const η 1)
    (by norm_num) hη ?_
  dsimp only
  rw [feqn_phi_neg_one_coeff]
  field_simp [hη]
  ring

/-- The rational seed `F₁(η) = 6 (η⁴ + 9) / (η (η⁴ + 45))` for the irrational algebraic soliton
(`p1PIV`) solves the Case 2 `F`-equation (`eq:F`) with `A = 5/12` and `φ₀ = -1`. -/
theorem fEqn_p1PIV_sol (b : ℂ) {η : ℂ} (hη : η ≠ 0)
    (hden : η ^ 4 + 45 ≠ 0) (hnum : η ^ 4 + 9 ≠ 0) :
    IsFEqnAt b (5 / 12) (-1) (fun u ↦ 6 * (u ^ 4 + 9) / (u * (u ^ 4 + 45))) η := by
  refine isFEqnAt_div_of_derivs
    (N := fun u ↦ 6 * (u ^ 4 + 9)) (N' := fun u ↦ 24 * u ^ 3) (N'' := fun u ↦ 72 * u ^ 2)
    (D := fun u ↦ u * (u ^ 4 + 45)) (D' := fun u ↦ 5 * u ^ 4 + 45) (D'' := fun u ↦ 20 * u ^ 3)
    (Eventually.of_forall fun u ↦ by
      convert (((hasDerivAt_fun_pow_id 4 u).add_const (9 : ℂ)).const_mul (6 : ℂ)) using 1
      norm_num; ring)
    (Eventually.of_forall fun u ↦ by
      convert (hasDerivAt_id' u).fun_mul ((hasDerivAt_fun_pow_id 4 u).add_const (45 : ℂ)) using 1
      norm_num; ring)
    (by convert (hasDerivAt_fun_pow_id 3 η).const_mul (24 : ℂ) using 1; norm_num; ring)
    (by convert ((hasDerivAt_fun_pow_id 4 η).const_mul (5 : ℂ)).add_const (45 : ℂ) using 1
        norm_num; ring)
    (mul_ne_zero (by norm_num) hnum) (mul_ne_zero hη hden) ?_
  dsimp only; rw [feqn_phi_neg_one_coeff]; field_simp [hη, hden]; ring

/-- The rational seed `F₁(η) = 6 (η⁸ + 54 η⁴ + 81) / (η (η⁸ + 126 η⁴ - 567))` for the irrational
algebraic soliton (`p2PIV`) solves the Case 2 `F`-equation (`eq:F`) with `A = 7/12` and
`φ₀ = -1`. -/
theorem fEqn_p2PIV_sol (b : ℂ) {η : ℂ} (hη : η ≠ 0)
    (hden : η ^ 8 + 126 * η ^ 4 - 567 ≠ 0) (hnum : η ^ 8 + 54 * η ^ 4 + 81 ≠ 0) :
    IsFEqnAt b (7 / 12) (-1)
      (fun u ↦ 6 * (u ^ 8 + 54 * u ^ 4 + 81) / (u * (u ^ 8 + 126 * u ^ 4 - 567))) η := by
  refine isFEqnAt_div_of_derivs
    (N := fun u ↦ 6 * (u ^ 8 + 54 * u ^ 4 + 81))
    (N' := fun u ↦ 48 * u ^ 7 + 1296 * u ^ 3) (N'' := fun u ↦ 336 * u ^ 6 + 3888 * u ^ 2)
    (D := fun u ↦ u * (u ^ 8 + 126 * u ^ 4 - 567))
    (D' := fun u ↦ 9 * u ^ 8 + 630 * u ^ 4 - 567) (D'' := fun u ↦ 72 * u ^ 7 + 2520 * u ^ 3)
    (Eventually.of_forall fun u ↦ by
      convert ((((hasDerivAt_fun_pow_id 8 u).add
        ((hasDerivAt_fun_pow_id 4 u).const_mul (54 : ℂ))).add_const (81 : ℂ)).const_mul
        (6 : ℂ)) using 1; norm_num; ring)
    (Eventually.of_forall fun u ↦ by
      convert (hasDerivAt_id' u).fun_mul (((hasDerivAt_fun_pow_id 8 u).add
        ((hasDerivAt_fun_pow_id 4 u).const_mul (126 : ℂ))).sub_const (567 : ℂ)) using 1
      norm_num; ring)
    (by convert ((hasDerivAt_fun_pow_id 7 η).const_mul (48 : ℂ)).add
          ((hasDerivAt_fun_pow_id 3 η).const_mul (1296 : ℂ)) using 1; norm_num; ring)
    (by convert (((hasDerivAt_fun_pow_id 8 η).const_mul (9 : ℂ)).add
          ((hasDerivAt_fun_pow_id 4 η).const_mul (630 : ℂ))).sub_const (567 : ℂ) using 1
        norm_num; ring)
    (mul_ne_zero (by norm_num) hnum) (mul_ne_zero hη hden) ?_
  dsimp only; rw [feqn_phi_neg_one_coeff]
  set d : ℂ := η * (η ^ 8 + 126 * η ^ 4 - 567)
  have hd : d ≠ 0 := mul_ne_zero hη hden
  field_simp [hd]; dsimp only [d]; ring

/-- The rational seed `F₁(η) = 2 (η⁴ + 1) / (η (η⁴ - 3))` (derivative of
`(2/3) ln(a / η - (a/3) η³)` in (`ratF`)) solves the Case 2 `F`-equation (`eq:F`) with
`A = 3/4` and `φ₀ = -1`. -/
theorem fEqn_ratF_sol (b : ℂ) {η : ℂ} (hη : η ≠ 0)
    (hden : η ^ 4 - 3 ≠ 0) (hnum : η ^ 4 + 1 ≠ 0) :
    IsFEqnAt b (3 / 4) (-1) (fun u ↦ 2 * (u ^ 4 + 1) / (u * (u ^ 4 - 3))) η := by
  refine isFEqnAt_div_of_derivs
    (N := fun u ↦ 2 * (u ^ 4 + 1)) (N' := fun u ↦ 8 * u ^ 3) (N'' := fun u ↦ 24 * u ^ 2)
    (D := fun u ↦ u * (u ^ 4 - 3)) (D' := fun u ↦ 5 * u ^ 4 - 3) (D'' := fun u ↦ 20 * u ^ 3)
    (Eventually.of_forall fun u ↦ by
      convert (((hasDerivAt_fun_pow_id 4 u).add_const (1 : ℂ)).const_mul (2 : ℂ)) using 1
      norm_num; ring)
    (Eventually.of_forall fun u ↦ by
      convert (hasDerivAt_id' u).fun_mul ((hasDerivAt_fun_pow_id 4 u).sub_const (3 : ℂ)) using 1
      norm_num; ring)
    (by convert (hasDerivAt_fun_pow_id 3 η).const_mul (8 : ℂ) using 1; norm_num; ring)
    (by convert ((hasDerivAt_fun_pow_id 4 η).const_mul (5 : ℂ)).sub_const (3 : ℂ) using 1
        norm_num; ring)
    (mul_ne_zero (by norm_num) hnum) (mul_ne_zero hη hden) ?_
  dsimp only; rw [feqn_phi_neg_one_coeff]; field_simp [hη, hden]; ring

/-- Derivative of the real logarithmic potential `F(η) = (2/3) ln(a / η - (a/3) η³)` (`ratF`),
matching the rational seed `F₁(η) = 2 (η⁴ + 1) / (η (η⁴ - 3))` in `fEqn_ratF_sol`. -/
theorem hasDerivAt_ratF {a η : ℝ} (ha : a ≠ 0) (hη : η ≠ 0) (hden : η ^ 4 - 3 ≠ 0) :
    HasDerivAt (fun u : ℝ ↦ (2 / 3 : ℝ) * Real.log (a / u - (a / 3) * u ^ 3))
      (2 * (η ^ 4 + 1) / (η * (η ^ 4 - 3))) η := by
  have harg_ne : a / η - (a / 3) * η ^ 3 ≠ 0 := by
    intro h0
    apply mul_ne_zero ha hden
    have hmul := congrArg (· * (3 * η)) h0
    simp only [zero_mul] at hmul
    field_simp [hη] at hmul
    linear_combination -hmul
  have h1 : HasDerivAt (fun u : ℝ ↦ a / u) (-a / η ^ 2) η := by
    convert ((hasDerivAt_id' η).inv hη).const_mul a using 1
    · funext u; simp only [Pi.inv_apply, div_eq_mul_inv]
    · field_simp [hη]
  have h2 : HasDerivAt (fun u : ℝ ↦ (a / 3) * u ^ 3) (a * η ^ 2) η := by
    convert ((hasDerivAt_pow 3 η).const_mul (a / 3)) using 1; ring
  have hden' : (3 : ℝ) - η ^ 4 ≠ 0 := fun h ↦ hden (by linarith)
  have hlog := ((h1.fun_sub h2).log harg_ne).const_mul (2 / 3 : ℝ)
  convert hlog using 1
  field_simp [ha, hη, hden, hden', harg_ne]
  ring

/-! ### Section 3: Weber Parabolic Cylinder Functions and Riccati Reduction -/

private theorem regCoeff_eq (a b : ℂ) (n : ℕ) :
    Complex.regularizedHGFunCoeff {a} {b} n =
      (ascPochhammer ℂ n).eval a * (Nat.factorial n : ℂ)⁻¹ * (Complex.Gamma (b + n))⁻¹ := by
  have h : Complex.regularizedHGFunCoeff {a} {b} n =
      (ascPochhammer ℂ n).eval a / ((Nat.factorial n : ℂ) * Complex.Gamma (b + n)) := by
    simp [Complex.regularizedHGFunCoeff]
  rw [h, div_eq_mul_inv, mul_inv]; ring

private theorem inv_Gamma_eq (z : ℂ) :
    (Complex.Gamma z)⁻¹ = z * (Complex.Gamma (z + 1))⁻¹ := by
  simpa only [one_div] using Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one z

private theorem div_Gamma_eq (a z : ℂ) :
    a / Complex.Gamma z = a * (Complex.Gamma z)⁻¹ :=
  div_eq_mul_inv a (Complex.Gamma z)

private theorem ascPochhammer_eval_succ_left (a : ℂ) (n : ℕ) :
    (ascPochhammer ℂ (n + 1)).eval a = a * (ascPochhammer ℂ n).eval (a + 1) := by
  have h1 : (Polynomial.X + 1 : Polynomial ℂ) =
      (Polynomial.X + 1 : Polynomial ℕ).map (algebraMap ℕ ℂ) := by simp
  rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, h1,
    ascPochhammer_eval_comp]
  simp

/-- Derivative of the singleton regularized hypergeometric function `₁F₁(a; b; ·) / Γ(b)`. -/
theorem hasDerivAt_regularizedHGFun_singleton (a b z : ℂ) :
    HasDerivAt (Complex.regularizedHGFun {a} {b})
      (a * Complex.regularizedHGFun {a + 1} {b + 1} z) z := by
  have hd : HasDerivAt (Complex.regularizedHGFun {a} {b})
      (deriv (Complex.regularizedHGFun {a} {b}) z) z :=
    (Complex.analyticOnNhd_regularizedHGFun_of_card_le (a := {a}) (b := {b}) (by simp)
      z (Set.mem_univ z)).differentiableAt.hasDerivAt
  have hs1 := Complex.hasSum_deriv_regularizedHGFun (a := {a}) (b := {b}) (by simp) z
  have hs2 := (Complex.hasSum_regularizedHGFun (a := {a + 1}) (b := {b + 1})
    (by simp) z).mul_left a
  have hterm : (fun n : ℕ ↦ ((n : ℂ) + 1) * Complex.regularizedHGFunCoeff {a} {b} (n + 1) *
      z ^ n) = fun n : ℕ ↦ a * (Complex.regularizedHGFunCoeff {a + 1} {b + 1} n * z ^ n) := by
    funext n
    have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    rw [regCoeff_eq, regCoeff_eq, ascPochhammer_eval_succ_left, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_inv,
      show b + ((n : ℂ) + 1) = (b + 1) + n by ring]
    have hcancel : ((n : ℂ) + 1) * ((n : ℂ) + 1)⁻¹ = 1 := mul_inv_cancel₀ hn1
    linear_combination
      a * (ascPochhammer ℂ n).eval (a + 1) * (Complex.Gamma (b + 1 + n))⁻¹ *
        (Nat.factorial n : ℂ)⁻¹ * z ^ n * hcancel
  rw [hterm] at hs1
  exact hd.congr_deriv (hs1.unique hs2)

/-- Contiguous derivative identity for `₁F₁(a; 1/2; w) / Γ(1/2)`:
`d/dw (₁F₁(a; 1/2; w) / Γ(1/2)) - ₁F₁(a; 1/2; w) / Γ(1/2) = (a - 1/2) ₁F₁(a; 3/2; w) / Γ(3/2)`. -/
theorem regularizedHGFun_half_deriv_sub (a w : ℂ) :
    deriv (Complex.regularizedHGFun {a} {1 / 2}) w - Complex.regularizedHGFun {a} {1 / 2} w =
      (a - 1 / 2) * Complex.regularizedHGFun {a} {3 / 2} w := by
  have hs1 := (Complex.hasSum_deriv_regularizedHGFun (a := {a}) (b := {1 / 2}) (by simp) w).sub
    (Complex.hasSum_regularizedHGFun (a := {a}) (b := {1 / 2}) (by simp) w)
  have hs2 := (Complex.hasSum_regularizedHGFun (a := {a}) (b := {3 / 2}) (by simp) w).mul_left
    (a - 1 / 2)
  have hterm :
      (fun n : ℕ ↦ ((n : ℂ) + 1) * Complex.regularizedHGFunCoeff {a} {1 / 2} (n + 1) * w ^ n -
          Complex.regularizedHGFunCoeff {a} {1 / 2} n * w ^ n) =
        fun n : ℕ ↦ (a - 1 / 2) * (Complex.regularizedHGFunCoeff {a} {3 / 2} n * w ^ n) := by
    funext n
    have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hgam := inv_Gamma_eq (1 / 2 + (n : ℂ))
    rw [show (1 / 2 : ℂ) + (n : ℂ) + 1 = 3 / 2 + (n : ℂ) by ring] at hgam
    rw [regCoeff_eq, regCoeff_eq, regCoeff_eq, ascPochhammer_succ_right, Polynomial.eval_mul,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_natCast, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_inv,
      show (1 / 2 : ℂ) + ((n : ℂ) + 1) = 3 / 2 + (n : ℂ) by ring, hgam]
    have hcancel : ((n : ℂ) + 1) * ((n : ℂ) + 1)⁻¹ = 1 := mul_inv_cancel₀ hn1
    linear_combination
      (ascPochhammer ℂ n).eval a * (a + n) * (Complex.Gamma (3 / 2 + n))⁻¹ *
        (Nat.factorial n : ℂ)⁻¹ * w ^ n * hcancel
  rw [hterm] at hs1
  exact hs1.unique hs2

/-- Contiguous derivative identity for `₁F₁(a; 3/2; w) / Γ(3/2)`:
`(1/2) ₁F₁(a; 3/2; w) / Γ(3/2) + w d/dw (₁F₁(a; 3/2; w) / Γ(3/2)) = ₁F₁(a; 1/2; w) / Γ(1/2)`. -/
theorem regularizedHGFun_three_halves_add (a w : ℂ) :
    (1 / 2 : ℂ) * Complex.regularizedHGFun {a} {3 / 2} w +
        w * deriv (Complex.regularizedHGFun {a} {3 / 2}) w =
      Complex.regularizedHGFun {a} {1 / 2} w := by
  have hd_sum : HasSum (fun n : ℕ ↦ (n : ℂ) * Complex.regularizedHGFunCoeff {a} {3 / 2} n * w ^ n)
      (w * deriv (Complex.regularizedHGFun {a} {3 / 2}) w) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, sub_zero,
      Nat.cast_succ]
    convert (Complex.hasSum_deriv_regularizedHGFun (a := {a}) (b := {3 / 2}) (by simp) w).mul_left
      w using 1
    funext n; rw [pow_succ']; ring
  have hs1 := ((Complex.hasSum_regularizedHGFun (a := {a}) (b := {3 / 2}) (by simp) w).mul_left
    (1 / 2 : ℂ)).add hd_sum
  have hs2 := Complex.hasSum_regularizedHGFun (a := {a}) (b := {1 / 2}) (by simp) w
  have hterm :
      (fun n : ℕ ↦ (1 / 2 : ℂ) * (Complex.regularizedHGFunCoeff {a} {3 / 2} n * w ^ n) +
          (n : ℂ) * Complex.regularizedHGFunCoeff {a} {3 / 2} n * w ^ n) =
        fun n : ℕ ↦ Complex.regularizedHGFunCoeff {a} {1 / 2} n * w ^ n := by
    funext n
    have hgam := inv_Gamma_eq (1 / 2 + (n : ℂ))
    rw [show (1 / 2 : ℂ) + (n : ℂ) + 1 = 3 / 2 + (n : ℂ) by ring] at hgam
    rw [regCoeff_eq, regCoeff_eq, hgam]; ring
  rw [hterm] at hs1
  exact hs1.unique hs2

/-- Contiguous shift identity for `₁F₁(a; 1/2; w) / Γ(1/2)`:
`₁F₁(a; 1/2; w) / Γ(1/2) - w ₁F₁(a; 3/2; w) / Γ(3/2) = ₁F₁(a - 1; 1/2; w) / Γ(1/2)`. -/
theorem regularizedHGFun_three_halves_sub_mul (a w : ℂ) :
    Complex.regularizedHGFun {a} {1 / 2} w - w * Complex.regularizedHGFun {a} {3 / 2} w =
      Complex.regularizedHGFun {a - 1} {1 / 2} w := by
  have hs_diff := (Complex.hasSum_regularizedHGFun (a := {a}) (b := {1 / 2}) (by simp) w).sub
    (Complex.hasSum_regularizedHGFun (a := {a - 1}) (b := {1 / 2}) (by simp) w)
  have hs_rhs : HasSum
      (fun n : ℕ ↦ Complex.regularizedHGFunCoeff {a} {1 / 2} n * w ^ n -
        Complex.regularizedHGFunCoeff {a - 1} {1 / 2} n * w ^ n)
      (w * Complex.regularizedHGFun {a} {3 / 2} w) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.range_one, Finset.sum_singleton, regCoeff_eq, ascPochhammer_zero,
      Polynomial.eval_one, Nat.factorial_zero, Nat.cast_one, Nat.cast_zero, add_zero, pow_zero,
      one_mul, sub_self, sub_zero]
    refine ((Complex.hasSum_regularizedHGFun (a := {a}) (b := {3 / 2})
      (by simp) w).mul_left w).congr_fun fun n ↦ ?_
    have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    rw [regCoeff_eq, ascPochhammer_eval_succ_left (a - 1) n, ascPochhammer_succ_right,
      Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_natCast,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_inv,
      show (1 / 2 : ℂ) + ((n : ℂ) + 1) = 3 / 2 + (n : ℂ) by ring, show a - 1 + 1 = a by ring,
      pow_succ']
    have hcancel : ((n : ℂ) + 1) * ((n : ℂ) + 1)⁻¹ = 1 := mul_inv_cancel₀ hn1
    linear_combination
      (ascPochhammer ℂ n).eval a * (Complex.Gamma (3 / 2 + n))⁻¹ *
        (Nat.factorial n : ℂ)⁻¹ * w ^ (n + 1) * hcancel
  have hsub := hs_diff.unique hs_rhs
  linear_combination hsub

private noncomputable def parabolicCylinderEven (ν z : ℂ) : ℂ :=
  (Real.sqrt Real.pi : ℂ) * Complex.exp (-(z ^ 2 / 4)) *
    Complex.regularizedHGFun {-ν / 2} {1 / 2} (z ^ 2 / 2)

private noncomputable def parabolicCylinderOdd (ν z : ℂ) : ℂ :=
  ((Real.sqrt Real.pi : ℂ) / 2) * z * Complex.exp (-(z ^ 2 / 4)) *
    Complex.regularizedHGFun {(1 - ν) / 2} {3 / 2} (z ^ 2 / 2)

/-- Standard Weber parabolic cylinder function
`D_ν(z) = 2^(ν / 2) (√π / Γ((1 - ν) / 2) y_e(ν, z) - √(2 π) / Γ(-ν / 2) y_o(ν, z))`
for all complex orders `ν : ℂ` and arguments `z : ℂ`, built on `Complex.regularizedHGFun`. -/
noncomputable def parabolicCylinderD (ν z : ℂ) : ℂ :=
  (2 : ℂ) ^ (ν / 2) *
    ((Real.sqrt Real.pi : ℂ) / Complex.Gamma ((1 - ν) / 2) * parabolicCylinderEven ν z -
      (Real.sqrt (2 * Real.pi) : ℂ) / Complex.Gamma (-ν / 2) * parabolicCylinderOdd ν z)

/-- Unfolding identity for `parabolicCylinderD`. -/
theorem parabolicCylinderD_def (ν z : ℂ) :
    parabolicCylinderD ν z =
      (2 : ℂ) ^ (ν / 2) *
        ((Real.sqrt Real.pi : ℂ) / Complex.Gamma ((1 - ν) / 2) *
            ((Real.sqrt Real.pi : ℂ) * Complex.exp (-(z ^ 2 / 4)) *
              Complex.regularizedHGFun {-ν / 2} {1 / 2} (z ^ 2 / 2)) -
          (Real.sqrt (2 * Real.pi) : ℂ) / Complex.Gamma (-ν / 2) *
            (((Real.sqrt Real.pi : ℂ) / 2) * z * Complex.exp (-(z ^ 2 / 4)) *
              Complex.regularizedHGFun {(1 - ν) / 2} {3 / 2} (z ^ 2 / 2))) := by
  rfl

private theorem sqrt_two_sq : ((Real.sqrt 2 : ℂ) ^ 2) = 2 := by
  have h : (Real.sqrt 2) ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  exact_mod_cast h

private theorem two_cpow_half_eq : (2 : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt 2 : ℂ) := by
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 2) (1 / 2 : ℝ)]
  push_cast; norm_num

private theorem two_cpow_half_add (ν : ℂ) :
    (2 : ℂ) ^ ((ν + 1) / 2) = (2 : ℂ) ^ (ν / 2) * (Real.sqrt 2 : ℂ) := by
  rw [show (ν + 1) / 2 = ν / 2 + 1 / 2 by ring, Complex.cpow_add _ _ two_ne_zero,
    two_cpow_half_eq]

private theorem sqrt_two_mul_pi :
    (Real.sqrt (2 * Real.pi) : ℂ) = (Real.sqrt 2 : ℂ) * (Real.sqrt Real.pi : ℂ) := by
  rw [Real.sqrt_mul zero_le_two, Complex.ofReal_mul]

private theorem hasDerivAt_exp_neg_sq_div_four (z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ Complex.exp (-(w ^ 2 / 4)))
      (-(z / 2) * Complex.exp (-(z ^ 2 / 4))) z := by
  have hp : HasDerivAt (fun w : ℂ ↦ -(w ^ 2 / 4)) (-(z / 2)) z := by
    convert ((hasDerivAt_fun_pow_id 2 z).div_const (4 : ℂ)).neg using 1; ring
  simpa [mul_comm] using hp.cexp

private theorem hasDerivAt_regHGFun_half_sq (a b z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ Complex.regularizedHGFun {a} {b} (w ^ 2 / 2))
      (z * deriv (Complex.regularizedHGFun {a} {b}) (z ^ 2 / 2)) z := by
  have hd := (Complex.analyticOnNhd_regularizedHGFun_of_card_le (a := {a}) (b := {b}) (by simp)
    (z ^ 2 / 2) (Set.mem_univ _)).differentiableAt.hasDerivAt
  have hsq : HasDerivAt (fun w : ℂ ↦ w ^ 2 / 2) z z := by
    convert (hasDerivAt_fun_pow_id 2 z).div_const (2 : ℂ) using 1; ring
  simpa [Function.comp_def, mul_comm] using hd.comp z hsq

private theorem hasDerivAt_parabolicCylinderEven_raising (ν z : ℂ) :
    HasDerivAt (parabolicCylinderEven ν)
      ((z / 2) * parabolicCylinderEven ν z - (ν + 1) * parabolicCylinderOdd (ν + 1) z) z := by
  have hp := ((hasDerivAt_exp_neg_sq_div_four z).fun_mul
    (hasDerivAt_regHGFun_half_sq (-ν / 2) (1 / 2) z)).const_mul (Real.sqrt Real.pi : ℂ)
  refine (hp.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by
    simp only [parabolicCylinderEven]; ring)).congr_deriv ?_
  have hsub := regularizedHGFun_half_deriv_sub (-ν / 2) (z ^ 2 / 2)
  rw [parabolicCylinderEven, parabolicCylinderOdd, show (1 - (ν + 1)) / 2 = -ν / 2 by ring]
  linear_combination (Real.sqrt Real.pi : ℂ) * Complex.exp (-(z ^ 2 / 4)) * z * hsub

private theorem hasDerivAt_parabolicCylinderEven_lowering (ν z : ℂ) :
    HasDerivAt (parabolicCylinderEven ν)
      (-(z / 2) * parabolicCylinderEven ν z - ν * parabolicCylinderOdd (ν - 1) z) z := by
  have hd := (hasDerivAt_regHGFun_half_sq (-ν / 2) (1 / 2) z).congr_deriv (by
    rw [(hasDerivAt_regularizedHGFun_singleton (-ν / 2) (1 / 2) (z ^ 2 / 2)).deriv])
  have hp := ((hasDerivAt_exp_neg_sq_div_four z).fun_mul hd).const_mul (Real.sqrt Real.pi : ℂ)
  refine (hp.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by
    simp only [parabolicCylinderEven]; ring)).congr_deriv ?_
  rw [parabolicCylinderEven, parabolicCylinderOdd,
    show (1 - (ν - 1)) / 2 = -ν / 2 + 1 by ring, show (1 / 2 : ℂ) + 1 = 3 / 2 by norm_num]
  ring

private theorem hasDerivAt_parabolicCylinderOdd_lowering (ν z : ℂ) :
    HasDerivAt (parabolicCylinderOdd ν)
      (-(z / 2) * parabolicCylinderOdd ν z + parabolicCylinderEven (ν - 1) z) z := by
  have hzm := (hasDerivAt_id' z).fun_mul (hasDerivAt_regHGFun_half_sq ((1 - ν) / 2) (3 / 2) z)
  have hp := ((hasDerivAt_exp_neg_sq_div_four z).fun_mul hzm).const_mul
    ((Real.sqrt Real.pi : ℂ) / 2)
  refine (hp.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by
    simp only [parabolicCylinderOdd]; ring)).congr_deriv ?_
  have hadd := regularizedHGFun_three_halves_add ((1 - ν) / 2) (z ^ 2 / 2)
  rw [parabolicCylinderOdd, parabolicCylinderEven, show -(ν - 1) / 2 = (1 - ν) / 2 by ring]
  linear_combination (Real.sqrt Real.pi : ℂ) * Complex.exp (-(z ^ 2 / 4)) * hadd

private theorem hasDerivAt_parabolicCylinderOdd_raising (ν z : ℂ) :
    HasDerivAt (parabolicCylinderOdd ν)
      ((z / 2) * parabolicCylinderOdd ν z + parabolicCylinderEven (ν + 1) z) z := by
  refine (hasDerivAt_parabolicCylinderOdd_lowering ν z).congr_deriv ?_
  have hsub := regularizedHGFun_three_halves_sub_mul ((1 - ν) / 2) (z ^ 2 / 2)
  rw [parabolicCylinderOdd, parabolicCylinderEven, parabolicCylinderEven,
    show -(ν - 1) / 2 = (1 - ν) / 2 by ring, show -(ν + 1) / 2 = (1 - ν) / 2 - 1 by ring]
  linear_combination (Real.sqrt Real.pi : ℂ) * Complex.exp (-(z ^ 2 / 4)) * hsub

/-- Raising-derivative identity for complex-order Weber parabolic cylinder functions:
`D_ν'(ζ) = (ζ / 2) D_ν(ζ) - D_{ν+1}(ζ)` for all `ν, ζ : ℂ`. -/
theorem hasDerivAt_parabolicCylinderD (ν ζ : ℂ) :
    HasDerivAt (parabolicCylinderD ν)
      ((ζ / 2) * parabolicCylinderD ν ζ - parabolicCylinderD (ν + 1) ζ) ζ := by
  have hd := (((hasDerivAt_parabolicCylinderEven_raising ν ζ).const_mul
    ((Real.sqrt Real.pi : ℂ) / Complex.Gamma ((1 - ν) / 2))).fun_sub
    ((hasDerivAt_parabolicCylinderOdd_raising ν ζ).const_mul
      ((Real.sqrt (2 * Real.pi) : ℂ) / Complex.Gamma (-ν / 2)))).const_mul ((2 : ℂ) ^ (ν / 2))
  refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  have hgam := inv_Gamma_eq (-(ν + 1) / 2)
  rw [show -(ν + 1) / 2 + 1 = (1 - ν) / 2 by ring] at hgam
  rw [parabolicCylinderD, parabolicCylinderD, two_cpow_half_add, sqrt_two_mul_pi,
    show (1 - (ν + 1)) / 2 = -ν / 2 by ring,
    div_Gamma_eq, div_Gamma_eq, div_Gamma_eq, div_Gamma_eq, hgam]
  linear_combination
    -(2 : ℂ) ^ (ν / 2) * (Real.sqrt Real.pi : ℂ) * (-(ν + 1) / 2) *
      (Complex.Gamma ((1 - ν) / 2))⁻¹ * parabolicCylinderOdd (ν + 1) ζ * sqrt_two_sq

private theorem hasDerivAt_parabolicCylinderD_lowering (ν ζ : ℂ) :
    HasDerivAt (parabolicCylinderD ν)
      (-(ζ / 2) * parabolicCylinderD ν ζ + ν * parabolicCylinderD (ν - 1) ζ) ζ := by
  have hd := (((hasDerivAt_parabolicCylinderEven_lowering ν ζ).const_mul
    ((Real.sqrt Real.pi : ℂ) / Complex.Gamma ((1 - ν) / 2))).fun_sub
    ((hasDerivAt_parabolicCylinderOdd_lowering ν ζ).const_mul
      ((Real.sqrt (2 * Real.pi) : ℂ) / Complex.Gamma (-ν / 2)))).const_mul ((2 : ℂ) ^ (ν / 2))
  refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  have hgam := inv_Gamma_eq (-ν / 2)
  rw [show -ν / 2 + 1 = (1 - (ν - 1)) / 2 by ring] at hgam
  have h2pow : (2 : ℂ) ^ (ν / 2) = (2 : ℂ) ^ ((ν - 1) / 2) * (Real.sqrt 2 : ℂ) := by
    rw [show ν / 2 = (ν - 1) / 2 + 1 / 2 by ring, Complex.cpow_add _ _ two_ne_zero,
      two_cpow_half_eq]
  rw [parabolicCylinderD, parabolicCylinderD, h2pow, sqrt_two_mul_pi,
    show -(ν - 1) / 2 = (1 - ν) / 2 by ring,
    div_Gamma_eq, div_Gamma_eq, div_Gamma_eq, div_Gamma_eq, hgam]
  linear_combination
    -(2 : ℂ) ^ ((ν - 1) / 2) * (Real.sqrt Real.pi : ℂ) * (-ν / 2) *
      (Complex.Gamma ((1 - (ν - 1)) / 2))⁻¹ * parabolicCylinderEven (ν - 1) ζ * sqrt_two_sq

/-- Lowering-derivative identity for complex-order Weber parabolic cylinder functions:
`D_{ν+1}'(ζ) = -(ζ / 2) D_{ν+1}(ζ) + (ν + 1) D_ν(ζ)` for all `ν, ζ : ℂ`. -/
theorem hasDerivAt_parabolicCylinderD_succ (ν ζ : ℂ) :
    HasDerivAt (parabolicCylinderD (ν + 1))
      (-(ζ / 2) * parabolicCylinderD (ν + 1) ζ + (ν + 1) * parabolicCylinderD ν ζ) ζ := by
  simpa only [add_sub_cancel_right] using hasDerivAt_parabolicCylinderD_lowering (ν + 1) ζ

/-- Three-term contiguous recurrence for complex-order Weber parabolic cylinder functions:
`D_{ν+1}(ζ) = ζ D_ν(ζ) - ν D_{ν-1}(ζ)` for all `ν, ζ : ℂ`. -/
theorem parabolicCylinderD_rec (ν ζ : ℂ) :
    parabolicCylinderD (ν + 1) ζ =
      ζ * parabolicCylinderD ν ζ - ν * parabolicCylinderD (ν - 1) ζ := by
  have heq := (hasDerivAt_parabolicCylinderD_lowering ν ζ).unique
    (hasDerivAt_parabolicCylinderD ν ζ)
  linear_combination heq

private theorem regularizedHGFun_zero_left (b w : ℂ) :
    Complex.regularizedHGFun {0} {b} w = (Complex.Gamma b)⁻¹ := by
  have hs := Complex.hasSum_regularizedHGFun (a := {0}) (b := {b}) (by simp) w
  have hs0 : HasSum (fun n : ℕ ↦ if n = 0 then (Complex.Gamma b)⁻¹ else 0)
      (Complex.Gamma b)⁻¹ := hasSum_ite_eq 0 (Complex.Gamma b)⁻¹
  refine hs.unique (hs0.congr_fun fun n ↦ ?_)
  rcases n with _ | n
  · simp [regCoeff_eq]
  · simp [regCoeff_eq]

private theorem gamma_one_half_eq_sqrt_pi :
    Complex.Gamma (1 / 2) = (Real.sqrt Real.pi : ℂ) := by
  rw [Complex.Gamma_one_half_eq, Real.sqrt_eq_rpow,
    Complex.ofReal_cpow Real.pi_pos.le (1 / 2 : ℝ)]
  push_cast; norm_num

/-- Order-zero closed form `D_0(ζ) = exp(-ζ² / 4)`. -/
theorem parabolicCylinderD_zero_order (ζ : ℂ) :
    parabolicCylinderD 0 ζ = Complex.exp (-(ζ ^ 2 / 4)) := by
  have hpi : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.pi_pos)
  rw [parabolicCylinderD_def]
  simp only [zero_div, Complex.cpow_zero, one_mul, sub_zero, neg_zero, Complex.Gamma_zero,
    div_zero, zero_mul, regularizedHGFun_zero_left, gamma_one_half_eq_sqrt_pi]
  field_simp [hpi]

/-- Order-one closed form `D_1(ζ) = ζ exp(-ζ² / 4)`. -/
theorem parabolicCylinderD_one_order (ζ : ℂ) :
    parabolicCylinderD 1 ζ = ζ * Complex.exp (-(ζ ^ 2 / 4)) := by
  have hpi : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.pi_pos)
  have hg32 : Complex.Gamma (3 / 2) = (1 / 2 : ℂ) * (Real.sqrt Real.pi : ℂ) := by
    have h := Complex.Gamma_add_one (1 / 2 : ℂ) (by norm_num)
    rwa [show (1 / 2 : ℂ) + 1 = 3 / 2 by norm_num, gamma_one_half_eq_sqrt_pi] at h
  have hgm12 : Complex.Gamma (-1 / 2) = -2 * (Real.sqrt Real.pi : ℂ) := by
    have h := Complex.Gamma_add_one (-1 / 2 : ℂ) (by norm_num)
    rw [show (-1 / 2 : ℂ) + 1 = 1 / 2 by norm_num, gamma_one_half_eq_sqrt_pi] at h
    linear_combination 2 * h
  rw [parabolicCylinderD_def, show (1 - (1 : ℂ)) / 2 = 0 by norm_num, Complex.Gamma_zero,
    div_zero, zero_mul, zero_sub, show -(1 : ℂ) / 2 = -1 / 2 by ring, hgm12,
    regularizedHGFun_zero_left, hg32, two_cpow_half_eq, sqrt_two_mul_pi]
  field_simp [hpi]
  ring_nf; rw [sqrt_two_sq]; ring

/-- Closed-form identity for the order-two Weber parabolic cylinder function:
`D_2(ζ) = (ζ² - 1) exp(-ζ² / 4)`. -/
theorem parabolicCylinderD_two_eq (ζ : ℂ) :
    parabolicCylinderD 2 ζ = (ζ ^ 2 - 1) * Complex.exp (-(ζ ^ 2 / 4)) := by
  have h := parabolicCylinderD_rec 1 ζ
  rw [show (1 : ℂ) + 1 = 2 by norm_num, show (1 : ℂ) - 1 = 0 by norm_num,
    parabolicCylinderD_one_order, parabolicCylinderD_zero_order] at h
  rw [h]; ring

/-- Closed-form identity for the order-three Weber parabolic cylinder function:
`D_3(ζ) = ζ (ζ² - 3) exp(-ζ² / 4)`. -/
theorem parabolicCylinderD_three_eq (ζ : ℂ) :
    parabolicCylinderD 3 ζ = ζ * (ζ ^ 2 - 3) * Complex.exp (-(ζ ^ 2 / 4)) := by
  have h := parabolicCylinderD_rec 2 ζ
  rw [show (2 : ℂ) + 1 = 3 by norm_num, show (2 : ℂ) - 1 = 1 by norm_num,
    parabolicCylinderD_two_eq, parabolicCylinderD_one_order] at h
  rw [h]; ring

/-- Every complex-order Weber parabolic cylinder function `parabolicCylinderD ν` solves Weber's
parabolic cylinder ODE (`cylinder`) everywhere on `ℂ`. -/
theorem parabolicCylinderD_isParabolicCylinderAt (ν ζ : ℂ) :
    IsParabolicCylinderAt ν (parabolicCylinderD ν) ζ := by
  rw [isParabolicCylinderAt_def]
  have hderiv : deriv (parabolicCylinderD ν) =
      fun x ↦ (x / 2) * parabolicCylinderD ν x - parabolicCylinderD (ν + 1) x := by
    funext x; exact (hasDerivAt_parabolicCylinderD ν x).deriv
  have hd := (((hasDerivAt_id' ζ).div_const (2 : ℂ)).fun_mul
    (hasDerivAt_parabolicCylinderD ν ζ)).fun_sub (hasDerivAt_parabolicCylinderD_succ ν ζ)
  refine ⟨(ζ / 2) * parabolicCylinderD ν ζ - parabolicCylinderD (ν + 1) ζ,
    ((1 / 4 : ℂ) * ζ ^ 2 - ν - 1 / 2) * parabolicCylinderD ν ζ,
    hasDerivAt_parabolicCylinderD ν ζ, ?_, rfl⟩
  rw [hderiv]
  refine hd.congr_deriv ?_
  ring

/-- General Riccati theorem for Painlevé IV: for any `ε, α : ℂ` with `ε² = 1`, any local
solution of `w' = ε (w² + 2 u w) - 2 (1 + ε α)` with `w z ≠ 0` solves Painlevé IV (`eq:piv`)
with parameters `(α, -2 (1 + ε α)²)` at `z`. -/
theorem riccati_isPainleveIVAt {ε α : ℂ} (hε : ε ^ 2 = 1) {w : ℂ → ℂ} {z : ℂ}
    (hric : ∀ᶠ u in nhds z,
      HasDerivAt w (ε * (w u ^ 2 + 2 * u * w u) - 2 * (1 + ε * α)) u)
    (hw_ne : w z ≠ 0) :
    IsPainleveIVAt α (-2 * (1 + ε * α) ^ 2) w z := by
  have hw' := hric.self_of_nhds
  set w' : ℂ := ε * (w z ^ 2 + 2 * z * w z) - 2 * (1 + ε * α)
  have hderiv_ev : deriv w =ᶠ[nhds z]
      fun u ↦ ε * (w u ^ 2 + 2 * u * w u) - 2 * (1 + ε * α) := by
    filter_upwards [hric] with u hu
    exact hu.deriv
  have hwsq : HasDerivAt (fun u ↦ w u ^ 2) (2 * w z * w') z :=
    hasDerivAt_fun_sq hw'
  have h2uw : HasDerivAt (fun u ↦ 2 * u * w u) (2 * w z + 2 * z * w') z :=
    (hasDerivAt_const_mul_id (2 : ℂ) z).mul hw'
  have hw''_aux : HasDerivAt (fun u ↦ ε * (w u ^ 2 + 2 * u * w u) - 2 * (1 + ε * α))
      (ε * (2 * w z * w' + (2 * w z + 2 * z * w'))) z :=
    ((hwsq.add h2uw).const_mul ε).sub_const (2 * (1 + ε * α))
  have hw'' : HasDerivAt (deriv w) (ε * (2 * w z * w' + (2 * w z + 2 * z * w'))) z :=
    hw''_aux.congr_of_eventuallyEq hderiv_ev
  rw [isPainleveIVAt_def]
  refine ⟨hw_ne, w', ε * (2 * w z * w' + (2 * w z + 2 * z * w')), hw', hw'', ?_⟩
  field_simp [hw_ne]
  dsimp only [w']
  linear_combination
    (4 * w z ^ 4 + 12 * z * w z ^ 3 + 8 * z ^ 2 * w z ^ 2 -
      4 * α * w z ^ 2 - (w z ^ 2 + 2 * z * w z) ^ 2) * hε

private theorem parabolicCylinder_logDeriv {ν : ℂ} {u : ℂ → ℂ} {y : ℂ}
    (hu : IsParabolicCylinderAt ν u y) (hne : u y ≠ 0) :
    HasDerivAt (fun x ↦ deriv u x / u x)
      ((1 / 4 : ℂ) * y ^ 2 - ν - 1 / 2 - (deriv u y / u y) ^ 2) y := by
  rw [isParabolicCylinderAt_def] at hu
  rcases hu with ⟨u', u'', hu', hu'', heq⟩
  have hu'_eq : deriv u y = u' := hu'.deriv
  have hquot := hu''.div hu' hne
  have hval : (u'' * u y - deriv u y * u') / u y ^ 2 =
      (1 / 4 : ℂ) * y ^ 2 - ν - 1 / 2 - (deriv u y / u y) ^ 2 := by
    rw [heq, hu'_eq]
    field_simp [hne]
  rw [hval] at hquot
  exact hquot

private theorem parabolicCylinder_riccati_branch {ε α ν : ℂ} {u : ℂ → ℂ} {z : ℂ}
    (hε : ε ^ 2 = 1) (hα : 2 * (1 + ε * α) = -ε * (2 * ν + 1) + 1)
    (hu : ∀ᶠ y in nhds ((Real.sqrt 2 : ℂ) * z), IsParabolicCylinderAt ν u y)
    (hu_ne : u ((Real.sqrt 2 : ℂ) * z) ≠ 0)
    (hw_ne : -ε * (Real.sqrt 2 : ℂ) * deriv u ((Real.sqrt 2 : ℂ) * z) /
      u ((Real.sqrt 2 : ℂ) * z) - z ≠ 0) :
    IsPainleveIVAt α (-2 * (1 + ε * α) ^ 2)
      (fun x ↦ -ε * (Real.sqrt 2 : ℂ) * deriv u ((Real.sqrt 2 : ℂ) * x) /
        u ((Real.sqrt 2 : ℂ) * x) - x) z := by
  let s : ℂ := (Real.sqrt 2 : ℂ)
  have hs2 : s ^ 2 = 2 := sqrt_two_sq
  have hu_cont : ContinuousAt u (s * z) := by
    have h0 := hu.self_of_nhds
    rw [isParabolicCylinderAt_def] at h0
    rcases h0 with ⟨u', _, hu', _, _⟩
    exact hu'.continuousAt
  have hcont_s : Continuous (fun x : ℂ ↦ s * x) := continuous_const.mul continuous_id
  have hu_ev : ∀ᶠ x in nhds z, IsParabolicCylinderAt ν u (s * x) :=
    hcont_s.continuousAt.eventually hu
  have hne_ev : ∀ᶠ x in nhds z, u (s * x) ≠ 0 :=
    hcont_s.continuousAt.eventually (hu_cont.eventually_ne hu_ne)
  have hric : ∀ᶠ x in nhds z,
      HasDerivAt (fun t ↦ -ε * s * deriv u (s * t) / u (s * t) - t)
        (ε * ((-ε * s * deriv u (s * x) / u (s * x) - x) ^ 2 +
          2 * x * (-ε * s * deriv u (s * x) / u (s * x) - x)) -
          2 * (1 + ε * α)) x := by
    filter_upwards [hu_ev, hne_ev] with x hux hnex
    have hld := parabolicCylinder_logDeriv hux hnex
    have hsub := ((hld.comp x (hasDerivAt_const_mul_id s x)).const_mul (-ε * s)).sub
      (hasDerivAt_id x)
    have hfun : ((fun y ↦ (-ε * s) * ((fun t ↦ deriv u t / u t) ∘ HMul.hMul s) y) - id) =
        fun t ↦ -ε * s * deriv u (s * t) / u (s * t) - t := by
      funext t; simp only [Pi.sub_apply, Function.comp_apply, id_eq]; ring
    rw [hfun] at hsub
    have hval :
        (-ε * s) * (((1 / 4 : ℂ) * (s * x) ^ 2 - ν - 1 / 2 -
            (deriv u (s * x) / u (s * x)) ^ 2) * s) - 1 =
          ε * ((-ε * s * deriv u (s * x) / u (s * x) - x) ^ 2 +
            2 * x * (-ε * s * deriv u (s * x) / u (s * x) - x)) -
            2 * (1 + ε * α) := by
      rw [show (1 / 4 : ℂ) * (s * x) ^ 2 = (1 / 4 : ℂ) * s ^ 2 * x ^ 2 by ring]
      linear_combination
        (-ε * ((1 / 4 : ℂ) * s ^ 2 * x ^ 2 - ν - 1 / 2) -
          (1 / 2 : ℂ) * ε * x ^ 2 +
          ε * (1 - ε ^ 2) * (deriv u (s * x) / u (s * x)) ^ 2) * hs2 -
        2 * ε * (deriv u (s * x) / u (s * x)) ^ 2 * hε + hα
    rwa [hval] at hsub
  exact riccati_isPainleveIVAt hε hric hw_ne

/-- General parabolic-cylinder-to-Painlevé-IV reduction (negative Riccati branch): for any
complex `ν : ℂ` and any local solution `u` of Weber's parabolic cylinder ODE (`cylinder`) near
`√2 z` with `u (√2 z) ≠ 0`, `w(z) = √2 u'(√2 z) / u(√2 z) - z` solves Painlevé IV (`eq:piv`)
with `(α, β) = (-ν, -2 (ν + 1)²)` whenever `w z ≠ 0`. -/
theorem parabolicCylinder_riccati_neg {ν : ℂ} {u : ℂ → ℂ} {z : ℂ}
    (hu : ∀ᶠ y in nhds ((Real.sqrt 2 : ℂ) * z), IsParabolicCylinderAt ν u y)
    (hu_ne : u ((Real.sqrt 2 : ℂ) * z) ≠ 0)
    (hw_ne : (Real.sqrt 2 : ℂ) * deriv u ((Real.sqrt 2 : ℂ) * z) /
      u ((Real.sqrt 2 : ℂ) * z) - z ≠ 0) :
    IsPainleveIVAt (-ν) (-2 * (ν + 1) ^ 2)
      (fun x ↦ (Real.sqrt 2 : ℂ) * deriv u ((Real.sqrt 2 : ℂ) * x) /
        u ((Real.sqrt 2 : ℂ) * x) - x) z := by
  have h := parabolicCylinder_riccati_branch (ε := (-1 : ℂ)) (α := -ν) (by norm_num) (by ring)
    hu hu_ne (by convert hw_ne using 1; ring)
  convert h using 2 <;> ring

/-- General parabolic-cylinder-to-Painlevé-IV reduction (positive Riccati branch): for any
complex `ν : ℂ` and any local solution `u` of Weber's parabolic cylinder ODE (`cylinder`) near
`√2 z` with `u (√2 z) ≠ 0`, `w(z) = -√2 u'(√2 z) / u(√2 z) - z` solves Painlevé IV (`eq:piv`)
with `(α, β) = (-(ν + 1), -2 ν²)` whenever `w z ≠ 0`. -/
theorem parabolicCylinder_riccati_pos {ν : ℂ} {u : ℂ → ℂ} {z : ℂ}
    (hu : ∀ᶠ y in nhds ((Real.sqrt 2 : ℂ) * z), IsParabolicCylinderAt ν u y)
    (hu_ne : u ((Real.sqrt 2 : ℂ) * z) ≠ 0)
    (hw_ne : -(Real.sqrt 2 : ℂ) * deriv u ((Real.sqrt 2 : ℂ) * z) /
      u ((Real.sqrt 2 : ℂ) * z) - z ≠ 0) :
    IsPainleveIVAt (-(ν + 1)) (-2 * ν ^ 2)
      (fun x ↦ -(Real.sqrt 2 : ℂ) * deriv u ((Real.sqrt 2 : ℂ) * x) /
        u ((Real.sqrt 2 : ℂ) * x) - x) z := by
  have h := parabolicCylinder_riccati_branch (ε := (1 : ℂ)) (α := -(ν + 1))
    (by norm_num) (by ring) hu hu_ne (by convert hw_ne using 1; ring)
  convert h using 2 <;> ring

private theorem isPainleveIVAt_congr_of_eventuallyEq {α β : ℂ} {w₁ w₂ : ℂ → ℂ} {z : ℂ}
    (hw₁ : IsPainleveIVAt α β w₁ z) (heq : w₁ =ᶠ[nhds z] w₂) :
    IsPainleveIVAt α β w₂ z := by
  rw [isPainleveIVAt_def] at hw₁ ⊢
  rcases hw₁ with ⟨hne, w', w'', hw', hw'', hode⟩
  have hval : w₁ z = w₂ z := heq.self_of_nhds
  refine ⟨by rwa [← hval], w', w'', hw'.congr_of_eventuallyEq heq.symm,
    hw''.congr_of_eventuallyEq heq.deriv.symm, ?_⟩
  simpa only [← hval] using hode

/-- Rotation symmetry of Painlevé IV (`eq:piv`): if `w` solves Painlevé IV with `(α, β)` at
`i z` and is differentiable near `i z`, then `z ↦ -i w(i z)` solves Painlevé IV with `(-α, β)`
at `z`. -/
theorem isPainleveIVAt_comp_I_mul {α β : ℂ} {w : ℂ → ℂ} {z : ℂ}
    (hw_diff : ∀ᶠ y in nhds (I * z), DifferentiableAt ℂ w y)
    (hpiv : IsPainleveIVAt α β w (I * z)) :
    IsPainleveIVAt (-α) β (fun u ↦ -I * w (I * u)) z := by
  rw [isPainleveIVAt_def] at hpiv ⊢
  rcases hpiv with ⟨hne, w', w'', hw', hw'', hode⟩
  have hI : I ^ 2 = -1 := Complex.I_sq
  have hcont_I : Continuous (fun u : ℂ ↦ I * u) := continuous_const.mul continuous_id
  have hdiff_u : ∀ᶠ u in nhds z, DifferentiableAt ℂ w (I * u) :=
    hcont_I.continuousAt.eventually hw_diff
  have hderiv_ev : deriv (fun x ↦ -I * w (I * x)) =ᶠ[nhds z] fun u ↦ deriv w (I * u) := by
    filter_upwards [hdiff_u] with u hdu
    have h1 := (hdu.hasDerivAt.comp u (hasDerivAt_const_mul_id I u)).const_mul (-I)
    have h2 : -I * (deriv w (I * u) * I) = deriv w (I * u) := by
      linear_combination -deriv w (I * u) * hI
    rw [h2] at h1
    exact h1.deriv
  have hW' : HasDerivAt (fun x ↦ -I * w (I * x)) w' z := by
    have h1 := (hw'.comp z (hasDerivAt_const_mul_id I z)).const_mul (-I)
    have h2 : -I * (w' * I) = w' := by linear_combination -w' * hI
    rw [h2] at h1
    exact h1
  have hW'' : HasDerivAt (deriv (fun x ↦ -I * w (I * x))) (w'' * I) z :=
    (hw''.comp z (hasDerivAt_const_mul_id I z)).congr_of_eventuallyEq hderiv_ev
  refine ⟨mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hne, w', w'' * I, hW', hW'', ?_⟩
  rw [hode]
  field_simp [hne, Complex.I_ne_zero]
  linear_combination
    (w' ^ 2 + 2 * β + I ^ 2 * (3 * w (I * z) ^ 4 + 4 * z ^ 2 * w (I * z) ^ 2)) * hI

/-- Repaired parabolic cylinder ratio solution of Painlevé IV (`eq:piv`): for every `ν : ℂ`,
`w(z) = -√2 D_{ν+1}(√2 z) / D_ν(√2 z)` solves Painlevé IV with `(α, β) = (-ν, -2 (ν + 1)²)`. -/
theorem parabolicCylinderD_ratio_isPainleveIVAt (ν : ℂ) {z : ℂ}
    (hν : parabolicCylinderD ν ((Real.sqrt 2 : ℂ) * z) ≠ 0)
    (hν1 : parabolicCylinderD (ν + 1) ((Real.sqrt 2 : ℂ) * z) ≠ 0) :
    IsPainleveIVAt (-ν) (-2 * (ν + 1) ^ 2)
      (fun u ↦ -(Real.sqrt 2 : ℂ) * parabolicCylinderD (ν + 1) ((Real.sqrt 2 : ℂ) * u) /
        parabolicCylinderD ν ((Real.sqrt 2 : ℂ) * u)) z := by
  let s : ℂ := (Real.sqrt 2 : ℂ)
  have hs2 : s ^ 2 = 2 := sqrt_two_sq
  have hs_ne : s ≠ 0 := by intro h0; rw [h0] at hs2; norm_num at hs2
  have hcont_s : Continuous (fun u : ℂ ↦ s * u) := continuous_const.mul continuous_id
  have hne_ev : ∀ᶠ u in nhds z, parabolicCylinderD ν (s * u) ≠ 0 :=
    hcont_s.continuousAt.eventually
      ((hasDerivAt_parabolicCylinderD ν (s * z)).continuousAt.eventually_ne hν)
  have hagree :
      (fun u ↦ s * deriv (parabolicCylinderD ν) (s * u) / parabolicCylinderD ν (s * u) -
        u) =ᶠ[nhds z]
        fun u ↦ -s * parabolicCylinderD (ν + 1) (s * u) / parabolicCylinderD ν (s * u) := by
    filter_upwards [hne_ev] with u hu
    rw [(hasDerivAt_parabolicCylinderD ν (s * u)).deriv]
    field_simp [hu]; linear_combination u * parabolicCylinderD ν (s * u) * hs2
  have h0 : s * deriv (parabolicCylinderD ν) (s * z) / parabolicCylinderD ν (s * z) - z =
      -s * parabolicCylinderD (ν + 1) (s * z) / parabolicCylinderD ν (s * z) :=
    hagree.self_of_nhds
  have hw_ne : s * deriv (parabolicCylinderD ν) (s * z) / parabolicCylinderD ν (s * z) - z ≠ 0 := by
    rw [h0]; exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hs_ne) hν1) hν
  exact isPainleveIVAt_congr_of_eventuallyEq (parabolicCylinder_riccati_neg
    (Eventually.of_forall fun y ↦ parabolicCylinderD_isParabolicCylinderAt ν y) hν hw_ne) hagree

/-- Rotated parabolic cylinder ratio solution of Painlevé IV (`eq:piv`): for every `ν : ℂ`,
`w₊(z) = i √2 D_{ν+1}(i √2 z) / D_ν(i √2 z)` solves Painlevé IV with
`(α, β) = (ν, -2 (ν + 1)²)`. -/
theorem parabolicCylinderD_ratio_plus_isPainleveIVAt (ν : ℂ) {z : ℂ}
    (hν : parabolicCylinderD ν (I * (Real.sqrt 2 : ℂ) * z) ≠ 0)
    (hν1 : parabolicCylinderD (ν + 1) (I * (Real.sqrt 2 : ℂ) * z) ≠ 0) :
    IsPainleveIVAt ν (-2 * (ν + 1) ^ 2)
      (fun u ↦ I * (Real.sqrt 2 : ℂ) * parabolicCylinderD (ν + 1) (I * (Real.sqrt 2 : ℂ) * u) /
        parabolicCylinderD ν (I * (Real.sqrt 2 : ℂ) * u)) z := by
  let s : ℂ := (Real.sqrt 2 : ℂ)
  have harg : ∀ u : ℂ, s * (I * u) = I * s * u := fun u ↦ by ring
  have hν' : parabolicCylinderD ν (s * (I * z)) ≠ 0 := by rwa [harg z]
  have hν1' : parabolicCylinderD (ν + 1) (s * (I * z)) ≠ 0 := by rwa [harg z]
  have hpiv := parabolicCylinderD_ratio_isPainleveIVAt ν hν' hν1'
  have hne_ev : ∀ᶠ y in nhds (I * z), parabolicCylinderD ν (s * y) ≠ 0 :=
    (continuous_const.mul continuous_id).continuousAt.eventually
      ((hasDerivAt_parabolicCylinderD ν (s * (I * z))).continuousAt.eventually_ne hν')
  have hdiff : ∀ᶠ y in nhds (I * z),
      DifferentiableAt ℂ (fun u ↦ -s * parabolicCylinderD (ν + 1) (s * u) /
        parabolicCylinderD ν (s * u)) y := by
    filter_upwards [hne_ev] with y hy
    exact ((((hasDerivAt_parabolicCylinderD (ν + 1) (s * y)).comp y
      (hasDerivAt_const_mul_id s y)).const_mul (-s)).div
      ((hasDerivAt_parabolicCylinderD ν (s * y)).comp y (hasDerivAt_const_mul_id s y))
      hy).differentiableAt
  have hrot := isPainleveIVAt_comp_I_mul hdiff hpiv
  have hfun : (fun u ↦ -I * (-s * parabolicCylinderD (ν + 1) (s * (I * u)) /
      parabolicCylinderD ν (s * (I * u)))) =
      fun u ↦ I * s * parabolicCylinderD (ν + 1) (I * s * u) /
        parabolicCylinderD ν (I * s * u) := by
    funext u; rw [harg u]; ring
  rw [neg_neg, hfun] at hrot
  exact hrot

private theorem parabolicCylinder_riccati_diff_eventually {ν a : ℂ} {u : ℂ → ℂ} {z : ℂ}
    (hu : ∀ᶠ ζ in nhds ((Real.sqrt 2 : ℂ) * z), IsParabolicCylinderAt ν u ζ)
    (hu_ne : u ((Real.sqrt 2 : ℂ) * z) ≠ 0) :
    ∀ᶠ y in nhds z,
      DifferentiableAt ℂ (fun x ↦ a * deriv u ((Real.sqrt 2 : ℂ) * x) /
        u ((Real.sqrt 2 : ℂ) * x) - x) y := by
  let s : ℂ := (Real.sqrt 2 : ℂ)
  have hu_cont : ContinuousAt u (s * z) := by
    have h0 := hu.self_of_nhds; rw [isParabolicCylinderAt_def] at h0
    rcases h0 with ⟨_, _, hu', _, _⟩; exact hu'.continuousAt
  have hcont_s : Continuous (fun y : ℂ ↦ s * y) := continuous_const.mul continuous_id
  filter_upwards [hcont_s.continuousAt.eventually hu,
    hcont_s.continuousAt.eventually (hu_cont.eventually_ne hu_ne)] with y huy hney
  have hsub := (((parabolicCylinder_logDeriv huy hney).comp y
    (hasDerivAt_const_mul_id s y)).const_mul a).sub (hasDerivAt_id y)
  have hfun : ((fun x ↦ a * ((fun t ↦ deriv u t / u t) ∘ HMul.hMul s) x) - id) =
      fun x ↦ a * deriv u (s * x) / u (s * x) - x := by
    funext x; simp only [Pi.sub_apply, Function.comp_apply, id_eq]; ring
  rw [hfun] at hsub; exact hsub.differentiableAt

/-- General complex-order parabolic-cylinder reduction to the Case 2 `F`-equation (`eq:F`) via
the negative Riccati branch: for any `ν : ℂ` and any local solution `u` of Weber's parabolic
cylinder ODE (`cylinder`) near `√2 c η` with `c = (1/2) (δ₁ + i δ₂)`, letting
`w(z) = √2 u'(√2 z) / u(√2 z) - z`, the function `y ↦ -2 (i δ₂ + δ₁) (w (c y))⁻¹` solves
`IsFEqnAt b (δ₃ (ν + 1) / 4) (-1 - b δ₁ δ₂ ν)` at `η`. -/
theorem parabolicCylinder_isFEqnAt {ν b δ₁ δ₂ δ₃ η : ℂ} {u : ℂ → ℂ}
    (hb : b ^ 2 = 1) (hδ₁ : δ₁ ^ 2 = 1) (hδ₂ : δ₂ ^ 2 = 1) (hδ₃ : δ₃ ^ 2 = 1)
    (hu : ∀ᶠ ζ in nhds ((Real.sqrt 2 : ℂ) * ((1 / 2 : ℂ) * (δ₁ + I * δ₂) * η)),
      IsParabolicCylinderAt ν u ζ)
    (hu_ne : u ((Real.sqrt 2 : ℂ) * ((1 / 2 : ℂ) * (δ₁ + I * δ₂) * η)) ≠ 0)
    (hw_ne : (Real.sqrt 2 : ℂ) *
      deriv u ((Real.sqrt 2 : ℂ) * ((1 / 2 : ℂ) * (δ₁ + I * δ₂) * η)) /
      u ((Real.sqrt 2 : ℂ) * ((1 / 2 : ℂ) * (δ₁ + I * δ₂) * η)) -
      (1 / 2 : ℂ) * (δ₁ + I * δ₂) * η ≠ 0) :
    IsFEqnAt b (δ₃ * (ν + 1) / 4) (-1 - b * δ₁ * δ₂ * ν)
      (fun y ↦ -2 * (I * δ₂ + δ₁) *
        ((Real.sqrt 2 : ℂ) *
          deriv u ((Real.sqrt 2 : ℂ) * ((1 / 2 : ℂ) * (δ₁ + I * δ₂) * y)) /
          u ((Real.sqrt 2 : ℂ) * ((1 / 2 : ℂ) * (δ₁ + I * δ₂) * y)) -
          (1 / 2 : ℂ) * (δ₁ + I * δ₂) * y)⁻¹) η := by
  let s : ℂ := (Real.sqrt 2 : ℂ); let c : ℂ := (1 / 2 : ℂ) * (I * δ₂ + δ₁)
  rw [show (1 / 2 : ℂ) * (δ₁ + I * δ₂) = c by dsimp only [c]; ring] at hu hu_ne hw_ne ⊢
  have hpiv := parabolicCylinder_riccati_neg hu hu_ne hw_ne
  have hα : b * (1 + (-1 - b * δ₁ * δ₂ * ν)) * δ₂ * δ₁ = -ν := by
    linear_combination -ν * δ₁ ^ 2 * δ₂ ^ 2 * hb - ν * δ₂ ^ 2 * hδ₁ - ν * hδ₂
  have hβ : -32 * (δ₃ * (ν + 1) / 4) ^ 2 = -2 * (ν + 1) ^ 2 := by
    linear_combination -2 * (ν + 1) ^ 2 * hδ₃
  rw [← hα, ← hβ] at hpiv
  exact isFEqnAt_of_isPainleveIVAt hδ₁ hδ₂
    (parabolicCylinder_riccati_diff_eventually (a := s) hu hu_ne) hpiv

/-- General complex-order parabolic-cylinder reduction to the Case 2 `F`-equation (`eq:F`) via
the positive Riccati branch: for any `ν : ℂ` and any local solution `u` of Weber's parabolic
cylinder ODE (`cylinder`) near `√2 c η` with `c = (1/2) (δ₁ + i δ₂)`, letting
`w₊(z) = -√2 u'(√2 z) / u(√2 z) - z`, the function `y ↦ -2 (i δ₂ + δ₁) (w₊ (c y))⁻¹` solves
`IsFEqnAt b (δ₃ ν / 4) (-1 - b δ₁ δ₂ (ν + 1))` at `η`. -/
theorem parabolicCylinder_pos_isFEqnAt {ν b δ₁ δ₂ δ₃ η : ℂ} {u : ℂ → ℂ}
    (hb : b ^ 2 = 1) (hδ₁ : δ₁ ^ 2 = 1) (hδ₂ : δ₂ ^ 2 = 1) (hδ₃ : δ₃ ^ 2 = 1)
    (hu : ∀ᶠ ζ in nhds ((Real.sqrt 2 : ℂ) * ((1 / 2 : ℂ) * (δ₁ + I * δ₂) * η)),
      IsParabolicCylinderAt ν u ζ)
    (hu_ne : u ((Real.sqrt 2 : ℂ) * ((1 / 2 : ℂ) * (δ₁ + I * δ₂) * η)) ≠ 0)
    (hw_ne : -(Real.sqrt 2 : ℂ) *
      deriv u ((Real.sqrt 2 : ℂ) * ((1 / 2 : ℂ) * (δ₁ + I * δ₂) * η)) /
      u ((Real.sqrt 2 : ℂ) * ((1 / 2 : ℂ) * (δ₁ + I * δ₂) * η)) -
      (1 / 2 : ℂ) * (δ₁ + I * δ₂) * η ≠ 0) :
    IsFEqnAt b (δ₃ * ν / 4) (-1 - b * δ₁ * δ₂ * (ν + 1))
      (fun y ↦ -2 * (I * δ₂ + δ₁) *
        (-(Real.sqrt 2 : ℂ) *
          deriv u ((Real.sqrt 2 : ℂ) * ((1 / 2 : ℂ) * (δ₁ + I * δ₂) * y)) /
          u ((Real.sqrt 2 : ℂ) * ((1 / 2 : ℂ) * (δ₁ + I * δ₂) * y)) -
          (1 / 2 : ℂ) * (δ₁ + I * δ₂) * y)⁻¹) η := by
  let s : ℂ := (Real.sqrt 2 : ℂ); let c : ℂ := (1 / 2 : ℂ) * (I * δ₂ + δ₁)
  rw [show (1 / 2 : ℂ) * (δ₁ + I * δ₂) = c by dsimp only [c]; ring] at hu hu_ne hw_ne ⊢
  have hpiv := parabolicCylinder_riccati_pos hu hu_ne hw_ne
  have hα : b * (1 + (-1 - b * δ₁ * δ₂ * (ν + 1))) * δ₂ * δ₁ = -(ν + 1) := by
    linear_combination
      -(ν + 1) * δ₁ ^ 2 * δ₂ ^ 2 * hb - (ν + 1) * δ₂ ^ 2 * hδ₁ - (ν + 1) * hδ₂
  have hβ : -32 * (δ₃ * ν / 4) ^ 2 = -2 * ν ^ 2 := by linear_combination -2 * ν ^ 2 * hδ₃
  rw [← hα, ← hβ] at hpiv
  exact isFEqnAt_of_isPainleveIVAt hδ₁ hδ₂
    (parabolicCylinder_riccati_diff_eventually (a := -s) hu hu_ne) hpiv

/-- Repaired parabolic cylinder solution of the Case 2 `F`-equation (`eq:F`): for any `ν : ℂ`,
`F₁(η) = √2 (δ₁ + i δ₂) D_ν(√2 z) / D_{ν+1}(√2 z)` where `z = (1/2) (δ₁ + i δ₂) η` solves
`IsFEqnAt` with `A = δ₃ (ν + 1) / 4` and `φ₀ = -1 - b δ₁ δ₂ ν`. -/
theorem parabolicCylinderD_isFEqnAt (ν : ℂ) {b δ₁ δ₂ δ₃ η : ℂ}
    (hb : b ^ 2 = 1) (hδ₁ : δ₁ ^ 2 = 1) (hδ₂ : δ₂ ^ 2 = 1) (hδ₃ : δ₃ ^ 2 = 1)
    (hν : parabolicCylinderD ν ((Real.sqrt 2 : ℂ) * ((1 / 2 : ℂ) * (δ₁ + I * δ₂) * η)) ≠ 0)
    (hν1 : parabolicCylinderD (ν + 1)
      ((Real.sqrt 2 : ℂ) * ((1 / 2 : ℂ) * (δ₁ + I * δ₂) * η)) ≠ 0) :
    IsFEqnAt b (δ₃ * (ν + 1) / 4) (-1 - b * δ₁ * δ₂ * ν)
      (fun u ↦ (Real.sqrt 2 : ℂ) * (δ₁ + I * δ₂) *
        parabolicCylinderD ν ((Real.sqrt 2 : ℂ) * ((1 / 2 : ℂ) * (δ₁ + I * δ₂) * u)) /
        parabolicCylinderD (ν + 1) ((Real.sqrt 2 : ℂ) * ((1 / 2 : ℂ) * (δ₁ + I * δ₂) * u)))
      η := by
  let s : ℂ := (Real.sqrt 2 : ℂ); have hs2 : s ^ 2 = 2 := sqrt_two_sq
  have hs_ne : s ≠ 0 := by intro h0; rw [h0] at hs2; norm_num at hs2
  let c : ℂ := (1 / 2 : ℂ) * (I * δ₂ + δ₁)
  rw [show (1 / 2 : ℂ) * (δ₁ + I * δ₂) = c by dsimp only [c]; ring] at hν hν1 ⊢
  let w : ℂ → ℂ := fun y ↦ -s * parabolicCylinderD (ν + 1) (s * y) / parabolicCylinderD ν (s * y)
  have hpiv := parabolicCylinderD_ratio_isPainleveIVAt ν hν hν1
  have hα : b * (1 + (-1 - b * δ₁ * δ₂ * ν)) * δ₂ * δ₁ = -ν := by
    linear_combination -ν * δ₁ ^ 2 * δ₂ ^ 2 * hb - ν * δ₂ ^ 2 * hδ₁ - ν * hδ₂
  have hβ : -32 * (δ₃ * (ν + 1) / 4) ^ 2 = -2 * (ν + 1) ^ 2 := by
    linear_combination -2 * (ν + 1) ^ 2 * hδ₃
  rw [← hα, ← hβ] at hpiv
  have hne_ev : ∀ᶠ y in nhds (c * η), parabolicCylinderD ν (s * y) ≠ 0 :=
    (continuous_const.mul continuous_id).continuousAt.eventually
      ((hasDerivAt_parabolicCylinderD ν (s * (c * η))).continuousAt.eventually_ne hν)
  have hw_diff : ∀ᶠ y in nhds (c * η), DifferentiableAt ℂ w y := by
    filter_upwards [hne_ev] with y hy
    exact ((((hasDerivAt_parabolicCylinderD (ν + 1) (s * y)).comp y
      (hasDerivAt_const_mul_id s y)).const_mul (-s)).div
      ((hasDerivAt_parabolicCylinderD ν (s * y)).comp y (hasDerivAt_const_mul_id s y))
      hy).differentiableAt
  have hF := isFEqnAt_of_isPainleveIVAt hδ₁ hδ₂ hw_diff hpiv
  have hfun : (fun u ↦ -2 * (I * δ₂ + δ₁) * (w (c * u))⁻¹) = fun u ↦ s * (δ₁ + I * δ₂) *
      parabolicCylinderD ν (s * (c * u)) / parabolicCylinderD (ν + 1) (s * (c * u)) := by
    funext u; dsimp only [w]; rw [inv_div]
    have h2s : (2 : ℂ) / s = s := by field_simp [hs_ne]; exact hs2.symm
    calc -2 * (I * δ₂ + δ₁) * (parabolicCylinderD ν (s * (c * u)) /
            (-s * parabolicCylinderD (ν + 1) (s * (c * u))))
        = (2 / s) * (δ₁ + I * δ₂) * parabolicCylinderD ν (s * (c * u)) /
            parabolicCylinderD (ν + 1) (s * (c * u)) := by field_simp [hs_ne]; ring
      _ = s * (δ₁ + I * δ₂) * parabolicCylinderD ν (s * (c * u)) /
            parabolicCylinderD (ν + 1) (s * (c * u)) := by rw [h2s]
  rwa [hfun] at hF

/-- Logarithmic-derivative representation of the repaired parabolic cylinder `F`-function:
for any `ν : ℂ` with `ν + 1 ≠ 0`, letting `g(u) = exp(z(u)² / 2) D_{ν+1}(√2 z(u))` with
`z(u) = (1/2) (δ₁ + i δ₂) u`, we have `F₁(η) = (2 / (ν + 1)) * (g'(η) / g(η))` whenever
`D_{ν+1}(√2 z(η)) ≠ 0`, avoiding branch cuts. -/
theorem parabolicCylinderD_fEqn_eq_logDeriv (ν : ℂ) (hν_succ : ν + 1 ≠ 0) (δ₁ δ₂ η : ℂ)
    (hν1 : parabolicCylinderD (ν + 1)
      ((Real.sqrt 2 : ℂ) * ((1 / 2 : ℂ) * (δ₁ + I * δ₂) * η)) ≠ 0) :
    let z : ℂ → ℂ := fun u ↦ (1 / 2 : ℂ) * (δ₁ + I * δ₂) * u
    let g : ℂ → ℂ := fun u ↦
      Complex.exp (z u ^ 2 / 2) * parabolicCylinderD (ν + 1) ((Real.sqrt 2 : ℂ) * z u)
    g η ≠ 0 ∧
      (Real.sqrt 2 : ℂ) * (δ₁ + I * δ₂) * parabolicCylinderD ν ((Real.sqrt 2 : ℂ) * z η) /
        parabolicCylinderD (ν + 1) ((Real.sqrt 2 : ℂ) * z η) =
      (2 / (ν + 1)) * (deriv g η / g η) := by
  intro z g
  let s : ℂ := (Real.sqrt 2 : ℂ); let c : ℂ := (1 / 2 : ℂ) * (δ₁ + I * δ₂)
  have hs2 : s ^ 2 = 2 := sqrt_two_sq
  have hz_d : HasDerivAt z c η := hasDerivAt_const_mul_id c η
  have hexp_d : HasDerivAt (fun u ↦ Complex.exp (z u ^ 2 / 2))
      (Complex.exp (z η ^ 2 / 2) * (z η * c)) η := by
    have harg : HasDerivAt (fun u ↦ z u ^ 2 / 2) (z η * c) η := by
      convert (hasDerivAt_fun_sq hz_d).div_const (2 : ℂ) using 1; ring
    exact harg.cexp
  have hD_d := (hasDerivAt_parabolicCylinderD_succ ν (s * z η)).comp η (hz_d.const_mul s)
  have hg_d : HasDerivAt g (Complex.exp (z η ^ 2 / 2) * (z η * c) *
      parabolicCylinderD (ν + 1) (s * z η) + Complex.exp (z η ^ 2 / 2) *
        ((-(s * z η / 2) * parabolicCylinderD (ν + 1) (s * z η) +
          (ν + 1) * parabolicCylinderD ν (s * z η)) * (s * c))) η :=
    hexp_d.fun_mul hD_d
  have hdg : deriv g η =
      (ν + 1) * s * c * Complex.exp (z η ^ 2 / 2) * parabolicCylinderD ν (s * z η) := by
    rw [hg_d.deriv]
    linear_combination -(1 / 2 : ℂ) * c * z η * Complex.exp (z η ^ 2 / 2) *
      parabolicCylinderD (ν + 1) (s * z η) * hs2
  have hexp_ne : Complex.exp (z η ^ 2 / 2) ≠ 0 := Complex.exp_ne_zero _
  refine ⟨mul_ne_zero hexp_ne hν1, ?_⟩
  rw [hdg]; dsimp only [g, s, c]; field_simp [hν_succ, hexp_ne]

/-- Source erratum counterexample (`NLSE.tex:281`, equation `Dnu`): the literal printed formula
`w(z) = (2 ν + 1) D_{ν+1}(√2 z) / (√2 D_ν(√2 z))` with `α = (ν - 1/2) δ`,
`β = -(1/2) (2 ν + 1)²` fails `IsPainleveIVAt` at `ν = 0`, `z = 1` for both `δ = 1` and
`δ = -1`. -/
theorem eq_Dnu_literal_counterexample {δ : ℂ} (hδ : δ ^ 2 = 1) :
    ¬ IsPainleveIVAt (((0 : ℂ) - 1 / 2) * δ) (-(1 / 2 : ℂ) * (2 * (0 : ℂ) + 1) ^ 2)
      (fun u ↦ (2 * (0 : ℂ) + 1) * parabolicCylinderD 1 ((Real.sqrt 2 : ℂ) * u) /
        ((Real.sqrt 2 : ℂ) * parabolicCylinderD 0 ((Real.sqrt 2 : ℂ) * u))) 1 := by
  let s : ℂ := (Real.sqrt 2 : ℂ); have hs2 : s ^ 2 = 2 := sqrt_two_sq
  have hs_ne : s ≠ 0 := by intro h0; rw [h0] at hs2; norm_num at hs2
  have hfun : (fun u : ℂ ↦ (2 * (0 : ℂ) + 1) * parabolicCylinderD 1 (s * u) /
      (s * parabolicCylinderD 0 (s * u))) = id := by
    funext u; simp only [parabolicCylinderD_one_order, parabolicCylinderD_zero_order, id_eq]
    field_simp [hs_ne, Complex.exp_ne_zero _]; ring
  rw [hfun]
  intro hpiv; rw [isPainleveIVAt_def] at hpiv; rcases hpiv with ⟨_, w', w'', hw', hw'', hode⟩
  have h1 : w' = 1 := hw'.unique (hasDerivAt_id (1 : ℂ))
  have h2 : w'' = 0 := by
    rw [show deriv (id : ℂ → ℂ) = fun _ ↦ 1 from funext fun u ↦ (hasDerivAt_id u).deriv] at hw''
    exact hw''.unique (hasDerivAt_const (1 : ℂ) (1 : ℂ))
  rw [h1, h2] at hode
  have hδ_val : δ = -15 / 2 := by norm_num at hode; linear_combination -hode
  rw [hδ_val] at hδ; norm_num at hδ

/-- Source erratum counterexample (`NLSE.tex:286-290`, equation `DF`): the literal printed
logarithmic derivative `F₁(η) = (4 δ / (2 ν + 1)) d/dη ln(D_{ν+1}(√2 δ (δ₁ + i δ₂) / 2 · η))`
with `A = δ₃ (2 ν + 1) / 8`, `φ₀ = (1/2) b δ δ₁ δ₂ (2 ν - 1) - 1` fails `IsFEqnAt` at
`ν = 0`, `δ = δ₁ = δ₂ = δ₃ = 1`, `b = -1`, `η = 1`. -/
theorem eq_DF_literal_counterexample :
    let g : ℂ → ℂ := fun u ↦ parabolicCylinderD 1 ((Real.sqrt 2 : ℂ) * ((1 : ℂ) + I) / 2 * u)
    ¬ IsFEqnAt (-1) (1 / 8) (-1 / 2) (fun u ↦ 4 * deriv g u / g u) 1 := by
  intro g hF
  let s : ℂ := (Real.sqrt 2 : ℂ); have hs2 : s ^ 2 = 2 := sqrt_two_sq
  let k : ℂ := s * ((1 : ℂ) + I) / 2
  have hk_sq : k ^ 2 = I := by
    have hI : I ^ 2 = -1 := Complex.I_sq
    dsimp only [k]; linear_combination (1 / 4 : ℂ) * (1 + I) ^ 2 * hs2 + (1 / 2 : ℂ) * hI
  have hk_ne : k ≠ 0 := by
    intro h0; rw [h0, zero_pow two_ne_zero] at hk_sq; exact Complex.I_ne_zero hk_sq.symm
  have hdg : ∀ u : ℂ, HasDerivAt g
      ((1 - k ^ 2 * u ^ 2 / 2) * k * Complex.exp (-((k * u) ^ 2 / 4))) u := fun u ↦ by
    have h1 := (hasDerivAt_parabolicCylinderD_succ 0 (k * u)).comp u (hasDerivAt_const_mul_id k u)
    refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by
      simp only [Function.comp_apply, zero_add]; rfl)).congr_deriv ?_
    rw [zero_add, parabolicCylinderD_one_order, parabolicCylinderD_zero_order]; ring
  have hF_ev : (fun u ↦ 4 * deriv g u / g u) =ᶠ[nhds (1 : ℂ)] fun u ↦ 4 / u - 2 * I * u := by
    filter_upwards [eventually_ne_nhds (one_ne_zero : (1 : ℂ) ≠ 0)] with u hu
    rw [(hdg u).deriv, show g u = k * u * Complex.exp (-((k * u) ^ 2 / 4)) from by
      dsimp only [g, k]; rw [parabolicCylinderD_one_order]]
    field_simp [hu, hk_ne, Complex.exp_ne_zero _]; rw [hk_sq]; ring
  rw [isFEqnAt_def] at hF; rcases hF with ⟨_, F₂, F₃, hF₂, hF₃, hode⟩
  have hF₁_val : 4 * deriv g 1 / g 1 = 4 - 2 * I := by simpa using hF_ev.self_of_nhds
  have hd_ref : ∀ {u : ℂ}, u ≠ 0 →
      HasDerivAt (fun x : ℂ ↦ 4 / x - 2 * I * x) (-4 / u ^ 2 - 2 * I) u := fun {u} hu ↦ by
    convert (((hasDerivAt_id' u).inv hu).const_mul (4 : ℂ)).fun_sub
      (hasDerivAt_const_mul_id (2 * I) u) using 1
    · funext x; simp only [Pi.inv_apply, div_eq_mul_inv]
    · field_simp [hu]
  have hF₂_val : F₂ = -4 - 2 * I := by
    simpa using (hF₂.congr_of_eventuallyEq hF_ev.symm).unique (hd_ref (one_ne_zero : (1 : ℂ) ≠ 0))
  have hderiv_ev : deriv (fun u ↦ 4 * deriv g u / g u) =ᶠ[nhds (1 : ℂ)]
      fun u ↦ -4 / u ^ 2 - 2 * I := by
    filter_upwards [hF_ev.deriv, eventually_ne_nhds (one_ne_zero : (1 : ℂ) ≠ 0)] with u hu hune
    rw [hu, (hd_ref hune).deriv]
  have hF₃_val : F₃ = 8 := by
    have hd2 := (((hasDerivAt_fun_pow_id 2 (1 : ℂ)).inv (by norm_num)).const_mul (-4 : ℂ)).sub_const
      (2 * I)
    have hfun : (fun x : ℂ ↦ -4 * (fun x : ℂ ↦ x ^ 2)⁻¹ x - 2 * I) =
        fun x ↦ -4 / x ^ 2 - 2 * I := by funext x; simp only [Pi.inv_apply, div_eq_mul_inv]
    rw [hfun] at hd2
    have hu := (hF₃.congr_of_eventuallyEq hderiv_ev.symm).unique hd2; norm_num at hu; exact hu
  rw [hF₁_val, hF₂_val, hF₃_val] at hode
  have hzero : (59 / 2 - 22 * I : ℂ) = 0 := by
    have hI2 : I ^ 2 = -1 := Complex.I_sq
    have hI3 : I ^ 3 = -I := by rw [pow_succ, hI2]; ring
    have hI4 : I ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hI2]; norm_num
    rw [← sub_eq_zero] at hode
    have h1 := hode.symm; ring_nf at h1; rw [hI2, hI3, hI4] at h1; linear_combination -h1
  have hre := congrArg Complex.re hzero; norm_num at hre

end Papers.arxiv_2602_04498

end
