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

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Case 1 Elliptic Solitons of the AKNS System

This module formalizes Section 2.1 of Man Jia, Xia-Zhi Hao, Ruo-Xia Yao, Fa-Ren Wang, and S. Y.
Lou, *Painlevé solitons of AKNS system and irrational algebraic solitons of NLS equations*
(`arXiv:2602.04498v3`, `NLSE.tex:155–169`), using standard Lean axioms only.

## Main declarations
- `Papers.«arxiv-2602.04498».ellipticQuartic`, `ellipticQuarticHalfDeriv`: right-hand side and
  half-derivative of the quartic elliptic reduction ODE (`eq:Hx`).
- `Papers.«arxiv-2602.04498».ellipticP`, `ellipticQ`, `ellipticPhi`, `ellipticPsi`, `ellipticF`:
  Case 1 elliptic soliton fields (`eq:f`, with repaired `ζ = A (F₁ - x₀ t)`, repaired `q` carrying
  `i (2 b λ - x₀) H + i x₀`, and repaired `f = (2 x₀ A tanh ζ + n) / (2 √(-b) m)`).
- `Papers.«arxiv-2602.04498».ellipticReduction_hasDerivAt_deriv`: second-order ODE obtained by
  differentiating (`eq:Hx`) away from stationary points.
- `Papers.«arxiv-2602.04498».ellipticSoliton_isAuxFieldAt`, `ellipticSoliton_f_tdyn`,
  `ellipticSoliton_isAKNSLaxPairAt`, `ellipticSoliton_isAKNSSolutionAt`,
  `ellipticSoliton_isAKNSSolutionAt_of_deriv_ne_zero`: verification of all AKNS, Lax pair, and
  auxiliary-field equations for Case 1 elliptic solitons.
- `Papers.«arxiv-2602.04498».eq_f_q_literal_counterexample` and
  `Papers.«arxiv-2602.04498».eq_f_zeta_and_f_literal_counterexample`: concrete counterexamples
  witnessing the literal typos in `eq:f` (`NLSE.tex:158, 162, 164`).
-/

public section

namespace Papers.arxiv_2602_04498

open Complex Filter Topology

/-! ### Part 1: Case 1 Elliptic Soliton Fields and Quartic Reduction ODE -/

/-- The quartic polynomial on the right-hand side of (`eq:Hx`). -/
def ellipticQuartic (b x₀ A c₁ lam phi₀ h : ℂ) : ℂ :=
  4 * A ^ 2 * h ^ 4 + c₁ * h ^ 3 +
    4 * (6 * b * x₀ * lam + I * b * phi₀ - 6 * lam ^ 2 - x₀ ^ 2) * h ^ 2 +
    8 * x₀ * (x₀ - 2 * b * lam) * h - 4 * x₀ ^ 2

/-- Half the derivative of `ellipticQuartic` with respect to `h`, giving `H''` along
non-constant solutions of (`eq:Hx`). -/
noncomputable def ellipticQuarticHalfDeriv (b x₀ A c₁ lam phi₀ h : ℂ) : ℂ :=
  8 * A ^ 2 * h ^ 3 + (3 / 2 : ℂ) * c₁ * h ^ 2 +
    4 * (6 * b * x₀ * lam + I * b * phi₀ - 6 * lam ^ 2 - x₀ ^ 2) * h +
    4 * x₀ * (x₀ - 2 * b * lam)

theorem ellipticQuartic_def (b x₀ A c₁ lam phi₀ h : ℂ) :
    ellipticQuartic b x₀ A c₁ lam phi₀ h =
      4 * A ^ 2 * h ^ 4 + c₁ * h ^ 3 +
        4 * (6 * b * x₀ * lam + I * b * phi₀ - 6 * lam ^ 2 - x₀ ^ 2) * h ^ 2 +
        8 * x₀ * (x₀ - 2 * b * lam) * h - 4 * x₀ ^ 2 := by rfl

theorem ellipticQuarticHalfDeriv_def (b x₀ A c₁ lam phi₀ h : ℂ) :
    ellipticQuarticHalfDeriv b x₀ A c₁ lam phi₀ h =
      8 * A ^ 2 * h ^ 3 + (3 / 2 : ℂ) * c₁ * h ^ 2 +
        4 * (6 * b * x₀ * lam + I * b * phi₀ - 6 * lam ^ 2 - x₀ ^ 2) * h +
        4 * x₀ * (x₀ - 2 * b * lam) := by rfl

/-- Case 1 elliptic soliton field `p(x, t)` (`eq:f`, with `ζ = A (F(ξ) - x₀ t)`). -/
noncomputable def ellipticP (b : ℂ) (x₀ : ℝ) (A lam phi₀ m : ℂ)
    (F K H : ℝ → ℂ) (x t : ℝ) : ℂ :=
  let ξ : ℝ := x + x₀ * t
  let ζ : ℂ := A * (F ξ - (x₀ : ℂ) * (t : ℂ))
  (A ^ 2 * (x₀ : ℂ)) / (m * H ξ) *
    ((1 / 2 : ℂ) * b * deriv H ξ - b * A * H ξ ^ 2 * Complex.tanh ζ +
      I * ((x₀ : ℂ) - 2 * b * lam) * H ξ - I * (x₀ : ℂ)) *
    Complex.exp (-phi₀ * (t : ℂ) - K ξ)

/-- Case 1 elliptic soliton field `q(x, t)` (`eq:f`, with repaired `* H` and
`ζ = A (F(ξ) - x₀ t)`). -/
noncomputable def ellipticQ (b : ℂ) (x₀ : ℝ) (A lam phi₀ m : ℂ)
    (F K H : ℝ → ℂ) (x t : ℝ) : ℂ :=
  let ξ : ℝ := x + x₀ * t
  let ζ : ℂ := A * (F ξ - (x₀ : ℂ) * (t : ℂ))
  (b * m) / ((x₀ : ℂ) * A ^ 2 * H ξ) *
    ((1 / 2 : ℂ) * b * deriv H ξ - A * b * H ξ ^ 2 * Complex.tanh ζ +
      I * (2 * b * lam - (x₀ : ℂ)) * H ξ + I * (x₀ : ℂ)) *
    Complex.exp (phi₀ * (t : ℂ) + K ξ)

/-- Case 1 elliptic soliton Lax eigenfunction `φ(x, t)` (`eq:f`, taking a smooth square-root
branch `sqH` of `H = F_ξ`). -/
noncomputable def ellipticPhi (x₀ : ℝ) (A phi₀ : ℂ) (F K sqH : ℝ → ℂ) (x t : ℝ) : ℂ :=
  let ξ : ℝ := x + x₀ * t
  let ζ : ℂ := A * (F ξ - (x₀ : ℂ) * (t : ℂ))
  sqH ξ * Complex.sech ζ * Complex.exp ((phi₀ * (t : ℂ) + K ξ) / 2)

/-- Case 1 elliptic soliton Lax eigenfunction `ψ(x, t)` (`eq:f`, using `√(-b) = i √b`). -/
noncomputable def ellipticPsi (sb : ℂ) (x₀ : ℝ) (A phi₀ m : ℂ)
    (F K sqH : ℝ → ℂ) (x t : ℝ) : ℂ :=
  let ξ : ℝ := x + x₀ * t
  let ζ : ℂ := A * (F ξ - (x₀ : ℂ) * (t : ℂ))
  ((x₀ : ℂ) * A ^ 2) / (m * (I * sb)) * sqH ξ * Complex.sech ζ *
    Complex.exp (-(phi₀ * (t : ℂ) + K ξ) / 2)

/-- Case 1 elliptic soliton auxiliary field `f(x, t)` (`eq:f`, with repaired `n` scaling and
`ζ = A (F(ξ) - x₀ t)`). -/
noncomputable def ellipticF (sb : ℂ) (x₀ : ℝ) (A m n : ℂ) (F : ℝ → ℂ) (x t : ℝ) : ℂ :=
  let ξ : ℝ := x + x₀ * t
  let ζ : ℂ := A * (F ξ - (x₀ : ℂ) * (t : ℂ))
  (2 * (x₀ : ℂ) * A * Complex.tanh ζ + n) / (2 * (I * sb) * m)

theorem ellipticP_def (b : ℂ) (x₀ : ℝ) (A lam phi₀ m : ℂ) (F K H : ℝ → ℂ) (x t : ℝ) :
    ellipticP b x₀ A lam phi₀ m F K H x t =
      (A ^ 2 * (x₀ : ℂ)) / (m * H (x + x₀ * t)) *
        ((1 / 2 : ℂ) * b * deriv H (x + x₀ * t) -
          b * A * H (x + x₀ * t) ^ 2 * Complex.tanh (A * (F (x + x₀ * t) - (x₀ : ℂ) * (t : ℂ))) +
          I * ((x₀ : ℂ) - 2 * b * lam) * H (x + x₀ * t) - I * (x₀ : ℂ)) *
        Complex.exp (-phi₀ * (t : ℂ) - K (x + x₀ * t)) := by rfl

theorem ellipticQ_def (b : ℂ) (x₀ : ℝ) (A lam phi₀ m : ℂ) (F K H : ℝ → ℂ) (x t : ℝ) :
    ellipticQ b x₀ A lam phi₀ m F K H x t =
      (b * m) / ((x₀ : ℂ) * A ^ 2 * H (x + x₀ * t)) *
        ((1 / 2 : ℂ) * b * deriv H (x + x₀ * t) -
          A * b * H (x + x₀ * t) ^ 2 * Complex.tanh (A * (F (x + x₀ * t) - (x₀ : ℂ) * (t : ℂ))) +
          I * (2 * b * lam - (x₀ : ℂ)) * H (x + x₀ * t) + I * (x₀ : ℂ)) *
        Complex.exp (phi₀ * (t : ℂ) + K (x + x₀ * t)) := by rfl

theorem ellipticPhi_def (x₀ : ℝ) (A phi₀ : ℂ) (F K sqH : ℝ → ℂ) (x t : ℝ) :
    ellipticPhi x₀ A phi₀ F K sqH x t =
      sqH (x + x₀ * t) * Complex.sech (A * (F (x + x₀ * t) - (x₀ : ℂ) * (t : ℂ))) *
        Complex.exp ((phi₀ * (t : ℂ) + K (x + x₀ * t)) / 2) := by rfl

theorem ellipticPsi_def (sb : ℂ) (x₀ : ℝ) (A phi₀ m : ℂ) (F K sqH : ℝ → ℂ) (x t : ℝ) :
    ellipticPsi sb x₀ A phi₀ m F K sqH x t =
      ((x₀ : ℂ) * A ^ 2) / (m * (I * sb)) *
        sqH (x + x₀ * t) * Complex.sech (A * (F (x + x₀ * t) - (x₀ : ℂ) * (t : ℂ))) *
        Complex.exp (-(phi₀ * (t : ℂ) + K (x + x₀ * t)) / 2) := by rfl

theorem ellipticF_def (sb : ℂ) (x₀ : ℝ) (A m n : ℂ) (F : ℝ → ℂ) (x t : ℝ) :
    ellipticF sb x₀ A m n F x t =
      (2 * (x₀ : ℂ) * A * Complex.tanh (A * (F (x + x₀ * t) - (x₀ : ℂ) * (t : ℂ))) + n) /
        (2 * (I * sb) * m) := by rfl

/-! ### Part 2: Derivative and Algebraic Verification Helpers -/

private theorem I_pow_three : (I : ℂ) ^ 3 = -I := by rw [pow_succ, Complex.I_sq]; ring

private theorem I_pow_four : (I : ℂ) ^ 4 = 1 := by
  rw [pow_succ, I_pow_three]
  calc -I * I = -(I ^ 2) := by ring
    _ = 1 := by rw [Complex.I_sq]; ring

private theorem exp_half_mul_neg_half (z : ℂ) :
    Complex.exp (z / 2) * Complex.exp (-z / 2) = 1 := by
  rw [← Complex.exp_add, show z / 2 + -z / 2 = 0 by ring, Complex.exp_zero]

private theorem exp_neg_half_eq_inv (z : ℂ) :
    Complex.exp (-z / 2) = (Complex.exp (z / 2))⁻¹ :=
  eq_inv_of_mul_eq_one_right (exp_half_mul_neg_half z)

private theorem exp_eq_half_sq (z : ℂ) : Complex.exp z = Complex.exp (z / 2) ^ 2 := by
  rw [sq, ← Complex.exp_add]; congr 1; ring

private theorem exp_neg_eq_inv_half_sq (z : ℂ) :
    Complex.exp (-z) = (Complex.exp (z / 2) ^ 2)⁻¹ := by
  rw [← exp_eq_half_sq z, Complex.exp_neg]

private theorem hasDerivAt_const_mul_ofReal (c : ℂ) (t : ℝ) :
    HasDerivAt (fun r : ℝ ↦ c * (r : ℂ)) c t := by
  simpa only [Complex.ofRealCLM_apply, ofReal_one, mul_one] using
    (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c

private theorem hasDerivAt_comp_complex {f : ℂ → ℂ} {g : ℝ → ℂ} {f' g' : ℂ} {x : ℝ}
    (hf : HasDerivAt f f' (g x)) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y ↦ f (g y)) (f' * g') x := by
  have h := (hf.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt x hg
  have heq : (ContinuousLinearMap.restrictScalars ℝ
      (ContinuousLinearMap.toSpanSingleton ℂ f')) g' = f' * g' := by
    change g' * f' = f' * g'; exact mul_comm g' f'
  simpa only [Function.comp_def, heq] using h

private theorem hasDerivAt_shift_x {g : ℝ → ℂ} {g' : ℂ} {x₀ x t : ℝ}
    (hg : HasDerivAt g g' (x + x₀ * t)) : HasDerivAt (fun y ↦ g (y + x₀ * t)) g' x := by
  simpa only [Function.comp_def, one_smul] using hg.scomp x ((hasDerivAt_id' x).add_const (x₀ * t))

private theorem hasDerivAt_shift_t {g : ℝ → ℂ} {g' : ℂ} {x₀ x t : ℝ}
    (hg : HasDerivAt g g' (x + x₀ * t)) :
    HasDerivAt (fun r ↦ g (x + x₀ * r)) ((x₀ : ℂ) * g') t := by
  have h1 : HasDerivAt (fun r : ℝ ↦ x + x₀ * r) x₀ t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul x₀).const_add x
  simpa only [Function.comp_def, real_smul] using hg.scomp t h1

private theorem hasDerivAt_zeta_x {F : ℝ → ℂ} {A : ℂ} {x₀ x t : ℝ} {h : ℂ}
    (hF : HasDerivAt F h (x + x₀ * t)) :
    HasDerivAt (fun y ↦ A * (F (y + x₀ * t) - (x₀ : ℂ) * (t : ℂ))) (A * h) x :=
  ((hasDerivAt_shift_x hF).sub_const ((x₀ : ℂ) * (t : ℂ))).const_mul A

private theorem hasDerivAt_zeta_t {F : ℝ → ℂ} {A : ℂ} {x₀ x t : ℝ} {h : ℂ}
    (hF : HasDerivAt F h (x + x₀ * t)) :
    HasDerivAt (fun r : ℝ ↦ A * (F (x + x₀ * r) - (x₀ : ℂ) * (r : ℂ)))
      (A * (x₀ : ℂ) * (h - 1)) t := by
  convert ((hasDerivAt_shift_t hF).fun_sub (hasDerivAt_const_mul_ofReal (x₀ : ℂ) t)).const_mul A
    using 1; ring

private theorem hasDerivAt_tanh_zeta_x {F : ℝ → ℂ} {A : ℂ} {x₀ x t : ℝ} {h : ℂ}
    (hF : HasDerivAt F h (x + x₀ * t))
    (hcosh : Complex.cosh (A * (F (x + x₀ * t) - (x₀ : ℂ) * (t : ℂ))) ≠ 0) :
    HasDerivAt (fun y ↦ Complex.tanh (A * (F (y + x₀ * t) - (x₀ : ℂ) * (t : ℂ))))
      (A * h * Complex.sech (A * (F (x + x₀ * t) - (x₀ : ℂ) * (t : ℂ))) ^ 2) x := by
  convert hasDerivAt_comp_complex (Complex.hasDerivAt_tanh hcosh) (hasDerivAt_zeta_x hF) using 1
  ring

private theorem hasDerivAt_tanh_zeta_t {F : ℝ → ℂ} {A : ℂ} {x₀ x t : ℝ} {h : ℂ}
    (hF : HasDerivAt F h (x + x₀ * t))
    (hcosh : Complex.cosh (A * (F (x + x₀ * t) - (x₀ : ℂ) * (t : ℂ))) ≠ 0) :
    HasDerivAt (fun r ↦ Complex.tanh (A * (F (x + x₀ * r) - (x₀ : ℂ) * (r : ℂ))))
      (A * (x₀ : ℂ) * (h - 1) *
        Complex.sech (A * (F (x + x₀ * t) - (x₀ : ℂ) * (t : ℂ))) ^ 2) t := by
  convert hasDerivAt_comp_complex (Complex.hasDerivAt_tanh hcosh) (hasDerivAt_zeta_t hF) using 1
  ring

private theorem hasDerivAt_sech_zeta_x {F : ℝ → ℂ} {A : ℂ} {x₀ x t : ℝ} {h : ℂ}
    (hF : HasDerivAt F h (x + x₀ * t))
    (hcosh : Complex.cosh (A * (F (x + x₀ * t) - (x₀ : ℂ) * (t : ℂ))) ≠ 0) :
    HasDerivAt (fun y ↦ Complex.sech (A * (F (y + x₀ * t) - (x₀ : ℂ) * (t : ℂ))))
      (-A * h * Complex.tanh (A * (F (x + x₀ * t) - (x₀ : ℂ) * (t : ℂ))) *
        Complex.sech (A * (F (x + x₀ * t) - (x₀ : ℂ) * (t : ℂ)))) x := by
  convert hasDerivAt_comp_complex (Complex.hasDerivAt_sech hcosh) (hasDerivAt_zeta_x hF) using 1
  ring

private theorem hasDerivAt_sech_zeta_t {F : ℝ → ℂ} {A : ℂ} {x₀ x t : ℝ} {h : ℂ}
    (hF : HasDerivAt F h (x + x₀ * t))
    (hcosh : Complex.cosh (A * (F (x + x₀ * t) - (x₀ : ℂ) * (t : ℂ))) ≠ 0) :
    HasDerivAt (fun r ↦ Complex.sech (A * (F (x + x₀ * r) - (x₀ : ℂ) * (r : ℂ))))
      (-A * (x₀ : ℂ) * (h - 1) * Complex.tanh (A * (F (x + x₀ * t) - (x₀ : ℂ) * (t : ℂ))) *
        Complex.sech (A * (F (x + x₀ * t) - (x₀ : ℂ) * (t : ℂ)))) t := by
  convert hasDerivAt_comp_complex (Complex.hasDerivAt_sech hcosh) (hasDerivAt_zeta_t hF) using 1
  ring

private theorem hasDerivAt_ellipticF_x {sb A m n : ℂ} {x₀ x t : ℝ} {F H : ℝ → ℂ}
    (hF : HasDerivAt F (H (x + x₀ * t)) (x + x₀ * t))
    (hcosh : Complex.cosh (A * (F (x + x₀ * t) - (x₀ : ℂ) * (t : ℂ))) ≠ 0) :
    HasDerivAt (fun y ↦ ellipticF sb x₀ A m n F y t)
      (2 * (x₀ : ℂ) * A * (A * H (x + x₀ * t) *
        Complex.sech (A * (F (x + x₀ * t) - (x₀ : ℂ) * (t : ℂ))) ^ 2) / (2 * (I * sb) * m)) x :=
  (((hasDerivAt_tanh_zeta_x hF hcosh).const_mul (2 * (x₀ : ℂ) * A)).add_const n).div_const
    (2 * (I * sb) * m)

private theorem hasDerivAt_ellipticF_t {sb A m n : ℂ} {x₀ x t : ℝ} {F H : ℝ → ℂ}
    (hF : HasDerivAt F (H (x + x₀ * t)) (x + x₀ * t))
    (hcosh : Complex.cosh (A * (F (x + x₀ * t) - (x₀ : ℂ) * (t : ℂ))) ≠ 0) :
    HasDerivAt (fun r ↦ ellipticF sb x₀ A m n F x r)
      (2 * (x₀ : ℂ) * A * (A * (x₀ : ℂ) * (H (x + x₀ * t) - 1) *
        Complex.sech (A * (F (x + x₀ * t) - (x₀ : ℂ) * (t : ℂ))) ^ 2) / (2 * (I * sb) * m)) t :=
  (((hasDerivAt_tanh_zeta_t hF hcosh).const_mul (2 * (x₀ : ℂ) * A)).add_const n).div_const
    (2 * (I * sb) * m)

/-- Differentiating the first-order quartic ODE (`eq:Hx`) on a neighborhood of `ξ` where
`deriv H ξ ≠ 0` yields the second-order ODE `H''(ξ) = ellipticQuarticHalfDeriv ... (H ξ)`. -/
theorem ellipticReduction_hasDerivAt_deriv {b x₀ A c₁ lam phi₀ : ℂ} {F K H : ℝ → ℂ} {ξ : ℝ}
    (hred : ∀ᶠ u in nhds ξ, IsEllipticReductionAt b x₀ A c₁ lam phi₀ F K H u)
    (hdiff : DifferentiableAt ℝ (deriv H) ξ) (hH' : deriv H ξ ≠ 0) :
    HasDerivAt (deriv H) (ellipticQuarticHalfDeriv b x₀ A c₁ lam phi₀ (H ξ)) ξ := by
  have hself := hred.self_of_nhds; rw [isEllipticReductionAt_def] at hself
  rcases hself with ⟨_, H0', _, _, hH0, _⟩
  have hH : HasDerivAt H (deriv H ξ) ξ := by rw [hH0.deriv]; exact hH0
  have hev : (fun u ↦ deriv H u ^ 2) =ᶠ[nhds ξ]
      (fun u ↦ ellipticQuartic b x₀ A c₁ lam phi₀ (H u)) := by
    filter_upwards [hred] with u hu
    rw [isEllipticReductionAt_def] at hu; rcases hu with ⟨_, H'u, _, _, hHu, hode⟩
    rw [hHu.deriv, ellipticQuartic_def]; exact hode
  have hL : HasDerivAt (fun u ↦ deriv H u ^ 2) (2 * deriv H ξ * deriv (deriv H) ξ) ξ := by
    convert hdiff.hasDerivAt.fun_pow 2 using 1; ring
  have hR : HasDerivAt (fun u ↦ ellipticQuartic b x₀ A c₁ lam phi₀ (H u))
      (2 * ellipticQuarticHalfDeriv b x₀ A c₁ lam phi₀ (H ξ) * deriv H ξ) ξ := by
    have h4 := (hH.fun_pow 4).const_mul (4 * A ^ 2)
    have h3 := (hH.fun_pow 3).const_mul c₁
    have h2 := (hH.fun_pow 2).const_mul
      (4 * (6 * b * x₀ * lam + I * b * phi₀ - 6 * lam ^ 2 - x₀ ^ 2))
    have h1 := hH.const_mul (8 * x₀ * (x₀ - 2 * b * lam))
    convert ((((h4.fun_add h3).fun_add h2).fun_add h1).sub_const (4 * x₀ ^ 2)) using 1
    · funext u; rfl
    · rw [ellipticQuarticHalfDeriv_def]; ring
  have heq_d := hL.unique (hR.congr_of_eventuallyEq hev)
  have hval : deriv (deriv H) ξ = ellipticQuarticHalfDeriv b x₀ A c₁ lam phi₀ (H ξ) :=
    mul_left_cancel₀ (mul_ne_zero two_ne_zero hH') (by linear_combination heq_d)
  rw [← hval]; exact hdiff.hasDerivAt

private theorem ellipticReduction_eventually_hasDerivAt_deriv {b x₀ A c₁ lam phi₀ : ℂ}
    {F K H : ℝ → ℂ} {ξ : ℝ}
    (hred : ∀ᶠ u in nhds ξ, IsEllipticReductionAt b x₀ A c₁ lam phi₀ F K H u)
    (hdiff : ∀ᶠ u in nhds ξ, DifferentiableAt ℝ (deriv H) u)
    (hH' : deriv H ξ ≠ 0) :
    ∀ᶠ u in nhds ξ, HasDerivAt (deriv H) (ellipticQuarticHalfDeriv b x₀ A c₁ lam phi₀ (H u)) u := by
  have hne : ∀ᶠ u in nhds ξ, deriv H u ≠ 0 := hdiff.self_of_nhds.continuousAt.eventually_ne hH'
  have hred_nhds : ∀ᶠ u in nhds ξ, ∀ᶠ v in nhds u,
      IsEllipticReductionAt b x₀ A c₁ lam phi₀ F K H v := eventually_eventually_nhds.mpr hred
  filter_upwards [hred_nhds, hdiff, hne] with u hru hdu hneu
  exact ellipticReduction_hasDerivAt_deriv hru hdu hneu

/-- Unified factor `u_σ` for `p` (`σ = -1`) and `q` (`σ = 1`). -/
private noncomputable def ellipticU (b sig x₀ A lam : ℂ) (H F : ℝ → ℂ) (x₀r x t : ℝ) : ℂ :=
  let ξ : ℝ := x + x₀r * t
  let T : ℂ := Complex.tanh (A * (F ξ - x₀ * (t : ℂ)))
  (1 / 2 : ℂ) * b * (deriv H ξ / H ξ) - b * A * H ξ * T +
    sig * I * (2 * b * lam - x₀) + sig * I * x₀ / H ξ

/-- Simplified `x`-derivative factor `w_σ` with `(u_σ * E_σ)_x = w_σ * E_σ`. -/
private noncomputable def ellipticW (b sig x₀ A c₁ lam : ℂ) (H F : ℝ → ℂ) (x₀r x t : ℝ) : ℂ :=
  let ξ : ℝ := x + x₀r * t
  let T : ℂ := Complex.tanh (A * (F ξ - x₀ * (t : ℂ)))
  b * A ^ 2 * H ξ ^ 2 * (1 + T ^ 2) + (1 / 4 : ℂ) * b * c₁ * H ξ - b * A * deriv H ξ * T +
    sig * (I * (b * lam - x₀) * (deriv H ξ / H ξ) -
      2 * I * A * (b * lam - x₀) * H ξ * T - 2 * I * A * x₀ * T) +
    2 * (lam - b * x₀) * (x₀ - 2 * b * lam) - 2 * x₀ * (lam - b * x₀) / H ξ

private theorem ellipticU_mul_H (b sig x₀ A lam : ℂ) (H F : ℝ → ℂ) (x₀r x t : ℝ)
    (hHne : H (x + x₀r * t) ≠ 0) :
    H (x + x₀r * t) * ellipticU b sig x₀ A lam H F x₀r x t =
      (1 / 2 : ℂ) * b * deriv H (x + x₀r * t) -
        b * A * H (x + x₀r * t) ^ 2 * Complex.tanh (A * (F (x + x₀r * t) - x₀ * (t : ℂ))) +
        sig * I * (2 * b * lam - x₀) * H (x + x₀r * t) + sig * I * x₀ := by
  rw [ellipticU]; field_simp [hHne]

private theorem ellipticW_mul_H (b sig x₀ A c₁ lam : ℂ) (H F : ℝ → ℂ) (x₀r x t : ℝ)
    (hHne : H (x + x₀r * t) ≠ 0) :
    H (x + x₀r * t) * ellipticW b sig x₀ A c₁ lam H F x₀r x t =
      b * A ^ 2 * H (x + x₀r * t) ^ 3 *
          (1 + Complex.tanh (A * (F (x + x₀r * t) - x₀ * (t : ℂ))) ^ 2) +
        (1 / 4 : ℂ) * b * c₁ * H (x + x₀r * t) ^ 2 -
        b * A * H (x + x₀r * t) * deriv H (x + x₀r * t) *
          Complex.tanh (A * (F (x + x₀r * t) - x₀ * (t : ℂ))) +
        sig * (I * (b * lam - x₀) * deriv H (x + x₀r * t) -
          2 * I * A * (b * lam - x₀) * H (x + x₀r * t) ^ 2 *
            Complex.tanh (A * (F (x + x₀r * t) - x₀ * (t : ℂ))) -
          2 * I * A * x₀ * H (x + x₀r * t) * Complex.tanh (A * (F (x + x₀r * t) - x₀ * (t : ℂ)))) +
        2 * (lam - b * x₀) * (x₀ - 2 * b * lam) * H (x + x₀r * t) - 2 * x₀ * (lam - b * x₀) := by
  rw [ellipticW]; field_simp [hHne]

private theorem ellipticP_eq_ellipticU (b : ℂ) (x₀ : ℝ) (A lam phi₀ m : ℂ)
    (F K H : ℝ → ℂ) (x t : ℝ) (hH : H (x + x₀ * t) ≠ 0) :
    ellipticP b x₀ A lam phi₀ m F K H x t =
      (A ^ 2 * (x₀ : ℂ) / m) *
        (ellipticU b (-1) (x₀ : ℂ) A lam H F x₀ x t *
          Complex.exp ((-1 : ℂ) * (phi₀ * (t : ℂ) + K (x + x₀ * t)))) := by
  rw [ellipticP_def, ellipticU]
  have hexp : -phi₀ * (t : ℂ) - K (x + x₀ * t) = (-1 : ℂ) * (phi₀ * (t : ℂ) + K (x + x₀ * t)) := by
    ring
  rw [hexp]; field_simp [hH]; ring

private theorem ellipticQ_eq_ellipticU (b : ℂ) (x₀ : ℝ) (A lam phi₀ m : ℂ)
    (F K H : ℝ → ℂ) (x t : ℝ) (hH : H (x + x₀ * t) ≠ 0) :
    ellipticQ b x₀ A lam phi₀ m F K H x t =
      (b * m / ((x₀ : ℂ) * A ^ 2)) *
        (ellipticU b 1 (x₀ : ℂ) A lam H F x₀ x t *
          Complex.exp ((1 : ℂ) * (phi₀ * (t : ℂ) + K (x + x₀ * t)))) := by
  rw [ellipticQ_def, ellipticU, one_mul]; field_simp [hH]

private theorem hasDerivAt_derivH_div_H {b x₀ A c₁ lam phi₀ : ℂ} {F K H : ℝ → ℂ} {ξ : ℝ}
    (hred : IsEllipticReductionAt b x₀ A c₁ lam phi₀ F K H ξ)
    (hH'' : HasDerivAt (deriv H) (ellipticQuarticHalfDeriv b x₀ A c₁ lam phi₀ (H ξ)) ξ) :
    HasDerivAt (fun u ↦ deriv H u / H u)
      (4 * A ^ 2 * H ξ ^ 2 + (1 / 2 : ℂ) * c₁ * H ξ -
        4 * x₀ * (x₀ - 2 * b * lam) / H ξ + 4 * x₀ ^ 2 / H ξ ^ 2) ξ := by
  rw [isEllipticReductionAt_def] at hred
  rcases hred with ⟨hHne, H', _, _, hH, hode⟩
  have hH'eq : deriv H ξ = H' := hH.deriv
  convert hH''.fun_div hH hHne using 1
  rw [ellipticQuarticHalfDeriv_def, hH'eq]
  field_simp [hHne]
  linear_combination 2 * hode

private theorem hasDerivAt_ellipticU_mul_exp_x {b sig A c₁ lam phi₀ : ℂ} {x₀ : ℝ}
    {F K H : ℝ → ℂ} {x t : ℝ}
    (hb : b ^ 2 = 1) (hsig : sig ^ 2 = 1)
    (hred : IsEllipticReductionAt b (x₀ : ℂ) A c₁ lam phi₀ F K H (x + x₀ * t))
    (hH'' : HasDerivAt (deriv H)
      (ellipticQuarticHalfDeriv b (x₀ : ℂ) A c₁ lam phi₀ (H (x + x₀ * t))) (x + x₀ * t))
    (hcosh : Complex.cosh (A * (F (x + x₀ * t) - (x₀ : ℂ) * (t : ℂ))) ≠ 0) :
    HasDerivAt
      (fun y ↦ ellipticU b sig (x₀ : ℂ) A lam H F x₀ y t *
        Complex.exp (sig * (phi₀ * (t : ℂ) + K (y + x₀ * t))))
      (ellipticW b sig (x₀ : ℂ) A c₁ lam H F x₀ x t *
        Complex.exp (sig * (phi₀ * (t : ℂ) + K (x + x₀ * t)))) x := by
  have hred' := hred
  rw [isEllipticReductionAt_def] at hred
  rcases hred with ⟨hHne, H', hF, hK, hH, _⟩
  have hH'eq : deriv H (x + x₀ * t) = H' := hH.deriv
  have hd1 := (hasDerivAt_shift_x (hasDerivAt_derivH_div_H hred' hH'')).const_mul ((1 / 2 : ℂ) * b)
  have hHx := hasDerivAt_shift_x hH
  have hTx := hasDerivAt_tanh_zeta_x hF hcosh
  have hd2 := (hHx.fun_mul hTx).const_mul (b * A)
  have hd3 := (hHx.fun_inv hHne).const_mul (sig * I * (x₀ : ℂ))
  have hUx : HasDerivAt (fun y ↦ ellipticU b sig (x₀ : ℂ) A lam H F x₀ y t)
      ((1 / 2 : ℂ) * b *
        (4 * A ^ 2 * H (x + x₀ * t) ^ 2 + (1 / 2 : ℂ) * c₁ * H (x + x₀ * t) -
          4 * (x₀ : ℂ) * ((x₀ : ℂ) - 2 * b * lam) / H (x + x₀ * t) +
          4 * (x₀ : ℂ) ^ 2 / H (x + x₀ * t) ^ 2) -
        b * A * (H' * Complex.tanh (A * (F (x + x₀ * t) - (x₀ : ℂ) * (t : ℂ))) +
          H (x + x₀ * t) * (A * H (x + x₀ * t) *
            Complex.sech (A * (F (x + x₀ * t) - (x₀ : ℂ) * (t : ℂ))) ^ 2)) +
        sig * I * (x₀ : ℂ) * (-H' / H (x + x₀ * t) ^ 2)) x := by
    convert ((hd1.fun_sub hd2).add_const (sig * I * (2 * b * lam - (x₀ : ℂ)))).fun_add hd3 using 1
    funext y; simp only [ellipticU, div_eq_mul_inv, mul_assoc]
  have hEx := (((hasDerivAt_shift_x hK).const_add (phi₀ * (t : ℂ))).const_mul sig).cexp
  convert hUx.fun_mul hEx using 1
  have hcs : Complex.sech (A * (F (x + x₀ * t) - (x₀ : ℂ) * (t : ℂ))) ^ 2 =
      1 - Complex.tanh (A * (F (x + x₀ * t) - (x₀ : ℂ) * (t : ℂ))) ^ 2 :=
    (Complex.one_sub_tanh_sq_eq_sech_sq hcosh).symm
  simp only [ellipticU, ellipticW, hH'eq, hcs]
  rcases sq_eq_one_iff.mp hb with rfl | rfl <;> rcases sq_eq_one_iff.mp hsig with rfl | rfl <;>
    · field_simp [hHne]; ring_nf; simp only [Complex.I_sq]; ring

private theorem hasDerivAt_ellipticU_mul_exp_t {b sig A c₁ lam phi₀ : ℂ} {x₀ : ℝ}
    {F K H : ℝ → ℂ} {x t : ℝ} (hb : b ^ 2 = 1) (hsig : sig ^ 2 = 1)
    (hred : IsEllipticReductionAt b (x₀ : ℂ) A c₁ lam phi₀ F K H (x + x₀ * t))
    (hH'' : HasDerivAt (deriv H)
      (ellipticQuarticHalfDeriv b (x₀ : ℂ) A c₁ lam phi₀ (H (x + x₀ * t))) (x + x₀ * t))
    (hcosh : Complex.cosh (A * (F (x + x₀ * t) - (x₀ : ℂ) * (t : ℂ))) ≠ 0) :
    HasDerivAt
      (fun r : ℝ ↦ ellipticU b sig (x₀ : ℂ) A lam H F x₀ x r *
        Complex.exp (sig * (phi₀ * (r : ℂ) + K (x + x₀ * r))))
      (((x₀ : ℂ) * ellipticW b sig (x₀ : ℂ) A c₁ lam H F x₀ x t +
        b * A ^ 2 * (x₀ : ℂ) * H (x + x₀ * t) *
          (1 - Complex.tanh (A * (F (x + x₀ * t) - (x₀ : ℂ) * (t : ℂ))) ^ 2) +
        sig * phi₀ * ellipticU b sig (x₀ : ℂ) A lam H F x₀ x t) *
        Complex.exp (sig * (phi₀ * (t : ℂ) + K (x + x₀ * t)))) t := by
  have hred' := hred; rw [isEllipticReductionAt_def] at hred
  rcases hred with ⟨hHne, H', hF, hK, hH, _⟩
  have hH'eq : deriv H (x + x₀ * t) = H' := hH.deriv
  have hd1 := (hasDerivAt_shift_t (hasDerivAt_derivH_div_H hred' hH'')).const_mul ((1 / 2 : ℂ) * b)
  have hHt := hasDerivAt_shift_t hH
  have hd2 := (hHt.fun_mul (hasDerivAt_tanh_zeta_t hF hcosh)).const_mul (b * A)
  have hd3 := (hHt.fun_inv hHne).const_mul (sig * I * (x₀ : ℂ))
  have hUt : HasDerivAt (fun r : ℝ ↦ ellipticU b sig (x₀ : ℂ) A lam H F x₀ x r)
      ((1 / 2 : ℂ) * b * ((x₀ : ℂ) *
        (4 * A ^ 2 * H (x + x₀ * t) ^ 2 + (1 / 2 : ℂ) * c₁ * H (x + x₀ * t) -
          4 * (x₀ : ℂ) * ((x₀ : ℂ) - 2 * b * lam) / H (x + x₀ * t) +
          4 * (x₀ : ℂ) ^ 2 / H (x + x₀ * t) ^ 2)) -
        b * A * ((x₀ : ℂ) * H' * Complex.tanh (A * (F (x + x₀ * t) - (x₀ : ℂ) * (t : ℂ))) +
          H (x + x₀ * t) * (A * (x₀ : ℂ) * (H (x + x₀ * t) - 1) *
            Complex.sech (A * (F (x + x₀ * t) - (x₀ : ℂ) * (t : ℂ))) ^ 2)) +
        sig * I * (x₀ : ℂ) * (-((x₀ : ℂ) * H') / H (x + x₀ * t) ^ 2)) t := by
    convert ((hd1.fun_sub hd2).add_const (sig * I * (2 * b * lam - (x₀ : ℂ)))).fun_add hd3 using 1
    funext r; simp only [ellipticU, div_eq_mul_inv, mul_assoc]
  have hEt := (((hasDerivAt_const_mul_ofReal phi₀ t).fun_add
    (hasDerivAt_shift_t hK)).const_mul sig).cexp
  convert hUt.fun_mul hEt using 1
  have hcs : Complex.sech (A * (F (x + x₀ * t) - (x₀ : ℂ) * (t : ℂ))) ^ 2 =
      1 - Complex.tanh (A * (F (x + x₀ * t) - (x₀ : ℂ) * (t : ℂ))) ^ 2 :=
    (Complex.one_sub_tanh_sq_eq_sech_sq hcosh).symm
  simp only [ellipticU, ellipticW, hH'eq, hcs]
  rcases sq_eq_one_iff.mp hb with rfl | rfl <;> rcases sq_eq_one_iff.mp hsig with rfl | rfl <;>
    · field_simp [hHne]; ring_nf; simp only [Complex.I_sq]; ring

private theorem hasDerivAt_ellipticP_x {b A c₁ lam phi₀ m : ℂ} {x₀ : ℝ} {F K H : ℝ → ℂ} {x t : ℝ}
    (hb : b ^ 2 = 1) (hred : IsEllipticReductionAt b (x₀ : ℂ) A c₁ lam phi₀ F K H (x + x₀ * t))
    (hH'' : HasDerivAt (deriv H)
      (ellipticQuarticHalfDeriv b (x₀ : ℂ) A c₁ lam phi₀ (H (x + x₀ * t))) (x + x₀ * t))
    (hcosh : Complex.cosh (A * (F (x + x₀ * t) - (x₀ : ℂ) * (t : ℂ))) ≠ 0) :
    HasDerivAt (fun y ↦ ellipticP b x₀ A lam phi₀ m F K H y t)
      ((A ^ 2 * (x₀ : ℂ) / m) * (ellipticW b (-1) (x₀ : ℂ) A c₁ lam H F x₀ x t *
        Complex.exp ((-1 : ℂ) * (phi₀ * (t : ℂ) + K (x + x₀ * t))))) x := by
  have h1 := (hasDerivAt_ellipticU_mul_exp_x (sig := -1) hb (by norm_num) hred hH''
    hcosh).const_mul (A ^ 2 * (x₀ : ℂ) / m)
  rw [isEllipticReductionAt_def] at hred; rcases hred with ⟨hHne, _, _, _, hH, _⟩
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [(hasDerivAt_shift_x hH).continuousAt.eventually_ne hHne] with y hy
  exact ellipticP_eq_ellipticU b x₀ A lam phi₀ m F K H y t hy

private theorem hasDerivAt_ellipticQ_x {b A c₁ lam phi₀ m : ℂ} {x₀ : ℝ} {F K H : ℝ → ℂ} {x t : ℝ}
    (hb : b ^ 2 = 1) (hred : IsEllipticReductionAt b (x₀ : ℂ) A c₁ lam phi₀ F K H (x + x₀ * t))
    (hH'' : HasDerivAt (deriv H)
      (ellipticQuarticHalfDeriv b (x₀ : ℂ) A c₁ lam phi₀ (H (x + x₀ * t))) (x + x₀ * t))
    (hcosh : Complex.cosh (A * (F (x + x₀ * t) - (x₀ : ℂ) * (t : ℂ))) ≠ 0) :
    HasDerivAt (fun y ↦ ellipticQ b x₀ A lam phi₀ m F K H y t)
      ((b * m / ((x₀ : ℂ) * A ^ 2)) * (ellipticW b 1 (x₀ : ℂ) A c₁ lam H F x₀ x t *
        Complex.exp ((1 : ℂ) * (phi₀ * (t : ℂ) + K (x + x₀ * t))))) x := by
  have h1 := (hasDerivAt_ellipticU_mul_exp_x (sig := 1) hb (by norm_num) hred hH''
    hcosh).const_mul (b * m / ((x₀ : ℂ) * A ^ 2))
  rw [isEllipticReductionAt_def] at hred; rcases hred with ⟨hHne, _, _, _, hH, _⟩
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [(hasDerivAt_shift_x hH).continuousAt.eventually_ne hHne] with y hy
  exact ellipticQ_eq_ellipticU b x₀ A lam phi₀ m F K H y t hy

private theorem hasDerivAt_ellipticP_t {b A c₁ lam phi₀ m : ℂ} {x₀ : ℝ} {F K H : ℝ → ℂ} {x t : ℝ}
    (hb : b ^ 2 = 1) (hred : IsEllipticReductionAt b (x₀ : ℂ) A c₁ lam phi₀ F K H (x + x₀ * t))
    (hH'' : HasDerivAt (deriv H)
      (ellipticQuarticHalfDeriv b (x₀ : ℂ) A c₁ lam phi₀ (H (x + x₀ * t))) (x + x₀ * t))
    (hcosh : Complex.cosh (A * (F (x + x₀ * t) - (x₀ : ℂ) * (t : ℂ))) ≠ 0) :
    HasDerivAt (fun r : ℝ ↦ ellipticP b x₀ A lam phi₀ m F K H x r)
      ((A ^ 2 * (x₀ : ℂ) / m) *
        (((x₀ : ℂ) * ellipticW b (-1) (x₀ : ℂ) A c₁ lam H F x₀ x t +
          b * A ^ 2 * (x₀ : ℂ) * H (x + x₀ * t) *
            (1 - Complex.tanh (A * (F (x + x₀ * t) - (x₀ : ℂ) * (t : ℂ))) ^ 2) +
          (-1 : ℂ) * phi₀ * ellipticU b (-1) (x₀ : ℂ) A lam H F x₀ x t) *
          Complex.exp ((-1 : ℂ) * (phi₀ * (t : ℂ) + K (x + x₀ * t))))) t := by
  have h1 := (hasDerivAt_ellipticU_mul_exp_t (sig := -1) hb (by norm_num) hred hH''
    hcosh).const_mul (A ^ 2 * (x₀ : ℂ) / m)
  rw [isEllipticReductionAt_def] at hred; rcases hred with ⟨hHne, _, _, _, hH, _⟩
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [(hasDerivAt_shift_t hH).continuousAt.eventually_ne hHne] with r hr
  exact ellipticP_eq_ellipticU b x₀ A lam phi₀ m F K H x r hr

private theorem hasDerivAt_ellipticQ_t {b A c₁ lam phi₀ m : ℂ} {x₀ : ℝ} {F K H : ℝ → ℂ} {x t : ℝ}
    (hb : b ^ 2 = 1) (hred : IsEllipticReductionAt b (x₀ : ℂ) A c₁ lam phi₀ F K H (x + x₀ * t))
    (hH'' : HasDerivAt (deriv H)
      (ellipticQuarticHalfDeriv b (x₀ : ℂ) A c₁ lam phi₀ (H (x + x₀ * t))) (x + x₀ * t))
    (hcosh : Complex.cosh (A * (F (x + x₀ * t) - (x₀ : ℂ) * (t : ℂ))) ≠ 0) :
    HasDerivAt (fun r : ℝ ↦ ellipticQ b x₀ A lam phi₀ m F K H x r)
      ((b * m / ((x₀ : ℂ) * A ^ 2)) *
        (((x₀ : ℂ) * ellipticW b 1 (x₀ : ℂ) A c₁ lam H F x₀ x t +
          b * A ^ 2 * (x₀ : ℂ) * H (x + x₀ * t) *
            (1 - Complex.tanh (A * (F (x + x₀ * t) - (x₀ : ℂ) * (t : ℂ))) ^ 2) +
          (1 : ℂ) * phi₀ * ellipticU b 1 (x₀ : ℂ) A lam H F x₀ x t) *
          Complex.exp ((1 : ℂ) * (phi₀ * (t : ℂ) + K (x + x₀ * t))))) t := by
  have h1 := (hasDerivAt_ellipticU_mul_exp_t (sig := 1) hb (by norm_num) hred hH''
    hcosh).const_mul (b * m / ((x₀ : ℂ) * A ^ 2))
  rw [isEllipticReductionAt_def] at hred; rcases hred with ⟨hHne, _, _, _, hH, _⟩
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [(hasDerivAt_shift_t hH).continuousAt.eventually_ne hHne] with r hr
  exact ellipticQ_eq_ellipticU b x₀ A lam phi₀ m F K H x r hr

/-- Pure polynomial identity behind the AKNS PDE verification for `u_σ * E_σ`. -/
private theorem akns_pde_poly_identity (b sig x₀ A c₁ lam phi₀ h H' τ : ℂ)
    (hb : b ^ 2 = 1) (hsig : sig ^ 2 = 1) :
    let Q2 := 8 * A ^ 2 * h ^ 3 + (3 / 2 : ℂ) * c₁ * h ^ 2 +
      4 * (6 * b * x₀ * lam + I * b * phi₀ - 6 * lam ^ 2 - x₀ ^ 2) * h +
      4 * x₀ * (x₀ - 2 * b * lam)
    let hu := (1 / 2 : ℂ) * b * H' - b * A * h ^ 2 * τ +
      sig * I * (2 * b * lam - x₀) * h + sig * I * x₀
    let hu_opp := (1 / 2 : ℂ) * b * H' - b * A * h ^ 2 * τ +
      (-sig) * I * (2 * b * lam - x₀) * h + (-sig) * I * x₀
    let hw := b * A ^ 2 * h ^ 3 * (1 + τ ^ 2) + (1 / 4 : ℂ) * b * c₁ * h ^ 2 -
      b * A * h * H' * τ +
      sig * (I * (b * lam - x₀) * H' - 2 * I * A * (b * lam - x₀) * h ^ 2 * τ -
        2 * I * A * x₀ * h * τ) +
      2 * (lam - b * x₀) * (x₀ - 2 * b * lam) * h - 2 * x₀ * (lam - b * x₀)
    let hK' := 2 * I * (lam - b * x₀) * h + 2 * I * b * x₀
    let h2wx :=
      b * A ^ 2 * h ^ 2 * (2 * h * H' * (1 + τ ^ 2) + h ^ 2 * (2 * τ * (A * h * (1 - τ ^ 2)))) +
        (1 / 4 : ℂ) * b * c₁ * h ^ 2 * H' -
        b * A * h ^ 2 * (Q2 * τ + H' * (A * h * (1 - τ ^ 2))) +
        sig * (I * (b * lam - x₀) *
            (4 * A ^ 2 * h ^ 4 + (1 / 2 : ℂ) * c₁ * h ^ 3 -
              4 * x₀ * (x₀ - 2 * b * lam) * h + 4 * x₀ ^ 2) -
          2 * I * A * (b * lam - x₀) * h ^ 2 * (H' * τ + h * (A * h * (1 - τ ^ 2))) -
          2 * I * A * x₀ * h ^ 2 * (A * h * (1 - τ ^ 2))) +
        2 * x₀ * (lam - b * x₀) * H'
    let R_sig := -b * A * h ^ 2 * τ + sig * I * (2 * b * lam - x₀) * h + sig * I * x₀
    let R_opp := -b * A * h ^ 2 * τ - sig * I * (2 * b * lam - x₀) * h - sig * I * x₀
    let P_rem := H' ^ 2 - (4 * A ^ 2 * h ^ 4 + c₁ * h ^ 3 +
      4 * (6 * b * x₀ * lam + I * b * phi₀ - 6 * lam ^ 2 - x₀ ^ 2) * h ^ 2 +
      8 * x₀ * (x₀ - 2 * b * lam) * h - 4 * x₀ ^ 2)
    h ^ 2 * x₀ * hw + b * A ^ 2 * x₀ * h ^ 4 * (1 - τ ^ 2) + h ^ 2 * sig * phi₀ * hu -
      sig * (1 / 2 : ℂ) * b * I * (h * h2wx + sig * h * hK' * hw) +
      sig * I * b * hu ^ 2 * hu_opp =
      sig * I * ((1 / 8 : ℂ) * H' + (1 / 4 : ℂ) * b * (2 * R_sig + R_opp)) * P_rem := by
  intro Q2 hu hu_opp hw hK' h2wx R_sig R_opp P_rem
  rcases sq_eq_one_iff.mp hb with rfl | rfl <;> rcases sq_eq_one_iff.mp hsig with rfl | rfl <;>
    · dsimp only [Q2, hu, hu_opp, hw, hK', h2wx, R_sig, R_opp, P_rem]
      ring_nf
      simp only [Complex.I_sq, I_pow_three, I_pow_four]
      ring

private theorem hasDerivAt_ellipticW_mul_exp_x {b sig A c₁ lam phi₀ : ℂ} {x₀ : ℝ}
    {F K H : ℝ → ℂ} {x t : ℝ}
    (hb : b ^ 2 = 1) (hsig : sig ^ 2 = 1)
    (hred : IsEllipticReductionAt b (x₀ : ℂ) A c₁ lam phi₀ F K H (x + x₀ * t))
    (hH'' : HasDerivAt (deriv H)
      (ellipticQuarticHalfDeriv b (x₀ : ℂ) A c₁ lam phi₀ (H (x + x₀ * t))) (x + x₀ * t))
    (hcosh : Complex.cosh (A * (F (x + x₀ * t) - (x₀ : ℂ) * (t : ℂ))) ≠ 0) :
    let ξ : ℝ := x + x₀ * t
    let T : ℂ := Complex.tanh (A * (F ξ - (x₀ : ℂ) * (t : ℂ)))
    let u := ellipticU b sig (x₀ : ℂ) A lam H F x₀ x t
    let u_opp := ellipticU b (-sig) (x₀ : ℂ) A lam H F x₀ x t
    let w := ellipticW b sig (x₀ : ℂ) A c₁ lam H F x₀ x t
    let E := Complex.exp (sig * (phi₀ * (t : ℂ) + K ξ))
    ∃ vxx : ℂ,
      HasDerivAt
        (fun y ↦ ellipticW b sig (x₀ : ℂ) A c₁ lam H F x₀ y t *
          Complex.exp (sig * (phi₀ * (t : ℂ) + K (y + x₀ * t))))
        (vxx * E) x ∧
      ((x₀ : ℂ) * w + b * A ^ 2 * (x₀ : ℂ) * H ξ * (1 - T ^ 2) + sig * phi₀ * u) -
        sig * (1 / 2 : ℂ) * b * I * vxx + sig * I * b * u ^ 2 * u_opp = 0 := by
  intro ξ T u u_opp w E
  have hred' := hred
  rw [isEllipticReductionAt_def] at hred
  rcases hred with ⟨hHne, H', hF, hK, hH, hode⟩
  have hH'eq : deriv H (x + x₀ * t) = H' := hH.deriv
  have hHx := hasDerivAt_shift_x hH
  have hH'x := hasDerivAt_shift_x hH''
  have hTx := hasDerivAt_tanh_zeta_x hF hcosh
  have hdH := hasDerivAt_shift_x (hasDerivAt_derivH_div_H hred' hH'')
  have hcs : Complex.sech (A * (F ξ - (x₀ : ℂ) * (t : ℂ))) ^ 2 = 1 - T ^ 2 :=
    (Complex.one_sub_tanh_sq_eq_sech_sq hcosh).symm
  have ht1 : HasDerivAt
      (fun y ↦ b * A ^ 2 * H (y + x₀ * t) ^ 2 *
        (1 + Complex.tanh (A * (F (y + x₀ * t) - (x₀ : ℂ) * (t : ℂ))) ^ 2))
      (b * A ^ 2 * (2 * H ξ * H' * (1 + T ^ 2) +
        H ξ ^ 2 * (2 * T * (A * H ξ * (1 - T ^ 2))))) x := by
    convert ((hHx.fun_pow 2).const_mul (b * A ^ 2)).fun_mul ((hTx.fun_pow 2).const_add 1) using 1
    rw [hcs]; ring
  have ht2 := hHx.const_mul ((1 / 4 : ℂ) * b * c₁)
  have ht3 : HasDerivAt
      (fun y ↦ b * A * deriv H (y + x₀ * t) *
        Complex.tanh (A * (F (y + x₀ * t) - (x₀ : ℂ) * (t : ℂ))))
      (b * A * (ellipticQuarticHalfDeriv b (x₀ : ℂ) A c₁ lam phi₀ (H ξ) * T +
        H' * (A * H ξ * (1 - T ^ 2)))) x := by
    convert (hH'x.const_mul (b * A)).fun_mul hTx using 1
    dsimp only [ξ]; rw [hH'eq, hcs]; ring
  have ht4 : HasDerivAt
      (fun y ↦ sig * (I * (b * lam - (x₀ : ℂ)) * (deriv H (y + x₀ * t) / H (y + x₀ * t)) -
        2 * I * A * (b * lam - (x₀ : ℂ)) * H (y + x₀ * t) *
          Complex.tanh (A * (F (y + x₀ * t) - (x₀ : ℂ) * (t : ℂ))) -
        2 * I * A * (x₀ : ℂ) * Complex.tanh (A * (F (y + x₀ * t) - (x₀ : ℂ) * (t : ℂ)))))
      (sig * (I * (b * lam - (x₀ : ℂ)) *
          (4 * A ^ 2 * H ξ ^ 2 + (1 / 2 : ℂ) * c₁ * H ξ -
            4 * (x₀ : ℂ) * ((x₀ : ℂ) - 2 * b * lam) / H ξ + 4 * (x₀ : ℂ) ^ 2 / H ξ ^ 2) -
        2 * I * A * (b * lam - (x₀ : ℂ)) * (H' * T + H ξ * (A * H ξ * (1 - T ^ 2))) -
        2 * I * A * (x₀ : ℂ) * (A * H ξ * (1 - T ^ 2)))) x := by
    have ha := hdH.const_mul (I * (b * lam - (x₀ : ℂ)))
    have hb1 := (hHx.const_mul (2 * I * A * (b * lam - (x₀ : ℂ)))).fun_mul hTx
    have hc := hTx.const_mul (2 * I * A * (x₀ : ℂ))
    convert ((ha.fun_sub hb1).fun_sub hc).const_mul sig using 1
    rw [hcs]; ring
  have ht5 : HasDerivAt (fun y ↦ 2 * (x₀ : ℂ) * (lam - b * (x₀ : ℂ)) / H (y + x₀ * t))
      (2 * (x₀ : ℂ) * (lam - b * (x₀ : ℂ)) * (-H' / H ξ ^ 2)) x := by
    convert (hHx.fun_inv hHne).const_mul (2 * (x₀ : ℂ) * (lam - b * (x₀ : ℂ))) using 1
    funext y; exact div_eq_mul_inv _ _
  let wx : ℂ :=
    b * A ^ 2 * (2 * H ξ * H' * (1 + T ^ 2) + H ξ ^ 2 * (2 * T * (A * H ξ * (1 - T ^ 2)))) +
      (1 / 4 : ℂ) * b * c₁ * H' -
      b * A * (ellipticQuarticHalfDeriv b (x₀ : ℂ) A c₁ lam phi₀ (H ξ) * T +
        H' * (A * H ξ * (1 - T ^ 2))) +
      sig * (I * (b * lam - (x₀ : ℂ)) *
          (4 * A ^ 2 * H ξ ^ 2 + (1 / 2 : ℂ) * c₁ * H ξ -
            4 * (x₀ : ℂ) * ((x₀ : ℂ) - 2 * b * lam) / H ξ + 4 * (x₀ : ℂ) ^ 2 / H ξ ^ 2) -
        2 * I * A * (b * lam - (x₀ : ℂ)) * (H' * T + H ξ * (A * H ξ * (1 - T ^ 2))) -
        2 * I * A * (x₀ : ℂ) * (A * H ξ * (1 - T ^ 2))) +
      2 * (x₀ : ℂ) * (lam - b * (x₀ : ℂ)) * (H' / H ξ ^ 2)
  have hWx : HasDerivAt (fun y ↦ ellipticW b sig (x₀ : ℂ) A c₁ lam H F x₀ y t) wx x := by
    convert ((((ht1.fun_add ht2).fun_sub ht3).fun_add ht4).add_const
      (2 * (lam - b * (x₀ : ℂ)) * ((x₀ : ℂ) - 2 * b * lam))).fun_sub ht5 using 1
    · funext y; rfl
    · dsimp only [wx]; ring
  have hEx := (((hasDerivAt_shift_x hK).const_add (phi₀ * (t : ℂ))).const_mul sig).cexp
  let K' : ℂ := 2 * I * (lam - b * (x₀ : ℂ)) + 2 * I * b * (x₀ : ℂ) / H ξ
  refine ⟨wx + sig * K' * w, ?_, ?_⟩
  · convert hWx.fun_mul hEx using 1; ring
  · have hpoly := akns_pde_poly_identity b sig (x₀ : ℂ) A c₁ lam phi₀ (H ξ) H' T hb hsig
    dsimp only at hpoly
    have hP0 : H' ^ 2 - (4 * A ^ 2 * H ξ ^ 4 + c₁ * H ξ ^ 3 +
        4 * (6 * b * (x₀ : ℂ) * lam + I * b * phi₀ - 6 * lam ^ 2 - (x₀ : ℂ) ^ 2) * H ξ ^ 2 +
        8 * (x₀ : ℂ) * ((x₀ : ℂ) - 2 * b * lam) * H ξ - 4 * (x₀ : ℂ) ^ 2) = 0 :=
      sub_eq_zero.mpr hode
    rw [hP0, mul_zero] at hpoly
    have hhu := ellipticU_mul_H b sig (x₀ : ℂ) A lam H F x₀ x t hHne
    have hhu_opp := ellipticU_mul_H b (-sig) (x₀ : ℂ) A lam H F x₀ x t hHne
    have hhw := ellipticW_mul_H b sig (x₀ : ℂ) A c₁ lam H F x₀ x t hHne
    rw [hH'eq] at hhu hhu_opp hhw
    have hhK' : H (x + x₀ * t) * K' =
        2 * I * (lam - b * (x₀ : ℂ)) * H (x + x₀ * t) + 2 * I * b * (x₀ : ℂ) := by
      dsimp only [K', ξ]; field_simp [hHne]
    have hh2wx : H (x + x₀ * t) ^ 2 * wx =
        b * A ^ 2 * H (x + x₀ * t) ^ 2 * (2 * H (x + x₀ * t) * H' * (1 + T ^ 2) +
          H (x + x₀ * t) ^ 2 * (2 * T * (A * H (x + x₀ * t) * (1 - T ^ 2)))) +
        (1 / 4 : ℂ) * b * c₁ * H (x + x₀ * t) ^ 2 * H' -
        b * A * H (x + x₀ * t) ^ 2 * ((8 * A ^ 2 * H (x + x₀ * t) ^ 3 +
          (3 / 2 : ℂ) * c₁ * H (x + x₀ * t) ^ 2 +
          4 * (6 * b * (x₀ : ℂ) * lam + I * b * phi₀ - 6 * lam ^ 2 - (x₀ : ℂ) ^ 2) *
            H (x + x₀ * t) +
          4 * (x₀ : ℂ) * ((x₀ : ℂ) - 2 * b * lam)) * T +
          H' * (A * H (x + x₀ * t) * (1 - T ^ 2))) +
        sig * (I * (b * lam - (x₀ : ℂ)) *
            (4 * A ^ 2 * H (x + x₀ * t) ^ 4 + (1 / 2 : ℂ) * c₁ * H (x + x₀ * t) ^ 3 -
              4 * (x₀ : ℂ) * ((x₀ : ℂ) - 2 * b * lam) * H (x + x₀ * t) + 4 * (x₀ : ℂ) ^ 2) -
          2 * I * A * (b * lam - (x₀ : ℂ)) * H (x + x₀ * t) ^ 2 *
            (H' * T + H (x + x₀ * t) * (A * H (x + x₀ * t) * (1 - T ^ 2))) -
          2 * I * A * (x₀ : ℂ) * H (x + x₀ * t) ^ 2 *
            (A * H (x + x₀ * t) * (1 - T ^ 2))) +
        2 * (x₀ : ℂ) * (lam - b * (x₀ : ℂ)) * H' := by
      dsimp only [wx, ξ]; rw [ellipticQuarticHalfDeriv_def]; field_simp [hHne]
    have hkey : H (x + x₀ * t) ^ 3 * (((x₀ : ℂ) * w + b * A ^ 2 * (x₀ : ℂ) * H ξ * (1 - T ^ 2) +
        sig * phi₀ * u) - sig * (1 / 2 : ℂ) * b * I * (wx + sig * K' * w) +
        sig * I * b * u ^ 2 * u_opp) = 0 := by
      calc H (x + x₀ * t) ^ 3 * _
          = H (x + x₀ * t) ^ 2 * (x₀ : ℂ) * (H (x + x₀ * t) * w) +
            b * A ^ 2 * (x₀ : ℂ) * H (x + x₀ * t) ^ 4 * (1 - T ^ 2) +
            H (x + x₀ * t) ^ 2 * sig * phi₀ * (H (x + x₀ * t) * u) -
            sig * (1 / 2 : ℂ) * b * I * (H (x + x₀ * t) * (H (x + x₀ * t) ^ 2 * wx) +
              sig * H (x + x₀ * t) * (H (x + x₀ * t) * K') * (H (x + x₀ * t) * w)) +
            sig * I * b * (H (x + x₀ * t) * u) ^ 2 * (H (x + x₀ * t) * u_opp) := by
              dsimp only [ξ]; ring
        _ = 0 := by
              dsimp only [u, u_opp, w]
              rw [hhu, hhu_opp, hhw, hhK', hh2wx]
              exact hpoly
    exact (mul_eq_zero.mp hkey).resolve_left (pow_ne_zero 3 hHne)

/-- Unified polynomial identity behind both temporal Lax equations (`sig = 1` for `φ_t`,
`sig = -1` for `ψ_t`). -/
private theorem lat_poly_identity (b sig x₀ A c₁ lam phi₀ h H' τ : ℂ)
    (hb : b ^ 2 = 1) (hsig : sig ^ 2 = 1) :
    let hu_m := (1 / 2 : ℂ) * b * H' - b * A * h ^ 2 * τ +
      (-1 : ℂ) * I * (2 * b * lam - x₀) * h + (-1 : ℂ) * I * x₀
    let hu_p := (1 / 2 : ℂ) * b * H' - b * A * h ^ 2 * τ +
      (1 : ℂ) * I * (2 * b * lam - x₀) * h + (1 : ℂ) * I * x₀
    let hu_s := (1 / 2 : ℂ) * b * H' - b * A * h ^ 2 * τ +
      sig * I * (2 * b * lam - x₀) * h + sig * I * x₀
    let hw_s := b * A ^ 2 * h ^ 3 * (1 + τ ^ 2) + (1 / 4 : ℂ) * b * c₁ * h ^ 2 -
      b * A * h * H' * τ +
      sig * (I * (b * lam - x₀) * H' - 2 * I * A * (b * lam - x₀) * h ^ 2 * τ -
        2 * I * A * x₀ * h * τ) +
      2 * (lam - b * x₀) * (x₀ - 2 * b * lam) * h - 2 * x₀ * (lam - b * x₀)
    let hK' := 2 * I * (lam - b * x₀) * h + 2 * I * b * x₀
    let P_rem := H' ^ 2 - (4 * A ^ 2 * h ^ 4 + c₁ * h ^ 3 +
      4 * (6 * b * x₀ * lam + I * b * phi₀ - 6 * lam ^ 2 - x₀ ^ 2) * h ^ 2 +
      8 * x₀ * (x₀ - 2 * b * lam) * h - 4 * x₀ ^ 2)
    h * x₀ * H' / 2 - A * x₀ * h ^ 2 * (h - 1) * τ + sig * (phi₀ * h ^ 2 + x₀ * h * hK') / 2 -
      (-sig * (1 / 2 : ℂ) * I * (2 * b * lam ^ 2 * h ^ 2 + b * hu_m * hu_p) +
        sig * (1 / 2 : ℂ) * I * (h * hw_s - sig * 2 * I * lam * h * hu_s)) =
      sig * (1 / 8 : ℂ) * b * I * P_rem := by
  intro hu_m hu_p hu_s hw_s hK' P_rem
  rcases sq_eq_one_iff.mp hb with rfl | rfl <;> rcases sq_eq_one_iff.mp hsig with rfl | rfl <;>
    · dsimp only [hu_m, hu_p, hu_s, hw_s, hK', P_rem]
      ring_nf
      simp only [Complex.I_sq, I_pow_three]
      ring

/-! ### Part 3: Main Verification Theorems (Aux Field, Lax Pair, AKNS) -/

/-- Case 1 elliptic soliton fields satisfy the auxiliary field equations (`eq:fx`–`eq:ft`). -/
theorem ellipticSoliton_isAuxFieldAt {b sb A lam phi₀ m n : ℂ} {x₀ : ℝ}
    {F K H sqH : ℝ → ℂ} {x t : ℝ}
    (hb : b ^ 2 = 1) (hsb : sb ^ 2 = b)
    (hx₀ : (x₀ : ℂ) ≠ 0) (hA : A ≠ 0) (hm : m ≠ 0)
    (hHne : H (x + x₀ * t) ≠ 0)
    (hsqH : sqH (x + x₀ * t) ^ 2 = H (x + x₀ * t))
    (hF : HasDerivAt F (H (x + x₀ * t)) (x + x₀ * t))
    (hcosh : Complex.cosh (A * (F (x + x₀ * t) - (x₀ : ℂ) * (t : ℂ))) ≠ 0) :
    IsAuxFieldAt b sb lam
      (ellipticP b x₀ A lam phi₀ m F K H)
      (ellipticQ b x₀ A lam phi₀ m F K H)
      (ellipticPhi x₀ A phi₀ F K sqH)
      (ellipticPsi sb x₀ A phi₀ m F K sqH)
      (ellipticF sb x₀ A m n F) x t := by
  have hsbne : sb ≠ 0 := by
    intro h0; rw [h0, zero_pow two_ne_zero] at hsb
    rw [← hsb, zero_pow two_ne_zero] at hb; exact zero_ne_one hb
  have hIne : (I : ℂ) ≠ 0 := Complex.I_ne_zero
  rw [isAuxFieldAt_def]
  refine ⟨_, _, hasDerivAt_ellipticF_x hF hcosh, hasDerivAt_ellipticF_t hF hcosh, ?_, ?_⟩
  · simp only [ellipticPhi_def, ellipticPsi_def]
    calc
      2 * (x₀ : ℂ) * A * (A * H (x + x₀ * t) *
          Complex.sech (A * (F (x + x₀ * t) - (x₀ : ℂ) * (t : ℂ))) ^ 2) / (2 * (I * sb) * m)
          = ((x₀ : ℂ) * A ^ 2) / (m * (I * sb)) * sqH (x + x₀ * t) ^ 2 *
              Complex.sech (A * (F (x + x₀ * t) - (x₀ : ℂ) * (t : ℂ))) ^ 2 * 1 := by
            rw [hsqH]; field_simp [hm, hsbne, hIne]
      _ = sqH (x + x₀ * t) * Complex.sech (A * (F (x + x₀ * t) - (x₀ : ℂ) * (t : ℂ))) *
            Complex.exp ((phi₀ * (t : ℂ) + K (x + x₀ * t)) / 2) *
            (((x₀ : ℂ) * A ^ 2) / (m * (I * sb)) * sqH (x + x₀ * t) *
              Complex.sech (A * (F (x + x₀ * t) - (x₀ : ℂ) * (t : ℂ))) *
              Complex.exp (-(phi₀ * (t : ℂ) + K (x + x₀ * t)) / 2)) := by
            rw [← exp_half_mul_neg_half (phi₀ * (t : ℂ) + K (x + x₀ * t))]; ring
  · simp only [ellipticP_def, ellipticQ_def, ellipticPhi_def, ellipticPsi_def]
    set z : ℂ := phi₀ * (t : ℂ) + K (x + x₀ * t)
    have hE1 : Complex.exp (-phi₀ * (t : ℂ) - K (x + x₀ * t)) = (Complex.exp (z / 2) ^ 2)⁻¹ := by
      have h0 : -phi₀ * (t : ℂ) - K (x + x₀ * t) = -z := by dsimp only [z]; ring
      rw [h0, exp_neg_eq_inv_half_sq]
    rw [hE1, exp_eq_half_sq z, exp_neg_half_eq_inv z]
    have hene : Complex.exp (z / 2) ≠ 0 := Complex.exp_ne_zero _
    field_simp [hm, hsbne, hIne, hx₀, hA, hHne, hene]
    rw [hsqH]
    rcases sq_eq_one_iff.mp hb with rfl | rfl
    · have hsb2 : sb ^ 2 = 1 := hsb
      ring_nf; simp only [hsb2, Complex.I_sq, I_pow_three]; ring
    · have hsb2 : sb ^ 2 = -1 := hsb
      ring_nf; simp only [hsb2, Complex.I_sq, I_pow_three]; ring

/-- Case 1 auxiliary field `f` satisfies the Case 1 `t`-dynamic equation (`eq:tdyn`)
`f_t = -(n f + f₀ - √(-b) m f² - x₀ φ ψ)` when `4 x₀² A² = n² + 4 m f₀ √(-b)`. -/
theorem ellipticSoliton_f_tdyn {b sb A phi₀ m n f₀ : ℂ} {x₀ : ℝ}
    {F K H sqH : ℝ → ℂ} {x t : ℝ}
    (hb : b ^ 2 = 1) (hsb : sb ^ 2 = b)
    (hm : m ≠ 0)
    (hA2 : 4 * (x₀ : ℂ) ^ 2 * A ^ 2 = n ^ 2 + 4 * m * f₀ * (I * sb))
    (hsqH : sqH (x + x₀ * t) ^ 2 = H (x + x₀ * t))
    (hF : HasDerivAt F (H (x + x₀ * t)) (x + x₀ * t))
    (hcosh : Complex.cosh (A * (F (x + x₀ * t) - (x₀ : ℂ) * (t : ℂ))) ≠ 0) :
    let f := ellipticF sb x₀ A m n F
    let φ := ellipticPhi x₀ A phi₀ F K sqH
    let ψ := ellipticPsi sb x₀ A phi₀ m F K sqH
    HasDerivAt (fun r ↦ f x r)
      (-(n * f x t + f₀ - (I * sb) * m * f x t ^ 2 - (x₀ : ℂ) * φ x t * ψ x t)) t := by
  intro f φ ψ
  have hsbne : sb ≠ 0 := by
    intro h0; rw [h0, zero_pow two_ne_zero] at hsb
    rw [← hsb, zero_pow two_ne_zero] at hb; exact zero_ne_one hb
  have hIne : (I : ℂ) ≠ 0 := Complex.I_ne_zero
  convert hasDerivAt_ellipticF_t (sb := sb) (m := m) (n := n) hF hcosh using 1
  simp only [f, φ, ψ, ellipticF_def, ellipticPhi_def, ellipticPsi_def]
  have hcs : Complex.sech (A * (F (x + x₀ * t) - (x₀ : ℂ) * (t : ℂ))) ^ 2 =
      1 - Complex.tanh (A * (F (x + x₀ * t) - (x₀ : ℂ) * (t : ℂ))) ^ 2 :=
    (Complex.one_sub_tanh_sq_eq_sech_sq hcosh).symm
  rw [exp_neg_half_eq_inv (phi₀ * (t : ℂ) + K (x + x₀ * t))]
  have hene : Complex.exp ((phi₀ * (t : ℂ) + K (x + x₀ * t)) / 2) ≠ 0 := Complex.exp_ne_zero _
  field_simp [hm, hsbne, hIne, hene]
  rw [hsqH, hcs]
  linear_combination hA2

/-- Case 1 elliptic soliton fields satisfy the AKNS Lax pair (`eq:Lax`–`eq:Lat`). -/
theorem ellipticSoliton_isAKNSLaxPairAt {b sb A c₁ lam phi₀ m : ℂ} {x₀ : ℝ}
    {F K H sqH : ℝ → ℂ} {x t : ℝ}
    (hb : b ^ 2 = 1) (hsb : sb ^ 2 = b)
    (hx₀ : (x₀ : ℂ) ≠ 0) (hA : A ≠ 0) (hm : m ≠ 0)
    (hred : IsEllipticReductionAt b (x₀ : ℂ) A c₁ lam phi₀ F K H (x + x₀ * t))
    (hH'' : HasDerivAt (deriv H)
      (ellipticQuarticHalfDeriv b (x₀ : ℂ) A c₁ lam phi₀ (H (x + x₀ * t))) (x + x₀ * t))
    (hsqH : sqH (x + x₀ * t) ^ 2 = H (x + x₀ * t))
    (hsqH' : HasDerivAt sqH (deriv H (x + x₀ * t) / (2 * sqH (x + x₀ * t))) (x + x₀ * t))
    (hcosh : Complex.cosh (A * (F (x + x₀ * t) - (x₀ : ℂ) * (t : ℂ))) ≠ 0) :
    IsAKNSLaxPairAt b sb lam
      (ellipticP b x₀ A lam phi₀ m F K H)
      (ellipticQ b x₀ A lam phi₀ m F K H)
      (ellipticPhi x₀ A phi₀ F K sqH)
      (ellipticPsi sb x₀ A phi₀ m F K sqH) x t := by
  have hred' := hred
  rw [isEllipticReductionAt_def] at hred
  rcases hred with ⟨hHne, H', hF, hK, hH, hode⟩
  have hH'eq : deriv H (x + x₀ * t) = H' := hH.deriv
  have hsqne : sqH (x + x₀ * t) ≠ 0 := by
    intro h0; rw [h0, zero_pow two_ne_zero] at hsqH; exact hHne hsqH.symm
  have hsbne : sb ≠ 0 := by
    intro h0; rw [h0, zero_pow two_ne_zero] at hsb
    rw [← hsb, zero_pow two_ne_zero] at hb; exact zero_ne_one hb
  have hIne : (I : ℂ) ≠ 0 := Complex.I_ne_zero
  let ξ : ℝ := x + x₀ * t
  let ζ : ℂ := A * (F ξ - (x₀ : ℂ) * (t : ℂ))
  let Eh : ℂ := Complex.exp ((phi₀ * (t : ℂ) + K ξ) / 2)
  let K' : ℂ := 2 * I * (lam - b * (x₀ : ℂ)) + 2 * I * b * (x₀ : ℂ) / H ξ
  have hpx := hasDerivAt_ellipticP_x (m := m) hb hred' hH'' hcosh
  have hqx := hasDerivAt_ellipticQ_x (m := m) hb hred' hH'' hcosh
  have hEhx : HasDerivAt (fun y ↦ Complex.exp ((phi₀ * (t : ℂ) + K (y + x₀ * t)) / 2))
      (Eh * (K' / 2)) x :=
    (((hasDerivAt_shift_x hK).const_add (phi₀ * (t : ℂ))).div_const 2).cexp
  have hEht : HasDerivAt (fun r : ℝ ↦ Complex.exp ((phi₀ * (r : ℂ) + K (x + x₀ * r)) / 2))
      (Eh * ((phi₀ + (x₀ : ℂ) * K') / 2)) t :=
    (((hasDerivAt_const_mul_ofReal phi₀ t).fun_add (hasDerivAt_shift_t hK)).div_const 2).cexp
  have hEmx : HasDerivAt (fun y ↦ Complex.exp (-(phi₀ * (t : ℂ) + K (y + x₀ * t)) / 2))
      (Complex.exp (-(phi₀ * (t : ℂ) + K ξ) / 2) * (-(K' / 2))) x := by
    convert ((((hasDerivAt_shift_x hK).const_add (phi₀ * (t : ℂ))).fun_neg).div_const 2).cexp
      using 1
    dsimp only [K', ξ]; ring
  have hEmt : HasDerivAt (fun r : ℝ ↦ Complex.exp (-(phi₀ * (r : ℂ) + K (x + x₀ * r)) / 2))
      (Complex.exp (-(phi₀ * (t : ℂ) + K ξ) / 2) * (-((phi₀ + (x₀ : ℂ) * K') / 2))) t := by
    convert ((((hasDerivAt_const_mul_ofReal phi₀ t).fun_add
      (hasDerivAt_shift_t hK)).fun_neg).div_const 2).cexp using 1
    dsimp only [K', ξ]; ring
  have hphix : HasDerivAt (fun y ↦ ellipticPhi x₀ A phi₀ F K sqH y t)
      ((H' / (2 * H ξ) - A * H ξ * Complex.tanh ζ + K' / 2) * sqH ξ * Complex.sech ζ * Eh) x := by
    convert ((hasDerivAt_shift_x hsqH').fun_mul
      (hasDerivAt_sech_zeta_x hF hcosh)).fun_mul hEhx using 1
    · funext y; rfl
    · dsimp only [ξ, ζ, Eh, K']; rw [hH'eq, ← hsqH]; field_simp [hsqne]; ring
  have hphit : HasDerivAt (fun r : ℝ ↦ ellipticPhi x₀ A phi₀ F K sqH x r)
      (((x₀ : ℂ) * H' / (2 * H ξ) - A * (x₀ : ℂ) * (H ξ - 1) * Complex.tanh ζ +
        (phi₀ + (x₀ : ℂ) * K') / 2) * sqH ξ * Complex.sech ζ * Eh) t := by
    convert ((hasDerivAt_shift_t hsqH').fun_mul
      (hasDerivAt_sech_zeta_t hF hcosh)).fun_mul hEht using 1
    · funext r; rfl
    · dsimp only [ξ, ζ, Eh, K']; rw [hH'eq, ← hsqH]; field_simp [hsqne]; ring
  have hpsix : HasDerivAt (fun y ↦ ellipticPsi sb x₀ A phi₀ m F K sqH y t)
      (((x₀ : ℂ) * A ^ 2) / (m * (I * sb)) *
        ((H' / (2 * H ξ) - A * H ξ * Complex.tanh ζ - K' / 2) * sqH ξ * Complex.sech ζ *
          Complex.exp (-(phi₀ * (t : ℂ) + K ξ) / 2))) x := by
    convert (((hasDerivAt_shift_x hsqH').fun_mul
      (hasDerivAt_sech_zeta_x hF hcosh)).fun_mul hEmx).const_mul
        (((x₀ : ℂ) * A ^ 2) / (m * (I * sb))) using 1
    · funext y; rw [ellipticPsi_def]; ring
    · dsimp only [ξ, ζ, K']; rw [hH'eq, ← hsqH]; field_simp [hsqne]; ring
  have hpsit : HasDerivAt (fun r : ℝ ↦ ellipticPsi sb x₀ A phi₀ m F K sqH x r)
      (((x₀ : ℂ) * A ^ 2) / (m * (I * sb)) *
        (((x₀ : ℂ) * H' / (2 * H ξ) - A * (x₀ : ℂ) * (H ξ - 1) * Complex.tanh ζ -
          (phi₀ + (x₀ : ℂ) * K') / 2) * sqH ξ * Complex.sech ζ *
          Complex.exp (-(phi₀ * (t : ℂ) + K ξ) / 2))) t := by
    convert (((hasDerivAt_shift_t hsqH').fun_mul
      (hasDerivAt_sech_zeta_t hF hcosh)).fun_mul hEmt).const_mul
        (((x₀ : ℂ) * A ^ 2) / (m * (I * sb))) using 1
    · funext r; rw [ellipticPsi_def]; ring
    · dsimp only [ξ, ζ, K']; rw [hH'eq, ← hsqH]; field_simp [hsqne]; ring
  have hene : Eh ≠ 0 := Complex.exp_ne_zero _
  have hE2 : Complex.exp ((1 : ℂ) * (phi₀ * (t : ℂ) + K ξ)) = Eh ^ 2 := by
    rw [one_mul, exp_eq_half_sq]
  have hE1 : Complex.exp ((-1 : ℂ) * (phi₀ * (t : ℂ) + K ξ)) = (Eh ^ 2)⁻¹ := by
    rw [neg_one_mul, exp_neg_eq_inv_half_sq]
  have hEm : Complex.exp (-(phi₀ * (t : ℂ) + K ξ) / 2) = Eh⁻¹ :=
    exp_neg_half_eq_inv (phi₀ * (t : ℂ) + K ξ)
  have hlat_gen : ∀ sig : ℂ, sig ^ 2 = 1 →
      (x₀ : ℂ) * H' / (2 * H ξ) - A * (x₀ : ℂ) * (H ξ - 1) * Complex.tanh ζ +
          sig * (phi₀ + (x₀ : ℂ) * K') / 2 =
        -sig * (1 / 2 : ℂ) * I * (2 * b * lam ^ 2 +
            b * ellipticU b (-1) (x₀ : ℂ) A lam H F x₀ x t *
              ellipticU b 1 (x₀ : ℂ) A lam H F x₀ x t) +
          sig * (1 / 2 : ℂ) * I * (ellipticW b sig (x₀ : ℂ) A c₁ lam H F x₀ x t -
            sig * 2 * I * lam * ellipticU b sig (x₀ : ℂ) A lam H F x₀ x t) := by
    intro sig hsig
    have hpoly := lat_poly_identity b sig (x₀ : ℂ) A c₁ lam phi₀ (H ξ) H' (Complex.tanh ζ) hb hsig
    dsimp only at hpoly
    have hP0 : H' ^ 2 - (4 * A ^ 2 * H ξ ^ 4 + c₁ * H ξ ^ 3 +
        4 * (6 * b * (x₀ : ℂ) * lam + I * b * phi₀ - 6 * lam ^ 2 - (x₀ : ℂ) ^ 2) * H ξ ^ 2 +
        8 * (x₀ : ℂ) * ((x₀ : ℂ) - 2 * b * lam) * H ξ - 4 * (x₀ : ℂ) ^ 2) = 0 :=
      sub_eq_zero.mpr hode
    rw [hP0, mul_zero] at hpoly
    have hhu_m := ellipticU_mul_H b (-1) (x₀ : ℂ) A lam H F x₀ x t hHne
    have hhu_p := ellipticU_mul_H b 1 (x₀ : ℂ) A lam H F x₀ x t hHne
    have hhu_s := ellipticU_mul_H b sig (x₀ : ℂ) A lam H F x₀ x t hHne
    have hhw_s := ellipticW_mul_H b sig (x₀ : ℂ) A c₁ lam H F x₀ x t hHne
    rw [hH'eq] at hhu_m hhu_p hhu_s hhw_s
    have hhK' : H (x + x₀ * t) * K' =
        2 * I * (lam - b * (x₀ : ℂ)) * H (x + x₀ * t) + 2 * I * b * (x₀ : ℂ) := by
      dsimp only [K', ξ]; field_simp [hHne]
    have hred_lat : H (x + x₀ * t) ^ 2 *
        (((x₀ : ℂ) * H' / (2 * H ξ) - A * (x₀ : ℂ) * (H ξ - 1) * Complex.tanh ζ +
            sig * (phi₀ + (x₀ : ℂ) * K') / 2) -
          (-sig * (1 / 2 : ℂ) * I * (2 * b * lam ^ 2 +
              b * ellipticU b (-1) (x₀ : ℂ) A lam H F x₀ x t *
                ellipticU b 1 (x₀ : ℂ) A lam H F x₀ x t) +
            sig * (1 / 2 : ℂ) * I * (ellipticW b sig (x₀ : ℂ) A c₁ lam H F x₀ x t -
              sig * 2 * I * lam * ellipticU b sig (x₀ : ℂ) A lam H F x₀ x t))) = 0 := by
      calc H (x + x₀ * t) ^ 2 * _
          = H (x + x₀ * t) * (x₀ : ℂ) * H' / 2 -
              A * (x₀ : ℂ) * H (x + x₀ * t) ^ 2 * (H (x + x₀ * t) - 1) * Complex.tanh ζ +
              sig * (phi₀ * H (x + x₀ * t) ^ 2 +
                (x₀ : ℂ) * H (x + x₀ * t) * (H (x + x₀ * t) * K')) / 2 -
              (-sig * (1 / 2 : ℂ) * I * (2 * b * lam ^ 2 * H (x + x₀ * t) ^ 2 +
                  b * (H (x + x₀ * t) * ellipticU b (-1) (x₀ : ℂ) A lam H F x₀ x t) *
                    (H (x + x₀ * t) * ellipticU b 1 (x₀ : ℂ) A lam H F x₀ x t)) +
                sig * (1 / 2 : ℂ) * I *
                  (H (x + x₀ * t) *
                      (H (x + x₀ * t) * ellipticW b sig (x₀ : ℂ) A c₁ lam H F x₀ x t) -
                    sig * 2 * I * lam * H (x + x₀ * t) *
                      (H (x + x₀ * t) * ellipticU b sig (x₀ : ℂ) A lam H F x₀ x t))) := by
            dsimp only [ξ]; field_simp [hHne]
        _ = 0 := by rw [hhu_m, hhu_p, hhu_s, hhw_s, hhK']; exact hpoly
    exact sub_eq_zero.mp ((mul_eq_zero.mp hred_lat).resolve_left (pow_ne_zero 2 hHne))
  rw [isAKNSLaxPairAt_def]
  refine ⟨_, _, _, _, _, _, hpx, hqx, hphix, hpsix, hphit, hpsit, ?_, ?_, ?_, ?_⟩
  · -- Lax_phi
    rw [ellipticPhi_def, ellipticPsi_def, ellipticQ_eq_ellipticU _ _ _ _ _ _ _ _ _ _ _ hHne,
      hE2, hEm, ellipticU]
    dsimp only [K', ξ, ζ, Eh]
    rw [hH'eq]
    rcases sq_eq_one_iff.mp hb with rfl | rfl <;>
      · field_simp [hm, hsbne, hIne, hx₀, hA, hHne, hene]; ring_nf
  · -- Lax_psi
    rw [ellipticPhi_def, ellipticPsi_def, ellipticP_eq_ellipticU _ _ _ _ _ _ _ _ _ _ _ hHne,
      hE1, hEm, ellipticU]
    dsimp only [K', ξ, ζ, Eh]
    rw [hH'eq]
    field_simp [hm, hsbne, hIne, hx₀, hA, hHne, hene]
    rcases sq_eq_one_iff.mp hb with rfl | rfl
    · have hsb2 : sb ^ 2 = 1 := hsb
      ring_nf; simp only [hsb2, Complex.I_sq, I_pow_three]; ring
    · have hsb2 : sb ^ 2 = -1 := hsb
      ring_nf; simp only [hsb2, Complex.I_sq, I_pow_three]; ring
  · -- Lat_phi
    rw [ellipticPhi_def, ellipticPsi_def,
      ellipticP_eq_ellipticU _ _ _ _ _ _ _ _ _ _ _ hHne,
      ellipticQ_eq_ellipticU _ _ _ _ _ _ _ _ _ _ _ hHne, hE1, hE2, hEm]
    have hlat := hlat_gen 1 (by norm_num)
    simp only [one_mul, neg_one_mul] at hlat
    rw [hlat]
    dsimp only [ξ, ζ, Eh]
    rcases sq_eq_one_iff.mp hb with rfl | rfl <;>
      · field_simp [hm, hsbne, hIne, hx₀, hA, hene]
        ring_nf; simp only [Complex.I_sq, I_pow_three]; ring
  · -- Lat_psi
    rw [ellipticPhi_def, ellipticPsi_def,
      ellipticP_eq_ellipticU _ _ _ _ _ _ _ _ _ _ _ hHne,
      ellipticQ_eq_ellipticU _ _ _ _ _ _ _ _ _ _ _ hHne, hE1, hE2, hEm]
    have hlat := hlat_gen (-1) (by norm_num)
    have hlat' : (x₀ : ℂ) * H' / (2 * H ξ) - A * (x₀ : ℂ) * (H ξ - 1) * Complex.tanh ζ -
        (phi₀ + (x₀ : ℂ) * K') / 2 =
        (1 / 2 : ℂ) * I * (2 * b * lam ^ 2 +
            b * ellipticU b (-1) (x₀ : ℂ) A lam H F x₀ x t *
              ellipticU b 1 (x₀ : ℂ) A lam H F x₀ x t) -
          (1 / 2 : ℂ) * I * (ellipticW b (-1) (x₀ : ℂ) A c₁ lam H F x₀ x t +
            2 * I * lam * ellipticU b (-1) (x₀ : ℂ) A lam H F x₀ x t) := by
      linear_combination hlat
    rw [hlat']
    dsimp only [ξ, ζ, Eh]
    rcases sq_eq_one_iff.mp hb with rfl | rfl
    · have hsb2 : sb ^ 2 = 1 := hsb
      field_simp [hm, hsbne, hIne, hx₀, hA, hene]; ring_nf; simp only [hsb2, Complex.I_sq]; ring
    · have hsb2 : sb ^ 2 = -1 := hsb
      field_simp [hm, hsbne, hIne, hx₀, hA, hene]; ring_nf; simp only [hsb2, Complex.I_sq]; ring

/-- Case 1 elliptic soliton fields satisfy the AKNS system (`eq:AKNS`) when the elliptic reduction
ODEs and their differentiated second-order form hold on a neighborhood of `ξ = x + x₀ t`. -/
theorem ellipticSoliton_isAKNSSolutionAt {b A c₁ lam phi₀ m : ℂ} {x₀ : ℝ}
    {F K H : ℝ → ℂ} {x t : ℝ}
    (hb : b ^ 2 = 1) (hx₀ : (x₀ : ℂ) ≠ 0) (hA : A ≠ 0) (hm : m ≠ 0)
    (hred : ∀ᶠ u in nhds (x + x₀ * t), IsEllipticReductionAt b (x₀ : ℂ) A c₁ lam phi₀ F K H u)
    (hH'' : ∀ᶠ u in nhds (x + x₀ * t), HasDerivAt (deriv H)
      (ellipticQuarticHalfDeriv b (x₀ : ℂ) A c₁ lam phi₀ (H u)) u)
    (hcosh : Complex.cosh (A * (F (x + x₀ * t) - (x₀ : ℂ) * (t : ℂ))) ≠ 0) :
    IsAKNSSolutionAt b
      (ellipticP b x₀ A lam phi₀ m F K H)
      (ellipticQ b x₀ A lam phi₀ m F K H) x t := by
  have hshift : Tendsto (fun y : ℝ ↦ y + x₀ * t) (nhds x) (nhds (x + x₀ * t)) :=
    (continuous_id.add continuous_const).continuousAt
  have hred_x := hshift.eventually hred
  have hH''_x := hshift.eventually hH''
  have hHne : H (x + x₀ * t) ≠ 0 := by
    have hs := hred.self_of_nhds; rw [isEllipticReductionAt_def] at hs; exact hs.1
  have hF_self : HasDerivAt F (H (x + x₀ * t)) (x + x₀ * t) := by
    have hs := hred.self_of_nhds; rw [isEllipticReductionAt_def] at hs
    rcases hs with ⟨_, _, hF, _, _, _⟩; exact hF
  have hcosh_x : ∀ᶠ y in nhds x,
      Complex.cosh (A * (F (y + x₀ * t) - (x₀ : ℂ) * (t : ℂ))) ≠ 0 :=
    (Complex.continuous_cosh.continuousAt.comp
      (hasDerivAt_zeta_x hF_self).continuousAt).eventually_ne hcosh
  have hpx_ev : ∀ᶠ y in nhds x,
      dx (ellipticP b x₀ A lam phi₀ m F K H) y t =
        (A ^ 2 * (x₀ : ℂ) / m) * (ellipticW b (-1) (x₀ : ℂ) A c₁ lam H F x₀ y t *
          Complex.exp ((-1 : ℂ) * (phi₀ * (t : ℂ) + K (y + x₀ * t)))) := by
    filter_upwards [hred_x, hH''_x, hcosh_x] with y hry hdy hcy
    rw [dx_def]; exact (hasDerivAt_ellipticP_x (m := m) hb hry hdy hcy).deriv
  have hqx_ev : ∀ᶠ y in nhds x,
      dx (ellipticQ b x₀ A lam phi₀ m F K H) y t =
        (b * m / ((x₀ : ℂ) * A ^ 2)) * (ellipticW b 1 (x₀ : ℂ) A c₁ lam H F x₀ y t *
          Complex.exp ((1 : ℂ) * (phi₀ * (t : ℂ) + K (y + x₀ * t)))) := by
    filter_upwards [hred_x, hH''_x, hcosh_x] with y hry hdy hcy
    rw [dx_def]; exact (hasDerivAt_ellipticQ_x (m := m) hb hry hdy hcy).deriv
  have hpx := hasDerivAt_ellipticP_x (m := m) hb hred.self_of_nhds hH''.self_of_nhds hcosh
  have hpt := hasDerivAt_ellipticP_t (m := m) hb hred.self_of_nhds hH''.self_of_nhds hcosh
  have hqx := hasDerivAt_ellipticQ_x (m := m) hb hred.self_of_nhds hH''.self_of_nhds hcosh
  have hqt := hasDerivAt_ellipticQ_t (m := m) hb hred.self_of_nhds hH''.self_of_nhds hcosh
  rcases hasDerivAt_ellipticW_mul_exp_x (sig := -1) hb (by norm_num) hred.self_of_nhds
    hH''.self_of_nhds hcosh with ⟨vxx_p, hvxx_p, hpde_p⟩
  rcases hasDerivAt_ellipticW_mul_exp_x (sig := 1) hb (by norm_num) hred.self_of_nhds
    hH''.self_of_nhds hcosh with ⟨vxx_q, hvxx_q, hpde_q⟩
  have hpxx := (hvxx_p.const_mul (A ^ 2 * (x₀ : ℂ) / m)).congr_of_eventuallyEq hpx_ev
  have hqxx := (hvxx_q.const_mul (b * m / ((x₀ : ℂ) * A ^ 2))).congr_of_eventuallyEq hqx_ev
  have hexp_mul : Complex.exp ((-1 : ℂ) * (phi₀ * (t : ℂ) + K (x + x₀ * t))) *
      Complex.exp ((1 : ℂ) * (phi₀ * (t : ℂ) + K (x + x₀ * t))) = 1 := by
    rw [← Complex.exp_add]
    have h0 : (-1 : ℂ) * (phi₀ * (t : ℂ) + K (x + x₀ * t)) +
        (1 : ℂ) * (phi₀ * (t : ℂ) + K (x + x₀ * t)) = 0 := by ring
    rw [h0, Complex.exp_zero]
  set Em := Complex.exp ((-1 : ℂ) * (phi₀ * (t : ℂ) + K (x + x₀ * t)))
  set Ep := Complex.exp ((1 : ℂ) * (phi₀ * (t : ℂ) + K (x + x₀ * t)))
  rw [isAKNSSolutionAt_def]
  refine ⟨_, _, _, _, _, _, hpx, hpxx, hpt, hqx, hqxx, hqt, ?_, ?_⟩
  · rw [ellipticP_eq_ellipticU _ _ _ _ _ _ _ _ _ _ _ hHne,
      ellipticQ_eq_ellipticU _ _ _ _ _ _ _ _ _ _ _ hHne]
    have hE : Em ^ 2 * Ep = Em := by linear_combination Em * hexp_mul
    have hpref : (A ^ 2 * (x₀ : ℂ) / m) ^ 2 * (b * m / ((x₀ : ℂ) * A ^ 2)) =
        (A ^ 2 * (x₀ : ℂ) / m) * b := by field_simp [hm, hx₀, hA]
    simp only [neg_neg] at hpde_p
    linear_combination (A ^ 2 * (x₀ : ℂ) / m * Em) * hpde_p -
      I * ellipticU b (-1) (x₀ : ℂ) A lam H F x₀ x t ^ 2 *
        ellipticU b 1 (x₀ : ℂ) A lam H F x₀ x t *
        ((A ^ 2 * (x₀ : ℂ) / m) ^ 2 * (b * m / ((x₀ : ℂ) * A ^ 2)) * hE + Em * hpref)
  · rw [ellipticP_eq_ellipticU _ _ _ _ _ _ _ _ _ _ _ hHne,
      ellipticQ_eq_ellipticU _ _ _ _ _ _ _ _ _ _ _ hHne]
    have hE : Ep ^ 2 * Em = Ep := by linear_combination Ep * hexp_mul
    have hpref : (b * m / ((x₀ : ℂ) * A ^ 2)) ^ 2 * (A ^ 2 * (x₀ : ℂ) / m) =
        (b * m / ((x₀ : ℂ) * A ^ 2)) * b := by field_simp [hm, hx₀, hA]
    linear_combination (b * m / ((x₀ : ℂ) * A ^ 2) * Ep) * hpde_q +
      I * ellipticU b 1 (x₀ : ℂ) A lam H F x₀ x t ^ 2 *
        ellipticU b (-1) (x₀ : ℂ) A lam H F x₀ x t *
        ((b * m / ((x₀ : ℂ) * A ^ 2)) ^ 2 * (A ^ 2 * (x₀ : ℂ) / m) * hE + Ep * hpref)

/-- Corollary of `ellipticSoliton_isAKNSSolutionAt` deriving `H''` automatically from
`IsEllipticReductionAt` and `deriv H ξ ≠ 0`. -/
theorem ellipticSoliton_isAKNSSolutionAt_of_deriv_ne_zero {b A c₁ lam phi₀ m : ℂ} {x₀ : ℝ}
    {F K H : ℝ → ℂ} {x t : ℝ}
    (hb : b ^ 2 = 1) (hx₀ : (x₀ : ℂ) ≠ 0) (hA : A ≠ 0) (hm : m ≠ 0)
    (hred : ∀ᶠ u in nhds (x + x₀ * t), IsEllipticReductionAt b (x₀ : ℂ) A c₁ lam phi₀ F K H u)
    (hdiff : ∀ᶠ u in nhds (x + x₀ * t), DifferentiableAt ℝ (deriv H) u)
    (hH' : deriv H (x + x₀ * t) ≠ 0)
    (hcosh : Complex.cosh (A * (F (x + x₀ * t) - (x₀ : ℂ) * (t : ℂ))) ≠ 0) :
    IsAKNSSolutionAt b
      (ellipticP b x₀ A lam phi₀ m F K H)
      (ellipticQ b x₀ A lam phi₀ m F K H) x t :=
  ellipticSoliton_isAKNSSolutionAt hb hx₀ hA hm hred
    (ellipticReduction_eventually_hasDerivAt_deriv hred hdiff hH') hcosh

/-! ### Part 4: Counterexamples to the Literal Typos in `eq:f` -/

private theorem const_four_isEllipticReductionAt (A c₁ : ℂ) (hode : 0 = 1024 * A ^ 2 + 64 * c₁ - 36)
    (ξ : ℝ) :
    IsEllipticReductionAt 1 (1 : ℂ) A c₁ 0 0
      (fun u ↦ 4 * (u : ℂ)) (fun u ↦ -(3 / 2 : ℂ) * I * (u : ℂ)) (fun _ ↦ 4) ξ := by
  rw [isEllipticReductionAt_def]
  refine ⟨by norm_num, 0, hasDerivAt_const_mul_ofReal 4 ξ, ?_,
    hasDerivAt_const ξ (4 : ℂ), ?_⟩
  · convert hasDerivAt_const_mul_ofReal (-(3 / 2 : ℂ) * I) ξ using 1; ring
  · linear_combination hode

/-- Counterexample showing that the literal `q` formula in `eq:f` (omitting the factor `H` on
`i (2 b λ - x₀)`) violates the spatial Lax equation `φ_x = i (-λ φ + √b q ψ)` on an explicit
global solution of the Case 1 elliptic reduction ODEs (`eq:Hx`). -/
theorem eq_f_q_literal_counterexample :
    ∃ (b sb A c₁ lam phi₀ m : ℂ) (x₀ : ℝ) (F K H sqH : ℝ → ℂ),
      b ^ 2 = 1 ∧ sb ^ 2 = b ∧ (x₀ : ℂ) ≠ 0 ∧ A ≠ 0 ∧ m ≠ 0 ∧
      (∀ ξ, IsEllipticReductionAt b (x₀ : ℂ) A c₁ lam phi₀ F K H ξ) ∧
      (∀ ξ, sqH ξ ^ 2 = H ξ) ∧
      (∀ ξ, HasDerivAt sqH (deriv H ξ / (2 * sqH ξ)) ξ) ∧
      Complex.cosh (A * (F 0 - (x₀ : ℂ) * (0 : ℂ))) ≠ 0 ∧
      let q_lit : ℝ → ℝ → ℂ := fun x t ↦
        let ξ : ℝ := x + x₀ * t
        let ζ : ℂ := A * (F ξ - (x₀ : ℂ) * (t : ℂ))
        (b * m) / ((x₀ : ℂ) * A ^ 2 * H ξ) *
          ((1 / 2 : ℂ) * b * deriv H ξ - A * b * H ξ ^ 2 * Complex.tanh ζ +
            I * (2 * b * lam - (x₀ : ℂ)) + I * (x₀ : ℂ)) *
          Complex.exp (phi₀ * (t : ℂ) + K ξ)
      ¬ IsAKNSLaxPairAt b sb lam
        (ellipticP b x₀ A lam phi₀ m F K H)
        q_lit
        (ellipticPhi x₀ A phi₀ F K sqH)
        (ellipticPsi sb x₀ A phi₀ m F K sqH) 0 0 := by
  refine ⟨1, 1, 1, -247 / 16, 0, 0, 1, 1,
    fun ξ ↦ 4 * (ξ : ℂ), fun ξ ↦ -(3 / 2 : ℂ) * I * (ξ : ℂ),
    fun _ ↦ 4, fun _ ↦ 2,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · intro ξ
    simpa only [ofReal_one] using const_four_isEllipticReductionAt 1 (-247 / 16) (by norm_num) ξ
  · intro ξ; norm_num
  · intro ξ
    rw [deriv_const, zero_div]
    exact hasDerivAt_const ξ (2 : ℂ)
  · simp [Complex.cosh_zero]
  · intro q_lit hlax
    rw [isAKNSLaxPairAt_def] at hlax
    rcases hlax with ⟨phix, _, _, _, _, _, _, _, hphix, _, _, _, hEq, _, _, _⟩
    have hF0 := hasDerivAt_const_mul_ofReal 4 (0 + (1 : ℝ) * 0)
    have hK0 := hasDerivAt_const_mul_ofReal (-(3 / 2 : ℂ) * I) (0 + (1 : ℝ) * 0)
    have hcosh0 : Complex.cosh
        (1 * (4 * ((0 + (1 : ℝ) * 0 : ℝ) : ℂ) - ((1 : ℝ) : ℂ) * ((0 : ℝ) : ℂ))) ≠ 0 := by
      simp [Complex.cosh_zero]
    have hphi_d : HasDerivAt (fun y ↦ ellipticPhi 1 1 0 (fun ξ ↦ 4 * (ξ : ℂ))
        (fun ξ ↦ -(3 / 2 : ℂ) * I * (ξ : ℂ)) (fun _ ↦ 2) y 0) (-(3 / 2 : ℂ) * I) 0 := by
      have hEh : HasDerivAt (fun y ↦ Complex.exp ((0 * ((0 : ℝ) : ℂ) +
          -(3 / 2 : ℂ) * I * ((y + (1 : ℝ) * 0 : ℝ) : ℂ)) / 2)) (-(3 / 4 : ℂ) * I) 0 := by
        have h1 := (((hasDerivAt_shift_x hK0).const_add (0 * ((0 : ℝ) : ℂ))).div_const 2).cexp
        convert h1 using 1
        simp [Complex.exp_zero]; ring
      convert ((hasDerivAt_const 0 (2 : ℂ)).fun_mul
        (hasDerivAt_sech_zeta_x hF0 hcosh0)).fun_mul hEh using 1
      · funext y; rfl
      · simp [Complex.tanh_eq_sinh_div_cosh, Complex.sech_def, Complex.sinh_zero,
          Complex.cosh_zero]; ring
    have hval : phix = -(3 / 2 : ℂ) * I := hphix.unique hphi_d
    rw [hval] at hEq; dsimp only [q_lit] at hEq
    simp only [ellipticPhi_def, ellipticPsi_def, deriv_const, Complex.tanh_eq_sinh_div_cosh,
      Complex.sech_def, mul_zero, add_zero, ofReal_zero, Complex.sinh_zero, Complex.cosh_zero,
      zero_div, inv_one, Complex.exp_zero, mul_one, one_mul, zero_mul, sub_self, neg_zero,
      ofReal_one] at hEq
    have hcontra : (-(3 / 2 : ℂ) * I) = 0 := by convert hEq using 1; ring
    have hI0 : (I : ℂ) = 0 := mul_left_cancel₀ (show (-(3 / 2 : ℂ)) ≠ 0 by norm_num)
      (by simpa only [mul_zero] using hcontra)
    exact Complex.I_ne_zero hI0

/-- Counterexample showing that both the literal `ζ = F - x₀ t` and the literal `f` prefactor
in `eq:f` fail the auxiliary-field equations on an explicit global solution of (`eq:Hx`). -/
theorem eq_f_zeta_and_f_literal_counterexample :
    ∃ (b sb A c₁ lam phi₀ m n f₀ : ℂ) (x₀ : ℝ) (F K H sqH : ℝ → ℂ),
      b ^ 2 = 1 ∧ sb ^ 2 = b ∧ (x₀ : ℂ) ≠ 0 ∧ A ≠ 0 ∧ m ≠ 0 ∧
      4 * (x₀ : ℂ) ^ 2 * A ^ 2 = n ^ 2 + 4 * m * f₀ * (I * sb) ∧
      (∀ ξ, IsEllipticReductionAt b (x₀ : ℂ) A c₁ lam phi₀ F K H ξ) ∧
      (∀ ξ, sqH ξ ^ 2 = H ξ) ∧
      (let f_lit_zeta : ℝ → ℝ → ℂ := fun x t ↦
        (x₀ * A) / (2 * (I * sb) * m) * (2 * Complex.tanh (F (x + x₀ * t) - (x₀ : ℂ) * (t : ℂ)) + n)
       ¬ IsAuxFieldAt b sb lam (ellipticP b x₀ A lam phi₀ m F K H)
        (ellipticQ b x₀ A lam phi₀ m F K H) (ellipticPhi x₀ A phi₀ F K sqH)
        (ellipticPsi sb x₀ A phi₀ m F K sqH) f_lit_zeta 0 0) ∧
      (let f_lit : ℝ → ℝ → ℂ := fun x t ↦
        (x₀ * A) / (2 * (I * sb) * m) *
          (2 * Complex.tanh (A * (F (x + x₀ * t) - (x₀ : ℂ) * (t : ℂ))) + n)
       let φ := ellipticPhi x₀ A phi₀ F K sqH
       let ψ := ellipticPsi sb x₀ A phi₀ m F K sqH
       ¬ HasDerivAt (fun r ↦ f_lit 0 r)
          (-(n * f_lit 0 0 + f₀ - (I * sb) * m * f_lit 0 0 ^ 2 -
            (x₀ : ℂ) * φ 0 0 * ψ 0 0)) 0) := by
  refine ⟨1, 1, 2, -1015 / 16, 0, 0, 1, 1, -(15 / 4 : ℂ) * I, 1,
    fun ξ ↦ 4 * (ξ : ℂ), fun ξ ↦ -(3 / 2 : ℂ) * I * (ξ : ℂ), fun _ ↦ 4, fun _ ↦ 2,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · ring_nf; simp only [Complex.I_sq]; norm_num
  · intro ξ
    simpa only [ofReal_one] using const_four_isEllipticReductionAt 2 (-1015 / 16) (by norm_num) ξ
  · intro ξ; norm_num
  · intro f_lit_zeta haux
    rw [isAuxFieldAt_def] at haux; rcases haux with ⟨fx, _, hfx, _, hEq, _⟩
    have hF0 := hasDerivAt_const_mul_ofReal 4 (0 + (1 : ℝ) * 0)
    have hcosh0 : Complex.cosh
        (1 * (4 * ((0 + (1 : ℝ) * 0 : ℝ) : ℂ) - ((1 : ℝ) : ℂ) * ((0 : ℝ) : ℂ))) ≠ 0 := by
      simp [Complex.cosh_zero]
    have hfx_true : HasDerivAt (fun y ↦ f_lit_zeta y 0) (-(8 : ℂ) * I) 0 := by
      convert (((hasDerivAt_tanh_zeta_x (A := 1) hF0 hcosh0).const_mul 2).add_const
        1).const_mul (((1 : ℝ) * (2 : ℂ)) / (2 * (I * 1) * 1)) using 1
      · funext y; dsimp only [f_lit_zeta]; simp only [one_mul]
      · simp only [Complex.sech_def, mul_zero, add_zero, ofReal_zero, sub_zero, Complex.cosh_zero,
          inv_one, one_pow, mul_one, one_mul, ofReal_one]
        field_simp [Complex.I_ne_zero]; ring_nf; simp only [Complex.I_sq]; ring
    rw [hfx.unique hfx_true] at hEq
    simp only [ellipticPhi_def, ellipticPsi_def, Complex.sech_def, mul_zero, add_zero, ofReal_zero,
      sub_zero, neg_zero, zero_div, Complex.cosh_zero, inv_one, Complex.exp_zero, mul_one,
      one_mul, ofReal_one] at hEq
    have h1 := congrArg (· * I) hEq
    field_simp [Complex.I_ne_zero] at h1; ring_nf at h1; simp only [Complex.I_sq] at h1
    norm_num at h1
  · intro f_lit φ ψ hft
    have hF0 := hasDerivAt_const_mul_ofReal 4 (0 + (1 : ℝ) * 0)
    have hcosh0 : Complex.cosh
        (2 * (4 * ((0 + (1 : ℝ) * 0 : ℝ) : ℂ) - ((1 : ℝ) : ℂ) * ((0 : ℝ) : ℂ))) ≠ 0 := by
      simp [Complex.cosh_zero]
    have hft_true : HasDerivAt (fun r : ℝ ↦ f_lit 0 r) (-(12 : ℂ) * I) 0 := by
      convert (((hasDerivAt_tanh_zeta_t (A := 2) hF0 hcosh0).const_mul 2).add_const
        1).const_mul (((1 : ℝ) * (2 : ℂ)) / (2 * (I * 1) * 1)) using 1
      simp only [Complex.sech_def, mul_zero, add_zero, ofReal_zero, sub_zero, Complex.cosh_zero,
        inv_one, one_pow, mul_one, one_mul, ofReal_one]
      field_simp [Complex.I_ne_zero]; ring_nf; simp only [Complex.I_sq]; ring
    have hEq := hft.unique hft_true; dsimp only [f_lit, φ, ψ] at hEq
    simp only [ellipticPhi_def, ellipticPsi_def, Complex.tanh_eq_sinh_div_cosh, Complex.sech_def,
      mul_zero, add_zero, ofReal_zero, sub_zero, neg_zero, zero_div, Complex.sinh_zero,
      Complex.cosh_zero, inv_one, Complex.exp_zero, mul_one, one_mul, ofReal_one] at hEq
    have h1 := congrArg (· * I) hEq
    field_simp [Complex.I_ne_zero] at h1; ring_nf at h1; simp only [Complex.I_sq] at h1
    norm_num at h1

end Papers.arxiv_2602_04498

end
