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

public import Papers.arxiv_2602_04498.PainleveIVSolitons
public import Papers.arxiv_2602_04498.PainleveIVSpecial

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Parabolic Cylinder Solitons of the AKNS System

This module formalizes the general complex-order parabolic cylinder soliton construction and its
explicit `ν = 2` non-NLS example from Section 3.2 of Man Jia, Xia-Zhi Hao, Ruo-Xia Yao, Fa-Ren
Wang, and S. Y. Lou, *Painlevé solitons of AKNS system and irrational algebraic solitons of NLS
equations* (`arXiv:2602.04498v3`), under standard Lean axioms.

## Main declarations
- `Papers.«arxiv-2602.04498».pcF1`, `Papers.«arxiv-2602.04498».pcF2`: real-variable complex-order
  Weber parabolic cylinder seed `F₁` (via `parabolicCylinderD`) and its derivative `F₂`.
- `Papers.«arxiv-2602.04498».parabolicCylinderSoliton_isAKNSSolutionAt`: general complex-order
  (`ν : ℂ`) parabolic cylinder soliton solution of the AKNS system chaining
  `parabolicCylinderD_isFEqnAt` into `pivSoliton_isAKNSSolutionAt`.
- `Papers.«arxiv-2602.04498».pcF1_two_eq`, `Papers.«arxiv-2602.04498».pcF2_two_eq`: explicit
  rational evaluation of the `ν = 2` Weber seed and its derivative for `δ₁ = δ₂ = 1`.
- `Papers.«arxiv-2602.04498».pcTwoE`, `Papers.«arxiv-2602.04498».pcTwoTPow`,
  `Papers.«arxiv-2602.04498».pcTwoU`, `Papers.«arxiv-2602.04498».pcTwoP`,
  `Papers.«arxiv-2602.04498».pcTwoQ`: explicit elementary `ν = 2` parabolic cylinder soliton
  fields with `δ₁ = δ₂ = δ₃ = 1`, `b = -1`, `λ = 0`, `A = 3/4`, `φ₀ = 1`.
- `Papers.«arxiv-2602.04498».pcTwo_isAKNSSolutionAt`: AKNS verification for `(pcTwoP m, pcTwoQ m)`.
- `Papers.«arxiv-2602.04498».pcTwo_pq_at_one_one`,
  `Papers.«arxiv-2602.04498».pcTwo_pq_im_at_one_one`,
  `Papers.«arxiv-2602.04498».parabolicCylinder_akns_not_nls`: exact evaluation of `p q` at
  `(x, t) = (1, 1)` showing `Im(p q) = -6/25 ≠ 0` and proving that the solution belongs strictly
  to the AKNS system and satisfies no real-scaled conjugate reduction `q = s p^*`.
- `Papers.«arxiv-2602.04498».fEqn_linear_isPainleveIVReductionAt`,
  `Papers.«arxiv-2602.04498».pivSoliton_of_exp_log_nonvacuous`: unconditional
  `IsPainleveIVReductionAt` instance and joint non-vacuity witness for `pivSoliton_of_exp_log`.

## Source correspondence
- General complex-order parabolic cylinder soliton (`NLSE.tex:285-294`): `pcF1`, `pcF2`,
  `parabolicCylinderSoliton_isAKNSSolutionAt`.
- Explicit `ν = 2` parabolic cylinder soliton and Fig. 4 non-NLS conclusion (`NLSE.tex:291-302`):
  `pcF1_two_eq`, `pcF2_two_eq`, `pcTwoE`, `pcTwoTPow`, `pcTwoU`, `pcTwoP`, `pcTwoQ`,
  `pcTwo_isAKNSSolutionAt`, `pcTwo_pq_at_one_one`, `pcTwo_pq_im_at_one_one`,
  `parabolicCylinder_akns_not_nls`.
-/

public section

namespace Papers.arxiv_2602_04498

open Complex Filter

/-! ### Section 1: General Complex-Order Parabolic Cylinder Soliton -/

/-- Real-variable complex-order Weber parabolic cylinder seed `F₁(η)` for the Case 2 `F`-equation,
built from `parabolicCylinderD`. -/
noncomputable def pcF1 (δ₁ δ₂ ν : ℂ) (η : ℝ) : ℂ :=
  (Real.sqrt 2 : ℂ) * (δ₁ + I * δ₂) *
    parabolicCylinderD ν ((Real.sqrt 2 : ℂ) * ((1 / 2 : ℂ) * (δ₁ + I * δ₂) * (η : ℂ))) /
    parabolicCylinderD (ν + 1)
      ((Real.sqrt 2 : ℂ) * ((1 / 2 : ℂ) * (δ₁ + I * δ₂) * (η : ℂ)))

/-- Unfolding identity for `pcF1`. -/
theorem pcF1_def (δ₁ δ₂ ν : ℂ) (η : ℝ) :
    pcF1 δ₁ δ₂ ν η =
      (Real.sqrt 2 : ℂ) * (δ₁ + I * δ₂) *
        parabolicCylinderD ν ((Real.sqrt 2 : ℂ) * ((1 / 2 : ℂ) * (δ₁ + I * δ₂) * (η : ℂ))) /
        parabolicCylinderD (ν + 1)
          ((Real.sqrt 2 : ℂ) * ((1 / 2 : ℂ) * (δ₁ + I * δ₂) * (η : ℂ))) := by
  rfl

/-- Derivative `F₂(η) = F₁'(η)` of the Weber parabolic cylinder seed `pcF1`. -/
noncomputable def pcF2 (δ₁ δ₂ ν : ℂ) (η : ℝ) : ℂ :=
  deriv (pcF1 δ₁ δ₂ ν) η

/-- Unfolding identity for `pcF2`. -/
theorem pcF2_def (δ₁ δ₂ ν : ℂ) (η : ℝ) :
    pcF2 δ₁ δ₂ ν η = deriv (pcF1 δ₁ δ₂ ν) η := by
  rfl

private noncomputable def pcF1C (δ₁ δ₂ ν : ℂ) (η : ℂ) : ℂ :=
  (Real.sqrt 2 : ℂ) * (δ₁ + I * δ₂) *
    parabolicCylinderD ν ((Real.sqrt 2 : ℂ) * ((1 / 2 : ℂ) * (δ₁ + I * δ₂) * η)) /
    parabolicCylinderD (ν + 1) ((Real.sqrt 2 : ℂ) * ((1 / 2 : ℂ) * (δ₁ + I * δ₂) * η))

private theorem continuous_parabolicCylinderD_arg (δ₁ δ₂ ν : ℂ) :
    Continuous (fun η : ℝ ↦
      parabolicCylinderD ν ((Real.sqrt 2 : ℂ) * ((1 / 2 : ℂ) * (δ₁ + I * δ₂) * (η : ℂ)))) :=
  (continuous_iff_continuousAt.mpr fun z ↦ (hasDerivAt_parabolicCylinderD ν z).continuousAt).comp
    (continuous_const.mul (continuous_const.mul Complex.continuous_ofReal))

private theorem pcF1_eventually_derivs (ν : ℂ) {b : ℝ} {δ₁ δ₂ δ₃ : ℂ} {η₀ : ℝ}
    (hb : b ^ 2 = 1) (hδ₁ : δ₁ ^ 2 = 1) (hδ₂ : δ₂ ^ 2 = 1) (hδ₃ : δ₃ ^ 2 = 1)
    (hν : parabolicCylinderD ν
      ((Real.sqrt 2 : ℂ) * ((1 / 2 : ℂ) * (δ₁ + I * δ₂) * (η₀ : ℂ))) ≠ 0)
    (hν1 : parabolicCylinderD (ν + 1)
      ((Real.sqrt 2 : ℂ) * ((1 / 2 : ℂ) * (δ₁ + I * δ₂) * (η₀ : ℂ))) ≠ 0) :
    pcF1 δ₁ δ₂ ν η₀ ≠ 0 ∧
      (∀ᶠ η : ℝ in nhds η₀, HasDerivAt (pcF1 δ₁ δ₂ ν) (deriv (pcF1 δ₁ δ₂ ν) η) η) ∧
      (∀ᶠ η : ℝ in nhds η₀,
        HasDerivAt (deriv (pcF1 δ₁ δ₂ ν))
          (pivF3 (b : ℂ) (δ₃ * (ν + 1) / 4) (-1 - (b : ℂ) * δ₁ * δ₂ * ν)
            (pcF1 δ₁ δ₂ ν) (deriv (pcF1 δ₁ δ₂ ν)) η) η) := by
  have hbC : (b : ℂ) ^ 2 = 1 := by exact_mod_cast hb
  have hfeq_ev : ∀ᶠ η : ℝ in nhds η₀,
      IsFEqnAt (b : ℂ) (δ₃ * (ν + 1) / 4) (-1 - (b : ℂ) * δ₁ * δ₂ * ν)
        (pcF1C δ₁ δ₂ ν) (η : ℂ) := by
    filter_upwards [(continuous_parabolicCylinderD_arg δ₁ δ₂ ν).continuousAt.eventually_ne hν,
      (continuous_parabolicCylinderD_arg δ₁ δ₂ (ν + 1)).continuousAt.eventually_ne hν1] with
      η h1 h2
    exact parabolicCylinderD_isFEqnAt ν hbC hδ₁ hδ₂ hδ₃ h1 h2
  have hF1_ne0 : pcF1 δ₁ δ₂ ν η₀ ≠ 0 := by
    have h0 := hfeq_ev.self_of_nhds; rw [isFEqnAt_def] at h0; exact h0.1
  have hderiv_ev : ∀ᶠ η : ℝ in nhds η₀,
      HasDerivAt (pcF1 δ₁ δ₂ ν) (deriv (pcF1C δ₁ δ₂ ν) (η : ℂ)) η := by
    filter_upwards [hfeq_ev] with η hη
    rw [isFEqnAt_def] at hη
    rcases hη with ⟨_, F₂, _, hF₂, _, _⟩
    rw [hF₂.deriv]
    exact hF₂.comp_ofReal
  have hderiv_eq_ev : ∀ᶠ η : ℝ in nhds η₀,
      deriv (pcF1 δ₁ δ₂ ν) η = deriv (pcF1C δ₁ δ₂ ν) (η : ℂ) := by
    filter_upwards [hderiv_ev] with η hη; exact hη.deriv
  refine ⟨hF1_ne0, ?_, ?_⟩
  · filter_upwards [hderiv_ev] with η hη; rwa [hη.deriv]
  · filter_upwards [hfeq_ev, hderiv_eq_ev.eventually_nhds] with η hη hloc
    rw [isFEqnAt_def] at hη
    rcases hη with ⟨hF₁_ne, F₂, F₃, hF₂, hF₃, hode⟩
    have hF₂_eq : deriv (pcF1 δ₁ δ₂ ν) η = F₂ := by rw [hloc.self_of_nhds, hF₂.deriv]
    have hF₃_pc : HasDerivAt (deriv (pcF1 δ₁ δ₂ ν)) F₃ η :=
      hF₃.comp_ofReal.congr_of_eventuallyEq hloc
    have hF₃_eq : F₃ = pivF3 (b : ℂ) (δ₃ * (ν + 1) / 4)
        (-1 - (b : ℂ) * δ₁ * δ₂ * ν) (pcF1 δ₁ δ₂ ν) (deriv (pcF1 δ₁ δ₂ ν)) η := by
      rw [pivF3_def, hF₂_eq]
      exact eq_div_of_mul_eq hF₁_ne (by rw [mul_comm]; exact hode)
    rwa [← hF₃_eq]

/-- General complex-order parabolic cylinder soliton theorem for the AKNS system: combining the
repaired `parabolicCylinderD` seed `pcF1` (for any `ν : ℂ` with `ν + 1 ≠ 0`) with the Case 2
Painlevé IV soliton ansatz yields an exact solution of the AKNS system at `(x, t)`. -/
theorem parabolicCylinderSoliton_isAKNSSolutionAt (ν : ℂ)
    {b lam x t : ℝ} {δ₁ δ₂ δ₃ m : ℂ} {E tPow : ℝ → ℂ} {U : ℝ → ℝ → ℂ}
    (hν_succ : ν + 1 ≠ 0)
    (hb : b ^ 2 = 1) (hδ₁ : δ₁ ^ 2 = 1) (hδ₂ : δ₂ ^ 2 = 1) (hδ₃ : δ₃ ^ 2 = 1)
    (ht : 0 < t) (hm : m ≠ 0)
    (hν : parabolicCylinderD ν
      ((Real.sqrt 2 : ℂ) * ((1 / 2 : ℂ) * (δ₁ + I * δ₂) * (pivEta b lam x t : ℂ))) ≠ 0)
    (hν1 : parabolicCylinderD (ν + 1)
      ((Real.sqrt 2 : ℂ) * ((1 / 2 : ℂ) * (δ₁ + I * δ₂) * (pivEta b lam x t : ℂ))) ≠ 0)
    (hU0 : U x t + 1 ≠ 0) (hE0 : E (pivEta b lam x t) ≠ 0) (htPow0 : tPow t ≠ 0)
    (hE : ∀ᶠ η : ℝ in nhds (pivEta b lam x t),
      HasDerivAt E (-2 * I * (b : ℂ) * ((η : ℂ) / 2 - (pcF1 δ₁ δ₂ ν η)⁻¹) * E η) η)
    (hUx : ∀ᶠ y in nhds x,
      HasDerivAt (fun z ↦ U z t)
        (2 * (δ₃ * (ν + 1) / 4) * pcF1 δ₁ δ₂ ν (pivEta b lam y t) /
          (Real.sqrt t : ℂ) * U y t) y)
    (hUt : HasDerivAt (fun r ↦ U x r)
      (2 * (δ₃ * (ν + 1) / 4) * ((t : ℂ)⁻¹ + pcF1 δ₁ δ₂ ν (pivEta b lam x t) *
        ((4 * (b : ℂ) * (lam : ℂ) * (Real.sqrt t : ℂ) - (pivEta b lam x t : ℂ)) /
          (2 * (t : ℂ)))) * U x t) t)
    (htPow : HasDerivAt tPow
      (((-1 - (b : ℂ) * δ₁ * δ₂ * ν) / 2) * tPow t / (t : ℂ)) t) :
    IsAKNSSolutionAt (b : ℂ)
      (pivP b lam (δ₃ * (ν + 1) / 4) m (pcF1 δ₁ δ₂ ν) (deriv (pcF1 δ₁ δ₂ ν)) E tPow U)
      (pivQ b lam (δ₃ * (ν + 1) / 4) m (pcF1 δ₁ δ₂ ν) (deriv (pcF1 δ₁ δ₂ ν)) E tPow U)
      x t := by
  have hδ₃_ne : δ₃ ≠ 0 := fun h0 ↦
    zero_ne_one (by rw [← hδ₃, h0, zero_pow two_ne_zero])
  have hA : δ₃ * (ν + 1) / 4 ≠ 0 :=
    div_ne_zero (mul_ne_zero hδ₃_ne hν_succ) (by norm_num)
  rcases pcF1_eventually_derivs ν hb hδ₁ hδ₂ hδ₃ hν hν1 with ⟨hF₁0, hF₁, hF₂⟩
  exact pivSoliton_isAKNSSolutionAt hb ht hA hm hF₁0 hU0 hE0 htPow0 hF₁ hF₂ hE hUx hUt htPow

/-! ### Section 2: Explicit `ν = 2` Parabolic Cylinder Soliton and Non-NLS Theorem -/

private theorem hasDerivAt_ofReal_sq (x : ℝ) :
    HasDerivAt (fun r : ℝ ↦ (r : ℂ) ^ 2) (2 * (x : ℂ)) x := by
  have h := (Complex.ofRealCLM.hasDerivAt (x := x)).mul (Complex.ofRealCLM.hasDerivAt (x := x))
  convert h using 1
  · funext r; simp only [Pi.mul_apply, sq, Complex.ofRealCLM_apply]
  · simp only [Complex.ofRealCLM_apply, Complex.ofReal_one]; ring

private theorem pc_arg_two_sq (η : ℝ) :
    ((Real.sqrt 2 : ℂ) * ((1 / 2 : ℂ) * ((1 : ℂ) + I * 1) * (η : ℂ))) ^ 2 =
      I * (η : ℂ) ^ 2 := by
  have hs2 : ((Real.sqrt 2 : ℂ) ^ 2) = 2 := by
    have h : (Real.sqrt 2) ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
    exact_mod_cast h
  have hI : I ^ 2 = -1 := Complex.I_sq
  linear_combination
    (1 / 4 : ℂ) * ((1 : ℂ) + I) ^ 2 * (η : ℂ) ^ 2 * hs2 + (1 / 2 : ℂ) * (η : ℂ) ^ 2 * hI

private theorem i_mul_sq_sub_real_ne_zero (η : ℝ) {c : ℝ} (hc : c ≠ 0) :
    I * (η : ℂ) ^ 2 - (c : ℂ) ≠ 0 := by
  intro h0
  have hre := congrArg Complex.re h0
  simp only [sub_re, mul_re, I_re, zero_mul, I_im, one_mul, zero_sub, ofReal_re, zero_re] at hre
  have him : ((η : ℂ) ^ 2).im = 0 := by rw [← Complex.ofReal_pow, Complex.ofReal_im]
  rw [him, neg_zero, zero_sub, neg_eq_zero] at hre
  exact hc hre

/-- Explicit rational expression for the `ν = 2` Weber seed `pcF1 1 1 2` at any nonzero `η : ℝ`. -/
theorem pcF1_two_eq {η : ℝ} (hη : η ≠ 0) :
    pcF1 1 1 2 η = 2 * (I * (η : ℂ) ^ 2 - 1) / ((η : ℂ) * (I * (η : ℂ) ^ 2 - 3)) := by
  rw [pcF1_def, show (2 : ℂ) + 1 = 3 by norm_num, parabolicCylinderD_two_eq,
    parabolicCylinderD_three_eq]
  set ζ : ℂ := (Real.sqrt 2 : ℂ) * ((1 / 2 : ℂ) * ((1 : ℂ) + I * 1) * (η : ℂ))
  have hζ2 : ζ ^ 2 = I * (η : ℂ) ^ 2 := pc_arg_two_sq η
  have hηC : (η : ℂ) ≠ 0 := by exact_mod_cast hη
  have hζ_ne : ζ ≠ 0 := fun h0 ↦
    mul_ne_zero Complex.I_ne_zero (pow_ne_zero 2 hηC) (by rw [← hζ2, h0, zero_pow two_ne_zero])
  have hden_ne : I * (η : ℂ) ^ 2 - 3 ≠ 0 := by
    simpa using i_mul_sq_sub_real_ne_zero η (by norm_num : (3 : ℝ) ≠ 0)
  rw [hζ2]
  have hζ_eq : (Real.sqrt 2 : ℂ) * ((1 : ℂ) + I * 1) = 2 * ζ / (η : ℂ) := by
    dsimp only [ζ]; field_simp [hηC]
  rw [hζ_eq]
  field_simp [hηC, hζ_ne, Complex.exp_ne_zero _, hden_ne]

/-- Explicit derivative of the `ν = 2` Weber seed `pcF1 1 1 2` at any nonzero `η : ℝ`. -/
theorem pcF2_two_eq {η : ℝ} (hη : η ≠ 0) :
    deriv (pcF1 1 1 2) η =
      2 * ((η : ℂ) ^ 4 - 3) / ((η : ℂ) ^ 2 * (I * (η : ℂ) ^ 2 - 3) ^ 2) := by
  have hev : pcF1 1 1 2 =ᶠ[nhds η]
      fun r : ℝ ↦ 2 * (I * (r : ℂ) ^ 2 - 1) / ((r : ℂ) * (I * (r : ℂ) ^ 2 - 3)) := by
    filter_upwards [eventually_ne_nhds hη] with r hr; exact pcF1_two_eq hr
  have hηC : (η : ℂ) ≠ 0 := by exact_mod_cast hη
  have hden_ne : I * (η : ℂ) ^ 2 - 3 ≠ 0 := by
    simpa using i_mul_sq_sub_real_ne_zero η (by norm_num : (3 : ℝ) ≠ 0)
  have hN : HasDerivAt (fun r : ℝ ↦ 2 * (I * (r : ℂ) ^ 2 - 1)) (4 * I * (η : ℂ)) η := by
    convert (((hasDerivAt_ofReal_sq η).const_mul I).sub_const 1).const_mul 2 using 1; ring
  have hD : HasDerivAt (fun r : ℝ ↦ (r : ℂ) * (I * (r : ℂ) ^ 2 - 3))
      (3 * I * (η : ℂ) ^ 2 - 3) η := by
    convert (Complex.ofRealCLM.hasDerivAt (x := η)).mul
      (((hasDerivAt_ofReal_sq η).const_mul I).sub_const 3) using 1
    · funext r; simp only [Pi.mul_apply, Complex.ofRealCLM_apply]
    · simp only [Complex.ofRealCLM_apply, Complex.ofReal_one]; ring
  have hquot : HasDerivAt (fun r : ℝ ↦ 2 * (I * (r : ℂ) ^ 2 - 1) /
      ((r : ℂ) * (I * (r : ℂ) ^ 2 - 3)))
      ((4 * I * (η : ℂ) * ((η : ℂ) * (I * (η : ℂ) ^ 2 - 3)) -
        2 * (I * (η : ℂ) ^ 2 - 1) * (3 * I * (η : ℂ) ^ 2 - 3)) /
        ((η : ℂ) * (I * (η : ℂ) ^ 2 - 3)) ^ 2) η :=
    hN.div hD (mul_ne_zero hηC hden_ne)
  rw [hev.deriv_eq, hquot.deriv]
  have hI : I ^ 2 = -1 := Complex.I_sq
  field_simp [hηC, hden_ne]
  linear_combination -2 * (η : ℂ) ^ 4 * hI

/-- Elementary exponential factor `E(η) = i η² - 1` for the `ν = 2` parabolic cylinder soliton. -/
noncomputable def pcTwoE (η : ℝ) : ℂ :=
  I * (η : ℂ) ^ 2 - 1

/-- Unfolding identity for `pcTwoE`. -/
theorem pcTwoE_def (η : ℝ) : pcTwoE η = I * (η : ℂ) ^ 2 - 1 := by rfl

/-- Elementary time-power factor `t^{φ₀/2} = √t` for `φ₀ = 1` in the `ν = 2` soliton. -/
noncomputable def pcTwoTPow (r : ℝ) : ℂ :=
  (Real.sqrt r : ℂ)

/-- Unfolding identity for `pcTwoTPow`. -/
theorem pcTwoTPow_def (r : ℝ) : pcTwoTPow r = (Real.sqrt r : ℂ) := by rfl

/-- Elementary soliton potential `U(x, t) = x (i x² - 3 t)` for the `ν = 2` soliton. -/
noncomputable def pcTwoU (y r : ℝ) : ℂ :=
  (y : ℂ) * (I * (y : ℂ) ^ 2 - 3 * (r : ℂ))

/-- Unfolding identity for `pcTwoU`. -/
theorem pcTwoU_def (y r : ℝ) : pcTwoU y r = (y : ℂ) * (I * (y : ℂ) ^ 2 - 3 * (r : ℂ)) := by rfl

/-- Explicit `ν = 2` parabolic cylinder AKNS field `p` at `δ₁ = δ₂ = δ₃ = 1`, `b = -1`, `λ = 0`. -/
noncomputable def pcTwoP (m : ℂ) (x t : ℝ) : ℂ :=
  pivP (-1) 0 (3 / 4) m (pcF1 1 1 2) (deriv (pcF1 1 1 2)) pcTwoE pcTwoTPow pcTwoU x t

/-- Unfolding identity for `pcTwoP`. -/
theorem pcTwoP_def (m : ℂ) (x t : ℝ) :
    pcTwoP m x t =
      pivP (-1) 0 (3 / 4) m (pcF1 1 1 2) (deriv (pcF1 1 1 2)) pcTwoE pcTwoTPow pcTwoU x t := by
  rfl

/-- Explicit `ν = 2` parabolic cylinder AKNS field `q` at `δ₁ = δ₂ = δ₃ = 1`, `b = -1`, `λ = 0`. -/
noncomputable def pcTwoQ (m : ℂ) (x t : ℝ) : ℂ :=
  pivQ (-1) 0 (3 / 4) m (pcF1 1 1 2) (deriv (pcF1 1 1 2)) pcTwoE pcTwoTPow pcTwoU x t

/-- Unfolding identity for `pcTwoQ`. -/
theorem pcTwoQ_def (m : ℂ) (x t : ℝ) :
    pcTwoQ m x t =
      pivQ (-1) 0 (3 / 4) m (pcF1 1 1 2) (deriv (pcF1 1 1 2)) pcTwoE pcTwoTPow pcTwoU x t := by
  rfl

private theorem pcTwo_pivEta (y r : ℝ) : pivEta (-1) 0 y r = y / Real.sqrt r := by
  rw [pivEta_def]; ring

private theorem pcTwo_parabolicCylinderD_ne_zero {η : ℝ} (hη : η ≠ 0) :
    parabolicCylinderD 2
        ((Real.sqrt 2 : ℂ) * ((1 / 2 : ℂ) * ((1 : ℂ) + I * 1) * (η : ℂ))) ≠ 0 ∧
      parabolicCylinderD (2 + 1)
        ((Real.sqrt 2 : ℂ) * ((1 / 2 : ℂ) * ((1 : ℂ) + I * 1) * (η : ℂ))) ≠ 0 := by
  set ζ : ℂ := (Real.sqrt 2 : ℂ) * ((1 / 2 : ℂ) * ((1 : ℂ) + I * 1) * (η : ℂ))
  have hζ2 : ζ ^ 2 = I * (η : ℂ) ^ 2 := pc_arg_two_sq η
  have hηC : (η : ℂ) ≠ 0 := by exact_mod_cast hη
  have hζ_ne : ζ ≠ 0 := fun h0 ↦
    mul_ne_zero Complex.I_ne_zero (pow_ne_zero 2 hηC) (by rw [← hζ2, h0, zero_pow two_ne_zero])
  have h1 : I * (η : ℂ) ^ 2 - 1 ≠ 0 := by
    simpa using i_mul_sq_sub_real_ne_zero η one_ne_zero
  have h3 : I * (η : ℂ) ^ 2 - 3 ≠ 0 := by
    simpa using i_mul_sq_sub_real_ne_zero η (by norm_num : (3 : ℝ) ≠ 0)
  rw [show (2 : ℂ) + 1 = 3 by norm_num, parabolicCylinderD_two_eq,
    parabolicCylinderD_three_eq, hζ2]
  exact ⟨mul_ne_zero h1 (Complex.exp_ne_zero _),
    mul_ne_zero (mul_ne_zero hζ_ne h3) (Complex.exp_ne_zero _)⟩

private theorem pcTwoU_ne_zero {y t : ℝ} (hy : y ≠ 0) (ht : 0 < t) : pcTwoU y t ≠ 0 := by
  rw [pcTwoU_def]
  have hyC : (y : ℂ) ≠ 0 := by exact_mod_cast hy
  have hden_t : I * (y : ℂ) ^ 2 - 3 * (t : ℂ) ≠ 0 := by
    have h := i_mul_sq_sub_real_ne_zero y (mul_ne_zero (by norm_num : (3 : ℝ) ≠ 0) ht.ne')
    push_cast at h
    exact h
  exact mul_ne_zero hyC hden_t

private theorem pcF1_two_at_pivEta {y t : ℝ} (hy : y ≠ 0) (ht : 0 < t) :
    pcF1 1 1 2 (pivEta (-1) 0 y t) =
      2 * (Real.sqrt t : ℂ) * (I * (y : ℂ) ^ 2 - (t : ℂ)) / pcTwoU y t := by
  have hst : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have hstC : (Real.sqrt t : ℂ) ≠ 0 := by exact_mod_cast hst
  have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hst_sq : (Real.sqrt t : ℂ) ^ 2 = (t : ℂ) := by exact_mod_cast Real.sq_sqrt ht.le
  have hη_ne : pivEta (-1) 0 y t ≠ 0 := by rw [pcTwo_pivEta]; exact div_ne_zero hy hst
  have hyC : (y : ℂ) ≠ 0 := by exact_mod_cast hy
  have hden_t : I * (y : ℂ) ^ 2 - 3 * (t : ℂ) ≠ 0 := by
    have h := i_mul_sq_sub_real_ne_zero y (mul_ne_zero (by norm_num : (3 : ℝ) ≠ 0) ht.ne')
    push_cast at h
    exact h
  rw [pcF1_two_eq hη_ne, pcTwoU_def, pcTwo_pivEta, Complex.ofReal_div, div_pow, hst_sq]
  field_simp [hyC, hstC, htC, hden_t]

/-- The explicit `ν = 2` parabolic cylinder soliton `(pcTwoP m, pcTwoQ m)` solves the AKNS system
with `b = -1` at every point `(x, t)` with `t > 0`, `x ≠ 0`, and `pcTwoU x t + 1 ≠ 0`. -/
theorem pcTwo_isAKNSSolutionAt {m : ℂ} {x t : ℝ} (hm : m ≠ 0) (ht : 0 < t) (hx : x ≠ 0)
    (hU0 : pcTwoU x t + 1 ≠ 0) :
    IsAKNSSolutionAt (-1 : ℂ) (pcTwoP m) (pcTwoQ m) x t := by
  have hst : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have hstC : (Real.sqrt t : ℂ) ≠ 0 := by exact_mod_cast hst
  have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hst_sq : (Real.sqrt t : ℂ) ^ 2 = (t : ℂ) := by exact_mod_cast Real.sq_sqrt ht.le
  have hη0_ne : pivEta (-1) 0 x t ≠ 0 := by rw [pcTwo_pivEta]; exact div_ne_zero hx hst
  rcases pcTwo_parabolicCylinderD_ne_zero hη0_ne with ⟨hν2, hν3⟩
  have hE0 : pcTwoE (pivEta (-1) 0 x t) ≠ 0 := by
    rw [pcTwoE_def]; simpa using i_mul_sq_sub_real_ne_zero (pivEta (-1) 0 x t) one_ne_zero
  have htPow0 : pcTwoTPow t ≠ 0 := by rwa [pcTwoTPow_def]
  have hE : ∀ᶠ η : ℝ in nhds (pivEta (-1) 0 x t),
      HasDerivAt pcTwoE
        (-2 * I * ((-1 : ℝ) : ℂ) * ((η : ℂ) / 2 - (pcF1 1 1 2 η)⁻¹) * pcTwoE η) η := by
    filter_upwards [eventually_ne_nhds hη0_ne] with η hη
    have hηC : (η : ℂ) ≠ 0 := by exact_mod_cast hη
    have hnum_ne : I * (η : ℂ) ^ 2 - 1 ≠ 0 := by
      simpa using i_mul_sq_sub_real_ne_zero η one_ne_zero
    have hden_ne : I * (η : ℂ) ^ 2 - 3 ≠ 0 := by
      simpa using i_mul_sq_sub_real_ne_zero η (by norm_num : (3 : ℝ) ≠ 0)
    have hd : HasDerivAt pcTwoE (2 * I * (η : ℂ)) η := by
      convert ((hasDerivAt_ofReal_sq η).const_mul I).sub_const 1 using 1
      · funext r; exact pcTwoE_def r
      · ring
    convert hd using 1
    rw [pcF1_two_eq hη, pcTwoE_def]; push_cast
    field_simp [hηC, hnum_ne, hden_ne]; ring
  have hUx : ∀ᶠ y in nhds x,
      HasDerivAt (fun z ↦ pcTwoU z t)
        (2 * (1 * ((2 : ℂ) + 1) / 4) * pcF1 1 1 2 (pivEta (-1) 0 y t) /
          (Real.sqrt t : ℂ) * pcTwoU y t) y := by
    filter_upwards [eventually_ne_nhds hx] with y hy
    have hd : HasDerivAt (fun z ↦ pcTwoU z t) (3 * I * (y : ℂ) ^ 2 - 3 * (t : ℂ)) y := by
      convert (Complex.ofRealCLM.hasDerivAt (x := y)).mul
        (((hasDerivAt_ofReal_sq y).const_mul I).sub_const (3 * (t : ℂ))) using 1
      · funext z; simp only [Pi.mul_apply, Complex.ofRealCLM_apply, pcTwoU_def]
      · simp only [Complex.ofRealCLM_apply, Complex.ofReal_one]; ring
    convert hd using 1
    rw [pcF1_two_at_pivEta hy ht]; field_simp [hstC, pcTwoU_ne_zero hy ht]; ring
  have hUt : HasDerivAt (fun r ↦ pcTwoU x r)
      (2 * (1 * ((2 : ℂ) + 1) / 4) * ((t : ℂ)⁻¹ + pcF1 1 1 2 (pivEta (-1) 0 x t) *
        ((4 * ((-1 : ℝ) : ℂ) * ((0 : ℝ) : ℂ) * (Real.sqrt t : ℂ) -
          (pivEta (-1) 0 x t : ℂ)) / (2 * (t : ℂ)))) * pcTwoU x t) t := by
    have hd : HasDerivAt (fun r ↦ pcTwoU x r) (-3 * (x : ℂ)) t := by
      convert (((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (3 : ℂ)).const_sub
        (I * (x : ℂ) ^ 2)).const_mul (x : ℂ) using 1
      · funext r; simp only [Complex.ofRealCLM_apply, pcTwoU_def]
      · simp only [Complex.ofRealCLM_apply, Complex.ofReal_one]; ring
    convert hd using 1
    rw [pcF1_two_at_pivEta hx ht, pcTwo_pivEta, Complex.ofReal_div]
    push_cast
    field_simp [hstC, htC, pcTwoU_ne_zero hx ht]
    rw [pcTwoU_def]; ring
  have htPow : HasDerivAt pcTwoTPow
      (((-1 - ((-1 : ℝ) : ℂ) * 1 * 1 * (2 : ℂ)) / 2) * pcTwoTPow t / (t : ℂ)) t := by
    have hsqrt := (Complex.ofRealCLM.hasDerivAt (x := Real.sqrt t)).scomp t
      (Real.hasDerivAt_sqrt ht.ne')
    convert hsqrt using 1
    · funext r; simp only [Function.comp_def, Complex.ofRealCLM_apply, pcTwoTPow_def]
    · simp only [Complex.real_smul, Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one,
        pcTwoTPow_def]
      push_cast; field_simp [hstC, htC]; rw [hst_sq]; ring
  have hmain := parabolicCylinderSoliton_isAKNSSolutionAt 2 (b := -1) (lam := 0) (x := x) (t := t)
    (δ₁ := 1) (δ₂ := 1) (δ₃ := 1) (m := m) (E := pcTwoE) (tPow := pcTwoTPow) (U := pcTwoU)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ht hm hν2 hν3
    hU0 hE0 htPow0 hE hUx hUt htPow
  have hA_eq : (1 : ℂ) * ((2 : ℂ) + 1) / 4 = 3 / 4 := by norm_num
  have hp_eq : pivP (-1) 0 (1 * ((2 : ℂ) + 1) / 4) m (pcF1 1 1 2) (deriv (pcF1 1 1 2))
      pcTwoE pcTwoTPow pcTwoU = pcTwoP m := by funext y r; rw [hA_eq, pcTwoP_def]
  have hq_eq : pivQ (-1) 0 (1 * ((2 : ℂ) + 1) / 4) m (pcF1 1 1 2) (deriv (pcF1 1 1 2))
      pcTwoE pcTwoTPow pcTwoU = pcTwoQ m := by funext y r; rw [hA_eq, pcTwoQ_def]
  rw [hp_eq, hq_eq] at hmain
  simpa only [Complex.ofReal_neg, Complex.ofReal_one] using hmain

/-- Exact evaluation of the intensity `I = p q` of the `ν = 2` parabolic cylinder soliton at
`(x, t) = (1, 1)`, independent of the nonzero normalization parameter `m`. -/
theorem pcTwo_pq_at_one_one {m : ℂ} (hm : m ≠ 0) :
    pcTwoP m 1 1 * pcTwoQ m 1 1 = -(42 / 25 : ℂ) - (6 / 25 : ℂ) * I := by
  have hη : pivEta (-1) 0 1 1 = 1 := by rw [pcTwo_pivEta]; norm_num
  have hF1 : pcF1 1 1 2 1 = 2 * (I - 1) / (I - 3) := by
    rw [pcF1_two_eq one_ne_zero]; norm_num
  have hF2 : deriv (pcF1 1 1 2) 1 = -4 / (I - 3) ^ 2 := by
    rw [pcF2_two_eq one_ne_zero]; norm_num
  have hU : pcTwoU 1 1 = I - 3 := by rw [pcTwoU_def]; push_cast; ring
  have hE : pcTwoE 1 = I - 1 := by rw [pcTwoE_def]; push_cast; ring
  have htPow : pcTwoTPow 1 = 1 := by rw [pcTwoTPow_def]; norm_num
  have hphase : pivPhase (-1) 0 1 1 = 1 := by rw [pivPhase_def]; simp
  have hIm1 : (I - 1 : ℂ) ≠ 0 := fun h0 ↦ by have := congrArg Complex.re h0; norm_num at this
  have hIm3 : (I - 3 : ℂ) ≠ 0 := fun h0 ↦ by have := congrArg Complex.re h0; norm_num at this
  have hIm2 : (I - 2 : ℂ) ≠ 0 := fun h0 ↦ by have := congrArg Complex.re h0; norm_num at this
  rw [pcTwoP_def, pcTwoQ_def, pivP_def, pivQ_def, hη, hF1, hF2, hU, hE, htPow, hphase]
  have hU1 : (I - 3 : ℂ) + 1 = I - 2 := by ring
  rw [hU1]
  push_cast
  field_simp [hm, hIm1, hIm3, hIm2]
  apply Complex.ext <;> simp [sq] <;> norm_num

/-- The imaginary part of `p q` at `(x, t) = (1, 1)` for the `ν = 2` parabolic cylinder soliton is
strictly nonzero (`-6 / 25`). -/
theorem pcTwo_pq_im_at_one_one {m : ℂ} (hm : m ≠ 0) :
    (pcTwoP m 1 1 * pcTwoQ m 1 1).im = -(6 / 25 : ℝ) := by
  rw [pcTwo_pq_at_one_one hm]
  simp only [sub_im, neg_im, mul_im, I_re, I_im, mul_zero, mul_one]
  norm_num

/-- Non-NLS theorem for the `ν = 2` parabolic cylinder soliton: for every `m ≠ 0`,
`(pcTwoP m, pcTwoQ m)` is a genuine AKNS solution at `(1, 1)` whose intensity `p q` has nonzero
imaginary part, and therefore `q` is not a real multiple of `p^*` (so no focusing or defocusing
NLS reduction holds). -/
theorem parabolicCylinder_akns_not_nls {m : ℂ} (hm : m ≠ 0) :
    IsAKNSSolutionAt (-1 : ℂ) (pcTwoP m) (pcTwoQ m) 1 1 ∧
      (pcTwoP m 1 1 * pcTwoQ m 1 1).im ≠ 0 ∧
      ∀ s : ℝ, pcTwoQ m 1 1 ≠ (s : ℂ) * starRingEnd ℂ (pcTwoP m 1 1) := by
  have hU1 : pcTwoU 1 1 + 1 ≠ 0 := by
    rw [pcTwoU_def]; intro h0; have hre := congrArg Complex.re h0; norm_num at hre
  have hakns : IsAKNSSolutionAt (-1 : ℂ) (pcTwoP m) (pcTwoQ m) 1 1 :=
    pcTwo_isAKNSSolutionAt hm zero_lt_one one_ne_zero hU1
  have him : (pcTwoP m 1 1 * pcTwoQ m 1 1).im ≠ 0 := by
    rw [pcTwo_pq_im_at_one_one hm]; norm_num
  refine ⟨hakns, him, fun s hs ↦ him ?_⟩
  rw [hs]
  have hprod : pcTwoP m 1 1 * ((s : ℂ) * starRingEnd ℂ (pcTwoP m 1 1)) =
      ((s * ‖pcTwoP m 1 1‖ ^ 2 : ℝ) : ℂ) := by
    have hnorm : pcTwoP m 1 1 * starRingEnd ℂ (pcTwoP m 1 1) =
        ((‖pcTwoP m 1 1‖ : ℂ) ^ 2) := by
      rw [Complex.mul_conj']
    push_cast
    linear_combination (s : ℂ) * hnorm
  rw [hprod, Complex.ofReal_im]

/-- The rational seed `F₁(η) = 6 / η` paired with `K(η) = (1/6) i b η²` solves the Case 2
Painlevé IV reduction system `IsPainleveIVReductionAt` (`eq:F`) with `A = 1/12` and `φ₀ = -1`
for every `η ≠ 0`. -/
theorem fEqn_linear_isPainleveIVReductionAt (b : ℂ) {η : ℝ} (hη : η ≠ 0) :
    IsPainleveIVReductionAt b (1 / 12) (-1) (fun u : ℝ ↦ 6 / (u : ℂ))
      (fun u : ℝ ↦ (1 / 6 : ℂ) * I * b * (u : ℂ) ^ 2) η := by
  have hηC : (η : ℂ) ≠ 0 := by exact_mod_cast hη
  have hF₁0 : 6 / (η : ℂ) ≠ 0 := div_ne_zero (by norm_num) hηC
  have hK : HasDerivAt (fun u : ℝ ↦ (1 / 6 : ℂ) * I * b * (u : ℂ) ^ 2)
      (I * b * ((η : ℂ) / 2 - (6 / (η : ℂ))⁻¹)) η := by
    have hd := (hasDerivAt_ofReal_sq η).const_mul ((1 / 6 : ℂ) * I * b)
    convert hd using 1
    field_simp [hηC]
    ring
  have hF₁_ev : ∀ᶠ u : ℝ in nhds η,
      HasDerivAt (fun r : ℝ ↦ 6 / (r : ℂ)) (-6 / (u : ℂ) ^ 2) u := by
    filter_upwards [eventually_ne_nhds hη] with u hu
    have huC : (u : ℂ) ≠ 0 := by exact_mod_cast hu
    have hd := ((Complex.ofRealCLM.hasDerivAt (x := u)).inv huC).const_mul (6 : ℂ)
    convert hd using 1
    · funext r; simp only [Pi.inv_apply, Complex.ofRealCLM_apply, div_eq_mul_inv]
    · simp only [Complex.ofRealCLM_apply, Complex.ofReal_one]; field_simp [huC]
  have hderiv_ev : deriv (fun r : ℝ ↦ 6 / (r : ℂ)) =ᶠ[nhds η]
      fun u : ℝ ↦ -6 / (u : ℂ) ^ 2 := by
    filter_upwards [hF₁_ev] with u hu
    exact hu.deriv
  have hF₂ : HasDerivAt (deriv (fun r : ℝ ↦ 6 / (r : ℂ))) (12 / (η : ℂ) ^ 3) η := by
    have hd : HasDerivAt (fun u : ℝ ↦ -6 / (u : ℂ) ^ 2) (12 / (η : ℂ) ^ 3) η := by
      have hpow : HasDerivAt (fun u : ℝ ↦ (u : ℂ) ^ 2) (2 * (η : ℂ)) η := hasDerivAt_ofReal_sq η
      have hinv := (hpow.inv (pow_ne_zero 2 hηC)).const_mul (-6 : ℂ)
      convert hinv using 1
      · funext u; simp only [Pi.inv_apply, div_eq_mul_inv]
      · field_simp [hηC]; ring
    exact hd.congr_of_eventuallyEq hderiv_ev
  rw [isPainleveIVReductionAt_def]
  refine ⟨hF₁0, -6 / (η : ℂ) ^ 2, 12 / (η : ℂ) ^ 3, hK, hF₁_ev.self_of_nhds, hF₂, ?_⟩
  have hI : I ^ 2 = -1 := Complex.I_sq
  field_simp [hηC]
  ring_nf
  simp only [hI]
  ring

/-- Non-vacuity witness for `pivSoliton_of_exp_log`: the rational seed `F(η) = 6 ln η`,
`F₁(η) = 6 / η`, `K(η) = (1/6) i η²` at `(b, λ, A, m, φ₀, x, t) = (1, 0, 1/12, 1, -1, 1, 1)`
simultaneously inhabits every hypothesis of `pivSoliton_of_exp_log` and produces an exact
AKNS solution. -/
theorem pivSoliton_of_exp_log_nonvacuous :
    let F : ℝ → ℂ := fun η ↦ 6 * (Real.log η : ℂ);
    let F₁ : ℝ → ℂ := fun η ↦ 6 / (η : ℂ);
    let K : ℝ → ℂ := fun η ↦ (1 / 6 : ℂ) * I * (η : ℂ) ^ 2;
    (1 : ℝ) ^ 2 = 1 ∧ (0 : ℝ) < 1 ∧ (1 / 12 : ℂ) ≠ 0 ∧ (1 : ℂ) ≠ 0 ∧
    (∀ᶠ η : ℝ in nhds (pivEta 1 0 1 1), HasDerivAt F (F₁ η) η) ∧
    (∀ᶠ η : ℝ in nhds (pivEta 1 0 1 1), IsPainleveIVReductionAt 1 (1 / 12) (-1) F₁ K η) ∧
    Complex.cosh ((1 / 12 : ℂ) * (Complex.log ((1 : ℝ) : ℂ) + F (pivEta 1 0 1 1))) ≠ 0 := by
  intro F F₁ K
  have hη1 : pivEta 1 0 1 1 = 1 := by rw [pivEta_def]; norm_num
  have hpos : ∀ᶠ η : ℝ in nhds (pivEta 1 0 1 1), (0 : ℝ) < η := by
    rw [hη1]; exact eventually_gt_nhds zero_lt_one
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · filter_upwards [hpos] with η hη
    have hηC : (η : ℂ) ≠ 0 := by exact_mod_cast hη.ne'
    have hlog :=
      (Complex.ofRealCLM.hasDerivAt (x := Real.log η)).scomp η (Real.hasDerivAt_log hη.ne')
    have hd := hlog.const_mul (6 : ℂ)
    convert hd using 1
    · funext r; simp only [Function.comp_def, Complex.ofRealCLM_apply, F]
    · simp only [Complex.real_smul, Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one,
        Complex.ofReal_inv, F₁]
      field_simp [hηC]
  · filter_upwards [hpos] with η hη
    simpa only [mul_one, F₁, K] using fEqn_linear_isPainleveIVReductionAt 1 hη.ne'
  · rw [hη1]; dsimp only [F]
    simp only [Complex.ofReal_one, Complex.log_one, Real.log_one, Complex.ofReal_zero,
      zero_add, mul_zero, Complex.cosh_zero]
    exact one_ne_zero

end Papers.arxiv_2602_04498

end
