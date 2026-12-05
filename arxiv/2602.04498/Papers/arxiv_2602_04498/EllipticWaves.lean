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

public import Papers.arxiv_2602_04498.EllipticSolitons
public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Case 1 NLS Reality Reduction and Jacobi Elliptic Waves

This module formalizes Section 3.1 of Man Jia, Xia-Zhi Hao, Ruo-Xia Yao, Fa-Ren Wang, and S. Y.
Lou, *Painlevé solitons of AKNS system and irrational algebraic solitons of NLS equations*
(`arXiv:2602.04498v3`, `NLSE.tex:191–218`), using standard Lean axioms only.

## Main declarations
- `Papers.«arxiv-2602.04498».ellipticSoliton_reality_forces_b_eq_one`, `ellipticSoliton_conj_eq`,
  `ellipticSoliton_isNLSSolutionAt`: the `q = p^*` reality reduction to focusing NLS
  (`NLSE.tex:192`).
- `Papers.«arxiv-2602.04498».rcDelta`, `rcGamma`, `rcPhi0`, `rcC1`, `rcA2`, `rcLam`, `rcK2`,
  `ellipticWaveH`: explicit Jacobi `cn²` elliptic wave and repaired parameter relations
  (`eq:rc`–`eq:rcn`) using canonical `TauCeti.Real.jacobiCn`.
- `Papers.«arxiv-2602.04498».hasDerivAt_ellipticWaveH`, `ellipticWaveH_satisfies_quarticODE`,
  `hasDerivAt_ellipticWaveH_deriv`, `ellipticWaveH_isEllipticReductionAt`,
  `ellipticWaveH_isNLSSolutionAt`, `ellipticWaveH_isNLSSolutionAt_witness`: derivative formulas,
  verification of the quartic reduction ODE (`eq:Hx`), and end-to-end global focusing NLS
  elliptic soliton witness.
- `Papers.«arxiv-2602.04498».eq_rc_literal_counterexample` and
  `Papers.«arxiv-2602.04498».ellipticWaveH_nonvacuous`: counterexample to the literal printed
  denominators of `eq:rc` (`NLSE.tex:201–208`) and a joint real non-vacuity witness.
-/

public section

namespace Papers.arxiv_2602_04498

open Complex Filter Topology TauCeti.Real

/-! ### Part 1: NLS Reality Reduction (`NLSE.tex:192`) -/

/-- For real nonzero `A, x₀` and `b ∈ {±1}`, the reality condition `A⁴ x₀² - b m² = 0` forces
`b = 1` (the focusing NLS sign). -/
theorem ellipticSoliton_reality_forces_b_eq_one {b A x₀ m : ℝ}
    (hb : b ^ 2 = 1) (hA : A ≠ 0) (hx₀ : x₀ ≠ 0) (hcond : A ^ 4 * x₀ ^ 2 - b * m ^ 2 = 0) :
    b = 1 := by
  rcases sq_eq_one_iff.mp hb with rfl | rfl
  · rfl
  · exfalso
    have hpos : 0 < A ^ 4 * x₀ ^ 2 := by positivity
    have hnn : 0 ≤ m ^ 2 := sq_nonneg m
    linarith

private theorem deriv_ofReal_comp (f : ℝ → ℝ) (ξ : ℝ) :
    deriv (fun u ↦ (f u : ℂ)) ξ = ((deriv f ξ : ℝ) : ℂ) := by
  by_cases hf : DifferentiableAt ℝ f ξ
  · have h1 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt ξ hf.hasDerivAt
    simpa only [Function.comp_def, Complex.ofRealCLM_apply] using h1.deriv
  · have hcf : ¬ DifferentiableAt ℝ (fun u ↦ (f u : ℂ)) ξ := by
      intro hc
      apply hf
      have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt ξ hc.hasDerivAt
      simpa only [Function.comp_def, Complex.reCLM_apply, Complex.ofReal_re] using
        h2.differentiableAt
    rw [deriv_zero_of_not_differentiableAt hf, deriv_zero_of_not_differentiableAt hcf, ofReal_zero]

private theorem conj_tanh_ofReal (r : ℝ) :
    starRingEnd ℂ (Complex.tanh (r : ℂ)) = Complex.tanh (r : ℂ) := by
  rw [Complex.tanh_eq_sinh_div_cosh, map_div₀, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh,
    Complex.conj_ofReal, Complex.conj_ofReal]

/-- Under the reality conditions of Section 3.1 (`b = 1`, `A⁴ x₀² = m²`, real `x₀, A, m, λ, F, H`,
and purely imaginary `φ₀, K`), we have `q = p^*` everywhere. -/
theorem ellipticSoliton_conj_eq {x₀ A m lam phi₀_im : ℝ} {F_r K_im H_r : ℝ → ℝ}
    (hx₀ : x₀ ≠ 0) (hA : A ≠ 0) (hm : m ≠ 0) (hreal : A ^ 4 * x₀ ^ 2 = m ^ 2) (x t : ℝ) :
    ellipticQ 1 x₀ (A : ℂ) (lam : ℂ) (I * (phi₀_im : ℂ)) (m : ℂ)
      (fun u ↦ (F_r u : ℂ)) (fun u ↦ I * (K_im u : ℂ)) (fun u ↦ (H_r u : ℂ)) x t =
      starRingEnd ℂ (ellipticP 1 x₀ (A : ℂ) (lam : ℂ) (I * (phi₀_im : ℂ)) (m : ℂ)
        (fun u ↦ (F_r u : ℂ)) (fun u ↦ I * (K_im u : ℂ)) (fun u ↦ (H_r u : ℂ)) x t) := by
  rw [ellipticQ_def, ellipticP_def, deriv_ofReal_comp]
  have hzeta : (A : ℂ) * ((F_r (x + x₀ * t) : ℂ) - (x₀ : ℂ) * (t : ℂ)) =
      ((A * (F_r (x + x₀ * t) - x₀ * t) : ℝ) : ℂ) := by push_cast; ring
  rw [hzeta]
  simp only [map_mul, map_div₀, map_sub, map_add, map_neg, map_pow, map_one, map_ofNat,
    Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_conj, conj_tanh_ofReal]
  have hpref : (1 * (m : ℂ)) / ((x₀ : ℂ) * (A : ℂ) ^ 2 * (H_r (x + x₀ * t) : ℂ)) =
      ((A : ℂ) ^ 2 * (x₀ : ℂ)) / ((m : ℂ) * (H_r (x + x₀ * t) : ℂ)) := by
    by_cases hH : (H_r (x + x₀ * t) : ℂ) = 0
    · simp only [hH, mul_zero, div_zero]
    · have hrealC : (A : ℂ) ^ 4 * (x₀ : ℂ) ^ 2 = (m : ℂ) ^ 2 := by exact_mod_cast hreal
      have hxC : (x₀ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx₀
      have hAC : (A : ℂ) ≠ 0 := ofReal_ne_zero.mpr hA
      have hmC : (m : ℂ) ≠ 0 := ofReal_ne_zero.mpr hm
      field_simp [hxC, hAC, hmC, hH]
      linear_combination -hrealC
  rw [hpref]
  have hE : Complex.exp (-(-I * (phi₀_im : ℂ)) * (t : ℂ) - -I * (K_im (x + x₀ * t) : ℂ)) =
      Complex.exp (I * (phi₀_im : ℂ) * (t : ℂ) + I * (K_im (x + x₀ * t) : ℂ)) := by
    congr 1; ring
  rw [hE]
  ring

/-- Case 1 elliptic soliton `p` solves the focusing NLS equation (`eq:nls`, `b = 1`) under the
reality conditions of Section 3.1. -/
theorem ellipticSoliton_isNLSSolutionAt {x₀ A c₁ m lam phi₀_im : ℝ} {F_r K_im H_r : ℝ → ℝ}
    {x t : ℝ}
    (hx₀ : x₀ ≠ 0) (hA : A ≠ 0) (hm : m ≠ 0) (hreal : A ^ 4 * x₀ ^ 2 = m ^ 2)
    (hred : ∀ᶠ u in nhds (x + x₀ * t),
      IsEllipticReductionAt 1 (x₀ : ℂ) (A : ℂ) (c₁ : ℂ) (lam : ℂ) (I * (phi₀_im : ℂ))
        (fun v ↦ (F_r v : ℂ)) (fun v ↦ I * (K_im v : ℂ)) (fun v ↦ (H_r v : ℂ)) u)
    (hH'' : ∀ᶠ u in nhds (x + x₀ * t),
      HasDerivAt (deriv (fun v ↦ (H_r v : ℂ)))
        (ellipticQuarticHalfDeriv 1 (x₀ : ℂ) (A : ℂ) (c₁ : ℂ) (lam : ℂ) (I * (phi₀_im : ℂ))
          (H_r u : ℂ)) u) :
    IsNLSSolutionAt 1
      (ellipticP 1 x₀ (A : ℂ) (lam : ℂ) (I * (phi₀_im : ℂ)) (m : ℂ)
        (fun u ↦ (F_r u : ℂ)) (fun u ↦ I * (K_im u : ℂ)) (fun u ↦ (H_r u : ℂ))) x t := by
  have hcosh : Complex.cosh ((A : ℂ) * ((F_r (x + x₀ * t) : ℂ) - (x₀ : ℂ) * (t : ℂ))) ≠ 0 := by
    have hzeta : (A : ℂ) * ((F_r (x + x₀ * t) : ℂ) - (x₀ : ℂ) * (t : ℂ)) =
        ((A * (F_r (x + x₀ * t) - x₀ * t) : ℝ) : ℂ) := by push_cast; ring
    rw [hzeta, ← Complex.ofReal_cosh]
    exact ofReal_ne_zero.mpr (ne_of_gt (Real.cosh_pos _))
  have hakns := ellipticSoliton_isAKNSSolutionAt (by norm_num) (ofReal_ne_zero.mpr hx₀)
    (ofReal_ne_zero.mpr hA) (ofReal_ne_zero.mpr hm) hred hH'' hcosh
  have hq : ellipticQ 1 x₀ (A : ℂ) (lam : ℂ) (I * (phi₀_im : ℂ)) (m : ℂ)
      (fun u ↦ (F_r u : ℂ)) (fun u ↦ I * (K_im u : ℂ)) (fun u ↦ (H_r u : ℂ)) =
      fun y r ↦ starRingEnd ℂ (ellipticP 1 x₀ (A : ℂ) (lam : ℂ) (I * (phi₀_im : ℂ)) (m : ℂ)
        (fun u ↦ (F_r u : ℂ)) (fun u ↦ I * (K_im u : ℂ)) (fun u ↦ (H_r u : ℂ)) y r) := by
    funext y r
    exact ellipticSoliton_conj_eq hx₀ hA hm hreal y r
  rw [hq] at hakns
  exact (isAKNSSolutionAt_conj_iff_isNLSSolutionAt 1 _ x t).mp hakns

/-! ### Part 2: Explicit Jacobi `cn²` Elliptic Wave Solution (`eq:rc`–`eq:rcn`) -/

/-- Determinant parameter `Δ = a₀ a₃ - a₁ a₂` in (`eq:rc`). -/
def rcDelta (a₀ a₁ a₂ a₃ : ℝ) : ℝ :=
  a₀ * a₃ - a₁ * a₂

/-- Auxiliary polynomial `Γ = 2 a₂ a₃ (a₀ + a₁) + a₀ a₃² + a₁ a₂²` in (`eq:rc`). -/
def rcGamma (a₀ a₁ a₂ a₃ : ℝ) : ℝ :=
  2 * a₂ * a₃ * (a₀ + a₁) + a₀ * a₃ ^ 2 + a₁ * a₂ ^ 2

/-- Repaired phase-rate parameter `φ₀` in (`eq:rc`, with denominator `4 (a₀ + a₁)` on `d²`). -/
noncomputable def rcPhi0 (b a₀ a₁ a₂ a₃ x₀ d : ℝ) : ℂ :=
  let Δ : ℝ := rcDelta a₀ a₁ a₂ a₃
  I * (b : ℂ) * ((x₀ ^ 2 / 2 -
    (3 * a₀ ^ 2 + 3 * a₁ ^ 2 + 2 * a₀ * a₁) / (8 * a₀ ^ 2 * a₁ ^ 2 * (a₀ + a₁) ^ 2) *
      x₀ ^ 2 * Δ ^ 2 +
    (a₀ - a₁) / (4 * (a₀ + a₁)) * d ^ 2 -
    3 * a₀ ^ 2 * a₁ ^ 2 / (8 * x₀ ^ 2 * Δ ^ 2) * d ^ 4 : ℝ) : ℂ)

/-- Repaired cubic coefficient `c₁` in (`eq:rc`, with denominator `a₀ a₁ (a₀ + a₁)²`). -/
noncomputable def rcC1 (a₀ a₁ a₂ a₃ x₀ d : ℝ) : ℝ :=
  let Δ : ℝ := rcDelta a₀ a₁ a₂ a₃
  let Γ : ℝ := rcGamma a₀ a₁ a₂ a₃
  4 * d ^ 2 * Γ / (Δ * (a₀ + a₁)) +
    4 * x₀ ^ 2 * (a₂ + a₃) / (a₀ * a₁ * (a₀ + a₁) ^ 2) * (Γ + a₂ * a₃ * (a₀ + a₁))

/-- Soliton amplitude parameter `A²` in (`eq:rc`). -/
noncomputable def rcA2 (a₀ a₁ a₂ a₃ x₀ d : ℝ) : ℝ :=
  let Δ : ℝ := rcDelta a₀ a₁ a₂ a₃
  (-a₂) * a₃ * (a₂ + a₃) * d ^ 2 / ((a₀ + a₁) * Δ) -
    a₂ * a₃ * x₀ ^ 2 * (a₂ + a₃) ^ 2 / (a₀ * a₁ * (a₀ + a₁) ^ 2)

/-- Repaired spectral parameter `λ` in (`eq:rc`, with denominator `4 a₀ a₁ (a₀ + a₁)`). -/
noncomputable def rcLam (b a₀ a₁ a₂ a₃ x₀ d : ℝ) : ℝ :=
  let Δ : ℝ := rcDelta a₀ a₁ a₂ a₃
  b * x₀ / (2 * a₀) * (a₀ - 2 * a₂) - b * a₀ * a₁ * d ^ 2 / (4 * x₀ * Δ) -
    b * x₀ * (a₀ + 3 * a₁) * Δ / (4 * a₀ * a₁ * (a₀ + a₁))

/-- Elliptic modulus squared `k²` in (`eq:rc`). -/
noncomputable def rcK2 (a₀ a₁ a₂ a₃ x₀ d : ℝ) : ℝ :=
  let Δ : ℝ := rcDelta a₀ a₁ a₂ a₃
  a₁ / (a₀ + a₁) - x₀ ^ 2 * Δ ^ 2 / (a₀ * a₁ * d ^ 2 * (a₀ + a₁) ^ 2)

/-- Explicit Jacobi `cn²` elliptic periodic wave (`eq:rcn`). -/
noncomputable def ellipticWaveH (a₀ a₁ a₂ a₃ d k : ℝ) (ξ : ℝ) : ℝ :=
  (a₁ * (TauCeti.Real.jacobiCn k (d * ξ)) ^ 2 + a₀) /
    (a₃ * (TauCeti.Real.jacobiCn k (d * ξ)) ^ 2 + a₂)

theorem rcDelta_def (a₀ a₁ a₂ a₃ : ℝ) : rcDelta a₀ a₁ a₂ a₃ = a₀ * a₃ - a₁ * a₂ := by rfl

theorem rcGamma_def (a₀ a₁ a₂ a₃ : ℝ) :
    rcGamma a₀ a₁ a₂ a₃ = 2 * a₂ * a₃ * (a₀ + a₁) + a₀ * a₃ ^ 2 + a₁ * a₂ ^ 2 := by rfl

theorem rcPhi0_def (b a₀ a₁ a₂ a₃ x₀ d : ℝ) :
    rcPhi0 b a₀ a₁ a₂ a₃ x₀ d =
      I * (b : ℂ) * ((x₀ ^ 2 / 2 -
        (3 * a₀ ^ 2 + 3 * a₁ ^ 2 + 2 * a₀ * a₁) / (8 * a₀ ^ 2 * a₁ ^ 2 * (a₀ + a₁) ^ 2) *
          x₀ ^ 2 * rcDelta a₀ a₁ a₂ a₃ ^ 2 +
        (a₀ - a₁) / (4 * (a₀ + a₁)) * d ^ 2 -
        3 * a₀ ^ 2 * a₁ ^ 2 / (8 * x₀ ^ 2 * rcDelta a₀ a₁ a₂ a₃ ^ 2) * d ^ 4 : ℝ) : ℂ) := by
  rfl

theorem rcC1_def (a₀ a₁ a₂ a₃ x₀ d : ℝ) :
    rcC1 a₀ a₁ a₂ a₃ x₀ d =
      4 * d ^ 2 * rcGamma a₀ a₁ a₂ a₃ / (rcDelta a₀ a₁ a₂ a₃ * (a₀ + a₁)) +
        4 * x₀ ^ 2 * (a₂ + a₃) / (a₀ * a₁ * (a₀ + a₁) ^ 2) *
          (rcGamma a₀ a₁ a₂ a₃ + a₂ * a₃ * (a₀ + a₁)) := by
  rfl

theorem rcA2_def (a₀ a₁ a₂ a₃ x₀ d : ℝ) :
    rcA2 a₀ a₁ a₂ a₃ x₀ d =
      (-a₂) * a₃ * (a₂ + a₃) * d ^ 2 / ((a₀ + a₁) * rcDelta a₀ a₁ a₂ a₃) -
        a₂ * a₃ * x₀ ^ 2 * (a₂ + a₃) ^ 2 / (a₀ * a₁ * (a₀ + a₁) ^ 2) := by
  rfl

theorem rcLam_def (b a₀ a₁ a₂ a₃ x₀ d : ℝ) :
    rcLam b a₀ a₁ a₂ a₃ x₀ d =
      b * x₀ / (2 * a₀) * (a₀ - 2 * a₂) -
        b * a₀ * a₁ * d ^ 2 / (4 * x₀ * rcDelta a₀ a₁ a₂ a₃) -
        b * x₀ * (a₀ + 3 * a₁) * rcDelta a₀ a₁ a₂ a₃ / (4 * a₀ * a₁ * (a₀ + a₁)) := by
  rfl

theorem rcK2_def (a₀ a₁ a₂ a₃ x₀ d : ℝ) :
    rcK2 a₀ a₁ a₂ a₃ x₀ d =
      a₁ / (a₀ + a₁) - x₀ ^ 2 * rcDelta a₀ a₁ a₂ a₃ ^ 2 / (a₀ * a₁ * d ^ 2 * (a₀ + a₁) ^ 2) := by
  rfl

theorem ellipticWaveH_def (a₀ a₁ a₂ a₃ d k ξ : ℝ) :
    ellipticWaveH a₀ a₁ a₂ a₃ d k ξ =
      (a₁ * (TauCeti.Real.jacobiCn k (d * ξ)) ^ 2 + a₀) /
        (a₃ * (TauCeti.Real.jacobiCn k (d * ξ)) ^ 2 + a₂) := by
  rfl

/-- Explicit derivative of the Jacobi `cn²` elliptic wave (`eq:rcn`). -/
theorem hasDerivAt_ellipticWaveH {a₀ a₁ a₂ a₃ d k ξ : ℝ} (hk : k ^ 2 < 1)
    (hden : a₃ * (TauCeti.Real.jacobiCn k (d * ξ)) ^ 2 + a₂ ≠ 0) :
    HasDerivAt (ellipticWaveH a₀ a₁ a₂ a₃ d k)
      (2 * d * rcDelta a₀ a₁ a₂ a₃ * TauCeti.Real.jacobiCn k (d * ξ) *
        TauCeti.Real.jacobiSn k (d * ξ) * TauCeti.Real.jacobiDn k (d * ξ) /
        (a₃ * (TauCeti.Real.jacobiCn k (d * ξ)) ^ 2 + a₂) ^ 2) ξ := by
  have hlin : HasDerivAt (fun u : ℝ ↦ d * u) d ξ := by
    simpa only [mul_one] using (hasDerivAt_id' ξ).const_mul d
  have hcn : HasDerivAt (fun u : ℝ ↦ TauCeti.Real.jacobiCn k (d * u))
      (-TauCeti.Real.jacobiSn k (d * ξ) * TauCeti.Real.jacobiDn k (d * ξ) * d) ξ :=
    (TauCeti.Real.hasDerivAt_jacobiCn hk (d * ξ)).comp ξ hlin
  have hcn2 : HasDerivAt (fun u : ℝ ↦ (TauCeti.Real.jacobiCn k (d * u)) ^ 2)
      (-2 * d * TauCeti.Real.jacobiCn k (d * ξ) *
        TauCeti.Real.jacobiSn k (d * ξ) * TauCeti.Real.jacobiDn k (d * ξ)) ξ := by
    convert hcn.fun_pow 2 using 1; ring
  have hnum := (hcn2.const_mul a₁).add_const a₀
  have hden' := (hcn2.const_mul a₃).add_const a₂
  have hdiv := hnum.fun_div hden' hden
  have hfun : (fun u ↦ (a₁ * TauCeti.Real.jacobiCn k (d * u) ^ 2 + a₀) /
      (a₃ * TauCeti.Real.jacobiCn k (d * u) ^ 2 + a₂)) = ellipticWaveH a₀ a₁ a₂ a₃ d k := by
    funext u; exact (ellipticWaveH_def a₀ a₁ a₂ a₃ d k u).symm
  rw [hfun] at hdiv
  convert hdiv using 1
  rw [rcDelta_def]
  ring

/-- The Jacobi `cn²` elliptic wave (`eq:rcn`) with repaired parameters (`eq:rc`) satisfies the
exact quartic ODE (`eq:Hx`). -/
theorem ellipticWaveH_satisfies_quarticODE {b a₀ a₁ a₂ a₃ x₀ d k A ξ : ℝ}
    (hb : b ^ 2 = 1) (ha₀ : a₀ ≠ 0) (ha₁ : a₁ ≠ 0) (ha₀₁ : a₀ + a₁ ≠ 0)
    (hΔ : rcDelta a₀ a₁ a₂ a₃ ≠ 0) (hx₀ : x₀ ≠ 0) (hd : d ≠ 0)
    (hk : k ^ 2 < 1) (hk2 : k ^ 2 = rcK2 a₀ a₁ a₂ a₃ x₀ d)
    (hA2 : A ^ 2 = rcA2 a₀ a₁ a₂ a₃ x₀ d)
    (hden : a₃ * (TauCeti.Real.jacobiCn k (d * ξ)) ^ 2 + a₂ ≠ 0) :
    ((deriv (ellipticWaveH a₀ a₁ a₂ a₃ d k) ξ : ℝ) : ℂ) ^ 2 =
      ellipticQuartic (b : ℂ) (x₀ : ℂ) (A : ℂ) (rcC1 a₀ a₁ a₂ a₃ x₀ d : ℂ)
        (rcLam b a₀ a₁ a₂ a₃ x₀ d : ℂ) (rcPhi0 b a₀ a₁ a₂ a₃ x₀ d)
        (ellipticWaveH a₀ a₁ a₂ a₃ d k ξ : ℂ) := by
  have hdH := (hasDerivAt_ellipticWaveH (a₀ := a₀) (a₁ := a₁) hk hden).deriv
  rw [hdH, ellipticQuartic_def, rcPhi0_def]
  have hIb : ∀ r : ℝ, I * (b : ℂ) * (I * (b : ℂ) * (r : ℂ)) = -(r : ℂ) := fun r ↦ by
    have hbC : (b : ℂ) ^ 2 = 1 := by exact_mod_cast hb
    calc I * (b : ℂ) * (I * (b : ℂ) * (r : ℂ))
        = (I ^ 2 * (b : ℂ) ^ 2) * (r : ℂ) := by ring
      _ = -(r : ℂ) := by rw [Complex.I_sq, hbC]; ring
  rw [hIb]
  suffices hreal :
      (2 * d * rcDelta a₀ a₁ a₂ a₃ * TauCeti.Real.jacobiCn k (d * ξ) *
        TauCeti.Real.jacobiSn k (d * ξ) * TauCeti.Real.jacobiDn k (d * ξ) /
        (a₃ * TauCeti.Real.jacobiCn k (d * ξ) ^ 2 + a₂) ^ 2) ^ 2 =
      4 * A ^ 2 * ellipticWaveH a₀ a₁ a₂ a₃ d k ξ ^ 4 +
        rcC1 a₀ a₁ a₂ a₃ x₀ d * ellipticWaveH a₀ a₁ a₂ a₃ d k ξ ^ 3 +
        4 * (6 * b * x₀ * rcLam b a₀ a₁ a₂ a₃ x₀ d -
          (x₀ ^ 2 / 2 -
            (3 * a₀ ^ 2 + 3 * a₁ ^ 2 + 2 * a₀ * a₁) / (8 * a₀ ^ 2 * a₁ ^ 2 * (a₀ + a₁) ^ 2) *
              x₀ ^ 2 * rcDelta a₀ a₁ a₂ a₃ ^ 2 +
            (a₀ - a₁) / (4 * (a₀ + a₁)) * d ^ 2 -
            3 * a₀ ^ 2 * a₁ ^ 2 / (8 * x₀ ^ 2 * rcDelta a₀ a₁ a₂ a₃ ^ 2) * d ^ 4) -
          6 * rcLam b a₀ a₁ a₂ a₃ x₀ d ^ 2 - x₀ ^ 2) * ellipticWaveH a₀ a₁ a₂ a₃ d k ξ ^ 2 +
        8 * x₀ * (x₀ - 2 * b * rcLam b a₀ a₁ a₂ a₃ x₀ d) * ellipticWaveH a₀ a₁ a₂ a₃ d k ξ -
        4 * x₀ ^ 2 by
    have hC := congrArg (fun r : ℝ ↦ (r : ℂ)) hreal
    simpa only [ofReal_pow, ofReal_sub, ofReal_add, ofReal_mul, ofReal_neg, ofReal_ofNat,
      sub_eq_add_neg] using hC
  have hsn2 : TauCeti.Real.jacobiSn k (d * ξ) ^ 2 = 1 - TauCeti.Real.jacobiCn k (d * ξ) ^ 2 := by
    linarith [TauCeti.Real.jacobiSn_sq_add_jacobiCn_sq k (d * ξ)]
  have hdn2 : TauCeti.Real.jacobiDn k (d * ξ) ^ 2 =
      1 - k ^ 2 * (1 - TauCeti.Real.jacobiCn k (d * ξ) ^ 2) := by
    rw [TauCeti.Real.jacobiDn_sq (le_of_lt hk), hsn2]
  have hlhs : (2 * d * rcDelta a₀ a₁ a₂ a₃ * TauCeti.Real.jacobiCn k (d * ξ) *
      TauCeti.Real.jacobiSn k (d * ξ) * TauCeti.Real.jacobiDn k (d * ξ) /
      (a₃ * TauCeti.Real.jacobiCn k (d * ξ) ^ 2 + a₂) ^ 2) ^ 2 =
      4 * d ^ 2 * rcDelta a₀ a₁ a₂ a₃ ^ 2 * TauCeti.Real.jacobiCn k (d * ξ) ^ 2 *
        (1 - TauCeti.Real.jacobiCn k (d * ξ) ^ 2) *
        (1 - rcK2 a₀ a₁ a₂ a₃ x₀ d * (1 - TauCeti.Real.jacobiCn k (d * ξ) ^ 2)) /
        (a₃ * TauCeti.Real.jacobiCn k (d * ξ) ^ 2 + a₂) ^ 4 := by
    calc _ = 4 * d ^ 2 * rcDelta a₀ a₁ a₂ a₃ ^ 2 * TauCeti.Real.jacobiCn k (d * ξ) ^ 2 *
          TauCeti.Real.jacobiSn k (d * ξ) ^ 2 * TauCeti.Real.jacobiDn k (d * ξ) ^ 2 /
          (a₃ * TauCeti.Real.jacobiCn k (d * ξ) ^ 2 + a₂) ^ 4 := by
            rw [div_pow, ← pow_mul]; ring
      _ = _ := by rw [hsn2, hdn2, hk2]
  rw [hlhs, hA2, ellipticWaveH_def, rcA2_def, rcC1_def, rcLam_def, rcK2_def, rcGamma_def]
  clear hdH hsn2 hdn2 hlhs hA2 hk2 hk hIb
  generalize TauCeti.Real.jacobiCn k (d * ξ) ^ 2 = J at hden ⊢
  generalize hDeq : a₃ * J + a₂ = D at hden ⊢
  generalize hΔeq : rcDelta a₀ a₁ a₂ a₃ = Δ at hΔ ⊢
  rcases sq_eq_one_iff.mp hb with rfl | rfl <;>
    · field_simp [ha₀, ha₁, ha₀₁, hΔ, hx₀, hd, hden]
      rw [← hDeq, ← hΔeq, rcDelta_def]
      ring

/-- Concrete counterexample showing that the literal printed denominators of `eq:rc`
(`NLSE.tex:201–208`) fail the quartic ODE (`eq:Hx`) at `ξ = 0` for the non-degenerate elliptic
parameters `(a₀, a₁, a₂, a₃, x₀, d, b, k, A) = (1, 3, 3, 3, 1, 2, 1, 3/4, 3/2)`. -/
theorem eq_rc_literal_counterexample :
    let a₀ : ℝ := 1; let a₁ : ℝ := 3; let a₂ : ℝ := 3; let a₃ : ℝ := 3
    let x₀ : ℝ := 1; let d : ℝ := 2; let b : ℝ := 1
    let k : ℝ := 3 / 4; let A : ℝ := 3 / 2
    let Δ : ℝ := rcDelta a₀ a₁ a₂ a₃
    let Γ : ℝ := rcGamma a₀ a₁ a₂ a₃
    let phi0_lit : ℂ := I * (b : ℂ) * ((x₀ ^ 2 / 2 -
      (3 * a₀ ^ 2 + 3 * a₁ ^ 2 + 2 * a₀ * a₁) / (8 * a₀ ^ 2 * a₁ ^ 2 * (a₀ + a₁) ^ 2) *
        x₀ ^ 2 * Δ ^ 2 +
      (a₀ - a₁) / (a₀ + a₁) * d ^ 2 -
      3 * a₀ ^ 2 * a₁ ^ 2 / (8 * x₀ ^ 2 * Δ ^ 2) * d ^ 4 : ℝ) : ℂ)
    let c1_lit : ℝ := 4 * d ^ 2 * Γ / (Δ * (a₀ + a₁)) +
      4 * x₀ ^ 2 * (a₂ + a₃) / (a₀ * a₁ * (a₀ + a₁)) * (Γ + a₂ * a₃ * (a₀ + a₁))
    let lam_lit : ℝ := b * x₀ / (2 * a₀) * (a₀ - 2 * a₂) - b * a₀ * a₁ * d ^ 2 / (4 * x₀ * Δ) -
      b * x₀ * (a₀ + 3 * a₁) * Δ / (a₀ * a₁ * (a₀ + a₁))
    0 < k ^ 2 ∧ k ^ 2 < 1 ∧ k ^ 2 = rcK2 a₀ a₁ a₂ a₃ x₀ d ∧ A ^ 2 = rcA2 a₀ a₁ a₂ a₃ x₀ d ∧
    ((deriv (ellipticWaveH a₀ a₁ a₂ a₃ d k) 0 : ℝ) : ℂ) ^ 2 ≠
      ellipticQuartic (b : ℂ) (x₀ : ℂ) (A : ℂ) (c1_lit : ℂ) (lam_lit : ℂ) phi0_lit
        (ellipticWaveH a₀ a₁ a₂ a₃ d k 0 : ℂ) := by
  have hk2 : (3 / 4 : ℝ) ^ 2 < 1 := by norm_num
  have hden0 : (3 : ℝ) * TauCeti.Real.jacobiCn (3 / 4) (2 * 0) ^ 2 + 3 ≠ 0 := by
    rw [mul_zero, TauCeti.Real.jacobiCn_zero]; norm_num
  refine ⟨by norm_num, hk2, ?_, ?_, ?_⟩
  · rw [rcK2_def, rcDelta_def]; norm_num
  · rw [rcA2_def, rcDelta_def]; norm_num
  · have hd0 : deriv (ellipticWaveH 1 3 3 3 2 (3 / 4)) 0 = 0 := by
      rw [(hasDerivAt_ellipticWaveH (a₀ := 1) (a₁ := 3) hk2 hden0).deriv, mul_zero,
        TauCeti.Real.jacobiSn_zero]
      simp
    have hH0 : ellipticWaveH 1 3 3 3 2 (3 / 4) 0 = 2 / 3 := by
      rw [ellipticWaveH_def, mul_zero, TauCeti.Real.jacobiCn_zero]; norm_num
    rw [hd0, hH0, ellipticQuartic_def, rcDelta_def, rcGamma_def]
    intro hEq
    have hC : (0 : ℂ) = (-70 / 3 : ℂ) := by
      calc (0 : ℂ) = ((0 : ℝ) : ℂ) ^ 2 := by norm_num
        _ = _ := hEq
        _ = (-70 / 3 : ℂ) := by ring_nf; simp only [Complex.I_sq]; norm_num
    norm_num at hC

/-- Non-vacuity witness: explicit real parameters `(a₀, a₁, a₂, a₃, x₀, d, k, A) =
(1, 3, 3, 3, 1, 2, 3/4, 3/2)` jointly inhabit every hypothesis of
`ellipticWaveH_satisfies_quarticODE` with `0 < k² < 1`, `A² = rcA2 > 0`, and strictly positive
denominator and wave height `ellipticWaveH > 0` for all `ξ : ℝ`. -/
theorem ellipticWaveH_nonvacuous :
    ∃ a₀ a₁ a₂ a₃ x₀ d k A : ℝ,
      a₀ ≠ 0 ∧ a₁ ≠ 0 ∧ a₀ + a₁ ≠ 0 ∧ rcDelta a₀ a₁ a₂ a₃ ≠ 0 ∧
      x₀ ≠ 0 ∧ d ≠ 0 ∧ 0 < k ^ 2 ∧ k ^ 2 < 1 ∧
      k ^ 2 = rcK2 a₀ a₁ a₂ a₃ x₀ d ∧
      0 < rcA2 a₀ a₁ a₂ a₃ x₀ d ∧ A ^ 2 = rcA2 a₀ a₁ a₂ a₃ x₀ d ∧
      (∀ ξ : ℝ, 0 < a₃ * (TauCeti.Real.jacobiCn k (d * ξ)) ^ 2 + a₂) ∧
      (∀ ξ : ℝ, 0 < ellipticWaveH a₀ a₁ a₂ a₃ d k ξ) ∧
      (∀ ξ : ℝ,
        ((deriv (ellipticWaveH a₀ a₁ a₂ a₃ d k) ξ : ℝ) : ℂ) ^ 2 =
          ellipticQuartic 1 (x₀ : ℂ) (A : ℂ) (rcC1 a₀ a₁ a₂ a₃ x₀ d : ℂ)
            (rcLam 1 a₀ a₁ a₂ a₃ x₀ d : ℂ) (rcPhi0 1 a₀ a₁ a₂ a₃ x₀ d)
            (ellipticWaveH a₀ a₁ a₂ a₃ d k ξ : ℂ)) := by
  refine ⟨1, 3, 3, 3, 1, 2, 3 / 4, 3 / 2,
    by norm_num, by norm_num, by norm_num, by rw [rcDelta_def]; norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [rcK2_def, rcDelta_def]; norm_num,
    by rw [rcA2_def, rcDelta_def]; norm_num,
    by rw [rcA2_def, rcDelta_def]; norm_num,
    ?_, ?_, ?_⟩
  · intro ξ; positivity
  · intro ξ
    rw [ellipticWaveH_def]
    positivity
  · intro ξ
    exact ellipticWaveH_satisfies_quarticODE (b := 1) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by rw [rcDelta_def]; norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [rcK2_def, rcDelta_def]; norm_num) (by rw [rcA2_def, rcDelta_def]; norm_num)
      (ne_of_gt (by positivity))

/-- Second derivative of the Jacobi `cn²` elliptic wave (`eq:rcn`) matches
`ellipticQuarticHalfDeriv` at every regular point `ξ`, including turning points. -/
theorem hasDerivAt_ellipticWaveH_deriv {b a₀ a₁ a₂ a₃ x₀ d k A ξ : ℝ}
    (hb : b ^ 2 = 1) (ha₀ : a₀ ≠ 0) (ha₁ : a₁ ≠ 0) (ha₀₁ : a₀ + a₁ ≠ 0)
    (hΔ : rcDelta a₀ a₁ a₂ a₃ ≠ 0) (hx₀ : x₀ ≠ 0) (hd : d ≠ 0)
    (hk : k ^ 2 < 1) (hk2 : k ^ 2 = rcK2 a₀ a₁ a₂ a₃ x₀ d)
    (hA2 : A ^ 2 = rcA2 a₀ a₁ a₂ a₃ x₀ d)
    (hden : ∀ u : ℝ, a₃ * (TauCeti.Real.jacobiCn k (d * u)) ^ 2 + a₂ ≠ 0) :
    HasDerivAt (deriv (fun v ↦ (ellipticWaveH a₀ a₁ a₂ a₃ d k v : ℂ)))
      (ellipticQuarticHalfDeriv (b : ℂ) (x₀ : ℂ) (A : ℂ) (rcC1 a₀ a₁ a₂ a₃ x₀ d : ℂ)
        (rcLam b a₀ a₁ a₂ a₃ x₀ d : ℂ) (rcPhi0 b a₀ a₁ a₂ a₃ x₀ d)
        (ellipticWaveH a₀ a₁ a₂ a₃ d k ξ : ℂ)) ξ := by
  let Δ := rcDelta a₀ a₁ a₂ a₃
  let cn := fun u : ℝ ↦ TauCeti.Real.jacobiCn k (d * u)
  let sn := fun u : ℝ ↦ TauCeti.Real.jacobiSn k (d * u)
  let dn := fun u : ℝ ↦ TauCeti.Real.jacobiDn k (d * u)
  let D := fun u : ℝ ↦ a₃ * cn u ^ 2 + a₂
  have hlin : HasDerivAt (fun u : ℝ ↦ d * u) d ξ := by
    simpa only [mul_one] using (hasDerivAt_id' ξ).const_mul d
  have hcn : HasDerivAt cn (-sn ξ * dn ξ * d) ξ :=
    (TauCeti.Real.hasDerivAt_jacobiCn hk (d * ξ)).comp ξ hlin
  have hsn : HasDerivAt sn (cn ξ * dn ξ * d) ξ :=
    (TauCeti.Real.hasDerivAt_jacobiSn hk (d * ξ)).comp ξ hlin
  have hdn : HasDerivAt dn (-k ^ 2 * sn ξ * cn ξ * d) ξ :=
    (TauCeti.Real.hasDerivAt_jacobiDn hk (d * ξ)).comp ξ hlin
  have hprod : HasDerivAt (fun u : ℝ ↦ cn u * sn u * dn u)
      (((-sn ξ * dn ξ * d) * sn ξ + cn ξ * (cn ξ * dn ξ * d)) * dn ξ +
        (cn ξ * sn ξ) * (-k ^ 2 * sn ξ * cn ξ * d)) ξ :=
    (hcn.mul hsn).mul hdn
  have hnum : HasDerivAt (fun u : ℝ ↦ 2 * d * Δ * cn u * sn u * dn u)
      (2 * d * Δ * (((-sn ξ * dn ξ * d) * sn ξ + cn ξ * (cn ξ * dn ξ * d)) * dn ξ +
        (cn ξ * sn ξ) * (-k ^ 2 * sn ξ * cn ξ * d))) ξ := by
    convert hprod.const_mul (2 * d * Δ) using 1
    funext u; ring
  have hD : HasDerivAt D (a₃ * (2 * cn ξ * (-sn ξ * dn ξ * d))) ξ := by
    have hcn2 : HasDerivAt (fun u ↦ cn u ^ 2) (2 * cn ξ * (-sn ξ * dn ξ * d)) ξ := by
      convert hcn.fun_pow 2 using 1; ring
    exact (hcn2.const_mul a₃).add_const a₂
  have hD2 : HasDerivAt (fun u ↦ D u ^ 2) (2 * D ξ * (a₃ * (2 * cn ξ * (-sn ξ * dn ξ * d)))) ξ := by
    convert hD.fun_pow 2 using 1; ring
  have hquot := hnum.fun_div hD2 (pow_ne_zero 2 (hden ξ))
  have hfun_real : (fun u ↦ 2 * d * Δ * cn u * sn u * dn u / D u ^ 2) =
      deriv (ellipticWaveH a₀ a₁ a₂ a₃ d k) := by
    funext u; exact (hasDerivAt_ellipticWaveH (a₀ := a₀) (a₁ := a₁) hk (hden u)).deriv.symm
  rw [hfun_real] at hquot
  have hreal_eq :
      (2 * d * Δ * (((-sn ξ * dn ξ * d) * sn ξ + cn ξ * (cn ξ * dn ξ * d)) * dn ξ +
          (cn ξ * sn ξ) * (-k ^ 2 * sn ξ * cn ξ * d)) * D ξ ^ 2 -
        2 * d * Δ * cn ξ * sn ξ * dn ξ *
          (2 * D ξ * (a₃ * (2 * cn ξ * (-sn ξ * dn ξ * d))))) / (D ξ ^ 2) ^ 2 =
      8 * A ^ 2 * ellipticWaveH a₀ a₁ a₂ a₃ d k ξ ^ 3 +
        (3 / 2 : ℝ) * rcC1 a₀ a₁ a₂ a₃ x₀ d * ellipticWaveH a₀ a₁ a₂ a₃ d k ξ ^ 2 +
        4 * (6 * b * x₀ * rcLam b a₀ a₁ a₂ a₃ x₀ d -
          (x₀ ^ 2 / 2 -
            (3 * a₀ ^ 2 + 3 * a₁ ^ 2 + 2 * a₀ * a₁) / (8 * a₀ ^ 2 * a₁ ^ 2 * (a₀ + a₁) ^ 2) *
              x₀ ^ 2 * Δ ^ 2 +
            (a₀ - a₁) / (4 * (a₀ + a₁)) * d ^ 2 -
            3 * a₀ ^ 2 * a₁ ^ 2 / (8 * x₀ ^ 2 * Δ ^ 2) * d ^ 4) -
          6 * rcLam b a₀ a₁ a₂ a₃ x₀ d ^ 2 - x₀ ^ 2) * ellipticWaveH a₀ a₁ a₂ a₃ d k ξ +
        4 * x₀ * (x₀ - 2 * b * rcLam b a₀ a₁ a₂ a₃ x₀ d) := by
    have hsn2 : sn ξ ^ 2 = 1 - cn ξ ^ 2 := by
      linarith [TauCeti.Real.jacobiSn_sq_add_jacobiCn_sq k (d * ξ)]
    have hdn2 : dn ξ ^ 2 = 1 - k ^ 2 * (1 - cn ξ ^ 2) := by
      rw [TauCeti.Real.jacobiDn_sq (le_of_lt hk), hsn2]
    have hDne : D ξ ≠ 0 := hden ξ
    have hlhs_rw :
        (2 * d * Δ * (((-sn ξ * dn ξ * d) * sn ξ + cn ξ * (cn ξ * dn ξ * d)) * dn ξ +
            (cn ξ * sn ξ) * (-k ^ 2 * sn ξ * cn ξ * d)) * D ξ ^ 2 -
          2 * d * Δ * cn ξ * sn ξ * dn ξ *
            (2 * D ξ * (a₃ * (2 * cn ξ * (-sn ξ * dn ξ * d))))) / (D ξ ^ 2) ^ 2 =
        (2 * d ^ 2 * Δ * ((-sn ξ ^ 2 * dn ξ ^ 2 + cn ξ ^ 2 * dn ξ ^ 2 -
              k ^ 2 * sn ξ ^ 2 * cn ξ ^ 2) * D ξ +
            4 * a₃ * cn ξ ^ 2 * sn ξ ^ 2 * dn ξ ^ 2)) / D ξ ^ 3 := by
      field_simp [hDne]; ring
    rw [hlhs_rw, hsn2, hdn2, hk2, hA2, ellipticWaveH_def, rcA2_def, rcC1_def, rcLam_def,
      rcK2_def, rcGamma_def]
    dsimp only [cn, D, Δ] at hDne ⊢
    generalize TauCeti.Real.jacobiCn k (d * ξ) ^ 2 = J at hDne ⊢
    generalize hDeq : a₃ * J + a₂ = Dv at hDne ⊢
    generalize hΔeq : rcDelta a₀ a₁ a₂ a₃ = Δv at hΔ ⊢
    rcases sq_eq_one_iff.mp hb with rfl | rfl <;>
      · field_simp [ha₀, ha₁, ha₀₁, hΔ, hx₀, hd, hDne]
        rw [← hDeq, ← hΔeq, rcDelta_def]
        ring
  have hcomp := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt ξ hquot
  have hfunC : (Complex.ofRealCLM ∘ deriv (ellipticWaveH a₀ a₁ a₂ a₃ d k)) =
      deriv (fun v ↦ (ellipticWaveH a₀ a₁ a₂ a₃ d k v : ℂ)) := by
    funext v; exact (deriv_ofReal_comp (ellipticWaveH a₀ a₁ a₂ a₃ d k) v).symm
  rw [hfunC] at hcomp
  convert hcomp using 1
  simp only [Complex.ofRealCLM_apply, hreal_eq, ellipticQuarticHalfDeriv_def, rcPhi0_def]
  have hbC : (b : ℂ) ^ 2 = 1 := by exact_mod_cast hb
  have hIb : ∀ r : ℝ, I * (b : ℂ) * (I * (b : ℂ) * (r : ℂ)) = -(r : ℂ) := fun r ↦ by
    calc I * (b : ℂ) * (I * (b : ℂ) * (r : ℂ))
        = (I ^ 2 * (b : ℂ) ^ 2) * (r : ℂ) := by ring
      _ = -(r : ℂ) := by rw [Complex.I_sq, hbC]; ring
  rw [hIb]; push_cast; ring

/-- Any antiderivatives `(F_r, K_im)` of `ellipticWaveH` and `2 (λ - b x₀) + 2 b x₀ / H`
satisfy the Case 1 elliptic reduction system `IsEllipticReductionAt` (`eq:Hx`). -/
theorem ellipticWaveH_isEllipticReductionAt {b a₀ a₁ a₂ a₃ x₀ d k A ξ : ℝ}
    {F_r K_im : ℝ → ℝ}
    (hb : b ^ 2 = 1) (ha₀ : a₀ ≠ 0) (ha₁ : a₁ ≠ 0) (ha₀₁ : a₀ + a₁ ≠ 0)
    (hΔ : rcDelta a₀ a₁ a₂ a₃ ≠ 0) (hx₀ : x₀ ≠ 0) (hd : d ≠ 0)
    (hk : k ^ 2 < 1) (hk2 : k ^ 2 = rcK2 a₀ a₁ a₂ a₃ x₀ d)
    (hA2 : A ^ 2 = rcA2 a₀ a₁ a₂ a₃ x₀ d)
    (hden : a₃ * (TauCeti.Real.jacobiCn k (d * ξ)) ^ 2 + a₂ ≠ 0)
    (hHne : ellipticWaveH a₀ a₁ a₂ a₃ d k ξ ≠ 0)
    (hF : HasDerivAt F_r (ellipticWaveH a₀ a₁ a₂ a₃ d k ξ) ξ)
    (hK : HasDerivAt K_im
      (2 * (rcLam b a₀ a₁ a₂ a₃ x₀ d - b * x₀) +
        2 * b * x₀ / ellipticWaveH a₀ a₁ a₂ a₃ d k ξ) ξ) :
    IsEllipticReductionAt (b : ℂ) (x₀ : ℂ) (A : ℂ) (rcC1 a₀ a₁ a₂ a₃ x₀ d : ℂ)
      (rcLam b a₀ a₁ a₂ a₃ x₀ d : ℂ) (rcPhi0 b a₀ a₁ a₂ a₃ x₀ d)
      (fun u ↦ (F_r u : ℂ)) (fun u ↦ I * (K_im u : ℂ))
      (fun u ↦ (ellipticWaveH a₀ a₁ a₂ a₃ d k u : ℂ)) ξ := by
  rw [isEllipticReductionAt_def]
  have hH_d := hasDerivAt_ellipticWaveH (a₀ := a₀) (a₁ := a₁) hk hden
  have hH_dC : HasDerivAt (fun v ↦ (ellipticWaveH a₀ a₁ a₂ a₃ d k v : ℂ))
      ((deriv (ellipticWaveH a₀ a₁ a₂ a₃ d k) ξ : ℝ) : ℂ) ξ := by
    have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt ξ hH_d
    rw [← hH_d.deriv] at h
    simpa only [Function.comp_def, Complex.ofRealCLM_apply] using h
  have hF_dC : HasDerivAt (fun v ↦ (F_r v : ℂ)) (ellipticWaveH a₀ a₁ a₂ a₃ d k ξ : ℂ) ξ := by
    have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt ξ hF
    simpa only [Function.comp_def, Complex.ofRealCLM_apply] using h
  have hK_dC : HasDerivAt (fun v ↦ I * (K_im v : ℂ))
      (2 * I * ((rcLam b a₀ a₁ a₂ a₃ x₀ d : ℂ) - (b : ℂ) * (x₀ : ℂ)) +
        2 * I * (b : ℂ) * (x₀ : ℂ) / (ellipticWaveH a₀ a₁ a₂ a₃ d k ξ : ℂ)) ξ := by
    have h := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt ξ hK).const_mul I
    simp only [Function.comp_def, Complex.ofRealCLM_apply] at h
    convert h using 1
    push_cast; ring
  refine ⟨ofReal_ne_zero.mpr hHne, ((deriv (ellipticWaveH a₀ a₁ a₂ a₃ d k) ξ : ℝ) : ℂ),
    hF_dC, hK_dC, hH_dC, ?_⟩
  have hq := ellipticWaveH_satisfies_quarticODE hb ha₀ ha₁ ha₀₁ hΔ hx₀ hd hk hk2 hA2 hden
  rwa [ellipticQuartic_def] at hq

/-- End-to-end focusing NLS theorem for Jacobi `cn²` elliptic solitons (`eq:f`, `eq:rc`–`eq:rcn`):
whenever the denominator and wave height `ellipticWaveH` are globally nonzero and the real
parameters satisfy `0 < k² < 1`, `A² = rcA2`, `m² = A⁴ x₀²`, integrating `H` and `K'` yields an
exact global focusing NLS solution (`IsNLSSolutionAt 1`) for every `(x, t) : ℝ × ℝ`. -/
theorem ellipticWaveH_isNLSSolutionAt {a₀ a₁ a₂ a₃ x₀ d k A m : ℝ}
    (ha₀ : a₀ ≠ 0) (ha₁ : a₁ ≠ 0) (ha₀₁ : a₀ + a₁ ≠ 0)
    (hΔ : rcDelta a₀ a₁ a₂ a₃ ≠ 0) (hx₀ : x₀ ≠ 0) (hd : d ≠ 0)
    (hA : A ≠ 0) (hm : m ≠ 0) (hreal : A ^ 4 * x₀ ^ 2 = m ^ 2)
    (hk : k ^ 2 < 1) (hk2 : k ^ 2 = rcK2 a₀ a₁ a₂ a₃ x₀ d)
    (hA2 : A ^ 2 = rcA2 a₀ a₁ a₂ a₃ x₀ d)
    (hden : ∀ ξ : ℝ, a₃ * (TauCeti.Real.jacobiCn k (d * ξ)) ^ 2 + a₂ ≠ 0)
    (hHne : ∀ ξ : ℝ, ellipticWaveH a₀ a₁ a₂ a₃ d k ξ ≠ 0) :
    ∃ F_r K_im : ℝ → ℝ,
      (∀ ξ : ℝ, HasDerivAt F_r (ellipticWaveH a₀ a₁ a₂ a₃ d k ξ) ξ) ∧
      (∀ ξ : ℝ, HasDerivAt K_im
        (2 * (rcLam 1 a₀ a₁ a₂ a₃ x₀ d - x₀) +
          2 * x₀ / ellipticWaveH a₀ a₁ a₂ a₃ d k ξ) ξ) ∧
      ∀ x t : ℝ,
        IsNLSSolutionAt 1
          (ellipticP 1 x₀ (A : ℂ) (rcLam 1 a₀ a₁ a₂ a₃ x₀ d : ℂ)
            (rcPhi0 1 a₀ a₁ a₂ a₃ x₀ d) (m : ℂ)
            (fun u ↦ (F_r u : ℂ)) (fun u ↦ I * (K_im u : ℂ))
            (fun u ↦ (ellipticWaveH a₀ a₁ a₂ a₃ d k u : ℂ))) x t := by
  let H_r : ℝ → ℝ := ellipticWaveH a₀ a₁ a₂ a₃ d k
  let lam : ℝ := rcLam 1 a₀ a₁ a₂ a₃ x₀ d
  let F_r : ℝ → ℝ := fun ξ ↦ ∫ u in (0 : ℝ)..ξ, H_r u
  let K_im : ℝ → ℝ := fun ξ ↦ ∫ u in (0 : ℝ)..ξ, (2 * (lam - x₀) + 2 * x₀ / H_r u)
  have hH_cont : Continuous H_r := by
    have hcn2 : Continuous (fun ξ : ℝ ↦ TauCeti.Real.jacobiCn k (d * ξ) ^ 2) :=
      ((TauCeti.Real.continuous_jacobiCn k).comp (continuous_const.mul continuous_id)).pow 2
    exact ((continuous_const.mul hcn2).add continuous_const).div
      ((continuous_const.mul hcn2).add continuous_const) hden
  have hK_cont : Continuous (fun ξ ↦ 2 * (lam - x₀) + 2 * x₀ / H_r ξ) :=
    continuous_const.add (continuous_const.div hH_cont hHne)
  have hF_deriv : ∀ ξ : ℝ, HasDerivAt F_r (H_r ξ) ξ := fun ξ ↦
    intervalIntegral.integral_hasDerivAt_right
      (hH_cont.intervalIntegrable 0 ξ) (hH_cont.stronglyMeasurableAtFilter _ _) hH_cont.continuousAt
  have hK_deriv : ∀ ξ : ℝ, HasDerivAt K_im (2 * (lam - x₀) + 2 * x₀ / H_r ξ) ξ := fun ξ ↦
    intervalIntegral.integral_hasDerivAt_right
      (hK_cont.intervalIntegrable 0 ξ) (hK_cont.stronglyMeasurableAtFilter _ _) hK_cont.continuousAt
  let phi₀_im : ℝ :=
    x₀ ^ 2 / 2 -
      (3 * a₀ ^ 2 + 3 * a₁ ^ 2 + 2 * a₀ * a₁) / (8 * a₀ ^ 2 * a₁ ^ 2 * (a₀ + a₁) ^ 2) *
        x₀ ^ 2 * rcDelta a₀ a₁ a₂ a₃ ^ 2 +
      (a₀ - a₁) / (4 * (a₀ + a₁)) * d ^ 2 -
      3 * a₀ ^ 2 * a₁ ^ 2 / (8 * x₀ ^ 2 * rcDelta a₀ a₁ a₂ a₃ ^ 2) * d ^ 4
  have hphi0_eq : rcPhi0 1 a₀ a₁ a₂ a₃ x₀ d = I * (phi₀_im : ℂ) := by
    rw [rcPhi0_def]; simp [phi₀_im]
  refine ⟨F_r, K_im, hF_deriv, hK_deriv, fun x t ↦ ?_⟩
  rw [hphi0_eq]
  apply ellipticSoliton_isNLSSolutionAt (c₁ := rcC1 a₀ a₁ a₂ a₃ x₀ d) hx₀ hA hm hreal
  · refine Filter.Eventually.of_forall fun u ↦ ?_
    have hred := ellipticWaveH_isEllipticReductionAt (b := 1) (by norm_num) ha₀ ha₁ ha₀₁ hΔ hx₀
      hd hk hk2 hA2 (hden u) (hHne u) (hF_deriv u)
      (by simpa only [one_mul, mul_one, lam] using hK_deriv u)
    rwa [hphi0_eq, Complex.ofReal_one] at hred
  · refine Filter.Eventually.of_forall fun u ↦ ?_
    have h2 := hasDerivAt_ellipticWaveH_deriv (b := 1) (by norm_num) ha₀ ha₁ ha₀₁ hΔ hx₀ hd
      hk hk2 hA2 hden (ξ := u)
    rwa [hphi0_eq, Complex.ofReal_one] at h2

/-- Concrete global non-vacuity witness for focusing NLS Jacobi `cn²` elliptic solitons:
at `(a₀, a₁, a₂, a₃, x₀, d, k, A, m) = (1, 3, 3, 3, 1, 2, 3/4, 3/2, 9/4)`, the constructed
Jacobi elliptic soliton satisfies `IsNLSSolutionAt 1` at every point `(x, t) : ℝ × ℝ`. -/
theorem ellipticWaveH_isNLSSolutionAt_witness :
    ∃ F_r K_im : ℝ → ℝ,
      (∀ ξ : ℝ, HasDerivAt F_r (ellipticWaveH 1 3 3 3 2 (3 / 4) ξ) ξ) ∧
      (∀ ξ : ℝ, HasDerivAt K_im
        (2 * (rcLam 1 1 3 3 3 1 2 - 1) + 2 / ellipticWaveH 1 3 3 3 2 (3 / 4) ξ) ξ) ∧
      ∀ x t : ℝ,
        IsNLSSolutionAt 1
          (ellipticP 1 1 ((3 / 2 : ℝ) : ℂ) (rcLam 1 1 3 3 3 1 2 : ℂ)
            (rcPhi0 1 1 3 3 3 1 2) ((9 / 4 : ℝ) : ℂ)
            (fun u ↦ (F_r u : ℂ)) (fun u ↦ I * (K_im u : ℂ))
            (fun u ↦ (ellipticWaveH 1 3 3 3 2 (3 / 4) u : ℂ))) x t := by
  have h := ellipticWaveH_isNLSSolutionAt (a₀ := 1) (a₁ := 3) (a₂ := 3) (a₃ := 3)
    (x₀ := 1) (d := 2) (k := 3 / 4) (A := 3 / 2) (m := 9 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by rw [rcDelta_def]; norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [rcK2_def, rcDelta_def]; norm_num)
    (by rw [rcA2_def, rcDelta_def]; norm_num)
    (fun ξ ↦ ne_of_gt (by positivity))
    (fun ξ ↦ ne_of_gt (by rw [ellipticWaveH_def]; positivity))
  simpa only [mul_one] using h

end Papers.arxiv_2602_04498

end
