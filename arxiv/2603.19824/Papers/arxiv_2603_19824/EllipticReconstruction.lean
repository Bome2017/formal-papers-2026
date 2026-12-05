module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchao He, Yonghui Xia, Meirong Zhang, "A
   dynamical system framework yielding quantitative inverse spectral results for Sturm-Liouville
   operators", arXiv:2603.19824, https://arxiv.org/abs/2603.19824. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ImaginaryEllipticIntegral
public import Papers.arxiv_2603_19824.ErrorFormula
public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Basic

import TauCeti.Analysis.SpecialFunctions.Integrals.Trigonometric.Basic
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Explicit Elliptic Reconstruction for the Principal Eigenvalue in `L^2`

Formalization of Section 6 of `arXiv:2603.19824` (`m = 1`, `p = 2`): closed-form representations of
`\mathbb{V}_1, \mathbb{U}_1, \mathbb{V}_2, \mathbb{U}_2, \mathbb{V}_3, \mathbb{U}_3` via the
extended parameter-form complete elliptic integrals `\mathbb{E}_1` (`TauCeti.Real.ellipticKParam`)
and `\mathbb{E}_2` (`TauCeti.Real.ellipticEParam`), explicit Jacobi elliptic mode-1 half-waves
`u_1` (`\mathrm{sn}`, `\mathrm{cn}`, and `\mathrm{sn}/\mathrm{dn}`) across all off-prior spectral
regimes, and the five-regime analytical resolution of Problem `(IOSP)` in `L^2([0, 1])`
(Theorem 6.1), proved under standard Lean axioms.

## Main declarations

- **Complete elliptic integral closed forms at `p = 2`**: `funcV1_two_eq`, `funcU1_two_eq`,
  `funcV2_two_eq`, `funcU2_two_eq`, `funcV3_two_eq`, `funcU3_two_eq`.
- **Jacobi elliptic parameters and classical mode-1 Dirichlet half-waves**: `ellipticModulusK1`,
  `ellipticFreqOmega1`, `ellipticModulusK1_sq_lt_one`, `ellipticFreqOmega1_eq_two_mul_legendreK`,
  `isDirichletHalfWaveOn_jacobiSn`, `ellipticModulusK2`, `ellipticModulusK2_sq_lt_half`,
  `legendreK_ellipticModulusK2`, `isDirichletHalfWaveOn_jacobiCn_k2`, `ellipticModulusK3`,
  `ellipticModulusK3_sq_mem_Ioo`, `legendreK_ellipticModulusK3`,
  `isDirichletHalfWaveOn_jacobiCn_k3`, `ellipticParamK4`,
  `ellipticParamK4_eq_two_mul_legendreK`, `ellipticParamK4_eq_thresholdMomentI0`,
  `isDirichletHalfWaveOn_jacobiSd`.
- **Explicit `L^2` optimal potential and Theorem 6.1**: `explicitOptimalProfileL2`,
  `explicitOptimalPotentialL2`, `isIOSPSolution_explicitOptimalPotentialL2`,
  `isIOSPSolution_two_one_iff`, `isIOSPSolution_two_one_iff_ae_eq`,
  `norm_explicitOptimalPotentialL2_sub_constPotential`.

## Source correspondence

- Source file: `isp2603014_final_arxiv.tex` (`arXiv:2603.19824`).
- Section 6, lines 821–852: `funcV1_two_eq`, `funcU1_two_eq`, `funcV2_two_eq`, `funcU2_two_eq`,
  `funcV3_two_eq`, `funcU3_two_eq`.
- Section 6, lines 887–966: `ellipticModulusK1`, `ellipticFreqOmega1`, `ellipticModulusK2`,
  `ellipticModulusK3`, `ellipticParamK4`, and the four half-wave theorems.
- Theorem 6.1 (lines 968–979): `explicitOptimalProfileL2`, `explicitOptimalPotentialL2`,
  `isIOSPSolution_explicitOptimalPotentialL2`, `isIOSPSolution_two_one_iff`.

## Formalization Notes

- **Quartic moments `\mathbb{U}_1, \mathbb{U}_2, \mathbb{U}_3` at `p = 2` (lines 826, 829, 833)**:
  the paper prints `t^2`-moment expressions rather than the `2 p^* = 4` quartic combinations proved
  in `funcU1_two_eq`, `funcU2_two_eq`, and `funcU3_two_eq`. See `README.md#formalization-notes`
  (Item 3).
- **Jacobi elliptic parameters and Theorem 6.1 branches (lines 938–977)**: (a) line 972 prints
  `\omega_4 x` for `\omega_1 x`; (b) lines 948–949 omit the numerator square on
  `\mathbb{V}_{1,3}^{-1}(\cdot)` in `k_2, k_3`; (c) lines 956 and 975 print `\sqrt{\lambda_* - q_0}`
  instead of `\sqrt{q_0 - \lambda_*}` when `\lambda_* < q_0`; (d) lines 938, 943, 955–956, 974–975
  print `\mathbb{E}_1(k)` instead of `K(k) = \mathbb{E}_1(k^2)` (`legendreK k`); and (e) lines 961
  and 976 write `\sqrt{2} k_4 x` instead of `k_4 x` inside `\mathrm{sn}/\mathrm{dn}` where
  `k_4 = 2 K(1/\sqrt{2})`. See `README.md#formalization-notes` (Item 4).
-/

public section

namespace Papers.arxiv_2603_19824

open Filter MeasureTheory Set TauCeti.Real Topology
open scoped ENNReal

/-! ### 1. Elliptic Integral Closed Forms for `\mathbb{V}_i` and `\mathbb{U}_i` at `p = 2` -/

private lemma conjExponent_two : (2 : ℝ).conjExponent = 2 :=
  Real.HolderConjugate.two_two.conjExponent_eq

private lemma two_mul_conj_two_sub_two : 2 * (2 : ℝ).conjExponent - 2 = 2 := by
  rw [conjExponent_two]; norm_num

private lemma two_mul_conj_two_sub_one : 2 * (2 : ℝ).conjExponent - 1 = 3 := by
  rw [conjExponent_two]; norm_num

private lemma two_mul_conj_two : 2 * (2 : ℝ).conjExponent = 4 := by
  rw [conjExponent_two]; norm_num

private lemma defocusing_two_identities {q₀ lamStar α : ℝ} (hgt : q₀ < lamStar) (hα : 0 ≤ α) :
    let A := α ^ 2 / (2 * (lamStar - q₀))
    0 ≤ A ∧ α ^ (2 * (2 : ℝ).conjExponent - 2) / (lamStar - q₀) = 2 * A ∧
      -(2 * A) / (2 + 2 * A) = -A / (1 + A) ∧
      Real.sqrt (4 + 2 * (2 * A)) = 2 * Real.sqrt (1 + A) := by
  have hμ : 0 < lamStar - q₀ := sub_pos.mpr hgt
  set A : ℝ := α ^ 2 / (2 * (lamStar - q₀))
  have hA : 0 ≤ A := div_nonneg (pow_nonneg hα 2) (by positivity)
  refine ⟨hA, ?_, by rw [div_eq_div_iff (by linarith) (by linarith)]; ring, ?_⟩
  · rw [two_mul_conj_two_sub_two, Real.rpow_two]; dsimp [A]; field_simp [hμ.ne']
  · rw [show 4 + 2 * (2 * A) = (2 : ℝ) ^ 2 * (1 + A) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]

/-- Closed-form elliptic representation of `\mathbb{V}_1(\alpha)` at `p = 2` for `q₀ < lamStar` and
`0 ≤ α`. -/
theorem funcV1_two_eq {q₀ lamStar α : ℝ} (hgt : q₀ < lamStar) (hα : 0 ≤ α) :
    funcV1 2 q₀ lamStar α =
      let A := α ^ 2 / (2 * (lamStar - q₀))
      1 / Real.sqrt (1 + A) * ellipticKParam (-A / (1 + A)) := by
  obtain ⟨hA, hσ, harg, hrad⟩ := defocusing_two_identities hgt hα
  rw [funcV1_eq_halfWaveMoment, hσ, ODE.halfWaveMoment_zero_two (by linarith)]
  dsimp only; rw [harg, hrad]
  have := (Real.sqrt_pos.mpr (by linarith : 0 < 1 + α ^ 2 / (2 * (lamStar - q₀)))).ne'
  field_simp

/-- Repaired closed-form elliptic representation of `\mathbb{U}_1(\alpha)` at `p = 2` for
`q₀ < lamStar` and `0 ≤ α`. -/
theorem funcU1_two_eq {q₀ lamStar α : ℝ} (hgt : q₀ < lamStar) (hα : 0 ≤ α) :
    funcU1 2 q₀ lamStar α =
      let A := α ^ 2 / (2 * (lamStar - q₀))
      4 / 3 * Real.sqrt (1 + A) *
        ((2 + A) * ellipticKParam (-A / (1 + A)) - 2 * ellipticEParam (-A / (1 + A))) := by
  obtain ⟨hA, hσ, harg, hrad⟩ := defocusing_two_identities hgt hα
  rw [funcU1_eq_halfWavePowerMoment one_lt_two hgt hα, hσ, Real.rpow_two, two_mul_conj_two,
    show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, ← ODE.halfWaveMoment_eq_halfWavePowerMoment,
    ODE.sq_mul_halfWaveMoment_four_two (by linarith)]
  dsimp only; rw [harg, hrad]; ring

private lemma focusing_two_identities {q₀ lamStar α : ℝ} (hgt : q₀ < lamStar) (hα0 : 0 ≤ α)
    (hα : α < Real.sqrt (lamStar - q₀)) :
    let A := α ^ 2 / (2 * (lamStar - q₀))
    A < 1 / 2 ∧ α ^ (2 * (2 : ℝ).conjExponent - 2) / (lamStar - q₀) = 2 * A ∧
      - -(2 * A) / (2 + -(2 * A)) = A / (1 - A) ∧
      Real.sqrt (4 + 2 * -(2 * A)) = 2 * Real.sqrt (1 - A) := by
  have hμ : 0 < lamStar - q₀ := sub_pos.mpr hgt
  have hα_sq : α ^ 2 < lamStar - q₀ := by
    nlinarith [Real.sq_sqrt hμ.le, hα0, Real.sqrt_nonneg (lamStar - q₀)]
  set A : ℝ := α ^ 2 / (2 * (lamStar - q₀))
  have hA_lt : A < 1 / 2 := by dsimp [A]; rw [div_lt_div_iff₀ (by positivity) two_pos]; linarith
  refine ⟨hA_lt, ?_, by rw [div_eq_div_iff (by linarith) (by linarith)]; ring, ?_⟩
  · rw [two_mul_conj_two_sub_two, Real.rpow_two]; dsimp [A]; field_simp [hμ.ne']
  · rw [show 4 + 2 * -(2 * A) = (2 : ℝ) ^ 2 * (1 - A) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]

/-- Closed-form elliptic representation of `\mathbb{V}_2(\alpha)` at `p = 2` for `q₀ < lamStar` and
`0 ≤ α < √(lamStar - q₀)`. -/
theorem funcV2_two_eq {q₀ lamStar α : ℝ} (hgt : q₀ < lamStar) (hα0 : 0 ≤ α)
    (hα : α < Real.sqrt (lamStar - q₀)) :
    funcV2 2 q₀ lamStar α =
      let A := α ^ 2 / (2 * (lamStar - q₀))
      1 / Real.sqrt (1 - A) * ellipticKParam (A / (1 - A)) := by
  obtain ⟨hA_lt, hσ, harg, hrad⟩ := focusing_two_identities hgt hα0 hα
  rw [funcV2_eq_halfWaveMoment, neg_div, hσ, ODE.halfWaveMoment_zero_two (by linarith)]
  dsimp only; rw [harg, hrad]
  have := (Real.sqrt_pos.mpr (by linarith : 0 < 1 - α ^ 2 / (2 * (lamStar - q₀)))).ne'
  field_simp

/-- Repaired closed-form elliptic representation of `\mathbb{U}_2(\alpha)` at `p = 2` for
`q₀ < lamStar` and `0 ≤ α < √(lamStar - q₀)`. -/
theorem funcU2_two_eq {q₀ lamStar α : ℝ} (hgt : q₀ < lamStar) (hα0 : 0 ≤ α)
    (hα : α < Real.sqrt (lamStar - q₀)) :
    funcU2 2 q₀ lamStar α =
      let A := α ^ 2 / (2 * (lamStar - q₀))
      4 / 3 * Real.sqrt (1 - A) *
        ((2 - A) * ellipticKParam (A / (1 - A)) - 2 * ellipticEParam (A / (1 - A))) := by
  obtain ⟨hA_lt, hσ, harg, hrad⟩ := focusing_two_identities hgt hα0 hα
  set A := α ^ 2 / (2 * (lamStar - q₀))
  rw [funcU2_eq_halfWavePowerMoment one_lt_two hgt hα0, neg_div, hσ, Real.rpow_two,
    show (2 * A) ^ 2 = (-(2 * A)) ^ 2 by ring, two_mul_conj_two,
    show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, ← ODE.halfWaveMoment_eq_halfWavePowerMoment,
    ODE.sq_mul_halfWaveMoment_four_two (by linarith)]
  dsimp only; rw [harg, hrad]; ring

/-- Closed-form elliptic representation of `\mathbb{V}_3(\alpha)` at `p = 2` for `lamStar < q₀` and
`√(2(q₀ - lamStar)) < α`. -/
theorem funcV3_two_eq {q₀ lamStar α : ℝ} (hlt : lamStar < q₀)
    (hα : Real.sqrt (2 * (q₀ - lamStar)) < α) :
    funcV3 2 q₀ lamStar α =
      let B := α ^ 2 / (2 * (q₀ - lamStar))
      1 / Real.sqrt (B - 1) * ellipticKParam (-B / (B - 1)) := by
  have hμ : 0 < q₀ - lamStar := sub_pos.mpr hlt
  have hα_sq : 2 * (q₀ - lamStar) < α ^ 2 := by
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 2 * (q₀ - lamStar)),
      Real.sqrt_nonneg (2 * (q₀ - lamStar))]
  set B : ℝ := α ^ 2 / (2 * (q₀ - lamStar))
  have hB1 : 0 < B - 1 := sub_pos.mpr ((one_lt_div (by positivity)).mpr hα_sq)
  have hs_lt : -B / (B - 1) < 1 := (div_neg_of_neg_of_pos (by linarith) hB1).trans zero_lt_one
  rw [funcV3_apply, two_mul_conj_two_sub_two, two_mul_conj_two, conjExponent_two, Real.rpow_two]
  dsimp only
  rw [ellipticKParam_eq_jacobi_integral hs_lt, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le zero_le_one] at ht
  have ht2 : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have hfac : B * (1 - t ^ 4) - (1 - t ^ 2) =
      (B - 1) * ((1 - t ^ 2) * (1 - (-B / (B - 1)) * t ^ 2)) := by
    have := hB1.ne'; field_simp; ring
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, hfac,
    Real.sqrt_mul hB1.le, Real.sqrt_mul ht2]
  field_simp

/-- Repaired closed-form elliptic representation of `\mathbb{U}_3(\alpha)` at `p = 2` for
`lamStar < q₀` and `√(2(q₀ - lamStar)) < α`. -/
theorem funcU3_two_eq {q₀ lamStar α : ℝ} (hlt : lamStar < q₀)
    (hα : Real.sqrt (2 * (q₀ - lamStar)) < α) :
    funcU3 2 q₀ lamStar α =
      let B := α ^ 2 / (2 * (q₀ - lamStar))
      4 / 3 * Real.sqrt (B - 1) *
        ((B - 2) * ellipticKParam (-B / (B - 1)) + 2 * ellipticEParam (-B / (B - 1))) := by
  have hμ : 0 < q₀ - lamStar := sub_pos.mpr hlt
  have hα_sq : 2 * (q₀ - lamStar) < α ^ 2 := by
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 2 * (q₀ - lamStar)),
      Real.sqrt_nonneg (2 * (q₀ - lamStar))]
  set B : ℝ := α ^ 2 / (2 * (q₀ - lamStar))
  have hB1 : 0 < B - 1 := sub_pos.mpr ((one_lt_div (by positivity)).mpr hα_sq)
  set s : ℝ := -B / (B - 1)
  have hs_neg : s < 0 := div_neg_of_neg_of_pos (by linarith) hB1
  rw [funcU3_apply, two_mul_conj_two_sub_two, two_mul_conj_two, conjExponent_two, Real.rpow_two]
  have hpref : α ^ (4 : ℝ) * (q₀ - lamStar) ^ (-2 : ℝ) = 4 * B ^ 2 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      Real.rpow_neg hμ.le, Real.rpow_two]
    dsimp [B]; have := hμ.ne'; field_simp; ring
  have hint : (∫ t in (0 : ℝ)..1,
        t ^ (4 : ℝ) / Real.sqrt (B * (1 - t ^ (4 : ℝ)) - (1 - t ^ 2))) =
      1 / Real.sqrt (B - 1) *
        ∫ θ in (0 : ℝ)..Real.pi / 2, Real.sin θ ^ 4 * (1 - s * Real.sin θ ^ 2) ^ (-1 / 2 : ℝ) := by
    rw [TauCeti.integral_comp_sin_eq_integral_rpow (E := ℝ) (a := 0) (b := Real.pi / 2)
      (by simp [(half_pos Real.pi_pos).le]) (abs_of_pos (half_pos Real.pi_pos)).le
      (fun t : ℝ ↦ t ^ 4 * (1 - s * t ^ 2) ^ (-1 / 2 : ℝ)), Real.sin_zero, Real.sin_pi_div_two,
      ← intervalIntegral.integral_const_mul]
    simp only [smul_eq_mul]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le zero_le_one] at ht
    have ht2 : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hs_rad : 0 < 1 - s * t ^ 2 := by
      nlinarith [mul_nonneg (neg_pos.mpr hs_neg).le (sq_nonneg t)]
    have hfac : B * (1 - t ^ 4) - (1 - t ^ 2) = (B - 1) * ((1 - t ^ 2) * (1 - s * t ^ 2)) := by
      dsimp [s]; have := hB1.ne'; field_simp; ring
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, hfac,
      Real.sqrt_mul hB1.le, Real.sqrt_mul ht2, show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num,
      Real.rpow_neg ht2, Real.rpow_neg hs_rad.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    field_simp
  change α ^ (4 : ℝ) * (q₀ - lamStar) ^ (-2 : ℝ) *
    (∫ t in (0 : ℝ)..1, t ^ (4 : ℝ) / Real.sqrt (B * (1 - t ^ (4 : ℝ)) - (1 - t ^ 2))) =
    4 / 3 * Real.sqrt (B - 1) * ((B - 2) * ellipticKParam s + 2 * ellipticEParam s)
  rw [hpref, hint, integral_sin_pow_four_mul_rpow_neg_half (hs_neg.trans zero_lt_one) hs_neg.ne]
  have hs_ne : Real.sqrt (B - 1) ≠ 0 := (Real.sqrt_pos.mpr hB1).ne'
  have hB_ne : B ≠ 0 := by linarith
  have hB1_ne : B - 1 ≠ 0 := hB1.ne'
  dsimp [s]; field_simp; rw [Real.sq_sqrt hB1.le]; ring

/-! ### 2. Jacobi Elliptic Parameters and Mode-1 Half-Waves (`m = 1, p = 2`) -/

private lemma planarForceQ_three (μ ε y : ℝ) :
    ODE.planarForceQ μ ε 3 y = -μ * y + ε * y ^ 3 := by
  rw [ODE.planarForceQ_apply, ODE.signedPow_apply, show (3 : ℝ) - 1 = 2 by norm_num,
    Real.rpow_two, sq_abs]
  ring

private lemma isDirichletHalfWaveOn_of_planarSol_pos {μ ε : ℝ} {u u' : ℝ → ℝ}
    (hsol : ODE.IsPlanarSystemSol μ ε 3 u u') (hu0 : u 0 = 0) (hu1 : u 1 = 0)
    (hpos : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < u x) :
    ODE.IsDirichletHalfWaveOn μ ε 3 0 1 1 u := by
  have hang : ODE.IsAngularODESol μ ε 3 u := hsol.isAngularODESol
  rw [ODE.isDirichletHalfWaveOn_iff_of_one_lt (by norm_num : (1 : ℝ) < 3)]
  refine ⟨zero_lt_one, le_rfl, (hang.contDiff_two (by norm_num)).contDiffOn,
    fun x _ ↦ hang.deriv_deriv x, hu0, hu1, ?_, ?_⟩
  · intro hzero
    have hhalf : u (1 / 2) = 0 := hzero ⟨by norm_num, by norm_num⟩
    linarith [hhalf, hpos (1 / 2) ⟨by norm_num, by norm_num⟩]
  · have hempty : {x ∈ Ioo (0 : ℝ) 1 | u x = 0} = ∅ :=
      eq_empty_of_forall_notMem fun x ⟨hx, hx0⟩ ↦ (hpos x hx).ne' hx0
    rw [hempty, Set.ncard_empty]

/-- Focusing Jacobi elliptic modulus `k₁` in the regime `q₀ + π² < lamStar`. -/
noncomputable def ellipticModulusK1 (q₀ lamStar : ℝ) : ℝ :=
  let a₁ := funcV2Inv 2 q₀ lamStar (Real.sqrt (lamStar - q₀) / 2)
  Real.sqrt (a₁ ^ 2 / (2 * (lamStar - q₀) - a₁ ^ 2))

theorem ellipticModulusK1_def (q₀ lamStar : ℝ) :
    ellipticModulusK1 q₀ lamStar =
      let a₁ := funcV2Inv 2 q₀ lamStar (Real.sqrt (lamStar - q₀) / 2)
      Real.sqrt (a₁ ^ 2 / (2 * (lamStar - q₀) - a₁ ^ 2)) := by rfl

/-- Focusing Jacobi elliptic spatial frequency `ω₁` in the regime `q₀ + π² < lamStar`. -/
noncomputable def ellipticFreqOmega1 (q₀ lamStar : ℝ) : ℝ :=
  let a₁ := funcV2Inv 2 q₀ lamStar (Real.sqrt (lamStar - q₀) / 2)
  Real.sqrt (lamStar - q₀ - a₁ ^ 2 / 2)

theorem ellipticFreqOmega1_def (q₀ lamStar : ℝ) :
    ellipticFreqOmega1 q₀ lamStar =
      let a₁ := funcV2Inv 2 q₀ lamStar (Real.sqrt (lamStar - q₀) / 2)
      Real.sqrt (lamStar - q₀ - a₁ ^ 2 / 2) := by rfl

private lemma funcV2Inv_two_props {q₀ lamStar : ℝ} (hgt : q₀ + Real.pi ^ 2 < lamStar) :
    let a₁ := funcV2Inv 2 q₀ lamStar (Real.sqrt (lamStar - q₀) / 2)
    0 < a₁ ∧ a₁ < Real.sqrt (lamStar - q₀) ∧ a₁ ^ 2 < lamStar - q₀ ∧
      funcV2 2 q₀ lamStar a₁ = Real.sqrt (lamStar - q₀) / 2 := by
  have hgt0 : q₀ < lamStar := by linarith [sq_pos_of_pos Real.pi_pos]
  have hμ : 0 < lamStar - q₀ := sub_pos.mpr hgt0
  have hy : Real.pi / 2 < Real.sqrt (lamStar - q₀) / 2 := by
    have hmul : Real.pi < Real.sqrt (lamStar - q₀) := by
      by_contra! hle
      have := mul_self_le_mul_self (Real.sqrt_nonneg _) hle
      nlinarith [Real.sq_sqrt hμ.le]
    linarith
  have hmem := funcV2Inv_mem_Ioo one_lt_two hgt0 hy
  rw [show ((2 : ℝ) - 1) / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow] at hmem
  have ha_sq : funcV2Inv 2 q₀ lamStar (Real.sqrt (lamStar - q₀) / 2) ^ 2 < lamStar - q₀ := by
    have := mul_self_lt_mul_self hmem.1.le hmem.2
    nlinarith [Real.sq_sqrt hμ.le]
  exact ⟨hmem.1, hmem.2, ha_sq, funcV2_funcV2Inv one_lt_two hgt0 hy⟩

/-- In the focusing regime `q₀ + π² < lamStar`, `0 < k₁` and `k₁² < 1`. -/
theorem ellipticModulusK1_sq_lt_one {q₀ lamStar : ℝ} (hgt : q₀ + Real.pi ^ 2 < lamStar) :
    0 < ellipticModulusK1 q₀ lamStar ∧ ellipticModulusK1 q₀ lamStar ^ 2 < 1 := by
  obtain ⟨ha0, -, ha_sq, -⟩ := funcV2Inv_two_props hgt
  set a₁ := funcV2Inv 2 q₀ lamStar (Real.sqrt (lamStar - q₀) / 2)
  have hden : 0 < 2 * (lamStar - q₀) - a₁ ^ 2 := by linarith [sq_nonneg a₁]
  have hquot : 0 < a₁ ^ 2 / (2 * (lamStar - q₀) - a₁ ^ 2) := div_pos (sq_pos_of_pos ha0) hden
  rw [ellipticModulusK1_def]; dsimp only
  exact ⟨Real.sqrt_pos.mpr hquot, by rw [Real.sq_sqrt hquot.le, div_lt_one hden]; linarith⟩

/-- In the focusing regime `q₀ + π² < lamStar`, `ω₁ = 2 K(k₁)`. -/
theorem ellipticFreqOmega1_eq_two_mul_legendreK {q₀ lamStar : ℝ}
    (hgt : q₀ + Real.pi ^ 2 < lamStar) :
    ellipticFreqOmega1 q₀ lamStar = 2 * legendreK (ellipticModulusK1 q₀ lamStar) := by
  have hgt0 : q₀ < lamStar := by linarith [sq_pos_of_pos Real.pi_pos]
  have hμ : 0 < lamStar - q₀ := sub_pos.mpr hgt0
  obtain ⟨ha0, ha_lt, ha_sq, hV2⟩ := funcV2Inv_two_props hgt
  set a₁ := funcV2Inv 2 q₀ lamStar (Real.sqrt (lamStar - q₀) / 2)
  rw [funcV2_two_eq hgt0 ha0.le ha_lt] at hV2; dsimp only at hV2
  set A := a₁ ^ 2 / (2 * (lamStar - q₀))
  have hden : 0 < 2 * (lamStar - q₀) - a₁ ^ 2 := by linarith [sq_nonneg a₁]
  have hω_rad : 0 < lamStar - q₀ - a₁ ^ 2 / 2 := by linarith [sq_nonneg a₁]
  have hA_quot : A / (1 - A) = a₁ ^ 2 / (2 * (lamStar - q₀) - a₁ ^ 2) := by
    dsimp [A]; have := hμ.ne'; have := hden.ne'; field_simp
  have h1A_eq : 1 - A = (lamStar - q₀ - a₁ ^ 2 / 2) / (lamStar - q₀) := by
    dsimp [A]; have := hμ.ne'; field_simp
  rw [ellipticKParam_eq_legendreK (by rw [hA_quot]; positivity), hA_quot,
    ← ellipticModulusK1_def, h1A_eq, Real.sqrt_div hω_rad.le, ← ellipticFreqOmega1_def] at hV2
  have hω_pos : 0 < ellipticFreqOmega1 q₀ lamStar := by
    rw [ellipticFreqOmega1_def]; exact Real.sqrt_pos.mpr hω_rad
  have hsμ : Real.sqrt (lamStar - q₀) ≠ 0 := (Real.sqrt_pos.mpr hμ).ne'
  have := hω_pos.ne'
  field_simp at hV2 ⊢; linarith

/-- In the focusing regime `q₀ + π² < lamStar`, `u₁(x) = a₁ sn(ω₁ x; k₁)` is a classical mode-1
Dirichlet half-wave on `[0, 1]` for `u'' + (lamStar - q₀) u = u³`. -/
theorem isDirichletHalfWaveOn_jacobiSn {q₀ lamStar : ℝ} (hgt : q₀ + Real.pi ^ 2 < lamStar) :
    ODE.IsDirichletHalfWaveOn (lamStar - q₀) 1 3 0 1 1
      (fun x ↦ funcV2Inv 2 q₀ lamStar (Real.sqrt (lamStar - q₀) / 2) *
        jacobiSn (ellipticModulusK1 q₀ lamStar) (ellipticFreqOmega1 q₀ lamStar * x)) := by
  obtain ⟨ha0, -, ha_sq, -⟩ := funcV2Inv_two_props hgt
  obtain ⟨_, hk_sq⟩ := ellipticModulusK1_sq_lt_one hgt
  set a₁ := funcV2Inv 2 q₀ lamStar (Real.sqrt (lamStar - q₀) / 2)
  set k₁ := ellipticModulusK1 q₀ lamStar
  set ω₁ := ellipticFreqOmega1 q₀ lamStar
  have hden : 0 < 2 * (lamStar - q₀) - a₁ ^ 2 := by linarith [sq_nonneg a₁]
  have hk_val : k₁ ^ 2 = a₁ ^ 2 / (2 * (lamStar - q₀) - a₁ ^ 2) :=
    Real.sq_sqrt (div_nonneg (sq_nonneg a₁) hden.le)
  have hω_val : ω₁ ^ 2 = lamStar - q₀ - a₁ ^ 2 / 2 := Real.sq_sqrt (by linarith [sq_nonneg a₁])
  have hωK : ω₁ = 2 * legendreK k₁ := ellipticFreqOmega1_eq_two_mul_legendreK hgt
  let u' : ℝ → ℝ := fun x ↦ a₁ * ω₁ * (jacobiCn k₁ (ω₁ * x) * jacobiDn k₁ (ω₁ * x))
  have hsol : ODE.IsPlanarSystemSol (lamStar - q₀) 1 3
      (fun x ↦ a₁ * jacobiSn k₁ (ω₁ * x)) u' := by
    rw [ODE.isPlanarSystemSol_iff]
    intro x
    have hz : HasDerivAt (fun y : ℝ ↦ ω₁ * y) ω₁ x := by
      simpa using (hasDerivAt_id x).const_mul ω₁
    have h1 : HasDerivAt (fun y ↦ a₁ * jacobiSn k₁ (ω₁ * y)) (u' x) x :=
      (((hasDerivAt_jacobiSn hk_sq (ω₁ * x)).comp x hz).const_mul a₁).congr_deriv
        (by dsimp [u']; ring)
    have hprod := (((hasDerivAt_jacobiCn hk_sq (ω₁ * x)).comp x hz).mul
      ((hasDerivAt_jacobiDn hk_sq (ω₁ * x)).comp x hz)).const_mul (a₁ * ω₁)
    refine ⟨h1, hprod.congr_deriv ?_⟩
    rw [planarForceQ_three]
    have hcn2 : jacobiCn k₁ (ω₁ * x) ^ 2 = 1 - jacobiSn k₁ (ω₁ * x) ^ 2 := by
      linarith [jacobiSn_sq_add_jacobiCn_sq k₁ (ω₁ * x)]
    have hds := jacobiDn_sq hk_sq.le (ω₁ * x)
    have hcoeff1 : ω₁ ^ 2 * (1 + k₁ ^ 2) = lamStar - q₀ := by
      rw [hω_val, hk_val, one_add_div hden.ne', mul_div_assoc', div_eq_iff hden.ne']; ring
    have hcoeff2 : 2 * ω₁ ^ 2 * k₁ ^ 2 = a₁ ^ 2 := by
      rw [hω_val, hk_val, mul_div_assoc', div_eq_iff hden.ne']; ring
    dsimp only [Function.comp_def]
    rw [show a₁ * ω₁ * ((-jacobiSn k₁ (ω₁ * x) * jacobiDn k₁ (ω₁ * x) * ω₁) *
          jacobiDn k₁ (ω₁ * x) + jacobiCn k₁ (ω₁ * x) *
          (-k₁ ^ 2 * jacobiSn k₁ (ω₁ * x) * jacobiCn k₁ (ω₁ * x) * ω₁)) =
        -a₁ * (ω₁ ^ 2 * (jacobiDn k₁ (ω₁ * x) ^ 2 + k₁ ^ 2 * jacobiCn k₁ (ω₁ * x) ^ 2)) *
          jacobiSn k₁ (ω₁ * x) by ring, hds, hcn2,
      show (a₁ * jacobiSn k₁ (ω₁ * x)) ^ 3 = a₁ * a₁ ^ 2 * jacobiSn k₁ (ω₁ * x) ^ 3 by ring,
      ← hcoeff1, ← hcoeff2]
    ring
  refine isDirichletHalfWaveOn_of_planarSol_pos hsol (by simp [jacobiSn_zero]) ?_ ?_
  · rw [mul_one, hωK]
    have hanti := jacobiSn_antiperiodic hk_sq 0
    rw [zero_add, jacobiSn_zero, neg_zero] at hanti
    rw [hanti, mul_zero]
  · intro x hx
    have hK_pos : 0 < legendreK k₁ := legendreK_pos hk_sq
    have hωx_pos : 0 < ω₁ * x := by rw [hωK]; nlinarith [hx.1]
    have hωx_lt : ω₁ * x < 2 * legendreK k₁ := by rw [hωK]; nlinarith [hx.2]
    have ham_pos : 0 < jacobiAm k₁ (ω₁ * x) := by
      simpa [jacobiAm_zero] using strictMono_jacobiAm k₁ hωx_pos
    have ham_lt : jacobiAm k₁ (ω₁ * x) < Real.pi := by
      have h2K : jacobiAm k₁ (2 * legendreK k₁) = Real.pi := by
        simpa [jacobiAm_zero] using jacobiAm_add_two_mul_legendreK hk_sq 0
      exact h2K ▸ strictMono_jacobiAm k₁ hωx_lt
    exact mul_pos ha0 (by rw [jacobiSn_def]; exact Real.sin_pos_of_pos_of_lt_pi ham_pos ham_lt)

private lemma isDirichletHalfWaveOn_jacobiCn_of_sq_eq {μ a₁ k : ℝ} (ha : 0 < a₁) (hk : k ^ 2 < 1)
    (hK_sq : 4 * legendreK k ^ 2 = μ + a₁ ^ 2)
    (hk_val : k ^ 2 = a₁ ^ 2 / (2 * μ + 2 * a₁ ^ 2)) :
    ODE.IsDirichletHalfWaveOn μ (-1) 3 0 1 1
      (fun x ↦ a₁ * jacobiCn k (2 * legendreK k * x - legendreK k)) := by
  set K := legendreK k
  have hK_pos : 0 < K := legendreK_pos hk
  have hden1 : μ + a₁ ^ 2 ≠ 0 := by nlinarith [sq_pos_of_pos hK_pos]
  have hden2 : 2 * μ + 2 * a₁ ^ 2 ≠ 0 := by linarith [sq_pos_of_pos hK_pos]
  have ha_sq : 8 * K ^ 2 * k ^ 2 = a₁ ^ 2 := by
    rw [show 8 * K ^ 2 * k ^ 2 = 2 * (4 * K ^ 2) * k ^ 2 by ring, hK_sq, hk_val]; field_simp
  have hμ_eq : 4 * K ^ 2 * (1 - 2 * k ^ 2) = μ := by
    rw [hK_sq, hk_val]; field_simp; ring
  let z : ℝ → ℝ := fun x ↦ 2 * K * x - K
  let u' : ℝ → ℝ := fun x ↦ -2 * a₁ * K * (jacobiSn k (z x) * jacobiDn k (z x))
  have hsol : ODE.IsPlanarSystemSol μ (-1) 3 (fun x ↦ a₁ * jacobiCn k (z x)) u' := by
    rw [ODE.isPlanarSystemSol_iff]; intro x
    have hz : HasDerivAt z (2 * K) x := by
      have hmul : HasDerivAt (fun y : ℝ ↦ 2 * K * y) (2 * K) x := by
        simpa using (hasDerivAt_id x).const_mul (2 * K)
      exact (hmul.sub (hasDerivAt_const x K)).congr_deriv (sub_zero _)
    have h1 : HasDerivAt (fun y ↦ a₁ * jacobiCn k (z y)) (u' x) x :=
      (((hasDerivAt_jacobiCn hk (z x)).comp x hz).const_mul a₁).congr_deriv (by dsimp [u']; ring)
    have hprod := (((hasDerivAt_jacobiSn hk (z x)).comp x hz).mul
      ((hasDerivAt_jacobiDn hk (z x)).comp x hz)).const_mul (-2 * a₁ * K)
    refine ⟨h1, hprod.congr_deriv ?_⟩
    have hsn2 : jacobiSn k (z x) ^ 2 = 1 - jacobiCn k (z x) ^ 2 := by
      linarith [jacobiSn_sq_add_jacobiCn_sq k (z x)]
    dsimp only [Function.comp_def]
    rw [planarForceQ_three, show -2 * a₁ * K * ((jacobiCn k (z x) * jacobiDn k (z x) * (2 * K)) *
          jacobiDn k (z x) + jacobiSn k (z x) *
          (-k ^ 2 * jacobiSn k (z x) * jacobiCn k (z x) * (2 * K))) =
        -4 * a₁ * K ^ 2 * (jacobiDn k (z x) ^ 2 - k ^ 2 * jacobiSn k (z x) ^ 2) *
          jacobiCn k (z x) by ring, jacobiDn_sq hk.le (z x), hsn2,
      show (a₁ * jacobiCn k (z x)) ^ 3 = a₁ * a₁ ^ 2 * jacobiCn k (z x) ^ 3 by ring,
      ← hμ_eq, ← ha_sq]
    ring
  refine isDirichletHalfWaveOn_of_planarSol_pos hsol ?_ ?_ ?_
  · rw [mul_zero, zero_sub, jacobiCn_neg, jacobiCn_legendreK hk, mul_zero]
  · rw [mul_one, show 2 * K - K = K by ring, jacobiCn_legendreK hk, mul_zero]
  · intro x hx
    have ham_gt : -(Real.pi / 2) < jacobiAm k (z x) := by
      have hnegK : jacobiAm k (-K) = -(Real.pi / 2) := by rw [jacobiAm_neg, jacobiAm_legendreK hk]
      exact hnegK ▸ strictMono_jacobiAm k (by dsimp [z]; nlinarith [hx.1])
    have ham_lt : jacobiAm k (z x) < Real.pi / 2 :=
      (jacobiAm_legendreK hk) ▸ strictMono_jacobiAm k (by dsimp [z]; nlinarith [hx.2])
    exact mul_pos ha (by rw [jacobiCn_def]; exact Real.cos_pos_of_mem_Ioo ⟨ham_gt, ham_lt⟩)

/-- Repaired defocusing Jacobi elliptic modulus `k₂` in the intermediate regime
`q₀ < lamStar < q₀ + π²`. -/
noncomputable def ellipticModulusK2 (q₀ lamStar : ℝ) : ℝ :=
  let a₁ := funcV1Inv 2 q₀ lamStar (Real.sqrt (lamStar - q₀) / 2)
  Real.sqrt (a₁ ^ 2 / (2 * (lamStar - q₀) + 2 * a₁ ^ 2))

theorem ellipticModulusK2_def (q₀ lamStar : ℝ) :
    ellipticModulusK2 q₀ lamStar =
      let a₁ := funcV1Inv 2 q₀ lamStar (Real.sqrt (lamStar - q₀) / 2)
      Real.sqrt (a₁ ^ 2 / (2 * (lamStar - q₀) + 2 * a₁ ^ 2)) := by rfl

private lemma funcV1Inv_two_pos {q₀ lamStar : ℝ} (hgt : q₀ < lamStar)
    (hlt : lamStar < q₀ + Real.pi ^ 2) :
    0 < funcV1Inv 2 q₀ lamStar (Real.sqrt (lamStar - q₀) / 2) ∧
      Real.sqrt (lamStar - q₀) / 2 < Real.pi / 2 := by
  have hμ : 0 < lamStar - q₀ := sub_pos.mpr hgt
  have hy_lt : Real.sqrt (lamStar - q₀) / 2 < Real.pi / 2 := by
    have hmul : Real.sqrt (lamStar - q₀) < Real.pi := by
      by_contra! hge; nlinarith [Real.sq_sqrt hμ.le, Real.pi_pos]
    linarith
  exact ⟨funcV1Inv_mem_Ioi one_lt_two hgt ⟨by positivity, hy_lt⟩, hy_lt⟩

/-- In the intermediate regime `q₀ < lamStar < q₀ + π²`, `0 < k₂` and `k₂² < 1 / 2`. -/
theorem ellipticModulusK2_sq_lt_half {q₀ lamStar : ℝ} (hgt : q₀ < lamStar)
    (hlt : lamStar < q₀ + Real.pi ^ 2) :
    0 < ellipticModulusK2 q₀ lamStar ∧ ellipticModulusK2 q₀ lamStar ^ 2 < 1 / 2 := by
  have hμ : 0 < lamStar - q₀ := sub_pos.mpr hgt
  set a₁ := funcV1Inv 2 q₀ lamStar (Real.sqrt (lamStar - q₀) / 2)
  have hden : 0 < 2 * (lamStar - q₀) + 2 * a₁ ^ 2 := by positivity
  have hquot : 0 < a₁ ^ 2 / (2 * (lamStar - q₀) + 2 * a₁ ^ 2) :=
    div_pos (sq_pos_of_pos (funcV1Inv_two_pos hgt hlt).1) hden
  rw [ellipticModulusK2_def]; dsimp only
  exact ⟨Real.sqrt_pos.mpr hquot,
    by rw [Real.sq_sqrt hquot.le, div_lt_div_iff₀ hden two_pos]; linarith⟩

/-- In the intermediate regime `q₀ < lamStar < q₀ + π²`, `K(k₂) = √(lamStar - q₀ + a₁²) / 2`. -/
theorem legendreK_ellipticModulusK2 {q₀ lamStar : ℝ} (hgt : q₀ < lamStar)
    (hlt : lamStar < q₀ + Real.pi ^ 2) :
    legendreK (ellipticModulusK2 q₀ lamStar) =
      Real.sqrt (lamStar - q₀ +
        funcV1Inv 2 q₀ lamStar (Real.sqrt (lamStar - q₀) / 2) ^ 2) / 2 := by
  have hμ : 0 < lamStar - q₀ := sub_pos.mpr hgt
  obtain ⟨ha0, hy_lt⟩ := funcV1Inv_two_pos hgt hlt
  set a₁ := funcV1Inv 2 q₀ lamStar (Real.sqrt (lamStar - q₀) / 2)
  have hV1 := funcV1_funcV1Inv one_lt_two hgt ⟨by positivity, hy_lt⟩
  rw [funcV1_eq_halfWaveMoment, two_mul_conj_two_sub_two, Real.rpow_two,
    ODE.halfWaveMoment_two_eq_quarticMoment, quarticMoment_zero_of_nonneg (by positivity)] at hV1
  have hmod : Real.sqrt (a₁ ^ 2 / (lamStar - q₀) / (2 + 2 * (a₁ ^ 2 / (lamStar - q₀)))) =
      ellipticModulusK2 q₀ lamStar := by
    rw [ellipticModulusK2_def]; congr 1; have := hμ.ne'; field_simp; ring
  have hden : Real.sqrt (1 + a₁ ^ 2 / (lamStar - q₀)) =
      Real.sqrt (lamStar - q₀ + a₁ ^ 2) / Real.sqrt (lamStar - q₀) := by
    rw [← Real.sqrt_div (by positivity)]; congr 1; have := hμ.ne'; field_simp
  rw [hmod, hden] at hV1
  have hsμ : Real.sqrt (lamStar - q₀) ≠ 0 := (Real.sqrt_pos.mpr hμ).ne'
  have hs_sum : Real.sqrt (lamStar - q₀ + a₁ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp at hV1 ⊢; linarith

/-- In the intermediate regime `q₀ < lamStar < q₀ + π²`,
`u₁(x) = a₁ cn(2 K(k₂) x - K(k₂); k₂)` is a classical mode-1 Dirichlet half-wave on `[0, 1]` for
`u'' + (lamStar - q₀) u = -u³`. -/
theorem isDirichletHalfWaveOn_jacobiCn_k2 {q₀ lamStar : ℝ} (hgt : q₀ < lamStar)
    (hlt : lamStar < q₀ + Real.pi ^ 2) :
    ODE.IsDirichletHalfWaveOn (lamStar - q₀) (-1) 3 0 1 1
      (fun x ↦ funcV1Inv 2 q₀ lamStar (Real.sqrt (lamStar - q₀) / 2) *
        jacobiCn (ellipticModulusK2 q₀ lamStar)
          (2 * legendreK (ellipticModulusK2 q₀ lamStar) * x -
            legendreK (ellipticModulusK2 q₀ lamStar))) := by
  have hμ : 0 < lamStar - q₀ := sub_pos.mpr hgt
  obtain ⟨_, hk_half⟩ := ellipticModulusK2_sq_lt_half hgt hlt
  refine isDirichletHalfWaveOn_jacobiCn_of_sq_eq (funcV1Inv_two_pos hgt hlt).1 (by linarith) ?_
    (Real.sq_sqrt (div_nonneg (sq_nonneg _) (by positivity)))
  rw [legendreK_ellipticModulusK2 hgt hlt, div_pow, Real.sq_sqrt (by positivity)]; ring

/-- Repaired defocusing Jacobi elliptic modulus `k₃` in the sub-prior regime `lamStar < q₀`. -/
noncomputable def ellipticModulusK3 (q₀ lamStar : ℝ) : ℝ :=
  let a₁ := funcV3Inv 2 q₀ lamStar (Real.sqrt (q₀ - lamStar) / 2)
  Real.sqrt (a₁ ^ 2 / (2 * (lamStar - q₀) + 2 * a₁ ^ 2))

theorem ellipticModulusK3_def (q₀ lamStar : ℝ) :
    ellipticModulusK3 q₀ lamStar =
      let a₁ := funcV3Inv 2 q₀ lamStar (Real.sqrt (q₀ - lamStar) / 2)
      Real.sqrt (a₁ ^ 2 / (2 * (lamStar - q₀) + 2 * a₁ ^ 2)) := by rfl

private lemma funcV3Inv_two_gt {q₀ lamStar : ℝ} (hlt : lamStar < q₀) :
    let a₁ := funcV3Inv 2 q₀ lamStar (Real.sqrt (q₀ - lamStar) / 2)
    0 < a₁ ∧ Real.sqrt (2 * (q₀ - lamStar)) < a₁ ∧ 2 * (q₀ - lamStar) < a₁ ^ 2 := by
  have hμ : 0 < q₀ - lamStar := sub_pos.mpr hlt
  have hmem := funcV3Inv_mem_Ioi one_lt_two hlt (y := Real.sqrt (q₀ - lamStar) / 2) (by positivity)
  rw [conjExponent_two, show ((2 : ℝ) - 1) / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow] at hmem
  exact ⟨lt_of_le_of_lt (Real.sqrt_nonneg _) hmem, hmem,
    by nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 2 * (q₀ - lamStar)),
      Real.sqrt_nonneg (2 * (q₀ - lamStar))]⟩

/-- In the sub-prior regime `lamStar < q₀`, `0 < k₃` and `1 / 2 < k₃² < 1`. -/
theorem ellipticModulusK3_sq_mem_Ioo {q₀ lamStar : ℝ} (hlt : lamStar < q₀) :
    0 < ellipticModulusK3 q₀ lamStar ∧
      1 / 2 < ellipticModulusK3 q₀ lamStar ^ 2 ∧ ellipticModulusK3 q₀ lamStar ^ 2 < 1 := by
  obtain ⟨ha0, -, ha_sq⟩ := funcV3Inv_two_gt hlt
  set a₁ := funcV3Inv 2 q₀ lamStar (Real.sqrt (q₀ - lamStar) / 2)
  have hden : 0 < 2 * (lamStar - q₀) + 2 * a₁ ^ 2 := by linarith
  have hquot : 0 < a₁ ^ 2 / (2 * (lamStar - q₀) + 2 * a₁ ^ 2) := div_pos (sq_pos_of_pos ha0) hden
  rw [ellipticModulusK3_def]; dsimp only
  exact ⟨Real.sqrt_pos.mpr hquot,
    by rw [Real.sq_sqrt hquot.le, div_lt_div_iff₀ two_pos hden]; linarith,
    by rw [Real.sq_sqrt hquot.le, div_lt_one hden]; linarith⟩

/-- In the sub-prior regime `lamStar < q₀`, `K(k₃) = √(lamStar - q₀ + a₁²) / 2`. -/
theorem legendreK_ellipticModulusK3 {q₀ lamStar : ℝ} (hlt : lamStar < q₀) :
    legendreK (ellipticModulusK3 q₀ lamStar) =
      Real.sqrt (lamStar - q₀ +
        funcV3Inv 2 q₀ lamStar (Real.sqrt (q₀ - lamStar) / 2) ^ 2) / 2 := by
  have hμ : 0 < q₀ - lamStar := sub_pos.mpr hlt
  obtain ⟨ha0, ha_gt, ha_sq⟩ := funcV3Inv_two_gt hlt
  set a₁ := funcV3Inv 2 q₀ lamStar (Real.sqrt (q₀ - lamStar) / 2)
  have hsum_pos : 0 < lamStar - q₀ + a₁ ^ 2 := by linarith
  have hV3 := funcV3_funcV3Inv one_lt_two hlt (y := Real.sqrt (q₀ - lamStar) / 2) (by positivity)
  rw [funcV3_two_eq hlt ha_gt] at hV3; dsimp only at hV3
  set B := a₁ ^ 2 / (2 * (q₀ - lamStar))
  have hB1 : 0 < B - 1 := sub_pos.mpr ((one_lt_div (by positivity)).mpr ha_sq)
  have hneg : -B / (B - 1) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hB1.le
  rw [ellipticKParam_of_nonpos hneg] at hV3
  have hmod : Real.sqrt (-(-B / (B - 1))) / Real.sqrt (1 - -B / (B - 1)) =
      ellipticModulusK3 q₀ lamStar := by
    rw [← Real.sqrt_div (neg_nonneg.mpr hneg), ellipticModulusK3_def]
    change Real.sqrt _ = Real.sqrt (a₁ ^ 2 / (2 * (lamStar - q₀) + 2 * a₁ ^ 2))
    congr 1; rw [div_eq_div_iff (by linarith) (by linarith)]
    dsimp [B]; have := hμ.ne'; have := hB1.ne'; field_simp; ring
  have hprod_sqrt : Real.sqrt (B - 1) * Real.sqrt (1 - -B / (B - 1)) =
      Real.sqrt (lamStar - q₀ + a₁ ^ 2) / Real.sqrt (q₀ - lamStar) := by
    rw [← Real.sqrt_mul hB1.le, ← Real.sqrt_div hsum_pos.le]
    congr 1; dsimp [B]; have := hμ.ne'; have := hB1.ne'; field_simp; ring
  rw [hmod, show 1 / Real.sqrt (B - 1) *
      (legendreK (ellipticModulusK3 q₀ lamStar) / Real.sqrt (1 - -B / (B - 1))) =
    legendreK (ellipticModulusK3 q₀ lamStar) /
      (Real.sqrt (B - 1) * Real.sqrt (1 - -B / (B - 1))) by ring, hprod_sqrt] at hV3
  have hsμ : Real.sqrt (q₀ - lamStar) ≠ 0 := (Real.sqrt_pos.mpr hμ).ne'
  have hss : Real.sqrt (lamStar - q₀ + a₁ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hsum_pos).ne'
  field_simp at hV3 ⊢; linarith

/-- In the sub-prior regime `lamStar < q₀`,
`u₁(x) = a₁ cn(2 K(k₃) x - K(k₃); k₃)` is a classical mode-1 Dirichlet half-wave on `[0, 1]` for
`u'' + (lamStar - q₀) u = -u³`. -/
theorem isDirichletHalfWaveOn_jacobiCn_k3 {q₀ lamStar : ℝ} (hlt : lamStar < q₀) :
    ODE.IsDirichletHalfWaveOn (lamStar - q₀) (-1) 3 0 1 1
      (fun x ↦ funcV3Inv 2 q₀ lamStar (Real.sqrt (q₀ - lamStar) / 2) *
        jacobiCn (ellipticModulusK3 q₀ lamStar)
          (2 * legendreK (ellipticModulusK3 q₀ lamStar) * x -
            legendreK (ellipticModulusK3 q₀ lamStar))) := by
  obtain ⟨ha0, -, ha_sq⟩ := funcV3Inv_two_gt hlt
  obtain ⟨_, _, hk_sq⟩ := ellipticModulusK3_sq_mem_Ioo hlt
  refine isDirichletHalfWaveOn_jacobiCn_of_sq_eq ha0 hk_sq ?_
    (Real.sq_sqrt (div_nonneg (sq_nonneg _) (by linarith)))
  rw [legendreK_ellipticModulusK3 hlt, div_pow, Real.sq_sqrt (by linarith)]; ring

/-- Threshold elliptic parameter `k₄ = 2 ∫₀¹ (1 / √((1 / 2)(1 - t⁴))) dt` at `lamStar = q₀`. -/
noncomputable def ellipticParamK4 : ℝ :=
  2 * ∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 / 2 * (1 - t ^ 4))

theorem ellipticParamK4_def :
    ellipticParamK4 = 2 * ∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 / 2 * (1 - t ^ 4)) := by rfl

/-- Exact relation `k₄ = 2 √2 I₀(2)` linking `ellipticParamK4` to `thresholdMomentI0 2`. -/
theorem ellipticParamK4_eq_thresholdMomentI0 :
    ellipticParamK4 = 2 * Real.sqrt 2 * thresholdMomentI0 2 := by
  rw [ellipticParamK4_def, thresholdMomentI0_def, two_mul_conj_two,
    mul_assoc 2 (Real.sqrt 2), ← intervalIntegral.integral_const_mul (Real.sqrt 2)]
  congr 1; refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    show 1 / 2 * (1 - t ^ 4) = (1 - t ^ 4) / 2 by ring, Real.sqrt_div' _ zero_le_two]
  have : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'; field_simp

/-- Exact evaluation `k₄ = 2 K(1 / √2)` at lemniscatic modulus `1 / √2`. -/
theorem ellipticParamK4_eq_two_mul_legendreK :
    ellipticParamK4 = 2 * legendreK (1 / Real.sqrt 2) := by
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hint : (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 / 2 * (1 - t ^ 4))) =
      Real.sqrt 2 * ellipticKParam (-1) := by
    rw [ellipticKParam_eq_jacobi_integral (by norm_num : (-1 : ℝ) < 1),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le zero_le_one] at ht
    have ht2 : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    rw [show 1 / 2 * (1 - t ^ 4) = ((1 - t ^ 2) * (1 - (-1) * t ^ 2)) / 2 by ring,
      Real.sqrt_div (mul_nonneg ht2 (by nlinarith [sq_nonneg t])), Real.sqrt_mul ht2]
    field_simp
  rw [ellipticParamK4_def, hint, ellipticKParam_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0)]
  simp only [neg_neg, Real.sqrt_one, sub_neg_eq_add, show (1 : ℝ) + 1 = 2 by norm_num]
  field_simp

private lemma hasDerivAt_jacobiSd_lemniscatic (z : ℝ) :
    let k := 1 / Real.sqrt 2
    HasDerivAt (fun u ↦ jacobiSn k u / jacobiDn k u) (jacobiCn k z / jacobiDn k z ^ 2) z ∧
      HasDerivAt (fun u ↦ jacobiCn k u / jacobiDn k u ^ 2)
        (-(1 / 2) * (jacobiSn k z / jacobiDn k z) ^ 3) z := by
  set k : ℝ := 1 / Real.sqrt 2
  have hk_sq_eq : k ^ 2 = 1 / 2 := by dsimp [k]; rw [div_pow, one_pow, Real.sq_sqrt zero_le_two]
  have hk_sq : k ^ 2 < 1 := by linarith
  have hdn_ne : jacobiDn k z ≠ 0 := (jacobiDn_pos hk_sq z).ne'
  refine ⟨((hasDerivAt_jacobiSn hk_sq z).div (hasDerivAt_jacobiDn hk_sq z) hdn_ne).congr_deriv ?_,
    ((hasDerivAt_jacobiCn hk_sq z).div ((hasDerivAt_jacobiDn hk_sq z).pow 2)
      (pow_ne_zero 2 hdn_ne)).congr_deriv ?_⟩
  · rw [show jacobiCn k z * jacobiDn k z * jacobiDn k z -
        jacobiSn k z * (-k ^ 2 * jacobiSn k z * jacobiCn k z) =
      jacobiCn k z * (jacobiDn k z ^ 2 + k ^ 2 * jacobiSn k z ^ 2) by ring,
      jacobiDn_sq_add_sq_mul_jacobiSn_sq hk_sq.le z, mul_one]
  · have hcn2 : jacobiCn k z ^ 2 = 1 - jacobiSn k z ^ 2 := by
      linarith [jacobiSn_sq_add_jacobiCn_sq k z]
    have hcomb : -jacobiDn k z ^ 2 + 2 * k ^ 2 * jacobiCn k z ^ 2 =
        -(1 / 2) * jacobiSn k z ^ 2 := by rw [jacobiDn_sq hk_sq.le z, hk_sq_eq, hcn2]; ring
    simp only [Pi.pow_apply, Nat.cast_ofNat]
    rw [show (-jacobiSn k z * jacobiDn k z) * jacobiDn k z ^ 2 -
        jacobiCn k z * (2 * jacobiDn k z ^ (2 - 1) * (-k ^ 2 * jacobiSn k z * jacobiCn k z)) =
      jacobiDn k z * jacobiSn k z * (-jacobiDn k z ^ 2 + 2 * k ^ 2 * jacobiCn k z ^ 2) by ring,
      hcomb]
    field_simp

/-- At the critical threshold `lamStar = q₀`, the repaired lemniscatic half-wave
`u₁(x) = (k₄ / √2) sn(k₄ x; 1 / √2) / dn(k₄ x; 1 / √2)` is a classical mode-1 Dirichlet half-wave
on `[0, 1]` for `u'' = -u³`. -/
theorem isDirichletHalfWaveOn_jacobiSd :
    ODE.IsDirichletHalfWaveOn 0 (-1) 3 0 1 1
      (fun x ↦ ellipticParamK4 / Real.sqrt 2 *
        (jacobiSn (1 / Real.sqrt 2) (ellipticParamK4 * x) /
          jacobiDn (1 / Real.sqrt 2) (ellipticParamK4 * x))) := by
  set k : ℝ := 1 / Real.sqrt 2
  have hk_sq : k ^ 2 < 1 := by
    dsimp [k]; rw [div_pow, one_pow, Real.sq_sqrt zero_le_two]; norm_num
  have hk4_pos : 0 < ellipticParamK4 := by
    rw [ellipticParamK4_eq_two_mul_legendreK]; exact mul_pos two_pos (legendreK_pos hk_sq)
  let u' : ℝ → ℝ := fun x ↦ ellipticParamK4 ^ 2 / Real.sqrt 2 *
    (jacobiCn k (ellipticParamK4 * x) / jacobiDn k (ellipticParamK4 * x) ^ 2)
  have hsol : ODE.IsPlanarSystemSol 0 (-1) 3
      (fun x ↦ ellipticParamK4 / Real.sqrt 2 *
        (jacobiSn k (ellipticParamK4 * x) / jacobiDn k (ellipticParamK4 * x))) u' := by
    rw [ODE.isPlanarSystemSol_iff]; intro x
    have hz : HasDerivAt (fun y : ℝ ↦ ellipticParamK4 * y) ellipticParamK4 x := by
      simpa using (hasDerivAt_id x).const_mul ellipticParamK4
    obtain ⟨hd1, hd2⟩ := hasDerivAt_jacobiSd_lemniscatic (ellipticParamK4 * x)
    refine ⟨((hd1.comp x hz).const_mul (ellipticParamK4 / Real.sqrt 2)).congr_deriv
      (by dsimp [u']; ring),
      ((hd2.comp x hz).const_mul (ellipticParamK4 ^ 2 / Real.sqrt 2)).congr_deriv ?_⟩
    rw [planarForceQ_three]; dsimp [k]
    have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    have hdn_ne : jacobiDn (1 / Real.sqrt 2) (ellipticParamK4 * x) ≠ 0 :=
      (jacobiDn_pos hk_sq _).ne'
    field_simp; rw [Real.sq_sqrt zero_le_two]; ring
  refine isDirichletHalfWaveOn_of_planarSol_pos hsol
    (by simp [jacobiSn_zero, jacobiDn_zero]) ?_ ?_
  · rw [mul_one, ellipticParamK4_eq_two_mul_legendreK]
    have hanti := jacobiSn_antiperiodic hk_sq 0
    rw [zero_add, jacobiSn_zero, neg_zero] at hanti
    change _ * (jacobiSn k (2 * legendreK k) / _) = 0
    rw [hanti, zero_div, mul_zero]
  · intro x hx
    have hK_pos : 0 < legendreK k := legendreK_pos hk_sq
    have ham_pos : 0 < jacobiAm k (ellipticParamK4 * x) := by
      simpa [jacobiAm_zero] using strictMono_jacobiAm k (mul_pos hk4_pos hx.1)
    have ham_lt : jacobiAm k (ellipticParamK4 * x) < Real.pi := by
      have h2K : jacobiAm k (2 * legendreK k) = Real.pi := by
        simpa [jacobiAm_zero] using jacobiAm_add_two_mul_legendreK hk_sq 0
      exact h2K ▸ strictMono_jacobiAm k
        (by rw [ellipticParamK4_eq_two_mul_legendreK]; nlinarith [hx.2])
    exact mul_pos (div_pos hk4_pos (Real.sqrt_pos.mpr two_pos))
      (div_pos (by rw [jacobiSn_def]; exact Real.sin_pos_of_pos_of_lt_pi ham_pos ham_lt)
        (jacobiDn_pos hk_sq _))

/-! ### 3. Explicit `L^2([0, 1])` Optimal Potential and Repaired Theorem 6.1 -/

/-- Explicit five-regime continuous optimal potential profile `\hat q(x)` on `[0, 1]` solving
Problem `(IOSP)` for `m = 1` and `p = 2`. -/
noncomputable def explicitOptimalProfileL2 (q₀ lamStar x : ℝ) : ℝ :=
  if q₀ + Real.pi ^ 2 < lamStar then
    q₀ + (funcV2Inv 2 q₀ lamStar (Real.sqrt (lamStar - q₀) / 2) *
      jacobiSn (ellipticModulusK1 q₀ lamStar) (ellipticFreqOmega1 q₀ lamStar * x)) ^ 2
  else if lamStar = q₀ + Real.pi ^ 2 then q₀
  else if q₀ < lamStar then
    q₀ - (funcV1Inv 2 q₀ lamStar (Real.sqrt (lamStar - q₀) / 2) *
      jacobiCn (ellipticModulusK2 q₀ lamStar)
        (2 * legendreK (ellipticModulusK2 q₀ lamStar) * x -
          legendreK (ellipticModulusK2 q₀ lamStar))) ^ 2
  else if lamStar < q₀ then
    q₀ - (funcV3Inv 2 q₀ lamStar (Real.sqrt (q₀ - lamStar) / 2) *
      jacobiCn (ellipticModulusK3 q₀ lamStar)
        (2 * legendreK (ellipticModulusK3 q₀ lamStar) * x -
          legendreK (ellipticModulusK3 q₀ lamStar))) ^ 2
  else
    q₀ - (ellipticParamK4 / Real.sqrt 2 *
      (jacobiSn (1 / Real.sqrt 2) (ellipticParamK4 * x) /
        jacobiDn (1 / Real.sqrt 2) (ellipticParamK4 * x))) ^ 2

theorem explicitOptimalProfileL2_def (q₀ lamStar : ℝ) :
    explicitOptimalProfileL2 q₀ lamStar = fun x ↦
      if q₀ + Real.pi ^ 2 < lamStar then
        q₀ + (funcV2Inv 2 q₀ lamStar (Real.sqrt (lamStar - q₀) / 2) *
          jacobiSn (ellipticModulusK1 q₀ lamStar) (ellipticFreqOmega1 q₀ lamStar * x)) ^ 2
      else if lamStar = q₀ + Real.pi ^ 2 then q₀
      else if q₀ < lamStar then
        q₀ - (funcV1Inv 2 q₀ lamStar (Real.sqrt (lamStar - q₀) / 2) *
          jacobiCn (ellipticModulusK2 q₀ lamStar)
            (2 * legendreK (ellipticModulusK2 q₀ lamStar) * x -
              legendreK (ellipticModulusK2 q₀ lamStar))) ^ 2
      else if lamStar < q₀ then
        q₀ - (funcV3Inv 2 q₀ lamStar (Real.sqrt (q₀ - lamStar) / 2) *
          jacobiCn (ellipticModulusK3 q₀ lamStar)
            (2 * legendreK (ellipticModulusK3 q₀ lamStar) * x -
              legendreK (ellipticModulusK3 q₀ lamStar))) ^ 2
      else
        q₀ - (ellipticParamK4 / Real.sqrt 2 *
          (jacobiSn (1 / Real.sqrt 2) (ellipticParamK4 * x) /
            jacobiDn (1 / Real.sqrt 2) (ellipticParamK4 * x))) ^ 2 := by rfl

theorem explicitOptimalProfileL2_of_gt_add_pi_sq {q₀ lamStar : ℝ}
    (hgt : q₀ + Real.pi ^ 2 < lamStar) (x : ℝ) :
    explicitOptimalProfileL2 q₀ lamStar x =
      q₀ + (funcV2Inv 2 q₀ lamStar (Real.sqrt (lamStar - q₀) / 2) *
        jacobiSn (ellipticModulusK1 q₀ lamStar) (ellipticFreqOmega1 q₀ lamStar * x)) ^ 2 := by
  rw [explicitOptimalProfileL2, ite_eq_left_iff.mpr fun h ↦ absurd hgt h]

@[simp]
theorem explicitOptimalProfileL2_add_pi_sq (q₀ x : ℝ) :
    explicitOptimalProfileL2 q₀ (q₀ + Real.pi ^ 2) x = q₀ := by
  simp [explicitOptimalProfileL2]

theorem explicitOptimalProfileL2_of_mem_Ioo {q₀ lamStar : ℝ} (hgt : q₀ < lamStar)
    (hlt : lamStar < q₀ + Real.pi ^ 2) (x : ℝ) :
    explicitOptimalProfileL2 q₀ lamStar x =
      q₀ - (funcV1Inv 2 q₀ lamStar (Real.sqrt (lamStar - q₀) / 2) *
        jacobiCn (ellipticModulusK2 q₀ lamStar)
          (2 * legendreK (ellipticModulusK2 q₀ lamStar) * x -
            legendreK (ellipticModulusK2 q₀ lamStar))) ^ 2 := by
  rw [explicitOptimalProfileL2]; split_ifs <;> first | rfl | linarith

theorem explicitOptimalProfileL2_of_lt {q₀ lamStar : ℝ} (hlt : lamStar < q₀) (x : ℝ) :
    explicitOptimalProfileL2 q₀ lamStar x =
      q₀ - (funcV3Inv 2 q₀ lamStar (Real.sqrt (q₀ - lamStar) / 2) *
        jacobiCn (ellipticModulusK3 q₀ lamStar)
          (2 * legendreK (ellipticModulusK3 q₀ lamStar) * x -
            legendreK (ellipticModulusK3 q₀ lamStar))) ^ 2 := by
  have hpi : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  rw [explicitOptimalProfileL2]; split_ifs <;> first | rfl | linarith

@[simp]
theorem explicitOptimalProfileL2_self (q₀ x : ℝ) :
    explicitOptimalProfileL2 q₀ q₀ x =
      q₀ - (ellipticParamK4 / Real.sqrt 2 *
        (jacobiSn (1 / Real.sqrt 2) (ellipticParamK4 * x) /
          jacobiDn (1 / Real.sqrt 2) (ellipticParamK4 * x))) ^ 2 := by
  have hpi : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  rw [explicitOptimalProfileL2]; split_ifs <;> first | rfl | linarith

/-- For every `q₀, lamStar : ℝ`, `explicitOptimalProfileL2 q₀ lamStar` is continuous on `ℝ`. -/
theorem continuous_explicitOptimalProfileL2 (q₀ lamStar : ℝ) :
    Continuous (explicitOptimalProfileL2 q₀ lamStar) := by
  rw [explicitOptimalProfileL2_def]; split_ifs
  · exact continuous_const.add ((continuous_const.mul ((continuous_jacobiSn _).comp
      (continuous_const.mul continuous_id))).pow 2)
  · exact continuous_const
  · exact continuous_const.sub ((continuous_const.mul ((continuous_jacobiCn _).comp
      ((continuous_const.mul continuous_id).sub continuous_const))).pow 2)
  · exact continuous_const.sub ((continuous_const.mul ((continuous_jacobiCn _).comp
      ((continuous_const.mul continuous_id).sub continuous_const))).pow 2)
  · have hk_sq : (1 / Real.sqrt 2) ^ 2 < 1 := by
      rw [div_pow, one_pow, Real.sq_sqrt zero_le_two]; norm_num
    exact continuous_const.sub ((continuous_const.mul
      (((continuous_jacobiSn _).comp (continuous_const.mul continuous_id)).div
        ((continuous_jacobiDn _).comp (continuous_const.mul continuous_id))
        fun _ ↦ (jacobiDn_pos hk_sq _).ne')).pow 2)

/-- For every `q₀, lamStar : ℝ`, `explicitOptimalProfileL2 q₀ lamStar` belongs to `L^2([0, 1])`. -/
theorem memLp_explicitOptimalProfileL2 (q₀ lamStar : ℝ) :
    MemLp (explicitOptimalProfileL2 q₀ lamStar) 2 μ01 :=
  (continuous_explicitOptimalProfileL2 q₀ lamStar).continuousOn.memLp_restrict_of_subset_isCompact
    isCompact_Icc measurableSet_Icc Subset.rfl 2

/-- Explicit `L^2([0, 1])` potential `\hat q` solving Problem `(IOSP)` for `m = 1` and `p = 2`. -/
noncomputable def explicitOptimalPotentialL2 (q₀ lamStar : ℝ) : Lp ℝ 2 μ01 :=
  (memLp_explicitOptimalProfileL2 q₀ lamStar).toLp (explicitOptimalProfileL2 q₀ lamStar)

theorem explicitOptimalPotentialL2_def (q₀ lamStar : ℝ) :
    explicitOptimalPotentialL2 q₀ lamStar =
      (memLp_explicitOptimalProfileL2 q₀ lamStar).toLp
        (explicitOptimalProfileL2 q₀ lamStar) := by rfl

/-- Almost-everywhere evaluation of `explicitOptimalPotentialL2 q₀ lamStar` on `[0, 1]`. -/
theorem explicitOptimalPotentialL2_coeFn_ae (q₀ lamStar : ℝ) :
    (explicitOptimalPotentialL2 q₀ lamStar : ℝ → ℝ) =ᵐ[μ01]
      explicitOptimalProfileL2 q₀ lamStar :=
  (memLp_explicitOptimalProfileL2 q₀ lamStar).coeFn_toLp

private lemma sq_eq_of_isDirichletHalfWaveOn_mode_one {q₀ lamStar ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    {u₁ u₂ : ℝ → ℝ} (hu₁ : ODE.IsDirichletHalfWaveOn (lamStar - q₀) ε 3 0 1 1 u₁)
    (hu₂ : ODE.IsDirichletHalfWaveOn (lamStar - q₀) ε 3 0 1 1 u₂) :
    ∀ x ∈ Icc (0 : ℝ) 1, u₁ x ^ 2 = u₂ x ^ 2 := by
  have hq : (1 : ℝ) < 2 * (2 : ℝ).conjExponent - 1 := one_lt_criticalExponent one_lt_two
  rw [← two_mul_conj_two_sub_one] at hu₁ hu₂
  obtain ⟨_, _, X₁, s₁, hs₁, hturn₁, hQ₁, hlen₁, heq₁⟩ :=
    (ODE.isDirichletHalfWaveOn_iff_exists_turningPoint hε hq).mp hu₁
  obtain ⟨_, _, X₂, s₂, hs₂, hturn₂, hQ₂, hlen₂, heq₂⟩ :=
    (ODE.isDirichletHalfWaveOn_iff_exists_turningPoint hε hq).mp hu₂
  have htime₁ : ODE.signChangingTimeMap (lamStar - q₀) ε (2 * (2 : ℝ).conjExponent - 1) X₁ =
      2 / ((1 : ℕ) : ℝ) := by norm_num at hlen₁ ⊢; linarith
  have htime₂ : ODE.signChangingTimeMap (lamStar - q₀) ε (2 * (2 : ℝ).conjExponent - 1) X₂ =
      2 / ((1 : ℕ) : ℝ) := by norm_num at hlen₂ ⊢; linarith
  have hX_eq : X₁ = X₂ := by
    rcases hε with rfl | rfl
    · have hgt_p : q₀ + (((1 : ℕ) : ℝ) * Real.pi) ^ 2 < lamStar := by
        have hsign := (eq_criticalSign_of_isDirichletHalfWaveOn one_lt_two (Or.inl rfl) hu₁).2
        rw [criticalSign_def] at hsign; split_ifs at hsign with h <;> [exact h; norm_num at hsign]
      exact (turningAmplitude_eq_funcV2Inv one_lt_two le_rfl hgt_p hturn₁.1 hQ₁ htime₁).trans
        (turningAmplitude_eq_funcV2Inv one_lt_two le_rfl hgt_p hturn₂.1 hQ₂ htime₂).symm
    · rcases lt_trichotomy q₀ lamStar with hgt0 | rfl | hlt0
      · exact (turningAmplitude_eq_funcV1Inv one_lt_two le_rfl hgt0 hturn₁.1 htime₁).trans
          (turningAmplitude_eq_funcV1Inv one_lt_two le_rfl hgt0 hturn₂.1 htime₂).symm
      · rw [sub_self] at htime₁ htime₂
        exact (turningAmplitude_eq_at_priorValue one_lt_two le_rfl hturn₁.1 htime₁).trans
          (turningAmplitude_eq_at_priorValue one_lt_two le_rfl hturn₂.1 htime₂).symm
      · exact (turningAmplitude_eq_funcV3Inv one_lt_two le_rfl hlt0 hs₁ hturn₁ htime₁).trans
          (turningAmplitude_eq_funcV3Inv one_lt_two le_rfl hlt0 hs₂ hturn₂ htime₂).symm
  subst hX_eq; intro x hx
  rcases heq₁ with h1 | h1 <;> rcases heq₂ with h2 | h2 <;> rw [h1 hx, h2 hx] <;> ring

private lemma ae_eq_profile_of_isIOSPSolution_ofReal {p' : ℝ≥0∞} (hp' : p' = ENNReal.ofReal 2)
    {q₀ lamStar : ℝ} {qHat : Lp ℝ p' μ01}
    (hsol : IsIOSPSolution p' 1 lamStar (constPotential p' q₀) qHat) :
    (qHat : ℝ → ℝ) =ᵐ[μ01] explicitOptimalProfileL2 q₀ lamStar := by
  subst hp'
  rcases lt_trichotomy (q₀ + Real.pi ^ 2) lamStar with hgt_p | rfl | hlt_p
  · obtain ⟨uOpt, -, huOpt, hae⟩ :=
      optimalPotential_ae_eq_of_gt one_lt_two le_rfl (by simpa using hgt_p) hsol
    rw [two_mul_conj_two_sub_one] at huOpt
    have hsq := sq_eq_of_isDirichletHalfWaveOn_mode_one (Or.inl rfl) huOpt
      (isDirichletHalfWaveOn_jacobiSn hgt_p)
    filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with x hx hxI
    rw [hx, two_mul_conj_two_sub_two, Real.rpow_two, sq_abs, hsq x hxI,
      explicitOptimalProfileL2_of_gt_add_pi_sq hgt_p]
  · rw [(isIOSPSolution_iff_eq_of_eigenvalue_eq (ENNReal.one_le_ofReal.mpr one_lt_two.le)
        (by simp)).mp hsol]
    filter_upwards [constPotential_coeFn_ae (ENNReal.ofReal 2) q₀] with x hx
    rw [hx, explicitOptimalProfileL2_add_pi_sq]
  · obtain ⟨uOpt, -, huOpt, hae⟩ :=
      optimalPotential_ae_eq_of_lt one_lt_two le_rfl (by simpa using hlt_p) hsol
    rw [two_mul_conj_two_sub_one] at huOpt
    have hsub : ∀ {u₁ : ℝ → ℝ}, ODE.IsDirichletHalfWaveOn (lamStar - q₀) (-1) 3 0 1 1 u₁ →
        (∀ x, explicitOptimalProfileL2 q₀ lamStar x = q₀ - u₁ x ^ 2) →
        (qHat : ℝ → ℝ) =ᵐ[μ01] explicitOptimalProfileL2 q₀ lamStar := fun hu₁ hprof ↦ by
      have hsq := sq_eq_of_isDirichletHalfWaveOn_mode_one (Or.inr rfl) huOpt hu₁
      filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with x hx hxI
      rw [hx, two_mul_conj_two_sub_two, Real.rpow_two, sq_abs, hsq x hxI, hprof]
    rcases lt_trichotomy q₀ lamStar with hgt0 | rfl | hlt0
    · exact hsub (isDirichletHalfWaveOn_jacobiCn_k2 hgt0 hlt_p)
        (explicitOptimalProfileL2_of_mem_Ioo hgt0 hlt_p)
    · exact hsub (by simpa [sub_self] using isDirichletHalfWaveOn_jacobiSd)
        (explicitOptimalProfileL2_self q₀)
    · exact hsub (isDirichletHalfWaveOn_jacobiCn_k3 hlt0) (explicitOptimalProfileL2_of_lt hlt0)

private lemma eq_explicitOptimalPotentialL2_of_isIOSPSolution {q₀ lamStar : ℝ}
    {qHat : Lp ℝ 2 μ01} (hsol : IsIOSPSolution 2 1 lamStar (constPotential 2 q₀) qHat) :
    qHat = explicitOptimalPotentialL2 q₀ lamStar := by
  have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  rw [Lp.ext_iff]
  exact (ae_eq_profile_of_isIOSPSolution_ofReal h2 hsol).trans
    (explicitOptimalPotentialL2_coeFn_ae q₀ lamStar).symm

/-- For every constant prior `q₀ : ℝ` and target principal eigenvalue `lamStar : ℝ`,
`explicitOptimalPotentialL2 q₀ lamStar` solves Problem `(IOSP)` for `m = 1` and `p = 2`. -/
theorem isIOSPSolution_explicitOptimalPotentialL2 (q₀ lamStar : ℝ) :
    IsIOSPSolution 2 1 lamStar (constPotential 2 q₀)
      (explicitOptimalPotentialL2 q₀ lamStar) := by
  obtain ⟨qOpt, hsol⟩ := exists_isIOSPSolution (by norm_num : (1 : ℝ≥0∞) < 2) le_rfl
    lamStar (constPotential 2 q₀)
  rwa [eq_explicitOptimalPotentialL2_of_isIOSPSolution hsol] at hsol

/-- Uniqueness and closed-form characterization in `L^2([0, 1])`: a potential `qHat ∈ L^2([0, 1])`
solves Problem `(IOSP)` for `m = 1`, `p = 2`, constant prior `q₀`, and target principal eigenvalue
`lamStar` if and only if `qHat = explicitOptimalPotentialL2 q₀ lamStar`. -/
theorem isIOSPSolution_two_one_iff (q₀ lamStar : ℝ) (qHat : Lp ℝ 2 μ01) :
    IsIOSPSolution 2 1 lamStar (constPotential 2 q₀) qHat ↔
      qHat = explicitOptimalPotentialL2 q₀ lamStar :=
  ⟨eq_explicitOptimalPotentialL2_of_isIOSPSolution,
    fun h ↦ h ▸ isIOSPSolution_explicitOptimalPotentialL2 q₀ lamStar⟩

/-- Almost-everywhere characterization of Problem `(IOSP)` in `L^2([0, 1])` (`m = 1, p = 2`) in
terms of the continuous five-regime profile `explicitOptimalProfileL2 q₀ lamStar`. -/
theorem isIOSPSolution_two_one_iff_ae_eq (q₀ lamStar : ℝ) (qHat : Lp ℝ 2 μ01) :
    IsIOSPSolution 2 1 lamStar (constPotential 2 q₀) qHat ↔
      (qHat : ℝ → ℝ) =ᵐ[μ01] explicitOptimalProfileL2 q₀ lamStar := by
  rw [isIOSPSolution_two_one_iff, Lp.ext_iff]
  exact ⟨fun h ↦ h.trans (explicitOptimalPotentialL2_coeFn_ae q₀ lamStar),
    fun h ↦ h.trans (explicitOptimalPotentialL2_coeFn_ae q₀ lamStar).symm⟩

/-- Exact `L^2` deviation norm of `explicitOptimalPotentialL2 q₀ lamStar` from `constPotential 2 q₀`
via `errorFormula 2 1 q₀ lamStar`. -/
theorem norm_explicitOptimalPotentialL2_sub_constPotential (q₀ lamStar : ℝ) :
    ‖explicitOptimalPotentialL2 q₀ lamStar - constPotential 2 q₀‖ =
      errorFormula 2 1 q₀ lamStar := by
  have haux : ∀ {p' : ℝ≥0∞} (hp' : p' = ENNReal.ofReal 2) (qHat : Lp ℝ p' μ01),
      IsIOSPSolution p' 1 lamStar (constPotential p' q₀) qHat →
      ‖qHat - constPotential p' q₀‖ = errorFormula 2 1 q₀ lamStar := by
    intro p' hp' qHat hsol; subst hp'
    exact norm_sub_eq_errorFormula_of_isIOSPSolution one_lt_two le_rfl hsol
  exact haux (by norm_num) (explicitOptimalPotentialL2 q₀ lamStar)
    (isIOSPSolution_explicitOptimalPotentialL2 q₀ lamStar)

end Papers.arxiv_2603_19824

end
