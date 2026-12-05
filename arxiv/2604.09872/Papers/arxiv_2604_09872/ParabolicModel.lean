module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohamed El Morsalani and Mohammed Barkatou, "Non-Autonomous Return Dynamics for Nested Convex
Bodies: Cubic Tangency, Summable Geometric Variation, and Critical Regimes", arXiv:2604.09872 (v2),
https://arxiv.org/abs/2604.09872v2. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Papers.arxiv_2604_09872.AbstractDrift
public import Papers.arxiv_2604_09872.GeometricTransition
public import Papers.arxiv_2604_09872.JetDiagonalVanishing

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.ZetaValues

/-!
# Explicit Nested Parabolic Boundary-Germ Model and Exact Finite Drift

This module formalizes the explicit nested parabolic boundary-germ family
$f_k(x) = -(\kappa_k / 2) x^2$ with $\kappa_k = (k + 1) / (k + 2)$, the closed-form normal
intersection and signed-arclength transition maps for quadratic boundary germs, the exact cubic
and quintic Taylor coefficients $\beta_k$ and $\gamma_k$, the exact evaluation
$\sum_{k=0}^{\infty} \beta_k = \pi^2 / 12 - 7 / 8$, and the certified finite-drift regime
starting at $s_0 = 10^{-3}$.

## Main declarations

* `Papers.arxiv_2604_09872.parabolicCurvature`,
  `Papers.arxiv_2604_09872.parabolicGraph`, `Papers.arxiv_2604_09872.parabolicFamily`:
  curvature sequence $\kappa_k = (k+1)/(k+2)$, quadratic boundary graphs, and the resulting
  `NestedConvexGraphs` family with `parabolicCurvature_sub`, `hasSum_parabolicCurvature_diff`,
  `geomVariation_parabolicFamily_le`, and `summable_geomVariation_parabolicFamily`.
* `Papers.arxiv_2604_09872.quadNormalParam`,
  `Papers.arxiv_2604_09872.quadSignedArclength`: exact quadratic normal intersection parameter
  $\lambda$ and closed-form signed arclength $s_a(x)$, with `quadNormalParam_nonneg`,
  `quadNormalParam_satisfies_quadratic`, `normalParam_parabolicFamily_eq`,
  `signedArclength_quadratic_eq`, and `scalarTransition_parabolicFamily_eq`.
* `Papers.arxiv_2604_09872.parabolicFamilyBeta`,
  `Papers.arxiv_2604_09872.parabolicFamilyGamma`: explicit cubic and quintic normal-form
  coefficients for the nested parabolic family, with `parabolicFamilyBeta_eq_cubic`,
  `parabolicFamilyBeta_neg`, `parabolicFamilyGamma_eq_quintic`,
  `scalarTransition_parabolicFamily_normalForm`, `transitionTaylorCoeff_parabolicFamily_three`,
  `transitionTaylorCoeff_parabolicFamily_five`, `hasSum_parabolicFamilyBeta`, and
  `tsum_parabolicFamilyBeta`.
* `Papers.arxiv_2604_09872.parabolicFamily_drift_thousandth` and
  `Papers.arxiv_2604_09872.cubicDriftPrediction_parabolicFamily`: certified finite drift,
  positivity and lower bound on the limit $s_\infty$, and cubic drift prediction at $s_0 = 10^{-3}$.

## Source correspondence

Formalizes Section 6.1–6.3 of `cubic_Dynamics_v3.tex`
(`arXiv:2604.09872v2`):
* `\label{eq:explicit-kappa-family}`–`\label{eq:parabolic-summable-variation}` —
  `parabolicCurvature`, `parabolicCurvature_sub`, `hasSum_parabolicCurvature_diff`,
  `parabolicGraph`, `parabolicFamily`, `geomVariation_parabolicFamily_le`, and
  `summable_geomVariation_parabolicFamily`.
* `\label{eq:parabolic-X-exact}`–`\label{eq:exact-parabolic-G}` — `quadNormalParam`,
  `quadNormalParam_satisfies_quadratic`, `normalParam_parabolicFamily_eq`,
  `quadSignedArclength`, `signedArclength_quadratic_eq`, and
  `scalarTransition_parabolicFamily_eq`.
* `\label{eq:parabolic-family-normal-form}`–`\label{eq:exact-beta-sum}` —
  `parabolicFamilyBeta`, `parabolicFamilyGamma`, `scalarTransition_parabolicFamily_normalForm`,
  `transitionTaylorCoeff_parabolicFamily_three`, `transitionTaylorCoeff_parabolicFamily_five`,
  `hasSum_parabolicFamilyBeta`, and `tsum_parabolicFamilyBeta`.
* `\label{eq:numerical-geometric-s0}`–`\label{eq:cubic-drift-prediction}` —
  `parabolicFamily_drift_thousandth` and `cubicDriftPrediction_parabolicFamily`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_09872

open Filter Topology

/-! ### Nested parabolic boundary-germ family -/

/-- Curvature parameter `κ k = (k + 1) / (k + 2)` for the explicit nested parabolic family. -/
noncomputable def parabolicCurvature (k : ℕ) : ℝ := ((k : ℝ) + 1) / ((k : ℝ) + 2)

theorem parabolicCurvature_def (k : ℕ) :
    parabolicCurvature k = ((k : ℝ) + 1) / ((k : ℝ) + 2) := by
  rw [parabolicCurvature]

/-- Representation `κ k = 1 - 1 / (k + 2)`. -/
theorem parabolicCurvature_eq_one_sub (k : ℕ) :
    parabolicCurvature k = 1 - 1 / ((k : ℝ) + 2) := by
  rw [parabolicCurvature_def]
  have hden : (k : ℝ) + 2 ≠ 0 := by positivity
  field_simp [hden]
  ring

/-- Positivity of `parabolicCurvature k`. -/
theorem parabolicCurvature_pos (k : ℕ) : 0 < parabolicCurvature k := by
  rw [parabolicCurvature_def]
  positivity

/-- Uniform lower bound `1 / 2 ≤ parabolicCurvature k`. -/
theorem parabolicCurvature_ge_half (k : ℕ) : (1 : ℝ) / 2 ≤ parabolicCurvature k := by
  rw [parabolicCurvature_def, le_div_iff₀ (by positivity)]
  linarith

/-- Strict upper bound `parabolicCurvature k < 1`. -/
theorem parabolicCurvature_lt_one (k : ℕ) : parabolicCurvature k < 1 := by
  rw [parabolicCurvature_def, div_lt_one (by positivity)]
  linarith

/-- Closed form for consecutive curvature differences `κ (k + 1) - κ k`. -/
theorem parabolicCurvature_sub (k : ℕ) :
    parabolicCurvature (k + 1) - parabolicCurvature k = 1 / (((k : ℝ) + 2) * ((k : ℝ) + 3)) := by
  rw [parabolicCurvature_def, parabolicCurvature_def]
  push_cast
  have h1 : (k : ℝ) + 2 ≠ 0 := by positivity
  have h2 : (k : ℝ) + 3 ≠ 0 := by positivity
  field_simp [h1, h2]
  ring

/-- Strict monotonicity of the curvature sequence `parabolicCurvature`. -/
theorem parabolicCurvature_strictMono : StrictMono parabolicCurvature := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  rw [← sub_pos, parabolicCurvature_sub]
  positivity

/-- Convergence `parabolicCurvature k → 1` as `k → ∞`. -/
theorem tendsto_parabolicCurvature_one : Tendsto parabolicCurvature atTop (nhds 1) := by
  have hdiv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      (Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
  have hsub : Tendsto (fun k : ℕ ↦ (1 : ℝ) - 1 / ((k : ℝ) + 2)) atTop (nhds (1 - 0)) :=
    tendsto_const_nhds.sub hdiv
  rw [sub_zero] at hsub
  exact hsub.congr fun k ↦ (parabolicCurvature_eq_one_sub k).symm

/-- Exact telescoping sum `∑ k, (κ (k + 1) - κ k) = 1 / 2`. -/
theorem hasSum_parabolicCurvature_diff :
    HasSum (fun k ↦ parabolicCurvature (k + 1) - parabolicCurvature k) (1 / 2) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg
    fun k ↦ sub_nonneg.mpr (parabolicCurvature_strictMono (Nat.lt_succ_self k)).le]
  have hsum : ∀ n : ℕ,
      ∑ k ∈ Finset.range n, (parabolicCurvature (k + 1) - parabolicCurvature k) =
        parabolicCurvature n - parabolicCurvature 0 :=
    fun n ↦ Finset.sum_range_sub parabolicCurvature n
  have h0 : parabolicCurvature 0 = 1 / 2 := by
    rw [parabolicCurvature_def]
    norm_num
  have hlim : Tendsto (fun n ↦ parabolicCurvature n - parabolicCurvature 0)
      atTop (nhds (1 - 1 / 2)) := by
    simpa [h0] using tendsto_parabolicCurvature_one.sub_const (parabolicCurvature 0)
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hlim
  exact hlim.congr fun n ↦ (hsum n).symm

/-- Quadratic boundary graph `f_k(x) = -(κ_k / 2) x^2` for the nested parabolic family. -/
noncomputable def parabolicGraph (k : ℕ) (x : ℝ) : ℝ := -(parabolicCurvature k / 2) * x ^ 2

theorem parabolicGraph_def (k : ℕ) (x : ℝ) :
    parabolicGraph k x = -(parabolicCurvature k / 2) * x ^ 2 := by
  rw [parabolicGraph]

private lemma contDiff_parabolicGraph (k : ℕ) : ContDiff ℝ ⊤ (parabolicGraph k) := by
  have hfn : parabolicGraph k = fun x : ℝ ↦ -(parabolicCurvature k / 2) * x ^ 2 :=
    funext (parabolicGraph_def k)
  rw [hfn]
  exact contDiff_const.mul (contDiff_id.pow 2)

private lemma deriv_parabolicGraph (k : ℕ) (x : ℝ) :
    deriv (parabolicGraph k) x = -(parabolicCurvature k * x) := by
  have hfn : parabolicGraph k = fun t : ℝ ↦ -(parabolicCurvature k / 2) * t ^ 2 :=
    funext (parabolicGraph_def k)
  rw [hfn]
  have hd : HasDerivAt (fun t : ℝ ↦ -(parabolicCurvature k / 2) * t ^ 2)
      (-(parabolicCurvature k / 2) * (2 * x ^ (2 - 1))) x :=
    (hasDerivAt_pow 2 x).const_mul (-(parabolicCurvature k / 2))
  convert hd.deriv using 1
  ring

/-- Canonical `NestedConvexGraphs` instance for the nested parabolic family over `(-ρ₀, ρ₀)`
with `0 < ρ₀ ≤ 1` and uniform $C^2$ bound `M₂ = 1`. -/
noncomputable def parabolicFamily {ρ₀ : ℝ} (hρ₀_pos : 0 < ρ₀)
    (hρ₀_le : ρ₀ ≤ 1) : NestedConvexGraphs where
  ρ₀ := ρ₀
  hρ₀ := hρ₀_pos
  M₂ := 1
  hM₂ := zero_le_one
  f := parabolicGraph
  smooth k := ((contDiff_parabolicGraph k).of_le le_top).contDiffOn
  bounded k := by
    have hfn : parabolicGraph k = fun x : ℝ ↦ -(parabolicCurvature k / 2) * x ^ 2 :=
      funext (parabolicGraph_def k)
    rw [hfn]
    exact isC2Bounded_quadratic ρ₀ (parabolicCurvature k)
  c2_le k := by
    have hfn : parabolicGraph k = fun x : ℝ ↦ -(parabolicCurvature k / 2) * x ^ 2 :=
      funext (parabolicGraph_def k)
    rw [hfn]
    refine (c2Norm_quadratic_le_of_le_one hρ₀_pos hρ₀_le (parabolicCurvature k)).trans ?_
    rw [abs_of_pos (parabolicCurvature_pos k)]
    exact (parabolicCurvature_lt_one k).le
  value_zero k := by simp [parabolicGraph_def]
  deriv_zero k := by simp [deriv_parabolicGraph]
  concave k := by
    refine ⟨convex_Ioo (-ρ₀) ρ₀, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [parabolicGraph_def, smul_eq_mul]
    set c := parabolicCurvature k
    have hc : 0 ≤ c := (parabolicCurvature_pos k).le
    have hxy : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
      rw [show a = 1 - b by linarith]
      ring
    have hnonneg : 0 ≤ (c / 2) * (a * b * (x - y) ^ 2) :=
      mul_nonneg (div_nonneg hc (by norm_num)) (mul_nonneg (mul_nonneg ha hb) (sq_nonneg _))
    have hdiff : -(c / 2) * (a * x + b * y) ^ 2 -
        (a * (-(c / 2) * x ^ 2) + b * (-(c / 2) * y ^ 2)) =
        (c / 2) * (a * b * (x - y) ^ 2) := by
      linear_combination (c / 2) * hxy
    linarith
  nested k x _ := by
    simp only [parabolicGraph_def]
    have hle : parabolicCurvature k ≤ parabolicCurvature (k + 1) :=
      (parabolicCurvature_strictMono (Nat.lt_succ_self k)).le
    have hsq : 0 ≤ x ^ 2 := sq_nonneg x
    nlinarith

@[simp]
theorem parabolicFamily_ρ₀ {ρ₀ : ℝ} (hρ₀_pos : 0 < ρ₀) (hρ₀_le : ρ₀ ≤ 1) :
    (parabolicFamily hρ₀_pos hρ₀_le).ρ₀ = ρ₀ := by
  rw [parabolicFamily]

@[simp]
theorem parabolicFamily_M₂ {ρ₀ : ℝ} (hρ₀_pos : 0 < ρ₀) (hρ₀_le : ρ₀ ≤ 1) :
    (parabolicFamily hρ₀_pos hρ₀_le).M₂ = 1 := by
  rw [parabolicFamily]

@[simp]
theorem parabolicFamily_f {ρ₀ : ℝ} (hρ₀_pos : 0 < ρ₀) (hρ₀_le : ρ₀ ≤ 1) (k : ℕ) :
    (parabolicFamily hρ₀_pos hρ₀_le).f k = parabolicGraph k := by
  rw [parabolicFamily]

/-- Consecutive $C^2$ geometric variation bound `ε_k ≤ κ_{k+1} - κ_k` for `0 < ρ₀ ≤ 1`. -/
theorem geomVariation_parabolicFamily_le {ρ₀ : ℝ} (hρ₀_pos : 0 < ρ₀) (hρ₀_le : ρ₀ ≤ 1)
    (k : ℕ) :
    (parabolicFamily hρ₀_pos hρ₀_le).geomVariation k ≤
      parabolicCurvature (k + 1) - parabolicCurvature k := by
  rw [geomVariation_def, parabolicFamily_ρ₀]
  have hfn :
      (fun x ↦ (parabolicFamily hρ₀_pos hρ₀_le).f (k + 1) x -
        (parabolicFamily hρ₀_pos hρ₀_le).f k x) =
      fun x ↦ -((parabolicCurvature (k + 1) - parabolicCurvature k) / 2) * x ^ 2 := by
    funext x
    simp only [parabolicFamily_f, parabolicGraph_def]
    ring
  rw [hfn]
  refine (c2Norm_quadratic_le_of_le_one hρ₀_pos hρ₀_le _).trans_eq ?_
  exact abs_of_nonneg (sub_nonneg.mpr (parabolicCurvature_strictMono (Nat.lt_succ_self k)).le)

/-- Summability and `1 / 2` total bound for the consecutive $C^2$ geometric variation of the
nested parabolic family. -/
theorem summable_geomVariation_parabolicFamily {ρ₀ : ℝ} (hρ₀_pos : 0 < ρ₀) (hρ₀_le : ρ₀ ≤ 1) :
    Summable (parabolicFamily hρ₀_pos hρ₀_le).geomVariation ∧
      (∑' k, (parabolicFamily hρ₀_pos hρ₀_le).geomVariation k) ≤ 1 / 2 := by
  set G := parabolicFamily hρ₀_pos hρ₀_le
  set d : ℕ → ℝ := fun k ↦ parabolicCurvature (k + 1) - parabolicCurvature k
  have hsum_d : Summable d := hasSum_parabolicCurvature_diff.summable
  have hle : ∀ k, G.geomVariation k ≤ d k := geomVariation_parabolicFamily_le hρ₀_pos hρ₀_le
  have hsum_g : Summable G.geomVariation :=
    Summable.of_nonneg_of_le (geomVariation_nonneg G) hle hsum_d
  refine ⟨hsum_g, (hsum_g.tsum_le_tsum hle hsum_d).trans_eq ?_⟩
  exact hasSum_parabolicCurvature_diff.tsum_eq

/-! ### Exact transition for quadratic boundary germs -/

/-- Exact first-hit normal intersection parameter `λ` between consecutive centered quadratic
boundary graphs `-(a/2) x^2` and `-(b/2) x^2`. -/
noncomputable def quadNormalParam (a b x : ℝ) : ℝ :=
  (b - a) * x ^ 2 /
    (1 + a * b * x ^ 2 + Real.sqrt (1 + 2 * a * b * x ^ 2 + a ^ 3 * b * x ^ 4))

theorem quadNormalParam_def (a b x : ℝ) :
    quadNormalParam a b x =
      (b - a) * x ^ 2 /
        (1 + a * b * x ^ 2 + Real.sqrt (1 + 2 * a * b * x ^ 2 + a ^ 3 * b * x ^ 4)) := by
  rw [quadNormalParam]

/-- Nonnegativity of `quadNormalParam a b x` when `0 ≤ a ≤ b`. -/
theorem quadNormalParam_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (x : ℝ) :
    0 ≤ quadNormalParam a b x := by
  rw [quadNormalParam_def]
  have hb : 0 ≤ b := ha.trans hab
  have hsub : 0 ≤ b - a := sub_nonneg.mpr hab
  positivity

/-- Exact quadratic intersection equation satisfied by `quadNormalParam a b x`. -/
theorem quadNormalParam_satisfies_quadratic {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (x : ℝ) :
    b * a ^ 2 * x ^ 2 * (quadNormalParam a b x) ^ 2 -
      2 * (1 + a * b * x ^ 2) * quadNormalParam a b x + (b - a) * x ^ 2 = 0 := by
  set R : ℝ := 1 + 2 * a * b * x ^ 2 + a ^ 3 * b * x ^ 4
  set S : ℝ := Real.sqrt R
  set D : ℝ := 1 + a * b * x ^ 2 + S
  have hR_ge : 1 ≤ R := by
    dsimp only [R]
    have h1 : 0 ≤ 2 * a * b * x ^ 2 := by positivity
    have h2 : 0 ≤ a ^ 3 * b * x ^ 4 := by positivity
    linarith
  have hS_ge : 1 ≤ S := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hR_ge
  have hD_pos : 0 < D := by
    dsimp only [D]
    have h1 : 0 ≤ a * b * x ^ 2 := by positivity
    linarith
  have hS_sq : S ^ 2 = R := Real.sq_sqrt (by linarith)
  rw [quadNormalParam_def]
  change b * a ^ 2 * x ^ 2 * ((b - a) * x ^ 2 / D) ^ 2 -
    2 * (1 + a * b * x ^ 2) * ((b - a) * x ^ 2 / D) + (b - a) * x ^ 2 = 0
  field_simp [hD_pos.ne']
  dsimp only [D, R] at hS_sq ⊢
  linear_combination ((b - a) * x ^ 2) * hS_sq

/-- Exact identification of `normalParam` on `parabolicFamily` with `quadNormalParam` on
`[-G.r₀, G.r₀]`. -/
theorem normalParam_parabolicFamily_eq {ρ₀ : ℝ} (hρ₀_pos : 0 < ρ₀) (hρ₀_le : ρ₀ ≤ 1)
    (k : ℕ) {x : ℝ} (hx : |x| ≤ (parabolicFamily hρ₀_pos hρ₀_le).r₀) :
    (parabolicFamily hρ₀_pos hρ₀_le).normalParam k x =
      quadNormalParam (parabolicCurvature k) (parabolicCurvature (k + 1)) x := by
  set G := parabolicFamily hρ₀_pos hρ₀_le
  set a := parabolicCurvature k
  set b := parabolicCurvature (k + 1)
  set lam := quadNormalParam a b x
  have ha0 : 0 ≤ a := (parabolicCurvature_pos k).le
  have hb0 : 0 ≤ b := (parabolicCurvature_pos (k + 1)).le
  have hab : a ≤ b := (parabolicCurvature_strictMono (Nat.lt_succ_self k)).le
  have ha1 : a ≤ 1 := (parabolicCurvature_lt_one k).le
  have hb1 : b ≤ 1 := (parabolicCurvature_lt_one (k + 1)).le
  have hx_lt_one : |x| < 1 := lt_of_lt_of_le (hx.trans_lt G.r₀_lt) (by simpa [G] using hρ₀_le)
  have hx_sq_le : x ^ 2 ≤ 1 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg x]
  have hden_ge : 2 ≤ 1 + a * b * x ^ 2 + Real.sqrt (1 + 2 * a * b * x ^ 2 + a ^ 3 * b * x ^ 4) := by
    have h1 : 0 ≤ a * b * x ^ 2 := by positivity
    have h2 : 1 ≤ 1 + 2 * a * b * x ^ 2 + a ^ 3 * b * x ^ 4 := by
      have h3 : 0 ≤ 2 * a * b * x ^ 2 := by positivity
      have h4 : 0 ≤ a ^ 3 * b * x ^ 4 := by positivity
      linarith
    have hs : 1 ≤ Real.sqrt (1 + 2 * a * b * x ^ 2 + a ^ 3 * b * x ^ 4) :=
      Real.one_le_sqrt.mpr h2
    linarith
  have hlam_nonneg : 0 ≤ lam := quadNormalParam_nonneg ha0 hab x
  have hlam_le : lam ≤ 1 / 2 := by
    dsimp only [lam]
    rw [quadNormalParam_def, div_le_iff₀ (by linarith)]
    have hnum : (b - a) * x ^ 2 ≤ 1 := by nlinarith [sub_nonneg.mpr hab]
    linarith
  have hfac_mem : 0 ≤ 1 - a * lam ∧ 1 - a * lam ≤ 1 := by
    have h1 : 0 ≤ a * lam := mul_nonneg ha0 hlam_nonneg
    have h2 : a * lam ≤ 1 / 2 := by nlinarith
    exact ⟨by linarith, by linarith⟩
  have htarget_eq : x + lam * deriv (G.f k) x = x * (1 - a * lam) := by
    rw [parabolicFamily_f, deriv_parabolicGraph]
    dsimp only [a]
    ring
  have hmem : x + lam * deriv (G.f k) x ∈ Set.Ioo (-G.ρ₀) G.ρ₀ := by
    rw [htarget_eq]
    refine abs_lt.mp ?_
    have habs : |x * (1 - a * lam)| ≤ |x| := by
      rw [abs_mul, abs_of_nonneg hfac_mem.1]
      exact mul_le_of_le_one_right (abs_nonneg x) hfac_mem.2
    exact lt_of_le_of_lt (habs.trans hx) G.r₀_lt
  have heq : G.f k x - lam = G.f (k + 1) (x + lam * deriv (G.f k) x) := by
    rw [htarget_eq, parabolicFamily_f, parabolicFamily_f, parabolicGraph_def, parabolicGraph_def]
    dsimp only [a, b]
    have hquad := quadNormalParam_satisfies_quadratic ha0 hb0 x
    dsimp only [a, b, lam] at hquad ⊢
    linear_combination (1 / 2 : ℝ) * hquad
  exact (normalParam_unique G k hx hmem heq).symm

/-- Closed-form signed arclength `s_a(x) = (1/2)(x √(1 + a^2 x^2) + arsinh(a x) / a)` for the
parabola `-(a / 2) x^2`. -/
noncomputable def quadSignedArclength (a x : ℝ) : ℝ :=
  (1 / 2) * (x * Real.sqrt (1 + a ^ 2 * x ^ 2) + Real.arsinh (a * x) / a)

theorem quadSignedArclength_def (a x : ℝ) :
    quadSignedArclength a x =
      (1 / 2) * (x * Real.sqrt (1 + a ^ 2 * x ^ 2) + Real.arsinh (a * x) / a) := by
  rw [quadSignedArclength]

@[simp]
theorem quadSignedArclength_zero (a : ℝ) : quadSignedArclength a 0 = 0 := by
  simp [quadSignedArclength_def]

private lemma hasDerivAt_quadSignedArclength {a : ℝ} (ha : a ≠ 0) (u : ℝ) :
    HasDerivAt (quadSignedArclength a) (Real.sqrt (1 + a ^ 2 * u ^ 2)) u := by
  have hpos : 0 < 1 + a ^ 2 * u ^ 2 := by positivity
  have hS_pos : 0 < Real.sqrt (1 + a ^ 2 * u ^ 2) := Real.sqrt_pos.mpr hpos
  have hpoly : HasDerivAt (fun t : ℝ ↦ 1 + a ^ 2 * t ^ 2) (2 * a ^ 2 * u) u := by
    convert ((hasDerivAt_pow 2 u).const_mul (a ^ 2)).const_add 1 using 1
    ring
  have hsqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 + a ^ 2 * t ^ 2))
      ((2 * a ^ 2 * u) / (2 * Real.sqrt (1 + a ^ 2 * u ^ 2))) u :=
    (HasDerivAt.sqrt hpoly hpos.ne')
  have hprod : HasDerivAt (fun t : ℝ ↦ t * Real.sqrt (1 + a ^ 2 * t ^ 2))
      (1 * Real.sqrt (1 + a ^ 2 * u ^ 2) +
        u * ((2 * a ^ 2 * u) / (2 * Real.sqrt (1 + a ^ 2 * u ^ 2)))) u :=
    (hasDerivAt_id u).mul hsqrt
  have hars : HasDerivAt (fun t : ℝ ↦ Real.arsinh (a * t) / a)
      (((Real.sqrt (1 + (a * u) ^ 2))⁻¹ * (a * 1)) / a) u := by
    have hlin : HasDerivAt (fun t : ℝ ↦ a * t) (a * 1) u := (hasDerivAt_id u).const_mul a
    simpa [smul_eq_mul] using (hlin.arsinh).div_const a
  have htot := (hprod.add hars).const_mul (1 / 2 : ℝ)
  have htot' : HasDerivAt (quadSignedArclength a)
      ((1 / 2 : ℝ) *
        (1 * Real.sqrt (1 + a ^ 2 * u ^ 2) +
          u * ((2 * a ^ 2 * u) / (2 * Real.sqrt (1 + a ^ 2 * u ^ 2))) +
          ((Real.sqrt (1 + (a * u) ^ 2))⁻¹ * (a * 1)) / a)) u := by
    refine htot.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
    dsimp only [Pi.add_apply]
    exact (quadSignedArclength_def a t).symm
  convert htot' using 1
  have hmul : (a * u) ^ 2 = a ^ 2 * u ^ 2 := by ring
  have hsq : Real.sqrt (1 + a ^ 2 * u ^ 2) ^ 2 = 1 + a ^ 2 * u ^ 2 := Real.sq_sqrt hpos.le
  rw [hmul]
  field_simp [ha, hS_pos.ne']
  nlinarith

/-- Identification of `signedArclength` on a quadratic graph `-(a / 2) u^2` (`a ≠ 0`) with
`quadSignedArclength a x`. -/
theorem signedArclength_quadratic_eq {a : ℝ} (ha : a ≠ 0) (x : ℝ) :
    signedArclength (fun u ↦ -(a / 2) * u ^ 2) x = quadSignedArclength a x := by
  have hderiv : ∀ u : ℝ, deriv (fun t : ℝ ↦ -(a / 2) * t ^ 2) u = -(a * u) := by
    intro u
    have hd : HasDerivAt (fun t : ℝ ↦ -(a / 2) * t ^ 2) (-(a / 2) * (2 * u ^ (2 - 1))) u :=
      (hasDerivAt_pow 2 u).const_mul (-(a / 2))
    convert hd.deriv using 1
    ring
  rw [signedArclength_def]
  have hint_eq :
      (fun u : ℝ ↦ Real.sqrt (1 + deriv (fun t : ℝ ↦ -(a / 2) * t ^ 2) u ^ 2)) =
        fun u : ℝ ↦ Real.sqrt (1 + a ^ 2 * u ^ 2) := by
    funext u
    rw [hderiv u]
    ring_nf
  rw [hint_eq]
  have hcont : Continuous (fun u : ℝ ↦ Real.sqrt (1 + a ^ 2 * u ^ 2)) := by fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ ↦ hasDerivAt_quadSignedArclength ha u) (hcont.intervalIntegrable 0 x)
  simpa [quadSignedArclength_zero] using hftc

/-- Exact scalar transition formula in signed arclength coordinates for `parabolicFamily` on
`[-G.r₀, G.r₀]`. -/
theorem scalarTransition_parabolicFamily_eq {ρ₀ : ℝ} (hρ₀_pos : 0 < ρ₀) (hρ₀_le : ρ₀ ≤ 1)
    (k : ℕ) {x : ℝ} (hx : |x| ≤ (parabolicFamily hρ₀_pos hρ₀_le).r₀) :
    (parabolicFamily hρ₀_pos hρ₀_le).scalarTransition k
        (quadSignedArclength (parabolicCurvature k) x) =
      quadSignedArclength (parabolicCurvature (k + 1))
        (x * (1 - parabolicCurvature k *
          quadNormalParam (parabolicCurvature k) (parabolicCurvature (k + 1)) x)) := by
  set G := parabolicFamily hρ₀_pos hρ₀_le
  have hk_ne : parabolicCurvature k ≠ 0 := (parabolicCurvature_pos k).ne'
  have hk1_ne : parabolicCurvature (k + 1) ≠ 0 := (parabolicCurvature_pos (k + 1)).ne'
  have hs_k : signedArclength (G.f k) x = quadSignedArclength (parabolicCurvature k) x := by
    rw [parabolicFamily_f]
    have hfn : parabolicGraph k = fun u ↦ -(parabolicCurvature k / 2) * u ^ 2 :=
      funext (parabolicGraph_def k)
    rw [hfn]
    exact signedArclength_quadratic_eq hk_ne x
  have hX : G.normalTargetX k x =
      x * (1 - parabolicCurvature k *
        quadNormalParam (parabolicCurvature k) (parabolicCurvature (k + 1)) x) := by
    rw [normalTargetX_def, normalParam_parabolicFamily_eq hρ₀_pos hρ₀_le k hx,
      parabolicFamily_f, deriv_parabolicGraph]
    ring
  rw [← hs_k, scalarTransition_signedArclength G k hx, hX, parabolicFamily_f]
  have hfn1 : parabolicGraph (k + 1) = fun u ↦ -(parabolicCurvature (k + 1) / 2) * u ^ 2 :=
    funext (parabolicGraph_def (k + 1))
  rw [hfn1]
  exact signedArclength_quadratic_eq hk1_ne _

/-! ### Explicit cubic and quintic normal-form coefficients and exact series sum -/

/-- Explicit cubic coefficient `β_k` in the normal form of `G_k` for the nested parabolic family. -/
noncomputable def parabolicFamilyBeta (k : ℕ) : ℝ :=
  -(((k : ℝ) ^ 2 + 4 * (k : ℝ) + 2) / (6 * ((k : ℝ) + 2) ^ 2 * ((k : ℝ) + 3) ^ 2))

theorem parabolicFamilyBeta_def (k : ℕ) :
    parabolicFamilyBeta k =
      -(((k : ℝ) ^ 2 + 4 * (k : ℝ) + 2) / (6 * ((k : ℝ) + 2) ^ 2 * ((k : ℝ) + 3) ^ 2)) := by
  rw [parabolicFamilyBeta]

/-- Verification of `parabolicFamilyBeta k` against the general cubic tangency law
`(κ_{k+1} - κ_k)(κ_{k+1} - 2κ_k) / 6`. -/
theorem parabolicFamilyBeta_eq_cubic (k : ℕ) :
    (parabolicCurvature (k + 1) - parabolicCurvature k) *
        (parabolicCurvature (k + 1) - 2 * parabolicCurvature k) / 6 =
      parabolicFamilyBeta k := by
  rw [parabolicCurvature_def, parabolicCurvature_def, parabolicFamilyBeta_def]
  push_cast
  have h1 : (k : ℝ) + 2 ≠ 0 := by positivity
  have h2 : (k : ℝ) + 3 ≠ 0 := by positivity
  field_simp [h1, h2]
  ring

/-- Strict negativity `parabolicFamilyBeta k < 0` for all `k`. -/
theorem parabolicFamilyBeta_neg (k : ℕ) : parabolicFamilyBeta k < 0 := by
  rw [parabolicFamilyBeta_def]
  have hnum : 0 < (k : ℝ) ^ 2 + 4 * (k : ℝ) + 2 := by positivity
  have hden : 0 < 6 * ((k : ℝ) + 2) ^ 2 * ((k : ℝ) + 3) ^ 2 := by positivity
  exact neg_lt_zero.mpr (div_pos hnum hden)

/-- Quadratic decay bound `|β_k| ≤ 1 / (6 * (k + 3)^2)` for `parabolicFamilyBeta`. -/
theorem abs_parabolicFamilyBeta_le (k : ℕ) :
    |parabolicFamilyBeta k| ≤ 1 / (6 * ((k : ℝ) + 3) ^ 2) := by
  rw [abs_of_neg (parabolicFamilyBeta_neg k), parabolicFamilyBeta_def, neg_neg]
  have hden : 0 < 6 * ((k : ℝ) + 2) ^ 2 * ((k : ℝ) + 3) ^ 2 := by positivity
  have hden2 : 0 < 6 * ((k : ℝ) + 3) ^ 2 := by positivity
  rw [div_le_div_iff₀ hden hden2]
  have hsq : (k : ℝ) ^ 2 + 4 * (k : ℝ) + 2 ≤ ((k : ℝ) + 2) ^ 2 := by nlinarith
  nlinarith [show 0 ≤ 6 * ((k : ℝ) + 3) ^ 2 by positivity]

/-- Explicit quintic coefficient `γ_k` in the normal form of `G_k` for the nested parabolic
family. -/
noncomputable def parabolicFamilyGamma (k : ℕ) : ℝ :=
  (28 * (k : ℝ) ^ 6 + 336 * (k : ℝ) ^ 5 + 1568 * (k : ℝ) ^ 4 + 3584 * (k : ℝ) ^ 3 +
      4130 * (k : ℝ) ^ 2 + 2184 * (k : ℝ) + 375) /
    (120 * ((k : ℝ) + 2) ^ 4 * ((k : ℝ) + 3) ^ 4)

theorem parabolicFamilyGamma_def (k : ℕ) :
    parabolicFamilyGamma k =
      (28 * (k : ℝ) ^ 6 + 336 * (k : ℝ) ^ 5 + 1568 * (k : ℝ) ^ 4 + 3584 * (k : ℝ) ^ 3 +
          4130 * (k : ℝ) ^ 2 + 2184 * (k : ℝ) + 375) /
        (120 * ((k : ℝ) + 2) ^ 4 * ((k : ℝ) + 3) ^ 4) := by
  rw [parabolicFamilyGamma]

/-- Verification of `parabolicFamilyGamma k` against the parabolic-model quintic formula
`(κ_{k+1} - κ_k)(-3 κ_{k+1}^3 - 33 κ_k κ_{k+1}^2 + 47 κ_k^2 κ_{k+1} + 17 κ_k^3) / 120`. -/
theorem parabolicFamilyGamma_eq_quintic (k : ℕ) :
    (parabolicCurvature (k + 1) - parabolicCurvature k) *
        (-3 * (parabolicCurvature (k + 1)) ^ 3 -
          33 * parabolicCurvature k * (parabolicCurvature (k + 1)) ^ 2 +
          47 * (parabolicCurvature k) ^ 2 * parabolicCurvature (k + 1) +
          17 * (parabolicCurvature k) ^ 3) / 120 =
      parabolicFamilyGamma k := by
  rw [parabolicCurvature_def, parabolicCurvature_def, parabolicFamilyGamma_def]
  push_cast
  have h1 : (k : ℝ) + 2 ≠ 0 := by positivity
  have h2 : (k : ℝ) + 3 ≠ 0 := by positivity
  field_simp [h1, h2]
  ring

/-- Positivity `0 < parabolicFamilyGamma k` for all `k`. -/
theorem parabolicFamilyGamma_pos (k : ℕ) : 0 < parabolicFamilyGamma k := by
  rw [parabolicFamilyGamma_def]
  positivity

/-- Quadratic decay bound `parabolicFamilyGamma k ≤ 7 / (30 * (k + 3)^2)`. -/
theorem parabolicFamilyGamma_le (k : ℕ) :
    parabolicFamilyGamma k ≤ 7 / (30 * ((k : ℝ) + 3) ^ 2) := by
  rw [parabolicFamilyGamma_def]
  have hden1 : 0 < 120 * ((k : ℝ) + 2) ^ 4 * ((k : ℝ) + 3) ^ 4 := by positivity
  have hden2 : 0 < 30 * ((k : ℝ) + 3) ^ 2 := by positivity
  rw [div_le_div_iff₀ hden1 hden2]
  have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
  have hnum :
      28 * (k : ℝ) ^ 6 + 336 * (k : ℝ) ^ 5 + 1568 * (k : ℝ) ^ 4 + 3584 * (k : ℝ) ^ 3 +
          4130 * (k : ℝ) ^ 2 + 2184 * (k : ℝ) + 375 ≤
        28 * ((k : ℝ) + 2) ^ 6 := by
    have hdiff :
        28 * ((k : ℝ) + 2) ^ 6 -
          (28 * (k : ℝ) ^ 6 + 336 * (k : ℝ) ^ 5 + 1568 * (k : ℝ) ^ 4 + 3584 * (k : ℝ) ^ 3 +
            4130 * (k : ℝ) ^ 2 + 2184 * (k : ℝ) + 375) =
          112 * (k : ℝ) ^ 4 + 896 * (k : ℝ) ^ 3 + 2590 * (k : ℝ) ^ 2 + 3192 * (k : ℝ) + 1417 := by
      ring
    linarith [show 0 ≤ 112 * (k : ℝ) ^ 4 + 896 * (k : ℝ) ^ 3 + 2590 * (k : ℝ) ^ 2 +
      3192 * (k : ℝ) + 1417 by positivity]
  have hpow : ((k : ℝ) + 2) ^ 2 ≤ ((k : ℝ) + 3) ^ 2 := by nlinarith
  have hprod :
      28 * ((k : ℝ) + 2) ^ 6 * (30 * ((k : ℝ) + 3) ^ 2) ≤
        7 * (120 * ((k : ℝ) + 2) ^ 4 * ((k : ℝ) + 3) ^ 4) := by
    have hfac :
        7 * (120 * ((k : ℝ) + 2) ^ 4 * ((k : ℝ) + 3) ^ 4) -
          28 * ((k : ℝ) + 2) ^ 6 * (30 * ((k : ℝ) + 3) ^ 2) =
          840 * ((k : ℝ) + 2) ^ 4 * ((k : ℝ) + 3) ^ 2 *
            (((k : ℝ) + 3) ^ 2 - ((k : ℝ) + 2) ^ 2) := by
      ring
    have hpos_fac :
        0 ≤ 840 * ((k : ℝ) + 2) ^ 4 * ((k : ℝ) + 3) ^ 2 *
          (((k : ℝ) + 3) ^ 2 - ((k : ℝ) + 2) ^ 2) := by
      exact mul_nonneg (by positivity) (sub_nonneg.mpr hpow)
    linarith
  nlinarith

private lemma quadNormalParam_expansion {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb1 : b ≤ 1) :
    ∃ C ≥ 0, ∀ x : ℝ, |x| ≤ 1 →
      |quadNormalParam a b x - ((b - a) / 2 * x ^ 2 - a * b * (b - a) / 2 * x ^ 4)| ≤
        C * |x| ^ 6 := by
  have hb : 0 ≤ b := ha.trans hab
  have ha1 : a ≤ 1 := hab.trans hb1
  let C : ℝ := (b - a) / 4 * (2 * a ^ 2 * b ^ 2 + (a ^ 2 * b * (b - a) / 2) * (1 + a * b))
  refine ⟨C, by have : 0 ≤ b - a := sub_nonneg.mpr hab; positivity, fun x hx ↦ ?_⟩
  set R : ℝ := 1 + 2 * a * b * x ^ 2 + a ^ 3 * b * x ^ 4
  set S : ℝ := Real.sqrt R
  set D : ℝ := 1 + a * b * x ^ 2 + S
  have hx2 : x ^ 2 ≤ 1 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg x]
  have hR_ge : 1 ≤ R := by
    dsimp only [R]
    have h1 : 0 ≤ 2 * a * b * x ^ 2 := by positivity
    have h2 : 0 ≤ a ^ 3 * b * x ^ 4 := by positivity
    linarith
  have hS_ge : 1 ≤ S := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hR_ge
  have hD_ge : 2 ≤ D := by
    dsimp only [D]
    have h1 : 0 ≤ a * b * x ^ 2 := by positivity
    linarith
  have hS_sq : S ^ 2 = R := Real.sq_sqrt (by linarith)
  have hSum_ge : 2 ≤ S + (1 + a * b * x ^ 2) := by
    have h1 : 0 ≤ a * b * x ^ 2 := by positivity
    linarith
  let E : ℝ := S - (1 + a * b * x ^ 2)
  have hE_eq : E = -(a ^ 2 * b * (b - a) * x ^ 4) / (S + (1 + a * b * x ^ 2)) := by
    rw [eq_div_iff (by linarith)]
    dsimp only [E, R] at hS_sq ⊢
    linear_combination hS_sq
  have hE_abs : |E| ≤ (a ^ 2 * b * (b - a) / 2) * x ^ 4 := by
    rw [hE_eq, abs_div, abs_neg, abs_of_pos (by linarith : 0 < S + (1 + a * b * x ^ 2)),
      abs_of_nonneg (by have : 0 ≤ b - a := sub_nonneg.mpr hab; positivity)]
    have hmul : (a ^ 2 * b * (b - a) * x ^ 4) / (S + (1 + a * b * x ^ 2)) ≤
        (a ^ 2 * b * (b - a) * x ^ 4) / 2 :=
      div_le_div_of_nonneg_left (by have : 0 ≤ b - a := sub_nonneg.mpr hab; positivity)
        (by norm_num) hSum_ge
    linarith [show (a ^ 2 * b * (b - a) * x ^ 4) / 2 =
      (a ^ 2 * b * (b - a) / 2) * x ^ 4 by ring]
  have hdiff_id :
      quadNormalParam a b x - ((b - a) / 2 * x ^ 2 - a * b * (b - a) / 2 * x ^ 4) =
        ((b - a) * x ^ 2 / (2 * D)) *
          (2 * a ^ 2 * b ^ 2 * x ^ 4 - E * (1 - a * b * x ^ 2)) := by
    rw [quadNormalParam_def]
    change (b - a) * x ^ 2 / D - ((b - a) / 2 * x ^ 2 - a * b * (b - a) / 2 * x ^ 4) =
      ((b - a) * x ^ 2 / (2 * D)) *
        (2 * a ^ 2 * b ^ 2 * x ^ 4 - (S - (1 + a * b * x ^ 2)) * (1 - a * b * x ^ 2))
    field_simp [show D ≠ 0 by linarith]
    dsimp only [D]
    ring
  have hfac_abs : |1 - a * b * x ^ 2| ≤ 1 + a * b := by
    have h1 : 0 ≤ a * b * x ^ 2 := by positivity
    have h2 : a * b * x ^ 2 ≤ a * b := mul_le_of_le_one_right (by positivity) hx2
    rw [abs_le]
    constructor <;> linarith [show 0 ≤ a * b by positivity]
  have hinner_abs :
      |2 * a ^ 2 * b ^ 2 * x ^ 4 - E * (1 - a * b * x ^ 2)| ≤
        (2 * a ^ 2 * b ^ 2 + (a ^ 2 * b * (b - a) / 2) * (1 + a * b)) * x ^ 4 := by
    have htri := abs_sub_le (2 * a ^ 2 * b ^ 2 * x ^ 4) 0 (E * (1 - a * b * x ^ 2))
    rw [sub_zero, zero_sub, abs_neg] at htri
    have h1 : |2 * a ^ 2 * b ^ 2 * x ^ 4| = 2 * a ^ 2 * b ^ 2 * x ^ 4 :=
      abs_of_nonneg (by positivity)
    have h2 : |E * (1 - a * b * x ^ 2)| ≤ ((a ^ 2 * b * (b - a) / 2) * (1 + a * b)) * x ^ 4 := by
      rw [abs_mul]
      calc |E| * |1 - a * b * x ^ 2|
          ≤ ((a ^ 2 * b * (b - a) / 2) * x ^ 4) * (1 + a * b) :=
            mul_le_mul hE_abs hfac_abs (abs_nonneg _)
              (by have : 0 ≤ b - a := sub_nonneg.mpr hab; positivity)
        _ = ((a ^ 2 * b * (b - a) / 2) * (1 + a * b)) * x ^ 4 := by ring
    linarith
  have hpre_abs : |(b - a) * x ^ 2 / (2 * D)| ≤ (b - a) / 4 * x ^ 2 := by
    have hnum : 0 ≤ (b - a) * x ^ 2 := by have : 0 ≤ b - a := sub_nonneg.mpr hab; positivity
    rw [abs_of_nonneg (div_nonneg hnum (by linarith))]
    have hdiv := div_le_div_of_nonneg_left hnum (by norm_num : (0 : ℝ) < 4)
      (by linarith : (4 : ℝ) ≤ 2 * D)
    linarith [show (b - a) * x ^ 2 / 4 = (b - a) / 4 * x ^ 2 by ring]
  rw [hdiff_id, abs_mul]
  calc |(b - a) * x ^ 2 / (2 * D)| * |2 * a ^ 2 * b ^ 2 * x ^ 4 - E * (1 - a * b * x ^ 2)|
      ≤ ((b - a) / 4 * x ^ 2) *
          ((2 * a ^ 2 * b ^ 2 + (a ^ 2 * b * (b - a) / 2) * (1 + a * b)) * x ^ 4) :=
        mul_le_mul hpre_abs hinner_abs (abs_nonneg _)
          (by have : 0 ≤ b - a := sub_nonneg.mpr hab; positivity)
    _ = C * |x| ^ 6 := by
        rw [← sq_abs x,
          show x ^ 4 = |x| ^ 4 by rw [show x ^ 4 = (x ^ 2) ^ 2 by ring, ← sq_abs x]; ring]
        dsimp only [C]
        ring

private lemma quadSignedArclength_expansion {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) :
    ∀ y : ℝ, |y| ≤ 1 →
      |quadSignedArclength c y - (y + c ^ 2 / 6 * y ^ 3 - c ^ 4 / 40 * y ^ 5)| ≤ |y| ^ 7 := by
  intro y hy
  set poly : ℝ → ℝ := fun u ↦ 1 + c ^ 2 / 2 * u ^ 2 - c ^ 4 / 8 * u ^ 4
  set P : ℝ → ℝ := fun t ↦ t + c ^ 2 / 6 * t ^ 3 - c ^ 4 / 40 * t ^ 5
  have hP0 : P 0 = 0 := by simp [P]
  have hP_deriv : ∀ u : ℝ, HasDerivAt P (poly u) u := fun u ↦ by
    have h1 := hasDerivAt_id u
    have h3 : HasDerivAt (fun t : ℝ ↦ c ^ 2 / 6 * t ^ 3) (c ^ 2 / 2 * u ^ 2) u := by
      convert (hasDerivAt_pow 3 u).const_mul (c ^ 2 / 6) using 1
      ring
    have h5 : HasDerivAt (fun t : ℝ ↦ c ^ 4 / 40 * t ^ 5) (c ^ 4 / 8 * u ^ 4) u := by
      convert (hasDerivAt_pow 5 u).const_mul (c ^ 4 / 40) using 1
      ring
    exact (h1.add h3).sub h5
  have hint_P : ∫ u in (0 : ℝ)..y, poly u = P y := by
    have hcont : Continuous poly := by fun_prop
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hP_deriv u)
      (hcont.intervalIntegrable 0 y)
    simpa [hP0] using hftc
  have hpt : ∀ u : ℝ, |u| ≤ 1 → |Real.sqrt (1 + c ^ 2 * u ^ 2) - poly u| ≤ u ^ 6 := by
    intro u hu
    have hu2 : u ^ 2 ≤ 1 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg u]
    have ht0 : 0 ≤ c ^ 2 * u ^ 2 := by positivity
    have ht1 : c ^ 2 * u ^ 2 ≤ 1 := by
      have hc2 : c ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg u]
    have hpoly_ge : 1 ≤ poly u := by
      dsimp only [poly]
      have hsq : c ^ 4 * u ^ 4 ≤ c ^ 2 * u ^ 2 := by
        have hmul : (c ^ 2 * u ^ 2) ^ 2 ≤ c ^ 2 * u ^ 2 := by nlinarith
        linarith [show (c ^ 2 * u ^ 2) ^ 2 = c ^ 4 * u ^ 4 by ring]
      linarith
    have hS_ge : 1 ≤ Real.sqrt (1 + c ^ 2 * u ^ 2) :=
      Real.one_le_sqrt.mpr (by linarith)
    have hS_sq : Real.sqrt (1 + c ^ 2 * u ^ 2) ^ 2 = 1 + c ^ 2 * u ^ 2 :=
      Real.sq_sqrt (by linarith)
    have hdiff_id :
        Real.sqrt (1 + c ^ 2 * u ^ 2) - poly u =
          ((c ^ 2 * u ^ 2) ^ 3 / 8 - (c ^ 2 * u ^ 2) ^ 4 / 64) /
            (Real.sqrt (1 + c ^ 2 * u ^ 2) + poly u) := by
      rw [eq_div_iff (by linarith)]
      dsimp only [poly] at hS_sq ⊢
      linear_combination hS_sq
    rw [hdiff_id, abs_div, abs_of_pos (by linarith : 0 < Real.sqrt (1 + c ^ 2 * u ^ 2) + poly u)]
    have hnum_nonneg : 0 ≤ (c ^ 2 * u ^ 2) ^ 3 / 8 - (c ^ 2 * u ^ 2) ^ 4 / 64 := by
      have h4 : (c ^ 2 * u ^ 2) ^ 4 ≤ (c ^ 2 * u ^ 2) ^ 3 := by
        calc (c ^ 2 * u ^ 2) ^ 4 = (c ^ 2 * u ^ 2) ^ 3 * (c ^ 2 * u ^ 2) := by ring
          _ ≤ (c ^ 2 * u ^ 2) ^ 3 * 1 := mul_le_mul_of_nonneg_left ht1 (by positivity)
          _ = (c ^ 2 * u ^ 2) ^ 3 := mul_one _
      nlinarith [pow_nonneg ht0 3]
    rw [abs_of_nonneg hnum_nonneg]
    have hden : 2 ≤ Real.sqrt (1 + c ^ 2 * u ^ 2) + poly u := by linarith
    have hc6 : c ^ 6 ≤ 1 := pow_le_one₀ hc0.le hc1
    calc ((c ^ 2 * u ^ 2) ^ 3 / 8 - (c ^ 2 * u ^ 2) ^ 4 / 64) /
          (Real.sqrt (1 + c ^ 2 * u ^ 2) + poly u)
        ≤ ((c ^ 2 * u ^ 2) ^ 3 / 8) / 2 :=
          div_le_div₀ (by positivity)
            (by linarith [show 0 ≤ (c ^ 2 * u ^ 2) ^ 4 / 64 by positivity])
            (by norm_num) hden
      _ = c ^ 6 * u ^ 6 / 16 := by ring
      _ ≤ 1 * u ^ 6 / 16 := by nlinarith [pow_nonneg (sq_nonneg u) 3]
      _ ≤ u ^ 6 := by nlinarith [pow_nonneg (sq_nonneg u) 3]
  rw [← signedArclength_quadratic_eq hc0.ne' y, signedArclength_def]
  have hderiv : ∀ t : ℝ, deriv (fun u : ℝ ↦ -(c / 2) * u ^ 2) t = -(c * t) := fun t ↦ by
    have hd : HasDerivAt (fun u : ℝ ↦ -(c / 2) * u ^ 2) (-(c / 2) * (2 * t ^ (2 - 1))) t :=
      (hasDerivAt_pow 2 t).const_mul (-(c / 2))
    convert hd.deriv using 1
    ring
  have hfn_eq : (fun u : ℝ ↦ Real.sqrt (1 + deriv (fun t : ℝ ↦ -(c / 2) * t ^ 2) u ^ 2)) =
      fun u : ℝ ↦ Real.sqrt (1 + c ^ 2 * u ^ 2) := by
    funext u
    rw [hderiv u]
    ring_nf
  rw [hfn_eq]
  have hint1 : IntervalIntegrable (fun u : ℝ ↦ Real.sqrt (1 + c ^ 2 * u ^ 2))
      MeasureTheory.volume 0 y :=
    (Continuous.sqrt (by fun_prop)).intervalIntegrable 0 y
  have hint2 : IntervalIntegrable poly MeasureTheory.volume 0 y :=
    (by fun_prop : Continuous poly).intervalIntegrable 0 y
  have hint_sub : (∫ u in (0 : ℝ)..y, Real.sqrt (1 + c ^ 2 * u ^ 2)) - P y =
      ∫ u in (0 : ℝ)..y, (Real.sqrt (1 + c ^ 2 * u ^ 2) - poly u) := by
    rw [← hint_P, ← intervalIntegral.integral_sub hint1 hint2]
  rw [hint_sub]
  set d : ℝ → ℝ := fun u ↦ Real.sqrt (1 + c ^ 2 * u ^ 2) - poly u
  have hint_d : IntervalIntegrable (fun u ↦ |d u|) MeasureTheory.volume 0 y :=
    (hint1.sub hint2).norm
  have hint_6 : IntervalIntegrable (fun u : ℝ ↦ u ^ 6) MeasureTheory.volume 0 y :=
    (continuous_pow 6).intervalIntegrable 0 y
  have hmem_abs : ∀ u ∈ Set.uIcc 0 y, |u| ≤ 1 := fun u hu ↦ by
    rcases le_total 0 y with hy0 | hy0
    · rw [Set.uIcc_of_le hy0, Set.mem_Icc] at hu
      rw [abs_of_nonneg hu.1]
      exact hu.2.trans ((le_abs_self y).trans hy)
    · rw [Set.uIcc_of_ge hy0, Set.mem_Icc] at hu
      rw [abs_of_nonpos hu.2]
      have hy_neg : -y ≤ 1 := by rwa [← abs_of_nonpos hy0]
      linarith [hu.1]
  have hbound : |∫ u in (0 : ℝ)..y, d u| ≤ |∫ u in (0 : ℝ)..y, u ^ 6| := by
    rcases le_total 0 y with hy0 | hy0
    · have h1 := intervalIntegral.abs_integral_le_integral_abs
        (f := d) (μ := MeasureTheory.volume) hy0
      have h2 := intervalIntegral.integral_mono_on hy0 hint_d hint_6 fun u hu ↦
        hpt u (hmem_abs u (by rw [Set.uIcc_of_le hy0]; exact hu))
      have h3 : 0 ≤ ∫ u in (0 : ℝ)..y, u ^ 6 :=
        intervalIntegral.integral_nonneg hy0
          fun u _ ↦ (pow_nonneg (sq_nonneg u) 3).trans_eq (by ring)
      rw [abs_of_nonneg h3]
      exact h1.trans h2
    · rw [intervalIntegral.integral_symm y 0, abs_neg,
        intervalIntegral.integral_symm y 0, abs_neg]
      have h1 := intervalIntegral.abs_integral_le_integral_abs
        (f := d) (μ := MeasureTheory.volume) hy0
      have h2 := intervalIntegral.integral_mono_on hy0 hint_d.symm hint_6.symm fun u hu ↦
        hpt u (hmem_abs u (by rw [Set.uIcc_of_ge hy0]; exact hu))
      have h3 : 0 ≤ ∫ u in y..(0 : ℝ), u ^ 6 :=
        intervalIntegral.integral_nonneg hy0
          fun u _ ↦ (pow_nonneg (sq_nonneg u) 3).trans_eq (by ring)
      rw [abs_of_nonneg h3]
      exact h1.trans h2
  have hcalc : ∫ u in (0 : ℝ)..y, u ^ 6 = y ^ 7 / 7 := by
    rw [integral_pow]
    ring
  rw [hcalc, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 7), abs_pow] at hbound
  exact hbound.trans (div_le_self (pow_nonneg (abs_nonneg y) 7) (by norm_num))

private lemma isBigO_pow_le_at_zero {m n : ℕ} (hmn : m ≤ n) :
    (fun x : ℝ ↦ x ^ n) =O[𝓝 0] (fun x : ℝ ↦ x ^ m) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with x hx
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow, one_mul]
  exact pow_le_pow_of_le_one (abs_nonneg x) hx.le hmn

private lemma isBigO_quadNormalParam {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    (fun x ↦ quadNormalParam a b x - ((b - a) / 2 * x ^ 2 - a * b * (b - a) / 2 * x ^ 4))
      =O[𝓝 0] (fun x ↦ x ^ 6) := by
  obtain ⟨C, -, hC⟩ := quadNormalParam_expansion ha hab hb1
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with x hx
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
  exact hC x hx.le

private lemma isBigO_quadSignedArclength {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) :
    (fun y ↦ quadSignedArclength c y - (y + c ^ 2 / 6 * y ^ 3 - c ^ 4 / 40 * y ^ 5))
      =O[𝓝 0] (fun y ↦ y ^ 7) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with y hy
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hy
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, one_mul]
  exact quadSignedArclength_expansion hc0 hc1 y hy.le

private lemma isBigO_cube_sub_of_sub {f g : ℝ → ℝ} {k : ℕ}
    (hdiff : (fun x ↦ f x - g x) =O[𝓝 0] (fun x ↦ x ^ k))
    (hf : f =O[𝓝 0] (fun x : ℝ ↦ x)) (hg : g =O[𝓝 0] (fun x : ℝ ↦ x)) :
    (fun x ↦ f x ^ 3 - g x ^ 3) =O[𝓝 0] (fun x ↦ x ^ (k + 2)) := by
  have hquad : (fun x ↦ f x ^ 2 + f x * g x + g x ^ 2) =O[𝓝 0] (fun x : ℝ ↦ x ^ 2) :=
    ((hf.pow 2).add (by simpa [sq] using hf.mul hg)).add (hg.pow 2)
  have hmul := hdiff.mul hquad
  refine hmul.congr' (Eventually.of_forall fun x ↦ by dsimp only; ring)
    (Eventually.of_forall fun x ↦ by dsimp only; ring)

private lemma isBigO_pow5_sub_of_sub {f g : ℝ → ℝ} {k : ℕ}
    (hdiff : (fun x ↦ f x - g x) =O[𝓝 0] (fun x ↦ x ^ k))
    (hf : f =O[𝓝 0] (fun x : ℝ ↦ x)) (hg : g =O[𝓝 0] (fun x : ℝ ↦ x)) :
    (fun x ↦ f x ^ 5 - g x ^ 5) =O[𝓝 0] (fun x ↦ x ^ (k + 4)) := by
  have hq :
      (fun x ↦ f x ^ 4 + f x ^ 3 * g x + f x ^ 2 * g x ^ 2 + f x * g x ^ 3 + g x ^ 4)
        =O[𝓝 0] (fun x : ℝ ↦ x ^ 4) := by
    have h40 := hf.pow 4
    have h31 : (fun x ↦ f x ^ 3 * g x) =O[𝓝 0] (fun x ↦ x ^ 4) := by
      simpa [show ∀ x : ℝ, x ^ 3 * x = x ^ 4 by intro x; ring] using (hf.pow 3).mul hg
    have h22 : (fun x ↦ f x ^ 2 * g x ^ 2) =O[𝓝 0] (fun x ↦ x ^ 4) := by
      simpa [show ∀ x : ℝ, x ^ 2 * x ^ 2 = x ^ 4 by intro x; ring] using (hf.pow 2).mul (hg.pow 2)
    have h13 : (fun x ↦ f x * g x ^ 3) =O[𝓝 0] (fun x ↦ x ^ 4) := by
      simpa [show ∀ x : ℝ, x * x ^ 3 = x ^ 4 by intro x; ring] using hf.mul (hg.pow 3)
    exact (((h40.add h31).add h22).add h13).add (hg.pow 4)
  have hmul := hdiff.mul hq
  refine hmul.congr' (Eventually.of_forall fun x ↦ by dsimp only; ring)
    (Eventually.of_forall fun x ↦ by dsimp only; ring)

private lemma isBigO_linear_pow {c : ℝ} {n : ℕ} (hn : 1 ≤ n) :
    (fun x : ℝ ↦ c * x ^ n) =O[𝓝 0] (fun x : ℝ ↦ x) := by
  simpa using (isBigO_pow_le_at_zero hn).const_mul_left c

/-- Normal form `G_k(s) = s + β_k s^3 + γ_k s^5 + O(s^7)` near `0` for `parabolicFamily`. -/
theorem scalarTransition_parabolicFamily_normalForm {ρ₀ : ℝ} (hρ₀_pos : 0 < ρ₀) (hρ₀_le : ρ₀ ≤ 1)
    (k : ℕ) :
    (fun s ↦ (parabolicFamily hρ₀_pos hρ₀_le).scalarTransition k s -
        (s + parabolicFamilyBeta k * s ^ 3 + parabolicFamilyGamma k * s ^ 5))
      =O[𝓝 0] (fun s ↦ s ^ 7) := by
  set G := parabolicFamily hρ₀_pos hρ₀_le
  set a := parabolicCurvature k
  set b := parabolicCurvature (k + 1)
  set beta := parabolicFamilyBeta k
  set gamma := parabolicFamilyGamma k
  have ha0 : 0 < a := parabolicCurvature_pos k
  have hb0 : 0 < b := parabolicCurvature_pos (k + 1)
  have hab : a ≤ b := (parabolicCurvature_strictMono (Nat.lt_succ_self k)).le
  have ha1 : a ≤ 1 := (parabolicCurvature_lt_one k).le
  have hb1 : b ≤ 1 := (parabolicCurvature_lt_one (k + 1)).le
  let lam0 : ℝ → ℝ := fun x ↦ (b - a) / 2 * x ^ 2 - a * b * (b - a) / 2 * x ^ 4
  let X : ℝ → ℝ := fun x ↦ x * (1 - a * quadNormalParam a b x)
  let X0 : ℝ → ℝ := fun x ↦ x - a * (b - a) / 2 * x ^ 3 + a ^ 2 * b * (b - a) / 2 * x ^ 5
  have hlam : (fun x ↦ quadNormalParam a b x - lam0 x) =O[𝓝 0] (fun x ↦ x ^ 6) :=
    isBigO_quadNormalParam ha0.le hab hb1
  have hX_err : (fun x ↦ X x - X0 x) =O[𝓝 0] (fun x ↦ x ^ 7) := by
    have hx_id : (fun x : ℝ ↦ -a * x) =O[𝓝 0] (fun x : ℝ ↦ x) :=
      (Asymptotics.isBigO_refl (fun x : ℝ ↦ x) (𝓝 0)).const_mul_left (-a)
    have hmul := hx_id.mul hlam
    refine hmul.congr' (Eventually.of_forall fun x ↦ by dsimp only [X, X0, lam0]; ring)
      (Eventually.of_forall fun x ↦ by dsimp only; ring)
  have hX0_id : X0 =O[𝓝 0] (fun x ↦ x) := by
    have h1 := (Asymptotics.isBigO_refl (fun x : ℝ ↦ x) (𝓝 0)).sub
      (isBigO_linear_pow (c := a * (b - a) / 2) (n := 3) (by omega))
    exact (h1.add (isBigO_linear_pow (c := a ^ 2 * b * (b - a) / 2) (n := 5) (by omega))).congr'
      (Eventually.of_forall fun x ↦ by dsimp only [X0]) EventuallyEq.rfl
  have hX_id : X =O[𝓝 0] (fun x ↦ x) := by
    have h1 : (fun x ↦ X x - X0 x) =O[𝓝 0] (fun x ↦ x) := by
      simpa using hX_err.trans (isBigO_pow_le_at_zero (m := 1) (n := 7) (by omega))
    have hadd : (fun x ↦ (X x - X0 x) + X0 x) =O[𝓝 0] (fun x ↦ x) := h1.add hX0_id
    exact hadd.congr' (Eventually.of_forall fun x ↦ by ring) EventuallyEq.rfl
  have hX_tend : Tendsto X (𝓝 0) (𝓝 0) := by
    have ho : X =o[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) :=
      hX_id.trans_isLittleO (by
        rw [Asymptotics.isLittleO_one_iff]
        exact continuous_id.continuousAt.tendsto)
    exact (Asymptotics.isLittleO_one_iff ℝ).mp ho
  let sb0 : ℝ → ℝ := fun y ↦ y + b ^ 2 / 6 * y ^ 3 - b ^ 4 / 40 * y ^ 5
  have hsb_comp : (fun x ↦ quadSignedArclength b (X x) - sb0 (X x)) =O[𝓝 0] (fun x ↦ x ^ 7) :=
    ((isBigO_quadSignedArclength hb0 hb1).comp_tendsto hX_tend).trans (hX_id.pow 7)
  have hsb_lip : (fun x ↦ sb0 (X x) - sb0 (X0 x)) =O[𝓝 0] (fun x ↦ x ^ 7) := by
    have h3 := (isBigO_cube_sub_of_sub hX_err hX_id hX0_id).trans
      (isBigO_pow_le_at_zero (m := 7) (n := 9) (by omega))
    have h5 := (isBigO_pow5_sub_of_sub hX_err hX_id hX0_id).trans
      (isBigO_pow_le_at_zero (m := 7) (n := 11) (by omega))
    have hcomb := (hX_err.add (h3.const_mul_left (b ^ 2 / 6))).sub (h5.const_mul_left (b ^ 4 / 40))
    exact hcomb.congr' (Eventually.of_forall fun x ↦ by dsimp only [sb0]; ring) EventuallyEq.rfl
  have hX0_3 :
      (fun x ↦ X0 x ^ 3 - (x ^ 3 - 3 * a * (b - a) / 2 * x ^ 5)) =O[𝓝 0] (fun x ↦ x ^ 7) := by
    have hX0_err5 : (fun x ↦ X0 x - (x - a * (b - a) / 2 * x ^ 3)) =O[𝓝 0] (fun x ↦ x ^ 5) :=
      ((isBigO_pow_le_at_zero (m := 5) (n := 5) le_rfl).const_mul_left
        (a ^ 2 * b * (b - a) / 2)).congr'
        (Eventually.of_forall fun x ↦ by dsimp only [X0]; ring) EventuallyEq.rfl
    have hlin3_id : (fun x : ℝ ↦ x - a * (b - a) / 2 * x ^ 3) =O[𝓝 0] (fun x : ℝ ↦ x) :=
      (Asymptotics.isBigO_refl (fun x : ℝ ↦ x) (𝓝 0)).sub
        (isBigO_linear_pow (c := a * (b - a) / 2) (n := 3) (by omega))
    have hcube_a := isBigO_cube_sub_of_sub hX0_err5 hX0_id hlin3_id
    have hcube_b :
        (fun x : ℝ ↦ (x - a * (b - a) / 2 * x ^ 3) ^ 3 - (x ^ 3 - 3 * a * (b - a) / 2 * x ^ 5))
          =O[𝓝 0] (fun x ↦ x ^ 7) := by
      have h7 := (isBigO_pow_le_at_zero (m := 7) (n := 7) le_rfl).const_mul_left
        (3 * (a * (b - a) / 2) ^ 2)
      have h9 := (isBigO_pow_le_at_zero (m := 7) (n := 9) (by omega)).const_mul_left
        (-(a * (b - a) / 2) ^ 3)
      exact (h7.add h9).congr' (Eventually.of_forall fun x ↦ by dsimp only; ring) EventuallyEq.rfl
    exact (hcube_a.add hcube_b).congr'
      (Eventually.of_forall fun x ↦ by dsimp only; ring) EventuallyEq.rfl
  have hX0_5 : (fun x ↦ X0 x ^ 5 - x ^ 5) =O[𝓝 0] (fun x ↦ x ^ 7) := by
    have hX0_err3 : (fun x ↦ X0 x - x) =O[𝓝 0] (fun x ↦ x ^ 3) := by
      have h3 := (isBigO_pow_le_at_zero (m := 3) (n := 3) le_rfl).const_mul_left
        (-(a * (b - a) / 2))
      have h5 := (isBigO_pow_le_at_zero (m := 3) (n := 5) (by omega)).const_mul_left
        (a ^ 2 * b * (b - a) / 2)
      exact (h3.add h5).congr'
        (Eventually.of_forall fun x ↦ by dsimp only [X0]; ring) EventuallyEq.rfl
    exact isBigO_pow5_sub_of_sub hX0_err3 hX0_id (Asymptotics.isBigO_refl _ _)
  let rhsPoly : ℝ → ℝ := fun x ↦
    x + (b ^ 2 / 6 - a * (b - a) / 2) * x ^ 3 +
      (a ^ 2 * b * (b - a) / 2 - a * b ^ 2 * (b - a) / 4 - b ^ 4 / 40) * x ^ 5
  have hsb0_poly : (fun x ↦ sb0 (X0 x) - rhsPoly x) =O[𝓝 0] (fun x ↦ x ^ 7) := by
    have hlin : (fun x ↦ X0 x - (x - a * (b - a) / 2 * x ^ 3 + a ^ 2 * b * (b - a) / 2 * x ^ 5))
        =O[𝓝 0] (fun x ↦ x ^ 7) := by
      simpa [X0] using (Asymptotics.isBigO_zero (fun x : ℝ ↦ x ^ 7) (𝓝 0))
    have hcomb :=
      (hlin.add (hX0_3.const_mul_left (b ^ 2 / 6))).sub (hX0_5.const_mul_left (b ^ 4 / 40))
    refine hcomb.congr' (Eventually.of_forall fun x ↦ by dsimp only [sb0, X0, rhsPoly]; ring)
      EventuallyEq.rfl
  have hrhs_x : (fun x ↦ quadSignedArclength b (X x) - rhsPoly x) =O[𝓝 0] (fun x ↦ x ^ 7) :=
    ((hsb_comp.add hsb_lip).add hsb0_poly).congr'
      (Eventually.of_forall fun x ↦ by dsimp only; ring) EventuallyEq.rfl
  set sa := quadSignedArclength a
  let sa0 : ℝ → ℝ := fun x ↦ x + a ^ 2 / 6 * x ^ 3 - a ^ 4 / 40 * x ^ 5
  have hsa_err : (fun x ↦ sa x - sa0 x) =O[𝓝 0] (fun x ↦ x ^ 7) :=
    isBigO_quadSignedArclength ha0 ha1
  have hsa0_id : sa0 =O[𝓝 0] (fun x ↦ x) := by
    have h1 := (Asymptotics.isBigO_refl (fun x : ℝ ↦ x) (𝓝 0)).add
      (isBigO_linear_pow (c := a ^ 2 / 6) (n := 3) (by omega))
    exact (h1.sub (isBigO_linear_pow (c := a ^ 4 / 40) (n := 5) (by omega))).congr'
      (Eventually.of_forall fun x ↦ by dsimp only [sa0]) EventuallyEq.rfl
  have hsa_id : sa =O[𝓝 0] (fun x ↦ x) := by
    have h1 : (fun x ↦ sa x - sa0 x) =O[𝓝 0] (fun x ↦ x) := by
      simpa using hsa_err.trans (isBigO_pow_le_at_zero (m := 1) (n := 7) (by omega))
    have hadd : (fun x ↦ (sa x - sa0 x) + sa0 x) =O[𝓝 0] (fun x ↦ x) := h1.add hsa0_id
    exact hadd.congr' (Eventually.of_forall fun x ↦ by ring) EventuallyEq.rfl
  have hsa_lip :
      (fun x ↦ (sa x + beta * sa x ^ 3 + gamma * sa x ^ 5) -
          (sa0 x + beta * sa0 x ^ 3 + gamma * sa0 x ^ 5)) =O[𝓝 0] (fun x ↦ x ^ 7) := by
    have h3 := (isBigO_cube_sub_of_sub hsa_err hsa_id hsa0_id).trans
      (isBigO_pow_le_at_zero (m := 7) (n := 9) (by omega))
    have h5 := (isBigO_pow5_sub_of_sub hsa_err hsa_id hsa0_id).trans
      (isBigO_pow_le_at_zero (m := 7) (n := 11) (by omega))
    have hcomb := (hsa_err.add (h3.const_mul_left beta)).add (h5.const_mul_left gamma)
    exact hcomb.congr' (Eventually.of_forall fun x ↦ by dsimp only; ring) EventuallyEq.rfl
  have hsa0_3 : (fun x ↦ sa0 x ^ 3 - (x ^ 3 + a ^ 2 / 2 * x ^ 5)) =O[𝓝 0] (fun x ↦ x ^ 7) := by
    have hsa0_err5 : (fun x ↦ sa0 x - (x + a ^ 2 / 6 * x ^ 3)) =O[𝓝 0] (fun x ↦ x ^ 5) :=
      ((isBigO_pow_le_at_zero (m := 5) (n := 5) le_rfl).const_mul_left (-(a ^ 4 / 40))).congr'
        (Eventually.of_forall fun x ↦ by dsimp only [sa0]; ring) EventuallyEq.rfl
    have hlin3_id : (fun x : ℝ ↦ x + a ^ 2 / 6 * x ^ 3) =O[𝓝 0] (fun x : ℝ ↦ x) :=
      (Asymptotics.isBigO_refl (fun x : ℝ ↦ x) (𝓝 0)).add
        (isBigO_linear_pow (c := a ^ 2 / 6) (n := 3) (by omega))
    have hcube_a := isBigO_cube_sub_of_sub hsa0_err5 hsa0_id hlin3_id
    have hcube_b :
        (fun x : ℝ ↦ (x + a ^ 2 / 6 * x ^ 3) ^ 3 - (x ^ 3 + a ^ 2 / 2 * x ^ 5))
          =O[𝓝 0] (fun x ↦ x ^ 7) := by
      have h7 := (isBigO_pow_le_at_zero (m := 7) (n := 7) le_rfl).const_mul_left
        (3 * (a ^ 2 / 6) ^ 2)
      have h9 := (isBigO_pow_le_at_zero (m := 7) (n := 9) (by omega)).const_mul_left
        ((a ^ 2 / 6) ^ 3)
      exact (h7.add h9).congr' (Eventually.of_forall fun x ↦ by dsimp only; ring) EventuallyEq.rfl
    exact (hcube_a.add hcube_b).congr'
      (Eventually.of_forall fun x ↦ by dsimp only; ring) EventuallyEq.rfl
  have hsa0_5 : (fun x ↦ sa0 x ^ 5 - x ^ 5) =O[𝓝 0] (fun x ↦ x ^ 7) := by
    have hsa0_err3 : (fun x ↦ sa0 x - x) =O[𝓝 0] (fun x ↦ x ^ 3) := by
      have h3 := (isBigO_pow_le_at_zero (m := 3) (n := 3) le_rfl).const_mul_left (a ^ 2 / 6)
      have h5 := (isBigO_pow_le_at_zero (m := 3) (n := 5) (by omega)).const_mul_left (-(a ^ 4 / 40))
      exact (h3.add h5).congr'
        (Eventually.of_forall fun x ↦ by dsimp only [sa0]; ring) EventuallyEq.rfl
    exact isBigO_pow5_sub_of_sub hsa0_err3 hsa0_id (Asymptotics.isBigO_refl _ _)
  have hbeta_eq : beta = (b - a) * (b - 2 * a) / 6 :=
    (parabolicFamilyBeta_eq_cubic k).symm
  have hgamma_eq : gamma =
      (b - a) * (-3 * b ^ 3 - 33 * a * b ^ 2 + 47 * a ^ 2 * b + 17 * a ^ 3) / 120 :=
    (parabolicFamilyGamma_eq_quintic k).symm
  have hlhs_poly :
      (fun x ↦ (sa0 x + beta * sa0 x ^ 3 + gamma * sa0 x ^ 5) - rhsPoly x) =O[𝓝 0]
        (fun x ↦ x ^ 7) := by
    have h0 : (fun x ↦ sa0 x - (x + a ^ 2 / 6 * x ^ 3 - a ^ 4 / 40 * x ^ 5)) =O[𝓝 0]
        (fun x ↦ x ^ 7) := by
      simpa [sa0] using (Asymptotics.isBigO_zero (fun x : ℝ ↦ x ^ 7) (𝓝 0))
    have hcomb := (h0.add (hsa0_3.const_mul_left beta)).add (hsa0_5.const_mul_left gamma)
    refine hcomb.congr' (Eventually.of_forall fun x ↦ ?_) EventuallyEq.rfl
    dsimp only [sa0, rhsPoly]
    rw [hbeta_eq, hgamma_eq]
    ring
  have hdiff_x :
      (fun x ↦ quadSignedArclength b (X x) - (sa x + beta * sa x ^ 3 + gamma * sa x ^ 5))
        =O[𝓝 0] (fun x ↦ x ^ 7) :=
    (hrhs_x.sub (hsa_lip.add hlhs_poly)).congr'
      (Eventually.of_forall fun x ↦ by dsimp only; ring) EventuallyEq.rfl
  have hinv_id : G.arclengthInv k =O[𝓝 0] (fun s : ℝ ↦ s) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, ?_⟩
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) G.r₀_pos] with s hs
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul]
    exact abs_arclengthInv_le G k (mem_arclength_image_of_abs_le_r₀ G k hs.le)
  have hinv_tend : Tendsto (G.arclengthInv k) (𝓝 0) (𝓝 0) := by
    have ho : G.arclengthInv k =o[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) :=
      hinv_id.trans_isLittleO (by
        rw [Asymptotics.isLittleO_one_iff]
        exact continuous_id.continuousAt.tendsto)
    exact (Asymptotics.isLittleO_one_iff ℝ).mp ho
  have hcomp := (hdiff_x.comp_tendsto hinv_tend).trans (hinv_id.pow 7)
  refine hcomp.congr' ?_ EventuallyEq.rfl
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) G.r₀_pos] with s hs
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
  set x := G.arclengthInv k s
  have hs_mem := mem_arclength_image_of_abs_le_r₀ G k hs.le
  have hx_le : |x| ≤ G.r₀ := abs_le.2 (arclengthInv_mem_Icc G k hs_mem)
  have hsa_eq : sa x = s := by
    have hgraph : sa x = signedArclength (G.f k) x := by
      rw [parabolicFamily_f]
      have hfn : parabolicGraph k = fun u ↦ -(a / 2) * u ^ 2 :=
        funext (parabolicGraph_def k)
      rw [hfn]
      exact (signedArclength_quadratic_eq ha0.ne' x).symm
    rw [hgraph, signedArclength_arclengthInv G k hs_mem]
  have hG_eq := scalarTransition_parabolicFamily_eq hρ₀_pos hρ₀_le k hx_le
  dsimp only [Function.comp_def]
  change quadSignedArclength b (X x) - (sa x + beta * sa x ^ 3 + gamma * sa x ^ 5) =
    G.scalarTransition k s - (s + beta * s ^ 3 + gamma * s ^ 5)
  dsimp only [sa, a] at hsa_eq
  rw [hsa_eq] at hG_eq
  dsimp only [sa, a, b, X]
  rw [hsa_eq, hG_eq]

private lemma transitionTaylorCoeff_parabolicFamily_eq_of_le_six {ρ₀ : ℝ}
    (hρ₀_pos : 0 < ρ₀) (hρ₀_le : ρ₀ ≤ 1) (k : ℕ) :
    ∀ j ≤ 6,
      (parabolicFamily hρ₀_pos hρ₀_le).transitionTaylorCoeff k j =
        if j = 3 then parabolicFamilyBeta k else if j = 5 then parabolicFamilyGamma k else 0 := by
  set G := parabolicFamily hρ₀_pos hρ₀_le
  have hreg : ∀ n, ContDiffAt ℝ (n + 1 : ℕ) (G.f n) 0 := fun _ ↦
    ((contDiff_parabolicGraph _).of_le le_top).contDiffAt
  have hf_k : ContDiffAt ℝ (6 + 1 : ℕ) (G.f k) 0 :=
    ((contDiff_parabolicGraph k).of_le le_top).contDiffAt
  have hf_k1 : ContDiffAt ℝ (6 + 1 : ℕ) (G.f (k + 1)) 0 :=
    ((contDiff_parabolicGraph (k + 1)).of_le le_top).contDiffAt
  have hG_cd : ContDiffAt ℝ 6 (G.scalarTransition k) 0 :=
    contDiffAt_scalarTransition_zero G k (m := 6) (by omega) hf_k hf_k1
  have hψ_cd : ContDiffAt ℝ 6 (fun s ↦ G.scalarTransition k s - s) 0 := hG_cd.sub contDiffAt_id
  obtain ⟨u, hu, hcd⟩ := hψ_cd.contDiffOn le_rfl (by simp)
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hu
  have htay := taylor_isLittleO (convex_ball (0 : ℝ) δ) (Metric.mem_ball_self hδ) (hcd.mono hsub)
  rw [nhdsWithin_eq_nhds.mpr (Metric.ball_mem_nhds 0 hδ)] at htay
  have hnorm_o6 :
      (fun s ↦ G.scalarTransition k s -
          (s + parabolicFamilyBeta k * s ^ 3 + parabolicFamilyGamma k * s ^ 5))
        =o[𝓝 0] (fun s ↦ s ^ 6) := by
    refine (scalarTransition_parabolicFamily_normalForm hρ₀_pos hρ₀_le k).trans_isLittleO ?_
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with s hs
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow,
      show |s| ^ 7 = |s| * |s| ^ 6 by ring]
    exact mul_le_mul_of_nonneg_right hs.le (pow_nonneg (abs_nonneg s) 6)
  have htay_sum :
      (fun s ↦ (G.scalarTransition k s - s) -
          ∑ j ∈ Finset.range 7, G.transitionTaylorCoeff k j * s ^ j) =o[𝓝 0] (fun s ↦ s ^ 6) := by
    refine htay.congr' (Eventually.of_forall fun s ↦ ?_) (Eventually.of_forall fun s ↦ by simp)
    dsimp only
    rw [taylor_within_apply]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [iteratedDerivWithin_of_isOpen Metric.isOpen_ball (Metric.mem_ball_self hδ), sub_zero,
      smul_eq_mul, transitionTaylorCoeff_def]
    ring
  let coeff : ℕ → ℝ := fun j ↦
    if j = 3 then parabolicFamilyBeta k else if j = 5 then parabolicFamilyGamma k else 0
  have hcoeff_poly :
      ∀ s : ℝ, ∑ j ∈ Finset.range 7, coeff j * s ^ j =
        parabolicFamilyBeta k * s ^ 3 + parabolicFamilyGamma k * s ^ 5 := fun s ↦ by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, coeff]
    norm_num
  have hdiff_poly :
      (fun s ↦ ∑ j ∈ Finset.range 7, (coeff j - G.transitionTaylorCoeff k j) * s ^ j)
        =o[𝓝 0] (fun s ↦ s ^ 6) := by
    have hsub := htay_sum.sub hnorm_o6
    refine hsub.congr' (Eventually.of_forall fun s ↦ ?_) EventuallyEq.rfl
    dsimp only
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    rw [hcoeff_poly s]
    ring
  have hvanish : ∀ j ≤ 6, G.transitionTaylorCoeff k j = coeff j := by
    intro j hj
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      have hterm_o : (fun s ↦ (coeff j - G.transitionTaylorCoeff k j) * s ^ j) =o[𝓝 0]
          (fun s ↦ s ^ j) := by
        have hmono :
            (fun s ↦ ∑ i ∈ Finset.range (j + 1), (coeff i - G.transitionTaylorCoeff k i) * s ^ i)
              =o[𝓝 0] (fun s ↦ s ^ j) := by
          have hsub_o :
              (fun s ↦ ∑ i ∈ Finset.Ico (j + 1) 7,
                  (coeff i - G.transitionTaylorCoeff k i) * s ^ i) =o[𝓝 0] (fun s ↦ s ^ j) := by
            have hfn :
                (∑ i ∈ Finset.Ico (j + 1) 7,
                  fun s : ℝ ↦ (coeff i - G.transitionTaylorCoeff k i) * s ^ i) =o[𝓝 0]
                    (fun s ↦ s ^ j) := by
              refine Asymptotics.IsLittleO.sum fun i hi ↦ ?_
              have hij : j < i := by have := (Finset.mem_Ico.mp hi).1; omega
              have hpow_lt : (fun s : ℝ ↦ s ^ i) =o[𝓝 0] (fun s ↦ s ^ j) := by
                rw [Asymptotics.isLittleO_iff]
                intro c hc
                filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min zero_lt_one hc)] with s hs
                rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
                have hs1 : |s| ≤ 1 := (lt_of_lt_of_le hs (min_le_left _ _)).le
                have hsc : |s| ≤ c := (lt_of_lt_of_le hs (min_le_right _ _)).le
                rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow,
                  show i = (i - j) + j by omega, pow_add]
                refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (abs_nonneg s) j)
                have h1 : |s| ^ (i - j) ≤ |s| ^ 1 :=
                  pow_le_pow_of_le_one (abs_nonneg s) hs1 (Nat.sub_pos_of_lt hij)
                rw [pow_one] at h1
                exact h1.trans hsc
              exact hpow_lt.const_mul_left _
            exact hfn.congr' (Eventually.of_forall fun s ↦ Finset.sum_apply s _ _) EventuallyEq.rfl
          have hsplit_sum := hdiff_poly.trans_isBigO (isBigO_pow_le_at_zero hj)
          refine (hsplit_sum.sub hsub_o).congr' (Eventually.of_forall fun s ↦ ?_) EventuallyEq.rfl
          dsimp only
          have hpart :
              ∑ i ∈ Finset.range 7, (coeff i - G.transitionTaylorCoeff k i) * s ^ i =
                (∑ i ∈ Finset.range (j + 1), (coeff i - G.transitionTaylorCoeff k i) * s ^ i) +
                  ∑ i ∈ Finset.Ico (j + 1) 7, (coeff i - G.transitionTaylorCoeff k i) * s ^ i := by
            rw [← Finset.sum_union (Finset.disjoint_left.mpr fun i hi1 hi2 ↦ by
              have := Finset.mem_range.mp hi1; have := (Finset.mem_Ico.mp hi2).1; omega)]
            congr 1; ext i; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
          rw [hpart]; ring
        refine hmono.congr' (Eventually.of_forall fun s ↦ ?_) EventuallyEq.rfl
        dsimp only
        rw [Finset.sum_range_succ, Finset.sum_eq_zero, zero_add]
        intro i hi
        have hij : i < j := Finset.mem_range.mp hi
        rw [ih i hij (by omega), sub_self, zero_mul]
      by_contra hne
      have hdiff_ne : coeff j - G.transitionTaylorCoeff k j ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
      have hpos : 0 < |coeff j - G.transitionTaylorCoeff k j| / 2 := half_pos (abs_pos.mpr hdiff_ne)
      obtain ⟨η, hη, hbound⟩ := Metric.eventually_nhds_iff.mp (hterm_o.bound hpos)
      have hhalf : dist (η / 2) 0 < η := by
        rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hη)]; linarith
      have hb := hbound hhalf
      simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (half_pos hη)] at hb
      have hle : |coeff j - G.transitionTaylorCoeff k j| ≤
          |coeff j - G.transitionTaylorCoeff k j| / 2 :=
        le_of_mul_le_mul_right hb (pow_pos (half_pos hη) j)
      linarith [abs_pos.mpr hdiff_ne]
  exact hvanish

/-- Exact cubic Taylor coefficient identification `G.transitionTaylorCoeff k 3 = β_k` for
`parabolicFamily`. -/
theorem transitionTaylorCoeff_parabolicFamily_three {ρ₀ : ℝ} (hρ₀_pos : 0 < ρ₀)
    (hρ₀_le : ρ₀ ≤ 1) (k : ℕ) :
    (parabolicFamily hρ₀_pos hρ₀_le).transitionTaylorCoeff k 3 = parabolicFamilyBeta k := by
  simpa using transitionTaylorCoeff_parabolicFamily_eq_of_le_six hρ₀_pos hρ₀_le k 3 (by omega)

/-- Exact quintic Taylor coefficient identification `G.transitionTaylorCoeff k 5 = γ_k` for
`parabolicFamily`. -/
theorem transitionTaylorCoeff_parabolicFamily_five {ρ₀ : ℝ} (hρ₀_pos : 0 < ρ₀)
    (hρ₀_le : ρ₀ ≤ 1) (k : ℕ) :
    (parabolicFamily hρ₀_pos hρ₀_le).transitionTaylorCoeff k 5 = parabolicFamilyGamma k := by
  simpa using transitionTaylorCoeff_parabolicFamily_eq_of_le_six hρ₀_pos hρ₀_le k 5 (by omega)

private lemma parabolicFamilyBeta_partial_fraction (k : ℕ) :
    parabolicFamilyBeta k =
      (1 / 3) * (1 / ((k : ℝ) + 2) ^ 2) + (1 / 6) * (1 / ((k : ℝ) + 3) ^ 2) -
        (2 / 3) * (1 / ((k : ℝ) + 2) - 1 / ((k : ℝ) + 3)) := by
  rw [parabolicFamilyBeta_def]
  have h1 : (k : ℝ) + 2 ≠ 0 := by positivity
  have h2 : (k : ℝ) + 3 ≠ 0 := by positivity
  field_simp [h1, h2]
  ring

private lemma hasSum_zeta_two_shift (m : ℕ) :
    HasSum (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + (m : ℝ)) ^ 2)
      (Real.pi ^ 2 / 6 - ∑ i ∈ Finset.range m, (1 : ℝ) / (i : ℝ) ^ 2) := by
  have h0 := hasSum_zeta_two
  rw [← sub_add_cancel (Real.pi ^ 2 / 6) (∑ i ∈ Finset.range m, (1 : ℝ) / (i : ℝ) ^ 2)] at h0
  have h := (hasSum_nat_add_iff (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) m).mpr h0
  refine h.congr_fun fun k ↦ ?_
  push_cast
  rw [add_comm]

private lemma hasSum_inv_two_add_sub :
    HasSum (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2) - 1 / ((k : ℝ) + 3)) (1 / 2) := by
  have hnonneg : ∀ k : ℕ, 0 ≤ (1 : ℝ) / ((k : ℝ) + 2) - 1 / ((k : ℝ) + 3) := fun k ↦ by
    rw [sub_nonneg]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  rw [hasSum_iff_tendsto_nat_of_nonneg hnonneg]
  have htel : ∀ n : ℕ,
      ∑ k ∈ Finset.range n, ((1 : ℝ) / ((k : ℝ) + 2) - 1 / ((k : ℝ) + 3)) =
        1 / 2 - 1 / ((n : ℝ) + 2) := fun n ↦ by
    have h := Finset.sum_range_sub' (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) n
    simpa [add_assoc, show (1 : ℝ) + 2 = 3 by norm_num] using h
  have hdiv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      (Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
  have hlim : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (nhds (1 / 2 - 0)) :=
    tendsto_const_nhds.sub hdiv
  rw [sub_zero] at hlim
  exact hlim.congr fun n ↦ (htel n).symm

/-- Exact infinite series evaluation `∑' k, β_k = π^2 / 12 - 7 / 8`. -/
theorem hasSum_parabolicFamilyBeta :
    HasSum parabolicFamilyBeta (Real.pi ^ 2 / 12 - 7 / 8) := by
  have hs2 : (∑ i ∈ Finset.range 2, (1 : ℝ) / (i : ℝ) ^ 2) = 1 := by
    simp [Finset.sum_range_succ]
  have hs3 : (∑ i ∈ Finset.range 3, (1 : ℝ) / (i : ℝ) ^ 2) = 5 / 4 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num
  have h2 : HasSum (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2) ^ 2) (Real.pi ^ 2 / 6 - 1) := by
    have h := hasSum_zeta_two_shift 2
    rw [hs2] at h
    simpa using h
  have h3 : HasSum (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 3) ^ 2) (Real.pi ^ 2 / 6 - 5 / 4) := by
    have h := hasSum_zeta_two_shift 3
    rw [hs3] at h
    simpa using h
  have hcomb := ((h2.mul_left (1 / 3)).add (h3.mul_left (1 / 6))).sub
    (hasSum_inv_two_add_sub.mul_left (2 / 3))
  have hval :
      (1 / 3 : ℝ) * (Real.pi ^ 2 / 6 - 1) + (1 / 6) * (Real.pi ^ 2 / 6 - 5 / 4) -
          (2 / 3) * (1 / 2) =
        Real.pi ^ 2 / 12 - 7 / 8 := by
    ring
  rw [hval] at hcomb
  exact hcomb.congr_fun parabolicFamilyBeta_partial_fraction

/-- Exact `tsum` evaluation `(∑' k, parabolicFamilyBeta k) = Real.pi ^ 2 / 12 - 7 / 8`. -/
theorem tsum_parabolicFamilyBeta :
    (∑' k, parabolicFamilyBeta k) = Real.pi ^ 2 / 12 - 7 / 8 :=
  hasSum_parabolicFamilyBeta.tsum_eq

/-! ### Certified finite drift in the exact geometric model -/

/-- Certified finite drift in the exact nested parabolic geometric model for `ρ₀ = 1` and
initial arclength `s₀ = 1 / 1000`: `1 / 32 ≤ G.r₀`, `s₀ ≤ 1 / 64`, the total orbit variation is
summable and at most `12 / 10^9`, and the orbit stabilizes at a positive limit `s_inf ≥ 1 / 2000`
with `|s_inf - s₀| ≤ 12 / 10^9`. -/
theorem parabolicFamily_drift_thousandth :
    let G := parabolicFamily zero_lt_one le_rfl
    let s₀ : ℝ := 1 / 1000
    (1 : ℝ) / 32 ≤ G.r₀ ∧
    s₀ ≤ 1 / 64 ∧
    Summable (fun k ↦ |nonautOrbit G.scalarTransition s₀ (k + 1) -
      nonautOrbit G.scalarTransition s₀ k|) ∧
    (∑' k, |nonautOrbit G.scalarTransition s₀ (k + 1) -
      nonautOrbit G.scalarTransition s₀ k|) ≤ 12 / 10 ^ 9 ∧
    ∃ s_inf : ℝ,
      0 < s_inf ∧
      s_inf ≠ 0 ∧
      1 / 2000 ≤ s_inf ∧
      Filter.Tendsto (nonautOrbit G.scalarTransition s₀) Filter.atTop (nhds s_inf) ∧
      |s_inf - s₀| ≤ 12 / 10 ^ 9 := by
  intro G s₀
  have hr₀_ge : (1 : ℝ) / 32 ≤ G.r₀ := by
    rw [NestedConvexGraphs.r₀_def, uniformRadius_def, parabolicFamily_ρ₀, parabolicFamily_M₂]
    refine le_min (by norm_num) (le_min (by norm_num) (le_min (by norm_num) (by norm_num)))
  have hs₀_le_64 : s₀ ≤ 1 / 64 := by
    dsimp only [s₀]
    norm_num
  have hsqrt2 : Real.sqrt 2 ≤ 3 / 2 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hdefect_le : G.defectConst ≤ 7 / 3 := by
    rw [defectConst_def, parabolicFamily_ρ₀, parabolicFamily_M₂]
    have harg : (1 : ℝ) + (1 * 1) ^ 2 = 2 := by norm_num
    rw [harg]
    linarith
  set a : ℕ → ℝ := fun k ↦ G.defectConst * G.geomVariation k
  have hgeom := summable_geomVariation_parabolicFamily zero_lt_one le_rfl
  have hsum_a : Summable a := hgeom.1.mul_left G.defectConst
  have hA_le : (∑' k, a k) ≤ 7 / 6 := by
    rw [show (∑' k, a k) = G.defectConst * ∑' k, G.geomVariation k from tsum_mul_left]
    have htsum_nonneg : 0 ≤ ∑' k, G.geomVariation k := tsum_nonneg (geomVariation_nonneg G)
    calc G.defectConst * ∑' k, G.geomVariation k
        ≤ (7 / 3) * (1 / 2) := mul_le_mul hdefect_le hgeom.2 htsum_nonneg (by norm_num)
      _ = 7 / 6 := by norm_num
  have hdefect : ∀ k s, |s| < G.r₀ → |G.scalarTransition k s - s| ≤ a k * |s| ^ 3 :=
    fun k s hs ↦ abs_scalarTransition_sub_le G k hs.le
  have h2ρ : 2 * (1 / 64 : ℝ) ≤ G.r₀ := by linarith
  have hAρ : 16 * (∑' k, a k) * (1 / 64 : ℝ) ^ 2 ≤ 1 := by linarith
  have hs₀_pos : 0 < |s₀| := by
    dsimp only [s₀]
    norm_num
  have hs₀_abs : |s₀| = 1 / 1000 := by
    dsimp only [s₀]
    norm_num
  have hs₀_le_ρ : |s₀| ≤ (1 / 64 : ℝ) := by
    rw [hs₀_abs]
    norm_num
  have hfd := finite_drift G.r₀_pos hdefect hsum_a (by norm_num : (0 : ℝ) < 1 / 64) h2ρ hAρ
    hs₀_pos hs₀_le_ρ
  have hdrift_bd : 8 * (∑' k, a k) * |s₀| ^ 3 ≤ 12 / 10 ^ 9 := by
    rw [hs₀_abs]
    linarith
  rcases hfd.2.2.2.2.2.2.2 with ⟨s_inf, hs_inf_ne, htend, hinf_drift, hinf_lower, hinf_sign⟩
  have hs_inf_pos : 0 < s_inf := by
    have hs₀_gt0 : 0 < s₀ := by
      dsimp only [s₀]
      norm_num
    exact pos_of_mul_pos_left hinf_sign hs₀_gt0.le
  have hs_inf_ge : 1 / 2000 ≤ s_inf := by
    rw [abs_of_pos hs_inf_pos, hs₀_abs] at hinf_lower
    linarith
  refine ⟨hr₀_ge, hs₀_le_64, hfd.2.1, hfd.2.2.1.trans hdrift_bd,
    s_inf, hs_inf_pos, hs_inf_ne, hs_inf_ge, htend, hinf_drift.trans hdrift_bd⟩

/-- Exact cubic drift prediction `-s₀^3 * ∑' k, β_k` at `s₀ = 1 / 1000`. -/
theorem cubicDriftPrediction_parabolicFamily :
    -(1 / 1000 : ℝ) ^ 3 * (∑' k, parabolicFamilyBeta k) =
      (7 / 8 - Real.pi ^ 2 / 12) / 10 ^ 9 := by
  rw [tsum_parabolicFamilyBeta]
  ring

end Papers.arxiv_2604_09872

end

