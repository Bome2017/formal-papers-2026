module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sujoy Majumder, Abhijit Banerjee, Shantanu
   Panja, Debabrata Pramanik, "Estimates for a Parameterized Hankel Functional of Starlike
   Mappings of Order $\alpha$ and Quasi-Convex Mappings of Type $B$ in Complex Banach Spaces",
   arXiv:2610.33031, https://arxiv.org/abs/2610.33031. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Papers.arxiv_2610_33031.Defs

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Papers.arxiv_2610_33031.CaratheodoryRepr
import Papers.arxiv_2610_33031.ChoiKimSugawa

/-!
# Parameterized Hankel Bounds for Quasi-Convex Mappings of Type $B$

This module establishes the sharp parameterized second Hankel bounds for quasi-convex mappings of
type $B$ on open unit balls of complex Banach spaces and on the $\ell^\infty$ polydisk
$\mathbb{U}^n$, together with the one-dimensional convex Hankel estimates, extremal functions,
infinite-dimensional sharpness witnesses, and polydisk homogeneity counterexamples for
`arXiv:2610.33031` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_33031.quasiConvexHankelBound`,
  `Papers.arxiv_2610_33031.quasiConvexHankelBound_eq_one_sub_of_le`,
  `Papers.arxiv_2610_33031.quasiConvexHankelBound_eq_div_eight_of_ge`,
  `Papers.arxiv_2610_33031.one_div_nine_le_quasiConvexHankelBound`,
  `Papers.arxiv_2610_33031.quasiConvexHankelBound_eq_one_div_nine_iff`,
  `Papers.arxiv_2610_33031.caseA_quadratic_le`,
  `Papers.arxiv_2610_33031.caseB_quadratic_le`: piecewise properties of
  $\max\{1/9, \mu/8, 1-\mu\}$ and the quadratic upper bounds on $[0, 1]$.
- `Papers.arxiv_2610_33031.norm_quasiConvex_caratheodory_hankel_le`: sharp scalar Carathéodory
  bound $|6\mu h_1 h_3 + (9\mu - 8) h_1^2 h_2 + (3\mu - 4) h_1^4 - 4 h_2^2| \le
  144 \max\{1/9, \mu/8, 1-\mu\}$ on $\mathcal{P}$ for $\mu \in [0, 1]$.
- `Papers.arxiv_2610_33031.norm_banachHankel22_quasiConvexLoc_smul_id_le`,
  `Papers.arxiv_2610_33031.norm_banachHankel22_quasiConvex_smul_id_le`,
  `Papers.arxiv_2610_33031.norm_banachHankel22_one_quasiConvex_smul_id_le`: Banach-space
  parameterized and classical Hankel bounds on $\mathcal{K}_B(\mathbb{B})$.
- `Papers.arxiv_2610_33031.primitiveCubeRoot`,
  `Papers.arxiv_2610_33031.convexExtremal1D`,
  `Papers.arxiv_2610_33031.isConvexAnalytic_convexExtremal1D`,
  `Papers.arxiv_2610_33031.isConvexAnalytic_ruscheweyhKernel_one`,
  `Papers.arxiv_2610_33031.norm_paramHankel22_convex_le`,
  `Papers.arxiv_2610_33031.norm_hankel22_convex_le`,
  `Papers.arxiv_2610_33031.exists_isConvexAnalytic_norm_paramHankel22_eq`,
  `Papers.arxiv_2610_33031.norm_banachHankel22_one_radialLift_convexExtremal1D_eq`,
  `Papers.arxiv_2610_33031.exists_quasiConvex_smul_id_norm_banachHankel22_eq`,
  `Papers.arxiv_2610_33031.exists_lp_two_quasiConvex_smul_id_norm_banachHankel22_eq`:
  one-dimensional convex extremal functions, parameterized and classical convex Hankel bounds, and
  sharpness on arbitrary nontrivial complex Banach spaces and on $\ell^2(\mathbb{N}, \mathbb{C})$.
- `Papers.arxiv_2610_33031.norm_polydiskHankelVec_banach_quasiConvexLoc_smul_id_le`,
  `Papers.arxiv_2610_33031.norm_polydiskHankelVec_banach_quasiConvex_smul_id_le`,
  `Papers.arxiv_2610_33031.not_forall_polydiskHankelVec_quasiConvex_pow_six`,
  `Papers.arxiv_2610_33031.exists_polydisk_two_quasiConvex_gt_pow_six`,
  `Papers.arxiv_2610_33031.norm_polydiskHankelVec_quasiConvex_smul_id_le`,
  `Papers.arxiv_2610_33031.norm_polydiskHankelVec_quasiConvex_smul_id_le_of_mem_ball`,
  `Papers.arxiv_2610_33031.norm_polydiskHankelVec_one_quasiConvex_smul_id_le`,
  `Papers.arxiv_2610_33031.norm_polydiskHankelVec_one_quasiConvex_smul_id_le_of_mem_ball`,
  `Papers.arxiv_2610_33031.norm_polydiskHankelVec_one_radialLift_convexExtremal1D_eq`,
  `Papers.arxiv_2610_33031.exists_polydisk_quasiConvex_norm_polydiskHankelVec_eq`:
  counterexamples refuting the $\|z\|_\infty^6$ exponent on $\mathbb{U}^n$, sharp repaired
  $\|z\|_\infty^5$ bounds (plus unscaled unit-polydisk bounds), and coordinate-ray sharpness.

## Source correspondence

In `Majumder+Banerjee+Panja+Pramanik_5__1_.tex`:

- Theorem B (lines 152–156): `norm_paramHankel22_convex_le`, `norm_hankel22_convex_le`,
  `exists_isConvexAnalytic_norm_paramHankel22_eq`.
- `\label{fig:bound-comparison}`, `\label{fig:case-b-corrected}`:
  `quasiConvexHankelBound`, `quasiConvexHankelBound_def`, `quasiConvexHankelBound_apply`,
  `quasiConvexHankelBound_eq_one_sub_of_le`, `quasiConvexHankelBound_eq_div_eight_of_ge`,
  `one_div_nine_le_quasiConvexHankelBound`, `quasiConvexHankelBound_eq_one_div_nine_iff`,
  `quasiConvexHankelBound_zero`, `quasiConvexHankelBound_one`,
  `quasiConvexHankelBound_eight_div_nine`, `caseA_quadratic_le`, `caseB_quadratic_le`.
- `\label{Th-31}` and `\label{e3.17}`–`\label{e3.23}` (lines 955–959, 1340–1684):
  `norm_quasiConvex_caratheodory_hankel_le`,
  `norm_banachHankel22_quasiConvexLoc_smul_id_le`,
  `norm_banachHankel22_quasiConvex_smul_id_le`.
- `\label{Cr-31}` and `\label{fig:real-part-p}` (lines 1090–1244):
  `norm_banachHankel22_one_quasiConvex_smul_id_le`, `primitiveCubeRoot`, `primitiveCubeRoot_def`,
  `convexExtremal1D`, `convexExtremal1D_def`, `convexExtremal1D_apply`, `deriv_convexExtremal1D`,
  `one_add_mul_deriv_div_convexExtremal1D`, `re_one_sub_sq_div_one_sub_add_sq`,
  `re_one_sub_sq_div_one_sub_add_sq_pos`, `isConvexAnalytic_convexExtremal1D`,
  `taylorCoeffZero_convexExtremal1D_two`, `taylorCoeffZero_convexExtremal1D_three`,
  `taylorCoeffZero_convexExtremal1D_four`, `paramHankel22_convexExtremal1D`,
  `norm_hankel22_convexExtremal1D`, `isConvexAnalytic_ruscheweyhKernel_one`,
  `paramHankel22_ruscheweyhKernel_one`, `banachHankel22_radialLift`,
  `norm_banachHankel22_one_radialLift_convexExtremal1D_eq`,
  `exists_quasiConvex_smul_id_norm_banachHankel22_eq`,
  `exists_lp_two_quasiConvex_smul_id_norm_banachHankel22_eq`.
- `\label{Th-32}` and `\label{Cr-32}` (lines 1246–1281, 1687–1762):
  `norm_polydiskHankelVec_banach_quasiConvexLoc_smul_id_le`,
  `norm_polydiskHankelVec_banach_quasiConvex_smul_id_le`,
  `polydiskHankelVec_radialLift`,
  `not_forall_polydiskHankelVec_quasiConvex_pow_six`,
  `exists_polydisk_two_quasiConvex_gt_pow_six`,
  `norm_polydiskHankelVec_quasiConvex_smul_id_le`,
  `norm_polydiskHankelVec_quasiConvex_smul_id_le_of_mem_ball`,
  `norm_polydiskHankelVec_one_quasiConvex_smul_id_le`,
  `norm_polydiskHankelVec_one_quasiConvex_smul_id_le_of_mem_ball`,
  `norm_polydiskHankelVec_one_radialLift_convexExtremal1D_eq`,
  `exists_polydisk_quasiConvex_norm_polydiskHankelVec_eq`.

## Formalization Notes

1. In `\label{Th-32}` (lines 1246–1252, and its proof on lines 1756–1761) and `\label{Cr-32}`
   (lines 1254–1281) of `arXiv:2610.33031` (`v1`), the vector Hankel expression
   $\frac{1}{3!} D^3 F(0)(z^2, \frac{1}{3!} D^3 F(0)(z^3)) -
   \frac{\mu}{4!} D^4 F(0)(z^3, \frac{1}{2!} D^2 F(0)(z^2))$ is homogeneous of degree $5$ in $z$
   ($2 + 3 = 3 + 2 = 5$), whereas the displayed upper bounds and sharpness equality print
   $\|z\|_\infty^6$. For the paper's own extremal lift $f(w) = f_1(w_1)/w_1$ on $\mathbb{U}^n$
   ($n \ge 1$) at $z = (1/2, 0, \dots, 0) \in \mathbb{U}^n$ and $\mu = 1$, the left-hand side
   equals $1/256 = (1/8)\|z\|_\infty^5 > 1/512 = (1/8)\|z\|_\infty^6$
   (`not_forall_polydiskHankelVec_quasiConvex_pow_six`,
   `exists_polydisk_two_quasiConvex_gt_pow_six`). The sharp repaired statements with
   $\|z\|_\infty^5$ (and companion unscaled unit-polydisk bounds) are
   `norm_polydiskHankelVec_quasiConvex_smul_id_le` and
   `norm_polydiskHankelVec_one_quasiConvex_smul_id_le`.
-/

public section

open Filter Function Metric Set
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2610_33031

/-! ### Part 1: Piecewise bound and Case A / Case B quadratic inequalities -/

section PiecewiseBound

/-- The sharp piecewise upper bound $\max\{1/9, \mu/8, 1 - \mu\}$ governing parameterized second
Hankel functionals of quasi-convex mappings of type $B$. -/
noncomputable def quasiConvexHankelBound (μ : ℝ) : ℝ :=
  max (1 / 9) (max (μ / 8) (1 - μ))

/-- Function-level definitional formula for `quasiConvexHankelBound`. -/
theorem quasiConvexHankelBound_def :
    quasiConvexHankelBound = fun μ : ℝ ↦ max (1 / 9) (max (μ / 8) (1 - μ)) := by rfl

/-- Pointwise evaluation formula for `quasiConvexHankelBound`. -/
@[simp, grind =]
theorem quasiConvexHankelBound_apply (μ : ℝ) :
    quasiConvexHankelBound μ = max (1 / 9) (max (μ / 8) (1 - μ)) := by rfl

/-- For `μ ≤ 8 / 9`, `quasiConvexHankelBound μ` equals `1 - μ`. -/
theorem quasiConvexHankelBound_eq_one_sub_of_le {μ : ℝ} (hμ : μ ≤ 8 / 9) :
    quasiConvexHankelBound μ = 1 - μ := by
  have hinner : max (μ / 8) (1 - μ) = 1 - μ := max_eq_right (by linarith)
  rw [quasiConvexHankelBound_apply, hinner, max_eq_right (by linarith)]

/-- For `8 / 9 ≤ μ`, `quasiConvexHankelBound μ` equals `μ / 8`. -/
theorem quasiConvexHankelBound_eq_div_eight_of_ge {μ : ℝ} (hμ : 8 / 9 ≤ μ) :
    quasiConvexHankelBound μ = μ / 8 := by
  have hinner : max (μ / 8) (1 - μ) = μ / 8 := max_eq_left (by linarith)
  rw [quasiConvexHankelBound_apply, hinner, max_eq_right (by linarith)]

/-- Global lower bound: `1 / 9 ≤ quasiConvexHankelBound μ` for every `μ : ℝ`. -/
theorem one_div_nine_le_quasiConvexHankelBound (μ : ℝ) :
    1 / 9 ≤ quasiConvexHankelBound μ := by
  rw [quasiConvexHankelBound_apply]
  exact le_max_left _ _

/-- `quasiConvexHankelBound μ` attains its global minimum `1 / 9` if and only if `μ = 8 / 9`. -/
theorem quasiConvexHankelBound_eq_one_div_nine_iff {μ : ℝ} :
    quasiConvexHankelBound μ = 1 / 9 ↔ μ = 8 / 9 := by
  rcases le_total μ (8 / 9) with hμ | hμ
  · rw [quasiConvexHankelBound_eq_one_sub_of_le hμ]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  · rw [quasiConvexHankelBound_eq_div_eight_of_ge hμ]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- At `μ = 0`, `quasiConvexHankelBound 0 = 1`. -/
theorem quasiConvexHankelBound_zero : quasiConvexHankelBound 0 = 1 := by
  rw [quasiConvexHankelBound_eq_one_sub_of_le (by norm_num)]; norm_num

/-- At `μ = 1`, `quasiConvexHankelBound 1 = 1 / 8`. -/
theorem quasiConvexHankelBound_one : quasiConvexHankelBound 1 = 1 / 8 :=
  quasiConvexHankelBound_eq_div_eight_of_ge (by norm_num)

/-- At `μ = 8 / 9`, `quasiConvexHankelBound (8 / 9) = 1 / 9`. -/
theorem quasiConvexHankelBound_eight_div_nine : quasiConvexHankelBound (8 / 9) = 1 / 9 :=
  quasiConvexHankelBound_eq_one_div_nine_iff.mpr rfl

/-- Case A quadratic upper bound on `[0, 1]`: for `μ ≤ 4 / 5` and `x ∈ [0, 1]`,
`(4 - 3 * μ) * x ^ 2 + (4 - 6 * μ) * x + 1 ≤ 9 * (1 - μ)`. -/
theorem caseA_quadratic_le {μ x : ℝ} (hμ : μ ≤ 4 / 5) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (4 - 3 * μ) * x ^ 2 + (4 - 6 * μ) * x + 1 ≤ 9 * (1 - μ) := by
  have hfac : 9 * (1 - μ) - ((4 - 3 * μ) * x ^ 2 + (4 - 6 * μ) * x + 1) =
      (1 - x) * ((4 - 3 * μ) * x + (8 - 9 * μ)) := by ring
  have hnn : 0 ≤ (1 - x) * ((4 - 3 * μ) * x + (8 - 9 * μ)) :=
    mul_nonneg (by linarith) (by nlinarith)
  linarith

/-- Case B quadratic upper bound on `[0, 1]`: for every `μ : ℝ` and `x ∈ [0, 1]`,
`(16 - 18 * μ) * x ^ 2 + (9 * μ - 8) * x + 1 ≤ 9 * max (μ / 8) (1 - μ)`. -/
theorem caseB_quadratic_le (μ : ℝ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (16 - 18 * μ) * x ^ 2 + (9 * μ - 8) * x + 1 ≤ 9 * max (μ / 8) (1 - μ) := by
  rcases le_or_gt μ (8 / 9) with hμ | hμ
  · rw [max_eq_right (by linarith)]
    have hfac : 9 * (1 - μ) - ((16 - 18 * μ) * x ^ 2 + (9 * μ - 8) * x + 1) =
        (1 - x) * (8 - 9 * μ) * (2 * x + 1) := by ring
    have hnn : 0 ≤ (1 - x) * (8 - 9 * μ) * (2 * x + 1) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    linarith
  · rw [max_eq_left (by linarith)]
    have hfac : 9 * (μ / 8) - ((16 - 18 * μ) * x ^ 2 + (9 * μ - 8) * x + 1) =
        2 * (9 * μ - 8) * (x - 1 / 4) ^ 2 := by ring
    have hnn : 0 ≤ 2 * (9 * μ - 8) * (x - 1 / 4) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    linarith

end PiecewiseBound

/-! ### Part 2: Scalar Carathéodory quasi-convex Hankel inequality -/

section ScalarCaratheodoryBound

private lemma norm_quasiConvex_real_u1_le {μ u₁ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (hu₁0 : 0 ≤ u₁) (hu₁1 : u₁ ≤ 1) {u₂ u₃ : ℂ} (hu₂ : ‖u₂‖ ≤ 1) (hu₃ : ‖u₃‖ ≤ 1) :
    let h₁ : ℂ := 2 * (u₁ : ℂ)
    let h₂ : ℂ := 2 * (u₁ : ℂ) ^ 2 + 2 * (1 - (u₁ : ℂ) ^ 2) * u₂
    let h₃ : ℂ := 2 * (u₁ : ℂ) ^ 3 + 4 * (1 - (u₁ : ℂ) ^ 2) * (u₁ : ℂ) * u₂ -
      2 * (1 - (u₁ : ℂ) ^ 2) * (u₁ : ℂ) * u₂ ^ 2 +
      2 * (1 - (u₁ : ℂ) ^ 2) * ((1 - ‖u₂‖ ^ 2 : ℝ) : ℂ) * u₃
    ‖6 * (μ : ℂ) * h₁ * h₃ + ((9 * μ - 8 : ℝ) : ℂ) * h₁ ^ 2 * h₂ +
        ((3 * μ - 4 : ℝ) : ℂ) * h₁ ^ 4 - 4 * h₂ ^ 2‖ ≤
      144 * max (1 / 9) (max (μ / 8) (1 - μ)) := by
  intro h₁ h₂ h₃
  let E : ℂ := 6 * (μ : ℂ) * h₁ * h₃ + ((9 * μ - 8 : ℝ) : ℂ) * h₁ ^ 2 * h₂ +
    ((3 * μ - 4 : ℝ) : ℂ) * h₁ ^ 4 - 4 * h₂ ^ 2
  change ‖E‖ ≤ _
  have hE_expand : E =
      ((-144 * (1 - μ) * u₁ ^ 4 : ℝ) : ℂ) +
        ((24 * (5 * μ - 4) * (1 - u₁ ^ 2) * u₁ ^ 2 : ℝ) : ℂ) * u₂ +
        ((-8 * (2 + (3 * μ - 2) * u₁ ^ 2) * (1 - u₁ ^ 2) : ℝ) : ℂ) * u₂ ^ 2 +
        ((24 * μ * u₁ * (1 - u₁ ^ 2) * (1 - ‖u₂‖ ^ 2) : ℝ) : ℂ) * u₃ := by
    dsimp only [E, h₁, h₂, h₃]; push_cast; ring
  have hu₁_sq_le : u₁ ^ 2 ≤ 1 := by nlinarith
  rcases eq_or_lt_of_le hμ0 with rfl | hμ_pos
  · have hE0 : E = -(4 : ℂ) * (6 * (u₁ : ℂ) ^ 2 + 2 * (1 - (u₁ : ℂ) ^ 2) * u₂) ^ 2 := by
      dsimp only [E, h₁, h₂, h₃]; push_cast; ring
    have hinner : ‖6 * (u₁ : ℂ) ^ 2 + 2 * (1 - (u₁ : ℂ) ^ 2) * u₂‖ ≤ 6 := by
      have h1 : ‖6 * (u₁ : ℂ) ^ 2‖ = 6 * u₁ ^ 2 := by
        rw [norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hu₁0]
      have h2 : ‖2 * (1 - (u₁ : ℂ) ^ 2) * u₂‖ ≤ 2 * (1 - u₁ ^ 2) := by
        have hcast : 2 * (1 - (u₁ : ℂ) ^ 2) = ((2 * (1 - u₁ ^ 2) : ℝ) : ℂ) := by push_cast; ring
        rw [norm_mul, hcast, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        exact mul_le_of_le_one_right (by linarith) hu₂
      exact (norm_add_le _ _).trans (by linarith)
    have hsq : ‖6 * (u₁ : ℂ) ^ 2 + 2 * (1 - (u₁ : ℂ) ^ 2) * u₂‖ ^ 2 ≤ 36 := by
      nlinarith [norm_nonneg (6 * (u₁ : ℂ) ^ 2 + 2 * (1 - (u₁ : ℂ) ^ 2) * u₂)]
    rw [hE0, norm_mul, norm_neg, Complex.norm_ofNat, norm_pow]
    have hrhs : (144 : ℝ) ≤ 144 * max (1 / 9) (max ((0 : ℝ) / 8) (1 - 0)) := by norm_num
    linarith
  · rcases eq_or_lt_of_le hu₁0 with rfl | hu₁_pos
    · have hEu0 : E = -(16 : ℂ) * u₂ ^ 2 := by rw [hE_expand]; push_cast; ring
      rw [hEu0, norm_mul, norm_neg, Complex.norm_ofNat, norm_pow]
      have hu₂_sq : ‖u₂‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u₂]
      have hmax : (1 / 9 : ℝ) ≤ max (1 / 9) (max (μ / 8) (1 - μ)) := le_max_left _ _
      linarith
    · rcases eq_or_lt_of_le hu₁1 with rfl | hu₁_lt1
      · have hEu1 : E = ((-144 * (1 - μ) : ℝ) : ℂ) := by rw [hE_expand]; push_cast; ring
        rw [hEu1, Complex.norm_real, Real.norm_eq_abs,
          show |-144 * (1 - μ)| = 144 * (1 - μ) by
            rw [abs_mul, abs_of_neg (by norm_num), neg_neg, abs_of_nonneg (by linarith)]]
        have hmax : 1 - μ ≤ max (1 / 9) (max (μ / 8) (1 - μ)) :=
          (le_max_right (μ / 8) (1 - μ)).trans (le_max_right _ _)
        linarith
      · have h1u_pos : 0 < 1 - u₁ ^ 2 := by nlinarith
        let K : ℝ := 24 * μ * u₁ * (1 - u₁ ^ 2)
        have hK_pos : 0 < K := by positivity
        let A : ℝ := -6 * (1 - μ) * u₁ ^ 3 / (μ * (1 - u₁ ^ 2))
        let B : ℝ := (5 * μ - 4) * u₁ / μ
        let C : ℝ := -(2 + (3 * μ - 2) * u₁ ^ 2) / (3 * μ * u₁)
        have hKA : K * A = -144 * (1 - μ) * u₁ ^ 4 := by
          dsimp only [K, A]; field_simp [hμ_pos.ne', h1u_pos.ne']; ring
        have hKB : K * B = 24 * (5 * μ - 4) * (1 - u₁ ^ 2) * u₁ ^ 2 := by
          dsimp only [K, B]; field_simp [hμ_pos.ne']
        have hKC : K * C = -8 * (2 + (3 * μ - 2) * u₁ ^ 2) * (1 - u₁ ^ 2) := by
          dsimp only [K, C]; field_simp [hμ_pos.ne', hu₁_pos.ne']; ring
        have hE_fac : E = (K : ℂ) *
            (((A : ℂ) + (B : ℂ) * u₂ + (C : ℂ) * u₂ ^ 2) +
              ((1 - ‖u₂‖ ^ 2 : ℝ) : ℂ) * u₃) := by
          rw [hE_expand, ← hKA, ← hKB, ← hKC]; dsimp only [K]; push_cast; ring
        have h1u₂_nn : 0 ≤ 1 - ‖u₂‖ ^ 2 := by nlinarith [norm_nonneg u₂]
        have hu₂_mem : u₂ ∈ Metric.closedBall (0 : ℂ) 1 := by
          rwa [Metric.mem_closedBall, dist_zero_right]
        have htri : ‖((A : ℂ) + (B : ℂ) * u₂ + (C : ℂ) * u₂ ^ 2) +
            ((1 - ‖u₂‖ ^ 2 : ℝ) : ℂ) * u₃‖ ≤ choiKimSugawaPsi A B C := by
          calc ‖((A : ℂ) + (B : ℂ) * u₂ + (C : ℂ) * u₂ ^ 2) +
                ((1 - ‖u₂‖ ^ 2 : ℝ) : ℂ) * u₃‖
              ≤ ‖(A : ℂ) + (B : ℂ) * u₂ + (C : ℂ) * u₂ ^ 2‖ +
                  ‖((1 - ‖u₂‖ ^ 2 : ℝ) : ℂ) * u₃‖ := norm_add_le _ _
            _ ≤ ‖(A : ℂ) + (B : ℂ) * u₂ + (C : ℂ) * u₂ ^ 2‖ + (1 - ‖u₂‖ ^ 2) := by
                rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h1u₂_nn]
                linarith [mul_le_of_le_one_right h1u₂_nn hu₃]
            _ = choiKimSugawaObj A B C u₂ := by rw [choiKimSugawaObj_apply]; ring
            _ ≤ choiKimSugawaPsi A B C := le_choiKimSugawaPsi hu₂_mem
        have hnumC_pos : 0 < 2 + (3 * μ - 2) * u₁ ^ 2 := by
          have hid : 2 + (3 * μ - 2) * u₁ ^ 2 = 2 * (1 - u₁ ^ 2) + 3 * μ * u₁ ^ 2 := by ring
          rw [hid]; positivity
        have hA_nonpos : A ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by nlinarith [pow_pos hu₁_pos 3]) (by positivity)
        have hC_neg : C < 0 := div_neg_of_neg_of_pos (by linarith) (by positivity)
        have hAC : 0 ≤ A * C := mul_nonneg_of_nonpos_of_nonpos hA_nonpos hC_neg.le
        have habsA : |A| = 6 * (1 - μ) * u₁ ^ 3 / (μ * (1 - u₁ ^ 2)) := by
          rw [abs_of_nonpos hA_nonpos]; dsimp only [A]; ring
        have habsC : |C| = (2 + (3 * μ - 2) * u₁ ^ 2) / (3 * μ * u₁) := by
          rw [abs_of_neg hC_neg]; dsimp only [C]; ring
        have hE_le_psi : ‖E‖ ≤ K * choiKimSugawaPsi A B C := by
          rw [hE_fac, norm_mul, Complex.norm_real, Real.norm_of_nonneg hK_pos.le]
          exact mul_le_mul_of_nonneg_left htri hK_pos.le
        have hx0 : 0 ≤ u₁ ^ 2 := sq_nonneg u₁
        rcases lt_or_ge μ (4 / 5) with hμ45 | hμ45
        · have hB_neg : B < 0 := div_neg_of_neg_of_pos (by nlinarith) hμ_pos
          have habsB : |B| = (4 - 5 * μ) * u₁ / μ := by
            rw [abs_of_neg hB_neg]; dsimp only [B]; ring
          have hcond : 2 * (1 - |C|) ≤ |B| := by
            rw [habsB, habsC]
            have hden : 0 < 3 * μ * u₁ := by positivity
            suffices 0 ≤ 3 * μ * u₁ * ((4 - 5 * μ) * u₁ / μ -
                2 * (1 - (2 + (3 * μ - 2) * u₁ ^ 2) / (3 * μ * u₁))) by
              have h := nonneg_of_mul_nonneg_right this hden; linarith
            have hid : 3 * μ * u₁ * ((4 - 5 * μ) * u₁ / μ -
                2 * (1 - (2 + (3 * μ - 2) * u₁ ^ 2) / (3 * μ * u₁))) =
                4 * (1 - u₁) ^ 2 + (8 - 6 * μ) * u₁ * (1 - u₁) +
                  3 * (4 - 5 * μ) * u₁ ^ 2 := by
              field_simp [hμ_pos.ne', hu₁_pos.ne']; ring
            rw [hid]
            have h1 : 0 ≤ 4 * (1 - u₁) ^ 2 := by positivity
            have h2 : 0 ≤ (8 - 6 * μ) * u₁ * (1 - u₁) :=
              mul_nonneg (mul_nonneg (by linarith) hu₁_pos.le) (by linarith)
            have h3 : 0 ≤ 3 * (4 - 5 * μ) * u₁ ^ 2 :=
              mul_nonneg (by linarith) hx0
            linarith
          have hpsi : choiKimSugawaPsi A B C = |A| + |B| + |C| := by
            rw [choiKimSugawaPsi_of_mul_nonneg hAC, ite_eq_left hcond]
          have hKsum : K * (|A| + |B| + |C|) =
              16 * ((4 - 3 * μ) * (u₁ ^ 2) ^ 2 + (4 - 6 * μ) * u₁ ^ 2 + 1) := by
            rw [habsA, habsB, habsC]; dsimp only [K]
            field_simp [hμ_pos.ne', hu₁_pos.ne', h1u_pos.ne']; ring
          have hquad := caseA_quadratic_le hμ45.le hx0 hu₁_sq_le
          have hmax : 1 - μ ≤ max (1 / 9) (max (μ / 8) (1 - μ)) :=
            (le_max_right (μ / 8) (1 - μ)).trans (le_max_right _ _)
          rw [hpsi, hKsum] at hE_le_psi
          linarith
        · have hB_nn : 0 ≤ B := div_nonneg (by nlinarith) hμ_pos.le
          have habsB : |B| = (5 * μ - 4) * u₁ / μ := abs_of_nonneg hB_nn
          have hcond : 2 * (1 - |C|) ≤ |B| := by
            rw [habsB, habsC]
            have hden : 0 < 3 * μ * u₁ := by positivity
            suffices 0 ≤ 3 * μ * u₁ * ((5 * μ - 4) * u₁ / μ -
                2 * (1 - (2 + (3 * μ - 2) * u₁ ^ 2) / (3 * μ * u₁))) by
              have h := nonneg_of_mul_nonneg_right this hden; linarith
            have hid : 3 * μ * u₁ * ((5 * μ - 4) * u₁ / μ -
                2 * (1 - (2 + (3 * μ - 2) * u₁ ^ 2) / (3 * μ * u₁))) =
                4 * (1 - μ) * (1 - u₁) * (5 - u₁) +
                  (5 * μ - 4) * (5 * (u₁ - 3 / 5) ^ 2 + 11 / 5) := by
              field_simp [hμ_pos.ne', hu₁_pos.ne']; ring
            rw [hid]
            have h1 : 0 ≤ 4 * (1 - μ) * (1 - u₁) * (5 - u₁) :=
              mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
            have h2 : 0 ≤ (5 * μ - 4) * (5 * (u₁ - 3 / 5) ^ 2 + 11 / 5) :=
              mul_nonneg (by linarith) (by positivity)
            linarith
          have hpsi : choiKimSugawaPsi A B C = |A| + |B| + |C| := by
            rw [choiKimSugawaPsi_of_mul_nonneg hAC, ite_eq_left hcond]
          have hKsum : K * (|A| + |B| + |C|) =
              16 * ((16 - 18 * μ) * (u₁ ^ 2) ^ 2 + (9 * μ - 8) * u₁ ^ 2 + 1) := by
            rw [habsA, habsB, habsC]; dsimp only [K]
            field_simp [hμ_pos.ne', hu₁_pos.ne', h1u_pos.ne']; ring
          have hquad := caseB_quadratic_le μ hx0 hu₁_sq_le
          have hmax : max (μ / 8) (1 - μ) ≤ max (1 / 9) (max (μ / 8) (1 - μ)) := le_max_right _ _
          rw [hpsi, hKsum] at hE_le_psi
          linarith

/-- **Sharp scalar Carathéodory quasi-convex Hankel inequality.** For every `μ ∈ [0, 1]` and every
normalized Carathéodory function `h ∈ 𝒫` with Maclaurin coefficients
`h_k = Complex.taylorCoeffZero h k`,
`‖6 μ h₁ h₃ + (9 μ - 8) h₁² h₂ + (3 μ - 4) h₁⁴ - 4 h₂²‖ ≤ 144 * max (1 / 9) (max (μ / 8) (1 - μ))`.
-/
theorem norm_quasiConvex_caratheodory_hankel_le {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    {h : ℂ → ℂ} (hh : Complex.IsNormalizedCaratheodory h) :
    let h₁ := Complex.taylorCoeffZero h 1
    let h₂ := Complex.taylorCoeffZero h 2
    let h₃ := Complex.taylorCoeffZero h 3
    ‖6 * (μ : ℂ) * h₁ * h₃ + ((9 * μ - 8 : ℝ) : ℂ) * h₁ ^ 2 * h₂ +
        ((3 * μ - 4 : ℝ) : ℂ) * h₁ ^ 4 - 4 * h₂ ^ 2‖ ≤
      144 * max (1 / 9) (max (μ / 8) (1 - μ)) := by
  intro h₁ h₂ h₃
  obtain ⟨ζ, hζ, hh', hrot, him, hre⟩ := exists_rotation_taylorCoeffZero_im_zero_nonneg hh
  obtain ⟨u₁, u₂, u₃, hu₁0, hu₁1, hu₂, hu₃, hc1, hc2, hc3⟩ :=
    exists_choKowalczykLecko_real_u1 hh' him hre
  let h₁' := Complex.taylorCoeffZero (fun z ↦ h (ζ * z)) 1
  let h₂' := Complex.taylorCoeffZero (fun z ↦ h (ζ * z)) 2
  let h₃' := Complex.taylorCoeffZero (fun z ↦ h (ζ * z)) 3
  have hrel : 6 * (μ : ℂ) * h₁' * h₃' + ((9 * μ - 8 : ℝ) : ℂ) * h₁' ^ 2 * h₂' +
      ((3 * μ - 4 : ℝ) : ℂ) * h₁' ^ 4 - 4 * h₂' ^ 2 =
      ζ ^ 4 * (6 * (μ : ℂ) * h₁ * h₃ + ((9 * μ - 8 : ℝ) : ℂ) * h₁ ^ 2 * h₂ +
        ((3 * μ - 4 : ℝ) : ℂ) * h₁ ^ 4 - 4 * h₂ ^ 2) := by
    dsimp only [h₁', h₂', h₃', h₁, h₂, h₃]
    rw [hrot 1, hrot 2, hrot 3]; ring
  have hnorm_eq : ‖6 * (μ : ℂ) * h₁ * h₃ + ((9 * μ - 8 : ℝ) : ℂ) * h₁ ^ 2 * h₂ +
      ((3 * μ - 4 : ℝ) : ℂ) * h₁ ^ 4 - 4 * h₂ ^ 2‖ =
      ‖6 * (μ : ℂ) * h₁' * h₃' + ((9 * μ - 8 : ℝ) : ℂ) * h₁' ^ 2 * h₂' +
        ((3 * μ - 4 : ℝ) : ℂ) * h₁' ^ 4 - 4 * h₂' ^ 2‖ := by
    rw [hrel, norm_mul, norm_pow, hζ, one_pow, one_mul]
  rw [hnorm_eq]
  dsimp only [h₁', h₂', h₃']
  rw [hc1, hc2, hc3]
  exact norm_quasiConvex_real_u1_le hμ0 hμ1 hu₁0 hu₁1 hu₂ hu₃

end ScalarCaratheodoryBound

/-! ### Part 3: Banach-space quasi-convex Hankel bounds -/

section BanachQuasiConvexBounds

private lemma iteratedDeriv_mul_id_zero {ψ : ℂ → ℂ} (hψ : DifferentiableOn ℂ ψ (Metric.ball 0 1))
    (m : ℕ) :
    iteratedDeriv (m + 1) (fun w : ℂ ↦ w * ψ w) 0 =
      ((m + 1 : ℕ) : ℂ) * iteratedDeriv m ψ 0 := by
  have hcd_id : ContDiffAt ℂ ↑(m + 1) (fun w : ℂ ↦ w) 0 := contDiffAt_id
  have hcd_ψ : ContDiffAt ℂ ↑(m + 1) ψ 0 :=
    (hψ.contDiffOn isOpen_ball).contDiffAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  rw [iteratedDeriv_fun_mul hcd_id hcd_ψ]
  have hsum : ∑ i ∈ Finset.range (m + 2),
      ((m + 1).choose i : ℂ) * iteratedDeriv i (fun a : ℂ ↦ a) 0 *
        iteratedDeriv (m + 1 - i) ψ 0 =
      ((m + 1).choose 1 : ℂ) * iteratedDeriv 1 (fun a : ℂ ↦ a) 0 *
        iteratedDeriv (m + 1 - 1) ψ 0 := by
    refine Finset.sum_eq_single 1 (fun i _ hi1 ↦ ?_) (fun hnot ↦ False.elim (hnot (by simp)))
    rw [iteratedDeriv_fun_id_zero, ite_eq_right hi1]; simp
  rw [hsum, Nat.choose_one_right, iteratedDeriv_fun_id_zero]; simp

private lemma caratheodory_hankel_of_quasiConvex_ode {φ g : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1)) (hφ0 : φ 0 = 1)
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) (hg0 : g 0 = 1)
    (hode : ∀ ζ ∈ Metric.ball (0 : ℂ) 1,
      g ζ * (φ ζ + ζ * deriv φ ζ) = φ ζ + 3 * ζ * deriv φ ζ + ζ ^ 2 * deriv (deriv φ) ζ)
    (μ : ℝ) :
    let h₁ := Complex.taylorCoeffZero g 1
    let h₂ := Complex.taylorCoeffZero g 2
    let h₃ := Complex.taylorCoeffZero g 3
    (μ : ℂ) * deriv φ 0 * (iteratedDeriv 3 φ 0 / 6) - (iteratedDeriv 2 φ 0 / 2) ^ 2 =
      (6 * (μ : ℂ) * h₁ * h₃ + ((9 * μ - 8 : ℝ) : ℂ) * h₁ ^ 2 * h₂ +
        ((3 * μ - 4 : ℝ) : ℂ) * h₁ ^ 4 - 4 * h₂ ^ 2) / 144 := by
  intro h₁ h₂ h₃
  let D : ℂ → ℂ := fun ζ ↦ φ ζ + ζ * deriv φ ζ
  let N : ℂ → ℂ := fun ζ ↦ φ ζ + 3 * ζ * deriv φ ζ + ζ ^ 2 * deriv (deriv φ) ζ
  have hD_diff : DifferentiableOn ℂ D (Metric.ball 0 1) :=
    hφ.add (differentiableOn_id.mul (hφ.deriv isOpen_ball))
  have hD_eq : Set.EqOn D (deriv fun w : ℂ ↦ w * φ w) (Metric.ball 0 1) := fun ζ hζ ↦ by
    have hd := ((hasDerivAt_id' ζ).fun_mul
      (hφ.differentiableAt (isOpen_ball.mem_nhds hζ)).hasDerivAt).deriv
    dsimp only [D]; linear_combination -hd
  have hN_eq : Set.EqOn N (deriv fun w : ℂ ↦ w * D w) (Metric.ball 0 1) := fun ζ hζ ↦ by
    have hφ1 := (hφ.differentiableAt (isOpen_ball.mem_nhds hζ)).hasDerivAt
    have hφ2 := ((hφ.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds hζ)).hasDerivAt
    have hD1 : HasDerivAt D (2 * deriv φ ζ + ζ * deriv (deriv φ) ζ) ζ :=
      (hφ1.fun_add ((hasDerivAt_id' ζ).fun_mul hφ2)).congr_deriv (by ring)
    have hd := ((hasDerivAt_id' ζ).fun_mul hD1).deriv
    dsimp only [N, D] at hd ⊢; linear_combination -hd
  have hD_iter (m : ℕ) : iteratedDeriv m D 0 = ((m + 1 : ℕ) : ℂ) * iteratedDeriv m φ 0 := by
    rw [(hD_eq.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos))).iteratedDeriv_eq,
      ← iteratedDeriv_succ', iteratedDeriv_mul_id_zero hφ m]
  have hN_iter (m : ℕ) :
      iteratedDeriv m N 0 = ((m + 1 : ℕ) : ℂ) ^ 2 * iteratedDeriv m φ 0 := by
    rw [(hN_eq.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos))).iteratedDeriv_eq,
      ← iteratedDeriv_succ', iteratedDeriv_mul_id_zero hD_diff m, hD_iter m]; ring
  have hmul_eq (n : ℕ) :
      iteratedDeriv n (fun ζ ↦ g ζ * D ζ) 0 = iteratedDeriv n N 0 :=
    ((Set.EqOn.eventuallyEq_of_mem hode)
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))).iteratedDeriv_eq n
  have hg_cd (n : ℕ) : ContDiffAt ℂ ↑n g 0 :=
    (hg.contDiffOn isOpen_ball).contDiffAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have hD_cd (n : ℕ) : ContDiffAt ℂ ↑n D 0 :=
    (hD_diff.contDiffOn isOpen_ball).contDiffAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have eq1 := hmul_eq 1; have eq2 := hmul_eq 2; have eq3 := hmul_eq 3
  rw [iteratedDeriv_fun_mul (hg_cd 1) (hD_cd 1), hN_iter 1] at eq1
  rw [iteratedDeriv_fun_mul (hg_cd 2) (hD_cd 2), hN_iter 2] at eq2
  rw [iteratedDeriv_fun_mul (hg_cd 3) (hD_cd 3), hN_iter 3] at eq3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose,
    Nat.sub_zero, Nat.sub_self, hD_iter] at eq1 eq2 eq3
  have hg0' : iteratedDeriv 0 g 0 = 1 := by simp [hg0]
  have hφ0' : iteratedDeriv 0 φ 0 = 1 := by simp [hφ0]
  have hg1' : iteratedDeriv 1 g 0 = h₁ := by
    rw [iteratedDeriv_one]; exact (Complex.taylorCoeffZero_one g).symm
  have hg2' : iteratedDeriv 2 g 0 = 2 * h₂ := by
    have h := Complex.taylorCoeffZero_two g; dsimp only [h₂]; linear_combination 2 * h.symm
  have hg3' : iteratedDeriv 3 g 0 = 6 * h₃ := by
    have h := Complex.taylorCoeffZero_three g; dsimp only [h₃]; linear_combination 6 * h.symm
  rw [hg0', hφ0', hg1', iteratedDeriv_one] at eq1
  rw [hg0', hφ0', hg1', hg2', iteratedDeriv_one] at eq2
  rw [hg0', hφ0', hg1', hg2', hg3', show 3 - 1 = 2 from rfl, show 3 - 2 = 1 from rfl,
    iteratedDeriv_one] at eq3
  push_cast at eq1 eq2 eq3
  have hd1 : deriv φ 0 = h₁ / 2 := by linear_combination -eq1 / 2
  rw [hd1] at eq2 eq3
  have hd2_full : iteratedDeriv 2 φ 0 = (h₂ + h₁ ^ 2) / 3 := by linear_combination -eq2 / 6
  have hd2 : iteratedDeriv 2 φ 0 / 2 = (h₂ + h₁ ^ 2) / 6 := by linear_combination hd2_full / 2
  rw [hd2_full] at eq3
  have hd3 : iteratedDeriv 3 φ 0 / 6 = (2 * h₃ + 3 * h₁ * h₂ + h₁ ^ 3) / 24 := by
    linear_combination -eq3 / 72
  rw [hd1, hd2, hd3]; push_cast; ring

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- **Banach-space quasi-convex parameterized Hankel bound (locally biholomorphic form).**
For any `μ ∈ [0, 1]`, holomorphic `f : X → ℂ` on `Metric.ball 0 1` with `f 0 = 1` such that
`w ↦ f w • w` belongs to `IsQuasiConvexTypeBLoc`, any `z : X`, and any `l ∈ supportFunctionals z`,
`‖banachHankel22 μ (fun w ↦ f w • w) z l‖ ≤ max (1 / 9) (max (μ / 8) (1 - μ))`. -/
theorem norm_banachHankel22_quasiConvexLoc_smul_id_le {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    {f : X → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball (0 : X) 1)) (hf0 : f 0 = 1)
    (hF : IsQuasiConvexTypeBLoc (fun w : X ↦ f w • w)) (z : X)
    {l : X →L[ℂ] ℂ} (hl : l ∈ supportFunctionals z) :
    ‖banachHankel22 μ (fun w : X ↦ f w • w) z l‖ ≤ max (1 / 9) (max (μ / 8) (1 - μ)) := by
  by_cases hz0 : z = 0
  · subst hz0
    rw [banachHankel22_zero_vec, norm_zero]
    exact (by norm_num : (0 : ℝ) ≤ 1 / 9).trans (le_max_left _ _)
  · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    let z₀ : X := (‖z‖ : ℂ)⁻¹ • z
    have hz₀_norm : ‖z₀‖ = 1 := by simp [z₀, norm_smul, inv_mul_cancel₀ hz_pos.ne']
    have hz₀_ne : z₀ ≠ 0 := norm_ne_zero_iff.mp (hz₀_norm ▸ one_ne_zero)
    let φ : ℂ → ℂ := fun ζ ↦ f (ζ • z₀)
    have hsmul_maps : MapsTo (fun ζ : ℂ ↦ ζ • z₀) (Metric.ball 0 1) (Metric.ball 0 1) :=
      fun ζ hζ ↦ by simpa [mem_ball_zero_iff, norm_smul, hz₀_norm] using mem_ball_zero_iff.mp hζ
    have hφ_diff : DifferentiableOn ℂ φ (Metric.ball 0 1) :=
      hf.comp (differentiableOn_id.smul_const z₀) hsmul_maps
    have hφ0 : φ 0 = 1 := by dsimp only [φ]; rw [zero_smul, hf0]
    have hd1_eq : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, ζ * deriv φ ζ = fderiv ℂ f (ζ • z₀) (ζ • z₀) :=
      fun ζ hζ ↦ by
        have hlt : ‖ζ‖ * ‖z₀‖ < 1 := by simpa [hz₀_norm] using mem_ball_zero_iff.mp hζ
        have hd := hf.iteratedDeriv_smul_eq_iteratedFDeriv z₀ hlt 1
        rw [show (fun t : ℂ ↦ f (t • z₀)) = φ from rfl, iteratedDeriv_one,
          iteratedFDeriv_one_apply] at hd
        rw [hd, (fderiv ℂ f (ζ • z₀)).map_smul ζ z₀, smul_eq_mul]
    have hd2_eq : ∀ ζ ∈ Metric.ball (0 : ℂ) 1,
        ζ ^ 2 * deriv (deriv φ) ζ = iteratedFDeriv ℂ 2 f (ζ • z₀) (fun _ ↦ ζ • z₀) :=
      fun ζ hζ ↦ by
        have hlt : ‖ζ‖ * ‖z₀‖ < 1 := by simpa [hz₀_norm] using mem_ball_zero_iff.mp hζ
        have hd := hf.iteratedDeriv_smul_eq_iteratedFDeriv z₀ hlt 2
        rw [show (fun t : ℂ ↦ f (t • z₀)) = φ from rfl, iteratedDeriv_succ, iteratedDeriv_one] at hd
        have hmult := (iteratedFDeriv ℂ 2 f (ζ • z₀)).map_smul_univ (fun _ : Fin 2 ↦ ζ)
          (fun _ ↦ z₀)
        rw [hd]; simpa [sq, smul_eq_mul] using hmult.symm
    obtain ⟨hloc, hqpos⟩ := isQuasiConvexTypeBLoc_iff.mp hF
    have hinv_ball := (isNormalizedLocallyBiholomorphic_iff.mp hloc).2
    have hden_ne : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, φ ζ + ζ * deriv φ ζ ≠ 0 := fun ζ hζ ↦ by
      by_cases hζ0 : ζ = 0
      · subst hζ0; simp [hφ0]
      · have hw_ne : ζ • z₀ ≠ 0 := smul_ne_zero hζ0 hz₀_ne
        have hw_mem : ζ • z₀ ∈ Metric.ball (0 : X) 1 := hsmul_maps hζ
        rw [hd1_eq ζ hζ]
        exact (inverse_fderiv_smul_id_apply_self hf hw_mem (hinv_ball _ hw_mem) hw_ne).1
    let g : ℂ → ℂ := fun ζ ↦
      (φ ζ + 3 * ζ * deriv φ ζ + ζ ^ 2 * deriv (deriv φ) ζ) / (φ ζ + ζ * deriv φ ζ)
    have hnum_diff : DifferentiableOn ℂ
        (fun ζ ↦ φ ζ + 3 * ζ * deriv φ ζ + ζ ^ 2 * deriv (deriv φ) ζ) (Metric.ball 0 1) :=
      (hφ_diff.add ((differentiableOn_id.const_mul 3).mul (hφ_diff.deriv isOpen_ball))).add
        ((differentiableOn_id.pow 2).mul ((hφ_diff.deriv isOpen_ball).deriv isOpen_ball))
    have hden_diff : DifferentiableOn ℂ (fun ζ ↦ φ ζ + ζ * deriv φ ζ) (Metric.ball 0 1) :=
      hφ_diff.add (differentiableOn_id.mul (hφ_diff.deriv isOpen_ball))
    have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) := hnum_diff.div hden_diff hden_ne
    have hg0 : g 0 = 1 := by simp [g, hφ0]
    have hg_pos : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, 0 < (g ζ).re := fun ζ hζ ↦ by
      by_cases hζ0 : ζ = 0
      · subst hζ0; simp [hg0]
      · have hw_ne : ζ • z₀ ≠ 0 := smul_ne_zero hζ0 hz₀_ne
        have hw_mem : ζ • z₀ ∈ Metric.ball (0 : X) 1 := hsmul_maps hζ
        obtain ⟨lw, hlw⟩ := supportFunctionals_nonempty hw_ne
        have hpos := hqpos (ζ • z₀) hw_mem hw_ne lw hlw
        rw [iteratedFDeriv_two_smul_id_diag_add_fderiv hf hw_mem,
          inverse_fderiv_smul_id_apply_smul hf hw_mem (hinv_ball _ hw_mem) hw_ne,
          map_smul, (mem_supportFunctionals_iff.mp hlw).1, smul_eq_mul, mul_comm,
          Complex.re_ofReal_mul] at hpos
        have hgz_eq : (f (ζ • z₀) + 3 * fderiv ℂ f (ζ • z₀) (ζ • z₀) +
            iteratedFDeriv ℂ 2 f (ζ • z₀) (fun _ ↦ ζ • z₀)) /
            (f (ζ • z₀) + fderiv ℂ f (ζ • z₀) (ζ • z₀)) = g ζ := by
          dsimp only [g]
          rw [← hd1_eq ζ hζ, ← hd2_eq ζ hζ, show f (ζ • z₀) = φ ζ from rfl]; ring
        rw [hgz_eq] at hpos
        exact (mul_pos_iff_of_pos_left (norm_pos_iff.mpr hw_ne)).mp hpos
    have hg_car : Complex.IsNormalizedCaratheodory g := by
      rw [Complex.isNormalizedCaratheodory_iff, Complex.isCaratheodoryOnDisc_iff]
      exact ⟨⟨hg_diff, fun ζ hζ ↦ (hg_pos ζ hζ).le⟩, hg0⟩
    have hode : ∀ ζ ∈ Metric.ball (0 : ℂ) 1,
        g ζ * (φ ζ + ζ * deriv φ ζ) = φ ζ + 3 * ζ * deriv φ ζ + ζ ^ 2 * deriv (deriv φ) ζ :=
      fun ζ hζ ↦ div_mul_cancel₀ _ (hden_ne ζ hζ)
    have h0_lt : ‖(0 : ℂ)‖ * ‖z₀‖ < 1 := by simp
    have hφ_d1 : deriv φ 0 = fderiv ℂ f 0 z₀ := by
      have h := hf.iteratedDeriv_smul_eq_iteratedFDeriv z₀ h0_lt 1
      simpa [φ, iteratedDeriv_one, iteratedFDeriv_one_apply] using h
    have hφ_d2 : iteratedDeriv 2 φ 0 = iteratedFDeriv ℂ 2 f 0 (fun _ ↦ z₀) := by
      simpa [φ] using hf.iteratedDeriv_smul_eq_iteratedFDeriv z₀ h0_lt 2
    have hφ_d3 : iteratedDeriv 3 φ 0 = iteratedFDeriv ℂ 3 f 0 (fun _ ↦ z₀) := by
      simpa [φ] using hf.iteratedDeriv_smul_eq_iteratedFDeriv z₀ h0_lt 3
    have hbh := banachHankel22_smul_id μ hf hz0 hl
    dsimp only at hbh
    rw [show (‖z‖ : ℂ)⁻¹ • z = z₀ from rfl, ← hφ_d1, ← hφ_d2, ← hφ_d3,
      caratheodory_hankel_of_quasiConvex_ode hφ_diff hφ0 hg_diff hg0 hode μ] at hbh
    rw [hbh, norm_div, Complex.norm_ofNat]
    have hscalar := norm_quasiConvex_caratheodory_hankel_le hμ0 hμ1 hg_car
    dsimp only at hscalar
    linarith

/-- **Banach-space quasi-convex parameterized Hankel bound.** For any `μ ∈ [0, 1]`, holomorphic
`f : X → ℂ` on `Metric.ball (0 : X) 1` with `f 0 = 1` such that `w ↦ f w • w` belongs to
`IsQuasiConvexTypeB` ($\mathcal{K}_B(\mathbb{B})$), any `z : X`, and any `l ∈ supportFunctionals z`,
`‖banachHankel22 μ (fun w ↦ f w • w) z l‖ ≤ max (1 / 9) (max (μ / 8) (1 - μ))`. -/
theorem norm_banachHankel22_quasiConvex_smul_id_le {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    {f : X → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball (0 : X) 1)) (hf0 : f 0 = 1)
    (hF : IsQuasiConvexTypeB (fun w : X ↦ f w • w)) (z : X)
    {l : X →L[ℂ] ℂ} (hl : l ∈ supportFunctionals z) :
    ‖banachHankel22 μ (fun w : X ↦ f w • w) z l‖ ≤ max (1 / 9) (max (μ / 8) (1 - μ)) :=
  norm_banachHankel22_quasiConvexLoc_smul_id_le hμ0 hμ1 hf hf0 hF.isQuasiConvexTypeBLoc z hl

/-- **Banach-space quasi-convex classical second Hankel bound (`μ = 1`).** If `f : X → ℂ` is
holomorphic on `Metric.ball (0 : X) 1` with `f 0 = 1` and `w ↦ f w • w` belongs to
`IsQuasiConvexTypeB`, then `‖banachHankel22 1 (fun w ↦ f w • w) z l‖ ≤ 1 / 8` for every `z : X` and
`l ∈ supportFunctionals z`. -/
theorem norm_banachHankel22_one_quasiConvex_smul_id_le
    {f : X → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball (0 : X) 1)) (hf0 : f 0 = 1)
    (hF : IsQuasiConvexTypeB (fun w : X ↦ f w • w)) (z : X)
    {l : X →L[ℂ] ℂ} (hl : l ∈ supportFunctionals z) :
    ‖banachHankel22 1 (fun w : X ↦ f w • w) z l‖ ≤ 1 / 8 := by
  have h := norm_banachHankel22_quasiConvex_smul_id_le zero_le_one le_rfl hf hf0 hF z hl
  exact h.trans_eq (by norm_num)

end BanachQuasiConvexBounds

/-! ### Part 4: One-dimensional convex extremals, convex Hankel bounds, and Banach sharpness -/

section ConvexExtremalsAndSharpness

/- Note: line 1105 of the preprint prints `(1 + i√3)/2`, a minor sign typo for the primitive cube
root of unity `ω = (-1 + i√3)/2` satisfying `(1 + ω z)(1 + ω² z) = 1 - z + z²` used on line 1107. -/

/-- The primitive cube root of unity $\omega = (-1 + i\sqrt{3}) / 2 \in \mathbb{C}$. -/
noncomputable def primitiveCubeRoot : ℂ :=
  (-1 + Complex.I * Real.sqrt 3) / 2

/-- Definitional formula for `primitiveCubeRoot`. -/
theorem primitiveCubeRoot_def :
    primitiveCubeRoot = (-1 + Complex.I * Real.sqrt 3) / 2 := by rfl

/-- The one-dimensional convex extremal function
$$f_1(z) = \frac{1}{\omega^2 - \omega} \bigl(\log(1 + \omega^2 z) - \log(1 + \omega z)\bigr)$$
with derivative $(1 - z + z^2)^{-1}$ on `Metric.ball (0 : ℂ) 1`. -/
noncomputable def convexExtremal1D (z : ℂ) : ℂ :=
  (primitiveCubeRoot ^ 2 - primitiveCubeRoot)⁻¹ *
    (Complex.log (1 + primitiveCubeRoot ^ 2 * z) - Complex.log (1 + primitiveCubeRoot * z))

/-- Function-level definitional formula for `convexExtremal1D`. -/
theorem convexExtremal1D_def :
    convexExtremal1D = fun z : ℂ ↦
      (primitiveCubeRoot ^ 2 - primitiveCubeRoot)⁻¹ *
        (Complex.log (1 + primitiveCubeRoot ^ 2 * z) -
          Complex.log (1 + primitiveCubeRoot * z)) := by rfl

/-- Pointwise evaluation formula for `convexExtremal1D`. -/
@[simp, grind =]
theorem convexExtremal1D_apply (z : ℂ) :
    convexExtremal1D z =
      (primitiveCubeRoot ^ 2 - primitiveCubeRoot)⁻¹ *
        (Complex.log (1 + primitiveCubeRoot ^ 2 * z) -
          Complex.log (1 + primitiveCubeRoot * z)) := by rfl

private lemma primitiveCubeRoot_identities :
    let ω := primitiveCubeRoot
    ω ^ 2 + ω + 1 = 0 ∧ ω ^ 3 = 1 ∧ ‖ω‖ = 1 ∧ ω ^ 2 - ω ≠ 0 := by
  intro ω
  have hsq3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hcyclo : ω ^ 2 + ω + 1 = 0 := by
    dsimp only [ω, primitiveCubeRoot]
    calc ((-1 + Complex.I * ↑(Real.sqrt 3)) / 2) ^ 2 +
          (-1 + Complex.I * ↑(Real.sqrt 3)) / 2 + 1
        = (Complex.I ^ 2 * (Real.sqrt 3 : ℂ) ^ 2 + 3) / 4 := by ring
      _ = 0 := by rw [Complex.I_sq, hsq3]; norm_num
  have hcube : ω ^ 3 = 1 := by linear_combination (ω - 1) * hcyclo
  have hnorm_sq : Complex.normSq ω = 1 := by
    dsimp only [ω]; rw [primitiveCubeRoot_def, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.div_ofNat_re, Complex.neg_re, Complex.one_re,
      Complex.mul_re, Complex.I_re, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im,
      Complex.add_im, Complex.div_ofNat_im, Complex.neg_im, Complex.one_im, Complex.mul_im]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  have hnorm : ‖ω‖ = 1 := by
    have h1 : ‖ω‖ ^ 2 = 1 := by rw [← Complex.normSq_eq_norm_sq, hnorm_sq]
    nlinarith [norm_nonneg ω]
  have hdiff_ne : ω ^ 2 - ω ≠ 0 := by
    intro h0
    have hre : (ω ^ 2 - ω).im = 0 := by rw [h0, Complex.zero_im]
    have hω2 : ω ^ 2 = -ω - 1 := by linear_combination hcyclo
    rw [hω2, show -ω - 1 - ω = -2 * ω - 1 by ring] at hre
    dsimp only [ω] at hre; rw [primitiveCubeRoot_def] at hre
    simp only [Complex.sub_im, Complex.mul_im, Complex.neg_re, Complex.re_ofNat,
      Complex.add_im, Complex.div_ofNat_im, Complex.neg_im, Complex.one_im, Complex.I_re,
      Complex.ofReal_im, Complex.I_im, Complex.ofReal_re, Complex.neg_im, Complex.im_ofNat] at hre
    have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  exact ⟨hcyclo, hcube, hnorm, hdiff_ne⟩

private lemma one_add_mul_mem_slitPlane_of_norm_eq_one {c z : ℂ} (hc : ‖c‖ = 1)
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : 1 + c * z ∈ Complex.slitPlane := by
  have hmem : -(c * z) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_neg, norm_mul, hc, one_mul]
    exact mem_ball_zero_iff.mp hz
  have hslit :=
    Complex.one_sub_mem_slitPlane_iff.mpr (Complex.ball_zero_one_subset_slitPlaneOne hmem)
  rwa [sub_neg_eq_add] at hslit

private lemma one_sub_add_sq_eq_prod (z : ℂ) :
    1 - z + z ^ 2 = (1 + primitiveCubeRoot * z) * (1 + primitiveCubeRoot ^ 2 * z) := by
  obtain ⟨hcyclo, hcube, _, _⟩ := primitiveCubeRoot_identities
  linear_combination -z * hcyclo - z ^ 2 * hcube

private lemma one_sub_add_sq_ne_zero {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 - z + z ^ 2 ≠ 0 := by
  obtain ⟨_, _, hnorm, _⟩ := primitiveCubeRoot_identities
  have hnorm2 : ‖primitiveCubeRoot ^ 2‖ = 1 := by rw [norm_pow, hnorm, one_pow]
  rw [one_sub_add_sq_eq_prod]
  exact mul_ne_zero
    (Complex.slitPlane_ne_zero (one_add_mul_mem_slitPlane_of_norm_eq_one hnorm hz))
    (Complex.slitPlane_ne_zero (one_add_mul_mem_slitPlane_of_norm_eq_one hnorm2 hz))

private lemma hasDerivAt_convexExtremal1D {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt convexExtremal1D (1 - z + z ^ 2)⁻¹ z := by
  obtain ⟨_, _, hnorm, hdiff_ne⟩ := primitiveCubeRoot_identities
  let w0 := primitiveCubeRoot
  have hdiff_ne' : w0 ^ 2 - w0 ≠ 0 := hdiff_ne
  have hnorm2 : ‖w0 ^ 2‖ = 1 := by rw [norm_pow, hnorm, one_pow]
  have hslit1 : 1 + w0 * z ∈ Complex.slitPlane :=
    one_add_mul_mem_slitPlane_of_norm_eq_one hnorm hz
  have hslit2 : 1 + w0 ^ 2 * z ∈ Complex.slitPlane :=
    one_add_mul_mem_slitPlane_of_norm_eq_one hnorm2 hz
  have hne1 : 1 + w0 * z ≠ 0 := Complex.slitPlane_ne_zero hslit1
  have hne2 : 1 + w0 ^ 2 * z ≠ 0 := Complex.slitPlane_ne_zero hslit2
  have hd1 : HasDerivAt (fun w : ℂ ↦ Complex.log (1 + w0 ^ 2 * w)) (w0 ^ 2 / (1 + w0 ^ 2 * z)) z :=
    (by simpa using ((hasDerivAt_id' z).const_mul (w0 ^ 2)).const_add 1 :
      HasDerivAt (fun w : ℂ ↦ 1 + w0 ^ 2 * w) (w0 ^ 2) z).clog hslit2
  have hd2 : HasDerivAt (fun w : ℂ ↦ Complex.log (1 + w0 * w)) (w0 / (1 + w0 * z)) z :=
    (by simpa using ((hasDerivAt_id' z).const_mul w0).const_add 1 :
      HasDerivAt (fun w : ℂ ↦ 1 + w0 * w) w0 z).clog hslit1
  refine ((hd1.sub hd2).const_mul (w0 ^ 2 - w0)⁻¹).congr_deriv ?_
  have hsub : w0 ^ 2 / (1 + w0 ^ 2 * z) - w0 / (1 + w0 * z) =
      (w0 ^ 2 - w0) / ((1 + w0 * z) * (1 + w0 ^ 2 * z)) := by
    field_simp [hne1, hne2]; ring
  rw [hsub, div_eq_mul_inv, inv_mul_cancel_left₀ hdiff_ne', one_sub_add_sq_eq_prod]

/-- On `Metric.ball (0 : ℂ) 1`, the derivative of `convexExtremal1D` equals `(1 - z + z ^ 2)⁻¹`. -/
theorem deriv_convexExtremal1D {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    deriv convexExtremal1D z = (1 - z + z ^ 2)⁻¹ :=
  (hasDerivAt_convexExtremal1D hz).deriv

/-- On `Metric.ball (0 : ℂ) 1`, the convex differential expression
`1 + z * f₁''(z) / f₁'(z)` of `convexExtremal1D` equals `(1 - z ^ 2) / (1 - z + z ^ 2)`. -/
theorem one_add_mul_deriv_div_convexExtremal1D {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 + z * deriv (deriv convexExtremal1D) z / deriv convexExtremal1D z =
      (1 - z ^ 2) / (1 - z + z ^ 2) := by
  have hev : deriv convexExtremal1D =ᶠ[𝓝 z] fun w : ℂ ↦ (1 - w + w ^ 2)⁻¹ :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun _ hw ↦ deriv_convexExtremal1D hw
  have hpoly : HasDerivAt (fun w : ℂ ↦ 1 - w + w ^ 2) (-1 + 2 * z) z := by
    have h1 : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := by
      simpa using (hasDerivAt_id' z).const_sub (1 : ℂ)
    exact (h1.add (hasDerivAt_pow 2 z)).congr_deriv (by ring)
  have hne : 1 - z + z ^ 2 ≠ 0 := one_sub_add_sq_ne_zero hz
  rw [hev.deriv_eq, (hpoly.fun_inv hne).deriv, deriv_convexExtremal1D hz]
  field_simp [hne]; ring

/-- Exact real-part identity for `(1 - z ^ 2) / (1 - z + z ^ 2)`:
`((1 - z ^ 2) / (1 - z + z ^ 2)).re = (1 - ‖z‖ ^ 2) * (1 + ‖z‖ ^ 2 - z.re) / ‖1 - z + z ^ 2‖ ^ 2`.
-/
theorem re_one_sub_sq_div_one_sub_add_sq (z : ℂ) :
    ((1 - z ^ 2) / (1 - z + z ^ 2)).re =
      (1 - ‖z‖ ^ 2) * (1 + ‖z‖ ^ 2 - z.re) / ‖1 - z + z ^ 2‖ ^ 2 := by
  rw [Complex.div_re, ← add_div, ← Complex.normSq_eq_norm_sq (1 - z + z ^ 2),
    ← Complex.normSq_eq_norm_sq z]
  congr 1
  simp [Complex.normSq_apply, sq]; ring

/-- Strict positivity of `((1 - z ^ 2) / (1 - z + z ^ 2)).re` throughout `Metric.ball (0 : ℂ) 1`.
-/
theorem re_one_sub_sq_div_one_sub_add_sq_pos {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    0 < ((1 - z ^ 2) / (1 - z + z ^ 2)).re := by
  rw [re_one_sub_sq_div_one_sub_add_sq]
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have h2 : 0 < 1 + ‖z‖ ^ 2 - z.re := by
    have hre : z.re ≤ ‖z‖ := Complex.re_le_norm z
    nlinarith [sq_nonneg (‖z‖ - 1 / 2)]
  have h3 : 0 < ‖1 - z + z ^ 2‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (one_sub_add_sq_ne_zero hz))
  exact div_pos (mul_pos h1 h2) h3

/-- The function `convexExtremal1D` belongs to the normalized convex analytic class
`Complex.IsConvexAnalytic` ($\mathcal{K}(\mathbb{U})$). -/
theorem isConvexAnalytic_convexExtremal1D : Complex.IsConvexAnalytic convexExtremal1D := by
  rw [Complex.isConvexAnalytic_iff, Complex.isNormalizedAnalytic_iff]
  refine ⟨⟨fun _ hz ↦ (hasDerivAt_convexExtremal1D hz).differentiableAt.differentiableWithinAt,
      by simp [convexExtremal1D_apply], ?_⟩, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · rw [deriv_convexExtremal1D (mem_ball_self one_pos)]; norm_num
  · rw [deriv_convexExtremal1D hz]; exact inv_ne_zero (one_sub_add_sq_ne_zero hz)
  · rw [one_add_mul_deriv_div_convexExtremal1D hz]
    exact re_one_sub_sq_div_one_sub_add_sq_pos hz

private lemma taylorCoeffZero_convexExtremal1D_two_three_four :
    Complex.taylorCoeffZero convexExtremal1D 2 = 1 / 2 ∧
      Complex.taylorCoeffZero convexExtremal1D 3 = 0 ∧
      Complex.taylorCoeffZero convexExtremal1D 4 = -1 / 4 := by
  let Q : ℂ → ℂ := fun z ↦ 1 - z + z ^ 2
  let ψ : ℂ → ℂ := deriv convexExtremal1D
  have hψ_diff : DifferentiableOn ℂ ψ (Metric.ball 0 1) :=
    isConvexAnalytic_convexExtremal1D.isNormalizedAnalytic.differentiableOn.deriv isOpen_ball
  have hQ_cd (n : ℕ) : ContDiffAt ℂ ↑n Q 0 :=
    ((contDiff_const.sub contDiff_id).add (contDiff_id.pow 2)).contDiffAt
  have hψ_cd (n : ℕ) : ContDiffAt ℂ ↑n ψ 0 :=
    (hψ_diff.contDiffOn isOpen_ball).contDiffAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have hprod_ev : (fun z ↦ Q z * ψ z) =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ (1 : ℂ) :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos)) fun z hz ↦ by
      dsimp only [Q, ψ]; rw [deriv_convexExtremal1D hz, mul_inv_cancel₀ (one_sub_add_sq_ne_zero hz)]
  have hQ0 : iteratedDeriv 0 Q 0 = 1 := by simp [Q]
  have hQ_deriv : ∀ z : ℂ, deriv Q z = -1 + 2 * z := fun z ↦
    ((((hasDerivAt_id' z).const_sub 1).add (hasDerivAt_pow 2 z)).congr_deriv (by ring)).deriv
  have hQ1 : iteratedDeriv 1 Q 0 = -1 := by rw [iteratedDeriv_one, hQ_deriv 0]; ring
  have hQ_d2 : ∀ z : ℂ, deriv (deriv Q) z = 2 := fun z ↦ by
    rw [funext hQ_deriv, (((hasDerivAt_id' z).const_mul 2).const_add (-1)).deriv]; ring
  have hQ2 : iteratedDeriv 2 Q 0 = 2 := by rw [iteratedDeriv_succ, iteratedDeriv_one, hQ_d2 0]
  have hQ3 : iteratedDeriv 3 Q 0 = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, funext hQ_d2, deriv_const]
  have hψ0 : iteratedDeriv 0 ψ 0 = 1 := by
    simp [ψ, isConvexAnalytic_convexExtremal1D.isNormalizedAnalytic.deriv_zero]
  have eq1 := hprod_ev.iteratedDeriv_eq 1
  have eq2 := hprod_ev.iteratedDeriv_eq 2
  have eq3 := hprod_ev.iteratedDeriv_eq 3
  rw [iteratedDeriv_fun_mul (hQ_cd 1) (hψ_cd 1), iteratedDeriv_const] at eq1
  rw [iteratedDeriv_fun_mul (hQ_cd 2) (hψ_cd 2), iteratedDeriv_const] at eq2
  rw [iteratedDeriv_fun_mul (hQ_cd 3) (hψ_cd 3), iteratedDeriv_const] at eq3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose,
    Nat.sub_zero, Nat.sub_self, show 3 - 1 = 2 from rfl, show 3 - 2 = 1 from rfl,
    hQ0, hQ1, hQ2, hQ3, hψ0] at eq1 eq2 eq3
  push_cast at eq1 eq2 eq3
  have hψ1 : iteratedDeriv 1 ψ 0 = 1 := by linear_combination eq1
  have hψ2 : iteratedDeriv 2 ψ 0 = 0 := by linear_combination eq2 + 2 * eq1
  have hψ3 : iteratedDeriv 3 ψ 0 = -6 := by linear_combination eq3 + 3 * eq2
  refine ⟨?_, ?_, ?_⟩
  · rw [Complex.taylorCoeffZero_two, iteratedDeriv_succ']; change iteratedDeriv 1 ψ 0 / 2 = _
    rw [hψ1]
  · rw [Complex.taylorCoeffZero_three, iteratedDeriv_succ']; change iteratedDeriv 2 ψ 0 / 6 = _
    rw [hψ2]; norm_num
  · rw [Complex.taylorCoeffZero_four, iteratedDeriv_succ']; change iteratedDeriv 3 ψ 0 / 24 = _
    rw [hψ3]; norm_num

/-- Second Maclaurin coefficient of `convexExtremal1D`: `a₂ = 1 / 2`. -/
theorem taylorCoeffZero_convexExtremal1D_two :
    Complex.taylorCoeffZero convexExtremal1D 2 = 1 / 2 :=
  taylorCoeffZero_convexExtremal1D_two_three_four.1

/-- Third Maclaurin coefficient of `convexExtremal1D`: `a₃ = 0`. -/
theorem taylorCoeffZero_convexExtremal1D_three :
    Complex.taylorCoeffZero convexExtremal1D 3 = 0 :=
  taylorCoeffZero_convexExtremal1D_two_three_four.2.1

/-- Fourth Maclaurin coefficient of `convexExtremal1D`: `a₄ = -1 / 4`. -/
theorem taylorCoeffZero_convexExtremal1D_four :
    Complex.taylorCoeffZero convexExtremal1D 4 = -1 / 4 :=
  taylorCoeffZero_convexExtremal1D_two_three_four.2.2

/-- Parameterized second Hankel functional of `convexExtremal1D`:
`paramHankel22 μ convexExtremal1D = -(μ : ℂ) / 8`. -/
theorem paramHankel22_convexExtremal1D (μ : ℝ) :
    paramHankel22 μ convexExtremal1D = -(μ : ℂ) / 8 := by
  rw [paramHankel22_def, taylorCoeffZero_convexExtremal1D_two,
    taylorCoeffZero_convexExtremal1D_three, taylorCoeffZero_convexExtremal1D_four]
  ring

/-- Classical second Hankel modulus of `convexExtremal1D`: `‖hankel22 convexExtremal1D‖ = 1 / 8`. -/
theorem norm_hankel22_convexExtremal1D : ‖hankel22 convexExtremal1D‖ = 1 / 8 := by
  rw [← paramHankel22_one, paramHankel22_convexExtremal1D]; norm_num

/-- The half-plane mapping `Complex.ruscheweyhKernel 1` ($z \mapsto z / (1 - z)$) belongs to
`Complex.IsConvexAnalytic` ($\mathcal{K}(\mathbb{U})$). -/
theorem isConvexAnalytic_ruscheweyhKernel_one :
    Complex.IsConvexAnalytic (Complex.ruscheweyhKernel 1) := by
  let g : ℂ → ℂ := fun z ↦ z / (1 - z)
  have h1z_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 - z ≠ 0 := fun z hz ↦
    Complex.slitPlane_ne_zero
      (Complex.one_sub_mem_slitPlane_iff.mpr (Complex.ball_zero_one_subset_slitPlaneOne hz))
  have hg_deriv : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt g ((1 - z) ^ 2)⁻¹ z := fun z hz ↦ by
    have hsub : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := by
      simpa using (hasDerivAt_id' z).const_sub (1 : ℂ)
    exact ((hasDerivAt_id' z).div hsub (h1z_ne z hz)).congr_deriv
      (by have := h1z_ne z hz; field_simp [this]; ring)
  have hg_conv : Complex.IsConvexAnalytic g := by
    rw [Complex.isConvexAnalytic_iff, Complex.isNormalizedAnalytic_iff]
    refine ⟨⟨fun _ hz ↦ (hg_deriv _ hz).differentiableAt.differentiableWithinAt,
        by simp [g], by simpa using (hg_deriv 0 (mem_ball_self one_pos)).deriv⟩,
      fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · rw [(hg_deriv z hz).deriv]; exact inv_ne_zero (pow_ne_zero 2 (h1z_ne z hz))
    · have hev : deriv g =ᶠ[𝓝 z] fun w : ℂ ↦ ((1 - w) ^ 2)⁻¹ :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun _ hw ↦ (hg_deriv _ hw).deriv
      have hd_sq : HasDerivAt (fun w : ℂ ↦ (1 - w) ^ 2) (-2 * (1 - z)) z := by
        have hsub : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := by
          simpa using (hasDerivAt_id' z).const_sub (1 : ℂ)
        exact (hsub.pow 2).congr_deriv (by ring)
      have hne := h1z_ne z hz
      rw [hev.deriv_eq, (hd_sq.fun_inv (pow_ne_zero 2 hne)).deriv, (hg_deriv z hz).deriv,
        show 1 + z * (-(-2 * (1 - z)) / ((1 - z) ^ 2) ^ 2) / ((1 - z) ^ 2)⁻¹ =
          Complex.cayleyCaratheodoryKernel z by
          rw [Complex.cayleyCaratheodoryKernel_apply]; field_simp [hne]; ring]
      exact Complex.isNormalizedCaratheodory_cayleyCaratheodoryKernel.re_pos hz
  refine hg_conv.congr fun z hz ↦ ?_
  rw [Complex.ruscheweyhKernel_apply, Complex.ofReal_one, Complex.cpow_neg_one]
  rfl

/-- Parameterized second Hankel functional of `Complex.ruscheweyhKernel 1`:
`paramHankel22 μ (Complex.ruscheweyhKernel 1) = (μ : ℂ) - 1`. -/
theorem paramHankel22_ruscheweyhKernel_one (μ : ℝ) :
    paramHankel22 μ (Complex.ruscheweyhKernel 1) = (μ : ℂ) - 1 := by
  have hc (n : ℕ) : Complex.taylorCoeffZero (Complex.ruscheweyhKernel 1) (n + 1) = 1 := by
    rw [Complex.taylorCoeffZero_ruscheweyhKernel_succ, ascPochhammer_eval_one,
      div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), Complex.ofReal_one]
  rw [paramHankel22_def, hc 1, hc 2, hc 3]; ring

/-- **One-dimensional parameterized convex Hankel bound.** For every `μ ∈ [0, 1]` and every
normalized convex function `F ∈ Complex.IsConvexAnalytic` ($\mathcal{K}(\mathbb{U})$),
`‖paramHankel22 μ F‖ ≤ max (1 / 9) (max (μ / 8) (1 - μ))`. -/
theorem norm_paramHankel22_convex_le {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    {F : ℂ → ℂ} (hF : Complex.IsConvexAnalytic F) :
    ‖paramHankel22 μ F‖ ≤ max (1 / 9) (max (μ / 8) (1 - μ)) := by
  have hnorm := hF.isNormalizedAnalytic
  let f : ℂ → ℂ := dslope F 0
  have hf_diff : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) := hnorm.differentiableOn_dslope
  have hf0 : f 0 = 1 := hnorm.dslope_zero
  have hF_eq : (fun w : ℂ ↦ f w • w) = F := funext fun w ↦ by
    change dslope F 0 w * w = F w
    rw [mul_comm, ← hnorm.eq_mul_dslope]
  have hKB : IsQuasiConvexTypeB (fun w : ℂ ↦ f w • w) := by
    rw [hF_eq]; exact isQuasiConvexTypeB_complex_iff.mpr hF
  have hl : ContinuousLinearMap.id ℂ ℂ ∈ supportFunctionals (1 : ℂ) :=
    (mem_supportFunctionals_complex_iff one_ne_zero).mpr fun w ↦ by simp
  rw [← norm_banachHankel22_complex μ F one_ne_zero hl, ← hF_eq]
  exact norm_banachHankel22_quasiConvex_smul_id_le hμ0 hμ1 hf_diff hf0 hKB 1 hl

/-- **Classical second Hankel determinant bound on $\mathcal{K}(\mathbb{U})$.** Every normalized
convex function `F ∈ Complex.IsConvexAnalytic` satisfies `‖hankel22 F‖ ≤ 1 / 8`. -/
theorem norm_hankel22_convex_le {F : ℂ → ℂ} (hF : Complex.IsConvexAnalytic F) :
    ‖hankel22 F‖ ≤ 1 / 8 := by
  rw [← paramHankel22_one]
  exact (norm_paramHankel22_convex_le zero_le_one le_rfl hF).trans_eq (by norm_num)

/-- **Sharpness of `norm_paramHankel22_convex_le`.** For every `μ : ℝ`, there exists
`F ∈ Complex.IsConvexAnalytic` attaining `‖paramHankel22 μ F‖ = max (1 / 9) (max (μ / 8) (1 - μ))`.
-/
theorem exists_isConvexAnalytic_norm_paramHankel22_eq (μ : ℝ) :
    ∃ F : ℂ → ℂ, Complex.IsConvexAnalytic F ∧
      ‖paramHankel22 μ F‖ = max (1 / 9) (max (μ / 8) (1 - μ)) := by
  rcases le_total μ (8 / 9) with hμ | hμ
  · refine ⟨Complex.ruscheweyhKernel 1, isConvexAnalytic_ruscheweyhKernel_one, ?_⟩
    rw [paramHankel22_ruscheweyhKernel_one,
      show (μ : ℂ) - 1 = -((1 - μ : ℝ) : ℂ) by push_cast; ring, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (by linarith), ← quasiConvexHankelBound_apply,
      quasiConvexHankelBound_eq_one_sub_of_le hμ]
  · refine ⟨convexExtremal1D, isConvexAnalytic_convexExtremal1D, ?_⟩
    rw [paramHankel22_convexExtremal1D,
      show -(μ : ℂ) / 8 = -((μ / 8 : ℝ) : ℂ) by push_cast; ring, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (by linarith), ← quasiConvexHankelBound_apply,
      quasiConvexHankelBound_eq_div_eight_of_ge hμ]

private lemma differentiableOn_iteratedDeriv_ball {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) :
    ∀ k : ℕ, DifferentiableOn ℂ (iteratedDeriv k g) (Metric.ball 0 1)
  | 0 => by simpa using hg
  | k + 1 => by
    rw [iteratedDeriv_succ]
    exact (differentiableOn_iteratedDeriv_ball hg k).deriv isOpen_ball

private lemma iteratedDeriv_comp_mul_ball {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) (c : ℂ) :
    ∀ (k : ℕ) {t : ℂ}, c * t ∈ Metric.ball (0 : ℂ) 1 →
      iteratedDeriv k (fun s : ℂ ↦ g (c * s)) t = c ^ k * iteratedDeriv k g (c * t)
  | 0, _, _ => by simp
  | k + 1, t, ht => by
    let U : Set ℂ := (fun s : ℂ ↦ c * s) ⁻¹' Metric.ball (0 : ℂ) 1
    have hU_open : IsOpen U := isOpen_ball.preimage (continuous_const.mul continuous_id)
    have hev : iteratedDeriv k (fun s : ℂ ↦ g (c * s)) =ᶠ[𝓝 t]
        fun s : ℂ ↦ c ^ k * iteratedDeriv k g (c * s) :=
      Filter.eventually_of_mem (hU_open.mem_nhds ht) fun s hs ↦
        iteratedDeriv_comp_mul_ball hg c k hs
    have hgk_at : HasDerivAt (iteratedDeriv k g) (iteratedDeriv (k + 1) g (c * t)) (c * t) := by
      rw [iteratedDeriv_succ]
      exact ((differentiableOn_iteratedDeriv_ball hg k).differentiableAt
        (isOpen_ball.mem_nhds ht)).hasDerivAt
    have hlin : HasDerivAt (fun s : ℂ ↦ c * s) c t := by
      simpa using (hasDerivAt_id' t).const_mul c
    have hcomp : HasDerivAt (fun s : ℂ ↦ c ^ k * iteratedDeriv k g (c * s))
        (c ^ k * (iteratedDeriv (k + 1) g (c * t) * c)) t :=
      (hgk_at.comp t hlin).const_mul (c ^ k)
    rw [iteratedDeriv_succ, hev.deriv_eq, hcomp.deriv, pow_succ]; ring

private lemma radialLift_scalar_iteratedFDeriv
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {L : X →L[ℂ] ℂ} (hL : ‖L‖ ≤ 1) {φ : ℂ → ℂ} (hφ : Complex.IsNormalizedAnalytic φ) (v : X) :
    let f : X → ℂ := fun w ↦ dslope φ 0 (L w)
    DifferentiableOn ℂ f (Metric.ball 0 1) ∧ f 0 = 1 ∧
      fderiv ℂ f 0 v = L v * Complex.taylorCoeffZero φ 2 ∧
      iteratedFDeriv ℂ 2 f 0 (fun _ ↦ v) / 2 = (L v) ^ 2 * Complex.taylorCoeffZero φ 3 ∧
      iteratedFDeriv ℂ 3 f 0 (fun _ ↦ v) / 6 = (L v) ^ 3 * Complex.taylorCoeffZero φ 4 := by
  intro f
  let g : ℂ → ℂ := dslope φ 0
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) := hφ.differentiableOn_dslope
  have hL_maps : MapsTo L (Metric.ball (0 : X) 1) (Metric.ball (0 : ℂ) 1) := fun w hw ↦ by
    rw [mem_ball_zero_iff] at hw ⊢
    exact (L.le_opNorm w).trans_lt ((mul_le_of_le_one_left (norm_nonneg w) hL).trans_lt hw)
  have hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1) :=
    hg_diff.comp L.differentiable.differentiableOn hL_maps
  have hf0 : f 0 = 1 := by dsimp only [f]; rw [map_zero, hφ.dslope_zero]
  have hg_coeff (k : ℕ) :
      iteratedDeriv k g 0 / (k.factorial : ℂ) = Complex.taylorCoeffZero φ (k + 1) := by
    have hmul : (fun w : ℂ ↦ w * g w) = φ := funext fun w ↦ (hφ.eq_mul_dslope w).symm
    have h1 := iteratedDeriv_mul_id_zero hg_diff k
    rw [hmul] at h1
    have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hkfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [Complex.taylorCoeffZero_def, h1, Nat.factorial_succ, Nat.cast_mul]
    field_simp [hk1, hkfac]
  have hf_iter (k : ℕ) :
      iteratedFDeriv ℂ k f 0 (fun _ ↦ v) / (k.factorial : ℂ) =
        (L v) ^ k * Complex.taylorCoeffZero φ (k + 1) := by
    rw [← hf_diff.iteratedDeriv_comp_smul_eq_iteratedFDeriv Metric.isOpen_ball
      (Metric.mem_ball_self zero_lt_one) v k,
      show (fun t : ℂ ↦ f (0 + t • v)) = fun t : ℂ ↦ g (L v * t) by
        ext t; simp [f, g, map_smul, smul_eq_mul, mul_comm],
      iteratedDeriv_comp_mul_ball hg_diff (L v) k (by simp), mul_zero, mul_div_assoc, hg_coeff k]
  have h1 := hf_iter 1
  have h2 := hf_iter 2
  have h3 := hf_iter 3
  simp only [Nat.factorial] at h1 h2 h3; push_cast at h1 h2 h3
  rw [div_one, pow_one, iteratedFDeriv_one_apply] at h1
  exact ⟨hf_diff, hf0, h1, h2, h3⟩

section RadialLiftHankel

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- Exact evaluation of `banachHankel22` on a one-dimensional radial lift `radialLift φ L` at any
nonzero `z : X` and `l ∈ supportFunctionals z`. -/
theorem banachHankel22_radialLift (μ : ℝ) {L : X →L[ℂ] ℂ} (hL : ‖L‖ ≤ 1)
    {φ : ℂ → ℂ} (hφ : Complex.IsNormalizedAnalytic φ) {z : X} (hz : z ≠ 0)
    {l : X →L[ℂ] ℂ} (hl : l ∈ supportFunctionals z) :
    banachHankel22 μ (radialLift φ L) z l =
      (L ((‖z‖ : ℂ)⁻¹ • z)) ^ 4 * paramHankel22 μ φ := by
  let z₀ : X := (‖z‖ : ℂ)⁻¹ • z
  obtain ⟨hf_diff, _, hd1, hd2, hd3⟩ := radialLift_scalar_iteratedFDeriv hL hφ z₀
  have hbh := banachHankel22_smul_id μ hf_diff hz hl
  dsimp only at hbh
  rw [radialLift_def, hbh, show (‖z‖ : ℂ)⁻¹ • z = z₀ from rfl, hd1, hd2, hd3, paramHankel22_def]
  ring

/-- **Ray sharpness of `norm_banachHankel22_one_quasiConvex_smul_id_le` (`μ = 1`).** For every unit
vector `u : X`, `l_u ∈ supportFunctionals u`, `r ∈ (0, 1)`, and
`l ∈ supportFunctionals ((r : ℂ) • u)`, the scalar map `f w := dslope convexExtremal1D 0 (l_u w)`
satisfies `DifferentiableOn ℂ f (Metric.ball 0 1)`, `f 0 = 1`,
`IsQuasiConvexTypeB (fun w ↦ f w • w)`, `(r : ℂ) • u ∈ Metric.ball 0 1`, and
`‖banachHankel22 1 (fun w ↦ f w • w) ((r : ℂ) • u) l‖ = 1 / 8`. -/
theorem norm_banachHankel22_one_radialLift_convexExtremal1D_eq
    {u : X} (hu : ‖u‖ = 1) {l_u : X →L[ℂ] ℂ} (hlu : l_u ∈ supportFunctionals u)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {l : X →L[ℂ] ℂ} (hl : l ∈ supportFunctionals ((r : ℂ) • u)) :
    let f : X → ℂ := fun w ↦ dslope convexExtremal1D 0 (l_u w)
    DifferentiableOn ℂ f (Metric.ball (0 : X) 1) ∧ f 0 = 1 ∧
      IsQuasiConvexTypeB (fun w : X ↦ f w • w) ∧
      (r : ℂ) • u ∈ Metric.ball (0 : X) 1 ∧
      ‖banachHankel22 1 (fun w : X ↦ f w • w) ((r : ℂ) • u) l‖ = 1 / 8 := by
  intro f
  obtain ⟨hlu_eval, hlu_norm⟩ := mem_supportFunctionals_iff.mp hlu
  obtain ⟨hf_diff, hf0, _, _, _⟩ :=
    radialLift_scalar_iteratedFDeriv hlu_norm.le
      isConvexAnalytic_convexExtremal1D.isNormalizedAnalytic u
  have hKB : IsQuasiConvexTypeB (fun w : X ↦ f w • w) := by
    rw [← radialLift_def]
    exact isQuasiConvexTypeB_radialLift hlu_norm.le isConvexAnalytic_convexExtremal1D
  have hru_norm : ‖(r : ℂ) • u‖ = r := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr0.le, hu, mul_one]
  have hru_mem : (r : ℂ) • u ∈ Metric.ball (0 : X) 1 := by rwa [mem_ball_zero_iff, hru_norm]
  have hru_ne : (r : ℂ) • u ≠ 0 := by rw [← norm_ne_zero_iff, hru_norm]; exact hr0.ne'
  have hz₀_eq : (‖(r : ℂ) • u‖ : ℂ)⁻¹ • ((r : ℂ) • u) = u := by
    rw [hru_norm, smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hr0.ne'), one_smul]
  refine ⟨hf_diff, hf0, hKB, hru_mem, ?_⟩
  rw [← radialLift_def,
    banachHankel22_radialLift 1 hlu_norm.le
      isConvexAnalytic_convexExtremal1D.isNormalizedAnalytic hru_ne hl,
    hz₀_eq, hlu_eval, hu, Complex.ofReal_one, one_pow, one_mul, paramHankel22_one,
    norm_hankel22_convexExtremal1D]

/-- **Full Banach-space sharpness.** On every nontrivial complex Banach space `X` and for every
`μ : ℝ`, there exist `f : X → ℂ`, a nonzero `z ∈ Metric.ball (0 : X) 1`, and
`l ∈ supportFunctionals z` satisfying all hypotheses of `norm_banachHankel22_quasiConvex_smul_id_le`
and attaining `‖banachHankel22 μ (fun w ↦ f w • w) z l‖ = max (1 / 9) (max (μ / 8) (1 - μ))`. -/
theorem exists_quasiConvex_smul_id_norm_banachHankel22_eq [Nontrivial X] (μ : ℝ) :
    ∃ (f : X → ℂ) (z : X) (l : X →L[ℂ] ℂ),
      DifferentiableOn ℂ f (Metric.ball (0 : X) 1) ∧ f 0 = 1 ∧
      IsQuasiConvexTypeB (fun w : X ↦ f w • w) ∧
      z ∈ Metric.ball (0 : X) 1 ∧ z ≠ 0 ∧ l ∈ supportFunctionals z ∧
      ‖banachHankel22 μ (fun w : X ↦ f w • w) z l‖ = max (1 / 9) (max (μ / 8) (1 - μ)) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : X)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let u : X := (‖v‖ : ℂ)⁻¹ • v
  have hu_norm : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hv_pos.ne']
  have hu_ne : u ≠ 0 := by rw [← norm_ne_zero_iff, hu_norm]; exact one_ne_zero
  obtain ⟨l_u, hlu⟩ := supportFunctionals_nonempty hu_ne
  obtain ⟨hlu_eval, hlu_norm⟩ := mem_supportFunctionals_iff.mp hlu
  obtain ⟨φ, hφ_conv, hφ_eq⟩ := exists_isConvexAnalytic_norm_paramHankel22_eq μ
  obtain ⟨hf_diff, hf0, _, _, _⟩ :=
    radialLift_scalar_iteratedFDeriv hlu_norm.le hφ_conv.isNormalizedAnalytic u
  let z : X := ((1 / 2 : ℝ) : ℂ) • u
  have hz_norm : ‖z‖ = 1 / 2 := by simp [z, norm_smul, hu_norm]
  have hz_mem : z ∈ Metric.ball (0 : X) 1 := by rw [mem_ball_zero_iff, hz_norm]; norm_num
  have hz_ne : z ≠ 0 := by rw [← norm_ne_zero_iff, hz_norm]; norm_num
  have hlz : l_u ∈ supportFunctionals z :=
    (mem_supportFunctionals_smul_pos hu_norm (by norm_num : (0 : ℝ) < 1 / 2)).mpr hlu
  have hz₀_eq : (‖z‖ : ℂ)⁻¹ • z = u := by
    rw [hz_norm]; dsimp only [z]; rw [smul_smul]; norm_num
  refine ⟨fun w ↦ dslope φ 0 (l_u w), z, l_u, hf_diff, hf0, ?_, hz_mem, hz_ne, hlz, ?_⟩
  · rw [← radialLift_def]; exact isQuasiConvexTypeB_radialLift hlu_norm.le hφ_conv
  · rw [← radialLift_def,
      banachHankel22_radialLift μ hlu_norm.le hφ_conv.isNormalizedAnalytic hz_ne hlz,
      hz₀_eq, hlu_eval, hu_norm, Complex.ofReal_one, one_pow, one_mul, hφ_eq]

end RadialLiftHankel

/-- **Explicit infinite-dimensional sharpness witness on $\ell^2(\mathbb{N}, \mathbb{C})$.**
For every `μ : ℝ`, using the basis unit vector `u = lp.single 2 0 1` and coordinate functional
`l_u = lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 0` in `lp (fun _ : ℕ ↦ ℂ) 2`, there exist an explicit radial
lift `f` and `z = (1 / 2 : ℂ) • u` attaining
`‖banachHankel22 μ (fun w ↦ f w • w) z l_u‖ = max (1 / 9) (max (μ / 8) (1 - μ))`. -/
theorem exists_lp_two_quasiConvex_smul_id_norm_banachHankel22_eq (μ : ℝ) :
    let u : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 0 1
    let l_u : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] ℂ := lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 0
    let z : lp (fun _ : ℕ ↦ ℂ) 2 := (1 / 2 : ℂ) • u
    ∃ f : lp (fun _ : ℕ ↦ ℂ) 2 → ℂ,
      DifferentiableOn ℂ f (Metric.ball (0 : lp (fun _ : ℕ ↦ ℂ) 2) 1) ∧ f 0 = 1 ∧
      IsQuasiConvexTypeB (fun w : lp (fun _ : ℕ ↦ ℂ) 2 ↦ f w • w) ∧
      z ∈ Metric.ball (0 : lp (fun _ : ℕ ↦ ℂ) 2) 1 ∧ l_u ∈ supportFunctionals z ∧
      ‖banachHankel22 μ (fun w ↦ f w • w) z l_u‖ = max (1 / 9) (max (μ / 8) (1 - μ)) := by
  intro u l_u z
  have hu_norm : ‖u‖ = 1 := by dsimp only [u]; rw [lp.norm_single (by norm_num), norm_one]
  have hlu_eval : l_u u = 1 := by change (lp.single 2 0 (1 : ℂ) : ℕ → ℂ) 0 = 1; simp
  have hlu_le : ‖l_u‖ ≤ 1 :=
    l_u.opNorm_le_bound zero_le_one fun w ↦ by
      simpa [l_u, lp.evalCLM] using lp.norm_apply_le_norm (by norm_num) w 0
  have hlu_norm : ‖l_u‖ = 1 := by
    refine le_antisymm hlu_le ?_
    have h1 : (1 : ℝ) = ‖l_u u‖ := by rw [hlu_eval, norm_one]
    have h2 := l_u.le_opNorm u; rw [hu_norm, mul_one] at h2; linarith
  have hlu_supp : l_u ∈ supportFunctionals u := by
    rw [mem_supportFunctionals_iff, hu_norm, Complex.ofReal_one]; exact ⟨hlu_eval, hlu_norm⟩
  have hz_eq : z = ((1 / 2 : ℝ) : ℂ) • u := by dsimp only [z]; push_cast; rfl
  have hlz : l_u ∈ supportFunctionals z := by
    rw [hz_eq]
    exact (mem_supportFunctionals_smul_pos hu_norm (by norm_num : (0 : ℝ) < 1 / 2)).mpr hlu_supp
  have hz_norm : ‖z‖ = 1 / 2 := by
    rw [hz_eq, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by norm_num), hu_norm, mul_one]
  have hz_mem : z ∈ Metric.ball (0 : lp (fun _ : ℕ ↦ ℂ) 2) 1 := by
    rw [mem_ball_zero_iff, hz_norm]; norm_num
  have hz_ne : z ≠ 0 := by rw [← norm_ne_zero_iff, hz_norm]; norm_num
  have hz₀_eq : (‖z‖ : ℂ)⁻¹ • z = u := by
    rw [hz_norm, hz_eq, smul_smul]; norm_num
  obtain ⟨φ, hφ_conv, hφ_eq⟩ := exists_isConvexAnalytic_norm_paramHankel22_eq μ
  obtain ⟨hf_diff, hf0, _, _, _⟩ :=
    radialLift_scalar_iteratedFDeriv hlu_le hφ_conv.isNormalizedAnalytic u
  refine ⟨fun w ↦ dslope φ 0 (l_u w), hf_diff, hf0, ?_, hz_mem, hlz, ?_⟩
  · rw [← radialLift_def]; exact isQuasiConvexTypeB_radialLift hlu_le hφ_conv
  · rw [← radialLift_def,
      banachHankel22_radialLift μ hlu_le hφ_conv.isNormalizedAnalytic hz_ne hlz,
      hz₀_eq, hlu_eval, one_pow, one_mul, hφ_eq]

end ConvexExtremalsAndSharpness

/-! ### Part 5: Polydisk vector Hankel bounds, erratum counterexamples, and sharpness -/

section PolydiskBounds

section BanachVectorBound

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- **Banach-space vector Hankel bound (locally biholomorphic form).** For every `μ ∈ [0, 1]`,
holomorphic `f : X → ℂ` on `Metric.ball (0 : X) 1` with `f 0 = 1` such that `w ↦ f w • w` belongs
to `IsQuasiConvexTypeBLoc`, and every `z : X`,
`‖polydiskHankelVec μ (fun w ↦ f w • w) z‖ ≤ max (1 / 9) (max (μ / 8) (1 - μ)) * ‖z‖ ^ 5`. -/
theorem norm_polydiskHankelVec_banach_quasiConvexLoc_smul_id_le
    {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    {f : X → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball (0 : X) 1)) (hf0 : f 0 = 1)
    (hF : IsQuasiConvexTypeBLoc (fun w : X ↦ f w • w)) (z : X) :
    ‖polydiskHankelVec μ (fun w : X ↦ f w • w) z‖ ≤
      max (1 / 9) (max (μ / 8) (1 - μ)) * ‖z‖ ^ 5 := by
  by_cases hz0 : z = 0
  · subst hz0; simp
  · obtain ⟨l, hl⟩ := supportFunctionals_nonempty hz0
    have hz_cne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz0)
    let z₀ : X := (‖z‖ : ℂ)⁻¹ • z
    have hz_eq : z = (‖z‖ : ℂ) • z₀ := by
      dsimp only [z₀]; rw [smul_smul, mul_inv_cancel₀ hz_cne, one_smul]
    have hscale (k : ℕ) : iteratedFDeriv ℂ k f 0 (fun _ ↦ z) =
        (‖z‖ : ℂ) ^ k * iteratedFDeriv ℂ k f 0 (fun _ ↦ z₀) := by
      conv_lhs => rw [hz_eq]
      simpa [smul_eq_mul] using
        (iteratedFDeriv ℂ k f 0).map_smul_univ (fun _ : Fin k ↦ (‖z‖ : ℂ)) (fun _ ↦ z₀)
    have hdf1 : fderiv ℂ f 0 z = (‖z‖ : ℂ) * fderiv ℂ f 0 z₀ := by
      have h := hscale 1; rwa [pow_one, iteratedFDeriv_one_apply, iteratedFDeriv_one_apply] at h
    have hbh := banachHankel22_smul_id μ hf hz0 hl
    dsimp only at hbh
    have hvec : polydiskHankelVec μ (fun w : X ↦ f w • w) z =
        (-(‖z‖ : ℂ) ^ 4 * banachHankel22 μ (fun w : X ↦ f w • w) z l) • z := by
      rw [polydiskHankelVec_smul_id μ hf z, hbh, show (‖z‖ : ℂ)⁻¹ • z = z₀ from rfl,
        hdf1, hscale 2, hscale 3]
      congr 1; ring
    rw [hvec, norm_smul, norm_mul, norm_neg, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg z),
      show ‖z‖ ^ 4 * ‖banachHankel22 μ (fun w ↦ f w • w) z l‖ * ‖z‖ =
        ‖banachHankel22 μ (fun w ↦ f w • w) z l‖ * ‖z‖ ^ 5 by ring]
    exact mul_le_mul_of_nonneg_right
      (norm_banachHankel22_quasiConvexLoc_smul_id_le hμ0 hμ1 hf hf0 hF z hl)
      (pow_nonneg (norm_nonneg z) 5)

/-- **Banach-space vector Hankel bound.** For every `μ ∈ [0, 1]`, holomorphic `f : X → ℂ` on
`Metric.ball (0 : X) 1` with `f 0 = 1` such that `w ↦ f w • w` belongs to `IsQuasiConvexTypeB`, and
every `z : X`,
`‖polydiskHankelVec μ (fun w ↦ f w • w) z‖ ≤ max (1 / 9) (max (μ / 8) (1 - μ)) * ‖z‖ ^ 5`. -/
theorem norm_polydiskHankelVec_banach_quasiConvex_smul_id_le
    {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    {f : X → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball (0 : X) 1)) (hf0 : f 0 = 1)
    (hF : IsQuasiConvexTypeB (fun w : X ↦ f w • w)) (z : X) :
    ‖polydiskHankelVec μ (fun w : X ↦ f w • w) z‖ ≤
      max (1 / 9) (max (μ / 8) (1 - μ)) * ‖z‖ ^ 5 :=
  norm_polydiskHankelVec_banach_quasiConvexLoc_smul_id_le hμ0 hμ1 hf hf0
    hF.isQuasiConvexTypeBLoc z

/-- Exact evaluation of `polydiskHankelVec` on a one-dimensional radial lift `radialLift φ L`. -/
theorem polydiskHankelVec_radialLift (μ : ℝ) {L : X →L[ℂ] ℂ} (hL : ‖L‖ ≤ 1)
    {φ : ℂ → ℂ} (hφ : Complex.IsNormalizedAnalytic φ) (z : X) :
    polydiskHankelVec μ (radialLift φ L) z = (-(L z) ^ 4 * paramHankel22 μ φ) • z := by
  obtain ⟨hf_diff, _, hd1, hd2, hd3⟩ := radialLift_scalar_iteratedFDeriv hL hφ z
  rw [radialLift_def, polydiskHankelVec_smul_id μ hf_diff z, hd1, hd2, hd3, paramHankel22_def]
  congr 1; ring

end BanachVectorBound

private lemma opNorm_proj_le_one {n : ℕ} (i₀ : Fin n) :
    ‖(ContinuousLinearMap.proj i₀ : (Fin n → ℂ) →L[ℂ] ℂ)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by
    simpa using norm_le_pi_norm w i₀

private lemma norm_pi_single_ofReal {n : ℕ} (i₀ : Fin n) {r : ℝ} (hr : 0 ≤ r) :
    ‖(Pi.single i₀ (r : ℂ) : Fin n → ℂ)‖ = r := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg hr).mpr fun j ↦ ?_) ?_
  · by_cases hj : j = i₀
    · subst hj; simp [Real.norm_of_nonneg hr]
    · simp [Pi.single_eq_of_ne hj, hr]
  · simpa [Real.norm_of_nonneg hr] using norm_le_pi_norm (Pi.single i₀ (r : ℂ) : Fin n → ℂ) i₀

/-- **Refutation of the `‖z‖ ^ 6` polydisk Hankel bound across all `n ≥ 1` and `μ : ℝ`.**
For every dimension `n ≥ 1` and every `μ : ℝ`, there exist a holomorphic scalar function
`f : (Fin n → ℂ) → ℂ` on `Metric.ball 0 1` with `f 0 = 1`, `IsQuasiConvexTypeB (fun w ↦ f w • w)`,
and `z ∈ Metric.ball (0 : Fin n → ℂ) 1` violating
`‖polydiskHankelVec μ (fun w ↦ f w • w) z‖ ≤ max (1 / 9) (max (μ / 8) (1 - μ)) * ‖z‖ ^ 6`. -/
theorem not_forall_polydiskHankelVec_quasiConvex_pow_six {n : ℕ} (hn : 1 ≤ n) (μ : ℝ) :
    ¬ ∀ (f : (Fin n → ℂ) → ℂ),
        DifferentiableOn ℂ f (Metric.ball (0 : Fin n → ℂ) 1) →
        f 0 = 1 →
        IsQuasiConvexTypeB (fun w : Fin n → ℂ ↦ f w • w) →
        ∀ z ∈ Metric.ball (0 : Fin n → ℂ) 1,
          ‖polydiskHankelVec μ (fun w : Fin n → ℂ ↦ f w • w) z‖ ≤
            max (1 / 9) (max (μ / 8) (1 - μ)) * ‖z‖ ^ 6 := by
  intro hall
  let i₀ : Fin n := ⟨0, hn⟩
  let L : (Fin n → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj i₀
  have hL : ‖L‖ ≤ 1 := opNorm_proj_le_one i₀
  obtain ⟨φ, hφ_conv, hφ_eq⟩ := exists_isConvexAnalytic_norm_paramHankel22_eq μ
  let z : Fin n → ℂ := Pi.single i₀ ((1 / 2 : ℝ) : ℂ)
  have hz_norm : ‖z‖ = 1 / 2 := norm_pi_single_ofReal i₀ (by norm_num)
  have hz_mem : z ∈ Metric.ball (0 : Fin n → ℂ) 1 := by rw [mem_ball_zero_iff, hz_norm]; norm_num
  obtain ⟨hf_diff, hf0, _, _, _⟩ :=
    radialLift_scalar_iteratedFDeriv hL hφ_conv.isNormalizedAnalytic z
  have hKB : IsQuasiConvexTypeB (fun w : Fin n → ℂ ↦ dslope φ 0 (L w) • w) := by
    rw [← radialLift_def]; exact isQuasiConvexTypeB_radialLift hL hφ_conv
  have hle := hall (fun w ↦ dslope φ 0 (L w)) hf_diff hf0 hKB z hz_mem
  have hLz : L z = ((1 / 2 : ℝ) : ℂ) := by simp [L, z]
  rw [← radialLift_def, polydiskHankelVec_radialLift μ hL hφ_conv.isNormalizedAnalytic z,
    norm_smul, norm_mul, norm_neg, norm_pow, hLz, Complex.norm_real,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), hφ_eq, hz_norm] at hle
  have hpos : 0 < max (1 / 9) (max (μ / 8) (1 - μ)) :=
    lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  linarith

/-- **Explicit two-dimensional counterexample (`n = 2`, `μ = 1`) to the `‖z‖ ^ 6` bound.**
For `f w := dslope convexExtremal1D 0 (w 0)` on `Fin 2 → ℂ` and
`z := Pi.single 0 (1 / 2 : ℂ) ∈ Metric.ball 0 1`, `w ↦ f w • w` belongs to `IsQuasiConvexTypeB`,
`‖polydiskHankelVec 1 (fun w ↦ f w • w) z‖ = 1 / 256`, and `(1 / 8) * ‖z‖ ^ 6 = 1 / 512 < 1 / 256`.
-/
theorem exists_polydisk_two_quasiConvex_gt_pow_six :
    let f : (Fin 2 → ℂ) → ℂ := fun w ↦ dslope convexExtremal1D 0 (w 0)
    let z : Fin 2 → ℂ := Pi.single 0 (1 / 2 : ℂ)
    DifferentiableOn ℂ f (Metric.ball (0 : Fin 2 → ℂ) 1) ∧ f 0 = 1 ∧
      IsQuasiConvexTypeB (fun w : Fin 2 → ℂ ↦ f w • w) ∧
      z ∈ Metric.ball (0 : Fin 2 → ℂ) 1 ∧
      ‖polydiskHankelVec 1 (fun w : Fin 2 → ℂ ↦ f w • w) z‖ = 1 / 256 ∧
      (1 / 8 : ℝ) * ‖z‖ ^ 6 = 1 / 512 ∧
      (1 / 8 : ℝ) * ‖z‖ ^ 6 < ‖polydiskHankelVec 1 (fun w : Fin 2 → ℂ ↦ f w • w) z‖ := by
  intro f z
  let L : (Fin 2 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj (0 : Fin 2)
  have hL : ‖L‖ ≤ 1 := opNorm_proj_le_one 0
  have hz_eq : z = Pi.single (0 : Fin 2) ((1 / 2 : ℝ) : ℂ) := by dsimp only [z]; push_cast; rfl
  have hz_norm : ‖z‖ = 1 / 2 := by rw [hz_eq]; exact norm_pi_single_ofReal 0 (by norm_num)
  have hz_mem : z ∈ Metric.ball (0 : Fin 2 → ℂ) 1 := by rw [mem_ball_zero_iff, hz_norm]; norm_num
  obtain ⟨hf_diff, hf0, _, _, _⟩ :=
    radialLift_scalar_iteratedFDeriv hL isConvexAnalytic_convexExtremal1D.isNormalizedAnalytic z
  have hf_eq : f = fun w ↦ dslope convexExtremal1D 0 (L w) := rfl
  have hKB : IsQuasiConvexTypeB (fun w : Fin 2 → ℂ ↦ f w • w) := by
    rw [hf_eq, ← radialLift_def]
    exact isQuasiConvexTypeB_radialLift hL isConvexAnalytic_convexExtremal1D
  have hval : ‖polydiskHankelVec 1 (fun w : Fin 2 → ℂ ↦ f w • w) z‖ = 1 / 256 := by
    rw [hf_eq, ← radialLift_def,
      polydiskHankelVec_radialLift 1 hL isConvexAnalytic_convexExtremal1D.isNormalizedAnalytic z,
      norm_smul, norm_mul, norm_neg, norm_pow, show L z = (1 / 2 : ℂ) by simp [L, z],
      paramHankel22_one, norm_hankel22_convexExtremal1D, hz_norm]
    norm_num
  have hpow6 : (1 / 8 : ℝ) * ‖z‖ ^ 6 = 1 / 512 := by rw [hz_norm]; norm_num
  exact ⟨hf_diff, hf0, hKB, hz_mem, hval, hpow6, by linarith⟩

/-- **Sharp repaired polydisk parameterized Hankel bound (`‖z‖ ^ 5`).** For any `n : ℕ`,
`μ ∈ [0, 1]`, holomorphic `f : (Fin n → ℂ) → ℂ` on `Metric.ball 0 1` with `f 0 = 1` such that
`w ↦ f w • w` belongs to `IsQuasiConvexTypeB` ($\mathcal{K}_B(\mathbb{U}^n)$), and any
`z : Fin n → ℂ`,
`‖polydiskHankelVec μ (fun w ↦ f w • w) z‖ ≤ max (1 / 9) (max (μ / 8) (1 - μ)) * ‖z‖ ^ 5`. -/
theorem norm_polydiskHankelVec_quasiConvex_smul_id_le {n : ℕ}
    {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    {f : (Fin n → ℂ) → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball (0 : Fin n → ℂ) 1))
    (hf0 : f 0 = 1) (hF : IsQuasiConvexTypeB (fun w : Fin n → ℂ ↦ f w • w))
    (z : Fin n → ℂ) :
    ‖polydiskHankelVec μ (fun w : Fin n → ℂ ↦ f w • w) z‖ ≤
      max (1 / 9) (max (μ / 8) (1 - μ)) * ‖z‖ ^ 5 :=
  norm_polydiskHankelVec_banach_quasiConvex_smul_id_le hμ0 hμ1 hf hf0 hF z

/-- **Unscaled polydisk parameterized Hankel bound on $\mathbb{U}^n$.** Under the hypotheses of
`norm_polydiskHankelVec_quasiConvex_smul_id_le`, every `z ∈ Metric.ball (0 : Fin n → ℂ) 1`
satisfies `‖polydiskHankelVec μ (fun w ↦ f w • w) z‖ ≤ max (1 / 9) (max (μ / 8) (1 - μ))`. -/
theorem norm_polydiskHankelVec_quasiConvex_smul_id_le_of_mem_ball {n : ℕ}
    {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    {f : (Fin n → ℂ) → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball (0 : Fin n → ℂ) 1))
    (hf0 : f 0 = 1) (hF : IsQuasiConvexTypeB (fun w : Fin n → ℂ ↦ f w • w))
    {z : Fin n → ℂ} (hz : z ∈ Metric.ball (0 : Fin n → ℂ) 1) :
    ‖polydiskHankelVec μ (fun w : Fin n → ℂ ↦ f w • w) z‖ ≤
      max (1 / 9) (max (μ / 8) (1 - μ)) := by
  have h5 : ‖z‖ ^ 5 ≤ 1 := pow_le_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz).le
  have hnn : 0 ≤ max (1 / 9) (max (μ / 8) (1 - μ)) :=
    (by norm_num : (0 : ℝ) ≤ 1 / 9).trans (le_max_left _ _)
  exact (norm_polydiskHankelVec_quasiConvex_smul_id_le hμ0 hμ1 hf hf0 hF z).trans
    (mul_le_of_le_one_right hnn h5)

/-- **Sharp repaired polydisk classical Hankel bound (`μ = 1`, `‖z‖ ^ 5`).** If
`f : (Fin n → ℂ) → ℂ` is holomorphic on `Metric.ball 0 1` with `f 0 = 1` and `w ↦ f w • w` belongs
to `IsQuasiConvexTypeB`, then `‖polydiskHankelVec 1 (fun w ↦ f w • w) z‖ ≤ (1 / 8) * ‖z‖ ^ 5` for
every `z : Fin n → ℂ`. -/
theorem norm_polydiskHankelVec_one_quasiConvex_smul_id_le {n : ℕ}
    {f : (Fin n → ℂ) → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball (0 : Fin n → ℂ) 1))
    (hf0 : f 0 = 1) (hF : IsQuasiConvexTypeB (fun w : Fin n → ℂ ↦ f w • w))
    (z : Fin n → ℂ) :
    ‖polydiskHankelVec 1 (fun w : Fin n → ℂ ↦ f w • w) z‖ ≤ (1 / 8) * ‖z‖ ^ 5 := by
  have h := norm_polydiskHankelVec_quasiConvex_smul_id_le zero_le_one le_rfl hf hf0 hF z
  have hmax : max (1 / 9 : ℝ) (max (1 / 8) (1 - 1)) = 1 / 8 := by norm_num
  rwa [hmax] at h

/-- **Unscaled polydisk classical Hankel bound (`μ = 1`) on $\mathbb{U}^n$.** Under the hypotheses
of `norm_polydiskHankelVec_one_quasiConvex_smul_id_le`, every `z ∈ Metric.ball (0 : Fin n → ℂ) 1`
satisfies `‖polydiskHankelVec 1 (fun w ↦ f w • w) z‖ ≤ 1 / 8`. -/
theorem norm_polydiskHankelVec_one_quasiConvex_smul_id_le_of_mem_ball {n : ℕ}
    {f : (Fin n → ℂ) → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball (0 : Fin n → ℂ) 1))
    (hf0 : f 0 = 1) (hF : IsQuasiConvexTypeB (fun w : Fin n → ℂ ↦ f w • w))
    {z : Fin n → ℂ} (hz : z ∈ Metric.ball (0 : Fin n → ℂ) 1) :
    ‖polydiskHankelVec 1 (fun w : Fin n → ℂ ↦ f w • w) z‖ ≤ 1 / 8 :=
  (norm_polydiskHankelVec_quasiConvex_smul_id_le_of_mem_ball zero_le_one le_rfl hf hf0 hF
    hz).trans_eq (by norm_num)

/-- **Coordinate-ray sharpness of `norm_polydiskHankelVec_one_quasiConvex_smul_id_le`.**
For any coordinate `i₀ : Fin n` and `r ∈ (0, 1)`, `f w := dslope convexExtremal1D 0 (w i₀)` and
`z := Pi.single i₀ (r : ℂ) ∈ Metric.ball 0 1` satisfy `DifferentiableOn ℂ f (Metric.ball 0 1)`,
`f 0 = 1`, `IsQuasiConvexTypeB (fun w ↦ f w • w)`, and
`‖polydiskHankelVec 1 (fun w ↦ f w • w) z‖ = (1 / 8) * ‖z‖ ^ 5`. -/
theorem norm_polydiskHankelVec_one_radialLift_convexExtremal1D_eq {n : ℕ} (i₀ : Fin n)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    let f : (Fin n → ℂ) → ℂ := fun w ↦ dslope convexExtremal1D 0 (w i₀)
    let z : Fin n → ℂ := Pi.single i₀ (r : ℂ)
    DifferentiableOn ℂ f (Metric.ball (0 : Fin n → ℂ) 1) ∧ f 0 = 1 ∧
      IsQuasiConvexTypeB (fun w : Fin n → ℂ ↦ f w • w) ∧
      z ∈ Metric.ball (0 : Fin n → ℂ) 1 ∧
      ‖polydiskHankelVec 1 (fun w : Fin n → ℂ ↦ f w • w) z‖ = (1 / 8) * ‖z‖ ^ 5 := by
  intro f z
  let L : (Fin n → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj i₀
  have hL : ‖L‖ ≤ 1 := opNorm_proj_le_one i₀
  have hz_norm : ‖z‖ = r := norm_pi_single_ofReal i₀ hr0.le
  have hz_mem : z ∈ Metric.ball (0 : Fin n → ℂ) 1 := by rwa [mem_ball_zero_iff, hz_norm]
  obtain ⟨hf_diff, hf0, _, _, _⟩ :=
    radialLift_scalar_iteratedFDeriv hL isConvexAnalytic_convexExtremal1D.isNormalizedAnalytic z
  have hf_eq : f = fun w ↦ dslope convexExtremal1D 0 (L w) := rfl
  refine ⟨hf_diff, hf0, ?_, hz_mem, ?_⟩
  · rw [hf_eq, ← radialLift_def]
    exact isQuasiConvexTypeB_radialLift hL isConvexAnalytic_convexExtremal1D
  · rw [hf_eq, ← radialLift_def,
      polydiskHankelVec_radialLift 1 hL isConvexAnalytic_convexExtremal1D.isNormalizedAnalytic z,
      norm_smul, norm_mul, norm_neg, norm_pow, show L z = (r : ℂ) by simp [L, z],
      Complex.norm_real, Real.norm_of_nonneg hr0.le, paramHankel22_one,
      norm_hankel22_convexExtremal1D, hz_norm]
    ring

/-- **Full polydisk sharpness.** For any `i₀ : Fin n`, `μ : ℝ`, and `r ∈ (0, 1)`, there exists a
holomorphic `f : (Fin n → ℂ) → ℂ` on `Metric.ball 0 1` with `f 0 = 1` and
`IsQuasiConvexTypeB (fun w ↦ f w • w)` attaining
`‖polydiskHankelVec μ (fun w ↦ f w • w) z‖ = max (1 / 9) (max (μ / 8) (1 - μ)) * ‖z‖ ^ 5` at
`z = Pi.single i₀ (r : ℂ) ∈ Metric.ball 0 1`. -/
theorem exists_polydisk_quasiConvex_norm_polydiskHankelVec_eq {n : ℕ} (i₀ : Fin n) (μ : ℝ)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    let z : Fin n → ℂ := Pi.single i₀ (r : ℂ)
    z ∈ Metric.ball (0 : Fin n → ℂ) 1 ∧
      ∃ f : (Fin n → ℂ) → ℂ,
        DifferentiableOn ℂ f (Metric.ball (0 : Fin n → ℂ) 1) ∧ f 0 = 1 ∧
        IsQuasiConvexTypeB (fun w : Fin n → ℂ ↦ f w • w) ∧
        ‖polydiskHankelVec μ (fun w : Fin n → ℂ ↦ f w • w) z‖ =
          max (1 / 9) (max (μ / 8) (1 - μ)) * ‖z‖ ^ 5 := by
  intro z
  let L : (Fin n → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj i₀
  have hL : ‖L‖ ≤ 1 := opNorm_proj_le_one i₀
  have hz_norm : ‖z‖ = r := norm_pi_single_ofReal i₀ hr0.le
  have hz_mem : z ∈ Metric.ball (0 : Fin n → ℂ) 1 := by rwa [mem_ball_zero_iff, hz_norm]
  obtain ⟨φ, hφ_conv, hφ_eq⟩ := exists_isConvexAnalytic_norm_paramHankel22_eq μ
  obtain ⟨hf_diff, hf0, _, _, _⟩ :=
    radialLift_scalar_iteratedFDeriv hL hφ_conv.isNormalizedAnalytic z
  refine ⟨hz_mem, fun w ↦ dslope φ 0 (L w), hf_diff, hf0, ?_, ?_⟩
  · rw [← radialLift_def]; exact isQuasiConvexTypeB_radialLift hL hφ_conv
  · rw [← radialLift_def, polydiskHankelVec_radialLift μ hL hφ_conv.isNormalizedAnalytic z,
      norm_smul, norm_mul, norm_neg, norm_pow, show L z = (r : ℂ) by simp [L, z],
      Complex.norm_real, Real.norm_of_nonneg hr0.le, hφ_eq, hz_norm]
    ring

end PolydiskBounds

end Papers.arxiv_2610_33031

end
