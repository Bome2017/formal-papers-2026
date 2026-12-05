module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasudevarao Allu, Shobhit Kumar, "The
   second and third Hankel determinants for starlike MA--Minda subclass associated to quadratic
   polynomials", arXiv:2604.09266, https://arxiv.org/abs/2604.09266. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.UnivalentFunctions.HankelDeterminant
public import PaperLib.Analysis.UnivalentFunctions.QuadraticDiscMax
public import Papers.arxiv_2604_09266.PhiProperties

import PaperLib.Analysis.Complex.PositiveRealPart
import PaperLib.Analysis.UnivalentFunctions.CaratheodoryFourCoeff
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Coefficient Relations, Carathéodory–Schwarz Parameterizations, and Rotational Invariance

This module formalizes the structural preliminaries in Section 3 of Allu and Kumar
(`arXiv:2604.09266`) needed for the sharp second and third Hankel determinant theorems:

- The Hankel determinant expansions `(3.1)` (`hankelDet_two_two`) and `(3.8)`
  (`hankelDet_three_one_grouped`).
- The repaired Kwon–Lecko–Sim / Libera–Złotkiewicz fourth-order Carathéodory parameterization
  under `(deriv p 0).im = 0` (`caratheodory_coeff_two_to_four_of_im_zero`).
- The Choi–Kim–Sugawa quadratic disc maximum bridge (`choiKimSugawa_max_le`,
  `choiKimSugawa_case_mul_nonneg`, `choiKimSugawa_greatest`).
- The Prokhorov–Szynal fourth-order Schwarz coefficient parameterization (`schwarz_coeff_param`)
  derived from `Complex.IsNormalizedCaratheodory.exists_coeff_one_to_four_repr`.
- Rotational invariance of `Complex.IsMaMindaStarlike` and the Hankel moduli `‖H₂(2)‖`,
  `‖H₃(1)‖`, together with rotation alignment `c₁ ≥ 0`.
- Coefficient relations `(3.2)` and the Schwarz-coefficient expressions `(3.3)` for `H₂(2)` and
  `(3.9)` for `144 * H₃(1)`.

## Main declarations

- `Papers.arxiv_2604_09266.hankelDet_two_two`,
  `Papers.arxiv_2604_09266.hankelDet_three_one_grouped`.
- `Papers.arxiv_2604_09266.caratheodory_coeff_two_to_four_of_im_zero`.
- `Papers.arxiv_2604_09266.choiKimSugawa_max_le`,
  `Papers.arxiv_2604_09266.choiKimSugawa_case_mul_nonneg`,
  `Papers.arxiv_2604_09266.choiKimSugawa_case_mul_nonneg_lt`,
  `Papers.arxiv_2604_09266.choiKimSugawa_case_mul_neg_first`,
  `Papers.arxiv_2604_09266.choiKimSugawa_case_mul_neg_second`,
  `Papers.arxiv_2604_09266.choiKimSugawa_case_mul_neg_otherwise`,
  `Papers.arxiv_2604_09266.choiKimSugawaR_case_first`,
  `Papers.arxiv_2604_09266.choiKimSugawaR_case_second`,
  `Papers.arxiv_2604_09266.choiKimSugawaR_case_otherwise`,
  `Papers.arxiv_2604_09266.choiKimSugawa_greatest`.
- `Papers.arxiv_2604_09266.schwarz_coeff_param_of_im_zero`,
  `Papers.arxiv_2604_09266.schwarz_coeff_param`.
- `Papers.arxiv_2604_09266.isMaMindaStarlike_rotateNormalized`,
  `Papers.arxiv_2604_09266.norm_taylorHankelDet_two_two_rotateNormalized`,
  `Papers.arxiv_2604_09266.norm_taylorHankelDet_three_one_rotateNormalized`,
  `Papers.arxiv_2604_09266.exists_schwarz_and_rotation_of_isMaMindaStarlike_quadPhi`.
- `Papers.arxiv_2604_09266.coeffs_of_logDerivNormalized_eq_quadPhi_comp`,
  `Papers.arxiv_2604_09266.hankelDet_two_two_eq_schwarz`,
  `Papers.arxiv_2604_09266.hankelDet_three_one_eq_schwarz`.

## Source correspondence

In `Gen_Bern_Starlike.tex`:
- Equations `(3.1)` and `(3.8)` (lines 559–571, 982–985): `hankelDet_two_two`,
  `hankelDet_three_one_grouped`.
- Lemma 1 (`\label{lemma2}`, lines 585–599, repaired with `(deriv p 0).im = 0`):
  `caratheodory_coeff_two_to_four_of_im_zero`.
- Lemma 2 (`\label{lemma3}`, lines 601–634, repaired Choi–Kim–Sugawa bridge):
  `choiKimSugawa_max_le`, `choiKimSugawa_case_mul_nonneg`, `choiKimSugawa_greatest`.
- Lemma 3 (`\label{lem:schwarz-param}`, lines 636–658):
  `schwarz_coeff_param_of_im_zero`, `schwarz_coeff_param`.
- Rotations (lines 676–680, 972–980): `isMaMindaStarlike_rotateNormalized`,
  `norm_taylorHankelDet_two_two_rotateNormalized`,
  `norm_taylorHankelDet_three_one_rotateNormalized`,
  `exists_schwarz_and_rotation_of_isMaMindaStarlike_quadPhi`.
- Equations `(3.2)`, `(3.3)`, `(3.9)` (lines 686–703, 987–999):
  `coeffs_of_logDerivNormalized_eq_quadPhi_comp`, `hankelDet_two_two_eq_schwarz`,
  `hankelDet_three_one_eq_schwarz`.

## Formalization Notes

Lemma 1 requires `(deriv p 0).im = 0` (`p₁ ∈ ℝ`) and Lemma 2
has two print typos (`C^2 - 1` vs `C^{-2} - 1` and `+|C|` vs `-|C|` in `R(A, B, C)`); see
`Papers/arxiv_2604_09266/Errata.lean` and `README.md#formalization-notes`.
-/

public section

open Complex Filter Metric Set Topology

namespace Papers.arxiv_2604_09266

/-! ### Hankel determinant expansions `(3.1)` and `(3.8)` -/

/-- Second Hankel determinant expansion `H₂(2)(f) = a₂ * a₄ - a₃ ^ 2`. -/
theorem hankelDet_two_two (f : ℂ → ℂ) :
    taylorHankelDet f 2 2 =
      taylorCoeffZero f 2 * taylorCoeffZero f 4 - taylorCoeffZero f 3 ^ 2 := by
  rw [taylorHankelDet_def, coeffHankelDet_two]

/-- Grouped expansion of the third Hankel determinant `H₃(1)(f)` when `deriv f 0 = 1`:
`H₃(1)(f) = a₃ (a₂ a₄ - a₃²) - a₄ (a₄ - a₂ a₃) + a₅ (a₃ - a₂²)`. -/
theorem hankelDet_three_one_grouped {f : ℂ → ℂ} (hf1 : deriv f 0 = 1) :
    taylorHankelDet f 3 1 =
      taylorCoeffZero f 3 * (taylorCoeffZero f 2 * taylorCoeffZero f 4 - taylorCoeffZero f 3 ^ 2) -
        taylorCoeffZero f 4 * (taylorCoeffZero f 4 - taylorCoeffZero f 2 * taylorCoeffZero f 3) +
        taylorCoeffZero f 5 * (taylorCoeffZero f 3 - taylorCoeffZero f 2 ^ 2) := by
  rw [taylorHankelDet_three_one_of_normalized hf1]
  ring

/-! ### Repaired Lemma 1 and Lemma 2 -/

private lemma im_zero_conj_eq {z : ℂ} (him : z.im = 0) : starRingEnd ℂ z = z := by
  have hz : z = (z.re : ℂ) := by
    simpa [him] using (Complex.re_add_im z).symm
  conv_lhs => rw [hz, conj_ofReal]
  exact hz.symm

private lemma im_zero_norm_sq_eq {z : ℂ} (him : z.im = 0) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z ^ 2 := by
  have hz : z = (z.re : ℂ) := by
    simpa [him] using (Complex.re_add_im z).symm
  have hns : ‖z‖ ^ 2 = z.re ^ 2 := by
    conv_lhs => rw [hz, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hns, Complex.ofReal_pow, ← hz]

/-- Fourth-order Kwon–Lecko–Sim / Libera–Złotkiewicz Carathéodory parameterization under a
real first coefficient: for `p ∈ Complex.IsNormalizedCaratheodory` with `(deriv p 0).im = 0`,
there exist `γ, η, ρ : ℂ` in the closed unit disc satisfying the unconjugated fourth-order
coefficient formulas for `2 p₂`, `4 p₃`, and `8 p₄`. -/
theorem caratheodory_coeff_two_to_four_of_im_zero {p : ℂ → ℂ}
    (hp : IsNormalizedCaratheodory p) (him : (deriv p 0).im = 0) :
    ∃ γ η ρ : ℂ, ‖γ‖ ≤ 1 ∧ ‖η‖ ≤ 1 ∧ ‖ρ‖ ≤ 1 ∧
      2 * taylorCoeffZero p 2 =
        taylorCoeffZero p 1 ^ 2 + γ * (4 - taylorCoeffZero p 1 ^ 2) ∧
      4 * taylorCoeffZero p 3 =
        taylorCoeffZero p 1 ^ 3 + 2 * (4 - taylorCoeffZero p 1 ^ 2) * taylorCoeffZero p 1 * γ -
          (4 - taylorCoeffZero p 1 ^ 2) * taylorCoeffZero p 1 * γ ^ 2 +
          2 * (4 - taylorCoeffZero p 1 ^ 2) * ((1 - ‖γ‖ ^ 2 : ℝ) : ℂ) * η ∧
      8 * taylorCoeffZero p 4 =
        taylorCoeffZero p 1 ^ 4 +
          (4 - taylorCoeffZero p 1 ^ 2) * γ *
            (taylorCoeffZero p 1 ^ 2 * (γ ^ 2 - 3 * γ + 3) + 4 * γ) -
          4 * (4 - taylorCoeffZero p 1 ^ 2) * ((1 - ‖γ‖ ^ 2 : ℝ) : ℂ) *
            (taylorCoeffZero p 1 * (γ - 1) * η + starRingEnd ℂ γ * η ^ 2 -
              ((1 - ‖η‖ ^ 2 : ℝ) : ℂ) * ρ) := by
  obtain ⟨t₁, t₂, t₃, t₄, _, ht₂, ht₃, ht₄, h1, h2, h3, h4⟩ :=
    hp.exists_coeff_one_to_four_repr
  have ht1_im : t₁.im = 0 := by
    have h := congrArg Complex.im h1
    rw [taylorCoeffZero_one, him] at h
    simp only [mul_im, re_ofNat, im_ofNat, zero_mul, add_zero] at h
    linarith
  have ht1_conj : starRingEnd ℂ t₁ = t₁ := im_zero_conj_eq ht1_im
  have ht1_norm : ((‖t₁‖ ^ 2 : ℝ) : ℂ) = t₁ ^ 2 := im_zero_norm_sq_eq ht1_im
  have h1_sub : ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) = 1 - t₁ ^ 2 := by
    rw [Complex.ofReal_sub, Complex.ofReal_one, ht1_norm]
  refine ⟨t₂, t₃, t₄, ht₂, ht₃, ht₄, ?_, ?_, ?_⟩
  · rw [h1, h2, h1_sub]
    ring
  · rw [h1, h3, h1_sub, ht1_conj]
    ring
  · rw [h1, h4, h1_sub, ht1_conj, ht1_norm]
    ring

/-- Choi–Kim–Sugawa quadratic disc maximum bound: pointwise upper bound on the closed unit disc
by `Complex.choiKimSugawaY`. -/
theorem choiKimSugawa_max_le (A B C : ℝ) {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    ‖(A : ℂ) + (B : ℂ) * z + (C : ℂ) * z ^ 2‖ + 1 - ‖z‖ ^ 2 ≤ choiKimSugawaY A B C :=
  norm_quad_add_one_sub_norm_sq_le_choiKimSugawaY A B C hz

/-- Boundary branch of `Complex.choiKimSugawaY A B C` when `A * C ≥ 0` and
`2 * (1 - |C|) ≤ |B|`. -/
theorem choiKimSugawa_case_mul_nonneg {A B C : ℝ} (hAC : 0 ≤ A * C)
    (hB : 2 * (1 - |C|) ≤ |B|) :
    choiKimSugawaY A B C = |A| + |B| + |C| :=
  choiKimSugawaY_of_mul_nonneg_of_ge hAC hB

/-- Greatest-value characterization of `Complex.choiKimSugawaY A B C` on the closed unit disc.
-/
theorem choiKimSugawa_greatest (A B C : ℝ) :
    IsGreatest ((fun z : ℂ ↦ ‖(A : ℂ) + (B : ℂ) * z + (C : ℂ) * z ^ 2‖ + 1 - ‖z‖ ^ 2) ''
      Metric.closedBall (0 : ℂ) 1) (choiKimSugawaY A B C) :=
  isGreatest_norm_quad_closedBall A B C

/-- Second branch of `Complex.choiKimSugawaY A B C` when `A * C ≥ 0` and
`|B| < 2 * (1 - |C|)`. -/
theorem choiKimSugawa_case_mul_nonneg_lt {A B C : ℝ} (hAC : 0 ≤ A * C)
    (hB : |B| < 2 * (1 - |C|)) :
    choiKimSugawaY A B C = 1 + |A| + B ^ 2 / (4 * (1 - |C|)) :=
  choiKimSugawaY_of_mul_nonneg_of_lt hAC hB

/-- First branch of `Complex.choiKimSugawaY A B C` when `A * C < 0` using
`C ^ (-2 : ℤ) - 1`. -/
theorem choiKimSugawa_case_mul_neg_first {A B C : ℝ} (hAC : A * C < 0)
    (h₁ : -4 * A * C * (C ^ (-2 : ℤ) - 1) ≤ B ^ 2) (h₂ : |B| < 2 * (1 - |C|)) :
    choiKimSugawaY A B C = 1 - |A| + B ^ 2 / (4 * (1 - |C|)) :=
  choiKimSugawaY_of_mul_neg_of_first hAC h₁ h₂

/-- Second branch of `Complex.choiKimSugawaY A B C` when `A * C < 0` using
`C ^ (-2 : ℤ) - 1`. -/
theorem choiKimSugawa_case_mul_neg_second {A B C : ℝ} (hAC : A * C < 0)
    (h : B ^ 2 < min (4 * (1 + |C|) ^ 2) (-4 * A * C * (C ^ (-2 : ℤ) - 1))) :
    choiKimSugawaY A B C = 1 + |A| + B ^ 2 / (4 * (1 + |C|)) :=
  choiKimSugawaY_of_mul_neg_of_second hAC h

/-- Fallback branch of `Complex.choiKimSugawaY A B C` when `A * C < 0`, reducing to
`Complex.choiKimSugawaR A B C`. -/
theorem choiKimSugawa_case_mul_neg_otherwise {A B C : ℝ} (hAC : A * C < 0)
    (h₁ : ¬ (-4 * A * C * (C ^ (-2 : ℤ) - 1) ≤ B ^ 2 ∧ |B| < 2 * (1 - |C|)))
    (h₂ : min (4 * (1 + |C|) ^ 2) (-4 * A * C * (C ^ (-2 : ℤ) - 1)) ≤ B ^ 2) :
    choiKimSugawaY A B C = choiKimSugawaR A B C :=
  choiKimSugawaY_of_mul_neg_of_otherwise hAC h₁ h₂

/-- First boundary branch of `Complex.choiKimSugawaR A B C`, yielding `|A| + |B| - |C|`. -/
theorem choiKimSugawaR_case_first {A B C : ℝ} (h : |C| * (|B| + 4 * |A|) ≤ |A * B|) :
    choiKimSugawaR A B C = |A| + |B| - |C| :=
  choiKimSugawaR_of_le_first h

/-- Second boundary branch of `Complex.choiKimSugawaR A B C`. -/
theorem choiKimSugawaR_case_second {A B C : ℝ} (hAC : A * C < 0)
    (h : |A * B| ≤ |C| * (|B| - 4 * |A|)) :
    choiKimSugawaR A B C = -|A| + |B| + |C| :=
  choiKimSugawaR_of_le_second hAC h

/-- Interior branch of `Complex.choiKimSugawaR A B C`. -/
theorem choiKimSugawaR_case_otherwise {A B C : ℝ} (h₁ : |A * B| < |C| * (|B| + 4 * |A|))
    (h₂ : |C| * (|B| - 4 * |A|) < |A * B|) :
    choiKimSugawaR A B C = (|A| + |C|) * Real.sqrt (1 - B ^ 2 / (4 * A * C)) :=
  choiKimSugawaR_of_otherwise h₁ h₂

/-! ### Lemma 3: Prokhorov–Szynal parameterization -/

private lemma taylorCoeffZero_one_add {w : ℂ → ℂ} {k : ℕ} (hk : 1 ≤ k) :
    taylorCoeffZero (fun z ↦ 1 + w z) k = taylorCoeffZero w k := by
  simp only [taylorCoeffZero_def, iteratedDeriv_const_add hk]

private lemma taylorCoeffZero_one_sub {w : ℂ → ℂ} {k : ℕ} (hk : 1 ≤ k) :
    taylorCoeffZero (fun z ↦ 1 - w z) k = -taylorCoeffZero w k := by
  simp only [taylorCoeffZero_def, sub_eq_add_neg, iteratedDeriv_const_add hk,
    iteratedDeriv_fun_neg]
  ring

/-- Fourth-order Prokhorov–Szynal parameterization of Schwarz map coefficients: for every
Schwarz map `w` whose first coefficient `c₁ = taylorCoeffZero w 1` is real (`c₁.im = 0`), there
exist `γ, η, ρ : ℂ` with `‖γ‖, ‖η‖, ‖ρ‖ ≤ 1` expressing `c₂, c₃, c₄` explicitly. -/
theorem schwarz_coeff_param_of_im_zero {w : ℂ → ℂ} (hw : IsSchwarzMap w)
    (him : (taylorCoeffZero w 1).im = 0) :
    ∃ γ η ρ : ℂ, ‖γ‖ ≤ 1 ∧ ‖η‖ ≤ 1 ∧ ‖ρ‖ ≤ 1 ∧
      taylorCoeffZero w 2 = (1 - taylorCoeffZero w 1 ^ 2) * γ ∧
      taylorCoeffZero w 3 =
        (1 - taylorCoeffZero w 1 ^ 2) *
          (η * ((1 - ‖γ‖ ^ 2 : ℝ) : ℂ) - taylorCoeffZero w 1 * γ ^ 2) ∧
      taylorCoeffZero w 4 =
        (1 - taylorCoeffZero w 1 ^ 2) *
          (taylorCoeffZero w 1 ^ 2 * γ ^ 3 -
            ((1 - ‖γ‖ ^ 2 : ℝ) : ℂ) *
              (2 * taylorCoeffZero w 1 * γ * η + starRingEnd ℂ γ * η ^ 2) +
            ((1 - ‖γ‖ ^ 2 : ℝ) : ℂ) * ((1 - ‖η‖ ^ 2 : ℝ) : ℂ) * ρ) := by
  let p : ℂ → ℂ := fun z ↦ (1 + w z) / (1 - w z)
  have hp : IsNormalizedCaratheodory p := by
    refine isNormalizedCaratheodory_iff_exists_schwarz.mpr
      ⟨w, hw.differentiableOn, hw.map_zero, fun z hz ↦ hw.norm_le_norm hz, fun z _ ↦ rfl⟩
  obtain ⟨t₁, t₂, t₃, t₄, _, ht₂, ht₃, ht₄, hp1, hp2, hp3, hp4⟩ :=
    hp.exists_coeff_one_to_four_repr
  have hp_an : AnalyticAt ℂ p 0 :=
    (isCaratheodoryOnDisc_iff.mp (isNormalizedCaratheodory_iff.mp hp).1).1.analyticAt
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have hw_an : AnalyticAt ℂ w 0 :=
    hw.differentiableOn.analyticAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have hD_an : AnalyticAt ℂ (fun z ↦ 1 - w z) 0 := analyticAt_const.sub hw_an
  have hev : (fun z ↦ (1 - w z) * p z) =ᶠ[𝓝 (0 : ℂ)] fun z ↦ 1 + w z := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with z hz
    have h1w : 1 - w z ≠ 0 := by
      have hw1 : ‖w z‖ < 1 := mem_ball_zero_iff.mp (hw.mapsTo hz)
      intro h0
      have heq1 : w z = 1 := by linear_combination -h0
      rw [heq1, norm_one] at hw1
      exact lt_irrefl (1 : ℝ) hw1
    dsimp only [p]
    exact mul_div_cancel₀ _ h1w
  have hD0 : taylorCoeffZero (fun z ↦ 1 - w z) 0 = 1 := by
    simp [taylorCoeffZero_zero, hw.map_zero]
  have hp0 : taylorCoeffZero p 0 = 1 := by
    simp [taylorCoeffZero_zero, (isNormalizedCaratheodory_iff.mp hp).2]
  have hrel : ∀ k : ℕ, 1 ≤ k →
      ∑ j ∈ Finset.range (k + 1),
          taylorCoeffZero (fun z ↦ 1 - w z) j * taylorCoeffZero p (k - j) =
        taylorCoeffZero w k := fun k hk ↦ by
    have h1 : taylorCoeffZero (fun z ↦ (1 - w z) * p z) k =
        taylorCoeffZero (fun z ↦ 1 + w z) k := by
      simp only [taylorCoeffZero_def, hev.iteratedDeriv_eq k]
    rw [taylorCoeffZero_mul_of_analyticAt hD_an hp_an k, taylorCoeffZero_one_add hk] at h1
    exact h1
  have hr1 := hrel 1 le_rfl
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hr1
  simp only [Nat.sub_zero, Nat.sub_self, hD0, hp0, taylorCoeffZero_one_sub (by decide : 1 ≤ 1)]
    at hr1
  have hc1_eq : taylorCoeffZero w 1 = t₁ := by
    rw [hp1] at hr1
    linear_combination -hr1 / 2
  have ht1_im : t₁.im = 0 := by
    rw [← hc1_eq]
    exact him
  have ht1_conj : starRingEnd ℂ t₁ = t₁ := im_zero_conj_eq ht1_im
  have ht1_norm : ((‖t₁‖ ^ 2 : ℝ) : ℂ) = t₁ ^ 2 := im_zero_norm_sq_eq ht1_im
  have h1_sub : ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) = 1 - t₁ ^ 2 := by
    rw [Complex.ofReal_sub, Complex.ofReal_one, ht1_norm]
  have hr2 := hrel 2 (by decide)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add] at hr2
  simp only [Nat.sub_zero, show (2 - 1 : ℕ) = 1 by rfl, Nat.sub_self, hD0, hp0,
    taylorCoeffZero_one_sub (by decide : 1 ≤ 1),
    taylorCoeffZero_one_sub (by decide : 1 ≤ 2)] at hr2
  have hc2_eq : taylorCoeffZero w 2 = (1 - t₁ ^ 2) * t₂ := by
    rw [h1_sub] at hp2
    rw [hc1_eq, hp1, hp2] at hr2
    linear_combination -hr2 / 2
  have hr3 := hrel 3 (by decide)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add] at hr3
  simp only [Nat.sub_zero, show (3 - 1 : ℕ) = 2 by rfl, show (3 - 2 : ℕ) = 1 by rfl, Nat.sub_self,
    hD0, hp0, taylorCoeffZero_one_sub (by decide : 1 ≤ 1),
    taylorCoeffZero_one_sub (by decide : 1 ≤ 2),
    taylorCoeffZero_one_sub (by decide : 1 ≤ 3)] at hr3
  have hc3_eq : taylorCoeffZero w 3 =
      (1 - t₁ ^ 2) * (t₃ * ((1 - ‖t₂‖ ^ 2 : ℝ) : ℂ) - t₁ * t₂ ^ 2) := by
    rw [h1_sub, ht1_conj] at hp3
    rw [h1_sub] at hp2
    rw [hc1_eq, hc2_eq, hp1, hp2, hp3] at hr3
    linear_combination -hr3 / 2
  have hr4 := hrel 4 (by decide)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hr4
  simp only [Nat.sub_zero, show (4 - 1 : ℕ) = 3 by rfl, show (4 - 2 : ℕ) = 2 by rfl,
    show (4 - 3 : ℕ) = 1 by rfl, Nat.sub_self, hD0, hp0,
    taylorCoeffZero_one_sub (by decide : 1 ≤ 1), taylorCoeffZero_one_sub (by decide : 1 ≤ 2),
    taylorCoeffZero_one_sub (by decide : 1 ≤ 3), taylorCoeffZero_one_sub (by decide : 1 ≤ 4)] at hr4
  have hc4_eq : taylorCoeffZero w 4 =
      (1 - t₁ ^ 2) *
        (t₁ ^ 2 * t₂ ^ 3 -
          ((1 - ‖t₂‖ ^ 2 : ℝ) : ℂ) * (2 * t₁ * t₂ * t₃ + starRingEnd ℂ t₂ * t₃ ^ 2) +
          ((1 - ‖t₂‖ ^ 2 : ℝ) : ℂ) * ((1 - ‖t₃‖ ^ 2 : ℝ) : ℂ) * t₄) := by
    rw [h1_sub, ht1_conj, ht1_norm] at hp4
    rw [h1_sub, ht1_conj] at hp3
    rw [h1_sub] at hp2
    rw [hc1_eq, hc2_eq, hc3_eq, hp1, hp2, hp3, hp4] at hr4
    linear_combination -hr4 / 2
  refine ⟨t₂, t₃, t₄, ht₂, ht₃, ht₄, ?_, ?_, ?_⟩
  · rw [hc2_eq, hc1_eq]
  · rw [hc3_eq, hc1_eq]
  · rw [hc4_eq, hc1_eq]

/-- Fourth-order Prokhorov–Szynal parameterization of Schwarz map coefficients when `c₁ ≥ 0`
(`(taylorCoeffZero w 1).im = 0` and `0 ≤ (taylorCoeffZero w 1).re`). -/
theorem schwarz_coeff_param {w : ℂ → ℂ} (hw : IsSchwarzMap w)
    (hc1 : (taylorCoeffZero w 1).im = 0 ∧ 0 ≤ (taylorCoeffZero w 1).re) :
    ∃ γ η ρ : ℂ, ‖γ‖ ≤ 1 ∧ ‖η‖ ≤ 1 ∧ ‖ρ‖ ≤ 1 ∧
      taylorCoeffZero w 2 = (1 - taylorCoeffZero w 1 ^ 2) * γ ∧
      taylorCoeffZero w 3 =
        (1 - taylorCoeffZero w 1 ^ 2) *
          (η * ((1 - ‖γ‖ ^ 2 : ℝ) : ℂ) - taylorCoeffZero w 1 * γ ^ 2) ∧
      taylorCoeffZero w 4 =
        (1 - taylorCoeffZero w 1 ^ 2) *
          (taylorCoeffZero w 1 ^ 2 * γ ^ 3 -
            ((1 - ‖γ‖ ^ 2 : ℝ) : ℂ) *
              (2 * taylorCoeffZero w 1 * γ * η + starRingEnd ℂ γ * η ^ 2) +
            ((1 - ‖γ‖ ^ 2 : ℝ) : ℂ) * ((1 - ‖η‖ ^ 2 : ℝ) : ℂ) * ρ) :=
  schwarz_coeff_param_of_im_zero hw hc1.1

/-! ### Rotational invariance and Schwarz-map alignment -/

private lemma norm_exp_I_mul_ofReal (θ : ℝ) : ‖Complex.exp (I * (θ : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma rotateNormalized_eq_conj_unit (θ : ℝ) (f : ℂ → ℂ) :
    rotateNormalized θ f =
      fun z ↦ (Complex.exp (I * (θ : ℂ)))⁻¹ * f (Complex.exp (I * (θ : ℂ)) * z) := by
  ext z
  rw [rotateNormalized_apply, ← Complex.exp_neg]
  congr 2
  ring

/-- Action of `Complex.rotateNormalized θ` on the `(n + 1)`-st Taylor coefficient at `0`. -/
theorem taylorCoeffZero_rotateNormalized_succ {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    (θ : ℝ) (n : ℕ) :
    taylorCoeffZero (rotateNormalized θ f) (n + 1) =
      Complex.exp (I * (θ : ℂ)) ^ n * taylorCoeffZero f (n + 1) := by
  rw [rotateNormalized_eq_conj_unit]
  exact hf.taylorCoeffZero_conj_unit (norm_exp_I_mul_ofReal θ) n

/-- Rotational invariance of `‖taylorHankelDet f 2 2‖` under `Complex.rotateNormalized`. -/
theorem norm_taylorHankelDet_two_two_rotateNormalized {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    (θ : ℝ) :
    ‖taylorHankelDet (rotateNormalized θ f) 2 2‖ = ‖taylorHankelDet f 2 2‖ := by
  have heq :
      taylorHankelDet (rotateNormalized θ f) 2 2 =
        Complex.exp (I * (θ : ℂ)) ^ 4 * taylorHankelDet f 2 2 := by
    rw [hankelDet_two_two, hankelDet_two_two,
      taylorCoeffZero_rotateNormalized_succ hf θ 1,
      taylorCoeffZero_rotateNormalized_succ hf θ 2,
      taylorCoeffZero_rotateNormalized_succ hf θ 3]
    ring
  rw [heq, norm_mul, norm_pow, norm_exp_I_mul_ofReal, one_pow, one_mul]

/-- Rotational invariance of `‖taylorHankelDet f 3 1‖` under `Complex.rotateNormalized`. -/
theorem norm_taylorHankelDet_three_one_rotateNormalized {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    (θ : ℝ) :
    ‖taylorHankelDet (rotateNormalized θ f) 3 1‖ = ‖taylorHankelDet f 3 1‖ := by
  have hnorm_rot : IsNormalizedAnalytic (rotateNormalized θ f) := by
    rw [rotateNormalized_eq_conj_unit]
    exact hf.conj_unit (norm_exp_I_mul_ofReal θ)
  have heq :
      taylorHankelDet (rotateNormalized θ f) 3 1 =
        Complex.exp (I * (θ : ℂ)) ^ 6 * taylorHankelDet f 3 1 := by
    rw [taylorHankelDet_three_one_of_normalized hnorm_rot.deriv_zero,
      taylorHankelDet_three_one_of_normalized hf.deriv_zero,
      taylorCoeffZero_rotateNormalized_succ hf θ 1,
      taylorCoeffZero_rotateNormalized_succ hf θ 2,
      taylorCoeffZero_rotateNormalized_succ hf θ 3,
      taylorCoeffZero_rotateNormalized_succ hf θ 4]
    ring
  rw [heq, norm_mul, norm_pow, norm_exp_I_mul_ofReal, one_pow, one_mul]

/-- Invariance of `Complex.IsMaMindaStarlike Φ` under normalized rotation
`Complex.rotateNormalized θ`. -/
theorem isMaMindaStarlike_rotateNormalized {Φ f : ℂ → ℂ} (hf : IsMaMindaStarlike Φ f)
    (θ : ℝ) : IsMaMindaStarlike Φ (rotateNormalized θ f) := by
  let u : ℂ := Complex.exp (I * (θ : ℂ))
  have hu : ‖u‖ = 1 := norm_exp_I_mul_ofReal θ
  have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (hu.symm ▸ one_ne_zero)
  let g : ℂ → ℂ := fun z ↦ u⁻¹ * f (u * z)
  have hg_eq : rotateNormalized θ f = g := rotateNormalized_eq_conj_unit θ f
  rw [hg_eq]
  have hg_norm : IsNormalizedAnalytic g := hf.isNormalizedAnalytic.conj_unit hu
  have hmaps : MapsTo (fun z : ℂ ↦ u * z) (Metric.ball 0 1) (Metric.ball 0 1) := fun z hz ↦ by
    rw [mem_ball_zero_iff, norm_mul, hu, one_mul]
    exact mem_ball_zero_iff.mp hz
  have hdslope_eq : ∀ z : ℂ, dslope g 0 z = dslope f 0 (u * z) := fun z ↦ by
    by_cases hz : z = 0
    · subst hz
      rw [mul_zero, dslope_same, dslope_same, hg_norm.deriv_zero,
        hf.isNormalizedAnalytic.deriv_zero]
    · have huz : u * z ≠ 0 := mul_ne_zero hu0 hz
      rw [hg_norm.dslope_eq_div hz, hf.isNormalizedAnalytic.dslope_eq_div huz]
      dsimp only [g]
      field_simp [hu0, hz]
  have hdslope_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope g 0 z ≠ 0 := fun z hz ↦ by
    rw [hdslope_eq z]
    exact hf.dslope_ne_zero (hmaps hz)
  have hderiv_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv g z = deriv f (u * z) := fun z hz ↦ by
    have hfd : HasDerivAt f (deriv f (u * z)) (u * z) :=
      (hf.isNormalizedAnalytic.differentiableOn.differentiableAt
        (isOpen_ball.mem_nhds (hmaps hz))).hasDerivAt
    have hlin : HasDerivAt (fun w : ℂ ↦ u * w) u z := by
      simpa using (hasDerivAt_id z).const_mul u
    have hgd : HasDerivAt g (u⁻¹ * (deriv f (u * z) * u)) z := (hfd.comp z hlin).const_mul u⁻¹
    rw [hgd.deriv]
    field_simp [hu0]
  have hlog_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      logDerivNormalized g z = logDerivNormalized f (u * z) := fun z hz ↦ by
    rw [hg_norm.logDerivNormalized_eq_deriv_div_dslope hz (hdslope_ne z hz),
      hf.isNormalizedAnalytic.logDerivNormalized_eq_deriv_div_dslope (hmaps hz)
        (hf.dslope_ne_zero (hmaps hz)),
      hderiv_eq z hz, hdslope_eq z]
  obtain ⟨ω₀, hω₀, hsub₀⟩ := isSubordinate_iff.mp hf.isSubordinate
  let ω : ℂ → ℂ := fun z ↦ ω₀ (u * z)
  have hω_diff : DifferentiableOn ℂ ω (Metric.ball 0 1) :=
    hω₀.differentiableOn.comp ((differentiableOn_const u).mul differentiableOn_id) hmaps
  have hω_maps : MapsTo ω (Metric.ball 0 1) (Metric.ball 0 1) := fun z hz ↦
    hω₀.mapsTo (hmaps hz)
  have hω_zero : ω 0 = 0 := by
    dsimp only [ω]
    rw [mul_zero, hω₀.map_zero]
  have hω : IsSchwarzMap ω := isSchwarzMap_iff.mpr ⟨hω_diff, hω_maps, hω_zero⟩
  refine isMaMindaStarlike_iff.mpr ⟨hg_norm, hdslope_ne, isSubordinate_iff.mpr ⟨ω, hω, ?_⟩⟩
  intro z hz
  rw [hlog_eq z hz, hsub₀ (hmaps hz)]
  rfl

/-- Rotation alignment for `Complex.IsMaMindaStarlike (quadPhi t) f`: there exist `θ : ℝ` and a
Schwarz map `ω` for `rotateNormalized θ f` with real nonnegative first coefficient
`c₁ = ‖c₁‖ ∈ [0, 1]` and equal Hankel moduli `‖H₂(2)‖` and `‖H₃(1)‖`. -/
theorem exists_schwarz_and_rotation_of_isMaMindaStarlike_quadPhi (t : ℝ) {f : ℂ → ℂ}
    (hf : IsMaMindaStarlike (quadPhi t) f) :
    ∃ (θ : ℝ) (ω : ℂ → ℂ),
      IsMaMindaStarlike (quadPhi t) (rotateNormalized θ f) ∧
      IsSchwarzMap ω ∧
      Set.EqOn (logDerivNormalized (rotateNormalized θ f)) (quadPhi t ∘ ω) (Metric.ball 0 1) ∧
      (taylorCoeffZero ω 1).im = 0 ∧
      0 ≤ (taylorCoeffZero ω 1).re ∧
      (taylorCoeffZero ω 1).re ≤ 1 ∧
      ‖taylorHankelDet (rotateNormalized θ f) 2 2‖ = ‖taylorHankelDet f 2 2‖ ∧
      ‖taylorHankelDet (rotateNormalized θ f) 3 1‖ = ‖taylorHankelDet f 3 1‖ := by
  obtain ⟨ω₀, hω₀, hsub₀⟩ := isSubordinate_iff.mp hf.isSubordinate
  let c₁ : ℂ := taylorCoeffZero ω₀ 1
  let θ : ℝ := -Complex.arg c₁
  let u : ℂ := Complex.exp (I * (θ : ℂ))
  have hu : ‖u‖ = 1 := norm_exp_I_mul_ofReal θ
  have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (hu.symm ▸ one_ne_zero)
  have hmaps : MapsTo (fun z : ℂ ↦ u * z) (Metric.ball 0 1) (Metric.ball 0 1) := fun z hz ↦ by
    rw [mem_ball_zero_iff, norm_mul, hu, one_mul]
    exact mem_ball_zero_iff.mp hz
  let g : ℂ → ℂ := rotateNormalized θ f
  let ω : ℂ → ℂ := fun z ↦ ω₀ (u * z)
  have hg_star : IsMaMindaStarlike (quadPhi t) g := isMaMindaStarlike_rotateNormalized hf θ
  have hω_diff : DifferentiableOn ℂ ω (Metric.ball 0 1) :=
    hω₀.differentiableOn.comp ((differentiableOn_const u).mul differentiableOn_id) hmaps
  have hω_maps : MapsTo ω (Metric.ball 0 1) (Metric.ball 0 1) := fun z hz ↦
    hω₀.mapsTo (hmaps hz)
  have hω : IsSchwarzMap ω := isSchwarzMap_iff.mpr ⟨hω_diff, hω_maps, by simp [ω, hω₀.map_zero]⟩
  have hlog_eq : Set.EqOn (logDerivNormalized g) (quadPhi t ∘ ω) (Metric.ball 0 1) := by
    intro z hz
    have hf_norm := hf.isNormalizedAnalytic
    have hg_eq : g = fun w ↦ u⁻¹ * f (u * w) := rotateNormalized_eq_conj_unit θ f
    have hg_norm : IsNormalizedAnalytic g := hg_star.isNormalizedAnalytic
    have hdslope_eq : dslope g 0 z = dslope f 0 (u * z) := by
      rw [hg_eq]
      by_cases hz0 : z = 0
      · subst hz0
        rw [mul_zero, dslope_same, dslope_same, (hf_norm.conj_unit hu).deriv_zero,
          hf_norm.deriv_zero]
      · rw [(hf_norm.conj_unit hu).dslope_eq_div hz0,
            hf_norm.dslope_eq_div (mul_ne_zero hu0 hz0)]
        field_simp [hu0, hz0]
    have hderiv_eq : deriv g z = deriv f (u * z) := by
      rw [hg_eq]
      have hfd : HasDerivAt f (deriv f (u * z)) (u * z) :=
        (hf_norm.differentiableOn.differentiableAt
          (isOpen_ball.mem_nhds (hmaps hz))).hasDerivAt
      have hlin : HasDerivAt (fun w : ℂ ↦ u * w) u z := by
        simpa using (hasDerivAt_id z).const_mul u
      have hgd : HasDerivAt (fun w ↦ u⁻¹ * f (u * w)) (u⁻¹ * (deriv f (u * z) * u)) z :=
        (hfd.comp z hlin).const_mul u⁻¹
      rw [hgd.deriv]
      field_simp [hu0]
    rw [hg_norm.logDerivNormalized_eq_deriv_div_dslope hz (hg_star.dslope_ne_zero hz),
      hderiv_eq, hdslope_eq,
      ← hf_norm.logDerivNormalized_eq_deriv_div_dslope (hmaps hz) (hf.dslope_ne_zero (hmaps hz)),
      hsub₀ (hmaps hz)]
    rfl
  have hc1_ω : taylorCoeffZero ω 1 = ((‖c₁‖ : ℝ) : ℂ) := by
    have hω0d : HasDerivAt ω₀ (deriv ω₀ 0) (u * 0) := by
      rw [mul_zero]
      exact (hω₀.differentiableOn.differentiableAt
        (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt
    have hlin : HasDerivAt (fun w : ℂ ↦ u * w) u 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul u
    have hωd : HasDerivAt ω (deriv ω₀ 0 * u) 0 := hω0d.comp 0 hlin
    have hd : deriv ω 0 = u * deriv ω₀ 0 := by
      rw [hωd.deriv, mul_comm]
    rw [taylorCoeffZero_one, hd, ← taylorCoeffZero_one ω₀]
    change u * c₁ = ((‖c₁‖ : ℝ) : ℂ)
    have hpolar : (‖c₁‖ : ℂ) * Complex.exp ((Complex.arg c₁ : ℂ) * I) = c₁ :=
      Complex.norm_mul_exp_arg_mul_I c₁
    calc
      u * c₁ = Complex.exp (-(Complex.arg c₁ : ℂ) * I) *
          ((‖c₁‖ : ℂ) * Complex.exp ((Complex.arg c₁ : ℂ) * I)) := by
            rw [hpolar]
            dsimp only [u, θ]
            congr 1
            push_cast
            ring
      _ = (‖c₁‖ : ℂ) * (Complex.exp (-(Complex.arg c₁ : ℂ) * I) *
          Complex.exp ((Complex.arg c₁ : ℂ) * I)) := by ring
      _ = (‖c₁‖ : ℂ) := by
            rw [← Complex.exp_add, show -(Complex.arg c₁ : ℂ) * I + (Complex.arg c₁ : ℂ) * I = 0
              by ring, Complex.exp_zero, mul_one]
  refine ⟨θ, ω, hg_star, hω, hlog_eq, ?_, ?_, ?_,
    norm_taylorHankelDet_two_two_rotateNormalized hf.isNormalizedAnalytic θ,
    norm_taylorHankelDet_three_one_rotateNormalized hf.isNormalizedAnalytic θ⟩
  · rw [hc1_ω, Complex.ofReal_im]
  · rw [hc1_ω, Complex.ofReal_re]
    exact norm_nonneg _
  · rw [hc1_ω, Complex.ofReal_re]
    exact hω₀.norm_taylorCoeffZero_le_one 1

/-! ### Coefficient relations `(3.2)`, `(3.3)`, and `(3.9)` -/

private lemma taylorCoeffZero_sq_of_zero {w : ℂ → ℂ} (hw_an : AnalyticAt ℂ w 0)
    (hw0 : w 0 = 0) :
    taylorCoeffZero (fun z ↦ w z ^ 2) 0 = 0 ∧
      taylorCoeffZero (fun z ↦ w z ^ 2) 1 = 0 ∧
      taylorCoeffZero (fun z ↦ w z ^ 2) 2 = taylorCoeffZero w 1 ^ 2 ∧
      taylorCoeffZero (fun z ↦ w z ^ 2) 3 = 2 * taylorCoeffZero w 1 * taylorCoeffZero w 2 ∧
      taylorCoeffZero (fun z ↦ w z ^ 2) 4 =
        2 * taylorCoeffZero w 1 * taylorCoeffZero w 3 + taylorCoeffZero w 2 ^ 2 := by
  have hsq : (fun z ↦ w z ^ 2) = fun z ↦ w z * w z := funext fun z ↦ sq (w z)
  rw [hsq]
  have hw0c : taylorCoeffZero w 0 = 0 := by rw [taylorCoeffZero_zero, hw0]
  have hmul : ∀ n : ℕ, taylorCoeffZero (fun z ↦ w z * w z) n =
      ∑ k ∈ Finset.range (n + 1), taylorCoeffZero w k * taylorCoeffZero w (n - k) :=
    taylorCoeffZero_mul_of_analyticAt hw_an hw_an
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hmul 0, Finset.sum_range_one, Nat.sub_zero, hw0c, mul_zero]
  · rw [hmul 1, Finset.sum_range_succ, Finset.sum_range_one, Nat.sub_zero, Nat.sub_self, hw0c]
    ring
  · rw [hmul 2, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.sub_zero, show (2 - 1 : ℕ) = 1 by rfl, Nat.sub_self, hw0c]
    ring
  · rw [hmul 3, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [Nat.sub_zero, show (3 - 1 : ℕ) = 2 by rfl, show (3 - 2 : ℕ) = 1 by rfl,
      Nat.sub_self, hw0c]
    ring
  · rw [hmul 4, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.sub_zero, show (4 - 1 : ℕ) = 3 by rfl, show (4 - 2 : ℕ) = 2 by rfl,
      show (4 - 3 : ℕ) = 1 by rfl, Nat.sub_self, hw0c]
    ring

private lemma taylorCoeffZero_deriv_eq (f : ℂ → ℂ) (n : ℕ) :
    taylorCoeffZero (deriv f) n = ((n + 1 : ℕ) : ℂ) * taylorCoeffZero f (n + 1) := by
  rw [taylorCoeffZero_def, taylorCoeffZero_def, ← iteratedDeriv_succ', Nat.factorial_succ]
  push_cast
  have hn_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hn1_ne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  field_simp [hn_ne, hn1_ne]

/-- Coefficient relations expressing `a₂, a₃, a₄, a₅` of `f` in terms of `c₁, c₂, c₃, c₄` of
the subordinate Schwarz map `ω` for `logDerivNormalized f = quadPhi t ∘ ω` on
`Metric.ball (0 : ℂ) 1`. -/
theorem coeffs_of_logDerivNormalized_eq_quadPhi_comp {f ω : ℂ → ℂ} {t : ℝ}
    (hf : IsMaMindaStarlike (quadPhi t) f) (hω : IsSchwarzMap ω)
    (heq : Set.EqOn (logDerivNormalized f) (quadPhi t ∘ ω) (Metric.ball 0 1)) :
    let c₁ := taylorCoeffZero ω 1
    let c₂ := taylorCoeffZero ω 2
    let c₃ := taylorCoeffZero ω 3
    let c₄ := taylorCoeffZero ω 4
    taylorCoeffZero f 2 = c₁ ∧
    taylorCoeffZero f 3 = (1 / 2 : ℂ) * ((1 + (t : ℂ)) * c₁ ^ 2 + c₂) ∧
    taylorCoeffZero f 4 =
      (1 / 6 : ℂ) * ((1 + 3 * (t : ℂ)) * c₁ ^ 3 + (3 + 4 * (t : ℂ)) * c₁ * c₂ + 2 * c₃) ∧
    taylorCoeffZero f 5 =
      (1 / 24 : ℂ) *
        ((1 + 6 * (t : ℂ) + 3 * (t : ℂ) ^ 2) * c₁ ^ 4 + 2 * (3 + 11 * (t : ℂ)) * c₁ ^ 2 * c₂ +
          (3 + 6 * (t : ℂ)) * c₂ ^ 2 + 4 * (2 + 3 * (t : ℂ)) * c₁ * c₃ + 6 * c₄) := by
  have hf_norm := hf.isNormalizedAnalytic
  have hf_an : AnalyticAt ℂ f 0 :=
    hf_norm.differentiableOn.analyticAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have hdf_an : AnalyticAt ℂ (deriv f) 0 := hf_an.deriv
  have hω_an : AnalyticAt ℂ ω 0 :=
    hω.differentiableOn.analyticAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  let Φ : ℂ → ℂ := fun z ↦ 1 + ω z + (t : ℂ) * ω z ^ 2
  have hΦ_an : AnalyticAt ℂ Φ 0 :=
    (analyticAt_const.add hω_an).add (analyticAt_const.mul (hω_an.pow 2))
  have hev_id : (fun z ↦ z * deriv f z) =ᶠ[𝓝 (0 : ℂ)] fun z ↦ f z * Φ z := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with z hz
    have hlog := hf_norm.logDerivNormalized_eq_deriv_div_dslope hz (hf.dslope_ne_zero hz)
    have hsub := heq hz
    rw [Function.comp_apply, quadPhi_apply] at hsub
    have hdf : deriv f z = dslope f 0 z * Φ z := by
      dsimp only [Φ]
      rw [← hsub, hlog, mul_div_cancel₀ _ (hf.dslope_ne_zero hz)]
    have hfz : f z = z * dslope f 0 z := hf_norm.eq_mul_dslope z
    rw [hdf, hfz]
    ring
  have hcoeff_rec : ∀ n : ℕ,
      ((n + 1 : ℕ) : ℂ) * taylorCoeffZero f (n + 1) =
        ∑ k ∈ Finset.range (n + 2), taylorCoeffZero f k * taylorCoeffZero Φ (n + 1 - k) :=
    fun n ↦ by
      have hL : taylorCoeffZero (fun z ↦ z * deriv f z) (n + 1) =
          ((n + 1 : ℕ) : ℂ) * taylorCoeffZero f (n + 1) := by
        rw [taylorCoeffZero_id_mul hdf_an n, taylorCoeffZero_deriv_eq]
      have hR : taylorCoeffZero (fun z ↦ f z * Φ z) (n + 1) =
          ∑ k ∈ Finset.range (n + 2), taylorCoeffZero f k * taylorCoeffZero Φ (n + 1 - k) :=
        taylorCoeffZero_mul_of_analyticAt hf_an hΦ_an (n + 1)
      have heq_tc : taylorCoeffZero (fun z ↦ z * deriv f z) (n + 1) =
          taylorCoeffZero (fun z ↦ f z * Φ z) (n + 1) := by
        simp only [taylorCoeffZero_def, hev_id.iteratedDeriv_eq (n + 1)]
      rw [← hL, ← hR, heq_tc]
  obtain ⟨hsq0, hsq1, hsq2, hsq3, hsq4⟩ := taylorCoeffZero_sq_of_zero hω_an hω.map_zero
  have hΦ0 : taylorCoeffZero Φ 0 = 1 := by
    simp [Φ, taylorCoeffZero_zero, hω.map_zero]
  have hΦ_ge : ∀ k : ℕ, 1 ≤ k →
      taylorCoeffZero Φ k = taylorCoeffZero ω k + (t : ℂ) * taylorCoeffZero (fun z ↦ ω z ^ 2) k :=
    fun k hk ↦ by
      have hadd_an : AnalyticAt ℂ (fun z ↦ 1 + ω z) 0 := analyticAt_const.add hω_an
      have hmul_an : AnalyticAt ℂ (fun z ↦ (t : ℂ) * ω z ^ 2) 0 :=
        analyticAt_const.mul (hω_an.pow 2)
      simp only [taylorCoeffZero_def, Φ]
      rw [iteratedDeriv_fun_add hadd_an.contDiffAt hmul_an.contDiffAt, add_div,
        iteratedDeriv_const_add hk, iteratedDeriv_const_mul_field]
      ring
  have hΦ1 : taylorCoeffZero Φ 1 = taylorCoeffZero ω 1 := by
    rw [hΦ_ge 1 le_rfl, hsq1, mul_zero, add_zero]
  have hΦ2 : taylorCoeffZero Φ 2 = taylorCoeffZero ω 2 + (t : ℂ) * taylorCoeffZero ω 1 ^ 2 := by
    rw [hΦ_ge 2 (by decide), hsq2]
  have hΦ3 : taylorCoeffZero Φ 3 =
      taylorCoeffZero ω 3 + 2 * (t : ℂ) * taylorCoeffZero ω 1 * taylorCoeffZero ω 2 := by
    rw [hΦ_ge 3 (by decide), hsq3]
    ring
  have hΦ4 : taylorCoeffZero Φ 4 =
      taylorCoeffZero ω 4 +
        (t : ℂ) * (2 * taylorCoeffZero ω 1 * taylorCoeffZero ω 3 + taylorCoeffZero ω 2 ^ 2) := by
    rw [hΦ_ge 4 (by decide), hsq4]
  have ha0 : taylorCoeffZero f 0 = 0 := hf_norm.taylorCoeffZero_eq_zero
  have ha1 : taylorCoeffZero f 1 = 1 := hf_norm.taylorCoeffZero_eq_one
  have hr1 := hcoeff_rec 1
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hr1
  simp only [Nat.sub_zero, show (2 - 1 : ℕ) = 1 by rfl, Nat.sub_self, ha0, ha1, hΦ0, hΦ1,
    zero_mul, one_mul, mul_one, zero_add] at hr1
  have ha2 : taylorCoeffZero f 2 = taylorCoeffZero ω 1 := by
    push_cast at hr1
    linear_combination hr1
  have hr2 := hcoeff_rec 2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    at hr2
  simp only [Nat.sub_zero, show (3 - 1 : ℕ) = 2 by rfl, show (3 - 2 : ℕ) = 1 by rfl, Nat.sub_self,
    ha0, ha1, hΦ0, hΦ1, hΦ2, ha2, zero_mul, one_mul, mul_one, zero_add] at hr2
  have ha3 : taylorCoeffZero f 3 =
      (1 / 2 : ℂ) * ((1 + (t : ℂ)) * taylorCoeffZero ω 1 ^ 2 + taylorCoeffZero ω 2) := by
    push_cast at hr2
    linear_combination hr2 / 2
  have hr3 := hcoeff_rec 3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one] at hr3
  simp only [Nat.sub_zero, show (4 - 1 : ℕ) = 3 by rfl, show (4 - 2 : ℕ) = 2 by rfl,
    show (4 - 3 : ℕ) = 1 by rfl, Nat.sub_self, ha0, ha1, hΦ0, hΦ1, hΦ2, hΦ3, ha2, ha3, zero_mul,
    one_mul, mul_one, zero_add] at hr3
  have ha4 : taylorCoeffZero f 4 =
      (1 / 6 : ℂ) * ((1 + 3 * (t : ℂ)) * taylorCoeffZero ω 1 ^ 3 +
        (3 + 4 * (t : ℂ)) * taylorCoeffZero ω 1 * taylorCoeffZero ω 2 +
        2 * taylorCoeffZero ω 3) := by
    push_cast at hr3
    linear_combination hr3 / 3
  have hr4 := hcoeff_rec 4
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one] at hr4
  simp only [Nat.sub_zero, show (5 - 1 : ℕ) = 4 by rfl, show (5 - 2 : ℕ) = 3 by rfl,
    show (5 - 3 : ℕ) = 2 by rfl, show (5 - 4 : ℕ) = 1 by rfl, Nat.sub_self, ha0, ha1, hΦ0, hΦ1,
    hΦ2, hΦ3, hΦ4, ha2, ha3, ha4, zero_mul, one_mul, mul_one, zero_add] at hr4
  have ha5 : taylorCoeffZero f 5 =
      (1 / 24 : ℂ) * ((1 + 6 * (t : ℂ) + 3 * (t : ℂ) ^ 2) * taylorCoeffZero ω 1 ^ 4 +
        2 * (3 + 11 * (t : ℂ)) * taylorCoeffZero ω 1 ^ 2 * taylorCoeffZero ω 2 +
        (3 + 6 * (t : ℂ)) * taylorCoeffZero ω 2 ^ 2 +
        4 * (2 + 3 * (t : ℂ)) * taylorCoeffZero ω 1 * taylorCoeffZero ω 3 +
        6 * taylorCoeffZero ω 4) := by
    push_cast at hr4
    linear_combination hr4 / 4
  exact ⟨ha2, ha3, ha4, ha5⟩

/-- Second Hankel determinant formula in terms of the Schwarz coefficients `c₁, c₂, c₃`:
`H₂(2)(f) = (1 / 12) * (-(1 + 3 t²) c₁⁴ + 2 t c₁² c₂ - 3 c₂² + 4 c₁ c₃)`. -/
theorem hankelDet_two_two_eq_schwarz {f ω : ℂ → ℂ} {t : ℝ}
    (hf : IsMaMindaStarlike (quadPhi t) f) (hω : IsSchwarzMap ω)
    (heq : Set.EqOn (logDerivNormalized f) (quadPhi t ∘ ω) (Metric.ball 0 1)) :
    let c₁ := taylorCoeffZero ω 1
    let c₂ := taylorCoeffZero ω 2
    let c₃ := taylorCoeffZero ω 3
    taylorHankelDet f 2 2 =
      (1 / 12 : ℂ) *
        (-(1 + 3 * (t : ℂ) ^ 2) * c₁ ^ 4 + 2 * (t : ℂ) * c₁ ^ 2 * c₂ -
          3 * c₂ ^ 2 + 4 * c₁ * c₃) := by
  obtain ⟨ha2, ha3, ha4, -⟩ := coeffs_of_logDerivNormalized_eq_quadPhi_comp hf hω heq
  rw [hankelDet_two_two, ha2, ha3, ha4]
  ring

/-- Third Hankel determinant formula in terms of the Schwarz coefficients `c₁, c₂, c₃, c₄`:
exact polynomial expansion of `144 * H₃(1)(f)`. -/
theorem hankelDet_three_one_eq_schwarz {f ω : ℂ → ℂ} {t : ℝ}
    (hf : IsMaMindaStarlike (quadPhi t) f) (hω : IsSchwarzMap ω)
    (heq : Set.EqOn (logDerivNormalized f) (quadPhi t ∘ ω) (Metric.ball 0 1)) :
    let c₁ := taylorCoeffZero ω 1
    let c₂ := taylorCoeffZero ω 2
    let c₃ := taylorCoeffZero ω 3
    let c₄ := taylorCoeffZero ω 4
    144 * taylorHankelDet f 3 1 =
      -(1 - 3 * (t : ℂ) + 9 * (t : ℂ) ^ 2 + 9 * (t : ℂ) ^ 3) * c₁ ^ 6 +
        (3 - 2 * (t : ℂ) + 21 * (t : ℂ) ^ 2) * c₁ ^ 4 * c₂ +
        9 * (-1 + 2 * (t : ℂ)) * c₂ ^ 3 +
        4 * (2 - 3 * (t : ℂ) + 9 * (t : ℂ) ^ 2) * c₁ ^ 3 * c₃ -
        4 * (-6 + 7 * (t : ℂ)) * c₁ * c₂ * c₃ -
        16 * c₃ ^ 2 +
        18 * c₂ * c₄ +
        c₁ ^ 2 * ((-9 + 3 * (t : ℂ) - 46 * (t : ℂ) ^ 2) * c₂ ^ 2 + 18 * (-1 + (t : ℂ)) * c₄) := by
  obtain ⟨ha2, ha3, ha4, ha5⟩ := coeffs_of_logDerivNormalized_eq_quadPhi_comp hf hω heq
  rw [taylorHankelDet_three_one_of_normalized hf.isNormalizedAnalytic.deriv_zero,
    ha2, ha3, ha4, ha5]
  ring

end Papers.arxiv_2604_09266
