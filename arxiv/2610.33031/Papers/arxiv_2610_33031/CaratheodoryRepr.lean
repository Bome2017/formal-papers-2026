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

public import PaperLib.Analysis.UnivalentFunctions.BiUnivalent
public import PaperLib.Analysis.UnivalentFunctions.CaratheodorySchur

import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import TauCeti.Analysis.Complex.Conformal.Moebius

/-!
# Carathéodory Coefficient Parameterizations, Extremal Rational Uniqueness, and Starlike Bounds

This module formalizes the Carathéodory coefficient representations, extremal rational uniqueness
theorems, errata counterexamples, and scalar Carathéodory Hankel functional estimate used in
`arXiv:2610.33031` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_33031.not_forall_liberaZlotkiewicz_unscaled`: explicit counterexample
  (`Complex.cayleyCaratheodoryKernel`) refuting the unscaled second-coefficient formula
  `h₂ = h₁ ^ 2 + x * (4 - h₁ ^ 2)` in the normalized Carathéodory class $\mathcal{P}$.
- `Papers.arxiv_2610_33031.exists_liberaZlotkiewicz_taylorCoeffZero`: sharp repaired
  Libera–Złotkiewicz coefficient parameterization (`2 * h₂` and `4 * h₃`) for normalized
  Carathéodory functions with real nonnegative first Taylor coefficient.
- `Papers.arxiv_2610_33031.taylorCoeffZero_comp_mul`,
  `Papers.arxiv_2610_33031.exists_rotation_taylorCoeffZero_im_zero_nonneg`: rotational scaling
  action on `Complex.taylorCoeffZero` and existence of a unit-modulus rotation normalizing the
  first Taylor coefficient of any `h ∈ 𝒫` to `[0, 2]`.
- `Papers.arxiv_2610_33031.caratheodoryExtremalThree`,
  `Papers.arxiv_2610_33031.isNormalizedCaratheodory_caratheodoryExtremalThree`,
  `Papers.arxiv_2610_33031.taylorCoeffZero_caratheodoryExtremalThree_one`,
  `Papers.arxiv_2610_33031.taylorCoeffZero_caratheodoryExtremalThree_two`,
  `Papers.arxiv_2610_33031.taylorCoeffZero_caratheodoryExtremalThree_three`: the third-order
  extremal rational Carathéodory function `p_3(u₁, u₂, u₃; z)`, its membership in $\mathcal{P}$,
  and its first three Taylor coefficients at the origin.
- `Papers.arxiv_2610_33031.not_forall_choKowalczykLecko_unconjugated`,
  `Papers.arxiv_2610_33031.caratheodoryExtremalTwo_coeff_two_ne_unconjugated`: counterexamples
  refuting the unconjugated Cho–Kowalczyk–Lecko coefficient formulas for complex `u₁`.
- `Papers.arxiv_2610_33031.exists_choKowalczykLecko_taylorCoeffZero`,
  `Papers.arxiv_2610_33031.exists_choKowalczykLecko_real_u1`,
  `Papers.arxiv_2610_33031.eqOn_caratheodoryExtremalOne_of_taylorCoeffZero`,
  `Papers.arxiv_2610_33031.eqOn_caratheodoryExtremalTwo_of_taylorCoeffZero`,
  `Papers.arxiv_2610_33031.eqOn_caratheodoryExtremalThree_of_coeff`: sharp repaired
  Cho–Kowalczyk–Lecko third-order coefficient parameterization, its real nonnegative `u₁`
  specialization, and all three boundary uniqueness characterizations (`‖u₁‖ = 1`;
  `‖u₁‖ < 1, ‖u₂‖ = 1`; and `‖u₁‖ < 1, ‖u₂‖ < 1, ‖u₃‖ = 1`).
- `Papers.arxiv_2610_33031.norm_starlike_caratheodory_hankel_le`: the sharp scalar Carathéodory
  Hankel functional inequality `‖4 μ h₁ h₃ - 3 h₂² + 6 (μ - 1)(1 - α) h₁² h₂ +
  (2 μ - 3)(1 - α)² h₁⁴‖ ≤ 12 (9 - 8 μ)` for `α ∈ [0, 1)` and `μ ∈ [0, 1]`.

## Source correspondence

In `Majumder+Banerjee+Panja+Pramanik_5__1_.tex`:

- `\label{lm1}` (lines 617–626): `not_forall_liberaZlotkiewicz_unscaled`,
  `exists_liberaZlotkiewicz_taylorCoeffZero`.
- Proof of `\label{Th-21}` (lines 710–795): `taylorCoeffZero_comp_mul`,
  `exists_rotation_taylorCoeffZero_im_zero_nonneg`, `norm_starlike_caratheodory_hankel_le`.
- `\label{Lm3}` (lines 1288–1303, `\label{e2.2}`–`\label{e2.4}`):
  `caratheodoryExtremalThree`, `caratheodoryExtremalThree_def`, `caratheodoryExtremalThree_apply`,
  `caratheodoryExtremalThree_zero`, `not_forall_choKowalczykLecko_unconjugated`,
  `caratheodoryExtremalTwo_coeff_two_ne_unconjugated`, `exists_choKowalczykLecko_taylorCoeffZero`,
  `exists_choKowalczykLecko_real_u1`, `isNormalizedCaratheodory_caratheodoryExtremalOne_of_norm_eq`,
  `taylorCoeffZero_caratheodoryExtremalOne_one`,
  `eqOn_caratheodoryExtremalOne_of_taylorCoeffZero`,
  `isNormalizedCaratheodory_caratheodoryExtremalTwo_of_norm`,
  `taylorCoeffZero_caratheodoryExtremalTwo_one`, `taylorCoeffZero_caratheodoryExtremalTwo_two`,
  `eqOn_caratheodoryExtremalTwo_of_taylorCoeffZero`,
  `isNormalizedCaratheodory_caratheodoryExtremalThree`,
  `taylorCoeffZero_caratheodoryExtremalThree_one`,
  `taylorCoeffZero_caratheodoryExtremalThree_two`,
  `taylorCoeffZero_caratheodoryExtremalThree_three`,
  `eqOn_caratheodoryExtremalThree_of_coeff`.

## Formalization Notes

1. In `\label{lm1}` (line 619), the displayed identity omits the factor `2` on the left-hand side,
   stating `h₂ = h₁² + x (4 - h₁²)` instead of `2 h₂ = h₁² + x (4 - h₁²)` (which the paper's own
   subsequent algebra on lines 716–718 uses). For `h = Complex.cayleyCaratheodoryKernel`,
   `h₁ = 2` and `h₂ = 2`, whereas `h₁² + x (4 - h₁²) = 4` for all `x : ℂ`
   (`not_forall_liberaZlotkiewicz_unscaled`). The repaired statement is
   `exists_liberaZlotkiewicz_taylorCoeffZero`.
2. In `\label{Lm3}` (lines 1291–1295, `\label{e2.3}`–`\label{e2.4}`), the factors `1 - u₁²` and
   `-2 (1 - u₁²) u₁ u₂²` omit modulus/conjugation bars for general complex `u₁` in the closed unit
   disc, whereas Cho–Kowalczyk–Lecko (2019, Lemma 2.4) has `1 - |u₁|²` and
   `-2 (1 - |u₁|²) \bar{u}_1 u₂²`. Without modulus/conjugation bars, the parameterization fails on
   $\mathcal{P}$ (`not_forall_choKowalczykLecko_unconjugated`) and mismatches the second Taylor
   coefficient of the displayed extremal function on line 1300
   (`caratheodoryExtremalTwo_coeff_two_ne_unconjugated`). The repaired general theorem is
   `exists_choKowalczykLecko_taylorCoeffZero`, and its real nonnegative specialization matching
   lines 1290–1295 is `exists_choKowalczykLecko_real_u1`.
-/

public section

open Filter Metric Set Topology

namespace Papers.arxiv_2610_33031

/-! ### Rotational invariance and Taylor coefficients at the origin -/

section Rotation

/-- Scaling or rotating a holomorphic function on `Metric.ball (0 : ℂ) 1` by `ζ : ℂ` with
`‖ζ‖ ≤ 1` multiplies its `k`-th Taylor coefficient at the origin by `ζ ^ k`. -/
theorem taylorCoeffZero_comp_mul {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1))
    {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) (k : ℕ) :
    Complex.taylorCoeffZero (fun z ↦ h (ζ * z)) k = ζ ^ k * Complex.taylorCoeffZero h k := by
  refine Complex.taylorCoeffZero_eq_of_hasSum_on_ball (f := fun z ↦ h (ζ * z))
    (a := fun n ↦ ζ ^ n * Complex.taylorCoeffZero h n) (fun z hz ↦ ?_) k
  have hmem : ζ * z ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul]
    calc ‖ζ‖ * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hζ (norm_nonneg z)
      _ < 1 := by simpa using mem_ball_zero_iff.mp hz
  exact (Complex.hasSum_taylorCoeffZero_mul_pow hh hmem).congr_fun fun _ ↦ by ring

/-- Every normalized Carathéodory function `h` admits a unit-modulus rotation `ζ : ℂ` (`‖ζ‖ = 1`)
such that `z ↦ h (ζ * z)` belongs to `Complex.IsNormalizedCaratheodory`, has `k`-th Taylor
coefficient `ζ ^ k * Complex.taylorCoeffZero h k` for all `k : ℕ`, and has real nonnegative first
Taylor coefficient at `0`. -/
theorem exists_rotation_taylorCoeffZero_im_zero_nonneg {h : ℂ → ℂ}
    (hh : Complex.IsNormalizedCaratheodory h) :
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧
      Complex.IsNormalizedCaratheodory (fun z ↦ h (ζ * z)) ∧
      (∀ k : ℕ, Complex.taylorCoeffZero (fun z ↦ h (ζ * z)) k =
        ζ ^ k * Complex.taylorCoeffZero h k) ∧
      (Complex.taylorCoeffZero (fun z ↦ h (ζ * z)) 1).im = 0 ∧
      0 ≤ (Complex.taylorCoeffZero (fun z ↦ h (ζ * z)) 1).re := by
  have hh_diff : DifferentiableOn ℂ h (ball 0 1) :=
    (Complex.isCaratheodoryOnDisc_iff.mp (Complex.isNormalizedCaratheodory_iff.mp hh).1).1
  let h₁ : ℂ := Complex.taylorCoeffZero h 1
  by_cases hh₁ : h₁ = 0
  · refine ⟨1, norm_one, hh.comp_mul norm_one.le,
      fun k ↦ taylorCoeffZero_comp_mul hh_diff norm_one.le k, ?_, ?_⟩
    · rw [taylorCoeffZero_comp_mul hh_diff norm_one.le 1, one_pow, one_mul,
        show Complex.taylorCoeffZero h 1 = h₁ from rfl, hh₁, Complex.zero_im]
    · rw [taylorCoeffZero_comp_mul hh_diff norm_one.le 1, one_pow, one_mul,
        show Complex.taylorCoeffZero h 1 = h₁ from rfl, hh₁, Complex.zero_re]
  · have hnorm_pos : 0 < ‖h₁‖ := norm_pos_iff.mpr hh₁
    let ζ : ℂ := starRingEnd ℂ h₁ / (‖h₁‖ : ℂ)
    have hζ_norm : ‖ζ‖ = 1 := by
      simp only [ζ, norm_div, Complex.norm_conj, Complex.norm_real,
        Real.norm_of_nonneg hnorm_pos.le, div_self hnorm_pos.ne']
    have hprod : ζ * h₁ = (‖h₁‖ : ℂ) := by
      dsimp only [ζ]
      rw [div_mul_eq_mul_div, Complex.conj_mul', pow_two,
        mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hnorm_pos.ne')]
    refine ⟨ζ, hζ_norm, hh.comp_mul hζ_norm.le,
      fun k ↦ taylorCoeffZero_comp_mul hh_diff hζ_norm.le k, ?_, ?_⟩
    · rw [taylorCoeffZero_comp_mul hh_diff hζ_norm.le 1, pow_one,
        show Complex.taylorCoeffZero h 1 = h₁ from rfl, hprod, Complex.ofReal_im]
    · rw [taylorCoeffZero_comp_mul hh_diff hζ_norm.le 1, pow_one,
        show Complex.taylorCoeffZero h 1 = h₁ from rfl, hprod, Complex.ofReal_re]
      exact hnorm_pos.le

end Rotation

/-! ### Cho–Kowalczyk–Lecko and Libera–Złotkiewicz parameterizations and counterexamples -/

section Parameterizations

/-- Counterexample to the unscaled second-coefficient formula `h₂ = h₁ ^ 2 + x * (4 - h₁ ^ 2)`:
`Complex.cayleyCaratheodoryKernel` belongs to `Complex.IsNormalizedCaratheodory` with real
nonnegative first Taylor coefficient `h₁ = 2`, yet `h₂ = 2 ≠ 4 = h₁ ^ 2 + x * (4 - h₁ ^ 2)` for
every `x : ℂ`. -/
theorem not_forall_liberaZlotkiewicz_unscaled :
    Complex.IsNormalizedCaratheodory Complex.cayleyCaratheodoryKernel ∧
      (Complex.taylorCoeffZero Complex.cayleyCaratheodoryKernel 1).im = 0 ∧
      0 ≤ (Complex.taylorCoeffZero Complex.cayleyCaratheodoryKernel 1).re ∧
      (∀ x : ℂ, Complex.taylorCoeffZero Complex.cayleyCaratheodoryKernel 2 ≠
        (Complex.taylorCoeffZero Complex.cayleyCaratheodoryKernel 1) ^ 2 +
          x * (4 - (Complex.taylorCoeffZero Complex.cayleyCaratheodoryKernel 1) ^ 2)) ∧
      ¬ ∀ h : ℂ → ℂ, Complex.IsNormalizedCaratheodory h →
        (Complex.taylorCoeffZero h 1).im = 0 →
        0 ≤ (Complex.taylorCoeffZero h 1).re →
        ∃ x : ℂ, ‖x‖ ≤ 1 ∧ Complex.taylorCoeffZero h 2 =
          (Complex.taylorCoeffZero h 1) ^ 2 + x * (4 - (Complex.taylorCoeffZero h 1) ^ 2) := by
  have hc1 : Complex.taylorCoeffZero Complex.cayleyCaratheodoryKernel 1 = 2 := by
    rw [Complex.taylorCoeffZero_def]
    exact Complex.iteratedDeriv_cayleyCaratheodoryKernel_zero (n := 1) le_rfl
  have hc2 : Complex.taylorCoeffZero Complex.cayleyCaratheodoryKernel 2 = 2 := by
    rw [Complex.taylorCoeffZero_def]
    exact Complex.iteratedDeriv_cayleyCaratheodoryKernel_zero (n := 2) (by decide)
  have hhp := Complex.isNormalizedCaratheodory_cayleyCaratheodoryKernel
  have him : (Complex.taylorCoeffZero Complex.cayleyCaratheodoryKernel 1).im = 0 := by
    rw [hc1]; norm_num
  have hre : 0 ≤ (Complex.taylorCoeffZero Complex.cayleyCaratheodoryKernel 1).re := by
    rw [hc1]; norm_num
  have hne : ∀ x : ℂ, Complex.taylorCoeffZero Complex.cayleyCaratheodoryKernel 2 ≠
      (Complex.taylorCoeffZero Complex.cayleyCaratheodoryKernel 1) ^ 2 +
        x * (4 - (Complex.taylorCoeffZero Complex.cayleyCaratheodoryKernel 1) ^ 2) := fun x ↦ by
    rw [hc1, hc2]; norm_num
  refine ⟨hhp, him, hre, hne, fun hall ↦ ?_⟩
  obtain ⟨x, _, hx⟩ := hall Complex.cayleyCaratheodoryKernel hhp him hre
  exact hne x hx

/-- Refutation of the unconjugated Cho–Kowalczyk–Lecko coefficient system across the normalized
Carathéodory class $\mathcal{P}$ without real-`u₁` or modulus/conjugation bars. -/
theorem not_forall_choKowalczykLecko_unconjugated :
    ¬ ∀ h : ℂ → ℂ, Complex.IsNormalizedCaratheodory h →
      ∃ u₁ u₂ u₃ : ℂ, ‖u₁‖ ≤ 1 ∧ ‖u₂‖ ≤ 1 ∧ ‖u₃‖ ≤ 1 ∧
        Complex.taylorCoeffZero h 1 = 2 * u₁ ∧
        Complex.taylorCoeffZero h 2 = 2 * u₁ ^ 2 + 2 * (1 - u₁ ^ 2) * u₂ ∧
        Complex.taylorCoeffZero h 3 =
          2 * u₁ ^ 3 + 4 * (1 - u₁ ^ 2) * u₁ * u₂ - 2 * (1 - u₁ ^ 2) * u₁ * u₂ ^ 2 +
            2 * (1 - u₁ ^ 2) * ((1 - ‖u₂‖ ^ 2 : ℝ) : ℂ) * u₃ := by
  intro hall
  refine Complex.not_forall_isNormalizedCaratheodory_unconjugated_liberaZlotkiewicz fun p hp ↦ ?_
  obtain ⟨u₁, u₂, u₃, _, hu₂, hu₃, hc1, hc2, hc3⟩ := hall p hp
  rw [Complex.taylorCoeffZero_one] at hc1
  rw [Complex.taylorCoeffZero_two] at hc2
  rw [Complex.taylorCoeffZero_three] at hc3
  exact ⟨u₂, u₃, hu₂, hu₃, by rw [hc1, hc2]; ring, by rw [hc1, hc3]; ring⟩

/-- Explicit second-order extremal counterexample: for `u₁ = I / 2` (`‖u₁‖ < 1`) and `u₂ = 1`
(`‖u₂‖ = 1`), `Complex.caratheodoryExtremalTwo u₁ u₂` belongs to `Complex.IsNormalizedCaratheodory`
with `h₁ = 2 * u₁`, yet its second Taylor coefficient `1` differs from the unconjugated formula
`2 * u₁ ^ 2 + 2 * (1 - u₁ ^ 2) * u₂ = 2`. -/
theorem caratheodoryExtremalTwo_coeff_two_ne_unconjugated :
    let u₁ : ℂ := Complex.I / 2
    let u₂ : ℂ := 1
    ‖u₁‖ < 1 ∧ ‖u₂‖ = 1 ∧
      Complex.IsNormalizedCaratheodory (Complex.caratheodoryExtremalTwo u₁ u₂) ∧
      Complex.taylorCoeffZero (Complex.caratheodoryExtremalTwo u₁ u₂) 1 = 2 * u₁ ∧
      Complex.taylorCoeffZero (Complex.caratheodoryExtremalTwo u₁ u₂) 2 ≠
        2 * u₁ ^ 2 + 2 * (1 - u₁ ^ 2) * u₂ := by
  dsimp only
  have hu₁_norm : ‖(Complex.I / 2 : ℂ)‖ = 1 / 2 := by
    rw [norm_div, Complex.norm_I, Complex.norm_ofNat]
  have hu₁_lt : ‖(Complex.I / 2 : ℂ)‖ < 1 := by linarith
  have hu₂_eq : ‖(1 : ℂ)‖ = 1 := norm_one
  refine ⟨hu₁_lt, hu₂_eq,
    Complex.isNormalizedCaratheodory_caratheodoryExtremalTwo hu₁_lt hu₂_eq.le, ?_, ?_⟩
  · rw [Complex.taylorCoeffZero_one, Complex.deriv_caratheodoryExtremalTwo_zero]
  · rw [Complex.taylorCoeffZero_two,
      Complex.iteratedDeriv_two_caratheodoryExtremalTwo_zero_div_two, hu₁_norm]
    intro heq
    have hre := congrArg Complex.re heq
    simp only [div_pow, Complex.I_sq, mul_one] at hre
    norm_num at hre

/-- **Sharp Cho–Kowalczyk–Lecko coefficient parameterization on $\mathcal{P}$.** For every
normalized Carathéodory function `h`, there exist `u₁, u₂, u₃ : ℂ` in the closed unit disc
parameterizing `Complex.taylorCoeffZero h 1`, `Complex.taylorCoeffZero h 2`, and
`Complex.taylorCoeffZero h 3`. -/
theorem exists_choKowalczykLecko_taylorCoeffZero {h : ℂ → ℂ}
    (hp : Complex.IsNormalizedCaratheodory h) :
    ∃ u₁ u₂ u₃ : ℂ, ‖u₁‖ ≤ 1 ∧ ‖u₂‖ ≤ 1 ∧ ‖u₃‖ ≤ 1 ∧
      Complex.taylorCoeffZero h 1 = 2 * u₁ ∧
      Complex.taylorCoeffZero h 2 =
        2 * u₁ ^ 2 + 2 * ((1 - ‖u₁‖ ^ 2 : ℝ) : ℂ) * u₂ ∧
      Complex.taylorCoeffZero h 3 =
        2 * u₁ ^ 3 + 4 * ((1 - ‖u₁‖ ^ 2 : ℝ) : ℂ) * u₁ * u₂ -
          2 * ((1 - ‖u₁‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ u₁ * u₂ ^ 2 +
          2 * ((1 - ‖u₁‖ ^ 2 : ℝ) : ℂ) * ((1 - ‖u₂‖ ^ 2 : ℝ) : ℂ) * u₃ := by
  obtain ⟨u₁, u₂, u₃, hu₁, hu₂, hu₃, hc1, hc2, hc3⟩ := hp.exists_coeff_one_two_three_repr
  exact ⟨u₁, u₂, u₃, hu₁, hu₂, hu₃, by rwa [Complex.taylorCoeffZero_one],
    by rwa [Complex.taylorCoeffZero_two], by rwa [Complex.taylorCoeffZero_three]⟩

/-- **Real-`u₁` specialization of the Cho–Kowalczyk–Lecko parameterization.** When the first Taylor
coefficient of `h ∈ 𝒫` is real and nonnegative, there exist `u₁ : ℝ` with `0 ≤ u₁ ≤ 1` and
`u₂, u₃ : ℂ` in the closed unit disc satisfying the polynomial formulas without conjugation bars on
`u₁`. -/
theorem exists_choKowalczykLecko_real_u1 {h : ℂ → ℂ}
    (hp : Complex.IsNormalizedCaratheodory h)
    (him : (Complex.taylorCoeffZero h 1).im = 0)
    (hre : 0 ≤ (Complex.taylorCoeffZero h 1).re) :
    ∃ (u₁ : ℝ) (u₂ u₃ : ℂ), 0 ≤ u₁ ∧ u₁ ≤ 1 ∧ ‖u₂‖ ≤ 1 ∧ ‖u₃‖ ≤ 1 ∧
      Complex.taylorCoeffZero h 1 = 2 * (u₁ : ℂ) ∧
      Complex.taylorCoeffZero h 2 =
        2 * (u₁ : ℂ) ^ 2 + 2 * (1 - (u₁ : ℂ) ^ 2) * u₂ ∧
      Complex.taylorCoeffZero h 3 =
        2 * (u₁ : ℂ) ^ 3 + 4 * (1 - (u₁ : ℂ) ^ 2) * (u₁ : ℂ) * u₂ -
          2 * (1 - (u₁ : ℂ) ^ 2) * (u₁ : ℂ) * u₂ ^ 2 +
          2 * (1 - (u₁ : ℂ) ^ 2) * ((1 - ‖u₂‖ ^ 2 : ℝ) : ℂ) * u₃ := by
  obtain ⟨w₁, u₂, u₃, hw₁, hu₂, hu₃, hc1, hc2, hc3⟩ := exists_choKowalczykLecko_taylorCoeffZero hp
  let r : ℝ := w₁.re
  have hw₁_im : w₁.im = 0 := by
    have h := congrArg Complex.im hc1
    simp only [Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, add_zero] at h
    linarith
  have hr_nonneg : 0 ≤ r := by
    have h := congrArg Complex.re hc1
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero] at h
    dsimp only [r]; linarith
  have hw₁_eq : w₁ = (r : ℂ) := by
    have h := Complex.re_add_im w₁
    rw [hw₁_im, Complex.ofReal_zero, zero_mul, add_zero] at h; exact h.symm
  have hn : ‖w₁‖ = r := by rw [hw₁_eq, Complex.norm_real, Real.norm_of_nonneg hr_nonneg]
  have hnorm_sq : ((1 - ‖w₁‖ ^ 2 : ℝ) : ℂ) = 1 - (r : ℂ) ^ 2 := by rw [hn]; push_cast; rfl
  have hconj : starRingEnd ℂ w₁ = (r : ℂ) := by rw [hw₁_eq, Complex.conj_ofReal]
  exact ⟨r, u₂, u₃, hr_nonneg, by linarith, hu₂, hu₃, by rwa [← hw₁_eq],
    by rw [hc2, hnorm_sq, hw₁_eq], by rw [hc3, hnorm_sq, hconj, hw₁_eq]⟩

/-- **Sharp Libera–Złotkiewicz coefficient representation.** For every normalized Carathéodory
function `h` whose first Taylor coefficient `h₁ = Complex.taylorCoeffZero h 1` satisfies
`h₁.im = 0` and `0 ≤ h₁.re`, there exist `x, η : ℂ` in the closed unit disc expressing
`2 * h₂` and `4 * h₃` in terms of `h₁`, `x`, and `η`. -/
theorem exists_liberaZlotkiewicz_taylorCoeffZero {h : ℂ → ℂ}
    (hp : Complex.IsNormalizedCaratheodory h)
    (him : (Complex.taylorCoeffZero h 1).im = 0)
    (hre : 0 ≤ (Complex.taylorCoeffZero h 1).re) :
    let h₁ := Complex.taylorCoeffZero h 1
    let h₂ := Complex.taylorCoeffZero h 2
    let h₃ := Complex.taylorCoeffZero h 3
    ∃ x η : ℂ, ‖x‖ ≤ 1 ∧ ‖η‖ ≤ 1 ∧
      2 * h₂ = h₁ ^ 2 + x * (4 - h₁ ^ 2) ∧
      4 * h₃ = h₁ ^ 3 + 2 * h₁ * (4 - h₁ ^ 2) * x - h₁ * (4 - h₁ ^ 2) * x ^ 2 +
        2 * (4 - h₁ ^ 2) * ((1 - ‖x‖ ^ 2 : ℝ) : ℂ) * η := by
  intro h₁ h₂ h₃
  obtain ⟨u₁, x, η, _, _, hx, hη, hc1, hc2, hc3⟩ := exists_choKowalczykLecko_real_u1 hp him hre
  exact ⟨x, η, hx, hη, by dsimp only [h₁, h₂]; rw [hc1, hc2]; ring,
    by dsimp only [h₁, h₃]; rw [hc1, hc3]; ring⟩

end Parameterizations

/-! ### Extremal rational Carathéodory functions and boundary uniqueness -/

section ExtremalUniqueness

/-- Third-order extremal rational Carathéodory function `p_3(u₁, u₂, u₃; z)` parameterized by
`u₁, u₂, u₃ : ℂ`. -/
noncomputable def caratheodoryExtremalThree (u₁ u₂ u₃ z : ℂ) : ℂ :=
  (1 + (starRingEnd ℂ u₂ * u₃ + starRingEnd ℂ u₁ * u₂ + u₁) * z +
      (starRingEnd ℂ u₁ * u₃ + u₁ * starRingEnd ℂ u₂ * u₃ + u₂) * z ^ 2 + u₃ * z ^ 3) /
    (1 + (starRingEnd ℂ u₂ * u₃ + starRingEnd ℂ u₁ * u₂ - u₁) * z +
      (starRingEnd ℂ u₁ * u₃ - u₁ * starRingEnd ℂ u₂ * u₃ - u₂) * z ^ 2 - u₃ * z ^ 3)

/-- Definitional formula for `caratheodoryExtremalThree u₁ u₂ u₃` as a function `ℂ → ℂ`. -/
theorem caratheodoryExtremalThree_def (u₁ u₂ u₃ : ℂ) :
    caratheodoryExtremalThree u₁ u₂ u₃ = fun z ↦
      (1 + (starRingEnd ℂ u₂ * u₃ + starRingEnd ℂ u₁ * u₂ + u₁) * z +
          (starRingEnd ℂ u₁ * u₃ + u₁ * starRingEnd ℂ u₂ * u₃ + u₂) * z ^ 2 + u₃ * z ^ 3) /
        (1 + (starRingEnd ℂ u₂ * u₃ + starRingEnd ℂ u₁ * u₂ - u₁) * z +
          (starRingEnd ℂ u₁ * u₃ - u₁ * starRingEnd ℂ u₂ * u₃ - u₂) * z ^ 2 - u₃ * z ^ 3) := by
  rfl

/-- Pointwise evaluation formula for `caratheodoryExtremalThree`. -/
@[simp, grind =]
theorem caratheodoryExtremalThree_apply (u₁ u₂ u₃ z : ℂ) :
    caratheodoryExtremalThree u₁ u₂ u₃ z =
      (1 + (starRingEnd ℂ u₂ * u₃ + starRingEnd ℂ u₁ * u₂ + u₁) * z +
          (starRingEnd ℂ u₁ * u₃ + u₁ * starRingEnd ℂ u₂ * u₃ + u₂) * z ^ 2 + u₃ * z ^ 3) /
        (1 + (starRingEnd ℂ u₂ * u₃ + starRingEnd ℂ u₁ * u₂ - u₁) * z +
          (starRingEnd ℂ u₁ * u₃ - u₁ * starRingEnd ℂ u₂ * u₃ - u₂) * z ^ 2 - u₃ * z ^ 3) := by
  rfl

/-- Every third-order extremal Carathéodory function evaluates to `1` at `0`. -/
theorem caratheodoryExtremalThree_zero (u₁ u₂ u₃ : ℂ) :
    caratheodoryExtremalThree u₁ u₂ u₃ 0 = 1 := by
  simp

/-- First-order extremal membership for `‖u₁‖ = 1`: `Complex.caratheodoryExtremalOne u₁` belongs to
`Complex.IsNormalizedCaratheodory`. -/
theorem isNormalizedCaratheodory_caratheodoryExtremalOne_of_norm_eq {u₁ : ℂ} (hu₁ : ‖u₁‖ = 1) :
    Complex.IsNormalizedCaratheodory (Complex.caratheodoryExtremalOne u₁) :=
  Complex.isNormalizedCaratheodory_caratheodoryExtremalOne hu₁.le

/-- First Taylor coefficient at `0` of `Complex.caratheodoryExtremalOne u₁`. -/
theorem taylorCoeffZero_caratheodoryExtremalOne_one (u₁ : ℂ) :
    Complex.taylorCoeffZero (Complex.caratheodoryExtremalOne u₁) 1 = 2 * u₁ := by
  rw [Complex.taylorCoeffZero_one, Complex.deriv_caratheodoryExtremalOne_zero]

/-- **First-order extremal boundary uniqueness (`‖u₁‖ = 1`).** Any `h ∈ 𝒫` satisfying
`Complex.taylorCoeffZero h 1 = 2 * u₁` agrees with `Complex.caratheodoryExtremalOne u₁` on
`Metric.ball (0 : ℂ) 1`. -/
theorem eqOn_caratheodoryExtremalOne_of_taylorCoeffZero {h : ℂ → ℂ}
    (hp : Complex.IsNormalizedCaratheodory h) {u₁ : ℂ} (hu₁ : ‖u₁‖ = 1)
    (hh₁ : Complex.taylorCoeffZero h 1 = 2 * u₁) :
    EqOn h (Complex.caratheodoryExtremalOne u₁) (ball 0 1) :=
  hp.eqOn_caratheodoryExtremalOne_of_deriv_zero hu₁ (by rwa [← Complex.taylorCoeffZero_one])

/-- Second-order extremal membership for `‖u₁‖ < 1` and `‖u₂‖ = 1`:
`Complex.caratheodoryExtremalTwo u₁ u₂` belongs to `Complex.IsNormalizedCaratheodory`. -/
theorem isNormalizedCaratheodory_caratheodoryExtremalTwo_of_norm {u₁ u₂ : ℂ}
    (hu₁ : ‖u₁‖ < 1) (hu₂ : ‖u₂‖ = 1) :
    Complex.IsNormalizedCaratheodory (Complex.caratheodoryExtremalTwo u₁ u₂) :=
  Complex.isNormalizedCaratheodory_caratheodoryExtremalTwo hu₁ hu₂.le

/-- First Taylor coefficient at `0` of `Complex.caratheodoryExtremalTwo u₁ u₂`. -/
theorem taylorCoeffZero_caratheodoryExtremalTwo_one (u₁ u₂ : ℂ) :
    Complex.taylorCoeffZero (Complex.caratheodoryExtremalTwo u₁ u₂) 1 = 2 * u₁ := by
  rw [Complex.taylorCoeffZero_one, Complex.deriv_caratheodoryExtremalTwo_zero]

/-- Second Taylor coefficient at `0` of `Complex.caratheodoryExtremalTwo u₁ u₂`. -/
theorem taylorCoeffZero_caratheodoryExtremalTwo_two (u₁ u₂ : ℂ) :
    Complex.taylorCoeffZero (Complex.caratheodoryExtremalTwo u₁ u₂) 2 =
      2 * u₁ ^ 2 + 2 * ((1 - ‖u₁‖ ^ 2 : ℝ) : ℂ) * u₂ := by
  rw [Complex.taylorCoeffZero_two, Complex.iteratedDeriv_two_caratheodoryExtremalTwo_zero_div_two]

/-- **Second-order extremal boundary uniqueness (`‖u₁‖ < 1`, `‖u₂‖ = 1`).** Any `h ∈ 𝒫` with first
two Taylor coefficients matching those of `Complex.caratheodoryExtremalTwo u₁ u₂` agrees with it on
`Metric.ball (0 : ℂ) 1`. -/
theorem eqOn_caratheodoryExtremalTwo_of_taylorCoeffZero {h : ℂ → ℂ}
    (hp : Complex.IsNormalizedCaratheodory h) {u₁ u₂ : ℂ} (hu₁ : ‖u₁‖ < 1) (hu₂ : ‖u₂‖ = 1)
    (hh₁ : Complex.taylorCoeffZero h 1 = 2 * u₁)
    (hh₂ : Complex.taylorCoeffZero h 2 = 2 * u₁ ^ 2 + 2 * ((1 - ‖u₁‖ ^ 2 : ℝ) : ℂ) * u₂) :
    EqOn h (Complex.caratheodoryExtremalTwo u₁ u₂) (ball 0 1) :=
  hp.eqOn_caratheodoryExtremalTwo_of_coeff hu₁ hu₂
    (by rwa [← Complex.taylorCoeffZero_one]) (by rwa [← Complex.taylorCoeffZero_two])

private lemma one_add_ne_zero_of_norm_lt_one {w : ℂ} (hw : ‖w‖ < 1) : 1 + w ≠ 0 := fun h0 ↦ by
  have heq : -w = 1 := by linear_combination -h0
  have hn : ‖w‖ = 1 := by simpa [norm_neg] using congrArg norm heq
  linarith

private lemma one_add_div_one_sub_eq_caratheodoryExtremalThree {u₁ u₂ u₃ z : ℂ}
    (hD₁ : 1 + starRingEnd ℂ u₂ * u₃ * z ≠ 0)
    (hD₀ : 1 + starRingEnd ℂ u₂ * u₃ * z + starRingEnd ℂ u₁ * z * (u₂ + u₃ * z) ≠ 0) :
    let g₁ := (u₂ + u₃ * z) / (1 + starRingEnd ℂ u₂ * u₃ * z)
    let g₀ := (u₁ + z * g₁) / (1 + starRingEnd ℂ u₁ * (z * g₁))
    let w := z * g₀
    (1 + w) / (1 - w) = caratheodoryExtremalThree u₁ u₂ u₃ z := by
  intro g₁ g₀ w; rw [caratheodoryExtremalThree_apply]
  have hden₀ : 1 + starRingEnd ℂ u₁ * (z * g₁) =
      (1 + starRingEnd ℂ u₂ * u₃ * z + starRingEnd ℂ u₁ * z * (u₂ + u₃ * z)) /
        (1 + starRingEnd ℂ u₂ * u₃ * z) := by
    dsimp only [g₁]; rw [eq_div_iff hD₁]
    have hm : starRingEnd ℂ u₁ * (z * ((u₂ + u₃ * z) / (1 + starRingEnd ℂ u₂ * u₃ * z))) *
        (1 + starRingEnd ℂ u₂ * u₃ * z) = starRingEnd ℂ u₁ * z * (u₂ + u₃ * z) := by
      rw [mul_assoc, mul_assoc, div_mul_cancel₀ _ hD₁, ← mul_assoc]
    linear_combination hm
  have hnum₀ : u₁ + z * g₁ =
      (u₁ * (1 + starRingEnd ℂ u₂ * u₃ * z) + z * (u₂ + u₃ * z)) /
        (1 + starRingEnd ℂ u₂ * u₃ * z) := by
    dsimp only [g₁]; rw [eq_div_iff hD₁]
    have hm : z * ((u₂ + u₃ * z) / (1 + starRingEnd ℂ u₂ * u₃ * z)) *
        (1 + starRingEnd ℂ u₂ * u₃ * z) = z * (u₂ + u₃ * z) := by
      rw [mul_assoc, div_mul_cancel₀ _ hD₁]
    linear_combination hm
  have hg₀_simp : g₀ = (u₁ * (1 + starRingEnd ℂ u₂ * u₃ * z) + z * (u₂ + u₃ * z)) /
      (1 + starRingEnd ℂ u₂ * u₃ * z + starRingEnd ℂ u₁ * z * (u₂ + u₃ * z)) := by
    dsimp only [g₀]; rw [hnum₀, hden₀, div_div_div_cancel_right₀ hD₁]
  have hw_mul : w * (1 + starRingEnd ℂ u₂ * u₃ * z + starRingEnd ℂ u₁ * z * (u₂ + u₃ * z)) =
      z * (u₁ * (1 + starRingEnd ℂ u₂ * u₃ * z) + z * (u₂ + u₃ * z)) := by
    dsimp only [w]; rw [hg₀_simp, mul_assoc, div_mul_cancel₀ _ hD₀]
  have h1w : 1 + w =
      (1 + (starRingEnd ℂ u₂ * u₃ + starRingEnd ℂ u₁ * u₂ + u₁) * z +
        (starRingEnd ℂ u₁ * u₃ + u₁ * starRingEnd ℂ u₂ * u₃ + u₂) * z ^ 2 + u₃ * z ^ 3) /
      (1 + starRingEnd ℂ u₂ * u₃ * z + starRingEnd ℂ u₁ * z * (u₂ + u₃ * z)) := by
    rw [eq_div_iff hD₀]; linear_combination hw_mul
  have h2w : 1 - w =
      (1 + (starRingEnd ℂ u₂ * u₃ + starRingEnd ℂ u₁ * u₂ - u₁) * z +
        (starRingEnd ℂ u₁ * u₃ - u₁ * starRingEnd ℂ u₂ * u₃ - u₂) * z ^ 2 - u₃ * z ^ 3) /
      (1 + starRingEnd ℂ u₂ * u₃ * z + starRingEnd ℂ u₁ * z * (u₂ + u₃ * z)) := by
    rw [eq_div_iff hD₀]; linear_combination -hw_mul
  rw [h1w, h2w, div_div_div_cancel_right₀ hD₀]

private lemma moebius_comp_maps_and_diff {a : ℂ} (ha : ‖a‖ < 1) {φ : ℂ → ℂ}
    (hφ_diff : DifferentiableOn ℂ φ (ball 0 1)) (hφ_maps : MapsTo φ (ball 0 1) (ball 0 1)) :
    DifferentiableOn ℂ (fun z ↦ (a + φ z) / (1 + starRingEnd ℂ a * φ z)) (ball 0 1) ∧
      MapsTo (fun z ↦ (a + φ z) / (1 + starRingEnd ℂ a * φ z)) (ball 0 1) (ball 0 1) := by
  have hneg : ‖-a‖ < 1 := by simpa using ha
  have heq : (fun z ↦ (a + φ z) / (1 + starRingEnd ℂ a * φ z)) =
      (fun w : ℂ ↦ (w - (-a)) / (1 - starRingEnd ℂ (-a) * w)) ∘ φ := funext fun z ↦ by
    simp only [Function.comp_apply, sub_neg_eq_add, map_neg, neg_mul, add_comm a (φ z)]
  rw [heq]
  exact ⟨(TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hneg).comp hφ_diff
    hφ_maps, (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hneg).comp hφ_maps⟩

/-- For every `u₁, u₂, u₃ : ℂ` with `‖u₁‖ < 1`, `‖u₂‖ < 1`, and `‖u₃‖ ≤ 1`,
`caratheodoryExtremalThree u₁ u₂ u₃` belongs to `Complex.IsNormalizedCaratheodory`. -/
theorem isNormalizedCaratheodory_caratheodoryExtremalThree {u₁ u₂ u₃ : ℂ}
    (hu₁ : ‖u₁‖ < 1) (hu₂ : ‖u₂‖ < 1) (hu₃ : ‖u₃‖ ≤ 1) :
    Complex.IsNormalizedCaratheodory (caratheodoryExtremalThree u₁ u₂ u₃) := by
  let g₁ : ℂ → ℂ := fun z ↦ (u₂ + u₃ * z) / (1 + starRingEnd ℂ u₂ * (u₃ * z))
  let g₀ : ℂ → ℂ := fun z ↦ (u₁ + z * g₁ z) / (1 + starRingEnd ℂ u₁ * (z * g₁ z))
  have hlin_maps : MapsTo (fun z : ℂ ↦ u₃ * z) (ball 0 1) (ball 0 1) := fun z hz ↦ by
    rw [mem_ball_zero_iff, norm_mul]
    exact (mul_le_mul_of_nonneg_right hu₃ (norm_nonneg z)).trans_lt
      (by simpa using mem_ball_zero_iff.mp hz)
  obtain ⟨hg₁_diff, hg₁_maps⟩ := moebius_comp_maps_and_diff (φ := fun z : ℂ ↦ u₃ * z) hu₂
    (differentiableOn_id.const_mul u₃) hlin_maps
  have hzg₁_maps : MapsTo (fun z ↦ z * g₁ z) (ball 0 1) (ball 0 1) := fun z hz ↦ by
    rw [mem_ball_zero_iff, norm_mul]
    have hg₁_lt : ‖g₁ z‖ < 1 := mem_ball_zero_iff.mp (hg₁_maps hz)
    nlinarith [mem_ball_zero_iff.mp hz, hg₁_lt, norm_nonneg z, norm_nonneg (g₁ z)]
  obtain ⟨hg₀_diff, hg₀_maps⟩ := moebius_comp_maps_and_diff hu₁
    (differentiableOn_id.mul hg₁_diff) hzg₁_maps
  refine Complex.isNormalizedCaratheodory_iff_exists_schwarz.mpr
    ⟨fun z ↦ z * g₀ z, differentiableOn_id.mul hg₀_diff, by simp, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp (hg₀_maps hz)).le
      (norm_nonneg z)).trans_eq (mul_one _)
  · have hD₁ : 1 + starRingEnd ℂ u₂ * u₃ * z ≠ 0 := one_add_ne_zero_of_norm_lt_one <| by
      rw [norm_mul, norm_mul, Complex.norm_conj]
      have h23 : ‖u₂‖ * ‖u₃‖ < 1 := by nlinarith [norm_nonneg u₂, norm_nonneg u₃]
      nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z,
        mul_nonneg (norm_nonneg u₂) (norm_nonneg u₃)]
    have hden_g₀ : 1 + starRingEnd ℂ u₁ * (z * g₁ z) ≠ 0 := one_add_ne_zero_of_norm_lt_one <| by
      rw [norm_mul, Complex.norm_conj]
      nlinarith [mem_ball_zero_iff.mp (hzg₁_maps hz), norm_nonneg u₁, norm_nonneg (z * g₁ z)]
    have hg₁_z : g₁ z = (u₂ + u₃ * z) / (1 + starRingEnd ℂ u₂ * u₃ * z) := by simp [g₁, mul_assoc]
    have hD₀ : 1 + starRingEnd ℂ u₂ * u₃ * z + starRingEnd ℂ u₁ * z * (u₂ + u₃ * z) ≠ 0 := by
      intro h0; apply hden_g₀
      have hrel : (1 + starRingEnd ℂ u₁ * (z * g₁ z)) * (1 + starRingEnd ℂ u₂ * u₃ * z) =
          1 + starRingEnd ℂ u₂ * u₃ * z + starRingEnd ℂ u₁ * z * (u₂ + u₃ * z) := by
        rw [hg₁_z]
        have hm : starRingEnd ℂ u₁ * (z * ((u₂ + u₃ * z) / (1 + starRingEnd ℂ u₂ * u₃ * z))) *
            (1 + starRingEnd ℂ u₂ * u₃ * z) = starRingEnd ℂ u₁ * z * (u₂ + u₃ * z) := by
          rw [mul_assoc, mul_assoc, div_mul_cancel₀ _ hD₁, ← mul_assoc]
        linear_combination hm
      rw [h0] at hrel; exact (mul_eq_zero.mp hrel).resolve_right hD₁
    dsimp only [g₀]; rw [hg₁_z]
    exact (one_add_div_one_sub_eq_caratheodoryExtremalThree hD₁ hD₀).symm

private lemma hasDerivAt_iteratedDeriv_two_of_differentiableOn {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) {z : ℂ} (hz : z ∈ U) :
    HasDerivAt (deriv f) (iteratedDeriv 2 f z) z := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact ((hf.deriv hU).differentiableAt (hU.mem_nhds hz)).hasDerivAt

private lemma hasDerivAt_iteratedDeriv_three_of_differentiableOn {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) {z : ℂ} (hz : z ∈ U) :
    HasDerivAt (iteratedDeriv 2 f) (iteratedDeriv 3 f z) z := by
  have hfn : iteratedDeriv 2 f = deriv (deriv f) := funext fun _ ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [hfn, iteratedDeriv_succ, hfn]
  exact (((hf.deriv hU).deriv hU).differentiableAt (hU.mem_nhds hz)).hasDerivAt

private lemma hasDerivAt_cubic (c₁ c₂ c₃ z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ 1 + c₁ * w + c₂ * w ^ 2 + c₃ * w ^ 3)
      (c₁ + 2 * c₂ * z + 3 * c₃ * z ^ 2) z := by
  have h1 : HasDerivAt (fun w : ℂ ↦ 1 + c₁ * w) c₁ z := by
    simpa using ((hasDerivAt_id z).const_mul c₁).const_add 1
  have h2 : HasDerivAt (fun w : ℂ ↦ c₂ * w ^ 2) (2 * c₂ * z) z :=
    ((hasDerivAt_pow 2 z).const_mul c₂).congr_deriv (by ring)
  have h3 : HasDerivAt (fun w : ℂ ↦ c₃ * w ^ 3) (3 * c₃ * z ^ 2) z :=
    ((hasDerivAt_pow 3 z).const_mul c₃).congr_deriv (by ring)
  exact (h1.add h2).add h3

private lemma hasDerivAt_quad (c₀ c₁ c₂ z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ c₀ + 2 * c₁ * w + 3 * c₂ * w ^ 2) (2 * c₁ + 6 * c₂ * z) z := by
  have h1 : HasDerivAt (fun w : ℂ ↦ c₀ + 2 * c₁ * w) (2 * c₁) z := by
    simpa using ((hasDerivAt_id z).const_mul (2 * c₁)).const_add c₀
  exact h1.add (((hasDerivAt_pow 2 z).const_mul (3 * c₂)).congr_deriv (by ring))

private lemma taylorCoeffZero_caratheodoryExtremalThree_one_two_three (u₁ u₂ u₃ : ℂ) :
    Complex.taylorCoeffZero (caratheodoryExtremalThree u₁ u₂ u₃) 1 = 2 * u₁ ∧
      Complex.taylorCoeffZero (caratheodoryExtremalThree u₁ u₂ u₃) 2 =
        2 * u₁ ^ 2 + 2 * ((1 - ‖u₁‖ ^ 2 : ℝ) : ℂ) * u₂ ∧
      Complex.taylorCoeffZero (caratheodoryExtremalThree u₁ u₂ u₃) 3 =
        2 * u₁ ^ 3 + 4 * ((1 - ‖u₁‖ ^ 2 : ℝ) : ℂ) * u₁ * u₂ -
          2 * ((1 - ‖u₁‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ u₁ * u₂ ^ 2 +
          2 * ((1 - ‖u₁‖ ^ 2 : ℝ) : ℂ) * ((1 - ‖u₂‖ ^ 2 : ℝ) : ℂ) * u₃ := by
  let a₁ : ℂ := starRingEnd ℂ u₂ * u₃ + starRingEnd ℂ u₁ * u₂ + u₁
  let a₂ : ℂ := starRingEnd ℂ u₁ * u₃ + u₁ * starRingEnd ℂ u₂ * u₃ + u₂
  let b₁ : ℂ := starRingEnd ℂ u₂ * u₃ + starRingEnd ℂ u₁ * u₂ - u₁
  let b₂ : ℂ := starRingEnd ℂ u₁ * u₃ - u₁ * starRingEnd ℂ u₂ * u₃ - u₂
  let N : ℂ → ℂ := fun z ↦ 1 + a₁ * z + a₂ * z ^ 2 + u₃ * z ^ 3
  let D : ℂ → ℂ := fun z ↦ 1 + b₁ * z + b₂ * z ^ 2 + (-u₃) * z ^ 3
  let f : ℂ → ℂ := caratheodoryExtremalThree u₁ u₂ u₃
  have hN_d := hasDerivAt_cubic a₁ a₂ u₃
  have hD_d := hasDerivAt_cubic b₁ b₂ (-u₃)
  let U : Set ℂ := {z : ℂ | D z ≠ 0}
  have hU_open : IsOpen U :=
    isOpen_ne.preimage (continuous_iff_continuousAt.mpr fun z ↦ (hD_d z).continuousAt)
  have h0U : (0 : ℂ) ∈ U := by simp [U, D]
  have hf_eq : f = fun z ↦ N z / D z := funext fun z ↦ by
    simp [f, N, D, a₁, a₂, b₁, b₂, caratheodoryExtremalThree_apply, sub_eq_add_neg, neg_mul]
  have hf_diff : DifferentiableOn ℂ f U := by
    rw [hf_eq]
    exact DifferentiableOn.div (fun z _ ↦ (hN_d z).differentiableAt.differentiableWithinAt)
      (fun z _ ↦ (hD_d z).differentiableAt.differentiableWithinAt) fun _ hz ↦ hz
  have hprod_ev : (fun z ↦ f z * D z) =ᶠ[𝓝 (0 : ℂ)] N := by
    filter_upwards [hU_open.mem_nhds h0U] with z hz; rw [hf_eq]; exact div_mul_cancel₀ (N z) hz
  have hD'_d := hasDerivAt_quad b₁ b₂ (-u₃)
  have hN'_d := hasDerivAt_quad a₁ a₂ u₃
  have hderiv1_ev :
      (fun z ↦ deriv f z * D z + f z * (b₁ + 2 * b₂ * z + 3 * (-u₃) * z ^ 2)) =ᶠ[𝓝 (0 : ℂ)]
        fun z ↦ a₁ + 2 * a₂ * z + 3 * u₃ * z ^ 2 := by
    filter_upwards [hU_open.mem_nhds h0U, hprod_ev.eventuallyEq_nhds] with z hz heq
    have hfd := (hf_diff.differentiableAt (hU_open.mem_nhds hz)).hasDerivAt
    exact (hfd.fun_mul (hD_d z)).deriv.symm.trans (heq.deriv_eq.trans (hN_d z).deriv)
  have hderiv2_ev :
      (fun z ↦ iteratedDeriv 2 f z * D z +
          2 * deriv f z * (b₁ + 2 * b₂ * z + 3 * (-u₃) * z ^ 2) +
          f z * (2 * b₂ + 6 * (-u₃) * z)) =ᶠ[𝓝 (0 : ℂ)]
        fun z ↦ 2 * a₂ + 6 * u₃ * z := by
    filter_upwards [hU_open.mem_nhds h0U, hderiv1_ev.eventuallyEq_nhds] with z hz heq
    have hf1 := (hf_diff.differentiableAt (hU_open.mem_nhds hz)).hasDerivAt
    have hf2 := hasDerivAt_iteratedDeriv_two_of_differentiableOn hU_open hf_diff hz
    linear_combination ((hf2.fun_mul (hD_d z)).fun_add (hf1.fun_mul (hD'_d z))).deriv.symm.trans
      (heq.deriv_eq.trans (hN'_d z).deriv)
  have hf0 : f 0 = 1 := caratheodoryExtremalThree_zero u₁ u₂ u₃
  have hD0 : D 0 = 1 := by simp [D]
  have hc1_raw : deriv f 0 = 2 * u₁ := by
    have h0 := hderiv1_ev.self_of_nhds
    simp only [hf0, hD0, mul_one, one_mul, mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0)] at h0
    dsimp only [a₁, b₁] at h0; linear_combination h0
  have hcast₁ : ((1 - ‖u₁‖ ^ 2 : ℝ) : ℂ) = 1 - u₁ * starRingEnd ℂ u₁ := by
    rw [mul_comm u₁, Complex.conj_mul']; push_cast; rfl
  have hcast₂ : ((1 - ‖u₂‖ ^ 2 : ℝ) : ℂ) = 1 - u₂ * starRingEnd ℂ u₂ := by
    rw [mul_comm u₂, Complex.conj_mul']; push_cast; rfl
  have hc2_raw : iteratedDeriv 2 f 0 / 2 =
      2 * u₁ ^ 2 + 2 * ((1 - ‖u₁‖ ^ 2 : ℝ) : ℂ) * u₂ := by
    have h0 := hderiv2_ev.self_of_nhds
    simp only [hf0, hD0, mul_one, one_mul, mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0),
      hc1_raw] at h0
    rw [hcast₁]; dsimp only [a₂, b₁, b₂] at h0; linear_combination h0 / 2
  have hc3_raw : iteratedDeriv 3 f 0 / 6 =
      2 * u₁ ^ 3 + 4 * ((1 - ‖u₁‖ ^ 2 : ℝ) : ℂ) * u₁ * u₂ -
        2 * ((1 - ‖u₁‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ u₁ * u₂ ^ 2 +
        2 * ((1 - ‖u₁‖ ^ 2 : ℝ) : ℂ) * ((1 - ‖u₂‖ ^ 2 : ℝ) : ℂ) * u₃ := by
    have hf1_0 := (hf_diff.differentiableAt (hU_open.mem_nhds h0U)).hasDerivAt
    have hf2_0 := hasDerivAt_iteratedDeriv_two_of_differentiableOn hU_open hf_diff h0U
    have hf3_0 := hasDerivAt_iteratedDeriv_three_of_differentiableOn hU_open hf_diff h0U
    have hD''0 : HasDerivAt (fun w : ℂ ↦ 2 * b₂ + 6 * (-u₃) * w) (6 * (-u₃)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (6 * (-u₃))).const_add (2 * b₂)
    have hN''0 : HasDerivAt (fun w : ℂ ↦ 2 * a₂ + 6 * u₃ * w) (6 * u₃) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (6 * u₃)).const_add (2 * a₂)
    have hEq := (((hf3_0.fun_mul (hD_d 0)).fun_add
      ((hf2_0.const_mul 2).fun_mul (hD'_d 0))).fun_add (hf1_0.fun_mul hD''0)).deriv.symm.trans
      (hderiv2_ev.deriv_eq.trans hN''0.deriv)
    have hc2_full : iteratedDeriv 2 f 0 =
        2 * (2 * u₁ ^ 2 + 2 * (1 - u₁ * starRingEnd ℂ u₁) * u₂) := by
      rw [← hcast₁]; linear_combination 2 * hc2_raw
    simp only [hf0, mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0), hc1_raw, hc2_full] at hEq
    rw [hcast₁, hcast₂]; dsimp only [b₁, b₂] at hEq; linear_combination hEq / 6
  exact ⟨by rwa [Complex.taylorCoeffZero_one], by rwa [Complex.taylorCoeffZero_two],
    by rwa [Complex.taylorCoeffZero_three]⟩

/-- First Taylor coefficient at `0` of `caratheodoryExtremalThree u₁ u₂ u₃`. -/
theorem taylorCoeffZero_caratheodoryExtremalThree_one (u₁ u₂ u₃ : ℂ) :
    Complex.taylorCoeffZero (caratheodoryExtremalThree u₁ u₂ u₃) 1 = 2 * u₁ :=
  (taylorCoeffZero_caratheodoryExtremalThree_one_two_three u₁ u₂ u₃).1

/-- Second Taylor coefficient at `0` of `caratheodoryExtremalThree u₁ u₂ u₃`. -/
theorem taylorCoeffZero_caratheodoryExtremalThree_two (u₁ u₂ u₃ : ℂ) :
    Complex.taylorCoeffZero (caratheodoryExtremalThree u₁ u₂ u₃) 2 =
      2 * u₁ ^ 2 + 2 * ((1 - ‖u₁‖ ^ 2 : ℝ) : ℂ) * u₂ :=
  (taylorCoeffZero_caratheodoryExtremalThree_one_two_three u₁ u₂ u₃).2.1

/-- Third Taylor coefficient at `0` of `caratheodoryExtremalThree u₁ u₂ u₃`. -/
theorem taylorCoeffZero_caratheodoryExtremalThree_three (u₁ u₂ u₃ : ℂ) :
    Complex.taylorCoeffZero (caratheodoryExtremalThree u₁ u₂ u₃) 3 =
      2 * u₁ ^ 3 + 4 * ((1 - ‖u₁‖ ^ 2 : ℝ) : ℂ) * u₁ * u₂ -
        2 * ((1 - ‖u₁‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ u₁ * u₂ ^ 2 +
        2 * ((1 - ‖u₁‖ ^ 2 : ℝ) : ℂ) * ((1 - ‖u₂‖ ^ 2 : ℝ) : ℂ) * u₃ :=
  (taylorCoeffZero_caratheodoryExtremalThree_one_two_three u₁ u₂ u₃).2.2

private lemma isSchwarzMap_dslope_one_two_three {ω : ℂ → ℂ} (hω : Complex.IsSchwarzMap ω) :
    DifferentiableOn ℂ (dslope ω 0) (ball 0 1) ∧ dslope ω 0 0 = deriv ω 0 ∧
      (∀ z : ℂ, ω z = z * dslope ω 0 z) ∧ iteratedDeriv 2 ω 0 / 2 = deriv (dslope ω 0) 0 ∧
      iteratedDeriv 3 ω 0 / 6 = iteratedDeriv 2 (dslope ω 0) 0 / 2 := by
  let ψ : ℂ → ℂ := dslope ω 0
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hψ_diff : DifferentiableOn ℂ ψ (ball 0 1) :=
    (_root_.Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h0_mem)).mpr hω.differentiableOn
  have hψ0 : ψ 0 = deriv ω 0 := dslope_same ω 0
  have hω_eq : ∀ z : ℂ, ω z = z * ψ z := fun z ↦ by
    have h := sub_smul_dslope ω 0 z
    rw [sub_zero, smul_eq_mul, hω.map_zero, sub_zero] at h; exact h.symm
  have hderiv1_ev : deriv ω =ᶠ[𝓝 (0 : ℂ)] fun z ↦ ψ z + z * deriv ψ z := by
    filter_upwards [isOpen_ball.mem_nhds h0_mem] with z hz
    have hψz := (hψ_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hωz : HasDerivAt ω (1 * ψ z + z * deriv ψ z) z := by
      rw [show ω = fun w ↦ w * ψ w from funext hω_eq]; exact (hasDerivAt_id' z).fun_mul hψz
    simpa [one_mul] using hωz.deriv
  have hderiv2_ev : iteratedDeriv 2 ω =ᶠ[𝓝 (0 : ℂ)]
      fun z ↦ 2 * deriv ψ z + z * iteratedDeriv 2 ψ z := by
    filter_upwards [isOpen_ball.mem_nhds h0_mem, hderiv1_ev.eventuallyEq_nhds] with z hz heq
    have hψ1 := (hψ_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hψ2 := hasDerivAt_iteratedDeriv_two_of_differentiableOn isOpen_ball hψ_diff hz
    rw [iteratedDeriv_succ, iteratedDeriv_one, heq.deriv_eq,
      (hψ1.fun_add ((hasDerivAt_id' z).fun_mul hψ2)).deriv]; ring
  have h3_eq : iteratedDeriv 3 ω 0 / 6 = iteratedDeriv 2 ψ 0 / 2 := by
    have hψ2_0 := hasDerivAt_iteratedDeriv_two_of_differentiableOn isOpen_ball hψ_diff h0_mem
    have hψ3_0 := hasDerivAt_iteratedDeriv_three_of_differentiableOn isOpen_ball hψ_diff h0_mem
    rw [iteratedDeriv_succ, hderiv2_ev.deriv_eq,
      ((hψ2_0.const_mul 2).fun_add ((hasDerivAt_id' (0 : ℂ)).fun_mul hψ3_0)).deriv]; ring
  exact ⟨hψ_diff, hψ0, hω_eq, by linear_combination hderiv2_ev.self_of_nhds / 2, h3_eq⟩

private lemma isSchwarzMap_eqOn_mul_of_norm_deriv_zero_eq_one {ω : ℂ → ℂ}
    (hω : Complex.IsSchwarzMap ω) (hnorm : ‖deriv ω 0‖ = 1) :
    EqOn ω (fun z ↦ deriv ω 0 * z) (ball 0 1) := by
  obtain ⟨hψ_diff, hψ0, hω_eq, _, _⟩ := isSchwarzMap_dslope_one_two_three hω
  have hismax : IsMaxOn (norm ∘ dslope ω 0) (ball 0 1) 0 := fun z hz ↦ by
    simp only [Function.comp_apply, hψ0, hnorm]; exact hω.norm_dslope_le_one hz
  have hconst := Complex.eq_const_of_exists_max hψ_diff (mem_ball_self one_pos) hismax
  intro z hz; rw [hω_eq z, hconst hz, Function.const_apply, hψ0, mul_comm]

private lemma isSchwarzMap_moebius_dslope_one_two {ω : ℂ → ℂ} (hω : Complex.IsSchwarzMap ω)
    (ht₁ : ‖deriv ω 0‖ < 1) :
    let t₁ := deriv ω 0
    let g : ℂ → ℂ := fun z ↦ (dslope ω 0 z - t₁) / (1 - starRingEnd ℂ t₁ * dslope ω 0 z)
    MapsTo (dslope ω 0) (ball 0 1) (ball 0 1) ∧ Complex.IsSchwarzMap g ∧
      iteratedDeriv 2 ω 0 / 2 = ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * deriv g 0 ∧
      iteratedDeriv 3 ω 0 / 6 =
        ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * (iteratedDeriv 2 g 0 / 2) -
          ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ t₁ * (deriv g 0) ^ 2 := by
  intro t₁ g
  obtain ⟨hψ_diff, hψ0, _, hω2, hω3⟩ := isSchwarzMap_dslope_one_two_three hω
  let ψ : ℂ → ℂ := dslope ω 0
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hψ_maps : MapsTo ψ (ball 0 1) (ball 0 1) := fun z hz ↦ by
    rw [mem_ball_zero_iff]
    refine lt_of_le_of_ne (hω.norm_dslope_le_one hz) fun hmax ↦ ?_
    have hismax : IsMaxOn (norm ∘ ψ) (ball 0 1) z := fun w hw ↦ by
      simp only [Function.comp_apply, hmax]; exact hω.norm_dslope_le_one hw
    have hconst : EqOn ψ (Function.const ℂ (ψ z)) (ball 0 1) :=
      Complex.eq_const_of_exists_max hψ_diff hz hismax
    have h0 : ‖ψ 0‖ = 1 := by rw [hconst h0_mem]; exact hmax
    have h0' : ‖deriv ω 0‖ = 1 := by rwa [show ψ 0 = deriv ω 0 from hψ0] at h0
    linarith
  have hg : Complex.IsSchwarzMap g := Complex.isSchwarzMap_iff.mpr
    ⟨(TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one ht₁).comp hψ_diff hψ_maps,
      (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one ht₁).comp hψ_maps, by
        dsimp only [g, t₁]; rw [dslope_same]; simp⟩
  let c : ℂ := starRingEnd ℂ t₁
  have hbilin : (fun z ↦ ψ z * (1 + c * g z)) =ᶠ[𝓝 (0 : ℂ)] fun z ↦ t₁ + g z := by
    filter_upwards [isOpen_ball.mem_nhds h0_mem] with z hz
    have hden_ne : 1 - c * ψ z ≠ 0 := by
      rw [sub_eq_add_neg]; refine one_add_ne_zero_of_norm_lt_one ?_
      rw [norm_neg, norm_mul, Complex.norm_conj]; dsimp only [t₁]
      nlinarith [mem_ball_zero_iff.mp (hψ_maps hz), norm_nonneg (deriv ω 0), norm_nonneg (ψ z)]
    linear_combination -(div_mul_cancel₀ (ψ z - t₁) hden_ne)
  have hderiv1_ev :
      (fun z ↦ deriv ψ z * (1 + c * g z) + c * ψ z * deriv g z) =ᶠ[𝓝 (0 : ℂ)] deriv g := by
    filter_upwards [isOpen_ball.mem_nhds h0_mem, hbilin.eventuallyEq_nhds] with z hz heq
    have hψd : HasDerivAt ψ (deriv ψ z) z :=
      (hψ_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hgd : HasDerivAt g (deriv g z) z :=
      (hg.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    linear_combination (hψd.fun_mul ((hgd.const_mul c).const_add 1)).deriv.symm.trans
      (heq.deriv_eq.trans (hgd.const_add t₁).deriv)
  have h1t₁_eq : 1 - c * t₁ = ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) := by
    dsimp only [c]; rw [Complex.conj_mul']; push_cast; rfl
  have hdψ0 : deriv ψ 0 = ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * deriv g 0 := by
    have h0 := hderiv1_ev.self_of_nhds
    simp only [hg.map_zero, mul_zero, add_zero, mul_one, show ψ 0 = t₁ from hψ0] at h0
    rw [← h1t₁_eq]; linear_combination h0
  have hd2ψ0 : iteratedDeriv 2 ψ 0 / 2 =
      ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * (iteratedDeriv 2 g 0 / 2) -
        ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * c * (deriv g 0) ^ 2 := by
    have hψ1 : HasDerivAt ψ (deriv ψ 0) 0 :=
      (hψ_diff.differentiableAt (isOpen_ball.mem_nhds h0_mem)).hasDerivAt
    have hψ2 : HasDerivAt (deriv ψ) (iteratedDeriv 2 ψ 0) 0 :=
      hasDerivAt_iteratedDeriv_two_of_differentiableOn isOpen_ball hψ_diff h0_mem
    have hg1 : HasDerivAt g (deriv g 0) 0 :=
      (hg.differentiableOn.differentiableAt (isOpen_ball.mem_nhds h0_mem)).hasDerivAt
    have hg2 : HasDerivAt (deriv g) (iteratedDeriv 2 g 0) 0 :=
      hasDerivAt_iteratedDeriv_two_of_differentiableOn isOpen_ball hg.differentiableOn h0_mem
    have hEq := ((hψ2.fun_mul ((hg1.const_mul c).const_add 1)).fun_add
      ((hψ1.const_mul c).fun_mul hg2)).deriv.symm.trans (hderiv1_ev.deriv_eq.trans hg2.deriv)
    simp only [hg.map_zero, mul_zero, add_zero, mul_one, show ψ 0 = t₁ from hψ0] at hEq
    rw [hdψ0] at hEq; rw [← h1t₁_eq] at hEq ⊢; linear_combination hEq / 2
  exact ⟨hψ_maps, hg, hω2.trans hdψ0, hω3.trans hd2ψ0⟩

private lemma cayleySchwarzMap_deriv_one_two_three {p : ℂ → ℂ}
    (hp : Complex.IsNormalizedCaratheodory p) :
    let ω := Complex.cayleySchwarzMap p
    Complex.IsSchwarzMap ω ∧ deriv p 0 = 2 * deriv ω 0 ∧
      iteratedDeriv 2 p 0 / 2 = 2 * (deriv ω 0) ^ 2 + 2 * (iteratedDeriv 2 ω 0 / 2) ∧
      iteratedDeriv 3 p 0 / 6 =
        2 * (iteratedDeriv 3 ω 0 / 6 + 2 * deriv ω 0 * (iteratedDeriv 2 ω 0 / 2) +
          (deriv ω 0) ^ 3) := by
  intro ω; obtain ⟨hω_diff, hω0, hω_norm, hp_eq⟩ := hp.cayleySchwarzMap_spec
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hω : Complex.IsSchwarzMap ω := Complex.isSchwarzMap_iff.mpr
    ⟨hω_diff, fun z hz ↦ mem_ball_zero_iff.mpr ((hω_norm z hz).trans_lt (mem_ball_zero_iff.mp hz)),
      hω0⟩
  have hp_diff : DifferentiableOn ℂ p (ball 0 1) :=
    (Complex.isCaratheodoryOnDisc_iff.mp (Complex.isNormalizedCaratheodory_iff.mp hp).1).1
  have hp0 : p 0 = 1 := (Complex.isNormalizedCaratheodory_iff.mp hp).2
  have hrel : (fun z ↦ p z * (1 - ω z)) =ᶠ[𝓝 (0 : ℂ)] fun z ↦ 1 + ω z := by
    filter_upwards [isOpen_ball.mem_nhds h0_mem] with z hz
    rw [hp_eq z hz, div_mul_cancel₀ _
      (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp (hω.mapsTo hz))).ne_zero]
  have hderiv1 : (fun z ↦ deriv p z * (1 - ω z) - p z * deriv ω z) =ᶠ[𝓝 (0 : ℂ)] deriv ω := by
    filter_upwards [isOpen_ball.mem_nhds h0_mem, hrel.eventuallyEq_nhds] with z hz heq
    have hpd := (hp_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hωd := (hω.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    linear_combination (hpd.fun_mul (hωd.const_sub 1)).deriv.symm.trans
      (heq.deriv_eq.trans (hωd.const_add 1).deriv)
  have hderiv2 :
      (fun z ↦ iteratedDeriv 2 p z * (1 - ω z) - 2 * deriv p z * deriv ω z -
        p z * iteratedDeriv 2 ω z) =ᶠ[𝓝 (0 : ℂ)] iteratedDeriv 2 ω := by
    filter_upwards [isOpen_ball.mem_nhds h0_mem, hderiv1.eventuallyEq_nhds] with z hz heq
    have hp1 := (hp_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hp2 := hasDerivAt_iteratedDeriv_two_of_differentiableOn isOpen_ball hp_diff hz
    have hω1 := (hω.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hω2 := hasDerivAt_iteratedDeriv_two_of_differentiableOn isOpen_ball hω.differentiableOn hz
    linear_combination ((hp2.fun_mul (hω1.const_sub 1)).fun_sub (hp1.fun_mul hω2)).deriv.symm.trans
      (heq.deriv_eq.trans hω2.deriv)
  have hc1 : deriv p 0 = 2 * deriv ω 0 := by
    have h0 := hderiv1.self_of_nhds
    simp only [hp0, hω.map_zero, sub_zero, mul_one, one_mul] at h0; linear_combination h0
  have hc2 : iteratedDeriv 2 p 0 / 2 = 2 * (deriv ω 0) ^ 2 + 2 * (iteratedDeriv 2 ω 0 / 2) := by
    have h0 := hderiv2.self_of_nhds
    simp only [hp0, hω.map_zero, sub_zero, mul_one, one_mul, hc1] at h0; linear_combination h0 / 2
  have hc3 : iteratedDeriv 3 p 0 / 6 =
      2 * (iteratedDeriv 3 ω 0 / 6 + 2 * deriv ω 0 * (iteratedDeriv 2 ω 0 / 2) +
        (deriv ω 0) ^ 3) := by
    have hp1 := (hp_diff.differentiableAt (isOpen_ball.mem_nhds h0_mem)).hasDerivAt
    have hp2 := hasDerivAt_iteratedDeriv_two_of_differentiableOn isOpen_ball hp_diff h0_mem
    have hp3 := hasDerivAt_iteratedDeriv_three_of_differentiableOn isOpen_ball hp_diff h0_mem
    have hω1 := (hω.differentiableOn.differentiableAt (isOpen_ball.mem_nhds h0_mem)).hasDerivAt
    have hω2 := hasDerivAt_iteratedDeriv_two_of_differentiableOn isOpen_ball hω.differentiableOn
      h0_mem
    have hω3 := hasDerivAt_iteratedDeriv_three_of_differentiableOn isOpen_ball hω.differentiableOn
      h0_mem
    have hEq := (((hp3.fun_mul (hω1.const_sub 1)).fun_sub
      ((hp2.const_mul 2).fun_mul hω2)).fun_sub (hp1.fun_mul hω3)).deriv.symm.trans
      (hderiv2.deriv_eq.trans hω3.deriv)
    simp only [hp0, hω.map_zero, sub_zero, mul_one, one_mul] at hEq
    linear_combination hEq / 6 + (deriv ω 0) * hc2 + (iteratedDeriv 2 ω 0 / 2) * hc1
  exact ⟨hω, hc1, hc2, hc3⟩

/-- **Third-order extremal boundary uniqueness (`‖u₁‖ < 1`, `‖u₂‖ < 1`, `‖u₃‖ = 1`).** If `h` is a
normalized Carathéodory function whose first three Taylor coefficients at `0` agree with the
Cho–Kowalczyk–Lecko formulas for `u₁, u₂, u₃` satisfying `‖u₁‖ < 1`, `‖u₂‖ < 1`, and `‖u₃‖ = 1`,
then `h` agrees with `caratheodoryExtremalThree u₁ u₂ u₃` on `Metric.ball (0 : ℂ) 1`. -/
theorem eqOn_caratheodoryExtremalThree_of_coeff {h : ℂ → ℂ}
    (hp : Complex.IsNormalizedCaratheodory h) {u₁ u₂ u₃ : ℂ}
    (hu₁ : ‖u₁‖ < 1) (hu₂ : ‖u₂‖ < 1) (hu₃ : ‖u₃‖ = 1)
    (hh₁ : Complex.taylorCoeffZero h 1 = 2 * u₁)
    (hh₂ : Complex.taylorCoeffZero h 2 = 2 * u₁ ^ 2 + 2 * ((1 - ‖u₁‖ ^ 2 : ℝ) : ℂ) * u₂)
    (hh₃ : Complex.taylorCoeffZero h 3 =
      2 * u₁ ^ 3 + 4 * ((1 - ‖u₁‖ ^ 2 : ℝ) : ℂ) * u₁ * u₂ -
        2 * ((1 - ‖u₁‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ u₁ * u₂ ^ 2 +
        2 * ((1 - ‖u₁‖ ^ 2 : ℝ) : ℂ) * ((1 - ‖u₂‖ ^ 2 : ℝ) : ℂ) * u₃) :
    EqOn h (caratheodoryExtremalThree u₁ u₂ u₃) (ball 0 1) := by
  rw [Complex.taylorCoeffZero_one] at hh₁
  rw [Complex.taylorCoeffZero_two] at hh₂
  rw [Complex.taylorCoeffZero_three] at hh₃
  obtain ⟨hω, hc1, hc2, hc3⟩ := cayleySchwarzMap_deriv_one_two_three hp
  set ω : ℂ → ℂ := Complex.cayleySchwarzMap h
  have hdω : deriv ω 0 = u₁ := by linear_combination -(hh₁.symm.trans hc1) / 2
  have h1u₁_ne : ((1 - ‖u₁‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by nlinarith [norm_nonneg u₁])
  have h1u₂_ne : ((1 - ‖u₂‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by nlinarith [norm_nonneg u₂])
  have hω2 : iteratedDeriv 2 ω 0 / 2 = ((1 - ‖u₁‖ ^ 2 : ℝ) : ℂ) * u₂ := by
    have hsub := hh₂.symm.trans hc2; rw [hdω] at hsub; linear_combination -hsub / 2
  have hω3 : iteratedDeriv 3 ω 0 / 6 =
      -((1 - ‖u₁‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ u₁ * u₂ ^ 2 +
        ((1 - ‖u₁‖ ^ 2 : ℝ) : ℂ) * ((1 - ‖u₂‖ ^ 2 : ℝ) : ℂ) * u₃ := by
    have hsub := hh₃.symm.trans hc3; rw [hdω, hω2] at hsub; linear_combination -hsub / 2
  obtain ⟨hψ_maps, hg, hω2_g, hω3_g⟩ := isSchwarzMap_moebius_dslope_one_two hω (by rwa [hdω])
  let g : ℂ → ℂ := fun z ↦ (dslope ω 0 z - u₁) / (1 - starRingEnd ℂ u₁ * dslope ω 0 z)
  have hg' : Complex.IsSchwarzMap g := by rwa [hdω] at hg
  have hdg : deriv g 0 = u₂ := by
    rw [hdω] at hω2_g
    change iteratedDeriv 2 ω 0 / 2 = ((1 - ‖u₁‖ ^ 2 : ℝ) : ℂ) * deriv g 0 at hω2_g
    exact mul_left_cancel₀ h1u₁_ne (hω2.symm.trans hω2_g).symm
  have hg2 : iteratedDeriv 2 g 0 / 2 = ((1 - ‖u₂‖ ^ 2 : ℝ) : ℂ) * u₃ := by
    rw [hdω] at hω3_g
    change iteratedDeriv 3 ω 0 / 6 =
      ((1 - ‖u₁‖ ^ 2 : ℝ) : ℂ) * (iteratedDeriv 2 g 0 / 2) -
        ((1 - ‖u₁‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ u₁ * (deriv g 0) ^ 2 at hω3_g
    rw [hdg] at hω3_g
    exact mul_left_cancel₀ h1u₁_ne (by linear_combination -(hω3.symm.trans hω3_g))
  obtain ⟨hφ_maps, hk, hg2_k, _⟩ := isSchwarzMap_moebius_dslope_one_two hg' (by rwa [hdg])
  let k : ℂ → ℂ := fun z ↦ (dslope g 0 z - u₂) / (1 - starRingEnd ℂ u₂ * dslope g 0 z)
  have hk' : Complex.IsSchwarzMap k := by rwa [hdg] at hk
  have hdk : deriv k 0 = u₃ := by
    rw [hdg] at hg2_k
    change iteratedDeriv 2 g 0 / 2 = ((1 - ‖u₂‖ ^ 2 : ℝ) : ℂ) * deriv k 0 at hg2_k
    exact mul_left_cancel₀ h1u₂_ne (hg2.symm.trans hg2_k).symm
  have hk_eq : EqOn k (fun z ↦ u₃ * z) (ball 0 1) := by
    simpa [hdk] using isSchwarzMap_eqOn_mul_of_norm_deriv_zero_eq_one hk' (by rwa [hdk])
  intro z hz
  have hinv₂ := TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one hu₂ (hφ_maps hz)
  have hφ_z : dslope g 0 z = (u₂ + u₃ * z) / (1 + starRingEnd ℂ u₂ * u₃ * z) := by
    have hkz : (dslope g 0 z - u₂) / (1 - starRingEnd ℂ u₂ * dslope g 0 z) = u₃ * z := hk_eq hz
    dsimp only at hinv₂; rw [hkz] at hinv₂
    simpa only [sub_neg_eq_add, map_neg, neg_mul, add_comm (u₃ * z) u₂, mul_assoc] using hinv₂.symm
  have hgz : g z = z * ((u₂ + u₃ * z) / (1 + starRingEnd ℂ u₂ * u₃ * z)) := by
    rw [(isSchwarzMap_dslope_one_two_three hg').2.2.1 z, hφ_z]
  have hinv₁ := TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one hu₁ (hψ_maps hz)
  have hψ_z : dslope ω 0 z = (u₁ + g z) / (1 + starRingEnd ℂ u₁ * g z) := by
    dsimp only at hinv₁
    simpa only [g, sub_neg_eq_add, map_neg, neg_mul, add_comm (g z) u₁] using hinv₁.symm
  have hD₁ : 1 + starRingEnd ℂ u₂ * u₃ * z ≠ 0 := one_add_ne_zero_of_norm_lt_one <| by
    rw [norm_mul, norm_mul, Complex.norm_conj, hu₃, mul_one]
    nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg u₂, norm_nonneg z]
  have hden_g₀ : 1 + starRingEnd ℂ u₁ * g z ≠ 0 := one_add_ne_zero_of_norm_lt_one <| by
    rw [norm_mul, Complex.norm_conj]
    nlinarith [mem_ball_zero_iff.mp (hg'.mapsTo hz), norm_nonneg u₁, norm_nonneg (g z)]
  have hD₀ : 1 + starRingEnd ℂ u₂ * u₃ * z + starRingEnd ℂ u₁ * z * (u₂ + u₃ * z) ≠ 0 := by
    intro h0; apply hden_g₀
    have hrel : (1 + starRingEnd ℂ u₁ * g z) * (1 + starRingEnd ℂ u₂ * u₃ * z) =
        1 + starRingEnd ℂ u₂ * u₃ * z + starRingEnd ℂ u₁ * z * (u₂ + u₃ * z) := by
      rw [hgz]
      have hm : starRingEnd ℂ u₁ * (z * ((u₂ + u₃ * z) / (1 + starRingEnd ℂ u₂ * u₃ * z))) *
          (1 + starRingEnd ℂ u₂ * u₃ * z) = starRingEnd ℂ u₁ * z * (u₂ + u₃ * z) := by
        rw [mul_assoc, mul_assoc, div_mul_cancel₀ _ hD₁, ← mul_assoc]
      linear_combination hm
    rw [h0] at hrel; exact (mul_eq_zero.mp hrel).resolve_right hD₁
  rw [hp.cayleySchwarzMap_spec.2.2.2 z hz, show Complex.cayleySchwarzMap h z = ω z from rfl,
    (isSchwarzMap_dslope_one_two_three hω).2.2.1 z, hψ_z, hgz]
  exact one_add_div_one_sub_eq_caratheodoryExtremalThree hD₁ hD₀

end ExtremalUniqueness

/-! ### Starlike Carathéodory Hankel functional inequality -/

section StarlikeHankel

private lemma starlike_poly_bound {t β μ : ℝ} (ht0 : 0 ≤ t) (ht2 : t ≤ 2)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hμ1 : μ ≤ 1) :
    |(4 * μ - 3) + 12 * (μ - 1) * β + 4 * (2 * μ - 3) * β ^ 2| * t ^ 4 +
      (4 - t ^ 2) * ((|(8 * μ - 6) + 12 * (μ - 1) * β| + 4 * μ - 3) * t ^ 2 + 12) ≤
      48 * (9 - 8 * μ) := by
  let A : ℝ := (4 * μ - 3) + 12 * (μ - 1) * β + 4 * (2 * μ - 3) * β ^ 2
  let B : ℝ := (8 * μ - 6) + 12 * (μ - 1) * β
  change |A| * t ^ 4 + (4 - t ^ 2) * ((|B| + 4 * μ - 3) * t ^ 2 + 12) ≤ 48 * (9 - 8 * μ)
  have ht_sq0 : 0 ≤ t ^ 2 := sq_nonneg t
  have ht_sq4 : t ^ 2 ≤ 4 := by nlinarith
  have h4t : 0 ≤ 4 - t ^ 2 := by linarith
  have hA_upper : A ≤ 4 * μ - 3 := by dsimp only [A]; nlinarith [sq_nonneg β]
  have hA_lower : 24 * μ - 27 ≤ A := by
    dsimp only [A]
    have h1 : 12 * (μ - 1) ≤ 12 * (μ - 1) * β := by nlinarith
    have h2 : 4 * (2 * μ - 3) ≤ 4 * (2 * μ - 3) * β ^ 2 := by nlinarith [sq_nonneg β]
    linarith
  have hA_abs : |A| ≤ 27 - 24 * μ := by rw [abs_le]; constructor <;> linarith
  have hB_upper : B ≤ 8 * μ - 6 := by dsimp only [B]; nlinarith
  have hB_lower : 20 * μ - 18 ≤ B := by dsimp only [B]; nlinarith
  refine (add_le_add_left (mul_le_mul_of_nonneg_right hA_abs (by positivity)) _).trans ?_
  let u : ℝ := t ^ 2
  rcases le_total B 0 with hB_neg | hB_pos
  · have hB_le : |B| ≤ 18 - 20 * μ := by rw [abs_of_nonpos hB_neg]; linarith
    have hstepB : (27 - 24 * μ) * t ^ 4 + (4 - t ^ 2) * ((|B| + 4 * μ - 3) * t ^ 2 + 12) ≤
        (27 - 24 * μ) * t ^ 4 + (4 - t ^ 2) * ((18 - 20 * μ + 4 * μ - 3) * t ^ 2 + 12) := by
      nlinarith [mul_nonneg h4t ht_sq0]
    refine hstepB.trans ?_
    have hid : (27 - 24 * μ) * t ^ 4 + (4 - t ^ 2) * ((18 - 20 * μ + 4 * μ - 3) * t ^ 2 + 12) =
        48 * (9 - 8 * μ) - (4 - u) * (96 * (1 - μ) + (12 - 8 * μ) * u) := by dsimp only [u]; ring
    rw [hid]; linarith [mul_nonneg (show 0 ≤ 4 - u by dsimp only [u]; linarith)
      (show 0 ≤ 96 * (1 - μ) + (12 - 8 * μ) * u by dsimp only [u]; nlinarith)]
  · have hB_le : |B| ≤ 8 * μ - 6 := by rw [abs_of_nonneg hB_pos]; exact hB_upper
    have hstepB : (27 - 24 * μ) * t ^ 4 + (4 - t ^ 2) * ((|B| + 4 * μ - 3) * t ^ 2 + 12) ≤
        (27 - 24 * μ) * t ^ 4 + (4 - t ^ 2) * ((8 * μ - 6 + 4 * μ - 3) * t ^ 2 + 12) := by
      nlinarith [mul_nonneg h4t ht_sq0]
    refine hstepB.trans ?_
    have hid : (27 - 24 * μ) * t ^ 4 + (4 - t ^ 2) * ((8 * μ - 6 + 4 * μ - 3) * t ^ 2 + 12) =
        48 * (9 - 8 * μ) - 12 * (4 - u) * (8 * (1 - μ) + (3 - 3 * μ) * u) := by
      dsimp only [u]; ring
    rw [hid]; linarith [mul_nonneg (show 0 ≤ 12 * (4 - u) by dsimp only [u]; linarith)
      (show 0 ≤ 8 * (1 - μ) + (3 - 3 * μ) * u by dsimp only [u]; nlinarith)]

/-- **Sharp scalar Carathéodory Hankel functional bound for starlike mappings of order `α`.**
For `0 ≤ α < 1`, `0 ≤ μ ≤ 1`, and any normalized Carathéodory function `h`, the weighted degree-`4`
combination of `h₁ = Complex.taylorCoeffZero h 1`, `h₂ = Complex.taylorCoeffZero h 2`, and
`h₃ = Complex.taylorCoeffZero h 3` has norm at most `12 * (9 - 8 * μ)`. -/
theorem norm_starlike_caratheodory_hankel_le {α μ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) {h : ℂ → ℂ} (hh : Complex.IsNormalizedCaratheodory h) :
    let h₁ := Complex.taylorCoeffZero h 1
    let h₂ := Complex.taylorCoeffZero h 2
    let h₃ := Complex.taylorCoeffZero h 3
    ‖4 * (μ : ℂ) * h₁ * h₃ - 3 * h₂ ^ 2 +
        6 * ((μ - 1 : ℝ) : ℂ) * ((1 - α : ℝ) : ℂ) * h₁ ^ 2 * h₂ +
        ((2 * μ - 3 : ℝ) : ℂ) * ((1 - α : ℝ) : ℂ) ^ 2 * h₁ ^ 4‖ ≤
      12 * (9 - 8 * μ) := by
  intro h₁ h₂ h₃
  obtain ⟨ζ, hζ_norm, hhR, hcoeff, himR, hreR⟩ := exists_rotation_taylorCoeffZero_im_zero_nonneg hh
  let r₁ : ℂ := Complex.taylorCoeffZero (fun z ↦ h (ζ * z)) 1
  let r₂ : ℂ := Complex.taylorCoeffZero (fun z ↦ h (ζ * z)) 2
  let r₃ : ℂ := Complex.taylorCoeffZero (fun z ↦ h (ζ * z)) 3
  have hr₁ : r₁ = ζ * h₁ := by rw [← pow_one ζ]; exact hcoeff 1
  have hhom : 4 * (μ : ℂ) * r₁ * r₃ - 3 * r₂ ^ 2 +
      6 * ((μ - 1 : ℝ) : ℂ) * ((1 - α : ℝ) : ℂ) * r₁ ^ 2 * r₂ +
      ((2 * μ - 3 : ℝ) : ℂ) * ((1 - α : ℝ) : ℂ) ^ 2 * r₁ ^ 4 =
    ζ ^ 4 * (4 * (μ : ℂ) * h₁ * h₃ - 3 * h₂ ^ 2 +
      6 * ((μ - 1 : ℝ) : ℂ) * ((1 - α : ℝ) : ℂ) * h₁ ^ 2 * h₂ +
      ((2 * μ - 3 : ℝ) : ℂ) * ((1 - α : ℝ) : ℂ) ^ 2 * h₁ ^ 4) := by
    rw [hr₁, show r₂ = ζ ^ 2 * h₂ from hcoeff 2, show r₃ = ζ ^ 3 * h₃ from hcoeff 3]; ring
  have hnorm_rot :
      ‖4 * (μ : ℂ) * h₁ * h₃ - 3 * h₂ ^ 2 +
          6 * ((μ - 1 : ℝ) : ℂ) * ((1 - α : ℝ) : ℂ) * h₁ ^ 2 * h₂ +
          ((2 * μ - 3 : ℝ) : ℂ) * ((1 - α : ℝ) : ℂ) ^ 2 * h₁ ^ 4‖ =
        ‖4 * (μ : ℂ) * r₁ * r₃ - 3 * r₂ ^ 2 +
          6 * ((μ - 1 : ℝ) : ℂ) * ((1 - α : ℝ) : ℂ) * r₁ ^ 2 * r₂ +
          ((2 * μ - 3 : ℝ) : ℂ) * ((1 - α : ℝ) : ℂ) ^ 2 * r₁ ^ 4‖ := by
    rw [hhom, norm_mul, norm_pow, hζ_norm, one_pow, one_mul]
  rw [hnorm_rot]
  obtain ⟨x, η, hx, hη, eq2, eq3⟩ := exists_liberaZlotkiewicz_taylorCoeffZero hhR himR hreR
  change 2 * r₂ = r₁ ^ 2 + x * (4 - r₁ ^ 2) at eq2
  change 4 * r₃ = r₁ ^ 3 + 2 * r₁ * (4 - r₁ ^ 2) * x - r₁ * (4 - r₁ ^ 2) * x ^ 2 +
    2 * (4 - r₁ ^ 2) * ((1 - ‖x‖ ^ 2 : ℝ) : ℂ) * η at eq3
  let t : ℝ := r₁.re
  have ht0 : 0 ≤ t := hreR
  have hr₁_eq : r₁ = (t : ℂ) := by
    have h := Complex.re_add_im r₁; change r₁.im = 0 at himR
    rw [himR, Complex.ofReal_zero, zero_mul, add_zero] at h; exact h.symm
  have ht2 : t ≤ 2 := by
    have hbd := hhR.norm_iteratedDeriv_zero_div_factorial_le (n := 1) le_rfl
    rw [← Complex.taylorCoeffZero_def] at hbd; change ‖r₁‖ ≤ 2 at hbd
    rwa [hr₁_eq, Complex.norm_real, Real.norm_of_nonneg ht0] at hbd
  let β : ℝ := 1 - α
  let A : ℝ := (4 * μ - 3) + 12 * (μ - 1) * β + 4 * (2 * μ - 3) * β ^ 2
  let B : ℝ := (8 * μ - 6) + 12 * (μ - 1) * β
  let E : ℂ := 4 * (μ : ℂ) * r₁ * r₃ - 3 * r₂ ^ 2 +
    6 * ((μ - 1 : ℝ) : ℂ) * ((1 - α : ℝ) : ℂ) * r₁ ^ 2 * r₂ +
    ((2 * μ - 3 : ℝ) : ℂ) * ((1 - α : ℝ) : ℂ) ^ 2 * r₁ ^ 4
  have h4E : 4 * E = (A : ℂ) * (t : ℂ) ^ 4 + ((4 - t ^ 2 : ℝ) : ℂ) *
      ((B : ℂ) * (t : ℂ) ^ 2 * x - (((4 * μ - 3) * t ^ 2 + 12 : ℝ) : ℂ) * x ^ 2 +
        ((8 * μ * t * (1 - ‖x‖ ^ 2) : ℝ) : ℂ) * η) := by
    have hr₂_sub : r₂ = ((t : ℂ) ^ 2 + x * (4 - (t : ℂ) ^ 2)) / 2 := by
      rw [hr₁_eq] at eq2; linear_combination eq2 / 2
    have hr₃_sub : r₃ = ((t : ℂ) ^ 3 + 2 * (t : ℂ) * (4 - (t : ℂ) ^ 2) * x -
        (t : ℂ) * (4 - (t : ℂ) ^ 2) * x ^ 2 +
        2 * (4 - (t : ℂ) ^ 2) * ((1 - ‖x‖ ^ 2 : ℝ) : ℂ) * η) / 4 := by
      rw [hr₁_eq] at eq3; linear_combination eq3 / 4
    dsimp only [E, A, B, β]; rw [hr₁_eq, hr₂_sub, hr₃_sub]; push_cast; ring
  let x₁ : ℝ := ‖x‖
  have h1x₁ : 0 ≤ 1 - x₁ ^ 2 := by nlinarith [norm_nonneg x, show x₁ ≤ 1 from hx]
  have h4t : 0 ≤ 4 - t ^ 2 := by nlinarith
  have hquad_pos : 0 ≤ (4 * μ - 3) * t ^ 2 + 12 := by nlinarith [sq_nonneg t]
  have hinner_norm :
      ‖(B : ℂ) * (t : ℂ) ^ 2 * x - (((4 * μ - 3) * t ^ 2 + 12 : ℝ) : ℂ) * x ^ 2 +
          ((8 * μ * t * (1 - ‖x‖ ^ 2) : ℝ) : ℂ) * η‖ ≤
        |B| * t ^ 2 * x₁ + ((4 * μ - 3) * t ^ 2 + 12) * x₁ ^ 2 + 8 * μ * t * (1 - x₁ ^ 2) := by
    have htri1 := norm_add_le
      ((B : ℂ) * (t : ℂ) ^ 2 * x - (((4 * μ - 3) * t ^ 2 + 12 : ℝ) : ℂ) * x ^ 2)
      (((8 * μ * t * (1 - ‖x‖ ^ 2) : ℝ) : ℂ) * η)
    have htri2 := norm_sub_le ((B : ℂ) * (t : ℂ) ^ 2 * x)
      ((((4 * μ - 3) * t ^ 2 + 12 : ℝ) : ℂ) * x ^ 2)
    have hn1 : ‖(B : ℂ) * (t : ℂ) ^ 2 * x‖ = |B| * t ^ 2 * x₁ := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg ht0]
    have hn2 : ‖(((4 * μ - 3) * t ^ 2 + 12 : ℝ) : ℂ) * x ^ 2‖ =
        ((4 * μ - 3) * t ^ 2 + 12) * x₁ ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hquad_pos, norm_pow]
    have hn3 : ‖((8 * μ * t * (1 - ‖x‖ ^ 2) : ℝ) : ℂ) * η‖ ≤ 8 * μ * t * (1 - x₁ ^ 2) := by
      rw [norm_mul, Complex.norm_real, show ‖x‖ = x₁ from rfl,
        Real.norm_of_nonneg (by positivity)]
      nlinarith [norm_nonneg η, show 0 ≤ 8 * μ * t * (1 - x₁ ^ 2) by positivity]
    linarith
  have h4E_norm : 4 * ‖E‖ ≤ |A| * t ^ 4 + (4 - t ^ 2) *
      (|B| * t ^ 2 * x₁ + ((4 * μ - 3) * t ^ 2 + 12) * x₁ ^ 2 + 8 * μ * t * (1 - x₁ ^ 2)) := by
    rw [show 4 * ‖E‖ = ‖4 * E‖ by rw [norm_mul, Complex.norm_ofNat], h4E]
    have htri := norm_add_le ((A : ℂ) * (t : ℂ) ^ 4) (((4 - t ^ 2 : ℝ) : ℂ) *
      ((B : ℂ) * (t : ℂ) ^ 2 * x - (((4 * μ - 3) * t ^ 2 + 12 : ℝ) : ℂ) * x ^ 2 +
        ((8 * μ * t * (1 - ‖x‖ ^ 2) : ℝ) : ℂ) * η))
    have hnA : ‖(A : ℂ) * (t : ℂ) ^ 4‖ = |A| * t ^ 4 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg ht0]
    have hnRem : ‖((4 - t ^ 2 : ℝ) : ℂ) *
        ((B : ℂ) * (t : ℂ) ^ 2 * x - (((4 * μ - 3) * t ^ 2 + 12 : ℝ) : ℂ) * x ^ 2 +
          ((8 * μ * t * (1 - ‖x‖ ^ 2) : ℝ) : ℂ) * η)‖ ≤
        (4 - t ^ 2) * (|B| * t ^ 2 * x₁ + ((4 * μ - 3) * t ^ 2 + 12) * x₁ ^ 2 +
          8 * μ * t * (1 - x₁ ^ 2)) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h4t]
      exact mul_le_mul_of_nonneg_left hinner_norm h4t
    linarith
  have hx₁_step : |B| * t ^ 2 * x₁ + ((4 * μ - 3) * t ^ 2 + 12) * x₁ ^ 2 +
      8 * μ * t * (1 - x₁ ^ 2) ≤ (|B| + 4 * μ - 3) * t ^ 2 + 12 := by
    have hdiff_pos : 0 ≤ (4 * μ - 3) * t ^ 2 + 12 - 8 * μ * t := by
      rw [show (4 * μ - 3) * t ^ 2 + 12 - 8 * μ * t = (2 - t) * (6 + (3 - 4 * μ) * t) by ring]
      exact mul_nonneg (by linarith) (by nlinarith)
    have h1 := mul_le_of_le_one_right (mul_nonneg (abs_nonneg B) (sq_nonneg t)) hx
    have hid : (4 * μ - 3) * t ^ 2 + 12 -
        (((4 * μ - 3) * t ^ 2 + 12) * x₁ ^ 2 + 8 * μ * t * (1 - x₁ ^ 2)) =
        (1 - x₁ ^ 2) * ((4 * μ - 3) * t ^ 2 + 12 - 8 * μ * t) := by ring
    linarith [mul_nonneg h1x₁ hdiff_pos]
  have h4E_poly : 4 * ‖E‖ ≤ |A| * t ^ 4 + (4 - t ^ 2) * ((|B| + 4 * μ - 3) * t ^ 2 + 12) := by
    nlinarith [mul_le_mul_of_nonneg_left hx₁_step h4t]
  have hmain := h4E_poly.trans (starlike_poly_bound ht0 ht2 (by dsimp only [β]; linarith)
    (by dsimp only [β]; linarith) hμ1)
  change ‖E‖ ≤ 12 * (9 - 8 * μ)
  linarith

end StarlikeHankel

end Papers.arxiv_2610_33031
