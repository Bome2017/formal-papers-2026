module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pratyay Datta, Aniruddha Deshmukh, Ashisha
   Kumar, "On certain mapping properties of a weighted totally geodesic $k$-plane transform on
   the real hyperbolic space", arXiv:2610.39502, https://arxiv.org/abs/2610.39502v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_39502.GeneralLpBoundedness
public import Papers.arxiv_2610_39502.RadialLpImproving

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Necessary Conditions, Part (B) Equivalence, and Erratum 5 Witnesses for Theorem 7.3 (`§7`)

This module completes Section 7 (`\label{LPLPBoundednessSection}`, lines 1354–1491) of Datta,
Deshmukh, and Kumar (`arXiv:2610.39502v1`) under standard Lean axioms:

1. **Necessary conditions (`Eq. (7.1)`) & Theorem 7.3(B) `iff` equivalence**:
   `lpLpNecessaryConditions_of_weightedLpLpBounded`,
   `lpLpNecessaryConditions_of_weightedLpLpBoundedComplex`,
   `theorem7_3_partB_iff`, and `theorem7_3_partB_complex_iff`.
2. **Erratum 5 (`Eq. (7.5)` sign error)**:
   Printed Eq. `(7.5)` writes `+` instead of `-` in `Γ((α + 1)/2 + (ν₂ + k + 1)/(2p))`
   (the proof line 1481 obtains `-`):
   * `erratum5_printed_eq_7_5_neg_denom`: parameters satisfying all Theorem 7.3(A) hypotheses
     where `lpBoundedPrintedConstA < 0` (`R_α` is positive-valued yet boundedness against a
     negative constant fails).
   * `erratum5_printed_eq_7_5_exceeded`: parameters satisfying all Theorem 7.3(A) hypotheses
     where `0 < lpBoundedPrintedConstA` (`= 1 / 5040`), together with an explicit radial
     `L^1_{8, 0}` test function exceeding `lpBoundedPrintedConstA * ‖f‖`.

## Source correspondence & errata

* Section 7 (`\label{LPLPBoundednessSection}`, lines 1361–1491): Eq. `(7.1)`, Theorem 7.3(A)–(B)
  (`\label{LPLPBoundednessTheorem}`,
  Eqs. `(7.5)`–`(7.6)`).
* **Erratum 5**: `erratum5_printed_eq_7_5_neg_denom` and `erratum5_printed_eq_7_5_exceeded`.
-/

public section

noncomputable section

open MeasureTheory Metric Set
open TauCeti TauCeti.Manifold TauCeti.Mostow
open scoped ENNReal Real

namespace Papers.arxiv_2610_39502

/-! ### 1. Necessity of Eq. `(7.1)` and Theorem 7.3(B) `iff` Equivalence -/

/-- The exponent ceiling `(α + 1) * p ≤ μ₁ + μ₂ + n + 1` together with
`α - n < μ₁ + μ₂` and `1 ≤ p` implies the existence ceiling `(α - 1) * p < μ₁ + μ₂ + n - 1`. -/
private lemma mul_alpha_sub_one_lt_of_add_one_le {m : ℕ} {α μ₁ μ₂ p : ℝ}
    (hμ : α - ((m + 1 : ℕ) : ℝ) < μ₁ + μ₂) (hp1 : 1 ≤ p)
    (hp_le : (α + 1) * p ≤ μ₁ + μ₂ + ((m + 1 : ℕ) : ℝ) + 1) :
    (α - 1) * p < μ₁ + μ₂ + ((m + 1 : ℕ) : ℝ) - 1 := by
  rcases eq_or_lt_of_le hp1 with rfl | hgt
  · linarith
  · nlinarith

/-- General real-valued `L^p → L^p` boundedness (`WeightedLpLpBounded`) forces the weighted
exponent inequalities (`LpLpNecessaryConditions`). -/
theorem lpLpNecessaryConditions_of_weightedLpLpBounded {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m)
    {α μ₁ μ₂ ν₁ ν₂ : ℝ} {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ⊤)
    (hp_lt : (α - 1) * p.toReal < μ₁ + μ₂ + ((m + 1 : ℕ) : ℝ) - 1)
    (hbd : WeightedLpLpBounded m k hk1 hk α μ₁ μ₂ ν₁ ν₂ p) :
    LpLpNecessaryConditions m k α μ₁ μ₂ ν₁ ν₂ p.toReal := by
  have hpR1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp1
  have hpR0 : 0 < p.toReal := zero_lt_one.trans_le hpR1
  have hp_eq : ENNReal.ofReal p.toReal = p := ENNReal.ofReal_toReal hp_top
  rw [weightedLpLpBounded_def] at hbd
  obtain ⟨C, _, hC⟩ := hbd
  have hrad : RadialLpImprovingBound ℝ m k hk1 hk α μ₁ μ₂ ν₁ ν₂ p.toReal p.toReal := by
    rw [radialLpImprovingBound_def]
    refine ⟨C + 1, by linarith, fun {f} _ hf ↦ ?_⟩
    rw [hp_eq] at hf ⊢
    obtain ⟨hmem, hle⟩ := hC hf
    exact ⟨hmem, hle.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (by linarith))
      bot_le)⟩
  have hcond := lpImprovingNecessary hk1 hk hpR1 hp_lt le_rfl hrad
  rw [radialLpImprovingCond_def] at hcond
  obtain ⟨hν₁, h2, _, h4⟩ := hcond
  rw [lpLpNecessaryConditions_def]
  refine ⟨hν₁, ?_, ?_⟩
  · have h4' := mul_le_mul_of_nonneg_right h4 hpR0.le
    rw [sub_mul, div_mul_cancel₀ _ hpR0.ne', div_mul_cancel₀ _ hpR0.ne'] at h4'
    linarith
  · have h2' := mul_le_mul_of_nonneg_right h2 hpR0.le
    rw [sub_mul, sub_mul, div_mul_cancel₀ _ hpR0.ne', div_mul_cancel₀ _ hpR0.ne',
      div_mul_cancel₀ _ hpR0.ne', div_mul_cancel₀ _ hpR0.ne'] at h2'
    linarith

/-- General complex-valued `L^p → L^p` boundedness (`WeightedLpLpBoundedComplex`) forces the
weighted exponent inequalities (`LpLpNecessaryConditions`). -/
theorem lpLpNecessaryConditions_of_weightedLpLpBoundedComplex {m k : ℕ} (hk1 : 1 ≤ k)
    (hk : k ≤ m) {α μ₁ μ₂ ν₁ ν₂ : ℝ} {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ⊤)
    (hp_lt : (α - 1) * p.toReal < μ₁ + μ₂ + ((m + 1 : ℕ) : ℝ) - 1)
    (hbd : WeightedLpLpBoundedComplex m k hk1 hk α μ₁ μ₂ ν₁ ν₂ p) :
    LpLpNecessaryConditions m k α μ₁ μ₂ ν₁ ν₂ p.toReal :=
  lpLpNecessaryConditions_of_weightedLpLpBounded hk1 hk hp1 hp_top hp_lt
    (weightedLpLpBounded_of_complex hbd)

/-- Low-weight `L^p → L^p` equivalence (real-valued): for `ν₁ + ν₂ ≤ p - n - 1`, `R_α` is
bounded from `L^p_{μ₁, μ₂}(ℍ^{m+1})` to `L^p_{ν₁, ν₂}(Ξ_k(ℍ^{m+1}))` if and only if
`LpLpNecessaryConditions` holds. -/
theorem theorem7_3_partB_iff {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m) {α μ₁ μ₂ ν₁ ν₂ : ℝ}
    (hα : 1 ≤ α) (hμ : α - ((m + 1 : ℕ) : ℝ) < μ₁ + μ₂)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ⊤)
    (hp_le : (α + 1) * p.toReal ≤ μ₁ + μ₂ + ((m + 1 : ℕ) : ℝ) + 1)
    (hν_hi : ν₁ + ν₂ ≤ p.toReal - ((m + 1 : ℕ) : ℝ) - 1) :
    WeightedLpLpBounded m k hk1 hk α μ₁ μ₂ ν₁ ν₂ p ↔
      LpLpNecessaryConditions m k α μ₁ μ₂ ν₁ ν₂ p.toReal := by
  have hpR1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp1
  have hp_lt := mul_alpha_sub_one_lt_of_add_one_le hμ hpR1 hp_le
  exact ⟨lpLpNecessaryConditions_of_weightedLpLpBounded hk1 hk hp1 hp_top hp_lt,
    fun hnec ↦ weightedLpLpBounded_partB hk1 hk hα hp1 hp_top hp_le hnec hν_hi⟩

/-- Low-weight `L^p → L^p` equivalence (complex-valued): for `ν₁ + ν₂ ≤ p - n - 1`, `R_α` is
bounded on complex-valued `L^p_{μ₁, μ₂}(ℍ^{m+1}) → L^p_{ν₁, ν₂}(Ξ_k(ℍ^{m+1}))` iff
`LpLpNecessaryConditions` holds. -/
theorem theorem7_3_partB_complex_iff {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m)
    {α μ₁ μ₂ ν₁ ν₂ : ℝ} (hα : 1 ≤ α) (hμ : α - ((m + 1 : ℕ) : ℝ) < μ₁ + μ₂)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ⊤)
    (hp_le : (α + 1) * p.toReal ≤ μ₁ + μ₂ + ((m + 1 : ℕ) : ℝ) + 1)
    (hν_hi : ν₁ + ν₂ ≤ p.toReal - ((m + 1 : ℕ) : ℝ) - 1) :
    WeightedLpLpBoundedComplex m k hk1 hk α μ₁ μ₂ ν₁ ν₂ p ↔
      LpLpNecessaryConditions m k α μ₁ μ₂ ν₁ ν₂ p.toReal := by
  have hpR1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp1
  have hp_lt := mul_alpha_sub_one_lt_of_add_one_le hμ hpR1 hp_le
  exact ⟨lpLpNecessaryConditions_of_weightedLpLpBoundedComplex hk1 hk hp1 hp_top hp_lt,
    fun hnec ↦ weightedLpLpBoundedComplex_partB hk1 hk hα hp1 hp_top hp_le hnec hν_hi⟩

/-! ### 2. Erratum 5 Witnesses Against Printed Eq. `(7.5)` -/

/-- Counterexample witness (negative denominator): at `n = 3` (`m = 2`), `k = 1`, `α = 1`,
`p = 1`, `μ₁ = 2`, `μ₂ = -1`, `ν₁ = 5/2`, `ν₂ = -24/5`, every intermediate-regime hypothesis holds
yet the plus-sign denominator Gamma constant `lpBoundedPrintedConstA` is strictly negative. -/
theorem erratum5_printed_eq_7_5_neg_denom :
    let m : ℕ := 2; let k : ℕ := 1; let α : ℝ := 1; let μ₁ : ℝ := 2; let μ₂ : ℝ := -1
    let ν₁ : ℝ := 5 / 2; let ν₂ : ℝ := -24 / 5; let p : ℝ≥0∞ := 1
    1 ≤ α ∧ α - ((m + 1 : ℕ) : ℝ) < μ₁ + μ₂ ∧ 1 ≤ p ∧ p ≠ ⊤ ∧
      (α + 1) * p.toReal ≤ μ₁ + μ₂ + ((m + 1 : ℕ) : ℝ) + 1 ∧
      LpLpNecessaryConditions m k α μ₁ μ₂ ν₁ ν₂ p.toReal ∧
      p.toReal - ((m + 1 : ℕ) : ℝ) - 1 < ν₁ + ν₂ ∧
      ν₁ + ν₂ < p.toReal * (α + 1) - ((m + 1 : ℕ) : ℝ) - 1 ∧
      lpBoundedPrintedConstA m k α ν₁ ν₂ p.toReal < 0 := by
  refine ⟨by norm_num, by norm_num, le_rfl, ENNReal.one_ne_top, by norm_num,
    (lpLpNecessaryConditions_def _ _ _ _ _ _ _ _).mpr ⟨by norm_num, by norm_num, by norm_num⟩,
    by norm_num, by norm_num, ?_⟩
  rw [lpBoundedPrintedConstA_def]
  simp only [ENNReal.toReal_one]
  push_cast
  have hpref : 0 < (sphereArea (2 - 1 + 1) / sphereArea (2 + 1)) ^ (1 / (1 : ℝ)) *
      sphereArea 1 :=
    mul_pos (Real.rpow_pos_of_pos (div_pos (sphereArea_pos (by decide))
      (sphereArea_pos (by decide))) _) (sphereArea_pos (by decide))
  norm_num
  have hg1 : 0 < Real.Gamma (9 / 4) := Real.Gamma_pos_of_pos (by norm_num)
  have hg2 : 0 < Real.Gamma (3 / 20) := Real.Gamma_pos_of_pos (by norm_num)
  have hg_den : Real.Gamma (-(2 / 5)) < 0 := by
    have hrec : Real.Gamma (-(2 / 5) + 1) = (-(2 / 5) : ℝ) * Real.Gamma (-(2 / 5)) :=
      Real.Gamma_add_one (by norm_num)
    have hpos : 0 < Real.Gamma (-(2 / 5) + 1) := Real.Gamma_pos_of_pos (by norm_num)
    nlinarith
  have hpref' : 0 < sphereArea 2 / sphereArea 3 * 2 := by simpa [sphereArea_one] using hpref
  exact mul_neg_of_pos_of_neg hpref' (div_neg_of_pos_of_neg (mul_pos hg1 hg2) hg_den)

private lemma sphereArea_two_div_three_mul_one :
    (sphereArea 2 / sphereArea 3) * sphereArea 1 = 1 ∧ sphereArea 3 = 4 * Real.pi := by
  have hs2 : sphereArea 2 = 2 * Real.pi := by
    rw [sphereArea_eq_gamma 2]; norm_num
  have hs3 : sphereArea 3 = 4 * Real.pi := by
    rw [sphereArea_eq_gamma 3]
    have h32 : ((3 : ℕ) : ℝ) / 2 = (1 / 2 : ℝ) + 1 := by norm_num
    rw [h32, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    have hpow : Real.pi ^ ((1 / 2 : ℝ) + 1) = Real.sqrt Real.pi * Real.pi := by
      rw [Real.rpow_add Real.pi_pos, Real.rpow_one, Real.sqrt_eq_rpow]
    rw [hpow]
    have hsq : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp [hsq]; norm_num
  rw [hs2, hs3, sphereArea_one]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  exact ⟨by field_simp [hpi]; norm_num, rfl⟩

private lemma printedConstA_witness2_eq :
    lpBoundedPrintedConstA 2 1 9 0 4 (1 : ℝ≥0∞).toReal = 1 / 5040 := by
  rw [lpBoundedPrintedConstA_def]; simp only [ENNReal.toReal_one]
  norm_num
  rw [← sphereArea_one]
  exact sphereArea_two_div_three_mul_one.1

/-- Counterexample witness (strictly positive constant violated): at `n = 3` (`m = 2`), `k = 1`,
`α = 9`, `p = 1`, `μ₁ = 8`, `μ₂ = 0`, `ν₁ = 0`, `ν₂ = 4`, every intermediate-regime hypothesis
holds and `lpBoundedPrintedConstA = 1 / 5040 > 0`, yet the explicit radial `L^1_{8, 0}(ℍ^3)` shell
`radialHypOf 2 ((Ioo (9/8) (5/4)).indicator 1)` satisfies
`‖R_9 f‖_{L^1_{0, 4}} > (1 / 5040) * ‖f‖_{L^1_{8, 0}}`. -/
theorem erratum5_printed_eq_7_5_exceeded :
    let m : ℕ := 2; let k : ℕ := 1; let α : ℝ := 9; let μ₁ : ℝ := 8; let μ₂ : ℝ := 0
    let ν₁ : ℝ := 0; let ν₂ : ℝ := 4; let p : ℝ≥0∞ := 1
    let hk1 : 1 ≤ k := le_rfl; let hk : k ≤ m := by decide
    1 ≤ α ∧ α - ((m + 1 : ℕ) : ℝ) < μ₁ + μ₂ ∧ 1 ≤ p ∧ p ≠ ⊤ ∧
      (α + 1) * p.toReal ≤ μ₁ + μ₂ + ((m + 1 : ℕ) : ℝ) + 1 ∧
      LpLpNecessaryConditions m k α μ₁ μ₂ ν₁ ν₂ p.toReal ∧
      p.toReal - ((m + 1 : ℕ) : ℝ) - 1 < ν₁ + ν₂ ∧
      ν₁ + ν₂ < p.toReal * (α + 1) - ((m + 1 : ℕ) : ℝ) - 1 ∧
      lpBoundedPrintedConstA m k α ν₁ ν₂ p.toReal = 1 / 5040 ∧
      ∃ f : HypSpace m → ℝ, IsRadialHyp f ∧ MemWeightedLpHyp m p μ₁ μ₂ f ∧
        ENNReal.ofReal (lpBoundedPrintedConstA m k α ν₁ ν₂ p.toReal) *
          weightedELpNormHyp m p μ₁ μ₂ f <
          weightedELpNormXiK m k hk p ν₁ ν₂ (weightedKPlaneTransform hk1 α f) := by
  dsimp only
  refine ⟨by norm_num, by norm_num, le_rfl, ENNReal.one_ne_top, by norm_num,
    (lpLpNecessaryConditions_def _ _ _ _ _ _ _ _).mpr ⟨by norm_num, by norm_num, by norm_num⟩,
    by norm_num, by norm_num, printedConstA_witness2_eq, ?_⟩
  let f₀ : ℝ → ℝ := (Ioo (9 / 8 : ℝ) (5 / 4)).indicator (fun _ ↦ (1 : ℝ))
  have hf₀ : StronglyMeasurable f₀ :=
    (measurable_one.indicator measurableSet_Ioo).stronglyMeasurable
  let f : HypSpace 2 → ℝ := radialHypOf 2 f₀
  have hnorm_f : weightedELpNormHyp 2 1 8 0 f ≤
      ENNReal.ofReal (sphereArea 3 * (3 / 4 : ℝ) ^ 9 * (1 / 8 : ℝ)) := by
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp,
      weightedELpNormHyp_radialHypOf one_pos 8 0 hf₀]
    simp only [div_one, ENNReal.rpow_one]
    have hint_eq : (∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (‖f₀ t‖ ^ (1 : ℝ)) *
          ENNReal.ofReal ((t ^ 2 - 1) ^ ((8 + ((2 : ℕ) : ℝ)) / 2 - 1 / 2) * t ^ (0 : ℝ))) =
        ∫⁻ t in Ioo (9 / 8 : ℝ) (5 / 4), ENNReal.ofReal ((t ^ 2 - 1) ^ (9 / 2 : ℝ)) := by
      rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
      congr 1; ext t
      by_cases ht : t ∈ Ioo (9 / 8 : ℝ) (5 / 4)
      · have ht1 : t ∈ Ioi (1 : ℝ) := show (1 : ℝ) < t by linarith [ht.1]
        rw [indicator_of_mem ht1, indicator_of_mem ht]
        simp only [f₀, indicator_of_mem ht, norm_one, Real.one_rpow, ENNReal.ofReal_one, one_mul,
          Real.rpow_zero, mul_one]
        congr 2; norm_num
      · by_cases ht1 : t ∈ Ioi (1 : ℝ) <;> simp [f₀, ht, ht1]
    rw [hint_eq]
    have hpt_bd : ∀ t ∈ Ioo (9 / 8 : ℝ) (5 / 4),
        (t ^ 2 - 1) ^ (9 / 2 : ℝ) ≤ (3 / 4 : ℝ) ^ 9 := fun t ht ↦ by
      have hle : t ^ 2 - 1 ≤ (3 / 4 : ℝ) ^ 2 := by nlinarith [ht.1, ht.2]
      exact (Real.rpow_le_rpow (by nlinarith [ht.1]) hle (by norm_num)).trans_eq
        (by rw [← Real.rpow_natCast (3 / 4 : ℝ) 2, ← Real.rpow_mul (by norm_num),
          show ((2 : ℕ) : ℝ) * (9 / 2 : ℝ) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast])
    have hbd : ∫⁻ t in Ioo (9 / 8 : ℝ) (5 / 4), ENNReal.ofReal ((t ^ 2 - 1) ^ (9 / 2 : ℝ)) ≤
        ENNReal.ofReal ((3 / 4 : ℝ) ^ 9 * (1 / 8 : ℝ)) := by
      refine (setLIntegral_mono' measurableSet_Ioo fun t ht ↦
        ENNReal.ofReal_le_ofReal (hpt_bd t ht)).trans_eq ?_
      rw [setLIntegral_const, Real.volume_Ioo, ← ENNReal.ofReal_mul (by positivity)]
      congr 2; norm_num
    refine (mul_le_mul_of_nonneg_left hbd bot_le).trans_eq ?_
    rw [← ENNReal.ofReal_mul (sphereArea_nonneg _), mul_assoc]
  have hmem_f : MemWeightedLpHyp 2 1 8 0 f := hnorm_f.trans_lt ENNReal.ofReal_lt_top
  refine ⟨f, isRadialHyp_radialHypOf 2 f₀, hmem_f, ?_⟩
  have hsp_prod : sphereArea 2 * sphereArea 1 = sphereArea 3 := by
    have h1 := sphereArea_two_div_three_mul_one.1
    have hpos : sphereArea 3 ≠ 0 := (sphereArea_pos (by decide)).ne'
    calc sphereArea 2 * sphereArea 1 = ((sphereArea 2 / sphereArea 3) * sphereArea 1) *
        sphereArea 3 := by field_simp [hpos]
      _ = sphereArea 3 := by rw [h1, one_mul]
  let L : ℝ := sphereArea 3 * (16 / 17 : ℝ) ^ 3 * (1 / 128 : ℝ) * (1 / 16 : ℝ) * (1 / 16 : ℝ)
  have hnorm_Rf : ENNReal.ofReal L ≤
      weightedELpNormXiK 2 1 (by decide) 1 0 4 (weightedKPlaneTransform le_rfl 9 f) := by
    have hprof_eq : weightedKPlaneTransform le_rfl 9 f =
        fun ξ ↦ (sphereArea 1 / Real.cosh (distOriginXiK ξ) ^ (9 - 1 : ℝ)) *
          ∫ t in Ioi (Real.cosh (distOriginXiK ξ)),
            (t ^ 2 - Real.cosh (distOriginXiK ξ) ^ 2) ^ (9 / 2 - 1 : ℝ) * f₀ t := by
      ext ξ
      rw [weightedKPlaneTransform_radialHypOf le_rfl 9 hf₀ ξ]
      simp only [smul_eq_mul]
    let φ₀ : ℝ → ℝ := (Ioo (1 : ℝ) (17 / 16)).indicator (fun s ↦
      (sphereArea 1 / s ^ (8 : ℝ)) * ((1 / 128 : ℝ) * (1 / 16 : ℝ)))
    have hφ₀_sm : StronglyMeasurable φ₀ :=
      ((measurable_const.div (measurable_id.pow_const _)).mul measurable_const).indicator
        measurableSet_Ioo |>.stronglyMeasurable
    have hφ₀_xi_sm : AEStronglyMeasurable (fun ξ : XiK 2 1 ↦ φ₀ (Real.cosh (distOriginXiK ξ)))
        (xiKWeightMeasure 2 1 (by decide) 0 4) :=
      (hφ₀_sm.comp_measurable
        (Real.continuous_cosh.measurable.comp (measurable_distOriginXiK 2 1))).aestronglyMeasurable
    have hpt : ∀ ξ : XiK 2 1, ‖φ₀ (Real.cosh (distOriginXiK ξ))‖ₑ ≤
        ‖weightedKPlaneTransform le_rfl 9 f ξ‖ₑ := fun ξ ↦ by
      by_cases hs : Real.cosh (distOriginXiK ξ) ∈ Ioo (1 : ℝ) (17 / 16)
      · set s := Real.cosh (distOriginXiK ξ)
        have hs1 : 1 < s := hs.1
        have hs2 : s < 17 / 16 := hs.2
        have hs_pos : 0 < s := by linarith
        have hsub : Ioo (19 / 16 : ℝ) (5 / 4) ⊆ Ioi s := fun t ht ↦
          show s < t by linarith [hs2, ht.1]
        have hint_t : IntegrableOn (fun t : ℝ ↦ (t ^ 2 - s ^ 2) ^ (9 / 2 - 1 : ℝ) * f₀ t)
            (Ioi s) := by
          have hsupp : (Ioi s).indicator (fun t : ℝ ↦ (t ^ 2 - s ^ 2) ^ (7 / 2 : ℝ) * f₀ t) =
              (Ioo (9 / 8 : ℝ) (5 / 4)).indicator (fun t ↦ (t ^ 2 - s ^ 2) ^ (7 / 2 : ℝ)) := by
            ext t
            by_cases ht : t ∈ Ioo (9 / 8 : ℝ) (5 / 4)
            · have hts : t ∈ Ioi s := show s < t by linarith [hs2, ht.1]
              simp [f₀, ht, hts]
            · by_cases hts : t ∈ Ioi s <;> simp [f₀, ht, hts]
          have hint_bdd : IntegrableOn (fun t : ℝ ↦ (t ^ 2 - s ^ 2) ^ (7 / 2 : ℝ))
              (Ioo (9 / 8 : ℝ) (5 / 4)) := by
            refine (integrableOn_const (C := (2 : ℝ) ^ (7 / 2 : ℝ))
              measure_Ioo_lt_top.ne).mono'
              (((continuous_id.pow 2).sub continuous_const).measurable.pow_const
                _).aestronglyMeasurable ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
            have hsq : 0 ≤ t ^ 2 - s ^ 2 := by nlinarith [hs1, hs2, ht.1]
            rw [Real.norm_of_nonneg (Real.rpow_nonneg hsq _)]
            exact Real.rpow_le_rpow hsq (by nlinarith [hs1, ht.1, ht.2]) (by norm_num)
          rw [← integrable_indicator_iff measurableSet_Ioi,
            show (fun t : ℝ ↦ (t ^ 2 - s ^ 2) ^ (9 / 2 - 1 : ℝ) * f₀ t) =
              fun t ↦ (t ^ 2 - s ^ 2) ^ (7 / 2 : ℝ) * f₀ t by norm_num, hsupp]
          exact (integrable_indicator_iff measurableSet_Ioo).mpr hint_bdd
        have hlow_inner : (1 / 128 : ℝ) * (1 / 16 : ℝ) ≤
            ∫ t in Ioi s, (t ^ 2 - s ^ 2) ^ (9 / 2 - 1 : ℝ) * f₀ t := by
          have hlow_on : ∫ _ in Ioo (19 / 16 : ℝ) (5 / 4), (1 / 128 : ℝ) ≤
              ∫ t in Ioo (19 / 16 : ℝ) (5 / 4), (t ^ 2 - s ^ 2) ^ (9 / 2 - 1 : ℝ) * f₀ t := by
            refine setIntegral_mono_on (integrableOn_const measure_Ioo_lt_top.ne)
              (hint_t.mono_set hsub) measurableSet_Ioo fun t ht ↦ ?_
            have hmem : t ∈ Ioo (9 / 8 : ℝ) (5 / 4) := ⟨by linarith [ht.1], ht.2⟩
            simp only [f₀, indicator_of_mem hmem, mul_one, show (9 / 2 : ℝ) - 1 = 7 / 2 by norm_num]
            have hsq : (1 / 2 : ℝ) ^ 2 ≤ t ^ 2 - s ^ 2 := by nlinarith [hs1, hs2, ht.1, ht.2]
            exact (Real.rpow_le_rpow (by norm_num) hsq (by norm_num)).trans_eq'
              (by rw [← Real.rpow_natCast (1 / 2 : ℝ) 2, ← Real.rpow_mul (by norm_num),
                show ((2 : ℕ) : ℝ) * (7 / 2 : ℝ) = ((7 : ℕ) : ℝ) by norm_num,
                Real.rpow_natCast]; norm_num)
          have hsub_le : ∫ t in Ioo (19 / 16 : ℝ) (5 / 4),
                (t ^ 2 - s ^ 2) ^ (9 / 2 - 1 : ℝ) * f₀ t ≤
              ∫ t in Ioi s, (t ^ 2 - s ^ 2) ^ (9 / 2 - 1 : ℝ) * f₀ t := by
            refine setIntegral_mono_set hint_t ?_ hsub.eventuallySubset
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht_s : s < t)
            by_cases ht : t ∈ Ioo (9 / 8 : ℝ) (5 / 4)
            · simp only [f₀, indicator_of_mem ht, mul_one]
              exact Real.rpow_nonneg (by nlinarith [hs1, ht_s]) _
            · simp [f₀, ht]
          have hconst_int : ∫ _ in Ioo (19 / 16 : ℝ) (5 / 4), (1 / 128 : ℝ) =
              (1 / 128 : ℝ) * (1 / 16 : ℝ) := by
            rw [setIntegral_const, Real.volume_real_Ioo_of_le (by norm_num), smul_eq_mul]
            norm_num
          linarith
        have hφ_nn : 0 ≤ φ₀ s := by
          dsimp [φ₀]; rw [indicator_of_mem hs]
          exact mul_nonneg (div_nonneg (sphereArea_nonneg _) (Real.rpow_nonneg hs_pos.le _))
            (by norm_num)
        have hval_le : φ₀ s ≤ weightedKPlaneTransform le_rfl 9 f ξ := by
          rw [hprof_eq]
          dsimp only [φ₀]
          rw [indicator_of_mem hs, show (9 - 1 : ℝ) = 8 by norm_num]
          exact mul_le_mul_of_nonneg_left hlow_inner
            (div_nonneg (sphereArea_nonneg _) (Real.rpow_nonneg hs_pos.le _))
        rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hφ_nn,
          abs_of_nonneg (hφ_nn.trans hval_le)]
        exact ENNReal.ofReal_le_ofReal hval_le
      · dsimp [φ₀]; rw [indicator_of_notMem hs, eNorm_zero]; exact bot_le
    have hmono : weightedELpNormXiK 2 1 (by decide) 1 0 4
          (fun ξ ↦ φ₀ (Real.cosh (distOriginXiK ξ))) ≤
        weightedELpNormXiK 2 1 (by decide) 1 0 4 (weightedKPlaneTransform le_rfl 9 f) :=
      eLpNorm_mono_eNorm (p := 1) hφ₀_xi_sm hpt
    have hcos := weightedELpNormXiK_cosh_eq (m := 2) (k := 1) (by decide) one_pos 0 4 hφ₀_sm
    refine le_trans ?_ hmono
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp, hcos]
    simp only [div_one, ENNReal.rpow_one, Real.rpow_one, Nat.cast_one]
    have hexp1 : (0 + ((2 + 1 : ℕ) : ℝ) - (1 : ℝ)) / 2 - 1 = 0 := by norm_num
    have hexp2 : (4 + (1 : ℝ)) = ((5 : ℕ) : ℝ) := by norm_num
    have hvol_le : ENNReal.ofReal (sphereArea 1 * (16 / 17 : ℝ) ^ 3 * (1 / 128 : ℝ) *
          (1 / 16 : ℝ) * (1 / 16 : ℝ)) ≤
        ∫⁻ s in Ioo (1 : ℝ) (17 / 16), ENNReal.ofReal ‖φ₀ s‖ *
          ENNReal.ofReal ((s ^ 2 - 1) ^ ((0 + ((2 + 1 : ℕ) : ℝ) - (1 : ℝ)) / 2 - 1) *
            s ^ (4 + (1 : ℝ))) := by
      have hsp1_nn : 0 ≤ sphereArea 1 := sphereArea_nonneg 1
      have hconst_i : ENNReal.ofReal (sphereArea 1 * (16 / 17 : ℝ) ^ 3 * (1 / 128 : ℝ) *
            (1 / 16 : ℝ) * (1 / 16 : ℝ)) =
          ∫⁻ _ in Ioo (1 : ℝ) (17 / 16),
            ENNReal.ofReal (sphereArea 1 * (16 / 17 : ℝ) ^ 3 * (1 / 128 : ℝ) * (1 / 16 : ℝ)) := by
        rw [setLIntegral_const, Real.volume_Ioo, ← ENNReal.ofReal_mul (by positivity)]
        congr 2; norm_num
      rw [hconst_i]
      refine setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ?_
      have hs_pos : 0 < s := by linarith [hs.1]
      have hnn_φ : 0 ≤ φ₀ s := by
        dsimp [φ₀]; rw [indicator_of_mem hs]
        exact mul_nonneg (div_nonneg (sphereArea_nonneg _) (Real.rpow_nonneg hs_pos.le _))
          (by norm_num)
      rw [← ENNReal.ofReal_mul (norm_nonneg _), Real.norm_of_nonneg hnn_φ]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [show φ₀ s = (sphereArea 1 / s ^ (8 : ℝ)) * ((1 / 128 : ℝ) * (1 / 16 : ℝ)) from
          indicator_of_mem hs _,
        hexp1, hexp2, Real.rpow_zero, one_mul, Real.rpow_natCast,
        show (s : ℝ) ^ (8 : ℝ) = s ^ (8 : ℕ) by norm_cast]
      have hpow : (16 / 17 : ℝ) ^ 3 ≤ s ^ (5 : ℕ) / s ^ (8 : ℕ) := by
        have hs_hi : s ^ 3 ≤ (17 / 16 : ℝ) ^ 3 := pow_le_pow_left₀ hs_pos.le hs.2.le 3
        have hdiv : s ^ 5 / s ^ 8 = (s ^ 3)⁻¹ := by field_simp [hs_pos.ne']
        rw [hdiv, show (16 / 17 : ℝ) ^ 3 = ((17 / 16 : ℝ) ^ 3)⁻¹ by norm_num]
        exact inv_anti₀ (pow_pos hs_pos 3) hs_hi
      calc sphereArea 1 * (16 / 17 : ℝ) ^ 3 * (1 / 128 : ℝ) * (1 / 16 : ℝ)
          ≤ sphereArea 1 * (s ^ 5 / s ^ 8) * ((1 / 128 : ℝ) * (1 / 16 : ℝ)) := by
            have := mul_le_mul_of_nonneg_left hpow (sphereArea_nonneg 1); nlinarith
        _ = sphereArea 1 / s ^ 8 * ((1 / 128 : ℝ) * (1 / 16 : ℝ)) * s ^ 5 := by ring
    refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_left
      (hvol_le.trans (lintegral_mono_set Ioo_subset_Ioi_self)) bot_le)
    rw [← ENNReal.ofReal_mul (sphereArea_nonneg _)]
    congr 1; dsimp only [L]; rw [← hsp_prod]; ring
  refine printedConstA_witness2_eq ▸ lt_of_le_of_lt (mul_le_mul_of_nonneg_left hnorm_f bot_le)
    (lt_of_lt_of_le ?_ hnorm_Rf)
  have hsp3_pos : 0 < sphereArea 3 := sphereArea_pos (by decide)
  rw [← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_lt_ofReal_iff (by dsimp only [L]; positivity) |>.mpr ?_
  dsimp only [L]
  nlinarith [hsp3_pos]

end Papers.arxiv_2610_39502

end
