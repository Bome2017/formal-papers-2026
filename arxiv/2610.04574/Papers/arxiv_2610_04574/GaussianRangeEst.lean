module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Yesypenko, "Quasi-Optimal Randomized
   Recovery of $\mathcal{H}^2$ Matrices", arXiv:2610.04574, https://arxiv.org/abs/2610.04574.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_04574.GaussianRange
public import Papers.arxiv_2610_04574.OneLevelDet

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Matrix.MeasurableSpace

/-!
# Gaussian Range-Finding Expectation Bound and Recovery Factors

Expectation guarantee for randomized Gaussian range finding over `[RCLike 𝕜]` (`𝕜 ∈ {ℝ, ℂ}`) and
uniform bounds on range-finding and one-level recovery factors in Lean with standard Lean axioms.

## Main declarations
* `Papers.arxiv_2610_04574.gaussianRangeAlphaSq`, `Papers.arxiv_2610_04574.gaussianRangeAlpha`,
  `Papers.arxiv_2610_04574.oneLevelBetaFactor`, `Papers.arxiv_2610_04574.bestRankApproxErrSq`.
* `Papers.arxiv_2610_04574.integral_frobenius_norm_sq_one_sub_topLeftSingularCols_mul_le`,
  `Papers.arxiv_2610_04574.integral_frobenius_norm_complLeftSingularCols_conjTranspose_mul_sq_le`.
* `Papers.arxiv_2610_04574.gaussianRangeAlpha_le_of_sub_one_eq`,
  `Papers.arxiv_2610_04574.gaussianRangeAlphaSq_div_add_sub_one_mono`,
  `Papers.arxiv_2610_04574.oneLevelBetaFactor_le_of_sub_one_eq`.

## Source correspondence
Corresponds to `main_flat.tex`, Appendix A.1
(`\label{app:randomized-estimates}`, Lemma A.1 `\label{lem:gaussian-range-estimate}`), and
Remark 4.5 (`Uniform bound on \beta`).

## Formalization Notes
None.
-/

public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace Matrix
  Matrix.Norms.Frobenius Topology

namespace Papers.arxiv_2610_04574

/-! ### 1. Range-Finding Factors, Best Rank-`k` Error, and Uniform Oversampling Bounds -/
section RecoveryFactors
/-- Squared Gaussian range-finding approximation factor for target rank `k` and oversampling `p`. -/
def gaussianRangeAlphaSq (k p : ℕ) : ℝ :=
  1 + (Real.sqrt ((p : ℝ) *
      min ((Real.exp 1) ^ 2 * ((k : ℝ) + p) / ((p : ℝ) ^ 2 - 1)) ((k : ℝ) / ((p : ℝ) - 1))) +
    Real.sqrt ((k : ℝ) / ((p : ℝ) - 1))) ^ 2

theorem gaussianRangeAlphaSq_def (k p : ℕ) :
    gaussianRangeAlphaSq k p = 1 + (Real.sqrt ((p : ℝ) *
      min ((Real.exp 1) ^ 2 * ((k : ℝ) + p) / ((p : ℝ) ^ 2 - 1)) ((k : ℝ) / ((p : ℝ) - 1))) +
      Real.sqrt ((k : ℝ) / ((p : ℝ) - 1))) ^ 2 := by rfl

/-- Gaussian range-finding approximation factor `√(gaussianRangeAlphaSq k p)`. -/
def gaussianRangeAlpha (k p : ℕ) : ℝ := Real.sqrt (gaussianRangeAlphaSq k p)
theorem gaussianRangeAlpha_def (k p : ℕ) :
    gaussianRangeAlpha k p = Real.sqrt (gaussianRangeAlphaSq k p) := by rfl

/-- One-level randomized recovery factor combining range finding with `n_near`. -/
def oneLevelBetaFactor (k p n_near : ℕ) : ℝ :=
  gaussianRangeAlpha k p * Real.sqrt (1 + (n_near : ℝ) / ((k : ℝ) + p - 1))
theorem oneLevelBetaFactor_def (k p n_near : ℕ) :
    oneLevelBetaFactor k p n_near =
      gaussianRangeAlpha k p * Real.sqrt (1 + (n_near : ℝ) / ((k : ℝ) + p - 1)) := by rfl

theorem one_le_gaussianRangeAlphaSq (k p : ℕ) : 1 ≤ gaussianRangeAlphaSq k p := by
  rw [gaussianRangeAlphaSq_def]; exact le_add_of_nonneg_right (sq_nonneg _)
theorem gaussianRangeAlphaSq_pos (k p : ℕ) : 0 < gaussianRangeAlphaSq k p :=
  lt_of_lt_of_le zero_lt_one (one_le_gaussianRangeAlphaSq k p)
@[simp, grind =] theorem gaussianRangeAlpha_sq (k p : ℕ) :
    (gaussianRangeAlpha k p) ^ 2 = gaussianRangeAlphaSq k p := by
  rw [gaussianRangeAlpha_def]; exact Real.sq_sqrt (gaussianRangeAlphaSq_pos k p).le
theorem one_le_gaussianRangeAlpha (k p : ℕ) : 1 ≤ gaussianRangeAlpha k p := by
  rw [gaussianRangeAlpha_def, Real.le_sqrt zero_le_one (gaussianRangeAlphaSq_pos k p).le, one_pow]
  exact one_le_gaussianRangeAlphaSq k p
theorem gaussianRangeAlpha_pos (k p : ℕ) : 0 < gaussianRangeAlpha k p :=
  lt_of_lt_of_le zero_lt_one (one_le_gaussianRangeAlpha k p)
theorem gaussianRangeAlpha_nonneg (k p : ℕ) : 0 ≤ gaussianRangeAlpha k p :=
  (gaussianRangeAlpha_pos k p).le

theorem oneLevelBetaFactor_sq {k p : ℕ} (n_near : ℕ) (hp : 2 ≤ p) :
    (oneLevelBetaFactor k p n_near) ^ 2 =
      gaussianRangeAlphaSq k p * (1 + (n_near : ℝ) / ((k : ℝ) + p - 1)) := by
  have hpR : (2 : ℝ) ≤ p := (by exact_mod_cast hp)
  have hd : 0 < (k : ℝ) + p - 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [oneLevelBetaFactor_def, mul_pow, gaussianRangeAlpha_sq, Real.sq_sqrt (by positivity)]
theorem one_le_oneLevelBetaFactor {k p : ℕ} (n_near : ℕ) (hp : 2 ≤ p) :
    1 ≤ oneLevelBetaFactor k p n_near := by
  have hpR : (2 : ℝ) ≤ p := (by exact_mod_cast hp)
  have hd : 0 < (k : ℝ) + p - 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hsq : 1 ≤ Real.sqrt (1 + (n_near : ℝ) / ((k : ℝ) + p - 1)) := by
    rw [Real.le_sqrt zero_le_one (by positivity), one_pow]
    exact le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) hd.le)
  rw [oneLevelBetaFactor_def]
  simpa only [one_mul] using
    mul_le_mul (one_le_gaussianRangeAlpha k p) hsq zero_le_one (gaussianRangeAlpha_nonneg k p)
theorem oneLevelBetaFactor_pos {k p : ℕ} (n_near : ℕ) (hp : 2 ≤ p) :
    0 < oneLevelBetaFactor k p n_near :=
  lt_of_lt_of_le zero_lt_one (one_le_oneLevelBetaFactor n_near hp)

theorem gaussianRangeAlphaSq_mono_left {k₁ k₂ p : ℕ} (hk : k₁ ≤ k₂) (hp : 2 ≤ p) :
    gaussianRangeAlphaSq k₁ p ≤ gaussianRangeAlphaSq k₂ p := by
  have hpR : (2 : ℝ) ≤ p := (by exact_mod_cast hp)
  have hkR : (k₁ : ℝ) ≤ k₂ := (by exact_mod_cast hk)
  have hp1 : 0 < (p : ℝ) - 1 := (by linarith); have hp2 : 0 < (p : ℝ) ^ 2 - 1 := (by nlinarith)
  have hm1 : (Real.exp 1) ^ 2 * ((k₁ : ℝ) + p) / ((p : ℝ) ^ 2 - 1) ≤
      (Real.exp 1) ^ 2 * ((k₂ : ℝ) + p) / ((p : ℝ) ^ 2 - 1) := by gcongr
  have hm2 : (k₁ : ℝ) / ((p : ℝ) - 1) ≤ (k₂ : ℝ) / ((p : ℝ) - 1) := by gcongr
  have hs1 := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (min_le_min hm1 hm2) (Nat.cast_nonneg p))
  have hs2 := Real.sqrt_le_sqrt hm2; rw [gaussianRangeAlphaSq_def, gaussianRangeAlphaSq_def]; gcongr
theorem gaussianRangeAlpha_mono_left {k₁ k₂ p : ℕ} (hk : k₁ ≤ k₂) (hp : 2 ≤ p) :
    gaussianRangeAlpha k₁ p ≤ gaussianRangeAlpha k₂ p := by
  rw [gaussianRangeAlpha_def, gaussianRangeAlpha_def]
  exact Real.sqrt_le_sqrt (gaussianRangeAlphaSq_mono_left hk hp)

theorem gaussianRangeAlpha_le_of_sub_one_eq {k p : ℕ} {γ : ℝ}
    (hk : 1 ≤ k) (hp : 2 ≤ p) (hγ : 0 < γ) (hpγ : (p : ℝ) - 1 = γ * (k : ℝ)) :
    gaussianRangeAlpha k p ≤
      Real.sqrt (1 + (Real.exp 1 * Real.sqrt (1 / γ + 4 / 3) + Real.sqrt (1 / γ)) ^ 2) := by
  have hkR : (1 : ℝ) ≤ k := (by exact_mod_cast hk); have hpR : (2 : ℝ) ≤ p := (by exact_mod_cast hp)
  have hp1 : 0 < (p : ℝ) - 1 := (by linarith); have hp2 : 0 < (p : ℝ) ^ 2 - 1 := (by nlinarith)
  have hk_div : (k : ℝ) / ((p : ℝ) - 1) = 1 / γ := by
    rw [hpγ]; field_simp [hγ.ne', show (k : ℝ) ≠ 0 by linarith]
  have hA_le : (p : ℝ) * min ((Real.exp 1) ^ 2 * ((k : ℝ) + p) / ((p : ℝ) ^ 2 - 1))
        ((k : ℝ) / ((p : ℝ) - 1)) ≤ (Real.exp 1) ^ 2 * (1 / γ + 4 / 3) := by
    refine (mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg p)).trans ?_
    rw [show (p : ℝ) * ((Real.exp 1) ^ 2 * ((k : ℝ) + p) / ((p : ℝ) ^ 2 - 1)) =
        (Real.exp 1) ^ 2 * (((p : ℝ) / ((p : ℝ) + 1)) * ((k : ℝ) / ((p : ℝ) - 1)) +
          (p : ℝ) ^ 2 / ((p : ℝ) ^ 2 - 1)) by
        rw [show (p : ℝ) ^ 2 - 1 = ((p : ℝ) - 1) * ((p : ℝ) + 1) by ring]
        field_simp [hp1.ne', show (p : ℝ) + 1 ≠ 0 by linarith], hk_div]
    refine mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_of_le_one_left (by positivity) ((div_le_one (by linarith)).mpr (by linarith)))
      ((div_le_div_iff₀ hp2 (by norm_num)).mpr (by nlinarith))) (sq_nonneg _)
  rw [gaussianRangeAlpha_def]; refine Real.sqrt_le_sqrt ?_; rw [gaussianRangeAlphaSq_def, hk_div]
  have hsqrtA := (Real.sqrt_le_sqrt (hk_div ▸ hA_le)).trans_eq
    (by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos 1).le]); gcongr

private lemma branchA_aux_le {p : ℕ} {r₁ r₂ : ℝ} (hp7 : 7 ≤ p) (hr₁ : 1 ≤ r₁) (hr : r₁ ≤ r₂) :
    let P : ℝ := (p : ℝ); let a : ℝ := Real.sqrt (P * (Real.exp 1) ^ 2 / (P ^ 2 - 1))
    let b : ℝ := Real.sqrt (1 / (P - 1))
    (a ^ 2 + 2 * a * b * Real.sqrt (r₁ * (r₁ + P))) / (r₁ + P - 1) ≤
      (a ^ 2 + 2 * a * b * Real.sqrt (r₂ * (r₂ + P))) / (r₂ + P - 1) := by
  intro P a b; have hP : (7 : ℝ) ≤ P := (by dsimp [P]; exact_mod_cast hp7)
  have hP1 : 0 < P - 1 := (by linarith)
  have ha_nn : 0 ≤ a := Real.sqrt_nonneg _; have hb_nn : 0 ≤ b := Real.sqrt_nonneg _
  have hab_ge : a ≤ (P - 2) * b := by
    rw [← sq_le_sq₀ ha_nn (mul_nonneg (by linarith) hb_nn), mul_pow]
    have ha2 : a ^ 2 = P * (Real.exp 1) ^ 2 / (P ^ 2 - 1) :=
      Real.sq_sqrt (div_nonneg (by positivity) (by nlinarith))
    have hb2 : b ^ 2 = 1 / (P - 1) := Real.sq_sqrt (div_nonneg zero_le_one hP1.le)
    have hexp : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hexp2 : (Real.exp 1) ^ 2 ≤ 9 := (by nlinarith [Real.exp_pos 1])
    rw [ha2, hb2, show P ^ 2 - 1 = (P - 1) * (P + 1) by ring,
      div_le_iff₀ (show (0 : ℝ) < (P - 1) * (P + 1) by nlinarith),
      show (P - 2) ^ 2 * (1 / (P - 1)) * ((P - 1) * (P + 1)) = (P - 2) ^ 2 * (P + 1) by
        field_simp [hP1.ne']]; nlinarith
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  set s₁ := Real.sqrt (r₁ * (r₁ + P)); set s₂ := Real.sqrt (r₂ * (r₂ + P))
  have hs₁_pos : 0 < s₁ := Real.sqrt_pos.mpr (by nlinarith)
  have hs₂_pos : 0 < s₂ := Real.sqrt_pos.mpr (by nlinarith)
  have hs₁_sq : s₁ ^ 2 = r₁ * (r₁ + P) := Real.sq_sqrt (by nlinarith)
  have hs₂_sq : s₂ ^ 2 = r₂ * (r₂ + P) := Real.sq_sqrt (by nlinarith)
  have hs₁_le : s₁ ≤ r₁ + P / 2 := (by rw [← sq_le_sq₀ hs₁_pos.le (by linarith), hs₁_sq]; nlinarith)
  have hs₂_le : s₂ ≤ r₂ + P / 2 := (by rw [← sq_le_sq₀ hs₂_pos.le (by linarith), hs₂_sq]; nlinarith)
  set X := (r₁ + P - 1) * s₂; set Y := (r₂ + P - 1) * s₁
  have hXY_pos : 0 < X + Y :=
    add_pos (mul_pos (by linarith) hs₂_pos) (mul_pos (by linarith) hs₁_pos)
  have hdiff_sq : X ^ 2 - Y ^ 2 =
      (r₂ - r₁) * ((P - 2) * r₁ * r₂ + (P - 1) ^ 2 * (r₁ + r₂ + P)) := by
    dsimp [X, Y]; linear_combination (r₁ + P - 1) ^ 2 * hs₂_sq - (r₂ + P - 1) ^ 2 * hs₁_sq
  have hsum_le : (P - 2) * (X + Y) ≤ 2 * ((P - 2) * r₁ * r₂ + (P - 1) ^ 2 * (r₁ + r₂ + P)) := by
    have hXY_ub : X + Y ≤ 2 * r₁ * r₂ + (3 * P / 2 - 1) * (r₁ + r₂) + P * (P - 1) := by
      dsimp [X, Y]; nlinarith
    have := mul_le_mul_of_nonneg_left hXY_ub (show 0 ≤ P - 2 by linarith); nlinarith
  have hXY_diff : (P - 2) * (r₂ - r₁) ≤ 2 * (X - Y) :=
    le_of_mul_le_mul_right ((by ring : (P - 2) * (r₂ - r₁) * (X + Y) =
      (r₂ - r₁) * ((P - 2) * (X + Y))).le.trans <|
      (mul_le_mul_of_nonneg_left hsum_le (by linarith)).trans_eq
      (by linear_combination -2 * hdiff_sq)) hXY_pos
  have h1 := mul_le_mul_of_nonneg_left hXY_diff (mul_nonneg ha_nn hb_nn)
  have h2 : a ^ 2 * (r₂ - r₁) ≤ a * ((P - 2) * b) * (r₂ - r₁) := by
    rw [sq]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hab_ge ha_nn) (by linarith)
  dsimp [X, Y] at h1; linarith

theorem gaussianRangeAlphaSq_div_add_sub_one_mono {k₁ k₂ p : ℕ}
    (hk₁ : 1 ≤ k₁) (hk : k₁ ≤ k₂) (hp : 2 ≤ p) :
    gaussianRangeAlphaSq k₁ p / ((k₁ : ℝ) + p - 1) ≤
      gaussianRangeAlphaSq k₂ p / ((k₂ : ℝ) + p - 1) := by
  set P : ℝ := (p : ℝ); set r₁ : ℝ := (k₁ : ℝ); set r₂ : ℝ := (k₂ : ℝ)
  have hP : (2 : ℝ) ≤ P := (by dsimp [P]; exact_mod_cast hp)
  have hr₁ : (1 : ℝ) ≤ r₁ := (by dsimp [r₁]; exact_mod_cast hk₁)
  have hr : r₁ ≤ r₂ := Nat.cast_le.mpr hk
  have hd₁ : 0 < r₁ + P - 1 := (by linarith); have hd₂ : 0 < r₂ + P - 1 := (by linarith)
  have hp1 : 0 < P - 1 := (by linarith); have hp2 : 0 < P ^ 2 - 1 := (by nlinarith)
  by_cases hbranch : r₂ / (P - 1) ≤ (Real.exp 1) ^ 2 * (r₂ + P) / (P ^ 2 - 1)
  · set c : ℝ := (Real.sqrt P + 1) ^ 2 / (P - 1)
    have hc_id : ∀ r : ℝ, 0 ≤ r →
        1 + (Real.sqrt (P * (r / (P - 1))) + Real.sqrt (r / (P - 1))) ^ 2 = 1 + c * r := by
      intro r hr0; rw [Real.sqrt_mul (by linarith),
        show Real.sqrt P * Real.sqrt (r / (P - 1)) + Real.sqrt (r / (P - 1)) =
          (Real.sqrt P + 1) * Real.sqrt (r / (P - 1)) by ring,
        mul_pow, Real.sq_sqrt (div_nonneg hr0 hp1.le)]; dsimp [c]; ring
    have hα₁_le : gaussianRangeAlphaSq k₁ p ≤ 1 + c * r₁ := by
      rw [gaussianRangeAlphaSq_def, ← hc_id r₁ (by linarith)]
      have hs := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
        (min_le_right ((Real.exp 1) ^ 2 * (r₁ + P) / (P ^ 2 - 1)) (r₁ / (P - 1)))
        (show 0 ≤ P by linarith))
      dsimp [P, r₁] at hs ⊢; gcongr
    have hα₂_eq : gaussianRangeAlphaSq k₂ p = 1 + c * r₂ := by
      rw [gaussianRangeAlphaSq_def, show (k₂ : ℝ) = r₂ from rfl, show (p : ℝ) = P from rfl,
        min_eq_right hbranch, hc_id r₂ (by linarith)]
    refine (div_le_div_of_nonneg_right hα₁_le hd₁.le).trans ?_
    rw [hα₂_eq, div_le_div_iff₀ hd₁ hd₂]
    have : 1 ≤ c * (P - 1) := (by rw [div_mul_cancel₀ _ hp1.ne']; nlinarith [Real.sqrt_nonneg P])
    nlinarith
  · push Not at hbranch
    have hp7 : 7 ≤ p := by
      have hmul := (div_lt_div_iff₀ hp2 hp1).mp hbranch
      have hexp2 : (7.29 : ℝ) < (Real.exp 1) ^ 2 := by
        have : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9; nlinarith
      have hlt_prod := lt_trans (mul_lt_mul_of_pos_right
        (mul_lt_mul_of_pos_right hexp2 (show 0 < r₂ + P by linarith)) hp1)
        (by linarith : _ < r₂ * (P + 1) * (P - 1))
      have hlin := lt_of_mul_lt_mul_right hlt_prod hp1.le; by_contra hlt
      have : P ≤ 6 := (by dsimp [P]; exact_mod_cast Nat.le_of_lt_succ (not_le.mp hlt)); nlinarith
    set a : ℝ := Real.sqrt (P * (Real.exp 1) ^ 2 / (P ^ 2 - 1))
    set b : ℝ := Real.sqrt (1 / (P - 1))
    have hA_decomp : ∀ r : ℝ, 1 ≤ r →
        (1 + (Real.sqrt (P * ((Real.exp 1) ^ 2 * (r + P) / (P ^ 2 - 1))) +
          Real.sqrt (r / (P - 1))) ^ 2) / (r + P - 1) =
          (a ^ 2 + b ^ 2) + (a ^ 2 + 2 * a * b * Real.sqrt (r * (r + P))) / (r + P - 1) := by
      intro r hr0; have hdr : 0 < r + P - 1 := (by linarith)
      have hb_sq : b ^ 2 * (P - 1) = 1 := by
        rw [Real.sq_sqrt (div_nonneg zero_le_one hp1.le), one_div, inv_mul_cancel₀ hp1.ne']
      rw [show P * ((Real.exp 1) ^ 2 * (r + P) / (P ^ 2 - 1)) =
            (P * (Real.exp 1) ^ 2 / (P ^ 2 - 1)) * (r + P) by ring,
        Real.sqrt_mul (div_nonneg (by positivity) hp2.le),
        show r / (P - 1) = (1 / (P - 1)) * r by ring,
        Real.sqrt_mul (div_nonneg zero_le_one hp1.le),
        show (a * Real.sqrt (r + P) + b * Real.sqrt r) ^ 2 =
          a ^ 2 * (Real.sqrt (r + P)) ^ 2 + b ^ 2 * (Real.sqrt r) ^ 2 +
            2 * a * b * (Real.sqrt (r + P) * Real.sqrt r) by ring,
        Real.sq_sqrt (x := r + P) (by linarith), Real.sq_sqrt (x := r) (by linarith),
        ← Real.sqrt_mul (by linarith), show (r + P) * r = r * (r + P) by ring]
      field_simp [hdr.ne']; linear_combination -hb_sq
    have hα₁_le : gaussianRangeAlphaSq k₁ p / (r₁ + P - 1) ≤
        (a ^ 2 + b ^ 2) + (a ^ 2 + 2 * a * b * Real.sqrt (r₁ * (r₁ + P))) / (r₁ + P - 1) := by
      rw [← hA_decomp r₁ hr₁]; refine div_le_div_of_nonneg_right ?_ hd₁.le
      rw [gaussianRangeAlphaSq_def]
      have hs := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
        (min_le_left ((Real.exp 1) ^ 2 * (r₁ + P) / (P ^ 2 - 1)) (r₁ / (P - 1)))
        (show 0 ≤ P by linarith))
      dsimp [P, r₁] at hs ⊢; gcongr
    have hα₂_eq : gaussianRangeAlphaSq k₂ p / (r₂ + P - 1) =
        (a ^ 2 + b ^ 2) + (a ^ 2 + 2 * a * b * Real.sqrt (r₂ * (r₂ + P))) / (r₂ + P - 1) := by
      rw [← hA_decomp r₂ (hr₁.trans hr), gaussianRangeAlphaSq_def,
        show (k₂ : ℝ) = r₂ from rfl, show (p : ℝ) = P from rfl, min_eq_left hbranch.le]
    rw [hα₂_eq]; exact hα₁_le.trans (add_le_add le_rfl (branchA_aux_le hp7 hr₁ hr))

theorem oneLevelBetaFactor_le_of_sub_one_eq {k_τ k p n_near : ℕ} {γ c_geom : ℝ}
    (hk_τ : 1 ≤ k_τ) (hle : k_τ ≤ k) (hp : 2 ≤ p) (hγ : 0 < γ)
    (hpγ : (p : ℝ) - 1 = γ * (k : ℝ)) (hc : 1 ≤ c_geom)
    (hn : (n_near : ℝ) ≤ (c_geom - 1) * (k : ℝ)) :
    oneLevelBetaFactor k_τ p n_near ≤
      gaussianRangeAlpha k p * Real.sqrt (1 + (c_geom - 1) / (1 + γ)) := by
  have hkR : (1 : ℝ) ≤ k := (by exact_mod_cast hk_τ.trans hle)
  have hpR : (2 : ℝ) ≤ p := (by exact_mod_cast hp)
  have hd_k : 0 < (k : ℝ) + p - 1 := (by linarith); have h1γ : 0 < 1 + γ := (by linarith)
  rw [← sq_le_sq₀ (oneLevelBetaFactor_pos n_near hp).le
      (mul_nonneg (gaussianRangeAlpha_nonneg k p) (Real.sqrt_nonneg _)),
    oneLevelBetaFactor_sq n_near hp, mul_pow, gaussianRangeAlpha_sq,
    Real.sq_sqrt (add_nonneg zero_le_one (div_nonneg (by linarith) h1γ.le))]
  have hstep2 := (mul_le_mul_of_nonneg_left (gaussianRangeAlphaSq_div_add_sub_one_mono hk_τ hle hp)
    (Nat.cast_nonneg (n_near : ℕ))).trans (mul_le_mul_of_nonneg_right hn
      (div_nonneg (gaussianRangeAlphaSq_pos k p).le hd_k.le))
  calc gaussianRangeAlphaSq k_τ p * (1 + (n_near : ℝ) / ((k_τ : ℝ) + p - 1))
      = gaussianRangeAlphaSq k_τ p +
          (n_near : ℝ) * (gaussianRangeAlphaSq k_τ p / ((k_τ : ℝ) + p - 1)) := by ring
    _ ≤ gaussianRangeAlphaSq k p +
          ((c_geom - 1) * (k : ℝ)) * (gaussianRangeAlphaSq k p / ((k : ℝ) + p - 1)) :=
        add_le_add (gaussianRangeAlphaSq_mono_left hle hp) hstep2
    _ = gaussianRangeAlphaSq k p * (1 + ((c_geom - 1) * (k : ℝ)) / ((k : ℝ) + p - 1)) := by ring
    _ = gaussianRangeAlphaSq k p * (1 + (c_geom - 1) / (1 + γ)) := by
        rw [show (k : ℝ) + p - 1 = (1 + γ) * (k : ℝ) by linarith [hpγ]]
        congr 2; field_simp [h1γ.ne', show (k : ℝ) ≠ 0 by linarith]

section BestRank
variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
/-- Squared Frobenius approximation error of the best rank-`≤ k` approximation to `A`. -/
def bestRankApproxErrSq (A : Matrix m n 𝕜) (k : ℕ) : ℝ :=
  ⨅ M : {M : Matrix m n 𝕜 // M.rank ≤ k}, ‖A - M.1‖ ^ 2
theorem bestRankApproxErrSq_def (A : Matrix m n 𝕜) (k : ℕ) :
    bestRankApproxErrSq A k = ⨅ M : {M : Matrix m n 𝕜 // M.rank ≤ k}, ‖A - M.1‖ ^ 2 := by rfl
theorem bestRankApproxErrSq_eq_sInf (A : Matrix m n 𝕜) (k : ℕ) :
    bestRankApproxErrSq A k = sInf ((fun M : Matrix m n 𝕜 ↦ ‖A - M‖ ^ 2) '' {M | M.rank ≤ k}) := by
  rw [bestRankApproxErrSq_def, sInf_image']; rfl
theorem bestRankApproxErrSq_le_of_rank_le (A : Matrix m n 𝕜) {k : ℕ} {M : Matrix m n 𝕜}
    (hM : M.rank ≤ k) : bestRankApproxErrSq A k ≤ ‖A - M‖ ^ 2 := by
  rw [bestRankApproxErrSq_def]
  exact csInf_le ⟨0, fun _ hr ↦ by obtain ⟨_, rfl⟩ := hr; exact sq_nonneg _⟩ ⟨⟨M, hM⟩, rfl⟩
theorem le_bestRankApproxErrSq_iff (A : Matrix m n 𝕜) (k : ℕ) {c : ℝ} :
    c ≤ bestRankApproxErrSq A k ↔ ∀ M : Matrix m n 𝕜, M.rank ≤ k → c ≤ ‖A - M‖ ^ 2 := by
  have : Nonempty {M : Matrix m n 𝕜 // M.rank ≤ k} := ⟨⟨0, by simp⟩⟩
  refine ⟨fun h M hM ↦ h.trans (bestRankApproxErrSq_le_of_rank_le A hM), fun h ↦ ?_⟩
  rw [bestRankApproxErrSq_def]; exact le_ciInf fun ⟨M, hM⟩ ↦ h M hM
theorem bestRankApproxErrSq_nonneg (A : Matrix m n 𝕜) (k : ℕ) : 0 ≤ bestRankApproxErrSq A k :=
  (le_bestRankApproxErrSq_iff A k).mpr fun _ _ ↦ sq_nonneg _
theorem bestRankApproxErrSq_eq_truncatedSVD [DecidableEq n] (A : Matrix m n 𝕜) (k : ℕ) :
    bestRankApproxErrSq A k = ‖A - A.truncatedSVD k‖ ^ 2 := by
  refine le_antisymm (bestRankApproxErrSq_le_of_rank_le A (A.rank_truncatedSVD_le k)) ?_
  rw [le_bestRankApproxErrSq_iff, A.frobenius_norm_sub_truncatedSVD_sq k]
  exact fun _ hM ↦ Matrix.sum_sq_singularValues_le_frobenius_norm_sub_sq_of_rank_le A hM
end BestRank
end RecoveryFactors

/-! ### 2. Expected Squared Projection Residual for Gaussian Range Finding -/

section GaussianRangeEstimate
variable {𝕜 : Type*} [RCLike 𝕜]
private lemma frobenius_norm_sq_right_split {m n k₁ k₂ : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] [Fintype k₁] [DecidableEq k₁]
    [Fintype k₂] [DecidableEq k₂] {V₁ : Matrix n k₁ 𝕜} {V₂ : Matrix n k₂ 𝕜}
    (hV : IsUnitaryMatrix (Matrix.fromCols V₁ V₂)) (X₁ : Matrix m k₁ 𝕜) (X₂ : Matrix m k₂ 𝕜) :
    ‖X₁ * V₁ᴴ + X₂ * V₂ᴴ‖ ^ 2 = ‖X₁‖ ^ 2 + ‖X₂‖ ^ 2 := by
  rw [← fromCols_mul_conjTranspose, hV.isOrthonormalCols.frobenius_norm_mul_conjTranspose,
    frobenius_norm_sq_eq_sum, frobenius_norm_sq_eq_sum, frobenius_norm_sq_eq_sum]
  simp [Finset.sum_add_distrib]
private lemma l2OpNorm_le_frobenius_field {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
    (Y : Matrix κ ι 𝕜) : (open scoped Matrix.Norms.L2Operator in ‖Y‖) ≤ ‖Y‖ := by
  rw [open scoped Matrix.Norms.L2Operator in Matrix.l2_opNorm_def Y]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Y) fun v ↦ ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg Y) (norm_nonneg v)), mul_pow,
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, frobenius_norm_sq_eq_sum Y,
    Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ ↦ (pow_le_pow_left₀ (norm_nonneg _)
    (by simpa [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, norm_mul] using
      norm_sum_le Finset.univ (fun j : ι ↦ Y a j * v.ofLp j)) 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖Y a j‖) (fun j ↦ ‖v.ofLp j‖))
private lemma frobenius_mul_le_frobenius_mul_l2OpNorm {m κ ι : Type*}
    [Fintype m] [Fintype κ] [Fintype ι] [DecidableEq ι] (X : Matrix m κ 𝕜) (Y : Matrix κ ι 𝕜) :
    ‖X * Y‖ ≤ ‖X‖ * (open scoped Matrix.Norms.L2Operator in ‖Y‖) := by
  classical
  set opY : ℝ := (open scoped Matrix.Norms.L2Operator in ‖Y‖)
  have hopY_nn : 0 ≤ opY := by
    rw [show opY = _ from open scoped Matrix.Norms.L2Operator in Matrix.l2_opNorm_def Y]
    exact norm_nonneg _
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) hopY_nn), mul_pow,
    frobenius_norm_sq_eq_sum, frobenius_norm_sq_eq_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  let u : EuclideanSpace 𝕜 κ := WithLp.toLp 2 (fun b : κ ↦ star (X i b))
  have hmv : ‖(EuclideanSpace.equiv ι 𝕜).symm (Yᴴ *ᵥ u.ofLp)‖ ≤ opY * ‖u‖ := by
    dsimp [opY]; exact open scoped Matrix.Norms.L2Operator in
      (Matrix.l2_opNorm_conjTranspose Y) ▸ Matrix.l2_opNorm_mulVec Yᴴ u
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hmv 2
  rw [mul_pow, mul_comm (opY ^ 2), EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hsq
  refine (Finset.sum_congr rfl fun j _ ↦ ?_).le.trans (hsq.trans_eq (congrArg (· * opY ^ 2)
    (Finset.sum_congr rfl fun b _ ↦ by simp [u])))
  have hj : (Yᴴ *ᵥ u.ofLp) j = star ((X * Y) i j) := by
    simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, mul_comm, u]
  simp [hj]
private lemma frobenius_norm_sq_one_sub_pinv_mul {k p : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (hκ : Fintype.card κ = k + p) {Ω₁ : Matrix (Fin k) κ 𝕜} (hPos : (Ω₁ * Ω₁ᴴ).PosDef) :
    ‖(1 : Matrix κ κ 𝕜) - Ω₁.pinv * Ω₁‖ ^ 2 = (p : ℝ) := by
  set P_row : Matrix κ κ 𝕜 := Ω₁.pinv * Ω₁
  have hP2 : P_row * P_row = P_row := (by
    dsimp [P_row]; rw [← Matrix.mul_assoc, Matrix.pinv_mul_self_mul_pinv])
  apply RCLike.ofReal_injective (K := 𝕜)
  rw [ofReal_frobenius_norm_sq, show (1 - P_row)ᴴ = 1 - P_row by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, (Matrix.isHermitian_pinv_mul Ω₁).eq],
    show (1 - P_row) * (1 - P_row) = 1 - P_row by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.one_mul, hP2]; abel,
    Matrix.trace_sub, Matrix.trace_one, hκ, show P_row.trace = (k : 𝕜) by
      dsimp [P_row]; rw [Matrix.trace_mul_comm, (pinv_props_of_posDef_mul_conjTranspose hPos).2.2.1,
        Matrix.trace_one, Fintype.card_fin]]; push_cast; ring
private lemma l2_add_sq_bound {α : Type*} [MeasurableSpace α] {ν : Measure α} {f g : α → ℝ}
    (hf_m : Measurable f) (hg_m : Measurable g) (hf2 : Integrable (fun x ↦ f x ^ 2) ν)
    (hg2 : Integrable (fun x ↦ g x ^ 2) ν) :
    Integrable (fun x ↦ (f x + g x) ^ 2) ν ∧ ∫ x, (f x + g x) ^ 2 ∂ν ≤
      (Real.sqrt (∫ x, f x ^ 2 ∂ν) + Real.sqrt (∫ x, g x ^ 2 ∂ν)) ^ 2 := by
  have hadd2 : Integrable (fun x ↦ (f x + g x) ^ 2) ν :=
    ((hf2.add hg2).const_mul 2).mono' ((hf_m.add hg_m).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; dsimp; nlinarith [sq_nonneg (f x - g x)])
  refine ⟨hadd2, ?_⟩
  set A := ∫ x, f x ^ 2 ∂ν; set B := ∫ x, g x ^ 2 ∂ν; set s := Real.sqrt A + Real.sqrt B
  have hA_nn : 0 ≤ A := integral_nonneg fun x ↦ sq_nonneg (f x)
  have hB_nn : 0 ≤ B := integral_nonneg fun x ↦ sq_nonneg (g x)
  have hlim : Tendsto (fun ε : ℝ ↦ (s + 2 * ε) ^ 2) (𝓝[>] 0) (𝓝 ((s + 2 * 0) ^ 2)) :=
    (((continuous_const.add (continuous_const.mul continuous_id)).pow 2).tendsto 0).mono_left
      nhdsWithin_le_nhds
  simpa using ge_of_tendsto hlim (eventually_nhdsWithin_iff.mpr <| Eventually.of_forall
    fun ε (hε : 0 < ε) ↦ by
      set a := Real.sqrt A + ε; set b := Real.sqrt B + ε; set u := b / a
      have ha : 0 < a := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hε
      have hb : 0 < b := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hε
      have hu : 0 < u := div_pos hb ha
      have hpw : ∀ x, (f x + g x) ^ 2 ≤ (1 + u) * f x ^ 2 + (1 + u⁻¹) * g x ^ 2 := fun x ↦ by
        have hnn := mul_nonneg (inv_nonneg.mpr hu.le) (sq_nonneg (u * f x - g x))
        have hid : (1 + u) * f x ^ 2 + (1 + u⁻¹) * g x ^ 2 - (f x + g x) ^ 2 =
            u⁻¹ * (u * f x - g x) ^ 2 := (by field_simp [hu.ne']; ring); linarith
      refine (integral_mono hadd2 ((hf2.const_mul _).add (hg2.const_mul _)) hpw).trans ?_
      dsimp only [Pi.add_apply]
      rw [integral_add (hf2.const_mul _) (hg2.const_mul _), integral_const_mul, integral_const_mul]
      have hAa : A ≤ a ^ 2 := (Real.sq_sqrt hA_nn).symm.le.trans
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) (by dsimp [a]; linarith) 2)
      have hBb : B ≤ b ^ 2 := (Real.sq_sqrt hB_nn).symm.le.trans
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) (by dsimp [b]; linarith) 2)
      refine (add_le_add (mul_le_mul_of_nonneg_left hAa (by positivity))
        (mul_le_mul_of_nonneg_left hBb (by positivity))).trans_eq ?_
      dsimp [u, a, b, s]; field_simp [ha.ne', hb.ne']; ring)
private lemma prod_sketch_sq_integral {α m₁ m₂ κ r : Type*} [MeasurableSpace α] {μ₁ : Measure α}
    [SFinite μ₁] [Fintype m₁] [Fintype m₂] [Fintype κ] [Fintype r] (S : Matrix m₁ m₂ 𝕜)
    {W : α → Matrix κ r 𝕜} (hW_m : Measurable W) (hW_int : Integrable (fun x ↦ ‖W x‖ ^ 2) μ₁) :
    let h : α × Matrix m₂ κ 𝕜 → ℝ := fun q ↦ ‖S * q.2 * W q.1‖
    Measurable h ∧ Integrable (fun q ↦ h q ^ 2) (μ₁.prod (stdGaussianFieldMatrix 𝕜 m₂ κ)) ∧
      ∫ q, h q ^ 2 ∂(μ₁.prod (stdGaussianFieldMatrix 𝕜 m₂ κ)) =
        ‖S‖ ^ 2 * ∫ x, ‖W x‖ ^ 2 ∂μ₁ := by
  intro h; have hh_m : Measurable h := (measurable_frobenius_norm_field (𝕜 := 𝕜)).comp
    (TauCeti.measurable_matrix_mul.comp ((TauCeti.measurable_matrix_mul.comp
      (measurable_const.prodMk measurable_snd)).prodMk (hW_m.comp measurable_fst)))
  have hh_int : Integrable (fun q ↦ h q ^ 2) (μ₁.prod (stdGaussianFieldMatrix 𝕜 m₂ κ)) := by
    rw [integrable_prod_iff (hh_m.pow_const 2).aestronglyMeasurable]
    refine ⟨ae_of_all _ fun x ↦
      integrable_frobenius_norm_mul_mul_stdGaussianFieldMatrix_sq S (W x), ?_⟩
    rw [show (fun x ↦ ∫ y, ‖h (x, y) ^ 2‖ ∂stdGaussianFieldMatrix 𝕜 m₂ κ) =
        fun x ↦ ‖S‖ ^ 2 * ‖W x‖ ^ 2 from funext fun x ↦ by
      simp_rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact integral_frobenius_norm_mul_mul_stdGaussianFieldMatrix_sq S (W x)]
    exact hW_int.const_mul _
  refine ⟨hh_m, hh_int, ?_⟩
  rw [integral_prod _ hh_int, show (fun x ↦ ∫ y, h (x, y) ^ 2 ∂stdGaussianFieldMatrix 𝕜 m₂ κ) =
      fun x ↦ ‖S‖ ^ 2 * ‖W x‖ ^ 2 from
    funext fun x ↦ integral_frobenius_norm_mul_mul_stdGaussianFieldMatrix_sq S (W x),
    integral_const_mul]
variable {m n κ : Type*} [Fintype m] [DecidableEq m] [Fintype n] [Fintype κ]
theorem frobenius_norm_complLeftSingularCols_conjTranspose_mul_any {l r : Type*} [Fintype l]
    [Fintype r] (M : Matrix m l 𝕜) (B : Matrix m r 𝕜) (k : ℕ) (hk : k ≤ Fintype.card m) :
    ‖(complLeftSingularCols M k hk)ᴴ * B‖ =
      ‖(1 - topLeftSingularCols M k hk * (topLeftSingularCols M k hk)ᴴ) * B‖ := by
  obtain ⟨_, _, hQp, hsum⟩ :=
    (isUnitaryMatrix_fromCols_iff _ _).mp (isUnitaryMatrix_fromCols_leftSingularCols M k hk)
  rw [← eq_sub_of_add_eq' hsum, Matrix.mul_assoc, hQp.frobenius_norm_mul]
private lemma frobenius_norm_one_sub_topLeftSingularCols_mul_le_norm {l r : Type*} [Fintype l]
    [Fintype r] (M : Matrix m l 𝕜) (B : Matrix m r 𝕜) (k : ℕ) (hk : k ≤ Fintype.card m) :
    ‖(1 - topLeftSingularCols M k hk * (topLeftSingularCols M k hk)ᴴ) * B‖ ≤ ‖B‖ := by
  have hU := (isUnitaryMatrix_fromCols_leftSingularCols M k hk).conjTranspose.isOrthonormalCols
  rw [← frobenius_norm_complLeftSingularCols_conjTranspose_mul_any,
    ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← hU.frobenius_norm_mul_sq B,
    conjTranspose_fromCols, Matrix.fromRows_mul, frobenius_norm_sq_eq_sum, frobenius_norm_sq_eq_sum]
  simp only [Fintype.sum_sum_type, Matrix.fromRows_apply_inr]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
private lemma measurable_rangeResidualSq (A : Matrix m n 𝕜) (k : ℕ) (hk : k ≤ Fintype.card m) :
    Measurable fun Ω : Matrix n κ 𝕜 ↦
      ‖(1 - topLeftSingularCols (A * Ω) k hk * (topLeftSingularCols (A * Ω) k hk)ᴴ) * A‖ ^ 2 := by
  have hQ : Measurable fun Ω : Matrix n κ 𝕜 ↦ topLeftSingularCols (A * Ω) k hk :=
    (measurable_topLeftSingularCols (m := m) (l := κ) (𝕜 := 𝕜) k hk).comp
      (TauCeti.measurable_matrix_mul.comp (measurable_const.prodMk measurable_id))
  have hconj : Measurable (Matrix.conjTranspose : Matrix m (Fin k) 𝕜 → Matrix (Fin k) m 𝕜) :=
    Measurable.of_eval_matrix _ fun _ _ ↦ continuous_star.measurable.comp Matrix.measurable_apply
  have hQQ := TauCeti.measurable_matrix_mul.comp (hQ.prodMk (hconj.comp hQ))
  have hP : Measurable fun Ω : Matrix n κ 𝕜 ↦ (1 : Matrix m m 𝕜) -
      topLeftSingularCols (A * Ω) k hk * (topLeftSingularCols (A * Ω) k hk)ᴴ :=
    Measurable.of_eval_matrix _ fun _ _ ↦ measurable_const.sub (Matrix.measurable_apply.comp hQQ)
  exact ((measurable_frobenius_norm_field (𝕜 := 𝕜)).comp (TauCeti.measurable_matrix_mul.comp
    (hP.prodMk (measurable_const : Measurable fun _ : Matrix n κ 𝕜 ↦ A)))).pow_const 2
private lemma integrable_and_integral_rangeResidualSq_le (A : Matrix m n 𝕜) {k p : ℕ}
    (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card m) (hp : 2 ≤ p) (hκ : Fintype.card κ = k + p)
    {M : Matrix m n 𝕜} (hM : M.rank ≤ k) :
    Integrable (fun Ω : Matrix n κ 𝕜 ↦
        ‖(1 - topLeftSingularCols (A * Ω) k hk * (topLeftSingularCols (A * Ω) k hk)ᴴ) * A‖ ^ 2)
        (stdGaussianFieldMatrix 𝕜 n κ) ∧
      ∫ Ω : Matrix n κ 𝕜,
        ‖(1 - topLeftSingularCols (A * Ω) k hk * (topLeftSingularCols (A * Ω) k hk)ᴴ) * A‖ ^ 2
        ∂(stdGaussianFieldMatrix 𝕜 n κ) ≤ gaussianRangeAlphaSq k p * ‖A - M‖ ^ 2 := by
  classical
  set ψ : Matrix n κ 𝕜 → ℝ := fun Ω ↦
    ‖(1 - topLeftSingularCols (A * Ω) k hk * (topLeftSingularCols (A * Ω) k hk)ᴴ) * A‖ ^ 2
  have hψ_meas : Measurable ψ := measurable_rangeResidualSq A k hk
  by_cases hkn : Fintype.card n ≤ k
  · have hae_zero : ψ =ᵐ[stdGaussianFieldMatrix 𝕜 n κ] (fun _ ↦ (0 : ℝ)) := by
      filter_upwards [ae_posDef_mul_conjTranspose_stdGaussianFieldMatrix (𝕜 := 𝕜) (k := n) (n := κ)
        (by omega)] with Ω hΩ
      have hrk := (Matrix.rank_mul_le_left A Ω).trans (A.rank_le_card_width.trans hkn)
      have hle0 := frobenius_norm_sq_one_sub_topLeftSingularCols_mul_le (A * Ω) k hk hrk
      simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        at hle0
      have hPAΩ := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle0 (sq_nonneg _)))
      have hA_eq : A = (A * Ω) * Ω.pinv := by
        rw [Matrix.mul_assoc, (pinv_props_of_posDef_mul_conjTranspose hΩ).2.2.1, Matrix.mul_one]
      have hPA : (1 - topLeftSingularCols (A * Ω) k hk *
          (topLeftSingularCols (A * Ω) k hk)ᴴ) * A = 0 :=
        (congrArg _ hA_eq).trans (by rw [← Matrix.mul_assoc, hPAΩ, Matrix.zero_mul])
      simp [ψ, hPA]
    refine ⟨(integrable_zero _ _ _).congr hae_zero.symm, ?_⟩
    rw [integral_congr_ae hae_zero, integral_zero]
    exact mul_nonneg (gaussianRangeAlphaSq_pos k p).le (sq_nonneg _)
  · push Not at hkn; have hk_n : k ≤ Fintype.card n := hkn.le
    set V₁ := topLeftSingularCols Aᴴ k hk_n; set V₂ := complLeftSingularCols Aᴴ k hk_n
    set V := Matrix.fromCols V₁ V₂
    have hV : IsUnitaryMatrix V := isUnitaryMatrix_fromCols_leftSingularCols Aᴴ k hk_n
    obtain ⟨_, _, _, hVsum⟩ := (isUnitaryMatrix_fromCols_iff V₁ V₂).mp hV
    set S₁ := A * V₁; set S₂ := A * V₂
    have hS₂_le : ‖S₂‖ ^ 2 ≤ ‖A - M‖ ^ 2 := by
      have hMH_rk : Mᴴ.rank ≤ k := by rwa [Matrix.rank_conjTranspose]
      calc ‖S₂‖ ^ 2 = ‖V₂ᴴ * Aᴴ‖ ^ 2 := by
            rw [← Matrix.frobenius_norm_conjTranspose S₂]; simp [S₂, Matrix.conjTranspose_mul]
        _ = ‖(1 - V₁ * V₁ᴴ) * Aᴴ‖ ^ 2 := by
            rw [frobenius_norm_complLeftSingularCols_conjTranspose_mul_eq Aᴴ k hk_n]
        _ ≤ ‖Aᴴ - Mᴴ‖ ^ 2 := frobenius_norm_sq_one_sub_topLeftSingularCols_mul_le Aᴴ k hk_n hMH_rk
        _ = ‖A - M‖ ^ 2 := by rw [← Matrix.conjTranspose_sub, Matrix.frobenius_norm_conjTranspose]
    let QProd := Matrix (Fin k) κ 𝕜 × Matrix (Fin (Fintype.card n - k)) κ 𝕜
    set μ₁ := stdGaussianFieldMatrix 𝕜 (Fin k) κ
    set μ₂ := stdGaussianFieldMatrix 𝕜 (Fin (Fintype.card n - k)) κ
    let φ : Matrix n κ 𝕜 → QProd := fun Ω ↦ (V₁ᴴ * Ω, V₂ᴴ * Ω)
    have hφ_mp : MeasurePreserving φ (stdGaussianFieldMatrix 𝕜 n κ) (μ₁.prod μ₂) :=
      ((measurePreserving_sumRows_stdGaussianFieldMatrix (𝕜 := 𝕜)
          (Fin k) (Fin (Fintype.card n - k)) κ).comp
        (measurePreserving_mul_left_stdGaussianFieldMatrix (n := κ) (U := Vᴴ)
          (by simpa using hV.1))).congr
        ((TauCeti.measurable_matrix_mul.comp (measurable_const.prodMk measurable_id)).prodMk
          (TauCeti.measurable_matrix_mul.comp (measurable_const.prodMk measurable_id)))
        (ae_of_all _ fun Ω ↦ by ext i j <;> simp [φ, V, conjTranspose_fromCols, Matrix.mul_apply])
    let recon : QProd → Matrix n κ 𝕜 := fun q ↦ V₁ * q.1 + V₂ * q.2
    have hrecon_meas : Measurable recon := by
      have hm1 := TauCeti.measurable_matrix_mul.comp
        ((measurable_const : Measurable fun _ : QProd ↦ V₁).prodMk measurable_fst)
      have hm2 := TauCeti.measurable_matrix_mul.comp
        ((measurable_const : Measurable fun _ : QProd ↦ V₂).prodMk measurable_snd)
      exact Measurable.of_eval_matrix _ fun i j ↦
        ((Matrix.measurable_apply (i := i) (j := j)).comp hm1).add
          ((Matrix.measurable_apply (i := i) (j := j)).comp hm2)
    have hrecon_φ : ∀ Ω : Matrix n κ 𝕜, recon (φ Ω) = Ω := fun Ω ↦ by
      simp only [recon, φ, ← Matrix.mul_assoc, ← Matrix.add_mul, hVsum, Matrix.one_mul]
    set opPinv : Matrix (Fin k) κ 𝕜 → ℝ := fun Ω₁ ↦
      (open scoped Matrix.Norms.L2Operator in ‖Ω₁.pinv‖)
    have hop_nn : ∀ Ω₁ : Matrix (Fin k) κ 𝕜, 0 ≤ opPinv Ω₁ := fun Ω₁ ↦ by
      rw [show opPinv Ω₁ = _ from open scoped Matrix.Norms.L2Operator in
        Matrix.l2_opNorm_def Ω₁.pinv]; exact norm_nonneg _
    have hop_meas : Measurable opPinv :=
      (open scoped Matrix.Norms.L2Operator in measurable_l2_opNorm_field (𝕜 := 𝕜)).comp
        (measurable_matrix_pinv_field (𝕜 := 𝕜))
    have hcard_k : Fintype.card κ = Fintype.card (Fin k) + p := (by rwa [Fintype.card_fin])
    have hk_card : 1 ≤ Fintype.card (Fin k) := (by rwa [Fintype.card_fin])
    have hop_int := integrable_l2OpNorm_pinv_sq_stdGaussianFieldMatrix (𝕜 := 𝕜) hk_card hcard_k hp
    have hfrob_int := integrable_frobenius_norm_pinv_sq_stdGaussianFieldMatrix (𝕜 := 𝕜) hcard_k hp
    set Mmin := min ((Real.exp 1) ^ 2 * ((k : ℝ) + p) / ((p : ℝ) ^ 2 - 1)) ((k : ℝ) / ((p : ℝ) - 1))
    have hop_int_le : ∫ Ω₁, opPinv Ω₁ ^ 2 ∂μ₁ ≤ Mmin := le_min
      (by simpa [Fintype.card_fin] using
        integral_l2OpNorm_pinv_sq_stdGaussianFieldMatrix_le (𝕜 := 𝕜) hk_card hcard_k hp)
      ((integral_mono hop_int hfrob_int fun Ω₁ ↦
        pow_le_pow_left₀ (hop_nn Ω₁) (l2OpNorm_le_frobenius_field Ω₁.pinv) 2).trans
        (by simpa [Fintype.card_fin] using
          integral_frobenius_norm_pinv_sq_stdGaussianFieldMatrix_le (𝕜 := 𝕜) hcard_k hp))
    have hae_pos₁ : ∀ᵐ Ω₁ ∂μ₁, (Ω₁ * Ω₁ᴴ).PosDef :=
      ae_posDef_mul_conjTranspose_stdGaussianFieldMatrix (𝕜 := 𝕜) (k := Fin k) (n := κ)
        (by rw [Fintype.card_fin, hκ]; omega)
    let W₁ : Matrix (Fin k) κ 𝕜 → Matrix κ κ 𝕜 :=
      fun Ω₁ ↦ ((opPinv Ω₁ : ℝ) : 𝕜) • ((1 : Matrix κ κ 𝕜) - Ω₁.pinv * Ω₁)
    have hW₁_m : Measurable W₁ := by
      have hProw := TauCeti.measurable_matrix_mul.comp
        ((measurable_matrix_pinv_field (𝕜 := 𝕜) (m := Fin k) (n := κ)).prodMk measurable_id)
      exact Measurable.of_eval_matrix _ fun i j ↦
        (RCLike.continuous_ofReal.measurable.comp hop_meas).mul
          (measurable_const.sub ((Matrix.measurable_apply (i := i) (j := j)).comp hProw))
    have hW₁_ae : (fun Ω₁ ↦ ‖W₁ Ω₁‖ ^ 2) =ᵐ[μ₁] fun Ω₁ ↦ (p : ℝ) * opPinv Ω₁ ^ 2 := by
      filter_upwards [hae_pos₁] with Ω₁ hPos
      rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (hop_nn Ω₁), mul_pow,
        frobenius_norm_sq_one_sub_pinv_mul hκ hPos, mul_comm]
    obtain ⟨hf_meas, hf2_int, hf2_eq⟩ :=
      prod_sketch_sq_integral S₂ hW₁_m ((hop_int.const_mul (p : ℝ)).congr hW₁_ae.symm)
    obtain ⟨hg_meas, hg2_int, hg2_eq⟩ := prod_sketch_sq_integral S₂
      (measurable_matrix_pinv_field (𝕜 := 𝕜) (m := Fin k) (n := κ)) hfrob_int
    have hf2_le : ∫ q, ‖S₂ * q.2 * W₁ q.1‖ ^ 2 ∂(μ₁.prod μ₂) ≤ ((p : ℝ) * Mmin) * ‖S₂‖ ^ 2 := by
      rw [hf2_eq, integral_congr_ae hW₁_ae, integral_const_mul,
        show ((p : ℝ) * Mmin) * ‖S₂‖ ^ 2 = ‖S₂‖ ^ 2 * ((p : ℝ) * Mmin) by ring]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hop_int_le (Nat.cast_nonneg p)) (sq_nonneg _)
    have hg2_le : ∫ q, ‖S₂ * q.2 * q.1.pinv‖ ^ 2 ∂(μ₁.prod μ₂) ≤
        ((k : ℝ) / ((p : ℝ) - 1)) * ‖S₂‖ ^ 2 := by
      rw [hg2_eq, mul_comm]
      exact mul_le_mul_of_nonneg_right (by simpa [Fintype.card_fin] using
        integral_frobenius_norm_pinv_sq_stdGaussianFieldMatrix_le (𝕜 := 𝕜) hcard_k hp) (sq_nonneg _)
    obtain ⟨hfg_int, hfg_le⟩ := l2_add_sq_bound hf_meas hg_meas hf2_int hg2_int
    have hae_pw : ∀ᵐ q ∂(μ₁.prod μ₂),
        (ψ ∘ recon) q ≤ (‖S₂ * q.2 * W₁ q.1‖ + ‖S₂ * q.2 * q.1.pinv‖) ^ 2 + ‖S₂‖ ^ 2 := by
      filter_upwards [(measurePreserving_fst (μ := μ₁) (ν := μ₂)).quasiMeasurePreserving.ae
        hae_pos₁] with ⟨Ω₁, Ω₂⟩ hPos
      dsimp only [Function.comp_apply, recon, ψ] at hPos ⊢
      set Ω' := V₁ * Ω₁ + V₂ * Ω₂; set Q' := topLeftSingularCols (A * Ω') k hk
      set P' : Matrix m m 𝕜 := 1 - Q' * Q'ᴴ; set P_row : Matrix κ κ 𝕜 := Ω₁.pinv * Ω₁
      have hsplit : ‖P' * A‖ ^ 2 ≤ ‖P' * S₁‖ ^ 2 + ‖S₂‖ ^ 2 := by
        rw [show P' * A = (P' * S₁) * V₁ᴴ + (P' * S₂) * V₂ᴴ by
          rw [← Matrix.mul_one A, ← hVsum]; simp only [S₁, S₂, Matrix.mul_add, Matrix.mul_assoc],
          frobenius_norm_sq_right_split hV]
        exact add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _)
          (frobenius_norm_one_sub_topLeftSingularCols_mul_le_norm (A * Ω') S₂ k hk) 2)
      have hAΩ' : A * Ω' = S₁ * Ω₁ + S₂ * Ω₂ := by
        simp [Ω', S₁, S₂, Matrix.mul_add, Matrix.mul_assoc]
      have hcomp_rk : ((A * Ω') * P_row).rank ≤ k := by
        rw [show (A * Ω') * P_row = ((A * Ω') * Ω₁.pinv) * Ω₁ by simp [P_row, Matrix.mul_assoc]]
        exact (Matrix.rank_mul_le_right _ Ω₁).trans
          (Ω₁.rank_le_card_height.trans_eq (Fintype.card_fin k))
      have hPAΩ'_le : ‖P' * (A * Ω')‖ ≤ ‖S₂ * Ω₂ * (1 - P_row)‖ := by
        have hsq := frobenius_norm_sq_one_sub_topLeftSingularCols_mul_le (A * Ω') k hk hcomp_rk
        have hres : A * Ω' - (A * Ω') * P_row = S₂ * Ω₂ * (1 - P_row) := by
          calc A * Ω' - (A * Ω') * P_row = (A * Ω') * (1 - P_row) := by
                rw [Matrix.mul_sub, Matrix.mul_one]
            _ = S₂ * Ω₂ * (1 - P_row) := by
                rw [hAΩ', Matrix.add_mul, Matrix.mul_assoc S₁, show Ω₁ * (1 - P_row) = 0 by
                  simp [P_row, Matrix.mul_sub, ← Matrix.mul_assoc, Matrix.mul_pinv_mul_self],
                  Matrix.mul_zero, zero_add]
        rw [hres] at hsq; exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
      have hW₁_norm : ‖S₂ * Ω₂ * W₁ Ω₁‖ = ‖S₂ * Ω₂ * (1 - P_row)‖ * opPinv Ω₁ := by
        dsimp [W₁, P_row]; rw [Matrix.mul_smul, norm_smul, RCLike.norm_ofReal,
          abs_of_nonneg (hop_nn Ω₁), mul_comm]
      have hPS₁_le : ‖P' * S₁‖ ≤ ‖S₂ * Ω₂ * W₁ Ω₁‖ + ‖S₂ * Ω₂ * Ω₁.pinv‖ := by
        have hPS₁ : P' * S₁ = (P' * (A * Ω')) * Ω₁.pinv - P' * (S₂ * Ω₂ * Ω₁.pinv) := by
          have : S₁ = (A * Ω') * Ω₁.pinv - S₂ * Ω₂ * Ω₁.pinv := by
            rw [hAΩ', Matrix.add_mul, Matrix.mul_assoc S₁,
              (pinv_props_of_posDef_mul_conjTranspose hPos).2.2.1, Matrix.mul_one,
              add_sub_cancel_right]
          rw [this, Matrix.mul_sub, ← Matrix.mul_assoc P' (A * Ω') Ω₁.pinv]
        rw [hW₁_norm]; exact (hPS₁ ▸ norm_sub_le _ _).trans <| (add_le_add
          (frobenius_mul_le_frobenius_mul_l2OpNorm _ _)
          (frobenius_norm_one_sub_topLeftSingularCols_mul_le_norm (A * Ω') _ k hk)).trans
          (add_le_add (mul_le_mul_of_nonneg_right hPAΩ'_le (hop_nn Ω₁)) le_rfl)
      exact hsplit.trans (add_le_add (pow_le_pow_left₀ (norm_nonneg _) hPS₁_le 2) le_rfl)
    have hmaj_int : Integrable
        (fun q : QProd ↦ (‖S₂ * q.2 * W₁ q.1‖ + ‖S₂ * q.2 * q.1.pinv‖) ^ 2 + ‖S₂‖ ^ 2)
        (μ₁.prod μ₂) := hfg_int.add (integrable_const _)
    have hψ_prod_int : Integrable (ψ ∘ recon) (μ₁.prod μ₂) :=
      hmaj_int.mono' (hψ_meas.comp hrecon_meas).aestronglyMeasurable (hae_pw.mono fun q hq ↦ by
        have hnn : 0 ≤ (ψ ∘ recon) q := sq_nonneg _; rw [Real.norm_of_nonneg hnn]; exact hq)
    refine ⟨((integrable_map_measure (hψ_meas.comp hrecon_meas).aestronglyMeasurable
      hφ_mp.measurable.aemeasurable).mp (hφ_mp.map_eq.symm ▸ hψ_prod_int)).congr
      (ae_of_all _ fun Ω ↦ congrArg ψ (hrecon_φ Ω)), ?_⟩
    rw [show ∫ Ω, ψ Ω ∂(stdGaussianFieldMatrix 𝕜 n κ) = ∫ q, (ψ ∘ recon) q ∂(μ₁.prod μ₂) by
      rw [← hφ_mp.map_eq, integral_map hφ_mp.measurable.aemeasurable
        (hψ_meas.comp hrecon_meas).aestronglyMeasurable]
      exact integral_congr_ae (ae_of_all _ fun Ω ↦ (congrArg ψ (hrecon_φ Ω)).symm)]
    refine (integral_mono_ae hψ_prod_int hmaj_int hae_pw).trans ?_
    rw [integral_add hfg_int (integrable_const _), integral_const,
      show (μ₁.prod μ₂).real Set.univ = 1 by simp, one_smul]
    have hpR : (2 : ℝ) ≤ p := Nat.cast_le.mpr hp
    have hMmin_nn : 0 ≤ Mmin := le_min (div_nonneg (by positivity) (by nlinarith))
      (div_nonneg (Nat.cast_nonneg k) (by linarith))
    have hsf := (Real.sqrt_le_sqrt hf2_le).trans_eq (by
      rw [Real.sqrt_mul (mul_nonneg (Nat.cast_nonneg p) hMmin_nn), Real.sqrt_sq (norm_nonneg _)])
    have hsg := (Real.sqrt_le_sqrt hg2_le).trans_eq (by
      rw [Real.sqrt_mul (div_nonneg (Nat.cast_nonneg k) (by linarith)),
        Real.sqrt_sq (norm_nonneg _)])
    have hsq := pow_le_pow_left₀ (by positivity) (add_le_add hsf hsg) 2
    rw [← add_mul, mul_pow] at hsq
    refine (add_le_add hfg_le le_rfl).trans ((?_ : _ ≤ gaussianRangeAlphaSq k p * ‖S₂‖ ^ 2).trans
      (mul_le_mul_of_nonneg_left hS₂_le (gaussianRangeAlphaSq_pos k p).le))
    rw [gaussianRangeAlphaSq_def]; dsimp [Mmin] at hsq; nlinarith

theorem integrable_frobenius_norm_sq_one_sub_topLeftSingularCols_mul_stdGaussianFieldMatrix
    (A : Matrix m n 𝕜) {k p : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card m) (hp : 2 ≤ p)
    (hκ : Fintype.card κ = k + p) :
    Integrable (fun Ω : Matrix n κ 𝕜 ↦
      ‖(1 - topLeftSingularCols (A * Ω) k hk * (topLeftSingularCols (A * Ω) k hk)ᴴ) * A‖ ^ 2)
      (stdGaussianFieldMatrix 𝕜 n κ) :=
  (integrable_and_integral_rangeResidualSq_le A hk1 hk hp hκ (M := 0) (by simp)).1
theorem integral_frobenius_norm_sq_one_sub_topLeftSingularCols_mul_le
    (A : Matrix m n 𝕜) {k p : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card m) (hp : 2 ≤ p)
    (hκ : Fintype.card κ = k + p) {M : Matrix m n 𝕜} (hM : M.rank ≤ k) :
    ∫ Ω : Matrix n κ 𝕜,
      ‖(1 - topLeftSingularCols (A * Ω) k hk * (topLeftSingularCols (A * Ω) k hk)ᴴ) * A‖ ^ 2
      ∂(stdGaussianFieldMatrix 𝕜 n κ) ≤ gaussianRangeAlphaSq k p * ‖A - M‖ ^ 2 :=
  (integrable_and_integral_rangeResidualSq_le A hk1 hk hp hκ hM).2
theorem integral_frobenius_norm_sq_one_sub_topLeftSingularCols_mul_le_bestRankApproxErrSq
    (A : Matrix m n 𝕜) {k p : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card m) (hp : 2 ≤ p)
    (hκ : Fintype.card κ = k + p) :
    ∫ Ω : Matrix n κ 𝕜,
      ‖(1 - topLeftSingularCols (A * Ω) k hk * (topLeftSingularCols (A * Ω) k hk)ᴴ) * A‖ ^ 2
      ∂(stdGaussianFieldMatrix 𝕜 n κ) ≤ gaussianRangeAlphaSq k p * bestRankApproxErrSq A k := by
  have hα_pos := gaussianRangeAlphaSq_pos k p
  rw [← div_le_iff₀' hα_pos, le_bestRankApproxErrSq_iff]; intro M hM; rw [div_le_iff₀' hα_pos]
  exact integral_frobenius_norm_sq_one_sub_topLeftSingularCols_mul_le A hk1 hk hp hκ hM

theorem integrable_frobenius_norm_complLeftSingularCols_conjTranspose_mul_sq_stdGaussianFieldMatrix
    (A : Matrix m n 𝕜) {k p : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card m) (hp : 2 ≤ p)
    (hκ : Fintype.card κ = k + p) :
    Integrable (fun Ω : Matrix n κ 𝕜 ↦ ‖(complLeftSingularCols (A * Ω) k hk)ᴴ * A‖ ^ 2)
      (stdGaussianFieldMatrix 𝕜 n κ) := by
  simp_rw [frobenius_norm_complLeftSingularCols_conjTranspose_mul_any]
  exact integrable_frobenius_norm_sq_one_sub_topLeftSingularCols_mul_stdGaussianFieldMatrix
    A hk1 hk hp hκ
theorem integral_frobenius_norm_complLeftSingularCols_conjTranspose_mul_sq_le
    (A : Matrix m n 𝕜) {k p : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card m) (hp : 2 ≤ p)
    (hκ : Fintype.card κ = k + p) {M : Matrix m n 𝕜} (hM : M.rank ≤ k) :
    ∫ Ω : Matrix n κ 𝕜, ‖(complLeftSingularCols (A * Ω) k hk)ᴴ * A‖ ^ 2
      ∂(stdGaussianFieldMatrix 𝕜 n κ) ≤ gaussianRangeAlphaSq k p * ‖A - M‖ ^ 2 := by
  simp_rw [frobenius_norm_complLeftSingularCols_conjTranspose_mul_any]
  exact integral_frobenius_norm_sq_one_sub_topLeftSingularCols_mul_le A hk1 hk hp hκ hM
theorem integral_frobenius_norm_complLeftSingularCols_conjTranspose_mul_sq_le_bestRankApproxErrSq
    (A : Matrix m n 𝕜) {k p : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card m) (hp : 2 ≤ p)
    (hκ : Fintype.card κ = k + p) :
    ∫ Ω : Matrix n κ 𝕜, ‖(complLeftSingularCols (A * Ω) k hk)ᴴ * A‖ ^ 2
      ∂(stdGaussianFieldMatrix 𝕜 n κ) ≤ gaussianRangeAlphaSq k p * bestRankApproxErrSq A k := by
  simp_rw [frobenius_norm_complLeftSingularCols_conjTranspose_mul_any]
  exact integral_frobenius_norm_sq_one_sub_topLeftSingularCols_mul_le_bestRankApproxErrSq
    A hk1 hk hp hκ

theorem integrable_frobenius_norm_sq_one_sub_topLeftSingularCols_mul_fin
    (A : Matrix m n 𝕜) {k p : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card m) (hp : 2 ≤ p) :
    Integrable (fun Ω : Matrix n (Fin (k + p)) 𝕜 ↦
      ‖(1 - topLeftSingularCols (A * Ω) k hk * (topLeftSingularCols (A * Ω) k hk)ᴴ) * A‖ ^ 2)
      (stdGaussianFieldMatrix 𝕜 n (Fin (k + p))) :=
  integrable_frobenius_norm_sq_one_sub_topLeftSingularCols_mul_stdGaussianFieldMatrix
    A hk1 hk hp (Fintype.card_fin (k + p))
theorem integral_frobenius_norm_sq_one_sub_topLeftSingularCols_mul_fin_le
    (A : Matrix m n 𝕜) {k p : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card m) (hp : 2 ≤ p)
    {M : Matrix m n 𝕜} (hM : M.rank ≤ k) :
    ∫ Ω : Matrix n (Fin (k + p)) 𝕜,
      ‖(1 - topLeftSingularCols (A * Ω) k hk * (topLeftSingularCols (A * Ω) k hk)ᴴ) * A‖ ^ 2
      ∂(stdGaussianFieldMatrix 𝕜 n (Fin (k + p))) ≤ gaussianRangeAlphaSq k p * ‖A - M‖ ^ 2 :=
  integral_frobenius_norm_sq_one_sub_topLeftSingularCols_mul_le
    A hk1 hk hp (Fintype.card_fin (k + p)) hM
theorem integral_frobenius_norm_sq_one_sub_topLeftSingularCols_mul_fin_le_bestRankApproxErrSq
    (A : Matrix m n 𝕜) {k p : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card m) (hp : 2 ≤ p) :
    ∫ Ω : Matrix n (Fin (k + p)) 𝕜,
      ‖(1 - topLeftSingularCols (A * Ω) k hk * (topLeftSingularCols (A * Ω) k hk)ᴴ) * A‖ ^ 2
      ∂(stdGaussianFieldMatrix 𝕜 n (Fin (k + p))) ≤
      gaussianRangeAlphaSq k p * bestRankApproxErrSq A k :=
  integral_frobenius_norm_sq_one_sub_topLeftSingularCols_mul_le_bestRankApproxErrSq
    A hk1 hk hp (Fintype.card_fin (k + p))

end GaussianRangeEstimate
end Papers.arxiv_2610_04574
