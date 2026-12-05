module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cornelius Brand, Radu Curticapean, Petteri
   Kaski, Baitian Li, Ian Orzel, Tim Seppelt, Jiaheng Wang, "Beyond Bilinear Complexity: What
   Works and What Breaks with Many Modes?", arXiv:2602.11975, https://arxiv.org/abs/2602.11975.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_11975.FourCliqueEntropy
import Papers.arxiv_2602_11975.LogBounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Full `R_{(3)}^{full}` Entropy Bound and Corollary C.8 (`cor:mu-equals-marginal`)

This module completes the 4-mode fixed-marginal Laser Method entropy analysis (Appendix C.3 of
arXiv:2602.11975):
- `lem_FR3_full_ge_marginal` proves `3 H(P^*) - 2 H(Q) ≥ H(P_1)` on all of `γ ∈ [0, 1/4]` for the
  true maximal rank-1 equivalence relation `R_{(3)}^{full}` (which includes the size-3 class
  `{(0,2,0,0), (0,1,1,0), (0,0,2,0)}`), using 2-point Gibbs duality with `t = (1 - 4γ)^2` and
  piecewise affine tangent lower bounds.
- `lem_FR3_ge_marginal` deduces Lemma C.7 for the paper's subrelation `R_{(3)}`.
- `cor_mu_equals_marginal` classifies every rank-1 relation in `ℛ_{Φ_4}` up to coordinate
  permutation and establishes Corollary C.8 (`μ(γ) = H(1/2 + γ, 1/2 - 2γ, γ)`) for all
  `γ ∈ [0, 1/4]`.
-/

namespace Papers.arxiv_2602_11975

open scoped Matrix

public section

/-! ### Section 1: Elementary piecewise-affine proof of `D_simp_ln(γ) ≥ 0` on `[0, 1/4]` -/

private lemma D_simp_ln_nonneg_on_Icc {γ gL gR g0 la0 lb0 lg0 l5 l1 : ℝ}
    (hgL : gL ≤ γ) (hgR : γ ≤ gR) (hL0 : 0 ≤ gL) (hR4 : gR ≤ 1 / 4)
    (hg0_pos : 0 < g0) (hg0_lt : g0 < 1 / 4)
    (hla0 : la0 ≤ Real.log (1 / 2 + g0))
    (hlb0 : lb0 ≤ Real.log (1 / 2 - 2 * g0))
    (hlg0 : lg0 ≤ Real.log g0)
    (hl5 : Real.log (5 - 16 * gL) ≤ l5)
    (hl1 : l1 ≤ Real.log (1 - 2 * gR))
    (hvL : 0 ≤ (1 / 2 + gL) * la0 + 3 * (1 / 2 - 2 * gL) * lb0 + gL * lg0 - 4 * (gL - g0) +
      (4 * (1 / 2 - 2 * gL) + 8 * gL) * (0.6931471803 : ℝ) +
      6 * (1 / 2 - 2 * gL) * (1.098612 : ℝ) -
      4 * (1 / 2 - 2 * gL) * l5 + 4 * gL * l1)
    (hvR : 0 ≤ (1 / 2 + gR) * la0 + 3 * (1 / 2 - 2 * gR) * lb0 + gR * lg0 - 4 * (gR - g0) +
      (4 * (1 / 2 - 2 * gR) + 8 * gR) * (0.6931471803 : ℝ) +
      6 * (1 / 2 - 2 * gR) * (1.098612 : ℝ) -
      4 * (1 / 2 - 2 * gR) * l5 + 4 * gR * l1) :
    0 ≤ (1 / 2 + γ) * Real.log (1 / 2 + γ) + 3 * (1 / 2 - 2 * γ) * Real.log (1 / 2 - 2 * γ) +
      γ * Real.log γ + (4 * (1 / 2 - 2 * γ) + 8 * γ) * Real.log 2 +
      6 * (1 / 2 - 2 * γ) * Real.log 3 - 4 * (1 / 2 - 2 * γ) * Real.log (5 - 16 * γ) +
      4 * γ * Real.log (1 - 2 * γ) := by
  have hxlog : ∀ (x c : ℝ), 0 ≤ x → 0 < c → x * Real.log c + (x - c) ≤ x * Real.log x := by
    intro x c hx hc
    by_cases h0 : x = 0
    · simp only [h0, zero_mul, zero_sub]; linarith
    · have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm h0)
      have h1 := Real.log_le_sub_one_of_pos (div_pos hc hxpos)
      rw [Real.log_div hc.ne' hxpos.ne'] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 hxpos.le
      have h3 : x * (c / x - 1) = c - x := by field_simp [hxpos.ne']
      linarith
  have ha_nn : 0 ≤ 1 / 2 + γ := by linarith
  have hb_nn : 0 ≤ 1 / 2 - 2 * γ := by linarith
  have hg_nn : 0 ≤ γ := by linarith
  have ha0_pos : 0 < 1 / 2 + g0 := by linarith
  have hb0_pos : 0 < 1 / 2 - 2 * g0 := by linarith
  have hta := hxlog (1 / 2 + γ) (1 / 2 + g0) ha_nn ha0_pos
  have htb := hxlog (1 / 2 - 2 * γ) (1 / 2 - 2 * g0) hb_nn hb0_pos
  have htg := hxlog γ g0 hg_nn hg0_pos
  have hlog2 : (0.6931471803 : ℝ) ≤ Real.log 2 := Real.log_two_gt_d9.le
  have hlog3 : (1.098612 : ℝ) ≤ Real.log 3 := by
    refine log_ge_of_shift7 (r := 3) 1 (by norm_num) (by norm_num) ?_
    norm_num
  have h5_le : Real.log (5 - 16 * γ) ≤ l5 :=
    (Real.log_le_log (by linarith) (by linarith)).trans hl5
  have h1_ge : l1 ≤ Real.log (1 - 2 * γ) :=
    hl1.trans (Real.log_le_log (by linarith) (by linarith))
  have ha_bd : (1 / 2 + γ) * la0 ≤ (1 / 2 + γ) * Real.log (1 / 2 + g0) :=
    mul_le_mul_of_nonneg_left hla0 ha_nn
  have hb_bd : (1 / 2 - 2 * γ) * lb0 ≤ (1 / 2 - 2 * γ) * Real.log (1 / 2 - 2 * g0) :=
    mul_le_mul_of_nonneg_left hlb0 hb_nn
  have hg_bd : γ * lg0 ≤ γ * Real.log g0 := mul_le_mul_of_nonneg_left hlg0 hg_nn
  have h2_bd : (4 * (1 / 2 - 2 * γ) + 8 * γ) * (0.6931471803 : ℝ) ≤
      (4 * (1 / 2 - 2 * γ) + 8 * γ) * Real.log 2 :=
    mul_le_mul_of_nonneg_left hlog2 (by linarith)
  have h3_bd : 6 * (1 / 2 - 2 * γ) * (1.098612 : ℝ) ≤ 6 * (1 / 2 - 2 * γ) * Real.log 3 :=
    mul_le_mul_of_nonneg_left hlog3 (by linarith)
  have h5_bd : (1 / 2 - 2 * γ) * Real.log (5 - 16 * γ) ≤ (1 / 2 - 2 * γ) * l5 :=
    mul_le_mul_of_nonneg_left h5_le hb_nn
  have h1_bd : γ * l1 ≤ γ * Real.log (1 - 2 * γ) :=
    mul_le_mul_of_nonneg_left h1_ge hg_nn
  have haff : 0 ≤ (1 / 2 + γ) * la0 + 3 * (1 / 2 - 2 * γ) * lb0 + γ * lg0 - 4 * (γ - g0) +
      (4 * (1 / 2 - 2 * γ) + 8 * γ) * (0.6931471803 : ℝ) +
      6 * (1 / 2 - 2 * γ) * (1.098612 : ℝ) -
      4 * (1 / 2 - 2 * γ) * l5 + 4 * γ * l1 := by
    by_cases heq : gL = gR
    · have : γ = gL := by linarith
      subst this; exact hvL
    · have hlen : 0 < gR - gL :=
        lt_of_le_of_ne (by linarith) (sub_ne_zero.mpr (Ne.symm heq)).symm
      have h1 : 0 ≤ (gR - γ) * ((1 / 2 + gL) * la0 + 3 * (1 / 2 - 2 * gL) * lb0 + gL * lg0 -
          4 * (gL - g0) + (4 * (1 / 2 - 2 * gL) + 8 * gL) * (0.6931471803 : ℝ) +
          6 * (1 / 2 - 2 * gL) * (1.098612 : ℝ) - 4 * (1 / 2 - 2 * gL) * l5 + 4 * gL * l1) :=
        mul_nonneg (by linarith) hvL
      have h2 : 0 ≤ (γ - gL) * ((1 / 2 + gR) * la0 + 3 * (1 / 2 - 2 * gR) * lb0 + gR * lg0 -
          4 * (gR - g0) + (4 * (1 / 2 - 2 * gR) + 8 * gR) * (0.6931471803 : ℝ) +
          6 * (1 / 2 - 2 * gR) * (1.098612 : ℝ) - 4 * (1 / 2 - 2 * gR) * l5 + 4 * gR * l1) :=
        mul_nonneg (by linarith) hvR
      have hcomb : (gR - gL) * ((1 / 2 + γ) * la0 + 3 * (1 / 2 - 2 * γ) * lb0 + γ * lg0 -
          4 * (γ - g0) + (4 * (1 / 2 - 2 * γ) + 8 * γ) * (0.6931471803 : ℝ) +
          6 * (1 / 2 - 2 * γ) * (1.098612 : ℝ) - 4 * (1 / 2 - 2 * γ) * l5 + 4 * γ * l1) =
          (gR - γ) * ((1 / 2 + gL) * la0 + 3 * (1 / 2 - 2 * gL) * lb0 + gL * lg0 -
            4 * (gL - g0) + (4 * (1 / 2 - 2 * gL) + 8 * gL) * (0.6931471803 : ℝ) +
            6 * (1 / 2 - 2 * gL) * (1.098612 : ℝ) - 4 * (1 / 2 - 2 * gL) * l5 + 4 * gL * l1) +
          (γ - gL) * ((1 / 2 + gR) * la0 + 3 * (1 / 2 - 2 * gR) * lb0 + gR * lg0 -
            4 * (gR - g0) + (4 * (1 / 2 - 2 * gR) + 8 * gR) * (0.6931471803 : ℝ) +
            6 * (1 / 2 - 2 * gR) * (1.098612 : ℝ) - 4 * (1 / 2 - 2 * gR) * l5 + 4 * gR * l1) := by
        ring
      have hprod_nn : 0 ≤ (gR - gL) * ((1 / 2 + γ) * la0 + 3 * (1 / 2 - 2 * γ) * lb0 +
          γ * lg0 - 4 * (γ - g0) + (4 * (1 / 2 - 2 * γ) + 8 * γ) * (0.6931471803 : ℝ) +
          6 * (1 / 2 - 2 * γ) * (1.098612 : ℝ) - 4 * (1 / 2 - 2 * γ) * l5 + 4 * γ * l1) := by
        linarith [h1, h2, hcomb]
      exact nonneg_of_mul_nonneg_right hprod_nn hlen
  have hsum_lin : (1 / 2 + γ - (1 / 2 + g0)) + 3 * (1 / 2 - 2 * γ - (1 / 2 - 2 * g0)) +
      (γ - g0) = -4 * (γ - g0) := by ring
  linarith [hta, htb, htg, ha_bd, hb_bd, hg_bd, h2_bd, h3_bd, h5_bd, h1_bd, haff, hsum_lin]

private lemma D_simp_ln_nonneg {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1 / 4) :
    0 ≤ (1 / 2 + γ) * Real.log (1 / 2 + γ) + 3 * (1 / 2 - 2 * γ) * Real.log (1 / 2 - 2 * γ) +
      γ * Real.log γ + (4 * (1 / 2 - 2 * γ) + 8 * γ) * Real.log 2 +
      6 * (1 / 2 - 2 * γ) * Real.log 3 - 4 * (1 / 2 - 2 * γ) * Real.log (5 - 16 * γ) +
      4 * γ * Real.log (1 - 2 * γ) := by
  by_cases h1 : γ ≤ 1 / 100
  · exact D_simp_ln_nonneg_on_Icc hγ0 h1 le_rfl (by norm_num) (g0 := 1 / 100)
      (by norm_num) (by norm_num)
      (log_ge_of_shift7 (-1) (by norm_num) (by norm_num) (by norm_num : (-0.674 : ℝ) ≤ _))
      (log_ge_of_shift7 (-2) (by norm_num) (by norm_num) (by norm_num : (-0.734 : ℝ) ≤ _))
      (log_ge_of_shift7 (-7) (by norm_num) (by norm_num) (by norm_num : (-4.606 : ℝ) ≤ _))
      (log_le_of_shift7 2 (by norm_num) (by norm_num) (by norm_num : _ ≤ (1.610 : ℝ)))
      (log_ge_of_shift7 (-1) (by norm_num) (by norm_num) (by norm_num : (-0.021 : ℝ) ≤ _))
      (by norm_num) (by norm_num)
  by_cases h2 : γ ≤ 1 / 50
  · exact D_simp_ln_nonneg_on_Icc (le_of_not_ge h1) h2 (by norm_num) (by norm_num) (g0 := 1 / 50)
      (by norm_num) (by norm_num)
      (log_ge_of_shift7 (-1) (by norm_num) (by norm_num) (by norm_num : (-0.654 : ℝ) ≤ _))
      (log_ge_of_shift7 (-2) (by norm_num) (by norm_num) (by norm_num : (-0.777 : ℝ) ≤ _))
      (log_ge_of_shift7 (-6) (by norm_num) (by norm_num) (by norm_num : (-3.913 : ℝ) ≤ _))
      (log_le_of_shift7 2 (by norm_num) (by norm_num) (by norm_num : _ ≤ (1.577 : ℝ)))
      (log_ge_of_shift7 (-1) (by norm_num) (by norm_num) (by norm_num : (-0.041 : ℝ) ≤ _))
      (by norm_num) (by norm_num)
  by_cases h3 : γ ≤ 7 / 200
  · exact D_simp_ln_nonneg_on_Icc (le_of_not_ge h2) h3 (by norm_num) (by norm_num) (g0 := 7 / 200)
      (by norm_num) (by norm_num)
      (log_ge_of_shift7 (-1) (by norm_num) (by norm_num) (by norm_num : (-0.626 : ℝ) ≤ _))
      (log_ge_of_shift7 (-2) (by norm_num) (by norm_num) (by norm_num : (-0.844 : ℝ) ≤ _))
      (log_ge_of_shift7 (-5) (by norm_num) (by norm_num) (by norm_num : (-3.353 : ℝ) ≤ _))
      (log_le_of_shift7 2 (by norm_num) (by norm_num) (by norm_num : _ ≤ (1.544 : ℝ)))
      (log_ge_of_shift7 (-1) (by norm_num) (by norm_num) (by norm_num : (-0.073 : ℝ) ≤ _))
      (by norm_num) (by norm_num)
  by_cases h4 : γ ≤ 11 / 200
  · exact D_simp_ln_nonneg_on_Icc (le_of_not_ge h3) h4 (by norm_num) (by norm_num) (g0 := 11 / 200)
      (by norm_num) (by norm_num)
      (log_ge_of_shift7 (-1) (by norm_num) (by norm_num) (by norm_num : (-0.589 : ℝ) ≤ _))
      (log_ge_of_shift7 (-2) (by norm_num) (by norm_num) (by norm_num : (-0.942 : ℝ) ≤ _))
      (log_ge_of_shift7 (-5) (by norm_num) (by norm_num) (by norm_num : (-2.901 : ℝ) ≤ _))
      (log_le_of_shift7 2 (by norm_num) (by norm_num) (by norm_num : _ ≤ (1.491 : ℝ)))
      (log_ge_of_shift7 (-1) (by norm_num) (by norm_num) (by norm_num : (-0.117 : ℝ) ≤ _))
      (by norm_num) (by norm_num)
  by_cases h5 : γ ≤ 2 / 25
  · exact D_simp_ln_nonneg_on_Icc (le_of_not_ge h4) h5 (by norm_num) (by norm_num) (g0 := 2 / 25)
      (by norm_num) (by norm_num)
      (log_ge_of_shift7 (-1) (by norm_num) (by norm_num) (by norm_num : (-0.545 : ℝ) ≤ _))
      (log_ge_of_shift7 (-2) (by norm_num) (by norm_num) (by norm_num : (-1.079 : ℝ) ≤ _))
      (log_ge_of_shift7 (-4) (by norm_num) (by norm_num) (by norm_num : (-2.526 : ℝ) ≤ _))
      (log_le_of_shift7 2 (by norm_num) (by norm_num) (by norm_num : _ ≤ (1.416 : ℝ)))
      (log_ge_of_shift7 (-1) (by norm_num) (by norm_num) (by norm_num : (-0.175 : ℝ) ≤ _))
      (by norm_num) (by norm_num)
  by_cases h6 : γ ≤ 11 / 100
  · exact D_simp_ln_nonneg_on_Icc (le_of_not_ge h5) h6 (by norm_num) (by norm_num) (g0 := 11 / 100)
      (by norm_num) (by norm_num)
      (log_ge_of_shift7 (-1) (by norm_num) (by norm_num) (by norm_num : (-0.495 : ℝ) ≤ _))
      (log_ge_of_shift7 (-2) (by norm_num) (by norm_num) (by norm_num : (-1.273 : ℝ) ≤ _))
      (log_ge_of_shift7 (-4) (by norm_num) (by norm_num) (by norm_num : (-2.208 : ℝ) ≤ _))
      (log_le_of_shift7 1 (by norm_num) (by norm_num) (by norm_num : _ ≤ (1.314 : ℝ)))
      (log_ge_of_shift7 (-1) (by norm_num) (by norm_num) (by norm_num : (-0.249 : ℝ) ≤ _))
      (by norm_num) (by norm_num)
  by_cases h7 : γ ≤ 3 / 20
  · exact D_simp_ln_nonneg_on_Icc (le_of_not_ge h6) h7 (by norm_num) (by norm_num) (g0 := 3 / 20)
      (by norm_num) (by norm_num)
      (log_ge_of_shift7 (-1) (by norm_num) (by norm_num) (by norm_num : (-0.431 : ℝ) ≤ _))
      (log_ge_of_shift7 (-3) (by norm_num) (by norm_num) (by norm_num : (-1.610 : ℝ) ≤ _))
      (log_ge_of_shift7 (-3) (by norm_num) (by norm_num) (by norm_num : (-1.898 : ℝ) ≤ _))
      (log_le_of_shift7 1 (by norm_num) (by norm_num) (by norm_num : _ ≤ (1.176 : ℝ)))
      (log_ge_of_shift7 (-1) (by norm_num) (by norm_num) (by norm_num : (-0.357 : ℝ) ≤ _))
      (by norm_num) (by norm_num)
  by_cases h8 : γ ≤ 19 / 100
  · exact D_simp_ln_nonneg_on_Icc (le_of_not_ge h7) h8 (by norm_num) (by norm_num) (g0 := 9 / 50)
      (by norm_num) (by norm_num)
      (log_ge_of_shift7 (-1) (by norm_num) (by norm_num) (by norm_num : (-0.386 : ℝ) ≤ _))
      (log_ge_of_shift7 (-3) (by norm_num) (by norm_num) (by norm_num : (-1.967 : ℝ) ≤ _))
      (log_ge_of_shift7 (-3) (by norm_num) (by norm_num) (by norm_num : (-1.715 : ℝ) ≤ _))
      (log_le_of_shift7 1 (by norm_num) (by norm_num) (by norm_num : _ ≤ (0.956 : ℝ)))
      (log_ge_of_shift7 (-1) (by norm_num) (by norm_num) (by norm_num : (-0.479 : ℝ) ≤ _))
      (by norm_num) (by norm_num)
  by_cases h9 : γ ≤ 11 / 50
  · exact D_simp_ln_nonneg_on_Icc (le_of_not_ge h8) h9 (by norm_num) (by norm_num) (g0 := 41 / 200)
      (by norm_num) (by norm_num)
      (log_ge_of_shift7 (-1) (by norm_num) (by norm_num) (by norm_num : (-0.350 : ℝ) ≤ _))
      (log_ge_of_shift7 (-4) (by norm_num) (by norm_num) (by norm_num : (-2.408 : ℝ) ≤ _))
      (log_ge_of_shift7 (-3) (by norm_num) (by norm_num) (by norm_num : (-1.585 : ℝ) ≤ _))
      (log_le_of_shift7 0 (by norm_num) (by norm_num) (by norm_num : _ ≤ (0.673 : ℝ)))
      (log_ge_of_shift7 (-1) (by norm_num) (by norm_num) (by norm_num : (-0.580 : ℝ) ≤ _))
      (by norm_num) (by norm_num)
  by_cases h10 : γ ≤ 6 / 25
  · exact D_simp_ln_nonneg_on_Icc (le_of_not_ge h9) h10 (by norm_num) (by norm_num) (g0 := 9 / 40)
      (by norm_num) (by norm_num)
      (log_ge_of_shift7 (-1) (by norm_num) (by norm_num) (by norm_num : (-0.322 : ℝ) ≤ _))
      (log_ge_of_shift7 (-5) (by norm_num) (by norm_num) (by norm_num : (-2.996 : ℝ) ≤ _))
      (log_ge_of_shift7 (-3) (by norm_num) (by norm_num) (by norm_num : (-1.492 : ℝ) ≤ _))
      (log_le_of_shift7 0 (by norm_num) (by norm_num) (by norm_num : _ ≤ (0.393 : ℝ)))
      (log_ge_of_shift7 (-1) (by norm_num) (by norm_num) (by norm_num : (-0.654 : ℝ) ≤ _))
      (by norm_num) (by norm_num)
  · exact D_simp_ln_nonneg_on_Icc (le_of_not_ge h10) hγ1 (by norm_num) le_rfl (g0 := 121 / 500)
      (by norm_num) (by norm_num)
      (log_ge_of_shift7 (-1) (by norm_num) (by norm_num) (by norm_num : (-0.299 : ℝ) ≤ _))
      (log_ge_of_shift7 (-6) (by norm_num) (by norm_num) (by norm_num : (-4.136 : ℝ) ≤ _))
      (log_ge_of_shift7 (-3) (by norm_num) (by norm_num) (by norm_num : (-1.419 : ℝ) ≤ _))
      (log_le_of_shift7 0 (by norm_num) (by norm_num) (by norm_num : _ ≤ (0.149 : ℝ)))
      (log_ge_of_shift7 (-1) (by norm_num) (by norm_num) (by norm_num : (-0.694 : ℝ) ≤ _))
      (by norm_num) (by norm_num)

/-! ### Section 2: Lemma C.7 (`R_{(3)}^{full}` and `R_{(3)}`) -/

/-- **Full Lemma C.7 (`lem:FR3-ge-marginal`)** for the true maximal rank-1 equivalence relation
`R_{(3)}^{full}` (`x_0 = y_0 ∧ x_3 = y_3 ∧ x_1 + x_2 = y_1 + y_2`, which includes the size-3
equivalence class `{(0,2,0,0), (0,1,1,0), (0,0,2,0)}`): for all `γ ∈ [0, 1/4]` and all feasible
`Q` supported on `R_{(3)}^{full}`, `3 H(P^*) - 2 H(Q) ≥ H(P_1)`. -/
theorem lem_FR3_full_ge_marginal {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1 / 4)
    {Q : cwOuterSupport 4 × cwOuterSupport 4 → ℝ} (hQ : IsProbDist Q)
    (hR3 : ∀ x y, Q (x, y) ≠ 0 →
      x.1 0 = y.1 0 ∧ x.1 3 = y.1 3 ∧ (x.1 1).1 + (x.1 2).1 = (y.1 1).1 + (y.1 2).1)
    (hm1 : ∀ j : Fin 4, ∀ b : Fin 3, (∑ p with p.1.1 j = b, Q p) = cw4MargDist γ b)
    (hm2 : ∀ j : Fin 4, ∀ b : Fin 3, (∑ p with p.2.1 j = b, Q p) = cw4MargDist γ b) :
    shannonEntropy (cw4MargDist γ) ≤
      3 * shannonEntropy (cw4MaxEntDist γ) - 2 * shannonEntropy Q := by
  let clsFin : cwOuterSupport 4 → Fin 3 × Fin 5 × Fin 3 := fun x =>
    (x.1 0, ⟨(x.1 1).1 + (x.1 2).1, by have := (x.1 1).2; have := (x.1 2).2; omega⟩, x.1 3)
  have hcls : ∀ x y, Q (x, y) ≠ 0 → clsFin x = clsFin y := fun x y hne => by
    obtain ⟨h0, h3, h12⟩ := hR3 x y hne
    exact Prod.ext h0 (Prod.ext (Fin.ext h12) h3)
  have hsub := shannonEntropy_cond_subadd hQ clsFin clsFin hcls
  let Q₁ : cwOuterSupport 4 → ℝ := fun x => ∑ y, Q (x, y)
  let Q₂ : cwOuterSupport 4 → ℝ := fun y => ∑ x, Q (x, y)
  have hQ₁_prob : IsProbDist Q₁ := ⟨fun x => Finset.sum_nonneg fun y _ => hQ.1 (x, y), by
    dsimp only [Q₁]; rw [← Fintype.sum_prod_type]; exact hQ.2⟩
  have hQ₂_prob : IsProbDist Q₂ := ⟨fun y => Finset.sum_nonneg fun x _ => hQ.1 (x, y), by
    dsimp only [Q₂]; rw [← Fintype.sum_prod_type_right]; exact hQ.2⟩
  have hQ₁_marg : ∀ j b, (∑ x with x.1 j = b, Q₁ x) = cw4MargDist γ b := fun j b => by
    dsimp only [Q₁]
    rw [← hm1 j b, Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
  have hQ₂_marg : ∀ j b, (∑ y with y.1 j = b, Q₂ y) = cw4MargDist γ b := fun j b => by
    dsimp only [Q₂]
    rw [← hm2 j b, Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun y _ => by split_ifs <;> simp
  have hPcls_eq : ∀ z : Fin 3 × Fin 5 × Fin 3,
      (∑ x with clsFin x = z, Q₁ x) = (∑ y with clsFin y = z, Q₂ y) := fun z => by
    dsimp only [Q₁, Q₂]
    calc (∑ x with clsFin x = z, ∑ y, Q (x, y))
        = ∑ x, ∑ y, if clsFin x = z then Q (x, y) else 0 := by
          rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
      _ = ∑ x, ∑ y, if clsFin y = z then Q (x, y) else 0 := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          by_cases h0 : Q (x, y) = 0
          · simp [h0]
          · rw [hcls x y h0]
      _ = ∑ y, ∑ x, if clsFin y = z then Q (x, y) else 0 := Finset.sum_comm
      _ = ∑ y with clsFin y = z, ∑ x, Q (x, y) := by
          rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun y _ => by split_ifs <;> simp
  have hsingle : ∀ P : cwOuterSupport 4 → ℝ, IsProbDist P →
      (∀ j : Fin 4, ∀ b : Fin 3, (∑ x with x.1 j = b, P x) = cw4MargDist γ b) →
      2 * shannonEntropy P - shannonEntropy (fun z => ∑ x with clsFin x = z, P x) ≤
        (3 * shannonEntropy (cw4MaxEntDist γ) - shannonEntropy (cw4MargDist γ)) / 2 := by
    intro P hP hPm
    obtain ⟨hp1, hp2, hp3, hp4, h12, h13, h14, hsum⟩ := cw4_dist_coords hPm
    let x := P p1100
    let y := P p1010
    let z := P p1001
    have hx0 : 0 ≤ x := hP.1 p1100
    have hy0 : 0 ≤ y := hP.1 p1010
    have hz0 : 0 ≤ z := hP.1 p1001
    let β := 1 / 2 - 2 * γ
    have hβ0 : 0 ≤ β := by dsimp only [β]; linarith
    have hxyz : x + y + z = β := hsum
    have hHP : shannonEntropy P =
        -(4 * γ * Real.logb 2 γ) - 2 * (x * Real.logb 2 x) - 2 * (y * Real.logb 2 y) -
          2 * (z * Real.logb 2 z) := by
      rw [shannonEntropy_eq_sum, sum_cwOuterSupport4, hp1, hp2, hp3, hp4, ← h12, ← h13, ← h14]
      dsimp only [x, y, z]; ring
    have hHcls : shannonEntropy (fun c => ∑ w with clsFin w = c, P w) =
        -(2 * γ * Real.logb 2 γ) - (z * Real.logb 2 z) -
          2 * ((x + y) * Real.logb 2 (x + y)) -
          ((2 * γ + z) * Real.logb 2 (2 * γ + z)) := by
      let c1 : Fin 3 × Fin 5 × Fin 3 := (2, 0, 0)
      let c2 : Fin 3 × Fin 5 × Fin 3 := (0, 0, 2)
      let c3 : Fin 3 × Fin 5 × Fin 3 := (1, 0, 1)
      let c4 : Fin 3 × Fin 5 × Fin 3 := (1, 1, 0)
      let c5 : Fin 3 × Fin 5 × Fin 3 := (0, 1, 1)
      let c6 : Fin 3 × Fin 5 × Fin 3 := (0, 2, 0)
      let S6 : Finset (Fin 3 × Fin 5 × Fin 3) := {c1, c2, c3, c4, c5, c6}
      rw [shannonEntropy_eq_sum, ← Finset.sum_subset (Finset.subset_univ S6)]
      · repeat rw [Finset.sum_insert (by decide)]
        rw [Finset.sum_singleton]
        have heval_c : ∀ c : Fin 3 × Fin 5 × Fin 3,
            (∑ w : cwOuterSupport 4 with clsFin w = c, P w) =
              (if clsFin p2000 = c then P p2000 else 0) +
              (if clsFin p0200 = c then P p0200 else 0) +
              (if clsFin p0020 = c then P p0020 else 0) +
              (if clsFin p0002 = c then P p0002 else 0) +
              (if clsFin p1100 = c then P p1100 else 0) +
              (if clsFin p1010 = c then P p1010 else 0) +
              (if clsFin p1001 = c then P p1001 else 0) +
              (if clsFin p0110 = c then P p0110 else 0) +
              (if clsFin p0101 = c then P p0101 else 0) +
              (if clsFin p0011 = c then P p0011 else 0) := fun c => by
          rw [Finset.sum_filter, sum_cwOuterSupport4]
        have he1 : clsFin p2000 = c1 := rfl
        have he2 : clsFin p0200 = c6 := rfl
        have he3 : clsFin p0020 = c6 := rfl
        have he4 : clsFin p0002 = c2 := rfl
        have he5 : clsFin p1100 = c4 := rfl
        have he6 : clsFin p1010 = c4 := rfl
        have he7 : clsFin p1001 = c3 := rfl
        have he8 : clsFin p0110 = c6 := rfl
        have he9 : clsFin p0101 = c5 := rfl
        have he10 : clsFin p0011 = c5 := rfl
        have hvc1 : (∑ w with clsFin w = c1, P w) = γ := by
          rw [heval_c, he1, he2, he3, he4, he5, he6, he7, he8, he9, he10]
          simp [c1, c2, c3, c4, c5, c6, hp1]
        have hvc2 : (∑ w with clsFin w = c2, P w) = γ := by
          rw [heval_c, he1, he2, he3, he4, he5, he6, he7, he8, he9, he10]
          simp [c1, c2, c3, c4, c5, c6, hp4]
        have hvc3 : (∑ w with clsFin w = c3, P w) = z := by
          rw [heval_c, he1, he2, he3, he4, he5, he6, he7, he8, he9, he10]
          simp [c1, c2, c3, c4, c5, c6, z]
        have hvc4 : (∑ w with clsFin w = c4, P w) = x + y := by
          rw [heval_c, he1, he2, he3, he4, he5, he6, he7, he8, he9, he10]
          simp [c1, c2, c3, c4, c5, c6, x, y]
        have hvc5 : (∑ w with clsFin w = c5, P w) = x + y := by
          rw [heval_c, he1, he2, he3, he4, he5, he6, he7, he8, he9, he10]
          simp [c1, c2, c3, c4, c5, c6, ← h12, ← h13, x, y, add_comm]
        have hvc6 : (∑ w with clsFin w = c6, P w) = 2 * γ + z := by
          rw [heval_c, he1, he2, he3, he4, he5, he6, he7, he8, he9, he10]
          simp [c1, c2, c3, c4, c5, c6, hp2, hp3, ← h14, z]; ring
        rw [hvc1, hvc2, hvc3, hvc4, hvc5, hvc6]
        ring
      · intro c _ hcS
        have hzero : ∑ w : cwOuterSupport 4 with clsFin w = c, P w = 0 := by
          refine Finset.sum_eq_zero fun w hw => ?_
          have hwc : clsFin w = c := (Finset.mem_filter.mp hw).2
          exfalso; apply hcS; rw [← hwc]
          have hmem : ∀ u : cwOuterSupport 4, clsFin u ∈ S6 := fun u => by
            rcases cw4_point_cases u with ⟨i, hi, h0⟩ | ⟨i, j, hij, hi, hj, h0⟩
            · match i with
              | 0 =>
                  have hu : u = p2000 := Subtype.ext (funext fun k => match k with
                    | 0 => hi | 1 => h0 1 (by decide) | 2 => h0 2 (by decide)
                    | 3 => h0 3 (by decide))
                  rw [hu]; decide
              | 1 =>
                  have hu : u = p0200 := Subtype.ext (funext fun k => match k with
                    | 0 => h0 0 (by decide) | 1 => hi | 2 => h0 2 (by decide)
                    | 3 => h0 3 (by decide))
                  rw [hu]; decide
              | 2 =>
                  have hu : u = p0020 := Subtype.ext (funext fun k => match k with
                    | 0 => h0 0 (by decide) | 1 => h0 1 (by decide) | 2 => hi
                    | 3 => h0 3 (by decide))
                  rw [hu]; decide
              | 3 =>
                  have hu : u = p0002 := Subtype.ext (funext fun k => match k with
                    | 0 => h0 0 (by decide) | 1 => h0 1 (by decide) | 2 => h0 2 (by decide)
                    | 3 => hi)
                  rw [hu]; decide
            · match i, j with
              | 0, 1 =>
                  have hu : u = p1100 := Subtype.ext (funext fun k => match k with
                    | 0 => hi | 1 => hj | 2 => h0 2 (by decide) (by decide)
                    | 3 => h0 3 (by decide) (by decide))
                  rw [hu]; decide
              | 0, 2 =>
                  have hu : u = p1010 := Subtype.ext (funext fun k => match k with
                    | 0 => hi | 1 => h0 1 (by decide) (by decide) | 2 => hj
                    | 3 => h0 3 (by decide) (by decide))
                  rw [hu]; decide
              | 0, 3 =>
                  have hu : u = p1001 := Subtype.ext (funext fun k => match k with
                    | 0 => hi | 1 => h0 1 (by decide) (by decide)
                    | 2 => h0 2 (by decide) (by decide) | 3 => hj)
                  rw [hu]; decide
              | 1, 2 =>
                  have hu : u = p0110 := Subtype.ext (funext fun k => match k with
                    | 0 => h0 0 (by decide) (by decide) | 1 => hi | 2 => hj
                    | 3 => h0 3 (by decide) (by decide))
                  rw [hu]; decide
              | 1, 3 =>
                  have hu : u = p0101 := Subtype.ext (funext fun k => match k with
                    | 0 => h0 0 (by decide) (by decide) | 1 => hi
                    | 2 => h0 2 (by decide) (by decide) | 3 => hj)
                  rw [hu]; decide
              | 2, 3 =>
                  have hu : u = p0011 := Subtype.ext (funext fun k => match k with
                    | 0 => h0 0 (by decide) (by decide) | 1 => h0 1 (by decide) (by decide)
                    | 2 => hi | 3 => hj)
                  rw [hu]; decide
              | 0, 0 | 1, 0 | 1, 1 | 2, 0 | 2, 1 | 2, 2 | 3, 0 | 3, 1 | 3, 2 | 3, 3 =>
                  exact absurd hij (by decide)
          exact hmem w
        rw [hzero]; simp
    have hxy_gibbs : -(x * Real.logb 2 x) - (y * Real.logb 2 y) ≤
        -((x + y) * Real.logb 2 (x + y)) + (x + y) := by
      by_cases hxy0 : x + y = 0
      · have hx' : x = 0 := by linarith
        have hy' : y = 0 := by linarith
        simp [hx', hy']
      · have hxy_pos : 0 < x + y := lt_of_le_of_ne (by linarith) (Ne.symm hxy0)
        have hg := gibbs_ineq (α := Fin 2) (P := ![x / (x + y), y / (x + y)])
          (Q := ![1 / 2, 1 / 2])
          ⟨fun i => match i with
            | 0 => by dsimp only [Matrix.cons_val_zero]; positivity
            | 1 => by dsimp only [Matrix.cons_val_one, Matrix.cons_val_zero]; positivity,
            by rw [Fin.sum_univ_two]
               dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
               field_simp [hxy_pos.ne']⟩
          (fun i => by fin_cases i <;> norm_num)
          (by rw [Fin.sum_univ_two]; norm_num)
          (fun i _ => by fin_cases i <;> norm_num)
        rw [shannonEntropy_eq_sum, Fin.sum_univ_two, Fin.sum_univ_two] at hg
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_div,
          Real.logb_inv, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at hg
        have hmul := mul_le_mul_of_nonneg_left hg hxy_pos.le
        have hx_rw : (x + y) * -((x / (x + y)) * Real.logb 2 (x / (x + y))) =
            -(x * Real.logb 2 x) + x * Real.logb 2 (x + y) := by
          by_cases hx' : x = 0
          · simp [hx']
          · rw [Real.logb_div hx' hxy_pos.ne']; field_simp [hxy_pos.ne']; ring
        have hy_rw : (x + y) * -((y / (x + y)) * Real.logb 2 (y / (x + y))) =
            -(y * Real.logb 2 y) + y * Real.logb 2 (x + y) := by
          by_cases hy' : y = 0
          · simp [hy']
          · rw [Real.logb_div hy' hxy_pos.ne']; field_simp [hxy_pos.ne']; ring
        have hrhs : (x + y) * (-(x / (x + y) * -1) + -(y / (x + y) * -1)) = x + y := by
          field_simp [hxy_pos.ne']
        rw [mul_add, hx_rw, hy_rw, hrhs] at hmul
        linarith
    by_cases hγ_eq0 : γ = 0
    · subst hγ_eq0
      have hgibbs0 : -((x + y) * Real.logb 2 (x + y)) + 2 * (x + y) - (z * Real.logb 2 z) ≤
          (1 / 2 : ℝ) * Real.logb 2 10 := by
        have hg := gibbs_ineq (α := Fin 2) (P := ![2 * (x + y), 2 * z])
          (Q := ![4 / 5, 1 / 5])
          ⟨fun i => match i with
            | 0 => by dsimp only [Matrix.cons_val_zero]; linarith
            | 1 => by dsimp only [Matrix.cons_val_one, Matrix.cons_val_zero]; linarith,
            by rw [Fin.sum_univ_two]
               dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
               dsimp only [β] at hxyz; linarith⟩
          (fun i => by fin_cases i <;> norm_num)
          (by rw [Fin.sum_univ_two]; norm_num)
          (fun i _ => by fin_cases i <;> norm_num)
        rw [shannonEntropy_eq_sum, Fin.sum_univ_two, Fin.sum_univ_two] at hg
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hg
        have h1 : -(2 * (x + y) * Real.logb 2 (2 * (x + y))) =
            -2 * ((x + y) * Real.logb 2 (x + y)) - 2 * (x + y) := by
          by_cases h0 : x + y = 0
          · simp [h0]
          · rw [Real.logb_mul (by norm_num) h0,
              Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]; ring
        have h2 : -(2 * z * Real.logb 2 (2 * z)) = -2 * (z * Real.logb 2 z) - 2 * z := by
          by_cases h0 : z = 0
          · simp [h0]
          · rw [Real.logb_mul (by norm_num) h0,
              Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]; ring
        have h3 : -(2 * (x + y) * Real.logb 2 (4 / 5)) =
            -4 * (x + y) + 2 * (x + y) * Real.logb 2 5 := by
          rw [Real.logb_div (by norm_num) (by norm_num),
            show (4 : ℝ) = 2 ^ 2 by norm_num, Real.logb_pow,
            Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]; ring
        have h4 : -(2 * z * Real.logb 2 (1 / 5)) = 2 * z * Real.logb 2 5 := by
          rw [one_div, Real.logb_inv]; ring
        have h10 : Real.logb 2 10 = 1 + Real.logb 2 5 := by
          rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.logb_mul (by norm_num) (by norm_num),
            Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
        rw [h1, h2, h3, h4] at hg
        have hxyz' : x + y + z = 1 / 2 := by dsimp only [β] at hxyz; linarith
        have hrhs_s : 2 * (x + y) * Real.logb 2 5 + 2 * z * Real.logb 2 5 = Real.logb 2 5 := by
          rw [← add_mul, show 2 * (x + y) + 2 * z = 1 by linarith, one_mul]
        linarith
      have hHPstar0 : shannonEntropy (cw4MaxEntDist 0) = Real.logb 2 6 := by
        rw [shannonEntropy_cw4MaxEntDist]
        have h6 : Real.logb 2 ((1 / 2 - 2 * 0) / 3) = -Real.logb 2 6 := by
          rw [show ((1 / 2 - 2 * 0) / 3 : ℝ) = (6 : ℝ)⁻¹ by norm_num, Real.logb_inv]
        rw [h6]; ring
      have hHmarg0 : shannonEntropy (cw4MargDist 0) = 1 := by
        rw [shannonEntropy_cw4MargDist]
        have h2i : Real.logb 2 (1 / 2 : ℝ) = -1 := by
          rw [one_div, Real.logb_inv, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
        norm_num [h2i]
      have h2725 : 2 * Real.logb 2 10 ≤ 3 * Real.logb 2 6 - 1 := by
        have hpos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
        have hlt : Real.log 2 + 2 * Real.log 10 ≤ 3 * Real.log 6 := by
          have : (2 * 10 ^ 2 : ℝ) ≤ 6 ^ 3 := by norm_num
          have hlog := Real.log_le_log (by norm_num) this
          rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow] at hlog
          push_cast at hlog; linarith
        simp only [Real.logb]
        rw [le_sub_iff_add_le]
        have hEq : 2 * (Real.log 10 / Real.log 2) + 1 =
            (2 * Real.log 10 + Real.log 2) / Real.log 2 := by
          field_simp [hpos.ne']
        have hEq2 : 3 * (Real.log 6 / Real.log 2) = (3 * Real.log 6) / Real.log 2 := by ring
        rw [hEq, hEq2]
        exact div_le_div_of_nonneg_right (by linarith) hpos.le
      rw [hHP, hHcls, hHPstar0, hHmarg0]
      norm_num at hxy_gibbs hgibbs0 ⊢
      linarith
    by_cases hγ_eq4 : γ = 1 / 4
    · subst hγ_eq4
      have hx' : x = 0 := by linarith
      have hy' : y = 0 := by linarith
      have hz' : z = 0 := by linarith
      rw [hHP, hHcls, shannonEntropy_cw4MaxEntDist, shannonEntropy_cw4MargDist, hx', hy', hz']
      have hlog4 : Real.logb 2 (1 / 4) = -2 := by
        rw [show (1 / 4 : ℝ) = (2 ^ 2)⁻¹ by norm_num, Real.logb_inv, Real.logb_pow,
          Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]; norm_num
      have hlog2i : Real.logb 2 (1 / 2) = -1 := by
        rw [one_div, Real.logb_inv, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      have hlog34 : Real.logb 2 (3 / 4) = Real.logb 2 3 - 2 := by
        rw [Real.logb_div (by norm_num) (by norm_num),
          show (4 : ℝ) = 2 ^ 2 by norm_num, Real.logb_pow,
          Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]; norm_num
      have hlog3_gt : (4 / 3 : ℝ) ≤ Real.logb 2 3 := by
        rw [Real.le_logb_iff_rpow_le (by norm_num) (by norm_num)]
        have : ((2 : ℝ) ^ (4 / 3 : ℝ)) ^ (3 : ℕ) ≤ (3 : ℝ) ^ (3 : ℕ) := by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]; norm_num
        exact le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by norm_num) this
      norm_num [hlog4, hlog2i, hlog34]
      linarith
    have hγ_pos : 0 < γ := lt_of_le_of_ne hγ0 (Ne.symm hγ_eq0)
    have hγ_lt : γ < 1 / 4 := lt_of_le_of_ne hγ1 hγ_eq4
    have hβ_pos : 0 < β := by dsimp only [β]; linarith
    let s : ℝ := 1 - 4 * γ
    have hs_pos : 0 < s := by dsimp only [s]; linarith
    have hs_lt1 : s < 1 := by dsimp only [s]; linarith
    let t : ℝ := s ^ 2
    have ht_pos : 0 < t := sq_pos_of_pos hs_pos
    have h1mt_pos : 0 < 1 - t := by dsimp only [t]; nlinarith
    have hG1 : (2 * γ + z) * Real.logb 2 (2 * γ + z) - 2 * γ * Real.logb 2 γ - z * Real.logb 2 z ≤
        2 * γ - 2 * γ * Real.logb 2 (1 - t) - z * Real.logb 2 t := by
      have hden_pos : 0 < 2 * γ + z := by linarith
      have hg := gibbs_ineq (α := Fin 2)
        (P := ![2 * γ / (2 * γ + z), z / (2 * γ + z)]) (Q := ![1 - t, t])
        ⟨fun i => match i with
          | 0 => by dsimp only [Matrix.cons_val_zero]; positivity
          | 1 => by dsimp only [Matrix.cons_val_one, Matrix.cons_val_zero]; positivity,
          by rw [Fin.sum_univ_two]
             dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
             field_simp [hden_pos.ne']⟩
        (fun i => match i with
          | 0 => by dsimp only [Matrix.cons_val_zero]; linarith
          | 1 => by dsimp only [Matrix.cons_val_one, Matrix.cons_val_zero]; linarith)
        (by rw [Fin.sum_univ_two]; simp)
        (fun i _ => match i with
          | 0 => by dsimp only [Matrix.cons_val_zero]; linarith
          | 1 => by dsimp only [Matrix.cons_val_one, Matrix.cons_val_zero]; linarith)
      rw [shannonEntropy_eq_sum, Fin.sum_univ_two, Fin.sum_univ_two] at hg
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hg
      have hmul := mul_le_mul_of_nonneg_left hg hden_pos.le
      have hp1' : (2 * γ + z) * -(2 * γ / (2 * γ + z) * Real.logb 2 (2 * γ / (2 * γ + z))) =
          -(2 * γ * Real.logb 2 γ) - 2 * γ + 2 * γ * Real.logb 2 (2 * γ + z) := by
        rw [Real.logb_div (by positivity) hden_pos.ne',
          Real.logb_mul (by norm_num) hγ_pos.ne',
          Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
        field_simp [hden_pos.ne']; ring
      have hp2' : (2 * γ + z) * -(z / (2 * γ + z) * Real.logb 2 (z / (2 * γ + z))) =
          -(z * Real.logb 2 z) + z * Real.logb 2 (2 * γ + z) := by
        by_cases hz' : z = 0
        · simp [hz']
        · rw [Real.logb_div hz' hden_pos.ne']; field_simp [hden_pos.ne']; ring
      have hrhs' : (2 * γ + z) *
            (-(2 * γ / (2 * γ + z) * Real.logb 2 (1 - t)) +
              -(z / (2 * γ + z) * Real.logb 2 t)) =
          -(2 * γ * Real.logb 2 (1 - t)) - z * Real.logb 2 t := by
        field_simp [hden_pos.ne']; ring
      rw [mul_add, hp1', hp2', hrhs'] at hmul
      linarith
    let Wt : ℝ := 4 + 1 / s
    have hWt_pos : 0 < Wt := by dsimp only [Wt]; positivity
    have hG2 : -2 * ((x + y) * Real.logb 2 (x + y)) + 4 * (x + y) -
          2 * (z * Real.logb 2 z) - z * Real.logb 2 t ≤
        2 * β * Real.logb 2 (Wt / β) := by
      have hg := gibbs_ineq (α := Fin 2)
        (P := ![(x + y) / β, z / β]) (Q := ![4 / Wt, (1 / s) / Wt])
        ⟨fun i => match i with
          | 0 => by dsimp only [Matrix.cons_val_zero]; positivity
          | 1 => by dsimp only [Matrix.cons_val_one, Matrix.cons_val_zero]; positivity,
          by rw [Fin.sum_univ_two]
             dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
             field_simp [hβ_pos.ne']; linarith⟩
        (fun i => match i with
          | 0 => by dsimp only [Matrix.cons_val_zero]; positivity
          | 1 => by dsimp only [Matrix.cons_val_one, Matrix.cons_val_zero]; positivity)
        (le_of_eq (by
          rw [Fin.sum_univ_two]
          dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Wt]
          field_simp [hWt_pos.ne', hs_pos.ne']))
        (fun i _ => match i with
          | 0 => by dsimp only [Matrix.cons_val_zero]; positivity
          | 1 => by dsimp only [Matrix.cons_val_one, Matrix.cons_val_zero]; positivity)
      rw [shannonEntropy_eq_sum, Fin.sum_univ_two, Fin.sum_univ_two] at hg
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hg
      have hmul := mul_le_mul_of_nonneg_left hg (by linarith : (0 : ℝ) ≤ 2 * β)
      have hl1 : 2 * β * -((x + y) / β * Real.logb 2 ((x + y) / β)) =
          -2 * ((x + y) * Real.logb 2 (x + y)) + 2 * (x + y) * Real.logb 2 β := by
        by_cases h0 : x + y = 0
        · simp [h0]
        · rw [Real.logb_div h0 hβ_pos.ne']; field_simp [hβ_pos.ne']; ring
      have hl2 : 2 * β * -(z / β * Real.logb 2 (z / β)) =
          -2 * (z * Real.logb 2 z) + 2 * z * Real.logb 2 β := by
        by_cases h0 : z = 0
        · simp [h0]
        · rw [Real.logb_div h0 hβ_pos.ne']; field_simp [hβ_pos.ne']; ring
      have hr1 : 2 * β * -((x + y) / β * Real.logb 2 (4 / Wt)) =
          -4 * (x + y) + 2 * (x + y) * Real.logb 2 Wt := by
        rw [Real.logb_div (by norm_num) hWt_pos.ne',
          show (4 : ℝ) = 2 ^ 2 by norm_num, Real.logb_pow,
          Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
        field_simp [hβ_pos.ne']; ring
      have hr2 : 2 * β * -(z / β * Real.logb 2 ((1 / s) / Wt)) =
          z * Real.logb 2 t + 2 * z * Real.logb 2 Wt := by
        have hlt : Real.logb 2 t = 2 * Real.logb 2 s := by
          dsimp only [t]; rw [Real.logb_pow]; norm_num
        rw [Real.logb_div (by positivity) hWt_pos.ne', one_div, Real.logb_inv, hlt]
        field_simp [hβ_pos.ne']; ring
      rw [mul_add, mul_add, hl1, hl2, hr1, hr2] at hmul
      rw [Real.logb_div hWt_pos.ne' hβ_pos.ne']
      have hlin : (x + y) + z = β := by linarith
      have hb_comb : 2 * (x + y) * Real.logb 2 β + 2 * z * Real.logb 2 β =
          2 * β * Real.logb 2 β := by
        calc 2 * (x + y) * Real.logb 2 β + 2 * z * Real.logb 2 β
            = 2 * ((x + y) + z) * Real.logb 2 β := by ring
          _ = 2 * β * Real.logb 2 β := by rw [hlin]
      have hw_comb : 2 * (x + y) * Real.logb 2 Wt + 2 * z * Real.logb 2 Wt =
          2 * β * Real.logb 2 Wt := by
        calc 2 * (x + y) * Real.logb 2 Wt + 2 * z * Real.logb 2 Wt
            = 2 * ((x + y) + z) * Real.logb 2 Wt := by ring
          _ = 2 * β * Real.logb 2 Wt := by rw [hlin]
      linarith [hmul, hb_comb, hw_comb]
    have hUt : 2 * shannonEntropy P - shannonEntropy (fun c => ∑ w with clsFin w = c, P w) ≤
        -(4 * γ * Real.logb 2 γ) + 2 * β * Real.logb 2 (Wt / β) +
          2 * γ - 2 * γ * Real.logb 2 (1 - t) := by
      rw [hHP, hHcls]
      linarith [hxy_gibbs, hG1, hG2]
    have hD := D_simp_ln_nonneg hγ0 hγ1
    have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hWt_eq : Wt / β = 2 * (5 - 16 * γ) / (1 - 4 * γ) ^ 2 := by
      dsimp only [Wt, s, β]
      have h14 : 1 - 4 * γ ≠ 0 := by linarith
      rw [show (1 / 2 - 2 * γ : ℝ) = (1 - 4 * γ) / 2 by ring]
      field_simp [h14]; ring
    have h1mt_eq : 1 - t = 8 * γ * (1 - 2 * γ) := by dsimp only [t, s]; ring
    have h5_pos : 0 < 5 - 16 * γ := by linarith
    have h12_pos : 0 < 1 - 2 * γ := by linarith
    have h2β : 1 - 4 * γ = 2 * β := by dsimp only [β]; ring
    have hlog_Wt : Real.log (Wt / β) =
        Real.log 2 + Real.log (5 - 16 * γ) - 2 * (Real.log 2 + Real.log β) := by
      rw [hWt_eq, Real.log_div (by positivity) (by positivity),
        Real.log_mul (by norm_num) h5_pos.ne', Real.log_pow, h2β,
        Real.log_mul (by norm_num) hβ_pos.ne']
      push_cast; ring
    have hlog_1mt : Real.log (1 - t) = 3 * Real.log 2 + Real.log γ + Real.log (1 - 2 * γ) := by
      rw [h1mt_eq, Real.log_mul (by positivity) h12_pos.ne',
        Real.log_mul (by norm_num) hγ_pos.ne', show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
      push_cast; ring
    have hlog_b3 : Real.log (β / 3) = Real.log β - Real.log 3 :=
      Real.log_div hβ_pos.ne' (by norm_num)
    have hEq_D : (3 * shannonEntropy (cw4MaxEntDist γ) - shannonEntropy (cw4MargDist γ)) -
          2 * (-(4 * γ * Real.logb 2 γ) + 2 * β * Real.logb 2 (Wt / β) +
            2 * γ - 2 * γ * Real.logb 2 (1 - t)) =
        ((1 / 2 + γ) * Real.log (1 / 2 + γ) + 3 * (1 / 2 - 2 * γ) * Real.log (1 / 2 - 2 * γ) +
          γ * Real.log γ + (4 * (1 / 2 - 2 * γ) + 8 * γ) * Real.log 2 +
          6 * (1 / 2 - 2 * γ) * Real.log 3 - 4 * (1 / 2 - 2 * γ) * Real.log (5 - 16 * γ) +
          4 * γ * Real.log (1 - 2 * γ)) / Real.log 2 := by
      rw [shannonEntropy_cw4MaxEntDist, shannonEntropy_cw4MargDist]
      simp only [Real.logb]
      change (3 * (-(4 * γ * (Real.log γ / Real.log 2)) -
            2 * β * (Real.log (β / 3) / Real.log 2)) -
            (-((1 / 2 + γ) * (Real.log (1 / 2 + γ) / Real.log 2)) -
              β * (Real.log β / Real.log 2) - γ * (Real.log γ / Real.log 2))) -
          2 * (-(4 * γ * (Real.log γ / Real.log 2)) + 2 * β * (Real.log (Wt / β) / Real.log 2) +
            2 * γ - 2 * γ * (Real.log (1 - t) / Real.log 2)) =
        ((1 / 2 + γ) * Real.log (1 / 2 + γ) + 3 * β * Real.log β + γ * Real.log γ +
          (4 * β + 8 * γ) * Real.log 2 + 6 * β * Real.log 3 -
          4 * β * Real.log (5 - 16 * γ) + 4 * γ * Real.log (1 - 2 * γ)) / Real.log 2
      rw [hlog_b3, hlog_Wt, hlog_1mt]
      field_simp [hlog2_pos.ne']
      ring
    have hD_div : 0 ≤ ((1 / 2 + γ) * Real.log (1 / 2 + γ) +
        3 * (1 / 2 - 2 * γ) * Real.log (1 / 2 - 2 * γ) + γ * Real.log γ +
        (4 * (1 / 2 - 2 * γ) + 8 * γ) * Real.log 2 + 6 * (1 / 2 - 2 * γ) * Real.log 3 -
        4 * (1 / 2 - 2 * γ) * Real.log (5 - 16 * γ) + 4 * γ * Real.log (1 - 2 * γ)) / Real.log 2 :=
      div_nonneg hD hlog2_pos.le
    linarith
  have h1 := hsingle Q₁ hQ₁_prob hQ₁_marg
  have h2 := hsingle Q₂ hQ₂_prob hQ₂_marg
  have hcls_eq : shannonEntropy (fun z => ∑ x with clsFin x = z, Q₁ x) =
      shannonEntropy (fun z => ∑ y with clsFin y = z, Q₂ y) := by
    congr 1; funext z; exact hPcls_eq z
  linarith

/-- **Lemma C.7 (`lem:FR3-ge-marginal`)** for the paper's stated subrelation `R_{(3)}` (corollary of
`lem_FR3_full_ge_marginal`). -/
theorem lem_FR3_ge_marginal {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1 / 4)
    {Q : cwOuterSupport 4 × cwOuterSupport 4 → ℝ} (hQ : IsProbDist Q)
    (hR3 : ∀ x y, Q (x, y) ≠ 0 →
      x = y ∨ (x = p0011 ∧ y = p0101) ∨ (x = p0101 ∧ y = p0011) ∨
      (x = p1100 ∧ y = p1010) ∨ (x = p1010 ∧ y = p1100) ∨
      (x = p0200 ∧ y = p0020) ∨ (x = p0020 ∧ y = p0200))
    (hm1 : ∀ j : Fin 4, ∀ b : Fin 3, (∑ p with p.1.1 j = b, Q p) = cw4MargDist γ b)
    (hm2 : ∀ j : Fin 4, ∀ b : Fin 3, (∑ p with p.2.1 j = b, Q p) = cw4MargDist γ b) :
    shannonEntropy (cw4MargDist γ) ≤
      3 * shannonEntropy (cw4MaxEntDist γ) - 2 * shannonEntropy Q := by
  refine lem_FR3_full_ge_marginal hγ0 hγ1 hQ (fun x y hne => ?_) hm1 hm2
  rcases hR3 x y hne with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  all_goals decide

/-! ### Section 3: Classification of rank-1 relations & Corollary C.8 (`cor:mu-equals-marginal`) -/

private lemma parallel_of_diffRank_le_one {R : Finset (cwOuterSupport 4 × cwOuterSupport 4)}
    (hr1 : diffRank (cwTightMap 4) R ≤ 1)
    {p₀ p : cwOuterSupport 4 × cwOuterSupport 4} (hp₀ : p₀ ∈ R) (hp : p ∈ R)
    (a b : Fin 4) :
    ((p₀.1.1 a).1 - (p₀.2.1 a).1 : ℤ) * ((p.1.1 b).1 - (p.2.1 b).1 : ℤ) =
      ((p₀.1.1 b).1 - (p₀.2.1 b).1 : ℤ) * ((p.1.1 a).1 - (p.2.1 a).1 : ℤ) := by
  have htight_diff : ∀ (q : cwOuterSupport 4 × cwOuterSupport 4) (j : Fin 4),
      cwTightMap 4 j (q.1.1 j) - cwTightMap 4 j (q.2.1 j) =
        ((q.1.1 j).1 : ℤ) - ((q.2.1 j).1 : ℤ) := fun q j => by
    simp only [cwTightMap_apply]; split_ifs <;> ring
  by_contra hne
  let M : Matrix R (Fin 4) ℚ := Matrix.of fun q j =>
    ((cwTightMap 4 j (q.1.1.1 j) - cwTightMap 4 j (q.1.2.1 j) : ℤ) : ℚ)
  let rIdx : Fin 2 → R := ![⟨p₀, hp₀⟩, ⟨p, hp⟩]
  let cIdx : Fin 2 → Fin 4 := ![a, b]
  let S : Matrix (Fin 2) (Fin 2) ℚ := M.submatrix rIdx cIdx
  have hdet_ne : S.det ≠ 0 := by
    rw [Matrix.det_fin_two]
    simp only [S, M, rIdx, cIdx, Matrix.submatrix_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, htight_diff]
    intro h0
    apply hne
    have hq : ((((p₀.1.1 a).1 - (p₀.2.1 a).1 : ℤ) * ((p.1.1 b).1 - (p.2.1 b).1 : ℤ) -
        ((p₀.1.1 b).1 - (p₀.2.1 b).1 : ℤ) * ((p.1.1 a).1 - (p.2.1 a).1 : ℤ) : ℤ) : ℚ) = 0 := by
      simpa only [Int.cast_sub, Int.cast_mul] using h0
    have hint : ((p₀.1.1 a).1 - (p₀.2.1 a).1 : ℤ) * ((p.1.1 b).1 - (p.2.1 b).1 : ℤ) -
        ((p₀.1.1 b).1 - (p₀.2.1 b).1 : ℤ) * ((p.1.1 a).1 - (p.2.1 a).1 : ℤ) = 0 := by
      exact_mod_cast hq
    omega
  have hSrank : S.rank = 2 := by
    have hsurj : Function.Surjective S.mulVecLin := fun y => by
      refine ⟨(S.det)⁻¹ • (S.adjugate *ᵥ y), ?_⟩
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
        Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul,
        inv_mul_cancel₀ hdet_ne, one_smul]
    rw [Matrix.rank, LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun]
  have hS_le : S.rank ≤ M.rank := Matrix.rank_submatrix_le M rIdx cIdx
  have hrank : diffRank (cwTightMap 4) R = M.rank := rfl
  omega

private def permCw4 (σ : Equiv.Perm (Fin 4)) : cwOuterSupport 4 ≃ cwOuterSupport 4 where
  toFun x := ⟨x.1 ∘ σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    have h := (Finset.mem_filter.mp x.2).2
    simpa [Function.comp_apply] using (Equiv.sum_comp σ fun j : Fin 4 => (x.1 j).1).trans h⟩⟩
  invFun x := ⟨x.1 ∘ σ.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    have h := (Finset.mem_filter.mp x.2).2
    simpa [Function.comp_apply] using (Equiv.sum_comp σ.symm fun j : Fin 4 => (x.1 j).1).trans h⟩⟩
  left_inv x := Subtype.ext (by funext j; simp)
  right_inv x := Subtype.ext (by funext j; simp)

private lemma rank1_cw4_perm_classify
    {R : Finset (cwOuterSupport 4 × cwOuterSupport 4)}
    (hR : IsNonDiagRel (cwOuterSupport 4) R) (hr1 : diffRank (cwTightMap 4) R ≤ 1) :
    ∃ σ : Equiv.Perm (Fin 4),
      (∀ p ∈ R, permCw4 σ p.1 = permCw4 σ p.2 ∨
        (permCw4 σ p.1 = p0110 ∧ permCw4 σ p.2 = p0002) ∨
        (permCw4 σ p.1 = p0002 ∧ permCw4 σ p.2 = p0110)) ∨
      (∀ p ∈ R, (permCw4 σ p.1).1 0 = (permCw4 σ p.2).1 0 ∧
        (permCw4 σ p.1).1 3 = (permCw4 σ p.2).1 3 ∧
        ((permCw4 σ p.1).1 1).1 + ((permCw4 σ p.1).1 2).1 =
          ((permCw4 σ p.2).1 1).1 + ((permCw4 σ p.2).1 2).1) := by
  obtain ⟨⟨p₀, hp₀, hp₀_ne⟩, i₀, hi₀⟩ := hR
  let v₀ : Fin 4 → ℤ := fun j => ((p₀.1.1 j).1 : ℤ) - ((p₀.2.1 j).1 : ℤ)
  have hv₀_i₀ : v₀ i₀ = 0 := by simp [v₀, hi₀ p₀ hp₀]
  have hv₀_sum : ∑ j : Fin 4, v₀ j = 0 := by
    dsimp only [v₀]
    rw [Finset.sum_sub_distrib]
    have h1 : (∑ j : Fin 4, ((p₀.1.1 j).1 : ℤ)) = 2 := by
      exact_mod_cast (Finset.mem_filter.mp p₀.1.2).2
    have h2 : (∑ j : Fin 4, ((p₀.2.1 j).1 : ℤ)) = 2 := by
      exact_mod_cast (Finset.mem_filter.mp p₀.2.2).2
    omega
  have hv₀_ne : ∃ j₁ : Fin 4, v₀ j₁ ≠ 0 := by
    by_contra hall; push Not at hall
    apply hp₀_ne; apply Subtype.ext; funext j
    have hj := hall j; dsimp only [v₀] at hj
    exact Fin.ext (by omega)
  obtain ⟨j₁, hj₁⟩ := hv₀_ne
  by_cases hex0 : ∃ j₃ : Fin 4, j₃ ≠ i₀ ∧ v₀ j₃ = 0
  · obtain ⟨j₃, hj₃_ne, hj₃_0⟩ := hex0
    have htwo : ∃ j₂ : Fin 4, j₂ ≠ i₀ ∧ j₂ ≠ j₃ ∧ j₂ ≠ j₁ := by
      have hcard : ({i₀, j₃, j₁} : Finset (Fin 4)).card ≤ 3 := by
        calc ({i₀, j₃, j₁} : Finset (Fin 4)).card ≤ ({j₃, j₁} : Finset (Fin 4)).card + 1 :=
              Finset.card_insert_le _ _
          _ ≤ 2 + 1 := Nat.add_le_add_right (Finset.card_le_two) 1
          _ = 3 := rfl
      have hne_univ : ({i₀, j₃, j₁} : Finset (Fin 4)) ≠ Finset.univ := fun h => by
        rw [h, Finset.card_univ, Fintype.card_fin] at hcard; omega
      obtain ⟨j₂, _, hj₂⟩ := Finset.exists_of_ssubset
        (Finset.ssubset_univ_iff.mpr hne_univ)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj₂
      exact ⟨j₂, hj₂.1, hj₂.2.1, hj₂.2.2⟩
    obtain ⟨j₂, hj₂0, hj₂3, hj₂1⟩ := htwo
    have hj₁0 : j₁ ≠ i₀ := fun h => hj₁ (by rw [h]; exact hv₀_i₀)
    have hj₁3 : j₁ ≠ j₃ := fun h => hj₁ (by rw [h]; exact hj₃_0)
    let f : Fin 4 → Fin 4 := ![i₀, j₁, j₂, j₃]
    have hfinj : Function.Injective f := by
      intro a b hab
      match a, b with
      | 0, 0 | 1, 1 | 2, 2 | 3, 3 => rfl
      | 0, 1 => exact absurd hab hj₁0.symm
      | 1, 0 => exact absurd hab hj₁0
      | 0, 2 => exact absurd hab hj₂0.symm
      | 2, 0 => exact absurd hab hj₂0
      | 0, 3 => exact absurd hab hj₃_ne.symm
      | 3, 0 => exact absurd hab hj₃_ne
      | 1, 2 => exact absurd hab hj₂1.symm
      | 2, 1 => exact absurd hab hj₂1
      | 1, 3 => exact absurd hab hj₁3
      | 3, 1 => exact absurd hab hj₁3.symm
      | 2, 3 => exact absurd hab hj₂3
      | 3, 2 => exact absurd hab hj₂3.symm
    let σ : Equiv.Perm (Fin 4) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
    refine ⟨σ, Or.inr fun p hp => ?_⟩
    have hpar_i₀ := parallel_of_diffRank_le_one hr1 hp₀ hp j₁ i₀
    have hpar_j₃ := parallel_of_diffRank_le_one hr1 hp₀ hp j₁ j₃
    change v₀ j₁ * (((p.1.1 i₀).1 : ℤ) - ((p.2.1 i₀).1 : ℤ)) =
      v₀ i₀ * (((p.1.1 j₁).1 : ℤ) - ((p.2.1 j₁).1 : ℤ)) at hpar_i₀
    change v₀ j₁ * (((p.1.1 j₃).1 : ℤ) - ((p.2.1 j₃).1 : ℤ)) =
      v₀ j₃ * (((p.1.1 j₁).1 : ℤ) - ((p.2.1 j₁).1 : ℤ)) at hpar_j₃
    rw [hv₀_i₀, zero_mul] at hpar_i₀
    rw [hj₃_0, zero_mul] at hpar_j₃
    have hp_i₀ : (p.1.1 i₀).1 = (p.2.1 i₀).1 := by
      have h0 := (mul_eq_zero.mp hpar_i₀).resolve_left hj₁; omega
    have hp_j₃ : (p.1.1 j₃).1 = (p.2.1 j₃).1 := by
      have h0 := (mul_eq_zero.mp hpar_j₃).resolve_left hj₁; omega
    have hsum1 : ∑ a : Fin 4, ((permCw4 σ p.1).1 a).1 = 2 :=
      (Finset.mem_filter.mp (permCw4 σ p.1).2).2
    have hsum2 : ∑ a : Fin 4, ((permCw4 σ p.2).1 a).1 = 2 :=
      (Finset.mem_filter.mp (permCw4 σ p.2).2).2
    rw [Fin.sum_univ_four] at hsum1 hsum2
    have hσ0 : σ 0 = i₀ := rfl
    have hσ3 : σ 3 = j₃ := rfl
    have heq0 : (permCw4 σ p.1).1 0 = (permCw4 σ p.2).1 0 := Fin.ext (by
      change (p.1.1 (σ 0)).1 = (p.2.1 (σ 0)).1; rw [hσ0]; exact hp_i₀)
    have heq3 : (permCw4 σ p.1).1 3 = (permCw4 σ p.2).1 3 := Fin.ext (by
      change (p.1.1 (σ 3)).1 = (p.2.1 (σ 3)).1; rw [hσ3]; exact hp_j₃)
    refine ⟨heq0, heq3, ?_⟩
    have h0v : ((permCw4 σ p.1).1 0).1 = ((permCw4 σ p.2).1 0).1 := congrArg Fin.val heq0
    have h3v : ((permCw4 σ p.1).1 3).1 = ((permCw4 σ p.2).1 3).1 := congrArg Fin.val heq3
    omega
  · push Not at hex0
    have hbd : ∀ j : Fin 4, -2 ≤ v₀ j ∧ v₀ j ≤ 2 := fun j => by
      dsimp only [v₀]; have := (p₀.1.1 j).2; have := (p₀.2.1 j).2; omega
    have hex2 : ∃ j₃ : Fin 4, j₃ ≠ i₀ ∧ (v₀ j₃ = 2 ∨ v₀ j₃ = -2) := by
      by_contra hno2; push Not at hno2
      have hodd : ∀ j : Fin 4, j ≠ i₀ → v₀ j = 1 ∨ v₀ j = -1 := fun j hj => by
        have hne0 := hex0 j hj
        have hne2 := hno2 j hj
        have hb := hbd j
        omega
      have hsum_all := hv₀_sum
      rw [Fin.sum_univ_four] at hsum_all
      match i₀ with
      | 0 =>
          have h1 := hodd 1 (by decide)
          have h2 := hodd 2 (by decide)
          have h3 := hodd 3 (by decide)
          omega
      | 1 =>
          have h0 := hodd 0 (by decide)
          have h2 := hodd 2 (by decide)
          have h3 := hodd 3 (by decide)
          omega
      | 2 =>
          have h0 := hodd 0 (by decide)
          have h1 := hodd 1 (by decide)
          have h3 := hodd 3 (by decide)
          omega
      | 3 =>
          have h0 := hodd 0 (by decide)
          have h1 := hodd 1 (by decide)
          have h2 := hodd 2 (by decide)
          omega
    obtain ⟨j₃, hj₃0, hj₃_2⟩ := hex2
    have hpair : ∃ a b : Fin 4, a ≠ i₀ ∧ a ≠ j₃ ∧ b ≠ i₀ ∧ b ≠ j₃ ∧ a ≠ b := by
      match i₀, j₃ with
      | 0, 1 => exact ⟨2, 3, by decide, by decide, by decide, by decide, by decide⟩
      | 0, 2 => exact ⟨1, 3, by decide, by decide, by decide, by decide, by decide⟩
      | 0, 3 => exact ⟨1, 2, by decide, by decide, by decide, by decide, by decide⟩
      | 1, 0 => exact ⟨2, 3, by decide, by decide, by decide, by decide, by decide⟩
      | 1, 2 => exact ⟨0, 3, by decide, by decide, by decide, by decide, by decide⟩
      | 1, 3 => exact ⟨0, 2, by decide, by decide, by decide, by decide, by decide⟩
      | 2, 0 => exact ⟨1, 3, by decide, by decide, by decide, by decide, by decide⟩
      | 2, 1 => exact ⟨0, 3, by decide, by decide, by decide, by decide, by decide⟩
      | 2, 3 => exact ⟨0, 1, by decide, by decide, by decide, by decide, by decide⟩
      | 3, 0 => exact ⟨1, 2, by decide, by decide, by decide, by decide, by decide⟩
      | 3, 1 => exact ⟨0, 2, by decide, by decide, by decide, by decide, by decide⟩
      | 3, 2 => exact ⟨0, 1, by decide, by decide, by decide, by decide, by decide⟩
      | 0, 0 | 1, 1 | 2, 2 | 3, 3 => exact absurd rfl hj₃0
    obtain ⟨a, b, ha0, ha3, hb0, hb3, hab⟩ := hpair
    let f : Fin 4 → Fin 4 := ![i₀, a, b, j₃]
    have hfinj : Function.Injective f := by
      intro x y hxy
      match x, y with
      | 0, 0 | 1, 1 | 2, 2 | 3, 3 => rfl
      | 0, 1 => exact absurd hxy ha0.symm
      | 1, 0 => exact absurd hxy ha0
      | 0, 2 => exact absurd hxy hb0.symm
      | 2, 0 => exact absurd hxy hb0
      | 0, 3 => exact absurd hxy hj₃0.symm
      | 3, 0 => exact absurd hxy hj₃0
      | 1, 2 => exact absurd hxy hab
      | 2, 1 => exact absurd hxy hab.symm
      | 1, 3 => exact absurd hxy ha3
      | 3, 1 => exact absurd hxy ha3.symm
      | 2, 3 => exact absurd hxy hb3
      | 3, 2 => exact absurd hxy hb3.symm
    let σ : Equiv.Perm (Fin 4) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
    have hsum_σ : v₀ i₀ + v₀ a + v₀ b + v₀ j₃ = 0 := by
      have h := Equiv.sum_comp σ v₀
      rw [hv₀_sum, Fin.sum_univ_four] at h
      exact h
    have hv_a : v₀ a = if v₀ j₃ = 2 then -1 else 1 := by
      have ha_ne := hex0 a ha0; have hb_ne := hex0 b hb0
      have hba := hbd a; have hbb := hbd b
      rcases hj₃_2 with h | h <;> simp [h] <;> omega
    have hv_b : v₀ b = if v₀ j₃ = 2 then -1 else 1 := by
      have ha_ne := hex0 a ha0; have hb_ne := hex0 b hb0
      have hba := hbd a; have hbb := hbd b
      rcases hj₃_2 with h | h <;> simp [h] <;> omega
    refine ⟨σ, Or.inl fun p hp => ?_⟩
    have hp0 := parallel_of_diffRank_le_one hr1 hp₀ hp j₃ i₀
    have hp1 := parallel_of_diffRank_le_one hr1 hp₀ hp j₃ a
    have hp2 := parallel_of_diffRank_le_one hr1 hp₀ hp j₃ b
    change v₀ j₃ * (((p.1.1 i₀).1 : ℤ) - ((p.2.1 i₀).1 : ℤ)) =
      v₀ i₀ * (((p.1.1 j₃).1 : ℤ) - ((p.2.1 j₃).1 : ℤ)) at hp0
    change v₀ j₃ * (((p.1.1 a).1 : ℤ) - ((p.2.1 a).1 : ℤ)) =
      v₀ a * (((p.1.1 j₃).1 : ℤ) - ((p.2.1 j₃).1 : ℤ)) at hp1
    change v₀ j₃ * (((p.1.1 b).1 : ℤ) - ((p.2.1 b).1 : ℤ)) =
      v₀ b * (((p.1.1 j₃).1 : ℤ) - ((p.2.1 j₃).1 : ℤ)) at hp2
    let x := permCw4 σ p.1
    let y := permCw4 σ p.2
    have hx_sum : (x.1 0).1 + (x.1 1).1 + (x.1 2).1 + (x.1 3).1 = 2 := by
      simpa [Fin.sum_univ_four, add_assoc] using (Finset.mem_filter.mp x.2).2
    have hy_sum : (y.1 0).1 + (y.1 1).1 + (y.1 2).1 + (y.1 3).1 = 2 := by
      simpa [Fin.sum_univ_four, add_assoc] using (Finset.mem_filter.mp y.2).2
    have hw0 : ((x.1 0).1 : ℤ) = ((y.1 0).1 : ℤ) := by
      have : v₀ j₃ ≠ 0 := by rcases hj₃_2 with h | h <;> omega
      rw [hv₀_i₀, zero_mul] at hp0
      have h0 := (mul_eq_zero.mp hp0).resolve_left this
      change ((p.1.1 i₀).1 : ℤ) = ((p.2.1 i₀).1 : ℤ); omega
    have hw1 : 2 * (((x.1 1).1 : ℤ) - ((y.1 1).1 : ℤ)) =
        -(((x.1 3).1 : ℤ) - ((y.1 3).1 : ℤ)) := by
      rcases hj₃_2 with h | h <;> simp only [h, ↓reduceIte] at hv_a hp1
      · rw [hv_a] at hp1
        change 2 * (((p.1.1 a).1 : ℤ) - ((p.2.1 a).1 : ℤ)) =
          -(((p.1.1 j₃).1 : ℤ) - ((p.2.1 j₃).1 : ℤ))
        linarith
      · have hne : (-2 : ℤ) ≠ 2 := by decide
        simp only [hne, ↓reduceIte] at hv_a
        rw [hv_a] at hp1
        change 2 * (((p.1.1 a).1 : ℤ) - ((p.2.1 a).1 : ℤ)) =
          -(((p.1.1 j₃).1 : ℤ) - ((p.2.1 j₃).1 : ℤ))
        linarith
    have hw2 : 2 * (((x.1 2).1 : ℤ) - ((y.1 2).1 : ℤ)) =
        -(((x.1 3).1 : ℤ) - ((y.1 3).1 : ℤ)) := by
      rcases hj₃_2 with h | h <;> simp only [h, ↓reduceIte] at hv_b hp2
      · rw [hv_b] at hp2
        change 2 * (((p.1.1 b).1 : ℤ) - ((p.2.1 b).1 : ℤ)) =
          -(((p.1.1 j₃).1 : ℤ) - ((p.2.1 j₃).1 : ℤ))
        linarith
      · have hne : (-2 : ℤ) ≠ 2 := by decide
        simp only [hne, ↓reduceIte] at hv_b
        rw [hv_b] at hp2
        change 2 * (((p.1.1 b).1 : ℤ) - ((p.2.1 b).1 : ℤ)) =
          -(((p.1.1 j₃).1 : ℤ) - ((p.2.1 j₃).1 : ℤ))
        linarith
    have hx0 := (x.1 0).2; have hx1 := (x.1 1).2; have hx2 := (x.1 2).2; have hx3 := (x.1 3).2
    have hy0 := (y.1 0).2; have hy1 := (y.1 1).2; have hy2 := (y.1 2).2; have hy3 := (y.1 3).2
    by_cases heq3 : (x.1 3).1 = (y.1 3).1
    · left
      change x = y
      exact Subtype.ext (funext fun j => match j with
        | 0 => Fin.ext (by omega)
        | 1 => Fin.ext (by omega)
        | 2 => Fin.ext (by omega)
        | 3 => Fin.ext (by omega))
    · by_cases hlt3 : (x.1 3).1 < (y.1 3).1
      · right; left
        change x = p0110 ∧ y = p0002
        exact ⟨Subtype.ext (funext fun j => match j with
          | 0 => Fin.ext (by change (x.1 0).1 = 0; omega)
          | 1 => Fin.ext (by change (x.1 1).1 = 1; omega)
          | 2 => Fin.ext (by change (x.1 2).1 = 1; omega)
          | 3 => Fin.ext (by change (x.1 3).1 = 0; omega)),
          Subtype.ext (funext fun j => match j with
          | 0 => Fin.ext (by change (y.1 0).1 = 0; omega)
          | 1 => Fin.ext (by change (y.1 1).1 = 0; omega)
          | 2 => Fin.ext (by change (y.1 2).1 = 0; omega)
          | 3 => Fin.ext (by change (y.1 3).1 = 2; omega))⟩
      · right; right
        change x = p0002 ∧ y = p0110
        exact ⟨Subtype.ext (funext fun j => match j with
          | 0 => Fin.ext (by change (x.1 0).1 = 0; omega)
          | 1 => Fin.ext (by change (x.1 1).1 = 0; omega)
          | 2 => Fin.ext (by change (x.1 2).1 = 0; omega)
          | 3 => Fin.ext (by change (x.1 3).1 = 2; omega)),
          Subtype.ext (funext fun j => match j with
          | 0 => Fin.ext (by change (y.1 0).1 = 0; omega)
          | 1 => Fin.ext (by change (y.1 1).1 = 1; omega)
          | 2 => Fin.ext (by change (y.1 2).1 = 1; omega)
          | 3 => Fin.ext (by change (y.1 3).1 = 0; omega))⟩

/-- **Corollary C.8 (`cor:mu-equals-marginal`)**: for every `γ ∈ [0, 1/4]`, every non-diagonal
relation `R ∈ ℛ_{Φ_4}`, and every feasible pair distribution `Q` on `R` with all `8` coordinate
marginals equal to `cw4MargDist γ`,
`(H(Q) - H(P^*)) / r_α(R) ≤ (H(P^*) - H(α, β, γ)) / 2`.
Equivalently, `μ(γ) = H(1/2 + γ, 1/2 - 2γ, γ)`. -/
theorem cor_mu_equals_marginal {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1 / 4)
    (R : Finset (cwOuterSupport 4 × cwOuterSupport 4))
    (hR : IsNonDiagRel (cwOuterSupport 4) R)
    (Q : cwOuterSupport 4 × cwOuterSupport 4 → ℝ) (hQ : IsProbDist Q)
    (hQsupp : ∀ p ∉ R, Q p = 0)
    (hm1 : ∀ j : Fin 4, ∀ b : Fin 3, (∑ p with p.1.1 j = b, Q p) = cw4MargDist γ b)
    (hm2 : ∀ j : Fin 4, ∀ b : Fin 3, (∑ p with p.2.1 j = b, Q p) = cw4MargDist γ b) :
    (shannonEntropy Q - shannonEntropy (cw4MaxEntDist γ)) /
        (diffRank (cwTightMap 4) R : ℝ) ≤
      (shannonEntropy (cw4MaxEntDist γ) - shannonEntropy (cw4MargDist γ)) / 2 := by
  have hr_ge1 : 1 ≤ diffRank (cwTightMap 4) R :=
    one_le_diffRank_of_tight (cwOuterSupport_isTight (by decide)) hR.1
  by_cases hr2 : 2 ≤ diffRank (cwTightMap 4) R
  · obtain ⟨_, i₀, hi₀⟩ := hR
    have hsub := shannonEntropy_cond_subadd hQ (fun x : cwOuterSupport 4 => x.1 i₀)
      (fun y : cwOuterSupport 4 => y.1 i₀)
      fun x y hne => hi₀ (x, y) (by by_contra hnot; exact hne (hQsupp (x, y) hnot))
    let Q₁ : cwOuterSupport 4 → ℝ := fun x => ∑ y, Q (x, y)
    let Q₂ : cwOuterSupport 4 → ℝ := fun y => ∑ x, Q (x, y)
    have hQ₁_prob : IsProbDist Q₁ := ⟨fun x => Finset.sum_nonneg fun y _ => hQ.1 (x, y), by
      dsimp only [Q₁]; rw [← Fintype.sum_prod_type]; exact hQ.2⟩
    have hQ₂_prob : IsProbDist Q₂ := ⟨fun y => Finset.sum_nonneg fun x _ => hQ.1 (x, y), by
      dsimp only [Q₂]; rw [← Fintype.sum_prod_type_right]; exact hQ.2⟩
    have hQ₁_marg : ∀ j b, (∑ x with x.1 j = b, Q₁ x) = cw4MargDist γ b := fun j b => by
      dsimp only [Q₁]
      rw [← hm1 j b, Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
    have hQ₂_marg : ∀ j b, (∑ y with y.1 j = b, Q₂ y) = cw4MargDist γ b := fun j b => by
      dsimp only [Q₂]
      rw [← hm2 j b, Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun y _ => by split_ifs <;> simp
    have h1 := shannonEntropy_le_cw4MaxEnt hγ0 hγ1 hQ₁_prob hQ₁_marg
    have h2 := shannonEntropy_le_cw4MaxEnt hγ0 hγ1 hQ₂_prob hQ₂_marg
    have hZ : (fun z : Fin 3 => ∑ x with x.1 i₀ = z, Q₁ x) = cw4MargDist γ :=
      funext fun b => hQ₁_marg i₀ b
    rw [hZ] at hsub
    have hnum : shannonEntropy Q - shannonEntropy (cw4MaxEntDist γ) ≤
        shannonEntropy (cw4MaxEntDist γ) - shannonEntropy (cw4MargDist γ) := by linarith
    have hnonneg : 0 ≤ shannonEntropy (cw4MaxEntDist γ) - shannonEntropy (cw4MargDist γ) := by
      have hmap := shannonEntropy_map_le (cw4MaxEntDist_isProbDist hγ0 hγ1)
        (fun x : cwOuterSupport 4 => x.1 0)
      have hfeq : (fun b : Fin 3 => ∑ x : cwOuterSupport 4 with x.1 0 = b, cw4MaxEntDist γ x) =
          cw4MargDist γ := by
        funext b
        rw [Finset.sum_filter, sum_cwOuterSupport4]
        obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := cw4MaxEntDist_eval γ
        rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10]
        fin_cases b <;> simp [cw4MargDist_eq] <;> ring
      rw [hfeq] at hmap; linarith
    have hr_real : (2 : ℝ) ≤ (diffRank (cwTightMap 4) R : ℝ) := by exact_mod_cast hr2
    calc (shannonEntropy Q - shannonEntropy (cw4MaxEntDist γ)) /
            (diffRank (cwTightMap 4) R : ℝ)
        ≤ (shannonEntropy (cw4MaxEntDist γ) - shannonEntropy (cw4MargDist γ)) /
            (diffRank (cwTightMap 4) R : ℝ) := div_le_div_of_nonneg_right hnum (by linarith)
      _ ≤ (shannonEntropy (cw4MaxEntDist γ) - shannonEntropy (cw4MargDist γ)) / 2 :=
          div_le_div_of_nonneg_left hnonneg (by norm_num) hr_real
  · have hr_eq1 : diffRank (cwTightMap 4) R = 1 := by omega
    rw [hr_eq1, Nat.cast_one, div_one]
    obtain ⟨σ, hcls⟩ := rank1_cw4_perm_classify hR (le_of_eq hr_eq1)
    let e : (cwOuterSupport 4 × cwOuterSupport 4) ≃ (cwOuterSupport 4 × cwOuterSupport 4) :=
      Equiv.prodCongr (permCw4 σ) (permCw4 σ)
    let Q' : cwOuterSupport 4 × cwOuterSupport 4 → ℝ := fun p => Q (e.symm p)
    have hQ'_prob : IsProbDist Q' := ⟨fun p => hQ.1 (e.symm p), by
      dsimp only [Q']; rw [Equiv.sum_comp e.symm]; exact hQ.2⟩
    have hQ'_ent : shannonEntropy Q' = shannonEntropy Q := by
      rw [shannonEntropy_eq_sum, shannonEntropy_eq_sum]
      exact Equiv.sum_comp e.symm fun p => -(Q p * Real.logb 2 (Q p))
    have hQ'_m1 : ∀ j : Fin 4, ∀ b : Fin 3, (∑ p with p.1.1 j = b, Q' p) = cw4MargDist γ b := by
      intro j b
      rw [← hm1 (σ j) b, Finset.sum_filter, Finset.sum_filter]
      have hcond : ∀ p : cwOuterSupport 4 × cwOuterSupport 4,
          (if p.1.1 j = b then Q' p else 0) =
            if (e.symm p).1.1 (σ j) = b then Q (e.symm p) else 0 := fun p => by
        simp [Q', e, permCw4]
      simp_rw [hcond]
      exact Equiv.sum_comp e.symm fun p => if p.1.1 (σ j) = b then Q p else 0
    have hQ'_m2 : ∀ j : Fin 4, ∀ b : Fin 3, (∑ p with p.2.1 j = b, Q' p) = cw4MargDist γ b := by
      intro j b
      rw [← hm2 (σ j) b, Finset.sum_filter, Finset.sum_filter]
      have hcond : ∀ p : cwOuterSupport 4 × cwOuterSupport 4,
          (if p.2.1 j = b then Q' p else 0) =
            if (e.symm p).2.1 (σ j) = b then Q (e.symm p) else 0 := fun p => by
        simp [Q', e, permCw4]
      simp_rw [hcond]
      exact Equiv.sum_comp e.symm fun p => if p.2.1 (σ j) = b then Q p else 0
    have hbound : shannonEntropy (cw4MargDist γ) ≤
        3 * shannonEntropy (cw4MaxEntDist γ) - 2 * shannonEntropy Q' := by
      rcases hcls with hR2_cls | hR3_cls
      · refine lem_FR2_ge_marginal hγ0 hγ1 hQ'_prob (fun x y hne => ?_) hQ'_m1
        have hmem : e.symm (x, y) ∈ R := by
          by_contra hnot; exact hne (hQsupp (e.symm (x, y)) hnot)
        have h1 := hR2_cls (e.symm (x, y)) hmem
        simpa [e] using h1
      · refine lem_FR3_full_ge_marginal hγ0 hγ1 hQ'_prob (fun x y hne => ?_) hQ'_m1 hQ'_m2
        have hmem : e.symm (x, y) ∈ R := by
          by_contra hnot; exact hne (hQsupp (e.symm (x, y)) hnot)
        have h1 := hR3_cls (e.symm (x, y)) hmem
        simpa [e] using h1
    rw [hQ'_ent] at hbound
    linarith

end

end Papers.arxiv_2602_11975
