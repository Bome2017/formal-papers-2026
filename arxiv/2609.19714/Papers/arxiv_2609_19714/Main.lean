module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dylan J. Altschuler, "Improved Algorithms
   for Beck--Fiala with Bounded Sets", arXiv:2609.19714 (v1), https://arxiv.org/abs/2609.19714.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_19714.Bootstrap
public import Papers.arxiv_2609_19714.BootstrapBounds
public import Papers.arxiv_2609_19714.PartialRounding

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Main Discrepancy Theorems (`thm:main`), Hereditary Extensions, `cor:sqrt`, and Complexity

This module derives the main algorithmic discrepancy bounds, hereditary discrepancy extensions,
exponential-row-size corollary, and retry/subproblem complexity estimates in Sections 1 and 2 of
Dylan J. Altschuler's paper *"Improved Algorithms for Beck--Fiala with Bounded Sets"*
(`arXiv:2609.19714v1`):

1. **Top-level samplers (`fixedDepthRoundPMF`, `uniformRoundPMF`)**: combine `bootstrapRecPMF`
   with the Beck--Fiala fallback outside the bootstrapping regime to establish
   `fixedDepthRoundPMF_spec` and `uniformRoundPMF_spec`.
2. **Main theorem (`thm_main_fixed`, `thm_main_uniform`, `thm_main`)**: fixed-depth bound
   `eq:fixed` (generalized to all `k : ℕ`) and universal-constant bound `eq:uniform` for any
   `z ∈ [-1, 1]^n`, together with `matrixDiscrepancy` (`z = 0`) and hereditary discrepancy
   extensions (`matrixHereditaryDiscrepancy_fixed_le`, `matrixHereditaryDiscrepancy_uniform_le`).
3. **Corollary `cor:sqrt` (`cor_sqrt`)**: user-friendly hereditary discrepancy bounds when each
   row has at most `exp (a * √d)` nonzero entries (generalized to all `j : ℕ`), plus Section 2
   subproblem count (`sum_card_inducedComponent_le`, `card_nonempty_inducedComponents_le`) and
   geometric retry tail/overhead bounds (`retry_tail_and_expected_overhead`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2609_19714

open scoped Discrepancy Matrix

/-! ### Fallback Comparison Helpers -/

section Helpers

private lemma norm_mulVec_zero_cols {m : ℕ} (A : Matrix (Fin m) (Fin 0) ℝ) (v : Fin 0 → ℝ) :
    ‖A *ᵥ v‖ = 0 := by
  have h0 : A *ᵥ v = 0 := by
    ext i
    simp [Matrix.mulVec, dotProduct]
  rw [h0, norm_zero]

private lemma two_mul_le_fallback_fixed_uni {d s : ℝ} {n k : ℕ}
    (hd1 : 1 ≤ d) (hs1 : 1 ≤ s)
    (hfb : ¬ (d₀_val ≤ d ∧ bootstrapB C_val c_tail_val d s ≤ c₀_val * d)) :
    2 * d ≤ bootstrapFixedConst C_val c_tail_val k *
      (√d + (d * (Real.log (2 * s) + iterLog (k + 1) (n : ℝ))) ^ (1 / 3 : ℝ)) ∧
    2 * d ≤ bootstrapUniformConst C_val c_tail_val *
      (√d + (d * Real.log (2 * s)) ^ (1 / 3 : ℝ)) * (1 + (iterLogStar n : ℝ)) := by
  have h1000 := thousand_le_bootstrapConst
  have hC0 : 0 ≤ C_val := by rw [C_val_def]; norm_num
  have hC_ge : (250 : ℝ) ≤ C_val := by rw [C_val_def]
  have hsqrt : 1 ≤ √d := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have hlog2s : 0 ≤ Real.log (2 * s) := Real.log_nonneg (by linarith)
  have hiter : 0 ≤ iterLog (k + 1) (n : ℝ) := iterLog_nonneg (Nat.cast_nonneg n)
  have hconst_pos : 0 ≤ bootstrapConst C_val c_tail_val := by linarith
  have hfixed_ge_uni : bootstrapUniformConst C_val c_tail_val ≤
      bootstrapFixedConst C_val c_tail_val k := by
    rw [bootstrapUniformConst_def, bootstrapFixedConst_def]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by
      linarith [show (0 : ℝ) ≤ (k : ℝ) from Nat.cast_nonneg k]
    have hprod : 3 * C_val ≤ 3 * C_val * ((k : ℝ) + 1) := by nlinarith
    exact mul_le_mul_of_nonneg_right hprod hconst_pos
  have hlog_le : (d * Real.log (2 * s)) ^ (1 / 3 : ℝ) ≤
      (d * (Real.log (2 * s) + iterLog (k + 1) (n : ℝ))) ^ (1 / 3 : ℝ) :=
    Real.rpow_le_rpow (mul_nonneg (by linarith) hlog2s)
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hiter) (by linarith)) (by norm_num)
  by_cases hd0 : d₀_val ≤ d
  · have hlt : c₀_val * d < bootstrapB C_val c_tail_val d s :=
      lt_of_not_ge fun hle ↦ hfb ⟨hd0, hle⟩
    rw [c₀_val_def, one_mul] at hlt
    have hB_le : bootstrapB C_val c_tail_val d s ≤
        3 * bootstrapConst C_val c_tail_val * (√d + (d * Real.log (2 * s)) ^ (1 / 3 : ℝ)) := by
      have hlogd : 0 ≤ Real.log d := Real.log_nonneg hd1
      have hsub1 : (d * Real.log (2 * d * s)) ^ (1 / 3 : ℝ) ≤
          (d * Real.log d) ^ (1 / 3 : ℝ) + (d * Real.log (2 * s)) ^ (1 / 3 : ℝ) := by
        set u := (d * Real.log d) ^ (1 / 3 : ℝ)
        set v := (d * Real.log (2 * s)) ^ (1 / 3 : ℝ)
        have hu : 0 ≤ u := Real.rpow_nonneg (mul_nonneg (by linarith) hlogd) _
        have hv : 0 ≤ v := Real.rpow_nonneg (mul_nonneg (by linarith) hlog2s) _
        have hu3 : u ^ 3 = d * Real.log d := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (mul_nonneg (by linarith) hlogd)]; norm_num
        have hv3 : v ^ 3 = d * Real.log (2 * s) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (mul_nonneg (by linarith) hlog2s)]; norm_num
        have hmul_eq : d * Real.log (2 * d * s) = d * Real.log d + d * Real.log (2 * s) := by
          rw [show 2 * d * s = d * (2 * s) by ring, Real.log_mul (by linarith) (by linarith),
            mul_add]
        have hcube : d * Real.log d + d * Real.log (2 * s) ≤ (u + v) ^ 3 := by
          rw [← hu3, ← hv3]; nlinarith [sq_nonneg u, sq_nonneg v]
        rw [hmul_eq]
        exact (Real.rpow_le_rpow (add_nonneg (mul_nonneg (by linarith) hlogd)
          (mul_nonneg (by linarith) hlog2s)) hcube (by norm_num)).trans_eq
          (by rw [← Real.rpow_natCast, ← Real.rpow_mul (add_nonneg hu hv)]; norm_num)
      have hsub2 : (d * Real.log d) ^ (1 / 3 : ℝ) ≤ 2 * √d :=
        (Real.rpow_le_rpow (mul_nonneg (by linarith) hlogd)
          (mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) (by linarith)) (by linarith))
          (by norm_num)).trans (d_mul_log_two_mul_rpow_le hd1)
      have hrpow_nn : 0 ≤ (d * Real.log (2 * s)) ^ (1 / 3 : ℝ) := by positivity
      rw [bootstrapB_def]
      calc bootstrapConst C_val c_tail_val * (√d + (d * Real.log (2 * d * s)) ^ (1 / 3 : ℝ))
          ≤ bootstrapConst C_val c_tail_val * (3 * (√d + (d * Real.log (2 * s)) ^ (1 / 3 : ℝ))) :=
            mul_le_mul_of_nonneg_left (by linarith) hconst_pos
        _ = 3 * bootstrapConst C_val c_tail_val * (√d + (d * Real.log (2 * s)) ^ (1 / 3 : ℝ)) := by
            ring
    have h2_le_C : (2 : ℝ) ≤ C_val := by linarith
    have huni_base : 2 * d ≤ bootstrapUniformConst C_val c_tail_val *
        (√d + (d * Real.log (2 * s)) ^ (1 / 3 : ℝ)) := by
      rw [bootstrapUniformConst_def]
      calc 2 * d ≤ C_val * d := mul_le_mul_of_nonneg_right h2_le_C (by linarith)
        _ ≤ C_val * bootstrapB C_val c_tail_val d s := mul_le_mul_of_nonneg_left hlt.le hC0
        _ ≤ C_val * (3 * bootstrapConst C_val c_tail_val *
              (√d + (d * Real.log (2 * s)) ^ (1 / 3 : ℝ))) :=
            mul_le_mul_of_nonneg_left hB_le hC0
        _ = 3 * C_val * bootstrapConst C_val c_tail_val *
              (√d + (d * Real.log (2 * s)) ^ (1 / 3 : ℝ)) := by ring
    have hls : (1 : ℝ) ≤ 1 + (iterLogStar n : ℝ) := by
      linarith [show (0 : ℝ) ≤ (iterLogStar n : ℝ) from Nat.cast_nonneg _]
    have hterm_nn : 0 ≤ bootstrapUniformConst C_val c_tail_val *
        (√d + (d * Real.log (2 * s)) ^ (1 / 3 : ℝ)) := by
      have := bootstrapUniformConst_pos (C_alg := C_val) (c_tail := c_tail_val)
        (by rw [C_val_def]; norm_num)
      positivity
    have huni : 2 * d ≤ bootstrapUniformConst C_val c_tail_val *
        (√d + (d * Real.log (2 * s)) ^ (1 / 3 : ℝ)) * (1 + (iterLogStar n : ℝ)) :=
      huni_base.trans (le_mul_of_one_le_right hterm_nn hls)
    have hfix : 2 * d ≤ bootstrapFixedConst C_val c_tail_val k *
        (√d + (d * (Real.log (2 * s) + iterLog (k + 1) (n : ℝ))) ^ (1 / 3 : ℝ)) := by
      refine huni_base.trans (mul_le_mul hfixed_ge_uni (add_le_add le_rfl hlog_le)
        (by positivity) ?_)
      exact (bootstrapFixedConst_pos (C_alg := C_val) (c_tail := c_tail_val)
        (by rw [C_val_def]; norm_num) k).le
    exact ⟨hfix, huni⟩
  · rw [d₀_val_def, not_le] at hd0
    have huni_num : 750000 ≤ bootstrapUniformConst C_val c_tail_val := by
      rw [bootstrapUniformConst_def]
      nlinarith
    have hfix_num : 750000 ≤ bootstrapFixedConst C_val c_tail_val k := huni_num.trans hfixed_ge_uni
    have hfac1 : 1 ≤ √d + (d * Real.log (2 * s)) ^ (1 / 3 : ℝ) :=
      le_add_of_le_of_nonneg hsqrt (Real.rpow_nonneg (mul_nonneg (by linarith) hlog2s) _)
    have hfac2 : 1 ≤ √d + (d * (Real.log (2 * s) + iterLog (k + 1) (n : ℝ))) ^ (1 / 3 : ℝ) :=
      le_add_of_le_of_nonneg hsqrt
        (Real.rpow_nonneg (mul_nonneg (by linarith) (add_nonneg hlog2s hiter)) _)
    have hls : (1 : ℝ) ≤ 1 + (iterLogStar n : ℝ) := by
      linarith [show (0 : ℝ) ≤ (iterLogStar n : ℝ) from Nat.cast_nonneg _]
    have hfix : 2 * d ≤ bootstrapFixedConst C_val c_tail_val k *
        (√d + (d * (Real.log (2 * s) + iterLog (k + 1) (n : ℝ))) ^ (1 / 3 : ℝ)) := by
      nlinarith
    have huni : 2 * d ≤ bootstrapUniformConst C_val c_tail_val *
        (√d + (d * Real.log (2 * s)) ^ (1 / 3 : ℝ)) * (1 + (iterLogStar n : ℝ)) := by
      have h1 : 750000 ≤ bootstrapUniformConst C_val c_tail_val *
          (√d + (d * Real.log (2 * s)) ^ (1 / 3 : ℝ)) := by nlinarith
      nlinarith
    exact ⟨hfix, huni⟩

end Helpers

/-! ### Main Theorem (`thm:main`), Hereditary Discrepancy, `cor:sqrt`, and Algorithmic Complexity -/

section MainTheorems

/-- Randomized fixed-depth rounding `PMF` achieving `eq:fixed` at depth `k`: runs `bootstrapRecPMF`
when `1 ≤ n`, `1 ≤ s`, `d₀_val ≤ d`, `bootstrapB ≤ c₀_val * d`, and the fixed-depth target is
at most `d`; otherwise runs `Discrepancy.beckFialaRound`. -/
noncomputable def fixedDepthRoundPMF {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d s : ℝ) (z : Fin n → ℝ) (k : ℕ) : PMF (Discrepancy.SignVec (Fin n)) :=
  @dite _ (1 ≤ n ∧ 1 ≤ s ∧ d₀_val ≤ d ∧ bootstrapB C_val c_tail_val d s ≤ c₀_val * d ∧
      √d + (d * (Real.log (2 * s) + iterLog (k + 1) (n : ℝ))) ^ (1 / 3 : ℝ) ≤ d)
    (Classical.propDecidable _)
    (fun _ ↦ bootstrapRecPMF k A d s z)
    (fun _ ↦ PMF.pure ⟨Discrepancy.beckFialaRound A d z,
      Discrepancy.beckFialaRound_isSignVector A d z⟩)

/-- Definitional formula for `fixedDepthRoundPMF`. -/
theorem fixedDepthRoundPMF_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d s : ℝ) (z : Fin n → ℝ) (k : ℕ)
    [Decidable (1 ≤ n ∧ 1 ≤ s ∧ d₀_val ≤ d ∧ bootstrapB C_val c_tail_val d s ≤ c₀_val * d ∧
      √d + (d * (Real.log (2 * s) + iterLog (k + 1) (n : ℝ))) ^ (1 / 3 : ℝ) ≤ d)] :
    fixedDepthRoundPMF A d s z k =
      if 1 ≤ n ∧ 1 ≤ s ∧ d₀_val ≤ d ∧ bootstrapB C_val c_tail_val d s ≤ c₀_val * d ∧
          √d + (d * (Real.log (2 * s) + iterLog (k + 1) (n : ℝ))) ^ (1 / 3 : ℝ) ≤ d
      then bootstrapRecPMF k A d s z
      else PMF.pure ⟨Discrepancy.beckFialaRound A d z,
        Discrepancy.beckFialaRound_isSignVector A d z⟩ := by
  dsimp [fixedDepthRoundPMF]; congr!

/-- Every sign vector in `(fixedDepthRoundPMF A d s z k).support` satisfies `eq:fixed` with
constant `bootstrapFixedConst C_val c_tail_val k`. -/
theorem fixedDepthRoundPMF_spec {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {d s : ℝ} {z : Fin n → ℝ} (k : ℕ)
    (hd1 : 1 ≤ d) (hs1 : 1 ≤ s) (hA : ∀ i j, |A i j| ≤ 1)
    (hd_col : ∀ j : Fin n, (colSupportCard A j : ℝ) ≤ d)
    (hs_row : ∀ i : Fin m, (rowSupportCard A i : ℝ) ≤ s) (hz : ∀ j : Fin n, |z j| ≤ 1) :
    ∀ χ ∈ (fixedDepthRoundPMF A d s z k).support,
      ‖A *ᵥ ((χ : Fin n → ℝ) - z)‖ ≤
        bootstrapFixedConst C_val c_tail_val k *
          min d (√d + (d * (Real.log (2 * s) + iterLog (k + 1) (n : ℝ))) ^ (1 / 3 : ℝ)) := by
  classical
  have hC0 : 0 ≤ C_val := by rw [C_val_def]; norm_num
  have hC_pos : 0 < C_val := by rw [C_val_def]; norm_num
  have hCk_pos := bootstrapFixedConst_pos (C_alg := C_val) (c_tail := c_tail_val) hC_pos k
  have hCk_ge2 : (2 : ℝ) ≤ bootstrapFixedConst C_val c_tail_val k := by
    have h1000 : 1000 ≤ bootstrapConst C_val c_tail_val := thousand_le_bootstrapConst
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by
      linarith [show (0 : ℝ) ≤ (k : ℝ) from Nat.cast_nonneg k]
    have hC_ge : (250 : ℝ) ≤ C_val := by rw [C_val_def]
    have h3C : (2 : ℝ) ≤ 3 * C_val * ((k : ℝ) + 1) := by nlinarith
    rw [bootstrapFixedConst_def]
    nlinarith
  rw [fixedDepthRoundPMF_def]
  split_ifs with h
  · intro χ hχ
    have hrec := bootstrapRecPMF_spec k hA hd1 hs1 hd_col hs_row hz χ hχ
    have herr := fixed_depth_error_le (C_alg := C_val) (c_tail := c_tail_val) hC0 hd1 hs1 h.1 k
    rw [min_eq_right h.2.2.2.2]
    exact hrec.trans herr
  · intro χ hχ
    rw [PMF.mem_support_pure_iff] at hχ
    subst hχ
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [norm_mulVec_zero_cols]
      have hlog : 0 ≤ Real.log (2 * s) := Real.log_nonneg (by linarith)
      have hiter : 0 ≤ iterLog (k + 1) ((0 : ℕ) : ℝ) := iterLog_nonneg (by norm_num)
      have hr : 0 ≤ min d (√d + (d * (Real.log (2 * s) +
          iterLog (k + 1) ((0 : ℕ) : ℝ))) ^ (1 / 3 : ℝ)) :=
        le_min (by linarith) (by positivity)
      exact mul_nonneg hCk_pos.le hr
    · have hd_abs : ∀ j : Fin n, absColSum A j ≤ d :=
        fun j ↦ absColSum_le_of_colSupportCard_le hA (hd_col j)
      have hbf : ‖A *ᵥ ((⟨Discrepancy.beckFialaRound A d z,
          Discrepancy.beckFialaRound_isSignVector A d z⟩ : Discrepancy.SignVec (Fin n)) - z)‖ ≤
          2 * d := (beckFiala_rounding A (by linarith) hd_abs hz).2.1
      have h2d_le_d : 2 * d ≤ bootstrapFixedConst C_val c_tail_val k * d :=
        mul_le_mul_of_nonneg_right hCk_ge2 (by linarith)
      rw [mul_min_of_nonneg _ _ hCk_pos.le]
      refine le_min (hbf.trans h2d_le_d) ?_
      by_cases hfb : d₀_val ≤ d ∧ bootstrapB C_val c_tail_val d s ≤ c₀_val * d
      · have hd_lt : d < √d + (d * (Real.log (2 * s) +
            iterLog (k + 1) (n : ℝ))) ^ (1 / 3 : ℝ) :=
          lt_of_not_ge fun hle ↦ h ⟨hn, hs1, hfb.1, hfb.2, hle⟩
        exact hbf.trans (h2d_le_d.trans (mul_le_mul_of_nonneg_left hd_lt.le hCk_pos.le))
      · exact hbf.trans (two_mul_le_fallback_fixed_uni hd1 hs1 hfb).1

/-- Randomized uniform-depth rounding `PMF` achieving `eq:uniform` at depth `iterLogStar n`. -/
noncomputable def uniformRoundPMF {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d s : ℝ) (z : Fin n → ℝ) : PMF (Discrepancy.SignVec (Fin n)) :=
  @dite _ (1 ≤ n ∧ 1 ≤ s ∧ d₀_val ≤ d ∧ bootstrapB C_val c_tail_val d s ≤ c₀_val * d ∧
      (√d + (d * Real.log (2 * s)) ^ (1 / 3 : ℝ)) * (1 + (iterLogStar n : ℝ)) ≤ d)
    (Classical.propDecidable _)
    (fun _ ↦ bootstrapRecPMF (iterLogStar n) A d s z)
    (fun _ ↦ PMF.pure ⟨Discrepancy.beckFialaRound A d z,
      Discrepancy.beckFialaRound_isSignVector A d z⟩)

/-- Definitional formula for `uniformRoundPMF`. -/
theorem uniformRoundPMF_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d s : ℝ) (z : Fin n → ℝ)
    [Decidable (1 ≤ n ∧ 1 ≤ s ∧ d₀_val ≤ d ∧ bootstrapB C_val c_tail_val d s ≤ c₀_val * d ∧
      (√d + (d * Real.log (2 * s)) ^ (1 / 3 : ℝ)) * (1 + (iterLogStar n : ℝ)) ≤ d)] :
    uniformRoundPMF A d s z =
      if 1 ≤ n ∧ 1 ≤ s ∧ d₀_val ≤ d ∧ bootstrapB C_val c_tail_val d s ≤ c₀_val * d ∧
          (√d + (d * Real.log (2 * s)) ^ (1 / 3 : ℝ)) * (1 + (iterLogStar n : ℝ)) ≤ d
      then bootstrapRecPMF (iterLogStar n) A d s z
      else PMF.pure ⟨Discrepancy.beckFialaRound A d z,
        Discrepancy.beckFialaRound_isSignVector A d z⟩ := by
  dsimp [uniformRoundPMF]; congr!

/-- Every sign vector in `(uniformRoundPMF A d s z).support` satisfies `eq:uniform` with
universal constant `bootstrapUniformConst C_val c_tail_val`. -/
theorem uniformRoundPMF_spec {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {d s : ℝ} {z : Fin n → ℝ}
    (hd1 : 1 ≤ d) (hs1 : 1 ≤ s) (hA : ∀ i j, |A i j| ≤ 1)
    (hd_col : ∀ j : Fin n, (colSupportCard A j : ℝ) ≤ d)
    (hs_row : ∀ i : Fin m, (rowSupportCard A i : ℝ) ≤ s) (hz : ∀ j : Fin n, |z j| ≤ 1) :
    ∀ χ ∈ (uniformRoundPMF A d s z).support,
      ‖A *ᵥ ((χ : Fin n → ℝ) - z)‖ ≤
        bootstrapUniformConst C_val c_tail_val *
          min d ((√d + (d * Real.log (2 * s)) ^ (1 / 3 : ℝ)) * (1 + (iterLogStar n : ℝ))) := by
  classical
  have hC0 : 0 ≤ C_val := by rw [C_val_def]; norm_num
  have hC_pos : 0 < C_val := by rw [C_val_def]; norm_num
  have hCu_pos := bootstrapUniformConst_pos (C_alg := C_val) (c_tail := c_tail_val) hC_pos
  have hCu_ge2 : (2 : ℝ) ≤ bootstrapUniformConst C_val c_tail_val := by
    have h1000 : 1000 ≤ bootstrapConst C_val c_tail_val := thousand_le_bootstrapConst
    have hC_ge : (250 : ℝ) ≤ C_val := by rw [C_val_def]
    rw [bootstrapUniformConst_def]
    nlinarith
  rw [uniformRoundPMF_def]
  split_ifs with h
  · intro χ hχ
    have hrec := bootstrapRecPMF_spec (iterLogStar n) hA hd1 hs1 hd_col hs_row hz χ hχ
    have herr := uniform_depth_error_le (C_alg := C_val) (c_tail := c_tail_val) hC0 hd1 hs1 h.1
    rw [min_eq_right h.2.2.2.2]
    exact hrec.trans (herr.trans_eq (mul_assoc _ _ _))
  · intro χ hχ
    rw [PMF.mem_support_pure_iff] at hχ
    subst hχ
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [norm_mulVec_zero_cols]
      have hlog : 0 ≤ Real.log (2 * s) := Real.log_nonneg (by linarith)
      have hls : 0 ≤ 1 + (iterLogStar 0 : ℝ) := by positivity
      exact mul_nonneg hCu_pos.le (le_min (by linarith) (by positivity))
    · have hd_abs : ∀ j : Fin n, absColSum A j ≤ d :=
        fun j ↦ absColSum_le_of_colSupportCard_le hA (hd_col j)
      have hbf : ‖A *ᵥ ((⟨Discrepancy.beckFialaRound A d z,
          Discrepancy.beckFialaRound_isSignVector A d z⟩ : Discrepancy.SignVec (Fin n)) - z)‖ ≤
          2 * d := (beckFiala_rounding A (by linarith) hd_abs hz).2.1
      have h2d_le_d : 2 * d ≤ bootstrapUniformConst C_val c_tail_val * d :=
        mul_le_mul_of_nonneg_right hCu_ge2 (by linarith)
      rw [mul_min_of_nonneg _ _ hCu_pos.le]
      refine le_min (hbf.trans h2d_le_d) ?_
      by_cases hfb : d₀_val ≤ d ∧ bootstrapB C_val c_tail_val d s ≤ c₀_val * d
      · have hd_lt : d < (√d + (d * Real.log (2 * s)) ^ (1 / 3 : ℝ)) *
            (1 + (iterLogStar n : ℝ)) :=
          lt_of_not_ge fun hle ↦ h ⟨hn, hs1, hfb.1, hfb.2, hle⟩
        exact hbf.trans (h2d_le_d.trans (mul_le_mul_of_nonneg_left hd_lt.le hCu_pos.le))
      · exact hbf.trans ((two_mul_le_fallback_fixed_uni (n := n) (k := 0) hd1 hs1 hfb).2.trans_eq
          (mul_assoc _ _ _))

/-- Theorem `thm:main` (fixed-depth bound, `eq:fixed`): for every `k : ℕ` (generalizing `k ≥ 1`),
there exists `C_k > 0` such that every matrix `A ∈ [-1, 1]^{m × n}` with at most `d ≥ 1` nonzeros
per column and `s ≥ 1` nonzeros per row, and every `z ∈ [-1, 1]^n`, admits a signing
`χ ∈ (fixedDepthRoundPMF A d s z k).support` attaining `eq:fixed`. -/
theorem thm_main_fixed (k : ℕ) :
    ∃ Ck > 0, ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {d s : ℝ},
      1 ≤ d → 1 ≤ s → (∀ i j, |A i j| ≤ 1) →
      (∀ j : Fin n, (colSupportCard A j : ℝ) ≤ d) →
      (∀ i : Fin m, (rowSupportCard A i : ℝ) ≤ s) →
      ∀ z : Fin n → ℝ, (∀ j : Fin n, |z j| ≤ 1) →
      ∃ χ : Discrepancy.SignVec (Fin n),
        ‖A *ᵥ ((χ : Fin n → ℝ) - z)‖ ≤
          Ck * min d (√d + (d * (Real.log (2 * s) + iterLog (k + 1) (n : ℝ))) ^ (1 / 3 : ℝ)) := by
  refine ⟨bootstrapFixedConst C_val c_tail_val k,
    bootstrapFixedConst_pos (C_alg := C_val) (c_tail := c_tail_val)
      (by rw [C_val_def]; norm_num) k, ?_⟩
  intro m n A d s hd1 hs1 hA hd_col hs_row z hz
  obtain ⟨χ, hχ⟩ := (fixedDepthRoundPMF A d s z k).support_nonempty
  exact ⟨χ, fixedDepthRoundPMF_spec k hd1 hs1 hA hd_col hs_row hz χ hχ⟩

/-- Theorem `thm:main` (uniform bound, `eq:uniform`): there exists a universal constant `C > 0`
such that every matrix `A ∈ [-1, 1]^{m × n}` with at most `d ≥ 1` nonzeros per column and `s ≥ 1`
nonzeros per row, and every `z ∈ [-1, 1]^n`, has a signing `χ ∈ (uniformRoundPMF ...).support`
attaining `eq:uniform`. -/
theorem thm_main_uniform :
    ∃ C > 0, ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {d s : ℝ},
      1 ≤ d → 1 ≤ s → (∀ i j, |A i j| ≤ 1) →
      (∀ j : Fin n, (colSupportCard A j : ℝ) ≤ d) →
      (∀ i : Fin m, (rowSupportCard A i : ℝ) ≤ s) →
      ∀ z : Fin n → ℝ, (∀ j : Fin n, |z j| ≤ 1) →
      ∃ χ : Discrepancy.SignVec (Fin n),
        ‖A *ᵥ ((χ : Fin n → ℝ) - z)‖ ≤
          C * min d ((√d + (d * Real.log (2 * s)) ^ (1 / 3 : ℝ)) * (1 + (iterLogStar n : ℝ))) := by
  refine ⟨bootstrapUniformConst C_val c_tail_val,
    bootstrapUniformConst_pos (C_alg := C_val) (c_tail := c_tail_val)
      (by rw [C_val_def]; norm_num), ?_⟩
  intro m n A d s hd1 hs1 hA hd_col hs_row z hz
  obtain ⟨χ, hχ⟩ := (uniformRoundPMF A d s z).support_nonempty
  exact ⟨χ, uniformRoundPMF_spec hd1 hs1 hA hd_col hs_row hz χ hχ⟩

/-- Combined Theorem `thm:main` bundling both `eq:fixed` (for all `k : ℕ`) and `eq:uniform` with
explicit algorithmic `PMF` samplers (`fixedDepthRoundPMF` and `uniformRoundPMF`). -/
theorem thm_main :
    (∀ k : ℕ, ∃ Ck > 0, ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {d s : ℝ},
      1 ≤ d → 1 ≤ s → (∀ i j, |A i j| ≤ 1) →
      (∀ j : Fin n, (colSupportCard A j : ℝ) ≤ d) →
      (∀ i : Fin m, (rowSupportCard A i : ℝ) ≤ s) →
      ∀ z : Fin n → ℝ, (∀ j : Fin n, |z j| ≤ 1) →
      ∃ χ ∈ (fixedDepthRoundPMF A d s z k).support,
        ‖A *ᵥ ((χ : Fin n → ℝ) - z)‖ ≤
          Ck * min d (√d + (d * (Real.log (2 * s) + iterLog (k + 1) (n : ℝ))) ^ (1 / 3 : ℝ))) ∧
    (∃ C > 0, ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {d s : ℝ},
      1 ≤ d → 1 ≤ s → (∀ i j, |A i j| ≤ 1) →
      (∀ j : Fin n, (colSupportCard A j : ℝ) ≤ d) →
      (∀ i : Fin m, (rowSupportCard A i : ℝ) ≤ s) →
      ∀ z : Fin n → ℝ, (∀ j : Fin n, |z j| ≤ 1) →
      ∃ χ ∈ (uniformRoundPMF A d s z).support,
        ‖A *ᵥ ((χ : Fin n → ℝ) - z)‖ ≤
          C * min d ((√d + (d * Real.log (2 * s)) ^ (1 / 3 : ℝ)) * (1 + (iterLogStar n : ℝ)))) := by
  refine ⟨fun k ↦ ?_, ?_⟩
  · refine ⟨bootstrapFixedConst C_val c_tail_val k,
      bootstrapFixedConst_pos (C_alg := C_val) (c_tail := c_tail_val)
        (by rw [C_val_def]; norm_num) k, ?_⟩
    intro m n A d s hd1 hs1 hA hd_col hs_row z hz
    obtain ⟨χ, hχ⟩ := (fixedDepthRoundPMF A d s z k).support_nonempty
    exact ⟨χ, hχ, fixedDepthRoundPMF_spec k hd1 hs1 hA hd_col hs_row hz χ hχ⟩
  · refine ⟨bootstrapUniformConst C_val c_tail_val,
      bootstrapUniformConst_pos (C_alg := C_val) (c_tail := c_tail_val)
        (by rw [C_val_def]; norm_num), ?_⟩
    intro m n A d s hd1 hs1 hA hd_col hs_row z hz
    obtain ⟨χ, hχ⟩ := (uniformRoundPMF A d s z).support_nonempty
    exact ⟨χ, hχ, uniformRoundPMF_spec hd1 hs1 hA hd_col hs_row hz χ hχ⟩

/-- Discrepancy specialization of `eq:fixed` (`z = 0`). -/
theorem matrixDiscrepancy_fixed_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {d s : ℝ}
    (k : ℕ) (hd1 : 1 ≤ d) (hs1 : 1 ≤ s) (hA : ∀ i j, |A i j| ≤ 1)
    (hd_col : ∀ j : Fin n, (colSupportCard A j : ℝ) ≤ d)
    (hs_row : ∀ i : Fin m, (rowSupportCard A i : ℝ) ≤ s) :
    matrixDiscrepancy A ≤
      bootstrapFixedConst C_val c_tail_val k *
        min d (√d + (d * (Real.log (2 * s) + iterLog (k + 1) (n : ℝ))) ^ (1 / 3 : ℝ)) := by
  obtain ⟨χ, hχ⟩ := (fixedDepthRoundPMF A d s 0 k).support_nonempty
  have hspec := fixedDepthRoundPMF_spec k hd1 hs1 hA hd_col hs_row (fun _ ↦ by norm_num) χ hχ
  rw [sub_zero] at hspec
  exact matrixDiscrepancy_le_iff.mpr ⟨χ, hspec⟩

/-- Discrepancy specialization of `eq:uniform` (`z = 0`). -/
theorem matrixDiscrepancy_uniform_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {d s : ℝ}
    (hd1 : 1 ≤ d) (hs1 : 1 ≤ s) (hA : ∀ i j, |A i j| ≤ 1)
    (hd_col : ∀ j : Fin n, (colSupportCard A j : ℝ) ≤ d)
    (hs_row : ∀ i : Fin m, (rowSupportCard A i : ℝ) ≤ s) :
    matrixDiscrepancy A ≤
      bootstrapUniformConst C_val c_tail_val *
        min d ((√d + (d * Real.log (2 * s)) ^ (1 / 3 : ℝ)) * (1 + (iterLogStar n : ℝ))) := by
  obtain ⟨χ, hχ⟩ := (uniformRoundPMF A d s 0).support_nonempty
  have hspec := uniformRoundPMF_spec hd1 hs1 hA hd_col hs_row (fun _ ↦ by norm_num) χ hχ
  rw [sub_zero] at hspec
  exact matrixDiscrepancy_le_iff.mpr ⟨χ, hspec⟩

/-- Hereditary discrepancy Remark (fixed-depth bound `eq:fixed` extended to all column
submatrices). -/
theorem matrixHereditaryDiscrepancy_fixed_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {d s : ℝ}
    (k : ℕ) (hd1 : 1 ≤ d) (hs1 : 1 ≤ s) (hA : ∀ i j, |A i j| ≤ 1)
    (hd_col : ∀ j : Fin n, (colSupportCard A j : ℝ) ≤ d)
    (hs_row : ∀ i : Fin m, (rowSupportCard A i : ℝ) ≤ s) :
    matrixHereditaryDiscrepancy A ≤
      bootstrapFixedConst C_val c_tail_val k *
        min d (√d + (d * (Real.log (2 * s) + iterLog (k + 1) (n : ℝ))) ^ (1 / 3 : ℝ)) := by
  rw [matrixHereditaryDiscrepancy_le_iff]
  intro S
  have hS := matrixDiscrepancy_fixed_le (colSubmatrix A S) k hd1 hs1
    (abs_colSubmatrix_le hA S) (colSupportCard_colSubmatrix_le hd_col S)
    (rowSupportCard_colSubmatrix_real_le hs_row S)
  have hcard : S.card ≤ n := (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)
  have hiter : iterLog (k + 1) (S.card : ℝ) ≤ iterLog (k + 1) (n : ℝ) :=
    iterLog_mono (Nat.cast_nonneg _) (by exact_mod_cast hcard)
  have hCk := (bootstrapFixedConst_pos (C_alg := C_val) (c_tail := c_tail_val)
    (by rw [C_val_def]; norm_num) k).le
  have hlog_nn : 0 ≤ d * (Real.log (2 * s) + iterLog (k + 1) (S.card : ℝ)) :=
    mul_nonneg (by linarith)
      (add_nonneg (Real.log_nonneg (by linarith)) (iterLog_nonneg (Nat.cast_nonneg _)))
  have hrpow : (d * (Real.log (2 * s) + iterLog (k + 1) (S.card : ℝ))) ^ (1 / 3 : ℝ) ≤
      (d * (Real.log (2 * s) + iterLog (k + 1) (n : ℝ))) ^ (1 / 3 : ℝ) :=
    Real.rpow_le_rpow hlog_nn
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hiter) (by linarith)) (by norm_num)
  exact hS.trans (mul_le_mul_of_nonneg_left (min_le_min le_rfl (add_le_add le_rfl hrpow)) hCk)

/-- Hereditary discrepancy Remark (uniform bound `eq:uniform` extended to all column
submatrices). -/
theorem matrixHereditaryDiscrepancy_uniform_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {d s : ℝ}
    (hd1 : 1 ≤ d) (hs1 : 1 ≤ s) (hA : ∀ i j, |A i j| ≤ 1)
    (hd_col : ∀ j : Fin n, (colSupportCard A j : ℝ) ≤ d)
    (hs_row : ∀ i : Fin m, (rowSupportCard A i : ℝ) ≤ s) :
    matrixHereditaryDiscrepancy A ≤
      bootstrapUniformConst C_val c_tail_val *
        min d ((√d + (d * Real.log (2 * s)) ^ (1 / 3 : ℝ)) * (1 + (iterLogStar n : ℝ))) := by
  rw [matrixHereditaryDiscrepancy_le_iff]
  intro S
  have hS := matrixDiscrepancy_uniform_le (colSubmatrix A S) hd1 hs1
    (abs_colSubmatrix_le hA S) (colSupportCard_colSubmatrix_le hd_col S)
    (rowSupportCard_colSubmatrix_real_le hs_row S)
  have hcard : S.card ≤ n := (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)
  have hls : (iterLogStar S.card : ℝ) ≤ (iterLogStar n : ℝ) :=
    by exact_mod_cast iterLogStar_mono hcard
  have hCu := (bootstrapUniformConst_pos (C_alg := C_val) (c_tail := c_tail_val)
    (by rw [C_val_def]; norm_num)).le
  have hlog : 0 ≤ Real.log (2 * s) := Real.log_nonneg (by linarith)
  refine hS.trans (mul_le_mul_of_nonneg_left (min_le_min le_rfl ?_) hCu)
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hls) (by positivity)

private lemma mul_min_le_of_one_le {a x y : ℝ} (ha : 1 ≤ a) (hx : 0 ≤ x) :
    min x (a * y) ≤ a * min x y := by
  rcases le_total x y with hxy | hyx
  · rw [min_eq_left hxy]
    exact (min_le_left x (a * y)).trans (le_mul_of_one_le_left hx ha)
  · rw [min_eq_right hyx]
    exact min_le_right x (a * y)

private lemma d_mul_sqrt_rpow_one_third {d : ℝ} (hd : 0 ≤ d) :
    (d * √d) ^ (1 / 3 : ℝ) = √d := by
  have hpow : d * √d = (√d) ^ 3 := by
    rw [show (√d) ^ 3 = (√d) ^ 2 * √d by ring, Real.sq_sqrt hd]
  rw [hpow, ← Real.rpow_natCast, ← Real.rpow_mul (Real.sqrt_nonneg d)]
  norm_num

/-- Corollary `cor:sqrt` (User-friendly formulation, generalizing `j ≥ 1` to any `j : ℕ`): for any
`a > 0`, there exists `Ca > 0`, and for any `j : ℕ` there exists `Caj > 0`, such that any matrix
`A ∈ [-1, 1]^{m × n}` with at most `d ≥ 1` nonzeros per column and `exp (a * √d)` nonzeros per row
satisfies `matrixHereditaryDiscrepancy A ≤ Ca * min d (√d * (1 + iterLogStar n))` (witnessed
algorithmically on every column submatrix by `uniformRoundPMF`), and if additionally
`iterLog j n ≤ d`, then `matrixHereditaryDiscrepancy A ≤ Caj * √d` (witnessed algorithmically by
`fixedDepthRoundPMF`). -/
theorem cor_sqrt {a : ℝ} (ha : 0 < a) :
    ∃ Ca > 0, ∀ j : ℕ, ∃ Caj > 0,
      ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {d : ℝ},
        1 ≤ d → (∀ i j', |A i j'| ≤ 1) →
        (∀ c : Fin n, (colSupportCard A c : ℝ) ≤ d) →
        (∀ r : Fin m, (rowSupportCard A r : ℝ) ≤ Real.exp (a * √d)) →
        (matrixHereditaryDiscrepancy A ≤ Ca * min d (√d * (1 + (iterLogStar n : ℝ))) ∧
          ∀ S : Finset (Fin n),
            ∃ χ ∈ (uniformRoundPMF (colSubmatrix A S) d (Real.exp (a * √d)) 0).support,
              ‖colSubmatrix A S *ᵥ (χ : Fin S.card → ℝ)‖ ≤
                Ca * min d (√d * (1 + (iterLogStar n : ℝ)))) ∧
        (iterLog j (n : ℝ) ≤ d →
          matrixHereditaryDiscrepancy A ≤ Caj * √d ∧
            ∀ S : Finset (Fin n),
              ∃ χ ∈ (fixedDepthRoundPMF (colSubmatrix A S) d (Real.exp (a * √d)) 0 j).support,
                ‖colSubmatrix A S *ᵥ (χ : Fin S.card → ℝ)‖ ≤ Caj * √d) := by
  let Ka : ℝ := 1 + (1 + a) ^ (1 / 3 : ℝ)
  let Kaj : ℝ := 1 + (4 + a) ^ (1 / 3 : ℝ)
  have hKa1 : 1 ≤ Ka := le_add_of_nonneg_right (Real.rpow_nonneg (by linarith) _)
  have hKaj1 : 1 ≤ Kaj := le_add_of_nonneg_right (Real.rpow_nonneg (by linarith) _)
  have hCu_pos := bootstrapUniformConst_pos (C_alg := C_val) (c_tail := c_tail_val)
    (by rw [C_val_def]; norm_num)
  refine ⟨bootstrapUniformConst C_val c_tail_val * Ka, mul_pos hCu_pos (by linarith), fun j ↦ ?_⟩
  have hCj_pos := bootstrapFixedConst_pos (C_alg := C_val) (c_tail := c_tail_val)
    (by rw [C_val_def]; norm_num) j
  refine ⟨bootstrapFixedConst C_val c_tail_val j * Kaj, mul_pos hCj_pos (by linarith), ?_⟩
  intro m n A d hd1 hA hd_col hs_row
  have hs1 : 1 ≤ Real.exp (a * √d) := Real.one_le_exp (mul_nonneg ha.le (Real.sqrt_nonneg d))
  have hsqrt : 1 ≤ √d := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have hlog2 : Real.log 2 ≤ 1 := (Real.log_le_iff_le_exp (by norm_num)).mpr Real.exp_one_gt_two.le
  have hlog2s_eq : Real.log (2 * Real.exp (a * √d)) = Real.log 2 + a * √d := by
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
  have hlog2s_le : Real.log (2 * Real.exp (a * √d)) ≤ (1 + a) * √d := by
    rw [hlog2s_eq]
    nlinarith
  have hrpow1 : (d * Real.log (2 * Real.exp (a * √d))) ^ (1 / 3 : ℝ) ≤
      (1 + a) ^ (1 / 3 : ℝ) * √d := by
    calc (d * Real.log (2 * Real.exp (a * √d))) ^ (1 / 3 : ℝ)
        ≤ ((1 + a) * (d * √d)) ^ (1 / 3 : ℝ) :=
          Real.rpow_le_rpow (mul_nonneg (by linarith) (Real.log_nonneg (by linarith)))
            (by nlinarith) (by norm_num)
      _ = (1 + a) ^ (1 / 3 : ℝ) * (d * √d) ^ (1 / 3 : ℝ) :=
          Real.mul_rpow (by linarith) (mul_nonneg (by linarith) (Real.sqrt_nonneg d))
      _ = (1 + a) ^ (1 / 3 : ℝ) * √d := by rw [d_mul_sqrt_rpow_one_third (by linarith)]
  have hmul : (√d + (d * Real.log (2 * Real.exp (a * √d))) ^ (1 / 3 : ℝ)) *
      (1 + (iterLogStar n : ℝ)) ≤ Ka * (√d * (1 + (iterLogStar n : ℝ))) := by
    have h1 : √d + (d * Real.log (2 * Real.exp (a * √d))) ^ (1 / 3 : ℝ) ≤ Ka * √d := by
      dsimp only [Ka]; linarith
    have hls : (0 : ℝ) ≤ 1 + (iterLogStar n : ℝ) := by positivity
    calc (√d + (d * Real.log (2 * Real.exp (a * √d))) ^ (1 / 3 : ℝ)) *
          (1 + (iterLogStar n : ℝ))
        ≤ (Ka * √d) * (1 + (iterLogStar n : ℝ)) := mul_le_mul_of_nonneg_right h1 hls
      _ = Ka * (√d * (1 + (iterLogStar n : ℝ))) := by ring
  have hmin : min d ((√d + (d * Real.log (2 * Real.exp (a * √d))) ^ (1 / 3 : ℝ)) *
      (1 + (iterLogStar n : ℝ))) ≤ Ka * min d (√d * (1 + (iterLogStar n : ℝ))) :=
    (min_le_min le_rfl hmul).trans (mul_min_le_of_one_le hKa1 (by linarith : 0 ≤ d))
  have huni_alg : ∀ S : Finset (Fin n),
      ∃ χ ∈ (uniformRoundPMF (colSubmatrix A S) d (Real.exp (a * √d)) 0).support,
        ‖colSubmatrix A S *ᵥ (χ : Fin S.card → ℝ)‖ ≤
          (bootstrapUniformConst C_val c_tail_val * Ka) *
            min d (√d * (1 + (iterLogStar n : ℝ))) := by
    intro S
    obtain ⟨χ, hχ⟩ := (uniformRoundPMF (colSubmatrix A S) d (Real.exp (a * √d)) 0).support_nonempty
    have hspec := uniformRoundPMF_spec hd1 hs1 (abs_colSubmatrix_le hA S)
      (colSupportCard_colSubmatrix_le hd_col S) (rowSupportCard_colSubmatrix_real_le hs_row S)
      (fun _ ↦ by norm_num) χ hχ
    rw [sub_zero] at hspec
    have hcard : S.card ≤ n := (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)
    have hls : (iterLogStar S.card : ℝ) ≤ (iterLogStar n : ℝ) := by
      exact_mod_cast iterLogStar_mono hcard
    have hlog : 0 ≤ Real.log (2 * Real.exp (a * √d)) := Real.log_nonneg (by linarith)
    have hS_min : min d ((√d + (d * Real.log (2 * Real.exp (a * √d))) ^ (1 / 3 : ℝ)) *
          (1 + (iterLogStar S.card : ℝ))) ≤
        min d ((√d + (d * Real.log (2 * Real.exp (a * √d))) ^ (1 / 3 : ℝ)) *
          (1 + (iterLogStar n : ℝ))) :=
      min_le_min le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl hls) (by positivity))
    refine ⟨χ, hχ, hspec.trans ?_⟩
    calc bootstrapUniformConst C_val c_tail_val *
          min d ((√d + (d * Real.log (2 * Real.exp (a * √d))) ^ (1 / 3 : ℝ)) *
            (1 + (iterLogStar S.card : ℝ)))
        ≤ bootstrapUniformConst C_val c_tail_val *
            min d ((√d + (d * Real.log (2 * Real.exp (a * √d))) ^ (1 / 3 : ℝ)) *
              (1 + (iterLogStar n : ℝ))) :=
          mul_le_mul_of_nonneg_left hS_min hCu_pos.le
      _ ≤ bootstrapUniformConst C_val c_tail_val *
            (Ka * min d (√d * (1 + (iterLogStar n : ℝ)))) :=
          mul_le_mul_of_nonneg_left hmin hCu_pos.le
      _ = (bootstrapUniformConst C_val c_tail_val * Ka) *
            min d (√d * (1 + (iterLogStar n : ℝ))) := by ring
  refine ⟨⟨matrixHereditaryDiscrepancy_le_iff.mpr fun S ↦ ?_, huni_alg⟩, fun hdj ↦ ?_⟩
  · obtain ⟨χ, _, hχ⟩ := huni_alg S
    exact matrixDiscrepancy_le_iff.mpr ⟨χ, hχ⟩
  · have hiter_le : iterLog (j + 1) (n : ℝ) ≤ 3 * √d := by
      have hexp_d : Real.exp 1 + iterLog j (n : ℝ) ≤ 8 * d := by
        linarith [Real.exp_one_lt_d9]
      have h8 : Real.log (8 * d) ≤ 3 * √d := by
        have hlog8 : Real.log (8 * d) = 3 * Real.log 2 + 2 * Real.log √d := by
          rw [Real.log_mul (by norm_num) (by linarith), show (8 : ℝ) = 2 ^ 3 by norm_num,
            Real.log_pow]
          conv_lhs => rw [← Real.sq_sqrt (by linarith : 0 ≤ d), Real.log_pow]
          push_cast; ring
        linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < √d)]
      rw [iterLog_succ]
      exact (Real.log_le_log (add_pos_of_pos_of_nonneg (Real.exp_pos 1)
        (iterLog_nonneg (Nat.cast_nonneg n))) hexp_d).trans h8
    have hrpow2 : (d * (Real.log (2 * Real.exp (a * √d)) +
        iterLog (j + 1) (n : ℝ))) ^ (1 / 3 : ℝ) ≤ (4 + a) ^ (1 / 3 : ℝ) * √d := by
      have hsum_le : Real.log (2 * Real.exp (a * √d)) + iterLog (j + 1) (n : ℝ) ≤
          (4 + a) * √d := by linarith
      calc (d * (Real.log (2 * Real.exp (a * √d)) + iterLog (j + 1) (n : ℝ))) ^ (1 / 3 : ℝ)
          ≤ ((4 + a) * (d * √d)) ^ (1 / 3 : ℝ) :=
            Real.rpow_le_rpow (mul_nonneg (by linarith)
              (add_nonneg (Real.log_nonneg (by linarith))
                (iterLog_nonneg (Nat.cast_nonneg n))))
              (by nlinarith) (by norm_num)
        _ = (4 + a) ^ (1 / 3 : ℝ) * (d * √d) ^ (1 / 3 : ℝ) :=
            Real.mul_rpow (by linarith) (mul_nonneg (by linarith) (Real.sqrt_nonneg d))
        _ = (4 + a) ^ (1 / 3 : ℝ) * √d := by rw [d_mul_sqrt_rpow_one_third (by linarith)]
    have hmin_le : min d (√d + (d * (Real.log (2 * Real.exp (a * √d)) +
        iterLog (j + 1) (n : ℝ))) ^ (1 / 3 : ℝ)) ≤ Kaj * √d := by
      refine (min_le_right _ _).trans ?_
      dsimp only [Kaj]; linarith
    have hfix_alg : ∀ S : Finset (Fin n),
        ∃ χ ∈ (fixedDepthRoundPMF (colSubmatrix A S) d (Real.exp (a * √d)) 0 j).support,
          ‖colSubmatrix A S *ᵥ (χ : Fin S.card → ℝ)‖ ≤
            (bootstrapFixedConst C_val c_tail_val j * Kaj) * √d := by
      intro S
      obtain ⟨χ, hχ⟩ :=
        (fixedDepthRoundPMF (colSubmatrix A S) d (Real.exp (a * √d)) 0 j).support_nonempty
      have hspec := fixedDepthRoundPMF_spec j hd1 hs1 (abs_colSubmatrix_le hA S)
        (colSupportCard_colSubmatrix_le hd_col S) (rowSupportCard_colSubmatrix_real_le hs_row S)
        (fun _ ↦ by norm_num) χ hχ
      rw [sub_zero] at hspec
      have hcard : S.card ≤ n := (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)
      have hiter_S : iterLog (j + 1) (S.card : ℝ) ≤ iterLog (j + 1) (n : ℝ) :=
        iterLog_mono (Nat.cast_nonneg _) (by exact_mod_cast hcard)
      have hlog_nn : 0 ≤ d * (Real.log (2 * Real.exp (a * √d)) +
          iterLog (j + 1) (S.card : ℝ)) :=
        mul_nonneg (by linarith) (add_nonneg (Real.log_nonneg (by linarith))
          (iterLog_nonneg (Nat.cast_nonneg _)))
      have hrpow_S :
          (d * (Real.log (2 * Real.exp (a * √d)) + iterLog (j + 1) (S.card : ℝ))) ^ (1 / 3 : ℝ) ≤
            (d * (Real.log (2 * Real.exp (a * √d)) + iterLog (j + 1) (n : ℝ))) ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow hlog_nn
          (mul_le_mul_of_nonneg_left (add_le_add le_rfl hiter_S) (by linarith)) (by norm_num)
      have hS_min : min d (√d + (d * (Real.log (2 * Real.exp (a * √d)) +
            iterLog (j + 1) (S.card : ℝ))) ^ (1 / 3 : ℝ)) ≤
          min d (√d + (d * (Real.log (2 * Real.exp (a * √d)) +
            iterLog (j + 1) (n : ℝ))) ^ (1 / 3 : ℝ)) :=
        min_le_min le_rfl (add_le_add le_rfl hrpow_S)
      refine ⟨χ, hχ, hspec.trans ?_⟩
      calc bootstrapFixedConst C_val c_tail_val j *
            min d (√d + (d * (Real.log (2 * Real.exp (a * √d)) +
              iterLog (j + 1) (S.card : ℝ))) ^ (1 / 3 : ℝ))
          ≤ bootstrapFixedConst C_val c_tail_val j *
              min d (√d + (d * (Real.log (2 * Real.exp (a * √d)) +
                iterLog (j + 1) (n : ℝ))) ^ (1 / 3 : ℝ)) :=
            mul_le_mul_of_nonneg_left hS_min hCj_pos.le
        _ ≤ bootstrapFixedConst C_val c_tail_val j * (Kaj * √d) :=
            mul_le_mul_of_nonneg_left hmin_le hCj_pos.le
        _ = (bootstrapFixedConst C_val c_tail_val j * Kaj) * √d := by ring
    refine ⟨matrixHereditaryDiscrepancy_le_iff.mpr fun S ↦ ?_, hfix_alg⟩
    obtain ⟨χ, _, hχ⟩ := hfix_alg S
    exact matrixDiscrepancy_le_iff.mpr ⟨χ, hχ⟩

/-- Distinct connected components of `(columnGraph A)[B]` have pairwise disjoint column sets,
whose cardinalities sum to `B.card ≤ n` (Section 2 runtime analysis: at most `n` nonempty
subproblems per recursion depth). -/
theorem sum_card_inducedComponent_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Finset (Fin n)) :
    (∀ C₁ C₂ : ((columnGraph A).induce (B : Set (Fin n))).ConnectedComponent,
      C₁ ≠ C₂ → Disjoint (inducedComponent (columnGraph A) B C₁)
        (inducedComponent (columnGraph A) B C₂)) ∧
    ∑ C : ((columnGraph A).induce (B : Set (Fin n))).ConnectedComponent,
      (inducedComponent (columnGraph A) B C).card = B.card ∧
    B.card ≤ n := by
  classical
  refine ⟨fun C₁ C₂ hne ↦ ?_, ?_, (Finset.card_le_univ B).trans_eq (Fintype.card_fin n)⟩
  · rw [Finset.disjoint_left]
    intro j hj1 hj2
    have h1 := ((mem_inducedComponent (columnGraph A) B C₁ j).mp hj1).2
    have h2 := ((mem_inducedComponent (columnGraph A) B C₂ j).mp hj2).2
    exact hne (h1.symm.trans h2)
  · have hbij :
        ∑ C : ((columnGraph A).induce (B : Set (Fin n))).ConnectedComponent,
          (inducedComponent (columnGraph A) B C).card =
        ((Finset.univ :
            Finset ((columnGraph A).induce (B : Set (Fin n))).ConnectedComponent).biUnion
          (inducedComponent (columnGraph A) B)).card := by
      symm
      refine Finset.card_biUnion fun C₁ _ C₂ _ hne ↦ ?_
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      have h1 := ((mem_inducedComponent (columnGraph A) B C₁ j).mp hj1).2
      have h2 := ((mem_inducedComponent (columnGraph A) B C₂ j).mp hj2).2
      exact hne (h1.symm.trans h2)
    rw [hbij]
    congr 1
    ext j
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_inducedComponent]
    exact ⟨fun ⟨_, hjB, _⟩ ↦ hjB, fun hjB ↦ ⟨_, hjB, rfl⟩⟩

/-- There are at most `n` nonempty connected-component subproblems in `(columnGraph A)[B]`. -/
theorem card_nonempty_inducedComponents_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Finset (Fin n))
    [DecidablePred fun C : ((columnGraph A).induce (B : Set (Fin n))).ConnectedComponent ↦
      (inducedComponent (columnGraph A) B C).Nonempty] :
    (Finset.univ.filter fun C : ((columnGraph A).induce (B : Set (Fin n))).ConnectedComponent ↦
      (inducedComponent (columnGraph A) B C).Nonempty).card ≤ n := by
  have hsum := sum_card_inducedComponent_le A B
  let s := Finset.univ.filter fun C :
      ((columnGraph A).induce (B : Set (Fin n))).ConnectedComponent ↦
    (inducedComponent (columnGraph A) B C).Nonempty
  have hcard_s : s.card = ∑ _C ∈ s, 1 := by simp
  have hle : s.card ≤ ∑ C ∈ s, (inducedComponent (columnGraph A) B C).card := by
    rw [hcard_s]
    exact Finset.sum_le_sum fun C hC ↦
      Finset.card_pos.mpr (Finset.mem_filter.mp hC).2
  exact hle.trans ((Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans
    (hsum.2.1.trans_le hsum.2.2))

/-- Independent-retry failure probability bound `≤ (1 / 4) ^ K` and expected retry overhead
`≤ 4 / 3` for both recursive and terminal acceptance tests (`Section 2`). -/
theorem retry_tail_and_expected_overhead {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d s : ℝ) (z : Fin n → ℝ) (K : ℕ) :
    (1 ≤ n → 1 ≤ s → (∀ i j, |A i j| ≤ 1) →
      (∀ j : Fin n, (colSupportCard A j : ℝ) ≤ d) →
      (∀ i : Fin m, (rowSupportCard A i : ℝ) ≤ s) → (∀ j : Fin n, |z j| ≤ 1) →
      d₀_val ≤ d → bootstrapB C_val c_tail_val d s ≤ c₀_val * d →
      let μ := partialRoundPMF A d (bootstrapB C_val c_tail_val d s) z
      let accSet : Set ((Fin n → ℝ) × Finset (Fin n)) :=
        {p | ∀ C, (inducedComponent (columnGraph A) p.2 C).card ≤
          bootstrapNext (bootstrapA d s) n}
      ((piFinPMF K (fun _ ↦ μ)).toOuterMeasure {f | ∀ t : Fin K, f t ∉ accSet}).toReal ≤
        (1 / 4 : ℝ) ^ K) ∧
    (1 ≤ n → (∀ r c, |A r c| ≤ 1) → (∀ j : Fin n, absColSum A j ≤ d) →
      (∀ j : Fin n, |z j| ≤ 1) → d₀_val ≤ d →
      bootstrapBlockB C_val c_tail_val d n ≤ c₀_val * d →
      let μ := partialRoundPMF A d (bootstrapBlockB C_val c_tail_val d n) z
      ((piFinPMF K (fun _ ↦ μ)).toOuterMeasure {f | ∀ t : Fin K, f t ∉ {p | p.2 = ∅}}).toReal ≤
        (1 / 4 : ℝ) ^ K) ∧
    ∑ k ∈ Finset.range K, (1 / 4 : ℝ) ^ k ≤ 4 / 3 :=
  ⟨fun hn hs1 hA hd_col hs_row hz hd0 hb_up ↦
      piFinPMF_toOuterMeasure_not_mem_le _ _
        (bootstrapStep_accept_prob hn hs1 hA hd_col hs_row hz hd0 hb_up) K,
    fun hn hA hd_col hz hd0 hb_up ↦
      piFinPMF_toOuterMeasure_not_mem_le _ _
        (terminalBlock_accept_prob hn hA hd_col hz hd0 hb_up) K,
    sum_inv_four_pow_le K⟩

end MainTheorems

end Papers.arxiv_2609_19714
