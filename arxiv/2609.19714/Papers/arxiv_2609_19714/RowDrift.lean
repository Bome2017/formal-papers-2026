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

public import Papers.arxiv_2609_19714.PotentialDefs

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Row-Wise Exponential Taylor Expansion and Expected Drift (`eq:row-drift`)

This module formalizes the row-level Taylor expansion and expected negative drift calculation in
Section 3.3 of Dylan J. Altschuler's paper *"Improved Algorithms for Beck--Fiala with Bounded
Sets"*:

1. **Taylor bounds for `Real.exp` (`abs_exp_sub_one_le`, `abs_exp_sub_quad_le`,
   `exp_le_quad_add_cube`)**: quadratic remainder (`|x| ≤ 1`) and linear remainder bounds
   derived from `Real.exp_bound`.
2. **Pointwise row expansion (`rowExpArg`, `eq:row-expansion`, `eq:increment-bounds`)**: expresses
   `trackedXHat / trackedX = Real.exp (rowExpArg)` on active rows `i ∈ ℐ_l(st)` with
   `|rowExpArg| ≤ 3 * eps`, yielding `|trackedXHat - trackedX| ≤ 6 * trackedX * eps` and the
   uniform `7 * eps ^ 3` second-order Taylor remainder.
3. **Row-wise expected drift (`row_expected_drift_le`, `eq:row-drift`)**: combines the zero-mean
   property of `walkCovPMF`, the coordinate covariance bound (`eq:coordinate-covariance`), and
   `expLambda / expTheta ≤ 1` (`eq:lambda-theta`) to establish
   `E[XHat - X] ≤ -(λ_l θ_l / 2) X E[(u_i · v)^2] ε^2 + 7 X ε^3`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2609_19714

/-! ### Elementary Exponential Taylor Bounds -/

section ExpTaylor

/-- First-order Taylor remainder bound: for `|x| ≤ 1`, `|Real.exp x - 1| ≤ 2 * |x|`. -/
theorem abs_exp_sub_one_le {x : ℝ} (hx : |x| ≤ 1) : |Real.exp x - 1| ≤ 2 * |x| := by
  have hb := Real.exp_bound hx (n := 1) (by norm_num)
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one,
    div_one, pow_one, Nat.succ_eq_add_one, Nat.reduceAdd, Nat.factorial_one, mul_one,
    Nat.cast_ofNat] at hb
  linarith

/-- Second-order Taylor remainder bound: for `|x| ≤ 1`,
`|Real.exp x - (1 + x + x ^ 2 / 2)| ≤ 2 / 9 * |x| ^ 3`. -/
theorem abs_exp_sub_quad_le {x : ℝ} (hx : |x| ≤ 1) :
    |Real.exp x - (1 + x + x ^ 2 / 2)| ≤ (2 / 9 : ℝ) * |x| ^ 3 := by
  have hb := Real.exp_bound hx (n := 3) (by norm_num)
  have hsum : ∑ m ∈ Finset.range 3, x ^ m / (m.factorial : ℝ) = 1 + x + x ^ 2 / 2 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num [Nat.factorial]
  have hcoeff : ((Nat.succ 3 : ℕ) : ℝ) / ((Nat.factorial 3 : ℝ) * (3 : ℕ)) = 2 / 9 := by
    norm_num [Nat.factorial]
  rw [hsum, hcoeff] at hb
  linarith

/-- Upper second-order Taylor inequality for `|x| ≤ 1`:
`Real.exp x ≤ 1 + x + x ^ 2 / 2 + 2 / 9 * |x| ^ 3`. -/
theorem exp_le_quad_add_cube {x : ℝ} (hx : |x| ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 / 2 + (2 / 9 : ℝ) * |x| ^ 3 := by
  linarith [(abs_le.mp (abs_exp_sub_quad_le hx)).2]

end ExpTaylor

/-! ### Row-Wise Exponential Expansion and Uniform Remainder Bounds -/

section RowExpansion

/-- Exponential increment argument `λ_l * (widehat{Y}_i - Y_i)` for row `i` at level `l`. -/
noncomputable def rowExpArg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d b eps : ℝ) (ts : TrackedWalkState m n) (v : Fin n → ℝ)
    (i : Fin (2 * m)) (l : ℕ) : ℝ :=
  expLambda b l * (rawYHat A d b eps ts.walk v i - rowPotential A d b ts.walk i)

/-- Definitional formula for `rowExpArg`. -/
theorem rowExpArg_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d b eps : ℝ) (ts : TrackedWalkState m n) (v : Fin n → ℝ)
    (i : Fin (2 * m)) (l : ℕ) :
    rowExpArg A d b eps ts v i l =
      expLambda b l * (rawYHat A d b eps ts.walk v i - rowPotential A d b ts.walk i) := by
  rfl

/-- Any active `(i, l)` under `TrackedInvariant` has `ts.exited i l = none`. -/
theorem exited_eq_none_of_mem_trackedActiveRows {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {d b eps : ℝ} {z : Fin n → ℝ} {R : Finset (Fin n)} {ts : TrackedWalkState m n}
    (htrack : TrackedInvariant A d b z eps R ts) {i : Fin (2 * m)} {l : ℕ}
    (hi : i ∈ trackedActiveRows A d b R ts.walk l) :
    ts.exited i l = none := by
  by_contra hne
  exact (htrack.exited_past i l hne).2.2 hi

/-- Multiplicative relation `trackedXHat = trackedX * Real.exp (rowExpArg)` on active rows
under `TrackedInvariant` (`eq:row-expansion`). -/
theorem trackedXHat_eq_trackedX_mul_exp {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {d b eps : ℝ} {z : Fin n → ℝ} {R : Finset (Fin n)} {ts : TrackedWalkState m n}
    (htrack : TrackedInvariant A d b z eps R ts) (v : Fin n → ℝ) {i : Fin (2 * m)} {l : ℕ}
    (hi : i ∈ trackedActiveRows A d b R ts.walk l) :
    trackedXHat A d b eps R ts v i l =
      trackedX A d b R ts i l * Real.exp (rowExpArg A d b eps ts v i l) := by
  have hnone := exited_eq_none_of_mem_trackedActiveRows htrack hi
  rw [trackedXHat_def, trackedX_def, hnone]
  dsimp only
  simp only [hi, ↓reduceIte]
  rw [← Real.exp_add, rowExpArg_def]
  congr 1
  ring

/-- Outside `trackedActiveRows A d b R ts.walk l`, `trackedXHat` equals `trackedX`. -/
theorem trackedXHat_eq_trackedX_of_notMem {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d b eps : ℝ) (R : Finset (Fin n)) (ts : TrackedWalkState m n) (v : Fin n → ℝ)
    {i : Fin (2 * m)} {l : ℕ} (hi : i ∉ trackedActiveRows A d b R ts.walk l) :
    trackedXHat A d b eps R ts v i l = trackedX A d b R ts i l := by
  rw [trackedXHat_def, trackedX_def]
  cases h : ts.exited i l with
  | some _ => rfl
  | none => simp only [hi, ↓reduceIte]

/-- Linear-plus-quadratic expansion of `rowExpArg` (`eq:row-expansion`) when `i ∈ ℐ_l` and `v`
is supported on `ts.walk.alive`. -/
theorem rowExpArg_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {d b eps : ℝ}
    (R : Finset (Fin n)) {ts : TrackedWalkState m n} {v : Fin n → ℝ}
    (hv : ∀ j ∉ ts.walk.alive, v j = 0) {i : Fin (2 * m)} {l : ℕ}
    (hi : i ∈ trackedActiveRows A d b R ts.walk l) :
    rowExpArg A d b eps ts v i l =
      eps * (expLambda b l * (rowGrad A d b ts.walk i ⬝ᵥ v)) -
        eps ^ 2 * (expLambda b l * walkBeta d b l *
          ∑ j ∈ ts.walk.alive, (signedRows A i j) ^ 2 * (v j) ^ 2) := by
  have hm := (mem_mediumRows_iff A d b ts.walk l i).mp
    ((mem_trackedActiveRows_iff A d b R ts.walk l i).mp hi).2.1
  have hmin : min (ts.walk.level i) (walkL d b) = l := by
    rw [hm.1]; exact min_eq_left hm.2.1
  rw [rowExpArg_def, rawYHat_eq A d b eps ts.walk hv i, hmin]
  ring

private lemma sum_sq_signedRows_mul_sq_le_one {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : ∀ r c, |A r c| ≤ 1) (S : Finset (Fin n)) {v : Fin n → ℝ} (hv_unit : v ⬝ᵥ v = 1)
    (i : Fin (2 * m)) :
    ∑ j ∈ S, (signedRows A i j) ^ 2 * (v j) ^ 2 ≤ 1 := by
  calc ∑ j ∈ S, (signedRows A i j) ^ 2 * (v j) ^ 2
      ≤ ∑ j ∈ S, (v j) ^ 2 := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have ha : (signedRows A i j) ^ 2 ≤ 1 := by
          rw [← sq_abs (signedRows A i j)]
          nlinarith [abs_signedRows_le_one hA i j, abs_nonneg (signedRows A i j)]
        exact mul_le_of_le_one_left (sq_nonneg _) ha
    _ ≤ ∑ j : Fin n, (v j) ^ 2 := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
    _ = v ⬝ᵥ v := by simp only [dotProduct, sq]
    _ = 1 := hv_unit

/-- Uniform increment bounds (`eq:increment-bounds`) for `i ∈ ℐ_l(ts.walk)` and
`v ∈ (walkCovPMF A d b ts.walk).support`. -/
theorem abs_rowGrad_term_and_quad_term_le {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {d b eps : ℝ} {z : Fin n → ℝ} {R : Finset (Fin n)} {ts : TrackedWalkState m n}
    (hA : ∀ r c, |A r c| ≤ 1) (hd : d₀_val ≤ d) (hb_low : C_val * √d ≤ b)
    (hbd : b ≤ c₀_val * d) (hd_col : ∀ j : Fin n, absColSum A j ≤ d)
    (halive : 100 < ts.walk.alive.card) (htrack : TrackedInvariant A d b z eps R ts)
    {v : Fin n → ℝ} (hv : v ∈ (walkCovPMF A d b ts.walk).support)
    {i : Fin (2 * m)} {l : ℕ} (hi : i ∈ trackedActiveRows A d b R ts.walk l) :
    |expLambda b l * (rowGrad A d b ts.walk i ⬝ᵥ v)| ≤ 2 ∧
      0 ≤ expLambda b l * walkBeta d b l *
        ∑ j ∈ ts.walk.alive, (signedRows A i j) ^ 2 * (v j) ^ 2 ∧
      expLambda b l * walkBeta d b l *
        ∑ j ∈ ts.walk.alive, (signedRows A i j) ^ 2 * (v j) ^ 2 ≤ 1 / 1000 := by
  have hd_val : 100000 ≤ d := by rw [d₀_val_def] at hd; exact hd
  have hb_val : 250 * √d ≤ b := by rw [C_val_def] at hb_low; exact hb_low
  have hbd' : b ≤ d := by rw [c₀_val_def, one_mul] at hbd; exact hbd
  have hd_pos : 0 < d := by linarith
  have hb_pos : 0 < b := lt_of_lt_of_le (mul_pos (by norm_num) (Real.sqrt_pos.mpr hd_pos)) hb_val
  have hpre : WalkCovPrecond A d b ts.walk :=
    walkCovPrecond_of_walkInvariant hd_pos hb_pos hbd' hd_col halive htrack.walk_inv
  have hv_unit : v ⬝ᵥ v = 1 := walkCovPMF_unit_norm hpre v hv
  have hm := (mem_mediumRows_iff A d b ts.walk l i).mp
    ((mem_trackedActiveRows_iff A d b R ts.walk l i).mp hi).2.1
  have hdot := abs_dotProduct_rowGrad_le hd_pos hb_pos hbd' hA htrack.walk_inv.x_abs_le_one
    hm.2.2.2 hv_unit.le
  have hlamH := expLambda_mul_sqrt_walkH_le hd_pos hb_val l
  have hlin : |expLambda b l * (rowGrad A d b ts.walk i ⬝ᵥ v)| ≤ 2 := by
    rw [abs_mul, abs_of_nonneg (expLambda_nonneg hb_pos.le l)]
    calc expLambda b l * |rowGrad A d b ts.walk i ⬝ᵥ v|
        ≤ expLambda b l * (2 * √(walkH d l)) :=
          mul_le_mul_of_nonneg_left hdot (expLambda_nonneg hb_pos.le l)
      _ = 2 * (expLambda b l * √(walkH d l)) := by ring
      _ ≤ 2 * 1 := mul_le_mul_of_nonneg_left hlamH (by norm_num)
      _ = 2 := by ring
  have hsum_nonneg : 0 ≤ ∑ j ∈ ts.walk.alive, (signedRows A i j) ^ 2 * (v j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hsum_le : ∑ j ∈ ts.walk.alive, (signedRows A i j) ^ 2 * (v j) ^ 2 ≤ 1 :=
    sum_sq_signedRows_mul_sq_le_one hA ts.walk.alive hv_unit i
  have hlamβ_nonneg : 0 ≤ expLambda b l * walkBeta d b l :=
    mul_nonneg (expLambda_nonneg hb_pos.le l) (walkBeta_nonneg hd_pos.le hb_pos.le l)
  have hlamβ_le : expLambda b l * walkBeta d b l ≤ 1 / 1000 :=
    expLambda_mul_walkBeta_le hd_val hb_val hbd' hm.2.1
  refine ⟨hlin, mul_nonneg hlamβ_nonneg hsum_nonneg, ?_⟩
  calc expLambda b l * walkBeta d b l *
        ∑ j ∈ ts.walk.alive, (signedRows A i j) ^ 2 * (v j) ^ 2
      ≤ (expLambda b l * walkBeta d b l) * 1 := mul_le_mul_of_nonneg_left hsum_le hlamβ_nonneg
    _ = expLambda b l * walkBeta d b l := mul_one _
    _ ≤ 1 / 1000 := hlamβ_le

/-- Uniform magnitude bound `|rowExpArg| ≤ 3 * eps` for `0 ≤ eps ≤ 1`. -/
theorem abs_rowExpArg_le {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {d b eps : ℝ} {z : Fin n → ℝ} {R : Finset (Fin n)} {ts : TrackedWalkState m n}
    (hA : ∀ r c, |A r c| ≤ 1) (hd : d₀_val ≤ d) (hb_low : C_val * √d ≤ b)
    (hbd : b ≤ c₀_val * d) (hd_col : ∀ j : Fin n, absColSum A j ≤ d)
    (heps0 : 0 ≤ eps) (heps1 : eps ≤ 1) (halive : 100 < ts.walk.alive.card)
    (htrack : TrackedInvariant A d b z eps R ts)
    {v : Fin n → ℝ} (hv : v ∈ (walkCovPMF A d b ts.walk).support)
    {i : Fin (2 * m)} {l : ℕ} (hi : i ∈ trackedActiveRows A d b R ts.walk l) :
    |rowExpArg A d b eps ts v i l| ≤ 3 * eps := by
  have hv_supp := walkCovPMF_notMem_alive A d b ts.walk v hv
  obtain ⟨hlin, hq0, hq1⟩ := abs_rowGrad_term_and_quad_term_le hA hd hb_low hbd hd_col halive
    htrack hv hi
  rw [rowExpArg_eq A R hv_supp hi]
  set u := expLambda b l * (rowGrad A d b ts.walk i ⬝ᵥ v)
  set q := expLambda b l * walkBeta d b l *
    ∑ j ∈ ts.walk.alive, (signedRows A i j) ^ 2 * (v j) ^ 2
  calc |eps * u - eps ^ 2 * q|
      ≤ |eps * u| + |eps ^ 2 * q| := abs_sub _ _
    _ = eps * |u| + eps ^ 2 * q := by
        rw [abs_mul, abs_of_nonneg heps0, abs_of_nonneg (mul_nonneg (sq_nonneg eps) hq0)]
    _ ≤ eps * 2 + eps * (1 / 1000) := by
        have heps_sq : eps ^ 2 ≤ eps := by nlinarith
        refine add_le_add (mul_le_mul_of_nonneg_left hlin heps0) ?_
        calc eps ^ 2 * q ≤ eps ^ 2 * (1 / 1000) := mul_le_mul_of_nonneg_left hq1 (sq_nonneg eps)
          _ ≤ eps * (1 / 1000) := mul_le_mul_of_nonneg_right heps_sq (by norm_num)
    _ ≤ 3 * eps := by linarith

/-- Uniform Lipschitz bound `|trackedXHat - trackedX| ≤ 6 * trackedX * eps` for all rows `i` and
levels `l` when `0 ≤ eps ≤ 1 / 3`. -/
theorem abs_trackedXHat_sub_trackedX_le {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {d b eps : ℝ} {z : Fin n → ℝ} {R : Finset (Fin n)} {ts : TrackedWalkState m n}
    (hA : ∀ r c, |A r c| ≤ 1) (hd : d₀_val ≤ d) (hb_low : C_val * √d ≤ b)
    (hbd : b ≤ c₀_val * d) (hd_col : ∀ j : Fin n, absColSum A j ≤ d)
    (heps0 : 0 ≤ eps) (heps1 : eps ≤ 1 / 3) (halive : 100 < ts.walk.alive.card)
    (htrack : TrackedInvariant A d b z eps R ts)
    {v : Fin n → ℝ} (hv : v ∈ (walkCovPMF A d b ts.walk).support)
    (i : Fin (2 * m)) (l : ℕ) :
    |trackedXHat A d b eps R ts v i l - trackedX A d b R ts i l| ≤
      6 * trackedX A d b R ts i l * eps := by
  by_cases hi : i ∈ trackedActiveRows A d b R ts.walk l
  · have harg := abs_rowExpArg_le hA hd hb_low hbd hd_col heps0 (by linarith) halive htrack hv hi
    have harg1 : |rowExpArg A d b eps ts v i l| ≤ 1 := by linarith
    have hexp := abs_exp_sub_one_le harg1
    have hxpos := trackedX_pos htrack i l
    rw [trackedXHat_eq_trackedX_mul_exp htrack v hi]
    calc |trackedX A d b R ts i l * Real.exp (rowExpArg A d b eps ts v i l) -
            trackedX A d b R ts i l|
        = trackedX A d b R ts i l * |Real.exp (rowExpArg A d b eps ts v i l) - 1| := by
          rw [← mul_sub_one, abs_mul, abs_of_pos hxpos]
      _ ≤ trackedX A d b R ts i l * (2 * |rowExpArg A d b eps ts v i l|) :=
          mul_le_mul_of_nonneg_left hexp hxpos.le
      _ ≤ trackedX A d b R ts i l * (2 * (3 * eps)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left harg (by norm_num)) hxpos.le
      _ = 6 * trackedX A d b R ts i l * eps := by ring
  · rw [trackedXHat_eq_trackedX_of_notMem A d b eps R ts v hi, sub_self, abs_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) (trackedX_pos htrack i l).le) heps0

/-- Second-order Taylor expansion (`eq:row-expansion`) of `Real.exp (rowExpArg)` with uniform
remainder bound `7 * eps ^ 3` when `0 ≤ eps ≤ 1 / 3`. -/
theorem abs_exp_rowExpArg_sub_taylor_le {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {d b eps : ℝ} {z : Fin n → ℝ} {R : Finset (Fin n)} {ts : TrackedWalkState m n}
    (hA : ∀ r c, |A r c| ≤ 1) (hd : d₀_val ≤ d) (hb_low : C_val * √d ≤ b)
    (hbd : b ≤ c₀_val * d) (hd_col : ∀ j : Fin n, absColSum A j ≤ d)
    (heps0 : 0 ≤ eps) (heps1 : eps ≤ 1 / 3) (halive : 100 < ts.walk.alive.card)
    (htrack : TrackedInvariant A d b z eps R ts)
    {v : Fin n → ℝ} (hv : v ∈ (walkCovPMF A d b ts.walk).support)
    {i : Fin (2 * m)} {l : ℕ} (hi : i ∈ trackedActiveRows A d b R ts.walk l) :
    let u := expLambda b l * (rowGrad A d b ts.walk i ⬝ᵥ v)
    let q := expLambda b l * walkBeta d b l *
      ∑ j ∈ ts.walk.alive, (signedRows A i j) ^ 2 * (v j) ^ 2
    |Real.exp (rowExpArg A d b eps ts v i l) -
        (1 + eps * u + eps ^ 2 * (u ^ 2 / 2 - q))| ≤ 7 * eps ^ 3 := by
  intro u q
  have hv_supp := walkCovPMF_notMem_alive A d b ts.walk v hv
  obtain ⟨hlin, hq0, hq1⟩ := abs_rowGrad_term_and_quad_term_le hA hd hb_low hbd hd_col halive
    htrack hv hi
  have harg := abs_rowExpArg_le hA hd hb_low hbd hd_col heps0 (by linarith) halive htrack hv hi
  have harg1 : |rowExpArg A d b eps ts v i l| ≤ 1 := by linarith
  have hexp := abs_exp_sub_quad_le harg1
  have hcube : (2 / 9 : ℝ) * |rowExpArg A d b eps ts v i l| ^ 3 ≤ 6 * eps ^ 3 := by
    have hp := pow_le_pow_left₀ (abs_nonneg _) harg 3
    calc (2 / 9 : ℝ) * |rowExpArg A d b eps ts v i l| ^ 3
        ≤ (2 / 9 : ℝ) * (3 * eps) ^ 3 := mul_le_mul_of_nonneg_left hp (by norm_num)
      _ = 6 * eps ^ 3 := by ring
  have hdiff_eq :
      (1 + rowExpArg A d b eps ts v i l + (rowExpArg A d b eps ts v i l) ^ 2 / 2) -
        (1 + eps * u + eps ^ 2 * (u ^ 2 / 2 - q)) =
        eps ^ 3 * (-u * q + eps * q ^ 2 / 2) := by
    rw [rowExpArg_eq A R hv_supp hi]
    dsimp only [u, q]
    ring
  have hpoly : |(1 + rowExpArg A d b eps ts v i l + (rowExpArg A d b eps ts v i l) ^ 2 / 2) -
      (1 + eps * u + eps ^ 2 * (u ^ 2 / 2 - q))| ≤ 1 * eps ^ 3 := by
    rw [hdiff_eq, abs_mul, abs_of_nonneg (pow_nonneg heps0 3)]
    have hcoeff : |-u * q + eps * q ^ 2 / 2| ≤ 1 := by
      calc |-u * q + eps * q ^ 2 / 2|
          ≤ |-u * q| + |eps * q ^ 2 / 2| := abs_add_le _ _
        _ = |u| * q + eps * q ^ 2 / 2 := by
            rw [abs_mul, abs_neg, abs_of_nonneg hq0,
              abs_of_nonneg (div_nonneg (mul_nonneg heps0 (sq_nonneg q)) (by norm_num))]
        _ ≤ 2 * (1 / 1000) + (1 / 3) * (1 / 1000) ^ 2 / 2 := by
            have hq_sq : q ^ 2 ≤ (1 / 1000 : ℝ) ^ 2 := pow_le_pow_left₀ hq0 hq1 2
            nlinarith
        _ ≤ 1 := by norm_num
    nlinarith [pow_nonneg heps0 3]
  have htri := abs_sub_le (Real.exp (rowExpArg A d b eps ts v i l))
    (1 + rowExpArg A d b eps ts v i l + (rowExpArg A d b eps ts v i l) ^ 2 / 2)
    (1 + eps * u + eps ^ 2 * (u ^ 2 / 2 - q))
  linarith

/-- Pointwise quadratic expansion for `trackedXHat - trackedX` on active rows (`eq:row-expansion`).
-/
theorem abs_trackedXHat_sub_trackedX_quad_le {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {d b eps : ℝ} {z : Fin n → ℝ} {R : Finset (Fin n)} {ts : TrackedWalkState m n}
    (hA : ∀ r c, |A r c| ≤ 1) (hd : d₀_val ≤ d) (hb_low : C_val * √d ≤ b)
    (hbd : b ≤ c₀_val * d) (hd_col : ∀ j : Fin n, absColSum A j ≤ d)
    (heps0 : 0 ≤ eps) (heps1 : eps ≤ 1 / 3) (halive : 100 < ts.walk.alive.card)
    (htrack : TrackedInvariant A d b z eps R ts)
    {v : Fin n → ℝ} (hv : v ∈ (walkCovPMF A d b ts.walk).support)
    {i : Fin (2 * m)} {l : ℕ} (hi : i ∈ trackedActiveRows A d b R ts.walk l) :
    let u := expLambda b l * (rowGrad A d b ts.walk i ⬝ᵥ v)
    let q := expLambda b l * walkBeta d b l *
      ∑ j ∈ ts.walk.alive, (signedRows A i j) ^ 2 * (v j) ^ 2
    |(trackedXHat A d b eps R ts v i l - trackedX A d b R ts i l) -
        trackedX A d b R ts i l * (eps * u + eps ^ 2 * (u ^ 2 / 2 - q))| ≤
      7 * trackedX A d b R ts i l * eps ^ 3 := by
  intro u q
  have hxpos := trackedX_pos htrack i l
  have hrem := abs_exp_rowExpArg_sub_taylor_le hA hd hb_low hbd hd_col heps0 heps1 halive htrack
    hv hi
  have heq :
      (trackedXHat A d b eps R ts v i l - trackedX A d b R ts i l) -
        trackedX A d b R ts i l * (eps * u + eps ^ 2 * (u ^ 2 / 2 - q)) =
        trackedX A d b R ts i l * (Real.exp (rowExpArg A d b eps ts v i l) -
          (1 + eps * u + eps ^ 2 * (u ^ 2 / 2 - q))) := by
    rw [trackedXHat_eq_trackedX_mul_exp htrack v hi]
    ring
  rw [heq, abs_mul, abs_of_pos hxpos]
  calc trackedX A d b R ts i l * |Real.exp (rowExpArg A d b eps ts v i l) -
          (1 + eps * u + eps ^ 2 * (u ^ 2 / 2 - q))|
      ≤ trackedX A d b R ts i l * (7 * eps ^ 3) := mul_le_mul_of_nonneg_left hrem hxpos.le
    _ = 7 * trackedX A d b R ts i l * eps ^ 3 := by ring

end RowExpansion

/-! ### Row-Wise Expected Drift (`eq:row-drift`) -/

section ExpectedRowDrift

/-- Coordinate-covariance transfer on `rowGrad`:
`E[(u_i · v)^2] ≤ 24 * ∑ j ∈ alive, a_{ij}^2 E[v_j^2]`. -/
theorem rowGrad_sq_expectation_le {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {d b eps : ℝ} {z : Fin n → ℝ} {st : WalkState m n}
    (hA : ∀ r c, |A r c| ≤ 1) (hd : 0 < d) (hb : 0 < b) (hbd : b ≤ d)
    (hd_col : ∀ j : Fin n, absColSum A j ≤ d) (halive : 100 < st.alive.card)
    (hinv : WalkInvariant A d b z eps st) (i : Fin (2 * m)) :
    ∑' v : Fin n → ℝ, (walkCovPMF A d b st v).toReal * (rowGrad A d b st i ⬝ᵥ v) ^ 2 ≤
      24 * ∑ j ∈ st.alive, (signedRows A i j) ^ 2 *
        ∑' v : Fin n → ℝ, (walkCovPMF A d b st v).toReal * (v j) ^ 2 := by
  have hpre : WalkCovPrecond A d b st :=
    walkCovPrecond_of_walkInvariant hd hb hbd hd_col halive hinv
  have hcoord := walkCovPMF_coord_cov_le hpre (rowGrad A d b st i)
  refine hcoord.trans ?_
  have hsum_le :
      ∑ j ∈ st.alive, (rowGrad A d b st i j) ^ 2 *
          ∑' v : Fin n → ℝ, (walkCovPMF A d b st v).toReal * (v j) ^ 2 ≤
        4 * ∑ j ∈ st.alive, (signedRows A i j) ^ 2 *
          ∑' v : Fin n → ℝ, (walkCovPMF A d b st v).toReal * (v j) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hgrad_sq : (rowGrad A d b st i j) ^ 2 ≤ 4 * (signedRows A i j) ^ 2 := by
      have h1 := abs_rowGrad_le_two_mul hd hb hbd hA hinv.x_abs_le_one i j
      have hsq := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rw [sq_abs, mul_pow, sq_abs] at hsq
      linarith
    have hexp_nonneg : 0 ≤ ∑' v : Fin n → ℝ, (walkCovPMF A d b st v).toReal * (v j) ^ 2 :=
      tsum_nonneg fun v ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
    calc (rowGrad A d b st i j) ^ 2 *
            ∑' v : Fin n → ℝ, (walkCovPMF A d b st v).toReal * (v j) ^ 2
        ≤ (4 * (signedRows A i j) ^ 2) *
            ∑' v : Fin n → ℝ, (walkCovPMF A d b st v).toReal * (v j) ^ 2 :=
          mul_le_mul_of_nonneg_right hgrad_sq hexp_nonneg
      _ = 4 * ((signedRows A i j) ^ 2 *
            ∑' v : Fin n → ℝ, (walkCovPMF A d b st v).toReal * (v j) ^ 2) := by ring
  linarith

/-- For any `μ : PMF α` with `μ.support ⊆ (s : Set α)`, `∑ a ∈ s, (μ a).toReal = 1`. -/
theorem sum_toReal_eq_one_of_support_subset {α : Type*} (μ : PMF α) {s : Finset α}
    (hs : μ.support ⊆ (s : Set α)) : ∑ a ∈ s, (μ a).toReal = 1 := by
  have hs_enn : ∑ a ∈ s, μ a = 1 :=
    (μ.toOuterMeasure_apply_finset s).symm.trans ((μ.toOuterMeasure_apply_eq_one_iff s).mpr hs)
  rw [← ENNReal.toReal_sum (fun a _ ↦ PMF.apply_ne_top μ a), hs_enn, ENNReal.toReal_one]

/-- Equation `eq:row-drift`: conditional expected increment bound for each active row `i ∈ ℐ_l`
under `TrackedInvariant` when `0 ≤ eps ≤ 1 / 3`. -/
theorem row_expected_drift_le {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {d b eps : ℝ} {z : Fin n → ℝ} {R : Finset (Fin n)} {ts : TrackedWalkState m n}
    (hA : ∀ r c, |A r c| ≤ 1) (hd : d₀_val ≤ d) (hb_low : C_val * √d ≤ b)
    (hbd : b ≤ c₀_val * d) (hd_col : ∀ j : Fin n, absColSum A j ≤ d)
    (heps0 : 0 ≤ eps) (heps1 : eps ≤ 1 / 3) (halive : 100 < ts.walk.alive.card)
    (htrack : TrackedInvariant A d b z eps R ts) {i : Fin (2 * m)} {l : ℕ}
    (hi : i ∈ trackedActiveRows A d b R ts.walk l) :
    ∑' v : Fin n → ℝ, (walkCovPMF A d b ts.walk v).toReal *
        (trackedXHat A d b eps R ts v i l - trackedX A d b R ts i l) ≤
      -(expLambda b l * expTheta d b l / 2) * trackedX A d b R ts i l * eps ^ 2 *
        (∑' v : Fin n → ℝ, (walkCovPMF A d b ts.walk v).toReal *
          (rowGrad A d b ts.walk i ⬝ᵥ v) ^ 2) +
        7 * trackedX A d b R ts i l * eps ^ 3 := by
  classical
  have hd_val : 100000 ≤ d := by rw [d₀_val_def] at hd; exact hd
  have hb_val : 250 * √d ≤ b := by rw [C_val_def] at hb_low; exact hb_low
  have hbd' : b ≤ d := by rw [c₀_val_def, one_mul] at hbd; exact hbd
  have hd_pos : 0 < d := by linarith
  have hb_pos : 0 < b := lt_of_lt_of_le (mul_pos (by norm_num) (Real.sqrt_pos.mpr hd_pos)) hb_val
  let μ := walkCovPMF A d b ts.walk
  let s : Finset (Fin n → ℝ) := (walkCovPMF_support_finite A d b ts.walk).toFinset
  have hs_sub : μ.support ⊆ (s : Set (Fin n → ℝ)) := fun v hv ↦ by simpa [s] using hv
  have hs_sum_one : ∑ v ∈ s, (μ v).toReal = 1 := sum_toReal_eq_one_of_support_subset μ hs_sub
  let X : ℝ := trackedX A d b R ts i l
  let lam : ℝ := expLambda b l
  let beta : ℝ := walkBeta d b l
  let theta : ℝ := expTheta d b l
  let u : (Fin n → ℝ) → ℝ := fun v ↦ lam * (rowGrad A d b ts.walk i ⬝ᵥ v)
  let q : (Fin n → ℝ) → ℝ := fun v ↦
    lam * beta * ∑ j ∈ ts.walk.alive, (signedRows A i j) ^ 2 * (v j) ^ 2
  have hpt : ∀ v ∈ s,
      trackedXHat A d b eps R ts v i l - X ≤
        X * (eps * u v + eps ^ 2 * ((u v) ^ 2 / 2 - q v)) + 7 * X * eps ^ 3 := by
    intro v hv
    have hv_supp : v ∈ (walkCovPMF A d b ts.walk).support := by simpa [s] using hv
    have hquad := abs_trackedXHat_sub_trackedX_quad_le hA hd hb_low hbd hd_col heps0 heps1
      halive htrack hv_supp hi
    dsimp only at hquad
    linarith [(abs_le.mp hquad).2]
  have hsum_le :
      ∑' v : Fin n → ℝ, (μ v).toReal * (trackedXHat A d b eps R ts v i l - X) ≤
        ∑ v ∈ s, (μ v).toReal *
          (X * (eps * u v + eps ^ 2 * ((u v) ^ 2 / 2 - q v)) + 7 * X * eps ^ 3) := by
    rw [tsum_eq_sum_of_support_subset μ hs_sub]
    exact Finset.sum_le_sum fun v hv ↦
      mul_le_mul_of_nonneg_left (hpt v hv) ENNReal.toReal_nonneg
  have hlin_zero : ∑ v ∈ s, (μ v).toReal * (rowGrad A d b ts.walk i ⬝ᵥ v) = 0 := by
    rw [← tsum_eq_sum_of_support_subset μ hs_sub]
    exact walkCovPMF_mean_zero A d b ts.walk (rowGrad A d b ts.walk i)
  have hcoord_sq :
      ∑' v : Fin n → ℝ, (μ v).toReal * (rowGrad A d b ts.walk i ⬝ᵥ v) ^ 2 ≤
        24 * ∑ j ∈ ts.walk.alive, (signedRows A i j) ^ 2 *
          ∑' v : Fin n → ℝ, (μ v).toReal * (v j) ^ 2 :=
    rowGrad_sq_expectation_le hA hd_pos hb_pos hbd' hd_col halive htrack.walk_inv i
  have hquad_ge :
      ∑' v : Fin n → ℝ, (μ v).toReal * (rowGrad A d b ts.walk i ⬝ᵥ v) ^ 2 ≤
        24 * ∑ j ∈ ts.walk.alive, (signedRows A i j) ^ 2 *
          ∑ v ∈ s, (μ v).toReal * (v j) ^ 2 := by
    refine hcoord_sq.trans_eq ?_
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [tsum_eq_sum_of_support_subset μ hs_sub]
  have hlin_expand :
      ∑ v ∈ s, (μ v).toReal * (X * (eps * u v)) = 0 := by
    calc ∑ v ∈ s, (μ v).toReal * (X * (eps * u v))
        = (X * eps * lam) * ∑ v ∈ s, (μ v).toReal * (rowGrad A d b ts.walk i ⬝ᵥ v) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ ↦ by dsimp only [u]; ring
      _ = 0 := by rw [hlin_zero, mul_zero]
  have hu2_expand :
      ∑ v ∈ s, (μ v).toReal * (X * (eps ^ 2 * ((u v) ^ 2 / 2))) =
        X * eps ^ 2 * (lam ^ 2 / 2) *
          ∑' v : Fin n → ℝ, (μ v).toReal * (rowGrad A d b ts.walk i ⬝ᵥ v) ^ 2 := by
    rw [tsum_eq_sum_of_support_subset μ hs_sub, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ by dsimp only [u]; ring
  have hq_expand :
      ∑ v ∈ s, (μ v).toReal * (X * (eps ^ 2 * q v)) =
        X * eps ^ 2 * (lam * theta) *
          (24 * ∑ j ∈ ts.walk.alive, (signedRows A i j) ^ 2 *
            ∑ v ∈ s, (μ v).toReal * (v j) ^ 2) := by
    have hbeta : beta = 24 * theta := by
      dsimp only [beta, theta]
      rw [expTheta_def]
      ring
    calc ∑ v ∈ s, (μ v).toReal * (X * (eps ^ 2 * q v))
        = ∑ v ∈ s, ∑ j ∈ ts.walk.alive,
            (X * eps ^ 2 * (lam * beta)) *
              ((signedRows A i j) ^ 2 * ((μ v).toReal * (v j) ^ 2)) := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          dsimp only [q]
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = X * eps ^ 2 * (lam * beta) *
            ∑ j ∈ ts.walk.alive, (signedRows A i j) ^ 2 *
              ∑ v ∈ s, (μ v).toReal * (v j) ^ 2 := by
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.mul_sum, ← Finset.mul_sum]
      _ = X * eps ^ 2 * (lam * theta) *
            (24 * ∑ j ∈ ts.walk.alive, (signedRows A i j) ^ 2 *
              ∑ v ∈ s, (μ v).toReal * (v j) ^ 2) := by rw [hbeta]; ring
  have hconst_expand :
      ∑ v ∈ s, (μ v).toReal * (7 * X * eps ^ 3) = 7 * X * eps ^ 3 := by
    rw [← Finset.sum_mul, hs_sum_one, one_mul]
  have hsplit_sum :
      ∑ v ∈ s, (μ v).toReal *
          (X * (eps * u v + eps ^ 2 * ((u v) ^ 2 / 2 - q v)) + 7 * X * eps ^ 3) =
        (∑ v ∈ s, (μ v).toReal * (X * (eps * u v))) +
        (∑ v ∈ s, (μ v).toReal * (X * (eps ^ 2 * ((u v) ^ 2 / 2)))) -
        (∑ v ∈ s, (μ v).toReal * (X * (eps ^ 2 * q v))) +
        (∑ v ∈ s, (μ v).toReal * (7 * X * eps ^ 3)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ by ring
  have hX_pos : 0 < X := trackedX_pos htrack i l
  have hlam_nonneg : 0 ≤ lam := expLambda_nonneg hb_pos.le l
  have htheta_pos : 0 < theta := expTheta_pos hd_pos hb_pos l
  have hlam_le_theta : lam ≤ theta := by
    have hdiv := expLambda_div_expTheta_le_one hd_pos hb_val l
    exact (div_le_one htheta_pos).mp hdiv
  have hcoeff_nonneg : 0 ≤ X * eps ^ 2 * (lam * theta) :=
    mul_nonneg (mul_nonneg hX_pos.le (sq_nonneg eps)) (mul_nonneg hlam_nonneg htheta_pos.le)
  have hq_lb :
      X * eps ^ 2 * (lam * theta) *
          (∑' v : Fin n → ℝ, (μ v).toReal * (rowGrad A d b ts.walk i ⬝ᵥ v) ^ 2) ≤
        ∑ v ∈ s, (μ v).toReal * (X * (eps ^ 2 * q v)) := by
    rw [hq_expand]
    exact mul_le_mul_of_nonneg_left hquad_ge hcoeff_nonneg
  have hquad_diff :
      X * eps ^ 2 * (lam ^ 2 / 2 - lam * theta) *
          (∑' v : Fin n → ℝ, (μ v).toReal * (rowGrad A d b ts.walk i ⬝ᵥ v) ^ 2) ≤
        -(lam * theta / 2) * X * eps ^ 2 *
          (∑' v : Fin n → ℝ, (μ v).toReal * (rowGrad A d b ts.walk i ⬝ᵥ v) ^ 2) := by
    have hlam2 : lam ^ 2 ≤ lam * theta := by nlinarith
    have hts_nonneg :
        0 ≤ ∑' v : Fin n → ℝ, (μ v).toReal * (rowGrad A d b ts.walk i ⬝ᵥ v) ^ 2 :=
      tsum_nonneg fun v ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
    have hfac : X * eps ^ 2 * (lam ^ 2 / 2 - lam * theta) ≤ -(lam * theta / 2) * X * eps ^ 2 := by
      have hsub : lam ^ 2 / 2 - lam * theta ≤ -(lam * theta / 2) := by linarith
      calc X * eps ^ 2 * (lam ^ 2 / 2 - lam * theta)
          ≤ X * eps ^ 2 * -(lam * theta / 2) :=
            mul_le_mul_of_nonneg_left hsub (mul_nonneg hX_pos.le (sq_nonneg eps))
        _ = -(lam * theta / 2) * X * eps ^ 2 := by ring
    exact mul_le_mul_of_nonneg_right hfac hts_nonneg
  rw [hsplit_sum, hlin_expand, hu2_expand, hconst_expand, zero_add] at hsum_le
  have hcombine :
      X * eps ^ 2 * (lam ^ 2 / 2) *
            (∑' v : Fin n → ℝ, (μ v).toReal * (rowGrad A d b ts.walk i ⬝ᵥ v) ^ 2) -
          (∑ v ∈ s, (μ v).toReal * (X * (eps ^ 2 * q v))) ≤
        X * eps ^ 2 * (lam ^ 2 / 2 - lam * theta) *
          (∑' v : Fin n → ℝ, (μ v).toReal * (rowGrad A d b ts.walk i ⬝ᵥ v) ^ 2) := by
    linarith
  linarith

end ExpectedRowDrift

end Papers.arxiv_2609_19714
