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

public import Papers.arxiv_2609_19714.PotentialExpansion

/-!
# Level and Total Exponential-Potential Variance Bounds (`eq:level-variance`, `eq:all-variance`)

This module derives the level-`l` variance bound `eq:level-variance` via `walkCovPMF_row_cov_le`
and sums across levels using Cauchy--Schwarz and `∑ (l + 1)⁻³ ≤ 2` (`eq:all-variance`) in
Section 3.3 of Dylan J. Altschuler's paper *"Improved Algorithms for Beck--Fiala with Bounded
Sets"*.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2609_19714

/-! ### Variance Bounds (`eq:level-variance`, `eq:all-variance`) -/

section VarianceBounds

private lemma expLambda_div_expTheta_eq {d b : ℝ} (hb : 0 < b) (l : ℕ) :
    expLambda b l / expTheta d b l =
      (48000 * d / b ^ 2) / (((l : ℝ) + 1) ^ 3 * (2 : ℝ) ^ l) := by
  rw [expLambda_def, expTheta_def, walkBeta_def, walkB_def, walkH_eq, inv_pow, inv_pow]
  have hlne : ((l : ℝ) + 1) ≠ 0 := by linarith [show (0 : ℝ) ≤ (l : ℝ) from Nat.cast_nonneg l]
  have h5 : ((5 : ℝ) ^ l) ^ 2 = (25 : ℝ) ^ l := by
    rw [← pow_mul, mul_comm l 2, pow_mul]; norm_num
  have h50 : (50 : ℝ) ^ l = (25 : ℝ) ^ l * (2 : ℝ) ^ l := by rw [← mul_pow]; norm_num
  rw [h50]
  field_simp [hb.ne', hlne]
  rw [h5]
  ring

/-- Equation `eq:level-variance`: level-`l` variance bound
`E[Z_l^2] ≤ ((384000000 * d / b^3) / (l + 1)^3) * D_l`. -/
theorem walkZLevel_sq_expectation_le {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {d b eps : ℝ} {z : Fin n → ℝ} {R : Finset (Fin n)} {ts : TrackedWalkState m n}
    (hA : ∀ r c, |A r c| ≤ 1) (hd : 0 < d) (hb : 0 < b) (hbd : b ≤ d)
    (hd_col : ∀ j : Fin n, absColSum A j ≤ d) (halive : 100 < ts.walk.alive.card)
    (htrack : TrackedInvariant A d b z eps R ts) {l : ℕ} (hl : l ≤ walkL d b) :
    ∑' v : Fin n → ℝ, (walkCovPMF A d b ts.walk v).toReal * (walkZLevel A d b R ts v l) ^ 2 ≤
      ((384000000 * d / b ^ 3) / ((l : ℝ) + 1) ^ 3) * walkDLevel A d b R ts l := by
  classical
  have hpre : WalkCovPrecond A d b ts.walk :=
    walkCovPrecond_of_walkInvariant hd hb hbd hd_col halive htrack.walk_inv
  let c : Fin (2 * m) → ℝ := fun i ↦
    if i ∈ trackedActiveRows A d b R ts.walk l then
      rowWeight A R i * trackedX A d b R ts i l
    else 0
  let C_l : ℝ := expP l * expLambda b l / walkK d l
  have hC_nonneg : 0 ≤ C_l :=
    div_nonneg (mul_nonneg (expP_pos l).le (expLambda_nonneg hb.le l)) (walkK_pos hd l).le
  have hsub : trackedActiveRows A d b R ts.walk l ⊆ mediumRows A d b ts.walk l :=
    trackedActiveRows_subset_mediumRows A d b R ts.walk l
  have hZ_eq : ∀ v : Fin n → ℝ, walkZLevel A d b R ts v l =
      C_l * ∑ i ∈ mediumRows A d b ts.walk l, c i * (rowGrad A d b ts.walk i ⬝ᵥ v) := by
    intro v
    rw [walkZLevel_def]
    congr 1
    symm
    calc ∑ i ∈ mediumRows A d b ts.walk l, c i * (rowGrad A d b ts.walk i ⬝ᵥ v)
        = ∑ i ∈ trackedActiveRows A d b R ts.walk l,
            c i * (rowGrad A d b ts.walk i ⬝ᵥ v) := by
          refine (Finset.sum_subset hsub fun i _ hi ↦ ?_).symm
          simp only [c, hi, ↓reduceIte, zero_mul]
      _ = ∑ i ∈ trackedActiveRows A d b R ts.walk l,
            rowWeight A R i * trackedX A d b R ts i l * (rowGrad A d b ts.walk i ⬝ᵥ v) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          simp only [c, hi, ↓reduceIte]
  have hrow := walkCovPMF_row_cov_le hpre hl c
  have hscale :
      ∑' v : Fin n → ℝ, (walkCovPMF A d b ts.walk v).toReal * (walkZLevel A d b R ts v l) ^ 2 ≤
        C_l ^ 2 * walkAlpha d b l *
          ∑ i ∈ trackedActiveRows A d b R ts.walk l,
            (rowWeight A R i * trackedX A d b R ts i l) ^ 2 *
              ∑' v : Fin n → ℝ, (walkCovPMF A d b ts.walk v).toReal *
                (rowGrad A d b ts.walk i ⬝ᵥ v) ^ 2 := by
    calc ∑' v : Fin n → ℝ,
            (walkCovPMF A d b ts.walk v).toReal * (walkZLevel A d b R ts v l) ^ 2
        = C_l ^ 2 * ∑' v : Fin n → ℝ, (walkCovPMF A d b ts.walk v).toReal *
            (∑ i ∈ mediumRows A d b ts.walk l, c i * (rowGrad A d b ts.walk i ⬝ᵥ v)) ^ 2 := by
          rw [← tsum_mul_left]
          refine tsum_congr fun v ↦ ?_
          rw [hZ_eq v, mul_pow]
          ring
      _ ≤ C_l ^ 2 * (walkAlpha d b l *
            ∑ i ∈ mediumRows A d b ts.walk l, (c i) ^ 2 *
              ∑' v : Fin n → ℝ, (walkCovPMF A d b ts.walk v).toReal *
                (rowGrad A d b ts.walk i ⬝ᵥ v) ^ 2) :=
          mul_le_mul_of_nonneg_left hrow (sq_nonneg C_l)
      _ = C_l ^ 2 * walkAlpha d b l *
            ∑ i ∈ trackedActiveRows A d b R ts.walk l,
              (rowWeight A R i * trackedX A d b R ts i l) ^ 2 *
                ∑' v : Fin n → ℝ, (walkCovPMF A d b ts.walk v).toReal *
                  (rowGrad A d b ts.walk i ⬝ᵥ v) ^ 2 := by
          rw [mul_assoc]
          congr 2
          symm
          calc ∑ i ∈ trackedActiveRows A d b R ts.walk l,
                  (rowWeight A R i * trackedX A d b R ts i l) ^ 2 *
                    ∑' v : Fin n → ℝ, (walkCovPMF A d b ts.walk v).toReal *
                      (rowGrad A d b ts.walk i ⬝ᵥ v) ^ 2
              = ∑ i ∈ trackedActiveRows A d b R ts.walk l, (c i) ^ 2 *
                  ∑' v : Fin n → ℝ, (walkCovPMF A d b ts.walk v).toReal *
                    (rowGrad A d b ts.walk i ⬝ᵥ v) ^ 2 := by
                refine Finset.sum_congr rfl fun i hi ↦ ?_
                simp only [c, hi, ↓reduceIte]
            _ = ∑ i ∈ mediumRows A d b ts.walk l, (c i) ^ 2 *
                  ∑' v : Fin n → ℝ, (walkCovPMF A d b ts.walk v).toReal *
                    (rowGrad A d b ts.walk i ⬝ᵥ v) ^ 2 := by
                refine Finset.sum_subset hsub fun i _ hi ↦ ?_
                simp only [c, hi, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
                  zero_pow, zero_mul]
  have hwX_sq : ∀ i : Fin (2 * m),
      (rowWeight A R i * trackedX A d b R ts i l) ^ 2 ≤
        (expP l)⁻¹ * (rowWeight A R i * trackedX A d b R ts i l) := by
    intro i
    have hw0 := rowWeight_nonneg A R i
    have hw1 := rowWeight_le_one hA R i
    have hx0 := (trackedX_pos htrack i l).le
    have hx1 := trackedX_le_inv_expP hb htrack i l
    have hprod0 : 0 ≤ rowWeight A R i * trackedX A d b R ts i l := mul_nonneg hw0 hx0
    have hprod_le : rowWeight A R i * trackedX A d b R ts i l ≤ (expP l)⁻¹ := by
      calc rowWeight A R i * trackedX A d b R ts i l
          ≤ 1 * (expP l)⁻¹ := mul_le_mul hw1 hx1 hx0 zero_le_one
        _ = (expP l)⁻¹ := one_mul _
    rw [sq]
    exact mul_le_mul_of_nonneg_right hprod_le hprod0
  have hsum_drop :
      C_l ^ 2 * walkAlpha d b l * ∑ i ∈ trackedActiveRows A d b R ts.walk l,
          (rowWeight A R i * trackedX A d b R ts i l) ^ 2 *
            ∑' v : Fin n → ℝ, (walkCovPMF A d b ts.walk v).toReal *
              (rowGrad A d b ts.walk i ⬝ᵥ v) ^ 2 ≤
        (2 * (walkAlpha d b l / walkK d l) * (expLambda b l / expTheta d b l)) *
          walkDLevel A d b R ts l := by
    have hsum_le :
        ∑ i ∈ trackedActiveRows A d b R ts.walk l,
            (rowWeight A R i * trackedX A d b R ts i l) ^ 2 *
              ∑' v : Fin n → ℝ, (walkCovPMF A d b ts.walk v).toReal *
                (rowGrad A d b ts.walk i ⬝ᵥ v) ^ 2 ≤
          (expP l)⁻¹ * ∑ i ∈ trackedActiveRows A d b R ts.walk l,
            (rowWeight A R i * trackedX A d b R ts i l) *
              ∑' v : Fin n → ℝ, (walkCovPMF A d b ts.walk v).toReal *
                (rowGrad A d b ts.walk i ⬝ᵥ v) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hwX_sq i)
        (tsum_nonneg fun v ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))
    have hcoeff_eq :
        C_l ^ 2 * walkAlpha d b l * (expP l)⁻¹ =
          (2 * (walkAlpha d b l / walkK d l) * (expLambda b l / expTheta d b l)) *
            (expP l * expLambda b l * expTheta d b l / (2 * walkK d l)) := by
      have hp := (expP_pos l).ne'
      have hk := (walkK_pos hd l).ne'
      have hth := (expTheta_pos hd hb l).ne'
      dsimp only [C_l]
      field_simp [hp, hk, hth]
    calc C_l ^ 2 * walkAlpha d b l * ∑ i ∈ trackedActiveRows A d b R ts.walk l,
            (rowWeight A R i * trackedX A d b R ts i l) ^ 2 *
              ∑' v : Fin n → ℝ, (walkCovPMF A d b ts.walk v).toReal *
                (rowGrad A d b ts.walk i ⬝ᵥ v) ^ 2
        ≤ C_l ^ 2 * walkAlpha d b l * ((expP l)⁻¹ * ∑ i ∈ trackedActiveRows A d b R ts.walk l,
            (rowWeight A R i * trackedX A d b R ts i l) *
              ∑' v : Fin n → ℝ, (walkCovPMF A d b ts.walk v).toReal *
                (rowGrad A d b ts.walk i ⬝ᵥ v) ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_le (mul_nonneg (sq_nonneg C_l) (walkAlpha_pos d b l).le)
      _ = (2 * (walkAlpha d b l / walkK d l) * (expLambda b l / expTheta d b l)) *
            walkDLevel A d b R ts l := by
          rw [← mul_assoc, hcoeff_eq, mul_assoc, ← walkDLevel_def]
  have hratio : 2 * (walkAlpha d b l / walkK d l) * (expLambda b l / expTheta d b l) ≤
      (384000000 * d / b ^ 3) / ((l : ℝ) + 1) ^ 3 := by
    have h1 := walkAlpha_div_walkK_le hd hb hbd hl
    have h2 := expLambda_div_expTheta_eq (d := d) hb l
    have hl1 : (0 : ℝ) < (l : ℝ) + 1 := by
      linarith [show (0 : ℝ) ≤ (l : ℝ) from Nat.cast_nonneg l]
    have h2l : (0 : ℝ) < (2 : ℝ) ^ l := by positivity
    rw [h2]
    calc 2 * (walkAlpha d b l / walkK d l) *
            ((48000 * d / b ^ 2) / (((l : ℝ) + 1) ^ 3 * (2 : ℝ) ^ l))
        ≤ 2 * (4000 * (2 : ℝ) ^ l / b) *
            ((48000 * d / b ^ 2) / (((l : ℝ) + 1) ^ 3 * (2 : ℝ) ^ l)) := by
          gcongr
      _ = (384000000 * d / b ^ 3) / ((l : ℝ) + 1) ^ 3 := by
          field_simp [hb.ne', hl1.ne', h2l.ne']
          ring
  have hfinal := mul_le_mul_of_nonneg_right hratio (walkDLevel_nonneg hd hb htrack l)
  exact hscale.trans (hsum_drop.trans hfinal)

private lemma sum_inv_cube_pos_le (k : ℕ) (hk : 1 ≤ k) :
    ∑ l ∈ Finset.range k, (((l : ℝ) + 1) ^ 3)⁻¹ ≤ 2 - (k : ℝ)⁻¹ := by
  induction k, hk using Nat.le_induction with
  | base => simp; norm_num
  | succ k hk ih =>
    rw [Finset.sum_range_succ]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
    have hstep : (((k : ℝ) + 1) ^ 3)⁻¹ ≤ (k : ℝ)⁻¹ - ((k : ℝ) + 1)⁻¹ := by
      have hdiff : (k : ℝ)⁻¹ - ((k : ℝ) + 1)⁻¹ = 1 / ((k : ℝ) * ((k : ℝ) + 1)) := by
        field_simp [hk_pos.ne', hk1_pos.ne']
        ring
      rw [hdiff, one_div, inv_le_inv₀ (pow_pos hk1_pos 3) (mul_pos hk_pos hk1_pos)]
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hk_sq : (k : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith
      calc (k : ℝ) * ((k : ℝ) + 1) ≤ ((k : ℝ) + 1) ^ 2 * ((k : ℝ) + 1) := by gcongr
        _ = ((k : ℝ) + 1) ^ 3 := by ring
    push_cast
    linarith

private lemma sum_inv_cube_le_two (N : ℕ) :
    ∑ l ∈ Finset.range N, (((l : ℝ) + 1) ^ 3)⁻¹ ≤ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have h := sum_inv_cube_pos_le N hN
    have hpos : (0 : ℝ) ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg N)
    linarith

/-- Equation `eq:all-variance`: total variance bound
`E[Z^2] ≤ (768000000 * d / b^3) * D`. -/
theorem walkZ_sq_expectation_le {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {d b eps : ℝ} {z : Fin n → ℝ} {R : Finset (Fin n)} {ts : TrackedWalkState m n}
    (hA : ∀ r c, |A r c| ≤ 1) (hd : 0 < d) (hb : 0 < b) (hbd : b ≤ d)
    (hd_col : ∀ j : Fin n, absColSum A j ≤ d) (halive : 100 < ts.walk.alive.card)
    (htrack : TrackedInvariant A d b z eps R ts) :
    ∑' v : Fin n → ℝ, (walkCovPMF A d b ts.walk v).toReal * (walkZ A d b R ts v) ^ 2 ≤
      (768000000 * d / b ^ 3) * walkD A d b R ts := by
  classical
  let μ := walkCovPMF A d b ts.walk
  let s : Finset (Fin n → ℝ) := (walkCovPMF_support_finite A d b ts.walk).toFinset
  have hs : μ.support ⊆ (s : Set (Fin n → ℝ)) := fun v hv ↦ by simpa [s] using hv
  have hpt : ∀ v : Fin n → ℝ, (walkZ A d b R ts v) ^ 2 ≤
      2 * ∑ l ∈ Finset.range (walkL d b + 1),
        ((l : ℝ) + 1) ^ 3 * (walkZLevel A d b R ts v l) ^ 2 := by
    intro v
    let a : ℕ → ℝ := fun l ↦ (√(((l : ℝ) + 1) ^ 3))⁻¹
    let w : ℕ → ℝ := fun l ↦ √(((l : ℝ) + 1) ^ 3) * walkZLevel A d b R ts v l
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (walkL d b + 1)) a w
    have hprod : ∑ l ∈ Finset.range (walkL d b + 1), a l * w l = walkZ A d b R ts v := by
      rw [walkZ_def]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hl_pos : (0 : ℝ) < ((l : ℝ) + 1) ^ 3 := by
        have : (0 : ℝ) < (l : ℝ) + 1 := by
          linarith [show (0 : ℝ) ≤ (l : ℝ) from Nat.cast_nonneg l]
        positivity
      have hsq_pos : √(((l : ℝ) + 1) ^ 3) ≠ 0 := (Real.sqrt_pos.mpr hl_pos).ne'
      dsimp only [a, w]
      field_simp [hsq_pos]
    have ha_sq : ∑ l ∈ Finset.range (walkL d b + 1), (a l) ^ 2 ≤ 2 := by
      calc ∑ l ∈ Finset.range (walkL d b + 1), (a l) ^ 2
          = ∑ l ∈ Finset.range (walkL d b + 1), (((l : ℝ) + 1) ^ 3)⁻¹ := by
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            have hl_nonneg : (0 : ℝ) ≤ ((l : ℝ) + 1) ^ 3 := by positivity
            dsimp only [a]
            rw [inv_pow, Real.sq_sqrt hl_nonneg]
        _ ≤ 2 := sum_inv_cube_le_two _
    have hw_sq : ∑ l ∈ Finset.range (walkL d b + 1), (w l) ^ 2 =
        ∑ l ∈ Finset.range (walkL d b + 1),
          ((l : ℝ) + 1) ^ 3 * (walkZLevel A d b R ts v l) ^ 2 := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hl_nonneg : (0 : ℝ) ≤ ((l : ℝ) + 1) ^ 3 := by positivity
      dsimp only [w]
      rw [mul_pow, Real.sq_sqrt hl_nonneg]
    rw [hprod, hw_sq] at hcs
    have hw_nonneg : 0 ≤ ∑ l ∈ Finset.range (walkL d b + 1),
        ((l : ℝ) + 1) ^ 3 * (walkZLevel A d b R ts v l) ^ 2 :=
      Finset.sum_nonneg fun l _ ↦ mul_nonneg (by positivity) (sq_nonneg _)
    exact hcs.trans (mul_le_mul_of_nonneg_right ha_sq hw_nonneg)
  rw [tsum_eq_sum_of_support_subset μ hs]
  calc ∑ v ∈ s, (μ v).toReal * (walkZ A d b R ts v) ^ 2
      ≤ ∑ v ∈ s, (μ v).toReal *
          (2 * ∑ l ∈ Finset.range (walkL d b + 1),
            ((l : ℝ) + 1) ^ 3 * (walkZLevel A d b R ts v l) ^ 2) :=
        Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left (hpt v) ENNReal.toReal_nonneg
    _ = 2 * ∑ l ∈ Finset.range (walkL d b + 1), ((l : ℝ) + 1) ^ 3 *
          ∑ v ∈ s, (μ v).toReal * (walkZLevel A d b R ts v l) ^ 2 := by
        have hswap :
            ∑ v ∈ s, (μ v).toReal * (2 * ∑ l ∈ Finset.range (walkL d b + 1),
                ((l : ℝ) + 1) ^ 3 * (walkZLevel A d b R ts v l) ^ 2) =
              2 * ∑ v ∈ s, ∑ l ∈ Finset.range (walkL d b + 1),
                ((l : ℝ) + 1) ^ 3 * ((μ v).toReal * (walkZLevel A d b R ts v l) ^ 2) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ ↦ by ring
        rw [hswap, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun l _ ↦ by rw [← Finset.mul_sum]
    _ ≤ 2 * ∑ l ∈ Finset.range (walkL d b + 1), ((l : ℝ) + 1) ^ 3 *
          (((384000000 * d / b ^ 3) / ((l : ℝ) + 1) ^ 3) * walkDLevel A d b R ts l) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l hl ↦ ?_) (by norm_num)
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← tsum_eq_sum_of_support_subset μ hs]
        exact walkZLevel_sq_expectation_le hA hd hb hbd hd_col halive htrack
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))
    _ = (768000000 * d / b ^ 3) * walkD A d b R ts := by
        rw [walkD_def]
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        have hl_pos : (0 : ℝ) < ((l : ℝ) + 1) ^ 3 := by
          have : (0 : ℝ) < (l : ℝ) + 1 := by
            linarith [show (0 : ℝ) ≤ (l : ℝ) from Nat.cast_nonneg l]
          positivity
        field_simp [hl_pos.ne']
        ring

end VarianceBounds

end Papers.arxiv_2609_19714
