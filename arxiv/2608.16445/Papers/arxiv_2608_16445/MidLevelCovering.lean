module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joanna Horbaczewska, Radosław Opoka,
   Łukasz Pawelec, "Dimension of the accumulation set of any hair for the exponential map",
   arXiv:2608.16445, https://arxiv.org/abs/2608.16445. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_16445.LeftCovering
public import Papers.arxiv_2608_16445.BranchAndStayZeroDim

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Middle-Region Pullback Covering (`midCoverCell`)

This module formalizes the middle-strip pullback covering construction and its $(1 + \delta)$-sum
estimate `\eqref{eq:M<1}` from Subsections 3.3--3.6 (`lines 683--779`, `871--900`, `933--942`,
`989--1002`) of `arXiv:2608.16445`, generalized to cover both right-half-plane exits
(`closedRightHalfPlane M`) and left-half-plane overshoot exits (`closedLeftHalfPlane (-M)`):

* `leftPullback_diam_le_mul_diam`: uniform linear diameter contraction `12000 * diam S` for
  left-half-plane pullbacks.
* `midCoverIndex`, `midCoverCell`, `goodItinerarySet_inter_midStrip_subset_iUnion_midCoverCell`,
  `midCoverCell_diam_le`, and `tsum_midCoverCell_le`: general middle-strip pullback of any
  right-half-plane family `R` and left-half-plane family `L`, combining left-exit pullbacks, far
  right-exit Koebe pieces, and a dyadic Whitney grid around the (at most unique) near critical
  value `iterRealExp q 0` per strip `l ≥ ⌊M⌋`.

## Source correspondence

In `final.tex` (`arXiv:2608.16445`, Subsections 3.3--3.6):

* Lines 683--779 and 933--942: `midCoverCell`.
* Lines 871--900 (`\eqref{eq:M<1}`) and 989--1002: `tsum_midCoverCell_le`.
-/

public section

namespace Papers.arxiv_2608_16445

open Complex Metric Set Filter Topology

/-! ### Quantitative Numerical and Critical-Orbit Separation Lemmas -/

lemma inv_exp_ten_thousand_le : Real.exp (-(10000 : ℝ)) ≤ 1 / (10 : ℝ) ^ 13 := by
  have h1 : (2501 : ℝ) ≤ Real.exp 2500 := by linarith [Real.add_one_le_exp (2500 : ℝ)]
  have h4 : (2501 : ℝ) ^ 4 ≤ Real.exp 10000 := by
    have hpow := pow_le_pow_left₀ (by norm_num) h1 4
    rwa [← Real.exp_nat_mul, show (4 : ℕ) * (2500 : ℝ) = 10000 by norm_num] at hpow
  have h10 : (10 : ℝ) ^ 13 ≤ Real.exp 10000 :=
    (by norm_num : (10 : ℝ) ^ 13 ≤ (2501 : ℝ) ^ 4).trans h4
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by positivity) h10

lemma nat_ge_ten_thousand_of_floor_le {M : ℝ} {N_M : ℕ} (hN_M : 4 ≤ N_M)
    (hM : M = iterRealExp N_M 0) {k : ℕ} (hk : ⌊M⌋ ≤ (k : ℤ)) : 10000 ≤ k := by
  have hM4 : iterRealExp 4 0 ≤ M := by
    rw [hM]; exact iterRealExp_zero_strictMono.monotone hN_M
  have h1 : ((10000 : ℤ) : ℝ) ≤ M := by norm_num; linarith [ten_thousand_le_iterRealExp_four]
  have h2 : (10000 : ℤ) ≤ ⌊M⌋ := Int.le_floor.mpr h1
  omega

lemma real_ge_ten_thousand_of_floor_le {M : ℝ} {N_M : ℕ} (hN_M : 4 ≤ N_M)
    (hM : M = iterRealExp N_M 0) {l : ℤ} (hl : ⌊M⌋ ≤ l) : (10000 : ℝ) ≤ (l : ℝ) := by
  have hM4 : iterRealExp 4 0 ≤ M := by
    rw [hM]; exact iterRealExp_zero_strictMono.monotone hN_M
  have h1 : ((10000 : ℤ) : ℝ) ≤ M := by norm_num; linarith [ten_thousand_le_iterRealExp_four]
  have h2 : (10000 : ℤ) ≤ ⌊M⌋ := Int.le_floor.mpr h1
  exact_mod_cast (by omega : (10000 : ℤ) ≤ l)

lemma leftPullback_diam_le_mul_diam {M : ℝ} {N_M : ℕ} (hN_M : 4 ≤ N_M)
    (hM : M = iterRealExp N_M 0) (p : ℤ) {k : ℕ} (hk : ⌊M⌋ ≤ (k : ℤ)) (σ₀ : Bool)
    {S : Set ℂ} (hS : Bornology.IsBounded S) :
    Metric.diam (leftPullback p k σ₀ S) ≤ 12000 * Metric.diam S := by
  have hbase := leftPullback_diam_le hN_M hM p hk σ₀ hS
  have hD_lt : constD ≤ 54 := by
    rw [constD_def]
    have hexp_arg : Real.pi / 3 + 1 ≤ 3 := by linarith [Real.pi_lt_d2]
    have hexp3 : Real.exp 3 < 27 := by
      have h1 : Real.exp 1 < 3 := real_exp_one_lt_three
      have hpow := pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num : 3 ≠ 0)
      rw [← Real.exp_nat_mul] at hpow; norm_num at hpow; exact hpow
    linarith [Real.exp_le_exp.mpr hexp_arg]
  have hR_le : Metric.diam (stripRect (-k) p) ≤ 7 := by
    have h1 := stripRect_diam_le (-k) p
    have h2 : 4 * Real.pi ^ 2 + 1 ≤ 7 ^ 2 := by
      have hpi : Real.pi ^ 2 ≤ (32 / 10 : ℝ) ^ 2 :=
        pow_le_pow_left₀ Real.pi_pos.le (by linarith [Real.pi_lt_d2]) 2
      linarith
    exact h1.trans ((Real.sqrt_le_sqrt h2).trans_eq (Real.sqrt_sq (by norm_num)))
  have hFR_ge : (1 / 2 : ℝ) ≤ Metric.diam (iterExp (leftExitTime k + 1) '' stripRect (-k) p) :=
    (by linarith [Real.pi_gt_three] : (1 / 2 : ℝ) ≤ Real.pi / 6).trans
      (pi_div_six_le_diam_iterExp_leftExitTime_succ_stripRect hN_M hM hk p)
  have hpref :
      15 * constD * (Metric.diam (stripRect (-k) p) /
        Metric.diam (iterExp (leftExitTime k + 1) '' stripRect (-k) p)) ≤ 12000 := by
    have hdiv : Metric.diam (stripRect (-k) p) /
        Metric.diam (iterExp (leftExitTime k + 1) '' stripRect (-k) p) ≤ 14 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    have hD_nn := constD_pos.le
    calc 15 * constD * (Metric.diam (stripRect (-k) p) /
          Metric.diam (iterExp (leftExitTime k + 1) '' stripRect (-k) p))
        ≤ 15 * 54 * 14 := by gcongr
      _ ≤ 12000 := by norm_num
  exact hbase.trans (mul_le_mul_of_nonneg_right hpref Metric.diam_nonneg)

private lemma four_le_of_near_strip {l : ℝ} (hl : 10000 ≤ l) {r : ℕ}
    (hr : l - 1 < iterRealExp r 0) : 4 ≤ r := by
  by_contra hlt
  push Not at hlt
  have hle : iterRealExp r 0 ≤ iterRealExp 3 0 := by
    rcases eq_or_lt_of_le (by omega : r ≤ 3) with rfl | h3
    · exact le_rfl
    · exact (iterRealExp_zero_strictMono h3).le
  linarith [iterRealExp_three_le_twenty_seven]

private lemma iterRealExp_zero_sep_of_near {l : ℝ} (hl : 10000 ≤ l) {q r : ℕ}
    (hq_lo : l - 1 < iterRealExp q 0) (_hq_hi : iterRealExp q 0 < l + 2) (hne : r ≠ q) :
    5000 ≤ |iterRealExp r 0 - iterRealExp q 0| := by
  have hq4 : 4 ≤ q := four_le_of_near_strip hl hq_lo
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · by_cases hr4 : 4 ≤ r
    · have hsub := iterRealExp_sub_prev_ge (by omega : 4 ≤ q)
      have hmono : iterRealExp r 0 ≤ iterRealExp (q - 1) 0 := by
        rcases eq_or_lt_of_le (by omega : r ≤ q - 1) with heq | hlt'
        · rw [heq]
        · exact (iterRealExp_zero_strictMono hlt').le
      rw [abs_of_neg (by linarith)]
      linarith
    · push Not at hr4
      have hr3 : iterRealExp r 0 ≤ iterRealExp 3 0 := by
        rcases eq_or_lt_of_le (by omega : r ≤ 3) with rfl | h3
        · exact le_rfl
        · exact (iterRealExp_zero_strictMono h3).le
      have h3 := iterRealExp_three_le_twenty_seven
      rw [abs_of_neg (by linarith)]
      linarith
  · have hsub := iterRealExp_sub_prev_ge (by omega : 4 ≤ r)
    have hmono : iterRealExp q 0 ≤ iterRealExp (r - 1) 0 := by
      rcases eq_or_lt_of_le (by omega : q ≤ r - 1) with heq | hlt'
      · rw [heq]
      · exact (iterRealExp_zero_strictMono hlt').le
    rw [abs_of_pos (by linarith)]
    linarith

private lemma eq_of_near_strip {l : ℝ} (hl : 10000 ≤ l) {q r : ℕ}
    (hq_lo : l - 1 < iterRealExp q 0) (hq_hi : iterRealExp q 0 < l + 2)
    (hr_lo : l - 1 < iterRealExp r 0) (hr_hi : iterRealExp r 0 < l + 2) : r = q := by
  by_contra hne
  have hsep := iterRealExp_zero_sep_of_near hl hq_lo hq_hi hne
  have hlt : |iterRealExp r 0 - iterRealExp q 0| < 3 := abs_lt.mpr ⟨by linarith, by linarith⟩
  linarith

private lemma nearest_grid_bound_129 (a L u h : ℝ) (hua : a ≤ u) (huL : u ≤ a + L)
    (hh : 0 < h) (hK : L / h + 1 / 2 < (129 : ℝ)) :
    ∃ i : Fin 129, |u - (a + (i.1 : ℝ) * h)| ≤ h / 2 := by
  let t : ℝ := (u - a) / h
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hua) hh.le
  have htL : t ≤ L / h := div_le_div_of_nonneg_right (sub_le_iff_le_add'.mpr huL) hh.le
  let k : ℕ := Nat.floor (t + 1 / 2)
  have h1 : (k : ℝ) ≤ t + 1 / 2 := Nat.floor_le (by linarith)
  have h2 : t + 1 / 2 < (k : ℝ) + 1 := Nat.lt_floor_add_one (t + 1 / 2)
  refine ⟨⟨k, Nat.cast_lt.mp (h1.trans_lt (by linarith))⟩, ?_⟩
  have hdiff : |t - (k : ℝ)| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have heq : u - (a + (k : ℝ) * h) = (t - (k : ℝ)) * h := by
    dsimp [t]; field_simp [hh.ne']; ring
  rw [heq, abs_mul, abs_of_pos hh]
  nlinarith

private lemma tsum_pow_ge_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Summable (fun m : {m : ℕ // 1 ≤ m} ↦ q ^ m.1) ∧
      ∑' m : {m : ℕ // 1 ≤ m}, q ^ m.1 = (q⁻¹ - 1)⁻¹ := by
  let e : ℕ ≃ {m : ℕ // 1 ≤ m} :=
    { toFun := fun n ↦ ⟨n + 1, by omega⟩
      invFun := fun m ↦ m.1 - 1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨m, hm⟩ ↦ Subtype.ext (by dsimp; omega) }
  have hgeom := hasSum_geometric_of_lt_one hq0.le hq1
  have hshift : HasSum (fun n : ℕ ↦ q ^ (n + 1)) (q * (1 - q)⁻¹) := by
    simpa [pow_succ', mul_comm] using hgeom.mul_left q
  refine ⟨e.summable_iff.mp hshift.summable, ?_⟩
  rw [← e.tsum_eq (fun m ↦ q ^ m.1), show (fun n : ℕ ↦ q ^ (e n).1) = (fun n ↦ q ^ (n + 1)) by
    rfl, hshift.tsum_eq]
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.ne'
  have hqinv : q⁻¹ - 1 ≠ 0 := sub_ne_zero.mpr (one_lt_inv₀ hq0 |>.mpr hq1).ne'
  field_simp [hq0.ne', h1q, hqinv]

private lemma eta_rpow_sum_eq {δ : ℝ} (hδ : 0 < δ) :
    Summable (fun m : {m : ℕ // 1 ≤ m} ↦ (etaConst ^ (-(1 + δ))) ^ m.1) ∧
      ∑' m : {m : ℕ // 1 ≤ m}, (etaConst ^ (-(1 + δ))) ^ m.1 =
        (etaConst ^ (1 + δ) - 1)⁻¹ := by
  have hq0 : 0 < etaConst ^ (-(1 + δ)) := Real.rpow_pos_of_pos etaConst_pos _
  have hq1 : etaConst ^ (-(1 + δ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_etaConst (by linarith)
  have hs := tsum_pow_ge_one hq0 hq1
  refine ⟨hs.1, ?_⟩
  rw [hs.2, Real.rpow_neg etaConst_pos.le, inv_inv]

/-! ### General Middle-Strip Pullback Covering -/

/-- Index type for left-exit pullbacks from `goodItinerarySet c M ∩ midStrip M`. -/
abbrev midLeftIndex (M : ℝ) (c : Itinerary)
    (ιL : Itinerary → {k : ℕ // ⌊M⌋ ≤ (k : ℤ)} → Type*) :=
  (m : {m : ℕ // 1 ≤ m}) ×
    (k : {k : ℕ // ⌊M⌋ ≤ (k : ℤ)}) × ιL (shiftItinerary^[m.1] c) k × Option Bool

/-- Index type for far right-exit pullbacks from `goodItinerarySet c M ∩ midStrip M`. -/
abbrev midRightFarIndex (M : ℝ) (c : Itinerary)
    (ιR : Itinerary → {l : ℤ // ⌊M⌋ ≤ l} → Type*) :=
  (m : {m : ℕ // 1 ≤ m}) ×
    (l : {l : ℤ // ⌊M⌋ ≤ l}) × ιR (shiftItinerary^[m.1] c) l × Option Bool

/-- Index type for the dyadic Whitney grid near critical points in right strips. -/
abbrev midRightNearIndex (M : ℝ) :=
  {m : ℕ // 1 ≤ m} × {l : ℤ // ⌊M⌋ ≤ l} × ℕ × Fin 129 × Fin 129 × Option Bool

/-- Combined index type for the middle-strip pullback covering. -/
abbrev midCoverIndex (M : ℝ) (c : Itinerary)
    (ιR : Itinerary → {l : ℤ // ⌊M⌋ ≤ l} → Type*)
    (ιL : Itinerary → {k : ℕ // ⌊M⌋ ≤ (k : ℤ)} → Type*) :=
  midLeftIndex M c ιL ⊕ (midRightFarIndex M c ιR ⊕ midRightNearIndex M)

/-- Center of the strip rectangle `stripRect k p`. -/
noncomputable def stripCenter (k p : ℤ) : ℂ :=
  (((k : ℝ) + 1 / 2 : ℝ) : ℂ) + ((2 * (p : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I

private lemma stripRect_subset_ball_stripCenter (k p : ℤ) :
    stripRect k p ⊆ Metric.ball (stripCenter k p) 4 := by
  intro w hw
  rw [Metric.mem_ball, Complex.dist_eq]
  rw [mem_stripRect_iff, mem_strip_iff] at hw
  have hre : |w.re - (stripCenter k p).re| ≤ 1 / 2 := by
    have hc : (stripCenter k p).re = (k : ℝ) + 1 / 2 := by simp [stripCenter]
    rw [hc, abs_sub_le_iff]; constructor <;> linarith [hw.2.1, hw.2.2]
  have him : |w.im - (stripCenter k p).im| ≤ Real.pi := by
    have hc : (stripCenter k p).im = 2 * (p : ℝ) * Real.pi := by simp [stripCenter]
    rw [hc, abs_sub_le_iff]; push_cast at hw; constructor <;> linarith [hw.1.1, hw.1.2]
  have hsq : ‖w - stripCenter k p‖ ^ 2 < 4 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp only [Complex.sub_re, Complex.sub_im]
    have h1 : (w.re - (stripCenter k p).re) ^ 2 ≤ (1 / 2) ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hre 2
    have h2 : (w.im - (stripCenter k p).im) ^ 2 ≤ Real.pi ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) him 2
    have h3 : Real.pi ^ 2 ≤ (7 / 2 : ℝ) ^ 2 :=
      pow_le_pow_left₀ Real.pi_pos.le (by linarith [Real.pi_lt_d2]) 2
    linarith
  exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq

private lemma stripCenter_neg_ball_disjoint_crit {M : ℝ} {N_M : ℕ} (hN_M : 4 ≤ N_M)
    (hM : M = iterRealExp N_M 0) {k : ℕ} (hk : ⌊M⌋ ≤ (k : ℤ)) (p : ℤ) (m : ℕ) :
    Disjoint (Metric.ball (stripCenter (-k) p) (5 * 4))
      {w : ℂ | ∃ r < m, w = iterExp r 0} := by
  rw [Set.disjoint_left]
  rintro _ hu ⟨r, _, rfl⟩
  rw [Metric.mem_ball, Complex.dist_eq] at hu
  have hk_ge : 10000 ≤ k := nat_ge_ten_thousand_of_floor_le hN_M hM hk
  have hc_re : (stripCenter (-k) p).re = -(k : ℝ) + 1 / 2 := by simp [stripCenter]
  have hu_re : (iterExp r 0).re - (stripCenter (-k) p).re < 20 := by
    have := (Complex.re_le_norm (iterExp r 0 - stripCenter (-k) p)).trans_lt hu
    simp only [Complex.sub_re] at this; linarith
  have hu0 : 0 ≤ (iterExp r 0).re := by
    rw [← Complex.ofReal_zero, iterExp_ofReal, Complex.ofReal_re]
    rcases r with _ | r'
    · simp
    · exact (iterRealExp_zero_pos r').le
  linarith [show (10000 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk_ge]

/-- Middle-strip cell pulling back a left-exit cell along an `η^m`-expanding iterate. -/
noncomputable def midLeftCell (M : ℝ) (c : Itinerary)
    {ιL : Itinerary → {k : ℕ // ⌊M⌋ ≤ (k : ℤ)} → Type*}
    (L : (c' : Itinerary) → (k : {k : ℕ // ⌊M⌋ ≤ (k : ℤ)}) → ιL c' k → Set ℂ)
    (idx : midLeftIndex M c ιL) : Set ℂ :=
  let c' := shiftItinerary^[idx.1.1] c
  let w₀ := stripCenter (-idx.2.1.1) (c' 0)
  {z ∈ goodItinerarySet c M ∩ midStrip M |
    etaConst ^ idx.1.1 ≤ ‖deriv (iterExp idx.1.1) z‖ ∧
      iterExp idx.1.1 z ∈ L c' idx.2.1 idx.2.2.1 ∩ diskPiece w₀ 4 idx.2.2.2}

lemma midLeftCell_def (M : ℝ) (c : Itinerary)
    {ιL : Itinerary → {k : ℕ // ⌊M⌋ ≤ (k : ℤ)} → Type*}
    (L : (c' : Itinerary) → (k : {k : ℕ // ⌊M⌋ ≤ (k : ℤ)}) → ιL c' k → Set ℂ)
    (idx : midLeftIndex M c ιL) :
    midLeftCell M c L idx =
      {z ∈ goodItinerarySet c M ∩ midStrip M |
        etaConst ^ idx.1.1 ≤ ‖deriv (iterExp idx.1.1) z‖ ∧
          iterExp idx.1.1 z ∈ L (shiftItinerary^[idx.1.1] c) idx.2.1 idx.2.2.1 ∩
            diskPiece (stripCenter (-idx.2.1.1) ((shiftItinerary^[idx.1.1] c) 0)) 4 idx.2.2.2} := by
  unfold midLeftCell; rfl

/-- Middle-strip cell pulling back a far right-exit cell via a single Koebe disk piece. -/
noncomputable def midRightFarCell (M : ℝ) (c : Itinerary)
    {ιR : Itinerary → {l : ℤ // ⌊M⌋ ≤ l} → Type*}
    (R : (c' : Itinerary) → (l : {l : ℤ // ⌊M⌋ ≤ l}) → ιR c' l → Set ℂ)
    (rR : {l : ℤ // ⌊M⌋ ≤ l} → ℝ) (idx : midRightFarIndex M c ιR) : Set ℂ :=
  by
    classical
    let c' := shiftItinerary^[idx.1.1] c
    let S := R c' idx.2.1 idx.2.2.1
    exact if hne : S.Nonempty then
      if ∀ r < idx.1.1, 12 * rR idx.2.1 ≤ dist hne.some (iterExp r 0) then
        {z ∈ goodItinerarySet c M ∩ midStrip M |
          etaConst ^ idx.1.1 ≤ ‖deriv (iterExp idx.1.1) z‖ ∧
            iterExp idx.1.1 z ∈ S ∩ diskPiece hne.some (2 * rR idx.2.1) idx.2.2.2}
      else ∅
    else ∅

lemma midRightFarCell_def (M : ℝ) (c : Itinerary)
    {ιR : Itinerary → {l : ℤ // ⌊M⌋ ≤ l} → Type*}
    (R : (c' : Itinerary) → (l : {l : ℤ // ⌊M⌋ ≤ l}) → ιR c' l → Set ℂ)
    (rR : {l : ℤ // ⌊M⌋ ≤ l} → ℝ) (idx : midRightFarIndex M c ιR) :
    midRightFarCell M c R rR idx =
      by
        classical
        exact if hne : (R (shiftItinerary^[idx.1.1] c) idx.2.1 idx.2.2.1).Nonempty then
          if ∀ r < idx.1.1, 12 * rR idx.2.1 ≤ dist hne.some (iterExp r 0) then
            {z ∈ goodItinerarySet c M ∩ midStrip M |
              etaConst ^ idx.1.1 ≤ ‖deriv (iterExp idx.1.1) z‖ ∧
                iterExp idx.1.1 z ∈ R (shiftItinerary^[idx.1.1] c) idx.2.1 idx.2.2.1 ∩
                  diskPiece hne.some (2 * rR idx.2.1) idx.2.2.2}
          else ∅
        else ∅ := by
  unfold midRightFarCell; rfl

/-- Dyadic Whitney radius for right-strip cells near critical value `iterRealExp q 0`. -/
noncomputable def nearWhitneyRadius (rR_l : ℝ) (s : ℕ) : ℝ :=
  13 * rR_l * (1 / 2 : ℝ) ^ s / 32

/-- Dyadic Whitney grid center near `iterRealExp q 0`. -/
noncomputable def nearWhitneyCenter (q : ℕ) (rR_l : ℝ) (s : ℕ) (i j : Fin 129) : ℂ :=
  let ρ := 13 * rR_l * (1 / 2 : ℝ) ^ s
  ⟨iterRealExp q 0 - ρ + (i.1 : ℝ) * (ρ / 64), -ρ + (j.1 : ℝ) * (ρ / 64)⟩

/-- Middle-strip cell from the dyadic Whitney grid near a right-strip critical point. -/
noncomputable def midRightNearCell (M : ℝ) (c : Itinerary) (rR : {l : ℤ // ⌊M⌋ ≤ l} → ℝ)
    (idx : midRightNearIndex M) : Set ℂ :=
  by
    classical
    exact if hnear : ∃ q < idx.1.1,
        (idx.2.1.1 : ℝ) - 1 < iterRealExp q 0 ∧ iterRealExp q 0 < (idx.2.1.1 : ℝ) + 2 then
      if 5 * nearWhitneyRadius (rR idx.2.1) idx.2.2.1 ≤
          dist (nearWhitneyCenter hnear.choose (rR idx.2.1) idx.2.2.1
            idx.2.2.2.1 idx.2.2.2.2.1) (iterExp hnear.choose 0) then
        {z ∈ goodItinerarySet c M ∩ midStrip M |
          etaConst ^ idx.1.1 ≤ ‖deriv (iterExp idx.1.1) z‖ ∧
            iterExp idx.1.1 z ∈
              diskPiece (nearWhitneyCenter hnear.choose (rR idx.2.1) idx.2.2.1
                idx.2.2.2.1 idx.2.2.2.2.1)
                (nearWhitneyRadius (rR idx.2.1) idx.2.2.1) idx.2.2.2.2.2}
      else ∅
    else ∅

lemma midRightNearCell_def (M : ℝ) (c : Itinerary) (rR : {l : ℤ // ⌊M⌋ ≤ l} → ℝ)
    (idx : midRightNearIndex M) :
    midRightNearCell M c rR idx =
      by
        classical
        exact if hnear : ∃ q < idx.1.1,
            (idx.2.1.1 : ℝ) - 1 < iterRealExp q 0 ∧ iterRealExp q 0 < (idx.2.1.1 : ℝ) + 2 then
          if 5 * nearWhitneyRadius (rR idx.2.1) idx.2.2.1 ≤
              dist (nearWhitneyCenter hnear.choose (rR idx.2.1) idx.2.2.1
                idx.2.2.2.1 idx.2.2.2.2.1) (iterExp hnear.choose 0) then
            {z ∈ goodItinerarySet c M ∩ midStrip M |
              etaConst ^ idx.1.1 ≤ ‖deriv (iterExp idx.1.1) z‖ ∧
                iterExp idx.1.1 z ∈
                  diskPiece (nearWhitneyCenter hnear.choose (rR idx.2.1) idx.2.2.1
                    idx.2.2.2.1 idx.2.2.2.2.1)
                    (nearWhitneyRadius (rR idx.2.1) idx.2.2.1) idx.2.2.2.2.2}
          else ∅
        else ∅ := by
  unfold midRightNearCell; rfl

/-- Unified middle-strip pullback cell across left exits, far right exits, and near critical
Whitney grid cells. -/
noncomputable def midCoverCell (M : ℝ) (c : Itinerary)
    {ιR : Itinerary → {l : ℤ // ⌊M⌋ ≤ l} → Type*}
    (R : (c' : Itinerary) → (l : {l : ℤ // ⌊M⌋ ≤ l}) → ιR c' l → Set ℂ)
    (rR : {l : ℤ // ⌊M⌋ ≤ l} → ℝ)
    {ιL : Itinerary → {k : ℕ // ⌊M⌋ ≤ (k : ℤ)} → Type*}
    (L : (c' : Itinerary) → (k : {k : ℕ // ⌊M⌋ ≤ (k : ℤ)}) → ιL c' k → Set ℂ) :
    midCoverIndex M c ιR ιL → Set ℂ
  | Sum.inl idx => midLeftCell M c L idx
  | Sum.inr (Sum.inl idx) => midRightFarCell M c R rR idx
  | Sum.inr (Sum.inr idx) => midRightNearCell M c rR idx

@[simp]
lemma midCoverCell_inl (M : ℝ) (c : Itinerary)
    {ιR : Itinerary → {l : ℤ // ⌊M⌋ ≤ l} → Type*}
    (R : (c' : Itinerary) → (l : {l : ℤ // ⌊M⌋ ≤ l}) → ιR c' l → Set ℂ)
    (rR : {l : ℤ // ⌊M⌋ ≤ l} → ℝ)
    {ιL : Itinerary → {k : ℕ // ⌊M⌋ ≤ (k : ℤ)} → Type*}
    (L : (c' : Itinerary) → (k : {k : ℕ // ⌊M⌋ ≤ (k : ℤ)}) → ιL c' k → Set ℂ)
    (idx : midLeftIndex M c ιL) :
    midCoverCell M c R rR L (Sum.inl idx) = midLeftCell M c L idx := by
  unfold midCoverCell; rfl

@[simp]
lemma midCoverCell_inr_inl (M : ℝ) (c : Itinerary)
    {ιR : Itinerary → {l : ℤ // ⌊M⌋ ≤ l} → Type*}
    (R : (c' : Itinerary) → (l : {l : ℤ // ⌊M⌋ ≤ l}) → ιR c' l → Set ℂ)
    (rR : {l : ℤ // ⌊M⌋ ≤ l} → ℝ)
    {ιL : Itinerary → {k : ℕ // ⌊M⌋ ≤ (k : ℤ)} → Type*}
    (L : (c' : Itinerary) → (k : {k : ℕ // ⌊M⌋ ≤ (k : ℤ)}) → ιL c' k → Set ℂ)
    (idx : midRightFarIndex M c ιR) :
    midCoverCell M c R rR L (Sum.inr (Sum.inl idx)) = midRightFarCell M c R rR idx := by
  unfold midCoverCell; rfl

@[simp]
lemma midCoverCell_inr_inr (M : ℝ) (c : Itinerary)
    {ιR : Itinerary → {l : ℤ // ⌊M⌋ ≤ l} → Type*}
    (R : (c' : Itinerary) → (l : {l : ℤ // ⌊M⌋ ≤ l}) → ιR c' l → Set ℂ)
    (rR : {l : ℤ // ⌊M⌋ ≤ l} → ℝ)
    {ιL : Itinerary → {k : ℕ // ⌊M⌋ ≤ (k : ℤ)} → Type*}
    (L : (c' : Itinerary) → (k : {k : ℕ // ⌊M⌋ ≤ (k : ℤ)}) → ιL c' k → Set ℂ)
    (idx : midRightNearIndex M) :
    midCoverCell M c R rR L (Sum.inr (Sum.inr idx)) = midRightNearCell M c rR idx := by
  unfold midCoverCell; rfl

private lemma nearWhitney_disj {M : ℝ} {N_M : ℕ} (hN_M : 4 ≤ N_M) (hM : M = iterRealExp N_M 0)
    {l : {l : ℤ // ⌊M⌋ ≤ l}} {rR_l : ℝ} (hrR_pos : 0 < rR_l)
    (hrR_le : rR_l ≤ constB * Real.exp (-(l.1 : ℝ))) {q m s : ℕ} {i j : Fin 129}
    (hq_lo : (l.1 : ℝ) - 1 < iterRealExp q 0) (hq_hi : iterRealExp q 0 < (l.1 : ℝ) + 2)
    (hdist : 5 * nearWhitneyRadius rR_l s ≤ dist (nearWhitneyCenter q rR_l s i j) (iterExp q 0)) :
    Disjoint (Metric.ball (nearWhitneyCenter q rR_l s i j) (5 * nearWhitneyRadius rR_l s))
      {w : ℂ | ∃ r < m, w = iterExp r 0} := by
  rw [Set.disjoint_left]
  rintro u hu ⟨r, _, rfl⟩
  rw [Metric.mem_ball] at hu
  by_cases hrq : r = q
  · subst hrq; rw [dist_comm] at hu; linarith
  · have hl_ge := real_ge_ten_thousand_of_floor_le hN_M hM l.2
    have hrR_small : 13 * rR_l * (1 / 2 : ℝ) ^ s ≤ 1 / 4 := by
      have hexp : Real.exp (-(l.1 : ℝ)) ≤ Real.exp (-(10000 : ℝ)) :=
        Real.exp_le_exp.mpr (by linarith)
      have hconst : rR_l ≤ 7 / (10 : ℝ) ^ 13 := by
        have := hrR_le.trans (mul_le_mul_of_nonneg_left (hexp.trans inv_exp_ten_thousand_le)
          constB_pos.le)
        rw [constB_def] at this; linarith
      have hpow : (1 / 2 : ℝ) ^ s ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      nlinarith
    let ρ : ℝ := 13 * rR_l * (1 / 2 : ℝ) ^ s
    have hw_re : |(nearWhitneyCenter q rR_l s i j).re - iterRealExp q 0| ≤ ρ := by
      have hi0 : (0 : ℝ) ≤ (i.1 : ℝ) := Nat.cast_nonneg _
      have hi128 : (i.1 : ℝ) ≤ 128 := by exact_mod_cast (by omega : i.1 ≤ 128)
      have heq : (nearWhitneyCenter q rR_l s i j).re - iterRealExp q 0 =
          -ρ + (i.1 : ℝ) * (ρ / 64) := by simp [nearWhitneyCenter, ρ]; ring
      rw [heq, abs_le]; have hρ : 0 ≤ ρ := by dsimp [ρ]; positivity
      constructor <;> nlinarith
    have hw_im : |(nearWhitneyCenter q rR_l s i j).im| ≤ ρ := by
      have hj0 : (0 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_nonneg _
      have hj128 : (j.1 : ℝ) ≤ 128 := by exact_mod_cast (by omega : j.1 ≤ 128)
      have heq : (nearWhitneyCenter q rR_l s i j).im = -ρ + (j.1 : ℝ) * (ρ / 64) := by
        simp [nearWhitneyCenter, ρ]
      rw [heq, abs_le]; have hρ : 0 ≤ ρ := by dsimp [ρ]; positivity
      constructor <;> nlinarith
    have hdist_w₀ : dist (nearWhitneyCenter q rR_l s i j) (iterExp q 0) ≤ 2 * ρ := by
      rw [Complex.dist_eq, ← Complex.ofReal_zero, iterExp_ofReal]
      have htri := Complex.norm_le_abs_re_add_abs_im
        (nearWhitneyCenter q rR_l s i j - (iterRealExp q 0 : ℂ))
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im,
        sub_zero] at htri
      linarith
    have hsep : (5000 : ℝ) ≤ dist (iterExp r 0) (iterExp q 0) := by
      rw [Complex.dist_eq, ← Complex.ofReal_zero, iterExp_ofReal, iterExp_ofReal,
        ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact iterRealExp_zero_sep_of_near hl_ge hq_lo hq_hi hrq
    have hrad_small : 5 * nearWhitneyRadius rR_l s ≤ 1 := by
      dsimp [nearWhitneyRadius]; linarith
    linarith [dist_triangle (iterExp r 0) (nearWhitneyCenter q rR_l s i j) (iterExp q 0)]

private lemma midLeftCell_diam_le {M : ℝ} {N_M : ℕ} (hN_M : 4 ≤ N_M)
    (hM : M = iterRealExp N_M 0) (c : Itinerary)
    {ιL : Itinerary → {k : ℕ // ⌊M⌋ ≤ (k : ℤ)} → Type*}
    (L : (c' : Itinerary) → (k : {k : ℕ // ⌊M⌋ ≤ (k : ℤ)}) → ιL c' k → Set ℂ)
    (hL_bdd : ∀ c' k j, Bornology.IsBounded (L c' k j)) (idx : midLeftIndex M c ιL) :
    Metric.diam (midLeftCell M c L idx) ≤
      (12 / etaConst ^ idx.1.1) *
        Metric.diam (L (shiftItinerary^[idx.1.1] c) idx.2.1 idx.2.2.1) := by
  let c' := shiftItinerary^[idx.1.1] c
  let w₀ := stripCenter (-idx.2.1.1) (c' 0)
  let S := L c' idx.2.1 idx.2.2.1
  have hm_pos : 0 < etaConst ^ idx.1.1 := pow_pos etaConst_pos _
  refine Metric.diam_le_of_forall_dist_le (by positivity) fun z₁ hz₁ z₂ hz₂ ↦ ?_
  rw [midLeftCell_def] at hz₁ hz₂
  rw [Complex.dist_eq]
  have hdisj := stripCenter_neg_ball_disjoint_crit hN_M hM idx.2.1.2 (c' 0) idx.1.1
  have hz₁_strip : ∀ r < idx.1.1, iterExp r z₁ ∈ strip (c r) := fun r _ ↦
    ((mem_goodItinerarySet_iff c M z₁).mp hz₁.1.1).1 r
  have hz₂_strip : ∀ r < idx.1.1, iterExp r z₂ ∈ strip (c r) := fun r _ ↦
    ((mem_goodItinerarySet_iff c M z₂).mp hz₂.1.1).1 r
  have hbranch := unique_branch_on_disk_piece (by norm_num : (0 : ℝ) < 4) hdisj c
    idx.2.2.2 hz₁_strip hz₁.2.2.2 hz₁.2.1 hz₁_strip hz₁.2.2.2 hz₂_strip hz₂.2.2.2
  have hdist_S : ‖iterExp idx.1.1 z₁ - iterExp idx.1.1 z₂‖ ≤ Metric.diam S := by
    rw [← Complex.dist_eq]
    exact Metric.dist_le_diam_of_mem (hL_bdd c' idx.2.1 idx.2.2.1) hz₁.2.2.1 hz₂.2.2.1
  exact hbranch.trans (mul_le_mul_of_nonneg_left hdist_S (by positivity))

private lemma midRightFarCell_diam_le (M : ℝ) (c : Itinerary)
    {ιR : Itinerary → {l : ℤ // ⌊M⌋ ≤ l} → Type*}
    (R : (c' : Itinerary) → (l : {l : ℤ // ⌊M⌋ ≤ l}) → ιR c' l → Set ℂ)
    (rR : {l : ℤ // ⌊M⌋ ≤ l} → ℝ) (hrR_pos : ∀ l, 0 < rR l)
    (hR_bdd : ∀ c' l j, Bornology.IsBounded (R c' l j)) (idx : midRightFarIndex M c ιR) :
    Metric.diam (midRightFarCell M c R rR idx) ≤
      (12 / etaConst ^ idx.1.1) *
        Metric.diam (R (shiftItinerary^[idx.1.1] c) idx.2.1 idx.2.2.1) := by
  classical
  let c' := shiftItinerary^[idx.1.1] c
  let S := R c' idx.2.1 idx.2.2.1
  have hm_pos : 0 < etaConst ^ idx.1.1 := pow_pos etaConst_pos _
  rw [midRightFarCell_def]
  split_ifs with hne hfar
  · refine Metric.diam_le_of_forall_dist_le (by positivity) fun z₁ hz₁ z₂ hz₂ ↦ ?_
    rw [Complex.dist_eq]
    have hdisj : Disjoint (Metric.ball hne.some (5 * (2 * rR idx.2.1)))
        {w : ℂ | ∃ r < idx.1.1, w = iterExp r 0} := by
      rw [Set.disjoint_left]
      rintro u hu ⟨r, hr, rfl⟩
      rw [Metric.mem_ball] at hu
      have hf := hfar r hr
      have := hrR_pos idx.2.1
      rw [dist_comm] at hu
      linarith
    have hz₁_strip : ∀ r < idx.1.1, iterExp r z₁ ∈ strip (c r) := fun r _ ↦
      ((mem_goodItinerarySet_iff c M z₁).mp hz₁.1.1).1 r
    have hz₂_strip : ∀ r < idx.1.1, iterExp r z₂ ∈ strip (c r) := fun r _ ↦
      ((mem_goodItinerarySet_iff c M z₂).mp hz₂.1.1).1 r
    have hbranch := unique_branch_on_disk_piece (by linarith [hrR_pos idx.2.1])
      hdisj c idx.2.2.2 hz₁_strip hz₁.2.2.2 hz₁.2.1 hz₁_strip hz₁.2.2.2 hz₂_strip hz₂.2.2.2
    have hdist_S : ‖iterExp idx.1.1 z₁ - iterExp idx.1.1 z₂‖ ≤ Metric.diam S := by
      rw [← Complex.dist_eq]
      exact Metric.dist_le_diam_of_mem (hR_bdd c' idx.2.1 idx.2.2.1) hz₁.2.2.1 hz₂.2.2.1
    exact hbranch.trans (mul_le_mul_of_nonneg_left hdist_S (by positivity))
  · rw [Metric.diam_empty]; positivity
  · rw [Metric.diam_empty]; positivity

private lemma midRightNearCell_diam_le {M : ℝ} {N_M : ℕ} (hN_M : 4 ≤ N_M)
    (hM : M = iterRealExp N_M 0) (c : Itinerary) (rR : {l : ℤ // ⌊M⌋ ≤ l} → ℝ)
    (hrR_pos : ∀ l, 0 < rR l) (hrR_le : ∀ l, rR l ≤ constB * Real.exp (-(l.1 : ℝ)))
    (idx : midRightNearIndex M) :
    Metric.diam (midRightNearCell M c rR idx) ≤
      (10 / etaConst ^ idx.1.1) * rR idx.2.1 * (1 / 2 : ℝ) ^ idx.2.2.1 := by
  classical
  rcases idx with ⟨m, l, s, i, j, ε⟩
  have hrl : 0 < rR l := hrR_pos l
  have hm_pos : 0 < etaConst ^ m.1 := pow_pos etaConst_pos _
  rw [midRightNearCell_def]
  dsimp only
  split_ifs with hnear hdist
  · refine Metric.diam_le_of_forall_dist_le (by positivity) fun z₁ hz₁ z₂ hz₂ ↦ ?_
    rw [Complex.dist_eq]
    have hdisj := nearWhitney_disj (m := m.1) hN_M hM hrl (hrR_le l) hnear.choose_spec.2.1
      hnear.choose_spec.2.2 hdist
    have hrad_pos : 0 < nearWhitneyRadius (rR l) s := by dsimp [nearWhitneyRadius]; positivity
    have hz₁_strip : ∀ r < m.1, iterExp r z₁ ∈ strip (c r) := fun r _ ↦
      ((mem_goodItinerarySet_iff c M z₁).mp hz₁.1.1).1 r
    have hz₂_strip : ∀ r < m.1, iterExp r z₂ ∈ strip (c r) := fun r _ ↦
      ((mem_goodItinerarySet_iff c M z₂).mp hz₂.1.1).1 r
    have hbranch := unique_branch_on_disk_piece hrad_pos hdisj c ε
      hz₁_strip hz₁.2.2 hz₁.2.1 hz₁_strip hz₁.2.2 hz₂_strip hz₂.2.2
    have hball_diam : ‖iterExp m.1 z₁ - iterExp m.1 z₂‖ ≤ 2 * nearWhitneyRadius (rR l) s := by
      rw [← Complex.dist_eq]
      have hd1 := Metric.mem_ball.mp (diskPiece_subset_ball _ _ _ hz₁.2.2)
      have hd2 := Metric.mem_ball.mp (diskPiece_subset_ball _ _ _ hz₂.2.2)
      linarith [dist_triangle_right (iterExp m.1 z₁) (iterExp m.1 z₂)
        (nearWhitneyCenter hnear.choose (rR l) s i j)]
    have hmul : (12 / etaConst ^ m.1) * ‖iterExp m.1 z₁ - iterExp m.1 z₂‖ ≤
        (12 / etaConst ^ m.1) * (2 * nearWhitneyRadius (rR l) s) :=
      mul_le_mul_of_nonneg_left hball_diam (by positivity)
    have hbound : (12 / etaConst ^ m.1) * (2 * nearWhitneyRadius (rR l) s) ≤
        (10 / etaConst ^ m.1) * rR l * (1 / 2 : ℝ) ^ s := by
      dsimp [nearWhitneyRadius]
      have hrew : (12 / etaConst ^ m.1) * (2 * (13 * rR l * (1 / 2 : ℝ) ^ s / 32)) =
          (39 / 4 : ℝ) / etaConst ^ m.1 * rR l * (1 / 2 : ℝ) ^ s := by ring
      rw [hrew]
      have hp : 0 ≤ rR l * (1 / 2 : ℝ) ^ s / etaConst ^ m.1 := by positivity
      calc (39 / 4 : ℝ) / etaConst ^ m.1 * rR l * (1 / 2 : ℝ) ^ s
          = (39 / 4 : ℝ) * (rR l * (1 / 2 : ℝ) ^ s / etaConst ^ m.1) := by ring
        _ ≤ 10 * (rR l * (1 / 2 : ℝ) ^ s / etaConst ^ m.1) := by nlinarith
        _ = (10 / etaConst ^ m.1) * rR l * (1 / 2 : ℝ) ^ s := by ring
    exact hbranch.trans (hmul.trans hbound)
  · rw [Metric.diam_empty]; positivity
  · rw [Metric.diam_empty]; positivity

theorem midCoverCell_isBounded {M : ℝ} {N_M : ℕ} (hN_M : 4 ≤ N_M)
    (hM : M = iterRealExp N_M 0) (c : Itinerary)
    {ιR : Itinerary → {l : ℤ // ⌊M⌋ ≤ l} → Type*}
    (R : (c' : Itinerary) → (l : {l : ℤ // ⌊M⌋ ≤ l}) → ιR c' l → Set ℂ)
    (rR : {l : ℤ // ⌊M⌋ ≤ l} → ℝ) (hrR_pos : ∀ l, 0 < rR l)
    (hrR_le : ∀ l, rR l ≤ constB * Real.exp (-(l.1 : ℝ)))
    (hR_bdd : ∀ c' l j, Bornology.IsBounded (R c' l j))
    {ιL : Itinerary → {k : ℕ // ⌊M⌋ ≤ (k : ℤ)} → Type*}
    (L : (c' : Itinerary) → (k : {k : ℕ // ⌊M⌋ ≤ (k : ℤ)}) → ιL c' k → Set ℂ)
    (hL_bdd : ∀ c' k j, Bornology.IsBounded (L c' k j))
    (idx : midCoverIndex M c ιR ιL) :
    Bornology.IsBounded (midCoverCell M c R rR L idx) := by
  classical
  rcases idx with idx | idx | ⟨m, l, s, i, j, ε⟩
  · let S := L (shiftItinerary^[idx.1.1] c) idx.2.1 idx.2.2.1
    refine Metric.isBounded_iff.mpr ⟨(12 / etaConst ^ idx.1.1) * Metric.diam S,
      fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
    rw [midCoverCell_inl, midLeftCell_def] at hz₁ hz₂
    rw [Complex.dist_eq]
    have hdisj := stripCenter_neg_ball_disjoint_crit hN_M hM idx.2.1.2
      ((shiftItinerary^[idx.1.1] c) 0) idx.1.1
    have hbranch := unique_branch_on_disk_piece (by norm_num : (0 : ℝ) < 4) hdisj c
      idx.2.2.2 (fun r _ ↦ ((mem_goodItinerarySet_iff c M z₁).mp hz₁.1.1).1 r) hz₁.2.2.2 hz₁.2.1
      (fun r _ ↦ ((mem_goodItinerarySet_iff c M z₁).mp hz₁.1.1).1 r) hz₁.2.2.2
      (fun r _ ↦ ((mem_goodItinerarySet_iff c M z₂).mp hz₂.1.1).1 r) hz₂.2.2.2
    have hdist_S : ‖iterExp idx.1.1 z₁ - iterExp idx.1.1 z₂‖ ≤ Metric.diam S := by
      rw [← Complex.dist_eq]
      exact Metric.dist_le_diam_of_mem (hL_bdd _ idx.2.1 idx.2.2.1) hz₁.2.2.1 hz₂.2.2.1
    exact hbranch.trans (mul_le_mul_of_nonneg_left hdist_S
      (div_nonneg (by norm_num) (pow_pos etaConst_pos _).le))
  · let S := R (shiftItinerary^[idx.1.1] c) idx.2.1 idx.2.2.1
    refine Metric.isBounded_iff.mpr ⟨(12 / etaConst ^ idx.1.1) * Metric.diam S,
      fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
    rw [midCoverCell_inr_inl, midRightFarCell_def] at hz₁ hz₂
    split_ifs at hz₁ hz₂ with hne hfar
    · rw [Complex.dist_eq]
      have hdisj : Disjoint (Metric.ball hne.some (5 * (2 * rR idx.2.1)))
          {w : ℂ | ∃ r < idx.1.1, w = iterExp r 0} := by
        rw [Set.disjoint_left]; rintro u hu ⟨r, hr, rfl⟩; rw [Metric.mem_ball] at hu
        have := hfar r hr; have := hrR_pos idx.2.1; rw [dist_comm] at hu; linarith
      have hbranch := unique_branch_on_disk_piece (by linarith [hrR_pos idx.2.1]) hdisj c
        idx.2.2.2 (fun r _ ↦ ((mem_goodItinerarySet_iff c M z₁).mp hz₁.1.1).1 r) hz₁.2.2.2 hz₁.2.1
        (fun r _ ↦ ((mem_goodItinerarySet_iff c M z₁).mp hz₁.1.1).1 r) hz₁.2.2.2
        (fun r _ ↦ ((mem_goodItinerarySet_iff c M z₂).mp hz₂.1.1).1 r) hz₂.2.2.2
      have hdist_S : ‖iterExp idx.1.1 z₁ - iterExp idx.1.1 z₂‖ ≤ Metric.diam S := by
        rw [← Complex.dist_eq]
        exact Metric.dist_le_diam_of_mem (hR_bdd _ idx.2.1 idx.2.2.1) hz₁.2.2.1 hz₂.2.2.1
      exact hbranch.trans (mul_le_mul_of_nonneg_left hdist_S
        (div_nonneg (by norm_num) (pow_pos etaConst_pos _).le))
    · cases hz₁
    · cases hz₁
  · refine Metric.isBounded_iff.mpr ⟨(12 / etaConst ^ m.1) * (2 * nearWhitneyRadius (rR l) s),
      fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
    rw [midCoverCell_inr_inr, midRightNearCell_def] at hz₁ hz₂
    dsimp only at hz₁ hz₂
    split_ifs at hz₁ hz₂ with hnear hdist
    · rw [Complex.dist_eq]
      have hrl := hrR_pos l
      have hrad_pos : 0 < nearWhitneyRadius (rR l) s := by dsimp [nearWhitneyRadius]; positivity
      have hdisj := nearWhitney_disj (m := m.1) hN_M hM hrl (hrR_le l) hnear.choose_spec.2.1
        hnear.choose_spec.2.2 hdist
      have hbranch := unique_branch_on_disk_piece hrad_pos hdisj c ε
        (fun r _ ↦ ((mem_goodItinerarySet_iff c M z₁).mp hz₁.1.1).1 r) hz₁.2.2 hz₁.2.1
        (fun r _ ↦ ((mem_goodItinerarySet_iff c M z₁).mp hz₁.1.1).1 r) hz₁.2.2
        (fun r _ ↦ ((mem_goodItinerarySet_iff c M z₂).mp hz₂.1.1).1 r) hz₂.2.2
      have hball : ‖iterExp m.1 z₁ - iterExp m.1 z₂‖ ≤ 2 * nearWhitneyRadius (rR l) s := by
        rw [← Complex.dist_eq]
        have d1 := Metric.mem_ball.mp (diskPiece_subset_ball _ _ _ hz₁.2.2)
        have d2 := Metric.mem_ball.mp (diskPiece_subset_ball _ _ _ hz₂.2.2)
        linarith [dist_triangle_right (iterExp m.1 z₁) (iterExp m.1 z₂)
          (nearWhitneyCenter hnear.choose (rR l) s i j)]
      exact hbranch.trans (mul_le_mul_of_nonneg_left hball
        (div_nonneg (by norm_num) (pow_pos etaConst_pos _).le))
    · cases hz₁
    · cases hz₁

theorem midCoverCell_diam_le {M : ℝ} {N_M : ℕ} (hN_M : 4 ≤ N_M) (hM : M = iterRealExp N_M 0)
    (c : Itinerary)
    {ιR : Itinerary → {l : ℤ // ⌊M⌋ ≤ l} → Type*}
    (R : (c' : Itinerary) → (l : {l : ℤ // ⌊M⌋ ≤ l}) → ιR c' l → Set ℂ)
    (rR : {l : ℤ // ⌊M⌋ ≤ l} → ℝ) (hrR_pos : ∀ l, 0 < rR l)
    (hrR_le : ∀ l, rR l ≤ constB * Real.exp (-(l.1 : ℝ)))
    {C_R : ℝ} (hrR_top : ∀ l, rR l ≤ C_R)
    (hR_bdd : ∀ c' l j, Bornology.IsBounded (R c' l j))
    (hR_diam : ∀ c' l j, Metric.diam (R c' l j) ≤ rR l)
    {ιL : Itinerary → {k : ℕ // ⌊M⌋ ≤ (k : ℤ)} → Type*}
    (L : (c' : Itinerary) → (k : {k : ℕ // ⌊M⌋ ≤ (k : ℤ)}) → ιL c' k → Set ℂ)
    (hL_bdd : ∀ c' k j, Bornology.IsBounded (L c' k j))
    {rL : ℝ} (hL_diam : ∀ c' k j, Metric.diam (L c' k j) ≤ rL)
    (idx : midCoverIndex M c ιR ιL) :
    Metric.diam (midCoverCell M c R rR L idx) ≤ 12 * max rL C_R := by
  have hCR_nn : 0 ≤ C_R :=
    (hrR_pos ⟨⌊M⌋, le_rfl⟩).le.trans (hrR_top ⟨⌊M⌋, le_rfl⟩)
  rcases idx with idx | idx | idx
  · rw [midCoverCell_inl]
    have h1 := midLeftCell_diam_le hN_M hM c L hL_bdd idx
    have heta1 : 1 ≤ etaConst ^ idx.1.1 := one_le_pow₀ one_lt_etaConst.le
    have h12 : 12 / etaConst ^ idx.1.1 ≤ 12 := div_le_self (by norm_num) heta1
    calc Metric.diam (midLeftCell M c L idx)
        ≤ (12 / etaConst ^ idx.1.1) *
            Metric.diam (L (shiftItinerary^[idx.1.1] c) idx.2.1 idx.2.2.1) := h1
      _ ≤ 12 * rL := mul_le_mul h12 (hL_diam _ _ _) Metric.diam_nonneg (by norm_num)
      _ ≤ 12 * max rL C_R := mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)
  · rw [midCoverCell_inr_inl]
    have h1 := midRightFarCell_diam_le M c R rR hrR_pos hR_bdd idx
    have heta1 : 1 ≤ etaConst ^ idx.1.1 := one_le_pow₀ one_lt_etaConst.le
    have h12 : 12 / etaConst ^ idx.1.1 ≤ 12 := div_le_self (by norm_num) heta1
    calc Metric.diam (midRightFarCell M c R rR idx)
        ≤ (12 / etaConst ^ idx.1.1) *
            Metric.diam (R (shiftItinerary^[idx.1.1] c) idx.2.1 idx.2.2.1) := h1
      _ ≤ 12 * C_R :=
          mul_le_mul h12 ((hR_diam _ _ _).trans (hrR_top idx.2.1)) Metric.diam_nonneg (by norm_num)
      _ ≤ 12 * max rL C_R := mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)
  · rw [midCoverCell_inr_inr]
    have h1 := midRightNearCell_diam_le hN_M hM c rR hrR_pos hrR_le idx
    have heta1 : 1 ≤ etaConst ^ idx.1.1 := one_le_pow₀ one_lt_etaConst.le
    have h10 : 10 / etaConst ^ idx.1.1 ≤ 12 :=
      (div_le_self (by norm_num) heta1).trans (by norm_num)
    have hpow : (1 / 2 : ℝ) ^ idx.2.2.1 ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    calc Metric.diam (midRightNearCell M c rR idx)
        ≤ (10 / etaConst ^ idx.1.1) * rR idx.2.1 * (1 / 2 : ℝ) ^ idx.2.2.1 := h1
      _ ≤ (10 / etaConst ^ idx.1.1) * rR idx.2.1 * 1 :=
          mul_le_mul_of_nonneg_left hpow (by have := hrR_pos idx.2.1; positivity)
      _ ≤ 12 * C_R := by
          rw [mul_one]
          exact mul_le_mul h10 (hrR_top idx.2.1) (hrR_pos idx.2.1).le (by norm_num)
      _ ≤ 12 * max rL C_R := mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)

theorem goodItinerarySet_inter_midStrip_subset_iUnion_midCoverCell {M : ℝ} {N_M : ℕ}
    (hN_M : 4 ≤ N_M) (hM : M = iterRealExp N_M 0) (c : Itinerary)
    {ιR : Itinerary → {l : ℤ // ⌊M⌋ ≤ l} → Type*}
    (R : (c' : Itinerary) → (l : {l : ℤ // ⌊M⌋ ≤ l}) → ιR c' l → Set ℂ)
    (rR : {l : ℤ // ⌊M⌋ ≤ l} → ℝ) (hrR_pos : ∀ l, 0 < rR l)
    (hrR_le : ∀ l, rR l ≤ constB * Real.exp (-(l.1 : ℝ)))
    (hR_sub : ∀ c' l j, R c' l j ⊆ stripRect l.1 (c' 0))
    (hR_bdd : ∀ c' l j, Bornology.IsBounded (R c' l j))
    (hR_diam : ∀ c' l j, Metric.diam (R c' l j) ≤ rR l)
    (hR_cov : ∀ c', goodItinerarySet c' M ∩ closedRightHalfPlane M ⊆
      ⋃ l, ⋃ j, R c' l j)
    {ιL : Itinerary → {k : ℕ // ⌊M⌋ ≤ (k : ℤ)} → Type*}
    (L : (c' : Itinerary) → (k : {k : ℕ // ⌊M⌋ ≤ (k : ℤ)}) → ιL c' k → Set ℂ)
    (hL_sub : ∀ c' k j, L c' k j ⊆ stripRect (-k.1) (c' 0))
    (hL_cov : ∀ c', goodItinerarySet c' M ∩ closedLeftHalfPlane (-M) ⊆
      ⋃ k, ⋃ j, L c' k j) :
    goodItinerarySet c M ∩ midStrip M ⊆
      ⋃ idx : midCoverIndex M c ιR ιL, midCoverCell M c R rR L idx := by
  classical
  intro z hz
  obtain ⟨m, hm1, hm_deriv, hm_abs⟩ :=
    exists_exit_of_mem_goodItinerarySet_inter_midStrip hz
  let c' := shiftItinerary^[m] c
  let w := iterExp m z
  have hw_good : w ∈ goodItinerarySet c' M := iterExp_mem_goodItinerarySet_shift hz.1 m
  rcases le_abs.mp hm_abs with hw_right | hw_left
  · have hw_R : w ∈ ⋃ l, ⋃ j, R c' l j := hR_cov c' ⟨hw_good, hw_right⟩
    simp only [Set.mem_iUnion] at hw_R
    obtain ⟨l, j, hj⟩ := hw_R
    have hne : (R c' l j).Nonempty := ⟨w, hj⟩
    by_cases hfar : ∀ r < m, 12 * rR l ≤ dist hne.some (iterExp r 0)
    · have hw_ball : w ∈ Metric.ball hne.some (2 * rR l) := by
        rw [Metric.mem_ball]
        have hd := (Metric.dist_le_diam_of_mem (hR_bdd c' l j) hj hne.some_mem).trans
          (hR_diam c' l j)
        linarith [hrR_pos l]
      rw [← iUnion_diskPiece_eq_ball] at hw_ball
      obtain ⟨ε, hε⟩ := Set.mem_iUnion.mp hw_ball
      refine Set.mem_iUnion.mpr ⟨Sum.inr (Sum.inl ⟨⟨m, hm1⟩, l, j, ε⟩), ?_⟩
      rw [midCoverCell_inr_inl, midRightFarCell_def]
      split_ifs <;> try contradiction
      exact ⟨hz, hm_deriv, hj, hε⟩
    · push Not at hfar
      obtain ⟨q₀, hq₀_lt, hq₀_dist⟩ := hfar
      have hsome_rect : hne.some ∈ stripRect l.1 (c' 0) := hR_sub c' l j hne.some_mem
      have hre_rect : (l.1 : ℝ) ≤ hne.some.re ∧ hne.some.re < (l.1 : ℝ) + 1 :=
        ⟨hsome_rect.2.1, hsome_rect.2.2⟩
      have hl_ge := real_ge_ten_thousand_of_floor_le hN_M hM l.2
      have hrR_small : 12 * rR l ≤ 1 / 2 := by
        have hexp : Real.exp (-(l.1 : ℝ)) ≤ Real.exp (-(10000 : ℝ)) :=
          Real.exp_le_exp.mpr (by linarith)
        have h1 : rR l ≤ 7 / (10 : ℝ) ^ 13 := by
          have := (hrR_le l).trans (mul_le_mul_of_nonneg_left
            (hexp.trans inv_exp_ten_thousand_le) constB_pos.le)
          rw [constB_def] at this; linarith
        nlinarith
      have hre_diff : |hne.some.re - iterRealExp q₀ 0| < 1 / 2 := by
        have h1 : |hne.some.re - iterRealExp q₀ 0| ≤ ‖hne.some - iterExp q₀ 0‖ := by
          have : (hne.some - iterExp q₀ 0).re = hne.some.re - iterRealExp q₀ 0 := by
            rw [← Complex.ofReal_zero, iterExp_ofReal]; simp
          exact this ▸ Complex.abs_re_le_norm _
        rw [← Complex.dist_eq] at h1
        linarith
      have hq₀_lo : (l.1 : ℝ) - 1 < iterRealExp q₀ 0 := by
        linarith [hre_rect.1, (abs_lt.mp hre_diff).2]
      have hq₀_hi : iterRealExp q₀ 0 < (l.1 : ℝ) + 2 := by
        linarith [hre_rect.2, (abs_lt.mp hre_diff).1]
      have hnear : ∃ q < m, (l.1 : ℝ) - 1 < iterRealExp q 0 ∧ iterRealExp q 0 < (l.1 : ℝ) + 2 :=
        ⟨q₀, hq₀_lt, hq₀_lo, hq₀_hi⟩
      have hq_eq : hnear.choose = q₀ :=
        eq_of_near_strip hl_ge hq₀_lo hq₀_hi hnear.choose_spec.2.1 hnear.choose_spec.2.2
      let p₀ : ℂ := iterExp hnear.choose 0
      have hw_dist : dist w p₀ < 13 * rR l := by
        have hd := (Metric.dist_le_diam_of_mem (hR_bdd c' l j) hj hne.some_mem).trans
          (hR_diam c' l j)
        have htr := dist_triangle w hne.some p₀
        have hne_p₀ : dist hne.some p₀ < 12 * rR l := by dsimp [p₀]; rw [hq_eq]; exact hq₀_dist
        linarith
      have hw_ne : w ≠ p₀ := not_mem_critPreimageSet_of_mem_goodItinerarySet hz.1 m hnear.choose
      have hw_pos : 0 < dist w p₀ := dist_pos.mpr hw_ne
      have hrl := hrR_pos l
      obtain ⟨s, hs_lo, hs_hi⟩ := Dynamics.exists_pow_le_and_lt_pow (r := 1 / 2)
        (by norm_num) (by norm_num) (div_pos hw_pos (by positivity))
        ((div_lt_one (by positivity : 0 < 13 * rR l)).mpr hw_dist)
      let ρ : ℝ := 13 * rR l * (1 / 2 : ℝ) ^ s
      have hρ_pos : 0 < ρ := by dsimp [ρ]; positivity
      have hρ_lo : ρ / 2 ≤ dist w p₀ := by
        have h1 := (le_div_iff₀ (by positivity : 0 < 13 * rR l)).mp hs_lo
        dsimp [ρ]; rw [pow_succ'] at h1; linarith
      have hρ_hi : dist w p₀ < ρ := by
        have h1 := (div_lt_iff₀ (by positivity : 0 < 13 * rR l)).mp hs_hi
        dsimp [ρ]; linarith
      have hp₀_real : p₀ = (iterRealExp hnear.choose 0 : ℂ) := by
        dsimp [p₀]; rw [← Complex.ofReal_zero, iterExp_ofReal]
      have hre_bound : |w.re - iterRealExp hnear.choose 0| ≤ ρ := by
        have h1 : |w.re - iterRealExp hnear.choose 0| ≤ ‖w - p₀‖ := by
          have : (w - p₀).re = w.re - iterRealExp hnear.choose 0 := by rw [hp₀_real]; simp
          exact this ▸ Complex.abs_re_le_norm _
        rw [← Complex.dist_eq] at h1; exact h1.trans hρ_hi.le
      have him_bound : |w.im| ≤ ρ := by
        have h1 : |w.im| ≤ ‖w - p₀‖ := by
          have : (w - p₀).im = w.im := by rw [hp₀_real]; simp
          exact this ▸ Complex.abs_im_le_norm _
        rw [← Complex.dist_eq] at h1; exact h1.trans hρ_hi.le
      have hstep_pos : 0 < ρ / 64 := by linarith
      have hK_129 : (2 * ρ) / (ρ / 64) + 1 / 2 < (129 : ℝ) := by
        have hρ_ne : ρ ≠ 0 := hρ_pos.ne'
        field_simp [hρ_ne]; norm_num
      obtain ⟨i₀, hi₀⟩ := nearest_grid_bound_129 (iterRealExp hnear.choose 0 - ρ) (2 * ρ)
        w.re (ρ / 64) (by linarith [(abs_le.mp hre_bound).1])
        (by linarith [(abs_le.mp hre_bound).2]) hstep_pos hK_129
      obtain ⟨j₀, hj₀⟩ := nearest_grid_bound_129 (-ρ) (2 * ρ)
        w.im (ρ / 64) (by linarith [(abs_le.mp him_bound).1])
        (by linarith [(abs_le.mp him_bound).2]) hstep_pos hK_129
      let w₀ := nearWhitneyCenter hnear.choose (rR l) s i₀ j₀
      let rad := nearWhitneyRadius (rR l) s
      have hw_w₀ : dist w w₀ < rad := by
        have h1 : |w.re - w₀.re| ≤ ρ / 128 := by
          have hrew : w₀.re = iterRealExp hnear.choose 0 - ρ + (i₀.1 : ℝ) * (ρ / 64) := by
            simp [w₀, nearWhitneyCenter, ρ]
          rw [hrew]; linarith
        have h2 : |w.im - w₀.im| ≤ ρ / 128 := by
          have hrew : w₀.im = -ρ + (j₀.1 : ℝ) * (ρ / 64) := by
            simp [w₀, nearWhitneyCenter, ρ]
          rw [hrew]; linarith
        rw [Complex.dist_eq]
        have htri := Complex.norm_le_abs_re_add_abs_im (w - w₀)
        simp only [Complex.sub_re, Complex.sub_im] at htri
        have hrad_eq : rad = ρ / 32 := rfl
        linarith
      have hdist_5rad : 5 * rad ≤ dist w₀ p₀ := by
        have hrad_eq : rad = ρ / 32 := rfl
        have htri := dist_triangle w w₀ p₀
        linarith
      have hw_piece : w ∈ ⋃ ε : Option Bool, diskPiece w₀ rad ε := by
        rw [iUnion_diskPiece_eq_ball]; exact Metric.mem_ball.mpr hw_w₀
      obtain ⟨ε, hε⟩ := Set.mem_iUnion.mp hw_piece
      refine Set.mem_iUnion.mpr ⟨Sum.inr (Sum.inr (⟨m, hm1⟩, l, s, i₀, j₀, ε)), ?_⟩
      rw [midCoverCell_inr_inr, midRightNearCell_def]
      dsimp only
      split_ifs
      exact ⟨hz, hm_deriv, hε⟩
  · have hw_left' : w ∈ closedLeftHalfPlane (-M) := by
      rw [mem_closedLeftHalfPlane_iff]; dsimp [w]; linarith
    have hw_L : w ∈ ⋃ k, ⋃ j, L c' k j := hL_cov c' ⟨hw_good, hw_left'⟩
    simp only [Set.mem_iUnion] at hw_L
    obtain ⟨k, j, hj⟩ := hw_L
    have hw_ball : w ∈ Metric.ball (stripCenter (-k.1) (c' 0)) 4 :=
      stripRect_subset_ball_stripCenter (-k.1) (c' 0) (hL_sub c' k j hj)
    rw [← iUnion_diskPiece_eq_ball] at hw_ball
    obtain ⟨ε, hε⟩ := Set.mem_iUnion.mp hw_ball
    refine Set.mem_iUnion.mpr ⟨Sum.inl ⟨⟨m, hm1⟩, k, j, ε⟩, ?_⟩
    rw [midCoverCell_inl, midLeftCell_def]
    exact ⟨hz, hm_deriv, hj, hε⟩

private lemma summable_sum_elim {α β : Type*} (f : α → ℝ) (g : β → ℝ)
    (hf : Summable f) (hg : Summable g) : Summable (Sum.elim f g) := by
  let f' : α ⊕ β → ℝ := Sum.elim f 0
  let g' : α ⊕ β → ℝ := Sum.elim 0 g
  have hf' : HasSum f' (∑' a, f a) :=
    (Sum.inl_injective.hasSum_iff (f := f') (fun x hx ↦ by
      cases x with
      | inl a => exact absurd ⟨a, rfl⟩ hx
      | inr b => simp [f'])).mp hf.hasSum
  have hg' : HasSum g' (∑' b, g b) :=
    (Sum.inr_injective.hasSum_iff (f := g') (fun x hx ↦ by
      cases x with
      | inl a => simp [g']
      | inr b => exact absurd ⟨b, rfl⟩ hx)).mp hg.hasSum
  have heq : Sum.elim f g = f' + g' := by ext (a | b) <;> simp [f', g']
  rw [heq]
  exact (hf'.add hg').summable

private lemma tsum_sum_elim {α β : Type*} (f : α → ℝ) (g : β → ℝ)
    (hf : Summable f) (hg : Summable g) :
    ∑' x : α ⊕ β, Sum.elim f g x = (∑' a : α, f a) + ∑' b : β, g b := by
  let f' : α ⊕ β → ℝ := Sum.elim f 0
  let g' : α ⊕ β → ℝ := Sum.elim 0 g
  have hf' : HasSum f' (∑' a, f a) :=
    (Sum.inl_injective.hasSum_iff (f := f') (fun x hx ↦ by
      cases x with
      | inl a => exact absurd ⟨a, rfl⟩ hx
      | inr b => simp [f'])).mp hf.hasSum
  have hg' : HasSum g' (∑' b, g b) :=
    (Sum.inr_injective.hasSum_iff (f := g') (fun x hx ↦ by
      cases x with
      | inl a => simp [g']
      | inr b => exact absurd ⟨b, rfl⟩ hx)).mp hg.hasSum
  have heq : Sum.elim f g = f' + g' := by ext (a | b) <;> simp [f', g']
  rw [heq]
  exact (hf'.add hg').tsum_eq

private lemma nat_pow_rpow_real {x : ℝ} (hx : 0 ≤ x) (n : ℕ) (d : ℝ) :
    (x ^ n) ^ d = (x ^ d) ^ n := by
  rw [← Real.rpow_natCast x n, ← Real.rpow_mul hx, mul_comm (n : ℝ) d, Real.rpow_mul hx,
    Real.rpow_natCast]

private lemma inv_eta_pow_rpow {C₀ : ℝ} (hC₁ : 1 ≤ C₀) (m : ℕ) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) :
    (C₀ / etaConst ^ m) ^ (1 + δ) ≤ C₀ ^ 2 * (etaConst ^ (-(1 + δ))) ^ m := by
  have hm_pos : 0 < etaConst ^ m := pow_pos etaConst_pos m
  have h1d_nn : 0 ≤ 1 + δ := by linarith
  rw [div_eq_mul_inv, Real.mul_rpow (by linarith) (inv_nonneg.mpr hm_pos.le),
    Real.inv_rpow hm_pos.le, nat_pow_rpow_real etaConst_pos.le m (1 + δ), ← inv_pow,
    ← Real.rpow_neg etaConst_pos.le]
  have hC_le : C₀ ^ (1 + δ) ≤ C₀ ^ (2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hC₁ (by linarith)
  rw [Real.rpow_two] at hC_le
  exact mul_le_mul_of_nonneg_right hC_le (pow_nonneg (Real.rpow_nonneg etaConst_pos.le _) m)

private lemma sigma_prod_option_tsum {α : Type*} {β : α → Type*}
    (g : (a : α) × β a → ℝ) (hg_nn : ∀ q, 0 ≤ g q) (hg_sum : Summable g) :
    Summable (fun q : (a : α) × β a × Option Bool ↦ g ⟨q.1, q.2.1⟩) ∧
      ∑' q : (a : α) × β a × Option Bool, g ⟨q.1, q.2.1⟩ =
        3 * ∑' q : (a : α) × β a, g q := by
  let e : ((a : α) × β a) × Option Bool ≃ (a : α) × β a × Option Bool :=
    { toFun := fun ⟨⟨a, b⟩, ε⟩ ↦ ⟨a, b, ε⟩
      invFun := fun ⟨a, b, ε⟩ ↦ ⟨⟨a, b⟩, ε⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  have hprod : Summable (fun p : ((a : α) × β a) × Option Bool ↦ g p.1) := by
    rw [summable_prod_of_nonneg (fun p ↦ hg_nn p.1)]
    refine ⟨fun _ ↦ (hasSum_fintype _).summable, ?_⟩
    have hts : (fun x : (a : α) × β a ↦ ∑' _ : Option Bool, g x) = fun x ↦ 3 * g x := by
      ext x
      simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_option,
        Fintype.card_bool, nsmul_eq_mul]
      norm_num
    rw [hts]
    exact hg_sum.mul_left 3
  have hrew : ((fun q : (a : α) × β a × Option Bool ↦ g ⟨q.1, q.2.1⟩) ∘ e) =
      (fun p : ((a : α) × β a) × Option Bool ↦ g p.1) := by
    ext ⟨⟨a, b⟩, ε⟩; rfl
  refine ⟨e.summable_iff.mp (hrew ▸ hprod), ?_⟩
  rw [← e.tsum_eq (fun q : (a : α) × β a × Option Bool ↦ g ⟨q.1, q.2.1⟩)]
  change ∑' p, ((fun q : (a : α) × β a × Option Bool ↦ g ⟨q.1, q.2.1⟩) ∘ e) p = _
  rw [hrew, hprod.tsum_prod]
  simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_option,
    Fintype.card_bool, nsmul_eq_mul, tsum_mul_left]
  norm_num

private lemma tsum_midLeftCell_le {M δ : ℝ} {N_M : ℕ} (hN_M : 4 ≤ N_M)
    (hM : M = iterRealExp N_M 0) (hδ0 : 0 < δ) (hδ1 : δ < 1) (c : Itinerary)
    {ιL : Itinerary → {k : ℕ // ⌊M⌋ ≤ (k : ℤ)} → Type*}
    (L : (c' : Itinerary) → (k : {k : ℕ // ⌊M⌋ ≤ (k : ℤ)}) → ιL c' k → Set ℂ)
    (hL_bdd : ∀ c' k j, Bornology.IsBounded (L c' k j))
    (hL_sum : ∀ c', Summable (fun q : (k : {k : ℕ // ⌊M⌋ ≤ (k : ℤ)}) × ιL c' k ↦
      (Metric.diam (L c' q.1 q.2)) ^ (1 + δ)) ∧
      ∑' q : (k : {k : ℕ // ⌊M⌋ ≤ (k : ℤ)}) × ιL c' k,
        (Metric.diam (L c' q.1 q.2)) ^ (1 + δ) ≤
        constCTilde * (Real.exp (-(⌊M⌋ : ℝ) * δ) / (1 - Real.exp (-δ)))) :
    Summable (fun idx : midLeftIndex M c ιL ↦
      (Metric.diam (midLeftCell M c L idx)) ^ (1 + δ)) ∧
    ∑' idx : midLeftIndex M c ιL, (Metric.diam (midLeftCell M c L idx)) ^ (1 + δ) ≤
      (432 * constCTilde / (etaConst ^ (1 + δ) - 1)) *
        (Real.exp (-(⌊M⌋ : ℝ) * δ) / (1 - Real.exp (-δ))) := by
  have := etaConst_pos
  have := constCTilde_pos
  have h1d_nn : 0 ≤ 1 + δ := by linarith
  let S_L : ℝ := constCTilde * (Real.exp (-(⌊M⌋ : ℝ) * δ) / (1 - Real.exp (-δ)))
  have hS_L_nn : 0 ≤ S_L := by
    have h2 : 0 < 1 - Real.exp (-δ) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    positivity
  have hslice : ∀ m : {m : ℕ // 1 ≤ m},
      Summable (fun q : (k : {k : ℕ // ⌊M⌋ ≤ (k : ℤ)}) ×
          ιL (shiftItinerary^[m.1] c) k × Option Bool ↦
        (Metric.diam (midLeftCell M c L ⟨m, q.1, q.2.1, q.2.2⟩)) ^ (1 + δ)) ∧
      ∑' q : (k : {k : ℕ // ⌊M⌋ ≤ (k : ℤ)}) × ιL (shiftItinerary^[m.1] c) k × Option Bool,
        (Metric.diam (midLeftCell M c L ⟨m, q.1, q.2.1, q.2.2⟩)) ^ (1 + δ) ≤
        432 * S_L * (etaConst ^ (-(1 + δ))) ^ m.1 := by
    intro m
    let C₀ : ℝ := 144 * (etaConst ^ (-(1 + δ))) ^ m.1
    have hdom := sigma_prod_option_tsum
      (α := {k : ℕ // ⌊M⌋ ≤ (k : ℤ)}) (β := ιL (shiftItinerary^[m.1] c))
      (fun q ↦ C₀ * (Metric.diam (L (shiftItinerary^[m.1] c) q.1 q.2)) ^ (1 + δ))
      (fun _ ↦ by dsimp [C₀]; positivity)
      ((hL_sum (shiftItinerary^[m.1] c)).1.mul_left C₀)
    have hterm : ∀ q : (k : {k : ℕ // ⌊M⌋ ≤ (k : ℤ)}) ×
        ιL (shiftItinerary^[m.1] c) k × Option Bool,
        (Metric.diam (midLeftCell M c L ⟨m, q.1, q.2.1, q.2.2⟩)) ^ (1 + δ) ≤
          C₀ * (Metric.diam (L (shiftItinerary^[m.1] c) q.1 q.2.1)) ^ (1 + δ) := by
      rintro ⟨k, j, ε⟩
      have hd := midLeftCell_diam_le hN_M hM c L hL_bdd ⟨m, k, j, ε⟩
      have hpow := Real.rpow_le_rpow Metric.diam_nonneg hd h1d_nn
      rw [Real.mul_rpow (div_nonneg (by norm_num) (pow_pos etaConst_pos m.1).le)
        Metric.diam_nonneg] at hpow
      have hc := inv_eta_pow_rpow (by norm_num : (1 : ℝ) ≤ 12) m.1 hδ0 hδ1
      rw [show (12 : ℝ) ^ 2 = 144 by norm_num] at hc
      exact hpow.trans (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg Metric.diam_nonneg _))
    have hs : Summable (fun q : (k : {k : ℕ // ⌊M⌋ ≤ (k : ℤ)}) ×
          ιL (shiftItinerary^[m.1] c) k × Option Bool ↦
        (Metric.diam (midLeftCell M c L ⟨m, q.1, q.2.1, q.2.2⟩)) ^ (1 + δ)) :=
      Summable.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg Metric.diam_nonneg _) hterm hdom.1
    refine ⟨hs, ?_⟩
    have hle1 :
        ∑' q : (k : {k : ℕ // ⌊M⌋ ≤ (k : ℤ)}) × ιL (shiftItinerary^[m.1] c) k × Option Bool,
          (Metric.diam (midLeftCell M c L ⟨m, q.1, q.2.1, q.2.2⟩)) ^ (1 + δ) ≤
        ∑' q : (k : {k : ℕ // ⌊M⌋ ≤ (k : ℤ)}) × ιL (shiftItinerary^[m.1] c) k × Option Bool,
          C₀ * (Metric.diam (L (shiftItinerary^[m.1] c) q.1 q.2.1)) ^ (1 + δ) :=
      hs.tsum_le_tsum hterm hdom.1
    calc ∑' q : (k : {k : ℕ // ⌊M⌋ ≤ (k : ℤ)}) × ιL (shiftItinerary^[m.1] c) k × Option Bool,
          (Metric.diam (midLeftCell M c L ⟨m, q.1, q.2.1, q.2.2⟩)) ^ (1 + δ)
        ≤ ∑' q : (k : {k : ℕ // ⌊M⌋ ≤ (k : ℤ)}) × ιL (shiftItinerary^[m.1] c) k × Option Bool,
            C₀ * (Metric.diam (L (shiftItinerary^[m.1] c) q.1 q.2.1)) ^ (1 + δ) := hle1
      _ = 3 * ∑' q : (k : {k : ℕ // ⌊M⌋ ≤ (k : ℤ)}) × ιL (shiftItinerary^[m.1] c) k,
            C₀ * (Metric.diam (L (shiftItinerary^[m.1] c) q.1 q.2)) ^ (1 + δ) := hdom.2
      _ = 3 * C₀ *
            ∑' q : (k : {k : ℕ // ⌊M⌋ ≤ (k : ℤ)}) × ιL (shiftItinerary^[m.1] c) k,
              (Metric.diam (L (shiftItinerary^[m.1] c) q.1 q.2)) ^ (1 + δ) := by
          rw [tsum_mul_left]; ring
      _ ≤ 3 * C₀ * S_L := mul_le_mul_of_nonneg_left (hL_sum (shiftItinerary^[m.1] c)).2
          (by dsimp [C₀]; positivity)
      _ = 432 * S_L * (etaConst ^ (-(1 + δ))) ^ m.1 := by dsimp [C₀]; ring
  have heta := eta_rpow_sum_eq hδ0
  have houter : Summable (fun m : {m : ℕ // 1 ≤ m} ↦
      ∑' q : (k : {k : ℕ // ⌊M⌋ ≤ (k : ℤ)}) × ιL (shiftItinerary^[m.1] c) k × Option Bool,
        (Metric.diam (midLeftCell M c L ⟨m, q.1, q.2.1, q.2.2⟩)) ^ (1 + δ)) :=
    Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ Real.rpow_nonneg Metric.diam_nonneg _)
      (fun m ↦ (hslice m).2) (heta.1.mul_left _)
  have hsig : Summable (fun idx : midLeftIndex M c ιL ↦
      (Metric.diam (midLeftCell M c L idx)) ^ (1 + δ)) :=
    (summable_sigma_of_nonneg fun _ ↦ Real.rpow_nonneg Metric.diam_nonneg _).mpr
      ⟨fun m ↦ (hslice m).1, houter⟩
  refine ⟨hsig, ?_⟩
  rw [hsig.tsum_sigma' (fun m ↦ (hslice m).1)]
  calc ∑' m : {m : ℕ // 1 ≤ m},
        ∑' q : (k : {k : ℕ // ⌊M⌋ ≤ (k : ℤ)}) × ιL (shiftItinerary^[m.1] c) k × Option Bool,
          (Metric.diam (midLeftCell M c L ⟨m, q.1, q.2.1, q.2.2⟩)) ^ (1 + δ)
      ≤ ∑' m : {m : ℕ // 1 ≤ m}, (432 * S_L) * (etaConst ^ (-(1 + δ))) ^ m.1 :=
        houter.tsum_le_tsum (fun m ↦ (hslice m).2) (heta.1.mul_left _)
    _ = 432 * S_L * (etaConst ^ (1 + δ) - 1)⁻¹ := by rw [tsum_mul_left, heta.2]
    _ = (432 * constCTilde / (etaConst ^ (1 + δ) - 1)) *
          (Real.exp (-(⌊M⌋ : ℝ) * δ) / (1 - Real.exp (-δ))) := by
        dsimp [S_L]; ring

private lemma tsum_midRightFarCell_le {M δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (c : Itinerary)
    {ιR : Itinerary → {l : ℤ // ⌊M⌋ ≤ l} → Type*}
    (R : (c' : Itinerary) → (l : {l : ℤ // ⌊M⌋ ≤ l}) → ιR c' l → Set ℂ)
    (rR : {l : ℤ // ⌊M⌋ ≤ l} → ℝ) (hrR_pos : ∀ l, 0 < rR l)
    (hR_bdd : ∀ c' l j, Bornology.IsBounded (R c' l j))
    (hR_sum : ∀ c' l, Summable (fun j ↦ (Metric.diam (R c' l j)) ^ (1 + δ)) ∧
      ∑' j, (Metric.diam (R c' l j)) ^ (1 + δ) ≤ constC * Real.exp (-(l.1 : ℝ) * δ)) :
    Summable (fun idx : midRightFarIndex M c ιR ↦
      (Metric.diam (midRightFarCell M c R rR idx)) ^ (1 + δ)) ∧
    ∑' idx : midRightFarIndex M c ιR, (Metric.diam (midRightFarCell M c R rR idx)) ^ (1 + δ) ≤
      (432 * constC / (etaConst ^ (1 + δ) - 1)) *
        (Real.exp (-(⌊M⌋ : ℝ) * δ) / (1 - Real.exp (-δ))) := by
  have := etaConst_pos
  have := constC_pos
  have h1d_nn : 0 ≤ 1 + δ := by linarith
  let eL : ℕ ≃ {l : ℤ // ⌊M⌋ ≤ l} :=
    { toFun := fun n ↦ ⟨⌊M⌋ + (n : ℤ), by omega⟩
      invFun := fun l ↦ (l.1 - ⌊M⌋).toNat
      left_inv := fun n ↦ by simp
      right_inv := fun ⟨l, hl⟩ ↦ Subtype.ext (by dsimp; omega) }
  have hexp_outer := tsum_shifted_exp_neg_mul (k₀ := ⌊M⌋) hδ0
  have hl_sum : ∀ m : {m : ℕ // 1 ≤ m}, ∀ l : {l : ℤ // ⌊M⌋ ≤ l},
      Summable (fun p : ιR (shiftItinerary^[m.1] c) l × Option Bool ↦
        (Metric.diam (midRightFarCell M c R rR ⟨m, l, p.1, p.2⟩)) ^ (1 + δ)) ∧
      ∑' p : ιR (shiftItinerary^[m.1] c) l × Option Bool,
        (Metric.diam (midRightFarCell M c R rR ⟨m, l, p.1, p.2⟩)) ^ (1 + δ) ≤
        432 * constC * (etaConst ^ (-(1 + δ))) ^ m.1 * Real.exp (-(l.1 : ℝ) * δ) := by
    intro m l
    let c' := shiftItinerary^[m.1] c
    have hterm : ∀ p : ιR c' l × Option Bool,
        (Metric.diam (midRightFarCell M c R rR ⟨m, l, p.1, p.2⟩)) ^ (1 + δ) ≤
          144 * (etaConst ^ (-(1 + δ))) ^ m.1 * (Metric.diam (R c' l p.1)) ^ (1 + δ) := by
      intro ⟨j, ε⟩
      have hd := midRightFarCell_diam_le M c R rR hrR_pos hR_bdd ⟨m, l, j, ε⟩
      have hpow := Real.rpow_le_rpow Metric.diam_nonneg hd h1d_nn
      rw [Real.mul_rpow (div_nonneg (by norm_num) (pow_pos etaConst_pos m.1).le)
        Metric.diam_nonneg] at hpow
      have hc := inv_eta_pow_rpow (by norm_num : (1 : ℝ) ≤ 12) m.1 hδ0 hδ1
      rw [show (12 : ℝ) ^ 2 = 144 by norm_num] at hc
      exact hpow.trans (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg Metric.diam_nonneg _))
    have hdom : Summable (fun p : ιR c' l × Option Bool ↦
        144 * (etaConst ^ (-(1 + δ))) ^ m.1 * (Metric.diam (R c' l p.1)) ^ (1 + δ)) := by
      rw [summable_prod_of_nonneg (fun _ ↦ by positivity)]
      refine ⟨fun _ ↦ (hasSum_fintype _).summable, ?_⟩
      have hts : (fun x : ιR c' l ↦
          ∑' _ : Option Bool, 144 * (etaConst ^ (-(1 + δ))) ^ m.1 *
            (Metric.diam (R c' l x)) ^ (1 + δ)) =
          fun x ↦ 3 * (144 * (etaConst ^ (-(1 + δ))) ^ m.1 *
            (Metric.diam (R c' l x)) ^ (1 + δ)) := by
        ext x
        simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_option,
          Fintype.card_bool, nsmul_eq_mul]
        norm_num
      rw [hts]
      exact ((hR_sum c' l).1.mul_left _).mul_left (3 : ℝ)
    have hs := Summable.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg Metric.diam_nonneg _) hterm hdom
    refine ⟨hs, ?_⟩
    calc ∑' p : ιR c' l × Option Bool,
          (Metric.diam (midRightFarCell M c R rR ⟨m, l, p.1, p.2⟩)) ^ (1 + δ)
        ≤ ∑' p : ιR c' l × Option Bool,
            144 * (etaConst ^ (-(1 + δ))) ^ m.1 * (Metric.diam (R c' l p.1)) ^ (1 + δ) :=
          hs.tsum_le_tsum hterm hdom
      _ = ∑' j : ιR c' l, 3 * (144 * (etaConst ^ (-(1 + δ))) ^ m.1 *
            (Metric.diam (R c' l j)) ^ (1 + δ)) := by
          rw [hdom.tsum_prod]
          refine tsum_congr fun j ↦ by
            simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_option,
              Fintype.card_bool, nsmul_eq_mul]; norm_num
      _ = 432 * (etaConst ^ (-(1 + δ))) ^ m.1 *
            ∑' j : ιR c' l, (Metric.diam (R c' l j)) ^ (1 + δ) := by
          simp only [show ∀ j : ιR c' l, 3 * (144 * (etaConst ^ (-(1 + δ))) ^ m.1 *
              (Metric.diam (R c' l j)) ^ (1 + δ)) =
            (432 * (etaConst ^ (-(1 + δ))) ^ m.1) *
              (Metric.diam (R c' l j)) ^ (1 + δ) by intro j; ring, tsum_mul_left]
      _ ≤ 432 * (etaConst ^ (-(1 + δ))) ^ m.1 * (constC * Real.exp (-(l.1 : ℝ) * δ)) :=
          mul_le_mul_of_nonneg_left (hR_sum c' l).2 (by positivity)
      _ = 432 * constC * (etaConst ^ (-(1 + δ))) ^ m.1 * Real.exp (-(l.1 : ℝ) * δ) := by ring
  have hm_sum : ∀ m : {m : ℕ // 1 ≤ m},
      Summable (fun q : (l : {l : ℤ // ⌊M⌋ ≤ l}) × ιR (shiftItinerary^[m.1] c) l × Option Bool ↦
        (Metric.diam (midRightFarCell M c R rR ⟨m, q.1, q.2.1, q.2.2⟩)) ^ (1 + δ)) ∧
      ∑' q : (l : {l : ℤ // ⌊M⌋ ≤ l}) × ιR (shiftItinerary^[m.1] c) l × Option Bool,
        (Metric.diam (midRightFarCell M c R rR ⟨m, q.1, q.2.1, q.2.2⟩)) ^ (1 + δ) ≤
        432 * constC * (Real.exp (-(⌊M⌋ : ℝ) * δ) / (1 - Real.exp (-δ))) *
          (etaConst ^ (-(1 + δ))) ^ m.1 := by
    intro m
    have hexp_l : Summable (fun l : {l : ℤ // ⌊M⌋ ≤ l} ↦ Real.exp (-(l.1 : ℝ) * δ)) ∧
        ∑' l : {l : ℤ // ⌊M⌋ ≤ l}, Real.exp (-(l.1 : ℝ) * δ) =
          Real.exp (-(⌊M⌋ : ℝ) * δ) / (1 - Real.exp (-δ)) := by
      have hcomp : (fun n : ℕ ↦ Real.exp (-((eL n).1 : ℝ) * δ)) =
          (fun n : ℕ ↦ Real.exp (-((⌊M⌋ + (n : ℤ) : ℤ) : ℝ) * δ)) := by
        ext n; simp [eL]
      have hsum_comp :
          Summable ((fun l : {l : ℤ // ⌊M⌋ ≤ l} ↦ Real.exp (-(l.1 : ℝ) * δ)) ∘ eL) := by
        rw [Function.comp_def, hcomp]; exact hexp_outer.1
      refine ⟨eL.summable_iff.mp hsum_comp, ?_⟩
      rw [← eL.tsum_eq (fun l ↦ Real.exp (-(l.1 : ℝ) * δ)), hcomp, hexp_outer.2]
    have houter_l : Summable (fun l : {l : ℤ // ⌊M⌋ ≤ l} ↦
        ∑' p : ιR (shiftItinerary^[m.1] c) l × Option Bool,
          (Metric.diam (midRightFarCell M c R rR ⟨m, l, p.1, p.2⟩)) ^ (1 + δ)) :=
      Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ Real.rpow_nonneg Metric.diam_nonneg _)
        (fun l ↦ (hl_sum m l).2) (hexp_l.1.mul_left _)
    have hsig_m : Summable (fun q : (l : {l : ℤ // ⌊M⌋ ≤ l}) ×
          ιR (shiftItinerary^[m.1] c) l × Option Bool ↦
        (Metric.diam (midRightFarCell M c R rR ⟨m, q.1, q.2.1, q.2.2⟩)) ^ (1 + δ)) :=
      (summable_sigma_of_nonneg fun _ ↦ Real.rpow_nonneg Metric.diam_nonneg _).mpr
        ⟨fun l ↦ (hl_sum m l).1, houter_l⟩
    refine ⟨hsig_m, ?_⟩
    rw [hsig_m.tsum_sigma' (fun l ↦ (hl_sum m l).1)]
    calc ∑' l : {l : ℤ // ⌊M⌋ ≤ l},
          ∑' p : ιR (shiftItinerary^[m.1] c) l × Option Bool,
            (Metric.diam (midRightFarCell M c R rR ⟨m, l, p.1, p.2⟩)) ^ (1 + δ)
        ≤ ∑' l : {l : ℤ // ⌊M⌋ ≤ l},
            (432 * constC * (etaConst ^ (-(1 + δ))) ^ m.1) * Real.exp (-(l.1 : ℝ) * δ) :=
          houter_l.tsum_le_tsum (fun l ↦ (hl_sum m l).2) (hexp_l.1.mul_left _)
      _ = 432 * constC * (etaConst ^ (-(1 + δ))) ^ m.1 *
            (Real.exp (-(⌊M⌋ : ℝ) * δ) / (1 - Real.exp (-δ))) := by
          rw [tsum_mul_left, hexp_l.2]
      _ = 432 * constC * (Real.exp (-(⌊M⌋ : ℝ) * δ) / (1 - Real.exp (-δ))) *
            (etaConst ^ (-(1 + δ))) ^ m.1 := by ring
  have heta := eta_rpow_sum_eq hδ0
  have houter_m : Summable (fun m : {m : ℕ // 1 ≤ m} ↦
      ∑' q : (l : {l : ℤ // ⌊M⌋ ≤ l}) × ιR (shiftItinerary^[m.1] c) l × Option Bool,
        (Metric.diam (midRightFarCell M c R rR ⟨m, q.1, q.2.1, q.2.2⟩)) ^ (1 + δ)) :=
    Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ Real.rpow_nonneg Metric.diam_nonneg _)
      (fun m ↦ (hm_sum m).2) (heta.1.mul_left _)
  have hsig_all := (summable_sigma_of_nonneg fun _ ↦
    Real.rpow_nonneg Metric.diam_nonneg _).mpr ⟨fun m ↦ (hm_sum m).1, houter_m⟩
  refine ⟨hsig_all, ?_⟩
  rw [hsig_all.tsum_sigma' (fun m ↦ (hm_sum m).1)]
  calc ∑' m : {m : ℕ // 1 ≤ m},
        ∑' q : (l : {l : ℤ // ⌊M⌋ ≤ l}) × ιR (shiftItinerary^[m.1] c) l × Option Bool,
          (Metric.diam (midRightFarCell M c R rR ⟨m, q.1, q.2.1, q.2.2⟩)) ^ (1 + δ)
      ≤ ∑' m : {m : ℕ // 1 ≤ m},
          (432 * constC * (Real.exp (-(⌊M⌋ : ℝ) * δ) / (1 - Real.exp (-δ)))) *
            (etaConst ^ (-(1 + δ))) ^ m.1 :=
        houter_m.tsum_le_tsum (fun m ↦ (hm_sum m).2) (heta.1.mul_left _)
    _ = 432 * constC * (Real.exp (-(⌊M⌋ : ℝ) * δ) / (1 - Real.exp (-δ))) *
          (etaConst ^ (1 + δ) - 1)⁻¹ := by rw [tsum_mul_left, heta.2]
    _ = (432 * constC / (etaConst ^ (1 + δ) - 1)) *
          (Real.exp (-(⌊M⌋ : ℝ) * δ) / (1 - Real.exp (-δ))) := by ring

private lemma tsum_midRightNearCell_le {M δ : ℝ} {N_M : ℕ} (hN_M : 4 ≤ N_M)
    (hM : M = iterRealExp N_M 0) (hδ0 : 0 < δ) (hδ1 : δ < 1) (c : Itinerary)
    (rR : {l : ℤ // ⌊M⌋ ≤ l} → ℝ) (hrR_pos : ∀ l, 0 < rR l)
    (hrR_le : ∀ l, rR l ≤ constB * Real.exp (-(l.1 : ℝ))) :
    Summable (fun idx : midRightNearIndex M ↦
      (Metric.diam (midRightNearCell M c rR idx)) ^ (1 + δ)) ∧
    ∑' idx : midRightNearIndex M, (Metric.diam (midRightNearCell M c rR idx)) ^ (1 + δ) ≤
      (constC / (etaConst ^ (1 + δ) - 1)) *
        (Real.exp (-(⌊M⌋ : ℝ) * δ) / (1 - Real.exp (-δ))) := by
  have := etaConst_pos
  have := constB_pos
  have := constC_pos
  have h1d_nn : 0 ≤ 1 + δ := by linarith
  have hC_ge1 : 1 ≤ constC := by rw [constC_def, constA_def, constB_def]; norm_num
  let eL : ℕ ≃ {l : ℤ // ⌊M⌋ ≤ l} :=
    { toFun := fun n ↦ ⟨⌊M⌋ + (n : ℤ), by omega⟩
      invFun := fun l ↦ (l.1 - ⌊M⌋).toNat
      left_inv := fun n ↦ by simp
      right_inv := fun ⟨l, hl⟩ ↦ Subtype.ext (by dsimp; omega) }
  have hexp_outer := tsum_shifted_exp_neg_mul (k₀ := ⌊M⌋) hδ0
  have hgeom_half := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)
  have hgeom_half_val : ∑' s : ℕ, (1 / 2 : ℝ) ^ s = 2 := by
    rw [hgeom_half.tsum_eq]; norm_num
  have hml_sum : ∀ m : {m : ℕ // 1 ≤ m}, ∀ l : {l : ℤ // ⌊M⌋ ≤ l},
      Summable (fun q : ℕ × Fin 129 × Fin 129 × Option Bool ↦
        (Metric.diam (midRightNearCell M c rR (m, l, q))) ^ (1 + δ)) ∧
      ∑' q : ℕ × Fin 129 × Fin 129 × Option Bool,
        (Metric.diam (midRightNearCell M c rR (m, l, q))) ^ (1 + δ) ≤
        constC * (etaConst ^ (-(1 + δ))) ^ m.1 * Real.exp (-(l.1 : ℝ) * δ) := by
    intro m l
    have hrl := hrR_pos l
    have hl_ge := real_ge_ten_thousand_of_floor_le hN_M hM l.2
    have hexp_l_le : Real.exp (-(l.1 : ℝ)) ≤ 1 / (10 : ℝ) ^ 13 :=
      (Real.exp_le_exp.mpr (by linarith)).trans inv_exp_ten_thousand_le
    have hrR_rpow : (rR l) ^ (1 + δ) ≤ 49 * Real.exp (-(l.1 : ℝ)) * Real.exp (-(l.1 : ℝ) * δ) := by
      have h7 : (rR l) ^ (1 + δ) ≤ (constB * Real.exp (-(l.1 : ℝ))) ^ (1 + δ) :=
        Real.rpow_le_rpow hrl.le (hrR_le l) h1d_nn
      rw [Real.mul_rpow constB_pos.le (Real.exp_pos _).le] at h7
      have hB : constB ^ (1 + δ) ≤ 49 := by
        have h1 : constB ^ (1 + δ) ≤ constB ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by rw [constB_def]; norm_num) (by linarith)
        rw [Real.rpow_two] at h1
        rw [constB_def] at h1 ⊢; norm_num at h1; exact h1
      have hE : (Real.exp (-(l.1 : ℝ))) ^ (1 + δ) =
          Real.exp (-(l.1 : ℝ)) * Real.exp (-(l.1 : ℝ) * δ) := by
        rw [← Real.exp_mul, ← Real.exp_add]; congr 1; ring
      rw [hE] at h7
      have hmul : constB ^ (1 + δ) * (Real.exp (-(l.1 : ℝ)) * Real.exp (-(l.1 : ℝ) * δ)) ≤
          49 * (Real.exp (-(l.1 : ℝ)) * Real.exp (-(l.1 : ℝ) * δ)) :=
        mul_le_mul_of_nonneg_right hB
          (mul_nonneg (Real.exp_pos (-(l.1 : ℝ))).le (Real.exp_pos (-(l.1 : ℝ) * δ)).le)
      linarith [h7.trans hmul]
    let coeff : ℝ := 100 * 49 * Real.exp (-(l.1 : ℝ)) * Real.exp (-(l.1 : ℝ) * δ) *
      (etaConst ^ (-(1 + δ))) ^ m.1
    have hcoeff_nn : 0 ≤ coeff := by dsimp [coeff]; positivity
    have hterm : ∀ q : ℕ × Fin 129 × Fin 129 × Option Bool,
        (Metric.diam (midRightNearCell M c rR (m, l, q))) ^ (1 + δ) ≤
          coeff * (1 / 2 : ℝ) ^ q.1 := by
      rintro ⟨s, i, j, ε⟩
      have hd := midRightNearCell_diam_le hN_M hM c rR hrR_pos hrR_le (m, l, s, i, j, ε)
      dsimp only at hd
      have hpow := Real.rpow_le_rpow Metric.diam_nonneg hd h1d_nn
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) hrl.le] at hpow
      have hc1 := inv_eta_pow_rpow (by norm_num : (1 : ℝ) ≤ 10) m.1 hδ0 hδ1
      rw [show (10 : ℝ) ^ 2 = 100 by norm_num] at hc1
      have hhalf : ((1 / 2 : ℝ) ^ s) ^ (1 + δ) ≤ (1 / 2 : ℝ) ^ s := by
        rw [nat_pow_rpow_real (by norm_num) s (1 + δ)]
        refine pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _) ?_ s
        simpa [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith : 1 ≤ 1 + δ)
      calc (Metric.diam (midRightNearCell M c rR (m, l, s, i, j, ε))) ^ (1 + δ)
          ≤ (100 * (etaConst ^ (-(1 + δ))) ^ m.1) *
              (49 * Real.exp (-(l.1 : ℝ)) * Real.exp (-(l.1 : ℝ) * δ)) *
              (1 / 2 : ℝ) ^ s :=
            hpow.trans (mul_le_mul (mul_le_mul hc1 hrR_rpow (by positivity) (by positivity))
              hhalf (by positivity) (by positivity))
        _ = coeff * (1 / 2 : ℝ) ^ s := by dsimp [coeff]; ring
    have hdom : Summable (fun q : ℕ × Fin 129 × Fin 129 × Option Bool ↦
        coeff * (1 / 2 : ℝ) ^ q.1) := by
      rw [summable_prod_of_nonneg (fun _ ↦ by positivity)]
      refine ⟨fun _ ↦ (hasSum_fintype _).summable, ?_⟩
      have hts : (fun s : ℕ ↦ ∑' _ : Fin 129 × Fin 129 × Option Bool,
          coeff * (1 / 2 : ℝ) ^ s) = fun s ↦ 49923 * (coeff * (1 / 2 : ℝ) ^ s) := by
        ext s
        simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
          Fintype.card_fin, Fintype.card_option, Fintype.card_bool, nsmul_eq_mul, Nat.cast_mul]
        norm_num
      rw [hts]
      exact (hgeom_half.summable.mul_left coeff).mul_left (49923 : ℝ)
    have hs := Summable.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg Metric.diam_nonneg _) hterm hdom
    refine ⟨hs, ?_⟩
    calc ∑' q : ℕ × Fin 129 × Fin 129 × Option Bool,
          (Metric.diam (midRightNearCell M c rR (m, l, q))) ^ (1 + δ)
        ≤ ∑' q : ℕ × Fin 129 × Fin 129 × Option Bool, coeff * (1 / 2 : ℝ) ^ q.1 :=
          hs.tsum_le_tsum hterm hdom
      _ = ∑' s : ℕ, 49923 * (coeff * (1 / 2 : ℝ) ^ s) := by
          rw [hdom.tsum_prod]
          refine tsum_congr fun s ↦ by
            simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
              Fintype.card_fin, Fintype.card_option, Fintype.card_bool, nsmul_eq_mul,
              Nat.cast_mul]; norm_num
      _ = 99846 * coeff := by
          rw [tsum_mul_left, tsum_mul_left, hgeom_half_val]; ring
      _ ≤ 1 * (etaConst ^ (-(1 + δ))) ^ m.1 * Real.exp (-(l.1 : ℝ) * δ) := by
          dsimp [coeff]
          have hnum : 99846 * (100 * 49 * Real.exp (-(l.1 : ℝ))) ≤ 1 := by
            have h1 := mul_le_mul_of_nonneg_left hexp_l_le
              (by norm_num : (0 : ℝ) ≤ 99846 * (100 * 49))
            norm_num at h1 ⊢; linarith
          calc 99846 * (100 * 49 * Real.exp (-(l.1 : ℝ)) * Real.exp (-(l.1 : ℝ) * δ) *
                (etaConst ^ (-(1 + δ))) ^ m.1)
              = (99846 * (100 * 49 * Real.exp (-(l.1 : ℝ)))) *
                  ((etaConst ^ (-(1 + δ))) ^ m.1 * Real.exp (-(l.1 : ℝ) * δ)) := by ring
            _ ≤ 1 * ((etaConst ^ (-(1 + δ))) ^ m.1 * Real.exp (-(l.1 : ℝ) * δ)) :=
                mul_le_mul_of_nonneg_right hnum (by positivity)
            _ = 1 * (etaConst ^ (-(1 + δ))) ^ m.1 * Real.exp (-(l.1 : ℝ) * δ) := by ring
      _ ≤ constC * (etaConst ^ (-(1 + δ))) ^ m.1 * Real.exp (-(l.1 : ℝ) * δ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_ge1 (by positivity))
            (Real.exp_pos _).le
  have hm_sum : ∀ m : {m : ℕ // 1 ≤ m},
      Summable (fun q : {l : ℤ // ⌊M⌋ ≤ l} × ℕ × Fin 129 × Fin 129 × Option Bool ↦
        (Metric.diam (midRightNearCell M c rR (m, q))) ^ (1 + δ)) ∧
      ∑' q : {l : ℤ // ⌊M⌋ ≤ l} × ℕ × Fin 129 × Fin 129 × Option Bool,
        (Metric.diam (midRightNearCell M c rR (m, q))) ^ (1 + δ) ≤
        constC * (Real.exp (-(⌊M⌋ : ℝ) * δ) / (1 - Real.exp (-δ))) *
          (etaConst ^ (-(1 + δ))) ^ m.1 := by
    intro m
    have hexp_l : Summable (fun l : {l : ℤ // ⌊M⌋ ≤ l} ↦ Real.exp (-(l.1 : ℝ) * δ)) ∧
        ∑' l : {l : ℤ // ⌊M⌋ ≤ l}, Real.exp (-(l.1 : ℝ) * δ) =
          Real.exp (-(⌊M⌋ : ℝ) * δ) / (1 - Real.exp (-δ)) := by
      have hcomp : (fun n : ℕ ↦ Real.exp (-((eL n).1 : ℝ) * δ)) =
          (fun n : ℕ ↦ Real.exp (-((⌊M⌋ + (n : ℤ) : ℤ) : ℝ) * δ)) := by
        ext n; simp [eL]
      have hsum_comp :
          Summable ((fun l : {l : ℤ // ⌊M⌋ ≤ l} ↦ Real.exp (-(l.1 : ℝ) * δ)) ∘ eL) := by
        rw [Function.comp_def, hcomp]; exact hexp_outer.1
      refine ⟨eL.summable_iff.mp hsum_comp, ?_⟩
      rw [← eL.tsum_eq (fun l ↦ Real.exp (-(l.1 : ℝ) * δ)), hcomp, hexp_outer.2]
    have houter_l : Summable (fun l : {l : ℤ // ⌊M⌋ ≤ l} ↦
        ∑' q : ℕ × Fin 129 × Fin 129 × Option Bool,
          (Metric.diam (midRightNearCell M c rR (m, l, q))) ^ (1 + δ)) :=
      Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ Real.rpow_nonneg Metric.diam_nonneg _)
        (fun l ↦ (hml_sum m l).2) (hexp_l.1.mul_left _)
    have hprod_m : Summable (fun q : {l : ℤ // ⌊M⌋ ≤ l} × ℕ × Fin 129 × Fin 129 × Option Bool ↦
        (Metric.diam (midRightNearCell M c rR (m, q))) ^ (1 + δ)) :=
      (summable_prod_of_nonneg fun _ ↦ Real.rpow_nonneg Metric.diam_nonneg _).mpr
        ⟨fun l ↦ (hml_sum m l).1, houter_l⟩
    refine ⟨hprod_m, ?_⟩
    rw [hprod_m.tsum_prod]
    calc ∑' l : {l : ℤ // ⌊M⌋ ≤ l},
          ∑' q : ℕ × Fin 129 × Fin 129 × Option Bool,
            (Metric.diam (midRightNearCell M c rR (m, l, q))) ^ (1 + δ)
        ≤ ∑' l : {l : ℤ // ⌊M⌋ ≤ l},
            (constC * (etaConst ^ (-(1 + δ))) ^ m.1) * Real.exp (-(l.1 : ℝ) * δ) :=
          houter_l.tsum_le_tsum (fun l ↦ (hml_sum m l).2) (hexp_l.1.mul_left _)
      _ = constC * (Real.exp (-(⌊M⌋ : ℝ) * δ) / (1 - Real.exp (-δ))) *
            (etaConst ^ (-(1 + δ))) ^ m.1 := by rw [tsum_mul_left, hexp_l.2]; ring
  have heta := eta_rpow_sum_eq hδ0
  have houter_m : Summable (fun m : {m : ℕ // 1 ≤ m} ↦
      ∑' q : {l : ℤ // ⌊M⌋ ≤ l} × ℕ × Fin 129 × Fin 129 × Option Bool,
        (Metric.diam (midRightNearCell M c rR (m, q))) ^ (1 + δ)) :=
    Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ Real.rpow_nonneg Metric.diam_nonneg _)
      (fun m ↦ (hm_sum m).2) (heta.1.mul_left _)
  have hprod_all : Summable (fun idx : midRightNearIndex M ↦
      (Metric.diam (midRightNearCell M c rR idx)) ^ (1 + δ)) :=
    (summable_prod_of_nonneg fun _ ↦ Real.rpow_nonneg Metric.diam_nonneg _).mpr
      ⟨fun m ↦ (hm_sum m).1, houter_m⟩
  refine ⟨hprod_all, ?_⟩
  rw [hprod_all.tsum_prod]
  calc ∑' m : {m : ℕ // 1 ≤ m},
        ∑' q : {l : ℤ // ⌊M⌋ ≤ l} × ℕ × Fin 129 × Fin 129 × Option Bool,
          (Metric.diam (midRightNearCell M c rR (m, q))) ^ (1 + δ)
      ≤ ∑' m : {m : ℕ // 1 ≤ m},
          (constC * (Real.exp (-(⌊M⌋ : ℝ) * δ) / (1 - Real.exp (-δ)))) *
            (etaConst ^ (-(1 + δ))) ^ m.1 :=
        houter_m.tsum_le_tsum (fun m ↦ (hm_sum m).2) (heta.1.mul_left _)
    _ = (constC / (etaConst ^ (1 + δ) - 1)) *
          (Real.exp (-(⌊M⌋ : ℝ) * δ) / (1 - Real.exp (-δ))) := by
        rw [tsum_mul_left, heta.2]; ring

/-- General $(1 + \delta)$-sum bound on the middle-strip pullback covering, controlled by
`constCHat δ`. -/
theorem tsum_midCoverCell_le {M δ : ℝ} {N_M : ℕ} (hN_M : 4 ≤ N_M) (hM : M = iterRealExp N_M 0)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (c : Itinerary)
    {ιR : Itinerary → {l : ℤ // ⌊M⌋ ≤ l} → Type*}
    (R : (c' : Itinerary) → (l : {l : ℤ // ⌊M⌋ ≤ l}) → ιR c' l → Set ℂ)
    (rR : {l : ℤ // ⌊M⌋ ≤ l} → ℝ) (hrR_pos : ∀ l, 0 < rR l)
    (hrR_le : ∀ l, rR l ≤ constB * Real.exp (-(l.1 : ℝ)))
    (hR_bdd : ∀ c' l j, Bornology.IsBounded (R c' l j))
    (hR_sum : ∀ c' l, Summable (fun j ↦ (Metric.diam (R c' l j)) ^ (1 + δ)) ∧
      ∑' j, (Metric.diam (R c' l j)) ^ (1 + δ) ≤ constC * Real.exp (-(l.1 : ℝ) * δ))
    {ιL : Itinerary → {k : ℕ // ⌊M⌋ ≤ (k : ℤ)} → Type*}
    (L : (c' : Itinerary) → (k : {k : ℕ // ⌊M⌋ ≤ (k : ℤ)}) → ιL c' k → Set ℂ)
    (hL_bdd : ∀ c' k j, Bornology.IsBounded (L c' k j))
    (hL_sum : ∀ c', Summable (fun q : (k : {k : ℕ // ⌊M⌋ ≤ (k : ℤ)}) × ιL c' k ↦
      (Metric.diam (L c' q.1 q.2)) ^ (1 + δ)) ∧
      ∑' q : (k : {k : ℕ // ⌊M⌋ ≤ (k : ℤ)}) × ιL c' k,
        (Metric.diam (L c' q.1 q.2)) ^ (1 + δ) ≤
        constCTilde * (Real.exp (-(⌊M⌋ : ℝ) * δ) / (1 - Real.exp (-δ)))) :
    Summable (fun idx : midCoverIndex M c ιR ιL ↦
      (Metric.diam (midCoverCell M c R rR L idx)) ^ (1 + δ)) ∧
    ∑' idx : midCoverIndex M c ιR ιL,
      (Metric.diam (midCoverCell M c R rR L idx)) ^ (1 + δ) ≤
      constCHat δ * (Real.exp (-(⌊M⌋ : ℝ) * δ) / (1 - Real.exp (-δ))) := by
  have hL := tsum_midLeftCell_le hN_M hM hδ0 hδ1 c L hL_bdd hL_sum
  have hRF := tsum_midRightFarCell_le hδ0 hδ1 c R rR hrR_pos hR_bdd hR_sum
  have hRN := tsum_midRightNearCell_le hN_M hM hδ0 hδ1 c rR hrR_pos hrR_le
  have heq : (fun idx : midCoverIndex M c ιR ιL ↦
      (Metric.diam (midCoverCell M c R rR L idx)) ^ (1 + δ)) =
      Sum.elim (fun idx ↦ (Metric.diam (midLeftCell M c L idx)) ^ (1 + δ))
        (Sum.elim (fun idx ↦ (Metric.diam (midRightFarCell M c R rR idx)) ^ (1 + δ))
          (fun idx ↦ (Metric.diam (midRightNearCell M c rR idx)) ^ (1 + δ))) := by
    ext (idx | idx | idx) <;> simp
  rw [heq]
  have hR_sum_elim := summable_sum_elim _ _ hRF.1 hRN.1
  have hall := summable_sum_elim _ _ hL.1 hR_sum_elim
  refine ⟨hall, ?_⟩
  rw [tsum_sum_elim _ _ hL.1 hR_sum_elim, tsum_sum_elim _ _ hRF.1 hRN.1, constCHat_def]
  have hcomb :
      (432 * constCTilde / (etaConst ^ (1 + δ) - 1)) *
          (Real.exp (-(⌊M⌋ : ℝ) * δ) / (1 - Real.exp (-δ))) +
        ((432 * constC / (etaConst ^ (1 + δ) - 1)) *
            (Real.exp (-(⌊M⌋ : ℝ) * δ) / (1 - Real.exp (-δ))) +
          (constC / (etaConst ^ (1 + δ) - 1)) *
            (Real.exp (-(⌊M⌋ : ℝ) * δ) / (1 - Real.exp (-δ)))) =
        (433 * constC + 432 * constCTilde) / (etaConst ^ (1 + δ) - 1) *
          (Real.exp (-(⌊M⌋ : ℝ) * δ) / (1 - Real.exp (-δ))) := by ring
  linarith [hL.2, hRF.2, hRN.2]

end Papers.arxiv_2608_16445


