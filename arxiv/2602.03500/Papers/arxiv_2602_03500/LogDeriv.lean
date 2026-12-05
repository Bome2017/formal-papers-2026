module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Risto Korhonen, Chengliang Tan, "n-th
   Tropical Nevanlinna Theory", arXiv:2602.03500, https://arxiv.org/abs/2602.03500. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_03500.WellDefined
public import Papers.arxiv_2602_03500.HyperExp
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Topology.Algebra.Polynomial

/-!
# Pointwise Shift Estimates and the $n$-th Tropical Logarithmic Derivative Lemma

Formalization of the remaining Section 4 results of *n-th Tropical Nevanlinna Theory*
(`arXiv:2602.03500`): linear lower bound for non-constant characteristic functions, the pointwise
shift-difference estimate (, Eq. ), the Halburd–Korhonen–Tohge
hyper-order shift lemma (, Eq. ), the pointwise $n$-th tropical
logarithmic derivative estimate (, Eq. ), and the $n$-th
tropical logarithmic derivative lemma.

## Main declarations

* `Papers.arxiv_2602_03500.tropChar_linear_lower_bound_of_not_const`,
  `Papers.arxiv_2602_03500.tropChar_tendsto_atTop_of_not_const`,
  `Papers.arxiv_2602_03500.tropChar_eventually_exp_one_le_of_not_const`: linear growth and
  divergence to `+∞` of `tropChar n f` for any non-constant `n`-th tropical meromorphic `f`.
* `Papers.arxiv_2602_03500.tropShift_sub_abs_le`: Lemma 4.5, pointwise
  bound on `|f (δ * r + c) - f (δ * r)|` for well-defined `f`.
* `Papers.arxiv_2602_03500.halburdKorhonenTohge_shift_le`,
  `halburdKorhonenTohge_shift_isLittleO`: Lemma 4.6, hyper-order shift lemma outside a set of
  finite logarithmic measure.
* `Papers.arxiv_2602_03500.pointwise_tropLogDeriv_estimate`,
  `pointwise_tropLogDeriv_isLittleO`: Theorem 4.7, pointwise $n$-th tropical logarithmic
  derivative estimate.
* `Papers.arxiv_2602_03500.tropLogDeriv_lemma`,
  `Papers.arxiv_2602_03500.tropLogDeriv_isLittleO`: Corollary 4.8,
  $n$-th tropical logarithmic derivative lemma.

## Source correspondence

* Section 4 of `tropical_tan.tex`
  (`arXiv:2602.03500`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Topology
open scoped Polynomial ENNReal

namespace Papers.arxiv_2602_03500

/-! ### 1. Linear Growth of Non-Constant Characteristic Functions -/

private lemma polynomial_abs_eval_linear_lower_bound {P : ℝ[X]} (hP : 1 ≤ P.natDegree) :
    ∃ c₀ > 0, ∀ᶠ r in Filter.atTop, c₀ * r ≤ |P.eval r| := by
  let d := P.natDegree
  have hd_pos : 0 < d := hP
  have hP_ne : P ≠ 0 := fun h0 ↦ by simp [d, h0] at hd_pos
  have ha_pos : 0 < |P.leadingCoeff| := abs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hP_ne)
  let B : ℝ := ∑ k ∈ Finset.range d, |P.coeff k|
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ⟨|P.leadingCoeff| / 2, half_pos ha_pos,
    Filter.eventually_atTop.mpr ⟨max 1 (2 * B / |P.leadingCoeff|), fun r hr ↦ ?_⟩⟩
  have hr1 : 1 ≤ r := (le_max_left _ _).trans hr
  have hrB : 2 * B / |P.leadingCoeff| ≤ r := (le_max_right _ _).trans hr
  have heval : P.eval r = P.leadingCoeff * r ^ d + ∑ k ∈ Finset.range d, P.coeff k * r ^ k := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, add_comm]
    rfl
  have htail_abs : |∑ k ∈ Finset.range d, P.coeff k * r ^ k| ≤ B * r ^ (d - 1) := by
    calc |∑ k ∈ Finset.range d, P.coeff k * r ^ k|
        ≤ ∑ k ∈ Finset.range d, |P.coeff k * r ^ k| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k ∈ Finset.range d, |P.coeff k| * r ^ k := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (pow_nonneg (zero_le_one.trans hr1) k)]
      _ ≤ ∑ k ∈ Finset.range d, |P.coeff k| * r ^ (d - 1) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk_le : k ≤ d - 1 := Nat.le_pred_of_lt (Finset.mem_range.mp hk)
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr1 hk_le) (abs_nonneg _)
      _ = B * r ^ (d - 1) := (Finset.sum_mul _ _ _).symm
  have hBr : B ≤ |P.leadingCoeff| / 2 * r := by
    have hmul := (div_le_iff₀ ha_pos).mp hrB
    linarith
  have hrd : r ^ d = r * r ^ (d - 1) := by
    rw [← pow_succ', show d - 1 + 1 = d by omega]
  have htail_le : |∑ k ∈ Finset.range d, P.coeff k * r ^ k| ≤ |P.leadingCoeff| / 2 * r ^ d := by
    calc |∑ k ∈ Finset.range d, P.coeff k * r ^ k|
        ≤ B * r ^ (d - 1) := htail_abs
      _ ≤ (|P.leadingCoeff| / 2 * r) * r ^ (d - 1) :=
          mul_le_mul_of_nonneg_right hBr (pow_nonneg (zero_le_one.trans hr1) _)
      _ = |P.leadingCoeff| / 2 * r ^ d := by rw [mul_assoc, ← hrd]
  have hlead_abs : |P.leadingCoeff * r ^ d| = |P.leadingCoeff| * r ^ d := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg (zero_le_one.trans hr1) _)]
  have hrev :
      |P.leadingCoeff * r ^ d| - |∑ k ∈ Finset.range d, P.coeff k * r ^ k| ≤ |P.eval r| := by
    have htr := abs_add_le (P.eval r) (-(∑ k ∈ Finset.range d, P.coeff k * r ^ k))
    have heq :
        P.eval r + -(∑ k ∈ Finset.range d, P.coeff k * r ^ k) = P.leadingCoeff * r ^ d := by
      rw [heval]; ring
    rw [heq, abs_neg] at htr
    linarith
  have hr_le_pow : r ≤ r ^ d := le_self_pow₀ hr1 hd_pos.ne'
  calc |P.leadingCoeff| / 2 * r
      ≤ |P.leadingCoeff| / 2 * r ^ d := mul_le_mul_of_nonneg_left hr_le_pow (by positivity)
    _ ≤ |P.leadingCoeff| * r ^ d - |∑ k ∈ Finset.range d, P.coeff k * r ^ k| := by linarith
    _ ≤ |P.eval r| := by linarith [hlead_abs]

private lemma abs_eval_le_tropChar {n : ℕ} {f : ℝ → ℝ} (hf : IsTropicalMeromorphic n f) {r : ℝ}
    (hr : 0 < r) :
    |f r| ≤ 4 * tropChar n f r - 2 * f 0 ∧ |f (-r)| ≤ 4 * tropChar n f r - 2 * f 0 := by
  have hm_pos : max (f r) 0 ≤ 2 * tropChar n f r := by
    have hle : tropProximity f r ≤ tropChar n f r := by
      rw [tropChar_def]
      linarith [Finset.sum_nonneg fun j hj ↦ tropCounting_nonneg hf (Finset.mem_Icc.mp hj) r]
    rw [tropProximity_def] at hle
    linarith [le_max_right (f (-r)) (0 : ℝ)]
  have hm_neg : max (f (-r)) 0 ≤ 2 * tropChar n f r := by
    have hle : tropProximity f r ≤ tropChar n f r := by
      rw [tropChar_def]
      linarith [Finset.sum_nonneg fun j hj ↦ tropCounting_nonneg hf (Finset.mem_Icc.mp hj) r]
    rw [tropProximity_def] at hle
    linarith [le_max_right (f r) (0 : ℝ)]
  have hTinv : tropChar n (tropInv f) r = tropChar n f r - f 0 := tropChar_tropInv hf hr
  have hmi_pos : max (-f r) 0 ≤ 2 * tropChar n f r - 2 * f 0 := by
    have hle : tropProximity (tropInv f) r ≤ tropChar n (tropInv f) r := by
      rw [tropChar_def]
      linarith [Finset.sum_nonneg fun j hj ↦
        tropCounting_nonneg hf.tropInv (Finset.mem_Icc.mp hj) r]
    rw [tropProximity_def, tropInv_apply, tropInv_apply] at hle
    linarith [le_max_right (-f (-r)) (0 : ℝ)]
  have hmi_neg : max (-f (-r)) 0 ≤ 2 * tropChar n f r - 2 * f 0 := by
    have hle : tropProximity (tropInv f) r ≤ tropChar n (tropInv f) r := by
      rw [tropChar_def]
      linarith [Finset.sum_nonneg fun j hj ↦
        tropCounting_nonneg hf.tropInv (Finset.mem_Icc.mp hj) r]
    rw [tropProximity_def, tropInv_apply, tropInv_apply] at hle
    linarith [le_max_right (-f r) (0 : ℝ)]
  have habs_split : ∀ x : ℝ, |x| = max x 0 + max (-x) 0 := fun x ↦ by
    rcases le_total x 0 with h | h <;> simp [abs_of_nonpos, abs_of_nonneg, h]
  exact ⟨by rw [habs_split (f r)]; linarith, by rw [habs_split (f (-r))]; linarith⟩

private lemma tropChar_linear_lower_bound_of_tropJump_neg {n : ℕ} {f : ℝ → ℝ}
    (hf : IsTropicalMeromorphic n f) {x₀ : ℝ} {j : ℕ} (hj : j ∈ Set.Icc 1 n)
    (hjump : tropJump f j x₀ < 0) :
    ∃ c₀ > 0, ∀ᶠ r in Filter.atTop, c₀ * r ≤ tropChar n f r := by
  classical
  let m : ℝ := -tropJump f j x₀
  have hm_pos : 0 < m := neg_pos.mpr hjump
  refine ⟨m / 4, by positivity,
    Filter.eventually_atTop.mpr ⟨2 * |x₀| + 2, fun r hr ↦ ?_⟩⟩
  have hx₀_lt : |x₀| < r := by linarith [abs_nonneg x₀]
  have hx₀_Ioo : x₀ ∈ Set.Ioo (-r) r := abs_lt.mp hx₀_lt
  let S : Finset ℝ := (finite_tropJump_ne_zero hf (-r) r).toFinset
  have hx₀_S : x₀ ∈ S.filter (fun x ↦ -r < x ∧ x < r) := by
    refine Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr ?_, hx₀_Ioo⟩
    exact ⟨⟨hx₀_Ioo.1.le, hx₀_Ioo.2.le⟩, j, hj, hjump.ne⟩
  have hcnt_eq := tropCounting_eq_sum hf hj r (S := S) fun x hx hlt ↦
    (Set.Finite.mem_toFinset _).mpr ⟨⟨hx.1.le, hx.2.le⟩, j, hj, hlt.ne⟩
  have hterm_le : m * (r - |x₀|) ^ j ≤ 2 * tropCounting f j r := by
    rw [hcnt_eq, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    have hsingle := Finset.single_le_sum (f := fun x ↦ max (-tropJump f j x) 0 * (r - |x|) ^ j)
      (fun x hx ↦ mul_nonneg (le_max_right _ _) (pow_nonneg
        (sub_nonneg.mpr (abs_lt.mpr (Finset.mem_filter.mp hx).2).le) j)) hx₀_S
    rwa [max_eq_left hm_pos.le] at hsingle
  have hsub_ge1 : 1 ≤ r - |x₀| := by linarith [abs_nonneg x₀]
  have hsub_half : r / 2 ≤ r - |x₀| := by linarith [abs_nonneg x₀]
  have hj_ne0 : j ≠ 0 := Nat.one_le_iff_ne_zero.mp hj.1
  have hpow_ge : r / 2 ≤ (r - |x₀|) ^ j := hsub_half.trans (le_self_pow₀ hsub_ge1 hj_ne0)
  have hcnt_ge : m / 4 * r ≤ tropCounting f j r := by
    have hmul : m * (r / 2) ≤ m * (r - |x₀|) ^ j := mul_le_mul_of_nonneg_left hpow_ge hm_pos.le
    linarith
  have hcnt_le_T : tropCounting f j r ≤ tropChar n f r := by
    rw [tropChar_def]
    have hsingle := Finset.single_le_sum (f := fun k ↦ tropCounting f k r)
      (fun k hk ↦ tropCounting_nonneg hf (Finset.mem_Icc.mp hk) r) (Finset.mem_Icc.mpr hj)
    linarith [tropProximity_nonneg f r]
  exact hcnt_ge.trans hcnt_le_T

/-- Any non-constant `n`-th tropical meromorphic function has at least linear characteristic
growth: `∃ c₀ > 0, ∀ᶠ r in Filter.atTop, c₀ * r ≤ tropChar n f r`. -/
theorem tropChar_linear_lower_bound_of_not_const {n : ℕ} {f : ℝ → ℝ}
    (hf : IsTropicalMeromorphic n f) (hnc : ¬ ∃ C : ℝ, ∀ x : ℝ, f x = C) :
    ∃ c₀ > 0, ∀ᶠ r in Filter.atTop, c₀ * r ≤ tropChar n f r := by
  classical
  by_cases hj : ∃ x₀ : ℝ, ∃ j ∈ Set.Icc 1 n, tropJump f j x₀ ≠ 0
  · rcases hj with ⟨x₀, j, hj_mem, hj_ne⟩
    rcases lt_or_gt_of_ne hj_ne with hlt | hgt
    · exact tropChar_linear_lower_bound_of_tropJump_neg hf hj_mem hlt
    · have hj_inv : tropJump (tropInv f) j x₀ < 0 := by
        change tropJump (-f) j x₀ < 0
        rw [tropJump_neg]
        exact neg_lt_zero.mpr hgt
      obtain ⟨c₁, hc₁, hev⟩ :=
        tropChar_linear_lower_bound_of_tropJump_neg hf.tropInv hj_mem hj_inv
      refine ⟨c₁ / 2, half_pos hc₁, ?_⟩
      filter_upwards [hev, Filter.eventually_ge_atTop (max 1 (2 * |f 0| / c₁))] with r hr_ge hr1
      have hr_pos : 0 < r := by linarith [le_max_left (1 : ℝ) (2 * |f 0| / c₁)]
      have hjen := tropJensenFormula hf hr_pos
      have hf0_le : |f 0| ≤ c₁ / 2 * r := by
        have hmul := (div_le_iff₀ hc₁).mp ((le_max_right (1 : ℝ) (2 * |f 0| / c₁)).trans hr1)
        linarith
      linarith [neg_abs_le (f 0)]
  · push Not at hj
    have hright : ∀ x ≥ 0, f x = (rightPoly f 0).eval x := fun x hx ↦ by
      rcases eq_or_lt_of_le hx with rfl | hxp
      · exact (rightPoly_eval hf 0).symm
      · let S := (finite_rightPoly_ne_leftPoly hf 0 x).toFinset
        have htel := right_telescoping hf le_rfl hxp (S := S) fun y hy hne ↦
          (Set.Finite.mem_toFinset _).mpr ⟨⟨hy.1.le, hy.2.le⟩, hne⟩
        have hzero : ∑ y ∈ S.filter (fun y ↦ 0 < y ∧ y < x),
            ∑ j ∈ Finset.Icc 1 n, tropJump f j y * (x - y) ^ j = 0 :=
          Finset.sum_eq_zero fun y _ ↦ Finset.sum_eq_zero fun j hj_mem ↦ by
            rw [hj y j (Finset.mem_Icc.mp hj_mem), zero_mul]
        rw [hzero, sub_eq_zero] at htel
        exact htel
    have hleft : ∀ x ≤ 0, f x = (leftPoly f 0).eval x := fun x hx ↦ by
      rcases eq_or_lt_of_le hx with rfl | hxn
      · exact (leftPoly_eval hf 0).symm
      · let S := (finite_rightPoly_ne_leftPoly hf x 0).toFinset
        have htel := left_telescoping hf hxn le_rfl (S := S) fun y hy hne ↦
          (Set.Finite.mem_toFinset _).mpr ⟨⟨hy.1.le, hy.2.le⟩, hne⟩
        have hzero : ∑ y ∈ S.filter (fun y ↦ x < y ∧ y < 0),
            ∑ j ∈ Finset.Icc 1 n, tropJump f j y * (y - x) ^ j = 0 :=
          Finset.sum_eq_zero fun y _ ↦ Finset.sum_eq_zero fun j hj_mem ↦ by
            rw [hj y j (Finset.mem_Icc.mp hj_mem), zero_mul]
        rw [hzero, sub_eq_zero] at htel
        exact htel
    have hdeg : 1 ≤ (rightPoly f 0).natDegree ∨ 1 ≤ (leftPoly f 0).natDegree := by
      by_contra hnot
      push Not at hnot
      have hr0 : (rightPoly f 0).natDegree = 0 := by omega
      have hl0 : (leftPoly f 0).natDegree = 0 := by omega
      have hrc : rightPoly f 0 = Polynomial.C (f 0) := by
        have hc := Polynomial.eq_C_of_natDegree_eq_zero hr0
        have hev := rightPoly_eval hf 0
        rw [hc, Polynomial.eval_C] at hev
        rwa [hev] at hc
      have hlc : leftPoly f 0 = Polynomial.C (f 0) := by
        have hc := Polynomial.eq_C_of_natDegree_eq_zero hl0
        have hev := leftPoly_eval hf 0
        rw [hc, Polynomial.eval_C] at hev
        rwa [hev] at hc
      refine hnc ⟨f 0, fun x ↦ ?_⟩
      rcases le_total 0 x with hx | hx
      · rw [hright x hx, hrc, Polynomial.eval_C]
      · rw [hleft x hx, hlc, Polynomial.eval_C]
    rcases hdeg with hr_deg | hl_deg
    · obtain ⟨c₁, hc₁, hev⟩ := polynomial_abs_eval_linear_lower_bound hr_deg
      refine ⟨c₁ / 8, by positivity, ?_⟩
      filter_upwards [hev, Filter.eventually_ge_atTop (max 1 (4 * |f 0| / c₁))] with r hr_p hr1
      have hr_pos : 0 < r := by linarith [le_max_left (1 : ℝ) (4 * |f 0| / c₁)]
      have hbd := (abs_eval_le_tropChar hf hr_pos).1
      rw [← hright r hr_pos.le] at hr_p
      have hf0_le : 2 * |f 0| ≤ c₁ / 2 * r := by
        have hmul := (div_le_iff₀ hc₁).mp ((le_max_right (1 : ℝ) (4 * |f 0| / c₁)).trans hr1)
        linarith
      linarith [neg_abs_le (f 0)]
    · let Q : ℝ[X] := (leftPoly f 0).comp (-Polynomial.X)
      have hQ_deg : 1 ≤ Q.natDegree := by
        dsimp only [Q]
        rw [Polynomial.natDegree_comp, Polynomial.natDegree_neg, Polynomial.natDegree_X, mul_one]
        exact hl_deg
      obtain ⟨c₁, hc₁, hev⟩ := polynomial_abs_eval_linear_lower_bound hQ_deg
      refine ⟨c₁ / 8, by positivity, ?_⟩
      filter_upwards [hev, Filter.eventually_ge_atTop (max 1 (4 * |f 0| / c₁))] with r hr_p hr1
      have hr_pos : 0 < r := by linarith [le_max_left (1 : ℝ) (4 * |f 0| / c₁)]
      have hbd := (abs_eval_le_tropChar hf hr_pos).2
      have hQ_eval : Q.eval r = f (-r) := by
        simp [Q, hleft (-r) (by linarith)]
      rw [hQ_eval] at hr_p
      have hf0_le : 2 * |f 0| ≤ c₁ / 2 * r := by
        have hmul := (div_le_iff₀ hc₁).mp ((le_max_right (1 : ℝ) (4 * |f 0| / c₁)).trans hr1)
        linarith
      linarith [neg_abs_le (f 0)]

/-- For any non-constant `n`-th tropical meromorphic function, `tropChar n f r → +∞` as
`r → +∞`. -/
theorem tropChar_tendsto_atTop_of_not_const {n : ℕ} {f : ℝ → ℝ}
    (hf : IsTropicalMeromorphic n f) (hnc : ¬ ∃ C : ℝ, ∀ x : ℝ, f x = C) :
    Filter.Tendsto (tropChar n f) Filter.atTop Filter.atTop := by
  obtain ⟨c₀, hc₀, hev⟩ := tropChar_linear_lower_bound_of_not_const hf hnc
  exact Filter.tendsto_atTop_mono' Filter.atTop hev
    (Filter.Tendsto.const_mul_atTop hc₀ Filter.tendsto_id)

/-- For any non-constant `n`-th tropical meromorphic function, eventually
`Real.exp 1 ≤ tropChar n f r`. -/
theorem tropChar_eventually_exp_one_le_of_not_const {n : ℕ} {f : ℝ → ℝ}
    (hf : IsTropicalMeromorphic n f) (hnc : ¬ ∃ C : ℝ, ∀ x : ℝ, f x = C) :
    ∀ᶠ r in Filter.atTop, Real.exp 1 ≤ tropChar n f r :=
  (tropChar_tendsto_atTop_of_not_const hf hnc).eventually_ge_atTop (Real.exp 1)

/-! ### 2. Lemma 4.5: Pointwise Shift Difference Estimate -/

private lemma abs_sum_mul_le_of_uniform_sign {ι : Type*} (s : Finset ι) (a w : ι → ℝ) {M : ℝ}
    (hsgn : (∀ i ∈ s, 0 ≤ a i) ∨ (∀ i ∈ s, a i ≤ 0))
    (hw : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ M) :
    |∑ i ∈ s, a i * w i| ≤ M * |∑ i ∈ s, a i| := by
  rcases hsgn with hpos | hneg
  · have hsum_nn : 0 ≤ ∑ i ∈ s, a i * w i :=
      Finset.sum_nonneg fun i hi ↦ mul_nonneg (hpos i hi) (hw i hi).1
    have ha_nn : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg hpos
    rw [abs_of_nonneg hsum_nn, abs_of_nonneg ha_nn, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [mul_comm M (a i)]
    exact mul_le_mul_of_nonneg_left (hw i hi).2 (hpos i hi)
  · have hpos : ∀ i ∈ s, 0 ≤ (-a i) := fun i hi ↦ neg_nonneg.mpr (hneg i hi)
    have hsum_nn : 0 ≤ ∑ i ∈ s, (-a i) * w i :=
      Finset.sum_nonneg fun i hi ↦ mul_nonneg (hpos i hi) (hw i hi).1
    have ha_nn : 0 ≤ ∑ i ∈ s, (-a i) := Finset.sum_nonneg hpos
    have h1 : |∑ i ∈ s, a i * w i| = ∑ i ∈ s, (-a i) * w i := by
      rw [show (∑ i ∈ s, a i * w i) = -(∑ i ∈ s, (-a i) * w i) by
        simp [neg_mul, Finset.sum_neg_distrib], abs_neg, abs_of_nonneg hsum_nn]
    have h2 : |∑ i ∈ s, a i| = ∑ i ∈ s, (-a i) := by
      rw [show (∑ i ∈ s, a i) = -(∑ i ∈ s, (-a i)) by simp [Finset.sum_neg_distrib],
        abs_neg, abs_of_nonneg ha_nn]
    rw [h1, h2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [mul_comm M (-a i)]
    exact mul_le_mul_of_nonneg_left (hw i hi).2 (hpos i hi)

private lemma tropShift_sub_abs_le_pos {n : ℕ} {f : ℝ → ℝ} (hf : IsWellDefinedTropical n f)
    {α c r : ℝ} (hα : 1 < α) (hc : c ≠ 0)
    (hr : max (2 * |c|) ((3 - α) / (α - 1) * |c|) < r) :
    |f (r + c) - f r| ≤
      32 * |c| / ((α - 1) * (r + |c|)) * (tropChar n f (α * (r + |c|)) + |f 0| / 2) := by
  classical
  have h2c : 2 * |c| < r := (le_max_left _ _).trans_lt hr
  have h3a : (3 - α) / (α - 1) * |c| < r := (le_max_right _ _).trans_lt hr
  have hc_pos : 0 < |c| := abs_pos.mpr hc
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  let u : ℝ := min r (r + c)
  let v : ℝ := max r (r + c)
  let ρ : ℝ := (α + 1) / 2 * (r + |c|)
  have hu_pos : 0 < u := by
    have : r - |c| ≤ u := le_min (by linarith) (by linarith [neg_abs_le c])
    linarith
  have huv_sub : v - u = |c| := by
    rcases le_total c 0 with hc0 | hc0
    · simp only [u, v, min_eq_right (by linarith : r + c ≤ r),
        max_eq_left (by linarith : r + c ≤ r), abs_of_nonpos hc0]
      ring
    · simp only [u, v, min_eq_left (by linarith : r ≤ r + c),
        max_eq_right (by linarith : r ≤ r + c), abs_of_nonneg hc0]
      ring
  have huv : u < v := by linarith
  have hv_le : v ≤ r + |c| := max_le (by linarith) (by linarith [le_abs_self c])
  have hrc_pos : 0 < r + |c| := by linarith
  have hrc_lt_ρ : r + |c| < ρ := by
    have : ρ - (r + |c|) = (α - 1) / 2 * (r + |c|) := by dsimp only [ρ]; ring
    linarith [mul_pos (half_pos hα1) hrc_pos]
  have hρ_lt : ρ < α * (r + |c|) := by
    have : α * (r + |c|) - ρ = (α - 1) / 2 * (r + |c|) := by dsimp only [ρ]; ring
    linarith [mul_pos (half_pos hα1) hrc_pos]
  have hv_lt_ρ : v < ρ := hv_le.trans_lt hrc_lt_ρ
  have hρ_pos : 0 < ρ := hu_pos.trans (huv.trans hv_lt_ρ)
  have hρ_gap_pos : 0 < ρ - (r + |c|) := sub_pos.mpr hrc_lt_ρ
  have hρ_gap_eq : ρ - (r + |c|) = (α - 1) / 2 * (r + |c|) := by dsimp only [ρ]; ring
  have hc_le_gap : |c| ≤ ρ - (r + |c|) := by
    have h3a' : (3 - α) * |c| / (α - 1) < r := by rwa [← div_mul_eq_mul_div]
    have hmul : (3 - α) * |c| < r * (α - 1) := (div_lt_iff₀ hα1).mp h3a'
    linarith
  let q : ℝ := |c| / (ρ - (r + |c|))
  have hq_pos : 0 < q := div_pos hc_pos hρ_gap_pos
  have hq_le1 : q ≤ 1 := (div_le_one hρ_gap_pos).mpr hc_le_gap
  let S : Finset ℝ := (finite_rightPoly_ne_leftPoly hf.1 u ρ).toFinset
  let S₁ : Finset ℝ := S.filter (fun x ↦ u < x ∧ x < v)
  let S₂ : Finset ℝ := S.filter (fun x ↦ u < x ∧ x < ρ)
  have hS₁_sub : S₁ ⊆ S₂ := fun x hx ↦ by
    rcases Finset.mem_filter.mp hx with ⟨hxS, h1, h2⟩
    exact Finset.mem_filter.mpr ⟨hxS, h1, h2.trans hv_lt_ρ⟩
  have htel_v := right_telescoping hf.1 hu_pos.le huv (S := S) fun x hx hne ↦
    (Set.Finite.mem_toFinset _).mpr ⟨⟨hx.1.le, (hx.2.trans hv_lt_ρ).le⟩, hne⟩
  have htel_ρ := right_telescoping hf.1 hu_pos.le (huv.trans hv_lt_ρ) (S := S) fun x hx hne ↦
    (Set.Finite.mem_toFinset _).mpr ⟨⟨hx.1.le, hx.2.le⟩, hne⟩
  let P : ℝ[X] := rightPoly f u
  have hP_deg : P.natDegree ≤ n := rightPoly_natDegree_le hf.1 u
  have hP_eval : P.eval u = f u := rightPoly_eval hf.1 u
  have htay_v := poly_eval_sub_eq_sum_Icc hP_deg u v
  have htay_ρ := poly_eval_sub_eq_sum_Icc hP_deg u ρ
  rw [hP_eval] at htay_v htay_ρ
  let a : ℕ → ℝ := fun j ↦
    (Polynomial.derivative^[j] P).eval u / (j.factorial : ℝ) * (ρ - u) ^ j
  have hρu_pos : 0 < ρ - u := sub_pos.mpr (huv.trans hv_lt_ρ)
  have hPv_eq : P.eval v - f u = ∑ j ∈ Finset.Icc 1 n, a j * ((v - u) / (ρ - u)) ^ j := by
    rw [htay_v]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [a]
    rw [div_pow, mul_assoc, mul_div_cancel₀ _ (pow_pos hρu_pos j).ne']
  have hPρ_eq : P.eval ρ - f u = ∑ j ∈ Finset.Icc 1 n, a j := htay_ρ
  have hsgn : (∀ j ∈ Finset.Icc 1 n, 0 ≤ a j) ∨ (∀ j ∈ Finset.Icc 1 n, a j ≤ 0) := by
    rcases wellDefinedPoly_deriv_uniform_sign_pos (hf.rightPoly u) with hpos | hneg
    · exact Or.inl fun j hj ↦ mul_nonneg
        (div_nonneg (hpos j (Finset.mem_Icc.mp hj).1 u hu_pos) (Nat.cast_nonneg _))
        (pow_nonneg hρu_pos.le j)
    · exact Or.inr fun j hj ↦ mul_nonpos_of_nonpos_of_nonneg
        (div_nonpos_of_nonpos_of_nonneg (hneg j (Finset.mem_Icc.mp hj).1 u hu_pos)
          (Nat.cast_nonneg _))
        (pow_nonneg hρu_pos.le j)
  have hratio_u : (v - u) / (ρ - u) ≤ q := by
    rw [huv_sub]
    exact div_le_div_of_nonneg_left hc_pos.le hρ_gap_pos (by linarith)
  have hratio_u_pow : ∀ j ∈ Finset.Icc 1 n,
      0 ≤ ((v - u) / (ρ - u)) ^ j ∧ ((v - u) / (ρ - u)) ^ j ≤ q := fun j hj ↦ by
    have h0 : 0 ≤ (v - u) / (ρ - u) := div_nonneg (sub_pos.mpr huv).le hρu_pos.le
    have h1 : (v - u) / (ρ - u) ≤ 1 := hratio_u.trans hq_le1
    refine ⟨pow_nonneg h0 j, ?_⟩
    calc ((v - u) / (ρ - u)) ^ j ≤ ((v - u) / (ρ - u)) ^ 1 :=
          pow_le_pow_of_le_one h0 h1 (Finset.mem_Icc.mp hj).1
      _ = (v - u) / (ρ - u) := pow_one _
      _ ≤ q := hratio_u
  have hPv_bd : |P.eval v - f u| ≤ q * |P.eval ρ - f u| := by
    rw [hPv_eq, hPρ_eq]
    exact abs_sum_mul_le_of_uniform_sign (Finset.Icc 1 n) a _ hsgn hratio_u_pow
  have hPρ_bd : |P.eval ρ - f u| ≤ |f ρ| + |f u| +
      ∑ x ∈ S₂, ∑ j ∈ Finset.Icc 1 n, |tropJump f j x| * (ρ - x) ^ j := by
    have hrew : P.eval ρ - f u = (f ρ - f u) - (f ρ - P.eval ρ) := by ring
    rw [hrew]
    have h1 : |f ρ - f u| ≤ |f ρ| + |f u| := abs_sub _ _
    have h2 : |f ρ - P.eval ρ| ≤
        ∑ x ∈ S₂, ∑ j ∈ Finset.Icc 1 n, |tropJump f j x| * (ρ - x) ^ j := by
      change |f ρ - (rightPoly f u).eval ρ| ≤ _
      rw [htel_ρ]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x hx ↦ ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      have hρx : 0 ≤ ρ - x := sub_nonneg.mpr (Finset.mem_filter.mp hx).2.2.le
      rw [abs_mul, abs_of_nonneg (pow_nonneg hρx j)]
    linarith [abs_sub (f ρ - f u) (f ρ - P.eval ρ)]
  have hjump_bd : |f v - P.eval v| ≤
      q * ∑ x ∈ S₂, ∑ j ∈ Finset.Icc 1 n, |tropJump f j x| * (ρ - x) ^ j := by
    change |f v - (rightPoly f u).eval v| ≤ _
    rw [htel_v]
    have hterm : ∀ x ∈ S₁, |∑ j ∈ Finset.Icc 1 n, tropJump f j x * (v - x) ^ j| ≤
        q * ∑ j ∈ Finset.Icc 1 n, |tropJump f j x| * (ρ - x) ^ j := fun x hx ↦ by
      have hxI := (Finset.mem_filter.mp hx).2
      have hvx_pos : 0 < v - x := sub_pos.mpr hxI.2
      have hρx_pos : 0 < ρ - x := sub_pos.mpr (hxI.2.trans hv_lt_ρ)
      have hrat_le : (v - x) / (ρ - x) ≤ q := by
        have hnum : v - x ≤ |c| := by linarith [hxI.1, huv_sub]
        have hden : ρ - (r + |c|) ≤ ρ - x := by linarith [hxI.2, hv_le]
        exact div_le_div₀ hc_pos.le hnum hρ_gap_pos hden
      have hrat_pow : ∀ j ∈ Finset.Icc 1 n, (v - x) ^ j ≤ q * (ρ - x) ^ j := fun j hj ↦ by
        have h0 : 0 ≤ (v - x) / (ρ - x) := div_nonneg hvx_pos.le hρx_pos.le
        have h1 : (v - x) / (ρ - x) ≤ 1 := hrat_le.trans hq_le1
        have hp : ((v - x) / (ρ - x)) ^ j ≤ q :=
          (pow_le_pow_of_le_one h0 h1 (Finset.mem_Icc.mp hj).1).trans (by
            rw [pow_one]; exact hrat_le)
        rw [div_pow, div_le_iff₀ (pow_pos hρx_pos j)] at hp
        exact hp
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      rw [abs_mul, abs_of_nonneg (pow_nonneg hvx_pos.le j), ← mul_assoc, mul_comm q, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hrat_pow j hj) (abs_nonneg _)
    calc |∑ x ∈ S₁, ∑ j ∈ Finset.Icc 1 n, tropJump f j x * (v - x) ^ j|
        ≤ ∑ x ∈ S₁, |∑ j ∈ Finset.Icc 1 n, tropJump f j x * (v - x) ^ j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x ∈ S₁, q * ∑ j ∈ Finset.Icc 1 n, |tropJump f j x| * (ρ - x) ^ j :=
          Finset.sum_le_sum hterm
      _ = q * ∑ x ∈ S₁, ∑ j ∈ Finset.Icc 1 n, |tropJump f j x| * (ρ - x) ^ j :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ q * ∑ x ∈ S₂, ∑ j ∈ Finset.Icc 1 n, |tropJump f j x| * (ρ - x) ^ j := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hS₁_sub ?_)
            hq_pos.le
          intro x hx _
          exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (abs_nonneg _)
            (pow_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp hx).2.2.le) j)
  let S_all : Finset ℝ := S₂ ∪ (finite_tropJump_ne_zero hf.1 (-ρ) ρ).toFinset ∪
    (finite_tropJump_ne_zero hf.1.tropInv (-ρ) ρ).toFinset
  have hjump_sum_le :
      ∑ x ∈ S₂, ∑ j ∈ Finset.Icc 1 n, |tropJump f j x| * (ρ - x) ^ j ≤
        2 * ∑ j ∈ Finset.Icc 1 n, tropCounting f j ρ +
          2 * ∑ j ∈ Finset.Icc 1 n, tropCounting (tropInv f) j ρ := by
    rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj' := Finset.mem_Icc.mp hj
    have hSf : ∀ x ∈ Set.Ioo (-ρ) ρ, tropJump f j x < 0 → x ∈ S_all := fun x hx hlt ↦
      Finset.mem_union_left _ (Finset.mem_union_right _
        ((Set.Finite.mem_toFinset _).mpr ⟨⟨hx.1.le, hx.2.le⟩, j, hj', hlt.ne⟩))
    have hSinv : ∀ x ∈ Set.Ioo (-ρ) ρ, tropJump (tropInv f) j x < 0 → x ∈ S_all :=
      fun x hx hlt ↦ Finset.mem_union_right _
        ((Set.Finite.mem_toFinset _).mpr ⟨⟨hx.1.le, hx.2.le⟩, j, hj', hlt.ne⟩)
    have hc1 := tropCounting_eq_sum hf.1 hj' ρ hSf
    have hc2 := tropCounting_eq_sum hf.1.tropInv hj' ρ hSinv
    have hS₂_sub : S₂ ⊆ S_all.filter (fun x ↦ -ρ < x ∧ x < ρ) := fun x hx ↦ by
      have hxI := (Finset.mem_filter.mp hx).2
      have hxpos : 0 < x := hu_pos.trans hxI.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_left _ hx),
        by linarith, hxI.2⟩
    have hsplit : ∑ x ∈ S₂, |tropJump f j x| * (ρ - x) ^ j =
        ∑ x ∈ S₂, max (-tropJump f j x) 0 * (ρ - |x|) ^ j +
          ∑ x ∈ S₂, max (-tropJump (tropInv f) j x) 0 * (ρ - |x|) ^ j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hxpos : 0 < x := hu_pos.trans (Finset.mem_filter.mp hx).2.1
      rw [abs_of_pos hxpos, ← add_mul]
      congr 1
      change |tropJump f j x| = max (-tropJump f j x) 0 + max (-tropJump (-f) j x) 0
      rw [tropJump_neg, neg_neg]
      rcases le_total (tropJump f j x) 0 with h | h <;>
        simp [abs_of_nonpos, abs_of_nonneg, h]
    have h1 : ∑ x ∈ S₂, max (-tropJump f j x) 0 * (ρ - |x|) ^ j ≤ 2 * tropCounting f j ρ := by
      rw [hc1, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
      refine Finset.sum_le_sum_of_subset_of_nonneg hS₂_sub fun x hx _ ↦ ?_
      exact mul_nonneg (le_max_right _ _)
        (pow_nonneg (sub_nonneg.mpr (abs_lt.mpr (Finset.mem_filter.mp hx).2).le) j)
    have h2 : ∑ x ∈ S₂, max (-tropJump (tropInv f) j x) 0 * (ρ - |x|) ^ j ≤
        2 * tropCounting (tropInv f) j ρ := by
      rw [hc2, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
      refine Finset.sum_le_sum_of_subset_of_nonneg hS₂_sub fun x hx _ ↦ ?_
      exact mul_nonneg (le_max_right _ _)
        (pow_nonneg (sub_nonneg.mpr (abs_lt.mpr (Finset.mem_filter.mp hx).2).le) j)
    linarith
  have hprox_bd : ∀ y : ℝ, 0 < y →
      |f y| ≤ 2 * tropProximity f y + 2 * tropProximity (tropInv f) y :=
    fun y _ ↦ by
      rw [tropProximity_def, tropProximity_def, tropInv_apply, tropInv_apply]
      have h1 : max (f y) 0 + max (-f y) 0 = |f y| := by
        rcases le_total (f y) 0 with h | h <;> simp [abs_of_nonpos, abs_of_nonneg, h]
      linarith [le_max_right (f (-y)) (0 : ℝ), le_max_right (-f (-y)) (0 : ℝ)]
  have hfu_le : |f u| ≤ 2 * tropChar n f ρ + 2 * tropChar n (tropInv f) ρ := by
    have hm1 : tropProximity f u ≤ tropChar n f u := by
      rw [tropChar_def]
      linarith [Finset.sum_nonneg fun j hj ↦ tropCounting_nonneg hf.1 (Finset.mem_Icc.mp hj) u]
    have hm2 : tropProximity (tropInv f) u ≤ tropChar n (tropInv f) u := by
      rw [tropChar_def]
      linarith [Finset.sum_nonneg fun j hj ↦
        tropCounting_nonneg hf.1.tropInv (Finset.mem_Icc.mp hj) u]
    have hmono1 : tropChar n f u ≤ tropChar n f ρ :=
      tropChar_mono_of_wellDefined hf hu_pos.le hρ_pos.le (huv.trans hv_lt_ρ).le
    have hmono2 : tropChar n (tropInv f) u ≤ tropChar n (tropInv f) ρ :=
      tropChar_mono_of_wellDefined hf.neg hu_pos.le hρ_pos.le (huv.trans hv_lt_ρ).le
    linarith [hprox_bd u hu_pos]
  have hfρ_le : |f ρ| ≤ 2 * tropProximity f ρ + 2 * tropProximity (tropInv f) ρ :=
    hprox_bd ρ hρ_pos
  have hsum_char : |f ρ| + |f u| + 2 * (2 * ∑ j ∈ Finset.Icc 1 n, tropCounting f j ρ +
      2 * ∑ j ∈ Finset.Icc 1 n, tropCounting (tropInv f) j ρ) ≤
      6 * tropChar n f ρ + 6 * tropChar n (tropInv f) ρ := by
    have hT1 : tropChar n f ρ = tropProximity f ρ + ∑ j ∈ Finset.Icc 1 n, tropCounting f j ρ :=
      tropChar_def n f ρ
    have hT2 : tropChar n (tropInv f) ρ =
        tropProximity (tropInv f) ρ + ∑ j ∈ Finset.Icc 1 n, tropCounting (tropInv f) j ρ :=
      tropChar_def n (tropInv f) ρ
    have hm1 : 0 ≤ tropProximity f ρ := tropProximity_nonneg f ρ
    have hm2 : 0 ≤ tropProximity (tropInv f) ρ := tropProximity_nonneg (tropInv f) ρ
    linarith
  have hjen : tropChar n (tropInv f) ρ = tropChar n f ρ - f 0 := tropChar_tropInv hf.1 hρ_pos
  have hT_nonneg : 0 ≤ tropChar n f ρ := tropChar_nonneg hf.1 ρ
  have htot_bd : |f v - f u| ≤ q * (16 * (tropChar n f (α * (r + |c|)) + |f 0| / 2)) := by
    have htri : |f v - f u| ≤ |P.eval v - f u| + |f v - P.eval v| := by
      have h1 := abs_add_le (P.eval v - f u) (f v - P.eval v)
      rwa [show (P.eval v - f u) + (f v - P.eval v) = f v - f u by ring] at h1
    have hmono_α : tropChar n f ρ ≤ tropChar n f (α * (r + |c|)) :=
      tropChar_mono_of_wellDefined hf hρ_pos.le (hρ_pos.le.trans hρ_lt.le) hρ_lt.le
    have hinner : |P.eval ρ - f u| +
        ∑ x ∈ S₂, ∑ j ∈ Finset.Icc 1 n, |tropJump f j x| * (ρ - x) ^ j ≤
        16 * (tropChar n f (α * (r + |c|)) + |f 0| / 2) := by
      linarith [neg_abs_le (f 0), abs_nonneg (f 0)]
    have hmul : q * (|P.eval ρ - f u| +
        ∑ x ∈ S₂, ∑ j ∈ Finset.Icc 1 n, |tropJump f j x| * (ρ - x) ^ j) ≤
        q * (16 * (tropChar n f (α * (r + |c|)) + |f 0| / 2)) :=
      mul_le_mul_of_nonneg_left hinner hq_pos.le
    linarith
  have hf_eq : |f (r + c) - f r| = |f v - f u| := by
    rcases le_total c 0 with hc0 | hc0
    · simp only [u, v, min_eq_right (by linarith : r + c ≤ r),
        max_eq_left (by linarith : r + c ≤ r)]
      exact abs_sub_comm (f (r + c)) (f r)
    · simp only [u, v, min_eq_left (by linarith : r ≤ r + c),
        max_eq_right (by linarith : r ≤ r + c)]
  have hq16 : q * 16 = 32 * |c| / ((α - 1) * (r + |c|)) := by
    dsimp only [q]
    rw [hρ_gap_eq]
    field_simp [hα1.ne', hrc_pos.ne']
    ring
  rw [hf_eq]
  linarith [show q * (16 * (tropChar n f (α * (r + |c|)) + |f 0| / 2)) =
      32 * |c| / ((α - 1) * (r + |c|)) * (tropChar n f (α * (r + |c|)) + |f 0| / 2) by
    rw [← mul_assoc, hq16]]

/-- **Lemma 4.5** (, Eq. ): pointwise shift-difference bound for
any well-defined `n`-th tropical meromorphic function. -/
theorem tropShift_sub_abs_le {n : ℕ} {f : ℝ → ℝ} (hf : IsWellDefinedTropical n f)
    {α c δ r : ℝ} (hα : 1 < α) (hc : c ≠ 0) (hδ : δ = 1 ∨ δ = -1)
    (hr : max (2 * |c|) ((3 - α) / (α - 1) * |c|) < r) :
    |f (δ * r + c) - f (δ * r)| ≤
      32 * |c| / ((α - 1) * (r + |c|)) * (tropChar n f (α * (r + |c|)) + |f 0| / 2) := by
  rcases hδ with rfl | rfl
  · simpa only [one_mul] using tropShift_sub_abs_le_pos hf hα hc hr
  · let g : ℝ → ℝ := fun t ↦ f (-t)
    have hc_neg : -c ≠ 0 := neg_ne_zero.mpr hc
    have hr' : max (2 * |-c|) ((3 - α) / (α - 1) * |-c|) < r := by simpa only [abs_neg] using hr
    have hbd := tropShift_sub_abs_le_pos hf.comp_neg hα hc_neg hr'
    have harg1 : g (r + -c) - g r = f (-1 * r + c) - f (-1 * r) := by
      dsimp only [g]; ring_nf
    have harg2 : tropChar n g (α * (r + |-c|)) = tropChar n f (α * (r + |c|)) := by
      rw [abs_neg]; exact tropChar_neg_arg hf.1 (α * (r + |c|))
    have harg3 : |g 0| = |f 0| := by simp [g]
    rwa [harg1, harg2, harg3, abs_neg] at hbd

/-! ### 3. Lemma 4.6: Halburd–Korhonen–Tohge Hyper-Order Shift Lemma -/

/-- **Lemma 4.6** (, Eq. ): Halburd–Korhonen–Tohge shift lemma
for a non-decreasing non-negative function `T` on `[0, ∞)` of hyper-order `< 1`. -/
theorem halburdKorhonenTohge_shift_le {T : ℝ → ℝ} (hT_mono : MonotoneOn T (Set.Ici 0))
    (hT_nn : ∀ r ≥ 0, 0 ≤ T r) (hT_ord : MeasureTheory.logHyperOrder T < 1)
    {σ : ℝ} (hσpos : 0 < σ) (hσlt : ENNReal.ofReal σ < 1 - MeasureTheory.logHyperOrder T)
    {c : ℝ} (hc : 0 < c) :
    ∃ E : Set ℝ, MeasurableSet E ∧ MeasureTheory.HasFiniteLogMeasure E ∧
      ∀ ε > 0, ∀ᶠ r in Filter.atTop, r ∉ E → |T (r + c) - T r| ≤ ε * (T r / r ^ σ) := by
  have hne_top : MeasureTheory.logHyperOrder T ≠ ⊤ := hT_ord.ne_top
  let ρ₂ : ℝ := (MeasureTheory.logHyperOrder T).toReal
  have hρ₂_nn : 0 ≤ ρ₂ := ENNReal.toReal_nonneg
  have hρ₂_eq : ENNReal.ofReal ρ₂ = MeasureTheory.logHyperOrder T := ENNReal.ofReal_toReal hne_top
  have hρ₂_lt : ρ₂ < 1 := by
    rw [← ENNReal.ofReal_lt_ofReal_iff zero_lt_one, ENNReal.ofReal_one, hρ₂_eq]
    exact hT_ord
  have hσ_lt' : σ < 1 - ρ₂ := by
    rw [← ENNReal.ofReal_lt_ofReal_iff (sub_pos.mpr hρ₂_lt), ENNReal.ofReal_sub 1 hρ₂_nn,
      ENNReal.ofReal_one, hρ₂_eq]
    exact hσlt
  exact MeasureTheory.exists_hasFiniteLogMeasure_shift_sub_le hT_mono hT_nn hρ₂_nn hρ₂_eq.ge
    hσpos hσ_lt' hc

private lemma isLittleO_of_eventually_notMem_abs_le {E : Set ℝ} {g T : ℝ → ℝ} {σ : ℝ}
    (hT_nn : ∀ r ≥ 0, 0 ≤ T r)
    (h : ∀ ε > 0, ∀ᶠ r in Filter.atTop, r ∉ E → |g r| ≤ ε * (T r / r ^ σ)) :
    g =o[Filter.atTop ⊓ Filter.principal Eᶜ] (fun r ↦ T r / r ^ σ) := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  rw [Filter.eventually_inf_principal]
  filter_upwards [h ε hε, Filter.eventually_gt_atTop (0 : ℝ)] with r hr hr0 hnot
  have hdiv : 0 ≤ T r / r ^ σ := div_nonneg (hT_nn r hr0.le) (Real.rpow_pos_of_pos hr0 σ).le
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hdiv]
  exact hr hnot

/-- Asymptotic `IsLittleO` form of Lemma 4.6. -/
theorem halburdKorhonenTohge_shift_isLittleO {T : ℝ → ℝ} (hT_mono : MonotoneOn T (Set.Ici 0))
    (hT_nn : ∀ r ≥ 0, 0 ≤ T r) (hT_ord : MeasureTheory.logHyperOrder T < 1)
    {σ : ℝ} (hσpos : 0 < σ) (hσlt : ENNReal.ofReal σ < 1 - MeasureTheory.logHyperOrder T)
    {c : ℝ} (hc : 0 < c) :
    ∃ E : Set ℝ, MeasurableSet E ∧ MeasureTheory.HasFiniteLogMeasure E ∧
      (fun r ↦ T (r + c) - T r) =o[Filter.atTop ⊓ Filter.principal Eᶜ]
        (fun r ↦ T r / r ^ σ) := by
  obtain ⟨E, hE_meas, hE_fin, hE_ev⟩ :=
    halburdKorhonenTohge_shift_le hT_mono hT_nn hT_ord hσpos hσlt hc
  exact ⟨E, hE_meas, hE_fin, isLittleO_of_eventually_notMem_abs_le hT_nn hE_ev⟩

/-! ### 4. Theorem 4.7 and Corollary 4.8: Logarithmic Derivative Estimate and Lemma -/

/-- **Theorem 4.7** (, Eq. ): pointwise $n$-th tropical
logarithmic derivative estimate outside a measurable set of finite logarithmic measure. -/
theorem pointwise_tropLogDeriv_estimate {n : ℕ} {f : ℝ → ℝ} (hf : IsWellDefinedTropical n f)
    {c : ℝ} (hc : c ≠ 0) (hord : tropHyperOrder n f < 1) {σ : ℝ} (hσpos : 0 < σ)
    (hσlt : ENNReal.ofReal σ < 1 - tropHyperOrder n f) {δ : ℝ} (hδ : δ = 1 ∨ δ = -1) :
    ∃ E : Set ℝ, MeasurableSet E ∧ MeasureTheory.HasFiniteLogMeasure E ∧
      ∀ ε > 0, ∀ᶠ r in Filter.atTop, r ∉ E →
        |f (δ * r + c) - f (δ * r)| ≤ ε * (tropChar n f r / r ^ σ) := by
  by_cases hconst : ∃ C : ℝ, ∀ x : ℝ, f x = C
  · rcases hconst with ⟨C, hC⟩
    refine ⟨∅, MeasurableSet.empty, MeasureTheory.hasFiniteLogMeasure_empty, fun ε hε ↦ ?_⟩
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with r hr _
    rw [hC (δ * r + c), hC (δ * r), sub_self, abs_zero]
    exact mul_nonneg hε.le (div_nonneg (tropChar_nonneg hf.1 r)
      (Real.rpow_pos_of_pos hr σ).le)
  · let T : ℝ → ℝ := tropChar n f
    have hT_mono : MonotoneOn T (Set.Ici 0) := tropChar_mono_of_wellDefined hf
    have hT_nn : ∀ r ≥ 0, 0 ≤ T r := fun r _ ↦ tropChar_nonneg hf.1 r
    have hT_tend : Filter.Tendsto T Filter.atTop Filter.atTop :=
      tropChar_tendsto_atTop_of_not_const hf.1 hconst
    have hT_exp : ∀ᶠ r in Filter.atTop, Real.exp 1 ≤ T r :=
      tropChar_eventually_exp_one_le_of_not_const hf.1 hconst
    have hT_ord : MeasureTheory.logHyperOrder T < 1 := hord
    have hne_top : MeasureTheory.logHyperOrder T ≠ ⊤ := hT_ord.ne_top
    let ρ₂ : ℝ := (MeasureTheory.logHyperOrder T).toReal
    have hρ₂_nn : 0 ≤ ρ₂ := ENNReal.toReal_nonneg
    have hρ₂_eq : ENNReal.ofReal ρ₂ = MeasureTheory.logHyperOrder T :=
      ENNReal.ofReal_toReal hne_top
    have hρ₂_lt : ρ₂ < 1 := by
      rw [← ENNReal.ofReal_lt_ofReal_iff zero_lt_one, ENNReal.ofReal_one, hρ₂_eq]
      exact hT_ord
    have hσ_lt' : σ < 1 - ρ₂ := by
      rw [← ENNReal.ofReal_lt_ofReal_iff (sub_pos.mpr hρ₂_lt), ENNReal.ofReal_sub 1 hρ₂_nn,
        ENNReal.ofReal_one, hρ₂_eq]
      exact hσlt
    let Δ : ℝ := 1 - σ - ρ₂
    have hΔ_pos : 0 < Δ := by dsimp only [Δ]; linarith
    let ε₀ : ℝ := min (1 / 2) (Δ / 4)
    have hε₀_pos : 0 < ε₀ := lt_min (by norm_num) (by positivity)
    have hε₀_le1 : ε₀ ≤ 1 / 2 := min_le_left _ _
    have hε₀_leΔ : ε₀ ≤ Δ / 4 := min_le_right _ _
    let ρ' : ℝ := ρ₂ + ε₀
    have hρ'_gt : ρ₂ < ρ' := by dsimp only [ρ']; linarith
    have hρ'_pos : 0 < ρ' := hρ₂_nn.trans_lt hρ'_gt
    let γ : ℝ := ρ' * (1 + ε₀)
    have hγ_nn : 0 ≤ γ := by positivity
    have hγ_lt : γ + σ < 1 := by
      have h1 : 1 + ρ₂ + ε₀ < 5 / 2 := by linarith
      have h2 : ε₀ * (1 + ρ₂ + ε₀) ≤ ε₀ * (5 / 2) :=
        mul_le_mul_of_nonneg_left h1.le hε₀_pos.le
      have h3 : ε₀ * (5 / 2) ≤ (Δ / 4) * (5 / 2) :=
        mul_le_mul_of_nonneg_right hε₀_leΔ (by norm_num)
      have h4 : γ - ρ₂ = ε₀ * (1 + ρ₂ + ε₀) := by dsimp only [γ, ρ']; ring
      linarith
    let η : ℝ := 1 - (γ + σ)
    have hη_pos : 0 < η := by dsimp only [η]; linarith
    obtain ⟨E₁, hE₁_meas, hE₁_fin, hE₁_ev⟩ :=
      MeasureTheory.exists_hasFiniteLogMeasure_cherry_ye_eventually hT_mono hT_exp hε₀_pos
    obtain ⟨E₂, hE₂_meas, hE₂_fin, hE₂_ev⟩ :=
      MeasureTheory.exists_hasFiniteLogMeasure_shift_sub_le_of_lt_one hT_mono hT_nn hT_ord
        hσpos hσlt |c|
    let E₁' : Set ℝ := (fun r : ℝ ↦ r + |c|) ⁻¹' E₁
    let E : Set ℝ := E₁' ∪ E₂
    refine ⟨E, ((measurable_id.add_const |c|) hE₁_meas).union hE₂_meas,
      (hE₁_fin.preimage_add_const |c|).union hE₂_fin, fun ε hε ↦ ?_⟩
    let α : ℝ → ℝ := fun r ↦ 1 + (Real.log (T (r + |c|))) ^ (-(1 + ε₀))
    have hshift_atTop : Filter.Tendsto (fun r : ℝ ↦ r + |c|) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right Filter.atTop |c| Filter.tendsto_id
    have hcy_r : ∀ᶠ r in Filter.atTop, r ∉ E₁' →
        T (α r * (r + |c|)) ≤ Real.exp 1 * T (r + |c|) := by
      filter_upwards [hshift_atTop.eventually hE₁_ev] with r hr hnot
      have hr' := hr hnot
      rwa [mul_comm (r + |c|) (1 + (Real.log (T (r + |c|))) ^ (-(1 + ε₀)))] at hr'
    have hT_exp_shift : ∀ᶠ r in Filter.atTop, Real.exp 1 ≤ T (r + |c|) :=
      hshift_atTop.eventually hT_exp
    have hord_ev : ∀ᶠ u in Filter.atTop, Real.posLog (Real.posLog (T u)) ≤ ρ' * Real.log u :=
      (MeasureTheory.logHyperOrder_le_ofReal_iff hρ₂_nn).mp hρ₂_eq.ge ρ' hρ'_gt
    have hord_r : ∀ᶠ r in Filter.atTop,
        Real.posLog (Real.posLog (T (r + |c|))) ≤ ρ' * Real.log (r + |c|) :=
      hshift_atTop.eventually hord_ev
    have hf0_ev : ∀ᶠ r in Filter.atTop, |f 0| / 2 ≤ T r := hT_tend.eventually_ge_atTop (|f 0| / 2)
    have hη_tend : Filter.Tendsto (fun r : ℝ ↦ r ^ (-η)) Filter.atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop hη_pos
    let M : ℝ := 32 * |c| * 2 ^ γ * (2 * Real.exp 1 + 1)
    have hM_pos : 0 < M := by
      have hc_pos : 0 < |c| := abs_pos.mpr hc
      positivity
    have hr_η_eps : ∀ᶠ r in Filter.atTop, M * r ^ (-η) ≤ ε :=
      ((hη_tend.const_mul M).eventually (Iic_mem_nhds (by simpa [mul_zero] using hε))).mono
        fun _ h ↦ h
    let M₂ : ℝ := 2 * |c| * 2 ^ γ
    have hγ1_pos : 0 < 1 - γ := by linarith
    have hr_α_cond : ∀ᶠ r in Filter.atTop, M₂ * r ^ (-(1 - γ)) < 1 :=
      ((tendsto_rpow_neg_atTop hγ1_pos).const_mul M₂).eventually
        (Iio_mem_nhds (by simp))
    filter_upwards [Filter.eventually_ge_atTop (max (max 1 (2 * |c| + 1)) |c|),
      hcy_r, hE₂_ev 1 zero_lt_one, hT_exp_shift, hord_r, hf0_ev, hr_η_eps, hr_α_cond] with
      r hr hr_cy hr_E₂ hr_exp hr_ord hr_f0 hr_eps hr_cond hrE
    have hr1 : 1 ≤ r := (le_max_left _ _).trans ((le_max_left _ _).trans hr)
    have hr2c : 2 * |c| < r := by
      linarith [le_max_right (1 : ℝ) (2 * |c| + 1), le_max_left (max (1 : ℝ) (2 * |c| + 1)) |c|]
    have hrc_abs : |c| ≤ r := (le_max_right _ _).trans hr
    have hr_pos : 0 < r := by linarith
    have hrc_pos : 0 < r + |c| := by linarith [abs_nonneg c]
    have hrc_ge1 : 1 ≤ r + |c| := by linarith [abs_nonneg c]
    have hrc_le_2r : r + |c| ≤ 2 * r := by linarith
    have hnot1 : r ∉ E₁' := fun h ↦ hrE (Or.inl h)
    have hnot2 : r ∉ E₂ := fun h ↦ hrE (Or.inr h)
    have hlogT_ge1 : 1 ≤ Real.log (T (r + |c|)) := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hr_exp
    have hlogT_pos : 0 < Real.log (T (r + |c|)) := by linarith
    have hpow_pos : 0 < (Real.log (T (r + |c|))) ^ (-(1 + ε₀)) :=
      Real.rpow_pos_of_pos hlogT_pos _
    have hpow_le1 : (Real.log (T (r + |c|))) ^ (-(1 + ε₀)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hlogT_ge1 (by linarith)
    have hα_gt1 : 1 < α r := by dsimp only [α]; linarith
    have hα_le2 : α r ≤ 2 := by dsimp only [α]; linarith
    have hlogT_rpow : Real.log (T (r + |c|)) ≤ (r + |c|) ^ ρ' := by
      have h1 : Real.log (T (r + |c|)) ≤ Real.posLog (T (r + |c|)) := le_max_right 0 _
      have h2 : Real.posLog (T (r + |c|)) ≤
          Real.exp (Real.posLog (Real.posLog (T (r + |c|)))) := by
        rcases le_or_gt (Real.posLog (T (r + |c|))) 1 with hx | hx
        · exact hx.trans (Real.one_le_exp Real.posLog_nonneg)
        · have hpos_ge1 : (1 : ℝ) ≤ |Real.posLog (T (r + |c|))| := by
            rw [abs_of_pos (by linarith)]; exact hx.le
          rw [Real.posLog_eq_log hpos_ge1, Real.exp_log (by linarith)]
      have h3 : Real.exp (Real.posLog (Real.posLog (T (r + |c|)))) ≤ (r + |c|) ^ ρ' := by
        calc Real.exp (Real.posLog (Real.posLog (T (r + |c|))))
            ≤ Real.exp (ρ' * Real.log (r + |c|)) := Real.exp_le_exp.mpr hr_ord
          _ = Real.exp (Real.log (r + |c|) * ρ') := by rw [mul_comm]
          _ = (r + |c|) ^ ρ' := (Real.rpow_def_of_pos hrc_pos ρ').symm
      exact h1.trans (h2.trans h3)
    have hinv_α1 : 1 / (α r - 1) ≤ (r + |c|) ^ γ := by
      have hsub : α r - 1 = (Real.log (T (r + |c|))) ^ (-(1 + ε₀)) := by dsimp only [α]; ring
      rw [hsub, one_div, Real.rpow_neg hlogT_pos.le, inv_inv]
      calc (Real.log (T (r + |c|))) ^ (1 + ε₀)
          ≤ ((r + |c|) ^ ρ') ^ (1 + ε₀) :=
            Real.rpow_le_rpow hlogT_pos.le hlogT_rpow (by linarith)
        _ = (r + |c|) ^ γ := by rw [← Real.rpow_mul hrc_pos.le]
    have hinv_α2 : 1 / (α r - 1) ≤ 2 ^ γ * r ^ γ := by
      calc 1 / (α r - 1) ≤ (r + |c|) ^ γ := hinv_α1
        _ ≤ (2 * r) ^ γ := Real.rpow_le_rpow hrc_pos.le hrc_le_2r hγ_nn
        _ = 2 ^ γ * r ^ γ := Real.mul_rpow (by norm_num) hr_pos.le
    have h3α_lt : (3 - α r) / (α r - 1) * |c| < r := by
      have h3α_pos : 0 < 3 - α r := by linarith
      have h3α_le2 : 3 - α r ≤ 2 := by linarith
      have hc_nn : 0 ≤ |c| := abs_nonneg c
      have hdiv_le : (3 - α r) / (α r - 1) * |c| ≤ M₂ * r ^ γ := by
        calc (3 - α r) / (α r - 1) * |c|
            ≤ 2 * (1 / (α r - 1)) * |c| := by
              rw [div_eq_mul_one_div]; gcongr
          _ ≤ 2 * (2 ^ γ * r ^ γ) * |c| := by gcongr
          _ = M₂ * r ^ γ := by dsimp only [M₂]; ring
      have hM₂_lt : M₂ * r ^ γ < r := by
        have hr_eq : r ^ γ = r * r ^ (-(1 - γ)) := by
          calc r ^ γ = r ^ (1 + -(1 - γ)) := by congr 1; ring
            _ = r ^ (1 : ℝ) * r ^ (-(1 - γ)) := Real.rpow_add hr_pos 1 _
            _ = r * r ^ (-(1 - γ)) := by rw [Real.rpow_one]
        rw [hr_eq, ← mul_assoc, mul_comm M₂ r, mul_assoc]
        calc r * (M₂ * r ^ (-(1 - γ))) < r * 1 :=
              mul_lt_mul_of_pos_left hr_cond hr_pos
          _ = r := mul_one r
      exact hdiv_le.trans_lt hM₂_lt
    have hlemma45 := tropShift_sub_abs_le hf hα_gt1 hc hδ (max_lt hr2c h3α_lt)
    have hT_shift_le : T (r + |c|) ≤ 2 * T r := by
      have hE₂' := hr_E₂ hnot2
      have hmono_rc : T r ≤ T (r + |c|) :=
        hT_mono hr_pos.le hrc_pos.le (by linarith [abs_nonneg c])
      rw [abs_of_nonneg (sub_nonneg.mpr hmono_rc), one_mul] at hE₂'
      have hrσ_ge1 : 1 ≤ r ^ σ := Real.one_le_rpow hr1 hσpos.le
      have hdiv_le : T r / r ^ σ ≤ T r := div_le_self (hT_nn r hr_pos.le) hrσ_ge1
      linarith
    have hT_α_le : T (α r * (r + |c|)) + |f 0| / 2 ≤ (2 * Real.exp 1 + 1) * T r := by
      have h1 := hr_cy hnot1
      nlinarith [Real.exp_pos 1]
    have hcoef_le : 32 * |c| / ((α r - 1) * (r + |c|)) ≤ 32 * |c| * 2 ^ γ * r ^ (γ - 1) := by
      have hsub1 : (α r - 1) * (r + |c|) > 0 := mul_pos (sub_pos.mpr hα_gt1) hrc_pos
      have hrew : 32 * |c| / ((α r - 1) * (r + |c|)) =
          32 * |c| * (1 / (α r - 1)) * (1 / (r + |c|)) := by
        simp only [div_eq_mul_inv, mul_inv]; ring
      have hrc_inv : 1 / (r + |c|) ≤ r ^ (-1 : ℝ) := by
        rw [one_div, Real.rpow_neg_one]
        exact inv_anti₀ hr_pos (by linarith [abs_nonneg c])
      have hpow_eq : r ^ γ * r ^ (-1 : ℝ) = r ^ (γ - 1) := by
        rw [← Real.rpow_add hr_pos]; rfl
      calc 32 * |c| / ((α r - 1) * (r + |c|))
          = 32 * |c| * (1 / (α r - 1)) * (1 / (r + |c|)) := hrew
        _ ≤ 32 * |c| * (2 ^ γ * r ^ γ) * r ^ (-1 : ℝ) := by gcongr
        _ = 32 * |c| * 2 ^ γ * (r ^ γ * r ^ (-1 : ℝ)) := by ring
        _ = 32 * |c| * 2 ^ γ * r ^ (γ - 1) := by rw [hpow_eq]
    have hT_pos_nn : 0 ≤ T (α r * (r + |c|)) + |f 0| / 2 :=
      add_nonneg (hT_nn _ (by positivity)) (by positivity)
    have hcoef_nn : 0 ≤ 32 * |c| / ((α r - 1) * (r + |c|)) := by
      have hα1' : 0 < α r - 1 := sub_pos.mpr hα_gt1
      positivity
    have hr_split : r ^ (γ - 1) = r ^ (-η) / r ^ σ := by
      rw [← Real.rpow_sub hr_pos]; congr 1; dsimp only [η]; ring
    calc |f (δ * r + c) - f (δ * r)|
        ≤ 32 * |c| / ((α r - 1) * (r + |c|)) * (T (α r * (r + |c|)) + |f 0| / 2) := hlemma45
      _ ≤ (32 * |c| * 2 ^ γ * r ^ (γ - 1)) * ((2 * Real.exp 1 + 1) * T r) :=
          mul_le_mul hcoef_le hT_α_le hT_pos_nn (by positivity)
      _ = (M * r ^ (-η)) * (T r / r ^ σ) := by
          rw [hr_split]; dsimp only [M]; ring
      _ ≤ ε * (T r / r ^ σ) :=
          mul_le_mul_of_nonneg_right hr_eps
            (div_nonneg (hT_nn r hr_pos.le) (Real.rpow_pos_of_pos hr_pos σ).le)

/-- Asymptotic `IsLittleO` form of Theorem 4.7 (, Eq. ). -/
theorem pointwise_tropLogDeriv_isLittleO {n : ℕ} {f : ℝ → ℝ} (hf : IsWellDefinedTropical n f)
    {c : ℝ} (hc : c ≠ 0) (hord : tropHyperOrder n f < 1) {σ : ℝ} (hσpos : 0 < σ)
    (hσlt : ENNReal.ofReal σ < 1 - tropHyperOrder n f) {δ : ℝ} (hδ : δ = 1 ∨ δ = -1) :
    ∃ E : Set ℝ, MeasurableSet E ∧ MeasureTheory.HasFiniteLogMeasure E ∧
      (fun r ↦ f (δ * r + c) - f (δ * r)) =o[Filter.atTop ⊓ Filter.principal Eᶜ]
        (fun r ↦ tropChar n f r / r ^ σ) := by
  obtain ⟨E, hE_meas, hE_fin, hE_ev⟩ :=
    pointwise_tropLogDeriv_estimate hf hc hord hσpos hσlt hδ
  exact ⟨E, hE_meas, hE_fin,
    isLittleO_of_eventually_notMem_abs_le (fun r _ ↦ tropChar_nonneg hf.1 r) hE_ev⟩

/-- **Corollary 4.8**: $n$-th tropical logarithmic derivative lemma,
`m(r, tropShift f c ⊘ f) ≤ ε * (T(r, f) / r ^ σ)` eventually outside a measurable set of
finite logarithmic measure. -/
theorem tropLogDeriv_lemma {n : ℕ} {f : ℝ → ℝ} (hf : IsWellDefinedTropical n f)
    {c : ℝ} (hc : c ≠ 0) (hord : tropHyperOrder n f < 1) {σ : ℝ} (hσpos : 0 < σ)
    (hσlt : ENNReal.ofReal σ < 1 - tropHyperOrder n f) :
    ∃ E : Set ℝ, MeasurableSet E ∧ MeasureTheory.HasFiniteLogMeasure E ∧
      ∀ ε > 0, ∀ᶠ r in Filter.atTop, r ∉ E →
        tropProximity (tropDiv (tropShift f c) f) r ≤ ε * (tropChar n f r / r ^ σ) := by
  obtain ⟨E₁, hE₁_meas, hE₁_fin, hE₁_ev⟩ :=
    pointwise_tropLogDeriv_estimate hf hc hord hσpos hσlt (Or.inl rfl)
  obtain ⟨E₂, hE₂_meas, hE₂_fin, hE₂_ev⟩ :=
    pointwise_tropLogDeriv_estimate hf hc hord hσpos hσlt (Or.inr rfl)
  refine ⟨E₁ ∪ E₂, hE₁_meas.union hE₂_meas, hE₁_fin.union hE₂_fin, fun ε hε ↦ ?_⟩
  filter_upwards [hE₁_ev ε hε, hE₂_ev ε hε] with r hr1 hr2 hrE
  have hr1' : |f (r + c) - f r| ≤ ε * (tropChar n f r / r ^ σ) := by
    simpa only [one_mul] using hr1 fun h ↦ hrE (Or.inl h)
  have hr2' : |f (-r + c) - f (-r)| ≤ ε * (tropChar n f r / r ^ σ) := by
    simpa only [neg_one_mul] using hr2 fun h ↦ hrE (Or.inr h)
  have hprox : tropProximity (tropDiv (tropShift f c) f) r ≤
      (|f (r + c) - f r| + |f (-r + c) - f (-r)|) / 2 := by
    rw [tropProximity_def, tropDiv_apply, tropDiv_apply, tropShift_apply, tropShift_apply]
    have h1 : max (f (r + c) - f r) 0 ≤ |f (r + c) - f r| :=
      max_le (le_abs_self _) (abs_nonneg _)
    have h2 : max (f (-r + c) - f (-r)) 0 ≤ |f (-r + c) - f (-r)| :=
      max_le (le_abs_self _) (abs_nonneg _)
    linarith
  linarith

/-- Asymptotic `IsLittleO` form of Corollary 4.8. -/
theorem tropLogDeriv_isLittleO {n : ℕ} {f : ℝ → ℝ} (hf : IsWellDefinedTropical n f)
    {c : ℝ} (hc : c ≠ 0) (hord : tropHyperOrder n f < 1) {σ : ℝ} (hσpos : 0 < σ)
    (hσlt : ENNReal.ofReal σ < 1 - tropHyperOrder n f) :
    ∃ E : Set ℝ, MeasurableSet E ∧ MeasureTheory.HasFiniteLogMeasure E ∧
      tropProximity (tropDiv (tropShift f c) f) =o[Filter.atTop ⊓ Filter.principal Eᶜ]
        (fun r ↦ tropChar n f r / r ^ σ) := by
  obtain ⟨E, hE_meas, hE_fin, hE_ev⟩ := tropLogDeriv_lemma hf hc hord hσpos hσlt
  refine ⟨E, hE_meas, hE_fin, isLittleO_of_eventually_notMem_abs_le
    (fun r _ ↦ tropChar_nonneg hf.1 r) fun ε hε ↦ ?_⟩
  filter_upwards [hE_ev ε hε] with r hr hnot
  rw [abs_of_nonneg (tropProximity_nonneg _ r)]
  exact hr hnot

end Papers.arxiv_2602_03500
