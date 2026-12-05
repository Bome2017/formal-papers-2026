module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rong-Sheng Hu, Ze-Chun Hu, Zhen Huang,
   Mu-Xuan Li, "The infimum values of three probability functions for the Laplace distribution
   and the student's $t$ distribution", arXiv:2602.06758v1, https://arxiv.org/abs/2602.06758v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_06758.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2602_06758.StudentTKernel
import Papers.arxiv_2602_06758.StudentTTaylor

/-!
# Lemma 3.5: Critical Parameter $y = \sqrt{3}$ (`Hu-Hu-Huang-Li-2026-2-6.tex:609-612, 927-1243`)

Formalizes all seven steps of Lemma 3.5 (`\label{lemma5}`) of `arXiv:2602.06758v1`, proving that
for all $v \ge \bar{v}_0(\sqrt{3}) = 1318.4$, the comparison kernel satisfies $G(v, \sqrt{3}) > 1$
and hence $J_{v+2}(\sqrt{3}) < J_v(\sqrt{3})$.

## Main declarations

- `Papers.arxiv_2602_06758.lemma3_5_step1`: fourth-order Taylor remainder bound `< 5 / v ^ 4` for
  `studentTL v` when `100 ≤ v`.
- `Papers.arxiv_2602_06758.lemma3_5_step4`: expansion of `v * ∫_0^{L(v)} exp (-3m - 3m^2/2)`
  into `1 - 1 / v ^ 2` plus `O(1 / v ^ 3)` remainders (`< 80 / v ^ 3` and `< (5 + 87 / 2) / v ^ 3`).
- `Papers.arxiv_2602_06758.lemma3_5_step5`: expansion of `termA1 3 v` into `3 / v ^ 2` plus
  `O(1 / v ^ 3)` remainders (`< 128 / v ^ 3` and `< 18 / v ^ 3`).
- `Papers.arxiv_2602_06758.lemma3_5_step6`: lower bound on `termA2 3 v` for `v ≥ 198`:
  `-3 / (4 * v ^ 2) - (16 * (243 / 4) + 1775) / (2 * v ^ 3) < termA2 3 v`.
- `Papers.arxiv_2602_06758.lemma3_5`: **Lemma 3.5** (`\label{lemma5}`), proving
  `1 < studentTG v √3` and `studentTJ (v + 2) √3 < studentTJ v √3` for `vBarSqrtThree ≤ v`.

## Source correspondence

- Lemma 3.5 (`Hu-Hu-Huang-Li-2026-2-6.tex:609-612, 927-1243`, `\label{lemma5}`):
  - Step 1 (`931-942`): `lemma3_5_step1`.
  - Steps 2–3 (`946-1008`): instantiated via `lemma3_2` and `lemma3_3` at `y = √3`.
  - Step 4 (`1012-1102`): `lemma3_5_step4`.
  - Step 5 (`1118-1157`): `lemma3_5_step5`.
  - Step 6 (`1160-1219`): `lemma3_5_step6`.
  - Step 7 (`1221-1243`): `lemma3_5`.
-/

public section

noncomputable section

open MeasureTheory Real Set

namespace Papers.arxiv_2602_06758

private lemma vTwo_sqrt_three_le_hundred : vTwo √3 ≤ 100 := by
  have hsq : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h4 : (√3 : ℝ) ^ 4 = 9 := by
    calc (√3 : ℝ) ^ 4 = ((√3 : ℝ) ^ 2) ^ 2 := by ring
      _ = 9 := by rw [hsq]; norm_num
  have h6 : (√3 : ℝ) ^ 6 = 27 := by
    calc (√3 : ℝ) ^ 6 = ((√3 : ℝ) ^ 2) ^ 3 := by ring
      _ = 27 := by rw [hsq]; norm_num
  have hv1 : vOne √3 = 100 := by
    rw [vOne_def, hsq]
    norm_num
  have hc1 : cOne √3 = 243 / 4 := by
    rw [cOne_def, h6, h4]
    norm_num
  have hs : √(2 * (243 / 4 : ℝ)) ≤ 100 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  rw [vTwo_def, hv1, hc1, h4]
  exact max_le le_rfl (max_le (by norm_num) hs)

private lemma vThree_sqrt_three_le_hundred : vThree √3 ≤ 100 := by
  have hsq : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h4 : (√3 : ℝ) ^ 4 = 9 := by
    calc (√3 : ℝ) ^ 4 = ((√3 : ℝ) ^ 2) ^ 2 := by ring
      _ = 9 := by rw [hsq]; norm_num
  have hs_pos : 0 ≤ √3 := Real.sqrt_nonneg 3
  have hterm1 : 2 + 2 * (√3 : ℝ) ^ 2 / (1 + 2 * √3) ≤ 100 := by
    rw [hsq]
    have hden : (1 : ℝ) ≤ 1 + 2 * √3 := by linarith
    have hdiv : 2 * (3 : ℝ) / (1 + 2 * √3) ≤ 6 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    linarith
  have hterm2 : 2 + 2 * (√3 : ℝ) ^ 4 / (1 + 2 * (√3 : ℝ) ^ 2) ≤ 100 := by
    rw [h4, hsq]
    norm_num
  rw [vThree_def]
  exact max_le vTwo_sqrt_three_le_hundred (max_le hterm1 hterm2)

private lemma studentTL_lt_11_div_10_mul_v_s3 {v : ℝ} (hv : 100 ≤ v) :
    studentTL v < 11 / (10 * v) := by
  have hv0 : 0 < v := by linarith
  obtain ⟨hL, hr0⟩ := lemma3_1 (vZeroConst_def ▸ hv : vZeroConst ≤ v)
  have hlt : remainderR0 v < 3 / v ^ 3 := by
    rw [cZero_def] at hr0
    exact (abs_lt.mp hr0).2
  have h1 : 3 / (2 * v ^ 2) ≤ 3 / (200 * v) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h2 : 3 / v ^ 3 ≤ 3 / (10000 * v) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hsum : 1 / v + 3 / (200 * v) + 3 / (10000 * v) < 11 / (10 * v) := by
    rw [show 1 / v + 3 / (200 * v) + 3 / (10000 * v) = (10153 / 10000) / v by ring,
      show 11 / (10 * v) = (11 / 10) / v by ring]
    exact div_lt_div_of_pos_right (by norm_num) hv0
  linarith

private lemma three_mul_studentTL_le_one {v : ℝ} (hv : 100 ≤ v) :
    3 * studentTL v ≤ 1 := by
  have h := (studentTL_mul_le_one (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3))
    (vThree_sqrt_three_le_hundred.trans hv)).2
  rwa [Real.sq_sqrt (by norm_num)] at h

private lemma integral_mono_abs_s3 {L : ℝ} (hL : 0 ≤ L) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hbd : ∀ m ∈ Icc (0 : ℝ) L, |f m| ≤ g m) :
    |∫ m in (0 : ℝ)..L, f m| ≤ ∫ m in (0 : ℝ)..L, g m := by
  have hfi : IntervalIntegrable f volume 0 L := hf.intervalIntegrable 0 L
  have hgi : IntervalIntegrable g volume 0 L := hg.intervalIntegrable 0 L
  refine abs_le.mpr ⟨?_, ?_⟩
  · have hneg : ∫ m in (0 : ℝ)..L, (-g m) ≤ ∫ m in (0 : ℝ)..L, f m :=
      intervalIntegral.integral_mono_on hL hgi.neg hfi fun m hm ↦ (abs_le.mp (hbd m hm)).1
    rw [intervalIntegral.integral_neg] at hneg
    linarith
  · exact intervalIntegral.integral_mono_on hL hfi hgi fun m hm ↦ (abs_le.mp (hbd m hm)).2

private lemma integral_pow_s3 (k : ℕ) (L : ℝ) :
    ∫ m in (0 : ℝ)..L, m ^ k = L ^ (k + 1) / (k + 1 : ℝ) := by
  have hF : ∀ m ∈ uIcc (0 : ℝ) L,
      HasDerivAt (fun t : ℝ ↦ t ^ (k + 1) / (k + 1 : ℝ)) (m ^ k) m := fun m _ ↦ by
    have h := (hasDerivAt_pow (k + 1) m).div_const (k + 1 : ℝ)
    refine h.congr_deriv ?_
    have hk : (k : ℝ) + 1 ≠ 0 := by positivity
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    field_simp [hk]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    ((continuous_pow k).intervalIntegrable 0 L), zero_pow (Nat.succ_ne_zero k), zero_div, sub_zero]

private lemma continuous_studentTKer_three {v : ℝ} (hv : 0 < v) :
    Continuous (studentTKer 3 v) := by
  have heq : studentTKer 3 v = fun x ↦ ((v + 3) / (v + 3 * x ^ 2)) ^ ((v + 1) / 2) :=
    funext (studentTKer_def 3 v)
  rw [heq]
  have hden : ∀ x : ℝ, v + 3 * x ^ 2 ≠ 0 := fun x ↦ by positivity
  have hq : Continuous fun x : ℝ ↦ (v + 3) / (v + 3 * x ^ 2) :=
    Continuous.div continuous_const
      (continuous_const.add (continuous_const.mul (continuous_pow 2))) hden
  exact hq.rpow continuous_const fun x ↦ Or.inl (by positivity)

private lemma continuous_termE0_three : Continuous (fun m : ℝ ↦ termE0 3 (1 + m)) := by
  have heq : (fun m : ℝ ↦ termE0 3 (1 + m)) = fun m : ℝ ↦ 3 / 2 * (1 - (1 + m) ^ 2) :=
    funext fun m ↦ termE0_def 3 (1 + m)
  rw [heq]
  fun_prop

private lemma continuous_termE1_three : Continuous (fun m : ℝ ↦ termE1 3 (1 + m)) := by
  have heq : (fun m : ℝ ↦ termE1 3 (1 + m)) =
      fun m : ℝ ↦ 3 ^ 2 / 4 * ((1 + m) ^ 4 - 1) - 3 / 2 * ((1 + m) ^ 2 - 1) :=
    funext fun m ↦ termE1_def 3 (1 + m)
  rw [heq]
  fun_prop

private lemma continuous_remainderR1_three {v : ℝ} (hv : 0 < v) :
    Continuous (fun m : ℝ ↦ remainderR1 3 v (1 + m)) := by
  have heq : (fun m : ℝ ↦ remainderR1 3 v (1 + m)) =
      fun m : ℝ ↦ v ^ 2 * (Real.log (studentTKer 3 v (1 + m)) -
        termE0 3 (1 + m) - termE1 3 (1 + m) / v) :=
    funext fun m ↦ remainderR1_def 3 v (1 + m)
  rw [heq]
  have hlog : Continuous (fun m : ℝ ↦ Real.log (studentTKer 3 v (1 + m))) := by
    refine Continuous.log ((continuous_studentTKer_three hv).comp
      (continuous_const.add continuous_id)) fun m ↦ ?_
    rw [studentTKer_def]
    exact (Real.rpow_pos_of_pos (by positivity) _).ne'
  exact continuous_const.mul ((hlog.sub continuous_termE0_three).sub
    (continuous_termE1_three.div_const v))

private lemma continuous_remainderR2_three {v : ℝ} (hv : 0 < v) :
    Continuous (fun m : ℝ ↦ remainderR2 3 v (1 + m)) := by
  have heq : (fun m : ℝ ↦ remainderR2 3 v (1 + m)) =
      fun m : ℝ ↦ v ^ 2 * (Real.exp (termE1 3 (1 + m) / v + remainderR1 3 v (1 + m) / v ^ 2) - 1 -
        termE1 3 (1 + m) / v) :=
    funext fun m ↦ remainderR2_def 3 v (1 + m)
  rw [heq]
  have hexp : Continuous
      (fun m : ℝ ↦ Real.exp (termE1 3 (1 + m) / v + remainderR1 3 v (1 + m) / v ^ 2)) :=
    Real.continuous_exp.comp ((continuous_termE1_three.div_const v).add
      ((continuous_remainderR1_three hv).div_const (v ^ 2)))
  exact continuous_const.mul ((hexp.sub continuous_const).sub
    (continuous_termE1_three.div_const v))

/-- **Step 1 of Lemma 3.5** (`Hu-Hu-Huang-Li-2026-2-6.tex:931-942`):
for `100 ≤ v`, `|studentTL v - (1 / v + 3 / (2 * v ^ 2) + 5 / (2 * v ^ 3))| < 5 / v ^ 4`. -/
theorem lemma3_5_step1 {v : ℝ} (hv : 100 ≤ v) :
    |studentTL v - (1 / v + 3 / (2 * v ^ 2) + 5 / (2 * v ^ 3))| < 5 / v ^ 4 := by
  have hv0 : 0 < v := by linarith
  have hv2 : 0 < v - 2 := by linarith
  have hLphi : studentTL v = phi1 (1 / v) - 1 := by
    rw [studentTL_def, studentTU_def, phi1_def]
    congr 1
    have h12 : 1 - 2 * (1 / v) = (v - 2) / v := by
      field_simp [hv0.ne']
    have hpos : 0 < (v - 2) / v := div_pos hv2 hv0
    rw [h12, Real.rpow_neg hpos.le, ← Real.inv_rpow hpos.le, inv_div, ← Real.sqrt_eq_rpow]
  have ht0 : 0 < 1 / v := one_div_pos.mpr hv0
  have ht1 : 1 / v < 1 / 2 := by
    rw [div_lt_div_iff₀ hv0 (by norm_num)]
    linarith
  obtain ⟨ξ₁, hξ₁, hphi⟩ := phi1_taylor_three ht0 ht1
  have hdiff : studentTL v - (1 / v + 3 / (2 * v ^ 2) + 5 / (2 * v ^ 3)) =
      105 * (1 - 2 * ξ₁) ^ (-(9 / 2 : ℝ)) / 24 / v ^ 4 := by
    rw [hLphi, hphi]
    ring
  have h12ξ : 49 / 50 ≤ 1 - 2 * ξ₁ := by
    have hξ_lt : ξ₁ < 1 / 100 :=
      hξ₁.2.trans_le ((div_le_div_iff₀ hv0 (by norm_num)).mpr (by linarith))
    linarith
  have h12ξ_pos : 0 < 1 - 2 * ξ₁ := by linarith
  have hrpow_le : (1 - 2 * ξ₁) ^ (-(9 / 2 : ℝ)) ≤ (50 / 49 : ℝ) ^ (9 / 2 : ℝ) := by
    rw [Real.rpow_neg h12ξ_pos.le, ← Real.inv_rpow h12ξ_pos.le]
    refine Real.rpow_le_rpow (inv_nonneg.mpr h12ξ_pos.le) ?_ (by norm_num)
    rw [inv_le_iff_one_le_mul₀ h12ξ_pos]
    linarith
  have hnum_lt : 105 * (50 / 49 : ℝ) ^ (9 / 2 : ℝ) / 24 < 5 := by
    have hpow2 : (((50 / 49 : ℝ) ^ (9 / 2 : ℝ)) ^ 2) = (50 / 49 : ℝ) ^ 9 := by
      rw [← Real.rpow_natCast ((50 / 49 : ℝ) ^ (9 / 2 : ℝ)) 2,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 50 / 49),
        show (9 / 2 : ℝ) * (2 : ℕ) = (9 : ℕ) by norm_num, Real.rpow_natCast]
    have hsq : (105 * (50 / 49 : ℝ) ^ (9 / 2 : ℝ) / 24) ^ 2 < 5 ^ 2 := by
      rw [div_pow, mul_pow, hpow2]
      norm_num
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq
  have hpos : 0 < 105 * (1 - 2 * ξ₁) ^ (-(9 / 2 : ℝ)) / 24 / v ^ 4 := by
    have hr := Real.rpow_pos_of_pos h12ξ_pos (-(9 / 2 : ℝ))
    positivity
  rw [hdiff, abs_of_pos hpos]
  refine (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hrpow_le (by norm_num)) (by norm_num)) (by positivity)).trans_lt ?_
  exact div_lt_div_of_pos_right hnum_lt (by positivity)

/-- **Step 4 of Lemma 3.5** (`Hu-Hu-Huang-Li-2026-2-6.tex:1012-1102`):
for `100 ≤ v`, `v * ∫ m in 0..(studentTL v), Real.exp (termE0 3 (1 + m))` differs from
`1 - 1 / v ^ 2` by less than `(80 + (5 + 87 / 2)) / v ^ 3`. -/
theorem lemma3_5_step4 {v : ℝ} (hv : 100 ≤ v) :
    1 - 1 / v ^ 2 - (80 + (5 + 87 / 2)) / v ^ 3 <
      v * ∫ m in (0 : ℝ)..(studentTL v), Real.exp (termE0 3 (1 + m)) := by
  have hv0 : 0 < v := by linarith
  have hLpos : 0 < studentTL v := studentTL_pos (by linarith)
  have h3L : 3 * studentTL v ≤ 1 := three_mul_studentTL_le_one hv
  have hsplit : ∀ m ∈ uIcc (0 : ℝ) (studentTL v),
      Real.exp (termE0 3 (1 + m)) =
        (1 - 3 * m + 3 * m ^ 2) +
          (Real.exp (-3 * m) * Real.exp (-3 * m ^ 2 / 2) - (1 - 3 * m + 3 * m ^ 2)) := by
    intro m _
    rw [termE0_def, ← Real.exp_add]
    ring_nf
  have hcp : Continuous (fun m : ℝ ↦ 1 - 3 * m + 3 * m ^ 2) := by fun_prop
  have hcr : Continuous
      (fun m : ℝ ↦ Real.exp (-3 * m) * Real.exp (-3 * m ^ 2 / 2) - (1 - 3 * m + 3 * m ^ 2)) := by
    fun_prop
  have hint_split : v * ∫ m in (0 : ℝ)..(studentTL v), Real.exp (termE0 3 (1 + m)) =
      v * (studentTL v - 3 / 2 * studentTL v ^ 2 + studentTL v ^ 3) +
        v * ∫ m in (0 : ℝ)..(studentTL v),
          (Real.exp (-3 * m) * Real.exp (-3 * m ^ 2 / 2) - (1 - 3 * m + 3 * m ^ 2)) := by
    rw [intervalIntegral.integral_congr hsplit,
      intervalIntegral.integral_add (hcp.intervalIntegrable 0 _) (hcr.intervalIntegrable 0 _),
      mul_add]
    congr 1
    have hpoly : ∫ m in (0 : ℝ)..(studentTL v), (1 - 3 * m + 3 * m ^ 2) =
        studentTL v - 3 / 2 * studentTL v ^ 2 + studentTL v ^ 3 := by
      have hF : ∀ m ∈ uIcc (0 : ℝ) (studentTL v),
          HasDerivAt (fun t : ℝ ↦ t - 3 / 2 * t ^ 2 + t ^ 3) (1 - 3 * m + 3 * m ^ 2) m :=
        fun m _ ↦ by
          have h1 := hasDerivAt_id m
          have h2 := (hasDerivAt_pow 2 m).const_mul (3 / 2 : ℝ)
          have h3 := hasDerivAt_pow 3 m
          refine ((h1.sub h2).add h3).congr_deriv ?_
          ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcp.intervalIntegrable 0 _)]
      ring
    rw [hpoly]
  have hr3_bd : |v * ∫ m in (0 : ℝ)..(studentTL v),
      (Real.exp (-3 * m) * Real.exp (-3 * m ^ 2 / 2) - (1 - 3 * m + 3 * m ^ 2))| < 80 / v ^ 3 := by
    have hbd : ∀ m ∈ Icc (0 : ℝ) (studentTL v),
        |Real.exp (-3 * m) * Real.exp (-3 * m ^ 2 / 2) - (1 - 3 * m + 3 * m ^ 2)| ≤
          20 * m ^ 3 := by
      intro m hm
      have hm0 : 0 ≤ m := hm.1
      have hm3 : 3 * m ≤ 1 := by linarith [hm.2]
      have hm1 : m ≤ 1 / 3 := by linarith
      obtain ⟨ξ₅, hξ₅, hexp5⟩ := exp_taylor_two (-3 * m)
      obtain ⟨ξ₆, hξ₆, hexp6⟩ := exp_taylor_one (-3 * m ^ 2 / 2)
      have hξ₅_le : ξ₅ ≤ 0 :=
        (mem_uIcc.mp hξ₅).elim (fun h ↦ h.2.trans (by linarith only [hm0])) (fun h ↦ h.2)
      have hξ₆_le : ξ₆ ≤ 0 :=
        (mem_uIcc.mp hξ₆).elim (fun h ↦ h.2.trans (by nlinarith only [sq_nonneg m])) (fun h ↦ h.2)
      have he5_pos : 0 < Real.exp ξ₅ := Real.exp_pos _
      have he5_le : Real.exp ξ₅ ≤ 1 := Real.exp_le_one_iff.mpr hξ₅_le
      have he6_pos : 0 < Real.exp ξ₆ := Real.exp_pos _
      have he6_le : Real.exp ξ₆ ≤ 1 := Real.exp_le_one_iff.mpr hξ₆_le
      have hexp : Real.exp (-3 * m) * Real.exp (-3 * m ^ 2 / 2) - (1 - 3 * m + 3 * m ^ 2) =
          9 / 2 * m ^ 3 +
            (1 - 3 * m) * (Real.exp ξ₆ / 2 * (-3 * m ^ 2 / 2) ^ 2) +
            9 / 2 * m ^ 2 * (-3 * m ^ 2 / 2 + Real.exp ξ₆ / 2 * (-3 * m ^ 2 / 2) ^ 2) +
            Real.exp ξ₅ / 6 * (-3 * m) ^ 3 *
              (1 - 3 * m ^ 2 / 2 + Real.exp ξ₆ / 2 * (-3 * m ^ 2 / 2) ^ 2) := by
        rw [hexp5, hexp6]
        ring
      have htri : |Real.exp (-3 * m) * Real.exp (-3 * m ^ 2 / 2) - (1 - 3 * m + 3 * m ^ 2)| ≤
          |9 / 2 * m ^ 3| +
            |(1 - 3 * m) * (Real.exp ξ₆ / 2 * (-3 * m ^ 2 / 2) ^ 2)| +
            |9 / 2 * m ^ 2 * (-3 * m ^ 2 / 2 + Real.exp ξ₆ / 2 * (-3 * m ^ 2 / 2) ^ 2)| +
            |Real.exp ξ₅ / 6 * (-3 * m) ^ 3 *
              (1 - 3 * m ^ 2 / 2 + Real.exp ξ₆ / 2 * (-3 * m ^ 2 / 2) ^ 2)| := by
        rw [hexp]
        exact (abs_add_le _ _).trans (add_le_add
          ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
      have ha1 : |9 / 2 * m ^ 3| ≤ 5 * m ^ 3 := by
        rw [abs_of_nonneg (by positivity)]
        nlinarith only [pow_nonneg hm0 3]
      have ha2 : |(1 - 3 * m) * (Real.exp ξ₆ / 2 * (-3 * m ^ 2 / 2) ^ 2)| ≤ 3 * m ^ 3 := by
        rw [abs_mul, abs_of_nonneg (by linarith only [hm3] : 0 ≤ 1 - 3 * m),
          abs_of_nonneg (by positivity : 0 ≤ Real.exp ξ₆ / 2 * (-3 * m ^ 2 / 2) ^ 2)]
        have h1 : 1 - 3 * m ≤ 1 := by linarith only [hm0]
        have h2 : Real.exp ξ₆ / 2 * (-3 * m ^ 2 / 2) ^ 2 = (Real.exp ξ₆ * 9 / 8 * m) * m ^ 3 := by
          ring
        have h3 : Real.exp ξ₆ * 9 / 8 * m ≤ 3 := by nlinarith only [he6_pos, he6_le, hm0, hm1]
        have h4 : (1 - 3 * m) * (Real.exp ξ₆ * 9 / 8 * m) ≤ 3 :=
          (mul_le_mul h1 h3 (by positivity) (by norm_num)).trans_eq (one_mul 3)
        rw [h2, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right h4 (pow_nonneg hm0 3)
      have hm2_le : m ^ 2 ≤ m / 3 := by
        have := mul_le_mul_of_nonneg_right hm1 hm0
        linarith only [this]
      have hm2_19 : m ^ 2 ≤ 1 / 9 := (pow_le_pow_left₀ hm0 hm1 2).trans_eq (by norm_num)
      have hm4_le : m ^ 4 ≤ m / 27 := by
        have := mul_le_mul hm2_19 hm2_le (sq_nonneg m) (by norm_num)
        linarith only [this, show m ^ 2 * m ^ 2 = m ^ 4 by ring]
      have ha3 :
          |9 / 2 * m ^ 2 * (-3 * m ^ 2 / 2 + Real.exp ξ₆ / 2 * (-3 * m ^ 2 / 2) ^ 2)| ≤
            3 * m ^ 3 := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 9 / 2 * m ^ 2)]
        have hmid : |-3 * m ^ 2 / 2 + Real.exp ξ₆ / 2 * (-3 * m ^ 2 / 2) ^ 2| ≤
            3 / 2 * m ^ 2 + 9 / 8 * m ^ 4 := by
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [show -3 * m ^ 2 / 2 = -(3 / 2 * m ^ 2) by ring, abs_neg,
              abs_of_nonneg (by positivity)]
          · rw [abs_of_nonneg (by positivity)]
            have heq : Real.exp ξ₆ / 2 * (-3 * m ^ 2 / 2) ^ 2 = Real.exp ξ₆ * (9 / 8 * m ^ 4) := by
              ring
            rw [heq]
            exact mul_le_of_le_one_left (by positivity) he6_le
        have hlin : 3 / 2 * m ^ 2 + 9 / 8 * m ^ 4 ≤ 2 / 3 * m := by
          have ha : 3 / 2 * m ^ 2 ≤ 1 / 2 * m := by
            have := mul_le_mul_of_nonneg_left hm2_le (by norm_num : (0 : ℝ) ≤ 3 / 2)
            linarith only [this, show 3 / 2 * (m / 3) = 1 / 2 * m by ring]
          have hb : 9 / 8 * m ^ 4 ≤ 1 / 24 * m := by
            have := mul_le_mul_of_nonneg_left hm4_le (by norm_num : (0 : ℝ) ≤ 9 / 8)
            linarith only [this, show 9 / 8 * (m / 27) = 1 / 24 * m by ring]
          have hc : 1 / 2 * m + 1 / 24 * m ≤ 2 / 3 * m := by
            rw [show 1 / 2 * m + 1 / 24 * m = (1 / 2 + 1 / 24 : ℝ) * m by ring]
            exact mul_le_mul_of_nonneg_right (by norm_num) hm0
          linarith only [ha, hb, hc]
        have hmul : 9 / 2 * m ^ 2 * |-3 * m ^ 2 / 2 + Real.exp ξ₆ / 2 * (-3 * m ^ 2 / 2) ^ 2| ≤
            9 / 2 * m ^ 2 * (2 / 3 * m) :=
          mul_le_mul_of_nonneg_left (hmid.trans hlin) (by positivity)
        linarith only [hmul, show 9 / 2 * m ^ 2 * (2 / 3 * m) = 3 * m ^ 3 by ring]
      have ha4 : |Real.exp ξ₅ / 6 * (-3 * m) ^ 3 *
            (1 - 3 * m ^ 2 / 2 + Real.exp ξ₆ / 2 * (-3 * m ^ 2 / 2) ^ 2)| ≤ 9 * m ^ 3 := by
        rw [abs_mul, abs_mul, abs_of_pos (div_pos he5_pos (by norm_num : (0 : ℝ) < 6)),
          show (-3 * m) ^ 3 = -(27 * m ^ 3) by ring, abs_neg, abs_of_nonneg (by positivity)]
        have hb1 : Real.exp ξ₅ / 6 * (27 * m ^ 3) ≤ 9 / 2 * m ^ 3 := by
          have hc : Real.exp ξ₅ / 6 * 27 ≤ 9 / 2 := by linarith only [he5_le]
          simpa [mul_assoc] using mul_le_mul_of_nonneg_right hc (pow_nonneg hm0 3)
        have hb2 : |1 - 3 * m ^ 2 / 2 + Real.exp ξ₆ / 2 * (-3 * m ^ 2 / 2) ^ 2| ≤ 2 := by
          have hlo : 0 ≤ 1 - 3 * m ^ 2 / 2 := by linarith only [hm2_19]
          have hm4_81 : m ^ 4 ≤ 1 / 81 := by
            have h := pow_le_pow_left₀ (sq_nonneg m) hm2_19 2
            linarith only [h, show (m ^ 2) ^ 2 = m ^ 4 by ring,
              show (1 / 9 : ℝ) ^ 2 = 1 / 81 by norm_num]
          have hhi : Real.exp ξ₆ / 2 * (-3 * m ^ 2 / 2) ^ 2 ≤ 1 := by
            have heq : Real.exp ξ₆ / 2 * (-3 * m ^ 2 / 2) ^ 2 = Real.exp ξ₆ * (9 / 8 * m ^ 4) := by
              ring
            have h98 : 9 / 8 * m ^ 4 ≤ 1 := by linarith only [hm4_81]
            rw [heq]
            exact (mul_le_of_le_one_left (by positivity) he6_le).trans h98
          rw [abs_of_nonneg (add_nonneg hlo (by positivity))]
          linarith only [hm2_19, hhi, sq_nonneg m]
        have hp' := mul_le_mul hb1 hb2 (abs_nonneg _) (by positivity)
        linarith only [hp']
      linarith only [htri, ha1, ha2, ha3, ha4]
    have hint := integral_mono_abs_s3 hLpos.le hcr (by fun_prop : Continuous fun m : ℝ ↦ 20 * m ^ 3)
      hbd
    rw [intervalIntegral.integral_const_mul, integral_pow_s3 3] at hint
    have hL_lt := studentTL_lt_11_div_10_mul_v_s3 hv
    have hpow4 : studentTL v ^ 4 < (11 / (10 * v)) ^ 4 :=
      pow_lt_pow_left₀ hL_lt hLpos.le (by norm_num : 4 ≠ 0)
    have hmul : v * |∫ m in (0 : ℝ)..(studentTL v),
        (Real.exp (-3 * m) * Real.exp (-3 * m ^ 2 / 2) - (1 - 3 * m + 3 * m ^ 2))| ≤
        5 * (v * studentTL v ^ 4) := by
      refine (mul_le_mul_of_nonneg_left hint hv0.le).trans_eq ?_
      ring
    have hnum : 5 * (v * (11 / (10 * v)) ^ 4) < 80 / v ^ 3 := by
      rw [div_pow, show 5 * (v * ((11 : ℝ) ^ 4 / (10 * v) ^ 4)) = 5 * 14641 / 10000 / v ^ 3 by
        field_simp [hv0.ne']; ring]
      exact div_lt_div_of_pos_right (by norm_num) (by positivity)
    rw [abs_mul, abs_of_pos hv0]
    exact hmul.trans_lt ((mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hpow4 hv0)
      (by norm_num : (0 : ℝ) < 5)).trans hnum)
  have hr4_bd : |v * (studentTL v - 3 / 2 * studentTL v ^ 2 + studentTL v ^ 3) - (1 - 1 / v ^ 2)| <
      (5 + 87 / 2) / v ^ 3 := by
    let p : ℝ := 1 / v + 3 / (2 * v ^ 2) + 5 / (2 * v ^ 3)
    let R : ℝ := studentTL v - p
    have hR : |R| < 5 / v ^ 4 := lemma3_5_step1 hv
    have hp_pos : 0 < p := by dsimp only [p]; positivity
    have hp_le : p ≤ 11 / (10 * v) := by
      dsimp only [p]
      have h1 : 3 / (2 * v ^ 2) ≤ 3 / (200 * v) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have := mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 2 * v)
        linarith only [this]
      have h2 : 5 / (2 * v ^ 3) ≤ 5 / (20000 * v) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hv2 : (10000 : ℝ) ≤ v ^ 2 := by nlinarith only [hv]
        have := mul_le_mul_of_nonneg_left hv2 (by positivity : 0 ≤ 2 * v)
        linarith only [this]
      have hsum : 1 / v + 3 / (200 * v) + 5 / (20000 * v) ≤ 11 / (10 * v) := by
        rw [show 1 / v + 3 / (200 * v) + 5 / (20000 * v) = (20305 / 20000) / v by ring,
          show 11 / (10 * v) = (11 / 10) / v by ring]
        exact div_le_div_of_nonneg_right (by norm_num) hv0.le
      linarith only [h1, h2, hsum]
    have hdecomp : v * (studentTL v - 3 / 2 * studentTL v ^ 2 + studentTL v ^ 3) - (1 - 1 / v ^ 2) =
        (v * (p - 3 / 2 * p ^ 2 + p ^ 3) - (1 - 1 / v ^ 2)) +
          R * v * (1 - 3 * p + 3 * p ^ 2) + (-3 / 2 + 3 * p) * v * R ^ 2 + v * R ^ 3 := by
      have hLR : studentTL v = p + R := by dsimp only [R]; ring
      rw [hLR]
      ring
    have hp_poly : v * (p - 3 / 2 * p ^ 2 + p ^ 3) - (1 - 1 / v ^ 2) =
        -51 / (8 * v ^ 3) + 3 / v ^ 4 + 33 / (2 * v ^ 5) + 285 / (8 * v ^ 6) +
          225 / (8 * v ^ 7) + 125 / (8 * v ^ 8) := by
      dsimp only [p]
      field_simp [hv0.ne']
      ring
    have hv_pow_ge : ∀ k : ℕ, (100 : ℝ) ^ k ≤ v ^ k := fun k ↦
      pow_le_pow_left₀ (by norm_num) hv k
    have hpoly_bd9 : |v * (p - 3 / 2 * p ^ 2 + p ^ 3) - (1 - 1 / v ^ 2)| ≤ 9 / v ^ 3 := by
      rw [hp_poly]
      have htri := abs_add_le (-51 / (8 * v ^ 3) + 3 / v ^ 4 + 33 / (2 * v ^ 5) +
        285 / (8 * v ^ 6) + 225 / (8 * v ^ 7)) (125 / (8 * v ^ 8))
      have hpos : 0 ≤ 3 / v ^ 4 + 33 / (2 * v ^ 5) + 285 / (8 * v ^ 6) + 225 / (8 * v ^ 7) := by
        positivity
      have h1 : |-51 / (8 * v ^ 3) + (3 / v ^ 4 + 33 / (2 * v ^ 5) + 285 / (8 * v ^ 6) +
          225 / (8 * v ^ 7))| ≤ 51 / (8 * v ^ 3) + (3 / v ^ 4 + 33 / (2 * v ^ 5) +
          285 / (8 * v ^ 6) + 225 / (8 * v ^ 7)) := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [show -51 / (8 * v ^ 3) = -(51 / (8 * v ^ 3)) by ring, abs_neg,
            abs_of_nonneg (by positivity)]
        · rw [abs_of_nonneg hpos]
      have htri_left :
          |-51 / (8 * v ^ 3) + 3 / v ^ 4 + 33 / (2 * v ^ 5) + 285 / (8 * v ^ 6) +
              225 / (8 * v ^ 7)| ≤
            51 / (8 * v ^ 3) + (3 / v ^ 4 + 33 / (2 * v ^ 5) +
              285 / (8 * v ^ 6) + 225 / (8 * v ^ 7)) := by
        rw [show -51 / (8 * v ^ 3) + 3 / v ^ 4 + 33 / (2 * v ^ 5) + 285 / (8 * v ^ 6) +
            225 / (8 * v ^ 7) = -51 / (8 * v ^ 3) + (3 / v ^ 4 + 33 / (2 * v ^ 5) +
              285 / (8 * v ^ 6) + 225 / (8 * v ^ 7)) by ring]
        exact h1
      have h125 : |125 / (8 * v ^ 8)| = 125 / (8 * v ^ 8) := abs_of_nonneg (by positivity)
      have hv4 : 3 / v ^ 4 ≤ 1 / (10 * v ^ 3) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity),
          show (3 : ℝ) * (10 * v ^ 3) = 30 * v ^ 3 by ring,
          show (1 : ℝ) * v ^ 4 = v * v ^ 3 by ring]
        exact mul_le_mul_of_nonneg_right (by linarith only [hv]) (by positivity)
      have hv5 : 33 / (2 * v ^ 5) ≤ 1 / (10 * v ^ 3) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity),
          show (33 : ℝ) * (10 * v ^ 3) = 330 * v ^ 3 by ring,
          show (1 : ℝ) * (2 * v ^ 5) = (2 * v ^ 2) * v ^ 3 by ring]
        exact mul_le_mul_of_nonneg_right
          (by linarith only [hv_pow_ge 2, show (100 : ℝ) ^ 2 = 10000 by norm_num]) (by positivity)
      have hv6 : 285 / (8 * v ^ 6) ≤ 1 / (10 * v ^ 3) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity),
          show (285 : ℝ) * (10 * v ^ 3) = 2850 * v ^ 3 by ring,
          show (1 : ℝ) * (8 * v ^ 6) = (8 * v ^ 3) * v ^ 3 by ring]
        exact mul_le_mul_of_nonneg_right
          (by linarith only [hv_pow_ge 3, show (100 : ℝ) ^ 3 = 1000000 by norm_num]) (by positivity)
      have hv7 : 225 / (8 * v ^ 7) ≤ 1 / (10 * v ^ 3) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity),
          show (225 : ℝ) * (10 * v ^ 3) = 2250 * v ^ 3 by ring,
          show (1 : ℝ) * (8 * v ^ 7) = (8 * v ^ 4) * v ^ 3 by ring]
        exact mul_le_mul_of_nonneg_right
          (by linarith only [hv_pow_ge 4, show (100 : ℝ) ^ 4 = 100000000 by norm_num])
          (by positivity)
      have hv8 : 125 / (8 * v ^ 8) ≤ 1 / (10 * v ^ 3) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity),
          show (125 : ℝ) * (10 * v ^ 3) = 1250 * v ^ 3 by ring,
          show (1 : ℝ) * (8 * v ^ 8) = (8 * v ^ 5) * v ^ 3 by ring]
        exact mul_le_mul_of_nonneg_right
          (by linarith only [hv_pow_ge 5, show (100 : ℝ) ^ 5 = 10000000000 by norm_num])
          (by positivity)
      have hsum : 51 / (8 * v ^ 3) + 5 * (1 / (10 * v ^ 3)) ≤ 9 / v ^ 3 := by
        rw [show 51 / (8 * v ^ 3) + 5 * (1 / (10 * v ^ 3)) = (55 / 8) / v ^ 3 by ring]
        exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
      linarith only [htri, htri_left, h125, hv4, hv5, hv6, hv7, hv8, hsum]
    have hR1_bd : |R * v * (1 - 3 * p + 3 * p ^ 2)| ≤ 6 / v ^ 3 := by
      have hp1 : p ≤ 1 / 50 := hp_le.trans (by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith only [hv])
      have hbr : |1 - 3 * p + 3 * p ^ 2| ≤ 6 / 5 := by
        have hp_sq : p ^ 2 ≤ 1 / 2500 := (pow_le_pow_left₀ hp_pos.le hp1 2).trans_eq (by norm_num)
        rw [abs_of_nonneg (by linarith only [hp1, sq_nonneg p])]
        linarith only [hp_pos, hp_sq]
      rw [abs_mul, abs_mul, abs_of_pos hv0]
      have hRv : |R| * v ≤ 5 / v ^ 3 := by
        have := mul_lt_mul_of_pos_right hR hv0
        refine this.le.trans_eq ?_
        field_simp [hv0.ne']
      have hprod := mul_le_mul hRv hbr (abs_nonneg _) (by positivity)
      linarith only [hprod, show 5 / v ^ 3 * (6 / 5 : ℝ) = 6 / v ^ 3 by ring]
    have hR2_bd : |(-3 / 2 + 3 * p) * v * R ^ 2| ≤ 1 / v ^ 3 := by
      have hp1 : p ≤ 1 / 50 := hp_le.trans (by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hv])
      have hbr : |-3 / 2 + 3 * p| ≤ 2 := by
        rw [abs_le]
        constructor <;> linarith only [hp_pos, hp1]
      have hRsq : R ^ 2 ≤ 25 / v ^ 8 := by
        rw [← sq_abs]
        exact (pow_le_pow_left₀ (abs_nonneg _) hR.le 2).trans_eq (by ring)
      have hvR2 : v * R ^ 2 ≤ 25 / v ^ 7 := by
        have := mul_le_mul_of_nonneg_left hRsq hv0.le
        refine this.trans_eq ?_
        field_simp [hv0.ne']
      have hv7 : 2 * (25 / v ^ 7) ≤ 1 / v ^ 3 := by
        rw [show 2 * (25 / v ^ 7) = 50 / v ^ 7 by ring,
          div_le_div_iff₀ (by positivity) (by positivity),
          show (1 : ℝ) * v ^ 7 = v ^ 4 * v ^ 3 by ring]
        exact mul_le_mul_of_nonneg_right
          (by linarith only [hv_pow_ge 4, show (100 : ℝ) ^ 4 = 100000000 by norm_num])
          (by positivity)
      rw [abs_mul, abs_mul, abs_of_pos hv0, abs_of_nonneg (sq_nonneg R), mul_assoc]
      exact (mul_le_mul hbr hvR2 (by positivity) (by norm_num)).trans hv7
    have hR3_bd : |v * R ^ 3| ≤ 1 / v ^ 3 := by
      have hR3 : |R| ^ 3 ≤ 125 / v ^ 12 :=
        (pow_le_pow_left₀ (abs_nonneg _) hR.le 3).trans_eq (by ring)
      rw [abs_mul, abs_of_pos hv0, abs_pow]
      have hv12 : v * (125 / v ^ 12) ≤ 1 / v ^ 3 := by
        rw [show v * (125 / v ^ 12) = 125 / v ^ 11 by field_simp [hv0.ne'],
          div_le_div_iff₀ (by positivity) (by positivity),
          show (1 : ℝ) * v ^ 11 = v ^ 8 * v ^ 3 by ring]
        exact mul_le_mul_of_nonneg_right
          (by linarith only [hv_pow_ge 8, show (100 : ℝ) ^ 8 = 10000000000000000 by norm_num])
          (by positivity)
      exact (mul_le_mul_of_nonneg_left hR3 hv0.le).trans hv12
    have htri : |v * (studentTL v - 3 / 2 * studentTL v ^ 2 + studentTL v ^ 3) - (1 - 1 / v ^ 2)| ≤
        |v * (p - 3 / 2 * p ^ 2 + p ^ 3) - (1 - 1 / v ^ 2)| +
          |R * v * (1 - 3 * p + 3 * p ^ 2)| + |(-3 / 2 + 3 * p) * v * R ^ 2| + |v * R ^ 3| := by
      rw [hdecomp]
      exact (abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
    have heq17 : 9 / v ^ 3 + 6 / v ^ 3 + 1 / v ^ 3 + 1 / v ^ 3 = 17 / v ^ 3 := by ring
    have h17 : 17 / v ^ 3 < (5 + 87 / 2) / v ^ 3 :=
      div_lt_div_of_pos_right (by norm_num) (by positivity)
    linarith only [htri, hpoly_bd9, hR1_bd, hR2_bd, hR3_bd, heq17, h17]
  have h1 := (abs_lt.mp hr3_bd).1
  have h2 := (abs_lt.mp hr4_bd).1
  have heq : 1 - 1 / v ^ 2 - (80 + (5 + 87 / 2)) / v ^ 3 =
      (1 - 1 / v ^ 2) - 80 / v ^ 3 - (5 + 87 / 2) / v ^ 3 := by ring
  linarith only [hint_split, h1, h2, heq]

/-- **Step 5 of Lemma 3.5** (`Hu-Hu-Huang-Li-2026-2-6.tex:1118-1157`):
for `100 ≤ v`, `3 / v ^ 2 - (128 + 18) / v ^ 3 < termA1 3 v`. -/
theorem lemma3_5_step5 {v : ℝ} (hv : 100 ≤ v) :
    3 / v ^ 2 - (128 + 18) / v ^ 3 < termA1 3 v := by
  have hv0 : 0 < v := by linarith
  have hLpos : 0 < studentTL v := studentTL_pos (by linarith)
  have h3L : 3 * studentTL v ≤ 1 := three_mul_studentTL_le_one hv
  have hA1_eq : termA1 3 v =
      ∫ m in (0 : ℝ)..(studentTL v), Real.exp (-3 * m) * Real.exp (-3 * m ^ 2 / 2) *
        termE1 3 (1 + m) := by
    rw [termA1_def]
    have hcon : ∫ m in (0 : ℝ)..(studentTL v),
          Real.exp (termE0 3 (1 + m)) * (termE1 3 (1 + m) / v) =
        v⁻¹ * ∫ m in (0 : ℝ)..(studentTL v),
          Real.exp (-3 * m) * Real.exp (-3 * m ^ 2 / 2) * termE1 3 (1 + m) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun m _ ↦ ?_
      rw [termE0_def, show (3 : ℝ) / 2 * (1 - (1 + m) ^ 2) = -3 * m + (-3 * m ^ 2 / 2) by ring,
        Real.exp_add]
      ring
    rw [hcon, ← mul_assoc, mul_inv_cancel₀ hv0.ne', one_mul]
  have hsplit : ∀ m ∈ uIcc (0 : ℝ) (studentTL v),
      Real.exp (-3 * m) * Real.exp (-3 * m ^ 2 / 2) * termE1 3 (1 + m) =
        6 * m + (Real.exp (-3 * m) * Real.exp (-3 * m ^ 2 / 2) * termE1 3 (1 + m) - 6 * m) := by
    intro m _
    ring
  have hc6 : Continuous (fun m : ℝ ↦ 6 * m) := by fun_prop
  have hcr' : Continuous
      (fun m : ℝ ↦ Real.exp (-3 * m) * Real.exp (-3 * m ^ 2 / 2) * termE1 3 (1 + m) - 6 * m) :=
    (((Real.continuous_exp.comp (by fun_prop)).mul
      (Real.continuous_exp.comp (by fun_prop))).mul continuous_termE1_three).sub hc6
  have hint_split : termA1 3 v =
      3 * studentTL v ^ 2 +
        ∫ m in (0 : ℝ)..(studentTL v),
          (Real.exp (-3 * m) * Real.exp (-3 * m ^ 2 / 2) * termE1 3 (1 + m) - 6 * m) := by
    rw [hA1_eq, intervalIntegral.integral_congr hsplit,
      intervalIntegral.integral_add (hc6.intervalIntegrable 0 _) (hcr'.intervalIntegrable 0 _)]
    congr 1
    rw [intervalIntegral.integral_const_mul, show (∫ m in (0 : ℝ)..(studentTL v), m) =
      ∫ m in (0 : ℝ)..(studentTL v), m ^ 1 by simp_rw [pow_one], integral_pow_s3 1]
    ring
  have hr5_bd : |∫ m in (0 : ℝ)..(studentTL v),
      (Real.exp (-3 * m) * Real.exp (-3 * m ^ 2 / 2) * termE1 3 (1 + m) - 6 * m)| <
        128 / v ^ 3 := by
    have hbd : ∀ m ∈ Icc (0 : ℝ) (studentTL v),
        |Real.exp (-3 * m) * Real.exp (-3 * m ^ 2 / 2) * termE1 3 (1 + m) - 6 * m| ≤
          48 * m ^ 2 := by
      intro m hm
      have hm0 : 0 ≤ m := hm.1
      have hm3 : 3 * m ≤ 1 := by linarith only [hm.2, h3L]
      have hm1 : m ≤ 1 / 3 := by linarith only [hm3]
      obtain ⟨ξ₇, hξ₇, hexp7⟩ := exp_taylor_zero (-3 * m)
      obtain ⟨ξ₈, hξ₈, hexp8⟩ := exp_taylor_zero (-3 * m ^ 2 / 2)
      have hξ₇_le : ξ₇ ≤ 0 :=
        (mem_uIcc.mp hξ₇).elim (fun h ↦ h.2.trans (by linarith only [hm0])) (fun h ↦ h.2)
      have hξ₈_le : ξ₈ ≤ 0 :=
        (mem_uIcc.mp hξ₈).elim (fun h ↦ h.2.trans (by nlinarith only [sq_nonneg m])) (fun h ↦ h.2)
      have he7_pos : 0 < Real.exp ξ₇ := Real.exp_pos _
      have he7_le : Real.exp ξ₇ ≤ 1 := Real.exp_le_one_iff.mpr hξ₇_le
      have he8_pos : 0 < Real.exp ξ₈ := Real.exp_pos _
      have he8_le : Real.exp ξ₈ ≤ 1 := Real.exp_le_one_iff.mpr hξ₈_le
      have hE1 : termE1 3 (1 + m) = 6 * m + (12 * m ^ 2 + 9 * m ^ 3 + 9 / 4 * m ^ 4) := by
        rw [termE1_def]
        ring
      have h1 : Real.exp (-3 * m) * Real.exp (-3 * m ^ 2 / 2) =
          1 + (-Real.exp ξ₇ * 3 * m - Real.exp ξ₈ * (3 * m ^ 2 / 2) +
            Real.exp ξ₇ * Real.exp ξ₈ * (9 / 2 * m ^ 3)) := by
        rw [hexp7, hexp8]
        ring
      have hprod : Real.exp (-3 * m) * Real.exp (-3 * m ^ 2 / 2) * termE1 3 (1 + m) - 6 * m =
          6 * m * (-Real.exp ξ₇ * 3 * m - Real.exp ξ₈ * (3 * m ^ 2 / 2) +
            Real.exp ξ₇ * Real.exp ξ₈ * (9 / 2 * m ^ 3)) +
          Real.exp (-3 * m) * Real.exp (-3 * m ^ 2 / 2) *
            (12 * m ^ 2 + 9 * m ^ 3 + 9 / 4 * m ^ 4) := by
        rw [hE1, mul_add]
        have hstep : Real.exp (-3 * m) * Real.exp (-3 * m ^ 2 / 2) * (6 * m) =
            (1 + (-Real.exp ξ₇ * 3 * m - Real.exp ξ₈ * (3 * m ^ 2 / 2) +
              Real.exp ξ₇ * Real.exp ξ₈ * (9 / 2 * m ^ 3))) * (6 * m) := by
          rw [h1]
        rw [hstep]
        ring
      have hm2_le : m ^ 2 ≤ m / 3 := by
        have := mul_le_mul_of_nonneg_right hm1 hm0
        linarith only [this]
      have hm2_19 : m ^ 2 ≤ 1 / 9 := (pow_le_pow_left₀ hm0 hm1 2).trans_eq (by norm_num)
      have ht1 : |6 * m * (-Real.exp ξ₇ * 3 * m - Real.exp ξ₈ * (3 * m ^ 2 / 2) +
            Real.exp ξ₇ * Real.exp ξ₈ * (9 / 2 * m ^ 3))| ≤ 30 * m ^ 2 := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 6 * m)]
        have hin : |-Real.exp ξ₇ * 3 * m - Real.exp ξ₈ * (3 * m ^ 2 / 2) +
            Real.exp ξ₇ * Real.exp ξ₈ * (9 / 2 * m ^ 3)| ≤ 5 * m := by
          have htri := (abs_add_le (-Real.exp ξ₇ * 3 * m - Real.exp ξ₈ * (3 * m ^ 2 / 2))
            (Real.exp ξ₇ * Real.exp ξ₈ * (9 / 2 * m ^ 3))).trans
            (add_le_add (abs_sub _ _) le_rfl)
          have ha : |-Real.exp ξ₇ * 3 * m| ≤ 3 * m := by
            rw [show -Real.exp ξ₇ * 3 * m = -(Real.exp ξ₇ * 3 * m) by ring, abs_neg,
              abs_of_nonneg (by positivity)]
            exact mul_le_mul_of_nonneg_right (by linarith only [he7_le]) hm0
          have hb : |Real.exp ξ₈ * (3 * m ^ 2 / 2)| ≤ 1 / 2 * m := by
            rw [abs_of_nonneg (by positivity)]
            have h1' : Real.exp ξ₈ * (3 * m ^ 2 / 2) ≤ 3 * m ^ 2 / 2 :=
              mul_le_of_le_one_left (by positivity) he8_le
            linarith only [h1', hm2_le]
          have hc : |Real.exp ξ₇ * Real.exp ξ₈ * (9 / 2 * m ^ 3)| ≤ 3 / 2 * m := by
            rw [abs_of_nonneg (by positivity)]
            have hm3' : m ^ 3 ≤ m / 9 := by
              have := mul_le_mul_of_nonneg_right hm2_19 hm0
              linarith only [this, show m ^ 2 * m = m ^ 3 by ring]
            have hee : Real.exp ξ₇ * Real.exp ξ₈ ≤ 1 := by nlinarith only [he7_le, he8_pos, he8_le]
            have h1' : Real.exp ξ₇ * Real.exp ξ₈ * (9 / 2 * m ^ 3) ≤ 9 / 2 * m ^ 3 :=
              mul_le_of_le_one_left (by positivity) hee
            have h2' : 9 / 2 * m ^ 3 ≤ 1 / 2 * m := by
              have := mul_le_mul_of_nonneg_left hm3' (by norm_num : (0 : ℝ) ≤ 9 / 2)
              linarith only [this, show 9 / 2 * (m / 9) = 1 / 2 * m by ring]
            have h3' : 1 / 2 * m ≤ 3 / 2 * m :=
              mul_le_mul_of_nonneg_right (by norm_num) hm0
            linarith only [h1', h2', h3']
          linarith only [htri, ha, hb, hc]
        have h6 := mul_le_mul_of_nonneg_left hin (by positivity : 0 ≤ 6 * m)
        linarith only [h6, show 6 * m * (5 * m) = 30 * m ^ 2 by ring]
      have ht2 : |Real.exp (-3 * m) * Real.exp (-3 * m ^ 2 / 2) *
            (12 * m ^ 2 + 9 * m ^ 3 + 9 / 4 * m ^ 4)| ≤ 18 * m ^ 2 := by
        rw [abs_of_nonneg (by positivity)]
        have he_le : Real.exp (-3 * m) * Real.exp (-3 * m ^ 2 / 2) ≤ 1 := by
          rw [← Real.exp_add, Real.exp_le_one_iff]
          nlinarith only [hm0, sq_nonneg m]
        have hm3' : m ^ 3 ≤ m ^ 2 / 3 := by
          have := mul_le_mul_of_nonneg_left hm1 (sq_nonneg m)
          linarith only [this, show m ^ 2 * m = m ^ 3 by ring]
        have hm4' : m ^ 4 ≤ m ^ 2 / 9 := by
          have := mul_le_mul_of_nonneg_left hm2_19 (sq_nonneg m)
          linarith only [this, show m ^ 2 * m ^ 2 = m ^ 4 by ring]
        have hpoly : 12 * m ^ 2 + 9 * m ^ 3 + 9 / 4 * m ^ 4 ≤ 18 * m ^ 2 := by
          have ha : 9 * m ^ 3 ≤ 3 * m ^ 2 := by
            have := mul_le_mul_of_nonneg_left hm3' (by norm_num : (0 : ℝ) ≤ 9)
            linarith only [this, show 9 * (m ^ 2 / 3) = 3 * m ^ 2 by ring]
          have hb : 9 / 4 * m ^ 4 ≤ 1 / 4 * m ^ 2 := by
            have := mul_le_mul_of_nonneg_left hm4' (by norm_num : (0 : ℝ) ≤ 9 / 4)
            linarith only [this, show 9 / 4 * (m ^ 2 / 9) = 1 / 4 * m ^ 2 by ring]
          have hc : 12 * m ^ 2 + 3 * m ^ 2 + 1 / 4 * m ^ 2 ≤ 18 * m ^ 2 := by
            rw [show 12 * m ^ 2 + 3 * m ^ 2 + 1 / 4 * m ^ 2 =
                (12 + 3 + 1 / 4 : ℝ) * m ^ 2 by ring]
            exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg m)
          linarith only [ha, hb, hc]
        exact (mul_le_of_le_one_left (by positivity) he_le).trans hpoly
      rw [hprod]
      exact (abs_add_le _ _).trans (by linarith only [ht1, ht2])
    have hint := integral_mono_abs_s3 hLpos.le hcr'
      (by fun_prop : Continuous fun m : ℝ ↦ 48 * m ^ 2) hbd
    rw [intervalIntegral.integral_const_mul, integral_pow_s3 2] at hint
    have hL_lt := studentTL_lt_11_div_10_mul_v_s3 hv
    have hpow3 : studentTL v ^ 3 < (11 / (10 * v)) ^ 3 :=
      pow_lt_pow_left₀ hL_lt hLpos.le (by norm_num : 3 ≠ 0)
    have hnum : 16 * (11 / (10 * v)) ^ 3 < 128 / v ^ 3 := by
      rw [div_pow, show 16 * ((11 : ℝ) ^ 3 / (10 * v) ^ 3) = (16 * 1331 / 1000) / v ^ 3 by ring]
      exact div_lt_div_of_pos_right (by norm_num) (by positivity)
    exact hint.trans_lt
      (by linarith only [hint, mul_lt_mul_of_pos_left hpow3 (by norm_num : (0 : ℝ) < 16), hnum,
        show (16 : ℝ) * studentTL v ^ 3 = 48 * (studentTL v ^ 3 / (↑2 + 1)) by norm_num; ring])
  have hr6_bd : |3 * studentTL v ^ 2 - 3 / v ^ 2| < 18 / v ^ 3 := by
    obtain ⟨hL, hr0⟩ := lemma3_1 (vZeroConst_def ▸ hv : vZeroConst ≤ v)
    rw [cZero_def] at hr0
    have hq : |studentTL v - 1 / v| ≤ 2 / v ^ 2 := by
      have h1 : studentTL v - 1 / v = 3 / (2 * v ^ 2) + remainderR0 v := by linarith only [hL]
      rw [h1]
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_pos (by positivity : 0 < 3 / (2 * v ^ 2))]
      have h2 : 3 / v ^ 3 ≤ 3 / (100 * v ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have := mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ v ^ 2)
        linarith only [this]
      linarith only [hr0, h2, show 3 / (2 * v ^ 2) + 3 / (100 * v ^ 2) ≤ 2 / v ^ 2 by
        rw [show 3 / (2 * v ^ 2) + 3 / (100 * v ^ 2) = (153 / 100) / v ^ 2 by ring]
        exact div_le_div_of_nonneg_right (by norm_num) (by positivity)]
    have hL_lt := studentTL_lt_11_div_10_mul_v_s3 hv
    have hsum : |studentTL v + 1 / v| < 21 / (10 * v) := by
      rw [abs_of_pos (by positivity)]
      linarith only [hL_lt, show 11 / (10 * v) + 1 / v = 21 / (10 * v) by ring]
    have hfac :
        3 * studentTL v ^ 2 - 3 / v ^ 2 = 3 * (studentTL v - 1 / v) * (studentTL v + 1 / v) := by
      ring
    rw [hfac, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    have h1 : 3 * |studentTL v - 1 / v| ≤ 6 / v ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hq (by norm_num : (0 : ℝ) ≤ 3)
      linarith only [hmul, show 3 * (2 / v ^ 2) = 6 / v ^ 2 by ring]
    have h2 : 6 / v ^ 2 * |studentTL v + 1 / v| < 18 / v ^ 3 := by
      have hm := mul_lt_mul_of_pos_left hsum (by positivity : 0 < 6 / v ^ 2)
      refine hm.trans ?_
      rw [show 6 / v ^ 2 * (21 / (10 * v)) = (126 / 10) / v ^ 3 by ring]
      exact div_lt_div_of_pos_right (by norm_num) (by positivity)
    exact (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)).trans_lt h2
  have h1 := (abs_lt.mp hr5_bd).1
  have h2 := (abs_lt.mp hr6_bd).1
  have heq : 3 / v ^ 2 - (128 + 18) / v ^ 3 = 3 / v ^ 2 - 128 / v ^ 3 - 18 / v ^ 3 := by ring
  linarith only [hint_split, h1, h2, heq]

private lemma remainderR1_three_bound_sharp {v x : ℝ} (hv : 198 ≤ v) (hx1 : 1 ≤ x)
    (hx2 : x ≤ studentTU v) :
    |remainderR1 3 v x| < 3 / 4 + 100 * (x - 1) := by
  have hv0 : 0 < v := by linarith
  have hv100 : 100 ≤ v := by linarith
  have hlog : Real.log (studentTKer 3 v x) =
      ((v + 1) / 2) * (phi2 (3 / v) - phi2 (3 * x ^ 2 / v)) := by
    rw [studentTKer_def, Real.log_rpow (by positivity)]
    have hq : (v + 3) / (v + 3 * x ^ 2) = (1 + 3 / v) / (1 + 3 * x ^ 2 / v) := by
      field_simp [hv0.ne']
    rw [hq, Real.log_div (by positivity) (by positivity), phi2_def, phi2_def]
  obtain ⟨ξ₂, hξ₂, hphi2₁⟩ := phi2_taylor_two (t := 3 / v) (by positivity)
  obtain ⟨ξ₃, hξ₃, hphi2₂⟩ := phi2_taylor_two (t := 3 * x ^ 2 / v) (by positivity)
  have hr1_eq : remainderR1 3 v x =
      9 / 4 * (x ^ 4 - 1) + 9 / 4 * ((v + 1) / v) *
        ((2 / (1 + ξ₂) ^ 3 - 2 / (1 + ξ₃) ^ 3) - 2 / (1 + ξ₃) ^ 3 * (x ^ 6 - 1)) := by
    rw [remainderR1_def, hlog, hphi2₁, hphi2₂, termE0_def, termE1_def]
    field_simp [hv0.ne']
    ring
  have hx2_le : x ^ 2 ≤ 99 / 98 := by
    have h1 := pow_le_pow_left₀ (by linarith) hx2 2
    have hsq : studentTU v ^ 2 = v / (v - 2) := by
      rw [studentTU_def]
      exact Real.sq_sqrt (div_nonneg (by linarith) (by linarith))
    have hv_le : v / (v - 2) ≤ 99 / 98 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    exact h1.trans (hsq ▸ hv_le)
  have hξ₂_hi : ξ₂ < 3 / 196 :=
    hξ₂.2.trans_le ((div_le_div_iff₀ hv0 (by norm_num)).mpr (by linarith))
  have hξ₃_hi : ξ₃ < 3 / 196 := by
    have h1 : 3 * x ^ 2 / v ≤ 3 * (99 / 98) / 198 := by
      rw [div_le_div_iff₀ hv0 (by norm_num)]
      have hmul : 3 * x ^ 2 * 198 ≤ 3 * (99 / 98) * v :=
        mul_le_mul (mul_le_mul_of_nonneg_left hx2_le (by norm_num)) hv
          (by positivity) (by positivity)
      linarith only [hmul]
    have h2 : 3 * (99 / 98 : ℝ) / 198 = 3 / 196 := by norm_num
    linarith only [hξ₃.2, h1, h2]
  have hphi2_ξ₂ : 7 / 4 < 2 / (1 + ξ₂) ^ 3 ∧ 2 / (1 + ξ₂) ^ 3 < 2 := by
    have hpos : 0 < 1 + ξ₂ := by linarith [hξ₂.1]
    have hlo : 1 < (1 + ξ₂) ^ 3 := one_lt_pow₀ (by linarith [hξ₂.1]) (by norm_num)
    have hhi : (1 + ξ₂) ^ 3 < 8 / 7 := by
      have hlt : 1 + ξ₂ < 199 / 196 := by linarith
      have hp := pow_lt_pow_left₀ hlt hpos.le (by norm_num : 3 ≠ 0)
      linarith only [hp, show (199 / 196 : ℝ) ^ 3 < 8 / 7 by norm_num]
    exact ⟨by rw [lt_div_iff₀ (pow_pos hpos 3)]; linarith only [hhi],
      by rw [div_lt_iff₀ (pow_pos hpos 3)]; linarith only [hlo]⟩
  have hphi2_ξ₃ : 7 / 4 < 2 / (1 + ξ₃) ^ 3 ∧ 2 / (1 + ξ₃) ^ 3 < 2 := by
    have hpos : 0 < 1 + ξ₃ := by linarith [hξ₃.1]
    have hlo : 1 < (1 + ξ₃) ^ 3 := one_lt_pow₀ (by linarith [hξ₃.1]) (by norm_num)
    have hhi : (1 + ξ₃) ^ 3 < 8 / 7 := by
      have hlt : 1 + ξ₃ < 199 / 196 := by linarith
      have hp := pow_lt_pow_left₀ hlt hpos.le (by norm_num : 3 ≠ 0)
      linarith only [hp, show (199 / 196 : ℝ) ^ 3 < 8 / 7 by norm_num]
    exact ⟨by rw [lt_div_iff₀ (pow_pos hpos 3)]; linarith only [hhi],
      by rw [div_lt_iff₀ (pow_pos hpos 3)]; linarith only [hlo]⟩
  let m : ℝ := x - 1
  have hm0 : 0 ≤ m := by dsimp only [m]; linarith
  have hm_le : m ≤ studentTL v := by dsimp only [m]; rw [studentTL_def]; linarith
  have hm1 : m ≤ 1 / 3 := hm_le.trans (by linarith [three_mul_studentTL_le_one hv100])
  have hm2_le : m ^ 2 ≤ m / 3 := by
    have := mul_le_mul_of_nonneg_right hm1 hm0
    linarith only [this]
  have hm_pow_le : ∀ k : ℕ, m ^ k ≤ (1 / 3 : ℝ) ^ k := fun k ↦ pow_le_pow_left₀ hm0 hm1 k
  have hx4 : 0 ≤ x ^ 4 - 1 ∧ x ^ 4 - 1 ≤ 7 * m := by
    have heq : x ^ 4 - 1 = m * (4 + 6 * m + 4 * m ^ 2 + m ^ 3) := by dsimp only [m]; ring
    have hm3 : m ^ 3 ≤ 1 / 27 := (hm_pow_le 3).trans_eq (by norm_num)
    have hb : 4 + 6 * m + 4 * m ^ 2 + m ^ 3 ≤ 7 := by
      have hm2' : m ^ 2 ≤ 1 / 9 := (hm_pow_le 2).trans_eq (by norm_num)
      linarith only [hm1, hm2', hm3]
    exact ⟨by rw [heq]; positivity, by rw [heq]; nlinarith only [hm0, hb]⟩
  have hx6 : 0 ≤ x ^ 6 - 1 ∧ x ^ 6 - 1 ≤ 14 * m := by
    have heq : x ^ 6 - 1 = m * (6 + 15 * m + 20 * m ^ 2 + 15 * m ^ 3 + 6 * m ^ 4 + m ^ 5) := by
      dsimp only [m]; ring
    have hm2 : m ^ 2 ≤ 1 / 9 := (hm_pow_le 2).trans_eq (by norm_num)
    have hm3 : m ^ 3 ≤ 1 / 27 := (hm_pow_le 3).trans_eq (by norm_num)
    have hm4 : m ^ 4 ≤ 1 / 81 := (hm_pow_le 4).trans_eq (by norm_num)
    have hm5 : m ^ 5 ≤ 1 / 243 := (hm_pow_le 5).trans_eq (by norm_num)
    have hb : 6 + 15 * m + 20 * m ^ 2 + 15 * m ^ 3 + 6 * m ^ 4 + m ^ 5 ≤ 14 := by
      linarith only [hm1, hm2, hm3, hm4, hm5]
    exact ⟨by rw [heq]; positivity, by rw [heq]; nlinarith only [hm0, hb]⟩
  have hv1v : 0 ≤ (v + 1) / v ∧ (v + 1) / v < 4 / 3 :=
    ⟨by positivity, by rw [div_lt_iff₀ hv0]; linarith only [hv]⟩
  have hdiff_abs : |2 / (1 + ξ₂) ^ 3 - 2 / (1 + ξ₃) ^ 3| < 1 / 4 := by
    rw [abs_lt]
    constructor <;> linarith only [hphi2_ξ₂.1, hphi2_ξ₂.2, hphi2_ξ₃.1, hphi2_ξ₃.2]
  have htri : |remainderR1 3 v x| ≤
      9 / 4 * (x ^ 4 - 1) +
        9 / 4 * ((v + 1) / v) * (|2 / (1 + ξ₂) ^ 3 - 2 / (1 + ξ₃) ^ 3| +
          2 / (1 + ξ₃) ^ 3 * (x ^ 6 - 1)) := by
    rw [hr1_eq]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_of_nonneg (mul_nonneg (by norm_num) hx4.1)]
    · rw [abs_mul, abs_of_nonneg (mul_nonneg (by norm_num) hv1v.1)]
      refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add le_rfl ?_))
        (mul_nonneg (by norm_num) hv1v.1)
      rw [abs_of_nonneg (mul_nonneg (by linarith only [hphi2_ξ₃.1]) hx6.1)]
  have h1 : 9 / 4 * (x ^ 4 - 1) ≤ 16 * m := by
    have hmul := mul_le_mul_of_nonneg_left hx4.2 (by norm_num : (0 : ℝ) ≤ 9 / 4)
    have h2 : 9 / 4 * (7 * m) ≤ 16 * m := by
      rw [show 9 / 4 * (7 * m) = (63 / 4 : ℝ) * m by ring]
      exact mul_le_mul_of_nonneg_right (by norm_num) hm0
    exact hmul.trans h2
  have h2 : 9 / 4 * ((v + 1) / v) * |2 / (1 + ξ₂) ^ 3 - 2 / (1 + ξ₃) ^ 3| < 3 / 4 := by
    have ha : 9 / 4 * ((v + 1) / v) < 3 := by linarith only [hv1v.2]
    have hpos : 0 ≤ 9 / 4 * ((v + 1) / v) := by positivity
    have hmul1 : 9 / 4 * ((v + 1) / v) * |2 / (1 + ξ₂) ^ 3 - 2 / (1 + ξ₃) ^ 3| ≤
        9 / 4 * ((v + 1) / v) * (1 / 4) :=
      mul_le_mul_of_nonneg_left hdiff_abs.le hpos
    have hmul2 : 9 / 4 * ((v + 1) / v) * (1 / 4) < 3 * (1 / 4) :=
      mul_lt_mul_of_pos_right ha (by norm_num)
    exact (hmul1.trans_lt hmul2).trans_eq (by norm_num)
  have h3 : 9 / 4 * ((v + 1) / v) * (2 / (1 + ξ₃) ^ 3 * (x ^ 6 - 1)) ≤ 84 * m := by
    have ha : 9 / 4 * ((v + 1) / v) ≤ 3 := by linarith only [hv1v.2]
    have hb : 2 / (1 + ξ₃) ^ 3 * (x ^ 6 - 1) ≤ 28 * m := by
      have hmul := mul_le_mul hphi2_ξ₃.2.le hx6.2 hx6.1 (by norm_num)
      linarith only [hmul]
    have hc : 0 ≤ 2 / (1 + ξ₃) ^ 3 * (x ^ 6 - 1) :=
      mul_nonneg (by linarith only [hphi2_ξ₃.1]) hx6.1
    have hmul := mul_le_mul ha hb hc (by norm_num)
    linarith only [hmul]
  have heq : 9 / 4 * ((v + 1) / v) * (|2 / (1 + ξ₂) ^ 3 - 2 / (1 + ξ₃) ^ 3| +
      2 / (1 + ξ₃) ^ 3 * (x ^ 6 - 1)) =
      9 / 4 * ((v + 1) / v) * |2 / (1 + ξ₂) ^ 3 - 2 / (1 + ξ₃) ^ 3| +
        9 / 4 * ((v + 1) / v) * (2 / (1 + ξ₃) ^ 3 * (x ^ 6 - 1)) := by ring
  linarith only [htri, heq, h1, h2, h3]

/-- **Step 6 of Lemma 3.5** (`Hu-Hu-Huang-Li-2026-2-6.tex:1160-1219`):
for `198 ≤ v`, `-3 / (4 * v ^ 2) - (16 * (243 / 4) + 1775) / (2 * v ^ 3) < termA2 3 v`. -/
theorem lemma3_5_step6 {v : ℝ} (hv : 198 ≤ v) :
    -3 / (4 * v ^ 2) - (16 * (243 / 4) + 1775) / (2 * v ^ 3) < termA2 3 v := by
  have hv0 : 0 < v := by linarith
  have hv100 : 100 ≤ v := by linarith
  have hv2 : vTwo √3 ≤ v := vTwo_sqrt_three_le_hundred.trans hv100
  have hLpos : 0 < studentTL v := studentTL_pos (by linarith)
  have hL_lt := studentTL_lt_11_div_10_mul_v_s3 hv100
  have hA2_eq : termA2 3 v =
      ∫ m in (0 : ℝ)..(studentTL v),
        Real.exp (termE0 3 (1 + m)) * (remainderR2 3 v (1 + m) / v) := by
    rw [termA2_def]
    have hcon : ∫ m in (0 : ℝ)..(studentTL v),
          Real.exp (termE0 3 (1 + m)) * (remainderR2 3 v (1 + m) / v ^ 2) =
        v⁻¹ * ∫ m in (0 : ℝ)..(studentTL v),
          Real.exp (termE0 3 (1 + m)) * (remainderR2 3 v (1 + m) / v) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun m _ ↦ ?_
      ring
    rw [hcon, ← mul_assoc, mul_inv_cancel₀ hv0.ne', one_mul]
  have hr2_pt : ∀ m ∈ Icc (0 : ℝ) (studentTL v),
      -(3 / 4 + 100 * m) / v - 7 / v ^ 2 <
        Real.exp (termE0 3 (1 + m)) * (remainderR2 3 v (1 + m) / v) := by
    intro m hm
    have hm0 : 0 ≤ m := hm.1
    have hx1 : 1 ≤ 1 + m := by linarith
    have hx2 : 1 + m ≤ studentTU v := by linarith only [hm.2, studentTL_def v]
    have hr1_global : |remainderR1 3 v (1 + m)| < 243 / 4 := by
      have hv1 : vOne √3 ≤ v := by
        have h100 : vOne √3 = 100 := by
          rw [vOne_def, Real.sq_sqrt (by norm_num)]
          norm_num
        linarith [h100]
      have h := (lemma3_2 (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)) hv1 hx1 hx2).2
      rw [Real.sq_sqrt (by norm_num)] at h
      have hc1 : cOne √3 = 243 / 4 := by
        rw [cOne_def]
        have hsq : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        rw [show (√3 : ℝ) ^ 6 = ((√3 : ℝ) ^ 2) ^ 3 by ring,
          show (√3 : ℝ) ^ 4 = ((√3 : ℝ) ^ 2) ^ 2 by ring, hsq]
        norm_num
      rwa [hc1] at h
    have hr1_sharp : |remainderR1 3 v (1 + m)| < 3 / 4 + 100 * m := by
      simpa only [add_sub_cancel_left] using remainderR1_three_bound_sharp hv hx1 hx2
    have hE1_bd : 0 ≤ termE1 3 (1 + m) ∧ termE1 3 (1 + m) ≤ 1 / 10 := by
      have hm1 : m ≤ 1 / 100 := hm.2.trans (hL_lt.le.trans (by
        rw [div_le_iff₀ (by positivity)]; linarith))
      rw [termE1_def]
      have heq : (3 : ℝ) ^ 2 / 4 * ((1 + m) ^ 4 - 1) - 3 / 2 * ((1 + m) ^ 2 - 1) =
          6 * m + 12 * m ^ 2 + 9 * m ^ 3 + 9 / 4 * m ^ 4 := by ring
      rw [heq]
      have hm2 : m ^ 2 ≤ 1 / 10000 := by nlinarith
      have hm3 : m ^ 3 ≤ 1 / 1000000 := by nlinarith
      have hm4 : m ^ 4 ≤ 1 / 100000000 := by nlinarith
      exact ⟨by positivity, by linarith⟩
    let z : ℝ := termE1 3 (1 + m) / v + remainderR1 3 v (1 + m) / v ^ 2
    obtain ⟨ξ₄, hξ₄, hexp⟩ := exp_taylor_two z
    have hz_abs : |z| < 1 / v := by
      dsimp only [z]
      have h1 : |termE1 3 (1 + m) / v| ≤ 1 / (10 * v) := by
        rw [abs_of_nonneg (div_nonneg hE1_bd.1 hv0.le)]
        rw [div_le_div_iff₀ hv0 (by positivity)]
        nlinarith [hE1_bd.2]
      have h2 : |remainderR1 3 v (1 + m) / v ^ 2| < (243 / 4) / (198 * v) := by
        rw [abs_div, abs_of_pos (sq_pos_of_pos hv0)]
        have hlt := div_lt_div_of_pos_right hr1_global (sq_pos_of_pos hv0)
        have hle : (243 / 4 : ℝ) / v ^ 2 ≤ (243 / 4) / (198 * v) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        exact hlt.trans_le hle
      have hsum : 1 / (10 * v) + (243 / 4) / (198 * v) < 1 / v := by
        rw [show 1 / (10 * v) + (243 / 4) / (198 * v) = (1 / 10 + 243 / 792) / v by ring]
        exact div_lt_div_of_pos_right (by norm_num) hv0
      linarith [abs_add_le (termE1 3 (1 + m) / v) (remainderR1 3 v (1 + m) / v ^ 2)]
    have hξ₄_lt : ξ₄ < 1 := by
      have hzv : |z| < 1 := hz_abs.trans ((div_lt_one hv0).mpr (by linarith))
      have hmax : ξ₄ ≤ max 0 z := (mem_uIcc.mp hξ₄).elim (fun h ↦ h.2.trans (le_max_right 0 z))
        (fun h ↦ h.2.trans (le_max_left 0 z))
      exact hmax.trans_lt (max_lt one_pos (abs_lt.mp hzv).2)
    have hexpξ : Real.exp ξ₄ / 6 ≤ 1 / 2 := by
      have h := (Real.exp_le_exp.mpr hξ₄_lt.le).trans Real.exp_one_lt_three.le
      linarith
    have hr2_eq : remainderR2 3 v (1 + m) / v =
        remainderR1 3 v (1 + m) / v +
          (termE1 3 (1 + m) ^ 2 / (2 * v) + remainderR1 3 v (1 + m) ^ 2 / (2 * v ^ 3)) +
          (remainderR1 3 v (1 + m) * termE1 3 (1 + m) / v ^ 2 + Real.exp ξ₄ / 6 * (v * z ^ 3)) := by
      rw [remainderR2_def]
      change v ^ 2 * (Real.exp z - 1 - termE1 3 (1 + m) / v) / v = _
      rw [hexp]
      dsimp only [z]
      field_simp [hv0.ne']
      ring
    have hnonneg :
        0 ≤ termE1 3 (1 + m) ^ 2 / (2 * v) + remainderR1 3 v (1 + m) ^ 2 / (2 * v ^ 3) := by
      positivity
    have htail : |remainderR1 3 v (1 + m) * termE1 3 (1 + m) / v ^ 2 +
        Real.exp ξ₄ / 6 * (v * z ^ 3)| < 7 / v ^ 2 := by
      have h1 : |remainderR1 3 v (1 + m) * termE1 3 (1 + m) / v ^ 2| < 25 / (4 * v ^ 2) := by
        rw [abs_div, abs_mul, abs_of_pos (sq_pos_of_pos hv0), abs_of_nonneg hE1_bd.1]
        have hm1 : |remainderR1 3 v (1 + m)| * termE1 3 (1 + m) ≤ (243 / 4) * (1 / 10) :=
          mul_le_mul hr1_global.le hE1_bd.2 hE1_bd.1 (by norm_num)
        have hm2 : (243 / 4 : ℝ) * (1 / 10) / v ^ 2 < 25 / (4 * v ^ 2) := by
          rw [show (243 / 4 : ℝ) * (1 / 10) / v ^ 2 = (243 / 40) / v ^ 2 by ring,
            show (25 / (4 * v ^ 2) : ℝ) = (25 / 4) / v ^ 2 by ring]
          exact div_lt_div_of_pos_right (by norm_num) (sq_pos_of_pos hv0)
        exact (div_le_div_of_nonneg_right hm1 (sq_nonneg v)).trans_lt hm2
      have h2 : |Real.exp ξ₄ / 6 * (v * z ^ 3)| < 1 / (2 * v ^ 2) := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < Real.exp ξ₄ / 6), abs_mul, abs_of_pos hv0,
          abs_pow]
        have hz3 : v * |z| ^ 3 < 1 / v ^ 2 := by
          have hp := pow_lt_pow_left₀ hz_abs (abs_nonneg _) (by norm_num : 3 ≠ 0)
          have hm := mul_lt_mul_of_pos_left hp hv0
          refine hm.trans_eq ?_
          field_simp [hv0.ne']
        have hm := mul_lt_mul_of_pos_left hz3 (by positivity : 0 < Real.exp ξ₄ / 6)
        have hle := mul_le_mul_of_nonneg_right hexpξ (by positivity : 0 ≤ 1 / v ^ 2)
        refine hm.trans_le (hle.trans_eq (by ring))
      refine (abs_add_le _ _).trans_lt ?_
      linarith [show 25 / (4 * v ^ 2) + 1 / (2 * v ^ 2) < 7 / v ^ 2 by
        rw [show 25 / (4 * v ^ 2) + 1 / (2 * v ^ 2) = (27 / 4) / v ^ 2 by ring]
        exact div_lt_div_of_pos_right (by norm_num) (sq_pos_of_pos hv0)]
    have hlow_r2 : -(3 / 4 + 100 * m) / v - 7 / v ^ 2 < remainderR2 3 v (1 + m) / v := by
      have h1 : -(3 / 4 + 100 * m) / v < remainderR1 3 v (1 + m) / v := by
        rw [show -(3 / 4 + 100 * m) / v = (-(3 / 4 + 100 * m)) / v by ring]
        exact div_lt_div_of_pos_right (abs_lt.mp hr1_sharp).1 hv0
      have h2 := (abs_lt.mp htail).1
      linarith [hr2_eq, hnonneg, h1, h2]
    have hexp_pos : 0 < Real.exp (termE0 3 (1 + m)) := Real.exp_pos _
    have hexp_le : Real.exp (termE0 3 (1 + m)) ≤ 1 := by
      rw [termE0_def, Real.exp_le_one_iff]
      nlinarith [sq_nonneg m]
    have hlow_nonpos : -(3 / 4 + 100 * m) / v - 7 / v ^ 2 ≤ 0 := by
      have ha : 0 ≤ (3 / 4 + 100 * m) / v := by positivity
      have hb : 0 ≤ 7 / v ^ 2 := by positivity
      have heq' : -(3 / 4 + 100 * m) / v - 7 / v ^ 2 =
          -((3 / 4 + 100 * m) / v + 7 / v ^ 2) := by ring
      linarith only [ha, hb, heq']
    have hmul1 : -(3 / 4 + 100 * m) / v - 7 / v ^ 2 <
        Real.exp (termE0 3 (1 + m)) * (remainderR2 3 v (1 + m) / v) := by
      have hle : -(3 / 4 + 100 * m) / v - 7 / v ^ 2 ≤
          Real.exp (termE0 3 (1 + m)) * (-(3 / 4 + 100 * m) / v - 7 / v ^ 2) := by
        nlinarith [hexp_le, hlow_nonpos]
      exact hle.trans_lt (mul_lt_mul_of_pos_left hlow_r2 hexp_pos)
    exact hmul1
  have hc_low : Continuous (fun m : ℝ ↦ -(3 / 4 + 100 * m) / v - 7 / v ^ 2) := by fun_prop
  have hc_hi : Continuous
      (fun m : ℝ ↦ Real.exp (termE0 3 (1 + m)) * (remainderR2 3 v (1 + m) / v)) :=
    (Real.continuous_exp.comp continuous_termE0_three).mul
      ((continuous_remainderR2_three hv0).div_const v)
  have hint_lt :
      ∫ m in (0 : ℝ)..(studentTL v), (-(3 / 4 + 100 * m) / v - 7 / v ^ 2) < termA2 3 v := by
    rw [hA2_eq]
    refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hLpos
      hc_low.continuousOn hc_hi.continuousOn
      (fun m hm ↦ (hr2_pt m (Ioc_subset_Icc_self hm)).le) ?_
    exact ⟨0, left_mem_Icc.mpr hLpos.le, hr2_pt 0 (left_mem_Icc.mpr hLpos.le)⟩
  have hint_eval : ∫ m in (0 : ℝ)..(studentTL v), (-(3 / 4 + 100 * m) / v - 7 / v ^ 2) =
      -(3 / (4 * v)) * studentTL v - 50 / v * studentTL v ^ 2 - 7 / v ^ 2 * studentTL v := by
    have hF : ∀ m ∈ uIcc (0 : ℝ) (studentTL v),
        HasDerivAt (fun t : ℝ ↦ -(3 / (4 * v)) * t - 50 / v * t ^ 2 - 7 / v ^ 2 * t)
          (-(3 / 4 + 100 * m) / v - 7 / v ^ 2) m := fun m _ ↦ by
      have h1 := (hasDerivAt_id m).const_mul (-(3 / (4 * v)))
      have h2 := (hasDerivAt_pow 2 m).const_mul (50 / v)
      have h3 := (hasDerivAt_id m).const_mul (7 / v ^ 2)
      refine ((h1.sub h2).sub h3).congr_deriv ?_
      norm_num
      field_simp [hv0.ne']
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hc_low.intervalIntegrable 0 _)]
    ring
  have hlead_lo : -(3 / (4 * v)) * studentTL v > -3 / (4 * v ^ 2) - 3 / (2 * v ^ 3) := by
    have hL_hi : studentTL v < 1 / v + 2 / v ^ 2 := by
      obtain ⟨hL, hr0⟩ := lemma3_1 (vZeroConst_def ▸ hv100 : vZeroConst ≤ v)
      rw [cZero_def] at hr0
      have hr : remainderR0 v < 3 / v ^ 3 := (abs_lt.mp hr0).2
      have h1 : 3 / (2 * v ^ 2) + 3 / v ^ 3 < 2 / v ^ 2 := by
        have h2 : 3 / v ^ 3 < 1 / (2 * v ^ 2) := by
          rw [div_lt_div_iff₀ (by positivity) (by positivity)]
          nlinarith [sq_pos_of_pos hv0]
        have h1eq : 3 / (2 * v ^ 2) + 1 / (2 * v ^ 2) = 2 / v ^ 2 := by ring
        linarith only [h2, h1eq]
      linarith only [hL, hr, h1]
    have hm := mul_lt_mul_of_pos_left hL_hi (by positivity : 0 < 3 / (4 * v))
    have heq : 3 / (4 * v) * (1 / v + 2 / v ^ 2) = 3 / (4 * v ^ 2) + 3 / (2 * v ^ 3) := by ring
    have heq2 : -(3 / (4 * v)) * studentTL v = -(3 / (4 * v) * studentTL v) := by ring
    have heq3 : -3 / (4 * v ^ 2) - 3 / (2 * v ^ 3) = -(3 / (4 * v ^ 2) + 3 / (2 * v ^ 3)) := by
      ring
    linarith only [hm, heq, heq2, heq3]
  have hsq_lo : -(50 / v * studentTL v ^ 2) > -61 / v ^ 3 := by
    have hp := pow_lt_pow_left₀ hL_lt hLpos.le (by norm_num : 2 ≠ 0)
    have hm := mul_lt_mul_of_pos_left hp (by positivity : 0 < 50 / v)
    have hle : 50 / v * (11 / (10 * v)) ^ 2 < 61 / v ^ 3 := by
      rw [div_pow, show 50 / v * ((11 : ℝ) ^ 2 / (10 * v) ^ 2) = (121 / 2) / v ^ 3 by ring]
      exact div_lt_div_of_pos_right (by norm_num) (by positivity)
    have heq : -61 / v ^ 3 = -(61 / v ^ 3) := by ring
    linarith only [hm, hle, heq]
  have h7_lo : -(7 / v ^ 2 * studentTL v) > -8 / v ^ 3 := by
    have hm := mul_lt_mul_of_pos_left hL_lt (by positivity : 0 < 7 / v ^ 2)
    have hle : 7 / v ^ 2 * (11 / (10 * v)) < 8 / v ^ 3 := by
      rw [show 7 / v ^ 2 * (11 / (10 * v)) = (77 / 10) / v ^ 3 by ring]
      exact div_lt_div_of_pos_right (by norm_num) (by positivity)
    have heq : -8 / v ^ 3 = -(8 / v ^ 3) := by ring
    linarith only [hm, hle, heq]
  have hfin : -(3 / (4 * v ^ 2)) - (3 / 2 + 61 + 8) / v ^ 3 ≥
      -3 / (4 * v ^ 2) - (16 * (243 / 4) + 1775) / (2 * v ^ 3) := by
    have h1 : (3 / 2 + 61 + 8 : ℝ) / v ^ 3 ≤ (2747 / 2) / v ^ 3 :=
      div_le_div_of_nonneg_right (by norm_num) (by positivity)
    have h2 : (16 * (243 / 4 : ℝ) + 1775) / (2 * v ^ 3) = (2747 / 2) / v ^ 3 := by ring
    have h3 : -(3 / (4 * v ^ 2)) = -3 / (4 * v ^ 2) := by ring
    linarith only [h1, h2, h3]
  have heq_neg : -(3 / (4 * v)) * studentTL v - 50 / v * studentTL v ^ 2 - 7 / v ^ 2 * studentTL v >
      -(3 / (4 * v ^ 2)) - (3 / 2 + 61 + 8) / v ^ 3 := by
    have h1 : -3 / (4 * v ^ 2) - 3 / (2 * v ^ 3) = -(3 / (4 * v ^ 2)) - (3 / 2) / v ^ 3 := by
      ring
    have h2 : -61 / v ^ 3 = -(61 / v ^ 3) := by ring
    have h3 : -8 / v ^ 3 = -(8 / v ^ 3) := by ring
    have h4 : (3 / 2 + 61 + 8 : ℝ) / v ^ 3 = (3 / 2) / v ^ 3 + 61 / v ^ 3 + 8 / v ^ 3 := by ring
    linarith only [hlead_lo, hsq_lo, h7_lo, h1, h2, h3, h4]
  rw [hint_eval] at hint_lt
  linarith only [hint_lt, heq_neg, hfin]

/-- **Lemma 3.5** (`\label{lemma5}`, `Hu-Hu-Huang-Li-2026-2-6.tex:609-612, 927-1243`):
for all `v ≥ vBarSqrtThree` (`1318.4`), `1 < studentTG v √3` and
`studentTJ (v + 2) √3 < studentTJ v √3`. -/
theorem lemma3_5 {v : ℝ} (hv : vBarSqrtThree ≤ v) :
    1 < studentTG v √3 ∧ studentTJ (v + 2) √3 < studentTJ v √3 := by
  have hv_val : 13184 / 10 ≤ v := by rwa [vBarSqrtThree_def] at hv
  have hv198 : 198 ≤ v := by linarith
  have hv100 : 100 ≤ v := by linarith
  have hv0 : 0 < v := by linarith
  have hv2 : vTwo √3 ≤ v := vTwo_sqrt_three_le_hundred.trans hv100
  have hLpos : 0 < studentTL v := studentTL_pos (by linarith)
  have hcomp : ∫ x in (1 : ℝ)..(studentTU v), studentTKer ((√3) ^ 2) v x =
      ∫ m in (0 : ℝ)..(studentTL v), studentTKer 3 v (1 + m) := by
    rw [Real.sq_sqrt (by norm_num)]
    have hc := intervalIntegral.integral_comp_add_right (fun x ↦ studentTKer 3 v x) 1
      (a := 0) (b := studentTL v)
    rw [zero_add, add_comm (studentTL v) 1,
      show 1 + studentTL v = studentTU v by rw [studentTL_def]; ring] at hc
    rw [← hc]
    refine intervalIntegral.integral_congr fun m _ ↦ ?_
    rw [add_comm]
  have hpt : ∀ m ∈ uIcc (0 : ℝ) (studentTL v),
      studentTKer 3 v (1 + m) =
        Real.exp (termE0 3 (1 + m)) +
          Real.exp (termE0 3 (1 + m)) * (termE1 3 (1 + m) / v) +
          Real.exp (termE0 3 (1 + m)) * (remainderR2 3 v (1 + m) / v ^ 2) := by
    intro m hm
    rw [uIcc_of_le hLpos.le] at hm
    have hx1 : 1 ≤ 1 + m := by linarith [hm.1]
    have hx2 : 1 + m ≤ studentTU v := by linarith only [hm.2, studentTL_def v]
    have h3 := (lemma3_3 (by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num : (1 : ℝ) ≤ √3)
      hv2 hx1 hx2).1
    rw [Real.sq_sqrt (by norm_num)] at h3
    rw [h3]
    ring
  have hc0 : Continuous (fun m : ℝ ↦ Real.exp (termE0 3 (1 + m))) :=
    Real.continuous_exp.comp continuous_termE0_three
  have hc1 : Continuous (fun m : ℝ ↦ Real.exp (termE0 3 (1 + m)) * (termE1 3 (1 + m) / v)) :=
    hc0.mul (continuous_termE1_three.div_const v)
  have hc2 : Continuous
      (fun m : ℝ ↦ Real.exp (termE0 3 (1 + m)) * (remainderR2 3 v (1 + m) / v ^ 2)) :=
    hc0.mul ((continuous_remainderR2_three hv0).div_const (v ^ 2))
  have hG_eq : studentTG v √3 =
      v * (∫ m in (0 : ℝ)..(studentTL v), Real.exp (termE0 3 (1 + m))) +
        termA1 3 v + termA2 3 v := by
    rw [studentTG_def, hcomp, intervalIntegral.integral_congr hpt,
      intervalIntegral.integral_add ((hc0.intervalIntegrable 0 _).add (hc1.intervalIntegrable 0 _))
        (hc2.intervalIntegrable 0 _),
      intervalIntegral.integral_add (hc0.intervalIntegrable 0 _) (hc1.intervalIntegrable 0 _),
      mul_add, mul_add, ← termA1_def 3 v, ← termA2_def 3 v]
  have hs4 := lemma3_5_step4 hv100
  have hs5 := lemma3_5_step5 hv100
  have hs6 := lemma3_5_step6 hv198
  have hs6' : -(3 / 4 : ℝ) / v ^ 2 - (2747 / 2) / v ^ 3 < termA2 3 v := by
    have heq1 : -3 / (4 * v ^ 2) - (16 * (243 / 4 : ℝ) + 1775) / (2 * v ^ 3) =
        -(3 / 4 : ℝ) / v ^ 2 - (2747 / 2) / v ^ 3 := by ring
    linarith only [hs6, heq1]
  have hG_gt : 1 + (5 * v - 4 * 1648) / (4 * v ^ 3) < studentTG v √3 := by
    have hcoeff : (1 - 1 / v ^ 2) + (3 / v ^ 2) + (-(3 / 4 : ℝ) / v ^ 2) =
        1 + (5 / 4) / v ^ 2 := by ring
    have herr : (80 + (5 + 87 / 2)) / v ^ 3 + (128 + 18) / v ^ 3 + (2747 / 2) / v ^ 3 =
        (1648 : ℝ) / v ^ 3 := by ring
    have hstep7 : 1 + (5 / 4) / v ^ 2 - (1648 : ℝ) / v ^ 3 =
        1 + (5 * v - 4 * 1648) / (4 * v ^ 3) := by
      field_simp [hv0.ne']
      ring
    linarith only [hG_eq, hs4, hs5, hs6', hcoeff, herr, hstep7]
  have hcut : 0 ≤ (5 * v - 4 * 1648) / (4 * v ^ 3) := by
    exact div_nonneg (by linarith) (by positivity)
  have hgt : 1 < studentTG v √3 := by linarith
  exact ⟨hgt, (studentTJ_succ_two_lt_iff (by linarith) (Real.sqrt_pos.mpr (by norm_num))).mpr hgt⟩

end Papers.arxiv_2602_06758
