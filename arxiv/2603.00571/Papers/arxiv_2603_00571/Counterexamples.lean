module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karsten Müller, "The Bombieri--van der
   Poorten Formula for Partial Quotients of Higher Degree Algebraic Irrationals",
   arXiv:2603.00571 (v1), https://arxiv.org/abs/2603.00571. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2603.00571/README.md.
-/

public import «Papers».arxiv_2603_00571.GeneralDegree

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Bombieri--van der Poorten Formula: Higher-Degree Counterexample and Sign Witnesses

This module formalizes Section 5 of Karsten Müller, *The Bombieri--van der Poorten Formula for
Partial Quotients of Higher Degree Algebraic Irrationals* (`arXiv:2603.00571v1`), provides
compiling counterexamples on genuine irrational $m$-th roots for the sign and threshold
discrepancies in Sections 1, 2, 4, and 5 of `Bombieri_Van_der_Poorren_formula.tex`, and proves
sharpness witnesses for the $\varepsilon_n = 0$ case of the repaired floor formulas.

## Main declarations

- `Papers.arxiv_2603_00571.irrational_realNthRoot_ten_fifty`: irrationality of
  $\alpha = \sqrt[10]{50}$.
- `Papers.arxiv_2603_00571.counterexample_ten_fifty`: Section 5 analysis of
  $\alpha = \sqrt[10]{50}$ at the convergent $n = 1$ ($p_1 / q_1 = 3 / 2$, $q_1 = 2$,
  $d_1 = 7849$, $H_1 = 98415 / 7849$, $b_2 = 11$, $R_1 < -1$, $\lvert R_1 \rvert > 1$, and
  $b_2 \ne \lfloor H_1 \rfloor$).
- `Papers.arxiv_2603_00571.counterexample_ten_fifty_eq_seventeen_index`: verification of the
  Equation (17) index typo in Section 5 ($\theta_2 < 5 < \theta_1$, so $R_1 \ne \theta_2 - H_1$).
- `Papers.arxiv_2603_00571.counterexample_eq_one_two_sign`: disproof of the unsigned Equations
  (1) and (2) in Section 1 on $\alpha = \sqrt[3]{3}$ at $n = 1$ (where $q_1 \alpha - p_1 < 0$).
- `Papers.arxiv_2603_00571.counterexample_cubic_three_above`: witness on $\alpha = \sqrt[3]{3}$
  at $n = 1$ ($p_1 / q_1 = 3 / 2 > \alpha$, $q_1 = 2$, $d_1 = 3$, $H_1 = 9 / 2$, $b_2 = 3$,
  $\lvert V_1 \rvert < 1$) showing $\varepsilon_1 = -1 \notin \{0, 1\}$ in Theorem 2.3 and
  Theorem 4.1 for convergents from above.
- `Papers.arxiv_2603_00571.counterexample_cubic_262_above_nonzero_fract`: witness on
  $\alpha = \sqrt[3]{262}$ at $n = 1$ ($p_1 / q_1 = 13 / 2 > \alpha$, $q_1 = 2$, $d_1 = 101$,
  $H_1 = 507 / 202$, $\mathrm{fract}(H_1 - q_0 / q_1) = 1 / 101 \ne 0$, $b_2 = 1 \ne 2 =
  \lfloor H_1 - q_0 / q_1 \rfloor$) refuting the second claim of Theorem 2.3 that
  $\varepsilon_n = 0$ whenever $\mathrm{fract}(H_n - q_{n-1} / q_n) \ne 0$.
- `Papers.arxiv_2603_00571.counterexample_cubic_two_below`: witness on $\alpha = \sqrt[3]{2}$
  at $n = 2$ ($p_2 / q_2 = 5 / 4 < \alpha$, $q_2 = 4$, $d_2 = 3$, $H_2 = 25 / 4$, $b_3 = 5$)
  showing $b_3 < H_2$ in Subsection 2.1 for convergents from below.
- `Papers.arxiv_2603_00571.counterexample_cubic_seventeen_below`: witness on
  $\alpha = \sqrt[3]{17}$ at $n = 2$ ($p_2 / q_2 = 5 / 2 < \alpha$, $q_2 = 2$, $d_2 = 11$,
  $H_2 = 75 / 22$, $\lfloor H_2 - q_1 / q_2 \rfloor = 2$, $b_3 = 3$) refuting both $H_n \le
  b_{n+1}$ and $\varepsilon_n \in \{-1, 0\}$ in Subsection 2.1 for convergents from below.
- `Papers.arxiv_2603_00571.witness_cubic_two_zero_offset`: non-vacuity and sharpness witness on
  $\alpha = \sqrt[3]{2}$ showing $\varepsilon_n = 0$ is attained both from above ($n = 1$,
  $V_1 \le \mathrm{fract}(A_1)$) and from below ($n = 2$, $\mathrm{fract}(A_2) - V_2 < 1$).

## Source correspondence

- Section 1 (`Bombieri_Van_der_Poorren_formula.tex`, lines 34--47), Section 2 (lines 255--345),
  Section 4 (lines 440--451), and Section 5 (lines 453--479, `arXiv:2603.00571v1`).

## Formalization notes

- Equations (1) and (2) (lines 34--47) omit the alternating sign $(-1)^n$ (equivalently
  $\lvert q_n \alpha - p_n \rvert$), refuted at $n = 1$ on $\sqrt[3]{3}$ by
  `counterexample_eq_one_two_sign`.
- Theorem 2.3 (lines 255--337) and Theorem 4.1 (lines 440--451) reverse the offset sets
  $\{-1, 0\}$ and $\{0, 1\}$ and omit the fractional-part threshold for $\varepsilon_n = 0$,
  refuted on $\sqrt[3]{3}$ (`counterexample_cubic_three_above`) and $\sqrt[3]{262}$
  (`counterexample_cubic_262_above_nonzero_fract`).
- Subsection 2.1 (lines 339--345) reverses the offset set to $\{-1, 0\}$ and claims
  $H_n \le b_{n+1}$ for $x_n < \alpha$, refuted on $\sqrt[3]{2}$
  (`counterexample_cubic_two_below`) and $\sqrt[3]{17}$ (`counterexample_cubic_seventeen_below`).
- Equation (17) of Section 5 (lines 470--476) writes $R_1 = \theta_2 - H_1$ as an index typo for
  $R_1 = \theta_1 - H_1$, verified by `counterexample_ten_fifty_eq_seventeen_index`.
-/

@[expose] public section

namespace Papers.arxiv_2603_00571

/-! ### Private rational-bracket helpers for explicit continued-fraction evaluation -/

private lemma floor_eq_of_Ioo {x : ℝ} {z : ℤ} (hlo : (z : ℝ) < x) (hhi : x < (z : ℝ) + 1) :
    ⌊x⌋ = z :=
  Int.floor_eq_iff.mpr ⟨hlo.le, hhi⟩

private lemma rat_lt_realNthRoot {m k p q : ℕ} (hm : m ≠ 0) (hq : 0 < q)
    (hpq : p ^ m < k * q ^ m) : (p : ℝ) / (q : ℝ) < realNthRoot m k := by
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp at hpq
    · exact hk
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hpow : ((p : ℝ) / (q : ℝ)) ^ m < (realNthRoot m k) ^ m := by
    rw [div_pow, realNthRoot_pow hm, div_lt_iff₀ (pow_pos hqR m)]
    exact_mod_cast hpq
  exact lt_of_pow_lt_pow_left₀ m (realNthRoot_pos hk).le hpow

private lemma realNthRoot_lt_rat {m k p q : ℕ} (hm : m ≠ 0) (hq : 0 < q)
    (hpq : k * q ^ m < p ^ m) : realNthRoot m k < (p : ℝ) / (q : ℝ) := by
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hpow : (realNthRoot m k) ^ m < ((p : ℝ) / (q : ℝ)) ^ m := by
    rw [div_pow, realNthRoot_pow hm, lt_div_iff₀ (pow_pos hqR m)]
    exact_mod_cast hpq
  exact lt_of_pow_lt_pow_left₀ m (div_nonneg (Nat.cast_nonneg p) hqR.le) hpow

private lemma inv_sub_bounds {α z a b : ℝ} (ha_pos : 0 < a) (hb_pos : 0 < b)
    (hlo : z + b⁻¹ < α) (hhi : α < z + a⁻¹) :
    a < (α - z)⁻¹ ∧ (α - z)⁻¹ < b := by
  have hsub_pos : 0 < α - z := by
    have hb_inv : 0 < b⁻¹ := inv_pos.mpr hb_pos
    linarith
  refine ⟨?_, ?_⟩
  · rw [← one_div, lt_div_iff₀ hsub_pos]
    have hmul : a * α < a * (z + a⁻¹) := mul_lt_mul_of_pos_left hhi ha_pos
    have hinv : a * (z + a⁻¹) = a * z + 1 := by
      rw [mul_add, mul_inv_cancel₀ ha_pos.ne']
    linarith
  · rw [← one_div, div_lt_iff₀ hsub_pos]
    have hmul : b * (z + b⁻¹) < b * α := mul_lt_mul_of_pos_left hlo hb_pos
    have hinv : b * (z + b⁻¹) = b * z + 1 := by
      rw [mul_add, mul_inv_cancel₀ hb_pos.ne']
    linarith

private lemma completeQuot_zero_eq_inv_sub_cast {α : ℝ} {z : ℤ} (hfl : ⌊α⌋ = z) :
    completeQuot α 0 = (α - (z : ℝ))⁻¹ := by
  rw [completeQuot_zero, Int.fract, hfl]

private lemma completeQuot_succ_eq_inv_sub {α : ℝ} (n : ℕ) {a : ℤ}
    (hfl : ⌊completeQuot α n⌋ = a) :
    completeQuot α (n + 1) = (completeQuot α n - (a : ℝ))⁻¹ := by
  rw [completeQuot_succ, Int.fract, hfl]

private lemma cfNum_cfDen_one {α : ℝ} (hirr : Irrational α) :
    cfNum α 1 = partialQuot α 1 * ⌊α⌋ + 1 ∧ cfDen α 1 = partialQuot α 1 := by
  have hrec := cfContsAux_succ_succ_of_irrational hirr 0
  rw [Prod.mk.injEq] at hrec
  simp only [cfNum_zero, cfDen_zero, prevCfNum_zero, prevCfDen_zero, mul_one,
    add_zero] at hrec
  exact hrec

private lemma cfNum_cfDen_two {α : ℝ} (hirr : Irrational α) :
    cfNum α 2 = partialQuot α 2 * cfNum α 1 + ⌊α⌋ ∧
    cfDen α 2 = partialQuot α 2 * cfDen α 1 + 1 := by
  have hrec := cfContsAux_succ_succ_of_irrational hirr 1
  rw [Prod.mk.injEq] at hrec
  simp only [prevCfNum_succ, prevCfDen_succ, cfNum_zero, cfDen_zero] at hrec
  exact hrec

private lemma cf_first_step {α : ℝ} (hirr : Irrational α) (z0 b1 : ℤ) (hb1 : 0 < b1)
    (hlo : (z0 : ℝ) + ((b1 : ℝ) + 1)⁻¹ < α) (hhi : α < (z0 : ℝ) + (b1 : ℝ)⁻¹) :
    ⌊α⌋ = z0 ∧
    partialQuot α 1 = b1 ∧
    cfNum α 1 = b1 * z0 + 1 ∧
    cfDen α 1 = b1 ∧
    completeQuot α 1 = (α - (z0 : ℝ)) / ((b1 : ℝ) * (z0 : ℝ) + 1 - (b1 : ℝ) * α) := by
  have hb1_pos : (0 : ℝ) < b1 := Int.cast_pos.mpr hb1
  have hb1_ge : (1 : ℝ) ≤ b1 := by exact_mod_cast hb1
  have hinv_hi : (b1 : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hb1_ge
  have hinv_lo : (0 : ℝ) < ((b1 : ℝ) + 1)⁻¹ := inv_pos.mpr (by linarith)
  have hfl0 : ⌊α⌋ = z0 := floor_eq_of_Ioo (z := z0) (by linarith) (by linarith)
  have hθ0 : completeQuot α 0 = (α - (z0 : ℝ))⁻¹ := completeQuot_zero_eq_inv_sub_cast hfl0
  have ⟨hθ0_lo, hθ0_hi⟩ : (b1 : ℝ) < completeQuot α 0 ∧ completeQuot α 0 < (b1 : ℝ) + 1 := by
    rw [hθ0]
    exact inv_sub_bounds hb1_pos (by linarith) hlo hhi
  have hfl_θ0 : ⌊completeQuot α 0⌋ = b1 := floor_eq_of_Ioo (z := b1) hθ0_lo hθ0_hi
  have hb1_eq : partialQuot α 1 = b1 := by rw [partialQuot_succ, hfl_θ0]
  have ⟨hp1, hq1⟩ := cfNum_cfDen_one hirr
  rw [hb1_eq, hfl0] at hp1
  rw [hb1_eq] at hq1
  have hnum_ne : (b1 : ℝ) * (z0 : ℝ) + 1 - (b1 : ℝ) * α ≠ 0 := by
    intro h
    exact hirr ⟨((b1 * z0 + 1 : ℤ) : ℚ) / (b1 : ℚ),
      by push_cast; field_simp [hb1_pos.ne']; linear_combination h⟩
  have hsub_ne : α - (z0 : ℝ) ≠ 0 := by linarith
  have hθ1 :
      completeQuot α 1 = (α - (z0 : ℝ)) / ((b1 : ℝ) * (z0 : ℝ) + 1 - (b1 : ℝ) * α) := by
    rw [completeQuot_succ_eq_inv_sub 0 hfl_θ0, hθ0]
    field_simp
    ring
  exact ⟨hfl0, hb1_eq, hp1, hq1, hθ1⟩

private lemma completeQuot_one_mem_Ioo {α : ℝ} {z0 b1 : ℤ} {a b : ℝ}
    (hθ1 : completeQuot α 1 = (α - (z0 : ℝ)) / ((b1 : ℝ) * (z0 : ℝ) + 1 - (b1 : ℝ) * α))
    (hden : 0 < (b1 : ℝ) * (z0 : ℝ) + 1 - (b1 : ℝ) * α)
    (hlo : a * ((b1 : ℝ) * (z0 : ℝ) + 1 - (b1 : ℝ) * α) < α - (z0 : ℝ))
    (hhi : α - (z0 : ℝ) < b * ((b1 : ℝ) * (z0 : ℝ) + 1 - (b1 : ℝ) * α)) :
    a < completeQuot α 1 ∧ completeQuot α 1 < b := by
  rw [hθ1]
  exact ⟨(lt_div_iff₀ hden).mpr hlo, (div_lt_iff₀ hden).mpr hhi⟩

private lemma cf_second_step {α : ℝ} (hirr : Irrational α) {z0 p1 q1 : ℤ}
    (hfl0 : ⌊α⌋ = z0) (hp1 : cfNum α 1 = p1) (hq1 : cfDen α 1 = q1) (b2 : ℤ)
    (hθ1_lo : (b2 : ℝ) < completeQuot α 1) (hθ1_hi : completeQuot α 1 < (b2 : ℝ) + 1) :
    partialQuot α 2 = b2 ∧
    cfNum α 2 = b2 * p1 + z0 ∧
    cfDen α 2 = b2 * q1 + 1 ∧
    completeQuot α 2 = (completeQuot α 1 - (b2 : ℝ))⁻¹ := by
  have hfl_θ1 : ⌊completeQuot α 1⌋ = b2 := floor_eq_of_Ioo (z := b2) hθ1_lo hθ1_hi
  have hb2 : partialQuot α 2 = b2 := by rw [partialQuot_succ, hfl_θ1]
  have ⟨hp2, hq2⟩ := cfNum_cfDen_two hirr
  rw [hb2, hp1, hfl0] at hp2
  rw [hb2, hq1] at hq2
  exact ⟨hb2, hp2, hq2, completeQuot_succ_eq_inv_sub 1 hfl_θ1⟩

private lemma irrational_realNthRoot_cube_of_lt (k N : ℕ) (hN : N ^ 3 < k)
    (hk : k < (N + 1) ^ 3) : Irrational (realNthRoot 3 k) := by
  refine irrational_realNthRoot_of_not_isPow (by omega) fun a ha => ?_
  rcases le_or_gt a N with hle | hgt
  · have hpow : a ^ 3 ≤ N ^ 3 := Nat.pow_le_pow_left hle 3
    omega
  · have hpow : (N + 1) ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left hgt 3
    omega

/-! ### Section 5 counterexample: $\alpha = \sqrt[10]{50}$ at $n = 1$ -/

/-- $\alpha = \sqrt[10]{50}$ is irrational. -/
theorem irrational_realNthRoot_ten_fifty : Irrational (realNthRoot 10 50) := by
  refine irrational_realNthRoot_of_not_isPow (by omega) fun a ha => ?_
  rcases a with _ | _ | a
  · norm_num at ha
  · norm_num at ha
  · have hge : 2 ^ 10 ≤ (a + 2) ^ 10 := Nat.pow_le_pow_left (by omega) 10
    rw [ha] at hge
    omega

/-- Section 5 counterexample: for $\alpha = \sqrt[10]{50}$ at the first convergent ($n = 1$),
$p_1 / q_1 = 3 / 2$ has $q_1 = 2 \ge 2$, $d_1 = 7849$, $H_1 = 98415 / 7849$, $b_2 = 11$,
$R_1 < -1$ (so $\lvert R_1 \rvert > 1$), and $b_2 \ne \lfloor H_1 \rfloor$. -/
theorem counterexample_ten_fifty :
    let α := realNthRoot 10 50
    cfNum α 1 = 3 ∧
    cfDen α 1 = 2 ∧
    algDist 10 50 α 1 = 7849 ∧
    leadingTerm 10 50 α 1 = 98415 / 7849 ∧
    partialQuot α 2 = 11 ∧
    remainderTerm 10 50 α 1 < -1 ∧
    1 < |remainderTerm 10 50 α 1| ∧
    partialQuot α 2 ≠ ⌊leadingTerm 10 50 α 1⌋ := by
  intro α
  have hirr := irrational_realNthRoot_ten_fifty
  have hlo1 : (34 : ℝ) / 23 < α :=
    rat_lt_realNthRoot (m := 10) (k := 50) (p := 34) (q := 23) (by omega) (by omega) (by norm_num)
  have hhi1 : α < (71 : ℝ) / 48 :=
    realNthRoot_lt_rat (m := 10) (k := 50) (p := 71) (q := 48) (by omega) (by omega) (by norm_num)
  obtain ⟨_, _, hp1, hq1, hθ1⟩ :=
    cf_first_step hirr 1 2 (by omega) (by norm_num; linarith) (by norm_num; linarith)
  norm_num at hp1 hq1
  obtain ⟨hθ1_lo, hθ1_hi⟩ :=
    completeQuot_one_mem_Ioo (a := 11) (b := 23 / 2) hθ1 (by norm_num; linarith)
      (by norm_num; linarith) (by norm_num; linarith)
  have hb2 : partialQuot α 2 = 11 := by
    rw [partialQuot_succ]
    exact floor_eq_of_Ioo (z := 11) (by push_cast; linarith) (by push_cast; linarith)
  have hd1 : algDist 10 50 α 1 = 7849 := by
    rw [algDist_def, hp1, hq1]
    norm_num
  have hH1 : leadingTerm 10 50 α 1 = 98415 / 7849 := by
    rw [leadingTerm_def, hp1, hq1, hd1]
    norm_num
  have hR1_eq : remainderTerm 10 50 α 1 = completeQuot α 1 - leadingTerm 10 50 α 1 := by
    have hθ := completeQuot_eq_leadingTerm_add_remainderTerm (m := 10) (k := 50) (by omega)
      (by omega) hirr 1
    dsimp only at hθ
    linarith
  have hR1_lt : remainderTerm 10 50 α 1 < -1 := by
    rw [hR1_eq, hH1]
    linarith
  have hH1_fl : ⌊leadingTerm 10 50 α 1⌋ = 12 := by
    rw [hH1]
    exact floor_eq_of_Ioo (z := 12) (by norm_num) (by norm_num)
  refine ⟨hp1, hq1, hd1, hH1, hb2, hR1_lt, ?_, ?_⟩
  · rw [abs_of_neg (by linarith)]
    linarith
  · rw [hb2, hH1_fl]
    omega

/-- Verification of the Equation (17) index typo in Section 5: for $\alpha = \sqrt[10]{50}$,
$56 / 5 < \theta_1 < 23 / 2$, so $\theta_2 < 5 < \theta_1$ and
$R_1 = \theta_1 - H_1 \ne \theta_2 - H_1$. -/
theorem counterexample_ten_fifty_eq_seventeen_index :
    let α := realNthRoot 10 50
    56 / 5 < completeQuot α 1 ∧
    completeQuot α 1 < 23 / 2 ∧
    completeQuot α 2 < 5 ∧
    5 < completeQuot α 1 ∧
    remainderTerm 10 50 α 1 ≠ completeQuot α 2 - leadingTerm 10 50 α 1 := by
  intro α
  have hirr := irrational_realNthRoot_ten_fifty
  have hlo : (173 : ℝ) / 117 < α :=
    rat_lt_realNthRoot (m := 10) (k := 50) (p := 173) (q := 117) (by omega) (by omega) (by norm_num)
  have hhi : α < (71 : ℝ) / 48 :=
    realNthRoot_lt_rat (m := 10) (k := 50) (p := 71) (q := 48) (by omega) (by omega) (by norm_num)
  obtain ⟨_, _, _, _, hθ1⟩ :=
    cf_first_step hirr 1 2 (by omega) (by norm_num; linarith) (by norm_num; linarith)
  obtain ⟨hθ1_lo, hθ1_hi⟩ :=
    completeQuot_one_mem_Ioo (a := 56 / 5) (b := 23 / 2) hθ1 (by norm_num; linarith)
      (by norm_num; linarith) (by norm_num; linarith)
  have hfl_θ1 : ⌊completeQuot α 1⌋ = 11 :=
    floor_eq_of_Ioo (z := 11) (by push_cast; linarith) (by push_cast; linarith)
  have hθ2 : completeQuot α 2 = (completeQuot α 1 - 11)⁻¹ := by
    rw [completeQuot_succ_eq_inv_sub 1 hfl_θ1]
    norm_num
  have hsub_gt : (1 : ℝ) / 5 < completeQuot α 1 - 11 := by linarith
  have hθ2_lt : completeQuot α 2 < 5 := by
    rw [hθ2, ← one_div, div_lt_iff₀ (by linarith)]
    linarith
  have hR1_eq : remainderTerm 10 50 α 1 = completeQuot α 1 - leadingTerm 10 50 α 1 := by
    have hθ := completeQuot_eq_leadingTerm_add_remainderTerm (m := 10) (k := 50) (by omega)
      (by omega) hirr 1
    dsimp only at hθ
    linarith
  refine ⟨hθ1_lo, hθ1_hi, hθ2_lt, by linarith, ?_⟩
  rw [hR1_eq]
  linarith

/-! ### Compiling counterexamples for the Section 1, Section 2, and Section 4 sign discrepancies -/

/-- Irrationality of $\sqrt[3]{3}$. -/
theorem irrational_realNthRoot_three_three : Irrational (realNthRoot 3 3) :=
  irrational_realNthRoot_cube_of_lt 3 1 (by decide) (by decide)

/-- Counterexample to the unadjusted sign in Theorem 2.3 and Theorem 4.1 for convergents from
above ($x_n > \alpha$): for $\alpha = \sqrt[3]{3}$ at $n = 1$, $p_1 / q_1 = 3 / 2 > \alpha$,
$q_1 = 2 \ge 2$, $d_1 = 3$, $H_1 = 9 / 2$, $\lvert V_1 \rvert < 1$,
$\lfloor H_1 - q_0 / q_1 \rfloor = 4$, and $b_2 = 3 = 4 + (-1)$, so
$b_2 \ne \lfloor H_1 - q_0 / q_1 \rfloor + \varepsilon$ for any $\varepsilon \in \{0, 1\}$. -/
theorem counterexample_cubic_three_above :
    let α := realNthRoot 3 3
    cfNum α 1 = 3 ∧
    cfDen α 1 = 2 ∧
    α < ((α.convergent 1 : ℚ) : ℝ) ∧
    algDist 3 3 α 1 = 3 ∧
    leadingTerm 3 3 α 1 = 9 / 2 ∧
    partialQuot α 2 = 3 ∧
    (∀ ε ∈ ({0, 1} : Set ℤ),
      partialQuot α 2 ≠ ⌊leadingTerm 3 3 α 1 - (prevCfDen α 1 : ℝ) / (cfDen α 1 : ℝ)⌋ + ε) ∧
    |cubicCorrTerm 3 α 1| < 1 ∧
    |algCorrTerm 3 3 α 1| < 1 := by
  intro α
  have hirr := irrational_realNthRoot_three_three
  have hlo : (10 : ℝ) / 7 < α :=
    rat_lt_realNthRoot (m := 3) (k := 3) (p := 10) (q := 7) (by omega) (by omega) (by norm_num)
  have hhi : α < (13 : ℝ) / 9 :=
    realNthRoot_lt_rat (m := 3) (k := 3) (p := 13) (q := 9) (by omega) (by omega) (by norm_num)
  obtain ⟨_, _, hp1, hq1, hθ1⟩ :=
    cf_first_step hirr 1 2 (by omega) (by norm_num; linarith) (by norm_num; linarith)
  norm_num at hp1 hq1
  obtain ⟨hθ1_lo, hθ1_hi⟩ :=
    completeQuot_one_mem_Ioo (a := 3) (b := 4) hθ1 (by norm_num; linarith)
      (by norm_num; linarith) (by norm_num; linarith)
  have hb2 : partialQuot α 2 = 3 := by
    rw [partialQuot_succ]
    exact floor_eq_of_Ioo (z := 3) (by push_cast; linarith) (by push_cast; linarith)
  have hx1 : ((α.convergent 1 : ℚ) : ℝ) = 3 / 2 := by
    rw [convergent_cast_eq_div, hp1, hq1]
    norm_num
  have hd1 : algDist 3 3 α 1 = 3 := by
    rw [algDist_def, hp1, hq1]
    norm_num
  have hH1 : leadingTerm 3 3 α 1 = 9 / 2 := by
    rw [leadingTerm_def, hp1, hq1, hd1]
    norm_num
  have hA1_fl : ⌊leadingTerm 3 3 α 1 - (prevCfDen α 1 : ℝ) / (cfDen α 1 : ℝ)⌋ = 4 := by
    rw [hH1, prevCfDen_succ, cfDen_zero, hq1]
    exact Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  have hv_lt : |cubicCorrTerm 3 α 1| < 1 := by
    have ⟨_, hsq⟩ := abs_cubicCorrTerm_lt_one_div_cfDen_sq (k := 3) (by omega) hirr 1
    rw [hq1] at hsq
    norm_num at hsq
    linarith
  have halg_lt : |algCorrTerm 3 3 α 1| < 1 := by
    have heq : cubicCorrTerm 3 α 1 = -algCorrTerm 3 3 α 1 :=
      cubicCorrTerm_eq_neg_algCorrTerm 3 α 1
    rw [heq, abs_neg] at hv_lt
    exact hv_lt
  refine ⟨hp1, hq1, by rw [hx1]; linarith, hd1, hH1, hb2, ?_, hv_lt, halg_lt⟩
  intro ε hε
  rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hε
  rw [hb2, hA1_fl]
  omega

/-- Concrete disproof of the unsigned Equations (1) and (2) in Section 1 on $\alpha = \sqrt[3]{3}$
at $n = 1$: since $p_1 / q_1 = 3 / 2 > \alpha$, we have $q_1 \alpha - p_1 = 2 \alpha - 3 < 0$,
making the right-hand side strictly negative while $\theta_1 + q_0 / q_1 > 0$. -/
theorem counterexample_eq_one_two_sign :
    let α := realNthRoot 3 3
    completeQuot α 1 + (prevCfDen α 1 : ℝ) / (cfDen α 1 : ℝ) ≠
      1 / ((cfDen α 1 : ℝ) * ((cfDen α 1 : ℝ) * α - (cfNum α 1 : ℝ))) ∧
    completeQuot α 1 ≠
      1 / ((cfDen α 1 : ℝ) * ((cfDen α 1 : ℝ) * α - (cfNum α 1 : ℝ))) -
        (prevCfDen α 1 : ℝ) / (cfDen α 1 : ℝ) := by
  intro α
  obtain ⟨hp1, hq1, hgt, _, _, _, _, _, _⟩ := counterexample_cubic_three_above
  rw [convergent_cast_eq_div, hp1, hq1] at hgt
  norm_num at hgt
  have hθ1_pos : 0 < completeQuot α 1 :=
    zero_lt_one.trans (one_lt_completeQuot irrational_realNthRoot_three_three 1)
  have hden_neg : (cfDen α 1 : ℝ) * ((cfDen α 1 : ℝ) * α - (cfNum α 1 : ℝ)) < 0 := by
    rw [hp1, hq1]
    push_cast
    linarith
  have hrhs_neg :
      1 / ((cfDen α 1 : ℝ) * ((cfDen α 1 : ℝ) * α - (cfNum α 1 : ℝ))) < 0 :=
    div_neg_of_pos_of_neg zero_lt_one hden_neg
  have hlhs_pos : 0 < completeQuot α 1 + (prevCfDen α 1 : ℝ) / (cfDen α 1 : ℝ) := by
    rw [prevCfDen_succ, cfDen_zero, hq1]
    push_cast
    linarith
  refine ⟨by linarith, by linarith⟩

/-- Irrationality of $\sqrt[3]{262}$. -/
theorem irrational_realNthRoot_three_262 : Irrational (realNthRoot 3 262) :=
  irrational_realNthRoot_cube_of_lt 262 6 (by decide) (by decide)

/-- Counterexample to the second claim of Theorem 2.3 ($\varepsilon_n = 0$ whenever
$\mathrm{fract}(H_n - q_{n-1} / q_n) \ne 0$): for $\alpha = \sqrt[3]{262}$ at $n = 1$,
$p_1 / q_1 = 13 / 2 > \alpha$, $d_1 = 101$, $H_1 = 507 / 202$,
$H_1 - q_0 / q_1 = 203 / 101$ has nonzero fractional part $1 / 101$, yet $b_2 = 1 \ne 2 =
\lfloor H_1 - q_0 / q_1 \rfloor$. -/
theorem counterexample_cubic_262_above_nonzero_fract :
    let α := realNthRoot 3 262
    let A_1 := leadingTerm 3 262 α 1 - (prevCfDen α 1 : ℝ) / (cfDen α 1 : ℝ)
    cfNum α 1 = 13 ∧
    cfDen α 1 = 2 ∧
    α < ((α.convergent 1 : ℚ) : ℝ) ∧
    algDist 3 262 α 1 = 101 ∧
    leadingTerm 3 262 α 1 = 507 / 202 ∧
    Int.fract A_1 ≠ 0 ∧
    partialQuot α 2 = 1 ∧
    partialQuot α 2 ≠ ⌊A_1⌋ := by
  intro α A_1
  have hirr := irrational_realNthRoot_three_262
  have hlo : (19 : ℝ) / 3 < α :=
    rat_lt_realNthRoot (m := 3) (k := 262) (p := 19) (q := 3) (by omega) (by omega) (by norm_num)
  have hhi : α < (32 : ℝ) / 5 :=
    realNthRoot_lt_rat (m := 3) (k := 262) (p := 32) (q := 5) (by omega) (by omega) (by norm_num)
  obtain ⟨_, _, hp1, hq1, hθ1⟩ :=
    cf_first_step hirr 6 2 (by omega) (by norm_num; linarith) (by norm_num; linarith)
  norm_num at hp1 hq1
  obtain ⟨hθ1_lo, hθ1_hi⟩ :=
    completeQuot_one_mem_Ioo (a := 1) (b := 2) hθ1 (by norm_num; linarith)
      (by norm_num; linarith) (by norm_num; linarith)
  have hb2 : partialQuot α 2 = 1 := by
    rw [partialQuot_succ]
    exact floor_eq_of_Ioo (z := 1) (by push_cast; linarith) (by push_cast; linarith)
  have hx1 : ((α.convergent 1 : ℚ) : ℝ) = 13 / 2 := by
    rw [convergent_cast_eq_div, hp1, hq1]
    norm_num
  have hd1 : algDist 3 262 α 1 = 101 := by
    rw [algDist_def, hp1, hq1]
    norm_num
  have hH1 : leadingTerm 3 262 α 1 = 507 / 202 := by
    rw [leadingTerm_def, hp1, hq1, hd1]
    norm_num
  have hA1_eq : A_1 = 203 / 101 := by
    dsimp only [A_1]
    rw [hH1, prevCfDen_succ, cfDen_zero, hq1]
    norm_num
  have hA1_fl : ⌊A_1⌋ = 2 := by
    rw [hA1_eq]
    exact floor_eq_of_Ioo (z := 2) (by norm_num) (by norm_num)
  have hA1_fr : Int.fract A_1 ≠ 0 := by
    rw [Int.fract, hA1_fl, hA1_eq]
    norm_num
  refine ⟨hp1, hq1, by rw [hx1]; linarith, hd1, hH1, hA1_fr, hb2, ?_⟩
  rw [hb2, hA1_fl]
  omega

/-- Irrationality of $\sqrt[3]{2}$. -/
theorem irrational_realNthRoot_three_two : Irrational (realNthRoot 3 2) :=
  irrational_realNthRoot_cube_of_lt 2 1 (by decide) (by decide)

/-- Counterexample to the unadjusted bound $H_n \le b_{n+1}$ in Subsection 2.1 for convergents
from below ($x_n < \alpha$): for $\alpha = \sqrt[3]{2}$ at $n = 2$, $p_2 / q_2 = 5 / 4 < \alpha$,
$q_2 = 4 \ge 2$, $d_2 = 3$, $H_2 = 25 / 4$, and $b_3 = 5 < H_2$. -/
theorem counterexample_cubic_two_below :
    let α := realNthRoot 3 2
    cfNum α 2 = 5 ∧
    cfDen α 2 = 4 ∧
    ((α.convergent 2 : ℚ) : ℝ) < α ∧
    algDist 3 2 α 2 = 3 ∧
    leadingTerm 3 2 α 2 = 25 / 4 ∧
    partialQuot α 3 = 5 ∧
    (partialQuot α 3 : ℝ) < leadingTerm 3 2 α 2 := by
  intro α
  have hirr := irrational_realNthRoot_three_two
  have hlo : (34 : ℝ) / 27 < α :=
    rat_lt_realNthRoot (m := 3) (k := 2) (p := 34) (q := 27) (by omega) (by omega) (by norm_num)
  have hhi : α < (29 : ℝ) / 23 :=
    realNthRoot_lt_rat (m := 3) (k := 2) (p := 29) (q := 23) (by omega) (by omega) (by norm_num)
  obtain ⟨hfl0, _, hp1, hq1, hθ1⟩ :=
    cf_first_step hirr 1 3 (by omega) (by norm_num; linarith) (by norm_num; linarith)
  norm_num at hp1 hq1
  obtain ⟨hθ1_lo, hθ1_hi⟩ :=
    completeQuot_one_mem_Ioo (a := 1) (b := 2) hθ1 (by norm_num; linarith)
      (by norm_num; linarith) (by norm_num; linarith)
  obtain ⟨_, hp2, hq2, hθ2_inv⟩ :=
    cf_second_step hirr hfl0 hp1 hq1 1 (by exact_mod_cast hθ1_lo) (by exact_mod_cast hθ1_hi)
  norm_num at hp2 hq2
  have hθ2 : completeQuot α 2 = (4 - 3 * α) / (4 * α - 5) := by
    rw [hθ2_inv, hθ1]
    push_cast
    rw [div_sub_one (show (3 : ℝ) * 1 + 1 - 3 * α ≠ 0 by linarith), inv_div]
    ring
  have hθ2_lo : (5 : ℝ) < completeQuot α 2 := by
    rw [hθ2, lt_div_iff₀ (by linarith)]
    linarith
  have hθ2_hi : completeQuot α 2 < (6 : ℝ) := by
    rw [hθ2, div_lt_iff₀ (by linarith)]
    linarith
  have hb3 : partialQuot α 3 = 5 := by
    rw [partialQuot_succ]
    exact floor_eq_of_Ioo (z := 5) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 : ((α.convergent 2 : ℚ) : ℝ) = 5 / 4 := by
    rw [convergent_cast_eq_div, hp2, hq2]
    norm_num
  have hd2 : algDist 3 2 α 2 = 3 := by
    rw [algDist_def, hp2, hq2]
    norm_num
  have hH2 : leadingTerm 3 2 α 2 = 25 / 4 := by
    rw [leadingTerm_def, hp2, hq2, hd2]
    norm_num
  refine ⟨hp2, hq2, by rw [hx2]; linarith, hd2, hH2, hb3, ?_⟩
  rw [hb3, hH2]
  norm_num

/-- Irrationality of $\sqrt[3]{17}$. -/
theorem irrational_realNthRoot_three_seventeen : Irrational (realNthRoot 3 17) :=
  irrational_realNthRoot_cube_of_lt 17 2 (by decide) (by decide)

/-- Counterexample to Subsection 2.1's unadjusted offset set $\varepsilon_n \in \{-1, 0\}$ and
bound $H_n \le b_{n+1}$ for convergents from below ($x_n < \alpha$): for $\alpha = \sqrt[3]{17}$
at $n = 2$, $p_2 / q_2 = 5 / 2 < \alpha$, $q_2 = 2 \ge 2$, $d_2 = 11$, $H_2 = 75 / 22$,
$\lfloor H_2 - q_1 / q_2 \rfloor = 2$, and $b_3 = 3 = 2 + 1$, so $b_3 < H_2$ and
$b_3 \ne \lfloor H_2 - q_1 / q_2 \rfloor + \varepsilon$ for any $\varepsilon \in \{-1, 0\}$. -/
theorem counterexample_cubic_seventeen_below :
    let α := realNthRoot 3 17
    let A_2 := leadingTerm 3 17 α 2 - (prevCfDen α 2 : ℝ) / (cfDen α 2 : ℝ)
    cfNum α 2 = 5 ∧
    cfDen α 2 = 2 ∧
    ((α.convergent 2 : ℚ) : ℝ) < α ∧
    algDist 3 17 α 2 = 11 ∧
    leadingTerm 3 17 α 2 = 75 / 22 ∧
    partialQuot α 3 = 3 ∧
    (partialQuot α 3 : ℝ) < leadingTerm 3 17 α 2 ∧
    ∀ ε ∈ ({-1, 0} : Set ℤ), partialQuot α 3 ≠ ⌊A_2⌋ + ε := by
  intro α A_2
  have hirr := irrational_realNthRoot_three_seventeen
  have hlo : (23 : ℝ) / 9 < α :=
    rat_lt_realNthRoot (m := 3) (k := 17) (p := 23) (q := 9) (by omega) (by omega) (by norm_num)
  have hhi : α < (18 : ℝ) / 7 :=
    realNthRoot_lt_rat (m := 3) (k := 17) (p := 18) (q := 7) (by omega) (by omega) (by norm_num)
  obtain ⟨hfl0, _, hp1, hq1, hθ1⟩ :=
    cf_first_step hirr 2 1 (by omega) (by norm_num; linarith) (by norm_num; linarith)
  norm_num at hp1 hq1
  obtain ⟨hθ1_lo, hθ1_hi⟩ :=
    completeQuot_one_mem_Ioo (a := 1) (b := 2) hθ1 (by norm_num; linarith)
      (by norm_num; linarith) (by norm_num; linarith)
  obtain ⟨_, hp2, hq2, hθ2_inv⟩ :=
    cf_second_step hirr hfl0 hp1 hq1 1 (by exact_mod_cast hθ1_lo) (by exact_mod_cast hθ1_hi)
  norm_num at hp2 hq2
  have hθ2 : completeQuot α 2 = (3 - α) / (2 * α - 5) := by
    rw [hθ2_inv, hθ1]
    push_cast
    rw [div_sub_one (show (1 : ℝ) * 2 + 1 - 1 * α ≠ 0 by linarith), inv_div]
    ring
  have hθ2_lo : (3 : ℝ) < completeQuot α 2 := by
    rw [hθ2, lt_div_iff₀ (by linarith)]
    linarith
  have hθ2_hi : completeQuot α 2 < (4 : ℝ) := by
    rw [hθ2, div_lt_iff₀ (by linarith)]
    linarith
  have hb3 : partialQuot α 3 = 3 := by
    rw [partialQuot_succ]
    exact floor_eq_of_Ioo (z := 3) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 : ((α.convergent 2 : ℚ) : ℝ) = 5 / 2 := by
    rw [convergent_cast_eq_div, hp2, hq2]
    norm_num
  have hd2 : algDist 3 17 α 2 = 11 := by
    rw [algDist_def, hp2, hq2]
    norm_num
  have hH2 : leadingTerm 3 17 α 2 = 75 / 22 := by
    rw [leadingTerm_def, hp2, hq2, hd2]
    norm_num
  have hA2_eq : A_2 = 32 / 11 := by
    dsimp only [A_2]
    rw [hH2, prevCfDen_succ, hq1, hq2]
    norm_num
  have hA2_fl : ⌊A_2⌋ = 2 := by
    rw [hA2_eq]
    exact floor_eq_of_Ioo (z := 2) (by norm_num) (by norm_num)
  refine ⟨hp2, hq2, by rw [hx2]; linarith, hd2, hH2, hb3, ?_, ?_⟩
  · rw [hb3, hH2]
    norm_num
  · intro ε hε
    rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hε
    rw [hb3, hA2_fl]
    omega

/-! ### Sharpness and non-vacuity witness for $\varepsilon_n = 0$ -/

/-- Non-vacuity and sharpness witness on $\alpha = \sqrt[3]{2}$: at $n = 1$ ($x_1 = 4 / 3 > \alpha$,
$q_1 = 3 \ge 2$) we have $V_1 \le \mathrm{fract}(A_1)$ and $b_2 = \lfloor A_1 \rfloor = 1$
($\varepsilon_1 = 0$), while at $n = 2$ ($x_2 = 5 / 4 < \alpha$, $q_2 = 4 \ge 2$) we have
$\mathrm{fract}(A_2) - V_2 < 1$ and $b_3 = \lfloor A_2 \rfloor = 5$ ($\varepsilon_2 = 0$). -/
theorem witness_cubic_two_zero_offset :
    let α := realNthRoot 3 2
    let A_1 := leadingTerm 3 2 α 1 - (prevCfDen α 1 : ℝ) / (cfDen α 1 : ℝ)
    let A_2 := leadingTerm 3 2 α 2 - (prevCfDen α 2 : ℝ) / (cfDen α 2 : ℝ)
    2 ≤ cfDen α 1 ∧
    α < ((α.convergent 1 : ℚ) : ℝ) ∧
    cubicCorrTerm 2 α 1 ≤ Int.fract A_1 ∧
    partialQuot α 2 = ⌊A_1⌋ ∧
    2 ≤ cfDen α 2 ∧
    ((α.convergent 2 : ℚ) : ℝ) < α ∧
    Int.fract A_2 - cubicCorrTerm 2 α 2 < 1 ∧
    partialQuot α 3 = ⌊A_2⌋ := by
  intro α A_1 A_2
  have hirr := irrational_realNthRoot_three_two
  have hlo : (34 : ℝ) / 27 < α :=
    rat_lt_realNthRoot (m := 3) (k := 2) (p := 34) (q := 27) (by omega) (by omega) (by norm_num)
  have hhi : α < (29 : ℝ) / 23 :=
    realNthRoot_lt_rat (m := 3) (k := 2) (p := 29) (q := 23) (by omega) (by omega) (by norm_num)
  obtain ⟨_, _, hp1, hq1, _⟩ :=
    cf_first_step hirr 1 3 (by omega) (by norm_num; linarith) (by norm_num; linarith)
  norm_num at hp1 hq1
  have hx1 : α < ((α.convergent 1 : ℚ) : ℝ) := by
    rw [convergent_cast_eq_div, hp1, hq1]
    norm_num
    linarith
  have hd1 : algDist 3 2 α 1 = 10 := by
    rw [algDist_def, hp1, hq1]
    norm_num
  have hA1_eq : A_1 = 19 / 15 := by
    dsimp only [A_1]
    rw [leadingTerm_def, hp1, hq1, hd1, prevCfDen_succ, cfDen_zero]
    norm_num
  have hA1_fl : ⌊A_1⌋ = 1 := by
    rw [hA1_eq]
    exact floor_eq_of_Ioo (z := 1) (by norm_num) (by norm_num)
  have hA1_fr : Int.fract A_1 = 4 / 15 := by
    rw [Int.fract, hA1_fl, hA1_eq]
    norm_num
  have hv1_le : cubicCorrTerm 2 α 1 ≤ Int.fract A_1 := by
    have ⟨_, hsq⟩ := abs_cubicCorrTerm_lt_one_div_cfDen_sq (k := 2) (by omega) hirr 1
    rw [hq1] at hsq
    have hle := (abs_lt.mp hsq).2
    rw [hA1_fr]
    norm_num at hle ⊢
    linarith
  have hb2 : partialQuot α 2 = ⌊A_1⌋ :=
    partialQuot_three_floor_of_gt_eq_zero (k := 2) (by omega) hirr hx1 hv1_le
  obtain ⟨_, hq2, hx2, _, hH2, hb3, _⟩ := counterexample_cubic_two_below
  have hA2_eq : A_2 = 11 / 2 := by
    dsimp only [A_2]
    rw [hH2, prevCfDen_succ, hq1, hq2]
    norm_num
  have hA2_fl : ⌊A_2⌋ = 5 := by
    rw [hA2_eq]
    exact floor_eq_of_Ioo (z := 5) (by norm_num) (by norm_num)
  have hA2_fr : Int.fract A_2 = 1 / 2 := by
    rw [Int.fract, hA2_fl, hA2_eq]
    norm_num
  have hv2_lt : Int.fract A_2 - cubicCorrTerm 2 α 2 < 1 := by
    have ⟨_, hsq⟩ := abs_cubicCorrTerm_lt_one_div_cfDen_sq (k := 2) (by omega) hirr 2
    rw [hq2] at hsq
    have hge := (abs_lt.mp hsq).1
    rw [hA2_fr]
    norm_num at hge ⊢
    linarith
  exact ⟨by rw [hq1]; omega, hx1, hv1_le, hb2,
    by change 2 ≤ cfDen (realNthRoot 3 2) 2; rw [hq2]; omega, hx2, hv2_lt, by rw [hb3, hA2_fl]⟩

end Papers.arxiv_2603_00571
