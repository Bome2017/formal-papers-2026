module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan A. Judd, Amedeo Roberto Esposito,
   "On the Impossibility of Estimating the Average Mixing Time", arXiv:2610.10860,
   https://arxiv.org/abs/2610.10860. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_10860.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Rare-Refresh Checkerboard Parameters, Profile Scalars, and Lag Bounds

Definitions and lag-scale envelope bounds for the rare-refresh checkerboard family, proved under
standard Lean axioms:
* baseline threshold `xiZero` ($\xi_0 = 1/20$) and parameter conditions `Assumption1`;
* scalar profile quantities `rrR` ($r_t$), `rrP` ($p_t$), `rrW` ($w_t$), `rrB` ($b_t$), and
  hinge contribution `rrHinge` ($g_t(v)$), together with their algebraic identities and positivity
  properties;
* logarithmic inequalities for $\log(1 - x)$ on $[0, 1)$ and rational-exponent bounds on
  $(1 - x)^t$;
* quantitative lag bounds `lem_rr_confidence_lag_bounds` at $s_{0,1} = 33R/10$,
  `lem_rr_localised_lag_bounds` at $s_{0,2} = 16R/5$, and envelope bounds at $t = R/2$, $2R$,
  $4R$, and $10R$.
-/

public section

open Filter Finset

namespace Papers.arxiv_2610_10860

/-! ### 1. Baseline mixing threshold $\xi_0$ and Assumption 1 -/

section Parameters

/-- The fixed baseline $\beta$-mixing threshold $\xi_0 := 1/20$. -/
noncomputable def xiZero : ℝ := 1 / 20

lemma xiZero_def : xiZero = 1 / 20 := by
  rw [xiZero]

lemma xiZero_pos : 0 < xiZero := by
  rw [xiZero_def]
  norm_num

/-- General rare-refresh checkerboard chain conditions:
$R \ge 100$ is divisible by $10$ and $D \ge 64$ is divisible by $8$. -/
def Assumption1 (R D : ℕ) : Prop :=
  100 ≤ R ∧ 10 ∣ R ∧ 64 ≤ D ∧ 8 ∣ D

lemma assumption1_def (R D : ℕ) :
    Assumption1 R D = (100 ≤ R ∧ 10 ∣ R ∧ 64 ≤ D ∧ 8 ∣ D) := by
  rw [Assumption1]

@[simp, grind =]
lemma assumption1_iff (R D : ℕ) :
    Assumption1 R D ↔ 100 ≤ R ∧ 10 ∣ R ∧ 64 ≤ D ∧ 8 ∣ D := by
  rw [assumption1_def]

lemma Assumption1.hundred_le_R {R D : ℕ} (h : Assumption1 R D) : 100 ≤ R :=
  ((assumption1_iff R D).mp h).1

lemma Assumption1.ten_dvd_R {R D : ℕ} (h : Assumption1 R D) : 10 ∣ R :=
  ((assumption1_iff R D).mp h).2.1

lemma Assumption1.sixtyFour_le_D {R D : ℕ} (h : Assumption1 R D) : 64 ≤ D :=
  ((assumption1_iff R D).mp h).2.2.1

lemma Assumption1.eight_dvd_D {R D : ℕ} (h : Assumption1 R D) : 8 ∣ D :=
  ((assumption1_iff R D).mp h).2.2.2

lemma Assumption1.pos_R {R D : ℕ} (h : Assumption1 R D) : 0 < R := by
  have := h.hundred_le_R
  omega

lemma Assumption1.pos_D {R D : ℕ} (h : Assumption1 R D) : 0 < D := by
  have := h.sixtyFour_le_D
  omega

lemma Assumption1.two_dvd_R {R D : ℕ} (h : Assumption1 R D) : 2 ∣ R :=
  dvd_trans (by decide : 2 ∣ 10) h.ten_dvd_R

lemma Assumption1.five_dvd_R {R D : ℕ} (h : Assumption1 R D) : 5 ∣ R :=
  dvd_trans (by decide : 5 ∣ 10) h.ten_dvd_R

lemma Assumption1.two_dvd_D {R D : ℕ} (h : Assumption1 R D) : 2 ∣ D :=
  dvd_trans (by decide : 2 ∣ 8) h.eight_dvd_D

lemma Assumption1.four_dvd_D {R D : ℕ} (h : Assumption1 R D) : 4 ∣ D :=
  dvd_trans (by decide : 4 ∣ 8) h.eight_dvd_D

lemma Assumption1.div_two_R {R D : ℕ} (h : Assumption1 R D) : 2 * (R / 2) = R :=
  Nat.mul_div_cancel' h.two_dvd_R

lemma Assumption1.div_five_R {R D : ℕ} (h : Assumption1 R D) : 5 * (R / 5) = R :=
  Nat.mul_div_cancel' h.five_dvd_R

lemma Assumption1.div_ten_R {R D : ℕ} (h : Assumption1 R D) : 10 * (R / 10) = R :=
  Nat.mul_div_cancel' h.ten_dvd_R

lemma Assumption1.div_two_D {R D : ℕ} (h : Assumption1 R D) : 2 * (D / 2) = D :=
  Nat.mul_div_cancel' h.two_dvd_D

lemma Assumption1.div_four_D {R D : ℕ} (h : Assumption1 R D) : 4 * (D / 4) = D :=
  Nat.mul_div_cancel' h.four_dvd_D

lemma Assumption1.div_eight_D {R D : ℕ} (h : Assumption1 R D) : 8 * (D / 8) = D :=
  Nat.mul_div_cancel' h.eight_dvd_D

lemma Assumption1.R_ge_hundred_real {R D : ℕ} (h : Assumption1 R D) : (100 : ℝ) ≤ R := by
  exact_mod_cast h.hundred_le_R

lemma Assumption1.D_ge_sixtyFour_real {R D : ℕ} (h : Assumption1 R D) : (64 : ℝ) ≤ D := by
  exact_mod_cast h.sixtyFour_le_D

lemma Assumption1.R_pos_real {R D : ℕ} (h : Assumption1 R D) : (0 : ℝ) < R := by
  exact_mod_cast h.pos_R

lemma Assumption1.D_pos_real {R D : ℕ} (h : Assumption1 R D) : (0 : ℝ) < D := by
  exact_mod_cast h.pos_D

end Parameters

/-! ### 2. Scalar profile quantities $r_t, p_t, w_t, b_t, g_t(v)$ -/

section ProfileScalars

/-- Probability of no refresh in $t$ steps: $r_t = (1 - 1/R)^t$. -/
noncomputable def rrR (R t : ℕ) : ℝ :=
  (1 - 1 / (R : ℝ)) ^ t

lemma rrR_def (R t : ℕ) : rrR R t = (1 - 1 / (R : ℝ)) ^ t := by
  rw [rrR]

@[simp, grind =]
lemma rrR_apply (R t : ℕ) : rrR R t = (1 - 1 / (R : ℝ)) ^ t := by
  rw [rrR_def]

/-- Signed regional imbalance at lag $t$: $p_t = (1 - 2/R)^t$. -/
noncomputable def rrP (R t : ℕ) : ℝ :=
  (1 - 2 / (R : ℝ)) ^ t

lemma rrP_def (R t : ℕ) : rrP R t = (1 - 2 / (R : ℝ)) ^ t := by
  rw [rrP]

@[simp, grind =]
lemma rrP_apply (R t : ℕ) : rrP R t = (1 - 2 / (R : ℝ)) ^ t := by
  rw [rrP_def]

/-- Probability of exactly one refresh in $t$ steps: $w_t = t (1/R) (1 - 1/R)^{t - 1}$. -/
noncomputable def rrW (R t : ℕ) : ℝ :=
  (t : ℝ) * (1 / (R : ℝ)) * (1 - 1 / (R : ℝ)) ^ (t - 1)

lemma rrW_def (R t : ℕ) : rrW R t = (t : ℝ) * (1 / (R : ℝ)) * (1 - 1 / (R : ℝ)) ^ (t - 1) := by
  rw [rrW]

@[simp, grind =]
lemma rrW_apply (R t : ℕ) :
    rrW R t = (t : ℝ) * (1 / (R : ℝ)) * (1 - 1 / (R : ℝ)) ^ (t - 1) := by
  rw [rrW_def]

/-- Coefficient-zero baseline TV distance at lag $t$:
$b_t = r_t (1 - 2/D) + p_t / D$. -/
noncomputable def rrB (R D t : ℕ) : ℝ :=
  rrR R t * (1 - 2 / (D : ℝ)) + rrP R t / (D : ℝ)

lemma rrB_def (R D t : ℕ) : rrB R D t = rrR R t * (1 - 2 / (D : ℝ)) + rrP R t / (D : ℝ) := by
  rw [rrB]

@[simp, grind =]
lemma rrB_apply (R D t : ℕ) :
    rrB R D t = rrR R t * (1 - 2 / (D : ℝ)) + rrP R t / (D : ℝ) := by
  rw [rrB_def]

/-- Equivalent expressions for `rrB` matching all forms in the baseline definition. -/
theorem rrB_eq_sub_one_div (R D t : ℕ) :
    rrB R D t = (rrR R t + ((1 + rrP R t) / 2 - rrR R t) / ((D : ℝ) / 2)) - 1 / (D : ℝ) := by
  rw [rrB_apply]
  by_cases hD : (D : ℝ) = 0
  · simp [hD]
  · field_simp
    ring

theorem rrB_eq_sub_one_div_half (R D t : ℕ) :
    rrB R D t = rrR R t * (1 - 1 / ((D : ℝ) / 2)) + rrP R t / (2 * ((D : ℝ) / 2)) := by
  rw [rrB_apply]
  by_cases hD : (D : ℝ) = 0
  · simp [hD]
  · field_simp

/-- Hinge contribution $g_t(v) = (w_t |v| - p_t / 2)_+$ to the $\beta$-mixing coefficient. -/
noncomputable def rrHinge (R t : ℕ) (v : ℝ) : ℝ :=
  max (rrW R t * |v| - rrP R t / 2) 0

lemma rrHinge_def (R t : ℕ) (v : ℝ) : rrHinge R t v = max (rrW R t * |v| - rrP R t / 2) 0 := by
  rw [rrHinge]

@[simp, grind =]
lemma rrHinge_apply (R t : ℕ) (v : ℝ) :
    rrHinge R t v = max (rrW R t * |v| - rrP R t / 2) 0 := by
  rw [rrHinge_def]

lemma rrHinge_nonneg (R t : ℕ) (v : ℝ) : 0 ≤ rrHinge R t v := by
  rw [rrHinge_apply]
  exact le_max_right _ _

lemma rrHinge_eq_sub_of_le {R t : ℕ} {v : ℝ} (h : rrP R t / 2 ≤ rrW R t * |v|) :
    rrHinge R t v = rrW R t * |v| - rrP R t / 2 := by
  rw [rrHinge_apply]
  exact max_eq_left (sub_nonneg.mpr h)

lemma rrHinge_eq_zero_of_le {R t : ℕ} {v : ℝ} (h : rrW R t * |v| ≤ rrP R t / 2) :
    rrHinge R t v = 0 := by
  rw [rrHinge_apply]
  exact max_eq_right (sub_nonpos.mpr h)

lemma rrHinge_zero {R t : ℕ} (hP : 0 ≤ rrP R t) : rrHinge R t 0 = 0 := by
  apply rrHinge_eq_zero_of_le
  simp only [abs_zero, mul_zero]
  linarith

lemma rrHinge_le_rrW {R t : ℕ} {v : ℝ} (hW : 0 ≤ rrW R t) (hP : 0 ≤ rrP R t) (hv : |v| ≤ 1) :
    rrHinge R t v ≤ rrW R t := by
  rw [rrHinge_apply]
  refine max_le ?_ hW
  nlinarith

lemma rrR_pos {R D : ℕ} (h : Assumption1 R D) (t : ℕ) : 0 < rrR R t := by
  rw [rrR_apply]
  have hR : (100 : ℝ) ≤ R := h.R_ge_hundred_real
  have hbase : 0 < 1 - 1 / (R : ℝ) := by
    rw [sub_pos, div_lt_one (by linarith)]
    linarith
  exact pow_pos hbase t

lemma rrR_nonneg {R D : ℕ} (h : Assumption1 R D) (t : ℕ) : 0 ≤ rrR R t :=
  (rrR_pos h t).le

lemma rrP_pos {R D : ℕ} (h : Assumption1 R D) (t : ℕ) : 0 < rrP R t := by
  rw [rrP_apply]
  have hR : (100 : ℝ) ≤ R := h.R_ge_hundred_real
  have hbase : 0 < 1 - 2 / (R : ℝ) := by
    rw [sub_pos, div_lt_one (by linarith)]
    linarith
  exact pow_pos hbase t

lemma rrP_nonneg {R D : ℕ} (h : Assumption1 R D) (t : ℕ) : 0 ≤ rrP R t :=
  (rrP_pos h t).le

lemma rrW_nonneg {R D : ℕ} (h : Assumption1 R D) (t : ℕ) : 0 ≤ rrW R t := by
  rw [rrW_apply]
  have hR : (100 : ℝ) ≤ R := h.R_ge_hundred_real
  have hbase : 0 ≤ 1 - 1 / (R : ℝ) := by
    rw [sub_nonneg, div_le_one (by linarith)]
    linarith
  positivity

lemma rrW_pos {R D : ℕ} (h : Assumption1 R D) {t : ℕ} (ht : 1 ≤ t) : 0 < rrW R t := by
  rw [rrW_apply]
  have hR : (100 : ℝ) ≤ R := h.R_ge_hundred_real
  have ht' : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
  have hbase : 0 < 1 - 1 / (R : ℝ) := by
    rw [sub_pos, div_lt_one (by linarith)]
    linarith
  positivity

lemma rrB_pos {R D : ℕ} (h : Assumption1 R D) (t : ℕ) : 0 < rrB R D t := by
  rw [rrB_apply]
  have hD : (64 : ℝ) ≤ D := h.D_ge_sixtyFour_real
  have hr := rrR_pos h t
  have hp := rrP_pos h t
  have h1 : 0 < 1 - 2 / (D : ℝ) := by
    rw [sub_pos, div_lt_one (by linarith)]
    linarith
  have h2 : 0 < rrP R t / (D : ℝ) := div_pos hp (by linarith)
  linarith [mul_pos hr h1]

lemma rrB_nonneg {R D : ℕ} (h : Assumption1 R D) (t : ℕ) : 0 ≤ rrB R D t :=
  (rrB_pos h t).le

lemma rrP_lt_rrR {R D : ℕ} (h : Assumption1 R D) {t : ℕ} (ht : 1 ≤ t) : rrP R t < rrR R t := by
  rw [rrP_apply, rrR_apply]
  have hR : (100 : ℝ) ≤ R := h.R_ge_hundred_real
  have hbase0 : 0 ≤ 1 - 2 / (R : ℝ) := by
    rw [sub_nonneg, div_le_one (by linarith)]
    linarith
  have hbase_lt : 1 - 2 / (R : ℝ) < 1 - 1 / (R : ℝ) := by
    have : (1 : ℝ) / (R : ℝ) < 2 / (R : ℝ) := div_lt_div_of_pos_right (by norm_num) (by linarith)
    linarith
  exact pow_lt_pow_left₀ hbase_lt hbase0 (by omega)

lemma rrB_lt_rrR {R D : ℕ} (h : Assumption1 R D) {t : ℕ} (ht : 1 ≤ t) : rrB R D t < rrR R t := by
  rw [rrB_apply]
  have hD : (64 : ℝ) ≤ D := h.D_ge_sixtyFour_real
  have hDpos : (0 : ℝ) < D := by linarith
  have hp_lt := rrP_lt_rrR h ht
  have hr_pos := rrR_pos h t
  have hsub : rrR R t * (1 - 2 / (D : ℝ)) + rrP R t / (D : ℝ) =
      rrR R t - (2 * rrR R t - rrP R t) / (D : ℝ) := by
    field_simp
    ring
  rw [hsub]
  have hnum : 0 < 2 * rrR R t - rrP R t := by linarith
  linarith [div_pos hnum hDpos]

lemma rrW_eq_mul_rrR_div {R t : ℕ} (hR : 1 < R) (ht : 1 ≤ t) :
    rrW R t = ((t : ℝ) / (R : ℝ)) * (rrR R t / (1 - 1 / (R : ℝ))) := by
  rw [rrW_apply, rrR_apply]
  have hRpos : (0 : ℝ) < R := Nat.cast_pos.mpr (by omega)
  have h1 : 1 - 1 / (R : ℝ) ≠ 0 := by
    have hlt : 1 / (R : ℝ) < 1 := by
      rw [div_lt_one hRpos]
      exact_mod_cast hR
    linarith
  have hsub : t = (t - 1) + 1 := (Nat.sub_add_cancel ht).symm
  conv_rhs => rw [hsub, pow_succ]
  rw [← hsub, mul_div_cancel_right₀ _ h1]
  ring

lemma rrW_eq_mul_rrR_pred (R t : ℕ) :
    rrW R t = ((t : ℝ) / (R : ℝ)) * rrR R (t - 1) := by
  rw [rrW_apply, rrR_apply]
  ring

end ProfileScalars

/-! ### 3. Logarithmic and exponential bounds for $(1 - x)^t$ -/

section LogExpHelpers

private lemma neg_div_one_sub_le_log_one_sub {x : ℝ} (hx1 : x < 1) :
    -x / (1 - x) ≤ Real.log (1 - x) := by
  have hpos : 0 < 1 - x := sub_pos.mpr hx1
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at hlog
  have hne : 1 - x ≠ 0 := hpos.ne'
  have hid : (1 - x)⁻¹ - 1 = x / (1 - x) := by
    field_simp
    ring
  rw [hid] at hlog
  have hneg : -x / (1 - x) = -(x / (1 - x)) := neg_div _ _
  linarith

private lemma log_one_sub_le_neg {x : ℝ} (hx1 : x < 1) :
    Real.log (1 - x) ≤ -x := by
  have hlog := Real.log_le_sub_one_of_pos (sub_pos.mpr hx1)
  linarith

private lemma exp_neg_mul_div_le_one_sub_pow {x : ℝ} (hx1 : x < 1) (t : ℕ) :
    Real.exp (-(t : ℝ) * x / (1 - x)) ≤ (1 - x) ^ t := by
  have hpos : 0 < 1 - x := sub_pos.mpr hx1
  have hlog := neg_div_one_sub_le_log_one_sub hx1
  have hmul : -(t : ℝ) * x / (1 - x) ≤ (t : ℝ) * Real.log (1 - x) := by
    have : -(t : ℝ) * x / (1 - x) = (t : ℝ) * (-x / (1 - x)) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg t)
  calc Real.exp (-(t : ℝ) * x / (1 - x))
      ≤ Real.exp ((t : ℝ) * Real.log (1 - x)) := Real.exp_le_exp.mpr hmul
    _ = (Real.exp (Real.log (1 - x))) ^ t := by
        rw [Real.exp_nat_mul]
    _ = (1 - x) ^ t := by
        rw [Real.exp_log hpos]

private lemma one_sub_pow_le_exp_neg_mul {x : ℝ} (hx1 : x < 1) (t : ℕ) :
    (1 - x) ^ t ≤ Real.exp (-(t : ℝ) * x) := by
  have hpos : 0 < 1 - x := sub_pos.mpr hx1
  have hlog := log_one_sub_le_neg hx1
  have hmul : (t : ℝ) * Real.log (1 - x) ≤ -(t : ℝ) * x := by
    have : -(t : ℝ) * x = (t : ℝ) * (-x) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg t)
  calc (1 - x) ^ t
      = (Real.exp (Real.log (1 - x))) ^ t := by rw [Real.exp_log hpos]
    _ = Real.exp ((t : ℝ) * Real.log (1 - x)) := by rw [Real.exp_nat_mul]
    _ ≤ Real.exp (-(t : ℝ) * x) := Real.exp_le_exp.mpr hmul

private lemma rrR_bounds_exp {R D : ℕ} (h : Assumption1 R D) (t : ℕ) :
    Real.exp (-(t : ℝ) / ((R : ℝ) - 1)) ≤ rrR R t ∧ rrR R t ≤ Real.exp (-(t : ℝ) / (R : ℝ)) := by
  have hR : (100 : ℝ) ≤ R := h.R_ge_hundred_real
  have hRpos : (0 : ℝ) < R := by linarith
  have hRm1 : (0 : ℝ) < (R : ℝ) - 1 := by linarith
  have hx1 : 1 / (R : ℝ) < 1 := by rw [div_lt_one hRpos]; linarith
  rw [rrR_apply]
  refine ⟨?_, ?_⟩
  · have heq : -(t : ℝ) * (1 / (R : ℝ)) / (1 - 1 / (R : ℝ)) = -(t : ℝ) / ((R : ℝ) - 1) := by
      field_simp
    simpa only [heq] using exp_neg_mul_div_le_one_sub_pow hx1 t
  · have heq : -(t : ℝ) * (1 / (R : ℝ)) = -(t : ℝ) / (R : ℝ) := by ring
    simpa only [heq] using one_sub_pow_le_exp_neg_mul hx1 t

private lemma rrP_bounds_exp {R D : ℕ} (h : Assumption1 R D) (t : ℕ) :
    Real.exp (-2 * (t : ℝ) / ((R : ℝ) - 2)) ≤ rrP R t ∧
      rrP R t ≤ Real.exp (-2 * (t : ℝ) / (R : ℝ)) := by
  have hR : (100 : ℝ) ≤ R := h.R_ge_hundred_real
  have hRpos : (0 : ℝ) < R := by linarith
  have hRm2 : (0 : ℝ) < (R : ℝ) - 2 := by linarith
  have hx1 : 2 / (R : ℝ) < 1 := by rw [div_lt_one hRpos]; linarith
  rw [rrP_apply]
  refine ⟨?_, ?_⟩
  · have heq : -(t : ℝ) * (2 / (R : ℝ)) / (1 - 2 / (R : ℝ)) =
        -2 * (t : ℝ) / ((R : ℝ) - 2) := by
      field_simp
    simpa only [heq] using exp_neg_mul_div_le_one_sub_pow hx1 t
  · have heq : -(t : ℝ) * (2 / (R : ℝ)) = -2 * (t : ℝ) / (R : ℝ) := by ring
    simpa only [heq] using one_sub_pow_le_exp_neg_mul hx1 t

private lemma R_div_R_sub_one_le {R D : ℕ} (h : Assumption1 R D) :
    (R : ℝ) / ((R : ℝ) - 1) ≤ 100 / 99 := by
  have hR : (100 : ℝ) ≤ R := h.R_ge_hundred_real
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  linarith

private lemma R_div_R_sub_two_le {R D : ℕ} (h : Assumption1 R D) :
    (R : ℝ) / ((R : ℝ) - 2) ≤ 50 / 49 := by
  have hR : (100 : ℝ) ≤ R := h.R_ge_hundred_real
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  linarith

private lemma one_sub_two_div_D_ge {R D : ℕ} (h : Assumption1 R D) :
    (31 / 32 : ℝ) ≤ 1 - 2 / (D : ℝ) := by
  have hD : (64 : ℝ) ≤ D := h.D_ge_sixtyFour_real
  have hle : 2 / (D : ℝ) ≤ 1 / 32 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  linarith

private lemma inv_D_le {R D : ℕ} (h : Assumption1 R D) :
    1 / (D : ℝ) ≤ 1 / 64 := by
  have hD : (64 : ℝ) ≤ D := h.D_ge_sixtyFour_real
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  linarith

private lemma exp_neg_gt_of_pow_lt {a b : ℝ} {n m : ℕ} (hb : 0 < b) (hn : 0 < n)
    (hpow : (Real.exp 1) ^ m < b⁻¹ ^ n) (hq : a ≤ (m : ℝ) / (n : ℝ)) :
    b < Real.exp (-a) := by
  have h1 : Real.exp a ≤ Real.exp ((m : ℝ) / (n : ℝ)) := Real.exp_le_exp.mpr hq
  have h2 : (Real.exp ((m : ℝ) / (n : ℝ))) ^ n = (Real.exp 1) ^ m := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    simp [mul_div_cancel₀ _ hn0]
  have h3 : Real.exp ((m : ℝ) / (n : ℝ)) < b⁻¹ := by
    rw [← pow_lt_pow_iff_left₀ (Real.exp_nonneg _) (inv_nonneg.mpr hb.le) hn.ne', h2]
    exact hpow
  have h4 : Real.exp a < b⁻¹ := lt_of_le_of_lt h1 h3
  rw [Real.exp_neg]
  calc b = (b⁻¹)⁻¹ := (inv_inv b).symm
    _ < (Real.exp a)⁻¹ := inv_strictAnti₀ (Real.exp_pos a) h4

private lemma exp_neg_lt_of_pow_lt {a b : ℝ} {n m : ℕ} (hb : 0 < b) (hn : 0 < n)
    (hpow : b⁻¹ ^ n < (Real.exp 1) ^ m) (hq : (m : ℝ) / (n : ℝ) ≤ a) :
    Real.exp (-a) < b := by
  have h1 : Real.exp ((m : ℝ) / (n : ℝ)) ≤ Real.exp a := Real.exp_le_exp.mpr hq
  have h2 : (Real.exp ((m : ℝ) / (n : ℝ))) ^ n = (Real.exp 1) ^ m := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    simp [mul_div_cancel₀ _ hn0]
  have h3 : b⁻¹ < Real.exp ((m : ℝ) / (n : ℝ)) := by
    rw [← pow_lt_pow_iff_left₀ (inv_nonneg.mpr hb.le) (Real.exp_nonneg _) hn.ne', h2]
    exact hpow
  have h4 : b⁻¹ < Real.exp a := lt_of_lt_of_le h3 h1
  rw [Real.exp_neg]
  exact inv_lt_of_inv_lt₀ hb h4

private lemma exp_neg_ten_thirds_gt : (0.0356 : ℝ) < Real.exp (-10 / 3) := by
  rw [neg_div]
  refine exp_neg_gt_of_pow_lt (n := 3) (m := 10) (by norm_num) (by decide) ?_ (by norm_num)
  have h := Real.exp_one_lt_d9
  calc (Real.exp 1) ^ 10 < (2.7182818286 : ℝ) ^ 10 := by gcongr
    _ < (0.0356 : ℝ)⁻¹ ^ 3 := by norm_num

private lemma exp_neg_thirtyThree_tenths_lt : Real.exp (-33 / 10) < (0.037 : ℝ) := by
  rw [neg_div]
  refine exp_neg_lt_of_pow_lt (n := 10) (m := 33) (by norm_num) (by decide) ?_ (by norm_num)
  have h := Real.exp_one_gt_d9
  calc (0.037 : ℝ)⁻¹ ^ 10 < (2.7182818283 : ℝ) ^ 33 := by norm_num
    _ < (Real.exp 1) ^ 33 := by gcongr

private lemma exp_neg_thirtyThree_fifths_lt : Real.exp (-33 / 5) < (0.0014 : ℝ) := by
  rw [neg_div]
  refine exp_neg_lt_of_pow_lt (n := 5) (m := 33) (by norm_num) (by decide) ?_ (by norm_num)
  have h := Real.exp_one_gt_d9
  calc (0.0014 : ℝ)⁻¹ ^ 5 < (2.7182818283 : ℝ) ^ 33 := by norm_num
    _ < (Real.exp 1) ^ 33 := by gcongr

private lemma exp_neg_1568_495_lt :
    (5 / 32 : ℝ) * Real.exp (-1568 / 495) < 0.00658 := by
  have hsum := Real.sum_le_exp_of_nonneg (x := (1568 / 495 : ℝ)) (by norm_num) 13
  have hnum : (15625 / 658 : ℝ) <
      ∑ i ∈ range 13, (1568 / 495 : ℝ) ^ i / (Nat.factorial i : ℝ) := by
    simp only [sum_range_succ, sum_range_zero, Nat.factorial]
    norm_num
  have hexp_gt : (15625 / 658 : ℝ) < Real.exp (1568 / 495) := lt_of_lt_of_le hnum hsum
  have hneg : -1568 / 495 = -(1568 / 495 : ℝ) := by ring
  rw [hneg, Real.exp_neg]
  have hinv : (Real.exp (1568 / 495))⁻¹ < (15625 / 658 : ℝ)⁻¹ :=
    inv_strictAnti₀ (by norm_num) hexp_gt
  linarith

private lemma exp_neg_fifty_ninetyNinths_gt : (8 / 31 : ℝ) < Real.exp (-50 / 99) := by
  rw [neg_div]
  refine exp_neg_gt_of_pow_lt (n := 1) (m := 1) (by norm_num) (by decide) ?_ (by norm_num)
  have h := Real.exp_one_lt_d9
  linarith

private lemma exp_neg_399_100_lt : Real.exp (-399 / 100) < (1 / 50 : ℝ) := by
  have hsum := Real.sum_le_exp_of_nonneg (x := (399 / 100 : ℝ)) (by norm_num) 9
  have hnum : (50 : ℝ) < ∑ i ∈ range 9, (399 / 100 : ℝ) ^ i / (Nat.factorial i : ℝ) := by
    simp only [sum_range_succ, sum_range_zero, Nat.factorial]
    norm_num
  have hexp_gt : (50 : ℝ) < Real.exp (399 / 100) := lt_of_lt_of_le hnum hsum
  have hneg : -399 / 100 = -(399 / 100 : ℝ) := by ring
  rw [hneg, Real.exp_neg]
  have hinv : (Real.exp (399 / 100))⁻¹ < (50 : ℝ)⁻¹ :=
    inv_strictAnti₀ (by norm_num) hexp_gt
  linarith

private lemma exp_neg_twoHundred_ninetyNinths_gt :
    (96 / 775 : ℝ) < Real.exp (-200 / 99) := by
  rw [neg_div]
  refine exp_neg_gt_of_pow_lt (n := 20) (m := 41) (by norm_num) (by decide) ?_ (by norm_num)
  have h := Real.exp_one_lt_d9
  calc (Real.exp 1) ^ 41 < (2.7182818286 : ℝ) ^ 41 := by gcongr
    _ < (96 / 775 : ℝ)⁻¹ ^ 20 := by norm_num

private lemma exp_neg_999_100_lt : Real.exp (-999 / 100) < (1 / 18000 : ℝ) := by
  rw [neg_div]
  refine exp_neg_lt_of_pow_lt (n := 10) (m := 99) (by norm_num) (by decide) ?_ (by norm_num)
  have h := Real.exp_one_gt_d9
  calc (1 / 18000 : ℝ)⁻¹ ^ 10 < (2.7182818283 : ℝ) ^ 99 := by norm_num
    _ < (Real.exp 1) ^ 99 := by gcongr

end LogExpHelpers

/-! ### 4. Lag bounds at $s_{0,1} = 33R/10$ and $s_{0,2} = 16R/5$ -/

section QuantitativeLagBounds

/-- Quantitative lag bounds at $s_{0,1} = 33R/10$ used in the common-coefficient calibration. -/
theorem lem_rr_confidence_lag_bounds {R D : ℕ} (h : Assumption1 R D) :
    (0.0356 < rrR R (33 * R / 10) ∧ rrR R (33 * R / 10) < 0.037) ∧
    (0 < rrP R (33 * R / 10) ∧ rrP R (33 * R / 10) < 0.0014) ∧
    (0.117 < rrW R (33 * R / 10) ∧ rrW R (33 * R / 10) < 0.124) ∧
    (0.0344875 < rrB R D (33 * R / 10) ∧ rrB R D (33 * R / 10) < 0.037) := by
  have hR : (100 : ℝ) ≤ R := h.R_ge_hundred_real
  have hRpos : (0 : ℝ) < R := by linarith
  have hRm1 : (0 : ℝ) < (R : ℝ) - 1 := by linarith
  have hdiv10 : 10 ∣ 33 * R := dvd_mul_of_dvd_right h.ten_dvd_R 33
  have hs_nat : 1 ≤ 33 * R / 10 := by
    have := h.hundred_le_R
    omega
  have hs_cast : ((33 * R / 10 : ℕ) : ℝ) = 33 * (R : ℝ) / 10 := by
    rw [Nat.cast_div hdiv10 (by norm_num)]
    push_cast
    ring
  obtain ⟨hr_lo, hr_hi⟩ := rrR_bounds_exp h (33 * R / 10)
  have hr_lower : (0.0356 : ℝ) < rrR R (33 * R / 10) := by
    have hexp_le : -10 / 3 ≤ -((33 * R / 10 : ℕ) : ℝ) / ((R : ℝ) - 1) := by
      rw [hs_cast]
      have hquot : (R : ℝ) / ((R : ℝ) - 1) ≤ 100 / 99 := R_div_R_sub_one_le h
      have hid : -(33 * (R : ℝ) / 10) / ((R : ℝ) - 1) =
          -(33 / 10 : ℝ) * ((R : ℝ) / ((R : ℝ) - 1)) := by ring
      linarith
    exact lt_of_lt_of_le exp_neg_ten_thirds_gt ((Real.exp_le_exp.mpr hexp_le).trans hr_lo)
  have hr_upper : rrR R (33 * R / 10) < (0.037 : ℝ) := by
    have heq : -((33 * R / 10 : ℕ) : ℝ) / (R : ℝ) = -33 / 10 := by
      rw [hs_cast]
      field_simp
    rw [heq] at hr_hi
    exact lt_of_le_of_lt hr_hi exp_neg_thirtyThree_tenths_lt
  obtain ⟨_, hp_hi⟩ := rrP_bounds_exp h (33 * R / 10)
  have hp_lower : 0 < rrP R (33 * R / 10) := rrP_pos h (33 * R / 10)
  have hp_upper : rrP R (33 * R / 10) < (0.0014 : ℝ) := by
    have heq : -2 * ((33 * R / 10 : ℕ) : ℝ) / (R : ℝ) = -33 / 5 := by
      rw [hs_cast]
      field_simp
      ring
    rw [heq] at hp_hi
    exact lt_of_le_of_lt hp_hi exp_neg_thirtyThree_fifths_lt
  have hw_eq : rrW R (33 * R / 10) =
      (33 / 10 : ℝ) * (rrR R (33 * R / 10) / (1 - 1 / (R : ℝ))) := by
    rw [rrW_eq_mul_rrR_div (by omega : 1 < R) hs_nat, hs_cast]
    have : (33 * (R : ℝ) / 10) / (R : ℝ) = 33 / 10 := by field_simp
    rw [this]
  have h1m_lo : (99 / 100 : ℝ) ≤ 1 - 1 / (R : ℝ) := by
    have : 1 / (R : ℝ) ≤ 1 / 100 := by
      rw [div_le_div_iff₀ hRpos (by norm_num)]
      linarith
    linarith
  have h1m_hi : 1 - 1 / (R : ℝ) < 1 := by
    have : 0 < 1 / (R : ℝ) := div_pos zero_lt_one hRpos
    linarith
  have h1m_pos : 0 < 1 - 1 / (R : ℝ) := by linarith
  have hw_lower : (0.117 : ℝ) < rrW R (33 * R / 10) := by
    rw [hw_eq]
    have hdiv : rrR R (33 * R / 10) < rrR R (33 * R / 10) / (1 - 1 / (R : ℝ)) := by
      rw [lt_div_iff₀ h1m_pos]
      nlinarith [rrR_pos h (33 * R / 10)]
    linarith
  have hw_upper : rrW R (33 * R / 10) < (0.124 : ℝ) := by
    rw [hw_eq]
    have hdiv : rrR R (33 * R / 10) / (1 - 1 / (R : ℝ)) < (0.037 : ℝ) / (99 / 100) := by
      rw [div_lt_div_iff₀ h1m_pos (by norm_num)]
      nlinarith
    linarith
  have hb_lower : (0.0344875 : ℝ) < rrB R D (33 * R / 10) := by
    rw [rrB_apply]
    have hD_coef := one_sub_two_div_D_ge h
    have hDpos : (0 : ℝ) < D := h.D_pos_real
    have hpD : 0 < rrP R (33 * R / 10) / (D : ℝ) := div_pos hp_lower hDpos
    nlinarith [rrR_pos h (33 * R / 10)]
  have hb_upper : rrB R D (33 * R / 10) < (0.037 : ℝ) :=
    lt_trans (rrB_lt_rrR h hs_nat) hr_upper
  exact ⟨⟨hr_lower, hr_upper⟩, ⟨hp_lower, hp_upper⟩, ⟨hw_lower, hw_upper⟩, ⟨hb_lower, hb_upper⟩⟩

/-- Quantitative lag bounds at $s_{0,2} = 16R/5$ used in the varying-coefficient construction. -/
theorem lem_rr_localised_lag_bounds {R D : ℕ} (h : Assumption1 R D) :
    (Real.exp (-320 / 99) ≤ rrR R (16 * R / 5) ∧
      rrR R (16 * R / 5) ≤ Real.exp (-16 / 5)) ∧
    (Real.exp (-320 / 49) ≤ rrP R (16 * R / 5) ∧
      rrP R (16 * R / 5) ≤ Real.exp (-32 / 5)) ∧
    ((16 / 5 : ℝ) * Real.exp (-320 / 99) ≤ rrW R (16 * R / 5) ∧
      rrW R (16 * R / 5) ≤ (16 / 5 : ℝ) * Real.exp (-319 / 100)) ∧
    (0 < rrP R (16 * R / 5) / (2 * rrW R (16 * R / 5)) ∧
      rrP R (16 * R / 5) / (2 * rrW R (16 * R / 5)) < 0.00658 ∧
      (0.00658 : ℝ) < 1 / 100) ∧
    ((31 / 32 : ℝ) * Real.exp (-320 / 99) ≤ rrB R D (16 * R / 5) ∧
      rrB R D (16 * R / 5) ≤ Real.exp (-16 / 5) + Real.exp (-32 / 5) / 64) := by
  have hR : (100 : ℝ) ≤ R := h.R_ge_hundred_real
  have hRpos : (0 : ℝ) < R := by linarith
  have hRm1 : (0 : ℝ) < (R : ℝ) - 1 := by linarith
  have hRm2 : (0 : ℝ) < (R : ℝ) - 2 := by linarith
  have hdiv5 : 5 ∣ 16 * R := dvd_mul_of_dvd_right h.five_dvd_R 16
  have hs_nat : 1 ≤ 16 * R / 5 := by
    have := h.hundred_le_R
    omega
  have hs_cast : ((16 * R / 5 : ℕ) : ℝ) = 16 * (R : ℝ) / 5 := by
    rw [Nat.cast_div hdiv5 (by norm_num)]
    push_cast
    ring
  obtain ⟨hr_lo0, hr_hi0⟩ := rrR_bounds_exp h (16 * R / 5)
  have hr_lo : Real.exp (-320 / 99) ≤ rrR R (16 * R / 5) := by
    have hexp_le : -320 / 99 ≤ -((16 * R / 5 : ℕ) : ℝ) / ((R : ℝ) - 1) := by
      rw [hs_cast]
      have hquot : (R : ℝ) / ((R : ℝ) - 1) ≤ 100 / 99 := R_div_R_sub_one_le h
      have hid : -(16 * (R : ℝ) / 5) / ((R : ℝ) - 1) =
          -(16 / 5 : ℝ) * ((R : ℝ) / ((R : ℝ) - 1)) := by ring
      linarith
    exact (Real.exp_le_exp.mpr hexp_le).trans hr_lo0
  have hr_hi : rrR R (16 * R / 5) ≤ Real.exp (-16 / 5) := by
    have heq : -((16 * R / 5 : ℕ) : ℝ) / (R : ℝ) = -16 / 5 := by
      rw [hs_cast]
      field_simp
    rwa [heq] at hr_hi0
  obtain ⟨hp_lo0, hp_hi0⟩ := rrP_bounds_exp h (16 * R / 5)
  have hp_lo : Real.exp (-320 / 49) ≤ rrP R (16 * R / 5) := by
    have hexp_le : -320 / 49 ≤ -2 * ((16 * R / 5 : ℕ) : ℝ) / ((R : ℝ) - 2) := by
      rw [hs_cast]
      have hquot : (R : ℝ) / ((R : ℝ) - 2) ≤ 50 / 49 := R_div_R_sub_two_le h
      have hid : -2 * (16 * (R : ℝ) / 5) / ((R : ℝ) - 2) =
          -(32 / 5 : ℝ) * ((R : ℝ) / ((R : ℝ) - 2)) := by ring
      linarith
    exact (Real.exp_le_exp.mpr hexp_le).trans hp_lo0
  have hp_hi : rrP R (16 * R / 5) ≤ Real.exp (-32 / 5) := by
    have heq : -2 * ((16 * R / 5 : ℕ) : ℝ) / (R : ℝ) = -32 / 5 := by
      rw [hs_cast]
      field_simp
      ring
    rwa [heq] at hp_hi0
  have hw_eq : rrW R (16 * R / 5) = (16 / 5 : ℝ) * rrR R (16 * R / 5 - 1) := by
    rw [rrW_eq_mul_rrR_pred, hs_cast]
    have : (16 * (R : ℝ) / 5) / (R : ℝ) = 16 / 5 := by field_simp
    rw [this]
  have hw_lo : (16 / 5 : ℝ) * Real.exp (-320 / 99) ≤ rrW R (16 * R / 5) := by
    rw [hw_eq]
    have hpred_ge : rrR R (16 * R / 5) ≤ rrR R (16 * R / 5 - 1) := by
      have hk : 16 * R / 5 = (16 * R / 5 - 1) + 1 := (Nat.sub_add_cancel hs_nat).symm
      conv_lhs => rw [hk]
      rw [rrR_apply, rrR_apply, pow_succ]
      have h1m_le : 1 - 1 / (R : ℝ) ≤ 1 := by
        have : 0 ≤ 1 / (R : ℝ) := by positivity
        linarith
      nlinarith [pow_nonneg (show 0 ≤ 1 - 1 / (R : ℝ) by
        rw [sub_nonneg, div_le_one hRpos]; linarith) (16 * R / 5 - 1)]
    linarith [hr_lo]
  have hw_hi : rrW R (16 * R / 5) ≤ (16 / 5 : ℝ) * Real.exp (-319 / 100) := by
    rw [hw_eq]
    obtain ⟨_, hr_pred_hi⟩ := rrR_bounds_exp h (16 * R / 5 - 1)
    have hpred_cast : ((16 * R / 5 - 1 : ℕ) : ℝ) = 16 * (R : ℝ) / 5 - 1 := by
      rw [Nat.cast_sub hs_nat, hs_cast, Nat.cast_one]
    have hexp_le : -((16 * R / 5 - 1 : ℕ) : ℝ) / (R : ℝ) ≤ -319 / 100 := by
      rw [hpred_cast]
      have hid : -(16 * (R : ℝ) / 5 - 1) / (R : ℝ) = -16 / 5 + 1 / (R : ℝ) := by
        field_simp
        ring
      have hinv : 1 / (R : ℝ) ≤ 1 / 100 := by
        rw [div_le_div_iff₀ hRpos (by norm_num)]
        linarith
      linarith
    have hpred_le : rrR R (16 * R / 5 - 1) ≤ Real.exp (-319 / 100) :=
      hr_pred_hi.trans (Real.exp_le_exp.mpr hexp_le)
    linarith
  have hw_pos := rrW_pos h hs_nat
  have hp_pos := rrP_pos h (16 * R / 5)
  have htau_pos : 0 < rrP R (16 * R / 5) / (2 * rrW R (16 * R / 5)) :=
    div_pos hp_pos (by linarith)
  have htau_lt : rrP R (16 * R / 5) / (2 * rrW R (16 * R / 5)) < 0.00658 := by
    have hdenom_pos : 0 < 2 * ((16 / 5 : ℝ) * Real.exp (-320 / 99)) := by positivity
    have hdiv_le : rrP R (16 * R / 5) / (2 * rrW R (16 * R / 5)) ≤
        Real.exp (-32 / 5) / (2 * ((16 / 5 : ℝ) * Real.exp (-320 / 99))) := by
      rw [div_le_div_iff₀ (by linarith) hdenom_pos]
      nlinarith
    have hratio : Real.exp (-32 / 5) / (2 * ((16 / 5 : ℝ) * Real.exp (-320 / 99))) =
        (5 / 32 : ℝ) * Real.exp (-1568 / 495) := by
      have hexp_diff : Real.exp (-32 / 5) / Real.exp (-320 / 99) = Real.exp (-1568 / 495) := by
        rw [← Real.exp_sub]
        congr 1
        norm_num
      calc Real.exp (-32 / 5) / (2 * ((16 / 5 : ℝ) * Real.exp (-320 / 99)))
          = (5 / 32 : ℝ) * (Real.exp (-32 / 5) / Real.exp (-320 / 99)) := by ring
        _ = (5 / 32 : ℝ) * Real.exp (-1568 / 495) := by rw [hexp_diff]
    exact lt_of_le_of_lt (by rwa [hratio] at hdiv_le) exp_neg_1568_495_lt
  have hb_lo : (31 / 32 : ℝ) * Real.exp (-320 / 99) ≤ rrB R D (16 * R / 5) := by
    rw [rrB_apply]
    have hD_coef := one_sub_two_div_D_ge h
    have hpD : 0 ≤ rrP R (16 * R / 5) / (D : ℝ) := div_nonneg hp_pos.le (h.D_pos_real.le)
    nlinarith [rrR_pos h (16 * R / 5), Real.exp_pos (-320 / 99)]
  have hb_hi : rrB R D (16 * R / 5) ≤ Real.exp (-16 / 5) + Real.exp (-32 / 5) / 64 := by
    rw [rrB_apply]
    have hDpos : (0 : ℝ) < D := h.D_pos_real
    have hD_coef : 1 - 2 / (D : ℝ) ≤ 1 := by
      have : 0 ≤ 2 / (D : ℝ) := by positivity
      linarith
    have hpD : rrP R (16 * R / 5) / (D : ℝ) ≤ Real.exp (-32 / 5) / 64 := by
      calc rrP R (16 * R / 5) / (D : ℝ)
          = rrP R (16 * R / 5) * (1 / (D : ℝ)) := by ring
        _ ≤ Real.exp (-32 / 5) * (1 / 64) :=
            mul_le_mul hp_hi (inv_D_le h) (by positivity) (Real.exp_nonneg _)
        _ = Real.exp (-32 / 5) / 64 := by ring
    nlinarith [rrR_pos h (16 * R / 5)]
  exact ⟨⟨hr_lo, hr_hi⟩, ⟨hp_lo, hp_hi⟩, ⟨hw_lo, hw_hi⟩,
    ⟨htau_pos, htau_lt, by norm_num⟩, ⟨hb_lo, hb_hi⟩⟩

end QuantitativeLagBounds

/-! ### 5. Mixing-scale lag envelope inequalities at $t = R/2, 2R, 4R, 10R$ -/

section MixingScaleEnvelopeBounds

/-- Envelope lower bound at $t = R/2$: $b_{R/2} > 1/4$. -/
theorem rrB_half_R_gt_quarter {R D : ℕ} (h : Assumption1 R D) :
    1 / 4 < rrB R D (R / 2) := by
  have hR : (100 : ℝ) ≤ R := h.R_ge_hundred_real
  have hRm1 : (0 : ℝ) < (R : ℝ) - 1 := by linarith
  have hs_cast : ((R / 2 : ℕ) : ℝ) = (R : ℝ) / 2 := by
    rw [Nat.cast_div h.two_dvd_R (by norm_num)]
    push_cast
    rfl
  obtain ⟨hr_lo0, _⟩ := rrR_bounds_exp h (R / 2)
  have hr_lo : Real.exp (-50 / 99) ≤ rrR R (R / 2) := by
    have hexp_le : -50 / 99 ≤ -((R / 2 : ℕ) : ℝ) / ((R : ℝ) - 1) := by
      rw [hs_cast]
      have hquot : (R : ℝ) / ((R : ℝ) - 1) ≤ 100 / 99 := R_div_R_sub_one_le h
      have hid : -((R : ℝ) / 2) / ((R : ℝ) - 1) = -(1 / 2 : ℝ) * ((R : ℝ) / ((R : ℝ) - 1)) := by
        ring
      linarith
    exact (Real.exp_le_exp.mpr hexp_le).trans hr_lo0
  rw [rrB_apply]
  have hD_coef := one_sub_two_div_D_ge h
  have hpD : 0 < rrP R (R / 2) / (D : ℝ) := div_pos (rrP_pos h (R / 2)) h.D_pos_real
  have h1 : (1 / 4 : ℝ) < (31 / 32 : ℝ) * Real.exp (-50 / 99) := by
    linarith [exp_neg_fifty_ninetyNinths_gt]
  nlinarith [Real.exp_pos (-50 / 99)]

/-- Envelope upper bound at $t = 4R$: $b_{4R} + w_{4R}/2 < 1/4$. -/
theorem rrB_add_half_rrW_four_R_lt_quarter {R D : ℕ} (h : Assumption1 R D) :
    rrB R D (4 * R) + rrW R (4 * R) / 2 < 1 / 4 := by
  have hR : (100 : ℝ) ≤ R := h.R_ge_hundred_real
  have hRpos : (0 : ℝ) < R := by linarith
  have hs_nat : 1 ≤ 4 * R := by
    have := h.pos_R
    omega
  obtain ⟨_, hr_hi0⟩ := rrR_bounds_exp h (4 * R)
  have hr_hi : rrR R (4 * R) ≤ Real.exp (-4) := by
    have heq : -((4 * R : ℕ) : ℝ) / (R : ℝ) = -4 := by
      push_cast
      field_simp
    rwa [heq] at hr_hi0
  obtain ⟨_, hp_hi0⟩ := rrP_bounds_exp h (4 * R)
  have hp_hi : rrP R (4 * R) ≤ Real.exp (-8) := by
    have heq : -2 * ((4 * R : ℕ) : ℝ) / (R : ℝ) = -8 := by
      push_cast
      field_simp
      ring
    rwa [heq] at hp_hi0
  have hw_hi : rrW R (4 * R) ≤ 4 * Real.exp (-399 / 100) := by
    rw [rrW_eq_mul_rrR_pred]
    have hcoef : ((4 * R : ℕ) : ℝ) / (R : ℝ) = 4 := by
      push_cast
      field_simp
    rw [hcoef]
    obtain ⟨_, hr_pred_hi⟩ := rrR_bounds_exp h (4 * R - 1)
    have hpred_cast : ((4 * R - 1 : ℕ) : ℝ) = 4 * (R : ℝ) - 1 := by
      rw [Nat.cast_sub hs_nat]
      push_cast
      ring
    have hexp_le : -((4 * R - 1 : ℕ) : ℝ) / (R : ℝ) ≤ -399 / 100 := by
      rw [hpred_cast]
      have hid : -(4 * (R : ℝ) - 1) / (R : ℝ) = -4 + 1 / (R : ℝ) := by
        field_simp
        ring
      have hinv : 1 / (R : ℝ) ≤ 1 / 100 := by
        rw [div_le_div_iff₀ hRpos (by norm_num)]
        linarith
      linarith
    have hpred_le : rrR R (4 * R - 1) ≤ Real.exp (-399 / 100) :=
      hr_pred_hi.trans (Real.exp_le_exp.mpr hexp_le)
    linarith
  have hexp4_lt : Real.exp (-4) < (1 / 50 : ℝ) :=
    lt_of_le_of_lt (Real.exp_le_exp.mpr (by norm_num)) exp_neg_399_100_lt
  have hexp8_lt : Real.exp (-8) < (1 / 50 : ℝ) :=
    lt_of_le_of_lt (Real.exp_le_exp.mpr (by norm_num)) exp_neg_399_100_lt
  rw [rrB_apply]
  have hD_coef : 1 - 2 / (D : ℝ) ≤ 1 := by
    have : 0 ≤ 2 / (D : ℝ) := by positivity
    linarith
  have hpD : rrP R (4 * R) / (D : ℝ) ≤ (1 / 50 : ℝ) / 64 := by
    calc rrP R (4 * R) / (D : ℝ)
        = rrP R (4 * R) * (1 / (D : ℝ)) := by ring
      _ ≤ (1 / 50 : ℝ) * (1 / 64) :=
          mul_le_mul (hp_hi.trans hexp8_lt.le) (inv_D_le h) (by positivity) (by norm_num)
      _ = (1 / 50 : ℝ) / 64 := by ring
  have h399 := exp_neg_399_100_lt
  nlinarith [rrR_pos h (4 * R)]

/-- Baseline lower bound at $t = 2R$: $0.12 < b_{2R}$. -/
theorem rrB_two_R_gt_pointOneTwo {R D : ℕ} (h : Assumption1 R D) :
    0.12 < rrB R D (2 * R) := by
  have hR : (100 : ℝ) ≤ R := h.R_ge_hundred_real
  have hRm1 : (0 : ℝ) < (R : ℝ) - 1 := by linarith
  obtain ⟨hr_lo0, _⟩ := rrR_bounds_exp h (2 * R)
  have hr_lo : Real.exp (-200 / 99) ≤ rrR R (2 * R) := by
    have hexp_le : -200 / 99 ≤ -((2 * R : ℕ) : ℝ) / ((R : ℝ) - 1) := by
      push_cast
      have hquot : (R : ℝ) / ((R : ℝ) - 1) ≤ 100 / 99 := R_div_R_sub_one_le h
      have hid : -(2 * (R : ℝ)) / ((R : ℝ) - 1) = -2 * ((R : ℝ) / ((R : ℝ) - 1)) := by ring
      linarith
    exact (Real.exp_le_exp.mpr hexp_le).trans hr_lo0
  rw [rrB_apply]
  have hD_coef := one_sub_two_div_D_ge h
  have hpD : 0 < rrP R (2 * R) / (D : ℝ) := div_pos (rrP_pos h (2 * R)) h.D_pos_real
  have h1 : (0.12 : ℝ) < (31 / 32 : ℝ) * Real.exp (-200 / 99) := by
    linarith [exp_neg_twoHundred_ninetyNinths_gt]
  nlinarith [Real.exp_pos (-200 / 99)]

/-- Baseline lower bound at $t = 2R$: $\xi_0 < b_{2R}$. -/
theorem rrB_two_R_gt_xiZero {R D : ℕ} (h : Assumption1 R D) :
    xiZero < rrB R D (2 * R) := by
  rw [xiZero_def]
  linarith [rrB_two_R_gt_pointOneTwo h]

/-- Envelope upper bound at $t = 10R$: $b_{10R} + w_{10R}/4 < 2 \cdot 10^{-4}$. -/
theorem rrB_add_quarter_rrW_ten_R_lt_two_e_neg_four {R D : ℕ} (h : Assumption1 R D) :
    rrB R D (10 * R) + rrW R (10 * R) / 4 < 2 / 10000 := by
  have hR : (100 : ℝ) ≤ R := h.R_ge_hundred_real
  have hRpos : (0 : ℝ) < R := by linarith
  have hs_nat : 1 ≤ 10 * R := by
    have := h.pos_R
    omega
  obtain ⟨_, hr_hi0⟩ := rrR_bounds_exp h (10 * R)
  have hr_hi : rrR R (10 * R) ≤ Real.exp (-10) := by
    have heq : -((10 * R : ℕ) : ℝ) / (R : ℝ) = -10 := by
      push_cast
      field_simp
    rwa [heq] at hr_hi0
  obtain ⟨_, hp_hi0⟩ := rrP_bounds_exp h (10 * R)
  have hp_hi : rrP R (10 * R) ≤ Real.exp (-20) := by
    have heq : -2 * ((10 * R : ℕ) : ℝ) / (R : ℝ) = -20 := by
      push_cast
      field_simp
      ring
    rwa [heq] at hp_hi0
  have hw_hi : rrW R (10 * R) ≤ 10 * Real.exp (-999 / 100) := by
    rw [rrW_eq_mul_rrR_pred]
    have hcoef : ((10 * R : ℕ) : ℝ) / (R : ℝ) = 10 := by
      push_cast
      field_simp
    rw [hcoef]
    obtain ⟨_, hr_pred_hi⟩ := rrR_bounds_exp h (10 * R - 1)
    have hpred_cast : ((10 * R - 1 : ℕ) : ℝ) = 10 * (R : ℝ) - 1 := by
      rw [Nat.cast_sub hs_nat]
      push_cast
      ring
    have hexp_le : -((10 * R - 1 : ℕ) : ℝ) / (R : ℝ) ≤ -999 / 100 := by
      rw [hpred_cast]
      have hid : -(10 * (R : ℝ) - 1) / (R : ℝ) = -10 + 1 / (R : ℝ) := by
        field_simp
        ring
      have hinv : 1 / (R : ℝ) ≤ 1 / 100 := by
        rw [div_le_div_iff₀ hRpos (by norm_num)]
        linarith
      linarith
    have hpred_le : rrR R (10 * R - 1) ≤ Real.exp (-999 / 100) :=
      hr_pred_hi.trans (Real.exp_le_exp.mpr hexp_le)
    linarith
  have hexp10_lt : Real.exp (-10) < (1 / 18000 : ℝ) :=
    lt_of_le_of_lt (Real.exp_le_exp.mpr (by norm_num)) exp_neg_999_100_lt
  have hexp20_lt : Real.exp (-20) < (1 / 18000 : ℝ) :=
    lt_of_le_of_lt (Real.exp_le_exp.mpr (by norm_num)) exp_neg_999_100_lt
  rw [rrB_apply]
  have hD_coef : 1 - 2 / (D : ℝ) ≤ 1 := by
    have : 0 ≤ 2 / (D : ℝ) := by positivity
    linarith
  have hpD : rrP R (10 * R) / (D : ℝ) ≤ (1 / 18000 : ℝ) / 64 := by
    calc rrP R (10 * R) / (D : ℝ)
        = rrP R (10 * R) * (1 / (D : ℝ)) := by ring
      _ ≤ (1 / 18000 : ℝ) * (1 / 64) :=
          mul_le_mul (hp_hi.trans hexp20_lt.le) (inv_D_le h) (by positivity) (by norm_num)
      _ = (1 / 18000 : ℝ) / 64 := by ring
  have h999 := exp_neg_999_100_lt
  nlinarith [rrR_pos h (10 * R)]

/-- Envelope upper bound at $t = 10R$: $b_{10R} + w_{10R}/4 < \xi_0$. -/
theorem rrB_add_quarter_rrW_ten_R_lt_xiZero {R D : ℕ} (h : Assumption1 R D) :
    rrB R D (10 * R) + rrW R (10 * R) / 4 < xiZero := by
  rw [xiZero_def]
  linarith [rrB_add_quarter_rrW_ten_R_lt_two_e_neg_four h]

end MixingScaleEnvelopeBounds

end Papers.arxiv_2610_10860
