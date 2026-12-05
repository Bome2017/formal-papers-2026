module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anish Gupta, "Edges of the uniform random
   forest of $K_n$ are pairwise negatively correlated for every $n$", arXiv:2609.26134 (v1),
   https://arxiv.org/abs/2609.26134. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_26134.Defs
public import Papers.arxiv_2609_26134.PrescribedForests
public import Papers.arxiv_2609_26134.RationalEnclosures
public import Papers.arxiv_2609_26134.PeelingAndMarking
public import Papers.arxiv_2609_26134.KernelBounds
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Analytic Degree-Square Lower Bound (`\label{sec:degsq}`)

This module formalizes the analytic half of Theorem 6.1 (`\label{thm:D}`, $n \ge 500$) via the
$\varphi$-decomposition (`\label{lem:C1}`), the kept seventeen-term positive block
(`\label{lem:C3}`), and the discarded-block majorant (`\label{lem:C4}`), strictly under standard
Lean axioms.
-/

public section

namespace Papers.arxiv_2609_26134

open scoped BigOperators

private theorem eloRat_eq : eloRat = 82666416490601 / 30411275102208 := by
  norm_num [eloRat_def]

private theorem ehiRat_eq : ehiRat = 64836405090667451 / 23851980472320000 := by
  norm_num [ehiRat_def, eloRat_eq]

private def listIdxSumD (f : ℕ → ℕ → ℚ) : ℕ → List ℕ → ℚ
  | _, [] => 0
  | k, a :: as => f k a + listIdxSumD f (k + 1) as

private theorem listIdxSumD_eq_sum_range (f : ℕ → ℕ → ℚ) (k : ℕ) (as : List ℕ) :
    listIdxSumD f k as = ∑ i ∈ Finset.range as.length, f (k + i) (as.getD i 0) := by
  induction as generalizing k with
  | nil => simp [listIdxSumD]
  | cons a as ih =>
    simp only [listIdxSumD, List.length_cons, Finset.sum_range_succ', ih (k + 1), add_zero,
      List.getD_cons_zero, List.getD_cons_succ]
    rw [add_comm]; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by rw [show k + (i + 1) = k + 1 + i by omega]

private theorem sum_Icc_zero_getD (n : ℕ) (L : List ℕ) (hL : n + 1 ≤ L.length)
    (f : ℕ → ℕ → ℚ) :
    ∑ j ∈ Finset.Icc 0 n, f j (L.getD j 0) = listIdxSumD f 0 (L.take (n + 1)) := by
  rw [listIdxSumD_eq_sum_range, List.length_take, Nat.min_eq_left hL,
    show Finset.Icc 0 n = Finset.range (n + 1) by ext j; simp]
  refine Finset.sum_congr rfl fun j hj ↦ ?_; have hj' := Finset.mem_range.mp hj
  have hlt1 : j < (L.take (n + 1)).length := by rwa [List.length_take, Nat.min_eq_left hL]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt1,
    List.getElem?_eq_getElem (lt_of_lt_of_le hj' hL)]

/-! ### Section 6 parabola sign, kept block, discarded block, and analytic $\mathbf{E}[D_n]$ -/

/-- For $n \ge 3$, the upward parabola $h_n(k) = \tfrac{29}{2} k^2 - 11 n k + 6 n$ is strictly
negative at $k = 1$. -/
theorem degSqParabola_one_lt_zero {n : ℕ} (hn : 3 ≤ n) : degSqParabola n 1 < 0 := by
  rw [degSqParabola_def]; linarith [show (3 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]

/-- Nonnegativity of $h_n(k) = \tfrac{29}{2} k^2 - 11 n k + 6 n$ for $n \ge 1$ and
$k \ge 22 n / 29$. -/
theorem degSqParabola_nonneg_of_ge {n k : ℕ} (hn : 1 ≤ n) (hk : 22 * (n : ℝ) / 29 ≤ (k : ℝ)) :
    0 ≤ degSqParabola n k := by
  rw [degSqParabola_def, show (29 / 2 : ℝ) * (k : ℝ) ^ 2 - 11 * (n : ℝ) * (k : ℝ) + 6 * (n : ℝ) =
      (29 / 2 : ℝ) * ((k : ℝ) - 22 * (n : ℝ) / 29) ^ 2 +
        11 * (n : ℝ) * ((k : ℝ) - 22 * (n : ℝ) / 29) + 6 * (n : ℝ) by ring]
  have hlin : 0 ≤ 11 * (n : ℝ) * ((k : ℝ) - 22 * (n : ℝ) / 29) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hk)
  linarith [sq_nonneg ((k : ℝ) - 22 * (n : ℝ) / 29), show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]

/-- Nonnegativity of $\varphi_k(n)$ for $n \ge 1$, $k \ge 1$, and $k \ge 22 n / 29$. -/
theorem degSqPhi_nonneg_of_ge {n k : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k)
    (hk : 22 * (n : ℝ) / 29 ≤ (k : ℝ)) : 0 ≤ degSqPhi n k := by
  rw [degSqPhi_eq_zpow_mul_parabola hk1]
  exact mul_nonneg (zpow_nonneg (Nat.cast_nonneg k) _) (degSqParabola_nonneg_of_ge hn hk)

/-- Any index $k \ge 1$ with $\varphi_k(n) < 0$ ($n \ge 1$) satisfies $k < 22 n / 29$. -/
theorem lt_threshold_of_degSqPhi_neg {n k : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k)
    (hneg : degSqPhi n k < 0) : (k : ℝ) < 22 * (n : ℝ) / 29 := by
  by_contra hge; push Not at hge
  exact absurd hneg (not_lt.mpr (degSqPhi_nonneg_of_ge hn hk1 hge))

/-- Uniform lower coefficient $\beta_j^{\mathrm{lo}} = \frac{29}{2} - \frac{11 \cdot 500}{500 - j}$
for the kept degree-square block ($0 \le j \le 16$). -/
@[expose]
def lemC3BetaLoRat (j : ℕ) : ℚ := 29 / 2 - (11 * 500 : ℚ) / (500 - (j : ℚ))

theorem lemC3BetaLoRat_def (j : ℕ) :
    lemC3BetaLoRat j = 29 / 2 - (11 * 500 : ℚ) / (500 - (j : ℚ)) := by rfl

/-- Positivity `0 < lemC3BetaLoRat j` for all $0 \le j \le 16$. -/
theorem lemC3BetaLoRat_pos {j : ℕ} (hj : j ≤ 16) : 0 < lemC3BetaLoRat j := by
  rw [lemC3BetaLoRat_def, sub_pos]; have hjq : (j : ℚ) ≤ 16 := by exact_mod_cast hj
  rw [div_lt_iff₀ (by linarith)]; linarith

/-- Separation of the kept block from the negative region: $22 n / 29 < n - 16$ for $n \ge 500$. -/
theorem twentyTwo_mul_div_twentyNine_lt_sub_sixteen {n : ℕ} (hn : 500 ≤ n) :
    (22 * (n : ℝ)) / 29 < ((n - 16 : ℕ) : ℝ) := by
  rw [Nat.cast_sub (by omega : 16 ≤ n)]
  linarith [show (500 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]

/-- Rational lower enclosure $\mathrm{POS}$ for the kept degree-square block ($0 \le j \le 16$) at
$n_1 = 500$. -/
@[expose]
def lemC3PosRat : ℚ :=
  ∑ j ∈ Finset.Icc 0 16, ((smallForestCount j : ℚ) / (j.factorial : ℚ)) * expNegLb (j : ℚ) *
    (1 - (j : ℚ) / 500) ^ ((j : ℤ) - 1) * lemC3BetaLoRat j

theorem lemC3PosRat_def : lemC3PosRat = ∑ j ∈ Finset.Icc 0 16,
    ((smallForestCount j : ℚ) / (j.factorial : ℚ)) * expNegLb (j : ℚ) *
      (1 - (j : ℚ) / 500) ^ ((j : ℤ) - 1) * lemC3BetaLoRat j := by rfl

/-- Certificate `5.69291 ≤ lemC3PosRat`. -/
theorem lemC3PosRat_ge : (569291 / 10 ^ 5 : ℚ) ≤ lemC3PosRat := by
  rw [lemC3PosRat_def]; simp_rw [smallForestCount_def]
  have hlen : 16 + 1 ≤ smallForestTable.length := by rw [smallForestTable_def]; decide
  rw [sum_Icc_zero_getD 16 smallForestTable hlen (fun j a ↦ ((a : ℚ) / (j.factorial : ℚ)) *
    expNegLb (j : ℚ) * (1 - (j : ℚ) / 500) ^ ((j : ℤ) - 1) * lemC3BetaLoRat j),
    smallForestTable_def]
  simp only [List.take_succ_cons, List.take_zero, listIdxSumD,
    lemC3BetaLoRat_def, expNegLb_def, expPosUb_natCast]
  norm_num [ehiRat_eq, floorRat_def, ceilRat_def]

private theorem sub_pow_le_choose_mul_factorial {n j : ℕ} (hjn : j ≤ n - 1) :
    (n - j) ^ j ≤ (n - 1).choose j * j.factorial := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hstep : (n - 1).choose (j + 1) * (j + 1).factorial =
        ((n - 1).choose j * j.factorial) * (n - (j + 1)) := by
      have hc := Nat.choose_succ_right_eq (n - 1) j
      rw [show n - 1 - j = n - (j + 1) by omega] at hc
      rw [Nat.factorial_succ]; nlinarith [hc]
    rw [hstep, pow_succ]
    exact mul_le_mul ((Nat.pow_le_pow_left (by omega) j).trans (ih (by omega)))
      le_rfl (Nat.zero_le _) (Nat.zero_le _)

/-- Lower bound $\sum_{j = 0}^{16} \binom{n - 1}{j} \varphi_{n - j}(n) A(j) \ge
5.69291 \, n^{n - 2}$ for the kept degree-square block ($n \ge 500$). -/
theorem sum_kept_block_ge_pos {n : ℕ} (hn : 500 ≤ n) :
    (n : ℝ) ^ ((n : ℤ) - 2) * (569291 / 10 ^ 5 : ℝ) ≤
      ∑ j ∈ Finset.Icc 0 16, ((n - 1).choose j : ℝ) * degSqPhi n (n - j) * (forestCount j : ℝ) := by
  have hterm : (n : ℝ) ^ ((n : ℤ) - 2) * (lemC3PosRat : ℝ) ≤
      ∑ j ∈ Finset.Icc 0 16, ((n - 1).choose j : ℝ) * degSqPhi n (n - j) * (forestCount j : ℝ) := by
    rw [lemC3PosRat_def]; push_cast; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj16 : j ≤ 16 := (Finset.mem_Icc.mp hj).2; have hnj1 : 1 ≤ n - j := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hnj_pos : (0 : ℝ) < ((n - j : ℕ) : ℝ) := Nat.cast_pos.mpr hnj1
    have hnj_ne : ((n - j : ℕ) : ℝ) ≠ 0 := hnj_pos.ne'
    have hphi_eq : degSqPhi n (n - j) = ((n - j : ℕ) : ℝ) ^ (((n - j : ℕ) : ℤ) - 2) *
        (29 / 2 - 11 * (n : ℝ) / ((n - j : ℕ) : ℝ) + 6 * (n : ℝ) / ((n - j : ℕ) : ℝ) ^ 2) := by
      rw [degSqPhi_eq_zpow_mul_parabola hnj1, degSqParabola_def, show
        ((n - j : ℕ) : ℝ) ^ (((n - j : ℕ) : ℤ) - 2) =
          ((n - j : ℕ) : ℝ) ^ (((n - j : ℕ) : ℤ) - 4) * ((n - j : ℕ) : ℝ) ^ 2 by
        rw [show (((n - j : ℕ) : ℤ) - 2) = (((n - j : ℕ) : ℤ) - 4) + (2 : ℕ) by omega,
          zpow_add₀ hnj_ne, zpow_natCast]]; field_simp
    have hbeta_ge : (lemC3BetaLoRat j : ℝ) ≤
        29 / 2 - 11 * (n : ℝ) / ((n - j : ℕ) : ℝ) + 6 * (n : ℝ) / ((n - j : ℕ) : ℝ) ^ 2 := by
      rw [lemC3BetaLoRat_def]; push_cast
      have h500_le : (500 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hj_r : (j : ℝ) ≤ 16 := by exact_mod_cast hj16
      have hdiv_le : (n : ℝ) / ((n - j : ℕ) : ℝ) ≤ 500 / (500 - (j : ℝ)) := by
        rw [Nat.cast_sub (by omega : j ≤ n), div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith [show (0 : ℝ) ≤ (j : ℝ) by positivity]
      have : 0 ≤ 6 * (n : ℝ) / ((n - j : ℕ) : ℝ) ^ 2 := by positivity
      rw [mul_div_assoc, mul_div_assoc]; linarith
    have hbeta_pos : 0 < (lemC3BetaLoRat j : ℝ) := by exact_mod_cast lemC3BetaLoRat_pos hj16
    have hch_ge : ((n - j : ℕ) : ℝ) ^ j / (j.factorial : ℝ) ≤ ((n - 1).choose j : ℝ) := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos j))]
      exact_mod_cast sub_pow_le_choose_mul_factorial (n := n) (j := j) (by omega)
    have h1j_eq : 1 - (j : ℝ) / (n : ℝ) = ((n - j : ℕ) : ℝ) / (n : ℝ) := by
      rw [Nat.cast_sub (by omega : j ≤ n), sub_div, div_self hn_pos.ne']
    have h1j_pos : 0 < 1 - (j : ℝ) / (n : ℝ) := by rw [h1j_eq]; positivity
    have hpow_comb : ((n - j : ℕ) : ℝ) ^ j * ((n - j : ℕ) : ℝ) ^ (((n - j : ℕ) : ℤ) - 2) =
        (n : ℝ) ^ ((n : ℤ) - 2) * (1 - (j : ℝ) / (n : ℝ)) ^ ((n : ℤ) - 2) := by
      rw [show ((n - j : ℕ) : ℝ) ^ j * ((n - j : ℕ) : ℝ) ^ (((n - j : ℕ) : ℤ) - 2) =
          ((n - j : ℕ) : ℝ) ^ ((n : ℤ) - 2) by
        rw [show ((n : ℤ) - 2) = (j : ℕ) + (((n - j : ℕ) : ℤ) - 2) by omega,
          zpow_add₀ hnj_ne, zpow_natCast],
        h1j_eq, div_zpow, mul_div_cancel₀ _ (zpow_pos hn_pos _).ne']
    have hmain_lb : (expNegLb (j : ℚ) : ℝ) * (1 - (j : ℝ) / 500) ^ ((j : ℤ) - 1) ≤
        (1 - (j : ℝ) / (n : ℝ)) ^ ((n : ℤ) - 2) := by
      rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hj1
      · simpa using expNegLb_le_exp_neg (t := 0) le_rfl
      · have hpart1 : (expNegLb (j : ℚ) : ℝ) ≤ (1 - (j : ℝ) / (n : ℝ)) ^ (n - j - 1) := by
          have hexp_inv : (1 - (j : ℝ) / (n : ℝ))⁻¹ ≤ Real.exp ((j : ℝ) / ((n - j : ℕ) : ℝ)) := by
            rw [show (1 - (j : ℝ) / (n : ℝ))⁻¹ = (j : ℝ) / ((n - j : ℕ) : ℝ) + 1 by
              rw [h1j_eq]; field_simp; rw [Nat.cast_sub (by omega : j ≤ n)]; ring]
            exact Real.add_one_le_exp _
          have hpow_inv : ((1 - (j : ℝ) / (n : ℝ)) ^ (n - j - 1))⁻¹ ≤ Real.exp (j : ℝ) := by
            rw [← inv_pow]; refine (pow_le_pow_left₀ (by positivity) hexp_inv _).trans ?_
            rw [← Real.exp_nat_mul, Real.exp_le_exp, mul_div_assoc']
            have hle : ((n - j - 1 : ℕ) : ℝ) ≤ ((n - j : ℕ) : ℝ) := by
              exact_mod_cast (by omega : n - j - 1 ≤ n - j)
            exact (div_le_iff₀ hnj_pos).mpr
              ((mul_le_mul_of_nonneg_right hle (by positivity)).trans_eq (mul_comm _ _))
          have hlb : (expNegLb (j : ℚ) : ℝ) ≤ Real.exp (-(j : ℝ)) := by
            simpa using expNegLb_le_exp_neg (Nat.cast_nonneg j)
          refine hlb.trans ?_
          rw [Real.exp_neg, ← inv_inv ((1 - (j : ℝ) / (n : ℝ)) ^ (n - j - 1))]
          exact inv_anti₀ (by positivity) hpow_inv
        have h500_le : (500 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hj_r : (j : ℝ) ≤ 16 := by exact_mod_cast hj16
        have hpart2 : (1 - (j : ℝ) / 500) ^ ((j : ℤ) - 1) ≤ (1 - (j : ℝ) / (n : ℝ)) ^ (j - 1) := by
          rw [show ((j : ℤ) - 1) = ((j - 1 : ℕ) : ℤ) by omega, zpow_natCast]
          have := div_le_div_of_nonneg_left (by positivity : 0 ≤ (j : ℝ)) (by norm_num) h500_le
          exact pow_le_pow_left₀ (by linarith) (by linarith) _
        rw [show (1 - (j : ℝ) / (n : ℝ)) ^ ((n : ℤ) - 2) =
            (1 - (j : ℝ) / (n : ℝ)) ^ (n - j - 1) * (1 - (j : ℝ) / (n : ℝ)) ^ (j - 1) by
          rw [show ((n : ℤ) - 2) = ((n - j - 1 : ℕ) : ℤ) + ((j - 1 : ℕ) : ℤ) by omega,
            zpow_add₀ h1j_pos.ne', zpow_natCast, zpow_natCast]]
        exact mul_le_mul hpart1 hpart2 (zpow_nonneg (by linarith) _) (pow_nonneg h1j_pos.le _)
    have hfac1 : (n : ℝ) ^ ((n : ℤ) - 2) *
        ((expNegLb (j : ℚ) : ℝ) * (1 - (j : ℝ) / 500) ^ ((j : ℤ) - 1)) ≤
        ((n - j : ℕ) : ℝ) ^ j * ((n - j : ℕ) : ℝ) ^ (((n - j : ℕ) : ℤ) - 2) := by
      rw [hpow_comb]; exact mul_le_mul_of_nonneg_left hmain_lb (zpow_nonneg hn_pos.le _)
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfac1 hbeta_pos.le)
      (by positivity : 0 ≤ (forestCount j : ℝ) / (j.factorial : ℝ))
    have hL : (n : ℝ) ^ ((n : ℤ) - 2) * ((smallForestCount j : ℝ) / (j.factorial : ℝ) *
        (expNegLb (j : ℚ) : ℝ) * (1 - (j : ℝ) / 500) ^ ((j : ℤ) - 1) * (lemC3BetaLoRat j : ℝ)) =
        (n : ℝ) ^ ((n : ℤ) - 2) * ((expNegLb (j : ℚ) : ℝ) * (1 - (j : ℝ) / 500) ^ ((j : ℤ) - 1)) *
          (lemC3BetaLoRat j : ℝ) * ((forestCount j : ℝ) / (j.factorial : ℝ)) := by
      rw [← smallForestCount_eq (by omega : j ≤ 60)]; ring
    have h1 := mul_le_mul hch_ge
      (mul_le_mul_of_nonneg_left hbeta_ge (zpow_nonneg hnj_pos.le (((n - j : ℕ) : ℤ) - 2)))
      (mul_nonneg (zpow_nonneg hnj_pos.le (((n - j : ℕ) : ℤ) - 2)) hbeta_pos.le) (by positivity)
    have h2 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (forestCount j))
    have hR1 : ((n - j : ℕ) : ℝ) ^ j * ((n - j : ℕ) : ℝ) ^ (((n - j : ℕ) : ℤ) - 2) *
        (lemC3BetaLoRat j : ℝ) * ((forestCount j : ℝ) / (j.factorial : ℝ)) =
        (((n - j : ℕ) : ℝ) ^ j / (j.factorial : ℝ)) * (((n - j : ℕ) : ℝ) ^
          (((n - j : ℕ) : ℤ) - 2) * (lemC3BetaLoRat j : ℝ)) * (forestCount j : ℝ) := by ring
    have hR2 : (((n - 1).choose j : ℝ) * (((n - j : ℕ) : ℝ) ^ (((n - j : ℕ) : ℤ) - 2) *
        (29 / 2 - 11 * (n : ℝ) / ((n - j : ℕ) : ℝ) + 6 * (n : ℝ) / ((n - j : ℕ) : ℝ) ^ 2))) *
          (forestCount j : ℝ) =
        ((n - 1).choose j : ℝ) * degSqPhi n (n - j) * (forestCount j : ℝ) := by rw [hphi_eq]
    exact hL.le.trans (hmul.trans (hR1.le.trans (h2.trans hR2.le)))
  have hrat : ((569291 / 10 ^ 5 : ℚ) : ℝ) ≤ (lemC3PosRat : ℝ) := by exact_mod_cast lemC3PosRat_ge
  push_cast at hrat
  exact (mul_le_mul_of_nonneg_left hrat (zpow_nonneg (Nat.cast_nonneg n) _)).trans hterm

private theorem choose_sub_one_le_pow_div_factorial (n k : ℕ) :
    ((n - 1).choose (k - 1) : ℝ) ≤ (n : ℝ) ^ (k - 1) / ((k - 1).factorial : ℝ) := by
  have hnat : (n - 1).choose (k - 1) * (k - 1).factorial ≤ n ^ (k - 1) := by
    induction (k - 1) with
    | zero => simp
    | succ r ih =>
      rw [show (n - 1).choose (r + 1) * (r + 1).factorial =
          ((n - 1).choose r * r.factorial) * (n - 1 - r) by
        rw [Nat.factorial_succ, ← mul_assoc, Nat.choose_succ_right_eq]; ring, pow_succ]
      exact mul_le_mul ih ((Nat.sub_le _ _).trans (Nat.sub_le _ _)) (Nat.zero_le _) (Nat.zero_le _)
  rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos (k - 1)))]; exact_mod_cast hnat

private theorem card_finset_real_interval_le {S : Finset ℕ} {a b : ℝ} (hab : a ≤ b)
    (hS : ∀ k ∈ S, a < (k : ℝ) ∧ (k : ℝ) ≤ b) : (S.card : ℝ) ≤ b - a + 1 := by
  by_cases hne : S.Nonempty
  · have hmin := S.min'_mem hne; have hmax := S.max'_mem hne
    have hle : S.min' hne ≤ S.max' hne := S.min'_le _ hmax
    have hsub : S ⊆ Finset.Icc (S.min' hne) (S.max' hne) := fun k hk ↦
      Finset.mem_Icc.mpr ⟨S.min'_le k hk, S.le_max' k hk⟩
    have hcard : S.card ≤ S.max' hne - S.min' hne + 1 :=
      (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
    have h1 : ((S.card : ℕ) : ℝ) ≤ ((S.max' hne - S.min' hne + 1 : ℕ) : ℝ) := by
      exact_mod_cast hcard
    rw [Nat.cast_add, Nat.cast_sub hle, Nat.cast_one] at h1
    linarith [(hS _ hmin).1, (hS _ hmax).2]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]; linarith

private theorem discarded_mid_far_term_bound (hU : ∀ m, 81 ≤ m → normForestCount m ≤ 17 / 10)
    {n k : ℕ} (hn : 500 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n - 1)
    (hk_neg : (k : ℝ) < 22 * (n : ℝ) / 29) (hneg : degSqPhi n k < 0) :
    ((n - 1).choose (k - 1) : ℝ) * |degSqPhi n k| * (forestCount (n - k) : ℝ) ≤
      (n : ℝ) ^ ((n : ℤ) - 2) * ((11 * (17 / 10 : ℝ) / Real.sqrt (2 * Real.pi)) *
        ((n : ℝ) ^ (5 / 2 : ℝ) / ((k : ℝ) ^ (5 / 2 : ℝ) * ((n - k : ℕ) : ℝ) ^ (5 / 2 : ℝ)))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hnk_ge : 81 ≤ n - k := by
    have : 29 * k < 22 * n := by exact_mod_cast (by linarith : (29 : ℝ) * (k : ℝ) < 22 * (n : ℝ))
    omega
  have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hphi_abs : |degSqPhi n k| ≤ 11 * (n : ℝ) * (k : ℝ) ^ ((k : ℤ) - 3) := by
    rw [abs_of_neg hneg, degSqPhi_eq_zpow_mul_parabola hk1, degSqParabola_def, ← mul_neg]
    have hpow : (k : ℝ) ^ ((k : ℤ) - 4) * (11 * (n : ℝ) * (k : ℝ)) =
        11 * (n : ℝ) * (k : ℝ) ^ ((k : ℤ) - 3) := by
      rw [show ((k : ℤ) - 3) = ((k : ℤ) - 4) + 1 by omega, zpow_add_one₀ hk_pos.ne']; ring
    exact (mul_le_mul_of_nonneg_left (by linarith [sq_nonneg (k : ℝ), hn_pos])
      (zpow_nonneg hk_pos.le _)).trans hpow.le
  have hchoose_r : ((n - 1).choose (k - 1) : ℝ) * (n : ℝ) = (k : ℝ) * (n.choose k : ℝ) := by
    have hc : n * (n - 1).choose (k - 1) = k * n.choose k := by
      have h := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.sub_add_cancel hk1] at h; linarith
    have h : ((n * (n - 1).choose (k - 1) : ℕ) : ℝ) = ((k * n.choose k : ℕ) : ℝ) := by
      exact_mod_cast hc
    push_cast at h; linarith
  have hA_le : (forestCount (n - k) : ℝ) ≤
      (17 / 10 : ℝ) * ((n - k : ℕ) : ℝ) ^ (((n - k : ℕ) : ℤ) - 2) := by
    rw [forestCount_eq_normForestCount_mul (by omega : 1 ≤ n - k)]
    exact mul_le_mul_of_nonneg_right (hU (n - k) hnk_ge) (zpow_nonneg hnk_pos.le _)
  have h1 : ((n - 1).choose (k - 1) : ℝ) * |degSqPhi n k| ≤
      11 * (n.choose k : ℝ) * (k : ℝ) ^ ((k : ℤ) - 2) := by
    calc ((n - 1).choose (k - 1) : ℝ) * |degSqPhi n k|
        ≤ ((n - 1).choose (k - 1) : ℝ) * (11 * (n : ℝ) * (k : ℝ) ^ ((k : ℤ) - 3)) :=
          mul_le_mul_of_nonneg_left hphi_abs (Nat.cast_nonneg _)
      _ = 11 * (n.choose k : ℝ) * ((k : ℝ) ^ ((k : ℤ) - 3) * (k : ℝ)) := by
          linear_combination 11 * (k : ℝ) ^ ((k : ℤ) - 3) * hchoose_r
      _ = 11 * (n.choose k : ℝ) * (k : ℝ) ^ ((k : ℤ) - 2) := by
          rw [← zpow_add_one₀ hk_pos.ne', show ((k : ℤ) - 2) = ((k : ℤ) - 3) + 1 by omega]
  have hcomb : ((n - 1).choose (k - 1) : ℝ) * |degSqPhi n k| * (forestCount (n - k) : ℝ) ≤
      11 * (17 / 10 : ℝ) * (n.choose k : ℝ) * (k : ℝ) ^ ((k : ℤ) - 2) *
        ((n - k : ℕ) : ℝ) ^ (((n - k : ℕ) : ℤ) - 2) :=
    (mul_le_mul h1 hA_le (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring)
  have hst_mul : 11 * (17 / 10 : ℝ) * (n.choose k : ℝ) * (k : ℝ) ^ ((k : ℤ) - 2) *
      ((n - k : ℕ) : ℝ) ^ (((n - k : ℕ) : ℤ) - 2) ≤
      11 * (17 / 10 : ℝ) * ((n : ℝ) ^ ((n : ℝ) + 1 / 2) / (Real.sqrt (2 * Real.pi) *
        (k : ℝ) ^ ((k : ℝ) + 1 / 2) * ((n - k : ℕ) : ℝ) ^ (((n - k : ℕ) : ℝ) + 1 / 2))) *
          (k : ℝ) ^ ((k : ℤ) - 2) * ((n - k : ℕ) : ℝ) ^ (((n - k : ℕ) : ℤ) - 2) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (choose_le_stirling hk1 hkn) (by positivity))
      (zpow_nonneg hk_pos.le _)) (zpow_nonneg hnk_pos.le _)
  refine hcomb.trans (hst_mul.trans_eq ?_)
  have hn_split : (n : ℝ) ^ ((n : ℝ) + 1 / 2) =
      (n : ℝ) ^ ((n : ℤ) - 2) * (n : ℝ) ^ (5 / 2 : ℝ) := by
    rw [← Real.rpow_intCast (n : ℝ) ((n : ℤ) - 2), ← Real.rpow_add hn_pos]; congr 1; push_cast; ring
  have hk_split : (k : ℝ) ^ ((k : ℝ) + 1 / 2) =
      (k : ℝ) ^ (5 / 2 : ℝ) * (k : ℝ) ^ ((k : ℤ) - 2) := by
    rw [← Real.rpow_intCast (k : ℝ) ((k : ℤ) - 2), ← Real.rpow_add hk_pos]; congr 1; push_cast; ring
  have hnk_split : ((n - k : ℕ) : ℝ) ^ (((n - k : ℕ) : ℝ) + 1 / 2) =
      ((n - k : ℕ) : ℝ) ^ (5 / 2 : ℝ) * ((n - k : ℕ) : ℝ) ^ (((n - k : ℕ) : ℤ) - 2) := by
    rw [← Real.rpow_intCast ((n - k : ℕ) : ℝ) (((n - k : ℕ) : ℤ) - 2), ← Real.rpow_add hnk_pos]
    congr 1; push_cast; ring
  rw [hn_split, hk_split, hnk_split]; have : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
  have : (k : ℝ) ^ ((k : ℤ) - 2) ≠ 0 := (zpow_pos hk_pos _).ne'
  have : ((n - k : ℕ) : ℝ) ^ (((n - k : ℕ) : ℤ) - 2) ≠ 0 := (zpow_pos hnk_pos _).ne'
  field_simp

private theorem discarded_mid_range_bound
    (hU : ∀ m, 81 ≤ m → normForestCount m ≤ 17 / 10)
    {n a b : ℕ} (hn : 500 ≤ n) (ha : 1 ≤ a) (hb : b ≤ n / 2)
    (q : ℚ) (hq_pos : 0 < (q : ℝ)) (hnq : (n : ℝ) / ((n - b : ℕ) : ℝ) ≤ (q : ℝ)) :
    ∑ k ∈ ((Finset.Icc 1 n).filter (fun k ↦ degSqPhi n k < 0)).filter
        (fun k ↦ a < k ∧ k ≤ b),
      ((n - 1).choose (k - 1) : ℝ) * |degSqPhi n k| * (forestCount (n - k) : ℝ) ≤
      (n : ℝ) ^ ((n : ℤ) - 2) * ((11 * (17 / 10 : ℝ) / Real.sqrt (2 * Real.pi)) *
        (q : ℝ) ^ (5 / 2 : ℝ) * ∑ k ∈ Finset.Ioc a b, (k : ℝ) ^ (-5 / 2 : ℝ)) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let T := ((Finset.Icc 1 n).filter (fun k ↦ degSqPhi n k < 0)).filter (fun k ↦ a < k ∧ k ≤ b)
  have hterm : ∀ k ∈ T, ((n - 1).choose (k - 1) : ℝ) * |degSqPhi n k| * (forestCount (n - k) : ℝ) ≤
      (n : ℝ) ^ ((n : ℤ) - 2) * (((11 * (17 / 10 : ℝ) / Real.sqrt (2 * Real.pi)) *
        (q : ℝ) ^ (5 / 2 : ℝ)) * (k : ℝ) ^ (-5 / 2 : ℝ)) := fun k hk ↦ by
    obtain ⟨hk_s, ha_k, hk_b⟩ := Finset.mem_filter.mp hk
    have hneg : degSqPhi n k < 0 := (Finset.mem_filter.mp hk_s).2
    have hk1 : 1 ≤ k := by omega
    have hbound := discarded_mid_far_term_bound hU hn hk1 (by omega)
      (lt_threshold_of_degSqPhi_neg (by omega) hk1 hneg) hneg
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hnq_k : (n : ℝ) / ((n - k : ℕ) : ℝ) ≤ (q : ℝ) :=
      (div_le_div_of_nonneg_left hn_pos.le (Nat.cast_pos.mpr (by omega))
        (by exact_mod_cast (by omega : n - b ≤ n - k))).trans hnq
    have hrpow : (n : ℝ) ^ (5 / 2 : ℝ) / ((k : ℝ) ^ (5 / 2 : ℝ) * ((n - k : ℕ) : ℝ) ^ (5 / 2 : ℝ)) ≤
        (q : ℝ) ^ (5 / 2 : ℝ) * (k : ℝ) ^ (-5 / 2 : ℝ) := by
      rw [show (n : ℝ) ^ (5 / 2 : ℝ) / ((k : ℝ) ^ (5 / 2 : ℝ) * ((n - k : ℕ) : ℝ) ^ (5 / 2 : ℝ)) =
          ((n : ℝ) / ((n - k : ℕ) : ℝ)) ^ (5 / 2 : ℝ) * (k : ℝ) ^ (-5 / 2 : ℝ) by
        rw [Real.div_rpow hn_pos.le hnk_pos.le,
          show (-5 / 2 : ℝ) = -(5 / 2 : ℝ) by norm_num, Real.rpow_neg hk_pos.le]; ring]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (by positivity) hnq_k (by norm_num)) (by positivity)
    exact hbound.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrpow (by positivity))
      (zpow_nonneg hn_pos.le _)).trans_eq (by ring))
  have hs1 := Finset.sum_le_sum hterm
  have hs2 : ∑ k ∈ T, (n : ℝ) ^ ((n : ℤ) - 2) * (((11 * (17 / 10 : ℝ) / Real.sqrt (2 * Real.pi)) *
      (q : ℝ) ^ (5 / 2 : ℝ)) * (k : ℝ) ^ (-5 / 2 : ℝ)) ≤
      ∑ k ∈ Finset.Ioc a b, (n : ℝ) ^ ((n : ℤ) - 2) * (((11 * (17 / 10 : ℝ) /
        Real.sqrt (2 * Real.pi)) * (q : ℝ) ^ (5 / 2 : ℝ)) * (k : ℝ) ^ (-5 / 2 : ℝ)) :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun k hk ↦ Finset.mem_Ioc.mpr (Finset.mem_filter.mp hk).2) fun _ _ _ ↦ by positivity
  simp_rw [← Finset.mul_sum] at hs1 hs2
  exact (hs1.trans hs2).trans_eq (by ring)

private theorem discarded_far_range_bound
    (hU : ∀ m, 81 ≤ m → normForestCount m ≤ 17 / 10)
    {n : ℕ} (hn : 500 ≤ n) (c : ℚ) (hc_pos : 0 < (c : ℝ)) (α β : ℝ)
    (hab : α ≤ β) (hβ : β < 1) (hc_bound : (1 : ℝ) / (c : ℝ) ≤ α * (1 - β)) :
    ∑ k ∈ ((Finset.Icc 1 n).filter (fun k ↦ degSqPhi n k < 0)).filter
        (fun k : ℕ ↦ (n : ℝ) * α < (k : ℝ) ∧ (k : ℝ) ≤ (n : ℝ) * β),
      ((n - 1).choose (k - 1) : ℝ) * |degSqPhi n k| * (forestCount (n - k) : ℝ) ≤
      (n : ℝ) ^ ((n : ℤ) - 2) * (((11 * (17 / 10 : ℝ) / Real.sqrt (2 * Real.pi)) /
        (500 : ℝ) ^ (3 / 2 : ℝ)) * ((c : ℝ) ^ (5 / 2 : ℝ) * (β - α + 1 / 500))) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_r : (500 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  let T := ((Finset.Icc 1 n).filter (fun k ↦ degSqPhi n k < 0)).filter
    (fun k : ℕ ↦ (n : ℝ) * α < (k : ℝ) ∧ (k : ℝ) ≤ (n : ℝ) * β)
  have hpt : ∀ k ∈ T, ((n - 1).choose (k - 1) : ℝ) * |degSqPhi n k| * (forestCount (n - k) : ℝ) ≤
      (n : ℝ) ^ ((n : ℤ) - 2) * ((11 * (17 / 10 : ℝ) / Real.sqrt (2 * Real.pi)) *
        (c : ℝ) ^ (5 / 2 : ℝ) * (n : ℝ) ^ (-5 / 2 : ℝ)) := fun k hk ↦ by
    obtain ⟨hk_s, hka, hkb⟩ := Finset.mem_filter.mp hk
    obtain ⟨hk_icc, hneg⟩ := Finset.mem_filter.mp hk_s
    obtain ⟨hk1, hkn_le⟩ := Finset.mem_Icc.mp hk_icc
    have hk_neg := lt_threshold_of_degSqPhi_neg (by omega) hk1 hneg
    have hkn : k ≤ n - 1 := by
      have : 29 * k < 22 * n := by exact_mod_cast (by linarith : (29 : ℝ) * (k : ℝ) < 22 * (n : ℝ))
      omega
    have hbound := discarded_mid_far_term_bound hU hn hk1 hkn hk_neg hneg
    have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hprod_pos : 0 < (k : ℝ) * ((n - k : ℕ) : ℝ) := mul_pos (Nat.cast_pos.mpr hk1) hnk_pos
    have hnk_lo : (n : ℝ) * (1 - β) ≤ ((n - k : ℕ) : ℝ) := by rw [Nat.cast_sub hkn_le]; linarith
    have hknk : (n : ℝ) ^ 2 / (c : ℝ) ≤ (k : ℝ) * ((n - k : ℕ) : ℝ) := by
      have h1 : (n : ℝ) ^ 2 / (c : ℝ) ≤ ((n : ℝ) * α) * ((n : ℝ) * (1 - β)) := by
        rw [div_eq_mul_one_div]
        exact (mul_le_mul_of_nonneg_left hc_bound (sq_nonneg (n : ℝ))).trans_eq (by ring)
      exact h1.trans (mul_le_mul hka.le hnk_lo (mul_nonneg hn_pos.le (sub_nonneg.mpr hβ.le))
        (Nat.cast_nonneg k))
    have hbase : (n : ℝ) / ((k : ℝ) * ((n - k : ℕ) : ℝ)) ≤ (c : ℝ) / (n : ℝ) := by
      rw [div_le_div_iff₀ hprod_pos hn_pos]
      nlinarith [(div_le_iff₀ hc_pos).mp hknk, show (n : ℝ) ^ 2 = (n : ℝ) * (n : ℝ) by ring]
    have h5 := Real.rpow_le_rpow (by positivity) hbase (by norm_num : (0 : ℝ) ≤ 5 / 2)
    rw [Real.div_rpow hn_pos.le hprod_pos.le, Real.mul_rpow (Nat.cast_nonneg k) hnk_pos.le,
      Real.div_rpow hc_pos.le hn_pos.le, div_eq_mul_inv, div_eq_mul_inv] at h5
    have h5' : (n : ℝ) ^ (5 / 2 : ℝ) * ((k : ℝ) ^ (5 / 2 : ℝ) * ((n - k : ℕ) : ℝ) ^ (5 / 2 : ℝ))⁻¹ ≤
        (c : ℝ) ^ (5 / 2 : ℝ) * (n : ℝ) ^ (-5 / 2 : ℝ) := by
      refine h5.trans_eq ?_
      rw [div_eq_mul_inv, show (-5 / 2 : ℝ) = -(5 / 2 : ℝ) by norm_num, Real.rpow_neg hn_pos.le]
      norm_num
    rw [← div_eq_mul_inv] at h5'
    exact hbound.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5' (by positivity))
      (zpow_nonneg hn_pos.le _)).trans_eq (by ring))
  have hsum1 : ∑ k ∈ T, ((n - 1).choose (k - 1) : ℝ) * |degSqPhi n k| * (forestCount (n - k) : ℝ) ≤
      (n : ℝ) ^ ((n : ℤ) - 2) * ((11 * (17 / 10 : ℝ) / Real.sqrt (2 * Real.pi)) *
        (c : ℝ) ^ (5 / 2 : ℝ) * ((T.card : ℝ) * (n : ℝ) ^ (-5 / 2 : ℝ))) :=
    (Finset.sum_le_sum hpt).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]; ring)
  have hc := card_finset_real_interval_le (S := T) (a := (n : ℝ) * α) (b := (n : ℝ) * β)
    (mul_le_mul_of_nonneg_left hab hn_pos.le) fun k hk ↦ (Finset.mem_filter.mp hk).2
  have hnp : (n : ℝ) * (n : ℝ) ^ (-5 / 2 : ℝ) = (n : ℝ) ^ (-3 / 2 : ℝ) := by
    conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hn_pos]; norm_num
  have hn_neg32 : (n : ℝ) ^ (-3 / 2 : ℝ) ≤ 1 / (500 : ℝ) ^ (3 / 2 : ℝ) := by
    rw [show (-3 / 2 : ℝ) = -(3 / 2 : ℝ) by norm_num, Real.rpow_neg hn_pos.le, ← one_div]
    exact one_div_le_one_div_of_le (by positivity)
      (Real.rpow_le_rpow (by norm_num) hn_r (by norm_num))
  have hcard_le : (T.card : ℝ) * (n : ℝ) ^ (-5 / 2 : ℝ) ≤
      (β - α + 1 / 500) / (500 : ℝ) ^ (3 / 2 : ℝ) := by
    have h1 : (T.card : ℝ) * (n : ℝ) ^ (-5 / 2 : ℝ) ≤
        ((n : ℝ) * (β - α) + 1) * (n : ℝ) ^ (-5 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hrew : ((n : ℝ) * (β - α) + 1) * (n : ℝ) ^ (-5 / 2 : ℝ) =
        (β - α + 1 / (n : ℝ)) * (n : ℝ) ^ (-3 / 2 : ℝ) := by
      rw [show ((n : ℝ) * (β - α) + 1) * (n : ℝ) ^ (-5 / 2 : ℝ) =
          (β - α) * ((n : ℝ) * (n : ℝ) ^ (-5 / 2 : ℝ)) + (n : ℝ) ^ (-5 / 2 : ℝ) by ring,
        hnp, show (n : ℝ) ^ (-5 / 2 : ℝ) = (1 / (n : ℝ)) * (n : ℝ) ^ (-3 / 2 : ℝ) by
          rw [← hnp]; field_simp]; ring
    have hinv_n : 1 / (n : ℝ) ≤ 1 / 500 := one_div_le_one_div_of_le (by norm_num) hn_r
    have h2 := mul_le_mul (by linarith : β - α + 1 / (n : ℝ) ≤ β - α + 1 / 500)
      hn_neg32 (by positivity) (by linarith)
    exact h1.trans (hrew.trans_le (h2.trans_eq (mul_one_div _ _)))
  exact hsum1.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcard_le (by positivity))
    (zpow_nonneg hn_pos.le _)).trans_eq (by ring))

private theorem sum_filter_split_step {S : Finset ℕ} (p q : ℕ → Prop)
    [DecidablePred p] [DecidablePred q] (f : ℕ → ℝ) (himp : ∀ k ∈ S, p k → q k) :
    ∑ k ∈ S.filter q, f k =
      ∑ k ∈ S.filter p, f k + ∑ k ∈ S.filter (fun k ↦ ¬ p k ∧ q k), f k := by
  have hs := (Finset.sum_filter_add_sum_filter_not (S.filter q) p f).symm
  rw [Finset.filter_filter, Finset.filter_filter] at hs; rw [hs]; congr 1
  · congr 1; ext k; simp only [Finset.mem_filter]
    exact ⟨fun ⟨hk, _, hp⟩ ↦ ⟨hk, hp⟩, fun ⟨hk, hp⟩ ↦ ⟨hk, himp k hk hp, hp⟩⟩
  · congr 1; ext k; simp only [Finset.mem_filter, and_comm]

private theorem sum_filter_split_neg (S : Finset ℕ) (n : ℕ) (hn : 500 ≤ n)
    (hS : ∀ k ∈ S, (k : ℝ) ≤ (n : ℝ) * (22 / 29)) (f : ℕ → ℝ) :
    ∑ k ∈ S, f k =
      ∑ k ∈ S.filter (fun k ↦ k ≤ 30), f k + ∑ k ∈ S.filter (fun k ↦ 30 < k ∧ k ≤ 60), f k +
      ∑ k ∈ S.filter (fun k ↦ 60 < k ∧ k ≤ 100), f k +
      ∑ k ∈ S.filter (fun k ↦ 100 < k ∧ k ≤ n / 2), f k +
      ∑ k ∈ S.filter (fun k : ℕ ↦ (n : ℝ) * (1 / 2) < (k : ℝ) ∧ (k : ℝ) ≤ (n : ℝ) * (3 / 5)), f k +
      ∑ k ∈ S.filter (fun k : ℕ ↦ (n : ℝ) * (3 / 5) < (k : ℝ) ∧ (k : ℝ) ≤ (n : ℝ) * (7 / 10)), f k +
      ∑ k ∈ S.filter (fun k : ℕ ↦ (n : ℝ) * (7 / 10) < (k : ℝ) ∧ (k : ℝ) ≤ (n : ℝ) * (22 / 29)),
        f k := by
  classical
  have hn_r : (500 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hs0 : ∑ k ∈ S, f k =
      ∑ k ∈ S.filter (fun k ↦ k ≤ 30), f k + ∑ k ∈ S.filter (fun k ↦ 30 < k), f k := by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun k ↦ k ≤ 30) f]; simp only [not_le]
  have hs1 := sum_filter_split_step (S := S) (fun k ↦ 30 < k ∧ k ≤ 60) (fun k ↦ 30 < k) f
    (fun _ _ h ↦ h.1)
  have hs2 := sum_filter_split_step (S := S) (fun k ↦ 60 < k ∧ k ≤ 100) (fun k ↦ 60 < k) f
    (fun _ _ h ↦ h.1)
  have hs3 := sum_filter_split_step (S := S) (fun k ↦ 100 < k ∧ k ≤ n / 2) (fun k ↦ 100 < k) f
    (fun _ _ h ↦ h.1)
  have hs4 := sum_filter_split_step (S := S)
    (fun k : ℕ ↦ (n : ℝ) * (1 / 2) < (k : ℝ) ∧ (k : ℝ) ≤ (n : ℝ) * (3 / 5))
    (fun k : ℕ ↦ (n : ℝ) * (1 / 2) < (k : ℝ)) f (fun _ _ h ↦ h.1)
  have hs5 := sum_filter_split_step (S := S)
    (fun k : ℕ ↦ (n : ℝ) * (3 / 5) < (k : ℝ) ∧ (k : ℝ) ≤ (n : ℝ) * (7 / 10))
    (fun k : ℕ ↦ (n : ℝ) * (3 / 5) < (k : ℝ)) f (fun _ _ h ↦ h.1)
  have r1 : S.filter (fun k ↦ ¬ (30 < k ∧ k ≤ 60) ∧ 30 < k) = S.filter (fun k ↦ 60 < k) := by
    ext k; simp only [Finset.mem_filter]
    exact ⟨fun ⟨hk, h, h30⟩ ↦ ⟨hk, by by_contra hle; exact h ⟨h30, not_lt.mp hle⟩⟩,
      fun ⟨hk, h60⟩ ↦ ⟨hk, fun h ↦ by omega, by omega⟩⟩
  have r2 : S.filter (fun k ↦ ¬ (60 < k ∧ k ≤ 100) ∧ 60 < k) = S.filter (fun k ↦ 100 < k) := by
    ext k; simp only [Finset.mem_filter]
    exact ⟨fun ⟨hk, h, h60⟩ ↦ ⟨hk, by by_contra hle; exact h ⟨h60, not_lt.mp hle⟩⟩,
      fun ⟨hk, h100⟩ ↦ ⟨hk, fun h ↦ by omega, by omega⟩⟩
  have r3 : S.filter (fun k ↦ ¬ (100 < k ∧ k ≤ n / 2) ∧ 100 < k) =
      S.filter (fun k : ℕ ↦ (n : ℝ) * (1 / 2) < (k : ℝ)) := by
    ext k; simp only [Finset.mem_filter, not_and, not_le]; constructor
    · rintro ⟨hk, hnot, h100⟩
      have hnk : n < 2 * k := by have := hnot h100; omega
      exact ⟨hk, by linarith [show (n : ℝ) < 2 * (k : ℝ) by exact_mod_cast hnk]⟩
    · rintro ⟨hk, hgt⟩
      have hgt250 : 250 < k := by exact_mod_cast (by linarith : (250 : ℝ) < (k : ℝ))
      have : n / 2 < k := by
        by_contra hle; rw [not_lt] at hle
        linarith [show 2 * (k : ℝ) ≤ (n : ℝ) by exact_mod_cast (by omega : 2 * k ≤ n)]
      exact ⟨hk, fun _ ↦ this, by omega⟩
  have r4 : S.filter (fun k : ℕ ↦ ¬ ((n : ℝ) * (1 / 2) < (k : ℝ) ∧ (k : ℝ) ≤ (n : ℝ) * (3 / 5)) ∧
        (n : ℝ) * (1 / 2) < (k : ℝ)) = S.filter (fun k : ℕ ↦ (n : ℝ) * (3 / 5) < (k : ℝ)) := by
    ext k; simp only [Finset.mem_filter, not_and, not_le]
    exact ⟨fun ⟨hk, h, hgt⟩ ↦ ⟨hk, h hgt⟩, fun ⟨hk, hgt⟩ ↦ ⟨hk, fun _ ↦ hgt, by linarith⟩⟩
  have r5 : S.filter (fun k : ℕ ↦ ¬ ((n : ℝ) * (3 / 5) < (k : ℝ) ∧ (k : ℝ) ≤ (n : ℝ) * (7 / 10)) ∧
        (n : ℝ) * (3 / 5) < (k : ℝ)) =
      S.filter (fun k : ℕ ↦ (n : ℝ) * (7 / 10) < (k : ℝ) ∧ (k : ℝ) ≤ (n : ℝ) * (22 / 29)) := by
    ext k; simp only [Finset.mem_filter, not_and, not_le]
    exact ⟨fun ⟨hk, h, hgt⟩ ↦ ⟨hk, h hgt, hS k hk⟩,
      fun ⟨hk, hgt, _⟩ ↦ ⟨hk, fun _ ↦ hgt, by linarith⟩⟩
  rw [r1] at hs1; rw [r2] at hs2; rw [r3] at hs3; rw [r4] at hs4; rw [r5] at hs5
  linarith [hs0, hs1, hs2, hs3, hs4, hs5]

/-- Upper bound $\sum_{k : \varphi_k(n) < 0} \binom{n - 1}{k - 1} |\varphi_k(n)| A(n - k) \le
5.37050 \, n^{n - 2}$ for the discarded degree-square block ($n \ge 500$). -/
theorem sum_discarded_neg_le_neg (hU : ∀ m, 81 ≤ m → normForestCount m ≤ 17 / 10)
    {n : ℕ} (hn : 500 ≤ n) :
    (∑ k ∈ (Finset.Icc 1 n).filter (fun k ↦ degSqPhi n k < 0),
      ((n - 1).choose (k - 1) : ℝ) * |degSqPhi n k| * (forestCount (n - k) : ℝ)) ≤
      (n : ℝ) ^ ((n : ℤ) - 2) * (537050 / 10 ^ 5 : ℝ) := by
  classical
  set S := (Finset.Icc 1 n).filter (fun k ↦ degSqPhi n k < 0)
  let f : ℕ → ℝ := fun k ↦ ((n - 1).choose (k - 1) : ℝ) * |degSqPhi n k| * (forestCount (n - k) : ℝ)
  have hS_split := sum_filter_split_neg S n hn (fun k hk ↦ (by
    linarith [lt_threshold_of_degSqPhi_neg (by omega)
      (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1 (Finset.mem_filter.mp hk).2])) f
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_r : (500 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hhead : ∑ k ∈ S.filter (fun k ↦ k ≤ 30), f k ≤
      (n : ℝ) ^ ((n : ℤ) - 2) * ((17 / 10 : ℝ) * ∑ k ∈ Finset.Icc (1 : ℕ) 30,
        ((11 * (k : ℝ) - 6) * (k : ℝ) ^ ((k : ℤ) - 4) / ((k - 1).factorial : ℝ)) *
          Real.exp (-((k : ℝ) * (498 - (k : ℝ)) / 500))) := by
    have hsub : S.filter (fun k ↦ k ≤ 30) ⊆ Finset.Icc 1 30 := fun k hk ↦
      Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).1).1,
          (Finset.mem_filter.mp hk).2⟩
    have hterm : ∀ k ∈ S.filter (fun k ↦ k ≤ 30), f k ≤ (n : ℝ) ^ ((n : ℤ) - 2) *
        ((17 / 10 : ℝ) * (((11 * (k : ℝ) - 6) * (k : ℝ) ^ ((k : ℤ) - 4) /
          ((k - 1).factorial : ℝ)) * Real.exp (-((k : ℝ) * (498 - (k : ℝ)) / 500)))) := by
      intro k hk; obtain ⟨hkS, hk30⟩ := Finset.mem_filter.mp hk
      obtain ⟨hk_icc, hneg⟩ := Finset.mem_filter.mp hkS
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk_icc).1
      have hphi_abs : |degSqPhi n k| ≤ (n : ℝ) * (11 * (k : ℝ) - 6) * (k : ℝ) ^ ((k : ℤ) - 4) := by
        rw [abs_of_neg hneg, degSqPhi_eq_zpow_mul_parabola hk1, degSqParabola_def, ← mul_neg]
        have hpar : -((29 / 2 : ℝ) * (k : ℝ) ^ 2 - 11 * (n : ℝ) * (k : ℝ) + 6 * (n : ℝ)) ≤
            (n : ℝ) * (11 * (k : ℝ) - 6) := by nlinarith [sq_nonneg (k : ℝ)]
        exact (mul_le_mul_of_nonneg_left hpar (zpow_nonneg (Nat.cast_nonneg k) _)).trans_eq
          (mul_comm _ _)
      have hexp_n : ((n - k : ℕ) : ℝ) ^ (((n - k : ℕ) : ℤ) - 2) ≤
          (n : ℝ) ^ (n - k - 2) * Real.exp (-((k : ℝ) * (498 - (k : ℝ)) / 500)) := by
        have h1k : ((n - k : ℕ) : ℝ) = (n : ℝ) * (1 - (k : ℝ) / (n : ℝ)) := by
          rw [Nat.cast_sub (by omega : k ≤ n)]; field_simp
        rw [show (((n - k : ℕ) : ℤ) - 2) = ((n - k - 2 : ℕ) : ℤ) by omega,
          zpow_natCast, h1k, mul_pow]
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hn_pos.le _)
        have h1kn : 0 ≤ 1 - (k : ℝ) / (n : ℝ) := by
          have hlt : (k : ℝ) / (n : ℝ) < 1 :=
            (div_lt_one hn_pos).mpr (by exact_mod_cast (by omega : k < n))
          linarith
        have hadd1 : 1 - (k : ℝ) / (n : ℝ) ≤ Real.exp (-((k : ℝ) / (n : ℝ))) := by
          linarith [Real.add_one_le_exp (-((k : ℝ) / (n : ℝ)))]
        refine (pow_le_pow_left₀ h1kn hadd1 (n - k - 2)).trans ?_
        rw [← Real.exp_nat_mul, Real.exp_le_exp, Nat.sub_sub, Nat.cast_sub (by omega : k + 2 ≤ n)]
        push_cast
        have hdiv : ((n : ℝ) - ((k : ℝ) + 2)) * (-((k : ℝ) / (n : ℝ))) =
            -((k : ℝ) - (k : ℝ) * ((k : ℝ) + 2) / (n : ℝ)) := by field_simp
        have hdiv500 : -((k : ℝ) * (498 - (k : ℝ)) / 500) =
            -((k : ℝ) - (k : ℝ) * ((k : ℝ) + 2) / 500) := by ring
        have hfrac := div_le_div_of_nonneg_left
          (by positivity : 0 ≤ (k : ℝ) * ((k : ℝ) + 2)) (by norm_num) hn_r
        linarith
      have hnk_exp : (forestCount (n - k) : ℝ) ≤ (17 / 10 : ℝ) * (n : ℝ) ^ (n - k - 2) *
          Real.exp (-((k : ℝ) * (498 - (k : ℝ)) / 500)) := by
        rw [forestCount_eq_normForestCount_mul (by omega : 1 ≤ n - k)]
        exact (mul_le_mul (hU (n - k) (by omega)) hexp_n (zpow_nonneg (by positivity) _)
          (by norm_num)).trans_eq (by ring)
      have h1k_nn : 0 ≤ (n : ℝ) * (11 * (k : ℝ) - 6) * (k : ℝ) ^ ((k : ℤ) - 4) := by
        have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        exact mul_nonneg (mul_nonneg hn_pos.le (by linarith)) (zpow_nonneg (Nat.cast_nonneg k) _)
      have hpow_n : (n : ℝ) ^ (k - 1) * (n : ℝ) * (n : ℝ) ^ (n - k - 2) =
          (n : ℝ) ^ ((n : ℤ) - 2) := by
        rw [show ((n : ℤ) - 2) = ((n - 2 : ℕ) : ℤ) by omega,
          zpow_natCast, mul_assoc, ← pow_succ', ← pow_add]; congr 1; omega
      have hm1 := mul_le_mul (choose_sub_one_le_pow_div_factorial n k) hphi_abs
        (abs_nonneg _) (by positivity)
      refine (mul_le_mul hm1 hnk_exp (Nat.cast_nonneg _)
        (mul_nonneg (by positivity) h1k_nn)).trans_eq ?_
      rw [← hpow_n]; ring
    have hsum1 := Finset.sum_le_sum hterm
    have hsum2 : ∑ k ∈ S.filter (fun k ↦ k ≤ 30), (n : ℝ) ^ ((n : ℤ) - 2) * ((17 / 10 : ℝ) *
        (((11 * (k : ℝ) - 6) * (k : ℝ) ^ ((k : ℤ) - 4) / ((k - 1).factorial : ℝ)) *
          Real.exp (-((k : ℝ) * (498 - (k : ℝ)) / 500)))) ≤
        ∑ k ∈ Finset.Icc (1 : ℕ) 30, (n : ℝ) ^ ((n : ℤ) - 2) * ((17 / 10 : ℝ) *
          (((11 * (k : ℝ) - 6) * (k : ℝ) ^ ((k : ℤ) - 4) / ((k - 1).factorial : ℝ)) *
            Real.exp (-((k : ℝ) * (498 - (k : ℝ)) / 500)))) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun k hk _ ↦ by
        have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
        have : 0 ≤ 11 * (k : ℝ) - 6 := by linarith
        positivity
    simp_rw [← Finset.mul_sum] at hsum1 hsum2; exact hsum1.trans hsum2
  have hm1 := discarded_mid_range_bound hU hn (a := 30) (b := 60) (by omega) (by omega)
    (500 / 440) (by norm_num) (by
      push_cast; rw [Nat.cast_sub (by omega : 60 ≤ n)]; push_cast
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith)
  have hm2 := discarded_mid_range_bound hU hn (a := 60) (b := 100) (by omega) (by omega)
    (500 / 400) (by norm_num) (by
      push_cast; rw [Nat.cast_sub (by omega : 100 ≤ n)]; push_cast
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith)
  have hm3 := discarded_mid_range_bound hU hn (a := 100) (b := n / 2) (by omega) le_rfl 2
    (by norm_num) (by
      have hpos : (0 : ℝ) < ((n - n / 2 : ℕ) : ℝ) := by
        exact_mod_cast (by have := Nat.div_mul_le_self n 2; omega : 0 < n - n / 2)
      push_cast; rw [div_le_iff₀ hpos, Nat.cast_sub (by omega : n / 2 ≤ n)]
      linarith [show ((n / 2 : ℕ) : ℝ) * 2 ≤ (n : ℝ) by exact_mod_cast Nat.div_mul_le_self n 2])
  have hfar1 := discarded_far_range_bound hU hn 5 (by norm_num) (1 / 2) (3 / 5)
    (by norm_num) (by norm_num) (by norm_num)
  have hfar2 := discarded_far_range_bound hU hn (50 / 9) (by norm_num) (3 / 5) (7 / 10)
    (by norm_num) (by norm_num) (by norm_num)
  have hfar3 := discarded_far_range_bound hU hn (290 / 49) (by norm_num) (7 / 10) (22 / 29)
    (by norm_num) (by norm_num) (by norm_num)
  push_cast at hm1 hm2 hm3 hfar1 hfar2 hfar3
  rw [show (3 / 5 : ℝ) - 1 / 2 + 1 / 500 = 1 / 10 + 1 / 500 by norm_num] at hfar1
  rw [show (7 / 10 : ℝ) - 3 / 5 + 1 / 500 = 1 / 10 + 1 / 500 by norm_num] at hfar2
  rw [show (22 / 29 : ℝ) - 7 / 10 + 1 / 500 = 17 / 290 + 1 / 500 by norm_num] at hfar3
  refine le_trans ?_
    (mul_le_mul_of_nonneg_left (lemC4Neg_real_le (n / 2)) (zpow_nonneg hn_pos.le _))
  simp only [mul_add]; dsimp only [f] at hS_split hhead
  linarith [hS_split, hhead, hm1, hm2, hm3, hfar1, hfar2, hfar3]

/-- Analytic degree-square lower bound $\mathbf{E}[D_n] \ge 5 n - \tfrac{29}{2}$ for all
$n \ge 500$, conditional on the asymptotic forest upper bound $a_m \le 17 / 10$ for $m \ge 81$. -/
theorem meanDegSq_ge_of_ge_500 (hU : ∀ m, 81 ≤ m → normForestCount m ≤ 17 / 10)
    {n : ℕ} (hn : 500 ≤ n) : 5 * (n : ℝ) - 29 / 2 ≤ meanDegSq n := by
  classical
  rw [meanDegSq_ge_iff_sum_degSqPhi_nonneg (by omega : 1 ≤ n),
    ← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 n) (fun k ↦ degSqPhi n k < 0)]
  have hneg_part : -((n : ℝ) ^ ((n : ℤ) - 2) * (537050 / 10 ^ 5 : ℝ)) ≤
      ∑ k ∈ (Finset.Icc 1 n).filter (fun k ↦ degSqPhi n k < 0),
        ((n - 1).choose (k - 1) : ℝ) * degSqPhi n k * (forestCount (n - k) : ℝ) := by
    rw [show (∑ k ∈ (Finset.Icc 1 n).filter (fun k ↦ degSqPhi n k < 0),
          ((n - 1).choose (k - 1) : ℝ) * degSqPhi n k * (forestCount (n - k) : ℝ)) =
        - ∑ k ∈ (Finset.Icc 1 n).filter (fun k ↦ degSqPhi n k < 0),
          ((n - 1).choose (k - 1) : ℝ) * |degSqPhi n k| * (forestCount (n - k) : ℝ) by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k hk ↦ by rw [abs_of_neg (Finset.mem_filter.mp hk).2]; ring]
    exact neg_le_neg (sum_discarded_neg_le_neg hU hn)
  have hpos_part : (n : ℝ) ^ ((n : ℤ) - 2) * (569291 / 10 ^ 5 : ℝ) ≤
      ∑ k ∈ (Finset.Icc 1 n).filter (fun k ↦ ¬ degSqPhi n k < 0),
        ((n - 1).choose (k - 1) : ℝ) * degSqPhi n k * (forestCount (n - k) : ℝ) := by
    let S_kept := (Finset.Icc 0 16).image (fun j ↦ n - j)
    have heq : ∑ j ∈ Finset.Icc 0 16,
          ((n - 1).choose j : ℝ) * degSqPhi n (n - j) * (forestCount j : ℝ) =
        ∑ k ∈ S_kept, ((n - 1).choose (k - 1) : ℝ) * degSqPhi n k * (forestCount (n - k) : ℝ) :=
      Finset.sum_nbij (fun j ↦ n - j) (fun j hj ↦ Finset.mem_image.mpr ⟨j, hj, rfl⟩)
        (fun j₁ hj₁ j₂ hj₂ hEq ↦ by
          have := (Finset.mem_Icc.mp hj₁).2; have := (Finset.mem_Icc.mp hj₂).2
          dsimp only at hEq; omega)
        (fun k hk ↦ let ⟨j, hj, h⟩ := Finset.mem_image.mp hk; ⟨j, hj, h⟩)
        (fun j hj ↦ by
          have hj16 := (Finset.mem_Icc.mp hj).2
          rw [show n - j - 1 = (n - 1) - j by omega, Nat.choose_symm (by omega),
            show n - (n - j) = j by omega])
    have hsub : ∑ k ∈ S_kept, ((n - 1).choose (k - 1) : ℝ) * degSqPhi n k *
          (forestCount (n - k) : ℝ) ≤
        ∑ k ∈ (Finset.Icc 1 n).filter (fun k ↦ ¬ degSqPhi n k < 0),
          ((n - 1).choose (k - 1) : ℝ) * degSqPhi n k * (forestCount (n - k) : ℝ) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_) (fun k hk _ ↦
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (not_lt.mp (Finset.mem_filter.mp hk).2))
          (Nat.cast_nonneg _))
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
      have hj16 := (Finset.mem_Icc.mp hj).2
      have hge : 22 * (n : ℝ) / 29 ≤ ((n - j : ℕ) : ℝ) :=
        (twentyTwo_mul_div_twentyNine_lt_sub_sixteen hn).le.trans
          (by exact_mod_cast (by omega : n - 16 ≤ n - j))
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        not_lt.mpr (degSqPhi_nonneg_of_ge (by omega : 1 ≤ n) (by omega : 1 ≤ n - j) hge)⟩
    exact (sum_kept_block_ge_pos hn).trans (heq.trans_le hsub)
  have hmargin : 0 ≤ (n : ℝ) ^ ((n : ℤ) - 2) * (569291 / 10 ^ 5 : ℝ) -
      (n : ℝ) ^ ((n : ℤ) - 2) * (537050 / 10 ^ 5 : ℝ) := by
    rw [show (n : ℝ) ^ ((n : ℤ) - 2) * (569291 / 10 ^ 5 : ℝ) - (n : ℝ) ^ ((n : ℤ) - 2) *
        (537050 / 10 ^ 5 : ℝ) = (n : ℝ) ^ ((n : ℤ) - 2) * (32241 / 10 ^ 5 : ℝ) by ring]; positivity
  linarith

end Papers.arxiv_2609_26134
