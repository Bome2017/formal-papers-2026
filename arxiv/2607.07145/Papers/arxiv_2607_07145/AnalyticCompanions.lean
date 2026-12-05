module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric H. Liu, Ernest X. W. Xia, "A proof of
   Andrews-El Bachraoui's conjecture on the parity of coefficients of a $q$-series",
   arXiv:2607.07145v2, https://arxiv.org/abs/2607.07145. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.QSeries.ThetaAsymptotics

import PaperLib.Analysis.QCalculus.AnalyticBailey

/-!
# Analytic Companion $q$-Series and Rogers's False Theta Identity

Analytic $q$-series on $\lVert q \rVert < 1$ over $\mathbb{C}$ for the paper's generating series
and companion series, together with complete proofs (under standard Lean axioms) of Rogers's
false theta identity $(q; q)_\infty T_e(q) = P(q)$ via direct telescoping and Heine's first
${}_2\phi_1$ transformation.

## Main declarations

* `analyticS1`, `analyticTe`, `analyticTo`, `analyticP`, `analyticAltTri`: analytic $q$-series
  on $\{q \in \mathbb{C} \mid \lVert q \rVert < 1\}$ and their absolute summability lemmas.
* `tsum_analyticP_eq_alt_div`: $P(q) = \sum_{n=0}^\infty (-1)^n q^{n(n+1)/2} / (-q; q)_n$.
* `tsum_neg_q_div_qPochhammer_even_eq_alt_div`:
  $\sum_{k=0}^\infty (-q)^k / (-q^2; q^2)_k =
  \sum_{n=0}^\infty (-1)^n q^{n(n+1)/2} / (-q; q)_n$.
* `analyticTe_eq_div_pentagonal`: $(q; q)_\infty T_e(q) = P(q)$.

## Source correspondence

* Section 1: analytic definitions `S_1(q)`, `T_e(q)`, `T_o(q)` (`analyticS1`, `analyticTe`,
  `analyticTo`).
* Section 2: `P(q)` (`analyticP`), Rogers's identity (`analyticTe_eq_div_pentagonal`).
-/

@[expose] public section

namespace Papers.arxiv_2607_07145

open TauCeti QCalculus QAnalogue

/-! ### Section 1: Analytic Series and Absolute Convergence -/

section AnalyticSeries

/-- Analytic series $S_1(q) = \sum_{n=0}^\infty (-q^{n+1}; q)_\infty^2 q^n$ for
$\lVert q \rVert < 1$. -/
noncomputable def analyticS1 (q : ℂ) : ℂ :=
  ∑' n : ℕ, TauCeti.qPochhammerInf (-q ^ (n + 1)) q ^ 2 * q ^ n

/-- Defining formula for `analyticS1`. -/
theorem analyticS1_def (q : ℂ) :
    analyticS1 q = ∑' n : ℕ, TauCeti.qPochhammerInf (-q ^ (n + 1)) q ^ 2 * q ^ n := rfl

/-- Analytic even companion series
$T_e(q) = \sum_{m=0}^\infty \frac{(-1; q)_{2m}}{(q^2; q^2)_m} q^{2m}$. -/
noncomputable def analyticTe (q : ℂ) : ℂ :=
  ∑' m : ℕ, TauCeti.qPochhammer (-1) q (2 * m) /
    TauCeti.qPochhammer (q ^ 2) (q ^ 2) m * q ^ (2 * m)

/-- Defining formula for `analyticTe`. -/
theorem analyticTe_def (q : ℂ) :
    analyticTe q = ∑' m : ℕ, TauCeti.qPochhammer (-1) q (2 * m) /
      TauCeti.qPochhammer (q ^ 2) (q ^ 2) m * q ^ (2 * m) := rfl

/-- Analytic odd companion series
$T_o(q) = \sum_{m=0}^\infty \frac{(-q; q)_{2m}}{(q; q^2)_{m+1}} q^{2m}$. -/
noncomputable def analyticTo (q : ℂ) : ℂ :=
  ∑' m : ℕ, TauCeti.qPochhammer (-q) q (2 * m) /
    TauCeti.qPochhammer q (q ^ 2) (m + 1) * q ^ (2 * m)

/-- Defining formula for `analyticTo`. -/
theorem analyticTo_def (q : ℂ) :
    analyticTo q = ∑' m : ℕ, TauCeti.qPochhammer (-q) q (2 * m) /
      TauCeti.qPochhammer q (q ^ 2) (m + 1) * q ^ (2 * m) := rfl

/-- Analytic false theta series
$P(q) = \sum_{n=0}^\infty q^{n(3n+1)/2} (1 - q^{2n+1})$. -/
noncomputable def analyticP (q : ℂ) : ℂ :=
  ∑' n : ℕ, q ^ (n * (3 * n + 1) / 2) * (1 - q ^ (2 * n + 1))

/-- Defining formula for `analyticP`. -/
theorem analyticP_def (q : ℂ) :
    analyticP q = ∑' n : ℕ, q ^ (n * (3 * n + 1) / 2) * (1 - q ^ (2 * n + 1)) := rfl

/-- Analytic alternating triangular series $\sum_{n=0}^\infty (-1)^n q^{n(n+1)/2}$. -/
noncomputable def analyticAltTri (q : ℂ) : ℂ :=
  ∑' n : ℕ, (-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2)

/-- Defining formula for `analyticAltTri`. -/
theorem analyticAltTri_def (q : ℂ) :
    analyticAltTri q = ∑' n : ℕ, (-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2) := rfl

private lemma norm_sq_lt_one {q : ℂ} (hq : ‖q‖ < 1) : ‖q ^ 2‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero

private lemma two_mul_tri (n : ℕ) : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))

private lemma two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  rw [Nat.choose_two_right]
  rcases n with _ | m
  · simp
  · rw [Nat.add_sub_cancel, Nat.mul_comm (m + 1) m, two_mul_tri]

/-- Absolute summability of `analyticS1` on $\lVert q \rVert < 1$. -/
theorem summable_norm_analyticS1 {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ‖TauCeti.qPochhammerInf (-q ^ (n + 1)) q ^ 2 * q ^ n‖ := by
  let C : ℝ := ((1 + ‖q‖) * Real.exp (‖q‖ / (1 - ‖q‖))) ^ 2
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left C)
  have hbd : ‖TauCeti.qPochhammerInf (-q ^ (n + 1)) q‖ ≤
      (1 + ‖q‖) * Real.exp (‖q‖ / (1 - ‖q‖)) := by
    refine (TauCeti.norm_qPochhammerInf_le hq (-q ^ (n + 1))).trans ?_
    have hq1 : ‖-q ^ (n + 1)‖ ≤ ‖q‖ := by
      rw [norm_neg, norm_pow, pow_succ']
      exact mul_le_of_le_one_right (norm_nonneg q) (pow_le_one₀ (norm_nonneg q) hq.le)
    have h1 : ‖1 - -q ^ (n + 1)‖ ≤ 1 + ‖q‖ :=
      (norm_sub_le (1 : ℂ) _).trans (by rw [norm_one]; linarith)
    refine mul_le_mul h1 (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _) (by positivity)
    exact div_le_div_of_nonneg_right
      ((mul_le_of_le_one_left (norm_nonneg (-q ^ (n + 1))) hq.le).trans hq1) (by linarith)
  rw [norm_mul, norm_pow, norm_pow]
  calc ‖TauCeti.qPochhammerInf (-q ^ (n + 1)) q‖ ^ 2 * ‖q‖ ^ n
      ≤ C * ‖q‖ ^ n := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) hbd 2) (pow_nonneg (norm_nonneg q) n)

/-- Absolute summability of `analyticTe` on $\lVert q \rVert < 1$. -/
theorem summable_norm_analyticTe {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun m : ℕ ↦ ‖TauCeti.qPochhammer (-1) q (2 * m) /
      TauCeti.qPochhammer (q ^ 2) (q ^ 2) m * q ^ (2 * m)‖ := by
  have hq2 := norm_sq_lt_one hq
  have hinf : TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2
  let C : ℝ := Real.exp (1 / (1 - ‖q‖)) *
    ((1 + ‖q ^ 2‖) * Real.exp (‖q ^ 2‖ / (1 - ‖q ^ 2‖)) /
      ‖TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)‖)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
    ((summable_geometric_of_lt_one (norm_nonneg (q ^ 2)) hq2).mul_left C)
  have h1 := norm_qPochhammer_le_exp (-1 : ℂ) hq (2 * m)
  rw [norm_neg, norm_one] at h1
  have h2 := norm_inv_qPochhammer_le hq2 hinf m
  rw [norm_mul, div_eq_mul_inv, norm_mul, norm_pow, show (‖q‖ ^ (2 * m)) = ‖q ^ 2‖ ^ m by
    rw [norm_pow, ← pow_mul, mul_comm 2 m]]
  refine mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (norm_nonneg _) (by positivity))
    (by positivity)

/-- Absolute summability of `analyticTo` on $\lVert q \rVert < 1$. -/
theorem summable_norm_analyticTo {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun m : ℕ ↦ ‖TauCeti.qPochhammer (-q) q (2 * m) /
      TauCeti.qPochhammer q (q ^ 2) (m + 1) * q ^ (2 * m)‖ := by
  have hq2 := norm_sq_lt_one hq
  have hinf : TauCeti.qPochhammerInf q (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq
  let C : ℝ := Real.exp (‖q‖ / (1 - ‖q‖)) *
    ((1 + ‖q‖) * Real.exp (‖q‖ / (1 - ‖q ^ 2‖)) /
      ‖TauCeti.qPochhammerInf q (q ^ 2)‖)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
    ((summable_geometric_of_lt_one (norm_nonneg (q ^ 2)) hq2).mul_left C)
  have h1 := norm_qPochhammer_le_exp (-q) hq (2 * m)
  rw [norm_neg] at h1
  have h2 := norm_inv_qPochhammer_le hq2 hinf (m + 1)
  rw [norm_mul, div_eq_mul_inv, norm_mul, norm_pow, show (‖q‖ ^ (2 * m)) = ‖q ^ 2‖ ^ m by
    rw [norm_pow, ← pow_mul, mul_comm 2 m]]
  refine mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (norm_nonneg _) (by positivity))
    (by positivity)

/-- Absolute summability of `analyticP` on $\lVert q \rVert < 1$. -/
theorem summable_norm_analyticP {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ‖q ^ (n * (3 * n + 1) / 2) * (1 - q ^ (2 * n + 1))‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left 2)
  have hle : n ≤ n * (3 * n + 1) / 2 := by
    have h2 : 2 * (n * (3 * n + 1) / 2) = n * (3 * n + 1) := by
      have : Even (n * (3 * n + 1)) := by
        rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨k * (3 * (k + k) + 1), by ring⟩
        · exact ⟨(2 * k + 1) * (3 * k + 2), by ring⟩
      exact Nat.mul_div_cancel' (even_iff_two_dvd.mp this)
    rcases n with _ | n'
    · simp
    · nlinarith
  have h1 : ‖1 - q ^ (2 * n + 1)‖ ≤ 2 := (norm_sub_le (1 : ℂ) _).trans (by
    rw [norm_one, norm_pow]; linarith [pow_le_one₀ (norm_nonneg q) hq.le (n := 2 * n + 1)])
  rw [norm_mul, norm_pow]
  calc ‖q‖ ^ (n * (3 * n + 1) / 2) * ‖1 - q ^ (2 * n + 1)‖
      ≤ ‖q‖ ^ n * 2 := mul_le_mul (pow_le_pow_of_le_one (norm_nonneg q) hq.le hle) h1
        (norm_nonneg _) (by positivity)
    _ = 2 * ‖q‖ ^ n := by ring

/-- Absolute summability of `analyticAltTri` on $\lVert q \rVert < 1$. -/
theorem summable_norm_analyticAltTri {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ‖(-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2)‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (summable_geometric_of_lt_one (norm_nonneg q) hq)
  have hle : n ≤ n * (n + 1) / 2 := by
    have h2 := two_mul_tri n; rcases n with _ | _ <;> [simp; nlinarith]
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
  exact pow_le_pow_of_le_one (norm_nonneg q) hq.le hle

end AnalyticSeries

/-! ### Section 2: Rogers's False Theta Identity via Direct Telescoping -/

section FalseTheta

private lemma qPochhammer_real_nonneg {a q : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (n : ℕ) : 0 ≤ TauCeti.qPochhammer a q n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [TauCeti.qPochhammer_succ]
    have hqpow : 0 ≤ a * q ^ n := mul_nonneg ha0 (pow_nonneg hq0 n)
    have hle1 : a * q ^ n ≤ 1 := by
      calc a * q ^ n ≤ 1 * 1 := mul_le_mul ha1 (pow_le_one₀ hq0 hq1) (pow_nonneg hq0 n) zero_le_one
        _ = 1 := one_mul 1
    exact mul_nonneg ih (sub_nonneg.mpr hle1)

private lemma qPochhammer_norm_ge_self {q : ℂ} (hq : ‖q‖ < 1) (k n : ℕ) :
    TauCeti.qPochhammer ‖q‖ ‖q‖ n ≤ ‖TauCeti.qPochhammer (-q ^ (k + 1)) q n‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ, norm_mul]
    have hnn : 0 ≤ TauCeti.qPochhammer ‖q‖ ‖q‖ n :=
      qPochhammer_real_nonneg (norm_nonneg q) hq.le (norm_nonneg q) hq.le n
    have hfac1 : 0 ≤ 1 - ‖q‖ * ‖q‖ ^ n := by
      have : ‖q‖ * ‖q‖ ^ n ≤ 1 := by
        rw [← pow_succ']
        exact pow_le_one₀ (norm_nonneg q) hq.le
      linarith
    have hfac2 : 1 - ‖q‖ * ‖q‖ ^ n ≤ ‖1 - -q ^ (k + 1) * q ^ n‖ := by
      have h1 : ‖-q ^ (k + 1) * q ^ n‖ ≤ ‖q‖ * ‖q‖ ^ n := by
        rw [norm_mul, norm_neg, norm_pow, norm_pow, ← pow_succ', ← pow_add]
        exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega)
      calc 1 - ‖q‖ * ‖q‖ ^ n ≤ 1 - ‖-q ^ (k + 1) * q ^ n‖ := by linarith
        _ = ‖(1 : ℂ)‖ - ‖-q ^ (k + 1) * q ^ n‖ := by rw [norm_one]
        _ ≤ ‖(1 : ℂ) - -q ^ (k + 1) * q ^ n‖ := norm_sub_norm_le _ _
    exact mul_le_mul ih hfac2 hfac1 (norm_nonneg _)

private lemma qPochhammerInf_le_qPochhammer_real {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    TauCeti.qPochhammerInf r r ≤ TauCeti.qPochhammer r r n := by
  have hnorm : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
  rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hnorm r n]
  have hnn : 0 ≤ TauCeti.qPochhammer r r n :=
    qPochhammer_real_nonneg hr0 hr1.le hr0 hr1.le n
  have hrr_nn : 0 ≤ r * r ^ n := mul_nonneg hr0 (pow_nonneg hr0 n)
  have hrr_le1 : r * r ^ n ≤ 1 := by
    calc r * r ^ n ≤ 1 * 1 :=
          mul_le_mul hr1.le (pow_le_one₀ hr0 hr1.le) (pow_nonneg hr0 n) zero_le_one
      _ = 1 := one_mul 1
  have hinf_le_one : TauCeti.qPochhammerInf (r * r ^ n) r ≤ 1 := by
    rw [TauCeti.qPochhammerInf_def]
    have hm := TauCeti.multipliable_one_sub_pow_mul hnorm (r * r ^ n)
    have hfac_bd : ∀ k : ℕ, 0 ≤ 1 - r ^ (k + 1) * (r * r ^ n) ∧
        1 - r ^ (k + 1) * (r * r ^ n) ≤ 1 := fun k ↦ by
      have h1 : 0 ≤ r ^ (k + 1) * (r * r ^ n) := mul_nonneg (pow_nonneg hr0 _) hrr_nn
      have h2 : r ^ (k + 1) * (r * r ^ n) ≤ 1 := by
        calc r ^ (k + 1) * (r * r ^ n) ≤ 1 * 1 :=
              mul_le_mul (pow_le_one₀ hr0 hr1.le) hrr_le1 hrr_nn zero_le_one
          _ = 1 := one_mul 1
      exact ⟨by linarith, by linarith⟩
    have hle_prod : (∏' k : ℕ, (1 - r ^ (k + 1) * (r * r ^ n))) ≤ 1 := by
      refine le_of_tendsto hm.hasProd.tendsto_prod_nat (Filter.Eventually.of_forall fun N ↦ ?_)
      exact Finset.prod_le_one₀ (fun k _ ↦ (hfac_bd k).1) (fun k _ ↦ (hfac_bd k).2)
    have h_le1 : 1 - r * r ^ n ≤ 1 := by linarith
    have hprod_nn : 0 ≤ ∏' k : ℕ, (1 - r ^ (k + 1) * (r * r ^ n)) := by
      refine ge_of_tendsto hm.hasProd.tendsto_prod_nat (Filter.Eventually.of_forall fun N ↦ ?_)
      exact Finset.prod_nonneg fun k _ ↦ (hfac_bd k).1
    calc (1 - r * r ^ n) * ∏' k : ℕ, (1 - r ^ (k + 1) * (r * r ^ n))
        ≤ 1 * 1 := mul_le_mul h_le1 hle_prod hprod_nn zero_le_one
      _ = 1 := one_mul 1
  calc TauCeti.qPochhammer r r n * TauCeti.qPochhammerInf (r * r ^ n) r
      ≤ TauCeti.qPochhammer r r n * 1 := mul_le_mul_of_nonneg_left hinf_le_one hnn
    _ = TauCeti.qPochhammer r r n := mul_one _

private noncomputable def falseThetaTail (q : ℂ) (k : ℕ) : ℂ :=
  ∑' n : ℕ, (-1 : ℂ) ^ n * q ^ ((2 * k + 1) * n + n * (n - 1) / 2) /
    TauCeti.qPochhammer (-q ^ (k + 1)) q n

private lemma qPochhammerInf_norm_pos {q : ℂ} (hq : ‖q‖ < 1) :
    0 < TauCeti.qPochhammerInf ‖q‖ ‖q‖ := by
  have hr : ‖‖q‖‖ < 1 := by rwa [Real.norm_of_nonneg (norm_nonneg q)]
  have hne : TauCeti.qPochhammerInf ‖q‖ ‖q‖ ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hr hr
  have hnn : 0 ≤ TauCeti.qPochhammerInf ‖q‖ ‖q‖ := by
    rw [TauCeti.qPochhammerInf_def]
    have hm := TauCeti.multipliable_one_sub_pow_mul hr ‖q‖
    have h1 : 0 ≤ 1 - ‖q‖ := by linarith
    have h2 : 0 ≤ ∏' n : ℕ, (1 - ‖q‖ ^ (n + 1) * ‖q‖) := by
      refine ge_of_tendsto hm.hasProd.tendsto_prod_nat (Filter.Eventually.of_forall fun N ↦ ?_)
      refine Finset.prod_nonneg fun n _ ↦ ?_
      have : ‖q‖ ^ (n + 1) * ‖q‖ ≤ 1 := by
        calc ‖q‖ ^ (n + 1) * ‖q‖ ≤ 1 * 1 :=
              mul_le_mul (pow_le_one₀ (norm_nonneg q) hq.le) hq.le (norm_nonneg q) zero_le_one
          _ = 1 := one_mul 1
      linarith
    exact mul_nonneg h1 h2
  exact lt_of_le_of_ne hnn hne.symm

private lemma norm_falseThetaTail_term_le {q : ℂ} (hq : ‖q‖ < 1) (k n : ℕ) :
    ‖(-1 : ℂ) ^ n * q ^ ((2 * k + 1) * n + n * (n - 1) / 2) /
        TauCeti.qPochhammer (-q ^ (k + 1)) q n‖ ≤
      (TauCeti.qPochhammerInf ‖q‖ ‖q‖)⁻¹ * ‖q‖ ^ n := by
  have hpos := qPochhammerInf_norm_pos hq
  have hge := (qPochhammerInf_le_qPochhammer_real (norm_nonneg q) hq n).trans
    (qPochhammer_norm_ge_self hq k n)
  have hexp : n ≤ (2 * k + 1) * n + n * (n - 1) / 2 :=
    Nat.le_trans (Nat.le_mul_of_pos_left n (by omega)) (Nat.le_add_right _ _)
  rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow, div_eq_mul_inv]
  exact (mul_le_mul (pow_le_pow_of_le_one (norm_nonneg q) hq.le hexp)
    (inv_anti₀ hpos hge) (by positivity) (by positivity)).trans_eq (mul_comm _ _)

private lemma summable_norm_falseThetaTail {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) :
    Summable fun n : ℕ ↦ ‖(-1 : ℂ) ^ n * q ^ ((2 * k + 1) * n + n * (n - 1) / 2) /
      TauCeti.qPochhammer (-q ^ (k + 1)) q n‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_falseThetaTail_term_le hq k)
    ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left _)

private lemma qPochhammer_neg_pow_ne_zero {q : ℂ} (hq : ‖q‖ < 1) (k n : ℕ) :
    TauCeti.qPochhammer (-q ^ (k + 1)) q n ≠ 0 := by
  rw [← norm_ne_zero_iff]
  exact ((qPochhammerInf_norm_pos hq).trans_le
    ((qPochhammerInf_le_qPochhammer_real (norm_nonneg q) hq n).trans
      (qPochhammer_norm_ge_self hq k n))).ne'

private lemma falseThetaTail_step {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) :
    falseThetaTail q k = (1 - q ^ (2 * k + 1)) + q ^ (3 * k + 2) * falseThetaTail q (k + 1) := by
  let w : ℕ → ℂ := fun m ↦
    (-1 : ℂ) ^ m * q ^ ((2 * k + 2) * m + m * (m - 1) / 2) /
      TauCeti.qPochhammer (-q ^ (k + 2)) q m
  have hw_norm : Summable fun m : ℕ ↦ ‖w m‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ by
      have hpos := qPochhammerInf_norm_pos hq
      have hge := (qPochhammerInf_le_qPochhammer_real (norm_nonneg q) hq m).trans
        (qPochhammer_norm_ge_self hq (k + 1) m)
      have hexp : m ≤ (2 * k + 2) * m + m * (m - 1) / 2 :=
        Nat.le_trans (Nat.le_mul_of_pos_left m (by omega)) (Nat.le_add_right _ _)
      dsimp only [w]
      rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
        div_eq_mul_inv]
      exact (mul_le_mul (pow_le_pow_of_le_one (norm_nonneg q) hq.le hexp)
        (inv_anti₀ hpos hge) (by positivity) (by positivity)).trans_eq (mul_comm _ _))
      ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left _)
  have hw_sum : Summable w := hw_norm.of_norm
  have h1q : 1 + q ^ (k + 1) ≠ 0 := by
    have := qPochhammer_neg_pow_ne_zero hq k 1
    simpa using this
  have hGk : falseThetaTail q k =
      1 - q ^ (2 * k + 1) / (1 + q ^ (k + 1)) * ∑' m : ℕ, w m := by
    have hs := (summable_norm_falseThetaTail hq k).of_norm
    rw [falseThetaTail, hs.tsum_eq_zero_add]
    simp only [pow_zero, mul_zero, one_mul, TauCeti.qPochhammer_zero, div_one]
    rw [sub_eq_add_neg]; congr 1
    rw [← tsum_mul_left, ← tsum_neg]
    refine tsum_congr fun m ↦ ?_
    have hqp : TauCeti.qPochhammer (-q ^ (k + 1)) q (m + 1) =
        (1 + q ^ (k + 1)) * TauCeti.qPochhammer (-q ^ (k + 2)) q m := by
      rw [TauCeti.qPochhammer_succ_left, neg_mul, sub_neg_eq_add,
        show q ^ (k + 1) * q = q ^ (k + 2) by ring]
    have hexp : (2 * k + 1) * (m + 1) + (m + 1) * (m + 1 - 1) / 2 =
        (2 * k + 1) + ((2 * k + 2) * m + m * (m - 1) / 2) := by
      have hm1 : 2 * (m * (m - 1) / 2) = m * (m - 1) := by
        rcases m with _ | m'
        · simp
        · rw [Nat.add_sub_cancel, Nat.mul_comm (m' + 1) m', two_mul_tri]
      have hm2 : 2 * ((m + 1) * (m + 1 - 1) / 2) = (m + 1) * m := by
        rw [Nat.add_sub_cancel, Nat.mul_comm (m + 1) m, two_mul_tri]
      refine Nat.eq_of_mul_eq_mul_left two_pos ?_
      simp only [mul_add, hm2, hm1]
      rcases m with _ | m'
      · simp; ring
      · simp only [Nat.add_sub_cancel]; ring
    dsimp only [w]
    rw [hqp, hexp, pow_add q (2 * k + 1), pow_succ' (-1 : ℂ) m, div_eq_mul_inv,
      div_eq_mul_inv, mul_inv]
    ring
  have hGk1 : q ^ (3 * k + 2) * falseThetaTail q (k + 1) =
      q ^ (2 * k + 1) / (1 + q ^ (k + 1)) *
        ∑' m : ℕ, ((1 + q ^ (k + 1)) * q ^ (k + 1 + m)) * w m := by
    rw [falseThetaTail, ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    have hexp : (2 * (k + 1) + 1) * m + m * (m - 1) / 2 =
        m + ((2 * k + 2) * m + m * (m - 1) / 2) := by
      rw [show (2 * (k + 1) + 1) * m = m + (2 * k + 2) * m by ring, add_assoc]
    dsimp only [w]
    rw [show (-q ^ (k + 1 + 1)) = -q ^ (k + 2) by rfl,
      show 3 * k + 2 = (2 * k + 1) + (k + 1) by omega,
      pow_add q (2 * k + 1), pow_add q (k + 1), hexp, pow_add q m]
    field_simp [h1q]
  let u : ℕ → ℂ := fun m ↦ (1 + q ^ (k + 1 + m)) * w m
  have htel_step : ∀ m : ℕ,
      (1 + q ^ (k + 1 + m) + q ^ (2 * k + 2 + m)) * w m = u m - u (m + 1) := fun m ↦ by
    have hqp : TauCeti.qPochhammer (-q ^ (k + 2)) q (m + 1) =
        TauCeti.qPochhammer (-q ^ (k + 2)) q m * (1 + q ^ (k + 2 + m)) := by
      rw [TauCeti.qPochhammer_succ, neg_mul, sub_neg_eq_add, ← pow_add]
    have hexp : (2 * k + 2) * (m + 1) + (m + 1) * (m + 1 - 1) / 2 =
        (2 * k + 2 + m) + ((2 * k + 2) * m + m * (m - 1) / 2) := by
      have hm1 : 2 * (m * (m - 1) / 2) = m * (m - 1) := by
        rcases m with _ | m'
        · simp
        · rw [Nat.add_sub_cancel, Nat.mul_comm (m' + 1) m', two_mul_tri]
      have hm2 : 2 * ((m + 1) * (m + 1 - 1) / 2) = (m + 1) * m := by
        rw [Nat.add_sub_cancel, Nat.mul_comm (m + 1) m, two_mul_tri]
      refine Nat.eq_of_mul_eq_mul_left two_pos ?_
      simp only [mul_add, hm2, hm1]
      rcases m with _ | m'
      · simp; ring
      · simp only [Nat.add_sub_cancel]; ring
    have h12 : 1 + q ^ (k + 2 + m) ≠ 0 := by
      have hnz := qPochhammer_neg_pow_ne_zero hq (k + 1) (m + 1)
      rw [TauCeti.qPochhammer_succ, neg_mul, sub_neg_eq_add, ← pow_add] at hnz
      exact right_ne_zero_of_mul hnz
    have hw_succ : (1 + q ^ (k + 2 + m)) * w (m + 1) = -q ^ (2 * k + 2 + m) * w m := by
      dsimp only [w]
      rw [hqp, hexp, pow_add q (2 * k + 2 + m), pow_succ' (-1 : ℂ) m]
      set D := TauCeti.qPochhammer (-q ^ (k + 2)) q m
      have hD : D ≠ 0 := qPochhammer_neg_pow_ne_zero hq (k + 1) m
      field_simp [hD, h12]
    dsimp only [u]
    rw [show k + 1 + (m + 1) = k + 2 + m by omega, hw_succ]
    ring
  have hu_lim : Filter.Tendsto u Filter.atTop (nhds 0) := by
    have hw0 : Filter.Tendsto w Filter.atTop (nhds 0) :=
      hw_sum.tendsto_cofinite_zero.comp Filter.atTop_le_cofinite
    have hfac : Filter.Tendsto (fun m : ℕ ↦ 1 + q ^ (k + 1 + m)) Filter.atTop (nhds 1) := by
      have hpow : Filter.Tendsto (fun m : ℕ ↦ q ^ (k + 1 + m)) Filter.atTop (nhds 0) := by
        simpa [pow_add] using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).const_mul
          (q ^ (k + 1))
      simpa using tendsto_const_nhds.add hpow
    simpa [u] using hfac.mul hw0
  have htel : (∑' m : ℕ, (1 + q ^ (k + 1 + m) + q ^ (2 * k + 2 + m)) * w m) =
      1 + q ^ (k + 1) := by
    rw [tsum_congr htel_step]
    have htel_sum_norm : Summable fun m : ℕ ↦ ‖u m - u (m + 1)‖ := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
        (hw_norm.mul_left 3)
      rw [← htel_step m, norm_mul]
      have h1 : ‖1 + q ^ (k + 1 + m) + q ^ (2 * k + 2 + m)‖ ≤ 3 := by
        calc ‖1 + q ^ (k + 1 + m) + q ^ (2 * k + 2 + m)‖
            ≤ ‖1 + q ^ (k + 1 + m)‖ + ‖q ^ (2 * k + 2 + m)‖ := norm_add_le _ _
          _ ≤ (‖(1 : ℂ)‖ + ‖q ^ (k + 1 + m)‖) + ‖q ^ (2 * k + 2 + m)‖ := by
              gcongr; exact norm_add_le _ _
          _ ≤ 1 + 1 + 1 := by
              rw [norm_one, norm_pow, norm_pow]
              linarith [pow_le_one₀ (norm_nonneg q) hq.le (n := k + 1 + m),
                pow_le_one₀ (norm_nonneg q) hq.le (n := 2 * k + 2 + m)]
          _ = 3 := by norm_num
      exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    have hhas : HasSum (fun m : ℕ ↦ u m - u (m + 1)) (u 0 - 0) :=
      (hasSum_iff_tendsto_nat_of_summable_norm htel_sum_norm).mpr
        ((tendsto_const_nhds.sub hu_lim).congr fun N ↦ (Finset.sum_range_sub' u N).symm)
    rw [hhas.tsum_eq]
    dsimp only [u, w]; simp
  have hsum2 : Summable fun m : ℕ ↦ ((1 + q ^ (k + 1)) * q ^ (k + 1 + m)) * w m := by
    refine (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      (hw_norm.mul_left 2)).of_norm
    have h1q_bd : ‖1 + q ^ (k + 1)‖ ≤ 2 := (norm_add_le (1 : ℂ) _).trans (by
      rw [norm_one, norm_pow]; linarith [pow_le_one₀ (norm_nonneg q) hq.le (n := k + 1)])
    have hqm_bd : ‖q ^ (k + 1 + m)‖ ≤ 1 := by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg q) hq.le
    rw [norm_mul, norm_mul]
    calc ‖1 + q ^ (k + 1)‖ * ‖q ^ (k + 1 + m)‖ * ‖w m‖
        ≤ 2 * 1 * ‖w m‖ := by gcongr
      _ = 2 * ‖w m‖ := by ring
  have hadd := hw_sum.tsum_add hsum2
  have hcombine : (∑' m : ℕ, w m) + (∑' m : ℕ, ((1 + q ^ (k + 1)) * q ^ (k + 1 + m)) * w m) =
      1 + q ^ (k + 1) := by
    calc (∑' m : ℕ, w m) + (∑' m : ℕ, ((1 + q ^ (k + 1)) * q ^ (k + 1 + m)) * w m)
        = ∑' m : ℕ, (w m + ((1 + q ^ (k + 1)) * q ^ (k + 1 + m)) * w m) := hadd.symm
      _ = ∑' m : ℕ, (1 + q ^ (k + 1 + m) + q ^ (2 * k + 2 + m)) * w m := by
          refine tsum_congr fun m ↦ ?_
          rw [show 2 * k + 2 + m = (k + 1) + (k + 1 + m) by omega, pow_add]; ring
      _ = 1 + q ^ (k + 1) := htel
  rw [hGk, hGk1]
  have hrem : ∑' m : ℕ, ((1 + q ^ (k + 1)) * q ^ (k + 1 + m)) * w m =
      (1 + q ^ (k + 1)) - ∑' m : ℕ, w m :=
    eq_sub_of_add_eq' hcombine
  rw [hrem]
  field_simp [h1q]
  ring

/-- False theta identity: $P(q) = \sum_{n=0}^\infty \frac{(-1)^n q^{n(n+1)/2}}{(-q; q)_n}$
for $\lVert q \rVert < 1$. -/
theorem tsum_analyticP_eq_alt_div {q : ℂ} (hq : ‖q‖ < 1) :
    analyticP q =
      ∑' n : ℕ, (-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2) / TauCeti.qPochhammer (-q) q n := by
  have hstep : ∀ N : ℕ, falseThetaTail q 0 =
      (∑ k ∈ Finset.range N, q ^ (k * (3 * k + 1) / 2) * (1 - q ^ (2 * k + 1))) +
        q ^ (N * (3 * N + 1) / 2) * falseThetaTail q N := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [ih, Finset.sum_range_succ, falseThetaTail_step hq N]
      have hexp : N * (3 * N + 1) / 2 + (3 * N + 2) = (N + 1) * (3 * (N + 1) + 1) / 2 := by
        have h1 : 2 * (N * (3 * N + 1) / 2) = N * (3 * N + 1) := by
          have : Even (N * (3 * N + 1)) := by
            rcases Nat.even_or_odd N with ⟨k, rfl⟩ | ⟨k, rfl⟩
            · exact ⟨k * (3 * (k + k) + 1), by ring⟩
            · exact ⟨(2 * k + 1) * (3 * k + 2), by ring⟩
          exact Nat.mul_div_cancel' (even_iff_two_dvd.mp this)
        have h2 : 2 * ((N + 1) * (3 * (N + 1) + 1) / 2) = (N + 1) * (3 * (N + 1) + 1) := by
          have : Even ((N + 1) * (3 * (N + 1) + 1)) := by
            rcases Nat.even_or_odd (N + 1) with ⟨k, hk⟩ | ⟨k, hk⟩
            · rw [hk]; exact ⟨k * (3 * (k + k) + 1), by ring⟩
            · rw [hk]; exact ⟨(2 * k + 1) * (3 * k + 2), by ring⟩
          exact Nat.mul_div_cancel' (even_iff_two_dvd.mp this)
        exact Nat.eq_of_mul_eq_mul_left two_pos (by linarith)
      rw [mul_add, ← mul_assoc, ← pow_add, hexp]; ring
  let C : ℝ := (TauCeti.qPochhammerInf ‖q‖ ‖q‖)⁻¹ * (1 - ‖q‖)⁻¹
  have htail_bd : ∀ N : ℕ, ‖q ^ (N * (3 * N + 1) / 2) * falseThetaTail q N‖ ≤
      C * ‖q‖ ^ N := fun N ↦ by
    have hft_bd : ‖falseThetaTail q N‖ ≤ C := by
      have hsum := summable_norm_falseThetaTail hq N
      have hgeom : (∑' n : ℕ, (TauCeti.qPochhammerInf ‖q‖ ‖q‖)⁻¹ * ‖q‖ ^ n) = C := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg q) hq]
      calc ‖falseThetaTail q N‖
          ≤ ∑' n : ℕ, ‖(-1 : ℂ) ^ n * q ^ ((2 * N + 1) * n + n * (n - 1) / 2) /
              TauCeti.qPochhammer (-q ^ (N + 1)) q n‖ := norm_tsum_le_tsum_norm hsum
        _ ≤ ∑' n : ℕ, (TauCeti.qPochhammerInf ‖q‖ ‖q‖)⁻¹ * ‖q‖ ^ n :=
            hsum.tsum_le_tsum (norm_falseThetaTail_term_le hq N)
              ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left _)
        _ = C := hgeom
    have hle : N ≤ N * (3 * N + 1) / 2 := by
      have h2 : 2 * (N * (3 * N + 1) / 2) = N * (3 * N + 1) := by
        have : Even (N * (3 * N + 1)) := by
          rcases Nat.even_or_odd N with ⟨k, rfl⟩ | ⟨k, rfl⟩
          · exact ⟨k * (3 * (k + k) + 1), by ring⟩
          · exact ⟨(2 * k + 1) * (3 * k + 2), by ring⟩
        exact Nat.mul_div_cancel' (even_iff_two_dvd.mp this)
      rcases N with _ | N'
      · simp
      · nlinarith
    rw [norm_mul, norm_pow, mul_comm C]
    exact mul_le_mul (pow_le_pow_of_le_one (norm_nonneg q) hq.le hle) hft_bd
      (norm_nonneg _) (pow_nonneg (norm_nonneg q) N)
  have hlim0 : Filter.Tendsto (fun N : ℕ ↦ q ^ (N * (3 * N + 1) / 2) * falseThetaTail q N)
      Filter.atTop (nhds 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) htail_bd ?_)
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq).const_mul C
  have hlimP : Filter.Tendsto
      (fun N : ℕ ↦ ∑ k ∈ Finset.range N, q ^ (k * (3 * k + 1) / 2) * (1 - q ^ (2 * k + 1)))
      Filter.atTop (nhds (analyticP q)) :=
    (summable_norm_analyticP hq).of_norm.hasSum.tendsto_sum_nat
  have hlim_sum : Filter.Tendsto
      (fun N : ℕ ↦ (∑ k ∈ Finset.range N, q ^ (k * (3 * k + 1) / 2) * (1 - q ^ (2 * k + 1))) +
        q ^ (N * (3 * N + 1) / 2) * falseThetaTail q N)
      Filter.atTop (nhds (analyticP q + 0)) := hlimP.add hlim0
  have heq_ft : falseThetaTail q 0 = analyticP q := by
    rw [add_zero] at hlim_sum
    exact tendsto_nhds_unique (tendsto_const_nhds.congr' (Filter.Eventually.of_forall hstep))
      hlim_sum
  rw [← heq_ft, falseThetaTail]
  refine tsum_congr fun n ↦ ?_
  have hexp : (2 * 0 + 1) * n + n * (n - 1) / 2 = n * (n + 1) / 2 := by
    have h1 := two_mul_tri n
    have h2 : 2 * (n * (n - 1) / 2) = n * (n - 1) := by
      rcases n with _ | n'
      · simp
      · rw [Nat.add_sub_cancel, Nat.mul_comm (n' + 1) n', two_mul_tri]
    refine Nat.eq_of_mul_eq_mul_left two_pos ?_
    rw [mul_add, h2, h1]
    rcases n with _ | n'
    · simp
    · simp only [Nat.add_sub_cancel]; ring
  rw [hexp, show (-q ^ (0 + 1)) = -q by simp]

end FalseTheta

/-! ### Section 3: Heine Transformation and Rogers's Identity for `T_e(q)` -/

section RogersTe

private lemma qPochhammer_sq_inv_sum {q : ℂ} (hq : ‖q‖ < 1) (m : ℕ) :
    (∑ k ∈ Finset.range (m + 1),
        q ^ k / (TauCeti.qPochhammer (q ^ 2) (q ^ 2) k *
          TauCeti.qPochhammer (q ^ 2) (q ^ 2) (m - k))) =
      (TauCeti.qPochhammer q q m)⁻¹ := by
  have hq2 := norm_sq_lt_one hq
  let f : ℕ → ℂ := fun k ↦ (TauCeti.qPochhammer (q ^ 2) (q ^ 2) k)⁻¹
  let g : ℕ → ℂ := fun k ↦ q ^ k * (TauCeti.qPochhammer (q ^ 2) (q ^ 2) k)⁻¹
  let h : ℕ → ℂ := fun r ↦ (TauCeti.qPochhammer q q r)⁻¹
  have hf_bd : ∀ t : ℂ, ‖t‖ < 1 → Summable fun k : ℕ ↦ ‖f k * t ^ k‖ := fun t ht ↦ by
    have hinf : TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2
    let C := (1 + ‖q ^ 2‖) * Real.exp (‖q ^ 2‖ / (1 - ‖q ^ 2‖)) /
      ‖TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)‖
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      ((summable_geometric_of_lt_one (norm_nonneg t) ht).mul_left C)
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right (norm_inv_qPochhammer_le hq2 hinf k)
      (pow_nonneg (norm_nonneg t) k)
  have hg_bd : ∀ t : ℂ, ‖t‖ < 1 → Summable fun k : ℕ ↦ ‖g k * t ^ k‖ := fun t ht ↦ by
    have hqt : ‖q * t‖ < 1 := by
      rw [norm_mul]
      calc ‖q‖ * ‖t‖ ≤ 1 * ‖t‖ := mul_le_mul_of_nonneg_right hq.le (norm_nonneg t)
        _ < 1 := by simpa using ht
    refine (hf_bd (q * t) hqt).congr fun k ↦ ?_
    dsimp only [f, g]; rw [mul_pow]; ring_nf
  have hh_bd : ∀ t : ℂ, ‖t‖ < 1 → Summable fun r : ℕ ↦ ‖h r * t ^ r‖ := fun t ht ↦ by
    have hinf : TauCeti.qPochhammerInf q q ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
    let C := (1 + ‖q‖) * Real.exp (‖q‖ / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun r ↦ ?_)
      ((summable_geometric_of_lt_one (norm_nonneg t) ht).mul_left C)
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right (norm_inv_qPochhammer_le hq hinf r)
      (pow_nonneg (norm_nonneg t) r)
  let c : ℕ → ℂ := fun r ↦ ∑ k ∈ Finset.range (r + 1),
    q ^ k / (TauCeti.qPochhammer (q ^ 2) (q ^ 2) k * TauCeti.qPochhammer (q ^ 2) (q ^ 2) (r - k))
  have hc_bd : ∀ t : ℂ, ‖t‖ < 1 → Summable fun r : ℕ ↦ ‖c r * t ^ r‖ := fun t ht ↦ by
    have hanti := summable_norm_sum_mul_antidiagonal_of_summable_norm (hg_bd t ht) (hf_bd t ht)
    refine hanti.congr fun r ↦ ?_
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun k l ↦ (g k * t ^ k) * (f l * t ^ l))]
    congr 1; dsimp only [c, f, g]; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hpow : t ^ r = t ^ k * t ^ (r - k) := by rw [← pow_add, Nat.add_sub_of_le hkr]
    rw [div_eq_mul_inv, mul_inv, hpow]; ring
  have hc_eq : ∀ t : ℂ, ‖t‖ < 1 →
      (∑' r : ℕ, c r * t ^ r) = ∑' r : ℕ, h r * t ^ r := fun t ht ↦ by
    have hqt : ‖q * t‖ < 1 := by
      rw [norm_mul]
      calc ‖q‖ * ‖t‖ ≤ 1 * ‖t‖ := mul_le_mul_of_nonneg_right hq.le (norm_nonneg t)
        _ < 1 := by simpa using ht
    have h1 := tsum_inv_qPochhammer_mul_pow hq2 ht
    have h2 := tsum_inv_qPochhammer_mul_pow hq2 hqt
    have h3 := tsum_inv_qPochhammer_mul_pow hq ht
    have hprod := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (hg_bd t ht) (hf_bd t ht)
    have hleft : (∑' k : ℕ, g k * t ^ k) = (TauCeti.qPochhammerInf (q * t) (q ^ 2))⁻¹ := by
      rw [inv_eq_one_div, ← h2]; refine tsum_congr fun k ↦ ?_
      dsimp only [g]; rw [mul_pow, div_eq_mul_inv]; ring
    have hright : (∑' k : ℕ, f k * t ^ k) = (TauCeti.qPochhammerInf t (q ^ 2))⁻¹ := by
      rw [inv_eq_one_div, ← h1]; refine tsum_congr fun k ↦ ?_
      dsimp only [f]; rw [div_eq_mul_inv]; ring
    have hrh : (∑' r : ℕ, h r * t ^ r) = (TauCeti.qPochhammerInf t q)⁻¹ := by
      rw [inv_eq_one_div, ← h3]; refine tsum_congr fun r ↦ ?_
      dsimp only [h]; rw [div_eq_mul_inv]; ring
    have hsplit : TauCeti.qPochhammerInf t q =
        TauCeti.qPochhammerInf t (q ^ 2) * TauCeti.qPochhammerInf (q * t) (q ^ 2) := by
      rw [qPochhammerInf_eq_mul_even_odd t hq]; ring_nf
    have hsum_anti : (∑' r : ℕ, c r * t ^ r) =
        ∑' r : ℕ, ∑ kl ∈ Finset.antidiagonal r, (g kl.1 * t ^ kl.1) * (f kl.2 * t ^ kl.2) := by
      refine tsum_congr fun r ↦ ?_
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun k l ↦ (g k * t ^ k) * (f l * t ^ l))]
      dsimp only [c, f, g]; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hpow : t ^ r = t ^ k * t ^ (r - k) := by rw [← pow_add, Nat.add_sub_of_le hkr]
      rw [div_eq_mul_inv, mul_inv, hpow]; ring
    rw [hsum_anti, ← hprod, hleft, hright, hrh, hsplit, mul_inv, mul_comm]
  have hcoeff : ∀ n : ℕ, c n = h n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind N ih =>
      let a : ℕ → ℂ := fun r ↦ c r - h r
      have ha_bd : ∀ t : ℂ, ‖t‖ < 1 → Summable fun r : ℕ ↦ ‖a r * t ^ r‖ := fun t ht ↦ by
        refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun r ↦ ?_)
          ((hc_bd t ht).add (hh_bd t ht))
        dsimp only [a]; rw [sub_mul]; exact norm_sub_le _ _
      have ha_zero : ∀ k < N, a k = 0 := fun k hk ↦ sub_eq_zero.mpr (ih k hk)
      have hvan : ∀ t : ℂ, ‖t‖ < 1 → t ≠ 0 →
          (∑' m : ℕ, a (N + m) * t ^ m) = 0 := fun t ht ht0 ↦ by
        have hsub : (∑' r : ℕ, a r * t ^ r) = 0 := by
          rw [show (∑' r : ℕ, a r * t ^ r) =
              (∑' r : ℕ, c r * t ^ r) - ∑' r : ℕ, h r * t ^ r by
            rw [← (hc_bd t ht).of_norm.tsum_sub (hh_bd t ht).of_norm]
            exact tsum_congr fun r ↦ by dsimp only [a]; ring]
          exact sub_eq_zero.mpr (hc_eq t ht)
        have hsp := (ha_bd t ht).of_norm.sum_add_tsum_nat_add N
        rw [hsub] at hsp
        have hhead : (∑ k ∈ Finset.range N, a k * t ^ k) = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by rw [ha_zero k (Finset.mem_range.mp hk), zero_mul]
        rw [hhead, zero_add] at hsp
        have hsp' : (∑' m : ℕ, a (N + m) * t ^ (N + m)) = 0 := by
          simpa only [add_comm N] using hsp
        have hfac : (∑' m : ℕ, a (N + m) * t ^ (N + m)) = t ^ N * ∑' m : ℕ, a (N + m) * t ^ m := by
          rw [← tsum_mul_left]; exact tsum_congr fun m ↦ by rw [pow_add]; ring
        rw [hfac] at hsp'
        exact (mul_eq_zero.mp hsp').resolve_left (pow_ne_zero N ht0)
      have hs_tail : Summable fun m : ℕ ↦ ‖a (N + m + 1) * (1 / 2 : ℂ) ^ m‖ := by
        have h1 : Summable fun m : ℕ ↦ ‖a (N + 1 + m) * (1 / 2 : ℂ) ^ (N + 1 + m)‖ :=
          (ha_bd (1 / 2) (by norm_num)).comp_injective (add_right_injective (N + 1))
        refine (h1.mul_left ((2 : ℝ) ^ (N + 1))).congr fun m ↦ ?_
        rw [norm_mul, norm_mul, norm_pow, norm_pow, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num,
          pow_add (1 / 2 : ℝ) (N + 1) m, show N + 1 + m = N + m + 1 by omega]
        have h21 : (2 : ℝ) ^ (N + 1) * ((1 / 2 : ℝ) ^ (N + 1) * (1 / 2 : ℝ) ^ m) =
            (1 / 2 : ℝ) ^ m := by
          calc (2 : ℝ) ^ (N + 1) * ((1 / 2 : ℝ) ^ (N + 1) * (1 / 2 : ℝ) ^ m)
              = ((2 : ℝ) * (1 / 2 : ℝ)) ^ (N + 1) * (1 / 2 : ℝ) ^ m := by rw [mul_pow]; ring
            _ = (1 / 2 : ℝ) ^ m := by norm_num
        calc (2 : ℝ) ^ (N + 1) * (‖a (N + m + 1)‖ * ((1 / 2 : ℝ) ^ (N + 1) * (1 / 2 : ℝ) ^ m))
            = ‖a (N + m + 1)‖ *
                ((2 : ℝ) ^ (N + 1) * ((1 / 2 : ℝ) ^ (N + 1) * (1 / 2 : ℝ) ^ m)) := by ring
          _ = ‖a (N + m + 1)‖ * (1 / 2 : ℝ) ^ m := by rw [h21]
      let C : ℝ := ∑' m : ℕ, ‖a (N + m + 1) * (1 / 2 : ℂ) ^ m‖
      have hbound : ∀ k : ℕ, ‖a N‖ ≤ (1 / ((k : ℝ) + 2)) * C := fun k ↦ by
        let r : ℂ := ((1 / ((k : ℝ) + 2) : ℝ) : ℂ)
        have hr0 : 0 < (1 / ((k : ℝ) + 2) : ℝ) := by positivity
        have hr_half : (1 / ((k : ℝ) + 2) : ℝ) ≤ 1 / 2 :=
          one_div_le_one_div_of_le (by norm_num) (by linarith)
        have hr1 : ‖r‖ < 1 := by
          dsimp only [r]; rw [Complex.norm_real, Real.norm_of_nonneg hr0.le]; linarith
        have hr_ne : r ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
        have hv := hvan r hr1 hr_ne
        have hs_r : Summable fun m : ℕ ↦ a (N + m) * r ^ m := by
          have h1 : Summable fun m : ℕ ↦ a (N + m) * r ^ (N + m) :=
            (ha_bd r hr1).of_norm.comp_injective (add_right_injective N)
          refine (h1.mul_left (r ^ N)⁻¹).congr fun m ↦ ?_
          rw [pow_add]; field_simp [pow_ne_zero N hr_ne]
        rw [hs_r.tsum_eq_zero_add, add_zero, pow_zero, mul_one] at hv
        have haN : a N = -∑' m : ℕ, a (N + (m + 1)) * r ^ (m + 1) :=
          eq_neg_of_add_eq_zero_left hv
        have hr_norm : ‖r‖ = (1 / ((k : ℝ) + 2) : ℝ) := by
          dsimp only [r]; rw [Complex.norm_real, Real.norm_of_nonneg hr0.le]
        have hle_m : ∀ m : ℕ, ‖a (N + m + 1) * r ^ (m + 1)‖ ≤
            (1 / ((k : ℝ) + 2)) * ‖a (N + m + 1) * (1 / 2 : ℂ) ^ m‖ := fun m ↦ by
          rw [norm_mul, norm_mul, norm_pow, norm_pow, hr_norm,
            show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num, pow_succ']
          have hpow : (1 / ((k : ℝ) + 2)) ^ m ≤ (1 / 2 : ℝ) ^ m :=
            pow_le_pow_left₀ hr0.le hr_half m
          calc ‖a (N + m + 1)‖ * (1 / ((k : ℝ) + 2) * (1 / ((k : ℝ) + 2)) ^ m)
              ≤ ‖a (N + m + 1)‖ * (1 / ((k : ℝ) + 2) * (1 / 2 : ℝ) ^ m) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hpow hr0.le) (norm_nonneg _)
            _ = 1 / ((k : ℝ) + 2) * (‖a (N + m + 1)‖ * (1 / 2 : ℝ) ^ m) := by ring
        have hs_r_tail : Summable fun m : ℕ ↦ ‖a (N + m + 1) * r ^ (m + 1)‖ :=
          Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle_m
            (hs_tail.mul_left (1 / ((k : ℝ) + 2)))
        calc ‖a N‖
            = ‖∑' m : ℕ, a (N + m + 1) * r ^ (m + 1)‖ := by
              rw [haN, norm_neg]; exact congrArg norm (tsum_congr fun m ↦ by rw [add_assoc])
          _ ≤ ∑' m : ℕ, ‖a (N + m + 1) * r ^ (m + 1)‖ := norm_tsum_le_tsum_norm hs_r_tail
          _ ≤ ∑' m : ℕ, (1 / ((k : ℝ) + 2)) * ‖a (N + m + 1) * (1 / 2 : ℂ) ^ m‖ :=
              hs_r_tail.tsum_le_tsum hle_m (hs_tail.mul_left _)
          _ = (1 / ((k : ℝ) + 2)) * C := tsum_mul_left
      have hlim : Filter.Tendsto (fun k : ℕ ↦ (1 / ((k : ℝ) + 2)) * C) Filter.atTop (nhds 0) := by
        have hdiv : Filter.Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) Filter.atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop
            (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
        simpa using hdiv.mul_const C
      exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
        (le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Filter.Eventually.of_forall hbound))
        (norm_nonneg _)))
  exact hcoeff m

private lemma summable_FL_diag {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun p : ℕ × ℕ ↦
      (-q) ^ (p.1 + 1) * qBinom (q ^ 2) (p.1 + p.2) p.2 * (-q ^ 2) ^ p.2 := by
  have hq2 := norm_sq_lt_one hq
  have hinf2 : TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2
  set C : ℝ := Real.exp (‖q ^ 2‖ / (1 - ‖q ^ 2‖)) *
    ((1 + ‖q ^ 2‖) * Real.exp (‖q ^ 2‖ / (1 - ‖q ^ 2‖)) /
      ‖TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)‖) ^ 2
  have hgeom := ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_of_nonneg
    (summable_geometric_of_lt_one (norm_nonneg (q ^ 2)) hq2)
    (fun _ ↦ by positivity) (fun _ ↦ by positivity)).mul_left C
  refine (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_) hgeom).of_norm
  have hqb := qBinom_eq_qPochhammer_div_of_norm_lt_one hq2 (Nat.le_add_left p.2 p.1)
  rw [show p.1 + p.2 - p.2 = p.1 by omega] at hqb
  rw [hqb]
  have h1 := norm_qPochhammer_le_exp (q ^ 2) hq2 (p.1 + p.2)
  have h2 := norm_inv_qPochhammer_le hq2 hinf2 p.2
  have h3 := norm_inv_qPochhammer_le hq2 hinf2 p.1
  rw [norm_inv] at h2 h3
  set B : ℝ := (1 + ‖q ^ 2‖) * Real.exp (‖q ^ 2‖ / (1 - ‖q ^ 2‖)) /
    ‖TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)‖
  have hqb_bd : ‖TauCeti.qPochhammer (q ^ 2) (q ^ 2) (p.1 + p.2) /
      (TauCeti.qPochhammer (q ^ 2) (q ^ 2) p.2 *
        TauCeti.qPochhammer (q ^ 2) (q ^ 2) p.1)‖ ≤ C := by
    rw [norm_div, norm_mul, div_eq_mul_inv, mul_inv]
    calc ‖TauCeti.qPochhammer (q ^ 2) (q ^ 2) (p.1 + p.2)‖ *
            (‖TauCeti.qPochhammer (q ^ 2) (q ^ 2) p.2‖⁻¹ *
              ‖TauCeti.qPochhammer (q ^ 2) (q ^ 2) p.1‖⁻¹)
        ≤ Real.exp (‖q ^ 2‖ / (1 - ‖q ^ 2‖)) * (B * B) :=
          mul_le_mul h1 (mul_le_mul h2 h3 (by positivity) (by positivity))
            (by positivity) (by positivity)
      _ = C := by dsimp only [C, B]; ring
  rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_neg, norm_neg, pow_succ']
  calc ‖q‖ * ‖q‖ ^ p.1 * ‖TauCeti.qPochhammer (q ^ 2) (q ^ 2) (p.1 + p.2) /
          (TauCeti.qPochhammer (q ^ 2) (q ^ 2) p.2 *
            TauCeti.qPochhammer (q ^ 2) (q ^ 2) p.1)‖ * ‖q ^ 2‖ ^ p.2
      ≤ (1 * ‖q‖ ^ p.1) * C * ‖q ^ 2‖ ^ p.2 :=
        mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hq.le (by positivity)) hqb_bd
          (by positivity) (by positivity)) le_rfl (by positivity) (by positivity)
    _ = C * (‖q‖ ^ p.1 * ‖q ^ 2‖ ^ p.2) := by ring

private lemma summable_FR_diag {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun p : ℕ × ℕ ↦
      (-1 : ℂ) ^ (p.1 + 1) * q ^ ((p.1 + 1) * (p.1 + 2) / 2) *
        qBinom q (p.1 + p.2) p.1 * (-q) ^ p.2 := by
  have hinf1 : TauCeti.qPochhammerInf q q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  set C : ℝ := Real.exp (‖q‖ / (1 - ‖q‖)) *
    ((1 + ‖q‖) * Real.exp (‖q‖ / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖) ^ 2
  have hgeom := ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_of_nonneg
    (summable_geometric_of_lt_one (norm_nonneg q) hq)
    (fun _ ↦ by positivity) (fun _ ↦ by positivity)).mul_left C
  refine (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_) hgeom).of_norm
  have hqb := qBinom_eq_qPochhammer_div_of_norm_lt_one hq (Nat.le_add_right p.1 p.2)
  rw [show p.1 + p.2 - p.1 = p.2 by omega] at hqb
  rw [hqb]
  have h1 := norm_qPochhammer_le_exp q hq (p.1 + p.2)
  have h2 := norm_inv_qPochhammer_le hq hinf1 p.1
  have h3 := norm_inv_qPochhammer_le hq hinf1 p.2
  rw [norm_inv] at h2 h3
  set B : ℝ := (1 + ‖q‖) * Real.exp (‖q‖ / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖
  have hle : p.1 ≤ (p.1 + 1) * (p.1 + 2) / 2 :=
    (Nat.le_div_iff_mul_le two_pos).mpr (by nlinarith)
  have hqb_bd : ‖TauCeti.qPochhammer q q (p.1 + p.2) /
      (TauCeti.qPochhammer q q p.1 * TauCeti.qPochhammer q q p.2)‖ ≤ C := by
    rw [norm_div, norm_mul, div_eq_mul_inv, mul_inv]
    calc ‖TauCeti.qPochhammer q q (p.1 + p.2)‖ *
            (‖TauCeti.qPochhammer q q p.1‖⁻¹ * ‖TauCeti.qPochhammer q q p.2‖⁻¹)
        ≤ Real.exp (‖q‖ / (1 - ‖q‖)) * (B * B) :=
          mul_le_mul h1 (mul_le_mul h2 h3 (by positivity) (by positivity))
            (by positivity) (by positivity)
      _ = C := by dsimp only [C, B]; ring
  rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, norm_neg, norm_neg, norm_one,
    one_pow, one_mul]
  calc ‖q‖ ^ ((p.1 + 1) * (p.1 + 2) / 2) *
          ‖TauCeti.qPochhammer q q (p.1 + p.2) /
            (TauCeti.qPochhammer q q p.1 * TauCeti.qPochhammer q q p.2)‖ * ‖q‖ ^ p.2
      ≤ (‖q‖ ^ p.1 * C) * ‖q‖ ^ p.2 :=
        mul_le_mul (mul_le_mul (pow_le_pow_of_le_one (norm_nonneg q) hq.le hle) hqb_bd
          (by positivity) (by positivity)) le_rfl (by positivity) (by positivity)
    _ = C * (‖q‖ ^ p.1 * ‖q‖ ^ p.2) := by ring

/-- Series transformation $\sum_{k=0}^\infty \frac{(-q)^k}{(-q^2; q^2)_k} =
\sum_{n=0}^\infty \frac{(-1)^n q^{n(n+1)/2}}{(-q; q)_n}$ for $\lVert q \rVert < 1$. -/
theorem tsum_neg_q_div_qPochhammer_even_eq_alt_div {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' k : ℕ, (-q) ^ k / TauCeti.qPochhammer (-q ^ 2) (q ^ 2) k) =
      ∑' n : ℕ, (-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2) / TauCeti.qPochhammer (-q) q n := by
  have hq2 := norm_sq_lt_one hq
  have hinf_neg : TauCeti.qPochhammerInf (-q) q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by simpa using hq)
  have hinf_neg2 : TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 (by simpa using hq2)
  have hq_ne : ∀ r : ℕ, TauCeti.qPochhammer q q r ≠ 0 :=
    fun r ↦ qPochhammer_self_ne_zero_of_norm_lt_one hq r
  have hq2_ne : ∀ r : ℕ, TauCeti.qPochhammer (q ^ 2) (q ^ 2) r ≠ 0 :=
    fun r ↦ qPochhammer_self_ne_zero_of_norm_lt_one hq2 r
  have hL_sum : Summable fun k : ℕ ↦ ‖(-q) ^ k / TauCeti.qPochhammer (-q ^ 2) (q ^ 2) k‖ := by
    let C := (1 + ‖-q ^ 2‖) * Real.exp (‖-q ^ 2‖ / (1 - ‖q ^ 2‖)) /
      ‖TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2)‖
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left C)
    rw [div_eq_mul_inv, norm_mul, norm_pow, norm_neg, mul_comm (‖q‖ ^ k)]
    exact mul_le_mul_of_nonneg_right (norm_inv_qPochhammer_le hq2 hinf_neg2 k)
      (pow_nonneg (norm_nonneg q) k)
  have hR_sum : Summable fun n : ℕ ↦
      ‖(-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2) / TauCeti.qPochhammer (-q) q n‖ := by
    let C := (1 + ‖-q‖) * Real.exp (‖-q‖ / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf (-q) q‖
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left C)
    have hle : n ≤ n * (n + 1) / 2 := by
      have h2 := two_mul_tri n; rcases n with _ | _ <;> [simp; nlinarith]
    rw [div_eq_mul_inv, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      norm_pow, mul_comm C]
    exact mul_le_mul (pow_le_pow_of_le_one (norm_nonneg q) hq.le hle)
      (norm_inv_qPochhammer_le hq hinf_neg n) (by positivity) (by positivity)
  rw [hL_sum.of_norm.tsum_eq_zero_add, hR_sum.of_norm.tsum_eq_zero_add]
  simp only [pow_zero, one_mul, TauCeti.qPochhammer_zero, div_one]
  congr 1
  let FL : ℕ → ℕ → ℂ := fun m k ↦
    (-q) ^ (k + 1) * qBinom (q ^ 2) m (m - k) * (-q ^ 2) ^ (m - k)
  let FR : ℕ → ℕ → ℂ := fun m n ↦
    (-1 : ℂ) ^ (n + 1) * q ^ ((n + 1) * (n + 2) / 2) * qBinom q m n * (-q) ^ (m - n)
  have hFL_sum : Summable fun p : ℕ × ℕ ↦ FL (p.1 + p.2) p.1 :=
    (summable_FL_diag hq).congr fun p ↦ by
      dsimp only [FL]; rw [show p.1 + p.2 - p.1 = p.2 by omega]
  have hFR_sum : Summable fun p : ℕ × ℕ ↦ FR (p.1 + p.2) p.1 :=
    (summable_FR_diag hq).congr fun p ↦ by
      dsimp only [FR]; rw [show p.1 + p.2 - p.1 = p.2 by omega]
  have hLHS : (∑' k : ℕ, (-q) ^ (k + 1) / TauCeti.qPochhammer (-q ^ 2) (q ^ 2) (k + 1)) =
      ∑' m : ℕ, ∑ k ∈ Finset.range (m + 1), FL m k := by
    rw [tsum_range_triangular hFL_sum]
    refine tsum_congr fun k ↦ ?_
    have hb := (tsum_qBinomial_pow (k + 1) hq2 (z := -q ^ 2) (by simpa using hq2)).symm
    have hterm : (-q) ^ (k + 1) / TauCeti.qPochhammer (-q ^ 2) (q ^ 2) (k + 1) =
        (-q) ^ (k + 1) * ∑' j : ℕ,
          TauCeti.qPochhammer ((q ^ 2) ^ (k + 1)) (q ^ 2) j /
            TauCeti.qPochhammer (q ^ 2) (q ^ 2) j * (-q ^ 2) ^ j := by
      rw [← hb]; ring
    rw [hterm, ← tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    dsimp only [FL]
    rw [show k + j - k = j by omega]
    have hqb := qBinom_eq_qPochhammer_div_of_norm_lt_one hq2 (Nat.le_add_left j k)
    rw [show k + j - j = k by omega] at hqb
    have hadd := TauCeti.qPochhammer_add (q ^ 2) (q ^ 2) k j
    rw [← pow_succ'] at hadd
    rw [hqb, hadd]
    have h1 := hq2_ne j
    have h2 := hq2_ne k
    field_simp [h1, h2]
  have hRHS : (∑' n : ℕ, (-1 : ℂ) ^ (n + 1) * q ^ ((n + 1) * (n + 2) / 2) /
        TauCeti.qPochhammer (-q) q (n + 1)) =
      ∑' m : ℕ, ∑ n ∈ Finset.range (m + 1), FR m n := by
    rw [tsum_range_triangular hFR_sum]
    refine tsum_congr fun n ↦ ?_
    have hb := (tsum_qBinomial_pow (n + 1) hq (z := -q) (by simpa using hq)).symm
    have hterm : (-1 : ℂ) ^ (n + 1) * q ^ ((n + 1) * (n + 2) / 2) /
          TauCeti.qPochhammer (-q) q (n + 1) =
        (-1 : ℂ) ^ (n + 1) * q ^ ((n + 1) * (n + 2) / 2) * ∑' j : ℕ,
          TauCeti.qPochhammer (q ^ (n + 1)) q j / TauCeti.qPochhammer q q j * (-q) ^ j := by
      rw [← hb]; ring
    rw [hterm, ← tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    dsimp only [FR]
    rw [show n + j - n = j by omega]
    have hqb := qBinom_eq_qPochhammer_div_of_norm_lt_one hq (Nat.le_add_right n j)
    rw [show n + j - n = j by omega] at hqb
    have hadd := TauCeti.qPochhammer_add q q n j
    rw [← pow_succ'] at hadd
    rw [hqb, hadd]
    have h1 := hq_ne n
    have h2 := hq_ne j
    field_simp [h1, h2]
  rw [hLHS, hRHS]
  refine tsum_congr fun m ↦ ?_
  have hL_row : (∑ k ∈ Finset.range (m + 1), FL m k) =
      (-1 : ℂ) ^ (m + 1) * q ^ (m + 1) * TauCeti.qPochhammer (-q) q m := by
    have hpow : ∀ k ∈ Finset.range (m + 1),
        FL m k = (-1 : ℂ) ^ (m + 1) * q ^ (m + 1) *
          TauCeti.qPochhammer (q ^ 2) (q ^ 2) m *
          (q ^ (m - k) / (TauCeti.qPochhammer (q ^ 2) (q ^ 2) k *
            TauCeti.qPochhammer (q ^ 2) (q ^ 2) (m - k))) := fun k hk ↦ by
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hqb := qBinom_eq_qPochhammer_div_of_norm_lt_one hq2 (Nat.sub_le m k)
      rw [show m - (m - k) = k by omega] at hqb
      dsimp only [FL]
      rw [hqb, neg_pow q (k + 1), neg_pow (q ^ 2) (m - k), ← pow_mul q 2 (m - k)]
      have hsign : (-1 : ℂ) ^ (k + 1) * (-1 : ℂ) ^ (m - k) = (-1 : ℂ) ^ (m + 1) := by
        rw [← pow_add, show k + 1 + (m - k) = m + 1 by omega]
      have hexp : q ^ (k + 1) * q ^ (2 * (m - k)) = q ^ (m + 1) * q ^ (m - k) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      calc (-1 : ℂ) ^ (k + 1) * q ^ (k + 1) *
              (TauCeti.qPochhammer (q ^ 2) (q ^ 2) m /
                (TauCeti.qPochhammer (q ^ 2) (q ^ 2) (m - k) *
                  TauCeti.qPochhammer (q ^ 2) (q ^ 2) k)) *
              ((-1 : ℂ) ^ (m - k) * q ^ (2 * (m - k)))
          = ((-1 : ℂ) ^ (k + 1) * (-1 : ℂ) ^ (m - k)) * (q ^ (k + 1) * q ^ (2 * (m - k))) *
              TauCeti.qPochhammer (q ^ 2) (q ^ 2) m /
              (TauCeti.qPochhammer (q ^ 2) (q ^ 2) k *
                TauCeti.qPochhammer (q ^ 2) (q ^ 2) (m - k)) := by ring
        _ = (-1 : ℂ) ^ (m + 1) * q ^ (m + 1) * TauCeti.qPochhammer (q ^ 2) (q ^ 2) m *
              (q ^ (m - k) / (TauCeti.qPochhammer (q ^ 2) (q ^ 2) k *
                TauCeti.qPochhammer (q ^ 2) (q ^ 2) (m - k))) := by
            rw [hsign, hexp]; ring
    rw [Finset.sum_congr rfl hpow, ← Finset.mul_sum]
    have hflip : (∑ k ∈ Finset.range (m + 1),
          q ^ (m - k) / (TauCeti.qPochhammer (q ^ 2) (q ^ 2) k *
            TauCeti.qPochhammer (q ^ 2) (q ^ 2) (m - k))) =
        ∑ k ∈ Finset.range (m + 1),
          q ^ k / (TauCeti.qPochhammer (q ^ 2) (q ^ 2) k *
            TauCeti.qPochhammer (q ^ 2) (q ^ 2) (m - k)) := by
      rw [← Finset.sum_range_reflect (fun k ↦ q ^ k / (TauCeti.qPochhammer (q ^ 2) (q ^ 2) k *
        TauCeti.qPochhammer (q ^ 2) (q ^ 2) (m - k))) (m + 1)]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      simp only [Nat.succ_sub_succ_eq_sub, tsub_zero]
      rw [show m - (m - k) = k by omega]; ring
    rw [hflip, qPochhammer_sq_inv_sum hq m, mul_assoc, qPochhammer_sq_sq q q m]
    field_simp [hq_ne m]
  have hR_row : (∑ n ∈ Finset.range (m + 1), FR m n) =
      (-1 : ℂ) ^ (m + 1) * q ^ (m + 1) * TauCeti.qPochhammer (-q) q m := by
    have hpow : ∀ n ∈ Finset.range (m + 1),
        FR m n = (-1 : ℂ) ^ (m + 1) * q ^ (m + 1) *
          ((-1 : ℂ) ^ n * q ^ (n.choose 2) * qBinom q m n * (-q) ^ n) := fun n hn ↦ by
      have hnm : n ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
      dsimp only [FR]
      rw [neg_pow q (m - n), neg_pow q n]
      have htri : (n + 1) * (n + 2) / 2 + (m - n) = m + 1 + (n.choose 2 + n) := by
        have h1 := two_mul_tri (n + 1)
        have h2 := two_mul_choose_two n
        refine Nat.eq_of_mul_eq_mul_left two_pos ?_
        rw [mul_add, h1, show 2 * (m + 1 + (n.choose 2 + n)) =
          2 * m + 2 + 2 * n.choose 2 + 2 * n by ring, h2]
        rcases n with _ | n'
        · simp; omega
        · simp only [Nat.add_sub_cancel]; zify [hnm]; ring
      have hsign : (-1 : ℂ) ^ (n + 1) * (-1 : ℂ) ^ (m - n) =
          (-1 : ℂ) ^ (m + 1) * ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) := by
        calc (-1 : ℂ) ^ (n + 1) * (-1 : ℂ) ^ (m - n)
            = (-1 : ℂ) ^ (n + 1 + (m - n)) := (pow_add (-1) _ _).symm
          _ = (-1 : ℂ) ^ (m + 1) * 1 := by rw [show n + 1 + (m - n) = m + 1 by omega, mul_one]
          _ = (-1 : ℂ) ^ (m + 1) * ((-1 : ℂ) ^ 2) ^ n := by norm_num
          _ = (-1 : ℂ) ^ (m + 1) * ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) := by
              rw [← pow_mul, two_mul, pow_add (-1 : ℂ) n n]
      calc (-1 : ℂ) ^ (n + 1) * q ^ ((n + 1) * (n + 2) / 2) * qBinom q m n *
              ((-1 : ℂ) ^ (m - n) * q ^ (m - n))
          = ((-1 : ℂ) ^ (n + 1) * (-1 : ℂ) ^ (m - n)) *
              q ^ ((n + 1) * (n + 2) / 2 + (m - n)) * qBinom q m n := by
            rw [pow_add]; ring
        _ = (-1 : ℂ) ^ (m + 1) * q ^ (m + 1) *
              ((-1 : ℂ) ^ n * q ^ (n.choose 2) * qBinom q m n * ((-1 : ℂ) ^ n * q ^ n)) := by
            rw [hsign, htri, pow_add q (m + 1), pow_add q (n.choose 2)]; ring
    rw [Finset.sum_congr rfl hpow, ← Finset.mul_sum, ← qPochhammer_eq_sum_qBinom]
  rw [hL_row, hR_row]

/-- Rogers's false theta identity: $(q; q)_\infty T_e(q) = P(q)$ for $\lVert q \rVert < 1$. -/
theorem analyticTe_eq_div_pentagonal {q : ℂ} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf q q * analyticTe q = analyticP q := by
  by_cases hq0 : q = 0
  · subst hq0
    rw [TauCeti.qPochhammerInf_zero_right, sub_zero]
    rw [analyticTe, tsum_eq_single 0 (fun m hm ↦ by simp [hm]),
      analyticP, tsum_eq_single 0 (fun n hn ↦ by
        rcases n with _ | n'
        · exact absurd rfl hn
        · have hpos : 0 < (n' + 1) * (3 * (n' + 1) + 1) / 2 :=
            Nat.div_pos (by nlinarith) two_pos
          simp [zero_pow hpos.ne'])]
    simp
  · have hq2 := norm_sq_lt_one hq
    have hinf_neg : TauCeti.qPochhammerInf (-q) q ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by simpa using hq)
    have hinf_q : TauCeti.qPochhammerInf q q ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
    have hheine := heine_first_transform (-1 : ℂ) (b := -q) (c := 0) (q := q ^ 2) (z := q ^ 2)
      hq2 hq2 (by simpa using hq) (neg_ne_zero.mpr hq0) (fun k ↦ by simp) fun k ↦ by
        intro h
        have hnorm : ‖(-1 : ℂ) * q ^ 2 * (q ^ 2) ^ k‖ < 1 := by
          rw [norm_mul, norm_mul, norm_neg, norm_one, one_mul, norm_pow (q ^ 2) k]
          calc ‖q ^ 2‖ * ‖q ^ 2‖ ^ k ≤ ‖q ^ 2‖ * 1 :=
                mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hq2.le) (norm_nonneg _)
            _ < 1 := by simpa using hq2
        rw [h, norm_one] at hnorm; exact lt_irrefl _ hnorm
    have hphi_L : phi21 (-1 : ℂ) (-q) 0 (q ^ 2) (q ^ 2) = analyticTe q := by
      rw [phi21_def, analyticTe_def]
      refine tsum_congr fun m ↦ ?_
      rw [basicHypergeomTerm_def, Fin.prod_univ_two, Fin.prod_univ_one,
        show ((1 : ℤ) + (1 : ℕ) - (2 : ℕ)) = 0 from rfl, zpow_zero, mul_one]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have h0 : TauCeti.qPochhammer (0 : ℂ) (q ^ 2) m = 1 := by
        induction m with
        | zero => simp
        | succ m ih => rw [TauCeti.qPochhammer_succ, ih]; simp
      have hodd : TauCeti.qPochhammer (-1 : ℂ) (q ^ 2) m *
            TauCeti.qPochhammer (-q) (q ^ 2) m =
          TauCeti.qPochhammer (-1 : ℂ) q (2 * m) := by
        have := qPochhammer_two_mul (-1 : ℂ) q m
        rw [show (-1 : ℂ) * q = -q by ring] at this
        exact this.symm
      rw [h0, mul_one, ← hodd]; ring
    have hphi_R : phi21 ((0 : ℂ) / (-q)) (q ^ 2) (-1 * q ^ 2) (q ^ 2) (-q) =
        ∑' k : ℕ, (-q) ^ k / TauCeti.qPochhammer (-q ^ 2) (q ^ 2) k := by
      rw [phi21_def]
      refine tsum_congr fun k ↦ ?_
      rw [basicHypergeomTerm_def, Fin.prod_univ_two, Fin.prod_univ_one,
        show ((1 : ℤ) + (1 : ℕ) - (2 : ℕ)) = 0 from rfl, zpow_zero, mul_one]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have h0 : TauCeti.qPochhammer ((0 : ℂ) / (-q)) (q ^ 2) k = 1 := by
        rw [zero_div]
        induction k with
        | zero => simp
        | succ k ih => rw [TauCeti.qPochhammer_succ, ih]; simp
      rw [h0, one_mul, show (-1 : ℂ) * q ^ 2 = -q ^ 2 by ring]
      have hne : TauCeti.qPochhammer (q ^ 2) (q ^ 2) k ≠ 0 :=
        qPochhammer_self_ne_zero_of_norm_lt_one hq2 k
      field_simp [hne]
    rw [hphi_L, hphi_R] at hheine
    have hfac : TauCeti.qPochhammerInf (-q) (q ^ 2) *
          TauCeti.qPochhammerInf (-1 * q ^ 2) (q ^ 2) /
        (TauCeti.qPochhammerInf 0 (q ^ 2) * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) =
        (TauCeti.qPochhammerInf q q)⁻¹ := by
      rw [TauCeti.qPochhammerInf_zero_left, one_mul, show (-1 : ℂ) * q ^ 2 = -q ^ 2 by ring,
        ← show TauCeti.qPochhammerInf (-q) q =
          TauCeti.qPochhammerInf (-q) (q ^ 2) * TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) by
          have := qPochhammerInf_eq_mul_even_odd (-q) hq
          rw [show -q * q = -q ^ 2 by ring] at this; exact this,
        QSeries.qPochhammerInf_sq_eq_mul_neg hq]
      field_simp [hinf_neg, hinf_q]
    rw [hheine, hfac, ← mul_assoc, mul_inv_cancel₀ hinf_q, one_mul,
      tsum_neg_q_div_qPochhammer_even_eq_alt_div hq, ← tsum_analyticP_eq_alt_div hq]

end RogersTe

end Papers.arxiv_2607_07145
