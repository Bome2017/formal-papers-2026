module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniil Dmitriev, Zhihan Huang, Yuting Wei,
   "Provably adaptive sampling with uniform and remasking discrete diffusion models",
   arXiv:2608.23554 (v1), https://arxiv.org/abs/2608.23554. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_23554.ErrorDecomp

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# CTMC KL Dissipation and Multi-Step Error Decomposition

This module proves the continuous-time Markov chain Kullback–Leibler dissipation inequality
and Proposition 2 (`\label{thm:main-err-decomp}`, `results.tex`, lines 38–54, and
`appendix/proofs_main.tex`, lines 146–180) of `arXiv:2608.23554v1` directly under standard
Lean axioms:

1. **Chain rule and data processing inequality (`klDiv_chain_rule`, `klDiv_chain_rule_of_dom`,
   `klDiv_marginal_le_joint`, `klDiv_marginal_le_joint_of_dom`)**.
2. **Pointwise reverse-CTMC KL dissipation rate inequalities (`kl_ctmc_rate_ineq`,
   `kl_two_reverse_ctmc_rate_ineq`)**.
3. **Continuous-time CTMC KL dissipation integral bounds (`klDiv_ctmc_le_bregmanIS`,
   `klDiv_two_reverse_ctmc_le_bregmanIS`)**.
4. **One-step and $N$-step KL error decomposition (`thm_main_err_decomp`,
   `thm_main_err_decomp_multiStep`)**.

## Main declarations

- `Papers.arxiv_2608_23554.klDiv_chain_rule`,
  `Papers.arxiv_2608_23554.klDiv_chain_rule_of_dom`,
  `Papers.arxiv_2608_23554.klDiv_marginal_le_joint`,
  `Papers.arxiv_2608_23554.klDiv_marginal_le_joint_of_dom`.
- `Papers.arxiv_2608_23554.kl_ctmc_rate_ineq`,
  `Papers.arxiv_2608_23554.kl_two_reverse_ctmc_rate_ineq`,
  `Papers.arxiv_2608_23554.klDiv_ctmc_le_bregmanIS`,
  `Papers.arxiv_2608_23554.klDiv_two_reverse_ctmc_le_bregmanIS`.
- `Papers.arxiv_2608_23554.thm_main_err_decomp`,
  `Papers.arxiv_2608_23554.thm_main_err_decomp_multiStep`.
-/

public section

noncomputable section

open Finset InformationTheory MeasureTheory Real
open scoped BigOperators Matrix

namespace Papers.arxiv_2608_23554

section KLDissipationAndProp2

variable {α β V : Type*} {d : ℕ}

private lemma continuousOn_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (S : Set ℝ)
    (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun t ↦ ∑ i ∈ s, f i t) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    have h1 := hf a (mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (mem_insert_of_mem hi)
    convert h1.add h2 using 2 with t
    exact sum_insert ha

private lemma intervalIntegral_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    (∫ t in a..b, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h1 := hf i (mem_insert_self i s)
    have h2 : IntervalIntegrable (fun t ↦ ∑ j ∈ s, f j t) MeasureTheory.volume a b := by
      convert IntervalIntegrable.sum s fun j hj ↦ hf j (mem_insert_of_mem hj) using 1
      ext t
      simp
    simp_rw [sum_insert hi]
    rw [intervalIntegral.integral_add h1 h2, ih fun j hj ↦ hf j (mem_insert_of_mem hj)]

/-- **Chain rule of Kullback–Leibler divergence** on finite product spaces under support
dominance (`0 < q x y → 0 < p x y`) and positive second marginals. -/
theorem klDiv_chain_rule_of_dom [Fintype α] [Fintype β]
    {q p : α → β → ℝ}
    (hq_nn : ∀ x y, 0 ≤ q x y)
    (_hp_nn : ∀ x y, 0 ≤ p x y)
    (hp_dom : ∀ x y, 0 < q x y → 0 < p x y)
    (hp2_pos : ∀ y : β, 0 < ∑ x : α, p x y) :
    let q2 : β → ℝ := fun y ↦ ∑ x : α, q x y
    let p2 : β → ℝ := fun y ↦ ∑ x : α, p x y
    let qCond : β → α → ℝ := fun y x ↦ q x y / q2 y
    let pCond : β → α → ℝ := fun y x ↦ p x y / p2 y
    discreteKLDiv (fun xy : α × β ↦ q xy.1 xy.2) (fun xy : α × β ↦ p xy.1 xy.2) =
      discreteKLDiv q2 p2 + ∑ y : β, q2 y * discreteKLDiv (qCond y) (pCond y) := by
  intro q2 p2 qCond pCond
  have hq2_nn : ∀ y : β, 0 ≤ q2 y := fun y ↦ sum_nonneg fun x _ ↦ hq_nn x y
  simp_rw [discreteKLDiv_eq_sum, Fintype.sum_prod_type]
  rw [sum_comm, ← sum_add_distrib]
  refine sum_congr rfl fun y _ ↦ ?_
  by_cases hq2y : q2 y = 0
  · have hqxy0 : ∀ x : α, q x y = 0 := fun x ↦
      (sum_eq_zero_iff_of_nonneg fun a _ ↦ hq_nn a y).mp hq2y x (mem_univ x)
    simp [hq2y, hqxy0]
  · have hq2y_pos : 0 < q2 y := lt_of_le_of_ne (hq2_nn y) (Ne.symm hq2y)
    rw [mul_sum]
    have hsplit : q2 y * Real.log (q2 y / p2 y) =
        ∑ x : α, q x y * Real.log (q2 y / p2 y) := by
      rw [← sum_mul]
    rw [hsplit, ← sum_add_distrib]
    refine sum_congr rfl fun x _ ↦ ?_
    by_cases hqxy : q x y = 0
    · simp [hqxy, qCond]
    · have hqxy_pos : 0 < q x y := lt_of_le_of_ne (hq_nn x y) (Ne.symm hqxy)
      have hpxy_pos : 0 < p x y := hp_dom x y hqxy_pos
      have hp2y : p2 y ≠ 0 := (hp2_pos y).ne'
      have hdiv_eq : q x y / p x y = (q2 y / p2 y) * (qCond y x / pCond y x) := by
        dsimp only [qCond, pCond]
        field_simp [hq2y, hp2y, hpxy_pos.ne']
      rw [hdiv_eq, Real.log_mul (div_pos hq2y_pos (hp2_pos y)).ne'
        (div_pos (div_pos hqxy_pos hq2y_pos) (div_pos hpxy_pos (hp2_pos y))).ne']
      have hcancel : q2 y * (qCond y x * Real.log (qCond y x / pCond y x)) =
          q x y * Real.log (qCond y x / pCond y x) := by
        dsimp only [qCond]
        rw [← mul_assoc, mul_div_cancel₀ _ hq2y]
      rw [hcancel]
      ring

/-- **Chain rule of Kullback–Leibler divergence** on finite product spaces:
for joint distributions $q, p : \alpha \times \beta \to \mathbb{R}$ with marginals
$q_2(y) = \sum_x q(x, y)$, $p_2(y) = \sum_x p(x, y)$ and conditionals
$q_{1\mid 2}(x \mid y) = q(x, y) / q_2(y)$, $p_{1\mid 2}(x \mid y) = p(x, y) / p_2(y)$,
$$\mathrm{KL}(q \| p) = \mathrm{KL}(q_2 \| p_2) +
  \sum_y q_2(y) \, \mathrm{KL}(q_{1\mid 2}(\cdot \mid y) \| p_{1\mid 2}(\cdot \mid y)).$$ -/
theorem klDiv_chain_rule [Fintype α] [Nonempty α] [Fintype β]
    {q p : α → β → ℝ}
    (hq_nn : ∀ x y, 0 ≤ q x y)
    (hp_pos : ∀ x y, 0 < p x y) :
    let q2 : β → ℝ := fun y ↦ ∑ x : α, q x y
    let p2 : β → ℝ := fun y ↦ ∑ x : α, p x y
    let qCond : β → α → ℝ := fun y x ↦ q x y / q2 y
    let pCond : β → α → ℝ := fun y x ↦ p x y / p2 y
    discreteKLDiv (fun xy : α × β ↦ q xy.1 xy.2) (fun xy : α × β ↦ p xy.1 xy.2) =
      discreteKLDiv q2 p2 + ∑ y : β, q2 y * discreteKLDiv (qCond y) (pCond y) :=
  klDiv_chain_rule_of_dom hq_nn (fun x y ↦ (hp_pos x y).le) (fun x y _ ↦ hp_pos x y)
    (fun y ↦ sum_pos (fun x _ ↦ hp_pos x y) Finset.univ_nonempty)

/-- **Data processing inequality (marginal monotonicity) of KL divergence** under support
dominance (`0 < q x y → 0 < p x y`) and positive first marginals. -/
theorem klDiv_marginal_le_joint_of_dom [Fintype α] [Fintype β]
    {q p : α → β → ℝ}
    (hq_nn : ∀ x y, 0 ≤ q x y)
    (hp_nn : ∀ x y, 0 ≤ p x y)
    (hp_dom : ∀ x y, 0 < q x y → 0 < p x y)
    (hp1_pos : ∀ x : α, 0 < ∑ y : β, p x y) :
    let q1 : α → ℝ := fun x ↦ ∑ y : β, q x y
    let p1 : α → ℝ := fun x ↦ ∑ y : β, p x y
    discreteKLDiv q1 p1 ≤
      discreteKLDiv (fun xy : α × β ↦ q xy.1 xy.2) (fun xy : α × β ↦ p xy.1 xy.2) := by
  intro q1 p1
  have hq1_nn : ∀ x : α, 0 ≤ q1 x := fun x ↦ sum_nonneg fun y _ ↦ hq_nn x y
  rw [discreteKLDiv_eq_sum, discreteKLDiv_eq_sum, Fintype.sum_prod_type]
  refine sum_le_sum fun x _ ↦ ?_
  by_cases hq1x : q1 x = 0
  · have hqxy0 : ∀ y : β, q x y = 0 := fun y ↦
      (sum_eq_zero_iff_of_nonneg fun b _ ↦ hq_nn x b).mp hq1x y (mem_univ y)
    simp [hq1x, hqxy0]
  · have hq1x_pos : 0 < q1 x := lt_of_le_of_ne (hq1_nn x) (Ne.symm hq1x)
    have hge :
        ∑ y : β, q x y * (1 - (p x y / p1 x) / (q x y / q1 x)) ≤
          ∑ y : β, (q x y * Real.log (q x y / p x y) - q x y * Real.log (q1 x / p1 x)) := by
      refine sum_le_sum fun y _ ↦ ?_
      by_cases hqxy : q x y = 0
      · simp [hqxy]
      · have hqxy_pos : 0 < q x y := lt_of_le_of_ne (hq_nn x y) (Ne.symm hqxy)
        have hpxy_pos : 0 < p x y := hp_dom x y hqxy_pos
        have hratio_pos : 0 < (p x y / p1 x) / (q x y / q1 x) :=
          div_pos (div_pos hpxy_pos (hp1_pos x)) (div_pos hqxy_pos hq1x_pos)
        have hlog := Real.log_le_sub_one_of_pos hratio_pos
        have hlog_eq : Real.log ((p x y / p1 x) / (q x y / q1 x)) =
            Real.log (q1 x / p1 x) - Real.log (q x y / p x y) := by
          have hr : (p x y / p1 x) / (q x y / q1 x) = (q1 x / p1 x) / (q x y / p x y) := by
            field_simp [(hp1_pos x).ne', hpxy_pos.ne', hqxy, hq1x]
          rw [hr, Real.log_div (div_pos hq1x_pos (hp1_pos x)).ne'
            (div_pos hqxy_pos hpxy_pos).ne']
        have hmul := mul_le_mul_of_nonneg_left hlog hqxy_pos.le
        rw [hlog_eq] at hmul
        linarith
    have hlhs_ge : 0 ≤ ∑ y : β, q x y * (1 - (p x y / p1 x) / (q x y / q1 x)) := by
      have hterm : ∀ y : β,
          q x y - q1 x * (p x y / p1 x) ≤
            q x y * (1 - (p x y / p1 x) / (q x y / q1 x)) := by
        intro y
        by_cases hqxy : q x y = 0
        · rw [hqxy]
          have hnn : 0 ≤ q1 x * (p x y / p1 x) :=
            mul_nonneg hq1x_pos.le (div_nonneg (hp_nn x y) (hp1_pos x).le)
          linarith
        · have heq : q x y * (1 - (p x y / p1 x) / (q x y / q1 x)) =
              q x y - q1 x * (p x y / p1 x) := by
            field_simp [hqxy, hq1x, (hp1_pos x).ne']
          linarith
      have hsum_le := sum_le_sum fun y (_ : y ∈ univ) ↦ hterm y
      simp_rw [sum_sub_distrib, ← mul_sum, ← sum_div] at hsum_le
      have h0 : q1 x - q1 x * (p1 x / p1 x) = 0 := by
        rw [div_self (hp1_pos x).ne', mul_one, sub_self]
      linarith
    rw [sum_sub_distrib, ← sum_mul] at hge
    change ∑ y : β, q x y * (1 - (p x y / p1 x) / (q x y / q1 x)) ≤
      (∑ y : β, q x y * Real.log (q x y / p x y)) - q1 x * Real.log (q1 x / p1 x) at hge
    linarith

/-- **Data processing inequality (marginal monotonicity) of KL divergence**:
$\mathrm{KL}(q_1 \| p_1) \le \mathrm{KL}(q \| p)$ for finite joint distributions $q, p$. -/
theorem klDiv_marginal_le_joint [Fintype α] [Fintype β] [Nonempty β]
    {q p : α → β → ℝ}
    (hq_nn : ∀ x y, 0 ≤ q x y)
    (hp_pos : ∀ x y, 0 < p x y) :
    let q1 : α → ℝ := fun x ↦ ∑ y : β, q x y
    let p1 : α → ℝ := fun x ↦ ∑ y : β, p x y
    discreteKLDiv q1 p1 ≤
      discreteKLDiv (fun xy : α × β ↦ q xy.1 xy.2) (fun xy : α × β ↦ p xy.1 xy.2) :=
  klDiv_marginal_le_joint_of_dom hq_nn (fun x y ↦ (hp_pos x y).le) (fun x y _ ↦ hp_pos x y)
    (fun x ↦ sum_pos (fun y _ ↦ hp_pos x y) Finset.univ_nonempty)

/-- Elementary Itakura–Saito log-linear upper bound: for any $a \ge 0$, $b \ge 0$, and $r > 0$
such that $b = 0 \implies a = 0$ and $b > 0 \implies a > 0$,
$$b \log r + a (1 - r) \le b \cdot \mathrm{bregmanIS}(a, b).$$ -/
lemma bregmanIS_log_linear_bound {a b r : ℝ}
    (hb_nn : 0 ≤ b) (hr : 0 < r)
    (hb0 : b = 0 → a = 0) (hb_pos_a : 0 < b → 0 < a) :
    b * Real.log r + a * (1 - r) ≤ b * bregmanIS a b := by
  by_cases hb : b = 0
  · subst hb
    rw [hb0 rfl]
    simp
  · have hb_pos : 0 < b := lt_of_le_of_ne hb_nn (Ne.symm hb)
    have ha_pos : 0 < a := hb_pos_a hb_pos
    have hlog := Real.log_le_sub_one_of_pos (div_pos (mul_pos ha_pos hr) hb_pos)
    have hlog_eq : Real.log (a * r / b) = Real.log (a / b) + Real.log r := by
      rw [mul_div_right_comm, Real.log_mul (div_pos ha_pos hb_pos).ne' hr.ne']
    have hmul := mul_le_mul_of_nonneg_left hlog hb_pos.le
    rw [hlog_eq] at hmul
    have hdiv : b * (a * r / b - 1) = a * r - b := by
      field_simp [hb]
    rw [hdiv] at hmul
    rw [bregmanIS_def]
    have hb_rhs : b * (a / b - 1 - Real.log (a / b)) = a - b - b * Real.log (a / b) := by
      field_simp [hb]
    linarith

/-- **Pointwise two-generator reverse-CTMC KL dissipation inequality**:
for two reverse CTMCs with rates $R_1 = \mathrm{reverseRateMatrix}(Q, s^{\mathrm{true}})$ and
$R_2 = \mathrm{reverseRateMatrix}(Q, \widehat{s})$ sharing the same forward token rate table
`qtok`, the instantaneous KL time-derivative is bounded above by the expected total Itakura–Saito
divergence rate. -/
theorem kl_two_reverse_ctmc_rate_ineq [Fintype V] [DecidableEq V]
    (qtok : Matrix V V ℝ) (hqtok : ∀ a b : V, a ≠ b → 0 ≤ qtok a b)
    (q p : (Fin d → V) → ℝ)
    (hq_nn : ∀ x : Fin d → V, 0 ≤ q x)
    (hp_nn : ∀ x : Fin d → V, 0 ≤ p x)
    (hp_dom : ∀ x : Fin d → V, 0 < q x → 0 < p x)
    (sTrue : (Fin d → V) → (Fin d → V) → ℝ)
    (hsTrue_pos : ∀ x i b, 0 < sTrue (updateCoord x i b) x)
    (hsTrue_self : ∀ x, sTrue x x = 1)
    (sHatP : Fin d → V → ℝ) (hsHatP : ∀ i a, 0 < sHatP i a)
    (hqDeriv_zero : ∀ x : Fin d → V, q x = 0 →
      ∑ y : Fin d → V, q y * reverseRateMatrix (productRateMatrix d qtok) sTrue y x = 0) :
    let Q := productRateMatrix d qtok
    let R1 := reverseRateMatrix Q sTrue
    let qDeriv : (Fin d → V) → ℝ := fun x ↦ ∑ y : Fin d → V, q y * R1 y x
    let R2 := reverseRateMatrix Q (estScore (fun i _ ↦ sHatP i))
    let pDeriv : (Fin d → V) → ℝ := fun x ↦ ∑ y : Fin d → V, p y * R2 y x
    let sHat := estScore (fun i _ ↦ sHatP i)
    (∑ x ∈ univ.filter (fun x ↦ 0 < q x),
      (qDeriv x * Real.log (q x / p x) + qDeriv x - (q x / p x) * pDeriv x)) ≤
    ∑ x : Fin d → V, q x *
      ∑ i : Fin d, ∑ b : V,
        qtok b (x i) * sTrue (updateCoord x i b) x *
          bregmanIS (sHat (updateCoord x i b) x) (sTrue (updateCoord x i b) x) := by
  intro Q R1 qDeriv R2 pDeriv sHat
  have hQ_off : ∀ x y : Fin d → V, x ≠ y → 0 ≤ Q x y :=
    (isRateMatrix_productRateMatrix d hqtok).1
  have hQ_ham : ∀ x y : Fin d → V, y ≠ x → hammingDist y x ≠ 1 → Q y x = 0 := fun x y hyx hnd ↦
    productRateMatrix_of_two_le_hammingDist qtok
      (lt_of_le_of_ne (Nat.succ_le_of_lt (hammingDist_pos.mpr hyx)) (Ne.symm hnd))
  have hsTrue_ham : ∀ x y : Fin d → V, hammingDist y x = 1 → 0 < sTrue y x := by
    intro x y hdist
    rw [hammingDist_comm] at hdist
    obtain ⟨i, _, hy⟩ := hammingDist_eq_one_iff.mp hdist
    rw [hy]
    exact hsTrue_pos x i (y i)
  have hsHat_ham : ∀ x y : Fin d → V, hammingDist y x = 1 → 0 < sHat y x := by
    intro x y hdist
    rw [hammingDist_comm] at hdist
    obtain ⟨i, hne, hy⟩ := hammingDist_eq_one_iff.mp hdist
    rw [hy]
    dsimp only [sHat]
    rw [estScore_updateCoord _ x i hne]
    exact div_pos (hsHatP i (y i)) (hsHatP i (x i))
  have hrev_row : ∀ (s' : (Fin d → V) → (Fin d → V) → ℝ) (x : Fin d → V),
      ∑ y : Fin d → V, reverseRateMatrix Q s' x y = 0 := by
    intro s' x
    rw [← add_sum_erase univ _ (mem_univ x), reverseRateMatrix_diag]
    have hoff : (∑ y ∈ univ.erase x, reverseRateMatrix Q s' x y) =
        ∑ y ∈ univ.erase x, Q y x * s' y x :=
      sum_congr rfl fun y hy ↦ reverseRateMatrix_offDiag _ _ (ne_of_mem_erase hy).symm
    linarith
  have hR1_off : ∀ x y : Fin d → V, x ≠ y → 0 ≤ R1 x y := fun x y hxy ↦ by
    dsimp only [R1]; rw [reverseRateMatrix_offDiag _ _ hxy]
    by_cases h1 : hammingDist y x = 1
    · exact mul_nonneg (hQ_off y x hxy.symm) (hsTrue_ham x y h1).le
    · rw [hQ_ham x y hxy.symm h1, zero_mul]
  have hR2_off : ∀ x y : Fin d → V, x ≠ y → 0 ≤ R2 x y := fun x y hxy ↦ by
    dsimp only [R2]; rw [reverseRateMatrix_offDiag _ _ hxy]
    by_cases h1 : hammingDist y x = 1
    · exact mul_nonneg (hQ_off y x hxy.symm) (hsHat_ham x y h1).le
    · rw [hQ_ham x y hxy.symm h1, zero_mul]
  have hR1_zero : ∀ x y : Fin d → V, x ≠ y → R1 x y = 0 → R2 x y = 0 := fun x y hxy h1 ↦ by
    dsimp only [R1, R2] at h1 ⊢; rw [reverseRateMatrix_offDiag _ _ hxy] at h1 ⊢
    by_cases hd : hammingDist y x = 1
    · rcases mul_eq_zero.mp h1 with hQ0 | hs0
      · rw [hQ0, zero_mul]
      · exact absurd hs0 (hsTrue_ham x y hd).ne'
    · rw [hQ_ham x y hxy.symm hd, zero_mul]
  have hR1_pos : ∀ x y : Fin d → V, x ≠ y → 0 < R1 x y → 0 < R2 x y := fun x y hxy h1 ↦ by
    dsimp only [R1, R2] at h1 ⊢; rw [reverseRateMatrix_offDiag _ _ hxy] at h1 ⊢
    by_cases hd : hammingDist y x = 1
    · exact mul_pos (pos_of_mul_pos_left h1 (hsTrue_ham x y hd).le) (hsHat_ham x y hd)
    · rw [hQ_ham x y hxy.symm hd, zero_mul] at h1; exact absurd h1 (lt_irrefl 0)
  have hvanish : ∀ x y : Fin d → V, 0 < q x → q y = 0 → R1 x y = 0 ∧ R2 x y = 0 := by
    intro x y hqx hqy
    have hxy : x ≠ y := fun h ↦ by subst h; linarith
    have hd0 : qDeriv y = 0 := hqDeriv_zero y hqy
    have hsum0 : ∑ z ∈ univ.erase y, q z * R1 z y = 0 := by
      have hsplit : qDeriv y = q y * R1 y y + ∑ z ∈ univ.erase y, q z * R1 z y := by
        dsimp only [qDeriv]; rw [← add_sum_erase univ _ (mem_univ y)]
      rw [hqy, zero_mul, zero_add] at hsplit; linarith
    have hterm0 : q x * R1 x y = 0 :=
      (sum_eq_zero_iff_of_nonneg fun z hz ↦
        mul_nonneg (hq_nn z) (hR1_off z y (ne_of_mem_erase hz))).mp
        hsum0 x (mem_erase.mpr ⟨hxy, mem_univ x⟩)
    have h1 : R1 x y = 0 := (mul_eq_zero.mp hterm0).resolve_left hqx.ne'
    exact ⟨h1, hR1_zero x y hxy h1⟩
  set Spos : Finset (Fin d → V) := univ.filter (fun x ↦ 0 < q x)
  have hqDeriv_sum : ∑ x ∈ Spos, qDeriv x = 0 := by
    have hall : ∑ x : Fin d → V, qDeriv x = 0 := by
      simp only [qDeriv, R1]; rw [sum_comm]
      simp_rw [← mul_sum, hrev_row sTrue, mul_zero, sum_const_zero]
    rw [← hall]
    refine sum_subset (filter_subset _ _) fun x _ hx ↦ hqDeriv_zero x ?_
    exact le_antisymm (not_lt.mp (by simpa [Spos] using hx)) (hq_nn x)
  have hsum_qDeriv_log :
      (∑ x ∈ Spos, qDeriv x * Real.log (q x / p x)) =
      ∑ x ∈ Spos, ∑ y ∈ Spos,
        if y = x then 0 else q x * R1 x y * Real.log ((q y / p y) / (q x / p x)) := by
    have hqD_Spos : ∀ x ∈ Spos,
        qDeriv x = ∑ y ∈ Spos, if y = x then 0 else (q y * R1 y x - q x * R1 x y) := by
      intro x hx
      have hqx_pos : 0 < q x := (mem_filter.mp hx).2
      have hdiag : R1 x x = -∑ y ∈ univ.erase x, R1 x y := by
        have hr := hrev_row sTrue x; rw [← add_sum_erase univ _ (mem_univ x)] at hr; linarith
      have hexp : qDeriv x = ∑ y ∈ univ.erase x, (q y * R1 y x - q x * R1 x y) := by
        dsimp only [qDeriv]; rw [← add_sum_erase univ _ (mem_univ x), hdiag]
        simp_rw [mul_neg, mul_sum, sub_eq_add_neg, sum_add_distrib, sum_neg_distrib]; ring
      have hrhs :
          (∑ y ∈ Spos, if y = x then 0 else (q y * R1 y x - q x * R1 x y)) =
          ∑ y ∈ univ.erase x, if 0 < q y then q y * R1 y x - q x * R1 x y else 0 := by
        rw [sum_filter]
        have hswap_if : (∑ y : Fin d → V,
            if y = x then 0 else if 0 < q y then q y * R1 y x - q x * R1 x y else 0) =
            ∑ y : Fin d → V,
              if 0 < q y then (if y = x then 0 else q y * R1 y x - q x * R1 x y) else 0 :=
          sum_congr rfl fun y _ ↦ by split_ifs <;> rfl
        rw [← hswap_if, ← add_sum_erase univ _ (mem_univ x),
          ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), zero_add]
        exact sum_congr rfl fun y hy ↦
          ite_eq_right_iff.mpr (fun h ↦ absurd h (ne_of_mem_erase hy))
      rw [hexp, hrhs]; refine sum_congr rfl fun y _ ↦ ?_
      by_cases hqy : 0 < q y
      · simp [hqy]
      · have hqy0 : q y = 0 := le_antisymm (not_lt.mp hqy) (hq_nn y)
        simp [hqy0, (hvanish x y hqx_pos hqy0).1]
    have hsplit : (∑ x ∈ Spos, qDeriv x * Real.log (q x / p x)) =
        (∑ x ∈ Spos, ∑ y ∈ Spos,
          if y = x then 0 else q y * R1 y x * Real.log (q x / p x)) -
        (∑ x ∈ Spos, ∑ y ∈ Spos,
          if y = x then 0 else q x * R1 x y * Real.log (q x / p x)) := by
      rw [← sum_sub_distrib]; refine sum_congr rfl fun x hx ↦ ?_
      rw [hqD_Spos x hx, sum_mul, ← sum_sub_distrib]
      exact sum_congr rfl fun y _ ↦ by split_ifs <;> ring
    have hswap1 :
        (∑ x ∈ Spos, ∑ y ∈ Spos, if y = x then 0 else q y * R1 y x * Real.log (q x / p x)) =
        ∑ x ∈ Spos, ∑ y ∈ Spos, if y = x then 0 else q x * R1 x y * Real.log (q y / p y) := by
      rw [sum_comm]; refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
      by_cases hxy : y = x
      · subst hxy; simp
      · simp [hxy, Ne.symm hxy]
    rw [hsplit, hswap1, ← sum_sub_distrib]; refine sum_congr rfl fun x hx ↦ ?_
    rw [← sum_sub_distrib]; refine sum_congr rfl fun y hy ↦ ?_
    split_ifs with hyx
    · simp
    · have hqx_pos : 0 < q x := (mem_filter.mp hx).2
      have hqy_pos : 0 < q y := (mem_filter.mp hy).2
      rw [← mul_sub, ← Real.log_div (div_pos hqy_pos (hp_dom y hqy_pos)).ne'
        (div_pos hqx_pos (hp_dom x hqx_pos)).ne']
  have hsum_pDeriv :
      -(∑ x ∈ Spos, (q x / p x) * pDeriv x) ≤
      ∑ x ∈ Spos, ∑ y ∈ Spos,
        if y = x then 0 else q x * R2 x y * (1 - (q y / p y) / (q x / p x)) := by
    have hzero_hat : ∑ x ∈ Spos, ∑ y ∈ Spos, q x * R2 x y = 0 := by
      refine sum_eq_zero fun x hx ↦ ?_
      have hqx_pos : 0 < q x := (mem_filter.mp hx).2
      have hfull : ∑ y : Fin d → V, q x * R2 x y = 0 := by
        dsimp only [R2]; rw [← mul_sum, hrev_row _ x, mul_zero]
      rw [← hfull]; refine sum_subset (filter_subset _ _) fun y _ hy ↦ ?_
      have hqy0 : q y = 0 := le_antisymm (not_lt.mp (by simpa [Spos] using hy)) (hq_nn y)
      rw [(hvanish x y hqx_pos hqy0).2, mul_zero]
    have hdrop :
        (∑ x ∈ Spos, ∑ y ∈ Spos, (q x / p x) * p y * R2 y x) ≤
        ∑ x ∈ Spos, (q x / p x) * pDeriv x := by
      refine sum_le_sum fun x hx ↦ ?_
      have hqx_pos : 0 < q x := (mem_filter.mp hx).2
      have hpx_pos : 0 < p x := hp_dom x hqx_pos
      simp only [pDeriv, mul_sum, ← mul_assoc]
      refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun y _ hy ↦ ?_
      have hqy0 : q y = 0 := le_antisymm (not_lt.mp (by simpa [Spos] using hy)) (hq_nn y)
      have hyx : y ≠ x := fun h ↦ by subst h; linarith
      exact mul_nonneg (mul_nonneg (div_pos hqx_pos hpx_pos).le (hp_nn y)) (hR2_off y x hyx)
    have hswap2 :
        (∑ x ∈ Spos, ∑ y ∈ Spos, (q x / p x) * p y * R2 y x) =
        ∑ x ∈ Spos, ∑ y ∈ Spos, (q y / p y) * p x * R2 x y := sum_comm
    have hdiff_eq :
        (∑ x ∈ Spos, ∑ y ∈ Spos, q x * R2 x y) -
          (∑ x ∈ Spos, ∑ y ∈ Spos, (q y / p y) * p x * R2 x y) =
        ∑ x ∈ Spos, ∑ y ∈ Spos,
          if y = x then 0 else q x * R2 x y * (1 - (q y / p y) / (q x / p x)) := by
      rw [← sum_sub_distrib]; refine sum_congr rfl fun x hx ↦ ?_
      rw [← sum_sub_distrib]; refine sum_congr rfl fun y hy ↦ ?_
      by_cases hyx : y = x
      · subst hyx; simp only [↓reduceIte]
        rw [div_mul_cancel₀ _ (hp_dom y (mem_filter.mp hy).2).ne', sub_self]
      · simp only [hyx, ↓reduceIte]
        have hqx_pos : 0 < q x := (mem_filter.mp hx).2
        have hqy_pos : 0 < q y := (mem_filter.mp hy).2
        field_simp [hqx_pos.ne', (hp_dom x hqx_pos).ne', (hp_dom y hqy_pos).ne']
    linarith
  have hlhs_le :
      (∑ x ∈ Spos, (qDeriv x * Real.log (q x / p x) + qDeriv x - (q x / p x) * pDeriv x)) ≤
      ∑ x ∈ Spos, ∑ y ∈ Spos,
        if y = x then 0 else
          q x * (R1 x y * Real.log ((q y / p y) / (q x / p x)) +
            R2 x y * (1 - (q y / p y) / (q x / p x))) := by
    have hsep : (∑ x ∈ Spos,
        (qDeriv x * Real.log (q x / p x) + qDeriv x - (q x / p x) * pDeriv x)) =
        (∑ x ∈ Spos, qDeriv x * Real.log (q x / p x)) + (∑ x ∈ Spos, qDeriv x) +
          -(∑ x ∈ Spos, (q x / p x) * pDeriv x) := by
      simp_rw [sub_eq_add_neg, sum_add_distrib, sum_neg_distrib]
    have hsum_add :
        (∑ x ∈ Spos, ∑ y ∈ Spos,
          if y = x then 0 else q x * R1 x y * Real.log ((q y / p y) / (q x / p x))) +
        (∑ x ∈ Spos, ∑ y ∈ Spos,
          if y = x then 0 else q x * R2 x y * (1 - (q y / p y) / (q x / p x))) =
        ∑ x ∈ Spos, ∑ y ∈ Spos,
          if y = x then 0 else
            q x * (R1 x y * Real.log ((q y / p y) / (q x / p x)) +
              R2 x y * (1 - (q y / p y) / (q x / p x))) := by
      rw [← sum_add_distrib]; refine sum_congr rfl fun x _ ↦ ?_
      rw [← sum_add_distrib]; exact sum_congr rfl fun y _ ↦ by split_ifs <;> ring
    linarith
  have hbound_pairs :
      (∑ x ∈ Spos, ∑ y ∈ Spos,
        if y = x then 0 else
          q x * (R1 x y * Real.log ((q y / p y) / (q x / p x)) +
            R2 x y * (1 - (q y / p y) / (q x / p x)))) ≤
      ∑ x ∈ Spos, ∑ y ∈ Spos,
        if y = x then 0 else
          q x * Q y x * sTrue y x * bregmanIS (sHat y x) (sTrue y x) := by
    refine sum_le_sum fun x hx ↦ sum_le_sum fun y hy ↦ ?_
    split_ifs with hyx
    · exact le_rfl
    · have hqx_pos : 0 < q x := (mem_filter.mp hx).2
      have hqy_pos : 0 < q y := (mem_filter.mp hy).2
      have hr_pos : 0 < (q y / p y) / (q x / p x) :=
        div_pos (div_pos hqy_pos (hp_dom y hqy_pos)) (div_pos hqx_pos (hp_dom x hqx_pos))
      have hstep := bregmanIS_log_linear_bound (hR1_off x y (Ne.symm hyx)) hr_pos
        (hR1_zero x y (Ne.symm hyx)) (hR1_pos x y (Ne.symm hyx))
      calc q x * (R1 x y * Real.log ((q y / p y) / (q x / p x)) +
              R2 x y * (1 - (q y / p y) / (q x / p x)))
          ≤ q x * (R1 x y * bregmanIS (R2 x y) (R1 x y)) :=
            mul_le_mul_of_nonneg_left hstep hqx_pos.le
        _ = q x * Q y x * sTrue y x * bregmanIS (sHat y x) (sTrue y x) := by
            by_cases hQ0 : Q y x = 0
            · dsimp only [R1, R2]
              rw [reverseRateMatrix_offDiag _ _ (Ne.symm hyx),
                reverseRateMatrix_offDiag _ _ (Ne.symm hyx), hQ0]; simp
            · dsimp only [R1, R2]
              rw [reverseRateMatrix_offDiag _ _ (Ne.symm hyx),
                reverseRateMatrix_offDiag _ _ (Ne.symm hyx), bregmanIS_mul_left hQ0]; ring
  refine (hlhs_le.trans hbound_pairs).trans ?_
  have hexpand_y : ∀ x ∈ Spos,
      (∑ y ∈ Spos, if y = x then 0 else
        q x * Q y x * sTrue y x * bregmanIS (sHat y x) (sTrue y x)) ≤
      q x * ∑ i : Fin d, ∑ b : V,
        qtok b (x i) * sTrue (updateCoord x i b) x *
          bregmanIS (sHat (updateCoord x i b) x) (sTrue (updateCoord x i b) x) := by
    intro x hx
    have hqx_pos : 0 < q x := (mem_filter.mp hx).2
    have hsub :
        (∑ y ∈ Spos, if y = x then 0 else
          q x * Q y x * sTrue y x * bregmanIS (sHat y x) (sTrue y x)) ≤
        ∑ y ∈ univ.erase x, Q y x * (q x * sTrue y x * bregmanIS (sHat y x) (sTrue y x)) := by
      have h1 :
          (∑ y ∈ Spos, if y = x then 0 else
            q x * Q y x * sTrue y x * bregmanIS (sHat y x) (sTrue y x)) ≤
          ∑ y : Fin d → V, if y = x then 0 else
            q x * Q y x * sTrue y x * bregmanIS (sHat y x) (sTrue y x) := by
        refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun y _ _ ↦ ?_
        split_ifs with hyx
        · exact le_rfl
        · by_cases hQ0 : Q y x = 0
          · simp [hQ0]
          · have hd : hammingDist y x = 1 := by
              by_contra hnd; exact hQ0 (hQ_ham x y hyx hnd)
            exact mul_nonneg (mul_nonneg (mul_nonneg hqx_pos.le
              (lt_of_le_of_ne (hQ_off y x hyx) (Ne.symm hQ0)).le) (hsTrue_ham x y hd).le)
              (bregmanIS_nonneg (hsHat_ham x y hd) (hsTrue_ham x y hd))
      refine h1.trans_eq ?_
      rw [← add_sum_erase univ _ (mem_univ x),
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), zero_add]
      refine sum_congr rfl fun y hy ↦ ?_
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (ne_of_mem_erase hy))]; ring
    refine hsub.trans ?_
    rw [sum_ne_productRateMatrix_incoming_mul qtok x
      (fun y ↦ q x * sTrue y x * bregmanIS (sHat y x) (sTrue y x)), mul_sum]
    refine sum_le_sum fun i _ ↦ ?_
    rw [mul_sum, ← add_sum_erase univ _ (mem_univ (x i))]
    have hself : q x * (qtok (x i) (x i) * sTrue (updateCoord x i (x i)) x *
        bregmanIS (sHat (updateCoord x i (x i)) x) (sTrue (updateCoord x i (x i)) x)) = 0 := by
      rw [updateCoord_self, hsTrue_self x, show sHat x x = 1 by simp [sHat],
        bregmanIS_self one_ne_zero, mul_zero, mul_zero]
    rw [hself, zero_add]
    exact le_of_eq (sum_congr rfl fun b _ ↦ by ring)
  calc (∑ x ∈ Spos, ∑ y ∈ Spos,
        if y = x then 0 else q x * Q y x * sTrue y x * bregmanIS (sHat y x) (sTrue y x))
      ≤ ∑ x ∈ Spos, q x * ∑ i : Fin d, ∑ b : V,
          qtok b (x i) * sTrue (updateCoord x i b) x *
            bregmanIS (sHat (updateCoord x i b) x) (sTrue (updateCoord x i b) x) :=
        sum_le_sum hexpand_y
    _ ≤ ∑ x : Fin d → V, q x * ∑ i : Fin d, ∑ b : V,
          qtok b (x i) * sTrue (updateCoord x i b) x *
            bregmanIS (sHat (updateCoord x i b) x) (sTrue (updateCoord x i b) x) := by
        refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ hx_not ↦ ?_
        have hqx0 : q x = 0 := le_antisymm (not_lt.mp (by simpa [Spos] using hx_not)) (hq_nn x)
        simp [hqx0]

/-- **Pointwise reverse-CTMC KL dissipation inequality**:
for any finite distributions $q, p : (\mathrm{Fin}\, d \to V) \to \mathbb{R}$ with $q \ge 0$ and
$p > 0$, token rate matrix `qtok` with non-negative off-diagonals, and positive score estimate
`sHatP`, if forward jumps with positive rate preserve strict positivity of $q$
($y \neq x \land Q(y, x) \neq 0 \implies (q(x) > 0 \iff q(y) > 0)$), then the instantaneous KL
time-derivative along the reverse Kolmogorov ODEs is bounded above by the expected total
Itakura–Saito divergence rate. -/
theorem kl_ctmc_rate_ineq [Fintype V] [DecidableEq V]
    (qtok : Matrix V V ℝ) (hqtok : ∀ a b : V, a ≠ b → 0 ≤ qtok a b)
    (q p : (Fin d → V) → ℝ)
    (hq_nn : ∀ x : Fin d → V, 0 ≤ q x)
    (hp_pos : ∀ x : Fin d → V, 0 < p x)
    (hzero_jump : ∀ x y : Fin d → V, y ≠ x →
      productRateMatrix d qtok y x ≠ 0 → (0 < q x ↔ 0 < q y))
    (sHatP : Fin d → V → ℝ) (hsHatP : ∀ i a, 0 < sHatP i a) :
    let Q := productRateMatrix d qtok
    let qDeriv : (Fin d → V) → ℝ := fun x ↦ -∑ y : Fin d → V, q y * Q y x
    let QHat := reverseRateMatrix Q (estScore (fun i _ ↦ sHatP i))
    let pDeriv : (Fin d → V) → ℝ := fun x ↦ ∑ y : Fin d → V, p y * QHat y x
    let sTrue : (Fin d → V) → (Fin d → V) → ℝ := fun y x ↦ q y / q x
    let sHat := estScore (fun i _ ↦ sHatP i)
    (∑ x ∈ univ.filter (fun x ↦ 0 < q x),
      (qDeriv x * Real.log (q x / p x) + qDeriv x - (q x / p x) * pDeriv x)) ≤
    ∑ x : Fin d → V, q x *
      ∑ i : Fin d, ∑ b : V,
        qtok b (x i) * sTrue (updateCoord x i b) x *
          bregmanIS (sHat (updateCoord x i b) x) (sTrue (updateCoord x i b) x) := by
  intro Q qDeriv QHat pDeriv sTrue sHat
  let sTrue' : (Fin d → V) → (Fin d → V) → ℝ :=
    fun y x ↦ if 0 < q x ∧ 0 < q y then q y / q x else 1
  have hsTrue'_pos : ∀ x i b, 0 < sTrue' (updateCoord x i b) x := fun x i b ↦ by
    dsimp only [sTrue']
    split_ifs with h
    · exact div_pos h.2 h.1
    · exact zero_lt_one
  have hsTrue'_self : ∀ x, sTrue' x x = 1 := fun x ↦ by
    dsimp only [sTrue']
    split_ifs with h
    · exact div_self h.1.ne'
    · rfl
  have hQ_row : ∀ x : Fin d → V, ∑ y : Fin d → V, Q x y = 0 := fun x ↦ by
    dsimp only [Q]
    rw [← add_sum_erase univ _ (mem_univ x), (isRateMatrix_productRateMatrix d hqtok).2 x]
    ring
  have hqDeriv_eq : ∀ x : Fin d → V,
      qDeriv x = ∑ y : Fin d → V, q y * reverseRateMatrix Q sTrue' y x := by
    intro x
    dsimp only [qDeriv]
    rw [← add_sum_erase univ _ (mem_univ x), ← add_sum_erase univ _ (mem_univ x),
      reverseRateMatrix_diag]
    have hdiag_Q : -q x * Q x x = ∑ y ∈ univ.erase x, q x * Q x y := by
      have hr := hQ_row x; rw [← add_sum_erase univ _ (mem_univ x)] at hr
      have hQx : Q x x = -∑ y ∈ univ.erase x, Q x y := by linarith
      rw [hQx, neg_mul, mul_neg, neg_neg, mul_sum]
    have hdiag_rev :
        q x * (-∑ y ∈ univ.erase x, Q y x * sTrue' y x) = -∑ y ∈ univ.erase x, q y * Q y x := by
      rw [mul_neg, mul_sum]; congr 1; refine sum_congr rfl fun y hy ↦ ?_
      have hyx := ne_of_mem_erase hy
      by_cases hqx : 0 < q x
      · by_cases hqy : 0 < q y
        · simp only [sTrue', hqx, hqy, and_self, ↓reduceIte]; field_simp [hqx.ne']
        · have hqy0 : q y = 0 := le_antisymm (not_lt.mp hqy) (hq_nn y)
          have hQ0 : Q y x = 0 := by
            by_contra hne; exact hqy ((hzero_jump x y hyx hne).mp hqx)
          simp [hqy0, hQ0]
      · have hqx0 : q x = 0 := le_antisymm (not_lt.mp hqx) (hq_nn x)
        have hQ0 : q y * Q y x = 0 := by
          by_cases hqy : 0 < q y
          · have hQ : Q y x = 0 := by
              by_contra hne; exact hqx ((hzero_jump x y hyx hne).mpr hqy)
            simp [hQ]
          · simp [le_antisymm (not_lt.mp hqy) (hq_nn y)]
        simp [hqx0, hQ0]
    have hoff_rev :
        (∑ y ∈ univ.erase x, q y * reverseRateMatrix Q sTrue' y x) =
          ∑ y ∈ univ.erase x, q x * Q x y := by
      refine sum_congr rfl fun y hy ↦ ?_; have hyx := ne_of_mem_erase hy
      rw [reverseRateMatrix_offDiag _ _ hyx]
      by_cases hqy : 0 < q y <;> by_cases hqx : 0 < q x
      · simp only [sTrue', hqy, hqx, and_self, ↓reduceIte]; field_simp [hqy.ne']
      · have hqx0 : q x = 0 := le_antisymm (not_lt.mp hqx) (hq_nn x)
        have hQ0 : Q x y = 0 := by
          by_contra hne; exact hqx ((hzero_jump y x hyx.symm hne).mp hqy)
        simp [hqx0, hQ0]
      · have hqy0 : q y = 0 := le_antisymm (not_lt.mp hqy) (hq_nn y)
        have hQ0 : Q x y = 0 := by
          by_contra hne; exact hqy ((hzero_jump y x hyx.symm hne).mpr hqx)
        simp [hqy0, hQ0]
      · simp [le_antisymm (not_lt.mp hqy) (hq_nn y), le_antisymm (not_lt.mp hqx) (hq_nn x)]
    rw [hdiag_rev, hoff_rev]; linarith
  have hqDeriv_zero : ∀ x : Fin d → V, q x = 0 →
      ∑ y : Fin d → V, q y * reverseRateMatrix Q sTrue' y x = 0 := by
    intro x hqx0; rw [← hqDeriv_eq x]; dsimp only [qDeriv]
    rw [neg_eq_zero, ← add_sum_erase univ _ (mem_univ x), hqx0, zero_mul, zero_add]
    refine sum_eq_zero fun y hy ↦ ?_
    by_cases hqy : 0 < q y
    · have hQ0 : Q y x = 0 := by
        by_contra hne; linarith [(hzero_jump x y (ne_of_mem_erase hy) hne).mpr hqy]
      rw [hQ0, mul_zero]
    · simp [le_antisymm (not_lt.mp hqy) (hq_nn y)]
  have hineq := kl_two_reverse_ctmc_rate_ineq qtok hqtok q p hq_nn (fun x ↦ (hp_pos x).le)
    (fun x _ ↦ hp_pos x) sTrue' hsTrue'_pos hsTrue'_self sHatP hsHatP hqDeriv_zero
  have hqDeriv_eq' : ∀ x : Fin d → V,
      (∑ y : Fin d → V, q y * reverseRateMatrix (productRateMatrix d qtok) sTrue' y x) =
        qDeriv x := fun x ↦ (hqDeriv_eq x).symm
  simp_rw [hqDeriv_eq'] at hineq
  refine hineq.trans_eq (sum_congr rfl fun x _ ↦ ?_)
  by_cases hqx : 0 < q x
  · congr 1; refine sum_congr rfl fun i _ ↦ sum_congr rfl fun b _ ↦ ?_
    by_cases hb : b = x i
    · subst hb; simp [sHat, sTrue, hsTrue'_self x, hqx.ne']
    · by_cases hqy : 0 < q (updateCoord x i b)
      · simp [sHat, sTrue, sTrue', hqx, hqy]
      · have hne_upd : updateCoord x i b ≠ x := fun h ↦ hb (by simpa using congrFun h i)
        have hQupd : Q (updateCoord x i b) x = 0 := by
          by_contra hne; exact hqy ((hzero_jump x (updateCoord x i b) hne_upd hne).mp hqx)
        have hqtok0 : qtok b (x i) = 0 := by
          have hup : updateCoord (updateCoord x i b) i (x i) = x := by
            ext j; by_cases hj : j = i <;> simp [hj]
          have heq := productRateMatrix_updateCoord d qtok (updateCoord x i b) i
            (b := x i) (by simp [Ne.symm hb])
          rw [hup, updateCoord_same] at heq; exact heq.symm.trans hQupd
        simp [hqtok0]
  · simp [le_antisymm (not_lt.mp hqx) (hq_nn x)]

/-- If $0 \le u(r) \le C (r - s_0)^2$ near $s_0$ and $p$ is continuous and positive at $s_0$, then
$r \mapsto u(r) \log(u(r) / p(r))$ has derivative $0$ at $s_0$. -/
private lemma hasDerivAt_mul_log_div_of_le_sq {u p : ℝ → ℝ} {s0 C : ℝ}
    (hC : 0 ≤ C) (hu_nn : ∀ᶠ r in nhds s0, 0 ≤ u r)
    (hu_sq : ∀ᶠ r in nhds s0, u r ≤ C * (r - s0) ^ 2)
    (hp_cont : ContinuousAt p s0) (hp_pos : 0 < p s0) :
    HasDerivAt (fun r ↦ u r * Real.log (u r / p r)) 0 s0 := by
  have hu0 : u s0 = 0 := by
    have h1 := hu_nn.self_of_nhds; have h2 := hu_sq.self_of_nhds; simp at h2; linarith
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hshift_cont : ContinuousAt (fun t : ℝ ↦ s0 + t) 0 := by fun_prop
  have hshift_tend : Filter.Tendsto (fun t : ℝ ↦ s0 + t) (nhds (0 : ℝ)) (nhds s0) := by
    simpa using hshift_cont.tendsto
  have hp_comp : ContinuousAt (fun t ↦ p (s0 + t)) 0 :=
    (by simpa using hp_cont : ContinuousAt p (s0 + 0)).comp hshift_cont
  have hsmall : ∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ,
      0 ≤ u (s0 + t) ∧ u (s0 + t) ≤ C * t ^ 2 ∧ u (s0 + t) ≤ 1 ∧ p s0 / 2 ≤ p (s0 + t) := by
    refine nhdsWithin_le_nhds ?_
    have h2 : ∀ᶠ t in nhds (0 : ℝ), u (s0 + t) ≤ C * t ^ 2 := by
      filter_upwards [hshift_tend.eventually hu_sq] with t ht; simpa [add_sub_cancel_left] using ht
    have h3 : ∀ᶠ t in nhds (0 : ℝ), C * t ^ 2 ≤ 1 :=
      (by fun_prop : ContinuousAt (fun t : ℝ ↦ C * t ^ 2) 0).tendsto.eventually
        (Iic_mem_nhds (by simp : C * (0 : ℝ) ^ 2 < 1))
    have h4 : ∀ᶠ t in nhds (0 : ℝ), p s0 / 2 ≤ p (s0 + t) :=
      hp_comp.tendsto.eventually (Ici_mem_nhds (by rw [add_zero]; linarith))
    filter_upwards [hshift_tend.eventually hu_nn, h2, h3, h4] with t ht1 ht2 ht3 ht4
    exact ⟨ht1, ht2, ht2.trans ht3, ht4⟩
  obtain ⟨M, hM, hM_ev⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ,
      |Real.log (p (s0 + t))| ≤ M := by
    refine ⟨|Real.log (p s0)| + 1, by positivity, nhdsWithin_le_nhds ?_⟩
    have hc : ContinuousAt (fun t : ℝ ↦ |Real.log (p (s0 + t))|) 0 :=
      ((by simpa using hp_cont.log hp_pos.ne' : ContinuousAt (fun z ↦ Real.log (p z))
        (s0 + 0)).comp hshift_cont).abs
    exact hc.tendsto.eventually (Iic_mem_nhds (by simp))
  have hdom : Filter.Tendsto (fun t : ℝ ↦
      3 * (C ^ ((2 : ℝ) / 3)) * |t| ^ ((1 : ℝ) / 3) + C * M * |t|)
      (nhdsWithin (0 : ℝ) {0}ᶜ) (nhds 0) := by
    have h1 : Filter.Tendsto (fun t : ℝ ↦ 3 * (C ^ ((2 : ℝ) / 3)) * |t| ^ ((1 : ℝ) / 3))
        (nhds (0 : ℝ)) (nhds 0) := by
      have hc : ContinuousAt (fun t : ℝ ↦ 3 * (C ^ ((2 : ℝ) / 3)) * |t| ^ ((1 : ℝ) / 3)) 0 := by
        fun_prop (disch := norm_num)
      simpa using hc.tendsto
    have h2 : Filter.Tendsto (fun t : ℝ ↦ C * M * |t|) (nhds (0 : ℝ)) (nhds 0) := by
      simpa using (by fun_prop : ContinuousAt (fun t : ℝ ↦ C * M * |t|) 0).tendsto
    simpa using (h1.add h2).mono_left nhdsWithin_le_nhds
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hdom (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
  filter_upwards [hsmall, hM_ev, self_mem_nhdsWithin] with t ⟨hu_ge, hu_le_sq, hu_le_one, hp_ge⟩
    hMp ht0
  have ht0' : t ≠ 0 := by simpa using ht0
  simp only [hu0, zero_div, Real.log_zero, mul_zero, sub_zero, smul_eq_mul, Real.norm_eq_abs]
  rw [abs_mul t⁻¹, abs_inv]
  by_cases hut0 : u (s0 + t) = 0
  · rw [hut0]; simp only [zero_div, Real.log_zero, abs_zero, mul_zero]; positivity
  · have hut_pos : 0 < u (s0 + t) := lt_of_le_of_ne hu_ge (Ne.symm hut0)
    have hpt_pos : 0 < p (s0 + t) := lt_of_lt_of_le (half_pos hp_pos) hp_ge
    have hlog_split : u (s0 + t) * Real.log (u (s0 + t) / p (s0 + t)) =
        u (s0 + t) * Real.log (u (s0 + t)) - u (s0 + t) * Real.log (p (s0 + t)) := by
      rw [Real.log_div hut_pos.ne' hpt_pos.ne', mul_sub]
    have hulog_neg : u (s0 + t) * Real.log (u (s0 + t)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hut_pos.le (Real.log_nonpos hut_pos.le hu_le_one)
    have hthird : -(u (s0 + t) * Real.log (u (s0 + t))) ≤ 3 * u (s0 + t) ^ ((2 : ℝ) / 3) := by
      have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < (u (s0 + t))⁻¹ ^ ((1 : ℝ) / 3))
      rw [Real.log_rpow (inv_pos.mpr hut_pos), Real.log_inv] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 3 * u (s0 + t))
      have hrpow_id : u (s0 + t) * (u (s0 + t))⁻¹ ^ ((1 : ℝ) / 3) = u (s0 + t) ^ ((2 : ℝ) / 3) := by
        rw [Real.inv_rpow hut_pos.le, ← Real.rpow_neg hut_pos.le,
          ← Real.rpow_one_add' hut_pos.le (by norm_num)]; norm_num
      linarith
    have hu_rpow : u (s0 + t) ^ ((2 : ℝ) / 3) ≤ C ^ ((2 : ℝ) / 3) * |t| ^ ((4 : ℝ) / 3) := by
      refine (Real.rpow_le_rpow hut_pos.le hu_le_sq (by norm_num)).trans_eq ?_
      rw [Real.mul_rpow hC (sq_nonneg t), ← sq_abs t, ← Real.rpow_natCast |t| 2,
        ← Real.rpow_mul (abs_nonneg t)]; norm_num
    have habs_val :
        |u (s0 + t) * Real.log (u (s0 + t) / p (s0 + t))| ≤
          3 * C ^ ((2 : ℝ) / 3) * |t| ^ ((4 : ℝ) / 3) + C * t ^ 2 * M := by
      rw [hlog_split]
      calc |u (s0 + t) * Real.log (u (s0 + t)) - u (s0 + t) * Real.log (p (s0 + t))|
          ≤ |u (s0 + t) * Real.log (u (s0 + t))| + |u (s0 + t) * Real.log (p (s0 + t))| :=
            abs_sub _ _
        _ ≤ 3 * u (s0 + t) ^ ((2 : ℝ) / 3) + u (s0 + t) * |Real.log (p (s0 + t))| := by
            rw [abs_of_nonpos hulog_neg, abs_mul (u (s0 + t)) (Real.log (p (s0 + t))),
              abs_of_pos hut_pos]; linarith
        _ ≤ 3 * (C ^ ((2 : ℝ) / 3) * |t| ^ ((4 : ℝ) / 3)) + (C * t ^ 2) * M := by
            linarith [mul_le_mul_of_nonneg_left hMp hut_pos.le,
              mul_le_mul_of_nonneg_right hu_le_sq hM]
        _ = 3 * C ^ ((2 : ℝ) / 3) * |t| ^ ((4 : ℝ) / 3) + C * t ^ 2 * M := by ring
    have ht_abs_pos : 0 < |t| := abs_pos.mpr ht0'
    calc |t|⁻¹ * |u (s0 + t) * Real.log (u (s0 + t) / p (s0 + t))|
        ≤ |t|⁻¹ * (3 * C ^ ((2 : ℝ) / 3) * |t| ^ ((4 : ℝ) / 3) + C * t ^ 2 * M) :=
          mul_le_mul_of_nonneg_left habs_val (inv_nonneg.mpr (abs_nonneg t))
      _ = 3 * C ^ ((2 : ℝ) / 3) * (|t|⁻¹ * |t| ^ ((4 : ℝ) / 3)) + C * M * (|t|⁻¹ * |t| ^ 2) := by
          rw [sq_abs t]; ring
      _ = 3 * C ^ ((2 : ℝ) / 3) * |t| ^ ((1 : ℝ) / 3) + C * M * |t| := by
          have h43 : |t|⁻¹ * |t| ^ ((4 : ℝ) / 3) = |t| ^ ((1 : ℝ) / 3) := by
            rw [← Real.rpow_neg_one |t|, ← Real.rpow_add ht_abs_pos]; norm_num
          have h2 : |t|⁻¹ * |t| ^ 2 = |t| := by
            rw [sq, ← mul_assoc, inv_mul_cancel₀ ht_abs_pos.ne', one_mul]
          rw [h43, h2]

private lemma mul_log_ge_neg_two {y : ℝ} (hy : 0 < y) : -2 ≤ y * Real.log y := by
  rcases le_or_gt 1 y with hy1 | hy1
  · linarith [mul_nonneg hy.le (Real.log_nonneg hy1)]
  · have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hy))
    rw [Real.log_inv, Real.log_sqrt hy.le] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hy.le
    have hsqrt_id : y * (Real.sqrt y)⁻¹ = Real.sqrt y :=
      calc y * (Real.sqrt y)⁻¹
          = (Real.sqrt y * Real.sqrt y) * (Real.sqrt y)⁻¹ := by rw [Real.mul_self_sqrt hy.le]
        _ = Real.sqrt y := by rw [mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr hy).ne', mul_one]
    have hsqrt_le : Real.sqrt y ≤ 1 := Real.sqrt_le_one.mpr hy1.le
    rw [mul_sub, mul_one, hsqrt_id] at hmul; linarith [hy.le]

private lemma continuousOn_mul_log_div_of_le_mul {u v : ℝ → ℝ} {S : Set ℝ} {C : ℝ}
    (hu_cont : ContinuousOn u S) (hv_cont : ContinuousOn v S)
    (hu_nn : ∀ s ∈ S, 0 ≤ u s) (hv_nn : ∀ s ∈ S, 0 ≤ v s)
    (hle : ∀ s ∈ S, u s ≤ C * v s) :
    ContinuousOn (fun s ↦ u s * Real.log (u s / v s)) S := by
  intro s0 hs0
  by_cases hv0 : 0 < v s0
  · have hmul_cont : ContinuousWithinAt
        (fun s ↦ u s * Real.log (u s) - u s * Real.log (v s)) S s0 :=
      (Real.continuous_mul_log.continuousAt.comp_continuousWithinAt (hu_cont s0 hs0)).sub
        ((hu_cont s0 hs0).mul ((hv_cont s0 hs0).log hv0.ne'))
    refine hmul_cont.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [(hv_cont s0 hs0).eventually (isOpen_Ioi.mem_nhds hv0),
        self_mem_nhdsWithin] with s hvs _
      by_cases hus : u s = 0
      · simp [hus]
      · rw [Real.log_div hus hvs.ne', mul_sub]
    · by_cases hu0 : u s0 = 0
      · simp [hu0]
      · rw [Real.log_div hu0 hv0.ne', mul_sub]
  · have hv0_eq : v s0 = 0 := le_antisymm (not_lt.mp hv0) (hv_nn s0 hs0)
    have hu0_eq : u s0 = 0 :=
      le_antisymm ((hle s0 hs0).trans_eq (by rw [hv0_eq, mul_zero])) (hu_nn s0 hs0)
    rw [ContinuousWithinAt, show u s0 * Real.log (u s0 / v s0) = 0 by simp [hu0_eq]]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa [hv0_eq] using ((hv_cont s0 hs0).const_mul (-2)).tendsto)
      (by simpa [hu0_eq] using ((hu_cont s0 hs0).mul_const (Real.log C)).tendsto) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with s hs
      by_cases hvs : v s = 0
      · have hus : u s = 0 :=
          le_antisymm ((hle s hs).trans_eq (by rw [hvs, mul_zero])) (hu_nn s hs)
        simp [hvs, hus]
      · have hvs_pos : 0 < v s := lt_of_le_of_ne (hv_nn s hs) (Ne.symm hvs)
        by_cases hus : u s = 0
        · simp [hus]; linarith
        · have hus_pos : 0 < u s := lt_of_le_of_ne (hu_nn s hs) (Ne.symm hus)
          have hmul := mul_le_mul_of_nonneg_left (mul_log_ge_neg_two (div_pos hus_pos hvs_pos))
            hvs_pos.le
          rw [← mul_assoc, mul_div_cancel₀ _ hvs] at hmul; linarith
    · filter_upwards [self_mem_nhdsWithin] with s hs
      by_cases hvs : v s = 0
      · have hus : u s = 0 :=
          le_antisymm ((hle s hs).trans_eq (by rw [hvs, mul_zero])) (hu_nn s hs)
        simp [hvs, hus]
      · have hvs_pos : 0 < v s := lt_of_le_of_ne (hv_nn s hs) (Ne.symm hvs)
        by_cases hus : u s = 0
        · simp [hus]
        · have hus_pos : 0 < u s := lt_of_le_of_ne (hu_nn s hs) (Ne.symm hus)
          exact mul_le_mul_of_nonneg_left
            (Real.log_le_log (div_pos hus_pos hvs_pos) ((div_le_iff₀ hvs_pos).mpr (hle s hs)))
            hus_pos.le

private lemma kl_antitone_integral_bound {f f' g : ℝ → ℝ} {u ℓ : ℝ} (huℓ : u ≤ ℓ)
    (hf_cont : ContinuousOn f (Set.Icc 0 (ℓ - u)))
    (hf_deriv : ∀ s ∈ Set.Ioo 0 (ℓ - u), HasDerivAt f (f' s) s)
    (hg_cont : ContinuousOn g (Set.Icc u ℓ))
    (hf'_le_g : ∀ s ∈ Set.Ioo 0 (ℓ - u), f' s ≤ g (ℓ - s)) :
    f (ℓ - u) ≤ f 0 + ∫ t in u..ℓ, g t := by
  have hΔ : 0 ≤ ℓ - u := sub_nonneg.mpr huℓ
  have hg_rev_cont : ContinuousOn (fun s ↦ g (ℓ - s)) (Set.Icc 0 (ℓ - u)) :=
    hg_cont.comp (continuous_const.sub continuous_id).continuousOn
      fun _ hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hint_g_rev : IntervalIntegrable (fun s ↦ g (ℓ - s)) MeasureTheory.volume 0 (ℓ - u) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hΔ).mpr
      (hg_rev_cont.integrableOn_Icc (μ := MeasureTheory.volume))
  have hf_le_int : f (ℓ - u) ≤ f 0 + ∫ s in 0..(ℓ - u), g (ℓ - s) := by
    rcases eq_or_lt_of_le hΔ with h0 | _
    · rw [← h0, intervalIntegral.integral_same, add_zero]
    · let G : ℝ → ℝ := fun s ↦ ∫ r in 0..s, g (ℓ - r)
      have hG_cont : ContinuousOn G (Set.Icc 0 (ℓ - u)) := by
        have h1 := intervalIntegral.continuousOn_primitive_interval
          (a := 0) (b := ℓ - u) (Set.uIcc_of_le hΔ ▸
            hg_rev_cont.integrableOn_Icc (μ := MeasureTheory.volume))
        rwa [Set.uIcc_of_le hΔ] at h1
      have hG_deriv : ∀ s ∈ Set.Ioo 0 (ℓ - u), HasDerivAt G (g (ℓ - s)) s := fun s hs ↦
        intervalIntegral.integral_hasDerivAt_right
          (hint_g_rev.mono_set (by
            rw [Set.uIcc_of_le hs.1.le, Set.uIcc_of_le hΔ]
            exact Set.Icc_subset_Icc_right hs.2.le))
          ((hg_rev_cont.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs)
          (hg_rev_cont.continuousAt (Icc_mem_nhds hs.1 hs.2))
      have hh_anti : AntitoneOn (fun s ↦ f s - G s) (Set.Icc 0 (ℓ - u)) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc 0 (ℓ - u)) (hf_cont.sub hG_cont) ?_ ?_
        · intro s hs
          rw [interior_Icc] at hs
          exact ((hf_deriv s hs).fun_sub (hG_deriv s hs)).differentiableAt.differentiableWithinAt
        · intro s hs
          rw [interior_Icc] at hs
          rw [((hf_deriv s hs).fun_sub (hG_deriv s hs)).deriv]
          exact sub_nonpos.mpr (hf'_le_g s hs)
      have hle := hh_anti (Set.left_mem_Icc.mpr hΔ) (Set.right_mem_Icc.mpr hΔ) hΔ
      have hG0 : G 0 = 0 := intervalIntegral.integral_same
      linarith
  have hint_change : (∫ s in 0..(ℓ - u), g (ℓ - s)) = ∫ t in u..ℓ, g t := by
    have h := intervalIntegral.integral_comp_sub_left (fun t ↦ g t) ℓ (a := 0) (b := ℓ - u)
    simpa only [sub_zero, sub_sub_cancel] using h
  linarith

/-- **Continuous-time CTMC KL dissipation bound on an interval $[u, \ell]$**:
under the reverse Kolmogorov dynamics over $s \in [0, \ell - u]$ (corresponding to forward time
$t = \ell - s \in [u, \ell]$) with initial condition $q(\ell) = p(\ell)$,
$$\mathrm{KL}(q(u) \| p(u)) \le
  \int_u^\ell \sum_{x} q(t, x) \sum_{i \in [d]} \sum_{b \in \mathcal{V}}
    \mathcal{Q}_t(b, x^i) \, s^{\mathrm{true}}_t(x \odot_i b, x) \,
    \mathrm{bregmanIS}(\widehat{s}_t(x \odot_i b, x),
      s^{\mathrm{true}}_t(x \odot_i b, x)) \, \mathrm{d}t.$$ -/
theorem klDiv_ctmc_le_bregmanIS [Fintype V] [DecidableEq V]
    (qtok : ℝ → Matrix V V ℝ)
    (q p : ℝ → (Fin d → V) → ℝ)
    (sHatP : ℝ → Fin d → V → ℝ)
    (u ℓ : ℝ) (huℓ : u ≤ ℓ)
    (hqtok : ∀ t ∈ Set.Icc u ℓ, ∀ a b : V, a ≠ b → 0 ≤ qtok t a b)
    (hq_init : q ℓ = p ℓ)
    (hq_cont : ∀ x : Fin d → V, ContinuousOn (fun s ↦ q (ℓ - s) x) (Set.Icc 0 (ℓ - u)))
    (hp_cont : ∀ x : Fin d → V, ContinuousOn (fun s ↦ p (ℓ - s) x) (Set.Icc 0 (ℓ - u)))
    (hq_nn : ∀ s ∈ Set.Icc 0 (ℓ - u), ∀ x : Fin d → V, 0 ≤ q (ℓ - s) x)
    (hp_pos : ∀ s ∈ Set.Icc 0 (ℓ - u), ∀ x : Fin d → V, 0 < p (ℓ - s) x)
    (hq_deriv : ∀ s ∈ Set.Ioo 0 (ℓ - u), ∀ x : Fin d → V,
      HasDerivAt (fun r ↦ q (ℓ - r) x)
        (-∑ y : Fin d → V, q (ℓ - s) y * productRateMatrix d (qtok (ℓ - s)) y x) s)
    (hp_deriv : ∀ s ∈ Set.Ioo 0 (ℓ - u), ∀ x : Fin d → V,
      HasDerivAt (fun r ↦ p (ℓ - r) x)
        (∑ y : Fin d → V, p (ℓ - s) y *
          reverseRateMatrix (productRateMatrix d (qtok (ℓ - s)))
            (estScore (fun i _ ↦ sHatP (ℓ - s) i)) y x) s)
    (hq_zero_sq : ∀ s ∈ Set.Ioo 0 (ℓ - u), ∀ x : Fin d → V,
      q (ℓ - s) x = 0 → ∃ C ≥ 0, ∀ᶠ r in nhds s, q (ℓ - r) x ≤ C * (r - s) ^ 2)
    (hzero_jump : ∀ s ∈ Set.Ioo 0 (ℓ - u), ∀ x y : Fin d → V, y ≠ x →
      productRateMatrix d (qtok (ℓ - s)) y x ≠ 0 → (0 < q (ℓ - s) x ↔ 0 < q (ℓ - s) y))
    (hsHatP : ∀ t ∈ Set.Icc u ℓ, ∀ i a, 0 < sHatP t i a)
    (hg_cont : ContinuousOn
      (fun t ↦ ∑ x : Fin d → V, q t x * ∑ i : Fin d, ∑ b : V,
        qtok t b (x i) * (q t (updateCoord x i b) / q t x) *
          bregmanIS (estScore (fun k _ ↦ sHatP t k) (updateCoord x i b) x)
            (q t (updateCoord x i b) / q t x))
      (Set.Icc u ℓ)) :
    discreteKLDiv (q u) (p u) ≤
      ∫ t in u..ℓ,
        ∑ x : Fin d → V, q t x * ∑ i : Fin d, ∑ b : V,
          qtok t b (x i) * (q t (updateCoord x i b) / q t x) *
            bregmanIS (estScore (fun k _ ↦ sHatP t k) (updateCoord x i b) x)
              (q t (updateCoord x i b) / q t x) := by
  let f : ℝ → ℝ := fun s ↦ ∑ x : Fin d → V, q (ℓ - s) x * Real.log (q (ℓ - s) x / p (ℓ - s) x)
  let g : ℝ → ℝ := fun t ↦
    ∑ x : Fin d → V, q t x * ∑ i : Fin d, ∑ b : V,
      qtok t b (x i) * (q t (updateCoord x i b) / q t x) *
        bregmanIS (estScore (fun k _ ↦ sHatP t k) (updateCoord x i b) x)
          (q t (updateCoord x i b) / q t x)
  have hf_cont : ContinuousOn f (Set.Icc 0 (ℓ - u)) := by
    refine continuousOn_sum _ _ _ fun x _ ↦ ?_
    have hsplit : ∀ s ∈ Set.Icc 0 (ℓ - u),
        q (ℓ - s) x * Real.log (q (ℓ - s) x) - q (ℓ - s) x * Real.log (p (ℓ - s) x) =
          q (ℓ - s) x * Real.log (q (ℓ - s) x / p (ℓ - s) x) := fun s hs ↦ by
      by_cases hqx : q (ℓ - s) x = 0
      · simp [hqx]
      · rw [Real.log_div hqx (hp_pos s hs x).ne', mul_sub]
    exact ContinuousOn.congr
      ((Real.continuous_mul_log.comp_continuousOn (hq_cont x)).sub
        ((hq_cont x).mul ((hp_cont x).log fun s hs ↦ (hp_pos s hs x).ne')))
      fun s hs ↦ (hsplit s hs).symm
  let f' : ℝ → ℝ := fun s ↦
    ∑ x ∈ univ.filter (fun x ↦ 0 < q (ℓ - s) x),
      ((-∑ y, q (ℓ - s) y * productRateMatrix d (qtok (ℓ - s)) y x) *
        Real.log (q (ℓ - s) x / p (ℓ - s) x) +
       (-∑ y, q (ℓ - s) y * productRateMatrix d (qtok (ℓ - s)) y x) -
       (q (ℓ - s) x / p (ℓ - s) x) *
         (∑ y, p (ℓ - s) y * reverseRateMatrix (productRateMatrix d (qtok (ℓ - s)))
           (estScore (fun i _ ↦ sHatP (ℓ - s) i)) y x))
  have hf_deriv : ∀ s ∈ Set.Ioo 0 (ℓ - u), HasDerivAt f (f' s) s := by
    intro s hs
    have hs_icc : s ∈ Set.Icc 0 (ℓ - u) := Set.Ioo_subset_Icc_self hs
    have hsum :
        HasDerivAt f
          (∑ x : Fin d → V,
            if 0 < q (ℓ - s) x then
              ((-∑ y, q (ℓ - s) y * productRateMatrix d (qtok (ℓ - s)) y x) *
                Real.log (q (ℓ - s) x / p (ℓ - s) x) +
               (-∑ y, q (ℓ - s) y * productRateMatrix d (qtok (ℓ - s)) y x) -
               (q (ℓ - s) x / p (ℓ - s) x) *
                 (∑ y, p (ℓ - s) y * reverseRateMatrix (productRateMatrix d (qtok (ℓ - s)))
                   (estScore (fun i _ ↦ sHatP (ℓ - s) i)) y x))
            else 0) s := by
      refine HasDerivAt.fun_sum fun x _ ↦ ?_
      by_cases hqx : 0 < q (ℓ - s) x
      · simp only [hqx, ↓reduceIte]
        have hq_d := hq_deriv s hs x
        have hprod_d := hq_d.fun_mul
          ((hq_d.fun_div (hp_deriv s hs x) (hp_pos s hs_icc x).ne').log
            (div_pos hqx (hp_pos s hs_icc x)).ne')
        convert hprod_d using 1
        field_simp [(hp_pos s hs_icc x).ne', hqx.ne']; ring
      · simp only [hqx, ↓reduceIte]
        obtain ⟨C, hC, hsq⟩ := hq_zero_sq s hs x (le_antisymm (not_lt.mp hqx) (hq_nn s hs_icc x))
        have hu_nn : ∀ᶠ r in nhds s, 0 ≤ q (ℓ - r) x := by
          filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
          exact hq_nn r (Set.Ioo_subset_Icc_self hr) x
        exact hasDerivAt_mul_log_div_of_le_sq hC hu_nn hsq
          ((hp_cont x).continuousAt (Icc_mem_nhds hs.1 hs.2)) (hp_pos s hs_icc x)
    convert hsum using 1
    dsimp only [f']; rw [sum_filter]
  have hf'_le_g : ∀ s ∈ Set.Ioo 0 (ℓ - u), f' s ≤ g (ℓ - s) := fun s hs ↦ by
    have hs_icc : s ∈ Set.Icc 0 (ℓ - u) := Set.Ioo_subset_Icc_self hs
    have ht_icc : ℓ - s ∈ Set.Icc u ℓ := ⟨by linarith [hs_icc.2], by linarith [hs_icc.1]⟩
    exact kl_ctmc_rate_ineq (qtok (ℓ - s)) (hqtok (ℓ - s) ht_icc) (q (ℓ - s)) (p (ℓ - s))
      (hq_nn s hs_icc) (hp_pos s hs_icc) (hzero_jump s hs) (sHatP (ℓ - s)) (hsHatP (ℓ - s) ht_icc)
  have hle := kl_antitone_integral_bound huℓ hf_cont hf_deriv hg_cont hf'_le_g
  have hf0 : f 0 = 0 := by simp [f, hq_init]
  have hf_end : f (ℓ - u) = discreteKLDiv (q u) (p u) := by
    rw [discreteKLDiv_eq_sum]; simp [f]
  linarith

/-- **Continuous-time two-generator reverse-CTMC KL dissipation bound on $[u, \ell]$**:
when $s \mapsto q(\ell - s)$ evolves under
`reverseRateMatrix (productRateMatrix d (qtok (ℓ - s))) (sTrue (ℓ - s))` and
$s \mapsto p(\ell - s)$ evolves under
`reverseRateMatrix (productRateMatrix d (qtok (ℓ - s))) (estScore (fun i _ ↦ sHatP (ℓ - s) i))`
from $q(\ell) = p(\ell)$ with $q \le C p$,
$$\mathrm{KL}(q(u) \| p(u)) \le
  \int_u^\ell \sum_{x} q(t, x) \sum_{i \in [d]} \sum_{b \in \mathcal{V}}
    \mathcal{Q}_t(b, x^i) \, s^{\mathrm{true}}_t(x \odot_i b, x) \,
    \mathrm{bregmanIS}(\widehat{s}_t(x \odot_i b, x),
      s^{\mathrm{true}}_t(x \odot_i b, x)) \, \mathrm{d}t.$$ -/
theorem klDiv_two_reverse_ctmc_le_bregmanIS [Fintype V] [DecidableEq V]
    (qtok : ℝ → Matrix V V ℝ)
    (q p : ℝ → (Fin d → V) → ℝ)
    (sTrue : ℝ → (Fin d → V) → (Fin d → V) → ℝ)
    (sHatP : ℝ → Fin d → V → ℝ)
    (u ℓ : ℝ) (huℓ : u ≤ ℓ)
    (hqtok : ∀ t ∈ Set.Icc u ℓ, ∀ a b : V, a ≠ b → 0 ≤ qtok t a b)
    (hq_init : q ℓ = p ℓ)
    (hq_cont : ∀ x : Fin d → V, ContinuousOn (fun s ↦ q (ℓ - s) x) (Set.Icc 0 (ℓ - u)))
    (hp_cont : ∀ x : Fin d → V, ContinuousOn (fun s ↦ p (ℓ - s) x) (Set.Icc 0 (ℓ - u)))
    (hq_nn : ∀ s ∈ Set.Icc 0 (ℓ - u), ∀ x : Fin d → V, 0 ≤ q (ℓ - s) x)
    (hp_nn : ∀ s ∈ Set.Icc 0 (ℓ - u), ∀ x : Fin d → V, 0 ≤ p (ℓ - s) x)
    (hq_le_mul_p : ∃ C ≥ 1, ∀ s ∈ Set.Icc 0 (ℓ - u), ∀ x : Fin d → V,
      q (ℓ - s) x ≤ C * p (ℓ - s) x)
    (hq_deriv : ∀ s ∈ Set.Ioo 0 (ℓ - u), ∀ x : Fin d → V,
      HasDerivAt (fun r ↦ q (ℓ - r) x)
        (∑ y : Fin d → V, q (ℓ - s) y *
          reverseRateMatrix (productRateMatrix d (qtok (ℓ - s))) (sTrue (ℓ - s)) y x) s)
    (hp_deriv : ∀ s ∈ Set.Ioo 0 (ℓ - u), ∀ x : Fin d → V,
      HasDerivAt (fun r ↦ p (ℓ - r) x)
        (∑ y : Fin d → V, p (ℓ - s) y *
          reverseRateMatrix (productRateMatrix d (qtok (ℓ - s)))
            (estScore (fun i _ ↦ sHatP (ℓ - s) i)) y x) s)
    (hq_zero_nhds : ∀ s ∈ Set.Ioo 0 (ℓ - u), ∀ x : Fin d → V,
      q (ℓ - s) x = 0 → ∀ᶠ r in nhds s, q (ℓ - r) x = 0)
    (hsTrue_pos : ∀ t ∈ Set.Icc u ℓ, ∀ x i b, 0 < sTrue t (updateCoord x i b) x)
    (hsTrue_self : ∀ t ∈ Set.Icc u ℓ, ∀ x, sTrue t x x = 1)
    (hsHatP : ∀ t ∈ Set.Icc u ℓ, ∀ i a, 0 < sHatP t i a)
    (hg_cont : ContinuousOn
      (fun t ↦ ∑ x : Fin d → V, q t x * ∑ i : Fin d, ∑ b : V,
        qtok t b (x i) * sTrue t (updateCoord x i b) x *
          bregmanIS (estScore (fun k _ ↦ sHatP t k) (updateCoord x i b) x)
            (sTrue t (updateCoord x i b) x))
      (Set.Icc u ℓ)) :
    discreteKLDiv (q u) (p u) ≤
      ∫ t in u..ℓ,
        ∑ x : Fin d → V, q t x * ∑ i : Fin d, ∑ b : V,
          qtok t b (x i) * sTrue t (updateCoord x i b) x *
            bregmanIS (estScore (fun k _ ↦ sHatP t k) (updateCoord x i b) x)
              (sTrue t (updateCoord x i b) x) := by
  obtain ⟨C, hC, hle⟩ := hq_le_mul_p
  have hp_dom : ∀ s ∈ Set.Icc 0 (ℓ - u), ∀ x : Fin d → V, 0 < q (ℓ - s) x → 0 < p (ℓ - s) x :=
    fun s hs x hqx ↦ pos_of_mul_pos_right (lt_of_lt_of_le hqx (hle s hs x)) (by linarith)
  let f : ℝ → ℝ := fun s ↦ ∑ x : Fin d → V, q (ℓ - s) x * Real.log (q (ℓ - s) x / p (ℓ - s) x)
  let g : ℝ → ℝ := fun t ↦
    ∑ x : Fin d → V, q t x * ∑ i : Fin d, ∑ b : V,
      qtok t b (x i) * sTrue t (updateCoord x i b) x *
        bregmanIS (estScore (fun k _ ↦ sHatP t k) (updateCoord x i b) x)
          (sTrue t (updateCoord x i b) x)
  have hf_cont : ContinuousOn f (Set.Icc 0 (ℓ - u)) :=
    continuousOn_sum _ _ _ fun x _ ↦ continuousOn_mul_log_div_of_le_mul (hq_cont x)
      (hp_cont x) (fun s hs ↦ hq_nn s hs x) (fun s hs ↦ hp_nn s hs x) (fun s hs ↦ hle s hs x)
  let f' : ℝ → ℝ := fun s ↦
    ∑ x ∈ univ.filter (fun x ↦ 0 < q (ℓ - s) x),
      ((∑ y, q (ℓ - s) y *
          reverseRateMatrix (productRateMatrix d (qtok (ℓ - s))) (sTrue (ℓ - s)) y x) *
        Real.log (q (ℓ - s) x / p (ℓ - s) x) +
       (∑ y, q (ℓ - s) y *
          reverseRateMatrix (productRateMatrix d (qtok (ℓ - s))) (sTrue (ℓ - s)) y x) -
       (q (ℓ - s) x / p (ℓ - s) x) *
         (∑ y, p (ℓ - s) y *
           reverseRateMatrix (productRateMatrix d (qtok (ℓ - s)))
             (estScore (fun i _ ↦ sHatP (ℓ - s) i)) y x))
  have hf_deriv : ∀ s ∈ Set.Ioo 0 (ℓ - u), HasDerivAt f (f' s) s := by
    intro s hs
    have hs_icc : s ∈ Set.Icc 0 (ℓ - u) := Set.Ioo_subset_Icc_self hs
    have hsum :
        HasDerivAt f
          (∑ x : Fin d → V,
            if 0 < q (ℓ - s) x then
              ((∑ y, q (ℓ - s) y *
                  reverseRateMatrix (productRateMatrix d (qtok (ℓ - s))) (sTrue (ℓ - s)) y x) *
                Real.log (q (ℓ - s) x / p (ℓ - s) x) +
               (∑ y, q (ℓ - s) y *
                  reverseRateMatrix (productRateMatrix d (qtok (ℓ - s))) (sTrue (ℓ - s)) y x) -
               (q (ℓ - s) x / p (ℓ - s) x) *
                 (∑ y, p (ℓ - s) y *
                   reverseRateMatrix (productRateMatrix d (qtok (ℓ - s)))
                     (estScore (fun i _ ↦ sHatP (ℓ - s) i)) y x))
            else 0) s := by
      refine HasDerivAt.fun_sum fun x _ ↦ ?_
      by_cases hqx : 0 < q (ℓ - s) x
      · simp only [hqx, ↓reduceIte]
        have hpx : 0 < p (ℓ - s) x := hp_dom s hs_icc x hqx
        have hq_d := hq_deriv s hs x
        have hprod_d := hq_d.fun_mul
          ((hq_d.fun_div (hp_deriv s hs x) hpx.ne').log (div_pos hqx hpx).ne')
        convert hprod_d using 1
        field_simp [hpx.ne', hqx.ne']; ring
      · simp only [hqx, ↓reduceIte]
        refine (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ?_
        filter_upwards [hq_zero_nhds s hs x (le_antisymm (not_lt.mp hqx) (hq_nn s hs_icc x))]
          with r hr
        simp [hr]
    convert hsum using 1
    dsimp only [f']; rw [sum_filter]
  have hf'_le_g : ∀ s ∈ Set.Ioo 0 (ℓ - u), f' s ≤ g (ℓ - s) := by
    intro s hs
    have hs_icc : s ∈ Set.Icc 0 (ℓ - u) := Set.Ioo_subset_Icc_self hs
    have ht_icc : ℓ - s ∈ Set.Icc u ℓ := ⟨by linarith [hs_icc.2], by linarith [hs_icc.1]⟩
    have hqDeriv_zero : ∀ x : Fin d → V, q (ℓ - s) x = 0 →
        ∑ y : Fin d → V, q (ℓ - s) y *
          reverseRateMatrix (productRateMatrix d (qtok (ℓ - s))) (sTrue (ℓ - s)) y x = 0 := by
      intro x hqx0
      have hmin : IsLocalMin (fun r ↦ q (ℓ - r) x) s := by
        filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
        simpa [hqx0] using hq_nn r (Set.Ioo_subset_Icc_self hr) x
      exact hmin.hasDerivAt_eq_zero (hq_deriv s hs x)
    exact kl_two_reverse_ctmc_rate_ineq (qtok (ℓ - s)) (hqtok (ℓ - s) ht_icc)
      (q (ℓ - s)) (p (ℓ - s)) (hq_nn s hs_icc) (hp_nn s hs_icc) (hp_dom s hs_icc)
      (sTrue (ℓ - s)) (hsTrue_pos (ℓ - s) ht_icc) (hsTrue_self (ℓ - s) ht_icc)
      (sHatP (ℓ - s)) (hsHatP (ℓ - s) ht_icc) hqDeriv_zero
  have hle := kl_antitone_integral_bound huℓ hf_cont hf_deriv hg_cont hf'_le_g
  have hf0 : f 0 = 0 := by
    dsimp only [f]; refine sum_eq_zero fun x _ ↦ ?_; rw [sub_zero, hq_init]
    by_cases hpx : p ℓ x = 0 <;> simp [hpx]
  have hf_end : f (ℓ - u) = discreteKLDiv (q u) (p u) := by
    rw [discreteKLDiv_eq_sum]; simp [f]
  linarith

/-- **Proposition 2 (`\label{thm:main-err-decomp}`, `results.tex`, lines 38–54, proved in
`appendix/proofs_main.tex`, lines 146–180)**:
for any discretization step $0 \le u \le \ell \le T$, conditioning on $X_\ell = x_\ell$ via the
KL chain rule (`klDiv_chain_rule_of_dom`), applying the two-generator reverse-CTMC KL dissipation
bound (`klDiv_two_reverse_ctmc_le_bregmanIS`) on each conditional trajectory
$q_{t \mid \ell}(\cdot \mid x_\ell)$ vs. $p_{t \mid \ell}(\cdot \mid x_\ell)$, and splitting the
total Itakura–Saito divergence rate via `err_decomp_rate_pythagorean` yields
$$\mathrm{KL}(q_u \| p_u) \le \mathrm{KL}(q_\ell \| p_\ell) +
  \varepsilon_{\mathrm{approx}}(u, \ell) + \varepsilon_{\mathrm{discr}}(u, \ell).$$ -/
theorem thm_main_err_decomp [Fintype V] [DecidableEq V]
    (qtok : ℝ → Matrix V V ℝ)
    (qJoint : ℝ → (Fin d → V) → (Fin d → V) → ℝ)
    (pEll : (Fin d → V) → ℝ)
    (pCond : ℝ → (Fin d → V) → (Fin d → V) → ℝ)
    (sTrue : ℝ → (Fin d → V) → (Fin d → V) → ℝ)
    (sTildeP sHatP : ℝ → (Fin d → V) → Fin d → V → ℝ)
    (u ℓ : ℝ) (huℓ : u ≤ ℓ)
    (hqtok : ∀ t ∈ Set.Icc u ℓ, ∀ a b : V, a ≠ b → 0 ≤ qtok t a b)
    (hqEll_indep : ∀ t ∈ Set.Icc u ℓ, ∀ xEll : Fin d → V,
      (∑ x : Fin d → V, qJoint t x xEll) = ∑ x : Fin d → V, qJoint ℓ x xEll)
    (hq_diag : ∀ x xEll : Fin d → V, x ≠ xEll → qJoint ℓ x xEll = 0)
    (hqJoint_nn : ∀ t ∈ Set.Icc u ℓ, ∀ x xEll, 0 ≤ qJoint t x xEll)
    (hpEll_pos : ∀ xEll, 0 < pEll xEll)
    (hpCond_init : ∀ xEll x, pCond ℓ xEll x = if x = xEll then 1 else 0)
    (hpCond_nn : ∀ t ∈ Set.Icc u ℓ, ∀ xEll x, 0 ≤ pCond t xEll x)
    (hpCond_diag_pos : ∀ x, 0 < pCond u x x)
    (hqCond_le_mul_pCond : ∀ xEll, 0 < (∑ z, qJoint ℓ z xEll) →
      ∃ C ≥ 1, ∀ t ∈ Set.Icc u ℓ, ∀ x,
        qJoint t x xEll / (∑ z, qJoint ℓ z xEll) ≤ C * pCond t xEll x)
    (hqCond_cont : ∀ xEll x, ContinuousOn (fun s ↦ qJoint (ℓ - s) x xEll /
      (∑ z, qJoint ℓ z xEll)) (Set.Icc 0 (ℓ - u)))
    (hpCond_cont : ∀ xEll x, ContinuousOn (fun s ↦ pCond (ℓ - s) xEll x) (Set.Icc 0 (ℓ - u)))
    (hqCond_deriv : ∀ xEll, 0 < (∑ z, qJoint ℓ z xEll) →
      ∀ s ∈ Set.Ioo 0 (ℓ - u), ∀ x,
        HasDerivAt (fun r ↦ qJoint (ℓ - r) x xEll / (∑ z, qJoint ℓ z xEll))
          (∑ y, (qJoint (ℓ - s) y xEll / (∑ z, qJoint ℓ z xEll)) *
            reverseRateMatrix (productRateMatrix d (qtok (ℓ - s))) (sTrue (ℓ - s)) y x) s)
    (hpCond_deriv : ∀ xEll, 0 < (∑ z, qJoint ℓ z xEll) →
      ∀ s ∈ Set.Ioo 0 (ℓ - u), ∀ x,
        HasDerivAt (fun r ↦ pCond (ℓ - r) xEll x)
          (∑ y, pCond (ℓ - s) xEll y *
            reverseRateMatrix (productRateMatrix d (qtok (ℓ - s)))
              (estScore (fun i _ ↦ sHatP (ℓ - s) xEll i)) y x) s)
    (hqCond_zero_nhds : ∀ xEll, 0 < (∑ z, qJoint ℓ z xEll) →
      ∀ s ∈ Set.Ioo 0 (ℓ - u), ∀ x,
        qJoint (ℓ - s) x xEll / (∑ z, qJoint ℓ z xEll) = 0 →
          ∀ᶠ r in nhds s, qJoint (ℓ - r) x xEll / (∑ z, qJoint ℓ z xEll) = 0)
    (hsTrue_pos : ∀ t ∈ Set.Icc u ℓ, ∀ x i b, 0 < sTrue t (updateCoord x i b) x)
    (hsTrue_self : ∀ t ∈ Set.Icc u ℓ, ∀ x, sTrue t x x = 1)
    (hsTildeP : ∀ t ∈ Set.Icc u ℓ, ∀ xEll i a, 0 < sTildeP t xEll i a)
    (hsHatP : ∀ t ∈ Set.Icc u ℓ, ∀ xEll i a, 0 < sHatP t xEll i a)
    (hcond : ∀ t ∈ Set.Icc u ℓ, ∀ (xEll : Fin d → V) (i : Fin d) (a b : V),
      (∑ xMinus : {j : Fin d // j ≠ i} → V,
        qJoint t (insertCoord i xMinus a) xEll *
          sTrue t (insertCoord i xMinus b) (insertCoord i xMinus a)) =
      (∑ xMinus : {j : Fin d // j ≠ i} → V, qJoint t (insertCoord i xMinus a) xEll) *
        (sTildeP t xEll i b / sTildeP t xEll i a))
    (hg_cond_cont : ∀ xEll, ContinuousOn
      (fun t ↦ ∑ x : Fin d → V, (qJoint t x xEll / (∑ z, qJoint ℓ z xEll)) *
        ∑ i : Fin d, ∑ b : V,
          qtok t b (x i) * sTrue t (updateCoord x i b) x *
            bregmanIS (estScore (fun k _ ↦ sHatP t xEll k) (updateCoord x i b) x)
              (sTrue t (updateCoord x i b) x))
      (Set.Icc u ℓ))
    (hIntApprox : IntervalIntegrable
      (fun t ↦ approxErrRate (qtok t) (qJoint t)
        (fun xEll ↦ estScore (fun i _ ↦ sTildeP t xEll i))
        (fun xEll ↦ estScore (fun i _ ↦ sHatP t xEll i)))
      MeasureTheory.volume u ℓ)
    (hIntDiscr : IntervalIntegrable
      (fun t ↦ discrErrRate (qtok t) (qJoint t) (sTrue t)
        (fun xEll ↦ estScore (fun i _ ↦ sTildeP t xEll i)))
      MeasureTheory.volume u ℓ) :
    let q : ℝ → (Fin d → V) → ℝ := fun t x ↦ ∑ xEll : Fin d → V, qJoint t x xEll
    let p : ℝ → (Fin d → V) → ℝ := fun t x ↦ ∑ xEll : Fin d → V, pEll xEll * pCond t xEll x
    let sTilde := fun t xEll ↦ estScore (fun i _ ↦ sTildeP t xEll i)
    let sHat := fun t xEll ↦ estScore (fun i _ ↦ sHatP t xEll i)
    discreteKLDiv (q u) (p u) ≤
      discreteKLDiv (q ℓ) (p ℓ) +
        approxErrStep qtok qJoint sTilde sHat u ℓ +
        discrErrStep qtok qJoint sTrue sTilde u ℓ := by
  intro q p sTilde sHat
  have hΔ : 0 ≤ ℓ - u := sub_nonneg.mpr huℓ
  have hu_icc : u ∈ Set.Icc u ℓ := Set.left_mem_Icc.mpr huℓ
  have hℓ_icc : ℓ ∈ Set.Icc u ℓ := Set.right_mem_Icc.mpr huℓ
  let qEll : (Fin d → V) → ℝ := fun xEll ↦ ∑ x : Fin d → V, qJoint ℓ x xEll
  have hqEll_nn : ∀ xEll, 0 ≤ qEll xEll := fun xEll ↦
    sum_nonneg fun x _ ↦ hqJoint_nn ℓ hℓ_icc x xEll
  have hqEll_eq_qℓ : qEll = q ℓ := by
    ext xEll; dsimp only [qEll, q]
    rw [sum_eq_single xEll (fun x _ hx ↦ hq_diag x xEll hx) (fun h ↦ (h (mem_univ xEll)).elim),
      sum_eq_single xEll (fun y _ hyx ↦ hq_diag xEll y hyx.symm)
        (fun h ↦ (h (mem_univ xEll)).elim)]
  have hpEll_eq_pℓ : pEll = p ℓ := by
    ext x; dsimp only [p]; simp_rw [hpCond_init]
    rw [sum_eq_single x (fun xEll _ hne ↦ by simp [Ne.symm hne]) (fun h ↦ (h (mem_univ x)).elim)]
    simp
  let qJointU : (Fin d → V) → (Fin d → V) → ℝ := fun x xEll ↦ qJoint u x xEll
  let pJointU : (Fin d → V) → (Fin d → V) → ℝ := fun x xEll ↦ pEll xEll * pCond u xEll x
  have hq2_eq : (fun xEll ↦ ∑ x : Fin d → V, qJointU x xEll) = qEll :=
    funext fun xEll ↦ hqEll_indep u hu_icc xEll
  have hpJointU_nn : ∀ x xEll, 0 ≤ pJointU x xEll := fun x xEll ↦
    mul_nonneg (hpEll_pos xEll).le (hpCond_nn u hu_icc xEll x)
  have hpJointU_dom : ∀ x xEll, 0 < qJointU x xEll → 0 < pJointU x xEll := by
    intro x xEll hqpos
    have hqEll_pos : 0 < qEll xEll := by
      rw [← congrFun hq2_eq xEll]
      exact lt_of_lt_of_le hqpos (single_le_sum (fun z _ ↦ hqJoint_nn u hu_icc z xEll) (mem_univ x))
    obtain ⟨C, hC, hle⟩ := hqCond_le_mul_pCond xEll hqEll_pos
    exact mul_pos (hpEll_pos xEll)
      (pos_of_mul_pos_right (lt_of_lt_of_le (div_pos hqpos hqEll_pos) (hle u hu_icc x))
        (by linarith))
  have hp1_pos : ∀ x, 0 < ∑ xEll : Fin d → V, pJointU x xEll := fun x ↦
    lt_of_lt_of_le (mul_pos (hpEll_pos x) (hpCond_diag_pos x))
      (single_le_sum (fun xEll _ ↦ hpJointU_nn x xEll) (mem_univ x))
  have hp2_pos : ∀ xEll, 0 < ∑ x : Fin d → V, pJointU x xEll := fun xEll ↦
    lt_of_lt_of_le (mul_pos (hpEll_pos xEll) (hpCond_diag_pos xEll))
      (single_le_sum (fun x _ ↦ hpJointU_nn x xEll) (mem_univ xEll))
  have hdpi := klDiv_marginal_le_joint_of_dom (hqJoint_nn u hu_icc) hpJointU_nn hpJointU_dom hp1_pos
  have hchain := klDiv_chain_rule_of_dom (hqJoint_nn u hu_icc) hpJointU_nn hpJointU_dom hp2_pos
  have hpCond_sum1 : ∀ xEll, 0 < qEll xEll → ∑ x : Fin d → V, pCond u xEll x = 1 := by
    intro xEll hqEll_pos
    rcases eq_or_lt_of_le hΔ with h0 | _
    · have huℓ_eq : u = ℓ := by linarith
      subst huℓ_eq; simp [hpCond_init]
    · let S : ℝ → ℝ := fun s ↦ ∑ x : Fin d → V, pCond (ℓ - s) xEll x
      have hS_cont : ContinuousOn S (Set.Icc 0 (ℓ - u)) :=
        continuousOn_sum univ _ _ fun x _ ↦ hpCond_cont xEll x
      have hS_deriv : ∀ s ∈ Set.Ioo 0 (ℓ - u), HasDerivAt S 0 s := fun s hs ↦ by
        convert HasDerivAt.fun_sum fun x (_ : x ∈ univ) ↦
          hpCond_deriv xEll hqEll_pos s hs x using 1
        rw [sum_comm]; refine (sum_eq_zero fun y _ ↦ ?_).symm
        rw [← mul_sum, ← add_sum_erase univ _ (mem_univ y), reverseRateMatrix_diag]
        refine mul_eq_zero_of_right _ ?_
        have hsum_off :
            (∑ x ∈ univ.erase y,
              reverseRateMatrix (productRateMatrix d (qtok (ℓ - s)))
                (estScore (fun i _ ↦ sHatP (ℓ - s) xEll i)) y x) =
            ∑ x ∈ univ.erase y,
              productRateMatrix d (qtok (ℓ - s)) x y *
                estScore (fun i _ ↦ sHatP (ℓ - s) xEll i) x y :=
          sum_congr rfl fun x hx ↦ reverseRateMatrix_offDiag _ _ (ne_of_mem_erase hx).symm
        linarith
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
        hΔ hS_cont hS_deriv intervalIntegrable_const
      simp only [intervalIntegral.integral_zero] at hftc
      have hS0 : S 0 = 1 := by simp [S, hpCond_init]
      have hSend : S (ℓ - u) = ∑ x : Fin d → V, pCond u xEll x := by simp [S]
      linarith
  let rateTerm : ℝ → (Fin d → V) → (Fin d → V) → ℝ := fun t x xEll ↦
    ∑ i : Fin d, ∑ b : V, qtok t b (x i) * sTrue t (updateCoord x i b) x *
      bregmanIS (sHat t xEll (updateCoord x i b) x) (sTrue t (updateCoord x i b) x)
  have hcond_bound : ∀ xEll : Fin d → V, 0 < qEll xEll →
      discreteKLDiv (fun x ↦ qJointU x xEll / (∑ z, qJointU z xEll))
        (fun x ↦ pJointU x xEll / (∑ z, pJointU z xEll)) ≤
      ∫ t in u..ℓ, ∑ x : Fin d → V, (qJoint t x xEll / qEll xEll) * rateTerm t x xEll := by
    intro xEll hqEll_pos
    have hq_norm : (fun x ↦ qJointU x xEll / (∑ z, qJointU z xEll)) =
        fun x ↦ qJoint u x xEll / qEll xEll := funext fun x ↦ by rw [congrFun hq2_eq xEll]
    have hp_norm : (fun x ↦ pJointU x xEll / (∑ z, pJointU z xEll)) = pCond u xEll :=
      funext fun x ↦ by
        dsimp only [pJointU]
        rw [← mul_sum, hpCond_sum1 xEll hqEll_pos, mul_one,
          mul_div_cancel_left₀ _ (hpEll_pos xEll).ne']
    rw [hq_norm, hp_norm]
    obtain ⟨C, hC, hle⟩ := hqCond_le_mul_pCond xEll hqEll_pos
    refine klDiv_two_reverse_ctmc_le_bregmanIS qtok
      (fun t x ↦ qJoint t x xEll / qEll xEll) (fun t x ↦ pCond t xEll x)
      sTrue (fun t i a ↦ sHatP t xEll i a) u ℓ huℓ hqtok ?_ (hqCond_cont xEll) (hpCond_cont xEll)
      (fun s hs x ↦ div_nonneg (hqJoint_nn (ℓ - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ x xEll)
        hqEll_pos.le)
      (fun s hs x ↦ hpCond_nn (ℓ - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ xEll x)
      ⟨C, hC, fun s hs x ↦ hle (ℓ - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ x⟩
      (hqCond_deriv xEll hqEll_pos) (hpCond_deriv xEll hqEll_pos)
      (hqCond_zero_nhds xEll hqEll_pos) hsTrue_pos hsTrue_self
      (fun t ht i a ↦ hsHatP t ht xEll i a) (hg_cond_cont xEll)
    ext x; rw [hpCond_init]
    by_cases hx : x = xEll
    · subst hx
      have hqEll_single : qEll x = qJoint ℓ x x := by
        dsimp only [qEll]
        exact sum_eq_single x (fun y _ hyx ↦ hq_diag y x hyx) (fun h ↦ (h (mem_univ x)).elim)
      rw [hqEll_single, div_self (hqEll_single ▸ hqEll_pos).ne',
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    · rw [hq_diag x xEll hx, zero_div, ite_eq_right_iff.mpr (fun h ↦ absurd h hx)]
  have hintegrand_eq : ∀ xEll : Fin d → V, ∀ t ∈ Set.Icc u ℓ,
      qEll xEll * (∑ x : Fin d → V, (qJoint t x xEll / qEll xEll) * rateTerm t x xEll) =
        ∑ x : Fin d → V, qJoint t x xEll * rateTerm t x xEll := by
    intro xEll t ht_icc; rw [mul_sum]; refine sum_congr rfl fun x _ ↦ ?_
    by_cases hqEll0 : qEll xEll = 0
    · have hq0 : qJoint t x xEll = 0 :=
        (sum_eq_zero_iff_of_nonneg fun z _ ↦ hqJoint_nn t ht_icc z xEll).mp
          (hqEll_indep t ht_icc xEll ▸ hqEll0) x (mem_univ x)
      simp [hqEll0, hq0]
    · rw [← mul_assoc, mul_div_cancel₀ _ hqEll0]
  have hsum_cond :
      (∑ xEll : Fin d → V, (∑ x : Fin d → V, qJointU x xEll) *
        discreteKLDiv (fun x ↦ qJointU x xEll / (∑ z, qJointU z xEll))
          (fun x ↦ pJointU x xEll / (∑ z, pJointU z xEll))) ≤
      ∫ t in u..ℓ, ∑ x : Fin d → V, ∑ xEll : Fin d → V, qJoint t x xEll * rateTerm t x xEll := by
    have hint_inner : ∀ xEll : Fin d → V, IntegrableOn
        (fun t ↦ ∑ x : Fin d → V, qJoint t x xEll * rateTerm t x xEll)
        (Set.Ioc u ℓ) MeasureTheory.volume := fun xEll ↦
      (((hg_cond_cont xEll).const_mul (qEll xEll)).integrableOn_Icc.congr_fun
        (fun t ht ↦ hintegrand_eq xEll t ht) measurableSet_Icc).mono_set Set.Ioc_subset_Icc_self
    calc (∑ xEll : Fin d → V, (∑ x : Fin d → V, qJointU x xEll) *
          discreteKLDiv (fun x ↦ qJointU x xEll / (∑ z, qJointU z xEll))
            (fun x ↦ pJointU x xEll / (∑ z, pJointU z xEll)))
        ≤ ∑ xEll : Fin d → V, qEll xEll *
            ∫ t in u..ℓ, ∑ x : Fin d → V, (qJoint t x xEll / qEll xEll) * rateTerm t x xEll := by
          refine sum_le_sum fun xEll _ ↦ ?_; rw [congrFun hq2_eq xEll]
          by_cases hqEll0 : qEll xEll = 0
          · simp [hqEll0]
          · have hqEll_pos : 0 < qEll xEll := lt_of_le_of_ne (hqEll_nn xEll) (Ne.symm hqEll0)
            have hcb := hcond_bound xEll hqEll_pos; rw [congrFun hq2_eq xEll] at hcb
            exact mul_le_mul_of_nonneg_left hcb hqEll_pos.le
      _ = ∑ xEll : Fin d → V, ∫ t in u..ℓ, ∑ x : Fin d → V, qJoint t x xEll * rateTerm t x xEll :=
          sum_congr rfl fun xEll _ ↦ by
            rw [← intervalIntegral.integral_const_mul]
            exact intervalIntegral.integral_congr fun t ht ↦
              hintegrand_eq xEll t (Set.uIcc_of_le huℓ ▸ ht)
      _ = ∫ t in u..ℓ, ∑ xEll : Fin d → V, ∑ x : Fin d → V, qJoint t x xEll * rateTerm t x xEll :=
          (intervalIntegral_sum univ _ u ℓ fun xEll _ ↦
            (intervalIntegrable_iff_integrableOn_Ioc_of_le huℓ).mpr (hint_inner xEll)).symm
      _ = ∫ t in u..ℓ, ∑ x : Fin d → V, ∑ xEll : Fin d → V, qJoint t x xEll * rateTerm t x xEll :=
          intervalIntegral.integral_congr fun _ _ ↦ sum_comm
  have hkl_marg_eq :
      discreteKLDiv (fun xEll ↦ ∑ x : Fin d → V, qJointU x xEll)
        (fun xEll ↦ ∑ x : Fin d → V, pJointU x xEll) = discreteKLDiv (q ℓ) (p ℓ) := by
    rw [hq2_eq, ← hqEll_eq_qℓ, ← hpEll_eq_pℓ, discreteKLDiv_eq_sum, discreteKLDiv_eq_sum]
    refine sum_congr rfl fun xEll _ ↦ ?_
    by_cases hqEll0 : qEll xEll = 0
    · simp [hqEll0]
    · have hp2_xEll : (∑ x : Fin d → V, pJointU x xEll) = pEll xEll := by
        dsimp only [pJointU]
        rw [← mul_sum, hpCond_sum1 xEll (lt_of_le_of_ne (hqEll_nn xEll) (Ne.symm hqEll0)), mul_one]
      rw [hp2_xEll]
  have hint_pyth :
      (∫ t in u..ℓ, ∑ x : Fin d → V, ∑ xEll : Fin d → V, qJoint t x xEll * rateTerm t x xEll) =
      approxErrStep qtok qJoint sTilde sHat u ℓ + discrErrStep qtok qJoint sTrue sTilde u ℓ := by
    rw [approxErrStep_def, discrErrStep_def, ← intervalIntegral.integral_add hIntApprox hIntDiscr]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    have ht_icc : t ∈ Set.Icc u ℓ := Set.uIcc_of_le huℓ ▸ ht
    exact err_decomp_rate_pythagorean (qtok t) (qJoint t) (sTrue t) (sTildeP t) (sHatP t)
      (hsTrue_pos t ht_icc) (hsTildeP t ht_icc) (hsHatP t ht_icc) (hcond t ht_icc)
  have hdpi' : discreteKLDiv (q u) (p u) ≤
      discreteKLDiv (fun xy : (Fin d → V) × (Fin d → V) ↦ qJointU xy.1 xy.2)
        (fun xy : (Fin d → V) × (Fin d → V) ↦ pJointU xy.1 xy.2) := hdpi
  linarith [hdpi', hchain, hkl_marg_eq, hsum_cond, hint_pyth]

/-- **Multi-step KL error decomposition (`\label{thm:main-err-decomp}`, `results.tex`, lines 38–54,
and `appendix/proofs_main.tex`, lines 173–178)**:
telescoping the one-step bound across $N$ discretization intervals
$0 = t_0 \le t_1 \le \dots \le t_N \le T$ (with forward times $u_k = T - t_{k+1}$ and
$\ell_k = T - t_k$) yields
$$\mathrm{KL}(q_{T - t_N} \| p_{T - t_N}) \le \mathrm{KL}(q_T \| p_T) +
  \sum_{k=0}^{N-1} \varepsilon_{\mathrm{approx}}(T - t_{k+1}, T - t_k) +
  \sum_{k=0}^{N-1} \varepsilon_{\mathrm{discr}}(T - t_{k+1}, T - t_k).$$ -/
theorem thm_main_err_decomp_multiStep [Fintype V] [DecidableEq V]
    (qtok : ℝ → Matrix V V ℝ)
    (q : ℝ → (Fin d → V) → ℝ)
    (p : ℝ → (Fin d → V) → ℝ)
    (qJoint : ℕ → ℝ → (Fin d → V) → (Fin d → V) → ℝ)
    (sTrue : ℝ → (Fin d → V) → (Fin d → V) → ℝ)
    (sTildeP sHatP : ℕ → ℝ → (Fin d → V) → Fin d → V → ℝ)
    (T : ℝ) (t : ℕ → ℝ) (ht0 : t 0 = 0)
    (hstep_decomp : ∀ k : ℕ,
      let u := T - t (k + 1)
      let ℓ := T - t k
      let sTilde := fun r xEll ↦ estScore (fun i _ ↦ sTildeP k r xEll i)
      let sHat := fun r xEll ↦ estScore (fun i _ ↦ sHatP k r xEll i)
      discreteKLDiv (q u) (p u) ≤
        discreteKLDiv (q ℓ) (p ℓ) +
          approxErrStep qtok (qJoint k) sTilde sHat u ℓ +
          discrErrStep qtok (qJoint k) sTrue sTilde u ℓ)
    (N : ℕ) :
    discreteKLDiv (q (T - t N)) (p (T - t N)) ≤
      discreteKLDiv (q T) (p T) +
        (∑ k ∈ range N,
          approxErrStep qtok (qJoint k)
            (fun r xEll ↦ estScore (fun i _ ↦ sTildeP k r xEll i))
            (fun r xEll ↦ estScore (fun i _ ↦ sHatP k r xEll i))
            (T - t (k + 1)) (T - t k)) +
        (∑ k ∈ range N,
          discrErrStep qtok (qJoint k) sTrue
            (fun r xEll ↦ estScore (fun i _ ↦ sTildeP k r xEll i))
            (T - t (k + 1)) (T - t k)) := by
  induction N with
  | zero =>
    simp [ht0]
  | succ N ih =>
    rw [sum_range_succ, sum_range_succ]
    have hstep := hstep_decomp N
    dsimp only at hstep
    linarith

end KLDissipationAndProp2

end Papers.arxiv_2608_23554
