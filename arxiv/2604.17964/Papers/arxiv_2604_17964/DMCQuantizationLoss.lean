module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesc Molina, Albert Guillen i Fabregas,
   "Mismatch Capacity under Stochastic Decoding", arXiv:2604.17964 (v1),
   https://arxiv.org/abs/2604.17964. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_17964.DMCTypeQuantization

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Quantitative LM-Rate Quantization Error and Sublogarithmic Growth Helpers

Formalizes the explicit quantitative upper bound on `lmRate W q k P s a_fn - lmRate W q k ν s a_fn`
under multiplicative dominance and `L¹` proximity (`lmRate_quantization_sub_le`), along with
sublogarithmic growth bounds `C^{k_n} ≤ n^{1/4}` for `k_n = o(\log n)`, supporting Section 4.C
Observation 1 of Molina and Guillén i Fàbregas, *Mismatch Capacity under Stochastic Decoding*
(`arXiv:2604.17964v1`).

## Main declarations

- `Papers.arxiv_2604_17964.lmRate_quantization_sub_le`.
- `Papers.arxiv_2604_17964.log_nat_le_eight_rpow_one_eighth`,
  `Papers.arxiv_2604_17964.eventually_pow_le_rpow_one_fourth`.

## Source correspondence

In `TIT_vsub.tex`:
- Section 4.C Observation 1 (`k_n = o(\log n)` constant-composition scaling, line 673):
  quantitative quantization stability `lmRate_quantization_sub_le` and growth bounds.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_17964

open scoped BigOperators ENNReal NNReal Topology
open Filter InformationTheory MeasureTheory ProbabilityTheory Set

/-! ### Quantitative `lmRate` continuity under dominated `L¹` quantization -/

section QuantizationLoss

variable {X Y : Type*}

/-- Quantitative continuity bound for `lmRate W q k · s a_fn`: whenever `ν_pmf` is dominated by
`C_dom * P` (`1 ≤ C_dom`) and `‖ν_pmf - P‖₁ ≤ ε₁`, `lmRate P - lmRate ν_pmf` is bounded in terms
of `ε₁`, `δ ∈ (0, exp(-1)]`, `(Fintype.card Y) ^ k`, `log C_dom`, and the metric envelope. -/
theorem lmRate_quantization_sub_le [Fintype X] [Fintype Y] {m_q M_q C_a : ℝ}
    (hmq0 : 0 < m_q) (hmq1 : m_q ≤ 1) (hMq : 1 ≤ M_q) (hCa : 0 ≤ C_a)
    (W : DiscreteChannel X Y) (q : StochasticMetric X Y)
    (hqM : ∀ x y, (q x y : ℝ) ≤ M_q) (hqm : ∀ x y, W x y ≠ 0 → m_q ≤ (q x y : ℝ))
    {k : ℕ} (hk : 1 ≤ k) (P ν_pmf : PMF (Fin k → X))
    {s : ℝ} (hs : s ∈ Set.Ioc (0 : ℝ) 1) (a_fn : (Fin k → X) → ℝ)
    (ha_fn : ∀ x, |a_fn x| ≤ C_a * (k : ℝ))
    {C_dom ε₁ δ : ℝ} (hC_dom : 1 ≤ C_dom) (hδ0 : 0 < δ) (hδ1 : δ ≤ Real.exp (-1))
    (hdom : ∀ a, (ν_pmf a).toReal ≤ C_dom * (P a).toReal)
    (hl1 : (∑ a : Fin k → X, |(ν_pmf a).toReal - (P a).toReal|) ≤ ε₁) :
    lmRate W q k P s a_fn - lmRate W q k ν_pmf s a_fn ≤
      ε₁ * (2 * (Real.log M_q - Real.log m_q + 2 * C_a) + (-Real.log δ)) +
        (Fintype.card Y : ℝ) ^ k *
          (Real.negMulLog δ + δ * (-Real.log m_q + C_a)) +
        Real.log C_dom := by
  let L_hi : ℝ := Real.log M_q + C_a
  let L_lo : ℝ := -Real.log m_q + C_a
  have hL_hi0 : 0 ≤ L_hi := add_nonneg (Real.log_nonneg hMq) hCa
  have hL_lo0 : 0 ≤ L_lo := add_nonneg (neg_nonneg.mpr (Real.log_nonpos hmq0.le hmq1)) hCa
  have hL_sum : L_lo + L_hi = Real.log M_q - Real.log m_q + 2 * C_a := by
    dsimp only [L_lo, L_hi]; ring
  let w : (Fin k → X) → (Fin k → Y) → ℝ := fun a b ↦
    (prodMetric k q a b : ℝ) ^ s * Real.exp (a_fn a)
  have hw_nn : ∀ a b, 0 ≤ w a b := fun a b ↦
    mul_nonneg (Real.rpow_nonneg (NNReal.coe_nonneg _) s) (Real.exp_pos _).le
  let g : (Fin k → X) → ℝ := fun a ↦
    ∑ b : Fin k → Y, (dmcExtend k W a b).toReal *
      if dmcExtend k W a b = 0 then 0 else Real.log (w a b)
  have hg_bd : ∀ a : Fin k → X, |g a| ≤ (k : ℝ) * (L_lo + L_hi) := fun a ↦ by
    have hpt : ∀ b : Fin k → Y,
        |(dmcExtend k W a b).toReal * if dmcExtend k W a b = 0 then 0 else Real.log (w a b)| ≤
          (dmcExtend k W a b).toReal * ((k : ℝ) * (L_lo + L_hi)) := fun b ↦ by
      by_cases hw : dmcExtend k W a b = 0
      · simp only [hw, ↓reduceIte, mul_zero, abs_zero]
        exact mul_nonneg ENNReal.toReal_nonneg
          (mul_nonneg (Nat.cast_nonneg _) (add_nonneg hL_lo0 hL_hi0))
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hw, abs_mul,
          abs_of_nonneg ENNReal.toReal_nonneg]
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        have hlo : -(k * L_lo) ≤ Real.log (w a b) := by
          have h1 := le_w_of_envelope hmq0 hmq1 W q hqm k hs a_fn ha_fn hw
          have hpos : 0 < m_q ^ k * Real.exp (-(C_a * (k : ℝ))) :=
            mul_pos (pow_pos hmq0 k) (Real.exp_pos _)
          have hlog := Real.log_le_log hpos h1
          have hlhs : Real.log (m_q ^ k * Real.exp (-(C_a * (k : ℝ)))) = -((k : ℝ) * L_lo) := by
            rw [Real.log_mul (pow_pos hmq0 k).ne' (Real.exp_pos _).ne', Real.log_pow, Real.log_exp]
            dsimp only [L_lo]; ring
          linarith
        have hhi : Real.log (w a b) ≤ k * L_hi := by
          have h1 := w_le_of_envelope hMq q hqM k hs a_fn ha_fn a b
          have hw_pos : 0 < w a b :=
            lt_of_lt_of_le (mul_pos (pow_pos hmq0 k) (Real.exp_pos _))
              (le_w_of_envelope hmq0 hmq1 W q hqm k hs a_fn ha_fn hw)
          have hlog := Real.log_le_log hw_pos h1
          have hrhs : Real.log (M_q ^ k * Real.exp (C_a * (k : ℝ))) = (k : ℝ) * L_hi := by
            rw [Real.log_mul (pow_pos (zero_lt_one.trans_le hMq) k).ne' (Real.exp_pos _).ne',
              Real.log_pow, Real.log_exp]
            dsimp only [L_hi]; ring
          linarith
        rw [abs_le]
        exact ⟨by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hL_hi0],
          by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hL_lo0]⟩
    calc |g a|
        ≤ ∑ b : Fin k → Y, |(dmcExtend k W a b).toReal *
            if dmcExtend k W a b = 0 then 0 else Real.log (w a b)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ b : Fin k → Y, (dmcExtend k W a b).toReal * ((k : ℝ) * (L_lo + L_hi)) :=
          Finset.sum_le_sum fun b _ ↦ hpt b
      _ = (k : ℝ) * (L_lo + L_hi) := by
          rw [← Finset.sum_mul, (dmcExtend k W a).sum_toReal_eq_one, one_mul]
  have hS1 : (∑ a : Fin k → X, (P a).toReal * g a) -
        (∑ a : Fin k → X, (ν_pmf a).toReal * g a) ≤
      (k : ℝ) * ((L_lo + L_hi) * ε₁) := by
    calc (∑ a : Fin k → X, (P a).toReal * g a) - (∑ a : Fin k → X, (ν_pmf a).toReal * g a)
        = ∑ a : Fin k → X, ((P a).toReal - (ν_pmf a).toReal) * g a := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun a _ ↦ by ring
      _ ≤ ∑ a : Fin k → X, |((P a).toReal - (ν_pmf a).toReal) * g a| :=
          Finset.sum_le_sum fun a _ ↦ le_abs_self _
      _ ≤ ∑ a : Fin k → X, |(ν_pmf a).toReal - (P a).toReal| * ((k : ℝ) * (L_lo + L_hi)) :=
          Finset.sum_le_sum fun a _ ↦ by
            rw [abs_mul, abs_sub_comm]
            exact mul_le_mul_of_nonneg_left (hg_bd a) (abs_nonneg _)
      _ = (∑ a : Fin k → X, |(ν_pmf a).toReal - (P a).toReal|) * ((k : ℝ) * (L_lo + L_hi)) := by
          rw [← Finset.sum_mul]
      _ ≤ ε₁ * ((k : ℝ) * (L_lo + L_hi)) :=
          mul_le_mul_of_nonneg_right hl1 (mul_nonneg (Nat.cast_nonneg _) (add_nonneg hL_lo0 hL_hi0))
      _ = (k : ℝ) * ((L_lo + L_hi) * ε₁) := by ring
  let PY : (Fin k → Y) → ℝ := fun b ↦ ∑ a : Fin k → X, (P a).toReal * (dmcExtend k W a b).toReal
  let νY : (Fin k → Y) → ℝ :=
    fun b ↦ ∑ a : Fin k → X, (ν_pmf a).toReal * (dmcExtend k W a b).toReal
  let DP : (Fin k → Y) → ℝ := fun b ↦ ∑ a' : Fin k → X, (P a').toReal * w a' b
  let Dν : (Fin k → Y) → ℝ := fun b ↦ ∑ a' : Fin k → X, (ν_pmf a').toReal * w a' b
  have hPY_nn : ∀ b, 0 ≤ PY b := fun b ↦
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hνY_nn : ∀ b, 0 ≤ νY b := fun b ↦
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hPY_le1 : ∀ b, PY b ≤ 1 := fun b ↦ by
    calc PY b = (channelOutputPMF P (dmcExtend k W) b).toReal :=
          (toReal_channelOutputPMF_apply P (dmcExtend k W) b).symm
      _ ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one
          (by simpa using (channelOutputPMF P (dmcExtend k W)).coe_le_one b)
  have hνY_sum : ∑ b : Fin k → Y, νY b = 1 := by
    simp only [νY]
    rw [Finset.sum_comm]
    calc ∑ a : Fin k → X, ∑ b : Fin k → Y, (ν_pmf a).toReal * (dmcExtend k W a b).toReal
        = ∑ a : Fin k → X, (ν_pmf a).toReal :=
          Finset.sum_congr rfl fun a _ ↦ by
            rw [← Finset.mul_sum, (dmcExtend k W a).sum_toReal_eq_one, mul_one]
      _ = 1 := ν_pmf.sum_toReal_eq_one
  have hY_l1 : ∑ b : Fin k → Y, |PY b - νY b| ≤ ε₁ := by
    have hpt : ∀ b : Fin k → Y, |PY b - νY b| ≤
        ∑ a : Fin k → X, |(ν_pmf a).toReal - (P a).toReal| * (dmcExtend k W a b).toReal :=
      fun b ↦ by
        calc |PY b - νY b|
            = |∑ a : Fin k → X, ((P a).toReal - (ν_pmf a).toReal) *
                (dmcExtend k W a b).toReal| := by
              congr 1; simp only [PY, νY, ← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun a _ ↦ by ring
          _ ≤ ∑ a : Fin k → X, |((P a).toReal - (ν_pmf a).toReal) *
                (dmcExtend k W a b).toReal| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ a : Fin k → X, |(ν_pmf a).toReal - (P a).toReal| *
                (dmcExtend k W a b).toReal := Finset.sum_congr rfl fun a _ ↦ by
              rw [abs_mul, abs_sub_comm, abs_of_nonneg ENNReal.toReal_nonneg]
    calc ∑ b : Fin k → Y, |PY b - νY b|
        ≤ ∑ b : Fin k → Y, ∑ a : Fin k → X,
            |(ν_pmf a).toReal - (P a).toReal| * (dmcExtend k W a b).toReal :=
          Finset.sum_le_sum fun b _ ↦ hpt b
      _ = ∑ a : Fin k → X, ∑ b : Fin k → Y,
            |(ν_pmf a).toReal - (P a).toReal| * (dmcExtend k W a b).toReal := Finset.sum_comm
      _ = ∑ a : Fin k → X, |(ν_pmf a).toReal - (P a).toReal| :=
          Finset.sum_congr rfl fun a _ ↦ by
            rw [← Finset.mul_sum, (dmcExtend k W a).sum_toReal_eq_one, mul_one]
      _ ≤ ε₁ := hl1
  have hDP_hi : ∀ b, DP b ≤ M_q ^ k * Real.exp (C_a * (k : ℝ)) := fun b ↦
    calc DP b
        ≤ ∑ a' : Fin k → X, (P a').toReal * (M_q ^ k * Real.exp (C_a * (k : ℝ))) :=
          Finset.sum_le_sum fun a' _ ↦ mul_le_mul_of_nonneg_left
            (w_le_of_envelope hMq q hqM k hs a_fn ha_fn a' b) ENNReal.toReal_nonneg
      _ = M_q ^ k * Real.exp (C_a * (k : ℝ)) := by
          rw [← Finset.sum_mul, P.sum_toReal_eq_one, one_mul]
  have hDP_lo : ∀ b, PY b * (m_q ^ k * Real.exp (-(C_a * (k : ℝ)))) ≤ DP b := fun b ↦ by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun a' _ ↦ ?_
    by_cases hwb : dmcExtend k W a' b = 0
    · simp only [hwb, ENNReal.toReal_zero, mul_zero, zero_mul]
      exact mul_nonneg ENNReal.toReal_nonneg (hw_nn a' b)
    · have hw1 : (dmcExtend k W a' b).toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one
        (by simpa using (dmcExtend k W a').coe_le_one b)
      calc (P a').toReal * (dmcExtend k W a' b).toReal * (m_q ^ k * Real.exp (-(C_a * (k : ℝ))))
          ≤ (P a').toReal * 1 * (m_q ^ k * Real.exp (-(C_a * (k : ℝ)))) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hw1 ENNReal.toReal_nonneg) (by positivity)
        _ = (P a').toReal * (m_q ^ k * Real.exp (-(C_a * (k : ℝ)))) := by ring
        _ ≤ (P a').toReal * w a' b := mul_le_mul_of_nonneg_left
            (le_w_of_envelope hmq0 hmq1 W q hqm k hs a_fn ha_fn hwb) ENNReal.toReal_nonneg
  have hDν_le : ∀ b, Dν b ≤ C_dom * DP b := fun b ↦ by
    calc Dν b
        ≤ ∑ a' : Fin k → X, (C_dom * (P a').toReal) * w a' b :=
          Finset.sum_le_sum fun a' _ ↦ mul_le_mul_of_nonneg_right (hdom a') (hw_nn a' b)
      _ = C_dom * DP b := by simp only [DP, Finset.mul_sum, mul_assoc]
  have hδ_le1 : δ ≤ 1 := hδ1.trans (Real.exp_le_one_iff.mpr (by norm_num))
  have hneglogδ_nn : 0 ≤ -Real.log δ := neg_nonneg.mpr (Real.log_nonpos hδ0.le hδ_le1)
  have hnmlδ_nn : 0 ≤ Real.negMulLog δ := Real.negMulLog_nonneg hδ0.le hδ_le1
  have hlog_Cdom_nn : 0 ≤ Real.log C_dom := Real.log_nonneg hC_dom
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hcoeff_nn : 0 ≤ (k : ℝ) * L_hi + (-Real.log δ + (k : ℝ) * L_lo) :=
    add_nonneg (mul_nonneg hk_pos.le hL_hi0)
      (add_nonneg hneglogδ_nn (mul_nonneg hk_pos.le hL_lo0))
  have hS2_pt : ∀ b : Fin k → Y,
      (if PY b = 0 then 0 else PY b * (-Real.log (DP b))) -
        (if νY b = 0 then 0 else νY b * (-Real.log (Dν b))) ≤
      |PY b - νY b| * ((k : ℝ) * L_hi + (-Real.log δ + (k : ℝ) * L_lo)) +
        (Real.negMulLog δ + δ * ((k : ℝ) * L_lo)) + νY b * Real.log C_dom := fun b ↦ by
    by_cases hpy0 : PY b = 0
    · have hν_le0 : νY b ≤ C_dom * PY b :=
        calc νY b
            ≤ ∑ a : Fin k → X, (C_dom * (P a).toReal) * (dmcExtend k W a b).toReal :=
              Finset.sum_le_sum fun a _ ↦
                mul_le_mul_of_nonneg_right (hdom a) ENNReal.toReal_nonneg
          _ = C_dom * PY b := by simp only [PY, Finset.mul_sum, mul_assoc]
      have hν0 : νY b = 0 := le_antisymm (hν_le0.trans (by simp [hpy0])) (hνY_nn b)
      simp only [hpy0, hν0, ↓reduceIte, sub_self, zero_mul, add_zero]
      positivity
    · have hpy_pos : 0 < PY b := lt_of_le_of_ne (hPY_nn b) (Ne.symm hpy0)
      have hDP_pos : 0 < DP b :=
        lt_of_lt_of_le (mul_pos hpy_pos (mul_pos (pow_pos hmq0 k) (Real.exp_pos _))) (hDP_lo b)
      have hneg_log_DP_ge : -(k : ℝ) * L_hi ≤ -Real.log (DP b) := by
        have hpos_hi : 0 < M_q ^ k * Real.exp (C_a * (k : ℝ)) :=
          mul_pos (pow_pos (zero_lt_one.trans_le hMq) k) (Real.exp_pos _)
        have hlog := Real.log_le_log hDP_pos (hDP_hi b)
        have hrhs : Real.log (M_q ^ k * Real.exp (C_a * (k : ℝ))) = (k : ℝ) * L_hi := by
          rw [Real.log_mul (pow_pos (zero_lt_one.trans_le hMq) k).ne' (Real.exp_pos _).ne',
            Real.log_pow, Real.log_exp]
          dsimp only [L_hi]; ring
        linarith
      have hneg_log_DP_le : -Real.log (DP b) ≤ -Real.log (PY b) + (k : ℝ) * L_lo := by
        have hpos_lo : 0 < PY b * (m_q ^ k * Real.exp (-(C_a * (k : ℝ)))) :=
          mul_pos hpy_pos (mul_pos (pow_pos hmq0 k) (Real.exp_pos _))
        have hlog := Real.log_le_log hpos_lo (hDP_lo b)
        have hlhs : Real.log (PY b * (m_q ^ k * Real.exp (-(C_a * (k : ℝ))))) =
            Real.log (PY b) - (k : ℝ) * L_lo := by
          rw [Real.log_mul hpy_pos.ne' (mul_pos (pow_pos hmq0 k) (Real.exp_pos _)).ne',
            Real.log_mul (pow_pos hmq0 k).ne' (Real.exp_pos _).ne', Real.log_pow, Real.log_exp]
          dsimp only [L_lo]; ring
        linarith
      have hdiff_bd : ∀ {u : ℝ}, 0 ≤ u → u ≤ PY b →
          (PY b - u) * (-Real.log (DP b)) ≤
            |PY b - u| * ((k : ℝ) * L_hi + (-Real.log δ + (k : ℝ) * L_lo)) +
              (Real.negMulLog δ + δ * ((k : ℝ) * L_lo)) := fun {u} hu hup ↦ by
        by_cases hδ_lt : δ < PY b
        · have hlog_PY : -Real.log (PY b) ≤ -Real.log δ :=
            neg_le_neg (Real.log_le_log hδ0 hδ_lt.le)
          have h1 : -Real.log (DP b) ≤ (k : ℝ) * L_hi + (-Real.log δ + (k : ℝ) * L_lo) := by
            linarith [mul_nonneg hk_pos.le hL_hi0]
          have hmul := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hup)
          conv_rhs at hmul => rw [← abs_of_nonneg (sub_nonneg.mpr hup)]
          linarith [add_nonneg hnmlδ_nn (mul_nonneg hδ0.le (mul_nonneg hk_pos.le hL_lo0))]
        · have hPY_leδ : PY b ≤ δ := le_of_not_gt hδ_lt
          have hrhs_nn : 0 ≤ -Real.log (PY b) + (k : ℝ) * L_lo :=
            add_nonneg (neg_nonneg.mpr (Real.log_nonpos hpy_pos.le (hPY_le1 b)))
              (mul_nonneg hk_pos.le hL_lo0)
          have h1 : (PY b - u) * (-Real.log (DP b)) ≤
              (PY b - u) * (-Real.log (PY b) + (k : ℝ) * L_lo) :=
            mul_le_mul_of_nonneg_left hneg_log_DP_le (sub_nonneg.mpr hup)
          have h2 : (PY b - u) * (-Real.log (PY b) + (k : ℝ) * L_lo) ≤
              PY b * (-Real.log (PY b) + (k : ℝ) * L_lo) :=
            mul_le_mul_of_nonneg_right (by linarith) hrhs_nn
          have h3 : PY b * (-Real.log (PY b) + (k : ℝ) * L_lo) =
              Real.negMulLog (PY b) + PY b * ((k : ℝ) * L_lo) := by
            rw [Real.negMulLog_def]; ring
          have h4 : Real.negMulLog (PY b) ≤ Real.negMulLog δ :=
            negMulLog_le_of_le_exp_neg_one hpy_pos.le hPY_leδ hδ1
          have h5 : PY b * ((k : ℝ) * L_lo) ≤ δ * ((k : ℝ) * L_lo) :=
            mul_le_mul_of_nonneg_right hPY_leδ (mul_nonneg hk_pos.le hL_lo0)
          linarith [mul_nonneg (abs_nonneg (PY b - u)) hcoeff_nn]
      by_cases hν0 : νY b = 0
      · simp only [hpy0, hν0, ↓reduceIte, sub_zero, zero_mul, add_zero]
        simpa [hν0] using hdiff_bd le_rfl hpy_pos.le
      · have hν_pos : 0 < νY b := lt_of_le_of_ne (hνY_nn b) (Ne.symm hν0)
        have hDν_pos : 0 < Dν b := by
          have hex : ∃ a : Fin k → X, 0 < (ν_pmf a).toReal * (dmcExtend k W a b).toReal := by
            by_contra hnot
            push Not at hnot
            have hsum0 : νY b ≤ 0 := Finset.sum_nonpos fun a _ ↦ hnot a
            linarith
          obtain ⟨a, ha⟩ := hex
          have ha1 : 0 < (ν_pmf a).toReal :=
            lt_of_not_ge fun h ↦ by
              have h0 : (ν_pmf a).toReal = 0 := le_antisymm h ENNReal.toReal_nonneg
              simp [h0] at ha
          have ha2 : dmcExtend k W a b ≠ 0 := fun h0 ↦ by
            simp only [h0, ENNReal.toReal_zero, mul_zero, lt_self_iff_false] at ha
          have hw_pos : 0 < w a b :=
            lt_of_lt_of_le (mul_pos (pow_pos hmq0 k) (Real.exp_pos _))
              (le_w_of_envelope hmq0 hmq1 W q hqm k hs a_fn ha_fn ha2)
          exact lt_of_lt_of_le (mul_pos ha1 hw_pos)
            (Finset.single_le_sum (f := fun a' ↦ (ν_pmf a').toReal * w a' b)
              (fun a' _ ↦ mul_nonneg ENNReal.toReal_nonneg (hw_nn a' b)) (Finset.mem_univ a))
        have hneg_log_Dν : -Real.log (DP b) - Real.log C_dom ≤ -Real.log (Dν b) := by
          have hlog := Real.log_le_log hDν_pos (hDν_le b)
          rw [Real.log_mul (zero_lt_one.trans_le hC_dom).ne' hDP_pos.ne'] at hlog
          linarith
        have hstep : PY b * (-Real.log (DP b)) - νY b * (-Real.log (Dν b)) ≤
            (PY b - νY b) * (-Real.log (DP b)) + νY b * Real.log C_dom := by
          have hmul := mul_le_mul_of_nonneg_left hneg_log_Dν hν_pos.le
          linarith
        simp only [hpy0, hν0, ↓reduceIte]
        by_cases hpu : PY b ≤ νY b
        · have hmul1 : (PY b - νY b) * (-Real.log (DP b)) ≤ (νY b - PY b) * ((k : ℝ) * L_hi) := by
            have hmul := mul_le_mul_of_nonpos_left hneg_log_DP_ge (sub_nonpos.mpr hpu)
            linarith
          have habs : νY b - PY b = |PY b - νY b| := by
            rw [abs_of_nonpos (sub_nonpos.mpr hpu), neg_sub]
          rw [habs] at hmul1
          have hmul2 : |PY b - νY b| * ((k : ℝ) * L_hi) ≤
              |PY b - νY b| * ((k : ℝ) * L_hi + (-Real.log δ + (k : ℝ) * L_lo)) :=
            mul_le_mul_of_nonneg_left
              (by linarith [add_nonneg hneglogδ_nn (mul_nonneg hk_pos.le hL_lo0)])
              (abs_nonneg _)
          linarith [add_nonneg hnmlδ_nn (mul_nonneg hδ0.le (mul_nonneg hk_pos.le hL_lo0))]
        · linarith [hdiff_bd hν_pos.le (lt_of_not_ge hpu).le]
  have hS2 : (∑ b : Fin k → Y, if PY b = 0 then 0 else PY b * (-Real.log (DP b))) -
        (∑ b : Fin k → Y, if νY b = 0 then 0 else νY b * (-Real.log (Dν b))) ≤
      ε₁ * ((k : ℝ) * L_hi + (-Real.log δ + (k : ℝ) * L_lo)) +
        (Fintype.card Y : ℝ) ^ k * (Real.negMulLog δ + δ * ((k : ℝ) * L_lo)) +
        Real.log C_dom := by
    calc (∑ b : Fin k → Y, if PY b = 0 then 0 else PY b * (-Real.log (DP b))) -
          (∑ b : Fin k → Y, if νY b = 0 then 0 else νY b * (-Real.log (Dν b)))
        = ∑ b : Fin k → Y, ((if PY b = 0 then 0 else PY b * (-Real.log (DP b))) -
            (if νY b = 0 then 0 else νY b * (-Real.log (Dν b)))) :=
          (Finset.sum_sub_distrib _ _).symm
      _ ≤ ∑ b : Fin k → Y, (|PY b - νY b| * ((k : ℝ) * L_hi + (-Real.log δ + (k : ℝ) * L_lo)) +
            (Real.negMulLog δ + δ * ((k : ℝ) * L_lo)) + νY b * Real.log C_dom) :=
          Finset.sum_le_sum fun b _ ↦ hS2_pt b
      _ = (∑ b : Fin k → Y, |PY b - νY b|) * ((k : ℝ) * L_hi + (-Real.log δ + (k : ℝ) * L_lo)) +
            (Fintype.card (Fin k → Y) : ℝ) * (Real.negMulLog δ + δ * ((k : ℝ) * L_lo)) +
            (∑ b : Fin k → Y, νY b) * Real.log C_dom := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const,
            Finset.card_univ, nsmul_eq_mul, ← Finset.sum_mul]
      _ ≤ ε₁ * ((k : ℝ) * L_hi + (-Real.log δ + (k : ℝ) * L_lo)) +
            (Fintype.card Y : ℝ) ^ k * (Real.negMulLog δ + δ * ((k : ℝ) * L_lo)) +
            Real.log C_dom := by
          rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, hνY_sum, one_mul]
          exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right hY_l1 hcoeff_nn) le_rfl) le_rfl
  have hsplitP := lmRate_split_eq hmq0 W q hqm hk P hs a_fn
  have hsplitν := lmRate_split_eq hmq0 W q hqm hk ν_pmf hs a_fn
  have hmul_sub : (k : ℝ) * (lmRate W q k P s a_fn - lmRate W q k ν_pmf s a_fn) ≤
      ε₁ * ((k : ℝ) * (2 * (L_lo + L_hi)) + (-Real.log δ)) +
        (Fintype.card Y : ℝ) ^ k * (Real.negMulLog δ + δ * ((k : ℝ) * L_lo)) +
        Real.log C_dom := by
    have heq : (k : ℝ) * (lmRate W q k P s a_fn - lmRate W q k ν_pmf s a_fn) =
        ((∑ a : Fin k → X, (P a).toReal * g a) - (∑ a : Fin k → X, (ν_pmf a).toReal * g a)) +
          ((∑ b : Fin k → Y, if PY b = 0 then 0 else PY b * (-Real.log (DP b))) -
            (∑ b : Fin k → Y, if νY b = 0 then 0 else νY b * (-Real.log (Dν b)))) := by
      rw [mul_sub, hsplitP, hsplitν]; ring
    rw [heq]
    linarith [hS1, hS2]
  have h1_le_k : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_inv_le : (k : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1_le_k
  have hε₁_nn : 0 ≤ ε₁ :=
    le_trans (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hl1
  calc lmRate W q k P s a_fn - lmRate W q k ν_pmf s a_fn
      = (k : ℝ)⁻¹ * ((k : ℝ) * (lmRate W q k P s a_fn - lmRate W q k ν_pmf s a_fn)) := by
        field_simp [hk_pos.ne']
    _ ≤ (k : ℝ)⁻¹ * (ε₁ * ((k : ℝ) * (2 * (L_lo + L_hi)) + (-Real.log δ)) +
          (Fintype.card Y : ℝ) ^ k * (Real.negMulLog δ + δ * ((k : ℝ) * L_lo)) +
          Real.log C_dom) := mul_le_mul_of_nonneg_left hmul_sub (inv_nonneg.mpr hk_pos.le)
    _ = ε₁ * (2 * (L_lo + L_hi) + (k : ℝ)⁻¹ * (-Real.log δ)) +
          (Fintype.card Y : ℝ) ^ k * ((k : ℝ)⁻¹ * Real.negMulLog δ + δ * L_lo) +
          (k : ℝ)⁻¹ * Real.log C_dom := by
        field_simp [hk_pos.ne']
    _ ≤ ε₁ * (2 * (L_lo + L_hi) + (-Real.log δ)) +
          (Fintype.card Y : ℝ) ^ k * (Real.negMulLog δ + δ * L_lo) +
          Real.log C_dom := by
        have h1 : (k : ℝ)⁻¹ * (-Real.log δ) ≤ -Real.log δ := by
          simpa using mul_le_mul_of_nonneg_right hk_inv_le hneglogδ_nn
        have h2 : (k : ℝ)⁻¹ * Real.negMulLog δ ≤ Real.negMulLog δ := by
          simpa using mul_le_mul_of_nonneg_right hk_inv_le hnmlδ_nn
        have h3 : (k : ℝ)⁻¹ * Real.log C_dom ≤ Real.log C_dom := by
          simpa using mul_le_mul_of_nonneg_right hk_inv_le hlog_Cdom_nn
        gcongr
    _ = ε₁ * (2 * (Real.log M_q - Real.log m_q + 2 * C_a) + (-Real.log δ)) +
          (Fintype.card Y : ℝ) ^ k *
            (Real.negMulLog δ + δ * (-Real.log m_q + C_a)) +
          Real.log C_dom := by
        rw [hL_sum]

end QuantizationLoss

/-! ### Sublogarithmic growth bounds -/

section GrowthBounds

/-- Elementary bound `log n ≤ 8 n^{1/8}` for `1 ≤ n`. -/
theorem log_nat_le_eight_rpow_one_eighth {n : ℕ} (hn : 1 ≤ n) :
    Real.log (n : ℝ) ≤ 8 * (n : ℝ) ^ (1 / 8 : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hpow_pos : 0 < (n : ℝ) ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hn_pos _
  have h1 := Real.log_le_sub_one_of_pos hpow_pos
  rw [Real.log_rpow hn_pos] at h1
  linarith

/-- If `k n = o(log n)` and `1 ≤ C`, then eventually `(C : ℝ) ^ (k n) ≤ (n : ℝ) ^ (1/4)`. -/
theorem eventually_pow_le_rpow_one_fourth (C : ℕ) (hC : 1 ≤ C) (k : ℕ → ℕ)
    (hk_o : Tendsto (fun n : ℕ ↦ (k n : ℝ) / Real.log (n : ℝ)) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, (C : ℝ) ^ (k n) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
  have hC1 : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have hlogC : 0 ≤ Real.log (C : ℝ) := Real.log_nonneg hC1
  set ε : ℝ := (4 * (Real.log (C : ℝ) + 1))⁻¹
  have hε : 0 < ε := by positivity
  have hev_rat : ∀ᶠ n : ℕ in atTop, (k n : ℝ) / Real.log (n : ℝ) ≤ ε :=
    hk_o.eventually (Iic_mem_nhds hε)
  refine ((eventually_ge_atTop 2).and hev_rat).mono fun n ⟨hn2, hrat⟩ ↦ ?_
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
  have hk_le : (k n : ℝ) ≤ ε * Real.log (n : ℝ) := (div_le_iff₀ hlogn).mp hrat
  have hmul : (k n : ℝ) * Real.log (C : ℝ) ≤ (1 / 4 : ℝ) * Real.log (n : ℝ) :=
    calc (k n : ℝ) * Real.log (C : ℝ)
        ≤ (k n : ℝ) * (Real.log (C : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      _ ≤ (ε * Real.log (n : ℝ)) * (Real.log (C : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right hk_le (by linarith)
      _ = (1 / 4 : ℝ) * Real.log (n : ℝ) := by
          dsimp only [ε]; have hne : Real.log (C : ℝ) + 1 ≠ 0 := by linarith
          field_simp [hne]
  calc (C : ℝ) ^ (k n)
      = Real.exp ((k n : ℝ) * Real.log (C : ℝ)) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity), mul_comm]
    _ ≤ Real.exp ((1 / 4 : ℝ) * Real.log (n : ℝ)) := Real.exp_le_exp.mpr hmul
    _ = (n : ℝ) ^ (1 / 4 : ℝ) := by rw [Real.rpow_def_of_pos hn_pos, mul_comm]

end GrowthBounds

end Papers.arxiv_2604_17964
