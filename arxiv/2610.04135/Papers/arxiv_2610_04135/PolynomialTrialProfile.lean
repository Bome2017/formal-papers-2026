module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: JungHo Lee, Edward H. Kennedy, "Minimax
   Rates for Learning Smooth Populations of Parameters", arXiv:2610.04135,
   https://arxiv.org/abs/2610.04135. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_04135.HeterogeneousEstimator

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Polynomially Decreasing Trial Parameters (Corollary 5)

Formalizes Corollary 5 of `arXiv:2610.04135`
(`main.tex`), establishing the minimax rate
$\mathcal{R}_{n, \mathbf{t}} \asymp n^{-s / (2s + 2\beta + 1)}$ when the sorted trial counts
decay polynomially as $t_{[i]} \asymp (n / i)^{1 / \beta}$ ($\beta > 0$).

## Main declarations

* `IsPolynomialTrialProfile`
* `polynomial_trial_profile`

## Source correspondence

* `main.tex` (`arXiv:2610.04135`):
  - `\label{cor:polynomial_trial_profile}` (`IsPolynomialTrialProfile`,
    `polynomial_trial_profile`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set
open scoped BigOperators Nat

namespace Papers.arxiv_2610_04135

section PolynomialTrialProfile

/-- Polynomial trial profile condition $t_{[i]} \asymp (n / i)^{1 / \beta}$ ($i = 1, \dots, n$)
from Corollary 5, encoded via a sorting equivalence
`perm : Fin n ≃ Fin n`. -/
def IsPolynomialTrialProfile {n : ℕ} (t : Fin n → ℕ) (β c_t C_t : ℝ) : Prop :=
  0 < β ∧ 0 < c_t ∧ 0 < C_t ∧
    ∃ perm : Fin n ≃ Fin n, ∀ i : Fin n,
      c_t * ((n : ℝ) / ((i : ℕ) + 1 : ℝ)) ^ (1 / β) ≤ (t (perm i) : ℝ) ∧
      (t (perm i) : ℝ) ≤ C_t * ((n : ℝ) / ((i : ℕ) + 1 : ℝ)) ^ (1 / β)

/-- Definitional unfolding of `IsPolynomialTrialProfile`. -/
lemma isPolynomialTrialProfile_def {n : ℕ} (t : Fin n → ℕ) (β c_t C_t : ℝ) :
    IsPolynomialTrialProfile t β c_t C_t ↔
      0 < β ∧ 0 < c_t ∧ 0 < C_t ∧
        ∃ perm : Fin n ≃ Fin n, ∀ i : Fin n,
          c_t * ((n : ℝ) / ((i : ℕ) + 1 : ℝ)) ^ (1 / β) ≤ (t (perm i) : ℝ) ∧
          (t (perm i) : ℝ) ≤ C_t * ((n : ℝ) / ((i : ℕ) + 1 : ℝ)) ^ (1 / β) := Iff.rfl

private lemma bernsteinDurrmeyerEigenval_le_exp_neg (t m : ℕ) (hm : 1 ≤ m) :
    bernsteinDurrmeyerEigenval t m ≤
      Real.exp (-((m : ℝ) ^ 2 / (3 * (t : ℝ)))) := by
  by_cases hmt : m ≤ t
  · have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (hm.trans hmt))
    have hlam_pos := bernsteinDurrmeyerEigenval_pos hmt
    have hinv_ge :
        Real.exp ((m : ℝ) ^ 2 / (3 * (t : ℝ))) ≤
          (bernsteinDurrmeyerEigenval t m)⁻¹ := by
      have hlog_ge :
          (m : ℝ) ^ 2 / (3 * (t : ℝ)) ≤
            Real.log ((bernsteinDurrmeyerEigenval t m)⁻¹) := by
        rw [bernsteinDurrmeyerEigenval_def, ← Finset.prod_inv_distrib]
        simp only [inv_div]
        rw [Real.log_prod fun j hj ↦ by
            have hjm : j < m := Finset.mem_range.mp hj
            have h1 : (0 : ℝ) < (t : ℝ) - j := by
              have : (j : ℝ) < (t : ℝ) := Nat.cast_lt.mpr (hjm.trans_le hmt)
              linarith
            have h2 : (0 : ℝ) < (t : ℝ) + j + 2 := by positivity
            exact (div_pos h2 h1).ne']
        have hterm : ∀ j ∈ Finset.range m,
            (2 * (j : ℝ) + 2) / (3 * (t : ℝ)) ≤
              Real.log (((t : ℝ) + j + 2) / ((t : ℝ) - j)) := by
          intro j hj
          have hjm : j < m := Finset.mem_range.mp hj
          have htj_pos : (0 : ℝ) < (t : ℝ) - j := by
            have : (j : ℝ) < (t : ℝ) := Nat.cast_lt.mpr (hjm.trans_le hmt)
            linarith
          let x : ℝ := (2 * (j : ℝ) + 2) / ((t : ℝ) - j)
          have hx_pos : 0 < x := div_pos (by positivity) htj_pos
          have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
          have hj1_le_t : (j : ℝ) + 1 ≤ (t : ℝ) := by
            exact_mod_cast (Nat.succ_le_of_lt (hjm.trans_le hmt))
          have h1x : ((t : ℝ) + j + 2) / ((t : ℝ) - j) = 1 + x := by
            dsimp only [x]
            field_simp [htj_pos.ne']
            ring
          have hx_div_1x : x / (1 + x) = (2 * (j : ℝ) + 2) / ((t : ℝ) + j + 2) := by
            dsimp only [x]
            field_simp [htj_pos.ne', (by positivity : (t : ℝ) + j + 2 ≠ 0)]
            ring
          have hlog_inv : x / (1 + x) ≤ Real.log (1 + x) := by
            have h := Real.log_le_sub_one_of_pos (inv_pos.mpr (by positivity : 0 < 1 + x))
            rw [Real.log_inv] at h
            have hid : 1 - (1 + x)⁻¹ = x / (1 + x) := by
              field_simp [(by positivity : 1 + x ≠ 0)]
              ring
            linarith
          rw [h1x]
          calc (2 * (j : ℝ) + 2) / (3 * (t : ℝ))
              ≤ (2 * (j : ℝ) + 2) / ((t : ℝ) + j + 2) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
            _ = x / (1 + x) := hx_div_1x.symm
            _ ≤ Real.log (1 + x) := hlog_inv
        have hid_sum : ∀ k : ℕ, ∑ j ∈ Finset.range k, (2 * (j : ℝ) + 2) =
            (k : ℝ) * ((k : ℝ) + 1) := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
            rw [Finset.sum_range_succ, ih]
            push_cast
            ring
        have hsum_ge :
            (m : ℝ) ^ 2 / (3 * (t : ℝ)) ≤
              ∑ j ∈ Finset.range m, (2 * (j : ℝ) + 2) / (3 * (t : ℝ)) := by
          rw [← Finset.sum_div]
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          rw [hid_sum m]
          nlinarith [Nat.cast_nonneg (α := ℝ) m]
        exact hsum_ge.trans (Finset.sum_le_sum hterm)
      calc Real.exp ((m : ℝ) ^ 2 / (3 * (t : ℝ)))
          ≤ Real.exp (Real.log ((bernsteinDurrmeyerEigenval t m)⁻¹)) :=
            Real.exp_le_exp.mpr hlog_ge
        _ = (bernsteinDurrmeyerEigenval t m)⁻¹ :=
            Real.exp_log (inv_pos.mpr hlam_pos)
    rw [Real.exp_neg]
    exact (inv_inv (bernsteinDurrmeyerEigenval t m)).symm.trans_le
      (inv_anti₀ (Real.exp_pos _) hinv_ge)
  · rw [bernsteinDurrmeyerEigenval_eq_zero_of_lt (Nat.lt_of_not_ge hmt)]
    exact (Real.exp_pos _).le

private lemma integrableOn_exp_neg_rpow_Ioi {c β : ℝ} (hc : 0 < c) (hβ : 0 < β) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-c * x ^ (1 / β))) (Set.Ioi 0) volume := by
  let k : ℕ := Nat.ceil (2 * β)
  have hk_ge : 2 * β ≤ (k : ℝ) := Nat.le_ceil _
  have hk_pos : 1 ≤ k := by
    have : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le (by positivity) hk_ge
    exact Nat.cast_pos.mp this
  have hcont : Continuous (fun x : ℝ ↦ Real.exp (-c * x ^ (1 / β))) :=
    Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.rpow_const (fun _ ↦ Or.inr (by positivity))))
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 :=
    (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hsplit]
  refine IntegrableOn.union ?_ ?_
  · exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  · let C_k : ℝ := (k.factorial : ℝ) / c ^ k
    have hdom : IntegrableOn (fun x : ℝ ↦ C_k * x ^ ((-2 : ℝ))) (Set.Ioi 1) volume :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul C_k
    refine hdom.mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx1 : 1 < x := hx
    have hx_pos : 0 < x := lt_trans zero_lt_one hx1
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    let u : ℝ := c * x ^ (1 / β)
    have hu_pos : 0 < u := mul_pos hc (Real.rpow_pos_of_pos hx_pos _)
    have hexp_le : Real.exp (-u) ≤ (k.factorial : ℝ) / u ^ k := by
      have hterm := Real.sum_le_exp_of_nonneg hu_pos.le (k + 1)
      have hsingle : u ^ k / (k.factorial : ℝ) ≤ Real.exp u :=
        (Finset.single_le_sum (f := fun i ↦ u ^ i / (i.factorial : ℝ))
          (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans hterm
      have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      rw [Real.exp_neg, le_div_iff₀ (pow_pos hu_pos k)]
      calc (Real.exp u)⁻¹ * u ^ k
          = (u ^ k / (k.factorial : ℝ)) * ((k.factorial : ℝ) * (Real.exp u)⁻¹) := by
            field_simp [hk_ne]
        _ ≤ Real.exp u * ((k.factorial : ℝ) * (Real.exp u)⁻¹) :=
            mul_le_mul_of_nonneg_right hsingle (by positivity)
        _ = (k.factorial : ℝ) := by field_simp [(Real.exp_pos u).ne']
    have hpow_ge : x ^ (2 : ℝ) ≤ (x ^ (1 / β)) ^ k := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]
      refine Real.rpow_le_rpow_of_exponent_le hx1.le ?_
      calc (2 : ℝ) = (2 * β) * (1 / β) := by field_simp [hβ.ne']
        _ ≤ (k : ℝ) * (1 / β) := mul_le_mul_of_nonneg_right hk_ge (by positivity)
        _ = 1 / β * (k : ℝ) := mul_comm _ _
    calc Real.exp (-c * x ^ (1 / β))
        = Real.exp (-u) := by dsimp only [u]; ring_nf
      _ ≤ (k.factorial : ℝ) / u ^ k := hexp_le
      _ = C_k * ((x ^ (1 / β)) ^ k)⁻¹ := by
          dsimp only [C_k, u]
          rw [mul_pow, div_eq_mul_inv, mul_inv]
          ring
      _ ≤ C_k * (x ^ (2 : ℝ))⁻¹ :=
          mul_le_mul_of_nonneg_left
            (inv_anti₀ (Real.rpow_pos_of_pos hx_pos 2) hpow_ge) (by positivity)
      _ = C_k * x ^ ((-2 : ℝ)) := by rw [Real.rpow_neg hx_pos.le]

private lemma integral_exp_neg_mul_rpow_eq {c b β : ℝ} (_hc : 0 < c) (hb : 0 < b) (hβ : 0 < β) :
    (∫ x in Set.Ioi (0 : ℝ), Real.exp (-c * b ^ 2 * x ^ (1 / β))) =
      b ^ (-2 * β) * ∫ y in Set.Ioi (0 : ℝ), Real.exp (-c * y ^ (1 / β)) := by
  let a : ℝ := b ^ (2 * β)
  have ha_pos : 0 < a := Real.rpow_pos_of_pos hb _
  have hcomp := integral_comp_mul_left_Ioi
    (fun y : ℝ ↦ Real.exp (-c * y ^ (1 / β))) (0 : ℝ) ha_pos
  simp only [mul_zero, smul_eq_mul] at hcomp
  have hcongr :
      (∫ x in Set.Ioi (0 : ℝ), Real.exp (-c * (a * x) ^ (1 / β))) =
        ∫ x in Set.Ioi (0 : ℝ), Real.exp (-c * b ^ 2 * x ^ (1 / β)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hx_nn : 0 ≤ x := (Set.mem_Ioi.mp hx).le
    dsimp only [a]
    rw [Real.mul_rpow (Real.rpow_nonneg hb.le _) hx_nn, ← Real.rpow_mul hb.le,
      show 2 * β * (1 / β) = 2 by field_simp [hβ.ne'], Real.rpow_two]
    ring_nf
  rw [hcongr] at hcomp
  have ha_inv : a⁻¹ = b ^ (-2 * β) := by
    dsimp only [a]
    rw [← Real.rpow_neg hb.le]
    congr 1; ring
  calc (∫ x in Set.Ioi (0 : ℝ), Real.exp (-c * b ^ 2 * x ^ (1 / β)))
      = a⁻¹ * ∫ y in Set.Ioi (0 : ℝ), Real.exp (-c * y ^ (1 / β)) := hcomp
    _ = b ^ (-2 * β) * ∫ y in Set.Ioi (0 : ℝ), Real.exp (-c * y ^ (1 / β)) := by
        rw [ha_inv]

private lemma integral_exp_neg_rpow_Ioi_pos {c β : ℝ} (hc : 0 < c) (hβ : 0 < β) :
    0 < ∫ y in Set.Ioi (0 : ℝ), Real.exp (-c * y ^ (1 / β)) := by
  have hint := integrableOn_exp_neg_rpow_Ioi hc hβ
  have hsub : Set.Ioc (0 : ℝ) 1 ⊆ Set.Ioi (0 : ℝ) := Set.Ioc_subset_Ioi_self
  have hle : (∫ y in Set.Ioc (0 : ℝ) 1, Real.exp (-c)) ≤
      ∫ y in Set.Ioc (0 : ℝ) 1, Real.exp (-c * y ^ (1 / β)) := by
    refine setIntegral_mono_on (integrableOn_const (by simp)) (hint.mono_set hsub)
      measurableSet_Ioc fun y hy ↦ ?_
    rw [Real.exp_le_exp]
    have hy1 : y ^ (1 / β) ≤ 1 := Real.rpow_le_one hy.1.le hy.2 (by positivity)
    nlinarith
  have hle2 : (∫ y in Set.Ioc (0 : ℝ) 1, Real.exp (-c * y ^ (1 / β))) ≤
      ∫ y in Set.Ioi (0 : ℝ), Real.exp (-c * y ^ (1 / β)) :=
    setIntegral_mono_set hint (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) hsub.eventuallySubset
  rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
    ENNReal.toReal_ofReal zero_le_one, one_smul] at hle
  exact lt_of_lt_of_le (Real.exp_pos _) (hle.trans hle2)

private lemma aggregateInfo_le_of_polynomialTrialProfile {n : ℕ} (hn : 1 ≤ n)
    {t : Fin n → ℕ} {β c_t C_t : ℝ} (hprof : IsPolynomialTrialProfile t β c_t C_t)
    (m : ℕ) (hm : 1 ≤ m) :
    aggregateInfo t m ≤
      (∫ y in Set.Ioi (0 : ℝ), Real.exp (-(1 / (3 * C_t)) * y ^ (1 / β))) *
        (n : ℝ) * (m : ℝ) ^ (-2 * β) := by
  obtain ⟨hβ, _, hC_t, perm, ht_bounds⟩ := hprof
  let c₁ : ℝ := 1 / (3 * C_t)
  have hc₁ : 0 < c₁ := by positivity
  let I₀ : ℝ := ∫ y in Set.Ioi (0 : ℝ), Real.exp (-c₁ * y ^ (1 / β))
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hperm_sum :
      aggregateInfo t m =
        ∑ i : Fin n, bernsteinDurrmeyerEigenval (t (perm i)) m := by
    rw [aggregateInfo_def]
    exact (Equiv.sum_comp perm
      (fun j : Fin n ↦ bernsteinDurrmeyerEigenval (t j) m)).symm
  have hterm_le (i : Fin n) :
      bernsteinDurrmeyerEigenval (t (perm i)) m ≤
        Real.exp (-c₁ * (m : ℝ) ^ 2 * (((i : ℕ) + 1 : ℝ) / (n : ℝ)) ^ (1 / β)) := by
    refine (bernsteinDurrmeyerEigenval_le_exp_neg _ m hm).trans ?_
    rw [Real.exp_le_exp]
    have hi_pos : (0 : ℝ) < ((i : ℕ) + 1 : ℝ) := by positivity
    have ht_hi := (ht_bounds i).2
    have ht_nonneg : (0 : ℝ) ≤ (t (perm i) : ℝ) := Nat.cast_nonneg _
    have hrpow_inv :
        (((n : ℝ) / ((i : ℕ) + 1 : ℝ)) ^ (1 / β))⁻¹ =
          (((i : ℕ) + 1 : ℝ) / (n : ℝ)) ^ (1 / β) := by
      rw [← Real.inv_rpow (by positivity), inv_div]
    have hprod_le :
        (3 * (t (perm i) : ℝ)) *
          (c₁ * (m : ℝ) ^ 2 * (((i : ℕ) + 1 : ℝ) / (n : ℝ)) ^ (1 / β)) ≤
          (m : ℝ) ^ 2 := by
      have h1 : 3 * (t (perm i) : ℝ) ≤
          3 * C_t * ((n : ℝ) / ((i : ℕ) + 1 : ℝ)) ^ (1 / β) := by linarith
      calc (3 * (t (perm i) : ℝ)) *
              (c₁ * (m : ℝ) ^ 2 * (((i : ℕ) + 1 : ℝ) / (n : ℝ)) ^ (1 / β))
          ≤ (3 * C_t * ((n : ℝ) / ((i : ℕ) + 1 : ℝ)) ^ (1 / β)) *
              (c₁ * (m : ℝ) ^ 2 * (((i : ℕ) + 1 : ℝ) / (n : ℝ)) ^ (1 / β)) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (3 * C_t * c₁) *
              (((n : ℝ) / ((i : ℕ) + 1 : ℝ)) ^ (1 / β) *
                (((n : ℝ) / ((i : ℕ) + 1 : ℝ)) ^ (1 / β))⁻¹) * (m : ℝ) ^ 2 := by
            rw [hrpow_inv]; ring
        _ = (m : ℝ) ^ 2 := by
            dsimp only [c₁]
            rw [mul_inv_cancel₀ (Real.rpow_pos_of_pos (by positivity) _).ne',
              show 3 * C_t * (1 / (3 * C_t)) = 1 by field_simp [hC_t.ne']]
            ring
    by_cases ht0 : (t (perm i) : ℝ) = 0
    · exfalso
      have hlo := (ht_bounds i).1
      have hpos_lo : 0 < c_t * ((n : ℝ) / ((i : ℕ) + 1 : ℝ)) ^ (1 / β) := by positivity
      linarith
    · have ht_pos : 0 < (t (perm i) : ℝ) := lt_of_le_of_ne ht_nonneg (Ne.symm ht0)
      have hdiv_ge :
          c₁ * (m : ℝ) ^ 2 * (((i : ℕ) + 1 : ℝ) / (n : ℝ)) ^ (1 / β) ≤
            (m : ℝ) ^ 2 / (3 * (t (perm i) : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      linarith
  let f : ℝ → ℝ := fun x ↦ Real.exp (-c₁ * (m : ℝ) ^ 2 * x ^ (1 / β))
  have hf_int : IntegrableOn f (Set.Ioi 0) volume := by
    have hmul_pos : 0 < c₁ * (m : ℝ) ^ 2 := by positivity
    simpa only [f, neg_mul] using integrableOn_exp_neg_rpow_Ioi hmul_pos hβ
  have hf_anti : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → f y ≤ f x := by
    intro x y hx hxy
    dsimp only [f]
    rw [Real.exp_le_exp]
    have hrpow : x ^ (1 / β) ≤ y ^ (1 / β) := Real.rpow_le_rpow hx hxy (by positivity)
    nlinarith [show 0 < c₁ * (m : ℝ) ^ 2 by positivity]
  have hcell (j : ℕ) :
      f (((j : ℝ) + 1) / (n : ℝ)) ≤
        (n : ℝ) * ∫ x in Set.Ioc ((j : ℝ) / (n : ℝ)) (((j : ℝ) + 1) / (n : ℝ)), f x := by
    have hlo_le_hi : (j : ℝ) / (n : ℝ) ≤ ((j : ℝ) + 1) / (n : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hn_pos.le
    have hsub_ioc : Set.Ioc ((j : ℝ) / (n : ℝ)) (((j : ℝ) + 1) / (n : ℝ)) ⊆ Set.Ioi 0 := by
      intro x hx
      exact lt_of_le_of_lt (div_nonneg (Nat.cast_nonneg j) hn_pos.le) hx.1
    have hconst_le :
        (∫ _ in Set.Ioc ((j : ℝ) / (n : ℝ)) (((j : ℝ) + 1) / (n : ℝ)),
          f (((j : ℝ) + 1) / (n : ℝ))) ≤
          ∫ x in Set.Ioc ((j : ℝ) / (n : ℝ)) (((j : ℝ) + 1) / (n : ℝ)), f x := by
      refine setIntegral_mono_on (integrableOn_const (by simp)) (hf_int.mono_set hsub_ioc)
        measurableSet_Ioc fun x hx ↦ ?_
      exact hf_anti ((div_nonneg (Nat.cast_nonneg j) hn_pos.le).trans hx.1.le) hx.2
    rw [setIntegral_const, Measure.real, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hlo_le_hi), smul_eq_mul] at hconst_le
    have hwidth : ((j : ℝ) + 1) / (n : ℝ) - (j : ℝ) / (n : ℝ) = (n : ℝ)⁻¹ := by
      field_simp [hn_pos.ne']
      ring
    rw [hwidth] at hconst_le
    calc f (((j : ℝ) + 1) / (n : ℝ))
        = (n : ℝ) * ((n : ℝ)⁻¹ * f (((j : ℝ) + 1) / (n : ℝ))) := by
          rw [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul]
      _ ≤ (n : ℝ) * ∫ x in Set.Ioc ((j : ℝ) / (n : ℝ)) (((j : ℝ) + 1) / (n : ℝ)), f x :=
          mul_le_mul_of_nonneg_left hconst_le hn_pos.le
  have hsum_cells :
      (∑ j ∈ Finset.range n,
        ∫ x in Set.Ioc ((j : ℝ) / (n : ℝ)) (((j : ℝ) + 1) / (n : ℝ)), f x) =
        ∫ x in Set.Ioc (0 : ℝ) 1, f x := by
    have hpart : ∀ k : ℕ, k ≤ n →
        (∑ j ∈ Finset.range k,
          ∫ x in Set.Ioc ((j : ℝ) / (n : ℝ)) (((j : ℝ) + 1) / (n : ℝ)), f x) =
          ∫ x in Set.Ioc (0 : ℝ) ((k : ℝ) / (n : ℝ)), f x := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hk)]
        have hk0 : (0 : ℝ) ≤ (k : ℝ) / (n : ℝ) := div_nonneg (Nat.cast_nonneg k) hn_pos.le
        have hkk1 : (k : ℝ) / (n : ℝ) ≤ ((k : ℝ) + 1) / (n : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) hn_pos.le
        have hsub_k : Set.Ioc (0 : ℝ) (((k : ℝ) + 1) / (n : ℝ)) ⊆ Set.Ioi 0 :=
          Set.Ioc_subset_Ioi_self
        have hunion := setIntegral_union
          (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          ((hf_int.mono_set hsub_k).mono_set (Set.Ioc_subset_Ioc_right hkk1))
          ((hf_int.mono_set hsub_k).mono_set (Set.Ioc_subset_Ioc_left hk0))
        rw [Set.Ioc_union_Ioc_eq_Ioc hk0 hkk1] at hunion
        push_cast
        exact hunion.symm
    simpa [div_self hn_pos.ne'] using hpart n le_rfl
  calc aggregateInfo t m
      = ∑ i : Fin n, bernsteinDurrmeyerEigenval (t (perm i)) m := hperm_sum
    _ ≤ ∑ i : Fin n, f (((i : ℕ) + 1 : ℝ) / (n : ℝ)) :=
        Finset.sum_le_sum fun i _ ↦ hterm_le i
    _ = ∑ j ∈ Finset.range n, f (((j : ℝ) + 1) / (n : ℝ)) := by
        rw [Finset.sum_fin_eq_sum_range]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        simp [Finset.mem_range.mp hj]
    _ ≤ ∑ j ∈ Finset.range n,
          (n : ℝ) * ∫ x in Set.Ioc ((j : ℝ) / (n : ℝ)) (((j : ℝ) + 1) / (n : ℝ)), f x :=
        Finset.sum_le_sum fun j _ ↦ hcell j
    _ = (n : ℝ) * ∫ x in Set.Ioc (0 : ℝ) 1, f x := by
        rw [← Finset.mul_sum, hsum_cells]
    _ ≤ (n : ℝ) * ∫ x in Set.Ioi (0 : ℝ), f x :=
        mul_le_mul_of_nonneg_left
          (setIntegral_mono_set hf_int (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
            Set.Ioc_subset_Ioi_self.eventuallySubset) hn_pos.le
    _ = I₀ * (n : ℝ) * (m : ℝ) ^ (-2 * β) := by
        dsimp only [f, I₀]
        rw [integral_exp_neg_mul_rpow_eq hc₁ hm_pos hβ]
        ring

private lemma polynomial_trial_profile_upper {s : ℝ} (hs : 0 < s)
    {δ : ℝ} {R W₀ : ℕ} {c_blk C_blk ρ : ℝ} {m₀ t₀ : ℕ}
    (h_homo : IsAdmissibleHomoConstants δ (Real.holderIntPart s) R W₀ c_blk C_blk ρ m₀ t₀)
    {L pMax : ℝ} {u : ℝ}
    {β c_t C_t C_het : ℝ} (hβ : 0 < β) (hc_t : 0 < c_t) (hC_het : 0 < C_het)
    {n : ℕ} (t : Fin n → ℕ)
    (hUB_all : ∀ m ∈ admissibleDegreesHetero ρ m₀ t,
      minimaxRiskHet n t s L pMax u ≤
        C_het * ((m : ℝ) ^ (-s) + Real.sqrt ((m : ℝ) / aggregateInfo t m)))
    (hn :
      max 1
        (max (Nat.ceil ((2 * ((m₀ : ℝ) + 1) / min 1 ((ρ * c_t) / 2)) ^ (2 * s + 2 * β + 1)))
          (Nat.ceil ((2 * (min 1 ((ρ * c_t) / 2)) ^ (2 * β) / (ρ * c_t) ^ β) ^
            ((2 * s + 2 * β + 1) / (2 * s + 1))))) ≤ n)
    (hprof : IsPolynomialTrialProfile t β c_t C_t) :
    minimaxRiskHet n t s L pMax u ≤
      C_het * ((min 1 ((ρ * c_t) / 2) / 2) ^ (-s) +
        Real.sqrt (1 / (min 1 ((1 / 2) * (ρ * c_t) ^ β) * Real.exp (-2 * ρ / (1 - ρ)))) *
          (min 1 ((ρ * c_t) / 2)) ^ (β + 1 / 2)) *
        (n : ℝ) ^ (-s / (2 * s + 2 * β + 1)) := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr h_homo.hρ.2
  have hρ0 : 0 < ρ := h_homo.hρ.1
  let γ : ℝ := min 1 ((ρ * c_t) / 2)
  have hγ_pos : 0 < γ := lt_min zero_lt_one (by positivity)
  have hγ_le_ρc : γ ≤ (ρ * c_t) / 2 := min_le_right _ _
  let exp₁ : ℝ := 1 / (2 * s + 2 * β + 1)
  have hexp₁_pos : 0 < exp₁ := by positivity
  let exp₂ : ℝ := (2 * s + 1) / (2 * s + 2 * β + 1)
  have hexp₂_pos : 0 < exp₂ := by positivity
  let N₁ : ℕ := Nat.ceil ((2 * ((m₀ : ℝ) + 1) / γ) ^ (2 * s + 2 * β + 1))
  let N₂ : ℕ := Nat.ceil ((2 * γ ^ (2 * β) / (ρ * c_t) ^ β) ^ ((2 * s + 2 * β + 1) / (2 * s + 1)))
  let c_info : ℝ := min 1 ((1 / 2) * (ρ * c_t) ^ β) * Real.exp (-2 * ρ / (1 - ρ))
  have hc_info_pos : 0 < c_info := by positivity
  let C_hi : ℝ := (γ / 2) ^ (-s) + Real.sqrt (1 / c_info) * γ ^ (β + 1 / 2)
  have hn1 : 1 ≤ n := (le_max_left 1 _).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  obtain ⟨_, _, _, perm, ht_bounds⟩ := hprof
  have hm₀_ge1 : 1 ≤ m₀ := by have := h_homo.hm₀; omega
  let M_real : ℝ := γ * (n : ℝ) ^ exp₁
  have hM_ge : 2 * ((m₀ : ℝ) + 1) ≤ M_real := by
    have hn_N1 : ((2 * ((m₀ : ℝ) + 1) / γ) ^ (2 * s + 2 * β + 1)) ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr
        ((le_max_left N₁ N₂).trans ((le_max_right 1 _).trans hn)))
    have h1 := Real.rpow_le_rpow (by positivity) hn_N1 hexp₁_pos.le
    rw [← Real.rpow_mul (by positivity),
      show (2 * s + 2 * β + 1) * exp₁ = 1 by dsimp only [exp₁]; field_simp,
      Real.rpow_one] at h1
    dsimp only [M_real]
    rw [div_le_iff₀ hγ_pos] at h1
    linarith
  let m : ℕ := Nat.floor M_real
  have hm_le_M : (m : ℝ) ≤ M_real := Nat.floor_le (by positivity)
  have hm_gt_M1 : M_real - 1 < (m : ℝ) := Nat.sub_one_lt_floor M_real
  have hm_ge_m₀ : m₀ ≤ m := by
    have hm_ge_r : (m₀ : ℝ) ≤ (m : ℝ) := by linarith
    exact_mod_cast hm_ge_r
  have hm_ge_half : (γ / 2) * (n : ℝ) ^ exp₁ ≤ (m : ℝ) := by
    have hm0_1 : (1 : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast hm₀_ge1
    dsimp only [M_real] at hm_gt_M1 hM_ge ⊢
    linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (by positivity) hm_ge_half
  have hm1 : 1 ≤ m := hm₀_ge1.trans hm_ge_m₀
  have hT_ge : c_t * (n : ℝ) ^ (1 / β) ≤ (maxTrials t : ℝ) := by
    let i₀ : Fin n := ⟨0, hn1⟩
    have h0 := (ht_bounds i₀).1
    simp only [i₀, Nat.cast_zero, zero_add, div_one] at h0
    exact h0.trans (Nat.cast_le.mpr (le_maxTrials t (perm i₀)))
  have hm_le_ρT : (m : ℝ) ≤ ρ * (maxTrials t : ℝ) := by
    have hexp_le : (n : ℝ) ^ exp₁ ≤ (n : ℝ) ^ (1 / β) := by
      refine Real.rpow_le_rpow_of_exponent_le hn_ge1 ?_
      dsimp only [exp₁]
      exact div_le_div_of_nonneg_left zero_le_one hβ (by linarith)
    calc (m : ℝ)
        ≤ γ * (n : ℝ) ^ exp₁ := hm_le_M
      _ ≤ ((ρ * c_t) / 2) * (n : ℝ) ^ (1 / β) :=
          mul_le_mul hγ_le_ρc hexp_le (Real.rpow_nonneg hn_pos.le _) (by positivity)
      _ ≤ ρ * (c_t * (n : ℝ) ^ (1 / β)) := by nlinarith [Real.rpow_nonneg hn_pos.le (1 / β)]
      _ ≤ ρ * (maxTrials t : ℝ) := mul_le_mul_of_nonneg_left hT_ge hρ0.le
  have hm_mem : m ∈ admissibleDegreesHetero ρ m₀ t :=
    (mem_admissibleDegreesHetero_iff ρ m₀ t m).mpr ⟨hm_ge_m₀, Nat.le_floor hm_le_ρT⟩
  let thresh : ℝ := (ρ * c_t) ^ β * (n : ℝ) * (m : ℝ) ^ (-2 * β)
  have hthresh_ge2 : 2 ≤ thresh := by
    have hn_N2 :
        ((2 * γ ^ (2 * β) / (ρ * c_t) ^ β) ^ ((2 * s + 2 * β + 1) / (2 * s + 1))) ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr
        ((le_max_right N₁ N₂).trans ((le_max_right 1 _).trans hn)))
    have h1 := Real.rpow_le_rpow (by positivity) hn_N2 hexp₂_pos.le
    rw [← Real.rpow_mul (by positivity),
      show ((2 * s + 2 * β + 1) / (2 * s + 1)) * exp₂ = 1 by
        dsimp only [exp₂]; field_simp [(by positivity : 2 * s + 1 ≠ 0),
          (by positivity : 2 * s + 2 * β + 1 ≠ 0)],
      Real.rpow_one] at h1
    have hm_rpow_le : (m : ℝ) ^ (2 * β) ≤ γ ^ (2 * β) * (n : ℝ) ^ (2 * β * exp₁) := by
      calc (m : ℝ) ^ (2 * β)
          ≤ (γ * (n : ℝ) ^ exp₁) ^ (2 * β) :=
            Real.rpow_le_rpow hm_pos.le hm_le_M (by positivity)
        _ = γ ^ (2 * β) * (n : ℝ) ^ (2 * β * exp₁) := by
            rw [Real.mul_rpow hγ_pos.le (Real.rpow_nonneg hn_pos.le _),
              ← Real.rpow_mul hn_pos.le, mul_comm exp₁]
    have hn_split : (n : ℝ) = (n : ℝ) ^ exp₂ * (n : ℝ) ^ (2 * β * exp₁) := by
      nth_rw 1 [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn_pos]
      congr 1; dsimp only [exp₁, exp₂]
      field_simp [(by positivity : 2 * s + 2 * β + 1 ≠ 0)]
      ring
    dsimp only [thresh]
    rw [div_le_iff₀ (by positivity), mul_comm ((n : ℝ) ^ exp₂)] at h1
    rw [show (-2 * β : ℝ) = -(2 * β) by ring, Real.rpow_neg hm_pos.le,
      ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hm_pos (2 * β))]
    calc 2 * (m : ℝ) ^ (2 * β)
        ≤ 2 * (γ ^ (2 * β) * (n : ℝ) ^ (2 * β * exp₁)) :=
          mul_le_mul_of_nonneg_left hm_rpow_le zero_le_two
      _ = (2 * γ ^ (2 * β)) * (n : ℝ) ^ (2 * β * exp₁) := by ring
      _ ≤ ((ρ * c_t) ^ β * (n : ℝ) ^ exp₂) * (n : ℝ) ^ (2 * β * exp₁) :=
          mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hn_pos.le _)
      _ = (ρ * c_t) ^ β * ((n : ℝ) ^ exp₂ * (n : ℝ) ^ (2 * β * exp₁)) := by ring
      _ = (ρ * c_t) ^ β * (n : ℝ) := by rw [← hn_split]
  let K : ℕ := Nat.floor thresh
  have hK_le : (K : ℝ) ≤ thresh := Nat.floor_le (by positivity)
  have hK_ge_half : (1 / 2 : ℝ) * thresh ≤ (K : ℝ) := by
    have := Nat.sub_one_lt_floor thresh
    linarith
  let M_cnt : ℕ := min K n
  have hMcnt_ge :
      min 1 ((1 / 2) * (ρ * c_t) ^ β) * ((n : ℝ) * (m : ℝ) ^ (-2 * β)) ≤ (M_cnt : ℝ) := by
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    have hm_neg_le1 : (m : ℝ) ^ (-2 * β) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hm_ge1 (by linarith)
    dsimp only [M_cnt]
    rw [Nat.cast_min]
    refine le_min ?_ ?_
    · calc min 1 ((1 / 2) * (ρ * c_t) ^ β) * ((n : ℝ) * (m : ℝ) ^ (-2 * β))
          ≤ ((1 / 2) * (ρ * c_t) ^ β) * ((n : ℝ) * (m : ℝ) ^ (-2 * β)) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        _ = (1 / 2 : ℝ) * thresh := by dsimp only [thresh]; ring
        _ ≤ (K : ℝ) := hK_ge_half
    · calc min 1 ((1 / 2) * (ρ * c_t) ^ β) * ((n : ℝ) * (m : ℝ) ^ (-2 * β))
          ≤ 1 * ((n : ℝ) * 1) :=
            mul_le_mul (min_le_left _ _)
              (mul_le_mul_of_nonneg_left hm_neg_le1 hn_pos.le) (by positivity) zero_le_one
        _ = (n : ℝ) := by ring
  let term : ℕ → ℝ := fun j ↦
    if hjn : j < n then bernsteinDurrmeyerEigenval (t (perm ⟨j, hjn⟩)) m else 0
  have hterm_ge : ∀ j ∈ Finset.range M_cnt,
      Real.exp (-2 * ρ / (1 - ρ)) ≤ term j := by
    intro j hj
    have hj_lt_M : j < M_cnt := Finset.mem_range.mp hj
    have hj_lt_n : j < n := hj_lt_M.trans_le (Nat.min_le_right K n)
    simp only [term, hj_lt_n, ↓reduceDIte]
    have hj1_le_K : ((j : ℝ) + 1) ≤ (K : ℝ) := by
      exact_mod_cast (Nat.succ_le_of_lt (hj_lt_M.trans_le (Nat.min_le_left K n)))
    let idx : Fin n := ⟨j, hj_lt_n⟩
    have hti_ge : (m : ℝ) ^ 2 / ρ ≤ (t (perm idx) : ℝ) := by
      have h1 : ((j : ℝ) + 1) ≤ (ρ * c_t) ^ β * (n : ℝ) * (m : ℝ) ^ (-2 * β) :=
        hj1_le_K.trans hK_le
      have h2 : (m : ℝ) ^ (2 * β) ≤ (ρ * c_t) ^ β * ((n : ℝ) / ((j : ℝ) + 1)) := by
        rw [show (-2 * β : ℝ) = -(2 * β) by ring, Real.rpow_neg hm_pos.le] at h1
        rw [← mul_div_assoc, le_div_iff₀ (by positivity : (0 : ℝ) < (j : ℝ) + 1)]
        have h1' : ((j : ℝ) + 1) * (m : ℝ) ^ (2 * β) ≤ (ρ * c_t) ^ β * (n : ℝ) := by
          have := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hm_pos.le (2 * β))
          rw [mul_assoc _ ((m : ℝ) ^ (2 * β))⁻¹,
            inv_mul_cancel₀ (Real.rpow_pos_of_pos hm_pos (2 * β)).ne', mul_one] at this
          linarith
        linarith
      have h3 := Real.rpow_le_rpow (by positivity) h2 (show 0 ≤ 1 / β by positivity)
      rw [← Real.rpow_mul hm_pos.le,
        show 2 * β * (1 / β) = 2 by field_simp [hβ.ne'], Real.rpow_two,
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul (by positivity),
        show β * (1 / β) = 1 by field_simp [hβ.ne'], Real.rpow_one] at h3
      have h4 : (m : ℝ) ^ 2 / ρ ≤ c_t * ((n : ℝ) / ((j : ℝ) + 1)) ^ (1 / β) := by
        rw [div_le_iff₀ hρ0]
        linarith
      exact h4.trans (ht_bounds idx).1
    have hm_le_ρti : (m : ℝ) ≤ ρ * (t (perm idx) : ℝ) := by
      have hm_le_m2 : (m : ℝ) ≤ (m : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
        nlinarith
      rw [div_le_iff₀ hρ0] at hti_ge
      linarith
    have hm_le_ti : m ≤ t (perm idx) := by
      have hm_le_ti_r : (m : ℝ) ≤ (t (perm idx) : ℝ) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) (t (perm idx)), h_homo.hρ.2]
      exact_mod_cast hm_le_ti_r
    have hti_pos : (0 : ℝ) < (t (perm idx) : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (hm1.trans hm_le_ti))
    have harg_le :
        (2 / (1 - ρ)) * ((m : ℝ) ^ 2 / (t (perm idx) : ℝ)) ≤ 2 * ρ / (1 - ρ) := by
      have hdiv_ρ : (m : ℝ) ^ 2 / (t (perm idx) : ℝ) ≤ ρ := by
        rw [div_le_iff₀ hti_pos]
        rw [div_le_iff₀ hρ0] at hti_ge
        nlinarith
      calc (2 / (1 - ρ)) * ((m : ℝ) ^ 2 / (t (perm idx) : ℝ))
          ≤ (2 / (1 - ρ)) * ρ := mul_le_mul_of_nonneg_left hdiv_ρ (by positivity)
        _ = 2 * ρ / (1 - ρ) := by ring
    have hinv_le :
        (bernsteinDurrmeyerEigenval (t (perm idx)) m)⁻¹ ≤
          Real.exp (2 * ρ / (1 - ρ)) :=
      (inv_bernsteinDurrmeyerEigenval_le_exp hρ0 h_homo.hρ.2 hm_le_ρti).trans
        (Real.exp_le_exp.mpr harg_le)
    rw [show -2 * ρ / (1 - ρ) = -(2 * ρ / (1 - ρ)) by ring, Real.exp_neg]
    exact (inv_anti₀ (inv_pos.mpr (bernsteinDurrmeyerEigenval_pos hm_le_ti))
      hinv_le).trans_eq (inv_inv (bernsteinDurrmeyerEigenval (t (perm idx)) m))
  have hI_ge : c_info * ((n : ℝ) * (m : ℝ) ^ (-2 * β)) ≤ aggregateInfo t m := by
    have hperm_sum :
        aggregateInfo t m = ∑ j ∈ Finset.range n, term j := by
      rw [aggregateInfo_def, ← Equiv.sum_comp perm
        (fun r : Fin n ↦ bernsteinDurrmeyerEigenval (t r) m),
        Finset.sum_fin_eq_sum_range]
    rw [hperm_sum]
    calc c_info * ((n : ℝ) * (m : ℝ) ^ (-2 * β))
        = (min 1 ((1 / 2) * (ρ * c_t) ^ β) * ((n : ℝ) * (m : ℝ) ^ (-2 * β))) *
            Real.exp (-2 * ρ / (1 - ρ)) := by dsimp only [c_info]; ring
      _ ≤ (M_cnt : ℝ) * Real.exp (-2 * ρ / (1 - ρ)) :=
          mul_le_mul_of_nonneg_right hMcnt_ge (Real.exp_pos _).le
      _ = ∑ j ∈ Finset.range M_cnt, Real.exp (-2 * ρ / (1 - ρ)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ j ∈ Finset.range M_cnt, term j :=
          Finset.sum_le_sum hterm_ge
      _ ≤ ∑ j ∈ Finset.range n, term j :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono (Nat.min_le_right K n))
            fun j _ _ ↦ by
              dsimp only [term]
              split_ifs
              · exact bernsteinDurrmeyerEigenval_nonneg _ _
              · exact le_rfl
  have hbias_ub : (m : ℝ) ^ (-s) ≤ (γ / 2) ^ (-s) * (n : ℝ) ^ (-s / (2 * s + 2 * β + 1)) := by
    calc (m : ℝ) ^ (-s)
        ≤ ((γ / 2) * (n : ℝ) ^ exp₁) ^ (-s) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hm_ge_half (by linarith)
      _ = (γ / 2) ^ (-s) * ((n : ℝ) ^ exp₁) ^ (-s) :=
          Real.mul_rpow (by positivity) (Real.rpow_nonneg hn_pos.le _)
      _ = (γ / 2) ^ (-s) * (n : ℝ) ^ (-s / (2 * s + 2 * β + 1)) := by
          rw [← Real.rpow_mul hn_pos.le]
          congr 2; dsimp only [exp₁]; ring
  have hvar_ub :
      Real.sqrt ((m : ℝ) / aggregateInfo t m) ≤
        Real.sqrt (1 / c_info) * γ ^ (β + 1 / 2) * (n : ℝ) ^ (-s / (2 * s + 2 * β + 1)) := by
    have hquot_le :
        (m : ℝ) / aggregateInfo t m ≤
          (1 / c_info) * (γ ^ (β + 1 / 2) * (n : ℝ) ^ (-s / (2 * s + 2 * β + 1))) ^ 2 := by
      have hsq_inner :
          (γ ^ (β + 1 / 2) * (n : ℝ) ^ (-s / (2 * s + 2 * β + 1))) ^ 2 =
            (γ * (n : ℝ) ^ exp₁) ^ (2 * β + 1) / (n : ℝ) := by
        have h1 : (γ ^ (β + 1 / 2)) ^ 2 = γ ^ (2 * β + 1) := by
          rw [← Real.rpow_natCast (γ ^ _), ← Real.rpow_mul hγ_pos.le, Nat.cast_ofNat]
          congr 1; ring
        have h2 :
            ((n : ℝ) ^ (-s / (2 * s + 2 * β + 1))) ^ 2 =
              ((n : ℝ) ^ exp₁) ^ (2 * β + 1) / (n : ℝ) := by
          rw [← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le,
            ← Real.rpow_mul hn_pos.le, Nat.cast_ofNat]
          calc (n : ℝ) ^ (-s / (2 * s + 2 * β + 1) * 2)
              = (n : ℝ) ^ (exp₁ * (2 * β + 1) - 1) := by
                  congr 1; dsimp only [exp₁]
                  field_simp [(by positivity : 2 * s + 2 * β + 1 ≠ 0)]
                  ring
            _ = (n : ℝ) ^ (exp₁ * (2 * β + 1)) / (n : ℝ) := by
                  rw [Real.rpow_sub hn_pos, Real.rpow_one]
        rw [mul_pow, h1, h2, Real.mul_rpow hγ_pos.le (Real.rpow_nonneg hn_pos.le _),
          mul_div_assoc]
      have hsq_eq :
          (1 / c_info) * (γ ^ (β + 1 / 2) * (n : ℝ) ^ (-s / (2 * s + 2 * β + 1))) ^ 2 =
            (γ * (n : ℝ) ^ exp₁) ^ (2 * β + 1) / (c_info * (n : ℝ)) := by
        rw [hsq_inner]; ring
      have hm_pow_le : (m : ℝ) ^ (2 * β + 1) ≤ (γ * (n : ℝ) ^ exp₁) ^ (2 * β + 1) :=
        Real.rpow_le_rpow hm_pos.le hm_le_M (by positivity)
      have hdiv_eq :
          (m : ℝ) / (c_info * ((n : ℝ) * (m : ℝ) ^ (-2 * β))) =
            (m : ℝ) ^ (2 * β + 1) / (c_info * (n : ℝ)) := by
        have hrpow_eq : (m : ℝ) * ((m : ℝ) ^ (-2 * β))⁻¹ = (m : ℝ) ^ (2 * β + 1) := by
          rw [show (-2 * β : ℝ) = -(2 * β) by ring, Real.rpow_neg hm_pos.le, inv_inv,
            mul_comm, ← Real.rpow_add_one hm_pos.ne']
        calc (m : ℝ) / (c_info * ((n : ℝ) * (m : ℝ) ^ (-2 * β)))
            = ((m : ℝ) * ((m : ℝ) ^ (-2 * β))⁻¹) / (c_info * (n : ℝ)) := by ring
          _ = (m : ℝ) ^ (2 * β + 1) / (c_info * (n : ℝ)) := by rw [hrpow_eq]
      calc (m : ℝ) / aggregateInfo t m
          ≤ (m : ℝ) / (c_info * ((n : ℝ) * (m : ℝ) ^ (-2 * β))) :=
            div_le_div_of_nonneg_left hm_pos.le (by positivity) hI_ge
        _ = (m : ℝ) ^ (2 * β + 1) / (c_info * (n : ℝ)) := hdiv_eq
        _ ≤ (γ * (n : ℝ) ^ exp₁) ^ (2 * β + 1) / (c_info * (n : ℝ)) :=
            div_le_div_of_nonneg_right hm_pow_le (by positivity)
        _ = (1 / c_info) *
              (γ ^ (β + 1 / 2) * (n : ℝ) ^ (-s / (2 * s + 2 * β + 1))) ^ 2 := hsq_eq.symm
    calc Real.sqrt ((m : ℝ) / aggregateInfo t m)
        ≤ Real.sqrt ((1 / c_info) *
            (γ ^ (β + 1 / 2) * (n : ℝ) ^ (-s / (2 * s + 2 * β + 1))) ^ 2) :=
          Real.sqrt_le_sqrt hquot_le
      _ = Real.sqrt (1 / c_info) *
            (γ ^ (β + 1 / 2) * (n : ℝ) ^ (-s / (2 * s + 2 * β + 1))) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      _ = Real.sqrt (1 / c_info) * γ ^ (β + 1 / 2) * (n : ℝ) ^ (-s / (2 * s + 2 * β + 1)) := by
          ring
  calc minimaxRiskHet n t s L pMax u
      ≤ C_het * ((m : ℝ) ^ (-s) + Real.sqrt ((m : ℝ) / aggregateInfo t m)) := hUB_all m hm_mem
    _ ≤ C_het * ((γ / 2) ^ (-s) * (n : ℝ) ^ (-s / (2 * s + 2 * β + 1)) +
          Real.sqrt (1 / c_info) * γ ^ (β + 1 / 2) * (n : ℝ) ^ (-s / (2 * s + 2 * β + 1))) :=
        mul_le_mul_of_nonneg_left (add_le_add hbias_ub hvar_ub) hC_het.le
    _ = C_het * C_hi * (n : ℝ) ^ (-s / (2 * s + 2 * β + 1)) := by
        dsimp only [C_hi]; ring

/-- **Corollary 5 (`\label{cor:polynomial_trial_profile}`, polynomially decreasing trial
parameters)**: under the conditions of Corollary 4, if
the sorted trial counts satisfy $t_{[i]} \asymp (n / i)^{1 / \beta}$ for fixed $\beta > 0$, then
for all sufficiently large $n$,
$\mathcal{R}_{n, \mathbf{t}} \asymp n^{-s / (2s + 2\beta + 1)}$. -/
theorem polynomial_trial_profile {s : ℝ} (hs : 0 < s)
    {δ : ℝ} {R W₀ : ℕ} {c_blk C_blk ρ : ℝ} {m₀ t₀ : ℕ}
    (h_homo : IsAdmissibleHomoConstants δ (Real.holderIntPart s) R W₀ c_blk C_blk ρ m₀ t₀)
    {u : ℝ} (hu : u ∈ Set.Icc δ (1 - δ))
    {L pMax : ℝ} (hL : 1 < L) (hpMax : 1 < pMax)
    {β c_t C_t : ℝ} (hβ : 0 < β) (hc_t : 0 < c_t) (hC_t : 0 < C_t) :
    ∃ (c_lb C_ub : ℝ) (N₀ : ℕ), 0 < c_lb ∧ 0 < C_ub ∧ 1 ≤ N₀ ∧
      ∀ {n : ℕ} (t : Fin n → ℕ), N₀ ≤ n →
        IsAdmissibleHeteroConstants t δ (Real.holderIntPart s) R W₀ c_blk C_blk ρ m₀ t₀ →
        IsPolynomialTrialProfile t β c_t C_t →
        c_lb * (n : ℝ) ^ (-s / (2 * s + 2 * β + 1)) ≤ minimaxRiskHet n t s L pMax u ∧
        minimaxRiskHet n t s L pMax u ≤ C_ub * (n : ℝ) ^ (-s / (2 * s + 2 * β + 1)) := by
  obtain ⟨c_het, C_het, hc_het, hC_het, hHet⟩ :=
    heterogeneous_minimax_rate hs h_homo hu hL hpMax
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr h_homo.hρ.2
  have hρ0 : 0 < ρ := h_homo.hρ.1
  let c₁ : ℝ := 1 / (3 * C_t)
  have hc₁ : 0 < c₁ := by positivity
  let I₀ : ℝ := ∫ y in Set.Ioi (0 : ℝ), Real.exp (-c₁ * y ^ (1 / β))
  have hI₀_pos : 0 < I₀ := integral_exp_neg_rpow_Ioi_pos hc₁ hβ
  let c_lo : ℝ := min 1 (Real.sqrt (1 / I₀))
  have hc_lo_pos : 0 < c_lo := lt_min zero_lt_one (Real.sqrt_pos.mpr (by positivity))
  let γ : ℝ := min 1 ((ρ * c_t) / 2)
  have hγ_pos : 0 < γ := lt_min zero_lt_one (by positivity)
  let exp₁ : ℝ := 1 / (2 * s + 2 * β + 1)
  have hexp₁_pos : 0 < exp₁ := by positivity
  let N₁ : ℕ := Nat.ceil ((2 * ((m₀ : ℝ) + 1) / γ) ^ (2 * s + 2 * β + 1))
  let N₂ : ℕ := Nat.ceil ((2 * γ ^ (2 * β) / (ρ * c_t) ^ β) ^ ((2 * s + 2 * β + 1) / (2 * s + 1)))
  let N₀ : ℕ := max 1 (max N₁ N₂)
  let c_info : ℝ := min 1 ((1 / 2) * (ρ * c_t) ^ β) * Real.exp (-2 * ρ / (1 - ρ))
  have hc_info_pos : 0 < c_info := by positivity
  let C_hi : ℝ := (γ / 2) ^ (-s) + Real.sqrt (1 / c_info) * γ ^ (β + 1 / 2)
  refine ⟨c_het * c_lo, C_het * C_hi, N₀, by positivity, by positivity, le_max_left 1 _,
    fun {n} t hn h hprof ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_left 1 _).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  obtain ⟨hUB_all, m_opt, hm_opt, hLB_opt⟩ := hHet t hn1 h
  refine ⟨?_, polynomial_trial_profile_upper hs h_homo hβ hc_t hC_het t hUB_all hn hprof⟩
  have hm₀_ge1 : 1 ≤ m₀ := by have := h_homo.hm₀; omega
  have hm_opt_ge1 : 1 ≤ m_opt := hm₀_ge1.trans (le_of_mem_admissibleDegreesHomo hm_opt)
  have hm_opt_pos : (0 : ℝ) < (m_opt : ℝ) := by positivity
  have hI_ub : aggregateInfo t m_opt ≤ I₀ * (n : ℝ) * (m_opt : ℝ) ^ (-2 * β) :=
    aggregateInfo_le_of_polynomialTrialProfile hn1 hprof m_opt hm_opt_ge1
  have hvar_ge :
      Real.sqrt (1 / I₀) * ((n : ℝ) ^ (-1 / 2 : ℝ) * (m_opt : ℝ) ^ (β + 1 / 2)) ≤
        Real.sqrt ((m_opt : ℝ) / aggregateInfo t m_opt) := by
    have hIm_pos : 0 < aggregateInfo t m_opt :=
      aggregateInfo_pos_of_le hn1 t (le_maxTrials_of_mem_admissibleDegreesHetero h hm_opt)
    have hquot_ge :
        (1 / I₀) * ((n : ℝ) ^ (-1 / 2 : ℝ) * (m_opt : ℝ) ^ (β + 1 / 2)) ^ 2 ≤
          (m_opt : ℝ) / aggregateInfo t m_opt := by
      have hsq_eq :
          (1 / I₀) * ((n : ℝ) ^ (-1 / 2 : ℝ) * (m_opt : ℝ) ^ (β + 1 / 2)) ^ 2 =
            (m_opt : ℝ) / (I₀ * (n : ℝ) * (m_opt : ℝ) ^ (-2 * β)) := by
        rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le,
          ← Real.rpow_natCast ((m_opt : ℝ) ^ _), ← Real.rpow_mul hm_opt_pos.le,
          Nat.cast_ofNat,
          show (-1 / 2 : ℝ) * 2 = -1 by ring, Real.rpow_neg_one,
          show (β + 1 / 2) * 2 = 1 + 2 * β by ring,
          Real.rpow_add hm_opt_pos, Real.rpow_one,
          show (-2 * β : ℝ) = -(2 * β) by ring, Real.rpow_neg hm_opt_pos.le]
        field_simp [hI₀_pos.ne', hn_pos.ne', (Real.rpow_pos_of_pos hm_opt_pos (2 * β)).ne']
      rw [hsq_eq]
      exact div_le_div_of_nonneg_left hm_opt_pos.le hIm_pos hI_ub
    rw [← Real.sqrt_sq (mul_nonneg (Real.rpow_nonneg hn_pos.le _)
          (Real.rpow_nonneg hm_opt_pos.le _)),
      ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt hquot_ge
  have hsplit :
      (n : ℝ) ^ (-s / (2 * s + 2 * β + 1)) ≤
        (m_opt : ℝ) ^ (-s) + (n : ℝ) ^ (-1 / 2 : ℝ) * (m_opt : ℝ) ^ (β + 1 / 2) := by
    by_cases hm_le : (m_opt : ℝ) ≤ (n : ℝ) ^ exp₁
    · have h1 : (n : ℝ) ^ (-s / (2 * s + 2 * β + 1)) ≤ (m_opt : ℝ) ^ (-s) := by
        calc (n : ℝ) ^ (-s / (2 * s + 2 * β + 1))
            = ((n : ℝ) ^ exp₁) ^ (-s) := by
                rw [← Real.rpow_mul hn_pos.le]
                congr 1; dsimp only [exp₁]; ring
          _ ≤ (m_opt : ℝ) ^ (-s) :=
                Real.rpow_le_rpow_of_nonpos hm_opt_pos hm_le (by linarith)
      linarith [mul_nonneg (Real.rpow_nonneg hn_pos.le (-1 / 2 : ℝ))
        (Real.rpow_nonneg hm_opt_pos.le (β + 1 / 2))]
    · push Not at hm_le
      have h2 : (n : ℝ) ^ (-s / (2 * s + 2 * β + 1)) ≤
          (n : ℝ) ^ (-1 / 2 : ℝ) * (m_opt : ℝ) ^ (β + 1 / 2) := by
        calc (n : ℝ) ^ (-s / (2 * s + 2 * β + 1))
            = (n : ℝ) ^ (-1 / 2 : ℝ) * ((n : ℝ) ^ exp₁) ^ (β + 1 / 2) := by
                rw [← Real.rpow_mul hn_pos.le, ← Real.rpow_add hn_pos]
                congr 1; dsimp only [exp₁]
                field_simp [(by positivity : 2 * s + 2 * β + 1 ≠ 0)]
                ring
          _ ≤ (n : ℝ) ^ (-1 / 2 : ℝ) * (m_opt : ℝ) ^ (β + 1 / 2) :=
                mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow (Real.rpow_nonneg hn_pos.le _) hm_le.le (by positivity))
                  (Real.rpow_nonneg hn_pos.le _)
      linarith [Real.rpow_nonneg hm_opt_pos.le (-s)]
  have hcomb :
      c_lo * (n : ℝ) ^ (-s / (2 * s + 2 * β + 1)) ≤
        (m_opt : ℝ) ^ (-s) + Real.sqrt ((m_opt : ℝ) / aggregateInfo t m_opt) := by
    calc c_lo * (n : ℝ) ^ (-s / (2 * s + 2 * β + 1))
        ≤ c_lo * ((m_opt : ℝ) ^ (-s) +
            (n : ℝ) ^ (-1 / 2 : ℝ) * (m_opt : ℝ) ^ (β + 1 / 2)) :=
          mul_le_mul_of_nonneg_left hsplit hc_lo_pos.le
      _ = c_lo * (m_opt : ℝ) ^ (-s) +
            c_lo * ((n : ℝ) ^ (-1 / 2 : ℝ) * (m_opt : ℝ) ^ (β + 1 / 2)) := by ring
      _ ≤ 1 * (m_opt : ℝ) ^ (-s) +
            Real.sqrt (1 / I₀) * ((n : ℝ) ^ (-1 / 2 : ℝ) * (m_opt : ℝ) ^ (β + 1 / 2)) :=
          add_le_add
            (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hm_opt_pos.le _))
            (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
      _ ≤ (m_opt : ℝ) ^ (-s) + Real.sqrt ((m_opt : ℝ) / aggregateInfo t m_opt) := by
          rw [one_mul]
          exact add_le_add le_rfl hvar_ge
  calc c_het * c_lo * (n : ℝ) ^ (-s / (2 * s + 2 * β + 1))
      = c_het * (c_lo * (n : ℝ) ^ (-s / (2 * s + 2 * β + 1))) := by ring
    _ ≤ c_het * ((m_opt : ℝ) ^ (-s) + Real.sqrt ((m_opt : ℝ) / aggregateInfo t m_opt)) :=
        mul_le_mul_of_nonneg_left hcomb hc_het.le
    _ ≤ minimaxRiskHet n t s L pMax u := hLB_opt

end PolynomialTrialProfile

end Papers.arxiv_2610_04135
