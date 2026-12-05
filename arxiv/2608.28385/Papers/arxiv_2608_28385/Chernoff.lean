module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Bathie, "Separating Words with
   Automata in the Half-adversarial Case", arXiv:2608.28385, https://arxiv.org/abs/2608.28385.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.IID
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Independence.Basic
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Moments.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Chernoff's Upper Tail Bound (Appendix A)

This module formalizes Appendix A of Gabriel Bathie,
*"Separating Words with Automata in the Half-adversarial Case"* (`arXiv:2608.28385`):

- **Theorem A.1** (`thm_chernoff`, `main.tex` `\label{thm:chb}`, L461–465): for independent
  Bernoulli(`p`) random variables `X_1, ..., X_m` with `μ = m * p` and `R ≥ 6 * μ`,
  `P(∑ X_i > R) ≤ 2^(-R)`.
- `pmf_iid_chernoff`: direct finite-`PMF` corollary for `Cslib.Probability.PMF.iid q m`.
-/

public section

namespace Papers.arxiv_2608_28385

open Cslib.Probability

/-- Elementary exponential-tilt inequality behind Chernoff's bound:
for `0 ≤ p`, `6 * (m * p) ≤ R`, we have `exp (3 * m * p - R * log 4) ≤ 2 ^ (-R)`. -/
private theorem chernoff_exp_bound {m : ℕ} {p R : ℝ} (hp0 : 0 ≤ p)
    (hR : 6 * ((m : ℝ) * p) ≤ R) :
    Real.exp (3 * ((m : ℝ) * p) - R * Real.log 4) ≤ (2 : ℝ) ^ (-R) := by
  have hmp_nonneg : 0 ≤ (m : ℝ) * p := by positivity
  have hR_nonneg : 0 ≤ R := by linarith
  have hlog2_gt : (1 : ℝ) / 2 < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply Real.exp_le_exp.mpr
  rw [hlog4]
  nlinarith

/-- **Theorem A.1** (`main.tex` `\label{thm:chb}`, L461–465, citing Mitzenmacher–Upfal
Theorem 4.4): if `X : Fin m → Ω → ℝ` are independent Bernoulli(`p`) random variables taking
values in `{0, 1}` with `μ.real {ω | X i ω = 1} = p`, and `R ≥ 6 * (m * p)`, then
`μ.real {ω | R < ∑ i, X i ω} ≤ 2 ^ (-R)`. -/
theorem thm_chernoff {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ] {m : ℕ} {X : Fin m → Ω → ℝ} {p R : ℝ}
    (hp0 : 0 ≤ p)
    (hindep : ProbabilityTheory.iIndepFun X μ)
    (hmeas : ∀ i, Measurable (X i))
    (hval : ∀ i ω, X i ω = 0 ∨ X i ω = 1)
    (hprob : ∀ i, μ.real {ω | X i ω = 1} = p)
    (hR : 6 * ((m : ℝ) * p) ≤ R) :
    μ.real {ω | R < ∑ i, X i ω} ≤ (2 : ℝ) ^ (-R) := by
  let t : ℝ := Real.log 4
  have ht_nonneg : 0 ≤ t := Real.log_nonneg (by norm_num)
  let S : Ω → ℝ := fun ω => ∑ i : Fin m, X i ω
  have hS_meas : Measurable S := Finset.measurable_sum Finset.univ fun i _ => hmeas i
  have hS_bound : ∀ ω, S ω ≤ (m : ℝ) := by
    intro ω
    calc S ω = ∑ i : Fin m, X i ω := rfl
      _ ≤ ∑ _i : Fin m, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
          rcases hval i ω with h0 | h1 <;> linarith
      _ = (m : ℝ) := by simp
  have hS_int : MeasureTheory.Integrable (fun ω => Real.exp (t * S ω)) μ := by
    refine MeasureTheory.Integrable.of_bound
      ((Real.measurable_exp.comp (measurable_const.mul hS_meas)).aestronglyMeasurable)
      (Real.exp (t * (m : ℝ))) (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (le_of_lt (Real.exp_pos _))]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hS_bound ω) ht_nonneg)
  have hmgf_i : ∀ i : Fin m, ProbabilityTheory.mgf (X i) μ t = 1 + 3 * p := by
    intro i
    unfold ProbabilityTheory.mgf
    have hs_meas : MeasurableSet {ω | X i ω = 1} := hmeas i (measurableSet_singleton 1)
    have hfun : (fun ω => Real.exp (t * X i ω)) =
        fun ω => (1 : ℝ) + 3 * ({ω' | X i ω' = 1}.indicator (1 : Ω → ℝ) ω) := by
      ext ω
      rcases hval i ω with h0 | h1
      · simp [h0, Set.indicator]
      · have hmem : ω ∈ {ω' | X i ω' = 1} := h1
        rw [h1, mul_one, Set.indicator_of_mem hmem]
        have : Real.exp t = 4 := Real.exp_log (by norm_num)
        simp only [Pi.one_apply]
        linarith
    rw [hfun]
    have hint1 : MeasureTheory.Integrable (fun _ : Ω => (1 : ℝ)) μ :=
      MeasureTheory.integrable_const 1
    have hint2 : MeasureTheory.Integrable
        (fun ω => 3 * ({ω' | X i ω' = 1}.indicator (1 : Ω → ℝ) ω)) μ :=
      ((MeasureTheory.integrable_const (1 : ℝ)).indicator hs_meas).const_mul 3
    rw [MeasureTheory.integral_add hint1 hint2, MeasureTheory.integral_const,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_indicator_one hs_meas, hprob i]
    simp [MeasureTheory.measureReal_def]
  have hmgf_S : ProbabilityTheory.mgf S μ t ≤ Real.exp (3 * ((m : ℝ) * p)) := by
    have hS_eq : S = ∑ i : Fin m, X i := by
      ext ω
      simp [S]
    have hprod : ProbabilityTheory.mgf S μ t = ∏ i : Fin m, ProbabilityTheory.mgf (X i) μ t := by
      rw [hS_eq]
      exact hindep.mgf_sum hmeas Finset.univ (t := t)
    rw [hprod]
    calc ∏ i : Fin m, ProbabilityTheory.mgf (X i) μ t
        = ∏ _i : Fin m, (1 + 3 * p) := Finset.prod_congr rfl fun i _ => hmgf_i i
      _ = (1 + 3 * p) ^ m := by simp
      _ ≤ (Real.exp (3 * p)) ^ m :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (3 * p)]) m
      _ = Real.exp (3 * ((m : ℝ) * p)) := by
          rw [← Real.exp_nat_mul]
          congr 1
          ring
  have hmono : μ.real {ω | R < S ω} ≤ μ.real {ω | R ≤ S ω} :=
    MeasureTheory.measureReal_mono fun ω (h : R < S ω) => le_of_lt h
  have hmarkov := ProbabilityTheory.measure_ge_le_exp_mul_mgf (μ := μ) (X := S) R ht_nonneg hS_int
  calc μ.real {ω | R < S ω}
      ≤ μ.real {ω | R ≤ S ω} := hmono
    _ ≤ Real.exp (-t * R) * ProbabilityTheory.mgf S μ t := hmarkov
    _ ≤ Real.exp (-t * R) * Real.exp (3 * ((m : ℝ) * p)) :=
        mul_le_mul_of_nonneg_left hmgf_S (le_of_lt (Real.exp_pos _))
    _ = Real.exp (3 * ((m : ℝ) * p) - R * Real.log 4) := by
        rw [← Real.exp_add]
        congr 1
        dsimp [t]
        ring
    _ ≤ (2 : ℝ) ^ (-R) := chernoff_exp_bound hp0 hR

/-- Direct finite-`PMF` Chernoff bound for `Cslib.Probability.PMF.iid q m`:
for any `q : PMF Bool`, `m : ℕ`, and `R ≥ 6 * m * (q true).toReal`, the probability that more
than `R` coordinates are `true` is at most `2 ^ (-R)`. -/
theorem pmf_iid_chernoff (q : PMF Bool) (m : ℕ) {R : ℝ}
    (hR : 6 * ((m : ℝ) * (q true).toReal) ≤ R) :
    ((PMF.iid q m).toOuterMeasure
      {v : Fin m → Bool | R < ((Finset.univ.filter fun i => v i = true).card : ℝ)}).toReal ≤
      (2 : ℝ) ^ (-R) := by
  let p : ℝ := (q true).toReal
  have hp0 : 0 ≤ p := ENNReal.toReal_nonneg
  have hq_false : (q false).toReal = 1 - p := PMF.toReal_false_eq_one_sub q
  let S : (Fin m → Bool) → ℕ := fun v => (Finset.univ.filter fun i => v i = true).card
  let E : ℝ := ∑ v : Fin m → Bool, ((PMF.iid q m) v).toReal * (4 : ℝ) ^ (S v)
  have hE_eq : E = (1 + 3 * p) ^ m := by
    have hterm : ∀ v : Fin m → Bool,
        ((PMF.iid q m) v).toReal * (4 : ℝ) ^ (S v) =
          ∏ i : Fin m, ((q (v i)).toReal * if v i = true then (4 : ℝ) else 1) := by
      intro v
      rw [PMF.iid_apply, ENNReal.toReal_prod, Finset.prod_mul_distrib]
      congr 1
      have hpow : (4 : ℝ) ^ (S v) = ∏ i : Fin m, (if v i = true then (4 : ℝ) else 1) := by
        rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
      exact hpow
    calc E = ∑ v : Fin m → Bool,
            ∏ i : Fin m, ((q (v i)).toReal * if v i = true then (4 : ℝ) else 1) :=
          Finset.sum_congr rfl fun v _ => hterm v
      _ = ∏ _i : Fin m, ∑ b : Bool, ((q b).toReal * if b = true then (4 : ℝ) else 1) :=
          (Fintype.prod_sum fun _ b => (q b).toReal * if b = true then (4 : ℝ) else 1).symm
      _ = ∏ _i : Fin m, (1 + 3 * p) := by
          apply Finset.prod_congr rfl
          intro _ _
          simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, mul_one, hq_false]
          dsimp [p]
          ring
      _ = (1 + 3 * p) ^ m := by simp
  have hE_le : E ≤ Real.exp (3 * ((m : ℝ) * p)) := by
    rw [hE_eq]
    calc (1 + 3 * p) ^ m
        ≤ (Real.exp (3 * p)) ^ m :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (3 * p)]) m
      _ = Real.exp (3 * ((m : ℝ) * p)) := by
          rw [← Real.exp_nat_mul]
          congr 1
          ring
  have h4R_pos : (0 : ℝ) < (4 : ℝ) ^ R := Real.rpow_pos_of_pos (by norm_num) R
  have hmarkov : (4 : ℝ) ^ R * ((PMF.iid q m).toOuterMeasure
      {v : Fin m → Bool | R < (S v : ℝ)}).toReal ≤ E := by
    rw [PMF.toOuterMeasure_apply_toReal, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro v _
    by_cases hv : R < (S v : ℝ)
    · simp only [Set.mem_ofPred_eq, hv, ↓reduceIte]
      have hpow_le : (4 : ℝ) ^ R ≤ (4 : ℝ) ^ (S v) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_of_lt hv)
      calc (4 : ℝ) ^ R * ((PMF.iid q m) v).toReal
          = ((PMF.iid q m) v).toReal * (4 : ℝ) ^ R := mul_comm _ _
        _ ≤ ((PMF.iid q m) v).toReal * (4 : ℝ) ^ (S v) :=
            mul_le_mul_of_nonneg_left hpow_le ENNReal.toReal_nonneg
    · simp only [Set.mem_ofPred_eq, hv, ↓reduceIte, mul_zero]
      exact mul_nonneg ENNReal.toReal_nonneg (by positivity)
  have hdiv : ((PMF.iid q m).toOuterMeasure {v : Fin m → Bool | R < (S v : ℝ)}).toReal ≤
      Real.exp (3 * ((m : ℝ) * p) - R * Real.log 4) := by
    have h4R_eq : (4 : ℝ) ^ R = Real.exp (R * Real.log 4) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4)]
      ring_nf
    rw [Real.exp_sub, ← h4R_eq, le_div_iff₀ h4R_pos, mul_comm]
    exact le_trans hmarkov hE_le
  exact le_trans hdiv (chernoff_exp_bound hp0 hR)

end Papers.arxiv_2608_28385
