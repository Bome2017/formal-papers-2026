module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Independence.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Independence.Integration

/-!
# Binomial and i.i.d. Bernoulli Chernoff Tail Bounds

This module formalizes Lemma 3 (`\label{lem_cher}`) of Jingbo Liu, *Two-Sided Bounds for Entropic
Optimal Transport via a Rate-Distortion Integral* (`arXiv:2604.14061v1`, `CC0 1.0`), both at the
level of the binomial probability mass function (`binomPMF`, `chernoff_binom_ge`,
`chernoff_binom_le`) and directly for i.i.d. `{0, 1}`-valued Bernoulli random variables on a
probability space (`chernoff_iid_bernoulli_ge`, `chernoff_iid_bernoulli_le`), as well as hit counts
of `L` i.i.d. samples in a measurable subset (`chernoff_pi_hitCount_ge`, `chernoff_pi_hitCount_le`).

## Main declarations

* `Papers.«arxiv-2604.14061».binomPMF`
* `Papers.«arxiv-2604.14061».chernoff_binom_ge`,
  `Papers.«arxiv-2604.14061».chernoff_binom_le`
* `Papers.«arxiv-2604.14061».chernoff_iid_bernoulli_ge`,
  `Papers.«arxiv-2604.14061».chernoff_iid_bernoulli_le`
* `Papers.«arxiv-2604.14061».piHitCount`,
  `Papers.«arxiv-2604.14061».chernoff_pi_hitCount_ge`,
  `Papers.«arxiv-2604.14061».chernoff_pi_hitCount_le`

## Source correspondence

* `ISIT2026.tex`:
  - Lemma 3 (`\label{lem_cher}`, lines 676–689): `chernoff_binom_ge`, `chernoff_binom_le`,
    `chernoff_iid_bernoulli_ge`, `chernoff_iid_bernoulli_le`.
  - Section IV-A binomial ball hit count (eqs. (580) and (596)): `piHitCount`,
    `chernoff_pi_hitCount_ge`, `chernoff_pi_hitCount_le`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2604_14061

section BinomialChernoff

/-- The binomial probability mass function $\binom{L}{k} p^k (1 - p)^{L - k}$. -/
def binomPMF (L : ℕ) (p : ℝ) (k : ℕ) : ℝ := (L.choose k : ℝ) * p ^ k * (1 - p) ^ (L - k)

/-- Definitional unfolding of `binomPMF`. -/
theorem binomPMF_def (L : ℕ) (p : ℝ) (k : ℕ) :
    binomPMF L p k = (L.choose k : ℝ) * p ^ k * (1 - p) ^ (L - k) := by
  rfl

/-- For `p ∈ [0, 1]`, the binomial probability mass function `binomPMF L p k` is nonnegative. -/
theorem binomPMF_nonneg {L : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) :
    0 ≤ binomPMF L p k := by
  rw [binomPMF_def]; have : 0 ≤ 1 - p := sub_nonneg.mpr hp1; positivity

/-- The binomial probabilities `binomPMF L p k` over `k ∈ {0, …, L}` sum to `1`. -/
@[simp, grind =]
theorem sum_binomPMF_eq_one (L : ℕ) (p : ℝ) :
    ∑ k ∈ Finset.range (L + 1), binomPMF L p k = 1 := by
  rw [show ∑ k ∈ Finset.range (L + 1), binomPMF L p k = (p + (1 - p)) ^ L by
    rw [add_pow]; exact Finset.sum_congr rfl fun k _ ↦ by rw [binomPMF_def]; ring,
    add_sub_cancel, one_pow]

/-- The expected value of a $\mathrm{Binomial}(L, p)$ distribution is $L p$. -/
@[simp]
theorem sum_mul_binomPMF_eq (L : ℕ) (p : ℝ) :
    ∑ k ∈ Finset.range (L + 1), (k : ℝ) * binomPMF L p k = (L : ℝ) * p := by
  cases L with
  | zero => simp [binomPMF_def]
  | succ m =>
    rw [Finset.sum_range_succ']; simp only [Nat.cast_zero, zero_mul, add_zero]
    have hterm (k : ℕ) (_ : k ∈ Finset.range (m + 1)) :
        ((k + 1 : ℕ) : ℝ) * binomPMF (m + 1) p (k + 1) =
          ((m + 1 : ℕ) : ℝ) * p * binomPMF m p k := by
      have hchoose : (((m + 1).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ)) =
          ((m + 1 : ℕ) : ℝ) * (m.choose k : ℝ) := by
        exact_mod_cast (Nat.add_one_mul_choose_eq m k).symm
      rw [binomPMF_def, binomPMF_def, Nat.succ_sub_succ_eq_sub, pow_succ]
      calc ((k + 1 : ℕ) : ℝ) * (((m + 1).choose (k + 1) : ℝ) * (p ^ k * p) * (1 - p) ^ (m - k))
          = (((m + 1).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ)) *
              (p * (p ^ k * (1 - p) ^ (m - k))) := by ring
        _ = ((m + 1 : ℕ) * p) * ((m.choose k : ℝ) * p ^ k * (1 - p) ^ (m - k)) := by
              rw [hchoose]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_binomPMF_eq_one, mul_one]

/-- Moment generating function identity for the binomial distribution:
$\sum_{k=0}^L e^{\lambda k} \binom{L}{k} p^k (1 - p)^{L - k} = (1 - p + p e^\lambda)^L$. -/
theorem sum_exp_mul_binomPMF (L : ℕ) (p lam : ℝ) :
    ∑ k ∈ Finset.range (L + 1), Real.exp (lam * (k : ℝ)) * binomPMF L p k =
      (1 - p + p * Real.exp lam) ^ L := by
  rw [show 1 - p + p * Real.exp lam = p * Real.exp lam + (1 - p) by ring, add_pow]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [binomPMF_def, mul_comm lam (k : ℝ), Real.exp_nat_mul, mul_pow]; ring

/-- Exponential upper bound on the binomial moment generating function: for `p ∈ [0, 1]`,
$(1 - p + p e^\lambda)^L \le \exp(L p (e^\lambda - 1))$. -/
theorem mgf_binomPMF_le_exp {L : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (lam : ℝ) :
    (1 - p + p * Real.exp lam) ^ L ≤ Real.exp ((L : ℝ) * p * (Real.exp lam - 1)) := by
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have hbase_le : 1 - p + p * Real.exp lam ≤ Real.exp (p * (Real.exp lam - 1)) :=
    (by ring : 1 - p + p * Real.exp lam = p * (Real.exp lam - 1) + 1).trans_le
      (Real.add_one_le_exp _)
  exact (pow_le_pow_left₀ (by positivity) hbase_le L).trans_eq
    (by rw [← Real.exp_nat_mul]; ring_nf)

private lemma chernoff_binom_filter_le {L : ℕ} {p t : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hμ : 0 < (L : ℝ) * p) (ht : 0 < t) (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ k : ℕ, P k → Real.log (t / ((L : ℝ) * p)) * t ≤
      Real.log (t / ((L : ℝ) * p)) * (k : ℝ)) :
    ∑ k ∈ (Finset.range (L + 1)).filter P, binomPMF L p k ≤
      Real.exp (-((L : ℝ) * p)) * (Real.exp 1 * ((L : ℝ) * p) / t) ^ t := by
  set μ : ℝ := (L : ℝ) * p; set lam : ℝ := Real.log (t / μ)
  have hterm (k : ℕ) (hk : k ∈ (Finset.range (L + 1)).filter P) :
      binomPMF L p k ≤ Real.exp (-(lam * t)) * (Real.exp (lam * (k : ℝ)) * binomPMF L p k) := by
    have hPk : lam * t ≤ lam * (k : ℝ) := hP k (Finset.mem_filter.mp hk).2
    have hexp : 1 ≤ Real.exp (-(lam * t)) * Real.exp (lam * (k : ℝ)) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
    refine (one_mul (binomPMF L p k)).symm.trans_le ?_
    exact (mul_le_mul_of_nonneg_right hexp (binomPMF_nonneg hp0 hp1 k)).trans_eq (by ring)
  have hsum_le : ∑ k ∈ (Finset.range (L + 1)).filter P, binomPMF L p k ≤
      Real.exp (-(lam * t)) *
        ∑ k ∈ Finset.range (L + 1), Real.exp (lam * (k : ℝ)) * binomPMF L p k := by
    refine (Finset.sum_le_sum hterm).trans ?_; rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ ↦
        mul_nonneg (Real.exp_nonneg _) (binomPMF_nonneg hp0 hp1 k)) (Real.exp_nonneg _)
  have hmgf : Real.exp (-(lam * t)) *
        ∑ k ∈ Finset.range (L + 1), Real.exp (lam * (k : ℝ)) * binomPMF L p k ≤
      Real.exp (-(lam * t)) * Real.exp (μ * (Real.exp lam - 1)) := by
    rw [sum_exp_mul_binomPMF]
    exact mul_le_mul_of_nonneg_left (mgf_binomPMF_le_exp hp0 hp1 lam) (Real.exp_nonneg _)
  have h_eq : Real.exp (-(lam * t)) * Real.exp (μ * (Real.exp lam - 1)) =
      Real.exp (-μ) * (Real.exp 1 * μ / t) ^ t := by
    have hlog_id : 1 - lam = Real.log (Real.exp 1 * μ / t) := by
      rw [Real.log_div (mul_ne_zero (Real.exp_ne_zero 1) hμ.ne') ht.ne',
        Real.log_mul (Real.exp_ne_zero 1) hμ.ne', Real.log_exp,
        show lam = Real.log t - Real.log μ from Real.log_div ht.ne' hμ.ne']; ring
    have hbase_pos : 0 < Real.exp 1 * μ / t := by
      have : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1; positivity
    rw [← Real.exp_add, Real.exp_log (div_pos ht hμ),
      show μ * (t / μ - 1) = t - μ by have : μ ≠ 0 := hμ.ne'; field_simp,
      Real.rpow_def_of_pos hbase_pos, ← Real.exp_add, ← hlog_id]; congr 1; ring
  exact hsum_le.trans (hmgf.trans_eq h_eq)

/-- Multiplicative binomial Chernoff upper tail bound: for `p ∈ [0, 1]`, $\mu = L p > 0$, and
$t \ge \mu$, $\sum_{k \ge t} \binom{L}{k} p^k (1 - p)^{L - k} \le e^{-\mu} (e \mu / t)^t$. -/
theorem chernoff_binom_ge {L : ℕ} {p t : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hμ : 0 < (L : ℝ) * p) (ht : (L : ℝ) * p ≤ t) :
    ∑ k ∈ (Finset.range (L + 1)).filter (fun k : ℕ ↦ t ≤ (k : ℝ)), binomPMF L p k ≤
      Real.exp (-((L : ℝ) * p)) * (Real.exp 1 * ((L : ℝ) * p) / t) ^ t :=
  chernoff_binom_filter_le hp0 hp1 hμ (hμ.trans_le ht) (fun k : ℕ ↦ t ≤ (k : ℝ)) fun _ hk ↦
    mul_le_mul_of_nonneg_left hk (Real.log_nonneg ((one_le_div hμ).mpr ht))

/-- Multiplicative binomial Chernoff lower tail bound: for `p ∈ [0, 1]`, $\mu = L p > 0$, and
$t \in (0, \mu]$, $\sum_{k \le t} \binom{L}{k} p^k (1 - p)^{L - k} \le e^{-\mu} (e \mu / t)^t$. -/
theorem chernoff_binom_le {L : ℕ} {p t : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ht0 : 0 < t) (ht : t ≤ (L : ℝ) * p) :
    ∑ k ∈ (Finset.range (L + 1)).filter (fun k : ℕ ↦ (k : ℝ) ≤ t), binomPMF L p k ≤
      Real.exp (-((L : ℝ) * p)) * (Real.exp 1 * ((L : ℝ) * p) / t) ^ t := by
  have hμ : 0 < (L : ℝ) * p := ht0.trans_le ht
  exact chernoff_binom_filter_le hp0 hp1 hμ ht0 (fun k : ℕ ↦ (k : ℝ) ≤ t) fun _ hk ↦
    mul_le_mul_of_nonpos_left hk
      (Real.log_nonpos (div_nonneg ht0.le hμ.le) ((div_le_one hμ).mpr ht))

end BinomialChernoff

section IIDBernoulliChernoff

private lemma exp_bernoulli_mgf_pointwise {x lam : ℝ} (hx : x = 0 ∨ x = 1) :
    Real.exp (lam * x) = 1 - x + x * Real.exp lam := by
  rcases hx with rfl | rfl <;> simp

private lemma integral_exp_bernoulli_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX_meas : Measurable X)
    (hX_val : ∀ ω, X ω = 0 ∨ X ω = 1) {p : ℝ} (hp : P.real {ω | X ω = 1} = p) (lam : ℝ) :
    Integrable (fun ω ↦ Real.exp (lam * X ω)) P ∧
      ∫ ω, Real.exp (lam * X ω) ∂P ≤ Real.exp (p * (Real.exp lam - 1)) := by
  let M : ℝ := max 1 (Real.exp lam)
  have hbound : ∀ ω, ‖Real.exp (lam * X ω)‖ ≤ M := fun ω ↦ by
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    rcases hX_val ω with h0 | h1
    · rw [h0, mul_zero, Real.exp_zero]; exact le_max_left _ _
    · rw [h1, mul_one]; exact le_max_right _ _
  have hint : Integrable (fun ω ↦ Real.exp (lam * X ω)) P :=
    (integrable_const M).mono'
      (Real.continuous_exp.measurable.comp (measurable_const.mul hX_meas)).aestronglyMeasurable
      (ae_of_all _ hbound)
  have hS_meas : MeasurableSet {ω | X ω = 1} := hX_meas (measurableSet_singleton 1)
  have hX_ind : X = {ω | X ω = 1}.indicator (1 : Ω → ℝ) := by
    funext ω
    rcases hX_val ω with h0 | h1
    · rw [Set.indicator_of_notMem (by simp [h0]), h0]
    · rw [Set.indicator_of_mem h1, h1, Pi.one_apply]
  have hint_X : Integrable X P := by
    rw [hX_ind]; exact (integrable_const (1 : ℝ)).indicator hS_meas
  have hint_EX : ∫ ω, X ω ∂P = p := by
    rw [hX_ind, integral_indicator_one hS_meas, hp]
  have hpt : (fun ω ↦ Real.exp (lam * X ω)) = fun ω ↦ 1 + (Real.exp lam - 1) * X ω := by
    funext ω; rw [exp_bernoulli_mgf_pointwise (hX_val ω)]; ring
  refine ⟨hint, ?_⟩
  rw [hpt, integral_add (integrable_const 1) (hint_X.const_mul _), integral_const, probReal_univ,
    one_smul, integral_const_mul, hint_EX]
  exact (by ring : 1 + (Real.exp lam - 1) * p = p * (Real.exp lam - 1) + 1).trans_le
    (Real.add_one_le_exp _)

private lemma chernoff_iid_bernoulli_core {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {L : ℕ} {X : Fin L → Ω → ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X P)
    (hX_val : ∀ i ω, X i ω = 0 ∨ X i ω = 1) {p : ℝ}
    (hp : ∀ i, P.real {ω | X i ω = 1} = p) {t : ℝ}
    (hμ : 0 < (L : ℝ) * p) (ht : 0 < t)
    (E : Set Ω) (hE_meas : MeasurableSet E)
    (hE : ∀ ω ∈ E, Real.log (t / ((L : ℝ) * p)) * t ≤
      Real.log (t / ((L : ℝ) * p)) * ∑ i : Fin L, X i ω) :
    P.real E ≤ Real.exp (-((L : ℝ) * p)) * (Real.exp 1 * ((L : ℝ) * p) / t) ^ t := by
  set μ : ℝ := (L : ℝ) * p
  set lam : ℝ := Real.log (t / μ)
  have hY_meas : ∀ i : Fin L, AEMeasurable (fun ω ↦ Real.exp (lam * X i ω)) P := fun i ↦
    (Real.continuous_exp.measurable.comp (measurable_const.mul (hX_meas i))).aemeasurable
  have hY_indep : iIndepFun (fun i ω ↦ Real.exp (lam * X i ω)) P :=
    hX_indep.comp (fun _ x ↦ Real.exp (lam * x))
      (fun _ ↦ Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))
  have hY_int : ∀ i : Fin L, Integrable (fun ω ↦ Real.exp (lam * X i ω)) P :=
    fun i ↦ (integral_exp_bernoulli_le (hX_meas i) (hX_val i) (hp i) lam).1
  let M : ℝ := max 1 (Real.exp lam)
  have hM_nonneg : 0 ≤ M := le_trans zero_le_one (le_max_left _ _)
  have hprod_meas : Measurable (fun ω ↦ ∏ i : Fin L, Real.exp (lam * X i ω)) :=
    Finset.measurable_prod Finset.univ fun i _ ↦
      Real.continuous_exp.measurable.comp (measurable_const.mul (hX_meas i))
  have hprod_int : Integrable (fun ω ↦ ∏ i : Fin L, Real.exp (lam * X i ω)) P := by
    refine (integrable_const (M ^ L)).mono' hprod_meas.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ ↦ Real.exp_nonneg _)]
    calc ∏ i : Fin L, Real.exp (lam * X i ω)
        ≤ ∏ _i : Fin L, M := by
          gcongr with i
          rcases hX_val i ω with h0 | h1
          · rw [h0, mul_zero, Real.exp_zero]; exact le_max_left _ _
          · rw [h1, mul_one]; exact le_max_right _ _
      _ = M ^ L := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hsum_eq_prod : (fun ω ↦ Real.exp (lam * ∑ i : Fin L, X i ω)) =
      fun ω ↦ ∏ i : Fin L, Real.exp (lam * X i ω) := by
    funext ω; rw [Finset.mul_sum, Real.exp_sum]
  have hexp_int : Integrable (fun ω ↦ Real.exp (lam * ∑ i : Fin L, X i ω)) P :=
    hsum_eq_prod ▸ hprod_int
  have hmgf_le : ∫ ω, Real.exp (lam * ∑ i : Fin L, X i ω) ∂P ≤
      Real.exp (μ * (Real.exp lam - 1)) := by
    rw [hsum_eq_prod]
    calc ∫ ω, (∏ i : Fin L, Real.exp (lam * X i ω)) ∂P
        = ∏ i : Fin L, ∫ ω, Real.exp (lam * X i ω) ∂P :=
          hY_indep.integral_fun_prod_eq_prod_integral fun i ↦ (hY_int i).aestronglyMeasurable
      _ ≤ ∏ _i : Fin L, Real.exp (p * (Real.exp lam - 1)) := by
          gcongr with i
          exact (integral_exp_bernoulli_le (hX_meas i) (hX_val i) (hp i) lam).2
      _ = Real.exp (μ * (Real.exp lam - 1)) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
          dsimp [μ]; ring_nf
  have hmarkov : Real.exp (lam * t) * P.real E ≤
      ∫ ω, Real.exp (lam * ∑ i : Fin L, X i ω) ∂P := by
    calc Real.exp (lam * t) * P.real E
        = ∫ ω, E.indicator (fun _ ↦ Real.exp (lam * t)) ω ∂P := by
          rw [integral_indicator_const _ hE_meas, smul_eq_mul, mul_comm]
      _ ≤ ∫ ω, Real.exp (lam * ∑ i : Fin L, X i ω) ∂P := by
          refine integral_mono ((integrable_const _).indicator hE_meas) hexp_int fun ω ↦ ?_
          by_cases hω : ω ∈ E
          · rw [Set.indicator_of_mem hω]; exact Real.exp_le_exp.mpr (hE ω hω)
          · rw [Set.indicator_of_notMem hω]; exact Real.exp_nonneg _
  have h1 : P.real E ≤ Real.exp (-(lam * t)) * Real.exp (μ * (Real.exp lam - 1)) := by
    calc P.real E
        = Real.exp (-(lam * t)) * (Real.exp (lam * t) * P.real E) := by
          rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      _ ≤ Real.exp (-(lam * t)) * Real.exp (μ * (Real.exp lam - 1)) :=
          mul_le_mul_of_nonneg_left (hmarkov.trans hmgf_le) (Real.exp_nonneg _)
  have h_eq : Real.exp (-(lam * t)) * Real.exp (μ * (Real.exp lam - 1)) =
      Real.exp (-μ) * (Real.exp 1 * μ / t) ^ t := by
    have hlog_id : 1 - lam = Real.log (Real.exp 1 * μ / t) := by
      rw [Real.log_div (mul_ne_zero (Real.exp_ne_zero 1) hμ.ne') ht.ne',
        Real.log_mul (Real.exp_ne_zero 1) hμ.ne', Real.log_exp,
        show lam = Real.log t - Real.log μ from Real.log_div ht.ne' hμ.ne']; ring
    have hbase_pos : 0 < Real.exp 1 * μ / t := by
      have : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1; positivity
    rw [← Real.exp_add, Real.exp_log (div_pos ht hμ),
      show μ * (t / μ - 1) = t - μ by have : μ ≠ 0 := hμ.ne'; field_simp,
      Real.rpow_def_of_pos hbase_pos, ← Real.exp_add, ← hlog_id]; congr 1; ring
  exact h1.trans_eq h_eq

/-- **Lemma 3 (`\label{lem_cher}`, eq. (681)): i.i.d. Bernoulli Chernoff upper tail bound**:
for i.i.d. `{0, 1}`-valued random variables `X₁, …, X_L` with parameter `p`, mean `μ = L * p > 0`,
and `t ≥ μ`, `P[∑ i, X i ≥ t] ≤ e^{-μ} (e μ / t)^t`. -/
theorem chernoff_iid_bernoulli_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {L : ℕ} {X : Fin L → Ω → ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X P)
    (hX_val : ∀ i ω, X i ω = 0 ∨ X i ω = 1) {p t : ℝ}
    (hp : ∀ i, P.real {ω | X i ω = 1} = p)
    (hμ : 0 < (L : ℝ) * p) (ht : (L : ℝ) * p ≤ t) :
    P.real {ω | t ≤ ∑ i : Fin L, X i ω} ≤
      Real.exp (-((L : ℝ) * p)) * (Real.exp 1 * ((L : ℝ) * p) / t) ^ t := by
  have hsum_meas : Measurable (fun ω ↦ ∑ i : Fin L, X i ω) :=
    Finset.measurable_sum Finset.univ fun i _ ↦ hX_meas i
  exact chernoff_iid_bernoulli_core hX_meas hX_indep hX_val hp hμ (hμ.trans_le ht)
    {ω | t ≤ ∑ i : Fin L, X i ω} (measurableSet_le measurable_const hsum_meas)
    fun _ hω ↦ mul_le_mul_of_nonneg_left hω (Real.log_nonneg ((one_le_div hμ).mpr ht))

/-- **Lemma 3 (`\label{lem_cher}`, eq. (685)): i.i.d. Bernoulli Chernoff lower tail bound**:
for i.i.d. `{0, 1}`-valued random variables `X₁, …, X_L` with parameter `p` and `0 < t ≤ L * p`,
`P[∑ i, X i ≤ t] ≤ e^{-μ} (e μ / t)^t` where `μ = L * p`. -/
theorem chernoff_iid_bernoulli_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {L : ℕ} {X : Fin L → Ω → ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X P)
    (hX_val : ∀ i ω, X i ω = 0 ∨ X i ω = 1) {p t : ℝ}
    (hp : ∀ i, P.real {ω | X i ω = 1} = p)
    (ht0 : 0 < t) (ht : t ≤ (L : ℝ) * p) :
    P.real {ω | ∑ i : Fin L, X i ω ≤ t} ≤
      Real.exp (-((L : ℝ) * p)) * (Real.exp 1 * ((L : ℝ) * p) / t) ^ t := by
  have hμ : 0 < (L : ℝ) * p := ht0.trans_le ht
  have hsum_meas : Measurable (fun ω ↦ ∑ i : Fin L, X i ω) :=
    Finset.measurable_sum Finset.univ fun i _ ↦ hX_meas i
  exact chernoff_iid_bernoulli_core hX_meas hX_indep hX_val hp hμ ht0
    {ω | ∑ i : Fin L, X i ω ≤ t} (measurableSet_le hsum_meas measurable_const)
    fun _ hω ↦ mul_le_mul_of_nonpos_left hω
      (Real.log_nonpos (div_nonneg ht0.le hμ.le) ((div_le_one hμ).mpr ht))

/-- Hit count `∑ j : Fin L, S.indicator 1 (ω j)` of `L` samples `ω : Fin L → α` in a set `S`. -/
def piHitCount {α : Type*} (L : ℕ) (S : Set α) (ω : Fin L → α) : ℝ :=
  ∑ j : Fin L, S.indicator (1 : α → ℝ) (ω j)

/-- Definitional unfolding of `piHitCount`. -/
theorem piHitCount_def {α : Type*} (L : ℕ) (S : Set α) (ω : Fin L → α) :
    piHitCount L S ω = ∑ j : Fin L, S.indicator (1 : α → ℝ) (ω j) := by
  rfl

/-- Chernoff upper tail bound for `piHitCount L S` under `Measure.pi (fun _ ↦ ν)`. -/
theorem chernoff_pi_hitCount_ge {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] {S : Set α} (hS : MeasurableSet S) {L : ℕ} {t : ℝ}
    (hμ : 0 < (L : ℝ) * ν.real S) (ht : (L : ℝ) * ν.real S ≤ t) :
    (Measure.pi fun _ : Fin L ↦ ν).real {ω | t ≤ piHitCount L S ω} ≤
      Real.exp (-((L : ℝ) * ν.real S)) * (Real.exp 1 * ((L : ℝ) * ν.real S) / t) ^ t := by
  let X : Fin L → (Fin L → α) → ℝ := fun j ω ↦ S.indicator (1 : α → ℝ) (ω j)
  have hX_meas : ∀ j, Measurable (X j) := fun j ↦
    (measurable_const.indicator hS).comp (measurable_pi_apply j)
  have hX_indep : iIndepFun X (Measure.pi fun _ : Fin L ↦ ν) :=
    (iIndepFun_pi fun _ ↦ measurable_id.aemeasurable).comp (fun _ ↦ S.indicator (1 : α → ℝ))
      (fun _ ↦ measurable_const.indicator hS)
  have hX_val : ∀ j ω, X j ω = 0 ∨ X j ω = 1 := fun j ω ↦ by
    by_cases h : ω j ∈ S
    · exact Or.inr (Set.indicator_of_mem h _)
    · exact Or.inl (Set.indicator_of_notMem h _)
  have hp : ∀ j : Fin L, (Measure.pi fun _ : Fin L ↦ ν).real {ω | X j ω = 1} = ν.real S :=
    fun j ↦ by
      have hpre : {ω : Fin L → α | X j ω = 1} = (Function.eval j) ⁻¹' S := by
        ext ω; by_cases h : ω j ∈ S <;> simp [X, h]
      rw [hpre, ← map_measureReal_apply (measurable_pi_apply j) hS,
        (measurePreserving_eval (fun _ : Fin L ↦ ν) j).map_eq]
  exact chernoff_iid_bernoulli_ge hX_meas hX_indep hX_val hp hμ ht

/-- Chernoff lower tail bound for `piHitCount L S` under `Measure.pi (fun _ ↦ ν)`. -/
theorem chernoff_pi_hitCount_le {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] {S : Set α} (hS : MeasurableSet S) {L : ℕ} {t : ℝ}
    (ht0 : 0 < t) (ht : t ≤ (L : ℝ) * ν.real S) :
    (Measure.pi fun _ : Fin L ↦ ν).real {ω | piHitCount L S ω ≤ t} ≤
      Real.exp (-((L : ℝ) * ν.real S)) * (Real.exp 1 * ((L : ℝ) * ν.real S) / t) ^ t := by
  let X : Fin L → (Fin L → α) → ℝ := fun j ω ↦ S.indicator (1 : α → ℝ) (ω j)
  have hX_meas : ∀ j, Measurable (X j) := fun j ↦
    (measurable_const.indicator hS).comp (measurable_pi_apply j)
  have hX_indep : iIndepFun X (Measure.pi fun _ : Fin L ↦ ν) :=
    (iIndepFun_pi fun _ ↦ measurable_id.aemeasurable).comp (fun _ ↦ S.indicator (1 : α → ℝ))
      (fun _ ↦ measurable_const.indicator hS)
  have hX_val : ∀ j ω, X j ω = 0 ∨ X j ω = 1 := fun j ω ↦ by
    by_cases h : ω j ∈ S
    · exact Or.inr (Set.indicator_of_mem h _)
    · exact Or.inl (Set.indicator_of_notMem h _)
  have hp : ∀ j : Fin L, (Measure.pi fun _ : Fin L ↦ ν).real {ω | X j ω = 1} = ν.real S :=
    fun j ↦ by
      have hpre : {ω : Fin L → α | X j ω = 1} = (Function.eval j) ⁻¹' S := by
        ext ω; by_cases h : ω j ∈ S <;> simp [X, h]
      rw [hpre, ← map_measureReal_apply (measurable_pi_apply j) hS,
        (measurePreserving_eval (fun _ : Fin L ↦ ν) j).map_eq]
  exact chernoff_iid_bernoulli_le hX_meas hX_indep hX_val hp ht0 ht

end IIDBernoulliChernoff

end Papers.arxiv_2604_14061

end
