module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martijn Gösgens, Bart P. G. van Parys,
   Bert Zwart, "Large and Moderate Deviations for Conservative Tail-Index Estimation",
   arXiv:2609.31127v1, https://arxiv.org/abs/2609.31127v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_31127.MainHillBounds
public import Papers.arxiv_2609_31127.SecondOrderRV

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.Variance
import TauCeti.Data.Fin.Tuple.OrderStatistic
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Shared Second-Order Bounds, Chernoff, and Tilting Machinery for `ρ = 0`

Formalizes the rewritten de Haan–Ferreira second-order bounds at $\rho = 0$
(`\label{eq:haan-soc-rewritten}`, `\label{eq:haan-soc-rewritten-upper}`) and the shared
Rényi-spacing Chernoff, exponential-tilting, and truncation-cutoff lemmas supporting both tails of
`\label{thm:hill-rho0}` from Martijn Gösgens, Bart P. G. van Parys, and Bert Zwart,
*Large and Moderate Deviations for Conservative Tail-Index Estimation* (`arXiv:2609.31127`), under
standard Lean axioms.

## Main declarations

* `lem_haan_soc_rewritten_lower`, `lem_haan_soc_rewritten_upper`: rewritten de Haan–Ferreira
  second-order bounds at $\rho = 0$ (`\label{eq:haan-soc-rewritten}`,
  `\label{eq:haan-soc-rewritten-upper}`).
* `cond_hill_chernoff_le`, `scalePrefix`, `prob_ge_tilted_mul`,
  `liminf_log_div_ge_neg_one_of_tilting`: universal Chernoff–Tonelli upper-bound and
  exponential-tilting lower-bound machinery on Rényi spacings.
* `rho0Cutoff`, `rho0Cutoff_props`, `astar_comp_div_rpow_tendsto_zero`,
  `liminf_renyiOrderDec_lt_gt_one`, `isRegularlyVarying_of_soc`: truncation cutoff and
  asymptotic setup for $\rho = 0$.

## Source correspondence

Corresponds to `body.tex`: L924–975, L1023–1065, L1087–1133
(`\label{eq:haan-soc-rewritten}`, `\label{eq:haan-soc-rewritten-upper}`, and shared proof steps of
`\label{thm:hill-rho0}`).

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology TauCeti.Probability
open scoped ENNReal NNReal BigOperators Asymptotics

namespace Papers.arxiv_2609_31127

/-! ### 1. Rewritten Second-Order Bounds at `ρ = 0` -/

/-- Lower rewritten de Haan–Ferreira second-order bound at $\rho = 0$
(`\label{eq:haan-soc-rewritten}`). -/
theorem lem_haan_soc_rewritten_lower {U A₀ : ℝ → ℝ} {α ε δ t y : ℝ}
    (hα : 0 < α) (hA₀ : A₀ t ≠ 0) (hy : 0 ≤ y) (hδ : 0 < δ)
    (hhaan : |((U (t * Real.exp y) / U t - (Real.exp y) ^ (1 / α)) / A₀ t) -
        (Real.exp y) ^ (1 / α) * secondOrderKernel 0 (Real.exp y)| ≤
      ε * (Real.exp y) ^ (1 / α + 0) * max ((Real.exp y) ^ δ) ((Real.exp y) ^ (-δ)))
    (hlt : (ε * Real.exp (δ * y) + y) * |A₀ t| < 1) :
    y + α * Real.log (1 - (ε * Real.exp (δ * y) + y) * |A₀ t|) ≤
      α * Real.log (U (t * Real.exp y) / U t) := by
  have hexp1 : 1 ≤ Real.exp y := Real.one_le_exp hy
  have hrpow : (Real.exp y) ^ (1 / α) = Real.exp (y / α) := by
    rw [← Real.exp_mul]; congr 1; ring
  have hmax : max ((Real.exp y) ^ δ) ((Real.exp y) ^ (-δ)) = Real.exp (δ * y) := by
    rw [Asymptotics.max_rpow_eq_of_one_le hexp1 hδ, ← Real.exp_mul, mul_comm]
  rw [add_zero, hrpow, hmax, secondOrderKernel_zero, Real.log_exp] at hhaan
  have hmul : |U (t * Real.exp y) / U t - Real.exp (y / α) - A₀ t * Real.exp (y / α) * y| ≤
      ε * Real.exp (y / α) * Real.exp (δ * y) * |A₀ t| := by
    calc |U (t * Real.exp y) / U t - Real.exp (y / α) - A₀ t * Real.exp (y / α) * y|
        = |(((U (t * Real.exp y) / U t - Real.exp (y / α)) / A₀ t) -
            Real.exp (y / α) * y) * A₀ t| := by congr 1; field_simp [hA₀]
      _ = |((U (t * Real.exp y) / U t - Real.exp (y / α)) / A₀ t) - Real.exp (y / α) * y| *
            |A₀ t| := abs_mul _ _
      _ ≤ ε * Real.exp (y / α) * Real.exp (δ * y) * |A₀ t| :=
            mul_le_mul_of_nonneg_right hhaan (abs_nonneg _)
  have hker : |A₀ t * Real.exp (y / α) * y| = Real.exp (y / α) * y * |A₀ t| := by
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg hy]; ring
  have hdiff : |U (t * Real.exp y) / U t - Real.exp (y / α)| ≤
      Real.exp (y / α) * ((ε * Real.exp (δ * y) + y) * |A₀ t|) := by
    calc |U (t * Real.exp y) / U t - Real.exp (y / α)|
        ≤ |U (t * Real.exp y) / U t - Real.exp (y / α) - A₀ t * Real.exp (y / α) * y| +
            |A₀ t * Real.exp (y / α) * y| := by
          simpa using abs_sub_le (U (t * Real.exp y) / U t - Real.exp (y / α))
            (A₀ t * Real.exp (y / α) * y) 0
      _ ≤ ε * Real.exp (y / α) * Real.exp (δ * y) * |A₀ t| + Real.exp (y / α) * y * |A₀ t| :=
            add_le_add hmul hker.le
      _ = Real.exp (y / α) * ((ε * Real.exp (δ * y) + y) * |A₀ t|) := by ring
  have hlow : Real.exp (y / α) * (1 - (ε * Real.exp (δ * y) + y) * |A₀ t|) ≤
      U (t * Real.exp y) / U t := by
    linarith [(abs_le.mp hdiff).1]
  have h1m_pos : 0 < 1 - (ε * Real.exp (δ * y) + y) * |A₀ t| := sub_pos.mpr hlt
  have hlog := Real.log_le_log (mul_pos (Real.exp_pos _) h1m_pos) hlow
  rw [Real.log_mul (Real.exp_pos _).ne' h1m_pos.ne', Real.log_exp] at hlog
  have hmulα := mul_le_mul_of_nonneg_left hlog hα.le
  rw [mul_add, mul_div_cancel₀ _ hα.ne'] at hmulα
  exact hmulα

/-- Upper rewritten de Haan–Ferreira second-order bound at $\rho = 0$
(`\label{eq:haan-soc-rewritten-upper}`). -/
theorem lem_haan_soc_rewritten_upper {U A₀ : ℝ → ℝ} {α ε δ t y : ℝ}
    (hα : 0 < α) (hA₀ : A₀ t ≠ 0) (hε : 0 ≤ ε) (hy : 0 ≤ y) (hδ : 0 < δ)
    (hUpos : 0 < U (t * Real.exp y) / U t) (hA_le : |A₀ t| ≤ astar A₀ t)
    (hhaan : |((U (t * Real.exp y) / U t - (Real.exp y) ^ (1 / α)) / A₀ t) -
        (Real.exp y) ^ (1 / α) * secondOrderKernel 0 (Real.exp y)| ≤
      ε * (Real.exp y) ^ (1 / α + 0) * max ((Real.exp y) ^ δ) ((Real.exp y) ^ (-δ))) :
    α * Real.log (U (t * Real.exp y) / U t) - y ≤
        α * Real.log (1 + y * astar A₀ t + ε * astar A₀ t * Real.exp (δ * y)) ∧
      α * Real.log (1 + y * astar A₀ t + ε * astar A₀ t * Real.exp (δ * y)) ≤
        α * y * astar A₀ t + α * ε * astar A₀ t * Real.exp (δ * y) := by
  have hexp1 : 1 ≤ Real.exp y := Real.one_le_exp hy
  have hrpow : (Real.exp y) ^ (1 / α) = Real.exp (y / α) := by
    rw [← Real.exp_mul]; congr 1; ring
  have hmax : max ((Real.exp y) ^ δ) ((Real.exp y) ^ (-δ)) = Real.exp (δ * y) := by
    rw [Asymptotics.max_rpow_eq_of_one_le hexp1 hδ, ← Real.exp_mul, mul_comm]
  rw [add_zero, hrpow, hmax, secondOrderKernel_zero, Real.log_exp] at hhaan
  have hmul : |U (t * Real.exp y) / U t - Real.exp (y / α) - A₀ t * Real.exp (y / α) * y| ≤
      ε * Real.exp (y / α) * Real.exp (δ * y) * |A₀ t| := by
    calc |U (t * Real.exp y) / U t - Real.exp (y / α) - A₀ t * Real.exp (y / α) * y|
        = |(((U (t * Real.exp y) / U t - Real.exp (y / α)) / A₀ t) -
            Real.exp (y / α) * y) * A₀ t| := by congr 1; field_simp [hA₀]
      _ = |((U (t * Real.exp y) / U t - Real.exp (y / α)) / A₀ t) - Real.exp (y / α) * y| *
            |A₀ t| := abs_mul _ _
      _ ≤ ε * Real.exp (y / α) * Real.exp (δ * y) * |A₀ t| :=
            mul_le_mul_of_nonneg_right hhaan (abs_nonneg _)
  have hker : |A₀ t * Real.exp (y / α) * y| = Real.exp (y / α) * y * |A₀ t| := by
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg hy]; ring
  have hdiff : |U (t * Real.exp y) / U t - Real.exp (y / α)| ≤
      Real.exp (y / α) * ((ε * Real.exp (δ * y) + y) * |A₀ t|) := by
    calc |U (t * Real.exp y) / U t - Real.exp (y / α)|
        ≤ |U (t * Real.exp y) / U t - Real.exp (y / α) - A₀ t * Real.exp (y / α) * y| +
            |A₀ t * Real.exp (y / α) * y| := by
          simpa using abs_sub_le (U (t * Real.exp y) / U t - Real.exp (y / α))
            (A₀ t * Real.exp (y / α) * y) 0
      _ ≤ ε * Real.exp (y / α) * Real.exp (δ * y) * |A₀ t| + Real.exp (y / α) * y * |A₀ t| :=
            add_le_add hmul hker.le
      _ = Real.exp (y / α) * ((ε * Real.exp (δ * y) + y) * |A₀ t|) := by ring
  have hast_nn : 0 ≤ astar A₀ t := (abs_nonneg _).trans hA_le
  have hterm_nn : 0 ≤ y * astar A₀ t + ε * astar A₀ t * Real.exp (δ * y) := by positivity
  have hup : U (t * Real.exp y) / U t ≤
      Real.exp (y / α) * (1 + y * astar A₀ t + ε * astar A₀ t * Real.exp (δ * y)) := by
    have h1 : U (t * Real.exp y) / U t ≤
        Real.exp (y / α) * (1 + (ε * Real.exp (δ * y) + y) * |A₀ t|) := by
      linarith [(abs_le.mp hdiff).2]
    have h2 : (ε * Real.exp (δ * y) + y) * |A₀ t| ≤
        y * astar A₀ t + ε * astar A₀ t * Real.exp (δ * y) := by
      have h3 := mul_le_mul_of_nonneg_left hA_le (by positivity : 0 ≤ ε * Real.exp (δ * y) + y)
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le)
  have harg_pos : 0 < 1 + y * astar A₀ t + ε * astar A₀ t * Real.exp (δ * y) := by linarith
  constructor
  · have hlog := Real.log_le_log hUpos hup
    rw [Real.log_mul (Real.exp_pos _).ne' harg_pos.ne', Real.log_exp] at hlog
    have hmulα := mul_le_mul_of_nonneg_left hlog hα.le
    rw [mul_add, mul_div_cancel₀ _ hα.ne'] at hmulα
    linarith
  · have hlog_le := Real.log_le_sub_one_of_pos harg_pos
    have hmulα := mul_le_mul_of_nonneg_left hlog_le hα.le
    linarith

/-! ### 2. Rényi Order-Statistic Symmetry and Chernoff–Tonelli Bound -/

/-- Permutation invariance of products over decreasing order statistics. -/
lemma prod_decOrderStatFin_eq_prod {M : Type*} [CommMonoid M] {m : ℕ}
    (z : Fin m → ℝ) (f : ℝ → M) :
    (∏ i : Fin m, f (decOrderStatFin z (i.1 + 1))) = ∏ i : Fin m, f (z i) := by
  let e : Fin m ≃ Fin m := Fin.revPerm.trans (Tuple.sort z)
  have heq : ∀ i : Fin m, decOrderStatFin z (i.1 + 1) = z (e i) := fun i ↦ by
    rw [decOrderStatFin_of_mem z (Nat.succ_le_succ (Nat.zero_le _)) i.2,
      TauCeti.orderStatistic_def]
    rfl
  simp_rw [heq]
  exact Equiv.prod_comp e (fun j ↦ f (z j))

/-- Permutation invariance of sums over decreasing order statistics. -/
lemma sum_comp_decOrderStatFin_eq_sum {M : Type*} [AddCommMonoid M] {m : ℕ}
    (z : Fin m → ℝ) (f : ℝ → M) :
    (∑ i : Fin m, f (decOrderStatFin z (i.1 + 1))) = ∑ i : Fin m, f (z i) := by
  let e : Fin m ≃ Fin m := Fin.revPerm.trans (Tuple.sort z)
  have heq : ∀ i : Fin m, decOrderStatFin z (i.1 + 1) = z (e i) := fun i ↦ by
    rw [decOrderStatFin_of_mem z (Nat.succ_le_succ (Nat.zero_le _)) i.2,
      TauCeti.orderStatistic_def]
    rfl
  simp_rw [heq]
  exact Equiv.sum_comp e (fun j ↦ f (z j))

/-- Almost all coordinates under `Measure.pi (fun _ : Fin n ↦ expMeasure 1)` are positive. -/
lemma ae_pos_pi_expMeasure_rho0 (n : ℕ) :
    ∀ᵐ δ ∂(Measure.pi fun _ : Fin n ↦ expMeasure 1), ∀ j : Fin n, 0 < δ j := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  exact ae_all_iff.mpr fun j ↦
    (Measure.tendsto_eval_ae_ae (i := j)).eventually (ae_pos_expMeasure 1)

/-- Expressing `k * renyiHillStat` as a sum over the `k - 1` upper Rényi differences. -/
lemma renyiHillStat_eq_sum_diff {U : ℝ → ℝ} (hU_pos : ∀ t > (1 : ℝ), 0 < U t)
    {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) {δ : Fin n → ℝ} (hδ : ∀ j : Fin n, 0 < δ j) :
    (k : ℝ) * renyiHillStat (tailRestrict U) n k δ =
      ∑ i : Fin (k - 1),
        Real.log (tailRestrict U (Real.exp (renyiOrderDec n δ k +
            (renyiOrderDec n δ (i.1 + 1) - renyiOrderDec n δ k))) /
          tailRestrict U (Real.exp (renyiOrderDec n δ k))) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hEk_pos : 0 < renyiOrderDec n δ k := by
    rw [renyiOrderDec_def]
    have h1 := Finset.single_le_sum
      (f := fun j : Fin n ↦ if k ≤ j.1 + 1 then δ j / ((j.1 : ℝ) + 1) else 0)
      (fun j _ ↦ by split_ifs <;> [exact div_nonneg (hδ j).le (by positivity); exact le_rfl])
      (Finset.mem_univ (⟨k - 1, by omega⟩ : Fin n))
    rw [ite_eq_left_iff.mpr (fun h ↦ (h (by dsimp only; omega)).elim)] at h1
    exact (div_pos (hδ ⟨k - 1, by omega⟩) (by positivity)).trans_le h1
  have hUk_pos : 0 < tailRestrict U (Real.exp (renyiOrderDec n δ k)) := by
    rw [tailRestrict_def, ite_eq_left_iff.mpr (fun h ↦ (h (Real.one_lt_exp_iff.mpr hEk_pos)).elim)]
    exact hU_pos _ (Real.one_lt_exp_iff.mpr hEk_pos)
  rw [renyiHillStat_apply, mul_inv_cancel_left₀ hk_ne]
  have hsplit : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp; omega), div_self hUk_pos.ne', Real.log_one, zero_add]
  refine Finset.sum_bij (fun i hi ↦ (⟨i - 1, by have := Finset.mem_Icc.mp hi; omega⟩ : Fin (k - 1)))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun a ha b hb h ↦ by
      have ha' := Finset.mem_Icc.mp ha; have hb' := Finset.mem_Icc.mp hb
      have hv : a - 1 = b - 1 := congrArg Fin.val h; omega)
    (fun j _ ↦ ⟨j.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by ext; simp⟩) fun i hi ↦ ?_
  have hi' := Finset.mem_Icc.mp hi
  have hsub : i - 1 + 1 = i := Nat.sub_add_cancel hi'.1
  simp only [hsub, add_sub_cancel]

/-- Universal Chernoff–Tonelli bound for `cond μE G A` via Rényi independence and order-statistic
permutation symmetry, supporting both lower-tail (`c < 0`) and upper-tail (`c > 0`) bounds. -/
lemma cond_hill_chernoff_le {U : ℝ → ℝ} {α b c thresh : ℝ} {n k : ℕ}
    (hU_pos : ∀ t > (1 : ℝ), 0 < U t) (hU_mono : MonotoneOn U (Set.Ioi 1))
    (hk : 2 ≤ k) (hkn : k ≤ n) (H : ℝ≥0∞)
    {A : Set (Fin n → ℝ)} (hA : MeasurableSet A)
    (hG_pos : (Measure.pi fun _ : Fin n ↦ expMeasure 1)
      {δ : Fin n → ℝ | b ≤ renyiOrderDec n δ k} ≠ 0)
    (hA_imp : ∀ δ : Fin n → ℝ, (∀ j, 0 < δ j) → b ≤ renyiOrderDec n δ k → δ ∈ A →
      thresh ≤ c * (k : ℝ) * α * renyiHillStat (tailRestrict U) n k δ)
    (hH : ∀ u ≥ b,
      ∫⁻ y, ENNReal.ofReal (Real.exp (c * α *
        Real.log (tailRestrict U (Real.exp (u + y)) / tailRestrict U (Real.exp u))))
          ∂(expMeasure 1) ≤ H) :
    cond (Measure.pi fun _ : Fin n ↦ expMeasure 1)
        {δ : Fin n → ℝ | b ≤ renyiOrderDec n δ k} A ≤
      ENNReal.ofReal (Real.exp (-thresh)) * H ^ (k - 1) := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let μE : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ expMeasure 1
  let G : Set (Fin n → ℝ) := {δ : Fin n → ℝ | b ≤ renyiOrderDec n δ k}
  have hG_meas : MeasurableSet G :=
    measurableSet_le measurable_const (measurable_renyiOrderDec n k)
  let φ : ℝ → ℝ → ℝ≥0∞ := fun u y ↦
    ENNReal.ofReal (Real.exp (c * α *
      Real.log (tailRestrict U (Real.exp (u + y)) / tailRestrict U (Real.exp u))))
  have hφ_meas : Measurable (Function.uncurry φ) := by
    have htr := measurable_tailRestrict hU_mono
    refine ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_const.mul (Real.measurable_log.comp ?_)))
    exact (htr.comp (Real.measurable_exp.comp (measurable_fst.add measurable_snd))).div
      (htr.comp (Real.measurable_exp.comp measurable_fst))
  let Y : (Fin n → ℝ) → (Fin (k - 1) → ℝ) := fun δ i ↦
    renyiOrderDec n δ (i.1 + 1) - renyiOrderDec n δ k
  let Ek : (Fin n → ℝ) → ℝ := fun δ ↦ renyiOrderDec n δ k
  have hY_meas : Measurable Y :=
    measurable_pi_iff.mpr fun i ↦ (measurable_renyiOrderDec n (i.1 + 1)).sub
      (measurable_renyiOrderDec n k)
  have hEk_meas : Measurable Ek := measurable_renyiOrderDec n k
  let Φ : (Fin (k - 1) → ℝ) × ℝ → ℝ≥0∞ := fun p ↦ ∏ i : Fin (k - 1), φ p.2 (p.1 i)
  have hΦ_meas : Measurable Φ := Finset.measurable_prod Finset.univ fun i _ ↦
    hφ_meas.comp (measurable_snd.prodMk ((measurable_pi_apply i).comp measurable_fst))
  have hmarkov : ENNReal.ofReal (Real.exp thresh) * μE (G ∩ A) ≤
      ∫⁻ δ in G, Φ (Y δ, Ek δ) ∂μE := by
    calc ENNReal.ofReal (Real.exp thresh) * μE (G ∩ A)
        = ∫⁻ _ in G ∩ A, ENNReal.ofReal (Real.exp thresh) ∂μE := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ δ in G ∩ A, Φ (Y δ, Ek δ) ∂μE := by
          refine setLIntegral_mono_ae' (hG_meas.inter hA) ?_
          filter_upwards [ae_pos_pi_expMeasure_rho0 n] with δ hδ hδGA
          have hth := hA_imp δ hδ hδGA.1 hδGA.2
          have hsum := renyiHillStat_eq_sum_diff hU_pos hk hkn hδ
          have hexp_eq : Real.exp (c * (k : ℝ) * α * renyiHillStat (tailRestrict U) n k δ) =
              ∏ i : Fin (k - 1), Real.exp (c * α *
                Real.log (tailRestrict U (Real.exp (Ek δ + Y δ i)) /
                  tailRestrict U (Real.exp (Ek δ)))) := by
            rw [show c * (k : ℝ) * α * renyiHillStat (tailRestrict U) n k δ =
              c * α * ((k : ℝ) * renyiHillStat (tailRestrict U) n k δ) by ring, hsum,
              Finset.mul_sum, Real.exp_sum]
          have hΦ_eq : Φ (Y δ, Ek δ) =
              ENNReal.ofReal (Real.exp (c * (k : ℝ) * α *
                renyiHillStat (tailRestrict U) n k δ)) := by
            rw [hexp_eq, ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ (Real.exp_pos _).le)]
          rw [hΦ_eq]
          exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hth)
      _ ≤ ∫⁻ δ in G, Φ (Y δ, Ek δ) ∂μE := lintegral_mono_set Set.inter_subset_left
  have hprod_eq : μE.map (fun δ ↦ (Y δ, Ek δ)) = (μE.map Y).prod (μE.map Ek) :=
    (indepFun_iff_map_prod_eq_prod_map_map hY_meas.aemeasurable hEk_meas.aemeasurable).mp
      (indepFun_renyiDiff_renyiOrderDec n k (by omega) hkn)
  have hG_pre : G = (fun δ ↦ (Y δ, Ek δ)) ⁻¹' (Set.univ ×ˢ Set.Ici b) := by
    ext δ; simp [G, Ek]
  have hint_eq : ∫⁻ δ in G, Φ (Y δ, Ek δ) ∂μE =
      ∫⁻ u in Set.Ici b, (∫⁻ y, ∏ i : Fin (k - 1), φ u (y i) ∂(μE.map Y)) ∂(μE.map Ek) := by
    rw [hG_pre, ← setLIntegral_map (MeasurableSet.univ.prod measurableSet_Ici) hΦ_meas
        (hY_meas.prodMk hEk_meas), hprod_eq, ← Measure.prod_restrict, Measure.restrict_univ]
    let _ : IsProbabilityMeasure (μE.map Y) :=
      (Measure.isProbabilityMeasure_map_iff hY_meas.aemeasurable).mpr inferInstance
    let _ : IsProbabilityMeasure (μE.map Ek) :=
      (Measure.isProbabilityMeasure_map_iff hEk_meas.aemeasurable).mpr inferInstance
    exact lintegral_prod_symm Φ hΦ_meas.aemeasurable
  have hinner : ∀ u ≥ b, ∫⁻ y, ∏ i : Fin (k - 1), φ u (y i) ∂(μE.map Y) ≤ H ^ (k - 1) := by
    intro u hu
    have hlaw := (hasLaw_renyiDiff_sub_orderStats n k (by omega) hkn).map_eq
    have hφu_meas : Measurable (φ u) := hφ_meas.comp (measurable_const.prodMk measurable_id)
    have hprod_meas : Measurable fun y : Fin (k - 1) → ℝ ↦ ∏ i : Fin (k - 1), φ u (y i) :=
      Finset.measurable_prod Finset.univ fun i _ ↦ hφu_meas.comp (measurable_pi_apply i)
    have hdec_meas : Measurable fun z : Fin (k - 1) → ℝ ↦ fun i : Fin (k - 1) ↦
        decOrderStatFin z (i.1 + 1) :=
      measurable_pi_iff.mpr fun i ↦ measurable_decOrderStatFin (k - 1) (i.1 + 1)
    rw [show μE.map Y = (Measure.pi fun _ : Fin (k - 1) ↦ expMeasure 1).map
        (fun z i ↦ decOrderStatFin z (i.1 + 1)) from hlaw,
      lintegral_map hprod_meas hdec_meas]
    simp_rw [prod_decOrderStatFin_eq_prod _ (φ u)]
    rw [TauCeti.lintegral_fintype_prod_eq_prod (fun _ : Fin (k - 1) ↦ expMeasure 1)
        (fun _ ↦ hφu_meas), Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_pow_left' (hH u hu) (k - 1)
  have hint_le : ∫⁻ δ in G, Φ (Y δ, Ek δ) ∂μE ≤ H ^ (k - 1) * μE G := by
    rw [hint_eq]
    calc ∫⁻ u in Set.Ici b, (∫⁻ y, ∏ i : Fin (k - 1), φ u (y i) ∂(μE.map Y)) ∂(μE.map Ek)
        ≤ ∫⁻ _ in Set.Ici b, H ^ (k - 1) ∂(μE.map Ek) :=
          setLIntegral_mono_ae' measurableSet_Ici (ae_of_all _ hinner)
      _ = H ^ (k - 1) * (μE.map Ek) (Set.Ici b) := by rw [setLIntegral_const]
      _ = H ^ (k - 1) * μE G := by rw [Measure.map_apply hEk_meas measurableSet_Ici]; rfl
  have h1 : ENNReal.ofReal (Real.exp thresh) * μE (G ∩ A) ≤ H ^ (k - 1) * μE G :=
    hmarkov.trans hint_le
  have h2 : μE (G ∩ A) ≤ ENNReal.ofReal (Real.exp (-thresh)) * H ^ (k - 1) * μE G := by
    have hmul : ENNReal.ofReal (Real.exp (-thresh)) *
        (ENNReal.ofReal (Real.exp thresh) * μE (G ∩ A)) ≤
        ENNReal.ofReal (Real.exp (-thresh)) * (H ^ (k - 1) * μE G) := by gcongr
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel,
      Real.exp_zero, ENNReal.ofReal_one, one_mul, ← mul_assoc] at hmul
    exact hmul
  rw [cond_apply hG_meas]
  calc (μE G)⁻¹ * μE (G ∩ A)
      ≤ (μE G)⁻¹ * (ENNReal.ofReal (Real.exp (-thresh)) * H ^ (k - 1) * μE G) := by gcongr
    _ = ENNReal.ofReal (Real.exp (-thresh)) * H ^ (k - 1) * ((μE G)⁻¹ * μE G) := by ring
    _ = ENNReal.ofReal (Real.exp (-thresh)) * H ^ (k - 1) := by
        rw [ENNReal.inv_mul_cancel hG_pos (measure_ne_top μE G), mul_one]

/-! ### 3. Exponential Tilting on Prefix Spacings -/

/-- Prefix scaling map multiplying the first `k - 1` exponential spacings by `m`. -/
def scalePrefix (n k : ℕ) (m : ℝ) (δ : Fin n → ℝ) (j : Fin n) : ℝ :=
  if j.1 < k - 1 then m * δ j else δ j

lemma scalePrefix_def (n k : ℕ) (m : ℝ) (δ : Fin n → ℝ) (j : Fin n) :
    scalePrefix n k m δ j = if j.1 < k - 1 then m * δ j else δ j := (rfl)

lemma measurable_scalePrefix (n k : ℕ) (m : ℝ) : Measurable (scalePrefix n k m) := by
  refine measurable_pi_iff.mpr fun j ↦ ?_
  have hfun : (fun δ : Fin n → ℝ ↦ scalePrefix n k m δ j) =
      fun δ ↦ if j.1 < k - 1 then m * δ j else δ j := funext fun δ ↦ scalePrefix_def n k m δ j
  rw [hfun]
  by_cases hj : j.1 < k - 1
  · simp only [ite_eq_left_iff.mpr fun h ↦ (h hj).elim]
    exact measurable_const.mul (measurable_pi_apply j)
  · simp only [ite_eq_right_iff.mpr fun h ↦ (hj h).elim]
    exact measurable_pi_apply j

lemma renyiOrderDec_scalePrefix_eq {n k : ℕ} (hk : 1 ≤ k) (m : ℝ) (δ : Fin n → ℝ) :
    renyiOrderDec n (scalePrefix n k m δ) k = renyiOrderDec n δ k := by
  rw [renyiOrderDec_def, renyiOrderDec_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h : k ≤ j.1 + 1
  · have hnot : ¬ j.1 < k - 1 := by omega
    simp only [ite_eq_left_iff.mpr fun hn ↦ (hn h).elim, scalePrefix_def,
      ite_eq_right_iff.mpr fun hy ↦ (hnot hy).elim]
  · simp only [ite_eq_right_iff.mpr fun hy ↦ (h hy).elim]

lemma renyiOrderDec_sub_scalePrefix {n k : ℕ} {i : ℕ} (hik : i ≤ k) (m : ℝ) (δ : Fin n → ℝ) :
    renyiOrderDec n (scalePrefix n k m δ) i - renyiOrderDec n (scalePrefix n k m δ) k =
      m * (renyiOrderDec n δ i - renyiOrderDec n δ k) := by
  rw [renyiOrderDec_sub_eq _ hik, renyiOrderDec_sub_eq _ hik, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h : i ≤ j.1 + 1 ∧ j.1 + 1 < k
  · have hlt : j.1 < k - 1 := by omega
    simp only [ite_eq_left_iff.mpr fun hn ↦ (hn h).elim, scalePrefix_def,
      ite_eq_left_iff.mpr fun hn ↦ (hn hlt).elim]
    ring
  · simp only [ite_eq_right_iff.mpr fun hy ↦ (h hy).elim, mul_zero]

lemma sum_prefix_scalePrefix (n k : ℕ) (m : ℝ) (δ : Fin n → ℝ) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < k - 1), scalePrefix n k m δ j) =
      m * ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < k - 1), δ j := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hlt : j.1 < k - 1 := (Finset.mem_filter.mp hj).2
  simp only [scalePrefix_def, ite_eq_left_iff.mpr fun hn ↦ (hn hlt).elim]

private lemma expMeasure_one_eq_withDensity_inv {m : ℝ} (hm : 0 < m) :
    expMeasure 1 = (expMeasure m⁻¹).withDensity
      (fun x ↦ ENNReal.ofReal (m * Real.exp ((m⁻¹ - 1) * x))) := by
  have hw_meas : Measurable fun x : ℝ ↦ ENNReal.ofReal (m * Real.exp ((m⁻¹ - 1) * x)) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul
      (Real.measurable_exp.comp (measurable_const.mul measurable_id)))
  have hpdf_meas : Measurable (exponentialPDF m⁻¹) := by
    have heq : exponentialPDF m⁻¹ = fun x ↦ ENNReal.ofReal (exponentialPDFReal m⁻¹ x) :=
      funext fun x ↦ rfl
    rw [heq]; exact (measurable_exponentialPDFReal m⁻¹).ennreal_ofReal
  rw [expMeasure_eq_withDensity 1, expMeasure_eq_withDensity m⁻¹,
    ← withDensity_mul _ hpdf_meas hw_meas]
  congr 1; funext x; simp only [Pi.mul_apply]
  by_cases hx : 0 ≤ x
  · rw [exponentialPDF_of_nonneg hx, exponentialPDF_of_nonneg hx,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    calc 1 * Real.exp (-(1 * x))
        = (m⁻¹ * m) * Real.exp (-(m⁻¹ * x) + (m⁻¹ - 1) * x) := by
          rw [inv_mul_cancel₀ hm.ne']; congr 2; ring
      _ = m⁻¹ * Real.exp (-(m⁻¹ * x)) * (m * Real.exp ((m⁻¹ - 1) * x)) := by
          rw [Real.exp_add]; ring
  · rw [exponentialPDF_of_neg (not_le.mp hx), exponentialPDF_of_neg (not_le.mp hx), zero_mul]

/-- Universal exponential-tilting lower bound on `Measure.pi (fun _ : Fin n ↦ expMeasure 1)`. -/
lemma prob_ge_tilted_mul {n k : ℕ} (hkn : k ≤ n) {m c : ℝ} (hm : 0 < m)
    {A L : Set (Fin n → ℝ)} (hA : MeasurableSet A) (hL_meas : MeasurableSet L)
    (hL : ∀ δ ∈ L, c ≤ (1 - m) * ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < k - 1), δ j) :
    ENNReal.ofReal (m ^ (k - 1) * Real.exp c) *
        (Measure.pi fun _ : Fin n ↦ expMeasure 1) (scalePrefix n k m ⁻¹' A ∩ L) ≤
      (Measure.pi fun _ : Fin n ↦ expMeasure 1) A := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let μE : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ expMeasure 1
  let r : Fin n → ℝ := fun j ↦ if j.1 < k - 1 then m⁻¹ else 1
  have hr_pos : ∀ j : Fin n, 0 < r j := fun j ↦ by
    dsimp only [r]; split_ifs; exacts [inv_pos.mpr hm, one_pos]
  let _ : ∀ j : Fin n, IsProbabilityMeasure (expMeasure (r j)) := fun j ↦
    isProbabilityMeasure_expMeasure (hr_pos j)
  let ν : Measure (Fin n → ℝ) := Measure.pi fun j : Fin n ↦ expMeasure (r j)
  let w : Fin n → ℝ → ℝ≥0∞ := fun j x ↦
    if j.1 < k - 1 then ENNReal.ofReal (m * Real.exp ((m⁻¹ - 1) * x)) else 1
  have hw_meas : ∀ j : Fin n, Measurable (w j) := fun j ↦ by
    dsimp only [w]; by_cases hj : j.1 < k - 1
    · simp only [ite_eq_left_iff.mpr fun h ↦ (h hj).elim]
      exact ENNReal.measurable_ofReal.comp (measurable_const.mul
        (Real.measurable_exp.comp (measurable_const.mul measurable_id)))
    · simp only [ite_eq_right_iff.mpr fun h ↦ (hj h).elim]; exact measurable_const
  have hw_eq : ∀ j : Fin n, (expMeasure (r j)).withDensity (w j) = expMeasure 1 := fun j ↦ by
    dsimp only [r, w]; split_ifs
    · exact (expMeasure_one_eq_withDensity_inv hm).symm
    · exact withDensity_one
  have hpi_wd : μE = ν.withDensity (fun x ↦ ∏ j : Fin n, w j (x j)) := by
    have h1 : (fun _ : Fin n ↦ expMeasure 1) =
        fun j : Fin n ↦ (expMeasure (r j)).withDensity (w j) := funext fun j ↦ (hw_eq j).symm
    have : ∀ j : Fin n, SigmaFinite ((expMeasure (r j)).withDensity (w j)) := fun j ↦ by
      rw [hw_eq j]; infer_instance
    rw [show μE = Measure.pi fun j : Fin n ↦ (expMeasure (r j)).withDensity (w j) from by
        dsimp only [μE]; rw [← h1]]
    exact TauCeti.pi_withDensity (fun j ↦ expMeasure (r j)) hw_meas
  have hν_map : μE.map (scalePrefix n k m) = ν := by
    let f : Fin n → ℝ → ℝ := fun j x ↦ if j.1 < k - 1 then m * x else x
    have hf_meas : ∀ j : Fin n, Measurable (f j) := fun j ↦ by
      dsimp only [f]; by_cases hj : j.1 < k - 1
      · simp only [ite_eq_left_iff.mpr fun h ↦ (h hj).elim]
        exact measurable_const.mul measurable_id
      · simp only [ite_eq_right_iff.mpr fun h ↦ (hj h).elim]; exact measurable_id
    have hsc : scalePrefix n k m = fun δ j ↦ f j (δ j) := funext fun δ ↦ funext fun j ↦
      scalePrefix_def n k m δ j
    rw [hsc]; dsimp only [μE, ν]
    rw [Measure.pi_map_pi (μ := fun _ : Fin n ↦ expMeasure 1) (f := f)
      fun j ↦ (hf_meas j).aemeasurable]
    congr 1; funext j; dsimp only [f, r]; split_ifs
    · simpa [one_div] using expMeasure_map_const_mul (r := 1) hm
    · exact Measure.map_id
  have hcard : (Finset.univ.filter fun j : Fin n ↦ j.1 < k - 1).card = k - 1 := by
    let emb : Fin (k - 1) ↪ Fin n :=
      ⟨fun j ↦ ⟨j.1, by omega⟩, fun a b h ↦ Fin.ext (congrArg (Fin.val (n := n)) h)⟩
    have hbij : Finset.univ.filter (fun j : Fin n ↦ j.1 < k - 1) =
        (Finset.univ : Finset (Fin (k - 1))).map emb := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
      exact ⟨fun h ↦ ⟨⟨j.1, h⟩, rfl⟩, fun ⟨a, ha⟩ ↦ by rw [← ha]; exact a.2⟩
    rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hprod_w : ∀ x : Fin n → ℝ, (∏ j : Fin n, w j (x j)) =
      ENNReal.ofReal (m ^ (k - 1) * Real.exp ((m⁻¹ - 1) *
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < k - 1), x j)) := fun x ↦ by
    rw [show (∏ j : Fin n, w j (x j)) =
        ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < k - 1),
          ENNReal.ofReal (m * Real.exp ((m⁻¹ - 1) * x j)) from by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin n ↦ j.1 < k - 1)]
      have h1 : (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < k - 1), w j (x j)) =
          ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < k - 1),
            ENNReal.ofReal (m * Real.exp ((m⁻¹ - 1) * x j)) :=
        Finset.prod_congr rfl fun j hj ↦ by
          simp only [w, ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_filter.mp hj).2).elim]
      have h2 : (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ j.1 < k - 1), w j (x j)) = 1 :=
        Finset.prod_eq_one fun j hj ↦ by
          simp only [w, ite_eq_right_iff.mpr fun h ↦ ((Finset.mem_filter.mp hj).2 h).elim]
      rw [h1, h2, mul_one]]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ by positivity), Finset.prod_mul_distrib,
      Finset.prod_const, hcard, ← Real.exp_sum, ← Finset.mul_sum]
  have hF_meas : Measurable (fun x : Fin n → ℝ ↦ ∏ j : Fin n, w j (x j)) :=
    Finset.measurable_prod Finset.univ fun j _ ↦ (hw_meas j).comp (measurable_pi_apply j)
  calc ENNReal.ofReal (m ^ (k - 1) * Real.exp c) * μE (scalePrefix n k m ⁻¹' A ∩ L)
      = ∫⁻ _ in scalePrefix n k m ⁻¹' A ∩ L, ENNReal.ofReal (m ^ (k - 1) * Real.exp c) ∂μE := by
        rw [setLIntegral_const]
    _ ≤ ∫⁻ δ in scalePrefix n k m ⁻¹' A ∩ L,
          (∏ j : Fin n, w j (scalePrefix n k m δ j)) ∂μE := by
        refine setLIntegral_mono_ae' ((measurable_scalePrefix n k m hA).inter hL_meas) ?_
        filter_upwards with δ hδ
        rw [hprod_w, sum_prefix_scalePrefix, show (m⁻¹ - 1) * (m *
            ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < k - 1), δ j) =
            (1 - m) * ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < k - 1), δ j by
          field_simp [hm.ne']]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (hL δ hδ.2)) (pow_nonneg hm.le _))
    _ ≤ ∫⁻ δ in scalePrefix n k m ⁻¹' A, (∏ j : Fin n, w j (scalePrefix n k m δ j)) ∂μE :=
        lintegral_mono_set Set.inter_subset_left
    _ = ∫⁻ x in A, (∏ j : Fin n, w j (x j)) ∂ν := by
        rw [← hν_map, setLIntegral_map hA hF_meas (measurable_scalePrefix n k m)]
    _ = μE A := by rw [hpi_wd, withDensity_apply _ hA]

/-- Chebyshev concentration for the prefix sum `∑_{j < k - 1} δ_j` under `μE`. -/
lemma chebyshev_prefix_sum_tendsto_zero {k : ℕ → ℕ} {θ : ℕ → ℝ} {η : ℝ}
    (hk : IsIntermediateSeq k) (hη : 0 < η) (hθ_pos : ∀ᶠ n in atTop, 0 < θ n)
    (hθ_sqrt : Tendsto (fun n ↦ (k n : ℝ) * (θ n) ^ 2) atTop atTop) :
    Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ expMeasure 1)
        {δ : Fin n → ℝ | ((k n - 1 : ℕ) : ℝ) * (η * θ n) ≤
          |(∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < k n - 1), δ j) -
            ((k n - 1 : ℕ) : ℝ)|})
      atTop (𝓝 0) := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hkm1_sq : Tendsto (fun n : ℕ ↦ ((k n - 1 : ℕ) : ℝ) * (η * θ n) ^ 2) atTop atTop := by
    have h1 : Tendsto (fun n : ℕ ↦ (η ^ 2 / 2) * ((k n : ℝ) * (θ n) ^ 2)) atTop atTop :=
      Tendsto.const_mul_atTop (by positivity) hθ_sqrt
    refine Filter.tendsto_atTop_mono' _ ?_ h1
    filter_upwards [hk.eventually_le 2] with n hk2
    have hhalf : (k n : ℝ) / 2 ≤ ((k n - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ k n), Nat.cast_one]
      have : (2 : ℝ) ≤ k n := by exact_mod_cast hk2
      linarith
    have hmul := mul_le_mul_of_nonneg_right hhalf (by positivity : 0 ≤ (η * θ n) ^ 2)
    linarith [show (k n : ℝ) / 2 * (η * θ n) ^ 2 = (η ^ 2 / 2) * ((k n : ℝ) * (θ n) ^ 2) by ring]
  have hzero : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((((k n - 1 : ℕ) : ℝ) * (η * θ n) ^ 2)⁻¹))
      atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero, Function.comp_def] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (tendsto_inv_atTop_zero.comp hkm1_sq)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [hk.eventually_le 2, hk.eventually_lt, hθ_pos] with n hk2 hkn hθn
  have hm_pos : (0 : ℝ) < ((k n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  let _ : IsProbabilityMeasure (gammaMeasure ((k n - 1 : ℕ) : ℝ) 1) :=
    isProbabilityMeasure_gammaMeasure hm_pos one_pos
  let S : (Fin n → ℝ) → ℝ := fun δ ↦
    ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < k n - 1), δ j
  have hS_meas : Measurable S := Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j
  have hlaw := (hasLaw_sum_renyiPrefix_gammaMeasure n (k n) (by omega) hkn.le).map_eq
  let T : Set ℝ := {x : ℝ | ((k n - 1 : ℕ) : ℝ) * (η * θ n) ≤ |x - ((k n - 1 : ℕ) : ℝ)|}
  have hT_meas : MeasurableSet T :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp (measurable_id.sub_const _))
  have hpre : (Measure.pi fun _ : Fin n ↦ expMeasure 1) {δ | S δ ∈ T} =
      gammaMeasure ((k n - 1 : ℕ) : ℝ) 1 T := by
    rw [← hlaw, Measure.map_apply hS_meas hT_meas]; rfl
  change (Measure.pi fun _ : Fin n ↦ expMeasure 1) {δ | S δ ∈ T} ≤ _
  rw [hpre]
  have hcheb := meas_ge_le_variance_div_sq (memLp_id_gammaMeasure hm_pos one_pos)
    (mul_pos hm_pos (mul_pos hη hθn))
  simp only [id_eq, integral_id_gammaMeasure hm_pos one_pos,
    variance_id_gammaMeasure hm_pos one_pos, div_one, one_pow] at hcheb
  refine hcheb.trans (ENNReal.ofReal_le_ofReal ?_)
  have hid : ((k n - 1 : ℕ) : ℝ) / (((k n - 1 : ℕ) : ℝ) * (η * θ n)) ^ 2 =
      (((k n - 1 : ℕ) : ℝ) * (η * θ n) ^ 2)⁻¹ := by
    field_simp [hm_pos.ne', hη.ne', hθn.ne']
  exact hid.le

private lemma tendsto_prob_inter_compl_zero {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)}
    {A B : (n : ℕ) → Set (Ω n)}
    (hA : Tendsto (fun n ↦ P n (A n)ᶜ) atTop (𝓝 0))
    (hB : Tendsto (fun n ↦ P n (B n)ᶜ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ P n (A n ∩ B n)ᶜ) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using hA.add hB) (Eventually.of_forall fun _ ↦ bot_le)
    (Eventually.of_forall fun n ↦ ?_)
  rw [Set.compl_inter]; exact measure_union_le _ _

lemma tendsto_prob_one_of_compl_zero {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {A : (n : ℕ) → Set (Ω n)} (hA : ∀ n, MeasurableSet (A n))
    (hc : Tendsto (fun n ↦ P n (A n)ᶜ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ P n (A n)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n ↦ (1 : ℝ≥0∞) - P n (A n)ᶜ) atTop (𝓝 (1 - 0)) :=
    ENNReal.Tendsto.sub tendsto_const_nhds hc (Or.inl ENNReal.one_ne_top)
  rw [tsub_zero] at h1
  refine h1.congr fun n ↦ ?_
  rw [measure_compl (hA n) (measure_ne_top (P n) (A n)), measure_univ,
    ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one]

lemma tendsto_prob_compl_zero_of_one {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {A : (n : ℕ) → Set (Ω n)} (hA : ∀ n, MeasurableSet (A n))
    (h1 : Tendsto (fun n ↦ P n (A n)) atTop (𝓝 1)) :
    Tendsto (fun n ↦ P n (A n)ᶜ) atTop (𝓝 0) := by
  have h0 : Tendsto (fun n ↦ (1 : ℝ≥0∞) - P n (A n)) atTop (𝓝 (1 - 1)) :=
    ENNReal.Tendsto.sub tendsto_const_nhds h1 (Or.inl ENNReal.one_ne_top)
  rw [tsub_self] at h0
  refine h0.congr fun n ↦ ?_
  rw [measure_compl (hA n) (measure_ne_top (P n) (A n)), measure_univ]

private lemma ereal_neg_div_coe' {x : EReal} {b : ℝ} (hb : 0 < b) :
    (-x) / (b : EReal) = -(x / (b : EReal)) := by
  have hb0 := EReal.coe_pos.mpr hb; have hbt := EReal.coe_ne_top b
  cases x with
  | bot => rw [EReal.neg_bot, EReal.top_div_of_pos_ne_top hb0 hbt,
      EReal.bot_div_of_pos_ne_top hb0 hbt, EReal.neg_bot]
  | top => rw [EReal.neg_top, EReal.bot_div_of_pos_ne_top hb0 hbt,
      EReal.top_div_of_pos_ne_top hb0 hbt, EReal.neg_top]
  | coe y => change (((-y) / b : ℝ) : EReal) = ((-(y / b) : ℝ) : EReal); rw [neg_div]

lemma tendsto_neg_log_div_of_bounds {P : ℕ → ℝ≥0∞} {lam : ℕ → ℝ}
    (hlam : Tendsto lam atTop atTop)
    (hup : Filter.limsup (fun n ↦ ENNReal.log (P n) / ((lam n : ℝ) : EReal)) atTop ≤ -1)
    (hlo : (-1 : EReal) ≤
      Filter.liminf (fun n ↦ ENNReal.log (P n) / ((lam n : ℝ) : EReal)) atTop) :
    Tendsto (fun n ↦ (-ENNReal.log (P n)) / ((lam n : ℝ) : EReal))
      atTop (𝓝 (1 : EReal)) := by
  have hneg : Tendsto (fun n ↦ -(ENNReal.log (P n) / ((lam n : ℝ) : EReal)))
      atTop (𝓝 (1 : EReal)) := by
    simpa only [neg_neg] using (tendsto_of_le_liminf_of_limsup_le hlo hup).neg
  exact hneg.congr' ((hlam.eventually_gt_atTop 0).mono fun _ h ↦ (ereal_neg_div_coe' h).symm)

lemma ereal_div_coe_le_coe' {x : EReal} {a b : ℝ} (hb : 0 < b) (hx : x ≤ (a : EReal)) :
    x / (b : EReal) ≤ ((a / b : ℝ) : EReal) := by
  cases x with
  | bot =>
    rw [EReal.bot_div_of_pos_ne_top (EReal.coe_pos.mpr hb) (EReal.coe_ne_top _)]; exact bot_le
  | top => exact absurd hx (by simp)
  | coe y =>
    exact EReal.coe_le_coe_iff.mpr (div_le_div_of_nonneg_right (EReal.coe_le_coe_iff.mp hx) hb.le)

lemma ereal_coe_div_le_div_coe' {x : EReal} {a b : ℝ} (hb : 0 < b) (hx : (a : EReal) ≤ x) :
    ((a / b : ℝ) : EReal) ≤ x / (b : EReal) := by
  cases x with
  | bot => exact absurd hx (by simp)
  | top =>
    rw [EReal.top_div_of_pos_ne_top (EReal.coe_pos.mpr hb) (EReal.coe_ne_top _)]; exact le_top
  | coe y =>
    exact EReal.coe_le_coe_iff.mpr (div_le_div_of_nonneg_right (EReal.coe_le_coe_iff.mp hx) hb.le)

lemma log_one_sub_ge_neg_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    -2 * x ≤ Real.log (1 - x) := by
  have h1mx : 0 < 1 - x := by linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr h1mx)
  rw [Real.log_inv] at h
  have hid : (1 - x)⁻¹ - 1 = x / (1 - x) := by field_simp [h1mx.ne']; ring
  rw [hid] at h
  have hdiv : x / (1 - x) ≤ 2 * x := by
    rw [div_le_iff₀ h1mx]; nlinarith
  linarith

/-! ### 4. Asymptotic Truncation Cutoff, `A^*` Decay, and Tilting Liminf -/

lemma astar_comp_div_rpow_tendsto_zero {A₀ A : ℝ → ℝ} {k : ℕ → ℕ} {θ : ℕ → ℝ} {κ c : ℝ}
    (hk : IsIntermediateSeq k) (hκ0 : 0 < κ) (hc0 : 0 < c) (hc1 : c < 1)
    (hA₀_meas : Measurable A₀) (hA₀_eq : A₀ ~[atTop] A)
    (hA₀_rv : Asymptotics.IsRegularlyVarying (fun t ↦ |A₀ t|) 0)
    (hA₀_zero : Tendsto A₀ atTop (𝓝 0)) (hA_zero : Tendsto A atTop (𝓝 0))
    (hθ_pos : ∀ᶠ n in atTop, 0 < θ n)
    (hθ_A : Tendsto
      (fun n : ℕ ↦ (sSup ((fun t' ↦ |A t'|) '' Set.Ici ((n : ℝ) / (k n : ℝ)))) ^ ((1 + κ)⁻¹) /
        θ n)
      atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ astar A₀ (c * ((n : ℝ) / (k n : ℝ))) / (θ n) ^ (1 + κ)) atTop (𝓝 0) := by
  have hnk := hk.tendsto_div_atTop
  have h1κ : 0 < 1 + κ := by linarith
  have hs_nn : ∀ᶠ n : ℕ in atTop,
      0 ≤ sSup ((fun t' ↦ |A t'|) '' Set.Ici ((n : ℝ) / (k n : ℝ))) := by
    filter_upwards [hnk.eventually (bddAbove_abs_image_Ici_eventually hA_zero)] with n hb
    exact (abs_nonneg (A ((n : ℝ) / (k n : ℝ)))).trans (le_csSup hb ⟨_, le_rfl, rfl⟩)
  have hs_div : Tendsto
      (fun n : ℕ ↦ sSup ((fun t' ↦ |A t'|) '' Set.Ici ((n : ℝ) / (k n : ℝ))) / (θ n) ^ (1 + κ))
      atTop (𝓝 0) := by
    have hpow : Tendsto
        (fun n : ℕ ↦ ((sSup ((fun t' ↦ |A t'|) '' Set.Ici ((n : ℝ) / (k n : ℝ)))) ^ ((1 + κ)⁻¹) /
          θ n) ^ (1 + κ)) atTop (𝓝 0) := by
      have hc : ContinuousAt (fun x : ℝ ↦ x ^ (1 + κ)) 0 :=
        continuousAt_id.rpow_const (Or.inr h1κ.le)
      simpa [Real.zero_rpow h1κ.ne', Function.comp_def] using hc.tendsto.comp hθ_A
    refine hpow.congr' ?_
    filter_upwards [hs_nn, hθ_pos] with n hsn hθn
    rw [Real.div_rpow (Real.rpow_nonneg hsn _) hθn.le, ← Real.rpow_mul hsn,
      inv_mul_cancel₀ h1κ.ne', Real.rpow_one]
  have hast_nn : ∀ᶠ n : ℕ in atTop, 0 ≤ astar A₀ (c * ((n : ℝ) / (k n : ℝ))) := by
    filter_upwards [(hnk.const_mul_atTop hc0).eventually (abs_le_astar_eventually hA₀_zero)] with
      n hle
    exact (abs_nonneg _).trans hle
  refine squeeze_zero' (by filter_upwards [hast_nn, hθ_pos] with n ha hθn; positivity) ?_
    (by simpa using hs_div.const_mul 4)
  filter_upwards [hnk.eventually (astar_rho_zero_local hA₀_meas hA₀_rv hA₀_zero hc0 hc1 1 one_pos),
    hnk.eventually (astar_rho_zero_le_mul_sup_abs hA₀_eq hA₀_zero 1 one_pos), hθ_pos] with
    n hloc hsup hθn
  have h1 : astar A₀ (c * ((n : ℝ) / (k n : ℝ))) ≤
      4 * sSup ((fun t' ↦ |A t'|) '' Set.Ici ((n : ℝ) / (k n : ℝ))) := by
    have h2 : astar A₀ (c * ((n : ℝ) / (k n : ℝ))) ≤
        (1 + 1) * ((1 + 1) * sSup ((fun t' ↦ |A t'|) '' Set.Ici ((n : ℝ) / (k n : ℝ)))) :=
      hloc.trans (mul_le_mul_of_nonneg_left hsup (by norm_num))
    linarith
  calc astar A₀ (c * ((n : ℝ) / (k n : ℝ))) / (θ n) ^ (1 + κ)
      ≤ (4 * sSup ((fun t' ↦ |A t'|) '' Set.Ici ((n : ℝ) / (k n : ℝ)))) / (θ n) ^ (1 + κ) :=
        div_le_div_of_nonneg_right h1 (Real.rpow_pos_of_pos hθn _).le
    _ = 4 * (sSup ((fun t' ↦ |A t'|) '' Set.Ici ((n : ℝ) / (k n : ℝ))) / (θ n) ^ (1 + κ)) := by
        ring

/-- Explicit truncation cutoff $y_0(n) = (5/\kappa)\log((2\kappa)^{-1}\theta_n^{-\kappa/2})$. -/
def rho0Cutoff (κ : ℝ) (θ : ℕ → ℝ) (n : ℕ) : ℝ :=
  (5 / κ) * Real.log ((2 * κ)⁻¹ * (θ n) ^ (-(κ / 2)))

lemma rho0Cutoff_def (κ : ℝ) (θ : ℕ → ℝ) (n : ℕ) :
    rho0Cutoff κ θ n = (5 / κ) * Real.log ((2 * κ)⁻¹ * (θ n) ^ (-(κ / 2))) := (rfl)

lemma rho0Cutoff_props {κ : ℝ} {θ : ℕ → ℝ} (hκ0 : 0 < κ)
    (hθ_pos : ∀ᶠ n in atTop, 0 < θ n) (hθ_zero : Tendsto θ atTop (𝓝 0)) :
    Tendsto (rho0Cutoff κ θ) atTop atTop ∧
      (∀ᶠ n in atTop, Real.exp (-rho0Cutoff κ θ n) = (2 * κ) ^ (5 / κ) * (θ n) ^ (5 / 2 : ℝ)) ∧
      (∀ᶠ n in atTop,
        κ * Real.exp (κ * rho0Cutoff κ θ n / 5) + rho0Cutoff κ θ n ≤ (θ n) ^ (-(κ / 2))) := by
  have hz_top : Tendsto (fun n ↦ (2 * κ)⁻¹ * (θ n) ^ (-(κ / 2))) atTop atTop := by
    have hrpow : Tendsto (fun n ↦ (θ n) ^ (κ / 2)) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (hθ_pos.mono fun _ h ↦ Real.rpow_pos_of_pos h _)
      have hc : ContinuousAt (fun x : ℝ ↦ x ^ (κ / 2)) 0 :=
        continuousAt_id.rpow_const (Or.inr (half_pos hκ0).le)
      simpa [Real.zero_rpow (half_pos hκ0).ne', Function.comp_def] using hc.tendsto.comp hθ_zero
    have hinv : Tendsto (fun n ↦ (θ n) ^ (-(κ / 2))) atTop atTop :=
      (tendsto_inv_nhdsGT_zero.comp hrpow).congr'
        (hθ_pos.mono fun _ h ↦ (Real.rpow_neg h.le _).symm)
    exact Tendsto.const_mul_atTop (by positivity) hinv
  have hy_top : Tendsto (rho0Cutoff κ θ) atTop atTop :=
    Tendsto.const_mul_atTop (by positivity) (Real.tendsto_log_atTop.comp hz_top)
  refine ⟨hy_top, ?_, ?_⟩
  · filter_upwards [hθ_pos] with n hθn
    have harg_pos : 0 < (2 * κ)⁻¹ * (θ n) ^ (-(κ / 2)) := by positivity
    rw [rho0Cutoff_def, show -((5 / κ) * Real.log ((2 * κ)⁻¹ * (θ n) ^ (-(κ / 2)))) =
        Real.log ((2 * κ)⁻¹ * (θ n) ^ (-(κ / 2))) * (-(5 / κ)) by ring,
      ← Real.rpow_def_of_pos harg_pos, Real.mul_rpow (by positivity) (by positivity),
      Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_neg,
      ← Real.rpow_mul hθn.le]
    congr 2; field_simp [hκ0.ne']
  · have hlog_div : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
      simpa [Real.rpow_one] using
        (isLittleO_log_rpow_atTop (one_pos : (0 : ℝ) < 1)).tendsto_div_nhds_zero
    have hcomp := (hlog_div.comp hz_top).eventually
      (Iio_mem_nhds (by positivity : (0 : ℝ) < κ ^ 2 / 5))
    filter_upwards [hθ_pos, hz_top.eventually (eventually_gt_atTop 0), hcomp] with n hθn hz0 hld
    have hexp_eq : κ * Real.exp (κ * rho0Cutoff κ θ n / 5) = (1 / 2 : ℝ) * (θ n) ^ (-(κ / 2)) := by
      rw [rho0Cutoff_def, show κ * ((5 / κ) * Real.log ((2 * κ)⁻¹ * (θ n) ^ (-(κ / 2)))) / 5 =
          Real.log ((2 * κ)⁻¹ * (θ n) ^ (-(κ / 2))) by field_simp [hκ0.ne'],
        Real.exp_log hz0]
      field_simp [hκ0.ne']
    have hy_le : rho0Cutoff κ θ n ≤ (1 / 2 : ℝ) * (θ n) ^ (-(κ / 2)) := by
      dsimp only [Function.comp_apply] at hld
      have h1 := (div_lt_iff₀ hz0).mp hld
      rw [rho0Cutoff_def]
      have h2 := mul_le_mul_of_nonneg_left h1.le (by positivity : 0 ≤ 5 / κ)
      refine h2.trans_eq ?_
      field_simp [hκ0.ne']
    linarith

lemma liminf_renyiOrderDec_lt_gt_one {k : ℕ → ℕ} {θ : ℕ → ℝ} {T₀ c : ℝ}
    (hk : IsIntermediateSeq k) (hc : 0 < c)
    (hθ_zero : Tendsto θ atTop (𝓝 0))
    (hθ_sqrt : Tendsto (fun n ↦ (k n : ℝ) * (θ n) ^ 2) atTop atTop) :
    let lam := fun n : ℕ ↦ (k n : ℝ) * (θ n) ^ 2 / 2
    let e := fun n : ℕ ↦ max (Real.log T₀) (Real.log ((n : ℝ) / (k n : ℝ)) - c)
    (1 : EReal) < Filter.liminf (fun n : ℕ ↦
        (-ENNReal.log ((Measure.pi fun _ : Fin n ↦ expMeasure 1)
          {δ : Fin n → ℝ | e n ≤ renyiOrderDec n δ (k n)}ᶜ)) / ((lam n : ℝ) : EReal))
      atTop := by
  intro lam e
  have hlam : Tendsto lam atTop atTop := hθ_sqrt.atTop_div_const two_pos
  have hlo : Tendsto (fun n ↦ lam n / (k n : ℝ)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n ↦ (θ n) ^ 2 / 2) atTop (𝓝 ((0 : ℝ) ^ 2 / 2)) :=
      (hθ_zero.pow 2).div_const 2
    norm_num at h0
    refine h0.congr' ((hk.eventually_le 1).mono fun n hk1 ↦ ?_)
    have hk_ne : (k n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [lam]; field_simp [hk_ne]
  have hld := intermediate_exp_orderStat_ld_of_littleO hk (hlam.eventually_gt_atTop 0) hlo
    (Real.one_lt_exp_iff.mpr hc)
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) / (k n : ℝ)) - c) atTop atTop := by
    simpa [sub_eq_add_neg] using
      (Real.tendsto_log_atTop.comp hk.tendsto_div_atTop).atTop_add (tendsto_const_nhds (x := -c))
  refine hld.trans_eq (Filter.liminf_congr ?_)
  filter_upwards [hk.eventually_le 1, hk.eventually_lt,
    hlog_top.eventually (eventually_ge_atTop (Real.log T₀))] with n hk1 hkn hge
  have he_eq : e n = Real.log ((n : ℝ) / (k n : ℝ)) - Real.log (Real.exp c) := by
    dsimp only [e]; rw [Real.log_exp, max_eq_right hge]
  have hcompl : {δ : Fin n → ℝ | e n ≤ renyiOrderDec n δ (k n)}ᶜ =
      {δ : Fin n → ℝ | renyiOrderDec n δ (k n) < e n} := by ext δ; simp
  rw [hcompl, expMeasure_renyiOrderDec_lt_eq n (k n) hk1 hkn.le (e n), he_eq]

lemma isRegularlyVarying_of_soc {U A : ℝ → ℝ} {α ρ : ℝ}
    (hsoc : SatisfiesSecondOrderCond U α A ρ) :
    Asymptotics.IsRegularlyVarying U (1 / α) := by
  have hL := socSlowlyVaryingPart_isSlowlyVarying hsoc
  have htr : Asymptotics.IsRegularlyVarying (tailRestrict U) (1 / α) :=
    Asymptotics.isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul.mpr (by
      refine hL.congr (Eventually.of_forall fun t ↦ ?_)
      rw [socSlowlyVaryingPart_def])
  exact htr.congr ((eventually_gt_atTop (1 : ℝ)).mono fun t ht ↦ by
    rw [tailRestrict_def, ite_eq_left_iff.mpr fun h ↦ (h ht).elim])

/-- Shared exponential-tilting liminf lower bound given an event `Aset n` whose tilted preimage
has probability tending to `1`. -/
lemma liminf_log_div_ge_neg_one_of_tilting {k : ℕ → ℕ} {θ : ℕ → ℝ} {s : ℝ}
    (hs : s = 1 ∨ s = -1) (hk : IsIntermediateSeq k)
    (hθ_pos : ∀ᶠ n in atTop, 0 < θ n) (hθ_zero : Tendsto θ atTop (𝓝 0))
    (hθ_sqrt : Tendsto (fun n ↦ (k n : ℝ) * (θ n) ^ 2) atTop atTop)
    {Aset : (n : ℕ) → Set (Fin n → ℝ)} (hA_meas : ∀ n, MeasurableSet (Aset n))
    (htilt : ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ expMeasure 1)
          (scalePrefix n (k n) (1 + s * (1 + ε) * θ n) ⁻¹' Aset n)ᶜ)
        atTop (𝓝 0)) :
    (-1 : EReal) ≤ Filter.liminf (fun n : ℕ ↦
      ENNReal.log ((Measure.pi fun _ : Fin n ↦ expMeasure 1) (Aset n)) /
        ((((k n : ℝ) * (θ n) ^ 2 / 2 : ℝ) : EReal))) atTop := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let lam : ℕ → ℝ := fun n ↦ (k n : ℝ) * (θ n) ^ 2 / 2
  have hlam : Tendsto lam atTop atTop := hθ_sqrt.atTop_div_const two_pos
  have hreal : ∀ x : ℝ, x < -1 → ∀ᶠ n : ℕ in atTop,
      (x : EReal) < ENNReal.log ((Measure.pi fun _ : Fin n ↦ expMeasure 1) (Aset n)) /
        ((lam n : ℝ) : EReal) := by
    intro x hx
    have hcont : ContinuousAt (fun e : ℝ ↦ -((1 + e) ^ 2 + 2 * e * (1 + e))) 0 := by fun_prop
    have hlim0 : Tendsto (fun e : ℝ ↦ -((1 + e) ^ 2 + 2 * e * (1 + e))) (𝓝[>] 0) (𝓝 (-1)) := by
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    obtain ⟨ε, ⟨hε0, hε1⟩, hε_gt⟩ := Filter.nonempty_of_mem
      (Filter.inter_mem (Ioo_mem_nhdsGT zero_lt_one) (hlim0.eventually (Ioi_mem_nhds hx)))
    have hL_lim := chebyshev_prefix_sum_tendsto_zero hk hε0 hθ_pos hθ_sqrt
    have hA_lim := htilt ε ⟨hε0, hε1⟩
    let S : (n : ℕ) → (Fin n → ℝ) → ℝ := fun n δ ↦
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < k n - 1), δ j
    let L : (n : ℕ) → Set (Fin n → ℝ) := fun n ↦
      {δ | |S n δ - ((k n - 1 : ℕ) : ℝ)| < ((k n - 1 : ℕ) : ℝ) * (ε * θ n)}
    have hL_meas : ∀ n, MeasurableSet (L n) := fun n ↦
      measurableSet_lt (continuous_abs.measurable.comp
        ((Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j).sub_const _)) measurable_const
    have hL_compl_lim : Tendsto (fun n : ℕ ↦
        (Measure.pi fun _ : Fin n ↦ expMeasure 1) (L n)ᶜ) atTop (𝓝 0) := by
      refine hL_lim.congr fun n ↦ ?_
      congr 1; ext δ; simp [L, S]
    have hinter_one : Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ expMeasure 1)
        (scalePrefix n (k n) (1 + s * (1 + ε) * θ n) ⁻¹' Aset n ∩ L n)) atTop (𝓝 1) :=
      tendsto_prob_one_of_compl_zero
        (fun n ↦ (measurable_scalePrefix n (k n) _ (hA_meas n)).inter (hL_meas n))
        (tendsto_prob_inter_compl_zero hA_lim hL_compl_lim)
    have h_rf_lim : Tendsto (fun n : ℕ ↦
        rateFun (-s * (1 + ε) * θ n) / (((1 + ε) * θ n) ^ 2 / 2)) atTop (𝓝 1) := by
      have hu_map : Tendsto (fun n : ℕ ↦ (1 + ε) * θ n) atTop (𝓝[≠] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by simpa using hθ_zero.const_mul (1 + ε))
          (hθ_pos.mono fun _ h ↦ Set.mem_compl_singleton_iff.mpr (mul_pos (by linarith) h).ne')
      rcases hs with rfl | rfl
      · refine (tendsto_rateFun_neg_div_sq.comp hu_map).congr fun n ↦ ?_
        simp only [Function.comp_apply]; congr 2; ring
      · refine (tendsto_rateFun_div_sq.comp hu_map).congr fun n ↦ ?_
        simp only [Function.comp_apply]; congr 2; ring
    have hk_ratio : Tendsto (fun n : ℕ ↦ ((k n - 1 : ℕ) : ℝ) / (k n : ℝ)) atTop (𝓝 1) := by
      have hkR : Tendsto (fun n ↦ (k n : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (isIntermediateSeq_iff.mp hk).1
      have h1 : Tendsto (fun n ↦ 1 - (k n : ℝ)⁻¹) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp hkR)
      rw [sub_zero] at h1
      refine h1.congr' ((hk.eventually_le 1).mono fun n hk1 ↦ ?_)
      have hk0 : (k n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp only; rw [Nat.cast_sub hk1, Nat.cast_one]; field_simp [hk0]
    have hloghalf_lim : Tendsto (fun n : ℕ ↦ Real.log (1 / 2) / lam n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hlam
    have h_exp_lim : Tendsto (fun n : ℕ ↦
        (((k n - 1 : ℕ) : ℝ) * (-rateFun (-s * (1 + ε) * θ n) - ε * (1 + ε) * (θ n) ^ 2) +
          Real.log (1 / 2)) / lam n)
        atTop (𝓝 (-((1 + ε) ^ 2 + 2 * ε * (1 + ε)))) := by
      have hcomb : Tendsto (fun n : ℕ ↦
          (((k n - 1 : ℕ) : ℝ) / (k n : ℝ)) *
            (-(1 + ε) ^ 2 * (rateFun (-s * (1 + ε) * θ n) / (((1 + ε) * θ n) ^ 2 / 2)) -
              2 * ε * (1 + ε)) + Real.log (1 / 2) / lam n)
          atTop (𝓝 (-((1 + ε) ^ 2 + 2 * ε * (1 + ε)))) := by
        have h := (hk_ratio.mul ((h_rf_lim.const_mul (-(1 + ε) ^ 2)).sub
            (tendsto_const_nhds (x := 2 * ε * (1 + ε))))).add hloghalf_lim
        convert h using 2; ring
      refine hcomb.congr' ?_
      filter_upwards [hk.eventually_le 1, hθ_pos] with n hk1 hθn
      have hk0 : (k n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h1ε : (1 + ε : ℝ) ≠ 0 := by linarith
      dsimp only [lam]; field_simp [hk0, hθn.ne', h1ε]
    filter_upwards [hk.eventually_le 2, hk.eventually_lt, hθ_pos,
      hθ_zero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
      hinter_one.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ≥0∞) < 1)),
      h_exp_lim.eventually (Ioi_mem_nhds hε_gt)] with
      n hk2 hkn hθn hθ_lt hinter_gt hexp_gt
    have hlam_pos : 0 < lam n := by dsimp only [lam]; positivity
    have hθ_lt' : θ n < 1 / 4 := hθ_lt
    let m : ℝ := 1 + s * (1 + ε) * θ n
    have hm_pos : 0 < m := by rcases hs with rfl | rfl <;> dsimp only [m] <;> nlinarith
    let c : ℝ := ((k n - 1 : ℕ) : ℝ) * (-s * (1 + ε) * θ n - ε * (1 + ε) * (θ n) ^ 2)
    have hlow := prob_ge_tilted_mul (n := n) (k := k n) hkn.le hm_pos (hA_meas n) (hL_meas n)
      (c := c) fun δ hδ ↦ by
        have h1m : 1 - m = -s * (1 + ε) * θ n := by dsimp only [m]; ring
        have habs := abs_lt.mp (show |S n δ - ((k n - 1 : ℕ) : ℝ)| <
          ((k n - 1 : ℕ) : ℝ) * (ε * θ n) from hδ)
        dsimp only [S] at habs
        have hpos : 0 < (1 + ε) * θ n := by positivity
        rw [h1m]
        rcases hs with rfl | rfl
        · dsimp only [c]; nlinarith [habs.2, hpos]
        · dsimp only [c]; nlinarith [habs.1, hpos]
    have h12_le : ENNReal.ofReal (1 / 2) ≤
        (Measure.pi fun _ : Fin n ↦ expMeasure 1) (scalePrefix n (k n) m ⁻¹' Aset n ∩ L n) := by
      rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos two_pos]
      simpa using hinter_gt.le
    have hprob_ge : ENNReal.ofReal (m ^ (k n - 1) * Real.exp c * (1 / 2)) ≤
        (Measure.pi fun _ : Fin n ↦ expMeasure 1) (Aset n) := by
      rw [ENNReal.ofReal_mul (by positivity)]
      exact (mul_le_mul_right h12_le _).trans hlow
    have hlog_ge : ((((k n - 1 : ℕ) : ℝ) * (-rateFun (-s * (1 + ε) * θ n) -
        ε * (1 + ε) * (θ n) ^ 2) + Real.log (1 / 2) : ℝ) : EReal) ≤
        ENNReal.log ((Measure.pi fun _ : Fin n ↦ expMeasure 1) (Aset n)) := by
      have hid : Real.log (m ^ (k n - 1) * Real.exp c * (1 / 2)) =
          ((k n - 1 : ℕ) : ℝ) * (-rateFun (-s * (1 + ε) * θ n) - ε * (1 + ε) * (θ n) ^ 2) +
            Real.log (1 / 2) := by
        rw [Real.log_mul (by positivity) (by norm_num),
          Real.log_mul (pow_pos hm_pos _).ne' (Real.exp_pos _).ne',
          Real.log_pow, Real.log_exp, rateFun_def]
        dsimp only [m, c]
        have h1 : 1 - -s * (1 + ε) * θ n = 1 + s * (1 + ε) * θ n := by ring
        rw [h1]; ring
      calc ((((k n - 1 : ℕ) : ℝ) * (-rateFun (-s * (1 + ε) * θ n) -
            ε * (1 + ε) * (θ n) ^ 2) + Real.log (1 / 2) : ℝ) : EReal)
          = ENNReal.log (ENNReal.ofReal (m ^ (k n - 1) * Real.exp c * (1 / 2))) := by
            rw [ENNReal.log_ofReal_of_pos (by positivity), hid]
        _ ≤ ENNReal.log ((Measure.pi fun _ : Fin n ↦ expMeasure 1) (Aset n)) :=
            ENNReal.log_monotone hprob_ge
    exact (EReal.coe_lt_coe_iff.mpr hexp_gt).trans_le (ereal_coe_div_le_div_coe' hlam_pos hlog_ge)
  rw [Filter.le_liminf_iff]; intro b hb
  cases b with
  | top => exact absurd hb (by simp)
  | bot => exact (hreal (-2) (by norm_num)).mono fun _ h ↦ (EReal.bot_lt_coe _).trans h
  | coe x => exact hreal x (EReal.coe_lt_coe_iff.mp hb)

end Papers.arxiv_2609_31127
