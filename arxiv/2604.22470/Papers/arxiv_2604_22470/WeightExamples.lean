module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Łukasz Płociniczak, Hubert Woszczek,
   "Error of discretization of Caputo fractional derivative in weighted spaces",
   arXiv:2604.22470, https://arxiv.org/abs/2604.22470. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_22470.Defs
public import Papers.arxiv_2604_22470.TruncationError

import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.IntervalFractional
import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.PowerWeights
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Concrete Muckenhoupt Weight Families and L1 Truncation Error Rates

This module formalizes Section 2 (Corollaries 1–3) of Płociniczak and Woszczek (`arXiv:2604.22470`),
instantiating the general weighted L1 truncation error estimate on three classical Muckenhoupt
$A_p(0, T)$ weight families on $(0, T)$ ($0 < T$, $1 < p$):

* **Algebraic power weights** $\omega(t) = t^\mu$ ($0 \le \mu < p - 1$): interval $A_p(0, T)$
  membership, the sharp weight modulus bound
  $\Lambda(t^\mu, \tau) \le \left(\frac{p}{p - \mu q}\right)^{1/q} \tau^{-\mu/p}$, and the
  truncation error rate $O(\tau^{2 - \alpha - (1 + \mu)/p})$.
* **Jacobi weights** $\omega(t) = t^\mu (T - t)^\gamma$ ($0 \le \mu, \gamma < p - 1$): interval
  $A_p(0, T)$ membership, the uniform weight modulus bound
  $\Lambda(\omega, \tau) \le C \tau^{-\max(\mu, \gamma)/p}$, and the truncation error rate
  $O(\tau^{2 - \alpha - (1 + \max(\mu, \gamma))/p})$.
* **Logarithmic weights** $\omega(t) = (\ln(\mathrm{e} T / t))^{-\mu}$ ($\mu > 0$): interval
  $A_p(0, T)$ membership, the uniform weight modulus bound
  $\Lambda(\omega, \tau) \le C (\ln(\mathrm{e} T / \tau))^{\mu/p}$, and the truncation error rate
  $O(\tau^{2 - \alpha - 1/p} (\ln(\mathrm{e} T / \tau))^{\mu/p})$.

All results in this module are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2604_22470

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### Common Grid and Integral Helpers -/

section Helpers

private lemma integral_cell_eq_setIntegral_Ioo {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    {j : ℕ} (hj : j < N) (f : ℝ → ℝ) :
    (∫ s in gridPoint T N j..gridPoint T N (j + 1), f s) =
      ∫ s in Ioo (gridPoint T N j) (gridPoint T N (j + 1)), f s := by
  have _ := hT
  have _ := hN
  have _ := hj
  have hle : gridPoint T N j ≤ gridPoint T N (j + 1) := by
    rw [gridPoint_succ]; linarith [show (0 : ℝ) ≤ T / (N : ℝ) by positivity]
  rw [intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo]

private lemma mem_Ioo_zero_T_of_mem_cell {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    {j : ℕ} (hj : j < N) {s : ℝ}
    (hs : s ∈ Ioo (gridPoint T N j) (gridPoint T N (j + 1))) :
    s ∈ Ioo 0 T := by
  have _ := hN
  exact ⟨(gridPoint_mem_Icc hT.le (by omega : j ≤ N)).1.trans_lt hs.1,
    hs.2.trans_le (gridPoint_mem_Icc hT.le (by omega : j + 1 ≤ N)).2⟩

private lemma integrableOn_rpow_Ioo_zero {a β : ℝ} (ha : 0 < a) (hβ : -1 < β) :
    IntegrableOn (fun s : ℝ ↦ s ^ β) (Ioo 0 a) :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le ha.le).mp
    (intervalIntegral.intervalIntegrable_rpow' hβ)

private lemma setIntegral_rpow_Ioo_zero {a β : ℝ} (ha : 0 < a) (hβ : -1 < β) :
    (∫ s in Ioo 0 a, s ^ β) = a ^ (1 + β) / (1 + β) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ha.le,
    integral_rpow (Or.inl hβ), Real.zero_rpow (by linarith), sub_zero, add_comm β 1]

private lemma integrableOn_sub_rpow_Ioo {b a β : ℝ} (ha : 0 < a) (hβ : -1 < β) :
    IntegrableOn (fun s : ℝ ↦ (b + a - s) ^ β) (Ioo b (b + a)) := by
  have h1 : IntervalIntegrable (fun u : ℝ ↦ u ^ β) volume 0 a :=
    intervalIntegral.intervalIntegrable_rpow' hβ
  have h2 : IntervalIntegrable (fun s : ℝ ↦ (b + a - s) ^ β) volume b (b + a) := by
    have hcomp := (h1.comp_sub_left (b + a)).symm
    have hlo : b + a - a = b := by ring
    have hhi : b + a - 0 = b + a := by ring
    rwa [hlo, hhi] at hcomp
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)).mp h2

private lemma setIntegral_sub_rpow_Ioo {b a β : ℝ} (ha : 0 < a) (hβ : -1 < β) :
    (∫ s in Ioo b (b + a), (b + a - s) ^ β) = a ^ (1 + β) / (1 + β) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ β) (b + a),
    sub_self, add_sub_cancel_left, integral_rpow (Or.inl hβ),
    Real.zero_rpow (by linarith), sub_zero, add_comm β 1]

private lemma rpow_neg_div_le_of_le {T τ p a b : ℝ} (hT : 0 < T) (hp : 0 < p)
    (hτ0 : 0 < τ) (hτT : τ ≤ T) (hab : a ≤ b) :
    τ ^ (-a / p) ≤ T ^ ((b - a) / p) * τ ^ (-b / p) := by
  have hu0 : 0 < τ / T := div_pos hτ0 hT
  have hu1 : τ / T ≤ 1 := (div_le_one hT).mpr hτT
  have hexp : -b / p ≤ -a / p := div_le_div_of_nonneg_right (neg_le_neg hab) hp.le
  have hrpow : (τ / T) ^ (-a / p) ≤ (τ / T) ^ (-b / p) :=
    Real.rpow_le_rpow_of_exponent_ge hu0 hu1 hexp
  have hmul := mul_le_mul_of_nonneg_left hrpow (Real.rpow_nonneg hT.le (-a / p))
  have hL : T ^ (-a / p) * (τ / T) ^ (-a / p) = τ ^ (-a / p) := by
    rw [← Real.mul_rpow hT.le hu0.le, mul_div_cancel₀ _ hT.ne']
  have hR : T ^ (-a / p) * (τ / T) ^ (-b / p) = T ^ ((b - a) / p) * τ ^ (-b / p) := by
    rw [Real.div_rpow hτ0.le hT.le, div_eq_mul_inv (τ ^ (-b / p)), ← Real.rpow_neg hT.le,
      ← mul_assoc, mul_comm (T ^ (-a / p)), mul_assoc, ← Real.rpow_add hT,
      show -a / p + -(-b / p) = (b - a) / p by ring, mul_comm]
  rwa [hL, hR] at hmul

end Helpers

/-! ### 1. Corollary 1: Algebraic Power Weight $\omega(t) = t^\mu$ -/

section PowerWeight

/-- The algebraic power weight $\omega(t) = t^\mu$ on $(0, T)$. -/
noncomputable def powerWeight (μ : ℝ) (t : ℝ) : ℝ :=
  t ^ μ

/-- Definitional unfolding of `powerWeight`. -/
theorem powerWeight_def (μ t : ℝ) :
    powerWeight μ t = t ^ μ := by
  unfold powerWeight; rfl

/-- Evaluation of `powerWeight`. -/
@[simp, grind =]
theorem powerWeight_apply (μ t : ℝ) :
    powerWeight μ t = t ^ μ := by
  unfold powerWeight; rfl

/-- For $0 < T$, $1 < p$, and $0 \le \mu < p - 1$, the power weight $\omega(t) = t^\mu$ belongs
to the interval Muckenhoupt class $A_p(0, T)$. -/
theorem isIntervalMuckenhouptWeight_powerWeight {T p μ : ℝ} (hT : 0 < T) (hp : 1 < p)
    (hμ_lo : 0 ≤ μ) (hμ_hi : μ < p - 1) :
    IsIntervalMuckenhouptWeight T p (powerWeight μ) := by
  have _ := hμ_lo
  rw [isIntervalMuckenhouptWeight_iff]
  refine ⟨fun t ht ↦ Real.rpow_nonneg ht.1.le μ, ?_⟩
  have hw := isMuckenhouptWeight_restrict_Ioo_jacobi hT hp
    (by linarith) hμ_hi (by linarith : (-1 : ℝ) < 0) (sub_pos.mpr hp)
  refine hw.congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd ht hnot), Real.rpow_zero, mul_one, powerWeight_apply]

private lemma integral_cell_powerWeight_le {T p μ : ℝ} (hT : 0 < T) (hp : 1 < p)
    (hμ_lo : 0 ≤ μ) (hμ_hi : μ < p - 1) {N j : ℕ} (hN : 0 < N) (hj : j < N) :
    (∫ s in gridPoint T N j..gridPoint T N (j + 1),
      (powerWeight μ s) ^ (-(1 / (p - 1)))) ≤
      (T / (N : ℝ)) ^ (1 - μ / (p - 1)) / (1 - μ / (p - 1)) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  let τ : ℝ := T / (N : ℝ)
  have hτ : 0 < τ := div_pos hT (Nat.cast_pos.mpr hN)
  let β : ℝ := -μ / (p - 1)
  have hβ_lo : -1 < β := by dsimp [β]; rw [lt_div_iff₀ hp1]; linarith
  have hβ_hi : β ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hμ_lo) hp1.le
  have h1β : 0 < 1 + β := by linarith
  have heq_fn : EqOn (fun s : ℝ ↦ (powerWeight μ s) ^ (-(1 / (p - 1))))
      (fun s : ℝ ↦ s ^ β) (Ioo (gridPoint T N j) (gridPoint T N (j + 1))) := by
    intro s hs; dsimp only
    have hs0 : 0 < s := (mem_Ioo_zero_T_of_mem_cell hT hN hj hs).1
    rw [powerWeight_apply, ← Real.rpow_mul hs0.le]
    congr 1; dsimp [β]; ring
  rw [integral_cell_eq_setIntegral_Ioo hT hN hj,
    setIntegral_congr_fun measurableSet_Ioo heq_fn]
  have hint_cell : IntegrableOn (fun s : ℝ ↦ s ^ β)
      (Ioo (gridPoint T N j) (gridPoint T N (j + 1))) := by
    have hsub : Ioo (gridPoint T N j) (gridPoint T N (j + 1)) ⊆ Ioo 0 T := fun s hs ↦
      mem_Ioo_zero_T_of_mem_cell hT hN hj hs
    exact (integrableOn_rpow_Ioo_zero hT hβ_lo).mono_set hsub
  rcases eq_or_ne j 0 with rfl | hj0
  · have ht0 : gridPoint T N 0 = 0 := gridPoint_zero T N
    have ht1 : gridPoint T N 1 = τ := by rw [gridPoint_succ, ht0, zero_add]
    rw [ht0, ht1, setIntegral_rpow_Ioo_zero hτ hβ_lo]
    have hexp : 1 + β = 1 - μ / (p - 1) := by dsimp [β]; ring
    rw [hexp]
  · have htj_ge : τ ≤ gridPoint T N j := by
      rw [gridPoint_def]
      have hj1 : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hj0)
      simpa using mul_le_mul_of_nonneg_right hj1 hτ.le
    have hpt : ∀ s ∈ Ioo (gridPoint T N j) (gridPoint T N (j + 1)), s ^ β ≤ τ ^ β := by
      intro s hs
      exact Real.rpow_le_rpow_of_nonpos hτ (htj_ge.trans_lt hs.1).le hβ_hi
    have hconst : (∫ _ in Ioo (gridPoint T N j) (gridPoint T N (j + 1)), τ ^ β) =
        τ * τ ^ β := by
      rw [setIntegral_const, Measure.real, Real.volume_Ioo,
        ENNReal.toReal_ofReal (by rw [gridPoint_succ]; linarith),
        gridPoint_sub_self_succ, smul_eq_mul]
    have hle1 : (∫ s in Ioo (gridPoint T N j) (gridPoint T N (j + 1)), s ^ β) ≤ τ * τ ^ β := by
      rw [← hconst]
      exact setIntegral_mono_on hint_cell (integrableOn_const (by simp)) measurableSet_Ioo hpt
    have hpow : τ * τ ^ β = τ ^ (1 + β) := by
      nth_rw 1 [← Real.rpow_one τ, ← Real.rpow_add hτ]
    have hdiv : τ ^ (1 + β) ≤ τ ^ (1 + β) / (1 + β) :=
      le_div_self (Real.rpow_nonneg hτ.le _) h1β (by linarith)
    rw [← hpow] at hdiv
    have hexp : 1 + β = 1 - μ / (p - 1) := by dsimp [β]; ring
    exact hle1.trans (hdiv.trans_eq (by rw [hpow, hexp]))

/-- **Corollary 1 (weight modulus bound)**: For $\omega(t) = t^\mu$ with $0 \le \mu < p - 1$ and
$\tau = T / N$,
$\Lambda(t^\mu, \tau) \le \left(\frac{p}{p - \mu q}\right)^{1/q} \tau^{-\mu/p}$
where $q = p / (p - 1)$. -/
theorem weightModulus_powerWeight_le {T p μ : ℝ} (hT : 0 < T) (hp : 1 < p)
    (hμ_lo : 0 ≤ μ) (hμ_hi : μ < p - 1) {N : ℕ} (hN : 0 < N) :
    weightModulus T p N (powerWeight μ) ≤
      (p / (p - μ * (p / (p - 1)))) ^ ((p - 1) / p) * (T / (N : ℝ)) ^ (-μ / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  let τ : ℝ := T / (N : ℝ)
  have hτ : 0 < τ := div_pos hT (Nat.cast_pos.mpr hN)
  have hdenom : 0 < p - μ * (p / (p - 1)) := by
    have h1 : μ * (p / (p - 1)) < (p - 1) * (p / (p - 1)) :=
      mul_lt_mul_of_pos_right hμ_hi (div_pos hp0 hp1)
    have h2 : (p - 1) * (p / (p - 1)) = p := mul_div_cancel₀ p hp1.ne'
    linarith
  have hB_nn : 0 ≤ (p / (p - μ * (p / (p - 1)))) ^ ((p - 1) / p) * τ ^ (-μ / p) :=
    mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hτ.le _)
  refine weightModulus_le_of_forall T p N (powerWeight μ) hB_nn fun j hj ↦ ?_
  have hint_le := integral_cell_powerWeight_le hT hp hμ_lo hμ_hi hN hj
  have hmul_le : (1 / τ) *
      (∫ s in gridPoint T N j..gridPoint T N (j + 1), (powerWeight μ s) ^ (-(1 / (p - 1)))) ≤
      (p / (p - μ * (p / (p - 1)))) * τ ^ (-μ / (p - 1)) := by
    refine (mul_le_mul_of_nonneg_left hint_le (by positivity)).trans_eq ?_
    have hcoeff : (1 / (1 - μ / (p - 1))) = p / (p - μ * (p / (p - 1))) := by
      field_simp [hp1.ne', hdenom.ne']
    have hpow : (1 / τ) * τ ^ (1 - μ / (p - 1)) = τ ^ (-μ / (p - 1)) := by
      rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add hτ]
      congr 1; ring
    calc (1 / τ) * (τ ^ (1 - μ / (p - 1)) / (1 - μ / (p - 1)))
      _ = (1 / (1 - μ / (p - 1))) * ((1 / τ) * τ ^ (1 - μ / (p - 1))) := by ring
      _ = (p / (p - μ * (p / (p - 1)))) * τ ^ (-μ / (p - 1)) := by rw [hcoeff, hpow]
  refine (Real.rpow_le_rpow (mul_nonneg (by positivity)
    (by
      rw [integral_cell_eq_setIntegral_Ioo hT hN hj]
      exact setIntegral_nonneg measurableSet_Ioo fun s hs ↦
        Real.rpow_nonneg (Real.rpow_nonneg (mem_Ioo_zero_T_of_mem_cell hT hN hj hs).1.le _) _))
    hmul_le (by positivity : 0 ≤ (p - 1) / p)).trans_eq ?_
  rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hτ.le _), ← Real.rpow_mul hτ.le]
  congr 2; field_simp [hp1.ne', hp0.ne']

/-- **Corollary 1 (helper)**: For $\omega(t) = t^\mu$ ($0 \le \mu < p - 1$), substituting the
power-weight modulus bound into a general L1 truncation error estimate yields
$R_n(y) \le C \tau^{2 - \alpha - (1 + \mu)/p} \|y\|_{W^{2,p}_{t^\mu}(0, T)}$. -/
theorem l1_truncation_error_powerWeight_of_bound {α T p μ C₀ : ℝ} (hT : 0 < T) (hp : 1 < p)
    (hμ_lo : 0 ≤ μ) (hμ_hi : μ < p - 1) (hC₀ : 0 ≤ C₀) {N : ℕ} (hN : 0 < N) {y : ℝ → ℝ}
    (hThm1 : ∀ n ≤ N,
      truncationError α T N y n ≤
        C₀ * (T / (N : ℝ)) ^ (2 - α - 1 / p) * weightModulus T p N (powerWeight μ) *
          weightedSobolevNorm T 2 p (powerWeight μ) y) :
    ∀ n ≤ N,
      truncationError α T N y n ≤
        (C₀ * (p / (p - μ * (p / (p - 1)))) ^ ((p - 1) / p)) *
          (T / (N : ℝ)) ^ (2 - α - (1 + μ) / p) *
          weightedSobolevNorm T 2 p (powerWeight μ) y := by
  let τ : ℝ := T / (N : ℝ)
  have hτ : 0 < τ := div_pos hT (Nat.cast_pos.mpr hN)
  have hnorm_nn : 0 ≤ weightedSobolevNorm T 2 p (powerWeight μ) y :=
    weightedSobolevNorm_nonneg 2 p (fun t ht ↦ Real.rpow_nonneg ht.1.le μ) y
  have hWM := weightModulus_powerWeight_le hT hp hμ_lo hμ_hi hN
  intro n hn
  refine (hThm1 n hn).trans ?_
  have hmul : C₀ * τ ^ (2 - α - 1 / p) * weightModulus T p N (powerWeight μ) *
      weightedSobolevNorm T 2 p (powerWeight μ) y ≤
      C₀ * τ ^ (2 - α - 1 / p) *
        ((p / (p - μ * (p / (p - 1)))) ^ ((p - 1) / p) * τ ^ (-μ / p)) *
        weightedSobolevNorm T 2 p (powerWeight μ) y := by
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hWM
        (mul_nonneg hC₀ (Real.rpow_nonneg hτ.le _))) hnorm_nn
  refine hmul.trans_eq ?_
  have hexp : τ ^ (2 - α - 1 / p) * τ ^ (-μ / p) = τ ^ (2 - α - (1 + μ) / p) := by
    rw [← Real.rpow_add hτ]; congr 1; ring
  calc C₀ * τ ^ (2 - α - 1 / p) *
        ((p / (p - μ * (p / (p - 1)))) ^ ((p - 1) / p) * τ ^ (-μ / p)) *
        weightedSobolevNorm T 2 p (powerWeight μ) y
    _ = (C₀ * (p / (p - μ * (p / (p - 1)))) ^ ((p - 1) / p)) *
          (τ ^ (2 - α - 1 / p) * τ ^ (-μ / p)) *
          weightedSobolevNorm T 2 p (powerWeight μ) y := by ring
    _ = (C₀ * (p / (p - μ * (p / (p - 1)))) ^ ((p - 1) / p)) *
          τ ^ (2 - α - (1 + μ) / p) *
          weightedSobolevNorm T 2 p (powerWeight μ) y := by rw [hexp]

/-- **Corollary 1 (L1 truncation error for algebraic power weights)**:
For $0 < \alpha < 1$, $1 < p < \infty$, $0 < T$, $0 \le \mu < p - 1$, and
$y \in W^{2,p}_{t^\mu}(0, T)$, there exists a constant $C > 0$ independent of $N$ and $n$ such that
for all $N \ge 1$ and $0 \le n \le N$ ($\tau = T / N$),
$$R_n(y) \le C \tau^{2 - \alpha - (1 + \mu)/p} \|y\|_{W^{2,p}_{t^\mu}(0, T)}.$$ -/
theorem l1_truncation_error_powerWeight {α T p μ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hp : 1 < p)
    (hT : 0 < T) (hμ_lo : 0 ≤ μ) (hμ_hi : μ < p - 1) {y : ℝ → ℝ}
    (hy : MemWeightedSobolev T 2 p (powerWeight μ) y) :
    ∃ C > 0, ∀ {N n : ℕ}, 0 < N → n ≤ N →
      truncationError α T N y n ≤
        C * (T / (N : ℝ)) ^ (2 - α - (1 + μ) / p) *
          weightedSobolevNorm T 2 p (powerWeight μ) y := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hω := isIntervalMuckenhouptWeight_powerWeight hT hp hμ_lo hμ_hi
  obtain ⟨C₀, hC₀_pos, hThm1⟩ := l1_truncation_error_bound hα0 hα1 hp
  have hdenom : 0 < p - μ * (p / (p - 1)) := by
    have h1 : μ * (p / (p - 1)) < (p - 1) * (p / (p - 1)) :=
      mul_lt_mul_of_pos_right hμ_hi (div_pos hp0 hp1)
    have h2 : (p - 1) * (p / (p - 1)) = p := mul_div_cancel₀ p hp1.ne'
    linarith
  refine ⟨C₀ * (p / (p - μ * (p / (p - 1)))) ^ ((p - 1) / p), by positivity, fun {N n} hN hn ↦ ?_⟩
  exact l1_truncation_error_powerWeight_of_bound hT hp hμ_lo hμ_hi hC₀_pos.le hN
    (fun k hk ↦ hThm1 hT hω hN hk hy) n hn

end PowerWeight

/-! ### 2. Corollary 2: Jacobi Weight $\omega(t) = t^\mu (T - t)^\gamma$ -/

section JacobiWeight

/-- The two-endpoint Jacobi weight $\omega(t) = t^\mu (T - t)^\gamma$ on $(0, T)$. -/
noncomputable def jacobiWeight (T μ γ : ℝ) (t : ℝ) : ℝ :=
  t ^ μ * (T - t) ^ γ

/-- Definitional unfolding of `jacobiWeight`. -/
theorem jacobiWeight_def (T μ γ t : ℝ) :
    jacobiWeight T μ γ t = t ^ μ * (T - t) ^ γ := by
  unfold jacobiWeight; rfl

/-- Evaluation of `jacobiWeight`. -/
@[simp, grind =]
theorem jacobiWeight_apply (T μ γ t : ℝ) :
    jacobiWeight T μ γ t = t ^ μ * (T - t) ^ γ := by
  unfold jacobiWeight; rfl

/-- For $0 < T$, $1 < p$, and $0 \le \mu, \gamma < p - 1$, the Jacobi weight
$\omega(t) = t^\mu (T - t)^\gamma$ belongs to the interval Muckenhoupt class $A_p(0, T)$. -/
theorem isIntervalMuckenhouptWeight_jacobiWeight {T p μ γ : ℝ} (hT : 0 < T) (hp : 1 < p)
    (hμ_lo : 0 ≤ μ) (hμ_hi : μ < p - 1) (hγ_lo : 0 ≤ γ) (hγ_hi : γ < p - 1) :
    IsIntervalMuckenhouptWeight T p (jacobiWeight T μ γ) := by
  have _ := hμ_lo
  have _ := hγ_lo
  rw [isIntervalMuckenhouptWeight_iff]
  refine ⟨fun t ht ↦ mul_nonneg (Real.rpow_nonneg ht.1.le μ)
    (Real.rpow_nonneg (sub_pos.mpr ht.2).le γ), ?_⟩
  have hw := isMuckenhouptWeight_restrict_Ioo_jacobi hT hp
    (by linarith) hμ_hi (by linarith) hγ_hi
  refine hw.congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd ht hnot), jacobiWeight_apply]

private lemma jacobiWeight_dual_eq_on_Ioo {T p μ γ : ℝ} :
    EqOn (fun s : ℝ ↦ (jacobiWeight T μ γ s) ^ (-(1 / (p - 1))))
      (fun s : ℝ ↦ s ^ (-μ / (p - 1)) * (T - s) ^ (-γ / (p - 1))) (Ioo 0 T) := by
  intro s hs; dsimp only
  rw [jacobiWeight_apply, Real.mul_rpow (Real.rpow_nonneg hs.1.le _)
    (Real.rpow_nonneg (sub_pos.mpr hs.2).le _),
    ← Real.rpow_mul hs.1.le, ← Real.rpow_mul (sub_pos.mpr hs.2).le]
  congr 1 <;> congr 1 <;> ring

private lemma integrableOn_jacobi_dual_Ioo {T αμ αγ : ℝ} (hT : 0 < T)
    (hαμ_lo : -1 < αμ) (hαμ_hi : αμ ≤ 0) (hag_lo : -1 < αγ) (hag_hi : αγ ≤ 0) :
    IntegrableOn (fun s : ℝ ↦ s ^ αμ * (T - s) ^ αγ) (Ioo 0 T) := by
  have hint1 : IntegrableOn (fun s : ℝ ↦ s ^ αμ * (T - s) ^ αγ) (Ioo 0 (T / 2)) := by
    have hb1 : ∀ᵐ s ∂volume.restrict (Ioo 0 (T / 2)), ‖(T - s) ^ αγ‖ ≤ (T / 2) ^ αγ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith [hs.2]) _)]
      exact Real.rpow_le_rpow_of_nonpos (half_pos hT) (by linarith [hs.2]) hag_hi
    exact IntegrableOn.congr_fun
      ((integrableOn_rpow_Ioo_zero (half_pos hT) hαμ_lo).bdd_mul
        ((measurable_const.sub measurable_id).pow_const αγ).aestronglyMeasurable hb1)
      (fun s _ ↦ mul_comm _ _) measurableSet_Ioo
  have hint2 : IntegrableOn (fun s : ℝ ↦ s ^ αμ * (T - s) ^ αγ) (Ioo (T / 2) T) := by
    have hsub : IntegrableOn (fun s : ℝ ↦ (T / 2 + T / 2 - s) ^ αγ)
        (Ioo (T / 2) (T / 2 + T / 2)) :=
      integrableOn_sub_rpow_Ioo (half_pos hT) hag_lo
    rw [show T / 2 + T / 2 = T by ring] at hsub
    have hb2 : ∀ᵐ s ∂volume.restrict (Ioo (T / 2) T), ‖s ^ αμ‖ ≤ (T / 2) ^ αμ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith [hs.1]) _)]
      exact Real.rpow_le_rpow_of_nonpos (half_pos hT) hs.1.le hαμ_hi
    exact hsub.bdd_mul (measurable_id.pow_const αμ).aestronglyMeasurable hb2
  have hunion : Ioo 0 T =ᵐ[volume] Ioo 0 (T / 2) ∪ Ioo (T / 2) T := by
    rw [Filter.eventuallyEqSet_iff]
    filter_upwards [compl_mem_ae_iff.mpr Real.volume_singleton] with x hx
    have hne : x ≠ T / 2 := hx
    simp only [mem_union, mem_Ioo]
    constructor
    · rintro ⟨h1, h2⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨h1, hlt⟩
      · exact Or.inr ⟨hgt, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨by linarith, by linarith⟩
  exact (hint1.union hint2).congr_set_ae hunion

private lemma weightModulus_jacobiWeight_one_le {T p μ γ : ℝ} (hT : 0 < T) (hp : 1 < p)
    (hμ_lo : 0 ≤ μ) (hμ_hi : μ < p - 1) (hγ_lo : 0 ≤ γ) (hγ_hi : γ < p - 1) :
    ∃ K₁ > 0, weightModulus T p 1 (jacobiWeight T μ γ) ≤
      K₁ * (T / ((1 : ℕ) : ℝ)) ^ (-max μ γ / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  let αμ : ℝ := -μ / (p - 1)
  let αγ : ℝ := -γ / (p - 1)
  have hαμ_lo : -1 < αμ := by dsimp [αμ]; rw [lt_div_iff₀ hp1]; linarith
  have hαμ_hi : αμ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hμ_lo) hp1.le
  have hag_lo : -1 < αγ := by dsimp [αγ]; rw [lt_div_iff₀ hp1]; linarith
  have hag_hi : αγ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ_lo) hp1.le
  let M₀ : ℝ := (T / 2) ^ αγ * ((T / 2) ^ (1 + αμ) / (1 + αμ)) +
    (T / 2) ^ αμ * ((T / 2) ^ (1 + αγ) / (1 + αγ))
  have hM₀_pos : 0 < M₀ := by
    have h1 : 0 < 1 + αμ := by linarith
    have h2 : 0 < 1 + αγ := by linarith
    dsimp [M₀]; positivity
  let B₁ : ℝ := ((1 / T) * M₀) ^ ((p - 1) / p)
  have hB₁_pos : 0 < B₁ := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨B₁ * T ^ (max μ γ / p), by positivity, ?_⟩
  have hK_eq : (B₁ * T ^ (max μ γ / p)) * (T / ((1 : ℕ) : ℝ)) ^ (-max μ γ / p) = B₁ := by
    rw [Nat.cast_one, div_one, mul_assoc, ← Real.rpow_add hT]
    have hexp : max μ γ / p + -max μ γ / p = 0 := by ring
    rw [hexp, Real.rpow_zero, mul_one]
  rw [hK_eq]
  refine weightModulus_le_of_forall T p 1 (jacobiWeight T μ γ) hB₁_pos.le fun j hj ↦ ?_
  obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
  have ht0 : gridPoint T 1 0 = 0 := gridPoint_zero T 1
  have ht1 : gridPoint T 1 1 = T := by
    rw [gridPoint_succ, ht0, zero_add, Nat.cast_one, div_one]
  rw [Nat.cast_one, div_one]
  refine Real.rpow_le_rpow (mul_nonneg (by positivity) ?_) ?_ (by positivity : 0 ≤ (p - 1) / p)
  · rw [integral_cell_eq_setIntegral_Ioo hT zero_lt_one hj]
    exact setIntegral_nonneg measurableSet_Ioo fun s hs ↦
      Real.rpow_nonneg (mul_nonneg
        (Real.rpow_nonneg (mem_Ioo_zero_T_of_mem_cell hT zero_lt_one hj hs).1.le _)
        (Real.rpow_nonneg (sub_pos.mpr
          (mem_Ioo_zero_T_of_mem_cell hT zero_lt_one hj hs).2).le _)) _
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [integral_cell_eq_setIntegral_Ioo hT zero_lt_one hj, ht0, ht1,
      setIntegral_congr_fun measurableSet_Ioo jacobiWeight_dual_eq_on_Ioo]
    have hint_all := integrableOn_jacobi_dual_Ioo hT hαμ_lo hαμ_hi hag_lo hag_hi
    have hint1 : IntegrableOn (fun s : ℝ ↦ s ^ αμ * (T - s) ^ αγ) (Ioo 0 (T / 2)) :=
      hint_all.mono_set (Ioo_subset_Ioo_right (by linarith))
    have hint2 : IntegrableOn (fun s : ℝ ↦ s ^ αμ * (T - s) ^ αγ) (Ioo (T / 2) T) :=
      hint_all.mono_set (Ioo_subset_Ioo_left (by linarith))
    have hsplit : (∫ s in Ioo 0 T, s ^ αμ * (T - s) ^ αγ) =
        (∫ s in Ioo 0 (T / 2), s ^ αμ * (T - s) ^ αγ) +
          (∫ s in Ioo (T / 2) T, s ^ αμ * (T - s) ^ αγ) := by
      have hunion : Ioo 0 (T / 2) ∪ Ioo (T / 2) T =ᵐ[volume] Ioo 0 T := by
        rw [Filter.eventuallyEqSet_iff]
        filter_upwards [compl_mem_ae_iff.mpr Real.volume_singleton] with x hx
        have hne : x ≠ T / 2 := hx
        simp only [mem_union, mem_Ioo]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨by linarith, by linarith⟩
        · rintro ⟨h1, h2⟩
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact Or.inl ⟨h1, hlt⟩
          · exact Or.inr ⟨hgt, h2⟩
      have hdisj : Disjoint (Ioo 0 (T / 2)) (Ioo (T / 2) T) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ absurd h1.2 h2.1.not_gt
      rw [← Measure.restrict_congr_set hunion,
        setIntegral_union hdisj measurableSet_Ioo hint1 hint2]
    have hleft_le : (∫ s in Ioo 0 (T / 2), s ^ αμ * (T - s) ^ αγ) ≤
        (T / 2) ^ αγ * ((T / 2) ^ (1 + αμ) / (1 + αμ)) := by
      rw [← setIntegral_rpow_Ioo_zero (half_pos hT) hαμ_lo, ← integral_const_mul]
      refine setIntegral_mono_on hint1
        ((integrableOn_rpow_Ioo_zero (half_pos hT) hαμ_lo).const_mul _)
        measurableSet_Ioo fun s hs ↦ ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos (half_pos hT) (by linarith [hs.2]) hag_hi)
        (Real.rpow_nonneg hs.1.le _)
    have hright_le : (∫ s in Ioo (T / 2) T, s ^ αμ * (T - s) ^ αγ) ≤
        (T / 2) ^ αμ * ((T / 2) ^ (1 + αγ) / (1 + αγ)) := by
      have hsub := setIntegral_sub_rpow_Ioo (b := T / 2) (a := T / 2) (β := αγ)
        (half_pos hT) hag_lo
      rw [show T / 2 + T / 2 = T by ring] at hsub
      rw [← hsub, ← integral_const_mul]
      have hint_r : IntegrableOn (fun s : ℝ ↦ (T - s) ^ αγ) (Ioo (T / 2) T) := by
        simpa [show T / 2 + T / 2 = T by ring] using
          integrableOn_sub_rpow_Ioo (b := T / 2) (a := T / 2) (β := αγ) (half_pos hT) hag_lo
      refine setIntegral_mono_on hint2 (hint_r.const_mul _) measurableSet_Ioo fun s hs ↦ ?_
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos (half_pos hT) hs.1.le hαμ_hi)
        (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
    rw [hsplit]; exact add_le_add hleft_le hright_le

/-- **Corollary 2 (weight modulus bound)**: For the Jacobi weight
$\omega(t) = t^\mu (T - t)^\gamma$ with $0 \le \mu, \gamma < p - 1$, there exists a constant
$C > 0$ independent of $N$ such that for all $N \ge 1$ ($\tau = T / N$),
$\Lambda(\omega, \tau) \le C \tau^{-\max(\mu, \gamma)/p}$. -/
theorem weightModulus_jacobiWeight_le {T p μ γ : ℝ} (hT : 0 < T) (hp : 1 < p)
    (hμ_lo : 0 ≤ μ) (hμ_hi : μ < p - 1) (hγ_lo : 0 ≤ γ) (hγ_hi : γ < p - 1) :
    ∃ C > 0, ∀ {N : ℕ}, 0 < N →
      weightModulus T p N (jacobiWeight T μ γ) ≤
        C * (T / (N : ℝ)) ^ (-max μ γ / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  let αμ : ℝ := -μ / (p - 1)
  let αγ : ℝ := -γ / (p - 1)
  let ν : ℝ := max μ γ
  have hαμ_lo : -1 < αμ := by dsimp [αμ]; rw [lt_div_iff₀ hp1]; linarith
  have hαμ_hi : αμ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hμ_lo) hp1.le
  have hag_lo : -1 < αγ := by dsimp [αγ]; rw [lt_div_iff₀ hp1]; linarith
  have hag_hi : αγ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ_lo) hp1.le
  have h1αμ : 0 < 1 + αμ := by linarith
  have h1ag : 0 < 1 + αγ := by linarith
  obtain ⟨K₁, hK₁_pos, hK₁⟩ := weightModulus_jacobiWeight_one_le hT hp hμ_lo hμ_hi hγ_lo hγ_hi
  let C_left : ℝ := ((T / 2) ^ αγ / (1 + αμ)) ^ ((p - 1) / p) * T ^ ((ν - μ) / p)
  let C_right : ℝ := ((T / 2) ^ αμ / (1 + αγ)) ^ ((p - 1) / p) * T ^ ((ν - γ) / p)
  let C_mid1 : ℝ := ((T / 3) ^ αμ) ^ ((p - 1) / p) * T ^ ((ν - γ) / p)
  let C_mid2 : ℝ := ((T / 6) ^ αγ) ^ ((p - 1) / p) * T ^ ((ν - μ) / p)
  have hC_left_pos : 0 < C_left := by dsimp [C_left]; positivity
  have hC_right_pos : 0 < C_right := by dsimp [C_right]; positivity
  have hC_mid1_pos : 0 < C_mid1 := by dsimp [C_mid1]; positivity
  have hC_mid2_pos : 0 < C_mid2 := by dsimp [C_mid2]; positivity
  let C : ℝ := max K₁ (max C_left (max C_right (max C_mid1 C_mid2)))
  refine ⟨C, lt_of_lt_of_le hK₁_pos (le_max_left _ _), fun {N} hN ↦ ?_⟩
  rcases eq_or_ne N 1 with rfl | hN1
  · exact hK₁.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg (by positivity) _))
  · have hN2 : 2 ≤ N := by omega
    let τ : ℝ := T / (N : ℝ)
    have hτ : 0 < τ := div_pos hT (Nat.cast_pos.mpr hN)
    have h2τ_le : 2 * τ ≤ T := by
      dsimp [τ]; rw [mul_div_assoc', div_le_iff₀ (Nat.cast_pos.mpr hN)]
      have hN2R : (2 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN2
      nlinarith
    have hτ_le_T : τ ≤ T := by linarith
    have hint_all := integrableOn_jacobi_dual_Ioo hT hαμ_lo hαμ_hi hag_lo hag_hi
    refine weightModulus_le_of_forall T p N (jacobiWeight T μ γ)
      (mul_nonneg (le_trans hK₁_pos.le (le_max_left _ _)) (Real.rpow_nonneg hτ.le _))
      fun j hj ↦ ?_
    have hint_nn : 0 ≤ (1 / τ) *
        ∫ s in gridPoint T N j..gridPoint T N (j + 1),
          (jacobiWeight T μ γ s) ^ (-(1 / (p - 1))) := by
      rw [integral_cell_eq_setIntegral_Ioo hT hN hj]
      refine mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioo fun s hs ↦ ?_)
      have hs0 := mem_Ioo_zero_T_of_mem_cell hT hN hj hs
      exact Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg hs0.1.le _)
        (Real.rpow_nonneg (sub_pos.mpr hs0.2).le _)) _
    have hint_rewrite :
        (∫ s in gridPoint T N j..gridPoint T N (j + 1),
          (jacobiWeight T μ γ s) ^ (-(1 / (p - 1)))) =
        ∫ s in Ioo (gridPoint T N j) (gridPoint T N (j + 1)), s ^ αμ * (T - s) ^ αγ := by
      rw [integral_cell_eq_setIntegral_Ioo hT hN hj]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      exact jacobiWeight_dual_eq_on_Ioo (mem_Ioo_zero_T_of_mem_cell hT hN hj hs)
    have hint_cell : IntegrableOn (fun s : ℝ ↦ s ^ αμ * (T - s) ^ αγ)
        (Ioo (gridPoint T N j) (gridPoint T N (j + 1))) :=
      hint_all.mono_set fun s hs ↦ mem_Ioo_zero_T_of_mem_cell hT hN hj hs
    have hcell_bound :
        (1 / τ) * ∫ s in Ioo (gridPoint T N j) (gridPoint T N (j + 1)), s ^ αμ * (T - s) ^ αγ ≤
          (C * τ ^ (-ν / p)) ^ (p / (p - 1)) := by
      rcases eq_or_ne j 0 with rfl | hj0
      · have ht0 : gridPoint T N 0 = 0 := gridPoint_zero T N
        have ht1 : gridPoint T N 1 = τ := by rw [gridPoint_succ, ht0, zero_add]
        have hcell_le :
            (∫ s in Ioo (gridPoint T N 0) (gridPoint T N 1), s ^ αμ * (T - s) ^ αγ) ≤
              (T / 2) ^ αγ * (τ ^ (1 + αμ) / (1 + αμ)) := by
          rw [ht0, ht1] at hint_cell ⊢
          rw [← setIntegral_rpow_Ioo_zero hτ hαμ_lo, ← integral_const_mul]
          refine setIntegral_mono_on hint_cell
            ((integrableOn_rpow_Ioo_zero hτ hαμ_lo).const_mul _) measurableSet_Ioo fun s hs ↦ ?_
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_nonpos (half_pos hT) (by linarith [hs.2]) hag_hi)
            (Real.rpow_nonneg hs.1.le _)
        have hsub_le : ((1 / τ) * ((T / 2) ^ αγ * (τ ^ (1 + αμ) / (1 + αμ)))) ^ ((p - 1) / p) ≤
            C * τ ^ (-ν / p) := by
          have hstep1 :
              ((1 / τ) * ((T / 2) ^ αγ * (τ ^ (1 + αμ) / (1 + αμ)))) ^ ((p - 1) / p) =
                ((T / 2) ^ αγ / (1 + αμ)) ^ ((p - 1) / p) * τ ^ (-μ / p) := by
            have hfac : (1 / τ) * ((T / 2) ^ αγ * (τ ^ (1 + αμ) / (1 + αμ))) =
                ((T / 2) ^ αγ / (1 + αμ)) * τ ^ αμ := by
              have hpow : (1 / τ) * τ ^ (1 + αμ) = τ ^ αμ := by
                rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add hτ]; congr 1; ring
              calc (1 / τ) * ((T / 2) ^ αγ * (τ ^ (1 + αμ) / (1 + αμ)))
                _ = ((T / 2) ^ αγ / (1 + αμ)) * ((1 / τ) * τ ^ (1 + αμ)) := by ring
                _ = ((T / 2) ^ αγ / (1 + αμ)) * τ ^ αμ := by rw [hpow]
            rw [hfac, Real.mul_rpow (by positivity) (Real.rpow_nonneg hτ.le _),
              ← Real.rpow_mul hτ.le]
            congr 2; dsimp [αμ]; field_simp [hp1.ne', hp0.ne']
          have hstep2 : ((T / 2) ^ αγ / (1 + αμ)) ^ ((p - 1) / p) * τ ^ (-μ / p) ≤
              C_left * τ ^ (-ν / p) := by
            have hr := rpow_neg_div_le_of_le hT hp0 hτ hτ_le_T (le_max_left μ γ)
            dsimp [C_left, ν]
            calc ((T / 2) ^ αγ / (1 + αμ)) ^ ((p - 1) / p) * τ ^ (-μ / p)
              _ ≤ ((T / 2) ^ αγ / (1 + αμ)) ^ ((p - 1) / p) *
                    (T ^ ((max μ γ - μ) / p) * τ ^ (-max μ γ / p)) :=
                  mul_le_mul_of_nonneg_left hr (by positivity)
              _ = (((T / 2) ^ αγ / (1 + αμ)) ^ ((p - 1) / p) * T ^ ((max μ γ - μ) / p)) *
                    τ ^ (-max μ γ / p) := by ring
          have hC_ge : C_left ≤ C := (le_max_left _ _).trans (le_max_right _ _)
          exact hstep1.trans_le (hstep2.trans
            (mul_le_mul_of_nonneg_right hC_ge (Real.rpow_nonneg hτ.le _)))
        have hpow_back := Real.rpow_le_rpow
          (Real.rpow_nonneg (mul_nonneg (by positivity) (by positivity)) _) hsub_le
          (by positivity : 0 ≤ p / (p - 1))
        rw [← Real.rpow_mul (mul_nonneg (by positivity) (by positivity)),
          div_mul_div_cancel₀ hp0.ne', div_self hp1.ne', Real.rpow_one] at hpow_back
        exact (mul_le_mul_of_nonneg_left hcell_le (by positivity)).trans hpow_back
      · rcases eq_or_ne j (N - 1) with rfl | hjN
        · have ht_end : gridPoint T N (N - 1 + 1) = T := by
            rw [show N - 1 + 1 = N by omega, gridPoint_def,
              mul_div_cancel₀ T (Nat.cast_ne_zero.mpr hN.ne')]
          have ht_start : gridPoint T N (N - 1) = T - τ := by
            have h1 := gridPoint_succ T N (N - 1)
            rw [ht_end] at h1; dsimp [τ]; linarith
          have hcell_le :
              (∫ s in Ioo (gridPoint T N (N - 1)) (gridPoint T N (N - 1 + 1)),
                s ^ αμ * (T - s) ^ αγ) ≤
                (T / 2) ^ αμ * (τ ^ (1 + αγ) / (1 + αγ)) := by
            rw [ht_start, ht_end] at hint_cell ⊢
            have hsub_int := setIntegral_sub_rpow_Ioo (b := T - τ) (a := τ) (β := αγ) hτ hag_lo
            rw [sub_add_cancel] at hsub_int
            rw [← hsub_int, ← integral_const_mul]
            have hint_r : IntegrableOn (fun s : ℝ ↦ (T - s) ^ αγ) (Ioo (T - τ) T) := by
              simpa [sub_add_cancel] using
                integrableOn_sub_rpow_Ioo (b := T - τ) (a := τ) (β := αγ) hτ hag_lo
            refine setIntegral_mono_on hint_cell (hint_r.const_mul _) measurableSet_Ioo
              fun s hs ↦ ?_
            exact mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_nonpos (half_pos hT) (by linarith [hs.1]) hαμ_hi)
              (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
          have hsub_le : ((1 / τ) * ((T / 2) ^ αμ * (τ ^ (1 + αγ) / (1 + αγ)))) ^ ((p - 1) / p) ≤
              C * τ ^ (-ν / p) := by
            have hstep1 :
                ((1 / τ) * ((T / 2) ^ αμ * (τ ^ (1 + αγ) / (1 + αγ)))) ^ ((p - 1) / p) =
                  ((T / 2) ^ αμ / (1 + αγ)) ^ ((p - 1) / p) * τ ^ (-γ / p) := by
              have hfac : (1 / τ) * ((T / 2) ^ αμ * (τ ^ (1 + αγ) / (1 + αγ))) =
                  ((T / 2) ^ αμ / (1 + αγ)) * τ ^ αγ := by
                have hpow : (1 / τ) * τ ^ (1 + αγ) = τ ^ αγ := by
                  rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add hτ]; congr 1; ring
                calc (1 / τ) * ((T / 2) ^ αμ * (τ ^ (1 + αγ) / (1 + αγ)))
                  _ = ((T / 2) ^ αμ / (1 + αγ)) * ((1 / τ) * τ ^ (1 + αγ)) := by ring
                  _ = ((T / 2) ^ αμ / (1 + αγ)) * τ ^ αγ := by rw [hpow]
              rw [hfac, Real.mul_rpow (by positivity) (Real.rpow_nonneg hτ.le _),
                ← Real.rpow_mul hτ.le]
              congr 2; dsimp [αγ]; field_simp [hp1.ne', hp0.ne']
            have hstep2 : ((T / 2) ^ αμ / (1 + αγ)) ^ ((p - 1) / p) * τ ^ (-γ / p) ≤
                C_right * τ ^ (-ν / p) := by
              have hr := rpow_neg_div_le_of_le hT hp0 hτ hτ_le_T (le_max_right μ γ)
              dsimp [C_right, ν]
              calc ((T / 2) ^ αμ / (1 + αγ)) ^ ((p - 1) / p) * τ ^ (-γ / p)
                _ ≤ ((T / 2) ^ αμ / (1 + αγ)) ^ ((p - 1) / p) *
                      (T ^ ((max μ γ - γ) / p) * τ ^ (-max μ γ / p)) :=
                    mul_le_mul_of_nonneg_left hr (by positivity)
                _ = (((T / 2) ^ αμ / (1 + αγ)) ^ ((p - 1) / p) * T ^ ((max μ γ - γ) / p)) *
                      τ ^ (-max μ γ / p) := by ring
            have hC_ge : C_right ≤ C :=
              (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
            exact hstep1.trans_le (hstep2.trans
              (mul_le_mul_of_nonneg_right hC_ge (Real.rpow_nonneg hτ.le _)))
          have hpow_back := Real.rpow_le_rpow
            (Real.rpow_nonneg (mul_nonneg (by positivity) (by positivity)) _) hsub_le
            (by positivity : 0 ≤ p / (p - 1))
          rw [← Real.rpow_mul (mul_nonneg (by positivity) (by positivity)),
            div_mul_div_cancel₀ hp0.ne', div_self hp1.ne', Real.rpow_one] at hpow_back
          exact (mul_le_mul_of_nonneg_left hcell_le (by positivity)).trans hpow_back
        · have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj0
          have hj2 : j + 1 ≤ N - 1 := by omega
          have htj_ge : τ ≤ gridPoint T N j := by
            rw [gridPoint_def]
            have h1 : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr hj1
            simpa using mul_le_mul_of_nonneg_right h1 hτ.le
          have htj1_le : gridPoint T N (j + 1) ≤ T - τ := by
            have h1 : gridPoint T N (j + 1) ≤ gridPoint T N (N - 1) :=
              (gridPoint_strictMono hT hN).monotone hj2
            have h2 : gridPoint T N (N - 1) = T - τ := by
              have hs := gridPoint_succ T N (N - 1)
              rw [show N - 1 + 1 = N by omega, gridPoint_def,
                mul_div_cancel₀ T (Nat.cast_ne_zero.mpr hN.ne')] at hs
              dsimp [τ]; linarith
            linarith
          rcases le_or_gt (T / 3) (gridPoint T N j) with hleft | hright
          · have hpt : ∀ s ∈ Ioo (gridPoint T N j) (gridPoint T N (j + 1)),
                s ^ αμ * (T - s) ^ αγ ≤ (T / 3) ^ αμ * τ ^ αγ := fun s hs ↦ by
              refine mul_le_mul
                (Real.rpow_le_rpow_of_nonpos (by positivity) (hleft.trans_lt hs.1).le hαμ_hi)
                (Real.rpow_le_rpow_of_nonpos hτ (by linarith [hs.2]) hag_hi)
                (Real.rpow_nonneg (by linarith [hs.2]) _)
                (Real.rpow_nonneg (by positivity) _)
            have hconst : (∫ _ in Ioo (gridPoint T N j) (gridPoint T N (j + 1)),
                (T / 3) ^ αμ * τ ^ αγ) = τ * ((T / 3) ^ αμ * τ ^ αγ) := by
              rw [setIntegral_const, Measure.real, Real.volume_Ioo,
                ENNReal.toReal_ofReal (by rw [gridPoint_succ]; linarith),
                gridPoint_sub_self_succ, smul_eq_mul]
            have hcell_le :
                (∫ s in Ioo (gridPoint T N j) (gridPoint T N (j + 1)), s ^ αμ * (T - s) ^ αγ) ≤
                  τ * ((T / 3) ^ αμ * τ ^ αγ) := by
              rw [← hconst]
              exact setIntegral_mono_on hint_cell
                (integrableOn_const (by simp)) measurableSet_Ioo hpt
            have hsub_le : ((1 / τ) * (τ * ((T / 3) ^ αμ * τ ^ αγ))) ^ ((p - 1) / p) ≤
                C * τ ^ (-ν / p) := by
              have hstep1 : ((1 / τ) * (τ * ((T / 3) ^ αμ * τ ^ αγ))) ^ ((p - 1) / p) =
                  ((T / 3) ^ αμ) ^ ((p - 1) / p) * τ ^ (-γ / p) := by
                rw [one_div, inv_mul_cancel_left₀ hτ.ne',
                  Real.mul_rpow (by positivity) (Real.rpow_nonneg hτ.le _), ← Real.rpow_mul hτ.le]
                congr 2; dsimp [αγ]; field_simp [hp1.ne', hp0.ne']
              have hr := rpow_neg_div_le_of_le hT hp0 hτ hτ_le_T (le_max_right μ γ)
              have hstep2 : ((T / 3) ^ αμ) ^ ((p - 1) / p) * τ ^ (-γ / p) ≤
                  C_mid1 * τ ^ (-ν / p) := by
                dsimp [C_mid1, ν]
                calc ((T / 3) ^ αμ) ^ ((p - 1) / p) * τ ^ (-γ / p)
                  _ ≤ ((T / 3) ^ αμ) ^ ((p - 1) / p) *
                        (T ^ ((max μ γ - γ) / p) * τ ^ (-max μ γ / p)) :=
                      mul_le_mul_of_nonneg_left hr (by positivity)
                  _ = (((T / 3) ^ αμ) ^ ((p - 1) / p) * T ^ ((max μ γ - γ) / p)) *
                        τ ^ (-max μ γ / p) := by ring
              have hC_ge : C_mid1 ≤ C :=
                (le_max_left _ _).trans ((le_max_right _ _).trans
                  ((le_max_right _ _).trans (le_max_right _ _)))
              exact hstep1.trans_le (hstep2.trans
                (mul_le_mul_of_nonneg_right hC_ge (Real.rpow_nonneg hτ.le _)))
            have hpow_back := Real.rpow_le_rpow
              (Real.rpow_nonneg (mul_nonneg (by positivity) (by positivity)) _) hsub_le
              (by positivity : 0 ≤ p / (p - 1))
            rw [← Real.rpow_mul (mul_nonneg (by positivity) (by positivity)),
              div_mul_div_cancel₀ hp0.ne', div_self hp1.ne', Real.rpow_one] at hpow_back
            exact (mul_le_mul_of_nonneg_left hcell_le (by positivity)).trans hpow_back
          · have htj1_upper : gridPoint T N (j + 1) ≤ 5 * T / 6 := by
              rw [gridPoint_succ]; dsimp [τ] at h2τ_le ⊢; linarith
            have hpt : ∀ s ∈ Ioo (gridPoint T N j) (gridPoint T N (j + 1)),
                s ^ αμ * (T - s) ^ αγ ≤ τ ^ αμ * (T / 6) ^ αγ := fun s hs ↦ by
              refine mul_le_mul
                (Real.rpow_le_rpow_of_nonpos hτ (htj_ge.trans_lt hs.1).le hαμ_hi)
                (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [hs.2]) hag_hi)
                (Real.rpow_nonneg (by linarith [hs.2]) _)
                (Real.rpow_nonneg hτ.le _)
            have hconst : (∫ _ in Ioo (gridPoint T N j) (gridPoint T N (j + 1)),
                τ ^ αμ * (T / 6) ^ αγ) = τ * (τ ^ αμ * (T / 6) ^ αγ) := by
              rw [setIntegral_const, Measure.real, Real.volume_Ioo,
                ENNReal.toReal_ofReal (by rw [gridPoint_succ]; linarith),
                gridPoint_sub_self_succ, smul_eq_mul]
            have hcell_le :
                (∫ s in Ioo (gridPoint T N j) (gridPoint T N (j + 1)), s ^ αμ * (T - s) ^ αγ) ≤
                  τ * (τ ^ αμ * (T / 6) ^ αγ) := by
              rw [← hconst]
              exact setIntegral_mono_on hint_cell
                (integrableOn_const (by simp)) measurableSet_Ioo hpt
            have hsub_le : ((1 / τ) * (τ * (τ ^ αμ * (T / 6) ^ αγ))) ^ ((p - 1) / p) ≤
                C * τ ^ (-ν / p) := by
              have hstep1 : ((1 / τ) * (τ * (τ ^ αμ * (T / 6) ^ αγ))) ^ ((p - 1) / p) =
                  ((T / 6) ^ αγ) ^ ((p - 1) / p) * τ ^ (-μ / p) := by
                rw [one_div, inv_mul_cancel_left₀ hτ.ne',
                  Real.mul_rpow (Real.rpow_nonneg hτ.le _) (by positivity),
                  ← Real.rpow_mul hτ.le, mul_comm]
                congr 2; dsimp [αμ]; field_simp [hp1.ne', hp0.ne']
              have hr := rpow_neg_div_le_of_le hT hp0 hτ hτ_le_T (le_max_left μ γ)
              have hstep2 : ((T / 6) ^ αγ) ^ ((p - 1) / p) * τ ^ (-μ / p) ≤
                  C_mid2 * τ ^ (-ν / p) := by
                dsimp [C_mid2, ν]
                calc ((T / 6) ^ αγ) ^ ((p - 1) / p) * τ ^ (-μ / p)
                  _ ≤ ((T / 6) ^ αγ) ^ ((p - 1) / p) *
                        (T ^ ((max μ γ - μ) / p) * τ ^ (-max μ γ / p)) :=
                      mul_le_mul_of_nonneg_left hr (by positivity)
                  _ = (((T / 6) ^ αγ) ^ ((p - 1) / p) * T ^ ((max μ γ - μ) / p)) *
                        τ ^ (-max μ γ / p) := by ring
              have hC_ge : C_mid2 ≤ C :=
                (le_max_right _ _).trans ((le_max_right _ _).trans
                  ((le_max_right _ _).trans (le_max_right _ _)))
              exact hstep1.trans_le (hstep2.trans
                (mul_le_mul_of_nonneg_right hC_ge (Real.rpow_nonneg hτ.le _)))
            have hpow_back := Real.rpow_le_rpow
              (Real.rpow_nonneg (mul_nonneg (by positivity) (by positivity)) _) hsub_le
              (by positivity : 0 ≤ p / (p - 1))
            rw [← Real.rpow_mul (mul_nonneg (by positivity) (by positivity)),
              div_mul_div_cancel₀ hp0.ne', div_self hp1.ne', Real.rpow_one] at hpow_back
            exact (mul_le_mul_of_nonneg_left hcell_le (by positivity)).trans hpow_back
    rw [hint_rewrite] at hint_nn ⊢
    refine (Real.rpow_le_rpow hint_nn hcell_bound (by positivity : 0 ≤ (p - 1) / p)).trans_eq ?_
    rw [← Real.rpow_mul (mul_nonneg (le_trans hK₁_pos.le (le_max_left _ _))
      (Real.rpow_nonneg hτ.le _)),
      div_mul_div_cancel₀ hp1.ne', div_self hp0.ne', Real.rpow_one]

/-- **Corollary 2 (helper)**: For the Jacobi weight $\omega(t) = t^\mu (T - t)^\gamma$
($0 \le \mu, \gamma < p - 1$), substituting the Jacobi weight modulus bound into a general L1
truncation error estimate yields a constant $C > 0$ independent of $N$ and $n$ such that
$R_n(y) \le C \tau^{2 - \alpha - (1 + \max(\mu, \gamma))/p} \|y\|_{W^{2,p}_\omega(0, T)}$. -/
theorem l1_truncation_error_jacobiWeight_of_bound {α T p μ γ C₀ : ℝ} (hT : 0 < T) (hp : 1 < p)
    (hμ_lo : 0 ≤ μ) (hμ_hi : μ < p - 1) (hγ_lo : 0 ≤ γ) (hγ_hi : γ < p - 1)
    (hC₀ : 0 ≤ C₀) {y : ℝ → ℝ}
    (hThm1 : ∀ {N n : ℕ}, 0 < N → n ≤ N →
      truncationError α T N y n ≤
        C₀ * (T / (N : ℝ)) ^ (2 - α - 1 / p) * weightModulus T p N (jacobiWeight T μ γ) *
          weightedSobolevNorm T 2 p (jacobiWeight T μ γ) y) :
    ∃ C > 0, ∀ {N n : ℕ}, 0 < N → n ≤ N →
      truncationError α T N y n ≤
        C * (T / (N : ℝ)) ^ (2 - α - (1 + max μ γ) / p) *
          weightedSobolevNorm T 2 p (jacobiWeight T μ γ) y := by
  obtain ⟨K, hK_pos, hWM⟩ := weightModulus_jacobiWeight_le hT hp hμ_lo hμ_hi hγ_lo hγ_hi
  have hnorm_nn : 0 ≤ weightedSobolevNorm T 2 p (jacobiWeight T μ γ) y :=
    weightedSobolevNorm_nonneg 2 p
      (fun t ht ↦ mul_nonneg (Real.rpow_nonneg ht.1.le μ)
        (Real.rpow_nonneg (sub_pos.mpr ht.2).le γ)) y
  refine ⟨(C₀ + 1) * K, by positivity, fun {N n} hN hn ↦ ?_⟩
  let τ : ℝ := T / (N : ℝ)
  have hτ : 0 < τ := div_pos hT (Nat.cast_pos.mpr hN)
  refine (hThm1 hN hn).trans ?_
  have h1 : C₀ * τ ^ (2 - α - 1 / p) * weightModulus T p N (jacobiWeight T μ γ) *
      weightedSobolevNorm T 2 p (jacobiWeight T μ γ) y ≤
      (C₀ + 1) * τ ^ (2 - α - 1 / p) * (K * τ ^ (-max μ γ / p)) *
        weightedSobolevNorm T 2 p (jacobiWeight T μ γ) y := by
    have hcoeff : C₀ * τ ^ (2 - α - 1 / p) * weightModulus T p N (jacobiWeight T μ γ) ≤
        (C₀ + 1) * τ ^ (2 - α - 1 / p) * (K * τ ^ (-max μ γ / p)) :=
      mul_le_mul
        (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hτ.le _))
        (hWM hN)
        (weightModulus_nonneg hT.le p N fun t ht ↦
          mul_nonneg (Real.rpow_nonneg ht.1.le μ) (Real.rpow_nonneg (sub_pos.mpr ht.2).le γ))
        (mul_nonneg (by positivity) (Real.rpow_nonneg hτ.le _))
    exact mul_le_mul_of_nonneg_right hcoeff hnorm_nn
  refine h1.trans_eq ?_
  have hexp : τ ^ (2 - α - 1 / p) * τ ^ (-max μ γ / p) =
      τ ^ (2 - α - (1 + max μ γ) / p) := by
    rw [← Real.rpow_add hτ]; congr 1; ring
  calc (C₀ + 1) * τ ^ (2 - α - 1 / p) * (K * τ ^ (-max μ γ / p)) *
        weightedSobolevNorm T 2 p (jacobiWeight T μ γ) y
    _ = ((C₀ + 1) * K) * (τ ^ (2 - α - 1 / p) * τ ^ (-max μ γ / p)) *
          weightedSobolevNorm T 2 p (jacobiWeight T μ γ) y := by ring
    _ = ((C₀ + 1) * K) * τ ^ (2 - α - (1 + max μ γ) / p) *
          weightedSobolevNorm T 2 p (jacobiWeight T μ γ) y := by rw [hexp]

/-- **Corollary 2 (L1 truncation error for Jacobi weights)**:
For $0 < \alpha < 1$, $1 < p < \infty$, $0 < T$, $0 \le \mu, \gamma < p - 1$, and
$y \in W^{2,p}_\omega(0, T)$ with $\omega(t) = t^\mu (T - t)^\gamma$, there exists a constant
$C > 0$ independent of $N$ and $n$ such that for all $N \ge 1$ and $0 \le n \le N$ ($\tau = T / N$),
$$R_n(y) \le C \tau^{2 - \alpha - (1 + \max(\mu, \gamma))/p} \|y\|_{W^{2,p}_\omega(0, T)}.$$ -/
theorem l1_truncation_error_jacobiWeight {α T p μ γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hp : 1 < p)
    (hT : 0 < T) (hμ_lo : 0 ≤ μ) (hμ_hi : μ < p - 1) (hγ_lo : 0 ≤ γ) (hγ_hi : γ < p - 1)
    {y : ℝ → ℝ} (hy : MemWeightedSobolev T 2 p (jacobiWeight T μ γ) y) :
    ∃ C > 0, ∀ {N n : ℕ}, 0 < N → n ≤ N →
      truncationError α T N y n ≤
        C * (T / (N : ℝ)) ^ (2 - α - (1 + max μ γ) / p) *
          weightedSobolevNorm T 2 p (jacobiWeight T μ γ) y := by
  have hω := isIntervalMuckenhouptWeight_jacobiWeight hT hp hμ_lo hμ_hi hγ_lo hγ_hi
  obtain ⟨C₀, hC₀_pos, hThm1⟩ := l1_truncation_error_bound hα0 hα1 hp
  exact l1_truncation_error_jacobiWeight_of_bound hT hp hμ_lo hμ_hi hγ_lo hγ_hi hC₀_pos.le
    fun hN hn ↦ hThm1 hT hω hN hn hy

end JacobiWeight

/-! ### 3. Corollary 3: Logarithmic Weight $\omega(t) = (\ln(\mathrm{e} T / t))^{-\mu}$ -/

section LogWeight

/-- The logarithmic weight $\omega(t) = (\ln(\mathrm{e} T / t))^{-\mu}$ on $(0, T)$. -/
noncomputable def logWeight (T μ : ℝ) (t : ℝ) : ℝ :=
  (Real.log (Real.exp 1 * T / t)) ^ (-μ)

/-- Definitional unfolding of `logWeight`. -/
theorem logWeight_def (T μ t : ℝ) :
    logWeight T μ t = (Real.log (Real.exp 1 * T / t)) ^ (-μ) := by
  unfold logWeight; rfl

/-- Evaluation of `logWeight`. -/
@[simp, grind =]
theorem logWeight_apply (T μ t : ℝ) :
    logWeight T μ t = (Real.log (Real.exp 1 * T / t)) ^ (-μ) := by
  unfold logWeight; rfl

private lemma one_lt_log_exp_mul_div {T t : ℝ} (_hT : 0 < T) (ht0 : 0 < t) (htT : t < T) :
    1 < Real.log (Real.exp 1 * T / t) := by
  have hgt : Real.exp 1 < Real.exp 1 * T / t := by
    rw [lt_div_iff₀ ht0]; nlinarith [Real.exp_pos 1]
  simpa using Real.log_lt_log (Real.exp_pos 1) hgt

private lemma one_le_log_exp_mul_div {T t : ℝ} (_hT : 0 < T) (ht0 : 0 < t) (htT : t ≤ T) :
    1 ≤ Real.log (Real.exp 1 * T / t) := by
  have hge : Real.exp 1 ≤ Real.exp 1 * T / t := by
    rw [le_div_iff₀ ht0]; nlinarith [Real.exp_pos 1]
  simpa using Real.log_le_log (Real.exp_pos 1) hge

/-- For $0 < T$, $1 < p$, and $\mu > 0$, the logarithmic weight
$\omega(t) = (\ln(\mathrm{e} T / t))^{-\mu}$ belongs to the interval Muckenhoupt class
$A_p(0, T)$. -/
theorem isIntervalMuckenhouptWeight_logWeight {T p μ : ℝ} (hT : 0 < T) (hp : 1 < p)
    (hμ : 0 < μ) :
    IsIntervalMuckenhouptWeight T p (logWeight T μ) := by
  rw [isIntervalMuckenhouptWeight_iff]
  refine ⟨fun t ht ↦ Real.rpow_nonneg
    (zero_lt_one.trans (one_lt_log_exp_mul_div hT ht.1 ht.2)).le (-μ), ?_⟩
  have hw := isMuckenhouptWeight_restrict_Ioo_logPower hT hp hμ
  refine hw.congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd ht hnot), logWeight_apply]

private lemma integrableOn_neg_log_rpow_Ioo_zero_one {β : ℝ} (hβ : 0 < β) :
    IntegrableOn (fun x : ℝ ↦ (-Real.log x) ^ β) (Ioo 0 1) := by
  have himg : (fun u : ℝ ↦ Real.exp (-u)) '' Ioi 0 = Ioo 0 1 := by
    ext x; simp only [mem_image, mem_Ioi, mem_Ioo]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu)⟩
    · rintro ⟨hx0, hx1⟩
      exact ⟨-Real.log x, neg_pos.mpr (Real.log_neg hx0 hx1), by rw [neg_neg, Real.exp_log hx0]⟩
  have hinj : InjOn (fun u : ℝ ↦ Real.exp (-u)) (Ioi 0) := fun _ _ _ _ h ↦
    neg_injective (Real.exp_injective h)
  have hderiv : ∀ u ∈ Ioi (0 : ℝ),
      HasDerivWithinAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-u)) (Ioi 0) u := fun u _ ↦ by
    simpa using ((hasDerivAt_neg u).exp).hasDerivWithinAt
  rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hderiv hinj]
  have hint : Integrable (fun x : ℝ ↦ x ^ β * Real.exp (-x ^ (1 : ℝ)))
      (volume.restrict (Ioi 0)) :=
    integrableOn_rpow_mul_exp_neg_rpow (by linarith : -1 < β) zero_lt_one
  refine hint.congr (EventuallyEq.of_eq (funext fun u ↦ ?_))
  rw [abs_of_neg (neg_lt_zero.mpr (Real.exp_pos _)), neg_neg, Real.log_exp, neg_neg,
    smul_eq_mul, Real.rpow_one, mul_comm]

private lemma setIntegral_neg_log_rpow_Ioo_zero_one {β : ℝ} (hβ : 0 < β) :
    (∫ x in Ioo 0 1, (-Real.log x) ^ β) = Real.Gamma (β + 1) := by
  have himg : (fun u : ℝ ↦ Real.exp (-u)) '' Ioi 0 = Ioo 0 1 := by
    ext x; simp only [mem_image, mem_Ioi, mem_Ioo]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu)⟩
    · rintro ⟨hx0, hx1⟩
      exact ⟨-Real.log x, neg_pos.mpr (Real.log_neg hx0 hx1), by rw [neg_neg, Real.exp_log hx0]⟩
  have hinj : InjOn (fun u : ℝ ↦ Real.exp (-u)) (Ioi 0) := fun _ _ _ _ h ↦
    neg_injective (Real.exp_injective h)
  have hderiv : ∀ u ∈ Ioi (0 : ℝ),
      HasDerivWithinAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-u)) (Ioi 0) u := fun u _ ↦ by
    simpa using ((hasDerivAt_neg u).exp).hasDerivWithinAt
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj,
    Real.Gamma_eq_integral (by linarith : 0 < β + 1)]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
  rw [abs_of_neg (neg_lt_zero.mpr (Real.exp_pos _)), neg_neg, Real.log_exp, neg_neg,
    smul_eq_mul, add_sub_cancel_right]

private lemma integrableOn_log_div_rpow_Ioo_zero {τ β : ℝ} (hτ : 0 < τ) (hβ : 0 < β) :
    IntegrableOn (fun u : ℝ ↦ Real.log (τ / u) ^ β) (Ioo 0 τ) := by
  have himg : (fun x : ℝ ↦ τ * x) '' Ioo 0 1 = Ioo 0 τ := by
    ext u; simp only [mem_image, mem_Ioo]
    constructor
    · rintro ⟨x, ⟨hx0, hx1⟩, rfl⟩
      exact ⟨mul_pos hτ hx0, by nlinarith⟩
    · rintro ⟨hu0, huτ⟩
      exact ⟨u / τ, ⟨div_pos hu0 hτ, (div_lt_one hτ).mpr huτ⟩, mul_div_cancel₀ u hτ.ne'⟩
  have hinj : InjOn (fun x : ℝ ↦ τ * x) (Ioo 0 1) := fun _ _ _ _ h ↦
    mul_left_cancel₀ hτ.ne' h
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivWithinAt (fun x : ℝ ↦ τ * x) τ (Ioo 0 1) x := fun x _ ↦ by
    simpa using ((hasDerivAt_id x).const_mul τ).hasDerivWithinAt
  rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hderiv hinj]
  have hbase : Integrable (fun x : ℝ ↦ τ * (-Real.log x) ^ β) (volume.restrict (Ioo 0 1)) :=
    (integrableOn_neg_log_rpow_Ioo_zero_one hβ).const_mul τ
  refine hbase.congr (EventuallyEq.of_eq (funext fun x ↦ ?_))
  rw [abs_of_pos hτ, smul_eq_mul, div_mul_cancel_left₀ hτ.ne', Real.log_inv]

private lemma setIntegral_log_div_rpow_Ioo_zero {τ β : ℝ} (hτ : 0 < τ) (hβ : 0 < β) :
    (∫ u in Ioo 0 τ, Real.log (τ / u) ^ β) = τ * Real.Gamma (β + 1) := by
  have himg : (fun x : ℝ ↦ τ * x) '' Ioo 0 1 = Ioo 0 τ := by
    ext u; simp only [mem_image, mem_Ioo]
    constructor
    · rintro ⟨x, ⟨hx0, hx1⟩, rfl⟩
      exact ⟨mul_pos hτ hx0, by nlinarith⟩
    · rintro ⟨hu0, huτ⟩
      exact ⟨u / τ, ⟨div_pos hu0 hτ, (div_lt_one hτ).mpr huτ⟩, mul_div_cancel₀ u hτ.ne'⟩
  have hinj : InjOn (fun x : ℝ ↦ τ * x) (Ioo 0 1) := fun _ _ _ _ h ↦
    mul_left_cancel₀ hτ.ne' h
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivWithinAt (fun x : ℝ ↦ τ * x) τ (Ioo 0 1) x := fun x _ ↦ by
    simpa using ((hasDerivAt_id x).const_mul τ).hasDerivWithinAt
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj,
    ← setIntegral_neg_log_rpow_Ioo_zero_one hβ, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
  rw [abs_of_pos hτ, smul_eq_mul, div_mul_cancel_left₀ hτ.ne', Real.log_inv]

/-- **Corollary 3 (weight modulus bound)**: For the logarithmic weight
$\omega(t) = (\ln(\mathrm{e} T / t))^{-\mu}$ with $\mu > 0$, there exists a constant $C > 0$
independent of $N$ such that for all $N \ge 1$ ($\tau = T / N$),
$\Lambda(\omega, \tau) \le C (\ln(\mathrm{e} T / \tau))^{\mu/p}$. -/
theorem weightModulus_logWeight_le {T p μ : ℝ} (hT : 0 < T) (hp : 1 < p) (hμ : 0 < μ) :
    ∃ C > 0, ∀ {N : ℕ}, 0 < N →
      weightModulus T p N (logWeight T μ) ≤
        C * (Real.log (Real.exp 1 * T / (T / (N : ℝ)))) ^ (μ / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  let β : ℝ := μ / (p - 1)
  have hβ : 0 < β := div_pos hμ hp1
  have hG : 0 < Real.Gamma (β + 1) := Real.Gamma_pos_of_pos (by linarith)
  let C : ℝ := ((2 : ℝ) ^ β * (1 + Real.Gamma (β + 1))) ^ ((p - 1) / p)
  have hC_pos : 0 < C := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨C, hC_pos, fun {N} hN ↦ ?_⟩
  let τ : ℝ := T / (N : ℝ)
  have hτ : 0 < τ := div_pos hT (Nat.cast_pos.mpr hN)
  have hτ_le_T : τ ≤ T := div_le_self hT.le (Nat.one_le_cast.mpr hN)
  let A : ℝ := Real.log (Real.exp 1 * T / τ)
  have hA_ge_one : 1 ≤ A := one_le_log_exp_mul_div hT hτ hτ_le_T
  have hA_pos : 0 < A := zero_lt_one.trans_le hA_ge_one
  refine weightModulus_le_of_forall T p N (logWeight T μ)
    (mul_nonneg hC_pos.le (Real.rpow_nonneg hA_pos.le _)) fun j hj ↦ ?_
  have hdual_eq : EqOn (fun s : ℝ ↦ (logWeight T μ s) ^ (-(1 / (p - 1))))
      (fun s : ℝ ↦ (Real.log (Real.exp 1 * T / s)) ^ β) (Ioo 0 T) := fun s hs ↦ by
    dsimp only
    have hL : 0 < Real.log (Real.exp 1 * T / s) :=
      zero_lt_one.trans (one_lt_log_exp_mul_div hT hs.1 hs.2)
    rw [logWeight_apply, ← Real.rpow_mul hL.le]
    congr 1; dsimp [β]; ring
  have hshift_img : (fun u : ℝ ↦ gridPoint T N j + u) '' Ioo 0 τ =
      Ioo (gridPoint T N j) (gridPoint T N (j + 1)) := by
    ext s; simp only [mem_image, mem_Ioo, gridPoint_succ]
    constructor
    · rintro ⟨u, ⟨hu0, huτ⟩, rfl⟩; exact ⟨by linarith, by linarith⟩
    · rintro ⟨hs0, hs1⟩; exact ⟨s - gridPoint T N j, ⟨by linarith, by linarith⟩, by ring⟩
  have hshift_inj : InjOn (fun u : ℝ ↦ gridPoint T N j + u) (Ioo 0 τ) := fun _ _ _ _ h ↦
    add_left_cancel h
  have hshift_deriv : ∀ u ∈ Ioo (0 : ℝ) τ,
      HasDerivWithinAt (fun u : ℝ ↦ gridPoint T N j + u) 1 (Ioo 0 τ) u := fun u _ ↦ by
    simpa using ((hasDerivAt_id u).const_add (gridPoint T N j)).hasDerivWithinAt
  have hpt_major : ∀ u ∈ Ioo 0 τ,
      (Real.log (Real.exp 1 * T / u)) ^ β ≤
        (2 : ℝ) ^ β * A ^ β + (2 : ℝ) ^ β * Real.log (τ / u) ^ β := fun u hu ↦ by
    have hLu : Real.log (Real.exp 1 * T / u) = A + Real.log (τ / u) := by
      dsimp [A]
      rw [← Real.log_mul (div_pos (mul_pos (Real.exp_pos 1) hT) hτ).ne'
        (div_pos hτ hu.1).ne']
      congr 1; field_simp [hτ.ne', hu.1.ne']
    have hlog_nn : 0 ≤ Real.log (τ / u) := Real.log_nonneg ((one_le_div hu.1).mpr hu.2.le)
    have hsum_le : A + Real.log (τ / u) ≤ 2 * max A (Real.log (τ / u)) := by
      have := le_max_left A (Real.log (τ / u))
      have := le_max_right A (Real.log (τ / u))
      linarith
    calc (Real.log (Real.exp 1 * T / u)) ^ β
      _ = (A + Real.log (τ / u)) ^ β := by rw [hLu]
      _ ≤ (2 * max A (Real.log (τ / u))) ^ β :=
          Real.rpow_le_rpow (by positivity) hsum_le hβ.le
      _ = (2 : ℝ) ^ β * max A (Real.log (τ / u)) ^ β :=
          Real.mul_rpow zero_le_two (le_max_of_le_left hA_pos.le)
      _ ≤ (2 : ℝ) ^ β * (A ^ β + Real.log (τ / u) ^ β) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rcases le_total A (Real.log (τ / u)) with h1 | h2
          · rw [max_eq_right h1]; linarith [Real.rpow_nonneg hA_pos.le β]
          · rw [max_eq_left h2]; linarith [Real.rpow_nonneg hlog_nn β]
      _ = (2 : ℝ) ^ β * A ^ β + (2 : ℝ) ^ β * Real.log (τ / u) ^ β := by ring
  have hint_major : IntegrableOn
      (fun u : ℝ ↦ (2 : ℝ) ^ β * A ^ β + (2 : ℝ) ^ β * Real.log (τ / u) ^ β) (Ioo 0 τ) :=
    (integrableOn_const (by simp)).add ((integrableOn_log_div_rpow_Ioo_zero hτ hβ).const_mul _)
  have hint_Lu : IntegrableOn (fun u : ℝ ↦ (Real.log (Real.exp 1 * T / u)) ^ β) (Ioo 0 τ) := by
    refine hint_major.mono' ?_ ?_
    · exact ((Real.measurable_log.comp (measurable_const.div measurable_id)).pow_const
        β).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hLu_nn : 0 ≤ (Real.log (Real.exp 1 * T / u)) ^ β :=
        Real.rpow_nonneg (zero_lt_one.trans
          (one_lt_log_exp_mul_div hT hu.1 (hu.2.trans_le hτ_le_T))).le β
      rw [Real.norm_of_nonneg hLu_nn]
      exact hpt_major u hu
  have hint_shift : IntegrableOn
      (fun u : ℝ ↦ (Real.log (Real.exp 1 * T / (gridPoint T N j + u))) ^ β) (Ioo 0 τ) := by
    refine hint_Lu.mono' ?_ ?_
    · exact ((Real.measurable_log.comp
        (measurable_const.div (measurable_const.add measurable_id))).pow_const
        β).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hmem_cell :
          gridPoint T N j + u ∈ Ioo (gridPoint T N j) (gridPoint T N (j + 1)) := by
        rw [gridPoint_succ]; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hmem_T := mem_Ioo_zero_T_of_mem_cell hT hN hj hmem_cell
      have hL_pos : 0 < Real.log (Real.exp 1 * T / (gridPoint T N j + u)) :=
        zero_lt_one.trans (one_lt_log_exp_mul_div hT hmem_T.1 hmem_T.2)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hL_pos.le β)]
      refine Real.rpow_le_rpow hL_pos.le (Real.log_le_log
        (div_pos (mul_pos (Real.exp_pos 1) hT) hmem_T.1) ?_) hβ.le
      have htj_nn : 0 ≤ gridPoint T N j := (gridPoint_mem_Icc hT.le (by omega : j ≤ N)).1
      exact div_le_div_of_nonneg_left (mul_pos (Real.exp_pos 1) hT).le hu.1 (by linarith)
  have hcell_eq :
      (∫ s in gridPoint T N j..gridPoint T N (j + 1),
        (logWeight T μ s) ^ (-(1 / (p - 1)))) =
      ∫ u in Ioo 0 τ, (Real.log (Real.exp 1 * T / (gridPoint T N j + u))) ^ β := by
    rw [integral_cell_eq_setIntegral_Ioo hT hN hj,
      setIntegral_congr_fun measurableSet_Ioo fun s hs ↦
        hdual_eq (mem_Ioo_zero_T_of_mem_cell hT hN hj hs),
      ← hshift_img, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hshift_deriv
        hshift_inj]
    refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
    simp
  have hcell_le :
      (∫ s in gridPoint T N j..gridPoint T N (j + 1),
        (logWeight T μ s) ^ (-(1 / (p - 1)))) ≤
        τ * ((2 : ℝ) ^ β * (1 + Real.Gamma (β + 1)) * A ^ β) := by
    rw [hcell_eq]
    have h1 : (∫ u in Ioo 0 τ, (Real.log (Real.exp 1 * T / (gridPoint T N j + u))) ^ β) ≤
        ∫ u in Ioo 0 τ, (Real.log (Real.exp 1 * T / u)) ^ β := by
      refine setIntegral_mono_on hint_shift hint_Lu measurableSet_Ioo fun u hu ↦ ?_
      have hmem_cell :
          gridPoint T N j + u ∈ Ioo (gridPoint T N j) (gridPoint T N (j + 1)) := by
        rw [gridPoint_succ]; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hmem_T := mem_Ioo_zero_T_of_mem_cell hT hN hj hmem_cell
      have hL_pos : 0 < Real.log (Real.exp 1 * T / (gridPoint T N j + u)) :=
        zero_lt_one.trans (one_lt_log_exp_mul_div hT hmem_T.1 hmem_T.2)
      refine Real.rpow_le_rpow hL_pos.le (Real.log_le_log
        (div_pos (mul_pos (Real.exp_pos 1) hT) hmem_T.1) ?_) hβ.le
      have htj_nn : 0 ≤ gridPoint T N j := (gridPoint_mem_Icc hT.le (by omega : j ≤ N)).1
      exact div_le_div_of_nonneg_left (mul_pos (Real.exp_pos 1) hT).le hu.1 (by linarith)
    have h2 : (∫ u in Ioo 0 τ, (Real.log (Real.exp 1 * T / u)) ^ β) ≤
        ∫ u in Ioo 0 τ, ((2 : ℝ) ^ β * A ^ β + (2 : ℝ) ^ β * Real.log (τ / u) ^ β) :=
      setIntegral_mono_on hint_Lu hint_major measurableSet_Ioo hpt_major
    have h3 : (∫ u in Ioo 0 τ, ((2 : ℝ) ^ β * A ^ β + (2 : ℝ) ^ β * Real.log (τ / u) ^ β)) =
        τ * ((2 : ℝ) ^ β * A ^ β) + (2 : ℝ) ^ β * (τ * Real.Gamma (β + 1)) := by
      rw [integral_add (integrableOn_const (by simp))
          ((integrableOn_log_div_rpow_Ioo_zero hτ hβ).const_mul _),
        setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero,
        ENNReal.toReal_ofReal hτ.le, smul_eq_mul, integral_const_mul,
        setIntegral_log_div_rpow_Ioo_zero hτ hβ]
    have h1_le_A : 1 ≤ A ^ β := Real.one_le_rpow hA_ge_one hβ.le
    have h4 : τ * ((2 : ℝ) ^ β * A ^ β) + (2 : ℝ) ^ β * (τ * Real.Gamma (β + 1)) ≤
        τ * ((2 : ℝ) ^ β * (1 + Real.Gamma (β + 1)) * A ^ β) := by
      have hG_le : Real.Gamma (β + 1) ≤ Real.Gamma (β + 1) * A ^ β :=
        le_mul_of_one_le_right hG.le h1_le_A
      have hmul : (2 : ℝ) ^ β * (τ * Real.Gamma (β + 1)) ≤
          (2 : ℝ) ^ β * (τ * (Real.Gamma (β + 1) * A ^ β)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hG_le hτ.le) (by positivity)
      nlinarith
    exact h1.trans (h2.trans (h3 ▸ h4))
  have hnn_lhs : 0 ≤ (1 / τ) *
      ∫ s in gridPoint T N j..gridPoint T N (j + 1),
        (logWeight T μ s) ^ (-(1 / (p - 1))) := by
    rw [hcell_eq]
    refine mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioo fun u hu ↦ ?_)
    have hmem_cell :
        gridPoint T N j + u ∈ Ioo (gridPoint T N j) (gridPoint T N (j + 1)) := by
      rw [gridPoint_succ]; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hmem_T := mem_Ioo_zero_T_of_mem_cell hT hN hj hmem_cell
    exact Real.rpow_nonneg
      (zero_lt_one.trans (one_lt_log_exp_mul_div hT hmem_T.1 hmem_T.2)).le β
  have hmul_le : (1 / τ) *
      (∫ s in gridPoint T N j..gridPoint T N (j + 1),
        (logWeight T μ s) ^ (-(1 / (p - 1)))) ≤
      (2 : ℝ) ^ β * (1 + Real.Gamma (β + 1)) * A ^ β := by
    refine (mul_le_mul_of_nonneg_left hcell_le (by positivity)).trans_eq ?_
    rw [one_div, inv_mul_cancel_left₀ hτ.ne']
  refine (Real.rpow_le_rpow hnn_lhs hmul_le (by positivity : 0 ≤ (p - 1) / p)).trans_eq ?_
  rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hA_pos.le _), ← Real.rpow_mul hA_pos.le]
  congr 2; dsimp [β]; field_simp [hp1.ne', hp0.ne']

/-- **Corollary 3**: For the logarithmic weight $\omega(t) = (\ln(\mathrm{e} T / t))^{-\mu}$
($\mu > 0$), substituting the logarithmic weight modulus bound into the general L1 truncation
error estimate yields a constant $C > 0$ independent of $N$ and $n$ such that
$R_n(y) \le C \tau^{2 - \alpha - 1/p} (\ln(\mathrm{e} T / \tau))^{\mu/p}
\|y\|_{W^{2,p}_\omega(0, T)}$. -/
theorem l1_truncation_error_logWeight_of_bound {α T p μ C₀ : ℝ} (hT : 0 < T) (hp : 1 < p)
    (hμ : 0 < μ) (hC₀ : 0 ≤ C₀) {y : ℝ → ℝ}
    (hThm1 : ∀ {N n : ℕ}, 0 < N → n ≤ N →
      truncationError α T N y n ≤
        C₀ * (T / (N : ℝ)) ^ (2 - α - 1 / p) * weightModulus T p N (logWeight T μ) *
          weightedSobolevNorm T 2 p (logWeight T μ) y) :
    ∃ C > 0, ∀ {N n : ℕ}, 0 < N → n ≤ N →
      truncationError α T N y n ≤
        C * (T / (N : ℝ)) ^ (2 - α - 1 / p) *
          (Real.log (Real.exp 1 * T / (T / (N : ℝ)))) ^ (μ / p) *
          weightedSobolevNorm T 2 p (logWeight T μ) y := by
  obtain ⟨K, hK_pos, hWM⟩ := weightModulus_logWeight_le hT hp hμ
  have hnorm_nn : 0 ≤ weightedSobolevNorm T 2 p (logWeight T μ) y :=
    weightedSobolevNorm_nonneg 2 p
      (fun t ht ↦ Real.rpow_nonneg
        (zero_lt_one.trans (one_lt_log_exp_mul_div hT ht.1 ht.2)).le (-μ)) y
  refine ⟨(C₀ + 1) * K, by positivity, fun {N n} hN hn ↦ ?_⟩
  let τ : ℝ := T / (N : ℝ)
  have hτ : 0 < τ := div_pos hT (Nat.cast_pos.mpr hN)
  refine (hThm1 hN hn).trans ?_
  have h1 : C₀ * τ ^ (2 - α - 1 / p) * weightModulus T p N (logWeight T μ) *
      weightedSobolevNorm T 2 p (logWeight T μ) y ≤
      (C₀ + 1) * τ ^ (2 - α - 1 / p) *
        (K * (Real.log (Real.exp 1 * T / τ)) ^ (μ / p)) *
        weightedSobolevNorm T 2 p (logWeight T μ) y := by
    have hcoeff : C₀ * τ ^ (2 - α - 1 / p) * weightModulus T p N (logWeight T μ) ≤
        (C₀ + 1) * τ ^ (2 - α - 1 / p) *
          (K * (Real.log (Real.exp 1 * T / τ)) ^ (μ / p)) :=
      mul_le_mul
        (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hτ.le _))
        (hWM hN)
        (weightModulus_nonneg hT.le p N fun t ht ↦
          Real.rpow_nonneg
            (zero_lt_one.trans (one_lt_log_exp_mul_div hT ht.1 ht.2)).le (-μ))
        (mul_nonneg (by positivity) (Real.rpow_nonneg hτ.le _))
    exact mul_le_mul_of_nonneg_right hcoeff hnorm_nn
  refine h1.trans_eq ?_
  ring

/-- **Corollary 3 (L1 truncation error for logarithmic weights)**:
For $0 < \alpha < 1$, $1 < p < \infty$, $0 < T$, $\mu > 0$, and $y \in W^{2,p}_\omega(0, T)$
with $\omega(t) = (\ln(\mathrm{e} T / t))^{-\mu}$, there exists a constant $C > 0$ independent
of $N$ and $n$ such that for all $N \ge 1$ and $0 \le n \le N$ ($\tau = T / N$),
$$R_n(y) \le C \tau^{2 - \alpha - 1/p} (\ln(\mathrm{e} T / \tau))^{\mu/p}
\|y\|_{W^{2,p}_\omega(0, T)}.$$ -/
theorem l1_truncation_error_logWeight {α T p μ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hp : 1 < p)
    (hT : 0 < T) (hμ : 0 < μ) {y : ℝ → ℝ}
    (hy : MemWeightedSobolev T 2 p (logWeight T μ) y) :
    ∃ C > 0, ∀ {N n : ℕ}, 0 < N → n ≤ N →
      truncationError α T N y n ≤
        C * (T / (N : ℝ)) ^ (2 - α - 1 / p) *
          (Real.log (Real.exp 1 * T / (T / (N : ℝ)))) ^ (μ / p) *
          weightedSobolevNorm T 2 p (logWeight T μ) y := by
  have hω := isIntervalMuckenhouptWeight_logWeight hT hp hμ
  obtain ⟨C₀, hC₀_pos, hThm1⟩ := l1_truncation_error_bound hα0 hα1 hp
  exact l1_truncation_error_logWeight_of_bound hT hp hμ hC₀_pos.le
    fun hN hn ↦ hThm1 hT hω hN hn hy

end LogWeight

end Papers.arxiv_2604_22470

end
