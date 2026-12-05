module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Himanshu Kumar Dwivedi, Matthias Ehrhardt,
   Rajeev, "Alikhanov-XfPINNs: Adaptive Physics-Informed Learning for Nonlinear Fractional PDEs
   on Nonuniform Meshes", arXiv:2605.01305, https://arxiv.org/abs/2605.01305. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2605_01305.SOEQuadrature

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Sum-of-Exponentials Approximation of the Fractional Kernel

Formalizes the Jiang–Zhang–Zhang–Zhang sum-of-exponentials (SOE) approximation of the
Riemann–Liouville fractional kernel $\omega_{1-\alpha}(t) = t^{-\alpha}/\Gamma(1-\alpha)$
(`Papers.«arxiv-2605.01305».rlKernel`) from Section 2.2.3 (`\label{SOE_lemma}`) of Himanshu Kumar
Dwivedi, Matthias Ehrhardt, and Rajeev, *Alikhanov-XfPINNs: Adaptive Physics-Informed Learning for
Nonlinear Fractional PDEs on Nonuniform Meshes* (`arXiv:2605.01305`,
<https://arxiv.org/abs/2605.01305>).

## Main declarations

* `Papers.«arxiv-2605.01305».soeSurrogate`, `Papers.«arxiv-2605.01305».soeSurrogate_pos`,
  `Papers.«arxiv-2605.01305».contDiff_soeSurrogate`,
  `Papers.«arxiv-2605.01305».soeSurrogate_le_sum_weights`, and
  `Papers.«arxiv-2605.01305».integral_soeSurrogate_eq`: sum-of-exponentials surrogate
  $S(t) = \sum_{l=1}^{N_q} \nu_l e^{-s_l t}$ and its positivity, smoothness, uniform bound, and
  short-time integral identity.
* `Papers.«arxiv-2605.01305».soeApproximation_exists`: Lemma 2.2 (`\label{SOE_lemma}`),
  establishing uniform error $\le \epsilon$ on $[\Delta t, T]$, positivity, smoothness, short-time
  integral bounds, and the universal node-count bound
  $N_q \le C \bigl(\log(1/\epsilon)(\log\log(1/\epsilon) + \log(T/\Delta t)) +
  \log(1/\Delta t)(\log\log(1/\epsilon) + \log(1/\Delta t)) + 1\bigr)$.
* `Papers.«arxiv-2605.01305».soeApproximation_log_complexity` and
  `Papers.«arxiv-2605.01305».soeApproximation_logSq_complexity`: the asymptotic node-count
  corollaries $N_q = O(\log N)$ (fixed $\Delta t$, $T = N \Delta t$) and $N_q = O(\log^2 N)$
  (fixed $T$, $\Delta t = T / N$) noted following `\eqref{recursive_1}`.
* `Papers.«arxiv-2605.01305».soeApproximation_benchmark_witness`: non-vacuity instantiation at
  $\alpha = 1/2$, $\epsilon = 1/4$, $\Delta t = 1/2$, $T = 2$.

## Source correspondence

* `arXiv_preprint.tex`, Section 2.2.3 (`\label{SOE_lemma}`,
  lines 434–452, and the complexity remark on line 490).
-/

namespace Papers.arxiv_2605_01305

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

/-! ### 1. Geometric Series and Node-Count Algebra -/

private lemma exp_one_lt_three : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
private lemma half_lt_log_two : (1 : ℝ) / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]

private lemma sin_pi_mul_div_pi_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    0 < Real.sin (Real.pi * α) / Real.pi :=
  div_pos (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hα0)
    (mul_lt_of_lt_one_right Real.pi_pos hα1)) Real.pi_pos

private lemma sin_pi_mul_div_pi_le_alpha {α : ℝ} (hα0 : 0 < α) :
    Real.sin (Real.pi * α) / Real.pi ≤ α := by
  rw [div_le_iff₀ Real.pi_pos, mul_comm α Real.pi]; exact Real.sin_le (mul_pos Real.pi_pos hα0).le

private lemma sin_pi_mul_div_pi_lt_one (α : ℝ) : Real.sin (Real.pi * α) / Real.pi < 1 :=
  (div_lt_one Real.pi_pos).mpr
    ((Real.sin_le_one _).trans_lt (lt_trans (by norm_num) Real.pi_gt_three))

private lemma L_mul_log_L_ge {L : ℝ} (hL : Real.log 2 < L) : -(1 / 2 : ℝ) ≤ L * Real.log L := by
  have hL_pos : 0 < L := lt_trans (by norm_num) (half_lt_log_two.trans hL)
  rcases le_or_gt 1 L with h1L | hL1
  · linarith [mul_nonneg hL_pos.le (Real.log_nonneg h1L)]
  · have hexp : -Real.log L ≤ Real.exp (-Real.log L - 1) := by
      linarith [Real.add_one_le_exp (-Real.log L - 1)]
    rw [Real.exp_sub, Real.exp_neg, Real.exp_log hL_pos] at hexp
    have hexp_ge : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hmul := mul_le_mul_of_nonneg_left
      (hexp.trans (div_le_div_of_nonneg_left (by positivity) (by norm_num) hexp_ge)) hL_pos.le
    rw [mul_div_assoc', mul_inv_cancel₀ hL_pos.ne', one_div] at hmul; linarith

private lemma neg_one_lt_log {L : ℝ} (hL : Real.log 2 < L) : -1 < Real.log L := by
  have h1 : Real.exp (-1 : ℝ) < L := by
    have hexp_inv : (Real.exp 1)⁻¹ < 1 / 2 := by
      rw [← one_div]
      exact one_div_lt_one_div_of_lt (by norm_num) (lt_trans (by norm_num) Real.exp_one_gt_d9)
    rw [Real.exp_neg]; linarith [half_lt_log_two]
  exact (Real.log_exp (-1)).symm ▸ Real.log_lt_log (Real.exp_pos _) h1

private lemma nodeCount_algebra {L M R : ℝ} (hL : Real.log 2 < L) (hR : 0 ≤ R) :
    let E := L * (Real.log L + R) + M * (Real.log L + M) + 1
    (1 / 4 : ℝ) ≤ E ∧ L * R ≤ E ∧ L * Real.log L ≤ 4 * E ∧
      (0 ≤ M → M ^ 2 ≤ 6 * E) ∧ (0 ≤ M → M * Real.log L ≤ 10 * E) ∧
      L ≤ 4 * E + 3 ∧ (0 ≤ M → M ≤ 6 * E + 1) := by
  intro E
  have hL_pos : 0 < L := lt_trans (by norm_num) (half_lt_log_two.trans hL)
  have hLlog_ge := L_mul_log_L_ge hL
  have hE_decomp : E = L * R + (M + Real.log L / 2) ^ 2 +
      (L * Real.log L - (Real.log L) ^ 2 / 4 + 1) := by dsimp [E]; ring
  have hgL : (1 / 4 : ℝ) ≤ L * Real.log L - (Real.log L) ^ 2 / 4 + 1 := by
    rcases le_or_gt 1 L with h1L | hL1
    · have hlog_le : Real.log L ≤ L := by
        linarith [Real.add_one_le_exp (Real.log L), Real.exp_log hL_pos]
      have hsq : (Real.log L) ^ 2 ≤ L * Real.log L :=
        (sq (Real.log L)).symm ▸ mul_le_mul_of_nonneg_right hlog_le (Real.log_nonneg h1L)
      linarith
    · have hlog_gt := neg_one_lt_log hL; have hlog_neg := Real.log_neg hL_pos hL1
      have hsq1 : (Real.log L) ^ 2 ≤ 1 := by nlinarith
      linarith
  have hLR : 0 ≤ L * R := mul_nonneg hL_pos.le hR
  have hsq_M : 0 ≤ (M + Real.log L / 2) ^ 2 := sq_nonneg _
  have hE_ge : (1 / 4 : ℝ) ≤ E := by linarith
  have hLR_le : L * R ≤ E := by linarith
  have hLlogL_le : L * Real.log L ≤ 4 * E := by
    rcases le_or_gt 1 L with h1L | hL1
    · have hlog_le : Real.log L ≤ L := by
        linarith [Real.add_one_le_exp (Real.log L), Real.exp_log hL_pos]
      have hsq : (Real.log L) ^ 2 ≤ L * Real.log L :=
        (sq (Real.log L)).symm ▸ mul_le_mul_of_nonneg_right hlog_le (Real.log_nonneg h1L)
      linarith
    · linarith [mul_nonpos_of_nonneg_of_nonpos hL_pos.le (Real.log_neg hL_pos hL1).le]
  have hsq_E : (Real.log L) ^ 2 ≤ 32 * E := by
    have : 4 ≤ 16 * E := by linarith
    linarith
  have hM_term : M * (Real.log L + M) ≤ E := by
    have h1 : E = L * R + (L * Real.log L + 1) + M * (Real.log L + M) := by dsimp [E]; ring
    linarith
  refine ⟨hE_ge, hLR_le, hLlogL_le, ?_, ?_, ?_, ?_⟩
  · intro _; nlinarith [sq_nonneg (M + Real.log L)]
  · intro _; have hM2 : M ^ 2 ≤ 6 * E := by nlinarith [sq_nonneg (M + Real.log L)]
    nlinarith [sq_nonneg (2 * M - Real.log L)]
  · rcases le_or_gt 3 L with h3L | hL3
    · have h1 : 1 ≤ Real.log L := (Real.log_exp 1).symm ▸
        (Real.log_lt_log (Real.exp_pos 1) (exp_one_lt_three.trans_le h3L)).le
      linarith [le_mul_of_one_le_right hL_pos.le h1]
    · linarith
  · intro _; have hM2 : M ^ 2 ≤ 6 * E := by nlinarith [sq_nonneg (M + Real.log L)]
    nlinarith [sq_nonneg (M - 1)]

private lemma nodeCount_poly_combine {L M R E S1 S2 S3 logL logM1 : ℝ}
    (hL : 0 ≤ L) (hM : 0 ≤ M) (hE : 1 / 4 ≤ E)
    (hLR : L * R ≤ E) (hLlL : L * logL ≤ 4 * E) (hM2 : M ^ 2 ≤ 6 * E)
    (hMlL : M * logL ≤ 10 * E) (hL_le : L ≤ 4 * E + 3) (hM_le : M ≤ 6 * E + 1)
    (hR_le : R ≤ 2 * E) (hlL_le : logL ≤ 4 * E) (hlM1_le : logM1 ≤ M)
    (hLlM1 : L * logM1 ≤ 10 * E + 2 * L) (hMlM1 : M * logM1 ≤ M ^ 2)
    (hS1 : S1 ≤ 2 * R + 1) (hS23 : S2 + S3 ≤ 2 * min M R + 2 * logL + 2 * logM1 + 10) :
    (4 * L + 4 * M + 20) + (S1 * (4 * L + 22) + (S2 + S3) * (4 * L + 4 * M + 22)) ≤
      4000 * E := by
  have hminM : min M R ≤ M := min_le_left _ _
  have hLmin : L * min M R ≤ E := (mul_le_mul_of_nonneg_left (min_le_right _ _) hL).trans hLR
  have hMmin : M * min M R ≤ 6 * E :=
    ((mul_le_mul_of_nonneg_left hminM hM).trans_eq (sq M).symm).trans hM2
  have hP1 : S1 * (4 * L + 22) ≤ 8 * (L * R) + 44 * R + 4 * L + 22 := by
    calc S1 * (4 * L + 22)
        ≤ (2 * R + 1) * (4 * L + 22) := mul_le_mul_of_nonneg_right hS1 (by linarith)
      _ = 8 * (L * R) + 44 * R + 4 * L + 22 := by ring
  have hP2 : (S2 + S3) * (4 * L + 4 * M + 22) ≤
      8 * (L * min M R) + 8 * (M * min M R) + 44 * min M R +
      8 * (L * logL) + 8 * (M * logL) + 44 * logL +
      8 * (L * logM1) + 8 * (M * logM1) + 44 * logM1 +
      40 * L + 40 * M + 220 := by
    calc (S2 + S3) * (4 * L + 4 * M + 22)
        ≤ (2 * min M R + 2 * logL + 2 * logM1 + 10) * (4 * L + 4 * M + 22) :=
          mul_le_mul_of_nonneg_right hS23 (by linarith)
      _ = 8 * (L * min M R) + 8 * (M * min M R) + 44 * min M R +
          8 * (L * logL) + 8 * (M * logL) + 44 * logL +
          8 * (L * logM1) + 8 * (M * logM1) + 44 * logM1 +
          40 * L + 40 * M + 220 := by ring
  linarith

/-! ### 2. Sum-of-Exponentials Surrogate and Error Decomposition -/

/-- Sum-of-exponentials surrogate $S(t) = \sum_{l=1}^{N_q} \nu_l e^{-s_l t}$. -/
noncomputable def soeSurrogate {Nq : ℕ} (s ν : Fin Nq → ℝ) (t : ℝ) : ℝ :=
  ∑ l : Fin Nq, ν l * Real.exp (-s l * t)

/-- Definitional unfolding of `soeSurrogate`. -/
theorem soeSurrogate_def {Nq : ℕ} (s ν : Fin Nq → ℝ) (t : ℝ) :
    soeSurrogate s ν t = ∑ l : Fin Nq, ν l * Real.exp (-s l * t) := rfl

/-- Evaluation of `soeSurrogate`. -/
@[simp, grind =]
theorem soeSurrogate_apply {Nq : ℕ} (s ν : Fin Nq → ℝ) (t : ℝ) :
    soeSurrogate s ν t = ∑ l : Fin Nq, ν l * Real.exp (-s l * t) := rfl

/-- Strict positivity of `soeSurrogate` when $N_q \ge 1$ and $\nu_l > 0$. -/
theorem soeSurrogate_pos {Nq : ℕ} (hN : 1 ≤ Nq) {s ν : Fin Nq → ℝ} (hν : ∀ l, 0 < ν l) (t : ℝ) :
    0 < soeSurrogate s ν t :=
  Finset.sum_pos (fun l _ ↦ mul_pos (hν l) (Real.exp_pos _)) ⟨⟨0, hN⟩, Finset.mem_univ _⟩

/-- Infinite smoothness of `soeSurrogate` on $\mathbb{R}$. -/
theorem contDiff_soeSurrogate {Nq : ℕ} (s ν : Fin Nq → ℝ) : ContDiff ℝ ⊤ (soeSurrogate s ν) := by
  unfold soeSurrogate; fun_prop

/-- Uniform upper bound $S(t) \le \sum_l \nu_l$ for $t \ge 0$ when $s_l > 0$ and $\nu_l > 0$. -/
theorem soeSurrogate_le_sum_weights {Nq : ℕ} {s ν : Fin Nq → ℝ}
    (hs : ∀ l, 0 < s l) (hν : ∀ l, 0 < ν l) {t : ℝ} (ht : 0 ≤ t) :
    soeSurrogate s ν t ≤ ∑ l : Fin Nq, ν l :=
  Finset.sum_le_sum fun l _ ↦
    mul_le_of_le_one_right (hν l).le (Real.exp_le_one_iff.mpr (by nlinarith [hs l]))

/-- Exact integral of `soeSurrogate` over $[0, \Delta t]$ in terms of `integratedExpKernel`. -/
theorem integral_soeSurrogate_eq {Nq : ℕ} (s ν : Fin Nq → ℝ) (Δt : ℝ) :
    ∫ t in (0 : ℝ)..Δt, soeSurrogate s ν t = ∑ l : Fin Nq, ν l * integratedExpKernel Δt (s l) := by
  simp only [soeSurrogate_def, integratedExpKernel_def]
  rw [intervalIntegral.integral_finsetSum fun l _ ↦
    (by fun_prop : Continuous fun t : ℝ ↦ ν l * Real.exp (-s l * t)).intervalIntegrable 0 Δt]
  exact Finset.sum_congr rfl fun l _ ↦ intervalIntegral.integral_const_mul _ _

private lemma two_pow_ceil_div_log_two_ge {B : ℝ} (hB : 0 < B) :
    B ≤ (2 : ℝ) ^ (Nat.ceil (Real.log B / Real.log 2)) := by
  have hmul : Real.log B ≤ (Nat.ceil (Real.log B / Real.log 2) : ℝ) * Real.log 2 :=
    (div_le_iff₀ (Real.log_pos (by norm_num))).mp (Nat.le_ceil _)
  calc B = Real.exp (Real.log B) := (Real.exp_log hB).symm
    _ ≤ Real.exp ((Nat.ceil (Real.log B / Real.log 2) : ℝ) * Real.log 2) := Real.exp_le_exp.mpr hmul
    _ = (2 : ℝ) ^ (Nat.ceil (Real.log B / Real.log 2)) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), mul_comm]

private lemma ceil_log_div_log_two_le (m : ℕ) {B A : ℝ} (hBA : Real.log B ≤ A) :
    (max m (Nat.ceil (Real.log B / Real.log 2)) : ℝ) + 1 ≤ 2 * max A 0 + (m : ℝ) + 2 := by
  have hlog2_inv : (Real.log 2)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith [half_lt_log_two]) (by norm_num)]; linarith [half_lt_log_two]
  have hceil : (Nat.ceil (Real.log B / Real.log 2) : ℝ) ≤ max (Real.log B / Real.log 2) 0 + 1 := by
    rcases le_or_gt (Real.log B / Real.log 2) 0 with h | h
    · rw [Nat.ceil_eq_zero.mpr h, max_eq_right h]; norm_num
    · rw [max_eq_left h.le]; exact (Nat.ceil_lt_add_one h.le).le
  have hdiv : max (Real.log B / Real.log 2) 0 ≤ 2 * max A 0 := by
    rcases le_or_gt (Real.log B / Real.log 2) 0 with h | h
    · rw [max_eq_right h]; positivity
    · rw [max_eq_left h.le, div_eq_mul_inv, mul_comm _ (Real.log 2)⁻¹]
      have hlog_nn : 0 ≤ Real.log B :=
        ((div_pos_iff_of_pos_right (by linarith [half_lt_log_two])).mp h).le
      exact mul_le_mul hlog2_inv (hBA.trans (le_max_left A 0)) hlog_nn (by norm_num)
  have hcast : (max m (Nat.ceil (Real.log B / Real.log 2)) : ℝ) =
      max (m : ℝ) (Nat.ceil (Real.log B / Real.log 2) : ℝ) := by simp
  rw [hcast]
  linarith [max_le (by linarith [le_max_right A 0] : (m : ℝ) ≤ 2 * max A 0 + (m : ℝ) + 1)
    (by linarith : (Nat.ceil (Real.log B / Real.log 2) : ℝ) ≤ 2 * max A 0 + (m : ℝ) + 1)]

private lemma log_nat_le_of_lt_exp_pow {n k : ℕ} (hn : (n : ℝ) < (2.7 : ℝ) ^ k) :
    Real.log (n : ℝ) ≤ k := by
  cases n with
  | zero => simp
  | succ m =>
    have hn_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hexp : ((m + 1 : ℕ) : ℝ) < Real.exp k := by
      calc ((m + 1 : ℕ) : ℝ) < (2.7 : ℝ) ^ k := hn
        _ ≤ (Real.exp 1) ^ k := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) k
        _ = Real.exp k := by rw [← Real.exp_nat_mul, mul_one]
    exact (Real.log_lt_log hn_pos hexp).le.trans (by rw [Real.log_exp])

private lemma dyadic_int_sub_le_one {α Δt cα B S_A : ℝ}
    (hΔt : 0 < Δt) (hcα : 0 ≤ cα) (hB : 0 ≤ B)
    {A : ℕ → ℝ} (hA_pos : ∀ j, 0 < A j) {nDy : ℕ → ℕ}
    (G : Finset ℕ) (hG_B : ∀ j ∈ G, (2 : ℝ) ^ (-(nDy j : ℤ)) ≤ B)
    (hG_sum : cα * ∑ j ∈ G, (A j) ^ α ≤ S_A) :
    cα * ∑ j ∈ G, 4 * (A j) ^ α * min Δt (3 / A j) * (2 : ℝ) ^ (-(nDy j : ℤ)) ≤
      4 * Δt * B * S_A := by
  have hle : ∑ j ∈ G, 4 * (A j) ^ α * min Δt (3 / A j) * (2 : ℝ) ^ (-(nDy j : ℤ)) ≤
      4 * Δt * B * ∑ j ∈ G, (A j) ^ α := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j hj ↦ ?_
    have hAp : 0 ≤ (A j) ^ α := Real.rpow_nonneg (hA_pos j).le _
    calc 4 * (A j) ^ α * min Δt (3 / A j) * (2 : ℝ) ^ (-(nDy j : ℤ))
        ≤ 4 * (A j) ^ α * Δt * B :=
          mul_le_mul (mul_le_mul_of_nonneg_left (min_le_left Δt (3 / A j)) (by positivity))
            (hG_B j hj) (by positivity) (by positivity)
      _ = 4 * Δt * B * (A j) ^ α := by ring
  calc cα * ∑ j ∈ G, 4 * (A j) ^ α * min Δt (3 / A j) * (2 : ℝ) ^ (-(nDy j : ℤ))
      ≤ cα * (4 * Δt * B * ∑ j ∈ G, (A j) ^ α) := mul_le_mul_of_nonneg_left hle hcα
    _ = 4 * Δt * B * (cα * ∑ j ∈ G, (A j) ^ α) := by ring
    _ ≤ 4 * Δt * B * S_A := mul_le_mul_of_nonneg_left hG_sum (by positivity)

private lemma dyadic_int_one_lt {α Δt B : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hΔt : 0 < Δt) (hB : 0 ≤ B)
    {A : ℕ → ℝ} (hA_pos : ∀ j, 0 < A j) (hA_step : ∀ j, A (j + 1) = 2 * A j)
    {nDy : ℕ → ℕ} (G : Finset ℕ)
    (hG_gt : ∀ j ∈ G, 1 < A j * Δt) (hG_B : ∀ j ∈ G, (2 : ℝ) ^ (-(nDy j : ℤ)) ≤ B) :
    (Real.sin (Real.pi * α) / Real.pi) *
      ∑ j ∈ G, 4 * (A j) ^ α * min Δt (3 / A j) * (2 : ℝ) ^ (-(nDy j : ℤ)) ≤
      48 * Δt ^ (1 - α) * B := by
  let cα : ℝ := Real.sin (Real.pi * α) / Real.pi
  have hcα : 0 ≤ cα := (sin_pi_mul_div_pi_pos hα0 hα1).le
  let x : ℕ → ℝ := fun j ↦ A j * Δt
  have hx_step : ∀ j, x (j + 1) = 2 * x j := fun j ↦ by dsimp [x]; rw [hA_step]; ring
  have hgeom : cα * ∑ j ∈ G, (A j) ^ (α - 1) ≤ 4 * Δt ^ (1 - α) := by
    have h1 : ∑ j ∈ G, (A j) ^ (α - 1) = Δt ^ (1 - α) * ∑ j ∈ G, x j ^ (α - 1) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [x]; rw [Real.mul_rpow (hA_pos j).le hΔt.le]
      calc (A j) ^ (α - 1) = (A j) ^ (α - 1) * (Δt ^ (α - 1) * Δt ^ (1 - α)) := by
              rw [← Real.rpow_add hΔt, show (α - 1) + (1 - α : ℝ) = 0 by ring,
                Real.rpow_zero, mul_one]
        _ = Δt ^ (1 - α) * ((A j) ^ (α - 1) * Δt ^ (α - 1)) := by ring
    have hsin : cα * ∑ j ∈ G, x j ^ (α - 1) ≤ 4 :=
      sin_div_pi_mul_sum_rpow_sub_one_le_of_one_lt hα0 hα1 hx_step G hG_gt
    have hmul := mul_le_mul_of_nonneg_left hsin (Real.rpow_nonneg hΔt.le (1 - α))
    rw [h1, ← mul_assoc, mul_comm cα (Δt ^ (1 - α)), mul_assoc]
    exact hmul.trans_eq (mul_comm _ 4)
  have hle : ∑ j ∈ G, 4 * (A j) ^ α * min Δt (3 / A j) * (2 : ℝ) ^ (-(nDy j : ℤ)) ≤
      12 * B * ∑ j ∈ G, (A j) ^ (α - 1) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j hj ↦ ?_
    have hpow_eq : (A j) ^ α * (3 / A j) = 3 * (A j) ^ (α - 1) := by
      rw [div_eq_mul_inv, ← mul_assoc, mul_comm ((A j) ^ α) 3, mul_assoc,
        ← Real.rpow_neg_one (A j), ← Real.rpow_add (hA_pos j), ← sub_eq_add_neg]
    have hAp : 0 ≤ (A j) ^ α := Real.rpow_nonneg (hA_pos j).le _
    have h3A : 0 ≤ 3 / A j := div_nonneg (by norm_num) (hA_pos j).le
    calc 4 * (A j) ^ α * min Δt (3 / A j) * (2 : ℝ) ^ (-(nDy j : ℤ))
        ≤ 4 * (A j) ^ α * (3 / A j) * B :=
          mul_le_mul (mul_le_mul_of_nonneg_left (min_le_right Δt (3 / A j)) (by positivity))
            (hG_B j hj) (by positivity) (by positivity)
      _ = 4 * B * ((A j) ^ α * (3 / A j)) := by ring
      _ = 12 * B * (A j) ^ (α - 1) := by rw [hpow_eq]; ring
  calc cα * ∑ j ∈ G, 4 * (A j) ^ α * min Δt (3 / A j) * (2 : ℝ) ^ (-(nDy j : ℤ))
      ≤ cα * (12 * B * ∑ j ∈ G, (A j) ^ (α - 1)) := mul_le_mul_of_nonneg_left hle hcα
    _ = 12 * B * (cα * ∑ j ∈ G, (A j) ^ (α - 1)) := by ring
    _ ≤ 12 * B * (4 * Δt ^ (1 - α)) := mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = 48 * Δt ^ (1 - α) * B := by ring

private lemma soe_dyadic_exp_err {α ε Δt Mstar : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hΔt : 0 < Δt) (hMstar_ge1 : 1 ≤ Mstar)
    (hΔt_le : Δt ^ (-α) ≤ Mstar) {A : ℕ → ℝ} (hA_pos : ∀ j, 0 < A j)
    (hA_step : ∀ j, A (j + 1) = 2 * A j) (J nLow nHigh : ℕ)
    (h2L : (2 : ℝ) ^ (-(nLow : ℤ)) ≤ ε / 240)
    (h2H : (2 : ℝ) ^ (-(nHigh : ℤ)) ≤ ε / (240 * Mstar)) :
    let cα := Real.sin (Real.pi * α) / Real.pi
    let nDy : ℕ → ℕ := fun j ↦ if A j ≤ 1 then nLow else nHigh
    cα * ∑ j ∈ Finset.range J,
      4 * (A j) ^ α * Real.exp (-(7 / 8 * A j * Δt)) * (2 : ℝ) ^ (-(nDy j : ℤ)) ≤ ε / 2 := by
  intro cα nDy
  have hcα_pos : 0 < cα := sin_pi_mul_div_pi_pos hα0 hα1
  have hε0 : 0 ≤ ε := by
    have : (0 : ℝ) < (2 : ℝ) ^ (-(nLow : ℤ)) := by positivity
    linarith
  let F_low := (Finset.range J).filter (fun j ↦ A j ≤ 1)
  let F_high := (Finset.range J).filter (fun j ↦ ¬ A j ≤ 1)
  have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.range J) (fun j ↦ A j ≤ 1)
    (fun j ↦ 4 * (A j) ^ α * Real.exp (-(7 / 8 * A j * Δt)) * (2 : ℝ) ^ (-(nDy j : ℤ)))).symm
  have hLow_le : cα * ∑ j ∈ F_low,
      4 * (A j) ^ α * Real.exp (-(7 / 8 * A j * Δt)) * (2 : ℝ) ^ (-(nDy j : ℤ)) ≤ ε / 15 := by
    have h1 : ∑ j ∈ F_low,
        4 * (A j) ^ α * Real.exp (-(7 / 8 * A j * Δt)) * (2 : ℝ) ^ (-(nDy j : ℤ)) ≤
        4 * (2 : ℝ) ^ (-(nLow : ℤ)) * ∑ j ∈ F_low, (A j) ^ α := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j hj ↦ ?_
      have hjA : A j ≤ 1 := (Finset.mem_filter.mp hj).2
      rw [show nDy j = nLow by dsimp [nDy]; split_ifs; rfl]
      have hAp : 0 ≤ (A j) ^ α := Real.rpow_nonneg (hA_pos j).le _
      have hexp1 : Real.exp (-(7 / 8 * A j * Δt)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hA_pos j])
      calc 4 * (A j) ^ α * Real.exp (-(7 / 8 * A j * Δt)) * (2 : ℝ) ^ (-(nLow : ℤ))
          ≤ 4 * (A j) ^ α * 1 * (2 : ℝ) ^ (-(nLow : ℤ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp1 (by positivity))
              (by positivity)
        _ = 4 * (2 : ℝ) ^ (-(nLow : ℤ)) * (A j) ^ α := by ring
    have hsin : 0 ≤ cα * ∑ j ∈ F_low, (A j) ^ α :=
      mul_nonneg hcα_pos.le (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (hA_pos j).le _)
    have hsin_le := sin_div_pi_mul_sum_le_of_le_one hα0 hα1 hA_pos hA_step F_low
      (fun j hj ↦ (Finset.mem_filter.mp hj).2)
    calc cα * ∑ j ∈ F_low,
          4 * (A j) ^ α * Real.exp (-(7 / 8 * A j * Δt)) * (2 : ℝ) ^ (-(nDy j : ℤ))
        ≤ 4 * (2 : ℝ) ^ (-(nLow : ℤ)) * (cα * ∑ j ∈ F_low, (A j) ^ α) := by
            have := mul_le_mul_of_nonneg_left h1 hcα_pos.le; linarith
      _ ≤ 4 * (ε / 240) * 4 :=
          mul_le_mul (mul_le_mul_of_nonneg_left h2L (by norm_num)) hsin_le hsin (by positivity)
      _ = ε / 15 := by ring
  have hHigh_le : cα * ∑ j ∈ F_high,
      4 * (A j) ^ α * Real.exp (-(7 / 8 * A j * Δt)) * (2 : ℝ) ^ (-(nDy j : ℤ)) ≤ ε / 5 := by
    let x : ℕ → ℝ := fun j ↦ A j * Δt
    have hx_pos : ∀ j, 0 < x j := fun j ↦ mul_pos (hA_pos j) hΔt
    have hx_step : ∀ j, x (j + 1) = 2 * x j := fun j ↦ by dsimp [x]; rw [hA_step]; ring
    have h1 : ∑ j ∈ F_high,
        4 * (A j) ^ α * Real.exp (-(7 / 8 * A j * Δt)) * (2 : ℝ) ^ (-(nDy j : ℤ)) ≤
        4 * Mstar * (2 : ℝ) ^ (-(nHigh : ℤ)) *
          ∑ j ∈ Finset.range J, x j ^ α * Real.exp (-(7 / 8 * x j)) := by
      have hsub : ∑ j ∈ F_high,
          4 * (A j) ^ α * Real.exp (-(7 / 8 * A j * Δt)) * (2 : ℝ) ^ (-(nDy j : ℤ)) ≤
          ∑ j ∈ F_high,
            4 * Mstar * (2 : ℝ) ^ (-(nHigh : ℤ)) * (x j ^ α * Real.exp (-(7 / 8 * x j))) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hjA : ¬ A j ≤ 1 := (Finset.mem_filter.mp hj).2
        rw [show nDy j = nHigh by dsimp [nDy]; split_ifs; rfl]
        have hAj_eq : (A j) ^ α = Δt ^ (-α) * x j ^ α := by
          dsimp [x]; rw [Real.mul_rpow (hA_pos j).le hΔt.le, mul_comm ((A j) ^ α), ← mul_assoc,
            ← Real.rpow_add hΔt, neg_add_cancel, Real.rpow_zero, one_mul]
        rw [hAj_eq]
        have hterm_nn : 0 ≤ (2 : ℝ) ^ (-(nHigh : ℤ)) * (x j ^ α * Real.exp (-(7 / 8 * x j))) :=
          mul_nonneg (by positivity) (mul_nonneg (Real.rpow_nonneg (hx_pos j).le _)
            (Real.exp_pos _).le)
        calc 4 * (Δt ^ (-α) * x j ^ α) * Real.exp (-(7 / 8 * A j * Δt)) *
              (2 : ℝ) ^ (-(nHigh : ℤ))
            = 4 * Δt ^ (-α) *
                ((2 : ℝ) ^ (-(nHigh : ℤ)) * (x j ^ α * Real.exp (-(7 / 8 * x j)))) := by
                dsimp [x]; ring_nf
          _ ≤ 4 * Mstar *
                ((2 : ℝ) ^ (-(nHigh : ℤ)) * (x j ^ α * Real.exp (-(7 / 8 * x j)))) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΔt_le (by norm_num)) hterm_nn
          _ = 4 * Mstar * (2 : ℝ) ^ (-(nHigh : ℤ)) *
                (x j ^ α * Real.exp (-(7 / 8 * x j))) := by ring
      rw [Finset.mul_sum]
      exact hsub.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun j _ _ ↦ mul_nonneg (mul_nonneg (by positivity) (by positivity))
          (mul_nonneg (Real.rpow_nonneg (hx_pos j).le _) (Real.exp_pos _).le)))
    have hsin : 0 ≤ cα * ∑ j ∈ Finset.range J, x j ^ α * Real.exp (-(7 / 8 * x j)) :=
      mul_nonneg hcα_pos.le (Finset.sum_nonneg fun j _ ↦
        mul_nonneg (Real.rpow_nonneg (hx_pos j).le _) (Real.exp_pos _).le)
    have hsin_le := sin_div_pi_mul_sum_exp_le hα0 hα1 hx_pos hx_step J
    have hMs0 : Mstar ≠ 0 := (zero_lt_one.trans_le hMstar_ge1).ne'
    calc cα * ∑ j ∈ F_high,
          4 * (A j) ^ α * Real.exp (-(7 / 8 * A j * Δt)) * (2 : ℝ) ^ (-(nDy j : ℤ))
        ≤ 4 * Mstar * (2 : ℝ) ^ (-(nHigh : ℤ)) *
            (cα * ∑ j ∈ Finset.range J, x j ^ α * Real.exp (-(7 / 8 * x j))) := by
            have := mul_le_mul_of_nonneg_left h1 hcα_pos.le; linarith
      _ ≤ 4 * Mstar * (ε / (240 * Mstar)) * 12 :=
          mul_le_mul (mul_le_mul_of_nonneg_left h2H (by positivity)) hsin_le hsin (by positivity)
      _ = ε / 5 := by field_simp; ring
  rw [hpart, mul_add]; linarith

private lemma soe_dyadic_int_err {α ε Δt Mstar : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hΔt : 0 < Δt) (hMstar_ge1 : 1 ≤ Mstar)
    (hΔt_le : Δt ^ (-α) ≤ Mstar) (hMstar_le : Mstar ≤ max 1 (1 / Δt))
    {A : ℕ → ℝ} (hA_pos : ∀ j, 0 < A j) (hA_step : ∀ j, A (j + 1) = 2 * A j)
    (J nLow nHigh : ℕ)
    (h2L1 : (2 : ℝ) ^ (-(nLow : ℤ)) ≤ ε / 240) (h2L2 : (2 : ℝ) ^ (-(nLow : ℤ)) ≤ 1 / 256)
    (h2H1 : (2 : ℝ) ^ (-(nHigh : ℤ)) ≤ ε / (240 * Mstar))
    (h2H2 : (2 : ℝ) ^ (-(nHigh : ℤ)) ≤ 1 / 256) :
    let cα := Real.sin (Real.pi * α) / Real.pi
    let nDy : ℕ → ℕ := fun j ↦ if A j ≤ 1 then nLow else nHigh
    cα * ∑ j ∈ Finset.range J,
      4 * (A j) ^ α * min Δt (3 / A j) * (2 : ℝ) ^ (-(nDy j : ℤ)) ≤
      (3 / 4 : ℝ) * min (Δt * ε) (Δt ^ (1 - α)) := by
  intro cα nDy
  have hcα_pos : 0 < cα := sin_pi_mul_div_pi_pos hα0 hα1
  have hε0 : 0 ≤ ε := by
    have : (0 : ℝ) < (2 : ℝ) ^ (-(nLow : ℤ)) := by positivity
    linarith
  let x : ℕ → ℝ := fun j ↦ A j * Δt
  have hx_pos : ∀ j, 0 < x j := fun j ↦ mul_pos (hA_pos j) hΔt
  have hx_step : ∀ j, x (j + 1) = 2 * x j := fun j ↦ by dsimp [x]; rw [hA_step]; ring
  let G_le := (Finset.range J).filter (fun j ↦ x j ≤ 1)
  let G_gt := (Finset.range J).filter (fun j ↦ ¬ x j ≤ 1)
  have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.range J) (fun j ↦ x j ≤ 1)
    (fun j ↦ 4 * (A j) ^ α * min Δt (3 / A j) * (2 : ℝ) ^ (-(nDy j : ℤ)))).symm
  have hn_all_256 : ∀ j, (2 : ℝ) ^ (-(nDy j : ℤ)) ≤ 1 / 256 := fun j ↦ by
    dsimp [nDy]; split_ifs; exacts [h2L2, h2H2]
  have hgeom_x_low : cα * ∑ j ∈ G_le, (A j) ^ α ≤ 4 * Δt ^ (-α) := by
    have h1 : ∑ j ∈ G_le, (A j) ^ α = Δt ^ (-α) * ∑ j ∈ G_le, x j ^ α := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [x]; rw [Real.mul_rpow (hA_pos j).le hΔt.le, mul_comm ((A j) ^ α), ← mul_assoc,
        ← Real.rpow_add hΔt, neg_add_cancel, Real.rpow_zero, one_mul]
    have hsin : (Real.sin (Real.pi * α) / Real.pi) * ∑ j ∈ G_le, x j ^ α ≤ 4 :=
      sin_div_pi_mul_sum_le_of_le_one hα0 hα1 hx_pos hx_step G_le
        (fun j hj ↦ (Finset.mem_filter.mp hj).2)
    have hmul := mul_le_mul_of_nonneg_left hsin (Real.rpow_nonneg hΔt.le (-α))
    rw [h1, ← mul_assoc, mul_comm cα (Δt ^ (-α)), mul_assoc]
    exact hmul.trans_eq (mul_comm _ 4)
  have hG_gt_le : cα * ∑ j ∈ G_gt,
      4 * (A j) ^ α * min Δt (3 / A j) * (2 : ℝ) ^ (-(nDy j : ℤ)) ≤
      min (Δt * ε) (Δt ^ (1 - α)) / 5 := by
    have hn_gt_eps : ∀ j ∈ G_gt, (2 : ℝ) ^ (-(nDy j : ℤ)) ≤ ε / (240 * Mstar) := fun j hj ↦ by
      have hjx : 1 < A j * Δt := lt_of_not_ge (Finset.mem_filter.mp hj).2
      dsimp [nDy]; split_ifs with hAj
      · have h1Δt : 1 < Δt := by nlinarith
        have hMs1 : Mstar = 1 := le_antisymm (hMstar_le.trans (max_le le_rfl
          ((div_le_one hΔt).mpr h1Δt.le))) hMstar_ge1
        rw [hMs1, mul_one]; exact h2L1
      · exact h2H1
    have hb1 := dyadic_int_one_lt hα0 hα1 hΔt (by positivity) hA_pos hA_step G_gt
      (fun j hj ↦ lt_of_not_ge (Finset.mem_filter.mp hj).2) hn_gt_eps
    have hb2 := dyadic_int_one_lt hα0 hα1 hΔt (by positivity) hA_pos hA_step G_gt
      (fun j hj ↦ lt_of_not_ge (Finset.mem_filter.mp hj).2) (fun j _ ↦ hn_all_256 j)
    have hMs0 : Mstar ≠ 0 := (zero_lt_one.trans_le hMstar_ge1).ne'
    have hsplit_rpow : 48 * Δt ^ (1 - α) * (ε / (240 * Mstar)) =
        48 * Δt * (Δt ^ (-α) * (ε / (240 * Mstar))) := by
      have hpow : Δt ^ (1 - α) = Δt * Δt ^ (-α) := by
        calc Δt ^ (1 - α) = Δt ^ ((1 : ℝ) + (-α)) := by ring_nf
          _ = Δt ^ (1 : ℝ) * Δt ^ (-α) := Real.rpow_add hΔt 1 (-α)
          _ = Δt * Δt ^ (-α) := by rw [Real.rpow_one]
      rw [hpow]; ring
    have hm1 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hΔt_le (by positivity : 0 ≤ 48 * Δt))
      (by positivity : 0 ≤ ε / (240 * Mstar))
    have heq1 : 48 * Δt * Mstar * (ε / (240 * Mstar)) = Δt * ε / 5 := by field_simp; ring
    have hg1 : cα * ∑ j ∈ G_gt, 4 * (A j) ^ α * min Δt (3 / A j) * (2 : ℝ) ^ (-(nDy j : ℤ)) ≤
        Δt * ε / 5 := by linarith
    have hg2 : cα * ∑ j ∈ G_gt, 4 * (A j) ^ α * min Δt (3 / A j) * (2 : ℝ) ^ (-(nDy j : ℤ)) ≤
        Δt ^ (1 - α) / 5 := by
      have : 0 ≤ Δt ^ (1 - α) := Real.rpow_nonneg hΔt.le _; linarith
    rcases le_total (Δt * ε) (Δt ^ (1 - α)) with h | h
    · rw [min_eq_left h]; exact hg1
    · rw [min_eq_right h]; exact hg2
  have hG_le_le : cα * ∑ j ∈ G_le,
      4 * (A j) ^ α * min Δt (3 / A j) * (2 : ℝ) ^ (-(nDy j : ℤ)) ≤
      (2 / 15 : ℝ) * min (Δt * ε) (Δt ^ (1 - α)) := by
    have hg1 : cα * ∑ j ∈ G_le, 4 * (A j) ^ α * min Δt (3 / A j) * (2 : ℝ) ^ (-(nDy j : ℤ)) ≤
        (2 / 15 : ℝ) * (Δt * ε) := by
      let G_l1 := G_le.filter (fun j ↦ A j ≤ 1)
      let G_l2 := G_le.filter (fun j ↦ ¬ A j ≤ 1)
      have hp_le := (Finset.sum_filter_add_sum_filter_not G_le (fun j ↦ A j ≤ 1)
        (fun j ↦ 4 * (A j) ^ α * min Δt (3 / A j) * (2 : ℝ) ^ (-(nDy j : ℤ)))).symm
      have hl1 : cα * ∑ j ∈ G_l1,
          4 * (A j) ^ α * min Δt (3 / A j) * (2 : ℝ) ^ (-(nDy j : ℤ)) ≤ Δt * ε / 15 := by
        have hb1 := dyadic_int_sub_le_one (B := ε / 240) (nDy := nDy) hΔt hcα_pos.le
          (by positivity) hA_pos G_l1
          (fun j hj ↦ by
            have hAj : A j ≤ 1 := (Finset.mem_filter.mp hj).2
            simpa [nDy, hAj] using h2L1)
          (sin_div_pi_mul_sum_le_of_le_one hα0 hα1 hA_pos hA_step G_l1
            (fun j hj ↦ (Finset.mem_filter.mp hj).2))
        linarith
      have hl2 : cα * ∑ j ∈ G_l2,
          4 * (A j) ^ α * min Δt (3 / A j) * (2 : ℝ) ^ (-(nDy j : ℤ)) ≤ Δt * ε / 15 := by
        have hgeom_l2 : cα * ∑ j ∈ G_l2, (A j) ^ α ≤ 4 * Mstar := by
          have hs := mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.filter_subset (fun j ↦ ¬ A j ≤ 1) G_le)
              (fun j _ _ ↦ Real.rpow_nonneg (hA_pos j).le α)) hcα_pos.le
          linarith
        have hb2 := dyadic_int_sub_le_one (B := ε / (240 * Mstar)) (nDy := nDy) hΔt hcα_pos.le
          (by positivity) hA_pos G_l2
          (fun j hj ↦ by
            have hAj : ¬ A j ≤ 1 := (Finset.mem_filter.mp hj).2
            simpa [nDy, hAj] using h2H1) hgeom_l2
        have hMs0 : Mstar ≠ 0 := (zero_lt_one.trans_le hMstar_ge1).ne'
        have heq2 : 4 * Δt * (ε / (240 * Mstar)) * (4 * Mstar) = Δt * ε / 15 := by field_simp; ring
        linarith
      rw [hp_le, mul_add]; linarith
    have hg2 : cα * ∑ j ∈ G_le, 4 * (A j) ^ α * min Δt (3 / A j) * (2 : ℝ) ^ (-(nDy j : ℤ)) ≤
        (2 / 15 : ℝ) * Δt ^ (1 - α) := by
      have hb := dyadic_int_sub_le_one hΔt hcα_pos.le (by positivity) hA_pos G_le
        (fun j _ ↦ hn_all_256 j) hgeom_x_low
      have heq : 4 * Δt * (1 / 256) * (4 * Δt ^ (-α)) = (1 / 16 : ℝ) * Δt ^ (1 - α) := by
        calc 4 * Δt * (1 / 256) * (4 * Δt ^ (-α)) = (1 / 16 : ℝ) * (Δt ^ (-α) * Δt) := by ring
          _ = (1 / 16 : ℝ) * Δt ^ (1 - α) := by rw [← Real.rpow_add_one hΔt.ne', neg_add_eq_sub]
      have : 0 ≤ Δt ^ (1 - α) := Real.rpow_nonneg hΔt.le _
      linarith
    rcases le_total (Δt * ε) (Δt ^ (1 - α)) with h | h
    · rw [min_eq_left h]; exact hg1
    · rw [min_eq_right h]; exact hg2
  rw [hpart, mul_add]
  have hmin_nn : 0 ≤ min (Δt * ε) (Δt ^ (1 - α)) :=
    le_min (mul_nonneg hΔt.le hε0) (Real.rpow_nonneg hΔt.le _)
  linarith

/-! ### 3. Dyadic Cardinality and Node-Count Estimation -/

private lemma card_dyadic_Ico_le {A : ℕ → ℝ} (hA_step : ∀ j, A (j + 1) = 2 * A j)
    {F : Finset ℕ} {C B : ℝ} (hC : 0 < C) (_hB : 0 ≤ B)
    (hF_lo : ∀ j ∈ F, C ≤ A j) (hF_hi : ∀ j ∈ F, A j ≤ B) :
    (F.card : ℝ) ≤ 2 * max (Real.log (B / C)) 0 + 1 := by
  by_cases hne : F.Nonempty
  swap; · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
          linarith [le_max_right (Real.log (B / C)) 0]
  let j0 : ℕ := F.min' hne
  have hj0_lo : C ≤ A j0 := hF_lo j0 (F.min'_mem hne)
  have hlog2_inv : (Real.log 2)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith [half_lt_log_two]) (by norm_num)]; linarith [half_lt_log_two]
  let U : ℝ := 2 * max (Real.log (B / C)) 0
  let K : ℕ := Nat.floor U + 1
  have hsub : F ⊆ Finset.Ico j0 (j0 + K) := fun j hj ↦ by
    have hj_ge : j0 ≤ j := Finset.min'_le F j hj; have hj_hi : A j ≤ B := hF_hi j hj
    have hj_eq : j = j0 + (j - j0) := (Nat.add_sub_cancel' hj_ge).symm
    have hAj_eq : A j = (2 : ℝ) ^ (j - j0) * A j0 := by
      nth_rw 1 [hj_eq]; exact geom_seq_pow hA_step j0 (j - j0)
    have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ (j - j0) := by positivity
    have h2_le : (2 : ℝ) ^ (j - j0) ≤ B / C := by rw [le_div_iff₀ hC]; nlinarith
    have hj_log : ((j - j0 : ℕ) : ℝ) * Real.log 2 ≤ max (Real.log (B / C)) 0 := by
      rw [← Real.log_rpow (by norm_num), Real.rpow_natCast]
      exact (Real.log_le_log (by positivity) h2_le).trans (le_max_left _ _)
    have hj_le : ((j - j0 : ℕ) : ℝ) ≤ U := by
      calc ((j - j0 : ℕ) : ℝ) = (((j - j0 : ℕ) : ℝ) * Real.log 2) * (Real.log 2)⁻¹ := by
            field_simp [(by linarith [half_lt_log_two] : Real.log 2 ≠ 0)]
        _ ≤ max (Real.log (B / C)) 0 * 2 :=
            mul_le_mul hj_log hlog2_inv (by positivity) (le_max_right _ _)
        _ = U := by ring
    exact Finset.mem_Ico.mpr ⟨hj_ge, by
      have : j - j0 < K := by exact_mod_cast (hj_le.trans_lt (Nat.lt_floor_add_one U))
      omega⟩
  calc (F.card : ℝ) ≤ ((Finset.Ico j0 (j0 + K)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ = (K : ℝ) := by simp
    _ ≤ U + 1 := by dsimp [K]; push_cast; linarith [Nat.floor_le (by positivity : 0 ≤ U)]

private lemma log_Mstar_le_max {Δt Mstar : ℝ} (hΔt : 0 < Δt) (hMstar_ge1 : 1 ≤ Mstar)
    (hMstar_le : Mstar ≤ max 1 (1 / Δt)) :
    Real.log Mstar ≤ max (Real.log (1 / Δt)) 0 := by
  rcases le_or_gt Δt 1 with hΔ1 | h1Δ
  · have hM_nn : 0 ≤ Real.log (1 / Δt) := Real.log_nonneg ((one_le_div hΔt).mpr hΔ1)
    rw [max_eq_left hM_nn]
    exact Real.log_le_log (by positivity) (hMstar_le.trans (max_le_iff.mpr
      ⟨(one_le_div hΔt).mpr hΔ1, le_rfl⟩))
  · rw [le_antisymm (hMstar_le.trans (max_le le_rfl ((div_le_one hΔt).mpr h1Δ.le))) hMstar_ge1,
      Real.log_one]
    exact le_max_right _ _

private lemma nodeCount_deg_bounds {ε Mstar L M : ℝ}
    (hL_eq : L = Real.log (1 / ε)) (hL_pos : 0 < L)
    (hε0 : 0 < ε) (hMstar_ge1 : 1 ≤ Mstar) (hMstar_log : Real.log Mstar ≤ max M 0) :
    ((max 6 (Nat.ceil (Real.log (48 * Mstar / ε) / Real.log 2)) : ℕ) : ℝ) + 1 ≤
      4 * L + 4 * max M 0 + 20 ∧
    ((max 8 (Nat.ceil (Real.log (240 / ε) / Real.log 2)) : ℕ) : ℝ) + 1 ≤
      4 * L + 22 ∧
    ((max 8 (Nat.ceil (Real.log (240 * Mstar / ε) / Real.log 2)) : ℕ) : ℝ) + 1 ≤
      4 * L + 4 * max M 0 + 22 := by
  have h48 : Real.log 48 ≤ 4 := log_nat_le_of_lt_exp_pow (n := 48) (k := 4) (by norm_num)
  have h240 : Real.log 240 ≤ 6 := log_nat_le_of_lt_exp_pow (n := 240) (k := 6) (by norm_num)
  have hM_nn : 0 ≤ max M 0 := le_max_right _ _
  refine ⟨?_, ?_, ?_⟩
  · have hlogK : Real.log (48 * Mstar / ε) ≤ L + max M 0 + 4 := by
      have hsplit : Real.log (48 * Mstar / ε) = Real.log 48 + Real.log Mstar + L := by
        rw [show 48 * Mstar / ε = (48 * Mstar) * (1 / ε) by ring,
          Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by norm_num) (by positivity), hL_eq]
      linarith
    have h1 := ceil_log_div_log_two_le 6 hlogK
    rw [max_eq_left (by positivity : 0 ≤ L + max M 0 + 4)] at h1
    push_cast at h1 ⊢; linarith
  · have hlogK : Real.log (240 / ε) ≤ L + 6 := by
      have hsplit : Real.log (240 / ε) = Real.log 240 + L := by
        rw [show 240 / ε = 240 * (1 / ε) by ring,
          Real.log_mul (by norm_num) (by positivity), hL_eq]
      linarith
    have h1 := ceil_log_div_log_two_le 8 hlogK
    rw [max_eq_left (by positivity : 0 ≤ L + 6)] at h1
    push_cast at h1 ⊢; linarith
  · have hlogK : Real.log (240 * Mstar / ε) ≤ L + max M 0 + 6 := by
      have hsplit : Real.log (240 * Mstar / ε) = Real.log 240 + Real.log Mstar + L := by
        rw [show 240 * Mstar / ε = (240 * Mstar) * (1 / ε) by ring,
          Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by norm_num) (by positivity), hL_eq]
      linarith
    have h1 := ceil_log_div_log_two_le 8 hlogK
    rw [max_eq_left (by positivity : 0 ≤ L + max M 0 + 6)] at h1
    push_cast at h1 ⊢; linarith

private lemma log_Smax_mul_dt_le {ε Δt Mstar Smax L M : ℝ}
    (hL_eq : L = Real.log (1 / ε)) (hL_gt : Real.log 2 < L)
    (hε0 : 0 < ε) (hΔt : 0 < Δt) (hMstar_ge1 : 1 ≤ Mstar)
    (hMstar_log : Real.log Mstar ≤ max M 0)
    (hSmax_pos : 0 < Smax) (hSmax_eq : Smax = (2 / Δt) * Real.log (4 * Mstar / ε)) :
    Real.log (Smax * Δt) ≤ Real.log L + Real.log (max M 0 + 1) + 4 := by
  have h4 : Real.log 4 ≤ 2 := log_nat_le_of_lt_exp_pow (n := 4) (k := 2) (by norm_num)
  have h20 : Real.log 20 ≤ 4 := log_nat_le_of_lt_exp_pow (n := 20) (k := 4) (by norm_num)
  have hL_ge_half : (1 / 2 : ℝ) ≤ L := le_of_lt (half_lt_log_two.trans hL_gt)
  have hL_pos : 0 < L := by linarith
  have hM_nn : 0 ≤ max M 0 := le_max_right _ _
  have hSΔ : Smax * Δt = 2 * Real.log (4 * Mstar / ε) := by rw [hSmax_eq]; field_simp
  have hlog_in : Real.log (4 * Mstar / ε) ≤ L + max M 0 + 2 := by
    have hsplit : Real.log (4 * Mstar / ε) = Real.log 4 + Real.log Mstar + L := by
      rw [show 4 * Mstar / ε = (4 * Mstar) * (1 / ε) by ring,
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by norm_num) (by positivity), hL_eq]
    linarith
  have hprod : 2 * Real.log (4 * Mstar / ε) ≤ 20 * L * (max M 0 + 1) := by nlinarith
  have hlog_prod : Real.log (Smax * Δt) ≤ Real.log (20 * L * (max M 0 + 1)) :=
    Real.log_le_log (mul_pos hSmax_pos hΔt) (hSΔ ▸ hprod)
  rw [Real.log_mul (mul_pos (by norm_num) hL_pos).ne'
    (add_pos_of_nonneg_of_pos hM_nn zero_lt_one).ne',
    Real.log_mul (by norm_num) hL_pos.ne'] at hlog_prod
  linarith

private lemma nodeCount_case_small_dt {Δt T Smax L R M E : ℝ}
    {J n0 nLow nHigh : ℕ}
    (hR_eq : R = Real.log (T / Δt)) (hM_eq : M = Real.log (1 / Δt))
    (hL_gt : Real.log 2 < L) (hR_nn : 0 ≤ R) (hM0 : 0 ≤ M)
    (hΔt : 0 < Δt) (hΔ1 : Δt ≤ 1) (hT : 0 < T) (hSmax_pos : 0 < Smax)
    (hJ_eq : J = Nat.ceil (Real.log (Smax * T) / Real.log 2))
    (hE_eq : E = L * (Real.log L + R) + M * (Real.log L + M) + 1)
    (hn0 : (n0 : ℝ) + 1 ≤ 4 * L + 4 * M + 20)
    (hnLow : (nLow : ℝ) + 1 ≤ 4 * L + 22)
    (hnHigh : (nHigh : ℝ) + 1 ≤ 4 * L + 4 * M + 22)
    (hSmax_log : Real.log (Smax * Δt) ≤ Real.log L + Real.log (M + 1) + 4) :
    let A : ℕ → ℝ := fun j ↦ (2 : ℝ) ^ j / T
    let nDy : ℕ → ℕ := fun j ↦ if A j ≤ 1 then nLow else nHigh
    (n0 : ℝ) + 1 + ∑ j ∈ Finset.range J, ((nDy j : ℝ) + 1) ≤ 4000 * E := by
  intro A nDy
  have hA_step : ∀ j, A (j + 1) = 2 * A j := fun j ↦ by dsimp [A]; rw [pow_succ']; ring
  have hL_pos : 0 < L := lt_trans (by norm_num) (half_lt_log_two.trans hL_gt)
  obtain ⟨hE_q, hLR_le, hLlogL_le, hM2_le, hMlogL_le, hL_le, hM_le⟩ :=
    nodeCount_algebra (L := L) (M := M) (R := R) hL_gt hR_nn
  rw [← hE_eq] at hE_q hLR_le hLlogL_le hM2_le hMlogL_le hL_le hM_le
  have hR_le_E : R ≤ 2 * E := by
    have h1 : (1 / 2 : ℝ) ≤ L := le_of_lt (half_lt_log_two.trans hL_gt); nlinarith
  have hlogL_le_E : Real.log L ≤ 4 * E := by
    rcases le_or_gt 1 L with h1L | hL1
    · linarith [le_mul_of_one_le_left (Real.log_nonneg h1L) h1L]
    · linarith [(Real.log_neg hL_pos hL1).le]
  let S1 := (Finset.range J).filter (fun j ↦ A j ≤ 1)
  let S2 := (Finset.range J).filter (fun j ↦ ¬ A j ≤ 1 ∧ A j ≤ 1 / Δt)
  let S3 := (Finset.range J).filter (fun j ↦ ¬ A j ≤ 1 ∧ ¬ A j ≤ 1 / Δt)
  have hsum_dy : ∑ j ∈ Finset.range J, ((nDy j : ℝ) + 1) ≤
      (S1.card : ℝ) * (4 * L + 22) + ((S2.card : ℝ) + (S3.card : ℝ)) * (4 * L + 4 * M + 22) := by
    have h123 := (Finset.sum_filter_add_sum_filter_not (Finset.range J) (fun j ↦ A j ≤ 1)
      (fun j ↦ (nDy j : ℝ) + 1)).symm
    have h23 : ∑ j ∈ (Finset.range J).filter (fun j ↦ ¬ A j ≤ 1), ((nDy j : ℝ) + 1) =
        (∑ j ∈ S2, ((nDy j : ℝ) + 1)) + (∑ j ∈ S3, ((nDy j : ℝ) + 1)) := by
      simpa [S2, S3, Finset.filter_filter] using (Finset.sum_filter_add_sum_filter_not
        ((Finset.range J).filter (fun j ↦ ¬ A j ≤ 1)) (fun j ↦ A j ≤ 1 / Δt)
        (fun j ↦ (nDy j : ℝ) + 1)).symm
    have hs1 : ∑ j ∈ S1, ((nDy j : ℝ) + 1) ≤ (S1.card : ℝ) * (4 * L + 22) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hAj : A j ≤ 1 := (Finset.mem_filter.mp hj).2
      simpa [nDy, hAj] using hnLow
    have hs2 : ∑ j ∈ S2, ((nDy j : ℝ) + 1) ≤ (S2.card : ℝ) * (4 * L + 4 * M + 22) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hAj : ¬ A j ≤ 1 := (Finset.mem_filter.mp hj).2.1
      simpa [nDy, hAj] using hnHigh
    have hs3 : ∑ j ∈ S3, ((nDy j : ℝ) + 1) ≤ (S3.card : ℝ) * (4 * L + 4 * M + 22) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hAj : ¬ A j ≤ 1 := (Finset.mem_filter.mp hj).2.1
      simpa [nDy, hAj] using hnHigh
    linarith
  have hS1_card : (S1.card : ℝ) ≤ 2 * R + 1 := by
    have h1 := card_dyadic_Ico_le (F := S1) hA_step (one_div_pos.mpr hT) zero_le_one
      (fun j _ ↦ div_le_div_of_nonneg_right (one_le_pow₀ (by norm_num)) hT.le)
      (fun j hj ↦ (Finset.mem_filter.mp hj).2)
    rw [one_div_div, div_one] at h1
    have hlogT_le : Real.log T ≤ R := by
      rw [hR_eq]
      exact Real.log_le_log hT (by rw [le_div_iff₀ hΔt]; nlinarith)
    have hmax_le : max (Real.log T) 0 ≤ R := max_le hlogT_le hR_nn
    linarith
  have hS2_card : (S2.card : ℝ) ≤ 2 * min M R + 1 := by
    have hS2_lo : ∀ j ∈ S2, 1 ≤ A j := fun j hj ↦ (lt_of_not_ge (Finset.mem_filter.mp hj).2.1).le
    have hS2_hi : ∀ j ∈ S2, A j ≤ 1 / Δt := fun j hj ↦ (Finset.mem_filter.mp hj).2.2
    have h1 := card_dyadic_Ico_le hA_step zero_lt_one (one_div_pos.mpr hΔt).le hS2_lo hS2_hi
    have h2 := card_dyadic_Ico_le hA_step (one_div_pos.mpr hT) (one_div_pos.mpr hΔt).le
      (fun j _ ↦ div_le_div_of_nonneg_right (one_le_pow₀ (by norm_num)) hT.le) hS2_hi
    rw [div_one, ← hM_eq, max_eq_left hM0] at h1
    rw [show (1 / Δt) / (1 / T) = T / Δt by field_simp, ← hR_eq, max_eq_left hR_nn] at h2
    rcases le_total M R with hMR | hRM
    · rwa [min_eq_left hMR]
    · rwa [min_eq_right hRM]
  have hS3_card : (S3.card : ℝ) ≤ 2 * Real.log L + 2 * Real.log (M + 1) + 9 := by
    have hAJ_pred : ∀ j ∈ S3, A j ≤ Smax := fun j hj ↦ by
      have hj_lt : j < J := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      have hj_le_pred : j ≤ J - 1 := by omega
      have hAJ_lt : A (J - 1) < Smax := by
        have hceil_lt : ((J - 1 : ℕ) : ℝ) < Real.log (Smax * T) / Real.log 2 := by
          by_contra! hle
          have h1 : J ≤ J - 1 := hJ_eq.trans_le (Nat.ceil_le.mpr hle)
          omega
        have hmul : ((J - 1 : ℕ) : ℝ) * Real.log 2 < Real.log (Smax * T) :=
          (lt_div_iff₀ (by linarith [half_lt_log_two] : 0 < Real.log 2)).mp hceil_lt
        rw [← Real.log_rpow (by norm_num), Real.rpow_natCast] at hmul
        exact (div_lt_iff₀ hT).mpr
          ((Real.log_lt_log_iff (by positivity) (mul_pos hSmax_pos hT)).mp hmul)
      calc A j = (2 : ℝ) ^ j / T := rfl
        _ ≤ (2 : ℝ) ^ (J - 1) / T := by gcongr; norm_num
        _ ≤ Smax := hAJ_lt.le
    have h1 := card_dyadic_Ico_le hA_step (one_div_pos.mpr hΔt) hSmax_pos.le
      (fun j hj ↦ (lt_of_not_ge (Finset.mem_filter.mp hj).2.2).le) hAJ_pred
    rw [div_eq_mul_inv, one_div, inv_inv] at h1
    have hlogM_nn : 0 ≤ Real.log (M + 1) := Real.log_nonneg (by linarith)
    have hlogL_gt := neg_one_lt_log hL_gt
    linarith [max_le hSmax_log (by linarith : 0 ≤ Real.log L + Real.log (M + 1) + 4)]
  have hlogM_le : Real.log (M + 1) ≤ M :=
    (Real.log_le_log (by linarith) (by linarith [Real.add_one_le_exp M])).trans
      (Real.log_exp M).le
  have hLlogM_le : L * Real.log (M + 1) ≤ 10 * E + 2 * L := by
    have hsub : L * Real.log (M + 1) ≤ L * Real.log L + 2 * L + M ^ 2 := by
      rcases le_or_gt M L with hML | hLM
      · have hlog_le : Real.log (M + 1) ≤ Real.log L + 2 := by
          rcases le_or_gt 1 L with h1L | hL1
          · have h1 : Real.log (M + 1) ≤ Real.log (2 * L) :=
              Real.log_le_log (by positivity) (by linarith)
            have h2 : Real.log (2 * L) = Real.log 2 + Real.log L :=
              Real.log_mul (by norm_num) (by linarith)
            linarith [Real.log_two_lt_d9]
          · have h1 : Real.log (M + 1) ≤ Real.log 2 :=
              Real.log_le_log (by linarith) (by linarith)
            have hlogL_gt := neg_one_lt_log hL_gt
            linarith [Real.log_two_lt_d9]
        nlinarith [sq_nonneg M]
      · have h1 : L * Real.log (M + 1) ≤ M ^ 2 :=
          (mul_le_mul_of_nonneg_right hLM.le (Real.log_nonneg (by linarith))).trans
            ((mul_le_mul_of_nonneg_left hlogM_le hM0).trans_eq (sq M).symm)
        have h2 : (0 : ℝ) ≤ L * Real.log L + 2 * L := by
          have := L_mul_log_L_ge hL_gt; have := half_lt_log_two.trans hL_gt; linarith
        linarith
    linarith [hM2_le hM0]
  have hMlogM_le : M * Real.log (M + 1) ≤ M ^ 2 :=
    (sq M).symm ▸ mul_le_mul_of_nonneg_left hlogM_le hM0
  have hcomb := nodeCount_poly_combine hL_pos.le hM0 hE_q hLR_le hLlogL_le (hM2_le hM0)
    (hMlogL_le hM0) hL_le (hM_le hM0) hR_le_E hlogL_le_E hlogM_le hLlogM_le hMlogM_le
    hS1_card (by linarith : (S2.card : ℝ) + (S3.card : ℝ) ≤
      2 * min M R + 2 * Real.log L + 2 * Real.log (M + 1) + 10)
  linarith

private lemma nodeCount_case_large_dt {Δt T Smax L R M E : ℝ}
    {J n0 nLow nHigh : ℕ}
    (hR_eq : R = Real.log (T / Δt))
    (hL_gt : Real.log 2 < L) (hR_nn : 0 ≤ R)
    (hΔt : 0 < Δt) (hT : 0 < T) (hSmax_pos : 0 < Smax)
    (hJ_eq : J = Nat.ceil (Real.log (Smax * T) / Real.log 2))
    (hE_eq : E = L * (Real.log L + R) + M * (Real.log L + M) + 1)
    (hn0 : (n0 : ℝ) + 1 ≤ 4 * L + 20)
    (hnLow : (nLow : ℝ) + 1 ≤ 4 * L + 22)
    (hnHigh : (nHigh : ℝ) + 1 ≤ 4 * L + 22)
    (hSmax_log : Real.log (Smax * Δt) ≤ Real.log L + 4) :
    let A : ℕ → ℝ := fun j ↦ (2 : ℝ) ^ j / T
    let nDy : ℕ → ℕ := fun j ↦ if A j ≤ 1 then nLow else nHigh
    (n0 : ℝ) + 1 + ∑ j ∈ Finset.range J, ((nDy j : ℝ) + 1) ≤ 4000 * E := by
  intro A nDy
  have hL_pos : 0 < L := lt_trans (by norm_num) (half_lt_log_two.trans hL_gt)
  obtain ⟨hE_q, hLR_le, hLlogL_le, _, _, hL_le, _⟩ :=
    nodeCount_algebra (L := L) (M := M) (R := R) hL_gt hR_nn
  rw [← hE_eq] at hE_q hLR_le hLlogL_le hL_le
  have hlogL_gt := neg_one_lt_log hL_gt
  have hR_le_E : R ≤ 2 * E := by
    have h1 : (1 / 2 : ℝ) ≤ L := le_of_lt (half_lt_log_two.trans hL_gt); nlinarith
  have hlogL_le_E : Real.log L ≤ 4 * E := by
    rcases le_or_gt 1 L with h1L | hL1
    · linarith [le_mul_of_one_le_left (Real.log_nonneg h1L) h1L]
    · linarith [(Real.log_neg hL_pos hL1).le]
  have hJ_bound : (J : ℝ) ≤ 2 * R + 2 * Real.log L + 9 := by
    have hlog_ST : Real.log (Smax * T) ≤ Real.log L + R + 4 := by
      have hsplit : Real.log (Smax * T) = Real.log (Smax * Δt) + R := by
        rw [show Smax * T = (Smax * Δt) * (T / Δt) by field_simp,
          Real.log_mul (mul_pos hSmax_pos hΔt).ne' (div_pos hT hΔt).ne', ← hR_eq]
      linarith
    have h1 := ceil_log_div_log_two_le 0 hlog_ST
    rw [max_eq_left (by linarith : 0 ≤ Real.log L + R + 4)] at h1
    have hJ_cast : (J : ℝ) ≤ (max 0 (Nat.ceil (Real.log (Smax * T) / Real.log 2)) : ℝ) := by
      rw [hJ_eq]; exact_mod_cast le_max_right 0 _
    linarith
  have hsum_dy : ∑ j ∈ Finset.range J, ((nDy j : ℝ) + 1) ≤ (J : ℝ) * (4 * L + 22) :=
    (Finset.sum_le_sum fun j _ ↦ by
      dsimp [nDy]; split_ifs; exacts [hnLow, hnHigh]).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range])
  have hprod : ∑ j ∈ Finset.range J, ((nDy j : ℝ) + 1) ≤
      8 * (L * R) + 44 * R + 8 * (L * Real.log L) + 44 * Real.log L + 36 * L + 198 := by
    have hp := mul_le_mul_of_nonneg_right hJ_bound (by linarith : (0 : ℝ) ≤ 4 * L + 22)
    have hx : (2 * R + 2 * Real.log L + 9) * (4 * L + 22) =
        8 * (L * R) + 44 * R + 8 * (L * Real.log L) + 44 * Real.log L + 36 * L + 198 := by ring
    linarith
  linarith

private lemma soe_nodeCount_le {ε Δt T Mstar Smax : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hΔt : 0 < Δt) (hΔT : Δt ≤ T)
    (hMstar_ge1 : 1 ≤ Mstar) (hMstar_le : Mstar ≤ max 1 (1 / Δt))
    (hSmax_pos : 0 < Smax) (hSmax_eq : Smax = (2 / Δt) * Real.log (4 * Mstar / ε)) :
    let J := Nat.ceil (Real.log (Smax * T) / Real.log 2)
    let A : ℕ → ℝ := fun j ↦ (2 : ℝ) ^ j / T
    let n0 := max 6 (Nat.ceil (Real.log (48 * Mstar / ε) / Real.log 2))
    let nLow := max 8 (Nat.ceil (Real.log (240 / ε) / Real.log 2))
    let nHigh := max 8 (Nat.ceil (Real.log (240 * Mstar / ε) / Real.log 2))
    let nDy : ℕ → ℕ := fun j ↦ if A j ≤ 1 then nLow else nHigh
    (n0 : ℝ) + 1 + ∑ j ∈ Finset.range J, ((nDy j : ℝ) + 1) ≤
      4000 * (Real.log (1 / ε) * (Real.log (Real.log (1 / ε)) + Real.log (T / Δt)) +
        Real.log (1 / Δt) * (Real.log (Real.log (1 / ε)) + Real.log (1 / Δt)) + 1) := by
  intro J A n0 nLow nHigh nDy
  set L : ℝ := Real.log (1 / ε) with hL_eq
  set R : ℝ := Real.log (T / Δt) with hR_eq
  set M : ℝ := Real.log (1 / Δt) with hM_eq
  have hT : 0 < T := hΔt.trans_le hΔT
  have hL_gt : Real.log 2 < L := by
    rw [hL_eq]
    exact Real.log_lt_log (by norm_num)
      ((by norm_num : (2 : ℝ) = 1 / (1 / 2)).trans_lt (one_div_lt_one_div_of_lt hε0 hε1))
  have hL_pos : 0 < L := lt_trans (by norm_num) (half_lt_log_two.trans hL_gt)
  have hR_nn : 0 ≤ R := Real.log_nonneg ((one_le_div hΔt).mpr hΔT)
  have hMstar_log : Real.log Mstar ≤ max M 0 := log_Mstar_le_max hΔt hMstar_ge1 hMstar_le
  obtain ⟨hn0, hnLow, hnHigh⟩ := nodeCount_deg_bounds hL_eq hL_pos hε0 hMstar_ge1 hMstar_log
  have hSmax_log := log_Smax_mul_dt_le hL_eq hL_gt hε0 hΔt hMstar_ge1 hMstar_log hSmax_pos hSmax_eq
  rcases le_or_gt Δt 1 with hΔ1 | h1Δ
  · have hM0 : 0 ≤ M := Real.log_nonneg ((one_le_div hΔt).mpr hΔ1)
    rw [max_eq_left hM0] at hn0 hnHigh hSmax_log
    exact nodeCount_case_small_dt hR_eq hM_eq hL_gt hR_nn hM0 hΔt hΔ1 hT hSmax_pos rfl rfl
      hn0 hnLow hnHigh hSmax_log
  · have hM_neg : M < 0 := by rw [hM_eq, one_div, Real.log_inv]; linarith [Real.log_pos h1Δ]
    have hmaxM : max M 0 = 0 := max_eq_right hM_neg.le
    rw [hmaxM, mul_zero, add_zero] at hn0 hnHigh
    rw [hmaxM, zero_add, Real.log_one, add_zero] at hSmax_log
    exact nodeCount_case_large_dt hR_eq hL_gt hR_nn hΔt hT hSmax_pos rfl rfl
      hn0 hnLow hnHigh hSmax_log

/-! ### 4. Main Sum-of-Exponentials Approximation Lemma (Lemma 2.2) -/

/-- **Main SOE Approximation Theorem** (Lemma 2.2, `\label{SOE_lemma}`): for all
$\alpha \in (0, 1)$, $\epsilon \in (0, 1/2)$, $\Delta t > 0$, and $T \ge \Delta t$, there exists a
sum-of-exponentials rule with $N_q \ge 1$ strictly positive nodes and weights achieving uniform
error $\le \epsilon$ on $[\Delta t, T]$, global positivity/smoothness/boundedness and short-time
integral bounds on $[0, \Delta t]$, and the universal logarithmic-quadratic node-count bound. -/
theorem soeApproximation_exists :
    ∃ C : ℝ, 0 < C ∧ ∀ (α ε Δt T : ℝ),
      0 < α → α < 1 → 0 < ε → ε < 1 / 2 → 0 < Δt → Δt ≤ T →
      ∃ (Nq : ℕ) (s ν : Fin Nq → ℝ),
        1 ≤ Nq ∧ (∀ l, 0 < s l) ∧ (∀ l, 0 < ν l) ∧
        (∀ t ∈ Icc Δt T, |rlKernel (1 - α) t - soeSurrogate s ν t| ≤ ε) ∧
        (∀ t ∈ Icc 0 T, 0 < soeSurrogate s ν t) ∧
        ContDiff ℝ ⊤ (soeSurrogate s ν) ∧
        (∀ t ∈ Icc 0 T, soeSurrogate s ν t ≤ ∑ l, ν l) ∧
        (∫ t in (0 : ℝ)..Δt, soeSurrogate s ν t) ≤ rlKernel (2 - α) Δt + Δt * ε ∧
        (∫ t in (0 : ℝ)..Δt, soeSurrogate s ν t) ≤ 4 * Δt ^ (1 - α) ∧
        (Nq : ℝ) ≤ C *
          (Real.log (1 / ε) * (Real.log (Real.log (1 / ε)) + Real.log (T / Δt)) +
           Real.log (1 / Δt) * (Real.log (Real.log (1 / ε)) + Real.log (1 / Δt)) + 1) := by
  classical
  refine ⟨4000, by norm_num, fun α ε Δt T hα0 hα1 hε0 hε1 hΔt hΔT ↦ ?_⟩
  have hT : 0 < T := hΔt.trans_le hΔT
  let cα : ℝ := Real.sin (Real.pi * α) / Real.pi
  have hcα_pos : 0 < cα := sin_pi_mul_div_pi_pos hα0 hα1
  have hcα_lt1 : cα < 1 := sin_pi_mul_div_pi_lt_one α
  have hcα_le_α : cα ≤ α := sin_pi_mul_div_pi_le_alpha hα0
  let Mstar : ℝ := max 1 (Δt ^ (-α))
  have hMstar_ge1 : 1 ≤ Mstar := le_max_left _ _
  have hΔt_rpow_le : Δt ^ (-α) ≤ Mstar := le_max_right _ _
  have hT_rpow_le : T ^ (-α) ≤ Mstar :=
    (Real.rpow_le_rpow_of_nonpos hΔt hΔT (neg_nonpos.mpr hα0.le)).trans hΔt_rpow_le
  have hMstar_le : Mstar ≤ max 1 (1 / Δt) := by
    refine max_le (le_max_left _ _) ?_
    rcases le_or_gt Δt 1 with hΔ1 | h1Δ
    · exact le_max_of_le_right (by
        rw [one_div, ← Real.rpow_neg_one Δt]
        exact Real.rpow_le_rpow_of_exponent_ge hΔt hΔ1 (by linarith))
    · refine le_max_of_le_left ?_
      rw [Real.rpow_neg hΔt.le, inv_le_one_iff₀]
      exact Or.inr (Real.one_le_rpow h1Δ.le hα0.le)
  let δ : ℝ := min (Δt * ε) (Δt ^ (1 - α))
  have hδ_pos : 0 < δ := lt_min (mul_pos hΔt hε0) (Real.rpow_pos_of_pos hΔt _)
  let Smax : ℝ := (2 / Δt) * Real.log (4 * Mstar / ε)
  have hlog_tail_gt : 1 < Real.log (4 * Mstar / ε) := by
    have hexp1 : Real.exp 1 < 4 * Mstar / ε := by
      have h8 : (8 : ℝ) < 4 * Mstar / ε := by rw [lt_div_iff₀ hε0]; nlinarith
      linarith [exp_one_lt_three]
    exact (Real.log_exp 1).symm ▸ Real.log_lt_log (Real.exp_pos 1) hexp1
  have hSmax_ge : 1 / Δt ≤ Smax := by
    have h1 : 1 / Δt < 2 / Δt := by gcongr; norm_num
    nlinarith [one_div_pos.mpr hΔt]
  have hSmax_pos : 0 < Smax := lt_of_lt_of_le (one_div_pos.mpr hΔt) hSmax_ge
  let J : ℕ := Nat.ceil (Real.log (Smax * T) / Real.log 2)
  let A : ℕ → ℝ := fun j ↦ (2 : ℝ) ^ j / T
  have hA_pos : ∀ j, 0 < A j := fun j ↦ by positivity
  have hA_step : ∀ j, A (j + 1) = 2 * A j := fun j ↦ by dsimp [A]; rw [pow_succ']; ring
  have hAJ_ge : Smax ≤ A J :=
    (le_div_iff₀ hT).mpr (two_pow_ceil_div_log_two_ge (mul_pos hSmax_pos hT))
  let n0 : ℕ := max 6 (Nat.ceil (Real.log (48 * Mstar / ε) / Real.log 2))
  let nLow : ℕ := max 8 (Nat.ceil (Real.log (240 / ε) / Real.log 2))
  let nHigh : ℕ := max 8 (Nat.ceil (Real.log (240 * Mstar / ε) / Real.log 2))
  let nDy : ℕ → ℕ := fun j ↦ if A j ≤ 1 then nLow else nHigh
  have hpow_neg_le : ∀ (m k : ℕ) {B : ℝ}, 0 < B → k ≤ m →
      (2 : ℝ) ^ (-((max m (Nat.ceil (Real.log B / Real.log 2)) : ℕ) : ℤ)) ≤ B⁻¹ ∧
      (2 : ℝ) ^ (-((max m (Nat.ceil (Real.log B / Real.log 2)) : ℕ) : ℤ)) ≤ ((2 : ℝ) ^ k)⁻¹ := by
    intro m k B hB hkm
    rw [zpow_neg, zpow_natCast]
    exact ⟨inv_anti₀ hB ((two_pow_ceil_div_log_two_ge hB).trans
        (by exact_mod_cast pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (le_max_right m _))),
      inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (hkm.trans (le_max_left m _)))⟩
  obtain ⟨h2n0_1', h2n0_2⟩ := hpow_neg_le 6 6 (by positivity : 0 < 48 * Mstar / ε) le_rfl
  obtain ⟨h2nLow_1', h2nLow_2⟩ := hpow_neg_le 8 8 (by positivity : 0 < 240 / ε) le_rfl
  obtain ⟨h2nHigh_1', h2nHigh_2⟩ := hpow_neg_le 8 8 (by positivity : 0 < 240 * Mstar / ε) le_rfl
  have h2n0_1 : (2 : ℝ) ^ (-(n0 : ℤ)) ≤ ε / (48 * Mstar) :=
    (inv_div (48 * Mstar) ε) ▸ h2n0_1'
  have h2nLow_1 : (2 : ℝ) ^ (-(nLow : ℤ)) ≤ ε / 240 :=
    (inv_div (240 : ℝ) ε) ▸ h2nLow_1'
  have h2nHigh_1 : (2 : ℝ) ^ (-(nHigh : ℤ)) ≤ ε / (240 * Mstar) :=
    (inv_div (240 * Mstar) ε) ▸ h2nHigh_1'
  have h2n0_64 : (2 : ℝ) ^ (-(n0 : ℤ)) ≤ 1 / 64 := h2n0_2.trans_eq (by norm_num)
  let η_tol : ℝ := min (ε / 12) (δ / 12)
  have hη_tol_pos : 0 < η_tol := lt_min (by positivity) (by positivity)
  have hη_eps : η_tol ≤ ε / 12 := min_le_left _ _
  have hη_del : η_tol ≤ δ / 12 := min_le_right _ _
  obtain ⟨N0, s0, w0, hN0_pos, hN0_le, hs0_mem, hw0_pos, herr0_exp, herr0_int⟩ :=
    exists_pos_quadrature_init_interval hα0 hΔt hΔT hη_tol_pos n0 (by omega)
  have hdy_ex : ∀ j : Fin J, ∃ (Nj : ℕ) (sj wj : Fin Nj → ℝ),
      1 ≤ Nj ∧ Nj ≤ nDy j + 1 ∧ (∀ i, sj i ∈ Icc (A j) (2 * A j)) ∧ (∀ i, 0 < wj i) ∧
      (∀ {t : ℝ}, Δt ≤ t →
        |∑ i, wj i * Real.exp (-sj i * t) -
          ∫ s in (A j)..(2 * A j), s ^ (α - 1) * Real.exp (-s * t)| ≤
          4 * (A j) ^ α * Real.exp (-(7 / 8 * A j * Δt)) * (2 : ℝ) ^ (-(nDy j : ℤ))) ∧
      |∑ i, wj i * integratedExpKernel Δt (sj i) -
        ∫ s in (A j)..(2 * A j), s ^ (α - 1) * integratedExpKernel Δt s| ≤
        4 * (A j) ^ α * min Δt (3 / A j) * (2 : ℝ) ^ (-(nDy j : ℤ)) :=
    fun j ↦ exists_pos_quadrature_dyadic_interval hα0 hα1 (hA_pos j) hΔt (nDy j)
  choose NDy sDy wDy hNDy_pos hNDy_le hsDy_mem hwDy_pos herrDy_exp herrDy_int using hdy_ex
  let Idx := Fin N0 ⊕ (Σ j : Fin J, Fin (NDy j))
  let sIdx : Idx → ℝ := Sum.elim s0 (fun p ↦ sDy p.1 p.2)
  let wIdx : Idx → ℝ := Sum.elim w0 (fun p ↦ wDy p.1 p.2)
  let Nq : ℕ := Fintype.card Idx
  let e : Fin Nq ≃ Idx := (Fintype.equivFin Idx).symm
  let s : Fin Nq → ℝ := sIdx ∘ e
  let ν : Fin Nq → ℝ := fun l ↦ cα * wIdx (e l)
  have hNq_pos : 1 ≤ Nq := by
    have hcard : Nq = N0 + ∑ j : Fin J, NDy j := by
      simp only [Nq, Idx, Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma]
    omega
  have hs_pos : ∀ l, 0 < s l := fun l ↦ by
    rcases hx : e l with i | ⟨j, i⟩
    · simp only [s, Function.comp_apply, hx, sIdx, Sum.elim_inl]; exact (hs0_mem i).1
    · simp only [s, Function.comp_apply, hx, sIdx, Sum.elim_inr]
      exact lt_of_lt_of_le (hA_pos j) (hsDy_mem j i).1
  have hν_pos : ∀ l, 0 < ν l := fun l ↦ mul_pos hcα_pos (by
    rcases hx : e l with i | ⟨j, i⟩
    · simp only [wIdx, Sum.elim_inl]; exact hw0_pos i
    · simp only [wIdx, Sum.elim_inr]; exact hwDy_pos j i)
  have hsum_split : ∀ g : ℝ → ℝ,
      ∑ l : Fin Nq, ν l * g (s l) =
        cα * ((∑ i : Fin N0, w0 i * g (s0 i)) +
          ∑ j : Fin J, ∑ i : Fin (NDy j), wDy j i * g (sDy j i)) := fun g ↦ by
    have heq : (∑ l : Fin Nq, ν l * g (s l)) = ∑ x : Idx, cα * (wIdx x * g (sIdx x)) := by
      rw [← Fintype.sum_equiv e (fun l ↦ ν l * g (s l)) (fun x ↦ cα * (wIdx x * g (sIdx x)))]
      intro l; simp [s, ν, mul_assoc]
    rw [heq, ← Finset.mul_sum, Fintype.sum_sum_type, Finset.sum_sigma']; rfl
  have hcα_M0 : cα * ((1 / T) ^ α / α) ≤ Mstar :=
    (mul_le_mul_of_nonneg_right hcα_le_α (by positivity)).trans
      ((by rw [one_div, Real.inv_rpow hT.le, ← Real.rpow_neg hT.le]; field_simp :
        α * ((1 / T) ^ α / α) = T ^ (-α)).trans_le hT_rpow_le)
  have hshort : ∫ t in (0 : ℝ)..Δt, soeSurrogate s ν t ≤ rlKernel (2 - α) Δt + δ := by
    rw [integral_soeSurrogate_eq,
      rlKernel_two_sub_eq_sin_div_pi_mul_integral hα0 hα1 hΔt,
      integral_Ioi_split_dyadic _
        (integrableOn_rpow_sub_one_mul_integratedExpKernel hα0 hα1 hΔt) hT J,
      hsum_split (integratedExpKernel Δt)]
    set I0 := ∫ u in (0 : ℝ)..(1 / T), u ^ (α - 1) * integratedExpKernel Δt u
    set IDy := fun j : ℕ ↦ ∫ u in (A j)..(2 * A j), u ^ (α - 1) * integratedExpKernel Δt u
    set ITail := ∫ u in Ioi (A J), u ^ (α - 1) * integratedExpKernel Δt u
    have hITail_nn : 0 ≤ ITail := setIntegral_nonneg measurableSet_Ioi fun u (hu : A J < u) ↦ by
      have hu0 : 0 < u := (hA_pos J).trans hu
      rw [integratedExpKernel_eq_div Δt hu0.ne']
      exact mul_nonneg (Real.rpow_nonneg hu0.le _)
        (div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))) hu0.le)
    have hcα_M0_Δt : cα * ((1 / T) ^ α / α) * Δt ≤ Δt ^ (1 - α) := by
      have hcα_M0' : cα * ((1 / T) ^ α / α) ≤ Δt ^ (-α) :=
        (mul_le_mul_of_nonneg_right hcα_le_α (by positivity)).trans
          ((by rw [one_div, Real.inv_rpow hT.le, ← Real.rpow_neg hT.le]; field_simp :
            α * ((1 / T) ^ α / α) = T ^ (-α)).trans_le
            (Real.rpow_le_rpow_of_nonpos hΔt hΔT (neg_nonpos.mpr hα0.le)))
      exact (mul_le_mul_of_nonneg_right hcα_M0' hΔt.le).trans_eq
        (by rw [← Real.rpow_add_one hΔt.ne', neg_add_eq_sub])
    have hE0 : cα * |∑ i, w0 i * integratedExpKernel Δt (s0 i) - I0| ≤ δ / 4 := by
      have h1 : cα * |∑ i, w0 i * integratedExpKernel Δt (s0 i) - I0| ≤
          8 * (cα * ((1 / T) ^ α / α) * Δt) * (2 : ℝ) ^ (-(n0 : ℤ)) + cα * η_tol := by
        calc cα * |∑ i, w0 i * integratedExpKernel Δt (s0 i) - I0|
            ≤ cα * (8 * ((1 / T) ^ α / α) * Δt * (2 : ℝ) ^ (-(n0 : ℤ)) + η_tol) := by gcongr
          _ = 8 * (cα * ((1 / T) ^ α / α) * Δt) * (2 : ℝ) ^ (-(n0 : ℤ)) + cα * η_tol := by ring
      have hp1 : 8 * (cα * ((1 / T) ^ α / α) * Δt) * (2 : ℝ) ^ (-(n0 : ℤ)) ≤ Δt * ε / 6 := by
        calc 8 * (cα * ((1 / T) ^ α / α) * Δt) * (2 : ℝ) ^ (-(n0 : ℤ))
            ≤ 8 * (Mstar * Δt) * (ε / (48 * Mstar)) := by gcongr
          _ = Δt * ε / 6 := by
              have hMs0 : Mstar ≠ 0 := (zero_lt_one.trans_le hMstar_ge1).ne'; field_simp; ring
      have hp2 : 8 * (cα * ((1 / T) ^ α / α) * Δt) * (2 : ℝ) ^ (-(n0 : ℤ)) ≤ Δt ^ (1 - α) / 6 := by
        calc 8 * (cα * ((1 / T) ^ α / α) * Δt) * (2 : ℝ) ^ (-(n0 : ℤ))
            ≤ 8 * Δt ^ (1 - α) * (1 / 64) := by gcongr
          _ ≤ Δt ^ (1 - α) / 6 := by
              have : 0 ≤ Δt ^ (1 - α) := Real.rpow_nonneg hΔt.le _; linarith
      have hpart1 : 8 * (cα * ((1 / T) ^ α / α) * Δt) * (2 : ℝ) ^ (-(n0 : ℤ)) ≤ δ / 6 := by
        dsimp [δ]; rcases le_total (Δt * ε) (Δt ^ (1 - α)) with h | h
        · rw [min_eq_left h]; exact hp1
        · rw [min_eq_right h]; exact hp2
      have hpart2 : cα * η_tol ≤ δ / 12 :=
        (mul_le_mul hcα_lt1.le hη_del hη_tol_pos.le zero_le_one).trans_eq (one_mul _)
      linarith
    have hEDy : cα * ∑ j : Fin J,
        |∑ i, wDy j i * integratedExpKernel Δt (sDy j i) - IDy j| ≤ (3 / 4 : ℝ) * δ := by
      have hsum_le : ∑ j : Fin J, |∑ i, wDy j i * integratedExpKernel Δt (sDy j i) - IDy j| ≤
          ∑ j ∈ Finset.range J, 4 * (A j) ^ α * min Δt (3 / A j) * (2 : ℝ) ^ (-(nDy j : ℤ)) := by
        rw [← Fin.sum_univ_eq_sum_range (fun j : ℕ ↦
          4 * (A j) ^ α * min Δt (3 / A j) * (2 : ℝ) ^ (-(nDy j : ℤ)))]
        exact Finset.sum_le_sum fun j _ ↦ herrDy_int j
      exact (mul_le_mul_of_nonneg_left hsum_le hcα_pos.le).trans
        (soe_dyadic_int_err hα0 hα1 hΔt hMstar_ge1 hΔt_rpow_le hMstar_le hA_pos hA_step
          J nLow nHigh h2nLow_1 (h2nLow_2.trans_eq (by norm_num))
          h2nHigh_1 (h2nHigh_2.trans_eq (by norm_num)))
    have hquad_bound :
        cα * ((∑ i, w0 i * integratedExpKernel Δt (s0 i)) +
          ∑ j : Fin J, ∑ i, wDy j i * integratedExpKernel Δt (sDy j i)) ≤
        cα * (I0 + ∑ j ∈ Finset.range J, IDy j) + δ := by
      have h1 : (∑ i, w0 i * integratedExpKernel Δt (s0 i)) - I0 ≤
          |∑ i, w0 i * integratedExpKernel Δt (s0 i) - I0| := le_abs_self _
      have h2 : (∑ j : Fin J, ∑ i, wDy j i * integratedExpKernel Δt (sDy j i)) -
          ∑ j ∈ Finset.range J, IDy j ≤
          ∑ j : Fin J, |∑ i, wDy j i * integratedExpKernel Δt (sDy j i) - IDy j| := by
        rw [← Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ IDy j), ← Finset.sum_sub_distrib]
        exact Finset.sum_le_sum fun j _ ↦ le_abs_self _
      have hmul_err := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hcα_pos.le
      linarith
    have htail_drop :
        cα * (I0 + ∑ j ∈ Finset.range J, IDy j) ≤
        cα * (I0 + (∑ j ∈ Finset.range J, IDy j) + ITail) :=
      mul_le_mul_of_nonneg_left (by linarith) hcα_pos.le
    linarith
  refine ⟨Nq, s, ν, hNq_pos, hs_pos, hν_pos, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    have ht_pos : 0 < t := hΔt.trans_le ht.1
    rw [soeSurrogate_def, rlKernel_one_sub_eq_sin_div_pi_mul_integral hα0 hα1 ht_pos,
      integral_Ioi_split_dyadic _ (integrableOn_rpow_sub_one_mul_exp_neg_mul hα0 ht_pos) hT J,
      hsum_split (fun u ↦ Real.exp (-u * t))]
    set I0 := ∫ u in (0 : ℝ)..(1 / T), u ^ (α - 1) * Real.exp (-u * t)
    set IDy := fun j : ℕ ↦ ∫ u in (A j)..(2 * A j), u ^ (α - 1) * Real.exp (-u * t)
    set ITail := ∫ u in Ioi (A J), u ^ (α - 1) * Real.exp (-u * t)
    rw [abs_sub_comm]
    change |cα * ((∑ i, w0 i * Real.exp (-s0 i * t)) +
        ∑ j : Fin J, ∑ i, wDy j i * Real.exp (-sDy j i * t)) -
      cα * (I0 + (∑ j ∈ Finset.range J, IDy j) + ITail)| ≤ ε
    rw [← mul_sub, abs_mul, abs_of_pos hcα_pos]
    have hdecomp :
        ((∑ i, w0 i * Real.exp (-s0 i * t)) +
            ∑ j : Fin J, ∑ i, wDy j i * Real.exp (-sDy j i * t)) -
          (I0 + (∑ j ∈ Finset.range J, IDy j) + ITail) =
        (∑ i, w0 i * Real.exp (-s0 i * t) - I0) +
          (∑ j : Fin J, (∑ i, wDy j i * Real.exp (-sDy j i * t) - IDy j)) - ITail := by
      rw [← Fin.sum_univ_eq_sum_range (fun j ↦ IDy j), Finset.sum_sub_distrib]; ring
    rw [hdecomp]
    have htri1 := abs_sub
      ((∑ i, w0 i * Real.exp (-s0 i * t) - I0) +
        (∑ j : Fin J, (∑ i, wDy j i * Real.exp (-sDy j i * t) - IDy j))) ITail
    have htri2 := abs_add_le (∑ i, w0 i * Real.exp (-s0 i * t) - I0)
      (∑ j : Fin J, (∑ i, wDy j i * Real.exp (-sDy j i * t) - IDy j))
    have hE0 : cα * |∑ i, w0 i * Real.exp (-s0 i * t) - I0| ≤ ε / 4 := by
      have h0 := herr0_exp t ⟨ht_pos.le, ht.2⟩
      calc cα * |∑ i, w0 i * Real.exp (-s0 i * t) - I0|
          ≤ cα * (8 * ((1 / T) ^ α / α) * (2 : ℝ) ^ (-(n0 : ℤ)) + η_tol) := by gcongr
        _ = 8 * (cα * ((1 / T) ^ α / α)) * (2 : ℝ) ^ (-(n0 : ℤ)) + cα * η_tol := by ring
        _ ≤ 8 * Mstar * (ε / (48 * Mstar)) + 1 * (ε / 12) := by gcongr
        _ = ε / 4 := by
            have hMs0 : Mstar ≠ 0 := (zero_lt_one.trans_le hMstar_ge1).ne'; field_simp; ring
    have hEDy : cα * |∑ j : Fin J, (∑ i, wDy j i * Real.exp (-sDy j i * t) - IDy j)| ≤ ε / 2 := by
      have hsum_abs :
          cα * |∑ j : Fin J, (∑ i, wDy j i * Real.exp (-sDy j i * t) - IDy j)| ≤
            cα * ∑ j : Fin J,
              4 * (A j) ^ α * Real.exp (-(7 / 8 * A j * Δt)) * (2 : ℝ) ^ (-(nDy j : ℤ)) := by
        gcongr
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ herrDy_exp j ht.1)
      rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦
        4 * (A j) ^ α * Real.exp (-(7 / 8 * A j * Δt)) * (2 : ℝ) ^ (-(nDy j : ℤ)))] at hsum_abs
      exact hsum_abs.trans (soe_dyadic_exp_err hα0 hα1 hΔt hMstar_ge1 hΔt_rpow_le hA_pos hA_step
        J nLow nHigh h2nLow_1 h2nHigh_1)
    have hETail : cα * |ITail| ≤ ε / 4 := by
      have hint_t : IntegrableOn (fun u : ℝ ↦ u ^ (α - 1) * Real.exp (-u * t)) (Ioi Smax) :=
        (integrableOn_rpow_sub_one_mul_exp_neg_mul hα0 ht_pos).mono_set
          (Ioi_subset_Ioi (le_trans (by positivity) hSmax_ge))
      have hIT_nn : 0 ≤ ITail := setIntegral_nonneg measurableSet_Ioi fun u hu ↦
        mul_nonneg (Real.rpow_nonneg ((hA_pos J).trans hu).le _) (Real.exp_pos _).le
      have hIT_le : ITail ≤ Δt ^ (-α) * Real.exp (-Smax * Δt) :=
        (setIntegral_mono_set hint_t (by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
          exact mul_nonneg (Real.rpow_nonneg (hSmax_pos.trans hu).le _) (Real.exp_pos _).le)
          (ae_of_all _ fun _ hx ↦ Ioi_subset_Ioi hAJ_ge hx)).trans
          (integral_Ioi_rpow_mul_exp_neg_mul_le hα0 hα1 hΔt ht.1 hSmax_ge)
      have hexp_tail : Real.exp (-Smax * Δt) ≤ ε / (4 * Mstar) := by
        have hSΔ : Real.log (4 * Mstar / ε) ≤ Smax * Δt := by
          have h1 : Smax * Δt = 2 * Real.log (4 * Mstar / ε) := by dsimp [Smax]; field_simp
          linarith
        calc Real.exp (-Smax * Δt) ≤ Real.exp (-Real.log (4 * Mstar / ε)) :=
              Real.exp_le_exp.mpr (by linarith)
          _ = ε / (4 * Mstar) := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
      rw [abs_of_nonneg hIT_nn]
      calc cα * ITail ≤ 1 * (Δt ^ (-α) * Real.exp (-Smax * Δt)) :=
            mul_le_mul hcα_lt1.le hIT_le hIT_nn zero_le_one
        _ ≤ Mstar * (ε / (4 * Mstar)) := by
            rw [one_mul]; exact mul_le_mul hΔt_rpow_le hexp_tail (Real.exp_pos _).le (by positivity)
        _ = ε / 4 := by
            have hMs0 : Mstar ≠ 0 := (zero_lt_one.trans_le hMstar_ge1).ne'; field_simp
    have htri :
        |((∑ i, w0 i * Real.exp (-s0 i * t) - I0) +
            ∑ j : Fin J, (∑ i, wDy j i * Real.exp (-sDy j i * t) - IDy j)) - ITail| ≤
          |∑ i, w0 i * Real.exp (-s0 i * t) - I0| +
            |∑ j : Fin J, (∑ i, wDy j i * Real.exp (-sDy j i * t) - IDy j)| + |ITail| := by
      linarith [htri1, htri2]
    have h1 := mul_le_mul_of_nonneg_left htri hcα_pos.le
    linarith
  · intro t _; exact soeSurrogate_pos hNq_pos hν_pos t
  · exact contDiff_soeSurrogate s ν
  · intro t ht; exact soeSurrogate_le_sum_weights hs_pos hν_pos ht.1
  · exact hshort.trans (add_le_add_right (min_le_left _ _) _)
  · have hshort2 : rlKernel (2 - α) Δt + δ ≤ 4 * Δt ^ (1 - α) := by
      have := rlKernel_two_sub_le hα0 hα1 hΔt.le
      have := min_le_right (Δt * ε) (Δt ^ (1 - α))
      dsimp [δ]; linarith
    exact hshort.trans hshort2
  · have hNq_eq : (Nq : ℝ) = (N0 : ℝ) + ∑ j : Fin J, (NDy j : ℝ) := by
      have hcard : Nq = N0 + ∑ j : Fin J, NDy j := by
        simp only [Nq, Idx, Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma]
      exact_mod_cast hcard
    have hNq_dy : (Nq : ℝ) ≤ (n0 : ℝ) + 1 + ∑ j ∈ Finset.range J, ((nDy j : ℝ) + 1) := by
      rw [hNq_eq, ← Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ (nDy j : ℝ) + 1)]
      have h0 : (N0 : ℝ) ≤ (n0 : ℝ) + 1 := by exact_mod_cast hN0_le
      have hdy : ∑ j : Fin J, (NDy j : ℝ) ≤ ∑ j : Fin J, ((nDy j : ℝ) + 1) :=
        Finset.sum_le_sum fun j _ ↦ by exact_mod_cast hNDy_le j
      linarith
    exact hNq_dy.trans (soe_nodeCount_le hε0 hε1 hΔt hΔT hMstar_ge1 hMstar_le hSmax_pos rfl)

/-! ### 5. Asymptotic Node-Count Corollaries and Non-Vacuity Witness -/

/-- Asymptotic $O(\log N)$ node-count complexity (remark after `\eqref{recursive_1}`): for fixed
$\alpha \in (0, 1)$, $\epsilon \in (0, 1/2)$, and fixed step size $\Delta t > 0$ with horizon
$T = N \Delta t$ ($N \ge 2$), the required SOE node count satisfies $N_q \le C \log N$ with $C$
independent of $N$. -/
theorem soeApproximation_log_complexity {α ε Δt : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hΔt : 0 < Δt) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      ∃ (Nq : ℕ) (s ν : Fin Nq → ℝ),
        1 ≤ Nq ∧ (∀ l, 0 < s l) ∧ (∀ l, 0 < ν l) ∧
        (∀ t ∈ Icc Δt ((N : ℝ) * Δt), |rlKernel (1 - α) t - soeSurrogate s ν t| ≤ ε) ∧
        (Nq : ℝ) ≤ C * Real.log (N : ℝ) := by
  obtain ⟨C0, hC0, hSOE⟩ := soeApproximation_exists
  let L : ℝ := Real.log (1 / ε)
  let M : ℝ := Real.log (1 / Δt)
  let K0 : ℝ := |L * Real.log L + M * (Real.log L + M) + 1|
  let C : ℝ := C0 * (|L| + 2 * K0 + 1)
  have hC_pos : 0 < C := mul_pos hC0 (by positivity)
  refine ⟨C, hC_pos, fun N hN ↦ ?_⟩
  have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hΔT : Δt ≤ (N : ℝ) * Δt := by nlinarith
  obtain ⟨Nq, s, ν, hNq, hs, hν, herr, _, _, _, _, _, hcount⟩ :=
    hSOE α ε Δt ((N : ℝ) * Δt) hα0 hα1 hε0 hε1 hΔt hΔT
  refine ⟨Nq, s, ν, hNq, hs, hν, herr, ?_⟩
  have hlogN_ge : (1 / 2 : ℝ) ≤ Real.log (N : ℝ) :=
    half_lt_log_two.le.trans (Real.log_le_log (by norm_num) hN_ge2)
  have hratio : ((N : ℝ) * Δt) / Δt = (N : ℝ) := mul_div_cancel_right₀ (N : ℝ) hΔt.ne'
  rw [hratio] at hcount
  have hinner :
      L * (Real.log L + Real.log (N : ℝ)) + M * (Real.log L + M) + 1 ≤
        (|L| + 2 * K0 + 1) * Real.log (N : ℝ) := by
    have hsplit : L * (Real.log L + Real.log (N : ℝ)) + M * (Real.log L + M) + 1 =
        L * Real.log (N : ℝ) + (L * Real.log L + M * (Real.log L + M) + 1) := by ring
    rw [hsplit]
    have h1 : L * Real.log (N : ℝ) ≤ |L| * Real.log (N : ℝ) :=
      mul_le_mul_of_nonneg_right (le_abs_self L) (by linarith)
    have h2 : L * Real.log L + M * (Real.log L + M) + 1 ≤ K0 := le_abs_self _
    have hK0_nn : 0 ≤ K0 := abs_nonneg _
    have h3 : K0 ≤ 2 * K0 * Real.log (N : ℝ) := by nlinarith
    nlinarith
  calc (Nq : ℝ)
      ≤ C0 * (L * (Real.log L + Real.log (N : ℝ)) + M * (Real.log L + M) + 1) := hcount
    _ ≤ C0 * ((|L| + 2 * K0 + 1) * Real.log (N : ℝ)) := mul_le_mul_of_nonneg_left hinner hC0.le
    _ = C * Real.log (N : ℝ) := by dsimp [C]; ring

/-- Asymptotic $O(\log^2 N)$ node-count complexity (remark after `\eqref{recursive_1}`): for fixed
$\alpha \in (0, 1)$, $\epsilon \in (0, 1/2)$, and fixed horizon $T > 0$ with refined step size
$\Delta t = T / N$ ($N \ge 2$), the required SOE node count satisfies $N_q \le C (\log N)^2$ with
$C$ independent of $N$. -/
theorem soeApproximation_logSq_complexity {α ε T : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hT : 0 < T) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      ∃ (Nq : ℕ) (s ν : Fin Nq → ℝ),
        1 ≤ Nq ∧ (∀ l, 0 < s l) ∧ (∀ l, 0 < ν l) ∧
        (∀ t ∈ Icc (T / (N : ℝ)) T, |rlKernel (1 - α) t - soeSurrogate s ν t| ≤ ε) ∧
        (Nq : ℝ) ≤ C * (Real.log (N : ℝ)) ^ 2 := by
  obtain ⟨C0, hC0, hSOE⟩ := soeApproximation_exists
  let L : ℝ := Real.log (1 / ε)
  let cT : ℝ := Real.log (1 / T)
  let A1 : ℝ := |L| + 2 * |cT| + |Real.log L| + 1
  let A0 : ℝ := |L * Real.log L + cT * Real.log L + cT ^ 2 + 1|
  let C : ℝ := C0 * (1 + 2 * A1 + 4 * A0 + 1)
  have hC_pos : 0 < C := mul_pos hC0 (by positivity)
  refine ⟨C, hC_pos, fun N hN ↦ ?_⟩
  have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hΔt : 0 < T / (N : ℝ) := div_pos hT hN_pos
  have hΔT : T / (N : ℝ) ≤ T := div_le_self hT.le (by linarith)
  obtain ⟨Nq, s, ν, hNq, hs, hν, herr, _, _, _, _, _, hcount⟩ :=
    hSOE α ε (T / (N : ℝ)) T hα0 hα1 hε0 hε1 hΔt hΔT
  refine ⟨Nq, s, ν, hNq, hs, hν, herr, ?_⟩
  have hlogN_ge : (1 / 2 : ℝ) ≤ Real.log (N : ℝ) :=
    half_lt_log_two.le.trans (Real.log_le_log (by norm_num) hN_ge2)
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
  have hratio : T / (T / (N : ℝ)) = (N : ℝ) := by field_simp
  have hinv_dt : Real.log (1 / (T / (N : ℝ))) = Real.log (N : ℝ) + cT := by
    rw [one_div_div, div_eq_mul_inv, Real.log_mul hN_pos.ne' (inv_ne_zero hT.ne')]
    simp [cT, one_div]
  rw [hratio, hinv_dt] at hcount
  set x : ℝ := Real.log (N : ℝ)
  have hinner :
      L * (Real.log L + x) + (x + cT) * (Real.log L + (x + cT)) + 1 ≤
        (1 + 2 * A1 + 4 * A0 + 1) * x ^ 2 := by
    have hexpand :
        L * (Real.log L + x) + (x + cT) * (Real.log L + (x + cT)) + 1 =
          x ^ 2 + (L + 2 * cT + Real.log L) * x +
            (L * Real.log L + cT * Real.log L + cT ^ 2 + 1) := by ring
    rw [hexpand]
    have hlin_coeff : L + 2 * cT + Real.log L ≤ A1 := by
      have h1 := le_abs_self L
      have h2 := le_abs_self cT
      have h3 := le_abs_self (Real.log L)
      dsimp [A1]; linarith
    have hconst : L * Real.log L + cT * Real.log L + cT ^ 2 + 1 ≤ A0 := le_abs_self _
    have hA1_nn : 0 ≤ A1 := by positivity
    have hA0_nn : 0 ≤ A0 := abs_nonneg _
    have hx_le : x ≤ 2 * x ^ 2 := by nlinarith
    have h1_le : (1 : ℝ) ≤ 4 * x ^ 2 := by nlinarith
    have hlin : (L + 2 * cT + Real.log L) * x ≤ 2 * A1 * x ^ 2 := by
      calc (L + 2 * cT + Real.log L) * x
          ≤ A1 * x := mul_le_mul_of_nonneg_right hlin_coeff hlogN_pos.le
        _ ≤ A1 * (2 * x ^ 2) := mul_le_mul_of_nonneg_left hx_le hA1_nn
        _ = 2 * A1 * x ^ 2 := by ring
    have hc : A0 ≤ 4 * A0 * x ^ 2 := by nlinarith
    nlinarith
  calc (Nq : ℝ)
      ≤ C0 * (L * (Real.log L + x) + (x + cT) * (Real.log L + (x + cT)) + 1) := hcount
    _ ≤ C0 * ((1 + 2 * A1 + 4 * A0 + 1) * x ^ 2) := mul_le_mul_of_nonneg_left hinner hC0.le
    _ = C * x ^ 2 := by dsimp [C]; ring

/-- Non-vacuity benchmark witness: instantiates `soeApproximation_exists` at
$\alpha = 1/2$, $\epsilon = 1/4$, $\Delta t = 1/2$, $T = 2$. -/
theorem soeApproximation_benchmark_witness :
    ∃ (Nq : ℕ) (s ν : Fin Nq → ℝ),
      1 ≤ Nq ∧ (∀ l, 0 < s l) ∧ (∀ l, 0 < ν l) ∧
      (∀ t ∈ Icc (1 / 2 : ℝ) 2,
        |rlKernel (1 - 1 / 2) t - soeSurrogate s ν t| ≤ 1 / 4) ∧
      (∫ t in (0 : ℝ)..(1 / 2 : ℝ), soeSurrogate s ν t) ≤
        4 * (1 / 2 : ℝ) ^ (1 - 1 / 2 : ℝ) := by
  obtain ⟨_, _, h⟩ := soeApproximation_exists
  obtain ⟨Nq, s, ν, hN, hs, hν, herr, _, _, _, _, hint, _⟩ :=
    h (1 / 2) (1 / 4) (1 / 2) 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  exact ⟨Nq, s, ν, hN, hs, hν, herr, hint⟩

end

end Papers.arxiv_2605_01305
