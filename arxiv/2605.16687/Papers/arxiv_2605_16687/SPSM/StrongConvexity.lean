module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lili Pan, Huilin Xie, Xianchao Xiu, Jiyuan
   Tao, "New Bounds for Exact Penalized Cardinality-Constrained Optimization with
   Pseudonormality Conditions", arXiv:2605.16687, https://arxiv.org/abs/2605.16687. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_16687.SPSM.ConstStepsize

import Mathlib.MeasureTheory.Function.L2Space

/-!
# Strongly Convex Convergence of the Stochastic Projected Subgradient Method (SPSM)

Formalizes Theorem 4.5 of `arXiv:2605.16687`, Section 4.2, for the stochastic projected
subgradient method (SPSM) minimizing a $\sigma$-strongly convex exact $\ell_1$ penalty objective
$F_\tau$ over the cardinality-constrained set $S(n, s)$ with stepsize
$\beta_k = \frac{2}{\sigma(k + 1)}$ under standard Lean axioms.

## Main declarations

- `spsm_strongly_convex_iterate_expectation_bound`: Theorem 4.5, Part 1,
  establishing the $O(M_2 / (\sigma^2 (k + 1)) + M_1 \|x^*\| / \sigma)$ expected squared
  distance bound to an optimal point $x^* \in S(n, s)$.
- `spsm_strongly_convex_weighted_expectation_bound`: Theorem 4.5, Part 2, establishing the
  $O(M_1 \|x^*\| + M_2 / (\sigma (k + 1)))$ weighted-ergodic suboptimality bound for
  $\tilde{x}^k = \sum_{i=1}^k \frac{2i}{k(k+1)} x^i$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2605.16687`), Section 4.2,
Theorem 4.5 (`\label{th3-11}`, `main.tex:1187-1200`).
-/

public section

open Filter Set Finset MeasureTheory
open scoped Topology BigOperators InnerProductSpace

namespace Papers.arxiv_2605_16687

/-! ### 1. Telescoping Sum and Master Strong-Convexity Inequality -/

private lemma two_mul_sum_Icc_nat_cast {k : ℕ} (hk : 1 ≤ k) :
    2 * ∑ i ∈ Finset.Icc 1 k, (i : ℝ) = (k : ℝ) * ((k : ℝ) + 1) := by
  induction hk with
  | refl => norm_num
  | @step m hm ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hIcc, Finset.sum_insert hnot, mul_add, ih]
    push_cast
    ring

private lemma spsm_strongly_convex_master_bound {n s : ℕ} {Ω : Type*}
    [m0 : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (m : ℕ → MeasurableSpace Ω) (hm : ∀ k ≥ 1, m k ≤ m0)
    {F_tau : EuclideanSpace ℝ (Fin n) → ℝ} {sigma : ℝ} (hsigma : 0 < sigma)
    (hF_sc : StrongConvexOn Set.univ sigma F_tau)
    {xStar : EuclideanSpace ℝ (Fin n)}
    {x dTilde : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    {dDet : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {beta : ℕ → ℝ} {eps M_1 M_2 : ℝ}
    (hbeta : ∀ k ≥ 1, beta k = 2 / (sigma * ((k : ℝ) + 1)))
    (hdDet_subdiff : ∀ k y,
      dDet k y ∈ Optimization.erealSubdifferential (fun z ↦ (F_tau z : EReal)) y)
    (hx1 : ∀ ω, x 1 ω ∈ sparseSet n s ∧ ‖x 1 ω - xStar‖ ≤ eps)
    (hproj : ∀ k ≥ 1, ∀ ω, IsSparseProj s (x k ω - beta k • dTilde k ω) (x (k + 1) ω))
    (hx_meas : ∀ k ≥ 1, StronglyMeasurable[m k] (x k))
    (hd_memLp : ∀ k ≥ 1, MemLp (dTilde k) 2 μ)
    (hcond : ∀ k ≥ 1, μ[dTilde k | m k] =ᵐ[μ] fun ω ↦ dDet k (x k ω))
    (hM1 : ∀ k ≥ 1, ∫ ω, ‖dTilde k ω‖ ∂μ ≤ M_1)
    (hM2 : ∀ k ≥ 1, ∫ ω, ‖dTilde k ω‖ ^ 2 ∂μ ≤ M_2)
    (hF_x_int : ∀ k ≥ 1, Integrable (fun ω ↦ F_tau (x k ω)) μ)
    {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) * ((k : ℝ) + 1) * ∫ ω, ‖x (k + 1) ω - xStar‖ ^ 2 ∂μ +
      (4 / sigma) * ∑ i ∈ Finset.Icc 1 k, (i : ℝ) * (∫ ω, F_tau (x i ω) ∂μ - F_tau xStar) ≤
      (k : ℝ) * (4 * M_2 / sigma ^ 2) +
        (2 * (k : ℝ) * ((k : ℝ) + 1) * M_1 * ‖xStar‖) / sigma := by
  have hx_mem : ∀ i ≥ 1, ∀ ω, x i ω ∈ sparseSet n s :=
    spsm_iterates_mem_sparseSet hx1 hproj
  have hx_memLp : ∀ i ≥ 1, MemLp (x i) 2 μ :=
    spsm_iterates_memLp_two m hm hx1 hproj hx_meas hd_memLp
  have hx_sq_int : ∀ i ≥ 1, Integrable (fun ω ↦ ‖x i ω - xStar‖ ^ 2) μ := fun i hi ↦
    spsm_norm_sq_integrable xStar (hx_memLp i hi)
  have hd_norm_int : ∀ i ≥ 1, Integrable (fun ω ↦ ‖dTilde i ω‖) μ := fun i hi ↦
    ((hd_memLp i hi).integrable one_le_two).norm
  have hd_sq_int : ∀ i ≥ 1, Integrable (fun ω ↦ ‖dTilde i ω‖ ^ 2) μ := fun i hi ↦
    (memLp_two_iff_integrable_sq_norm (hd_memLp i hi).aestronglyMeasurable).mp (hd_memLp i hi)
  have hprod_int : ∀ i ≥ 1, ∀ j : Fin n,
      Integrable (fun ω ↦ dTilde i ω j * (xStar - x i ω) j) μ := fun i hi j ↦
    spsm_coord_prod_integrable xStar (hx_memLp i hi) (hd_memLp i hi) j
  have hinner_tilde_int : ∀ i ≥ 1, Integrable (fun ω ↦ ⟪dTilde i ω, xStar - x i ω⟫_ℝ) μ :=
    fun i hi ↦ spsm_inner_tilde_integrable xStar (hx_memLp i hi) (hd_memLp i hi)
  have hinner_det_int : ∀ i ≥ 1,
      Integrable (fun ω ↦ ⟪dDet i (x i ω), xStar - x i ω⟫_ℝ) μ := fun i hi ↦
    condExp_inner_integrable_det (m0 := m0) ((hd_memLp i hi).integrable one_le_two)
      (stronglyMeasurable_const.sub (hx_meas i hi)) (hprod_int i hi) (hcond i hi)
  have hunbiased : ∀ i ≥ 1,
      ∫ ω, ⟪dTilde i ω, xStar - x i ω⟫_ℝ ∂μ = ∫ ω, ⟪dDet i (x i ω), xStar - x i ω⟫_ℝ ∂μ :=
    fun i hi ↦ condExp_inner_expectation_eq (hm i hi)
      ((hd_memLp i hi).integrable one_le_two) (stronglyMeasurable_const.sub (hx_meas i hi))
      (hprod_int i hi) (hcond i hi)
  have hM2_nonneg : 0 ≤ M_2 :=
    (integral_nonneg fun ω ↦ sq_nonneg (‖dTilde 1 ω‖)).trans (hM2 1 le_rfl)
  have hstep : ∀ i : ℕ, 1 ≤ i →
      (i : ℝ) * ((i : ℝ) + 1) * ∫ ω, ‖x (i + 1) ω - xStar‖ ^ 2 ∂μ +
        (4 * (i : ℝ) / sigma) * (∫ ω, F_tau (x i ω) ∂μ - F_tau xStar) ≤
        (i : ℝ) * ((i : ℝ) - 1) * ∫ ω, ‖x i ω - xStar‖ ^ 2 ∂μ +
          4 * M_2 / sigma ^ 2 + (4 * (i : ℝ) * M_1 * ‖xStar‖) / sigma := by
    intro i hi
    have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
    have hbi_eq : beta i = 2 / (sigma * ((i : ℝ) + 1)) := hbeta i hi
    have hbi_pos : 0 < beta i := by rw [hbi_eq]; positivity
    have hpt : ∀ ω, ‖x (i + 1) ω - xStar‖ ^ 2 ≤
        ‖x i ω - xStar‖ ^ 2 + beta i ^ 2 * ‖dTilde i ω‖ ^ 2 +
          2 * beta i * ‖xStar‖ * ‖dTilde i ω‖ + 2 * beta i * ⟪dTilde i ω, xStar - x i ω⟫_ℝ := by
      intro ω
      have h1 := psm_step_le_inner xStar hbi_pos.le (hx_mem i hi ω) (hproj i hi ω)
      linarith
    have hrhs_int : Integrable (fun ω ↦
        ‖x i ω - xStar‖ ^ 2 + beta i ^ 2 * ‖dTilde i ω‖ ^ 2 +
          2 * beta i * ‖xStar‖ * ‖dTilde i ω‖ + 2 * beta i * ⟪dTilde i ω, xStar - x i ω⟫_ℝ) μ :=
      (((hx_sq_int i hi).add ((hd_sq_int i hi).const_mul _)).add
        ((hd_norm_int i hi).const_mul _)).add ((hinner_tilde_int i hi).const_mul _)
    have hint_le : ∫ ω, ‖x (i + 1) ω - xStar‖ ^ 2 ∂μ ≤
        ∫ ω, ‖x i ω - xStar‖ ^ 2 ∂μ + beta i ^ 2 * ∫ ω, ‖dTilde i ω‖ ^ 2 ∂μ +
          2 * beta i * ‖xStar‖ * ∫ ω, ‖dTilde i ω‖ ∂μ +
          2 * beta i * ∫ ω, ⟪dTilde i ω, xStar - x i ω⟫_ℝ ∂μ :=
      (integral_mono (hx_sq_int (i + 1) (by omega)) hrhs_int hpt).trans_eq
        (integral_step_rhs (beta i ^ 2) (2 * beta i * ‖xStar‖) (2 * beta i)
          (hx_sq_int i hi) (hd_sq_int i hi) (hd_norm_int i hi) (hinner_tilde_int i hi))
    have hsub_exp : ∫ ω, ⟪dTilde i ω, xStar - x i ω⟫_ℝ ∂μ ≤
        F_tau xStar - ∫ ω, F_tau (x i ω) ∂μ - (sigma / 2) * ∫ ω, ‖x i ω - xStar‖ ^ 2 ∂μ := by
      rw [hunbiased i hi]
      have hsub_pt : ∀ ω, ⟪dDet i (x i ω), xStar - x i ω⟫_ℝ ≤
          F_tau xStar - F_tau (x i ω) - (sigma / 2) * ‖x i ω - xStar‖ ^ 2 := by
        intro ω
        have hsc := StrongConvexOn.subgrad_le hF_sc (hdDet_subdiff i (x i ω)) xStar
        rw [norm_sub_rev] at hsc
        linarith
      have hsc_int : Integrable (fun ω ↦
          F_tau xStar - F_tau (x i ω) - (sigma / 2) * ‖x i ω - xStar‖ ^ 2) μ :=
        ((integrable_const _).sub (hF_x_int i hi)).sub ((hx_sq_int i hi).const_mul _)
      calc ∫ ω, ⟪dDet i (x i ω), xStar - x i ω⟫_ℝ ∂μ
          ≤ ∫ ω, (F_tau xStar - F_tau (x i ω) - (sigma / 2) * ‖x i ω - xStar‖ ^ 2) ∂μ :=
            integral_mono (hinner_det_int i hi) hsc_int hsub_pt
        _ = F_tau xStar - ∫ ω, F_tau (x i ω) ∂μ -
              (sigma / 2) * ∫ ω, ‖x i ω - xStar‖ ^ 2 ∂μ := by
            have h12 : Integrable (fun ω ↦ F_tau xStar - F_tau (x i ω)) μ :=
              (integrable_const _).sub (hF_x_int i hi)
            rw [integral_sub h12 ((hx_sq_int i hi).const_mul _),
              integral_sub (integrable_const _) (hF_x_int i hi),
              integral_const, integral_const_mul]
            simp
    have hM1_mul : 2 * beta i * ‖xStar‖ * ∫ ω, ‖dTilde i ω‖ ∂μ ≤ 2 * beta i * ‖xStar‖ * M_1 :=
      mul_le_mul_of_nonneg_left (hM1 i hi) (by positivity)
    have hM2_mul : beta i ^ 2 * ∫ ω, ‖dTilde i ω‖ ^ 2 ∂μ ≤ beta i ^ 2 * M_2 :=
      mul_le_mul_of_nonneg_left (hM2 i hi) (sq_nonneg _)
    have hsub_mul : 2 * beta i * ∫ ω, ⟪dTilde i ω, xStar - x i ω⟫_ℝ ∂μ ≤
        2 * beta i *
          (F_tau xStar - ∫ ω, F_tau (x i ω) ∂μ - (sigma / 2) * ∫ ω, ‖x i ω - xStar‖ ^ 2 ∂μ) :=
      mul_le_mul_of_nonneg_left hsub_exp (by positivity)
    have hcomb : ∫ ω, ‖x (i + 1) ω - xStar‖ ^ 2 ∂μ ≤
        (1 - sigma * beta i) * ∫ ω, ‖x i ω - xStar‖ ^ 2 ∂μ +
          beta i ^ 2 * M_2 + 2 * beta i * ‖xStar‖ * M_1 +
          2 * beta i * (F_tau xStar - ∫ ω, F_tau (x i ω) ∂μ) := by
      linarith
    have hmul_i : (i : ℝ) * ((i : ℝ) + 1) * ∫ ω, ‖x (i + 1) ω - xStar‖ ^ 2 ∂μ ≤
        (i : ℝ) * ((i : ℝ) - 1) * ∫ ω, ‖x i ω - xStar‖ ^ 2 ∂μ +
          (4 * M_2 * (i : ℝ)) / (sigma ^ 2 * ((i : ℝ) + 1)) +
          (4 * (i : ℝ) * M_1 * ‖xStar‖) / sigma +
          (4 * (i : ℝ) / sigma) * (F_tau xStar - ∫ ω, F_tau (x i ω) ∂μ) := by
      have hm_le := mul_le_mul_of_nonneg_left hcomb
        (show 0 ≤ (i : ℝ) * ((i : ℝ) + 1) by positivity)
      rw [hbi_eq] at hm_le
      have hrew : (i : ℝ) * ((i : ℝ) + 1) *
          ((1 - sigma * (2 / (sigma * ((i : ℝ) + 1)))) * ∫ ω, ‖x i ω - xStar‖ ^ 2 ∂μ +
            (2 / (sigma * ((i : ℝ) + 1))) ^ 2 * M_2 +
            2 * (2 / (sigma * ((i : ℝ) + 1))) * ‖xStar‖ * M_1 +
            2 * (2 / (sigma * ((i : ℝ) + 1))) * (F_tau xStar - ∫ ω, F_tau (x i ω) ∂μ)) =
          (i : ℝ) * ((i : ℝ) - 1) * ∫ ω, ‖x i ω - xStar‖ ^ 2 ∂μ +
            (4 * M_2 * (i : ℝ)) / (sigma ^ 2 * ((i : ℝ) + 1)) +
            (4 * (i : ℝ) * M_1 * ‖xStar‖) / sigma +
            (4 * (i : ℝ) / sigma) * (F_tau xStar - ∫ ω, F_tau (x i ω) ∂μ) := by
        field_simp
        ring
      exact hm_le.trans_eq hrew
    have hM2_drop : (4 * M_2 * (i : ℝ)) / (sigma ^ 2 * ((i : ℝ) + 1)) ≤ 4 * M_2 / sigma ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_pos_of_pos hsigma]
    linarith
  let a : ℕ → ℝ := fun i ↦ (i : ℝ) * ((i : ℝ) - 1) * ∫ ω, ‖x i ω - xStar‖ ^ 2 ∂μ
  have ha_succ : ∀ i : ℕ,
      a (i + 1) = (i : ℝ) * ((i : ℝ) + 1) * ∫ ω, ‖x (i + 1) ω - xStar‖ ^ 2 ∂μ := by
    intro i
    dsimp only [a]
    push_cast
    ring
  have ha_one : a 1 = 0 := by simp [a]
  have hsum_all :
      ∑ i ∈ Finset.Icc 1 k, (4 * (i : ℝ) / sigma) * (∫ ω, F_tau (x i ω) ∂μ - F_tau xStar) ≤
        ∑ i ∈ Finset.Icc 1 k,
          ((a i - a (i + 1)) +
            (4 * M_2 / sigma ^ 2 + (4 * (i : ℝ) * M_1 * ‖xStar‖) / sigma)) := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hsi := hstep i (Finset.mem_Icc.mp hi).1
    rw [← ha_succ i] at hsi
    linarith
  rw [Finset.sum_add_distrib, sum_Icc_sub_succ a hk, ha_one, zero_sub, ha_succ k,
    Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
    nsmul_eq_mul] at hsum_all
  have hlhs_rew :
      ∑ i ∈ Finset.Icc 1 k, (4 * (i : ℝ) / sigma) * (∫ ω, F_tau (x i ω) ∂μ - F_tau xStar) =
        (4 / sigma) * ∑ i ∈ Finset.Icc 1 k, (i : ℝ) * (∫ ω, F_tau (x i ω) ∂μ - F_tau xStar) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hrhs_rew :
      ∑ i ∈ Finset.Icc 1 k, (4 * (i : ℝ) * M_1 * ‖xStar‖) / sigma =
        (2 * (k : ℝ) * ((k : ℝ) + 1) * M_1 * ‖xStar‖) / sigma := by
    have h2sum := two_mul_sum_Icc_nat_cast hk
    have hpull : ∑ i ∈ Finset.Icc 1 k, (4 * (i : ℝ) * M_1 * ‖xStar‖) / sigma =
        (2 * M_1 * ‖xStar‖ / sigma) * (2 * ∑ i ∈ Finset.Icc 1 k, (i : ℝ)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hpull, h2sum]
    ring
  rw [hlhs_rew, hrhs_rew] at hsum_all
  linarith

/-! ### 2. Theorem 4.5: Strongly Convex Convergence of SPSM -/

/-- **Theorem 4.5 (part 1)** (`\label{th3-11}`, `main.tex:1187-1194`): When $F_\tau$ is
$\sigma$-strongly convex ($\sigma > 0$) and SPSM uses stepsize $\beta_k = \frac{2}{\sigma(k+1)}$,
the expected squared distance to an optimal point $x^* \in S$ satisfies
$\mathbb{E}[\|x^{k+1} - x^*\|^2] \le \frac{4 M_2}{\sigma^2 (k + 1)} +
\frac{2 M_1 \|x^*\|}{\sigma}$. -/
theorem spsm_strongly_convex_iterate_expectation_bound {n s : ℕ} {Ω : Type*}
    [m0 : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (m : ℕ → MeasurableSpace Ω) (hm : ∀ k ≥ 1, m k ≤ m0)
    {F_tau : EuclideanSpace ℝ (Fin n) → ℝ} {sigma : ℝ} (hsigma : 0 < sigma)
    (hF_sc : StrongConvexOn Set.univ sigma F_tau)
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hxStar_opt : ∀ y ∈ sparseSet n s, F_tau xStar ≤ F_tau y)
    {x dTilde : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    {dDet : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {beta : ℕ → ℝ} {eps M_1 M_2 : ℝ}
    (hbeta : ∀ k ≥ 1, beta k = 2 / (sigma * ((k : ℝ) + 1)))
    (hdDet_subdiff : ∀ k y,
      dDet k y ∈ Optimization.erealSubdifferential (fun z ↦ (F_tau z : EReal)) y)
    (hx1 : ∀ ω, x 1 ω ∈ sparseSet n s ∧ ‖x 1 ω - xStar‖ ≤ eps)
    (hproj : ∀ k ≥ 1, ∀ ω, IsSparseProj s (x k ω - beta k • dTilde k ω) (x (k + 1) ω))
    (hx_meas : ∀ k ≥ 1, StronglyMeasurable[m k] (x k))
    (hd_memLp : ∀ k ≥ 1, MemLp (dTilde k) 2 μ)
    (hcond : ∀ k ≥ 1, μ[dTilde k | m k] =ᵐ[μ] fun ω ↦ dDet k (x k ω))
    (hM1 : ∀ k ≥ 1, ∫ ω, ‖dTilde k ω‖ ∂μ ≤ M_1)
    (hM2 : ∀ k ≥ 1, ∫ ω, ‖dTilde k ω‖ ^ 2 ∂μ ≤ M_2)
    (hF_x_int : ∀ k ≥ 1, Integrable (fun ω ↦ F_tau (x k ω)) μ)
    {k : ℕ} (hk : 1 ≤ k) :
    ∫ ω, ‖x (k + 1) ω - xStar‖ ^ 2 ∂μ ≤
      4 * M_2 / (sigma ^ 2 * ((k : ℝ) + 1)) + 2 * M_1 * ‖xStar‖ / sigma := by
  have hx_mem : ∀ i ≥ 1, ∀ ω, x i ω ∈ sparseSet n s :=
    spsm_iterates_mem_sparseSet hx1 hproj
  have hmaster := spsm_strongly_convex_master_bound m hm hsigma hF_sc hbeta hdDet_subdiff hx1
    hproj hx_meas hd_memLp hcond hM1 hM2 hF_x_int hk
  have hsum_nonneg : 0 ≤ (4 / sigma) *
      ∑ i ∈ Finset.Icc 1 k, (i : ℝ) * (∫ ω, F_tau (x i ω) ∂μ - F_tau xStar) := by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i hi ↦ ?_)
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hopt_i : 0 ≤ ∫ ω, F_tau (x i ω) ∂μ - F_tau xStar := by
      have hle : F_tau xStar ≤ ∫ ω, F_tau (x i ω) ∂μ := by
        calc F_tau xStar = ∫ _ : Ω, F_tau xStar ∂μ := by rw [integral_const]; simp
          _ ≤ ∫ ω, F_tau (x i ω) ∂μ :=
            integral_mono (integrable_const _) (hF_x_int i hi1)
              fun ω ↦ hxStar_opt (x i ω) (hx_mem i hi1 ω)
      linarith
    exact mul_nonneg (Nat.cast_nonneg i) hopt_i
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdiv : ∫ ω, ‖x (k + 1) ω - xStar‖ ^ 2 ∂μ ≤
      ((k : ℝ) * (4 * M_2 / sigma ^ 2) +
          (2 * (k : ℝ) * ((k : ℝ) + 1) * M_1 * ‖xStar‖) / sigma) /
        ((k : ℝ) * ((k : ℝ) + 1)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have halg :
      ((k : ℝ) * (4 * M_2 / sigma ^ 2) +
          (2 * (k : ℝ) * ((k : ℝ) + 1) * M_1 * ‖xStar‖) / sigma) /
          ((k : ℝ) * ((k : ℝ) + 1)) =
        4 * M_2 / (sigma ^ 2 * ((k : ℝ) + 1)) + 2 * M_1 * ‖xStar‖ / sigma := by
    field_simp
  exact hdiv.trans_eq halg

/-- **Theorem 4.5 (part 2)** (`main.tex:1195-1200`): Under the assumptions of Theorem 4.5, the
weighted ergodic iterate $\tilde{x}^k = \sum_{i=1}^k \frac{2i}{k(k+1)} x^i$ satisfies
$\mathbb{E}[F_\tau(\tilde{x}^k) - F_\tau(x^*)] \le M_1 \|x^*\| + \frac{2 M_2}{\sigma(k + 1)}$. -/
theorem spsm_strongly_convex_weighted_expectation_bound {n s : ℕ} {Ω : Type*}
    [m0 : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (m : ℕ → MeasurableSpace Ω) (hm : ∀ k ≥ 1, m k ≤ m0)
    {F_tau : EuclideanSpace ℝ (Fin n) → ℝ} {sigma : ℝ} (hsigma : 0 < sigma)
    (hF_sc : StrongConvexOn Set.univ sigma F_tau)
    {xStar : EuclideanSpace ℝ (Fin n)}
    {x dTilde : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    {dDet : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {beta : ℕ → ℝ} {eps M_1 M_2 : ℝ}
    (hbeta : ∀ k ≥ 1, beta k = 2 / (sigma * ((k : ℝ) + 1)))
    (hdDet_subdiff : ∀ k y,
      dDet k y ∈ Optimization.erealSubdifferential (fun z ↦ (F_tau z : EReal)) y)
    (hx1 : ∀ ω, x 1 ω ∈ sparseSet n s ∧ ‖x 1 ω - xStar‖ ≤ eps)
    (hproj : ∀ k ≥ 1, ∀ ω, IsSparseProj s (x k ω - beta k • dTilde k ω) (x (k + 1) ω))
    (hx_meas : ∀ k ≥ 1, StronglyMeasurable[m k] (x k))
    (hd_memLp : ∀ k ≥ 1, MemLp (dTilde k) 2 μ)
    (hcond : ∀ k ≥ 1, μ[dTilde k | m k] =ᵐ[μ] fun ω ↦ dDet k (x k ω))
    (hM1 : ∀ k ≥ 1, ∫ ω, ‖dTilde k ω‖ ∂μ ≤ M_1)
    (hM2 : ∀ k ≥ 1, ∫ ω, ‖dTilde k ω‖ ^ 2 ∂μ ≤ M_2)
    (hF_x_int : ∀ k ≥ 1, Integrable (fun ω ↦ F_tau (x k ω)) μ)
    {k : ℕ} (hk : 1 ≤ k) :
    ∫ ω, (F_tau (∑ i ∈ Finset.Icc 1 k, ((2 * (i : ℝ)) / ((k : ℝ) * ((k : ℝ) + 1))) • x i ω) -
      F_tau xStar) ∂μ ≤ M_1 * ‖xStar‖ + 2 * M_2 / (sigma * ((k : ℝ) + 1)) := by
  have hF_conv : ConvexOn ℝ Set.univ F_tau := StrongConvexOn.convexOn hF_sc hsigma.le
  have hx_aesm : ∀ i ≥ 1, AEStronglyMeasurable (x i) μ := fun i hi ↦
    ((hx_meas i hi).mono (hm i hi)).aestronglyMeasurable
  have hx_memLp : ∀ i ≥ 1, MemLp (x i) 2 μ :=
    spsm_iterates_memLp_two m hm hx1 hproj hx_meas hd_memLp
  have hx_sq_int : ∀ i ≥ 1, Integrable (fun ω ↦ ‖x i ω - xStar‖ ^ 2) μ := fun i hi ↦
    spsm_norm_sq_integrable xStar (hx_memLp i hi)
  have hmaster := spsm_strongly_convex_master_bound m hm hsigma hF_sc hbeta hdDet_subdiff hx1
    hproj hx_meas hd_memLp hcond hM1 hM2 hF_x_int hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsq_nonneg : 0 ≤ (k : ℝ) * ((k : ℝ) + 1) * ∫ ω, ‖x (k + 1) ω - xStar‖ ^ 2 ∂μ :=
    mul_nonneg (by positivity) (integral_nonneg fun ω ↦ sq_nonneg _)
  let w : ℕ → ℝ := fun i ↦ (2 * (i : ℝ)) / ((k : ℝ) * ((k : ℝ) + 1))
  have hw_nonneg : ∀ i ∈ Finset.Icc 1 k, 0 ≤ w i := fun i _ ↦ by dsimp only [w]; positivity
  have hw_sum : ∑ i ∈ Finset.Icc 1 k, w i = 1 := by
    have hpull : ∑ i ∈ Finset.Icc 1 k, w i =
        (2 * ∑ i ∈ Finset.Icc 1 k, (i : ℝ)) / ((k : ℝ) * ((k : ℝ) + 1)) := by
      dsimp only [w]
      rw [← Finset.sum_div, ← Finset.mul_sum]
    rw [hpull, two_mul_sum_Icc_nat_cast hk, div_self (by positivity)]
  have hjensen :
      ∫ ω, (F_tau (∑ i ∈ Finset.Icc 1 k, w i • x i ω) - F_tau xStar) ∂μ ≤
        ∑ i ∈ Finset.Icc 1 k, w i * (∫ ω, F_tau (x i ω) ∂μ - F_tau xStar) :=
    jensen_subopt_expectation_le hF_conv xStar hx_aesm hx_sq_int hF_x_int hw_nonneg hw_sum
  have hw_sum_rew :
      ∑ i ∈ Finset.Icc 1 k, w i * (∫ ω, F_tau (x i ω) ∂μ - F_tau xStar) =
        (2 / ((k : ℝ) * ((k : ℝ) + 1))) *
          ∑ i ∈ Finset.Icc 1 k, (i : ℝ) * (∫ ω, F_tau (x i ω) ∂μ - F_tau xStar) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [w]
    ring
  have hdiv :
      (2 / ((k : ℝ) * ((k : ℝ) + 1))) *
          ∑ i ∈ Finset.Icc 1 k, (i : ℝ) * (∫ ω, F_tau (x i ω) ∂μ - F_tau xStar) ≤
        ((k : ℝ) * (4 * M_2 / sigma ^ 2) +
            (2 * (k : ℝ) * ((k : ℝ) + 1) * M_1 * ‖xStar‖) / sigma) /
          (2 * (k : ℝ) * ((k : ℝ) + 1) / sigma) := by
    rw [le_div_iff₀ (by positivity)]
    have hcoeff : (2 / ((k : ℝ) * ((k : ℝ) + 1)) *
        ∑ i ∈ Finset.Icc 1 k, (i : ℝ) * (∫ ω, F_tau (x i ω) ∂μ - F_tau xStar)) *
        (2 * (k : ℝ) * ((k : ℝ) + 1) / sigma) =
        (4 / sigma) * ∑ i ∈ Finset.Icc 1 k, (i : ℝ) * (∫ ω, F_tau (x i ω) ∂μ - F_tau xStar) := by
      field_simp
      ring
    linarith
  have halg :
      ((k : ℝ) * (4 * M_2 / sigma ^ 2) +
          (2 * (k : ℝ) * ((k : ℝ) + 1) * M_1 * ‖xStar‖) / sigma) /
          (2 * (k : ℝ) * ((k : ℝ) + 1) / sigma) =
        M_1 * ‖xStar‖ + 2 * M_2 / (sigma * ((k : ℝ) + 1)) := by
    field_simp
    ring
  exact hjensen.trans ((hw_sum_rew ▸ hdiv).trans_eq halg)

end Papers.arxiv_2605_16687
