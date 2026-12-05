module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Rezapour, Vahed Maroufy,
   "Ball-Codifference Screening for Heavy-Tailed Predictors", arXiv:2607.20821 (v1),
   https://arxiv.org/abs/2607.20821. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.EmpiricalProcess.Bracketing
public import Papers.arxiv_2607_20821.LocalDenominator

import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.Support
import TauCeti.Probability.Independence.InfinitePi

/-!
# Leave-Two-Out $L^2$ Rates, Inverse Continuity, and Local Denominator Stability

Lean 4 formalization of the leave-two-out $O(n^{-1})$ $L^2$ concentration rates, the
product-ball indicator class `productBallIndicatorClass`,
and the $O_p(n^{-1/2})$ inverse-denominator and trimmed-denominator stability bounds from
Appendix D of Mohsen Rezapour and Vahed Maroufy, *Ball-Codifference
Screening for Heavy-Tailed Predictors* (`arXiv:2607.20821v1`), under
`namespace Papers.arxiv_2607_20821`.

## Main declarations

* `Papers.arxiv_2607_20821.integral_sq_empKernelAvg_sub_integral_le_of_pi`,
  `Papers.arxiv_2607_20821.integral_sq_empKernelAvg_sub_integral_le_of_iIndepFun`,
  `Papers.arxiv_2607_20821.integral_sq_empDeltaXY_sub_piBall_le_of_pi`,
  `Papers.arxiv_2607_20821.integral_sq_empC1_sub_le_of_pi`: leave-two-out $O(n^{-1})$ $L^2$
  concentration rates for empirical ball probabilities and trigonometric sums.
* `Papers.arxiv_2607_20821.abs_inv_pow_sub_le_of_ge`,
  `Papers.arxiv_2607_20821.abs_inv_pow_sub_le_of_abs_sub_lt`,
  `abs_inv_sub_inv_le_of_abs_sub_lt`, `abs_inv_sq_sub_inv_sq_le_of_abs_sub_lt`,
  `Papers.arxiv_2607_20821.abs_inv_pow_sub_le_rpow_of_abs_sub_lt`,
  `Papers.arxiv_2607_20821.abs_inv_pow_max_sub_le`: `\label{lem:inverse_continuity}` for
  $a \in \mathbb{N}$ (specializing to $a \in \{1, 2\}$) and trimmed Lipschitz bounds.
* `Papers.arxiv_2607_20821.productBallIndicatorClass`,
  `Papers.arxiv_2607_20821.abs_empDeltaXY_sub_piBall_le_empiricalSupDiscrepancy`,
  `Papers.arxiv_2607_20821.tendsto_measureReal_exists_empDeltaXY_lt`: uniform Glivenko-Cantelli
  control of $\min_{i,j} \Delta^{XY}_{ij} \ge \pi_0 / 2$ when $\pi_{ij} \ge \pi_0 > 0$ a.s.
* `Papers.arxiv_2607_20821.op_sqrt_avg_abs_invPow_empDeltaXY_sub`,
  `Papers.arxiv_2607_20821.tendsto_measureReal_avg_abs_inv_empDeltaXY_sub_ge`,
  `Papers.arxiv_2607_20821.tendsto_measureReal_avg_abs_invSq_empDeltaXY_sub_ge`,
  `Papers.arxiv_2607_20821.measureReal_avg_abs_trimmedInvPow_sub_ge_le`,
  `Papers.arxiv_2607_20821.tendsto_measureReal_avg_abs_trimmedInv_sub_ge`: $O_p(n^{-1/2})$
  and trimmed inverse-denominator stability theorems.

## Source correspondence

* `ball_codifference.tex`: Appendix D (`\label{app:local}`, and the inverse-denominator rates
  following it).

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2607_20821

/-! ### 1. Leave-Two-Out $O(n^{-1})$ $L^2$ Concentration Rates -/

section LeaveTwoOutL2

private lemma nonempty_of_isProbability {α : Type*} [MeasurableSpace α] (F : Measure α)
    [IsProbabilityMeasure F] : Nonempty α := by
  by_contra h
  rw [not_nonempty_iff] at h
  have hu := IsProbabilityMeasure.measure_univ (μ := F)
  simp [Set.univ_eq_empty_iff.mpr h] at hu

/-- Leave-two-out $O(n^{-1})$ $L^2$ concentration rate for any bounded measurable kernel
$\varphi : \alpha \times \alpha \times \alpha \to [a, b]$ under independent identically
distributed samples on `Measure.pi`. -/
theorem integral_sq_empKernelAvg_sub_integral_le_of_pi
    {α : Type*} [MeasurableSpace α] (F : Measure α) [IsProbabilityMeasure F]
    {n : ℕ} (hn : 3 ≤ n) {φ : α → α → α → ℝ}
    (hφ_meas : Measurable fun q : (α × α) × α ↦ φ q.1.1 q.1.2 q.2)
    {a b : ℝ} (hφ_bd : ∀ u v w, φ u v w ∈ Set.Icc a b) :
    ∫ x : Fin n → α, (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
        ((n : ℝ)⁻¹ * ∑ k : Fin n, φ (x i) (x j) (x k) -
          ∫ w, φ (x i) (x j) w ∂F) ^ 2 ∂(Measure.pi fun _ : Fin n ↦ F) ≤
      (b - a) ^ 2 / (2 * ((n - 2 : ℕ) : ℝ)) + 8 * (b - a) ^ 2 / (n : ℝ) ^ 2 := by
  let πn := Measure.pi fun _ : Fin n ↦ F
  let m : α → α → ℝ := fun u v ↦ ∫ w, φ u v w ∂F
  have hm_meas : Measurable fun p : α × α ↦ m p.1 p.2 :=
    hφ_meas.stronglyMeasurable.integral_prod_right'.measurable
  have ⟨x₀⟩ : Nonempty α := nonempty_of_isProbability F
  have hba : 0 ≤ b - a := sub_nonneg.mpr ((hφ_bd x₀ x₀ x₀).1.trans (hφ_bd x₀ x₀ x₀).2)
  have hm_mem (u v : α) : m u v ∈ Set.Icc a b := by
    have hmeas_w : Measurable fun w ↦ φ u v w :=
      hφ_meas.comp ((measurable_const (a := (u, v))).prodMk measurable_id)
    have hint_w : Integrable (fun w ↦ φ u v w) F :=
      Integrable.of_bound hmeas_w.aestronglyMeasurable (max |a| |b|) (ae_of_all _ fun w ↦ by
        rw [Real.norm_eq_abs]; exact abs_le_max_abs_abs (hφ_bd u v w).1 (hφ_bd u v w).2)
    exact ⟨by simpa [integral_const, probReal_univ] using
        integral_mono (integrable_const a) hint_w fun w ↦ (hφ_bd u v w).1,
      by simpa [integral_const, probReal_univ] using
        integral_mono hint_w (integrable_const b) fun w ↦ (hφ_bd u v w).2⟩
  have hterm_meas (i j : Fin n) : Measurable fun x : Fin n → α ↦
      ((n : ℝ)⁻¹ * ∑ k : Fin n, φ (x i) (x j) (x k) - m (x i) (x j)) ^ 2 := by
    have hm1 : Measurable fun x : Fin n → α ↦ (n : ℝ)⁻¹ * ∑ k : Fin n, φ (x i) (x j) (x k) := by
      refine measurable_const.mul (Finset.measurable_sum Finset.univ fun k _ ↦ ?_)
      have hp : Measurable fun x : Fin n → α ↦ ((x i, x j), x k) :=
        ((measurable_pi_apply i).prodMk (measurable_pi_apply j)).prodMk (measurable_pi_apply k)
      exact hφ_meas.comp hp
    have hm2 : Measurable fun x : Fin n → α ↦ m (x i) (x j) := by
      have hp2 : Measurable fun x : Fin n → α ↦ (x i, x j) :=
        (measurable_pi_apply i).prodMk (measurable_pi_apply j)
      exact hm_meas.comp hp2
    exact (hm1.sub hm2).pow_const 2
  have hterm_bd (i j : Fin n) (x : Fin n → α) :
      ((n : ℝ)⁻¹ * ∑ k : Fin n, φ (x i) (x j) (x k) - m (x i) (x j)) ^ 2 ≤ (b - a) ^ 2 := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have havg : (n : ℝ)⁻¹ * ∑ k : Fin n, φ (x i) (x j) (x k) ∈ Set.Icc a b := by
      have hlo : (n : ℝ) * a ≤ ∑ k : Fin n, φ (x i) (x j) (x k) :=
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] :
          (n : ℝ) * a = ∑ _ : Fin n, a).trans_le
          (Finset.sum_le_sum fun k _ ↦ (hφ_bd (x i) (x j) (x k)).1)
      have hhi : ∑ k : Fin n, φ (x i) (x j) (x k) ≤ (n : ℝ) * b :=
        (Finset.sum_le_sum fun k _ ↦ (hφ_bd (x i) (x j) (x k)).2).trans_eq
          (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
      refine ⟨(inv_mul_cancel_left₀ hn_pos.ne' a).symm.trans_le
        (mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr hn_pos.le)),
        (mul_le_mul_of_nonneg_left hhi (inv_nonneg.mpr hn_pos.le)).trans_eq
        (inv_mul_cancel_left₀ hn_pos.ne' b)⟩
    have hm := hm_mem (x i) (x j)
    have habs : |(n : ℝ)⁻¹ * ∑ k : Fin n, φ (x i) (x j) (x k) - m (x i) (x j)| ≤ b - a :=
      abs_le.mpr ⟨by linarith [havg.1, hm.2], by linarith [havg.2, hm.1]⟩
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hterm_int (i j : Fin n) : Integrable (fun x : Fin n → α ↦
      ((n : ℝ)⁻¹ * ∑ k : Fin n, φ (x i) (x j) (x k) - m (x i) (x j)) ^ 2) πn :=
    Integrable.of_bound (hterm_meas i j).aestronglyMeasurable ((b - a) ^ 2)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hterm_bd i j x)
  have hterm_rate (i j : Fin n) :
      ∫ x : Fin n → α, ((n : ℝ)⁻¹ * ∑ k : Fin n, φ (x i) (x j) (x k) - m (x i) (x j)) ^ 2 ∂πn ≤
        (b - a) ^ 2 / (2 * ((n - 2 : ℕ) : ℝ)) + 8 * (b - a) ^ 2 / (n : ℝ) ^ 2 := by
    let S : Finset (Fin n) := (Finset.univ.erase i).erase j
    have hS_ge : n - 2 ≤ S.card := by
      have h1 : (Finset.univ.erase i).card = n - 1 :=
        (Finset.card_erase_of_mem (Finset.mem_univ i)).trans (by simp)
      have h2 : (Finset.univ.erase i).card - 1 ≤ S.card := Finset.pred_card_le_card_erase
      omega
    let g_lo : (Fin n → α) → ℝ := fun x ↦
      ((S.card : ℝ)⁻¹ * ∑ k ∈ S, (φ (x i) (x j) (x k) - m (x i) (x j))) ^ 2
    have hS_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr (by omega)
    have hg_lo_meas : Measurable g_lo := by
      refine (measurable_const.mul (Finset.measurable_sum S fun k _ ↦ ?_)).pow_const 2
      have hp : Measurable fun x : Fin n → α ↦ ((x i, x j), x k) :=
        ((measurable_pi_apply i).prodMk (measurable_pi_apply j)).prodMk (measurable_pi_apply k)
      have hp2 : Measurable fun x : Fin n → α ↦ (x i, x j) :=
        (measurable_pi_apply i).prodMk (measurable_pi_apply j)
      exact (hφ_meas.comp hp).sub (hm_meas.comp hp2)
    have hg_lo_int : Integrable g_lo πn :=
      Integrable.of_bound hg_lo_meas.aestronglyMeasurable ((b - a) ^ 2) (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have habs : |(S.card : ℝ)⁻¹ * ∑ k ∈ S, (φ (x i) (x j) (x k) - m (x i) (x j))| ≤ b - a := by
          have hsum_le : |∑ k ∈ S, (φ (x i) (x j) (x k) - m (x i) (x j))| ≤
              (S.card : ℝ) * (b - a) := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ ↦ ?_).trans_eq
              (by rw [Finset.sum_const, nsmul_eq_mul]))
            have hw := hφ_bd (x i) (x j) (x k); have hm := hm_mem (x i) (x j)
            exact abs_le.mpr ⟨by linarith [hw.1, hm.2], by linarith [hw.2, hm.1]⟩
          rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hS_pos.le)]
          exact (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hS_pos.le)).trans_eq
            (inv_mul_cancel_left₀ hS_pos.ne' _)
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2)
    have hpt (x : Fin n → α) :
        ((n : ℝ)⁻¹ * ∑ k : Fin n, φ (x i) (x j) (x k) - m (x i) (x j)) ^ 2 ≤
          2 * g_lo x + 8 * (b - a) ^ 2 / (n : ℝ) ^ 2 := by
      have hsplit : (n : ℝ)⁻¹ * ∑ k : Fin n, φ (x i) (x j) (x k) - m (x i) (x j) =
          ((S.card : ℝ)⁻¹ * ∑ k ∈ S, (φ (x i) (x j) (x k) - m (x i) (x j))) +
            ((n : ℝ)⁻¹ * ∑ k : Fin n, φ (x i) (x j) (x k) -
              (S.card : ℝ)⁻¹ * ∑ k ∈ S, φ (x i) (x j) (x k)) := by
        simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_sub]
        rw [inv_mul_cancel_left₀ hS_pos.ne']; ring
      have htail :
          ((n : ℝ)⁻¹ * ∑ k : Fin n, φ (x i) (x j) (x k) -
            (S.card : ℝ)⁻¹ * ∑ k ∈ S, φ (x i) (x j) (x k)) ^ 2 ≤
            4 * (b - a) ^ 2 / (n : ℝ) ^ 2 := by
        have h1 := abs_fullAvg_sub_subsetAvg_le hn hS_ge fun k ↦ hφ_bd (x i) (x j) (x k)
        have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        rw [sq_abs] at h2
        exact h2.trans_eq (by ring)
      have hsq2 : ∀ u v : ℝ, (u + v) ^ 2 ≤ 2 * u ^ 2 + 2 * v ^ 2 := fun u v ↦ by
        nlinarith [sq_nonneg (u - v)]
      dsimp only [g_lo]
      rw [hsplit]
      exact (hsq2 _ _).trans (add_le_add le_rfl
        ((mul_le_mul_of_nonneg_left htail zero_le_two).trans_eq (by ring)))
    have hL2 := integral_pi_avg_leaveTwo_sq_le F hn i j hφ_meas hφ_bd
    calc ∫ x : Fin n → α, ((n : ℝ)⁻¹ * ∑ k : Fin n, φ (x i) (x j) (x k) - m (x i) (x j)) ^ 2 ∂πn
        ≤ ∫ x : Fin n → α, (2 * g_lo x + 8 * (b - a) ^ 2 / (n : ℝ) ^ 2) ∂πn :=
          integral_mono (hterm_int i j)
            ((hg_lo_int.const_mul 2).add (integrable_const _)) hpt
      _ = 2 * ∫ x : Fin n → α, g_lo x ∂πn + 8 * (b - a) ^ 2 / (n : ℝ) ^ 2 := by
          rw [integral_add (hg_lo_int.const_mul 2) (integrable_const _), integral_const_mul,
            integral_const, probReal_univ, one_smul]
      _ ≤ 2 * ((b - a) ^ 2 / (4 * ((n - 2 : ℕ) : ℝ))) + 8 * (b - a) ^ 2 / (n : ℝ) ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_left hL2 zero_le_two) le_rfl
      _ = (b - a) ^ 2 / (2 * ((n - 2 : ℕ) : ℝ)) + 8 * (b - a) ^ 2 / (n : ℝ) ^ 2 := by ring
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hterm_int i j]
  have hsum_bd :
      ∑ i : Fin n, ∫ x, ∑ j : Fin n,
        ((n : ℝ)⁻¹ * ∑ k : Fin n, φ (x i) (x j) (x k) - m (x i) (x j)) ^ 2 ∂πn ≤
        (n : ℝ) ^ 2 * ((b - a) ^ 2 / (2 * ((n - 2 : ℕ) : ℝ)) + 8 * (b - a) ^ 2 / (n : ℝ) ^ 2) := by
    have hrow (i : Fin n) :
        ∫ x, ∑ j : Fin n,
          ((n : ℝ)⁻¹ * ∑ k : Fin n, φ (x i) (x j) (x k) - m (x i) (x j)) ^ 2 ∂πn ≤
          (n : ℝ) * ((b - a) ^ 2 / (2 * ((n - 2 : ℕ) : ℝ)) + 8 * (b - a) ^ 2 / (n : ℝ) ^ 2) := by
      rw [integral_finsetSum Finset.univ fun j _ ↦ hterm_int i j]
      exact (Finset.sum_le_sum fun j _ ↦ hterm_rate i j).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    exact (Finset.sum_le_sum fun i _ ↦ hrow i).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
  calc (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∫ x, ∑ j : Fin n,
        ((n : ℝ)⁻¹ * ∑ k : Fin n, φ (x i) (x j) (x k) - m (x i) (x j)) ^ 2 ∂πn
      ≤ (n : ℝ)⁻¹ ^ 2 * ((n : ℝ) ^ 2 *
          ((b - a) ^ 2 / (2 * ((n - 2 : ℕ) : ℝ)) + 8 * (b - a) ^ 2 / (n : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum_bd (sq_nonneg _)
    _ = (b - a) ^ 2 / (2 * ((n - 2 : ℕ) : ℝ)) + 8 * (b - a) ^ 2 / (n : ℝ) ^ 2 := by
        field_simp [hn_pos.ne']

/-- Leave-two-out $O(n^{-1})$ $L^2$ concentration rate under general `iIndepFun W P`. -/
theorem integral_sq_empKernelAvg_sub_integral_le_of_iIndepFun
    {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] {P : Measure Ω}
    {F : Measure α} [IsProbabilityMeasure F]
    {n : ℕ} (hn : 3 ≤ n) {W : Fin n → Ω → α}
    (hW_indep : iIndepFun W P) (hW_law : ∀ k, HasLaw (W k) F P)
    {φ : α → α → α → ℝ} (hφ_meas : Measurable fun q : (α × α) × α ↦ φ q.1.1 q.1.2 q.2)
    {a b : ℝ} (hφ_bd : ∀ u v w, φ u v w ∈ Set.Icc a b) :
    ∫ ω, (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
        ((n : ℝ)⁻¹ * ∑ k : Fin n, φ (W i ω) (W j ω) (W k ω) -
          ∫ w, φ (W i ω) (W j ω) w ∂F) ^ 2 ∂P ≤
      (b - a) ^ 2 / (2 * ((n - 2 : ℕ) : ℝ)) + 8 * (b - a) ^ 2 / (n : ℝ) ^ 2 := by
  have hpi_law : HasLaw (fun ω i ↦ W i ω) (Measure.pi fun _ : Fin n ↦ F) P :=
    hW_indep.hasLaw_pi hW_law
  let m : α → α → ℝ := fun u v ↦ ∫ w, φ u v w ∂F
  have hm_meas : Measurable fun p : α × α ↦ m p.1 p.2 :=
    hφ_meas.stronglyMeasurable.integral_prod_right'.measurable
  let Φ : (Fin n → α) → ℝ := fun x ↦ (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
    ((n : ℝ)⁻¹ * ∑ k : Fin n, φ (x i) (x j) (x k) - m (x i) (x j)) ^ 2
  have hΦ_meas : Measurable Φ := by
    refine measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
      Finset.measurable_sum Finset.univ fun j _ ↦ ?_)
    have hm1 : Measurable fun x : Fin n → α ↦ (n : ℝ)⁻¹ * ∑ k : Fin n, φ (x i) (x j) (x k) := by
      refine measurable_const.mul (Finset.measurable_sum Finset.univ fun k _ ↦ ?_)
      have hp : Measurable fun x : Fin n → α ↦ ((x i, x j), x k) :=
        ((measurable_pi_apply i).prodMk (measurable_pi_apply j)).prodMk (measurable_pi_apply k)
      exact hφ_meas.comp hp
    have hm2 : Measurable fun x : Fin n → α ↦ m (x i) (x j) := by
      have hp2 : Measurable fun x : Fin n → α ↦ (x i, x j) :=
        (measurable_pi_apply i).prodMk (measurable_pi_apply j)
      exact hm_meas.comp hp2
    exact (hm1.sub hm2).pow_const 2
  have hcomp : (fun ω ↦ (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
      ((n : ℝ)⁻¹ * ∑ k : Fin n, φ (W i ω) (W j ω) (W k ω) -
        ∫ w, φ (W i ω) (W j ω) w ∂F) ^ 2) = Φ ∘ fun ω i ↦ W i ω := rfl
  rw [hcomp, hpi_law.integral_comp hΦ_meas.aestronglyMeasurable]
  exact integral_sq_empKernelAvg_sub_integral_le_of_pi F hn hφ_meas hφ_bd

/-- Leave-two-out $O(n^{-1})$ $L^2$ concentration rate for $\Delta^{XY}_{ij} - \pi_{ij}$. -/
theorem integral_sq_empDeltaXY_sub_piBall_le_of_pi
    {𝓧 𝓨 : Type*} [PseudoMetricSpace 𝓧] [MeasurableSpace 𝓧] [BorelSpace 𝓧]
    [SecondCountableTopology 𝓧] [PseudoMetricSpace 𝓨] [MeasurableSpace 𝓨] [BorelSpace 𝓨]
    [SecondCountableTopology 𝓨] (F : Measure (𝓧 × 𝓨)) [IsProbabilityMeasure F]
    {n : ℕ} (hn : 3 ≤ n) :
    ∫ z : Fin n → 𝓧 × 𝓨, (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
        (empDeltaXY (fun k ↦ (z k).1) (fun k ↦ (z k).2) i j -
          piBall F (z i) (z j)) ^ 2 ∂(Measure.pi fun _ : Fin n ↦ F) ≤
      1 / (2 * ((n - 2 : ℕ) : ℝ)) + 8 / (n : ℝ) ^ 2 := by
  let φ : (𝓧 × 𝓨) → (𝓧 × 𝓨) → (𝓧 × 𝓨) → ℝ :=
    fun w₁ w₂ w ↦ (prodMetricBall w₁ w₂).indicator (fun _ ↦ (1 : ℝ)) w
  have hφ_meas : Measurable fun q : ((𝓧 × 𝓨) × (𝓧 × 𝓨)) × (𝓧 × 𝓨) ↦ φ q.1.1 q.1.2 q.2 :=
    (measurable_prodMetricBall_indicator (𝓧 := 𝓧) (𝓨 := 𝓨)).comp
      ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hφ_bd (u v w : 𝓧 × 𝓨) : φ u v w ∈ Set.Icc (0 : ℝ) 1 := by
    classical
    dsimp [φ]
    by_cases h : w ∈ prodMetricBall u v <;> simp [h]
  have heq : (fun z : Fin n → 𝓧 × 𝓨 ↦ (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
        (empDeltaXY (fun k ↦ (z k).1) (fun k ↦ (z k).2) i j - piBall F (z i) (z j)) ^ 2) =
      fun z : Fin n → 𝓧 × 𝓨 ↦ (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
        ((n : ℝ)⁻¹ * ∑ k : Fin n, φ (z i) (z j) (z k) - ∫ w, φ (z i) (z j) w ∂F) ^ 2 := by
    ext z; refine congrArg ((n : ℝ)⁻¹ ^ 2 * ·) (Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [empDeltaXY_def, piBall_eq_integral]
    congr 1; congr 1; congr 1
    exact Finset.sum_congr rfl fun k _ ↦ deltaXY_eq_indicator _ _ i j k
  rw [heq]
  simpa using integral_sq_empKernelAvg_sub_integral_le_of_pi F hn hφ_meas hφ_bd

private lemma integral_sq_empCosBall_sub_le_of_pi
    (F : Measure (ℝ × ℝ)) [IsProbabilityMeasure F] {n : ℕ} (hn : 3 ≤ n)
    {g : ℝ × ℝ → ℝ} (hg_meas : Measurable g) (hg_bd : ∀ w, |g w| ≤ 1) :
    ∫ z : Fin n → ℝ × ℝ, (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
        ((n : ℝ)⁻¹ * ∑ k : Fin n,
            deltaXY (fun k ↦ (z k).1) (fun k ↦ (z k).2) i j k * g (z k) -
          ∫ w in prodMetricBall (z i) (z j), g w ∂F) ^ 2 ∂(Measure.pi fun _ : Fin n ↦ F) ≤
      2 / ((n - 2 : ℕ) : ℝ) + 32 / (n : ℝ) ^ 2 := by
  let φ : (ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ) → ℝ :=
    fun w₁ w₂ w ↦ (prodMetricBall w₁ w₂).indicator (fun _ ↦ (1 : ℝ)) w * g w
  have hφ_meas : Measurable fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) ↦ φ q.1.1 q.1.2 q.2 :=
    ((measurable_prodMetricBall_indicator (𝓧 := ℝ) (𝓨 := ℝ)).comp
      ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).mul
      (hg_meas.comp measurable_snd)
  have hφ_bd (u v w : ℝ × ℝ) : φ u v w ∈ Set.Icc (-1 : ℝ) 1 := by
    classical
    dsimp [φ]
    by_cases h : w ∈ prodMetricBall u v
    · simp only [h, Set.indicator_of_mem, one_mul]; exact abs_le.mp (hg_bd w)
    · simp [h]
  have heq : (fun z : Fin n → ℝ × ℝ ↦ (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
        ((n : ℝ)⁻¹ * ∑ k : Fin n,
            deltaXY (fun k ↦ (z k).1) (fun k ↦ (z k).2) i j k * g (z k) -
          ∫ w in prodMetricBall (z i) (z j), g w ∂F) ^ 2) =
      fun z : Fin n → ℝ × ℝ ↦ (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
        ((n : ℝ)⁻¹ * ∑ k : Fin n, φ (z i) (z j) (z k) - ∫ w, φ (z i) (z j) w ∂F) ^ 2 := by
    ext z; refine congrArg ((n : ℝ)⁻¹ ^ 2 * ·) (Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ ?_)
    have hint_eq : ∫ w in prodMetricBall (z i) (z j), g w ∂F =
        ∫ w, φ (z i) (z j) w ∂F := by
      rw [← integral_indicator (measurableSet_prodMetricBall _ _)]
      refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
      classical
      dsimp [φ]
      by_cases h : w ∈ prodMetricBall (z i) (z j) <;> simp [h]
    rw [hint_eq]
    congr 1; congr 1; congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by rw [deltaXY_eq_indicator]
  rw [heq]
  have hmain := integral_sq_empKernelAvg_sub_integral_le_of_pi F hn hφ_meas hφ_bd
  refine hmain.trans_eq (by ring)

/-- Leave-two-out $O(n^{-1})$ $L^2$ concentration rate for $C^{(1)}_{ij}$. -/
theorem integral_sq_empC1_sub_le_of_pi (F : Measure (ℝ × ℝ)) [IsProbabilityMeasure F]
    {n : ℕ} (hn : 3 ≤ n) :
    ∫ z : Fin n → ℝ × ℝ, (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
        (empC1 (fun k ↦ (z k).1) (fun k ↦ (z k).2) i j -
          ∫ w in prodMetricBall (z i) (z j), Real.cos (w.1 - w.2) ∂F) ^ 2
          ∂(Measure.pi fun _ : Fin n ↦ F) ≤
      2 / ((n - 2 : ℕ) : ℝ) + 32 / (n : ℝ) ^ 2 := by
  simpa only [empC1_def] using integral_sq_empCosBall_sub_le_of_pi F hn
    (g := fun w : ℝ × ℝ ↦ Real.cos (w.1 - w.2)) (by fun_prop) fun w ↦ Real.abs_cos_le_one _

/-- Leave-two-out $O(n^{-1})$ $L^2$ concentration rate for $C^{(2)}_{ij}$. -/
theorem integral_sq_empC2_sub_le_of_pi (F : Measure (ℝ × ℝ)) [IsProbabilityMeasure F]
    {n : ℕ} (hn : 3 ≤ n) :
    ∫ z : Fin n → ℝ × ℝ, (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
        (empC2 (fun k ↦ (z k).1) (fun k ↦ (z k).2) i j -
          ∫ w in prodMetricBall (z i) (z j), Real.cos w.1 ∂F) ^ 2
          ∂(Measure.pi fun _ : Fin n ↦ F) ≤
      2 / ((n - 2 : ℕ) : ℝ) + 32 / (n : ℝ) ^ 2 := by
  simpa only [empC2_def] using integral_sq_empCosBall_sub_le_of_pi F hn
    (g := fun w : ℝ × ℝ ↦ Real.cos w.1) (by fun_prop) fun w ↦ Real.abs_cos_le_one _

/-- Leave-two-out $O(n^{-1})$ $L^2$ concentration rate for $C^{(3)}_{ij}$. -/
theorem integral_sq_empC3_sub_le_of_pi (F : Measure (ℝ × ℝ)) [IsProbabilityMeasure F]
    {n : ℕ} (hn : 3 ≤ n) :
    ∫ z : Fin n → ℝ × ℝ, (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
        (empC3 (fun k ↦ (z k).1) (fun k ↦ (z k).2) i j -
          ∫ w in prodMetricBall (z i) (z j), Real.cos w.2 ∂F) ^ 2
          ∂(Measure.pi fun _ : Fin n ↦ F) ≤
      2 / ((n - 2 : ℕ) : ℝ) + 32 / (n : ℝ) ^ 2 := by
  simpa only [empC3_def] using integral_sq_empCosBall_sub_le_of_pi F hn
    (g := fun w : ℝ × ℝ ↦ Real.cos w.2) (by fun_prop) fun w ↦ Real.abs_cos_le_one _

private lemma measurable_closedMetricBall_ind {𝓩 : Type*} [PseudoMetricSpace 𝓩]
    [MeasurableSpace 𝓩] [BorelSpace 𝓩] [SecondCountableTopology 𝓩] :
    Measurable fun q : (𝓩 × 𝓩) × 𝓩 ↦
      (closedMetricBall q.1.1 q.1.2).indicator (fun _ ↦ (1 : ℝ)) q.2 := by
  let S : Set ((𝓩 × 𝓩) × 𝓩) := {q | dist q.2 q.1.1 ≤ dist q.1.2 q.1.1}
  have hS : MeasurableSet S := measurableSet_le
    (continuous_dist.comp (continuous_snd.prodMk (continuous_fst.comp continuous_fst))).measurable
    (continuous_dist.comp ((continuous_snd.comp continuous_fst).prodMk
      (continuous_fst.comp continuous_fst))).measurable
  have heq : (fun q : (𝓩 × 𝓩) × 𝓩 ↦
      (closedMetricBall q.1.1 q.1.2).indicator (fun _ ↦ (1 : ℝ)) q.2) =
      S.indicator (fun _ ↦ (1 : ℝ)) := by
    funext q; classical
    by_cases hq : q ∈ S
    · have hq' : q.2 ∈ closedMetricBall q.1.1 q.1.2 := by simpa [S, mem_closedMetricBall] using hq
      simp [hq, hq']
    · have hq' : q.2 ∉ closedMetricBall q.1.1 q.1.2 := by simpa [S, mem_closedMetricBall] using hq
      simp [hq, hq']
  rw [heq]; exact measurable_const.indicator hS

/-- Leave-two-out $O(n^{-1})$ $L^2$ concentration rate for $\Delta^X_{ij} - \pi^X_{ij}$. -/
theorem integral_sq_empDeltaX_sub_piBallX_le_of_pi
    {𝓧 𝓨 : Type*} [PseudoMetricSpace 𝓧] [MeasurableSpace 𝓧] [BorelSpace 𝓧]
    [SecondCountableTopology 𝓧] [MeasurableSpace 𝓨] (F : Measure (𝓧 × 𝓨))
    [IsProbabilityMeasure F] {n : ℕ} (hn : 3 ≤ n) :
    ∫ z : Fin n → 𝓧 × 𝓨, (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
        (empDeltaX (fun k ↦ (z k).1) i j - piBallX F (z i).1 (z j).1) ^ 2
          ∂(Measure.pi fun _ : Fin n ↦ F) ≤
      1 / (2 * ((n - 2 : ℕ) : ℝ)) + 8 / (n : ℝ) ^ 2 := by
  let φ : (𝓧 × 𝓨) → (𝓧 × 𝓨) → (𝓧 × 𝓨) → ℝ :=
    fun w₁ w₂ w ↦ (closedMetricBall w₁.1 w₂.1).indicator (fun _ ↦ (1 : ℝ)) w.1
  have hφ_meas : Measurable fun q : ((𝓧 × 𝓨) × (𝓧 × 𝓨)) × (𝓧 × 𝓨) ↦ φ q.1.1 q.1.2 q.2 :=
    (measurable_closedMetricBall_ind (𝓩 := 𝓧)).comp
      (((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
        (measurable_fst.comp (measurable_snd.comp measurable_fst))).prodMk
        (measurable_fst.comp measurable_snd))
  have hφ_bd (u v w : 𝓧 × 𝓨) : φ u v w ∈ Set.Icc (0 : ℝ) 1 := by
    classical
    dsimp [φ]
    by_cases h : w.1 ∈ closedMetricBall u.1 v.1 <;> simp [h]
  have heq : (fun z : Fin n → 𝓧 × 𝓨 ↦ (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
        (empDeltaX (fun k ↦ (z k).1) i j - piBallX F (z i).1 (z j).1) ^ 2) =
      fun z : Fin n → 𝓧 × 𝓨 ↦ (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
        ((n : ℝ)⁻¹ * ∑ k : Fin n, φ (z i) (z j) (z k) - ∫ w, φ (z i) (z j) w ∂F) ^ 2 := by
    ext z; refine congrArg ((n : ℝ)⁻¹ ^ 2 * ·) (Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ ?_)
    have hint_eq : ∫ w : 𝓧 × 𝓨, φ (z i) (z j) w ∂F = piBallX F (z i).1 (z j).1 := by
      have hm_ind : Measurable fun x : 𝓧 ↦
          (closedMetricBall (z i).1 (z j).1).indicator (fun _ ↦ (1 : ℝ)) x :=
        measurable_const.indicator (measurableSet_closedMetricBall _ _)
      have hmap := integral_map measurable_fst.aemeasurable hm_ind.aestronglyMeasurable (μ := F)
      rw [← Measure.fst] at hmap
      rw [piBallX_def, ← integral_indicator_one (measurableSet_closedMetricBall _ _)]
      refine hmap.symm.trans ?_
      simp [Pi.one_def]
    rw [empDeltaX_def, hint_eq]; rfl
  rw [heq]
  simpa using integral_sq_empKernelAvg_sub_integral_le_of_pi F hn hφ_meas hφ_bd

/-- Leave-two-out $O(n^{-1})$ $L^2$ concentration rate for $\Delta^Y_{ij} - \pi^Y_{ij}$. -/
theorem integral_sq_empDeltaY_sub_piBallY_le_of_pi
    {𝓧 𝓨 : Type*} [MeasurableSpace 𝓧] [PseudoMetricSpace 𝓨] [MeasurableSpace 𝓨]
    [BorelSpace 𝓨] [SecondCountableTopology 𝓨] (F : Measure (𝓧 × 𝓨))
    [IsProbabilityMeasure F] {n : ℕ} (hn : 3 ≤ n) :
    ∫ z : Fin n → 𝓧 × 𝓨, (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
        (empDeltaY (fun k ↦ (z k).2) i j - piBallY F (z i).2 (z j).2) ^ 2
          ∂(Measure.pi fun _ : Fin n ↦ F) ≤
      1 / (2 * ((n - 2 : ℕ) : ℝ)) + 8 / (n : ℝ) ^ 2 := by
  let φ : (𝓧 × 𝓨) → (𝓧 × 𝓨) → (𝓧 × 𝓨) → ℝ :=
    fun w₁ w₂ w ↦ (closedMetricBall w₁.2 w₂.2).indicator (fun _ ↦ (1 : ℝ)) w.2
  have hφ_meas : Measurable fun q : ((𝓧 × 𝓨) × (𝓧 × 𝓨)) × (𝓧 × 𝓨) ↦ φ q.1.1 q.1.2 q.2 :=
    (measurable_closedMetricBall_ind (𝓩 := 𝓨)).comp
      (((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk
        (measurable_snd.comp (measurable_snd.comp measurable_fst))).prodMk
        (measurable_snd.comp measurable_snd))
  have hφ_bd (u v w : 𝓧 × 𝓨) : φ u v w ∈ Set.Icc (0 : ℝ) 1 := by
    classical
    dsimp [φ]
    by_cases h : w.2 ∈ closedMetricBall u.2 v.2 <;> simp [h]
  have heq : (fun z : Fin n → 𝓧 × 𝓨 ↦ (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
        (empDeltaY (fun k ↦ (z k).2) i j - piBallY F (z i).2 (z j).2) ^ 2) =
      fun z : Fin n → 𝓧 × 𝓨 ↦ (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
        ((n : ℝ)⁻¹ * ∑ k : Fin n, φ (z i) (z j) (z k) - ∫ w, φ (z i) (z j) w ∂F) ^ 2 := by
    ext z; refine congrArg ((n : ℝ)⁻¹ ^ 2 * ·) (Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ ?_)
    have hint_eq : ∫ w : 𝓧 × 𝓨, φ (z i) (z j) w ∂F = piBallY F (z i).2 (z j).2 := by
      have hm_ind : Measurable fun y : 𝓨 ↦
          (closedMetricBall (z i).2 (z j).2).indicator (fun _ ↦ (1 : ℝ)) y :=
        measurable_const.indicator (measurableSet_closedMetricBall _ _)
      have hmap := integral_map measurable_snd.aemeasurable hm_ind.aestronglyMeasurable (μ := F)
      rw [← Measure.snd] at hmap
      rw [piBallY_def, ← integral_indicator_one (measurableSet_closedMetricBall _ _)]
      refine hmap.symm.trans ?_
      simp [Pi.one_def]
    rw [empDeltaY_def, hint_eq]; rfl
  rw [heq]
  simpa using integral_sq_empKernelAvg_sub_integral_le_of_pi F hn hφ_meas hφ_bd

end LeaveTwoOutL2

/-! ### 2. Inverse Continuity -/

section InverseContinuity

private lemma abs_inv_pow_sub_inv_pow_le_of_le (a : ℕ) {t x y : ℝ} (ht : 0 < t)
    (hx : t ≤ x) (hy : t ≤ y) :
    |(x ^ a)⁻¹ - (y ^ a)⁻¹| ≤ (a : ℝ) * t⁻¹ ^ (a + 1) * |x - y| := by
  induction a with
  | zero => simp
  | succ k ih =>
    have hx_pos : 0 < x := lt_of_lt_of_le ht hx
    have hy_pos : 0 < y := lt_of_lt_of_le ht hy
    have hx_inv_le : |x⁻¹| ≤ t⁻¹ := by
      rw [abs_of_pos (inv_pos.mpr hx_pos)]
      exact inv_anti₀ ht hx
    have hy_pow_inv_le : |(y ^ k)⁻¹| ≤ t⁻¹ ^ k := by
      rw [abs_of_pos (inv_pos.mpr (pow_pos hy_pos k)), ← inv_pow]
      exact pow_le_pow_left₀ (inv_nonneg.mpr hy_pos.le) (inv_anti₀ ht hy) k
    have hxy_inv_sub : |x⁻¹ - y⁻¹| ≤ t⁻¹ ^ 2 * |x - y| := by
      rw [inv_sub_inv hx_pos.ne' hy_pos.ne', abs_div, abs_mul, abs_sub_comm y x]
      have hden : t ^ 2 ≤ |x| * |y| := by
        rw [abs_of_pos hx_pos, abs_of_pos hy_pos, sq]
        exact mul_le_mul hx hy ht.le hx_pos.le
      rw [div_eq_mul_inv, mul_comm |x - y| _]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      exact (inv_anti₀ (sq_pos_of_pos ht) hden).trans_eq (inv_pow t 2).symm
    have hsplit : (x ^ (k + 1))⁻¹ - (y ^ (k + 1))⁻¹ =
        x⁻¹ * ((x ^ k)⁻¹ - (y ^ k)⁻¹) + (x⁻¹ - y⁻¹) * (y ^ k)⁻¹ := by
      simp only [pow_succ', mul_inv]
      ring
    rw [hsplit]
    calc |x⁻¹ * ((x ^ k)⁻¹ - (y ^ k)⁻¹) + (x⁻¹ - y⁻¹) * (y ^ k)⁻¹|
        ≤ |x⁻¹ * ((x ^ k)⁻¹ - (y ^ k)⁻¹)| + |(x⁻¹ - y⁻¹) * (y ^ k)⁻¹| := abs_add_le _ _
      _ = |x⁻¹| * |(x ^ k)⁻¹ - (y ^ k)⁻¹| + |x⁻¹ - y⁻¹| * |(y ^ k)⁻¹| := by
          rw [abs_mul, abs_mul]
      _ ≤ t⁻¹ * ((k : ℝ) * t⁻¹ ^ (k + 1) * |x - y|) + (t⁻¹ ^ 2 * |x - y|) * t⁻¹ ^ k :=
          add_le_add
            (mul_le_mul hx_inv_le ih (abs_nonneg _) (inv_nonneg.mpr ht.le))
            (mul_le_mul hxy_inv_sub hy_pow_inv_le (abs_nonneg _) (by positivity))
      _ = ((k + 1 : ℕ) : ℝ) * t⁻¹ ^ (k + 1 + 1) * |x - y| := by
          push_cast; ring

/-- Uniform local Lipschitz bound for $x \mapsto x^{-a}$ on $[\eta / 2, \infty)$: for every
$a \in \mathbb{N}$, $\eta > 0$, and $x \ge \eta / 2$,
$|(x^a)^{-1} - (\eta^a)^{-1}| \le a (\eta / 2)^{-(a + 1)} |x - \eta|$. -/
theorem abs_inv_pow_sub_le_of_ge (a : ℕ) {x η : ℝ} (hη : 0 < η) (hx : η / 2 ≤ x) :
    |(x ^ a)⁻¹ - (η ^ a)⁻¹| ≤ (a : ℝ) * (η / 2)⁻¹ ^ (a + 1) * |x - η| :=
  abs_inv_pow_sub_inv_pow_le_of_le a (half_pos hη) hx (by linarith)

/-- Exact `\label{lem:inverse_continuity}` Part 1: for `η > 0`, `a : ℕ`, and `|x - η| < η / 2`,
$|(x^a)^{-1} - (\eta^a)^{-1}| \le a (\eta / 2)^{-(a + 1)} |x - \eta|$. -/
theorem abs_inv_pow_sub_le_of_abs_sub_lt (a : ℕ) {x η : ℝ} (hη : 0 < η)
    (hdist : |x - η| < η / 2) :
    |(x ^ a)⁻¹ - (η ^ a)⁻¹| ≤ (a : ℝ) * (η / 2)⁻¹ ^ (a + 1) * |x - η| :=
  abs_inv_pow_sub_le_of_ge a hη (by linarith [(abs_lt.mp hdist).1])

/-- Specialization of `\label{lem:inverse_continuity}` to $a = 1$. -/
theorem abs_inv_sub_inv_le_of_abs_sub_lt {x η : ℝ} (hη : 0 < η) (hdist : |x - η| < η / 2) :
    |x⁻¹ - η⁻¹| ≤ (η / 2)⁻¹ ^ 2 * |x - η| := by
  simpa using abs_inv_pow_sub_le_of_abs_sub_lt 1 hη hdist

/-- Specialization of `\label{lem:inverse_continuity}` to $a = 2$. -/
theorem abs_inv_sq_sub_inv_sq_le_of_abs_sub_lt {x η : ℝ} (hη : 0 < η) (hdist : |x - η| < η / 2) :
    |(x ^ 2)⁻¹ - (η ^ 2)⁻¹| ≤ 2 * (η / 2)⁻¹ ^ 3 * |x - η| := by
  simpa using abs_inv_pow_sub_le_of_abs_sub_lt 2 hη hdist

/-- Exact `\label{lem:inverse_continuity}` Part 2: for `β ∈ Set.Ioo 0 1`, `η > 0`, and `a : ℕ`,
there is `δ > 0` (`δ ≤ η / 2`) such that `|x - η| < δ` implies
$|(x^a)^{-1} - (\eta^a)^{-1}| \le |x - \eta|^\beta$. -/
theorem abs_inv_pow_sub_le_rpow_of_abs_sub_lt (a : ℕ) {η β : ℝ} (hη : 0 < η)
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ δ > 0, δ ≤ η / 2 ∧ ∀ x, |x - η| < δ → |(x ^ a)⁻¹ - (η ^ a)⁻¹| ≤ |x - η| ^ β := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · refine ⟨η / 2, half_pos hη, le_rfl, fun x _ ↦ ?_⟩
    simpa using Real.rpow_nonneg (abs_nonneg (x - η)) β
  · let C : ℝ := (a : ℝ) * (η / 2)⁻¹ ^ (a + 1)
    have hC : 0 < C := mul_pos (Nat.cast_pos.mpr ha) (pow_pos (inv_pos.mpr (half_pos hη)) _)
    have h1β : 0 < 1 - β := sub_pos.mpr hβ.2
    let δ₀ : ℝ := C⁻¹ ^ (1 - β)⁻¹
    have hδ₀ : 0 < δ₀ := Real.rpow_pos_of_pos (inv_pos.mpr hC) _
    refine ⟨min (η / 2) δ₀, lt_min (half_pos hη) hδ₀, min_le_left _ _, fun x hx ↦ ?_⟩
    have hx1 : |x - η| < η / 2 := hx.trans_le (min_le_left _ _)
    have hx2 : |x - η| < δ₀ := hx.trans_le (min_le_right _ _)
    have hlin := abs_inv_pow_sub_le_of_abs_sub_lt a hη hx1
    by_cases hxeq : x = η
    · subst hxeq
      simpa using Real.rpow_nonneg (le_refl (0 : ℝ)) β
    · have hpos : 0 < |x - η| := abs_pos.mpr (sub_ne_zero.mpr hxeq)
      have hrpow_le : |x - η| ^ (1 - β) ≤ δ₀ ^ (1 - β) :=
        Real.rpow_le_rpow hpos.le hx2.le h1β.le
      have hδpow : δ₀ ^ (1 - β) = C⁻¹ := by
        dsimp [δ₀]
        rw [← Real.rpow_mul (inv_pos.mpr hC).le, inv_mul_cancel₀ h1β.ne', Real.rpow_one]
      have hCmul : C * |x - η| ^ (1 - β) ≤ 1 := by
        rw [hδpow] at hrpow_le
        exact (mul_le_mul_of_nonneg_left hrpow_le hC.le).trans_eq (mul_inv_cancel₀ hC.ne')
      have hsplit : |x - η| = |x - η| ^ (1 - β) * |x - η| ^ β := by
        rw [← Real.rpow_add hpos, sub_add_cancel, Real.rpow_one]
      refine hlin.trans ?_
      change C * |x - η| ≤ |x - η| ^ β
      conv_lhs => rw [hsplit, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_right hCmul (Real.rpow_nonneg hpos.le β)).trans_eq (one_mul _)

/-- Deterministic Lipschitz stability for trimmed denominators $x \mapsto (x \vee t)^{-m}$
with trimming level `0 < t`. -/
theorem abs_inv_pow_max_sub_le (m : ℕ) {t : ℝ} (ht : 0 < t) (u v : ℝ) :
    |((max u t) ^ m)⁻¹ - ((max v t) ^ m)⁻¹| ≤
      (m : ℝ) * t⁻¹ ^ (m + 1) * |u - v| := by
  have h1 := abs_inv_pow_sub_inv_pow_le_of_le m ht (le_max_right u t) (le_max_right v t)
  have hmax : |max u t - max v t| ≤ |u - v| := by
    have hlo : max u t ≤ max v t + |u - v| :=
      max_le (by linarith [le_max_left v t, le_abs_self (u - v)])
        (by linarith [le_max_right v t, abs_nonneg (u - v)])
    have hhi : max v t ≤ max u t + |u - v| :=
      max_le (by linarith [le_max_left u t, neg_le_abs (u - v)])
        (by linarith [le_max_right u t, abs_nonneg (u - v)])
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  exact h1.trans (mul_le_mul_of_nonneg_left hmax (by positivity))

end InverseContinuity

/-! ### 3. Product-Ball Indicator Class and Uniform Lower Bound -/

section ProductBallGlivenkoCantelli

/-- The class of indicator functions of closed product metric balls
$B_X(x_1, x_2) \times B_Y(y_1, y_2)$ on $\mathcal{X} \times \mathcal{Y}$. -/
def productBallIndicatorClass (𝓧 𝓨 : Type*) [PseudoMetricSpace 𝓧]
    [PseudoMetricSpace 𝓨] : Set (𝓧 × 𝓨 → ℝ) :=
  {f | ∃ w₁ w₂ : 𝓧 × 𝓨, f = (prodMetricBall w₁ w₂).indicator (fun _ ↦ (1 : ℝ))}

lemma productBallIndicatorClass_def (𝓧 𝓨 : Type*) [PseudoMetricSpace 𝓧]
    [PseudoMetricSpace 𝓨] :
    productBallIndicatorClass 𝓧 𝓨 =
      {f | ∃ w₁ w₂ : 𝓧 × 𝓨, f = (prodMetricBall w₁ w₂).indicator (fun _ ↦ (1 : ℝ))} := rfl

@[simp, grind =]
theorem mem_productBallIndicatorClass_iff {𝓧 𝓨 : Type*} [PseudoMetricSpace 𝓧]
    [PseudoMetricSpace 𝓨] {f : 𝓧 × 𝓨 → ℝ} :
    f ∈ productBallIndicatorClass 𝓧 𝓨 ↔
      ∃ w₁ w₂ : 𝓧 × 𝓨, f = (prodMetricBall w₁ w₂).indicator (fun _ ↦ (1 : ℝ)) := Iff.rfl

theorem prodMetricBall_indicator_mem_productBallIndicatorClass
    {𝓧 𝓨 : Type*} [PseudoMetricSpace 𝓧] [PseudoMetricSpace 𝓨] (w₁ w₂ : 𝓧 × 𝓨) :
    (prodMetricBall w₁ w₂).indicator (fun _ ↦ (1 : ℝ)) ∈ productBallIndicatorClass 𝓧 𝓨 :=
  ⟨w₁, w₂, rfl⟩

theorem measurable_of_mem_productBallIndicatorClass {𝓧 𝓨 : Type*} [PseudoMetricSpace 𝓧]
    [MeasurableSpace 𝓧] [OpensMeasurableSpace 𝓧] [PseudoMetricSpace 𝓨] [MeasurableSpace 𝓨]
    [OpensMeasurableSpace 𝓨] {f : 𝓧 × 𝓨 → ℝ} (hf : f ∈ productBallIndicatorClass 𝓧 𝓨) :
    Measurable f := by
  rcases hf with ⟨w₁, w₂, rfl⟩
  exact measurable_one.indicator (measurableSet_prodMetricBall w₁ w₂)

/-- Deterministic uniform domination of $|\Delta^{XY}_{ij} - \pi_{ij}|$ by the empirical
supremum discrepancy over `productBallIndicatorClass 𝓧 𝓨`. -/
theorem abs_empDeltaXY_sub_piBall_le_empiricalSupDiscrepancy
    {𝓧 𝓨 : Type*} [PseudoMetricSpace 𝓧] [MeasurableSpace 𝓧] [OpensMeasurableSpace 𝓧]
    [PseudoMetricSpace 𝓨] [MeasurableSpace 𝓨] [OpensMeasurableSpace 𝓨]
    (F : Measure (𝓧 × 𝓨)) [IsProbabilityMeasure F]
    {n : ℕ} (z : Fin n → 𝓧 × 𝓨) (i j : Fin n) :
    |empDeltaXY (fun k ↦ (z k).1) (fun k ↦ (z k).2) i j - piBall F (z i) (z j)| ≤
      empiricalSupDiscrepancy F (productBallIndicatorClass 𝓧 𝓨) z := by
  have hne : Nonempty (Fin n) := ⟨i⟩
  let f : 𝓧 × 𝓨 → ℝ := (prodMetricBall (z i) (z j)).indicator (fun _ ↦ (1 : ℝ))
  have hf_mem : f ∈ productBallIndicatorClass 𝓧 𝓨 :=
    prodMetricBall_indicator_mem_productBallIndicatorClass (z i) (z j)
  have hbdd : BddAbove ((fun g : 𝓧 × 𝓨 → ℝ ↦
      |empiricalExpectation z g - ∫ w, g w ∂F|) '' productBallIndicatorClass 𝓧 𝓨) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨g, ⟨w₁, w₂, rfl⟩, rfl⟩
    have hg_bd : ∀ w : 𝓧 × 𝓨,
        (prodMetricBall w₁ w₂).indicator (fun _ ↦ (1 : ℝ)) w ∈ Set.Icc (0 : ℝ) 1 := by
      classical
      intro w
      by_cases hw : w ∈ prodMetricBall w₁ w₂ <;> simp [hw]
    have hg_meas : Measurable ((prodMetricBall w₁ w₂).indicator (fun _ ↦ (1 : ℝ))) :=
      measurable_one.indicator (measurableSet_prodMetricBall w₁ w₂)
    have hg_int : Integrable ((prodMetricBall w₁ w₂).indicator (fun _ ↦ (1 : ℝ))) F :=
      Integrable.of_bound hg_meas.aestronglyMeasurable 1
        (ae_of_all _ fun w ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hg_bd w).1]; exact (hg_bd w).2)
    have h1 : 0 ≤ empiricalExpectation z ((prodMetricBall w₁ w₂).indicator (fun _ ↦ (1 : ℝ))) := by
      simpa using empiricalExpectation_mono (x := z) (f := 0)
        (g := (prodMetricBall w₁ w₂).indicator (fun _ ↦ (1 : ℝ))) fun k ↦ (hg_bd (z k)).1
    have h2 : empiricalExpectation z ((prodMetricBall w₁ w₂).indicator (fun _ ↦ (1 : ℝ))) ≤ 1 := by
      simpa using empiricalExpectation_mono (x := z)
        (f := (prodMetricBall w₁ w₂).indicator (fun _ ↦ (1 : ℝ))) (g := fun _ ↦ (1 : ℝ))
        fun k ↦ (hg_bd (z k)).2
    have h3 : 0 ≤ ∫ w, (prodMetricBall w₁ w₂).indicator (fun _ ↦ (1 : ℝ)) w ∂F :=
      integral_nonneg fun w ↦ (hg_bd w).1
    have h4 : ∫ w, (prodMetricBall w₁ w₂).indicator (fun _ ↦ (1 : ℝ)) w ∂F ≤ 1 := by
      simpa [integral_const, probReal_univ] using
        integral_mono hg_int (integrable_const (1 : ℝ)) fun w ↦ (hg_bd w).2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hemp : empiricalExpectation z f =
      empDeltaXY (fun k ↦ (z k).1) (fun k ↦ (z k).2) i j := by
    dsimp only [f]
    rw [empiricalExpectation_def, Fintype.card_fin, empDeltaXY_def]
    exact congrArg ((n : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun k _ ↦
      (deltaXY_eq_indicator (fun k ↦ (z k).1) (fun k ↦ (z k).2) i j k).symm)
  have hpop : ∫ w, f w ∂F = piBall F (z i) (z j) := (piBall_eq_integral F (z i) (z j)).symm
  rw [← hemp, ← hpop]
  exact abs_sub_le_empiricalSupDiscrepancy hbdd hf_mem

/-- Every finitely supported probability measure satisfies `IsGlivenkoCantelli` for
`productBallIndicatorClass 𝓧 𝓨`. -/
theorem isGlivenkoCantelli_productBallIndicatorClass_of_finite_support
    {𝓧 𝓨 : Type*} [PseudoMetricSpace 𝓧] [MeasurableSpace 𝓧] [OpensMeasurableSpace 𝓧]
    [PseudoMetricSpace 𝓨] [MeasurableSpace 𝓨] [OpensMeasurableSpace 𝓨]
    (F : Measure (𝓧 × 𝓨)) [IsProbabilityMeasure F] [MeasurableSingletonClass (𝓧 × 𝓨)]
    {S : Finset (𝓧 × 𝓨)} (hS : F (S : Set (𝓧 × 𝓨))ᶜ = 0) :
    IsGlivenkoCantelli F (productBallIndicatorClass 𝓧 𝓨) := by
  classical
  refine isGlivenkoCantelli_of_bracketingNumber_lt_top F
    (fun _ hf ↦ (measurable_of_mem_productBallIndicatorClass hf).aemeasurable)
    fun ε hε ↦ ?_
  let mkL : Finset (𝓧 × 𝓨) → (𝓧 × 𝓨 → ℝ) :=
    fun T ↦ (T : Set (𝓧 × 𝓨)).indicator (fun _ ↦ (1 : ℝ))
  let mkU : Finset (𝓧 × 𝓨) → (𝓧 × 𝓨 → ℝ) :=
    fun T ↦ ((T : Set (𝓧 × 𝓨)) ∪ (S : Set (𝓧 × 𝓨))ᶜ).indicator (fun _ ↦ (1 : ℝ))
  let B : Finset ((𝓧 × 𝓨 → ℝ) × (𝓧 × 𝓨 → ℝ)) := S.powerset.image fun T ↦ (mkL T, mkU T)
  have hae_S : ∀ᵐ w ∂F, w ∈ (S : Set (𝓧 × 𝓨)) := ae_iff.mpr hS
  have hcov : IsBracketingCover F ε (productBallIndicatorClass 𝓧 𝓨) B := by
    refine ⟨fun p hp ↦ ?_, fun f hf ↦ ?_⟩
    · obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hp
      have hmL : Measurable (mkL T) := measurable_const.indicator T.measurableSet
      have hmU : Measurable (mkU T) :=
        measurable_const.indicator (T.measurableSet.union S.measurableSet.compl)
      have hIntL : Integrable (mkL T) F :=
        Integrable.of_bound hmL.aestronglyMeasurable 1 (ae_of_all _ fun w ↦ by
          dsimp [mkL]; by_cases hw : w ∈ T <;> simp [hw])
      have hIntU : Integrable (mkU T) F :=
        Integrable.of_bound hmU.aestronglyMeasurable 1 (ae_of_all _ fun w ↦ by
          dsimp [mkU]; by_cases hw : w ∈ T ∨ w ∉ S <;> simp [hw])
      have hle : ∀ w, mkL T w ≤ mkU T w := fun w ↦
        Set.indicator_le_indicator_of_subset Set.subset_union_left (fun _ ↦ zero_le_one) w
      have hgap : ∫ w, (mkU T w - mkL T w) ∂F ≤ ε := by
        have hzero : (fun w ↦ mkU T w - mkL T w) =ᵐ[F] fun _ ↦ (0 : ℝ) := by
          filter_upwards [hae_S] with w hw
          have hwS : w ∈ S := hw
          dsimp [mkU, mkL]
          by_cases hwT : w ∈ T <;> simp [hwS, hwT]
        rw [integral_congr_ae hzero, integral_zero]
        exact hε.le
      exact ⟨hIntL, hIntU, hle, hgap⟩
    · rcases hf with ⟨w₁, w₂, rfl⟩
      let T : Finset (𝓧 × 𝓨) := S.filter fun w ↦ w ∈ prodMetricBall w₁ w₂
      refine ⟨(mkL T, mkU T), Finset.mem_image.mpr ⟨T, Finset.mem_powerset.mpr
        (Finset.filter_subset _ _), rfl⟩, fun w ↦ ?_⟩
      by_cases hwS : w ∈ S
      · by_cases hwB : w ∈ prodMetricBall w₁ w₂
        · have hwT : w ∈ T := Finset.mem_filter.mpr ⟨hwS, hwB⟩
          simp [mkL, mkU, hwT, hwB]
        · have hwT : w ∉ T := fun h ↦ hwB (Finset.mem_filter.mp h).2
          simp [mkL, mkU, hwT, hwS, hwB]
      · have hwT : w ∉ T := fun h ↦ hwS (Finset.mem_filter.mp h).1
        by_cases hwB : w ∈ prodMetricBall w₁ w₂ <;> simp [mkL, mkU, hwT, hwS, hwB]
  exact (bracketingNumber_le_card hcov).trans_lt (ENat.natCast_lt_top B.card)

/-- Upper semicontinuity of `piBall` implies that an `F.prod F`-a.e. positive lower bound `π₀`
on `piBall` propagates to *every* pair `(w₁, w₂) ∈ F.support × F.support` (including the
diagonal). -/
theorem support_piBall_ge_of_ae_prod
    {𝓧 𝓨 : Type*} [PseudoMetricSpace 𝓧] [MeasurableSpace 𝓧] [BorelSpace 𝓧]
    [SecondCountableTopology 𝓧] [PseudoMetricSpace 𝓨] [MeasurableSpace 𝓨] [BorelSpace 𝓨]
    [SecondCountableTopology 𝓨] (F : Measure (𝓧 × 𝓨)) [IsProbabilityMeasure F]
    {π₀ : ℝ} (hae : ∀ᵐ p ∂(F.prod F), π₀ ≤ piBall F p.1 p.2) :
    ∀ w₁ ∈ F.support, ∀ w₂ ∈ F.support, π₀ ≤ piBall F w₁ w₂ := by
  intro w₁ hw₁ w₂ hw₂
  by_contra! hlt
  let B : ℕ → Set (𝓧 × 𝓨) := fun k ↦
    {w | dist w.1 w₁.1 ≤ dist w₂.1 w₁.1 + 1 / ((k : ℝ) + 1) ∧
      dist w.2 w₁.2 ≤ dist w₂.2 w₁.2 + 1 / ((k : ℝ) + 1)}
  have hB_meas (k : ℕ) : MeasurableSet (B k) :=
    (measurableSet_le (continuous_fst.dist continuous_const).measurable measurable_const).inter
      (measurableSet_le (continuous_snd.dist continuous_const).measurable measurable_const)
  have hB_anti : Antitone B := fun m n hmn w hw ↦ by
    have hinv : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by gcongr)
    exact ⟨hw.1.trans (add_le_add_right hinv _), hw.2.trans (add_le_add_right hinv _)⟩
  have hB_inter : ⋂ k : ℕ, B k = prodMetricBall w₁ w₂ := by
    have htend0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have htend1 : Tendsto (fun k : ℕ ↦ dist w₂.1 w₁.1 + 1 / ((k : ℝ) + 1)) atTop
        (𝓝 (dist w₂.1 w₁.1)) := by
      simpa only [add_zero] using tendsto_const_nhds.add htend0
    have htend2 : Tendsto (fun k : ℕ ↦ dist w₂.2 w₁.2 + 1 / ((k : ℝ) + 1)) atTop
        (𝓝 (dist w₂.2 w₁.2)) := by
      simpa only [add_zero] using tendsto_const_nhds.add htend0
    ext w
    simp only [Set.mem_iInter, mem_prodMetricBall, mem_closedMetricBall]
    constructor
    · intro hw
      exact ⟨le_of_tendsto_of_tendsto' tendsto_const_nhds htend1 fun k ↦ (hw k).1,
        le_of_tendsto_of_tendsto' tendsto_const_nhds htend2 fun k ↦ (hw k).2⟩
    · intro hw k
      have hpos : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by positivity
      exact ⟨by linarith [hw.1], by linarith [hw.2]⟩
  have htend_enn : Tendsto (fun k : ℕ ↦ F (B k)) atTop (𝓝 (F (prodMetricBall w₁ w₂))) := by
    rw [← hB_inter]
    exact tendsto_measure_iInter_atTop (fun k ↦ (hB_meas k).nullMeasurableSet) hB_anti
      ⟨0, measure_ne_top F _⟩
  have htend_real : Tendsto (fun k : ℕ ↦ F.real (B k)) atTop (𝓝 (piBall F w₁ w₂)) := by
    rw [piBall_def, measureReal_def]
    exact (ENNReal.continuousAt_toReal (measure_ne_top F _)).tendsto.comp htend_enn
  obtain ⟨k, hk⟩ := (htend_real.eventually (Iio_mem_nhds hlt)).exists
  let ε : ℝ := 1 / (3 * ((k : ℝ) + 1))
  have hε : 0 < ε := by positivity
  let U₁ : Set (𝓧 × 𝓨) := Metric.ball w₁.1 ε ×ˢ Metric.ball w₁.2 ε
  let U₂ : Set (𝓧 × 𝓨) := Metric.ball w₂.1 ε ×ˢ Metric.ball w₂.2 ε
  have hU₁_open : IsOpen U₁ := Metric.isOpen_ball.prod Metric.isOpen_ball
  have hU₂_open : IsOpen U₂ := Metric.isOpen_ball.prod Metric.isOpen_ball
  have hU₁_pos : 0 < F U₁ :=
    (Measure.mem_support_iff_forall w₁).mp hw₁ U₁
      (hU₁_open.mem_nhds ⟨Metric.mem_ball_self hε, Metric.mem_ball_self hε⟩)
  have hU₂_pos : 0 < F U₂ :=
    (Measure.mem_support_iff_forall w₂).mp hw₂ U₂
      (hU₂_open.mem_nhds ⟨Metric.mem_ball_self hε, Metric.mem_ball_self hε⟩)
  have hprod_pos : 0 < (F.prod F) (U₁ ×ˢ U₂) := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_pos hU₁_pos.ne' hU₂_pos.ne'
  have hbad_sub : U₁ ×ˢ U₂ ⊆ {p : (𝓧 × 𝓨) × (𝓧 × 𝓨) | ¬ π₀ ≤ piBall F p.1 p.2} := by
    rintro ⟨u₁, u₂⟩ ⟨hu₁, hu₂⟩
    simp only [Set.mem_ofPred_eq, not_le]
    have hball_sub : prodMetricBall u₁ u₂ ⊆ B k := by
      intro w hw
      rw [mem_prodMetricBall, mem_closedMetricBall, mem_closedMetricBall] at hw
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have h3ε : 3 * ε = 1 / ((k : ℝ) + 1) := by dsimp [ε]; field_simp [hk1]
      have h1 : dist w.1 w₁.1 ≤ dist w₂.1 w₁.1 + 1 / ((k : ℝ) + 1) := by
        have d1 : dist u₁.1 w₁.1 < ε := Metric.mem_ball.mp hu₁.1
        have d2 : dist u₂.1 w₂.1 < ε := Metric.mem_ball.mp hu₂.1
        have d3 : dist u₂.1 u₁.1 ≤ dist u₂.1 w₂.1 + dist w₂.1 w₁.1 + dist w₁.1 u₁.1 :=
          (dist_triangle4 u₂.1 w₂.1 w₁.1 u₁.1)
        have d4 : dist w.1 w₁.1 ≤ dist w.1 u₁.1 + dist u₁.1 w₁.1 := dist_triangle _ _ _
        rw [dist_comm w₁.1 u₁.1] at d3
        linarith [hw.1]
      have h2 : dist w.2 w₁.2 ≤ dist w₂.2 w₁.2 + 1 / ((k : ℝ) + 1) := by
        have d1 : dist u₁.2 w₁.2 < ε := Metric.mem_ball.mp hu₁.2
        have d2 : dist u₂.2 w₂.2 < ε := Metric.mem_ball.mp hu₂.2
        have d3 : dist u₂.2 u₁.2 ≤ dist u₂.2 w₂.2 + dist w₂.2 w₁.2 + dist w₁.2 u₁.2 :=
          (dist_triangle4 u₂.2 w₂.2 w₁.2 u₁.2)
        have d4 : dist w.2 w₁.2 ≤ dist w.2 u₁.2 + dist u₁.2 w₁.2 := dist_triangle _ _ _
        rw [dist_comm w₁.2 u₁.2] at d3
        linarith [hw.2]
      exact ⟨h1, h2⟩
    have hpi_le : piBall F u₁ u₂ ≤ F.real (B k) :=
      measureReal_mono hball_sub
    exact hpi_le.trans_lt hk
  have hzero : (F.prod F) {p : (𝓧 × 𝓨) × (𝓧 × 𝓨) | ¬ π₀ ≤ piBall F p.1 p.2} = 0 :=
    ae_iff.mp hae
  exact hprod_pos.ne' (measure_mono_null hbad_sub hzero)

/-- Propagation of an `F.prod F`-a.e. lower bound `π₀ ≤ piBall F p.1 p.2` to all pairs `(i, j)`
(including `i = j`) of an identically distributed finite sample `W : Fin n → Ω → 𝓧 × 𝓨`. -/
theorem ae_piBall_diag_ge_of_ae_prod
    {Ω 𝓧 𝓨 : Type*} [MeasurableSpace Ω] [PseudoMetricSpace 𝓧] [MeasurableSpace 𝓧]
    [BorelSpace 𝓧] [SecondCountableTopology 𝓧] [PseudoMetricSpace 𝓨] [MeasurableSpace 𝓨]
    [BorelSpace 𝓨] [SecondCountableTopology 𝓨] {P : Measure Ω} {F : Measure (𝓧 × 𝓨)}
    [IsProbabilityMeasure F] {n : ℕ} {W : Fin n → Ω → 𝓧 × 𝓨}
    (hW_law : ∀ k, HasLaw (W k) F P) {π₀ : ℝ}
    (hae : ∀ᵐ p ∂(F.prod F), π₀ ≤ piBall F p.1 p.2) :
    ∀ᵐ ω ∂P, ∀ i j : Fin n, π₀ ≤ piBall F (W i ω) (W j ω) := by
  have hsupp_all := support_piBall_ge_of_ae_prod F hae
  have hae_supp : ∀ k : Fin n, ∀ᵐ ω ∂P, W k ω ∈ F.support := fun k ↦ by
    have hnull : F F.supportᶜ = 0 := Measure.measure_compl_support
    have hpre : P (W k ⁻¹' F.supportᶜ) = 0 := by
      have hopen : MeasurableSet F.supportᶜ := Measure.isOpen_compl_support.measurableSet
      rw [← Measure.map_apply_of_aemeasurable (hW_law k).aemeasurable hopen, (hW_law k).map_eq]
      exact hnull
    exact ae_iff.mpr hpre
  filter_upwards [ae_all_iff.mpr hae_supp] with ω hω i j
  exact hsupp_all (W i ω) (hω i) (W j ω) (hω j)

private lemma map_infinitePi_prefix_eq_pi {α : Type*} [MeasurableSpace α] (F : Measure α)
    [IsProbabilityMeasure F] (m : ℕ) :
    (Measure.infinitePi (fun _ : ℕ ↦ F)).map (fun ω (k : Fin m) ↦ ω k) =
      Measure.pi (fun _ : Fin m ↦ F) := by
  have hind : iIndepFun (fun (k : Fin m) (ω : ℕ → α) ↦ ω k)
      (Measure.infinitePi (fun _ : ℕ ↦ F)) :=
    (iIndepFun_infinitePi (P := fun _ : ℕ ↦ F) (X := fun _ a ↦ a)
      fun _ ↦ measurable_id).precomp Fin.val_injective
  rw [hind.map_fun_eq_pi_map fun (k : Fin m) ↦
    ((measurable_pi_apply (k : ℕ)).aemeasurable : AEMeasurable (fun ω : ℕ → α ↦ ω k) _)]
  simp [Measure.infinitePi_map_eval]

/-- Under `IsGlivenkoCantelli F (productBallIndicatorClass 𝓧 𝓨)` and `π₀ ≤ piBall F` a.s. on
`F.prod F`, the probability that `min_{i,j} Δ^{XY}_{ij} < π₀ / 2` under `F^{\otimes n}` tends to
`0` as `n → ∞`. -/
theorem tendsto_measureReal_exists_empDeltaXY_lt_pi
    {𝓧 𝓨 : Type*} [PseudoMetricSpace 𝓧] [MeasurableSpace 𝓧] [BorelSpace 𝓧]
    [SecondCountableTopology 𝓧] [PseudoMetricSpace 𝓨] [MeasurableSpace 𝓨] [BorelSpace 𝓨]
    [SecondCountableTopology 𝓨] (F : Measure (𝓧 × 𝓨)) [IsProbabilityMeasure F]
    {π₀ : ℝ} (hπ₀ : 0 < π₀) (hae : ∀ᵐ p ∂(F.prod F), π₀ ≤ piBall F p.1 p.2)
    (hgc : IsGlivenkoCantelli F (productBallIndicatorClass 𝓧 𝓨)) :
    Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ F).real
      {z : Fin n → 𝓧 × 𝓨 |
        ∃ i j : Fin n, empDeltaXY (fun k ↦ (z k).1) (fun k ↦ (z k).2) i j < π₀ / 2})
      atTop (𝓝 0) := by
  let μ : Measure (ℕ → 𝓧 × 𝓨) := Measure.infinitePi fun _ : ℕ ↦ F
  let E : ℕ → Set (ℕ → 𝓧 × 𝓨) := fun n ↦
    {ω | ∃ i j : Fin (n + 1),
      empDeltaXY (fun k ↦ (ω k).1) (fun k ↦ (ω k).2) i j < π₀ / 2}
  have hind_prod : Measurable fun q : ((𝓧 × 𝓨) × (𝓧 × 𝓨)) × (𝓧 × 𝓨) ↦
      (prodMetricBall q.1.1 q.1.2).indicator (fun _ ↦ (1 : ℝ)) q.2 :=
    (measurable_prodMetricBall_indicator (𝓧 := 𝓧) (𝓨 := 𝓨)).comp
      ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hE_meas (n : ℕ) : MeasurableSet (E n) := by
    have hE_eq : E n = ⋃ i : Fin (n + 1), ⋃ j : Fin (n + 1),
        {ω : ℕ → 𝓧 × 𝓨 | empDeltaXY (fun k ↦ (ω k).1) (fun k ↦ (ω k).2) i j < π₀ / 2} := by
      ext ω; simp [E]
    rw [hE_eq]
    refine MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun j ↦ ?_
    have hm : Measurable fun ω : ℕ → 𝓧 × 𝓨 ↦
        empDeltaXY (fun k ↦ (ω k).1) (fun k ↦ (ω k).2) i j := by
      have heq : (fun ω : ℕ → 𝓧 × 𝓨 ↦
            empDeltaXY (fun k ↦ (ω k).1) (fun k ↦ (ω k).2) i j) =
          fun ω ↦ (((n + 1 : ℕ) : ℝ)⁻¹ * ∑ k : Fin (n + 1),
            (prodMetricBall (ω i) (ω j)).indicator (fun _ ↦ (1 : ℝ)) (ω k)) := by
        ext ω; rw [empDeltaXY_def]
        exact congrArg (((n + 1 : ℕ) : ℝ)⁻¹ * ·)
          (Finset.sum_congr rfl fun k _ ↦ deltaXY_eq_indicator _ _ i j k)
      rw [heq]
      refine measurable_const.mul (Finset.measurable_sum Finset.univ fun k _ ↦ ?_)
      have hp : Measurable fun ω : ℕ → 𝓧 × 𝓨 ↦ ((ω i, ω j), ω k) :=
        ((measurable_pi_apply (i : ℕ)).prodMk
          (measurable_pi_apply (j : ℕ))).prodMk (measurable_pi_apply (k : ℕ))
      exact hind_prod.comp hp
    exact measurableSet_lt hm measurable_const
  let T : ℕ → Set (ℕ → 𝓧 × 𝓨) := fun m ↦ ⋃ k ≥ m, E k
  have hT_meas (m : ℕ) : MeasurableSet (T m) :=
    MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun _ ↦ hE_meas k
  have hT_anti : Antitone T := fun m₁ m₂ hm ω hω ↦ by
    simp only [T, Set.mem_iUnion, exists_prop] at hω ⊢
    obtain ⟨k, hk, hEk⟩ := hω
    exact ⟨k, hm.trans hk, hEk⟩
  have hsupp_all := support_piBall_ge_of_ae_prod F hae
  have hae_supp : ∀ k : ℕ, ∀ᵐ ω ∂μ, ω k ∈ F.support := fun k ↦ by
    have hpre : μ ((fun ω : ℕ → 𝓧 × 𝓨 ↦ ω k) ⁻¹' F.supportᶜ) = 0 := by
      rw [← Measure.map_apply (measurable_pi_apply k) Measure.isOpen_compl_support.measurableSet,
        Measure.infinitePi_map_eval]
      exact Measure.measure_compl_support
    exact ae_iff.mpr hpre
  have hae_inter : ∀ᵐ ω ∂μ, ω ∉ ⋂ m : ℕ, T m := by
    filter_upwards [isGlivenkoCantelli_iff.mp hgc, ae_all_iff.mpr hae_supp] with ω hω_gc hω_supp
    obtain ⟨M, hM⟩ := (tendsto_order.mp hω_gc).2 (π₀ / 2) (half_pos hπ₀) |>.exists_forall_of_atTop
    intro hmem
    simp only [Set.mem_iInter, T, Set.mem_iUnion, exists_prop] at hmem
    obtain ⟨n, hnM, i, j, hij⟩ := hmem M
    have hdiscr := abs_empDeltaXY_sub_piBall_le_empiricalSupDiscrepancy F
      (fun k : Fin (n + 1) ↦ ω k) i j
    have hpi : π₀ ≤ piBall F (ω i) (ω j) := hsupp_all (ω i) (hω_supp i) (ω j) (hω_supp j)
    have hsup_lt : empiricalSupDiscrepancy F (productBallIndicatorClass 𝓧 𝓨)
        (fun k : Fin (n + 1) ↦ ω k) < π₀ / 2 := hM n hnM
    have hdiff : piBall F (ω i) (ω j) -
        empDeltaXY (fun k ↦ (ω k).1) (fun k ↦ (ω k).2) i j < π₀ / 2 :=
      (le_abs_self _).trans_lt (by simpa [abs_sub_comm] using hdiscr.trans_lt hsup_lt)
    linarith
  have hinter_zero : μ (⋂ m : ℕ, T m) = 0 :=
    measure_mono_null (fun _ hω ↦ not_not_intro hω) (ae_iff.mp hae_inter)
  have htend_T : Tendsto (fun m : ℕ ↦ μ (T m)) atTop (𝓝 0) := by
    rw [← hinter_zero]
    exact tendsto_measure_iInter_atTop (fun m ↦ (hT_meas m).nullMeasurableSet) hT_anti
      ⟨0, measure_ne_top μ _⟩
  have htend_E : Tendsto (fun n : ℕ ↦ μ.real (E n)) atTop (𝓝 0) := by
    have htend_T_real : Tendsto (fun m : ℕ ↦ μ.real (T m)) atTop (𝓝 0) := by
      have ht := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp htend_T
      simpa only [measureReal_def, ENNReal.toReal_zero, Function.comp_def] using ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_T_real
      (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono ?_)
    intro ω hω
    exact Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨le_rfl, hω⟩⟩
  have heq_succ (n : ℕ) : (Measure.pi fun _ : Fin (n + 1) ↦ F).real
      {z : Fin (n + 1) → 𝓧 × 𝓨 |
        ∃ i j : Fin (n + 1), empDeltaXY (fun k ↦ (z k).1) (fun k ↦ (z k).2) i j < π₀ / 2} =
      μ.real (E n) := by
    let proj : (ℕ → 𝓧 × 𝓨) → (Fin (n + 1) → 𝓧 × 𝓨) := fun ω k ↦ ω k
    let Ev : Set (Fin (n + 1) → 𝓧 × 𝓨) :=
      {z | ∃ i j : Fin (n + 1), empDeltaXY (fun k ↦ (z k).1) (fun k ↦ (z k).2) i j < π₀ / 2}
    have hproj : Measurable proj := measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (k : ℕ)
    have hEv_meas : MeasurableSet Ev := by
      have hEv_eq : Ev = ⋃ i : Fin (n + 1), ⋃ j : Fin (n + 1),
          {z : Fin (n + 1) → 𝓧 × 𝓨 |
            empDeltaXY (fun k ↦ (z k).1) (fun k ↦ (z k).2) i j < π₀ / 2} := by
        ext z; simp [Ev]
      rw [hEv_eq]
      refine MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun j ↦ ?_
      have hm : Measurable fun z : Fin (n + 1) → 𝓧 × 𝓨 ↦
          empDeltaXY (fun k ↦ (z k).1) (fun k ↦ (z k).2) i j := by
        have heq : (fun z : Fin (n + 1) → 𝓧 × 𝓨 ↦
              empDeltaXY (fun k ↦ (z k).1) (fun k ↦ (z k).2) i j) =
            fun z ↦ (((n + 1 : ℕ) : ℝ)⁻¹ * ∑ k : Fin (n + 1),
              (prodMetricBall (z i) (z j)).indicator (fun _ ↦ (1 : ℝ)) (z k)) := by
          ext z; rw [empDeltaXY_def]
          exact congrArg (((n + 1 : ℕ) : ℝ)⁻¹ * ·)
            (Finset.sum_congr rfl fun k _ ↦ deltaXY_eq_indicator _ _ i j k)
        rw [heq]
        refine measurable_const.mul (Finset.measurable_sum Finset.univ fun k _ ↦ ?_)
        have hp : Measurable fun z : Fin (n + 1) → 𝓧 × 𝓨 ↦ ((z i, z j), z k) :=
          ((measurable_pi_apply i).prodMk (measurable_pi_apply j)).prodMk (measurable_pi_apply k)
        exact hind_prod.comp hp
      exact measurableSet_lt hm measurable_const
    rw [measureReal_def, measureReal_def, ← map_infinitePi_prefix_eq_pi F (n + 1),
      Measure.map_apply hproj hEv_meas]
    rfl
  rw [← tendsto_add_atTop_iff_nat 1]
  exact htend_E.congr fun n ↦ (heq_succ n).symm

/-- General sample-space form of `tendsto_measureReal_exists_empDeltaXY_lt_pi` for any sequence of
i.i.d. samples `(X n, Y n)` with common law `F`. -/
theorem tendsto_measureReal_exists_empDeltaXY_lt
    {𝓧 𝓨 : Type*} [PseudoMetricSpace 𝓧] [MeasurableSpace 𝓧] [BorelSpace 𝓧]
    [SecondCountableTopology 𝓧] [PseudoMetricSpace 𝓨] [MeasurableSpace 𝓨] [BorelSpace 𝓨]
    [SecondCountableTopology 𝓨] (F : Measure (𝓧 × 𝓨)) [IsProbabilityMeasure F]
    {π₀ : ℝ} (hπ₀ : 0 < π₀) (hae : ∀ᵐ p ∂(F.prod F), π₀ ≤ piBall F p.1 p.2)
    (hgc : IsGlivenkoCantelli F (productBallIndicatorClass 𝓧 𝓨))
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    {X : (n : ℕ) → Fin n → Ω n → 𝓧} {Y : (n : ℕ) → Fin n → Ω n → 𝓨}
    (hX : ∀ n k, Measurable (X n k)) (hY : ∀ n k, Measurable (Y n k))
    (hW_indep : ∀ n, iIndepFun (fun k ω ↦ (X n k ω, Y n k ω)) (P n))
    (hW_law : ∀ n k, HasLaw (fun ω ↦ (X n k ω, Y n k ω)) F (P n)) :
    Tendsto (fun n : ℕ ↦ (P n).real
      {ω : Ω n | ∃ i j : Fin n,
        empDeltaXY (fun k ↦ X n k ω) (fun k ↦ Y n k ω) i j < π₀ / 2})
      atTop (𝓝 0) := by
  refine (tendsto_measureReal_exists_empDeltaXY_lt_pi F hπ₀ hae hgc).congr fun n ↦ ?_
  let W : Ω n → Fin n → 𝓧 × 𝓨 := fun ω k ↦ (X n k ω, Y n k ω)
  have hW_meas : Measurable W := measurable_pi_iff.mpr fun k ↦ (hX n k).prodMk (hY n k)
  have hpi_law : HasLaw W (Measure.pi fun _ : Fin n ↦ F) (P n) :=
    (hW_indep n).hasLaw_pi (hW_law n)
  let Ev : Set (Fin n → 𝓧 × 𝓨) :=
    {z | ∃ i j : Fin n, empDeltaXY (fun k ↦ (z k).1) (fun k ↦ (z k).2) i j < π₀ / 2}
  have hind_prod : Measurable fun q : ((𝓧 × 𝓨) × (𝓧 × 𝓨)) × (𝓧 × 𝓨) ↦
      (prodMetricBall q.1.1 q.1.2).indicator (fun _ ↦ (1 : ℝ)) q.2 :=
    (measurable_prodMetricBall_indicator (𝓧 := 𝓧) (𝓨 := 𝓨)).comp
      ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hEv_meas : MeasurableSet Ev := by
    have hEv_eq : Ev = ⋃ i : Fin n, ⋃ j : Fin n,
        {z : Fin n → 𝓧 × 𝓨 |
          empDeltaXY (fun k ↦ (z k).1) (fun k ↦ (z k).2) i j < π₀ / 2} := by
      ext z; simp [Ev]
    rw [hEv_eq]
    refine MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun j ↦ ?_
    have hm : Measurable fun z : Fin n → 𝓧 × 𝓨 ↦
        empDeltaXY (fun k ↦ (z k).1) (fun k ↦ (z k).2) i j := by
      have heq : (fun z : Fin n → 𝓧 × 𝓨 ↦
            empDeltaXY (fun k ↦ (z k).1) (fun k ↦ (z k).2) i j) =
          fun z ↦ ((n : ℝ)⁻¹ * ∑ k : Fin n,
            (prodMetricBall (z i) (z j)).indicator (fun _ ↦ (1 : ℝ)) (z k)) := by
        ext z; rw [empDeltaXY_def]
        exact congrArg ((n : ℝ)⁻¹ * ·)
          (Finset.sum_congr rfl fun k _ ↦ deltaXY_eq_indicator _ _ i j k)
      rw [heq]
      refine measurable_const.mul (Finset.measurable_sum Finset.univ fun k _ ↦ ?_)
      have hp : Measurable fun z : Fin n → 𝓧 × 𝓨 ↦ ((z i, z j), z k) :=
        ((measurable_pi_apply i).prodMk (measurable_pi_apply j)).prodMk (measurable_pi_apply k)
      exact hind_prod.comp hp
    exact measurableSet_lt hm measurable_const
  rw [measureReal_def, measureReal_def, ← hpi_law.map_eq, Measure.map_apply hW_meas hEv_meas]
  rfl

end ProductBallGlivenkoCantelli

/-! ### 4. $O_p(n^{-1/2})$ Inverse-Denominator and Trimmed Stability Rates -/

section LocalDenominatorStability

/-- General $O_p(n^{-1/2})$ inverse-denominator stability bound from Appendix D: for every `a :
ℕ`, if `0 < π₀`, `π₀ ≤ piBall F` a.s. on `F.prod F`, and
`IsGlivenkoCantelli F (productBallIndicatorClass 𝓧 𝓨)`, then
`n⁻² ∑_{i,j} |(Δ^{XY}_{ij})^{-a} - π_{ij}^{-a}| = O_p(n^{-1/2})`. -/
theorem op_sqrt_avg_abs_invPow_empDeltaXY_sub
    {𝓧 𝓨 : Type*} [PseudoMetricSpace 𝓧] [MeasurableSpace 𝓧] [BorelSpace 𝓧]
    [SecondCountableTopology 𝓧] [PseudoMetricSpace 𝓨] [MeasurableSpace 𝓨] [BorelSpace 𝓨]
    [SecondCountableTopology 𝓨] (F : Measure (𝓧 × 𝓨)) [IsProbabilityMeasure F]
    (a : ℕ) {π₀ : ℝ} (hπ₀ : 0 < π₀) (hae : ∀ᵐ p ∂(F.prod F), π₀ ≤ piBall F p.1 p.2)
    (hgc : IsGlivenkoCantelli F (productBallIndicatorClass 𝓧 𝓨))
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)]
    {X : (n : ℕ) → Fin n → Ω n → 𝓧} {Y : (n : ℕ) → Fin n → Ω n → 𝓨}
    (hX : ∀ n k, Measurable (X n k)) (hY : ∀ n k, Measurable (Y n k))
    (hW_indep : ∀ n, iIndepFun (fun k ω ↦ (X n k ω, Y n k ω)) (P n))
    (hW_law : ∀ n k, HasLaw (fun ω ↦ (X n k ω, Y n k ω)) F (P n)) :
    ∀ δ > 0, ∃ M > 0, ∃ N : ℕ, ∀ n ≥ N, (P n).real {ω : Ω n |
      M ≤ √(n : ℝ) * ((n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
        |((empDeltaXY (fun k ↦ X n k ω) (fun k ↦ Y n k ω) i j) ^ a)⁻¹ -
          ((piBall F (X n i ω, Y n i ω) (X n j ω, Y n j ω)) ^ a)⁻¹|)} ≤ δ := by
  intro δ hδ
  let C : ℝ := (a : ℝ) * (π₀ / 2)⁻¹ ^ (a + 1) + 1
  have hC : 0 < C := by positivity
  let M : ℝ := 6 * C / δ
  have hM : 0 < M := by positivity
  have htend := tendsto_measureReal_exists_empDeltaXY_lt F hπ₀ hae hgc hX hY hW_indep hW_law
  obtain ⟨N₀, hN₀⟩ := (tendsto_order.mp htend).2 (δ / 2) (half_pos hδ) |>.exists_forall_of_atTop
  refine ⟨M, hM, max N₀ 4, fun n hn ↦ ?_⟩
  have hn4 : 4 ≤ n := le_trans (le_max_right _ _) hn
  have hn3 : 3 ≤ n := by omega
  have hN₀_le : N₀ ≤ n := le_trans (le_max_left _ _) hn
  let B₁ : Set (Ω n) := {ω | ∃ i j : Fin n,
    empDeltaXY (fun k ↦ X n k ω) (fun k ↦ Y n k ω) i j < π₀ / 2}
  let B₂ : Set (Ω n) := {ω | ∃ i j : Fin n,
    piBall F (X n i ω, Y n i ω) (X n j ω, Y n j ω) < π₀}
  let Ev : Set (Ω n) := {ω : Ω n |
    M ≤ √(n : ℝ) * ((n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
      |((empDeltaXY (fun k ↦ X n k ω) (fun k ↦ Y n k ω) i j) ^ a)⁻¹ -
        ((piBall F (X n i ω, Y n i ω) (X n j ω, Y n j ω)) ^ a)⁻¹|)}
  let D : Set (Ω n) := {ω : Ω n |
    M / (√(n : ℝ) * C) ≤ (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
      |empDeltaXY (fun k ↦ X n k ω) (fun k ↦ Y n k ω) i j -
        piBall F (X n i ω, Y n i ω) (X n j ω, Y n j ω)|}
  have hB₂_zero : (P n).real B₂ = 0 := by
    have hae_n := ae_piBall_diag_ge_of_ae_prod (W := fun k ω ↦ (X n k ω, Y n k ω))
      (hW_law n) hae
    have hP_zero : P n B₂ = 0 := by
      have h0 := ae_iff.mp hae_n
      refine measure_mono_null (fun ω hω ↦ ?_) h0
      simp only [B₂, Set.mem_ofPred_eq] at hω ⊢
      obtain ⟨i, j, hij⟩ := hω
      exact fun hall ↦ not_lt_of_ge (hall i j) hij
    simp [measureReal_def, hP_zero]
  have hsub : Ev ⊆ B₁ ∪ B₂ ∪ D := by
    intro ω hω
    by_cases h1 : ω ∈ B₁
    · exact Or.inl (Or.inl h1)
    by_cases h2 : ω ∈ B₂
    · exact Or.inl (Or.inr h2)
    refine Or.inr ?_
    simp only [B₁, B₂, Set.mem_ofPred_eq, not_exists, not_lt] at h1 h2
    have hsum_le :
        (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
          |((empDeltaXY (fun k ↦ X n k ω) (fun k ↦ Y n k ω) i j) ^ a)⁻¹ -
            ((piBall F (X n i ω, Y n i ω) (X n j ω, Y n j ω)) ^ a)⁻¹| ≤
          C * ((n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
            |empDeltaXY (fun k ↦ X n k ω) (fun k ↦ Y n k ω) i j -
              piBall F (X n i ω, Y n i ω) (X n j ω, Y n j ω)|) := by
      have hterm (i j : Fin n) :
          |((empDeltaXY (fun k ↦ X n k ω) (fun k ↦ Y n k ω) i j) ^ a)⁻¹ -
            ((piBall F (X n i ω, Y n i ω) (X n j ω, Y n j ω)) ^ a)⁻¹| ≤
            C * |empDeltaXY (fun k ↦ X n k ω) (fun k ↦ Y n k ω) i j -
              piBall F (X n i ω, Y n i ω) (X n j ω, Y n j ω)| := by
        have hloc := abs_inv_pow_sub_inv_pow_le_of_le a (half_pos hπ₀) (h1 i j)
          (le_trans (by linarith) (h2 i j))
        have hC_ge : (a : ℝ) * (π₀ / 2)⁻¹ ^ (a + 1) ≤ C := by dsimp [C]; linarith
        exact hloc.trans (mul_le_mul_of_nonneg_right hC_ge (abs_nonneg _))
      calc (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
            |((empDeltaXY (fun k ↦ X n k ω) (fun k ↦ Y n k ω) i j) ^ a)⁻¹ -
              ((piBall F (X n i ω, Y n i ω) (X n j ω, Y n j ω)) ^ a)⁻¹|
          ≤ (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
              (C * |empDeltaXY (fun k ↦ X n k ω) (fun k ↦ Y n k ω) i j -
                piBall F (X n i ω, Y n i ω) (X n j ω, Y n j ω)|) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
              Finset.sum_le_sum fun j _ ↦ hterm i j) (sq_nonneg _)
        _ = C * ((n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
              |empDeltaXY (fun k ↦ X n k ω) (fun k ↦ Y n k ω) i j -
                piBall F (X n i ω, Y n i ω) (X n j ω, Y n j ω)|) := by
            simp_rw [← Finset.mul_sum]; ring
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hEv_ω : M ≤ √(n : ℝ) * _ := hω
    have hM_le := hEv_ω.trans (mul_le_mul_of_nonneg_left hsum_le hsqrt_pos.le)
    rw [← mul_assoc] at hM_le
    exact (div_le_iff₀' (mul_pos hsqrt_pos hC)).mpr hM_le
  have hD_le : (P n).real D ≤ δ / 2 := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hε_pos : 0 < M / (√(n : ℝ) * C) := by positivity
    have hmk := measureReal_avg_abs_empDeltaXY_sub_piBall_ge_le hn3 (hX n) (hY n)
      (hW_indep n) (hW_law n) hε_pos
    have hn2 : (n : ℝ) ≤ 2 * ((n - 2 : ℕ) : ℝ) := by
      have hcast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega)]; norm_num
      have h4r : (4 : ℝ) ≤ n := by exact_mod_cast hn4
      linarith
    have hrt : √(n : ℝ) / √((n - 2 : ℕ) : ℝ) ≤ 2 := by
      have h1 : √(n : ℝ) ≤ √(2 * ((n - 2 : ℕ) : ℝ)) := Real.sqrt_le_sqrt hn2
      have h2 : √(2 * ((n - 2 : ℕ) : ℝ)) = √2 * √((n - 2 : ℕ) : ℝ) :=
        Real.sqrt_mul zero_le_two _
      have hrt2 : √2 ≤ 2 := (Real.sqrt_le_iff.mpr ⟨zero_le_two, by norm_num⟩)
      have hden_pos : 0 < √((n - 2 : ℕ) : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
      rw [div_le_iff₀ hden_pos]
      calc √(n : ℝ) ≤ √2 * √((n - 2 : ℕ) : ℝ) := h1.trans_eq h2
        _ ≤ 2 * √((n - 2 : ℕ) : ℝ) := mul_le_mul_of_nonneg_right hrt2 hden_pos.le
    have hinv_rt : √(n : ℝ) / (n : ℝ) ≤ 1 := by
      have h1 : √(n : ℝ) ≤ n := by
        rw [Real.sqrt_le_iff]
        exact ⟨hn_pos.le, by nlinarith [show (1 : ℝ) ≤ n from by exact_mod_cast (by omega : 1 ≤ n)]⟩
      exact (div_le_one hn_pos).mpr h1
    have hnum_le : √(n : ℝ) * (1 / (2 * √((n - 2 : ℕ) : ℝ)) + 2 / (n : ℝ)) ≤ 3 := by
      calc √(n : ℝ) * (1 / (2 * √((n - 2 : ℕ) : ℝ)) + 2 / (n : ℝ))
          = (√(n : ℝ) / √((n - 2 : ℕ) : ℝ)) / 2 + 2 * (√(n : ℝ) / (n : ℝ)) := by ring
        _ ≤ 2 / 2 + 2 * 1 := add_le_add (div_le_div_of_nonneg_right hrt zero_le_two)
            (mul_le_mul_of_nonneg_left hinv_rt zero_le_two)
        _ = 3 := by norm_num
    refine hmk.trans ?_
    calc (1 / (2 * √((n - 2 : ℕ) : ℝ)) + 2 / (n : ℝ)) / (M / (√(n : ℝ) * C))
        = (√(n : ℝ) * (1 / (2 * √((n - 2 : ℕ) : ℝ)) + 2 / (n : ℝ))) * C / M := by
          field_simp [hsqrt_pos.ne', hC.ne', hM.ne']
      _ ≤ (3 * C) / M := by
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hnum_le hC.le) hM.le
      _ = δ / 2 := by dsimp [M]; field_simp [hC.ne', hδ.ne']; ring
  have hB₁_le : (P n).real B₁ ≤ δ / 2 := (hN₀ n hN₀_le).le
  have hEv_le : (P n).real Ev ≤ (P n).real B₁ + (P n).real B₂ + (P n).real D := by
    refine (measureReal_mono hsub).trans ?_
    exact (measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl)
  linarith

/-- Convergence in probability to `0` of
$n^{-2} \sum_{i,j} |(\Delta^{XY}_{ij})^{-a} - \pi_{ij}^{-a}|$ for any `a : ℕ` when
`0 < π₀ ≤ piBall F` a.s. and `productBallIndicatorClass 𝓧 𝓨` is Glivenko-Cantelli. -/
theorem tendsto_measureReal_avg_abs_invPow_empDeltaXY_sub_ge
    {𝓧 𝓨 : Type*} [PseudoMetricSpace 𝓧] [MeasurableSpace 𝓧] [BorelSpace 𝓧]
    [SecondCountableTopology 𝓧] [PseudoMetricSpace 𝓨] [MeasurableSpace 𝓨] [BorelSpace 𝓨]
    [SecondCountableTopology 𝓨] (F : Measure (𝓧 × 𝓨)) [IsProbabilityMeasure F]
    (a : ℕ) {π₀ : ℝ} (hπ₀ : 0 < π₀) (hae : ∀ᵐ p ∂(F.prod F), π₀ ≤ piBall F p.1 p.2)
    (hgc : IsGlivenkoCantelli F (productBallIndicatorClass 𝓧 𝓨))
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)]
    {X : (n : ℕ) → Fin n → Ω n → 𝓧} {Y : (n : ℕ) → Fin n → Ω n → 𝓨}
    (hX : ∀ n k, Measurable (X n k)) (hY : ∀ n k, Measurable (Y n k))
    (hW_indep : ∀ n, iIndepFun (fun k ω ↦ (X n k ω, Y n k ω)) (P n))
    (hW_law : ∀ n k, HasLaw (fun ω ↦ (X n k ω, Y n k ω)) F (P n))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (P n).real {ω : Ω n |
      ε ≤ (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
        |((empDeltaXY (fun k ↦ X n k ω) (fun k ↦ Y n k ω) i j) ^ a)⁻¹ -
          ((piBall F (X n i ω, Y n i ω) (X n j ω, Y n j ω)) ^ a)⁻¹|})
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨M, _, N₀, hN₀⟩ := op_sqrt_avg_abs_invPow_empDeltaXY_sub F a hπ₀ hae hgc hX hY
    hW_indep hW_law (δ / 2) (half_pos hδ)
  have htend_rt : Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N₁, hN₁⟩ := (tendsto_atTop.mp htend_rt (M / ε)).exists_forall_of_atTop
  refine ⟨max N₀ N₁, fun n hn ↦ ?_⟩
  have hn0 : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : N₁ ≤ n := le_trans (le_max_right _ _) hn
  have hsub : {ω : Ω n | ε ≤ (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
      |((empDeltaXY (fun k ↦ X n k ω) (fun k ↦ Y n k ω) i j) ^ a)⁻¹ -
        ((piBall F (X n i ω, Y n i ω) (X n j ω, Y n j ω)) ^ a)⁻¹|} ⊆
      {ω : Ω n | M ≤ √(n : ℝ) * ((n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
        |((empDeltaXY (fun k ↦ X n k ω) (fun k ↦ Y n k ω) i j) ^ a)⁻¹ -
          ((piBall F (X n i ω, Y n i ω) (X n j ω, Y n j ω)) ^ a)⁻¹|)} := by
    intro ω hω
    have hrt_le : M / ε ≤ √(n : ℝ) := hN₁ n hn1
    have hM_le : M ≤ √(n : ℝ) * ε := (div_le_iff₀ hε).mp hrt_le
    exact hM_le.trans (mul_le_mul_of_nonneg_left hω (Real.sqrt_nonneg _))
  have hle : (P n).real {ω : Ω n | ε ≤ (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
      |((empDeltaXY (fun k ↦ X n k ω) (fun k ↦ Y n k ω) i j) ^ a)⁻¹ -
        ((piBall F (X n i ω, Y n i ω) (X n j ω, Y n j ω)) ^ a)⁻¹|} ≤ δ / 2 :=
    (measureReal_mono hsub).trans (hN₀ n hn0)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  exact lt_of_le_of_lt hle (half_lt_self hδ)

/-- Convergence in probability to `0` of
$n^{-2} \sum_{i,j} |(\Delta^{XY}_{ij})^{-1} - \pi_{ij}^{-1}|$ from Appendix D. -/
theorem tendsto_measureReal_avg_abs_inv_empDeltaXY_sub_ge
    {𝓧 𝓨 : Type*} [PseudoMetricSpace 𝓧] [MeasurableSpace 𝓧] [BorelSpace 𝓧]
    [SecondCountableTopology 𝓧] [PseudoMetricSpace 𝓨] [MeasurableSpace 𝓨] [BorelSpace 𝓨]
    [SecondCountableTopology 𝓨] (F : Measure (𝓧 × 𝓨)) [IsProbabilityMeasure F]
    {π₀ : ℝ} (hπ₀ : 0 < π₀) (hae : ∀ᵐ p ∂(F.prod F), π₀ ≤ piBall F p.1 p.2)
    (hgc : IsGlivenkoCantelli F (productBallIndicatorClass 𝓧 𝓨))
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)]
    {X : (n : ℕ) → Fin n → Ω n → 𝓧} {Y : (n : ℕ) → Fin n → Ω n → 𝓨}
    (hX : ∀ n k, Measurable (X n k)) (hY : ∀ n k, Measurable (Y n k))
    (hW_indep : ∀ n, iIndepFun (fun k ω ↦ (X n k ω, Y n k ω)) (P n))
    (hW_law : ∀ n k, HasLaw (fun ω ↦ (X n k ω, Y n k ω)) F (P n))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (P n).real {ω : Ω n |
      ε ≤ (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
        |(empDeltaXY (fun k ↦ X n k ω) (fun k ↦ Y n k ω) i j)⁻¹ -
          (piBall F (X n i ω, Y n i ω) (X n j ω, Y n j ω))⁻¹|})
      atTop (𝓝 0) := by
  simpa using tendsto_measureReal_avg_abs_invPow_empDeltaXY_sub_ge F 1 hπ₀ hae hgc hX hY
    hW_indep hW_law hε

/-- Convergence in probability to `0` of
$n^{-2} \sum_{i,j} |(\Delta^{XY}_{ij})^{-2} - \pi_{ij}^{-2}|$ from Appendix D. -/
theorem tendsto_measureReal_avg_abs_invSq_empDeltaXY_sub_ge
    {𝓧 𝓨 : Type*} [PseudoMetricSpace 𝓧] [MeasurableSpace 𝓧] [BorelSpace 𝓧]
    [SecondCountableTopology 𝓧] [PseudoMetricSpace 𝓨] [MeasurableSpace 𝓨] [BorelSpace 𝓨]
    [SecondCountableTopology 𝓨] (F : Measure (𝓧 × 𝓨)) [IsProbabilityMeasure F]
    {π₀ : ℝ} (hπ₀ : 0 < π₀) (hae : ∀ᵐ p ∂(F.prod F), π₀ ≤ piBall F p.1 p.2)
    (hgc : IsGlivenkoCantelli F (productBallIndicatorClass 𝓧 𝓨))
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)]
    {X : (n : ℕ) → Fin n → Ω n → 𝓧} {Y : (n : ℕ) → Fin n → Ω n → 𝓨}
    (hX : ∀ n k, Measurable (X n k)) (hY : ∀ n k, Measurable (Y n k))
    (hW_indep : ∀ n, iIndepFun (fun k ω ↦ (X n k ω, Y n k ω)) (P n))
    (hW_law : ∀ n k, HasLaw (fun ω ↦ (X n k ω, Y n k ω)) F (P n))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (P n).real {ω : Ω n |
      ε ≤ (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
        |((empDeltaXY (fun k ↦ X n k ω) (fun k ↦ Y n k ω) i j) ^ 2)⁻¹ -
          ((piBall F (X n i ω, Y n i ω) (X n j ω, Y n j ω)) ^ 2)⁻¹|})
      atTop (𝓝 0) :=
  tendsto_measureReal_avg_abs_invPow_empDeltaXY_sub_ge F 2 hπ₀ hae hgc hX hY hW_indep hW_law hε

private lemma measurable_empDeltaXY_fn
    {Ω 𝓧 𝓨 : Type*} [MeasurableSpace Ω] [PseudoMetricSpace 𝓧] [MeasurableSpace 𝓧]
    [BorelSpace 𝓧] [SecondCountableTopology 𝓧] [PseudoMetricSpace 𝓨] [MeasurableSpace 𝓨]
    [BorelSpace 𝓨] [SecondCountableTopology 𝓨] {n : ℕ}
    {X : Fin n → Ω → 𝓧} {Y : Fin n → Ω → 𝓨}
    (hX : ∀ k, Measurable (X k)) (hY : ∀ k, Measurable (Y k)) (i j : Fin n) :
    Measurable fun ω ↦ empDeltaXY (fun k ↦ X k ω) (fun k ↦ Y k ω) i j := by
  have hind : Measurable fun q : ((𝓧 × 𝓨) × (𝓧 × 𝓨)) × (𝓧 × 𝓨) ↦
      (prodMetricBall q.1.1 q.1.2).indicator (fun _ ↦ (1 : ℝ)) q.2 :=
    (measurable_prodMetricBall_indicator (𝓧 := 𝓧) (𝓨 := 𝓨)).comp
      ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have heq : (fun ω ↦ empDeltaXY (fun k ↦ X k ω) (fun k ↦ Y k ω) i j) =
      fun ω ↦ (n : ℝ)⁻¹ * ∑ k : Fin n,
        (prodMetricBall (X i ω, Y i ω) (X j ω, Y j ω)).indicator (fun _ ↦ (1 : ℝ))
          (X k ω, Y k ω) := by
    ext ω; rw [empDeltaXY_def]
    exact congrArg ((n : ℝ)⁻¹ * ·)
      (Finset.sum_congr rfl fun k _ ↦ deltaXY_eq_indicator _ _ i j k)
  rw [heq]
  refine measurable_const.mul (Finset.measurable_sum Finset.univ fun k _ ↦ ?_)
  have hp : Measurable fun ω ↦
      (((X i ω, Y i ω), (X j ω, Y j ω)), (X k ω, Y k ω)) :=
    (((hX i).prodMk (hY i)).prodMk ((hX j).prodMk (hY j))).prodMk ((hX k).prodMk (hY k))
  exact hind.comp hp

/-- Quantitative Markov tail bound for trimmed inverse denominators
$(\Delta^{XY}_{ij} \vee t)^{-m}$ versus $(\pi_{ij} \vee t)^{-m}$ at trimming level `0 < t`. -/
theorem measureReal_avg_abs_trimmedInvPow_sub_ge_le
    {Ω 𝓧 𝓨 : Type*} [MeasurableSpace Ω] [PseudoMetricSpace 𝓧] [MeasurableSpace 𝓧]
    [BorelSpace 𝓧] [SecondCountableTopology 𝓧] [PseudoMetricSpace 𝓨] [MeasurableSpace 𝓨]
    [BorelSpace 𝓨] [SecondCountableTopology 𝓨]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Measure (𝓧 × 𝓨)} [IsProbabilityMeasure F]
    (m : ℕ) {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : 3 ≤ n)
    {X : Fin n → Ω → 𝓧} {Y : Fin n → Ω → 𝓨}
    (hX : ∀ k, Measurable (X k)) (hY : ∀ k, Measurable (Y k))
    (hW_indep : iIndepFun (fun k ω ↦ (X k ω, Y k ω)) P)
    (hW_law : ∀ k, HasLaw (fun ω ↦ (X k ω, Y k ω)) F P)
    {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | ε ≤ (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
        |((max (empDeltaXY (fun k ↦ X k ω) (fun k ↦ Y k ω) i j) t) ^ m)⁻¹ -
          ((max (piBall F (X i ω, Y i ω) (X j ω, Y j ω)) t) ^ m)⁻¹|} ≤
      ((m : ℝ) * t⁻¹ ^ (m + 1) * (1 / (2 * √((n - 2 : ℕ) : ℝ)) + 2 / (n : ℝ))) / ε := by
  let Z : Ω → ℝ := fun ω ↦ (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
    |((max (empDeltaXY (fun k ↦ X k ω) (fun k ↦ Y k ω) i j) t) ^ m)⁻¹ -
      ((max (piBall F (X i ω, Y i ω) (X j ω, Y j ω)) t) ^ m)⁻¹|
  let D : Ω → ℝ := fun ω ↦ (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
    |empDeltaXY (fun k ↦ X k ω) (fun k ↦ Y k ω) i j - piBall F (X i ω, Y i ω) (X j ω, Y j ω)|
  have hpi_meas (i j : Fin n) :
      Measurable fun ω ↦ piBall F (X i ω, Y i ω) (X j ω, Y j ω) :=
    (measurable_piBall F).comp (((hX i).prodMk (hY i)).prodMk ((hX j).prodMk (hY j)))
  have hZ_meas : Measurable Z := by
    refine measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
      Finset.measurable_sum Finset.univ fun j _ ↦ ?_)
    have hm1 : Measurable fun ω ↦
        ((max (empDeltaXY (fun k ↦ X k ω) (fun k ↦ Y k ω) i j) t) ^ m)⁻¹ :=
      (((measurable_empDeltaXY_fn hX hY i j).max measurable_const).pow_const m).inv
    have hm2 : Measurable fun ω ↦
        ((max (piBall F (X i ω, Y i ω) (X j ω, Y j ω)) t) ^ m)⁻¹ :=
      (((hpi_meas i j).max measurable_const).pow_const m).inv
    exact continuous_abs.measurable.comp (hm1.sub hm2)
  have hD_meas : Measurable D :=
    measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
      Finset.measurable_sum Finset.univ fun j _ ↦
        continuous_abs.measurable.comp ((measurable_empDeltaXY_fn hX hY i j).sub (hpi_meas i j)))
  have hZ_nn (ω : Ω) : 0 ≤ Z ω :=
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hD_le_one (ω : Ω) : D ω ≤ 1 := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hterm (i j : Fin n) :
        |empDeltaXY (fun k ↦ X k ω) (fun k ↦ Y k ω) i j -
          piBall F (X i ω, Y i ω) (X j ω, Y j ω)| ≤ 1 := by
      have hd1 : 0 ≤ empDeltaXY (fun k ↦ X k ω) (fun k ↦ Y k ω) i j :=
        (zero_lt_empDeltaXY _ _ i j).le
      have hd2 : empDeltaXY (fun k ↦ X k ω) (fun k ↦ Y k ω) i j ≤ 1 := by
        rw [empDeltaXY_def]
        have hsum : ∑ k : Fin n, deltaXY (fun k ↦ X k ω) (fun k ↦ Y k ω) i j k ≤ (n : ℝ) := by
          refine (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun k _ ↦ ?_).trans_eq (by simp)
          rw [deltaXY_eq_indicator]
          exact Set.indicator_le_self' (fun _ _ ↦ zero_le_one) _
        exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn_pos.le)).trans_eq
          (inv_mul_cancel₀ hn_pos.ne')
      have hp1 : 0 ≤ piBall F (X i ω, Y i ω) (X j ω, Y j ω) := piBall_nonneg _ _ _
      have hp2 : piBall F (X i ω, Y i ω) (X j ω, Y j ω) ≤ 1 := piBall_le_one _ _ _
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    calc D ω ≤ (n : ℝ)⁻¹ ^ 2 * ∑ _i : Fin n, ∑ _j : Fin n, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
            Finset.sum_le_sum fun j _ ↦ hterm i j) (sq_nonneg _)
      _ = 1 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
          field_simp [hn_pos.ne']
  let L : ℝ := (m : ℝ) * t⁻¹ ^ (m + 1)
  have hL_nn : 0 ≤ L := by positivity
  have hZ_le (ω : Ω) : Z ω ≤ L * D ω := by
    dsimp only [Z, D]
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    simp_rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    exact abs_inv_pow_max_sub_le m ht _ _
  have hZ_int : Integrable Z P :=
    Integrable.of_bound hZ_meas.aestronglyMeasurable L (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hZ_nn ω)]
      exact (hZ_le ω).trans (mul_le_of_le_one_right hL_nn (hD_le_one ω)))
  have hD_int : Integrable D P :=
    Integrable.of_bound hD_meas.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))]
      exact hD_le_one ω)
  have hint_Z : ∫ ω, Z ω ∂P ≤ L * (1 / (2 * √((n - 2 : ℕ) : ℝ)) + 2 / (n : ℝ)) := by
    calc ∫ ω, Z ω ∂P
        ≤ ∫ ω, L * D ω ∂P := integral_mono hZ_int (hD_int.const_mul L) hZ_le
      _ = L * ∫ ω, D ω ∂P := integral_const_mul L D
      _ ≤ L * (1 / (2 * √((n - 2 : ℕ) : ℝ)) + 2 / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (integral_avg_abs_empDeltaXY_sub_piBall_le hn hW_indep hW_law)
            hL_nn
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hZ_nn) hZ_int ε
  have hreal_eq : ε * P.real {ω | ε ≤ Z ω} ≤ ∫ ω, Z ω ∂P := by
    simpa [measureReal_def, Measure.real] using hmarkov
  exact (le_div_iff₀' hε).mpr (hreal_eq.trans hint_Z)

/-- Consistency in probability of trimmed inverse denominators
$(\Delta^{XY}_{ij} \vee a_n)^{-1} - (\pi_{ij} \vee a_n)^{-1}$ under the repaired trimming-rate
condition $(a_n^2 \sqrt{n})^{-1} \to 0$ (stronger than bare $n a_n \to \infty$). -/
theorem tendsto_measureReal_avg_abs_trimmedInv_sub_ge
    {𝓧 𝓨 : Type*} [PseudoMetricSpace 𝓧] [MeasurableSpace 𝓧] [BorelSpace 𝓧]
    [SecondCountableTopology 𝓧] [PseudoMetricSpace 𝓨] [MeasurableSpace 𝓨] [BorelSpace 𝓨]
    [SecondCountableTopology 𝓨] (F : Measure (𝓧 × 𝓨)) [IsProbabilityMeasure F]
    {a : ℕ → ℝ} (ha_pos : ∀ n, 0 < a n)
    (ha_rate : Tendsto (fun n : ℕ ↦ (a n)⁻¹ ^ 2 / √(n : ℝ)) atTop (𝓝 0))
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)]
    {X : (n : ℕ) → Fin n → Ω n → 𝓧} {Y : (n : ℕ) → Fin n → Ω n → 𝓨}
    (hX : ∀ n k, Measurable (X n k)) (hY : ∀ n k, Measurable (Y n k))
    (hW_indep : ∀ n, iIndepFun (fun k ω ↦ (X n k ω, Y n k ω)) (P n))
    (hW_law : ∀ n k, HasLaw (fun ω ↦ (X n k ω, Y n k ω)) F (P n))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (P n).real {ω : Ω n |
      ε ≤ (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
        |(max (empDeltaXY (fun k ↦ X n k ω) (fun k ↦ Y n k ω) i j) (a n))⁻¹ -
          (max (piBall F (X n i ω, Y n i ω) (X n j ω, Y n j ω)) (a n))⁻¹|})
      atTop (𝓝 0) := by
  have hbd_tend : Tendsto (fun n : ℕ ↦
      ((1 : ℝ) * (a n)⁻¹ ^ 2 * (1 / (2 * √((n - 2 : ℕ) : ℝ)) + 2 / (n : ℝ))) / ε)
      atTop (𝓝 0) := by
    have hcoeff_le : ∀ n ≥ 4,
        ((1 : ℝ) * (a n)⁻¹ ^ 2 * (1 / (2 * √((n - 2 : ℕ) : ℝ)) + 2 / (n : ℝ))) / ε ≤
          (3 / ε) * ((a n)⁻¹ ^ 2 / √(n : ℝ)) := by
      intro n hn4
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
      have hn2 : (n : ℝ) ≤ 2 * ((n - 2 : ℕ) : ℝ) := by
        have hcast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
        have h4r : (4 : ℝ) ≤ n := by exact_mod_cast hn4
        linarith
      have hrt : √(n : ℝ) / √((n - 2 : ℕ) : ℝ) ≤ 2 := by
        have h1 : √(n : ℝ) ≤ √(2 * ((n - 2 : ℕ) : ℝ)) := Real.sqrt_le_sqrt hn2
        have h2 : √(2 * ((n - 2 : ℕ) : ℝ)) = √2 * √((n - 2 : ℕ) : ℝ) := Real.sqrt_mul zero_le_two _
        have hrt2 : √2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨zero_le_two, by norm_num⟩
        have hden_pos : 0 < √((n - 2 : ℕ) : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
        rw [div_le_iff₀ hden_pos]
        exact (h1.trans_eq h2).trans (mul_le_mul_of_nonneg_right hrt2 hden_pos.le)
      have hinv_rt : √(n : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (Real.sqrt_le_iff.mpr
        ⟨hn_pos.le, by nlinarith [show (1 : ℝ) ≤ n from by exact_mod_cast (by omega : 1 ≤ n)]⟩)
      have hnum_le : √(n : ℝ) * (1 / (2 * √((n - 2 : ℕ) : ℝ)) + 2 / (n : ℝ)) ≤ 3 := by
        calc √(n : ℝ) * (1 / (2 * √((n - 2 : ℕ) : ℝ)) + 2 / (n : ℝ))
            = (√(n : ℝ) / √((n - 2 : ℕ) : ℝ)) / 2 + 2 * (√(n : ℝ) / (n : ℝ)) := by ring
          _ ≤ 2 / 2 + 2 * 1 := add_le_add (div_le_div_of_nonneg_right hrt zero_le_two)
              (mul_le_mul_of_nonneg_left hinv_rt zero_le_two)
          _ = 3 := by norm_num
      have hmul : (a n)⁻¹ ^ 2 * (1 / (2 * √((n - 2 : ℕ) : ℝ)) + 2 / (n : ℝ)) ≤
          3 * ((a n)⁻¹ ^ 2 / √(n : ℝ)) := by
        have hid : (a n)⁻¹ ^ 2 * (1 / (2 * √((n - 2 : ℕ) : ℝ)) + 2 / (n : ℝ)) =
            (√(n : ℝ) * (1 / (2 * √((n - 2 : ℕ) : ℝ)) + 2 / (n : ℝ))) *
              ((a n)⁻¹ ^ 2 / √(n : ℝ)) := by field_simp [hsqrt_pos.ne']
        rw [hid]
        exact mul_le_mul_of_nonneg_right hnum_le (by positivity)
      exact (div_le_div_of_nonneg_right (by simpa using hmul) hε.le).trans_eq (by ring)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by rw [← mul_zero (3 / ε)]; exact ha_rate.const_mul (3 / ε)) ?_ ?_
    · filter_upwards [eventually_ge_atTop 4] with n _
      exact div_nonneg (mul_nonneg (mul_nonneg zero_le_one (sq_nonneg _)) (by positivity)) hε.le
    · filter_upwards [eventually_ge_atTop 4] with n hn4; exact hcoeff_le n hn4
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbd_tend
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 3] with n hn3
  simpa using measureReal_avg_abs_trimmedInvPow_sub_ge_le 1 (ha_pos n) hn3
    (hX n) (hY n) (hW_indep n) (hW_law n) hε

end LocalDenominatorStability

end Papers.arxiv_2607_20821
