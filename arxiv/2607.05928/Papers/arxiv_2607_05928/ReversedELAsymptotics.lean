module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiantian Zhou, Yutian Lei, "Reversed
   inequality of the Herbst-type and the related Euler-Lagrange system", arXiv:2607.05928,
   https://arxiv.org/abs/2607.05928. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2607.05928/README.md.
-/

public import Papers.arxiv_2607_05928.Defs

import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Asymptotic Rates and Negative-Power Integrability for Positive Entire Solutions

This module establishes the equivalence of asymptotic exponent conditions, uniform global
two-sided bounds, sharp asymptotic behavior at zero and infinity, and negative-power $L^s$ and
$L^t$ integrability for positive entire solutions of the reversed Herbst Euler–Lagrange integral
system in the super-dimensional regime $\beta > n \ge 1$. All results are proved under standard
Lean axioms.

## Main declarations

- `Papers.«arxiv-2607.05928».two_mul_beta_div_two_mul_beta_sub_n_lt`: algebraic comparison of the
  intended exponent interval `(2 * β / (2 * β - n), (n + β) / β)` against the empty printed
  interval `(2 * β / (β - n), (n + β) / β)` for `1 ≤ n` and `n < β`.
- `Papers.«arxiv-2607.05928».reversed_el_u_bochner_eq`,
  `Papers.«arxiv-2607.05928».reversed_el_v_bochner_eq`: Bochner integrability and pointwise
  integral representations of `u` and `v` for positive entire solutions.
- `Papers.«arxiv-2607.05928».reversed_el_global_bounds`,
  `Papers.«arxiv-2607.05928».reversed_el_weight_ball_bound`: uniform global `(1 + ‖x‖) ^ (β - n)`
  and `‖x‖ ^ β * (1 + ‖x‖) ^ (β - n)` bounds and local ball weight estimates.
- `Papers.«arxiv-2607.05928».reversed_el_exponent_iff`: equivalence between `β / (β - n) < p₁`
  and `2 * β / (2 * β - n) < p₂ ∧ p₂ < (n + β) / β` for any positive entire solution with
  `n < β`.
- `Papers.«arxiv-2607.05928».reversed_el_asymptotic_rates`: two-sided power-law asymptotic bounds
  `u(x) ≃ ‖x‖ ^ (β - n)` and `v(x) ≃ ‖x‖ ^ (2 * β - n)` as `‖x‖ → ∞`, together with
  `v(x) ≃ ‖x‖ ^ β` as `‖x‖ → 0`.
- `Papers.«arxiv-2607.05928».reversed_el_inv_memLp`: membership `u⁻¹ ∈ L^s(ℝⁿ)` for
  `s > n / (β - n)` and `v⁻¹ ∈ L^t(ℝⁿ)` for `t ∈ (n / (2 * β - n), n / β)`.

## Source correspondence

- `20246.tex` (`arXiv:2607.05928v1`):
  - Proposition 5.1 (`\label{prop}`, `L1009-1199`): `reversed_el_exponent_iff`,
    `reversed_el_asymptotic_rates`, `reversed_el_global_bounds`.
  - Proposition 5.2 (`\label{prop2}`, `L1204-1237`): `reversed_el_inv_memLp`.

## Formalization notes

In `arXiv:2607.05928v1`, Theorem 1.4 (`L415`) and the second sentence of Proposition 5.1
(`L1012`) print the second disjunct as `2 * β / (β - n) < p₂ < (n + β) / β`, whereas the first
sentence of Proposition 5.1 (`L1011`), its proof (`\eqref{3882}`, `L1136`), Proposition 5.2
(`L1206`), and Proposition 5.3 (`L1241`) state `2 * β / (2 * β - n) < p₂ < (n + β) / β`. For
`β > n ≥ 1`, one has `(n + β) / β < 2 * β / (β - n)`, so the literal printed interval is empty,
while `2 * β / (2 * β - n) < (n + β) / β < 2 * β / (β - n)`
(`two_mul_beta_div_two_mul_beta_sub_n_lt`). Using `2 * β / (2 * β - n) < p₂ ∧ p₂ < (n + β) / β`
therefore strictly weakens the printed disjunction and matches the intended nonempty exponent
range throughout Section 5.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_05928

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace Pointwise

/-! ### Part 1: Euclidean geometry, power inequalities, and radial norm-power integrals -/

/-- For `1 ≤ n` and `n < β`, the exponent range `(2 * β / (2 * β - n), (n + β) / β)` is
nonempty, whereas `(n + β) / β < 2 * β / (β - n)`. -/
theorem two_mul_beta_div_two_mul_beta_sub_n_lt {n : ℕ} {β : ℝ} (hn : 1 ≤ n)
    (hβ : (n : ℝ) < β) :
    2 * β / (2 * β - (n : ℝ)) < ((n : ℝ) + β) / β ∧
      ((n : ℝ) + β) / β < 2 * β / (β - (n : ℝ)) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hβ0 : 0 < β := hn0.trans hβ
  exact ⟨(div_lt_div_iff₀ (by linarith) hβ0).2 (by nlinarith),
    (div_lt_div_iff₀ hβ0 (sub_pos.2 hβ)).2 (by nlinarith)⟩

private lemma nontrivial_euc {n : ℕ} (hn : 1 ≤ n) : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  infer_instance

private lemma ae_ne_zero_euc {n : ℕ} (hn : 1 ≤ n) :
    ∀ᵐ x : EuclideanSpace ℝ (Fin n) ∂volume, x ≠ 0 := by
  have := nontrivial_euc hn; exact (volume : Measure (EuclideanSpace ℝ (Fin n))).ae_ne 0

private lemma exists_euc_norm_eq {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 ≤ r) :
    ∃ x : EuclideanSpace ℝ (Fin n), ‖x‖ = r := by
  refine ⟨EuclideanSpace.single ⟨0, by omega⟩ r, ?_⟩
  have hsq : ‖EuclideanSpace.single (⟨0, by omega⟩ : Fin n) r‖ ^ 2 = r ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_single_left]
    simp only [PiLp.single_apply, ↓reduceIte, RCLike.conj_to_real]; ring
  rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq hr]

private lemma measure_shell_pos {n : ℕ} (hn : 1 ≤ n) {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (h : R₁ < R₂) :
    0 < (volume : Measure (EuclideanSpace ℝ (Fin n))) (ball 0 R₂ \ closedBall 0 R₁) := by
  obtain ⟨x₀, hx₀⟩ := exists_euc_norm_eq hn (show 0 ≤ (R₁ + R₂) / 2 by linarith)
  refine (isOpen_ball.sdiff isClosed_closedBall).measure_pos volume ⟨x₀, ?_⟩
  simp only [Set.mem_sdiff, mem_ball, mem_closedBall, dist_zero_right, hx₀, not_le]
  exact ⟨by linarith, by linarith⟩

private lemma integrable_of_ball_and_compl {n : ℕ} (hn : 1 ≤ n) {x : EuclideanSpace ℝ (Fin n)}
    {R : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ} (hb : IntegrableOn f (ball x R) volume)
    (hc : IntegrableOn f (closedBall x R)ᶜ volume) : Integrable f volume := by
  have := nontrivial_euc hn
  rw [← integrableOn_univ, ← Set.union_compl_self (closedBall x R)]
  exact (hb.congr_set_ae (Measure.addHaar_closedBall_ae_eq_ball volume x R)).union hc

private lemma integrableOn_norm_rpow_compl {n : ℕ} (hn : 1 ≤ n) {s R : ℝ}
    (hR : 0 < R) (hs : s < -(n : ℝ)) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ s) (closedBall 0 R)ᶜ volume := by
  have := nontrivial_euc hn
  rwa [TauCeti.integrableOn_norm_rpow_compl_closedBall_iff hR, finrank_euclideanSpace_fin]

private lemma integrable_one_add_norm_rpow {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : s < -(n : ℝ)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ (1 + ‖x‖) ^ s) volume := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hs_neg : s < 0 := by linarith
  have hm : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin n) ↦ (1 + ‖x‖) ^ s) volume :=
    ((continuous_const.add continuous_norm).measurable.pow_const s).aestronglyMeasurable
  have hb : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ (1 + ‖x‖) ^ s)
      (closedBall 0 1) volume := by
    refine IntegrableOn.of_bound measure_closedBall_lt_top hm.restrict 1 ?_
    filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet] with x _
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) s)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg x]) hs_neg.le
  have hc : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ (1 + ‖x‖) ^ s)
      (closedBall 0 1)ᶜ volume := by
    refine (integrableOn_norm_rpow_compl hn zero_lt_one hs).mono' hm.restrict ?_
    filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet.compl] with x hx
    simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at hx
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) s)]
    exact Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans hx) (by linarith) hs_neg.le
  rw [← integrableOn_univ, ← Set.union_compl_self (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)]
  exact hb.union hc

private lemma rpow_between_lower {a b t : ℝ} (ha : 0 < a) (hab : a ≤ t) (htb : t ≤ b)
    (r : ℝ) : min (a ^ r) (b ^ r) ≤ t ^ r := by
  rcases le_or_gt 0 r with hr | hr
  · exact (min_le_left _ _).trans (Real.rpow_le_rpow ha.le hab hr)
  · exact (min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos (ha.trans_le hab) htb hr.le)

private lemma min_rpow_mul_le_of_sandwich {c C w val : ℝ} (hc : 0 < c) (hw : 0 < w)
    (hlo : c * w ≤ val) (hhi : val ≤ C * w) (r : ℝ) :
    min (c ^ r) (C ^ r) * w ^ r ≤ val ^ r := by
  have hval : 0 < val := (mul_pos hc hw).trans_le hlo
  have hm := rpow_between_lower hc ((le_div_iff₀ hw).2 hlo) ((div_le_iff₀ hw).2 hhi) r
  rwa [Real.div_rpow hval.le hw.le, le_div_iff₀ (Real.rpow_pos_of_pos hw r)] at hm

private lemma add_rpow_le_two_rpow_mul_add {a b γ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hγ : 0 < γ) : (a + b) ^ γ ≤ (2 : ℝ) ^ γ * (a ^ γ + b ^ γ) := by
  have h2 : (a + b) ^ γ ≤ (2 * max a b) ^ γ :=
    Real.rpow_le_rpow (by positivity) (by linarith [le_max_left a b, le_max_right a b]) hγ.le
  rw [Real.mul_rpow zero_le_two (ha.trans (le_max_left a b))] at h2
  have h3 : (max a b) ^ γ ≤ a ^ γ + b ^ γ := by
    rcases max_cases a b with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm]
    · linarith [Real.rpow_nonneg hb γ]
    · linarith [Real.rpow_nonneg ha γ]
  exact h2.trans (mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg zero_le_two γ))

/-! ### Part 2: Positive Riesz-type potential bounds and Bochner system API -/

private lemma shell_weight_pos {n : ℕ} (hn : 1 ≤ n) {γ : ℝ} (hγ : 0 < γ)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg_meas : AEStronglyMeasurable g volume)
    (hg_nn : ∀ y, 0 ≤ g y) (hg_pos : ∀ y, y ≠ 0 → 0 < g y)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀_int : Integrable (fun y ↦ ‖x₀ - y‖ ^ γ * g y) volume)
    {R : ℝ} (hR : ‖x₀‖ + 1 ≤ R) :
    IntegrableOn g (ball 0 (R + 1) \ closedBall 0 R) volume ∧
      0 < ∫ y in ball 0 (R + 1) \ closedBall 0 R, g y := by
  let S : Set (EuclideanSpace ℝ (Fin n)) := ball 0 (R + 1) \ closedBall 0 R
  have hS : MeasurableSet S := measurableSet_ball.diff isClosed_closedBall.measurableSet
  have hR0 : 0 < R := by linarith [norm_nonneg x₀]
  have hint : IntegrableOn g S volume := by
    refine hx₀_int.integrableOn.mono' hg_meas.restrict ?_
    filter_upwards [ae_restrict_mem hS] with y hy
    simp only [S, Set.mem_sdiff, mem_ball, mem_closedBall, dist_zero_right, not_le] at hy
    rw [Real.norm_of_nonneg (hg_nn y)]
    have hxy : 1 ≤ ‖x₀ - y‖ := by
      rw [norm_sub_rev]; linarith [norm_sub_norm_le y x₀, hy.2, hR]
    exact (one_mul _).symm.trans_le
      (mul_le_mul_of_nonneg_right (Real.one_le_rpow hxy hγ.le) (hg_nn y))
  refine ⟨hint, (integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall hg_nn) hint).2 ?_⟩
  have hsub : S ⊆ Function.support g := fun y hy ↦ by
    simp only [S, Set.mem_sdiff, mem_ball, mem_closedBall, dist_zero_right, not_le] at hy
    exact (hg_pos y (by rintro rfl; simp only [norm_zero] at hy; linarith)).ne'
  rw [Measure.restrict_apply' hS]
  exact (measure_shell_pos hn hR0.le (by linarith)).trans_le
    (measure_mono (subset_inter hsub Subset.rfl))

private lemma potential_lower_bound {n : ℕ} (hn : 1 ≤ n) {γ : ℝ} (hγ : 0 < γ)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg_meas : AEStronglyMeasurable g volume)
    (hg_nn : ∀ y, 0 ≤ g y) (hg_pos : ∀ y, y ≠ 0 → 0 < g y)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀_int : Integrable (fun y ↦ ‖x₀ - y‖ ^ γ * g y) volume) :
    ∃ c > 0, ∀ x : EuclideanSpace ℝ (Fin n),
      Integrable (fun y ↦ ‖x - y‖ ^ γ * g y) volume →
      c * (1 + ‖x‖) ^ γ ≤ ∫ y, ‖x - y‖ ^ γ * g y := by
  let R₀ : ℝ := ‖x₀‖ + 1
  have hR₀ : 1 ≤ R₀ := by linarith [norm_nonneg x₀]
  obtain ⟨hint₁, hpos₁⟩ := shell_weight_pos hn hγ hg_meas hg_nn hg_pos hx₀_int (le_refl R₀)
  obtain ⟨hint₂, hpos₂⟩ := shell_weight_pos hn hγ hg_meas hg_nn hg_pos hx₀_int
    (show R₀ ≤ 2 * R₀ + 3 by linarith)
  let S₁ : Set (EuclideanSpace ℝ (Fin n)) := ball 0 (R₀ + 1) \ closedBall 0 R₀
  let S₂ : Set (EuclideanSpace ℝ (Fin n)) := ball 0 (2 * R₀ + 3 + 1) \ closedBall 0 (2 * R₀ + 3)
  have hS₁ : MeasurableSet S₁ := measurableSet_ball.diff isClosed_closedBall.measurableSet
  have hS₂ : MeasurableSet S₂ := measurableSet_ball.diff isClosed_closedBall.measurableSet
  let c₁ : ℝ := (4 : ℝ) ^ (-γ) * ∫ y in S₁, g y
  let c₂ : ℝ := (2 * R₀ + 3) ^ (-γ) * ∫ y in S₂, g y
  have hc₁ : 0 < c₁ := mul_pos (Real.rpow_pos_of_pos (by positivity) _) hpos₁
  have hc₂ : 0 < c₂ := mul_pos (Real.rpow_pos_of_pos (by linarith) _) hpos₂
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, fun x hx_int ↦ ?_⟩
  have hnn : 0 ≤ᵐ[volume] fun y : EuclideanSpace ℝ (Fin n) ↦ ‖x - y‖ ^ γ * g y :=
    Eventually.of_forall fun y ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hg_nn y)
  rcases le_or_gt ‖x‖ (2 * (R₀ + 1)) with hx | hx
  · have hpt : ∫ y in S₂, g y ≤ ∫ y in S₂, ‖x - y‖ ^ γ * g y := by
      rw [show (∫ y in S₂, g y) = ∫ y in S₂, (1 : ℝ) * g y by simp]
      refine setIntegral_mono_on (hint₂.const_mul 1) hx_int.integrableOn hS₂ fun y hy ↦ ?_
      simp only [S₂, Set.mem_sdiff, mem_ball, mem_closedBall, dist_zero_right, not_le] at hy
      have hxy : 1 ≤ ‖x - y‖ := by
        rw [norm_sub_rev]; linarith [norm_sub_norm_le y x, hy.2, hx]
      exact mul_le_mul_of_nonneg_right (Real.one_le_rpow hxy hγ.le) (hg_nn y)
    calc
      min c₁ c₂ * (1 + ‖x‖) ^ γ ≤ c₂ * (2 * R₀ + 3) ^ γ :=
        mul_le_mul (min_le_right _ _)
          (Real.rpow_le_rpow (by positivity) (by linarith : 1 + ‖x‖ ≤ 2 * R₀ + 3) hγ.le)
          (Real.rpow_nonneg (by positivity) _) hc₂.le
      _ = ∫ y in S₂, g y := by
          dsimp only [c₂]
          rw [mul_right_comm, ← Real.rpow_add (by linarith : 0 < 2 * R₀ + 3), neg_add_cancel,
            Real.rpow_zero, one_mul]
      _ ≤ ∫ y, ‖x - y‖ ^ γ * g y := hpt.trans (setIntegral_le_integral hx_int hnn (s := S₂))
  · have hpt : ((2 : ℝ) ^ (-γ) * ‖x‖ ^ γ) * (∫ y in S₁, g y) ≤
        ∫ y in S₁, ‖x - y‖ ^ γ * g y := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on (hint₁.const_mul _) hx_int.integrableOn hS₁ fun y hy ↦ ?_
      simp only [S₁, Set.mem_sdiff, mem_ball, mem_closedBall, dist_zero_right, not_le] at hy
      have hxy : ‖x‖ / 2 ≤ ‖x - y‖ := by linarith [norm_sub_norm_le x y, hy.1, hx]
      have heq : (‖x‖ / 2) ^ γ = (2 : ℝ) ^ (-γ) * ‖x‖ ^ γ := by
        rw [div_eq_mul_inv, Real.mul_rpow (norm_nonneg x) (by positivity),
          Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, mul_comm]
      exact mul_le_mul_of_nonneg_right
        (heq ▸ Real.rpow_le_rpow (by positivity) hxy hγ.le) (hg_nn y)
    calc
      min c₁ c₂ * (1 + ‖x‖) ^ γ ≤ c₁ * (2 * ‖x‖) ^ γ :=
        mul_le_mul (min_le_left _ _)
          (Real.rpow_le_rpow (by positivity) (by linarith : 1 + ‖x‖ ≤ 2 * ‖x‖) hγ.le)
          (Real.rpow_nonneg (by positivity) _) hc₁.le
      _ = ((2 : ℝ) ^ (-γ) * ‖x‖ ^ γ) * ∫ y in S₁, g y := by
          dsimp only [c₁]
          rw [Real.mul_rpow zero_le_two (norm_nonneg x), show (4 : ℝ) = 2 * 2 by norm_num,
            Real.mul_rpow zero_le_two zero_le_two]
          have h2 : (2 : ℝ) ^ (-γ) * (2 : ℝ) ^ γ = 1 := by
            rw [← Real.rpow_add zero_lt_two, neg_add_cancel, Real.rpow_zero]
          calc
            (2 : ℝ) ^ (-γ) * (2 : ℝ) ^ (-γ) * (∫ y in S₁, g y) * ((2 : ℝ) ^ γ * ‖x‖ ^ γ)
              = ((2 : ℝ) ^ (-γ) * (2 : ℝ) ^ γ) *
                  ((2 : ℝ) ^ (-γ) * ‖x‖ ^ γ * ∫ y in S₁, g y) := by ring
            _ = (2 : ℝ) ^ (-γ) * ‖x‖ ^ γ * ∫ y in S₁, g y := by rw [h2, one_mul]
      _ ≤ ∫ y, ‖x - y‖ ^ γ * g y := hpt.trans (setIntegral_le_integral hx_int hnn (s := S₁))

private lemma potential_upper_bound {n : ℕ} {γ : ℝ} (hγ : 0 < γ)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg_nn : ∀ y, 0 ≤ g y)
    (hg0 : Integrable g volume) (hg1 : Integrable (fun y ↦ ‖y‖ ^ γ * g y) volume) :
    ∃ C > 0, ∀ x : EuclideanSpace ℝ (Fin n),
      Integrable (fun y ↦ ‖x - y‖ ^ γ * g y) volume ∧
        (∫ y, ‖x - y‖ ^ γ * g y) ≤ C * (1 + ‖x‖) ^ γ := by
  set J₀ : ℝ := ∫ y, g y
  set J₁ : ℝ := ∫ y, ‖y‖ ^ γ * g y
  have hJ₀ : 0 ≤ J₀ := integral_nonneg hg_nn
  have hJ₁ : 0 ≤ J₁ := integral_nonneg fun y ↦
    mul_nonneg (Real.rpow_nonneg (norm_nonneg y) _) (hg_nn y)
  refine ⟨(2 : ℝ) ^ γ * (J₀ + J₁ + 1),
    mul_pos (Real.rpow_pos_of_pos zero_lt_two _) (by linarith), fun x ↦ ?_⟩
  have hdom : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      (2 : ℝ) ^ γ * (‖x‖ ^ γ * g y + ‖y‖ ^ γ * g y)) volume :=
    ((hg0.const_mul _).add hg1).const_mul _
  have hpt : ∀ y : EuclideanSpace ℝ (Fin n),
      ‖x - y‖ ^ γ * g y ≤ (2 : ℝ) ^ γ * (‖x‖ ^ γ * g y + ‖y‖ ^ γ * g y) := fun y ↦ by
    have hsub := (Real.rpow_le_rpow (norm_nonneg _) (norm_sub_le x y) hγ.le).trans
      (add_rpow_le_two_rpow_mul_add (norm_nonneg x) (norm_nonneg y) hγ)
    exact (mul_le_mul_of_nonneg_right hsub (hg_nn y)).trans_eq (by ring)
  have hmeas :
      AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖x - y‖ ^ γ * g y) volume :=
    (((continuous_const.sub continuous_id).norm.measurable.pow_const γ).aestronglyMeasurable).mul
      hg0.aestronglyMeasurable
  have hint : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖x - y‖ ^ γ * g y) volume := by
    refine hdom.mono' hmeas (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hg_nn y))]
    exact hpt y
  refine ⟨hint, ?_⟩
  have hle := integral_mono hint hdom hpt
  rw [integral_const_mul, integral_add (hg0.const_mul _) hg1, integral_const_mul] at hle
  have h1x : 1 ≤ (1 + ‖x‖) ^ γ := Real.one_le_rpow (by linarith [norm_nonneg x]) hγ.le
  have hxx : ‖x‖ ^ γ ≤ (1 + ‖x‖) ^ γ := Real.rpow_le_rpow (norm_nonneg x) (by linarith) hγ.le
  calc
    (∫ y, ‖x - y‖ ^ γ * g y) ≤ (2 : ℝ) ^ γ * (‖x‖ ^ γ * J₀ + J₁) := hle
    _ ≤ (2 : ℝ) ^ γ * ((J₀ + J₁ + 1) * (1 + ‖x‖) ^ γ) :=
        mul_le_mul_of_nonneg_left (by nlinarith) (Real.rpow_nonneg zero_le_two _)
    _ = (2 : ℝ) ^ γ * (J₀ + J₁ + 1) * (1 + ‖x‖) ^ γ := by ring

/-- Pointwise nonnegativity of `v` for any positive entire solution `(u, v)`. -/
theorem reversed_el_v_nonneg {n : ℕ} {β p₁ p₂ : ℝ} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hsol : IsPositiveEntireSolution n β p₁ p₂ u v) (y : EuclideanSpace ℝ (Fin n)) :
    0 ≤ v y := by
  rw [isPositiveEntireSolution_def] at hsol
  rcases eq_or_ne y 0 with rfl | hy
  · simp [hsol.2.2.1]
  · exact (hsol.2.1 y hy).le

/-- Bochner integrability and pointwise integral representation of `u` for a positive entire
solution `(u, v)` of the reversed Herbst Euler–Lagrange system. -/
theorem reversed_el_u_bochner_eq {n : ℕ} {β p₁ p₂ : ℝ} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hsol : IsPositiveEntireSolution n β p₁ p₂ u v) (x : EuclideanSpace ℝ (Fin n)) :
    Integrable
        (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖x - y‖ ^ (β - (n : ℝ)) * (v y ^ (-p₂) * ‖y‖ ^ β))
        volume ∧
      u x = ∫ y : EuclideanSpace ℝ (Fin n),
        ‖x - y‖ ^ (β - (n : ℝ)) * (v y ^ (-p₂) * ‖y‖ ^ β) := by
  have hv_nn := reversed_el_v_nonneg hsol
  rw [isPositiveEntireSolution_def] at hsol
  rcases hsol with ⟨hu_pos, _, _, _, hv_loc, hu_eq, _⟩
  have hm : AEMeasurable
      (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖x - y‖ ^ (β - (n : ℝ)) * v y ^ (-p₂) * ‖y‖ ^ β)
      volume :=
    ((((continuous_const.sub continuous_id).norm.measurable.pow_const _).aemeasurable).mul
      (hv_loc.aestronglyMeasurable_univ.aemeasurable.pow_const (-p₂))).mul
      ((continuous_norm.measurable.pow_const _).aemeasurable)
  have hnn : 0 ≤ᵐ[volume] fun y : EuclideanSpace ℝ (Fin n) ↦
      ‖x - y‖ ^ (β - (n : ℝ)) * v y ^ (-p₂) * ‖y‖ ^ β :=
    Eventually.of_forall fun y ↦ mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (Real.rpow_nonneg (hv_nn y) _)) (Real.rpow_nonneg (norm_nonneg _) _)
  obtain ⟨hint, heq⟩ :=
    (ofReal_eq_lintegral_ofReal_iff_integrable (hu_pos x).le hm hnn).1 (hu_eq x)
  exact ⟨hint.congr (Eventually.of_forall fun _ ↦ mul_assoc _ _ _),
    heq.trans (integral_congr_ae (Eventually.of_forall fun _ ↦ mul_assoc _ _ _))⟩

/-- Bochner integrability and pointwise integral representation of `v` for a positive entire
solution `(u, v)` of the reversed Herbst Euler–Lagrange system. -/
theorem reversed_el_v_bochner_eq {n : ℕ} {β p₁ p₂ : ℝ} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hsol : IsPositiveEntireSolution n β p₁ p₂ u v) (x : EuclideanSpace ℝ (Fin n)) :
    Integrable
        (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖x - y‖ ^ (β - (n : ℝ)) * u y ^ (-p₁) * ‖x‖ ^ β)
        volume ∧
      v x = ‖x‖ ^ β * ∫ y : EuclideanSpace ℝ (Fin n), ‖x - y‖ ^ (β - (n : ℝ)) * u y ^ (-p₁) := by
  have hv_nn := reversed_el_v_nonneg hsol x
  rw [isPositiveEntireSolution_def] at hsol
  rcases hsol with ⟨hu_pos, _, _, hu_loc, _, _, hv_eq⟩
  have hm : AEMeasurable
      (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖x - y‖ ^ (β - (n : ℝ)) * u y ^ (-p₁) * ‖x‖ ^ β)
      volume :=
    ((((continuous_const.sub continuous_id).norm.measurable.pow_const _).aemeasurable).mul
      (hu_loc.aestronglyMeasurable_univ.aemeasurable.pow_const (-p₁))).mul aemeasurable_const
  have hnn : 0 ≤ᵐ[volume] fun y : EuclideanSpace ℝ (Fin n) ↦
      ‖x - y‖ ^ (β - (n : ℝ)) * u y ^ (-p₁) * ‖x‖ ^ β :=
    Eventually.of_forall fun y ↦ mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (Real.rpow_nonneg (hu_pos y).le _)) (Real.rpow_nonneg (norm_nonneg _) _)
  obtain ⟨hint, heq⟩ := (ofReal_eq_lintegral_ofReal_iff_integrable hv_nn hm hnn).1 (hv_eq x)
  exact ⟨hint, heq.trans (by simp_rw [mul_comm _ (‖x‖ ^ β), integral_const_mul])⟩

private lemma v_pot_integrable {n : ℕ} {β p₁ p₂ : ℝ} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hsol : IsPositiveEntireSolution n β p₁ p₂ u v) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖x - y‖ ^ (β - (n : ℝ)) * u y ^ (-p₁))
      volume := by
  have hx_pos : 0 < ‖x‖ ^ β := Real.rpow_pos_of_pos (norm_pos_iff.2 hx) _
  refine ((reversed_el_v_bochner_eq hsol x).1.const_mul (‖x‖ ^ β)⁻¹).congr
    (Eventually.of_forall fun y ↦ ?_)
  dsimp only; rw [mul_comm (‖x‖ ^ β)⁻¹, mul_assoc, mul_inv_cancel₀ hx_pos.ne', mul_one]

private lemma unconditional_lower_bounds {n : ℕ} (hn : 1 ≤ n) {β p₁ p₂ : ℝ}
    (hβ : (n : ℝ) < β) {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hsol : IsPositiveEntireSolution n β p₁ p₂ u v) :
    ∃ cu > 0, ∃ cv > 0,
      (∀ x, cu * (1 + ‖x‖) ^ (β - (n : ℝ)) ≤ u x) ∧
      (∀ x, cv * ‖x‖ ^ β * (1 + ‖x‖) ^ (β - (n : ℝ)) ≤ v x) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hβ0 : 0 < β := hn0.trans hβ
  have hβn : 0 < β - (n : ℝ) := sub_pos.2 hβ
  have hv_nn := reversed_el_v_nonneg hsol
  have hsol' := hsol
  rw [isPositiveEntireSolution_def] at hsol'
  rcases hsol' with ⟨hu_pos, hv_pos, hv0, hu_loc, hv_loc, _, _⟩
  have hg₁_meas : AEStronglyMeasurable
      (fun y : EuclideanSpace ℝ (Fin n) ↦ v y ^ (-p₂) * ‖y‖ ^ β) volume :=
    ((hv_loc.aestronglyMeasurable_univ.aemeasurable.pow_const (-p₂)).aestronglyMeasurable).mul
      ((continuous_norm.measurable.pow_const _).aestronglyMeasurable)
  obtain ⟨cu, hcu_pos, hcu⟩ := potential_lower_bound hn hβn hg₁_meas
    (fun y ↦ mul_nonneg (Real.rpow_nonneg (hv_nn y) _) (Real.rpow_nonneg (norm_nonneg y) _))
    (fun y hy ↦ mul_pos (Real.rpow_pos_of_pos (hv_pos y hy) _)
      (Real.rpow_pos_of_pos (norm_pos_iff.2 hy) _)) (reversed_el_u_bochner_eq hsol 0).1
  obtain ⟨x₀, hx₀⟩ := exists_euc_norm_eq hn zero_le_one
  have hx₀_ne : x₀ ≠ 0 := by rintro rfl; simp only [norm_zero] at hx₀; linarith
  obtain ⟨cv, hcv_pos, hcv⟩ := potential_lower_bound hn hβn
    (hu_loc.aestronglyMeasurable_univ.aemeasurable.pow_const (-p₁)).aestronglyMeasurable
    (fun y ↦ Real.rpow_nonneg (hu_pos y).le _) (fun y _ ↦ Real.rpow_pos_of_pos (hu_pos y) _)
    (v_pot_integrable hsol hx₀_ne)
  refine ⟨cu, hcu_pos, cv, hcv_pos,
    fun x ↦ (reversed_el_u_bochner_eq hsol x).2 ▸ hcu x (reversed_el_u_bochner_eq hsol x).1,
    fun x ↦ ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp [hv0, Real.zero_rpow hβ0.ne']
  · rw [(reversed_el_v_bochner_eq hsol x).2, mul_comm (‖x‖ ^ β), mul_right_comm]
    exact mul_le_mul_of_nonneg_right (hcv x (v_pot_integrable hsol hx))
      (Real.rpow_nonneg (norm_nonneg x) _)

/-! ### Part 3: Sharp asymptotic rates and exponent equivalence -/

private lemma v_upper_and_p2_bounds_of_p1 {n : ℕ} (hn : 1 ≤ n) {β p₁ p₂ : ℝ}
    (hβ : (n : ℝ) < β) {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hsol : IsPositiveEntireSolution n β p₁ p₂ u v) (hp₁ : β / (β - (n : ℝ)) < p₁) :
    2 * β / (2 * β - (n : ℝ)) < p₂ ∧ p₂ < ((n : ℝ) + β) / β ∧
      (∃ Cv > 0,
        (∀ x : EuclideanSpace ℝ (Fin n), v x ≤ Cv * ‖x‖ ^ β * (1 + ‖x‖) ^ (β - (n : ℝ))) ∧
        (∀ z : EuclideanSpace ℝ (Fin n),
          Integrable (fun y ↦ ‖z - y‖ ^ (β - (n : ℝ)) * u y ^ (-p₁)) volume ∧
            (∫ y, ‖z - y‖ ^ (β - (n : ℝ)) * u y ^ (-p₁)) ≤
              Cv * (1 + ‖z‖) ^ (β - (n : ℝ)))) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hβ0 : 0 < β := hn0.trans hβ
  have hβn : 0 < β - (n : ℝ) := sub_pos.2 hβ
  have h2βn : 0 < 2 * β - (n : ℝ) := by linarith
  have hp₁_pos : 0 < p₁ := (div_pos hβ0 hβn).trans hp₁
  have hp₁_mul : β < p₁ * (β - (n : ℝ)) := (div_lt_iff₀ hβn).1 hp₁
  obtain ⟨cu, hcu_pos, cv, hcv_pos, hcu, hcv⟩ := unconditional_lower_bounds hn hβ hsol
  have hsol' := hsol
  rw [isPositiveEntireSolution_def] at hsol'
  rcases hsol' with ⟨hu_pos, _, _, hu_loc, _, _, _⟩
  have hu_meas : AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin n) ↦ u y ^ (-p₁)) volume :=
    (hu_loc.aestronglyMeasurable_univ.aemeasurable.pow_const (-p₁)).aestronglyMeasurable
  have hu_pow_ub : ∀ y : EuclideanSpace ℝ (Fin n),
      u y ^ (-p₁) ≤ cu ^ (-p₁) * (1 + ‖y‖) ^ (-p₁ * (β - (n : ℝ))) := fun y ↦ by
    have h1y : 0 < 1 + ‖y‖ := by positivity
    have h := Real.rpow_le_rpow_of_nonpos
      (mul_pos hcu_pos (Real.rpow_pos_of_pos h1y _)) (hcu y) (neg_nonpos.2 hp₁_pos.le)
    rwa [Real.mul_rpow hcu_pos.le (Real.rpow_nonneg h1y.le _),
      ← Real.rpow_mul h1y.le, mul_comm (β - (n : ℝ)) (-p₁)] at h
  have hint_u0 : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ u y ^ (-p₁)) volume := by
    refine ((integrable_one_add_norm_rpow hn (by linarith : -p₁ * (β - (n : ℝ)) < -(n : ℝ))
      ).const_mul (cu ^ (-p₁))).mono' hu_meas (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hu_pos y).le _)]; exact hu_pow_ub y
  have hint_u1 : Integrable
      (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ (β - (n : ℝ)) * u y ^ (-p₁)) volume := by
    refine ((integrable_one_add_norm_rpow hn
      (by linarith : (1 - p₁) * (β - (n : ℝ)) < -(n : ℝ))).const_mul (cu ^ (-p₁))).mono'
      (((continuous_norm.measurable.pow_const _).aestronglyMeasurable).mul hu_meas)
      (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg y) _)
      (Real.rpow_nonneg (hu_pos y).le _))]
    have h1y : 0 < 1 + ‖y‖ := by positivity
    exact (mul_le_mul (Real.rpow_le_rpow (norm_nonneg y) (by linarith) hβn.le) (hu_pow_ub y)
      (Real.rpow_nonneg (hu_pos y).le _) (Real.rpow_nonneg h1y.le _)).trans_eq (by
        rw [mul_left_comm, ← Real.rpow_add h1y]; congr 2; ring)
  obtain ⟨Cv, hCv_pos, hCv⟩ := potential_upper_bound hβn
    (fun y ↦ Real.rpow_nonneg (hu_pos y).le _) hint_u0 hint_u1
  have hv_ub : ∀ x : EuclideanSpace ℝ (Fin n),
      v x ≤ Cv * ‖x‖ ^ β * (1 + ‖x‖) ^ (β - (n : ℝ)) := fun x ↦ by
    rw [(reversed_el_v_bochner_eq hsol x).2, mul_comm (‖x‖ ^ β), mul_right_comm]
    exact mul_le_mul_of_nonneg_right (hCv x).2 (Real.rpow_nonneg (norm_nonneg x) _)
  let C_hi : ℝ := Cv * (2 : ℝ) ^ (β - (n : ℝ))
  have hC_hi : 0 < C_hi := mul_pos hCv_pos (Real.rpow_pos_of_pos zero_lt_two _)
  have hp₂_lo : 2 * β / (2 * β - (n : ℝ)) < p₂ := by
    let m : ℝ := min (cv ^ (-p₂)) (C_hi ^ (-p₂))
    have hm_pos : 0 < m := lt_min (Real.rpow_pos_of_pos hcv_pos _) (Real.rpow_pos_of_pos hC_hi _)
    have hint_rpow : IntegrableOn
        (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ (2 * β - (n : ℝ) - p₂ * (2 * β - (n : ℝ))))
        (closedBall 0 1)ᶜ volume := by
      refine (((reversed_el_u_bochner_eq hsol 0).1.integrableOn).const_mul m⁻¹).mono'
        ((continuous_norm.measurable.pow_const _).aestronglyMeasurable).restrict ?_
      filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet.compl] with y hy
      simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at hy
      have hy_pos : 0 < ‖y‖ := zero_lt_one.trans hy
      have hv_lo : cv * ‖y‖ ^ (2 * β - (n : ℝ)) ≤ v y := by
        rw [show 2 * β - (n : ℝ) = β + (β - (n : ℝ)) by ring, Real.rpow_add hy_pos, ← mul_assoc]
        exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hy_pos.le (by linarith) hβn.le)
          (by positivity)).trans (hcv y)
      have hv_hi : v y ≤ C_hi * ‖y‖ ^ (2 * β - (n : ℝ)) := by
        refine (hv_ub y).trans ((mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) (by linarith : 1 + ‖y‖ ≤ 2 * ‖y‖) hβn.le)
          (by positivity)).trans_eq ?_)
        rw [Real.mul_rpow zero_le_two hy_pos.le,
          show Cv * ‖y‖ ^ β * ((2 : ℝ) ^ (β - (n : ℝ)) * ‖y‖ ^ (β - (n : ℝ))) =
            C_hi * (‖y‖ ^ β * ‖y‖ ^ (β - (n : ℝ))) by ring, ← Real.rpow_add hy_pos]
        congr 2; ring
      have hm_le := min_rpow_mul_le_of_sandwich hcv_pos (Real.rpow_pos_of_pos hy_pos _)
        hv_lo hv_hi (-p₂)
      rw [← Real.rpow_mul hy_pos.le] at hm_le
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hy_pos.le _), zero_sub, norm_neg]
      refine (le_inv_mul_iff₀ hm_pos).2 ?_
      rw [show 2 * β - (n : ℝ) - p₂ * (2 * β - (n : ℝ)) =
          (2 * β - (n : ℝ)) * -p₂ + (β - (n : ℝ)) + β by ring,
        Real.rpow_add hy_pos, Real.rpow_add hy_pos,
        show m * (‖y‖ ^ ((2 * β - (n : ℝ)) * -p₂) * ‖y‖ ^ (β - (n : ℝ)) * ‖y‖ ^ β) =
          ‖y‖ ^ (β - (n : ℝ)) * ((m * ‖y‖ ^ ((2 * β - (n : ℝ)) * -p₂)) * ‖y‖ ^ β) by ring]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm_le
        (Real.rpow_nonneg hy_pos.le _)) (Real.rpow_nonneg hy_pos.le _)
    have := nontrivial_euc hn
    rw [TauCeti.integrableOn_norm_rpow_compl_closedBall_iff zero_lt_one,
      finrank_euclideanSpace_fin] at hint_rpow
    rw [div_lt_iff₀ h2βn]; linarith
  have hp₂_hi : p₂ < ((n : ℝ) + β) / β := by
    let m : ℝ := (2 : ℝ) ^ (-(β - (n : ℝ))) * min (cv ^ (-p₂)) (C_hi ^ (-p₂))
    have hm_pos : 0 < m := mul_pos (Real.rpow_pos_of_pos zero_lt_two _)
      (lt_min (Real.rpow_pos_of_pos hcv_pos _) (Real.rpow_pos_of_pos hC_hi _))
    obtain ⟨x₀, hx₀⟩ := exists_euc_norm_eq hn zero_le_one
    have hint_rpow : IntegrableOn
        (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ (β - p₂ * β)) (ball 0 (1 / 2)) volume := by
      refine (((reversed_el_u_bochner_eq hsol x₀).1.integrableOn).const_mul m⁻¹).mono'
        ((continuous_norm.measurable.pow_const _).aestronglyMeasurable).restrict ?_
      filter_upwards [ae_restrict_mem measurableSet_ball,
        ae_restrict_of_ae (ae_ne_zero_euc hn)] with y hy hy0
      simp only [mem_ball, dist_zero_right] at hy
      have hy_pos : 0 < ‖y‖ := norm_pos_iff.2 hy0
      have hv_lo : cv * ‖y‖ ^ β ≤ v y :=
        ((mul_one _).symm.trans_le (mul_le_mul_of_nonneg_left
          (Real.one_le_rpow (by linarith) hβn.le) (by positivity))).trans (hcv y)
      have hv_hi : v y ≤ C_hi * ‖y‖ ^ β :=
        (hv_ub y).trans ((mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) (by linarith : 1 + ‖y‖ ≤ 2) hβn.le)
          (by positivity)).trans_eq (by dsimp [C_hi]; ring))
      have hm_le := min_rpow_mul_le_of_sandwich hcv_pos (Real.rpow_pos_of_pos hy_pos _)
        hv_lo hv_hi (-p₂)
      rw [← Real.rpow_mul hy_pos.le] at hm_le
      have h1 : (2 : ℝ) ^ (-(β - (n : ℝ))) ≤ ‖x₀ - y‖ ^ (β - (n : ℝ)) := by
        have heq : (1 / 2 : ℝ) ^ (β - (n : ℝ)) = (2 : ℝ) ^ (-(β - (n : ℝ))) := by
          rw [one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two]
        exact heq ▸ Real.rpow_le_rpow (by positivity)
          (by linarith [norm_sub_norm_le x₀ y, hx₀, hy]) hβn.le
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hy_pos.le _)]
      refine (le_inv_mul_iff₀ hm_pos).2 ?_
      rw [show β - p₂ * β = β * -p₂ + β by ring, Real.rpow_add hy_pos,
        show m * (‖y‖ ^ (β * -p₂) * ‖y‖ ^ β) = (2 : ℝ) ^ (-(β - (n : ℝ))) *
          ((min (cv ^ (-p₂)) (C_hi ^ (-p₂)) * ‖y‖ ^ (β * -p₂)) * ‖y‖ ^ β) by ring]
      exact mul_le_mul h1 (mul_le_mul_of_nonneg_right hm_le (Real.rpow_nonneg hy_pos.le _))
        (mul_nonneg (mul_nonneg (le_min (Real.rpow_nonneg hcv_pos.le _)
          (Real.rpow_nonneg hC_hi.le _)) (Real.rpow_nonneg hy_pos.le _))
          (Real.rpow_nonneg hy_pos.le _)) (Real.rpow_nonneg (norm_nonneg _) _)
    have := nontrivial_euc hn
    rw [TauCeti.integrableOn_norm_rpow_ball_iff (by positivity : (0 : ℝ) < 1 / 2),
      finrank_euclideanSpace_fin] at hint_rpow
    rw [lt_div_iff₀ hβ0]; linarith
  exact ⟨hp₂_lo, hp₂_hi, Cv, hCv_pos, hv_ub, hCv⟩

private lemma u_upper_and_p1_bound_of_p2 {n : ℕ} (hn : 1 ≤ n) {β p₁ p₂ : ℝ}
    (hβ : (n : ℝ) < β) {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hsol : IsPositiveEntireSolution n β p₁ p₂ u v)
    (hp₂_lo : 2 * β / (2 * β - (n : ℝ)) < p₂) (hp₂_hi : p₂ < ((n : ℝ) + β) / β) :
    β / (β - (n : ℝ)) < p₁ ∧
      Integrable (fun y ↦ v y ^ (-p₂) * ‖y‖ ^ β) volume ∧
      (∃ Cu > 0, ∀ x : EuclideanSpace ℝ (Fin n), u x ≤ Cu * (1 + ‖x‖) ^ (β - (n : ℝ))) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hβ0 : 0 < β := hn0.trans hβ
  have hβn : 0 < β - (n : ℝ) := sub_pos.2 hβ
  have hp₂_pos : 0 < p₂ := (div_pos (by linarith) (by linarith)).trans hp₂_lo
  obtain ⟨cu, hcu_pos, cv, hcv_pos, hcu, hcv⟩ := unconditional_lower_bounds hn hβ hsol
  have hv_nn := reversed_el_v_nonneg hsol
  have hsol' := hsol
  rw [isPositiveEntireSolution_def] at hsol'
  rcases hsol' with ⟨_, _, _, _, hv_loc, _, _⟩
  have hf_meas : AEStronglyMeasurable
      (fun y : EuclideanSpace ℝ (Fin n) ↦ v y ^ (-p₂) * ‖y‖ ^ β) volume :=
    ((hv_loc.aestronglyMeasurable_univ.aemeasurable.pow_const (-p₂)).aestronglyMeasurable).mul
      ((continuous_norm.measurable.pow_const _).aestronglyMeasurable)
  have hf_nn : ∀ y : EuclideanSpace ℝ (Fin n), 0 ≤ v y ^ (-p₂) * ‖y‖ ^ β := fun y ↦
    mul_nonneg (Real.rpow_nonneg (hv_nn y) _) (Real.rpow_nonneg (norm_nonneg y) _)
  have hint_f : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ v y ^ (-p₂) * ‖y‖ ^ β) volume := by
    have hb : IntegrableOn (fun y : EuclideanSpace ℝ (Fin n) ↦ v y ^ (-p₂) * ‖y‖ ^ β)
        (ball 0 1) volume := by
      have hexp : -(n : ℝ) < β - p₂ * β := by have := (lt_div_iff₀ hβ0).1 hp₂_hi; linarith
      rw [← finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)] at hexp
      refine ((TauCeti.integrableOn_norm_rpow_ball hexp).const_mul (cv ^ (-p₂))).mono'
        hf_meas.restrict ?_
      filter_upwards [ae_restrict_of_ae (ae_ne_zero_euc hn)] with y hy0
      have hy_pos : 0 < ‖y‖ := norm_pos_iff.2 hy0
      rw [Real.norm_of_nonneg (hf_nn y)]
      have hlo : cv * ‖y‖ ^ β ≤ v y :=
        ((mul_one _).symm.trans_le (mul_le_mul_of_nonneg_left
          (Real.one_le_rpow (by linarith) hβn.le) (by positivity))).trans (hcv y)
      have hle := Real.rpow_le_rpow_of_nonpos
        (mul_pos hcv_pos (Real.rpow_pos_of_pos hy_pos _)) hlo (neg_nonpos.2 hp₂_pos.le)
      rw [Real.mul_rpow hcv_pos.le (Real.rpow_nonneg hy_pos.le _),
        ← Real.rpow_mul hy_pos.le] at hle
      exact (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hy_pos.le _)).trans_eq
        (by rw [mul_assoc, ← Real.rpow_add hy_pos]; congr 2; ring)
    have hc : IntegrableOn (fun y : EuclideanSpace ℝ (Fin n) ↦ v y ^ (-p₂) * ‖y‖ ^ β)
        (closedBall 0 1)ᶜ volume := by
      refine ((reversed_el_u_bochner_eq hsol 0).1.integrableOn).mono' hf_meas.restrict ?_
      filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet.compl] with y hy
      simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at hy
      rw [Real.norm_of_nonneg (hf_nn y), zero_sub, norm_neg]
      exact (one_mul _).symm.trans_le
        (mul_le_mul_of_nonneg_right (Real.one_le_rpow hy.le hβn.le) (hf_nn y))
    exact integrable_of_ball_and_compl hn hb hc
  have hint_f2 : Integrable
      (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ (β - (n : ℝ)) * (v y ^ (-p₂) * ‖y‖ ^ β))
      volume :=
    (reversed_el_u_bochner_eq hsol 0).1.congr
      (Eventually.of_forall fun y ↦ by dsimp only; rw [zero_sub, norm_neg])
  obtain ⟨Cu, hCu_pos, hCu⟩ := potential_upper_bound hβn hf_nn hint_f hint_f2
  have hu_ub : ∀ x : EuclideanSpace ℝ (Fin n), u x ≤ Cu * (1 + ‖x‖) ^ (β - (n : ℝ)) :=
    fun x ↦ (reversed_el_u_bochner_eq hsol x).2 ▸ (hCu x).2
  have hp₁ : β / (β - (n : ℝ)) < p₁ := by
    let C₁ : ℝ := Cu * (2 : ℝ) ^ (β - (n : ℝ))
    have hC₁ : 0 < C₁ := mul_pos hCu_pos (Real.rpow_pos_of_pos zero_lt_two _)
    obtain ⟨x₀, hx₀⟩ := exists_euc_norm_eq hn zero_le_one
    have hx₀_ne : x₀ ≠ 0 := by rintro rfl; simp only [norm_zero] at hx₀; linarith
    let m : ℝ := (2 : ℝ) ^ (-(β - (n : ℝ))) * min (cu ^ (-p₁)) (C₁ ^ (-p₁))
    have hm_pos : 0 < m := mul_pos (Real.rpow_pos_of_pos zero_lt_two _)
      (lt_min (Real.rpow_pos_of_pos hcu_pos _) (Real.rpow_pos_of_pos hC₁ _))
    have hint_rpow : IntegrableOn
        (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ ((1 - p₁) * (β - (n : ℝ))))
        (closedBall 0 2)ᶜ volume := by
      refine (((v_pot_integrable hsol hx₀_ne).integrableOn).const_mul m⁻¹).mono'
        ((continuous_norm.measurable.pow_const _).aestronglyMeasurable).restrict ?_
      filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet.compl] with y hy
      simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at hy
      have hy_pos : 0 < ‖y‖ := zero_lt_two.trans hy
      have hu_lo : cu * ‖y‖ ^ (β - (n : ℝ)) ≤ u y :=
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hy_pos.le (by linarith) hβn.le)
          hcu_pos.le).trans (hcu y)
      have hu_hi : u y ≤ C₁ * ‖y‖ ^ (β - (n : ℝ)) :=
        (hu_ub y).trans ((mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) (by linarith : 1 + ‖y‖ ≤ 2 * ‖y‖) hβn.le)
          hCu_pos.le).trans_eq (by rw [Real.mul_rpow zero_le_two hy_pos.le]; dsimp [C₁]; ring))
      have hm_le := min_rpow_mul_le_of_sandwich hcu_pos (Real.rpow_pos_of_pos hy_pos _)
        hu_lo hu_hi (-p₁)
      rw [← Real.rpow_mul hy_pos.le] at hm_le
      have h1 : (2 : ℝ) ^ (-(β - (n : ℝ))) * ‖y‖ ^ (β - (n : ℝ)) ≤
          ‖x₀ - y‖ ^ (β - (n : ℝ)) := by
        have hxy : ‖y‖ / 2 ≤ ‖x₀ - y‖ := by
          rw [norm_sub_rev]; linarith [norm_sub_norm_le y x₀, hx₀, hy]
        have heq : (‖y‖ / 2) ^ (β - (n : ℝ)) =
            (2 : ℝ) ^ (-(β - (n : ℝ))) * ‖y‖ ^ (β - (n : ℝ)) := by
          rw [div_eq_mul_inv, Real.mul_rpow hy_pos.le (by positivity),
            Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, mul_comm]
        exact heq ▸ Real.rpow_le_rpow (by positivity) hxy hβn.le
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hy_pos.le _)]
      refine (le_inv_mul_iff₀ hm_pos).2 ?_
      rw [show (1 - p₁) * (β - (n : ℝ)) = (β - (n : ℝ)) + (β - (n : ℝ)) * -p₁ by ring,
        Real.rpow_add hy_pos,
        show m * (‖y‖ ^ (β - (n : ℝ)) * ‖y‖ ^ ((β - (n : ℝ)) * -p₁)) =
          ((2 : ℝ) ^ (-(β - (n : ℝ))) * ‖y‖ ^ (β - (n : ℝ))) *
            (min (cu ^ (-p₁)) (C₁ ^ (-p₁)) * ‖y‖ ^ ((β - (n : ℝ)) * -p₁)) by ring]
      exact mul_le_mul h1 hm_le (mul_nonneg (le_min (Real.rpow_nonneg hcu_pos.le _)
        (Real.rpow_nonneg hC₁.le _)) (Real.rpow_nonneg hy_pos.le _))
        (Real.rpow_nonneg (norm_nonneg _) _)
    have := nontrivial_euc hn
    rw [TauCeti.integrableOn_norm_rpow_compl_closedBall_iff zero_lt_two,
      finrank_euclideanSpace_fin] at hint_rpow
    rw [div_lt_iff₀ hβn]; linarith
  exact ⟨hp₁, hint_f, Cu, hCu_pos, hu_ub⟩

/-- Uniform global two-sided `(1 + ‖x‖) ^ (β - n)` and `‖x‖ ^ β * (1 + ‖x‖) ^ (β - n)` bounds
and potential integrability for positive entire solutions when `1 ≤ n`, `n < β`, and
`β / (β - n) < p₁`. -/
theorem reversed_el_global_bounds {n : ℕ} (hn : 1 ≤ n) {β p₁ p₂ : ℝ}
    (hβ : (n : ℝ) < β) {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hsol : IsPositiveEntireSolution n β p₁ p₂ u v) (hp₁ : β / (β - (n : ℝ)) < p₁) :
    ∃ cu > 0, ∃ Cu > 0, ∃ cv > 0, ∃ Cv > 0,
      (∀ x : EuclideanSpace ℝ (Fin n),
        cu * (1 + ‖x‖) ^ (β - (n : ℝ)) ≤ u x ∧ u x ≤ Cu * (1 + ‖x‖) ^ (β - (n : ℝ))) ∧
      (∀ x : EuclideanSpace ℝ (Fin n),
        cv * ‖x‖ ^ β * (1 + ‖x‖) ^ (β - (n : ℝ)) ≤ v x ∧
          v x ≤ Cv * ‖x‖ ^ β * (1 + ‖x‖) ^ (β - (n : ℝ))) ∧
      Integrable (fun y ↦ v y ^ (-p₂) * ‖y‖ ^ β) volume ∧
      (∀ z : EuclideanSpace ℝ (Fin n),
        Integrable (fun y ↦ ‖z - y‖ ^ (β - (n : ℝ)) * u y ^ (-p₁)) volume ∧
          (∫ y, ‖z - y‖ ^ (β - (n : ℝ)) * u y ^ (-p₁)) ≤
            Cv * (1 + ‖z‖) ^ (β - (n : ℝ))) := by
  obtain ⟨cu, hcu_pos, cv, hcv_pos, hcu, hcv⟩ := unconditional_lower_bounds hn hβ hsol
  obtain ⟨hp₂_lo, hp₂_hi, Cv, hCv_pos, hv_ub, hCv⟩ := v_upper_and_p2_bounds_of_p1 hn hβ hsol hp₁
  obtain ⟨_, hint_f, Cu, hCu_pos, hu_ub⟩ := u_upper_and_p1_bound_of_p2 hn hβ hsol hp₂_lo hp₂_hi
  exact ⟨cu, hcu_pos, Cu, hCu_pos, cv, hcv_pos, Cv, hCv_pos,
    fun x ↦ ⟨hcu x, hu_ub x⟩, fun x ↦ ⟨hcv x, hv_ub x⟩, hint_f, hCv⟩

/-- For any positive entire solution `(u, v)` of the reversed Herbst Euler–Lagrange system on
`ℝⁿ` (`1 ≤ n`, `n < β`), the exponent bound `β / (β - n) < p₁` is equivalent to
`2 * β / (2 * β - n) < p₂ ∧ p₂ < (n + β) / β`. -/
theorem reversed_el_exponent_iff {n : ℕ} {β p₁ p₂ : ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hn : 1 ≤ n) (hβ : (n : ℝ) < β)
    (hsol : IsPositiveEntireSolution n β p₁ p₂ u v) :
    β / (β - (n : ℝ)) < p₁ ↔
      2 * β / (2 * β - (n : ℝ)) < p₂ ∧ p₂ < ((n : ℝ) + β) / β :=
  ⟨fun hp₁ ↦ ⟨(v_upper_and_p2_bounds_of_p1 hn hβ hsol hp₁).1,
    (v_upper_and_p2_bounds_of_p1 hn hβ hsol hp₁).2.1⟩,
   fun ⟨hp₂_lo, hp₂_hi⟩ ↦ (u_upper_and_p1_bound_of_p2 hn hβ hsol hp₂_lo hp₂_hi).1⟩

/-- Equivalence of exponent conditions and sharp power-law asymptotic rates at infinity and at
the origin for positive entire solutions when `1 ≤ n` and `n < β`. -/
theorem reversed_el_asymptotic_rates {n : ℕ} {β p₁ p₂ : ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hn : 1 ≤ n) (hβ : (n : ℝ) < β)
    (hsol : IsPositiveEntireSolution n β p₁ p₂ u v) :
    (β / (β - (n : ℝ)) < p₁ ↔
      2 * β / (2 * β - (n : ℝ)) < p₂ ∧ p₂ < ((n : ℝ) + β) / β) ∧
    ((β / (β - (n : ℝ)) < p₁ ∨
        (2 * β / (2 * β - (n : ℝ)) < p₂ ∧ p₂ < ((n : ℝ) + β) / β)) →
      ∃ R > 0, ∃ δ > 0,
        ∃ c₁ > 0, ∃ C₁ > 0, ∃ c₂ > 0, ∃ C₂ > 0, ∃ c₃ > 0, ∃ C₃ > 0,
          (∀ x, R ≤ ‖x‖ →
            c₁ * ‖x‖ ^ (β - (n : ℝ)) ≤ u x ∧ u x ≤ C₁ * ‖x‖ ^ (β - (n : ℝ))) ∧
          (∀ x, R ≤ ‖x‖ →
            c₂ * ‖x‖ ^ (2 * β - (n : ℝ)) ≤ v x ∧
              v x ≤ C₂ * ‖x‖ ^ (2 * β - (n : ℝ))) ∧
          (∀ x, ‖x‖ ≤ δ →
            c₃ * ‖x‖ ^ β ≤ v x ∧ v x ≤ C₃ * ‖x‖ ^ β)) := by
  have hiff := reversed_el_exponent_iff hn hβ hsol
  refine ⟨hiff, fun hexp ↦ ?_⟩
  have hp₁ : β / (β - (n : ℝ)) < p₁ := hexp.elim id hiff.2
  have hβn : 0 < β - (n : ℝ) := sub_pos.2 hβ
  obtain ⟨cu, hcu_pos, Cu, hCu_pos, cv, hcv_pos, Cv, hCv_pos, hu_bd, hv_bd, _, _⟩ :=
    reversed_el_global_bounds hn hβ hsol hp₁
  refine ⟨1, zero_lt_one, 1, zero_lt_one,
    cu, hcu_pos, Cu * (2 : ℝ) ^ (β - (n : ℝ)), by positivity,
    cv, hcv_pos, Cv * (2 : ℝ) ^ (β - (n : ℝ)), by positivity,
    cv, hcv_pos, Cv * (2 : ℝ) ^ (β - (n : ℝ)), by positivity,
    fun x hx ↦ ⟨?_, ?_⟩, fun x hx ↦ ⟨?_, ?_⟩, fun x hx ↦ ⟨?_, ?_⟩⟩
  · exact (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg x) (by linarith) hβn.le) hcu_pos.le).trans (hu_bd x).1
  · exact (hu_bd x).2.trans ((mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by linarith : 1 + ‖x‖ ≤ 2 * ‖x‖) hβn.le)
      hCu_pos.le).trans_eq (by rw [Real.mul_rpow zero_le_two (norm_nonneg x)]; ring))
  · have hx_pos : 0 < ‖x‖ := zero_lt_one.trans_le hx
    rw [show 2 * β - (n : ℝ) = β + (β - (n : ℝ)) by ring, Real.rpow_add hx_pos, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx_pos.le (by linarith) hβn.le)
      (by positivity)).trans (hv_bd x).1
  · have hx_pos : 0 < ‖x‖ := zero_lt_one.trans_le hx
    refine (hv_bd x).2.trans ((mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by linarith : 1 + ‖x‖ ≤ 2 * ‖x‖) hβn.le)
      (by positivity)).trans_eq ?_)
    rw [Real.mul_rpow zero_le_two hx_pos.le,
      show Cv * ‖x‖ ^ β * ((2 : ℝ) ^ (β - (n : ℝ)) * ‖x‖ ^ (β - (n : ℝ))) =
        Cv * (2 : ℝ) ^ (β - (n : ℝ)) * (‖x‖ ^ β * ‖x‖ ^ (β - (n : ℝ))) by ring,
      ← Real.rpow_add hx_pos]; congr 2; ring
  · exact ((mul_one _).symm.trans_le (mul_le_mul_of_nonneg_left
      (Real.one_le_rpow (by linarith [norm_nonneg x]) hβn.le) (by positivity))).trans (hv_bd x).1
  · exact (hv_bd x).2.trans ((mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by linarith : 1 + ‖x‖ ≤ 2) hβn.le)
      (by positivity)).trans_eq (by ring))

/-- Uniform local ball bound `‖x‖ ^ β * (v y ^ (-p₂) * ‖y‖ ^ β) ≤ C * (1 + ‖x‖) ^ (β - n)` on
`ball x (‖x‖ / 2)` (`x ≠ 0`) for positive entire solutions when `1 ≤ n`, `n < β`, and
`β / (β - n) < p₁`. -/
theorem reversed_el_weight_ball_bound {n : ℕ} (hn : 1 ≤ n) {β p₁ p₂ : ℝ}
    (hβ : (n : ℝ) < β) {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hsol : IsPositiveEntireSolution n β p₁ p₂ u v) (hp₁ : β / (β - (n : ℝ)) < p₁) :
    ∃ C_B1 > 0, ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
      ∀ y ∈ ball x (‖x‖ / 2),
        ‖x‖ ^ β * (v y ^ (-p₂) * ‖y‖ ^ β) ≤ C_B1 * (1 + ‖x‖) ^ (β - (n : ℝ)) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hβ0 : 0 < β := hn0.trans hβ
  have hβn : 0 < β - (n : ℝ) := sub_pos.2 hβ
  have h2βn : 0 < 2 * β - (n : ℝ) := by linarith
  obtain ⟨hp₂_lo, hp₂_hi⟩ := (reversed_el_exponent_iff hn hβ hsol).1 hp₁
  have hp₂_pos : 0 < p₂ := (div_pos (by linarith) h2βn).trans hp₂_lo
  obtain ⟨_, _, _, _, cv, hcv_pos, _, _, _, hv_bd, _, _⟩ :=
    reversed_el_global_bounds hn hβ hsol hp₁
  let C_B1 : ℝ := cv ^ (-p₂) * (2 : ℝ) ^ (p₂ * (2 * β - (n : ℝ))) * (3 / 2 : ℝ) ^ β
  have hC_B1 : 0 < C_B1 := by positivity
  refine ⟨C_B1, hC_B1, fun x hx0 y hy ↦ ?_⟩
  rw [mem_ball, dist_eq_norm] at hy
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hy_lo : ‖x‖ / 2 ≤ ‖y‖ := by linarith [norm_sub_norm_le x y, norm_sub_rev y x]
  have hy_hi : ‖y‖ ≤ 3 / 2 * ‖x‖ := by linarith [norm_sub_norm_le y x]
  have hy_pos : 0 < ‖y‖ := (half_pos hx_pos).trans_le hy_lo
  have h1y_lo : (1 + ‖x‖) / 2 ≤ 1 + ‖y‖ := by linarith
  have hv_lo : cv * (‖x‖ / 2) ^ β * ((1 + ‖x‖) / 2) ^ (β - (n : ℝ)) ≤ v y :=
    (mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hy_lo hβ0.le)
      hcv_pos.le) (Real.rpow_le_rpow (by positivity) h1y_lo hβn.le) (by positivity)
      (by positivity)).trans (hv_bd y).1
  have hvp : v y ^ (-p₂) ≤ cv ^ (-p₂) * (2 : ℝ) ^ (p₂ * (2 * β - (n : ℝ))) *
      ‖x‖ ^ (-p₂ * β) * (1 + ‖x‖) ^ (-p₂ * (β - (n : ℝ))) := by
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) hv_lo
      (neg_nonpos.2 hp₂_pos.le)).trans_eq ?_
    have hdiv : ∀ {a γ : ℝ}, 0 < a →
        ((a / 2) ^ γ) ^ (-p₂) = (2 : ℝ) ^ (p₂ * γ) * a ^ (-p₂ * γ) := by
      intro a γ ha
      rw [← Real.rpow_mul (by positivity), div_eq_mul_inv,
        Real.mul_rpow ha.le (by positivity), Real.inv_rpow zero_le_two,
        ← Real.rpow_neg zero_le_two, mul_comm]
      congr 1 <;> congr 1 <;> ring
    rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hcv_pos.le (by positivity),
      hdiv hx_pos, hdiv (by positivity : (0 : ℝ) < 1 + ‖x‖)]
    have h2 : (2 : ℝ) ^ (p₂ * (2 * β - (n : ℝ))) =
        (2 : ℝ) ^ (p₂ * β) * (2 : ℝ) ^ (p₂ * (β - (n : ℝ))) := by
      rw [← Real.rpow_add zero_lt_two]; congr 1; ring
    rw [h2]; ring
  have hyb_hi : ‖y‖ ^ β ≤ (3 / 2 : ℝ) ^ β * ‖x‖ ^ β :=
    (Real.rpow_le_rpow hy_pos.le hy_hi hβ0.le).trans_eq (Real.mul_rpow (by positivity) hx_pos.le)
  have hprod : ‖x‖ ^ β * (v y ^ (-p₂) * ‖y‖ ^ β) ≤
      C_B1 * (‖x‖ ^ ((2 - p₂) * β) * (1 + ‖x‖) ^ (-p₂ * (β - (n : ℝ)))) := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul hvp hyb_hi (by positivity) (by positivity))
      (by positivity)).trans_eq ?_
    have hx_pow : ‖x‖ ^ β * ‖x‖ ^ (-p₂ * β) * ‖x‖ ^ β = ‖x‖ ^ ((2 - p₂) * β) := by
      rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]; congr 1; ring
    dsimp only [C_B1]; rw [← hx_pow]; ring
  have hdecay : ‖x‖ ^ ((2 - p₂) * β) * (1 + ‖x‖) ^ (-p₂ * (β - (n : ℝ))) ≤ 1 := by
    rcases le_or_gt ‖x‖ 1 with hx1 | hx1
    · have hexp_pos : 0 < (2 - p₂) * β := by have := (lt_div_iff₀ hβ0).1 hp₂_hi; linarith
      calc
        ‖x‖ ^ ((2 - p₂) * β) * (1 + ‖x‖) ^ (-p₂ * (β - (n : ℝ)))
          ≤ 1 * 1 := mul_le_mul (Real.rpow_le_one hx_pos.le hx1 hexp_pos.le)
            (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by nlinarith))
            (by positivity) zero_le_one
        _ = 1 := one_mul 1
    · have h1 : (1 + ‖x‖) ^ (-p₂ * (β - (n : ℝ))) ≤ ‖x‖ ^ (-p₂ * (β - (n : ℝ))) :=
        Real.rpow_le_rpow_of_nonpos hx_pos (by linarith) (by nlinarith)
      refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
      rw [← Real.rpow_add hx_pos]
      have hexp_neg : (2 - p₂) * β + -p₂ * (β - (n : ℝ)) < 0 := by
        have := (div_lt_iff₀ h2βn).1 hp₂_lo; linarith
      exact Real.rpow_le_one_of_one_le_of_nonpos hx1.le hexp_neg.le
  exact (hprod.trans (mul_le_mul_of_nonneg_left hdecay hC_B1.le)).trans
    (mul_le_mul_of_nonneg_left (Real.one_le_rpow (by linarith) hβn.le) hC_B1.le)

/-! ### Part 4: Negative-power $L^s$ and $L^t$ integrability -/

/-- Inverse $L^s$ and $L^t$ membership and negative-power integrability for positive entire
solutions of the reversed Herbst Euler–Lagrange system with `1 ≤ n` and `n < β`. -/
theorem reversed_el_inv_memLp {n : ℕ} {β p₁ p₂ : ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hn : 1 ≤ n) (hβ : (n : ℝ) < β)
    (hsol : IsPositiveEntireSolution n β p₁ p₂ u v)
    (hexp : β / (β - (n : ℝ)) < p₁ ∨
      (2 * β / (2 * β - (n : ℝ)) < p₂ ∧ p₂ < ((n : ℝ) + β) / β)) :
    (∀ s : ℝ, (n : ℝ) / (β - (n : ℝ)) < s →
      MemLp (fun x ↦ (u x)⁻¹) (ENNReal.ofReal s) volume ∧
        Integrable (fun x ↦ u x ^ (-s)) volume) ∧
    (∀ t : ℝ, (n : ℝ) / (2 * β - (n : ℝ)) < t → t < (n : ℝ) / β →
      MemLp (fun x ↦ (v x)⁻¹) (ENNReal.ofReal t) volume ∧
        Integrable (fun x ↦ v x ^ (-t)) volume) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hβ0 : 0 < β := hn0.trans hβ
  have hβn : 0 < β - (n : ℝ) := sub_pos.2 hβ
  have h2βn : 0 < 2 * β - (n : ℝ) := by linarith
  have hp₁ : β / (β - (n : ℝ)) < p₁ := hexp.elim id (reversed_el_exponent_iff hn hβ hsol).2
  obtain ⟨cu, hcu_pos, _, _, cv, hcv_pos, _, _, hu_bd, hv_bd, _, _⟩ :=
    reversed_el_global_bounds hn hβ hsol hp₁
  have hsol' := hsol
  rw [isPositiveEntireSolution_def] at hsol'
  rcases hsol' with ⟨hu_pos, hv_pos, _, hu_loc, hv_loc, _, _⟩
  refine ⟨fun s hs ↦ ?_, fun t ht_lo ht_hi ↦ ?_⟩
  · have hs_pos : 0 < s := (div_pos hn0 hβn).trans hs
    have hexp_s : -s * (β - (n : ℝ)) < -(n : ℝ) := by have := (div_lt_iff₀ hβn).1 hs; linarith
    have hint_us : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ u x ^ (-s)) volume := by
      refine ((integrable_one_add_norm_rpow hn hexp_s).const_mul (cu ^ (-s))).mono'
        (hu_loc.aestronglyMeasurable_univ.aemeasurable.pow_const (-s)).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (hu_pos x).le _)]
      have h1x : 0 < 1 + ‖x‖ := by positivity
      have hle := Real.rpow_le_rpow_of_nonpos
        (mul_pos hcu_pos (Real.rpow_pos_of_pos h1x _)) (hu_bd x).1 (neg_nonpos.2 hs_pos.le)
      rwa [Real.mul_rpow hcu_pos.le (Real.rpow_nonneg h1x.le _),
        ← Real.rpow_mul h1x.le, mul_comm (β - (n : ℝ)) (-s)] at hle
    refine ⟨?_, hint_us⟩
    change MemLp u⁻¹ (ENNReal.ofReal s) volume
    rw [← integrable_norm_rpow_iff
      (hu_loc.aestronglyMeasurable_univ.aemeasurable.inv).aestronglyMeasurable
      (ENNReal.ofReal_pos.2 hs_pos).ne' ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hs_pos.le]
    exact hint_us.congr (Eventually.of_forall fun x ↦ by
      dsimp only [Pi.inv_apply]
      rw [Real.norm_of_nonneg (inv_nonneg.2 (hu_pos x).le),
        Real.inv_rpow (hu_pos x).le, Real.rpow_neg (hu_pos x).le])
  · have ht_pos : 0 < t := (div_pos hn0 h2βn).trans ht_lo
    have hv_t_m : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin n) ↦ v x ^ (-t)) volume :=
      (hv_loc.aestronglyMeasurable_univ.aemeasurable.pow_const (-t)).aestronglyMeasurable
    have hint_vt : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ v x ^ (-t)) volume := by
      have hb : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ v x ^ (-t))
          (ball 0 1) volume := by
        have hexp_b : -(n : ℝ) < -t * β := by have := (lt_div_iff₀ hβ0).1 ht_hi; linarith
        rw [← finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)] at hexp_b
        refine ((TauCeti.integrableOn_norm_rpow_ball hexp_b).const_mul (cv ^ (-t))).mono'
          hv_t_m.restrict ?_
        filter_upwards [ae_restrict_of_ae (ae_ne_zero_euc hn)] with x hx0
        have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx0
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hv_pos x hx0).le _)]
        have hlo_x : cv * ‖x‖ ^ β ≤ v x :=
          ((mul_one _).symm.trans_le (mul_le_mul_of_nonneg_left
            (Real.one_le_rpow (by linarith [norm_nonneg x]) hβn.le) (by positivity))).trans
            (hv_bd x).1
        have hle := Real.rpow_le_rpow_of_nonpos
          (mul_pos hcv_pos (Real.rpow_pos_of_pos hx_pos _)) hlo_x (neg_nonpos.2 ht_pos.le)
        rwa [Real.mul_rpow hcv_pos.le (Real.rpow_nonneg hx_pos.le _),
          ← Real.rpow_mul hx_pos.le, mul_comm β (-t)] at hle
      have hc : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ v x ^ (-t))
          (closedBall 0 1)ᶜ volume := by
        have hexp_c : -t * (2 * β - (n : ℝ)) < -(n : ℝ) := by
          have := (div_lt_iff₀ h2βn).1 ht_lo; linarith
        refine ((integrableOn_norm_rpow_compl hn zero_lt_one hexp_c).const_mul
          (cv ^ (-t))).mono' hv_t_m.restrict ?_
        filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet.compl] with x hx
        simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at hx
        have hx_pos : 0 < ‖x‖ := zero_lt_one.trans hx
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hv_pos x (norm_pos_iff.1 hx_pos)).le _)]
        have hlo_x : cv * ‖x‖ ^ (2 * β - (n : ℝ)) ≤ v x := by
          rw [show 2 * β - (n : ℝ) = β + (β - (n : ℝ)) by ring, Real.rpow_add hx_pos, ← mul_assoc]
          exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx_pos.le (by linarith) hβn.le)
            (by positivity)).trans (hv_bd x).1
        have hle := Real.rpow_le_rpow_of_nonpos
          (mul_pos hcv_pos (Real.rpow_pos_of_pos hx_pos _)) hlo_x (neg_nonpos.2 ht_pos.le)
        rwa [Real.mul_rpow hcv_pos.le (Real.rpow_nonneg hx_pos.le _),
          ← Real.rpow_mul hx_pos.le, mul_comm (2 * β - (n : ℝ)) (-t)] at hle
      exact integrable_of_ball_and_compl hn hb hc
    refine ⟨?_, hint_vt⟩
    change MemLp v⁻¹ (ENNReal.ofReal t) volume
    rw [← integrable_norm_rpow_iff
      (hv_loc.aestronglyMeasurable_univ.aemeasurable.inv).aestronglyMeasurable
      (ENNReal.ofReal_pos.2 ht_pos).ne' ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal ht_pos.le]
    refine hint_vt.congr ?_
    filter_upwards [ae_ne_zero_euc hn] with x hx0
    dsimp only [Pi.inv_apply]
    rw [Real.norm_of_nonneg (inv_nonneg.2 (hv_pos x hx0).le),
      Real.inv_rpow (hv_pos x hx0).le, Real.rpow_neg (hv_pos x hx0).le]

end Papers.arxiv_2607_05928

end
