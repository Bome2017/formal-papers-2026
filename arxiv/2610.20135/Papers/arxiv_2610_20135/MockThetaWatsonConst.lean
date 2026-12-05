module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koustav Banerjee, Manosij Ghosh Dastidar,
   "Conguences for Odd Unimodal Sequences and a Problem of Bringmann And Lovejoy",
   arXiv:2610.20135v1, https://arxiv.org/abs/2610.20135v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_20135.MockThetaWatsonTheta

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Constancy of the Master Appell--Lerch Invariant `appellLerchH1`

Liouville-theorem proof that the master Appell--Lerch combination
`appellLerchH1 y Q = appellLerchF y Q * jTheta y (Q ^ 2) * jTheta (-Q * y) (Q ^ 4)`
equals the constant `2 * (Q ^ 2; Q ^ 2)_∞ ^ 5 / (Q; Q)_∞ ^ 2` for $0 < \lVert Q \rVert < 1$
away from its pole lattices.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `appellLerchH1_eq_const`: constancy of `appellLerchH1 y Q` away from its pole lattices.

## Source correspondence

Section 2 (`\label{thm:watson}`, `\eqref{W1}`, `\eqref{W2}`) of
`UnimodalcongruenceBL.tex` (`arXiv:2610.20135`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_20135

/-! ### Holomorphy of `jTheta` and Local Pole Avoidance -/

section MasterInvariantHolomorphic

private lemma differentiableOn_jTheta {q : ℂ} (hq : ‖q‖ < 1) :
    DifferentiableOn ℂ (fun a : ℂ ↦ jTheta a q) {0}ᶜ := by
  have h1 : DifferentiableOn ℂ (fun a : ℂ ↦ TauCeti.qPochhammerInf a q) {0}ᶜ :=
    (TauCeti.differentiable_qPochhammerInf_left hq).differentiableOn
  have h2 : DifferentiableOn ℂ (fun a : ℂ ↦ TauCeti.qPochhammerInf (q / a) q) {0}ᶜ := fun a ha ↦
    ((TauCeti.differentiable_qPochhammerInf_left hq _).comp a
      ((differentiableAt_const q).div differentiableAt_id ha)).differentiableWithinAt
  have heq : Set.EqOn (fun a : ℂ ↦ jTheta a q)
      (fun a : ℂ ↦ TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf a q *
        TauCeti.qPochhammerInf (q / a) q) {0}ᶜ := fun a ha ↦
    jTheta_eq_qPochhammerInf hq ha
  exact (((differentiableOn_const _).mul h1).mul h2).congr heq

private lemma jTheta_zpow_eq_zero {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (n : ℤ) :
    jTheta (q ^ n) q = 0 := by
  induction n using Int.induction_on with
  | zero => simpa using jTheta_one hq1
  | succ k ih =>
    have hpow : q ^ ((k : ℤ) + 1) = q * q ^ (k : ℤ) := by
      rw [zpow_add₀ hq0, zpow_one, mul_comm]
    rw [hpow, jTheta_shift hq0 (zpow_ne_zero _ hq0), ih, mul_zero]
  | pred k ih =>
    have hpow : q ^ (-(k : ℤ)) = q * q ^ (-(k : ℤ) - 1) := by
      rw [zpow_sub₀ hq0, zpow_one]; field_simp [hq0]
    have hsh := jTheta_shift (a := q ^ (-(k : ℤ) - 1)) hq0 (zpow_ne_zero _ hq0)
    rw [← hpow, ih] at hsh
    exact (mul_eq_zero.mp hsh.symm).resolve_left
      (neg_ne_zero.mpr (inv_ne_zero (zpow_ne_zero _ hq0)))

private noncomputable def termE (Q : ℂ) (n : ℤ) (y : ℂ) : ℂ :=
  (-1 : ℂ) ^ n * Q ^ (3 * n * (n + 1) / 2) / (1 - y * Q ^ (2 * n))

private noncomputable def termM (Q : ℂ) (n : ℤ) (y : ℂ) : ℂ :=
  (-1 : ℂ) ^ n * (Q ^ 4) ^ (3 * n * (n + 1) / 2) / (1 + Q * y * Q ^ (4 * n))

private lemma unique_pole_even {Q y : ℂ} (hQ0 : Q ≠ 0) (hQ1 : ‖Q‖ < 1)
    {n₁ n₂ : ℤ} (h1 : 1 - y * Q ^ (2 * n₁) = 0) (h2 : 1 - y * Q ^ (2 * n₂) = 0) :
    n₁ = n₂ := by
  have hQp : 0 < ‖Q‖ := norm_pos_iff.mpr hQ0
  have heq : y * Q ^ (2 * n₁) = y * Q ^ (2 * n₂) := by linear_combination h2 - h1
  have hy0 : y ≠ 0 := by rintro rfl; simp at h1
  have hpow : Q ^ (2 * n₁) = Q ^ (2 * n₂) := mul_left_cancel₀ hy0 heq
  have hnorm : ‖Q‖ ^ (2 * n₁) = ‖Q‖ ^ (2 * n₂) := by
    simpa only [norm_zpow] using congrArg norm hpow
  have hinj := (zpow_right_strictAnti₀ hQp hQ1).injective hnorm
  omega

private lemma unique_pole_odd {Q y : ℂ} (hQ0 : Q ≠ 0) (hQ1 : ‖Q‖ < 1)
    {m₁ m₂ : ℤ} (h1 : 1 + Q * y * Q ^ (4 * m₁) = 0) (h2 : 1 + Q * y * Q ^ (4 * m₂) = 0) :
    m₁ = m₂ := by
  have hQp : 0 < ‖Q‖ := norm_pos_iff.mpr hQ0
  have heq : Q * y * Q ^ (4 * m₁) = Q * y * Q ^ (4 * m₂) := by linear_combination h1 - h2
  have hy0 : Q * y ≠ 0 := by
    intro h0; rw [h0, zero_mul, add_zero] at h1; exact one_ne_zero h1
  have hpow : Q ^ (4 * m₁) = Q ^ (4 * m₂) := mul_left_cancel₀ hy0 heq
  have hnorm : ‖Q‖ ^ (4 * m₁) = ‖Q‖ ^ (4 * m₂) := by
    simpa only [norm_zpow] using congrArg norm hpow
  have hinj := (zpow_right_strictAnti₀ hQp hQ1).injective hnorm
  omega

private lemma even_odd_poles_disjoint {Q y : ℂ} (hQ0 : Q ≠ 0) (hQ1 : ‖Q‖ < 1)
    {n₀ m₀ : ℤ} (hE : 1 - y * Q ^ (2 * n₀) = 0) (hM : 1 + Q * y * Q ^ (4 * m₀) = 0) :
    False := by
  have hQp : 0 < ‖Q‖ := norm_pos_iff.mpr hQ0
  have h1 : ‖y * Q ^ (2 * n₀)‖ = 1 := by rw [← sub_eq_zero.mp hE, norm_one]
  have h2 : ‖Q * y * Q ^ (4 * m₀)‖ = 1 := by
    rw [eq_neg_of_add_eq_zero_right hM, norm_neg, norm_one]
  rw [norm_mul, norm_zpow] at h1
  rw [norm_mul, norm_mul, norm_zpow] at h2
  have hy_norm : ‖y‖ ≠ 0 := by
    intro h0; rw [h0, zero_mul] at h1; exact zero_ne_one h1
  have hQpow : ‖Q‖ ^ (2 * n₀) = ‖Q‖ ^ (4 * m₀ + 1) := by
    rw [zpow_add₀ hQp.ne', zpow_one]
    exact mul_left_cancel₀ hy_norm (by linear_combination h1 - h2)
  have hinj := (zpow_right_strictAnti₀ hQp hQ1).injective hQpow
  omega

private lemma exists_ball_avoiding_geom_poles {a q y₀ : ℂ} (ha0 : a ≠ 0) (hq0 : q ≠ 0)
    (hq1 : ‖q‖ < 1) (hy₀ : y₀ ≠ 0) (S : Finset ℤ)
    (havoid : ∀ n : ℤ, n ∉ S → 1 - a * y₀ * q ^ n ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ε < ‖y₀‖ ∧ ∃ c : ℝ, 0 < c ∧
      ∀ y ∈ Metric.ball y₀ ε, ∀ n : ℤ, n ∉ S → c ≤ ‖1 - a * y * q ^ n‖ := by
  have hap : 0 < ‖a‖ := norm_pos_iff.mpr ha0
  have hy₀p : 0 < ‖y₀‖ := norm_pos_iff.mpr hy₀
  let r_max : ℝ := 2 * ‖y₀‖
  let r_min : ℝ := ‖y₀‖ / 2
  have hlim_pos : Filter.Tendsto (fun k : ℕ ↦ (‖a‖ * r_max) * ‖q‖ ^ k) Filter.atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq1)
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
    (hlim_pos.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  have hlim_neg : Filter.Tendsto (fun k : ℕ ↦ ‖q‖ ^ (k + 1)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq1).comp
      (Filter.tendsto_add_atTop_nat 1)
  have htar_pos : 0 < ‖a‖ * r_min / 2 := by dsimp [r_min]; positivity
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp (hlim_neg.eventually (Iic_mem_nhds htar_pos))
  let I : Finset ℤ := Finset.Icc (-(N₂ : ℤ) - 1) (N₁ : ℤ)
  let I' : Finset ℤ := I \ S
  have hpos_fin : ∀ n ∈ I', 0 < ‖1 - a * y₀ * q ^ n‖ := fun n hn ↦
    norm_pos_iff.mpr (havoid n (Finset.mem_sdiff.mp hn).2)
  let min₀ : ℝ := if hI : I'.Nonempty then
    (I'.image fun n ↦ ‖1 - a * y₀ * q ^ n‖).min' (hI.image _) else 1
  have hmin₀_pos : 0 < min₀ := by
    dsimp [min₀]; split_ifs with hI
    · rw [Finset.lt_min'_iff]; intro x hx
      rcases Finset.mem_image.mp hx with ⟨n, hn, rfl⟩; exact hpos_fin n hn
    · exact zero_lt_one
  have hmin₀_le : ∀ n ∈ I', min₀ ≤ ‖1 - a * y₀ * q ^ n‖ := fun n hn ↦ by
    dsimp [min₀]; split_ifs with hI
    · exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hn)
    · exact absurd ⟨n, hn⟩ hI
  let q_max : ℝ := if hI : I'.Nonempty then
    (I'.image fun n ↦ ‖a * q ^ n‖).max' (hI.image _) else 1
  have hq_max_pos : 0 < q_max := by
    dsimp [q_max]; split_ifs with hI
    · obtain ⟨n, hn⟩ := hI
      exact (norm_pos_iff.mpr (mul_ne_zero ha0 (zpow_ne_zero n hq0))).trans_le
        (Finset.le_max' (I'.image fun k ↦ ‖a * q ^ k‖) ‖a * q ^ n‖
          (Finset.mem_image_of_mem (fun k ↦ ‖a * q ^ k‖) hn))
    · exact zero_lt_one
  have hq_max_le : ∀ n ∈ I', ‖a * q ^ n‖ ≤ q_max := fun n hn ↦ by
    dsimp [q_max]; split_ifs with hI
    · exact Finset.le_max' (I'.image fun k ↦ ‖a * q ^ k‖) ‖a * q ^ n‖
        (Finset.mem_image_of_mem (fun k ↦ ‖a * q ^ k‖) hn)
    · exact absurd ⟨n, hn⟩ hI
  let ε : ℝ := min (‖y₀‖ / 2) (min₀ / (2 * q_max))
  have hε_pos : 0 < ε := lt_min (half_pos hy₀p) (div_pos hmin₀_pos (by positivity))
  have hε_lt : ε < ‖y₀‖ := (min_le_left _ _).trans_lt (half_lt_self hy₀p)
  let c : ℝ := min (1 / 2) (min₀ / 2)
  have hc_pos : 0 < c := by dsimp [c]; positivity
  refine ⟨ε, hε_pos, hε_lt, c, hc_pos, fun y hy n hn ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hy
  have hy_upper : ‖y‖ ≤ r_max := by
    have h1 : ‖y‖ ≤ ‖y₀‖ + ‖y - y₀‖ := norm_le_insert' y y₀
    have h2 : ε ≤ ‖y₀‖ / 2 := min_le_left _ _
    dsimp [r_max]; linarith
  have hy_lower : r_min ≤ ‖y‖ := by
    have h1 : ‖y₀‖ ≤ ‖y‖ + ‖y - y₀‖ := by simpa [norm_sub_rev] using norm_le_insert' y₀ y
    have h2 : ε ≤ ‖y₀‖ / 2 := min_le_left _ _
    dsimp [r_min]; linarith
  by_cases hnI : n ∈ I'
  · have htri : ‖1 - a * y₀ * q ^ n‖ ≤ ‖1 - a * y * q ^ n‖ + ‖(y - y₀) * (a * q ^ n)‖ := by
      have heq : 1 - a * y₀ * q ^ n = (1 - a * y * q ^ n) + (y - y₀) * (a * q ^ n) := by ring
      rw [heq]; exact norm_add_le _ _
    have hpert : ‖(y - y₀) * (a * q ^ n)‖ ≤ min₀ / 2 := by
      rw [norm_mul]
      calc ‖y - y₀‖ * ‖a * q ^ n‖
          ≤ ε * q_max := mul_le_mul hy.le (hq_max_le n hnI) (norm_nonneg _) hε_pos.le
        _ ≤ (min₀ / (2 * q_max)) * q_max :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hq_max_pos.le
        _ = min₀ / 2 := by field_simp [hq_max_pos.ne']
    exact (min_le_right _ _).trans (by linarith [hmin₀_le n hnI])
  · have hn_not_I : n ∉ I := fun h ↦ hnI (Finset.mem_sdiff.mpr ⟨h, hn⟩)
    simp only [I, Finset.mem_Icc, not_and_or, not_le] at hn_not_I
    rcases hn_not_I with hn_lt | hn_gt
    · have hk : N₂ ≤ (-n - 1).toNat := by omega
      have hq_small : ‖q ^ (-n)‖ ≤ ‖a‖ * r_min / 2 := by
        have hexp : -n = (((-n - 1).toNat + 1 : ℕ) : ℤ) := by
          have : ((-n - 1).toNat : ℤ) = -n - 1 := Int.toNat_of_nonneg (by omega)
          omega
        rw [hexp, norm_zpow, zpow_natCast]; exact hN₂ _ hk
      have hq_pos : 0 < ‖q ^ (-n)‖ := norm_pos_iff.mpr (zpow_ne_zero _ hq0)
      have hq_inv : ‖q ^ n‖ = ‖q ^ (-n)‖⁻¹ := by
        have hinv : q ^ n = (q ^ (-n))⁻¹ := by rw [← zpow_neg, neg_neg]
        rw [hinv, norm_inv]
      have har_pos : 0 < ‖a‖ * r_min := by dsimp [r_min]; positivity
      have hb1 : 2 / (‖a‖ * r_min) ≤ ‖q ^ n‖ := by
        rw [hq_inv, ← one_div, div_le_div_iff₀ har_pos hq_pos]; linarith
      have htri : ‖a * y * q ^ n‖ ≤ ‖1 - a * y * q ^ n‖ + 1 := by
        have heq : a * y * q ^ n = (1 : ℂ) - (1 - a * y * q ^ n) := by ring
        calc ‖a * y * q ^ n‖ = ‖(1 : ℂ) - (1 - a * y * q ^ n)‖ := by rw [← heq]
          _ ≤ ‖(1 : ℂ)‖ + ‖1 - a * y * q ^ n‖ := norm_sub_le _ _
          _ = ‖1 - a * y * q ^ n‖ + 1 := by rw [norm_one]; ring
      have hprod : 2 ≤ ‖a * y * q ^ n‖ := by
        rw [norm_mul, norm_mul]
        calc (2 : ℝ) = (‖a‖ * r_min) * (2 / (‖a‖ * r_min)) := (mul_div_cancel₀ 2 har_pos.ne').symm
          _ ≤ (‖a‖ * ‖y‖) * ‖q ^ n‖ :=
              mul_le_mul (mul_le_mul_of_nonneg_left hy_lower hap.le) hb1
                (by positivity) (by positivity)
      exact (min_le_left _ _).trans (by linarith)
    · have hk : N₁ ≤ n.toNat := by omega
      have hq_small : (‖a‖ * r_max) * ‖q ^ n‖ ≤ 1 / 2 := by
        have hexp : n = ((n.toNat : ℕ) : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
        rw [hexp, norm_zpow, zpow_natCast]; exact hN₁ _ hk
      have htri : (1 : ℝ) ≤ ‖1 - a * y * q ^ n‖ + ‖a * y * q ^ n‖ := by
        have heq : (1 : ℂ) = (1 - a * y * q ^ n) + a * y * q ^ n := by ring
        calc (1 : ℝ) = ‖(1 : ℂ)‖ := norm_one.symm
          _ = ‖(1 - a * y * q ^ n) + a * y * q ^ n‖ := congrArg norm heq
          _ ≤ ‖1 - a * y * q ^ n‖ + ‖a * y * q ^ n‖ := norm_add_le _ _
      have hprod : ‖a * y * q ^ n‖ ≤ 1 / 2 := by
        rw [norm_mul, norm_mul]
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy_upper hap.le)
          (norm_nonneg _)).trans hq_small
      exact (min_le_left _ _).trans (by linarith)

private lemma exists_ball_avoiding_even {Q y₀ : ℂ} (hQ0 : Q ≠ 0) (hQ1 : ‖Q‖ < 1)
    (hy₀ : y₀ ≠ 0) (S : Finset ℤ) (havoid : ∀ n : ℤ, n ∉ S → 1 - y₀ * Q ^ (2 * n) ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ε < ‖y₀‖ ∧ ∃ c : ℝ, 0 < c ∧
      ∀ y ∈ Metric.ball y₀ ε, ∀ n : ℤ, n ∉ S → c ≤ ‖1 - y * Q ^ (2 * n)‖ := by
  have hQ2_1 : ‖Q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg Q) hQ1 (by norm_num)
  have hpow : ∀ n : ℤ, (Q ^ 2) ^ n = Q ^ (2 * n) := fun n ↦ by
    rw [← zpow_natCast Q 2, ← zpow_mul]; rfl
  simpa [hpow] using exists_ball_avoiding_geom_poles one_ne_zero (pow_ne_zero 2 hQ0) hQ2_1 hy₀ S
    (fun n hn ↦ by simpa [hpow] using havoid n hn)

private lemma exists_ball_avoiding_odd {Q y₀ : ℂ} (hQ0 : Q ≠ 0) (hQ1 : ‖Q‖ < 1)
    (hy₀ : y₀ ≠ 0) (S : Finset ℤ) (havoid : ∀ m : ℤ, m ∉ S → 1 + Q * y₀ * Q ^ (4 * m) ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ε < ‖y₀‖ ∧ ∃ c : ℝ, 0 < c ∧
      ∀ y ∈ Metric.ball y₀ ε, ∀ m : ℤ, m ∉ S → c ≤ ‖1 + Q * y * Q ^ (4 * m)‖ := by
  have hQ4_1 : ‖Q ^ 4‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg Q) hQ1 (by norm_num)
  have hpow : ∀ m : ℤ, (Q ^ 4) ^ m = Q ^ (4 * m) := fun m ↦ by
    rw [← zpow_natCast Q 4, ← zpow_mul]; rfl
  simpa [hpow, neg_mul, sub_neg_eq_add] using
    exists_ball_avoiding_geom_poles (neg_ne_zero.mpr hQ0) (pow_ne_zero 4 hQ0) hQ4_1 hy₀ S
      (fun m hm ↦ by simpa [hpow, neg_mul, sub_neg_eq_add] using havoid m hm)

private lemma exists_ball_avoiding_both {Q y₀ : ℂ} (hQ0 : Q ≠ 0) (hQ1 : ‖Q‖ < 1)
    (hy₀ : y₀ ≠ 0) (SE SM : Finset ℤ)
    (hE : ∀ n ∉ SE, 1 - y₀ * Q ^ (2 * n) ≠ 0) (hM : ∀ m ∉ SM, 1 + Q * y₀ * Q ^ (4 * m) ≠ 0) :
    ∃ ε c₁ c₂ : ℝ, 0 < ε ∧ ε < ‖y₀‖ ∧ 0 < c₁ ∧ 0 < c₂ ∧
      (∀ y ∈ Metric.ball y₀ ε, ∀ n ∉ SE, c₁ ≤ ‖1 - y * Q ^ (2 * n)‖) ∧
      (∀ y ∈ Metric.ball y₀ ε, ∀ m ∉ SM, c₂ ≤ ‖1 + Q * y * Q ^ (4 * m)‖) := by
  obtain ⟨ε₁, hε₁p, hε₁lt, c₁, hc₁p, hdenE⟩ := exists_ball_avoiding_even hQ0 hQ1 hy₀ SE hE
  obtain ⟨ε₂, hε₂p, _, c₂, hc₂p, hdenM⟩ := exists_ball_avoiding_odd hQ0 hQ1 hy₀ SM hM
  exact ⟨min ε₁ ε₂, c₁, c₂, lt_min hε₁p hε₂p, (min_le_left _ _).trans_lt hε₁lt, hc₁p, hc₂p,
    fun y hy n hn ↦ hdenE y (Metric.ball_subset_ball (min_le_left _ _) hy) n hn,
    fun y hy m hm ↦ hdenM y (Metric.ball_subset_ball (min_le_right _ _) hy) m hm⟩

/-! ### Uniform Convergence and Holomorphy of Regularized Series -/

private lemma differentiableOn_tsum_geom_avoiding {r a q y₀ : ℂ} (hr0 : r ≠ 0) (hr1 : ‖r‖ < 1)
    {ε c : ℝ} (hc : 0 < c) (S : Finset ℤ)
    (hden : ∀ y ∈ Metric.ball y₀ ε, ∀ n : ℤ, n ∉ S → c ≤ ‖1 - a * y * q ^ n‖) :
    DifferentiableOn ℂ
      (fun y ↦ ∑' n : ℤ, if n ∈ S then 0 else
        (-1 : ℂ) ^ n * r ^ (3 * n * (n + 1) / 2) / (1 - a * y * q ^ n))
      (Metric.ball y₀ ε) := by
  let u : ℤ → ℝ := fun n ↦ ‖r‖ ^ (3 * n * (n + 1) / 2) / c
  have hu : Summable u :=
    ((appellLerchA3_summable hr0 hr1 (x := (0 : ℂ)) (by simp)).norm.div_const c).congr
      fun n ↦ by simp [u]
  have hbound : ∀ n : ℤ, ∀ y ∈ Metric.ball y₀ ε,
      ‖if n ∈ S then (0 : ℂ) else
        (-1 : ℂ) ^ n * r ^ (3 * n * (n + 1) / 2) / (1 - a * y * q ^ n)‖ ≤ u n := by
    intro n y hy
    by_cases hn : n ∈ S
    · simp only [hn, ↓reduceIte, norm_zero, u]; positivity
    · simp only [hn, ↓reduceIte, norm_div, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow,
        one_mul, u]
      exact div_le_div_of_nonneg_left (by positivity) hc (hden y hy n hn)
  refine (tendstoUniformlyOn_tsum hu hbound).tendstoLocallyUniformlyOn.differentiableOn
    (Filter.Eventually.of_forall fun t ↦ DifferentiableOn.fun_sum fun n _ ↦ ?_) Metric.isOpen_ball
  by_cases hn : n ∈ S
  · simp only [hn, ↓reduceIte]; exact differentiableOn_const 0
  · simp only [hn, ↓reduceIte]
    exact (differentiableOn_const _).div
      ((differentiableOn_const (1 : ℂ)).sub
        (((differentiableOn_const a).mul differentiableOn_id).mul (differentiableOn_const _)))
      fun y hy ↦ norm_pos_iff.mp (hc.trans_le (hden y hy n hn))

private lemma differentiableOn_tsum_termE_avoiding {Q y₀ : ℂ} (hQ0 : Q ≠ 0) (hQ1 : ‖Q‖ < 1)
    {ε c : ℝ} (hc : 0 < c) (S : Finset ℤ)
    (hden : ∀ y ∈ Metric.ball y₀ ε, ∀ n : ℤ, n ∉ S → c ≤ ‖1 - y * Q ^ (2 * n)‖) :
    DifferentiableOn ℂ (fun y ↦ ∑' n : ℤ, if n ∈ S then 0 else termE Q n y)
      (Metric.ball y₀ ε) := by
  have hpow : ∀ n : ℤ, (Q ^ 2) ^ n = Q ^ (2 * n) := fun n ↦ by
    rw [← zpow_natCast Q 2, ← zpow_mul]; rfl
  refine (differentiableOn_tsum_geom_avoiding (a := 1) (q := Q ^ 2) hQ0 hQ1 hc S
    (fun y hy n hn ↦ by simpa [hpow] using hden y hy n hn)).congr fun y _ ↦
      tsum_congr fun n ↦ by by_cases hn : n ∈ S <;> simp [hn, termE, hpow]

private lemma differentiableOn_tsum_termM_avoiding {Q y₀ : ℂ} (hQ0 : Q ≠ 0) (hQ1 : ‖Q‖ < 1)
    {ε c : ℝ} (hc : 0 < c) (S : Finset ℤ)
    (hden : ∀ y ∈ Metric.ball y₀ ε, ∀ m : ℤ, m ∉ S → c ≤ ‖1 + Q * y * Q ^ (4 * m)‖) :
    DifferentiableOn ℂ (fun y ↦ ∑' m : ℤ, if m ∈ S then 0 else termM Q m y)
      (Metric.ball y₀ ε) := by
  have hQ4_1 : ‖Q ^ 4‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg Q) hQ1 (by norm_num)
  have hpow : ∀ m : ℤ, (Q ^ 4) ^ m = Q ^ (4 * m) := fun m ↦ by
    rw [← zpow_natCast Q 4, ← zpow_mul]; rfl
  refine (differentiableOn_tsum_geom_avoiding (a := -Q) (q := Q ^ 4) (pow_ne_zero 4 hQ0) hQ4_1 hc S
    (fun y hy m hm ↦ by simpa [hpow, neg_mul, sub_neg_eq_add] using hden y hy m hm)).congr
      fun y _ ↦ tsum_congr fun m ↦ by by_cases hm : m ∈ S <;> simp [hm, termM, hpow, sub_neg_eq_add]

/-! ### Removable-Singularity Extension `H1Tilde` -/

private noncomputable def H1Tilde (Q y : ℂ) : ℂ := by
  classical
  exact if hE : ∃ n₀ : ℤ, 1 - y * Q ^ (2 * n₀) = 0 then
    let n₀ := hE.choose
    (2 / TauCeti.qPochhammerInf Q Q) *
      ((-1 : ℂ) ^ n₀ * Q ^ (3 * n₀ * (n₀ + 1) / 2) * (-Q ^ (-(2 * n₀))) *
        deriv (fun u ↦ jTheta u (Q ^ 2)) y) *
      jTheta (-Q * y) (Q ^ 4)
  else if hM : ∃ m₀ : ℤ, 1 + Q * y * Q ^ (4 * m₀) = 0 then
    let m₀ := hM.choose
    (2 * Q / TauCeti.qPochhammerInf (Q ^ 4) (Q ^ 4)) *
      ((-1 : ℂ) ^ m₀ * (Q ^ 4) ^ (3 * m₀ * (m₀ + 1) / 2) * Q ^ (-(4 * m₀ + 1)) *
        deriv (fun u ↦ jTheta (-Q * u) (Q ^ 4)) y) *
      jTheta y (Q ^ 2)
  else
    appellLerchH1 y Q

private lemma H1Tilde_eq_appellLerchH1 {Q y : ℂ}
    (hyE : ∀ n : ℤ, 1 - y * Q ^ (2 * n) ≠ 0)
    (hyM : ∀ m : ℤ, 1 + Q * y * Q ^ (4 * m) ≠ 0) :
    H1Tilde Q y = appellLerchH1 y Q := by
  dsimp only [H1Tilde]
  split_ifs with h1 h2
  · obtain ⟨n₀, hn₀⟩ := h1; exact absurd hn₀ (hyE n₀)
  · obtain ⟨m₀, hm₀⟩ := h2; exact absurd hm₀ (hyM m₀)
  · rfl

private lemma appellLerchH1_eq_termE_termM {Q y : ℂ} :
    appellLerchH1 y Q =
      ((2 / TauCeti.qPochhammerInf Q Q) * (∑' n : ℤ, termE Q n y) +
        (2 * Q / TauCeti.qPochhammerInf (Q ^ 4) (Q ^ 4)) * (∑' m : ℤ, termM Q m y)) *
      jTheta y (Q ^ 2) * jTheta (-Q * y) (Q ^ 4) := by
  have hM : appellLerchA3 (-Q * y) (Q ^ 4) = ∑' m : ℤ, termM Q m y := by
    rw [appellLerchA3_def]
    refine tsum_congr fun m ↦ ?_
    have hpow : (Q ^ 4) ^ m = Q ^ (4 * m) := by
      rw [← zpow_natCast Q 4, ← zpow_mul]; rfl
    simp only [termM, hpow, neg_mul, sub_neg_eq_add]
  rw [appellLerchH1_def, appellLerchF_def, appellLerchE_def, appellLerchM3_def, hM]
  simp only [termE]; ring

private lemma differentiableAt_H1Tilde {Q y₀ : ℂ} (hQ0 : Q ≠ 0) (hQ1 : ‖Q‖ < 1) (hy₀ : y₀ ≠ 0) :
    DifferentiableAt ℂ (H1Tilde Q) y₀ := by
  have hQ2_1 : ‖Q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg Q) hQ1 (by norm_num)
  have hQ4_1 : ‖Q ^ 4‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg Q) hQ1 (by norm_num)
  have hBall_compl : ∀ ε : ℝ, ε < ‖y₀‖ → Metric.ball y₀ ε ⊆ ({0}ᶜ : Set ℂ) := fun ε hε y hy h0 ↦ by
    subst h0; rw [Metric.mem_ball, dist_zero_left] at hy; linarith
  have hDiffTheta2 : ∀ ε : ℝ, ε < ‖y₀‖ →
      DifferentiableOn ℂ (fun y ↦ jTheta y (Q ^ 2)) (Metric.ball y₀ ε) := fun ε hε ↦
    (differentiableOn_jTheta hQ2_1).mono (hBall_compl ε hε)
  have hDiffTheta4 : ∀ ε : ℝ, ε < ‖y₀‖ →
      DifferentiableOn ℂ (fun y ↦ jTheta (-Q * y) (Q ^ 4)) (Metric.ball y₀ ε) := fun ε hε ↦
    (differentiableOn_jTheta hQ4_1).comp ((differentiableOn_const (-Q)).mul differentiableOn_id)
      fun y hy ↦ mul_ne_zero (neg_ne_zero.mpr hQ0) (hBall_compl ε hε hy)
  by_cases hE : ∃ n₀ : ℤ, 1 - y₀ * Q ^ (2 * n₀) = 0
  · obtain ⟨n₀, hn₀⟩ := hE
    obtain ⟨ε, c₁, c₂, hεp, hεlt, hc₁p, hc₂p, hdenE', hdenM'⟩ :=
      exists_ball_avoiding_both hQ0 hQ1 hy₀ {n₀} ∅
        (fun n hn h ↦ Finset.notMem_singleton.mp hn (unique_pole_even hQ0 hQ1 h hn₀))
        (fun m _ h ↦ even_odd_poles_disjoint hQ0 hQ1 hn₀ h)
    have hTheta2_zero : jTheta y₀ (Q ^ 2) = 0 := by
      have hy_eq : y₀ = (Q ^ 2) ^ (-n₀) := by
        rw [← zpow_natCast Q 2, ← zpow_mul, show ((2 : ℕ) : ℤ) * (-n₀) = -(2 * n₀) by ring,
          zpow_neg]
        exact eq_inv_of_mul_eq_one_left (sub_eq_zero.mp hn₀).symm
      rw [hy_eq]; exact jTheta_zpow_eq_zero (pow_ne_zero 2 hQ0) hQ2_1 (-n₀)
    let G : ℂ → ℂ := fun y ↦
      (((2 / TauCeti.qPochhammerInf Q Q) *
          (∑' n : ℤ, if n ∈ ({n₀} : Finset ℤ) then 0 else termE Q n y) +
        (2 * Q / TauCeti.qPochhammerInf (Q ^ 4) (Q ^ 4)) *
          (∑' m : ℤ, if m ∈ (∅ : Finset ℤ) then 0 else termM Q m y)) * jTheta y (Q ^ 2) +
       (2 / TauCeti.qPochhammerInf Q Q) *
         ((-1 : ℂ) ^ n₀ * Q ^ (3 * n₀ * (n₀ + 1) / 2) * (-Q ^ (-(2 * n₀))) *
           dslope (fun u ↦ jTheta u (Q ^ 2)) y₀ y)) * jTheta (-Q * y) (Q ^ 4)
    have hG_diff : DifferentiableOn ℂ G (Metric.ball y₀ ε) :=
      (((((differentiableOn_const _).mul
            (differentiableOn_tsum_termE_avoiding hQ0 hQ1 hc₁p {n₀} hdenE')).add
          ((differentiableOn_const _).mul
            (differentiableOn_tsum_termM_avoiding hQ0 hQ1 hc₂p ∅ hdenM'))).mul
        (hDiffTheta2 ε hεlt)).add
        ((differentiableOn_const _).mul ((differentiableOn_const _).mul
          ((Complex.differentiableOn_dslope (Metric.ball_mem_nhds y₀ hεp)).mpr
            (hDiffTheta2 ε hεlt))))).mul (hDiffTheta4 ε hεlt)
    have heq : Set.EqOn (H1Tilde Q) G (Metric.ball y₀ ε) := fun y hy ↦ by
      by_cases hyy : y = y₀
      · subst hyy; dsimp only [H1Tilde, G]
        split_ifs with hex
        · rw [unique_pole_even hQ0 hQ1 hex.choose_spec hn₀, hTheta2_zero, mul_zero, zero_add,
            dslope_same]
        · exact absurd ⟨n₀, hn₀⟩ hex
        · exact absurd ⟨n₀, hn₀⟩ hex
      · have hyE : ∀ n : ℤ, 1 - y * Q ^ (2 * n) ≠ 0 := fun n ↦ by
          by_cases hn : n = n₀
          · subst hn; intro h
            have hsub : (y - y₀) * Q ^ (2 * n) = 0 := by linear_combination hn₀ - h
            exact (mul_eq_zero.mp hsub).elim (fun h0 ↦ hyy (sub_eq_zero.mp h0)) (zpow_ne_zero _ hQ0)
          · exact norm_pos_iff.mp (hc₁p.trans_le (hdenE' y hy n (Finset.notMem_singleton.mpr hn)))
        have hyM : ∀ m : ℤ, 1 + Q * y * Q ^ (4 * m) ≠ 0 := fun m ↦
          norm_pos_iff.mp (hc₂p.trans_le (hdenM' y hy m (Finset.notMem_empty m)))
        rw [H1Tilde_eq_appellLerchH1 hyE hyM, appellLerchH1_eq_termE_termM]
        have hsumE : Summable (fun n : ℤ ↦ termE Q n y) := appellLerchE_summable hQ0 hQ1 hyE
        have hsplitE : (∑' n : ℤ, termE Q n y) =
            termE Q n₀ y + ∑' n : ℤ, if n ∈ ({n₀} : Finset ℤ) then 0 else termE Q n y := by
          simpa only [Finset.mem_singleton] using hsumE.tsum_eq_add_tsum_ite n₀
        have hsl : termE Q n₀ y * jTheta y (Q ^ 2) =
            (-1 : ℂ) ^ n₀ * Q ^ (3 * n₀ * (n₀ + 1) / 2) * (-Q ^ (-(2 * n₀))) *
              dslope (fun u ↦ jTheta u (Q ^ 2)) y₀ y := by
          have hden0 : 1 - y * Q ^ (2 * n₀) = -(y - y₀) * Q ^ (2 * n₀) := by linear_combination hn₀
          rw [termE, hden0, dslope_of_ne _ hyy, slope_def_field, hTheta2_zero, sub_zero, zpow_neg]
          field_simp [sub_ne_zero.mpr hyy, zpow_ne_zero (2 * n₀) hQ0]
        dsimp only [G]
        rw [tsum_congr (fun m ↦ by simp : ∀ m : ℤ, (if m ∈ (∅ : Finset ℤ) then 0 else termM Q m y) =
            termM Q m y), hsplitE]
        linear_combination (2 / TauCeti.qPochhammerInf Q Q) * jTheta (-Q * y) (Q ^ 4) * hsl
    exact (hG_diff.congr heq).differentiableAt (Metric.ball_mem_nhds y₀ hεp)
  · by_cases hM : ∃ m₀ : ℤ, 1 + Q * y₀ * Q ^ (4 * m₀) = 0
    · obtain ⟨m₀, hm₀⟩ := hM
      obtain ⟨ε, c₁, c₂, hεp, hεlt, hc₁p, hc₂p, hdenE', hdenM'⟩ :=
        exists_ball_avoiding_both hQ0 hQ1 hy₀ ∅ {m₀}
          (fun n _ ↦ by push Not at hE; exact hE n)
          (fun m hm h ↦ Finset.notMem_singleton.mp hm (unique_pole_odd hQ0 hQ1 h hm₀))
      have hTheta4_zero : jTheta (-Q * y₀) (Q ^ 4) = 0 := by
        have hy_eq : -Q * y₀ = (Q ^ 4) ^ (-m₀) := by
          rw [← zpow_natCast Q 4, ← zpow_mul, show ((4 : ℕ) : ℤ) * (-m₀) = -(4 * m₀) by ring,
            zpow_neg]
          exact eq_inv_of_mul_eq_one_left (by linear_combination -hm₀)
        rw [hy_eq]; exact jTheta_zpow_eq_zero (pow_ne_zero 4 hQ0) hQ4_1 (-m₀)
      let G : ℂ → ℂ := fun y ↦
        (((2 / TauCeti.qPochhammerInf Q Q) *
            (∑' n : ℤ, if n ∈ (∅ : Finset ℤ) then 0 else termE Q n y) +
          (2 * Q / TauCeti.qPochhammerInf (Q ^ 4) (Q ^ 4)) *
            (∑' m : ℤ, if m ∈ ({m₀} : Finset ℤ) then 0 else termM Q m y)) *
          jTheta (-Q * y) (Q ^ 4) +
         (2 * Q / TauCeti.qPochhammerInf (Q ^ 4) (Q ^ 4)) *
           ((-1 : ℂ) ^ m₀ * (Q ^ 4) ^ (3 * m₀ * (m₀ + 1) / 2) * Q ^ (-(4 * m₀ + 1)) *
             dslope (fun u ↦ jTheta (-Q * u) (Q ^ 4)) y₀ y)) * jTheta y (Q ^ 2)
      have hG_diff : DifferentiableOn ℂ G (Metric.ball y₀ ε) :=
        (((((differentiableOn_const _).mul
              (differentiableOn_tsum_termE_avoiding hQ0 hQ1 hc₁p ∅ hdenE')).add
            ((differentiableOn_const _).mul
              (differentiableOn_tsum_termM_avoiding hQ0 hQ1 hc₂p {m₀} hdenM'))).mul
          (hDiffTheta4 ε hεlt)).add
          ((differentiableOn_const _).mul ((differentiableOn_const _).mul
            ((Complex.differentiableOn_dslope (Metric.ball_mem_nhds y₀ hεp)).mpr
              (hDiffTheta4 ε hεlt))))).mul (hDiffTheta2 ε hεlt)
      have heq : Set.EqOn (H1Tilde Q) G (Metric.ball y₀ ε) := fun y hy ↦ by
        by_cases hyy : y = y₀
        · subst hyy; dsimp only [H1Tilde, G]
          split_ifs with hexM
          · rw [unique_pole_odd hQ0 hQ1 hexM.choose_spec hm₀, hTheta4_zero, mul_zero, zero_add,
              dslope_same]
          · exact absurd ⟨m₀, hm₀⟩ hexM
        · have hyE : ∀ n : ℤ, 1 - y * Q ^ (2 * n) ≠ 0 := fun n ↦
            norm_pos_iff.mp (hc₁p.trans_le (hdenE' y hy n (Finset.notMem_empty n)))
          have hyM : ∀ m : ℤ, 1 + Q * y * Q ^ (4 * m) ≠ 0 := fun m ↦ by
            by_cases hm : m = m₀
            · subst hm; intro h
              have hsub : (y - y₀) * (Q * Q ^ (4 * m)) = 0 := by linear_combination h - hm₀
              exact (mul_eq_zero.mp hsub).elim (fun h0 ↦ hyy (sub_eq_zero.mp h0))
                (mul_ne_zero hQ0 (zpow_ne_zero _ hQ0))
            · exact norm_pos_iff.mp (hc₂p.trans_le (hdenM' y hy m (Finset.notMem_singleton.mpr hm)))
          rw [H1Tilde_eq_appellLerchH1 hyE hyM, appellLerchH1_eq_termE_termM]
          have hsumM : Summable (fun m : ℤ ↦ termM Q m y) := by
            have hpow : ∀ m : ℤ, (Q ^ 4) ^ m = Q ^ (4 * m) := fun m ↦ by
              rw [← zpow_natCast Q 4, ← zpow_mul]; rfl
            have hxM : ∀ m : ℤ, 1 - (-Q * y) * (Q ^ 4) ^ m ≠ 0 := fun m ↦ by
              simpa [hpow, neg_mul, sub_neg_eq_add] using hyM m
            exact (appellLerchA3_summable (pow_ne_zero 4 hQ0) hQ4_1 hxM).congr fun m ↦ by
              simp only [termM, hpow, neg_mul, sub_neg_eq_add]
          have hsplitM : (∑' m : ℤ, termM Q m y) =
              termM Q m₀ y + ∑' m : ℤ, if m ∈ ({m₀} : Finset ℤ) then 0 else termM Q m y := by
            simpa only [Finset.mem_singleton] using hsumM.tsum_eq_add_tsum_ite m₀
          have hsl : termM Q m₀ y * jTheta (-Q * y) (Q ^ 4) =
              (-1 : ℂ) ^ m₀ * (Q ^ 4) ^ (3 * m₀ * (m₀ + 1) / 2) * Q ^ (-(4 * m₀ + 1)) *
                dslope (fun u ↦ jTheta (-Q * u) (Q ^ 4)) y₀ y := by
            have hden0 : 1 + Q * y * Q ^ (4 * m₀) = (y - y₀) * Q ^ (4 * m₀ + 1) := by
              rw [zpow_add₀ hQ0, zpow_one]; linear_combination hm₀
            rw [termM, hden0, dslope_of_ne _ hyy, slope_def_field, hTheta4_zero, sub_zero, zpow_neg]
            field_simp [sub_ne_zero.mpr hyy, zpow_ne_zero (4 * m₀ + 1) hQ0]
          dsimp only [G]
          rw [tsum_congr (fun n ↦ by simp : ∀ n : ℤ,
              (if n ∈ (∅ : Finset ℤ) then 0 else termE Q n y) = termE Q n y), hsplitM]
          linear_combination
            (2 * Q / TauCeti.qPochhammerInf (Q ^ 4) (Q ^ 4)) * jTheta y (Q ^ 2) * hsl
      exact (hG_diff.congr heq).differentiableAt (Metric.ball_mem_nhds y₀ hεp)
    · obtain ⟨ε, c₁, c₂, hεp, hεlt, hc₁p, hc₂p, hdenE', hdenM'⟩ :=
        exists_ball_avoiding_both hQ0 hQ1 hy₀ ∅ ∅
          (fun n _ ↦ by push Not at hE; exact hE n) (fun m _ ↦ by push Not at hM; exact hM m)
      let G : ℂ → ℂ := fun y ↦
        ((2 / TauCeti.qPochhammerInf Q Q) *
            (∑' n : ℤ, if n ∈ (∅ : Finset ℤ) then 0 else termE Q n y) +
          (2 * Q / TauCeti.qPochhammerInf (Q ^ 4) (Q ^ 4)) *
            (∑' m : ℤ, if m ∈ (∅ : Finset ℤ) then 0 else termM Q m y)) *
        jTheta y (Q ^ 2) * jTheta (-Q * y) (Q ^ 4)
      have hG_diff : DifferentiableOn ℂ G (Metric.ball y₀ ε) :=
        ((((differentiableOn_const _).mul
            (differentiableOn_tsum_termE_avoiding hQ0 hQ1 hc₁p ∅ hdenE')).add
          ((differentiableOn_const _).mul
            (differentiableOn_tsum_termM_avoiding hQ0 hQ1 hc₂p ∅ hdenM'))).mul
          (hDiffTheta2 ε hεlt)).mul (hDiffTheta4 ε hεlt)
      have heq : Set.EqOn (H1Tilde Q) G (Metric.ball y₀ ε) := fun y hy ↦ by
        have hyE : ∀ n : ℤ, 1 - y * Q ^ (2 * n) ≠ 0 := fun n ↦
          norm_pos_iff.mp (hc₁p.trans_le (hdenE' y hy n (Finset.notMem_empty n)))
        have hyM : ∀ m : ℤ, 1 + Q * y * Q ^ (4 * m) ≠ 0 := fun m ↦
          norm_pos_iff.mp (hc₂p.trans_le (hdenM' y hy m (Finset.notMem_empty m)))
        rw [H1Tilde_eq_appellLerchH1 hyE hyM, appellLerchH1_eq_termE_termM]
        dsimp only [G]; simp
      exact (hG_diff.congr heq).differentiableAt (Metric.ball_mem_nhds y₀ hεp)

/-! ### Liouville Constancy and Evaluation at $y \to 1$ -/

private lemma exists_punctured_ball_pole_free {Q y₀ : ℂ} (hQ0 : Q ≠ 0) (hQ1 : ‖Q‖ < 1)
    (hy₀ : y₀ ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ y ∈ Metric.ball y₀ ε, y ≠ y₀ →
      (∀ n : ℤ, 1 - y * Q ^ (2 * n) ≠ 0) ∧ (∀ m : ℤ, 1 + Q * y * Q ^ (4 * m) ≠ 0) := by
  classical
  let S_E : Finset ℤ := if hE : ∃ n₀ : ℤ, 1 - y₀ * Q ^ (2 * n₀) = 0 then {hE.choose} else ∅
  let S_M : Finset ℤ := if hM : ∃ m₀ : ℤ, 1 + Q * y₀ * Q ^ (4 * m₀) = 0 then {hM.choose} else ∅
  obtain ⟨ε₁, hε₁p, _, c₁, hc₁p, hdenE⟩ :=
    exists_ball_avoiding_even hQ0 hQ1 hy₀ S_E fun n hn h ↦ by
      have hE : ∃ n₀ : ℤ, 1 - y₀ * Q ^ (2 * n₀) = 0 := ⟨n, h⟩
      simp only [S_E, hE, ↓reduceDIte, Finset.mem_singleton] at hn
      exact hn (unique_pole_even hQ0 hQ1 h hE.choose_spec)
  obtain ⟨ε₂, hε₂p, _, c₂, hc₂p, hdenM⟩ :=
    exists_ball_avoiding_odd hQ0 hQ1 hy₀ S_M fun m hm h ↦ by
      have hM : ∃ m₀ : ℤ, 1 + Q * y₀ * Q ^ (4 * m₀) = 0 := ⟨m, h⟩
      simp only [S_M, hM, ↓reduceDIte, Finset.mem_singleton] at hm
      exact hm (unique_pole_odd hQ0 hQ1 h hM.choose_spec)
  refine ⟨min ε₁ ε₂, lt_min hε₁p hε₂p, fun y hy hyy ↦ ⟨fun n ↦ ?_, fun m ↦ ?_⟩⟩
  · by_cases hn : n ∈ S_E
    · dsimp only [S_E] at hn; split_ifs at hn with hE
      · rw [Finset.mem_singleton.mp hn]; intro h
        have hsub : (y - y₀) * Q ^ (2 * hE.choose) = 0 := by linear_combination hE.choose_spec - h
        exact (mul_eq_zero.mp hsub).elim (fun h0 ↦ hyy (sub_eq_zero.mp h0)) (zpow_ne_zero _ hQ0)
      · exact absurd hn (Finset.notMem_empty n)
    · exact norm_pos_iff.mp (hc₁p.trans_le
        (hdenE y (Metric.ball_subset_ball (min_le_left _ _) hy) n hn))
  · by_cases hm : m ∈ S_M
    · dsimp only [S_M] at hm; split_ifs at hm with hM
      · rw [Finset.mem_singleton.mp hm]; intro h
        have hsub : (y - y₀) * (Q * Q ^ (4 * hM.choose)) = 0 := by
          linear_combination h - hM.choose_spec
        exact (mul_eq_zero.mp hsub).elim (fun h0 ↦ hyy (sub_eq_zero.mp h0))
          (mul_ne_zero hQ0 (zpow_ne_zero _ hQ0))
      · exact absurd hm (Finset.notMem_empty m)
    · exact norm_pos_iff.mp (hc₂p.trans_le
        (hdenM y (Metric.ball_subset_ball (min_le_right _ _) hy) m hm))

private lemma periodic_zsmul {Φ : ℂ → ℂ} {p : ℂ} (hp : ∀ w : ℂ, Φ (w + p) = Φ w)
    (k : ℤ) (w : ℂ) : Φ (w + (k : ℂ) * p) = Φ w := by
  induction k using Int.induction_on generalizing w with
  | zero => simp
  | succ n ih => rw [Int.cast_add, Int.cast_one, add_mul, one_mul, ← add_assoc, hp, ih]
  | pred n ih =>
    have h1 := hp (w + ((-(n : ℤ) - 1 : ℤ) : ℂ) * p)
    have heq : w + ((-(n : ℤ) - 1 : ℤ) : ℂ) * p + p = w + ((-(n : ℤ) : ℤ) : ℂ) * p := by
      push_cast; ring
    rw [heq, ih] at h1; exact h1.symm

private lemma tendsto_ofReal_one_div_add_one :
    Filter.Tendsto (fun k : ℕ ↦ Complex.ofReal (1 / ((k : ℝ) + 1))) Filter.atTop
      (nhds (0 : ℂ)) := by
  simpa only [Function.comp_def, Complex.ofReal_zero] using
    (Complex.continuous_ofReal.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

private lemma H1Tilde_const {Q : ℂ} (hQ0 : Q ≠ 0) (hQ1 : ‖Q‖ < 1)
    {y₁ y₂ : ℂ} (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0) :
    H1Tilde Q y₁ = H1Tilde Q y₂ := by
  let Φ : ℂ → ℂ := fun w ↦ H1Tilde Q (Complex.exp w)
  have hΦ_diff : Differentiable ℂ Φ := fun w ↦
    (differentiableAt_H1Tilde hQ0 hQ1 (Complex.exp_ne_zero w)).comp w Complex.differentiableAt_exp
  have hΦ_cont : Continuous Φ := hΦ_diff.continuous
  let ω₁ : ℂ := ((2 * Real.pi : ℝ) : ℂ) * Complex.I
  let τ : ℂ := Complex.log (Q ^ 4)
  have hQ4_0 : Q ^ 4 ≠ 0 := pow_ne_zero 4 hQ0
  have hQ4_1 : ‖Q ^ 4‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg Q) hQ1 (by norm_num)
  have hexp_τ : Complex.exp τ = Q ^ 4 := Complex.exp_log hQ4_0
  have hτ_re_neg : τ.re < 0 := by
    rw [Complex.log_re]; exact Real.log_neg (norm_pos_iff.mpr hQ4_0) hQ4_1
  have hper_ω₁ : ∀ w : ℂ, Φ (w + ω₁) = Φ w := fun w ↦ by
    dsimp only [Φ, ω₁]; push_cast; exact congrArg (H1Tilde Q) (Complex.exp_periodic w)
  have hper_τ : ∀ w : ℂ, Φ (w + τ) = Φ w := fun w ↦ by
    obtain ⟨ε, hεp, hpf⟩ := exists_punctured_ball_pole_free hQ0 hQ1 (Complex.exp_ne_zero w)
    let seq : ℕ → ℂ := fun k ↦ w + Complex.ofReal (1 / ((k : ℝ) + 1))
    have hseq_lim : Filter.Tendsto seq Filter.atTop (nhds w) := by
      simpa [seq] using tendsto_const_nhds.add tendsto_ofReal_one_div_add_one
    have hexp_lim : Filter.Tendsto (fun k ↦ Complex.exp (seq k)) Filter.atTop
        (nhds (Complex.exp w)) := (Complex.continuous_exp.tendsto w).comp hseq_lim
    have hneq : ∀ k : ℕ, Complex.exp (seq k) ≠ Complex.exp w := fun k h ↦ by
      dsimp only [seq] at h; rw [Complex.exp_add] at h
      have h1 : Complex.exp (Complex.ofReal (1 / ((k : ℝ) + 1))) = 1 :=
        mul_left_cancel₀ (Complex.exp_ne_zero w) (by simpa using h)
      have hre := congrArg Complex.re h1
      rw [← Complex.ofReal_exp, Complex.ofReal_re, Complex.one_re] at hre
      linarith [Real.one_lt_exp_iff.mpr (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))]
    have hev_eq : ∀ᶠ k in Filter.atTop, Φ (seq k + τ) = Φ (seq k) := by
      filter_upwards [hexp_lim.eventually (Metric.ball_mem_nhds _ hεp)] with k hk
      obtain ⟨hyE, hyM⟩ := hpf (Complex.exp (seq k)) hk (hneq k)
      have hshiftE : ∀ n : ℤ, 1 - (Q ^ 4 * Complex.exp (seq k)) * Q ^ (2 * n) ≠ 0 := fun n ↦ by
        have heq : 1 - (Q ^ 4 * Complex.exp (seq k)) * Q ^ (2 * n) =
            1 - Complex.exp (seq k) * Q ^ (2 * (n + 2)) := by
          rw [show 2 * (n + 2) = 4 + 2 * n by ring, zpow_add₀ hQ0, show (4 : ℤ) = (4 : ℕ) by rfl,
            zpow_natCast]; ring
        rw [heq]; exact hyE (n + 2)
      have hshiftM : ∀ m : ℤ, 1 + Q * (Q ^ 4 * Complex.exp (seq k)) * Q ^ (4 * m) ≠ 0 := fun m ↦ by
        have heq : 1 + Q * (Q ^ 4 * Complex.exp (seq k)) * Q ^ (4 * m) =
            1 + Q * Complex.exp (seq k) * Q ^ (4 * (m + 1)) := by
          rw [show 4 * (m + 1) = 4 + 4 * m by ring, zpow_add₀ hQ0, show (4 : ℤ) = (4 : ℕ) by rfl,
            zpow_natCast]; ring
        rw [heq]; exact hyM (m + 1)
      dsimp only [Φ]
      rw [Complex.exp_add, hexp_τ, mul_comm (Complex.exp (seq k)) (Q ^ 4),
        H1Tilde_eq_appellLerchH1 hshiftE hshiftM, H1Tilde_eq_appellLerchH1 hyE hyM]
      exact appellLerchH1_quartic_shift hQ0 hQ1 (Complex.exp_ne_zero _) hyE hyM
    exact tendsto_nhds_unique
      (((hΦ_cont.tendsto (w + τ)).comp (hseq_lim.add tendsto_const_nhds)).congr' hev_eq)
      ((hΦ_cont.tendsto w).comp hseq_lim)
  let K : Set ℂ :=
    (fun p : ℝ × ℝ ↦ (p.1 : ℂ) * τ + (p.2 : ℂ) * ω₁) '' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
  have hK_compact : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image
    (((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const).add
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))
  have hbdd_im : Bornology.IsBounded (Φ '' K) := (hK_compact.image hΦ_cont).isBounded
  have hrange_sub : Set.range Φ ⊆ Φ '' K := by
    rintro _ ⟨w, rfl⟩
    let a : ℝ := w.re / τ.re; let m : ℤ := ⌊a⌋; let s : ℝ := a - m
    have hs : s ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr (Int.floor_le a),
      (sub_lt_iff_lt_add.mpr (by linarith [Int.lt_floor_add_one a])).le⟩
    let w₁ : ℂ := w + ((-m : ℤ) : ℂ) * τ
    let b : ℝ := (w₁ - (s : ℂ) * τ).im / (2 * Real.pi); let k : ℤ := ⌊b⌋; let t : ℝ := b - k
    have ht : t ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr (Int.floor_le b),
      (sub_lt_iff_lt_add.mpr (by linarith [Int.lt_floor_add_one b])).le⟩
    let w₂ : ℂ := w₁ + ((-k : ℤ) : ℂ) * ω₁
    have hΦ_eq : Φ w₂ = Φ w := by
      dsimp only [w₂, w₁]; rw [periodic_zsmul hper_ω₁ (-k), periodic_zsmul hper_τ (-m)]
    have hw₂_eq : w₂ = (s : ℂ) * τ + (t : ℂ) * ω₁ := by
      apply Complex.ext
      · simp only [w₂, w₁, ω₁, Complex.add_re, Complex.mul_re, Complex.intCast_re,
          Complex.intCast_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          mul_zero, sub_zero, zero_mul]
        dsimp only [s, a]; field_simp [hτ_re_neg.ne]; push_cast; ring
      · simp only [w₂, w₁, ω₁, Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.intCast_re,
          Complex.intCast_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          mul_zero, mul_one, zero_mul, add_zero, sub_zero]
        dsimp only [t, b, w₁]
        simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.intCast_re,
          Complex.intCast_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
        have hpi : (2 : ℝ) * Real.pi ≠ 0 := by positivity
        field_simp [hpi]; push_cast; ring
    exact ⟨w₂, ⟨(s, t), ⟨hs, ht⟩, hw₂_eq.symm⟩, hΦ_eq⟩
  have h12 := (hΦ_diff.apply_eq_apply_of_bounded (hbdd_im.subset hrange_sub))
    (Complex.log y₁) (Complex.log y₂)
  dsimp only [Φ] at h12
  rwa [Complex.exp_log hy₁, Complex.exp_log hy₂] at h12

private lemma H1Tilde_one_eq {Q : ℂ} (hQ0 : Q ≠ 0) (hQ1 : ‖Q‖ < 1) :
    H1Tilde Q 1 =
      2 * TauCeti.qPochhammerInf (Q ^ 2) (Q ^ 2) ^ 5 / TauCeti.qPochhammerInf Q Q ^ 2 := by
  have hQ2_1 : ‖Q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg Q) hQ1 (by norm_num)
  have hQ4_1 : ‖Q ^ 4‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg Q) hQ1 (by norm_num)
  obtain ⟨ε, c₁, c₂, hεp, _, hc₁p, hc₂p, hdenE', hdenM'⟩ :=
    exists_ball_avoiding_both hQ0 hQ1 one_ne_zero {0} ∅
      (fun n hn h ↦ Finset.notMem_singleton.mp hn (unique_pole_even hQ0 hQ1 h (by simp)))
      (fun m _ h ↦
        even_odd_poles_disjoint hQ0 hQ1 (by simp : 1 - (1 : ℂ) * Q ^ (2 * (0 : ℤ)) = 0) h)
  let seq : ℕ → ℂ := fun k ↦ 1 + Complex.ofReal (1 / ((k : ℝ) + 1))
  have hseq_lim : Filter.Tendsto seq Filter.atTop (nhds (1 : ℂ)) := by
    simpa [seq] using tendsto_const_nhds.add tendsto_ofReal_one_div_add_one
  have hseq_ne_one : ∀ k : ℕ, seq k ≠ 1 := fun k h ↦ by
    have hre := congrArg Complex.re h
    simp only [seq, Complex.add_re, Complex.one_re, Complex.ofReal_re] at hre
    linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
  have hseq_ne_zero : ∀ k : ℕ, seq k ≠ 0 := fun k h ↦ by
    have hre := congrArg Complex.re h
    simp only [seq, Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.zero_re] at hre
    linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
  have hcontE : ContinuousAt
      (fun y ↦ ∑' n : ℤ, if n ∈ ({0} : Finset ℤ) then 0 else termE Q n y) 1 :=
    (differentiableOn_tsum_termE_avoiding hQ0 hQ1 hc₁p {0} hdenE').continuousOn.continuousAt
      (Metric.ball_mem_nhds 1 hεp)
  have hcontM : ContinuousAt
      (fun y ↦ ∑' m : ℤ, if m ∈ (∅ : Finset ℤ) then 0 else termM Q m y) 1 :=
    (differentiableOn_tsum_termM_avoiding hQ0 hQ1 hc₂p ∅ hdenM').continuousOn.continuousAt
      (Metric.ball_mem_nhds 1 hεp)
  have hcontT2 : ContinuousAt (fun y ↦ jTheta y (Q ^ 2)) 1 :=
    (differentiableOn_jTheta hQ2_1).continuousOn.continuousAt
      (isOpen_compl_singleton.mem_nhds one_ne_zero)
  have hcontT4 : ContinuousAt (fun y ↦ jTheta (-Q * y) (Q ^ 4)) 1 :=
    ((differentiableOn_jTheta hQ4_1).continuousOn.continuousAt
        (isOpen_compl_singleton.mem_nhds (by simpa using neg_ne_zero.mpr hQ0))).comp
      (continuous_const.mul continuous_id).continuousAt
  have hcont_qp : Continuous (fun a : ℂ ↦ TauCeti.qPochhammerInf a (Q ^ 2)) :=
    (TauCeti.differentiable_qPochhammerInf_left hQ2_1).continuous
  let R : ℂ → ℂ := fun y ↦
    (((2 / TauCeti.qPochhammerInf Q Q) *
        (∑' n : ℤ, if n ∈ ({0} : Finset ℤ) then 0 else termE Q n y) +
      (2 * Q / TauCeti.qPochhammerInf (Q ^ 4) (Q ^ 4)) *
        (∑' m : ℤ, if m ∈ (∅ : Finset ℤ) then 0 else termM Q m y)) * jTheta y (Q ^ 2) +
     (2 / TauCeti.qPochhammerInf Q Q) *
       (TauCeti.qPochhammerInf (Q ^ 2) (Q ^ 2) *
         TauCeti.qPochhammerInf (y * Q ^ 2) (Q ^ 2) *
         TauCeti.qPochhammerInf (Q ^ 2 / y) (Q ^ 2))) * jTheta (-Q * y) (Q ^ 4)
  have hR_lim : Filter.Tendsto (fun k ↦ R (seq k)) Filter.atTop (nhds (R 1)) := by
    have hcontR : ContinuousAt R 1 :=
      ((((continuousAt_const.mul hcontE).add (continuousAt_const.mul hcontM)).mul hcontT2).add
        (continuousAt_const.mul ((continuousAt_const.mul
          ((hcont_qp.continuousAt).comp (continuousAt_id.mul continuousAt_const))).mul
          ((hcont_qp.continuousAt).comp (continuousAt_const.div continuousAt_id one_ne_zero))))).mul
        hcontT4
    exact hcontR.tendsto.comp hseq_lim
  have hev_eq : ∀ᶠ k in Filter.atTop, H1Tilde Q (seq k) = R (seq k) := by
    filter_upwards [hseq_lim.eventually (Metric.ball_mem_nhds (1 : ℂ) hεp)] with k hk
    have hyE : ∀ n : ℤ, 1 - seq k * Q ^ (2 * n) ≠ 0 := fun n ↦ by
      by_cases hn : n = 0
      · subst hn
        simpa only [mul_zero, zpow_zero, mul_one] using sub_ne_zero.mpr (hseq_ne_one k).symm
      · exact norm_pos_iff.mp (hc₁p.trans_le (hdenE' (seq k) hk n (Finset.notMem_singleton.mpr hn)))
    have hyM : ∀ m : ℤ, 1 + Q * seq k * Q ^ (4 * m) ≠ 0 := fun m ↦
      norm_pos_iff.mp (hc₂p.trans_le (hdenM' (seq k) hk m (Finset.notMem_empty m)))
    rw [H1Tilde_eq_appellLerchH1 hyE hyM, appellLerchH1_eq_termE_termM]
    have hsumE : Summable (fun n : ℤ ↦ termE Q n (seq k)) := appellLerchE_summable hQ0 hQ1 hyE
    have hsplitE : (∑' n : ℤ, termE Q n (seq k)) =
        termE Q 0 (seq k) + ∑' n : ℤ, if n ∈ ({0} : Finset ℤ) then 0 else termE Q n (seq k) := by
      simpa only [Finset.mem_singleton] using hsumE.tsum_eq_add_tsum_ite 0
    have hterm0 : termE Q 0 (seq k) * jTheta (seq k) (Q ^ 2) =
        TauCeti.qPochhammerInf (Q ^ 2) (Q ^ 2) *
          TauCeti.qPochhammerInf (seq k * Q ^ 2) (Q ^ 2) *
          TauCeti.qPochhammerInf (Q ^ 2 / seq k) (Q ^ 2) := by
      rw [termE, jTheta_eq_qPochhammerInf hQ2_1 (hseq_ne_zero k),
        TauCeti.qPochhammerInf_eq_mul_shift (a := seq k) hQ2_1]
      simp only [zpow_zero, mul_zero, zero_add, Int.zero_ediv, mul_one]
      field_simp [sub_ne_zero.mpr (hseq_ne_one k).symm]
    dsimp only [R]
    rw [tsum_congr (fun m ↦ by simp : ∀ m : ℤ,
        (if m ∈ (∅ : Finset ℤ) then 0 else termM Q m (seq k)) = termM Q m (seq k)), hsplitE]
    linear_combination (2 / TauCeti.qPochhammerInf Q Q) * jTheta (-Q * seq k) (Q ^ 4) * hterm0
  have hval : H1Tilde Q 1 = R 1 := tendsto_nhds_unique
    ((((differentiableAt_H1Tilde hQ0 hQ1 one_ne_zero).continuousAt.tendsto).comp hseq_lim).congr'
      hev_eq) hR_lim
  rw [hval]
  dsimp only [R]
  rw [jTheta_one hQ2_1, mul_zero, zero_add, one_mul, div_one, mul_one, jTheta_neg_q_quartic hQ0 hQ1]
  have hQinf : TauCeti.qPochhammerInf Q Q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hQ1 hQ1
  field_simp [hQinf]

end MasterInvariantHolomorphic

/-- Constancy of the master Appell--Lerch invariant `appellLerchH1`:
for $0 < \lVert Q \rVert < 1$ and $y \neq 0$ avoiding both pole lattices,
`appellLerchH1 y Q = 2 * (Q ^ 2; Q ^ 2)_∞ ^ 5 / (Q; Q)_∞ ^ 2`. -/
theorem appellLerchH1_eq_const {y Q : ℂ} (hQ0 : Q ≠ 0) (hQ1 : ‖Q‖ < 1) (hy0 : y ≠ 0)
    (hyE : ∀ n : ℤ, 1 - y * Q ^ (2 * n) ≠ 0)
    (hyM : ∀ n : ℤ, 1 + Q * y * Q ^ (4 * n) ≠ 0) :
    appellLerchH1 y Q =
      2 * TauCeti.qPochhammerInf (Q ^ 2) (Q ^ 2) ^ 5 / TauCeti.qPochhammerInf Q Q ^ 2 := by
  rw [← H1Tilde_eq_appellLerchH1 hyE hyM, H1Tilde_const hQ0 hQ1 hy0 one_ne_zero,
    H1Tilde_one_eq hQ0 hQ1]

end Papers.arxiv_2610_20135
