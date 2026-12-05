module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Jleli, Bessem Samet, "A Capacitary
   Approach to Semilinear Elliptic Inequalities with Potentials on Weighted Graphs",
   arXiv:2606.19650 (v1), https://arxiv.org/abs/2606.19650. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_19650.SharpnessGraph

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Sharpness Counterexample: Two-Sided Capacity Growth and Asymptotics of $\Delta_H f$

This module establishes the two-sided $\Theta(R^{2\sigma / (\sigma - 1) + \varepsilon})$ capacity
growth on the weighted half-line $(\mathbb{N}, \omega, \mu)$ (together with the failure of the
critical $O(R^{2\sigma / (\sigma - 1)})$ bound), defines the radial decay parameters and candidate
solution profiles, and proves the exact asymptotic limit of $(n + n_0)^{\delta + 2} \Delta_H f(n)$
from Section 6 of Mohamed Jleli and Bessem Samet, *A Capacitary Approach to Semilinear Elliptic
Inequalities with Potentials on Weighted Graphs* (`arXiv:2606.19650v1`). All results are proved
under standard Lean axioms.

## Main declarations

- **Two-sided capacity growth**: `Papers.arxiv_2606_19650.exists_sum_capacity_theta_sharpness`,
  `Papers.arxiv_2606_19650.exists_capacity_theta_sharpness`,
  `Papers.arxiv_2606_19650.not_exists_capacity_bigO_sharpness`.
- **Asymptotic parameters, profiles, and exact limit**:
  `Papers.arxiv_2606_19650.sharpnessDelta`, `Papers.arxiv_2606_19650.one_lt_sharpnessDelta`,
  `Papers.arxiv_2606_19650.sharpnessRho`, `Papers.arxiv_2606_19650.sharpnessRho_pos`,
  `Papers.arxiv_2606_19650.sharpnessProfile`, `Papers.arxiv_2606_19650.sharpnessSolution`,
  `Papers.arxiv_2606_19650.sharpnessDelta_lt_sharpnessDim`,
  `Papers.arxiv_2606_19650.sharpness_exponent_identity`,
  `Papers.arxiv_2606_19650.sharpnessProfile_div_harmonic`,
  `Papers.arxiv_2606_19650.muHLaplacian_sharpnessProfile_succ_eq`,
  `Papers.arxiv_2606_19650.rpow_one_sub_taylor_bound`,
  `Papers.arxiv_2606_19650.sharpnessEdgeSeq_eq_mul_exp`,
  `Papers.arxiv_2606_19650.tendsto_muHLaplacian_sharpnessProfile`.

## Source correspondence

Corresponds to `article.tex` (`arXiv:2606.19650v1`),
Section 6, including the capacity estimate
$\Theta(R^{2\sigma / (\sigma - 1) + \varepsilon})$, `\eqref{Pb-ex2}`, `\eqref{Afn}`, `\eqref{OKK}`,
`\eqref{hot1}`, and `\eqref{hot2}`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped ENNReal Topology

namespace Papers.arxiv_2606_19650

open WeightedGraph

/-! ### Two-Sided Capacity Growth -/

section CapacityGrowth

private lemma card_sharpnessCapFinset_bounds {R : ℝ} (hR : 4 ≤ R) :
    (1 / 2 : ℝ) * R ≤ ((sharpnessCapFinset R).card : ℝ) ∧
      ((sharpnessCapFinset R).card : ℝ) ≤ 2 * R := by
  let a : ℕ := Nat.ceil (R - 1)
  let b : ℕ := Nat.floor (2 * R + 1)
  have ha_ge : R - 1 ≤ (a : ℝ) := Nat.le_ceil _
  have ha_lt : (a : ℝ) < R := lt_of_lt_of_le (Nat.ceil_lt_add_one (by linarith)) (by linarith)
  have hb_le : (b : ℝ) ≤ 2 * R + 1 := Nat.floor_le (by linarith)
  have hb_gt : 2 * R < (b : ℝ) := by
    have hfl := Nat.lt_floor_add_one (2 * R + 1); change 2 * R + 1 < (b : ℝ) + 1 at hfl; linarith
  have heq : sharpnessCapFinset R = Finset.Icc a b := by
    ext m; rw [mem_sharpnessCapFinset_iff, mem_sharpnessCapSet_iff, Finset.mem_Icc]
    refine ⟨fun hm ↦ ⟨Nat.ceil_le.mpr hm.1, Nat.le_floor (by linarith [hm.2])⟩, fun hm ↦ ?_⟩
    exact ⟨ha_ge.trans (by exact_mod_cast hm.1), (by exact_mod_cast hm.2 : (m : ℝ) ≤ b).trans hb_le⟩
  have hab : a ≤ b + 1 := by exact_mod_cast (by linarith : (a : ℝ) ≤ (b : ℝ) + 1)
  have hcard : ((sharpnessCapFinset R).card : ℝ) = (b : ℝ) + 1 - (a : ℝ) := by
    rw [heq, Nat.card_Icc, Nat.cast_sub hab]; push_cast; ring
  rw [hcard]; exact ⟨by linarith, by linarith⟩

private lemma sharpnessMeasure_mul_add_bounds {σ ε : ℝ} (hσ : 1 < σ) (hε : 0 < ε) (n₀ : ℕ)
    {R : ℝ} (hR : 4 ≤ R) {n : ℕ} (hn : n ∈ sharpnessCapFinset R) :
    (1 / 2 : ℝ) ^ sharpnessDim σ ε * R ^ sharpnessDim σ ε ≤
      sharpnessMeasure σ ε n * ((n : ℝ) + n₀) ∧
    sharpnessMeasure σ ε n * ((n : ℝ) + n₀) ≤
      (2 * (3 : ℝ) ^ (sharpnessDim σ ε - 1) * (3 + (n₀ : ℝ))) * R ^ sharpnessDim σ ε := by
  let D : ℝ := sharpnessDim σ ε
  have hD_gt : 1 < D := one_lt_sharpnessDim hσ hε
  have hD_pos : 0 < D := by linarith
  have hD_sub_pos : 0 < D - 1 := sub_pos.mpr hD_gt
  have hR_pos : 0 < R := by linarith
  rw [mem_sharpnessCapFinset_iff, mem_sharpnessCapSet_iff] at hn
  constructor
  · have hn_ge_halfR : R / 2 ≤ (n : ℝ) := by linarith [hn.1]
    have hn_pos_nat : 1 ≤ n := by exact_mod_cast (by linarith : (1 : ℝ) ≤ (n : ℝ))
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [hk, sharpnessMeasure_succ]
    have hcn_ge : ((n : ℝ)) ^ (D - 1) ≤ sharpnessEdgeSeq σ ε (k + 1) := by
      rw [sharpnessEdgeSeq_def]
      have hk_real : (n : ℝ) = (k : ℝ) + 1 := by exact_mod_cast hk
      exact Real.rpow_le_rpow (by positivity) (by push_cast; linarith) hD_sub_pos.le
    have hμ_ge : ((n : ℝ)) ^ (D - 1) ≤ sharpnessEdgeSeq σ ε (k + 1) + sharpnessEdgeSeq σ ε k := by
      linarith [(sharpnessEdgeSeq_pos σ ε k).le]
    have hn_n₀_ge : (n : ℝ) ≤ ((k + 1 : ℕ) : ℝ) + n₀ := by
      have hk_real : (n : ℝ) = ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hk
      rw [hk_real]; exact le_add_of_nonneg_right (Nat.cast_nonneg _)
    have hprod_ge : ((n : ℝ)) ^ (D - 1) * (n : ℝ) ≤
        (sharpnessEdgeSeq σ ε (k + 1) + sharpnessEdgeSeq σ ε k) * (((k + 1 : ℕ) : ℝ) + n₀) :=
      mul_le_mul hμ_ge hn_n₀_ge (Nat.cast_nonneg n)
        (add_pos (sharpnessEdgeSeq_pos σ ε (k + 1)) (sharpnessEdgeSeq_pos σ ε k)).le
    have hrpow_mul : ((n : ℝ)) ^ (D - 1) * (n : ℝ) = (n : ℝ) ^ D := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
      calc (n : ℝ) ^ (D - 1) * (n : ℝ) = (n : ℝ) ^ (D - 1) * (n : ℝ) ^ (1 : ℝ) := by
            rw [Real.rpow_one]
        _ = (n : ℝ) ^ D := by rw [← Real.rpow_add hn_pos (D - 1) 1, sub_add_cancel]
    have hR_half_le : (1 / 2 : ℝ) ^ D * R ^ D ≤ (n : ℝ) ^ D := by
      rw [← Real.mul_rpow (by norm_num) hR_pos.le]
      exact Real.rpow_le_rpow (by positivity) (by linarith) hD_pos.le
    rw [← hrpow_mul] at hR_half_le
    exact hR_half_le.trans hprod_ge
  · have hn_le_3R : (n : ℝ) + 1 ≤ 3 * R := by linarith [hn.2]
    have hμ_le : sharpnessMeasure σ ε n ≤ 2 * ((3 : ℝ) * R) ^ (D - 1) := by
      cases n with
      | zero =>
        rw [sharpnessMeasure_zero]
        linarith [Real.one_le_rpow (by linarith : (1 : ℝ) ≤ 3 * R) hD_sub_pos.le]
      | succ k =>
        rw [sharpnessMeasure_succ]
        have hk_real : ((k + 1 : ℕ) : ℝ) + 1 ≤ 3 * R := by exact_mod_cast hn_le_3R
        have hk1_le : (k : ℝ) + 1 + 1 ≤ 3 * R := by
          have : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
          linarith
        have hc1 : sharpnessEdgeSeq σ ε (k + 1) ≤ (3 * R) ^ (D - 1) := by
          rw [sharpnessEdgeSeq_def]
          exact Real.rpow_le_rpow (by positivity) (by push_cast; linarith) hD_sub_pos.le
        have hc0 : sharpnessEdgeSeq σ ε k ≤ (3 * R) ^ (D - 1) := by
          rw [sharpnessEdgeSeq_def]
          exact Real.rpow_le_rpow (by positivity) (by linarith) hD_sub_pos.le
        linarith
    have hH_le : (n : ℝ) + n₀ ≤ (3 + (n₀ : ℝ)) * R := by
      nlinarith [Nat.cast_nonneg (α := ℝ) n₀]
    have h_mul : sharpnessMeasure σ ε n * ((n : ℝ) + n₀) ≤
        (2 * ((3 : ℝ) * R) ^ (D - 1)) * ((3 + (n₀ : ℝ)) * R) :=
      mul_le_mul hμ_le hH_le (by positivity) (by positivity)
    have h_eq : (2 * ((3 : ℝ) * R) ^ (D - 1)) * ((3 + (n₀ : ℝ)) * R) =
        (2 * (3 : ℝ) ^ (D - 1) * (3 + (n₀ : ℝ))) * R ^ D := by
      rw [Real.mul_rpow (by norm_num) hR_pos.le]
      have hRD : R ^ (D - 1) * R = R ^ D := by
        calc R ^ (D - 1) * R = R ^ (D - 1) * R ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = R ^ D := by rw [← Real.rpow_add hR_pos (D - 1) 1, sub_add_cancel]
      calc 2 * ((3 : ℝ) ^ (D - 1) * R ^ (D - 1)) * ((3 + (n₀ : ℝ)) * R)
          = (2 * (3 : ℝ) ^ (D - 1) * (3 + (n₀ : ℝ))) * (R ^ (D - 1) * R) := by ring
        _ = (2 * (3 : ℝ) ^ (D - 1) * (3 + (n₀ : ℝ))) * R ^ D := by rw [hRD]
    exact h_mul.trans_eq h_eq

/-- Real-valued `Finset.sum` capacity growth $\Theta(R^{2\sigma / (\sigma - 1) + \varepsilon})$ on
`sharpnessCapFinset R`. -/
theorem exists_sum_capacity_theta_sharpness {σ ε : ℝ} (hσ : 1 < σ) (hε : 0 < ε)
    {n₀ : ℕ} (hn₀ : 1 ≤ n₀) :
    ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∃ R₁ > (0 : ℝ), ∀ R ≥ R₁,
      c₁ * R ^ (2 * σ / (σ - 1) + ε) ≤
        (∑ n ∈ sharpnessCapFinset R,
          sharpnessMeasure σ ε n * sharpnessHarmonic n₀ n *
            (sharpnessNonlinearWeight n) ^ (-(1 : ℝ) / (σ - 1))) ∧
      (∑ n ∈ sharpnessCapFinset R,
          sharpnessMeasure σ ε n * sharpnessHarmonic n₀ n *
            (sharpnessNonlinearWeight n) ^ (-(1 : ℝ) / (σ - 1))) ≤
        c₂ * R ^ (2 * σ / (σ - 1) + ε) := by
  let D : ℝ := sharpnessDim σ ε
  have hD_plus_1 : D + 1 = 2 * σ / (σ - 1) + ε := by
    dsimp [D]; rw [sharpnessDim_def]
    have hne : σ - 1 ≠ 0 := (sub_pos.mpr hσ).ne'
    field_simp [hne]; ring
  let c₁ : ℝ := (1 / 2) * (1 / 2) ^ D
  let c₂ : ℝ := 2 * (3 : ℝ) ^ (D - 1) * (3 + (n₀ : ℝ)) * 2
  refine ⟨c₁, by positivity, c₂, by positivity, 4, by norm_num, fun R hR ↦ ?_⟩
  have hR_pos : 0 < R := by linarith
  have h_summand_eq : ∀ n : ℕ,
      sharpnessMeasure σ ε n * sharpnessHarmonic n₀ n *
        (sharpnessNonlinearWeight n) ^ (-(1 : ℝ) / (σ - 1)) =
      sharpnessMeasure σ ε n * ((n : ℝ) + n₀) := fun n ↦ by
    rw [sharpnessHarmonic_def, sharpnessNonlinearWeight_apply, Real.one_rpow, mul_one]
  simp_rw [h_summand_eq]
  obtain ⟨hcard_ge, hcard_le⟩ := card_sharpnessCapFinset_bounds hR
  have hR_exp_eq : R ^ (D + 1) = R * R ^ D := by
    rw [add_comm D 1, Real.rpow_add hR_pos 1 D, Real.rpow_one]
  rw [← hD_plus_1, hR_exp_eq]
  constructor
  · have hsum_ge : ((sharpnessCapFinset R).card : ℝ) * ((1 / 2 : ℝ) ^ D * R ^ D) ≤
        ∑ n ∈ sharpnessCapFinset R, sharpnessMeasure σ ε n * ((n : ℝ) + n₀) := by
      calc ((sharpnessCapFinset R).card : ℝ) * ((1 / 2 : ℝ) ^ D * R ^ D)
          = ∑ _n ∈ sharpnessCapFinset R, (1 / 2 : ℝ) ^ D * R ^ D := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ n ∈ sharpnessCapFinset R, sharpnessMeasure σ ε n * ((n : ℝ) + n₀) :=
              Finset.sum_le_sum fun n hn ↦ (sharpnessMeasure_mul_add_bounds hσ hε n₀ hR hn).1
    have hRD_pos : 0 ≤ (1 / 2 : ℝ) ^ D * R ^ D :=
      mul_nonneg (Real.rpow_nonneg (by norm_num) D) (Real.rpow_nonneg hR_pos.le D)
    calc c₁ * (R * R ^ D) = ((1 / 2 : ℝ) * R) * ((1 / 2 : ℝ) ^ D * R ^ D) := by dsimp [c₁]; ring
      _ ≤ ((sharpnessCapFinset R).card : ℝ) * ((1 / 2 : ℝ) ^ D * R ^ D) :=
          mul_le_mul_of_nonneg_right hcard_ge hRD_pos
      _ ≤ ∑ n ∈ sharpnessCapFinset R, sharpnessMeasure σ ε n * ((n : ℝ) + n₀) := hsum_ge
  · set K₂ : ℝ := (2 * (3 : ℝ) ^ (D - 1) * (3 + (n₀ : ℝ))) * R ^ D
    have hsum_le : ∑ n ∈ sharpnessCapFinset R, sharpnessMeasure σ ε n * ((n : ℝ) + n₀) ≤
        ((sharpnessCapFinset R).card : ℝ) * K₂ := by
      calc ∑ n ∈ sharpnessCapFinset R, sharpnessMeasure σ ε n * ((n : ℝ) + n₀)
          ≤ ∑ _n ∈ sharpnessCapFinset R, K₂ :=
              Finset.sum_le_sum fun n hn ↦ (sharpnessMeasure_mul_add_bounds hσ hε n₀ hR hn).2
        _ = ((sharpnessCapFinset R).card : ℝ) * K₂ := by rw [Finset.sum_const, nsmul_eq_mul]
    calc ∑ n ∈ sharpnessCapFinset R, sharpnessMeasure σ ε n * ((n : ℝ) + n₀)
        ≤ ((sharpnessCapFinset R).card : ℝ) * K₂ := hsum_le
      _ ≤ (2 * R) * K₂ := mul_le_mul_of_nonneg_right hcard_le (by dsimp [K₂]; positivity)
      _ = c₂ * (R * R ^ D) := by dsimp [c₂, K₂]; ring

/-- Two-sided `ENNReal` capacity growth $\Theta(R^{2\sigma / (\sigma - 1) + \varepsilon})$
for `vertexSetMeasure`. -/
theorem exists_capacity_theta_sharpness {σ ε : ℝ} (hσ : 1 < σ) (hε : 0 < ε)
    {n₀ : ℕ} (hn₀ : 1 ≤ n₀) :
    ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∃ R₁ > (0 : ℝ), ∀ R ≥ R₁,
      ENNReal.ofReal (c₁ * R ^ (2 * σ / (σ - 1) + ε)) ≤
        vertexSetMeasure
          (fun n ↦ sharpnessMeasure σ ε n * sharpnessHarmonic n₀ n *
            (sharpnessNonlinearWeight n) ^ (-(1 : ℝ) / (σ - 1)))
          (sharpnessCapSet R) ∧
      vertexSetMeasure
          (fun n ↦ sharpnessMeasure σ ε n * sharpnessHarmonic n₀ n *
            (sharpnessNonlinearWeight n) ^ (-(1 : ℝ) / (σ - 1)))
          (sharpnessCapSet R) ≤
        ENNReal.ofReal (c₂ * R ^ (2 * σ / (σ - 1) + ε)) := by
  obtain ⟨c₁, hc₁, c₂, hc₂, R₁, hR₁, hbound⟩ := exists_sum_capacity_theta_sharpness hσ hε hn₀
  refine ⟨c₁, hc₁, c₂, hc₂, R₁, hR₁, fun R hR ↦ ?_⟩
  have hnonneg : ∀ n : ℕ, 0 ≤ sharpnessMeasure σ ε n * sharpnessHarmonic n₀ n *
      (sharpnessNonlinearWeight n) ^ (-(1 : ℝ) / (σ - 1)) := fun n ↦
    mul_nonneg (mul_nonneg (sharpnessMeasure_pos σ ε n).le (sharpnessHarmonic_pos hn₀ n).le)
      (Real.rpow_nonneg (by norm_num) _)
  rw [sharpnessCapSet_eq_coe_finset, vertexSetMeasure_coe_finset hnonneg]
  exact ⟨ENNReal.ofReal_le_ofReal (hbound R hR).1, ENNReal.ofReal_le_ofReal (hbound R hR).2⟩

/-- Failure of the $O(R^{2\sigma / (\sigma - 1)})$ capacitary growth bound for any
$\varepsilon > 0$. -/
theorem not_exists_capacity_bigO_sharpness {σ ε : ℝ} (hσ : 1 < σ) (hε : 0 < ε)
    {n₀ : ℕ} (hn₀ : 1 ≤ n₀) :
    ¬ ∃ C > (0 : ℝ), ∀ᶠ R in Filter.atTop,
      vertexSetMeasure
        (fun n ↦ sharpnessMeasure σ ε n * sharpnessHarmonic n₀ n *
          (sharpnessNonlinearWeight n) ^ (-(1 : ℝ) / (σ - 1)))
        (sharpnessCapSet R) ≤
      ENNReal.ofReal (C * R ^ (2 * σ / (σ - 1))) := by
  rintro ⟨C, hC, hEv⟩
  obtain ⟨c₁, hc₁, _c₂, _hc₂, R₁, _hR₁, htheta⟩ := exists_capacity_theta_sharpness hσ hε hn₀
  have hEv' : ∀ᶠ R in Filter.atTop,
      ENNReal.ofReal (c₁ * R ^ (2 * σ / (σ - 1) + ε)) ≤
        ENNReal.ofReal (C * R ^ (2 * σ / (σ - 1))) := by
    filter_upwards [hEv, Filter.eventually_ge_atTop R₁] with R hR1 hR2
    exact (htheta R hR2).1.trans hR1
  have hEv_real : ∀ᶠ R in Filter.atTop, c₁ * R ^ ε ≤ C := by
    filter_upwards [hEv', Filter.eventually_ge_atTop (1 : ℝ)] with R hR1 hR2
    have hRpos : 0 < R := by linarith
    have hposC : 0 < C * R ^ (2 * σ / (σ - 1)) := mul_pos hC (Real.rpow_pos_of_pos hRpos _)
    have hreal : c₁ * R ^ (2 * σ / (σ - 1) + ε) ≤ C * R ^ (2 * σ / (σ - 1)) :=
      (ENNReal.ofReal_le_ofReal_iff hposC.le).mp hR1
    rw [Real.rpow_add hRpos] at hreal
    have hrpow_pos : 0 < R ^ (2 * σ / (σ - 1)) := Real.rpow_pos_of_pos hRpos _
    exact (mul_le_mul_iff_left₀ hrpow_pos).mp (by linarith)
  have htend : Filter.Tendsto (fun R : ℝ ↦ c₁ * R ^ ε) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hc₁ (tendsto_rpow_atTop hε)
  obtain ⟨R, hR1, hR2⟩ := (hEv_real.and (Filter.tendsto_atTop.mp htend (C + 1))).exists
  linarith

end CapacityGrowth

/-! ### Profile Parameters and Exact Asymptotic Limit of $\Delta_H f$ -/

section ProfileAsymptotics

/-- Exponent parameter $\delta = 1 + \frac{2}{\sigma - 1} + \frac{\varepsilon}{2}$. -/
noncomputable def sharpnessDelta (σ ε : ℝ) : ℝ := 1 + 2 / (σ - 1) + ε / 2

lemma sharpnessDelta_def (σ ε : ℝ) : sharpnessDelta σ ε = 1 + 2 / (σ - 1) + ε / 2 := rfl

/-- When $\sigma > 1$ and $\varepsilon > 0$, the exponent parameter satisfies $\delta > 1$. -/
theorem one_lt_sharpnessDelta {σ ε : ℝ} (hσ : 1 < σ) (hε : 0 < ε) :
    1 < sharpnessDelta σ ε := by
  rw [sharpnessDelta_def]
  linarith [div_pos (show (0 : ℝ) < 2 by norm_num) (sub_pos.mpr hσ)]

/-- Exponent gap $\rho = \frac{\varepsilon (\sigma - 1)}{2}$. -/
noncomputable def sharpnessRho (σ ε : ℝ) : ℝ := ε * (σ - 1) / 2

lemma sharpnessRho_def (σ ε : ℝ) : sharpnessRho σ ε = ε * (σ - 1) / 2 := rfl

/-- When $\sigma > 1$ and $\varepsilon > 0$, the exponent gap satisfies $\rho > 0$. -/
theorem sharpnessRho_pos {σ ε : ℝ} (hσ : 1 < σ) (hε : 0 < ε) :
    0 < sharpnessRho σ ε := by
  rw [sharpnessRho_def]
  exact div_pos (mul_pos hε (sub_pos.mpr hσ)) (by norm_num)

/-- Radial profile $f(n) = (n + n_0)^{-\delta}$. -/
noncomputable def sharpnessProfile (σ ε : ℝ) (n₀ : ℕ) (n : ℕ) : ℝ :=
  ((n : ℝ) + n₀) ^ (-sharpnessDelta σ ε)

lemma sharpnessProfile_def (σ ε : ℝ) (n₀ n : ℕ) :
    sharpnessProfile σ ε n₀ n = ((n : ℝ) + n₀) ^ (-sharpnessDelta σ ε) := rfl

/-- Candidate positive solution $u(n) = A (n + n_0)^{1 - \delta}$. -/
noncomputable def sharpnessSolution (σ ε : ℝ) (n₀ : ℕ) (A : ℝ) (n : ℕ) : ℝ :=
  A * ((n : ℝ) + n₀) ^ (1 - sharpnessDelta σ ε)

lemma sharpnessSolution_def (σ ε : ℝ) (n₀ : ℕ) (A : ℝ) (n : ℕ) :
    sharpnessSolution σ ε n₀ A n = A * ((n : ℝ) + n₀) ^ (1 - sharpnessDelta σ ε) := rfl

/-- Strict inequality $\delta < D$ when $\varepsilon > 0$. -/
theorem sharpnessDelta_lt_sharpnessDim (σ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    sharpnessDelta σ ε < sharpnessDim σ ε := by
  rw [sharpnessDelta_def, sharpnessDim_def]; linarith

/-- Exponent identity $\sigma - 1 - \delta \sigma = -\delta - 2 - \rho$. -/
theorem sharpness_exponent_identity {σ : ℝ} (hσ : 1 < σ) (ε : ℝ) :
    σ - 1 - sharpnessDelta σ ε * σ = -sharpnessDelta σ ε - 2 - sharpnessRho σ ε := by
  rw [sharpnessDelta_def, sharpnessRho_def]
  have hne : σ - 1 ≠ 0 := (sub_pos.mpr hσ).ne'
  field_simp [hne]; ring

/-- Factorization $u(n) / H(n) = A f(n)$ for $n_0 \ge 1$. -/
lemma sharpnessProfile_div_harmonic (σ ε : ℝ) {n₀ : ℕ} (hn₀ : 1 ≤ n₀) (A : ℝ) (n : ℕ) :
    sharpnessSolution σ ε n₀ A n / sharpnessHarmonic n₀ n = A * sharpnessProfile σ ε n₀ n := by
  rw [sharpnessSolution_def, sharpnessHarmonic_def, sharpnessProfile_def]
  have hm_pos : (0 : ℝ) < (n : ℝ) + n₀ := by
    have : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr (by omega)
    linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [mul_div_assoc]; congr 1
  rw [show (1 - sharpnessDelta σ ε : ℝ) = -sharpnessDelta σ ε + 1 by ring, Real.rpow_add hm_pos,
    Real.rpow_one, mul_div_cancel_right₀ _ hm_pos.ne']

/-- Exact identity for $\Delta_H f(n)$ at $n \ge 1$ in terms of $u = 1 / (n + n_0)$. -/
lemma muHLaplacian_sharpnessProfile_succ_eq (σ ε : ℝ) {n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    (n : ℕ) (hn : 1 ≤ n) :
    let m : ℝ := (n : ℝ) + n₀
    let u : ℝ := 1 / m
    let α : ℝ := sharpnessEdgeSeq σ ε n /
      (sharpnessEdgeSeq σ ε n + sharpnessEdgeSeq σ ε (n - 1))
    let β : ℝ := sharpnessEdgeSeq σ ε (n - 1) /
      (sharpnessEdgeSeq σ ε n + sharpnessEdgeSeq σ ε (n - 1))
    let δ : ℝ := sharpnessDelta σ ε
    let gp : ℝ := ((1 + u) ^ (1 - δ) - 1 - u) / u
    let gm : ℝ := ((1 - u) ^ (1 - δ) - 1 + u) / u
    muHLaplacian (sharpnessWeight σ ε) (sharpnessMeasure σ ε) (sharpnessHarmonic n₀)
      (sharpnessProfile σ ε n₀) n =
      m ^ (-δ - 1) * (α * gp + β * gm) := by
  classical
  have : (supportGraph (sharpnessWeight σ ε) (isGraphWeight_sharpnessWeight σ ε)).LocallyFinite :=
    locallyFiniteSupportGraph (isGraphWeight_sharpnessWeight σ ε)
      (isLocallyFiniteWeight_sharpnessWeight σ ε)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [muHLaplacian_eq_sum_neighborFinset (isGraphWeight_sharpnessWeight σ ε),
    neighborFinset_sharpnessWeight_succ, Finset.sum_pair (by omega), sharpnessMeasure_succ,
    sharpnessWeight_succ_self, sharpnessWeight_self_succ]
  simp only [Nat.succ_sub_one, sharpnessHarmonic_def, sharpnessProfile_def]
  set m : ℝ := (k : ℝ) + 1 + (n₀ : ℝ)
  set δ : ℝ := sharpnessDelta σ ε
  have hm_ge_2 : 2 ≤ m := by
    have hn1 : (1 : ℝ) ≤ (n₀ : ℝ) := by exact_mod_cast hn₀
    dsimp [m]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hm_pos : 0 < m := by linarith
  have hsum_pos : 0 < sharpnessEdgeSeq σ ε (k + 1) + sharpnessEdgeSeq σ ε k :=
    add_pos (sharpnessEdgeSeq_pos σ ε (k + 1)) (sharpnessEdgeSeq_pos σ ε k)
  have heq_m1 : ((k : ℝ) + n₀) = m - 1 := by dsimp [m]; ring
  have h_rpow_step (s : ℝ) (hms : 0 < m + s) :
      m ^ (-δ - 1) * (((1 + s / m) ^ (1 - δ) - 1 - s / m) / (1 / m)) =
        (m + s) * ((m + s) ^ (-δ) - m ^ (-δ)) / m := by
    have h1s : (1 + s / m) ^ (1 - δ) = ((m + s) / m) ^ (1 - δ) := by
      congr 1; field_simp [hm_pos.ne']
    rw [h1s, Real.div_rpow hms.le hm_pos.le]
    have h_m_pow : m ^ (1 - δ) = m * m ^ (-δ) := by
      rw [show (1 - δ : ℝ) = 1 + (-δ) by ring, Real.rpow_add hm_pos, Real.rpow_one]
    have h_ms_pow : (m + s) ^ (1 - δ) = (m + s) * (m + s) ^ (-δ) := by
      rw [show (1 - δ : ℝ) = 1 + (-δ) by ring, Real.rpow_add hms, Real.rpow_one]
    have h_m_inv : m ^ (-δ - 1) = m ^ (-δ) / m := by
      rw [sub_eq_add_neg, Real.rpow_add hm_pos, Real.rpow_neg_one, div_eq_mul_inv]
    rw [h_m_pow, h_ms_pow, h_m_inv]
    have hmp : m ^ (-δ) ≠ 0 := (Real.rpow_pos_of_pos hm_pos _).ne'
    field_simp [hm_pos.ne', hmp]; ring
  have hrpow_p := h_rpow_step 1 (by linarith)
  have hrpow_m : m ^ (-δ - 1) * (((1 - 1 / m) ^ (1 - δ) - 1 + 1 / m) / (1 / m)) =
      (m - 1) * ((m - 1) ^ (-δ) - m ^ (-δ)) / m := by
    simpa [sub_eq_add_neg, neg_div] using h_rpow_step (-1) (by linarith)
  set c₁ := sharpnessEdgeSeq σ ε (k + 1)
  set c₀ := sharpnessEdgeSeq σ ε k
  have hLHS : 1 / (m ^ 2 * (c₁ + c₀)) *
      (c₀ * m * ((k : ℝ) + n₀) * (((k : ℝ) + n₀) ^ (-δ) - m ^ (-δ)) +
       c₁ * m * (m + 1) * ((m + 1) ^ (-δ) - m ^ (-δ))) =
      m ^ (-δ - 1) * (c₁ / (c₁ + c₀) * (((1 + 1 / m) ^ (1 - δ) - 1 - 1 / m) / (1 / m)) +
        c₀ / (c₁ + c₀) * (((1 - 1 / m) ^ (1 - δ) - 1 + 1 / m) / (1 / m))) := by
    have h_rhs_eq : m ^ (-δ - 1) *
        (c₁ / (c₁ + c₀) * (((1 + 1 / m) ^ (1 - δ) - 1 - 1 / m) / (1 / m)) +
         c₀ / (c₁ + c₀) * (((1 - 1 / m) ^ (1 - δ) - 1 + 1 / m) / (1 / m))) =
        c₁ / (c₁ + c₀) * ((m + 1) * ((m + 1) ^ (-δ) - m ^ (-δ)) / m) +
        c₀ / (c₁ + c₀) * ((m - 1) * ((m - 1) ^ (-δ) - m ^ (-δ)) / m) := by
      rw [mul_add, ← mul_assoc, mul_comm (m ^ (-δ - 1)) (c₁ / (c₁ + c₀)), mul_assoc, hrpow_p,
        ← mul_assoc, mul_comm (m ^ (-δ - 1)) (c₀ / (c₁ + c₀)), mul_assoc, hrpow_m]
    rw [h_rhs_eq, heq_m1]; field_simp [hm_pos.ne', hsum_pos.ne']; ring
  have ha : ((k : ℝ) + (1 + (n₀ : ℝ))) = m := by dsimp [m]; ring
  have hb : ((k : ℝ) + (2 + (n₀ : ℝ))) = m + 1 := by dsimp [m]; ring
  push_cast
  simpa only [add_assoc, div_div, ha, hb] using hLHS

/-- Derivative calculations for $\psi(t) = (1 + t)^{1 - \delta}$ on $[-1/2, 1/2]$, giving a
third-order Taylor remainder bound. -/
lemma rpow_one_sub_taylor_bound (δ : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
      |(1 + t) ^ (1 - δ) - (1 + (1 - δ) * t + (δ * (δ - 1) / 2) * t ^ 2)| ≤ M * |t| ^ 3 := by
  let ψ : ℝ → ℝ := fun t ↦ (1 + t) ^ (1 - δ)
  let ψ₁ : ℝ → ℝ := fun t ↦ (1 - δ) * (1 + t) ^ (-δ)
  let ψ₂ : ℝ → ℝ := fun t ↦ δ * (δ - 1) * (1 + t) ^ (-δ - 1)
  let ψ₃ : ℝ → ℝ := fun t ↦ -δ * (δ - 1) * (δ + 1) * (1 + t) ^ (-δ - 2)
  let I : Set ℝ := Set.Ioi (-1 : ℝ)
  have hI_mem : ∀ t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), t ∈ I := fun t ht ↦ by
    change -1 < t; linarith [ht.1]
  have h1p_pos : ∀ t ∈ I, 0 < 1 + t := fun _ ht ↦ by linarith [Set.mem_Ioi.mp ht]
  have hd0 : ∀ t ∈ I, HasDerivAt ψ (ψ₁ t) t := fun t ht ↦ by
    refine (((hasDerivAt_id t).const_add 1).rpow_const (p := 1 - δ)
      (Or.inl (h1p_pos t ht).ne')).congr_deriv ?_
    dsimp [ψ₁]; rw [one_mul, show (1 : ℝ) - δ - 1 = -δ by ring]
  have hd1 : ∀ t ∈ I, HasDerivAt ψ₁ (ψ₂ t) t := fun t ht ↦ by
    refine ((((hasDerivAt_id t).const_add 1).rpow_const (p := -δ)
      (Or.inl (h1p_pos t ht).ne')).const_mul (1 - δ)).congr_deriv ?_
    dsimp [ψ₂]; ring
  have hd2 : ∀ t ∈ I, HasDerivAt ψ₂ (ψ₃ t) t := fun t ht ↦ by
    refine ((((hasDerivAt_id t).const_add 1).rpow_const (p := -δ - 1)
      (Or.inl (h1p_pos t ht).ne')).const_mul (δ * (δ - 1))).congr_deriv ?_
    dsimp [ψ₃]
    rw [one_mul, show (-δ - 1 : ℝ) - 1 = -δ - 2 by ring,
      ← mul_assoc, show δ * (δ - 1) * (-δ - 1) = -δ * (δ - 1) * (δ + 1) by ring]
  have hcont3 : ContinuousOn ψ₃ (Set.Icc (-1 / 2 : ℝ) (1 / 2)) := by
    refine ContinuousOn.mul continuousOn_const
      ((continuousOn_const.add continuousOn_id).rpow_const fun t ht ↦ Or.inl ?_)
    change (1 + t) ≠ 0; linarith [ht.1]
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont3
  let M : ℝ := max M₀ 0 / 6
  refine ⟨M, div_nonneg (le_max_right _ _) (by norm_num), fun t ht ↦ ?_⟩
  rcases eq_or_ne t 0 with rfl | ht0
  · simp
  · have hcc_sub : Set.uIcc (0 : ℝ) t ⊆ Set.Icc (-1 / 2 : ℝ) (1 / 2) :=
      Set.uIcc_subset_Icc ⟨by norm_num, by norm_num⟩ ht
    have hcc_I : Set.uIcc (0 : ℝ) t ⊆ I := fun x hx ↦ hI_mem x (hcc_sub hx)
    have hcd3 : ContDiffOn ℝ 3 ψ (Set.uIcc 0 t) :=
      ContDiffOn.rpow_const_of_ne (contDiffOn_const.add contDiffOn_id) fun x hx ↦
        (h1p_pos x (hcc_I hx)).ne'
    obtain ⟨ξ, hξ, hlag⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (f := ψ) ht0.symm hcd3
    have hpoly : taylorWithinEval ψ 2 (Set.uIcc 0 t) 0 t =
        1 + (1 - δ) * t + (δ * (δ - 1) / 2) * t ^ 2 := by
      rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      have hu : UniqueDiffOn ℝ (Set.uIcc 0 t) := uniqueDiffOn_uIcc ht0.symm
      have h0mem : (0 : ℝ) ∈ Set.uIcc 0 t := Set.left_mem_uIcc
      have hev0 : iteratedDerivWithin 0 ψ (Set.uIcc 0 t) 0 = 1 := by
        simp [iteratedDerivWithin_zero, ψ]
      have hev1 : iteratedDerivWithin 1 ψ (Set.uIcc 0 t) 0 = 1 - δ := by
        rw [iteratedDerivWithin_one,
          (hd0 0 (by simp [I])).hasDerivWithinAt.derivWithin (hu 0 h0mem)]
        simp [ψ₁]
      have hd1_ev : derivWithin ψ (Set.uIcc 0 t) =ᶠ[𝓝[Set.uIcc 0 t] 0] ψ₁ := by
        filter_upwards [self_mem_nhdsWithin] with x hx
        exact (hd0 x (hcc_I hx)).hasDerivWithinAt.derivWithin (hu x hx)
      have hev2 : iteratedDerivWithin 2 ψ (Set.uIcc 0 t) 0 = δ * (δ - 1) := by
        rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
        have heq_d : derivWithin (derivWithin ψ (Set.uIcc 0 t)) (Set.uIcc 0 t) 0 =
            derivWithin ψ₁ (Set.uIcc 0 t) 0 := by
          rw [hd1_ev.derivWithin_eq]
          rw [(hd0 0 (by simp [I])).hasDerivWithinAt.derivWithin (hu 0 h0mem)]
        rw [heq_d, (hd1 0 (by simp [I])).hasDerivWithinAt.derivWithin (hu 0 h0mem)]
        simp [ψ₂]
      rw [hev0, hev1, hev2]; norm_num [Nat.factorial]; ring
    have hξ_uIcc : ξ ∈ Set.uIcc (0 : ℝ) t := Set.Ioo_subset_Icc_self hξ
    have hiter3 : iteratedDeriv 3 ψ ξ = ψ₃ ξ := by
      have hξ_I : ξ ∈ I := hcc_I hξ_uIcc
      have hξ_mem : I ∈ 𝓝 ξ := isOpen_Ioi.mem_nhds hξ_I
      have h_d1 : deriv ψ =ᶠ[𝓝 ξ] ψ₁ := by
        filter_upwards [hξ_mem] with x hx using (hd0 x hx).deriv
      have h_d2 : deriv (deriv ψ) =ᶠ[𝓝 ξ] ψ₂ := by
        filter_upwards [hξ_mem, h_d1.deriv] with x hx hderiv
        rw [hderiv]; exact (hd1 x hx).deriv
      rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_succ,
        iteratedDeriv_one, h_d2.deriv_eq]
      exact (hd2 ξ hξ_I).deriv
    rw [hpoly, hiter3] at hlag
    rw [hlag, Nat.factorial]
    have hψ₃_le : |ψ₃ ξ| ≤ max M₀ 0 :=
      (Real.norm_eq_abs _ ▸ hM₀ ξ (hcc_sub hξ_uIcc)).trans (le_max_left M₀ 0)
    have hfrac : |ψ₃ ξ| * |t| ^ 3 / 6 ≤ M * |t| ^ 3 := by
      dsimp [M]; linarith [mul_le_mul_of_nonneg_right hψ₃_le (pow_nonneg (abs_nonneg t) 3)]
    have h_abs_eq : |ψ₃ ξ * (t - 0) ^ (2 + 1) / ↑(Nat.succ 2 * Nat.factorial 2)| =
        |ψ₃ ξ| * |t| ^ 3 / 6 := by
      have hfac : (Nat.succ 2 * Nat.factorial 2 : ℕ) = 6 := by decide
      rw [hfac, sub_zero, abs_div, abs_mul, abs_pow]; norm_num
    exact h_abs_eq.symm ▸ hfrac

private lemma eventually_div_add_lt (n₀ : ℕ) (M ε' : ℝ) (hε' : 0 < ε') :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, (2 : ℝ) ≤ (n : ℝ) + n₀ ∧ M / ((n : ℝ) + n₀) < ε' := by
  let K : ℕ := max 2 (Nat.ceil (M / ε') + 1)
  refine ⟨K, fun n hn ↦ ?_⟩
  have hK2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast le_max_left 2 _
  have hKn : (K : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hk' : (Nat.ceil (M / ε') : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast le_max_right 2 _
  have hm_ge2 : (2 : ℝ) ≤ (n : ℝ) + n₀ := by linarith [Nat.cast_nonneg (α := ℝ) n₀]
  have hm_gt : M / ε' < (n : ℝ) + n₀ := by
    linarith [Nat.le_ceil (M / ε'), Nat.cast_nonneg (α := ℝ) n₀]
  refine ⟨hm_ge2, (div_lt_iff₀ (by linarith)).mpr ?_⟩
  linarith [(div_lt_iff₀ hε').mp hm_gt]

/-- Exponential ratio identity $c_n = c_{n-1} \exp((D - 1) \log(1 + 1/n))$ for $n \ge 1$. -/
lemma sharpnessEdgeSeq_eq_mul_exp (σ ε : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    sharpnessEdgeSeq σ ε n =
      sharpnessEdgeSeq σ ε (n - 1) *
        Real.exp ((sharpnessDim σ ε - 1) * Real.log (1 + 1 / (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_pos : (0 : ℝ) < 1 + 1 / (n : ℝ) := by positivity
  rw [sharpnessEdgeSeq_def, sharpnessEdgeSeq_def, Nat.cast_sub hn, Nat.cast_one, sub_add_cancel]
  have hdiv : ((n : ℝ) + 1) / (n : ℝ) = 1 + 1 / (n : ℝ) := by field_simp [hn_pos.ne']
  change ((n : ℝ) + 1) ^ (sharpnessDim σ ε - 1) =
    (n : ℝ) ^ (sharpnessDim σ ε - 1) *
      Real.exp ((sharpnessDim σ ε - 1) * Real.log (1 + 1 / (n : ℝ)))
  rw [mul_comm (sharpnessDim σ ε - 1) _, ← Real.rpow_def_of_pos hr_pos, ← hdiv,
    Real.div_rpow (by linarith) hn_pos.le]
  field_simp [(Real.rpow_pos_of_pos hn_pos (sharpnessDim σ ε - 1)).ne']

private lemma tendsto_add_mul_log_one_add_inv {n₀ : ℕ} (hn₀ : 1 ≤ n₀) :
    Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + n₀) * Real.log (1 + 1 / (n : ℝ)))
      Filter.atTop (nhds 1) := by
  have h_inv_m : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + n₀)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds)
  have h_n_div_m : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + n₀)) Filter.atTop (nhds 1) := by
    have h_eq : (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + n₀)) =
        fun n : ℕ ↦ 1 - (n₀ : ℝ) * (1 / ((n : ℝ) + n₀)) := by
      ext n
      have hm_pos : (0 : ℝ) < (n : ℝ) + n₀ := by
        have : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr (by omega)
        linarith [Nat.cast_nonneg (α := ℝ) n]
      field_simp [hm_pos.ne']; ring
    rw [h_eq]; simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul h_inv_m)
  have h_log_1 :
      Filter.Tendsto (fun t : ℝ ↦ Real.log (1 + t) / t) (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
    have hd : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) 1 0 :=
      (((hasDerivAt_id (0 : ℝ)).const_add 1).log (by norm_num)).congr_deriv (by norm_num)
    simpa [slope_def_field, div_eq_inv_mul] using hd.tendsto_slope_zero
  have h_inv_n : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) Filter.atTop (nhdsWithin 0 {0}ᶜ) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop, by
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      exact one_div_ne_zero (Nat.cast_ne_zero.mpr (by omega))⟩
  have h_n_log : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.log (1 + 1 / (n : ℝ)))
      Filter.atTop (nhds 1) := by
    refine Filter.Tendsto.congr' ?_ (h_log_1.comp h_inv_n)
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [Function.comp_apply]; field_simp [hn_ne]
  have hdiv_t := h_n_log.div h_n_div_m one_ne_zero
  rw [div_one] at hdiv_t
  refine Filter.Tendsto.congr' ?_ hdiv_t
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm_pos : (0 : ℝ) < (n : ℝ) + n₀ := by
    have : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr (by omega)
    linarith
  dsimp only [Pi.div_apply]; field_simp [hn_ne, hm_pos.ne']

private lemma tendsto_mul_sharpnessEdgeSeq_diff_div_add {σ ε : ℝ} (hσ : 1 < σ) (hε : 0 < ε)
    {n₀ : ℕ} (hn₀ : 1 ≤ n₀) :
    Filter.Tendsto
      (fun n : ℕ ↦ ((n : ℝ) + n₀) *
        ((sharpnessEdgeSeq σ ε n - sharpnessEdgeSeq σ ε (n - 1)) /
         (sharpnessEdgeSeq σ ε n + sharpnessEdgeSeq σ ε (n - 1))))
      Filter.atTop (nhds ((sharpnessDim σ ε - 1) / 2)) := by
  let D : ℝ := sharpnessDim σ ε
  let x (n : ℕ) : ℝ := (D - 1) * Real.log (1 + 1 / (n : ℝ))
  have hD_gt : 1 < D := one_lt_sharpnessDim hσ hε
  have h_log_tendsto := tendsto_add_mul_log_one_add_inv hn₀
  have h_exp : Filter.Tendsto
      (fun n : ℕ ↦ (Real.exp (x n) - 1) / (Real.exp (x n) + 1) / x n)
      Filter.atTop (nhds (1 / 2)) := by
    have hd : HasDerivAt (fun t : ℝ ↦ (Real.exp t - 1) / (Real.exp t + 1)) (1 / 2) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp t - 1) 1 0 := by
        simpa using (Real.hasDerivAt_exp 0).sub_const 1
      have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp t + 1) 1 0 := by
        simpa using (Real.hasDerivAt_exp 0).add_const 1
      exact (h1.div h2 (by norm_num : Real.exp 0 + 1 ≠ 0)).congr_deriv (by norm_num)
    have ht0 : Filter.Tendsto (fun t : ℝ ↦ ((Real.exp t - 1) / (Real.exp t + 1)) / t)
        (nhdsWithin 0 {0}ᶜ) (nhds (1 / 2)) := by
      simpa [slope_def_field, div_eq_inv_mul] using hd.tendsto_slope_zero
    have h_arg : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / (n : ℝ)) Filter.atTop (nhds 1) := by
      have hinv : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hinv
    have h_x_nhds : Filter.Tendsto x Filter.atTop (nhdsWithin 0 {0}ᶜ) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have h_log0 : Filter.Tendsto (fun n : ℕ ↦ Real.log ((1 : ℝ) + 1 / (n : ℝ)))
            Filter.atTop (nhds 0) := by
          have h1 := (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp h_arg
          rwa [Real.log_one] at h1
        simpa [x] using (tendsto_const_nhds (x := D - 1)).mul h_log0
      · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        refine (mul_pos (sub_pos.mpr hD_gt) (Real.log_pos ?_)).ne'
        have : (0 : ℝ) < 1 / (n : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr (by omega))
        linarith
    exact ht0.comp h_x_nhds
  have heq :
      (fun n : ℕ ↦ ((n : ℝ) + n₀) *
        ((sharpnessEdgeSeq σ ε n - sharpnessEdgeSeq σ ε (n - 1)) /
         (sharpnessEdgeSeq σ ε n + sharpnessEdgeSeq σ ε (n - 1)))) =ᶠ[Filter.atTop]
      fun n : ℕ ↦ (D - 1) * (((n : ℝ) + n₀) * Real.log (1 + 1 / (n : ℝ))) *
        ((Real.exp (x n) - 1) / (Real.exp (x n) + 1) / x n) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_ne : x n ≠ 0 := (mul_pos (sub_pos.mpr hD_gt) (Real.log_pos (by
      have : 0 < 1 / (n : ℝ) := one_div_pos.mpr hn_pos; linarith))).ne'
    have hcprev_pos : 0 < sharpnessEdgeSeq σ ε (n - 1) := sharpnessEdgeSeq_pos σ ε (n - 1)
    have hexp_p1 : 0 < Real.exp (x n) + 1 := by positivity
    rw [sharpnessEdgeSeq_eq_mul_exp σ ε hn]
    set c := sharpnessEdgeSeq σ ε (n - 1)
    set E := Real.exp (x n)
    set L := Real.log (1 + 1 / (n : ℝ))
    have h_id1 : (c * E - c) / (c * E + c) = (E - 1) / (E + 1) := by
      field_simp [hcprev_pos.ne', hexp_p1.ne']
    have h_id2 : ((n : ℝ) + n₀) * ((E - 1) / (E + 1)) =
        (D - 1) * (((n : ℝ) + n₀) * L) * ((E - 1) / (E + 1) / ((D - 1) * L)) := by
      have hL : L ≠ 0 := fun h0 ↦ hlog_ne (by change (D - 1) * L = 0; rw [h0, mul_zero])
      have hD1 : D - 1 ≠ 0 := (sub_pos.mpr hD_gt).ne'
      field_simp [hlog_ne, hL, hD1, hexp_p1.ne']
    exact (congrArg (((n : ℝ) + n₀) * ·) h_id1).trans h_id2
  refine Filter.Tendsto.congr' heq.symm ?_
  have hmul := ((tendsto_const_nhds (x := D - 1)).mul h_log_tendsto).mul h_exp
  rwa [show (D - 1) * 1 * (1 / 2) = (D - 1) / 2 by ring] at hmul

private lemma tendsto_sharpnessProfile_diff_quotients (δ : ℝ) (n₀ : ℕ) :
    Filter.Tendsto
      (fun n : ℕ ↦ ((n : ℝ) + n₀) *
        ((((1 + 1 / ((n : ℝ) + n₀)) ^ (1 - δ) - 1 - 1 / ((n : ℝ) + n₀)) /
          (1 / ((n : ℝ) + n₀))) - (-δ)))
      Filter.atTop (nhds (δ * (δ - 1) / 2)) ∧
    Filter.Tendsto
      (fun n : ℕ ↦ ((n : ℝ) + n₀) *
        ((((1 - 1 / ((n : ℝ) + n₀)) ^ (1 - δ) - 1 + 1 / ((n : ℝ) + n₀)) /
          (1 / ((n : ℝ) + n₀))) - δ))
      Filter.atTop (nhds (δ * (δ - 1) / 2)) := by
  obtain ⟨M, -, hTaylor⟩ := rpow_one_sub_taylor_bound δ
  have h_gen (s : ℝ) (hs : s ^ 2 = 1) (hs_abs : |s| = 1) :
      Filter.Tendsto
        (fun n : ℕ ↦ ((n : ℝ) + n₀) *
          ((((1 + s * (1 / ((n : ℝ) + n₀))) ^ (1 - δ) - 1 - s * (1 / ((n : ℝ) + n₀))) /
            (1 / ((n : ℝ) + n₀))) - (-s * δ)))
        Filter.atTop (nhds (δ * (δ - 1) / 2)) := by
    rw [Metric.tendsto_atTop]
    intro ε' hε'
    obtain ⟨N₀, hN₀⟩ := eventually_div_add_lt n₀ M ε' hε'
    refine ⟨N₀, fun n hn ↦ ?_⟩
    obtain ⟨hm2, hMlt⟩ := hN₀ n hn
    set u : ℝ := 1 / ((n : ℝ) + n₀)
    have hu_pos : 0 < u := one_div_pos.mpr (by linarith)
    have hu_le : u ≤ 1 / 2 := by dsimp [u]; rw [div_le_iff₀ (by linarith)]; linarith
    have hsu_abs : |s * u| = u := by rw [abs_mul, hs_abs, one_mul, abs_of_pos hu_pos]
    have hsu_bd := abs_le.mp (hsu_abs.trans_le hu_le)
    have ht := hTaylor (s * u) ⟨by linarith [hsu_bd.1], hsu_bd.2⟩
    rw [hsu_abs] at ht
    have heq_in : ((n : ℝ) + n₀) *
        ((((1 + s * u) ^ (1 - δ) - 1 - s * u) / u) - (-s * δ)) - (δ * (δ - 1) / 2) =
        ((1 + s * u) ^ (1 - δ) -
          (1 + (1 - δ) * (s * u) + (δ * (δ - 1) / 2) * (s * u) ^ 2)) / u ^ 2 := by
      have hm_ne : (n : ℝ) + n₀ ≠ 0 := by linarith
      have hs2 : (s * u) ^ 2 = u ^ 2 := by rw [mul_pow, hs, one_mul]
      rw [hs2]; dsimp [u]; field_simp [hm_ne]; ring
    rw [Real.dist_eq, heq_in, abs_div, abs_of_pos (sq_pos_of_pos hu_pos)]
    have h_le : |(1 + s * u) ^ (1 - δ) -
        (1 + (1 - δ) * (s * u) + δ * (δ - 1) / 2 * (s * u) ^ 2)| / u ^ 2 ≤ M * u := by
      rw [div_le_iff₀ (sq_pos_of_pos hu_pos)]
      linarith [ht, show M * u ^ 3 = M * u * u ^ 2 by ring]
    exact lt_of_le_of_lt h_le (by dsimp [u]; rwa [mul_one_div])
  exact ⟨by simpa [one_mul] using h_gen 1 (by norm_num) (by norm_num),
    by simpa [neg_one_mul, sub_eq_add_neg] using h_gen (-1) (by norm_num) (by norm_num)⟩

/-- Exact asymptotic $\lim_{n \to \infty} (n + n_0)^{\delta + 2} \Delta_H f(n) =
\frac{\delta (\delta - D)}{2}$ when $\sigma > 1$, $\varepsilon > 0$, and $n_0 \ge 1$. -/
theorem tendsto_muHLaplacian_sharpnessProfile {σ ε : ℝ} (hσ : 1 < σ) (hε : 0 < ε)
    {n₀ : ℕ} (hn₀ : 1 ≤ n₀) :
    Filter.Tendsto
      (fun n : ℕ ↦ ((n : ℝ) + n₀) ^ (sharpnessDelta σ ε + 2) *
        muHLaplacian (sharpnessWeight σ ε) (sharpnessMeasure σ ε) (sharpnessHarmonic n₀)
          (sharpnessProfile σ ε n₀) n)
      Filter.atTop
      (nhds (sharpnessDelta σ ε * (sharpnessDelta σ ε - sharpnessDim σ ε) / 2)) := by
  let D : ℝ := sharpnessDim σ ε
  let δ : ℝ := sharpnessDelta σ ε
  let c := sharpnessEdgeSeq σ ε
  have h_inv_tendsto :
      Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + n₀)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds)
  have h_diff_tendsto := tendsto_mul_sharpnessEdgeSeq_diff_div_add hσ hε hn₀
  obtain ⟨h_gp_tendsto, h_gm_tendsto⟩ := tendsto_sharpnessProfile_diff_quotients δ n₀
  have h_alpha_tendsto : Filter.Tendsto (fun n : ℕ ↦ c n / (c n + c (n - 1)))
      Filter.atTop (nhds (1 / 2)) := by
    have heq : (fun n : ℕ ↦ c n / (c n + c (n - 1))) =ᶠ[Filter.atTop]
        fun n : ℕ ↦ 1 / 2 + (1 / 2) * ((1 / ((n : ℝ) + n₀)) *
          (((n : ℝ) + n₀) * ((c n - c (n - 1)) / (c n + c (n - 1))))) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with n _
      have hsum_pos : 0 < c n + c (n - 1) :=
        add_pos (sharpnessEdgeSeq_pos σ ε n) (sharpnessEdgeSeq_pos σ ε (n - 1))
      have hm_pos : (0 : ℝ) < (n : ℝ) + n₀ := by
        have : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr (by omega)
        linarith [Nat.cast_nonneg (α := ℝ) n]
      field_simp [hsum_pos.ne', hm_pos.ne']; ring
    refine Filter.Tendsto.congr' heq.symm ?_
    have hmul0 := (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul (h_inv_tendsto.mul h_diff_tendsto)
    rw [zero_mul, mul_zero] at hmul0
    simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).add hmul0
  have h_beta_tendsto : Filter.Tendsto (fun n : ℕ ↦ c (n - 1) / (c n + c (n - 1)))
      Filter.atTop (nhds (1 / 2)) := by
    have heq : (fun n : ℕ ↦ c (n - 1) / (c n + c (n - 1))) =ᶠ[Filter.atTop]
        fun n : ℕ ↦ 1 - c n / (c n + c (n - 1)) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with n _
      have hsum_pos : 0 < c n + c (n - 1) :=
        add_pos (sharpnessEdgeSeq_pos σ ε n) (sharpnessEdgeSeq_pos σ ε (n - 1))
      field_simp [hsum_pos.ne']; ring
    refine Filter.Tendsto.congr' heq.symm ?_
    have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub h_alpha_tendsto
    rwa [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hsub
  have h_main_eq :
      (fun n : ℕ ↦ ((n : ℝ) + n₀) ^ (δ + 2) *
        muHLaplacian (sharpnessWeight σ ε) (sharpnessMeasure σ ε) (sharpnessHarmonic n₀)
          (sharpnessProfile σ ε n₀) n) =ᶠ[Filter.atTop]
      fun n : ℕ ↦ -(δ * (((n : ℝ) + n₀) * ((c n - c (n - 1)) / (c n + c (n - 1))))) +
        (c n / (c n + c (n - 1))) *
          (((n : ℝ) + n₀) * ((((1 + 1 / ((n : ℝ) + n₀)) ^ (1 - δ) - 1 - 1 / ((n : ℝ) + n₀)) /
            (1 / ((n : ℝ) + n₀))) - (-δ))) +
        (c (n - 1) / (c n + c (n - 1))) *
          (((n : ℝ) + n₀) * ((((1 - 1 / ((n : ℝ) + n₀)) ^ (1 - δ) - 1 + 1 / ((n : ℝ) + n₀)) /
            (1 / ((n : ℝ) + n₀))) - δ)) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    rw [muHLaplacian_sharpnessProfile_succ_eq σ ε hn₀ n hn]
    set m : ℝ := (n : ℝ) + n₀
    have hm_pos : 0 < m := by
      have : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr (by omega)
      dsimp [m]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hm_pow : m ^ (δ + 2) * m ^ (-δ - 1) = m := by
      rw [← Real.rpow_add hm_pos, show δ + 2 + (-δ - 1) = 1 by ring, Real.rpow_one]
    have hsum_pos : 0 < c n + c (n - 1) :=
      add_pos (sharpnessEdgeSeq_pos σ ε n) (sharpnessEdgeSeq_pos σ ε (n - 1))
    change m ^ (δ + 2) * (m ^ (-δ - 1) * _) = _
    rw [← mul_assoc, hm_pow]; dsimp only [c, δ] at hsum_pos ⊢; field_simp [hsum_pos.ne']; ring
  refine Filter.Tendsto.congr' h_main_eq.symm ?_
  have hlim := ((tendsto_const_nhds (x := δ)).mul h_diff_tendsto).neg.add
    (h_alpha_tendsto.mul h_gp_tendsto) |>.add (h_beta_tendsto.mul h_gm_tendsto)
  have hlim_val : -(δ * ((D - 1) / 2)) + 1 / 2 * (δ * (δ - 1) / 2) + 1 / 2 * (δ * (δ - 1) / 2) =
      sharpnessDelta σ ε * (sharpnessDelta σ ε - sharpnessDim σ ε) / 2 := by dsimp [D, δ]; ring
  rwa [hlim_val] at hlim

end ProfileAsymptotics

end Papers.arxiv_2606_19650
