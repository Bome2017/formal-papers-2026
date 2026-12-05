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

public import Papers.arxiv_2606_19650.SharpnessAsymptotics

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Sharpness of the Capacitary Growth Exponent: Uniform Bound and Positive Solution

This module completes Section 6 of Mohamed Jleli and Bessem Samet, *A Capacitary Approach to
Semilinear Elliptic Inequalities with Potentials on Weighted Graphs* (`arXiv:2606.19650v1`),
proving the uniform upper bound $\Delta_H f(n) \le -C_1 (n + n_0)^{-\delta - 2}$ and constructing a
strictly positive global solution $u > 0$ to $\Delta u + w u + v u^\sigma \le 0$ on the weighted
half-line $(\mathbb{N}, \omega, \mu)$ whenever the capacitary growth exponent exceeds the critical
exponent $2\sigma / (\sigma - 1)$ by $\varepsilon > 0$. All results are proved under standard Lean
axioms.

## Main declarations

- **Uniform $H$-Laplacian upper bound**:
  `Papers.arxiv_2606_19650.exists_muHLaplacian_sharpnessProfile_le`.
- **Main sharpness theorem**:
  `Papers.arxiv_2606_19650.exists_pos_solution_sharpness`.

## Source correspondence

Corresponds to `article.tex` (`arXiv:2606.19650v1`),
Section 6, including `\eqref{Pb-ex2}`, `\eqref{DeltaH-power-ex2}`, and
`\eqref{A-small-ex2}`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped ENNReal Topology

namespace Papers.arxiv_2606_19650

open WeightedGraph

section PositiveSolution

private lemma exists_exp_div_add_lower_bound {c : ℝ} (hc : 0 < c) :
    Monotone (fun t : ℝ ↦ (Real.exp (2 * t) - 1) / (Real.exp (2 * t) + 1)) ∧
    ∃ θ₀ > (0 : ℝ), 0 < (Real.exp (2 * θ₀) - 1) / (Real.exp (2 * θ₀) + 1) ∧
      ∀ t : ℝ, 0 ≤ t → t ≤ θ₀ →
        (1 - c) * t ≤ (Real.exp (2 * t) - 1) / (Real.exp (2 * t) + 1) := by
  have htanh_mono : Monotone (fun t : ℝ ↦ (Real.exp (2 * t) - 1) / (Real.exp (2 * t) + 1)) := by
    intro a b hab
    have h1 : Real.exp (2 * a) ≤ Real.exp (2 * b) := Real.exp_le_exp.mpr (by linarith)
    have hpa : 0 < Real.exp (2 * a) + 1 := by positivity
    have hpb : 0 < Real.exp (2 * b) + 1 := by positivity
    rw [div_le_div_iff₀ hpa hpb]
    nlinarith
  have h_deriv_tanh :
      Filter.Tendsto (fun t : ℝ ↦ ((Real.exp (2 * t) - 1) / (Real.exp (2 * t) + 1)) / t)
        (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
    have h_f : HasDerivAt (fun t : ℝ ↦ (Real.exp (2 * t) - 1) / (Real.exp (2 * t) + 1)) 1 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (2 * t) - 1) 2 0 :=
        (((hasDerivAt_id (0 : ℝ)).const_mul 2).exp.sub_const 1).congr_deriv (by norm_num)
      have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (2 * t) + 1) 2 0 :=
        (((hasDerivAt_id (0 : ℝ)).const_mul 2).exp.add_const 1).congr_deriv (by norm_num)
      exact (h1.div h2 (by norm_num : Real.exp (2 * 0) + 1 ≠ 0)).congr_deriv (by norm_num)
    simpa [slope_def_field, div_eq_inv_mul] using h_f.tendsto_slope_zero
  rw [Metric.tendsto_nhdsWithin_nhds] at h_deriv_tanh
  obtain ⟨θ, hθ_pos, hθ_bound⟩ := h_deriv_tanh c hc
  refine ⟨htanh_mono, θ / 2, half_pos hθ_pos, ?_, fun t ht0 htθ ↦ ?_⟩
  · have hgt : 1 < Real.exp (2 * (θ / 2)) := Real.one_lt_exp_iff.mpr (by linarith)
    exact div_pos (by linarith) (by positivity)
  · rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · simp
    · have hdist : dist t 0 < θ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
        linarith
      have hle := hθ_bound ht_pos.ne' hdist
      rw [Real.dist_eq] at hle
      have h1 := (abs_lt.mp hle).1
      exact (le_div_iff₀ ht_pos).mp (by linarith)

private lemma muHLaplacian_sharpnessProfile_zero_le (σ ε : ℝ)
    (hδ_pos : 0 < sharpnessDelta σ ε) {n₀ : ℕ} (hn₀_ge_2 : (2 : ℝ) ≤ (n₀ : ℝ)) {C₁ : ℝ}
    (hC₁_le : C₁ ≤ sharpnessDelta σ ε * 2 ^ (-sharpnessDelta σ ε)) :
    muHLaplacian (sharpnessWeight σ ε) (sharpnessMeasure σ ε) (sharpnessHarmonic n₀)
      (sharpnessProfile σ ε n₀) 0 ≤
      -C₁ * (((0 : ℕ) : ℝ) + n₀) ^ (-sharpnessDelta σ ε - 2) := by
  classical
  let δ : ℝ := sharpnessDelta σ ε
  have hn₀_pos : (0 : ℝ) < (n₀ : ℝ) := by linarith
  have : (supportGraph (sharpnessWeight σ ε) (isGraphWeight_sharpnessWeight σ ε)).LocallyFinite :=
    locallyFiniteSupportGraph (isGraphWeight_sharpnessWeight σ ε)
      (isLocallyFiniteWeight_sharpnessWeight σ ε)
  rw [muHLaplacian_eq_sum_neighborFinset (isGraphWeight_sharpnessWeight σ ε),
    neighborFinset_sharpnessWeight_zero, Finset.sum_singleton, sharpnessMeasure_zero,
    sharpnessWeight_self_succ, sharpnessEdgeSeq_zero, sharpnessHarmonic_def,
    sharpnessProfile_def]
  simp only [CharP.cast_eq_zero, zero_add, Nat.cast_one]
  have h_mvt : ∃ c ∈ Set.Ioo (n₀ : ℝ) ((n₀ : ℝ) + 1),
      ((n₀ : ℝ) + 1) ^ (-δ) - (n₀ : ℝ) ^ (-δ) =
        (-δ * c ^ (-δ - 1)) * (((n₀ : ℝ) + 1) - (n₀ : ℝ)) := by
    have h_res := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (-δ))
      (fun t : ℝ ↦ -δ * t ^ (-δ - 1)) (by linarith : (n₀ : ℝ) < (n₀ : ℝ) + 1)
      (ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl (by linarith [hx.1]))
      (fun x hx ↦ (Real.hasDerivAt_rpow_const
        (Or.inl (by linarith [hx.1] : x ≠ 0))).congr_deriv rfl)
    obtain ⟨c, hc_mem, hc_eq⟩ := h_res
    refine ⟨c, hc_mem, ?_⟩
    have hne : ((n₀ : ℝ) + 1) - (n₀ : ℝ) ≠ 0 := by linarith
    exact (div_eq_iff hne).mp hc_eq.symm
  obtain ⟨c, hc_mem, hc_eq⟩ := h_mvt
  have hc_pos : 0 < c := by linarith [hc_mem.1]
  have hc_le : c ≤ 2 * (n₀ : ℝ) := by linarith [hc_mem.2, hn₀_ge_2]
  have hc_rpow : (2 * (n₀ : ℝ)) ^ (-δ - 1) ≤ c ^ (-δ - 1) :=
    Real.rpow_le_rpow_of_nonpos hc_pos hc_le (by linarith)
  have h_diff_le : ((n₀ : ℝ) + 1) ^ (-δ) - (n₀ : ℝ) ^ (-δ) ≤
      -δ * (2 * (n₀ : ℝ)) ^ (-δ - 1) := by
    rw [hc_eq, add_sub_cancel_left, mul_one]
    nlinarith [hδ_pos]
  have h_lhs_eq' : 1 / ((n₀ : ℝ) ^ 2 * 1) *
      (1 * (n₀ : ℝ) * (1 + (n₀ : ℝ)) * ((1 + (n₀ : ℝ)) ^ (-δ) - (n₀ : ℝ) ^ (-δ))) ≤
      -δ * (2 * (n₀ : ℝ)) ^ (-δ - 1) := by
    have hge1 : 1 ≤ ((n₀ : ℝ) + 1) / (n₀ : ℝ) := by
      rw [one_le_div hn₀_pos]; linarith
    have hneg_diff : ((n₀ : ℝ) + 1) ^ (-δ) - (n₀ : ℝ) ^ (-δ) ≤ 0 := by
      have hpos_rpow : 0 < (2 * (n₀ : ℝ)) ^ (-δ - 1) := by positivity
      nlinarith [h_diff_le]
    have h_mul : (((n₀ : ℝ) + 1) / (n₀ : ℝ)) * (((n₀ : ℝ) + 1) ^ (-δ) - (n₀ : ℝ) ^ (-δ)) ≤
        1 * (((n₀ : ℝ) + 1) ^ (-δ) - (n₀ : ℝ) ^ (-δ)) :=
      mul_le_mul_of_nonpos_right hge1 hneg_diff
    have h_eq1 : 1 * (((n₀ : ℝ) + 1) ^ (-δ) - (n₀ : ℝ) ^ (-δ)) ≤
        -δ * (2 * (n₀ : ℝ)) ^ (-δ - 1) := by linarith
    rw [show (1 + (n₀ : ℝ)) = (n₀ : ℝ) + 1 by ring]
    have h_alg : 1 / ((n₀ : ℝ) ^ 2 * 1) *
          (1 * (n₀ : ℝ) * ((n₀ : ℝ) + 1) * (((n₀ : ℝ) + 1) ^ (-δ) - (n₀ : ℝ) ^ (-δ))) =
        (((n₀ : ℝ) + 1) / (n₀ : ℝ)) * (((n₀ : ℝ) + 1) ^ (-δ) - (n₀ : ℝ) ^ (-δ)) := by
      field_simp [hn₀_pos.ne']
    exact h_alg ▸ (h_mul.trans h_eq1)
  have h_pow_id : (2 * (n₀ : ℝ)) ^ (-δ - 1) = (2 ^ (-δ) / 2) * (n₀ : ℝ) ^ (-δ - 1) := by
    rw [Real.mul_rpow zero_le_two hn₀_pos.le, sub_eq_add_neg,
      Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_neg_one, div_eq_mul_inv, mul_assoc]
  have h_final0 : -δ * (2 * (n₀ : ℝ)) ^ (-δ - 1) ≤ -C₁ * (n₀ : ℝ) ^ (-δ - 2) := by
    rw [h_pow_id]
    have hn₀_step : 2 * (n₀ : ℝ) ^ (-δ - 2) ≤ (n₀ : ℝ) ^ (-δ - 1) := by
      rw [show (-δ - 1 : ℝ) = (-δ - 2) + 1 by ring, Real.rpow_add hn₀_pos, Real.rpow_one]
      nlinarith [Real.rpow_pos_of_pos hn₀_pos (-δ - 2), hn₀_ge_2]
    calc -δ * ((2 : ℝ) ^ (-δ) / 2 * (n₀ : ℝ) ^ (-δ - 1))
        = -(δ * (2 : ℝ) ^ (-δ) / 2) * (n₀ : ℝ) ^ (-δ - 1) := by ring
      _ ≤ -(δ * (2 : ℝ) ^ (-δ) / 2) * (2 * (n₀ : ℝ) ^ (-δ - 2)) :=
          mul_le_mul_of_nonpos_left hn₀_step
            (neg_nonpos.mpr (div_nonneg (mul_nonneg hδ_pos.le (Real.rpow_nonneg zero_le_two _))
              zero_le_two))
      _ = -(δ * 2 ^ (-δ)) * (n₀ : ℝ) ^ (-δ - 2) := by ring
      _ ≤ -C₁ * (n₀ : ℝ) ^ (-δ - 2) :=
          mul_le_mul_of_nonneg_right (neg_le_neg hC₁_le) (Real.rpow_nonneg hn₀_pos.le _)
  have h_res0 := h_lhs_eq'.trans h_final0
  simpa only [sharpnessHarmonic_def, sharpnessProfile_def, Nat.cast_one, Nat.cast_zero,
    zero_add] using h_res0

private lemma sharpnessEdgeSeq_drift_bound {σ ε : ℝ} (hσ : 1 < σ) (hε : 0 < ε)
    {θ₀ : ℝ}
    (htanh_mono : Monotone (fun t : ℝ ↦ (Real.exp (2 * t) - 1) / (Real.exp (2 * t) + 1)))
    (htanh_theta : 0 < (Real.exp (2 * θ₀) - 1) / (Real.exp (2 * θ₀) + 1))
    (htanh_small : ∀ t : ℝ, 0 ≤ t → t ≤ θ₀ →
      (1 - ε / (4 * (sharpnessDim σ ε - 1))) * t ≤
        (Real.exp (2 * t) - 1) / (Real.exp (2 * t) + 1))
    {n₀ n : ℕ} (hn₀_ge_1 : 1 ≤ n₀) (hn_ge_1 : 1 ≤ n)
    (hn₀_gt1 :
      (|sharpnessDelta σ ε * (sharpnessDelta σ ε - 1) / 2| + sharpnessDelta σ ε * ε / 8) /
        (sharpnessDelta σ ε * ((Real.exp (2 * θ₀) - 1) / (Real.exp (2 * θ₀) + 1))) <
        (n₀ : ℝ)) :
    let α : ℝ := sharpnessEdgeSeq σ ε n /
      (sharpnessEdgeSeq σ ε n + sharpnessEdgeSeq σ ε (n - 1))
    let β : ℝ := sharpnessEdgeSeq σ ε (n - 1) /
      (sharpnessEdgeSeq σ ε n + sharpnessEdgeSeq σ ε (n - 1))
    let δ : ℝ := sharpnessDelta σ ε
    let u : ℝ := 1 / ((n : ℝ) + n₀);
    -δ * (α - β) + (δ * (δ - 1) / 2) * u ≤ -(δ * ε / 8) * u := by
  let D : ℝ := sharpnessDim σ ε
  let δ : ℝ := sharpnessDelta σ ε
  have hD_gt : 1 < D := one_lt_sharpnessDim hσ hε
  have hD_sub_pos : 0 < D - 1 := sub_pos.mpr hD_gt
  have hδ_gt : 1 < δ := one_lt_sharpnessDelta hσ hε
  have hδ_pos : 0 < δ := by linarith
  set m : ℝ := (n : ℝ) + n₀
  set u : ℝ := 1 / m
  set α : ℝ := sharpnessEdgeSeq σ ε n /
    (sharpnessEdgeSeq σ ε n + sharpnessEdgeSeq σ ε (n - 1))
  set β : ℝ := sharpnessEdgeSeq σ ε (n - 1) /
    (sharpnessEdgeSeq σ ε n + sharpnessEdgeSeq σ ε (n - 1))
  have hm_ge_n₀ : (n₀ : ℝ) ≤ m := by dsimp [m]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hm_pos : 0 < m := by
    have : (1 : ℝ) ≤ (n₀ : ℝ) := by exact_mod_cast hn₀_ge_1
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge_1
    dsimp [m]; linarith
  have hu_pos : 0 < u := one_div_pos.mpr hm_pos
  have hcprev_pos : 0 < sharpnessEdgeSeq σ ε (n - 1) := sharpnessEdgeSeq_pos σ ε (n - 1)
  let x : ℝ := ((D - 1) / 2) * Real.log (1 + 1 / (n : ℝ))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_pos : (0 : ℝ) < 1 + 1 / (n : ℝ) := by positivity
  have hx_pos : 0 < x := mul_pos (div_pos hD_sub_pos zero_lt_two)
    (Real.log_pos (by have : 0 < 1 / (n : ℝ) := one_div_pos.mpr hn_pos; linarith))
  have hexp_eq := sharpnessEdgeSeq_eq_mul_exp σ ε hn_ge_1
  have hαβ_tanh : α - β = (Real.exp (2 * x) - 1) / (Real.exp (2 * x) + 1) := by
    dsimp [α, β]
    have h2x : (D - 1) * Real.log (1 + 1 / (n : ℝ)) = 2 * x := by dsimp [x]; ring
    rw [hexp_eq, show (sharpnessDim σ ε - 1) * Real.log (1 + 1 / (n : ℝ)) = 2 * x from h2x]
    have hexp_p1 : 0 < Real.exp (2 * x) + 1 := by positivity
    field_simp [hcprev_pos.ne', hexp_p1.ne']
  have hx_lower : (D - 1) / (2 * m) ≤ x := by
    have hlog_ge : 1 / ((n : ℝ) + 1) ≤ Real.log (1 + 1 / (n : ℝ)) := by
      have h1 := Real.one_sub_inv_le_log_of_pos hr_pos
      have h_eq : 1 - (1 + 1 / (n : ℝ))⁻¹ = 1 / ((n : ℝ) + 1) := by
        have hn1_ne : (n : ℝ) + 1 ≠ 0 := by linarith
        have hadd_eq : 1 + 1 / (n : ℝ) = ((n : ℝ) + 1) / (n : ℝ) := one_add_div hn_pos.ne'
        rw [hadd_eq, inv_div, one_sub_div hn1_ne, add_sub_cancel_left]
      linarith [h1, h_eq]
    have h_inv_m : 1 / m ≤ 1 / ((n : ℝ) + 1) := by
      refine one_div_le_one_div_of_le (by linarith) ?_
      have : (1 : ℝ) ≤ (n₀ : ℝ) := by exact_mod_cast hn₀_ge_1
      dsimp [m]; linarith
    calc (D - 1) / (2 * m)
        = ((D - 1) / 2) * (1 / m) := by rw [div_mul_div_comm, mul_one]
      _ ≤ ((D - 1) / 2) * Real.log (1 + 1 / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (h_inv_m.trans hlog_ge)
            (div_nonneg hD_sub_pos.le zero_lt_two.le)
      _ = x := rfl
  by_cases hxθ : x ≤ θ₀
  · have ht := htanh_small x hx_pos.le hxθ
    rw [← hαβ_tanh] at ht
    have h_coeff : ((D - 1) - ε / 4) / (2 * m) ≤ α - β := by
      have h1 : 0 ≤ 1 - ε / (4 * (D - 1)) := by
        have : (D - 1) - (δ - 1) = ε / 2 := by
          dsimp [D, δ]; rw [sharpnessDim_def, sharpnessDelta_def]; ring
        have h_eps_le : ε / 2 < D - 1 := by linarith [hδ_gt]
        rw [sub_nonneg, div_le_one (by positivity)]; linarith
      have h2 : (1 - ε / (4 * (D - 1))) * ((D - 1) / (2 * m)) ≤ α - β :=
        (mul_le_mul_of_nonneg_left hx_lower h1).trans ht
      have h_id : (1 - ε / (4 * (D - 1))) * ((D - 1) / (2 * m)) =
          ((D - 1) - ε / 4) / (2 * m) := by
        have hD1 : D - 1 ≠ 0 := hD_sub_pos.ne'
        rw [sub_mul, one_mul, show ε / (4 * (D - 1)) = (ε / 4) / (D - 1) by
          rw [div_div, mul_comm 4 (D - 1)], div_mul_div_cancel₀ hD1, ← sub_div]
      linarith
    have h_comb1 : -δ * (α - β) + (δ * (δ - 1) / 2) * u ≤
        -δ * (((D - 1) - ε / 4) / (2 * m)) + (δ * (δ - 1) / 2) * u := by
      have hm1 : -δ * (α - β) ≤ -δ * (((D - 1) - ε / 4) / (2 * m)) := by
        rw [neg_mul, neg_mul, neg_le_neg_iff]
        exact mul_le_mul_of_nonneg_left h_coeff hδ_pos.le
      exact add_le_add_left hm1 _
    have h_id2 : -δ * (((D - 1) - ε / 4) / (2 * m)) + (δ * (δ - 1) / 2) * u =
        -(δ * ε / 8) * u := by
      have hδD : δ - 1 = (D - 1) - ε / 2 := by
        dsimp [D, δ]; rw [sharpnessDim_def, sharpnessDelta_def]; ring
      have hu_eq : 1 / (2 * m) = u / 2 := by dsimp [u]; rw [div_div, mul_comm m 2]
      calc -δ * (((D - 1) - ε / 4) / (2 * m)) + (δ * (δ - 1) / 2) * u
          = -δ * (((D - 1) - ε / 4) * (u / 2)) + (δ * ((D - 1) - ε / 2) / 2) * u := by
              rw [div_eq_mul_one_div, hu_eq, hδD]
        _ = -(δ * ε / 8) * u := by ring
    exact h_comb1.trans_eq h_id2
  · let tanhθ₀ : ℝ := (Real.exp (2 * θ₀) - 1) / (Real.exp (2 * θ₀) + 1)
    let B₁ : ℝ := |δ * (δ - 1) / 2| + δ * ε / 8
    have hxθ' : θ₀ ≤ x := (not_le.mp hxθ).le
    have h_tanh_ge : tanhθ₀ ≤ α - β := by rw [hαβ_tanh]; exact htanh_mono hxθ'
    have hm_gt : B₁ / (δ * tanhθ₀) < m := lt_of_lt_of_le hn₀_gt1 hm_ge_n₀
    have h_B1_lt : B₁ * u < δ * tanhθ₀ := by
      dsimp [u]; rw [mul_one_div, div_lt_iff₀ hm_pos]
      have hdt : 0 < δ * tanhθ₀ := mul_pos hδ_pos htanh_theta
      linarith [(div_lt_iff₀ hdt).mp hm_gt]
    have h_abs_le : (δ * (δ - 1) / 2) * u + (δ * ε / 8) * u ≤ B₁ * u := by
      have hle2 : δ * (δ - 1) / 2 + δ * ε / 8 ≤ B₁ :=
        add_le_add_left (le_abs_self _) _
      have h_dist : (δ * (δ - 1) / 2) * u + (δ * ε / 8) * u =
          (δ * (δ - 1) / 2 + δ * ε / 8) * u := (add_mul _ _ _).symm
      exact h_dist.trans_le (mul_le_mul_of_nonneg_right hle2 hu_pos.le)
    have h1 : -δ * (α - β) ≤ -(δ * tanhθ₀) := by
      rw [neg_mul, neg_le_neg_iff]
      exact mul_le_mul_of_nonneg_left h_tanh_ge hδ_pos.le
    linarith

/-- For any $\sigma > 1$ and $\varepsilon > 0$, there exists $N_0 \ge 1$ such that for every
$n_0 \ge N_0$, there exists $C_1 > 0$ satisfying
$\Delta_H f(n) \le -C_1 (n + n_0)^{-\delta - 2}$ for all $n \in \mathbb{N}$. -/
theorem exists_muHLaplacian_sharpnessProfile_le {σ ε : ℝ} (hσ : 1 < σ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n₀ : ℕ, N₀ ≤ n₀ → ∃ C₁ > (0 : ℝ), ∀ n : ℕ,
      muHLaplacian (sharpnessWeight σ ε) (sharpnessMeasure σ ε) (sharpnessHarmonic n₀)
        (sharpnessProfile σ ε n₀) n ≤
        -C₁ * ((n : ℝ) + n₀) ^ (-sharpnessDelta σ ε - 2) := by
  let D : ℝ := sharpnessDim σ ε
  let δ : ℝ := sharpnessDelta σ ε
  have hD_gt : 1 < D := one_lt_sharpnessDim hσ hε
  have hD_sub_pos : 0 < D - 1 := sub_pos.mpr hD_gt
  have hδ_gt : 1 < δ := one_lt_sharpnessDelta hσ hε
  have hδ_pos : 0 < δ := by linarith
  obtain ⟨M, -, hTaylor⟩ := rpow_one_sub_taylor_bound δ
  obtain ⟨htanh_mono, θ₀, -, htanh_theta, htanh_small⟩ :=
    exists_exp_div_add_lower_bound (show 0 < ε / (4 * (D - 1)) by positivity)
  let tanhθ₀ : ℝ := (Real.exp (2 * θ₀) - 1) / (Real.exp (2 * θ₀) + 1)
  let B₁ : ℝ := |δ * (δ - 1) / 2| + δ * ε / 8
  let N₀ : ℕ := max 2 (max (Nat.ceil (B₁ / (δ * tanhθ₀)) + 1)
    (Nat.ceil (16 * M / (δ * ε)) + 1))
  refine ⟨N₀, le_trans (by norm_num) (le_max_left 2 _), fun n₀ hn₀ ↦ ?_⟩
  have hn₀_ge_2 : (2 : ℝ) ≤ (n₀ : ℝ) := by
    exact_mod_cast le_trans (le_max_left 2 _) hn₀
  have hn₀_ge_1 : 1 ≤ n₀ := le_trans (by norm_num) (le_trans (le_max_left 2 _) hn₀)
  let C₁ : ℝ := min (δ * 2 ^ (-δ)) (δ * ε / 16)
  have hC₁_pos : 0 < C₁ := lt_min (mul_pos hδ_pos (Real.rpow_pos_of_pos zero_lt_two _))
    (by positivity)
  refine ⟨C₁, hC₁_pos, fun n ↦ ?_⟩
  cases n with
  | zero =>
    exact muHLaplacian_sharpnessProfile_zero_le σ ε hδ_pos hn₀_ge_2 (C₁ := C₁) (min_le_left _ _)
  | succ k =>
    let n : ℕ := k + 1
    have hn_ge_1 : 1 ≤ n := by omega
    have h_eq := muHLaplacian_sharpnessProfile_succ_eq σ ε hn₀_ge_1 n hn_ge_1
    dsimp only at h_eq
    set m : ℝ := (n : ℝ) + n₀
    set u : ℝ := 1 / m
    set α : ℝ := sharpnessEdgeSeq σ ε n /
      (sharpnessEdgeSeq σ ε n + sharpnessEdgeSeq σ ε (n - 1))
    set β : ℝ := sharpnessEdgeSeq σ ε (n - 1) /
      (sharpnessEdgeSeq σ ε n + sharpnessEdgeSeq σ ε (n - 1))
    set gp : ℝ := ((1 + u) ^ (1 - δ) - 1 - u) / u
    set gm : ℝ := ((1 - u) ^ (1 - δ) - 1 + u) / u
    have hm_ge_n₀ : (n₀ : ℝ) ≤ m := by dsimp [m]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hm_ge_3 : 3 ≤ m := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge_1
      dsimp [m]; linarith [hn₀_ge_2]
    have hm_pos : 0 < m := by linarith
    have hu_pos : 0 < u := one_div_pos.mpr hm_pos
    have hu_le : u ≤ 1 / 2 := by dsimp [u]; rw [div_le_iff₀ hm_pos]; linarith
    have hcn_pos : 0 < sharpnessEdgeSeq σ ε n := sharpnessEdgeSeq_pos σ ε n
    have hcprev_pos : 0 < sharpnessEdgeSeq σ ε (n - 1) := sharpnessEdgeSeq_pos σ ε (n - 1)
    have hsum_pos : 0 < sharpnessEdgeSeq σ ε n + sharpnessEdgeSeq σ ε (n - 1) :=
      add_pos hcn_pos hcprev_pos
    have hα_nonneg : 0 ≤ α := div_nonneg hcn_pos.le hsum_pos.le
    have hβ_nonneg : 0 ≤ β := div_nonneg hcprev_pos.le hsum_pos.le
    have hα_plus_β : α + β = 1 := by dsimp [α, β]; field_simp [hsum_pos.ne']
    have hgp_bound : gp ≤ -δ + (δ * (δ - 1) / 2) * u + M * u ^ 2 := by
      have ht := hTaylor u ⟨by linarith, hu_le⟩
      rw [abs_of_pos hu_pos] at ht
      have h1 := (abs_le.mp ht).2
      dsimp [gp]; rw [div_le_iff₀ hu_pos]; linarith
    have hgm_bound : gm ≤ δ + (δ * (δ - 1) / 2) * u + M * u ^ 2 := by
      have ht := hTaylor (-u) ⟨by linarith, by linarith⟩
      rw [abs_neg, abs_of_pos hu_pos] at ht
      have h1 := (abs_le.mp ht).2
      dsimp [gm]; rw [div_le_iff₀ hu_pos]
      have hid : (1 - u) ^ (1 - δ) = (1 + (-u)) ^ (1 - δ) := by rw [sub_eq_add_neg]
      rw [hid]; linarith
    have hcomb_bound : α * gp + β * gm ≤
        -δ * (α - β) + (δ * (δ - 1) / 2) * u + M * u ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hgp_bound hα_nonneg
      have h2 := mul_le_mul_of_nonneg_left hgm_bound hβ_nonneg
      have hid : α * (-δ + (δ * (δ - 1) / 2) * u + M * u ^ 2) +
          β * (δ + (δ * (δ - 1) / 2) * u + M * u ^ 2) =
          -δ * (α - β) + (α + β) * ((δ * (δ - 1) / 2) * u + M * u ^ 2) := by ring
      rw [hα_plus_β, one_mul] at hid
      linarith
    have hn₀_gt1 : B₁ / (δ * tanhθ₀) < (n₀ : ℝ) := by
      have hk : Nat.ceil (B₁ / (δ * tanhθ₀)) + 1 ≤ N₀ :=
        le_trans (le_max_left _ _) (le_max_right 2 _)
      have hc : B₁ / (δ * tanhθ₀) ≤ (Nat.ceil (B₁ / (δ * tanhθ₀)) : ℝ) := Nat.le_ceil _
      have hk' : (Nat.ceil (B₁ / (δ * tanhθ₀)) : ℝ) + 1 ≤ (n₀ : ℝ) := by
        exact_mod_cast le_trans hk hn₀
      linarith
    have h_main_est : -δ * (α - β) + (δ * (δ - 1) / 2) * u ≤ -(δ * ε / 8) * u :=
      sharpnessEdgeSeq_drift_bound hσ hε htanh_mono htanh_theta htanh_small hn₀_ge_1 hn_ge_1
        hn₀_gt1
    have hM_u2 : M * u ^ 2 ≤ (δ * ε / 16) * u := by
      have hn₀_gt2 : 16 * M / (δ * ε) < (n₀ : ℝ) := by
        have hk : Nat.ceil (16 * M / (δ * ε)) + 1 ≤ N₀ :=
          le_trans (le_max_right _ _) (le_max_right 2 _)
        have hc : 16 * M / (δ * ε) ≤ (Nat.ceil (16 * M / (δ * ε)) : ℝ) := Nat.le_ceil _
        have hk' : (Nat.ceil (16 * M / (δ * ε)) : ℝ) + 1 ≤ (n₀ : ℝ) := by
          exact_mod_cast le_trans hk hn₀
        linarith
      have hm_gt2 : 16 * M / (δ * ε) < m := lt_of_lt_of_le hn₀_gt2 hm_ge_n₀
      have hM_le : M * u ≤ δ * ε / 16 := by
        dsimp [u]; rw [mul_one_div, div_le_iff₀ hm_pos]
        linarith [(div_lt_iff₀ (mul_pos hδ_pos hε)).mp hm_gt2]
      calc M * u ^ 2 = (M * u) * u := by ring
        _ ≤ (δ * ε / 16) * u := mul_le_mul_of_nonneg_right hM_le hu_pos.le
    have h_bracket : α * gp + β * gm ≤ -(δ * ε / 16) * u := by linarith
    have hm_pow_pos : 0 < m ^ (-δ - 1) := Real.rpow_pos_of_pos hm_pos _
    have h_mul : m ^ (-δ - 1) * (α * gp + β * gm) ≤ m ^ (-δ - 1) * (-(δ * ε / 16) * u) :=
      mul_le_mul_of_nonneg_left h_bracket hm_pow_pos.le
    have hm_pow_eq : m ^ (-δ - 1) * (-(δ * ε / 16) * u) = -(δ * ε / 16) * m ^ (-δ - 2) := by
      dsimp [u]
      rw [show (-δ - 2 : ℝ) = (-δ - 1) + (-1) by ring, Real.rpow_add hm_pos, Real.rpow_neg_one]
      ring
    have hC₁_le : C₁ ≤ δ * ε / 16 := min_le_right _ _
    have h_final_le : -(δ * ε / 16) * m ^ (-δ - 2) ≤ -C₁ * m ^ (-δ - 2) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_pos_of_pos hm_pos _).le
    rw [h_eq]
    exact (h_mul.trans_eq hm_pow_eq).trans h_final_le

/-- For every $\sigma > 1$ and $\varepsilon > 0$, there exist $n_0 \ge 1$ and $A > 0$ such that on
$(\mathbb{N}, \omega, \mu)$ with weight `sharpnessWeight σ ε`, measure `sharpnessMeasure σ ε`,
nonlinearity weight `sharpnessNonlinearWeight`, potential $w =$ `sharpnessPotential σ ε n₀`, and
harmonic profile $H =$ `sharpnessHarmonic n₀`:
1. The profile $u =$ `sharpnessSolution σ ε n₀ A` satisfies $u(n) > 0$ and
   $\Delta u(n) + w(n) u(n) + v(n) u(n)^\sigma \le 0$ for all $n \in \mathbb{N}$;
2. The ground-state equation $\Delta H(n) + w(n) H(n) = 0$ holds on $\mathbb{N}$, the cutoff family
   `sharpnessCutoff quinticCutoff R` satisfies
   $(-\Delta_H \varphi_R)^+(n) \le \frac{C}{R^2} \mathbf{1}_{E_R}(n)$ for $R \ge 2$, and the
   annular sets $E_R =$ `sharpnessCapSet R` escape every finite subset of $\mathbb{N}$;
3. The weighted vertex measure of `sharpnessCapSet R` grows at rate
   $\Theta(R^{2\sigma / (\sigma - 1) + \varepsilon})$ for sufficiently large $R$. -/
theorem exists_pos_solution_sharpness {σ ε : ℝ} (hσ : 1 < σ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∃ A > (0 : ℝ),
      (∀ n : ℕ, 0 < sharpnessSolution σ ε n₀ A n) ∧
      (∀ n : ℕ,
        muLaplacian (sharpnessWeight σ ε) (sharpnessMeasure σ ε)
            (sharpnessSolution σ ε n₀ A) n +
          sharpnessPotential σ ε n₀ n * sharpnessSolution σ ε n₀ A n +
          sharpnessNonlinearWeight n * (sharpnessSolution σ ε n₀ A n) ^ σ ≤ 0) ∧
      (∀ n : ℕ,
        muLaplacian (sharpnessWeight σ ε) (sharpnessMeasure σ ε) (sharpnessHarmonic n₀) n +
          sharpnessPotential σ ε n₀ n * sharpnessHarmonic n₀ n = 0) ∧
      (∃ C > (0 : ℝ), ∀ R ≥ (2 : ℝ), ∀ n : ℕ,
        posPart (-muHLaplacian (sharpnessWeight σ ε) (sharpnessMeasure σ ε)
          (sharpnessHarmonic n₀) (sharpnessCutoff quinticCutoff R) n) ≤
          (C / R ^ 2) * (sharpnessCapSet R).indicator (fun _ ↦ (1 : ℝ)) n) ∧
      (∀ K : Set ℕ, K.Finite → ∃ R_K > (0 : ℝ), ∀ R ≥ R_K, sharpnessCapSet R ∩ K = ∅) ∧
      (∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∃ R₁ > (0 : ℝ), ∀ R ≥ R₁,
        ENNReal.ofReal (c₁ * R ^ (2 * σ / (σ - 1) + ε)) ≤
          vertexSetMeasure
            (fun n ↦ sharpnessMeasure σ ε n * sharpnessHarmonic n₀ n *
              (sharpnessNonlinearWeight n) ^ (-(1 : ℝ) / (σ - 1)))
            (sharpnessCapSet R) ∧
        vertexSetMeasure
            (fun n ↦ sharpnessMeasure σ ε n * sharpnessHarmonic n₀ n *
              (sharpnessNonlinearWeight n) ^ (-(1 : ℝ) / (σ - 1)))
            (sharpnessCapSet R) ≤
          ENNReal.ofReal (c₂ * R ^ (2 * σ / (σ - 1) + ε))) := by
  obtain ⟨N₀, hN₀_ge, hprof⟩ := exists_muHLaplacian_sharpnessProfile_le hσ hε
  obtain ⟨C₁, hC₁_pos, hΔf⟩ := hprof N₀ le_rfl
  let ρ : ℝ := sharpnessRho σ ε
  have hρ_pos : 0 < ρ := sharpnessRho_pos hσ hε
  let A : ℝ := ((C₁ / 2) * (N₀ : ℝ) ^ ρ) ^ (1 / (σ - 1))
  have hn₀_pos : (0 : ℝ) < (N₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hσ1_pos : 0 < σ - 1 := sub_pos.mpr hσ
  have hA_pos : 0 < A := Real.rpow_pos_of_pos (mul_pos (div_pos hC₁_pos zero_lt_two)
    (Real.rpow_pos_of_pos hn₀_pos ρ)) _
  have hA_cond : A ^ (σ - 1) * (N₀ : ℝ) ^ (-ρ) ≤ C₁ / 2 := by
    have h1 : A ^ (σ - 1) = (C₁ / 2) * (N₀ : ℝ) ^ ρ := by
      dsimp [A]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hσ1_pos.ne', Real.rpow_one]
    rw [h1, mul_assoc, ← Real.rpow_add hn₀_pos, add_neg_cancel, Real.rpow_zero, mul_one]
  refine ⟨N₀, hN₀_ge, A, hA_pos, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    rw [sharpnessSolution_def]
    exact mul_pos hA_pos (Real.rpow_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n]) _)
  · intro n
    have hsol_eq : ∀ y : ℕ, sharpnessSolution σ ε N₀ A y =
        sharpnessHarmonic N₀ y * (A * sharpnessProfile σ ε N₀ y) := fun y ↦ by
      have hdiv := sharpnessProfile_div_harmonic σ ε hN₀_ge A y
      have hHy : sharpnessHarmonic N₀ y ≠ 0 := (sharpnessHarmonic_pos hN₀_ge y).ne'
      linarith [(div_eq_iff hHy).mp hdiv]
    have h_conj := muLaplacian_mul_add_potential (isGraphWeight_sharpnessWeight σ ε)
      (isLocallyFiniteWeight_sharpnessWeight σ ε) (sharpnessMeasure_pos σ ε)
      (sharpnessHarmonic_pos hN₀_ge) (muLaplacian_sharpnessHarmonic_add_potential σ ε hN₀_ge)
      (fun y ↦ A * sharpnessProfile σ ε N₀ y) n
    have h_u_eq : (fun y ↦ sharpnessHarmonic N₀ y * (A * sharpnessProfile σ ε N₀ y)) =
        sharpnessSolution σ ε N₀ A := funext fun y ↦ (hsol_eq y).symm
    rw [h_u_eq] at h_conj
    have h_nonlin : sharpnessNonlinearWeight n * (sharpnessSolution σ ε N₀ A n) ^ σ =
        sharpnessHarmonic N₀ n *
          ((sharpnessHarmonic N₀ n) ^ (σ - 1) * (A * sharpnessProfile σ ε N₀ n) ^ σ) := by
      rw [sharpnessNonlinearWeight_apply, one_mul]
      have hH_pos : 0 < sharpnessHarmonic N₀ n := sharpnessHarmonic_pos hN₀_ge n
      rw [hsol_eq n, Real.mul_rpow hH_pos.le (mul_nonneg hA_pos.le (by
        rw [sharpnessProfile_def]; positivity))]
      have hH_pow : sharpnessHarmonic N₀ n ^ σ =
          sharpnessHarmonic N₀ n * sharpnessHarmonic N₀ n ^ (σ - 1) := by
        rw [show σ = 1 + (σ - 1) by ring, Real.rpow_add hH_pos, Real.rpow_one,
          show 1 + (σ - 1) - 1 = σ - 1 by ring]
      rw [hH_pow]
      ring
    rw [h_nonlin]
    have h_conj' : muLaplacian (sharpnessWeight σ ε) (sharpnessMeasure σ ε)
          (sharpnessSolution σ ε N₀ A) n +
        sharpnessPotential σ ε N₀ n * sharpnessSolution σ ε N₀ A n =
        sharpnessHarmonic N₀ n *
          muHLaplacian (sharpnessWeight σ ε) (sharpnessMeasure σ ε) (sharpnessHarmonic N₀)
            (fun y ↦ A * sharpnessProfile σ ε N₀ y) n := by
      rwa [← hsol_eq n] at h_conj
    rw [h_conj', ← mul_add]
    refine mul_nonpos_of_nonneg_of_nonpos (sharpnessHarmonic_pos hN₀_ge n).le ?_
    have h_lin : muHLaplacian (sharpnessWeight σ ε) (sharpnessMeasure σ ε)
        (sharpnessHarmonic N₀) (fun y ↦ A * sharpnessProfile σ ε N₀ y) n ≤
        -C₁ * A * ((n : ℝ) + N₀) ^ (-sharpnessDelta σ ε - 2) := by
      rw [muHLaplacian_const_mul]
      linarith [mul_le_mul_of_nonneg_left (hΔf n) hA_pos.le]
    have hm_pos : (0 : ℝ) < (n : ℝ) + N₀ := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have h_nl_bound : (sharpnessHarmonic N₀ n) ^ (σ - 1) * (A * sharpnessProfile σ ε N₀ n) ^ σ ≤
        (C₁ / 2) * A * ((n : ℝ) + N₀) ^ (-sharpnessDelta σ ε - 2) := by
      rw [sharpnessHarmonic_def, sharpnessProfile_def,
        Real.mul_rpow hA_pos.le (Real.rpow_nonneg hm_pos.le _),
        ← Real.rpow_mul hm_pos.le]
      have h_pow_comb : ((n : ℝ) + N₀) ^ (σ - 1) *
          (A ^ σ * ((n : ℝ) + N₀) ^ (-sharpnessDelta σ ε * σ)) =
          A ^ σ * ((n : ℝ) + N₀) ^ (σ - 1 - sharpnessDelta σ ε * σ) := by
        rw [show σ - 1 - sharpnessDelta σ ε * σ = (σ - 1) + (-sharpnessDelta σ ε * σ) by ring,
          Real.rpow_add hm_pos]
        ring
      rw [h_pow_comb, sharpness_exponent_identity hσ ε]
      have h_exp_split : ((n : ℝ) + N₀) ^ (-sharpnessDelta σ ε - 2 - ρ) =
          ((n : ℝ) + N₀) ^ (-ρ) * ((n : ℝ) + N₀) ^ (-sharpnessDelta σ ε - 2) := by
        rw [show -sharpnessDelta σ ε - 2 - ρ = (-ρ) + (-sharpnessDelta σ ε - 2) by ring,
          Real.rpow_add hm_pos]
      rw [h_exp_split]
      have hm_rho : ((n : ℝ) + N₀) ^ (-ρ) ≤ (N₀ : ℝ) ^ (-ρ) :=
        Real.rpow_le_rpow_of_nonpos hn₀_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
          (by linarith)
      have hA_pow : A ^ σ = A * A ^ (σ - 1) := by
        rw [show σ = 1 + (σ - 1) by ring, Real.rpow_add hA_pos, Real.rpow_one,
          show 1 + (σ - 1) - 1 = σ - 1 by ring]
      rw [hA_pow]
      have hm_pow_nonneg : 0 ≤ ((n : ℝ) + N₀) ^ (-sharpnessDelta σ ε - 2) :=
        Real.rpow_nonneg hm_pos.le _
      calc A * A ^ (σ - 1) * (((n : ℝ) + N₀) ^ (-ρ) * ((n : ℝ) + N₀) ^ (-sharpnessDelta σ ε - 2))
          ≤ A * A ^ (σ - 1) * ((N₀ : ℝ) ^ (-ρ) * ((n : ℝ) + N₀) ^ (-sharpnessDelta σ ε - 2)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hm_rho hm_pow_nonneg) (by positivity)
        _ = A * (A ^ (σ - 1) * (N₀ : ℝ) ^ (-ρ)) * ((n : ℝ) + N₀) ^ (-sharpnessDelta σ ε - 2) := by
            ring
        _ ≤ A * (C₁ / 2) * ((n : ℝ) + N₀) ^ (-sharpnessDelta σ ε - 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA_cond hA_pos.le) hm_pow_nonneg
        _ = (C₁ / 2) * A * ((n : ℝ) + N₀) ^ (-sharpnessDelta σ ε - 2) := by ring
    have h_neg : -C₁ * A * ((n : ℝ) + N₀) ^ (-sharpnessDelta σ ε - 2) +
        (C₁ / 2) * A * ((n : ℝ) + N₀) ^ (-sharpnessDelta σ ε - 2) ≤ 0 := by
      have hpow_nonneg : 0 ≤ A * ((n : ℝ) + N₀) ^ (-sharpnessDelta σ ε - 2) :=
        mul_nonneg hA_pos.le (Real.rpow_pos_of_pos hm_pos _).le
      calc -C₁ * A * ((n : ℝ) + N₀) ^ (-sharpnessDelta σ ε - 2) +
            (C₁ / 2) * A * ((n : ℝ) + N₀) ^ (-sharpnessDelta σ ε - 2)
          = -(C₁ / 2) * (A * ((n : ℝ) + N₀) ^ (-sharpnessDelta σ ε - 2)) := by ring
        _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hpow_nonneg
    linarith
  · exact muLaplacian_sharpnessHarmonic_add_potential σ ε hN₀_ge
  · exact exists_posPart_neg_muHLaplacian_quinticCutoff_le hσ hε hN₀_ge
  · exact escapesToInfinity_sharpnessCapSet
  · exact exists_capacity_theta_sharpness hσ hε hN₀_ge

end PositiveSolution

end Papers.arxiv_2606_19650
