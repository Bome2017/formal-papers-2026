/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marko Kostic, "Multidimensional
   vector-valued $Z$-transform and its applications", arXiv:2602.13381,
   https://arxiv.org/abs/2602.13381v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2602_13381.Defs
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

/-!
# Cesàro Kernel Asymptotics and Orthant Growth Estimates (`arXiv:2602.13381`)

This module formalizes the Cesàro kernel asymptotic estimates (Section 1, `L265`) together with
the orthant growth convergence criteria, seminorm estimates, and separation-of-variables results
(`Prop. linear1`) from Section 2 (`L342–L370`) inside `namespace Papers.arxiv_2602_13381`.
-/

public noncomputable section

namespace Papers.arxiv_2602_13381

open Complex Filter MeasureTheory Set Topology
open scoped BigOperators Pointwise

section CesaroAsymptotics

private lemma gamma_add_natCast {x : ℝ} (hx : 0 < x) (m : ℕ) :
    Real.Gamma (x + (m : ℝ)) = (∏ j ∈ Finset.range m, (x + (j : ℝ))) * Real.Gamma x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc,
      Real.Gamma_add_one (by positivity : x + (m : ℝ) ≠ 0), ih, Finset.prod_range_succ]; ring

private lemma wendel_gamma_bounds {x s : ℝ} (hx : 0 < x) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    x * (x + s) ^ (s - 1) ≤ Real.Gamma (x + s) / Real.Gamma x ∧
      Real.Gamma (x + s) / Real.Gamma x ≤ x ^ s := by
  have hconv := Real.convexOn_log_Gamma
  have hx1 : x + 1 ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.2 (by linarith)
  have hxs : x + s ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.2 (by linarith)
  have hxs1 : x + s + 1 ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.2 (by linarith)
  have hGx : 0 < Real.Gamma x := Real.Gamma_pos_of_pos hx
  have hGxs : 0 < Real.Gamma (x + s) := Real.Gamma_pos_of_pos hxs
  have hG1 : Real.Gamma (x + 1) = x * Real.Gamma x := Real.Gamma_add_one hx.ne'
  have hGs1 : Real.Gamma (x + s + 1) = (x + s) * Real.Gamma (x + s) :=
    Real.Gamma_add_one (by linarith : x + s ≠ 0)
  have h1 := hconv.2 (Set.mem_Ioi.2 hx) hx1 (sub_nonneg.2 hs1) hs0 (by ring)
  simp only [Function.comp_apply, smul_eq_mul] at h1
  rw [show (1 - s) * x + s * (x + 1) = x + s by ring, hG1, Real.log_mul hx.ne' hGx.ne'] at h1
  have hup_log : Real.log (Real.Gamma (x + s)) ≤ Real.log (Real.Gamma x * x ^ s) := by
    rw [Real.log_mul hGx.ne' (Real.rpow_pos_of_pos hx s).ne', Real.log_rpow hx s]; linarith
  have hup : Real.Gamma (x + s) / Real.Gamma x ≤ x ^ s := by
    rw [div_le_iff₀ hGx, mul_comm]
    have hexp := Real.exp_le_exp.2 hup_log
    rwa [Real.exp_log hGxs, Real.exp_log (mul_pos hGx (Real.rpow_pos_of_pos hx s))] at hexp
  have h2 := hconv.2 hxs hxs1 hs0 (sub_nonneg.2 hs1) (by ring)
  simp only [Function.comp_apply, smul_eq_mul] at h2
  rw [show s * (x + s) + (1 - s) * (x + s + 1) = x + 1 by ring, hG1, hGs1,
    Real.log_mul hx.ne' hGx.ne', Real.log_mul (by linarith : x + s ≠ 0) hGxs.ne'] at h2
  have hlo_log :
      Real.log (x * Real.Gamma x) ≤ Real.log (Real.Gamma (x + s) * (x + s) ^ (1 - s)) := by
    rw [Real.log_mul hx.ne' hGx.ne',
      Real.log_mul hGxs.ne' (Real.rpow_pos_of_pos hxs (1 - s)).ne', Real.log_rpow hxs (1 - s)]
    linarith
  have hlo : x * (x + s) ^ (s - 1) ≤ Real.Gamma (x + s) / Real.Gamma x := by
    have hexp := Real.exp_le_exp.2 hlo_log
    rw [Real.exp_log (mul_pos hx hGx),
      Real.exp_log (mul_pos hGxs (Real.rpow_pos_of_pos hxs (1 - s)))] at hexp
    rw [le_div_iff₀ hGx, show s - 1 = -(1 - s) by ring, Real.rpow_neg hxs.le,
      mul_right_comm x _ (Real.Gamma x), mul_inv_le_iff₀ (Real.rpow_pos_of_pos hxs (1 - s))]
    exact hexp
  exact ⟨hlo, hup⟩

private lemma one_add_pow_le_one_add_mul {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (m : ℕ) :
    (1 + u) ^ m ≤ 1 + (m : ℝ) * (2 : ℝ) ^ m * u := by
  have hsum : ∑ j ∈ Finset.range m, (1 + u) ^ j ≤ (m : ℝ) * (2 : ℝ) ^ m := by
    calc ∑ j ∈ Finset.range m, (1 + u) ^ j
        ≤ ∑ _j ∈ Finset.range m, (2 : ℝ) ^ m := Finset.sum_le_sum fun j hj ↦
          (pow_le_pow_left₀ (by linarith) (by linarith) j).trans
            (pow_le_pow_right₀ (by norm_num) (Finset.mem_range.1 hj).le)
      _ = (m : ℝ) * (2 : ℝ) ^ m := by simp
  have hdiff : (1 + u) ^ m - 1 = (∑ j ∈ Finset.range m, (1 + u) ^ j) * u := by
    simpa [add_sub_cancel_left] using (geom_sum_mul (1 + u) m).symm
  linarith [mul_le_mul_of_nonneg_right hsum hu0]

private lemma one_add_rpow_neg_ge {u p : ℝ} (hu : 0 ≤ u) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    1 - p * u ≤ (1 + u) ^ (-p) := by
  have hwm := Real.geom_mean_le_arith_mean2_weighted hp0 (sub_nonneg.2 hp1)
    (by linarith : 0 ≤ 1 + u) zero_le_one (by ring : p + (1 - p) = 1)
  rw [Real.one_rpow, mul_one] at hwm
  have hle : (1 + u) ^ p ≤ 1 + p * u := hwm.trans_eq (by ring)
  rw [Real.rpow_neg (by linarith)]
  calc 1 - p * u ≤ (1 + p * u)⁻¹ := by
        rw [← one_div, le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg (p * u)]
    _ ≤ ((1 + u) ^ p)⁻¹ := inv_anti₀ (Real.rpow_pos_of_pos (by linarith) p) hle

/-- Remainder bound `‖cesaroSeq α k - g_α(k)‖ = O(g_α(k) / k)` as `k → ∞` for `α > 0`. -/
theorem cesaroSeq_sub_g_isBigO (α : ℝ) (hα : 0 < α) :
    Asymptotics.IsBigO Filter.atTop
      (fun k : ℕ ↦ ‖cesaroSeq α k - (((k : ℝ) ^ (α - 1) / Real.Gamma α : ℝ) : ℂ)‖)
      (fun k : ℕ ↦ ((k : ℝ) ^ (α - 1) / Real.Gamma α) / (k : ℝ)) := by
  let m : ℕ := Nat.ceil α - 1
  have hm_succ : m + 1 = Nat.ceil α := Nat.sub_add_cancel (Nat.ceil_pos.2 hα)
  have hm_lt : (m : ℝ) < α := Nat.lt_ceil.1 (by omega)
  have hm_le : α ≤ (m : ℝ) + 1 := by exact_mod_cast hm_succ ▸ Nat.le_ceil α
  let θ : ℝ := α - (m : ℝ)
  have hθ0 : 0 < θ := sub_pos.2 hm_lt
  have hθ1 : θ ≤ 1 := sub_le_iff_le_add'.2 hm_le
  have hα_eq : α = (m : ℝ) + θ := by dsimp [θ]; ring
  let C : ℝ := max 1 ((m : ℝ) * (2 : ℝ) ^ m * (θ + (m : ℝ)))
  refine Asymptotics.IsBigO.of_bound C (Filter.eventually_atTop.2
    ⟨max 1 (Nat.ceil (θ + (m : ℝ))), fun k hk ↦ ?_⟩)
  have hk1 : 1 ≤ k := (le_max_left 1 _).trans hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk1
  have hkm : θ + (m : ℝ) ≤ (k : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.2 ((le_max_right 1 _).trans hk))
  have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  have hG_num : Real.Gamma (α + (k : ℝ)) =
      (∏ j ∈ Finset.range m, ((k : ℝ) + θ + (j : ℝ))) * Real.Gamma ((k : ℝ) + θ) := by
    rw [show α + (k : ℝ) = ((k : ℝ) + θ) + (m : ℝ) by rw [hα_eq]; ring]
    exact gamma_add_natCast (by positivity) m
  have hG_den : Real.Gamma ((k : ℝ) + 1) = (k : ℝ) * Real.Gamma (k : ℝ) :=
    Real.Gamma_add_one hk_pos.ne'
  have hwend := wendel_gamma_bounds hk_pos hθ0.le hθ1
  let P : ℝ := ∏ j ∈ Finset.range m, (1 + (θ + (j : ℝ)) / (k : ℝ))
  have hP_eq : ∏ j ∈ Finset.range m, ((k : ℝ) + θ + (j : ℝ)) = (k : ℝ) ^ m * P := by
    rw [show (k : ℝ) ^ m = ∏ _j ∈ Finset.range m, (k : ℝ) by simp, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    field_simp [hk_pos.ne']; ring
  have hP_ge : 1 ≤ P := Finset.one_le_prod₀ fun j _ ↦ by
    have : 0 ≤ (θ + (j : ℝ)) / (k : ℝ) := by positivity
    linarith
  have hP_le : P ≤ 1 + ((m : ℝ) * (2 : ℝ) ^ m * (θ + (m : ℝ))) / (k : ℝ) := by
    have hprod_le : P ≤ (1 + (θ + (m : ℝ)) / (k : ℝ)) ^ m := by
      rw [show (1 + (θ + (m : ℝ)) / (k : ℝ)) ^ m =
        ∏ _j ∈ Finset.range m, (1 + (θ + (m : ℝ)) / (k : ℝ)) by simp]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j hj ↦ ?_
      have : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_range.1 hj).le
      gcongr
    have h1 := one_add_pow_le_one_add_mul (by positivity) ((div_le_one hk_pos).2 hkm) m
    exact hprod_le.trans (h1.trans_eq (by ring))
  have hθ_lo : (k : ℝ) ^ (θ - 1) * (1 - (1 - θ) * (θ / (k : ℝ))) ≤
      Real.Gamma ((k : ℝ) + θ) / Real.Gamma ((k : ℝ) + 1) := by
    have hdiv : ((k : ℝ) + θ) ^ (θ - 1) ≤ Real.Gamma ((k : ℝ) + θ) / Real.Gamma ((k : ℝ) + 1) := by
      rw [hG_den, div_mul_eq_div_div_swap, le_div_iff₀ hk_pos, mul_comm]; exact hwend.1
    have hfac : ((k : ℝ) + θ) ^ (θ - 1) = (k : ℝ) ^ (θ - 1) * (1 + θ / (k : ℝ)) ^ (-(1 - θ)) := by
      rw [show -(1 - θ) = θ - 1 by ring, ← Real.mul_rpow hk_pos.le (by positivity)]
      congr 1; field_simp [hk_pos.ne']
    have hge := one_add_rpow_neg_ge (div_nonneg hθ0.le hk_pos.le) (sub_nonneg.2 hθ1) (by linarith)
    exact (mul_le_mul_of_nonneg_left hge (Real.rpow_nonneg hk_pos.le _)).trans (hfac ▸ hdiv)
  have hθ_hi : Real.Gamma ((k : ℝ) + θ) / Real.Gamma ((k : ℝ) + 1) ≤ (k : ℝ) ^ (θ - 1) := by
    rw [hG_den, div_mul_eq_div_div_swap, div_le_iff₀ hk_pos]
    exact hwend.2.trans_eq (by rw [← Real.rpow_add_one hk_pos.ne', sub_add_cancel])
  have hkm_pow : (k : ℝ) ^ m * (k : ℝ) ^ (θ - 1) = (k : ℝ) ^ (α - 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hk_pos, show (m : ℝ) + (θ - 1) = α - 1 by
      rw [hα_eq]; ring]
  have hprod_eq : Real.Gamma (α + (k : ℝ)) / Real.Gamma ((k : ℝ) + 1) =
      ((k : ℝ) ^ m * P) * (Real.Gamma ((k : ℝ) + θ) / Real.Gamma ((k : ℝ) + 1)) := by
    rw [hG_num, hP_eq, mul_div_assoc]
  have h1θ_bd : (1 - θ) * θ ≤ 1 := by nlinarith
  have h_lo_fac : 1 - 1 / (k : ℝ) ≤ 1 - (1 - θ) * (θ / (k : ℝ)) := by
    rw [show (1 - θ) * (θ / (k : ℝ)) = ((1 - θ) * θ) / (k : ℝ) by ring]; gcongr
  have h_lo_nn : 0 ≤ 1 - (1 - θ) * (θ / (k : ℝ)) := by
    have : ((1 - θ) * θ) / (k : ℝ) ≤ 1 :=
      (div_le_one hk_pos).2 (h1θ_bd.trans (by exact_mod_cast hk1))
    linarith [show (1 - θ) * (θ / (k : ℝ)) = ((1 - θ) * θ) / (k : ℝ) by ring]
  have hrat_lo : (k : ℝ) ^ (α - 1) * (1 - 1 / (k : ℝ)) ≤
      Real.Gamma (α + (k : ℝ)) / Real.Gamma ((k : ℝ) + 1) := by
    calc (k : ℝ) ^ (α - 1) * (1 - 1 / (k : ℝ))
        ≤ (k : ℝ) ^ (α - 1) * (1 - (1 - θ) * (θ / (k : ℝ))) :=
          mul_le_mul_of_nonneg_left h_lo_fac (Real.rpow_nonneg hk_pos.le _)
      _ ≤ (k : ℝ) ^ (α - 1) * (1 - (1 - θ) * (θ / (k : ℝ))) * P :=
          le_mul_of_one_le_right (mul_nonneg (Real.rpow_nonneg hk_pos.le _) h_lo_nn) hP_ge
      _ = ((k : ℝ) ^ m * P) * ((k : ℝ) ^ (θ - 1) * (1 - (1 - θ) * (θ / (k : ℝ)))) := by
          rw [← hkm_pow]; ring
      _ ≤ ((k : ℝ) ^ m * P) * (Real.Gamma ((k : ℝ) + θ) / Real.Gamma ((k : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hθ_lo (by positivity)
      _ = Real.Gamma (α + (k : ℝ)) / Real.Gamma ((k : ℝ) + 1) := hprod_eq.symm
  have hrat_hi : Real.Gamma (α + (k : ℝ)) / Real.Gamma ((k : ℝ) + 1) ≤
      (k : ℝ) ^ (α - 1) * (1 + ((m : ℝ) * (2 : ℝ) ^ m * (θ + (m : ℝ))) / (k : ℝ)) := by
    calc Real.Gamma (α + (k : ℝ)) / Real.Gamma ((k : ℝ) + 1)
        ≤ ((k : ℝ) ^ m * P) * (k : ℝ) ^ (θ - 1) :=
          hprod_eq ▸ mul_le_mul_of_nonneg_left hθ_hi (by positivity)
      _ = (k : ℝ) ^ (α - 1) * P := by rw [← hkm_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hP_le (Real.rpow_nonneg hk_pos.le _)
  let g : ℝ := (k : ℝ) ^ (α - 1) / Real.Gamma α
  have hg_pos : 0 < g := div_pos (Real.rpow_pos_of_pos hk_pos _) hGα
  have hces_eq : DiscreteFractional.cesaroKernel α k =
      (Real.Gamma (α + (k : ℝ)) / Real.Gamma ((k : ℝ) + 1)) / Real.Gamma α := by
    rw [DiscreteFractional.cesaroKernel_eq_gamma_div_of_pos hα k, div_div, mul_comm (Real.Gamma α)]
  rw [norm_norm, cesaroSeq_apply, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_of_nonneg (div_nonneg hg_pos.le hk_pos.le), hces_eq, abs_le]
  have h1 := div_le_div_of_nonneg_right hrat_lo hGα.le
  have h2 := div_le_div_of_nonneg_right hrat_hi hGα.le
  refine ⟨?_, ?_⟩
  · calc -(C * (g / (k : ℝ))) ≤ -(1 * (g / (k : ℝ))) := by
          have := le_max_left (1 : ℝ) ((m : ℝ) * (2 : ℝ) ^ m * (θ + (m : ℝ))); gcongr
      _ = (k : ℝ) ^ (α - 1) * (1 - 1 / (k : ℝ)) / Real.Gamma α - g := by dsimp [g]; ring
      _ ≤ _ := by linarith
  · calc (Real.Gamma (α + (k : ℝ)) / Real.Gamma ((k : ℝ) + 1)) / Real.Gamma α - g
        ≤ (k : ℝ) ^ (α - 1) * (1 + ((m : ℝ) * (2 : ℝ) ^ m * (θ + (m : ℝ))) / (k : ℝ)) /
            Real.Gamma α - g := by linarith
      _ = ((m : ℝ) * (2 : ℝ) ^ m * (θ + (m : ℝ))) * (g / (k : ℝ)) := by dsimp [g]; ring
      _ ≤ C * (g / (k : ℝ)) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- Asymptotic equivalence `c^α(k) ~ k^(α - 1) / Γ(α)` as `k → ∞` for `α > 0`. -/
theorem cesaroSeq_isEquivalent (α : ℝ) (hα : 0 < α) :
    Asymptotics.IsEquivalent Filter.atTop (fun k : ℕ ↦ DiscreteFractional.cesaroKernel α k)
      (fun k : ℕ ↦ (k : ℝ) ^ (α - 1) / Real.Gamma α) := by
  refine Asymptotics.IsLittleO.isEquivalent (Asymptotics.isLittleO_iff.2 fun c hc ↦ ?_)
  obtain ⟨C, hC⟩ := (cesaroSeq_sub_g_isBigO α hα).bound
  have hC_pos : 0 < max C 1 := by positivity
  have hlim : Tendsto (fun k : ℕ ↦ max C 1 / (k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [hC, eventually_ge_atTop 1, (tendsto_order.1 hlim).2 c hc] with k hkB hk1 hkC
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk1
  have hg_nn : 0 ≤ (k : ℝ) ^ (α - 1) / Real.Gamma α :=
    div_nonneg (Real.rpow_nonneg hk_pos.le _) (Real.Gamma_pos_of_pos hα).le
  change ‖DiscreteFractional.cesaroKernel α k - (k : ℝ) ^ (α - 1) / Real.Gamma α‖ ≤
    c * ‖(k : ℝ) ^ (α - 1) / Real.Gamma α‖
  rw [← Complex.norm_real, Complex.ofReal_sub, ← cesaroSeq_apply, ← norm_norm
    (cesaroSeq α k - _)]
  calc ‖‖cesaroSeq α k - (((k : ℝ) ^ (α - 1) / Real.Gamma α : ℝ) : ℂ)‖‖
      ≤ C * ‖((k : ℝ) ^ (α - 1) / Real.Gamma α) / (k : ℝ)‖ := hkB
    _ ≤ max C 1 * (((k : ℝ) ^ (α - 1) / Real.Gamma α) / (k : ℝ)) := by
        rw [Real.norm_of_nonneg (div_nonneg hg_nn hk_pos.le)]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (div_nonneg hg_nn hk_pos.le)
    _ = (max C 1 / (k : ℝ)) * ‖(k : ℝ) ^ (α - 1) / Real.Gamma α‖ := by
        rw [Real.norm_of_nonneg hg_nn]; ring
    _ ≤ c * ‖(k : ℝ) ^ (α - 1) / Real.Gamma α‖ :=
        mul_le_mul_of_nonneg_right hkC.le (norm_nonneg _)

end CesaroAsymptotics

section OrthantEstimatesAndPiProd

private lemma summable_pi_prod_nonneg {n : ℕ} {β : Fin n → Type*} [∀ i, Countable (β i)]
    (g : (i : Fin n) → β i → ℝ) (hg0 : ∀ i x, 0 ≤ g i x) (hg : ∀ i, Summable (g i)) :
    Summable (fun k : (i : Fin n) → β i ↦ ∏ i : Fin n, g i (k i)) ∧
      (∑' k : (i : Fin n) → β i, ∏ i : Fin n, g i (k i)) = ∏ i : Fin n, ∑' x : β i, g i x := by
  induction n with
  | zero => exact ⟨Summable.of_finite, by simp⟩
  | succ n ih =>
    let e := Fin.consEquiv β
    have htail := ih (fun j ↦ g j.succ) (fun j ↦ hg0 j.succ) (fun j ↦ hg j.succ)
    have h0_norm : Summable fun x ↦ ‖g 0 x‖ :=
      (hg 0).congr fun x ↦ (Real.norm_of_nonneg (hg0 0 x)).symm
    have ht_norm : Summable fun k' : (j : Fin n) → β j.succ ↦ ‖∏ j : Fin n, g j.succ (k' j)‖ :=
      htail.1.congr fun k' ↦ (Real.norm_of_nonneg (Finset.prod_nonneg fun j _ ↦ hg0 _ _)).symm
    have hmul : Summable fun p : β 0 × ((j : Fin n) → β j.succ) ↦
        g 0 p.1 * ∏ j : Fin n, g j.succ (p.2 j) :=
      (hg 0).mul_of_nonneg htail.1 (hg0 0) fun _ ↦ Finset.prod_nonneg fun j _ ↦ hg0 _ _
    have hrew : ((fun k : (i : Fin (n + 1)) → β i ↦ ∏ i : Fin (n + 1), g i (k i)) ∘ e) =
        fun p : β 0 × ((j : Fin n) → β j.succ) ↦ g 0 p.1 * ∏ j : Fin n, g j.succ (p.2 j) :=
      funext fun p ↦ by simp [e, Fin.prod_univ_succ]
    refine ⟨e.summable_iff.1 (hrew ▸ hmul), ?_⟩
    rw [← e.tsum_eq]
    simp_rw [e, Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [← htail.2, ← tsum_mul_tsum_of_summable_norm h0_norm ht_norm]

private lemma geom_orthant_1d (D₁ : Set ℤ) (hD₁ : D₁ = Set.Ici (0 : ℤ) ∨ D₁ = Set.Iic (0 : ℤ))
    {r₁ : ℝ} (hr₁ : 0 < r₁) {w : ℂ}
    (hw : w ∈ if D₁ = Set.Ici 0 then {u : ℂ | r₁ < ‖u‖} else {u : ℂ | ‖u‖ < r₁}) :
    (∀ k ∈ D₁, w = 0 → k ≤ 0) ∧
      Summable (fun k : D₁ ↦ r₁ ^ k.1 * ‖w‖ ^ (-k.1)) ∧
      (∑' k : D₁, r₁ ^ k.1 * ‖w‖ ^ (-k.1)) =
        if D₁ = Set.Ici 0 then (1 - r₁ / ‖w‖)⁻¹ else (1 - ‖w‖ / r₁)⁻¹ := by
  rcases hD₁ with rfl | rfl
  · simp only [↓reduceIte, Set.mem_ofPred_eq] at hw
    have hw0 : w ≠ 0 := norm_pos_iff.1 (hr₁.trans hw)
    have hlt1 : r₁ / ‖w‖ < 1 := (div_lt_one (hr₁.trans hw)).2 hw
    let e : ℕ ≃ Set.Ici (0 : ℤ) :=
      { toFun := fun m ↦ ⟨m, Set.mem_Ici.2 (Int.natCast_nonneg m)⟩
        invFun := fun k ↦ k.1.toNat, left_inv := Int.toNat_natCast
        right_inv := fun k ↦ Subtype.ext (Int.toNat_of_nonneg (Set.mem_Ici.1 k.2)) }
    have hterm : ((fun k : Set.Ici (0 : ℤ) ↦ r₁ ^ k.1 * ‖w‖ ^ (-k.1)) ∘ e) =
        fun m : ℕ ↦ (r₁ / ‖w‖) ^ m := funext fun m ↦ by
      simp [e, zpow_neg, zpow_natCast, div_eq_mul_inv, mul_pow]
    have hsum : Summable fun m : ℕ ↦ (r₁ / ‖w‖) ^ m :=
      summable_geometric_of_lt_one (by positivity) hlt1
    refine ⟨fun _ _ hwz ↦ absurd hwz hw0, e.summable_iff.1 (hterm ▸ hsum), ?_⟩
    rw [← e.tsum_eq (fun k : Set.Ici (0 : ℤ) ↦ r₁ ^ k.1 * ‖w‖ ^ (-k.1))]
    simp_rw [show ∀ m, r₁ ^ (e m).1 * ‖w‖ ^ (-(e m).1) = (r₁ / ‖w‖) ^ m from congrFun hterm]
    rw [tsum_geometric_of_lt_one (by positivity) hlt1]; simp
  · have hne : Set.Iic (0 : ℤ) ≠ Set.Ici (0 : ℤ) := fun h ↦ by
      have : (1 : ℤ) ∈ Set.Ici (0 : ℤ) := by norm_num
      rw [← h] at this; norm_num at this
    simp only [hne, ↓reduceIte, Set.mem_ofPred_eq] at hw
    have hlt1 : ‖w‖ / r₁ < 1 := (div_lt_one hr₁).2 hw
    let e : ℕ ≃ Set.Iic (0 : ℤ) :=
      { toFun := fun m ↦ ⟨-(m : ℤ), Set.mem_Iic.2 (by simp)⟩
        invFun := fun k ↦ (-k.1).toNat, left_inv := fun m ↦ by simp
        right_inv := fun k ↦ Subtype.ext (by
          have hk := Int.toNat_of_nonneg (Int.neg_nonneg.2 (Set.mem_Iic.1 k.2)); dsimp; linarith) }
    have hterm : ((fun k : Set.Iic (0 : ℤ) ↦ r₁ ^ k.1 * ‖w‖ ^ (-k.1)) ∘ e) =
        fun m : ℕ ↦ (‖w‖ / r₁) ^ m := funext fun m ↦ by
      simp [e, zpow_neg, zpow_natCast, div_eq_mul_inv, mul_pow, mul_comm]
    have hsum : Summable fun m : ℕ ↦ (‖w‖ / r₁) ^ m :=
      summable_geometric_of_lt_one (by positivity) hlt1
    refine ⟨fun k hk _ ↦ Set.mem_Iic.1 hk, e.summable_iff.1 (hterm ▸ hsum), ?_⟩
    rw [← e.tsum_eq (fun k : Set.Iic (0 : ℤ) ↦ r₁ ^ k.1 * ‖w‖ ^ (-k.1))]
    simp_rw [show ∀ m, r₁ ^ (e m).1 * ‖w‖ ^ (-(e m).1) = (‖w‖ / r₁) ^ m from congrFun hterm]
    rw [tsum_geometric_of_lt_one (by positivity) hlt1, ite_eq_right_iff.2 fun h ↦ absurd h hne]

private def univPiEquiv {n : ℕ} (D_coord : Fin n → Set ℤ) :
    ((i : Fin n) → D_coord i) ≃ Set.pi Set.univ D_coord where
  toFun k := ⟨fun i ↦ (k i).1, fun i _ ↦ (k i).2⟩
  invFun k i := ⟨k.1 i, k.2 i (Set.mem_univ i)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Orthant growth convergence criterion `\eqref{est1}`: if `D = ∏ᵢ Dᵢ` with each `Dᵢ` either
`ℕ₀` or `-ℕ₀`, and `p(f(k)) ≤ M_p ∏ᵢ rᵢ^{kᵢ}` on `D`, then the multidimensional $Z$-transform of
`f` exists on `Ω = ∏ᵢ Ωᵢ`. -/
theorem hasZTransformOn_of_orthant_bound {X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] {n : ℕ} (D_coord : Fin n → Set ℤ)
    (hD : ∀ i : Fin n, D_coord i = Set.Ici (0 : ℤ) ∨ D_coord i = Set.Iic (0 : ℤ))
    (r : Fin n → ℝ) (hr : ∀ i : Fin n, 0 < r i) {f : (Fin n → ℤ) → X}
    (hf : ∀ p : Seminorm ℂ X, Continuous p → ∃ M : ℝ,
      ∀ k ∈ Set.pi Set.univ D_coord, p (f k) ≤ M * ∏ i : Fin n, r i ^ k i) :
    let D : Set (Fin n → ℤ) := Set.pi Set.univ D_coord
    let Ω : Set (Fin n → ℂ) := Set.pi Set.univ fun i ↦
      if D_coord i = Set.Ici 0 then {w : ℂ | r i < ‖w‖} else {w : ℂ | ‖w‖ < r i}
    HasZTransformOn D Ω f := by
  intro D Ω
  have hD_ne : D.Nonempty := ⟨0, fun i _ ↦ by rcases hD i with hi | hi <;> simp [hi]⟩
  have hΩ_ne : Ω.Nonempty := ⟨fun i ↦ if D_coord i = Set.Ici 0 then ((r i + 1 : ℝ) : ℂ) else 0,
    fun i _ ↦ by
      by_cases hi : D_coord i = Set.Ici 0
      · simp only [hi, ↓reduceIte, Set.mem_ofPred_eq, Complex.norm_real,
          Real.norm_of_nonneg (by linarith [hr i] : 0 ≤ r i + 1)]
        linarith
      · simp [hi, hr i]⟩
  refine (hasZTransformOn_def D Ω f).2 ⟨hD_ne, hΩ_ne, fun z hz ↦ ?_⟩
  have h1d (i) := geom_orthant_1d (D_coord i) (hD i) (hr i) (hz i (Set.mem_univ i))
  refine (hasZTransformAt_def D f z).2 ⟨fun k hk ↦ (zPowDefined_iff _ _).2 fun i hzi ↦
      Int.neg_nonneg.2 ((h1d i).1 (k i) (hk i (Set.mem_univ i)) hzi), fun p hp ↦ ?_⟩
  obtain ⟨M, hM⟩ := hf p hp
  let e := univPiEquiv D_coord
  have hpi := summable_pi_prod_nonneg (fun i (k : D_coord i) ↦ r i ^ k.1 * ‖z i‖ ^ (-k.1))
    (fun i k ↦ mul_nonneg (zpow_nonneg (hr i).le _) (zpow_nonneg (norm_nonneg _) _))
    fun i ↦ (h1d i).2.1
  have hD_sum : Summable fun k : D ↦ ∏ i : Fin n, r i ^ k.1 i * ‖z i‖ ^ (-k.1 i) :=
    e.summable_iff.1 hpi.1
  have hM_sum : Summable fun k : D ↦ M * ∏ i : Fin n, r i ^ k.1 i * ‖z i‖ ^ (-k.1 i) :=
    hD_sum.mul_left M
  refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (apply_nonneg p _) (mvNormZPow_nonneg _ _))
    (fun k ↦ ?_) hM_sum
  rw [mvNormZPow_def]
  calc p (f k.1) * ∏ i : Fin n, ‖z i‖ ^ (-k.1 i)
      ≤ (M * ∏ i : Fin n, r i ^ k.1 i) * ∏ i : Fin n, ‖z i‖ ^ (-k.1 i) :=
        mul_le_mul_of_nonneg_right (hM k.1 k.2) (Finset.prod_nonneg fun _ _ ↦
          zpow_nonneg (norm_nonneg _) _)
    _ = M * ∏ i : Fin n, r i ^ k.1 i * ‖z i‖ ^ (-k.1 i) := by
        rw [mul_assoc, ← Finset.prod_mul_distrib]

/-- Seminorm bound `\eqref{est1}` on an orthant convergence region:
`p (zTransform D f z) ≤ M * ∏ i, (if D_coord i = Ici 0 then (1 - r i / ‖z i‖)⁻¹ else ...)` -/
theorem seminorm_zTransform_le_of_orthant_bound {X : Type*} [AddCommGroup X] [Module ℂ X]
    [Module ℝ X] [IsScalarTower ℝ ℂ X] [UniformSpace X] [IsUniformAddGroup X]
    [ContinuousSMul ℂ X] [LocallyConvexSpace ℝ X] [SeqCompleteSpace X]
    {n : ℕ} (D_coord : Fin n → Set ℤ)
    (hD : ∀ i : Fin n, D_coord i = Set.Ici (0 : ℤ) ∨ D_coord i = Set.Iic (0 : ℤ))
    (r : Fin n → ℝ) (hr : ∀ i : Fin n, 0 < r i) {f : (Fin n → ℤ) → X}
    (p : Seminorm ℂ X) (hp : Continuous p) {M : ℝ}
    (hM : ∀ k ∈ Set.pi Set.univ D_coord, p (f k) ≤ M * ∏ i : Fin n, r i ^ k i)
    {z : Fin n → ℂ}
    (hz : z ∈ Set.pi Set.univ fun i ↦
      if D_coord i = Set.Ici 0 then {w : ℂ | r i < ‖w‖} else {w : ℂ | ‖w‖ < r i})
    (hzt : HasZTransformAt (Set.pi Set.univ D_coord) f z) :
    p (zTransform (Set.pi Set.univ D_coord) f z) ≤
      M * ∏ i : Fin n,
        if D_coord i = Set.Ici 0 then (1 - r i / ‖z i‖)⁻¹ else (1 - ‖z i‖ / r i)⁻¹ := by
  let D : Set (Fin n → ℤ) := Set.pi Set.univ D_coord
  have h1d (i) := (geom_orthant_1d (D_coord i) (hD i) (hr i) (hz i (Set.mem_univ i))).2
  let e := univPiEquiv D_coord
  have hpi := summable_pi_prod_nonneg (fun i (k : D_coord i) ↦ r i ^ k.1 * ‖z i‖ ^ (-k.1))
    (fun i k ↦ mul_nonneg (zpow_nonneg (hr i).le _) (zpow_nonneg (norm_nonneg _) _))
    fun i ↦ (h1d i).1
  have hD_sum : Summable fun k : D ↦ ∏ i : Fin n, r i ^ k.1 i * ‖z i‖ ^ (-k.1 i) :=
    e.summable_iff.1 hpi.1
  have hM_sum : Summable fun k : D ↦ M * ∏ i : Fin n, r i ^ k.1 i * ‖z i‖ ^ (-k.1 i) :=
    hD_sum.mul_left M
  have hp_sum : Summable fun k : D ↦ p (f k.1) * mvNormZPow z (-k.1) :=
    ((hasZTransformAt_def D f z).1 hzt).2 p hp
  have htsum_norm : p (zTransform D f z) ≤ ∑' k : D, p (f k.1) * mvNormZPow z (-k.1) := by
    rw [zTransform_apply]
    refine le_of_tendsto (hp.continuousAt.tendsto.comp hzt.summable.hasSum)
      (Eventually.of_forall fun s ↦ ?_)
    refine (Finset.le_sum_of_subadditive p (map_zero p).le (map_add_le_add p) s _).trans ?_
    have hterm : (∑ k ∈ s, p (mvZPow z (-k.1) • f k.1)) =
        ∑ k ∈ s, p (f k.1) * mvNormZPow z (-k.1) :=
      Finset.sum_congr rfl fun k _ ↦ by rw [map_smul_eq_mul, norm_mvZPow, mul_comm]
    rw [hterm]
    exact hp_sum.sum_le_tsum s fun _ _ ↦ mul_nonneg (apply_nonneg p _) (mvNormZPow_nonneg _ _)
  have htsum_le : (∑' k : D, p (f k.1) * mvNormZPow z (-k.1)) ≤
      ∑' k : D, M * ∏ i : Fin n, r i ^ k.1 i * ‖z i‖ ^ (-k.1 i) :=
    hp_sum.tsum_le_tsum (fun k ↦ by
      rw [mvNormZPow_def]
      calc p (f k.1) * ∏ i : Fin n, ‖z i‖ ^ (-k.1 i)
          ≤ (M * ∏ i : Fin n, r i ^ k.1 i) * ∏ i : Fin n, ‖z i‖ ^ (-k.1 i) :=
            mul_le_mul_of_nonneg_right (hM k.1 k.2) (Finset.prod_nonneg fun _ _ ↦
              zpow_nonneg (norm_nonneg _) _)
        _ = M * ∏ i : Fin n, r i ^ k.1 i * ‖z i‖ ^ (-k.1 i) := by
            rw [mul_assoc, ← Finset.prod_mul_distrib]) hM_sum
  refine htsum_norm.trans (htsum_le.trans_eq ?_)
  rw [tsum_mul_left, ← e.tsum_eq (fun k : D ↦ ∏ i, r i ^ k.1 i * ‖z i‖ ^ (-k.1 i))]
  rw [show (∑' k : (i : Fin n) → D_coord i,
      ∏ i : Fin n, r i ^ (e k).1 i * ‖z i‖ ^ (-(e k).1 i)) = ∏ i : Fin n, ∑' x : D_coord i,
      r i ^ x.1 * ‖z i‖ ^ (-x.1) from hpi.2]
  congr 1; exact Finset.prod_congr rfl fun i _ ↦ (h1d i).2

private def piSnocEquiv {n : ℕ} (D_s : Fin n → Set ℤ) (D_v : Set ℤ) :
    Set.pi Set.univ (Fin.snoc (α := fun _ ↦ Set ℤ) D_s D_v) ≃ ((i : Fin n) → D_s i) × D_v where
  toFun k := (fun i ↦ ⟨k.1 (Fin.castSucc i), by
    simpa only [Fin.snoc_castSucc] using k.2 (Fin.castSucc i) (Set.mem_univ _)⟩,
    ⟨k.1 (Fin.last n), by simpa only [Fin.snoc_last] using k.2 (Fin.last n) (Set.mem_univ _)⟩)
  invFun p := ⟨Fin.snoc (fun i ↦ (p.1 i).1) p.2.1, fun j _ ↦ Fin.lastCases
    (by simpa only [Fin.snoc_last] using p.2.2)
    (fun i ↦ by simpa only [Fin.snoc_castSucc] using (p.1 i).2) j⟩
  left_inv k := Subtype.ext (Fin.snoc_init_self k.1)
  right_inv p := Prod.ext (funext fun i ↦ Subtype.ext (by simp)) (Subtype.ext (by simp))

private lemma tsum_pi_prod_complex {n : ℕ} {β : Fin n → Type*} [∀ i, Countable (β i)]
    (g : (i : Fin n) → β i → ℂ) (hg : ∀ i, Summable fun x : β i ↦ ‖g i x‖) :
    Summable (fun k : (i : Fin n) → β i ↦ ‖∏ i : Fin n, g i (k i)‖) ∧
      (∑' k : (i : Fin n) → β i, ∏ i : Fin n, g i (k i)) = ∏ i : Fin n, ∑' x : β i, g i x := by
  induction n with
  | zero => exact ⟨Summable.of_finite, by simp⟩
  | succ n ih =>
    let e := Fin.consEquiv β
    have htail := ih (fun j ↦ g j.succ) (fun j ↦ hg j.succ)
    have hmul_norm : Summable fun p : β 0 × ((j : Fin n) → β j.succ) ↦
        ‖g 0 p.1‖ * ‖∏ j : Fin n, g j.succ (p.2 j)‖ :=
      (hg 0).mul_of_nonneg htail.1 (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    have hrew_norm : ((fun k : (i : Fin (n + 1)) → β i ↦ ‖∏ i : Fin (n + 1), g i (k i)‖) ∘ e) =
        fun p : β 0 × ((j : Fin n) → β j.succ) ↦ ‖g 0 p.1‖ * ‖∏ j : Fin n, g j.succ (p.2 j)‖ :=
      funext fun p ↦ by simp [e, Fin.prod_univ_succ]
    refine ⟨e.summable_iff.1 (hrew_norm ▸ hmul_norm), ?_⟩
    rw [← e.tsum_eq]
    simp_rw [e, Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [← htail.2, ← tsum_mul_tsum_of_summable_norm (hg 0) htail.1]

/-- Convergence of the $Z$-transform of a separated product sequence on `∏ᵢ Dᵢ × D_v`
(`Prop. linear1(i)`). -/
theorem hasZTransformOn_piProd {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {n : ℕ} (D_s : Fin n → Set ℤ) (D_v : Set ℤ) (Ω : Set (Fin (n + 1) → ℂ))
    (f_scalar : Fin n → ℤ → ℂ) (f_vec : ℤ → X)
    (ha : ∀ i : Fin n,
      HasScalarZTransform1DOn (D_s i) ((fun z ↦ z (Fin.castSucc i)) '' Ω) (f_scalar i))
    (hb : HasZTransform1DOn D_v ((fun z ↦ z (Fin.last n)) '' Ω) f_vec) :
    HasZTransformOn (Set.pi Set.univ (Fin.snoc D_s D_v)) Ω
      (fun k ↦ (∏ i : Fin n, f_scalar i (k (Fin.castSucc i))) • f_vec (k (Fin.last n))) := by
  have hb' := (hasZTransform1DOn_def D_v _ f_vec).1 hb
  obtain ⟨_, z₀, hz₀, _⟩ := hb'.2.1
  obtain ⟨kv, hkv⟩ := hb'.1
  choose ks hks_mem using fun i : Fin n ↦
    ((hasScalarZTransform1DOn_def (D_s i) _ (f_scalar i)).1 (ha i)).1
  have hD_ne : (Set.pi Set.univ (Fin.snoc (α := fun _ ↦ Set ℤ) D_s D_v)).Nonempty :=
    ⟨Fin.snoc ks kv, fun j _ ↦ Fin.lastCases (by simpa using hkv)
      (fun i ↦ by simpa using hks_mem i) j⟩
  refine (hasZTransformOn_def _ _ _).2 ⟨hD_ne, ⟨z₀, hz₀⟩, fun z hz ↦ ?_⟩
  refine (hasZTransformAt_def _ _ _).2 ⟨fun k hk ↦ (zPowDefined_iff _ _).2 fun j hzj ↦ ?_,
    fun p hp ↦ ?_⟩
  · refine Fin.lastCases (fun hzl ↦ Int.neg_nonneg.2 (hb'.2.2.1 (z (Fin.last n)) ⟨z, hz, rfl⟩ _
      (by simpa using hk (Fin.last n) (Set.mem_univ _)) hzl)) (fun i hzi ↦ ?_) j hzj
    have hai := ((hasScalarZTransform1DOn_def (D_s i) _ (f_scalar i)).1 (ha i)).2.2.1
    exact Int.neg_nonneg.2 (hai (z (Fin.castSucc i)) ⟨z, hz, rfl⟩ _
      (by simpa using hk (Fin.castSucc i) (Set.mem_univ _)) hzi)
  · let e := piSnocEquiv D_s D_v
    have hprod_s := summable_pi_prod_nonneg
      (fun i (m : D_s i) ↦ ‖f_scalar i m.1‖ * ‖z (Fin.castSucc i)‖ ^ (-m.1))
      (fun i m ↦ mul_nonneg (norm_nonneg _) (zpow_nonneg (norm_nonneg _) _))
      fun i ↦ ((hasScalarZTransform1DOn_def (D_s i) _ (f_scalar i)).1 (ha i)).2.2.2
        (z (Fin.castSucc i)) ⟨z, hz, rfl⟩
    have hmul : Summable fun q : ((i : Fin n) → D_s i) × D_v ↦
        (∏ i : Fin n, ‖f_scalar i (q.1 i).1‖ * ‖z (Fin.castSucc i)‖ ^ (-(q.1 i).1)) *
          (p (f_vec q.2.1) * ‖z (Fin.last n)‖ ^ (-q.2.1)) :=
      hprod_s.1.mul_of_nonneg (hb'.2.2.2 p hp (z (Fin.last n)) ⟨z, hz, rfl⟩)
        (fun _ ↦ Finset.prod_nonneg fun _ _ ↦
          mul_nonneg (norm_nonneg _) (zpow_nonneg (norm_nonneg _) _))
        fun _ ↦ mul_nonneg (apply_nonneg p _) (zpow_nonneg (norm_nonneg _) _)
    refine (e.summable_iff.2 hmul).congr fun k ↦ ?_
    dsimp only [Function.comp_apply, e, piSnocEquiv, Equiv.coe_fn_mk]
    rw [map_smul_eq_mul, mvNormZPow_def, Fin.prod_univ_castSucc, norm_prod]
    simp_rw [Pi.neg_apply, Finset.prod_mul_distrib]; ring

/-- Separation-of-variables formula (`Prop. linear1(i)`): the $Z$-transform of a separated
product sequence factors as the product of the 1D scalar $Z$-transforms times the 1D vector-valued
$Z$-transform. -/
theorem zTransform_piProd {X : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X]
    [IsScalarTower ℝ ℂ X] [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul ℂ X]
    [LocallyConvexSpace ℝ X] [T2Space X] [SeqCompleteSpace X]
    {n : ℕ} (D_s : Fin n → Set ℤ) (D_v : Set ℤ) (Ω : Set (Fin (n + 1) → ℂ))
    (f_scalar : Fin n → ℤ → ℂ) (f_vec : ℤ → X)
    (ha : ∀ i : Fin n,
      HasScalarZTransform1DOn (D_s i) ((fun z ↦ z (Fin.castSucc i)) '' Ω) (f_scalar i))
    (hb : HasZTransform1DOn D_v ((fun z ↦ z (Fin.last n)) '' Ω) f_vec)
    {z : Fin (n + 1) → ℂ} (hz : z ∈ Ω) :
    zTransform (Set.pi Set.univ (Fin.snoc D_s D_v))
        (fun k ↦ (∏ i : Fin n, f_scalar i (k (Fin.castSucc i))) • f_vec (k (Fin.last n))) z =
      (∏ i : Fin n, scalarZTransform1D (D_s i) (f_scalar i) (z (Fin.castSucc i))) •
        zTransform1D D_v f_vec (z (Fin.last n)) := by
  have hmv := hasZTransformOn_piProd D_s D_v Ω f_scalar f_vec ha hb
  have hmv_sum := (((hasZTransformOn_def _ _ _).1 hmv).2.2 z hz).summable
  have hv_sum : Summable fun m : D_v ↦ z (Fin.last n) ^ (-m.1) • f_vec m.1 :=
    LocallyConvex.summable_of_countable_of_continuous_seminorm fun p hp ↦ by
      simpa only [map_smul_eq_mul, norm_zpow, mul_comm] using
        ((hasZTransform1DOn_def D_v _ f_vec).1 hb).2.2.2 p hp (z (Fin.last n)) ⟨z, hz, rfl⟩
  rw [LocallyConvex.eq_iff_forall_strongDual]; intro ℓ
  rw [zTransform_apply, (hmv_sum.hasSum.map ℓ ℓ.continuous).tsum_eq.symm, map_smul,
    zTransform1D_apply, (hv_sum.hasSum.map ℓ ℓ.continuous).tsum_eq.symm]
  let e := piSnocEquiv D_s D_v
  have hprod_c := tsum_pi_prod_complex
    (fun i (m : D_s i) ↦ f_scalar i m.1 * z (Fin.castSucc i) ^ (-m.1)) fun i ↦ by
      simpa only [norm_mul, norm_zpow] using
        ((hasScalarZTransform1DOn_def (D_s i) _ (f_scalar i)).1 (ha i)).2.2.2
          (z (Fin.castSucc i)) ⟨z, hz, rfl⟩
  have hv_ℓ : Summable fun m : D_v ↦ ‖ℓ (z (Fin.last n) ^ (-m.1) • f_vec m.1)‖ := by
    have hns := ((hasZTransform1DOn_def D_v _ f_vec).1 hb).2.2.2
      ((normSeminorm ℂ ℂ).comp ℓ.toLinearMap) (continuous_norm.comp ℓ.continuous)
      (z (Fin.last n)) ⟨z, hz, rfl⟩
    refine hns.congr fun m ↦ ?_
    simp only [map_smul, smul_eq_mul, norm_mul, norm_zpow, Seminorm.comp_apply,
      coe_normSeminorm, ContinuousLinearMap.coe_coe, mul_comm]
  rw [← e.symm.tsum_eq]
  have hrew : ((fun k : Set.pi Set.univ (Fin.snoc (α := fun _ ↦ Set ℤ) D_s D_v) ↦
        ℓ (mvZPow z (-k.1) •
          ((∏ i : Fin n, f_scalar i (k.1 (Fin.castSucc i))) • f_vec (k.1 (Fin.last n))))) ∘
        e.symm) =
      fun q : ((i : Fin n) → D_s i) × D_v ↦
        (∏ i : Fin n, f_scalar i (q.1 i).1 * z (Fin.castSucc i) ^ (-(q.1 i).1)) *
          ℓ (z (Fin.last n) ^ (-q.2.1) • f_vec q.2.1) := funext fun q ↦ by
    dsimp only [Function.comp_apply]
    have hs_eq (i) : (e.symm q).1 (Fin.castSucc i) = (q.1 i).1 := by simp [e, piSnocEquiv]
    have hv_eq : (e.symm q).1 (Fin.last n) = q.2.1 := by simp [e, piSnocEquiv]
    rw [smul_smul, mvZPow_def, Fin.prod_univ_castSucc]
    simp_rw [Pi.neg_apply, hs_eq, hv_eq]
    rw [map_smul, smul_eq_mul, map_smul, smul_eq_mul, Finset.prod_mul_distrib]
    ring
  have hrew' : (fun c : ((i : Fin n) → D_s i) × D_v ↦
      (⇑ℓ ∘ fun k : Set.pi Set.univ (Fin.snoc (α := fun _ ↦ Set ℤ) D_s D_v) ↦
        mvZPow z (-k.1) •
          ((∏ i : Fin n, f_scalar i (k.1 (Fin.castSucc i))) • f_vec (k.1 (Fin.last n))))
        (e.symm c)) =
      fun q : ((i : Fin n) → D_s i) × D_v ↦
        (∏ i : Fin n, f_scalar i (q.1 i).1 * z (Fin.castSucc i) ^ (-(q.1 i).1)) *
          ℓ (z (Fin.last n) ^ (-q.2.1) • f_vec q.2.1) := hrew
  rw [hrew', ← tsum_mul_tsum_of_summable_norm hprod_c.1 hv_ℓ, hprod_c.2]
  simp only [scalarZTransform1D_apply, smul_eq_mul, Function.comp_apply]

/-- Separation of variables under coordinatewise exponential bounds on orthants
(`Prop. linear1(ii)`). -/
theorem zTransform_piProd_of_orthant_bound {X : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X]
    [IsScalarTower ℝ ℂ X] [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul ℂ X]
    [LocallyConvexSpace ℝ X] [T2Space X] [SeqCompleteSpace X]
    {n : ℕ} (D_s : Fin n → Set ℤ) (D_v : Set ℤ)
    (hDs : ∀ i : Fin n, D_s i = Set.Ici (0 : ℤ) ∨ D_s i = Set.Iic (0 : ℤ))
    (hDv : D_v = Set.Ici (0 : ℤ) ∨ D_v = Set.Iic (0 : ℤ))
    (r : Fin (n + 1) → ℝ) (hr : ∀ i : Fin (n + 1), 0 < r i)
    (f_scalar : Fin n → ℤ → ℂ) (f_vec : ℤ → X) (m : Fin n → ℝ)
    (hm : ∀ i : Fin n, ∀ k ∈ D_s i, ‖f_scalar i k‖ ≤ m i * r (Fin.castSucc i) ^ k)
    (hM : ∀ p : Seminorm ℂ X, Continuous p → ∃ M : ℝ,
      ∀ k ∈ D_v, p (f_vec k) ≤ M * r (Fin.last n) ^ k) :
    let D : Set (Fin (n + 1) → ℤ) := Set.pi Set.univ (Fin.snoc D_s D_v)
    let Ω_s : Fin n → Set ℂ := fun i ↦
      if D_s i = Set.Ici 0 then {w : ℂ | r (Fin.castSucc i) < ‖w‖}
      else {w : ℂ | ‖w‖ < r (Fin.castSucc i)}
    let Ω_v : Set ℂ :=
      if D_v = Set.Ici 0 then {w : ℂ | r (Fin.last n) < ‖w‖}
      else {w : ℂ | ‖w‖ < r (Fin.last n)}
    let Ω : Set (Fin (n + 1) → ℂ) := Set.pi Set.univ (Fin.snoc Ω_s Ω_v)
    let f : (Fin (n + 1) → ℤ) → X :=
      fun k ↦ (∏ i : Fin n, f_scalar i (k (Fin.castSucc i))) • f_vec (k (Fin.last n))
    HasZTransformOn D Ω f ∧ ∀ z ∈ Ω,
      zTransform D f z =
        (∏ i : Fin n, scalarZTransform1D (D_s i) (f_scalar i) (z (Fin.castSucc i))) •
          zTransform1D D_v f_vec (z (Fin.last n)) := by
  intro D Ω_s Ω_v Ω f
  have hΩ_ne : Ω.Nonempty := ⟨Fin.snoc
    (fun i ↦ if D_s i = Set.Ici 0 then ((r (Fin.castSucc i) + 1 : ℝ) : ℂ) else 0)
    (if D_v = Set.Ici 0 then ((r (Fin.last n) + 1 : ℝ) : ℂ) else 0), fun j _ ↦ by
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simp only [Fin.snoc_last, Ω_v]
        by_cases hv : D_v = Set.Ici 0
        · simp only [hv, ↓reduceIte, Set.mem_ofPred_eq, Complex.norm_real,
            Real.norm_of_nonneg (by linarith [hr (Fin.last n)] : 0 ≤ r (Fin.last n) + 1)]
          linarith
        · simp [hv, hr (Fin.last n)]
      · simp only [Fin.snoc_castSucc, Ω_s]
        by_cases hs : D_s i = Set.Ici 0
        · simp only [hs, ↓reduceIte, Set.mem_ofPred_eq, Complex.norm_real,
            Real.norm_of_nonneg (by linarith [hr (Fin.castSucc i)] : 0 ≤ r (Fin.castSucc i) + 1)]
          linarith
        · simp [hs, hr (Fin.castSucc i)]⟩
  have ha : ∀ i : Fin n,
      HasScalarZTransform1DOn (D_s i) ((fun z ↦ z (Fin.castSucc i)) '' Ω) (f_scalar i) := fun i ↦ by
    refine (hasScalarZTransform1DOn_def _ _ _).2
      ⟨⟨0, by rcases hDs i with hi | hi <;> simp [hi]⟩, hΩ_ne.image _,
        fun w ⟨z, hz, hzw⟩ k hk hw0 ↦ ?_, fun w ⟨z, hz, hzw⟩ ↦ ?_⟩
    · have hzi : z (Fin.castSucc i) ∈ Ω_s i := by simpa using hz (Fin.castSucc i) (Set.mem_univ _)
      exact (geom_orthant_1d (D_s i) (hDs i) (hr (Fin.castSucc i)) hzi).1 k hk (hzw.trans hw0)
    · have hzi : z (Fin.castSucc i) ∈ Ω_s i := by simpa using hz (Fin.castSucc i) (Set.mem_univ _)
      have hg := (geom_orthant_1d (D_s i) (hDs i) (hr (Fin.castSucc i)) hzi).2.1
      rw [← hzw]
      refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _)
          (zpow_nonneg (norm_nonneg _) _)) (fun k ↦ ?_) (hg.mul_left (m i))
      calc ‖f_scalar i k.1‖ * ‖z (Fin.castSucc i)‖ ^ (-k.1)
          ≤ (m i * r (Fin.castSucc i) ^ k.1) * ‖z (Fin.castSucc i)‖ ^ (-k.1) :=
            mul_le_mul_of_nonneg_right (hm i k.1 k.2) (zpow_nonneg (norm_nonneg _) _)
        _ = m i * (r (Fin.castSucc i) ^ k.1 * ‖z (Fin.castSucc i)‖ ^ (-k.1)) := by ring
  have hb : HasZTransform1DOn D_v ((fun z ↦ z (Fin.last n)) '' Ω) f_vec := by
    refine (hasZTransform1DOn_def _ _ _).2
      ⟨⟨0, by rcases hDv with hv | hv <;> simp [hv]⟩, hΩ_ne.image _,
        fun w ⟨z, hz, hzw⟩ k hk hw0 ↦ ?_, fun p hp w ⟨z, hz, hzw⟩ ↦ ?_⟩
    · have hzl : z (Fin.last n) ∈ Ω_v := by simpa using hz (Fin.last n) (Set.mem_univ _)
      exact (geom_orthant_1d D_v hDv (hr (Fin.last n)) hzl).1 k hk (hzw.trans hw0)
    · have hzl : z (Fin.last n) ∈ Ω_v := by simpa using hz (Fin.last n) (Set.mem_univ _)
      have hg := (geom_orthant_1d D_v hDv (hr (Fin.last n)) hzl).2.1
      obtain ⟨M, hMp⟩ := hM p hp
      rw [← hzw]
      refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (apply_nonneg p _)
          (zpow_nonneg (norm_nonneg _) _)) (fun k ↦ ?_) (hg.mul_left M)
      calc p (f_vec k.1) * ‖z (Fin.last n)‖ ^ (-k.1)
          ≤ (M * r (Fin.last n) ^ k.1) * ‖z (Fin.last n)‖ ^ (-k.1) :=
            mul_le_mul_of_nonneg_right (hMp k.1 k.2) (zpow_nonneg (norm_nonneg _) _)
        _ = M * (r (Fin.last n) ^ k.1 * ‖z (Fin.last n)‖ ^ (-k.1)) := by ring
  exact ⟨hasZTransformOn_piProd D_s D_v Ω f_scalar f_vec ha hb,
    fun z hz ↦ zTransform_piProd D_s D_v Ω f_scalar f_vec ha hb hz⟩

end OrthantEstimatesAndPiProd

end Papers.arxiv_2602_13381
