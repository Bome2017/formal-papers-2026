/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Cortild, Mathias Staudigl, Juan
   Peypouquet, Coralia Cartis, "Stochastic Nonconvex Bilevel Optimization: Improved Rates
   Without Rare-Visit Assumption", arXiv:2609.06580 (v1),
   https://arxiv.org/abs/2609.06580v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_06580.Rates

/-!
# Anytime Convergence Rates for SDBGD

Formalization of Part 2 (Anytime) of Corollary 3.1 for Stochastic Dynamic
Barrier Gradient Descent (SDBGD): explicit non-asymptotic bounds and `Asymptotics.IsBigO` rates
for `a ∈ (0, 1/3)` and `K ≥ 2` under decaying parameter schedules `\eta_k \propto (k + 1)^{-a}`,
`\beta_k \propto \eta_k^{-3} (k + 1)^{-1}`, `\rho_k \propto \eta_k^{-2} (k + 1)^{-2}`,
`B_{f,k} \ge c_{B_f} \eta_k^4 (k + 1)^2`, and
`B_{g,k} \ge c_{B_g} \max(\eta_k^{-2}, \eta_k^6 (k + 1)^4)`.

## Main declarations

- `Papers.arxiv_2609_06580.anytime_rates_grad_g`: explicit `O(K^{-2a} \log K)` lower-level
  bound.
- `Papers.arxiv_2609_06580.anytime_rates_dir_of_lt_quarter`: explicit `O(K^{-2a})` upper-level
  bound for `0 < a < 1/4`.
- `Papers.arxiv_2609_06580.anytime_rates_dir_of_quarter_le`: explicit `O(K^{2a - 1} \log K)`
  upper-level bound for `1/4 ≤ a < 1/3`.
- `Papers.arxiv_2609_06580.anytime_isBigO_grad_g`,
  `Papers.arxiv_2609_06580.anytime_isBigO_dir_of_lt_quarter`,
  `Papers.arxiv_2609_06580.anytime_isBigO_dir_of_quarter_le`: `Asymptotics.IsBigO` anytime
  rate statements.

## Source correspondence

From `arXiv:2609.06580v1`:

- `S3_Algorithm.tex`: `\label{coro:rates}`, Part 2 (`anytime_rates_*`, `anytime_isBigO_*`).
- `SA_Proofs.tex`: `\label{app:proof_coro_rates}` (anytime schedule analysis).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Asymptotics Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal Gradient MeasureTheory ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2609_06580

/-! ### Corollary 3.1, Part 2: Anytime convergence rates -/

section Anytime

variable {H Ω Ξ Ζ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ] [MeasurableSpace Ζ]

private lemma sum_inv_succ_le_mul_log {K : ℕ} (hK : 2 ≤ K) :
    ∑ k ∈ Finset.range K, ((k : ℝ) + 1)⁻¹ ≤ (1 + (Real.log 2)⁻¹) * Real.log K := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogK : Real.log 2 ≤ Real.log K := Real.log_le_log (by norm_num) (by exact_mod_cast hK)
  have h1 : 1 ≤ (Real.log 2)⁻¹ * Real.log K := by
    rw [← div_eq_inv_mul, one_le_div hlog2]; exact hlogK
  linarith [sum_inv_succ_le_one_add_log (by omega : 1 ≤ K)]

private lemma rpow_le_one_of_one_le_of_nonpos {t p : ℝ} (ht : 1 ≤ t) (hp : p ≤ 0) :
    t ^ p ≤ 1 := by
  calc
    t ^ p ≤ 1 ^ p := Real.rpow_le_rpow_of_nonpos zero_lt_one ht hp
    _ = 1 := Real.one_rpow p

private lemma real_rpow_eq_inv_of_neg_one {t : ℝ} (ht : 0 < t) :
    t ^ (-1 : ℝ) = t⁻¹ := by
  rw [Real.rpow_neg ht.le, Real.rpow_one]

private lemma rpow_mul_rpow_add {t p q : ℝ} (ht : 0 < t) :
    t ^ p * t ^ q = t ^ (p + q) :=
  (Real.rpow_add ht p q).symm

private lemma rpow_div_rpow_sub {t p q : ℝ} (ht : 0 < t) :
    t ^ p / t ^ q = t ^ (p - q) :=
  (Real.rpow_sub ht p q).symm

private lemma anytime_schedule_properties {Lf Lg : ℝ}
    {a cη cβ cρ : ℝ} (ha0 : 0 < a) (ha3 : a < 1 / 3)
    (hcη : 0 < cη) (hcβ : 0 < cβ) (hcρ : 0 < cρ)
    {η β ρ : ℕ → ℝ}
    (hη_eq : ∀ k, η k = cη * ((k : ℝ) + 1) ^ (-a))
    (hη_le0 : cη ≤ 1 / (2 * (Lf + 2 * Lg)))
    (hβ_eq : ∀ k, β k = cβ * (η k) ^ (-3 : ℝ) * ((k : ℝ) + 1) ^ (-1 : ℝ))
    (hβ_le0 : cβ / cη ^ 3 ≤ 1)
    (hρ_eq : ∀ k, ρ k = cρ * (η k) ^ (-2 : ℝ) * ((k : ℝ) + 1) ^ (-2 : ℝ)) :
    (∀ k, 0 < η k) ∧ (∀ k, 0 < β k) ∧ (∀ k, 0 < ρ k) ∧
      (∀ k, η k ≤ 1 / (2 * (Lf + 2 * Lg))) ∧ (∀ k, β k ≤ 1) ∧
      (∀ k, η (k + 1) ≤ η k) ∧ (∀ k, β (k + 1) ≤ β k) ∧
      (∀ k, η k * β k = (cβ / cη ^ 2) * ((k : ℝ) + 1) ^ (2 * a - 1)) ∧
      (∀ k, β k / η k = (cβ / cη ^ 4) * ((k : ℝ) + 1) ^ (4 * a - 1)) := by
  have hη_pos : ∀ k, 0 < η k := fun k ↦ by rw [hη_eq k]; positivity
  have hβ_simp : ∀ k, β k = (cβ / cη ^ 3) * ((k : ℝ) + 1) ^ (3 * a - 1) := fun k ↦
    (power_param_identities (cBf := 1) (cBg := 1) hcη (by positivity)
      (hη_eq k) (hβ_eq k) (hρ_eq k)).1
  have hρ_simp : ∀ k, ρ k = (cρ / cη ^ 2) * ((k : ℝ) + 1) ^ (2 * a - 2) := fun k ↦
    (power_param_identities (cBf := 1) (cBg := 1) hcη (by positivity)
      (hη_eq k) (hβ_eq k) (hρ_eq k)).2.1
  have hβ_pos : ∀ k, 0 < β k := fun k ↦ by rw [hβ_simp k]; positivity
  have hρ_pos : ∀ k, 0 < ρ k := fun k ↦ by rw [hρ_simp k]; positivity
  have hηβ_simp : ∀ k, η k * β k = (cβ / cη ^ 2) * ((k : ℝ) + 1) ^ (2 * a - 1) := fun k ↦ by
    have ht_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [hη_eq k, hβ_simp k]
    have hpow : ((k : ℝ) + 1) ^ (-a) * ((k : ℝ) + 1) ^ (3 * a - 1) =
        ((k : ℝ) + 1) ^ (2 * a - 1) := by rw [rpow_mul_rpow_add ht_pos]; congr 1; ring
    calc
      cη * ((k : ℝ) + 1) ^ (-a) * (cβ / cη ^ 3 * ((k : ℝ) + 1) ^ (3 * a - 1))
          = (cβ / cη ^ 2) * (((k : ℝ) + 1) ^ (-a) * ((k : ℝ) + 1) ^ (3 * a - 1)) := by
            field_simp [hcη.ne']
      _ = (cβ / cη ^ 2) * ((k : ℝ) + 1) ^ (2 * a - 1) := by rw [hpow]
  have hratio_simp : ∀ k, β k / η k = (cβ / cη ^ 4) * ((k : ℝ) + 1) ^ (4 * a - 1) := fun k ↦ by
    have ht_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [hβ_simp k, hη_eq k]
    have hpow : ((k : ℝ) + 1) ^ (3 * a - 1) / ((k : ℝ) + 1) ^ (-a) =
        ((k : ℝ) + 1) ^ (4 * a - 1) := by rw [rpow_div_rpow_sub ht_pos]; congr 1; ring
    calc
      cβ / cη ^ 3 * ((k : ℝ) + 1) ^ (3 * a - 1) / (cη * ((k : ℝ) + 1) ^ (-a))
          = (cβ / cη ^ 4) * (((k : ℝ) + 1) ^ (3 * a - 1) / ((k : ℝ) + 1) ^ (-a)) := by
            field_simp [hcη.ne', (Real.rpow_pos_of_pos ht_pos _).ne']
      _ = (cβ / cη ^ 4) * ((k : ℝ) + 1) ^ (4 * a - 1) := by rw [hpow]
  have hη_le : ∀ k, η k ≤ 1 / (2 * (Lf + 2 * Lg)) := fun k ↦ by
    rw [hη_eq k]
    have := rpow_le_one_of_one_le_of_nonpos (t := (k : ℝ) + 1) (p := -a)
      (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by linarith)
    nlinarith
  have hβ_le : ∀ k, β k ≤ 1 := fun k ↦ by
    rw [hβ_simp k]
    have := rpow_le_one_of_one_le_of_nonpos (t := (k : ℝ) + 1) (p := 3 * a - 1)
      (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by linarith)
    have hpos : 0 ≤ cβ / cη ^ 3 := by positivity
    nlinarith
  have hη_anti : ∀ k, η (k + 1) ≤ η k := fun k ↦ by
    rw [hη_eq (k + 1), hη_eq k]
    refine mul_le_mul_of_nonneg_left ?_ hcη.le
    push_cast; exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
  have hβ_anti : ∀ k, β (k + 1) ≤ β k := fun k ↦ by
    rw [hβ_simp (k + 1), hβ_simp k]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    push_cast; exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
  exact ⟨hη_pos, hβ_pos, hρ_pos, hη_le, hβ_le, hη_anti, hβ_anti, hηβ_simp, hratio_simp⟩

private lemma anytime_weight_sum_ge {a cη cβ : ℝ} (ha0 : 0 < a) (ha3 : a < 1 / 3)
    (hcη : 0 < cη) (hcβ : 0 < cβ) {η β : ℕ → ℝ}
    (hηβ : ∀ k, η k * β k = (cβ / cη ^ 2) * ((k : ℝ) + 1) ^ (2 * a - 1)) (K : ℕ) :
    (cβ / cη ^ 2) * (K : ℝ) ^ (2 * a) ≤ ∑ k ∈ Finset.range K, η k * β k := by
  have hrew : ∑ k ∈ Finset.range K, η k * β k =
      (cβ / cη ^ 2) * ∑ k ∈ Finset.range K, ((k : ℝ) + 1) ^ (2 * a - 1) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ hηβ k
  rw [hrew]
  have hsum := sum_rpow_ge_of_neg_one_lt_nonpos (p := 2 * a - 1) (by linarith) (by linarith) K
  rw [show 2 * a - 1 + 1 = 2 * a by ring] at hsum
  exact mul_le_mul_of_nonneg_left hsum (by positivity)

private lemma anytime_bg_ge_right {cBg : ℝ} (hcBg : 0 < cBg) {η : ℕ → ℝ} {Bg : ℕ → ℕ}
    (hBg_ge : ∀ k, cBg * max ((η k) ^ (-2 : ℝ)) ((η k) ^ (6 : ℝ) * ((k : ℝ) + 1) ^ (4 : ℝ)) ≤
      Bg k) (k : ℕ) :
    cBg * (η k) ^ (6 : ℝ) * ((k : ℝ) + 1) ^ (4 : ℝ) ≤ Bg k := by
  have hle := mul_le_mul_of_nonneg_left
    (le_max_right ((η k) ^ (-2 : ℝ)) ((η k) ^ (6 : ℝ) * ((k : ℝ) + 1) ^ (4 : ℝ))) hcBg.le
  have : cBg * ((η k) ^ (6 : ℝ) * ((k : ℝ) + 1) ^ (4 : ℝ)) =
      cBg * (η k) ^ (6 : ℝ) * ((k : ℝ) + 1) ^ (4 : ℝ) := by ring
  linarith [hBg_ge k]

private lemma anytime_eta_sq_R_le {Lf Lg Gf σfSq σgSq a cη cβ cρ cBf cBg : ℝ}
    (hLf : 0 < Lf) (hLg : 0 < Lg) (hGf : 0 < Gf) (hσf : 0 ≤ σfSq) (hσg : 0 ≤ σgSq)
    (ha0 : 0 < a) (ha3 : a < 1 / 3)
    (hcη : 0 < cη) (hcβ : 0 < cβ) (hcρ : 0 < cρ) (hcBf : 0 < cBf) (hcBg : 0 < cBg)
    {η β ρ : ℕ → ℝ} {Bf Bg : ℕ → ℕ}
    (hη_eq : ∀ k, η k = cη * ((k : ℝ) + 1) ^ (-a))
    (hβ_eq : ∀ k, β k = cβ * (η k) ^ (-3 : ℝ) * ((k : ℝ) + 1) ^ (-1 : ℝ)) (hβ_le : ∀ k, β k ≤ 1)
    (hρ_eq : ∀ k, ρ k = cρ * (η k) ^ (-2 : ℝ) * ((k : ℝ) + 1) ^ (-2 : ℝ))
    (hBf_ge : ∀ k, cBf * (η k) ^ (4 : ℝ) * ((k : ℝ) + 1) ^ (2 : ℝ) ≤ Bf k)
    (hBg_ge : ∀ k, cBg * max ((η k) ^ (-2 : ℝ)) ((η k) ^ (6 : ℝ) * ((k : ℝ) + 1) ^ (4 : ℝ)) ≤
      Bg k) (k : ℕ) :
    (η k) ^ 2 * sdbgdStepR Lf Lg Gf σfSq σgSq η β ρ Bf Bg k ≤
        (cη ^ 2 * powerRConst Lf Lg Gf σfSq σgSq cη cβ cρ cBf cBg) * ((k : ℝ) + 1)⁻¹ ∧
      η k * sdbgdStepCg Lg Gf σfSq σgSq η β ρ Bf Bg k ≤
        (cη * powerCgConst Lg Gf σfSq σgSq cη cβ cρ cBf cBg) * ((k : ℝ) + 1)⁻¹ := by
  have ht1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have ht_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hη_pos : 0 < η k := by rw [hη_eq k]; positivity
  obtain ⟨hCg_k, hR_k⟩ := step_err_bounds_of_power_scaling hLf hLg hGf hσf hσg ha0 ha3 hcη hcβ
    hcρ hcBf hcBg ht1 (hη_eq k) (hβ_eq k) (hβ_le k) (hρ_eq k) (hBf_ge k)
    (anytime_bg_ge_right hcBg hBg_ge k)
  set cCg := powerCgConst Lg Gf σfSq σgSq cη cβ cρ cBf cBg
  set cR := powerRConst Lf Lg Gf σfSq σgSq cη cβ cρ cBf cBg
  have hCg_k' : sdbgdStepCg Lg Gf σfSq σgSq η β ρ Bf Bg k ≤ cCg * ((k : ℝ) + 1) ^ (a - 1) := hCg_k
  have hR_k' :
      sdbgdStepR Lf Lg Gf σfSq σgSq η β ρ Bf Bg k ≤ cR * ((k : ℝ) + 1) ^ (2 * a - 1) := hR_k
  constructor
  · have hmul := mul_le_mul_of_nonneg_left hR_k' (sq_nonneg (η k))
    have hrew : (η k) ^ 2 * (cR * ((k : ℝ) + 1) ^ (2 * a - 1)) =
        (cη ^ 2 * cR) * ((k : ℝ) + 1)⁻¹ := by
      rw [hη_eq k, mul_pow, ← Real.rpow_natCast (((k : ℝ) + 1) ^ _), ← Real.rpow_mul ht_pos.le]
      push_cast
      have hpow : ((k : ℝ) + 1) ^ (-a * 2) * ((k : ℝ) + 1) ^ (2 * a - 1) = ((k : ℝ) + 1)⁻¹ := by
        rw [rpow_mul_rpow_add ht_pos, show -a * 2 + (2 * a - 1) = -1 by ring,
          real_rpow_eq_inv_of_neg_one ht_pos]
      calc
        cη ^ 2 * ((k : ℝ) + 1) ^ (-a * 2) * (cR * ((k : ℝ) + 1) ^ (2 * a - 1))
            = (cη ^ 2 * cR) * (((k : ℝ) + 1) ^ (-a * 2) * ((k : ℝ) + 1) ^ (2 * a - 1)) := by ring
        _ = (cη ^ 2 * cR) * ((k : ℝ) + 1)⁻¹ := by rw [hpow]
    linarith
  · have hmul := mul_le_mul_of_nonneg_left hCg_k' hη_pos.le
    have hrew : η k * (cCg * ((k : ℝ) + 1) ^ (a - 1)) = (cη * cCg) * ((k : ℝ) + 1)⁻¹ := by
      rw [hη_eq k]
      have hpow : ((k : ℝ) + 1) ^ (-a) * ((k : ℝ) + 1) ^ (a - 1) = ((k : ℝ) + 1)⁻¹ := by
        rw [rpow_mul_rpow_add ht_pos, show -a + (a - 1) = -1 by ring,
          real_rpow_eq_inv_of_neg_one ht_pos]
      calc
        cη * ((k : ℝ) + 1) ^ (-a) * (cCg * ((k : ℝ) + 1) ^ (a - 1))
            = (cη * cCg) * (((k : ℝ) + 1) ^ (-a) * ((k : ℝ) + 1) ^ (a - 1)) := by ring
        _ = (cη * cCg) * ((k : ℝ) + 1)⁻¹ := by rw [hpow]
    linarith

private lemma add_mul_log_le {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) {K : ℕ} (hK : 2 ≤ K) :
    A + B * ∑ k ∈ Finset.range K, ((k : ℝ) + 1)⁻¹ ≤
      (A / Real.log 2 + B * (1 + (Real.log 2)⁻¹)) * Real.log K := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogK_ge : Real.log 2 ≤ Real.log K := Real.log_le_log (by norm_num) (by exact_mod_cast hK)
  have hA_le : A ≤ (A / Real.log 2) * Real.log K := by
    have := mul_le_mul_of_nonneg_left hlogK_ge (div_nonneg hA hlog2.le)
    rwa [div_mul_cancel₀ _ hlog2.ne'] at this
  have hB_le := mul_le_mul_of_nonneg_left (sum_inv_succ_le_mul_log hK) hB
  linarith

section AnytimeBody

variable [MeasurableSpace H] [BorelSpace H] {P : Measure Ω} [IsProbabilityMeasure P]
  {μξ : Measure Ξ} {μζ : Measure Ζ} [IsProbabilityMeasure μξ] [IsProbabilityMeasure μζ]
  {f g : H → ℝ} {fStoc : Ξ → H → ℝ} {gStoc : Ζ → H → ℝ}
  {Lf Lg Gf σfSq σgSq : ℝ} {η β ρ : ℕ → ℝ} {Bf Bg : ℕ → ℕ}
  {ξ : ∀ k : ℕ, Fin (Bf k) → Ω → Ξ} {ζ : ∀ k : ℕ, Fin (Bg k) → Ω → Ζ}

/-- **Anytime Lower-Level Convergence Rate (Part 2 — Lower-Level Bound):**
for `a ∈ (0, 1/3)` under the anytime schedule, there exists an explicit constant `Cg ≥ 0`
(independent of `K`) such that for every `K ≥ 2` and every independent randomized stopping index
`N_K` distributed according to the step-weight law `P(N_K = k) ∝ η_k β_k`,
`𝔼[‖∇ g(x_{N_K})‖^2] ≤ Cg * K^(-2a) * log K`. -/
theorem anytime_rates_grad_g
    (hprob : IsBilevelProblem μξ μζ f g fStoc gStoc)
    (hsmooth : HasSmoothBoundedVariance μξ μζ f g fStoc gStoc Lf Lg Gf σfSq σgSq)
    (hf_meas : ∀ {S : Set H}, TopologicalSpace.IsSeparable S →
      StronglyMeasurable (fun p : ↥S × Ξ ↦ ∇ (fStoc p.2) p.1.1))
    (hg_meas : ∀ {S : Set H}, TopologicalSpace.IsSeparable S →
      StronglyMeasurable (fun p : ↥S × Ζ ↦ ∇ (gStoc p.2) p.1.1))
    (hξ_meas : ∀ k i, Measurable (ξ k i)) (hζ_meas : ∀ k j, Measurable (ζ k j))
    (hξ_law : ∀ k i, P.map (ξ k i) = μξ) (hζ_law : ∀ k j, P.map (ζ k j) = μζ)
    (hindep : iIndepFun (sdbgdSample ξ ζ) P) (x₀ : H)
    {a cη cβ cρ cBf cBg : ℝ} (ha0 : 0 < a) (ha3 : a < 1 / 3)
    (hcη : 0 < cη) (hcβ : 0 < cβ) (hcρ : 0 < cρ) (hcBf : 0 < cBf) (hcBg : 0 < cBg)
    (hη_eq : ∀ k, η k = cη * ((k : ℝ) + 1) ^ (-a)) (hη_le0 : cη ≤ 1 / (2 * (Lf + 2 * Lg)))
    (hβ_eq : ∀ k, β k = cβ * (η k) ^ (-3 : ℝ) * ((k : ℝ) + 1) ^ (-1 : ℝ))
    (hβ_le0 : cβ / cη ^ 3 ≤ 1)
    (hρ_eq : ∀ k, ρ k = cρ * (η k) ^ (-2 : ℝ) * ((k : ℝ) + 1) ^ (-2 : ℝ))
    (hBf1 : ∀ k, 1 ≤ Bf k) (hBg1 : ∀ k, 1 ≤ Bg k)
    (hBf_ge : ∀ k, cBf * (η k) ^ (4 : ℝ) * ((k : ℝ) + 1) ^ (2 : ℝ) ≤ Bf k)
    (hBg_ge : ∀ k, cBg * max ((η k) ^ (-2 : ℝ)) ((η k) ^ (6 : ℝ) * ((k : ℝ) + 1) ^ (4 : ℝ)) ≤
      Bg k) :
    ∃ Cg : ℝ, 0 ≤ Cg ∧
      ∀ (K : ℕ), 2 ≤ K → ∀ (N_K : Ω → Fin K), Measurable N_K →
        (∀ k : Fin K, P {ω | N_K ω = k} =
          ENNReal.ofReal ((η k * β k) / ∑ j ∈ Finset.range K, η j * β j)) →
        Indep (MeasurableSpace.comap N_K inferInstance)
          (sdbgdFiltration ξ ζ hξ_meas hζ_meas K) P →
        ∫ ω, ‖∇ g (sdbgdIterates fStoc gStoc η β ρ Bf Bg ξ ζ x₀ (N_K ω) ω)‖ ^ 2 ∂P ≤
          Cg * ((K : ℝ) ^ (-2 * a) * Real.log K) := by
  have hLf := hsmooth.lf_pos; have hLg := hsmooth.lg_pos; have hGf := hsmooth.gf_pos
  have hσf := hsmooth.σfSq_nonneg; have hσg := hsmooth.σgSq_nonneg
  have hΔf_nn : 0 ≤ deltaF f x₀ := deltaF_nonneg hprob.bddBelow_range_f x₀
  have hΔg_nn : 0 ≤ deltaG g x₀ := deltaG_nonneg hprob.bddBelow_range_g x₀
  obtain ⟨hη_pos, hβ_pos, hρ_pos, hη_le, hβ_le, hη_anti, hβ_anti, hηβ_simp, _⟩ :=
    anytime_schedule_properties ha0 ha3 hcη hcβ hcρ hη_eq hη_le0 hβ_eq hβ_le0 hρ_eq
  obtain ⟨_, _, hcCg_nn, hcR_nn⟩ :=
    powerConsts_nonneg hLf hLg hGf hσf hσg hcη hcβ hcρ hcBf hcBg
  set cCg := powerCgConst Lg Gf σfSq σgSq cη cβ cρ cBf cBg
  set cR := powerRConst Lf Lg Gf σfSq σgSq cη cβ cρ cBf cBg
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let A : ℝ := 8 * η 0 * Lg * deltaF f x₀ + (16 * η 0 * β 0 * Lg + 4) * deltaG g x₀
  let B : ℝ := 2 * (cη ^ 2 * Lg * cR + cη * cCg)
  let Cg : ℝ := (A / Real.log 2 + B * (1 + (Real.log 2)⁻¹)) / (cβ / cη ^ 2)
  have hA_nn : 0 ≤ A := by have := hη_pos 0; have := hβ_pos 0; positivity
  have hB_nn : 0 ≤ B := by positivity
  refine ⟨Cg, by positivity, ?_⟩
  intro K hK N_K hNK hNK_law hNK_indep
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.2 (by omega)
  have hlogK_pos : 0 < Real.log K :=
    hlog2.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hK))
  have hmain := expected_norm_sq_grad_g_stopping_le hprob hsmooth hf_meas hg_meas
    hη_pos hβ_pos hρ_pos hBf1 hBg1 hξ_meas hζ_meas hξ_law hζ_law hindep x₀ (by omega : 1 ≤ K)
    (fun k _ ↦ hη_le k) (fun k _ ↦ hβ_le k) (fun k _ ↦ hη_anti k) (fun k _ ↦ hβ_anti k)
    hNK hNK_law hNK_indep
  have hsum_err :
      2 * ∑ k ∈ Finset.range K,
          ((η k) ^ 2 * Lg * sdbgdStepR Lf Lg Gf σfSq σgSq η β ρ Bf Bg k +
            η k * sdbgdStepCg Lg Gf σfSq σgSq η β ρ Bf Bg k) ≤
        B * ∑ k ∈ Finset.range K, ((k : ℝ) + 1)⁻¹ := by
    have h1 : ∑ k ∈ Finset.range K,
          ((η k) ^ 2 * Lg * sdbgdStepR Lf Lg Gf σfSq σgSq η β ρ Bf Bg k +
            η k * sdbgdStepCg Lg Gf σfSq σgSq η β ρ Bf Bg k) ≤
        ∑ k ∈ Finset.range K, (cη ^ 2 * Lg * cR + cη * cCg) * ((k : ℝ) + 1)⁻¹ := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      obtain ⟨hR, hCg⟩ := anytime_eta_sq_R_le hLf hLg hGf hσf hσg ha0 ha3 hcη hcβ hcρ hcBf hcBg
        hη_eq hβ_eq hβ_le hρ_eq hBf_ge hBg_ge k
      have hLgR := mul_le_mul_of_nonneg_left hR hLg.le
      have hl : (η k) ^ 2 * Lg * sdbgdStepR Lf Lg Gf σfSq σgSq η β ρ Bf Bg k =
          Lg * ((η k) ^ 2 * sdbgdStepR Lf Lg Gf σfSq σgSq η β ρ Bf Bg k) := by ring
      have hr : Lg * (cη ^ 2 * cR * ((k : ℝ) + 1)⁻¹) + cη * cCg * ((k : ℝ) + 1)⁻¹ =
          (cη ^ 2 * Lg * cR + cη * cCg) * ((k : ℝ) + 1)⁻¹ := by ring
      linarith
    rw [← Finset.mul_sum] at h1
    dsimp only [B]; linarith
  have hnum_le :
      A + 2 * ∑ k ∈ Finset.range K,
          ((η k) ^ 2 * Lg * sdbgdStepR Lf Lg Gf σfSq σgSq η β ρ Bf Bg k +
            η k * sdbgdStepCg Lg Gf σfSq σgSq η β ρ Bf Bg k) ≤
        (A / Real.log 2 + B * (1 + (Real.log 2)⁻¹)) * Real.log K :=
    (add_le_add_right hsum_err A).trans (add_mul_log_le hA_nn hB_nn hK)
  have hrhs_eq :
      (8 * η 0 * Lg / ∑ k ∈ Finset.range K, η k * β k) * deltaF f x₀ +
          ((16 * η 0 * β 0 * Lg + 4) / ∑ k ∈ Finset.range K, η k * β k) * deltaG g x₀ +
          (2 * ∑ k ∈ Finset.range K,
            ((η k) ^ 2 * Lg * sdbgdStepR Lf Lg Gf σfSq σgSq η β ρ Bf Bg k +
              η k * sdbgdStepCg Lg Gf σfSq σgSq η β ρ Bf Bg k)) /
            ∑ k ∈ Finset.range K, η k * β k =
        (A + 2 * ∑ k ∈ Finset.range K,
            ((η k) ^ 2 * Lg * sdbgdStepR Lf Lg Gf σfSq σgSq η β ρ Bf Bg k +
              η k * sdbgdStepCg Lg Gf σfSq σgSq η β ρ Bf Bg k)) /
          ∑ k ∈ Finset.range K, η k * β k := by dsimp only [A]; ring
  rw [hrhs_eq] at hmain
  have hdiv := div_le_div₀ (by positivity) hnum_le
    (by positivity : 0 < (cβ / cη ^ 2) * (K : ℝ) ^ (2 * a))
    (anytime_weight_sum_ge ha0 ha3 hcη hcβ hηβ_simp K)
  have hrew : ((A / Real.log 2 + B * (1 + (Real.log 2)⁻¹)) * Real.log K) /
        ((cβ / cη ^ 2) * (K : ℝ) ^ (2 * a)) =
      Cg * ((K : ℝ) ^ (-2 * a) * Real.log K) := by
    rw [show (K : ℝ) ^ (-2 * a) = ((K : ℝ) ^ (2 * a))⁻¹ by
      rw [← Real.rpow_neg hK_pos.le]; congr 1; ring]
    dsimp only [Cg]; field_simp [hcβ.ne', hcη.ne', (Real.rpow_pos_of_pos hK_pos _).ne']
  linarith

/-- **Anytime Upper-Level Convergence Rate (Part 2 — `0 < a < 1/4`):**
for `0 < a < 1/4` under the anytime schedule, there exists an explicit constant `Cd ≥ 0`
(independent of `K`) such that for every `K ≥ 1` and every independent randomized stopping index
`N_K` distributed according to the step-weight law `P(N_K = k) ∝ η_k β_k`,
`𝔼[‖d_{N_K}‖^2] ≤ Cd * K^(-2a)`. -/
theorem anytime_rates_dir_of_lt_quarter
    (hprob : IsBilevelProblem μξ μζ f g fStoc gStoc)
    (hsmooth : HasSmoothBoundedVariance μξ μζ f g fStoc gStoc Lf Lg Gf σfSq σgSq)
    (hf_meas : ∀ {S : Set H}, TopologicalSpace.IsSeparable S →
      StronglyMeasurable (fun p : ↥S × Ξ ↦ ∇ (fStoc p.2) p.1.1))
    (hg_meas : ∀ {S : Set H}, TopologicalSpace.IsSeparable S →
      StronglyMeasurable (fun p : ↥S × Ζ ↦ ∇ (gStoc p.2) p.1.1))
    (hξ_meas : ∀ k i, Measurable (ξ k i)) (hζ_meas : ∀ k j, Measurable (ζ k j))
    (hξ_law : ∀ k i, P.map (ξ k i) = μξ) (hζ_law : ∀ k j, P.map (ζ k j) = μζ)
    (hindep : iIndepFun (sdbgdSample ξ ζ) P) (x₀ : H)
    {a cη cβ cρ cBf cBg : ℝ} (ha0 : 0 < a) (ha4 : a < 1 / 4)
    (hcη : 0 < cη) (hcβ : 0 < cβ) (hcρ : 0 < cρ) (hcBf : 0 < cBf) (hcBg : 0 < cBg)
    (hη_eq : ∀ k, η k = cη * ((k : ℝ) + 1) ^ (-a)) (hη_le0 : cη ≤ 1 / (2 * (Lf + 2 * Lg)))
    (hβ_eq : ∀ k, β k = cβ * (η k) ^ (-3 : ℝ) * ((k : ℝ) + 1) ^ (-1 : ℝ))
    (hβ_le0 : cβ / cη ^ 3 ≤ 1)
    (hρ_eq : ∀ k, ρ k = cρ * (η k) ^ (-2 : ℝ) * ((k : ℝ) + 1) ^ (-2 : ℝ))
    (hBf1 : ∀ k, 1 ≤ Bf k) (hBg1 : ∀ k, 1 ≤ Bg k)
    (hBf_ge : ∀ k, cBf * (η k) ^ (4 : ℝ) * ((k : ℝ) + 1) ^ (2 : ℝ) ≤ Bf k)
    (hBg_ge : ∀ k, cBg * max ((η k) ^ (-2 : ℝ)) ((η k) ^ (6 : ℝ) * ((k : ℝ) + 1) ^ (4 : ℝ)) ≤
      Bg k) :
    ∃ Cd : ℝ, 0 ≤ Cd ∧
      ∀ (K : ℕ), 1 ≤ K → ∀ (N_K : Ω → Fin K), Measurable N_K →
        (∀ k : Fin K, P {ω | N_K ω = k} =
          ENNReal.ofReal ((η k * β k) / ∑ j ∈ Finset.range K, η j * β j)) →
        Indep (MeasurableSpace.comap N_K inferInstance)
          (sdbgdFiltration ξ ζ hξ_meas hζ_meas K) P →
        ∫ ω, ‖sdbgdAnalysisDir f g β ρ
            (sdbgdIterates fStoc gStoc η β ρ Bf Bg ξ ζ x₀) (N_K ω) ω‖ ^ 2 ∂P ≤
          Cd * (K : ℝ) ^ (-2 * a) := by
  have ha3 : a < 1 / 3 := by linarith
  have hLf := hsmooth.lf_pos; have hLg := hsmooth.lg_pos; have hGf := hsmooth.gf_pos
  have hσf := hsmooth.σfSq_nonneg; have hσg := hsmooth.σgSq_nonneg
  have hΔf_nn : 0 ≤ deltaF f x₀ := deltaF_nonneg hprob.bddBelow_range_f x₀
  have hΔg_nn : 0 ≤ deltaG g x₀ := deltaG_nonneg hprob.bddBelow_range_g x₀
  obtain ⟨hη_pos, hβ_pos, hρ_pos, hη_le, hβ_le, _, hβ_anti, hηβ_simp, hratio_simp⟩ :=
    anytime_schedule_properties ha0 ha3 hcη hcβ hcρ hη_eq hη_le0 hβ_eq hβ_le0 hρ_eq
  obtain ⟨_, _, _, hcR_nn⟩ :=
    powerConsts_nonneg hLf hLg hGf hσf hσg hcη hcβ hcρ hcBf hcBg
  set cR := powerRConst Lf Lg Gf σfSq σgSq cη cβ cρ cBf cBg
  let A : ℝ := 4 * β 0 * deltaF f x₀ + (8 * (β 0) ^ 2 * Lg + β 0 / η 0) / Lg * deltaG g x₀
  let S : ℝ := 1 + (1 - 4 * a)⁻¹
  let Cd : ℝ := (A + (cβ / cη ^ 2) * cR * S) / (cβ / cη ^ 2)
  have h14a : 0 < 1 - 4 * a := by linarith
  have hA_nn : 0 ≤ A := by have := hη_pos 0; have := hβ_pos 0; positivity
  refine ⟨Cd, by positivity, ?_⟩
  intro K hK N_K hNK hNK_law hNK_indep
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.2 (by omega)
  have hratio_anti : ∀ k, β (k + 1) / η (k + 1) ≤ β k / η k := fun k ↦ by
    rw [hratio_simp (k + 1), hratio_simp k]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    push_cast; exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
  have hmain := expected_norm_sq_dir_stopping_le_of_ratio_antitone hprob hsmooth hf_meas
    hg_meas hη_pos hβ_pos hρ_pos hBf1 hBg1 hξ_meas hζ_meas hξ_law hζ_law hindep x₀ hK
    (fun k _ ↦ hη_le k) (fun k _ ↦ hβ_le k) (fun k _ ↦ hβ_anti k) (fun k _ ↦ hratio_anti k)
    hNK hNK_law hNK_indep
  have hterm_le : ∀ k : ℕ,
      η k * β k * sdbgdStepR Lf Lg Gf σfSq σgSq η β ρ Bf Bg k ≤
        (cβ / cη ^ 2 * cR) * ((k : ℝ) + 1) ^ (4 * a - 2) := fun k ↦ by
    have ht1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have ht_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    obtain ⟨_, hR_k⟩ := step_err_bounds_of_power_scaling hLf hLg hGf hσf hσg ha0 ha3 hcη hcβ
      hcρ hcBf hcBg ht1 (hη_eq k) (hβ_eq k) (hβ_le k) (hρ_eq k) (hBf_ge k)
      (anytime_bg_ge_right hcBg hBg_ge k)
    have hR_k' : sdbgdStepR Lf Lg Gf σfSq σgSq η β ρ Bf Bg k ≤ cR * ((k : ℝ) + 1) ^ (2 * a - 1) :=
      hR_k
    have hmul := mul_le_mul_of_nonneg_left hR_k' (mul_nonneg (hη_pos k).le (hβ_pos k).le)
    have hrew : η k * β k * (cR * ((k : ℝ) + 1) ^ (2 * a - 1)) =
        (cβ / cη ^ 2 * cR) * ((k : ℝ) + 1) ^ (4 * a - 2) := by
      rw [hηβ_simp k]
      have hpow : ((k : ℝ) + 1) ^ (2 * a - 1) * ((k : ℝ) + 1) ^ (2 * a - 1) =
          ((k : ℝ) + 1) ^ (4 * a - 2) := by rw [rpow_mul_rpow_add ht_pos]; congr 1; ring
      calc
        cβ / cη ^ 2 * ((k : ℝ) + 1) ^ (2 * a - 1) * (cR * ((k : ℝ) + 1) ^ (2 * a - 1))
            = (cβ / cη ^ 2 * cR) *
                (((k : ℝ) + 1) ^ (2 * a - 1) * ((k : ℝ) + 1) ^ (2 * a - 1)) := by ring
        _ = (cβ / cη ^ 2 * cR) * ((k : ℝ) + 1) ^ (4 * a - 2) := by rw [hpow]
    linarith
  have hsum_err :
      ∑ k ∈ Finset.range K, η k * β k * sdbgdStepR Lf Lg Gf σfSq σgSq η β ρ Bf Bg k ≤
        (cβ / cη ^ 2) * cR * S := by
    have h1 := Finset.sum_le_sum (s := Finset.range K) fun k _ ↦ hterm_le k
    rw [← Finset.mul_sum] at h1
    have hser := sum_rpow_le_of_lt_neg_one (p := 4 * a - 2) (by linarith) K
    rw [show 1 + (-1 - (4 * a - 2))⁻¹ = S by dsimp only [S]; congr 2; ring] at hser
    linarith [mul_le_mul_of_nonneg_left hser (by positivity : 0 ≤ cβ / cη ^ 2 * cR)]
  have hrhs_eq :
      (4 * β 0 / ∑ k ∈ Finset.range K, η k * β k) * deltaF f x₀ +
          ((8 * (β 0) ^ 2 * Lg + β 0 / η 0) / (Lg * ∑ k ∈ Finset.range K, η k * β k)) *
            deltaG g x₀ +
          (∑ k ∈ Finset.range K, η k * β k * sdbgdStepR Lf Lg Gf σfSq σgSq η β ρ Bf Bg k) /
            ∑ k ∈ Finset.range K, η k * β k =
        (A + ∑ k ∈ Finset.range K, η k * β k * sdbgdStepR Lf Lg Gf σfSq σgSq η β ρ Bf Bg k) /
          ∑ k ∈ Finset.range K, η k * β k := by dsimp only [A]; ring
  rw [hrhs_eq] at hmain
  have hdiv := div_le_div₀ (by positivity)
    (show A + ∑ k ∈ Finset.range K, η k * β k * sdbgdStepR Lf Lg Gf σfSq σgSq η β ρ Bf Bg k ≤
      A + (cβ / cη ^ 2) * cR * S by linarith)
    (by positivity : 0 < (cβ / cη ^ 2) * (K : ℝ) ^ (2 * a))
    (anytime_weight_sum_ge ha0 ha3 hcη hcβ hηβ_simp K)
  have hrew : (A + (cβ / cη ^ 2) * cR * S) / ((cβ / cη ^ 2) * (K : ℝ) ^ (2 * a)) =
      Cd * (K : ℝ) ^ (-2 * a) := by
    rw [show (K : ℝ) ^ (-2 * a) = ((K : ℝ) ^ (2 * a))⁻¹ by
      rw [← Real.rpow_neg hK_pos.le]; congr 1; ring]
    dsimp only [Cd]; field_simp [hcβ.ne', hcη.ne', (Real.rpow_pos_of_pos hK_pos _).ne']
  linarith

/-- **Anytime Upper-Level Convergence Rate (Part 2 — `1/4 ≤ a < 1/3`):**
for `1/4 ≤ a < 1/3` under the anytime schedule, there exists an explicit constant `Cd ≥ 0`
(independent of `K`) such that for every `K ≥ 2` and every independent randomized stopping index
`N_K` distributed according to the step-weight law `P(N_K = k) ∝ η_k β_k`,
`𝔼[‖d_{N_K}‖^2] ≤ Cd * K^(2a - 1) * log K`. -/
theorem anytime_rates_dir_of_quarter_le
    (hprob : IsBilevelProblem μξ μζ f g fStoc gStoc)
    (hsmooth : HasSmoothBoundedVariance μξ μζ f g fStoc gStoc Lf Lg Gf σfSq σgSq)
    (hf_meas : ∀ {S : Set H}, TopologicalSpace.IsSeparable S →
      StronglyMeasurable (fun p : ↥S × Ξ ↦ ∇ (fStoc p.2) p.1.1))
    (hg_meas : ∀ {S : Set H}, TopologicalSpace.IsSeparable S →
      StronglyMeasurable (fun p : ↥S × Ζ ↦ ∇ (gStoc p.2) p.1.1))
    (hξ_meas : ∀ k i, Measurable (ξ k i)) (hζ_meas : ∀ k j, Measurable (ζ k j))
    (hξ_law : ∀ k i, P.map (ξ k i) = μξ) (hζ_law : ∀ k j, P.map (ζ k j) = μζ)
    (hindep : iIndepFun (sdbgdSample ξ ζ) P) (x₀ : H)
    {a cη cβ cρ cBf cBg : ℝ} (ha4 : 1 / 4 ≤ a) (ha3 : a < 1 / 3)
    (hcη : 0 < cη) (hcβ : 0 < cβ) (hcρ : 0 < cρ) (hcBf : 0 < cBf) (hcBg : 0 < cBg)
    (hη_eq : ∀ k, η k = cη * ((k : ℝ) + 1) ^ (-a)) (hη_le0 : cη ≤ 1 / (2 * (Lf + 2 * Lg)))
    (hβ_eq : ∀ k, β k = cβ * (η k) ^ (-3 : ℝ) * ((k : ℝ) + 1) ^ (-1 : ℝ))
    (hβ_le0 : cβ / cη ^ 3 ≤ 1)
    (hρ_eq : ∀ k, ρ k = cρ * (η k) ^ (-2 : ℝ) * ((k : ℝ) + 1) ^ (-2 : ℝ))
    (hBf1 : ∀ k, 1 ≤ Bf k) (hBg1 : ∀ k, 1 ≤ Bg k)
    (hBf_ge : ∀ k, cBf * (η k) ^ (4 : ℝ) * ((k : ℝ) + 1) ^ (2 : ℝ) ≤ Bf k)
    (hBg_ge : ∀ k, cBg * max ((η k) ^ (-2 : ℝ)) ((η k) ^ (6 : ℝ) * ((k : ℝ) + 1) ^ (4 : ℝ)) ≤
      Bg k) :
    ∃ Cd : ℝ, 0 ≤ Cd ∧
      ∀ (K : ℕ), 2 ≤ K → ∀ (N_K : Ω → Fin K), Measurable N_K →
        (∀ k : Fin K, P {ω | N_K ω = k} =
          ENNReal.ofReal ((η k * β k) / ∑ j ∈ Finset.range K, η j * β j)) →
        Indep (MeasurableSpace.comap N_K inferInstance)
          (sdbgdFiltration ξ ζ hξ_meas hζ_meas K) P →
        ∫ ω, ‖sdbgdAnalysisDir f g β ρ
            (sdbgdIterates fStoc gStoc η β ρ Bf Bg ξ ζ x₀) (N_K ω) ω‖ ^ 2 ∂P ≤
          Cd * ((K : ℝ) ^ (2 * a - 1) * Real.log K) := by
  have ha0 : 0 < a := by linarith
  have hLf := hsmooth.lf_pos; have hLg := hsmooth.lg_pos; have hGf := hsmooth.gf_pos
  have hσf := hsmooth.σfSq_nonneg; have hσg := hsmooth.σgSq_nonneg
  have hΔf_nn : 0 ≤ deltaF f x₀ := deltaF_nonneg hprob.bddBelow_range_f x₀
  have hΔg_nn : 0 ≤ deltaG g x₀ := deltaG_nonneg hprob.bddBelow_range_g x₀
  obtain ⟨hη_pos, hβ_pos, hρ_pos, hη_le, hβ_le, hη_anti, hβ_anti, hηβ_simp, hratio_simp⟩ :=
    anytime_schedule_properties ha0 ha3 hcη hcβ hcρ hη_eq hη_le0 hβ_eq hβ_le0 hρ_eq
  obtain ⟨_, _, _, hcR_nn⟩ :=
    powerConsts_nonneg hLf hLg hGf hσf hσg hcη hcβ hcρ hcBf hcBg
  set cR := powerRConst Lf Lg Gf σfSq σgSq cη cβ cρ cBf cBg
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let A : ℝ := 4 * η 0 * deltaF f x₀ + (8 * Lg * β 0 * η 0 + 1) / Lg * deltaG g x₀
  let B : ℝ := cη ^ 2 * cR
  let Cd : ℝ := (A / Real.log 2 + B * (1 + (Real.log 2)⁻¹)) / cη ^ 2
  have hA_nn : 0 ≤ A := by have := hη_pos 0; have := hβ_pos 0; positivity
  have hB_nn : 0 ≤ B := by positivity
  refine ⟨Cd, by positivity, ?_⟩
  intro K hK N_K hNK hNK_law hNK_indep
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.2 (by omega)
  have hlogK_pos : 0 < Real.log K :=
    hlog2.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hK))
  have hratio_mono : ∀ k, β k / η k ≤ β (k + 1) / η (k + 1) := fun k ↦ by
    rw [hratio_simp k, hratio_simp (k + 1)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    push_cast; exact Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
  have hmain := expected_norm_sq_dir_stopping_le_of_ratio_monotone hprob hsmooth hf_meas
    hg_meas hη_pos hβ_pos hρ_pos hBf1 hBg1 hξ_meas hζ_meas hξ_law hζ_law hindep x₀
    (by omega : 1 ≤ K) (fun k _ ↦ hη_le k) (fun k _ ↦ hβ_le k) (fun k _ ↦ hη_anti k)
    (fun k _ ↦ hβ_anti k) (fun k _ ↦ hratio_mono k) hNK hNK_law hNK_indep
  have hsum_err :
      ∑ k ∈ Finset.range K, (η k) ^ 2 * sdbgdStepR Lf Lg Gf σfSq σgSq η β ρ Bf Bg k ≤
        B * ∑ k ∈ Finset.range K, ((k : ℝ) + 1)⁻¹ := by
    have h1 := Finset.sum_le_sum fun k (_ : k ∈ Finset.range K) ↦
      (anytime_eta_sq_R_le hLf hLg hGf hσf hσg ha0 ha3 hcη hcβ hcρ hcBf hcBg
        hη_eq hβ_eq hβ_le hρ_eq hBf_ge hBg_ge k).1
    rwa [← Finset.mul_sum] at h1
  have hnum_le :
      A + ∑ k ∈ Finset.range K, (η k) ^ 2 * sdbgdStepR Lf Lg Gf σfSq σgSq η β ρ Bf Bg k ≤
        (A / Real.log 2 + B * (1 + (Real.log 2)⁻¹)) * Real.log K :=
    (add_le_add_right hsum_err A).trans (add_mul_log_le hA_nn hB_nn hK)
  have hratio_K : β (K - 1) / η (K - 1) = (cβ / cη ^ 4) * (K : ℝ) ^ (4 * a - 1) := by
    rw [hratio_simp (K - 1), show ((K - 1 : ℕ) : ℝ) + 1 = (K : ℝ) by
      exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ K)]
  have hrhs_eq :
      (β (K - 1) / η (K - 1)) *
          ((4 * η 0 / ∑ k ∈ Finset.range K, η k * β k) * deltaF f x₀ +
            ((8 * Lg * β 0 * η 0 + 1) / (Lg * ∑ k ∈ Finset.range K, η k * β k)) *
              deltaG g x₀ +
            (∑ k ∈ Finset.range K, (η k) ^ 2 * sdbgdStepR Lf Lg Gf σfSq σgSq η β ρ Bf Bg k) /
              ∑ k ∈ Finset.range K, η k * β k) =
        (β (K - 1) / η (K - 1)) *
          ((A + ∑ k ∈ Finset.range K, (η k) ^ 2 * sdbgdStepR Lf Lg Gf σfSq σgSq η β ρ Bf Bg k) /
            ∑ k ∈ Finset.range K, η k * β k) := by dsimp only [A]; ring
  rw [hrhs_eq] at hmain
  have hdiv := div_le_div₀ (by positivity) hnum_le
    (by positivity : 0 < (cβ / cη ^ 2) * (K : ℝ) ^ (2 * a))
    (anytime_weight_sum_ge ha0 ha3 hcη hcβ hηβ_simp K)
  have hmul := mul_le_mul_of_nonneg_left hdiv (div_nonneg (hβ_pos (K - 1)).le (hη_pos (K - 1)).le)
  have hrew :
      (β (K - 1) / η (K - 1)) *
          (((A / Real.log 2 + B * (1 + (Real.log 2)⁻¹)) * Real.log K) /
            ((cβ / cη ^ 2) * (K : ℝ) ^ (2 * a))) =
        Cd * ((K : ℝ) ^ (2 * a - 1) * Real.log K) := by
    rw [hratio_K]
    have hpow : (K : ℝ) ^ (4 * a - 1) / (K : ℝ) ^ (2 * a) = (K : ℝ) ^ (2 * a - 1) := by
      rw [rpow_div_rpow_sub hK_pos]; congr 1; ring
    dsimp only [Cd]
    calc
      cβ / cη ^ 4 * (K : ℝ) ^ (4 * a - 1) *
            ((A / Real.log 2 + B * (1 + (Real.log 2)⁻¹)) * Real.log K /
              (cβ / cη ^ 2 * (K : ℝ) ^ (2 * a)))
          = ((A / Real.log 2 + B * (1 + (Real.log 2)⁻¹)) / cη ^ 2) *
              (((K : ℝ) ^ (4 * a - 1) / (K : ℝ) ^ (2 * a)) * Real.log K) := by
            field_simp [hcβ.ne', hcη.ne', (Real.rpow_pos_of_pos hK_pos _).ne']
      _ = ((A / Real.log 2 + B * (1 + (Real.log 2)⁻¹)) / cη ^ 2) *
            ((K : ℝ) ^ (2 * a - 1) * Real.log K) := by rw [hpow]
  linarith

section AnytimeBigO

variable
  (hprob : IsBilevelProblem μξ μζ f g fStoc gStoc)
  (hsmooth : HasSmoothBoundedVariance μξ μζ f g fStoc gStoc Lf Lg Gf σfSq σgSq)
  (hf_meas : ∀ {S : Set H}, TopologicalSpace.IsSeparable S →
    StronglyMeasurable (fun p : ↥S × Ξ ↦ ∇ (fStoc p.2) p.1.1))
  (hg_meas : ∀ {S : Set H}, TopologicalSpace.IsSeparable S →
    StronglyMeasurable (fun p : ↥S × Ζ ↦ ∇ (gStoc p.2) p.1.1))
  (hξ_meas : ∀ k i, Measurable (ξ k i)) (hζ_meas : ∀ k j, Measurable (ζ k j))
  (hξ_law : ∀ k i, P.map (ξ k i) = μξ) (hζ_law : ∀ k j, P.map (ζ k j) = μζ)
  (hindep : iIndepFun (sdbgdSample ξ ζ) P) (x₀ : H)
  {a cη cβ cρ cBf cBg : ℝ} (hcη : 0 < cη) (hcβ : 0 < cβ) (hcρ : 0 < cρ)
  (hcBf : 0 < cBf) (hcBg : 0 < cBg)
  (hη_eq : ∀ k, η k = cη * ((k : ℝ) + 1) ^ (-a)) (hη_le0 : cη ≤ 1 / (2 * (Lf + 2 * Lg)))
  (hβ_eq : ∀ k, β k = cβ * (η k) ^ (-3 : ℝ) * ((k : ℝ) + 1) ^ (-1 : ℝ))
  (hβ_le0 : cβ / cη ^ 3 ≤ 1)
  (hρ_eq : ∀ k, ρ k = cρ * (η k) ^ (-2 : ℝ) * ((k : ℝ) + 1) ^ (-2 : ℝ))
  (hBf1 : ∀ k, 1 ≤ Bf k) (hBg1 : ∀ k, 1 ≤ Bg k)
  (hBf_ge : ∀ k, cBf * (η k) ^ (4 : ℝ) * ((k : ℝ) + 1) ^ (2 : ℝ) ≤ Bf k)
  (hBg_ge : ∀ k, cBg * max ((η k) ^ (-2 : ℝ)) ((η k) ^ (6 : ℝ) * ((k : ℝ) + 1) ^ (4 : ℝ)) ≤ Bg k)
  (N : ℕ → Ω → ℕ) (hN : ∀ K, 1 ≤ K → Measurable (N K))
  (hN_lt : ∀ K, 1 ≤ K → ∀ ω, N K ω < K)
  (hN_law : ∀ K, 1 ≤ K → ∀ k : Fin K, P {ω | N K ω = k.1} =
    ENNReal.ofReal ((η k * β k) / ∑ j ∈ Finset.range K, η j * β j))
  (hN_indep : ∀ K, 1 ≤ K → Indep (MeasurableSpace.comap (N K) inferInstance)
    (sdbgdFiltration ξ ζ hξ_meas hζ_meas K) P)

include hprob hsmooth hf_meas hg_meas hξ_meas hζ_meas hξ_law hζ_law hindep
  hcη hcβ hcρ hcBf hcBg hη_eq hη_le0 hβ_eq hβ_le0 hρ_eq hBf1 hBg1 hBf_ge hBg_ge hN hN_lt hN_law
  hN_indep

/-- **Anytime Lower-Level Rate (Part 2 — `Asymptotics.IsBigO`):**
under the anytime schedule with `a ∈ (0, 1/3)`,
`𝔼[‖∇ g(x_{N_K})‖^2] = O(K^(-2a) * log K)`. -/
theorem anytime_isBigO_grad_g (ha0 : 0 < a) (ha3 : a < 1 / 3) :
    (fun K : ℕ ↦
        ∫ ω, ‖∇ g (sdbgdIterates fStoc gStoc η β ρ Bf Bg ξ ζ x₀ (N K ω) ω)‖ ^ 2 ∂P) =O[atTop]
      fun K : ℕ ↦ (K : ℝ) ^ (-2 * a) * Real.log K := by
  obtain ⟨Cg, _, hbd⟩ := anytime_rates_grad_g hprob hsmooth hf_meas hg_meas
    hξ_meas hζ_meas hξ_law hζ_law hindep x₀ ha0 ha3 hcη hcβ hcρ hcBf hcBg hη_eq hη_le0 hβ_eq
    hβ_le0 hρ_eq hBf1 hBg1 hBf_ge hBg_ge
  refine IsBigO.of_bound Cg ?_
  filter_upwards [eventually_ge_atTop 2] with K hK
  have hK1 : 1 ≤ K := by omega
  let N_K : Ω → Fin K := fun ω ↦ ⟨N K ω, hN_lt K hK1 ω⟩
  have hlaw : ∀ k : Fin K, P {ω | N_K ω = k} =
      ENNReal.ofReal ((η k * β k) / ∑ j ∈ Finset.range K, η j * β j) := fun k ↦ by
    have hset : {ω | N_K ω = k} = {ω | N K ω = k.1} := by ext ω; simp [N_K, Fin.ext_iff]
    rw [hset]
    exact hN_law K hK1 k
  have hlog_nn : 0 ≤ Real.log K := Real.log_nonneg (by exact_mod_cast hK1)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _),
    Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg K) _) hlog_nn)]
  exact hbd K hK N_K (measurable_finMk (hN K hK1) (hN_lt K hK1)) hlaw
    (indep_finMk (hN_lt K hK1) (hN_indep K hK1))

/-- **Anytime Upper-Level Rate (Part 2, `0 < a < 1/4` — `IsBigO`):**
under the anytime schedule with `0 < a < 1/4`,
`𝔼[‖d_{N_K}‖^2] = O(K^(-2a))`. -/
theorem anytime_isBigO_dir_of_lt_quarter (ha0 : 0 < a) (ha4 : a < 1 / 4) :
    (fun K : ℕ ↦
        ∫ ω, ‖sdbgdAnalysisDir f g β ρ
          (sdbgdIterates fStoc gStoc η β ρ Bf Bg ξ ζ x₀) (N K ω) ω‖ ^ 2 ∂P) =O[atTop]
      fun K : ℕ ↦ (K : ℝ) ^ (-2 * a) := by
  obtain ⟨Cd, _, hbd⟩ := anytime_rates_dir_of_lt_quarter hprob hsmooth hf_meas
    hg_meas hξ_meas hζ_meas hξ_law hζ_law hindep x₀ ha0 ha4 hcη hcβ hcρ hcBf hcBg hη_eq hη_le0
    hβ_eq hβ_le0 hρ_eq hBf1 hBg1 hBf_ge hBg_ge
  refine IsBigO.of_bound Cd ?_
  filter_upwards [eventually_ge_atTop 1] with K hK
  let N_K : Ω → Fin K := fun ω ↦ ⟨N K ω, hN_lt K hK ω⟩
  have hlaw : ∀ k : Fin K, P {ω | N_K ω = k} =
      ENNReal.ofReal ((η k * β k) / ∑ j ∈ Finset.range K, η j * β j) := fun k ↦ by
    have hset : {ω | N_K ω = k} = {ω | N K ω = k.1} := by ext ω; simp [N_K, Fin.ext_iff]
    rw [hset]
    exact hN_law K hK k
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg K) _)]
  exact hbd K hK N_K (measurable_finMk (hN K hK) (hN_lt K hK)) hlaw
    (indep_finMk (hN_lt K hK) (hN_indep K hK))

/-- **Anytime Upper-Level Rate (Part 2, `1/4 ≤ a < 1/3` — `IsBigO`):**
under the anytime schedule with `1/4 ≤ a < 1/3`,
`𝔼[‖d_{N_K}‖^2] = O(K^(2a - 1) * log K)`. -/
theorem anytime_isBigO_dir_of_quarter_le (ha4 : 1 / 4 ≤ a) (ha3 : a < 1 / 3) :
    (fun K : ℕ ↦
        ∫ ω, ‖sdbgdAnalysisDir f g β ρ
          (sdbgdIterates fStoc gStoc η β ρ Bf Bg ξ ζ x₀) (N K ω) ω‖ ^ 2 ∂P) =O[atTop]
      fun K : ℕ ↦ (K : ℝ) ^ (2 * a - 1) * Real.log K := by
  obtain ⟨Cd, _, hbd⟩ := anytime_rates_dir_of_quarter_le hprob hsmooth hf_meas
    hg_meas hξ_meas hζ_meas hξ_law hζ_law hindep x₀ ha4 ha3 hcη hcβ hcρ hcBf hcBg hη_eq hη_le0
    hβ_eq hβ_le0 hρ_eq hBf1 hBg1 hBf_ge hBg_ge
  refine IsBigO.of_bound Cd ?_
  filter_upwards [eventually_ge_atTop 2] with K hK
  have hK1 : 1 ≤ K := by omega
  let N_K : Ω → Fin K := fun ω ↦ ⟨N K ω, hN_lt K hK1 ω⟩
  have hlaw : ∀ k : Fin K, P {ω | N_K ω = k} =
      ENNReal.ofReal ((η k * β k) / ∑ j ∈ Finset.range K, η j * β j) := fun k ↦ by
    have hset : {ω | N_K ω = k} = {ω | N K ω = k.1} := by ext ω; simp [N_K, Fin.ext_iff]
    rw [hset]
    exact hN_law K hK1 k
  have hlog_nn : 0 ≤ Real.log K := Real.log_nonneg (by exact_mod_cast hK1)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _),
    Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg K) _) hlog_nn)]
  exact hbd K hK N_K (measurable_finMk (hN K hK1) (hN_lt K hK1)) hlaw
    (indep_finMk (hN_lt K hK1) (hN_indep K hK1))

end AnytimeBigO

end AnytimeBody

end Anytime

end Papers.arxiv_2609_06580

end
