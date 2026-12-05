module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boao Kong, Hengrui Zhang, Kun Yuan, "On the
   Convergence of Stochastic Gradient Descent with Perturbed Forward-Backward Passes",
   arXiv:2602.20646 (v1), https://arxiv.org/abs/2602.20646. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_20646.Convergence
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Convergence Conditions under Frequent, Intermittent, and Spike Perturbations (Section 6)

Formalizes Section 6 (`main.tex:939–1163`) of `arXiv:2602.20646v1` under standard Lean axioms:
* `sum_range_one_sub_pow_sub_le`: sharp geometric-sum bound `∑_{t=0}^{T-1} (1 - a)^{T - t} ≤ a⁻¹`
  for `0 < a ≤ 1`, repairing the intermediate estimate in `main.tex:1008`
  (which wrote `≲ ln T / T` instead of `(ln T / T)⁻¹ = T / ln T`).
* Section 6.1 (`main.tex:949–1030`): Corollary 1 (`corollary_continuous_nonconvex`,
  `corollary_continuous_nonconvex_of_norm_le`, `corollary_continuous_pl`,
  `corollary_continuous_pl_of_norm_le`) on frequent perturbations.
* Section 6.2 (`main.tex:1032–1151`): Corollaries 2–4 and Table 1 occurrence-budget bounds
  (`corollary_spike_unbiased_nonconvex`, `corollary_spike_unbiased_pl`,
  `corollary_spike_biased_nonconvex`, `corollary_spike_biased_pl`, `card_subset_range_univ_le`).
* Section 6.3 (`main.tex:1156–1163`): gradient-spike norm bound
  (`norm_pertWeightGrad_sub_sq_le_of_pert_le`) and convergence under gradient spikes
  (`convergence_gradient_spike_nonconvex`, `convergence_gradient_spike_pl`,
  `convergence_gradient_spike_unbiased_nonconvex`, `convergence_gradient_spike_unbiased_pl`).
-/

public section

namespace Papers.arxiv_2602_20646

open MeasureTheory
open scoped BigOperators

/-! ### Layer-summed amplification constants -/

/-- Layer-summed forward-perturbation variance amplification constant `∑_i C^e_{δ_i}`. -/
def sumCeDelta (N : ℕ) (C_df L_f L_df : ℝ) : ℝ :=
  ∑ k : Fin (N - 1), constCeDelta N C_df L_f L_df k

theorem sumCeDelta_def (N : ℕ) (C_df L_f L_df : ℝ) :
    sumCeDelta N C_df L_f L_df = ∑ k : Fin (N - 1), constCeDelta N C_df L_f L_df k := by rfl

theorem sumCeDelta_nonneg (N : ℕ) (C_df L_f L_df : ℝ) : 0 ≤ sumCeDelta N C_df L_f L_df :=
  Finset.sum_nonneg fun k _ ↦ constCeDelta_nonneg N C_df L_f L_df k

/-- Layer-summed backward-perturbation variance amplification constant `∑_i C^e_{ε_{i+1}}`. -/
def sumCeEps (N : ℕ) (C_df : ℝ) : ℝ :=
  ∑ k : Fin (N - 1), constCeEps C_df (N := N) k

theorem sumCeEps_def (N : ℕ) (C_df : ℝ) :
    sumCeEps N C_df = ∑ k : Fin (N - 1), constCeEps C_df (N := N) k := by rfl

theorem sumCeEps_nonneg (N : ℕ) (C_df : ℝ) : 0 ≤ sumCeEps N C_df :=
  Finset.sum_nonneg fun k _ ↦ constCeEps_nonneg C_df k

/-- Layer-summed forward-perturbation bias amplification constant `∑_i C^b_{δ_i}`. -/
def sumCbDelta (N : ℕ) (C_df C_d2f L_f L_df : ℝ) : ℝ :=
  ∑ k : Fin (N - 1), constCbDelta N C_df C_d2f L_f L_df k

theorem sumCbDelta_def (N : ℕ) (C_df C_d2f L_f L_df : ℝ) :
    sumCbDelta N C_df C_d2f L_f L_df =
      ∑ k : Fin (N - 1), constCbDelta N C_df C_d2f L_f L_df k := by rfl

theorem sumCbDelta_nonneg (N : ℕ) (C_df C_d2f L_f L_df : ℝ) :
    0 ≤ sumCbDelta N C_df C_d2f L_f L_df :=
  Finset.sum_nonneg fun k _ ↦ constCbDelta_nonneg N C_df C_d2f L_f L_df k

/-- Layer-summed forward-perturbation fourth-moment amplification constant `∑_i C̃^b_{δ_i}`. -/
noncomputable def sumCbDeltaTilde (N : ℕ) (C_df C_d2f L_f L_df L_d2f : ℝ) : ℝ :=
  ∑ k : Fin (N - 1), constCbDeltaTilde N C_df C_d2f L_f L_df L_d2f k

theorem sumCbDeltaTilde_def (N : ℕ) (C_df C_d2f L_f L_df L_d2f : ℝ) :
    sumCbDeltaTilde N C_df C_d2f L_f L_df L_d2f =
      ∑ k : Fin (N - 1), constCbDeltaTilde N C_df C_d2f L_f L_df L_d2f k := by rfl

theorem sumCbDeltaTilde_nonneg (N : ℕ) (C_df C_d2f L_f L_df L_d2f : ℝ) :
    0 ≤ sumCbDeltaTilde N C_df C_d2f L_f L_df L_d2f :=
  Finset.sum_nonneg fun k _ ↦ constCbDeltaTilde_nonneg N C_df C_d2f L_f L_df L_d2f k

/-- Layer-summed backward-perturbation bias amplification constant `∑_i C^b_{ε_{i+1}}`. -/
def sumCbEps (N : ℕ) (C_df : ℝ) : ℝ :=
  ∑ k : Fin (N - 1), constCbEps C_df (N := N) k

theorem sumCbEps_def (N : ℕ) (C_df : ℝ) :
    sumCbEps N C_df = ∑ k : Fin (N - 1), constCbEps C_df (N := N) k := by rfl

theorem sumCbEps_nonneg (N : ℕ) (C_df : ℝ) : 0 ≤ sumCbEps N C_df :=
  Finset.sum_nonneg fun k _ ↦ constCbEps_nonneg C_df k

/-! ### Geometric-sum, logarithmic, and sparse-sum helpers -/

private lemma sum_range_one_sub_pow_sub_le_div {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) :
    ∀ T : ℕ, ∑ t ∈ Finset.range T, (1 - a) ^ (T - t) ≤ (1 - a) / a
  | 0 => by simp only [Finset.range_zero, Finset.sum_empty]; exact div_nonneg (by linarith) ha0.le
  | T + 1 => by
    rw [Finset.sum_range_succ, Nat.add_sub_cancel_left, pow_one]
    have hshift : ∑ t ∈ Finset.range T, (1 - a) ^ (T + 1 - t) =
        (1 - a) * ∑ t ∈ Finset.range T, (1 - a) ^ (T - t) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t ht ↦ ?_
      rw [show T + 1 - t = (T - t) + 1 by have := Finset.mem_range.mp ht; omega, pow_succ']
    rw [hshift]
    have hmul := mul_le_mul_of_nonneg_left (sum_range_one_sub_pow_sub_le_div ha0 ha1 T)
      (sub_nonneg.mpr ha1)
    have hid : (1 - a) * ((1 - a) / a) + (1 - a) = (1 - a) / a := by
      field_simp [ha0.ne']; ring
    linarith

/-- Sharp geometric-sum bound `∑_{t=0}^{T-1} (1 - a)^{T - t} ≤ a⁻¹` for `0 < a ≤ 1`,
repairing the intermediate estimate in `main.tex:1008`. -/
theorem sum_range_one_sub_pow_sub_le {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) (T : ℕ) :
    ∑ t ∈ Finset.range T, (1 - a) ^ (T - t) ≤ a⁻¹ :=
  (sum_range_one_sub_pow_sub_le_div ha0 ha1 T).trans <| by
    rw [← one_div]; exact div_le_div_of_nonneg_right (by linarith) ha0.le

private lemma log_div_le_one {x : ℝ} (hx : 0 < x) : Real.log x / x ≤ 1 := by
  rw [div_le_one hx]; linarith [Real.log_le_sub_one_of_pos hx]

/-- Every occurrence set `S ⊆ {0, …, T - 1} × Fin (N - 1)` satisfies `|S| ≤ (N - 1) T`,
corresponding to the `Q = O(T)` full-horizon budget in Table 1 (`main.tex:1132–1137`). -/
theorem card_subset_range_univ_le {N T : ℕ} {S : Finset (ℕ × Fin (N - 1))}
    (hS : S ⊆ Finset.range T ×ˢ Finset.univ) : (S.card : ℝ) ≤ (N - 1 : ℕ) * (T : ℝ) := by
  have hcard : S.card ≤ (N - 1) * T := (Finset.card_le_card hS).trans_eq (by simp [mul_comm])
  exact_mod_cast hcard

private lemma log_div_pos_of_two_le {T : ℕ} (hT : 2 ≤ T) : 0 < Real.log T / T :=
  div_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < T))) (Nat.cast_pos.mpr (by omega))

private lemma one_sub_log_div_pow_le_inv {T : ℕ} (hT : 2 ≤ T) :
    (1 - Real.log T / T) ^ T ≤ (T : ℝ)⁻¹ := by
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  calc (1 - Real.log T / T) ^ T
    _ ≤ (Real.exp (-(Real.log T / T))) ^ T := pow_le_pow_left₀
        (sub_nonneg.mpr (log_div_le_one hTpos))
        (by linarith [Real.add_one_le_exp (-(Real.log T / T))]) T
    _ = Real.exp ((T : ℝ) * -(Real.log T / T)) := (Real.exp_nat_mul _ T).symm
    _ = Real.exp (-Real.log T) := by congr 1; field_simp [hTpos.ne']
    _ = (T : ℝ)⁻¹ := by rw [Real.exp_neg, Real.exp_log hTpos]

private lemma inv_le_inv_log_two_mul_log_div {T : ℕ} (hT : 2 ≤ T) :
    (T : ℝ)⁻¹ ≤ (Real.log 2)⁻¹ * (Real.log T / T) := by
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have h1 : 1 ≤ (Real.log 2)⁻¹ * Real.log T := by
    rw [← div_eq_inv_mul, one_le_div (Real.log_pos (by norm_num))]
    exact Real.log_le_log (by norm_num) (by exact_mod_cast hT)
  calc (T : ℝ)⁻¹ = 1 * (T : ℝ)⁻¹ := (one_mul _).symm
    _ ≤ ((Real.log 2)⁻¹ * Real.log T) * (T : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hTpos.le)
    _ = (Real.log 2)⁻¹ * (Real.log T / T) := by rw [div_eq_mul_inv, mul_assoc]

private lemma integral_norm_sq_eq_zero_of_ae_zero {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : @Measure Ω mΩ} [NormedAddCommGroup E] {f : Ω → E} (hf : f =ᵐ[P] 0) :
    ∫ ω, ‖f ω‖ ^ 2 ∂P = 0 :=
  (integral_congr_ae (g := fun _ ↦ (0 : ℝ)) (by filter_upwards [hf] with ω hω; simp [hω])).trans
    (by simp)

private lemma integral_norm_pow_four_eq_zero_of_ae_zero {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : @Measure Ω mΩ} [NormedAddCommGroup E] {f : Ω → E} (hf : f =ᵐ[P] 0) :
    ∫ ω, ‖f ω‖ ^ 4 ∂P = 0 :=
  (integral_congr_ae (g := fun _ ↦ (0 : ℝ)) (by filter_upwards [hf] with ω hω; simp [hω])).trans
    (by simp)

private lemma integral_norm_condExp_sq_eq_zero_of_ae_zero {Ω E : Type*} {m mΩ : MeasurableSpace Ω}
    {P : @Measure Ω mΩ} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : Ω → E} (hf : f =ᵐ[P] 0) : ∫ ω, ‖P[f | m] ω‖ ^ 2 ∂P = 0 :=
  integral_norm_sq_eq_zero_of_ae_zero ((condExp_congr_ae hf).trans (by rw [condExp_zero]))

private lemma integral_norm_sq_le_of_norm_le {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : @Measure Ω mΩ} [IsProbabilityMeasure P] [NormedAddCommGroup E] {f : Ω → E} {B : ℝ}
    (hf2 : Integrable (fun ω ↦ ‖f ω‖ ^ 2) P) (hB : ∀ ω, ‖f ω‖ ≤ B) :
    ∫ ω, ‖f ω‖ ^ 2 ∂P ≤ B ^ 2 :=
  (integral_mono hf2 (integrable_const _) fun ω ↦
    pow_le_pow_left₀ (norm_nonneg _) (hB ω) 2).trans_eq (by simp)

private lemma integral_norm_pow_four_le_of_norm_le {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : @Measure Ω mΩ} [IsProbabilityMeasure P] [NormedAddCommGroup E] {f : Ω → E} {B : ℝ}
    (hf4 : Integrable (fun ω ↦ ‖f ω‖ ^ 4) P) (hB : ∀ ω, ‖f ω‖ ≤ B) :
    ∫ ω, ‖f ω‖ ^ 4 ∂P ≤ B ^ 4 :=
  (integral_mono hf4 (integrable_const _) fun ω ↦
    pow_le_pow_left₀ (norm_nonneg _) (hB ω) 4).trans_eq (by simp)

private lemma sum_range_weighted_eq_product {N T : ℕ} (w : ℕ → ℝ) (c : Fin (N - 1) → ℝ)
    (f : ℕ → Fin (N - 1) → ℝ) :
    ∑ t ∈ Finset.range T, w t * ∑ k : Fin (N - 1), c k * f t k =
      ∑ p ∈ Finset.range T ×ˢ (Finset.univ : Finset (Fin (N - 1))),
        w p.1 * (c p.2 * f p.1 p.2) := by
  rw [Finset.sum_product (s := Finset.range T) (t := Finset.univ)]
  exact Finset.sum_congr rfl fun t _ ↦ Finset.mul_sum _ _ _

private lemma sum_range_weighted_le_of_subset {N T : ℕ} {S : Finset (ℕ × Fin (N - 1))}
    (hS : S ⊆ Finset.range T ×ˢ Finset.univ)
    {c : Fin (N - 1) → ℝ} (hc : ∀ k, 0 ≤ c k)
    (w : ℕ → ℝ) (hw : ∀ t < T, 0 ≤ w t ∧ w t ≤ 1)
    (f : ℕ → Fin (N - 1) → ℝ) (hf_nn : ∀ t < T, ∀ k, 0 ≤ f t k)
    (hf_zero : ∀ t < T, ∀ k, (t, k) ∉ S → f t k = 0)
    {M : ℝ} (hf_bnd : ∀ p ∈ S, f p.1 p.2 ≤ M) :
    ∑ t ∈ Finset.range T, w t * ∑ k : Fin (N - 1), c k * f t k ≤
      (S.card : ℝ) * ((∑ k : Fin (N - 1), c k) * M) := by
  rw [sum_range_weighted_eq_product, ← Finset.sum_subset hS fun p hp hpS ↦ by
    have ht : p.1 < T := Finset.mem_range.mp (Finset.mem_product.mp hp).1
    simp [hf_zero p.1 ht p.2 hpS]]
  calc ∑ p ∈ S, w p.1 * (c p.2 * f p.1 p.2)
    _ ≤ ∑ _p ∈ S, (∑ k : Fin (N - 1), c k) * M := Finset.sum_le_sum fun p hp ↦ by
        have ht : p.1 < T := Finset.mem_range.mp (Finset.mem_product.mp (hS hp)).1
        have hcf := mul_le_mul (Finset.single_le_sum (fun k _ ↦ hc k) (Finset.mem_univ p.2))
          (hf_bnd p hp) (hf_nn p.1 ht p.2) (Finset.sum_nonneg fun k _ ↦ hc k)
        exact (mul_le_mul (hw p.1 ht).2 hcf
          (mul_nonneg (hc p.2) (hf_nn p.1 ht p.2)) zero_le_one).trans_eq (one_mul _)
    _ = (S.card : ℝ) * ((∑ k : Fin (N - 1), c k) * M) := by rw [Finset.sum_const, nsmul_eq_mul]

private lemma sum_range_geom_le_of_le {N T : ℕ} {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    {c : Fin (N - 1) → ℝ} (hc : ∀ k, 0 ≤ c k)
    (f : ℕ → Fin (N - 1) → ℝ) {M : ℝ} (hM : 0 ≤ M) (hf : ∀ t < T, ∀ k, f t k ≤ M) :
    ∑ t ∈ Finset.range T, (1 - a) ^ (T - t) * ∑ k : Fin (N - 1), c k * f t k ≤
      a⁻¹ * ((∑ k : Fin (N - 1), c k) * M) := by
  calc _ ≤ ∑ t ∈ Finset.range T, (1 - a) ^ (T - t) * ((∑ k : Fin (N - 1), c k) * M) :=
        Finset.sum_le_sum fun t ht ↦ mul_le_mul_of_nonneg_left (by
          rw [Finset.sum_mul]; exact Finset.sum_le_sum fun k _ ↦
            mul_le_mul_of_nonneg_left (hf t (Finset.mem_range.mp ht) k) (hc k))
          (pow_nonneg (sub_nonneg.mpr ha1) _)
    _ = (∑ t ∈ Finset.range T, (1 - a) ^ (T - t)) * ((∑ k : Fin (N - 1), c k) * M) :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ a⁻¹ * ((∑ k : Fin (N - 1), c k) * M) :=
        mul_le_mul_of_nonneg_right (sum_range_one_sub_pow_sub_le ha0 ha1 T)
          (mul_nonneg (Finset.sum_nonneg fun k _ ↦ hc k) hM)

private lemma sum_range_unweighted_le_of_budget {N T : ℕ} {S : Finset (ℕ × Fin (N - 1))}
    (hS : S ⊆ Finset.range T ×ˢ Finset.univ) {c : Fin (N - 1) → ℝ} (hc : ∀ k, 0 ≤ c k)
    (f : ℕ → Fin (N - 1) → ℝ) (hf_nn : ∀ t < T, ∀ k, 0 ≤ f t k)
    (hf_zero : ∀ t < T, ∀ k, (t, k) ∉ S → f t k = 0)
    {M B : ℝ} (hM : 0 ≤ M) (hf_bnd : ∀ p ∈ S, f p.1 p.2 ≤ M) (hB : (S.card : ℝ) ≤ B) :
    ∑ t ∈ Finset.range T, ∑ k : Fin (N - 1), c k * f t k ≤
      B * ((∑ k : Fin (N - 1), c k) * M) := by
  have h := sum_range_weighted_le_of_subset hS hc (fun _ ↦ 1) (fun _ _ ↦ ⟨zero_le_one, le_rfl⟩)
    f hf_nn hf_zero hf_bnd
  simp only [one_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_right hB (mul_nonneg (Finset.sum_nonneg fun k _ ↦ hc k) hM))

private lemma nonconvex_assemble {L_dl σ c_γ gap T_r V_d V_e B_d B_d4 B_e
    cVd cVe cBd cBd4 cBe lhs : ℝ} (hL : 0 < L_dl) (hcγ : 0 < c_γ) (hT1 : 1 ≤ T_r)
    (hconv : lhs ≤ 6 * gap / (c_γ / Real.sqrt T_r * T_r) +
      6 * L_dl * (c_γ / Real.sqrt T_r) * σ ^ 2 +
      (6 * L_dl * (c_γ / Real.sqrt T_r) / T_r) * (V_d + V_e) +
      (3 / T_r) * (B_d + B_d4 + B_e))
    (hVd : V_d ≤ T_r * cVd) (hVe : V_e ≤ T_r * cVe)
    (hBd : B_d ≤ Real.sqrt T_r * cBd) (hBd4 : B_d4 ≤ Real.sqrt T_r * cBd4)
    (hBe : B_e ≤ Real.sqrt T_r * cBe) :
    lhs ≤ (6 * gap / c_γ + 6 * L_dl * c_γ * σ ^ 2 + 6 * L_dl * c_γ * (cVd + cVe) +
      3 * (cBd + cBd4 + cBe)) / Real.sqrt T_r := by
  have hTpos : 0 < T_r := by linarith
  have hsqrt : 0 < Real.sqrt T_r := Real.sqrt_pos.mpr hTpos
  have h1 := mul_le_mul_of_nonneg_left (add_le_add hVd hVe)
    (show 0 ≤ 6 * L_dl * (c_γ / Real.sqrt T_r) / T_r by positivity)
  have h2 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add hBd hBd4) hBe)
    (show 0 ≤ 3 / T_r by positivity)
  have hEq : 6 * gap / (c_γ / Real.sqrt T_r * T_r) + 6 * L_dl * (c_γ / Real.sqrt T_r) * σ ^ 2 +
      (6 * L_dl * (c_γ / Real.sqrt T_r) / T_r) * (T_r * cVd + T_r * cVe) +
      (3 / T_r) * (Real.sqrt T_r * cBd + Real.sqrt T_r * cBd4 + Real.sqrt T_r * cBe) =
      (6 * gap / c_γ + 6 * L_dl * c_γ * σ ^ 2 + 6 * L_dl * c_γ * (cVd + cVe) +
        3 * (cBd + cBd4 + cBe)) / Real.sqrt T_r := by
    field_simp [hcγ.ne', hsqrt.ne', hTpos.ne']; rw [Real.sq_sqrt hTpos.le]; ring
  linarith

private lemma pl_assemble {L_dl σ μ gap V_d V_e B_d B_d4 B_e cVd cVe cBd cBd4 cBe lhs : ℝ}
    {T : ℕ} (hT : 2 ≤ T) (hL : 0 < L_dl) (hμ : 0 < μ) (hgap : 0 ≤ gap)
    (hconv : lhs ≤ (1 - μ * ((3 / μ) * (Real.log T / T)) / 3) ^ T * gap +
      3 * L_dl * ((3 / μ) * (Real.log T / T)) * σ ^ 2 / μ +
      L_dl * ((3 / μ) * (Real.log T / T)) ^ 2 * (V_d + V_e) +
      (((3 / μ) * (Real.log T / T)) / 2) * (B_d + B_d4 + B_e))
    (hVd : V_d ≤ (Real.log T / T)⁻¹ * cVd) (hVe : V_e ≤ (Real.log T / T)⁻¹ * cVe)
    (hBd : B_d ≤ cBd) (hBd4 : B_d4 ≤ cBd4) (hBe : B_e ≤ cBe) :
    lhs ≤ (gap / Real.log 2 + 9 * L_dl * σ ^ 2 / μ ^ 2 +
      (9 * L_dl / μ ^ 2) * (cVd + cVe) + (3 / (2 * μ)) * (cBd + cBd4 + cBe)) *
        (Real.log T / T) := by
  let a : ℝ := Real.log T / T
  have ha0 : 0 < a := log_div_pos_of_two_le hT
  have h1ma : 1 - μ * ((3 / μ) * a) / 3 = 1 - a := by field_simp [hμ.ne']
  rw [show Real.log T / T = a from rfl, h1ma] at hconv
  have hterm1 : (1 - a) ^ T * gap ≤ (gap / Real.log 2) * a := by
    have h1 := mul_le_mul_of_nonneg_right
      ((one_sub_log_div_pow_le_inv hT).trans (inv_le_inv_log_two_mul_log_div hT)) hgap
    linarith [show (Real.log 2)⁻¹ * a * gap = (gap / Real.log 2) * a by rw [div_eq_mul_inv]; ring]
  have h1 := mul_le_mul_of_nonneg_left (add_le_add hVd hVe)
    (show 0 ≤ L_dl * ((3 / μ) * a) ^ 2 by positivity)
  have h2 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add hBd hBd4) hBe)
    (show 0 ≤ ((3 / μ) * a) / 2 by positivity)
  have hEq : (gap / Real.log 2) * a + 3 * L_dl * ((3 / μ) * a) * σ ^ 2 / μ +
      L_dl * ((3 / μ) * a) ^ 2 * (a⁻¹ * cVd + a⁻¹ * cVe) +
      (((3 / μ) * a) / 2) * (cBd + cBd4 + cBe) =
      (gap / Real.log 2 + 9 * L_dl * σ ^ 2 / μ ^ 2 +
        (9 * L_dl / μ ^ 2) * (cVd + cVe) + (3 / (2 * μ)) * (cBd + cBd4 + cBe)) * a := by
    field_simp [hμ.ne', ha0.ne']; ring
  linarith

/-! ### Explicit convergence-rate constants for Section 6 -/

/-- Explicit horizon-independent `O(T^{-1/2})` constant for Corollary 1 (nonconvex frequent
perturbations, `main.tex:955–987`). -/
noncomputable def constContinuousNonconvex (N : ℕ)
    (L_dl C_df C_d2f L_f L_df L_d2f σ c_γ gap A_d A_bd A_e A_be : ℝ) : ℝ :=
  6 * gap / c_γ + 6 * L_dl * c_γ * σ ^ 2 +
    6 * L_dl * c_γ * (sumCeDelta N C_df L_f L_df * A_d ^ 2 + sumCeEps N C_df * A_e ^ 2) +
    3 * (sumCbDelta N C_df C_d2f L_f L_df * A_bd ^ 2 +
      sumCbDeltaTilde N C_df C_d2f L_f L_df L_d2f * A_d ^ 4 + sumCbEps N C_df * A_be ^ 2)

theorem constContinuousNonconvex_def (N : ℕ)
    (L_dl C_df C_d2f L_f L_df L_d2f σ c_γ gap A_d A_bd A_e A_be : ℝ) :
    constContinuousNonconvex N L_dl C_df C_d2f L_f L_df L_d2f σ c_γ gap A_d A_bd A_e A_be =
      6 * gap / c_γ + 6 * L_dl * c_γ * σ ^ 2 +
        6 * L_dl * c_γ * (sumCeDelta N C_df L_f L_df * A_d ^ 2 + sumCeEps N C_df * A_e ^ 2) +
        3 * (sumCbDelta N C_df C_d2f L_f L_df * A_bd ^ 2 +
          sumCbDeltaTilde N C_df C_d2f L_f L_df L_d2f * A_d ^ 4 +
          sumCbEps N C_df * A_be ^ 2) := by rfl

theorem constContinuousNonconvex_nonneg {N : ℕ}
    {L_dl C_df C_d2f L_f L_df L_d2f σ c_γ gap A_d A_bd A_e A_be : ℝ}
    (hL : 0 ≤ L_dl) (hcγ : 0 < c_γ) (hgap : 0 ≤ gap) :
    0 ≤ constContinuousNonconvex N L_dl C_df C_d2f L_f L_df L_d2f σ c_γ gap A_d A_bd A_e A_be := by
  rw [constContinuousNonconvex_def]
  have := sumCeDelta_nonneg N C_df L_f L_df; have := sumCeEps_nonneg N C_df
  have := sumCbDelta_nonneg N C_df C_d2f L_f L_df
  have := sumCbDeltaTilde_nonneg N C_df C_d2f L_f L_df L_d2f
  have := sumCbEps_nonneg N C_df; positivity

/-- Explicit horizon-independent `O(T⁻¹ ln T)` constant for Corollary 1 (PL frequent
perturbations, `main.tex:960–1011`). -/
noncomputable def constContinuousPL (N : ℕ)
    (L_dl C_df C_d2f L_f L_df L_d2f σ μ gap A_d A_bd A_e A_be : ℝ) : ℝ :=
  gap / Real.log 2 + 9 * L_dl * σ ^ 2 / μ ^ 2 +
    (9 * L_dl / μ ^ 2) * (sumCeDelta N C_df L_f L_df * A_d ^ 2 + sumCeEps N C_df * A_e ^ 2) +
    (3 / (2 * μ)) * (sumCbDelta N C_df C_d2f L_f L_df * A_bd ^ 2 +
      sumCbDeltaTilde N C_df C_d2f L_f L_df L_d2f * A_d ^ 4 + sumCbEps N C_df * A_be ^ 2)

theorem constContinuousPL_def (N : ℕ)
    (L_dl C_df C_d2f L_f L_df L_d2f σ μ gap A_d A_bd A_e A_be : ℝ) :
    constContinuousPL N L_dl C_df C_d2f L_f L_df L_d2f σ μ gap A_d A_bd A_e A_be =
      gap / Real.log 2 + 9 * L_dl * σ ^ 2 / μ ^ 2 +
        (9 * L_dl / μ ^ 2) * (sumCeDelta N C_df L_f L_df * A_d ^ 2 + sumCeEps N C_df * A_e ^ 2) +
        (3 / (2 * μ)) * (sumCbDelta N C_df C_d2f L_f L_df * A_bd ^ 2 +
          sumCbDeltaTilde N C_df C_d2f L_f L_df L_d2f * A_d ^ 4 +
          sumCbEps N C_df * A_be ^ 2) := by rfl

theorem constContinuousPL_nonneg {N : ℕ}
    {L_dl C_df C_d2f L_f L_df L_d2f σ μ gap A_d A_bd A_e A_be : ℝ}
    (hL : 0 ≤ L_dl) (hμ : 0 < μ) (hgap : 0 ≤ gap) :
    0 ≤ constContinuousPL N L_dl C_df C_d2f L_f L_df L_d2f σ μ gap A_d A_bd A_e A_be := by
  rw [constContinuousPL_def]
  have : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have := sumCeDelta_nonneg N C_df L_f L_df; have := sumCeEps_nonneg N C_df
  have := sumCbDelta_nonneg N C_df C_d2f L_f L_df
  have := sumCbDeltaTilde_nonneg N C_df C_d2f L_f L_df L_d2f
  have := sumCbEps_nonneg N C_df; positivity

/-- Explicit horizon-independent `O(T^{-1/2})` constant for Corollary 2 (unbiased intermittent
perturbations, nonconvex setting, `main.tex:1038–1054`). -/
noncomputable def constSpikeUnbiasedNonconvex (N : ℕ)
    (L_dl C_df C_d2f L_f L_df L_d2f σ c_γ gap M_d2 M_d4 M_e2 C_Q_d C_Q_e : ℝ) : ℝ :=
  6 * gap / c_γ + 6 * L_dl * c_γ * σ ^ 2 +
    6 * L_dl * c_γ * (C_Q_d * sumCeDelta N C_df L_f L_df * M_d2 +
      C_Q_e * sumCeEps N C_df * M_e2) +
    3 * C_Q_d * sumCbDeltaTilde N C_df C_d2f L_f L_df L_d2f * M_d4

theorem constSpikeUnbiasedNonconvex_def (N : ℕ)
    (L_dl C_df C_d2f L_f L_df L_d2f σ c_γ gap M_d2 M_d4 M_e2 C_Q_d C_Q_e : ℝ) :
    constSpikeUnbiasedNonconvex N L_dl C_df C_d2f L_f L_df L_d2f σ c_γ gap M_d2 M_d4 M_e2
        C_Q_d C_Q_e =
      6 * gap / c_γ + 6 * L_dl * c_γ * σ ^ 2 +
        6 * L_dl * c_γ * (C_Q_d * sumCeDelta N C_df L_f L_df * M_d2 +
          C_Q_e * sumCeEps N C_df * M_e2) +
        3 * C_Q_d * sumCbDeltaTilde N C_df C_d2f L_f L_df L_d2f * M_d4 := by rfl

theorem constSpikeUnbiasedNonconvex_nonneg {N : ℕ}
    {L_dl C_df C_d2f L_f L_df L_d2f σ c_γ gap M_d2 M_d4 M_e2 C_Q_d C_Q_e : ℝ}
    (hL : 0 ≤ L_dl) (hcγ : 0 < c_γ) (hgap : 0 ≤ gap) (hMd2 : 0 ≤ M_d2) (hMd4 : 0 ≤ M_d4)
    (hMe2 : 0 ≤ M_e2) (hQd : 0 ≤ C_Q_d) (hQe : 0 ≤ C_Q_e) :
    0 ≤ constSpikeUnbiasedNonconvex N L_dl C_df C_d2f L_f L_df L_d2f σ c_γ gap M_d2 M_d4 M_e2
      C_Q_d C_Q_e := by
  rw [constSpikeUnbiasedNonconvex_def]
  have := sumCeDelta_nonneg N C_df L_f L_df; have := sumCeEps_nonneg N C_df
  have := sumCbDeltaTilde_nonneg N C_df C_d2f L_f L_df L_d2f; positivity

/-- Explicit horizon-independent `O(T⁻¹ ln T)` constant for Corollary 3 (unbiased intermittent
perturbations, PL setting, `main.tex:1058–1086`). -/
noncomputable def constSpikeUnbiasedPL (N : ℕ)
    (L_dl C_df C_d2f L_f L_df L_d2f σ μ gap M_d2 M_d4 M_e2 C_Q_d : ℝ) : ℝ :=
  gap / Real.log 2 + 9 * L_dl * σ ^ 2 / μ ^ 2 +
    (9 * L_dl / μ ^ 2) * (C_Q_d * sumCeDelta N C_df L_f L_df * M_d2 + sumCeEps N C_df * M_e2) +
    (3 / (2 * μ)) * C_Q_d * sumCbDeltaTilde N C_df C_d2f L_f L_df L_d2f * M_d4

theorem constSpikeUnbiasedPL_def (N : ℕ)
    (L_dl C_df C_d2f L_f L_df L_d2f σ μ gap M_d2 M_d4 M_e2 C_Q_d : ℝ) :
    constSpikeUnbiasedPL N L_dl C_df C_d2f L_f L_df L_d2f σ μ gap M_d2 M_d4 M_e2 C_Q_d =
      gap / Real.log 2 + 9 * L_dl * σ ^ 2 / μ ^ 2 +
        (9 * L_dl / μ ^ 2) * (C_Q_d * sumCeDelta N C_df L_f L_df * M_d2 + sumCeEps N C_df * M_e2) +
        (3 / (2 * μ)) * C_Q_d * sumCbDeltaTilde N C_df C_d2f L_f L_df L_d2f * M_d4 := by rfl

theorem constSpikeUnbiasedPL_nonneg {N : ℕ}
    {L_dl C_df C_d2f L_f L_df L_d2f σ μ gap M_d2 M_d4 M_e2 C_Q_d : ℝ}
    (hL : 0 ≤ L_dl) (hμ : 0 < μ) (hgap : 0 ≤ gap) (hMd2 : 0 ≤ M_d2) (hMd4 : 0 ≤ M_d4)
    (hMe2 : 0 ≤ M_e2) (hQd : 0 ≤ C_Q_d) :
    0 ≤ constSpikeUnbiasedPL N L_dl C_df C_d2f L_f L_df L_d2f σ μ gap M_d2 M_d4 M_e2 C_Q_d := by
  rw [constSpikeUnbiasedPL_def]
  have : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have := sumCeDelta_nonneg N C_df L_f L_df; have := sumCeEps_nonneg N C_df
  have := sumCbDeltaTilde_nonneg N C_df C_d2f L_f L_df L_d2f; positivity

/-- Explicit horizon-independent `O(T^{-1/2})` constant for Corollary 4 (general possibly biased
intermittent perturbations, nonconvex setting, `main.tex:1089–1104`). -/
noncomputable def constSpikeBiasedNonconvex (N : ℕ)
    (L_dl C_df C_d2f L_f L_df L_d2f σ c_γ gap M_d2 M_d4 M_db2 M_e2 M_eb2 C_Q_d C_Q_e : ℝ) : ℝ :=
  6 * gap / c_γ + 6 * L_dl * c_γ * σ ^ 2 +
    6 * L_dl * c_γ * (C_Q_d * sumCeDelta N C_df L_f L_df * M_d2 +
      C_Q_e * sumCeEps N C_df * M_e2) +
    3 * (C_Q_d * (sumCbDelta N C_df C_d2f L_f L_df * M_db2 +
      sumCbDeltaTilde N C_df C_d2f L_f L_df L_d2f * M_d4) + C_Q_e * sumCbEps N C_df * M_eb2)

theorem constSpikeBiasedNonconvex_def (N : ℕ)
    (L_dl C_df C_d2f L_f L_df L_d2f σ c_γ gap M_d2 M_d4 M_db2 M_e2 M_eb2 C_Q_d C_Q_e : ℝ) :
    constSpikeBiasedNonconvex N L_dl C_df C_d2f L_f L_df L_d2f σ c_γ gap M_d2 M_d4 M_db2
        M_e2 M_eb2 C_Q_d C_Q_e =
      6 * gap / c_γ + 6 * L_dl * c_γ * σ ^ 2 +
        6 * L_dl * c_γ * (C_Q_d * sumCeDelta N C_df L_f L_df * M_d2 +
          C_Q_e * sumCeEps N C_df * M_e2) +
        3 * (C_Q_d * (sumCbDelta N C_df C_d2f L_f L_df * M_db2 +
          sumCbDeltaTilde N C_df C_d2f L_f L_df L_d2f * M_d4) +
          C_Q_e * sumCbEps N C_df * M_eb2) := by rfl

theorem constSpikeBiasedNonconvex_nonneg {N : ℕ}
    {L_dl C_df C_d2f L_f L_df L_d2f σ c_γ gap M_d2 M_d4 M_db2 M_e2 M_eb2 C_Q_d C_Q_e : ℝ}
    (hL : 0 ≤ L_dl) (hcγ : 0 < c_γ) (hgap : 0 ≤ gap) (hMd2 : 0 ≤ M_d2) (hMd4 : 0 ≤ M_d4)
    (hMdb2 : 0 ≤ M_db2) (hMe2 : 0 ≤ M_e2) (hMeb2 : 0 ≤ M_eb2)
    (hQd : 0 ≤ C_Q_d) (hQe : 0 ≤ C_Q_e) :
    0 ≤ constSpikeBiasedNonconvex N L_dl C_df C_d2f L_f L_df L_d2f σ c_γ gap M_d2 M_d4 M_db2
      M_e2 M_eb2 C_Q_d C_Q_e := by
  rw [constSpikeBiasedNonconvex_def]
  have := sumCeDelta_nonneg N C_df L_f L_df; have := sumCeEps_nonneg N C_df
  have := sumCbDelta_nonneg N C_df C_d2f L_f L_df
  have := sumCbDeltaTilde_nonneg N C_df C_d2f L_f L_df L_d2f
  have := sumCbEps_nonneg N C_df; positivity

/-- Explicit horizon-independent `O(T⁻¹ ln T)` constant for Corollary 4 (general possibly biased
intermittent perturbations, PL setting, `main.tex:1092, 1106–1120`). -/
noncomputable def constSpikeBiasedPL (N : ℕ)
    (L_dl C_df C_d2f L_f L_df L_d2f σ μ gap M_d2 M_d4 M_db2 M_e2 M_eb2 C_Q_d C_Q_e : ℝ) : ℝ :=
  gap / Real.log 2 + 9 * L_dl * σ ^ 2 / μ ^ 2 +
    (9 * L_dl / μ ^ 2) * (C_Q_d * sumCeDelta N C_df L_f L_df * M_d2 +
      C_Q_e * sumCeEps N C_df * M_e2) +
    (3 / (2 * μ)) * (C_Q_d * (sumCbDelta N C_df C_d2f L_f L_df * M_db2 +
      sumCbDeltaTilde N C_df C_d2f L_f L_df L_d2f * M_d4) + C_Q_e * sumCbEps N C_df * M_eb2)

theorem constSpikeBiasedPL_def (N : ℕ)
    (L_dl C_df C_d2f L_f L_df L_d2f σ μ gap M_d2 M_d4 M_db2 M_e2 M_eb2 C_Q_d C_Q_e : ℝ) :
    constSpikeBiasedPL N L_dl C_df C_d2f L_f L_df L_d2f σ μ gap M_d2 M_d4 M_db2
        M_e2 M_eb2 C_Q_d C_Q_e =
      gap / Real.log 2 + 9 * L_dl * σ ^ 2 / μ ^ 2 +
        (9 * L_dl / μ ^ 2) * (C_Q_d * sumCeDelta N C_df L_f L_df * M_d2 +
          C_Q_e * sumCeEps N C_df * M_e2) +
        (3 / (2 * μ)) * (C_Q_d * (sumCbDelta N C_df C_d2f L_f L_df * M_db2 +
          sumCbDeltaTilde N C_df C_d2f L_f L_df L_d2f * M_d4) +
          C_Q_e * sumCbEps N C_df * M_eb2) := by rfl

theorem constSpikeBiasedPL_nonneg {N : ℕ}
    {L_dl C_df C_d2f L_f L_df L_d2f σ μ gap M_d2 M_d4 M_db2 M_e2 M_eb2 C_Q_d C_Q_e : ℝ}
    (hL : 0 ≤ L_dl) (hμ : 0 < μ) (hgap : 0 ≤ gap) (hMd2 : 0 ≤ M_d2) (hMd4 : 0 ≤ M_d4)
    (hMdb2 : 0 ≤ M_db2) (hMe2 : 0 ≤ M_e2) (hMeb2 : 0 ≤ M_eb2)
    (hQd : 0 ≤ C_Q_d) (hQe : 0 ≤ C_Q_e) :
    0 ≤ constSpikeBiasedPL N L_dl C_df C_d2f L_f L_df L_d2f σ μ gap M_d2 M_d4 M_db2
      M_e2 M_eb2 C_Q_d C_Q_e := by
  rw [constSpikeBiasedPL_def]
  have : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have := sumCeDelta_nonneg N C_df L_f L_df; have := sumCeEps_nonneg N C_df
  have := sumCbDelta_nonneg N C_df C_d2f L_f L_df
  have := sumCbDeltaTilde_nonneg N C_df C_d2f L_f L_df L_d2f
  have := sumCbEps_nonneg N C_df; positivity

/-- Explicit `O(1)` gradient-spike norm-squared bound `C_spike` for Section 6.3
(`main.tex:1158–1161`). -/
def constGradSpike (N : ℕ) (C_df L_f L_df M_d M_e : ℝ) : ℝ :=
  sumCeDelta N C_df L_f L_df * M_d ^ 2 + sumCeEps N C_df * M_e ^ 2

theorem constGradSpike_def (N : ℕ) (C_df L_f L_df M_d M_e : ℝ) :
    constGradSpike N C_df L_f L_df M_d M_e =
      sumCeDelta N C_df L_f L_df * M_d ^ 2 + sumCeEps N C_df * M_e ^ 2 := by rfl

theorem constGradSpike_nonneg (N : ℕ) (C_df L_f L_df M_d M_e : ℝ) :
    0 ≤ constGradSpike N C_df L_f L_df M_d M_e := by
  rw [constGradSpike_def]
  have := sumCeDelta_nonneg N C_df L_f L_df; have := sumCeEps_nonneg N C_df; positivity

/-! ### Section 6.3 deterministic gradient-spike bound (`main.tex:1158–1161`) -/

/-- Section 6.3 (`main.tex:1158–1161`): whenever `‖δ_i‖ ≤ M_d` and `‖ε_{i+1}‖ ≤ M_e` across all
layers `i ∈ {1, …, N - 1}`, the squared gradient deviation satisfies the `O(1)` spike bound
`‖ũ - u‖² ≤ constGradSpike N C_df L_f L_df M_d M_e` independently of iteration `t` and horizon
`T`. -/
theorem norm_pertWeightGrad_sub_sq_le_of_pert_le
    {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    {net : OperatorChain N d_y d_w} {C_df C_d2f L_f L_df L_d2f M_d M_e : ℝ}
    (hop : HasOperatorSmoothness net C_df C_d2f L_f L_df L_d2f) (hdN : d_y (Fin.last N) = 1)
    (x₀ : EuclideanSpace ℝ (Fin (d_y 0))) (w₀ : WeightSpace N d_w)
    (δ₀ : ForwardPert N d_y) (ε₀ : BackwardPert N d_y)
    (hδ : ∀ k : Fin (N - 1), ‖δ₀ (fwdIdx k)‖ ≤ M_d)
    (hε : ∀ k : Fin (N - 1), ‖ε₀ (bwdIdx k)‖ ≤ M_e) :
    ‖pertWeightGrad net x₀ w₀ δ₀ ε₀ - weightGrad net x₀ w₀‖ ^ 2 ≤
      constGradSpike N C_df L_f L_df M_d M_e := by
  refine (norm_pertWeightGrad_sub_sq_le hop hdN x₀ w₀ δ₀ ε₀).trans ?_
  rw [constGradSpike_def, sumCeDelta_def, sumCeEps_def, Finset.sum_mul, Finset.sum_mul]
  exact add_le_add
    (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hδ k) 2) (constCeDelta_nonneg _ _ _ _ _))
    (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hε k) 2) (constCeEps_nonneg _ _))

private lemma grad_spike_bound_along_iter
    {Ω : Type*} {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    {net : OperatorChain N d_y d_w} {C_df C_d2f L_f L_df L_d2f M_d M_e : ℝ}
    (hop : HasOperatorSmoothness net C_df C_d2f L_f L_df L_d2f) (hdN : d_y (Fin.last N) = 1)
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin (d_y 0))) (δ : ℕ → Ω → ForwardPert N d_y)
    (ε : ℕ → Ω → BackwardPert N d_y) (γ : ℝ) (w₀ : WeightSpace N d_w) {T : ℕ}
    (S_δ S_ε : Finset (ℕ × Fin (N - 1))) (hMd : 0 ≤ M_d) (hMe : 0 ≤ M_e)
    (hδ_zero : ∀ t < T, ∀ ω (k : Fin (N - 1)), (t, k) ∉ S_δ → δ t ω (fwdIdx k) = 0)
    (hε_zero : ∀ t < T, ∀ ω (k : Fin (N - 1)), (t, k) ∉ S_ε → ε t ω (bwdIdx k) = 0)
    (hδ_bnd : ∀ p ∈ S_δ, ∀ ω, ‖δ p.1 ω (fwdIdx p.2)‖ ≤ M_d)
    (hε_bnd : ∀ p ∈ S_ε, ∀ ω, ‖ε p.1 ω (bwdIdx p.2)‖ ≤ M_e) :
    ∀ t < T, ∀ ω, ‖pertWeightGrad net (x t ω)
        (pertSgdIter net γ x δ ε w₀ t ω) (δ t ω) (ε t ω) -
      weightGrad net (x t ω) (pertSgdIter net γ x δ ε w₀ t ω)‖ ^ 2 ≤
        constGradSpike N C_df L_f L_df M_d M_e :=
  fun t ht ω ↦ norm_pertWeightGrad_sub_sq_le_of_pert_le hop hdN _ _ _ _
    (fun k ↦ if h : (t, k) ∈ S_δ then hδ_bnd (t, k) h ω else by simp [hδ_zero t ht ω k h, hMd])
    (fun k ↦ if h : (t, k) ∈ S_ε then hε_bnd (t, k) h ω else by simp [hε_zero t ht ω k h, hMe])

/-! ### Section 6.1: Frequent Perturbations (Corollary 1, `main.tex:953–1012`) -/

section Regimes

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : @Measure Ω mΩ} [IsProbabilityMeasure P]
  {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
  {net : OperatorChain N d_y d_w} {dataDist : Measure (EuclideanSpace ℝ (Fin (d_y 0)))}
  [IsProbabilityMeasure dataDist] {ℱ : Filtration ℕ mΩ}
  {𝒢 : ℕ → Filtration (Fin (N + 1)) mΩ} {ℋ : ℕ → Filtration (Fin (N + 1))ᵒᵈ mΩ}
  {x : ℕ → Ω → EuclideanSpace ℝ (Fin (d_y 0))}
  {δ : ℕ → Ω → ForwardPert N d_y} {ε : ℕ → Ω → BackwardPert N d_y}
  {L_dl C_df C_d2f L_f L_df L_d2f σ : ℝ}
  (hs : HasSmoothLoss net dataDist L_dl)
  (hop : HasOperatorSmoothness net C_df C_d2f L_f L_df L_d2f) (hdN : d_y (Fin.last N) = 1)
  (hor : HasStochasticOracle net dataDist σ)
  (hp : HasSgdProcess dataDist P ℱ 𝒢 ℋ x δ ε)

include hs hop hdN hor hp

/-- Corollary 1, nonconvex part (`corollary:continous error`, `main.tex:953–987`):
under frequent perturbation moment bounds `E[‖δ‖²] ≤ A_d² T^{-1/4}`, `E[‖δ‖⁴] ≤ A_d⁴ T^{-1/2}`,
`E[‖E^{𝒢}[δ]‖²] ≤ A_bd² T^{-1/2}`, `E[‖ε‖²] ≤ A_e²`, and `E[‖E^{ℋ}[ε]‖²] ≤ A_be² T^{-1/2}`,
perturbed SGD with `γ = c_γ / √T ≤ 1 / (3 L_{∇ℓ})` achieves the `O(T^{-1/2})` rate with
explicit horizon-independent constant `constContinuousNonconvex`. -/
theorem corollary_continuous_nonconvex
    (w₀ : WeightSpace N d_w) {c_γ : ℝ} (hcγ : 0 < c_γ) {T : ℕ} (hT : 1 ≤ T)
    (hγ : c_γ / Real.sqrt T ≤ 1 / (3 * L_dl)) {ℓStar : ℝ}
    (hℓStar : ∀ w' : WeightSpace N d_w, ℓStar ≤ populationLoss net dataDist w')
    (hδ4 : ∀ t (k : Fin (N - 1)), Integrable (fun ω ↦ ‖δ t ω (fwdIdx k)‖ ^ 4) P)
    (hε2 : ∀ t (k : Fin (N - 1)), Integrable (fun ω ↦ ‖ε t ω (bwdIdx k)‖ ^ 2) P)
    {A_d A_bd A_e A_be : ℝ}
    (hδ2_bnd : ∀ t < T, ∀ k : Fin (N - 1),
      ∫ ω, ‖δ t ω (fwdIdx k)‖ ^ 2 ∂P ≤ A_d ^ 2 * (T : ℝ) ^ (-(1 / 4 : ℝ)))
    (hδ4_bnd : ∀ t < T, ∀ k : Fin (N - 1),
      ∫ ω, ‖δ t ω (fwdIdx k)‖ ^ 4 ∂P ≤ A_d ^ 4 * (T : ℝ) ^ (-(1 / 2 : ℝ)))
    (hδb_bnd : ∀ t < T, ∀ k : Fin (N - 1),
      ∫ ω, ‖P[fun ω' ↦ δ t ω' (fwdIdx k) | 𝒢 t (fwdIdx k).castSucc] ω‖ ^ 2 ∂P ≤
        A_bd ^ 2 * (T : ℝ) ^ (-(1 / 2 : ℝ)))
    (hε2_bnd : ∀ t < T, ∀ k : Fin (N - 1), ∫ ω, ‖ε t ω (bwdIdx k)‖ ^ 2 ∂P ≤ A_e ^ 2)
    (hεb_bnd : ∀ t < T, ∀ k : Fin (N - 1),
      ∫ ω, ‖P[fun ω' ↦ ε t ω' (bwdIdx k) |
        ℋ t (OrderDual.toDual (bwdIdx k).succ)] ω‖ ^ 2 ∂P ≤
        A_be ^ 2 * (T : ℝ) ^ (-(1 / 2 : ℝ))) :
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, ‖gradient (populationLoss net dataDist)
        (pertSgdIter net (c_γ / Real.sqrt T) x δ ε w₀ t ω)‖ ^ 2 ∂P ≤
      constContinuousNonconvex N L_dl C_df C_d2f L_f L_df L_d2f σ c_γ
        (initGap net dataDist ℓStar w₀) A_d A_bd A_e A_be / Real.sqrt T := by
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hsqrt : 0 < Real.sqrt T := Real.sqrt_pos.mpr hTpos
  have hconv := convergence_nonconvex hs hop hdN hor hp (div_pos hcγ hsqrt) hγ w₀ hδ4 hε2
    (T := T) (by omega) hℓStar
  simp_rw [Finset.sum_add_distrib] at hconv
  have hTr14 : (T : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hT1 (by norm_num)
  have hTr12 : (T : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt T)⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hTpos.le]
  have hTmul : ∀ X Y : ℝ, (T : ℝ) * X * (Y * (Real.sqrt T)⁻¹) = Real.sqrt T * (X * Y) :=
    fun X Y ↦ by field_simp [hsqrt.ne']; rw [Real.sq_sqrt hTpos.le]; ring
  have hsum : ∀ {c : Fin (N - 1) → ℝ} (_ : ∀ k, 0 ≤ c k) (f : ℕ → Fin (N - 1) → ℝ) {M : ℝ}
      (_ : ∀ t < T, ∀ k, f t k ≤ M),
      ∑ t ∈ Finset.range T, ∑ k : Fin (N - 1), c k * f t k ≤
        (T : ℝ) * ((∑ k : Fin (N - 1), c k) * M) := fun {c} hc f {M} hf ↦ by
    calc ∑ t ∈ Finset.range T, ∑ k : Fin (N - 1), c k * f t k
      _ ≤ ∑ _t ∈ Finset.range T, (∑ k : Fin (N - 1), c k) * M :=
          Finset.sum_le_sum fun t ht ↦ (Finset.sum_le_sum fun k _ ↦
            mul_le_mul_of_nonneg_left (hf t (Finset.mem_range.mp ht) k) (hc k)).trans_eq
              (Finset.sum_mul _ _ _).symm
      _ = (T : ℝ) * ((∑ k : Fin (N - 1), c k) * M) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [constContinuousNonconvex_def]
  refine nonconvex_assemble hs.l_dl_pos hcγ hT1 hconv
    ((hsum (constCeDelta_nonneg N C_df L_f L_df) _ (M := A_d ^ 2) fun t ht k ↦
      (hδ2_bnd t ht k).trans (mul_le_of_le_one_right (sq_nonneg A_d) hTr14)).trans_eq
        (by rw [← sumCeDelta_def]))
    ((hsum (constCeEps_nonneg C_df) _ hε2_bnd).trans_eq (by rw [← sumCeEps_def]))
    ((hsum (constCbDelta_nonneg N C_df C_d2f L_f L_df) _ fun t ht k ↦
      hTr12 ▸ hδb_bnd t ht k).trans_eq (by rw [← sumCbDelta_def, ← mul_assoc, hTmul]))
    ((hsum (constCbDeltaTilde_nonneg N C_df C_d2f L_f L_df L_d2f) _ fun t ht k ↦
      hTr12 ▸ hδ4_bnd t ht k).trans_eq (by rw [← sumCbDeltaTilde_def, ← mul_assoc, hTmul]))
    ((hsum (constCbEps_nonneg C_df) _ fun t ht k ↦
      hTr12 ▸ hεb_bnd t ht k).trans_eq (by rw [← sumCbEps_def, ← mul_assoc, hTmul]))

/-- Corollary 1, nonconvex part from pointwise norm bounds (`main.tex:957–959`,
Eq. `continus_nonconvex`). -/
theorem corollary_continuous_nonconvex_of_norm_le
    (w₀ : WeightSpace N d_w) {c_γ : ℝ} (hcγ : 0 < c_γ) {T : ℕ} (hT : 1 ≤ T)
    (hγ : c_γ / Real.sqrt T ≤ 1 / (3 * L_dl)) {ℓStar : ℝ}
    (hℓStar : ∀ w' : WeightSpace N d_w, ℓStar ≤ populationLoss net dataDist w')
    (hδ4 : ∀ t (k : Fin (N - 1)), Integrable (fun ω ↦ ‖δ t ω (fwdIdx k)‖ ^ 4) P)
    (hε2 : ∀ t (k : Fin (N - 1)), Integrable (fun ω ↦ ‖ε t ω (bwdIdx k)‖ ^ 2) P)
    {A_d A_bd A_e A_be : ℝ}
    (hδ_norm : ∀ t < T, ∀ ω (k : Fin (N - 1)),
      ‖δ t ω (fwdIdx k)‖ ≤ A_d * (T : ℝ) ^ (-(1 / 8 : ℝ)))
    (hδb_norm : ∀ t < T, ∀ ω (k : Fin (N - 1)),
      ‖P[fun ω' ↦ δ t ω' (fwdIdx k) | 𝒢 t (fwdIdx k).castSucc] ω‖ ≤
        A_bd * (T : ℝ) ^ (-(1 / 4 : ℝ)))
    (hε_norm : ∀ t < T, ∀ ω (k : Fin (N - 1)), ‖ε t ω (bwdIdx k)‖ ≤ A_e)
    (hεb_norm : ∀ t < T, ∀ ω (k : Fin (N - 1)),
      ‖P[fun ω' ↦ ε t ω' (bwdIdx k) |
        ℋ t (OrderDual.toDual (bwdIdx k).succ)] ω‖ ≤
        A_be * (T : ℝ) ^ (-(1 / 4 : ℝ))) :
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, ‖gradient (populationLoss net dataDist)
        (pertSgdIter net (c_γ / Real.sqrt T) x δ ε w₀ t ω)‖ ^ 2 ∂P ≤
      constContinuousNonconvex N L_dl C_df C_d2f L_f L_df L_d2f σ c_γ
        (initGap net dataDist ℓStar w₀) A_d A_bd A_e A_be / Real.sqrt T := by
  have hTnn : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have hδ2 := fun t k ↦ integrable_norm_sq_of_integrable_norm_pow_four (hδ4 t k)
  have hfilt := hp.toHasPassFiltrations hop.contDiff_one
    (continuous_regGrad_of_oracle hs hop hdN hor) (c_γ / Real.sqrt T) w₀
  have hp2 : ((T : ℝ) ^ (-(1 / 8 : ℝ))) ^ 2 = (T : ℝ) ^ (-(1 / 4 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hTnn]; norm_num
  have hp4 : ((T : ℝ) ^ (-(1 / 8 : ℝ))) ^ 4 = (T : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hTnn]; norm_num
  have hpb : ((T : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2 = (T : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hTnn]; norm_num
  exact corollary_continuous_nonconvex hs hop hdN hor hp w₀ hcγ hT hγ hℓStar hδ4 hε2
    (fun t ht k ↦ (integral_norm_sq_le_of_norm_le (hδ2 t k) (fun ω ↦ hδ_norm t ht ω k)).trans_eq
      (by rw [mul_pow, hp2]))
    (fun t ht k ↦ (integral_norm_pow_four_le_of_norm_le (hδ4 t k)
      (fun ω ↦ hδ_norm t ht ω k)).trans_eq (by rw [mul_pow, hp4]))
    (fun t ht k ↦ (integral_norm_sq_le_of_norm_le
      (integrable_norm_condExp_sq (hfilt.𝒢_le t _) (hδ2 t k))
      (fun ω ↦ hδb_norm t ht ω k)).trans_eq (by rw [mul_pow, hpb]))
    (fun t ht k ↦ integral_norm_sq_le_of_norm_le (hε2 t k) (fun ω ↦ hε_norm t ht ω k))
    (fun t ht k ↦ (integral_norm_sq_le_of_norm_le
      (integrable_norm_condExp_sq (hfilt.ℋ_le t _) (hε2 t k))
      (fun ω ↦ hεb_norm t ht ω k)).trans_eq (by rw [mul_pow, hpb]))

/-- Corollary 1, PL part (`corollary:continous error`, `main.tex:960–1011`):
under `HasPLCondition`, `T ≥ 2`, `γ = (3 / μ) * (ln T / T) ≤ 1 / (3 L_{∇ℓ})`, and frequent
moment bounds, perturbed SGD achieves `E[ℓ(w^(T)) - ℓ*] ≤ constContinuousPL ... * (ln T / T)`,
using the repaired geometric-sum bound `sum_range_one_sub_pow_sub_le`. -/
theorem corollary_continuous_pl {μ ℓStar : ℝ} (hpl : HasPLCondition net dataDist μ ℓStar)
    (w₀ : WeightSpace N d_w) {T : ℕ} (hT : 2 ≤ T)
    (hγ : (3 / μ) * (Real.log T / T) ≤ 1 / (3 * L_dl))
    (hδ4 : ∀ t (k : Fin (N - 1)), Integrable (fun ω ↦ ‖δ t ω (fwdIdx k)‖ ^ 4) P)
    (hε2 : ∀ t (k : Fin (N - 1)), Integrable (fun ω ↦ ‖ε t ω (bwdIdx k)‖ ^ 2) P)
    {A_d A_bd A_e A_be : ℝ}
    (hδ2_bnd : ∀ t < T, ∀ k : Fin (N - 1),
      ∫ ω, ‖δ t ω (fwdIdx k)‖ ^ 2 ∂P ≤ A_d ^ 2 * (Real.log T / T) ^ (1 / 2 : ℝ))
    (hδ4_bnd : ∀ t < T, ∀ k : Fin (N - 1),
      ∫ ω, ‖δ t ω (fwdIdx k)‖ ^ 4 ∂P ≤ A_d ^ 4 * (Real.log T / T))
    (hδb_bnd : ∀ t < T, ∀ k : Fin (N - 1),
      ∫ ω, ‖P[fun ω' ↦ δ t ω' (fwdIdx k) | 𝒢 t (fwdIdx k).castSucc] ω‖ ^ 2 ∂P ≤
        A_bd ^ 2 * (Real.log T / T))
    (hε2_bnd : ∀ t < T, ∀ k : Fin (N - 1), ∫ ω, ‖ε t ω (bwdIdx k)‖ ^ 2 ∂P ≤ A_e ^ 2)
    (hεb_bnd : ∀ t < T, ∀ k : Fin (N - 1),
      ∫ ω, ‖P[fun ω' ↦ ε t ω' (bwdIdx k) |
        ℋ t (OrderDual.toDual (bwdIdx k).succ)] ω‖ ^ 2 ∂P ≤
        A_be ^ 2 * (Real.log T / T)) :
    ∫ ω, (populationLoss net dataDist
      (pertSgdIter net ((3 / μ) * (Real.log T / T)) x δ ε w₀ T ω) - ℓStar) ∂P ≤
      constContinuousPL N L_dl C_df C_d2f L_f L_df L_d2f σ μ
        (initGap net dataDist ℓStar w₀) A_d A_bd A_e A_be * (Real.log T / T) := by
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  let a : ℝ := Real.log T / T
  have ha0 : 0 < a := log_div_pos_of_two_le hT
  have ha1 : a ≤ 1 := log_div_le_one hTpos
  have hgap : 0 ≤ initGap net dataDist ℓStar w₀ := by
    rw [initGap_def]; exact sub_nonneg.mpr (hpl.le_apply w₀)
  rcases hs.le_of_hasPLCondition hpl with hconst | hμL
  · rw [convergence_pl_eq_const hconst]
    exact mul_nonneg (constContinuousPL_nonneg hs.l_dl_pos.le hpl.mu_pos hgap) ha0.le
  · have hγ0 : 0 < (3 / μ) * a := mul_pos (div_pos (by norm_num) hpl.mu_pos) ha0
    have hconv := convergence_pl hs hop hdN hor hp hpl hμL hγ0 hγ w₀ hδ4 hε2 T
    have h1ma : 1 - μ * ((3 / μ) * a) / 3 = 1 - a := by field_simp [hpl.mu_pos.ne']
    have ha12 : a ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one ha0.le ha1 (by norm_num)
    simp_rw [mul_add, Finset.sum_add_distrib] at hconv
    rw [constContinuousPL_def]
    refine pl_assemble hT hs.l_dl_pos hpl.mu_pos hgap hconv ?_ ?_ ?_ ?_ ?_
    · rw [h1ma]; exact (sum_range_geom_le_of_le ha0 ha1 (constCeDelta_nonneg N C_df L_f L_df) _
        (sq_nonneg A_d) fun t ht k ↦ (hδ2_bnd t ht k).trans (by nlinarith [sq_nonneg A_d])).trans_eq
        (by rw [← sumCeDelta_def])
    · rw [h1ma]; exact (sum_range_geom_le_of_le ha0 ha1 (constCeEps_nonneg C_df) _
        (sq_nonneg A_e) hε2_bnd).trans_eq (by rw [← sumCeEps_def])
    · rw [h1ma]; exact (sum_range_geom_le_of_le ha0 ha1
        (constCbDelta_nonneg N C_df C_d2f L_f L_df) _ (mul_nonneg (sq_nonneg A_bd) ha0.le)
        hδb_bnd).trans_eq (by rw [← sumCbDelta_def]; field_simp [ha0.ne'])
    · rw [h1ma]; exact (sum_range_geom_le_of_le ha0 ha1
        (constCbDeltaTilde_nonneg N C_df C_d2f L_f L_df L_d2f) _
        (mul_nonneg (by positivity) ha0.le) hδ4_bnd).trans_eq
        (by rw [← sumCbDeltaTilde_def]; field_simp [ha0.ne'])
    · rw [h1ma]; exact (sum_range_geom_le_of_le ha0 ha1 (constCbEps_nonneg C_df) _
        (mul_nonneg (sq_nonneg A_be) ha0.le) hεb_bnd).trans_eq
        (by rw [← sumCbEps_def]; field_simp [ha0.ne'])

/-- Corollary 1, PL part from pointwise norm bounds (`main.tex:961–967`, Eq. `continus_pl`). -/
theorem corollary_continuous_pl_of_norm_le {μ ℓStar : ℝ} (hpl : HasPLCondition net dataDist μ ℓStar)
    (w₀ : WeightSpace N d_w) {T : ℕ} (hT : 2 ≤ T)
    (hγ : (3 / μ) * (Real.log T / T) ≤ 1 / (3 * L_dl))
    (hδ4 : ∀ t (k : Fin (N - 1)), Integrable (fun ω ↦ ‖δ t ω (fwdIdx k)‖ ^ 4) P)
    (hε2 : ∀ t (k : Fin (N - 1)), Integrable (fun ω ↦ ‖ε t ω (bwdIdx k)‖ ^ 2) P)
    {A_d A_bd A_e A_be : ℝ}
    (hδ_norm : ∀ t < T, ∀ ω (k : Fin (N - 1)),
      ‖δ t ω (fwdIdx k)‖ ≤ A_d * (Real.log T / T) ^ (1 / 4 : ℝ))
    (hδb_norm : ∀ t < T, ∀ ω (k : Fin (N - 1)),
      ‖P[fun ω' ↦ δ t ω' (fwdIdx k) | 𝒢 t (fwdIdx k).castSucc] ω‖ ≤
        A_bd * (Real.log T / T) ^ (1 / 2 : ℝ))
    (hε_norm : ∀ t < T, ∀ ω (k : Fin (N - 1)), ‖ε t ω (bwdIdx k)‖ ≤ A_e)
    (hεb_norm : ∀ t < T, ∀ ω (k : Fin (N - 1)),
      ‖P[fun ω' ↦ ε t ω' (bwdIdx k) |
        ℋ t (OrderDual.toDual (bwdIdx k).succ)] ω‖ ≤
        A_be * (Real.log T / T) ^ (1 / 2 : ℝ)) :
    ∫ ω, (populationLoss net dataDist
      (pertSgdIter net ((3 / μ) * (Real.log T / T)) x δ ε w₀ T ω) - ℓStar) ∂P ≤
      constContinuousPL N L_dl C_df C_d2f L_f L_df L_d2f σ μ
        (initGap net dataDist ℓStar w₀) A_d A_bd A_e A_be * (Real.log T / T) := by
  have ha0 : 0 ≤ Real.log T / T := (log_div_pos_of_two_le hT).le
  have hδ2 := fun t k ↦ integrable_norm_sq_of_integrable_norm_pow_four (hδ4 t k)
  have hfilt := hp.toHasPassFiltrations hop.contDiff_one
    (continuous_regGrad_of_oracle hs hop hdN hor) ((3 / μ) * (Real.log T / T)) w₀
  have hp2 : ((Real.log T / T) ^ (1 / 4 : ℝ)) ^ 2 = (Real.log T / T) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha0]; norm_num
  have hp4 : ((Real.log T / T) ^ (1 / 4 : ℝ)) ^ 4 = Real.log T / T := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha0]; norm_num
  have hpb : ((Real.log T / T) ^ (1 / 2 : ℝ)) ^ 2 = Real.log T / T := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha0]; norm_num
  exact corollary_continuous_pl hs hop hdN hor hp hpl w₀ hT hγ hδ4 hε2
    (fun t ht k ↦ (integral_norm_sq_le_of_norm_le (hδ2 t k) (fun ω ↦ hδ_norm t ht ω k)).trans_eq
      (by rw [mul_pow, hp2]))
    (fun t ht k ↦ (integral_norm_pow_four_le_of_norm_le (hδ4 t k)
      (fun ω ↦ hδ_norm t ht ω k)).trans_eq (by rw [mul_pow, hp4]))
    (fun t ht k ↦ (integral_norm_sq_le_of_norm_le
      (integrable_norm_condExp_sq (hfilt.𝒢_le t _) (hδ2 t k))
      (fun ω ↦ hδb_norm t ht ω k)).trans_eq (by rw [mul_pow, hpb]))
    (fun t ht k ↦ integral_norm_sq_le_of_norm_le (hε2 t k) (fun ω ↦ hε_norm t ht ω k))
    (fun t ht k ↦ (integral_norm_sq_le_of_norm_le
      (integrable_norm_condExp_sq (hfilt.ℋ_le t _) (hε2 t k))
      (fun ω ↦ hεb_norm t ht ω k)).trans_eq (by rw [mul_pow, hpb]))

/-! ### Section 6.2: Intermittent Perturbations (Corollaries 2–4 & Table 1,
`main.tex:1032–1151`) -/

/-- Corollary 2 (`corollary:spike_unbiased_nonconvex`, `main.tex:1038–1054`, Table 1 row 1):
with zero conditional bias, `O(1)` moments on active sets `S_δ, S_ε`, and budgets
`Q_δ = |S_δ| ≤ C_Q_d √T`, `Q_ε = |S_ε| ≤ C_Q_e T`, perturbed SGD achieves `O(T^{-1/2})`. -/
theorem corollary_spike_unbiased_nonconvex
    (w₀ : WeightSpace N d_w) {c_γ : ℝ} (hcγ : 0 < c_γ) {T : ℕ} (hT : 1 ≤ T)
    (hγ : c_γ / Real.sqrt T ≤ 1 / (3 * L_dl)) {ℓStar : ℝ}
    (hℓStar : ∀ w' : WeightSpace N d_w, ℓStar ≤ populationLoss net dataDist w')
    (hδ4 : ∀ t (k : Fin (N - 1)), Integrable (fun ω ↦ ‖δ t ω (fwdIdx k)‖ ^ 4) P)
    (hε2 : ∀ t (k : Fin (N - 1)), Integrable (fun ω ↦ ‖ε t ω (bwdIdx k)‖ ^ 2) P)
    (S_δ S_ε : Finset (ℕ × Fin (N - 1)))
    (hS_δ : S_δ ⊆ Finset.range T ×ˢ Finset.univ) (hS_ε : S_ε ⊆ Finset.range T ×ˢ Finset.univ)
    (hδ_unb : ∀ t < T, ∀ k : Fin (N - 1),
      P[fun ω' ↦ δ t ω' (fwdIdx k) | 𝒢 t (fwdIdx k).castSucc] =ᵐ[P] 0)
    (hε_unb : ∀ t < T, ∀ k : Fin (N - 1),
      P[fun ω' ↦ ε t ω' (bwdIdx k) | ℋ t (OrderDual.toDual (bwdIdx k).succ)] =ᵐ[P] 0)
    (hδ_zero : ∀ t < T, ∀ k : Fin (N - 1), (t, k) ∉ S_δ → (fun ω ↦ δ t ω (fwdIdx k)) =ᵐ[P] 0)
    (hε_zero : ∀ t < T, ∀ k : Fin (N - 1), (t, k) ∉ S_ε → (fun ω ↦ ε t ω (bwdIdx k)) =ᵐ[P] 0)
    {M_d2 M_d4 M_e2 C_Q_d C_Q_e : ℝ} (hMd2 : 0 ≤ M_d2) (hMd4 : 0 ≤ M_d4) (hMe2 : 0 ≤ M_e2)
    (hδ2_bnd : ∀ p ∈ S_δ, ∫ ω, ‖δ p.1 ω (fwdIdx p.2)‖ ^ 2 ∂P ≤ M_d2)
    (hδ4_bnd : ∀ p ∈ S_δ, ∫ ω, ‖δ p.1 ω (fwdIdx p.2)‖ ^ 4 ∂P ≤ M_d4)
    (hε2_bnd : ∀ p ∈ S_ε, ∫ ω, ‖ε p.1 ω (bwdIdx p.2)‖ ^ 2 ∂P ≤ M_e2)
    (hQ_d : (S_δ.card : ℝ) ≤ C_Q_d * Real.sqrt T) (hQ_e : (S_ε.card : ℝ) ≤ C_Q_e * (T : ℝ)) :
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, ‖gradient (populationLoss net dataDist)
        (pertSgdIter net (c_γ / Real.sqrt T) x δ ε w₀ t ω)‖ ^ 2 ∂P ≤
      constSpikeUnbiasedNonconvex N L_dl C_df C_d2f L_f L_df L_d2f σ c_γ
        (initGap net dataDist ℓStar w₀) M_d2 M_d4 M_e2 C_Q_d C_Q_e / Real.sqrt T := by
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hsqrt : 0 < Real.sqrt T := Real.sqrt_pos.mpr hTpos
  have hsqrt_le : Real.sqrt T ≤ T := by nlinarith [Real.sq_sqrt hTpos.le, Real.sqrt_nonneg T]
  have hQd_nn : 0 ≤ C_Q_d := nonneg_of_mul_nonneg_left
    ((Nat.cast_nonneg S_δ.card).trans hQ_d) hsqrt
  have hconv := convergence_nonconvex hs hop hdN hor hp (div_pos hcγ hsqrt) hγ w₀ hδ4 hε2
    (T := T) (by omega) hℓStar
  simp_rw [Finset.sum_add_distrib] at hconv
  refine (nonconvex_assemble hs.l_dl_pos hcγ hT1 hconv
    (cVd := C_Q_d * sumCeDelta N C_df L_f L_df * M_d2) (cVe := C_Q_e * sumCeEps N C_df * M_e2)
    (cBd := 0) (cBd4 := C_Q_d * sumCbDeltaTilde N C_df C_d2f L_f L_df L_d2f * M_d4) (cBe := 0)
    ((sum_range_unweighted_le_of_budget hS_δ (constCeDelta_nonneg N C_df L_f L_df)
      (fun t k ↦ ∫ ω, ‖δ t ω (fwdIdx k)‖ ^ 2 ∂P)
      (fun _ _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (fun t ht k hk ↦ integral_norm_sq_eq_zero_of_ae_zero (hδ_zero t ht k hk)) hMd2 hδ2_bnd
      (hQ_d.trans (mul_le_mul_of_nonneg_left hsqrt_le hQd_nn))).trans_eq
        (by rw [← sumCeDelta_def]; ring))
    ((sum_range_unweighted_le_of_budget hS_ε (constCeEps_nonneg C_df)
      (fun t k ↦ ∫ ω, ‖ε t ω (bwdIdx k)‖ ^ 2 ∂P)
      (fun _ _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (fun t ht k hk ↦ integral_norm_sq_eq_zero_of_ae_zero (hε_zero t ht k hk)) hMe2 hε2_bnd
      hQ_e).trans_eq (by rw [← sumCeEps_def]; ring))
    (le_of_eq <| (Finset.sum_eq_zero fun t ht ↦ Finset.sum_eq_zero fun k _ ↦ by
      rw [integral_norm_sq_eq_zero_of_ae_zero (hδ_unb t (Finset.mem_range.mp ht) k),
        mul_zero]).trans (mul_zero _).symm)
    ((sum_range_unweighted_le_of_budget hS_δ
      (constCbDeltaTilde_nonneg N C_df C_d2f L_f L_df L_d2f)
      (fun t k ↦ ∫ ω, ‖δ t ω (fwdIdx k)‖ ^ 4 ∂P)
      (fun _ _ _ ↦ integral_nonneg fun _ ↦ by positivity)
      (fun t ht k hk ↦ integral_norm_pow_four_eq_zero_of_ae_zero (hδ_zero t ht k hk))
      hMd4 hδ4_bnd hQ_d).trans_eq (by rw [← sumCbDeltaTilde_def]; ring))
    (le_of_eq <| (Finset.sum_eq_zero fun t ht ↦ Finset.sum_eq_zero fun k _ ↦ by
      rw [integral_norm_sq_eq_zero_of_ae_zero (hε_unb t (Finset.mem_range.mp ht) k),
        mul_zero]).trans (mul_zero _).symm)).trans_eq
    (by rw [constSpikeUnbiasedNonconvex_def]; ring)

/-- Corollary 3 (`corollary:spike_unbiased_pl`, `main.tex:1058–1086`, Table 1 row 3):
under `HasPLCondition`, `T ≥ 2`, `γ = (3 / μ) * (ln T / T) ≤ 1 / (3 L_{∇ℓ})`, zero conditional
bias, `O(1)` moments on active sets `S_δ, S_ε ⊆ Finset.range T ×ˢ Finset.univ` (automatically
`Q_ε = |S_ε| ≤ (N - 1) T` via `card_subset_range_univ_le`), and `Q_δ = |S_δ| ≤ C_Q_d`, perturbed
SGD preserves the `O(T⁻¹ ln T)` convergence rate. -/
theorem corollary_spike_unbiased_pl {μ ℓStar : ℝ} (hpl : HasPLCondition net dataDist μ ℓStar)
    (w₀ : WeightSpace N d_w) {T : ℕ} (hT : 2 ≤ T)
    (hγ : (3 / μ) * (Real.log T / T) ≤ 1 / (3 * L_dl))
    (hδ4 : ∀ t (k : Fin (N - 1)), Integrable (fun ω ↦ ‖δ t ω (fwdIdx k)‖ ^ 4) P)
    (hε2 : ∀ t (k : Fin (N - 1)), Integrable (fun ω ↦ ‖ε t ω (bwdIdx k)‖ ^ 2) P)
    (S_δ S_ε : Finset (ℕ × Fin (N - 1)))
    (hS_δ : S_δ ⊆ Finset.range T ×ˢ Finset.univ) (hS_ε : S_ε ⊆ Finset.range T ×ˢ Finset.univ)
    (hδ_unb : ∀ t < T, ∀ k : Fin (N - 1),
      P[fun ω' ↦ δ t ω' (fwdIdx k) | 𝒢 t (fwdIdx k).castSucc] =ᵐ[P] 0)
    (hε_unb : ∀ t < T, ∀ k : Fin (N - 1),
      P[fun ω' ↦ ε t ω' (bwdIdx k) | ℋ t (OrderDual.toDual (bwdIdx k).succ)] =ᵐ[P] 0)
    (hδ_zero : ∀ t < T, ∀ k : Fin (N - 1), (t, k) ∉ S_δ → (fun ω ↦ δ t ω (fwdIdx k)) =ᵐ[P] 0)
    (hε_zero : ∀ t < T, ∀ k : Fin (N - 1), (t, k) ∉ S_ε → (fun ω ↦ ε t ω (bwdIdx k)) =ᵐ[P] 0)
    {M_d2 M_d4 M_e2 C_Q_d : ℝ} (hMd2 : 0 ≤ M_d2) (hMd4 : 0 ≤ M_d4) (hMe2 : 0 ≤ M_e2)
    (hδ2_bnd : ∀ p ∈ S_δ, ∫ ω, ‖δ p.1 ω (fwdIdx p.2)‖ ^ 2 ∂P ≤ M_d2)
    (hδ4_bnd : ∀ p ∈ S_δ, ∫ ω, ‖δ p.1 ω (fwdIdx p.2)‖ ^ 4 ∂P ≤ M_d4)
    (hε2_bnd : ∀ p ∈ S_ε, ∫ ω, ‖ε p.1 ω (bwdIdx p.2)‖ ^ 2 ∂P ≤ M_e2)
    (hQ_d : (S_δ.card : ℝ) ≤ C_Q_d) :
    ∫ ω, (populationLoss net dataDist
      (pertSgdIter net ((3 / μ) * (Real.log T / T)) x δ ε w₀ T ω) - ℓStar) ∂P ≤
      constSpikeUnbiasedPL N L_dl C_df C_d2f L_f L_df L_d2f σ μ
        (initGap net dataDist ℓStar w₀) M_d2 M_d4 M_e2 C_Q_d * (Real.log T / T) := by
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  let a : ℝ := Real.log T / T
  have ha0 : 0 < a := log_div_pos_of_two_le hT
  have ha1 : a ≤ 1 := log_div_le_one hTpos
  have ha_inv : 1 ≤ a⁻¹ := (one_le_inv₀ ha0).mpr ha1
  have hQd_nn : 0 ≤ C_Q_d := (Nat.cast_nonneg S_δ.card).trans hQ_d
  have hgap : 0 ≤ initGap net dataDist ℓStar w₀ := by
    rw [initGap_def]; exact sub_nonneg.mpr (hpl.le_apply w₀)
  rcases hs.le_of_hasPLCondition hpl with hconst | hμL
  · rw [convergence_pl_eq_const hconst]
    exact mul_nonneg (constSpikeUnbiasedPL_nonneg hs.l_dl_pos.le hpl.mu_pos hgap
      hMd2 hMd4 hMe2 hQd_nn) ha0.le
  · have hγ0 : 0 < (3 / μ) * a := mul_pos (div_pos (by norm_num) hpl.mu_pos) ha0
    have hconv := convergence_pl hs hop hdN hor hp hpl hμL hγ0 hγ w₀ hδ4 hε2 T
    have h1ma : 1 - μ * ((3 / μ) * a) / 3 = 1 - a := by field_simp [hpl.mu_pos.ne']
    have hw_bnd : ∀ t < T, 0 ≤ (1 - a) ^ (T - t) ∧ (1 - a) ^ (T - t) ≤ 1 := fun _ _ ↦
      ⟨pow_nonneg (sub_nonneg.mpr ha1) _, pow_le_one₀ (sub_nonneg.mpr ha1) (by linarith)⟩
    simp_rw [mul_add, Finset.sum_add_distrib] at hconv
    refine (pl_assemble hT hs.l_dl_pos hpl.mu_pos hgap hconv
      (cVd := C_Q_d * sumCeDelta N C_df L_f L_df * M_d2) (cVe := sumCeEps N C_df * M_e2)
      (cBd := 0) (cBd4 := C_Q_d * sumCbDeltaTilde N C_df C_d2f L_f L_df L_d2f * M_d4) (cBe := 0)
      (by
        rw [h1ma]
        have h := sum_range_weighted_le_of_subset hS_δ (constCeDelta_nonneg N C_df L_f L_df)
          (fun t ↦ (1 - a) ^ (T - t)) hw_bnd (fun t k ↦ ∫ ω, ‖δ t ω (fwdIdx k)‖ ^ 2 ∂P)
          (fun _ _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
          (fun t ht k hk ↦ integral_norm_sq_eq_zero_of_ae_zero (hδ_zero t ht k hk)) hδ2_bnd
        rw [← sumCeDelta_def] at h
        have hc : 0 ≤ C_Q_d * sumCeDelta N C_df L_f L_df * M_d2 := by
          have := sumCeDelta_nonneg N C_df L_f L_df; positivity
        exact ((h.trans (mul_le_mul_of_nonneg_right hQ_d
          (mul_nonneg (sumCeDelta_nonneg N C_df L_f L_df) hMd2))).trans_eq (by ring)).trans
          ((one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right ha_inv hc)))
      (by
        rw [h1ma, sum_range_weighted_eq_product, ← Finset.sum_subset hS_ε fun p hp hpS ↦ by
          have ht := Finset.mem_range.mp (Finset.mem_product.mp hp).1
          simp [integral_norm_sq_eq_zero_of_ae_zero (hε_zero p.1 ht p.2 hpS)]]
        calc ∑ p ∈ S_ε, (1 - a) ^ (T - p.1) *
              (constCeEps C_df p.2 * ∫ ω, ‖ε p.1 ω (bwdIdx p.2)‖ ^ 2 ∂P)
          _ ≤ ∑ p ∈ S_ε, (1 - a) ^ (T - p.1) * (constCeEps C_df p.2 * M_e2) :=
              Finset.sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (hε2_bnd p hp) (constCeEps_nonneg C_df p.2))
                (pow_nonneg (sub_nonneg.mpr ha1) _)
          _ ≤ ∑ p ∈ Finset.range T ×ˢ (Finset.univ : Finset (Fin (N - 1))),
                (1 - a) ^ (T - p.1) * (constCeEps C_df p.2 * M_e2) :=
              Finset.sum_le_sum_of_subset_of_nonneg hS_ε fun p _ _ ↦
                mul_nonneg (pow_nonneg (sub_nonneg.mpr ha1) _)
                  (mul_nonneg (constCeEps_nonneg C_df p.2) hMe2)
          _ = (∑ t ∈ Finset.range T, (1 - a) ^ (T - t)) * (sumCeEps N C_df * M_e2) := by
              rw [Finset.sum_product (s := Finset.range T) (t := Finset.univ), Finset.sum_mul]
              refine Finset.sum_congr rfl fun t _ ↦ ?_
              dsimp only; rw [← Finset.mul_sum, sumCeEps_def, Finset.sum_mul]
          _ ≤ a⁻¹ * (sumCeEps N C_df * M_e2) :=
              mul_le_mul_of_nonneg_right (sum_range_one_sub_pow_sub_le ha0 ha1 T)
                (mul_nonneg (sumCeEps_nonneg N C_df) hMe2))
      (le_of_eq <| Finset.sum_eq_zero fun t ht ↦ by
        rw [Finset.sum_eq_zero fun k _ ↦ by
          rw [integral_norm_sq_eq_zero_of_ae_zero (hδ_unb t (Finset.mem_range.mp ht) k), mul_zero],
          mul_zero])
      (by
        rw [h1ma]
        have h := sum_range_weighted_le_of_subset hS_δ
          (constCbDeltaTilde_nonneg N C_df C_d2f L_f L_df L_d2f) (fun t ↦ (1 - a) ^ (T - t))
          hw_bnd (fun t k ↦ ∫ ω, ‖δ t ω (fwdIdx k)‖ ^ 4 ∂P)
          (fun _ _ _ ↦ integral_nonneg fun _ ↦ by positivity)
          (fun t ht k hk ↦ integral_norm_pow_four_eq_zero_of_ae_zero (hδ_zero t ht k hk)) hδ4_bnd
        rw [← sumCbDeltaTilde_def] at h
        exact (h.trans (mul_le_mul_of_nonneg_right hQ_d
          (mul_nonneg (sumCbDeltaTilde_nonneg N C_df C_d2f L_f L_df L_d2f) hMd4))).trans_eq
          (by ring))
      (le_of_eq <| Finset.sum_eq_zero fun t ht ↦ by
        rw [Finset.sum_eq_zero fun k _ ↦ by
          rw [integral_norm_sq_eq_zero_of_ae_zero (hε_unb t (Finset.mem_range.mp ht) k), mul_zero],
          mul_zero])).trans_eq (by rw [constSpikeUnbiasedPL_def]; ring)

/-- Corollary 4, nonconvex part (`corollary:spike_biased`, `main.tex:1089–1104`, Table 1 row 2):
without zero-mean assumptions, under `O(1)` moments on active sets `S_δ, S_ε` with budgets
`Q_δ ≤ C_Q_d √T` and `Q_ε ≤ C_Q_e √T`, perturbed SGD preserves the `O(T^{-1/2})` rate. -/
theorem corollary_spike_biased_nonconvex
    (w₀ : WeightSpace N d_w) {c_γ : ℝ} (hcγ : 0 < c_γ) {T : ℕ} (hT : 1 ≤ T)
    (hγ : c_γ / Real.sqrt T ≤ 1 / (3 * L_dl)) {ℓStar : ℝ}
    (hℓStar : ∀ w' : WeightSpace N d_w, ℓStar ≤ populationLoss net dataDist w')
    (hδ4 : ∀ t (k : Fin (N - 1)), Integrable (fun ω ↦ ‖δ t ω (fwdIdx k)‖ ^ 4) P)
    (hε2 : ∀ t (k : Fin (N - 1)), Integrable (fun ω ↦ ‖ε t ω (bwdIdx k)‖ ^ 2) P)
    (S_δ S_ε : Finset (ℕ × Fin (N - 1)))
    (hS_δ : S_δ ⊆ Finset.range T ×ˢ Finset.univ) (hS_ε : S_ε ⊆ Finset.range T ×ˢ Finset.univ)
    (hδ_zero : ∀ t < T, ∀ k : Fin (N - 1), (t, k) ∉ S_δ → (fun ω ↦ δ t ω (fwdIdx k)) =ᵐ[P] 0)
    (hε_zero : ∀ t < T, ∀ k : Fin (N - 1), (t, k) ∉ S_ε → (fun ω ↦ ε t ω (bwdIdx k)) =ᵐ[P] 0)
    {M_d2 M_d4 M_db2 M_e2 M_eb2 C_Q_d C_Q_e : ℝ} (hMd2 : 0 ≤ M_d2) (hMd4 : 0 ≤ M_d4)
    (hMdb2 : 0 ≤ M_db2) (hMe2 : 0 ≤ M_e2) (hMeb2 : 0 ≤ M_eb2)
    (hδ2_bnd : ∀ p ∈ S_δ, ∫ ω, ‖δ p.1 ω (fwdIdx p.2)‖ ^ 2 ∂P ≤ M_d2)
    (hδ4_bnd : ∀ p ∈ S_δ, ∫ ω, ‖δ p.1 ω (fwdIdx p.2)‖ ^ 4 ∂P ≤ M_d4)
    (hδb_bnd : ∀ p ∈ S_δ,
      ∫ ω, ‖P[fun ω' ↦ δ p.1 ω' (fwdIdx p.2) | 𝒢 p.1 (fwdIdx p.2).castSucc] ω‖ ^ 2 ∂P ≤ M_db2)
    (hε2_bnd : ∀ p ∈ S_ε, ∫ ω, ‖ε p.1 ω (bwdIdx p.2)‖ ^ 2 ∂P ≤ M_e2)
    (hεb_bnd : ∀ p ∈ S_ε,
      ∫ ω, ‖P[fun ω' ↦ ε p.1 ω' (bwdIdx p.2) |
        ℋ p.1 (OrderDual.toDual (bwdIdx p.2).succ)] ω‖ ^ 2 ∂P ≤ M_eb2)
    (hQ_d : (S_δ.card : ℝ) ≤ C_Q_d * Real.sqrt T) (hQ_e : (S_ε.card : ℝ) ≤ C_Q_e * Real.sqrt T) :
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, ‖gradient (populationLoss net dataDist)
        (pertSgdIter net (c_γ / Real.sqrt T) x δ ε w₀ t ω)‖ ^ 2 ∂P ≤
      constSpikeBiasedNonconvex N L_dl C_df C_d2f L_f L_df L_d2f σ c_γ
        (initGap net dataDist ℓStar w₀) M_d2 M_d4 M_db2 M_e2 M_eb2 C_Q_d C_Q_e / Real.sqrt T := by
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hsqrt : 0 < Real.sqrt T := Real.sqrt_pos.mpr hTpos
  have hsqrt_le : Real.sqrt T ≤ T := by nlinarith [Real.sq_sqrt hTpos.le, Real.sqrt_nonneg T]
  have hQd_nn : 0 ≤ C_Q_d := nonneg_of_mul_nonneg_left
    ((Nat.cast_nonneg S_δ.card).trans hQ_d) hsqrt
  have hQe_nn : 0 ≤ C_Q_e := nonneg_of_mul_nonneg_left
    ((Nat.cast_nonneg S_ε.card).trans hQ_e) hsqrt
  have hconv := convergence_nonconvex hs hop hdN hor hp (div_pos hcγ hsqrt) hγ w₀ hδ4 hε2
    (T := T) (by omega) hℓStar
  simp_rw [Finset.sum_add_distrib] at hconv
  refine (nonconvex_assemble hs.l_dl_pos hcγ hT1 hconv
    (cVd := C_Q_d * sumCeDelta N C_df L_f L_df * M_d2) (cVe := C_Q_e * sumCeEps N C_df * M_e2)
    (cBd := C_Q_d * sumCbDelta N C_df C_d2f L_f L_df * M_db2)
    (cBd4 := C_Q_d * sumCbDeltaTilde N C_df C_d2f L_f L_df L_d2f * M_d4)
    (cBe := C_Q_e * sumCbEps N C_df * M_eb2)
    ((sum_range_unweighted_le_of_budget hS_δ (constCeDelta_nonneg N C_df L_f L_df)
      (fun t k ↦ ∫ ω, ‖δ t ω (fwdIdx k)‖ ^ 2 ∂P)
      (fun _ _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (fun t ht k hk ↦ integral_norm_sq_eq_zero_of_ae_zero (hδ_zero t ht k hk)) hMd2 hδ2_bnd
      (hQ_d.trans (mul_le_mul_of_nonneg_left hsqrt_le hQd_nn))).trans_eq
        (by rw [← sumCeDelta_def]; ring))
    ((sum_range_unweighted_le_of_budget hS_ε (constCeEps_nonneg C_df)
      (fun t k ↦ ∫ ω, ‖ε t ω (bwdIdx k)‖ ^ 2 ∂P)
      (fun _ _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (fun t ht k hk ↦ integral_norm_sq_eq_zero_of_ae_zero (hε_zero t ht k hk)) hMe2 hε2_bnd
      (hQ_e.trans (mul_le_mul_of_nonneg_left hsqrt_le hQe_nn))).trans_eq
        (by rw [← sumCeEps_def]; ring))
    ((sum_range_unweighted_le_of_budget hS_δ (constCbDelta_nonneg N C_df C_d2f L_f L_df)
      (fun t k ↦ ∫ ω, ‖P[fun ω' ↦ δ t ω' (fwdIdx k) | 𝒢 t (fwdIdx k).castSucc] ω‖ ^ 2 ∂P)
      (fun _ _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (fun t ht k hk ↦ integral_norm_condExp_sq_eq_zero_of_ae_zero (hδ_zero t ht k hk))
      hMdb2 hδb_bnd hQ_d).trans_eq (by rw [← sumCbDelta_def]; ring))
    ((sum_range_unweighted_le_of_budget hS_δ
      (constCbDeltaTilde_nonneg N C_df C_d2f L_f L_df L_d2f)
      (fun t k ↦ ∫ ω, ‖δ t ω (fwdIdx k)‖ ^ 4 ∂P)
      (fun _ _ _ ↦ integral_nonneg fun _ ↦ by positivity)
      (fun t ht k hk ↦ integral_norm_pow_four_eq_zero_of_ae_zero (hδ_zero t ht k hk))
      hMd4 hδ4_bnd hQ_d).trans_eq (by rw [← sumCbDeltaTilde_def]; ring))
    ((sum_range_unweighted_le_of_budget hS_ε (constCbEps_nonneg C_df)
      (fun t k ↦ ∫ ω, ‖P[fun ω' ↦ ε t ω' (bwdIdx k) |
        ℋ t (OrderDual.toDual (bwdIdx k).succ)] ω‖ ^ 2 ∂P)
      (fun _ _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (fun t ht k hk ↦ integral_norm_condExp_sq_eq_zero_of_ae_zero (hε_zero t ht k hk))
      hMeb2 hεb_bnd hQ_e).trans_eq (by rw [← sumCbEps_def]; ring))).trans_eq
    (by rw [constSpikeBiasedNonconvex_def]; ring)

/-- Corollary 4, PL part (`corollary:spike_biased`, `main.tex:1092, 1106–1120`, Table 1 row 4):
without zero-mean assumptions, under `HasPLCondition`, `T ≥ 2`,
`γ = (3 / μ) * (ln T / T) ≤ 1 / (3 L_{∇ℓ})`, `O(1)` moments on active sets `S_δ, S_ε`, and
constant budgets `Q_δ ≤ C_Q_d`, `Q_ε ≤ C_Q_e`, perturbed SGD preserves the `O(T⁻¹ ln T)` rate. -/
theorem corollary_spike_biased_pl {μ ℓStar : ℝ} (hpl : HasPLCondition net dataDist μ ℓStar)
    (w₀ : WeightSpace N d_w) {T : ℕ} (hT : 2 ≤ T)
    (hγ : (3 / μ) * (Real.log T / T) ≤ 1 / (3 * L_dl))
    (hδ4 : ∀ t (k : Fin (N - 1)), Integrable (fun ω ↦ ‖δ t ω (fwdIdx k)‖ ^ 4) P)
    (hε2 : ∀ t (k : Fin (N - 1)), Integrable (fun ω ↦ ‖ε t ω (bwdIdx k)‖ ^ 2) P)
    (S_δ S_ε : Finset (ℕ × Fin (N - 1)))
    (hS_δ : S_δ ⊆ Finset.range T ×ˢ Finset.univ) (hS_ε : S_ε ⊆ Finset.range T ×ˢ Finset.univ)
    (hδ_zero : ∀ t < T, ∀ k : Fin (N - 1), (t, k) ∉ S_δ → (fun ω ↦ δ t ω (fwdIdx k)) =ᵐ[P] 0)
    (hε_zero : ∀ t < T, ∀ k : Fin (N - 1), (t, k) ∉ S_ε → (fun ω ↦ ε t ω (bwdIdx k)) =ᵐ[P] 0)
    {M_d2 M_d4 M_db2 M_e2 M_eb2 C_Q_d C_Q_e : ℝ} (hMd2 : 0 ≤ M_d2) (hMd4 : 0 ≤ M_d4)
    (hMdb2 : 0 ≤ M_db2) (hMe2 : 0 ≤ M_e2) (hMeb2 : 0 ≤ M_eb2)
    (hδ2_bnd : ∀ p ∈ S_δ, ∫ ω, ‖δ p.1 ω (fwdIdx p.2)‖ ^ 2 ∂P ≤ M_d2)
    (hδ4_bnd : ∀ p ∈ S_δ, ∫ ω, ‖δ p.1 ω (fwdIdx p.2)‖ ^ 4 ∂P ≤ M_d4)
    (hδb_bnd : ∀ p ∈ S_δ,
      ∫ ω, ‖P[fun ω' ↦ δ p.1 ω' (fwdIdx p.2) | 𝒢 p.1 (fwdIdx p.2).castSucc] ω‖ ^ 2 ∂P ≤ M_db2)
    (hε2_bnd : ∀ p ∈ S_ε, ∫ ω, ‖ε p.1 ω (bwdIdx p.2)‖ ^ 2 ∂P ≤ M_e2)
    (hεb_bnd : ∀ p ∈ S_ε,
      ∫ ω, ‖P[fun ω' ↦ ε p.1 ω' (bwdIdx p.2) |
        ℋ p.1 (OrderDual.toDual (bwdIdx p.2).succ)] ω‖ ^ 2 ∂P ≤ M_eb2)
    (hQ_d : (S_δ.card : ℝ) ≤ C_Q_d) (hQ_e : (S_ε.card : ℝ) ≤ C_Q_e) :
    ∫ ω, (populationLoss net dataDist
      (pertSgdIter net ((3 / μ) * (Real.log T / T)) x δ ε w₀ T ω) - ℓStar) ∂P ≤
      constSpikeBiasedPL N L_dl C_df C_d2f L_f L_df L_d2f σ μ
        (initGap net dataDist ℓStar w₀) M_d2 M_d4 M_db2 M_e2 M_eb2 C_Q_d C_Q_e *
        (Real.log T / T) := by
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  let a : ℝ := Real.log T / T
  have ha0 : 0 < a := log_div_pos_of_two_le hT
  have ha1 : a ≤ 1 := log_div_le_one hTpos
  have ha_inv : 1 ≤ a⁻¹ := (one_le_inv₀ ha0).mpr ha1
  have hQd_nn : 0 ≤ C_Q_d := (Nat.cast_nonneg S_δ.card).trans hQ_d
  have hQe_nn : 0 ≤ C_Q_e := (Nat.cast_nonneg S_ε.card).trans hQ_e
  have hgap : 0 ≤ initGap net dataDist ℓStar w₀ := by
    rw [initGap_def]; exact sub_nonneg.mpr (hpl.le_apply w₀)
  rcases hs.le_of_hasPLCondition hpl with hconst | hμL
  · rw [convergence_pl_eq_const hconst]
    exact mul_nonneg (constSpikeBiasedPL_nonneg hs.l_dl_pos.le hpl.mu_pos hgap
      hMd2 hMd4 hMdb2 hMe2 hMeb2 hQd_nn hQe_nn) ha0.le
  · have hγ0 : 0 < (3 / μ) * a := mul_pos (div_pos (by norm_num) hpl.mu_pos) ha0
    have hconv := convergence_pl hs hop hdN hor hp hpl hμL hγ0 hγ w₀ hδ4 hε2 T
    have h1ma : 1 - μ * ((3 / μ) * a) / 3 = 1 - a := by field_simp [hpl.mu_pos.ne']
    have hw_bnd : ∀ t < T, 0 ≤ (1 - a) ^ (T - t) ∧ (1 - a) ^ (T - t) ≤ 1 := fun _ _ ↦
      ⟨pow_nonneg (sub_nonneg.mpr ha1) _, pow_le_one₀ (sub_nonneg.mpr ha1) (by linarith)⟩
    simp_rw [mul_add, Finset.sum_add_distrib] at hconv
    refine (pl_assemble hT hs.l_dl_pos hpl.mu_pos hgap hconv
      (cVd := C_Q_d * sumCeDelta N C_df L_f L_df * M_d2) (cVe := C_Q_e * sumCeEps N C_df * M_e2)
      (cBd := C_Q_d * sumCbDelta N C_df C_d2f L_f L_df * M_db2)
      (cBd4 := C_Q_d * sumCbDeltaTilde N C_df C_d2f L_f L_df L_d2f * M_d4)
      (cBe := C_Q_e * sumCbEps N C_df * M_eb2)
      (by
        rw [h1ma]
        have h := sum_range_weighted_le_of_subset hS_δ (constCeDelta_nonneg N C_df L_f L_df)
          (fun t ↦ (1 - a) ^ (T - t)) hw_bnd (fun t k ↦ ∫ ω, ‖δ t ω (fwdIdx k)‖ ^ 2 ∂P)
          (fun _ _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
          (fun t ht k hk ↦ integral_norm_sq_eq_zero_of_ae_zero (hδ_zero t ht k hk)) hδ2_bnd
        rw [← sumCeDelta_def] at h
        have hc : 0 ≤ C_Q_d * sumCeDelta N C_df L_f L_df * M_d2 := by
          have := sumCeDelta_nonneg N C_df L_f L_df; positivity
        exact ((h.trans (mul_le_mul_of_nonneg_right hQ_d
          (mul_nonneg (sumCeDelta_nonneg N C_df L_f L_df) hMd2))).trans_eq (by ring)).trans
          ((one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right ha_inv hc)))
      (by
        rw [h1ma]
        have h := sum_range_weighted_le_of_subset hS_ε (constCeEps_nonneg C_df)
          (fun t ↦ (1 - a) ^ (T - t)) hw_bnd (fun t k ↦ ∫ ω, ‖ε t ω (bwdIdx k)‖ ^ 2 ∂P)
          (fun _ _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
          (fun t ht k hk ↦ integral_norm_sq_eq_zero_of_ae_zero (hε_zero t ht k hk)) hε2_bnd
        rw [← sumCeEps_def] at h
        have hc : 0 ≤ C_Q_e * sumCeEps N C_df * M_e2 := by
          have := sumCeEps_nonneg N C_df; positivity
        exact ((h.trans (mul_le_mul_of_nonneg_right hQ_e
          (mul_nonneg (sumCeEps_nonneg N C_df) hMe2))).trans_eq (by ring)).trans
          ((one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right ha_inv hc)))
      (by
        rw [h1ma]
        have h := sum_range_weighted_le_of_subset hS_δ (constCbDelta_nonneg N C_df C_d2f L_f L_df)
          (fun t ↦ (1 - a) ^ (T - t)) hw_bnd
          (fun t k ↦ ∫ ω, ‖P[fun ω' ↦ δ t ω' (fwdIdx k) | 𝒢 t (fwdIdx k).castSucc] ω‖ ^ 2 ∂P)
          (fun _ _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
          (fun t ht k hk ↦ integral_norm_condExp_sq_eq_zero_of_ae_zero (hδ_zero t ht k hk)) hδb_bnd
        rw [← sumCbDelta_def] at h
        exact (h.trans (mul_le_mul_of_nonneg_right hQ_d
          (mul_nonneg (sumCbDelta_nonneg N C_df C_d2f L_f L_df) hMdb2))).trans_eq (by ring))
      (by
        rw [h1ma]
        have h := sum_range_weighted_le_of_subset hS_δ
          (constCbDeltaTilde_nonneg N C_df C_d2f L_f L_df L_d2f) (fun t ↦ (1 - a) ^ (T - t))
          hw_bnd (fun t k ↦ ∫ ω, ‖δ t ω (fwdIdx k)‖ ^ 4 ∂P)
          (fun _ _ _ ↦ integral_nonneg fun _ ↦ by positivity)
          (fun t ht k hk ↦ integral_norm_pow_four_eq_zero_of_ae_zero (hδ_zero t ht k hk)) hδ4_bnd
        rw [← sumCbDeltaTilde_def] at h
        exact (h.trans (mul_le_mul_of_nonneg_right hQ_d
          (mul_nonneg (sumCbDeltaTilde_nonneg N C_df C_d2f L_f L_df L_d2f) hMd4))).trans_eq
          (by ring))
      (by
        rw [h1ma]
        have h := sum_range_weighted_le_of_subset hS_ε (constCbEps_nonneg C_df)
          (fun t ↦ (1 - a) ^ (T - t)) hw_bnd
          (fun t k ↦ ∫ ω, ‖P[fun ω' ↦ ε t ω' (bwdIdx k) |
            ℋ t (OrderDual.toDual (bwdIdx k).succ)] ω‖ ^ 2 ∂P)
          (fun _ _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
          (fun t ht k hk ↦ integral_norm_condExp_sq_eq_zero_of_ae_zero (hε_zero t ht k hk)) hεb_bnd
        rw [← sumCbEps_def] at h
        exact (h.trans (mul_le_mul_of_nonneg_right hQ_e
          (mul_nonneg (sumCbEps_nonneg N C_df) hMeb2))).trans_eq (by ring))).trans_eq
      (by rw [constSpikeBiasedPL_def]; ring)

/-! ### Section 6.3: Convergence with Gradient Spikes (`main.tex:1156–1163`) -/

/-- Section 6.3 (`main.tex:1156–1163`), general nonconvex gradient spikes (Table 1 row 2):
intermittent `O(1)` perturbations bounded by `M_d, M_e` on `S_δ, S_ε` induce `O(1)` gradient
spikes `‖ũ^(t) - u^(t)‖² ≤ constGradSpike` at every step `t < T` while preserving `O(T^{-1/2})`
nonconvex convergence whenever `Q_δ ≤ C_Q_d √T` and `Q_ε ≤ C_Q_e √T`. -/
theorem convergence_gradient_spike_nonconvex
    (w₀ : WeightSpace N d_w) {c_γ : ℝ} (hcγ : 0 < c_γ) {T : ℕ} (hT : 1 ≤ T)
    (hγ : c_γ / Real.sqrt T ≤ 1 / (3 * L_dl)) {ℓStar : ℝ}
    (hℓStar : ∀ w' : WeightSpace N d_w, ℓStar ≤ populationLoss net dataDist w')
    (hδ4 : ∀ t (k : Fin (N - 1)), Integrable (fun ω ↦ ‖δ t ω (fwdIdx k)‖ ^ 4) P)
    (hε2 : ∀ t (k : Fin (N - 1)), Integrable (fun ω ↦ ‖ε t ω (bwdIdx k)‖ ^ 2) P)
    (S_δ S_ε : Finset (ℕ × Fin (N - 1)))
    (hS_δ : S_δ ⊆ Finset.range T ×ˢ Finset.univ) (hS_ε : S_ε ⊆ Finset.range T ×ˢ Finset.univ)
    {M_d M_e C_Q_d C_Q_e : ℝ} (hMd : 0 ≤ M_d) (hMe : 0 ≤ M_e)
    (hδ_zero : ∀ t < T, ∀ ω (k : Fin (N - 1)), (t, k) ∉ S_δ → δ t ω (fwdIdx k) = 0)
    (hε_zero : ∀ t < T, ∀ ω (k : Fin (N - 1)), (t, k) ∉ S_ε → ε t ω (bwdIdx k) = 0)
    (hδ_bnd : ∀ p ∈ S_δ, ∀ ω, ‖δ p.1 ω (fwdIdx p.2)‖ ≤ M_d)
    (hε_bnd : ∀ p ∈ S_ε, ∀ ω, ‖ε p.1 ω (bwdIdx p.2)‖ ≤ M_e)
    (hQ_d : (S_δ.card : ℝ) ≤ C_Q_d * Real.sqrt T) (hQ_e : (S_ε.card : ℝ) ≤ C_Q_e * Real.sqrt T) :
    (∀ t < T, ∀ ω, ‖pertWeightGrad net (x t ω)
        (pertSgdIter net (c_γ / Real.sqrt T) x δ ε w₀ t ω) (δ t ω) (ε t ω) -
      weightGrad net (x t ω) (pertSgdIter net (c_γ / Real.sqrt T) x δ ε w₀ t ω)‖ ^ 2 ≤
        constGradSpike N C_df L_f L_df M_d M_e) ∧
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, ‖gradient (populationLoss net dataDist)
        (pertSgdIter net (c_γ / Real.sqrt T) x δ ε w₀ t ω)‖ ^ 2 ∂P ≤
      constSpikeBiasedNonconvex N L_dl C_df C_d2f L_f L_df L_d2f σ c_γ
        (initGap net dataDist ℓStar w₀) (M_d ^ 2) (M_d ^ 4) (M_d ^ 2) (M_e ^ 2) (M_e ^ 2)
        C_Q_d C_Q_e / Real.sqrt T := by
  have hδ2 := fun t k ↦ integrable_norm_sq_of_integrable_norm_pow_four (hδ4 t k)
  have hfilt := hp.toHasPassFiltrations hop.contDiff_one
    (continuous_regGrad_of_oracle hs hop hdN hor) (c_γ / Real.sqrt T) w₀
  exact ⟨grad_spike_bound_along_iter hop hdN x δ ε _ w₀ S_δ S_ε hMd hMe
    hδ_zero hε_zero hδ_bnd hε_bnd,
    corollary_spike_biased_nonconvex hs hop hdN hor hp w₀ hcγ hT hγ hℓStar hδ4 hε2
      S_δ S_ε hS_δ hS_ε
      (fun t ht k hk ↦ Filter.Eventually.of_forall fun ω ↦ hδ_zero t ht ω k hk)
      (fun t ht k hk ↦ Filter.Eventually.of_forall fun ω ↦ hε_zero t ht ω k hk)
      (sq_nonneg M_d) (by positivity) (sq_nonneg M_d) (sq_nonneg M_e) (sq_nonneg M_e)
      (fun p hp ↦ integral_norm_sq_le_of_norm_le (hδ2 p.1 p.2) (hδ_bnd p hp))
      (fun p hp ↦ integral_norm_pow_four_le_of_norm_le (hδ4 p.1 p.2) (hδ_bnd p hp))
      (fun p hp ↦ (integral_norm_condExp_sq_le (hfilt.𝒢_le p.1 _) (hδ2 p.1 p.2)).trans
        (integral_norm_sq_le_of_norm_le (hδ2 p.1 p.2) (hδ_bnd p hp)))
      (fun p hp ↦ integral_norm_sq_le_of_norm_le (hε2 p.1 p.2) (hε_bnd p hp))
      (fun p hp ↦ (integral_norm_condExp_sq_le (hfilt.ℋ_le p.1 _) (hε2 p.1 p.2)).trans
        (integral_norm_sq_le_of_norm_le (hε2 p.1 p.2) (hε_bnd p hp))) hQ_d hQ_e⟩

/-- Section 6.3 (`main.tex:1156–1163`), general PL gradient spikes (Table 1 row 4):
intermittent `O(1)` perturbations bounded by `M_d, M_e` on `S_δ, S_ε` induce `O(1)` gradient
spikes `‖ũ^(t) - u^(t)‖² ≤ constGradSpike` at every step `t < T` while preserving `O(T⁻¹ ln T)`
PL convergence whenever `Q_δ ≤ C_Q_d` and `Q_ε ≤ C_Q_e`. -/
theorem convergence_gradient_spike_pl {μ ℓStar : ℝ} (hpl : HasPLCondition net dataDist μ ℓStar)
    (w₀ : WeightSpace N d_w) {T : ℕ} (hT : 2 ≤ T)
    (hγ : (3 / μ) * (Real.log T / T) ≤ 1 / (3 * L_dl))
    (hδ4 : ∀ t (k : Fin (N - 1)), Integrable (fun ω ↦ ‖δ t ω (fwdIdx k)‖ ^ 4) P)
    (hε2 : ∀ t (k : Fin (N - 1)), Integrable (fun ω ↦ ‖ε t ω (bwdIdx k)‖ ^ 2) P)
    (S_δ S_ε : Finset (ℕ × Fin (N - 1)))
    (hS_δ : S_δ ⊆ Finset.range T ×ˢ Finset.univ) (hS_ε : S_ε ⊆ Finset.range T ×ˢ Finset.univ)
    {M_d M_e C_Q_d C_Q_e : ℝ} (hMd : 0 ≤ M_d) (hMe : 0 ≤ M_e)
    (hδ_zero : ∀ t < T, ∀ ω (k : Fin (N - 1)), (t, k) ∉ S_δ → δ t ω (fwdIdx k) = 0)
    (hε_zero : ∀ t < T, ∀ ω (k : Fin (N - 1)), (t, k) ∉ S_ε → ε t ω (bwdIdx k) = 0)
    (hδ_bnd : ∀ p ∈ S_δ, ∀ ω, ‖δ p.1 ω (fwdIdx p.2)‖ ≤ M_d)
    (hε_bnd : ∀ p ∈ S_ε, ∀ ω, ‖ε p.1 ω (bwdIdx p.2)‖ ≤ M_e)
    (hQ_d : (S_δ.card : ℝ) ≤ C_Q_d) (hQ_e : (S_ε.card : ℝ) ≤ C_Q_e) :
    (∀ t < T, ∀ ω, ‖pertWeightGrad net (x t ω)
        (pertSgdIter net ((3 / μ) * (Real.log T / T)) x δ ε w₀ t ω) (δ t ω) (ε t ω) -
      weightGrad net (x t ω)
        (pertSgdIter net ((3 / μ) * (Real.log T / T)) x δ ε w₀ t ω)‖ ^ 2 ≤
        constGradSpike N C_df L_f L_df M_d M_e) ∧
    ∫ ω, (populationLoss net dataDist
      (pertSgdIter net ((3 / μ) * (Real.log T / T)) x δ ε w₀ T ω) - ℓStar) ∂P ≤
      constSpikeBiasedPL N L_dl C_df C_d2f L_f L_df L_d2f σ μ
        (initGap net dataDist ℓStar w₀) (M_d ^ 2) (M_d ^ 4) (M_d ^ 2) (M_e ^ 2) (M_e ^ 2)
        C_Q_d C_Q_e * (Real.log T / T) := by
  have hδ2 := fun t k ↦ integrable_norm_sq_of_integrable_norm_pow_four (hδ4 t k)
  have hfilt := hp.toHasPassFiltrations hop.contDiff_one
    (continuous_regGrad_of_oracle hs hop hdN hor) ((3 / μ) * (Real.log T / T)) w₀
  exact ⟨grad_spike_bound_along_iter hop hdN x δ ε _ w₀ S_δ S_ε hMd hMe
    hδ_zero hε_zero hδ_bnd hε_bnd,
    corollary_spike_biased_pl hs hop hdN hor hp hpl w₀ hT hγ hδ4 hε2 S_δ S_ε hS_δ hS_ε
      (fun t ht k hk ↦ Filter.Eventually.of_forall fun ω ↦ hδ_zero t ht ω k hk)
      (fun t ht k hk ↦ Filter.Eventually.of_forall fun ω ↦ hε_zero t ht ω k hk)
      (sq_nonneg M_d) (by positivity) (sq_nonneg M_d) (sq_nonneg M_e) (sq_nonneg M_e)
      (fun p hp ↦ integral_norm_sq_le_of_norm_le (hδ2 p.1 p.2) (hδ_bnd p hp))
      (fun p hp ↦ integral_norm_pow_four_le_of_norm_le (hδ4 p.1 p.2) (hδ_bnd p hp))
      (fun p hp ↦ (integral_norm_condExp_sq_le (hfilt.𝒢_le p.1 _) (hδ2 p.1 p.2)).trans
        (integral_norm_sq_le_of_norm_le (hδ2 p.1 p.2) (hδ_bnd p hp)))
      (fun p hp ↦ integral_norm_sq_le_of_norm_le (hε2 p.1 p.2) (hε_bnd p hp))
      (fun p hp ↦ (integral_norm_condExp_sq_le (hfilt.ℋ_le p.1 _) (hε2 p.1 p.2)).trans
        (integral_norm_sq_le_of_norm_le (hε2 p.1 p.2) (hε_bnd p hp))) hQ_d hQ_e⟩

/-- Section 6.3 (`main.tex:1156–1163`), unbiased nonconvex gradient spikes (Table 1 row 1):
with zero conditional bias, `O(1)` gradient spikes preserve `O(T^{-1/2})` nonconvex convergence
for `Q_δ ≤ C_Q_d √T` and `Q_ε ≤ C_Q_e T`. -/
theorem convergence_gradient_spike_unbiased_nonconvex
    (w₀ : WeightSpace N d_w) {c_γ : ℝ} (hcγ : 0 < c_γ) {T : ℕ} (hT : 1 ≤ T)
    (hγ : c_γ / Real.sqrt T ≤ 1 / (3 * L_dl)) {ℓStar : ℝ}
    (hℓStar : ∀ w' : WeightSpace N d_w, ℓStar ≤ populationLoss net dataDist w')
    (hδ4 : ∀ t (k : Fin (N - 1)), Integrable (fun ω ↦ ‖δ t ω (fwdIdx k)‖ ^ 4) P)
    (hε2 : ∀ t (k : Fin (N - 1)), Integrable (fun ω ↦ ‖ε t ω (bwdIdx k)‖ ^ 2) P)
    (S_δ S_ε : Finset (ℕ × Fin (N - 1)))
    (hS_δ : S_δ ⊆ Finset.range T ×ˢ Finset.univ) (hS_ε : S_ε ⊆ Finset.range T ×ˢ Finset.univ)
    (hδ_unb : ∀ t < T, ∀ k : Fin (N - 1),
      P[fun ω' ↦ δ t ω' (fwdIdx k) | 𝒢 t (fwdIdx k).castSucc] =ᵐ[P] 0)
    (hε_unb : ∀ t < T, ∀ k : Fin (N - 1),
      P[fun ω' ↦ ε t ω' (bwdIdx k) | ℋ t (OrderDual.toDual (bwdIdx k).succ)] =ᵐ[P] 0)
    {M_d M_e C_Q_d C_Q_e : ℝ} (hMd : 0 ≤ M_d) (hMe : 0 ≤ M_e)
    (hδ_zero : ∀ t < T, ∀ ω (k : Fin (N - 1)), (t, k) ∉ S_δ → δ t ω (fwdIdx k) = 0)
    (hε_zero : ∀ t < T, ∀ ω (k : Fin (N - 1)), (t, k) ∉ S_ε → ε t ω (bwdIdx k) = 0)
    (hδ_bnd : ∀ p ∈ S_δ, ∀ ω, ‖δ p.1 ω (fwdIdx p.2)‖ ≤ M_d)
    (hε_bnd : ∀ p ∈ S_ε, ∀ ω, ‖ε p.1 ω (bwdIdx p.2)‖ ≤ M_e)
    (hQ_d : (S_δ.card : ℝ) ≤ C_Q_d * Real.sqrt T) (hQ_e : (S_ε.card : ℝ) ≤ C_Q_e * (T : ℝ)) :
    (∀ t < T, ∀ ω, ‖pertWeightGrad net (x t ω)
        (pertSgdIter net (c_γ / Real.sqrt T) x δ ε w₀ t ω) (δ t ω) (ε t ω) -
      weightGrad net (x t ω) (pertSgdIter net (c_γ / Real.sqrt T) x δ ε w₀ t ω)‖ ^ 2 ≤
        constGradSpike N C_df L_f L_df M_d M_e) ∧
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, ‖gradient (populationLoss net dataDist)
        (pertSgdIter net (c_γ / Real.sqrt T) x δ ε w₀ t ω)‖ ^ 2 ∂P ≤
      constSpikeUnbiasedNonconvex N L_dl C_df C_d2f L_f L_df L_d2f σ c_γ
        (initGap net dataDist ℓStar w₀) (M_d ^ 2) (M_d ^ 4) (M_e ^ 2) C_Q_d C_Q_e /
        Real.sqrt T := by
  have hδ2 := fun t k ↦ integrable_norm_sq_of_integrable_norm_pow_four (hδ4 t k)
  exact ⟨grad_spike_bound_along_iter hop hdN x δ ε _ w₀ S_δ S_ε hMd hMe
    hδ_zero hε_zero hδ_bnd hε_bnd,
    corollary_spike_unbiased_nonconvex hs hop hdN hor hp w₀ hcγ hT hγ hℓStar hδ4 hε2
      S_δ S_ε hS_δ hS_ε hδ_unb hε_unb
      (fun t ht k hk ↦ Filter.Eventually.of_forall fun ω ↦ hδ_zero t ht ω k hk)
      (fun t ht k hk ↦ Filter.Eventually.of_forall fun ω ↦ hε_zero t ht ω k hk)
      (sq_nonneg M_d) (by positivity) (sq_nonneg M_e)
      (fun p hp ↦ integral_norm_sq_le_of_norm_le (hδ2 p.1 p.2) (hδ_bnd p hp))
      (fun p hp ↦ integral_norm_pow_four_le_of_norm_le (hδ4 p.1 p.2) (hδ_bnd p hp))
      (fun p hp ↦ integral_norm_sq_le_of_norm_le (hε2 p.1 p.2) (hε_bnd p hp)) hQ_d hQ_e⟩

/-- Section 6.3 (`main.tex:1156–1163`), unbiased PL gradient spikes (Table 1 row 3):
with zero conditional bias, `O(1)` gradient spikes preserve `O(T⁻¹ ln T)` PL convergence for
`Q_δ ≤ C_Q_d` and arbitrary `S_ε ⊆ Finset.range T ×ˢ Finset.univ` (`Q_ε ≤ (N - 1) T`). -/
theorem convergence_gradient_spike_unbiased_pl {μ ℓStar : ℝ}
    (hpl : HasPLCondition net dataDist μ ℓStar)
    (w₀ : WeightSpace N d_w) {T : ℕ} (hT : 2 ≤ T)
    (hγ : (3 / μ) * (Real.log T / T) ≤ 1 / (3 * L_dl))
    (hδ4 : ∀ t (k : Fin (N - 1)), Integrable (fun ω ↦ ‖δ t ω (fwdIdx k)‖ ^ 4) P)
    (hε2 : ∀ t (k : Fin (N - 1)), Integrable (fun ω ↦ ‖ε t ω (bwdIdx k)‖ ^ 2) P)
    (S_δ S_ε : Finset (ℕ × Fin (N - 1)))
    (hS_δ : S_δ ⊆ Finset.range T ×ˢ Finset.univ) (hS_ε : S_ε ⊆ Finset.range T ×ˢ Finset.univ)
    (hδ_unb : ∀ t < T, ∀ k : Fin (N - 1),
      P[fun ω' ↦ δ t ω' (fwdIdx k) | 𝒢 t (fwdIdx k).castSucc] =ᵐ[P] 0)
    (hε_unb : ∀ t < T, ∀ k : Fin (N - 1),
      P[fun ω' ↦ ε t ω' (bwdIdx k) | ℋ t (OrderDual.toDual (bwdIdx k).succ)] =ᵐ[P] 0)
    {M_d M_e C_Q_d : ℝ} (hMd : 0 ≤ M_d) (hMe : 0 ≤ M_e)
    (hδ_zero : ∀ t < T, ∀ ω (k : Fin (N - 1)), (t, k) ∉ S_δ → δ t ω (fwdIdx k) = 0)
    (hε_zero : ∀ t < T, ∀ ω (k : Fin (N - 1)), (t, k) ∉ S_ε → ε t ω (bwdIdx k) = 0)
    (hδ_bnd : ∀ p ∈ S_δ, ∀ ω, ‖δ p.1 ω (fwdIdx p.2)‖ ≤ M_d)
    (hε_bnd : ∀ p ∈ S_ε, ∀ ω, ‖ε p.1 ω (bwdIdx p.2)‖ ≤ M_e)
    (hQ_d : (S_δ.card : ℝ) ≤ C_Q_d) :
    (∀ t < T, ∀ ω, ‖pertWeightGrad net (x t ω)
        (pertSgdIter net ((3 / μ) * (Real.log T / T)) x δ ε w₀ t ω) (δ t ω) (ε t ω) -
      weightGrad net (x t ω)
        (pertSgdIter net ((3 / μ) * (Real.log T / T)) x δ ε w₀ t ω)‖ ^ 2 ≤
        constGradSpike N C_df L_f L_df M_d M_e) ∧
    ∫ ω, (populationLoss net dataDist
      (pertSgdIter net ((3 / μ) * (Real.log T / T)) x δ ε w₀ T ω) - ℓStar) ∂P ≤
      constSpikeUnbiasedPL N L_dl C_df C_d2f L_f L_df L_d2f σ μ
        (initGap net dataDist ℓStar w₀) (M_d ^ 2) (M_d ^ 4) (M_e ^ 2) C_Q_d *
        (Real.log T / T) := by
  have hδ2 := fun t k ↦ integrable_norm_sq_of_integrable_norm_pow_four (hδ4 t k)
  exact ⟨grad_spike_bound_along_iter hop hdN x δ ε _ w₀ S_δ S_ε hMd hMe
    hδ_zero hε_zero hδ_bnd hε_bnd,
    corollary_spike_unbiased_pl hs hop hdN hor hp hpl w₀ hT hγ hδ4 hε2 S_δ S_ε hS_δ hS_ε
      hδ_unb hε_unb
      (fun t ht k hk ↦ Filter.Eventually.of_forall fun ω ↦ hδ_zero t ht ω k hk)
      (fun t ht k hk ↦ Filter.Eventually.of_forall fun ω ↦ hε_zero t ht ω k hk)
      (sq_nonneg M_d) (by positivity) (sq_nonneg M_e)
      (fun p hp ↦ integral_norm_sq_le_of_norm_le (hδ2 p.1 p.2) (hδ_bnd p hp))
      (fun p hp ↦ integral_norm_pow_four_le_of_norm_le (hδ4 p.1 p.2) (hδ_bnd p hp))
      (fun p hp ↦ integral_norm_sq_le_of_norm_le (hε2 p.1 p.2) (hε_bnd p hp)) hQ_d⟩

end Regimes

end Papers.arxiv_2602_20646
