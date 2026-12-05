module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muneya Matsui, "Can we further improve the
   central limit theorem for stationary $\rho$-mixing sequences $?$", arXiv:2609.04638,
   https://arxiv.org/abs/2609.04638. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_04638.ClassicalCLTs
public import Papers.arxiv_2609_04638.MainCLT
public import Papers.arxiv_2609_04638.LogBounds
public import Papers.arxiv_2609_04638.RemarkRegions

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
Copyright (c) 2026 Muneya Matsui (original LaTeX source, `arXiv:2609.04638`, CC BY 4.0)
and the Formal Papers contributors (Lean 4 formalization).
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0).
See `SOURCE_LICENSE.txt`.

# Logarithmic and Stretched-Exponential Mixing CLT Corollaries (`arXiv:2609.04638`)

This module deduces Peligrad's logarithmic and stretched-exponential central limit corollaries
(`peligrad_1987_clt_cor12`) from `peligrad_1987_clt_thm`,
proves Matsui's sharpened corollaries (`cor_clt_log_mixing`) from
`thm_main1`, derives the borderline stretched-exponential specialization
(`cor_clt_log_mixing_borderline`), and checks non-vacuity on
`exists_rademacher_ibragimov_witness` for Muneya Matsui, *"Can we further improve the central
limit theorem for stationary $\rho$-mixing sequences $?$"*, `arXiv:2609.04638v1`, under the
standard Lean axioms.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2609_04638

section LogMixingHelpers

private lemma neg_log_one_sub_le_self_add_two_sq {x : ℝ} (hx1 : x ≤ 1 / 2) :
    -Real.log (1 - x) ≤ x + 2 * x ^ 2 := by
  have h1mx : 0 < 1 - x := by linarith
  have hlog := (Real.log_inv _).symm.le.trans (Real.log_le_sub_one_of_pos (inv_pos.mpr h1mx))
  have hinv : (1 - x)⁻¹ ≤ 1 + x + 2 * x ^ 2 := by
    rw [← one_div, div_le_iff₀ h1mx]
    nlinarith [mul_nonneg (sq_nonneg x) (by linarith : 0 ≤ 1 - 2 * x)]
  linarith

private lemma one_sub_rpow_neg_le_one_add_two {β x : ℝ} (hβ1 : β ≤ 1)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) : (1 - x) ^ (-β) ≤ 1 + 2 * x := by
  have h1mx : 0 < 1 - x := by linarith
  have hr : (1 - x) ^ (-β) ≤ (1 - x)⁻¹ :=
    (Real.rpow_le_rpow_of_exponent_ge h1mx (by linarith) (by linarith : -1 ≤ -β)).trans_eq
      (Real.rpow_neg_one _)
  exact hr.trans (by
    rw [← one_div, div_le_iff₀ h1mx]
    nlinarith [mul_nonneg hx0 (by linarith : 0 ≤ 1 - 2 * x)])

private lemma sum_Icc_rpow_neg_le_of_one_lt {p : ℝ} (hp : 1 < p) (k M : ℕ) (hk : 1 ≤ k) :
    ∑ i ∈ Finset.Icc k M, (i : ℝ) ^ (-p) ≤ 1 + 1 / (p - 1) := by
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left hk)
    fun _ _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _).trans ?_
  have hpm1 : 0 < p - 1 := by linarith
  rcases lt_or_ge M 2 with hMlt2 | hM2
  · interval_cases M
    · simp only [Nat.reduceLT, Finset.Icc_eq_empty_of_lt, Finset.sum_empty]; positivity
    · simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, Real.one_rpow,
        le_add_iff_nonneg_right]; positivity
  · rw [show Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp), Nat.cast_one, Real.one_rpow]
    have hsum2 := sum_Icc_le_of_hasDerivAt_ge (a := 2) (b := M) (by omega) hM2
      (f := fun t ↦ t ^ (1 - p) / (1 - p)) (f' := fun t ↦ t ^ (-p))
      (fun t ht ↦ by
        have ht_pos : 0 < t := (by norm_num : (0 : ℝ) < ((2 - 1 : ℕ) : ℝ)).trans_le ht.1
        refine ((Real.hasDerivAt_rpow_const (Or.inl ht_pos.ne') (p := 1 - p)).div_const
          (1 - p)).congr_deriv ?_
        rw [show 1 - p - 1 = -p by ring]; field_simp [(by linarith : 1 - p ≠ 0)])
      (fun i hi ξ hξ ↦ Real.rpow_le_rpow_of_nonpos
        ((Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp hi).1; omega : 0 < i - 1)).trans hξ.1)
        hξ.2.le (by linarith))
    have hFM : (M : ℝ) ^ (1 - p) / (1 - p) ≤ 0 :=
      div_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (Nat.cast_nonneg M) _) (by linarith)
    have hF1 : (((2 - 1 : ℕ) : ℝ)) ^ (1 - p) / (1 - p) = -(1 / (p - 1)) := by
      rw [show ((2 - 1 : ℕ) : ℝ) = 1 by norm_num, Real.one_rpow]
      field_simp [hpm1.ne', (by linarith : 1 - p ≠ 0)]; ring
    linarith

private lemma log2_le_const_mul_rpow {s x : ℝ} (hs : 0 < s) (hx : 1 ≤ x) :
    log2 x ≤ (s * Real.log 2)⁻¹ * x ^ s := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : Real.log (x ^ s) + 1 ≤ x ^ s :=
    (Real.add_one_le_exp (Real.log (x ^ s))).trans_eq (Real.exp_log (by positivity))
  have h2 : s * Real.log x ≤ x ^ s := by rw [Real.log_rpow (by linarith)] at h1; linarith
  rw [log2_eq_log_div, div_le_iff₀ hlog2_pos]
  calc Real.log x = s⁻¹ * (s * Real.log x) := by field_simp [hs.ne']
    _ ≤ s⁻¹ * x ^ s := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hs.le)
    _ = ((s * Real.log 2)⁻¹ * x ^ s) * Real.log 2 := by field_simp [hs.ne', hlog2_pos.ne']

private lemma sum_Icc_rhoCoeff_two_pow_le {Ω : Type*} [MeasurableSpace Ω]
    (X : ℤ → Ω → ℝ) (μ : Measure Ω) {p : ℝ} (hp : 0 < p) {g : ℕ → ℝ}
    (hg_nn : ∀ i, 0 ≤ g i) (hbound : ∀ᶠ i : ℕ in atTop, rhoCoeff X μ (2 ^ i) ≤ g i) :
    ∃ K : ℕ, ∀ M : ℕ, ∑ i ∈ Finset.Icc 1 M, rhoCoeff X μ (2 ^ i) ^ p ≤
        (K : ℝ) + ∑ i ∈ Finset.Icc 1 M, g i ^ p := by
  obtain ⟨K, hK⟩ := eventually_atTop.mp hbound
  refine ⟨K, fun M ↦ ?_⟩
  have hsplit : ∑ i ∈ Finset.Icc 1 M, rhoCoeff X μ (2 ^ i) ^ p ≤
      ∑ i ∈ Finset.Icc 1 K, rhoCoeff X μ (2 ^ i) ^ p +
      ∑ i ∈ Finset.Icc (K + 1) M, rhoCoeff X μ (2 ^ i) ^ p :=
    (Finset.sum_le_sum_of_subset_of_nonneg
      (fun i hi ↦ by simp only [Finset.mem_Icc, Finset.mem_union] at hi ⊢; omega)
      fun _ _ _ ↦ Real.rpow_nonneg (rhoCoeff_nonneg X μ _) _).trans_eq (Finset.sum_union
        (Finset.disjoint_left.mpr fun i h1 h2 ↦ by simp only [Finset.mem_Icc] at h1 h2; omega))
  have hhead : ∑ i ∈ Finset.Icc 1 K, rhoCoeff X μ (2 ^ i) ^ p ≤ (K : ℝ) :=
    (Finset.sum_le_sum fun _ _ ↦ Real.rpow_le_one (rhoCoeff_nonneg X μ _)
      (rhoCoeff_le_one X μ _) hp.le).trans (by simp)
  have htail : ∑ i ∈ Finset.Icc (K + 1) M, rhoCoeff X μ (2 ^ i) ^ p ≤
      ∑ i ∈ Finset.Icc 1 M, g i ^ p :=
    (Finset.sum_le_sum fun i hi ↦ Real.rpow_le_rpow (rhoCoeff_nonneg X μ _)
      (hK i (by simp only [Finset.mem_Icc] at hi; omega)) hp.le).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left (by omega))
        fun i _ _ ↦ Real.rpow_nonneg (hg_nn i) p)
  linarith

private lemma dyadic_sum_rhoCoeff_inv_le {Ω : Type*} [MeasurableSpace Ω]
    (X : ℤ → Ω → ℝ) (μ : Measure Ω) {α : ℝ} (hα : 0 < α)
    (hrho : ∀ᶠ n : ℕ in atTop, rhoCoeff X μ n ≤ α * (log2 (n : ℝ))⁻¹) :
    ∃ K : ℕ, ∀ M : ℕ, ∑ i ∈ Finset.Icc 1 M, rhoCoeff X μ (2 ^ i) ≤
        (K : ℝ) + α * (Real.log (max (M : ℝ) 1) + 1) := by
  obtain ⟨K, hK⟩ := sum_Icc_rhoCoeff_two_pow_le X μ one_pos (g := fun i ↦ α * (i : ℝ)⁻¹)
    (fun _ ↦ by positivity) (by
      filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < 2)).eventually hrho]
        with i hi; rwa [Nat.cast_pow, Nat.cast_ofNat, log2_two_pow] at hi)
  exact ⟨K, fun M ↦ by
    have h1 := hK M; simp only [Real.rpow_one, ← Finset.mul_sum] at h1
    exact h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (sum_Icc_inv_le_log M) hα.le))⟩

private lemma dyadic_sum_rpow_rhoCoeff_rpow_le {Ω : Type*} [MeasurableSpace Ω]
    (X : ℤ → Ω → ℝ) (μ : Measure Ω) {α β p : ℝ} (hα : 0 < α) (hβ0 : 0 ≤ β)
    (hp0 : 0 < p) (hpβ1 : p * β < 1)
    (hrho : ∀ᶠ n : ℕ in atTop, rhoCoeff X μ n ≤ α * (log2 (n : ℝ)) ^ (-β)) :
    ∃ K : ℕ, ∀ M : ℕ, ∑ i ∈ Finset.Icc 1 M, rhoCoeff X μ (2 ^ i) ^ p ≤
        (K : ℝ) + α ^ p * ((M : ℝ) ^ (1 - p * β) / (1 - p * β) + 1) := by
  obtain ⟨K, hK⟩ := sum_Icc_rhoCoeff_two_pow_le X μ hp0 (g := fun i ↦ α * (i : ℝ) ^ (-β))
    (fun _ ↦ by positivity) (by
      filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < 2)).eventually hrho]
        with i hi; rwa [Nat.cast_pow, Nat.cast_ofNat, log2_two_pow] at hi)
  refine ⟨K, fun M ↦ (hK M).trans (add_le_add le_rfl ?_)⟩
  have hsum_eq : ∑ i ∈ Finset.Icc 1 M, (α * (i : ℝ) ^ (-β)) ^ p =
      α ^ p * ∑ i ∈ Finset.Icc 1 M, (i : ℝ) ^ (-(p * β)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.mul_rpow hα.le (Real.rpow_nonneg (Nat.cast_nonneg i) _),
      ← Real.rpow_mul (Nat.cast_nonneg i)]; congr 2; ring
  rw [hsum_eq]; exact mul_le_mul_of_nonneg_left
    (sum_Icc_rpow_neg_le (mul_nonneg hp0.le hβ0) hpβ1 M) (Real.rpow_nonneg hα.le p)

private lemma rho_twoStar_le_of_log2_sub {x u α β : ℝ} (hα : 0 ≤ α) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    {i : ℕ} (hi : 1 ≤ i) (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) {r : ℝ}
    (hr_up : r ≤ α * x ^ (-β)) (hx : (i : ℝ) * (1 - u) ≤ x) :
    r ≤ α * (i : ℝ) ^ (-β) + 2 * α * (i : ℝ) ^ (-β) * u := by
  have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr hi
  have h1mu : 0 < 1 - u := by linarith
  calc r ≤ α * x ^ (-β) := hr_up
    _ ≤ α * ((i : ℝ) * (1 - u)) ^ (-β) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (mul_pos hi_pos h1mu) hx (by linarith)) hα
    _ = α * (i : ℝ) ^ (-β) * (1 - u) ^ (-β) := by rw [Real.mul_rpow hi_pos.le h1mu.le, mul_assoc]
    _ ≤ α * (i : ℝ) ^ (-β) * (1 + 2 * u) :=
          mul_le_mul_of_nonneg_left (one_sub_rpow_neg_le_one_add_two hβ1 hu0 hu1) (by positivity)
    _ = α * (i : ℝ) ^ (-β) + 2 * α * (i : ℝ) ^ (-β) * u := by ring

private lemma hD_log_le_of_bound {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {μ : Measure Ω} (ellUnder : ℕ → ℝ) (k₀ n : ℕ)
    {α C_r F G : ℝ} (hα : 0 ≤ α) (hCr : 0 ≤ C_r) {f g : ℕ → ℝ}
    (h12 : ∀ i : ℕ, k₀ ≤ i → rhoCoeff X μ (twoStar ellUnder i) ≤ 1 / 2)
    (hrho : ∀ i : ℕ, k₀ ≤ i → rhoCoeff X μ (twoStar ellUnder i) ≤ α * f i + C_r * g i)
    (hg_le : ∀ i : ℕ, k₀ ≤ i → g i ≤ f i) (hf_sq : ∀ i : ℕ, k₀ ≤ i → f i ^ 2 ≤ g i)
    (hF : ∑ i ∈ Finset.Icc k₀ (intPart (log2 (n : ℝ))), f i ≤ F)
    (hG : ∑ i ∈ Finset.Icc k₀ (intPart (log2 (n : ℝ))), g i ≤ G) :
    Real.log (hD X μ ellUnder k₀ n) ≤ 2 * (C_r + 2 * (α + C_r) ^ 2) * G + 2 * α * F := by
  let r : ℕ := intPart (log2 (n : ℝ))
  have hterm : ∀ i : ℕ, k₀ ≤ i → -Real.log (1 - rhoCoeff X μ (twoStar ellUnder i)) ≤
      α * f i + (C_r + 2 * (α + C_r) ^ 2) * g i := fun i hi ↦ by
    have htot : rhoCoeff X μ (twoStar ellUnder i) ≤ (α + C_r) * f i := by
      linarith only [hrho i hi, mul_le_mul_of_nonneg_left (hg_le i hi) hCr]
    have hsq : rhoCoeff X μ (twoStar ellUnder i) ^ 2 ≤ (α + C_r) ^ 2 * g i :=
      ((pow_le_pow_left₀ (rhoCoeff_nonneg X μ _) htot 2).trans_eq (mul_pow _ _ _)).trans
        (mul_le_mul_of_nonneg_left (hf_sq i hi) (sq_nonneg _))
    linarith only [neg_log_one_sub_le_self_add_two_sq (h12 i hi), hrho i hi, hsq]
  have hsum1 : ∑ i ∈ Finset.Icc k₀ r, -Real.log (1 - rhoCoeff X μ (twoStar ellUnder i)) ≤
      α * F + (C_r + 2 * (α + C_r) ^ 2) * G := by
    refine (Finset.sum_le_sum fun i hi ↦ hterm i (Finset.mem_Icc.mp hi).1).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    exact add_le_add (mul_le_mul_of_nonneg_left hF hα)
      (mul_le_mul_of_nonneg_left hG (by positivity))
  rw [hD_def, Real.log_exp, show -2 * ∑ i ∈ Finset.Icc k₀ r,
    Real.log (1 - rhoCoeff X μ (twoStar ellUnder i)) =
    2 * ∑ i ∈ Finset.Icc k₀ r, (-Real.log (1 - rhoCoeff X μ (twoStar ellUnder i))) by
    rw [Finset.sum_neg_distrib]; ring]
  linarith only [hsum1]

private lemma exists_k0_twoStar_qZero {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {μ : Measure Ω} (hX : IbragimovCondition X μ) {c₂ : ℝ} (hc₂ : 0 < c₂)
    {P Q : ℕ → Prop} (hP : ∀ᶠ i in atTop, P i) (hQ : ∀ᶠ n in atTop, Q n) :
    ∃ k₀ : ℕ, ∀ i : ℕ, k₀ ≤ i → 2 ≤ i ∧
      rhoCoeff X μ (twoStar (underlineEll qZero (underlineH X μ c₂ (1 / 4) (1 / 2))) i) <
        1 / 2 ∧
      P i ∧ Q (twoStar (underlineEll qZero (underlineH X μ c₂ (1 / 4) (1 / 2))) i) ∧
      (i : ℝ) - (4 / ((1 - (1 / 2 : ℝ)) * Real.log 2)) *
        (∑ j ∈ Finset.Icc 1 i, rhoCoeff X μ (2 ^ j)) - 4 * log2 (i : ℝ) -
        4 * |log2 c₂| - 4 ≤
        log2 (twoStar (underlineEll qZero (underlineH X μ c₂ (1 / 4) (1 / 2))) i : ℝ) := by
  have hfl_top : Tendsto (fun i : ℕ ↦ Nat.floor ((2 : ℝ) ^ ((i : ℝ) / 2))) atTop atTop := by
    rw [tendsto_atTop_atTop]; intro b; refine ⟨2 * b, fun i hi ↦ Nat.le_floor ?_⟩
    have hb : (b : ℝ) ≤ (2 : ℝ) ^ (b : ℝ) := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast] using
        (by exact_mod_cast Nat.lt_two_pow_self.le : (b : ℝ) ≤ ((2 ^ b : ℕ) : ℝ))
    exact hb.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by linarith [show (2 * b : ℝ) ≤ i by exact_mod_cast hi]))
  have hstar_top := tendsto_atTop_mono' atTop
    (twoStar_qZero_eventually_ge_rpow hX hc₂ (ε₁ := 1 / 4) (ε₂ := 1 / 2)
      (by norm_num) (by norm_num)) hfl_top
  exact eventually_atTop.mp (eventually_ge_atTop 2 |>.and <|
    (hstar_top.eventually ((tendsto_order.mp hX.rho_tendsto_zero).2 (1 / 2) (by norm_num))).and <|
    hP.and <| (hstar_top.eventually hQ).and <| log2_twoStar_qZero_sub_ge hX hc₂
      (ε₁ := 1 / 4) (ε₂ := 1 / 2) (by norm_num) (by norm_num) (by norm_num))

private lemma log2Pos_sqrt_eq {n : ℕ} (hn : 1 ≤ n) :
    log2Pos ((n : ℝ) ^ (1 / 2 : ℝ)) = (1 / 2 : ℝ) * log2 (n : ℝ) := by
  rw [log2Pos_def, max_eq_left (Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)),
    log2_rpow_pos (Nat.cast_pos.mpr hn)]

private lemma intPart_log2_ge_two {n : ℕ} (hn4 : 4 ≤ n) : 2 ≤ intPart (log2 (n : ℝ)) := by
  rw [intPart_def, Nat.le_floor_iff (log2_nonneg (by exact_mod_cast (by omega : 1 ≤ n)))]
  exact (log2_two_pow 2).symm ▸ log2_mono (by norm_num) (by exact_mod_cast hn4)

private lemma measurable_log2Pos : Measurable log2Pos :=
  (show log2Pos = fun x : ℝ ↦ Real.log (max x 1) / Real.log 2 from
    funext fun x ↦ by rw [log2Pos_def, log2_eq_log_div]) ▸
  (Real.measurable_log.comp (measurable_id.max measurable_const)).div_const _

end LogMixingHelpers

section PeligradCorollaries

/-- Peligrad's logarithmic-mixing central limit corollary (`\label{peligrad:1987:clt:cor12}`,
part (a) in `arXiv:2609.04638v1`): if $(X_t)$ satisfies `\label{condition:Ibragimov}` and for some
$\varepsilon \in (0, 1)$ and $\alpha > 0$,
$\mathbb{E}[X_0^2 (\log_2^+ |X_0|)^{2\alpha/(1-\varepsilon)}] < \infty$ and eventually
$\rho(n) \le \alpha (\log_2 n)^{-1}$, then $S_n / \sigma_n \xrightarrow{d} \mathcal{N}(0, 1)$. -/
theorem peligrad_1987_clt_cor12_a {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : IbragimovCondition X μ)
    {ε α : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hα : 0 < α)
    (hmom : Integrable (fun ω ↦ X 0 ω ^ 2 * log2Pos |X 0 ω| ^ (2 * α / (1 - ε))) μ)
    (hrho : ∀ᶠ n : ℕ in atTop, rhoCoeff X μ n ≤ α * (log2 (n : ℝ))⁻¹)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun n : ℕ ↦ fun ω ↦ partialSum X n ω / partialSumStd X μ n) atTop Z (fun _ ↦ μ) P' := by
  let p : ℝ := 2 * α / (1 - ε)
  have hp_pos : 0 < p := div_pos (by linarith) (by linarith)
  let g : ℝ → ℝ := fun x ↦ log2Pos x ^ p
  obtain ⟨K, hK⟩ := dyadic_sum_rhoCoeff_inv_le X μ hα hrho
  let c₀ : ℝ := (1 / 2 : ℝ) ^ p * Real.exp (-(2 * ((K : ℝ) + α) / (1 - ε)))
  refine peligrad_1987_clt_thm hX (fun x _ ↦ Real.rpow_nonneg (log2Pos_nonneg x) p)
    (fun x _ y _ hxy ↦ Real.rpow_le_rpow (log2Pos_nonneg x) (log2Pos_mono hxy) hp_pos.le)
    hmom hε0 hε1 ⟨c₀, by dsimp only [c₀]; positivity, ?_⟩ hZ
  filter_upwards [eventually_ge_atTop 4] with n hn4
  have hn1 : 1 ≤ n := by omega
  set r : ℕ := intPart (log2 (n : ℝ))
  have hr_ge1 : (1 : ℝ) ≤ r := Nat.one_le_cast.mpr (by have := intPart_log2_ge_two hn4; omega)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have hr_le : (r : ℝ) ≤ log2 (n : ℝ) := Nat.floor_le (log2_nonneg (by exact_mod_cast hn1))
  have hsum := hK r; rw [max_eq_left hr_ge1] at hsum
  have hexp : 2 * (∑ i ∈ Finset.Icc 1 r, rhoCoeff X μ (2 ^ i)) / (1 - ε) ≤
      2 * ((K : ℝ) + α) / (1 - ε) + p * Real.log (r : ℝ) :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum (by positivity))
      (by linarith : 0 ≤ 1 - ε)).trans_eq (by dsimp only [p]; ring)
  calc c₀ * Real.exp (2 * (∑ i ∈ Finset.Icc 1 r, rhoCoeff X μ (2 ^ i)) / (1 - ε))
      ≤ (1 / 2 : ℝ) ^ p * (r : ℝ) ^ p := by
        dsimp only [c₀]; rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← Real.exp_add, Real.rpow_def_of_pos hr_pos, Real.exp_le_exp]; linarith
    _ = ((1 / 2 : ℝ) * (r : ℝ)) ^ p := (Real.mul_rpow (by norm_num) hr_pos.le).symm
    _ ≤ g ((n : ℝ) ^ (1 / 2 : ℝ)) := by
        dsimp only [g]; rw [log2Pos_sqrt_eq hn1]
        exact Real.rpow_le_rpow (by positivity) (by linarith) hp_pos.le

/-- Peligrad's stretched-exponential mixing central limit corollary
(`\label{peligrad:1987:clt:cor12}`, part (b) in `arXiv:2609.04638v1`): if $(X_t)$ satisfies
`\label{condition:Ibragimov}` and for some $\beta \in (0, 1)$, $\varepsilon \in (0, 1)$, and
$\alpha > 0$, $\mathbb{E}[X_0^2 \exp(\frac{2\alpha}{1-\beta}\frac{1}{1-\varepsilon}
(2\log_2^+ |X_0|)^{1-\beta})] < \infty$ and eventually $\rho(n) \le \alpha (\log_2 n)^{-\beta}$,
then $S_n / \sigma_n \xrightarrow{d} \mathcal{N}(0, 1)$. -/
theorem peligrad_1987_clt_cor12_b {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : IbragimovCondition X μ)
    {β ε α : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hε0 : 0 < ε) (hε1 : ε < 1) (hα : 0 < α)
    (hmom : Integrable
      (fun ω ↦ X 0 ω ^ 2 * Real.exp ((2 * α / (1 - β)) * (1 / (1 - ε)) *
        (2 * log2Pos |X 0 ω|) ^ (1 - β))) μ)
    (hrho : ∀ᶠ n : ℕ in atTop, rhoCoeff X μ n ≤ α * (log2 (n : ℝ)) ^ (-β))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun n : ℕ ↦ fun ω ↦ partialSum X n ω / partialSumStd X μ n) atTop Z (fun _ ↦ μ) P' := by
  have h1mβ : 0 < 1 - β := sub_pos.mpr hβ1
  have h1mε : 0 < 1 - ε := sub_pos.mpr hε1
  let C_g : ℝ := (2 * α / (1 - β)) * (1 / (1 - ε))
  let g : ℝ → ℝ := fun x ↦ Real.exp (C_g * (2 * log2Pos x) ^ (1 - β))
  have hg_mono : MonotoneOn g (Set.Ici 0) := fun x _ y _ hxy ↦ Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (mul_nonneg (by norm_num) (log2Pos_nonneg x))
      (mul_le_mul_of_nonneg_left (log2Pos_mono hxy) (by norm_num)) h1mβ.le)
      (by dsimp only [C_g]; positivity))
  obtain ⟨K, hK⟩ := dyadic_sum_rpow_rhoCoeff_rpow_le X μ (p := 1) hα hβ0.le one_pos
    (by linarith) hrho
  let c₀ : ℝ := Real.exp (-(2 * ((K : ℝ) + α) / (1 - ε)))
  refine peligrad_1987_clt_thm hX (fun x _ ↦ (Real.exp_pos _).le) hg_mono hmom hε0 hε1
    ⟨c₀, Real.exp_pos _, ?_⟩ hZ
  filter_upwards [eventually_ge_atTop 1] with n hn1
  set r : ℕ := intPart (log2 (n : ℝ))
  have hr_rpow_le : (r : ℝ) ^ (1 - β) ≤ log2 (n : ℝ) ^ (1 - β) := Real.rpow_le_rpow
    (Nat.cast_nonneg r) (Nat.floor_le (log2_nonneg (by exact_mod_cast hn1))) h1mβ.le
  have hsum : ∑ i ∈ Finset.Icc 1 r, rhoCoeff X μ (2 ^ i) ≤
      (K : ℝ) + α * ((r : ℝ) ^ (1 - β) / (1 - β) + 1) := by
    simpa only [Real.rpow_one, one_mul] using hK r
  have hexp_le : 2 * (∑ i ∈ Finset.Icc 1 r, rhoCoeff X μ (2 ^ i)) / (1 - ε) ≤
      2 * ((K : ℝ) + α) / (1 - ε) +
        C_g * (2 * log2Pos ((n : ℝ) ^ (1 / 2 : ℝ))) ^ (1 - β) := by
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hsum.trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add
        (div_le_div_of_nonneg_right hr_rpow_le h1mβ.le) le_rfl) hα.le))) (by positivity))
      h1mε.le).trans_eq ?_
    rw [log2Pos_sqrt_eq hn1, show 2 * ((1 / 2 : ℝ) * log2 (n : ℝ)) = log2 (n : ℝ) by ring]
    dsimp only [C_g]; field_simp [h1mβ.ne', h1mε.ne']; ring
  dsimp only [c₀, g]; rw [← Real.exp_add, Real.exp_le_exp]; linarith

/-- Peligrad's logarithmic and stretched-exponential central limit theorem
(`\label{peligrad:1987:clt:cor12}` in `arXiv:2609.04638v1`): under `\label{condition:Ibragimov}`,
either the logarithmic condition (a) or the stretched-exponential condition (b) implies
$S_n / \sigma_n \xrightarrow{d} \mathcal{N}(0, 1)$. -/
theorem peligrad_1987_clt_cor12 {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : IbragimovCondition X μ)
    (hcond :
      (∃ ε α : ℝ, 0 < ε ∧ ε < 1 ∧ 0 < α ∧
        Integrable (fun ω ↦ X 0 ω ^ 2 * log2Pos |X 0 ω| ^ (2 * α / (1 - ε))) μ ∧
        (∀ᶠ n : ℕ in atTop, rhoCoeff X μ n ≤ α * (log2 (n : ℝ))⁻¹)) ∨
      (∃ β ε α : ℝ, 0 < β ∧ β < 1 ∧ 0 < ε ∧ ε < 1 ∧ 0 < α ∧
        Integrable (fun ω ↦ X 0 ω ^ 2 * Real.exp ((2 * α / (1 - β)) * (1 / (1 - ε)) *
          (2 * log2Pos |X 0 ω|) ^ (1 - β))) μ ∧
        (∀ᶠ n : ℕ in atTop, rhoCoeff X μ n ≤ α * (log2 (n : ℝ)) ^ (-β))))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun n : ℕ ↦ fun ω ↦ partialSum X n ω / partialSumStd X μ n) atTop Z (fun _ ↦ μ) P' := by
  rcases hcond with ⟨ε, α, hε0, hε1, hα, hmom, hrho⟩ |
    ⟨β, ε, α, hβ0, hβ1, hε0, hε1, hα, hmom, hrho⟩
  · exact peligrad_1987_clt_cor12_a hX hε0 hε1 hα hmom hrho hZ
  · exact peligrad_1987_clt_cor12_b hX hβ0 hβ1 hε0 hε1 hα hmom hrho hZ

end PeligradCorollaries

section SharpLogMixingCorollaries

/-- Sharp logarithmic-mixing central limit theorem (`\label{cor:clt:log:mixing}`, part (a) in
`arXiv:2609.04638v1`): under `\label{condition:Ibragimov}`, if $\alpha > 0$,
$\mathbb{E}[X_0^2 (\log_2^+ |X_0|)^{2\alpha}] < \infty$, and eventually
$\rho(n) \le \alpha (\log_2 n)^{-1}$, then $S_n / \sigma_n \xrightarrow{d} \mathcal{N}(0, 1)$. -/
theorem cor_clt_log_mixing_a {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : IbragimovCondition X μ) {α : ℝ} (hα : 0 < α)
    (hmom : Integrable (fun ω ↦ X 0 ω ^ 2 * log2Pos |X 0 ω| ^ (2 * α)) μ)
    (hrho : ∀ᶠ n : ℕ in atTop, rhoCoeff X μ n ≤ α * (log2 (n : ℝ))⁻¹)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun n : ℕ ↦ fun ω ↦ partialSum X n ω / partialSumStd X μ n) atTop Z (fun _ ↦ μ) P' := by
  obtain ⟨_, c₂, _, hc₂_pos, hpel⟩ := peligrad_lemma1 hX
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1 / 2) (by norm_num)
  let ellUnder : ℕ → ℝ := underlineEll qZero (underlineH X μ c₂ (1 / 4) (1 / 2))
  let g : ℝ → ℝ := fun x ↦ log2Pos x ^ (2 * α)
  obtain ⟨K_r, hK_r⟩ := dyadic_sum_rhoCoeff_inv_le X μ hα hrho
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let c_off : ℝ := 4 / ((1 - (1 / 2 : ℝ)) * Real.log 2)
  let B_const : ℝ := c_off * ((K_r : ℝ) + α) + 4 * |log2 c₂| + 4
  let C_sub : ℝ := c_off * α + 4 + B_const
  have hCsub_pos : 0 < C_sub := by dsimp only [C_sub, B_const, c_off]; positivity
  have hratio_small : ∀ᶠ i : ℕ in atTop, C_sub * (log2 (i : ℝ) / (i : ℝ)) ≤ 1 / 2 := by
    have ht : Tendsto (fun i : ℕ ↦ C_sub * (log2 (i : ℝ) / (i : ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_log2_div_id_nhds_zero.comp tendsto_natCast_atTop_atTop).const_mul C_sub
    filter_upwards [(tendsto_order.mp ht).2 (1 / 2) (by norm_num)] with i hi; exact hi.le
  obtain ⟨k₀, hk₀⟩ := exists_k0_twoStar_qZero hX hc₂_pos hratio_small hrho
  have hk₀_ge2 : 2 ≤ k₀ := (hk₀ k₀ le_rfl).1
  have hrho_lt1 : ∀ k : ℕ, k₀ ≤ k → rhoCoeff X μ (twoStar ellUnder k) < 1 := fun k hk ↦
    (hk₀ k hk).2.1.trans (by norm_num)
  obtain ⟨C_D, hhD_bound⟩ : ∃ C_D : ℝ, ∀ n : ℕ, 4 ≤ n →
      Real.log (hD X μ ellUnder k₀ n) ≤ C_D + 2 * α * Real.log (log2 (n : ℝ)) := by
    let C_rem : ℝ := 2 * α * C_sub * (2 / Real.log 2)
    have hCrem_nn : 0 ≤ C_rem := by dsimp only [C_rem]; positivity
    have hrho_bd : ∀ i : ℕ, k₀ ≤ i → rhoCoeff X μ (twoStar ellUnder i) ≤
        α * (i : ℝ)⁻¹ + C_rem * (i : ℝ) ^ (-(3 / 2 : ℝ)) := fun i hi ↦ by
      obtain ⟨hi2, _, hrat, hr_up, hsub⟩ := hk₀ i hi
      have hi_ge1 : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast (by omega : 1 ≤ i)
      have hi_pos : (0 : ℝ) < (i : ℝ) := by linarith
      have hlog_sum_le : Real.log (max (i : ℝ) 1) ≤ log2 (i : ℝ) := by
        rw [max_eq_left hi_ge1, log2_eq_log_div, le_div_iff₀ hlog2_pos]
        exact mul_le_of_le_one_right (Real.log_nonneg hi_ge1) log_two_le_one
      have hoff_le : c_off * (∑ j ∈ Finset.Icc 1 i, rhoCoeff X μ (2 ^ j)) +
          4 * log2 (i : ℝ) + 4 * |log2 c₂| + 4 ≤ C_sub * log2 (i : ℝ) := by
        have h2 : ∑ j ∈ Finset.Icc 1 i, rhoCoeff X μ (2 ^ j) ≤
            (K_r : ℝ) + α + α * log2 (i : ℝ) := by
          linarith only [hK_r i, mul_le_mul_of_nonneg_left hlog_sum_le hα.le]
        have h3 := mul_le_mul_of_nonneg_left h2 (by dsimp only [c_off]; positivity : 0 ≤ c_off)
        have h4 : B_const ≤ B_const * log2 (i : ℝ) :=
          le_mul_of_one_le_right (by dsimp only [B_const]; positivity)
            (log2_ge_one_of_two_le (by exact_mod_cast hi2))
        dsimp only [C_sub, B_const] at h3 h4 ⊢; linarith only [h3, h4]
      have hlog_star_ge : (i : ℝ) * (1 - C_sub * (log2 (i : ℝ) / (i : ℝ))) ≤
          log2 (twoStar ellUnder i : ℝ) := by
        rw [show (i : ℝ) * (1 - C_sub * (log2 (i : ℝ) / (i : ℝ))) =
          (i : ℝ) - C_sub * log2 (i : ℝ) by field_simp [hi_pos.ne']]
        dsimp only [c_off] at hoff_le; linarith only [hsub, hoff_le]
      have hstep := rho_twoStar_le_of_log2_sub hα.le zero_le_one le_rfl (by omega : 1 ≤ i)
        (mul_nonneg hCsub_pos.le (div_nonneg (log2_nonneg hi_ge1) hi_pos.le)) hrat
        (by simpa only [Real.rpow_neg_one] using hr_up) hlog_star_ge
      have hdiv_rpow : log2 (i : ℝ) / (i : ℝ) ^ 2 ≤
          (2 / Real.log 2) * (i : ℝ) ^ (-(3 / 2 : ℝ)) := by
        refine (div_le_div_of_nonneg_right (log2_le_const_mul_rpow (s := 1 / 2)
          (by norm_num) hi_ge1) (sq_nonneg (i : ℝ))).trans_eq ?_
        rw [← Real.rpow_natCast (i : ℝ) 2, mul_div_assoc, ← Real.rpow_sub hi_pos,
          show (1 / 2 : ℝ) - (2 : ℕ) = -(3 / 2 : ℝ) by push_cast; ring,
          show ((1 / 2 : ℝ) * Real.log 2)⁻¹ = 2 / Real.log 2 by field_simp [hlog2_pos.ne']]
      calc rhoCoeff X μ (twoStar ellUnder i)
          ≤ α * (i : ℝ) ^ (-1 : ℝ) +
              2 * α * (i : ℝ) ^ (-1 : ℝ) * (C_sub * (log2 (i : ℝ) / (i : ℝ))) := hstep
        _ = α * (i : ℝ)⁻¹ + 2 * α * C_sub * (log2 (i : ℝ) / (i : ℝ) ^ 2) := by
            rw [Real.rpow_neg_one]; ring
        _ ≤ α * (i : ℝ)⁻¹ + C_rem * (i : ℝ) ^ (-(3 / 2 : ℝ)) := add_le_add le_rfl
            ((mul_le_mul_of_nonneg_left hdiv_rpow (by positivity)).trans_eq
              (by dsimp only [C_rem]; ring))
    refine ⟨2 * α + 2 * (C_rem + 2 * (α + C_rem) ^ 2) * (1 + 1 / (3 / 2 - 1)), fun n hn4 ↦ ?_⟩
    set r : ℕ := intPart (log2 (n : ℝ))
    have hr_ge1 : (1 : ℝ) ≤ r := Nat.one_le_cast.mpr (by have := intPart_log2_ge_two hn4; omega)
    have hinv_sum : ∑ i ∈ Finset.Icc k₀ r, (i : ℝ)⁻¹ ≤ Real.log (log2 (n : ℝ)) + 1 := by
      have hsub := Finset.sum_le_sum_of_subset_of_nonneg (s := Finset.Icc k₀ r)
        (t := Finset.Icc 1 r) (f := fun i : ℕ ↦ (i : ℝ)⁻¹)
        (Finset.Icc_subset_Icc_left (by omega)) fun _ _ _ ↦ by positivity
      have hlog := sum_Icc_inv_le_log r; rw [max_eq_left hr_ge1] at hlog
      have hr_le : (r : ℝ) ≤ log2 (n : ℝ) :=
        Nat.floor_le (log2_nonneg (by exact_mod_cast (by omega : 1 ≤ n)))
      linarith only [hsub, hlog, Real.log_le_log (by linarith) hr_le]
    have hi1 : ∀ i, k₀ ≤ i → (1 : ℝ) ≤ i := fun i hi ↦
      Nat.one_le_cast.mpr (by have := (hk₀ i hi).1; omega)
    exact (hD_log_le_of_bound ellUnder k₀ n hα.le hCrem_nn (fun i hi ↦ (hk₀ i hi).2.1.le)
      hrho_bd (fun i hi ↦ (Real.rpow_le_rpow_of_exponent_le (hi1 i hi) (by norm_num)).trans_eq
        (Real.rpow_neg_one _))
      (fun i hi ↦ by
        rw [← Real.rpow_neg_one (i : ℝ), ← Real.rpow_natCast _ 2,
          ← Real.rpow_mul (by have := hi1 i hi; linarith)]
        exact Real.rpow_le_rpow_of_exponent_le (hi1 i hi) (by norm_num))
      hinv_sum (sum_Icc_rpow_neg_le_of_one_lt (p := 3 / 2) (by norm_num) k₀ r (by omega))
      ).trans_eq (by ring)
  obtain ⟨hArg_quarter, _⟩ := truncArg_ge_rpow_quarter hX (by norm_num : (0 : ℝ) < 1 / 2) hc₂_pos
    (by norm_num) (by norm_num) (fun m _ ↦ qZero_pos m) qZero_isSlowlyVarying hrho_lt1
  let c₀ : ℝ := (1 / 4 : ℝ) ^ (2 * α) * Real.exp (-C_D)
  refine thm_main1 hX (by norm_num : (0 : ℝ) < 1 / 2)
    (fun x _ ↦ Real.rpow_nonneg (log2Pos_nonneg x) (2 * α))
    (fun x _ y _ hxy ↦ Real.rpow_le_rpow (log2Pos_nonneg x) (log2Pos_mono hxy) (by positivity))
    hmom (by norm_num) (by norm_num) (by norm_num) hc₂_pos (fun n hn ↦ (hpel n hn).2)
    (fun _ _ _ _ hmn ↦ qZero_anti hmn) qZero_isSlowlyVarying qZero_sqrt_summable hrho_lt1
    ⟨c₀, by dsimp only [c₀]; positivity, ?_⟩ hZ
  filter_upwards [eventually_ge_atTop 16, hArg_quarter] with n hn16 harg
  have hlog2_pos_n : 0 < log2 (n : ℝ) := by
    linarith [log2_ge_one_of_two_le (by exact_mod_cast (by omega : 2 ≤ n) : (2 : ℝ) ≤ n)]
  have hhD_le : hD X μ ellUnder k₀ n ≤ Real.exp C_D * log2 (n : ℝ) ^ (2 * α) := by
    rw [← Real.exp_log (by rw [hD_def]; exact Real.exp_pos _ : 0 < hD X μ ellUnder k₀ n)]
    exact (Real.exp_le_exp.mpr (hhD_bound n (by omega))).trans_eq
      (by rw [Real.exp_add, Real.rpow_def_of_pos hlog2_pos_n, mul_comm (Real.log (log2 (n : ℝ)))])
  have h16 : (2 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := (by norm_num : (2 : ℝ) = (16 : ℝ) ^ (1 / 4 : ℝ))
    ▸ Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hn16) (by norm_num)
  have hlog_arg : (1 / 4 : ℝ) * log2 (n : ℝ) ≤ log2Pos (truncArg X μ ellUnder k₀ (1 / 2) n) := by
    rw [log2Pos_def, max_eq_left (by linarith [h16.trans harg])]
    exact (log2_rpow_pos (Nat.cast_pos.mpr (by omega)) _).symm.trans_le
      (log2_mono (by positivity) harg)
  rw [← truncArg_def]
  calc c₀ * hD X μ ellUnder k₀ n ≤ c₀ * (Real.exp C_D * log2 (n : ℝ) ^ (2 * α)) :=
      mul_le_mul_of_nonneg_left hhD_le (by dsimp only [c₀]; positivity)
    _ = ((1 / 4 : ℝ) * log2 (n : ℝ)) ^ (2 * α) := by
      dsimp only [c₀]; rw [mul_assoc, ← mul_assoc (Real.exp (-C_D)), ← Real.exp_add,
        neg_add_cancel, Real.exp_zero, one_mul, Real.mul_rpow (by norm_num) hlog2_pos_n.le]
    _ ≤ g (truncArg X μ ellUnder k₀ (1 / 2) n) :=
      Real.rpow_le_rpow (by positivity) hlog_arg (by positivity)

/-- Sharp stretched-exponential mixing central limit theorem (`\label{cor:clt:log:mixing}`,
part (b) in `arXiv:2609.04638v1`): under `\label{condition:Ibragimov}`, if $\alpha > 0$,
$\beta \in (1/2, 1)$, $\mathbb{E}[X_0^2 \exp(2\alpha (2\log_2^+ |X_0|)^{1-\beta}/(1-\beta))]
< \infty$, and eventually $\rho(n) \le \alpha (\log_2 n)^{-\beta}$, then
$S_n / \sigma_n \xrightarrow{d} \mathcal{N}(0, 1)$. -/
theorem cor_clt_log_mixing_b {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : IbragimovCondition X μ)
    {α β : ℝ} (hα : 0 < α) (hβ_half : 1 / 2 < β) (hβ1 : β < 1)
    (hmom : Integrable
      (fun ω ↦ X 0 ω ^ 2 * Real.exp (2 * α * (2 * log2Pos |X 0 ω|) ^ (1 - β) / (1 - β))) μ)
    (hrho : ∀ᶠ n : ℕ in atTop, rhoCoeff X μ n ≤ α * (log2 (n : ℝ)) ^ (-β))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun n : ℕ ↦ fun ω ↦ partialSum X n ω / partialSumStd X μ n) atTop Z (fun _ ↦ μ) P' := by
  have hβ0 : 0 < β := by linarith
  have h1mβ : 0 < 1 - β := sub_pos.mpr hβ1
  obtain ⟨δ, hδ0, hδ_le⟩ : ∃ δ : ℝ, 0 < δ ∧ (1 - β) * δ ≤ 2 * β - 1 :=
    ⟨min ((2 * β - 1) / (1 - β)) (1 / 2), lt_min (div_pos (by linarith) h1mβ) (by norm_num),
      (le_div_iff₀' h1mβ).mp (min_le_left _ _)⟩
  let p : ℝ := 2 / (2 + δ); let pβ : ℝ := 2 * β / (2 + δ)
  have hp_pos : 0 < p := by dsimp only [p]; positivity
  have hpβ_pos : 0 < pβ := by dsimp only [pβ]; positivity
  have hpβ_lt1 : pβ < 1 := by dsimp only [pβ]; rw [div_lt_one (by linarith)]; linarith
  have hpβ_lt_β : pβ < β := by dsimp only [pβ]; rw [div_lt_iff₀ (by linarith)]; nlinarith
  have hgap_neg : 1 - β - pβ < 0 := by
    dsimp only [pβ]; rw [sub_lt_zero, lt_div_iff₀ (by linarith)]; linarith
  obtain ⟨_, c₂, _, hc₂_pos, hpel⟩ := peligrad_lemma1 hX
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1 / 2) (by norm_num)
  let ellUnder : ℕ → ℝ := underlineEll qZero (underlineH X μ c₂ (1 / 4) (1 / 2))
  let g : ℝ → ℝ := fun x ↦ Real.exp (2 * α * (2 * log2Pos x) ^ (1 - β) / (1 - β))
  have hg_mono : MonotoneOn g (Set.Ici 0) := fun x _ y _ hxy ↦ Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (mul_nonneg (by norm_num) (log2Pos_nonneg x))
        (mul_le_mul_of_nonneg_left (log2Pos_mono hxy) (by norm_num)) h1mβ.le)
      (by positivity)) h1mβ.le)
  obtain ⟨K_r, hK_r⟩ := dyadic_sum_rpow_rhoCoeff_rpow_le X μ (p := 1) hα hβ0.le one_pos
    (by linarith) hrho
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let c_off : ℝ := 4 / ((1 - (1 / 2 : ℝ)) * Real.log 2)
  let C_sub : ℝ := c_off * ((K_r : ℝ) + α + α / (1 - β)) +
    4 * (((1 - β) * Real.log 2)⁻¹ + |log2 c₂| + 1)
  have hCsub_small : ∀ᶠ i : ℕ in atTop, C_sub * (i : ℝ) ^ (-β) ≤ 1 / 2 := by
    have ht : Tendsto (fun i : ℕ ↦ C_sub * (i : ℝ) ^ (-β)) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop hβ0).comp tendsto_natCast_atTop_atTop).const_mul C_sub
    filter_upwards [(tendsto_order.mp ht).2 (1 / 2) (by norm_num)] with i hi; exact hi.le
  obtain ⟨k₀, hk₀⟩ := exists_k0_twoStar_qZero hX hc₂_pos hCsub_small hrho
  have hk₀_ge2 : 2 ≤ k₀ := (hk₀ k₀ le_rfl).1
  have hrho_lt1 : ∀ k : ℕ, k₀ ≤ k → rhoCoeff X μ (twoStar ellUnder k) < 1 := fun k hk ↦
    (hk₀ k hk).2.1.trans (by norm_num)
  obtain ⟨C_D, hCD_nn, hhD_bound⟩ : ∃ C_D : ℝ, 0 ≤ C_D ∧ ∀ n : ℕ, 1 ≤ n →
      Real.log (hD X μ ellUnder k₀ n) ≤ C_D + 2 * α * log2 (n : ℝ) ^ (1 - β) / (1 - β) := by
    let C_rem : ℝ := 2 * α * C_sub
    have hCrem_nn : 0 ≤ C_rem := by dsimp only [C_rem]; positivity
    have hrho_bd : ∀ i : ℕ, k₀ ≤ i → rhoCoeff X μ (twoStar ellUnder i) ≤
        α * (i : ℝ) ^ (-β) + C_rem * (i : ℝ) ^ (-(2 * β)) := fun i hi ↦ by
      obtain ⟨_, _, hcs, hr_up, hsub⟩ := hk₀ i hi
      have hi_ge1 : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast (hk₀ i hi).1.trans' (by omega)
      have hi_pos : (0 : ℝ) < (i : ℝ) := by linarith
      have hi_pow_ge1 : 1 ≤ (i : ℝ) ^ (1 - β) := Real.one_le_rpow hi_ge1 h1mβ.le
      have hoff_le : c_off * (∑ j ∈ Finset.Icc 1 i, rhoCoeff X μ (2 ^ j)) +
          4 * log2 (i : ℝ) + 4 * |log2 c₂| + 4 ≤ C_sub * (i : ℝ) ^ (1 - β) := by
        have hK_raw : ∑ j ∈ Finset.Icc 1 i, rhoCoeff X μ (2 ^ j) ≤
            (K_r : ℝ) + α * ((i : ℝ) ^ (1 - β) / (1 - β) + 1) := by
          simpa only [Real.rpow_one, one_mul] using hK_r i
        have hka := le_mul_of_one_le_right (by positivity : 0 ≤ (K_r : ℝ) + α) hi_pow_ge1
        have hsum_pow : ∑ j ∈ Finset.Icc 1 i, rhoCoeff X μ (2 ^ j) ≤
            ((K_r : ℝ) + α + α / (1 - β)) * (i : ℝ) ^ (1 - β) := by
          linarith only [hK_raw, hka, show ((K_r : ℝ) + α + α / (1 - β)) * (i : ℝ) ^ (1 - β) =
            ((K_r : ℝ) + α) * (i : ℝ) ^ (1 - β) + α * ((i : ℝ) ^ (1 - β) / (1 - β)) by ring]
        have h2 := mul_le_mul_of_nonneg_left hsum_pow (by positivity : 0 ≤ c_off)
        have h3 := le_mul_of_one_le_right (by positivity : 0 ≤ 4 * |log2 c₂| + 4) hi_pow_ge1
        have h4 := mul_le_mul_of_nonneg_left (log2_le_const_mul_rpow h1mβ hi_ge1)
          (by norm_num : (0 : ℝ) ≤ 4)
        dsimp only [C_sub]; linarith only [h2, h3, h4]
      have hlog_star_ge : (i : ℝ) * (1 - C_sub * (i : ℝ) ^ (-β)) ≤
          log2 (twoStar ellUnder i : ℝ) := by
        rw [show (i : ℝ) * (1 - C_sub * (i : ℝ) ^ (-β)) = (i : ℝ) - C_sub * (i : ℝ) ^ (1 - β) by
          rw [sub_eq_add_neg 1 β, Real.rpow_add hi_pos, Real.rpow_one]; ring]
        dsimp only [c_off] at hoff_le; linarith only [hsub, hoff_le]
      exact (rho_twoStar_le_of_log2_sub hα.le hβ0.le hβ1.le (by omega : 1 ≤ i)
        (by positivity) hcs hr_up hlog_star_ge).trans_eq (by
        rw [show 2 * α * (i : ℝ) ^ (-β) * (C_sub * (i : ℝ) ^ (-β)) =
          C_rem * ((i : ℝ) ^ (-β) * (i : ℝ) ^ (-β)) by dsimp only [C_rem]; ring,
          ← Real.rpow_add hi_pos, show -β + -β = -(2 * β) by ring])
    refine ⟨2 * α + 2 * (C_rem + 2 * (α + C_rem) ^ 2) * (1 + 1 / (2 * β - 1)),
      by have : 0 ≤ 2 * β - 1 := sub_nonneg.mpr (by linarith); positivity, fun n hn1 ↦ ?_⟩
    set r : ℕ := intPart (log2 (n : ℝ))
    have hsum_β : ∑ i ∈ Finset.Icc k₀ r, (i : ℝ) ^ (-β) ≤
        log2 (n : ℝ) ^ (1 - β) / (1 - β) + 1 := by
      have hsub := Finset.sum_le_sum_of_subset_of_nonneg (s := Finset.Icc k₀ r)
        (t := Finset.Icc 1 r) (f := fun i : ℕ ↦ (i : ℝ) ^ (-β))
        (Finset.Icc_subset_Icc_left (by omega)) fun _ _ _ ↦ by positivity
      have hr_pow_le := Real.rpow_le_rpow (Nat.cast_nonneg r)
        (Nat.floor_le (log2_nonneg (by exact_mod_cast hn1))) h1mβ.le
      linarith only [hsub, sum_Icc_rpow_neg_le hβ0.le hβ1 r,
        div_le_div_of_nonneg_right hr_pow_le h1mβ.le]
    exact (hD_log_le_of_bound ellUnder k₀ n hα.le hCrem_nn (fun i hi ↦ (hk₀ i hi).2.1.le)
      hrho_bd (fun i hi ↦ Real.rpow_le_rpow_of_exponent_le
        (by exact_mod_cast (hk₀ i hi).1.trans' (by omega)) (by linarith))
      (fun i hi ↦ le_of_eq (by
        have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast (hk₀ i hi).1.trans' (by omega)
        rw [← Real.rpow_natCast ((i : ℝ) ^ (-β)) 2, ← Real.rpow_mul hi_pos.le,
          show (-β) * ((2 : ℕ) : ℝ) = -(2 * β) by push_cast; ring]))
      hsum_β (sum_Icc_rpow_neg_le_of_one_lt (p := 2 * β) (by linarith) k₀ r (by omega))
      ).trans_eq (by ring)
  obtain ⟨C_Δ0, C_Δ1, hCΔ0_nn, hCΔ1_nn, hhDelta_bound⟩ : ∃ C_Δ0 C_Δ1 : ℝ,
      0 ≤ C_Δ0 ∧ 0 ≤ C_Δ1 ∧ ∀ n : ℕ, 1 ≤ n →
        Real.log (hDelta X μ δ n) ≤ C_Δ0 + C_Δ1 * log2 (n : ℝ) ^ (1 - pβ) := by
    obtain ⟨K_d, hKd⟩ := dyadic_sum_rpow_rhoCoeff_rpow_le X μ (p := p) hα hβ0.le hp_pos
      (by rw [show p * β = pβ by dsimp only [p, pβ]; ring]; exact hpβ_lt1) hrho
    refine ⟨5 * ((K_d : ℝ) + α ^ p), 5 * α ^ p / (1 - pβ), by positivity, by positivity,
      fun n hn1 ↦ ?_⟩
    have h1 := hKd (intPart (log2 (n : ℝ)))
    rw [show p * β = pβ by dsimp only [p, pβ]; ring] at h1
    have hr_pow_le : (intPart (log2 (n : ℝ)) : ℝ) ^ (1 - pβ) ≤ log2 (n : ℝ) ^ (1 - pβ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le (log2_nonneg (by exact_mod_cast hn1)))
        (by linarith)
    have h2 := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hr_pow_le (by linarith : 0 ≤ 1 - pβ))
      (Real.rpow_nonneg hα.le p)
    rw [hDelta_def, Real.log_exp]
    change 5 * ∑ i ∈ Finset.Icc 1 (intPart (log2 (n : ℝ))), rhoCoeff X μ (2 ^ i) ^ p ≤ _
    linarith only [h1, h2, show 5 * ((K_d : ℝ) + α ^ p * (log2 (n : ℝ) ^ (1 - pβ) /
      (1 - pβ) + 1)) = 5 * ((K_d : ℝ) + α ^ p) + (5 * α ^ p / (1 - pβ)) *
      log2 (n : ℝ) ^ (1 - pβ) by ring]
  let A_δ : ℝ := 2 / (δ * Real.log 2); let B_δ : ℝ := (2 + δ) / (2 * δ * Real.log 2)
  let C_e : ℝ := A_δ * (C_Δ0 + C_Δ1) + B_δ * (C_D + 2 * α / (1 - β))
  have hCe_pos : 0 < C_e := by dsimp only [C_e, A_δ, B_δ]; positivity
  obtain ⟨hArg_quarter, _⟩ := truncArg_ge_rpow_quarter hX hδ0 hc₂_pos (by norm_num) (by norm_num)
    (fun m _ ↦ qZero_pos m) qZero_isSlowlyVarying hrho_lt1
  have hu_lim : Tendsto (fun n : ℕ ↦ C_e * log2 (n : ℝ) ^ (-pβ)) atTop (𝓝 0) := by
    simpa using (tendsto_log2_rpow_neg_nhds_zero hpβ_pos).const_mul C_e
  have herr_lim : Tendsto (fun n : ℕ ↦ C_e * log2 (n : ℝ) ^ (1 - β - pβ)) atTop (𝓝 0) := by
    simpa [neg_neg] using
      (tendsto_log2_rpow_neg_nhds_zero (by linarith : 0 < -(1 - β - pβ))).const_mul C_e
  let c₀ : ℝ := Real.exp (-(C_D + 2 * α * C_e / (1 - β)))
  refine thm_main1 hX hδ0 (fun x _ ↦ (Real.exp_pos _).le) hg_mono hmom
    (by norm_num) (by norm_num) (by norm_num) hc₂_pos (fun n hn ↦ (hpel n hn).2)
    (fun _ _ _ _ hmn ↦ qZero_anti hmn) qZero_isSlowlyVarying qZero_sqrt_summable hrho_lt1
    ⟨c₀, Real.exp_pos _, ?_⟩ hZ
  filter_upwards [eventually_ge_atTop 16, hArg_quarter,
    (tendsto_order.mp hu_lim).2 (1 / 2) (by norm_num),
    (tendsto_order.mp herr_lim).2 C_e hCe_pos] with n hn16 harg hu_half herr_le
  have hn1 : 1 ≤ n := by omega
  have hlog2_ge1 : 1 ≤ log2 (n : ℝ) :=
    log2_ge_one_of_two_le (by exact_mod_cast (by omega : 2 ≤ n))
  have hlog2_pos_n : 0 < log2 (n : ℝ) := by linarith
  have h16 : (2 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := (by norm_num : (2 : ℝ) = (16 : ℝ) ^ (1 / 4 : ℝ))
    ▸ Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hn16) (by norm_num)
  let u_n : ℝ := C_e * log2 (n : ℝ) ^ (-pβ)
  have hu_nn : 0 ≤ u_n := by dsimp only [u_n]; positivity
  have hu_le : u_n ≤ 1 / 2 := hu_half.le
  have he_le : A_δ * Real.log (hDelta X μ δ n) + B_δ * Real.log (hD X μ ellUnder k₀ n) ≤
      log2 (n : ℝ) * u_n := by
    have hpow_ge1 : 1 ≤ log2 (n : ℝ) ^ (1 - pβ) := Real.one_le_rpow hlog2_ge1 (by linarith)
    have hhDelta1 := (hhDelta_bound n hn1).trans ((add_le_add (le_mul_of_one_le_right hCΔ0_nn
      hpow_ge1) le_rfl).trans_eq (add_mul C_Δ0 C_Δ1 _).symm)
    have hhD1 : Real.log (hD X μ ellUnder k₀ n) ≤
        (C_D + 2 * α / (1 - β)) * log2 (n : ℝ) ^ (1 - pβ) := by
      have h2 : 2 * α * log2 (n : ℝ) ^ (1 - β) / (1 - β) ≤
          2 * α * log2 (n : ℝ) ^ (1 - pβ) / (1 - β) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hlog2_ge1 (by linarith)) (by positivity)) h1mβ.le
      refine (hhD_bound n hn1).trans ((add_le_add (le_mul_of_one_le_right hCD_nn hpow_ge1)
        h2).trans_eq ?_); ring
    have hpow_split : log2 (n : ℝ) ^ (1 - pβ) = log2 (n : ℝ) * log2 (n : ℝ) ^ (-pβ) := by
      rw [sub_eq_add_neg, Real.rpow_add hlog2_pos_n, Real.rpow_one]
    calc A_δ * Real.log (hDelta X μ δ n) + B_δ * Real.log (hD X μ ellUnder k₀ n)
        ≤ A_δ * ((C_Δ0 + C_Δ1) * log2 (n : ℝ) ^ (1 - pβ)) +
            B_δ * ((C_D + 2 * α / (1 - β)) * log2 (n : ℝ) ^ (1 - pβ)) := by gcongr
      _ = log2 (n : ℝ) * u_n := by dsimp only [u_n, C_e]; rw [hpow_split]; ring
  have h2log_arg : log2 (n : ℝ) * (1 - u_n) ≤ 2 * log2Pos (truncArg X μ ellUnder k₀ δ n) := by
    rw [log2Pos_def, max_eq_left (by linarith [h16.trans harg]), log2_eq_log_div,
      log2_eq_log_div, log_truncArg_eq X μ ellUnder k₀ δ hn1,
      show 2 * (((1 / 2 : ℝ) * Real.log (n : ℝ) - (1 / δ) * Real.log (hDelta X μ δ n) -
        ((2 + δ) / (4 * δ)) * Real.log (hD X μ ellUnder k₀ n)) / Real.log 2) =
        Real.log (n : ℝ) / Real.log 2 -
          (A_δ * Real.log (hDelta X μ δ n) + B_δ * Real.log (hD X μ ellUnder k₀ n)) by
        dsimp only [A_δ, B_δ]; field_simp [hlog2_pos.ne', hδ0.ne']; ring,
      ← log2_eq_log_div]
    linarith only [he_le]
  have hrpow_arg : log2 (n : ℝ) ^ (1 - β) - C_e * log2 (n : ℝ) ^ (1 - β - pβ) ≤
      (2 * log2Pos (truncArg X μ ellUnder k₀ δ n)) ^ (1 - β) := by
    have h1mu_pow : 1 - u_n ≤ (1 - u_n) ^ (1 - β) := (Real.rpow_one (1 - u_n)).symm.trans_le
      (Real.rpow_le_rpow_of_exponent_ge (by linarith) (by linarith) (by linarith))
    have h1 := (mul_le_mul_of_nonneg_left h1mu_pow (Real.rpow_nonneg hlog2_pos_n.le _)).trans
      ((Real.mul_rpow hlog2_pos_n.le (by linarith)).symm.trans_le
        (Real.rpow_le_rpow (mul_nonneg hlog2_pos_n.le (by linarith)) h2log_arg h1mβ.le))
    have h3 : log2 (n : ℝ) ^ (1 - β) * (1 - u_n) =
        log2 (n : ℝ) ^ (1 - β) - C_e * log2 (n : ℝ) ^ (1 - β - pβ) := by
      dsimp only [u_n]; rw [mul_sub, mul_one, ← mul_assoc, mul_comm (log2 (n : ℝ) ^ (1 - β)) C_e,
        mul_assoc, ← Real.rpow_add hlog2_pos_n, ← sub_eq_add_neg]
    linarith only [h1, h3]
  rw [← truncArg_def, ← Real.exp_log (by rw [hD_def]; exact Real.exp_pos _ :
    0 < hD X μ ellUnder k₀ n)]
  dsimp only [c₀, g]; rw [← Real.exp_add, Real.exp_le_exp]
  have hmul_err : 2 * α * (C_e * log2 (n : ℝ) ^ (1 - β - pβ)) / (1 - β) ≤
      2 * α * C_e / (1 - β) := by have := herr_le.le; gcongr
  have hmul_pow : 2 * α * (log2 (n : ℝ) ^ (1 - β) - C_e * log2 (n : ℝ) ^ (1 - β - pβ)) /
      (1 - β) ≤ 2 * α * (2 * log2Pos (truncArg X μ ellUnder k₀ δ n)) ^ (1 - β) / (1 - β) := by
    gcongr
  linarith only [hhD_bound n hn1, hmul_err, hmul_pow,
    show 2 * α * (log2 (n : ℝ) ^ (1 - β) - C_e * log2 (n : ℝ) ^ (1 - β - pβ)) / (1 - β) =
      2 * α * log2 (n : ℝ) ^ (1 - β) / (1 - β) -
        2 * α * (C_e * log2 (n : ℝ) ^ (1 - β - pβ)) / (1 - β) by ring]

/-- Sharp logarithmic and stretched-exponential central limit theorem
(`\label{cor:clt:log:mixing}` in `arXiv:2609.04638v1`): under `\label{condition:Ibragimov}`,
if either the logarithmic condition (a) or the stretched-exponential condition (b) with
$\beta \in (1/2, 1)$ holds, then $S_n / \sigma_n \xrightarrow{d} \mathcal{N}(0, 1)$. -/
theorem cor_clt_log_mixing {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : IbragimovCondition X μ)
    (hcond :
      (∃ α : ℝ, 0 < α ∧
        Integrable (fun ω ↦ X 0 ω ^ 2 * log2Pos |X 0 ω| ^ (2 * α)) μ ∧
        (∀ᶠ n : ℕ in atTop, rhoCoeff X μ n ≤ α * (log2 (n : ℝ))⁻¹)) ∨
      (∃ α β : ℝ, 0 < α ∧ 1 / 2 < β ∧ β < 1 ∧
        Integrable (fun ω ↦ X 0 ω ^ 2 * Real.exp (2 * α * (2 * log2Pos |X 0 ω|) ^ (1 - β) /
          (1 - β))) μ ∧
        (∀ᶠ n : ℕ in atTop, rhoCoeff X μ n ≤ α * (log2 (n : ℝ)) ^ (-β))))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun n : ℕ ↦ fun ω ↦ partialSum X n ω / partialSumStd X μ n) atTop Z (fun _ ↦ μ) P' := by
  rcases hcond with ⟨α, hα, hmom, hrho⟩ | ⟨α, β, hα, hβ_half, hβ1, hmom, hrho⟩
  · exact cor_clt_log_mixing_a hX hα hmom hrho hZ
  · exact cor_clt_log_mixing_b hX hα hβ_half hβ1 hmom hrho hZ

end SharpLogMixingCorollaries

section BorderlineAndNonVacuity

/-- Borderline stretched-exponential central limit theorem (`\label{rem:log(n)^(-beta)}`,
part (ii) in `arXiv:2609.04638v1`): when $\beta + \gamma = 1$ with $\gamma \in (0, 1/2)$,
if $\mathbb{E}[X_0^2 \exp((\log_2^+ |X_0|)^\gamma)] < \infty$ and eventually
$\rho(n) \le \gamma 2^{-(\gamma + 1)} (\log_2^{\vee 2} n)^{-\beta}$, then
$S_n / \sigma_n \xrightarrow{d} \mathcal{N}(0, 1)$. -/
theorem cor_clt_log_mixing_borderline {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : IbragimovCondition X μ)
    {β γ : ℝ} (hβγ : β + γ = 1) (hγ0 : 0 < γ) (hγ_half : γ < 1 / 2)
    (hmom : Integrable (fun ω ↦ X 0 ω ^ 2 * Real.exp (log2Pos |X 0 ω| ^ γ)) μ)
    (hrho : ∀ᶠ n : ℕ in atTop,
      rhoCoeff X μ n ≤ γ * (2 : ℝ) ^ (-(γ + 1)) * (log2Vee2 (n : ℝ)) ^ (-β))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun n : ℕ ↦ fun ω ↦ partialSum X n ω / partialSumStd X μ n) atTop Z (fun _ ↦ μ) P' := by
  let α : ℝ := γ * (2 : ℝ) ^ (-(γ + 1))
  have hpow2 : (2 : ℝ) * (2 : ℝ) ^ (-(γ + 1)) * (2 : ℝ) ^ γ = 1 := by
    rw [mul_assoc, ← Real.rpow_add (by norm_num), show -(γ + 1) + γ = -1 by ring,
      Real.rpow_neg_one]; norm_num
  have hmom' : Integrable (fun ω ↦
      X 0 ω ^ 2 * Real.exp (2 * α * (2 * log2Pos |X 0 ω|) ^ (1 - β) / (1 - β))) μ := by
    refine hmom.congr (Eventually.of_forall fun ω ↦ ?_); dsimp only
    rw [show 2 * α * (2 * log2Pos |X 0 ω|) ^ (1 - β) / (1 - β) = log2Pos |X 0 ω| ^ γ by
      rw [show 1 - β = γ by linarith, Real.mul_rpow (by norm_num) (log2Pos_nonneg _),
        show 2 * α * ((2 : ℝ) ^ γ * log2Pos |X 0 ω| ^ γ) / γ =
          (2 * (2 : ℝ) ^ (-(γ + 1)) * (2 : ℝ) ^ γ) * (γ / γ) * log2Pos |X 0 ω| ^ γ by
          dsimp only [α]; ring, hpow2, div_self hγ0.ne', one_mul, one_mul]]
  have hrho' : ∀ᶠ n : ℕ in atTop, rhoCoeff X μ n ≤ α * (log2 (n : ℝ)) ^ (-β) := by
    filter_upwards [eventually_ge_atTop 2, hrho] with n hn2 hn_rho
    rwa [log2Vee2_def, max_eq_left (by exact_mod_cast hn2)] at hn_rho
  exact cor_clt_log_mixing_b hX (by dsimp only [α]; positivity) (by linarith) (by linarith)
    hmom' hrho' hZ

/-- Non-vacuity check instantiating `peligrad_1987_clt_cor12`, `cor_clt_log_mixing`, and
`cor_clt_log_mixing_borderline` on `exists_rademacher_ibragimov_witness`. -/
theorem rademacher_witness_satisfies_log_mixing_clts :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : @Measure Ω mΩ) (X : ℤ → Ω → ℝ)
      (hμ : @IsProbabilityMeasure Ω mΩ μ),
      @TendstoInDistribution ℕ ℝ ℝ (fun _ ↦ Ω) (fun _ ↦ mΩ) _ _ _ _
        (fun n ω ↦ partialSum X n ω / @partialSumStd Ω mΩ X μ n)
        atTop (id : ℝ → ℝ) (fun _ ↦ μ) (fun _ ↦ hμ) (gaussianReal 0 1) inferInstance := by
  obtain ⟨Ω, mΩ, μ, X, hμ, hX, _, hrho_zero, _, hG_int⟩ := exists_rademacher_ibragimov_witness
  have hrho_log : ∀ᶠ n : ℕ in atTop, rhoCoeff X μ n ≤ (1 : ℝ) * (log2 (n : ℝ))⁻¹ := by
    filter_upwards [eventually_ge_atTop 2] with n hn2; rw [rhoCoeff_def, hrho_zero n (by omega)]
    have : 0 ≤ log2 (n : ℝ) := log2_nonneg (by exact_mod_cast (by omega : 1 ≤ n)); positivity
  have hZ := (MeasurePreserving.id (gaussianReal 0 1)).hasLaw
  have _h_cor := @cor_clt_log_mixing Ω mΩ X μ hμ hX
    (Or.inl ⟨1, one_pos, hG_int _ (measurable_log2Pos.pow_const _), hrho_log⟩)
    ℝ inferInstance (gaussianReal 0 1) inferInstance (id : ℝ → ℝ) hZ
  have _h_bord := @cor_clt_log_mixing_borderline Ω mΩ X μ hμ hX (3 / 4) (1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (hG_int _ (measurable_log2Pos.pow_const _).exp)
    (by filter_upwards [eventually_ge_atTop 1] with n hn1; rw [rhoCoeff_def, hrho_zero n hn1]
        have : 1 ≤ log2Vee2 (n : ℝ) := log2Vee2_ge_one (n : ℝ); positivity)
    ℝ inferInstance (gaussianReal 0 1) inferInstance (id : ℝ → ℝ) hZ
  exact ⟨Ω, mΩ, μ, X, hμ, @peligrad_1987_clt_cor12 Ω mΩ X μ hμ hX
    (Or.inl ⟨1 / 2, 1, by norm_num, by norm_num, one_pos,
      hG_int _ (measurable_log2Pos.pow_const _), hrho_log⟩)
    ℝ inferInstance (gaussianReal 0 1) inferInstance (id : ℝ → ℝ) hZ⟩

end BorderlineAndNonVacuity

end Papers.arxiv_2609_04638
