module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satya N. Majumdar, Sanjib Sabhapandit,
   Gregory Schehr, "Emergence of Correlations Between Records and Maximum in Random Time
   Series", arXiv:2610.23217 (v1), https://arxiv.org/abs/2610.23217. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_23217.Defs
public import Papers.arxiv_2610_23217.ShapeTransition
public import Papers.arxiv_2610_23217.RandomRecordLimit
public import Papers.arxiv_2610_23217.GeneralTailDecay

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Stretched-Exponential Tail Decay for Record-Maximum Covariance

This module formalizes the universal `ν = 1` logarithmic power-law decay exponents
`log C_q(n) / log n → -1` and `log C(t) / log t → -1` for general stretched-exponential /
sub-exponential wet-day densities `-log f(x) / x^γ → a` (`γ > 0`, `a > 0`) in Majumdar,
Sabhapandit, and Schehr (`arXiv:2610.23217v1`).

## Main declarations

- `Papers.«arxiv-2610.23217».tendsto_log_explicitRecordMaxCov_stretchedExp_div_log`: discrete
  universal exponent `log C_q(n) / log n → -1` (`0 < q < 1`).
- `Papers.«arxiv-2610.23217».tendsto_log_randomRecordCov_stretchedExp_div_log`: continuous
  random-record-model universal exponent `log C(t) / log t → -1`.

## Source correspondence

- `Draft_prl_sub.tex`, Main Text (lines 63–64, 122, 165–167, 187, 228): universal asymptotic
  power-law decay `C_q(n) ~ n^{-1}` and `C(t) ~ t^{-1}` (`ν = 1`, up to logarithmic factors) for
  general stretched-exponential wet-day densities `f(x) ~ exp(-a x^γ)`.

-/

public section

noncomputable section

open Finset Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2610_23217

/-! ### 1. Private Analytic, Survival, and Window Helpers -/

private lemma setIntegral_Ioc_const {a b c : ℝ} (hab : a ≤ b) :
    ∫ _ in Set.Ioc a b, c = (b - a) * c := by
  rw [setIntegral_const, Measure.real, Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab), smul_eq_mul]

private lemma one_sub_exp_neg_div_nonneg {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (1 - Real.exp (-u)) / u :=
  div_nonneg (by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)]) hu

private lemma one_sub_exp_neg_div_le_one {u : ℝ} (hu : 0 < u) :
    (1 - Real.exp (-u)) / u ≤ 1 := by
  rw [div_le_one hu]; linarith [Real.add_one_le_exp (-u)]

private lemma integrableOn_einKernel (x : ℝ) :
    IntegrableOn (fun u : ℝ ↦ (1 - Real.exp (-u)) / u) (Set.Ioc 0 x) := by
  by_cases hx : x ≤ 0
  · simp [Set.Ioc_eq_empty_of_le hx]
  · push Not at hx
    refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Real.norm_of_nonneg (one_sub_exp_neg_div_nonneg hu.1.le)]
    exact one_sub_exp_neg_div_le_one hu.1

private lemma einFunc_sub_einFunc_eq {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    einFunc y - einFunc x = ∫ u in Set.Ioc x y, (1 - Real.exp (-u)) / u := by
  rw [einFunc_def, einFunc_def, ← Set.Ioc_union_Ioc_eq_Ioc hx hxy,
    setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (integrableOn_einKernel x)
      ((integrableOn_einKernel y).mono_set (Set.Ioc_subset_Ioc_left hx))]
  ring

private lemma tendsto_rpow_log_div_self_atTop (p : ℝ) :
    Tendsto (fun x : ℝ ↦ (Real.log x) ^ p / x) atTop (nhds 0) := by
  let m : ℕ := ⌈max p 0⌉₊
  have hpm : p ≤ (m : ℝ) := (le_max_left p 0).trans (Nat.le_ceil _)
  have hlim : Tendsto (fun x : ℝ ↦ Real.log x ^ m / (1 * x + 0)) atTop (nhds 0) :=
    Real.tendsto_pow_log_div_mul_add_atTop 1 0 m one_ne_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
    have hx1 : 1 ≤ x := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hx
    exact div_nonneg (Real.rpow_nonneg (Real.log_nonneg hx1) p) (by linarith)
  · filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
    have hlog1 : 1 ≤ Real.log x := by
      have := Real.log_le_log (Real.exp_pos 1) hx
      rwa [Real.log_exp] at this
    have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx
    rw [one_mul, add_zero, ← Real.rpow_natCast]
    exact div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hlog1 hpm) hx0.le

private lemma tendsto_cube_mul_pow_half {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 3 * q ^ (n / 2)) atTop (nhds 0) := by
  have hdiv2 : Tendsto (fun n : ℕ ↦ n / 2) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun n hn ↦ by omega⟩
  have hlim : Tendsto (fun n : ℕ ↦ 27 * (((n / 2 : ℕ) : ℝ) ^ 3 * q ^ (n / 2)))
      atTop (nhds 0) := by
    simpa using ((tendsto_pow_const_mul_const_pow_of_lt_one 3 hq0 hq1).comp hdiv2).const_mul 27
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards [eventually_ge_atTop 2] with n hn2
  have hn_le : (n : ℝ) ≤ 3 * ((n / 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : n ≤ 3 * (n / 2))
  have hcube : (n : ℝ) ^ 3 ≤ 27 * ((n / 2 : ℕ) : ℝ) ^ 3 := by
    have := pow_le_pow_left₀ (Nat.cast_nonneg n) hn_le 3
    linarith [show (3 * ((n / 2 : ℕ) : ℝ)) ^ 3 = 27 * ((n / 2 : ℕ) : ℝ) ^ 3 by ring]
  nlinarith [pow_nonneg hq0 (n / 2)]

private lemma stretchedExp_params {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) :
    ∃ b₁' b₁ b₂ b₂' : ℝ,
      0 < b₁' ∧ b₁' < b₁ ∧ b₁ < a ∧ a < b₂ ∧ b₂ < b₂' ∧
        1 - δ < b₁' / b₂' ∧ 2 - b₁ / b₂' < 1 + δ := by
  let ε : ℝ := min (1 / 4) (δ / 4)
  have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε1 : ε ≤ 1 / 4 := min_le_left _ _
  have hεδ : ε ≤ δ / 4 := min_le_right _ _
  refine ⟨(1 - ε) * a, (1 - ε / 2) * a, (1 + ε / 2) * a, (1 + ε) * a,
    mul_pos (by linarith) ha, by nlinarith, by nlinarith, by nlinarith, by nlinarith, ?_, ?_⟩
  · have h1ε : 0 < 1 + ε := by linarith
    rw [mul_div_mul_right _ _ ha.ne', lt_div_iff₀ h1ε]
    linarith [mul_pos hδ hε0]
  · have h1ε : 0 < 1 + ε := by linarith
    have hlt : (1 - ε) / (1 + ε) < (1 - ε / 2) / (1 + ε) :=
      div_lt_div_of_pos_right (by linarith) h1ε
    have hlo : 1 - δ < (1 - ε) / (1 + ε) := by
      rw [lt_div_iff₀ h1ε]; linarith [mul_pos hδ hε0]
    rw [mul_div_mul_right _ _ ha.ne']
    linarith

private lemma stretchedExp_survival_bounds {f : ℝ → ℝ}
    (hf_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ f x)
    (hf_int : IntegrableOn f (Set.Ioi 0)) {γ : ℝ} (hγ : 0 < γ)
    (hf_pos : ∀ᶠ x in atTop, 0 < f x) {a b₁' b₁ b₂ b₂' : ℝ}
    (hf_tail : Tendsto (fun x : ℝ ↦ -Real.log (f x) / x ^ γ) atTop (nhds a))
    (hb₁' : 0 < b₁') (hb₁ : b₁' < b₁) (hb₁a : b₁ < a) (hab₂ : a < b₂) (hb₂ : b₂ < b₂') :
    ∃ X₀ K₁ : ℝ, 1 ≤ X₀ ∧ 1 ≤ K₁ ∧
      (∀ x : ℝ, X₀ ≤ x → f x ≤ Real.exp (-b₁ * x ^ γ)) ∧
      (∀ M : ℝ, X₀ ≤ M → Real.exp (-b₂' * M ^ γ) ≤ wetSurvival f M ∧
        wetSurvival f M ≤ K₁ * Real.exp (-b₁' * M ^ γ)) := by
  have hb₂0 : 0 < b₂ := hb₁'.trans (hb₁.trans (hb₁a.trans hab₂))
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp
    (hf_pos.and (hf_tail.eventually (Ioo_mem_nhds hb₁a hab₂)))
  have hrpow_lim : Tendsto (fun M : ℝ ↦ (1 + M⁻¹) ^ γ) atTop (nhds 1) := by
    simpa [Real.one_rpow] using
      ((tendsto_const_nhds (x := (1 : ℝ))).add tendsto_inv_atTop_zero).rpow_const
        (Or.inl (by norm_num : (1 : ℝ) + 0 ≠ 0)) (p := γ)
  obtain ⟨X₂, hX₂⟩ := eventually_atTop.mp
    (hrpow_lim.eventually (gt_mem_nhds ((one_lt_div hb₂0).mpr hb₂)))
  let X₀ : ℝ := max 1 (max X₁ X₂)
  have hX₀1 : 1 ≤ X₀ := le_max_left _ _
  have hX₀0 : 0 < X₀ := lt_of_lt_of_le zero_lt_one hX₀1
  have hfx_le : ∀ x : ℝ, X₀ ≤ x → f x ≤ Real.exp (-b₁ * x ^ γ) := fun x hx ↦ by
    obtain ⟨hfx, hlo, _⟩ := hX₁ x (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx)
    have hx0 : 0 < x := lt_of_lt_of_le hX₀0 hx
    rw [← Real.exp_log hfx]
    exact Real.exp_le_exp.mpr
      (by linarith [(lt_div_iff₀ (Real.rpow_pos_of_pos hx0 γ)).mp hlo])
  have hfx_ge : ∀ x : ℝ, X₀ ≤ x → Real.exp (-b₂ * x ^ γ) ≤ f x := fun x hx ↦ by
    obtain ⟨hfx, _, hhi⟩ := hX₁ x (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx)
    have hx0 : 0 < x := lt_of_lt_of_le hX₀0 hx
    rw [← Real.exp_log hfx]
    exact Real.exp_le_exp.mpr
      (by linarith [(div_lt_iff₀ (Real.rpow_pos_of_pos hx0 γ)).mp hhi])
  obtain ⟨_, hsurv_le⟩ := wetSurvival_le_exp_of_density_le hf_int hγ hb₁' hb₁ hX₀0 hfx_le
  let K₁ : ℝ := max 1 (∫ x in Set.Ioi (0 : ℝ), Real.exp (-(b₁ - b₁') * x ^ γ))
  refine ⟨X₀, K₁, hX₀1, le_max_left _ _, hfx_le, fun M hM ↦ ⟨?_, ?_⟩⟩
  · have hM0 : 0 < M := lt_of_lt_of_le hX₀0 hM
    have hMγ : 0 < M ^ γ := Real.rpow_pos_of_pos hM0 γ
    have hratio := (hX₂ M (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hM)).le
    have hdiv_eq : (1 + M⁻¹) ^ γ = (M + 1) ^ γ / M ^ γ := by
      rw [show 1 + M⁻¹ = (M + 1) / M by field_simp [hM0.ne'], Real.div_rpow (by linarith) hM0.le]
    rw [hdiv_eq] at hratio
    have hmul_b : b₂ * (M + 1) ^ γ ≤ b₂' * M ^ γ := by
      have := (div_le_div_iff₀ hMγ hb₂0).mp hratio
      linarith
    have hexp_le : Real.exp (-b₂' * M ^ γ) ≤ Real.exp (-b₂ * (M + 1) ^ γ) :=
      Real.exp_le_exp.mpr (by linarith)
    have hint_Ioc :
        ∫ _ in Set.Ioc M (M + 1), Real.exp (-b₂ * (M + 1) ^ γ) ≤
          ∫ x in Set.Ioc M (M + 1), f x := by
      refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        (hf_int.mono_set (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi hM0.le)))
        measurableSet_Ioc fun x hx ↦ ?_
      have hpow : x ^ γ ≤ (M + 1) ^ γ := Real.rpow_le_rpow (lt_trans hM0 hx.1).le hx.2 hγ.le
      have hexp_x : Real.exp (-b₂ * (M + 1) ^ γ) ≤ Real.exp (-b₂ * x ^ γ) :=
        Real.exp_le_exp.mpr (by nlinarith)
      exact hexp_x.trans (hfx_ge x (le_trans hM hx.1.le))
    have hint_mono : ∫ x in Set.Ioc M (M + 1), f x ≤ wetSurvival f M := by
      rw [wetSurvival_def]
      exact setIntegral_mono_set (hf_int.mono_set (Set.Ioi_subset_Ioi hM0.le))
        (ae_mono (Measure.restrict_mono (Set.Ioi_subset_Ioi hM0.le) le_rfl) hf_nonneg)
        (Eventually.of_forall fun _ hx ↦ hx.1)
    rw [setIntegral_Ioc_const (by linarith : M ≤ M + 1), show M + 1 - M = 1 by ring, one_mul]
      at hint_Ioc
    exact hexp_le.trans (hint_Ioc.trans hint_mono)
  · exact (hsurv_le M hM).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)

private lemma stretchedExp_exists_window {f : ℝ → ℝ}
    (hf_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ f x)
    (hf_int : IntegrableOn f (Set.Ioi 0)) {γ : ℝ} (hγ : 0 < γ)
    {X₀ b₁ b₂' R : ℝ} (hX₀ : 1 ≤ X₀) (hb₁ : 0 < b₁) (hb₂' : 0 < b₂')
    (hf_le : ∀ x : ℝ, X₀ ≤ x → f x ≤ Real.exp (-b₁ * x ^ γ))
    (hsurv_lo : ∀ M : ℝ, X₀ ≤ M → Real.exp (-b₂' * M ^ γ) ≤ wetSurvival f M)
    (hR2 : 2 ≤ R) (hRX₀ : (wetSurvival f X₀)⁻¹ ≤ R) :
    ∃ A : ℝ, X₀ ≤ A ∧
      ∀ M ∈ Set.Ioc A (A + (1 / 2) * R ^ (-(1 - b₁ / b₂'))),
        1 / (2 * R) ≤ wetSurvival f M ∧ wetSurvival f M ≤ 1 / R := by
  have hsX₀ : 0 < wetSurvival f X₀ := lt_of_lt_of_le (Real.exp_pos _) (hsurv_lo X₀ le_rfl)
  have hR0 : 0 < R := by linarith
  have hinv_le : 1 / R ≤ wetSurvival f X₀ := by
    rw [one_div]; exact inv_le_of_inv_le₀ hsX₀ hRX₀
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp
    ((tendsto_wetSurvival_atTop hf_int).eventually (gt_mem_nhds (by positivity : 0 < 1 / R)))
  let M_far : ℝ := max X₀ M₁
  have hfar_le : wetSurvival f M_far ≤ 1 / R := (hM₁ M_far (le_max_right _ _)).le
  have hcont : ContinuousOn (wetSurvival f) (Set.Icc X₀ M_far) :=
    (continuousOn_wetSurvival hf_int).mono fun _ hx ↦ le_trans (by linarith : (0 : ℝ) ≤ X₀) hx.1
  obtain ⟨A, hA_mem, hA_eq⟩ :=
    intermediate_value_Icc' (le_max_left X₀ M₁) hcont ⟨hfar_le, hinv_le⟩
  have hA_exp : Real.exp (-b₁ * A ^ γ) ≤ R ^ (-(b₁ / b₂')) := by
    have h1 := Real.rpow_le_rpow (Real.exp_pos _).le
      ((hsurv_lo A hA_mem.1).trans_eq hA_eq) (div_pos hb₁ hb₂').le
    rw [← Real.exp_mul, show (-b₂' * A ^ γ) * (b₁ / b₂') = -b₁ * A ^ γ by field_simp [hb₂'.ne'],
      one_div, Real.inv_rpow hR0.le, ← Real.rpow_neg hR0.le] at h1
    exact h1
  refine ⟨A, hA_mem.1, fun M hM ↦ ?_⟩
  have hA0 : 0 ≤ A := by linarith [hA_mem.1]
  have hAM : A < M := hM.1
  have hM0 : 0 ≤ M := hA0.trans hAM.le
  refine ⟨?_, (wetSurvival_antitoneOn hf_nonneg hf_int hA0 hM0 hAM.le).trans_eq hA_eq⟩
  have hint_le : ∫ x in Set.Ioc A M, f x ≤ ∫ _ in Set.Ioc A M, R ^ (-(b₁ / b₂')) := by
    refine setIntegral_mono_on
      (hf_int.mono_set (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi (by linarith))))
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun x hx ↦ ?_
    have hfx := hf_le x (le_trans hA_mem.1 hx.1.le)
    have hexp : Real.exp (-b₁ * x ^ γ) ≤ Real.exp (-b₁ * A ^ γ) :=
      Real.exp_le_exp.mpr
        (by nlinarith [Real.rpow_le_rpow hA0 hx.1.le hγ.le])
    exact hfx.trans (hexp.trans hA_exp)
  rw [setIntegral_Ioc_const hAM.le] at hint_le
  have hMA : M - A ≤ (1 / 2) * R ^ (-(1 - b₁ / b₂')) := by linarith [hM.2]
  have hprod : (M - A) * R ^ (-(b₁ / b₂')) ≤ 1 / (2 * R) := by
    calc
      (M - A) * R ^ (-(b₁ / b₂'))
        ≤ ((1 / 2) * R ^ (-(1 - b₁ / b₂'))) * R ^ (-(b₁ / b₂')) :=
          mul_le_mul_of_nonneg_right hMA (Real.rpow_nonneg hR0.le _)
      _ = (1 / 2) * (R ^ (-(1 - b₁ / b₂')) * R ^ (-(b₁ / b₂'))) := by ring
      _ = (1 / 2) * R ^ (-1 : ℝ) := by
          rw [← Real.rpow_add hR0, show -(1 - b₁ / b₂') + -(b₁ / b₂') = (-1 : ℝ) by ring]
      _ = 1 / (2 * R) := by rw [Real.rpow_neg_one]; ring
  have hhalf : 1 / R - 1 / (2 * R) = 1 / (2 * R) := by ring
  linarith [wetSurvival_sub_wetSurvival hf_int hA0 hAM.le, hA_eq]

private noncomputable def tailCutoffB₂ (γ b₁' K₁ R : ℝ) : ℝ :=
  (2 * Real.log (K₁ * R) / b₁') ^ (1 / γ)

private lemma tailCutoffB₂_bounds {γ b₁' K₁ R : ℝ} (hγ : 0 < γ) (hb₁' : 0 < b₁')
    (hK₁ : 1 ≤ K₁) (hR2 : 2 ≤ R) :
    0 < tailCutoffB₂ γ b₁' K₁ R ∧
      (tailCutoffB₂ γ b₁' K₁ R) ^ γ = 2 * Real.log (K₁ * R) / b₁' ∧
      tailCutoffB₂ γ b₁' K₁ R ≤
        (2 * (1 + Real.log K₁ / Real.log 2) / b₁') ^ (1 / γ) * (Real.log R) ^ (1 / γ) := by
  have hKR : 1 < K₁ * R := by nlinarith
  have hlogKR : 0 < Real.log (K₁ * R) := Real.log_pos hKR
  have harg : 0 < 2 * Real.log (K₁ * R) / b₁' := by positivity
  refine ⟨Real.rpow_pos_of_pos harg _, ?_, ?_⟩
  · dsimp only [tailCutoffB₂]; rw [one_div, Real.rpow_inv_rpow harg.le hγ.ne']
  · have hK₁0 : 0 < K₁ := by linarith
    have hR0 : 0 < R := by linarith
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogR : Real.log 2 ≤ Real.log R := Real.log_le_log (by norm_num) hR2
    have hlogK₁ : Real.log K₁ ≤ (Real.log K₁ / Real.log 2) * Real.log R := by
      have h1 : Real.log K₁ = (Real.log K₁ / Real.log 2) * Real.log 2 := by
        field_simp [hlog2.ne']
      conv_lhs => rw [h1]
      exact mul_le_mul_of_nonneg_left hlogR (div_nonneg (Real.log_nonneg hK₁) hlog2.le)
    have hlog_sum : Real.log (K₁ * R) ≤ (1 + Real.log K₁ / Real.log 2) * Real.log R := by
      rw [Real.log_mul hK₁0.ne' hR0.ne']; linarith
    have hle_arg :
        2 * Real.log (K₁ * R) / b₁' ≤
          (2 * (1 + Real.log K₁ / Real.log 2) / b₁') * Real.log R := by
      calc
        2 * Real.log (K₁ * R) / b₁' = (2 / b₁') * Real.log (K₁ * R) := by ring
        _ ≤ (2 / b₁') * ((1 + Real.log K₁ / Real.log 2) * Real.log R) :=
          mul_le_mul_of_nonneg_left hlog_sum (div_nonneg zero_le_two hb₁'.le)
        _ = (2 * (1 + Real.log K₁ / Real.log 2) / b₁') * Real.log R := by ring
    have hlogR_nn : 0 ≤ Real.log R := le_trans hlog2.le hlogR
    have hpref_nn : 0 ≤ 2 * (1 + Real.log K₁ / Real.log 2) / b₁' :=
      div_nonneg (mul_nonneg zero_le_two
        (by linarith [div_nonneg (Real.log_nonneg hK₁) hlog2.le])) hb₁'.le
    dsimp only [tailCutoffB₂]
    calc
      (2 * Real.log (K₁ * R) / b₁') ^ (1 / γ)
        ≤ ((2 * (1 + Real.log K₁ / Real.log 2) / b₁') * Real.log R) ^ (1 / γ) :=
          Real.rpow_le_rpow harg.le hle_arg (by positivity)
      _ = (2 * (1 + Real.log K₁ / Real.log 2) / b₁') ^ (1 / γ) * (Real.log R) ^ (1 / γ) :=
          Real.mul_rpow hpref_nn hlogR_nn

private lemma stretchedExp_tail_far_bound {f : ℝ → ℝ} {γ X₀ b₁' K₁ R M : ℝ}
    (hγ : 0 < γ) (hb₁' : 0 < b₁') (hK₁ : 1 ≤ K₁) (hR2 : 2 ≤ R)
    (hsurv_hi : ∀ M : ℝ, X₀ ≤ M → wetSurvival f M ≤ K₁ * Real.exp (-b₁' * M ^ γ))
    (hMX₀ : X₀ ≤ M) (hMB₂ : tailCutoffB₂ γ b₁' K₁ R ≤ M) :
    wetSurvival f M ≤ (1 / R) * Real.exp (-(b₁' / 2) * M ^ γ) := by
  obtain ⟨hB₂0, hB₂_pow, _⟩ := tailCutoffB₂_bounds hγ hb₁' hK₁ hR2
  have hMγ : (tailCutoffB₂ γ b₁' K₁ R) ^ γ ≤ M ^ γ := Real.rpow_le_rpow hB₂0.le hMB₂ hγ.le
  have hhalf_ge : Real.log (K₁ * R) ≤ (b₁' / 2) * M ^ γ := by
    have h1 := mul_le_mul_of_nonneg_left hMγ (half_pos hb₁').le
    rw [hB₂_pow] at h1
    linarith [show (b₁' / 2) * (2 * Real.log (K₁ * R) / b₁') = Real.log (K₁ * R) by
      field_simp [hb₁'.ne']]
  have hKR0 : 0 < K₁ * R := by nlinarith
  calc
    wetSurvival f M ≤ K₁ * Real.exp (-b₁' * M ^ γ) := hsurv_hi M hMX₀
    _ = K₁ * (Real.exp (-((b₁' / 2) * M ^ γ)) * Real.exp (-(b₁' / 2) * M ^ γ)) := by
        rw [← Real.exp_add]; congr 2; ring
    _ ≤ K₁ * (Real.exp (-Real.log (K₁ * R)) * Real.exp (-(b₁' / 2) * M ^ γ)) := by gcongr
    _ = (1 / R) * Real.exp (-(b₁' / 2) * M ^ γ) := by
        rw [Real.exp_neg, Real.exp_log hKR0]; field_simp [show K₁ ≠ 0 by linarith,
          show R ≠ 0 by linarith]

/-! ### 2. Discrete Universal Power-Law Exponent (`log C_q(n) / log n → -1`) -/

private lemma explicitRecordMaxCov_stretchedExp_lower {f : ℝ → ℝ}
    (hf_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ f x)
    (hf_int : IntegrableOn f (Set.Ioi 0)) (hf_norm : ∫ x in Set.Ioi 0, f x = 1)
    (hint_surv : IntegrableOn (wetSurvival f) (Set.Ioi 0))
    {γ X₀ b₁ b₂' q : ℝ} (hγ : 0 < γ) (hX₀ : 1 ≤ X₀) (hb₁ : 0 < b₁) (hb₂' : 0 < b₂')
    (hq0 : 0 < q) (hq1 : q < 1)
    (hf_le : ∀ x : ℝ, X₀ ≤ x → f x ≤ Real.exp (-b₁ * x ^ γ))
    (hsurv_lo : ∀ M : ℝ, X₀ ≤ M → Real.exp (-b₂' * M ^ γ) ≤ wetSurvival f M) :
    ∃ c_lo : ℝ, 0 < c_lo ∧ ∀ᶠ n : ℕ in atTop,
      c_lo * (Real.log (n : ℝ)) ^ (0 : ℝ) / (n : ℝ) ^ (2 - b₁ / b₂') ≤
        explicitRecordMaxCov q f n := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  let c_lo : ℝ := (q * Real.exp (-1) / 8) * (1 - q) ^ (-(1 - b₁ / b₂'))
  have hc_lo : 0 < c_lo := by positivity
  refine ⟨c_lo, hc_lo, ?_⟩
  have hpow_lim : Tendsto (fun n : ℕ ↦ (1 - 1 / (n : ℝ)) ^ n) atTop (nhds (Real.exp (-1))) := by
    have harg : Tendsto (fun n : ℕ ↦ (n : ℝ) * (-(n : ℝ)⁻¹)) atTop (nhds (-1)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hn0]
    simpa [sub_eq_add_neg, one_div] using Real.tendsto_one_add_pow_exp_of_tendsto harg
  have hR_lim : Tendsto (fun n : ℕ ↦ (1 - q) * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop h1q
  have hsum : ∀ M ∈ Set.Ioi (0 : ℝ), wetCdf f M + wetSurvival f M = 1 := fun _ hM ↦
    wetCdf_add_wetSurvival_eq_one hf_int hf_norm hM.out.le
  have hnonneg : ∀ M ∈ Set.Ioi (0 : ℝ), 0 ≤ wetSurvival f M := fun _ hM ↦
    wetSurvival_nonneg_of_ae hf_nonneg hM.out.le
  have hle1 : ∀ M ∈ Set.Ioi (0 : ℝ), wetSurvival f M ≤ 1 := fun _ hM ↦
    wetSurvival_le_one hf_nonneg hf_int hf_norm hM.out.le
  filter_upwards [eventually_ge_atTop 1,
    hR_lim.eventually (eventually_ge_atTop (max 2 (wetSurvival f X₀)⁻¹)),
    hpow_lim.eventually (lt_mem_nhds (half_lt_self (Real.exp_pos (-1))))]
    with n hn1 hR_ge hpow_ge
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  let R : ℝ := (1 - q) * (n : ℝ)
  have hR2 : 2 ≤ R := le_trans (le_max_left _ _) hR_ge
  have hR0 : 0 < R := by linarith
  obtain ⟨A, hA_ge, hwin⟩ := stretchedExp_exists_window hf_nonneg hf_int hγ hX₀ hb₁ hb₂'
    hf_le hsurv_lo hR2 (le_trans (le_max_right _ _) hR_ge)
  let Δ : ℝ := (1 / 2) * R ^ (-(1 - b₁ / b₂'))
  have hΔ : 0 < Δ := by positivity
  obtain ⟨hi_cov, hC_eq⟩ := explicitRecordMaxCov_eq_integral_covTermSum hq0.le hq1.le
    hsum hnonneg hle1 hint_surv n
  have hsub : Set.Ioc A (A + Δ) ⊆ Set.Ioi 0 := fun _ hx ↦
    lt_of_lt_of_le (by linarith : (0 : ℝ) < X₀) (le_trans hA_ge hx.1.le)
  have hpt : ∀ M ∈ Set.Ioc A (A + Δ),
      (q * Real.exp (-1) / 4) / (n : ℝ) ≤ covTermSum q f n M := fun M hM ↦ by
    obtain ⟨hs_lo, hs_hi⟩ := hwin M hM
    have hM0 : 0 < M := hsub hM
    obtain ⟨hg_eq, hg0, hg1⟩ :=
      mixedCdf_mem_Icc_of_survival hq0.le hq1.le (hsum M hM0) (hnonneg M hM0) (hle1 M hM0)
    have h1g_lo : 1 / (2 * (n : ℝ)) ≤ 1 - mixedCdf q f M := by
      rw [hg_eq, sub_sub_cancel]
      have h1 := mul_le_mul_of_nonneg_left hs_lo h1q.le
      rwa [show (1 - q) * (1 / (2 * R)) = 1 / (2 * (n : ℝ)) by
        dsimp only [R]; field_simp [h1q.ne', hn0.ne']] at h1
    have hg_lo : 1 - 1 / (n : ℝ) ≤ mixedCdf q f M := by
      rw [hg_eq]
      have h1 := mul_le_mul_of_nonneg_left hs_hi h1q.le
      rw [show (1 - q) * (1 / R) = 1 / (n : ℝ) by
        dsimp only [R]; field_simp [h1q.ne', hn0.ne']] at h1
      linarith
    have h0n : 0 ≤ 1 - 1 / (n : ℝ) := sub_nonneg.mpr ((div_le_one hn0).mpr
      (by exact_mod_cast hn1))
    have h1n : 1 - 1 / (n : ℝ) ≤ 1 := sub_le_self 1 (by positivity)
    have hpow_g : (1 - 1 / (n : ℝ)) ^ n ≤ mixedCdf q f M ^ (n - 1) :=
      (pow_le_pow_of_le_one h0n h1n (Nat.sub_le n 1)).trans
        (pow_le_pow_left₀ h0n hg_lo (n - 1))
    have hterm_nn : ∀ k ∈ Finset.Icc 1 n,
        0 ≤ (q ^ k / (k : ℝ)) * (mixedCdf q f M ^ (n - k) - mixedCdf q f M ^ n) := fun k _ ↦
      mul_nonneg (by positivity) (sub_nonneg.mpr (pow_le_pow_of_le_one hg0 hg1 (Nat.sub_le n k)))
    have hsingle := Finset.single_le_sum hterm_nn (Finset.mem_Icc.mpr ⟨le_rfl, hn1⟩)
    rw [covTermSum_def]
    have hpow_n : mixedCdf q f M ^ n = mixedCdf q f M ^ (n - 1) * mixedCdf q f M := by
      rw [← pow_succ, Nat.sub_add_cancel hn1]
    have hsingle' : q * (mixedCdf q f M ^ (n - 1) * (1 - mixedCdf q f M)) ≤
        ∑ k ∈ Finset.Icc 1 n,
          (q ^ k / (k : ℝ)) * (mixedCdf q f M ^ (n - k) - mixedCdf q f M ^ n) := by
      refine hsingle.trans_eq' ?_
      rw [pow_one, Nat.cast_one, div_one, hpow_n]; ring
    have hprod_lo : (Real.exp (-1) / 2) * (1 / (2 * (n : ℝ))) ≤
        mixedCdf q f M ^ (n - 1) * (1 - mixedCdf q f M) :=
      mul_le_mul (le_trans hpow_ge.le hpow_g) h1g_lo (by positivity) (pow_nonneg hg0 _)
    have hq_mul := mul_le_mul_of_nonneg_left hprod_lo hq0.le
    rw [show q * ((Real.exp (-1) / 2) * (1 / (2 * (n : ℝ)))) = (q * Real.exp (-1) / 4) / (n : ℝ)
      by ring] at hq_mul
    exact hq_mul.trans hsingle'
  have hint_lo : Δ * ((q * Real.exp (-1) / 4) / (n : ℝ)) ≤ explicitRecordMaxCov q f n := by
    rw [hC_eq]
    have h1 : ∫ _ in Set.Ioc A (A + Δ), (q * Real.exp (-1) / 4) / (n : ℝ) ≤
        ∫ M in Set.Ioc A (A + Δ), covTermSum q f n M :=
      setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        (hi_cov.mono_set hsub) measurableSet_Ioc hpt
    have h2 : ∫ M in Set.Ioc A (A + Δ), covTermSum q f n M ≤
        ∫ M in Set.Ioi 0, covTermSum q f n M :=
      setIntegral_mono_set hi_cov ((ae_restrict_mem measurableSet_Ioi).mono fun M hM ↦
        (covTermSum_nonneg_and_le hq0.le hq1 (hsum M hM) (hnonneg M hM) (hle1 M hM) n).1)
        (Eventually.of_forall hsub)
    rw [setIntegral_Ioc_const (by linarith), show A + Δ - A = Δ by ring] at h1
    exact h1.trans h2
  refine hint_lo.trans_eq' ?_
  have hrpow_split : R ^ (-(1 - b₁ / b₂')) =
      (1 - q) ^ (-(1 - b₁ / b₂')) * (n : ℝ) ^ (-(1 - b₁ / b₂')) := by
    dsimp only [R]; exact Real.mul_rpow h1q.le hn0.le
  have hdiv_rpow : (n : ℝ) ^ (-(1 - b₁ / b₂')) / (n : ℝ) = ((n : ℝ) ^ (2 - b₁ / b₂'))⁻¹ := by
    rw [← Real.rpow_neg hn0.le, div_eq_mul_inv, ← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add hn0]
    congr 1; ring
  rw [Real.rpow_zero, mul_one]
  dsimp only [Δ, c_lo]
  rw [div_eq_mul_inv _ ((n : ℝ) ^ _), ← hdiv_rpow, hrpow_split]; ring

private lemma explicitRecordMaxCov_stretchedExp_upper {f : ℝ → ℝ}
    (hf_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ f x)
    (hf_int : IntegrableOn f (Set.Ioi 0)) (hf_norm : ∫ x in Set.Ioi 0, f x = 1)
    (hint_surv : IntegrableOn (wetSurvival f) (Set.Ioi 0))
    {γ X₀ K₁ b₁' b₂' q : ℝ} (hγ : 0 < γ) (hX₀ : 1 ≤ X₀) (hK₁ : 1 ≤ K₁)
    (hb₁' : 0 < b₁') (hb₂' : 0 < b₂') (hb₁₂' : b₁' < b₂') (hq0 : 0 < q) (hq1 : q < 1)
    (hsurv_lo : ∀ M : ℝ, X₀ ≤ M → Real.exp (-b₂' * M ^ γ) ≤ wetSurvival f M)
    (hsurv_hi : ∀ M : ℝ, X₀ ≤ M → wetSurvival f M ≤ K₁ * Real.exp (-b₁' * M ^ γ)) :
    ∃ c_hi : ℝ, 0 < c_hi ∧ ∀ᶠ n : ℕ in atTop,
      explicitRecordMaxCov q f n ≤
        c_hi * (Real.log (n : ℝ)) ^ (b₁' / b₂' + 1 / γ) / (n : ℝ) ^ (b₁' / b₂') := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hX₀0 : 0 < X₀ := by linarith
  have hs₀_pos : 0 < wetSurvival f X₀ := lt_of_lt_of_le (Real.exp_pos _) (hsurv_lo X₀ le_rfl)
  have hs₀_le1 : wetSurvival f X₀ ≤ 1 := wetSurvival_le_one hf_nonneg hf_int hf_norm hX₀0.le
  let α : ℝ := 4 / (1 - q)
  have hα0 : 0 < α := by positivity
  let C_B : ℝ := (2 * (1 + Real.log K₁ / Real.log 2) / b₁') ^ (1 / γ)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hCB0 : 0 < C_B := Real.rpow_pos_of_pos
    (div_pos (mul_pos zero_lt_two
      (by linarith [div_nonneg (Real.log_nonneg hK₁) hlog2.le])) hb₁') _
  let b : ℝ := 1 - (1 - q) * wetSurvival f X₀
  have hb0 : 0 ≤ b := by dsimp only [b]; nlinarith
  have hb1 : b < 1 := by dsimp only [b]; nlinarith
  let I_tail : ℝ := ∫ M in Set.Ioi (0 : ℝ), Real.exp (-(b₁' / 2) * M ^ γ)
  have hI_tail_int : IntegrableOn (fun M : ℝ ↦ Real.exp (-(b₁' / 2) * M ^ γ)) (Set.Ioi 0) :=
    integrableOn_exp_neg_mul_rpow (half_pos hb₁') hγ
  have hI_tail_nn : 0 ≤ I_tail :=
    setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ (Real.exp_pos _).le
  let c_hi : ℝ := X₀ + C_B * (1 + q / (1 - q)) + q * K₁ * α ^ (b₁' / b₂') * C_B + q * I_tail
  have hc_hi : 0 < c_hi := by
    have h1 : 0 ≤ C_B * (1 + q / (1 - q)) := by positivity
    have h2 : 0 ≤ q * K₁ * α ^ (b₁' / b₂') * C_B := by positivity
    have h3 : 0 ≤ q * I_tail := mul_nonneg hq0.le hI_tail_nn
    linarith
  refine ⟨c_hi, hc_hi, ?_⟩
  have hlog_div_lim : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (nhds 0) :=
    ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      tendsto_natCast_atTop_atTop).congr fun n ↦ by simp
  have hrpow_log_lim :
      Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ (1 / γ) / (n : ℝ)) atTop (nhds 0) :=
    (tendsto_rpow_log_div_self_atTop (1 / γ)).comp tendsto_natCast_atTop_atTop
  have hlog_nat_lim : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsum : ∀ M ∈ Set.Ioi (0 : ℝ), wetCdf f M + wetSurvival f M = 1 := fun _ hM ↦
    wetCdf_add_wetSurvival_eq_one hf_int hf_norm hM.out.le
  have hnonneg : ∀ M ∈ Set.Ioi (0 : ℝ), 0 ≤ wetSurvival f M := fun _ hM ↦
    wetSurvival_nonneg_of_ae hf_nonneg hM.out.le
  have hle1 : ∀ M ∈ Set.Ioi (0 : ℝ), wetSurvival f M ≤ 1 := fun _ hM ↦
    wetSurvival_le_one hf_nonneg hf_int hf_norm hM.out.le
  let T : ℝ := Real.exp (b₂' * X₀ ^ γ)
  have hT0 : 0 < T := Real.exp_pos _
  filter_upwards [eventually_ge_atTop 2,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (Real.exp 1)),
    hlog_nat_lim.eventually (eventually_ge_atTop (1 / α)),
    hlog_div_lim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / (α * T))),
    (tendsto_sq_mul_pow_half hq0.le hq1).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    (tendsto_sq_mul_pow_half hb0 hb1).eventually
      (gt_mem_nhds (by positivity : (0 : ℝ) < (1 - q) / (2 * q))),
    (tendsto_cube_mul_pow_half hq0.le hq1).eventually (gt_mem_nhds zero_lt_one),
    hrpow_log_lim.eventually (gt_mem_nhds zero_lt_one)]
    with n hn2 hn_exp hα_log hlog_div hnq hb_pow hnq3 hrpow_log
  have hn1 : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by linarith
  have hlog1 : 1 ≤ Real.log (n : ℝ) := by
    have := Real.log_le_log (Real.exp_pos 1) hn_exp
    rwa [Real.log_exp] at this
  have hlog0 : 0 < Real.log (n : ℝ) := by linarith
  have hαlog1 : 1 ≤ α * Real.log (n : ℝ) := (div_le_iff₀' hα0).mp hα_log
  have harg_gt : T < (n : ℝ) / (α * Real.log (n : ℝ)) := by
    have h1 : Real.log (n : ℝ) * (α * T) < (n : ℝ) := by
      have := (div_lt_div_iff₀ hn0 (mul_pos hα0 hT0)).mp hlog_div
      linarith
    exact (lt_div_iff₀ (mul_pos hα0 hlog0)).mpr (by linarith)
  have harg_pos : 0 < (n : ℝ) / (α * Real.log (n : ℝ)) := lt_trans hT0 harg_gt
  have hlog_arg : b₂' * X₀ ^ γ < Real.log ((n : ℝ) / (α * Real.log (n : ℝ))) := by
    calc
      b₂' * X₀ ^ γ = Real.log T := (Real.log_exp _).symm
      _ < Real.log ((n : ℝ) / (α * Real.log (n : ℝ))) := Real.log_lt_log hT0 harg_gt
  let L' : ℝ := (Real.log ((n : ℝ) / (α * Real.log (n : ℝ))) / b₂') ^ (1 / γ)
  let B₂ : ℝ := tailCutoffB₂ γ b₁' K₁ (n : ℝ)
  have hlog_arg_pos : 0 < Real.log ((n : ℝ) / (α * Real.log (n : ℝ))) :=
    lt_trans (mul_pos hb₂' (Real.rpow_pos_of_pos hX₀0 γ)) hlog_arg
  have hX₀L' : X₀ ≤ L' := by
    have hpow : X₀ ^ γ ≤ Real.log ((n : ℝ) / (α * Real.log (n : ℝ))) / b₂' :=
      ((lt_div_iff₀ hb₂').mpr (by linarith)).le
    have := Real.rpow_le_rpow (Real.rpow_nonneg hX₀0.le γ) hpow (by positivity : 0 ≤ 1 / γ)
    rwa [← Real.rpow_mul hX₀0.le, mul_one_div_cancel hγ.ne', Real.rpow_one] at this
  have hL'_nn : 0 ≤ L' := hX₀0.le.trans hX₀L'
  have hL'B₂ : L' ≤ B₂ := by
    have hle1_arg : (n : ℝ) / (α * Real.log (n : ℝ)) ≤ K₁ * (n : ℝ) :=
      (div_le_self hn0.le hαlog1).trans (le_mul_of_one_le_left hn0.le hK₁)
    have hlog_le : Real.log ((n : ℝ) / (α * Real.log (n : ℝ))) ≤ Real.log (K₁ * (n : ℝ)) :=
      Real.log_le_log harg_pos hle1_arg
    have hdiv_le : Real.log ((n : ℝ) / (α * Real.log (n : ℝ))) / b₂' ≤
        2 * Real.log (K₁ * (n : ℝ)) / b₁' :=
      calc
        Real.log ((n : ℝ) / (α * Real.log (n : ℝ))) / b₂'
          ≤ Real.log (K₁ * (n : ℝ)) / b₁' :=
            div_le_div₀ (Real.log_nonneg (by nlinarith)) hlog_le hb₁' hb₁₂'.le
        _ ≤ 2 * Real.log (K₁ * (n : ℝ)) / b₁' :=
          div_le_div_of_nonneg_right (le_mul_of_one_le_left
            (Real.log_nonneg (by nlinarith)) one_le_two) hb₁'.le
    exact Real.rpow_le_rpow (div_nonneg hlog_arg_pos.le hb₂'.le) hdiv_le (by positivity)
  have hB₂_nn : 0 ≤ B₂ := hL'_nn.trans hL'B₂
  obtain ⟨hB₂0, _, hB₂_le⟩ := tailCutoffB₂_bounds hγ hb₁' hK₁ hn_ge2
  have hB₂_bound : B₂ ≤ C_B * (Real.log (n : ℝ)) ^ (1 / γ) := hB₂_le
  obtain ⟨hi_cov, hC_eq⟩ := explicitRecordMaxCov_eq_integral_covTermSum hq0.le hq1.le
    hsum hnonneg hle1 hint_surv n
  have hsplit1 : ∫ M in Set.Ioi 0, covTermSum q f n M =
      (∫ M in Set.Ioc 0 B₂, covTermSum q f n M) + ∫ M in Set.Ioi B₂, covTermSum q f n M := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hB₂_nn, setIntegral_union Set.Ioc_disjoint_Ioi_same
      measurableSet_Ioi (hi_cov.mono_set Set.Ioc_subset_Ioi_self)
      (hi_cov.mono_set (Set.Ioi_subset_Ioi hB₂_nn))]
  have hsplit2 : ∫ M in Set.Ioc 0 B₂, covTermSum q f n M =
      (∫ M in Set.Ioc 0 L', covTermSum q f n M) + ∫ M in Set.Ioc L' B₂, covTermSum q f n M := by
    rw [← Set.Ioc_union_Ioc_eq_Ioc hL'_nn hL'B₂, setIntegral_union
      (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hi_cov.mono_set (Set.Ioc_subset_Ioc_right hL'B₂ |>.trans Set.Ioc_subset_Ioi_self))
      (hi_cov.mono_set (Set.Ioc_subset_Ioc_left hL'_nn |>.trans Set.Ioc_subset_Ioi_self))]
  have hsplit3 : ∫ M in Set.Ioc 0 L', covTermSum q f n M =
      (∫ M in Set.Ioc 0 X₀, covTermSum q f n M) + ∫ M in Set.Ioc X₀ L', covTermSum q f n M := by
    rw [← Set.Ioc_union_Ioc_eq_Ioc hX₀0.le hX₀L', setIntegral_union
      (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hi_cov.mono_set (Set.Ioc_subset_Ioc_right hX₀L' |>.trans
        (Set.Ioc_subset_Ioc_right hL'B₂ |>.trans Set.Ioc_subset_Ioi_self)))
      (hi_cov.mono_set (Set.Ioc_subset_Ioc_left hX₀0.le |>.trans
        (Set.Ioc_subset_Ioc_right hL'B₂ |>.trans Set.Ioc_subset_Ioi_self)))]
  -- Piece 1: `Ioc 0 X₀`
  have hP1 : ∫ M in Set.Ioc 0 X₀, covTermSum q f n M ≤ X₀ / (n : ℝ) := by
    have hn_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      simpa [sq] using mul_le_mul_of_nonneg_left hn_ge1 hn0.le
    have hb_pow2 : b ^ (n - n / 2) ≤ b ^ (n / 2) :=
      pow_le_pow_of_le_one hb0 hb1.le (by omega)
    have hmul_1 : (n : ℝ) * ((n : ℝ) * q ^ (n / 2)) ≤ 1 / 2 := by
      rw [← mul_assoc, ← sq]; exact hnq.le
    have hmul_2 : (n : ℝ) * ((q / (1 - q)) * b ^ (n - n / 2)) ≤ 1 / 2 := by
      have h1 : (n : ℝ) * b ^ (n - n / 2) ≤ (n : ℝ) ^ 2 * b ^ (n / 2) :=
        (mul_le_mul_of_nonneg_left hb_pow2 hn0.le).trans
          (mul_le_mul_of_nonneg_right hn_sq (pow_nonneg hb0 _))
      have h2 := mul_le_mul_of_nonneg_left h1 (div_nonneg hq0.le h1q.le)
      have h3 := mul_le_mul_of_nonneg_left hb_pow.le (div_nonneg hq0.le h1q.le)
      rw [show (q / (1 - q)) * ((1 - q) / (2 * q)) = 1 / 2 by
        field_simp [hq0.ne', h1q.ne']] at h3
      calc
        (n : ℝ) * ((q / (1 - q)) * b ^ (n - n / 2))
          = (q / (1 - q)) * ((n : ℝ) * b ^ (n - n / 2)) := by ring
        _ ≤ (q / (1 - q)) * ((n : ℝ) ^ 2 * b ^ (n / 2)) := h2
        _ ≤ 1 / 2 := h3
    have hmul_n : (n : ℝ) * ((n : ℝ) * q ^ (n / 2) + (q / (1 - q)) * b ^ (n - n / 2)) ≤ 1 :=
      (mul_add _ _ _).trans_le ((add_le_add hmul_1 hmul_2).trans_eq (by norm_num))
    have hpt1 : ∀ M ∈ Set.Ioc 0 X₀, covTermSum q f n M ≤ 1 / (n : ℝ) := fun M hM ↦ by
      have hsurv_M : wetSurvival f X₀ ≤ wetSurvival f M :=
        wetSurvival_antitoneOn hf_nonneg hf_int hM.1.le hX₀0.le hM.2
      have hg_le : mixedCdf q f M ≤ b := by
        rw [mixedCdf_eq_one_sub (hsum M hM.1)]
        dsimp only [b]; linarith [mul_le_mul_of_nonneg_left hsurv_M h1q.le]
      have hcov_M := covTermSum_le_of_mixedCdf_le (n := n) hq0.le hq1 (hsum M hM.1)
        (hnonneg M hM.1) (hle1 M hM.1) hg_le
      exact hcov_M.trans ((le_div_iff₀' hn0).mpr hmul_n)
    have hint1 : ∫ M in Set.Ioc 0 X₀, covTermSum q f n M ≤ ∫ _ in Set.Ioc 0 X₀, 1 / (n : ℝ) :=
      setIntegral_mono_on (hi_cov.mono_set (Set.Ioc_subset_Ioc_right (hX₀L'.trans hL'B₂) |>.trans
        Set.Ioc_subset_Ioi_self)) (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        measurableSet_Ioc hpt1
    rw [setIntegral_Ioc_const hX₀0.le, sub_zero] at hint1
    exact hint1.trans_eq (by ring)
  -- Piece 2: `Ioc X₀ L'`
  have hP2 : ∫ M in Set.Ioc X₀ L', covTermSum q f n M ≤ C_B * (1 + q / (1 - q)) / (n : ℝ) := by
    have hL'_pow : L' ^ γ = Real.log ((n : ℝ) / (α * Real.log (n : ℝ))) / b₂' := by
      dsimp only [L']
      rw [one_div, Real.rpow_inv_rpow (div_nonneg hlog_arg_pos.le hb₂'.le) hγ.ne']
    have hL'_surv : (α * Real.log (n : ℝ)) / (n : ℝ) ≤ wetSurvival f L' := by
      have hexp : Real.exp (-b₂' * L' ^ γ) = (α * Real.log (n : ℝ)) / (n : ℝ) := by
        rw [hL'_pow, show -b₂' * (Real.log ((n : ℝ) / (α * Real.log (n : ℝ))) / b₂') =
          -Real.log ((n : ℝ) / (α * Real.log (n : ℝ))) by field_simp [hb₂'.ne'],
          Real.exp_neg, Real.exp_log harg_pos, inv_div]
      exact hexp.symm ▸ hsurv_lo L' hX₀L'
    have hpt2 : ∀ M ∈ Set.Ioc X₀ L',
        covTermSum q f n M ≤ (1 + q / (1 - q)) / (n : ℝ) ^ 2 := fun M hM ↦ by
      have hM0 : 0 < M := lt_of_lt_of_le hX₀0 hM.1.le
      have hsurv_M : (α * Real.log (n : ℝ)) / (n : ℝ) ≤ wetSurvival f M :=
        hL'_surv.trans (wetSurvival_antitoneOn hf_nonneg hf_int hM0.le hL'_nn hM.2)
      have hg_le : mixedCdf q f M ≤ Real.exp (-4 * Real.log (n : ℝ) / (n : ℝ)) := by
        rw [mixedCdf_eq_one_sub (hsum M hM0)]
        have hmul := mul_le_mul_of_nonneg_left hsurv_M h1q.le
        rw [show (1 - q) * ((α * Real.log (n : ℝ)) / (n : ℝ)) = 4 * Real.log (n : ℝ) / (n : ℝ) by
          dsimp only [α]; field_simp [h1q.ne', hn0.ne']] at hmul
        have hexp := Real.add_one_le_exp (-4 * Real.log (n : ℝ) / (n : ℝ))
        have h1 : 1 - (1 - q) * wetSurvival f M ≤ -4 * Real.log (n : ℝ) / (n : ℝ) + 1 := by
          rw [show -4 * Real.log (n : ℝ) / (n : ℝ) = -(4 * Real.log (n : ℝ) / (n : ℝ)) by ring]
          linarith
        exact h1.trans hexp
      have hcov_M := covTermSum_le_of_mixedCdf_le (n := n) hq0.le hq1 (hsum M hM0)
        (hnonneg M hM0) (hle1 M hM0) hg_le
      have hexp_pow : (Real.exp (-4 * Real.log (n : ℝ) / (n : ℝ))) ^ (n - n / 2) ≤
          1 / (n : ℝ) ^ 2 := by
        rw [← Real.exp_nat_mul]
        have hnk : (n : ℝ) / 2 ≤ ((n - n / 2 : ℕ) : ℝ) := by
          have : (n : ℝ) ≤ 2 * ((n - n / 2 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : n ≤ 2 * (n - n / 2))
          linarith
        have harg_le : ((n - n / 2 : ℕ) : ℝ) * (-4 * Real.log (n : ℝ) / (n : ℝ)) ≤
            -2 * Real.log (n : ℝ) := by
          have h1 : ((n : ℝ) / 2) * (4 * Real.log (n : ℝ) / (n : ℝ)) ≤
              ((n - n / 2 : ℕ) : ℝ) * (4 * Real.log (n : ℝ) / (n : ℝ)) :=
            mul_le_mul_of_nonneg_right hnk (by positivity)
          rw [show ((n : ℝ) / 2) * (4 * Real.log (n : ℝ) / (n : ℝ)) = 2 * Real.log (n : ℝ) by
            field_simp [hn0.ne']; ring] at h1
          calc
            ((n - n / 2 : ℕ) : ℝ) * (-4 * Real.log (n : ℝ) / (n : ℝ))
              = -(((n - n / 2 : ℕ) : ℝ) * (4 * Real.log (n : ℝ) / (n : ℝ))) := by ring
            _ ≤ -(2 * Real.log (n : ℝ)) := neg_le_neg h1
            _ = -2 * Real.log (n : ℝ) := by ring
        calc
          Real.exp (((n - n / 2 : ℕ) : ℝ) * (-4 * Real.log (n : ℝ) / (n : ℝ)))
            ≤ Real.exp (-2 * Real.log (n : ℝ)) := Real.exp_le_exp.mpr harg_le
          _ = 1 / (n : ℝ) ^ 2 := by
              rw [show -2 * Real.log (n : ℝ) = -Real.log ((n : ℝ) ^ 2) by
                rw [Real.log_pow]; push_cast; ring,
                Real.exp_neg, Real.exp_log (pow_pos hn0 2), one_div]
      have hq_half : (n : ℝ) * q ^ (n / 2) ≤ 1 / (n : ℝ) ^ 2 := by
        rw [le_div_iff₀ (pow_pos hn0 2)]
        linarith [hnq3,
          show (n : ℝ) * q ^ (n / 2) * (n : ℝ) ^ 2 = (n : ℝ) ^ 3 * q ^ (n / 2) by ring]
      calc
        covTermSum q f n M
          ≤ (n : ℝ) * q ^ (n / 2) + (q / (1 - q)) *
              (Real.exp (-4 * Real.log (n : ℝ) / (n : ℝ))) ^ (n - n / 2) := hcov_M
        _ ≤ 1 / (n : ℝ) ^ 2 + (q / (1 - q)) * (1 / (n : ℝ) ^ 2) := by gcongr
        _ = (1 + q / (1 - q)) / (n : ℝ) ^ 2 := by ring
    have hint2 : ∫ M in Set.Ioc X₀ L', covTermSum q f n M ≤
        ∫ _ in Set.Ioc X₀ L', (1 + q / (1 - q)) / (n : ℝ) ^ 2 :=
      setIntegral_mono_on (hi_cov.mono_set ((Set.Ioc_subset_Ioc_left hX₀0.le).trans
        (Set.Ioc_subset_Ioc_right hL'B₂ |>.trans Set.Ioc_subset_Ioi_self)))
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc hpt2
    rw [setIntegral_Ioc_const hX₀L'] at hint2
    calc
      ∫ M in Set.Ioc X₀ L', covTermSum q f n M
        ≤ (L' - X₀) * ((1 + q / (1 - q)) / (n : ℝ) ^ 2) := hint2
      _ ≤ B₂ * ((1 + q / (1 - q)) / (n : ℝ) ^ 2) := by
          gcongr; linarith [hL'B₂, hX₀0]
      _ ≤ (C_B * (Real.log (n : ℝ)) ^ (1 / γ)) * ((1 + q / (1 - q)) / (n : ℝ) ^ 2) := by
          gcongr
      _ = (C_B * (1 + q / (1 - q)) / (n : ℝ)) * ((Real.log (n : ℝ)) ^ (1 / γ) / (n : ℝ)) := by
          ring
      _ ≤ (C_B * (1 + q / (1 - q)) / (n : ℝ)) * 1 := by gcongr
      _ = C_B * (1 + q / (1 - q)) / (n : ℝ) := mul_one _
  -- Piece 3: `Ioc L' B₂`
  have hP3 : ∫ M in Set.Ioc L' B₂, covTermSum q f n M ≤
      (q * K₁ * α ^ (b₁' / b₂') * C_B) *
        (Real.log (n : ℝ)) ^ (b₁' / b₂' + 1 / γ) / (n : ℝ) ^ (b₁' / b₂') := by
    have hL'_pow : L' ^ γ = Real.log ((n : ℝ) / (α * Real.log (n : ℝ))) / b₂' := by
      dsimp only [L']
      rw [one_div, Real.rpow_inv_rpow (div_nonneg hlog_arg_pos.le hb₂'.le) hγ.ne']
    have hL'_exp : Real.exp (-b₁' * L' ^ γ) =
        α ^ (b₁' / b₂') * (Real.log (n : ℝ)) ^ (b₁' / b₂') / (n : ℝ) ^ (b₁' / b₂') := by
      have harg_inv : 0 < (α * Real.log (n : ℝ)) / (n : ℝ) := by positivity
      rw [hL'_pow, show -b₁' * (Real.log ((n : ℝ) / (α * Real.log (n : ℝ))) / b₂') =
        (b₁' / b₂') * (-Real.log ((n : ℝ) / (α * Real.log (n : ℝ)))) by ring,
        ← Real.log_inv, inv_div, mul_comm, ← Real.rpow_def_of_pos harg_inv,
        Real.div_rpow (mul_nonneg hα0.le hlog0.le) hn0.le, Real.mul_rpow hα0.le hlog0.le]
    have hpt3 : ∀ M ∈ Set.Ioc L' B₂, covTermSum q f n M ≤
        q * K₁ * α ^ (b₁' / b₂') * (Real.log (n : ℝ)) ^ (b₁' / b₂') / (n : ℝ) ^ (b₁' / b₂') :=
      fun M hM ↦ by
        have hM0 : 0 < M := lt_of_lt_of_le (lt_of_lt_of_le hX₀0 hX₀L') hM.1.le
        have hcov := (covTermSum_nonneg_and_le hq0.le hq1 (hsum M hM0)
          (hnonneg M hM0) (hle1 M hM0) n).2
        have hsurv_M : wetSurvival f M ≤ wetSurvival f L' :=
          wetSurvival_antitoneOn hf_nonneg hf_int hL'_nn hM0.le hM.1.le
        have hsurv_L' := hsurv_hi L' hX₀L'
        rw [hL'_exp] at hsurv_L'
        calc
          covTermSum q f n M ≤ q * wetSurvival f M := hcov
          _ ≤ q * wetSurvival f L' := mul_le_mul_of_nonneg_left hsurv_M hq0.le
          _ ≤ q * (K₁ * (α ^ (b₁' / b₂') * (Real.log (n : ℝ)) ^ (b₁' / b₂') /
              (n : ℝ) ^ (b₁' / b₂'))) := mul_le_mul_of_nonneg_left hsurv_L' hq0.le
          _ = q * K₁ * α ^ (b₁' / b₂') * (Real.log (n : ℝ)) ^ (b₁' / b₂') /
              (n : ℝ) ^ (b₁' / b₂') := by ring
    have hint3 : ∫ M in Set.Ioc L' B₂, covTermSum q f n M ≤
        ∫ _ in Set.Ioc L' B₂,
          q * K₁ * α ^ (b₁' / b₂') * (Real.log (n : ℝ)) ^ (b₁' / b₂') / (n : ℝ) ^ (b₁' / b₂') :=
      setIntegral_mono_on (hi_cov.mono_set (Set.Ioc_subset_Ioc_left hL'_nn |>.trans
        Set.Ioc_subset_Ioi_self)) (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        measurableSet_Ioc hpt3
    rw [setIntegral_Ioc_const hL'B₂] at hint3
    calc
      ∫ M in Set.Ioc L' B₂, covTermSum q f n M
        ≤ (B₂ - L') *
            (q * K₁ * α ^ (b₁' / b₂') * (Real.log (n : ℝ)) ^ (b₁' / b₂') /
              (n : ℝ) ^ (b₁' / b₂')) := hint3
      _ ≤ (C_B * (Real.log (n : ℝ)) ^ (1 / γ)) *
            (q * K₁ * α ^ (b₁' / b₂') * (Real.log (n : ℝ)) ^ (b₁' / b₂') /
              (n : ℝ) ^ (b₁' / b₂')) := by
          gcongr; linarith [hB₂_bound, hL'_nn]
      _ = (q * K₁ * α ^ (b₁' / b₂') * C_B) *
            ((Real.log (n : ℝ)) ^ (b₁' / b₂') * (Real.log (n : ℝ)) ^ (1 / γ)) /
              (n : ℝ) ^ (b₁' / b₂') := by ring
      _ = (q * K₁ * α ^ (b₁' / b₂') * C_B) *
            (Real.log (n : ℝ)) ^ (b₁' / b₂' + 1 / γ) / (n : ℝ) ^ (b₁' / b₂') := by
          rw [← Real.rpow_add hlog0]
  -- Piece 4: `Ioi B₂`
  have hP4 : ∫ M in Set.Ioi B₂, covTermSum q f n M ≤ (q * I_tail) / (n : ℝ) := by
    have hpt4 : ∀ M ∈ Set.Ioi B₂,
        covTermSum q f n M ≤ (q / (n : ℝ)) * Real.exp (-(b₁' / 2) * M ^ γ) := fun M hM ↦ by
      have hMB₂ : B₂ ≤ M := hM.out.le
      have hMX₀ : X₀ ≤ M := le_trans (hX₀L'.trans hL'B₂) hMB₂
      have hM0 : 0 < M := lt_of_lt_of_le hX₀0 hMX₀
      have hcov := (covTermSum_nonneg_and_le hq0.le hq1 (hsum M hM0)
        (hnonneg M hM0) (hle1 M hM0) n).2
      have hfar := stretchedExp_tail_far_bound hγ hb₁' hK₁ hn_ge2 hsurv_hi hMX₀ hMB₂
      calc
        covTermSum q f n M ≤ q * wetSurvival f M := hcov
        _ ≤ q * ((1 / (n : ℝ)) * Real.exp (-(b₁' / 2) * M ^ γ)) :=
            mul_le_mul_of_nonneg_left hfar hq0.le
        _ = (q / (n : ℝ)) * Real.exp (-(b₁' / 2) * M ^ γ) := by ring
    have hint4 : ∫ M in Set.Ioi B₂, covTermSum q f n M ≤
        ∫ M in Set.Ioi B₂, (q / (n : ℝ)) * Real.exp (-(b₁' / 2) * M ^ γ) :=
      setIntegral_mono_on (hi_cov.mono_set (Set.Ioi_subset_Ioi hB₂_nn))
        ((hI_tail_int.mono_set (Set.Ioi_subset_Ioi hB₂_nn)).const_mul _) measurableSet_Ioi hpt4
    have hsub_tail : ∫ M in Set.Ioi B₂, Real.exp (-(b₁' / 2) * M ^ γ) ≤ I_tail :=
      setIntegral_mono_set hI_tail_int (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
        (Eventually.of_forall fun _ hM ↦ lt_of_le_of_lt hB₂_nn hM)
    rw [MeasureTheory.integral_const_mul] at hint4
    exact hint4.trans ((mul_le_mul_of_nonneg_left hsub_tail (by positivity)).trans_eq (by ring))
  -- Combine all 4 pieces
  have hinv_le_rpow : 1 / (n : ℝ) ≤
      (Real.log (n : ℝ)) ^ (b₁' / b₂' + 1 / γ) / (n : ℝ) ^ (b₁' / b₂') := by
    have hn_rpow : (n : ℝ) ^ (b₁' / b₂') ≤ (n : ℝ) := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn_ge1
        (show b₁' / b₂' ≤ 1 by rw [div_le_one hb₂']; exact hb₁₂'.le)
    have hlog_rpow : 1 ≤ (Real.log (n : ℝ)) ^ (b₁' / b₂' + 1 / γ) :=
      Real.one_le_rpow hlog1 (by positivity)
    calc
      1 / (n : ℝ) ≤ 1 / (n : ℝ) ^ (b₁' / b₂') :=
        one_div_le_one_div_of_le (Real.rpow_pos_of_pos hn0 _) hn_rpow
      _ ≤ (Real.log (n : ℝ)) ^ (b₁' / b₂' + 1 / γ) / (n : ℝ) ^ (b₁' / b₂') :=
        div_le_div_of_nonneg_right hlog_rpow (Real.rpow_nonneg hn0.le _)
  rw [hC_eq, hsplit1, hsplit2, hsplit3]
  have hP1' : ∫ M in Set.Ioc 0 X₀, covTermSum q f n M ≤
      X₀ * (Real.log (n : ℝ)) ^ (b₁' / b₂' + 1 / γ) / (n : ℝ) ^ (b₁' / b₂') := by
    calc
      ∫ M in Set.Ioc 0 X₀, covTermSum q f n M ≤ X₀ * (1 / (n : ℝ)) :=
        hP1.trans_eq (mul_one_div _ _).symm
      _ ≤ X₀ * ((Real.log (n : ℝ)) ^ (b₁' / b₂' + 1 / γ) / (n : ℝ) ^ (b₁' / b₂')) :=
        mul_le_mul_of_nonneg_left hinv_le_rpow hX₀0.le
      _ = _ := by ring
  have hP2' : ∫ M in Set.Ioc X₀ L', covTermSum q f n M ≤
      (C_B * (1 + q / (1 - q))) *
        (Real.log (n : ℝ)) ^ (b₁' / b₂' + 1 / γ) / (n : ℝ) ^ (b₁' / b₂') := by
    calc
      ∫ M in Set.Ioc X₀ L', covTermSum q f n M ≤ (C_B * (1 + q / (1 - q))) * (1 / (n : ℝ)) :=
        hP2.trans_eq (mul_one_div _ _).symm
      _ ≤ (C_B * (1 + q / (1 - q))) *
          ((Real.log (n : ℝ)) ^ (b₁' / b₂' + 1 / γ) / (n : ℝ) ^ (b₁' / b₂')) :=
        mul_le_mul_of_nonneg_left hinv_le_rpow (by positivity)
      _ = _ := by ring
  have hP4' : ∫ M in Set.Ioi B₂, covTermSum q f n M ≤
      (q * I_tail) * (Real.log (n : ℝ)) ^ (b₁' / b₂' + 1 / γ) / (n : ℝ) ^ (b₁' / b₂') := by
    calc
      ∫ M in Set.Ioi B₂, covTermSum q f n M ≤ (q * I_tail) * (1 / (n : ℝ)) :=
        hP4.trans_eq (mul_one_div _ _).symm
      _ ≤ (q * I_tail) *
          ((Real.log (n : ℝ)) ^ (b₁' / b₂' + 1 / γ) / (n : ℝ) ^ (b₁' / b₂')) :=
        mul_le_mul_of_nonneg_left hinv_le_rpow (mul_nonneg hq0.le hI_tail_nn)
      _ = _ := by ring
  exact (add_le_add (add_le_add (add_le_add hP1' hP2') hP3) hP4').trans_eq
    (by dsimp only [c_hi]; ring)

/-- Universal large-`n` logarithmic power-law decay exponent `log C_q(n) / log n → -1` (`ν = 1`)
for general stretched-exponential wet-day densities `-log f(x) / x^γ → a` (`γ > 0`, `a > 0`,
`0 < q < 1`, `Draft_prl_sub.tex` lines 63–64, 122, 165–167, 228). -/
theorem tendsto_log_explicitRecordMaxCov_stretchedExp_div_log {f : ℝ → ℝ}
    (hf_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ f x)
    (hf_int : IntegrableOn f (Set.Ioi 0)) (hf_norm : ∫ x in Set.Ioi 0, f x = 1)
    {γ a : ℝ} (hγ : 0 < γ) (ha : 0 < a)
    (hf_pos : ∀ᶠ x in atTop, 0 < f x)
    (hf_tail : Tendsto (fun x : ℝ ↦ -Real.log (f x) / x ^ γ) atTop (nhds a))
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Tendsto (fun n : ℕ ↦ Real.log (explicitRecordMaxCov q f n) / Real.log (n : ℝ))
      atTop (nhds (-1)) := by
  have hint_surv :=
    integrableOn_wetSurvival_of_stretchedExpTail hf_nonneg hf_int hγ ha hf_pos hf_tail
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨b₁', b₁, b₂, b₂', hb₁', hb₁, hb₁a, hab₂, hb₂, hν_hi, hν_lo⟩ :=
    stretchedExp_params ha hδ
  obtain ⟨X₀, K₁, hX₀, hK₁, hf_le, hsurv_bounds⟩ :=
    stretchedExp_survival_bounds hf_nonneg hf_int hγ hf_pos hf_tail hb₁' hb₁ hb₁a hab₂ hb₂
  have hb₁_pos : 0 < b₁ := hb₁'.trans hb₁
  have hb₂'_pos : 0 < b₂' := hb₁_pos.trans (hb₁a.trans (hab₂.trans hb₂))
  obtain ⟨c_lo, hc_lo, hlo⟩ := explicitRecordMaxCov_stretchedExp_lower hf_nonneg hf_int hf_norm
    hint_surv hγ hX₀ hb₁_pos hb₂'_pos hq0 hq1 hf_le fun M hM ↦ (hsurv_bounds M hM).1
  obtain ⟨c_hi, hc_hi, hhi⟩ := explicitRecordMaxCov_stretchedExp_upper hf_nonneg hf_int hf_norm
    hint_surv hγ hX₀ hK₁ hb₁' hb₂'_pos (hb₁.trans (hb₁a.trans (hab₂.trans hb₂))) hq0 hq1
    (fun M hM ↦ (hsurv_bounds M hM).1) (fun M hM ↦ (hsurv_bounds M hM).2)
  exact eventually_dist_log_div_log_neg_one_lt_nat hc_lo hc_hi hν_lo hν_hi hlo hhi

/-! ### 3. Continuous Universal Power-Law Exponent (`log C(t) / log t → -1`) -/

private lemma randomRecordCov_stretchedExp_lower {f : ℝ → ℝ}
    (hf_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ f x)
    (hf_int : IntegrableOn f (Set.Ioi 0)) (hf_norm : ∫ x in Set.Ioi 0, f x = 1)
    (hint_surv : IntegrableOn (wetSurvival f) (Set.Ioi 0))
    {γ X₀ b₁ b₂' : ℝ} (hγ : 0 < γ) (hX₀ : 1 ≤ X₀) (hb₁ : 0 < b₁) (hb₂' : 0 < b₂')
    (hf_le : ∀ x : ℝ, X₀ ≤ x → f x ≤ Real.exp (-b₁ * x ^ γ))
    (hsurv_lo : ∀ M : ℝ, X₀ ≤ M → Real.exp (-b₂' * M ^ γ) ≤ wetSurvival f M) :
    ∃ c_lo : ℝ, 0 < c_lo ∧ ∀ᶠ t : ℝ in atTop,
      c_lo * (Real.log t) ^ (0 : ℝ) / t ^ (2 - b₁ / b₂') ≤ randomRecordCov f t := by
  let c_lo : ℝ := Real.exp (-1) * (1 - Real.exp (-1)) / 4
  have h1e : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hc_lo : 0 < c_lo := by positivity
  refine ⟨c_lo, hc_lo, ?_⟩
  have hnonneg : ∀ M ∈ Set.Ioi (0 : ℝ), 0 ≤ wetSurvival f M := fun _ hM ↦
    wetSurvival_nonneg_of_ae hf_nonneg hM.out.le
  have hle1 : ∀ M ∈ Set.Ioi (0 : ℝ), wetSurvival f M ≤ 1 := fun _ hM ↦
    wetSurvival_le_one hf_nonneg hf_int hf_norm hM.out.le
  filter_upwards [eventually_ge_atTop (max 2 (wetSurvival f X₀)⁻¹)] with t ht_ge
  have ht2 : 2 ≤ t := le_trans (le_max_left _ _) ht_ge
  have ht0 : 0 < t := by linarith
  obtain ⟨A, hA_ge, hwin⟩ := stretchedExp_exists_window hf_nonneg hf_int hγ hX₀ hb₁ hb₂'
    hf_le hsurv_lo ht2 (le_trans (le_max_right _ _) ht_ge)
  let Δ : ℝ := (1 / 2) * t ^ (-(1 - b₁ / b₂'))
  have hΔ : 0 < Δ := by positivity
  have hi_int := integrableOn_randomRecordCov_integrand hnonneg hle1 hint_surv ht0.le
  have hsub : Set.Ioc A (A + Δ) ⊆ Set.Ioi 0 := fun _ hx ↦
    lt_of_lt_of_le (by linarith : (0 : ℝ) < X₀) (le_trans hA_ge hx.1.le)
  have hpt : ∀ M ∈ Set.Ioc A (A + Δ),
      (Real.exp (-1) * (1 - Real.exp (-1)) / 2) / t ≤
        Real.exp (-t * wetSurvival f M) *
          (einFunc t - einFunc ((1 - wetSurvival f M) * t)) := fun M hM ↦ by
    obtain ⟨hs_lo, hs_hi⟩ := hwin M hM
    have hs0 : 0 ≤ wetSurvival f M := hnonneg M (hsub hM)
    have hts1 : t * wetSurvival f M ≤ 1 := (mul_le_mul_of_nonneg_left hs_hi ht0.le).trans_eq
      (mul_one_div_cancel ht0.ne')
    have hexp_lo : Real.exp (-1) ≤ Real.exp (-t * wetSurvival f M) :=
      Real.exp_le_exp.mpr (by linarith)
    let x : ℝ := (1 - wetSurvival f M) * t
    have hx1 : 1 ≤ x := by dsimp only [x]; nlinarith
    have hx0 : 0 ≤ x := by linarith
    have hxt : x ≤ t := by dsimp only [x]; nlinarith
    have hein_lo : (1 - Real.exp (-1)) / (2 * t) ≤
        einFunc t - einFunc ((1 - wetSurvival f M) * t) := by
      change (1 - Real.exp (-1)) / (2 * t) ≤ einFunc t - einFunc x
      rw [einFunc_sub_einFunc_eq hx0 hxt]
      have hkern : ∀ u ∈ Set.Ioc x t, (1 - Real.exp (-1)) / t ≤ (1 - Real.exp (-u)) / u :=
        fun u hu ↦ by
          have hu1 : 1 ≤ u := le_trans hx1 hu.1.le
          have hu0 : 0 < u := by linarith
          have hu_nn : 0 ≤ 1 - Real.exp (-u) :=
            sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by linarith)))
          exact div_le_div₀ hu_nn (sub_le_sub_left (Real.exp_le_exp.mpr (by linarith)) 1) hu0 hu.2
      have hint_e : ∫ _ in Set.Ioc x t, (1 - Real.exp (-1)) / t ≤
          ∫ u in Set.Ioc x t, (1 - Real.exp (-u)) / u :=
        setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
          ((integrableOn_einKernel t).mono_set (Set.Ioc_subset_Ioc_left hx0)) measurableSet_Ioc
          hkern
      rw [setIntegral_Ioc_const hxt] at hint_e
      have htx : t - x = wetSurvival f M * t := by dsimp only [x]; ring
      rw [htx] at hint_e
      have hcalc : (1 - Real.exp (-1)) / (2 * t) ≤
          (wetSurvival f M * t) * ((1 - Real.exp (-1)) / t) := by
        rw [show (wetSurvival f M * t) * ((1 - Real.exp (-1)) / t) =
          wetSurvival f M * (1 - Real.exp (-1)) by field_simp [ht0.ne']]
        calc
          (1 - Real.exp (-1)) / (2 * t) = (1 / (2 * t)) * (1 - Real.exp (-1)) := by ring
          _ ≤ wetSurvival f M * (1 - Real.exp (-1)) :=
              mul_le_mul_of_nonneg_right hs_lo h1e.le
      exact hcalc.trans hint_e
    calc
      (Real.exp (-1) * (1 - Real.exp (-1)) / 2) / t
        = Real.exp (-1) * ((1 - Real.exp (-1)) / (2 * t)) := by ring
      _ ≤ Real.exp (-t * wetSurvival f M) *
          (einFunc t - einFunc ((1 - wetSurvival f M) * t)) :=
        mul_le_mul hexp_lo hein_lo (by positivity) (Real.exp_pos _).le
  have hint_lo : Δ * ((Real.exp (-1) * (1 - Real.exp (-1)) / 2) / t) ≤ randomRecordCov f t := by
    rw [randomRecordCov_def]
    have h1 : ∫ _ in Set.Ioc A (A + Δ), (Real.exp (-1) * (1 - Real.exp (-1)) / 2) / t ≤
        ∫ M in Set.Ioc A (A + Δ), Real.exp (-t * wetSurvival f M) *
          (einFunc t - einFunc ((1 - wetSurvival f M) * t)) :=
      setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        (hi_int.mono_set hsub) measurableSet_Ioc hpt
    have h2 : ∫ M in Set.Ioc A (A + Δ), Real.exp (-t * wetSurvival f M) *
          (einFunc t - einFunc ((1 - wetSurvival f M) * t)) ≤
        ∫ M in Set.Ioi 0, Real.exp (-t * wetSurvival f M) *
          (einFunc t - einFunc ((1 - wetSurvival f M) * t)) :=
      setIntegral_mono_set hi_int ((ae_restrict_mem measurableSet_Ioi).mono fun M hM ↦
        (recordCovKernel_bounds ht0.le (hnonneg M hM) (hle1 M hM)).1) (Eventually.of_forall hsub)
    rw [setIntegral_Ioc_const (by linarith), show A + Δ - A = Δ by ring] at h1
    exact h1.trans h2
  refine hint_lo.trans_eq' ?_
  have hdiv_rpow : t ^ (-(1 - b₁ / b₂')) / t = (t ^ (2 - b₁ / b₂'))⁻¹ := by
    rw [← Real.rpow_neg ht0.le, div_eq_mul_inv, ← Real.rpow_neg_one t, ← Real.rpow_add ht0]
    congr 1; ring
  rw [Real.rpow_zero, mul_one]
  dsimp only [c_lo, Δ]
  rw [div_eq_mul_inv _ (t ^ _), ← hdiv_rpow]; ring

private lemma randomRecordCov_stretchedExp_upper {f : ℝ → ℝ}
    (hf_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ f x)
    (hf_int : IntegrableOn f (Set.Ioi 0)) (hf_norm : ∫ x in Set.Ioi 0, f x = 1)
    (hint_surv : IntegrableOn (wetSurvival f) (Set.Ioi 0))
    {γ X₀ K₁ b₁' : ℝ} (hγ : 0 < γ) (hX₀ : 1 ≤ X₀) (hK₁ : 1 ≤ K₁) (hb₁' : 0 < b₁')
    (hsurv_hi : ∀ M : ℝ, X₀ ≤ M → wetSurvival f M ≤ K₁ * Real.exp (-b₁' * M ^ γ)) :
    ∃ c_hi : ℝ, 0 < c_hi ∧ ∀ᶠ t : ℝ in atTop,
      randomRecordCov f t ≤ c_hi * (Real.log t) ^ (1 / γ) / t ^ (1 : ℝ) := by
  have hX₀0 : 0 < X₀ := by linarith
  let C_B : ℝ := (2 * (1 + Real.log K₁ / Real.log 2) / b₁') ^ (1 / γ)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hCB0 : 0 < C_B := Real.rpow_pos_of_pos
    (div_pos (mul_pos zero_lt_two
      (by linarith [div_nonneg (Real.log_nonneg hK₁) hlog2.le])) hb₁') _
  let I_tail : ℝ := ∫ M in Set.Ioi (0 : ℝ), Real.exp (-(b₁' / 2) * M ^ γ)
  have hI_tail_int : IntegrableOn (fun M : ℝ ↦ Real.exp (-(b₁' / 2) * M ^ γ)) (Set.Ioi 0) :=
    integrableOn_exp_neg_mul_rpow (half_pos hb₁') hγ
  have hI_tail_nn : 0 ≤ I_tail :=
    setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ (Real.exp_pos _).le
  let c_hi : ℝ := 4 * C_B + 2 * I_tail
  have hc_hi : 0 < c_hi := by linarith
  refine ⟨c_hi, hc_hi, ?_⟩
  have hnonneg : ∀ M ∈ Set.Ioi (0 : ℝ), 0 ≤ wetSurvival f M := fun _ hM ↦
    wetSurvival_nonneg_of_ae hf_nonneg hM.out.le
  have hle1 : ∀ M ∈ Set.Ioi (0 : ℝ), wetSurvival f M ≤ 1 := fun _ hM ↦
    wetSurvival_le_one hf_nonneg hf_int hf_norm hM.out.le
  filter_upwards [eventually_ge_atTop (max 2 (max (Real.exp 1) (Real.exp (b₁' * X₀ ^ γ / 2))))]
    with t ht_ge
  have ht2 : 2 ≤ t := le_trans (le_max_left _ _) ht_ge
  have ht_exp : Real.exp 1 ≤ t := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) ht_ge)
  have ht_X₀ : Real.exp (b₁' * X₀ ^ γ / 2) ≤ t :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) ht_ge)
  have ht0 : 0 < t := by linarith
  have hlog1 : 1 ≤ Real.log t := by
    have := Real.log_le_log (Real.exp_pos 1) ht_exp
    rwa [Real.log_exp] at this
  let B₂ : ℝ := tailCutoffB₂ γ b₁' K₁ t
  obtain ⟨hB₂0, hB₂_pow, hB₂_le⟩ := tailCutoffB₂_bounds hγ hb₁' hK₁ ht2
  have hX₀B₂ : X₀ ≤ B₂ := by
    have hlog_t : b₁' * X₀ ^ γ / 2 ≤ Real.log t := by
      have := Real.log_le_log (Real.exp_pos _) ht_X₀
      rwa [Real.log_exp] at this
    have hlog_KR : Real.log t ≤ Real.log (K₁ * t) :=
      Real.log_le_log ht0 (le_mul_of_one_le_left ht0.le hK₁)
    have hpow : X₀ ^ γ ≤ 2 * Real.log (K₁ * t) / b₁' := (le_div_iff₀ hb₁').mpr (by linarith)
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hX₀0.le γ) hpow (by positivity : 0 ≤ 1 / γ)
    rwa [← Real.rpow_mul hX₀0.le, mul_one_div_cancel hγ.ne', Real.rpow_one] at h1
  have hi_int := integrableOn_randomRecordCov_integrand hnonneg hle1 hint_surv ht0.le
  have hsplit : randomRecordCov f t =
      (∫ M in Set.Ioc 0 B₂, Real.exp (-t * wetSurvival f M) *
        (einFunc t - einFunc ((1 - wetSurvival f M) * t))) +
      ∫ M in Set.Ioi B₂, Real.exp (-t * wetSurvival f M) *
        (einFunc t - einFunc ((1 - wetSurvival f M) * t)) := by
    rw [randomRecordCov_def, ← Set.Ioc_union_Ioi_eq_Ioi hB₂0.le,
      setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hi_int.mono_set Set.Ioc_subset_Ioi_self) (hi_int.mono_set (Set.Ioi_subset_Ioi hB₂0.le))]
  have hP1 : ∫ M in Set.Ioc 0 B₂, Real.exp (-t * wetSurvival f M) *
        (einFunc t - einFunc ((1 - wetSurvival f M) * t)) ≤
      (4 * C_B) * (Real.log t) ^ (1 / γ) / t := by
    have hpt1 : ∀ M ∈ Set.Ioc 0 B₂,
        Real.exp (-t * wetSurvival f M) *
          (einFunc t - einFunc ((1 - wetSurvival f M) * t)) ≤ 4 / t := fun M hM ↦
      (le_div_iff₀' ht0).mpr (mul_recordCovKernel_le_four ht0 (hnonneg M hM.1) (hle1 M hM.1))
    have hint1 : ∫ M in Set.Ioc 0 B₂, Real.exp (-t * wetSurvival f M) *
          (einFunc t - einFunc ((1 - wetSurvival f M) * t)) ≤ ∫ _ in Set.Ioc 0 B₂, 4 / t :=
      setIntegral_mono_on (hi_int.mono_set Set.Ioc_subset_Ioi_self)
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc hpt1
    rw [setIntegral_Ioc_const hB₂0.le, sub_zero] at hint1
    calc
      ∫ M in Set.Ioc 0 B₂, Real.exp (-t * wetSurvival f M) *
          (einFunc t - einFunc ((1 - wetSurvival f M) * t))
        ≤ B₂ * (4 / t) := hint1
      _ ≤ (C_B * (Real.log t) ^ (1 / γ)) * (4 / t) := by gcongr
      _ = (4 * C_B) * (Real.log t) ^ (1 / γ) / t := by ring
  have hP2 : ∫ M in Set.Ioi B₂, Real.exp (-t * wetSurvival f M) *
        (einFunc t - einFunc ((1 - wetSurvival f M) * t)) ≤
      (2 * I_tail) * (Real.log t) ^ (1 / γ) / t := by
    have hpt2 : ∀ M ∈ Set.Ioi B₂,
        Real.exp (-t * wetSurvival f M) *
          (einFunc t - einFunc ((1 - wetSurvival f M) * t)) ≤
          (2 / t) * Real.exp (-(b₁' / 2) * M ^ γ) := fun M hM ↦ by
      have hMB₂ : B₂ ≤ M := hM.out.le
      have hMX₀ : X₀ ≤ M := le_trans hX₀B₂ hMB₂
      have hM0 : 0 < M := lt_of_lt_of_le hX₀0 hMX₀
      have hker := einFunc_sub_einFunc_le_two_mul ht0 (hnonneg M hM0) (hle1 M hM0)
      have hfar := stretchedExp_tail_far_bound hγ hb₁' hK₁ ht2 hsurv_hi hMX₀ hMB₂
      calc
        Real.exp (-t * wetSurvival f M) *
            (einFunc t - einFunc ((1 - wetSurvival f M) * t))
          ≤ 2 * wetSurvival f M := hker
        _ ≤ 2 * ((1 / t) * Real.exp (-(b₁' / 2) * M ^ γ)) :=
            mul_le_mul_of_nonneg_left hfar zero_le_two
        _ = (2 / t) * Real.exp (-(b₁' / 2) * M ^ γ) := by ring
    have hint2 : ∫ M in Set.Ioi B₂, Real.exp (-t * wetSurvival f M) *
          (einFunc t - einFunc ((1 - wetSurvival f M) * t)) ≤
        ∫ M in Set.Ioi B₂, (2 / t) * Real.exp (-(b₁' / 2) * M ^ γ) :=
      setIntegral_mono_on (hi_int.mono_set (Set.Ioi_subset_Ioi hB₂0.le))
        ((hI_tail_int.mono_set (Set.Ioi_subset_Ioi hB₂0.le)).const_mul _) measurableSet_Ioi hpt2
    have hsub_tail : ∫ M in Set.Ioi B₂, Real.exp (-(b₁' / 2) * M ^ γ) ≤ I_tail :=
      setIntegral_mono_set hI_tail_int (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
        (Eventually.of_forall fun _ hM ↦ lt_of_le_of_lt hB₂0.le hM)
    rw [MeasureTheory.integral_const_mul] at hint2
    have hlog_rpow : 1 ≤ (Real.log t) ^ (1 / γ) := Real.one_le_rpow hlog1 (by positivity)
    calc
      ∫ M in Set.Ioi B₂, Real.exp (-t * wetSurvival f M) *
          (einFunc t - einFunc ((1 - wetSurvival f M) * t))
        ≤ (2 / t) * I_tail := hint2.trans (mul_le_mul_of_nonneg_left hsub_tail (by positivity))
      _ = (2 * I_tail) * 1 / t := by ring
      _ ≤ (2 * I_tail) * (Real.log t) ^ (1 / γ) / t :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hlog_rpow (mul_nonneg zero_le_two hI_tail_nn)) ht0.le
  rw [hsplit, Real.rpow_one]
  exact (add_le_add hP1 hP2).trans_eq (by dsimp only [c_hi]; ring)

/-- Universal large-`t` logarithmic power-law decay exponent `log C(t) / log t → -1` (`ν = 1`)
for general stretched-exponential wet-day densities `-log f(x) / x^γ → a` (`γ > 0`, `a > 0`,
`Draft_prl_sub.tex` lines 63–64, 165–167, 187, 228). -/
theorem tendsto_log_randomRecordCov_stretchedExp_div_log {f : ℝ → ℝ}
    (hf_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ f x)
    (hf_int : IntegrableOn f (Set.Ioi 0)) (hf_norm : ∫ x in Set.Ioi 0, f x = 1)
    {γ a : ℝ} (hγ : 0 < γ) (ha : 0 < a)
    (hf_pos : ∀ᶠ x in atTop, 0 < f x)
    (hf_tail : Tendsto (fun x : ℝ ↦ -Real.log (f x) / x ^ γ) atTop (nhds a)) :
    Tendsto (fun t : ℝ ↦ Real.log (randomRecordCov f t) / Real.log t)
      atTop (nhds (-1)) := by
  have hint_surv :=
    integrableOn_wetSurvival_of_stretchedExpTail hf_nonneg hf_int hγ ha hf_pos hf_tail
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨b₁', b₁, b₂, b₂', hb₁', hb₁, hb₁a, hab₂, hb₂, _, hν_lo⟩ :=
    stretchedExp_params ha hδ
  obtain ⟨X₀, K₁, hX₀, hK₁, hf_le, hsurv_bounds⟩ :=
    stretchedExp_survival_bounds hf_nonneg hf_int hγ hf_pos hf_tail hb₁' hb₁ hb₁a hab₂ hb₂
  have hb₁_pos : 0 < b₁ := hb₁'.trans hb₁
  have hb₂'_pos : 0 < b₂' := hb₁_pos.trans (hb₁a.trans (hab₂.trans hb₂))
  obtain ⟨c_lo, hc_lo, hlo⟩ := randomRecordCov_stretchedExp_lower hf_nonneg hf_int hf_norm
    hint_surv hγ hX₀ hb₁_pos hb₂'_pos hf_le fun M hM ↦ (hsurv_bounds M hM).1
  obtain ⟨c_hi, hc_hi, hhi⟩ := randomRecordCov_stretchedExp_upper hf_nonneg hf_int hf_norm
    hint_surv hγ hX₀ hK₁ hb₁' fun M hM ↦ (hsurv_bounds M hM).2
  exact eventually_dist_log_div_log_neg_one_lt_real hc_lo hc_hi hν_lo
    (by linarith : 1 - δ < 1) hlo hhi

end Papers.arxiv_2610_23217
