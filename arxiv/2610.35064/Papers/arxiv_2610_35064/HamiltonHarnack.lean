/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ze-Yu Ye, Xiao-Liu Wang, "Type-II
   Singularities of Immersed Locally Convex Curves Evolving under Generalized Anisotropic Gage
   Area-Preserving Flows with Slow Curvature Speeds", arXiv:2610.35064,
   https://arxiv.org/abs/2610.35064. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_35064.HamiltonRescaling

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Nonlocal Term Decay and Differential Harnack Estimate under Hamilton's Rescaling

Uniform decay of the rescaled nonlocal forcing `η_j(τ)` and its derivative on compact rescaled
time intervals, together with the differential and integrated Harnack estimates for
`z_j(θ, τ) = (v_j)_τ(θ, τ) / v_j(θ, τ)` along Hamilton's blow-up rescaling sequence.

## Main declarations

* `Papers.«arxiv-2610.35064».rescaledLength`, `Papers.«arxiv-2610.35064».rescaledNumerator`,
  `Papers.«arxiv-2610.35064».rescaledLength_eq_angleLength`,
  `Papers.«arxiv-2610.35064».rescaledNonlocal_eq_div`,
  `Papers.«arxiv-2610.35064».deriv_rescaledLength_eq`,
  `Papers.«arxiv-2610.35064».deriv_rescaledNumerator_eq`,
  `Papers.«arxiv-2610.35064».rescaled_nonlocal_tendsto_zero`: uniform decay of `η_j` and `η_j'`
  on compact rescaled time intervals (`Lemma 4.3`, `\eqref{eq:eta-zero}`).
* `Papers.«arxiv-2610.35064».rescaledLogDeriv`,
  `Papers.«arxiv-2610.35064».deriv_rescaledLogDeriv_eq`,
  `Papers.«arxiv-2610.35064».rescaled_harnack`,
  `Papers.«arxiv-2610.35064».rescaled_integrated_harnack`: differential and integrated Harnack
  estimates for `z_j = (v_j)_τ / v_j` (`Lemma 4.4`, `\eqref{eq:harnack}`–
  `\eqref{eq:integrated-harnack}`).

## Source correspondence

* Source: `Type-II_Singularitiy_under_Anisotropic_Gage_flow.tex`
  (`arXiv:2610.35064`), Section 4.3–4.4 (`\label{sec:profile}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2610_35064

open Filter Function MeasureTheory Set Topology
open scoped ContDiff Interval Real

/-! ### Disappearance of the nonlocal term (`Lemma 4.3`) -/

/-- Rescaled Euclidean length `𝓛_j(τ) = Q_j L(t_j + τ / q_j^p)`. -/
@[expose] def rescaledLength {m : ℕ} {a : Anisotropy m} {α T : ℝ}
    (flow : AnisotropicGageFlow m a α T) (seq : HamiltonRescalingSeq flow)
    (j : ℕ) (τ : ℝ) : ℝ :=
  seq.Q_j j * flow.L (seq.t_j j + τ / (seq.q_j j) ^ flow.p)

theorem rescaledLength_def {m : ℕ} {a : Anisotropy m} {α T : ℝ}
    (flow : AnisotropicGageFlow m a α T) (seq : HamiltonRescalingSeq flow)
    (j : ℕ) (τ : ℝ) :
    rescaledLength flow seq j τ =
      seq.Q_j j * flow.L (seq.t_j j + τ / (seq.q_j j) ^ flow.p) := rfl

/-- Rescaled nonlocal numerator `J_j(τ) = ∫_0^{2mπ} φ(θ) v_j(θ, τ)^{1 - 1/α} dθ`. -/
@[expose] def rescaledNumerator {m : ℕ} {a : Anisotropy m} {α T : ℝ}
    (flow : AnisotropicGageFlow m a α T) (seq : HamiltonRescalingSeq flow)
    (j : ℕ) (τ : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..period m, a.φ θ * (rescaledSpeed flow seq j θ τ) ^ (1 - 1 / α)

theorem rescaledNumerator_def {m : ℕ} {a : Anisotropy m} {α T : ℝ}
    (flow : AnisotropicGageFlow m a α T) (seq : HamiltonRescalingSeq flow)
    (j : ℕ) (τ : ℝ) :
    rescaledNumerator flow seq j τ =
      ∫ θ in (0 : ℝ)..period m, a.φ θ * (rescaledSpeed flow seq j θ τ) ^ (1 - 1 / α) := rfl

/-- Equivalence `𝓛_j(τ) = ∫_0^{2mπ} φ(θ) / v_j(θ, τ)^{1/α} dθ`. -/
theorem rescaledLength_eq_angleLength {m : ℕ} {a : Anisotropy m} {α T : ℝ}
    (flow : AnisotropicGageFlow m a α T) (seq : HamiltonRescalingSeq flow)
    {j : ℕ} {τ : ℝ} (ht : rescaledTime flow seq j τ ∈ Ico 0 T) :
    rescaledLength flow seq j τ = angleLength m a α (fun θ ↦ rescaledSpeed flow seq j θ τ) := by
  set t : ℝ := rescaledTime flow seq j τ
  have hQ_pos : 0 < seq.Q_j j := by rw [seq.Q_def j]; exact Real.rpow_pos_of_pos (seq.q_pos j) _
  rw [rescaledLength_def, flow.L_def, angleLength_def, angleLength_def,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [rescaledSpeed_def]
  dsimp only [t] at ht ⊢
  rw [rescaledTime_def] at ht
  rw [Real.div_rpow (flow.v_pos θ _ ht).le (seq.q_pos j).le, ← seq.Q_def j]; field_simp [hQ_pos.ne']

/-- Quotient representation `η_j(τ) = J_j(τ) / 𝓛_j(τ)`. -/
theorem rescaledNonlocal_eq_div {m : ℕ} {a : Anisotropy m} {α T : ℝ}
    (flow : AnisotropicGageFlow m a α T) (seq : HamiltonRescalingSeq flow)
    {j : ℕ} {τ : ℝ} (ht : rescaledTime flow seq j τ ∈ Ico 0 T) :
    rescaledNonlocal flow seq j τ =
      rescaledNumerator flow seq j τ / rescaledLength flow seq j τ := by
  have hq_pos := seq.q_pos j; have hL_pos := flow.L_pos ht
  have hQ_pos : 0 < seq.Q_j j := by rw [seq.Q_def j]; exact Real.rpow_pos_of_pos hq_pos _
  set t : ℝ := rescaledTime flow seq j τ
  have hrpow_sub : ∀ {x : ℝ}, 0 < x → x ^ (1 - 1 / α) = x / x ^ (1 / α) := fun hx ↦ by
    rw [sub_eq_add_neg, Real.rpow_add hx, Real.rpow_one, Real.rpow_neg hx.le, ← div_eq_mul_inv]
  have hJ_eq : rescaledNumerator flow seq j τ =
      (seq.Q_j j / seq.q_j j) * nonlocalNumerator m a α (fun θ ↦ flow.v θ t) := by
    rw [rescaledNumerator_def, nonlocalNumerator_def, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hv_pos := flow.v_pos θ t ht
    rw [hrpow_sub (rescaledSpeed_pos flow seq θ ht), hrpow_sub hv_pos, rescaledSpeed_def]
    change a.φ θ * ((flow.v θ t / seq.q_j j) / (flow.v θ t / seq.q_j j) ^ (1 / α)) =
      (seq.Q_j j / seq.q_j j) * (a.φ θ * (flow.v θ t / (flow.v θ t) ^ (1 / α)))
    rw [Real.div_rpow hv_pos.le hq_pos.le, ← seq.Q_def j]
    field_simp [hq_pos.ne', hQ_pos.ne', (Real.rpow_pos_of_pos hv_pos (1 / α)).ne']
  rw [hJ_eq, rescaledNonlocal_def, rescaledLength_def, flow.lam_def, nonlocalTerm_def]
  change (nonlocalNumerator m a α (fun θ ↦ flow.v θ t) / flow.L t) / seq.q_j j =
    ((seq.Q_j j / seq.q_j j) * nonlocalNumerator m a α (fun θ ↦ flow.v θ t)) /
      (seq.Q_j j * flow.L t)
  field_simp [hq_pos.ne', hQ_pos.ne', hL_pos.ne']

private lemma hasDerivAt_rescaledLength {m : ℕ} {a : Anisotropy m} {α T : ℝ}
    (flow : AnisotropicGageFlow m a α T) (seq : HamiltonRescalingSeq flow)
    {j : ℕ} {τ : ℝ} (ht : rescaledTime flow seq j τ ∈ Ioo 0 T) :
    HasDerivAt (rescaledLength flow seq j)
      (-(∫ θ in (0 : ℝ)..period m, rescaledSpeed flow seq j θ τ) +
        period m * rescaledNonlocal flow seq j τ) τ := by
  have hq_pos := seq.q_pos j; set t : ℝ := rescaledTime flow seq j τ
  have ht_d : HasDerivAt (rescaledTime flow seq j) (1 / (seq.q_j j) ^ flow.p) τ := by
    rw [show rescaledTime flow seq j = fun x ↦ seq.t_j j + x / (seq.q_j j) ^ flow.p from
      funext (rescaledTime_def flow seq j)]
    simpa using ((hasDerivAt_id τ).div_const ((seq.q_j j) ^ flow.p)).const_add (seq.t_j j)
  have hL_d : HasDerivAt (rescaledLength flow seq j)
      (seq.Q_j j * (deriv flow.L t * (1 / (seq.q_j j) ^ flow.p))) τ := by
    have hd := ((flow.hasDerivAt_L ht).comp τ ht_d).const_mul (seq.Q_j j)
    rwa [← (flow.hasDerivAt_L ht).deriv] at hd
  rw [flow.deriv_L_eq ht] at hL_d
  have hQ_ratio : seq.Q_j j * (1 / (seq.q_j j) ^ flow.p) = (seq.q_j j)⁻¹ := by
    rw [seq.Q_def j, flow.p_def, add_comm (1 : ℝ) (1 / α), Real.rpow_add hq_pos, Real.rpow_one]
    field_simp [hq_pos.ne', (Real.rpow_pos_of_pos hq_pos (1 / α)).ne']
  have hint_eq : (seq.q_j j)⁻¹ * ∫ θ in (0 : ℝ)..period m, flow.v θ t =
      ∫ θ in (0 : ℝ)..period m, rescaledSpeed flow seq j θ τ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    dsimp only [t]; rw [rescaledSpeed_def, rescaledTime_def, mul_comm, ← div_eq_mul_inv]
  convert hL_d using 1
  calc -(∫ θ in (0 : ℝ)..period m, rescaledSpeed flow seq j θ τ) +
          period m * rescaledNonlocal flow seq j τ
      = -(seq.Q_j j * (1 / (seq.q_j j) ^ flow.p) *
          ∫ θ in (0 : ℝ)..period m, flow.v θ t) +
          period m * (flow.lam t * (seq.Q_j j * (1 / (seq.q_j j) ^ flow.p))) := by
        dsimp only [t]; rw [hQ_ratio, hint_eq, rescaledNonlocal_def, rescaledTime_def]; ring
    _ = seq.Q_j j * ((-(∫ θ in (0 : ℝ)..period m, flow.v θ t) +
          period m * flow.lam t) * (1 / (seq.q_j j) ^ flow.p)) := by ring

/-- First variation of rescaled length: `𝓛_j'(τ) = -∫_0^{2mπ} v_j(θ, τ) dθ + 2mπ η_j(τ)`. -/
theorem deriv_rescaledLength_eq {m : ℕ} {a : Anisotropy m} {α T : ℝ}
    (flow : AnisotropicGageFlow m a α T) (seq : HamiltonRescalingSeq flow)
    {j : ℕ} {τ : ℝ} (ht : rescaledTime flow seq j τ ∈ Ioo 0 T) :
    deriv (rescaledLength flow seq j) τ =
      -(∫ θ in (0 : ℝ)..period m, rescaledSpeed flow seq j θ τ) +
        period m * rescaledNonlocal flow seq j τ :=
  (hasDerivAt_rescaledLength flow seq ht).deriv

private lemma hasDerivAt_rescaledNumerator {m : ℕ} {a : Anisotropy m} {α T : ℝ}
    (flow : AnisotropicGageFlow m a α T) (seq : HamiltonRescalingSeq flow)
    {j : ℕ} {τ : ℝ} (ht : rescaledTime flow seq j τ ∈ Ioo 0 T) :
    HasDerivAt (rescaledNumerator flow seq j)
      ((α - 1) * ∫ θ in (0 : ℝ)..period m,
        (-(deriv (fun θ' ↦ rescaledSpeed flow seq j θ' τ) θ) ^ 2 +
          (rescaledSpeed flow seq j θ τ) ^ 2 -
          rescaledNonlocal flow seq j τ * rescaledSpeed flow seq j θ τ)) τ := by
  set v := rescaledSpeed flow seq j; set η := rescaledNonlocal flow seq j
  let I_T : Set ℝ := Ioo (-(seq.q_j j) ^ flow.p * seq.t_j j)
    ((seq.q_j j) ^ flow.p * (T - seq.t_j j))
  have hv_sm := rescaledSpeed_smoothOn flow seq j
  have hv_pos_on : ∀ s ∈ I_T, ∀ θ, 0 < v θ s := fun s hs θ ↦
    rescaledSpeed_pos flow seq θ
      (Ioo_subset_Ico_self ((rescaledTime_mem_Ioo_T_iff flow seq j s).mpr hs))
  let F : ℝ → ℝ → ℝ := fun s θ ↦ a.φ θ * (v θ s) ^ (1 - 1 / α)
  let F' : ℝ → ℝ → ℝ := fun s θ ↦
    a.φ θ * ((1 - 1 / α) * (v θ s) ^ (-1 / α) * deriv (v θ) s)
  have hφ_c : ContinuousOn (fun p : ℝ × ℝ ↦ a.φ p.2) (I_T ×ˢ Icc 0 (period m)) :=
    (a.φ_smooth.continuous.comp continuous_snd).continuousOn
  have hv_c : ContinuousOn (uncurry fun s θ ↦ v θ s) (I_T ×ˢ Icc 0 (period m)) :=
    hv_sm.continuousOn.comp (continuous_snd.prodMk continuous_fst).continuousOn
      fun p hp ↦ ⟨mem_univ p.2, hp.1⟩
  have hvt_c : ContinuousOn (uncurry fun s θ ↦ deriv (v θ) s) (I_T ×ˢ Icc 0 (period m)) :=
    (contDiffOn_partial_tau hv_sm).continuousOn.comp
      (continuous_snd.prodMk continuous_fst).continuousOn fun p hp ↦ ⟨mem_univ p.2, hp.1⟩
  have hF_c : ContinuousOn (uncurry F) (I_T ×ˢ Icc 0 (period m)) :=
    hφ_c.mul (hv_c.rpow_const fun p hp ↦ Or.inl (hv_pos_on p.1 hp.1 p.2).ne')
  have hF'_c : ContinuousOn (uncurry F') (I_T ×ˢ Icc 0 (period m)) :=
    hφ_c.mul ((continuousOn_const.mul
      (hv_c.rpow_const fun p hp ↦ Or.inl (hv_pos_on p.1 hp.1 p.2).ne')).mul hvt_c)
  have hint := hasDerivAt_integral_of_smooth_Ioo (period_nonneg m) hF_c hF'_c
    (fun s hs θ _ ↦ by
      have hrp := (Real.hasDerivAt_rpow_const (p := 1 - 1 / α)
        (Or.inl (hv_pos_on s hs θ).ne')).comp s (hasDerivAt_tau_of_smoothOn hv_sm θ hs)
      rw [show 1 - 1 / α - 1 = -1 / α by ring] at hrp; exact hrp.const_mul (a.φ θ))
    ((rescaledTime_mem_Ioo_T_iff flow seq j τ).mp ht)
  have ht_ico : rescaledTime flow seq j τ ∈ Ico 0 T := Ioo_subset_Ico_self ht
  have hv_s : ContDiff ℝ ∞ (fun θ' ↦ v θ' τ) := rescaledSpeed_slice_smooth flow seq ht_ico
  have hv1_s : ContDiff ℝ ∞ (deriv (fun θ' ↦ v θ' τ)) := by simpa using hv_s.iterate_deriv 1
  have hv2_s : ContDiff ℝ ∞ (deriv (deriv (fun θ' ↦ v θ' τ))) := by
    simpa using hv1_s.iterate_deriv 1
  have hsimp : (∫ θ in (0 : ℝ)..period m, F' τ θ) = (α - 1) * ∫ θ in (0 : ℝ)..period m,
      (v θ τ * deriv (deriv (fun θ' ↦ v θ' τ)) θ + ((v θ τ) ^ 2 - η τ * v θ τ)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hvs_pos := rescaledSpeed_pos flow seq θ ht_ico
    have hφ1 : a.φ θ / a.φ θ = 1 := div_self (a.φ_pos θ).ne'
    dsimp only [F']; rw [deriv_rescaledSpeed_eq flow seq ht]
    have hpow : (v θ τ) ^ (-1 / α) * (v θ τ) ^ flow.p = v θ τ := by
      rw [← Real.rpow_add hvs_pos, flow.p_def,
        show -1 / α + (1 + 1 / α) = (1 : ℝ) by ring, Real.rpow_one]
    have hcoeff : (1 - 1 / α) * α = α - 1 := by field_simp [flow.hα_pos.ne']
    calc a.φ θ * ((1 - 1 / α) * (v θ τ) ^ (-1 / α) *
          ((α * (v θ τ) ^ flow.p / a.φ θ) *
            (deriv (deriv (fun θ' ↦ v θ' τ)) θ + v θ τ - η τ)))
        = (a.φ θ / a.φ θ) * (((1 - 1 / α) * α) * ((v θ τ) ^ (-1 / α) * (v θ τ) ^ flow.p) *
          (deriv (deriv (fun θ' ↦ v θ' τ)) θ + v θ τ - η τ)) := by ring
      _ = (α - 1) * (v θ τ * deriv (deriv (fun θ' ↦ v θ' τ)) θ +
            ((v θ τ) ^ 2 - η τ * v θ τ)) := by rw [hφ1, one_mul, hcoeff, hpow]; ring
  have hibp : ∫ θ in (0 : ℝ)..period m, v θ τ * deriv (deriv (fun θ' ↦ v θ' τ)) θ =
      -∫ θ in (0 : ℝ)..period m, (deriv (fun θ' ↦ v θ' τ) θ) ^ 2 := by
    rw [integral_mul_deriv_eq_zero_of_periodic hv_s hv1_s (rescaledSpeed_periodic flow seq ht_ico)
      (periodic_deriv_of_periodic (hv_s.differentiable (by simp))
        (rescaledSpeed_periodic flow seq ht_ico))]
    congr 1; refine intervalIntegral.integral_congr fun θ _ ↦ ?_; ring
  have h1 : IntervalIntegrable
      (fun θ ↦ v θ τ * deriv (deriv (fun θ' ↦ v θ' τ)) θ) volume 0 (period m) :=
    (hv_s.continuous.mul hv2_s.continuous).intervalIntegrable 0 (period m)
  have h2 : IntervalIntegrable (fun θ ↦ (v θ τ) ^ 2 - η τ * v θ τ) volume 0 (period m) :=
    ((hv_s.continuous.pow 2).sub
      (continuous_const.mul hv_s.continuous)).intervalIntegrable 0 (period m)
  have h3_neg : IntervalIntegrable
      (fun θ ↦ -(deriv (fun θ' ↦ v θ' τ) θ) ^ 2) volume 0 (period m) :=
    (hv1_s.continuous.pow 2).neg.intervalIntegrable 0 (period m)
  have heq : (∫ θ in (0 : ℝ)..period m, F' τ θ) =
      (α - 1) * ∫ θ in (0 : ℝ)..period m,
        (-(deriv (fun θ' ↦ v θ' τ) θ) ^ 2 + (v θ τ) ^ 2 - η τ * v θ τ) := by
    rw [hsimp]; congr 1
    rw [intervalIntegral.integral_add h1 h2, hibp, ← intervalIntegral.integral_neg,
      ← intervalIntegral.integral_add h3_neg h2]
    refine intervalIntegral.integral_congr (E := ℝ) fun θ _ ↦ ?_
    ring
  rw [heq] at hint
  exact hint

/-- First variation of rescaled nonlocal numerator: `J_j'(τ) = (α - 1) ∫_0^{2mπ} (-(v_j)_θ^2 + v_j^2
- η_j v_j) dθ`. -/
theorem deriv_rescaledNumerator_eq {m : ℕ} {a : Anisotropy m} {α T : ℝ}
    (flow : AnisotropicGageFlow m a α T) (seq : HamiltonRescalingSeq flow)
    {j : ℕ} {τ : ℝ} (ht : rescaledTime flow seq j τ ∈ Ioo 0 T) :
    deriv (rescaledNumerator flow seq j) τ =
      (α - 1) * ∫ θ in (0 : ℝ)..period m,
        (-(deriv (fun θ' ↦ rescaledSpeed flow seq j θ' τ) θ) ^ 2 +
          (rescaledSpeed flow seq j θ τ) ^ 2 -
          rescaledNonlocal flow seq j τ * rescaledSpeed flow seq j θ τ) :=
  (hasDerivAt_rescaledNumerator flow seq ht).deriv

private lemma rescaled_nonlocal_sequences {m : ℕ} {a : Anisotropy m} {α T : ℝ}
    (flow : AnisotropicGageFlow m a α T) (seq : HamiltonRescalingSeq flow)
    (hl₀ : ∃ l₀ > 0, ∀ t ∈ Ico 0 T, l₀ ≤ flow.L t)
    {R : ℝ} (hR : 0 < R) :
    ∃ (B_η B_η' : ℕ → ℝ),
      (∀ j, 0 ≤ B_η j) ∧ (∀ j, 0 ≤ B_η' j) ∧
      Tendsto B_η atTop (𝓝 0) ∧ Tendsto B_η' atTop (𝓝 0) ∧
      ∃ J : ℕ, ∀ j ≥ J, ∀ τ ∈ Icc (-R) R,
        |rescaledNonlocal flow seq j τ| ≤ B_η j ∧
          |deriv (rescaledNonlocal flow seq j) τ| ≤ B_η' j := by
  obtain ⟨l₀, hl₀_pos, hl₀⟩ := hl₀
  obtain ⟨M_0, hM_0_pos, J₀, hJ₀⟩ := rescaled_gradient_bound flow seq hR
  obtain ⟨J₁, hJ₁⟩ := eventually_rescaledTime_mem_Ioo flow seq hR
  obtain ⟨J₂, hJ₂⟩ := eventually_atTop.mp (tendsto_atTop.mp seq.q_tendsto 1)
  have hα := flow.hα_pos
  have hK_pos := a.totalAnisotropicCurvature_pos flow.hm
  have hQ_pos : ∀ j, 0 < seq.Q_j j := fun j ↦ by
    rw [seq.Q_def j]; exact Real.rpow_pos_of_pos (seq.q_pos j) _
  have hQ_tendsto : Tendsto seq.Q_j atTop atTop := by
    rw [show seq.Q_j = fun j ↦ (seq.q_j j) ^ (1 / α) from funext seq.Q_def]
    exact (tendsto_rpow_atTop (one_div_pos.mpr flow.hα_pos)).comp seq.q_tendsto
  set M_η0 : ℝ := (a.totalAnisotropicCurvature / l₀) ^ α
  have hM_η0_nn : 0 ≤ M_η0 := Real.rpow_nonneg (div_nonneg hK_pos.le hl₀_pos.le) _
  set M_L : ℝ := period m * (M_0 + M_η0)
  set M_J : ℝ := |α - 1| * (period m * (M_0 ^ 2 + M_0 ^ 2 + M_η0 * M_0))
  have hML_nn : 0 ≤ M_L := mul_nonneg (period_nonneg m) (by positivity)
  have hMJ_nn : 0 ≤ M_J := mul_nonneg (abs_nonneg _) (mul_nonneg (period_nonneg m) (by positivity))
  let B_η : ℕ → ℝ := fun j ↦ (a.totalAnisotropicCurvature / (seq.Q_j j * l₀)) ^ α
  let B_η' : ℕ → ℝ := fun j ↦ M_J / (seq.Q_j j * l₀) + B_η j * (M_L / (seq.Q_j j * l₀))
  have hB_η_nn : ∀ j, 0 ≤ B_η j := fun j ↦
    Real.rpow_nonneg (div_nonneg hK_pos.le (mul_nonneg (hQ_pos j).le hl₀_pos.le)) _
  have hconst_div : ∀ C : ℝ, Tendsto (fun j ↦ C / (seq.Q_j j * l₀)) atTop (𝓝 0) := fun C ↦ by
    rw [show (fun j ↦ C / (seq.Q_j j * l₀)) = fun j ↦ C * (seq.Q_j j * l₀)⁻¹ from
      funext fun _ ↦ div_eq_mul_inv _ _]
    simpa using
      (tendsto_inv_atTop_zero.comp (Tendsto.atTop_mul_const hl₀_pos hQ_tendsto)).const_mul C
  have hB_η_tendsto : Tendsto B_η atTop (𝓝 0) := by
    have h0 := (Real.continuousAt_rpow_const 0 α (Or.inr flow.hα_pos.le)).tendsto
    rw [Real.zero_rpow flow.hα_pos.ne'] at h0
    exact h0.comp (hconst_div a.totalAnisotropicCurvature)
  refine ⟨B_η, B_η', hB_η_nn,
    fun j ↦ add_nonneg (div_nonneg hMJ_nn (mul_nonneg (hQ_pos j).le hl₀_pos.le))
      (mul_nonneg (hB_η_nn j) (div_nonneg hML_nn (mul_nonneg (hQ_pos j).le hl₀_pos.le))),
    hB_η_tendsto, by simpa using (hconst_div M_J).add (hB_η_tendsto.mul (hconst_div M_L)),
    max J₀ (max J₁ J₂), fun j hj τ hτ ↦ ?_⟩
  set v := rescaledSpeed flow seq j; set η := rescaledNonlocal flow seq j
  set 𝓛 := rescaledLength flow seq j; set J_num := rescaledNumerator flow seq j
  have hj₀ := le_of_max_le_left hj
  have hj₁ := le_of_max_le_left (le_of_max_le_right hj)
  have hj₂ := le_of_max_le_right (le_of_max_le_right hj)
  have ht_ioo' : rescaledTime flow seq j τ ∈ Ioo 0 T :=
    ⟨(hJ₁ j hj₁ τ hτ).1, lt_trans (hJ₁ j hj₁ τ hτ).2 (seq.T_j_lt_T j)⟩
  have ht_ico : rescaledTime flow seq j τ ∈ Ico 0 T := Ioo_subset_Ico_self ht_ioo'
  have hL_ge : seq.Q_j j * l₀ ≤ 𝓛 τ := mul_le_mul_of_nonneg_left (hl₀ _ ht_ico) (hQ_pos j).le
  have hL_pos := lt_of_lt_of_le (mul_pos (hQ_pos j) hl₀_pos) hL_ge
  have hη_pos : 0 < η τ := div_pos (flow.lam_pos ht_ico) (seq.q_pos j)
  have hQ_ge1 : 1 ≤ seq.Q_j j := by
    rw [seq.Q_def j]; exact Real.one_le_rpow (hJ₂ j hj₂) (one_div_nonneg.mpr flow.hα_pos.le)
  have hη_le_B : η τ ≤ B_η j := by
    have hQ_rpow : (seq.Q_j j) ^ α = seq.q_j j := by
      rw [seq.Q_def j, ← Real.rpow_mul (seq.q_pos j).le, one_div_mul_cancel flow.hα_pos.ne',
        Real.rpow_one]
    have h1 := div_le_div_of_nonneg_right (flow.lam_le_rpow_div ht_ico) (seq.q_pos j).le
    have h2 : (a.totalAnisotropicCurvature / flow.L (rescaledTime flow seq j τ)) ^ α / seq.q_j j =
        (a.totalAnisotropicCurvature / (seq.Q_j j * flow.L (rescaledTime flow seq j τ))) ^ α := by
      rw [← hQ_rpow, ← Real.div_rpow (div_nonneg hK_pos.le (flow.L_pos ht_ico).le) (hQ_pos j).le,
        div_div, mul_comm (flow.L _)]
    calc η τ = flow.lam (rescaledTime flow seq j τ) / seq.q_j j := rfl
      _ ≤ (a.totalAnisotropicCurvature / (seq.Q_j j * flow.L (rescaledTime flow seq j τ))) ^ α :=
          h2 ▸ h1
      _ ≤ B_η j := Real.rpow_le_rpow
          (div_nonneg hK_pos.le (mul_pos (hQ_pos j) (flow.L_pos ht_ico)).le)
          (div_le_div_of_nonneg_left hK_pos.le (mul_pos (hQ_pos j) hl₀_pos)
            (mul_le_mul_of_nonneg_left (hl₀ _ ht_ico) (hQ_pos j).le)) hα.le
  have hη_le_M : η τ ≤ M_η0 := hη_le_B.trans <| Real.rpow_le_rpow
    (div_nonneg hK_pos.le (mul_pos (hQ_pos j) hl₀_pos).le)
    (div_le_div_of_nonneg_left hK_pos.le hl₀_pos (le_mul_of_one_le_left hl₀_pos.le hQ_ge1)) hα.le
  have hL'_le : |deriv 𝓛 τ| ≤ M_L := by
    rw [deriv_rescaledLength_eq flow seq ht_ioo']
    have hint_le := abs_integral_le_mul_of_le (period_nonneg m)
      (rescaledSpeed_slice_smooth flow seq ht_ico).continuous fun θ _ ↦ by
        rw [abs_of_pos (rescaledSpeed_pos flow seq θ ht_ico)]; exact (hJ₀ j hj₀ θ τ hτ).1
    have h2 : |period m * η τ| ≤ period m * M_η0 := by
      rw [abs_mul, abs_of_nonneg (period_nonneg m), abs_of_pos hη_pos]
      exact mul_le_mul_of_nonneg_left hη_le_M (period_nonneg m)
    calc |-(∫ θ in (0 : ℝ)..period m, v θ τ) + period m * η τ|
        ≤ |-(∫ θ in (0 : ℝ)..period m, v θ τ)| + |period m * η τ| := abs_add_le _ _
      _ ≤ (period m - 0) * M_0 + period m * M_η0 := by rw [abs_neg]; exact add_le_add hint_le h2
      _ = M_L := by dsimp [M_L]; ring
  have hJ'_le : |deriv J_num τ| ≤ M_J := by
    rw [deriv_rescaledNumerator_eq flow seq ht_ioo']
    have hv_s : ContDiff ℝ ∞ (fun θ' ↦ v θ' τ) := rescaledSpeed_slice_smooth flow seq ht_ico
    have hv1_s : ContDiff ℝ ∞ (deriv (fun θ' ↦ v θ' τ)) := by simpa using hv_s.iterate_deriv 1
    have hcont : Continuous
        (fun θ ↦ -(deriv (fun θ' ↦ v θ' τ) θ) ^ 2 + (v θ τ) ^ 2 - η τ * v θ τ) :=
      ((hv1_s.continuous.pow 2).neg.add (hv_s.continuous.pow 2)).sub
        (continuous_const.mul hv_s.continuous)
    have hint_le := abs_integral_le_mul_of_le (period_nonneg m) hcont
      (M := M_0 ^ 2 + M_0 ^ 2 + M_η0 * M_0) fun θ _ ↦ by
        obtain ⟨hv_le, hdv_le⟩ := hJ₀ j hj₀ θ τ hτ
        have hv_pos := rescaledSpeed_pos flow seq θ ht_ico
        have h1 : |-(deriv (fun θ' ↦ v θ' τ) θ) ^ 2| ≤ M_0 ^ 2 := by
          rw [abs_neg, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hdv_le 2
        have h2 : |(v θ τ) ^ 2| ≤ M_0 ^ 2 := by
          rw [abs_pow, abs_of_pos hv_pos]; exact pow_le_pow_left₀ hv_pos.le hv_le 2
        have h3 : |η τ * v θ τ| ≤ M_η0 * M_0 := by
          rw [abs_mul, abs_of_pos hη_pos, abs_of_pos hv_pos]
          exact mul_le_mul hη_le_M hv_le hv_pos.le hM_η0_nn
        calc |-(deriv (fun θ' ↦ v θ' τ) θ) ^ 2 + (v θ τ) ^ 2 - η τ * v θ τ|
            ≤ |-(deriv (fun θ' ↦ v θ' τ) θ) ^ 2 + (v θ τ) ^ 2| + |η τ * v θ τ| := abs_sub _ _
          _ ≤ |-(deriv (fun θ' ↦ v θ' τ) θ) ^ 2| + |(v θ τ) ^ 2| + |η τ * v θ τ| :=
              add_le_add (abs_add_le _ _) le_rfl
          _ ≤ M_0 ^ 2 + M_0 ^ 2 + M_η0 * M_0 := add_le_add (add_le_add h1 h2) h3
    rw [abs_mul]
    have hmul_le := mul_le_mul_of_nonneg_left hint_le (abs_nonneg (α - 1))
    linarith [show |α - 1| * ((period m - 0) * (M_0 ^ 2 + M_0 ^ 2 + M_η0 * M_0)) = M_J by
      dsimp [M_J]; ring]
  have hη_quot : deriv η τ = deriv J_num τ / 𝓛 τ - η τ * (deriv 𝓛 τ / 𝓛 τ) := by
    have hev : η =ᶠ[𝓝 τ] fun s ↦ J_num s / 𝓛 s := by
      filter_upwards [rescaledTime_eventually_Ico flow seq ht_ioo'] with s hs
      exact rescaledNonlocal_eq_div flow seq hs
    have hnum_d := hasDerivAt_rescaledNumerator flow seq ht_ioo'
    have hden_d := hasDerivAt_rescaledLength flow seq ht_ioo'
    have hquot_d : HasDerivAt (fun s ↦ J_num s / 𝓛 s)
        ((deriv J_num τ * 𝓛 τ - J_num τ * deriv 𝓛 τ) / (𝓛 τ) ^ 2) τ := by
      have hd := hnum_d.div hden_d hL_pos.ne'
      rw [← hnum_d.deriv, ← hden_d.deriv] at hd
      exact hd
    have hdiv_eq : η τ = J_num τ / 𝓛 τ := rescaledNonlocal_eq_div flow seq ht_ico
    rw [hev.deriv_eq, hquot_d.deriv, hdiv_eq]
    field_simp [hL_pos.ne']
  refine ⟨by rw [abs_of_pos hη_pos]; exact hη_le_B, ?_⟩
  rw [hη_quot]
  have h1 : |deriv J_num τ / 𝓛 τ| ≤ M_J / (seq.Q_j j * l₀) := by
    rw [abs_div, abs_of_pos hL_pos]
    exact div_le_div₀ hMJ_nn hJ'_le (mul_pos (hQ_pos j) hl₀_pos) hL_ge
  have h2 : |η τ * (deriv 𝓛 τ / 𝓛 τ)| ≤ B_η j * (M_L / (seq.Q_j j * l₀)) := by
    rw [abs_mul, abs_of_pos hη_pos, abs_div, abs_of_pos hL_pos]
    exact mul_le_mul hη_le_B (div_le_div₀ hML_nn hL'_le (mul_pos (hQ_pos j) hl₀_pos) hL_ge)
      (div_nonneg (abs_nonneg _) hL_pos.le) (hB_η_nn j)
  exact (abs_sub _ _).trans (add_le_add h1 h2)

/-- Uniform convergence `sup_{τ ∈ [-R, R]} |η_j(τ)| → 0` and `sup_{τ ∈ [-R, R]} |η_j'(τ)| → 0`. -/
theorem rescaled_nonlocal_tendsto_zero {m : ℕ} {a : Anisotropy m} {α T : ℝ}
    (flow : AnisotropicGageFlow m a α T) (seq : HamiltonRescalingSeq flow)
    (hl₀ : ∃ l₀ > 0, ∀ t ∈ Ico 0 T, l₀ ≤ flow.L t)
    {R : ℝ} (hR : 0 < R) :
    Tendsto (fun j ↦ sSup ((fun τ ↦ |rescaledNonlocal flow seq j τ|) '' Icc (-R) R))
      atTop (𝓝 0) ∧
    Tendsto (fun j ↦ sSup ((fun τ ↦ |deriv (rescaledNonlocal flow seq j) τ|) '' Icc (-R) R))
      atTop (𝓝 0) := by
  obtain ⟨B_η, B_η', _, _, hB_η, hB_η', J, hJ⟩ := rescaled_nonlocal_sequences flow seq hl₀ hR
  have hne : (Icc (-R) R).Nonempty := nonempty_Icc.mpr (by linarith)
  exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB_η
      (Filter.Eventually.of_forall fun _ ↦ Real.sSup_nonneg fun _ ⟨_, _, hy⟩ ↦ hy ▸ abs_nonneg _)
      (eventually_atTop.mpr ⟨J, fun j hj ↦
        csSup_le (hne.image _) fun _ ⟨τ, hτ, hy⟩ ↦ hy ▸ (hJ j hj τ hτ).1⟩),
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB_η'
      (Filter.Eventually.of_forall fun _ ↦ Real.sSup_nonneg fun _ ⟨_, _, hy⟩ ↦ hy ▸ abs_nonneg _)
      (eventually_atTop.mpr ⟨J, fun j hj ↦
        csSup_le (hne.image _) fun _ ⟨τ, hτ, hy⟩ ↦ hy ▸ (hJ j hj τ hτ).2⟩)⟩

/-! ### Differential and integrated Harnack estimates (`Lemma 4.4`) -/

/-- Logarithmic time derivative `z_j(θ, τ) = (v_j)_τ(θ, τ) / v_j(θ, τ)`. -/
@[expose] def rescaledLogDeriv {m : ℕ} {a : Anisotropy m} {α T : ℝ}
    (flow : AnisotropicGageFlow m a α T) (seq : HamiltonRescalingSeq flow)
    (j : ℕ) (θ τ : ℝ) : ℝ :=
  deriv (rescaledSpeed flow seq j θ) τ / rescaledSpeed flow seq j θ τ

theorem rescaledLogDeriv_def {m : ℕ} {a : Anisotropy m} {α T : ℝ}
    (flow : AnisotropicGageFlow m a α T) (seq : HamiltonRescalingSeq flow)
    (j : ℕ) (θ τ : ℝ) :
    rescaledLogDeriv flow seq j θ τ =
      deriv (rescaledSpeed flow seq j θ) τ / rescaledSpeed flow seq j θ τ := rfl

private lemma rescaledLogDeriv_smoothOn {m : ℕ} {a : Anisotropy m} {α T : ℝ}
    (flow : AnisotropicGageFlow m a α T) (seq : HamiltonRescalingSeq flow) (j : ℕ) :
    ContDiffOn ℝ ∞ (uncurry (rescaledLogDeriv flow seq j))
      (univ ×ˢ Ioo (-(seq.q_j j) ^ flow.p * seq.t_j j)
        ((seq.q_j j) ^ flow.p * (T - seq.t_j j))) :=
  (contDiffOn_partial_tau (rescaledSpeed_smoothOn flow seq j)).div
    (rescaledSpeed_smoothOn flow seq j) fun p hp ↦
      (rescaledSpeed_pos flow seq p.1
        (Ioo_subset_Ico_self ((rescaledTime_mem_Ioo_T_iff flow seq j p.2).mpr hp.2))).ne'

private lemma rescaledLogDeriv_slice_smooth {m : ℕ} {a : Anisotropy m} {α T : ℝ}
    (flow : AnisotropicGageFlow m a α T) (seq : HamiltonRescalingSeq flow)
    {j : ℕ} {τ : ℝ} (ht : rescaledTime flow seq j τ ∈ Ioo 0 T) :
    ContDiff ℝ ∞ (fun θ ↦ rescaledLogDeriv flow seq j θ τ) :=
  contDiffOn_univ.mp ((rescaledLogDeriv_smoothOn flow seq j).comp
    (contDiff_id.prodMk contDiff_const).contDiffOn (s := univ) fun θ _ ↦
      Set.mk_mem_prod (mem_univ θ) ((rescaledTime_mem_Ioo_T_iff flow seq j τ).mp ht))

private lemma rescaledLogDeriv_periodic {m : ℕ} {a : Anisotropy m} {α T : ℝ}
    (flow : AnisotropicGageFlow m a α T) (seq : HamiltonRescalingSeq flow)
    {j : ℕ} {τ : ℝ} (ht : rescaledTime flow seq j τ ∈ Ioo 0 T) :
    Periodic (fun θ ↦ rescaledLogDeriv flow seq j θ τ) (period m) := fun θ ↦ by
  have hev : rescaledSpeed flow seq j (θ + period m) =ᶠ[𝓝 τ] rescaledSpeed flow seq j θ := by
    filter_upwards [rescaledTime_eventually_Ico flow seq ht] with s hs
    exact rescaledSpeed_periodic flow seq hs θ
  have hp := rescaledSpeed_periodic flow seq (Ioo_subset_Ico_self ht) θ
  dsimp only at hp; unfold rescaledLogDeriv; dsimp only; rw [hev.deriv_eq, hp]

/-- Evolution equation for `z_j = (v_j)_τ / v_j`: `(z_j)_τ = (α v_j^p / φ) (z_j)_{θθ} + (2α
v_j^{p-1} (v_j)_θ / φ) (z_j)_θ + p z_j^2` `+ (α v_j^{p-1} / φ) (η_j z_j - η_j')`. -/
theorem deriv_rescaledLogDeriv_eq {m : ℕ} {a : Anisotropy m} {α T : ℝ}
    (flow : AnisotropicGageFlow m a α T) (seq : HamiltonRescalingSeq flow)
    {j : ℕ} {θ τ : ℝ} (ht : rescaledTime flow seq j τ ∈ Ioo 0 T) :
    deriv (rescaledLogDeriv flow seq j θ) τ =
      (α * (rescaledSpeed flow seq j θ τ) ^ flow.p / a.φ θ) *
        deriv (deriv (fun θ' ↦ rescaledLogDeriv flow seq j θ' τ)) θ +
      (2 * α * (rescaledSpeed flow seq j θ τ) ^ (flow.p - 1) *
        deriv (fun θ' ↦ rescaledSpeed flow seq j θ' τ) θ / a.φ θ) *
        deriv (fun θ' ↦ rescaledLogDeriv flow seq j θ' τ) θ +
      flow.p * (rescaledLogDeriv flow seq j θ τ) ^ 2 +
      (α * (rescaledSpeed flow seq j θ τ) ^ (flow.p - 1) / a.φ θ) *
        (rescaledNonlocal flow seq j τ * rescaledLogDeriv flow seq j θ τ -
          deriv (rescaledNonlocal flow seq j) τ) := by
  set v := rescaledSpeed flow seq j; set z := rescaledLogDeriv flow seq j
  set η := rescaledNonlocal flow seq j
  let I_T : Set ℝ := Ioo (-(seq.q_j j) ^ flow.p * seq.t_j j)
    ((seq.q_j j) ^ flow.p * (T - seq.t_j j))
  have hτ : τ ∈ I_T := (rescaledTime_mem_Ioo_T_iff flow seq j τ).mp ht
  have hv_sm := rescaledSpeed_smoothOn flow seq j
  have hv1_sm := contDiffOn_partial_theta hv_sm
  have hv2_sm := contDiffOn_partial_theta hv1_sm
  have ht_ico : rescaledTime flow seq j τ ∈ Ico 0 T := Ioo_subset_Ico_self ht
  have hv0_pos := rescaledSpeed_pos flow seq θ ht_ico
  have hvt_eq : ∀ θ', ∀ s ∈ I_T, deriv (v θ') s = v θ' s * z θ' s := fun θ' s hs ↦ by
    have hvp := (rescaledSpeed_pos flow seq θ' (Ioo_subset_Ico_self
      ((rescaledTime_mem_Ioo_T_iff flow seq j s).mpr hs))).ne'
    dsimp only [v, z]; unfold rescaledLogDeriv; field_simp [hvp]
  have hz_formula : ∀ θ', ∀ s ∈ I_T, z θ' s = (α / a.φ θ') * (v θ' s) ^ (flow.p - 1) *
      (deriv (deriv (fun θ'' ↦ v θ'' s)) θ' + v θ' s - η s) := fun θ' s hs ↦ by
    have hs_ioo := (rescaledTime_mem_Ioo_T_iff flow seq j s).mpr hs
    have hvp := rescaledSpeed_pos flow seq θ' (Ioo_subset_Ico_self hs_ioo)
    have hpow : (v θ' s) ^ flow.p = (v θ' s) ^ (flow.p - 1) * v θ' s := by
      conv_lhs => rw [show flow.p = (flow.p - 1) + 1 by ring, Real.rpow_add hvp, Real.rpow_one]
    dsimp only [v, z, η]; unfold rescaledLogDeriv
    rw [deriv_rescaledSpeed_eq flow seq hs_ioo, hpow]; field_simp [(a.φ_pos θ').ne', hvp.ne']; ring
  have hv2_tau : deriv (fun s ↦ deriv (deriv (fun θ'' ↦ v θ'' s)) θ) τ =
      deriv (deriv (fun θ'' ↦ v θ'' τ)) θ * z θ τ +
      2 * deriv (fun θ'' ↦ v θ'' τ) θ * deriv (fun θ'' ↦ z θ'' τ) θ +
      v θ τ * deriv (deriv (fun θ'' ↦ z θ'' τ)) θ := by
    rw [deriv_time_deriv_theta_of_smooth hv1_sm hτ,
      show (fun θ' ↦ deriv (fun s ↦ deriv (fun θ'' ↦ v θ'' s) θ') τ) =
        fun θ' ↦ deriv (fun θ'' ↦ deriv (v θ'') τ) θ' from
          funext fun θ' ↦ deriv_time_deriv_theta_of_smooth hv_sm hτ,
      show (fun θ'' ↦ deriv (v θ'') τ) = fun θ'' ↦ v θ'' τ * z θ'' τ from
        funext fun θ'' ↦ hvt_eq θ'' τ hτ]
    have hv_s : ContDiff ℝ ∞ (fun θ'' ↦ v θ'' τ) := rescaledSpeed_slice_smooth flow seq ht_ico
    have hv1_s : ContDiff ℝ ∞ (deriv (fun θ'' ↦ v θ'' τ)) := by simpa using hv_s.iterate_deriv 1
    have hz_s : ContDiff ℝ ∞ (fun θ'' ↦ z θ'' τ) := rescaledLogDeriv_slice_smooth flow seq ht
    have hz1_s : ContDiff ℝ ∞ (deriv (fun θ'' ↦ z θ'' τ)) := by simpa using hz_s.iterate_deriv 1
    rw [show deriv (fun θ'' ↦ v θ'' τ * z θ'' τ) = fun θ' ↦
        deriv (fun θ'' ↦ v θ'' τ) θ' * z θ' τ + v θ' τ * deriv (fun θ'' ↦ z θ'' τ) θ' from
      funext fun θ' ↦ (((hv_s.differentiable (by simp) θ').hasDerivAt).mul
        ((hz_s.differentiable (by simp) θ').hasDerivAt)).deriv]
    convert ((((hv1_s.differentiable (by simp) θ).hasDerivAt).mul
        ((hz_s.differentiable (by simp) θ).hasDerivAt)).add
      (((hv_s.differentiable (by simp) θ).hasDerivAt).mul
        ((hz1_s.differentiable (by simp) θ).hasDerivAt))).deriv using 1; ring
  have hη_diff : HasDerivAt η (deriv η τ) τ := by
    have hev : η =ᶠ[𝓝 τ] fun s ↦ rescaledNumerator flow seq j s / rescaledLength flow seq j s := by
      filter_upwards [rescaledTime_eventually_Ico flow seq ht] with s hs
      exact rescaledNonlocal_eq_div flow seq hs
    have hL_pos : 0 < rescaledLength flow seq j τ :=
      mul_pos (by rw [seq.Q_def j]; exact Real.rpow_pos_of_pos (seq.q_pos j) _) (flow.L_pos ht_ico)
    exact ((hev.differentiableAt_iff).mpr ((hasDerivAt_rescaledNumerator flow seq ht).div
      (hasDerivAt_rescaledLength flow seq ht) hL_pos.ne').differentiableAt).hasDerivAt
  have hv_time_d : HasDerivAt (v θ) (v θ τ * z θ τ) τ := by
    have hd := hasDerivAt_tau_of_smoothOn hv_sm θ hτ; rwa [hvt_eq θ τ hτ] at hd
  have hrp_d : HasDerivAt (fun s ↦ (v θ s) ^ (flow.p - 1))
      ((flow.p - 1) * (v θ τ) ^ (flow.p - 1) * z θ τ) τ := by
    refine ((Real.hasDerivAt_rpow_const (p := flow.p - 1) (Or.inl hv0_pos.ne')).comp τ
      hv_time_d).congr_deriv ?_
    have hpow : (v θ τ) ^ (flow.p - 1 - 1) * v θ τ = (v θ τ) ^ (flow.p - 1) := by
      conv_lhs => rhs; rw [← Real.rpow_one (v θ τ)]
      rw [← Real.rpow_add hv0_pos]; congr 1; ring
    calc (flow.p - 1) * (v θ τ) ^ (flow.p - 1 - 1) * (v θ τ * z θ τ)
        = (flow.p - 1) * ((v θ τ) ^ (flow.p - 1 - 1) * v θ τ) * z θ τ := by ring
      _ = (flow.p - 1) * (v θ τ) ^ (flow.p - 1) * z θ τ := by rw [hpow]
  have hev_z : z θ =ᶠ[𝓝 τ] fun s ↦ (α / a.φ θ) * (v θ s) ^ (flow.p - 1) *
      (deriv (deriv (fun θ'' ↦ v θ'' s)) θ + v θ s - η s) := by
    filter_upwards [Ioo_mem_nhds hτ.1 hτ.2] with s hs; exact hz_formula θ s hs
  have htot_d : HasDerivAt (fun s ↦ (α / a.φ θ) * (v θ s) ^ (flow.p - 1) *
      (deriv (deriv (fun θ'' ↦ v θ'' s)) θ + v θ s - η s))
      (α / a.φ θ * ((flow.p - 1) * (v θ τ) ^ (flow.p - 1) * z θ τ) *
        (deriv (deriv (fun θ'' ↦ v θ'' τ)) θ + v θ τ - η τ) +
        α / a.φ θ * (v θ τ) ^ (flow.p - 1) *
          (deriv (fun s ↦ deriv (deriv (fun θ'' ↦ v θ'' s)) θ) τ + v θ τ * z θ τ -
            deriv η τ)) τ :=
    (hrp_d.const_mul (α / a.φ θ)).mul
      (((hasDerivAt_tau_of_smoothOn hv2_sm θ hτ).add hv_time_d).sub hη_diff)
  rw [hev_z.deriv_eq, htot_d.deriv, hv2_tau]
  have hz_id := (hz_formula θ τ hτ).symm
  have hpow_p : (v θ τ) ^ (flow.p - 1) * v θ τ = (v θ τ) ^ flow.p := by
    conv_rhs => rw [show flow.p = (flow.p - 1) + 1 by ring, Real.rpow_add hv0_pos, Real.rpow_one]
  set v₀ : ℝ := v θ τ; set v₁ : ℝ := deriv (fun θ' ↦ v θ' τ) θ
  set v₂ : ℝ := deriv (deriv (fun θ' ↦ v θ' τ)) θ
  set z₀ : ℝ := z θ τ; set z₁ : ℝ := deriv (fun θ' ↦ z θ' τ) θ
  set z₂ : ℝ := deriv (deriv (fun θ' ↦ z θ' τ)) θ
  set η₀ : ℝ := η τ; set η₁ : ℝ := deriv η τ
  calc α / a.φ θ * ((flow.p - 1) * v₀ ^ (flow.p - 1) * z₀) * (v₂ + v₀ - η₀) +
        α / a.φ θ * v₀ ^ (flow.p - 1) * (v₂ * z₀ + 2 * v₁ * z₁ + v₀ * z₂ + v₀ * z₀ - η₁)
      = (flow.p - 1) * ((α / a.φ θ) * v₀ ^ (flow.p - 1) * (v₂ + v₀ - η₀)) * z₀ +
          ((α / a.φ θ) * v₀ ^ (flow.p - 1) * (v₂ + v₀ - η₀)) * z₀ +
          (α * (v₀ ^ (flow.p - 1) * v₀) / a.φ θ) * z₂ +
          (2 * α * v₀ ^ (flow.p - 1) * v₁ / a.φ θ) * z₁ +
          (α * v₀ ^ (flow.p - 1) / a.φ θ) * (η₀ * z₀ - η₁) := by ring
    _ = (α * v₀ ^ flow.p / a.φ θ) * z₂ + (2 * α * v₀ ^ (flow.p - 1) * v₁ / a.φ θ) * z₁ +
          flow.p * z₀ ^ 2 + (α * v₀ ^ (flow.p - 1) / a.φ θ) * (η₀ * z₀ - η₁) := by
        rw [hz_id, hpow_p]; ring

/-- Differential Harnack estimate: for every `R > 0`, there exist `ε_j: ℕ → ℝ` with `ε_j ≥ 0`, `ε_j
→ 0`, and `J: ℕ` such that for all `j ≥ J`, `θ: ℝ`, and `τ ∈ (-R, R]`, `z_j(θ, τ) ≥ -1 / (τ + R) -
√(ε_j)`. -/
theorem rescaled_harnack {m : ℕ} {a : Anisotropy m} {α T : ℝ}
    (flow : AnisotropicGageFlow m a α T) (seq : HamiltonRescalingSeq flow)
    (hl₀ : ∃ l₀ > 0, ∀ t ∈ Ico 0 T, l₀ ≤ flow.L t)
    {R : ℝ} (hR : 0 < R) :
    ∃ ε_j : ℕ → ℝ, (∀ j, 0 ≤ ε_j j) ∧ Tendsto ε_j atTop (𝓝 0) ∧
      ∃ J : ℕ, ∀ j ≥ J, ∀ θ : ℝ, ∀ τ ∈ Ioc (-R) R,
        -1 / (τ + R) - Real.sqrt (ε_j j) ≤ rescaledLogDeriv flow seq j θ τ := by
  obtain ⟨φ_min, _, hφ_pos, hφ_bounds⟩ := a.exists_φ_bounds flow.hm
  obtain ⟨M_0, hM_0_pos, J₀, hJ₀⟩ := rescaled_gradient_bound flow seq hR
  obtain ⟨B_η, B_η', _, hB_η'_nn, hB_η_lim, hB_η'_lim, J₁, hJ₁⟩ :=
    rescaled_nonlocal_sequences flow seq hl₀ hR
  obtain ⟨J₂, hJ₂⟩ := eventually_rescaledTime_mem_Ioo flow seq hR
  have hα := flow.hα_pos; have hp_ge2 := flow.two_le_p
  have hp_pos : 0 < flow.p := by linarith
  have hp1_pos : 0 < flow.p - 1 := by linarith
  set K_0 : ℝ := α * M_0 ^ (flow.p - 1) / φ_min
  have hK0_pos : 0 < K_0 := by positivity
  let ε_j : ℕ → ℝ := fun j ↦ (K_0 * B_η j) ^ 2 / (2 * flow.p) + K_0 * B_η' j
  have hε_nn : ∀ j, 0 ≤ ε_j j := fun j ↦
    add_nonneg (by positivity) (mul_nonneg hK0_pos.le (hB_η'_nn j))
  have hε_lim : Tendsto ε_j atTop (𝓝 0) := by
    have h1 : Tendsto (fun j ↦ (K_0 * B_η j) ^ 2 / (2 * flow.p)) atTop (𝓝 0) := by
      simpa using ((hB_η_lim.const_mul K_0).pow 2).div_const (2 * flow.p)
    simpa [ε_j] using h1.add (hB_η'_lim.const_mul K_0)
  refine ⟨ε_j, hε_nn, hε_lim, max J₀ (max J₁ J₂), fun j hj θ₁ τ₁ hτ₁ ↦ ?_⟩
  set v := rescaledSpeed flow seq j; set z := rescaledLogDeriv flow seq j
  set η_nl := rescaledNonlocal flow seq j
  have hj₀ := le_of_max_le_left hj
  have hj₁ := le_of_max_le_left (le_of_max_le_right hj)
  have hj₂ := le_of_max_le_right (le_of_max_le_right hj)
  by_contra hlt; push Not at hlt
  set c_j : ℝ := Real.sqrt (ε_j j)
  have hc_nn : 0 ≤ c_j := Real.sqrt_nonneg _; have hc_sq : c_j ^ 2 = ε_j j := Real.sq_sqrt (hε_nn j)
  let y : ℝ → ℝ := fun τ ↦ -1 / (τ + R) - c_j
  have ht_ioo : ∀ τ ∈ Icc (-R) R, rescaledTime flow seq j τ ∈ Ioo 0 T := fun τ hτ ↦
    ⟨(hJ₂ j hj₂ τ hτ).1, lt_trans (hJ₂ j hj₂ τ hτ).2 (seq.T_j_lt_T j)⟩
  have hz_cont : ContinuousOn (uncurry z) (Icc 0 (period m) ×ˢ Icc (-R) R) :=
    (rescaledLogDeriv_smoothOn flow seq j).continuousOn.mono fun p hp ↦
      ⟨mem_univ p.1, (rescaledTime_mem_Ioo_T_iff flow seq j p.2).mp (ht_ioo p.2 hp.2)⟩
  have hz_per : ∀ τ ∈ Icc (-R) R, Periodic (fun θ ↦ z θ τ) (period m) :=
    fun τ hτ ↦ rescaledLogDeriv_periodic flow seq (ht_ioo τ hτ)
  obtain ⟨θ_b, τ_b, _, _, hz_min_all⟩ :=
    exists_spacetime_min (period_pos flow.hm) (by linarith : -R ≤ R) hz_cont hz_per
  set M_min : ℝ := min 0 (z θ_b τ_b)
  have hden_pos : 0 < |M_min| + c_j + 1 := by positivity
  set δ : ℝ := min ((τ₁ + R) / 2) (1 / (|M_min| + c_j + 1))
  have hδ_pos : 0 < δ := lt_min (half_pos (by linarith [hτ₁.1])) (one_div_pos.mpr hden_pos)
  set τ_start : ℝ := -R + δ
  have hτ_start_lt : τ_start < τ₁ := by
    have : δ ≤ (τ₁ + R) / 2 := min_le_left _ _; dsimp [τ_start]; linarith
  have hτ_start_mem : τ_start ∈ Icc (-R) R := ⟨by dsimp [τ_start]; linarith, by linarith [hτ₁.2]⟩
  have hy_start_lt : ∀ θ, y τ_start < z θ τ_start := fun θ ↦ by
    have hinv : |M_min| + c_j + 1 ≤ 1 / δ := by
      rw [le_div_iff₀ hδ_pos]
      have hmul := mul_le_mul_of_nonneg_left
        (min_le_right ((τ₁ + R) / 2) (1 / (|M_min| + c_j + 1))) hden_pos.le
      rwa [mul_one_div_cancel hden_pos.ne'] at hmul
    have hy_val : y τ_start = -(1 / δ) - c_j := by
      dsimp [y]; rw [show τ_start + R = δ by dsimp [τ_start]; ring]; ring
    have hz_ge : M_min ≤ z θ τ_start := (min_le_right 0 _).trans (hz_min_all θ τ_start hτ_start_mem)
    linarith [neg_abs_le M_min]
  set η_sl : ℝ := (y τ₁ - z θ₁ τ₁) / (2 * (τ₁ - τ_start))
  have hη_pos : 0 < η_sl := div_pos (sub_pos.mpr hlt) (by linarith)
  let D : ℝ → ℝ → ℝ := fun θ τ ↦ z θ τ - y τ + η_sl * (τ - τ_start)
  have hy_deriv : ∀ τ, -R < τ → HasDerivAt y (1 / (τ + R) ^ 2) τ := fun τ hτ ↦ by
    have hd1 : HasDerivAt (fun s : ℝ ↦ s + R) 1 τ := by simpa using (hasDerivAt_id τ).add_const R
    have hy_eq : y = fun s : ℝ ↦ -(s + R)⁻¹ - c_j := funext fun s ↦ by
      dsimp only [y]; rw [neg_div, one_div]
    rw [hy_eq]
    exact (((hd1.inv (by linarith : τ + R ≠ 0)).neg).sub_const c_j).congr_deriv (by ring)
  have hy_cont : ContinuousOn y (Icc τ_start R) := fun τ hτ ↦
    (hy_deriv τ (by dsimp [τ_start] at hτ; linarith [hτ.1])).continuousAt.continuousWithinAt
  have hD_cont : ContinuousOn (uncurry D) (Icc 0 (period m) ×ˢ Icc τ_start R) :=
    ((hz_cont.mono (prod_mono Subset.rfl (Icc_subset_Icc hτ_start_mem.1 le_rfl))).sub
      (hy_cont.comp continuous_snd.continuousOn fun _ hp ↦ hp.2)).add
      (continuous_const.mul (continuous_snd.sub continuous_const)).continuousOn
  have hD_per : ∀ τ ∈ Icc τ_start R, Periodic (fun θ ↦ D θ τ) (period m) := fun τ hτ θ ↦ by
    have hp := hz_per τ (Icc_subset_Icc hτ_start_mem.1 le_rfl hτ) θ
    dsimp only [D] at hp ⊢; rw [hp]
  obtain ⟨θ₀, τ₀, _, hτ₀, hmin_all⟩ :=
    exists_spacetime_min (period_pos flow.hm) hτ_start_mem.2 hD_cont hD_per
  have hD_neg : D θ₀ τ₀ < 0 := by
    have hD1 : D θ₁ τ₁ = -(y τ₁ - z θ₁ τ₁) / 2 := by
      dsimp [D, η_sl]; field_simp [(sub_pos.mpr hτ_start_lt).ne']; ring
    linarith [hmin_all θ₁ τ₁ ⟨hτ_start_lt.le, hτ₁.2⟩, sub_pos.mpr hlt]
  have hτ₀_gt : τ_start < τ₀ := by
    by_contra hle; push Not at hle
    have heq : τ₀ = τ_start := le_antisymm hle hτ₀.1
    rw [heq] at hD_neg; dsimp [D] at hD_neg; rw [sub_self, mul_zero, add_zero] at hD_neg
    linarith [hy_start_lt θ₀]
  have hτ₀_mem_R : τ₀ ∈ Icc (-R) R := ⟨by dsimp [τ_start] at hτ₀_gt; linarith, hτ₀.2⟩
  have hτ₀R_pos : 0 < τ₀ + R := by linarith [hτ₀_mem_R.1]
  have hz_min_θ : IsMinOn (fun θ ↦ z θ τ₀) univ θ₀ := fun θ _ ↦ by
    have h := hmin_all θ τ₀ hτ₀
    change z θ₀ τ₀ - y τ₀ + η_sl * (τ₀ - τ_start) ≤ z θ τ₀ - y τ₀ + η_sl * (τ₀ - τ_start) at h
    change z θ₀ τ₀ ≤ z θ τ₀; linarith
  have hz1_zero : deriv (fun θ ↦ z θ τ₀) θ₀ = 0 := deriv_eq_zero_of_isMinOn_univ hz_min_θ
  have hz2_nn : 0 ≤ deriv (deriv (fun θ ↦ z θ τ₀)) θ₀ :=
    second_deriv_nonneg_of_isMinOn_univ
      (rescaledLogDeriv_slice_smooth flow seq (ht_ioo τ₀ hτ₀_mem_R)) hz_min_θ
  have hzd := hasDerivAt_tau_of_smoothOn (rescaledLogDeriv_smoothOn flow seq j) θ₀
    ((rescaledTime_mem_Ioo_T_iff flow seq j τ₀).mp (ht_ioo τ₀ hτ₀_mem_R))
  have hDt_np := deriv_nonpos_of_isMinOn_Ioc hτ₀_gt hτ₀.2 (fun s hs ↦ hmin_all θ₀ s hs)
    ((hzd.sub (hy_deriv τ₀ (by linarith [hτ₀_mem_R.1]))).add
      (by simpa using ((hasDerivAt_id τ₀).sub_const τ_start).const_mul η_sl))
  have hz₀_lt_y : z θ₀ τ₀ < y τ₀ := by
    have hD0 : D θ₀ τ₀ = z θ₀ τ₀ - y τ₀ + η_sl * (τ₀ - τ_start) := rfl
    have : 0 ≤ η_sl * (τ₀ - τ_start) := mul_nonneg hη_pos.le (sub_nonneg.mpr hτ₀.1); linarith
  have hy_neg : y τ₀ < 0 := by
    have h1 : y τ₀ = -(1 / (τ₀ + R)) - c_j := by dsimp [y]; rw [neg_div]
    have h2 : 0 < 1 / (τ₀ + R) := one_div_pos.mpr hτ₀R_pos
    linarith [hc_nn]
  have hy_sq_lt : (y τ₀) ^ 2 < (z θ₀ τ₀) ^ 2 := by nlinarith
  have hy_ode : 1 / (τ₀ + R) ^ 2 ≤ (y τ₀) ^ 2 - ε_j j := by
    have hsq : (y τ₀) ^ 2 - ε_j j = 1 / (τ₀ + R) ^ 2 + 2 * c_j / (τ₀ + R) := by
      dsimp [y]; rw [← hc_sq]; field_simp [hτ₀R_pos.ne']; ring
    have : 0 ≤ 2 * c_j / (τ₀ + R) := div_nonneg (by positivity) hτ₀R_pos.le; linarith
  have hv₀_pos := rescaledSpeed_pos flow seq θ₀ (Ioo_subset_Ico_self (ht_ioo τ₀ hτ₀_mem_R))
  have hcoeff1_nn : 0 ≤ α * (v θ₀ τ₀) ^ flow.p / a.φ θ₀ :=
    div_nonneg (mul_nonneg hα.le (Real.rpow_nonneg hv₀_pos.le _)) (a.φ_pos θ₀).le
  have hcoeff2_nn : 0 ≤ α * (v θ₀ τ₀) ^ (flow.p - 1) / a.φ θ₀ :=
    div_nonneg (mul_nonneg hα.le (Real.rpow_nonneg hv₀_pos.le _)) (a.φ_pos θ₀).le
  have hcoeff2_le : α * (v θ₀ τ₀) ^ (flow.p - 1) / a.φ θ₀ ≤ K_0 :=
    div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hv₀_pos.le (hJ₀ j hj₀ θ₀ τ₀ hτ₀_mem_R).1 hp1_pos.le) hα.le)
      hφ_pos (hφ_bounds θ₀).1
  obtain ⟨hη_le, hη'_le⟩ := hJ₁ j hj₁ τ₀ hτ₀_mem_R
  set z₀ : ℝ := z θ₀ τ₀
  have hpde_ge : z₀ ^ 2 - ε_j j ≤ deriv (z θ₀) τ₀ := by
    rw [deriv_rescaledLogDeriv_eq flow seq (ht_ioo τ₀ hτ₀_mem_R), hz1_zero, mul_zero, add_zero]
    have hdiff_nn : 0 ≤ (α * (v θ₀ τ₀) ^ flow.p / a.φ θ₀) *
        deriv (deriv (fun θ' ↦ z θ' τ₀)) θ₀ := mul_nonneg hcoeff1_nn hz2_nn
    have hforce_ge : -(K_0 * B_η j * |z₀| + K_0 * B_η' j) ≤
        (α * (v θ₀ τ₀) ^ (flow.p - 1) / a.φ θ₀) * (η_nl τ₀ * z₀ - deriv η_nl τ₀) := by
      have habs_brack : |η_nl τ₀ * z₀ - deriv η_nl τ₀| ≤ B_η j * |z₀| + B_η' j :=
        (abs_sub _ _).trans (add_le_add
          (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hη_le (abs_nonneg _)) hη'_le)
      have habs_tot : |(α * (v θ₀ τ₀) ^ (flow.p - 1) / a.φ θ₀) *
          (η_nl τ₀ * z₀ - deriv η_nl τ₀)| ≤ K_0 * B_η j * |z₀| + K_0 * B_η' j := by
        rw [abs_mul, abs_of_nonneg hcoeff2_nn]
        calc (α * (v θ₀ τ₀) ^ (flow.p - 1) / a.φ θ₀) * |η_nl τ₀ * z₀ - deriv η_nl τ₀|
            ≤ K_0 * (B_η j * |z₀| + B_η' j) :=
              mul_le_mul hcoeff2_le habs_brack (abs_nonneg _) hK0_pos.le
          _ = K_0 * B_η j * |z₀| + K_0 * B_η' j := by ring
      linarith [neg_abs_le ((α * (v θ₀ τ₀) ^ (flow.p - 1) / a.φ θ₀) *
        (η_nl τ₀ * z₀ - deriv η_nl τ₀))]
    have hyoung : K_0 * B_η j * |z₀| ≤
        (flow.p / 2) * z₀ ^ 2 + (K_0 * B_η j) ^ 2 / (2 * flow.p) := by
      have hmul : (K_0 * B_η j * |z₀|) * (2 * flow.p) ≤
          ((flow.p / 2) * z₀ ^ 2 + (K_0 * B_η j) ^ 2 / (2 * flow.p)) * (2 * flow.p) := by
        rw [add_mul, div_mul_cancel₀ _ (by positivity : 2 * flow.p ≠ 0),
          show (flow.p / 2) * z₀ ^ 2 * (2 * flow.p) = (flow.p * |z₀|) ^ 2 by
            rw [← sq_abs z₀]; ring,
          show (K_0 * B_η j * |z₀|) * (2 * flow.p) = 2 * (flow.p * |z₀|) * (K_0 * B_η j) by ring]
        nlinarith [sq_nonneg (flow.p * |z₀| - K_0 * B_η j)]
      exact (mul_le_mul_iff_left₀ (by positivity : 0 < 2 * flow.p)).mp hmul
    have hp_half : z₀ ^ 2 ≤ (flow.p / 2) * z₀ ^ 2 := by nlinarith [sq_nonneg z₀]
    have hε_def : ε_j j = (K_0 * B_η j) ^ 2 / (2 * flow.p) + K_0 * B_η' j := rfl
    linarith
  linarith

/-- Integrated Harnack estimate: for every `R > 0`, there exist `ε_j: ℕ → ℝ` with `ε_j ≥ 0`, `ε_j →
0`, and `J: ℕ` such that for all `j ≥ J`, `θ: ℝ`, and `-R < τ₁ < τ₂ ≤ R`, `((R + τ₁) / (R + τ₂))
exp(-√(ε_j)(τ₂ - τ₁)) v_j(θ, τ₁) ≤ v_j(θ, τ₂)`. -/
theorem rescaled_integrated_harnack {m : ℕ} {a : Anisotropy m} {α T : ℝ}
    (flow : AnisotropicGageFlow m a α T) (seq : HamiltonRescalingSeq flow)
    (hl₀ : ∃ l₀ > 0, ∀ t ∈ Ico 0 T, l₀ ≤ flow.L t)
    {R : ℝ} (hR : 0 < R) :
    ∃ ε_j : ℕ → ℝ, (∀ j, 0 ≤ ε_j j) ∧ Tendsto ε_j atTop (𝓝 0) ∧
      ∃ J : ℕ, ∀ j ≥ J, ∀ θ : ℝ, ∀ τ₁ τ₂ : ℝ,
        -R < τ₁ → τ₁ < τ₂ → τ₂ ≤ R →
          ((R + τ₁) / (R + τ₂)) * Real.exp (-Real.sqrt (ε_j j) * (τ₂ - τ₁)) *
            rescaledSpeed flow seq j θ τ₁ ≤ rescaledSpeed flow seq j θ τ₂ := by
  obtain ⟨ε_j, hε_nn, hε_lim, J₀, hJ₀⟩ := rescaled_harnack flow seq hl₀ hR
  obtain ⟨J₁, hJ₁⟩ := eventually_rescaledTime_mem_Ioo flow seq hR
  refine ⟨ε_j, hε_nn, hε_lim, max J₀ J₁, fun j hj θ τ₁ τ₂ hτ₁_gt hτ₁₂ hτ₂_le ↦ ?_⟩
  set v := rescaledSpeed flow seq j; set z := rescaledLogDeriv flow seq j
  have hj₀ := le_of_max_le_left hj; have hj₁ := le_of_max_le_right hj
  set c_j : ℝ := Real.sqrt (ε_j j)
  let g : ℝ → ℝ := fun τ ↦ Real.log (v θ τ) + Real.log (τ + R) + c_j * τ
  let g' : ℝ → ℝ := fun τ ↦ z θ τ + 1 / (τ + R) + c_j
  have hg_deriv : ∀ τ ∈ Icc τ₁ τ₂, HasDerivAt g (g' τ) τ ∧ 0 ≤ g' τ := fun τ hτ ↦ by
    have hτ_R : τ ∈ Icc (-R) R := ⟨by linarith [hτ.1], le_trans hτ.2 hτ₂_le⟩
    have ht_ioo : rescaledTime flow seq j τ ∈ Ioo 0 T :=
      ⟨(hJ₁ j hj₁ τ hτ_R).1, lt_trans (hJ₁ j hj₁ τ hτ_R).2 (seq.T_j_lt_T j)⟩
    have hv_pos := rescaledSpeed_pos flow seq θ (Ioo_subset_Ico_self ht_ioo)
    have hvd := hasDerivAt_tau_of_smoothOn (rescaledSpeed_smoothOn flow seq j) θ
      ((rescaledTime_mem_Ioo_T_iff flow seq j τ).mp ht_ioo)
    have hlog1 : HasDerivAt (fun s ↦ Real.log (v θ s)) (z θ τ) τ := by
      refine ((Real.hasDerivAt_log hv_pos.ne').comp τ hvd).congr_deriv ?_
      dsimp only [v, z]; unfold rescaledLogDeriv; ring
    have hlog2 : HasDerivAt (fun s ↦ Real.log (s + R)) (1 / (τ + R)) τ := by
      have hadd : HasDerivAt (fun s : ℝ ↦ s + R) 1 τ := by simpa using (hasDerivAt_id τ).add_const R
      refine ((Real.hasDerivAt_log (by linarith [hτ.1] : τ + R ≠ 0)).comp τ hadd).congr_deriv ?_
      rw [one_div, mul_one]
    have hharn := hJ₀ j hj₀ θ τ ⟨by linarith [hτ.1], le_trans hτ.2 hτ₂_le⟩
    refine ⟨(hlog1.add hlog2).add (by simpa using (hasDerivAt_id τ).const_mul c_j), ?_⟩
    dsimp only [z, g']; unfold rescaledLogDeriv at hharn ⊢
    change -1 / (τ + R) - c_j ≤ _ at hharn; rw [neg_div] at hharn; linarith
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' hτ₁₂
    (fun τ hτ ↦ (hg_deriv τ hτ).1.continuousAt.continuousWithinAt)
    fun τ hτ ↦ (hg_deriv τ (Ioo_subset_Icc_self hτ)).1
  have hg_le : g τ₁ ≤ g τ₂ := by
    have hdiv_nn : 0 ≤ (g τ₂ - g τ₁) / (τ₂ - τ₁) := hslope ▸ (hg_deriv c (Ioo_subset_Icc_self hc)).2
    linarith [(div_nonneg_iff.mp hdiv_nn).resolve_right (fun h ↦ by linarith [h.2]) |>.1]
  have hv1_pos : 0 < v θ τ₁ := rescaledSpeed_pos flow seq θ
    ⟨(hJ₁ j hj₁ τ₁ ⟨by linarith, le_trans hτ₁₂.le hτ₂_le⟩).1.le,
     lt_trans (hJ₁ j hj₁ τ₁ ⟨by linarith, le_trans hτ₁₂.le hτ₂_le⟩).2 (seq.T_j_lt_T j)⟩
  have hv2_pos : 0 < v θ τ₂ := rescaledSpeed_pos flow seq θ
    ⟨(hJ₁ j hj₁ τ₂ ⟨by linarith, hτ₂_le⟩).1.le,
     lt_trans (hJ₁ j hj₁ τ₂ ⟨by linarith, hτ₂_le⟩).2 (seq.T_j_lt_T j)⟩
  have hR1_pos : 0 < R + τ₁ := by linarith
  have hR2_pos : 0 < R + τ₂ := by linarith
  have hexp_le := Real.exp_le_exp.mpr hg_le
  have hexp1 : Real.exp (g τ₁) = v θ τ₁ * (R + τ₁) * Real.exp (c_j * τ₁) := by
    dsimp [g]; rw [Real.exp_add, Real.exp_add, Real.exp_log hv1_pos,
      show τ₁ + R = R + τ₁ by ring, Real.exp_log hR1_pos]
  have hexp2 : Real.exp (g τ₂) = v θ τ₂ * (R + τ₂) * Real.exp (c_j * τ₂) := by
    dsimp [g]; rw [Real.exp_add, Real.exp_add, Real.exp_log hv2_pos,
      show τ₂ + R = R + τ₂ by ring, Real.exp_log hR2_pos]
  rw [hexp1, hexp2] at hexp_le
  have hmul := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hexp_le (Real.exp_pos (-(c_j * τ₂))).le) (inv_nonneg.mpr hR2_pos.le)
  have hlhs_simp :
      v θ τ₁ * (R + τ₁) * Real.exp (c_j * τ₁) * Real.exp (-(c_j * τ₂)) * (R + τ₂)⁻¹ =
      ((R + τ₁) / (R + τ₂)) * Real.exp (-c_j * (τ₂ - τ₁)) * v θ τ₁ := by
    rw [mul_assoc _ (Real.exp (c_j * τ₁)), ← Real.exp_add,
      show c_j * τ₁ + -(c_j * τ₂) = -c_j * (τ₂ - τ₁) by ring]
    field_simp [hR2_pos.ne']
  have hrhs_simp :
      v θ τ₂ * (R + τ₂) * Real.exp (c_j * τ₂) * Real.exp (-(c_j * τ₂)) * (R + τ₂)⁻¹ = v θ τ₂ := by
    rw [mul_assoc _ (Real.exp (c_j * τ₂)), ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    field_simp [hR2_pos.ne']
  rw [hlhs_simp, hrhs_simp] at hmul
  dsimp [c_j] at hmul; exact hmul

end Papers.arxiv_2610_35064

end
