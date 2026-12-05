/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauro Bonafini, Van Phu Cuong Le, Riccardo
   Molinarolo, "On fractional semilinear wave equations in non-cylindrical domains",
   arXiv:2601.18355, https://arxiv.org/abs/2601.18355, DOI:
   https://doi.org/10.1016/j.jmaa.2026.130729. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_18355.Defs

import PaperLib.Analysis.ODE.Caratheodory
import PaperLib.Analysis.ODE.LebesgueGronwall

/-!
# Pointwise Wave Grönwall Inequalities and Dual-Space Lipschitz Criteria

Pointwise wave Grönwall estimates on `[a, b]` (without continuity of `t ↦ ‖v t‖`) and
distributional `L¹(a, b; X)` derivative bounds implying Lipschitz regularity in `StrongDual ℝ X`
for `arXiv:2601.18355v3`, proved under standard Lean axioms.

## Main declarations

* `waveGronwallC0`, `waveGronwallBound`, `waveGronwallC0_nonneg`, `waveGronwallBound_nonneg`,
  `integrableOn_norm_sq_of_memLp_top`, `wave_gronwall_bound`, `wave_gronwall_bound_of_memLp_top`.
* `exists_seq_tendsto_of_ae_Ioo`, `exists_lipschitzOnWith_of_deriv_test_bound`,
  `lipschitzOnWith_of_continuousOn_of_deriv_test_bound`.

## Source correspondence

`Revision_BoLeMo.tex` (`arXiv:2601.18355v3`):

* `\label{eq:step0gronwall}`, `\label{ineq: gron argument}`, `\label{ineq: gron argument II}`:
  `waveGronwallC0`, `waveGronwallBound`, `integrableOn_norm_sq_of_memLp_top`,
  `wave_gronwall_bound`, `wave_gronwall_bound_of_memLp_top`.
* `\label{eq: ddot u^n equibound}`, `\label{ineq estimate for ddot u M eps D1D2D3}`,
  `\label{ineq estimate for ddot u M eps D4}`: `exists_lipschitzOnWith_of_deriv_test_bound`,
  `lipschitzOnWith_of_continuousOn_of_deriv_test_bound`.
-/

public section
noncomputable section
namespace Papers.arxiv_2601_18355

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### Section 1: Pointwise Wave Grönwall Inequality on `[a, b]` -/

/-- Base constant `C₀ = E₀ + (1/2) ∫_{Ioo a b} ‖f(τ)‖² dτ` in the wave Grönwall estimate. -/
def waveGronwallC0 {F : Type*} [NormedAddCommGroup F] (a b E₀ : ℝ) (f : ℝ → F) : ℝ :=
  E₀ + (1 / 2 : ℝ) * ∫ τ in Ioo a b, ‖f τ‖ ^ 2
theorem waveGronwallC0_def {F : Type*} [NormedAddCommGroup F] (a b E₀ : ℝ) (f : ℝ → F) :
    waveGronwallC0 a b E₀ f = E₀ + (1 / 2 : ℝ) * ∫ τ in Ioo a b, ‖f τ‖ ^ 2 := by rfl

/-- Uniform wave Grönwall bound `2 C₀ (1 + (b - a) exp(b - a))` for `‖v(t)‖² + [u(t)]_s²`. -/
def waveGronwallBound {F : Type*} [NormedAddCommGroup F] (a b E₀ : ℝ) (f : ℝ → F) : ℝ :=
  2 * waveGronwallC0 a b E₀ f * (1 + (b - a) * Real.exp (b - a))
theorem waveGronwallBound_def {F : Type*} [NormedAddCommGroup F] (a b E₀ : ℝ) (f : ℝ → F) :
    waveGronwallBound a b E₀ f =
      2 * waveGronwallC0 a b E₀ f * (1 + (b - a) * Real.exp (b - a)) := by rfl

section WaveGronwall

@[simp] theorem waveGronwallC0_zero {F : Type*} [NormedAddCommGroup F] (a b E₀ : ℝ) :
    waveGronwallC0 a b E₀ (0 : ℝ → F) = E₀ := by simp [waveGronwallC0_def]

@[simp] theorem waveGronwallBound_same {F : Type*} [NormedAddCommGroup F] (a E₀ : ℝ) (f : ℝ → F) :
    waveGronwallBound a a E₀ f = 2 * E₀ := by simp [waveGronwallBound_def, waveGronwallC0_def]

/-- Nonnegativity of `waveGronwallC0` when `0 ≤ E₀`. -/
theorem waveGronwallC0_nonneg {F : Type*} [NormedAddCommGroup F] {a b E₀ : ℝ} (hE₀ : 0 ≤ E₀)
    (f : ℝ → F) : 0 ≤ waveGronwallC0 a b E₀ f :=
  add_nonneg hE₀ (mul_nonneg (by positivity)
    (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _))

/-- Nonnegativity of `waveGronwallBound` when `a ≤ b` and `0 ≤ E₀`. -/
theorem waveGronwallBound_nonneg {F : Type*} [NormedAddCommGroup F] {a b E₀ : ℝ} (hab : a ≤ b)
    (hE₀ : 0 ≤ E₀) (f : ℝ → F) : 0 ≤ waveGronwallBound a b E₀ f := by
  rw [waveGronwallBound_def]
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  have hc0 : 0 ≤ waveGronwallC0 a b E₀ f := waveGronwallC0_nonneg hE₀ f
  positivity

/-- Any `f ∈ L^∞(a, b; F)` has square-integrable norm `τ ↦ ‖f τ‖ ^ 2` on `Ioo a b`. -/
theorem integrableOn_norm_sq_of_memLp_top {F : Type*} [NormedAddCommGroup F] {a b : ℝ}
    {f : ℝ → F} (hf : MemLp f ⊤ (volume.restrict (Ioo a b))) :
    IntegrableOn (fun τ ↦ ‖f τ‖ ^ 2) (Ioo a b) := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  exact (hf.mono_exponent (le_top : (2 : ℝ≥0∞) ≤ ⊤)).norm.integrable_sq

private lemma exp_le_one_add_mul_exp (x : ℝ) : Real.exp x ≤ 1 + x * Real.exp x := by
  have h1 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_nonneg x)
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h1; linarith

/-- **Pointwise Wave Grönwall Inequality on `[a, b]`** (without continuity of `t ↦ ‖v t‖`). -/
theorem wave_gronwall_bound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {a b E₀ : ℝ} (hab : a ≤ b) (hE₀ : 0 ≤ E₀) {f v : ℝ → H}
    (hf : IntegrableOn (fun τ ↦ ‖f τ‖ ^ 2) (Ioo a b))
    (hv : MemLp v ⊤ (volume.restrict (Ioo a b))) {semSq : ℝ → ℝ}
    (hsem : ∀ t ∈ Icc a b, 0 ≤ semSq t)
    (hineq : ∀ t ∈ Icc a b,
      (1 / 2 : ℝ) * ‖v t‖ ^ 2 + (1 / 2 : ℝ) * semSq t ≤ E₀ + ∫ τ in Ioo a t, ⟪f τ, v τ⟫_ℝ) :
    ∀ t ∈ Icc a b,
      (1 / 2 : ℝ) * ‖v t‖ ^ 2 ≤ waveGronwallC0 a b E₀ f * (1 + (b - a) * Real.exp (b - a)) ∧
        ‖v t‖ ^ 2 + semSq t ≤ waveGronwallBound a b E₀ f := by
  set C₀ : ℝ := waveGronwallC0 a b E₀ f
  have hC₀ : 0 ≤ C₀ := waveGronwallC0_nonneg hE₀ f
  let y : ℝ → ℝ := fun τ ↦ (1 / 2 : ℝ) * ‖v τ‖ ^ 2
  have hy_int : IntegrableOn y (Ioo a b) :=
    (integrableOn_norm_sq_of_memLp_top hv).const_mul (1 / 2 : ℝ)
  have hy_ii : IntervalIntegrable y volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr hy_int
  let I : ℝ → ℝ := fun r ↦ ∫ τ in a..r, y τ
  have hstep : ∀ s ∈ Icc a b, y s + (1 / 2 : ℝ) * semSq s ≤ C₀ + I s := fun s hs ↦ by
    have hsub : Ioo a s ⊆ Ioo a b := Ioo_subset_Ioo_right hs.2
    have hI_eq : I s = ∫ τ in Ioo a s, y τ := by
      dsimp only [I]; rw [intervalIntegral.integral_of_le hs.1, integral_Ioc_eq_integral_Ioo]
    have hwork : ∫ τ in Ioo a s, ⟪f τ, v τ⟫_ℝ ≤
        (1 / 2 : ℝ) * (∫ τ in Ioo a b, ‖f τ‖ ^ 2) + I s := by
      rw [hI_eq]; by_cases hint_fv : IntegrableOn (fun τ ↦ ⟪f τ, v τ⟫_ℝ) (Ioo a s)
      · have hf_s := (hf.mono_set hsub).const_mul (1 / 2 : ℝ)
        have hy_s := hy_int.mono_set hsub
        have hcs : ∫ τ in Ioo a s, ⟪f τ, v τ⟫_ℝ ≤
            (∫ τ in Ioo a s, (1 / 2 : ℝ) * ‖f τ‖ ^ 2) + ∫ τ in Ioo a s, y τ := by
          rw [← integral_add hf_s hy_s]; refine integral_mono hint_fv (hf_s.add hy_s) fun τ ↦ ?_
          dsimp only [Pi.add_apply, y]
          nlinarith [real_inner_le_norm (f τ) (v τ), sq_nonneg (‖f τ‖ - ‖v τ‖)]
        have hf_m := setIntegral_mono_set hf (ae_of_all _ fun _ ↦ sq_nonneg _) hsub.eventuallySubset
        rw [integral_const_mul] at hcs; linarith
      · rw [integral_undef hint_fv]
        exact add_nonneg (mul_nonneg (by positivity)
            (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _))
          (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ by dsimp [y]; positivity)
    have hC0_eq : C₀ = E₀ + (1 / 2 : ℝ) * ∫ τ in Ioo a b, ‖f τ‖ ^ 2 := rfl
    dsimp only [y]; linarith [hineq s hs]
  let U : ℝ → ℝ := fun r ↦ C₀ + I r
  have hU_cont : ContinuousOn U (Icc a b) := continuousOn_const.add <| by
    have hpr := intervalIntegral.continuousOn_primitive_interval (μ := volume)
      (by rw [uIcc_of_le hab]; exact hy_int.congr_set_ae Ioo_ae_eq_Icc.symm :
        IntegrableOn y (uIcc a b))
    rwa [uIcc_of_le hab] at hpr
  have hU_ineq : ∀ r ∈ Icc a b, U r ≤ C₀ + ∫ s in a..r, (1 : ℝ) * U s := fun r hr ↦ by
    dsimp only [U]; gcongr
    have hy_ar := hy_ii.mono_set
      (by rw [uIcc_of_le hr.1, uIcc_of_le hab]; exact Icc_subset_Icc_right hr.2)
    have hU_ar : IntervalIntegrable (fun s ↦ (1 : ℝ) * U s) volume a r :=
      (((continuousOn_const.mul hU_cont).mono
        (Icc_subset_Icc_right hr.2))).intervalIntegrable_of_Icc hr.1
    refine intervalIntegral.integral_mono_on hr.1 hy_ar hU_ar fun s hs ↦ ?_
    linarith [hstep s ⟨hs.1, hs.2.trans hr.2⟩, hsem s ⟨hs.1, hs.2.trans hr.2⟩]
  have hgron := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hU_cont
    (integrableOn_const (hs := by simp [Real.volume_Icc]))
    (ae_of_all _ fun _ ↦ zero_le_one) hU_ineq
  intro t ht
  have hUt := hgron t ht; rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hUt
  have hexp : Real.exp (t - a) ≤ 1 + (b - a) * Real.exp (b - a) :=
    (Real.exp_le_exp.mpr (sub_le_sub_right ht.2 a)).trans (exp_le_one_add_mul_exp (b - a))
  have hsum : y t + (1 / 2 : ℝ) * semSq t ≤ C₀ * (1 + (b - a) * Real.exp (b - a)) :=
    (hstep t ht).trans (hUt.trans (mul_le_mul_of_nonneg_left hexp hC₀))
  dsimp only [y] at hsum; refine ⟨by linarith [hsem t ht], ?_⟩
  rw [waveGronwallBound_def]; change ‖v t‖ ^ 2 + semSq t ≤ 2 * C₀ * _; linarith

/-- Specialization of `wave_gronwall_bound` to `f ∈ L^∞(a, b; H)`. -/
theorem wave_gronwall_bound_of_memLp_top {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {a b E₀ : ℝ} (hab : a ≤ b) (hE₀ : 0 ≤ E₀) {f v : ℝ → H}
    (hf : MemLp f ⊤ (volume.restrict (Ioo a b))) (hv : MemLp v ⊤ (volume.restrict (Ioo a b)))
    {semSq : ℝ → ℝ} (hsem : ∀ t ∈ Icc a b, 0 ≤ semSq t)
    (hineq : ∀ t ∈ Icc a b,
      (1 / 2 : ℝ) * ‖v t‖ ^ 2 + (1 / 2 : ℝ) * semSq t ≤ E₀ + ∫ τ in Ioo a t, ⟪f τ, v τ⟫_ℝ) :
    ∀ t ∈ Icc a b,
      (1 / 2 : ℝ) * ‖v t‖ ^ 2 ≤ waveGronwallC0 a b E₀ f * (1 + (b - a) * Real.exp (b - a)) ∧
        ‖v t‖ ^ 2 + semSq t ≤ waveGronwallBound a b E₀ f :=
  wave_gronwall_bound hab hE₀ (integrableOn_norm_sq_of_memLp_top hf) hv hsem hineq

end WaveGronwall

/-! ### Section 2: Distributional Test Bound Implies Lipschitz Continuity in Dual Space -/

section DualLipschitz

/-- Any property holding a.e. on `(a, b)` (`a < b`) is witnessed along a sequence in `(a, b)`
converging to a given point `t₀ ∈ [a, b]`. -/
theorem exists_seq_tendsto_of_ae_Ioo {a b : ℝ} (hab : a < b) {P : ℝ → Prop}
    (hae : ∀ᵐ t ∂volume.restrict (Ioo a b), P t) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) :
    ∃ seq : ℕ → ℝ, (∀ k, seq k ∈ Ioo a b ∧ P (seq k)) ∧ Tendsto seq atTop (𝓝 t₀) := by
  have hex (k : ℕ) : ∃ s ∈ Ioo a b, P s ∧ dist s t₀ < 1 / ((k : ℝ) + 1) := by
    set δ : ℝ := 1 / (2 * ((k : ℝ) + 1)); have hδ : 0 < δ := by positivity
    have hlr : max a (t₀ - δ) < min b (t₀ + δ) :=
      max_lt (lt_min hab (by linarith [ht₀.1])) (lt_min (by linarith [ht₀.2]) (by linarith))
    have hsub : Ioo (max a (t₀ - δ)) (min b (t₀ + δ)) ⊆ Ioo a b := fun s hs ↦
      ⟨(le_max_left a _).trans_lt hs.1, hs.2.trans_le (min_le_left b _)⟩
    have hs_mem : ∃ s ∈ Ioo (max a (t₀ - δ)) (min b (t₀ + δ)), P s := by
      by_contra! hnone
      have hpos : 0 < volume.restrict (Ioo a b) (Ioo (max a (t₀ - δ)) (min b (t₀ + δ))) := by
        rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr hsub,
          Real.volume_Ioo, ENNReal.ofReal_pos]; linarith
      exact hpos.ne' (measure_mono_null (fun t ht ↦ hnone t ht) (ae_iff.mp hae))
    obtain ⟨s, hs, hPs⟩ := hs_mem
    refine ⟨s, hsub hs, hPs, (Real.dist_eq s t₀).symm ▸ abs_lt.mpr ?_⟩
    have hl' : t₀ - δ < s := (le_max_right a _).trans_lt hs.1
    have hr' : s < t₀ + δ := hs.2.trans_le (min_le_right b _)
    have hδ2 : 2 * δ = 1 / ((k : ℝ) + 1) := by dsimp [δ]; field_simp
    exact ⟨by linarith, by linarith⟩
  choose seq hseq_Ioo hseq_P hseq_dist using hex
  refine ⟨seq, fun k ↦ ⟨hseq_Ioo k, hseq_P k⟩, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, fun k hk ↦ (hseq_dist k).trans ?_⟩
  rw [one_div_lt (by positivity) hε]; linarith [show (N : ℝ) ≤ k from Nat.cast_le.mpr hk]

private lemma exists_lipschitzOnWith_Icc_of_ae_Ioo {Y : Type*} [NormedAddCommGroup Y]
    [CompleteSpace Y] {a b : ℝ} (hab : a < b) {K : ℝ≥0} {W : ℝ → Y} {S : Set ℝ}
    (hS_sub : S ⊆ Ioo a b) (hae : ∀ᵐ t ∂volume.restrict (Ioo a b), t ∈ S)
    (hlipS : LipschitzOnWith K W S) :
    ∃ W_lip : ℝ → Y, LipschitzOnWith K W_lip (Icc a b) ∧
      W =ᵐ[volume.restrict (Ioo a b)] W_lip := by
  classical
  have hdistS := lipschitzOnWith_iff_dist_le_mul.mp hlipS
  have hex_lim : ∀ t ∈ Icc a b, ∃ seq : ℕ → ℝ, (∀ k, seq k ∈ S) ∧ Tendsto seq atTop (𝓝 t) ∧
      ∃ y : Y, Tendsto (fun k ↦ W (seq k)) atTop (𝓝 y) := fun t ht ↦ by
    obtain ⟨seq, hseq, hseq_lim⟩ := exists_seq_tendsto_of_ae_Ioo hab hae ht
    have hcauchy_seq := Metric.cauchySeq_iff.mp hseq_lim.cauchySeq
    have hcauchy_W : CauchySeq (fun k ↦ W (seq k)) := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      have hK1 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
      obtain ⟨N, hN⟩ := hcauchy_seq (ε / ((K : ℝ) + 1)) (by positivity)
      refine ⟨N, fun m hm n hn ↦ (hdistS _ (hseq m).2 _ (hseq n).2).trans_lt ?_⟩
      calc (K : ℝ) * dist (seq m) (seq n) ≤ ((K : ℝ) + 1) * dist (seq m) (seq n) := by
            gcongr; linarith
        _ < ((K : ℝ) + 1) * (ε / ((K : ℝ) + 1)) := mul_lt_mul_of_pos_left (hN m hm n hn) hK1
        _ = ε := mul_div_cancel₀ ε hK1.ne'
    exact ⟨seq, fun k ↦ (hseq k).2, hseq_lim, cauchySeq_tendsto_of_complete hcauchy_W⟩
  let W_lip : ℝ → Y := fun t ↦
    if ht : t ∈ Icc a b then (hex_lim t ht).choose_spec.2.2.choose else 0
  have hW_seq (t : ℝ) (ht : t ∈ Icc a b) :
      (∀ k, (hex_lim t ht).choose k ∈ S) ∧ Tendsto (hex_lim t ht).choose atTop (𝓝 t) ∧
        Tendsto (fun k ↦ W ((hex_lim t ht).choose k)) atTop (𝓝 (W_lip t)) := by
    simp only [W_lip, ht, ↓reduceDIte]
    exact ⟨(hex_lim t ht).choose_spec.1, (hex_lim t ht).choose_spec.2.1,
      (hex_lim t ht).choose_spec.2.2.choose_spec⟩
  refine ⟨W_lip, lipschitzOnWith_iff_dist_le_mul.mpr fun t₁ ht₁ t₂ ht₂ ↦ ?_, ?_⟩
  · obtain ⟨hs₁, hl₁, hW₁⟩ := hW_seq t₁ ht₁; obtain ⟨hs₂, hl₂, hW₂⟩ := hW_seq t₂ ht₂
    exact le_of_tendsto_of_tendsto (hW₁.dist hW₂) ((hl₁.dist hl₂).const_mul (K : ℝ))
      (Eventually.of_forall fun k ↦ hdistS _ (hs₁ k) _ (hs₂ k))
  · filter_upwards [hae] with t htS
    obtain ⟨hs, hl, hW_lim⟩ := hW_seq t (Ioo_subset_Icc_self (hS_sub htS))
    exact tendsto_nhds_unique (tendsto_iff_dist_tendsto_zero.mpr <| squeeze_zero
      (fun _ ↦ dist_nonneg) (fun k ↦ hdistS _ (hs k) t htS)
      (by simpa only [mul_zero] using (tendsto_iff_dist_tendsto_zero.mp hl).const_mul (K : ℝ)))
      hW_lim

/-- **Distributional `L¹(a, b; X)` derivative test bound implies `LipschitzOnWith` in
`StrongDual ℝ X`.** -/
theorem exists_lipschitzOnWith_of_deriv_test_bound {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {a b D : ℝ} (hab : a < b) (hD : 0 ≤ D)
    {W_dual : ℝ → StrongDual ℝ X} (hW_int : IntegrableOn W_dual (Ioo a b))
    (htest : ∀ η : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) η → HasCompactSupport η →
      tsupport η ⊆ Ioo a b → ∀ ψ : X,
        |∫ t in Ioo a b, deriv η t * (W_dual t ψ)| ≤ D * ‖ψ‖ * ∫ t in Ioo a b, |η t|) :
    ∃ W_lip : ℝ → StrongDual ℝ X,
      LipschitzOnWith (Real.toNNReal D) W_lip (Icc a b) ∧
        W_dual =ᵐ[volume.restrict (Ioo a b)] W_lip := by
  let S : Set ℝ := {τ ∈ Ioo a b |
    Tendsto (fun δ : ℝ ↦ δ⁻¹ • ∫ t in Ioo τ (τ + δ), W_dual t) (𝓝[>] 0) (𝓝 (W_dual τ))}
  have hS_ae : ∀ᵐ τ ∂volume.restrict (Ioo a b), τ ∈ S := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      MeasureTheory.ae_tendsto_inv_smul_setIntegral_Ioo_right hW_int] with τ hτ hlim
    exact ⟨hτ, hlim⟩
  have hpair_lt {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ S) (ht₂ : t₂ ∈ S) (hlt : t₁ < t₂) :
      ‖W_dual t₁ - W_dual t₂‖ ≤ D * (t₂ - t₁) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hD (sub_nonneg.mpr hlt.le)) ?_
    intro ψ; rw [Real.norm_eq_abs, FunLike.coe_sub, Pi.sub_apply]
    let evalΨ : StrongDual ℝ X →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ψ
    have hWψ_int : IntegrableOn (fun t ↦ W_dual t ψ) (Ioo a b) := evalΨ.integrable_comp hW_int
    have hstep_δ : ∀ δ ∈ Ioo (0 : ℝ) (min (t₂ - t₁) (b - t₂)),
        |(δ⁻¹ • ∫ t in Ioo t₁ (t₁ + δ), W_dual t) ψ -
          (δ⁻¹ • ∫ t in Ioo t₂ (t₂ + δ), W_dual t) ψ| ≤ D * ‖ψ‖ * (t₂ - t₁ + δ) := by
      intro δ ⟨hδ_pos, hδ_lt⟩
      have hsep : t₁ + δ < t₂ := by linarith [min_le_left (t₂ - t₁) (b - t₂)]
      have ht₂δ_lt : t₂ + δ < b := by linarith [min_le_right (t₂ - t₁) (b - t₂)]
      have hIcc_sub : Icc t₁ (t₂ + δ) ⊆ Ioo a b := fun s hs ↦
        ⟨ht₁.1.1.trans_le hs.1, hs.2.trans_lt ht₂δ_lt⟩
      have hj_bound (j : ℕ) :
          |∫ t in Ioo a b, deriv (smoothBumpCutoff t₁ t₂ δ j) t * (W_dual t ψ)| ≤
            D * ‖ψ‖ * (t₂ - t₁ + δ) := by
        set η := smoothBumpCutoff t₁ t₂ δ j
        have hη_sm : ContDiff ℝ (⊤ : ℕ∞) η := contDiff_smoothBumpCutoff t₁ t₂ δ j
        have hsupp : support η ⊆ Icc t₁ (t₂ + δ) := fun s hs ↦
          ⟨by by_contra h; exact hs (smoothBumpCutoff_of_le hδ_pos hlt.le j (le_of_not_ge h)),
           by by_contra h; exact hs (smoothBumpCutoff_of_ge hδ_pos hlt.le j (le_of_not_ge h))⟩
        have hη_le : ∫ t in Ioo a b, |η t| ≤ t₂ - t₁ + δ := by
          have hint_η : IntegrableOn (fun t ↦ |η t|) (Ioo a b) :=
            (hη_sm.continuous.abs.integrableOn_Icc (a := a) (b := b) (μ := volume)).mono_set
              Ioo_subset_Icc_self
          have hint_ind : IntegrableOn ((Icc t₁ (t₂ + δ)).indicator fun _ ↦ (1 : ℝ)) (Ioo a b) :=
            (integrableOn_const (hs := by simp [Real.volume_Ioo])).indicator measurableSet_Icc
          refine (integral_mono hint_η hint_ind fun t ↦ ?_).trans_eq ?_
          · rw [abs_of_nonneg (smoothBumpCutoff_nonneg hδ_pos hsep.le j t)]
            by_cases ht_mem : t ∈ Icc t₁ (t₂ + δ)
            · rw [indicator_of_mem ht_mem]; exact smoothBumpCutoff_le_one hδ_pos j t
            · rw [indicator_of_notMem ht_mem]
              by_contra hne; exact ht_mem (hsupp (not_le.mp hne).ne')
          · rw [setIntegral_indicator measurableSet_Icc, inter_eq_right.mpr hIcc_sub,
              setIntegral_const, Measure.real, Real.volume_Icc,
              ENNReal.toReal_ofReal (by linarith), smul_eq_mul, mul_one]; ring
        exact (htest η hη_sm (hasCompactSupport_smoothBumpCutoff hδ_pos hlt.le j)
          ((closure_minimal hsupp isClosed_Icc).trans hIcc_sub) ψ).trans
          (mul_le_mul_of_nonneg_left hη_le (mul_nonneg hD (norm_nonneg ψ)))
      let g_lim (t : ℝ) := ((Ioo t₁ (t₁ + δ)).indicator (fun _ ↦ δ⁻¹) t -
        (Ioo t₂ (t₂ + δ)).indicator (fun _ ↦ δ⁻¹) t) * (W_dual t ψ)
      have hdct := tendsto_integral_of_dominated_convergence (fun t ↦ (2 / δ) * |W_dual t ψ|)
        (fun j ↦ (((contDiff_smoothBumpCutoff (n := 1) t₁ t₂ δ j).continuous_deriv
          le_rfl).aestronglyMeasurable).mul hWψ_int.aestronglyMeasurable)
        (hWψ_int.abs.const_mul (2 / δ))
        (fun j ↦ Eventually.of_forall fun t ↦ by
          change |deriv (smoothBumpCutoff t₁ t₂ δ j) t * (W_dual t ψ)| ≤ (2 / δ) * |W_dual t ψ|
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right
            (abs_deriv_smoothBumpCutoff_le hδ_pos hsep.le j t) (abs_nonneg _))
        (Eventually.of_forall fun t ↦
          (tendsto_deriv_smoothBumpCutoff hδ_pos t).mul tendsto_const_nhds)
      have heval {l r : ℝ} (hlr : Ioo l r ⊆ Ioo a b) :
          IntegrableOn (fun t ↦ (Ioo l r).indicator (fun _ ↦ δ⁻¹) t * (W_dual t ψ)) (Ioo a b) ∧
            ∫ t in Ioo a b, (Ioo l r).indicator (fun _ ↦ δ⁻¹) t * (W_dual t ψ) =
              (δ⁻¹ • ∫ t in Ioo l r, W_dual t) ψ := by
        have hfn : (fun t ↦ (Ioo l r).indicator (fun _ ↦ δ⁻¹) t * (W_dual t ψ)) =
            (Ioo l r).indicator (fun t ↦ δ⁻¹ * (W_dual t ψ)) := by
          ext t; by_cases h : t ∈ Ioo l r <;> simp [h]
        refine ⟨hfn ▸ (hWψ_int.const_mul δ⁻¹).indicator measurableSet_Ioo, ?_⟩
        rw [hfn, setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr hlr,
          integral_const_mul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
        exact congrArg (δ⁻¹ * ·) (evalΨ.integral_comp_comm (hW_int.mono_set hlr))
      have h1 := heval (fun s hs ↦ ⟨ht₁.1.1.trans hs.1, hs.2.trans (hsep.trans ht₂.1.2)⟩)
      have h2 := heval (fun s hs ↦ ⟨(ht₁.1.1.trans hlt).trans hs.1, hs.2.trans ht₂δ_lt⟩)
      have hg_eq : ∫ t in Ioo a b, g_lim t = (δ⁻¹ • ∫ t in Ioo t₁ (t₁ + δ), W_dual t) ψ -
          (δ⁻¹ • ∫ t in Ioo t₂ (t₂ + δ), W_dual t) ψ := by
        dsimp only [g_lim]; simp_rw [sub_mul]; rw [integral_sub h1.1 h2.1, h1.2, h2.2]
      rw [← hg_eq]; exact le_of_tendsto hdct.abs (Eventually.of_forall hj_bound)
    have hlim_lhs := (((evalΨ.continuous.tendsto _).comp ht₁.2).sub
      ((evalΨ.continuous.tendsto _).comp ht₂.2)).abs
    have hlim_rhs : Tendsto (fun δ : ℝ ↦ D * ‖ψ‖ * (t₂ - t₁ + δ)) (𝓝[>] 0)
        (𝓝 (D * (t₂ - t₁) * ‖ψ‖)) := by
      have h1 : Tendsto (fun δ : ℝ ↦ t₂ - t₁ + δ) (𝓝[>] 0) (𝓝 (t₂ - t₁ + 0)) :=
        (tendsto_const_nhds (x := t₂ - t₁)).add (tendsto_id.mono_left nhdsWithin_le_nhds)
      simpa only [add_zero, mul_right_comm D ‖ψ‖ (t₂ - t₁)] using h1.const_mul (D * ‖ψ‖)
    exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs
      (eventually_of_mem (Ioo_mem_nhdsGT (lt_min (sub_pos.mpr hlt) (sub_pos.mpr ht₂.1.2)))
        hstep_δ)
  have hlipS : LipschitzOnWith (Real.toNNReal D) W_dual S := by
    rw [lipschitzOnWith_iff_dist_le_mul, Real.coe_toNNReal D hD]
    intro t₁ ht₁ t₂ ht₂; rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
    · rw [dist_eq_norm, Real.dist_eq, abs_of_neg (sub_neg.mpr hlt), neg_sub]
      exact hpair_lt ht₁ ht₂ hlt
    · simp
    · rw [dist_comm, dist_eq_norm, Real.dist_eq, abs_of_pos (sub_pos.mpr hgt)]
      exact hpair_lt ht₂ ht₁ hgt
  exact exists_lipschitzOnWith_Icc_of_ae_Ioo hab (fun _ (h : _ ∈ S) ↦ h.1) hS_ae hlipS

/-- If `W_dual` is already `ContinuousOn` `[a, b]` and satisfies the distributional derivative
test bound on `(a, b)`, then `W_dual` itself is `D`-Lipschitz on `[a, b]`. -/
theorem lipschitzOnWith_of_continuousOn_of_deriv_test_bound {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {a b D : ℝ} (hab : a < b) (hD : 0 ≤ D)
    {W_dual : ℝ → StrongDual ℝ X} (hcont : ContinuousOn W_dual (Icc a b))
    (hW_int : IntegrableOn W_dual (Ioo a b))
    (htest : ∀ η : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) η → HasCompactSupport η →
      tsupport η ⊆ Ioo a b → ∀ ψ : X,
        |∫ t in Ioo a b, deriv η t * (W_dual t ψ)| ≤ D * ‖ψ‖ * ∫ t in Ioo a b, |η t|) :
    LipschitzOnWith (Real.toNNReal D) W_dual (Icc a b) := by
  obtain ⟨W_lip, hlip, hae⟩ := exists_lipschitzOnWith_of_deriv_test_bound hab hD hW_int htest
  have heq : EqOn W_dual W_lip (Icc a b) :=
    (Measure.eqOn_open_of_ae_eq hae isOpen_Ioo (hcont.mono Ioo_subset_Icc_self)
      (hlip.continuousOn.mono Ioo_subset_Icc_self)).of_subset_closure
      hcont hlip.continuousOn Ioo_subset_Icc_self (closure_Ioo hab.ne).ge
  rw [lipschitzOnWith_iff_dist_le_mul] at hlip ⊢
  intro x hx y hy; rw [heq hx, heq hy]; exact hlip x hx y hy

end DualLipschitz

end Papers.arxiv_2601_18355
