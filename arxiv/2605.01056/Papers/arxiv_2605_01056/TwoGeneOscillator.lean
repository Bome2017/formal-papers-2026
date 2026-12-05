module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ismail Belgacem, "Numerical Reliability of
   Logistic Gene Regulatory Network Models: Preventing Expression Shutdown and Robust
   Integration of Boolean-Derived ODE Systems", arXiv:2605.01056 (v2),
   https://arxiv.org/abs/2605.01056. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_01056.Kernels
public import Papers.arxiv_2605_01056.PlanarDynamics

import PaperLib.Analysis.ODE.Bendixson
import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Two-Gene Logistic Oscillator: Global Flow, Global Stability, and Basal Trap Contrast

Formalizes the two-gene negative-feedback logistic oscillator, its Hill counterpart, global
asymptotic stability, absence of Hopf bifurcations and periodic orbits, and the basal-escape
comparison from Sections 2 and 3.1 (Example 1) of `arXiv:2605.01056v2`:
- `oscillatorField`, `oscillatorHillField`, global flow, box invariance, positivity;
- `oscillatorEquilibrium_mem_Ioo`, `existsUnique_oscillatorEquilibrium`, `oscillatorJacobian*`;
- `isLocallyAsymptoticallyStable_oscillatorField`, `exists_localExpDecay_oscillatorField`,
  `oscillatorJacobian_stableFocus`, `not_simpleClosed_orbit_oscillatorField`;
- `isGloballyAsymptoticallyStableIn_oscillatorField`,
  `existsUnique_globallyStable_oscillatorEquilibrium`, `example_oscillator_basal_contrast`,
  `oscillatorField_standard_form`, `example_oscillator_hill_shutdown_rate`.

## Source correspondence

- `paper2.tex`:
  - `sec:prelim` (`eq:oscillator`);
  - `sec:biological` (`eq:oscillator_Hill`, `fig:Oscillateur_original_l_H`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_01056

open Filter Function Matrix Metric Set Topology
open scoped NNReal Topology

private lemma dist_logistic_sub_le_mul {f : ℝ → ℝ} {lam : ℝ}
    (hf : LipschitzWith (‖lam‖₊ / 4) f) (κ γ x₁ x₂ y₁ y₂ R : ℝ)
    (hx : dist x₁ x₂ ≤ R) (hy : dist y₁ y₂ ≤ R) :
    dist (κ * f y₁ - γ * x₁) (κ * f y₂ - γ * x₂) ≤
      ((‖κ‖₊ * (‖lam‖₊ / 4) + ‖γ‖₊ : ℝ≥0) : ℝ) * R := by
  rw [Real.dist_eq, show (κ * f y₁ - γ * x₁) - (κ * f y₂ - γ * x₂) =
    κ * (f y₁ - f y₂) - γ * (x₁ - x₂) by ring]
  have h1 : |κ * (f y₁ - f y₂) - γ * (x₁ - x₂)| ≤ |κ| * |f y₁ - f y₂| + |γ| * |x₁ - x₂| := by
    simpa only [abs_mul] using abs_sub (κ * (f y₁ - f y₂)) (γ * (x₁ - x₂))
  have h2 : |f y₁ - f y₂| ≤ (|lam| / 4) * R := by
    have h' := hf.dist_le_mul y₁ y₂
    simp only [Real.dist_eq, NNReal.coe_div, coe_nnNorm, Real.norm_eq_abs, NNReal.coe_ofNat] at h'
    exact h'.trans (mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using hy) (by positivity))
  have hL : ((‖κ‖₊ * (‖lam‖₊ / 4) + ‖γ‖₊ : ℝ≥0) : ℝ) = |κ| * (|lam| / 4) + |γ| := by
    simp [Real.norm_eq_abs]
  rw [Real.dist_eq] at hx
  exact h1.trans (by calc |κ| * |f y₁ - f y₂| + |γ| * |x₁ - x₂|
      ≤ |κ| * ((|lam| / 4) * R) + |γ| * R := by gcongr
    _ = ((‖κ‖₊ * (‖lam‖₊ / 4) + ‖γ‖₊ : ℝ≥0) : ℝ) * R := by rw [hL]; ring)

/-! ### 1. Two-Gene Negative-Feedback Oscillator, Global Flow, and Invariance -/

/-- Planar logistic two-gene negative-feedback oscillator vector field. -/
noncomputable def oscillatorField (κ₁ κ₂ γ₁ γ₂ lam θ₁ θ₂ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (κ₁ * logisticNeg θ₂ lam p.2 - γ₁ * p.1, κ₂ * logisticPos θ₁ lam p.1 - γ₂ * p.2)

theorem oscillatorField_def (κ₁ κ₂ γ₁ γ₂ lam θ₁ θ₂ : ℝ) : oscillatorField κ₁ κ₂ γ₁ γ₂ lam θ₁ θ₂ =
    fun p ↦ (κ₁ * logisticNeg θ₂ lam p.2 - γ₁ * p.1, κ₂ * logisticPos θ₁ lam p.1 - γ₂ * p.2) := by
  rfl

@[simp]
theorem oscillatorField_apply (κ₁ κ₂ γ₁ γ₂ lam θ₁ θ₂ : ℝ) (p : ℝ × ℝ) :
    oscillatorField κ₁ κ₂ γ₁ γ₂ lam θ₁ θ₂ p =
      (κ₁ * logisticNeg θ₂ lam p.2 - γ₁ * p.1, κ₂ * logisticPos θ₁ lam p.1 - γ₂ * p.2) := by rfl

/-- Planar Hill two-gene negative-feedback oscillator vector field. -/
noncomputable def oscillatorHillField (κ₁ κ₂ γ₁ γ₂ n θ₁ θ₂ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (κ₁ * hillNeg θ₂ n p.2 - γ₁ * p.1, κ₂ * hillPos θ₁ n p.1 - γ₂ * p.2)

theorem oscillatorHillField_def (κ₁ κ₂ γ₁ γ₂ n θ₁ θ₂ : ℝ) :
    oscillatorHillField κ₁ κ₂ γ₁ γ₂ n θ₁ θ₂ = fun p ↦
      (κ₁ * hillNeg θ₂ n p.2 - γ₁ * p.1, κ₂ * hillPos θ₁ n p.1 - γ₂ * p.2) := by rfl

@[simp]
theorem oscillatorHillField_apply (κ₁ κ₂ γ₁ γ₂ n θ₁ θ₂ : ℝ) (p : ℝ × ℝ) :
    oscillatorHillField κ₁ κ₂ γ₁ γ₂ n θ₁ θ₂ p =
      (κ₁ * hillNeg θ₂ n p.2 - γ₁ * p.1, κ₂ * hillPos θ₁ n p.1 - γ₂ * p.2) := by rfl

/-- Global Lipschitz continuity of `oscillatorField` on `ℝ × ℝ`. -/
theorem lipschitzWith_oscillatorField (κ₁ κ₂ γ₁ γ₂ lam θ₁ θ₂ : ℝ) :
    LipschitzWith (max (‖κ₁‖₊ * (‖lam‖₊ / 4) + ‖γ₁‖₊) (‖κ₂‖₊ * (‖lam‖₊ / 4) + ‖γ₂‖₊))
      (oscillatorField κ₁ κ₂ γ₁ γ₂ lam θ₁ θ₂) := by
  refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
  rw [Prod.dist_eq, max_le_iff]; simp only [oscillatorField_apply]
  exact ⟨(dist_logistic_sub_le_mul (lipschitzWith_logisticNeg θ₂ lam) κ₁ γ₁ p.1 q.1 p.2 q.2
      (dist p q) (le_max_left _ _) (le_max_right _ _)).trans
      (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (le_max_left _ _)) dist_nonneg),
    (dist_logistic_sub_le_mul (lipschitzWith_logisticPos θ₁ lam) κ₂ γ₂ p.2 q.2 p.1 q.1
      (dist p q) (le_max_right _ _) (le_max_left _ _)).trans
      (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (le_max_right _ _)) dist_nonneg)⟩

/-- Global `C^m` smoothness (in particular `C^∞` for `m = ⊤`) of `oscillatorField`. -/
theorem contDiff_oscillatorField (κ₁ κ₂ γ₁ γ₂ lam θ₁ θ₂ : ℝ) {m : WithTop ℕ∞} :
    ContDiff ℝ m (oscillatorField κ₁ κ₂ γ₁ γ₂ lam θ₁ θ₂) := by
  rw [oscillatorField_def]
  exact ((contDiff_const.mul ((contDiff_logisticNeg θ₂ lam).comp contDiff_snd)).sub
    (contDiff_const.mul contDiff_fst)).prodMk
    ((contDiff_const.mul ((contDiff_logisticPos θ₁ lam).comp contDiff_fst)).sub
      (contDiff_const.mul contDiff_snd))

/-- Global existence and uniqueness of forward ODE trajectories for `oscillatorField`. -/
theorem existsUnique_globalForwardODESol_oscillatorField (κ₁ κ₂ γ₁ γ₂ lam θ₁ θ₂ : ℝ)
    (p₀ : ℝ × ℝ) :
    ∃ p : ℝ → ℝ × ℝ,
      ODE.IsGlobalForwardODESol (oscillatorField κ₁ κ₂ γ₁ γ₂ lam θ₁ θ₂) univ p₀ p ∧
        ∀ q : ℝ → ℝ × ℝ,
          ODE.IsGlobalForwardODESol (oscillatorField κ₁ κ₂ γ₁ γ₂ lam θ₁ θ₂) univ p₀ q →
          EqOn q p (Ici 0) := by
  let L : ℝ≥0 := max (‖κ₁‖₊ * (‖lam‖₊ / 4) + ‖γ₁‖₊) (‖κ₂‖₊ * (‖lam‖₊ / 4) + ‖γ₂‖₊)
  have hlip := lipschitzWith_oscillatorField κ₁ κ₂ γ₁ γ₂ lam θ₁ θ₂
  obtain ⟨p, hp, huniq⟩ := ODE.existsUnique_isGlobalODESolutionIci
    (f := fun _ ↦ oscillatorField κ₁ κ₂ γ₁ γ₂ lam θ₁ θ₂) (L := fun _ ↦ (L : ℝ))
    continuousOn_const (fun _ ↦ continuousOn_const)
    (fun _ _ u v ↦ by simpa [L, dist_eq_norm] using hlip.dist_le_mul u v) p₀
  exact ⟨p, ODE.isGlobalForwardODESol_univ_iff.mpr hp,
    fun q hq ↦ huniq q (ODE.isGlobalForwardODESol_univ_iff.mp hq)⟩

private lemma oscillator_fst_deriv {κ₁ κ₂ γ₁ γ₂ lam θ₁ θ₂ : ℝ} {p : ℝ → ℝ × ℝ}
    (hp : ODE.IsGlobalForwardODESol (oscillatorField κ₁ κ₂ γ₁ γ₂ lam θ₁ θ₂) univ (p 0) p)
    {s : ℝ} (hs : s ∈ Ici (0 : ℝ)) : HasDerivWithinAt (fun r ↦ (p r).1)
      (κ₁ * logisticNeg θ₂ lam (p s).2 - γ₁ * (p s).1) (Ici s) s := by
  simpa only [Function.comp_def, oscillatorField_apply, ContinuousLinearMap.coe_fst'] using
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s
      (hp.hasDerivWithinAt_Ici hs)

private lemma oscillator_snd_deriv {κ₁ κ₂ γ₁ γ₂ lam θ₁ θ₂ : ℝ} {p : ℝ → ℝ × ℝ}
    (hp : ODE.IsGlobalForwardODESol (oscillatorField κ₁ κ₂ γ₁ γ₂ lam θ₁ θ₂) univ (p 0) p)
    {s : ℝ} (hs : s ∈ Ici (0 : ℝ)) : HasDerivWithinAt (fun r ↦ (p r).2)
      (κ₂ * logisticPos θ₁ lam (p s).1 - γ₂ * (p s).2) (Ici s) s := by
  simpa only [Function.comp_def, oscillatorField_apply, ContinuousLinearMap.coe_snd'] using
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s
      (hp.hasDerivWithinAt_Ici hs)

private lemma scalar_box_invariant {κ γ : ℝ} {x g : ℝ → ℝ} (hκ : 0 < κ) (hγ : 0 < γ)
    (hx_cont : ContinuousOn x (Ici 0))
    (hx_deriv : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt x (κ * g s - γ * x s) (Ici s) s)
    (hg : ∀ s ∈ Ici (0 : ℝ), 0 ≤ g s ∧ g s ≤ 1) (hx0 : x 0 ∈ Icc 0 (κ / γ))
    {t : ℝ} (ht : 0 ≤ t) : x t ∈ Icc 0 (κ / γ) := by
  have hup := ODE.le_affine_exp_of_hasDerivWithinAt_le_nonneg (c := κ) hγ hx_cont hx_deriv
    (fun s hs ↦ by linarith [mul_le_of_le_one_right hκ.le (hg s hs).2]) ht
  have hneg := ODE.le_affine_exp_of_hasDerivWithinAt_le_nonneg (c := 0) hγ hx_cont.neg
    (fun s hs ↦ (hx_deriv s hs).neg) (fun s hs ↦ by
      simp only [Pi.neg_apply]; linarith [mul_nonneg hκ.le (hg s hs).1]) ht
  have hE_pos : 0 < Real.exp (-γ * t) := Real.exp_pos _
  have hE_le : Real.exp (-γ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  simp only [Pi.neg_apply, zero_div, zero_mul, add_zero] at hneg
  exact ⟨by nlinarith [hx0.1], by nlinarith [hx0.2]⟩

private lemma scalar_pos_of_pos_time {κ γ : ℝ} {x g : ℝ → ℝ} (hκ : 0 < κ) (hγ : 0 < γ)
    (hx_cont : ContinuousOn x (Ici 0))
    (hx_deriv : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt x (κ * g s - γ * x s) (Ici s) s)
    (hg_cont : ContinuousOn g (Ici 0)) (hg_pos : ∀ s, 0 < g s) (hx0 : 0 ≤ x 0)
    {t : ℝ} (ht : 0 < t) : 0 < x t := by
  obtain ⟨s₀, _, hs₀⟩ := isCompact_Icc.exists_isMinOn ⟨0, le_rfl, by linarith⟩
    (hg_cont.mono (Icc_subset_Ici_self : Icc 0 (t + 1) ⊆ Ici 0))
  set δ : ℝ := g s₀; have hδ : 0 < δ := hg_pos s₀
  have hneg := ODE.le_affine_exp_of_hasDerivWithinAt_le_Ico_zero (T := t + 1) (c := -(κ * δ)) hγ
    (hx_cont.neg.mono Ico_subset_Ici_self) (fun s hs ↦ (hx_deriv s hs.1).neg) (fun s hs ↦ by
      have := mul_le_mul_of_nonneg_left (hs₀ ⟨hs.1, hs.2.le⟩) hκ.le
      simp only [Pi.neg_apply]; linarith) ⟨ht.le, lt_add_one t⟩
  have hterm : 0 < (κ * δ / γ) * (1 - Real.exp (-γ * t)) :=
    mul_pos (div_pos (mul_pos hκ hδ) hγ) (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith)))
  have h0 : 0 ≤ x 0 * Real.exp (-γ * t) := mul_nonneg hx0 (Real.exp_pos _).le
  simp only [Pi.neg_apply, neg_div] at hneg; linarith

/-- **Positive invariance of `[0, κ₁ / γ₁] × [0, κ₂ / γ₂]`** for the logistic oscillator. -/
theorem oscillatorField_invariant_box {κ₁ κ₂ γ₁ γ₂ : ℝ} (lam θ₁ θ₂ : ℝ)
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) :
    ODE.IsForwardInvariant (oscillatorField κ₁ κ₂ γ₁ γ₂ lam θ₁ θ₂)
      (Icc 0 (κ₁ / γ₁) ×ˢ Icc 0 (κ₂ / γ₂)) := fun _ hp0 p hp t ht ↦ by
  have hp' : ODE.IsGlobalForwardODESol (oscillatorField κ₁ κ₂ γ₁ γ₂ lam θ₁ θ₂)
      univ (p 0) p := hp.apply_zero.symm ▸ hp
  have hp0' : p 0 ∈ Icc 0 (κ₁ / γ₁) ×ˢ Icc 0 (κ₂ / γ₂) := hp.apply_zero.symm ▸ hp0
  exact ⟨scalar_box_invariant hκ₁ hγ₁ (continuous_fst.comp_continuousOn hp'.continuousOn)
      (fun _ hs ↦ oscillator_fst_deriv hp' hs)
      (fun _ _ ↦ ⟨logisticNeg_nonneg _ _ _, logisticNeg_le_one _ _ _⟩) hp0'.1 ht,
    scalar_box_invariant hκ₂ hγ₂ (continuous_snd.comp_continuousOn hp'.continuousOn)
      (fun _ hs ↦ oscillator_snd_deriv hp' hs)
      (fun _ _ ↦ ⟨logisticPos_nonneg _ _ _, logisticPos_le_one _ _ _⟩) hp0'.2 ht⟩

/-- **Immediate strict positivity for `t > 0`**: starting from any nonnegative initial state
`0 ≤ (p 0).1, 0 ≤ (p 0).2`, every solution becomes strictly positive for all `t > 0`. -/
theorem oscillatorField_pos_of_pos_time {κ₁ κ₂ γ₁ γ₂ : ℝ} (lam θ₁ θ₂ : ℝ)
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    {p : ℝ → ℝ × ℝ}
    (hp : ODE.IsGlobalForwardODESol (oscillatorField κ₁ κ₂ γ₁ γ₂ lam θ₁ θ₂) univ (p 0) p)
    (hp1_0 : 0 ≤ (p 0).1) (hp2_0 : 0 ≤ (p 0).2) {t : ℝ} (ht : 0 < t) :
    0 < (p t).1 ∧ 0 < (p t).2 :=
  ⟨scalar_pos_of_pos_time hκ₁ hγ₁ (continuous_fst.comp_continuousOn hp.continuousOn)
      (fun _ hs ↦ oscillator_fst_deriv hp hs)
      ((differentiable_logisticNeg θ₂ lam).continuous.comp_continuousOn
        (continuous_snd.comp_continuousOn hp.continuousOn))
      (fun s ↦ logisticNeg_pos θ₂ lam (p s).2) hp1_0 ht,
    scalar_pos_of_pos_time hκ₂ hγ₂ (continuous_snd.comp_continuousOn hp.continuousOn)
      (fun _ hs ↦ oscillator_snd_deriv hp hs)
      ((differentiable_logisticPos θ₁ lam).continuous.comp_continuousOn
        (continuous_fst.comp_continuousOn hp.continuousOn))
      (fun s ↦ logisticPos_pos θ₁ lam (p s).1) hp2_0 ht⟩

/-! ### 2. Existence and Uniqueness of the Positive Equilibrium -/

/-- Every equilibrium of `oscillatorField` with positive parameters lies strictly inside
`(0, κ₁ / γ₁) × (0, κ₂ / γ₂)`. -/
theorem oscillatorEquilibrium_mem_Ioo {κ₁ κ₂ γ₁ γ₂ : ℝ} (lam θ₁ θ₂ : ℝ)
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    {p : ℝ × ℝ} (hp : oscillatorField κ₁ κ₂ γ₁ γ₂ lam θ₁ θ₂ p = 0) :
    p.1 ∈ Ioo 0 (κ₁ / γ₁) ∧ p.2 ∈ Ioo 0 (κ₂ / γ₂) := by
  have h1 := sub_eq_zero.mp (by simpa [oscillatorField_apply] using congrArg Prod.fst hp)
  have h2 := sub_eq_zero.mp (by simpa [oscillatorField_apply] using congrArg Prod.snd hp)
  have hp1_eq : p.1 = (κ₁ / γ₁) * logisticNeg θ₂ lam p.2 := by
    rw [logisticNeg_eq_one_sub]; field_simp [hγ₁.ne']; linarith
  have hp2_eq : p.2 = (κ₂ / γ₂) * logisticPos θ₁ lam p.1 := by
    field_simp [hγ₂.ne']; linarith
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [hp1_eq]; exact mul_pos (div_pos hκ₁ hγ₁) (logisticNeg_pos _ _ _)
  · rw [hp1_eq]
    simpa only [mul_one] using
      mul_lt_mul_of_pos_left (logisticNeg_lt_one θ₂ lam p.2) (div_pos hκ₁ hγ₁)
  · rw [hp2_eq]; exact mul_pos (div_pos hκ₂ hγ₂) (logisticPos_pos _ _ _)
  · rw [hp2_eq]
    simpa only [mul_one] using
      mul_lt_mul_of_pos_left (logisticPos_lt_one θ₁ lam p.1) (div_pos hκ₂ hγ₂)

/-- **Existence and uniqueness of the two-gene oscillator equilibrium** for all positive
parameters `κ₁, κ₂, γ₁, γ₂, λ > 0` and thresholds `θ₁, θ₂ : ℝ`. -/
theorem existsUnique_oscillatorEquilibrium {κ₁ κ₂ γ₁ γ₂ lam : ℝ} (θ₁ θ₂ : ℝ)
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hlam : 0 < lam) :
    ∃! pStar : ℝ × ℝ, oscillatorField κ₁ κ₂ γ₁ γ₂ lam θ₁ θ₂ pStar = 0 := by
  let g : ℝ → ℝ := fun y ↦ y - (κ₂ / γ₂) * logisticPos θ₁ lam ((κ₁ / γ₁) * logisticNeg θ₂ lam y)
  have hg_cont : Continuous g :=
    continuous_id.sub (continuous_const.mul ((differentiable_logisticPos θ₁ lam).continuous.comp
      (continuous_const.mul (differentiable_logisticNeg θ₂ lam).continuous)))
  have hg_mono : StrictMono g := fun y₁ y₂ hy ↦ by
    have hpos := logisticPos_strictMono (θ := θ₁) hlam (mul_lt_mul_of_pos_left
      (logisticNeg_strictAnti (θ := θ₂) hlam hy) (div_pos hκ₁ hγ₁))
    have hmul := mul_lt_mul_of_pos_left hpos (div_pos hκ₂ hγ₂)
    dsimp [g]; linarith
  have hg0 : g 0 < 0 := by
    have := mul_pos (div_pos hκ₂ hγ₂) (logisticPos_pos θ₁ lam ((κ₁ / γ₁) * logisticNeg θ₂ lam 0))
    dsimp [g]; linarith
  have hgk : 0 < g (κ₂ / γ₂) := by
    have hlt := mul_lt_mul_of_pos_left
      (logisticPos_lt_one θ₁ lam ((κ₁ / γ₁) * logisticNeg θ₂ lam (κ₂ / γ₂))) (div_pos hκ₂ hγ₂)
    dsimp [g]; linarith
  obtain ⟨yStar, _, hyStar⟩ :=
    intermediate_value_Icc (div_nonneg hκ₂.le hγ₂.le) hg_cont.continuousOn ⟨hg0.le, hgk.le⟩
  let xStar : ℝ := (κ₁ / γ₁) * logisticNeg θ₂ lam yStar
  refine ⟨(xStar, yStar), ?_, fun q hq ↦ ?_⟩
  · dsimp only; rw [oscillatorField_apply]
    change (_, _) = ((0 : ℝ), (0 : ℝ))
    refine Prod.ext ?_ ?_
    · dsimp [xStar]; field_simp [hγ₁.ne']; ring
    · rw [show yStar = (κ₂ / γ₂) * logisticPos θ₁ lam xStar by
        dsimp [g, xStar] at hyStar; linarith]
      field_simp [hγ₂.ne']; ring
  · dsimp only at hq
    have h1 := sub_eq_zero.mp (by simpa [oscillatorField_apply] using congrArg Prod.fst hq)
    have h2 := sub_eq_zero.mp (by simpa [oscillatorField_apply] using congrArg Prod.snd hq)
    have hq1 : q.1 = (κ₁ / γ₁) * logisticNeg θ₂ lam q.2 := by
      rw [logisticNeg_eq_one_sub]; field_simp [hγ₁.ne']; linarith
    have hq2 : g q.2 = 0 := by dsimp [g]; rw [← hq1]; field_simp [hγ₂.ne']; linarith
    have hy_eq : q.2 = yStar := hg_mono.injective (hq2.trans hyStar.symm)
    exact Prod.ext (by rw [hq1, hy_eq]) hy_eq

/-! ### 3. Jacobian, Routh–Hurwitz Stability, No Hopf Bifurcation, and No Periodic Orbits -/

/-- Jacobian matrix of `oscillatorField` at `p`, using the self-referential logistic derivative
identities `f₁'(x₂) = -λ f₁(x₂)(1 - f₁(x₂))` and `f₂'(x₁) = λ f₂(x₁)(1 - f₂(x₁))`. -/
noncomputable def oscillatorJacobian (κ₁ κ₂ γ₁ γ₂ lam θ₁ θ₂ : ℝ) (p : ℝ × ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![-γ₁, κ₁ * (-lam * logisticNeg θ₂ lam p.2 * (1 - logisticNeg θ₂ lam p.2))],
    ![κ₂ * (lam * logisticPos θ₁ lam p.1 * (1 - logisticPos θ₁ lam p.1)), -γ₂]]

theorem oscillatorJacobian_def (κ₁ κ₂ γ₁ γ₂ lam θ₁ θ₂ : ℝ) :
    oscillatorJacobian κ₁ κ₂ γ₁ γ₂ lam θ₁ θ₂ = fun p ↦ Matrix.of
      ![![-γ₁, κ₁ * (-lam * logisticNeg θ₂ lam p.2 * (1 - logisticNeg θ₂ lam p.2))],
        ![κ₂ * (lam * logisticPos θ₁ lam p.1 * (1 - logisticPos θ₁ lam p.1)), -γ₂]] := by rfl

@[simp]
theorem oscillatorJacobian_apply (κ₁ κ₂ γ₁ γ₂ lam θ₁ θ₂ : ℝ) (p : ℝ × ℝ) :
    oscillatorJacobian κ₁ κ₂ γ₁ γ₂ lam θ₁ θ₂ p = Matrix.of
      ![![-γ₁, κ₁ * (-lam * logisticNeg θ₂ lam p.2 * (1 - logisticNeg θ₂ lam p.2))],
        ![κ₂ * (lam * logisticPos θ₁ lam p.1 * (1 - logisticPos θ₁ lam p.1)), -γ₂]] := by rfl

theorem oscillatorJacobian_01_eq_deriv (κ₁ κ₂ γ₁ γ₂ lam θ₁ θ₂ : ℝ) (p : ℝ × ℝ) :
    oscillatorJacobian κ₁ κ₂ γ₁ γ₂ lam θ₁ θ₂ p 0 1 = κ₁ * deriv (logisticNeg θ₂ lam) p.2 := by
  simp [deriv_logisticNeg]

theorem oscillatorJacobian_10_eq_deriv (κ₁ κ₂ γ₁ γ₂ lam θ₁ θ₂ : ℝ) (p : ℝ × ℝ) :
    oscillatorJacobian κ₁ κ₂ γ₁ γ₂ lam θ₁ θ₂ p 1 0 = κ₂ * deriv (logisticPos θ₁ lam) p.1 := by
  simp [deriv_logisticPos]

/-- `oscillatorField` has Fréchet derivative `prodMatrixCLM (oscillatorJacobian ... p)`. -/
theorem hasFDerivAt_oscillatorField (κ₁ κ₂ γ₁ γ₂ lam θ₁ θ₂ : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (oscillatorField κ₁ κ₂ γ₁ γ₂ lam θ₁ θ₂)
      (prodMatrixCLM (oscillatorJacobian κ₁ κ₂ γ₁ γ₂ lam θ₁ θ₂ p)) p := by
  have hc1 := ((hasDerivAt_logisticNeg θ₂ lam p.2).hasFDerivAt.comp p
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt |>.const_mul κ₁).sub
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.const_mul γ₁)
  have hc2 := ((hasDerivAt_logisticPos θ₁ lam p.1).hasFDerivAt.comp p
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt |>.const_mul κ₂).sub
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.const_mul γ₂)
  rw [oscillatorField_def]; refine (hc1.prodMk hc2).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v ↦ Prod.ext ?_ ?_ <;> simp <;> ring

theorem oscillatorJacobian_01_neg {κ₁ lam : ℝ} (κ₂ γ₁ γ₂ θ₁ θ₂ : ℝ) (p : ℝ × ℝ)
    (hκ₁ : 0 < κ₁) (hlam : 0 < lam) : oscillatorJacobian κ₁ κ₂ γ₁ γ₂ lam θ₁ θ₂ p 0 1 < 0 := by
  rw [oscillatorJacobian_01_eq_deriv]
  exact mul_neg_of_pos_of_neg hκ₁ (deriv_logisticNeg_neg hlam _)

theorem oscillatorJacobian_10_pos {κ₂ lam : ℝ} (κ₁ γ₁ γ₂ θ₁ θ₂ : ℝ) (p : ℝ × ℝ)
    (hκ₂ : 0 < κ₂) (hlam : 0 < lam) : 0 < oscillatorJacobian κ₁ κ₂ γ₁ γ₂ lam θ₁ θ₂ p 1 0 := by
  rw [oscillatorJacobian_10_eq_deriv]; exact mul_pos hκ₂ (deriv_logisticPos_pos hlam _)

/-- Exact trace of the oscillator Jacobian: `tr(J) = -(γ₁ + γ₂)`. -/
theorem oscillatorJacobian_trace (κ₁ κ₂ γ₁ γ₂ lam θ₁ θ₂ : ℝ) (p : ℝ × ℝ) :
    (oscillatorJacobian κ₁ κ₂ γ₁ γ₂ lam θ₁ θ₂ p).trace = -(γ₁ + γ₂) := by
  simp [Matrix.trace_fin_two]; ring

theorem oscillatorJacobian_trace_neg (κ₁ κ₂ : ℝ) {γ₁ γ₂ : ℝ} (lam θ₁ θ₂ : ℝ) (p : ℝ × ℝ)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) : (oscillatorJacobian κ₁ κ₂ γ₁ γ₂ lam θ₁ θ₂ p).trace < 0 := by
  rw [oscillatorJacobian_trace]; linarith

/-- Exact determinant `γ₁ γ₂ + κ₁ κ₂ λ² f₁(x₂)(1 - f₁(x₂)) f₂(x₁)(1 - f₂(x₁))`. -/
theorem oscillatorJacobian_det (κ₁ κ₂ γ₁ γ₂ lam θ₁ θ₂ : ℝ) (p : ℝ × ℝ) :
    (oscillatorJacobian κ₁ κ₂ γ₁ γ₂ lam θ₁ θ₂ p).det = γ₁ * γ₂ + κ₁ * κ₂ * lam ^ 2 *
      logisticNeg θ₂ lam p.2 * (1 - logisticNeg θ₂ lam p.2) *
      logisticPos θ₁ lam p.1 * (1 - logisticPos θ₁ lam p.1) := by
  simp [Matrix.det_fin_two]; ring

theorem oscillatorJacobian_det_pos {κ₁ κ₂ γ₁ γ₂ : ℝ} (lam θ₁ θ₂ : ℝ) (p : ℝ × ℝ)
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) :
    0 < (oscillatorJacobian κ₁ κ₂ γ₁ γ₂ lam θ₁ θ₂ p).det := by
  rw [oscillatorJacobian_det]
  have hf1 := logisticNeg_pos θ₂ lam p.2; have hf1' := sub_pos.mpr (logisticNeg_lt_one θ₂ lam p.2)
  have hf2 := logisticPos_pos θ₁ lam p.1; have hf2' := sub_pos.mpr (logisticPos_lt_one θ₁ lam p.1)
  have hprod : 0 ≤ κ₁ * κ₂ * lam ^ 2 * logisticNeg θ₂ lam p.2 * (1 - logisticNeg θ₂ lam p.2) *
      logisticPos θ₁ lam p.1 * (1 - logisticPos θ₁ lam p.1) := by positivity
  linarith [mul_pos hγ₁ hγ₂]

/-- **No Hopf bifurcation**: every eigenvalue `μ : ℂ` of the Jacobian at any `p` satisfies
`μ.re < 0`, so no purely imaginary eigenvalue can arise for any positive parameters. -/
theorem oscillatorJacobian_eig_re_neg {κ₁ κ₂ γ₁ γ₂ : ℝ} (lam θ₁ θ₂ : ℝ) (p : ℝ × ℝ)
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) :
    ∀ μ : ℂ,
      ((oscillatorJacobian κ₁ κ₂ γ₁ γ₂ lam θ₁ θ₂ p).map Complex.ofReal).charpoly.eval μ = 0 →
      μ.re < 0 :=
  (ODE.forall_re_neg_of_charpoly_finTwo_iff _).mpr
    ⟨oscillatorJacobian_trace_neg κ₁ κ₂ lam θ₁ θ₂ p hγ₁ hγ₂,
      oscillatorJacobian_det_pos lam θ₁ θ₂ p hκ₁ hκ₂ hγ₁ hγ₂⟩

theorem oscillatorJacobian_no_purelyImaginary_eig {κ₁ κ₂ γ₁ γ₂ : ℝ} (lam θ₁ θ₂ : ℝ) (p : ℝ × ℝ)
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (freq : ℝ) :
    ((oscillatorJacobian κ₁ κ₂ γ₁ γ₂ lam θ₁ θ₂ p).map Complex.ofReal).charpoly.eval
      ((freq : ℂ) * Complex.I) ≠ 0 := fun h ↦ by
  have hlt := oscillatorJacobian_eig_re_neg lam θ₁ θ₂ p hκ₁ hκ₂ hγ₁ hγ₂ _ h; simp at hlt

/-- **Local asymptotic stability via Routh–Hurwitz**: every equilibrium `pStar` is locally
asymptotically stable for all positive parameters. -/
theorem isLocallyAsymptoticallyStable_oscillatorField {κ₁ κ₂ γ₁ γ₂ : ℝ} (lam θ₁ θ₂ : ℝ)
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    {pStar : ℝ × ℝ} (hpStar : oscillatorField κ₁ κ₂ γ₁ γ₂ lam θ₁ θ₂ pStar = 0) :
    ODE.IsAsympStableOn (oscillatorField κ₁ κ₂ γ₁ γ₂ lam θ₁ θ₂) univ pStar :=
  isAsympStableOn_of_hasFDerivAt_hurwitz hpStar
    (hasFDerivAt_oscillatorField κ₁ κ₂ γ₁ γ₂ lam θ₁ θ₂ pStar)
    (oscillatorJacobian_trace_neg κ₁ κ₂ lam θ₁ θ₂ pStar hγ₁ hγ₂)
    (oscillatorJacobian_det_pos lam θ₁ θ₂ pStar hκ₁ hκ₂ hγ₁ hγ₂)

/-- **Local exponential decay near the equilibrium** via Hurwitz linearization. -/
theorem exists_localExpDecay_oscillatorField {κ₁ κ₂ γ₁ γ₂ : ℝ} (lam θ₁ θ₂ : ℝ)
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    {pStar : ℝ × ℝ} (hpStar : oscillatorField κ₁ κ₂ γ₁ γ₂ lam θ₁ θ₂ pStar = 0) :
    ∃ δ > (0 : ℝ), ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ p : ℝ → ℝ × ℝ, ContinuousOn p (Ici 0) →
        (∀ t ∈ Ici (0 : ℝ),
          HasDerivWithinAt p (oscillatorField κ₁ κ₂ γ₁ γ₂ lam θ₁ θ₂ (p t)) (Ici 0) t) →
        ‖p 0 - pStar‖ < δ →
        ∀ t ≥ (0 : ℝ), ‖p t - pStar‖ ≤ K * Real.exp (-α * t) * ‖p 0 - pStar‖ := by
  obtain ⟨δ, hδ, C, _, α, hα, hbound⟩ := ODE.isExpStableOn_iff.mp
    (isExpStableOn_of_hasFDerivAt_hurwitz hpStar
      (hasFDerivAt_oscillatorField κ₁ κ₂ γ₁ γ₂ lam θ₁ θ₂ pStar)
      (oscillatorJacobian_trace_neg κ₁ κ₂ lam θ₁ θ₂ pStar hγ₁ hγ₂)
      (oscillatorJacobian_det_pos lam θ₁ θ₂ pStar hκ₁ hκ₂ hγ₁ hγ₂))
  refine ⟨δ, hδ, max C 1, le_max_right C 1, α, hα, fun p _ hp hp0 t ht ↦ ?_⟩
  have hsol : ODE.IsGlobalForwardODESol (oscillatorField κ₁ κ₂ γ₁ γ₂ lam θ₁ θ₂) univ (p 0) p :=
    ODE.isGlobalForwardODESol_iff.mpr ⟨rfl, fun _ _ ↦ trivial, hp⟩
  have hbd := hbound (p 0) (mem_univ _) (by simpa only [dist_eq_norm] using hp0) p hsol t ht
  rw [dist_eq_norm, dist_eq_norm] at hbd
  have hmul : C * ‖p 0 - pStar‖ * Real.exp (-α * t) ≤
      max C 1 * Real.exp (-α * t) * ‖p 0 - pStar‖ := by
    have hnonneg : 0 ≤ Real.exp (-α * t) * ‖p 0 - pStar‖ :=
      mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
    calc C * ‖p 0 - pStar‖ * Real.exp (-α * t)
        = C * (Real.exp (-α * t) * ‖p 0 - pStar‖) := by ring
      _ ≤ max C 1 * (Real.exp (-α * t) * ‖p 0 - pStar‖) :=
          mul_le_mul_of_nonneg_right (le_max_left C 1) hnonneg
      _ = max C 1 * Real.exp (-α * t) * ‖p 0 - pStar‖ := by ring
  exact hbd.trans hmul

/-- **Combined equilibrium existence, uniqueness, confinement, and local asymptotic stability**
for the two-gene logistic oscillator across all positive parameters. -/
theorem existsUnique_stable_oscillatorEquilibrium {κ₁ κ₂ γ₁ γ₂ lam : ℝ} (θ₁ θ₂ : ℝ)
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hlam : 0 < lam) :
    ∃ pStar : ℝ × ℝ,
      oscillatorField κ₁ κ₂ γ₁ γ₂ lam θ₁ θ₂ pStar = 0 ∧
      pStar.1 ∈ Ioo 0 (κ₁ / γ₁) ∧ pStar.2 ∈ Ioo 0 (κ₂ / γ₂) ∧
      ODE.IsAsympStableOn (oscillatorField κ₁ κ₂ γ₁ γ₂ lam θ₁ θ₂) univ pStar ∧
      ∀ q : ℝ × ℝ, oscillatorField κ₁ κ₂ γ₁ γ₂ lam θ₁ θ₂ q = 0 → q = pStar := by
  obtain ⟨pStar, hpStar, huniq⟩ := existsUnique_oscillatorEquilibrium θ₁ θ₂ hκ₁ hκ₂ hγ₁ hγ₂ hlam
  obtain ⟨hm1, hm2⟩ := oscillatorEquilibrium_mem_Ioo lam θ₁ θ₂ hκ₁ hκ₂ hγ₁ hγ₂ hpStar
  exact ⟨pStar, hpStar, hm1, hm2,
    isLocallyAsymptoticallyStable_oscillatorField lam θ₁ θ₂ hκ₁ hκ₂ hγ₁ hγ₂ hpStar, huniq⟩

/-- **Damped-oscillation stable focus regime**: when `tr(J)² < 4 det(J)`, the eigenvalues form a
complex conjugate pair `-(γ₁ + γ₂) / 2 ± i * freq` with negative real part and nonzero imaginary
part. -/
theorem oscillatorJacobian_stableFocus {κ₁ κ₂ γ₁ γ₂ : ℝ} (lam θ₁ θ₂ : ℝ) (p : ℝ × ℝ)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hdisc : (oscillatorJacobian κ₁ κ₂ γ₁ γ₂ lam θ₁ θ₂ p).trace ^ 2 <
      4 * (oscillatorJacobian κ₁ κ₂ γ₁ γ₂ lam θ₁ θ₂ p).det) :
    let J := oscillatorJacobian κ₁ κ₂ γ₁ γ₂ lam θ₁ θ₂ p
    let freq : ℝ := Real.sqrt (J.det - J.trace ^ 2 / 4)
    let μ₁ : ℂ := ⟨-(γ₁ + γ₂) / 2, freq⟩; let μ₂ : ℂ := ⟨-(γ₁ + γ₂) / 2, -freq⟩
    0 < freq ∧ μ₁.re < 0 ∧ μ₂.re < 0 ∧ μ₁.im ≠ 0 ∧ μ₂.im ≠ 0 ∧ μ₂ = starRingEnd ℂ μ₁ ∧
      ∀ μ : ℂ, (J.map Complex.ofReal).charpoly.eval μ = 0 ↔ μ = μ₁ ∨ μ = μ₂ := by
  have hsf := charpoly_finTwo_stableFocus
    (oscillatorJacobian_trace_neg κ₁ κ₂ lam θ₁ θ₂ p hγ₁ hγ₂) hdisc
  simpa only [oscillatorJacobian_trace] using hsf

/-- Constant negative planar divergence `-(γ₁ + γ₂)` of `oscillatorField`. -/
theorem oscillator_planarDivergence (κ₁ κ₂ γ₁ γ₂ lam θ₁ θ₂ x₁ x₂ : ℝ) :
    ODE.planarDivergence (fun u v ↦ (oscillatorField κ₁ κ₂ γ₁ γ₂ lam θ₁ θ₂ (u, v)).1)
      (fun u v ↦ (oscillatorField κ₁ κ₂ γ₁ γ₂ lam θ₁ θ₂ (u, v)).2) x₁ x₂ = -(γ₁ + γ₂) := by
  have hx : HasDerivAt (fun u ↦ (oscillatorField κ₁ κ₂ γ₁ γ₂ lam θ₁ θ₂ (u, x₂)).1) (-γ₁) x₁ := by
    simpa only [oscillatorField_apply] using
      ((hasDerivAt_const x₁ (κ₁ * logisticNeg θ₂ lam x₂)).fun_sub
        ((hasDerivAt_id' x₁).const_mul γ₁)).congr_deriv (by ring)
  have hy : HasDerivAt (fun v ↦ (oscillatorField κ₁ κ₂ γ₁ γ₂ lam θ₁ θ₂ (x₁, v)).2) (-γ₂) x₂ := by
    simpa only [oscillatorField_apply] using
      ((hasDerivAt_const x₂ (κ₂ * logisticPos θ₁ lam x₁)).fun_sub
        ((hasDerivAt_id' x₂).const_mul γ₂)).congr_deriv (by ring)
  rw [ODE.planarDivergence_eq_add hx hy]; ring

/-- **Bendixson non-existence of planar periodic orbits**: since the planar divergence is
`-(γ₁ + γ₂) < 0` everywhere on `ℝ²`, no simple closed periodic orbit exists. -/
theorem not_simpleClosed_orbit_oscillatorField {κ₁ κ₂ γ₁ γ₂ : ℝ} (lam θ₁ θ₂ : ℝ)
    (hγ : 0 < γ₁ + γ₂) {p : ℝ → ℝ × ℝ} {a b : ℝ} (hab : a < b)
    (hclosed : p a = p b) (hinj : InjOn p (Ico a b)) :
    ¬ (∀ t ∈ Icc a b, HasDerivAt p (oscillatorField κ₁ κ₂ γ₁ γ₂ lam θ₁ θ₂ (p t)) t) := by
  intro hp
  let X : ℂ → ℝ := fun w ↦ (oscillatorField κ₁ κ₂ γ₁ γ₂ lam θ₁ θ₂ (w.re, w.im)).1
  let Y : ℂ → ℝ := fun w ↦ (oscillatorField κ₁ κ₂ γ₁ γ₂ lam θ₁ θ₂ (w.re, w.im)).2
  have hX_cd : ContDiffOn ℝ 1 X univ := ((contDiff_const.mul ((contDiff_logisticNeg θ₂ lam).comp
    Complex.imCLM.contDiff)).sub (contDiff_const.mul Complex.reCLM.contDiff)).contDiffOn
  have hY_cd : ContDiffOn ℝ 1 Y univ := ((contDiff_const.mul ((contDiff_logisticPos θ₁ lam).comp
    Complex.reCLM.contDiff)).sub (contDiff_const.mul Complex.imCLM.contDiff)).contDiffOn
  have hdiv : ∀ w ∈ (univ : Set ℂ), fderiv ℝ X w 1 + fderiv ℝ Y w Complex.I < 0 := fun w _ ↦ by
    have hX_d : HasFDerivAt X ((κ₁ * (-lam * logisticNeg θ₂ lam w.im *
        (1 - logisticNeg θ₂ lam w.im))) • Complex.imCLM - γ₁ • Complex.reCLM) w :=
      ((((hasDerivAt_logisticNeg θ₂ lam w.im).hasFDerivAt.comp w
        Complex.imCLM.hasFDerivAt).const_mul κ₁).sub
        (Complex.reCLM.hasFDerivAt.const_mul γ₁)).congr_fderiv
        (ContinuousLinearMap.ext fun z ↦ by simp; ring)
    have hY_d : HasFDerivAt Y ((κ₂ * (lam * logisticPos θ₁ lam w.re *
        (1 - logisticPos θ₁ lam w.re))) • Complex.reCLM - γ₂ • Complex.imCLM) w :=
      ((((hasDerivAt_logisticPos θ₁ lam w.re).hasFDerivAt.comp w
        Complex.reCLM.hasFDerivAt).const_mul κ₂).sub
        (Complex.imCLM.hasFDerivAt.const_mul γ₂)).congr_fderiv
        (ContinuousLinearMap.ext fun z ↦ by simp; ring)
    rw [hX_d.fderiv, hY_d.fderiv]
    simp only [sub_apply, smul_apply, smul_eq_mul, Complex.imCLM_apply, Complex.one_im, mul_zero,
      Complex.reCLM_apply, Complex.one_re, mul_one, zero_sub, Complex.I_re, Complex.I_im]
    linarith
  have hderiv_comp : ∀ t ∈ Icc a b, HasDerivAt (fun s ↦ (p s).1) (X ⟨(p t).1, (p t).2⟩) t ∧
      HasDerivAt (fun s ↦ (p s).2) (Y ⟨(p t).1, (p t).2⟩) t := fun t ht ↦
    ⟨(ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hp t ht),
     (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hp t ht)⟩
  have hp_cont : ContinuousOn p (Icc a b) := fun t ht ↦ (hp t ht).continuousAt.continuousWithinAt
  have hpc_cont : ContinuousOn (fun t ↦ (⟨(p t).1, (p t).2⟩ : ℂ)) (Icc a b) := by
    refine ContinuousOn.congr (f := fun t ↦ ((p t).1 : ℂ) + ((p t).2 : ℂ) * Complex.I) ?_
      (fun t _ ↦ Complex.ext (by simp) (by simp))
    exact (Complex.continuous_ofReal.comp_continuousOn
      (continuous_fst.comp_continuousOn hp_cont)).add
      ((Complex.continuous_ofReal.comp_continuousOn
        (continuous_snd.comp_continuousOn hp_cont)).mul continuousOn_const)
  have hγ := ODE.absolutelyContinuousOnInterval_mk_complex_of_hasDerivAt hab.le hderiv_comp
    (hX_cd.continuousOn.comp hpc_cont fun _ _ ↦ mem_univ _)
    (hY_cd.continuousOn.comp hpc_cont fun _ _ ↦ mem_univ _)
  refine ODE.not_simpleClosed_tangent_of_div_neg isOpen_univ hX_cd hY_cd hdiv hab hγ
    (Complex.ext (congrArg Prod.fst hclosed) (congrArg Prod.snd hclosed))
    (fun s hs t ht heq ↦
      hinj hs ht (Prod.ext (congrArg Complex.re heq) (congrArg Complex.im heq)))
    (subset_univ _) ?_
  rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioo]
  refine Filter.Eventually.of_forall fun t ht ↦ ?_
  obtain ⟨hz, hm⟩ := hderiv_comp t (Ioo_subset_Icc_self ht)
  have hmk : HasDerivAt (fun s ↦ (⟨(p s).1, (p s).2⟩ : ℂ))
      ⟨X ⟨(p t).1, (p t).2⟩, Y ⟨(p t).1, (p t).2⟩⟩ t := by
    convert (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hz).fun_add
      ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hm).mul_const Complex.I) using 1
    · funext s; apply Complex.ext <;> simp
    · apply Complex.ext <;> simp
  rw [hmk.deriv]; ring

/-! ### 4. Global Asymptotic Stability via LaSalle Invariance -/

private lemma antideriv_nonneg {g : ℝ → ℝ} (hg_mono : StrictMono g) {a : ℝ} (ha : g a = 0)
    (x : ℝ) : 0 ≤ ∫ s in a..x, g s := by
  rcases le_total a x with hax | hxa
  · exact intervalIntegral.integral_nonneg hax fun s hs ↦ ha ▸ hg_mono.monotone hs.1
  · rw [intervalIntegral.integral_symm x a, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_nonneg hxa fun s hs ↦
      neg_nonneg.mpr (ha ▸ hg_mono.monotone hs.2)

private lemma antideriv_hasDerivAt {g : ℝ → ℝ} (hg : Continuous g) (a x : ℝ) :
    HasDerivAt (fun t ↦ ∫ s in a..t, g s) (g x) x :=
  intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable a x)
    (hg.stronglyMeasurableAtFilter MeasureTheory.volume (𝓝 x)) hg.continuousAt

private lemma antideriv_lower_bound {g : ℝ → ℝ} (hg : Continuous g) (hg_mono : StrictMono g)
    {a : ℝ} (ha : g a = 0) :
    ∃ c > (0 : ℝ), ∀ x : ℝ, c * (|x - a| - 1) ≤ ∫ s in a..x, g s := by
  set c : ℝ := min (g (a + 1)) (-g (a - 1))
  have hc_pos : 0 < c := lt_min (ha ▸ hg_mono (by linarith : a < a + 1))
    (neg_pos.mpr (ha ▸ hg_mono (by linarith : a - 1 < a)))
  refine ⟨c, hc_pos, fun x ↦ ?_⟩
  rcases le_or_gt (a + 1) x with hhi | hlt_hi
  · have hsplit : ∫ s in a..x, g s = (∫ s in a..(a + 1), g s) + ∫ s in (a + 1)..x, g s :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hg.intervalIntegrable a (a + 1)) (hg.intervalIntegrable (a + 1) x)).symm
    have h1 : 0 ≤ ∫ s in a..(a + 1), g s := antideriv_nonneg hg_mono ha (a + 1)
    have hmono : (∫ _ in (a + 1)..x, c) ≤ ∫ s in (a + 1)..x, g s :=
      intervalIntegral.integral_mono_on hhi (continuous_const.intervalIntegrable _ _)
        (hg.intervalIntegrable (a + 1) x) fun s hs ↦
          (min_le_left _ _).trans (hg_mono.monotone hs.1)
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hmono
    have habs : |x - a| - 1 = x - (a + 1) := by rw [abs_of_nonneg (by linarith)]; ring
    rw [hsplit, habs]; linarith
  · rcases le_or_gt x (a - 1) with hlo | hlt_lo
    · have hsymm : ∫ s in a..x, g s =
          (∫ s in x..(a - 1), -g s) + ∫ s in (a - 1)..a, -g s := by
        rw [intervalIntegral.integral_symm x a, ← intervalIntegral.integral_neg]
        exact (intervalIntegral.integral_add_adjacent_intervals
          (hg.neg.intervalIntegrable x (a - 1))
          (hg.neg.intervalIntegrable (a - 1) a)).symm
      have h1 : 0 ≤ ∫ s in (a - 1)..a, -g s :=
        intervalIntegral.integral_nonneg (by linarith : a - 1 ≤ a) fun s hs ↦
          neg_nonneg.mpr (ha ▸ hg_mono.monotone hs.2)
      have hmono : (∫ _ in x..(a - 1), c) ≤ ∫ s in x..(a - 1), -g s :=
        intervalIntegral.integral_mono_on hlo (continuous_const.intervalIntegrable _ _)
          (hg.neg.intervalIntegrable x (a - 1)) fun s hs ↦
            (min_le_right _ _).trans (neg_le_neg (hg_mono.monotone hs.2))
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hmono
      have habs : |x - a| - 1 = a - 1 - x := by rw [abs_of_nonpos (by linarith)]; ring
      rw [hsymm, habs]; linarith
    · have habs : |x - a| - 1 ≤ 0 := by rw [sub_nonpos, abs_le]; constructor <;> linarith
      exact (mul_nonpos_of_nonneg_of_nonpos hc_pos.le habs).trans (antideriv_nonneg hg_mono ha x)

private lemma strictMono_zero_mul_nonneg {g : ℝ → ℝ} (hg : StrictMono g) {a : ℝ} (ha : g a = 0)
    (x : ℝ) : 0 ≤ (x - a) * g x := by
  rcases le_total a x with hax | hxa
  · exact mul_nonneg (sub_nonneg.mpr hax) (ha ▸ hg.monotone hax)
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hxa) (ha ▸ hg.monotone hxa)

private lemma strictMono_zero_mul_eq_zero {g : ℝ → ℝ} (hg : StrictMono g) {a x : ℝ}
    (ha : g a = 0) (hx : (x - a) * g x = 0) : x = a := by
  rcases mul_eq_zero.mp hx with h1 | h2
  · exact sub_eq_zero.mp h1
  · exact hg.injective (h2.trans ha.symm)

/-- **Global asymptotic stability on `ℝ²`**: for `κ₁, κ₂, γ₁, γ₂, λ > 0` and `θ₁, θ₂ : ℝ`, the
unique equilibrium `pStar` of `oscillatorField` is globally asymptotically stable on `Set.univ`, via
an integral Lyapunov function and LaSalle's principle (`ODE.tendsto_of_lasalle_of_isBounded`). -/
theorem isGloballyAsymptoticallyStableIn_oscillatorField {κ₁ κ₂ γ₁ γ₂ lam : ℝ} (θ₁ θ₂ : ℝ)
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hlam : 0 < lam)
    {pStar : ℝ × ℝ} (hpStar : oscillatorField κ₁ κ₂ γ₁ γ₂ lam θ₁ θ₂ pStar = 0) :
    IsGloballyAsymptoticallyStableIn (oscillatorField κ₁ κ₂ γ₁ γ₂ lam θ₁ θ₂) univ pStar := by
  let f := oscillatorField κ₁ κ₂ γ₁ γ₂ lam θ₁ θ₂
  let g₁ : ℝ → ℝ := fun s ↦ logisticPos θ₁ lam s - logisticPos θ₁ lam pStar.1
  let g₂ : ℝ → ℝ := fun u ↦ logisticNeg θ₂ lam pStar.2 - logisticNeg θ₂ lam u
  let Φ₁ : ℝ → ℝ := fun x ↦ ∫ s in pStar.1..x, g₁ s
  let Φ₂ : ℝ → ℝ := fun y ↦ ∫ u in pStar.2..y, g₂ u
  let V : ℝ × ℝ → ℝ := fun y ↦ κ₂ * Φ₁ y.1 + κ₁ * Φ₂ y.2
  let W : ℝ × ℝ → ℝ := fun y ↦
    (κ₂ * γ₁) * ((y.1 - pStar.1) * g₁ y.1) + (κ₁ * γ₂) * ((y.2 - pStar.2) * g₂ y.2)
  have hf_cont : Continuous f := (lipschitzWith_oscillatorField κ₁ κ₂ γ₁ γ₂ lam θ₁ θ₂).continuous
  have hg₁_cont : Continuous g₁ :=
    (differentiable_logisticPos θ₁ lam).continuous.sub continuous_const
  have hg₂_cont : Continuous g₂ :=
    continuous_const.sub (differentiable_logisticNeg θ₂ lam).continuous
  have hg₁_mono : StrictMono g₁ := fun _ _ h ↦ sub_lt_sub_right (logisticPos_strictMono hlam h) _
  have hg₂_mono : StrictMono g₂ := fun _ _ h ↦ sub_lt_sub_left (logisticNeg_strictAnti hlam h) _
  have hg₁_0 : g₁ pStar.1 = 0 := sub_self _; have hg₂_0 : g₂ pStar.2 = 0 := sub_self _
  have hpStar1 : κ₁ * logisticNeg θ₂ lam pStar.2 = γ₁ * pStar.1 := sub_eq_zero.mp
    (by simpa only [oscillatorField_apply, Prod.fst_zero] using congrArg Prod.fst hpStar)
  have hpStar2 : κ₂ * logisticPos θ₁ lam pStar.1 = γ₂ * pStar.2 := sub_eq_zero.mp
    (by simpa only [oscillatorField_apply, Prod.snd_zero] using congrArg Prod.snd hpStar)
  have hΦ₁_cont : Continuous Φ₁ :=
    continuous_iff_continuousAt.mpr fun x ↦ (antideriv_hasDerivAt hg₁_cont pStar.1 x).continuousAt
  have hΦ₂_cont : Continuous Φ₂ :=
    continuous_iff_continuousAt.mpr fun y ↦ (antideriv_hasDerivAt hg₂_cont pStar.2 y).continuousAt
  have hV_cont : Continuous V :=
    (continuous_const.mul (hΦ₁_cont.comp continuous_fst)).add
      (continuous_const.mul (hΦ₂_cont.comp continuous_snd))
  have hW_cont : Continuous W :=
    (continuous_const.mul ((continuous_fst.sub continuous_const).mul
      (hg₁_cont.comp continuous_fst))).add
      (continuous_const.mul ((continuous_snd.sub continuous_const).mul
        (hg₂_cont.comp continuous_snd)))
  have hW_nonneg : ∀ y : ℝ × ℝ, 0 ≤ W y := fun y ↦ by
    have h1 := mul_nonneg (mul_pos hκ₂ hγ₁).le (strictMono_zero_mul_nonneg hg₁_mono hg₁_0 y.1)
    have h2 := mul_nonneg (mul_pos hκ₁ hγ₂).le (strictMono_zero_mul_nonneg hg₂_mono hg₂_0 y.2)
    dsimp only [W]; linarith
  have hW_zero : ∀ y : ℝ × ℝ, W y = 0 → y = pStar := fun y hy ↦ by
    have h1 := mul_nonneg (mul_pos hκ₂ hγ₁).le (strictMono_zero_mul_nonneg hg₁_mono hg₁_0 y.1)
    have h2 := mul_nonneg (mul_pos hκ₁ hγ₂).le (strictMono_zero_mul_nonneg hg₂_mono hg₂_0 y.2)
    dsimp only [W] at hy
    exact Prod.ext
      (strictMono_zero_mul_eq_zero hg₁_mono hg₁_0 ((mul_eq_zero.mp (by
        linarith : (κ₂ * γ₁) * ((y.1 - pStar.1) * g₁ y.1) = 0)).resolve_left
          (mul_pos hκ₂ hγ₁).ne'))
      (strictMono_zero_mul_eq_zero hg₂_mono hg₂_0 ((mul_eq_zero.mp (by
        linarith : (κ₁ * γ₂) * ((y.2 - pStar.2) * g₂ y.2) = 0)).resolve_left
          (mul_pos hκ₁ hγ₂).ne'))
  obtain ⟨c₁, hc₁, hΦ₁_lb⟩ := antideriv_lower_bound hg₁_cont hg₁_mono hg₁_0
  obtain ⟨c₂, hc₂, hΦ₂_lb⟩ := antideriv_lower_bound hg₂_cont hg₂_mono hg₂_0
  refine ⟨mem_univ pStar, isLyapunovStable_of_hasFDerivAt_hurwitz hpStar
    (hasFDerivAt_oscillatorField κ₁ κ₂ γ₁ γ₂ lam θ₁ θ₂ pStar)
    (oscillatorJacobian_trace_neg κ₁ κ₂ lam θ₁ θ₂ pStar hγ₁ hγ₂)
    (oscillatorJacobian_det_pos lam θ₁ θ₂ pStar hκ₁ hκ₂ hγ₁ hγ₂), fun p hp _ ↦ ?_⟩
  let q : ℝ → ℝ × ℝ := fun t ↦ p (t + 1)
  have hq_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt q (f (q t)) t := fun t ht ↦ by
    simpa only [Function.comp_def, one_smul] using
      (hp.hasDerivAt (show (0 : ℝ) < t + 1 by linarith)).scomp t ((hasDerivAt_id' t).add_const 1)
  have hbdd : Bornology.IsBounded {y : ℝ × ℝ | V y ≤ V (q 0)} := by
    refine isBounded_iff_forall_norm_le.mpr ⟨max (|pStar.1| + V (q 0) / (κ₂ * c₁) + 1)
      (|pStar.2| + V (q 0) / (κ₁ * c₂) + 1), fun y hy ↦ ?_⟩
    have hy' : κ₂ * Φ₁ y.1 + κ₁ * Φ₂ y.2 ≤ V (q 0) := hy
    have hΦ₁_nn : 0 ≤ Φ₁ y.1 := antideriv_nonneg hg₁_mono hg₁_0 y.1
    have hΦ₂_nn : 0 ≤ Φ₂ y.2 := antideriv_nonneg hg₂_mono hg₂_0 y.2
    have hΦ₁_lb' : c₁ * (|y.1 - pStar.1| - 1) ≤ Φ₁ y.1 := hΦ₁_lb y.1
    have hΦ₂_lb' : c₂ * (|y.2 - pStar.2| - 1) ≤ Φ₂ y.2 := hΦ₂_lb y.2
    have hd₁ : |y.1 - pStar.1| - 1 ≤ V (q 0) / (κ₂ * c₁) := by
      rw [le_div_iff₀' (mul_pos hκ₂ hc₁), mul_assoc]
      exact (mul_le_mul_of_nonneg_left hΦ₁_lb' hκ₂.le).trans (by
        linarith [mul_nonneg hκ₁.le hΦ₂_nn])
    have hd₂ : |y.2 - pStar.2| - 1 ≤ V (q 0) / (κ₁ * c₂) := by
      rw [le_div_iff₀' (mul_pos hκ₁ hc₂), mul_assoc]
      exact (mul_le_mul_of_nonneg_left hΦ₂_lb' hκ₁.le).trans (by
        linarith [mul_nonneg hκ₂.le hΦ₁_nn])
    have hy₁ : |y.1| ≤ |pStar.1| + V (q 0) / (κ₂ * c₁) + 1 := by
      rw [← sub_add_cancel y.1 pStar.1]; exact (abs_add_le _ _).trans (by linarith)
    have hy₂ : |y.2| ≤ |pStar.2| + V (q 0) / (κ₁ * c₂) + 1 := by
      rw [← sub_add_cancel y.2 pStar.2]; exact (abs_add_le _ _).trans (by linarith)
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff]
    exact ⟨hy₁.trans (le_max_left _ _), hy₂.trans (le_max_right _ _)⟩
  have hVd : ∀ t ≥ (0 : ℝ), HasDerivWithinAt (V ∘ q) (-W (q t)) (Ici t) t := fun t ht ↦ by
    have hΦ1_t : HasDerivAt (fun r ↦ Φ₁ (q r).1) (g₁ (q t).1 * (f (q t)).1) t := by
      change HasDerivAt (Φ₁ ∘ fun r ↦ (q r).1) (g₁ (q t).1 * (f (q t)).1) t
      exact (antideriv_hasDerivAt hg₁_cont pStar.1 (q t).1).comp t
        (show HasDerivAt (fun r ↦ (q r).1) (f (q t)).1 t from
          (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hq_deriv t ht))
    have hΦ2_t : HasDerivAt (fun r ↦ Φ₂ (q r).2) (g₂ (q t).2 * (f (q t)).2) t := by
      change HasDerivAt (Φ₂ ∘ fun r ↦ (q r).2) (g₂ (q t).2 * (f (q t)).2) t
      exact (antideriv_hasDerivAt hg₂_cont pStar.2 (q t).2).comp t
        (show HasDerivAt (fun r ↦ (q r).2) (f (q t)).2 t from
          (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hq_deriv t ht))
    have hV_t : HasDerivAt (V ∘ q)
        (κ₂ * (g₁ (q t).1 * (f (q t)).1) + κ₁ * (g₂ (q t).2 * (f (q t)).2)) t :=
      (hΦ1_t.const_mul κ₂).add (hΦ2_t.const_mul κ₁)
    refine (hV_t.congr_deriv ?_).hasDerivWithinAt
    have hf1 : (f (q t)).1 = -κ₁ * g₂ (q t).2 - γ₁ * ((q t).1 - pStar.1) := by
      dsimp only [f, g₂]; rw [oscillatorField_apply]; linarith [hpStar1]
    have hf2 : (f (q t)).2 = κ₂ * g₁ (q t).1 - γ₂ * ((q t).2 - pStar.2) := by
      dsimp only [f, g₁]; rw [oscillatorField_apply]; linarith [hpStar2]
    rw [hf1, hf2]; dsimp only [W]; ring
  have hq_lim : Tendsto q atTop (𝓝 pStar) :=
    ODE.tendsto_of_lasalle_of_isBounded (V := V) (W := W) (vd := fun t ↦ -W (q t)) (eqPt := pStar)
      hf_cont hq_deriv hV_cont hbdd hW_cont hW_nonneg hVd (fun _ _ ↦ le_rfl)
      fun z _ hz_in t ht ↦ hW_zero (z t) (hz_in t ht).2
  rw [Metric.tendsto_atTop] at hq_lim ⊢
  intro ε hε; obtain ⟨T, hT⟩ := hq_lim ε hε
  exact ⟨T + 1, fun t ht ↦ by simpa only [q, sub_add_cancel] using hT (t - 1) (by linarith)⟩

/-- **Global equilibrium existence, uniqueness, confinement, global asymptotic stability, and
absence of periodic orbits** for the two-gene logistic oscillator across all positive parameters. -/
theorem existsUnique_globallyStable_oscillatorEquilibrium {κ₁ κ₂ γ₁ γ₂ lam : ℝ} (θ₁ θ₂ : ℝ)
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hlam : 0 < lam) :
    ∃ pStar : ℝ × ℝ,
      oscillatorField κ₁ κ₂ γ₁ γ₂ lam θ₁ θ₂ pStar = 0 ∧
      pStar.1 ∈ Ioo 0 (κ₁ / γ₁) ∧ pStar.2 ∈ Ioo 0 (κ₂ / γ₂) ∧
      IsGloballyAsymptoticallyStableIn (oscillatorField κ₁ κ₂ γ₁ γ₂ lam θ₁ θ₂) univ pStar ∧
      (∀ q : ℝ × ℝ, oscillatorField κ₁ κ₂ γ₁ γ₂ lam θ₁ θ₂ q = 0 → q = pStar) ∧
      (∀ (p : ℝ → ℝ × ℝ) (a b : ℝ), a < b → p a = p b → InjOn p (Ico a b) →
        ¬ ∀ t ∈ Icc a b,
          HasDerivAt p (oscillatorField κ₁ κ₂ γ₁ γ₂ lam θ₁ θ₂ (p t)) t) := by
  obtain ⟨pStar, hpStar, huniq⟩ := existsUnique_oscillatorEquilibrium θ₁ θ₂ hκ₁ hκ₂ hγ₁ hγ₂ hlam
  obtain ⟨hm1, hm2⟩ := oscillatorEquilibrium_mem_Ioo lam θ₁ θ₂ hκ₁ hκ₂ hγ₁ hγ₂ hpStar
  exact ⟨pStar, hpStar, hm1, hm2,
    isGloballyAsymptoticallyStableIn_oscillatorField θ₁ θ₂ hκ₁ hκ₂ hγ₁ hγ₂ hlam hpStar, huniq,
    fun _ _ _ hab hclosed hinj ↦
      not_simpleClosed_orbit_oscillatorField lam θ₁ θ₂ (add_pos hγ₁ hγ₂) hab hclosed hinj⟩

/-! ### 5. Low-Expression Basal Trap Contrast -/

/-- **Hill-oscillator basal activation collapse at `x₁ = 0`**: when `n > 0`, `h⁺(0) = 0`, so the
drift of gene 2 is `-γ₂ * x₂ ≤ 0` for `x₂ ≥ 0, γ₂ ≥ 0`. -/
theorem oscillatorHillField_snd_at_zero (κ₁ κ₂ γ₁ γ₂ : ℝ) {n θ₁ θ₂ x₂ : ℝ}
    (hn : 0 < n) (hγ₂ : 0 ≤ γ₂) (hx₂ : 0 ≤ x₂) :
    (oscillatorHillField κ₁ κ₂ γ₁ γ₂ n θ₁ θ₂ (0, x₂)).2 = -γ₂ * x₂ ∧
      (oscillatorHillField κ₁ κ₂ γ₁ γ₂ n θ₁ θ₂ (0, x₂)).2 ≤ 0 := by
  have heq : (oscillatorHillField κ₁ κ₂ γ₁ γ₂ n θ₁ θ₂ (0, x₂)).2 = -γ₂ * x₂ := by
    simp [hillPos_zero θ₁ hn]
  exact ⟨heq, heq.symm ▸ (neg_mul γ₂ x₂).symm ▸ neg_nonpos.mpr (mul_nonneg hγ₂ hx₂)⟩

/-- **Logistic-oscillator strictly positive basal production**: for `κ₁, κ₂ > 0` and every `p`,
both production rates remain strictly positive; at `x₁ = 0`, gene 2 retains
`κ₂ * (1 + exp (λ θ₁))⁻¹ > 0`. -/
theorem oscillatorField_prod_pos {κ₁ κ₂ : ℝ} (lam θ₁ θ₂ : ℝ) (p : ℝ × ℝ)
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) :
    0 < κ₁ * logisticNeg θ₂ lam p.2 ∧ 0 < κ₂ * logisticPos θ₁ lam p.1 ∧
      κ₂ * logisticPos θ₁ lam 0 = κ₂ * (1 + Real.exp (lam * θ₁))⁻¹ ∧
      0 < κ₂ * (1 + Real.exp (lam * θ₁))⁻¹ :=
  ⟨mul_pos hκ₁ (logisticNeg_pos _ _ _), mul_pos hκ₂ (logisticPos_pos _ _ _),
    by rw [logisticPos_zero], mul_pos hκ₂ (inv_pos.mpr (by positivity))⟩

/-- Active witness on strong-degradation oscillator parameters:
`κ₁ = κ₂ = 0.5`, `γ₁ = 8`, `γ₂ = 5`, `λ = n = 3`, `θ₁ = θ₂ = 1`. -/
theorem example_oscillator_basal_contrast :
    (oscillatorHillField (1 / 2) (1 / 2) 8 5 3 1 1 (0, 0)).2 = 0 ∧
    0 < (oscillatorField (1 / 2) (1 / 2) 8 5 3 1 1 (0, 0)).2 ∧
    ∃! pStar : ℝ × ℝ, oscillatorField (1 / 2) (1 / 2) 8 5 3 1 1 pStar = 0 ∧
      ODE.IsAsympStableOn (oscillatorField (1 / 2) (1 / 2) 8 5 3 1 1) univ pStar := by
  refine ⟨by simp [hillPos_zero (1 : ℝ) (by norm_num : (0 : ℝ) < 3)], ?_, ?_⟩
  · rw [oscillatorField_apply, logisticPos_zero]; norm_num; positivity
  · obtain ⟨pStar, hpStar, _, _, hstab, huniq⟩ := existsUnique_stable_oscillatorEquilibrium
      (κ₁ := 1 / 2) (κ₂ := 1 / 2) (γ₁ := 8) (γ₂ := 5) (lam := 3) 1 1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact ⟨pStar, ⟨hpStar, hstab⟩, fun q ⟨hq, _⟩ ↦ huniq q hq⟩

/-- Parameter-free standard logistic oscillator form written directly with `Real.sigmoid`. -/
theorem oscillatorField_standard_form (κ₁ κ₂ γ₁ γ₂ lam θ₁ θ₂ : ℝ) (p : ℝ × ℝ) :
    oscillatorField κ₁ κ₂ γ₁ γ₂ lam θ₁ θ₂ p =
      (κ₁ * Real.sigmoid (lam * (θ₂ - p.2)) - γ₁ * p.1,
        κ₂ * Real.sigmoid (lam * (p.1 - θ₁)) - γ₂ * p.2) := by
  rw [oscillatorField_apply, logisticNeg_def, logisticPos_def]

/-- Quantitative Hill shutdown rate near `(0.02, 0.02)` for strong degradation
(`γ₂ = 5`, `κ₂ = 0.5`, `n = 3`, `θ₁ = θ₂ = 1`). -/
theorem example_oscillator_hill_shutdown_rate :
    (0.5 : ℝ) * hillPos 1 3 0.02 < 5e-6 ∧
      (oscillatorHillField (1 / 2) (1 / 2) 8 5 3 1 1 (0.02, 0.02)).2 < -0.099 := by
  have hr : (0.02 : ℝ) ^ (3 : ℝ) = (0.02 : ℝ) ^ (3 : ℕ) := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h1 : (1 : ℝ) ^ (3 : ℝ) = 1 := Real.one_rpow 3
  simp only [oscillatorHillField_apply, hillPos_def]
  rw [hr, h1]
  constructor <;> norm_num

end Papers.arxiv_2605_01056
