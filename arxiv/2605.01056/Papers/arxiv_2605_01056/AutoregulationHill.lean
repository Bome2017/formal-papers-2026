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

import PaperLib.Analysis.ODE.LyapunovComparison

/-!
# Positive Autoregulation: Planar Fields, Nullclines, and Hill Trapping

Formalizes the positive autoregulation ODE models (`autoregLogisticField`, `autoregHillField`),
feedback loop gain (`autoregGain`), global existence and uniqueness, box invariance, positivity,
steady-state nullclines, and the complete Hill bistability and low-expression trapping analysis
from Section 3.2 (`ex:positive_autoregulation`) of `arXiv:2605.01056v2`.

## Main declarations

- `autoregLogisticField`, `autoregHillField`, `autoregGain`,
  `existsUnique_globalForwardODESol_autoregLogisticField`, `autoregLogisticField_invariant_box`,
  `autoregLogisticField_pos_of_nonneg`: positive autoregulation models, loop gain, global flow,
  invariant box `[0, k_m / k_dm] × [0, α]`, and strict positivity for `t > 0`.
- `isLocallyAsymptoticallyStable_autoregHill_zero`, `hillCritAlpha`, `hill_tangency_iff`,
  `exists_three_hillFixedPoints`, `example_hill_separatrix_and_high_root`: Hill origin stability
  for all `α > 0`, tangency bifurcation, bistability, and separatrix/high-root bounds.
- `autoregHill_at_zero_protein_decay`, `autoregHill_linearApprox_sol`,
  `autoregHill_table_trapping_from_low_init`, `exists_autoregHill_table_sol_from_low_init`,
  `example_autoregHill_table_trapping_witness`: exact zero-protein decay, explicit linear
  approximation, nonlinear trapping from `(0.01, 0.01)`, and joint trajectory existence witness.

## Source correspondence

- `paper2.tex`:
  - `ex:positive_autoregulation` (`eq:autoreg_logistic`, `eq:autoreg_hill`, `tab:parameters`,
    `eq:fixedpoint`, `eq:tangency_hill`, `eq:alpha_crit_hill`, `eq:hill_explicit`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_01056

open Filter Function Matrix Metric Set Topology
open scoped NNReal Topology

/-! ### 1. Autoregulation Vector Fields, Loop Gain, Global Flow, Invariance, and Nullclines -/

/-- Planar logistic positive-autoregulation vector field, where `p.1` is mRNA concentration `m`
and `p.2` is protein concentration `x`. -/
noncomputable def autoregLogisticField (km kdm kp kdp lam theta : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (km * logisticPos theta lam p.2 - kdm * p.1, kp * p.1 - kdp * p.2)

theorem autoregLogisticField_def (km kdm kp kdp lam theta : ℝ) :
    autoregLogisticField km kdm kp kdp lam theta =
      fun p ↦ (km * logisticPos theta lam p.2 - kdm * p.1, kp * p.1 - kdp * p.2) := by rfl

@[simp]
theorem autoregLogisticField_apply (km kdm kp kdp lam theta : ℝ) (p : ℝ × ℝ) :
    autoregLogisticField km kdm kp kdp lam theta p =
      (km * logisticPos theta lam p.2 - kdm * p.1, kp * p.1 - kdp * p.2) := by rfl

/-- Planar Hill positive-autoregulation vector field, where `p.1` is mRNA concentration `m`
and `p.2` is protein concentration `x`. -/
noncomputable def autoregHillField (km kdm kp kdp n c : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (km * hillPos c n p.2 - kdm * p.1, kp * p.1 - kdp * p.2)

theorem autoregHillField_def (km kdm kp kdp n c : ℝ) :
    autoregHillField km kdm kp kdp n c =
      fun p ↦ (km * hillPos c n p.2 - kdm * p.1, kp * p.1 - kdp * p.2) := by rfl

@[simp]
theorem autoregHillField_apply (km kdm kp kdp n c : ℝ) (p : ℝ × ℝ) :
    autoregHillField km kdm kp kdp n c p =
      (km * hillPos c n p.2 - kdm * p.1, kp * p.1 - kdp * p.2) := by rfl

/-- Overall feedback loop gain `α = (k_m * k_p) / (k_dm * k_dp)`. -/
noncomputable def autoregGain (km kdm kp kdp : ℝ) : ℝ :=
  (km * kp) / (kdm * kdp)

theorem autoregGain_def (km kdm kp kdp : ℝ) :
    autoregGain km kdm kp kdp = (km * kp) / (kdm * kdp) := by rfl

theorem autoregGain_eq_mul_div (km kdm kp kdp : ℝ) :
    autoregGain km kdm kp kdp = (km / kdm) * (kp / kdp) := by
  rw [autoregGain_def, div_mul_div_comm]

/-- Loop-gain evaluation `α = 600` for the biophysical parameters
`k_m = 0.003, k_dm = 0.001, k_p = 0.002, k_dp = 0.00001`. -/
theorem autoregGain_table_eq :
    autoregGain 0.003 0.001 0.002 0.00001 = 600 := by
  rw [autoregGain_def]; norm_num

/-- Global Lipschitz continuity of `autoregLogisticField` on `ℝ × ℝ`. -/
theorem lipschitzWith_autoregLogisticField (km kdm kp kdp lam theta : ℝ) :
    LipschitzWith (max (‖km‖₊ * (‖lam‖₊ / 4) + ‖kdm‖₊) (‖kp‖₊ + ‖kdp‖₊))
      (autoregLogisticField km kdm kp kdp lam theta) := by
  refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
  have hdp1 : |p.1 - q.1| ≤ dist p q := by rw [← Real.dist_eq, Prod.dist_eq]; exact le_max_left _ _
  have hdp2 : |p.2 - q.2| ≤ dist p q := by
    rw [← Real.dist_eq, Prod.dist_eq]; exact le_max_right _ _
  have hlog : |logisticPos theta lam p.2 - logisticPos theta lam q.2| ≤
      (|lam| / 4) * dist p q := by
    have h := (lipschitzWith_logisticPos theta lam).dist_le_mul p.2 q.2
    rw [Real.dist_eq, NNReal.coe_div, coe_nnNorm, Real.norm_eq_abs, NNReal.coe_ofNat] at h
    exact h.trans (mul_le_mul_of_nonneg_left hdp2 (by positivity))
  have h1 : |(km * logisticPos theta lam p.2 - kdm * p.1) -
      (km * logisticPos theta lam q.2 - kdm * q.1)| ≤
      (|km| * (|lam| / 4) + |kdm|) * dist p q := by
    rw [show (km * logisticPos theta lam p.2 - kdm * p.1) -
        (km * logisticPos theta lam q.2 - kdm * q.1) =
        km * (logisticPos theta lam p.2 - logisticPos theta lam q.2) - kdm * (p.1 - q.1) by ring]
    refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_mul]
    nlinarith [mul_le_mul_of_nonneg_left hlog (abs_nonneg km),
      mul_le_mul_of_nonneg_left hdp1 (abs_nonneg kdm)]
  have h2 : |(kp * p.1 - kdp * p.2) - (kp * q.1 - kdp * q.2)| ≤ (|kp| + |kdp|) * dist p q := by
    rw [show (kp * p.1 - kdp * p.2) - (kp * q.1 - kdp * q.2) =
        kp * (p.1 - q.1) - kdp * (p.2 - q.2) by ring]
    refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_mul]
    nlinarith [mul_le_mul_of_nonneg_left hdp1 (abs_nonneg kp),
      mul_le_mul_of_nonneg_left hdp2 (abs_nonneg kdp)]
  rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq]
  simp only [autoregLogisticField_apply, NNReal.coe_max, NNReal.coe_add, NNReal.coe_mul,
    NNReal.coe_div, coe_nnNorm, Real.norm_eq_abs, NNReal.coe_ofNat]
  exact ⟨h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg),
    h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)⟩

/-- Global `C^m` smoothness (`C^∞` for `m = ⊤`) of `autoregLogisticField`. -/
theorem contDiff_autoregLogisticField (km kdm kp kdp lam theta : ℝ) {m : WithTop ℕ∞} :
    ContDiff ℝ m (autoregLogisticField km kdm kp kdp lam theta) := by
  rw [autoregLogisticField_def]
  exact ((contDiff_const.mul ((contDiff_logisticPos theta lam).comp contDiff_snd)).sub
    (contDiff_const.mul contDiff_fst)).prodMk
    ((contDiff_const.mul contDiff_fst).sub (contDiff_const.mul contDiff_snd))

/-- Global existence and uniqueness of forward ODE trajectories for `autoregLogisticField`. -/
theorem existsUnique_globalForwardODESol_autoregLogisticField (km kdm kp kdp lam theta : ℝ)
    (p₀ : ℝ × ℝ) :
    ∃ p : ℝ → ℝ × ℝ,
      ODE.IsGlobalForwardODESol (autoregLogisticField km kdm kp kdp lam theta) univ p₀ p ∧
        ∀ q : ℝ → ℝ × ℝ,
          ODE.IsGlobalForwardODESol (autoregLogisticField km kdm kp kdp lam theta) univ p₀ q →
          EqOn q p (Ici 0) := by
  let L : ℝ≥0 := max (‖km‖₊ * (‖lam‖₊ / 4) + ‖kdm‖₊) (‖kp‖₊ + ‖kdp‖₊)
  have hlip := lipschitzWith_autoregLogisticField km kdm kp kdp lam theta
  obtain ⟨p, hp, huniq⟩ := ODE.existsUnique_isGlobalODESolutionIci
    (f := fun _ ↦ autoregLogisticField km kdm kp kdp lam theta) (L := fun _ ↦ (L : ℝ))
    continuousOn_const (fun _ ↦ continuousOn_const)
    (fun _ _ u v ↦ by simpa [L, dist_eq_norm] using hlip.dist_le_mul u v) p₀
  exact ⟨p, ODE.isGlobalForwardODESol_univ_iff.mpr hp,
    fun q hq ↦ huniq q (ODE.isGlobalForwardODESol_univ_iff.mp hq)⟩

theorem autoregLogistic_fst_deriv {km kdm kp kdp lam theta : ℝ} {p : ℝ → ℝ × ℝ}
    (hp : ODE.IsGlobalForwardODESol (autoregLogisticField km kdm kp kdp lam theta) univ (p 0) p)
    {s : ℝ} (hs : s ∈ Ici (0 : ℝ)) : HasDerivWithinAt (fun r ↦ (p r).1)
      (km * logisticPos theta lam (p s).2 - kdm * (p s).1) (Ici s) s := by
  simpa only [Function.comp_def, autoregLogisticField_apply, ContinuousLinearMap.coe_fst'] using
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s
      (hp.hasDerivWithinAt_Ici hs)

theorem autoregLogistic_snd_deriv {km kdm kp kdp lam theta : ℝ} {p : ℝ → ℝ × ℝ}
    (hp : ODE.IsGlobalForwardODESol (autoregLogisticField km kdm kp kdp lam theta) univ (p 0) p)
    {s : ℝ} (hs : s ∈ Ici (0 : ℝ)) : HasDerivWithinAt (fun r ↦ (p r).2)
      (kp * (p s).1 - kdp * (p s).2) (Ici s) s := by
  simpa only [Function.comp_def, autoregLogisticField_apply, ContinuousLinearMap.coe_snd'] using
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
    (hg_cont : ContinuousOn g (Ici 0)) {t : ℝ} (ht : 0 < t)
    (hg_pos : ∀ s ∈ Icc 0 (t + 1), 0 < g s) (hx0 : 0 ≤ x 0) : 0 < x t := by
  obtain ⟨s₀, hs₀_mem, hs₀⟩ := isCompact_Icc.exists_isMinOn ⟨0, le_rfl, by linarith⟩
    (hg_cont.mono (Icc_subset_Ici_self : Icc 0 (t + 1) ⊆ Ici 0))
  set δ : ℝ := g s₀; have hδ : 0 < δ := hg_pos s₀ hs₀_mem
  have hneg := ODE.le_affine_exp_of_hasDerivWithinAt_le_Ico_zero (T := t + 1) (c := -(κ * δ)) hγ
    (hx_cont.neg.mono Ico_subset_Ici_self) (fun s hs ↦ (hx_deriv s hs.1).neg) (fun s hs ↦ by
      have := mul_le_mul_of_nonneg_left (hs₀ ⟨hs.1, hs.2.le⟩) hκ.le
      simp only [Pi.neg_apply]; linarith) ⟨ht.le, lt_add_one t⟩
  have hterm : 0 < (κ * δ / γ) * (1 - Real.exp (-γ * t)) :=
    mul_pos (div_pos (mul_pos hκ hδ) hγ) (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith)))
  have h0 : 0 ≤ x 0 * Real.exp (-γ * t) := mul_nonneg hx0 (Real.exp_pos _).le
  simp only [Pi.neg_apply, neg_div] at hneg; linarith

/-- **Positive invariance of `[0, k_m / k_dm] × [0, α]`** for `autoregLogisticField`. -/
theorem autoregLogisticField_invariant_box {km kdm kp kdp : ℝ} (lam theta : ℝ)
    (hkm : 0 < km) (hkdm : 0 < kdm) (hkp : 0 < kp) (hkdp : 0 < kdp) :
    ODE.IsForwardInvariant (autoregLogisticField km kdm kp kdp lam theta)
      (Icc 0 (km / kdm) ×ˢ Icc 0 (autoregGain km kdm kp kdp)) := fun _ hp0 p hp t ht ↦ by
  have hp' : ODE.IsGlobalForwardODESol (autoregLogisticField km kdm kp kdp lam theta)
      univ (p 0) p := hp.apply_zero.symm ▸ hp
  have hp0' : p 0 ∈ Icc 0 (km / kdm) ×ˢ Icc 0 (autoregGain km kdm kp kdp) :=
    hp.apply_zero.symm ▸ hp0
  have hm : ∀ s ≥ 0, (p s).1 ∈ Icc 0 (km / kdm) := fun s hs ↦
    scalar_box_invariant hkm hkdm (continuous_fst.comp_continuousOn hp'.continuousOn)
      (fun _ hr ↦ autoregLogistic_fst_deriv hp' hr)
      (fun _ _ ↦ ⟨logisticPos_nonneg _ _ _, logisticPos_le_one _ _ _⟩) hp0'.1 hs
  have hgain : kp * (km / kdm) / kdp = autoregGain km kdm kp kdp := by
    rw [autoregGain_eq_mul_div]; ring
  have hx := scalar_box_invariant (g := fun s ↦ (p s).1 / (km / kdm))
    (mul_pos hkp (div_pos hkm hkdm)) hkdp (continuous_snd.comp_continuousOn hp'.continuousOn)
    (fun s hs ↦ (autoregLogistic_snd_deriv hp' hs).congr_deriv (by
      dsimp only [Function.comp_def]; rw [mul_assoc, mul_div_cancel₀ _ (div_pos hkm hkdm).ne']))
    (fun s hs ↦ ⟨div_nonneg (hm s hs).1 (div_pos hkm hkdm).le,
      (div_le_one (div_pos hkm hkdm)).mpr (hm s hs).2⟩) (hgain.symm ▸ hp0'.2) ht
  exact ⟨hm t ht, hgain ▸ hx⟩

/-- **Immediate strict positivity for `t > 0`**: starting from any `m(0) ≥ 0, x(0) ≥ 0`, every
solution of `autoregLogisticField` satisfies `0 < m(t)` and `0 < x(t)` for all `t > 0`. -/
theorem autoregLogisticField_pos_of_nonneg {km kdm kp kdp : ℝ} (lam theta : ℝ)
    (hkm : 0 < km) (hkdm : 0 < kdm) (hkp : 0 < kp) (hkdp : 0 < kdp) {p : ℝ → ℝ × ℝ}
    (hp : ODE.IsGlobalForwardODESol (autoregLogisticField km kdm kp kdp lam theta) univ (p 0) p)
    (hp1_0 : 0 ≤ (p 0).1) (hp2_0 : 0 ≤ (p 0).2) {t : ℝ} (ht : 0 < t) :
    0 < (p t).1 ∧ 0 < (p t).2 := by
  have hm_pos : ∀ s > 0, 0 < (p s).1 := fun s hs ↦
    scalar_pos_of_pos_time hkm hkdm (continuous_fst.comp_continuousOn hp.continuousOn)
      (fun _ hr ↦ autoregLogistic_fst_deriv hp hr)
      ((differentiable_logisticPos theta lam).continuous.comp_continuousOn
        (continuous_snd.comp_continuousOn hp.continuousOn))
      hs (fun r _ ↦ logisticPos_pos theta lam (p r).2) hp1_0
  have hm_nonneg : ∀ s ≥ 0, 0 ≤ (p s).1 := fun s hs ↦
    hs.eq_or_lt.elim (fun h ↦ h ▸ hp1_0) (fun h ↦ (hm_pos s h).le)
  have hx_cont : ContinuousOn (fun r ↦ (p r).2) (Ici 0) :=
    continuous_snd.comp_continuousOn hp.continuousOn
  have hx_half : 0 ≤ (p (t / 2)).2 := by
    have hneg := ODE.le_affine_exp_of_hasDerivWithinAt_le_nonneg (c := 0) hkdp hx_cont.neg
      (fun s hs ↦ (autoregLogistic_snd_deriv hp hs).neg) (fun s hs ↦ by
        simp only [Pi.neg_apply]; nlinarith [hm_nonneg s hs]) (half_pos ht).le
    have hE : 0 < Real.exp (-kdp * (t / 2)) := Real.exp_pos _
    simp only [Pi.neg_apply, zero_div, zero_mul, add_zero] at hneg; nlinarith
  have hshift : ContinuousOn (fun r ↦ t / 2 + r) (Ici 0) :=
    (continuous_const.add continuous_id).continuousOn
  have hmap : MapsTo (fun r ↦ t / 2 + r) (Ici 0) (Ici 0) :=
    fun _ hr ↦ mem_Ici.mpr (by linarith [mem_Ici.mp hr])
  have hx_sderiv : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt (fun r ↦ (p (t / 2 + r)).2)
      (kp * (p (t / 2 + s)).1 - kdp * (p (t / 2 + s)).2) (Ici s) s := fun s hs ↦ by
    have hd : HasDerivWithinAt (fun r ↦ t / 2 + r) 1 (Ici s) s :=
      ((hasDerivAt_id' s).const_add (t / 2)).hasDerivWithinAt
    have hc := (autoregLogistic_snd_deriv hp (mem_Ici.mpr (by linarith [mem_Ici.mp hs]))).comp s
      hd fun _ hr ↦ mem_Ici.mpr (by linarith [mem_Ici.mp hr])
    simpa only [Function.comp_def, mul_one] using hc
  have hx_pos := scalar_pos_of_pos_time hkp hkdp (hx_cont.comp hshift hmap) hx_sderiv
    ((continuous_fst.comp_continuousOn hp.continuousOn).comp hshift hmap) (half_pos ht)
    (fun s hs ↦ hm_pos _ (by linarith [hs.1]))
    (by simpa only [Function.comp_def, add_zero] using hx_half)
  dsimp only [Function.comp_def] at hx_pos; rw [show t / 2 + t / 2 = t by ring] at hx_pos
  exact ⟨hm_pos t ht, hx_pos⟩

private lemma planar_nullcline_iff {km kdm kp kdp : ℝ} (hkdm : kdm ≠ 0) (hkdp : kdp ≠ 0)
    (v : ℝ) (p : ℝ × ℝ) :
    (km * v - kdm * p.1, kp * p.1 - kdp * p.2) = 0 ↔
      p.1 = (km / kdm) * v ∧ p.2 = (kp / kdp) * p.1 ∧ p.2 = autoregGain km kdm kp kdp * v := by
  rw [Prod.ext_iff]; simp only [Prod.fst_zero, Prod.snd_zero, sub_eq_zero]
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨hm, hx, _⟩ ↦
    ⟨by field_simp [hkdm] at hm ⊢; linarith, by field_simp [hkdp] at hx ⊢; linarith⟩⟩
  have hm : p.1 = (km / kdm) * v := by field_simp [hkdm]; linarith
  have hx : p.2 = (kp / kdp) * p.1 := by field_simp [hkdp]; linarith
  exact ⟨hm, hx, by rw [hx, hm, autoregGain_eq_mul_div]; ring⟩

/-- Steady-state nullcline and scalar fixed-point equivalence for `autoregLogisticField`. -/
theorem autoregLogisticField_eq_zero_iff {km kdm kp kdp : ℝ} (lam theta : ℝ)
    (hkdm : kdm ≠ 0) (hkdp : kdp ≠ 0) (p : ℝ × ℝ) :
    autoregLogisticField km kdm kp kdp lam theta p = 0 ↔
      p.1 = (km / kdm) * logisticPos theta lam p.2 ∧ p.2 = (kp / kdp) * p.1 ∧
        p.2 = autoregGain km kdm kp kdp * logisticPos theta lam p.2 :=
  (autoregLogisticField_apply km kdm kp kdp lam theta p ▸
    planar_nullcline_iff hkdm hkdp (logisticPos theta lam p.2) p)

/-- Steady-state nullcline equivalence for `autoregHillField`. -/
theorem autoregHillField_eq_zero_iff {km kdm kp kdp : ℝ} (n c : ℝ)
    (hkdm : kdm ≠ 0) (hkdp : kdp ≠ 0) (p : ℝ × ℝ) :
    autoregHillField km kdm kp kdp n c p = 0 ↔
      p.1 = (km / kdm) * hillPos c n p.2 ∧ p.2 = (kp / kdp) * p.1 ∧
        p.2 = autoregGain km kdm kp kdp * hillPos c n p.2 :=
  (autoregHillField_apply km kdm kp kdp n c p ▸
    planar_nullcline_iff hkdm hkdp (hillPos c n p.2) p)

/-- Nonnegative steady-state dichotomy for `autoregHillField`: either `(0, 0)` or a positive
steady state solving `x = α * hillPos c n x`. -/
theorem autoregHillField_eq_zero_iff_of_nonneg {km kdm kp kdp n c : ℝ}
    (hkdm : kdm ≠ 0) (hkdp : kdp ≠ 0) (hn : 0 < n) {p : ℝ × ℝ} (hp2 : 0 ≤ p.2) :
    autoregHillField km kdm kp kdp n c p = 0 ↔
      p = (0, 0) ∨
        (0 < p.2 ∧ p.1 = (km / kdm) * hillPos c n p.2 ∧
          p.2 = (kp / kdp) * p.1 ∧ p.2 = autoregGain km kdm kp kdp * hillPos c n p.2) := by
  rw [autoregHillField_eq_zero_iff n c hkdm hkdp p]
  refine ⟨fun ⟨hm, hx, hfx⟩ ↦ hp2.eq_or_lt.elim
    (fun h ↦ Or.inl (Prod.ext (by rw [hm, ← h, hillPos_zero c hn, mul_zero]) h.symm))
    (fun h ↦ Or.inr ⟨h, hm, hx, hfx⟩), ?_⟩
  rintro (rfl | ⟨_, h⟩)
  · simp [hillPos_zero c hn]
  · exact h

/-! ### 2. Hill Bistability, Origin Stability, and Low-Expression Trapping -/

/-- The origin `(0, 0)` is an equilibrium of `autoregHillField` for all `n > 0`. -/
theorem autoregHillField_zero (km kdm kp kdp : ℝ) {n : ℝ} (c : ℝ) (hn : 0 < n) :
    autoregHillField km kdm kp kdp n c (0, 0) = (0, 0) := by
  simp [hillPos_zero c hn]

/-- For `n > 1` and `c > 0`, the Hill activation `hillPos c n` is differentiable at `0` with
derivative `0`. -/
theorem hasDerivAt_hillPos_zero_of_one_lt {c n : ℝ} (hn : 1 < n) (hc : 0 < c) :
    HasDerivAt (hillPos c n) 0 0 := by
  have hfun : hillPos c n = fun t ↦ t ^ n / (c ^ n + t ^ n) := by ext t; exact hillPos_def c n t
  rw [hfun]
  have hxpow : HasDerivAt (fun t : ℝ ↦ t ^ n) 0 0 := by
    have h := Real.hasDerivAt_rpow_const (x := (0 : ℝ)) (p := n) (Or.inr hn.le)
    rwa [Real.zero_rpow (sub_ne_zero.mpr hn.ne'), mul_zero] at h
  have hden : c ^ n + (0 : ℝ) ^ n ≠ 0 := by
    rw [Real.zero_rpow (by linarith : (0 : ℝ) < n).ne', add_zero]
    exact (Real.rpow_pos_of_pos hc n).ne'
  convert hxpow.div (hxpow.const_add (c ^ n)) hden using 1; ring

/-- **Origin stability of the Hill model**: for all `km, kdm, kp, kdp, c > 0` and `n > 1`, the
origin `(0, 0)` is locally asymptotically stable for `autoregHillField`, regardless of `α`. -/
theorem isLocallyAsymptoticallyStable_autoregHill_zero {km kdm kp kdp c n : ℝ}
    (hkdm : 0 < kdm) (hkdp : 0 < kdp) (hc : 0 < c) (hn : 1 < n) :
    ODE.IsAsympStableOn (autoregHillField km kdm kp kdp n c) univ (0, 0) := by
  let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-kdm, 0], ![kp, -kdp]]
  have hf0 : autoregHillField km kdm kp kdp n c (0, 0) = (0, 0) :=
    autoregHillField_zero km kdm kp kdp c (by linarith)
  have hf' : HasFDerivAt (autoregHillField km kdm kp kdp n c) (prodMatrixCLM J) (0, 0) := by
    have h1 : HasFDerivAt (fun p : ℝ × ℝ ↦ km * hillPos c n p.2 - kdm * p.1)
        ((-kdm) • ContinuousLinearMap.fst ℝ ℝ ℝ) (0, 0) :=
      (((hasDerivAt_hillPos_zero_of_one_lt hn hc).hasFDerivAt.comp (0, 0)
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt |>.const_mul km).sub
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.const_mul kdm)).congr_fderiv
        (ContinuousLinearMap.ext fun _ ↦ by simp)
    have h2 : HasFDerivAt (fun p : ℝ × ℝ ↦ kp * p.1 - kdp * p.2)
        (kp • ContinuousLinearMap.fst ℝ ℝ ℝ - kdp • ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0) :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.const_mul kp).sub
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.const_mul kdp)
    rw [autoregHillField_def]
    exact (h1.prodMk h2).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ Prod.ext (by simp [J]) (by simp [J]; ring))
  have htr : J.trace < 0 := by
    have : J.trace = -(kdm + kdp) := by simp [J, Matrix.trace_fin_two]; ring
    linarith
  have hdet : 0 < J.det :=
    (by simp [J, Matrix.det_fin_two] : J.det = kdm * kdp) ▸ mul_pos hkdm hkdp
  exact isAsympStableOn_of_hasFDerivAt_hurwitz hf0 hf' htr hdet

/-- Critical Hill amplification `α_crit = n * c / (n - 1)^((n - 1)/n)`. -/
noncomputable def hillCritAlpha (c n : ℝ) : ℝ :=
  n * c / (n - 1) ^ ((n - 1) / n)

theorem hillCritAlpha_def (c n : ℝ) :
    hillCritAlpha c n = n * c / (n - 1) ^ ((n - 1) / n) := by rfl

theorem hillCritAlpha_pos {c n : ℝ} (hc : 0 < c) (hn : 1 < n) : 0 < hillCritAlpha c n :=
  hillCritAlpha_def c n ▸ div_pos (mul_pos (by linarith) hc) (Real.rpow_pos_of_pos (by linarith) _)

/-- Exact Hill saddle-node tangency characterization for `x = α * h⁺(x)` and `1 = α * h⁺'(x)`. -/
theorem hill_tangency_iff {c n α x : ℝ} (hx : 0 < x) (hn : 1 < n) (hc : 0 < c) (hα : 0 < α) :
    (x = α * hillPos c n x ∧ 1 = α * deriv (hillPos c n) x) ↔
      x = c * (n - 1) ^ (1 / n) ∧ α = hillCritAlpha c n := by
  have hn_pos : (0 : ℝ) < n := by linarith
  have hn1_pos : (0 : ℝ) < n - 1 := by linarith
  have hxp : 0 < x ^ n := Real.rpow_pos_of_pos hx n
  have hcp : 0 < c ^ n := Real.rpow_pos_of_pos hc n
  have hden_pos : 0 < c ^ n + x ^ n := add_pos hcp hxp
  have hderiv := (hasDerivAt_hillPos_of_pos (n := n) hc hx).deriv
  have hx_mul : x * x ^ (n - 1) = x ^ n := by
    rw [mul_comm, ← Real.rpow_add_one hx.ne', sub_add_cancel]
  constructor
  · rintro ⟨hfix, htan⟩
    rw [hillPos_def] at hfix; rw [hderiv] at htan
    have hxp1 : 0 < x ^ (n - 1) := Real.rpow_pos_of_pos hx _
    have hα_eq1 : α = x * (c ^ n + x ^ n) / x ^ n := by
      field_simp [hxp.ne', hden_pos.ne'] at hfix ⊢; linarith
    have hα_eq2 : α = (c ^ n + x ^ n) ^ 2 / (n * c ^ n * x ^ (n - 1)) := by
      field_simp [hden_pos.ne', hn_pos.ne', hcp.ne', hxp1.ne'] at htan ⊢; linarith
    have h12 := hα_eq1.symm.trans hα_eq2
    field_simp [hxp.ne', hden_pos.ne', hn_pos.ne', hcp.ne', hxp1.ne'] at h12
    have hcross : x * (n * c ^ n * x ^ (n - 1)) = x ^ n * (c ^ n + x ^ n) := by
      nlinarith [sq_pos_of_pos hden_pos]
    have hxn_eq : x ^ n = (n - 1) * c ^ n := by
      have := mul_left_cancel₀ hxp.ne' (by
        calc x ^ n * (n * c ^ n) = x * x ^ (n - 1) * (n * c ^ n) := by rw [hx_mul]
          _ = x ^ n * (c ^ n + x ^ n) := by rw [← hcross]; ring)
      linarith
    have hx_eq : x = c * (n - 1) ^ (1 / n) := by
      calc x = (x ^ n) ^ (1 / n) := by
            rw [← Real.rpow_mul hx.le, mul_one_div_cancel hn_pos.ne', Real.rpow_one]
        _ = c * (n - 1) ^ (1 / n) := by
            rw [hxn_eq, Real.mul_rpow hn1_pos.le hcp.le, ← Real.rpow_mul hc.le,
              mul_one_div_cancel hn_pos.ne', Real.rpow_one, mul_comm]
    refine ⟨hx_eq, ?_⟩
    have hexp : (n - 1) ^ (1 / n) / (n - 1) = ((n - 1) ^ ((n - 1) / n))⁻¹ := by
      rw [← Real.rpow_neg hn1_pos.le, show -((n - 1) / n) = 1 / n - 1 by
        field_simp [hn_pos.ne']; ring, Real.rpow_sub hn1_pos, Real.rpow_one]
    rw [hα_eq1, hxn_eq, show c ^ n + (n - 1) * c ^ n = n * c ^ n by ring, hx_eq, hillCritAlpha_def]
    calc c * (n - 1) ^ (1 / n) * (n * c ^ n) / ((n - 1) * c ^ n)
        = (n * c) * ((n - 1) ^ (1 / n) / (n - 1)) := by field_simp [hcp.ne', hn1_pos.ne']
      _ = n * c / (n - 1) ^ ((n - 1) / n) := by rw [hexp, ← div_eq_mul_inv]
  · rintro ⟨rfl, rfl⟩
    have hxn : (c * (n - 1) ^ (1 / n)) ^ n = (n - 1) * c ^ n := by
      rw [Real.mul_rpow hc.le (Real.rpow_nonneg hn1_pos.le _), ← Real.rpow_mul hn1_pos.le,
        one_div_mul_cancel hn_pos.ne', Real.rpow_one, mul_comm]
    have hsum : c ^ n + (c * (n - 1) ^ (1 / n)) ^ n = n * c ^ n := by rw [hxn]; ring
    have hd_pos : 0 < (n - 1) ^ ((n - 1) / n) := Real.rpow_pos_of_pos hn1_pos _
    have hrpow_eq : (n - 1) ^ (1 / n) = (n - 1) / (n - 1) ^ ((n - 1) / n) := by
      rw [eq_div_iff hd_pos.ne', ← Real.rpow_add hn1_pos,
        show 1 / n + (n - 1) / n = 1 by field_simp [hn_pos.ne']; ring, Real.rpow_one]
    have hcx_pos : 0 < c * (n - 1) ^ (1 / n) := mul_pos hc (Real.rpow_pos_of_pos hn1_pos _)
    have hxn1 : (c * (n - 1) ^ (1 / n)) ^ (n - 1) = c ^ (n - 1) * (n - 1) ^ ((n - 1) / n) := by
      rw [Real.mul_rpow hc.le (Real.rpow_nonneg hn1_pos.le _),
        ← Real.rpow_mul hn1_pos.le, one_div_mul_eq_div]
    have hc_mul : c * c ^ (n - 1) = c ^ n := by
      rw [mul_comm, ← Real.rpow_add_one hc.ne', sub_add_cancel]
    refine ⟨?_, ?_⟩
    · rw [hillCritAlpha_def, hillPos_def, hsum, hxn, hrpow_eq]
      field_simp [hcp.ne', hn_pos.ne', hd_pos.ne']
    · rw [hillCritAlpha_def, (hasDerivAt_hillPos_of_pos hc hcx_pos).deriv, hsum, hxn1, ← hc_mul]
      field_simp [hn_pos.ne', hc.ne', (Real.rpow_pos_of_pos hc _).ne', hd_pos.ne']

/-- Critical amplification for `c = 1, n = 3` satisfies `1.88 < α_crit < 1.90` (`≈ 1.89`). -/
theorem hillCritAlpha_one_three_mem :
    (1.88 : ℝ) < hillCritAlpha 1 3 ∧ hillCritAlpha 1 3 < 1.90 := by
  rw [hillCritAlpha_def, show (3 : ℝ) - 1 = 2 by norm_num, mul_one]
  have hcube : ((2 : ℝ) ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) = 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hp2 : (0 : ℝ) < (2 : ℝ) ^ ((2 : ℝ) / 3) := by positivity
  have hlo : (3 : ℝ) / 1.90 < (2 : ℝ) ^ ((2 : ℝ) / 3) := by
    refine lt_of_pow_lt_pow_left₀ 3 hp2.le ?_; rw [hcube]; norm_num
  have hhi : (2 : ℝ) ^ ((2 : ℝ) / 3) < 3 / 1.88 := by
    refine lt_of_pow_lt_pow_left₀ 3 (by norm_num) ?_; rw [hcube]; norm_num
  exact ⟨(lt_div_iff₀ hp2).mpr (by linarith [show (1.88 : ℝ) * (3 / 1.88) = 3 by norm_num]),
    (div_lt_iff₀ hp2).mpr (by linarith [show (1.90 : ℝ) * (3 / 1.90) = 3 by norm_num])⟩

private noncomputable def hillRatio (c n x : ℝ) : ℝ := c ^ n * x ^ (1 - n) + x

private lemma hillRatio_eq_iff {c n α x : ℝ} (hc : 0 < c) (hx : 0 < x) :
    x = α * hillPos c n x ↔ hillRatio c n x = α := by
  have hxp : 0 < x ^ n := Real.rpow_pos_of_pos hx n
  have hden : 0 < c ^ n + x ^ n := add_pos (Real.rpow_pos_of_pos hc n) hxp
  rw [hillPos_def, hillRatio, Real.rpow_sub hx, Real.rpow_one]
  constructor <;> intro h <;> (field_simp [hxp.ne', hden.ne'] at h ⊢; linarith)

private lemma hillRatio_at_crit {c n : ℝ} (hc : 0 < c) (hn : 1 < n) :
    hillRatio c n (c * (n - 1) ^ (1 / n)) = hillCritAlpha c n :=
  have hxc : 0 < c * (n - 1) ^ (1 / n) := mul_pos hc (Real.rpow_pos_of_pos (by linarith) _)
  (hillRatio_eq_iff hc hxc).mp
    ((hill_tangency_iff hxc hn hc (hillCritAlpha_pos hc hn)).mpr ⟨rfl, rfl⟩).1

private lemma hasDerivAt_hillRatio {c n x : ℝ} (hx : 0 < x) :
    HasDerivAt (hillRatio c n) (1 - (n - 1) * c ^ n / x ^ n) x := by
  have hd := Real.hasDerivAt_rpow_const (x := x) (p := 1 - n) (Or.inl hx.ne')
  rw [show (1 - n) - 1 = -n by ring] at hd
  refine ((hd.const_mul (c ^ n)).add (hasDerivAt_id x)).congr_deriv ?_
  rw [Real.rpow_neg hx.le]; field_simp [(Real.rpow_pos_of_pos hx n).ne']; ring

private lemma hillRatio_strictAntiOn_Ioc {c n : ℝ} (hc : 0 < c) (hn : 1 < n) :
    StrictAntiOn (hillRatio c n) (Ioc 0 (c * (n - 1) ^ (1 / n))) := by
  have hn_pos : (0 : ℝ) < n := by linarith
  have hn1_pos : (0 : ℝ) < n - 1 := by linarith
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 (c * (n - 1) ^ (1 / n)))
    (fun x hx ↦ (hasDerivAt_hillRatio hx.1).continuousAt.continuousWithinAt) fun x hx ↦ ?_
  rw [interior_Ioc] at hx; rw [(hasDerivAt_hillRatio hx.1).deriv, sub_lt_zero,
    one_lt_div (Real.rpow_pos_of_pos hx.1 n)]
  have hpow := Real.rpow_lt_rpow hx.1.le hx.2 hn_pos
  rwa [Real.mul_rpow hc.le (Real.rpow_nonneg hn1_pos.le _), ← Real.rpow_mul hn1_pos.le,
    one_div_mul_cancel hn_pos.ne', Real.rpow_one, mul_comm] at hpow

private lemma hillRatio_strictMonoOn_Ici {c n : ℝ} (hc : 0 < c) (hn : 1 < n) :
    StrictMonoOn (hillRatio c n) (Ici (c * (n - 1) ^ (1 / n))) := by
  have hn_pos : (0 : ℝ) < n := by linarith
  have hn1_pos : (0 : ℝ) < n - 1 := by linarith
  have hxc : 0 < c * (n - 1) ^ (1 / n) := mul_pos hc (Real.rpow_pos_of_pos hn1_pos _)
  refine strictMonoOn_of_deriv_pos (convex_Ici (c * (n - 1) ^ (1 / n)))
    (fun x hx ↦ (hasDerivAt_hillRatio (lt_of_lt_of_le hxc hx)).continuousAt.continuousWithinAt)
    fun x hx ↦ ?_
  rw [interior_Ici] at hx; have hx_pos : 0 < x := hxc.trans hx
  rw [(hasDerivAt_hillRatio hx_pos).deriv, sub_pos, div_lt_one (Real.rpow_pos_of_pos hx_pos n)]
  have hpow := Real.rpow_lt_rpow hxc.le hx hn_pos
  rwa [Real.mul_rpow hc.le (Real.rpow_nonneg hn1_pos.le _), ← Real.rpow_mul hn1_pos.le,
    one_div_mul_cancel hn_pos.ne', Real.rpow_one, mul_comm] at hpow

/-- **Three fixed points in the Hill bistable regime**: for `n > 1`, `c > 0`, and
`α > hillCritAlpha c n`, `x = α * hillPos c n x` has three solutions `0 < x_sad < x_crit < x_high`
with `x_high < α`, and `x_sad` (resp. `x_high`) is unique in `(0, x_crit]`
(resp. `[x_crit, ∞)`). -/
theorem exists_three_hillFixedPoints {c n α : ℝ} (hn : 1 < n) (hc : 0 < c)
    (hα : hillCritAlpha c n < α) :
    let x_crit := c * (n - 1) ^ (1 / n)
    ∃ x_sad x_high : ℝ,
      0 < x_sad ∧ x_sad < x_crit ∧ x_crit < x_high ∧ x_high < α ∧
      (0 : ℝ) = α * hillPos c n 0 ∧ x_sad = α * hillPos c n x_sad ∧
      x_high = α * hillPos c n x_high ∧
      (∀ x ∈ Ioc 0 x_crit, x = α * hillPos c n x → x = x_sad) ∧
      (∀ x ∈ Ici x_crit, x = α * hillPos c n x → x = x_high) := by
  intro x_crit
  have hn_pos : (0 : ℝ) < n := by linarith
  have hn1_pos : (0 : ℝ) < n - 1 := by linarith
  have hα_pos : 0 < α := (hillCritAlpha_pos hc hn).trans hα
  have hxc_pos : 0 < x_crit := mul_pos hc (Real.rpow_pos_of_pos hn1_pos _)
  have hrat_xc := hillRatio_at_crit hc hn
  have hcp : 0 < c ^ n := Real.rpow_pos_of_pos hc n
  let x₀ : ℝ := min (x_crit / 2) ((c ^ n / (2 * α)) ^ (1 / (n - 1)))
  have hx₀_pos : 0 < x₀ := lt_min (half_pos hxc_pos) (Real.rpow_pos_of_pos (by positivity) _)
  have hx₀_lt : x₀ < x_crit := (min_le_left _ _).trans_lt (half_lt_self hxc_pos)
  have hx₀_pow : x₀ ^ (n - 1) ≤ c ^ n / (2 * α) := by
    have hpow := Real.rpow_le_rpow hx₀_pos.le (min_le_right _ _) hn1_pos.le
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hn1_pos.ne', Real.rpow_one] at hpow
  have hrat_x₀ : α < hillRatio c n x₀ := by
    have hdiv : 2 * α ≤ c ^ n / x₀ ^ (n - 1) := (le_div_iff₀ (Real.rpow_pos_of_pos hx₀_pos _)).mpr
      ((mul_le_mul_of_nonneg_left hx₀_pow (by positivity)).trans_eq
        (mul_div_cancel₀ _ (by positivity)))
    rw [hillRatio, show (1 - n : ℝ) = -(n - 1) by ring, Real.rpow_neg hx₀_pos.le, ← div_eq_mul_inv]
    linarith
  have hx₁ : x_crit < α := by
    have hfix := ((hill_tangency_iff hxc_pos hn hc (hillCritAlpha_pos hc hn)).mpr ⟨rfl, rfl⟩).1
    have hlt1 : hillPos c n x_crit < 1 := by
      rw [hillPos_def, div_lt_one (add_pos hcp (Real.rpow_pos_of_pos hxc_pos n))]; linarith
    nlinarith [hillCritAlpha_pos hc hn]
  have hrat_α : α < hillRatio c n α := by
    have := Real.rpow_pos_of_pos hα_pos (1 - n); rw [hillRatio]; nlinarith
  obtain ⟨x_sad, hxs_mem, hxs_rat⟩ := intermediate_value_Icc' hx₀_lt.le
    (fun z hz ↦ (hasDerivAt_hillRatio (hx₀_pos.trans_le hz.1)).continuousAt.continuousWithinAt)
    (⟨hrat_xc.le.trans hα.le, hrat_x₀.le⟩ : α ∈ Icc (hillRatio c n x_crit) (hillRatio c n x₀))
  obtain ⟨x_high, hxh_mem, hxh_rat⟩ := intermediate_value_Icc hx₁.le
    (fun z hz ↦ (hasDerivAt_hillRatio (hxc_pos.trans_le hz.1)).continuousAt.continuousWithinAt)
    (⟨hrat_xc.le.trans hα.le, hrat_α.le⟩ : α ∈ Icc (hillRatio c n x_crit) (hillRatio c n α))
  have hxs_lt : x_sad < x_crit :=
    lt_of_le_of_ne hxs_mem.2 fun h ↦ by rw [h, hrat_xc] at hxs_rat; linarith
  have hxh_gt : x_crit < x_high :=
    lt_of_le_of_ne hxh_mem.1 fun h ↦ by rw [← h, hrat_xc] at hxh_rat; linarith
  have hxs_pos := hx₀_pos.trans_le hxs_mem.1
  exact ⟨x_sad, x_high, hxs_pos, hxs_lt, hxh_gt,
    lt_of_le_of_ne hxh_mem.2 (fun h ↦ by rw [h] at hxh_rat; linarith),
    by rw [hillPos_zero c hn_pos, mul_zero], (hillRatio_eq_iff hc hxs_pos).mpr hxs_rat,
    (hillRatio_eq_iff hc (hxc_pos.trans hxh_gt)).mpr hxh_rat,
    fun x hx hfix ↦ (hillRatio_strictAntiOn_Ioc hc hn).injOn hx ⟨hxs_pos, hxs_lt.le⟩
      (((hillRatio_eq_iff hc hx.1).mp hfix).trans hxs_rat.symm),
    fun x hx hfix ↦ (hillRatio_strictMonoOn_Ici hc hn).injOn hx hxh_gt.le
      (((hillRatio_eq_iff hc (hxc_pos.trans_le hx)).mp hfix).trans hxh_rat.symm)⟩

private lemma rpow_three (x : ℝ) : x ^ (3 : ℝ) = x ^ (3 : ℕ) := by
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- Explicit Hill separatrix and high-expression root bounds for `c = 1, n = 3, α = 600`:
unique unstable root `x_sad ∈ Ioo 0.040 0.042`, `600 * hillPos 1 3 0.028 < 0.014`, and high root
`x_high ∈ Ioo 599.9 600`. -/
theorem example_hill_separatrix_and_high_root :
    (∃! x_sad ∈ Ioo (0 : ℝ) 1, x_sad = 600 * hillPos 1 3 x_sad) ∧
      (∃ x_sad ∈ Ioo (0.040 : ℝ) 0.042,
        x_sad = 600 * hillPos 1 3 x_sad ∧ 1 < 600 * deriv (hillPos 1 3) x_sad) ∧
      600 * hillPos 1 3 0.028 < 0.014 ∧
      (∃ x_high ∈ Ioo (599.9 : ℝ) 600, x_high = 600 * hillPos 1 3 x_high) := by
  have hcrit_lt : hillCritAlpha 1 3 < 600 := by linarith [hillCritAlpha_one_three_mem.2]
  obtain ⟨x_sad, _, hxs_pos, _, _, _, _, hxs_fix, _, huniq_lo, _⟩ :=
    exists_three_hillFixedPoints (c := 1) (n := 3) (α := 600) (by norm_num) (by norm_num) hcrit_lt
  have hxc_gt1 : (1 : ℝ) < 1 * ((3 : ℝ) - 1) ^ (1 / (3 : ℝ)) := by
    rw [show (3 : ℝ) - 1 = 2 by norm_num, one_mul]
    exact Real.one_lt_rpow (by norm_num) (by norm_num)
  have hrat_val : ∀ x : ℝ, hillRatio 1 3 x = x ^ ((-2 : ℤ) : ℝ) + x := fun x ↦ by
    rw [hillRatio, Real.one_rpow, one_mul, show (1 - (3 : ℝ)) = ((-2 : ℤ) : ℝ) by norm_num]
  obtain ⟨xs, hxs_mem, hxs_r⟩ := intermediate_value_Icc' (by norm_num : (0.040 : ℝ) ≤ 0.042)
    (fun z hz ↦ (hasDerivAt_hillRatio (by linarith [hz.1])).continuousAt.continuousWithinAt)
    (⟨by rw [hrat_val, Real.rpow_intCast]; norm_num,
      by rw [hrat_val, Real.rpow_intCast]; norm_num⟩ :
      (600 : ℝ) ∈ Icc (hillRatio 1 3 0.042) (hillRatio 1 3 0.040))
  have hxs_ioo : xs ∈ Ioo (0.040 : ℝ) 0.042 := ⟨lt_of_le_of_ne hxs_mem.1 fun h ↦ by
      rw [← h, hrat_val, Real.rpow_intCast] at hxs_r; norm_num at hxs_r,
    lt_of_le_of_ne hxs_mem.2 fun h ↦ by
      rw [h, hrat_val, Real.rpow_intCast] at hxs_r; norm_num at hxs_r⟩
  have hxs_pos' : 0 < xs := by linarith [hxs_ioo.1]
  have hxs_fix' : xs = 600 * hillPos 1 3 xs := (hillRatio_eq_iff (by norm_num) hxs_pos').mpr hxs_r
  have hxs_eq : xs = x_sad := huniq_lo xs ⟨hxs_pos', by linarith [hxs_ioo.2, hxc_gt1]⟩ hxs_fix'
  have hxs_unstab : 1 < 600 * deriv (hillPos 1 3) xs := by
    rw [(hasDerivAt_hillPos_of_pos (by norm_num) hxs_pos').deriv]
    have hden : 0 < 1 + xs ^ 3 := by positivity
    have hfix_sq : 1 + xs ^ 3 = 600 * xs ^ 2 := mul_left_cancel₀ hxs_pos'.ne' (by
      have h := hxs_fix'
      rw [hillPos_def, Real.one_rpow, rpow_three, mul_div_assoc', eq_div_iff hden.ne'] at h
      linarith)
    rw [Real.one_rpow, mul_one, rpow_three,
      show (3 : ℝ) - 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      show (600 : ℝ) * (3 * xs ^ 2 / (1 + xs ^ 3) ^ 2) = 3 / (1 + xs ^ 3) by
        rw [hfix_sq]; field_simp [hden.ne'], one_lt_div hden]
    linarith [pow_lt_pow_left₀ hxs_ioo.2 hxs_pos'.le (by norm_num : 3 ≠ 0),
      show (0.042 : ℝ) ^ 3 < 2 by norm_num]
  obtain ⟨xh, hxh_mem, hxh_r⟩ := intermediate_value_Icc (by norm_num : (599.9 : ℝ) ≤ 600)
    (fun z hz ↦ (hasDerivAt_hillRatio (by linarith [hz.1])).continuousAt.continuousWithinAt)
    (⟨by rw [hrat_val, Real.rpow_intCast]; norm_num,
      by rw [hrat_val, Real.rpow_intCast]; norm_num⟩ :
      (600 : ℝ) ∈ Icc (hillRatio 1 3 599.9) (hillRatio 1 3 600))
  have hxh_ioo : xh ∈ Ioo (599.9 : ℝ) 600 := ⟨lt_of_le_of_ne hxh_mem.1 fun h ↦ by
      rw [← h, hrat_val, Real.rpow_intCast] at hxh_r; norm_num at hxh_r,
    lt_of_le_of_ne hxh_mem.2 fun h ↦ by
      rw [h, hrat_val, Real.rpow_intCast] at hxh_r; norm_num at hxh_r⟩
  refine ⟨⟨x_sad, ⟨⟨hxs_pos, by rw [← hxs_eq]; exact hxs_ioo.2.trans (by norm_num)⟩, hxs_fix⟩,
      fun y hy ↦ huniq_lo y ⟨hy.1.1, hy.1.2.le.trans hxc_gt1.le⟩ hy.2⟩,
    ⟨xs, hxs_ioo, hxs_fix', hxs_unstab⟩,
    by rw [hillPos_def, Real.one_rpow, rpow_three]; norm_num,
    ⟨xh, hxh_ioo, (hillRatio_eq_iff (by norm_num) (by linarith [hxh_ioo.1])).mpr hxh_r⟩⟩

/-- **Exact exponential mRNA decay at zero protein** in the Hill model. -/
theorem autoregHill_at_zero_protein_decay {km kdm kp kdp n c : ℝ} (hn : 0 < n)
    {p : ℝ → ℝ × ℝ}
    (hp : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt p (autoregHillField km kdm kp kdp n c (p t)) (Ici 0) t)
    (hx0 : ∀ t ∈ Ici (0 : ℝ), (p t).2 = 0) :
    ∀ t ≥ (0 : ℝ), (p t).1 = (p 0).1 * Real.exp (-kdm * t) :=
  eq_mul_exp_of_hasDerivWithinAt_mul fun t ht ↦ by
    simpa only [Function.comp_def, ContinuousLinearMap.coe_fst', autoregHillField_apply,
      hx0 t ht, hillPos_zero c hn, mul_zero, zero_sub, neg_mul] using
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t (hp t ht)

/-- **Explicit linear approximation solution**: when protein-driven Hill synthesis is negligible
(`m(t) = m₀ exp(-k_dm t)`), `x_lin` solves `x' = k_p m(t) - k_dp x` uniquely on `[0, ∞)`. -/
theorem autoregHill_linearApprox_sol {kdm kdp kp m₀ x₀ : ℝ} (hk : kdm ≠ kdp) :
    let x_lin : ℝ → ℝ := fun t ↦
      x₀ * Real.exp (-kdp * t) +
        (kp * m₀ / (kdm - kdp)) * (Real.exp (-kdp * t) - Real.exp (-kdm * t))
    (∀ t : ℝ, HasDerivAt x_lin (kp * (m₀ * Real.exp (-kdm * t)) - kdp * x_lin t) t) ∧
      x_lin 0 = x₀ ∧
      ∀ x : ℝ → ℝ, x 0 = x₀ →
        (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (kp * (m₀ * Real.exp (-kdm * t)) - kdp * x t)
          (Ici 0) t) →
        EqOn x x_lin (Ici 0) := by
  intro x_lin
  have hderiv : ∀ t : ℝ, HasDerivAt x_lin (kp * (m₀ * Real.exp (-kdm * t)) - kdp * x_lin t) t := by
    intro t
    have he1 := ((hasDerivAt_id' t).const_mul (-kdp)).exp
    have he2 := ((hasDerivAt_id' t).const_mul (-kdm)).exp
    refine ((he1.const_mul x₀).add
      ((he1.sub he2).const_mul (kp * m₀ / (kdm - kdp)))).congr_deriv ?_
    dsimp [x_lin]; field_simp [sub_ne_zero.mpr hk]; ring
  have h0 : x_lin 0 = x₀ := by simp [x_lin]
  refine ⟨hderiv, h0, fun x hx0 hxd t ht ↦ ?_⟩
  have hsub : ∀ s ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun r ↦ x r - x_lin r) (-kdp * (x s - x_lin s)) (Ici 0) s :=
    fun s hs ↦ ((hxd s hs).sub (hderiv s).hasDerivWithinAt).congr_deriv (by ring)
  have hmul := eq_mul_exp_of_hasDerivWithinAt_mul hsub t ht
  simp only [hx0, h0, sub_self, zero_mul] at hmul; exact sub_eq_zero.mp hmul

/-- **Full nonlinear Hill trapping from `(0.01, 0.01)`**: every solution of the
biophysical-parameter Hill model starting at `(0.01, 0.01)` stays strictly positive, satisfies
`x(t) ≤ 0.035 < 0.040` and `2.5 * m(t) + x(t) ≤ 0.035 * exp(-2e-7 * t)` for all `t ≥ 0`, and
converges to `(0, 0)`. -/
theorem autoregHill_table_trapping_from_low_init {p : ℝ → ℝ × ℝ} (hp0 : p 0 = (0.01, 0.01))
    (hp : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt p (autoregHillField 0.003 0.001 0.002 0.00001 3 1 (p t)) (Ici 0) t) :
    (∀ t ≥ (0 : ℝ), 0 < (p t).1 ∧ 0 < (p t).2 ∧ (p t).2 ≤ 0.035 ∧ (p t).2 < 0.040 ∧
      2.5 * (p t).1 + (p t).2 ≤ 0.035 * Real.exp (-2e-7 * t)) ∧
      Tendsto p atTop (𝓝 (0, 0)) := by
  have hp_cont : ContinuousOn p (Ici 0) := fun t ht ↦ (hp t ht).continuousWithinAt
  have hm_deriv : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt (fun r ↦ (p r).1)
      (0.003 * hillPos 1 3 (p s).2 - 0.001 * (p s).1) (Ici s) s := fun s hs ↦ by
    simpa only [Function.comp_def, ContinuousLinearMap.coe_fst', autoregHillField_apply] using
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s (hp s hs)).mono
        (Ici_subset_Ici.mpr hs)
  have hx_deriv : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt (fun r ↦ (p r).2)
      (0.002 * (p s).1 - 0.00001 * (p s).2) (Ici s) s := fun s hs ↦ by
    simpa only [Function.comp_def, ContinuousLinearMap.coe_snd', autoregHillField_apply] using
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s (hp s hs)).mono
        (Ici_subset_Ici.mpr hs)
  have hpos : ∀ t ≥ (0 : ℝ), 0 < (p t).1 ∧ 0 < (p t).2 := fun T hT ↦ by
    by_contra hnot
    let S : Set ℝ := {s ∈ Icc 0 T | min (p s).1 (p s).2 ≤ 0}
    have hS_closed : IsClosed S := (((continuous_fst.min continuous_snd).comp_continuousOn
      hp_cont).mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    let tstar := sInf S
    have htstar_mem : tstar ∈ S := hS_closed.csInf_mem
      ⟨T, ⟨hT, le_rfl⟩, min_le_iff.mpr ((not_and_or.mp hnot).imp not_lt.mp not_lt.mp)⟩
      ⟨0, fun _ hs ↦ hs.1.1⟩
    have htstar_pos : 0 < tstar := lt_of_le_of_ne htstar_mem.1.1 fun h ↦ by
      have hle := htstar_mem.2; rw [← h, hp0] at hle; norm_num at hle
    have hpos_ico : ∀ s ∈ Ico 0 tstar, 0 < (p s).1 ∧ 0 < (p s).2 := fun s hs ↦ by
      by_contra hle
      exact (not_le_of_gt hs.2) (csInf_le ⟨0, fun _ hr ↦ hr.1.1⟩
        ⟨⟨hs.1, hs.2.le.trans htstar_mem.1.2⟩,
          min_le_iff.mpr ((not_and_or.mp hle).imp not_lt.mp not_lt.mp)⟩)
    have hm_low := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0.001)
      ((continuous_fst.comp_continuousOn hp_cont).neg.mono Icc_subset_Ici_self)
      (fun s hs ↦ (hm_deriv s hs.1).neg) (fun s hs ↦ by
        have := hillPos_nonneg (θ := 1) (n := 3) (by norm_num) (hpos_ico s hs).2.le
        dsimp only [Pi.neg_apply, Function.comp_def]; linarith) ⟨htstar_pos.le, le_rfl⟩
    have hx_low := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0.00001)
      ((continuous_snd.comp_continuousOn hp_cont).neg.mono Icc_subset_Ici_self)
      (fun s hs ↦ (hx_deriv s hs.1).neg) (fun s hs ↦ by
        dsimp only [Pi.neg_apply, Function.comp_def]; linarith [(hpos_ico s hs).1])
      ⟨htstar_pos.le, le_rfl⟩
    dsimp only [Pi.neg_apply, Function.comp_def] at hm_low hx_low
    rw [hp0, sub_zero] at hm_low hx_low
    rcases min_le_iff.mp htstar_mem.2 with h1 | h2
    · nlinarith [Real.exp_pos (-(0.001 * tstar))]
    · nlinarith [Real.exp_pos (-(0.00001 * tstar))]
  let V : ℝ → ℝ := fun s ↦ 2.5 * (p s).1 + (p s).2
  let V' : ℝ → ℝ := fun s ↦ 0.0075 * hillPos 1 3 (p s).2 - 0.0005 * (p s).1 - 0.00001 * (p s).2
  have hV_cont : ContinuousOn V (Ici 0) :=
    (continuousOn_const.mul (continuous_fst.comp_continuousOn hp_cont)).add
      (continuous_snd.comp_continuousOn hp_cont)
  have hVd : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt V (V' s) (Ici s) s := fun s hs ↦
    (((hm_deriv s hs).const_mul 2.5).add (hx_deriv s hs)).congr_deriv (by dsimp [V']; ring)
  have hdec : ∀ s ∈ Ici (0 : ℝ), V s ≤ 0.036 → V' s ≤ -2e-7 * V s := fun s hs hVs ↦ by
    have ⟨_, hx_pos⟩ := hpos s hs
    have hx_le : (p s).2 ≤ 0.036 := by dsimp [V] at hVs; linarith
    have hhill_le : hillPos 1 3 (p s).2 ≤ 0.036 ^ 2 * (p s).2 := by
      rw [hillPos_def, Real.one_rpow, rpow_three]
      have hdiv : (p s).2 ^ 3 / (1 + (p s).2 ^ 3) ≤ (p s).2 ^ 3 :=
        div_le_self (by positivity) (by linarith [pow_nonneg hx_pos.le 3])
      nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul hx_le hx_le hx_pos.le (by norm_num))
        hx_pos.le]
    dsimp [V, V']; nlinarith
  have hbound : ∀ t ≥ (0 : ℝ), 0 < (p t).1 ∧ 0 < (p t).2 ∧ (p t).2 ≤ 0.035 ∧
      (p t).2 < 0.040 ∧ 2.5 * (p t).1 + (p t).2 ≤ 0.035 * Real.exp (-2e-7 * t) := fun t ht ↦ by
    have hbar := (ODE.le_of_hasDerivWithinAt_le_neg_below_barrier (μ := 2e-7) (B := 0.036)
      (by norm_num) (by norm_num) hV_cont hVd (by dsimp [V]; rw [hp0]; norm_num) hdec ht).2
    rw [sub_zero, show V 0 = 0.035 by dsimp [V]; rw [hp0]; norm_num] at hbar
    have hE_le : Real.exp (-2e-7 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have ⟨hm_pos, hx_pos⟩ := hpos t ht
    exact ⟨hm_pos, hx_pos, by dsimp [V] at hbar; linarith, by dsimp [V] at hbar; linarith, hbar⟩
  refine ⟨hbound, tendsto_zero_iff_norm_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds (by simpa only [Function.comp_def, id_eq, neg_mul, mul_zero] using
        (Real.tendsto_exp_neg_atTop_nhds_zero.comp
          (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2e-7))).const_mul (0.035 : ℝ))
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)⟩
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  obtain ⟨hm_pos, hx_pos, _, _, hVle⟩ := hbound t ht
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hm_pos, abs_of_pos hx_pos,
    max_le_iff, ← neg_mul]
  exact ⟨by linarith, by linarith⟩

private noncomputable def hillClamp13 (x : ℝ) : ℝ :=
  hillPos 1 3 (min (max x 0) 1)

private lemma lipschitzWith_hillClamp13 : LipschitzWith 3 hillClamp13 := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  set u : ℝ := min (max x 0) 1
  set v : ℝ := min (max y 0) 1
  have hu0 : 0 ≤ u := le_min (le_max_right x 0) zero_le_one
  have hu1 : u ≤ 1 := min_le_right _ _
  have hv0 : 0 ≤ v := le_min (le_max_right y 0) zero_le_one
  have hv1 : v ≤ 1 := min_le_right _ _
  have huv : |u - v| ≤ |x - y| := by
    have hmax : |max x 0 - max y 0| ≤ |x - y| := by
      rcases le_total x 0 with hx0 | hx0 <;> rcases le_total y 0 with hy0 | hy0 <;>
        simp only [max_eq_left, max_eq_right, hx0, hy0, abs_le] <;>
        constructor <;>
        linarith [le_abs_self (x - y), neg_le_abs (x - y), abs_nonneg (x - y)]
    have hmin : |min (max x 0) 1 - min (max y 0) 1| ≤ |max x 0 - max y 0| := by
      rcases le_total (max x 0) 1 with hx1 | hx1 <;> rcases le_total (max y 0) 1 with hy1 | hy1 <;>
        simp only [min_eq_left, min_eq_right, hx1, hy1, abs_le] <;>
        constructor <;>
        linarith [le_abs_self (max x 0 - max y 0), neg_le_abs (max x 0 - max y 0),
          abs_nonneg (max x 0 - max y 0)]
    exact hmin.trans hmax
  have hdiff : hillClamp13 x - hillClamp13 y =
      (u - v) * (u ^ 2 + u * v + v ^ 2) / ((1 + u ^ 3) * (1 + v ^ 3)) := by
    simp only [hillClamp13, hillPos_def, rpow_three]
    have hd1 : (1 + u ^ 3 : ℝ) ≠ 0 := by positivity
    have hd2 : (1 + v ^ 3 : ℝ) ≠ 0 := by positivity
    field_simp [hd1, hd2]
    ring
  have hpoly : 0 ≤ u ^ 2 + u * v + v ^ 2 ∧ u ^ 2 + u * v + v ^ 2 ≤ 3 :=
    ⟨by positivity, by nlinarith⟩
  have hden : (1 : ℝ) ≤ (1 + u ^ 3) * (1 + v ^ 3) := by
    have : 0 ≤ u ^ 3 := pow_nonneg hu0 3
    have : 0 ≤ v ^ 3 := pow_nonneg hv0 3
    nlinarith
  have hden_pos : 0 < (1 + u ^ 3) * (1 + v ^ 3) := by linarith
  rw [Real.dist_eq, Real.dist_eq, hdiff, abs_div, abs_mul,
    abs_of_nonneg hpoly.1, abs_of_pos hden_pos]
  calc |u - v| * (u ^ 2 + u * v + v ^ 2) / ((1 + u ^ 3) * (1 + v ^ 3))
      ≤ |u - v| * (u ^ 2 + u * v + v ^ 2) := div_le_self (by positivity) hden
    _ ≤ |u - v| * 3 := mul_le_mul_of_nonneg_left hpoly.2 (abs_nonneg _)
    _ = 3 * |u - v| := mul_comm _ _
    _ ≤ ((3 : ℝ≥0) : ℝ) * |x - y| := by push_cast; exact mul_le_mul_of_nonneg_left huv (by norm_num)

/-- **Existence of the low-initial Hill trapping trajectory (non-vacuity)**: there exists a
forward ODE solution `p : ℝ → ℝ × ℝ` of the biophysical-parameter Hill autoregulation model
starting at `(0.01, 0.01)`. -/
theorem exists_autoregHill_table_sol_from_low_init :
    ∃ p : ℝ → ℝ × ℝ, p 0 = (0.01, 0.01) ∧
      ∀ t ∈ Ici (0 : ℝ),
        HasDerivWithinAt p (autoregHillField 0.003 0.001 0.002 0.00001 3 1 (p t)) (Ici 0) t := by
  let clampedField : ℝ × ℝ → ℝ × ℝ := fun q ↦
    (0.003 * hillClamp13 q.2 - 0.001 * q.1, 0.002 * q.1 - 0.00001 * q.2)
  let L : ℝ≥0 := max (‖(0.003 : ℝ)‖₊ * 3 + ‖(0.001 : ℝ)‖₊) (‖(0.002 : ℝ)‖₊ + ‖(0.00001 : ℝ)‖₊)
  have hlip : LipschitzWith L clampedField := by
    refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
    have hdp1 : |p.1 - q.1| ≤ dist p q := by
      rw [← Real.dist_eq, Prod.dist_eq]; exact le_max_left _ _
    have hdp2 : |p.2 - q.2| ≤ dist p q := by
      rw [← Real.dist_eq, Prod.dist_eq]; exact le_max_right _ _
    have hc : |hillClamp13 p.2 - hillClamp13 q.2| ≤ 3 * dist p q := by
      have h := lipschitzWith_hillClamp13.dist_le_mul p.2 q.2
      rw [Real.dist_eq, NNReal.coe_ofNat] at h
      exact h.trans (mul_le_mul_of_nonneg_left hdp2 (by norm_num))
    have h1 : |(0.003 * hillClamp13 p.2 - 0.001 * p.1) -
        (0.003 * hillClamp13 q.2 - 0.001 * q.1)| ≤ (0.003 * 3 + 0.001) * dist p q := by
      rw [show (0.003 * hillClamp13 p.2 - 0.001 * p.1) -
          (0.003 * hillClamp13 q.2 - 0.001 * q.1) =
          0.003 * (hillClamp13 p.2 - hillClamp13 q.2) - 0.001 * (p.1 - q.1) by ring]
      refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_mul]
      norm_num; nlinarith
    have h2 : |(0.002 * p.1 - 0.00001 * p.2) - (0.002 * q.1 - 0.00001 * q.2)| ≤
        (0.002 + 0.00001) * dist p q := by
      rw [show (0.002 * p.1 - 0.00001 * p.2) - (0.002 * q.1 - 0.00001 * q.2) =
          0.002 * (p.1 - q.1) - 0.00001 * (p.2 - q.2) by ring]
      refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_mul]
      norm_num; nlinarith
    rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq]
    have hL1 : (0.003 : ℝ) * 3 + 0.001 ≤ L := by dsimp only [L]; norm_num
    have hL2 : (0.002 : ℝ) + 0.00001 ≤ L := by dsimp only [L]; norm_num
    exact ⟨h1.trans (mul_le_mul_of_nonneg_right hL1 dist_nonneg),
      h2.trans (mul_le_mul_of_nonneg_right hL2 dist_nonneg)⟩
  obtain ⟨p, hp, _⟩ := ODE.existsUnique_isGlobalODESolutionIci (f := fun _ ↦ clampedField)
    (L := fun _ ↦ (L : ℝ)) continuousOn_const (fun _ ↦ continuousOn_const)
    (fun _ _ u v ↦ by simpa [dist_eq_norm] using hlip.dist_le_mul u v) (0.01, 0.01)
  obtain ⟨hp0, _, hp_deriv⟩ :=
    ODE.isGlobalForwardODESol_iff.mp (ODE.isGlobalForwardODESol_univ_iff.mpr hp)
  have hp_cont : ContinuousOn p (Ici 0) := fun t ht ↦ (hp_deriv t ht).continuousWithinAt
  have hm_deriv : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt (fun r ↦ (p r).1)
      (0.003 * hillClamp13 (p s).2 - 0.001 * (p s).1) (Ici s) s := fun s hs ↦ by
    simpa only [Function.comp_def, ContinuousLinearMap.coe_fst', clampedField] using
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s (hp_deriv s hs)).mono
        (Ici_subset_Ici.mpr hs)
  have hx_deriv : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt (fun r ↦ (p r).2)
      (0.002 * (p s).1 - 0.00001 * (p s).2) (Ici s) s := fun s hs ↦ by
    simpa only [Function.comp_def, ContinuousLinearMap.coe_snd', clampedField] using
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s (hp_deriv s hs)).mono
        (Ici_subset_Ici.mpr hs)
  have hm_pos : ∀ t ≥ (0 : ℝ), 0 < (p t).1 := fun t ht ↦ by
    have hlow := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (lam := 0.001)
      (continuous_fst.comp_continuousOn hp_cont).neg (fun s hs ↦ (hm_deriv s hs).neg)
      (fun s _ ↦ by
        have hhc : 0 ≤ hillClamp13 (p s).2 :=
          hillPos_nonneg one_pos (le_min (le_max_right _ 0) zero_le_one)
        dsimp only [Pi.neg_apply, Function.comp_def]; linarith) ht
    dsimp only [Pi.neg_apply, Function.comp_def] at hlow
    rw [hp0, sub_zero] at hlow
    nlinarith [Real.exp_pos (-0.001 * t)]
  have hx_pos : ∀ t ≥ (0 : ℝ), 0 < (p t).2 := fun t ht ↦ by
    have hlow := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (lam := 0.00001)
      (continuous_snd.comp_continuousOn hp_cont).neg (fun s hs ↦ (hx_deriv s hs).neg)
      (fun s hs ↦ by
        dsimp only [Pi.neg_apply, Function.comp_def]; linarith [hm_pos s hs]) ht
    dsimp only [Pi.neg_apply, Function.comp_def] at hlow
    rw [hp0, sub_zero] at hlow
    nlinarith [Real.exp_pos (-0.00001 * t)]
  let V : ℝ → ℝ := fun s ↦ 2.5 * (p s).1 + (p s).2
  let V' : ℝ → ℝ := fun s ↦ 0.0075 * hillClamp13 (p s).2 - 0.0005 * (p s).1 - 0.00001 * (p s).2
  have hV_cont : ContinuousOn V (Ici 0) :=
    (continuousOn_const.mul (continuous_fst.comp_continuousOn hp_cont)).add
      (continuous_snd.comp_continuousOn hp_cont)
  have hVd : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt V (V' s) (Ici s) s := fun s hs ↦
    (((hm_deriv s hs).const_mul 2.5).add (hx_deriv s hs)).congr_deriv (by dsimp [V']; ring)
  have hdec : ∀ s ∈ Ici (0 : ℝ), V s ≤ 0.036 → V' s ≤ -2e-7 * V s := fun s hs hVs ↦ by
    have hm_s := hm_pos s hs
    have hx_s := hx_pos s hs
    have hx_le : (p s).2 ≤ 0.036 := by dsimp [V] at hVs; linarith
    have hc_eq : hillClamp13 (p s).2 = hillPos 1 3 (p s).2 := by
      rw [hillClamp13, max_eq_left hx_s.le, min_eq_left (hx_le.trans (by norm_num))]
    have hhill_le : hillClamp13 (p s).2 ≤ 0.036 ^ 2 * (p s).2 := by
      rw [hc_eq, hillPos_def, Real.one_rpow, rpow_three]
      have hdiv : (p s).2 ^ 3 / (1 + (p s).2 ^ 3) ≤ (p s).2 ^ 3 :=
        div_le_self (by positivity) (by linarith [pow_nonneg hx_s.le 3])
      nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul hx_le hx_le hx_s.le (by norm_num))
        hx_s.le]
    dsimp [V, V']; nlinarith
  refine ⟨p, hp0, fun t ht ↦ ?_⟩
  have hbar := (ODE.le_of_hasDerivWithinAt_le_neg_below_barrier (μ := 2e-7) (B := 0.036)
    (by norm_num) (by norm_num) hV_cont hVd (by dsimp [V]; rw [hp0]; norm_num) hdec ht).2
  rw [sub_zero, show V 0 = 0.035 by dsimp [V]; rw [hp0]; norm_num] at hbar
  have hE_le : Real.exp (-2e-7 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [mem_Ici.mp ht])
  have hx_le1 : (p t).2 ≤ 1 := by
    have := hm_pos t ht
    dsimp [V] at hbar; linarith
  have hc_eq : hillClamp13 (p t).2 = hillPos 1 3 (p t).2 := by
    rw [hillClamp13, max_eq_left (hx_pos t ht).le, min_eq_left hx_le1]
  exact (hp_deriv t ht).congr_deriv (Prod.ext (by simp [clampedField, hc_eq]) rfl)

/-- Joint non-vacuity and trapping witness for the Hill autoregulation model from `(0.01, 0.01)`. -/
theorem example_autoregHill_table_trapping_witness :
    ∃ p : ℝ → ℝ × ℝ, p 0 = (0.01, 0.01) ∧
      (∀ t ∈ Ici (0 : ℝ),
        HasDerivWithinAt p (autoregHillField 0.003 0.001 0.002 0.00001 3 1 (p t)) (Ici 0) t) ∧
      (∀ t ≥ (0 : ℝ), 0 < (p t).1 ∧ 0 < (p t).2 ∧ (p t).2 ≤ 0.035 ∧ (p t).2 < 0.040 ∧
        2.5 * (p t).1 + (p t).2 ≤ 0.035 * Real.exp (-2e-7 * t)) ∧
      Tendsto p atTop (𝓝 (0, 0)) := by
  obtain ⟨p, hp0, hp⟩ := exists_autoregHill_table_sol_from_low_init
  obtain ⟨hbound, htend⟩ := autoregHill_table_trapping_from_low_init hp0 hp
  exact ⟨p, hp0, hp, hbound, htend⟩

end Papers.arxiv_2605_01056
