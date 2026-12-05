module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riccardo Consonni, Luca Magri, "Precursors
   of extreme events and critical transitions", arXiv:2604.12869 (v1),
   https://arxiv.org/abs/2604.12869v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_12869.CLVEquation
public import Papers.arxiv_2604_12869.FastSlowTangent
public import Papers.arxiv_2604_12869.InvariantSets
public import Papers.arxiv_2604_12869.LinearStability

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Order.Basic

/-!
# Adiabatic Condition, Dynamical Regimes, and Precursors of Extreme Events

This module formalizes Section VII (`\ref{sec: adiabatic condition and dynamical regimes}`), the
two precursor algorithms in Figures 3–4 (`\ref{angle_algo}`, `\ref{lambda_algo}`), and the
classification performance metrics in Section VIII.A of Riccardo Consonni and Luca Magri,
*Precursors of extreme events and critical transitions* (`arXiv:2604.12869v1`), working under
standard Lean axioms.

## Main declarations

- **Adiabatic Condition (`\label{sec:adiabatic_approx}`, Eq. `\label{adiabatic condition}`)**:
  `adiabaticRatio`, `IsAdiabatic`, `isAdiabatic_of_fastSlow_gap` (proving that a fast-slow
  spectral gap $\gamma_0 > 0$ with eigenvector drift $\|\dot{\mathbf{v}}\| \le C \varepsilon$
  fulfills the adiabatic condition for small $\varepsilon$), and `norm_sub_le_of_dissipative_pclo`
  (Gronwall tracking bound
  $\|\mathbf{w}(t)\| \le e^{-\gamma(t-t_0)}\|\mathbf{w}(t_0)\| + \delta/\gamma$ under forced
  PCLO dynamics).
- **Extreme Events, Critical Transitions, and Dynamical Regimes (`\ref{dynamical_regimes}`)**:
  `DynamicalRegime` (`.slow`, `.transition`, `.critical`), `IsExtremeEvent`,
  `IsCriticalTransition`, `IsSlowRegimeSpectrum`, `IsTransitionRegimeSpectrum`, and
  `IsCriticalRegimeSpectrum`, proving `IsCriticalTransition → IsExtremeEvent` and spectral
  separation of the three regimes.
- **Precursor 1 (Principal Angle, Figure 3 `\ref{angle_algo}`)**: `precursor1Indicator`
  ($|\cos \theta|$), `precursor1Trigger`, non-triggering in the normally hyperbolic slow regime
  (`not_precursor1Trigger_slow_regime`), and triggering upon fast-slow CLV alignment
  (`precursor1Trigger_of_collinear`).
- **Precursor 2 (ICLE–Eigenvalue Decoupling, Figure 4 `\ref{lambda_algo}`)**:
  `precursor2Indicator` ($|\mathrm{Re}(\sigma_{n+1}) - \lambda_{n+1}|$), `precursor2Trigger`,
  vanishing in the slow regime (`precursor2Indicator_eq_zero_of_eigenvector`), and triggering both
  upon collapse onto the slow kernel (`precursor2Trigger_of_collapse_to_slow_kernel`) and upon
  complex-conjugate rotational decoupling (`precursor2Trigger_of_complex_rotation`).
- **Classification Metrics (Section VIII.A)**: `precisionRate`, `recallRate`, `f1Score`, and
  `perfect_precursor_metrics` ($P = R = F_1 = 1$ when $\mathrm{FP} = \mathrm{FN} = 0$).
-/

@[expose] public section

namespace Papers.arxiv_2604_12869

open scoped InnerProductSpace

/-! ### Section VII.A: The Adiabatic Condition and Quantitative Tracking -/

/-- The adiabatic ratio `‖v̇‖ / |μ̃|` measuring the rate of eigenvector variation relative to the
smallest nonzero PCLO spectral-gap magnitude `|μ̃|` (Eq. `\label{adiabatic condition}`). -/
noncomputable def adiabaticRatio (vDotNorm spectralGap : ℝ) : ℝ :=
  vDotNorm / spectralGap

theorem adiabaticRatio_def (vDotNorm spectralGap : ℝ) :
    adiabaticRatio vDotNorm spectralGap = vDotNorm / spectralGap :=
  rfl

theorem adiabaticRatio_nonneg {vDotNorm spectralGap : ℝ}
    (hv : 0 ≤ vDotNorm) (hγ : 0 ≤ spectralGap) :
    0 ≤ adiabaticRatio vDotNorm spectralGap :=
  div_nonneg hv hγ

/-- The adiabatic condition `‖v̇‖ / |μ̃| < tol` with strictly positive spectral gap `|μ̃| > 0`
and tolerance `tol > 0`. -/
def IsAdiabatic (vDotNorm spectralGap tol : ℝ) : Prop :=
  0 < spectralGap ∧ 0 < tol ∧ adiabaticRatio vDotNorm spectralGap < tol

@[simp, grind =]
theorem isAdiabatic_iff (vDotNorm spectralGap tol : ℝ) :
    IsAdiabatic vDotNorm spectralGap tol ↔
      0 < spectralGap ∧ 0 < tol ∧ vDotNorm / spectralGap < tol :=
  Iff.rfl

/-- **Fast-Slow Spectral-Gap Adiabatic Theorem**: if the eigenvector drift satisfies
`‖v̇‖ ≤ C * ε` (`0 < C`) and the PCLO spectral gap satisfies `γ₀ ≤ spectralGap` (`0 < γ₀`), then
for every tolerance `tol > 0` and every `ε < tol * γ₀ / C`, the adiabatic condition
`IsAdiabatic vDotNorm spectralGap tol` holds. -/
theorem isAdiabatic_of_fastSlow_gap {vDotNorm spectralGap C γ₀ ε tol : ℝ}
    (hC : 0 < C) (hγ₀ : 0 < γ₀) (htol : 0 < tol)
    (hdrift : vDotNorm ≤ C * ε) (hgap : γ₀ ≤ spectralGap)
    (hsmall : ε < tol * γ₀ / C) :
    IsAdiabatic vDotNorm spectralGap tol := by
  have hγ : 0 < spectralGap := lt_of_lt_of_le hγ₀ hgap
  refine ⟨hγ, htol, ?_⟩
  rw [adiabaticRatio_def, div_lt_iff₀ hγ]
  have hCε : C * ε < tol * γ₀ := (lt_div_iff₀' hC).mp hsmall
  have htol_le : tol * γ₀ ≤ tol * spectralGap := mul_le_mul_of_nonneg_left hgap htol.le
  linarith

private lemma deriv_exp_mul_norm_sq_sub_le {d : ℕ}
    {J : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {v vDot w : ℝ → EuclideanSpace ℝ (Fin d)}
    {γ δ η t₀ s : ℝ}
    (hγ : 0 < γ) (hδ : 0 ≤ δ) (hη : 0 < η) (hs : t₀ ≤ s)
    (hw : HasDerivAt w (pclo (J s) (v s) (w s) - vDot s) s)
    (hdiss : ⟪pclo (J s) (v s) (w s), w s⟫_ℝ ≤ -γ * ‖w s‖ ^ 2)
    (hvDot : ‖vDot s‖ ≤ δ) :
    let R : ℝ → ℝ := fun τ ↦
      Real.exp (γ * t₀) * ‖w t₀‖ + (δ / γ) * (Real.exp (γ * τ) - Real.exp (γ * t₀)) +
        η * (τ - t₀ + 1)
    let H : ℝ → ℝ := fun τ ↦ Real.exp (2 * γ * τ) * ‖w τ‖ ^ 2 - R τ ^ 2
    ∃ H' : ℝ, HasDerivAt H H' s ∧
      (H s = 0 → H' < 0) := by
  dsimp only
  set R : ℝ → ℝ := fun τ ↦
    Real.exp (γ * t₀) * ‖w t₀‖ + (δ / γ) * (Real.exp (γ * τ) - Real.exp (γ * t₀)) +
      η * (τ - t₀ + 1)
  have hR_pos : 0 < R s := by
    have h1 : 0 ≤ Real.exp (γ * t₀) * ‖w t₀‖ := mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
    have hexp_ge : Real.exp (γ * t₀) ≤ Real.exp (γ * s) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs hγ.le)
    have h2 : 0 ≤ (δ / γ) * (Real.exp (γ * s) - Real.exp (γ * t₀)) :=
      mul_nonneg (div_nonneg hδ hγ.le) (sub_nonneg.mpr hexp_ge)
    have h3 : 0 < η * (s - t₀ + 1) := mul_pos hη (by linarith)
    dsimp [R]
    linarith
  have hexp2 : HasDerivAt (fun τ : ℝ ↦ Real.exp (2 * γ * τ))
      (Real.exp (2 * γ * s) * (2 * γ)) s := by
    simpa using ((hasDerivAt_id s).const_mul (2 * γ)).exp
  have hnorm2 : HasDerivAt (fun τ : ℝ ↦ ‖w τ‖ ^ 2)
      (2 * ⟪w s, pclo (J s) (v s) (w s) - vDot s⟫_ℝ) s := hw.norm_sq
  have hterm1 : HasDerivAt (fun τ : ℝ ↦ Real.exp (2 * γ * τ) * ‖w τ‖ ^ 2)
      ((Real.exp (2 * γ * s) * (2 * γ)) * ‖w s‖ ^ 2 +
        Real.exp (2 * γ * s) * (2 * ⟪w s, pclo (J s) (v s) (w s) - vDot s⟫_ℝ)) s :=
    hexp2.mul hnorm2
  have hexp1 : HasDerivAt (fun τ : ℝ ↦ Real.exp (γ * τ)) (Real.exp (γ * s) * γ) s := by
    simpa using ((hasDerivAt_id s).const_mul γ).exp
  have hR_deriv : HasDerivAt R ((δ / γ) * (Real.exp (γ * s) * γ) + η * 1) s := by
    have h1 : HasDerivAt (fun τ : ℝ ↦ Real.exp (γ * t₀) * ‖w t₀‖ +
        (δ / γ) * (Real.exp (γ * τ) - Real.exp (γ * t₀)))
        ((δ / γ) * (Real.exp (γ * s) * γ)) s :=
      ((hexp1.sub_const _).const_mul (δ / γ)).const_add _
    have h2 : HasDerivAt (fun τ : ℝ ↦ η * (τ - t₀ + 1)) (η * 1) s :=
      (((hasDerivAt_id s).sub_const t₀).add_const 1).const_mul η
    exact h1.add h2
  have hterm2 : HasDerivAt (fun τ : ℝ ↦ R τ ^ 2)
      (2 * R s ^ 1 * ((δ / γ) * (Real.exp (γ * s) * γ) + η * 1)) s :=
    hR_deriv.pow 2
  refine ⟨_, hterm1.sub hterm2, ?_⟩
  intro hH0
  have hsq_eq : (Real.exp (γ * s) * ‖w s‖) ^ 2 = R s ^ 2 := by
    have hexp_sq : Real.exp (γ * s) ^ 2 = Real.exp (2 * γ * s) := by
      rw [← Real.exp_nat_mul]
      ring_nf
    calc
      (Real.exp (γ * s) * ‖w s‖) ^ 2 = Real.exp (γ * s) ^ 2 * ‖w s‖ ^ 2 := by ring
      _ = Real.exp (2 * γ * s) * ‖w s‖ ^ 2 := by rw [hexp_sq]
      _ = R s ^ 2 := sub_eq_zero.mp hH0
  have hlin_eq : Real.exp (γ * s) * ‖w s‖ = R s := by
    have hlhs_nonneg : 0 ≤ Real.exp (γ * s) * ‖w s‖ :=
      mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
    nlinarith
  have hinner_split : ⟪w s, pclo (J s) (v s) (w s) - vDot s⟫_ℝ =
      ⟪pclo (J s) (v s) (w s), w s⟫_ℝ - ⟪w s, vDot s⟫_ℝ := by
    rw [inner_sub_right, real_inner_comm (w s)]
  have hcs : -⟪w s, vDot s⟫_ℝ ≤ δ * ‖w s‖ := by
    have h1 : |⟪w s, vDot s⟫_ℝ| ≤ ‖w s‖ * ‖vDot s‖ := abs_real_inner_le_norm (w s) (vDot s)
    have h2 : -⟪w s, vDot s⟫_ℝ ≤ |⟪w s, vDot s⟫_ℝ| := neg_le_abs _
    have h3 : ‖w s‖ * ‖vDot s‖ ≤ ‖w s‖ * δ := mul_le_mul_of_nonneg_left hvDot (norm_nonneg _)
    linarith
  have hdiss_comb : 2 * γ * ‖w s‖ ^ 2 + 2 * ⟪w s, pclo (J s) (v s) (w s) - vDot s⟫_ℝ ≤
      2 * δ * ‖w s‖ := by
    linarith
  have hexp2_pos : 0 < Real.exp (2 * γ * s) := Real.exp_pos _
  have hfirst_le : (Real.exp (2 * γ * s) * (2 * γ)) * ‖w s‖ ^ 2 +
      Real.exp (2 * γ * s) * (2 * ⟪w s, pclo (J s) (v s) (w s) - vDot s⟫_ℝ) ≤
      2 * δ * Real.exp (γ * s) * (Real.exp (γ * s) * ‖w s‖) := by
    have hexp_sq : Real.exp (2 * γ * s) = Real.exp (γ * s) * Real.exp (γ * s) := by
      rw [← Real.exp_add]
      ring_nf
    calc
      (Real.exp (2 * γ * s) * (2 * γ)) * ‖w s‖ ^ 2 +
          Real.exp (2 * γ * s) * (2 * ⟪w s, pclo (J s) (v s) (w s) - vDot s⟫_ℝ)
        = Real.exp (2 * γ * s) *
            (2 * γ * ‖w s‖ ^ 2 + 2 * ⟪w s, pclo (J s) (v s) (w s) - vDot s⟫_ℝ) := by ring
      _ ≤ Real.exp (2 * γ * s) * (2 * δ * ‖w s‖) :=
            mul_le_mul_of_nonneg_left hdiss_comb hexp2_pos.le
      _ = 2 * δ * Real.exp (γ * s) * (Real.exp (γ * s) * ‖w s‖) := by
            rw [hexp_sq]
            ring
  have hsecond_eq : 2 * R s ^ 1 * ((δ / γ) * (Real.exp (γ * s) * γ) + η * 1) =
      2 * δ * Real.exp (γ * s) * R s + 2 * η * R s := by
    have hdiv : (δ / γ) * (Real.exp (γ * s) * γ) = δ * Real.exp (γ * s) := by
      field_simp [hγ.ne']
    rw [pow_one, hdiv]
    ring
  rw [hsecond_eq, hlin_eq] at *
  have hηR : 0 < 2 * η * R s := mul_pos (mul_pos (by norm_num) hη) hR_pos
  linarith

/-- **Adiabatic Tracking Bound under Forced PCLO Dynamics**: if the deviation `w(s)` from a
slowly varying eigenvector `v(s)` solves `ẇ(s) = pclo (J s) (v s) (w s) - v̇(s)` on `[t₀, t]`
with PCLO dissipation rate `γ > 0` (`⟪pclo (J s) (v s) (w s), w s⟫ ≤ -γ ‖w s‖^2`) and bounded
eigenvector drift `‖v̇(s)‖ ≤ δ`, then
`‖w t‖ ≤ exp(-γ (t - t₀)) * ‖w t₀‖ + δ / γ`. -/
theorem norm_sub_le_of_dissipative_pclo {d : ℕ}
    {J : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {v vDot w : ℝ → EuclideanSpace ℝ (Fin d)}
    {γ δ t₀ t : ℝ} (hγ : 0 < γ) (hδ : 0 ≤ δ) (ht : t₀ ≤ t)
    (hw : ∀ s ∈ Set.Icc t₀ t, HasDerivAt w (pclo (J s) (v s) (w s) - vDot s) s)
    (hdiss : ∀ s ∈ Set.Icc t₀ t, ⟪pclo (J s) (v s) (w s), w s⟫_ℝ ≤ -γ * ‖w s‖ ^ 2)
    (hvDot : ∀ s ∈ Set.Icc t₀ t, ‖vDot s‖ ≤ δ) :
    ‖w t‖ ≤ Real.exp (-γ * (t - t₀)) * ‖w t₀‖ + δ / γ := by
  have hη_bound : ∀ η : ℝ, 0 < η →
      Real.exp (2 * γ * t) * ‖w t‖ ^ 2 ≤
        (Real.exp (γ * t₀) * ‖w t₀‖ + (δ / γ) * (Real.exp (γ * t) - Real.exp (γ * t₀)) +
          η * (t - t₀ + 1)) ^ 2 := by
    intro η hη
    let R : ℝ → ℝ := fun τ ↦
      Real.exp (γ * t₀) * ‖w t₀‖ + (δ / γ) * (Real.exp (γ * τ) - Real.exp (γ * t₀)) +
        η * (τ - t₀ + 1)
    let H : ℝ → ℝ := fun τ ↦ Real.exp (2 * γ * τ) * ‖w τ‖ ^ 2 - R τ ^ 2
    by_contra hpos
    push Not at hpos
    have hH_gt : 0 < H t := sub_pos.mpr hpos
    have hH_cont : ContinuousOn H (Set.Icc t₀ t) := by
      have hw_cont : ContinuousOn w (Set.Icc t₀ t) := fun s hs ↦
        (hw s hs).continuousAt.continuousWithinAt
      have hR_cont : Continuous R := by
        unfold R
        fun_prop
      exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        (hw_cont.norm.pow 2)).sub (hR_cont.pow 2).continuousOn
    let S : Set ℝ := {s ∈ Set.Icc t₀ t | 0 ≤ H s}
    have hS_closed : IsClosed S :=
      hH_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have ht_mem : t ∈ S := ⟨⟨ht, le_rfl⟩, hH_gt.le⟩
    have hS_bdd : BddBelow S := ⟨t₀, fun _ hs ↦ hs.1.1⟩
    have hsStar_mem : sInf S ∈ S := hS_closed.csInf_mem ⟨t, ht_mem⟩ hS_bdd
    set sStar : ℝ := sInf S
    have hRt₀ : R t₀ = Real.exp (γ * t₀) * ‖w t₀‖ + η := by
      simp [R]
    have hHt₀ : H t₀ < 0 := by
      have hexp_sq : Real.exp (2 * γ * t₀) = Real.exp (γ * t₀) ^ 2 := by
        rw [← Real.exp_nat_mul]
        ring_nf
      have hnonneg : 0 ≤ Real.exp (γ * t₀) * ‖w t₀‖ :=
        mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
      dsimp [H]
      rw [hRt₀, hexp_sq]
      nlinarith
    have hsStar_gt : t₀ < sStar := by
      rcases eq_or_lt_of_le hsStar_mem.1.1 with heq | hlt
      · exfalso
        have h0 := hsStar_mem.2
        rw [← heq] at h0
        linarith
      · exact hlt
    obtain ⟨H', hH'_deriv₀, hH'_neg⟩ :=
      deriv_exp_mul_norm_sq_sub_le hγ hδ hη hsStar_mem.1.1
        (hw sStar hsStar_mem.1) (hdiss sStar hsStar_mem.1) (hvDot sStar hsStar_mem.1)
    have hH'_deriv : HasDerivAt H H' sStar := hH'_deriv₀
    have hHsStar_eq : H sStar = 0 := by
      apply le_antisymm _ hsStar_mem.2
      by_contra hgt
      push Not at hgt
      have hcont_at : ContinuousAt H sStar := hH'_deriv.continuousAt
      rw [Metric.continuousAt_iff] at hcont_at
      obtain ⟨r, hr_pos, hr⟩ := hcont_at (H sStar / 2) (by linarith)
      have hmid : max t₀ (sStar - r / 2) < sStar := max_lt hsStar_gt (by linarith)
      have hmid_mem : max t₀ (sStar - r / 2) ∈ S := by
        refine ⟨⟨le_max_left _ _, le_trans (le_of_lt hmid) hsStar_mem.1.2⟩, ?_⟩
        have hdist : dist (max t₀ (sStar - r / 2)) sStar < r := by
          rw [Real.dist_eq, abs_lt]
          constructor <;> linarith [le_max_left t₀ (sStar - r / 2), le_max_right t₀ (sStar - r / 2)]
        have hval := hr hdist
        rw [Real.dist_eq, abs_lt] at hval
        linarith
      exact not_lt_of_ge (csInf_le hS_bdd hmid_mem) hmid
    have hH'_strict_neg : H' < 0 := hH'_neg hHsStar_eq
    have hgt_left : ∀ᶠ s in nhdsWithin sStar (Set.Iio sStar), H sStar < H s := by
      have hslope₀ : Filter.Tendsto (slope H sStar)
          (nhdsWithin sStar (Set.Iio sStar)) (nhds H') :=
        (hasDerivAt_iff_tendsto_slope.mp hH'_deriv).mono_left
          (nhdsWithin_mono sStar fun _ hx ↦ ne_of_lt (Set.mem_Iio.mp hx))
      have hslope_eq : slope H sStar = fun s ↦ (s - sStar)⁻¹ * (H s - H sStar) := by
        ext s
        rw [slope_def_field, div_eq_inv_mul]
      have hslope : Filter.Tendsto (fun s ↦ (s - sStar)⁻¹ * (H s - H sStar))
          (nhdsWithin sStar (Set.Iio sStar)) (nhds H') := by
        rwa [hslope_eq] at hslope₀
      have hev_neg : ∀ᶠ s in nhdsWithin sStar (Set.Iio sStar),
          (s - sStar)⁻¹ * (H s - H sStar) < 0 :=
        hslope.eventually (Iio_mem_nhds hH'_strict_neg)
      filter_upwards [hev_neg, self_mem_nhdsWithin] with s hs_neg hs_lt
      have hs_sub_neg : s - sStar < 0 := sub_neg.mpr (Set.mem_Iio.mp hs_lt)
      have hinv_neg : (s - sStar)⁻¹ < 0 := inv_lt_zero.mpr hs_sub_neg
      have hdiff_pos : 0 < H s - H sStar := pos_of_mul_neg_right hs_neg hinv_neg.le
      linarith
    have hcontra : ∀ s ∈ Set.Ioo t₀ sStar, H s < 0 := by
      intro s hs
      by_contra hge
      push Not at hge
      have hs_mem : s ∈ S := ⟨⟨hs.1.le, le_trans hs.2.le hsStar_mem.1.2⟩, hge⟩
      exact not_lt_of_ge (csInf_le hS_bdd hs_mem) hs.2
    have hev_t₀ : ∀ᶠ s in nhdsWithin sStar (Set.Iio sStar), s ∈ Set.Ioo t₀ sStar := by
      filter_upwards [Ioo_mem_nhdsLT hsStar_gt] with s hs using hs
    obtain ⟨s₁, hs₁_gt, hs₁_ioo⟩ := (hgt_left.and hev_t₀).exists
    have h1 := hcontra s₁ hs₁_ioo
    linarith
  have hsq_le : Real.exp (2 * γ * t) * ‖w t‖ ^ 2 ≤
      (Real.exp (γ * t₀) * ‖w t₀‖ + (δ / γ) * (Real.exp (γ * t) - Real.exp (γ * t₀))) ^ 2 := by
    set A : ℝ := Real.exp (2 * γ * t) * ‖w t‖ ^ 2
    set B : ℝ := Real.exp (γ * t₀) * ‖w t₀‖ + (δ / γ) * (Real.exp (γ * t) - Real.exp (γ * t₀))
    by_contra hgt
    push Not at hgt
    have hB_nonneg : 0 ≤ B := by
      have hexp_ge : Real.exp (γ * t₀) ≤ Real.exp (γ * t) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht hγ.le)
      exact add_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
        (mul_nonneg (div_nonneg hδ hγ.le) (sub_nonneg.mpr hexp_ge))
    have hc_pos : 0 < t - t₀ + 1 := by linarith
    have hdiff_pos : 0 < A - B ^ 2 := sub_pos.mpr hgt
    set M : ℝ := (A - B ^ 2) / ((2 * B + t - t₀ + 1) * (t - t₀ + 1))
    have hden_pos : 0 < (2 * B + t - t₀ + 1) * (t - t₀ + 1) := by nlinarith
    have hM_pos : 0 < M := div_pos hdiff_pos hden_pos
    set η : ℝ := min 1 (M / 2)
    have hη_pos : 0 < η := lt_min zero_lt_one (half_pos hM_pos)
    have hη_le_one : η ≤ 1 := min_le_left _ _
    have hη_lt_M : η < M := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hM_pos)
    have hb : A ≤ (B + η * (t - t₀ + 1)) ^ 2 := hη_bound η hη_pos
    have hexp_b : (B + η * (t - t₀ + 1)) ^ 2 =
        B ^ 2 + η * (t - t₀ + 1) * (2 * B + η * (t - t₀ + 1)) := by ring
    rw [hexp_b] at hb
    have hstep : η * (t - t₀ + 1) * (2 * B + η * (t - t₀ + 1)) ≤
        η * ((2 * B + t - t₀ + 1) * (t - t₀ + 1)) := by
      have h1 : 2 * B + η * (t - t₀ + 1) ≤ 2 * B + t - t₀ + 1 := by nlinarith
      have h2 : 0 ≤ η * (t - t₀ + 1) := mul_nonneg hη_pos.le hc_pos.le
      calc
        η * (t - t₀ + 1) * (2 * B + η * (t - t₀ + 1))
          ≤ η * (t - t₀ + 1) * (2 * B + t - t₀ + 1) := mul_le_mul_of_nonneg_left h1 h2
        _ = η * ((2 * B + t - t₀ + 1) * (t - t₀ + 1)) := by ring
    have hprod_lt : η * ((2 * B + t - t₀ + 1) * (t - t₀ + 1)) < A - B ^ 2 :=
      (lt_div_iff₀ hden_pos).mp hη_lt_M
    linarith
  have hexp_sq : Real.exp (2 * γ * t) * ‖w t‖ ^ 2 = (Real.exp (γ * t) * ‖w t‖) ^ 2 := by
    have h1 : Real.exp (2 * γ * t) = Real.exp (γ * t) ^ 2 := by
      rw [← Real.exp_nat_mul]
      ring_nf
    rw [h1]
    ring
  rw [hexp_sq] at hsq_le
  have hB_nonneg : 0 ≤ Real.exp (γ * t₀) * ‖w t₀‖ +
      (δ / γ) * (Real.exp (γ * t) - Real.exp (γ * t₀)) := by
    have hexp_ge : Real.exp (γ * t₀) ≤ Real.exp (γ * t) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht hγ.le)
    exact add_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
      (mul_nonneg (div_nonneg hδ hγ.le) (sub_nonneg.mpr hexp_ge))
  have hlin_le : Real.exp (γ * t) * ‖w t‖ ≤
      Real.exp (γ * t₀) * ‖w t₀‖ + (δ / γ) * (Real.exp (γ * t) - Real.exp (γ * t₀)) := by
    nlinarith [mul_nonneg (Real.exp_pos (γ * t)).le (norm_nonneg (w t))]
  have hexp_pos : 0 < Real.exp (γ * t) := Real.exp_pos _
  have hdiv : ‖w t‖ ≤ (Real.exp (γ * t₀) * ‖w t₀‖ +
      (δ / γ) * (Real.exp (γ * t) - Real.exp (γ * t₀))) / Real.exp (γ * t) :=
    (le_div_iff₀' hexp_pos).mpr hlin_le
  have hrearr : (Real.exp (γ * t₀) * ‖w t₀‖ +
      (δ / γ) * (Real.exp (γ * t) - Real.exp (γ * t₀))) / Real.exp (γ * t) =
      Real.exp (-γ * (t - t₀)) * ‖w t₀‖ +
        (δ / γ) * (1 - Real.exp (-γ * (t - t₀))) := by
    have hratio : Real.exp (γ * t₀) / Real.exp (γ * t) = Real.exp (-γ * (t - t₀)) := by
      rw [← Real.exp_sub]
      congr 1
      ring
    rw [add_div, mul_div_right_comm, hratio, mul_div_assoc, sub_div,
      div_self hexp_pos.ne', hratio]
  have htail : (δ / γ) * (1 - Real.exp (-γ * (t - t₀))) ≤ δ / γ := by
    have h1 : 1 - Real.exp (-γ * (t - t₀)) ≤ 1 := by
      linarith [Real.exp_pos (-γ * (t - t₀))]
    nlinarith [div_nonneg hδ hγ.le]
  linarith

/-! ### Section VII.B–C: Extreme Events, Critical Transitions, and Dynamical Regimes -/

/-- The three dynamical regimes preceding an extreme event or critical transition in a
fast-slow system (Section VII.C, Figure 5 `\ref{fig: manifold}`). -/
inductive DynamicalRegime : Type
  | slow
  | transition
  | critical
  deriving DecidableEq, Repr

/-- An extreme event occurs in a fast-slow system when the slow manifold loses local stability,
i.e., at least one fast Jacobian eigenvalue has strictly positive real part
(`\ref{sec: definition of extreme event}`). -/
def IsExtremeEvent {m : ℕ} (fastEig : Fin m → ℂ) : Prop :=
  ∃ k : Fin m, 0 < (fastEig k).re

@[simp, grind =]
theorem isExtremeEvent_iff {m : ℕ} (fastEig : Fin m → ℂ) :
    IsExtremeEvent fastEig ↔ ∃ k : Fin m, 0 < (fastEig k).re :=
  Iff.rfl

/-- A critical transition occurs when an extreme event is accompanied by a bifurcation of the
slow dynamics to another stable slow branch (`\ref{sec: definition of extreme event}`). -/
def IsCriticalTransition {m : ℕ} (fastEig : Fin m → ℂ) (branchSwitch : Prop) : Prop :=
  IsExtremeEvent fastEig ∧ branchSwitch

/-- Every critical transition is a subset of extreme events. -/
theorem isCriticalTransition_imp_isExtremeEvent {m : ℕ}
    {fastEig : Fin m → ℂ} {branchSwitch : Prop}
    (h : IsCriticalTransition fastEig branchSwitch) :
    IsExtremeEvent fastEig :=
  h.1

/-- Spectral characterization of the **slow regime**: all fast eigenvalues have strictly
negative real part (`Re(η_k) < 0`), so the critical manifold is locally attracting. -/
def IsSlowRegimeSpectrum {m : ℕ} (fastEig : Fin m → ℂ) : Prop :=
  ∀ k : Fin m, (fastEig k).re < 0

/-- Spectral characterization of the **transition regime**: all fast eigenvalues satisfy
`Re(η_k) ≤ band` while at least one fast eigenvalue enters the near-neutral `O(ε)` band
`-band ≤ Re(η_k)` around zero. -/
def IsTransitionRegimeSpectrum {m : ℕ} (fastEig : Fin m → ℂ) (band : ℝ) : Prop :=
  (∀ k : Fin m, (fastEig k).re ≤ band) ∧ (∃ k : Fin m, -band ≤ (fastEig k).re)

/-- Spectral characterization of the **critical regime**: at least one fast eigenvalue becomes
unstable beyond the `O(ε)` band (`band < Re(η_k)`). -/
def IsCriticalRegimeSpectrum {m : ℕ} (fastEig : Fin m → ℂ) (band : ℝ) : Prop :=
  ∃ k : Fin m, band < (fastEig k).re

/-- In the slow regime, no extreme event occurs. -/
theorem not_isExtremeEvent_of_isSlowRegimeSpectrum {m : ℕ}
    {fastEig : Fin m → ℂ} (hslow : IsSlowRegimeSpectrum fastEig) :
    ¬ IsExtremeEvent fastEig := by
  rintro ⟨k, hk⟩
  exact not_lt_of_ge (hslow k).le hk

/-- In the critical regime (`0 ≤ band`), an extreme event occurs. -/
theorem isExtremeEvent_of_isCriticalRegimeSpectrum {m : ℕ}
    {fastEig : Fin m → ℂ} {band : ℝ} (hband : 0 ≤ band)
    (hcrit : IsCriticalRegimeSpectrum fastEig band) :
    IsExtremeEvent fastEig := by
  rcases hcrit with ⟨k, hk⟩
  exact ⟨k, lt_of_le_of_lt hband hk⟩

/-- For `0 ≤ band`, the slow and critical spectral regimes are disjoint. -/
theorem not_isCriticalRegimeSpectrum_of_isSlowRegimeSpectrum {m : ℕ}
    {fastEig : Fin m → ℂ} {band : ℝ} (hband : 0 ≤ band)
    (hslow : IsSlowRegimeSpectrum fastEig) :
    ¬ IsCriticalRegimeSpectrum fastEig band := by
  rintro ⟨k, hk⟩
  linarith [hslow k]

/-! ### Precursor 1: Principal-Angle Alignment Indicator (Figure 3, `\ref{angle_algo}`) -/

/-- Principal-angle precursor indicator `|cos θ|` between a fast CLV `u_fast` and a slow CLV
`u_slow` (Figure 3, Step 6 of Precursor 1). -/
noncomputable def precursor1Indicator {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (u_fast u_slow : V) : ℝ :=
  |Real.cos (InnerProductGeometry.angle u_fast u_slow)|

theorem precursor1Indicator_def {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (u_fast u_slow : V) :
    precursor1Indicator u_fast u_slow =
      |Real.cos (InnerProductGeometry.angle u_fast u_slow)| :=
  rfl

/-- Precursor 1 forewarns an incoming extreme event when `|cos θ| > α` for a chosen threshold `α`
(Figure 3, Steps 6–7). -/
def precursor1Trigger {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (u_fast u_slow : V) (α : ℝ) : Prop :=
  α < precursor1Indicator u_fast u_slow

@[simp, grind =]
theorem precursor1Trigger_iff {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (u_fast u_slow : V) (α : ℝ) :
    precursor1Trigger u_fast u_slow α ↔
      α < |Real.cos (InnerProductGeometry.angle u_fast u_slow)| :=
  Iff.rfl

/-- The Precursor 1 indicator `|cos θ|` is bounded above by `1`. -/
theorem precursor1Indicator_le_one {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (u_fast u_slow : V) :
    precursor1Indicator u_fast u_slow ≤ 1 :=
  Real.abs_cos_le_one _

/-- Whenever `0 < θ` and `θ < π`, the Precursor 1 indicator `|cos θ|` is strictly less than `1`. -/
theorem precursor1Indicator_lt_one_of_angle_mem_Ioo {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {u_fast u_slow : V}
    (hpos : 0 < InnerProductGeometry.angle u_fast u_slow)
    (hlt : InnerProductGeometry.angle u_fast u_slow < Real.pi) :
    precursor1Indicator u_fast u_slow < 1 := by
  rw [precursor1Indicator_def, abs_lt]
  refine ⟨?_, ?_⟩
  · have hcos := Real.cos_lt_cos_of_nonneg_of_le_pi hpos.le le_rfl hlt
    simpa using hcos
  · have hcos := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl
      (InnerProductGeometry.angle_le_pi u_fast u_slow) hpos
    simpa using hcos

/-- **Slow-Regime Transversality Bound for Precursor 1**: when `u_fast ∈ E_f` and `u_slow ∈ E_s`
are nonzero fast and slow CLVs in the slow regime on a normally hyperbolic critical manifold,
their principal angle lies in `(0, π)`, so `|cos θ| < 1` and Precursor 1 does not trigger for any
threshold `α ≥ |cos θ|`. -/
theorem not_precursor1Trigger_slow_regime {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin m) (Fin n) ℝ)
    {u_fast u_slow : EuclideanSpace ℝ (Fin m ⊕ Fin n)}
    (hu_fast : u_fast ∈ fastEigenspace m n) (hu_slow : u_slow ∈ slowEigenspace A B)
    (hfast_ne : u_fast ≠ 0) (hslow_ne : u_slow ≠ 0) :
    precursor1Indicator u_fast u_slow < 1 ∧
      ∀ {α : ℝ}, precursor1Indicator u_fast u_slow ≤ α →
        ¬ precursor1Trigger u_fast u_slow α := by
  have hpos : 0 < InnerProductGeometry.angle u_fast u_slow :=
    pos_angle_fast_slow A B hu_fast hu_slow hfast_ne hslow_ne
  have hlt_pi : InnerProductGeometry.angle u_fast u_slow < Real.pi := by
    refine lt_of_le_of_ne (InnerProductGeometry.angle_le_pi u_fast u_slow) ?_
    intro hpi
    obtain ⟨_, r, _, hru⟩ := InnerProductGeometry.angle_eq_pi_iff.mp hpi
    have hslow_in_fast : u_slow ∈ fastEigenspace m n :=
      hru ▸ (fastEigenspace m n).smul_mem r hu_fast
    have hbot : u_slow ∈ fastEigenspace m n ⊓ slowEigenspace A B := ⟨hslow_in_fast, hu_slow⟩
    rw [(isCompl_fastEigenspace_slowEigenspace A B).inf_eq_bot, Submodule.mem_bot] at hbot
    exact hslow_ne hbot
  have hlt1 := precursor1Indicator_lt_one_of_angle_mem_Ioo hpos hlt_pi
  exact ⟨hlt1, fun hα htrig ↦ not_lt_of_ge hα htrig⟩

/-- **Critical/Transition Tangency Trigger for Precursor 1**: when fast and slow CLVs become
collinear (`u_slow = r • u_fast` with `r ≠ 0` and `u_fast ≠ 0`), `|cos θ| = 1`, so Precursor 1
triggers for every threshold `α < 1`. -/
theorem precursor1Trigger_of_collinear {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {u_fast u_slow : V} (hfast_ne : u_fast ≠ 0)
    {r : ℝ} (hr : r ≠ 0) (hcol : u_slow = r • u_fast) :
    precursor1Indicator u_fast u_slow = 1 ∧
      ∀ {α : ℝ}, α < 1 → precursor1Trigger u_fast u_slow α := by
  have hind : precursor1Indicator u_fast u_slow = 1 := by
    rw [precursor1Indicator_def, hcol]
    rcases lt_or_gt_of_ne hr with hneg | hpos
    · rw [InnerProductGeometry.angle_smul_right_of_neg u_fast u_fast hneg,
        InnerProductGeometry.angle_self_neg_of_ne_zero hfast_ne, Real.cos_pi]
      norm_num
    · rw [InnerProductGeometry.angle_smul_right_of_pos u_fast u_fast hpos,
        InnerProductGeometry.angle_self hfast_ne, Real.cos_zero]
      norm_num
  exact ⟨hind, fun hα ↦ by simpa [precursor1Trigger, hind] using hα⟩

/-! ### Precursor 2: ICLE–Eigenvalue Decoupling Indicator (Figure 4, `\ref{lambda_algo}`) -/

/-- ICLE–eigenvalue decoupling indicator `|Re(σ_{n+1}) - λ_{n+1}|` comparing the real part of
the first fast Jacobian eigenvalue `σ_{n+1}` with the first fast ICLE `λ_{n+1} = ile J u_{n+1}`
(Figure 4, Step 8 of Precursor 2). -/
noncomputable def precursor2Indicator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J : Matrix ι ι ℝ) (σ_fast : ℂ) (u_fast : EuclideanSpace ℝ ι) : ℝ :=
  |σ_fast.re - ⟪Matrix.toEuclideanLin J u_fast, u_fast⟫_ℝ / ‖u_fast‖ ^ 2|

theorem precursor2Indicator_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J : Matrix ι ι ℝ) (σ_fast : ℂ) (u_fast : EuclideanSpace ℝ ι) :
    precursor2Indicator J σ_fast u_fast =
      |σ_fast.re - ⟪Matrix.toEuclideanLin J u_fast, u_fast⟫_ℝ / ‖u_fast‖ ^ 2| :=
  rfl

theorem precursor2Indicator_eq_abs_sub_ile {d : ℕ}
    (J : Matrix (Fin d) (Fin d) ℝ) (σ_fast : ℂ) (u_fast : EuclideanSpace ℝ (Fin d)) :
    precursor2Indicator J σ_fast u_fast = |σ_fast.re - ile J u_fast| :=
  rfl

theorem precursor2Indicator_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J : Matrix ι ι ℝ) (σ_fast : ℂ) (u_fast : EuclideanSpace ℝ ι) :
    0 ≤ precursor2Indicator J σ_fast u_fast :=
  abs_nonneg _

/-- Precursor 2 forewarns an incoming extreme event when `|Re(σ_{n+1}) - λ_{n+1}| > α` for a
chosen threshold `α` (Figure 4, Steps 8–9). -/
def precursor2Trigger {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J : Matrix ι ι ℝ) (σ_fast : ℂ) (u_fast : EuclideanSpace ℝ ι) (α : ℝ) : Prop :=
  α < precursor2Indicator J σ_fast u_fast

@[simp, grind =]
theorem precursor2Trigger_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J : Matrix ι ι ℝ) (σ_fast : ℂ) (u_fast : EuclideanSpace ℝ ι) (α : ℝ) :
    precursor2Trigger J σ_fast u_fast α ↔
      α < |σ_fast.re - ⟪Matrix.toEuclideanLin J u_fast, u_fast⟫_ℝ / ‖u_fast‖ ^ 2| :=
  Iff.rfl

/-- **Slow-Regime Coincidence for Precursor 2**: in the slow regime when the first fast CLV
`u_fast` (`‖u_fast‖ = 1`) is tangent to the real fast eigenvector (`J u_fast = σ_fast.re • u_fast`),
the ICLE equals `σ_fast.re`, so `precursor2Indicator = 0` and Precursor 2 does not trigger for
any `α ≥ 0`. -/
theorem precursor2Indicator_eq_zero_of_eigenvector {d : ℕ}
    (J : Matrix (Fin d) (Fin d) ℝ) {σ_fast : ℂ}
    {u_fast : EuclideanSpace ℝ (Fin d)} (hu : ‖u_fast‖ = 1)
    (heig : Matrix.toEuclideanLin J u_fast = σ_fast.re • u_fast) :
    precursor2Indicator J σ_fast u_fast = 0 ∧
      ∀ {α : ℝ}, 0 ≤ α → ¬ precursor2Trigger J σ_fast u_fast α := by
  have hile : ile J u_fast = σ_fast.re := prop1_ile_eq_eigenvalue J hu heig
  have hind : precursor2Indicator J σ_fast u_fast = 0 := by
    rw [precursor2Indicator_eq_abs_sub_ile, hile, sub_self, abs_zero]
  refine ⟨hind, fun hα htrig ↦ ?_⟩
  rw [precursor2Trigger, hind] at htrig
  linarith

/-- **Transition-Regime Collapse Mechanism for Precursor 2 (Proposition 2)**: when a fast CLV
`u_fast` detaches from the fast eigenvector and collapses onto the slow tangent space
`slowEigenspace A B = ker(J_f)` of the fast-subsystem Jacobian `J_f` (with `IsUnit A`), its ICLE
vanishes, so `precursor2Indicator = |Re(σ_fast)|`, triggering Precursor 2 for every threshold
`α < |Re(σ_fast)|`. -/
theorem precursor2Trigger_of_collapse_to_slow_kernel {m n : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : IsUnit A)
    (B : Matrix (Fin m) (Fin n) ℝ) (σ_fast : ℂ)
    {u_fast : EuclideanSpace ℝ (Fin m ⊕ Fin n)}
    (hu_slow : u_fast ∈ slowEigenspace A B) :
    precursor2Indicator (fastSubsysJacobian A B) σ_fast u_fast = |σ_fast.re| ∧
      ∀ {α : ℝ}, α < |σ_fast.re| →
        precursor2Trigger (fastSubsysJacobian A B) σ_fast u_fast α := by
  have hker : u_fast ∈ LinearMap.ker (fastSubsysJacobian A B).toEuclideanLin := by
    rwa [← slowEigenspace_eq_ker hA B]
  have hJu : (fastSubsysJacobian A B).toEuclideanLin u_fast = 0 :=
    LinearMap.mem_ker.mp hker
  have hind : precursor2Indicator (fastSubsysJacobian A B) σ_fast u_fast = |σ_fast.re| := by
    simp [precursor2Indicator_def, hJu]
  exact ⟨hind, fun hα ↦ by simpa [precursor2Trigger, hind] using hα⟩

/-- **Transition-Regime Complex-Conjugate Rotation Mechanism for Precursor 2 (Proposition 3)**:
when a fast-slow eigenvalue interaction produces a complex-conjugate pair `σ = μ + i ω` (`ω ≠ 0`)
with complex eigenvector `v` and non-orthogonal real basis vectors `q = 2 Re(v)`, `p = -2 Im(v)`
(`⟪q, p⟫ ≠ 0`), evaluating the ICLE at the unit CLV `u = ‖q‖⁻¹ • q` yields
`ile J u = μ + ω ⟪q, p⟫ / ‖q‖^2 ≠ μ = Re(σ)`, triggering Precursor 2 for every threshold
`α < |ω| * |⟪q, p⟫| / ‖q‖^2`. -/
theorem precursor2Trigger_of_complex_rotation {d : ℕ}
    (J : Matrix (Fin d) (Fin d) ℝ)
    {v : EuclideanSpace ℂ (Fin d)} {μ ω : ℝ}
    (hJv : Matrix.toEuclideanLin (Matrix.map J (algebraMap ℝ ℂ)) v =
      ((μ : ℂ) + (ω : ℂ) * Complex.I) • v)
    (hv : v ≠ 0) (hω : ω ≠ 0)
    (horth_ne : ⟪conjPairQ v, conjPairP v⟫_ℝ ≠ 0) :
    let q := conjPairQ v
    let p := conjPairP v
    let u := ‖q‖⁻¹ • q
    let σ : ℂ := (μ : ℂ) + (ω : ℂ) * Complex.I
    ‖u‖ = 1 ∧
      precursor2Indicator J σ u = |ω| * |⟪q, p⟫_ℝ| / ‖q‖ ^ 2 ∧
      0 < precursor2Indicator J σ u ∧
      ∀ {α : ℝ}, α < |ω| * |⟪q, p⟫_ℝ| / ‖q‖ ^ 2 → precursor2Trigger J σ u α := by
  dsimp only
  set q : EuclideanSpace ℝ (Fin d) := (2 : ℝ) • realPartVec v
  set p : EuclideanSpace ℝ (Fin d) := (-2 : ℝ) • imagPartVec v
  set u : EuclideanSpace ℝ (Fin d) := ‖q‖⁻¹ • q
  set σ : ℂ := (μ : ℂ) + (ω : ℂ) * Complex.I
  have horth_ne' : ⟪q, p⟫_ℝ ≠ 0 := by
    simpa [q, p, conjPairQ_def, conjPairP_def] using horth_ne
  have hli := prop3_linearIndependent J hJv hv hω
  have hq_ne : q ≠ 0 := by
    intro hq0
    have h := Fintype.linearIndependent_iff.mp hli ![1, 0]
      (by simp [Fin.sum_univ_two, q, hq0]) 0
    norm_num at h
  have hq_norm_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq_ne
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hq_norm_pos),
      inv_mul_cancel₀ hq_norm_pos.ne']
  obtain ⟨hJq, _⟩ := prop3_action_on_basis J hJv
  have hJq' : Matrix.toEuclideanLin J q = μ • q + ω • p := hJq
  have hile_q : ile J q = μ + ω * ⟪q, p⟫_ℝ / ‖q‖ ^ 2 := by
    rw [ile_def, hJq', inner_add_left, inner_smul_left (x := q) (y := q),
      inner_smul_left (x := p) (y := q), real_inner_self_eq_norm_sq, real_inner_comm p q]
    simp only [RCLike.conj_to_real]
    have hq_sq_ne : ‖q‖ ^ 2 ≠ 0 := pow_ne_zero 2 hq_norm_pos.ne'
    field_simp [hq_sq_ne]
  have hile_u : ile J u = μ + ω * ⟪q, p⟫_ℝ / ‖q‖ ^ 2 := by
    rw [ile_smul J q (inv_ne_zero hq_norm_pos.ne'), hile_q]
  have hσ_re : σ.re = μ := by
    simp [σ]
  have hind : precursor2Indicator J σ u = |ω| * |⟪q, p⟫_ℝ| / ‖q‖ ^ 2 := by
    rw [precursor2Indicator_eq_abs_sub_ile, hσ_re, hile_u]
    have hsub : μ - (μ + ω * ⟪q, p⟫_ℝ / ‖q‖ ^ 2) = -(ω * ⟪q, p⟫_ℝ / ‖q‖ ^ 2) := by ring
    rw [hsub, abs_neg, abs_div, abs_mul, abs_of_pos (sq_pos_of_pos hq_norm_pos)]
  have hind_pos : 0 < precursor2Indicator J σ u := by
    rw [hind]
    exact div_pos (mul_pos (abs_pos.mpr hω) (abs_pos.mpr horth_ne')) (sq_pos_of_pos hq_norm_pos)
  refine ⟨hu_norm, hind, hind_pos, fun hα ↦ ?_⟩
  rw [precursor2Trigger]
  simpa [q, p, u, conjPairQ_def, conjPairP_def, hind] using hα

/-! ### Section VIII.A: Classification Performance Metrics (`P`, `R`, `F1`) -/

/-- Precision `P = TP / (TP + FP)` of a precursor detector (Section VIII.A). -/
noncomputable def precisionRate (tp fp : ℕ) : ℝ :=
  (tp : ℝ) / ((tp : ℝ) + (fp : ℝ))

/-- Recall `R = TP / (TP + FN)` of a precursor detector (Section VIII.A). -/
noncomputable def recallRate (tp fn : ℕ) : ℝ :=
  (tp : ℝ) / ((tp : ℝ) + (fn : ℝ))

/-- Harmonic-mean F1-score `F1 = 2 (P * R) / (P + R)` of a precursor detector (Section VIII.A). -/
noncomputable def f1Score (p r : ℝ) : ℝ :=
  2 * (p * r) / (p + r)

theorem precisionRate_nonneg (tp fp : ℕ) : 0 ≤ precisionRate tp fp :=
  div_nonneg (Nat.cast_nonneg tp) (by positivity)

theorem precisionRate_le_one (tp fp : ℕ) : precisionRate tp fp ≤ 1 := by
  unfold precisionRate
  by_cases h : (tp : ℝ) + (fp : ℝ) = 0
  · simp [h]
  · have hpos : 0 < (tp : ℝ) + (fp : ℝ) := lt_of_le_of_ne (by positivity) (Ne.symm h)
    rw [div_le_one hpos]
    linarith [show (0 : ℝ) ≤ (fp : ℝ) from Nat.cast_nonneg fp]

theorem precisionRate_eq_one_of_fp_zero {tp : ℕ} (htp : 0 < tp) :
    precisionRate tp 0 = 1 := by
  unfold precisionRate
  have hpos : (tp : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr htp.ne'
  simp [div_self hpos]

theorem recallRate_nonneg (tp fn : ℕ) : 0 ≤ recallRate tp fn :=
  div_nonneg (Nat.cast_nonneg tp) (by positivity)

theorem recallRate_le_one (tp fn : ℕ) : recallRate tp fn ≤ 1 := by
  unfold recallRate
  by_cases h : (tp : ℝ) + (fn : ℝ) = 0
  · simp [h]
  · have hpos : 0 < (tp : ℝ) + (fn : ℝ) := lt_of_le_of_ne (by positivity) (Ne.symm h)
    rw [div_le_one hpos]
    linarith [show (0 : ℝ) ≤ (fn : ℝ) from Nat.cast_nonneg fn]

theorem recallRate_eq_one_of_fn_zero {tp : ℕ} (htp : 0 < tp) :
    recallRate tp 0 = 1 := by
  unfold recallRate
  have hpos : (tp : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr htp.ne'
  simp [div_self hpos]

theorem f1Score_nonneg {p r : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r) :
    0 ≤ f1Score p r :=
  div_nonneg (by positivity) (by linarith)

theorem f1Score_le_one {p r : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    f1Score p r ≤ 1 := by
  unfold f1Score
  by_cases h : p + r = 0
  · simp [h]
  · have hpos : 0 < p + r := lt_of_le_of_ne (by linarith) (Ne.symm h)
    rw [div_le_one hpos]
    nlinarith

theorem f1Score_eq_one_of_eq_one {p r : ℝ} (hp : p = 1) (hr : r = 1) :
    f1Score p r = 1 := by
  rw [f1Score, hp, hr]
  norm_num

/-- **100% Precision, Recall, and F1-Score**: whenever `TP > 0` and `FP = FN = 0`, the precursor
achieves `P = 1`, `R = 1`, and `F1 = 1` (Section VIII). -/
theorem perfect_precursor_metrics {tp : ℕ} (htp : 0 < tp) :
    precisionRate tp 0 = 1 ∧ recallRate tp 0 = 1 ∧
      f1Score (precisionRate tp 0) (recallRate tp 0) = 1 := by
  have hp := precisionRate_eq_one_of_fp_zero htp
  have hr := recallRate_eq_one_of_fn_zero htp
  exact ⟨hp, hr, f1Score_eq_one_of_eq_one hp hr⟩

end Papers.arxiv_2604_12869
