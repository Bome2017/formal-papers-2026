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

public import Papers.arxiv_2610_35064.Basic
public import Papers.arxiv_2610_35064.Comparison
public import Papers.arxiv_2610_35064.Isoperimetric
public import Papers.arxiv_2610_35064.Preliminaries
public import Papers.arxiv_2610_35064.TypeII
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Global Anisotropic Gage Flows and Uniform Integral A Priori Bounds

Definitions and foundational a priori estimates for global smooth locally convex solutions of the
generalized anisotropic Gage area-preserving flow on `ℝ × [0, ∞)` (`Section 5.1`,
`\label{prop:global}` of Ye–Wang, `arXiv:2610.35064`):

`∂_t X = (κ_σ^α - λ(t)) N`  (`0 < α ≤ 1`).

## Main declarations

* `Papers.«arxiv-2610.35064».GlobalAnisotropicGageFlow`: global smooth locally convex solution on
  `ℝ × [0, ∞)` with `.toFiniteHorizon`, geometric functionals `.L`, `.Ls`, `.A`, `.lam`, `.κσ`,
  `.κ`, dissipation `.dissipation`, and limit `.anisotropicLengthLimit`.
* `Papers.«arxiv-2610.35064».GlobalAnisotropicGageFlow.stationaryWulff`: non-vacuity witness given
  by the stationary Wulff curve on `ℝ × [0, ∞)`.
* `Papers.«arxiv-2610.35064».GlobalAnisotropicGageFlow.exists_L_and_lam_bounds`: uniform two-sided
  Euclidean length bounds and upper `λ(t)` bound (`\eqref{eq:L-two-sided}`).
* `Papers.«arxiv-2610.35064».GlobalAnisotropicGageFlow.dissipation_eq_integral_sub`: dissipation
  identity `𝒟(t) = ∫_0^{2mπ} φ(θ) v(θ, t) dθ - λ(t) K_σ` (`\eqref{eq:D-F}`).
* `Papers.«arxiv-2610.35064».GlobalAnisotropicGageFlow.exists_integral_v_ode_ineq`: superlinear
  differential inequality `F'(t) ≤ C_F F(t)^{p+1}` for `F(t) = ∫_0^{2mπ} v(θ, t) dθ`
  (`\eqref{eq:Fprime-first}`–`\eqref{eq:F-ode}`).

## Source correspondence

* Source: `Type-II_Singularitiy_under_Anisotropic_Gage_flow.tex`
  (`arXiv:2610.35064`), Section 1.2 (lines 326–346) and Section 5 (lines 914–1131).
-/

public section

noncomputable section

namespace Papers.arxiv_2610_35064

open Filter Function MeasureTheory Set Topology
open scoped ContDiff Interval Real

/-! ### 1. Calculus and periodicity helpers -/

lemma periodic_deriv_global {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {P : ℝ} (hf : Differentiable ℝ f) (hper : Periodic f P) :
    Periodic (deriv f) P := fun θ ↦ by
  have hplus : HasDerivAt (fun x ↦ x + P) 1 θ := by simpa using (hasDerivAt_id θ).add_const P
  have hcomp : deriv (f ∘ fun x ↦ x + P) θ = deriv f (θ + P) := by
    simpa using ((hf (θ + P)).hasDerivAt.scomp θ hplus).deriv
  rw [← hcomp, show (f ∘ fun x ↦ x + P) = f from funext hper]

lemma periodic_iteratedDeriv_global {f : ℝ → ℝ} {P : ℝ} (hper : Periodic f P) (k : ℕ) :
    Periodic (iteratedDeriv k f) P := fun θ ↦ by
  have h := congr_fun (iteratedDeriv_comp_add_const k f P) θ
  rw [show (fun z ↦ f (z + P)) = f from funext hper] at h
  exact h.symm

lemma integral_mul_deriv_eq_neg_global {u v : ℝ → ℝ} {P : ℝ}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hu_per : Periodic u P) (hv_per : Periodic v P) :
    ∫ θ in (0 : ℝ)..P, u θ * deriv v θ = -∫ θ in (0 : ℝ)..P, deriv u θ * v θ := by
  have hu1 := hu.differentiable (by simp); have hv1 := hv.differentiable (by simp)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hu1.continuous.continuousOn hv1.continuous.continuousOn
    (fun x _ ↦ (hu1 x).hasDerivAt) (fun x _ ↦ (hv1 x).hasDerivAt)
    ((hu.iterate_deriv 1).continuous.intervalIntegrable 0 P)
    ((hv.iterate_deriv 1).continuous.intervalIntegrable 0 P)
  have hb0 : u P = u 0 := by simpa using hu_per 0
  have hb1 : v P = v 0 := by simpa using hv_per 0
  rw [hibp, hb0, hb1, sub_self, zero_sub]

lemma contDiff_rpow_of_pos {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hpos : ∀ x, 0 < f x) (q : ℝ) : ContDiff ℝ ∞ (fun x ↦ (f x) ^ q) := by
  refine contDiff_infty.mpr fun n ↦ contDiff_iff_contDiffAt.mpr fun x ↦ ?_
  induction n generalizing q with
  | zero =>
    rw [Nat.cast_zero, contDiffAt_zero]
    exact ⟨univ, Filter.univ_mem,
      (hf.continuous.rpow_const fun y ↦ Or.inl (hpos y).ne').continuousOn⟩
  | succ n ih =>
    rw [Nat.cast_succ, contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨fun y ↦ (q * (f y) ^ (q - 1)) • fderiv ℝ f y, ⟨univ, Filter.univ_mem, fun y _ ↦ ?_⟩, ?_⟩
    · have hd1 : HasDerivAt (fun z : ℝ ↦ z ^ q) (q * (f y) ^ (q - 1)) (f y) :=
        Real.hasDerivAt_rpow_const (Or.inl (hpos y).ne')
      have hd2 := (hf.differentiable (by simp) y).hasFDerivAt
      refine (hd1.hasFDerivAt.comp y hd2).congr_fderiv ?_
      ext; simp [smul_eq_mul, mul_comm]
    · exact ((ih (q - 1)).const_smul q).smul (hf.contDiffAt.fderiv_right (m := n) (by simp))

private lemma deriv_nonneg_of_isMaxOn_Ioc {f : ℝ → ℝ} {a b s₀ f' : ℝ}
    (has₀ : a < s₀) (hs₀b : s₀ ≤ b) (hmax : IsMaxOn f (Icc a b) s₀)
    (hderiv : HasDerivAt f f' s₀) : 0 ≤ f' := by
  by_contra hneg; push Not at hneg
  have hlim := eventually_nhdsWithin_iff.mp
    ((Metric.tendsto_nhds.mp (hasDerivAt_iff_tendsto_slope.mp hderiv))
      (-f' / 2) (half_pos (neg_pos.mpr hneg)))
  obtain ⟨δ, hδ_p, hδ⟩ := Metric.eventually_nhds_iff.mp hlim
  set r : ℝ := min ((s₀ - a) / 2) (δ / 2)
  have hr_p : 0 < r := lt_min (half_pos (sub_pos.mpr has₀)) (half_pos hδ_p)
  have hsl := hδ (y := s₀ - r)
    (by rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [min_le_right ((s₀ - a) / 2) (δ / 2)],
          by linarith [min_le_right ((s₀ - a) / 2) (δ / 2)]⟩)
    (by simp only [mem_compl_iff, mem_singleton_iff]; linarith)
  rw [Real.dist_eq, abs_lt, slope_def_field] at hsl
  have hmem_r : s₀ - r ∈ Icc a b :=
    ⟨by linarith [min_le_left ((s₀ - a) / 2) (δ / 2)], by linarith⟩
  have hq_nn : 0 ≤ (f (s₀ - r) - f s₀) / (s₀ - r - s₀) :=
    div_nonneg_of_nonpos (sub_nonpos.mpr (hmax hmem_r)) (by linarith)
  linarith [hsl.2]

lemma cauchy_schwarz_sq_intervalIntegral {a₀ b₀ : ℝ} (hab : a₀ < b₀) {f : ℝ → ℝ}
    (hf : Continuous f) :
    (∫ x in a₀..b₀, |f x|) ^ 2 ≤ (b₀ - a₀) * ∫ x in a₀..b₀, (f x) ^ 2 := by
  have hlen : 0 < b₀ - a₀ := sub_pos.mpr hab
  have h1 : IntervalIntegrable (fun x ↦ |f x|) volume a₀ b₀ := hf.abs.intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun x ↦ (f x) ^ 2) volume a₀ b₀ := (hf.pow 2).intervalIntegrable _ _
  set I1 : ℝ := ∫ x in a₀..b₀, |f x|
  set I2 : ℝ := ∫ x in a₀..b₀, (f x) ^ 2
  have hI1_nn : 0 ≤ I1 := intervalIntegral.integral_nonneg hab.le fun _ _ ↦ abs_nonneg _
  have hI2_nn : 0 ≤ I2 := intervalIntegral.integral_nonneg hab.le fun _ _ ↦ sq_nonneg _
  have hquad : ∀ c : ℝ, 2 * c * I1 ≤ I2 + c ^ 2 * (b₀ - a₀) := fun c ↦ by
    have hconst : IntervalIntegrable (fun _ : ℝ ↦ c ^ 2) volume a₀ b₀ :=
      continuous_const.intervalIntegrable _ _
    have hm := intervalIntegral.integral_mono_on hab.le
      (h1.const_mul (2 * c)) (h2.add hconst)
      fun x _ ↦ by nlinarith [sq_nonneg (|f x| - c), sq_abs (f x)]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add h2 hconst,
      intervalIntegral.integral_const, smul_eq_mul] at hm
    dsimp only [I1, I2]; linarith
  set c : ℝ := Real.sqrt (I2 / (b₀ - a₀))
  have hc_sq : c ^ 2 * (b₀ - a₀) = I2 := by
    dsimp only [c]; rw [Real.sq_sqrt (div_nonneg hI2_nn hlen.le), div_mul_cancel₀ _ hlen.ne']
  have hq := hquad c
  rw [hc_sq] at hq
  rcases eq_or_lt_of_le (Real.sqrt_nonneg (I2 / (b₀ - a₀))) with hc0 | hc_pos
  · have hc0' : c = 0 := hc0.symm
    have hI2_zero : I2 = 0 := by
      have : c ^ 2 * (b₀ - a₀) = 0 := by rw [hc0']; ring
      linarith [hc_sq]
    have hI1_zero : I1 = 0 := by
      have hq1 := hquad (I1 / (b₀ - a₀))
      rw [hI2_zero, zero_add] at hq1
      have hmul := mul_le_mul_of_nonneg_right hq1 hlen.le
      have hrew1 : 2 * (I1 / (b₀ - a₀)) * I1 * (b₀ - a₀) = 2 * I1 ^ 2 := by
        field_simp [hlen.ne']
      have hrew2 : (I1 / (b₀ - a₀)) ^ 2 * (b₀ - a₀) * (b₀ - a₀) = I1 ^ 2 := by
        field_simp [hlen.ne']
      nlinarith [sq_nonneg I1]
    rw [hI1_zero, hI2_zero]; norm_num
  · have hI1_le : I1 ≤ I2 / c := (le_div_iff₀ hc_pos).mpr (by linarith)
    calc I1 ^ 2 ≤ (I2 / c) ^ 2 := pow_le_pow_left₀ hI1_nn hI1_le 2
      _ = (I2 * I2) / c ^ 2 := by ring
      _ = ((c ^ 2 * (b₀ - a₀)) * I2) / c ^ 2 := by rw [hc_sq]
      _ = (b₀ - a₀) * I2 := by
          have hc_ne : c ≠ 0 := hc_pos.ne'
          have hc2_ne : c ^ 2 ≠ 0 := (sq_pos_of_pos hc_pos).ne'
          field_simp [hc_ne, hc2_ne]

lemma landau_kolmogorov_1d {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    {M₀ M₂ : ℝ} (hM₀_nn : 0 ≤ M₀) (hM₂_nn : 0 ≤ M₂)
    (h0 : ∀ x, |g x| ≤ M₀) (h2 : ∀ x, |deriv (deriv g) x| ≤ M₂) (x : ℝ) :
    |deriv g x| ≤ 2 * Real.sqrt (M₀ * M₂) := by
  have hg1 := hg.differentiable (by simp)
  have hg' : ContDiff ℝ ∞ (deriv g) := by simpa using hg.iterate_deriv 1
  have hg'1 := hg'.differentiable (by simp)
  have hg'' : Continuous (deriv (deriv g)) := by simpa using (hg'.iterate_deriv 1).continuous
  have hstep : ∀ h > 0, |deriv g x| ≤ 2 * M₀ / h + (M₂ / 2) * h := fun h hh ↦ by
    have hrem : |g (x + h) - g x - h * deriv g x| ≤ (M₂ / 2) * h ^ 2 := by
      let φ : ℝ → ℝ := fun s ↦ g (x + s) - g x - s * deriv g x
      let ψ : ℝ → ℝ := fun s ↦ (M₂ / 2) * s ^ 2
      have hφ_d : ∀ s, HasDerivAt φ (deriv g (x + s) - deriv g x) s := fun s ↦ by
        have h1 : HasDerivAt (fun r ↦ g (x + r)) (deriv g (x + s) * 1) s :=
          (hg1 (x + s)).hasDerivAt.comp s (by simpa using (hasDerivAt_id s).const_add x)
        have h2 : HasDerivAt (fun r ↦ r * deriv g x) (1 * deriv g x) s :=
          (hasDerivAt_id s).mul_const _
        convert (h1.sub_const (g x)).sub h2 using 1; ring
      have hψ_d : ∀ s, HasDerivAt ψ (M₂ * s) s := fun s ↦
        ((hasDerivAt_pow 2 s).const_mul (M₂ / 2)).congr_deriv (by norm_num; ring)
      have hd_bound : ∀ s ∈ Ico 0 h, |deriv g (x + s) - deriv g x| ≤ M₂ * s := fun s hs ↦ by
        rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
        · simp
        · obtain ⟨ξ, _, hslope⟩ := exists_hasDerivAt_eq_slope (deriv g) (deriv (deriv g))
            (by linarith : x < x + s) hg'1.continuous.continuousOn
            fun y _ ↦ (hg'1 y).hasDerivAt
          have heq : deriv g (x + s) - deriv g x = deriv (deriv g) ξ * s := by
            rw [hslope]; field_simp [hs_pos.ne']; ring
          rw [heq, abs_mul, abs_of_pos hs_pos]
          exact mul_le_mul_of_nonneg_right (h2 ξ) hs_pos.le
      have hle_pos : φ h ≤ ψ h :=
        image_le_of_deriv_right_le_deriv_boundary
          (a := 0) (b := h) (fun s _ ↦ (hφ_d s).continuousAt.continuousWithinAt)
          (fun s _ ↦ (hφ_d s).hasDerivWithinAt) (by simp [φ, ψ])
          (fun s _ ↦ (hψ_d s).continuousAt.continuousWithinAt)
          (fun s _ ↦ (hψ_d s).hasDerivWithinAt)
          (fun s hs ↦ (le_abs_self _).trans (hd_bound s hs))
          ⟨hh.le, le_rfl⟩
      have hge_neg : -ψ h ≤ φ h := by
        have hm := image_le_of_deriv_right_le_deriv_boundary
          (a := 0) (b := h) (fun s _ ↦ (hφ_d s).neg.continuousAt.continuousWithinAt)
          (fun s _ ↦ (hφ_d s).neg.hasDerivWithinAt) (by simp [φ, ψ])
          (fun s _ ↦ (hψ_d s).continuousAt.continuousWithinAt)
          (fun s _ ↦ (hψ_d s).hasDerivWithinAt)
          (fun s hs ↦ (neg_le_abs _).trans (hd_bound s hs))
          ⟨hh.le, le_rfl⟩
        linarith [show -φ h ≤ ψ h from hm]
      exact abs_le.mpr ⟨hge_neg, hle_pos⟩
    have htri : h * |deriv g x| ≤ 2 * M₀ + (M₂ / 2) * h ^ 2 := by
      have habs : |h * deriv g x| ≤ |g (x + h) - g x - h * deriv g x| + |g (x + h) - g x| := by
        have hsplit : h * deriv g x = (g (x + h) - g x) - (g (x + h) - g x - h * deriv g x) := by
          ring
        calc |h * deriv g x| = |(g (x + h) - g x) - (g (x + h) - g x - h * deriv g x)| := by
              conv_lhs => rw [hsplit]
          _ ≤ |g (x + h) - g x| + |g (x + h) - g x - h * deriv g x| := abs_sub _ _
          _ = _ := add_comm _ _
      rw [abs_mul, abs_of_pos hh] at habs
      have h0diff : |g (x + h) - g x| ≤ 2 * M₀ := by
        linarith [(abs_sub _ _).trans (add_le_add (h0 (x + h)) (h0 x))]
      linarith
    have hdiv := (div_le_div_iff_of_pos_right hh).mpr htri
    calc |deriv g x| = (h * |deriv g x|) / h := by field_simp [hh.ne']
      _ ≤ (2 * M₀ + (M₂ / 2) * h ^ 2) / h := hdiv
      _ = 2 * M₀ / h + (M₂ / 2) * h := by field_simp [hh.ne']
  rcases eq_or_lt_of_le hM₀_nn with rfl | hM₀_pos
  · simp only [zero_mul, Real.sqrt_zero, mul_zero]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have h1 := hstep (ε / (M₂ + 1)) (by positivity)
    have h2 : (M₂ / 2) * (ε / (M₂ + 1)) ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
    linarith [show 2 * (0 : ℝ) / (ε / (M₂ + 1)) = 0 by simp]
  · rcases eq_or_lt_of_le hM₂_nn with rfl | hM₂_pos
    · simp only [mul_zero, Real.sqrt_zero, mul_zero]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have h1 := hstep (2 * M₀ / ε + 1) (by positivity)
      have h2 : 2 * M₀ / (2 * M₀ / ε + 1) ≤ ε := by
        rw [div_le_iff₀ (by positivity)]
        have : 2 * M₀ = (2 * M₀ / ε) * ε := by field_simp [hε.ne']
        nlinarith
      linarith [show (0 / 2) * (2 * M₀ / ε + 1) = 0 by ring]
    · set h : ℝ := 2 * Real.sqrt (M₀ / M₂)
      have hh_pos : 0 < h := mul_pos two_pos (Real.sqrt_pos.mpr (div_pos hM₀_pos hM₂_pos))
      have h1 := hstep h hh_pos
      have hid : 2 * M₀ / h + (M₂ / 2) * h = 2 * Real.sqrt (M₀ * M₂) := by
        dsimp only [h]
        have hsq : Real.sqrt (M₀ / M₂) * Real.sqrt (M₀ / M₂) = M₀ / M₂ :=
          Real.mul_self_sqrt (div_nonneg hM₀_nn hM₂_nn)
        have hsr_ne : Real.sqrt (M₀ / M₂) ≠ 0 :=
          (Real.sqrt_pos.mpr (div_pos hM₀_pos hM₂_pos)).ne'
        have hmul_sr : M₂ * Real.sqrt (M₀ / M₂) = Real.sqrt (M₀ * M₂) := by
          have hM2 : M₂ = Real.sqrt (M₂ ^ 2) := (Real.sqrt_sq hM₂_nn).symm
          calc M₂ * Real.sqrt (M₀ / M₂)
              = Real.sqrt (M₂ ^ 2) * Real.sqrt (M₀ / M₂) :=
                congrArg (· * Real.sqrt (M₀ / M₂)) hM2
            _ = Real.sqrt (M₂ ^ 2 * (M₀ / M₂)) := (Real.sqrt_mul (sq_nonneg M₂) _).symm
            _ = Real.sqrt (M₀ * M₂) := by congr 1; field_simp [hM₂_pos.ne']
        have hdiv_sr : M₀ / Real.sqrt (M₀ / M₂) = M₂ * Real.sqrt (M₀ / M₂) := by
          rw [div_eq_iff hsr_ne]
          calc M₀ = M₂ * (M₀ / M₂) := by field_simp [hM₂_pos.ne']
            _ = M₂ * (Real.sqrt (M₀ / M₂) * Real.sqrt (M₀ / M₂)) := by rw [hsq]
            _ = M₂ * Real.sqrt (M₀ / M₂) * Real.sqrt (M₀ / M₂) := by ring
        calc 2 * M₀ / (2 * Real.sqrt (M₀ / M₂)) + (M₂ / 2) * (2 * Real.sqrt (M₀ / M₂))
            = (M₀ / Real.sqrt (M₀ / M₂)) + M₂ * Real.sqrt (M₀ / M₂) := by ring
          _ = M₂ * Real.sqrt (M₀ / M₂) + M₂ * Real.sqrt (M₀ / M₂) := by rw [hdiv_sr]
          _ = 2 * Real.sqrt (M₀ * M₂) := by rw [hmul_sr]; ring
      linarith

/-! ### 2. Global solutions on `ℝ × [0, ∞)` and basic monotonicity/limit properties -/

/-- Global smooth immersed locally convex solution of the generalized anisotropic Gage
area-preserving flow in tangential-angle parametrization on `ℝ × [0, ∞)` for `0 < α ≤ 1`. -/
structure GlobalAnisotropicGageFlow (m : ℕ) (a : Anisotropy m) (α : ℝ) where
  /-- Positive rotation index `m ≥ 1` (`m ≥ 2` for immersed locally convex curves). -/
  hm : 0 < m
  /-- Lower exponent bound `0 < α`. -/
  hα_pos : 0 < α
  /-- Upper exponent bound `α ≤ 1` (slow curvature speed regime). -/
  hα_le : α ≤ 1
  /-- Curve parametrization `X(θ, t)` by tangential angle `θ`. -/
  X : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)
  /-- Curvature speed variable `v(θ, t) = κ_σ(θ, t)^α`. -/
  v : ℝ → ℝ → ℝ
  /-- Joint smoothness of `X` on `ℝ × [0, ∞)`. -/
  X_smooth : ContDiffOn ℝ ∞ (uncurry X) (univ ×ˢ Ici 0)
  /-- Joint smoothness of `v` on `ℝ × [0, ∞)`. -/
  v_smooth : ContDiffOn ℝ ∞ (uncurry v) (univ ×ˢ Ici 0)
  /-- `2mπ`-periodicity of `X(·, t)`. -/
  X_periodic : ∀ t ∈ Ici 0, Periodic (fun θ ↦ X θ t) (period m)
  /-- `2mπ`-periodicity of `v(·, t)`. -/
  v_periodic : ∀ t ∈ Ici 0, Periodic (fun θ ↦ v θ t) (period m)
  /-- Strict local convexity `v(θ, t) > 0` (`κ > 0`) on `ℝ × [0, ∞)`. -/
  v_pos : ∀ θ, ∀ t ∈ Ici 0, 0 < v θ t
  /-- Tangential-angle arc-length relation `X_θ = (φ / v^{1/α}) T`. -/
  X_tangent : ∀ θ, ∀ t ∈ Ici 0,
    deriv (fun θ' ↦ X θ' t) θ = (a.φ θ / (v θ t) ^ (1 / α)) • unitTangent θ
  /-- Fixed-angle curve evolution: `X_t = (v - λ) N - v_θ T`. -/
  X_evol : ∀ θ, ∀ t ∈ Ioi 0,
    deriv (X θ) t =
      (v θ t - nonlocalTerm m a α (fun θ' ↦ v θ' t)) • innerNormal θ -
        deriv (fun θ' ↦ v θ' t) θ • unitTangent θ
  /-- Curvature-speed PDE: `v_t = (α / φ) v^p (v_{θθ} + v - λ(t))`. -/
  v_evol : ∀ θ, ∀ t ∈ Ioi 0,
    deriv (v θ) t =
      (α / a.φ θ) * (v θ t) ^ (1 + 1 / α) *
        (deriv (deriv (fun θ' ↦ v θ' t)) θ + v θ t - nonlocalTerm m a α (fun θ' ↦ v θ' t))

namespace GlobalAnisotropicGageFlow

variable {m : ℕ} {a : Anisotropy m} {α : ℝ} (gflow : GlobalAnisotropicGageFlow m a α)

/-- Restriction of a global solution on `[0, ∞)` to a finite horizon `[0, T)` (`T > 0`). -/
@[expose] def toFiniteHorizon (T : ℝ) (hT : 0 < T) : AnisotropicGageFlow m a α T where
  hm := gflow.hm
  hα_pos := gflow.hα_pos
  hα_le := gflow.hα_le
  hT_pos := hT
  X := gflow.X
  v := gflow.v
  X_smooth := gflow.X_smooth.mono (prod_mono Subset.rfl Ico_subset_Ici_self)
  v_smooth := gflow.v_smooth.mono (prod_mono Subset.rfl Ico_subset_Ici_self)
  X_periodic := fun t ht ↦ gflow.X_periodic t ht.1
  v_periodic := fun t ht ↦ gflow.v_periodic t ht.1
  v_pos := fun θ t ht ↦ gflow.v_pos θ t ht.1
  X_tangent := fun θ t ht ↦ gflow.X_tangent θ t ht.1
  X_evol := fun θ t ht ↦ gflow.X_evol θ t ht.1
  v_evol := fun θ t ht ↦ gflow.v_evol θ t ht.1

/-- Nonlinearity exponent `p := 1 + 1 / α ≥ 2`. -/
@[expose] def p (_gflow : GlobalAnisotropicGageFlow m a α) : ℝ := 1 + 1 / α

theorem p_def : gflow.p = 1 + 1 / α := rfl

lemma two_le_p : 2 ≤ gflow.p :=
  (gflow.toFiniteHorizon 1 zero_lt_one).two_le_p

/-- Anisotropic curvature `κ_σ(θ, t) = v(θ, t)^{1/α}`. -/
@[expose] def κσ (θ t : ℝ) : ℝ := (gflow.v θ t) ^ (1 / α)

theorem κσ_def (θ t : ℝ) : gflow.κσ θ t = (gflow.v θ t) ^ (1 / α) := rfl

/-- Euclidean curvature `κ(θ, t) = κ_σ(θ, t) / φ(θ)`. -/
@[expose] def κ (θ t : ℝ) : ℝ := gflow.κσ θ t / a.φ θ

theorem κ_def (θ t : ℝ) : gflow.κ θ t = gflow.κσ θ t / a.φ θ := rfl

/-- Nonlocal forcing `λ(t)` along the global flow. -/
@[expose] def lam (t : ℝ) : ℝ := nonlocalTerm m a α (fun θ ↦ gflow.v θ t)

theorem lam_def (t : ℝ) : gflow.lam t = nonlocalTerm m a α (fun θ ↦ gflow.v θ t) := rfl

/-- Euclidean length `L(t)` along the global flow. -/
@[expose] def L (t : ℝ) : ℝ := angleLength m a α (fun θ ↦ gflow.v θ t)

theorem L_def (t : ℝ) : gflow.L t = angleLength m a α (fun θ ↦ gflow.v θ t) := rfl

/-- Anisotropic length `L_σ(t)` along the global flow. -/
@[expose] def Ls (t : ℝ) : ℝ := angleAnisotropicLength m a α (fun θ ↦ gflow.v θ t)

theorem Ls_def (t : ℝ) : gflow.Ls t = angleAnisotropicLength m a α (fun θ ↦ gflow.v θ t) := rfl

/-- Signed area `A(t)` along the global flow. -/
@[expose] def A (t : ℝ) : ℝ := signedArea m (fun θ ↦ gflow.X θ t)

theorem A_def (t : ℝ) : gflow.A t = signedArea m (fun θ ↦ gflow.X θ t) := rfl

/-- Anisotropic length dissipation `𝒟(t) = ∫_0^{2mπ} (v^{1/α} - λ^{1/α})(v - λ)(φ / v^{1/α}) dθ`. -/
@[expose] def dissipation (t : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..period m,
    ((gflow.v θ t) ^ (1 / α) - (gflow.lam t) ^ (1 / α)) *
      (gflow.v θ t - gflow.lam t) * (a.φ θ / (gflow.v θ t) ^ (1 / α))

theorem dissipation_def (t : ℝ) :
    gflow.dissipation t =
      ∫ θ in (0 : ℝ)..period m,
        ((gflow.v θ t) ^ (1 / α) - (gflow.lam t) ^ (1 / α)) *
          (gflow.v θ t - gflow.lam t) * (a.φ θ / (gflow.v θ t) ^ (1 / α)) := rfl

/-- Limiting anisotropic length `L_σ(∞):= inf_{t ≥ 0} L_σ(t)`. -/
@[expose] def anisotropicLengthLimit : ℝ := sInf (gflow.Ls '' Ici 0)

theorem anisotropicLengthLimit_def :
    gflow.anisotropicLengthLimit = sInf (gflow.Ls '' Ici 0) := rfl

lemma v_slice_smooth {t : ℝ} (ht : t ∈ Ici 0) : ContDiff ℝ ∞ (fun θ ↦ gflow.v θ t) :=
  (gflow.toFiniteHorizon (t + 1) (by have : 0 ≤ t := ht; linarith)).v_slice_smooth
    ⟨ht, by linarith⟩

lemma X_slice_smooth {t : ℝ} (ht : t ∈ Ici 0) : ContDiff ℝ ∞ (fun θ ↦ gflow.X θ t) :=
  (gflow.toFiniteHorizon (t + 1) (by have : 0 ≤ t := ht; linarith)).X_slice_smooth
    ⟨ht, by linarith⟩

lemma L_pos {t : ℝ} (ht : t ∈ Ici 0) : 0 < gflow.L t :=
  (gflow.toFiniteHorizon (t + 1) (by have : 0 ≤ t := ht; linarith)).L_pos ⟨ht, by linarith⟩

lemma lam_pos {t : ℝ} (ht : t ∈ Ici 0) : 0 < gflow.lam t :=
  (gflow.toFiniteHorizon (t + 1) (by have : 0 ≤ t := ht; linarith)).lam_pos ⟨ht, by linarith⟩

lemma lam_le_rpow_div {t : ℝ} (ht : t ∈ Ici 0) :
    gflow.lam t ≤ (a.totalAnisotropicCurvature / gflow.L t) ^ α :=
  (gflow.toFiniteHorizon (t + 1) (by have : 0 ≤ t := ht; linarith)).lam_le_rpow_div
    ⟨ht, by linarith⟩

lemma Ls_eq_anisotropicLength {t : ℝ} (ht : t ∈ Ici 0) :
    gflow.Ls t = anisotropicLength m a (fun θ ↦ gflow.X θ t) :=
  (gflow.toFiniteHorizon (t + 1) (by have : 0 ≤ t := ht; linarith)).Ls_eq_anisotropicLength
    ⟨ht, by linarith⟩

lemma L_eq_curveLength {t : ℝ} (ht : t ∈ Ici 0) :
    gflow.L t = curveLength m (fun θ ↦ gflow.X θ t) :=
  (gflow.toFiniteHorizon (t + 1) (by have : 0 ≤ t := ht; linarith)).L_eq_curveLength
    ⟨ht, by linarith⟩

lemma area_preserved {t : ℝ} (ht : t ∈ Ici 0) : gflow.A t = gflow.A 0 :=
  (gflow.toFiniteHorizon (t + 1) (by have : 0 ≤ t := ht; linarith)).area_preserved
    ⟨ht, by linarith⟩

lemma hasDerivAt_L {t : ℝ} (ht : t ∈ Ioi 0) :
    HasDerivAt gflow.L (-∫ θ in (0 : ℝ)..period m, (gflow.v θ t - gflow.lam t)) t :=
  (gflow.toFiniteHorizon (t + 1) (by have : 0 < t := ht; linarith)).hasDerivAt_L
    ⟨ht, by linarith⟩

lemma hasDerivAt_Ls {t : ℝ} (ht : t ∈ Ioi 0) :
    HasDerivAt gflow.Ls (-gflow.dissipation t) t := by
  have ht0 : 0 < t := ht
  have h := (gflow.toFiniteHorizon (t + 1) (by linarith)).hasDerivAt_Ls ⟨ht, by linarith⟩
  have heq : (∫ θ in (0 : ℝ)..period m,
      ((gflow.toFiniteHorizon (t + 1) (by linarith)).κσ θ t -
        (gflow.toFiniteHorizon (t + 1) (by linarith)).lam t ^ (1 / α)) *
      ((gflow.toFiniteHorizon (t + 1) (by linarith)).κσ θ t ^ α -
        (gflow.toFiniteHorizon (t + 1) (by linarith)).lam t) *
      (a.φ θ / (gflow.toFiniteHorizon (t + 1) (by linarith)).v θ t ^ (1 / α))) =
      gflow.dissipation t := by
    rw [gflow.dissipation_def]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hv_rpow : ((gflow.v θ t) ^ (1 / α)) ^ α = gflow.v θ t := by
      rw [← Real.rpow_mul (gflow.v_pos θ t ht0.le).le, one_div_mul_cancel gflow.hα_pos.ne',
        Real.rpow_one]
    change ((gflow.v θ t) ^ (1 / α) - (gflow.lam t) ^ (1 / α)) *
      (((gflow.v θ t) ^ (1 / α)) ^ α - gflow.lam t) * (a.φ θ / (gflow.v θ t) ^ (1 / α)) = _
    rw [hv_rpow]
  rw [heq] at h
  exact h

lemma dissipation_nonneg {t : ℝ} (ht : t ∈ Ici 0) : 0 ≤ gflow.dissipation t := by
  refine intervalIntegral.integral_nonneg (period_nonneg m) fun θ _ ↦ ?_
  have hv_pos := gflow.v_pos θ t ht
  have hlam_pos := gflow.lam_pos ht
  have hlam_rpow : ((gflow.lam t) ^ (1 / α)) ^ α = gflow.lam t := by
    rw [← Real.rpow_mul hlam_pos.le, one_div_mul_cancel gflow.hα_pos.ne', Real.rpow_one]
  have hv_rpow : ((gflow.v θ t) ^ (1 / α)) ^ α = gflow.v θ t := by
    rw [← Real.rpow_mul hv_pos.le, one_div_mul_cancel gflow.hα_pos.ne', Real.rpow_one]
  refine mul_nonneg ?_ (div_nonneg (a.φ_pos θ).le (Real.rpow_nonneg hv_pos.le _))
  rcases le_total ((gflow.v θ t) ^ (1 / α)) ((gflow.lam t) ^ (1 / α)) with hle | hge
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle)
      (by rw [← hv_rpow, ← hlam_rpow]
          exact sub_nonpos.mpr (Real.rpow_le_rpow (Real.rpow_nonneg hv_pos.le _) hle
            gflow.hα_pos.le))
  · exact mul_nonneg (sub_nonneg.mpr hge)
      (by rw [← hv_rpow, ← hlam_rpow]
          exact sub_nonneg.mpr (Real.rpow_le_rpow (Real.rpow_nonneg hlam_pos.le _) hge
            gflow.hα_pos.le))

lemma antitoneOn_Ls : AntitoneOn gflow.Ls (Ici 0) := by
  intro t₁ ht₁ t₂ ht₂ hle
  have ht₂0 : 0 ≤ t₂ := ht₂
  exact (gflow.toFiniteHorizon (t₂ + 1) (by linarith)).antitoneOn_Ls
    ⟨ht₁, by linarith⟩ ⟨ht₂, by linarith⟩ hle

lemma Ls_pos {t : ℝ} (ht : t ∈ Ici 0) : 0 < gflow.Ls t := by
  rw [gflow.Ls_def, angleAnisotropicLength_def]
  have hP := period_pos gflow.hm
  have hv_cont := (gflow.v_slice_smooth ht).continuous
  have hcont : ContinuousOn (fun θ ↦ a.σ θ * a.φ θ / (gflow.v θ t) ^ (1 / α))
      (Icc 0 (period m)) :=
    ((a.smooth.continuous.mul a.φ_smooth.continuous).div
      (hv_cont.rpow_const fun θ ↦ Or.inl (gflow.v_pos θ t ht).ne')
      (fun θ ↦ (Real.rpow_pos_of_pos (gflow.v_pos θ t ht) _).ne')).continuousOn
  have hpos : ∀ θ, 0 < a.σ θ * a.φ θ / (gflow.v θ t) ^ (1 / α) := fun θ ↦
    div_pos (mul_pos (a.pos θ) (a.φ_pos θ)) (Real.rpow_pos_of_pos (gflow.v_pos θ t ht) _)
  exact intervalIntegral.integral_pos hP hcont (fun θ _ ↦ (hpos θ).le)
    ⟨period m / 2, ⟨(half_pos hP).le, half_le_self hP.le⟩, hpos _⟩

lemma Ls_bddBelow : BddBelow (gflow.Ls '' Ici 0) :=
  ⟨0, by rintro _ ⟨t, ht, rfl⟩; exact (gflow.Ls_pos ht).le⟩

lemma anisotropicLengthLimit_le {t : ℝ} (ht : t ∈ Ici 0) :
    gflow.anisotropicLengthLimit ≤ gflow.Ls t :=
  csInf_le gflow.Ls_bddBelow ⟨t, ht, rfl⟩

lemma tendsto_Ls_anisotropicLengthLimit :
    Tendsto gflow.Ls atTop (𝓝 gflow.anisotropicLengthLimit) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hne : (gflow.Ls '' Ici 0).Nonempty := ⟨gflow.Ls 0, ⟨(0 : ℝ), le_rfl, rfl⟩⟩
  obtain ⟨_, ⟨t₀, ht₀, rfl⟩, hlt⟩ :=
    exists_lt_of_csInf_lt hne (lt_add_of_pos_right gflow.anisotropicLengthLimit hε)
  refine ⟨t₀, fun t ht ↦ ?_⟩
  have ht_ici : t ∈ Ici 0 := le_trans ht₀ ht
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (gflow.anisotropicLengthLimit_le ht_ici))]
  linarith [gflow.antitoneOn_Ls ht₀ ht_ici ht]

lemma continuousOn_intervalIntegral_Ici {a₀ b₀ : ℝ} {F : ℝ → ℝ → ℝ}
    (hF : ContinuousOn (uncurry F) (Ici (0 : ℝ) ×ˢ univ)) :
    ContinuousOn (fun t ↦ ∫ θ in a₀..b₀, F t θ) (Ici 0) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have h1 : Continuous (fun p : Ici (0 : ℝ) × ℝ ↦ F p.1.1 p.2) :=
    hF.comp_continuous (continuous_subtype_val.prodMap continuous_id) fun p ↦ ⟨p.1.2, mem_univ _⟩
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun t : Ici (0 : ℝ) ↦ F t.1) h1 a₀ b₀

lemma v_swap_continuousOn :
    ContinuousOn (uncurry fun s θ ↦ gflow.v θ s) (Ici (0 : ℝ) ×ˢ univ) :=
  gflow.v_smooth.continuousOn.comp (continuous_snd.prodMk continuous_fst).continuousOn
    fun p hp ↦ ⟨mem_univ p.2, hp.1⟩

lemma density_swap_continuousOn :
    ContinuousOn (uncurry fun s θ ↦ a.φ θ / (gflow.v θ s) ^ (1 / α)) (Ici (0 : ℝ) ×ˢ univ) := by
  have hφ_c : ContinuousOn (fun p : ℝ × ℝ ↦ a.φ p.2) (Ici (0 : ℝ) ×ˢ univ) :=
    (a.φ_smooth.continuous.comp continuous_snd).continuousOn
  refine hφ_c.div (gflow.v_swap_continuousOn.rpow_const fun p hp ↦
    Or.inl (gflow.v_pos p.2 p.1 hp.1).ne') ?_
  intro p hp
  exact (Real.rpow_pos_of_pos (gflow.v_pos p.2 p.1 hp.1) _).ne'

lemma continuousOn_L : ContinuousOn gflow.L (Ici 0) :=
  continuousOn_intervalIntegral_Ici gflow.density_swap_continuousOn

lemma continuousOn_Ls : ContinuousOn gflow.Ls (Ici 0) := by
  refine continuousOn_intervalIntegral_Ici ?_
  have hσ_c : ContinuousOn (fun p : ℝ × ℝ ↦ a.σ p.2) (Ici (0 : ℝ) ×ˢ univ) :=
    (a.smooth.continuous.comp continuous_snd).continuousOn
  exact (hσ_c.mul gflow.density_swap_continuousOn).congr fun p _ ↦ by dsimp [uncurry]; ring

lemma continuousOn_lam : ContinuousOn gflow.lam (Ici 0) := by
  have hnum : ContinuousOn (fun t ↦ nonlocalNumerator m a α (fun θ ↦ gflow.v θ t)) (Ici 0) := by
    refine continuousOn_intervalIntegral_Ici ?_
    have hφ_c : ContinuousOn (fun p : ℝ × ℝ ↦ a.φ p.2) (Ici (0 : ℝ) ×ˢ univ) :=
      (a.φ_smooth.continuous.comp continuous_snd).continuousOn
    exact hφ_c.mul (gflow.v_swap_continuousOn.rpow_const fun p hp ↦
      Or.inl (gflow.v_pos p.2 p.1 hp.1).ne')
  exact hnum.div gflow.continuousOn_L fun t ht ↦ (gflow.L_pos ht).ne'

lemma continuousOn_dissipation : ContinuousOn gflow.dissipation (Ici 0) := by
  refine continuousOn_intervalIntegral_Ici ?_
  have hvr : ContinuousOn (fun p : ℝ × ℝ ↦ (gflow.v p.2 p.1) ^ (1 / α)) (Ici (0 : ℝ) ×ˢ univ) :=
    gflow.v_swap_continuousOn.rpow_const fun p hp ↦ Or.inl (gflow.v_pos p.2 p.1 hp.1).ne'
  have hlam : ContinuousOn (fun p : ℝ × ℝ ↦ gflow.lam p.1) (Ici (0 : ℝ) ×ˢ univ) :=
    gflow.continuousOn_lam.comp (continuous_fst (X := ℝ) (Y := ℝ)).continuousOn fun p hp ↦ hp.1
  have hlamr : ContinuousOn (fun p : ℝ × ℝ ↦ (gflow.lam p.1) ^ (1 / α)) (Ici (0 : ℝ) ×ˢ univ) :=
    hlam.rpow_const fun p hp ↦ Or.inl (gflow.lam_pos hp.1).ne'
  exact ((hvr.sub hlamr).mul (gflow.v_swap_continuousOn.sub hlam)).mul
    gflow.density_swap_continuousOn

lemma integral_dissipation_eq {T : ℝ} (hT : 0 < T) :
    (∫ t in (0 : ℝ)..T, gflow.dissipation t) = gflow.Ls 0 - gflow.Ls T := by
  have hLs_c : ContinuousOn gflow.Ls (Icc 0 T) := gflow.continuousOn_Ls.mono Icc_subset_Ici_self
  have hd_c : ContinuousOn (fun t ↦ -gflow.dissipation t) (Icc 0 T) :=
    (gflow.continuousOn_dissipation.mono Icc_subset_Ici_self).neg
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto (a := 0) (b := T)
    (f := gflow.Ls) (f' := fun t ↦ -gflow.dissipation t) hT
    (fun t ht ↦ gflow.hasDerivAt_Ls ht.1) (uIcc_of_le hT.le ▸ hd_c).intervalIntegrable
    ((hLs_c.continuousWithinAt ⟨le_rfl, hT.le⟩).mono_left
      (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsGT hT) Ioo_subset_Icc_self)))
    ((hLs_c.continuousWithinAt ⟨hT.le, le_rfl⟩).mono_left
      (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsLT hT) Ioo_subset_Icc_self)))
  rw [intervalIntegral.integral_neg] at hftc
  linarith

/-- Non-vacuity witness: stationary Wulff solution on `ℝ × [0, ∞)`. -/
def stationaryWulff (hm : 0 < m) (a : Anisotropy m) {α : ℝ} (hα_pos : 0 < α)
    (hα_le : α ≤ 1) : GlobalAnisotropicGageFlow m a α where
  hm := hm
  hα_pos := hα_pos
  hα_le := hα_le
  X := fun θ _ ↦ a.wulffCurve θ
  v := fun _ _ ↦ 1
  X_smooth := (ContDiff.comp a.wulffCurve_smooth contDiff_fst).contDiffOn
  v_smooth := contDiff_const.contDiffOn
  X_periodic := fun _ _ ↦ a.wulffCurve_periodic
  v_periodic := fun _ _ _ ↦ rfl
  v_pos := fun _ _ _ ↦ zero_lt_one
  X_tangent := fun θ _ _ ↦ by simp [(a.hasDerivAt_wulffCurve θ).deriv]
  X_evol := fun θ _ _ ↦ by
    have hlam : nonlocalTerm m a α (fun _ ↦ (1 : ℝ)) = 1 := by
      have hL : angleLength m a α (fun _ ↦ (1 : ℝ)) = a.totalAnisotropicCurvature := by
        simp [angleLength_def, Anisotropy.totalAnisotropicCurvature_def]
      have hJ : nonlocalNumerator m a α (fun _ ↦ (1 : ℝ)) = a.totalAnisotropicCurvature := by
        simp [nonlocalNumerator_def, Anisotropy.totalAnisotropicCurvature_def]
      simp [nonlocalTerm_def, hJ, hL, (a.totalAnisotropicCurvature_pos hm).ne']
    simp [hlam]
  v_evol := fun θ _ _ ↦ by
    have hlam : nonlocalTerm m a α (fun _ ↦ (1 : ℝ)) = 1 := by
      have hL : angleLength m a α (fun _ ↦ (1 : ℝ)) = a.totalAnisotropicCurvature := by
        simp [angleLength_def, Anisotropy.totalAnisotropicCurvature_def]
      have hJ : nonlocalNumerator m a α (fun _ ↦ (1 : ℝ)) = a.totalAnisotropicCurvature := by
        simp [nonlocalNumerator_def, Anisotropy.totalAnisotropicCurvature_def]
      simp [nonlocalTerm_def, hJ, hL, (a.totalAnisotropicCurvature_pos hm).ne']
    simp [hlam]

end GlobalAnisotropicGageFlow

/-! ### 3. Global uniform bounds on `L(t)`, `λ(t)`, `∫ v dθ`, `v`, and `v_θ` (`Proposition 5.1`) -/

lemma integral_rpow_p_add_one_le {m : ℕ} (hm : 0 < m) {p : ℝ} (hp : 2 ≤ p)
    {v : ℝ → ℝ} (hv_sm : ContDiff ℝ ∞ v) (hv_pos : ∀ θ, 0 < v θ) (N : ℕ) (hN : 0 < N) :
    ∫ θ in (0 : ℝ)..period m, (v θ) ^ (p + 1) ≤
      2 * period m * ((N : ℝ) / period m) ^ (p + 1) *
          (∫ θ in (0 : ℝ)..period m, v θ) ^ (p + 1) +
        2 * (period m / (N : ℝ)) ^ 2 * ((p + 1) / 2) ^ 2 *
          ∫ θ in (0 : ℝ)..period m, (v θ) ^ (p - 1) * (deriv v θ) ^ 2 := by
  have hP_pos : 0 < period m := period_pos hm
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set δ : ℝ := period m / (N : ℝ)
  have hδ_pos : 0 < δ := div_pos hP_pos hN_pos
  set F₀ : ℝ := ∫ θ in (0 : ℝ)..period m, v θ
  have hF₀_nn : 0 ≤ F₀ := intervalIntegral.integral_nonneg hP_pos.le fun θ _ ↦ (hv_pos θ).le
  set q : ℝ := (p + 1) / 2
  let w : ℝ → ℝ := fun θ ↦ (v θ) ^ q
  have hw_deriv : ∀ θ, HasDerivAt w (q * (v θ) ^ (q - 1) * deriv v θ) θ := fun θ ↦
    (Real.hasDerivAt_rpow_const (Or.inl (hv_pos θ).ne')).comp θ
      ((hv_sm.differentiable (by simp) θ).hasDerivAt)
  have hw'_cont : Continuous (fun θ ↦ q * (v θ) ^ (q - 1) * deriv v θ) :=
    (continuous_const.mul (hv_sm.continuous.rpow_const fun θ ↦ Or.inl (hv_pos θ).ne')).mul
      ((hv_sm.iterate_deriv 1).continuous)
  have hw_sq_eq : ∀ θ, (w θ) ^ 2 = (v θ) ^ (p + 1) := fun θ ↦ by
    dsimp only [w, q]
    rw [← Real.rpow_natCast ((v θ) ^ ((p + 1) / 2)) 2, ← Real.rpow_mul (hv_pos θ).le]
    congr 1; push_cast; ring
  have hw'_sq_eq : ∀ θ, (q * (v θ) ^ (q - 1) * deriv v θ) ^ 2 =
      q ^ 2 * ((v θ) ^ (p - 1) * (deriv v θ) ^ 2) := fun θ ↦ by
    dsimp only [q]
    have h1 : ((v θ) ^ ((p + 1) / 2 - 1)) ^ 2 = (v θ) ^ (p - 1) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (hv_pos θ).le]
      congr 1; push_cast; ring
    calc (((p + 1) / 2) * (v θ) ^ ((p + 1) / 2 - 1) * deriv v θ) ^ 2
        = ((p + 1) / 2) ^ 2 * ((v θ) ^ ((p + 1) / 2 - 1)) ^ 2 * (deriv v θ) ^ 2 := by ring
      _ = ((p + 1) / 2) ^ 2 * ((v θ) ^ (p - 1) * (deriv v θ) ^ 2) := by rw [h1]; ring
  have hsubint : ∀ k : ℕ, k < N →
      ∫ θ in ((k : ℝ) * δ)..(((k + 1 : ℕ) : ℝ) * δ), (v θ) ^ (p + 1) ≤
        2 * δ * (F₀ / δ) ^ (p + 1) +
          2 * δ ^ 2 *
            ∫ r in ((k : ℝ) * δ)..(((k + 1 : ℕ) : ℝ) * δ),
              (q * (v r) ^ (q - 1) * deriv v r) ^ 2 := fun k hk ↦ by
    set a_k : ℝ := (k : ℝ) * δ
    set b_k : ℝ := ((k + 1 : ℕ) : ℝ) * δ
    have hbk_eq : b_k = a_k + δ := by dsimp [a_k, b_k]; push_cast; ring
    have hab_k : a_k < b_k := by linarith
    have ha_nn : 0 ≤ a_k := mul_nonneg (Nat.cast_nonneg _) hδ_pos.le
    have hb_le : b_k ≤ period m := by
      have hk1 : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk
      calc b_k ≤ (N : ℝ) * δ := mul_le_mul_of_nonneg_right hk1 hδ_pos.le
        _ = period m := mul_div_cancel₀ _ hN_pos.ne'
    obtain ⟨θ_k, hθk_mem, hmin_k⟩ :=
      isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab_k.le) hv_sm.continuous.continuousOn
    have hvθk_le : v θ_k ≤ F₀ / δ := by
      have hconst : δ * v θ_k = ∫ _ in a_k..b_k, v θ_k := by
        rw [intervalIntegral.integral_const, hbk_eq]; simp [smul_eq_mul, mul_comm]
      have hle1 : δ * v θ_k ≤ ∫ θ in a_k..b_k, v θ := by
        rw [hconst]
        exact intervalIntegral.integral_mono_on hab_k.le (continuous_const.intervalIntegrable _ _)
          (hv_sm.continuous.intervalIntegrable _ _) fun θ hθ ↦ hmin_k hθ
      have hle2 : (∫ θ in a_k..b_k, v θ) ≤ ∫ θ in (0 : ℝ)..period m, v θ :=
        intervalIntegral.integral_mono_interval ha_nn hab_k.le hb_le
          (Filter.Eventually.of_forall fun θ ↦ (hv_pos θ).le)
          (hv_sm.continuous.intervalIntegrable _ _)
      exact (le_div_iff₀ hδ_pos).mpr (by linarith)
    have hwθk_sq : (w θ_k) ^ 2 ≤ (F₀ / δ) ^ (p + 1) := by
      rw [hw_sq_eq]; exact Real.rpow_le_rpow (hv_pos θ_k).le hvθk_le (by linarith)
    set J_k : ℝ := ∫ r in a_k..b_k, (q * (v r) ^ (q - 1) * deriv v r) ^ 2
    have hJ_nn : 0 ≤ J_k := intervalIntegral.integral_nonneg hab_k.le fun _ _ ↦ sq_nonneg _
    have hpt_w : ∀ θ ∈ Icc a_k b_k, (w θ) ^ 2 ≤ 2 * (F₀ / δ) ^ (p + 1) + 2 * δ * J_k := by
      intro θ hθ
      have hdiff_abs : |w θ - w θ_k| ≤ ∫ r in a_k..b_k, |q * (v r) ^ (q - 1) * deriv v r| := by
        rcases le_total θ_k θ with hle | hge
        · have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun r _ ↦ hw_deriv r) (hw'_cont.intervalIntegrable θ_k θ)
          rw [← hftc, ← Real.norm_eq_abs]
          exact (intervalIntegral.norm_integral_le_integral_norm hle).trans
            (intervalIntegral.integral_mono_interval hθk_mem.1 hle hθ.2
              (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
              (hw'_cont.abs.intervalIntegrable _ _))
        · have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun r _ ↦ hw_deriv r) (hw'_cont.intervalIntegrable θ θ_k)
          rw [abs_sub_comm, ← hftc, ← Real.norm_eq_abs]
          exact (intervalIntegral.norm_integral_le_integral_norm hge).trans
            (intervalIntegral.integral_mono_interval hθ.1 hge hθk_mem.2
              (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
              (hw'_cont.abs.intervalIntegrable _ _))
      have hcs := cauchy_schwarz_sq_intervalIntegral hab_k hw'_cont
      rw [show b_k - a_k = δ by linarith] at hcs
      have hdiff_sq : (w θ - w θ_k) ^ 2 ≤ δ * J_k := by
        calc (w θ - w θ_k) ^ 2 = |w θ - w θ_k| ^ 2 := (sq_abs _).symm
          _ ≤ (∫ r in a_k..b_k, |q * (v r) ^ (q - 1) * deriv v r|) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) hdiff_abs 2
          _ ≤ δ * J_k := hcs
      have hsq_id : (w θ) ^ 2 ≤ 2 * (w θ - w θ_k) ^ 2 + 2 * (w θ_k) ^ 2 := by
        nlinarith [sq_nonneg ((w θ - w θ_k) - w θ_k)]
      nlinarith
    have hconst_rhs : ∫ _ in a_k..b_k, (2 * (F₀ / δ) ^ (p + 1) + 2 * δ * J_k) =
        2 * δ * (F₀ / δ) ^ (p + 1) + 2 * δ ^ 2 * J_k := by
      rw [intervalIntegral.integral_const, hbk_eq]; simp [smul_eq_mul]; ring
    rw [← hconst_rhs]
    refine intervalIntegral.integral_mono_on hab_k.le
      ((hv_sm.continuous.rpow_const fun θ ↦ Or.inl (hv_pos θ).ne').intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _) fun θ hθ ↦ ?_
    rw [← hw_sq_eq θ]; exact hpt_w θ hθ
  have hsum_split : ∀ (g : ℝ → ℝ), Continuous g →
      (∑ k ∈ Finset.range N, ∫ θ in ((k : ℝ) * δ)..(((k + 1 : ℕ) : ℝ) * δ), g θ) =
        ∫ θ in (0 : ℝ)..period m, g θ := fun g hg ↦ by
    have hind : ∀ n : ℕ, n ≤ N →
        (∑ k ∈ Finset.range n, ∫ θ in ((k : ℝ) * δ)..(((k + 1 : ℕ) : ℝ) * δ), g θ) =
          ∫ θ in (0 : ℝ)..((n : ℝ) * δ), g θ := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        intro hn
        rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hn),
          intervalIntegral.integral_add_adjacent_intervals
            (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
    rw [hind N le_rfl, mul_div_cancel₀ _ hN_pos.ne']
  have hcont_lhs : Continuous (fun θ ↦ (v θ) ^ (p + 1)) :=
    hv_sm.continuous.rpow_const fun θ ↦ Or.inl (hv_pos θ).ne'
  have hcont_grad : Continuous (fun θ ↦ (v θ) ^ (p - 1) * (deriv v θ) ^ 2) :=
    (hv_sm.continuous.rpow_const fun θ ↦ Or.inl (hv_pos θ).ne').mul
      ((hv_sm.iterate_deriv 1).continuous.pow 2)
  rw [← hsum_split _ hcont_lhs]
  calc ∑ k ∈ Finset.range N, ∫ θ in ((k : ℝ) * δ)..(((k + 1 : ℕ) : ℝ) * δ), (v θ) ^ (p + 1)
      ≤ ∑ k ∈ Finset.range N,
          (2 * δ * (F₀ / δ) ^ (p + 1) +
            2 * δ ^ 2 *
              ∫ r in ((k : ℝ) * δ)..(((k + 1 : ℕ) : ℝ) * δ),
                (q * (v r) ^ (q - 1) * deriv v r) ^ 2) :=
        Finset.sum_le_sum fun k hk ↦ hsubint k (Finset.mem_range.mp hk)
    _ = (∑ _k ∈ Finset.range N, 2 * δ * (F₀ / δ) ^ (p + 1)) +
          2 * δ ^ 2 * q ^ 2 *
            (∑ k ∈ Finset.range N,
              ∫ r in ((k : ℝ) * δ)..(((k + 1 : ℕ) : ℝ) * δ),
                (v r) ^ (p - 1) * (deriv v r) ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        congr 1
        have hrew : ∀ k : ℕ,
            (∫ r in ((k : ℝ) * δ)..(((k + 1 : ℕ) : ℝ) * δ),
              (q * (v r) ^ (q - 1) * deriv v r) ^ 2) =
            q ^ 2 * ∫ r in ((k : ℝ) * δ)..(((k + 1 : ℕ) : ℝ) * δ),
              (v r) ^ (p - 1) * (deriv v r) ^ 2 := fun k ↦ by
          rw [← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_congr fun r _ ↦ hw'_sq_eq r
        simp_rw [hrew, ← Finset.mul_sum]; ring
    _ = 2 * period m * ((N : ℝ) / period m) ^ (p + 1) * F₀ ^ (p + 1) +
          2 * (period m / (N : ℝ)) ^ 2 * ((p + 1) / 2) ^ 2 *
            ∫ θ in (0 : ℝ)..period m, (v θ) ^ (p - 1) * (deriv v θ) ^ 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hsum_split _ hcont_grad]
        have hNδ : (N : ℝ) * δ = period m := mul_div_cancel₀ _ hN_pos.ne'
        have hF_div : F₀ / δ = ((N : ℝ) / period m) * F₀ := by
          dsimp [δ]; field_simp [hP_pos.ne', hN_pos.ne']
        rw [hF_div, Real.mul_rpow (by positivity) hF₀_nn]
        calc (N : ℝ) * (2 * δ * (((N : ℝ) / period m) ^ (p + 1) * F₀ ^ (p + 1))) +
              2 * δ ^ 2 * q ^ 2 * ∫ θ in (0 : ℝ)..period m, (v θ) ^ (p - 1) * (deriv v θ) ^ 2
            = 2 * ((N : ℝ) * δ) * ((N : ℝ) / period m) ^ (p + 1) * F₀ ^ (p + 1) +
                2 * δ ^ 2 * q ^ 2 *
                  ∫ θ in (0 : ℝ)..period m, (v θ) ^ (p - 1) * (deriv v θ) ^ 2 := by ring
          _ = _ := by rw [hNδ]

lemma ode_superlinear_interval_bound {p C B t₀ : ℝ}
    (hp : 2 ≤ p) (hC : 0 < C) (hB : 0 < B)
    {F : ℝ → ℝ} (hF_cont : ContinuousOn F (Ici 0))
    (hF_deriv : ∀ t ∈ Ioi 0, DifferentiableAt ℝ F t ∧ deriv F t ≤ C * (F t) ^ (p + 1))
    (ht₀ : 0 ≤ t₀) (hFt₀ : F t₀ ≤ B) :
    ∀ t ∈ Icc t₀ (t₀ + 1 / (2 * C * p * B ^ p)),
      F t ≤ B * (1 / 2 : ℝ) ^ (-1 / p) := by
  have hp_pos : 0 < p := by linarith
  have hBp_pos : 0 < B ^ p := Real.rpow_pos_of_pos hB _
  set δ₀ : ℝ := 1 / (2 * C * p * B ^ p)
  have hδ₀_pos : 0 < δ₀ := by positivity
  set t₁ : ℝ := t₀ + δ₀
  let y : ℝ → ℝ := fun s ↦ B * (1 - C * p * B ^ p * (s - t₀)) ^ (-1 / p)
  have hbase_ge : ∀ s ∈ Icc t₀ t₁, (1 / 2 : ℝ) ≤ 1 - C * p * B ^ p * (s - t₀) := fun s hs ↦ by
    have h1 : C * p * B ^ p * (s - t₀) ≤ C * p * B ^ p * δ₀ :=
      mul_le_mul_of_nonneg_left (by linarith [hs.2]) (by positivity)
    have h2 : C * p * B ^ p * δ₀ = 1 / 2 := by
      dsimp only [δ₀]; field_simp [hC.ne', hp_pos.ne', hBp_pos.ne']
    linarith
  have hy_pos : ∀ s ∈ Icc t₀ t₁, 0 < y s := fun s hs ↦
    mul_pos hB (Real.rpow_pos_of_pos (by linarith [hbase_ge s hs]) _)
  have hy_deriv : ∀ s ∈ Icc t₀ t₁, HasDerivAt y (C * (y s) ^ (p + 1)) s := fun s hs ↦ by
    have hb_pos : 0 < 1 - C * p * B ^ p * (s - t₀) := by linarith [hbase_ge s hs]
    have hb_d : HasDerivAt (fun r ↦ 1 - C * p * B ^ p * (r - t₀)) (-C * p * B ^ p) s := by
      convert (hasDerivAt_const s (1 : ℝ)).sub
        (((hasDerivAt_id s).sub_const t₀).const_mul (C * p * B ^ p)) using 1
      · funext r; rfl
      · ring
    have hd :=
      ((Real.hasDerivAt_rpow_const (p := -1 / p) (Or.inl hb_pos.ne')).comp s hb_d).const_mul B
    refine hd.congr_deriv ?_
    dsimp only [y]
    rw [Real.mul_rpow hB.le (Real.rpow_nonneg hb_pos.le _), ← Real.rpow_mul hb_pos.le]
    have hexp : (-1 / p - 1) = (-1 / p) * (p + 1) := by field_simp [hp_pos.ne']; ring
    have hB_split : B ^ (p + 1) = B * B ^ p := by
      rw [add_comm, Real.rpow_add hB, Real.rpow_one]
    rw [hexp, hB_split]
    generalize (1 - C * p * B ^ p * (s - t₀)) ^ (-1 / p * (p + 1)) = Z
    field_simp [hp_pos.ne']
  have hy_cont : ContinuousOn y (Icc t₀ t₁) :=
    fun s hs ↦ (hy_deriv s hs).continuousAt.continuousWithinAt
  obtain ⟨s_max, _, hmax_F⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc (a := t₀) (b := t₁).mpr (by linarith))
      (hF_cont.mono fun (s : ℝ) hs ↦ le_trans ht₀ hs.1)
  set M_max : ℝ := max B (F s_max)
  have hF_le_Mmax : ∀ s ∈ Icc t₀ t₁, F s ≤ M_max := fun s hs ↦ (hmax_F hs).trans (le_max_right _ _)
  set K : ℝ := C * (p + 1) * M_max ^ p + 1
  have hε_bound : ∀ ε > 0, ∀ s ∈ Icc t₀ t₁,
      Real.exp (-K * (s - t₀)) * (F s - y s) - ε * (s - t₀) ≤ 0 := fun ε hε ↦ by
    let D : ℝ → ℝ := fun s ↦ Real.exp (-K * (s - t₀)) * (F s - y s) - ε * (s - t₀)
    have hD_cont : ContinuousOn D (Icc t₀ t₁) :=
      (((continuous_const.mul (continuous_id.sub continuous_const)).rexp).continuousOn.mul
        ((hF_cont.mono (show Icc t₀ t₁ ⊆ Ici 0 from fun s hs ↦ le_trans ht₀ hs.1)).sub
          hy_cont)).sub
        (continuous_const.mul (continuous_id.sub continuous_const)).continuousOn
    obtain ⟨s₀, hs₀, hmax_D⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc (a := t₀) (b := t₁).mpr (by linarith)) hD_cont
    suffices hD_s₀ : D s₀ ≤ 0 from fun s hs ↦ (hmax_D hs).trans hD_s₀
    rcases eq_or_lt_of_le hs₀.1 with hs₀_t₀ | hs₀_gt
    · dsimp only [D, y]
      rw [← hs₀_t₀, sub_self, mul_zero, Real.exp_zero, one_mul, mul_zero, sub_zero,
        Real.one_rpow, mul_one, mul_zero, sub_zero]; linarith
    · by_contra hpos; push Not at hpos
      have hs₀_ioi : s₀ ∈ Ioi 0 := lt_of_le_of_lt ht₀ hs₀_gt
      have hexp_pos : 0 < Real.exp (-K * (s₀ - t₀)) := Real.exp_pos _
      have hFs₀_gt : y s₀ < F s₀ := by
        dsimp only [D] at hpos
        have : 0 ≤ ε * (s₀ - t₀) := mul_nonneg hε.le (sub_nonneg.mpr hs₀.1)
        linarith [pos_of_mul_pos_right (show 0 < Real.exp (-K * (s₀ - t₀)) * (F s₀ - y s₀)
          by linarith) hexp_pos.le]
      have hD_deriv : HasDerivAt D
          (Real.exp (-K * (s₀ - t₀)) * ((deriv F s₀ - deriv y s₀) - K * (F s₀ - y s₀)) - ε) s₀ := by
        have hexp_d : HasDerivAt (fun s ↦ Real.exp (-K * (s - t₀)))
            (Real.exp (-K * (s₀ - t₀)) * (-K)) s₀ :=
          (Real.hasDerivAt_exp _).comp s₀
            (by simpa using ((hasDerivAt_id s₀).sub_const t₀).const_mul (-K))
        refine ((hexp_d.mul ((hF_deriv s₀ hs₀_ioi).1.hasDerivAt.sub (hy_deriv s₀ hs₀))).sub
          (by simpa using ((hasDerivAt_id s₀).sub_const t₀).const_mul ε)).congr_deriv ?_
        dsimp only [Pi.sub_apply]
        rw [(hy_deriv s₀ hs₀).deriv, add_comm p 1]; ring
      have hDt_nn := deriv_nonneg_of_isMaxOn_Ioc hs₀_gt hs₀.2 hmax_D hD_deriv
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun z : ℝ ↦ z ^ (p + 1))
        (fun z : ℝ ↦ (p + 1) * z ^ p) hFs₀_gt
        (continuousOn_id.rpow_const fun z hz ↦ Or.inl ((hy_pos s₀ hs₀).trans_le hz.1).ne')
        fun z hz ↦ by
          simpa using Real.hasDerivAt_rpow_const (p := p + 1)
            (Or.inl ((hy_pos s₀ hs₀).trans hz.1).ne')
      have hmvt : (F s₀) ^ (p + 1) - (y s₀) ^ (p + 1) ≤
          (p + 1) * M_max ^ p * (F s₀ - y s₀) := by
        have hdiff_p : 0 < F s₀ - y s₀ := sub_pos.mpr hFs₀_gt
        have heq_s := (div_eq_iff hdiff_p.ne').mp hslope.symm
        have hpow_le : ξ ^ p ≤ M_max ^ p :=
          Real.rpow_le_rpow ((hy_pos s₀ hs₀).trans hξ.1).le
            (hξ.2.le.trans (hF_le_Mmax s₀ hs₀)) hp_pos.le
        rw [heq_s]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpow_le (by positivity)) hdiff_p.le
      have hderiv_diff : deriv F s₀ - deriv y s₀ ≤
          C * ((p + 1) * M_max ^ p * (F s₀ - y s₀)) := by
        rw [(hy_deriv s₀ hs₀).deriv]; nlinarith [(hF_deriv s₀ hs₀_ioi).2]
      have hinner_lt : (deriv F s₀ - deriv y s₀) - K * (F s₀ - y s₀) < 0 := by
        have h1 : C * ((p + 1) * M_max ^ p * (F s₀ - y s₀)) = (K - 1) * (F s₀ - y s₀) := by
          dsimp only [K]; ring
        nlinarith [sub_pos.mpr hFs₀_gt]
      have hmul_neg := mul_neg_of_pos_of_neg hexp_pos hinner_lt
      linarith
  intro t ht
  have hFy : F t ≤ y t := by
    by_contra hgt; push Not at hgt
    have hexp_pos : 0 < Real.exp (-K * (t - t₀)) := Real.exp_pos _
    set A : ℝ := Real.exp (-K * (t - t₀)) * (F t - y t)
    have hA_pos : 0 < A := mul_pos hexp_pos (sub_pos.mpr hgt)
    have ht_gt : t₀ < t := by
      rcases eq_or_lt_of_le ht.1 with rfl | hlt
      · dsimp only [y] at hgt
        rw [sub_self, mul_zero, sub_zero, Real.one_rpow, mul_one] at hgt; linarith
      · exact hlt
    have hdt_pos : 0 < t - t₀ := sub_pos.mpr ht_gt
    have hb := hε_bound (A / (2 * (t - t₀))) (by positivity) t ht
    have hcancel : (A / (2 * (t - t₀))) * (t - t₀) = A / 2 := by field_simp [hdt_pos.ne']
    linarith
  have hrpow_le : (1 - C * p * B ^ p * (t - t₀)) ^ (-1 / p) ≤ (1 / 2 : ℝ) ^ (-1 / p) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) (hbase_ge t ht)
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) hp_pos.le)
  exact hFy.trans (mul_le_mul_of_nonneg_left hrpow_le hB.le)

namespace GlobalAnisotropicGageFlow

variable {m : ℕ} {a : Anisotropy m} {α : ℝ} (gflow : GlobalAnisotropicGageFlow m a α)

/-- Two-sided Euclidean length and upper `λ(t)` bounds. -/
lemma exists_L_and_lam_bounds (hLs_lim : 0 < gflow.anisotropicLengthLimit) :
    ∃ l_min l_max Λ : ℝ, 0 < l_min ∧ 0 < Λ ∧
      ∀ t ∈ Ici 0, l_min ≤ gflow.L t ∧ gflow.L t ≤ l_max ∧ gflow.lam t ≤ Λ := by
  obtain ⟨σ_min, σ_max, hσ_min_pos, hσ_bounds⟩ := a.exists_σ_bounds gflow.hm
  have hσ_max_pos : 0 < σ_max :=
    lt_of_lt_of_le (lt_of_lt_of_le hσ_min_pos (hσ_bounds 0).1) (hσ_bounds 0).2
  set l_min : ℝ := gflow.anisotropicLengthLimit / σ_max
  set l_max : ℝ := gflow.Ls 0 / σ_min
  have hl_min_pos : 0 < l_min := div_pos hLs_lim hσ_max_pos
  set Λ : ℝ := (a.totalAnisotropicCurvature / l_min) ^ α
  have hΛ_pos : 0 < Λ :=
    Real.rpow_pos_of_pos (div_pos (a.totalAnisotropicCurvature_pos gflow.hm) hl_min_pos) _
  refine ⟨l_min, l_max, Λ, hl_min_pos, hΛ_pos, fun t ht ↦ ?_⟩
  have hden_int : IntervalIntegrable (fun θ ↦ a.φ θ / (gflow.v θ t) ^ (1 / α))
      volume 0 (period m) :=
    (a.φ_smooth.continuous.div
      ((gflow.v_slice_smooth ht).continuous.rpow_const fun θ ↦
        Or.inl (gflow.v_pos θ t ht).ne')
      fun θ ↦ (Real.rpow_pos_of_pos (gflow.v_pos θ t ht) _).ne').intervalIntegrable _ _
  have hnum_int : IntervalIntegrable (fun θ ↦ a.σ θ * a.φ θ / (gflow.v θ t) ^ (1 / α))
      volume 0 (period m) :=
    ((a.smooth.continuous.mul a.φ_smooth.continuous).div
      ((gflow.v_slice_smooth ht).continuous.rpow_const fun θ ↦
        Or.inl (gflow.v_pos θ t ht).ne')
      fun θ ↦ (Real.rpow_pos_of_pos (gflow.v_pos θ t ht) _).ne').intervalIntegrable _ _
  have hLs_le_σL : gflow.Ls t ≤ σ_max * gflow.L t := by
    rw [gflow.Ls_def, angleAnisotropicLength_def, gflow.L_def, angleLength_def,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (period_nonneg m) hnum_int (hden_int.const_mul σ_max)
      fun θ _ ↦ ?_
    have hden_nn : 0 ≤ a.φ θ / (gflow.v θ t) ^ (1 / α) :=
      div_nonneg (a.φ_pos θ).le (Real.rpow_nonneg (gflow.v_pos θ t ht).le _)
    calc a.σ θ * a.φ θ / (gflow.v θ t) ^ (1 / α)
        = a.σ θ * (a.φ θ / (gflow.v θ t) ^ (1 / α)) := by ring
      _ ≤ σ_max * (a.φ θ / (gflow.v θ t) ^ (1 / α)) :=
          mul_le_mul_of_nonneg_right (hσ_bounds θ).2 hden_nn
  have hσL_le_Ls : σ_min * gflow.L t ≤ gflow.Ls t := by
    rw [gflow.Ls_def, angleAnisotropicLength_def, gflow.L_def, angleLength_def,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (period_nonneg m) (hden_int.const_mul σ_min) hnum_int
      fun θ _ ↦ ?_
    have hden_nn : 0 ≤ a.φ θ / (gflow.v θ t) ^ (1 / α) :=
      div_nonneg (a.φ_pos θ).le (Real.rpow_nonneg (gflow.v_pos θ t ht).le _)
    calc σ_min * (a.φ θ / (gflow.v θ t) ^ (1 / α))
        ≤ a.σ θ * (a.φ θ / (gflow.v θ t) ^ (1 / α)) :=
          mul_le_mul_of_nonneg_right (hσ_bounds θ).1 hden_nn
      _ = a.σ θ * a.φ θ / (gflow.v θ t) ^ (1 / α) := by ring
  have hl_min_le : l_min ≤ gflow.L t :=
    (div_le_iff₀ hσ_max_pos).mpr ((gflow.anisotropicLengthLimit_le ht).trans (by linarith))
  have hl_max_ge : gflow.L t ≤ l_max :=
    (le_div_iff₀ hσ_min_pos).mpr
      (by linarith [gflow.antitoneOn_Ls (show (0 : ℝ) ∈ Ici 0 from le_rfl) ht ht])
  have hlam_le : gflow.lam t ≤ Λ := (gflow.lam_le_rpow_div ht).trans
    (Real.rpow_le_rpow (div_nonneg (a.totalAnisotropicCurvature_pos gflow.hm).le
      (gflow.L_pos ht).le)
      (div_le_div_of_nonneg_left (a.totalAnisotropicCurvature_pos gflow.hm).le
        hl_min_pos hl_min_le)
      gflow.hα_pos.le)
  exact ⟨hl_min_le, hl_max_ge, hlam_le⟩

/-- Dissipation identity `𝒟(t) = ∫_0^{2mπ} φ(θ) v(θ, t) dθ - λ(t) K_σ`. -/
lemma dissipation_eq_integral_sub {t : ℝ} (ht : t ∈ Ici 0) :
    gflow.dissipation t =
      (∫ θ in (0 : ℝ)..period m, a.φ θ * gflow.v θ t) -
        gflow.lam t * a.totalAnisotropicCurvature := by
  have hv_s := gflow.v_slice_smooth ht
  have hv_pos : ∀ θ, 0 < gflow.v θ t := fun θ ↦ gflow.v_pos θ t ht
  have hden_c : Continuous (fun θ ↦ a.φ θ / (gflow.v θ t) ^ (1 / α)) :=
    a.φ_smooth.continuous.div
      (hv_s.continuous.rpow_const fun θ ↦ Or.inl (hv_pos θ).ne')
      fun θ ↦ (Real.rpow_pos_of_pos (hv_pos θ) _).ne'
  have hvr_c : Continuous (fun θ ↦ (gflow.v θ t) ^ (1 / α)) :=
    hv_s.continuous.rpow_const fun θ ↦ Or.inl (hv_pos θ).ne'
  have hvlam_c : Continuous (fun θ ↦ gflow.v θ t - gflow.lam t) :=
    hv_s.continuous.sub continuous_const
  have h1 : (∫ θ in (0 : ℝ)..period m,
      (gflow.v θ t) ^ (1 / α) * (gflow.v θ t - gflow.lam t) *
        (a.φ θ / (gflow.v θ t) ^ (1 / α))) =
      (∫ θ in (0 : ℝ)..period m, a.φ θ * gflow.v θ t) -
        gflow.lam t * a.totalAnisotropicCurvature := by
    have hcongr : (∫ θ in (0 : ℝ)..period m,
        (gflow.v θ t) ^ (1 / α) * (gflow.v θ t - gflow.lam t) *
          (a.φ θ / (gflow.v θ t) ^ (1 / α))) =
        ∫ θ in (0 : ℝ)..period m, (a.φ θ * gflow.v θ t - gflow.lam t * a.φ θ) := by
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      have hne : (gflow.v θ t) ^ (1 / α) ≠ 0 := (Real.rpow_pos_of_pos (hv_pos θ) _).ne'
      field_simp [hne]
    have hiA : IntervalIntegrable (fun θ ↦ a.φ θ * gflow.v θ t) volume 0 (period m) :=
      (a.φ_smooth.continuous.mul hv_s.continuous).intervalIntegrable _ _
    have hiB : IntervalIntegrable (fun θ ↦ gflow.lam t * a.φ θ) volume 0 (period m) :=
      (continuous_const.mul a.φ_smooth.continuous).intervalIntegrable _ _
    rw [hcongr, intervalIntegral.integral_sub hiA hiB,
      intervalIntegral.integral_const_mul, a.totalAnisotropicCurvature_def]
  have h2 : (∫ θ in (0 : ℝ)..period m,
      (gflow.lam t) ^ (1 / α) * (gflow.v θ t - gflow.lam t) *
        (a.φ θ / (gflow.v θ t) ^ (1 / α))) = 0 := by
    have hcongr : (∫ θ in (0 : ℝ)..period m,
        (gflow.lam t) ^ (1 / α) * (gflow.v θ t - gflow.lam t) *
          (a.φ θ / (gflow.v θ t) ^ (1 / α))) =
        (gflow.lam t) ^ (1 / α) *
          ∫ θ in (0 : ℝ)..period m, (a.φ θ * (gflow.v θ t) ^ (1 - 1 / α) -
            gflow.lam t * (a.φ θ / (gflow.v θ t) ^ (1 / α))) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      have hv0 := hv_pos θ
      rw [sub_eq_add_neg, sub_eq_add_neg (1 : ℝ), Real.rpow_add hv0, Real.rpow_one,
        Real.rpow_neg hv0.le, div_eq_mul_inv]; ring
    have hiC : IntervalIntegrable (fun θ ↦ a.φ θ * (gflow.v θ t) ^ (1 - 1 / α))
        volume 0 (period m) :=
      (a.φ_smooth.continuous.mul
        (hv_s.continuous.rpow_const fun θ ↦ Or.inl (hv_pos θ).ne')).intervalIntegrable _ _
    have hiD : IntervalIntegrable (fun θ ↦ gflow.lam t * (a.φ θ / (gflow.v θ t) ^ (1 / α)))
        volume 0 (period m) :=
      (continuous_const.mul hden_c).intervalIntegrable _ _
    rw [hcongr, intervalIntegral.integral_sub hiC hiD, intervalIntegral.integral_const_mul]
    have hL_ne : angleLength m a α (fun θ ↦ gflow.v θ t) ≠ 0 := (gflow.L_pos ht).ne'
    change (gflow.lam t) ^ (1 / α) *
      (nonlocalNumerator m a α (fun θ ↦ gflow.v θ t) -
        (nonlocalNumerator m a α (fun θ ↦ gflow.v θ t) /
          angleLength m a α (fun θ ↦ gflow.v θ t)) *
          angleLength m a α (fun θ ↦ gflow.v θ t)) = 0
    rw [div_mul_cancel₀ _ hL_ne, sub_self, mul_zero]
  rw [gflow.dissipation_def]
  have hiL : IntervalIntegrable
      (fun θ ↦ (gflow.v θ t) ^ (1 / α) * (gflow.v θ t - gflow.lam t) *
        (a.φ θ / (gflow.v θ t) ^ (1 / α))) volume 0 (period m) :=
    ((hvr_c.mul hvlam_c).mul hden_c).intervalIntegrable _ _
  have hiR : IntervalIntegrable
      (fun θ ↦ (gflow.lam t) ^ (1 / α) * (gflow.v θ t - gflow.lam t) *
        (a.φ θ / (gflow.v θ t) ^ (1 / α))) volume 0 (period m) :=
    ((continuous_const.mul hvlam_c).mul hden_c).intervalIntegrable _ _
  have hsplit : (∫ θ in (0 : ℝ)..period m,
      ((gflow.v θ t) ^ (1 / α) - (gflow.lam t) ^ (1 / α)) *
        (gflow.v θ t - gflow.lam t) * (a.φ θ / (gflow.v θ t) ^ (1 / α))) =
      (∫ θ in (0 : ℝ)..period m,
        (gflow.v θ t) ^ (1 / α) * (gflow.v θ t - gflow.lam t) *
          (a.φ θ / (gflow.v θ t) ^ (1 / α))) -
      (∫ θ in (0 : ℝ)..period m,
        (gflow.lam t) ^ (1 / α) * (gflow.v θ t - gflow.lam t) *
          (a.φ θ / (gflow.v θ t) ^ (1 / α))) := by
    rw [← intervalIntegral.integral_sub hiL hiR]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    ring
  rw [hsplit, h1, h2, sub_zero]

/-- Superlinear differential inequality `F'(t) ≤ C F(t)^{p+1}` for `F(t) = ∫_0^{2mπ} v(θ, t) dθ`. -/
lemma exists_integral_v_ode_ineq :
    ∃ C_F : ℝ, 0 < C_F ∧
      ∀ t ∈ Ioi 0,
        DifferentiableAt ℝ (fun s ↦ ∫ θ in (0 : ℝ)..period m, gflow.v θ s) t ∧
          deriv (fun s ↦ ∫ θ in (0 : ℝ)..period m, gflow.v θ s) t ≤
            C_F * (∫ θ in (0 : ℝ)..period m, gflow.v θ t) ^ (gflow.p + 1) := by
  obtain ⟨φ_min, φ_max, hφ_min_pos, hφ_bounds⟩ := a.exists_φ_bounds gflow.hm
  have hφ_max_pos : 0 < φ_max :=
    lt_of_lt_of_le (lt_of_lt_of_le hφ_min_pos (hφ_bounds 0).1) (hφ_bounds 0).2
  have hp_pos : 0 < gflow.p := by linarith [gflow.two_le_p]
  let b : ℝ → ℝ := fun θ ↦ α / a.φ θ
  have hb_sm : ContDiff ℝ ∞ b := contDiff_const.div a.φ_smooth fun θ ↦ (a.φ_pos θ).ne'
  have hb1_sm : ContDiff ℝ ∞ (deriv b) := by simpa using hb_sm.iterate_deriv 1
  have hb2_sm : ContDiff ℝ ∞ (deriv (deriv b)) := by simpa using hb1_sm.iterate_deriv 1
  have hb_per : Periodic b (period m) := fun θ ↦ by dsimp [b]; rw [a.φ_periodic θ]
  have hb_lo : ∀ θ, α / φ_max ≤ b θ := fun θ ↦
    div_le_div_of_nonneg_left gflow.hα_pos.le (a.φ_pos θ) (hφ_bounds θ).2
  have hb2_cont : Continuous (fun θ ↦ |b θ + (1 / (gflow.p + 1)) * deriv (deriv b) θ|) :=
    (hb_sm.continuous.add (continuous_const.mul hb2_sm.continuous)).abs
  obtain ⟨θ_b, _, hmax_b⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (period_nonneg m)) hb2_cont.continuousOn
  set M_b : ℝ := max 1 (|b θ_b + (1 / (gflow.p + 1)) * deriv (deriv b) θ_b|)
  have hMb_pos : 0 < M_b := by positivity
  have hb2_per : Periodic (fun θ ↦ |b θ + (1 / (gflow.p + 1)) * deriv (deriv b) θ|) (period m) :=
    fun θ ↦ by
      have hd1 := periodic_deriv_global (hb_sm.differentiable (by simp)) hb_per
      have hd2 := periodic_deriv_global (hb1_sm.differentiable (by simp)) hd1
      dsimp only; rw [hb_per θ, hd2 θ]
  have hb2_le : ∀ θ, |b θ + (1 / (gflow.p + 1)) * deriv (deriv b) θ| ≤ M_b := fun θ ↦ by
    obtain ⟨y, hy, hy_eq⟩ := hb2_per.exists_mem_Ico (period_pos gflow.hm) θ 0
    rw [zero_add] at hy; rw [hy_eq]
    exact (hmax_b (Ico_subset_Icc_self hy)).trans (le_max_right _ _)
  have hP_pos : 0 < period m := period_pos gflow.hm
  obtain ⟨N, hN_gt⟩ := exists_nat_gt
    (Real.sqrt (M_b * 2 * (period m) ^ 2 * ((gflow.p + 1) / 2) ^ 2 /
      (gflow.p * (α / φ_max))) + 1)
  have hN_pos : (0 : ℝ) < N := by
    have := Real.sqrt_nonneg (M_b * 2 * (period m) ^ 2 * ((gflow.p + 1) / 2) ^ 2 /
      (gflow.p * (α / φ_max)))
    linarith
  have habsorb : M_b * (2 * (period m / (N : ℝ)) ^ 2 * ((gflow.p + 1) / 2) ^ 2) ≤
      gflow.p * (α / φ_max) := by
    have hden_pos : 0 < gflow.p * (α / φ_max) := mul_pos hp_pos (div_pos gflow.hα_pos hφ_max_pos)
    have hsq : M_b * 2 * (period m) ^ 2 * ((gflow.p + 1) / 2) ^ 2 /
        (gflow.p * (α / φ_max)) ≤ (N : ℝ) ^ 2 := by
      have h1 : Real.sqrt (M_b * 2 * (period m) ^ 2 * ((gflow.p + 1) / 2) ^ 2 /
          (gflow.p * (α / φ_max))) ≤ (N : ℝ) := by linarith
      calc M_b * 2 * (period m) ^ 2 * ((gflow.p + 1) / 2) ^ 2 / (gflow.p * (α / φ_max))
          = (Real.sqrt (M_b * 2 * (period m) ^ 2 * ((gflow.p + 1) / 2) ^ 2 /
              (gflow.p * (α / φ_max)))) ^ 2 := (Real.sq_sqrt (by positivity)).symm
        _ ≤ (N : ℝ) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    have hmul := (div_le_iff₀ hden_pos).mp hsq
    calc M_b * (2 * (period m / (N : ℝ)) ^ 2 * ((gflow.p + 1) / 2) ^ 2)
        = (M_b * 2 * (period m) ^ 2 * ((gflow.p + 1) / 2) ^ 2) / (N : ℝ) ^ 2 := by
          field_simp [hN_pos.ne']
      _ ≤ gflow.p * (α / φ_max) := (div_le_iff₀ (sq_pos_of_pos hN_pos)).mpr (by linarith)
  set C_F : ℝ := M_b * (2 * period m * ((N : ℝ) / period m) ^ (gflow.p + 1))
  refine ⟨C_F, by positivity, fun t ht ↦ ?_⟩
  have hd_F : HasDerivAt (fun s ↦ ∫ θ in (0 : ℝ)..period m, gflow.v θ s)
      (∫ θ in (0 : ℝ)..period m, deriv (gflow.v θ) t) t := by
    set r : ℝ := t / 2
    have hr : 0 < r := half_pos ht
    have ht0 : 0 < t := ht
    have hK_sub : Icc (t - r) (t + r) ⊆ Ioi 0 := fun s hs ↦ by
      change 0 < s; dsimp only [r] at hs; linarith [hs.1, ht0]
    have hopen : IsOpen ((univ : Set ℝ) ×ˢ Ioi (0 : ℝ)) := isOpen_univ.prod isOpen_Ioi
    have hv_open : ContDiffOn ℝ ∞ (uncurry gflow.v) (univ ×ˢ Ioi 0) :=
      gflow.v_smooth.mono (prod_mono Subset.rfl Ioi_subset_Ici_self)
    have hvt_c : ContinuousOn (uncurry fun s θ ↦ deriv (gflow.v θ) s)
        (Icc (t - r) (t + r) ×ˢ Icc 0 (period m)) := by
      have hclm : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ fderiv ℝ (uncurry gflow.v) p (0, 1))
          (univ ×ˢ Ioi 0) :=
        ((hv_open.fderivWithin hopen.uniqueDiffOn (n := ∞) le_rfl).clm_apply
          contDiffOn_const).congr fun p hp ↦ by rw [fderivWithin_of_isOpen hopen hp]
      have hswap : ContinuousOn (fun p : ℝ × ℝ ↦ (p.2, p.1))
          (Icc (t - r) (t + r) ×ˢ Icc 0 (period m)) :=
        ((continuous_snd (X := ℝ) (Y := ℝ)).prodMk (continuous_fst (X := ℝ) (Y := ℝ))).continuousOn
      refine (hclm.continuousOn.comp hswap fun p hp ↦ ⟨mem_univ p.2, hK_sub hp.1⟩).congr
        fun p hp ↦ ?_
      have hv_at := hv_open.contDiffAt
        (hopen.mem_nhds (Set.mk_mem_prod (mem_univ p.2) (hK_sub hp.1)))
      have hline : HasDerivAt (fun s : ℝ ↦ (p.2, s)) (0, 1) p.1 :=
        (hasDerivAt_const p.1 p.2).prodMk (hasDerivAt_id p.1)
      have hd := (hv_at.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt p.1 hline
      simpa [Function.comp_def, uncurry] using hd.deriv
    obtain ⟨⟨s_m, θ_m⟩, _, hmax_vt⟩ :=
      (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
        ((nonempty_Icc (a := t - r) (b := t + r).mpr (by linarith)).prod
          (nonempty_Icc (a := (0 : ℝ)) (b := period m).mpr hP_pos.le)) hvt_c.norm
    have hF_meas : ∀ᶠ s in 𝓝 t,
        AEStronglyMeasurable (fun θ ↦ gflow.v θ s) (volume.restrict (Ι 0 (period m))) := by
      filter_upwards [Icc_mem_nhds (a := t - r) (b := t + r) (by linarith) (by linarith)] with s hs
      rw [uIoc_of_le hP_pos.le]
      exact ((gflow.v_slice_smooth (hK_sub hs).le).continuous.continuousOn.mono
        Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    have hbound : ∀ᵐ θ ∂volume, θ ∈ Ι 0 (period m) → ∀ s ∈ Icc (t - r) (t + r),
        ‖deriv (gflow.v θ) s‖ ≤ ‖deriv (gflow.v θ_m) s_m‖ :=
      Filter.Eventually.of_forall fun θ hθ s hs ↦ by
        rw [uIoc_of_le hP_pos.le] at hθ
        have hm := hmax_vt (Set.mk_mem_prod hs (Ioc_subset_Icc_self hθ))
        simpa [uncurry] using hm
    have hdiff_pt : ∀ᵐ θ ∂volume, θ ∈ Ι 0 (period m) → ∀ s ∈ Icc (t - r) (t + r),
        HasDerivAt (fun u ↦ gflow.v θ u) (deriv (gflow.v θ) s) s :=
      Filter.Eventually.of_forall fun θ _ s hs ↦ by
        have hv_at := hv_open.contDiffAt (hopen.mem_nhds (Set.mk_mem_prod (mem_univ θ) (hK_sub hs)))
        exact ((hv_at.comp s (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
          (by simp)).hasDerivAt
    have hslice_c : ContinuousOn (fun θ ↦ uncurry (fun s θ' ↦ deriv (gflow.v θ') s) (t, θ))
        (Icc 0 (period m)) :=
      hvt_c.comp ((continuous_const (y := t)).prodMk continuous_id).continuousOn
        fun θ hθ ↦ Set.mk_mem_prod ⟨by linarith, by linarith⟩ hθ
    have hslice_meas :
        AEStronglyMeasurable (fun θ ↦ deriv (gflow.v θ) t) (volume.restrict (Ι 0 (period m))) := by
      rw [uIoc_of_le hP_pos.le]
      exact (hslice_c.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Icc_mem_nhds (a := t - r) (b := t + r) (by linarith) (by linarith)) hF_meas
      ((gflow.v_slice_smooth ht.le).continuous.intervalIntegrable _ _)
      hslice_meas hbound intervalIntegrable_const hdiff_pt).2
  refine ⟨hd_F.differentiableAt, ?_⟩
  rw [hd_F.deriv]
  have hv_s := gflow.v_slice_smooth ht.le
  have hv1_s : ContDiff ℝ ∞ (deriv (fun θ' ↦ gflow.v θ' t)) := by simpa using hv_s.iterate_deriv 1
  have hv2_s : ContDiff ℝ ∞ (deriv (deriv (fun θ' ↦ gflow.v θ' t))) := by
    simpa using hv1_s.iterate_deriv 1
  have hv_pos : ∀ θ, 0 < gflow.v θ t := fun θ ↦ gflow.v_pos θ t ht.le
  have hlam_pos : 0 < gflow.lam t := gflow.lam_pos ht.le
  have hvp_sm : ContDiff ℝ ∞ (fun θ ↦ b θ * (gflow.v θ t) ^ gflow.p) :=
    hb_sm.mul (contDiff_rpow_of_pos hv_s hv_pos gflow.p)
  have hvp1_sm : ContDiff ℝ ∞ (fun θ ↦ (gflow.v θ t) ^ (gflow.p + 1)) :=
    contDiff_rpow_of_pos hv_s hv_pos (gflow.p + 1)
  have h1_le : (∫ θ in (0 : ℝ)..period m, deriv (gflow.v θ) t) ≤
      (∫ θ in (0 : ℝ)..period m,
        b θ * (gflow.v θ t) ^ gflow.p * deriv (deriv (fun θ' ↦ gflow.v θ' t)) θ) +
      (∫ θ in (0 : ℝ)..period m, b θ * (gflow.v θ t) ^ (gflow.p + 1)) := by
    have hint1 : IntervalIntegrable (fun θ ↦ b θ * (gflow.v θ t) ^ gflow.p *
        deriv (deriv (fun θ' ↦ gflow.v θ' t)) θ) volume 0 (period m) :=
      (hvp_sm.continuous.mul hv2_s.continuous).intervalIntegrable 0 (period m)
    have hint2 : IntervalIntegrable (fun θ ↦ b θ * (gflow.v θ t) ^ (gflow.p + 1))
        volume 0 (period m) :=
      (hb_sm.continuous.mul hvp1_sm.continuous).intervalIntegrable 0 (period m)
    rw [← intervalIntegral.integral_add hint1 hint2,
      intervalIntegral.integral_congr fun θ _ ↦ gflow.v_evol θ t ht]
    refine intervalIntegral.integral_mono_on hP_pos.le
      ((hvp_sm.continuous.mul
        ((hv2_s.continuous.add hv_s.continuous).sub continuous_const)).intervalIntegrable 0
        (period m)) (hint1.add hint2) fun θ _ ↦ ?_
    change b θ * (gflow.v θ t) ^ gflow.p *
        (deriv (deriv (fun θ' ↦ gflow.v θ' t)) θ + gflow.v θ t - gflow.lam t) ≤ _
    have hcoeff_nn : 0 ≤ b θ * (gflow.v θ t) ^ gflow.p :=
      mul_nonneg (div_nonneg gflow.hα_pos.le (a.φ_pos θ).le) (Real.rpow_nonneg (hv_pos θ).le _)
    have hvp1 : (gflow.v θ t) ^ gflow.p * gflow.v θ t = (gflow.v θ t) ^ (gflow.p + 1) := by
      rw [add_comm gflow.p 1, Real.rpow_add (hv_pos θ), Real.rpow_one]; ring
    calc b θ * (gflow.v θ t) ^ gflow.p *
          (deriv (deriv (fun θ' ↦ gflow.v θ' t)) θ + gflow.v θ t - gflow.lam t)
        ≤ b θ * (gflow.v θ t) ^ gflow.p *
            (deriv (deriv (fun θ' ↦ gflow.v θ' t)) θ + gflow.v θ t) :=
          mul_le_mul_of_nonneg_left (by linarith) hcoeff_nn
      _ = b θ * (gflow.v θ t) ^ gflow.p * deriv (deriv (fun θ' ↦ gflow.v θ' t)) θ +
            b θ * ((gflow.v θ t) ^ gflow.p * gflow.v θ t) := by ring
      _ = _ := by rw [hvp1]
  have hibp1 : (∫ θ in (0 : ℝ)..period m,
      b θ * (gflow.v θ t) ^ gflow.p * deriv (deriv (fun θ' ↦ gflow.v θ' t)) θ) =
      -(∫ θ in (0 : ℝ)..period m,
        gflow.p * b θ * (gflow.v θ t) ^ (gflow.p - 1) * (deriv (fun θ' ↦ gflow.v θ' t) θ) ^ 2) +
      (1 / (gflow.p + 1)) * ∫ θ in (0 : ℝ)..period m,
        deriv (deriv b) θ * (gflow.v θ t) ^ (gflow.p + 1) := by
    have hper1 : Periodic (fun θ ↦ b θ * (gflow.v θ t) ^ gflow.p) (period m) := fun θ ↦ by
      have hvper := gflow.v_periodic t ht.le θ
      dsimp only at hvper ⊢
      rw [hb_per θ, hvper]
    have hper2 : Periodic (deriv (fun θ' ↦ gflow.v θ' t)) (period m) :=
      periodic_deriv_global (hv_s.differentiable (by simp)) (gflow.v_periodic t ht.le)
    rw [integral_mul_deriv_eq_neg_global hvp_sm hv1_s hper1 hper2]
    have hd_vp : ∀ θ, deriv (fun θ' ↦ b θ' * (gflow.v θ' t) ^ gflow.p) θ =
        deriv b θ * (gflow.v θ t) ^ gflow.p +
          gflow.p * b θ * (gflow.v θ t) ^ (gflow.p - 1) * deriv (fun θ' ↦ gflow.v θ' t) θ :=
      fun θ ↦ by
        have hd1 := (hb_sm.differentiable (by simp) θ).hasDerivAt
        have hd2 := ((hv_s.differentiable (by simp) θ).hasDerivAt).rpow_const
          (p := gflow.p) (Or.inl (hv_pos θ).ne')
        convert (hd1.mul hd2).deriv using 1; ring
    have hd_vp1 : ∀ θ, deriv (fun θ' ↦ (gflow.v θ' t) ^ (gflow.p + 1)) θ =
        (gflow.p + 1) * (gflow.v θ t) ^ gflow.p * deriv (fun θ' ↦ gflow.v θ' t) θ := fun θ ↦ by
      have hd := ((hv_s.differentiable (by simp) θ).hasDerivAt).rpow_const
        (p := gflow.p + 1) (Or.inl (hv_pos θ).ne')
      convert hd.deriv using 1
      rw [show gflow.p + 1 - 1 = gflow.p by ring]; ring
    have hibp2 := integral_mul_deriv_eq_neg_global hb1_sm hvp1_sm
      (periodic_deriv_global (hb_sm.differentiable (by simp)) hb_per)
      (fun θ ↦ by
        have hvper := gflow.v_periodic t ht.le θ
        dsimp only at hvper ⊢
        rw [hvper])
    have hcongr2 : (∫ θ in (0 : ℝ)..period m,
        deriv b θ * deriv (fun θ' ↦ (gflow.v θ' t) ^ (gflow.p + 1)) θ) =
        (gflow.p + 1) * ∫ θ in (0 : ℝ)..period m,
          deriv b θ * (gflow.v θ t) ^ gflow.p * deriv (fun θ' ↦ gflow.v θ' t) θ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      rw [hd_vp1 θ]; ring
    rw [hcongr2] at hibp2
    have hp1_ne : gflow.p + 1 ≠ 0 := by linarith
    have hterm_b : (∫ θ in (0 : ℝ)..period m,
        deriv b θ * (gflow.v θ t) ^ gflow.p * deriv (fun θ' ↦ gflow.v θ' t) θ) =
        -(1 / (gflow.p + 1)) * ∫ θ in (0 : ℝ)..period m,
          deriv (deriv b) θ * (gflow.v θ t) ^ (gflow.p + 1) := by
      have := congrArg (· * (1 / (gflow.p + 1))) hibp2
      field_simp [hp1_ne] at this ⊢; linarith
    have hintA : IntervalIntegrable (fun θ ↦ deriv b θ * (gflow.v θ t) ^ gflow.p *
        deriv (fun θ' ↦ gflow.v θ' t) θ) volume 0 (period m) :=
      ((hb1_sm.continuous.mul
        (hv_s.continuous.rpow_const fun θ ↦ Or.inl (hv_pos θ).ne')).mul
        hv1_s.continuous).intervalIntegrable 0 (period m)
    have hintB : IntervalIntegrable (fun θ ↦ gflow.p * b θ * (gflow.v θ t) ^ (gflow.p - 1) *
        (deriv (fun θ' ↦ gflow.v θ' t) θ) ^ 2) volume 0 (period m) :=
      ((((continuous_const.mul hb_sm.continuous).mul
        (hv_s.continuous.rpow_const fun θ ↦ Or.inl (hv_pos θ).ne'))).mul
        (hv1_s.continuous.pow 2)).intervalIntegrable 0 (period m)
    have hcongr1 : (∫ θ in (0 : ℝ)..period m,
        deriv (fun θ' ↦ b θ' * (gflow.v θ' t) ^ gflow.p) θ *
          deriv (fun θ' ↦ gflow.v θ' t) θ) =
        (∫ θ in (0 : ℝ)..period m,
          deriv b θ * (gflow.v θ t) ^ gflow.p * deriv (fun θ' ↦ gflow.v θ' t) θ) +
        (∫ θ in (0 : ℝ)..period m,
          gflow.p * b θ * (gflow.v θ t) ^ (gflow.p - 1) *
            (deriv (fun θ' ↦ gflow.v θ' t) θ) ^ 2) := by
      rw [← intervalIntegral.integral_add hintA hintB]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      rw [hd_vp θ]; ring
    rw [hcongr1, hterm_b]; ring
  have hgrad_bound : gflow.p * (α / φ_max) *
      (∫ θ in (0 : ℝ)..period m, (gflow.v θ t) ^ (gflow.p - 1) *
        (deriv (fun θ' ↦ gflow.v θ' t) θ) ^ 2) ≤
      ∫ θ in (0 : ℝ)..period m,
        gflow.p * b θ * (gflow.v θ t) ^ (gflow.p - 1) *
          (deriv (fun θ' ↦ gflow.v θ' t) θ) ^ 2 := by
    have hvp1_c : Continuous (fun θ ↦ (gflow.v θ t) ^ (gflow.p - 1)) :=
      hv_s.continuous.rpow_const fun θ ↦ Or.inl (hv_pos θ).ne'
    have hi_lo : IntervalIntegrable (fun θ ↦ gflow.p * (α / φ_max) *
        ((gflow.v θ t) ^ (gflow.p - 1) * (deriv (fun θ' ↦ gflow.v θ' t) θ) ^ 2))
        volume 0 (period m) :=
      (continuous_const.mul (hvp1_c.mul (hv1_s.continuous.pow 2))).intervalIntegrable _ _
    have hi_hi : IntervalIntegrable (fun θ ↦ gflow.p * b θ * (gflow.v θ t) ^ (gflow.p - 1) *
        (deriv (fun θ' ↦ gflow.v θ' t) θ) ^ 2) volume 0 (period m) :=
      ((((continuous_const.mul hb_sm.continuous).mul hvp1_c)).mul
        (hv1_s.continuous.pow 2)).intervalIntegrable _ _
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hP_pos.le hi_lo hi_hi fun θ _ ↦ ?_
    have hnn : 0 ≤ gflow.p * ((gflow.v θ t) ^ (gflow.p - 1) *
        (deriv (fun θ' ↦ gflow.v θ' t) θ) ^ 2) :=
      mul_nonneg hp_pos.le (mul_nonneg (Real.rpow_nonneg (hv_pos θ).le _) (sq_nonneg _))
    calc gflow.p * (α / φ_max) *
          ((gflow.v θ t) ^ (gflow.p - 1) * (deriv (fun θ' ↦ gflow.v θ' t) θ) ^ 2)
        = (α / φ_max) * (gflow.p * ((gflow.v θ t) ^ (gflow.p - 1) *
            (deriv (fun θ' ↦ gflow.v θ' t) θ) ^ 2)) := by ring
      _ ≤ b θ * (gflow.p * ((gflow.v θ t) ^ (gflow.p - 1) *
            (deriv (fun θ' ↦ gflow.v θ' t) θ) ^ 2)) :=
          mul_le_mul_of_nonneg_right (hb_lo θ) hnn
      _ = _ := by ring
  have hpow_bound : (1 / (gflow.p + 1)) *
      (∫ θ in (0 : ℝ)..period m, deriv (deriv b) θ * (gflow.v θ t) ^ (gflow.p + 1)) +
      (∫ θ in (0 : ℝ)..period m, b θ * (gflow.v θ t) ^ (gflow.p + 1)) ≤
      M_b * ∫ θ in (0 : ℝ)..period m, (gflow.v θ t) ^ (gflow.p + 1) := by
    have hi_1 : IntervalIntegrable
        (fun θ ↦ (1 / (gflow.p + 1)) * (deriv (deriv b) θ * (gflow.v θ t) ^ (gflow.p + 1)))
        volume 0 (period m) :=
      (continuous_const.mul (hb2_sm.continuous.mul hvp1_sm.continuous)).intervalIntegrable
        0 (period m)
    have hi_2 : IntervalIntegrable (fun θ ↦ b θ * (gflow.v θ t) ^ (gflow.p + 1))
        volume 0 (period m) :=
      (hb_sm.continuous.mul hvp1_sm.continuous).intervalIntegrable 0 (period m)
    have hi_3 : IntervalIntegrable (fun θ ↦ M_b * (gflow.v θ t) ^ (gflow.p + 1))
        volume 0 (period m) :=
      (continuous_const.mul hvp1_sm.continuous).intervalIntegrable 0 (period m)
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hi_1 hi_2,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hP_pos.le (hi_1.add hi_2) hi_3 fun θ _ ↦ ?_
    have hv_nn : 0 ≤ (gflow.v θ t) ^ (gflow.p + 1) := Real.rpow_nonneg (hv_pos θ).le _
    calc 1 / (gflow.p + 1) * (deriv (deriv b) θ * (gflow.v θ t) ^ (gflow.p + 1)) +
          b θ * (gflow.v θ t) ^ (gflow.p + 1)
        = (b θ + (1 / (gflow.p + 1)) * deriv (deriv b) θ) * (gflow.v θ t) ^ (gflow.p + 1) := by
          ring
      _ ≤ |b θ + (1 / (gflow.p + 1)) * deriv (deriv b) θ| * (gflow.v θ t) ^ (gflow.p + 1) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hv_nn
      _ ≤ M_b * (gflow.v θ t) ^ (gflow.p + 1) :=
          mul_le_mul_of_nonneg_right (hb2_le θ) hv_nn
  have hinterp := integral_rpow_p_add_one_le gflow.hm gflow.two_le_p hv_s hv_pos N
    (Nat.cast_pos.mp hN_pos)
  have hmul_interp := mul_le_mul_of_nonneg_left hinterp hMb_pos.le
  have hgrad_nn : 0 ≤ ∫ θ in (0 : ℝ)..period m,
      (gflow.v θ t) ^ (gflow.p - 1) * (deriv (fun θ' ↦ gflow.v θ' t) θ) ^ 2 :=
    intervalIntegral.integral_nonneg hP_pos.le fun θ _ ↦
      mul_nonneg (Real.rpow_nonneg (hv_pos θ).le _) (sq_nonneg _)
  have hcancel_grad : M_b * (2 * (period m / (N : ℝ)) ^ 2 * ((gflow.p + 1) / 2) ^ 2 *
      ∫ θ in (0 : ℝ)..period m, (gflow.v θ t) ^ (gflow.p - 1) *
        (deriv (fun θ' ↦ gflow.v θ' t) θ) ^ 2) ≤
      gflow.p * (α / φ_max) *
        ∫ θ in (0 : ℝ)..period m, (gflow.v θ t) ^ (gflow.p - 1) *
          (deriv (fun θ' ↦ gflow.v θ' t) θ) ^ 2 := by
    calc M_b * (2 * (period m / (N : ℝ)) ^ 2 * ((gflow.p + 1) / 2) ^ 2 *
          ∫ θ in (0 : ℝ)..period m, (gflow.v θ t) ^ (gflow.p - 1) *
            (deriv (fun θ' ↦ gflow.v θ' t) θ) ^ 2)
        = (M_b * (2 * (period m / (N : ℝ)) ^ 2 * ((gflow.p + 1) / 2) ^ 2)) *
            ∫ θ in (0 : ℝ)..period m, (gflow.v θ t) ^ (gflow.p - 1) *
              (deriv (fun θ' ↦ gflow.v θ' t) θ) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right habsorb hgrad_nn
  dsimp only [C_F]
  linarith [h1_le, hibp1, hgrad_bound, hpow_bound, hmul_interp, hcancel_grad]

end GlobalAnisotropicGageFlow

end Papers.arxiv_2610_35064

end
