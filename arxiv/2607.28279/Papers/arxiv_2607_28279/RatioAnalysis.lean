module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong-Ge Chen, Yong Liu, Juncheng Wei, Wen
   Yang, "On Sirakov's equal-frequency uniqueness conjecture", arXiv:2607.28279,
   https://arxiv.org/abs/2607.28279. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2607.28279/README.md.
-/

public import Papers.arxiv_2607_28279.Basic
public import Papers.arxiv_2607_28279.PohozaevFunctional
public import Papers.arxiv_2607_28279.RadialAsymptotics

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2607_28279.Regularity

/-!
# Component Ratio Analysis and Synchronization

Analyzes the component ratio $\eta(r) = y_2(r) / y_1(r)$ and the auxiliary Pohozaev quotient
$Z(r) = (\eta(r)^2 J_1(r) - J_2(r)) / (\theta_1 + \theta_2 \eta(r)^2)$ for positive radial weak
solutions $(y_1, y_2) \in H^1(\mathbb{R}^N) \times H^1(\mathbb{R}^N)$ of the normalised
common-potential cubic Schrödinger system in dimensions $N \in \{2, 3\}$ and weak-coupling regime
$0 < \beta < \min\{\mu_1, \mu_2\}$, proving component synchronization $y_1 = y_2$.

## Main declarations

* `ratioEta`, `ratioX`, `ratioD`, `ratioZ`: component ratio $\eta = y_2 / y_1$, weighted Pohozaev
  difference $X = \eta^2 J_1 - J_2$, positive denominator $\mathscr{D} = \theta_1 + \theta_2
  \eta^2$, and normalized quotient $Z = X / \mathscr{D}$ (with `_def` and `@[simp, grind =]`
  `_apply` API).
* `lemma5_1`: coincidence at the origin $y_1(0) = y_2(0)$ implies global radial profile equality on
  $[0, \infty)$ and $y_1 = y_2$ in $H^1(\mathbb{R}^N)$.
* `lemma5_2`: smoothness, strict positivity, critical-point concavity at the origin, radial flux
  identity, and vanishing origin flux of $\eta$ when $y_1(0) < y_2(0)$.
* `lemma5_3`: derivative formulas, algebraic expansion, origin limits, and decay at infinity under
  monotonicity for $X$, $\mathscr{D}$, and $Z$.
* `not_lt_origin_of_isWeakCommonPotSol`, `lemma5_4`: nonexistence of positive radial weak solutions
  of the common-potential system satisfying $y_1(0) < y_2(0)$.
* `prop5_5`: unconditional synchronization $y_1(r) = y_2(r)$ ($r \ge 0$) and $y_1 = y_2$ in
  $H^1(\mathbb{R}^N)$ for every positive radial weak solution of the common-potential system.

## Source correspondence

From `Weak-coupling_uniqueness-revised5.tex` (`arXiv:2607.28279`),
Section 4 (`\label{section5}`, lines 860–1407):

* `\label{5-2}` — `ratioEta`, `ratioEta_def`, `ratioEta_apply`.
* `\label{5-6}` — `ratioX`, `ratioX_def`, `ratioX_apply`, `ratioD`, `ratioD_def`, `ratioD_apply`,
  `ratioZ`, `ratioZ_def`, `ratioZ_apply`.
* `\label{lemma5-1}`, `\label{5-1}` — `lemma5_1`.
* `\label{lemma5-2}`, `\label{5-2}`, `\label{5-3}`, `\label{5-4}`, `\label{5-5}` — `lemma5_2`.
* `\label{lemma5-3}`, `\label{5-6}`, `\label{5-7}`, `\label{5-8}`, `\label{5-9}`, `\label{5-10}` —
  `lemma5_3`.
* `\label{lemma5-4}`, `\label{5-11}`, `\label{5-12}`, `\label{5-14}`, `\label{5-15}` —
  `not_lt_origin_of_isWeakCommonPotSol`, `lemma5_4`.
* `\label{prop5-5}`, `\label{5-16}` — `prop5_5`.
-/

public section
noncomputable section

namespace Papers.arxiv_2607_28279

open Asymptotics Filter MeasureTheory Metric Set TopologicalSpace
open TauCeti
open scoped ContDiff Topology

local notation "ℝ^[" N "]" => EuclideanSpace ℝ (Fin N)
local notation "⊤Ω[" N "]" => (⊤ : Opens (EuclideanSpace ℝ (Fin N)))
local notation "H¹(" Ω ")" => W1p volume Ω 2

/-! ### Component ratio and auxiliary Pohozaev quotients -/

section Definitions

/-- Radial component ratio $\eta(r) := f_2(r) / f_1(r)$. -/
def ratioEta (f₁ f₂ : ℝ → ℝ) (r : ℝ) : ℝ := f₂ r / f₁ r

/-- Definitional equality for `ratioEta`. -/
theorem ratioEta_def (f₁ f₂ : ℝ → ℝ) : ratioEta f₁ f₂ = fun r ↦ f₂ r / f₁ r := by rfl

/-- Pointwise evaluation of `ratioEta`. -/
@[simp, grind =]
theorem ratioEta_apply (f₁ f₂ : ℝ → ℝ) (r : ℝ) : ratioEta f₁ f₂ r = f₂ r / f₁ r := by rfl

/-- Weighted component Pohozaev difference $X(r) := \eta(r)^2 J_1(r) - J_2(r)$. -/
def ratioX (m : ℕ) (δ : ℝ) (V f₁ f₂ : ℝ → ℝ) (r : ℝ) : ℝ :=
  (ratioEta f₁ f₂ r) ^ 2 * pohCompJ m δ V f₁ r - pohCompJ m δ V f₂ r

/-- Definitional equality for `ratioX`. -/
theorem ratioX_def (m : ℕ) (δ : ℝ) (V f₁ f₂ : ℝ → ℝ) :
    ratioX m δ V f₁ f₂ = fun r ↦
      (ratioEta f₁ f₂ r) ^ 2 * pohCompJ m δ V f₁ r - pohCompJ m δ V f₂ r := by rfl

/-- Pointwise evaluation of `ratioX`. -/
@[simp, grind =]
theorem ratioX_apply (m : ℕ) (δ : ℝ) (V f₁ f₂ : ℝ → ℝ) (r : ℝ) :
    ratioX m δ V f₁ f₂ r =
      (ratioEta f₁ f₂ r) ^ 2 * pohCompJ m δ V f₁ r - pohCompJ m δ V f₂ r := by rfl

/-- Denominator weight $\mathscr{D}(r) := \theta_1 + \theta_2 \eta(r)^2$. -/
def ratioD (θ₁ θ₂ : ℝ) (f₁ f₂ : ℝ → ℝ) (r : ℝ) : ℝ :=
  θ₁ + θ₂ * (ratioEta f₁ f₂ r) ^ 2

/-- Definitional equality for `ratioD`. -/
theorem ratioD_def (θ₁ θ₂ : ℝ) (f₁ f₂ : ℝ → ℝ) :
    ratioD θ₁ θ₂ f₁ f₂ = fun r ↦ θ₁ + θ₂ * (ratioEta f₁ f₂ r) ^ 2 := by rfl

/-- Pointwise evaluation of `ratioD`. -/
@[simp, grind =]
theorem ratioD_apply (θ₁ θ₂ : ℝ) (f₁ f₂ : ℝ → ℝ) (r : ℝ) :
    ratioD θ₁ θ₂ f₁ f₂ r = θ₁ + θ₂ * (ratioEta f₁ f₂ r) ^ 2 := by rfl

/-- Normalized Pohozaev ratio quotient $Z(r) := X(r) / \mathscr{D}(r)$. -/
def ratioZ (m : ℕ) (δ θ₁ θ₂ : ℝ) (V f₁ f₂ : ℝ → ℝ) (r : ℝ) : ℝ :=
  ratioX m δ V f₁ f₂ r / ratioD θ₁ θ₂ f₁ f₂ r

/-- Definitional equality for `ratioZ`. -/
theorem ratioZ_def (m : ℕ) (δ θ₁ θ₂ : ℝ) (V f₁ f₂ : ℝ → ℝ) :
    ratioZ m δ θ₁ θ₂ V f₁ f₂ = fun r ↦
      ratioX m δ V f₁ f₂ r / ratioD θ₁ θ₂ f₁ f₂ r := by rfl

/-- Pointwise evaluation of `ratioZ`. -/
@[simp, grind =]
theorem ratioZ_apply (m : ℕ) (δ θ₁ θ₂ : ℝ) (V f₁ f₂ : ℝ → ℝ) (r : ℝ) :
    ratioZ m δ θ₁ θ₂ V f₁ f₂ r =
      ratioX m δ V f₁ f₂ r / ratioD θ₁ θ₂ f₁ f₂ r := by rfl

end Definitions

/-! ### Uniqueness from equal center values -/

section EqualOriginUniqueness

private lemma le_of_hasDerivAt_nonneg_Icc {g g' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg_cont : ContinuousOn g (Icc a b))
    (hg_der : ∀ s ∈ Ioo a b, HasDerivAt g (g' s) s)
    (hg_nn : ∀ s ∈ Ioo a b, 0 ≤ g' s) :
    ∀ r ∈ Icc a b, g a ≤ g r := by
  have hmono : MonotoneOn g (Icc a b) :=
    monotoneOn_of_deriv_nonneg (convex_Icc a b) hg_cont
      (fun s hs ↦ by
        rw [interior_Icc] at hs
        exact (hg_der s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        rw [interior_Icc] at hs
        rw [(hg_der s hs).deriv]
        exact hg_nn s hs)
  exact fun r hr ↦ hmono (left_mem_Icc.mpr hab) hr hr.1

private lemma abs_le_of_hasDerivAt_abs_le_Icc {f f' φ φ' : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hf0 : f 0 = 0) (hφ0 : φ 0 = 0)
    (hf_cont : ContinuousOn f (Icc 0 b)) (hφ_cont : ContinuousOn φ (Icc 0 b))
    (hf_der : ∀ s ∈ Ioo 0 b, HasDerivAt f (f' s) s)
    (hφ_der : ∀ s ∈ Ioo 0 b, HasDerivAt φ (φ' s) s)
    (hbd : ∀ s ∈ Ioo 0 b, |f' s| ≤ φ' s) :
    ∀ r ∈ Icc 0 b, |f r| ≤ φ r := by
  have h_sub := le_of_hasDerivAt_nonneg_Icc hb (hφ_cont.sub hf_cont)
    (fun s hs ↦ (hφ_der s hs).sub (hf_der s hs))
    (fun s hs ↦ by linarith [(abs_le.mp (hbd s hs)).2])
  have h_add := le_of_hasDerivAt_nonneg_Icc hb (hφ_cont.add hf_cont)
    (fun s hs ↦ (hφ_der s hs).add (hf_der s hs))
    (fun s hs ↦ by linarith [(abs_le.mp (hbd s hs)).1])
  intro r hr
  have h1 := h_sub r hr
  have h2 := h_add r hr
  simp only [Pi.sub_apply, Pi.add_apply, hf0, hφ0, sub_zero, add_zero] at h1 h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma diff_radial_ode_vanish_near_zero {m : ℕ} {d B : ℝ → ℝ}
    (hd : ContDiff ℝ ∞ d) (hB : Continuous B) (hd0 : d 0 = 0) (hdd0 : deriv d 0 = 0)
    (hode : ∀ r : ℝ, 0 < r →
      deriv (deriv d) r + ((m : ℝ) / r) * deriv d r = B r * d r) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ r ∈ Icc 0 ρ, d r = 0 := by
  have hd_diff : Differentiable ℝ d := hd.differentiable (by simp)
  have hdd_cd : ContDiff ℝ ∞ (deriv d) := (contDiff_infty_iff_deriv.mp hd).2
  have hdd_diff : Differentiable ℝ (deriv d) := hdd_cd.differentiable (by simp)
  obtain ⟨sB, _, hsB⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
    hB.abs.continuousOn
  let K : ℝ := |B sB| + 1
  have hK_ge1 : 1 ≤ K := by dsimp [K]; linarith [abs_nonneg (B sB)]
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK_ge1
  let ρ : ℝ := 1 / K
  have hρ_pos : 0 < ρ := div_pos zero_lt_one hK_pos
  have hρ_le1 : ρ ≤ 1 := div_le_one_of_le₀ hK_ge1 hK_pos.le
  obtain ⟨sd, hsd_mem, hsd_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hρ_pos.le)
    hd.continuous.abs.continuousOn
  let Md : ℝ := |d sd|
  have hMd_nn : 0 ≤ Md := abs_nonneg _
  have hflux_der : ∀ s : ℝ, 0 < s →
      HasDerivAt (fun t : ℝ ↦ t ^ m * deriv d t) (s ^ m * B s * d s) s := fun s hs ↦ by
    have hp := (hasDerivAt_pow m s).mul (hdd_diff s).hasDerivAt
    refine hp.congr_deriv ?_
    have hode_s := hode s hs
    cases m with
    | zero =>
      simp only [Nat.cast_zero, zero_div, zero_mul, add_zero, zero_add, pow_zero, one_mul]
        at hode_s ⊢
      exact hode_s
    | succ k =>
      have hdiv : ((k + 1 : ℕ) : ℝ) / s * deriv d s * s = ((k + 1 : ℕ) : ℝ) * deriv d s := by
        rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hs.ne']
      have heq : deriv (deriv d) s = -(((k + 1 : ℕ) : ℝ) / s) * deriv d s + B s * d s := by
        linarith
      rw [Nat.add_sub_cancel, heq]
      have hpow : s ^ (k + 1) = s ^ k * s := by ring
      rw [hpow]
      linear_combination -s ^ k * hdiv
  have hflux_bd : ∀ r ∈ Icc 0 ρ,
      |r ^ m * deriv d r| ≤ K * Md * r ^ (m + 1) / ((m : ℝ) + 1) := by
    refine abs_le_of_hasDerivAt_abs_le_Icc (φ' := fun s ↦ K * Md * s ^ m) hρ_pos.le
      (by rw [hdd0, mul_zero]) (by simp)
      (((continuous_id.pow m).mul hdd_cd.continuous).continuousOn)
      (((continuous_const.mul (continuous_id.pow (m + 1))).div_const _).continuousOn)
      (fun s hs ↦ hflux_der s hs.1)
      (fun s _ ↦ by
        have hp := ((hasDerivAt_pow (m + 1) s).const_mul (K * Md)).div_const ((m : ℝ) + 1)
        refine hp.congr_deriv ?_
        rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
        have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
        field_simp)
      (fun s hs ↦ ?_)
    have hs_nn : 0 ≤ s := hs.1.le
    have hs_Icc1 : s ∈ Icc (0 : ℝ) 1 := ⟨hs_nn, hs.2.le.trans hρ_le1⟩
    have hBs : |B s| ≤ K := (hsB hs_Icc1).trans (by dsimp [K]; linarith)
    have hds : |d s| ≤ Md := hsd_max ⟨hs_nn, hs.2.le⟩
    have hsK_nn : 0 ≤ s ^ m * K := mul_nonneg (pow_nonneg hs_nn m) hK_pos.le
    rw [abs_mul, abs_mul, abs_of_pos (pow_pos hs.1 m)]
    calc s ^ m * |B s| * |d s| ≤ s ^ m * K * Md :=
          mul_le_mul (mul_le_mul_of_nonneg_left hBs (pow_nonneg hs_nn m)) hds
            (abs_nonneg _) hsK_nn
      _ = K * Md * s ^ m := by ring
  have hder_bd : ∀ r ∈ Icc 0 ρ, |deriv d r| ≤ K * Md * r / ((m : ℝ) + 1) := fun r hr ↦ by
    by_cases hr0 : r = 0
    · rw [hr0, hdd0, abs_zero, mul_zero, zero_div]
    · have hr_pos : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hr0)
      have hfb := hflux_bd r hr
      rw [abs_mul, abs_of_pos (pow_pos hr_pos m), pow_succ] at hfb
      have hrew : K * Md * (r ^ m * r) / ((m : ℝ) + 1) =
          r ^ m * (K * Md * r / ((m : ℝ) + 1)) := by ring
      rw [hrew] at hfb
      exact le_of_mul_le_mul_left hfb (pow_pos hr_pos m)
  have hd_bd : ∀ r ∈ Icc 0 ρ, |d r| ≤ K * Md * r ^ 2 / (2 * ((m : ℝ) + 1)) := by
    refine abs_le_of_hasDerivAt_abs_le_Icc hρ_pos.le hd0 (by simp)
      hd.continuous.continuousOn
      (((continuous_const.mul (continuous_id.pow 2)).div_const _).continuousOn)
      (fun s _ ↦ (hd_diff s).hasDerivAt)
      (fun s _ ↦ by
        have hp := ((hasDerivAt_pow 2 s).const_mul (K * Md)).div_const (2 * ((m : ℝ) + 1))
        refine hp.congr_deriv ?_
        have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
        field_simp
        ring)
      (fun s hs ↦ hder_bd s ⟨hs.1.le, hs.2.le⟩)
  have hMd_self := hd_bd sd hsd_mem
  have hcoef : K * sd ^ 2 / (2 * ((m : ℝ) + 1)) ≤ 1 / 2 := by
    have hsd_le : sd ≤ ρ := hsd_mem.2
    have hsd_nn : 0 ≤ sd := hsd_mem.1
    have hKsd : K * sd ^ 2 ≤ 1 := by
      calc K * sd ^ 2 ≤ K * ρ ^ 2 := by gcongr
        _ = (K * ρ) * ρ := by ring
        _ = 1 * ρ := by rw [show K * ρ = 1 from mul_one_div_cancel hK_pos.ne']
        _ ≤ 1 := by linarith
    have hden : (2 : ℝ) ≤ 2 * ((m : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) m]
    rw [div_le_div_iff₀ (by positivity) two_pos]
    linarith
  have hMd_half : Md ≤ (1 / 2) * Md := by
    calc Md ≤ K * Md * sd ^ 2 / (2 * ((m : ℝ) + 1)) := hMd_self
      _ = (K * sd ^ 2 / (2 * ((m : ℝ) + 1))) * Md := by ring
      _ ≤ (1 / 2) * Md := mul_le_mul_of_nonneg_right hcoef hMd_nn
  have hMd_zero : Md = 0 := by linarith
  refine ⟨ρ, hρ_pos, fun r hr ↦ ?_⟩
  have hr_le : |d r| ≤ Md := hsd_max hr
  rw [hMd_zero] at hr_le
  exact abs_nonpos_iff.mp hr_le

private lemma diff_radial_ode_gronwall {m : ℕ} {d B : ℝ → ℝ} {r₁ T : ℝ}
    (hr₁ : 0 < r₁) (hT : r₁ ≤ T) (hd : ContDiff ℝ ∞ d) (hB : Continuous B)
    (hdr₁ : d r₁ = 0) (hddr₁ : deriv d r₁ = 0)
    (hode : ∀ r : ℝ, 0 < r →
      deriv (deriv d) r + ((m : ℝ) / r) * deriv d r = B r * d r) :
    d T = 0 := by
  have hd_diff : Differentiable ℝ d := hd.differentiable (by simp)
  have hdd_cd : ContDiff ℝ ∞ (deriv d) := (contDiff_infty_iff_deriv.mp hd).2
  have hdd_diff : Differentiable ℝ (deriv d) := hdd_cd.differentiable (by simp)
  obtain ⟨sB, _, hsB⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT)
    hB.abs.continuousOn
  let MT : ℝ := |B sB|
  let L : ℝ := 1 + MT
  let E : ℝ → ℝ := fun s ↦ Real.exp (-L * s) * (d s ^ 2 + deriv d s ^ 2)
  have hE_cont : Continuous E :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      ((hd.continuous.pow 2).add (hdd_cd.continuous.pow 2))
  have hE_der : ∀ s : ℝ, HasDerivAt E
      (Real.exp (-L * s) *
        (2 * d s * deriv d s + 2 * deriv d s * deriv (deriv d) s -
          L * (d s ^ 2 + deriv d s ^ 2))) s := fun s ↦ by
    have hid : HasDerivAt (fun t : ℝ ↦ t) 1 s := hasDerivAt_id s
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-L * t)) (-L * Real.exp (-L * s)) s :=
      ((hid.const_mul (-L)).exp).congr_deriv (by ring)
    have hu : HasDerivAt (fun t : ℝ ↦ d t ^ 2 + deriv d t ^ 2)
        (2 * d s * deriv d s + 2 * deriv d s * deriv (deriv d) s) s := by
      have h1 := (hd_diff s).hasDerivAt.pow 2
      have h2 := (hdd_diff s).hasDerivAt.pow 2
      exact (h1.add h2).congr_deriv (by simp only [Nat.add_one_sub_one, pow_one]; ring)
    exact (hexp.mul hu).congr_deriv (by ring)
  have hneg_mono := le_of_hasDerivAt_nonneg_Icc hT hE_cont.neg.continuousOn
    (fun s _ ↦ (hE_der s).neg)
    (fun s hs ↦ by
      have hs_pos : 0 < s := lt_trans hr₁ hs.1
      have hode_s : deriv (deriv d) s = -((m : ℝ) / s) * deriv d s + B s * d s := by
        linarith [hode s hs_pos]
      have hBs : |B s| ≤ MT := hsB ⟨hs.1.le, hs.2.le⟩
      have hBs_bds := abs_le.mp hBs
      have hL1 : 0 ≤ L - (1 + B s) := by dsimp [L]; linarith [hBs_bds.2]
      have hL2 : 0 ≤ L + (1 + B s) := by dsimp [L]; linarith [hBs_bds.1, abs_nonneg (B sB)]
      have hquad : 2 * (1 + B s) * d s * deriv d s ≤ L * (d s ^ 2 + deriv d s ^ 2) := by
        nlinarith [mul_nonneg hL1 (sq_nonneg (d s + deriv d s)),
          mul_nonneg hL2 (sq_nonneg (d s - deriv d s))]
      have hdamp : 0 ≤ (2 * (m : ℝ) / s) * deriv d s ^ 2 := by positivity
      have hexp_pos : 0 < Real.exp (-L * s) := Real.exp_pos _
      rw [hode_s]
      have hinner : 2 * d s * deriv d s +
          2 * deriv d s * (-((m : ℝ) / s) * deriv d s + B s * d s) -
          L * (d s ^ 2 + deriv d s ^ 2) ≤ 0 := by
        linarith [show 2 * d s * deriv d s +
            2 * deriv d s * (-((m : ℝ) / s) * deriv d s + B s * d s) =
            2 * (1 + B s) * d s * deriv d s - (2 * (m : ℝ) / s) * deriv d s ^ 2 by ring]
      nlinarith)
  have hET := hneg_mono T (right_mem_Icc.mpr hT)
  have hEr₁ : E r₁ = 0 := by simp [E, hdr₁, hddr₁]
  have hET_le : E T ≤ 0 := by simp only [Pi.neg_apply, hEr₁, neg_zero] at hET; linarith
  have hexpT : 0 < Real.exp (-L * T) := Real.exp_pos _
  have hsq_le : d T ^ 2 + deriv d T ^ 2 ≤ 0 := by nlinarith [hET_le]
  have hdT_sq : d T ^ 2 = 0 := by nlinarith [sq_nonneg (d T), sq_nonneg (deriv d T)]
  exact sq_eq_zero_iff.mp hdT_sq

/-- **Uniqueness from equal origin values**: for $N \in \{2, 3\}$ and
$0 < \beta < \min\{\mu_1, \mu_2\}$, if $(y_1, y_2)$ is a positive radial weak solution of the
common-potential system whose canonical radial profiles agree at the origin, then the radial
profiles coincide everywhere on $[0, \infty)$ and $y_1 = y_2$ in $H^1(\mathbb{R}^N)$. -/
theorem lemma5_1 {N : ℕ} (hN : N = 2 ∨ N = 3) {μ₁ μ₂ β : ℝ} (hβ : 0 < β) (hmin : β < min μ₁ μ₂)
    {y₁ y₂ : H¹(⊤Ω[N])}
    (hsol : IsWeakCommonPotSol (normDelta μ₁ μ₂ β) (normEps μ₁ μ₂ β)
      (normTheta₁ μ₁ μ₂ β) (normTheta₂ μ₁ μ₂ β) y₁ y₂)
    (hy₁_rad : IsRadialW1p y₁) (hy₂_rad : IsRadialW1p y₂)
    (hy₁_pos : IsPosW1p y₁) (hy₂_pos : IsPosW1p y₂)
    (h0 : radialProfile (by omega) y₁ 0 = radialProfile (by omega) y₂ 0) :
    (∀ r : ℝ, 0 ≤ r → radialProfile (by omega) y₁ r = radialProfile (by omega) y₂ r) ∧
      y₁ = y₂ := by
  obtain ⟨hf₁, hf₂, _, _, _, hdf₁0, hdf₂0, _, _, hode₁, hode₂, _⟩ :=
    lemma3_2 hN hβ hmin hsol hy₁_rad hy₂_rad hy₁_pos hy₂_pos
  let f₁ := radialProfile (by omega) y₁
  let f₂ := radialProfile (by omega) y₂
  let m := N - 1
  let δ := normDelta μ₁ μ₂ β
  let ε := normEps μ₁ μ₂ β
  let θ₁ := normTheta₁ μ₁ μ₂ β
  let θ₂ := normTheta₂ μ₁ μ₂ β
  let V : ℝ → ℝ := fun s ↦ 1 - ε * pohPotP θ₁ θ₂ f₁ f₂ s
  let d : ℝ → ℝ := fun r ↦ f₁ r - f₂ r
  let B : ℝ → ℝ := fun r ↦ V r - δ * (f₁ r ^ 2 + f₁ r * f₂ r + f₂ r ^ 2)
  have hd_cd : ContDiff ℝ ∞ d := hf₁.sub hf₂
  have hB_cont : Continuous B := by
    have hP_cont : Continuous (pohPotP θ₁ θ₂ f₁ f₂) := by
      rw [pohPotP_def]
      exact (continuous_const.mul (hf₁.continuous.pow 2)).add
        (continuous_const.mul (hf₂.continuous.pow 2))
    exact (continuous_const.sub (continuous_const.mul hP_cont)).sub
      (continuous_const.mul (((hf₁.continuous.pow 2).add
        (hf₁.continuous.mul hf₂.continuous)).add (hf₂.continuous.pow 2)))
  have hf₁_d : Differentiable ℝ f₁ := hf₁.differentiable (by simp)
  have hf₂_d : Differentiable ℝ f₂ := hf₂.differentiable (by simp)
  have hdf₁_d : Differentiable ℝ (deriv f₁) :=
    (contDiff_infty_iff_deriv.mp hf₁).2.differentiable (by simp)
  have hdf₂_d : Differentiable ℝ (deriv f₂) :=
    (contDiff_infty_iff_deriv.mp hf₂).2.differentiable (by simp)
  have hd_deriv : deriv d = fun r ↦ deriv f₁ r - deriv f₂ r :=
    funext fun r ↦ ((hf₁_d r).hasDerivAt.sub (hf₂_d r).hasDerivAt).deriv
  have hd_dderiv : ∀ r : ℝ, deriv (deriv d) r = deriv (deriv f₁) r - deriv (deriv f₂) r :=
    fun r ↦ by rw [hd_deriv]; exact ((hdf₁_d r).hasDerivAt.sub (hdf₂_d r).hasDerivAt).deriv
  have hd0 : d 0 = 0 := sub_eq_zero.mpr h0
  have hdd0 : deriv d 0 = 0 := by rw [hd_deriv]; dsimp only; rw [hdf₁0, hdf₂0, sub_self]
  have hd_ode : ∀ r : ℝ, 0 < r →
      deriv (deriv d) r + ((m : ℝ) / r) * deriv d r = B r * d r := fun r hr ↦ by
    have h1 := hode₁ r hr
    have h2 := hode₂ r hr
    rw [hd_dderiv r, hd_deriv]
    dsimp only [B, d, V]
    linarith [show (1 - ε * pohPotP θ₁ θ₂ f₁ f₂ r) * f₁ r - δ * f₁ r ^ 3 -
        ((1 - ε * pohPotP θ₁ θ₂ f₁ f₂ r) * f₂ r - δ * f₂ r ^ 3) =
        (1 - ε * pohPotP θ₁ θ₂ f₁ f₂ r - δ * (f₁ r ^ 2 + f₁ r * f₂ r + f₂ r ^ 2)) *
          (f₁ r - f₂ r) by ring]
  obtain ⟨ρ, hρ_pos, hd_ρ⟩ := diff_radial_ode_vanish_near_zero hd_cd hB_cont hd0 hdd0 hd_ode
  let r₁ : ℝ := ρ / 2
  have hr₁_pos : 0 < r₁ := half_pos hρ_pos
  have hdr₁ : d r₁ = 0 := hd_ρ r₁ ⟨hr₁_pos.le, by dsimp [r₁]; linarith⟩
  have hddr₁ : deriv d r₁ = 0 := by
    have hev : d =ᶠ[𝓝 r₁] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Ioo_mem_nhds hr₁_pos (show r₁ < ρ by dsimp [r₁]; linarith)] with s hs
      exact hd_ρ s ⟨hs.1.le, hs.2.le⟩
    rw [hev.deriv_eq, deriv_const]
  have hd_all : ∀ r : ℝ, 0 ≤ r → f₁ r = f₂ r := fun r hr ↦ by
    refine sub_eq_zero.mp ?_
    by_cases hle : r ≤ r₁
    · exact hd_ρ r ⟨hr, hle.trans (by dsimp [r₁]; linarith)⟩
    · push Not at hle
      exact diff_radial_ode_gronwall (d := d) (B := B) hr₁_pos hle.le hd_cd hB_cont
        hdr₁ hddr₁ hd_ode
  obtain ⟨hg₁, hg₂, hug₁, hug₂, _⟩ :=
    exists_classical_pos_smooth_of_isWeakCommonPotSol hN hβ hmin hsol
      hy₁_pos.ne_zero hy₂_pos.ne_zero hy₁_pos.ae_nonneg hy₂_pos.ae_nonneg
  exact ⟨hd_all, eq_of_radialProfile_eqOn (by omega) hy₁_rad hy₂_rad hug₁ hug₂
    hg₁.continuous hg₂.continuous hd_all⟩

end EqualOriginUniqueness

/-! ### Origin expansion and radial flux identity of the component ratio -/

section RatioNearOrigin

private lemma ratioEta_mul_identities {f₁ f₂ : ℝ → ℝ}
    (hf₁ : ContDiff ℝ ∞ f₁) (hf₂ : ContDiff ℝ ∞ f₂) (hf₁_pos : ∀ r : ℝ, 0 < f₁ r) :
    ContDiff ℝ ∞ (ratioEta f₁ f₂) ∧
      (∀ r : ℝ, f₂ r = ratioEta f₁ f₂ r * f₁ r) ∧
      (∀ r : ℝ, deriv f₂ r = deriv (ratioEta f₁ f₂) r * f₁ r + ratioEta f₁ f₂ r * deriv f₁ r) ∧
      (∀ r : ℝ, deriv (deriv f₂) r =
        deriv (deriv (ratioEta f₁ f₂)) r * f₁ r +
          2 * deriv (ratioEta f₁ f₂) r * deriv f₁ r +
          ratioEta f₁ f₂ r * deriv (deriv f₁) r) := by
  let η := ratioEta f₁ f₂
  have hη_cd : ContDiff ℝ ∞ η := by
    dsimp only [η]
    rw [ratioEta_def]
    exact hf₂.div hf₁ fun r ↦ (hf₁_pos r).ne'
  have hmul : ∀ r : ℝ, f₂ r = η r * f₁ r := fun r ↦
    (div_mul_cancel₀ (f₂ r) (hf₁_pos r).ne').symm
  have hη_d : Differentiable ℝ η := hη_cd.differentiable (by simp)
  have hdη_d : Differentiable ℝ (deriv η) :=
    (contDiff_infty_iff_deriv.mp hη_cd).2.differentiable (by simp)
  have hf₁_d : Differentiable ℝ f₁ := hf₁.differentiable (by simp)
  have hdf₁_d : Differentiable ℝ (deriv f₁) :=
    (contDiff_infty_iff_deriv.mp hf₁).2.differentiable (by simp)
  have hder1 : ∀ r : ℝ, deriv f₂ r = deriv η r * f₁ r + η r * deriv f₁ r := fun r ↦ by
    conv_lhs => rw [funext hmul]
    exact ((hη_d r).hasDerivAt.mul (hf₁_d r).hasDerivAt).deriv
  have hder2 : ∀ r : ℝ, deriv (deriv f₂) r =
      deriv (deriv η) r * f₁ r + 2 * deriv η r * deriv f₁ r + η r * deriv (deriv f₁) r :=
    fun r ↦ by
      conv_lhs => rw [funext hder1]
      have h1 := (hdη_d r).hasDerivAt.mul (hf₁_d r).hasDerivAt
      have h2 := (hη_d r).hasDerivAt.mul (hdf₁_d r).hasDerivAt
      exact (h1.add h2).congr_deriv (by ring) |>.deriv
  exact ⟨hη_cd, hmul, hder1, hder2⟩

/-- **Origin concavity and radial flux identity for the component ratio**: for $N \in \{2, 3\}$,
$0 < \beta < \min\{\mu_1, \mu_2\}$, and any positive radial weak solution $(y_1, y_2)$ of the
common-potential system with $y_1(0) < y_2(0)$, the ratio $\eta = y_2 / y_1$ is smooth, globally
positive with $\eta(0) > 1$, satisfies $\eta'(0) = 0$ and
$\eta''(0) = -(\delta / N) \eta(0) (y_2(0)^2 - y_1(0)^2) < 0$ (hence $\eta'(r) < 0$ for small
$r > 0$), and obeys $(r^m y_1^2 \eta')' = -\delta r^m y_1^4 \eta (\eta^2 - 1)$ on $(0, \infty)$
with vanishing flux at $0^+$. -/
theorem lemma5_2 {N : ℕ} (hN : N = 2 ∨ N = 3) {μ₁ μ₂ β : ℝ} (hβ : 0 < β) (hmin : β < min μ₁ μ₂)
    {y₁ y₂ : H¹(⊤Ω[N])}
    (hsol : IsWeakCommonPotSol (normDelta μ₁ μ₂ β) (normEps μ₁ μ₂ β)
      (normTheta₁ μ₁ μ₂ β) (normTheta₂ μ₁ μ₂ β) y₁ y₂)
    (hy₁_rad : IsRadialW1p y₁) (hy₂_rad : IsRadialW1p y₂)
    (hy₁_pos : IsPosW1p y₁) (hy₂_pos : IsPosW1p y₂)
    (hlt : radialProfile (by omega) y₁ 0 < radialProfile (by omega) y₂ 0) :
    let hN0 : 0 < N := by omega
    let f₁ := radialProfile hN0 y₁
    let f₂ := radialProfile hN0 y₂
    let η := ratioEta f₁ f₂
    let m := N - 1
    let δ := normDelta μ₁ μ₂ β
    let Y₁ := f₁ 0
    let Y₂ := f₂ 0
    ContDiff ℝ ∞ η ∧
      ((∀ r : ℝ, 0 < η r) ∧ η 0 = Y₂ / Y₁ ∧ 1 < η 0) ∧
      deriv η 0 = 0 ∧
      (deriv (deriv η) 0 = -(δ / (N : ℝ)) * η 0 * (Y₂ ^ 2 - Y₁ ^ 2) ∧ deriv (deriv η) 0 < 0) ∧
      (∀ᶠ r in 𝓝[>] (0 : ℝ), deriv η r < 0) ∧
      (∀ r : ℝ, 0 < r →
        HasDerivAt (fun s : ℝ ↦ (s : ℝ) ^ m * f₁ s ^ 2 * deriv η s)
          (-δ * (r : ℝ) ^ m * f₁ r ^ 4 * η r * (η r ^ 2 - 1)) r) ∧
      Tendsto (fun r : ℝ ↦ (r : ℝ) ^ m * f₁ r ^ 2 * deriv η r) (𝓝[>] 0) (𝓝 0) := by
  dsimp only
  obtain ⟨hf₁, hf₂, _, _, hf_pos, hdf₁0, hdf₂0, hddf₁0, hddf₂0, hode₁, hode₂, _⟩ :=
    lemma3_2 hN hβ hmin hsol hy₁_rad hy₂_rad hy₁_pos hy₂_pos
  obtain ⟨_, hδ_pos, _⟩ := lemma3_1_params hβ hmin
  have hN0 : 0 < N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN0
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  let f₁ := radialProfile hN0 y₁
  let f₂ := radialProfile hN0 y₂
  let η := ratioEta f₁ f₂
  let m := N - 1
  let δ := normDelta μ₁ μ₂ β
  let Y₁ := f₁ 0
  let Y₂ := f₂ 0
  obtain ⟨hη_cd, hmul, hder1, hder2⟩ :=
    ratioEta_mul_identities hf₁ hf₂ (fun r ↦ (hf_pos r).1)
  have hY₁_pos : 0 < Y₁ := (hf_pos 0).1
  have hη_pos : ∀ r : ℝ, 0 < η r := fun r ↦ div_pos (hf_pos r).2 (hf_pos r).1
  have hη0_gt1 : 1 < η 0 := (one_lt_div hY₁_pos).mpr hlt
  have hdη0 : deriv η 0 = 0 := by
    have h0 := hder1 0
    rw [hdf₁0, hdf₂0, mul_zero, add_zero] at h0
    exact (mul_eq_zero.mp h0.symm).resolve_right hY₁_pos.ne'
  have hddη0_eq : deriv (deriv η) 0 = -(δ / (N : ℝ)) * η 0 * (Y₂ ^ 2 - Y₁ ^ 2) := by
    have h0 := hder2 0
    have hY₂_eq : Y₂ = η 0 * Y₁ := hmul 0
    rw [hddf₁0, hddf₂0, hdη0, hdf₁0] at h0
    have hmulY : deriv (deriv η) 0 * Y₁ = (-(δ / (N : ℝ)) * η 0 * (Y₂ ^ 2 - Y₁ ^ 2)) * Y₁ := by
      calc deriv (deriv η) 0 * Y₁
          = ((1 - normEps μ₁ μ₂ β * (normTheta₁ μ₁ μ₂ β * Y₁ ^ 2 + normTheta₂ μ₁ μ₂ β * Y₂ ^ 2)) *
              Y₂ - δ * Y₂ ^ 3) / (N : ℝ) -
            η 0 * (((1 - normEps μ₁ μ₂ β *
              (normTheta₁ μ₁ μ₂ β * Y₁ ^ 2 + normTheta₂ μ₁ μ₂ β * Y₂ ^ 2)) * Y₁ - δ * Y₁ ^ 3) /
              (N : ℝ)) := by linarith
        _ = (-(δ / (N : ℝ)) * η 0 * (Y₂ ^ 2 - Y₁ ^ 2)) * Y₁ := by
            conv_lhs => rw [hY₂_eq]
            conv_rhs => rw [hY₂_eq]
            field_simp
            ring
    exact mul_right_cancel₀ hY₁_pos.ne' hmulY
  have hddη0_neg : deriv (deriv η) 0 < 0 := by
    rw [hddη0_eq]
    have hsq_pos : 0 < Y₂ ^ 2 - Y₁ ^ 2 := by nlinarith [hY₁_pos, hlt]
    have hpos_prod : 0 < (δ / (N : ℝ)) * η 0 * (Y₂ ^ 2 - Y₁ ^ 2) :=
      mul_pos (mul_pos (div_pos hδ_pos hN_pos) (hη_pos 0)) hsq_pos
    linarith
  have hdη_cd : ContDiff ℝ ∞ (deriv η) := (contDiff_infty_iff_deriv.mp hη_cd).2
  have hddη_cont : Continuous (deriv (deriv η)) :=
    (contDiff_infty_iff_deriv.mp hdη_cd).2.continuous
  have hev_neg : ∀ᶠ r in 𝓝[>] (0 : ℝ), deriv η r < 0 := by
    obtain ⟨ρ, hρ_pos, hρ_neg⟩ := Metric.continuous_iff.mp hddη_cont 0 (-deriv (deriv η) 0)
      (by linarith)
    have hanti : StrictAntiOn (deriv η) (Icc 0 (ρ / 2)) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc 0 (ρ / 2)) hdη_cd.continuous.continuousOn
        fun s hs ↦ ?_
      rw [interior_Icc] at hs
      have hdist : dist s 0 < ρ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]; linarith [hs.2]
      have hd_lt := abs_lt.mp (hρ_neg s hdist)
      linarith [hd_lt.2]
    filter_upwards [inter_mem self_mem_nhdsWithin
      (nhdsWithin_le_nhds (Iio_mem_nhds (half_pos hρ_pos)))] with r hr
    have hlt_r := hanti (left_mem_Icc.mpr (half_pos hρ_pos).le) ⟨hr.1.le, hr.2.le⟩ hr.1
    rwa [hdη0] at hlt_r
  have hflux : ∀ r : ℝ, 0 < r →
      HasDerivAt (fun s : ℝ ↦ s ^ m * f₁ s ^ 2 * deriv η s)
        (-δ * r ^ m * f₁ r ^ 4 * η r * (η r ^ 2 - 1)) r := fun r hr ↦ by
    have hf₁_d : HasDerivAt f₁ (deriv f₁ r) r := (hf₁.differentiable (by simp) r).hasDerivAt
    have hdη_d : HasDerivAt (deriv η) (deriv (deriv η) r) r :=
      (hdη_cd.differentiable (by simp) r).hasDerivAt
    have hprod := ((hasDerivAt_pow m r).mul (hf₁_d.pow 2)).mul hdη_d
    refine hprod.congr_deriv ?_
    have h1 : deriv (deriv f₁) r + ((m : ℝ) / r) * deriv f₁ r -
        (1 - normEps μ₁ μ₂ β * pohPotP (normTheta₁ μ₁ μ₂ β) (normTheta₂ μ₁ μ₂ β) f₁ f₂ r) *
          f₁ r + δ * f₁ r ^ 3 = 0 := hode₁ r hr
    have h2 : deriv (deriv f₂) r + ((m : ℝ) / r) * deriv f₂ r -
        (1 - normEps μ₁ μ₂ β * pohPotP (normTheta₁ μ₁ μ₂ β) (normTheta₂ μ₁ μ₂ β) f₁ f₂ r) *
          f₂ r + δ * f₂ r ^ 3 = 0 := hode₂ r hr
    have hmul_r : f₂ r = η r * f₁ r := hmul r
    have hder1_r : deriv f₂ r = deriv η r * f₁ r + η r * deriv f₁ r := hder1 r
    have hder2_r : deriv (deriv f₂) r =
        deriv (deriv η) r * f₁ r + 2 * deriv η r * deriv f₁ r + η r * deriv (deriv f₁) r :=
      hder2 r
    rw [hmul_r, hder1_r, hder2_r] at h2
    have hsub : deriv (deriv η) r * f₁ r + 2 * deriv η r * deriv f₁ r +
        ((m : ℝ) / r) * f₁ r * deriv η r = -δ * f₁ r ^ 3 * η r * (η r ^ 2 - 1) := by
      linear_combination h2 - η r * h1
    have hr_ne : r ≠ 0 := hr.ne'
    rcases hN with rfl | rfl
    · have hm1 : m = 1 := rfl
      rw [hm1] at hsub ⊢
      simp only [Pi.mul_apply, Pi.pow_apply, Nat.cast_one, Nat.cast_ofNat, Nat.sub_self,
        Nat.add_one_sub_one, pow_zero, pow_one, one_mul] at hsub ⊢
      have hr1 : r * (1 / r) = 1 := mul_one_div_cancel hr_ne
      linear_combination r * f₁ r * hsub - f₁ r ^ 2 * deriv η r * hr1
    · have hm2 : m = 2 := rfl
      rw [hm2] at hsub ⊢
      simp only [Pi.mul_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
        at hsub ⊢
      have hr2 : r ^ 2 * (2 / r) = 2 * r := by field_simp
      linear_combination r ^ 2 * f₁ r * hsub - f₁ r ^ 2 * deriv η r * hr2
  have hflux_lim : Tendsto (fun r : ℝ ↦ r ^ m * f₁ r ^ 2 * deriv η r) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous (fun r : ℝ ↦ r ^ m * f₁ r ^ 2 * deriv η r) :=
      ((continuous_id.pow m).mul (hf₁.continuous.pow 2)).mul hdη_cd.continuous
    have ht : Tendsto (fun r : ℝ ↦ r ^ m * f₁ r ^ 2 * deriv η r) (𝓝[>] 0)
        (𝓝 ((0 : ℝ) ^ m * f₁ 0 ^ 2 * deriv η 0)) := hcont.continuousWithinAt
    rwa [hdη0, mul_zero] at ht
  exact ⟨hη_cd, ⟨hη_pos, rfl, hη0_gt1⟩, hdη0, ⟨hddη0_eq, hddη0_neg⟩, hev_neg, hflux, hflux_lim⟩

end RatioNearOrigin

/-! ### Auxiliary Pohozaev quotient $Z$ and its radial evolution -/

section AuxiliaryQuotientZ

private lemma tendsto_pohWeightA_nhdsGT_zero {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (pohWeightA m) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  rw [pohWeightA_def]
  have hp : 0 < (4 * (m : ℝ)) / 3 := by
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
    positivity
  have h0 : (0 : ℝ) ^ ((4 * (m : ℝ)) / 3) = 0 := Real.zero_rpow hp.ne'
  simpa only [h0] using
    (Real.continuousAt_rpow_const 0 _ (Or.inr hp.le)).tendsto.mono_left nhdsWithin_le_nhds

/-- **Derivative identities, algebraic structure, and asymptotics of $X$ and $Z$**: for
$N \in \{2, 3\}$, $0 < \beta < \min\{\mu_1, \mu_2\}$, and any positive radial weak solution
$(y_1, y_2)$ of the common-potential system with $y_1(0) < y_2(0)$, the denominator
$\mathscr{D} = \theta_1 + \theta_2 \eta^2$ is globally positive, $X$ and $Z = X / \mathscr{D}$
satisfy $X' = 2 \eta \eta' J_1$ and $Z' = (2 \eta \eta' / \mathscr{D}^2) \mathscr{J}$ on
$(0, \infty)$ together with the quartic-gradient expansion of $X$ and vanishing limits at $0^+$,
and $Z(r) \to 0$ as $r \to \infty$ whenever $\eta$ is nonincreasing on $(0, \infty)$. -/
theorem lemma5_3 {N : ℕ} (hN : N = 2 ∨ N = 3) {μ₁ μ₂ β : ℝ} (hβ : 0 < β) (hmin : β < min μ₁ μ₂)
    {y₁ y₂ : H¹(⊤Ω[N])}
    (hsol : IsWeakCommonPotSol (normDelta μ₁ μ₂ β) (normEps μ₁ μ₂ β)
      (normTheta₁ μ₁ μ₂ β) (normTheta₂ μ₁ μ₂ β) y₁ y₂)
    (hy₁_rad : IsRadialW1p y₁) (hy₂_rad : IsRadialW1p y₂)
    (hy₁_pos : IsPosW1p y₁) (hy₂_pos : IsPosW1p y₂)
    (hlt : radialProfile (by omega) y₁ 0 < radialProfile (by omega) y₂ 0) :
    let hN0 : 0 < N := by omega
    let m := N - 1
    let δ := normDelta μ₁ μ₂ β
    let ε := normEps μ₁ μ₂ β
    let θ₁ := normTheta₁ μ₁ μ₂ β
    let θ₂ := normTheta₂ μ₁ μ₂ β
    let f₁ := radialProfile hN0 y₁
    let f₂ := radialProfile hN0 y₂
    let V := fun s ↦ 1 - ε * pohPotP θ₁ θ₂ f₁ f₂ s
    let η := ratioEta f₁ f₂
    let X := ratioX m δ V f₁ f₂
    let D := ratioD θ₁ θ₂ f₁ f₂
    let Z := ratioZ m δ θ₁ θ₂ V f₁ f₂
    (∀ r : ℝ, 0 < D r) ∧
      (∀ r : ℝ, 0 < r → HasDerivAt X (2 * η r * deriv η r * pohCompJ m δ V f₁ r) r) ∧
      (∀ r : ℝ, 0 < r →
        HasDerivAt Z (2 * η r * deriv η r / D r ^ 2 * pohSumJ m δ θ₁ θ₂ V f₁ f₂ r) r) ∧
      (∀ r : ℝ, 0 < r →
        X r = -pohWeightA m r * η r * deriv η r * f₁ r * deriv f₁ r -
          (pohWeightA m r / 2) * deriv η r ^ 2 * f₁ r ^ 2 -
          pohWeightB m r * η r * deriv η r * f₁ r ^ 2 +
          (pohWeightA m r * δ / 4) * η r ^ 2 * f₁ r ^ 4 * (1 - η r ^ 2)) ∧
      (Tendsto X (𝓝[>] 0) (𝓝 0) ∧ Tendsto Z (𝓝[>] 0) (𝓝 0)) ∧
      (AntitoneOn η (Set.Ioi 0) → Tendsto Z atTop (𝓝 0)) := by
  dsimp only
  obtain ⟨hf₁, hf₂, _, _, hf_pos, _, _, _, _, hode₁, hode₂, _⟩ :=
    lemma3_2 hN hβ hmin hsol hy₁_rad hy₂_rad hy₁_pos hy₂_pos
  obtain ⟨_, _, _, _, _, hθ₁_pos, hθ₂_pos, _⟩ := lemma3_1_params hβ hmin
  obtain ⟨hη_cd, ⟨hη_pos, _, _⟩, hdη0, _⟩ :=
    lemma5_2 hN hβ hmin hsol hy₁_rad hy₂_rad hy₁_pos hy₂_pos hlt
  obtain ⟨_, hmul, hder1, _⟩ := ratioEta_mul_identities hf₁ hf₂ (fun r ↦ (hf_pos r).1)
  obtain ⟨_, _, _, _, hJ₁_inf, hJ₂_inf, _, _⟩ :=
    lemma4_3 hN hβ hmin hsol hy₁_rad hy₂_rad hy₁_pos hy₂_pos
  let m := N - 1
  let δ := normDelta μ₁ μ₂ β
  let ε := normEps μ₁ μ₂ β
  let θ₁ := normTheta₁ μ₁ μ₂ β
  let θ₂ := normTheta₂ μ₁ μ₂ β
  let f₁ := radialProfile (by omega) y₁
  let f₂ := radialProfile (by omega) y₂
  let V : ℝ → ℝ := fun s ↦ 1 - ε * pohPotP θ₁ θ₂ f₁ f₂ s
  let η := ratioEta f₁ f₂
  let X := ratioX m δ V f₁ f₂
  let D := ratioD θ₁ θ₂ f₁ f₂
  let Z := ratioZ m δ θ₁ θ₂ V f₁ f₂
  have hD_pos : ∀ r : ℝ, 0 < D r := fun r ↦ by
    dsimp only [D]
    rw [ratioD_apply]
    positivity
  have hV_cd : ContDiffOn ℝ 1 V (Set.Ioi 0) := by
    have hy1_1 : ContDiffOn ℝ 1 f₁ (Set.Ioi 0) := (hf₁.of_le (by norm_num)).contDiffOn
    have hy2_1 : ContDiffOn ℝ 1 f₂ (Set.Ioi 0) := (hf₂.of_le (by norm_num)).contDiffOn
    have hP1 : ContDiffOn ℝ 1 (pohPotP θ₁ θ₂ f₁ f₂) (Set.Ioi 0) := by
      rw [pohPotP_def]
      exact (contDiffOn_const.mul (hy1_1.pow 2)).add (contDiffOn_const.mul (hy2_1.pow 2))
    exact contDiffOn_const.sub (contDiffOn_const.mul hP1)
  have hJ₁_der := (lemma4_1 N δ V f₁ hV_cd ((hf₁.of_le (by norm_num)).contDiffOn) hode₁).2
  have hJ₂_der := (lemma4_1 N δ V f₂ hV_cd ((hf₂.of_le (by norm_num)).contDiffOn) hode₂).2
  have hη_d : Differentiable ℝ η := hη_cd.differentiable (by simp)
  have hX_der : ∀ r : ℝ, 0 < r → HasDerivAt X (2 * η r * deriv η r * pohCompJ m δ V f₁ r) r :=
    fun r hr ↦ by
      dsimp only [X]
      rw [ratioX_def]
      have hη2 : HasDerivAt (fun s : ℝ ↦ η s ^ 2) (2 * η r * deriv η r) r :=
        ((hη_d r).hasDerivAt.pow 2).congr_deriv (by simp only [Nat.add_one_sub_one, pow_one]; ring)
      have hmul_r : f₂ r = η r * f₁ r := hmul r
      refine ((hη2.mul (hJ₁_der r hr)).sub (hJ₂_der r hr)).congr_deriv ?_
      rw [hmul_r]
      ring
  have hZ_der : ∀ r : ℝ, 0 < r →
      HasDerivAt Z (2 * η r * deriv η r / D r ^ 2 * pohSumJ m δ θ₁ θ₂ V f₁ f₂ r) r :=
    fun r hr ↦ by
      dsimp only [Z]
      rw [ratioZ_def]
      have hD_der : HasDerivAt D (2 * θ₂ * η r * deriv η r) r := by
        dsimp only [D]
        rw [ratioD_def]
        have hη2 := ((hη_d r).hasDerivAt.pow 2).const_mul θ₂
        exact ((hasDerivAt_const r θ₁).add hη2).congr_deriv
          (by simp only [Nat.add_one_sub_one, pow_one]; ring)
      refine ((hX_der r hr).div hD_der (hD_pos r).ne').congr_deriv ?_
      have hD_ne : (θ₁ + θ₂ * η r ^ 2) ^ 2 ≠ 0 := by
        have hpos : 0 < θ₁ + θ₂ * η r ^ 2 := hD_pos r
        exact pow_ne_zero 2 hpos.ne'
      dsimp only [D, X]
      rw [ratioD_apply, ratioX_apply, pohSumJ_apply]
      field_simp
      ring
  have hX_eq : ∀ r : ℝ, 0 < r →
      X r = -pohWeightA m r * η r * deriv η r * f₁ r * deriv f₁ r -
        (pohWeightA m r / 2) * deriv η r ^ 2 * f₁ r ^ 2 -
        pohWeightB m r * η r * deriv η r * f₁ r ^ 2 +
        (pohWeightA m r * δ / 4) * η r ^ 2 * f₁ r ^ 4 * (1 - η r ^ 2) := fun r _ ↦ by
    have hmul_r : f₂ r = η r * f₁ r := hmul r
    have hder1_r : deriv f₂ r = deriv η r * f₁ r + η r * deriv f₁ r := hder1 r
    dsimp only [X]
    rw [ratioX_apply, pohCompJ_apply, pohCompJ_apply, hmul_r, hder1_r]
    ring
  have hX_zero : Tendsto X (𝓝[>] 0) (𝓝 0) := by
    have hm1 : 1 ≤ m := by omega
    have hA_zero : Tendsto (pohWeightA m) (𝓝[>] 0) (𝓝 0) := tendsto_pohWeightA_nhdsGT_zero hm1
    have hdη_cd : ContDiff ℝ ∞ (deriv η) := (contDiff_infty_iff_deriv.mp hη_cd).2
    have hdf₁_cd : ContDiff ℝ ∞ (deriv f₁) := (contDiff_infty_iff_deriv.mp hf₁).2
    have hdη0' : deriv η 0 = 0 := hdη0
    have hslope : Tendsto (fun r : ℝ ↦ deriv η r / r) (𝓝[>] 0) (𝓝 (deriv (deriv η) 0)) := by
      have hd := (hdη_cd.differentiable (by simp) 0).hasDerivAt.tendsto_slope_zero
      have hsub : (fun r : ℝ ↦ r⁻¹ • (deriv η (0 + r) - deriv η 0)) =
          fun r : ℝ ↦ deriv η r / r := funext fun r ↦ by
        rw [zero_add, hdη0', sub_zero, smul_eq_mul, div_eq_inv_mul]
      rw [hsub] at hd
      exact hd.mono_left (nhdsWithin_mono 0 fun r hr ↦ (Set.mem_Ioi.mp hr).ne')
    let F : ℝ → ℝ := fun r ↦
      -(η r * deriv η r * f₁ r * deriv f₁ r) - (1 / 2) * deriv η r ^ 2 * f₁ r ^ 2 -
        (((m : ℝ) / 3 * η r) * (deriv η r / r) * f₁ r ^ 2) +
        (δ / 4) * η r ^ 2 * f₁ r ^ 4 * (1 - η r ^ 2)
    let LF : ℝ :=
      -(η 0 * deriv η 0 * f₁ 0 * deriv f₁ 0) - (1 / 2) * deriv η 0 ^ 2 * f₁ 0 ^ 2 -
        (((m : ℝ) / 3 * η 0) * deriv (deriv η) 0 * f₁ 0 ^ 2) +
        (δ / 4) * η 0 ^ 2 * f₁ 0 ^ 4 * (1 - η 0 ^ 2)
    have hF_lim : Tendsto F (𝓝[>] 0) (𝓝 LF) := by
      have hc : ∀ {g : ℝ → ℝ}, Continuous g → Tendsto g (𝓝[>] 0) (𝓝 (g 0)) :=
        fun hg ↦ hg.continuousWithinAt
      refine Tendsto.add (Tendsto.sub (Tendsto.sub ?_ ?_) ?_) ?_
      · exact hc (((hη_cd.continuous.mul hdη_cd.continuous).mul hf₁.continuous).mul
          hdf₁_cd.continuous).neg
      · exact hc ((continuous_const.mul (hdη_cd.continuous.pow 2)).mul (hf₁.continuous.pow 2))
      · exact ((hc (continuous_const.mul hη_cd.continuous)).mul hslope).mul
          (hc (hf₁.continuous.pow 2))
      · exact hc (((continuous_const.mul (hη_cd.continuous.pow 2)).mul (hf₁.continuous.pow 4)).mul
          (continuous_const.sub (hη_cd.continuous.pow 2)))
    have hAF : Tendsto (fun r : ℝ ↦ pohWeightA m r * F r) (𝓝[>] 0) (𝓝 0) := by
      simpa only [zero_mul] using hA_zero.mul hF_lim
    refine hAF.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr_pos : 0 < r := hr
    have hr_ne : r ≠ 0 := hr_pos.ne'
    rw [hX_eq r hr_pos, pohWeightB_apply]
    dsimp only [F]
    field_simp
  have hD_cont : Continuous D := by
    dsimp only [D]
    rw [ratioD_def]
    exact continuous_const.add (continuous_const.mul (hη_cd.continuous.pow 2))
  have hZ_zero : Tendsto Z (𝓝[>] 0) (𝓝 0) := by
    have hD_lim : Tendsto D (𝓝[>] 0) (𝓝 (D 0)) := hD_cont.continuousWithinAt
    have ht := hX_zero.div hD_lim (hD_pos 0).ne'
    rw [zero_div] at ht
    exact ht
  have hZ_inf : AntitoneOn η (Set.Ioi 0) → Tendsto Z atTop (𝓝 0) := fun hanti ↦ by
    have hJ₁_inf' : Tendsto (pohCompJ m δ V f₁) atTop (𝓝 0) := hJ₁_inf
    have hJ₂_inf' : Tendsto (pohCompJ m δ V f₂) atTop (𝓝 0) := hJ₂_inf
    have hmaj : Tendsto (fun r : ℝ ↦
        (η 1 ^ 2 * |pohCompJ m δ V f₁ r| + |pohCompJ m δ V f₂ r|) / θ₁) atTop (𝓝 0) := by
      have ht := ((hJ₁_inf'.abs.const_mul (η 1 ^ 2)).add hJ₂_inf'.abs).div_const θ₁
      rwa [abs_zero, mul_zero, add_zero, zero_div] at ht
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hmaj)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
    have hη_le : η r ≤ η 1 := hanti zero_lt_one hr_pos hr
    have hη_nn : 0 ≤ η r := (hη_pos r).le
    have hη_sq_le : η r ^ 2 ≤ η 1 ^ 2 := by nlinarith [hη_pos 1]
    have hD_ge : θ₁ ≤ D r := by
      dsimp only [D]
      rw [ratioD_apply]
      nlinarith [sq_nonneg (η r)]
    have hX_abs : |X r| ≤ η 1 ^ 2 * |pohCompJ m δ V f₁ r| + |pohCompJ m δ V f₂ r| := by
      dsimp only [X]
      rw [ratioX_apply]
      calc |η r ^ 2 * pohCompJ m δ V f₁ r - pohCompJ m δ V f₂ r|
          ≤ |η r ^ 2 * pohCompJ m δ V f₁ r| + |pohCompJ m δ V f₂ r| := abs_sub _ _
        _ = η r ^ 2 * |pohCompJ m δ V f₁ r| + |pohCompJ m δ V f₂ r| := by
            rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
        _ ≤ η 1 ^ 2 * |pohCompJ m δ V f₁ r| + |pohCompJ m δ V f₂ r| := by gcongr
    have hZ_r : Z r = X r / D r := rfl
    rw [Real.norm_eq_abs, hZ_r, abs_div, abs_of_pos (hD_pos r)]
    calc |X r| / D r
        ≤ (η 1 ^ 2 * |pohCompJ m δ V f₁ r| + |pohCompJ m δ V f₂ r|) / D r :=
          div_le_div_of_nonneg_right hX_abs (hD_pos r).le
      _ ≤ (η 1 ^ 2 * |pohCompJ m δ V f₁ r| + |pohCompJ m δ V f₂ r|) / θ₁ :=
          div_le_div_of_nonneg_left (by positivity) hθ₁_pos hD_ge
  exact ⟨hD_pos, hX_der, hZ_der, hX_eq, ⟨hX_zero, hZ_zero⟩, hZ_inf⟩

end AuxiliaryQuotientZ

/-! ### Exclusion of ordered center values and global synchronization -/

section Synchronization

private lemma const_le_of_tendsto {l : Filter ℝ} [NeBot l] {f : ℝ → ℝ} {L c : ℝ}
    (htend : Tendsto f l (𝓝 L)) (hle : ∀ᶠ s in l, c ≤ f s) : c ≤ L := by
  linarith [le_of_tendsto htend.neg (hle.mono fun _ hs ↦ neg_le_neg hs)]

private lemma sInf_mem_of_Ici_inter_zero {g : ℝ → ℝ} {r₀ : ℝ} (hg : Continuous g)
    (hne_set : (Ici r₀ ∩ {r : ℝ | g r = 0}).Nonempty) :
    let S := Ici r₀ ∩ {r : ℝ | g r = 0}
    r₀ ≤ sInf S ∧ g (sInf S) = 0 ∧ ∀ s, r₀ ≤ s → s < sInf S → g s ≠ 0 := by
  dsimp only
  let S : Set ℝ := Ici r₀ ∩ {r : ℝ | g r = 0}
  have hS_bdd : BddBelow S := ⟨r₀, fun _ hs ↦ hs.1⟩
  have hr₀_le : r₀ ≤ sInf S := le_csInf hne_set fun _ hs ↦ hs.1
  refine ⟨hr₀_le, ?_, fun s hrs hslt hgs ↦
    not_le_of_gt hslt (csInf_le hS_bdd ⟨hrs, hgs⟩)⟩
  by_contra hne
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuous_iff.mp hg (sInf S) |g (sInf S)| (abs_pos.mpr hne)
  have hlb : sInf S + δ₀ ≤ sInf S := le_csInf hne_set fun s hs ↦ by
    have hle : sInf S ≤ s := csInf_le hS_bdd hs
    by_contra hlt
    have hdist : dist s (sInf S) < δ₀ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle)]
      linarith
    have hgd := hδ₀ s hdist
    rw [Real.dist_eq, hs.2, zero_sub, abs_neg] at hgd
    exact lt_irrefl _ hgd
  linarith

private lemma neg_of_continuous_of_ne_zero_Icc {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : Continuous g) (ha : g a < 0) (hne : ∀ s ∈ Icc a b, g s ≠ 0) :
    g b < 0 := by
  by_contra hnb
  obtain ⟨c, hc, hgc⟩ :=
    intermediate_value_Icc hab hg.continuousOn ⟨ha.le, not_lt.mp hnb⟩
  exact hne c hc hgc

private lemma neg_of_strictAntiOn_Ioc_tendsto_zero {Z : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hanti : StrictAntiOn Z (Ioc 0 b)) (hzero : Tendsto Z (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Z b < 0 := by
  have hb2_pos : 0 < b / 2 := half_pos hb
  have hlt : Z b < Z (b / 2) :=
    hanti ⟨hb2_pos, by linarith⟩ ⟨hb, le_rfl⟩ (by linarith)
  have hge : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), Z (b / 2) ≤ Z ρ := by
    filter_upwards [inter_mem self_mem_nhdsWithin
      (nhdsWithin_le_nhds (Iio_mem_nhds hb2_pos))] with ρ hρ
    have hρ2 : ρ < b / 2 := hρ.2
    exact (hanti ⟨hρ.1, by linarith⟩ ⟨hb2_pos, by linarith⟩ hρ2).le
  linarith [const_le_of_tendsto hzero hge]

private lemma ratio_contradiction_aux {m : ℕ} {δ : ℝ} {f₁ η X D Z : ℝ → ℝ}
    (hδ_pos : 0 < δ) (hf₁_cont : Continuous f₁) (hf₁_pos : ∀ r, 0 < f₁ r)
    (hη_cd : ContDiff ℝ ∞ η) (hη_pos : ∀ r, 0 < η r) (hdη0 : deriv η 0 = 0)
    (hev_neg : ∀ᶠ r in 𝓝[>] (0 : ℝ), deriv η r < 0)
    (hflux : ∀ r : ℝ, 0 < r →
      HasDerivAt (fun s : ℝ ↦ s ^ m * f₁ s ^ 2 * deriv η s)
        (-δ * r ^ m * f₁ r ^ 4 * η r * (η r ^ 2 - 1)) r)
    (hD_pos : ∀ r, 0 < D r)
    (hZ_cont : ContinuousOn Z (Ioi 0))
    (hZ_deriv_neg : ∀ s : ℝ, 0 < s → deriv η s < 0 → deriv Z s < 0)
    (hX_crit : ∀ r : ℝ, 0 < r → deriv η r = 0 →
      X r = (pohWeightA m r * δ / 4) * η r ^ 2 * f₁ r ^ 4 * (1 - η r ^ 2))
    (hZ_eq : ∀ r, Z r = X r / D r)
    (hZ_zero : Tendsto Z (𝓝[>] 0) (𝓝 0))
    (hZ_inf : AntitoneOn η (Set.Ioi 0) → Tendsto Z atTop (𝓝 0)) :
    False := by
  have hdη_cont : Continuous (deriv η) := (contDiff_infty_iff_deriv.mp hη_cd).2.continuous
  obtain ⟨ρ₀, hρ₀_pos, hρ₀_neg⟩ := Metric.mem_nhdsWithin_iff.mp hev_neg
  let r₀ : ℝ := ρ₀ / 2
  have hr₀_pos : 0 < r₀ := half_pos hρ₀_pos
  have hr₀_Ioc : ∀ r ∈ Ioc 0 r₀, deriv η r < 0 := fun r hr ↦ by
    refine hρ₀_neg ⟨?_, hr.1⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr.1]
    have hr_le : r ≤ ρ₀ / 2 := hr.2
    linarith
  have hr₀_neg : deriv η r₀ < 0 := hr₀_Ioc r₀ ⟨hr₀_pos, le_rfl⟩
  have hdη_ne_zero : ∀ r : ℝ, 0 < r → deriv η r ≠ 0 := by
    intro r_bad hr_bad hzero_bad
    have hr₀_lt_bad : r₀ < r_bad := by
      by_contra hle
      exact (hr₀_Ioc r_bad ⟨hr_bad, not_lt.mp hle⟩).ne hzero_bad
    let S : Set ℝ := Ici r₀ ∩ {r : ℝ | deriv η r = 0}
    have hS_ne : S.Nonempty := ⟨r_bad, hr₀_lt_bad.le, hzero_bad⟩
    let rstar : ℝ := sInf S
    obtain ⟨hr₀_le, hdrstar, hS_min⟩ := sInf_mem_of_Ici_inter_zero hdη_cont hS_ne
    have hdrstar' : deriv η rstar = 0 := hdrstar
    have hr₀_lt_rstar : r₀ < rstar :=
      lt_of_le_of_ne hr₀_le fun heq ↦ hr₀_neg.ne (heq ▸ hdrstar')
    have hrstar_pos : 0 < rstar := lt_trans hr₀_pos hr₀_lt_rstar
    have hdη_neg_Ioo : ∀ s ∈ Ioo 0 rstar, deriv η s < 0 := fun s hs ↦ by
      by_cases hs_le : s ≤ r₀
      · exact hr₀_Ioc s ⟨hs.1, hs_le⟩
      · push Not at hs_le
        exact neg_of_continuous_of_ne_zero_Icc hs_le.le hdη_cont hr₀_neg
          fun c hc ↦ hS_min c hc.1 (lt_of_le_of_lt hc.2 hs.2)
    have hη_rstar_lt1 : η rstar < 1 := by
      by_contra hge1
      have hge1' : 1 ≤ η rstar := not_lt.mp hge1
      have hη_anti_rstar : StrictAntiOn η (Icc 0 rstar) := by
        refine strictAntiOn_of_deriv_neg (convex_Icc 0 rstar) hη_cd.continuous.continuousOn
          fun s hs ↦ ?_
        rw [interior_Icc] at hs
        exact hdη_neg_Ioo s hs
      let Φ : ℝ → ℝ := fun s ↦ s ^ m * f₁ s ^ 2 * deriv η s
      have hΦ_cont : Continuous Φ :=
        ((continuous_id.pow m).mul (hf₁_cont.pow 2)).mul hdη_cont
      have hΦ0 : Φ 0 = 0 := by simp [Φ, hdη0]
      have hΦrstar : Φ rstar = 0 := by simp [Φ, hdrstar']
      have hΦ_anti : StrictAntiOn Φ (Icc 0 rstar) := by
        refine strictAntiOn_of_deriv_neg (convex_Icc 0 rstar) hΦ_cont.continuousOn fun s hs ↦ ?_
        rw [interior_Icc] at hs
        rw [(hflux s hs.1).deriv]
        have hη_gt1 : 1 < η s :=
          lt_of_le_of_lt hge1' (hη_anti_rstar ⟨hs.1.le, hs.2.le⟩ ⟨hrstar_pos.le, le_rfl⟩ hs.2)
        have hsq_pos : 0 < η s ^ 2 - 1 :=
          sub_pos.mpr
            (by simpa only [one_pow] using pow_lt_pow_left₀ hη_gt1 zero_le_one two_ne_zero)
        have hpos_prod : 0 < δ * s ^ m * f₁ s ^ 4 * η s * (η s ^ 2 - 1) :=
          mul_pos (mul_pos (mul_pos (mul_pos hδ_pos (pow_pos hs.1 m))
            (pow_pos (hf₁_pos s) 4)) (hη_pos s)) hsq_pos
        linarith
      have hlt_Φ := hΦ_anti ⟨le_rfl, hrstar_pos.le⟩ ⟨hrstar_pos.le, le_rfl⟩ hrstar_pos
      rw [hΦ0, hΦrstar] at hlt_Φ
      exact lt_irrefl 0 hlt_Φ
    have hX_rstar_pos : 0 < X rstar := by
      rw [hX_crit rstar hrstar_pos hdrstar']
      have h1_sub : 0 < 1 - η rstar ^ 2 :=
        sub_pos.mpr
          (by simpa only [one_pow] using
            pow_lt_pow_left₀ hη_rstar_lt1 (hη_pos rstar).le two_ne_zero)
      exact mul_pos (mul_pos (mul_pos
        (div_pos (mul_pos (pohWeightA_pos m hrstar_pos) hδ_pos) (by norm_num))
        (pow_pos (hη_pos rstar) 2)) (pow_pos (hf₁_pos rstar) 4)) h1_sub
    have hZ_rstar_pos : 0 < Z rstar := by
      rw [hZ_eq]
      exact div_pos hX_rstar_pos (hD_pos rstar)
    have hZ_anti_rstar : StrictAntiOn Z (Ioc 0 rstar) := by
      refine strictAntiOn_of_deriv_neg (convex_Ioc 0 rstar)
        (hZ_cont.mono Ioc_subset_Ioi_self) fun s hs ↦ ?_
      rw [interior_Ioc] at hs
      exact hZ_deriv_neg s hs.1 (hdη_neg_Ioo s hs)
    have hZ_rstar_neg : Z rstar < 0 :=
      neg_of_strictAntiOn_Ioc_tendsto_zero hrstar_pos hZ_anti_rstar hZ_zero
    exact lt_irrefl 0 (lt_trans hZ_rstar_pos hZ_rstar_neg)
  have hdη_neg_all : ∀ r : ℝ, 0 < r → deriv η r < 0 := fun r hr ↦ by
    by_cases hr_le : r ≤ r₀
    · exact hr₀_Ioc r ⟨hr, hr_le⟩
    · push Not at hr_le
      exact neg_of_continuous_of_ne_zero_Icc hr_le.le hdη_cont hr₀_neg
        fun c hc ↦ hdη_ne_zero c (lt_of_lt_of_le hr₀_pos hc.1)
  have hη_strictAnti : StrictAntiOn η (Ioi 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioi 0) hη_cd.continuous.continuousOn fun s hs ↦ ?_
    rw [isOpen_Ioi.interior_eq] at hs
    exact hdη_neg_all s hs
  have hZ_atTop : Tendsto Z atTop (𝓝 0) := hZ_inf hη_strictAnti.antitoneOn
  have hZ_strictAnti : StrictAntiOn Z (Ioi 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioi 0) hZ_cont fun s hs ↦ ?_
    rw [isOpen_Ioi.interior_eq] at hs
    exact hZ_deriv_neg s hs (hdη_neg_all s hs)
  have hZ1_neg : Z 1 < 0 :=
    neg_of_strictAntiOn_Ioc_tendsto_zero zero_lt_one
      (hZ_strictAnti.mono Ioc_subset_Ioi_self) hZ_zero
  have hZ_le_Z1 : ∀ᶠ r in atTop, Z r ≤ Z 1 := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    exact hZ_strictAnti.antitoneOn zero_lt_one (lt_of_lt_of_le zero_lt_one hr) hr
  exact not_le_of_gt hZ1_neg (le_of_tendsto hZ_atTop hZ_le_Z1)

/-- **Exclusion of center-value ordering $y_1(0) < y_2(0)$**: for $N \in \{2, 3\}$ and
$0 < \beta < \min\{\mu_1, \mu_2\}$, no positive radial weak solution $(y_1, y_2)$ of the
common-potential system satisfies $y_1(0) < y_2(0)$. -/
theorem not_lt_origin_of_isWeakCommonPotSol {N : ℕ} (hN : N = 2 ∨ N = 3) {μ₁ μ₂ β : ℝ}
    (hβ : 0 < β) (hmin : β < min μ₁ μ₂) {y₁ y₂ : H¹(⊤Ω[N])}
    (hsol : IsWeakCommonPotSol (normDelta μ₁ μ₂ β) (normEps μ₁ μ₂ β)
      (normTheta₁ μ₁ μ₂ β) (normTheta₂ μ₁ μ₂ β) y₁ y₂)
    (hy₁_rad : IsRadialW1p y₁) (hy₂_rad : IsRadialW1p y₂)
    (hy₁_pos : IsPosW1p y₁) (hy₂_pos : IsPosW1p y₂) :
    ¬ (radialProfile (by omega) y₁ 0 < radialProfile (by omega) y₂ 0) := by
  intro hlt
  have h32 := lemma3_2 hN hβ hmin hsol hy₁_rad hy₂_rad hy₁_pos hy₂_pos
  have h52 := lemma5_2 hN hβ hmin hsol hy₁_rad hy₂_rad hy₁_pos hy₂_pos hlt
  have h53 := lemma5_3 hN hβ hmin hsol hy₁_rad hy₂_rad hy₁_pos hy₂_pos hlt
  have h44 := prop4_4 hN hβ hmin hsol hy₁_rad hy₂_rad hy₁_pos hy₂_pos
  exact ratio_contradiction_aux
    (lemma3_1_params hβ hmin).2.1
    h32.1.continuous
    (fun r ↦ (h32.2.2.2.2.1 r).1)
    h52.1
    h52.2.1.1
    h52.2.2.1
    h52.2.2.2.2.1
    h52.2.2.2.2.2.1
    h53.1
    (fun s hs ↦ (h53.2.2.1 s hs).continuousAt.continuousWithinAt)
    (fun s hs hdηs ↦ by
      rw [(h53.2.2.1 s hs).deriv]
      exact mul_neg_of_neg_of_pos
        (div_neg_of_neg_of_pos
          (mul_neg_of_pos_of_neg (mul_pos two_pos (h52.2.1.1 s)) hdηs)
          (pow_pos (h53.1 s) 2))
        (h44 s hs).2.2)
    (fun r hr hdr ↦ by
      rw [h53.2.2.2.1 r hr, hdr]
      ring)
    (fun r ↦ rfl)
    h53.2.2.2.2.1.2
    h53.2.2.2.2.2

/-- **Nonexistence of ordered-origin positive radial solutions**: for $N \in \{2, 3\}$ and
$0 < \beta < \min\{\mu_1, \mu_2\}$, there is no positive radial weak solution
$(y_1, y_2) \in H^1(\mathbb{R}^N) \times H^1(\mathbb{R}^N)$ of the common-potential system such
that $y_1(0) < y_2(0)$. -/
theorem lemma5_4 {N : ℕ} (hN : N = 2 ∨ N = 3) {μ₁ μ₂ β : ℝ} (hβ : 0 < β)
    (hmin : β < min μ₁ μ₂) :
    ¬ ∃ y₁ y₂ : H¹(⊤Ω[N]),
      IsRadialW1p y₁ ∧ IsRadialW1p y₂ ∧ IsPosW1p y₁ ∧ IsPosW1p y₂ ∧
      IsWeakCommonPotSol (normDelta μ₁ μ₂ β) (normEps μ₁ μ₂ β)
        (normTheta₁ μ₁ μ₂ β) (normTheta₂ μ₁ μ₂ β) y₁ y₂ ∧
      radialProfile (by omega) y₁ 0 < radialProfile (by omega) y₂ 0 := by
  rintro ⟨y₁, y₂, hy₁_rad, hy₂_rad, hy₁_pos, hy₂_pos, hsol, hlt⟩
  exact not_lt_origin_of_isWeakCommonPotSol hN hβ hmin hsol hy₁_rad hy₂_rad hy₁_pos hy₂_pos hlt

/-- **Component synchronization for positive radial solutions**: for $N \in \{2, 3\}$ and
$0 < \beta < \min\{\mu_1, \mu_2\}$, every positive radial weak solution $(y_1, y_2)$ of the
common-potential system satisfies $y_1(r) = y_2(r)$ for all $r \ge 0$ and $y_1 = y_2$ in
$H^1(\mathbb{R}^N)$. -/
theorem prop5_5 {N : ℕ} (hN : N = 2 ∨ N = 3) {μ₁ μ₂ β : ℝ} (hβ : 0 < β)
    (hmin : β < min μ₁ μ₂) {y₁ y₂ : H¹(⊤Ω[N])}
    (hsol : IsWeakCommonPotSol (normDelta μ₁ μ₂ β) (normEps μ₁ μ₂ β)
      (normTheta₁ μ₁ μ₂ β) (normTheta₂ μ₁ μ₂ β) y₁ y₂)
    (hy₁_rad : IsRadialW1p y₁) (hy₂_rad : IsRadialW1p y₂)
    (hy₁_pos : IsPosW1p y₁) (hy₂_pos : IsPosW1p y₂) :
    (∀ r : ℝ, 0 ≤ r → radialProfile (by omega) y₁ r = radialProfile (by omega) y₂ r) ∧
      y₁ = y₂ := by
  rcases lt_trichotomy (radialProfile (by omega) y₁ 0) (radialProfile (by omega) y₂ 0) with
    hlt | heq | hgt
  · exact absurd hlt
      (not_lt_origin_of_isWeakCommonPotSol hN hβ hmin hsol hy₁_rad hy₂_rad hy₁_pos hy₂_pos)
  · exact lemma5_1 hN hβ hmin hsol hy₁_rad hy₂_rad hy₁_pos hy₂_pos heq
  · have hmin' : β < min μ₂ μ₁ := by rwa [min_comm]
    have hsol' : IsWeakCommonPotSol (normDelta μ₂ μ₁ β) (normEps μ₂ μ₁ β)
        (normTheta₁ μ₂ μ₁ β) (normTheta₂ μ₂ μ₁ β) y₂ y₁ := by
      rw [normDelta_swap μ₁ μ₂ β, normEps_swap μ₁ μ₂ β,
        normTheta₁_swap μ₁ μ₂ β, normTheta₂_swap μ₁ μ₂ β]
      exact hsol.swap
    exact absurd hgt
      (not_lt_origin_of_isWeakCommonPotSol hN hβ hmin' hsol' hy₂_rad hy₁_rad hy₂_pos hy₁_pos)

end Synchronization

end Papers.arxiv_2607_28279
