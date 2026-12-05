/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiantian Zhou, Yutian Lei, "Distribution
   solutions of a static dispersion Schrödinger equation", arXiv:2607.05919,
   https://arxiv.org/abs/2607.05919. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_05919/README.md.
-/

public import Papers.arxiv_2607_05919.CoulombKernel

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Nonexistence of Supersolutions for `arXiv:2607.05919`

This module formalizes the nonexistence half of Section 3 (`20236.tex:882-1004`) of Tiantian Zhou
and Yutian Lei, *"Distribution solutions of a static dispersion Schrödinger equation"*
(`arXiv:2607.05919`):

- `IsScaledIntegralSuperSolAE`: almost-everywhere positive supersolutions of the scaled modified
  Coulomb integral equation $u(x) \ge c \int_{\mathbb{R}^3} \mathcal{K}_a(x - y) u(y)^q \, dy$.
- `tha1_scaled_ae`, `tha1`, and `tha1_pointwise`: nonexistence of almost-everywhere and pointwise
  positive supersolutions (with or without local boundedness, and for any positive scaling $c > 0$)
  when $0 < q \le 3$ (Theorem `\ref{tha1}`, `20236.tex:886-888`).

See `RadialSuperSolutions.lean` for the existence of positive radially decreasing supersolutions
when $q > 3$ (Theorem `\ref{tha2}`) and the exact threshold equivalence (Theorem `\ref{th1}`(i)).

## Source correspondence

- Theorem `\ref{tha1}` (`20236.tex:886-888`, proof `20236.tex:891-998`): `tha1_scaled_ae`, `tha1`,
  `tha1_pointwise`.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_05919

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal

/-! ### Scaled Integral Supersolutions -/

/-- Almost-everywhere positive supersolution of the scaled Coulomb integral equation
$u(x) \ge c \int_{\mathbb{R}^3} \mathcal{K}_a(x - y) u(y)^q \, dy$. When $c = (4\pi)^{-1}$, this is
the integral supersolution counterpart of `\eqref{A2}` (Remark `\ref{rem2.2}`). -/
def IsScaledIntegralSuperSolAE (a c q : ℝ) (u : EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  AEStronglyMeasurable u volume ∧ (∀ᵐ x ∂volume, 0 < u x) ∧
    (∀ᵐ x ∂volume, Integrable (fun y ↦ coulombKernel a (x - y) * (u y) ^ q) volume) ∧
    ∀ᵐ x ∂volume, c * ∫ y, coulombKernel a (x - y) * (u y) ^ q ≤ u x

theorem isScaledIntegralSuperSolAE_iff (a c q : ℝ) (u : EuclideanSpace ℝ (Fin 3) → ℝ) :
    IsScaledIntegralSuperSolAE a c q u ↔
      AEStronglyMeasurable u volume ∧ (∀ᵐ x ∂volume, 0 < u x) ∧
        (∀ᵐ x ∂volume, Integrable (fun y ↦ coulombKernel a (x - y) * (u y) ^ q) volume) ∧
        ∀ᵐ x ∂volume, c * ∫ y, coulombKernel a (x - y) * (u y) ^ q ≤ u x :=
  Iff.rfl

theorem IsScaledIntegralSuperSolAE.mk' {a c q : ℝ} {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hmeas : AEStronglyMeasurable u volume) (hpos : ∀ᵐ x ∂volume, 0 < u x)
    (hint : ∀ᵐ x ∂volume, Integrable (fun y ↦ coulombKernel a (x - y) * (u y) ^ q) volume)
    (hle : ∀ᵐ x ∂volume, c * ∫ y, coulombKernel a (x - y) * (u y) ^ q ≤ u x) :
    IsScaledIntegralSuperSolAE a c q u :=
  ⟨hmeas, hpos, hint, hle⟩

theorem IsScaledIntegralSuperSolAE.aestronglyMeasurable {a c q : ℝ}
    {u : EuclideanSpace ℝ (Fin 3) → ℝ} (h : IsScaledIntegralSuperSolAE a c q u) :
    AEStronglyMeasurable u volume := h.1

theorem IsScaledIntegralSuperSolAE.ae_pos {a c q : ℝ}
    {u : EuclideanSpace ℝ (Fin 3) → ℝ} (h : IsScaledIntegralSuperSolAE a c q u) :
    ∀ᵐ x ∂volume, 0 < u x := h.2.1

theorem IsScaledIntegralSuperSolAE.ae_integrable {a c q : ℝ}
    {u : EuclideanSpace ℝ (Fin 3) → ℝ} (h : IsScaledIntegralSuperSolAE a c q u) :
    ∀ᵐ x ∂volume, Integrable (fun y ↦ coulombKernel a (x - y) * (u y) ^ q) volume := h.2.2.1

theorem IsScaledIntegralSuperSolAE.ae_le {a c q : ℝ}
    {u : EuclideanSpace ℝ (Fin 3) → ℝ} (h : IsScaledIntegralSuperSolAE a c q u) :
    ∀ᵐ x ∂volume, c * ∫ y, coulombKernel a (x - y) * (u y) ^ q ≤ u x := h.2.2.2

theorem IsIntegralSuperSolAE.toScaled {a q : ℝ} {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h : IsIntegralSuperSolAE a q u) : IsScaledIntegralSuperSolAE a 1 q u :=
  ⟨h.aestronglyMeasurable, h.ae_pos, h.ae_integrable,
    h.ae_le.mono fun _ hx ↦ by simpa using hx⟩

theorem IsIntegralSuperSol.toScaled {a q : ℝ} {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h : IsIntegralSuperSol a q u) : IsScaledIntegralSuperSolAE a 1 q u :=
  h.toAE.toScaled

theorem IsScaledIntegralSolAE.toSuperSolAE {a c q : ℝ} {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h : IsScaledIntegralSolAE a c q u) : IsScaledIntegralSuperSolAE a c q u :=
  ⟨h.aestronglyMeasurable, h.ae_pos, h.ae_integrable, h.ae_eq.mono fun _ hx ↦ hx.symm.le⟩

/-! ### Kernel Lower Bounds and Supersolution Monotonicity Helpers -/

section Helpers

private lemma coulombKernel_ge_of_norm_le {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : ‖x‖ ≤ r) :
    (1 - Real.exp (-r / a)) / r ≤ coulombKernel a x := by
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hre : ‖r • e₀‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg hr.le, he₀, mul_one]
  have hne : r • e₀ ≠ 0 := norm_pos_iff.mp (by rw [hre]; exact hr)
  calc (1 - Real.exp (-r / a)) / r
      = coulombKernel a (r • e₀) := by
          rw [coulombKernel_eq_of_ne_zero ha hne, hre]
    _ ≤ coulombKernel a x :=
          coulombKernel_le_coulombKernel_of_norm_le ha (hx.trans_eq hre.symm)

private lemma coulombKernel_ge_of_mem_Icc {a r₁ r₂ : ℝ} (ha : 0 < a) (hr₁ : 0 < r₁)
    {z : EuclideanSpace ℝ (Fin 3)} (hz₁ : r₁ ≤ ‖z‖) (hz₂ : ‖z‖ ≤ r₂) :
    (1 - Real.exp (-r₁ / a)) / r₂ ≤ coulombKernel a z := by
  have hz_pos : 0 < ‖z‖ := hr₁.trans_le hz₁
  have hzne : z ≠ 0 := norm_pos_iff.mp hz_pos
  rw [coulombKernel_eq_of_ne_zero ha hzne]
  have hexp : Real.exp (-‖z‖ / a) ≤ Real.exp (-r₁ / a) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hz₁) ha.le)
  have hnum : 0 ≤ 1 - Real.exp (-r₁ / a) :=
    sub_nonneg.mpr
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr₁.le) ha.le))
  calc (1 - Real.exp (-r₁ / a)) / r₂
      ≤ (1 - Real.exp (-r₁ / a)) / ‖z‖ := div_le_div_of_nonneg_left hnum hz_pos hz₂
    _ ≤ (1 - Real.exp (-‖z‖ / a)) / ‖z‖ :=
        div_le_div_of_nonneg_right (sub_le_sub_left hexp 1) hz_pos.le

private lemma aestronglyMeasurable_rpow_const {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu : AEStronglyMeasurable u volume) (q : ℝ) :
    AEStronglyMeasurable (fun y ↦ (u y) ^ q) volume :=
  (hu.aemeasurable.pow (measurable_const (a := q)).aemeasurable).aestronglyMeasurable

private lemma integrableOn_rpow_ball_of_superSol {a c q R : ℝ} (ha : 0 < a) (hR : 0 < R)
    {u : EuclideanSpace ℝ (Fin 3) → ℝ} (hu : IsScaledIntegralSuperSolAE a c q u) :
    IntegrableOn (fun y ↦ (u y) ^ q) (ball 0 R) volume := by
  obtain ⟨x₀, hx₀⟩ := hu.2.2.1.exists
  let r := ‖x₀‖ + R
  have hr : 0 < r := add_pos_of_nonneg_of_pos (norm_nonneg x₀) hR
  let κ := (1 - Real.exp (-r / a)) / r
  have hκ : 0 < κ := div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr
    (div_neg_of_neg_of_pos (neg_lt_zero.mpr hr) ha))) hr
  refine (hx₀.integrableOn.const_mul κ⁻¹).mono' (aestronglyMeasurable_rpow_const hu.1 q).restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae hu.2.1] with y hy hy_pos
  have hnorm : ‖x₀ - y‖ ≤ r := by
    have hyR : ‖y‖ < R := by simpa [mem_ball, dist_zero_right] using hy
    exact (norm_sub_le x₀ y).trans (by linarith)
  have hK : κ ≤ coulombKernel a (x₀ - y) := coulombKernel_ge_of_norm_le ha hr hnorm
  have hpow : 0 ≤ (u y) ^ q := Real.rpow_nonneg hy_pos.le q
  rw [Real.norm_of_nonneg hpow]
  calc (u y) ^ q = κ⁻¹ * (κ * (u y) ^ q) := by field_simp [hκ.ne']
    _ ≤ κ⁻¹ * (coulombKernel a (x₀ - y) * (u y) ^ q) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hK hpow) (inv_nonneg.mpr hκ.le)

private lemma setIntegral_rpow_ball_pos {a c q R : ℝ} (ha : 0 < a) (hR : 0 < R)
    {u : EuclideanSpace ℝ (Fin 3) → ℝ} (hu : IsScaledIntegralSuperSolAE a c q u) :
    0 < ∫ y in ball (0 : EuclideanSpace ℝ (Fin 3)) R, (u y) ^ q := by
  have hint := integrableOn_rpow_ball_of_superSol ha hR hu
  have hnn : 0 ≤ᶠ[ae (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 3)) R))]
      fun y ↦ (u y) ^ q := by
    filter_upwards [ae_restrict_of_ae hu.2.1] with y hy
    exact Real.rpow_nonneg hy.le q
  rw [setIntegral_pos_iff_support_of_nonneg_ae hnn hint]
  have hvol : 0 < volume (ball (0 : EuclideanSpace ℝ (Fin 3)) R) :=
    isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr hR)
  have hcompl : volume (ball (0 : EuclideanSpace ℝ (Fin 3)) R \
      Function.support (fun y ↦ (u y) ^ q)) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hu.2.1] with y hy hmem
    exact hmem.2 (Function.mem_support.mpr (Real.rpow_pos_of_pos hy q).ne')
  have hsub : ball (0 : EuclideanSpace ℝ (Fin 3)) R ⊆
      (Function.support (fun y ↦ (u y) ^ q) ∩ ball 0 R) ∪
      (ball 0 R \ Function.support (fun y ↦ (u y) ^ q)) := by
    intro y hy
    by_cases hys : y ∈ Function.support (fun y ↦ (u y) ^ q)
    · exact Or.inl ⟨hys, hy⟩
    · exact Or.inr ⟨hy, hys⟩
  have hle : volume (ball (0 : EuclideanSpace ℝ (Fin 3)) R) ≤
      volume (Function.support (fun y ↦ (u y) ^ q) ∩ ball 0 R) +
      volume (ball 0 R \ Function.support (fun y ↦ (u y) ^ q)) :=
    (measure_mono hsub).trans (measure_union_le _ _)
  rw [hcompl, add_zero] at hle
  exact hvol.trans_le hle

private lemma le_of_isScaledIntegralSuperSolAE_subset {a c q : ℝ} (ha : 0 < a) (hc : 0 < c)
    {u g : EuclideanSpace ℝ (Fin 3) → ℝ} (hu : IsScaledIntegralSuperSolAE a c q u)
    {S : Set (EuclideanSpace ℝ (Fin 3))} {x : EuclideanSpace ℝ (Fin 3)}
    (hx_int : Integrable (fun y ↦ coulombKernel a (x - y) * (u y) ^ q) volume)
    (hx_ineq : c * ∫ y, coulombKernel a (x - y) * (u y) ^ q ≤ u x)
    (hg_int : IntegrableOn g S volume)
    (hg_le : ∀ᵐ y ∂(volume.restrict S), g y ≤ coulombKernel a (x - y) * (u y) ^ q) :
    c * ∫ y in S, g y ≤ u x := by
  have hnn : 0 ≤ᶠ[ae volume] fun y ↦ coulombKernel a (x - y) * (u y) ^ q := by
    filter_upwards [hu.2.1] with y hy
    exact mul_nonneg (coulombKernel_nonneg ha.le _) (Real.rpow_nonneg hy.le q)
  have h1 : ∫ y in S, g y ≤ ∫ y in S, coulombKernel a (x - y) * (u y) ^ q :=
    setIntegral_mono_ae_restrict hg_int hx_int.integrableOn hg_le
  have h2 : ∫ y in S, coulombKernel a (x - y) * (u y) ^ q ≤
      ∫ y, coulombKernel a (x - y) * (u y) ^ q :=
    setIntegral_le_integral hx_int hnn
  exact (mul_le_mul_of_nonneg_left (h1.trans h2) hc.le).trans hx_ineq

private lemma integrableOn_of_exists_coulomb_dom {a q : ℝ}
    {u g : EuclideanSpace ℝ (Fin 3) → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin 3))}
    (hg_meas : AEStronglyMeasurable g (volume.restrict S))
    (hg_le : ∃ x, Integrable (fun y ↦ coulombKernel a (x - y) * (u y) ^ q) volume ∧
      ∀ᵐ y ∂(volume.restrict S), ‖g y‖ ≤ coulombKernel a (x - y) * (u y) ^ q) :
    IntegrableOn g S volume := by
  obtain ⟨x, hx_int, hle⟩ := hg_le
  exact hx_int.integrableOn.mono' hg_meas hle

end Helpers

/-! ### Nonexistence of Supersolutions for `0 < q ≤ 3` (Theorem `\ref{tha1}`) -/

section Nonexistence

private lemma tha1_base_decay {a c q : ℝ} (ha : 0 < a) (hc : 0 < c)
    {u : EuclideanSpace ℝ (Fin 3) → ℝ} (hu : IsScaledIntegralSuperSolAE a c q u) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ᵐ x ∂volume, 2 ≤ ‖x‖ → c₀ * ‖x‖ ^ (-1 : ℝ) ≤ u x := by
  have hint1 := integrableOn_rpow_ball_of_superSol ha zero_lt_one hu
  have hm1 := setIntegral_rpow_ball_pos ha zero_lt_one hu
  let κ₀ := (1 - Real.exp (-1 / a)) / 2
  have hκ₀ : 0 < κ₀ := div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr
    (div_neg_of_neg_of_pos (by norm_num) ha))) two_pos
  refine ⟨c * κ₀ * ∫ y in ball (0 : EuclideanSpace ℝ (Fin 3)) 1, (u y) ^ q, by positivity, ?_⟩
  filter_upwards [hu.2.2.1, hu.2.2.2] with x hx_int hx_ineq hx2
  have hx_pos : 0 < ‖x‖ := by linarith
  have hsub_int : IntegrableOn (fun y ↦ (κ₀ * ‖x‖⁻¹) * (u y) ^ q) (ball 0 1) volume :=
    hint1.const_mul (κ₀ * ‖x‖⁻¹)
  have hsub_le : ∀ᵐ y ∂(volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 3)) 1)),
      (κ₀ * ‖x‖⁻¹) * (u y) ^ q ≤ coulombKernel a (x - y) * (u y) ^ q := by
    filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae hu.2.1] with y hy hy_pos
    have hy1 : ‖y‖ < 1 := by simpa [mem_ball, dist_zero_right] using hy
    have hz1 : 1 ≤ ‖x - y‖ := by linarith [norm_sub_norm_le x y]
    have hz2 : ‖x - y‖ ≤ 2 * ‖x‖ := by linarith [norm_sub_le x y]
    have hK := coulombKernel_ge_of_mem_Icc ha zero_lt_one hz1 hz2
    have hK' : κ₀ * ‖x‖⁻¹ ≤ coulombKernel a (x - y) := by
      simpa [κ₀, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hK
    exact mul_le_mul_of_nonneg_right hK' (Real.rpow_nonneg hy_pos.le q)
  have hbound := le_of_isScaledIntegralSuperSolAE_subset ha hc hu hx_int hx_ineq hsub_int hsub_le
  rw [integral_const_mul] at hbound
  calc (c * κ₀ * ∫ y in ball (0 : EuclideanSpace ℝ (Fin 3)) 1, (u y) ^ q) * ‖x‖ ^ (-1 : ℝ)
      = c * (κ₀ * ‖x‖⁻¹ * ∫ y in ball (0 : EuclideanSpace ℝ (Fin 3)) 1, (u y) ^ q) := by
          rw [Real.rpow_neg_one]; ring
    _ ≤ u x := hbound

private lemma tha1_case_le_two {a c q : ℝ} (ha : 0 < a) (hc : 0 < c) (hq0 : 0 < q) (hq2 : q ≤ 2)
    {u : EuclideanSpace ℝ (Fin 3) → ℝ} (hu : IsScaledIntegralSuperSolAE a c q u) : False := by
  obtain ⟨c₀, hc₀, hdec⟩ := tha1_base_decay ha hc hu
  obtain ⟨x, hx_int⟩ := hu.2.2.1.exists
  let R := max 2 (2 * ‖x‖)
  have hR : 0 < R := lt_of_lt_of_le two_pos (le_max_left _ _)
  let κ := (1 - Real.exp (-1 / a)) / 2
  have hκ : 0 < κ := div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr
    (div_neg_of_neg_of_pos (by norm_num) ha))) two_pos
  have hint_tail : IntegrableOn (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖ ^ (-(1 + q)))
      (closedBall 0 R)ᶜ volume := by
    have hdom : IntegrableOn (fun y : EuclideanSpace ℝ (Fin 3) ↦ (κ * c₀ ^ q) * ‖y‖ ^ (-(1 + q)))
        (closedBall 0 R)ᶜ volume := by
      refine integrableOn_of_exists_coulomb_dom ?_ ⟨x, hx_int, ?_⟩
      · exact ((by fun_prop : Measurable fun y : EuclideanSpace ℝ (Fin 3) ↦
          ‖y‖ ^ (-(1 + q))).const_mul (κ * c₀ ^ q)).aestronglyMeasurable.restrict
      · filter_upwards [ae_restrict_mem measurableSet_closedBall.compl,
          ae_restrict_of_ae hdec] with y hy hy_dec
        have hyR : R < ‖y‖ := by simpa [mem_closedBall, dist_zero_right] using hy
        have hy2 : 2 ≤ ‖y‖ := (le_max_left _ _).trans hyR.le
        have hy2x : 2 * ‖x‖ ≤ ‖y‖ := (le_max_right _ _).trans hyR.le
        have hy_pos : 0 < ‖y‖ := by linarith
        have hz1 : 1 ≤ ‖x - y‖ := by linarith [norm_sub_norm_le y x, norm_sub_rev x y]
        have hz2 : ‖x - y‖ ≤ 2 * ‖y‖ := by linarith [norm_sub_le x y]
        have hK : κ * ‖y‖⁻¹ ≤ coulombKernel a (x - y) := by
          simpa [κ, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
            coulombKernel_ge_of_mem_Icc ha zero_lt_one hz1 hz2
        have hu_low : c₀ ^ q * ‖y‖ ^ (-q) ≤ (u y) ^ q := by
          have h1 := Real.rpow_le_rpow (by positivity) (hy_dec hy2) hq0.le
          rw [Real.mul_rpow hc₀.le (Real.rpow_nonneg hy_pos.le _),
            ← Real.rpow_mul hy_pos.le] at h1
          simpa using h1
        rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hy_pos.le _))]
        calc (κ * c₀ ^ q) * ‖y‖ ^ (-(1 + q))
            = (κ * ‖y‖⁻¹) * (c₀ ^ q * ‖y‖ ^ (-q)) := by
                rw [show -(1 + q) = -1 + (-q) by ring, Real.rpow_add hy_pos, Real.rpow_neg_one]
                ring
          _ ≤ coulombKernel a (x - y) * (u y) ^ q :=
              mul_le_mul hK hu_low (by positivity) (coulombKernel_nonneg ha.le _)
    refine (hdom.const_mul (κ * c₀ ^ q)⁻¹).congr (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  rw [TauCeti.integrableOn_norm_rpow_compl_closedBall_iff hR, finrank_euclideanSpace_fin,
    Nat.cast_ofNat] at hint_tail
  linarith

private def iterExp (q : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => q * iterExp q n - 2

private lemma iterExp_eq {q : ℝ} (hq : q ≠ 1) (n : ℕ) :
    iterExp q n = q ^ n * (1 - 2 / (q - 1)) + 2 / (q - 1) := by
  have hq1 : q - 1 ≠ 0 := sub_ne_zero.mpr hq
  induction n with
  | zero => simp [iterExp]
  | succ n ih =>
    simp only [iterExp, ih, pow_succ']
    field_simp [hq1]
    ring

private lemma tendsto_iterExp_atBot {q : ℝ} (hq2 : 2 < q) (hq3 : q < 3) :
    Tendsto (iterExp q) atTop atBot := by
  have hq1 : 0 < q - 1 := by linarith
  have hA : 1 - 2 / (q - 1) < 0 := by
    rw [sub_lt_zero, lt_div_iff₀ hq1]
    linarith
  have hpow : Tendsto (fun n : ℕ ↦ q ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by linarith)
  have hmul : Tendsto (fun n : ℕ ↦ q ^ n * (1 - 2 / (q - 1))) atTop atBot :=
    hpow.atTop_mul_const_of_neg hA
  have hadd := hmul.atBot_add (tendsto_const_nhds (x := 2 / (q - 1)))
  exact hadd.congr fun n ↦ (iterExp_eq (by linarith) n).symm

private lemma tha1_iter_decay {a c q : ℝ} (ha : 0 < a) (hc : 0 < c) (hq0 : 0 < q)
    {u : EuclideanSpace ℝ (Fin 3) → ℝ} (hu : IsScaledIntegralSuperSolAE a c q u) :
    ∀ n : ℕ, ∃ R : ℝ, 2 ≤ R ∧ ∃ c_n : ℝ, 0 < c_n ∧
      ∀ᵐ x ∂volume, R ≤ ‖x‖ → c_n * ‖x‖ ^ (-iterExp q n) ≤ u x
  | 0 => ⟨2, le_rfl, tha1_base_decay ha hc hu⟩
  | n + 1 => by
    obtain ⟨Rn, hRn2, cn, hcn, h_ih⟩ := tha1_iter_decay ha hc hq0 hu n
    let R := max (2 * Rn) (2 * a)
    have hR2 : 2 ≤ R := by linarith [le_max_left (2 * Rn) (2 * a)]
    let κ₁ := 2 * (1 - Real.exp (-1 / 2))
    have hκ₁ : 0 < κ₁ := mul_pos two_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num)))
    let β := min ((1 / 2 : ℝ) ^ (-iterExp q n * q)) ((3 / 2 : ℝ) ^ (-iterExp q n * q))
    have hβ : 0 < β := lt_min (Real.rpow_pos_of_pos (by norm_num) _)
      (Real.rpow_pos_of_pos (by norm_num) _)
    let v₀ := (7 / 64 : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin 3)) 1)
    have hvol1 : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      ENNReal.toReal_pos (isOpen_ball.measure_pos volume
        (Metric.nonempty_ball.mpr zero_lt_one)).ne' measure_ball_lt_top.ne
    have hv₀ : 0 < v₀ := mul_pos (by norm_num) hvol1
    refine ⟨R, hR2, c * (κ₁ * cn ^ q * β * v₀), by positivity, ?_⟩
    filter_upwards [hu.2.2.1, hu.2.2.2] with x hx_int hx_ineq hxR
    have hx_pos : 0 < ‖x‖ := by linarith
    have hx_2a : 2 * a ≤ ‖x‖ := (le_max_right _ _).trans hxR
    have hx_2Rn : 2 * Rn ≤ ‖x‖ := (le_max_left _ _).trans hxR
    let Ax := ball x (‖x‖ / 2) \ ball x (‖x‖ / 4)
    have hAx_meas : MeasurableSet Ax := measurableSet_ball.diff measurableSet_ball
    have hAx_vol : volume.real Ax = v₀ * ‖x‖ ^ 3 := by
      have hsub : ball x (‖x‖ / 4) ⊆ ball x (‖x‖ / 2) := ball_subset_ball (by linarith)
      dsimp only [Ax]
      rw [measureReal_sdiff hsub measurableSet_ball measure_ball_lt_top.ne,
        Measure.addHaar_real_ball_of_pos volume x (by positivity),
        Measure.addHaar_real_ball_of_pos volume x (by positivity), finrank_euclideanSpace_fin]
      dsimp only [v₀]
      ring
    let Kconst := κ₁ * ‖x‖⁻¹ * (cn ^ q * (β * ‖x‖ ^ (-iterExp q n * q)))
    have hAx_fin : volume Ax < ⊤ := (measure_mono sdiff_subset).trans_lt measure_ball_lt_top
    have hAx_int : IntegrableOn (fun _ ↦ Kconst) Ax volume :=
      integrableOn_const (hs := hAx_fin.ne)
    have hAx_le : ∀ᵐ y ∂(volume.restrict Ax),
        Kconst ≤ coulombKernel a (x - y) * (u y) ^ q := by
      filter_upwards [ae_restrict_mem hAx_meas, ae_restrict_of_ae h_ih] with y hy hy_ih
      have hy_lt : ‖x - y‖ < ‖x‖ / 2 := by
        simpa [Ax, mem_ball, dist_eq_norm, norm_sub_rev] using hy.1
      have hy_ge : ‖x‖ / 4 ≤ ‖x - y‖ := by
        simpa [Ax, mem_ball, dist_eq_norm, norm_sub_rev, not_lt] using hy.2
      have hK_step : (1 - Real.exp (-(‖x‖ / 4) / a)) / (‖x‖ / 2) ≤ coulombKernel a (x - y) :=
        coulombKernel_ge_of_mem_Icc ha (by positivity) hy_ge hy_lt.le
      have hexp_step : 1 - Real.exp (-1 / 2) ≤ 1 - Real.exp (-(‖x‖ / 4) / a) := by
        refine sub_le_sub_left (Real.exp_le_exp.mpr ?_) 1
        rw [div_le_div_iff₀ ha two_pos]
        linarith
      have hK : κ₁ * ‖x‖⁻¹ ≤ coulombKernel a (x - y) := by
        calc κ₁ * ‖x‖⁻¹ = (1 - Real.exp (-1 / 2)) / (‖x‖ / 2) := by
              dsimp only [κ₁]; field_simp [hx_pos.ne']
          _ ≤ (1 - Real.exp (-(‖x‖ / 4) / a)) / (‖x‖ / 2) :=
              div_le_div_of_nonneg_right hexp_step (by positivity)
          _ ≤ coulombKernel a (x - y) := hK_step
      have hy_low : (1 / 2) * ‖x‖ ≤ ‖y‖ := by linarith [norm_sub_norm_le x y]
      have hy_high : ‖y‖ ≤ (3 / 2) * ‖x‖ := by
        linarith [norm_sub_norm_le y x, norm_sub_rev x y]
      have hy_pos : 0 < ‖y‖ := by linarith
      have hy_Rn : Rn ≤ ‖y‖ := by linarith
      have hu_q : cn ^ q * ‖y‖ ^ (-iterExp q n * q) ≤ (u y) ^ q := by
        have h1 := Real.rpow_le_rpow (by positivity) (hy_ih hy_Rn) hq0.le
        rw [Real.mul_rpow hcn.le (Real.rpow_nonneg hy_pos.le _), ← Real.rpow_mul hy_pos.le] at h1
        exact h1
      have hpow_cmp : β * ‖x‖ ^ (-iterExp q n * q) ≤ ‖y‖ ^ (-iterExp q n * q) := by
        rcases le_or_gt 0 (-iterExp q n * q) with hexp | hexp
        · have h1 := Real.rpow_le_rpow (by positivity) hy_low hexp
          rw [Real.mul_rpow (by norm_num) hx_pos.le] at h1
          exact (mul_le_mul_of_nonneg_right (min_le_left _ _)
            (Real.rpow_nonneg hx_pos.le _)).trans h1
        · have h1 := Real.rpow_le_rpow_of_nonpos hy_pos hy_high hexp.le
          rw [Real.mul_rpow (by norm_num) hx_pos.le] at h1
          exact (mul_le_mul_of_nonneg_right (min_le_right _ _)
            (Real.rpow_nonneg hx_pos.le _)).trans h1
      have hu_final : cn ^ q * (β * ‖x‖ ^ (-iterExp q n * q)) ≤ (u y) ^ q :=
        (mul_le_mul_of_nonneg_left hpow_cmp (by positivity)).trans hu_q
      exact mul_le_mul hK hu_final (by positivity) (coulombKernel_nonneg ha.le _)
    have hbound := le_of_isScaledIntegralSuperSolAE_subset ha hc hu hx_int hx_ineq hAx_int hAx_le
    rw [setIntegral_const, smul_eq_mul, hAx_vol] at hbound
    have hexp_eq : ‖x‖⁻¹ * ‖x‖ ^ (-iterExp q n * q) * ‖x‖ ^ 3 = ‖x‖ ^ (-iterExp q (n + 1)) := by
      rw [← Real.rpow_neg_one ‖x‖, ← Real.rpow_natCast ‖x‖ 3, ← Real.rpow_add hx_pos,
        ← Real.rpow_add hx_pos]
      congr 1
      simp only [iterExp, Nat.cast_ofNat]
      ring
    calc c * (κ₁ * cn ^ q * β * v₀) * ‖x‖ ^ (-iterExp q (n + 1))
        = c * (κ₁ * cn ^ q * β * v₀) * (‖x‖⁻¹ * ‖x‖ ^ (-iterExp q n * q) * ‖x‖ ^ 3) := by
            rw [hexp_eq]
      _ = c * (v₀ * ‖x‖ ^ 3 * Kconst) := by dsimp only [Kconst]; ring
      _ ≤ u x := hbound

private lemma tha1_case_two_to_three {a c q : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hq2 : 2 < q) (hq3 : q < 3) {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu : IsScaledIntegralSuperSolAE a c q u) : False := by
  have hq0 : 0 < q := by linarith
  obtain ⟨N, hN⟩ := (tendsto_iterExp_atBot hq2 hq3).eventually_lt_atBot 0 |>.exists
  obtain ⟨RN, hRN2, cN, hcN, hdec⟩ := tha1_iter_decay ha hc hq0 hu N
  obtain ⟨x, hx_int⟩ := hu.2.2.1.exists
  let R := max RN (2 * ‖x‖)
  have hR : 0 < R := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  let κ := (1 - Real.exp (-1 / a)) / 2
  have hκ : 0 < κ := div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr
    (div_neg_of_neg_of_pos (by norm_num) ha))) two_pos
  let s := -(1 + q * iterExp q N)
  have hint_tail : IntegrableOn (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖ ^ s)
      (closedBall 0 R)ᶜ volume := by
    have hdom : IntegrableOn (fun y : EuclideanSpace ℝ (Fin 3) ↦ (κ * cN ^ q) * ‖y‖ ^ s)
        (closedBall 0 R)ᶜ volume := by
      refine integrableOn_of_exists_coulomb_dom ?_ ⟨x, hx_int, ?_⟩
      · exact ((by fun_prop : Measurable fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖ ^ s).const_mul
          (κ * cN ^ q)).aestronglyMeasurable.restrict
      · filter_upwards [ae_restrict_mem measurableSet_closedBall.compl,
          ae_restrict_of_ae hdec] with y hy hy_dec
        have hyR : R < ‖y‖ := by simpa [mem_closedBall, dist_zero_right] using hy
        have hyRN : RN ≤ ‖y‖ := (le_max_left _ _).trans hyR.le
        have hy2x : 2 * ‖x‖ ≤ ‖y‖ := (le_max_right _ _).trans hyR.le
        have hy_pos : 0 < ‖y‖ := by linarith
        have hz1 : 1 ≤ ‖x - y‖ := by linarith [norm_sub_norm_le y x, norm_sub_rev x y]
        have hz2 : ‖x - y‖ ≤ 2 * ‖y‖ := by linarith [norm_sub_le x y]
        have hK : κ * ‖y‖⁻¹ ≤ coulombKernel a (x - y) := by
          simpa [κ, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
            coulombKernel_ge_of_mem_Icc ha zero_lt_one hz1 hz2
        have hu_low : cN ^ q * ‖y‖ ^ (-iterExp q N * q) ≤ (u y) ^ q := by
          have h1 := Real.rpow_le_rpow (by positivity) (hy_dec hyRN) hq0.le
          rw [Real.mul_rpow hcN.le (Real.rpow_nonneg hy_pos.le _), ← Real.rpow_mul hy_pos.le] at h1
          exact h1
        rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hy_pos.le _))]
        calc (κ * cN ^ q) * ‖y‖ ^ s
            = (κ * ‖y‖⁻¹) * (cN ^ q * ‖y‖ ^ (-iterExp q N * q)) := by
                rw [show s = -1 + (-iterExp q N * q) by dsimp only [s]; ring,
                  Real.rpow_add hy_pos, Real.rpow_neg_one]
                ring
          _ ≤ coulombKernel a (x - y) * (u y) ^ q :=
              mul_le_mul hK hu_low (by positivity) (coulombKernel_nonneg ha.le _)
    refine (hdom.const_mul (κ * cN ^ q)⁻¹).congr (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  rw [TauCeti.integrableOn_norm_rpow_compl_closedBall_iff hR, finrank_euclideanSpace_fin,
    Nat.cast_ofNat] at hint_tail
  have hqN : q * iterExp q N < 0 := mul_neg_of_pos_of_neg hq0 hN
  dsimp only [s] at hint_tail
  linarith

private lemma tha1_case_three {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    {u : EuclideanSpace ℝ (Fin 3) → ℝ} (hu : IsScaledIntegralSuperSolAE a c 3 u) : False := by
  have hint_ball : ∀ R : ℝ, 0 < R → IntegrableOn (fun y ↦ (u y) ^ 3) (ball 0 R) volume := by
    intro R hR
    simpa [Real.rpow_natCast] using integrableOn_rpow_ball_of_superSol ha hR hu
  have hu3_meas : AEStronglyMeasurable (fun y ↦ (u y) ^ 3) volume := by
    simpa [Real.rpow_natCast] using aestronglyMeasurable_rpow_const hu.1 3
  have hu3_nn : ∀ᵐ y ∂volume, 0 ≤ (u y) ^ 3 :=
    hu.2.1.mono fun y hy ↦ pow_nonneg hy.le 3
  have hvol1 : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ENNReal.toReal_pos (isOpen_ball.measure_pos volume
      (Metric.nonempty_ball.mpr zero_lt_one)).ne' measure_ball_lt_top.ne
  let R₀ := max 1 a
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let κ₂ := (1 - Real.exp (-2)) / 2
  have hκ₂ : 0 < κ₂ := div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))) two_pos
  let C_cub := c ^ 3 * κ₂ ^ 3 * volume.real (ball (0 : EuclideanSpace ℝ (Fin 3)) 1)
  have hC_cub : 0 < C_cub := by positivity
  have h_ball_le : ∀ R : ℝ, R₀ ≤ R →
      ∫ y in ball (0 : EuclideanSpace ℝ (Fin 3)) R, (u y) ^ 3 ≤ max 1 C_cub⁻¹ := by
    intro R hR
    have hR_pos : 0 < R := hR₀_pos.trans_le hR
    have hRa : a ≤ R := (le_max_right 1 a).trans hR
    let IR := ∫ y in ball (0 : EuclideanSpace ℝ (Fin 3)) R, (u y) ^ 3
    have hIR_pos : 0 < IR := by
      simpa [IR, Real.rpow_natCast] using setIntegral_rpow_ball_pos ha hR_pos hu
    have hpt : ∀ᵐ x ∂(volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 3)) R)),
        (c * κ₂ * R⁻¹ * IR) ^ 3 ≤ (u x) ^ 3 := by
      filter_upwards [ae_restrict_mem measurableSet_ball,
        ae_restrict_of_ae hu.2.2.1, ae_restrict_of_ae hu.2.2.2] with x hx hx_int hx_ineq
      have hxR : ‖x‖ < R := by simpa [mem_ball, dist_zero_right] using hx
      have hsub_int : IntegrableOn (fun y ↦ (κ₂ * R⁻¹) * (u y) ^ 3) (ball 0 R) volume :=
        (hint_ball R hR_pos).const_mul (κ₂ * R⁻¹)
      have hsub_le : ∀ᵐ y ∂(volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 3)) R)),
          (κ₂ * R⁻¹) * (u y) ^ 3 ≤ coulombKernel a (x - y) * (u y) ^ (3 : ℝ) := by
        filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae hu.2.1]
          with y hy hy_pos
        have hyR : ‖y‖ < R := by simpa [mem_ball, dist_zero_right] using hy
        have hxy : ‖x - y‖ ≤ 2 * R := by linarith [norm_sub_le x y]
        have hK1 := coulombKernel_ge_of_norm_le ha (by positivity) hxy
        have hK2 : κ₂ * R⁻¹ ≤ (1 - Real.exp (-(2 * R) / a)) / (2 * R) := by
          have hexp : Real.exp (-(2 * R) / a) ≤ Real.exp (-2) := by
            refine Real.exp_le_exp.mpr ?_
            rw [div_le_iff₀ ha]
            linarith
          calc κ₂ * R⁻¹ = (1 - Real.exp (-2)) / (2 * R) := by
                dsimp only [κ₂]; field_simp [hR_pos.ne']
            _ ≤ (1 - Real.exp (-(2 * R) / a)) / (2 * R) :=
                div_le_div_of_nonneg_right (sub_le_sub_left hexp 1) (by positivity)
        have hrpow3 : (u y) ^ (3 : ℝ) = (u y) ^ 3 := by
          rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        rw [hrpow3]
        exact mul_le_mul_of_nonneg_right (hK2.trans hK1) (pow_nonneg hy_pos.le 3)
      have hux := le_of_isScaledIntegralSuperSolAE_subset ha hc hu hx_int hx_ineq hsub_int hsub_le
      rw [integral_const_mul] at hux
      have hlin : c * κ₂ * R⁻¹ * IR ≤ u x := by
        simpa [IR, mul_assoc] using hux
      exact pow_le_pow_left₀ (by positivity) hlin 3
    have hint_const :
        IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (c * κ₂ * R⁻¹ * IR) ^ 3)
          (ball (0 : EuclideanSpace ℝ (Fin 3)) R) volume :=
      integrableOn_const (hs := measure_ball_lt_top.ne)
    have hint_ineq := setIntegral_mono_ae_restrict hint_const (hint_ball R hR_pos) hpt
    rw [setIntegral_const, smul_eq_mul,
      Measure.addHaar_real_ball_of_pos volume (0 : EuclideanSpace ℝ (Fin 3)) hR_pos,
      finrank_euclideanSpace_fin] at hint_ineq
    have hcub : C_cub * IR ^ 3 ≤ IR := by
      have hid : (c * κ₂ * R⁻¹ * IR) ^ 3 *
          (R ^ 3 * volume.real (ball (0 : EuclideanSpace ℝ (Fin 3)) 1)) = C_cub * IR ^ 3 := by
        dsimp only [C_cub]
        field_simp [hR_pos.ne']
      linarith
    by_contra! hgt
    have hgt1 : 1 < IR := (le_max_left 1 C_cub⁻¹).trans_lt hgt
    have hgtC : C_cub⁻¹ < IR := (le_max_right 1 C_cub⁻¹).trans_lt hgt
    have hsq : IR < IR ^ 2 := by nlinarith
    have hmul : 1 < C_cub * IR ^ 2 := by
      calc (1 : ℝ) = C_cub * C_cub⁻¹ := (mul_inv_cancel₀ hC_cub.ne').symm
        _ < C_cub * IR ^ 2 := mul_lt_mul_of_pos_left (hgtC.trans hsq) hC_cub
    nlinarith
  have hint3 : Integrable (fun y : EuclideanSpace ℝ (Fin 3) ↦ (u y) ^ 3) volume := by
    let Rn : ℕ → ℝ := fun n ↦ R₀ + (n : ℝ)
    have hRn_pos : ∀ n : ℕ, 0 < Rn n := fun n ↦ by dsimp only [Rn]; positivity
    have hRn_mono : Monotone fun n : ℕ ↦ ball (0 : EuclideanSpace ℝ (Fin 3)) (Rn n) :=
      fun m n hmn ↦ ball_subset_ball (by dsimp only [Rn]; gcongr)
    have hRn_union : (⋃ n : ℕ, ball (0 : EuclideanSpace ℝ (Fin 3)) (Rn n)) = univ := by
      ext y
      simp only [mem_iUnion, mem_ball, dist_zero_right, mem_univ, iff_true]
      obtain ⟨n, hn⟩ := exists_nat_gt ‖y‖
      exact ⟨n, by dsimp only [Rn]; linarith⟩
    let F : ℕ → EuclideanSpace ℝ (Fin 3) → ℝ≥0∞ :=
      fun n ↦ (ball (0 : EuclideanSpace ℝ (Fin 3)) (Rn n)).indicator
        (fun y ↦ ENNReal.ofReal ((u y) ^ 3))
    have hF_meas : ∀ n : ℕ, AEMeasurable (F n) volume := fun n ↦
      ((ENNReal.continuous_ofReal.measurable.comp_aemeasurable hu3_meas.aemeasurable).indicator
        measurableSet_ball)
    have hF_mono : ∀ᵐ y ∂volume, Monotone (fun n ↦ F n y) := by
      refine ae_of_all _ fun y m n hmn ↦ ?_
      by_cases hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) (Rn m)
      · dsimp only [F]; rw [indicator_of_mem hy, indicator_of_mem (hRn_mono hmn hy)]
      · dsimp only [F]; rw [indicator_of_notMem hy]
        exact zero_le
    have hsup_eq : (fun y ↦ ⨆ n : ℕ, F n y) = fun y ↦ ENNReal.ofReal ((u y) ^ 3) := by
      ext y
      have hy_mem : y ∈ ⋃ n : ℕ, ball (0 : EuclideanSpace ℝ (Fin 3)) (Rn n) := by
        rw [hRn_union]; exact mem_univ y
      obtain ⟨n₀, hn₀⟩ := mem_iUnion.mp hy_mem
      refine le_antisymm (iSup_le fun n ↦ ?_) ?_
      · by_cases hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) (Rn n)
        · dsimp only [F]; rw [indicator_of_mem hy]
        · dsimp only [F]; rw [indicator_of_notMem hy]; exact zero_le
      · exact le_iSup_of_le n₀ (by dsimp only [F]; rw [indicator_of_mem hn₀])
    have hlin := lintegral_iSup' hF_meas hF_mono
    rw [hsup_eq] at hlin
    have hbound_top : ∫⁻ y, ENNReal.ofReal ((u y) ^ 3) ≤ ENNReal.ofReal (max 1 C_cub⁻¹) := by
      rw [hlin]
      refine iSup_le fun n ↦ ?_
      have hset : ∫⁻ y, F n y = ∫⁻ y in ball (0 : EuclideanSpace ℝ (Fin 3)) (Rn n),
          ENNReal.ofReal ((u y) ^ 3) := lintegral_indicator measurableSet_ball _
      rw [hset, ← ofReal_integral_eq_lintegral_ofReal (hint_ball (Rn n) (hRn_pos n))
        (ae_restrict_of_ae hu3_nn)]
      exact ENNReal.ofReal_le_ofReal (h_ball_le (Rn n) (by dsimp only [Rn]; linarith))
    have hfin : HasFiniteIntegral (fun y : EuclideanSpace ℝ (Fin 3) ↦ (u y) ^ 3) volume := by
      have hae : (fun y ↦ (‖(u y) ^ 3‖ₑ : ℝ≥0∞)) =ᵐ[volume] fun y ↦ ENNReal.ofReal ((u y) ^ 3) := by
        filter_upwards [hu3_nn] with y hy
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hy]
      rw [HasFiniteIntegral, lintegral_congr_ae hae]
      exact hbound_top.trans_lt ENNReal.ofReal_lt_top
    exact ⟨hu3_meas, hfin⟩
  let κ₃ := (1 - Real.exp (-1 / 6)) / 2
  have hκ₃ : 0 < κ₃ := div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))) two_pos
  let C_ann := c ^ 3 * κ₃ ^ 3 * ((7 / 8 : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin 3)) 1))
  have hC_ann : 0 < C_ann := by positivity
  have h_ann_ineq : ∀ R : ℝ, R₀ ≤ R →
      C_ann * (∫ y in ball (0 : EuclideanSpace ℝ (Fin 3)) (R / 3), (u y) ^ 3) ^ 3 ≤
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) R \
          ball (0 : EuclideanSpace ℝ (Fin 3)) (R / 2), (u x) ^ 3 := by
    intro R hR
    have hR_pos : 0 < R := hR₀_pos.trans_le hR
    have hRa : a ≤ R := (le_max_right 1 a).trans hR
    let AR := ball (0 : EuclideanSpace ℝ (Fin 3)) R \ ball (0 : EuclideanSpace ℝ (Fin 3)) (R / 2)
    have hAR_meas : MeasurableSet AR := measurableSet_ball.diff measurableSet_ball
    let IR3 := ∫ y in ball (0 : EuclideanSpace ℝ (Fin 3)) (R / 3), (u y) ^ 3
    have hIR3_pos : 0 < IR3 := by
      simpa [IR3, Real.rpow_natCast] using setIntegral_rpow_ball_pos ha (by positivity) hu
    have hpt : ∀ᵐ x ∂(volume.restrict AR),
        (c * κ₃ * R⁻¹ * IR3) ^ 3 ≤ (u x) ^ 3 := by
      filter_upwards [ae_restrict_mem hAR_meas,
        ae_restrict_of_ae hu.2.2.1, ae_restrict_of_ae hu.2.2.2] with x hx hx_int hx_ineq
      have hx_lt : ‖x‖ < R := by simpa [AR, mem_ball, dist_zero_right] using hx.1
      have hx_ge : R / 2 ≤ ‖x‖ := by
        simpa [AR, mem_ball, dist_zero_right, not_lt] using hx.2
      have hsub_int : IntegrableOn (fun y ↦ (κ₃ * R⁻¹) * (u y) ^ 3) (ball 0 (R / 3)) volume :=
        (hint_ball (R / 3) (by positivity)).const_mul (κ₃ * R⁻¹)
      have hsub_le : ∀ᵐ y ∂(volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 3)) (R / 3))),
          (κ₃ * R⁻¹) * (u y) ^ 3 ≤ coulombKernel a (x - y) * (u y) ^ (3 : ℝ) := by
        filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae hu.2.1]
          with y hy hy_pos
        have hyR : ‖y‖ < R / 3 := by simpa [mem_ball, dist_zero_right] using hy
        have hz1 : R / 6 ≤ ‖x - y‖ := by linarith [norm_sub_norm_le x y]
        have hz2 : ‖x - y‖ ≤ 2 * R := by linarith [norm_sub_le x y]
        have hK1 := coulombKernel_ge_of_mem_Icc ha (by positivity : 0 < R / 6) hz1 hz2
        have hK2 : κ₃ * R⁻¹ ≤ (1 - Real.exp (-(R / 6) / a)) / (2 * R) := by
          have hexp : Real.exp (-(R / 6) / a) ≤ Real.exp (-1 / 6) := by
            refine Real.exp_le_exp.mpr ?_
            rw [div_le_div_iff₀ ha (by norm_num : (0 : ℝ) < 6)]
            linarith
          calc κ₃ * R⁻¹ = (1 - Real.exp (-1 / 6)) / (2 * R) := by
                dsimp only [κ₃]; field_simp [hR_pos.ne']
            _ ≤ (1 - Real.exp (-(R / 6) / a)) / (2 * R) :=
                div_le_div_of_nonneg_right (sub_le_sub_left hexp 1) (by positivity)
        have hrpow3 : (u y) ^ (3 : ℝ) = (u y) ^ 3 := by
          rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        rw [hrpow3]
        exact mul_le_mul_of_nonneg_right (hK2.trans hK1) (pow_nonneg hy_pos.le 3)
      have hux := le_of_isScaledIntegralSuperSolAE_subset ha hc hu hx_int hx_ineq hsub_int hsub_le
      rw [integral_const_mul] at hux
      have hlin : c * κ₃ * R⁻¹ * IR3 ≤ u x := by
        simpa [IR3, mul_assoc] using hux
      exact pow_le_pow_left₀ (by positivity) hlin 3
    have hAR_fin : volume AR < ⊤ := (measure_mono sdiff_subset).trans_lt measure_ball_lt_top
    have hint_const : IntegrableOn (fun _ ↦ (c * κ₃ * R⁻¹ * IR3) ^ 3) AR volume :=
      integrableOn_const (hs := hAR_fin.ne)
    have hAR_int : IntegrableOn (fun x ↦ (u x) ^ 3) AR volume :=
      (hint_ball R hR_pos).mono_set sdiff_subset
    have hint_ineq := setIntegral_mono_ae_restrict hint_const hAR_int hpt
    have hsub : ball (0 : EuclideanSpace ℝ (Fin 3)) (R / 2) ⊆ ball 0 R :=
      ball_subset_ball (by linarith)
    dsimp only [AR] at hint_ineq
    have hhalf := Measure.addHaar_real_ball_of_pos volume (0 : EuclideanSpace ℝ (Fin 3))
      (half_pos hR_pos)
    rw [finrank_euclideanSpace_fin] at hhalf
    rw [setIntegral_const, smul_eq_mul,
      measureReal_sdiff hsub measurableSet_ball measure_ball_lt_top.ne,
      Measure.addHaar_real_ball_of_pos volume (0 : EuclideanSpace ℝ (Fin 3)) hR_pos,
      finrank_euclideanSpace_fin, hhalf] at hint_ineq
    have hid : (c * κ₃ * R⁻¹ * IR3) ^ 3 *
        (R ^ 3 * volume.real (ball (0 : EuclideanSpace ℝ (Fin 3)) 1) -
          (R / 2) ^ 3 * volume.real (ball (0 : EuclideanSpace ℝ (Fin 3)) 1)) =
        C_ann * IR3 ^ 3 := by
      dsimp only [C_ann]
      field_simp [hR_pos.ne']
      ring
    linarith
  let S : ℕ → Set (EuclideanSpace ℝ (Fin 3)) :=
    fun n ↦ (closedBall (0 : EuclideanSpace ℝ (Fin 3)) (R₀ + (n : ℝ)))ᶜ
  have hS_meas : ∀ n : ℕ, MeasurableSet (S n) := fun _ ↦ measurableSet_closedBall.compl
  have hS_anti : Antitone S := fun m n hmn ↦
    compl_subset_compl.mpr (closedBall_subset_closedBall (by gcongr))
  have hS_inter : (⋂ n : ℕ, S n) = ∅ := by
    ext y
    simp only [mem_iInter, S, mem_compl_iff, mem_closedBall, dist_zero_right, not_le,
      mem_empty_iff_false, iff_false, not_forall, not_lt]
    obtain ⟨n, hn⟩ := exists_nat_gt ‖y‖
    exact ⟨n, by linarith⟩
  have htend : Tendsto (fun n : ℕ ↦ ∫ y in S n, (u y) ^ 3) atTop (𝓝 0) := by
    simpa [hS_inter] using
      tendsto_setIntegral_of_antitone hS_meas hS_anti ⟨0, hint3.integrableOn⟩
  let I₀ := ∫ y in ball (0 : EuclideanSpace ℝ (Fin 3)) R₀, (u y) ^ 3
  have hI₀_pos : 0 < I₀ := by
    simpa [I₀, Real.rpow_natCast] using setIntegral_rpow_ball_pos ha hR₀_pos hu
  have hlow : ∀ n : ℕ, C_ann * I₀ ^ 3 ≤ ∫ y in S n, (u y) ^ 3 := by
    intro n
    let Rn : ℝ := 3 * (R₀ + (n : ℝ))
    have hRn_ge : R₀ ≤ Rn := by dsimp only [Rn]; linarith
    have hsub_ball : ball (0 : EuclideanSpace ℝ (Fin 3)) R₀ ⊆ ball 0 (Rn / 3) :=
      ball_subset_ball (by
        have hdiv : Rn / 3 = R₀ + (n : ℝ) := by dsimp only [Rn]; ring
        linarith)
    have hI_le : I₀ ≤ ∫ y in ball (0 : EuclideanSpace ℝ (Fin 3)) (Rn / 3), (u y) ^ 3 :=
      setIntegral_mono_set (hint_ball (Rn / 3) (by dsimp only [Rn]; positivity))
        (ae_restrict_of_ae hu3_nn) hsub_ball.eventuallySubset
    have hsub_ann :
        ball (0 : EuclideanSpace ℝ (Fin 3)) Rn \ ball 0 (Rn / 2) ⊆ S n := by
      intro x hx
      simp only [S, mem_compl_iff, mem_closedBall, dist_zero_right, not_le]
      have hx_ge : Rn / 2 ≤ ‖x‖ := by simpa [mem_ball, dist_zero_right, not_lt] using hx.2
      dsimp only [Rn] at hx_ge
      linarith
    have hS_le :
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) Rn \ ball 0 (Rn / 2), (u x) ^ 3 ≤
          ∫ y in S n, (u y) ^ 3 :=
      setIntegral_mono_set hint3.integrableOn (ae_restrict_of_ae hu3_nn) hsub_ann.eventuallySubset
    calc C_ann * I₀ ^ 3
        ≤ C_ann * (∫ y in ball (0 : EuclideanSpace ℝ (Fin 3)) (Rn / 3), (u y) ^ 3) ^ 3 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hI₀_pos.le hI_le 3) hC_ann.le
      _ ≤ ∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) Rn \ ball 0 (Rn / 2), (u x) ^ 3 :=
            h_ann_ineq Rn hRn_ge
      _ ≤ ∫ y in S n, (u y) ^ 3 := hS_le
  have hle0 : C_ann * I₀ ^ 3 ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds htend hlow
  linarith [show 0 < C_ann * I₀ ^ 3 by positivity]

/-- Nonexistence of almost-everywhere positive supersolutions of the scaled modified Coulomb
integral equation $u(x) \ge c \int_{\mathbb{R}^3} \mathcal{K}_a(x - y) u(y)^q \, dy$ for any
$a > 0$, $c > 0$, and $0 < q \le 3$. -/
theorem tha1_scaled_ae {a c q : ℝ} (ha : 0 < a) (hc : 0 < c) (hq0 : 0 < q) (hq3 : q ≤ 3)
    {u : EuclideanSpace ℝ (Fin 3) → ℝ} (hu : IsScaledIntegralSuperSolAE a c q u) : False := by
  rcases le_or_gt q 2 with hq2 | hq2
  · exact tha1_case_le_two ha hc hq0 hq2 hu
  · rcases hq3.lt_or_eq with hq3' | rfl
    · exact tha1_case_two_to_three ha hc hq2 hq3' hu
    · exact tha1_case_three ha hc hu

/-- Nonexistence of locally bounded almost-everywhere positive supersolutions of the modified
Coulomb integral equation when $0 < q \le 3$. -/
theorem tha1 {a q : ℝ} (ha : 0 < a) (hq0 : 0 < q) (hq3 : q ≤ 3)
    {u : EuclideanSpace ℝ (Fin 3) → ℝ} (_hu_loc : LocallyBoundedAE u)
    (hu : IsIntegralSuperSolAE a q u) : False :=
  tha1_scaled_ae ha zero_lt_one hq0 hq3 hu.toScaled

/-- Nonexistence of locally bounded pointwise positive supersolutions of the modified Coulomb
integral equation when $0 < q \le 3$. -/
theorem tha1_pointwise {a q : ℝ} (ha : 0 < a) (hq0 : 0 < q) (hq3 : q ≤ 3)
    {u : EuclideanSpace ℝ (Fin 3) → ℝ} (hu_loc : LocallyBoundedAE u)
    (hu : IsIntegralSuperSol a q u) : False :=
  tha1 ha hq0 hq3 hu_loc hu.toAE

end Nonexistence

end Papers.arxiv_2607_05919

end
