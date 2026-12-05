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
public import Papers.arxiv_2607_05919.Defs
public import Papers.arxiv_2607_05919.SuperSolutions

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Radial Supersolutions and Sharp Existence Threshold for `arXiv:2607.05919`

This module formalizes the existence half of Section 3 (`20236.tex:1006-1130`) and the resulting
existence-nonexistence threshold of Theorem `\ref{th1}`(i) (`20236.tex:325-326`) of Tiantian Zhou
and Yutian Lei, *"Distribution solutions of a static dispersion Schrödinger equation"*
(`arXiv:2607.05919`):

- `radialSuperSolProfile`: the radial decay profile $u_1(x) = (1 + \|x\|^2)^{-\theta}$ on
  $\mathbb{R}^3$.
- `exists_coulombConv_radialSuperSolProfile_le`: uniform ratio estimate
  $\int_{\mathbb{R}^3} \mathcal{K}_a(x - y) u_1(y)^q \, dy \le C u_1(x)$ for $q > 3$ and every
  $\theta \in [(q - 1)^{-1}, 1 / 2]$.
- `tha2_fast_scaled` and `tha2_slow_scaled`: repaired scaled versions of Theorem `\ref{tha2}`
  giving positive, locally bounded, radially decreasing pointwise supersolutions of `\eqref{A1}`
  with fast decay rate $1$ ($\theta = 1 / 2$) and slow decay rate $2 / (q - 1)$
  ($\theta = 1 / (q - 1)$).
- `tha2_fast_literal_false` and `tha2_slow_literal_false`: disproofs of the literal unscaled
  statement of Theorem `\ref{tha2}` (without the positive prefactor $c > 0$ constructed in the
  proof at `20236.tex:1092-1124`) at $a = 1 / 100$ and $q = 4$.
- `th1_i` and `th1_i_ae`: the sharp Liouville existence threshold for locally bounded positive
  supersolutions of `\eqref{A1}`, holding if and only if $q > 3$.

## Source correspondence

- Equation `\eqref{f1}` (`20236.tex:1024-1026`): `radialSuperSolProfile`.
- Theorem `\ref{tha2}` (`20236.tex:1006-1013`, proof `20236.tex:1022-1127`):
  `exists_coulombConv_radialSuperSolProfile_le`, `tha2_fast_scaled`, `tha2_slow_scaled`,
  `tha2_fast_literal_false`, `tha2_slow_literal_false`.
- Theorem `\ref{th1}`(i) (`20236.tex:325-326`): `th1_i`, `th1_i_ae`.

## Formalization Notes

See `README.md#formalization-notes` for the omitted positive prefactor in the statement of
Theorem `\ref{tha2}` (`20236.tex:1006-1013`), which is constructed during its own proof
(`20236.tex:1092-1124`).
-/

public section

noncomputable section

namespace Papers.arxiv_2607_05919

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal

/-! ### Radial Decay Profile -/

section Profile

/-- The radial profile $u_1(x) = (1 + \|x\|^2)^{-\theta}$ on $\mathbb{R}^3$. -/
def radialSuperSolProfile (θ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 + ‖x‖ ^ 2) ^ (-θ)

theorem radialSuperSolProfile_def (θ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    radialSuperSolProfile θ x = (1 + ‖x‖ ^ 2) ^ (-θ) := by
  rw [radialSuperSolProfile]

@[simp]
theorem radialSuperSolProfile_zero (θ : ℝ) : radialSuperSolProfile θ 0 = 1 := by
  simp [radialSuperSolProfile_def]

theorem radialSuperSolProfile_eq_div (θ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    radialSuperSolProfile θ x = 1 / (1 + ‖x‖ ^ 2) ^ θ := by
  rw [radialSuperSolProfile_def, Real.rpow_neg (by positivity), one_div]

theorem radialSuperSolProfile_pos (θ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    0 < radialSuperSolProfile θ x := by
  rw [radialSuperSolProfile_def]
  positivity

theorem radialSuperSolProfile_nonneg (θ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ radialSuperSolProfile θ x :=
  (radialSuperSolProfile_pos θ x).le

theorem radialSuperSolProfile_le_one {θ : ℝ} (hθ : 0 ≤ θ) (x : EuclideanSpace ℝ (Fin 3)) :
    radialSuperSolProfile θ x ≤ 1 := by
  rw [radialSuperSolProfile_eq_div]
  refine div_le_one_of_le₀ ?_ (by positivity)
  exact Real.one_le_rpow (by linarith [sq_nonneg ‖x‖]) hθ

theorem continuous_radialSuperSolProfile (θ : ℝ) : Continuous (radialSuperSolProfile θ) := by
  have heq : radialSuperSolProfile θ = fun x ↦ (1 + ‖x‖ ^ 2) ^ (-θ) := by
    funext x
    exact radialSuperSolProfile_def θ x
  rw [heq]
  refine Continuous.rpow_const (by fun_prop) fun x ↦ Or.inl ?_
  positivity

theorem locallyBoundedAE_radialSuperSolProfile {θ : ℝ} (hθ : 0 ≤ θ) :
    LocallyBoundedAE (radialSuperSolProfile θ) := by
  refine LocallyBoundedAE.mk' fun R _ ↦ ⟨1, Filter.Eventually.of_forall fun x _ ↦ ?_⟩
  rw [Real.norm_of_nonneg (radialSuperSolProfile_nonneg θ x)]
  exact radialSuperSolProfile_le_one hθ x

theorem isRadialDecreasingAbout_radialSuperSolProfile {θ : ℝ} (hθ : 0 ≤ θ) :
    IsRadialDecreasingAbout 0 (radialSuperSolProfile θ) := by
  refine IsRadialDecreasingAbout.mk' ?_ ?_
  · intro x y hxy
    simp only [sub_zero] at hxy
    simp only [radialSuperSolProfile_def, hxy]
  · intro x y hxy
    simp only [sub_zero] at hxy
    rw [radialSuperSolProfile_eq_div, radialSuperSolProfile_eq_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    refine Real.rpow_le_rpow (by positivity) ?_ hθ
    gcongr

end Profile

/-! ### Exterior Norm-Power Integrals and Convolution Helpers -/

section Helpers

private lemma integral_norm_rpow_compl_closedBall {s R : ℝ} (hs : s < -3) (hR : 0 < R) :
    ∫ y : EuclideanSpace ℝ (Fin 3) in (closedBall 0 R)ᶜ, ‖y‖ ^ s =
      3 * volume.real (ball (0 : EuclideanSpace ℝ (Fin 3)) 1) * (R ^ (3 + s) / (-(3 + s))) := by
  let f : ℝ → ℝ := (Ioi R).indicator (fun r ↦ r ^ s)
  have hnorm : (fun y : EuclideanSpace ℝ (Fin 3) ↦ f ‖y‖) =
      (closedBall (0 : EuclideanSpace ℝ (Fin 3)) R)ᶜ.indicator (fun y ↦ ‖y‖ ^ s) := by
    funext y
    simp [f, Set.indicator, mem_closedBall, not_le]
  have hconv : ∫ y : EuclideanSpace ℝ (Fin 3) in (closedBall 0 R)ᶜ, ‖y‖ ^ s =
      ∫ y : EuclideanSpace ℝ (Fin 3), f ‖y‖ := by
    rw [← integral_indicator isClosed_closedBall.measurableSet.compl, hnorm]
  have hrad := integral_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin 3))) f
  rw [finrank_euclideanSpace_fin] at hrad
  have heq : EqOn (fun r : ℝ ↦ r ^ (3 - 1) • f r)
      ((Ioi R).indicator (fun r ↦ r ^ (2 + s))) (Ioi 0) := by
    intro r hr
    simp only [mem_Ioi] at hr
    by_cases h : R < r
    · have hm : r ∈ Ioi R := h
      simp only [f, indicator_of_mem hm, smul_eq_mul]
      rw [show (3 - 1 : ℕ) = 2 by norm_num, ← Real.rpow_natCast r 2, Nat.cast_ofNat,
        ← Real.rpow_add hr]
    · simp [f, h]
  have hint_rad : ∫ r in Ioi (0 : ℝ), r ^ (3 - 1) • f r = R ^ (3 + s) / (-(3 + s)) := by
    rw [setIntegral_congr_fun measurableSet_Ioi heq, setIntegral_indicator measurableSet_Ioi,
      inter_eq_right.mpr (Ioi_subset_Ioi hR.le),
      integral_Ioi_rpow_of_lt (by linarith : 2 + s < -1) hR]
    have h1 : (2 + s) + 1 = 3 + s := by ring
    rw [h1, neg_div, div_neg]
  rw [hconv, hrad, hint_rad]
  simp only [nsmul_eq_mul, smul_eq_mul]
  ring

private lemma radialSuperSolProfile_rpow (θ q : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    (radialSuperSolProfile θ y) ^ q = (1 + ‖y‖ ^ 2) ^ (-(q * θ)) := by
  rw [radialSuperSolProfile_def, ← Real.rpow_mul (by positivity)]
  congr 1
  ring

private lemma one_add_norm_sq_rpow_neg_le_norm_rpow {α : ℝ} (hα : 0 ≤ α)
    {y : EuclideanSpace ℝ (Fin 3)} (hy : y ≠ 0) :
    (1 + ‖y‖ ^ 2) ^ (-α) ≤ ‖y‖ ^ (-(2 * α)) := by
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have h1 : ‖y‖ ^ 2 ≤ 1 + ‖y‖ ^ 2 := by linarith
  calc (1 + ‖y‖ ^ 2) ^ (-α)
      ≤ (‖y‖ ^ 2) ^ (-α) := Real.rpow_le_rpow_of_nonpos (by positivity) h1 (neg_nonpos.mpr hα)
    _ = ‖y‖ ^ (-(2 * α)) := by
        rw [← Real.rpow_natCast ‖y‖ 2, ← Real.rpow_mul hy_pos.le]
        congr 1
        push_cast
        ring

private lemma volume_real_unitBall_pos :
    0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  rw [Measure.real, ENNReal.toReal_pos_iff]
  exact ⟨measure_ball_pos volume 0 one_pos, measure_ball_lt_top⟩

private lemma coulombKernel_le_two_inv_of_norm_lt_half {a : ℝ} (ha : 0 < a)
    {x y : EuclideanSpace ℝ (Fin 3)} (hx : 0 < ‖x‖) (hy : ‖y‖ < ‖x‖ / 2) :
    coulombKernel a (x - y) ≤ 2 * ‖x‖⁻¹ := by
  have hxy_ge : ‖x‖ / 2 ≤ ‖x - y‖ := by linarith [norm_sub_norm_le x y]
  have hxy_pos : 0 < ‖x - y‖ := by linarith
  calc coulombKernel a (x - y) ≤ ‖x - y‖⁻¹ :=
        coulombKernel_le_inv_norm ha (norm_pos_iff.mp hxy_pos)
    _ ≤ (‖x‖ / 2)⁻¹ := inv_anti₀ (by positivity) hxy_ge
    _ = 2 * ‖x‖⁻¹ := by field_simp [hx.ne']

private lemma coulombKernel_mul_profile_le_two_norm_rpow {a q θ : ℝ} (ha : 0 < a)
    (hqt : 0 ≤ q * θ) {x y : EuclideanSpace ℝ (Fin 3)} (hy_pos : 0 < ‖y‖)
    (hxy : 2 * ‖x‖ < ‖y‖) :
    coulombKernel a (x - y) * (radialSuperSolProfile θ y) ^ q ≤
      2 * ‖y‖ ^ (-(1 + 2 * (q * θ))) := by
  have hy_ne : y ≠ 0 := norm_pos_iff.mp hy_pos
  have hxy_ge : ‖y‖ / 2 ≤ ‖x - y‖ := by
    have htri : ‖y‖ - ‖x‖ ≤ ‖x - y‖ := by
      rw [norm_sub_rev]
      exact norm_sub_norm_le y x
    linarith
  have hxy_pos : 0 < ‖x - y‖ := by linarith
  have hK : coulombKernel a (x - y) ≤ 2 * ‖y‖⁻¹ := by
    calc coulombKernel a (x - y) ≤ ‖x - y‖⁻¹ :=
          coulombKernel_le_inv_norm ha (norm_pos_iff.mp hxy_pos)
      _ ≤ (‖y‖ / 2)⁻¹ := inv_anti₀ (by positivity) hxy_ge
      _ = 2 * ‖y‖⁻¹ := by field_simp [hy_pos.ne']
  have hu : (radialSuperSolProfile θ y) ^ q ≤ ‖y‖ ^ (-(2 * (q * θ))) := by
    rw [radialSuperSolProfile_rpow]
    exact one_add_norm_sq_rpow_neg_le_norm_rpow hqt hy_ne
  calc coulombKernel a (x - y) * (radialSuperSolProfile θ y) ^ q
      ≤ (2 * ‖y‖⁻¹) * ‖y‖ ^ (-(2 * (q * θ))) :=
        mul_le_mul hK hu (Real.rpow_nonneg (radialSuperSolProfile_nonneg _ _) _) (by positivity)
    _ = 2 * ‖y‖ ^ (-(1 + 2 * (q * θ))) := by
        rw [mul_assoc, ← Real.rpow_neg_one ‖y‖, ← Real.rpow_add hy_pos]
        congr 2
        ring

private lemma integral_le_three_regions {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : Integrable f volume) (hf_nn : ∀ y, 0 ≤ f y)
    {S₁ S₂ S₃ : Set (EuclideanSpace ℝ (Fin 3))}
    (hS₁ : MeasurableSet S₁) (hS₂ : MeasurableSet S₂) (hS₃ : MeasurableSet S₃)
    (hcov : ∀ y, y ∈ S₁ ∨ y ∈ S₂ ∨ y ∈ S₃) :
    ∫ y, f y ≤ (∫ y in S₁, f y) + (∫ y in S₂, f y) + (∫ y in S₃, f y) := by
  have h1 : Integrable (S₁.indicator f) volume := hf.indicator hS₁
  have h2 : Integrable (S₂.indicator f) volume := hf.indicator hS₂
  have h3 : Integrable (S₃.indicator f) volume := hf.indicator hS₃
  have hpt : ∀ y, f y ≤ S₁.indicator f y + S₂.indicator f y + S₃.indicator f y := fun y ↦ by
    have hi1 : 0 ≤ S₁.indicator f y := Set.indicator_nonneg (fun _ _ ↦ hf_nn _) y
    have hi2 : 0 ≤ S₂.indicator f y := Set.indicator_nonneg (fun _ _ ↦ hf_nn _) y
    have hi3 : 0 ≤ S₃.indicator f y := Set.indicator_nonneg (fun _ _ ↦ hf_nn _) y
    rcases hcov y with h | h | h
    · rw [Set.indicator_of_mem h]; linarith
    · rw [Set.indicator_of_mem h]; linarith
    · rw [Set.indicator_of_mem h]; linarith
  calc ∫ y, f y
      ≤ ∫ y, (S₁.indicator f y + S₂.indicator f y + S₃.indicator f y) :=
        integral_mono hf ((h1.add h2).add h3) hpt
    _ = (∫ y, (S₁.indicator f y + S₂.indicator f y)) + ∫ y, S₃.indicator f y :=
        integral_add (h1.add h2) h3
    _ = (∫ y, S₁.indicator f y) + (∫ y, S₂.indicator f y) + ∫ y, S₃.indicator f y := by
        rw [integral_add h1 h2]
    _ = (∫ y in S₁, f y) + (∫ y in S₂, f y) + (∫ y in S₃, f y) := by
        rw [integral_indicator hS₁, integral_indicator hS₂, integral_indicator hS₃]

private lemma integrable_coulombKernel_mul_profile_rpow {a q θ : ℝ} (ha : 0 < a)
    (hqt : 1 < q * θ) (x : EuclideanSpace ℝ (Fin 3)) :
    Integrable (fun y ↦ coulombKernel a (x - y) * (radialSuperSolProfile θ y) ^ q) volume := by
  let R : ℝ := max 2 (2 * ‖x‖)
  have hR_pos : 0 < R := lt_of_lt_of_le two_pos (le_max_left _ _)
  have hcont : Continuous
      (fun y : EuclideanSpace ℝ (Fin 3) ↦
        coulombKernel a (x - y) * (radialSuperSolProfile θ y) ^ q) := by
    have h1 : Continuous (fun y : EuclideanSpace ℝ (Fin 3) ↦ coulombKernel a (x - y)) :=
      (continuous_coulombKernel ha).comp (continuous_const.sub continuous_id)
    have h2 : Continuous (fun y : EuclideanSpace ℝ (Fin 3) ↦ (radialSuperSolProfile θ y) ^ q) :=
      (continuous_radialSuperSolProfile θ).rpow_const fun y ↦
        Or.inl (radialSuperSolProfile_pos θ y).ne'
    exact h1.mul h2
  have hint_in : IntegrableOn
      (fun y ↦ coulombKernel a (x - y) * (radialSuperSolProfile θ y) ^ q)
      (closedBall 0 R) volume :=
    hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)
  have hdom : IntegrableOn
      (fun y : EuclideanSpace ℝ (Fin 3) ↦ (2 : ℝ) * ‖y‖ ^ (-(1 + 2 * (q * θ))))
      (closedBall 0 R)ᶜ volume := by
    have hbase : IntegrableOn (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖ ^ (-(1 + 2 * (q * θ))))
        (closedBall 0 R)ᶜ volume := by
      rw [TauCeti.integrableOn_norm_rpow_compl_closedBall_iff hR_pos, finrank_euclideanSpace_fin]
      push_cast
      linarith
    exact hbase.const_mul 2
  have hint_out : IntegrableOn
      (fun y ↦ coulombKernel a (x - y) * (radialSuperSolProfile θ y) ^ q)
      (closedBall 0 R)ᶜ volume := by
    refine hdom.mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet.compl] with y hy
    simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at hy
    have hnn : 0 ≤ coulombKernel a (x - y) * (radialSuperSolProfile θ y) ^ q :=
      mul_nonneg (coulombKernel_nonneg ha.le _)
        (Real.rpow_nonneg (radialSuperSolProfile_nonneg _ _) _)
    rw [Real.norm_of_nonneg hnn]
    exact coulombKernel_mul_profile_le_two_norm_rpow ha (by linarith) (lt_trans hR_pos hy)
      (lt_of_le_of_lt (le_max_right _ _) hy)
  rw [← integrableOn_univ, ← union_compl_self (closedBall (0 : EuclideanSpace ℝ (Fin 3)) R)]
  exact hint_in.union hint_out

private lemma exponent_bounds_of_inv_le {q θ : ℝ} (hq : 3 < q) (hθ_lo : 1 / (q - 1) ≤ θ) :
    0 < θ ∧ 1 < q * θ ∧ 2 - 2 * (q * θ) ≤ -(2 * θ) := by
  have hq1 : 0 < q - 1 := by linarith
  have hθ_pos : 0 < θ := lt_of_lt_of_le (div_pos one_pos hq1) hθ_lo
  have h1 : 1 ≤ (q - 1) * θ := by
    have := mul_le_mul_of_nonneg_left hθ_lo hq1.le
    rwa [mul_one_div_cancel hq1.ne'] at this
  exact ⟨hθ_pos, by linarith, by linarith⟩

private lemma region1_bound {a q θ : ℝ} (ha : 0 < a) (hq : 3 < q)
    (hθ_lo : 1 / (q - 1) ≤ θ) (hθ_hi : θ ≤ 1 / 2) :
    ∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ x : EuclideanSpace ℝ (Fin 3), 2 < ‖x‖ →
        ∫ y in ball (0 : EuclideanSpace ℝ (Fin 3)) (‖x‖ / 2),
          coulombKernel a (x - y) * (radialSuperSolProfile θ y) ^ q ≤
            C₁ * ‖x‖ ^ (-(2 * θ)) := by
  obtain ⟨hθ_pos, hqt, hexp_le⟩ := exponent_bounds_of_inv_le hq hθ_lo
  rcases hθ_hi.eq_or_lt with rfl | hθ_lt
  · -- Fast decay case: θ = 1 / 2, where 2 * q * θ = q > 3
    have hint_all : Integrable (fun y : EuclideanSpace ℝ (Fin 3) ↦
        (1 + ‖y‖ ^ 2) ^ (-q / 2)) volume := by
      refine integrable_rpow_neg_one_add_norm_sq ?_
      rw [finrank_euclideanSpace_fin]
      push_cast
      exact hq
    let I : ℝ := ∫ y : EuclideanSpace ℝ (Fin 3), (1 + ‖y‖ ^ 2) ^ (-q / 2)
    have hI_nn : 0 ≤ I := integral_nonneg fun _ ↦ by positivity
    refine ⟨2 * I + 1, by positivity, fun x hx ↦ ?_⟩
    have hx_pos : 0 < ‖x‖ := by linarith
    have hint_f := integrable_coulombKernel_mul_profile_rpow ha hqt x
    have hpt : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) (‖x‖ / 2),
        coulombKernel a (x - y) * (radialSuperSolProfile (1 / 2) y) ^ q ≤
          (2 * ‖x‖⁻¹) * (1 + ‖y‖ ^ 2) ^ (-q / 2) := fun y hy ↦ by
      simp only [mem_ball, dist_zero_right] at hy
      have hK := coulombKernel_le_two_inv_of_norm_lt_half ha hx_pos hy
      rw [radialSuperSolProfile_rpow, show -(q * (1 / 2 : ℝ)) = -q / 2 by ring]
      exact mul_le_mul_of_nonneg_right hK (by positivity)
    calc ∫ y in ball (0 : EuclideanSpace ℝ (Fin 3)) (‖x‖ / 2),
            coulombKernel a (x - y) * (radialSuperSolProfile (1 / 2) y) ^ q
        ≤ ∫ y in ball (0 : EuclideanSpace ℝ (Fin 3)) (‖x‖ / 2),
            (2 * ‖x‖⁻¹) * (1 + ‖y‖ ^ 2) ^ (-q / 2) :=
          setIntegral_mono_on hint_f.integrableOn (hint_all.const_mul _).integrableOn
            measurableSet_ball hpt
      _ = (2 * ‖x‖⁻¹) * ∫ y in ball (0 : EuclideanSpace ℝ (Fin 3)) (‖x‖ / 2),
            (1 + ‖y‖ ^ 2) ^ (-q / 2) := integral_const_mul _ _
      _ ≤ (2 * ‖x‖⁻¹) * I := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact setIntegral_le_integral hint_all
            (Filter.Eventually.of_forall fun _ ↦ by positivity)
      _ = (2 * I) * ‖x‖ ^ (-(2 * (1 / 2 : ℝ))) := by
          rw [show -(2 * (1 / 2 : ℝ)) = -1 by ring, Real.rpow_neg_one]
          ring
      _ ≤ (2 * I + 1) * ‖x‖ ^ (-(2 * (1 / 2 : ℝ))) := by
          gcongr
          linarith
  · -- Slow and intermediate decay cases: 1 / (q - 1) ≤ θ < 1 / 2
    let β : ℝ := 2 + 2 * θ
    have hβ_lt3 : β < 3 := by dsimp only [β]; linarith
    have hβ_pos : 0 < β := by dsimp only [β]; linarith
    have hβ_le : β ≤ 2 * (q * θ) := by dsimp only [β]; linarith
    let V₁ : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin 3)) 1)
    have hV₁_pos : 0 < V₁ := volume_real_unitBall_pos
    let C₁ : ℝ := 3 * V₁ / (3 - β) * (2 : ℝ) ^ (β - 2)
    have hC₁_pos : 0 < C₁ := by
      dsimp only [C₁]
      have : 0 < 3 - β := by linarith
      positivity
    refine ⟨C₁, hC₁_pos, fun x hx ↦ ?_⟩
    have hx_pos : 0 < ‖x‖ := by linarith
    have hint_f := integrable_coulombKernel_mul_profile_rpow ha hqt x
    have hs : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) < -β := by
      rw [finrank_euclideanSpace_fin]; push_cast; linarith
    have hint_pow : IntegrableOn (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖ ^ (-β))
        (ball 0 (‖x‖ / 2)) volume :=
      TauCeti.integrableOn_norm_rpow_ball hs
    have hpt : ∀ᵐ y ∂(volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 3)) (‖x‖ / 2))),
        coulombKernel a (x - y) * (radialSuperSolProfile θ y) ^ q ≤
          (2 * ‖x‖⁻¹) * ‖y‖ ^ (-β) := by
      have hzero : volume ({0} : Set (EuclideanSpace ℝ (Fin 3))) = 0 := measure_singleton 0
      filter_upwards [ae_restrict_mem measurableSet_ball,
        ae_restrict_of_ae (compl_mem_ae_iff.mpr hzero)] with y hy hy_ne
      simp only [mem_ball, dist_zero_right] at hy
      have hK := coulombKernel_le_two_inv_of_norm_lt_half ha hx_pos hy
      have hu : (radialSuperSolProfile θ y) ^ q ≤ ‖y‖ ^ (-β) := by
        rw [radialSuperSolProfile_rpow]
        calc (1 + ‖y‖ ^ 2) ^ (-(q * θ))
            ≤ (1 + ‖y‖ ^ 2) ^ (-(β / 2)) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ‖y‖]) (by linarith)
          _ ≤ ‖y‖ ^ (-(2 * (β / 2))) :=
              one_add_norm_sq_rpow_neg_le_norm_rpow (by linarith) hy_ne
          _ = ‖y‖ ^ (-β) := by congr 1; ring
      exact mul_le_mul hK hu
        (Real.rpow_nonneg (radialSuperSolProfile_nonneg _ _) _) (by positivity)
    calc ∫ y in ball (0 : EuclideanSpace ℝ (Fin 3)) (‖x‖ / 2),
            coulombKernel a (x - y) * (radialSuperSolProfile θ y) ^ q
        ≤ ∫ y in ball (0 : EuclideanSpace ℝ (Fin 3)) (‖x‖ / 2), (2 * ‖x‖⁻¹) * ‖y‖ ^ (-β) :=
          setIntegral_mono_ae_restrict hint_f.integrableOn (hint_pow.const_mul _) hpt
      _ = (2 * ‖x‖⁻¹) * ∫ y in ball (0 : EuclideanSpace ℝ (Fin 3)) (‖x‖ / 2), ‖y‖ ^ (-β) :=
          integral_const_mul _ _
      _ = (2 * ‖x‖⁻¹) * (3 * V₁ * ((‖x‖ / 2) ^ (3 - β) / (3 - β))) := by
          rw [TauCeti.integral_norm_rpow_ball hs (by positivity), finrank_euclideanSpace_fin]
          simp only [Nat.cast_ofNat, V₁, sub_eq_add_neg]
      _ = C₁ * ‖x‖ ^ (-(2 * θ)) := by
          have hpow : (‖x‖ / 2) ^ (3 - β) = ‖x‖ ^ (3 - β) / (2 : ℝ) ^ (3 - β) :=
            Real.div_rpow hx_pos.le two_pos.le _
          have h2 : (2 : ℝ) / (2 : ℝ) ^ (3 - β) = (2 : ℝ) ^ (β - 2) := by
            conv_lhs => arg 1; rw [← Real.rpow_one (2 : ℝ)]
            rw [← Real.rpow_sub two_pos]
            congr 1
            ring
          have hxpow : ‖x‖⁻¹ * ‖x‖ ^ (3 - β) = ‖x‖ ^ (-(2 * θ)) := by
            rw [← Real.rpow_neg_one ‖x‖, ← Real.rpow_add hx_pos]
            congr 1
            dsimp only [β]
            ring
          dsimp only [C₁]
          rw [hpow]
          calc (2 * ‖x‖⁻¹) * (3 * V₁ * (‖x‖ ^ (3 - β) / (2 : ℝ) ^ (3 - β) / (3 - β)))
              = (3 * V₁ / (3 - β) * ((2 : ℝ) / (2 : ℝ) ^ (3 - β))) * (‖x‖⁻¹ * ‖x‖ ^ (3 - β)) := by
                ring
            _ = (3 * V₁ / (3 - β) * (2 : ℝ) ^ (β - 2)) * ‖x‖ ^ (-(2 * θ)) := by
                rw [h2, hxpow]

private lemma region2_bound {a q θ : ℝ} (ha : 0 < a) (hq : 3 < q)
    (hθ_lo : 1 / (q - 1) ≤ θ) :
    ∃ C₂ : ℝ, 0 < C₂ ∧
      ∀ x : EuclideanSpace ℝ (Fin 3), 2 < ‖x‖ →
        ∫ y in ball x (‖x‖ / 2),
          coulombKernel a (x - y) * (radialSuperSolProfile θ y) ^ q ≤
            C₂ * ‖x‖ ^ (-(2 * θ)) := by
  obtain ⟨_, hqt, hexp_le⟩ := exponent_bounds_of_inv_le hq hθ_lo
  let V₁ : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin 3)) 1)
  have hV₁_pos : 0 < V₁ := volume_real_unitBall_pos
  let C₂ : ℝ := 3 * V₁ / 2 * (2 : ℝ) ^ (2 * (q * θ) - 2)
  have hC₂_pos : 0 < C₂ := by dsimp only [C₂]; positivity
  refine ⟨C₂, hC₂_pos, fun x hx ↦ ?_⟩
  have hx_pos : 0 < ‖x‖ := by linarith
  have hr_pos : 0 < ‖x‖ / 2 := half_pos hx_pos
  have hint_f := integrable_coulombKernel_mul_profile_rpow ha hqt x
  have hs : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) < (-1 : ℝ) := by
    rw [finrank_euclideanSpace_fin]; norm_num
  have hint_sub : IntegrableOn (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖x - y‖ ^ (-1 : ℝ))
      (ball x (‖x‖ / 2)) volume :=
    TauCeti.integrableOn_norm_sub_rpow_ball hs x
  have hpt : ∀ᵐ y ∂(volume.restrict (ball x (‖x‖ / 2))),
      coulombKernel a (x - y) * (radialSuperSolProfile θ y) ^ q ≤
        (‖x‖ / 2) ^ (-(2 * (q * θ))) * ‖x - y‖ ^ (-1 : ℝ) := by
    have hsing : volume ({x} : Set (EuclideanSpace ℝ (Fin 3))) = 0 := measure_singleton x
    filter_upwards [ae_restrict_mem measurableSet_ball,
      ae_restrict_of_ae (compl_mem_ae_iff.mpr hsing)] with y hy hy_ne
    rw [mem_ball, dist_eq_norm, norm_sub_rev] at hy
    have hxy_ne : x - y ≠ 0 := sub_ne_zero.mpr fun h ↦ hy_ne (h ▸ rfl)
    have hy_ge : ‖x‖ / 2 ≤ ‖y‖ := by linarith [norm_sub_norm_le x y]
    have hK : coulombKernel a (x - y) ≤ ‖x - y‖ ^ (-1 : ℝ) := by
      rw [Real.rpow_neg_one]
      exact coulombKernel_le_inv_norm ha hxy_ne
    have hu : (radialSuperSolProfile θ y) ^ q ≤ (‖x‖ / 2) ^ (-(2 * (q * θ))) := by
      rw [radialSuperSolProfile_rpow]
      have hsq : (‖x‖ / 2) ^ 2 ≤ 1 + ‖y‖ ^ 2 := by
        have : (‖x‖ / 2) ^ 2 ≤ ‖y‖ ^ 2 := pow_le_pow_left₀ hr_pos.le hy_ge 2
        linarith
      calc (1 + ‖y‖ ^ 2) ^ (-(q * θ))
          ≤ ((‖x‖ / 2) ^ 2) ^ (-(q * θ)) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hsq (by linarith)
        _ = (‖x‖ / 2) ^ (-(2 * (q * θ))) := by
            rw [← Real.rpow_natCast (‖x‖ / 2) 2, ← Real.rpow_mul hr_pos.le]
            congr 1; push_cast; ring
    calc coulombKernel a (x - y) * (radialSuperSolProfile θ y) ^ q
        ≤ ‖x - y‖ ^ (-1 : ℝ) * (‖x‖ / 2) ^ (-(2 * (q * θ))) :=
          mul_le_mul hK hu (Real.rpow_nonneg (radialSuperSolProfile_nonneg _ _) _) (by positivity)
      _ = (‖x‖ / 2) ^ (-(2 * (q * θ))) * ‖x - y‖ ^ (-1 : ℝ) := mul_comm _ _
  calc ∫ y in ball x (‖x‖ / 2), coulombKernel a (x - y) * (radialSuperSolProfile θ y) ^ q
      ≤ ∫ y in ball x (‖x‖ / 2), (‖x‖ / 2) ^ (-(2 * (q * θ))) * ‖x - y‖ ^ (-1 : ℝ) :=
        setIntegral_mono_ae_restrict hint_f.integrableOn (hint_sub.const_mul _) hpt
    _ = (‖x‖ / 2) ^ (-(2 * (q * θ))) * ∫ y in ball x (‖x‖ / 2), ‖x - y‖ ^ (-1 : ℝ) :=
        integral_const_mul _ _
    _ = (‖x‖ / 2) ^ (-(2 * (q * θ))) * (3 * V₁ * ((‖x‖ / 2) ^ (2 : ℝ) / 2)) := by
        rw [TauCeti.integral_norm_sub_rpow_ball hs hr_pos.le x, finrank_euclideanSpace_fin]
        norm_num [V₁]
    _ = (3 * V₁ / 2) * (‖x‖ / 2) ^ (2 - 2 * (q * θ)) := by
        have hadd : (‖x‖ / 2) ^ (-(2 * (q * θ))) * (‖x‖ / 2) ^ (2 : ℝ) =
            (‖x‖ / 2) ^ (2 - 2 * (q * θ)) := by
          rw [← Real.rpow_add hr_pos]
          congr 1; ring
        calc (‖x‖ / 2) ^ (-(2 * (q * θ))) * (3 * V₁ * ((‖x‖ / 2) ^ (2 : ℝ) / 2))
            = (3 * V₁ / 2) * ((‖x‖ / 2) ^ (-(2 * (q * θ))) * (‖x‖ / 2) ^ (2 : ℝ)) := by ring
          _ = (3 * V₁ / 2) * (‖x‖ / 2) ^ (2 - 2 * (q * θ)) := by rw [hadd]
    _ = C₂ * ‖x‖ ^ (2 - 2 * (q * θ)) := by
        rw [Real.div_rpow hx_pos.le two_pos.le]
        have hinv : ((2 : ℝ) ^ (2 - 2 * (q * θ)))⁻¹ = (2 : ℝ) ^ (2 * (q * θ) - 2) := by
          rw [← Real.rpow_neg two_pos.le]
          congr 1; ring
        dsimp only [C₂]
        rw [div_eq_mul_inv (‖x‖ ^ (2 - 2 * (q * θ))), hinv]
        ring
    _ ≤ C₂ * ‖x‖ ^ (-(2 * θ)) := by
        refine mul_le_mul_of_nonneg_left ?_ hC₂_pos.le
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) hexp_le

private lemma region3_bound {a q θ : ℝ} (ha : 0 < a) (hq : 3 < q)
    (hθ_lo : 1 / (q - 1) ≤ θ) :
    ∃ C₃ : ℝ, 0 < C₃ ∧
      ∀ x : EuclideanSpace ℝ (Fin 3), 2 < ‖x‖ →
        ∫ y in (ball (0 : EuclideanSpace ℝ (Fin 3)) (‖x‖ / 2))ᶜ ∩ (ball x (‖x‖ / 2))ᶜ,
          coulombKernel a (x - y) * (radialSuperSolProfile θ y) ^ q ≤
            C₃ * ‖x‖ ^ (-(2 * θ)) := by
  obtain ⟨_, hqt, hexp_le⟩ := exponent_bounds_of_inv_le hq hθ_lo
  let s : ℝ := -(1 + 2 * (q * θ))
  have hs : s < -3 := by dsimp only [s]; linarith
  let V₁ : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin 3)) 1)
  have hV₁_pos : 0 < V₁ := volume_real_unitBall_pos
  let C₃ : ℝ := 12 * V₁ / (-(3 + s)) * (4 : ℝ) ^ (-(3 + s))
  have hC₃_pos : 0 < C₃ := by
    dsimp only [C₃]
    have : 0 < -(3 + s) := by linarith
    positivity
  refine ⟨C₃, hC₃_pos, fun x hx ↦ ?_⟩
  have hx_pos : 0 < ‖x‖ := by linarith
  have hR_pos : 0 < ‖x‖ / 4 := by positivity
  let S₃ : Set (EuclideanSpace ℝ (Fin 3)) :=
    (ball (0 : EuclideanSpace ℝ (Fin 3)) (‖x‖ / 2))ᶜ ∩ (ball x (‖x‖ / 2))ᶜ
  have hS₃_meas : MeasurableSet S₃ := measurableSet_ball.compl.inter measurableSet_ball.compl
  have hS₃_sub : S₃ ⊆ (closedBall (0 : EuclideanSpace ℝ (Fin 3)) (‖x‖ / 4))ᶜ := by
    intro y hy
    simp only [S₃, mem_inter_iff, mem_compl_iff, mem_ball, dist_zero_right, not_lt] at hy
    simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le]
    linarith [hy.1]
  have hint_f := integrable_coulombKernel_mul_profile_rpow ha hqt x
  have hint_ext : IntegrableOn (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖ ^ s)
      (closedBall 0 (‖x‖ / 4))ᶜ volume := by
    rw [TauCeti.integrableOn_norm_rpow_compl_closedBall_iff hR_pos, finrank_euclideanSpace_fin]
    push_cast
    exact hs
  have hpt : ∀ y ∈ S₃,
      coulombKernel a (x - y) * (radialSuperSolProfile θ y) ^ q ≤ (4 : ℝ) * ‖y‖ ^ s := by
    intro y hy
    simp only [S₃, mem_inter_iff, mem_compl_iff, mem_ball, dist_eq_norm, sub_zero,
      not_lt] at hy
    have hy_ge : ‖x‖ / 2 ≤ ‖y‖ := hy.1
    have hxy_ge1 : ‖x‖ / 2 ≤ ‖x - y‖ := by simpa [norm_sub_rev] using hy.2
    have hy_pos : 0 < ‖y‖ := by linarith
    have hy_ne : y ≠ 0 := norm_pos_iff.mp hy_pos
    have hxy_ge : ‖y‖ / 4 ≤ ‖x - y‖ := by
      by_cases hbig : ‖y‖ ≤ 2 * ‖x‖
      · linarith
      · have htri : ‖y‖ - ‖x‖ ≤ ‖x - y‖ := by
          rw [norm_sub_rev]
          exact norm_sub_norm_le y x
        linarith
    have hxy_pos : 0 < ‖x - y‖ := by linarith
    have hK : coulombKernel a (x - y) ≤ 4 * ‖y‖⁻¹ := by
      calc coulombKernel a (x - y) ≤ ‖x - y‖⁻¹ :=
            coulombKernel_le_inv_norm ha (norm_pos_iff.mp hxy_pos)
        _ ≤ (‖y‖ / 4)⁻¹ := inv_anti₀ (by positivity) hxy_ge
        _ = 4 * ‖y‖⁻¹ := by field_simp [hy_pos.ne']
    have hu : (radialSuperSolProfile θ y) ^ q ≤ ‖y‖ ^ (-(2 * (q * θ))) := by
      rw [radialSuperSolProfile_rpow]
      exact one_add_norm_sq_rpow_neg_le_norm_rpow (by linarith) hy_ne
    calc coulombKernel a (x - y) * (radialSuperSolProfile θ y) ^ q
        ≤ (4 * ‖y‖⁻¹) * ‖y‖ ^ (-(2 * (q * θ))) :=
          mul_le_mul hK hu (Real.rpow_nonneg (radialSuperSolProfile_nonneg _ _) _) (by positivity)
      _ = 4 * ‖y‖ ^ s := by
          rw [mul_assoc, ← Real.rpow_neg_one ‖y‖, ← Real.rpow_add hy_pos]
          congr 2
          dsimp only [s]
          ring
  calc ∫ y in S₃, coulombKernel a (x - y) * (radialSuperSolProfile θ y) ^ q
      ≤ ∫ y in S₃, (4 : ℝ) * ‖y‖ ^ s :=
        setIntegral_mono_on hint_f.integrableOn ((hint_ext.mono_set hS₃_sub).const_mul 4)
          hS₃_meas hpt
    _ = 4 * ∫ y in S₃, ‖y‖ ^ s := integral_const_mul _ _
    _ ≤ 4 * ∫ y in (closedBall (0 : EuclideanSpace ℝ (Fin 3)) (‖x‖ / 4))ᶜ, ‖y‖ ^ s := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact setIntegral_mono_set hint_ext (Filter.Eventually.of_forall fun _ ↦ by positivity)
          (Filter.Eventually.of_forall fun _ hy ↦ hS₃_sub hy)
    _ = 4 * (3 * V₁ * ((‖x‖ / 4) ^ (3 + s) / (-(3 + s)))) := by
        rw [integral_norm_rpow_compl_closedBall hs hR_pos]
    _ = C₃ * ‖x‖ ^ (3 + s) := by
        rw [Real.div_rpow hx_pos.le (by positivity : (0 : ℝ) ≤ 4)]
        have hinv : ((4 : ℝ) ^ (3 + s))⁻¹ = (4 : ℝ) ^ (-(3 + s)) :=
          (Real.rpow_neg (by positivity : (0 : ℝ) ≤ 4) (3 + s)).symm
        dsimp only [C₃]
        rw [div_eq_mul_inv (‖x‖ ^ (3 + s)), hinv]
        ring
    _ ≤ C₃ * ‖x‖ ^ (-(2 * θ)) := by
        refine mul_le_mul_of_nonneg_left ?_ hC₃_pos.le
        have h3s : 3 + s = 2 - 2 * (q * θ) := by dsimp only [s]; ring
        rw [h3s]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) hexp_le

end Helpers

/-! ### Uniform Ratio Bound and Scaled Radial Supersolutions -/

section Existence

/-- Uniform upper ratio bound for the modified Coulomb convolution of `radialSuperSolProfile θ`:
for $a > 0$, $q > 3$, and $(q - 1)^{-1} \le \theta \le 1 / 2$, there is $C > 0$ such that
$\int_{\mathbb{R}^3} \mathcal{K}_a(x - y) u_1(y)^q \, dy \le C u_1(x)$ for all
$x \in \mathbb{R}^3$. -/
theorem exists_coulombConv_radialSuperSolProfile_le {a q θ : ℝ} (ha : 0 < a) (hq : 3 < q)
    (hθ_lo : 1 / (q - 1) ≤ θ) (hθ_hi : θ ≤ 1 / 2) :
    ∃ C : ℝ, 0 < C ∧
      (∀ x : EuclideanSpace ℝ (Fin 3),
        Integrable (fun y ↦ coulombKernel a (x - y) * (radialSuperSolProfile θ y) ^ q) volume) ∧
      ∀ x : EuclideanSpace ℝ (Fin 3),
        ∫ y, coulombKernel a (x - y) * (radialSuperSolProfile θ y) ^ q ≤
          C * radialSuperSolProfile θ x := by
  obtain ⟨hθ_pos, hqt, _⟩ := exponent_bounds_of_inv_le hq hθ_lo
  have hint : ∀ x : EuclideanSpace ℝ (Fin 3),
      Integrable (fun y ↦ coulombKernel a (x - y) * (radialSuperSolProfile θ y) ^ q) volume :=
    integrable_coulombKernel_mul_profile_rpow ha hqt
  obtain ⟨C₁, hC₁, hR₁⟩ := region1_bound ha hq hθ_lo hθ_hi
  obtain ⟨C₂, hC₂, hR₂⟩ := region2_bound ha hq hθ_lo
  obtain ⟨C₃, hC₃, hR₃⟩ := region3_bound ha hq hθ_lo
  -- Inner bound for ‖x‖ ≤ 2
  let s : ℝ := -(1 + 2 * (q * θ))
  have hs : s < -3 := by dsimp only [s]; linarith
  have hint_ext4 : IntegrableOn (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖ ^ s)
      (closedBall 0 4)ᶜ volume := by
    rw [TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (by norm_num : (0 : ℝ) < 4),
      finrank_euclideanSpace_fin]
    push_cast
    exact hs
  let C₀ : ℝ :=
    a⁻¹ * volume.real (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 4) +
      2 * ∫ y : EuclideanSpace ℝ (Fin 3) in (closedBall 0 4)ᶜ, ‖y‖ ^ s
  have hC₀_nn : 0 ≤ C₀ := by
    have hI_nn : 0 ≤ ∫ y : EuclideanSpace ℝ (Fin 3) in (closedBall 0 4)ᶜ, ‖y‖ ^ s :=
      setIntegral_nonneg isClosed_closedBall.measurableSet.compl fun _ _ ↦ by positivity
    dsimp only [C₀]
    positivity
  let C_in : ℝ := C₀ * (5 : ℝ) ^ θ + 1
  let C_out : ℝ := (C₁ + C₂ + C₃) * (2 : ℝ) ^ θ
  let C : ℝ := max C_in C_out
  have hC_pos : 0 < C := lt_of_lt_of_le (by dsimp only [C_in]; positivity) (le_max_left _ _)
  refine ⟨C, hC_pos, hint, fun x ↦ ?_⟩
  by_cases hx : ‖x‖ ≤ 2
  · have h_in_bound : ∫ y, coulombKernel a (x - y) * (radialSuperSolProfile θ y) ^ q ≤ C₀ := by
      have hsplit : ∫ y, coulombKernel a (x - y) * (radialSuperSolProfile θ y) ^ q =
          (∫ y in closedBall (0 : EuclideanSpace ℝ (Fin 3)) 4,
            coulombKernel a (x - y) * (radialSuperSolProfile θ y) ^ q) +
          (∫ y in (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 4)ᶜ,
            coulombKernel a (x - y) * (radialSuperSolProfile θ y) ^ q) := by
        rw [← integral_add_compl isClosed_closedBall.measurableSet (hint x)]
      have hball : ∫ y in closedBall (0 : EuclideanSpace ℝ (Fin 3)) 4,
          coulombKernel a (x - y) * (radialSuperSolProfile θ y) ^ q ≤
            a⁻¹ * volume.real (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 4) := by
        have hconst : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 3) ↦ a⁻¹)
            (closedBall 0 4) volume :=
          integrableOn_const (hs := measure_closedBall_lt_top.ne)
        have hpt : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 4,
            coulombKernel a (x - y) * (radialSuperSolProfile θ y) ^ q ≤ a⁻¹ := fun y _ ↦ by
          have hu1 : (radialSuperSolProfile θ y) ^ q ≤ 1 :=
            Real.rpow_le_one (radialSuperSolProfile_nonneg _ _)
              (radialSuperSolProfile_le_one hθ_pos.le y) (by linarith)
          calc coulombKernel a (x - y) * (radialSuperSolProfile θ y) ^ q
              ≤ a⁻¹ * 1 := mul_le_mul (coulombKernel_le_inv ha _) hu1
                (Real.rpow_nonneg (radialSuperSolProfile_nonneg _ _) _) (inv_nonneg.mpr ha.le)
            _ = a⁻¹ := mul_one _
        calc ∫ y in closedBall (0 : EuclideanSpace ℝ (Fin 3)) 4,
                coulombKernel a (x - y) * (radialSuperSolProfile θ y) ^ q
            ≤ ∫ _ in closedBall (0 : EuclideanSpace ℝ (Fin 3)) 4, a⁻¹ :=
              setIntegral_mono_on (hint x).integrableOn hconst
                isClosed_closedBall.measurableSet hpt
          _ = a⁻¹ * volume.real (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 4) := by
              rw [setIntegral_const, smul_eq_mul, mul_comm]
      have hout : ∫ y in (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 4)ᶜ,
          coulombKernel a (x - y) * (radialSuperSolProfile θ y) ^ q ≤
            2 * ∫ y : EuclideanSpace ℝ (Fin 3) in (closedBall 0 4)ᶜ, ‖y‖ ^ s := by
        have hpt : ∀ y ∈ (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 4)ᶜ,
            coulombKernel a (x - y) * (radialSuperSolProfile θ y) ^ q ≤ 2 * ‖y‖ ^ s := by
          intro y hy
          simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at hy
          exact coulombKernel_mul_profile_le_two_norm_rpow ha (by linarith) (by linarith)
            (by linarith)
        calc ∫ y in (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 4)ᶜ,
                coulombKernel a (x - y) * (radialSuperSolProfile θ y) ^ q
            ≤ ∫ y in (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 4)ᶜ, (2 : ℝ) * ‖y‖ ^ s :=
              setIntegral_mono_on (hint x).integrableOn (hint_ext4.const_mul 2)
                isClosed_closedBall.measurableSet.compl hpt
          _ = 2 * ∫ y in (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 4)ᶜ, ‖y‖ ^ s :=
              integral_const_mul _ _
      rw [hsplit]
      exact add_le_add hball hout
    have hlow : (5 : ℝ) ^ (-θ) ≤ radialSuperSolProfile θ x := by
      rw [radialSuperSolProfile_def]
      refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
      nlinarith [norm_nonneg x]
    have h1le : 1 ≤ (5 : ℝ) ^ θ * radialSuperSolProfile θ x := by
      calc (1 : ℝ) = (5 : ℝ) ^ θ * (5 : ℝ) ^ (-θ) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 5), add_neg_cancel, Real.rpow_zero]
        _ ≤ (5 : ℝ) ^ θ * radialSuperSolProfile θ x :=
            mul_le_mul_of_nonneg_left hlow (by positivity)
    calc ∫ y, coulombKernel a (x - y) * (radialSuperSolProfile θ y) ^ q
        ≤ C₀ := h_in_bound
      _ ≤ C₀ * ((5 : ℝ) ^ θ * radialSuperSolProfile θ x) :=
          le_mul_of_one_le_right hC₀_nn h1le
      _ = (C₀ * (5 : ℝ) ^ θ) * radialSuperSolProfile θ x := by ring
      _ ≤ C_in * radialSuperSolProfile θ x := by
          refine mul_le_mul_of_nonneg_right ?_ (radialSuperSolProfile_nonneg _ _)
          dsimp only [C_in]; linarith
      _ ≤ C * radialSuperSolProfile θ x :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (radialSuperSolProfile_nonneg _ _)
  · push Not at hx
    have hx_pos : 0 < ‖x‖ := by linarith
    have hcov : ∀ y : EuclideanSpace ℝ (Fin 3),
        y ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) (‖x‖ / 2) ∨
          y ∈ ball x (‖x‖ / 2) ∨
          y ∈ (ball (0 : EuclideanSpace ℝ (Fin 3)) (‖x‖ / 2))ᶜ ∩ (ball x (‖x‖ / 2))ᶜ := by
      intro y
      by_cases h1y : y ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) (‖x‖ / 2)
      · exact Or.inl h1y
      · by_cases h2y : y ∈ ball x (‖x‖ / 2)
        · exact Or.inr (Or.inl h2y)
        · exact Or.inr (Or.inr ⟨h1y, h2y⟩)
    have hnn : ∀ y, 0 ≤ coulombKernel a (x - y) * (radialSuperSolProfile θ y) ^ q := fun y ↦
      mul_nonneg (coulombKernel_nonneg ha.le _)
        (Real.rpow_nonneg (radialSuperSolProfile_nonneg _ _) _)
    have hsum := integral_le_three_regions (hint x) hnn measurableSet_ball measurableSet_ball
      (measurableSet_ball.compl.inter measurableSet_ball.compl) hcov
    have hbound : ∫ y, coulombKernel a (x - y) * (radialSuperSolProfile θ y) ^ q ≤
        (C₁ + C₂ + C₃) * ‖x‖ ^ (-(2 * θ)) := by
      linarith [hR₁ x hx, hR₂ x hx, hR₃ x hx]
    have hlow : ‖x‖ ^ (-(2 * θ)) ≤ (2 : ℝ) ^ θ * radialSuperSolProfile θ x := by
      rw [radialSuperSolProfile_def]
      have hsq : 1 + ‖x‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 := by nlinarith
      have hprof : (2 * ‖x‖ ^ 2) ^ (-θ) ≤ (1 + ‖x‖ ^ 2) ^ (-θ) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hsq (by linarith)
      have hsplit2 : (2 * ‖x‖ ^ 2) ^ (-θ) = (2 : ℝ) ^ (-θ) * ‖x‖ ^ (-(2 * θ)) := by
        rw [Real.mul_rpow two_pos.le (sq_nonneg ‖x‖), ← Real.rpow_natCast ‖x‖ 2,
          ← Real.rpow_mul hx_pos.le]
        congr 2; push_cast; ring
      rw [hsplit2] at hprof
      calc ‖x‖ ^ (-(2 * θ))
          = (2 : ℝ) ^ θ * ((2 : ℝ) ^ (-θ) * ‖x‖ ^ (-(2 * θ))) := by
            rw [← mul_assoc, ← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero, one_mul]
        _ ≤ (2 : ℝ) ^ θ * (1 + ‖x‖ ^ 2) ^ (-θ) :=
            mul_le_mul_of_nonneg_left hprof (by positivity)
    calc ∫ y, coulombKernel a (x - y) * (radialSuperSolProfile θ y) ^ q
        ≤ (C₁ + C₂ + C₃) * ‖x‖ ^ (-(2 * θ)) := hbound
      _ ≤ (C₁ + C₂ + C₃) * ((2 : ℝ) ^ θ * radialSuperSolProfile θ x) :=
          mul_le_mul_of_nonneg_left hlow (by positivity)
      _ = C_out * radialSuperSolProfile θ x := by dsimp only [C_out]; ring
      _ ≤ C * radialSuperSolProfile θ x :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (radialSuperSolProfile_nonneg _ _)

/-- Scaled positive, locally bounded, radially decreasing supersolution of the modified Coulomb
integral equation for $a > 0$, $q > 3$, and any decay exponent
$\theta \in [(q - 1)^{-1}, 1 / 2]$. -/
theorem tha2_scaled {a q θ : ℝ} (ha : 0 < a) (hq : 3 < q)
    (hθ_lo : 1 / (q - 1) ≤ θ) (hθ_hi : θ ≤ 1 / 2) :
    ∃ c : ℝ, 0 < c ∧
      LocallyBoundedAE (fun x ↦ c / (1 + ‖x‖ ^ 2) ^ θ) ∧
      IsRadialDecreasingAbout 0 (fun x ↦ c / (1 + ‖x‖ ^ 2) ^ θ) ∧
      IsIntegralSuperSol a q (fun x ↦ c / (1 + ‖x‖ ^ 2) ^ θ) := by
  have hθ_pos : 0 < θ := lt_of_lt_of_le (div_pos one_pos (by linarith)) hθ_lo
  obtain ⟨C, hC_pos, hint, hratio⟩ :=
    exists_coulombConv_radialSuperSolProfile_le ha hq hθ_lo hθ_hi
  let c : ℝ := C ^ (-(q - 1)⁻¹)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hC_pos _
  have hc_id : c ^ q * C = c := by
    dsimp only [c]
    rw [← Real.rpow_mul hC_pos.le]
    conv_lhs => rhs; rw [← Real.rpow_one C]
    rw [← Real.rpow_add hC_pos]
    congr 1
    have hq1 : q - 1 ≠ 0 := by linarith
    field_simp [hq1]
    ring
  have hu_eq : (fun x : EuclideanSpace ℝ (Fin 3) ↦ c / (1 + ‖x‖ ^ 2) ^ θ) =
      fun x ↦ c * radialSuperSolProfile θ x := by
    funext x
    rw [radialSuperSolProfile_eq_div, mul_one_div]
  refine ⟨c, hc_pos, ?_, ?_, ?_⟩
  · rw [hu_eq]
    refine LocallyBoundedAE.mk' fun R _ ↦ ⟨c, Filter.Eventually.of_forall fun x _ ↦ ?_⟩
    rw [Real.norm_of_nonneg (mul_nonneg hc_pos.le (radialSuperSolProfile_nonneg _ _))]
    exact mul_le_of_le_one_right hc_pos.le (radialSuperSolProfile_le_one hθ_pos.le x)
  · rw [hu_eq]
    have hrad := isRadialDecreasingAbout_radialSuperSolProfile hθ_pos.le
    refine IsRadialDecreasingAbout.mk' ?_ ?_
    · intro x y hxy
      rw [hrad.radial hxy]
    · intro x y hxy
      exact mul_le_mul_of_nonneg_left (hrad.antitone hxy) hc_pos.le
  · rw [hu_eq]
    have hmeas : AEStronglyMeasurable
        (fun x : EuclideanSpace ℝ (Fin 3) ↦ c * radialSuperSolProfile θ x) volume :=
      (continuous_const.mul (continuous_radialSuperSolProfile θ)).aestronglyMeasurable
    have hpos : ∀ x : EuclideanSpace ℝ (Fin 3), 0 < c * radialSuperSolProfile θ x := fun x ↦
      mul_pos hc_pos (radialSuperSolProfile_pos θ x)
    have hrpow : ∀ x y : EuclideanSpace ℝ (Fin 3),
        coulombKernel a (x - y) * (c * radialSuperSolProfile θ y) ^ q =
          c ^ q * (coulombKernel a (x - y) * (radialSuperSolProfile θ y) ^ q) := fun x y ↦ by
      rw [Real.mul_rpow hc_pos.le (radialSuperSolProfile_nonneg _ _)]
      ring
    have hint_u : ∀ x : EuclideanSpace ℝ (Fin 3),
        Integrable
          (fun y ↦ coulombKernel a (x - y) * (c * radialSuperSolProfile θ y) ^ q) volume :=
      fun x ↦ by
        simp_rw [hrpow x]
        exact (hint x).const_mul (c ^ q)
    have hle : ∀ x : EuclideanSpace ℝ (Fin 3),
        ∫ y, coulombKernel a (x - y) * (c * radialSuperSolProfile θ y) ^ q ≤
          c * radialSuperSolProfile θ x := fun x ↦ by
      simp_rw [hrpow x]
      rw [integral_const_mul]
      calc c ^ q * ∫ y, coulombKernel a (x - y) * (radialSuperSolProfile θ y) ^ q
          ≤ c ^ q * (C * radialSuperSolProfile θ x) :=
            mul_le_mul_of_nonneg_left (hratio x) (by positivity)
        _ = (c ^ q * C) * radialSuperSolProfile θ x := by ring
        _ = c * radialSuperSolProfile θ x := by rw [hc_id]
    exact IsIntegralSuperSol.mk' hmeas hpos hint_u hle

/-- Repaired fast-decay supersolution with $\theta = 1 / 2$ for $a > 0$ and $q > 3$. -/
theorem tha2_fast_scaled {a q : ℝ} (ha : 0 < a) (hq : 3 < q) :
    ∃ c : ℝ, 0 < c ∧
      LocallyBoundedAE (fun x ↦ c / (1 + ‖x‖ ^ 2) ^ (1 / 2 : ℝ)) ∧
      IsRadialDecreasingAbout 0 (fun x ↦ c / (1 + ‖x‖ ^ 2) ^ (1 / 2 : ℝ)) ∧
      IsIntegralSuperSol a q (fun x ↦ c / (1 + ‖x‖ ^ 2) ^ (1 / 2 : ℝ)) := by
  refine tha2_scaled ha hq ?_ le_rfl
  rw [div_le_div_iff₀ (by linarith) two_pos]
  linarith

/-- Repaired slow-decay supersolution with $\theta = 1 / (q - 1)$ for $a > 0$ and $q > 3$. -/
theorem tha2_slow_scaled {a q : ℝ} (ha : 0 < a) (hq : 3 < q) :
    ∃ c : ℝ, 0 < c ∧
      LocallyBoundedAE (fun x ↦ c / (1 + ‖x‖ ^ 2) ^ (1 / (q - 1))) ∧
      IsRadialDecreasingAbout 0 (fun x ↦ c / (1 + ‖x‖ ^ 2) ^ (1 / (q - 1))) ∧
      IsIntegralSuperSol a q (fun x ↦ c / (1 + ‖x‖ ^ 2) ^ (1 / (q - 1))) := by
  refine tha2_scaled ha hq le_rfl ?_
  rw [div_le_div_iff₀ (by linarith) two_pos]
  linarith

end Existence

/-! ### Disproof of the Literal Unscaled Statement -/

section Counterexample

private lemma volume_real_ball_fin_three {r : ℝ} (hr : 0 ≤ r) :
    volume.real (ball (0 : EuclideanSpace ℝ (Fin 3)) r) = r ^ 3 * (Real.pi * 4 / 3) := by
  rw [Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hr,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * 4 / 3)]

private lemma coulombKernel_ge_nine_tenths_div {r : ℝ} (hr_lo : 1 / 10 ≤ r)
    {y : EuclideanSpace ℝ (Fin 3)} (hy_lo : 1 / 10 ≤ ‖y‖) (hy_hi : ‖y‖ ≤ r) :
    (9 / 10 : ℝ) / r ≤ coulombKernel (1 / 100) (0 - y) := by
  have hy_pos : 0 < ‖y‖ := by linarith
  have hy_ne : y ≠ 0 := norm_pos_iff.mp hy_pos
  have hr_pos : 0 < r := by linarith
  rw [zero_sub, coulombKernel_neg, coulombKernel_eq_of_ne_zero (by norm_num) hy_ne]
  have hexp_ge : (11 : ℝ) ≤ Real.exp 10 := by linarith [Real.add_one_le_exp (10 : ℝ)]
  have hexp_le : Real.exp (-‖y‖ / (1 / 100 : ℝ)) ≤ 1 / 10 := by
    have h1 : -‖y‖ / (1 / 100 : ℝ) ≤ -10 := by linarith
    calc Real.exp (-‖y‖ / (1 / 100 : ℝ))
        ≤ Real.exp (-10) := Real.exp_le_exp.mpr h1
      _ = (Real.exp 10)⁻¹ := Real.exp_neg 10
      _ ≤ (11 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hexp_ge
      _ ≤ 1 / 10 := by norm_num
  have hnum : (9 / 10 : ℝ) ≤ 1 - Real.exp (-‖y‖ / (1 / 100 : ℝ)) := by linarith
  calc (9 / 10 : ℝ) / r
      ≤ (9 / 10 : ℝ) / ‖y‖ := div_le_div_of_nonneg_left (by norm_num) hy_pos hy_hi
    _ ≤ (1 - Real.exp (-‖y‖ / (1 / 100 : ℝ))) / ‖y‖ :=
        div_le_div_of_nonneg_right hnum hy_pos.le

private lemma one_lt_integral_coulombKernel_fast_zero :
    1 < ∫ y : EuclideanSpace ℝ (Fin 3),
      coulombKernel (1 / 100) (0 - y) * (1 / (1 + ‖y‖ ^ 2) ^ (1 / 2 : ℝ)) ^ (4 : ℝ) := by
  let f : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦
    coulombKernel (1 / 100) (0 - y) * (1 / (1 + ‖y‖ ^ 2) ^ (1 / 2 : ℝ)) ^ (4 : ℝ)
  have hf_eq : f = fun y ↦
      coulombKernel (1 / 100) (0 - y) * (radialSuperSolProfile (1 / 2) y) ^ (4 : ℝ) := by
    funext y
    rw [radialSuperSolProfile_eq_div]
  have hf_int : Integrable f volume := by
    rw [hf_eq]
    exact integrable_coulombKernel_mul_profile_rpow (by norm_num) (by norm_num) 0
  have hf_nn : ∀ y, 0 ≤ f y := fun y ↦
    mul_nonneg (coulombKernel_nonneg (by norm_num) _) (by positivity)
  have hf_rpow : ∀ y : EuclideanSpace ℝ (Fin 3),
      (1 / (1 + ‖y‖ ^ 2) ^ (1 / 2 : ℝ)) ^ (4 : ℝ) = ((1 + ‖y‖ ^ 2) ^ 2)⁻¹ := fun y ↦ by
    rw [← radialSuperSolProfile_eq_div, radialSuperSolProfile_rpow]
    rw [show -((4 : ℝ) * (1 / 2 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (by positivity), Real.rpow_natCast]
  let A₁ : Set (EuclideanSpace ℝ (Fin 3)) :=
    ball (0 : EuclideanSpace ℝ (Fin 3)) (1 / 2) \ ball 0 (1 / 10)
  let A₂ : Set (EuclideanSpace ℝ (Fin 3)) :=
    ball (0 : EuclideanSpace ℝ (Fin 3)) 1 \ ball 0 (1 / 2)
  have hA₁_meas : MeasurableSet A₁ := measurableSet_ball.diff measurableSet_ball
  have hA₂_meas : MeasurableSet A₂ := measurableSet_ball.diff measurableSet_ball
  have hdisj : Disjoint A₁ A₂ := Set.disjoint_left.mpr fun y h1 h2 ↦ h2.2 h1.1
  have hpi : (4 : ℝ) < Real.pi * 4 / 3 := by linarith [Real.pi_gt_three]
  have hvol₁ : (62 / 125 : ℝ) ≤ volume.real A₁ := by
    have hsub : ball (0 : EuclideanSpace ℝ (Fin 3)) (1 / 10) ⊆ ball 0 (1 / 2) :=
      ball_subset_ball (by norm_num)
    rw [measureReal_sdiff hsub measurableSet_ball measure_ball_lt_top.ne,
      volume_real_ball_fin_three (by norm_num), volume_real_ball_fin_three (by norm_num)]
    nlinarith
  have hvol₂ : (7 / 2 : ℝ) ≤ volume.real A₂ := by
    have hsub : ball (0 : EuclideanSpace ℝ (Fin 3)) (1 / 2) ⊆ ball 0 1 :=
      ball_subset_ball (by norm_num)
    rw [measureReal_sdiff hsub measurableSet_ball measure_ball_lt_top.ne,
      volume_real_ball_fin_three (by norm_num), volume_real_ball_fin_three (by norm_num)]
    nlinarith
  have hI₁ : (144 / 125 : ℝ) * (62 / 125 : ℝ) ≤ ∫ y in A₁, f y := by
    have hconst : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (144 / 125 : ℝ)) A₁ volume :=
      integrableOn_const (hs := ((measure_mono sdiff_subset).trans_lt measure_ball_lt_top).ne)
    have hpt : ∀ y ∈ A₁, (144 / 125 : ℝ) ≤ f y := fun y hy ↦ by
      have hy_lt : ‖y‖ < 1 / 2 := by simpa [A₁, mem_ball, dist_zero_right] using hy.1
      have hy_ge : 1 / 10 ≤ ‖y‖ := by simpa [A₁, mem_ball, dist_zero_right, not_lt] using hy.2
      have hK := coulombKernel_ge_nine_tenths_div (r := 1 / 2) (by norm_num) hy_ge hy_lt.le
      have hu : (16 / 25 : ℝ) ≤ (1 / (1 + ‖y‖ ^ 2) ^ (1 / 2 : ℝ)) ^ (4 : ℝ) := by
        rw [hf_rpow]
        have hsq : (1 + ‖y‖ ^ 2) ^ 2 ≤ (5 / 4 : ℝ) ^ 2 := by
          refine pow_le_pow_left₀ (by positivity) ?_ 2
          nlinarith [norm_nonneg y]
        calc (16 / 25 : ℝ) = ((5 / 4 : ℝ) ^ 2)⁻¹ := by norm_num
          _ ≤ ((1 + ‖y‖ ^ 2) ^ 2)⁻¹ := inv_anti₀ (by positivity) hsq
      dsimp only [f]
      calc (144 / 125 : ℝ) = ((9 / 10 : ℝ) / (1 / 2 : ℝ)) * (16 / 25 : ℝ) := by norm_num
        _ ≤ coulombKernel (1 / 100) (0 - y) * (1 / (1 + ‖y‖ ^ 2) ^ (1 / 2 : ℝ)) ^ (4 : ℝ) :=
            mul_le_mul hK hu (by norm_num) (coulombKernel_nonneg (by norm_num) _)
    calc (144 / 125 : ℝ) * (62 / 125 : ℝ)
        ≤ (144 / 125 : ℝ) * volume.real A₁ := mul_le_mul_of_nonneg_left hvol₁ (by norm_num)
      _ = ∫ _ in A₁, (144 / 125 : ℝ) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ y in A₁, f y := setIntegral_mono_on hconst hf_int.integrableOn hA₁_meas hpt
  have hI₂ : (9 / 40 : ℝ) * (7 / 2 : ℝ) ≤ ∫ y in A₂, f y := by
    have hconst : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (9 / 40 : ℝ)) A₂ volume :=
      integrableOn_const (hs := ((measure_mono sdiff_subset).trans_lt measure_ball_lt_top).ne)
    have hpt : ∀ y ∈ A₂, (9 / 40 : ℝ) ≤ f y := fun y hy ↦ by
      have hy_lt : ‖y‖ < 1 := by simpa [A₂, mem_ball, dist_zero_right] using hy.1
      have hy_ge : 1 / 2 ≤ ‖y‖ := by simpa [A₂, mem_ball, dist_zero_right, not_lt] using hy.2
      have hK := coulombKernel_ge_nine_tenths_div (r := 1) (by norm_num) (by linarith) hy_lt.le
      have hu : (1 / 4 : ℝ) ≤ (1 / (1 + ‖y‖ ^ 2) ^ (1 / 2 : ℝ)) ^ (4 : ℝ) := by
        rw [hf_rpow]
        have hsq : (1 + ‖y‖ ^ 2) ^ 2 ≤ (2 : ℝ) ^ 2 := by
          refine pow_le_pow_left₀ (by positivity) ?_ 2
          nlinarith [norm_nonneg y]
        calc (1 / 4 : ℝ) = ((2 : ℝ) ^ 2)⁻¹ := by norm_num
          _ ≤ ((1 + ‖y‖ ^ 2) ^ 2)⁻¹ := inv_anti₀ (by positivity) hsq
      dsimp only [f]
      calc (9 / 40 : ℝ) = ((9 / 10 : ℝ) / 1) * (1 / 4 : ℝ) := by norm_num
        _ ≤ coulombKernel (1 / 100) (0 - y) * (1 / (1 + ‖y‖ ^ 2) ^ (1 / 2 : ℝ)) ^ (4 : ℝ) :=
            mul_le_mul hK hu (by norm_num) (coulombKernel_nonneg (by norm_num) _)
    calc (9 / 40 : ℝ) * (7 / 2 : ℝ)
        ≤ (9 / 40 : ℝ) * volume.real A₂ := mul_le_mul_of_nonneg_left hvol₂ (by norm_num)
      _ = ∫ _ in A₂, (9 / 40 : ℝ) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ y in A₂, f y := setIntegral_mono_on hconst hf_int.integrableOn hA₂_meas hpt
  have hsum : (∫ y in A₁, f y) + (∫ y in A₂, f y) ≤ ∫ y, f y := by
    rw [← setIntegral_union hdisj hA₂_meas hf_int.integrableOn hf_int.integrableOn]
    exact setIntegral_le_integral hf_int (Filter.Eventually.of_forall hf_nn)
  linarith

/-- Disproof of the literal unscaled fast-decay radial supersolution claim at $a = 1 / 100$ and
$q = 4$: the convolution at the origin strictly exceeds $u(0) = 1$. -/
theorem tha2_fast_literal_false :
    ¬ IsIntegralSuperSol (1 / 100) 4 (fun x ↦ 1 / (1 + ‖x‖ ^ 2) ^ (1 / 2 : ℝ)) := by
  intro h
  have hle := h.le 0
  simp only [norm_zero, zero_pow two_ne_zero, add_zero, Real.one_rpow, div_one] at hle
  linarith [one_lt_integral_coulombKernel_fast_zero]

/-- Disproof of the literal unscaled slow-decay radial supersolution claim at $a = 1 / 100$ and
$q = 4$: the slow-decay profile dominates the fast-decay profile pointwise, so its convolution at
the origin also strictly exceeds $u(0) = 1$. -/
theorem tha2_slow_literal_false :
    ¬ IsIntegralSuperSol (1 / 100) 4 (fun x ↦ 1 / (1 + ‖x‖ ^ 2) ^ (1 / (4 - 1 : ℝ))) := by
  intro h
  have hle := h.le 0
  simp only [norm_zero, zero_pow two_ne_zero, add_zero, Real.one_rpow, div_one] at hle
  have hint_fast : Integrable
      (fun y : EuclideanSpace ℝ (Fin 3) ↦
        coulombKernel (1 / 100) (0 - y) *
          (1 / (1 + ‖y‖ ^ 2) ^ (1 / 2 : ℝ)) ^ (4 : ℝ)) volume := by
    have heq : (fun y : EuclideanSpace ℝ (Fin 3) ↦
        coulombKernel (1 / 100) (0 - y) * (1 / (1 + ‖y‖ ^ 2) ^ (1 / 2 : ℝ)) ^ (4 : ℝ)) =
        fun y ↦
          coulombKernel (1 / 100) (0 - y) * (radialSuperSolProfile (1 / 2) y) ^ (4 : ℝ) := by
      funext y; rw [radialSuperSolProfile_eq_div]
    rw [heq]
    exact integrable_coulombKernel_mul_profile_rpow (by norm_num) (by norm_num) 0
  have hmono : ∫ y : EuclideanSpace ℝ (Fin 3),
      coulombKernel (1 / 100) (0 - y) * (1 / (1 + ‖y‖ ^ 2) ^ (1 / 2 : ℝ)) ^ (4 : ℝ) ≤
        ∫ y : EuclideanSpace ℝ (Fin 3),
          coulombKernel (1 / 100) (0 - y) *
            (1 / (1 + ‖y‖ ^ 2) ^ (1 / (4 - 1 : ℝ))) ^ (4 : ℝ) := by
    refine integral_mono hint_fast (h.integrable 0) fun y ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (coulombKernel_nonneg (by norm_num) _)
    refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
    refine one_div_le_one_div_of_le (by positivity) ?_
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ‖y‖]) (by norm_num)
  linarith [one_lt_integral_coulombKernel_fast_zero]

end Counterexample

/-! ### Sharp Existence Threshold -/

section Threshold

/-- Sharp Liouville threshold for locally bounded pointwise positive supersolutions of the
modified Coulomb integral equation: for $a > 0$ and $q > 0$, a locally bounded pointwise positive
supersolution exists if and only if $q > 3$. -/
theorem th1_i {a q : ℝ} (ha : 0 < a) (hq : 0 < q) :
    (∃ u : EuclideanSpace ℝ (Fin 3) → ℝ, LocallyBoundedAE u ∧ IsIntegralSuperSol a q u) ↔
      3 < q := by
  constructor
  · rintro ⟨u, hu_loc, hu⟩
    by_contra h
    exact tha1_pointwise ha hq (not_lt.mp h) hu_loc hu
  · intro hq3
    obtain ⟨c, _, hloc, _, hsup⟩ := tha2_fast_scaled ha hq3
    exact ⟨_, hloc, hsup⟩

/-- Sharp Liouville threshold for locally bounded almost-everywhere positive supersolutions of the
modified Coulomb integral equation: for $a > 0$ and $q > 0$, a locally bounded almost-everywhere
positive supersolution exists if and only if $q > 3$. -/
theorem th1_i_ae {a q : ℝ} (ha : 0 < a) (hq : 0 < q) :
    (∃ u : EuclideanSpace ℝ (Fin 3) → ℝ, LocallyBoundedAE u ∧ IsIntegralSuperSolAE a q u) ↔
      3 < q := by
  constructor
  · rintro ⟨u, hu_loc, hu⟩
    by_contra h
    exact tha1 ha hq (not_lt.mp h) hu_loc hu
  · intro hq3
    obtain ⟨c, _, hloc, _, hsup⟩ := tha2_fast_scaled ha hq3
    exact ⟨_, hloc, hsup.toAE⟩

end Threshold

end Papers.arxiv_2607_05919

end
