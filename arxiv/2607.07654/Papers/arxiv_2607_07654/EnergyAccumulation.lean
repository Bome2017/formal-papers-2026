module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander M. Balk, "Extra Invariant in
   Magnetohydrodynamics of Planets and Stars", arXiv:2607.07654 (v1),
   https://arxiv.org/abs/2607.07654v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_07654.ModifiedInvariant

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Off-$q$-Axis Energy-Accumulation Blowup and Planetary Scale Hierarchy

This module formalizes the $p$-axis and off-$q$-axis cone blowup of $\tilde\varphi / \omega$
(`extraPerEnergyRatio`) and the characteristic length-scale conditions for toroidal magnetic
energy accumulation from Section 3 of Alexander M. Balk,
*Extra Invariant in Magnetohydrodynamics of Planets and Stars* (`arXiv:2607.07654v1`):

- `extraPerEnergyRatio_p_axis_blowup`: $\tilde\varphi(p, 0) / \omega_{\mathrm{Pade}}(p, 0) \ge
  c_0 / p^3 \to +\infty$ along the $p$-axis.
- `extraPerEnergyRatio_cone_blowup`: uniform blowup $\tilde\varphi(p, q) /
  \omega_{\mathrm{Pade}}(p, q) \ge c_0 / p^2 \to +\infty$ in every cone $|q| \le M |p|$ away
  from the $q$-axis.
- `magRhinesLength_lt_of_rossby_and_magRossby_lt`, `earth_core_scales_satisfy_conditions`,
  `exists_earth_core_scale_params`: characteristic scale conditions
  $\mathsf{r}, \mathsf{m}, \ell \ll R$ (`\label{cond}`, `\label{cond1}`–`\label{cond3}`) and
  joint parameter witness for Earth's liquid outer core.

## Source correspondence

- `adiabatic3.tex`:
  - `\label{fig:ContourPlot}` (Section 3)
  - `\label{cond}`, `\label{Earth}` (Section 3)

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_07654

open scoped Topology
open Set

private lemma arctan_gt_three_div {t : ℝ} (ht : 0 < t) :
    3 * t / (3 + t ^ 2) < Real.arctan t := by
  let g : ℝ → ℝ := fun x ↦ Real.arctan x - 3 * x / (3 + x ^ 2)
  let g' : ℝ → ℝ := fun x ↦ 4 * x ^ 4 / ((1 + x ^ 2) * (3 + x ^ 2) ^ 2)
  have hcont : Continuous g := by
    refine Real.continuous_arctan.sub (Continuous.div (continuous_const.mul continuous_id)
      (continuous_const.add (continuous_id.pow 2)) fun x ↦ by positivity)
  have hderiv : ∀ x : ℝ, HasDerivAt g (g' x) x := by
    intro x
    have hd1 : HasDerivAt (fun x : ℝ ↦ Real.arctan x) (1 / (1 + x ^ 2) * 1) x :=
      (hasDerivAt_id x).arctan
    have hd2 : HasDerivAt (fun x : ℝ ↦ 3 * x / (3 + x ^ 2))
        ((3 * 1 * (3 + x ^ 2) - 3 * x * (0 + 2 * x ^ (2 - 1) * 1)) / (3 + x ^ 2) ^ 2) x :=
      ((hasDerivAt_id x).const_mul 3).div
        ((hasDerivAt_const x 3).add ((hasDerivAt_id x).pow 2)) (by positivity)
    refine (hd1.sub hd2).congr_deriv ?_
    dsimp only [g']
    have h1 : 1 + x ^ 2 ≠ 0 := by positivity
    have h2 : 3 + x ^ 2 ≠ 0 := by positivity
    field_simp [h1, h2]
    ring
  obtain ⟨c, hc_mem, hc_eq⟩ :=
    exists_hasDerivAt_eq_slope g g' ht hcont.continuousOn (fun x _ ↦ hderiv x)
  have hg0 : g 0 = 0 := by simp [g]
  have hc_pos : 0 < c := hc_mem.1
  have hgp : 0 < g' c := by
    dsimp only [g']
    positivity
  rw [hc_eq, hg0, sub_zero, sub_zero, div_pos_iff_of_pos_right ht] at hgp
  dsimp only [g] at hgp
  linarith

private lemma arctan_sub_self_le_cube {t : ℝ} (ht : 0 ≤ t) :
    t - Real.arctan t ≤ t ^ 3 / 3 := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · simp
  · let h : ℝ → ℝ := fun x ↦ x ^ 3 / 3 - (x - Real.arctan x)
    let h' : ℝ → ℝ := fun x ↦ x ^ 4 / (1 + x ^ 2)
    have hcont : Continuous h :=
      ((continuous_id.pow 3).div_const 3).sub (continuous_id.sub Real.continuous_arctan)
    have hderiv : ∀ x : ℝ, HasDerivAt h (h' x) x := fun x ↦
      ((((hasDerivAt_id x).pow 3).div_const 3).sub
        ((hasDerivAt_id x).sub (hasDerivAt_id x).arctan)).congr_deriv <| by
          dsimp only [h', id_eq]; field_simp [show 1 + x ^ 2 ≠ 0 by positivity]; ring
    obtain ⟨c, hc_mem, hc_eq⟩ :=
      exists_hasDerivAt_eq_slope h h' hpos hcont.continuousOn (fun x _ ↦ hderiv x)
    have hh0 : h 0 = 0 := by simp [h]
    have hhp : 0 ≤ h' c := by dsimp only [h']; positivity
    rw [hc_eq, hh0, sub_zero, sub_zero] at hhp
    have hnonneg : 0 ≤ h t := (div_nonneg_iff.1 hhp).elim (fun h1 ↦ h1.1) (fun h1 ↦ by linarith)
    dsimp only [h] at hnonneg; linarith

private lemma rossbyModified_rational_case2_diff {P Q : ℝ} (hP : 0 < P) (hQ : 3 * P ^ 2 < Q ^ 2) :
    let u := 2 * Real.sqrt 3 * P * (P ^ 2 + Q ^ 2) /
      ((P ^ 2 + Q ^ 2) ^ 2 + Q ^ 2 - 3 * P ^ 2)
    3 * u / (3 + u ^ 2) - 2 * Real.sqrt 3 * P / (1 + P ^ 2 + Q ^ 2) =
      8 * Real.sqrt 3 * P ^ 3 * (Q ^ 2 - 3 * P ^ 2) /
        ((((P ^ 2 + Q ^ 2) ^ 2 + Q ^ 2 - 3 * P ^ 2) ^ 2 + 4 * P ^ 2 * (P ^ 2 + Q ^ 2) ^ 2) *
          (1 + P ^ 2 + Q ^ 2)) := by
  dsimp only
  have hK_pos : 0 < P ^ 2 + Q ^ 2 := by positivity
  have hD_pos : 0 < (P ^ 2 + Q ^ 2) ^ 2 + Q ^ 2 - 3 * P ^ 2 := by
    have h1 : 0 < (P ^ 2 + Q ^ 2) ^ 2 := by positivity
    linarith
  have hD_ne : (P ^ 2 + Q ^ 2) ^ 2 + Q ^ 2 - 3 * P ^ 2 ≠ 0 := hD_pos.ne'
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hden4 : ((P ^ 2 + Q ^ 2) ^ 2 + Q ^ 2 - 3 * P ^ 2) ^ 2 +
      4 * P ^ 2 * (P ^ 2 + Q ^ 2) ^ 2 ≠ 0 := by positivity
  have hden5 : 1 + P ^ 2 + Q ^ 2 ≠ 0 := by positivity
  have h3u : 3 * (2 * Real.sqrt 3 * P * (P ^ 2 + Q ^ 2) /
        ((P ^ 2 + Q ^ 2) ^ 2 + Q ^ 2 - 3 * P ^ 2)) /
      (3 + (2 * Real.sqrt 3 * P * (P ^ 2 + Q ^ 2) /
        ((P ^ 2 + Q ^ 2) ^ 2 + Q ^ 2 - 3 * P ^ 2)) ^ 2) =
      2 * Real.sqrt 3 * P * (P ^ 2 + Q ^ 2) *
        ((P ^ 2 + Q ^ 2) ^ 2 + Q ^ 2 - 3 * P ^ 2) /
        (((P ^ 2 + Q ^ 2) ^ 2 + Q ^ 2 - 3 * P ^ 2) ^ 2 + 4 * P ^ 2 * (P ^ 2 + Q ^ 2) ^ 2) := by
    have hden3 : 3 + (2 * Real.sqrt 3 * P * (P ^ 2 + Q ^ 2) /
        ((P ^ 2 + Q ^ 2) ^ 2 + Q ^ 2 - 3 * P ^ 2)) ^ 2 ≠ 0 := by positivity
    rw [div_eq_div_iff hden3 hden4]
    field_simp [hD_ne]
    rw [hs3_sq]
    ring
  rw [h3u, div_sub_div _ _ hden4 hden5]
  congr 1
  ring

private lemma rossbyModifiedKernel_axis_formula {X : ℝ} (hX : X ≠ 0) :
    rossbyModifiedKernel X 0 =
      2 * Real.arctan (Real.sqrt 3 / X) - 2 * Real.sqrt 3 * X / (1 + X ^ 2) := by
  rw [rossbyModifiedKernel_apply, rossbyExtraKernel_apply]
  have h1 : (0 + Real.sqrt 3 * X) / (X ^ 2 + 0 ^ 2) = Real.sqrt 3 / X := by
    field_simp [hX]
    ring
  have h2 : (0 - Real.sqrt 3 * X) / (X ^ 2 + 0 ^ 2) = -(Real.sqrt 3 / X) := by
    field_simp [hX]
    ring
  rw [h1, h2, Real.arctan_neg]
  ring

private lemma rossbyModifiedKernel_axis_ge_one {X : ℝ} (hX0 : 0 < X) (hX1 : X ≤ 1) :
    rossbyModifiedKernel 1 0 ≤ rossbyModifiedKernel X 0 := by
  rw [rossbyModifiedKernel_axis_formula one_ne_zero, rossbyModifiedKernel_axis_formula hX0.ne']
  have harctan : Real.arctan (Real.sqrt 3 / 1) ≤ Real.arctan (Real.sqrt 3 / X) :=
    Real.arctan_mono (div_le_div_of_nonneg_left (Real.sqrt_nonneg 3) hX0 hX1)
  have hfrac : X / (1 + X ^ 2) ≤ 1 / (1 + 1 ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (1 - X)]
  have hmul : 2 * Real.sqrt 3 * X / (1 + X ^ 2) ≤ 2 * Real.sqrt 3 * 1 / (1 + 1 ^ 2) := by
    have h1 : 2 * Real.sqrt 3 * X / (1 + X ^ 2) = 2 * Real.sqrt 3 * (X / (1 + X ^ 2)) := by ring
    have h2 : 2 * Real.sqrt 3 * 1 / (1 + 1 ^ 2) = 2 * Real.sqrt 3 * (1 / (1 + 1 ^ 2)) := by ring
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_left hfrac (by positivity)
  linarith

private lemma exists_rossbyModifiedKernel_axis_lower_bound {M : ℝ} (hM : 1 ≤ M) :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ X : ℝ, 0 < X → X ≤ M → K₀ ≤ rossbyModifiedKernel X 0 := by
  have hcont_rhs : ContinuousOn
      (fun X : ℝ ↦ 2 * Real.arctan (Real.sqrt 3 / X) - 2 * Real.sqrt 3 * X / (1 + X ^ 2))
      (Icc 1 M) := by
    refine ContinuousOn.sub ?_ ?_
    · refine continuousOn_const.mul (Real.continuous_arctan.comp_continuousOn ?_)
      exact continuousOn_const.div continuousOn_id (fun X hX ↦ by linarith [hX.1])
    · refine (continuousOn_const.mul continuousOn_id).div
        (continuousOn_const.add (continuousOn_id.pow 2)) (fun X _ ↦ by positivity)
  have hcont : ContinuousOn (fun X : ℝ ↦ rossbyModifiedKernel X 0) (Icc 1 M) :=
    hcont_rhs.congr (fun X hX ↦ rossbyModifiedKernel_axis_formula (by linarith [hX.1]))
  obtain ⟨X_min, hX_mem, hX_min⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hM) hcont
  refine ⟨rossbyModifiedKernel X_min 0,
    rossbyModifiedKernel_pos_of_pos (by linarith [hX_mem.1]), fun X hX0 hXM ↦ ?_⟩
  rcases le_or_gt X 1 with hle1 | hgt1
  · exact le_trans (hX_min ⟨le_rfl, hM⟩) (rossbyModifiedKernel_axis_ge_one hX0 hle1)
  · exact hX_min ⟨le_of_lt hgt1, hXM⟩

/-- Away from the $q$-axis (e.g. along the $p$-axis $q = 0$, $p \to 0^+$), the ratio
$\tilde\varphi(p, 0) / \omega_{\mathrm{Pade}}(p, 0) \ge c_0 / p^3 \to +\infty$, preventing
large-scale energy accumulation away from $|p| \ll |q|$. -/
theorem extraPerEnergyRatio_p_axis_blowup {f β A c : ℝ}
    (hf : 0 < f) (hβ : 0 < β) (hA : 0 < A) (hc : 0 < c) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ p : ℝ, 0 < p → p ≤ 1 →
      c₀ / p ^ 3 ≤ extraPerEnergyRatio f β A c p 0 := by
  have hm_pos : 0 < magRossbyRadius f β A c := magRossbyRadius_pos hf hβ hA hc
  have hα_pos : 0 < anisotropyRatio A c := anisotropyRatio_pos hc.ne'
  obtain ⟨m, hm_eq⟩ : ∃ m : ℝ, m = magRossbyRadius f β A c := ⟨_, rfl⟩
  obtain ⟨α, hα_eq⟩ : ∃ α : ℝ, α = anisotropyRatio A c := ⟨_, rfl⟩
  have hm_pos' : 0 < m := by rw [hm_eq]; exact hm_pos
  have hα_pos' : 0 < α := by rw [hα_eq]; exact hα_pos
  have hm2_pos : 0 < m ^ 2 := sq_pos_of_ne_zero hm_pos'.ne'
  obtain ⟨M, hM_eq⟩ : ∃ M : ℝ, M = max 1 (m * Real.sqrt α) := ⟨_, rfl⟩
  have hM : 1 ≤ M := by rw [hM_eq]; exact le_max_left _ _
  obtain ⟨K₀, hK₀_pos, hK₀_le⟩ := exists_rossbyModifiedKernel_axis_lower_bound hM
  refine ⟨K₀ * (β / (A ^ 2 * α)), by positivity, fun p hp0 hp1 ↦ ?_⟩
  obtain ⟨X, hX_eq⟩ : ∃ X : ℝ, X = m * Real.sqrt α * p := ⟨_, rfl⟩
  have hX0 : 0 < X := by rw [hX_eq]; positivity
  have hXM : X ≤ M := by
    rw [hX_eq, hM_eq]
    exact le_trans (mul_le_of_le_one_right (by positivity) hp1) (le_max_right _ _)
  have hnum : K₀ ≤ modifiedExtraKernel f β A c p 0 := by
    rw [modifiedExtraKernel_eq_rossbyModifiedKernel hf.ne' hβ.ne' hA.ne' hc.ne' p 0,
      mul_zero, ← hm_eq, ← hα_eq, ← hX_eq]
    exact hK₀_le X hX0 hXM
  have hden_pos : 0 < 1 + m ^ 2 * (0 ^ 2 + α * p ^ 2) := by positivity
  have hω_pos : 0 < padeSlowFreq f β A c p 0 := by
    rw [padeSlowFreq_apply, leadingSlowFreq_apply, ← hm_eq, ← hα_eq]
    positivity
  rw [extraPerEnergyRatio_apply, le_div_iff₀ hω_pos]
  have hω_eq : padeSlowFreq f β A c p 0 =
      (A ^ 2 * α / β) * p ^ 3 / (1 + m ^ 2 * (0 ^ 2 + α * p ^ 2)) := by
    rw [padeSlowFreq_apply, leadingSlowFreq_apply, ← hm_eq, ← hα_eq]
    ring
  rw [hω_eq]
  have hden_ge_one : 1 ≤ 1 + m ^ 2 * (0 ^ 2 + α * p ^ 2) := by
    linarith [mul_nonneg hm2_pos.le (show 0 ≤ 0 ^ 2 + α * p ^ 2 by positivity)]
  have h1 : K₀ * (β / (A ^ 2 * α)) / p ^ 3 *
      ((A ^ 2 * α / β) * p ^ 3 / (1 + m ^ 2 * (0 ^ 2 + α * p ^ 2))) =
      K₀ / (1 + m ^ 2 * (0 ^ 2 + α * p ^ 2)) := by
    field_simp [hβ.ne', hA.ne', hα_pos'.ne', hp0.ne', hden_pos.ne']
  rw [h1]
  exact le_trans (div_le_self hK₀_pos.le hden_ge_one) hnum

private lemma rossbyModifiedKernel_cone_case1 {P Q : ℝ} (hP : 0 < P)
    (hP_le : P ≤ min (1 / 4) (Real.pi / (12 * Real.sqrt 3)))
    (hQ0 : 0 ≤ Q) (hQ : Q ^ 2 ≤ 3 * P ^ 2) :
    Real.pi / 6 ≤ rossbyModifiedKernel P Q := by
  have hK_pos : 0 < P ^ 2 + Q ^ 2 := by positivity
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hQ_le : Q ≤ Real.sqrt 3 * P := by
    have hsq : Q ^ 2 ≤ (Real.sqrt 3 * P) ^ 2 := by rw [mul_pow, hs3_sq]; exact hQ
    nlinarith [mul_nonneg hs3_pos.le hP.le]
  have ht2_le : Real.arctan ((Q - Real.sqrt 3 * P) / (P ^ 2 + Q ^ 2)) ≤ 0 := by
    rw [← Real.arctan_zero]
    exact Real.arctan_mono (div_nonpos_of_nonpos_of_nonneg (by linarith) hK_pos.le)
  have h4P : 4 * P ≤ 1 := by linarith [le_trans hP_le (min_le_left _ _)]
  have ht1_ge : Real.sqrt 3 ≤ (Q + Real.sqrt 3 * P) / (P ^ 2 + Q ^ 2) := by
    rw [le_div_iff₀ hK_pos]
    calc
      Real.sqrt 3 * (P ^ 2 + Q ^ 2) ≤ Real.sqrt 3 * (4 * P ^ 2) := by gcongr; linarith
      _ = Real.sqrt 3 * P * (4 * P) := by ring
      _ ≤ Real.sqrt 3 * P * 1 := by gcongr
      _ ≤ Q + Real.sqrt 3 * P := by linarith
  have hat1 : Real.pi / 3 ≤ Real.arctan ((Q + Real.sqrt 3 * P) / (P ^ 2 + Q ^ 2)) := by
    rw [← Real.arctan_sqrt_three]; exact Real.arctan_mono ht1_ge
  have hmul : 2 * Real.sqrt 3 * P ≤ Real.pi / 6 := by
    have hP2 := le_trans hP_le (min_le_right _ _)
    linarith [(le_div_iff₀ (by positivity : 0 < 12 * Real.sqrt 3)).1 hP2]
  have htail : 2 * Real.sqrt 3 * P / (1 + P ^ 2 + Q ^ 2) ≤ Real.pi / 6 :=
    le_trans (div_le_self (by positivity) (by nlinarith)) hmul
  rw [rossbyModifiedKernel_apply, rossbyExtraKernel_apply]
  linarith

private lemma rossbyModifiedKernel_cone_case2 {P Q : ℝ} (hP : 0 < P)
    (hP_le : P ≤ min (1 / 5) (Real.pi / (16 * Real.sqrt 3)))
    (hQ3 : 3 * P ^ 2 < Q ^ 2) (hQ4 : Q ^ 2 ≤ 4 * P ^ 2) :
    min (Real.pi / 8) (2 * Real.sqrt 3 / 3) * P ≤ rossbyModifiedKernel P Q := by
  rw [rossbyModifiedKernel_apply, rossbyExtraKernel_eq_arctan hP hQ3]
  let K : ℝ := P ^ 2 + Q ^ 2
  let D : ℝ := K ^ 2 + Q ^ 2 - 3 * P ^ 2
  let u : ℝ := 2 * Real.sqrt 3 * P * K / D
  have hK_gt : 4 * P ^ 2 < K := by dsimp only [K]; linarith
  have hK_le : K ≤ 5 * P ^ 2 := by dsimp only [K]; linarith
  have hD_pos : 0 < D := by
    dsimp only [D, K]
    have : 0 < (P ^ 2 + Q ^ 2) ^ 2 := by positivity
    linarith
  have hP_1_5 : P ≤ 1 / 5 := le_trans hP_le (min_le_left _ _)
  have hP_1 : P ≤ 1 := by linarith
  by_cases hu : 1 ≤ u
  · have harc : Real.pi / 4 ≤ Real.arctan u := by
      rw [← Real.arctan_one]; exact Real.arctan_mono hu
    have hmul : 2 * Real.sqrt 3 * P ≤ Real.pi / 8 := by
      have hP2 := le_trans hP_le (min_le_right _ _)
      linarith [(le_div_iff₀ (by positivity : 0 < 16 * Real.sqrt 3)).1 hP2]
    have htail : 2 * Real.sqrt 3 * P / (1 + P ^ 2 + Q ^ 2) ≤ Real.pi / 8 :=
      le_trans (div_le_self (by positivity) (by nlinarith)) hmul
    have hP8 : min (Real.pi / 8) (2 * Real.sqrt 3 / 3) * P ≤ Real.pi / 8 :=
      le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hP.le)
        (mul_le_of_le_one_right (by positivity) hP_1)
    dsimp only [u, D, K] at harc; linarith
  · push Not at hu
    have hu_nn : 0 ≤ u := by dsimp only [u]; positivity
    have hK2_le : K ^ 2 ≤ P ^ 2 := by
      have h25 : 25 * P ^ 2 ≤ 1 := by nlinarith
      have hK2 : K ^ 2 ≤ (5 * P ^ 2) ^ 2 :=
        pow_le_pow_left₀ (by dsimp only [K]; positivity) hK_le 2
      nlinarith [sq_nonneg P]
    have hD_le : D ≤ 2 * P ^ 2 := by dsimp only [D]; linarith
    have hu_ge : 4 * Real.sqrt 3 * P ≤ u := by
      dsimp only [u]
      rw [le_div_iff₀ hD_pos]
      calc
        4 * Real.sqrt 3 * P * D ≤ 4 * Real.sqrt 3 * P * (2 * P ^ 2) := by gcongr
        _ = 2 * Real.sqrt 3 * P * (4 * P ^ 2) := by ring
        _ ≤ 2 * Real.sqrt 3 * P * K := by gcongr
    have harc : 2 / 3 * u ≤ Real.arctan u := by
      have hsub := arctan_sub_self_le_cube hu_nn
      have hu2 : u ^ 2 ≤ 1 := by nlinarith
      have hu3 : u ^ 3 ≤ u := by nlinarith [hu_nn]
      linarith
    have htail : 2 * Real.sqrt 3 * P / (1 + P ^ 2 + Q ^ 2) ≤ 2 * Real.sqrt 3 * P :=
      div_le_self (by positivity) (by nlinarith)
    have hmin : min (Real.pi / 8) (2 * Real.sqrt 3 / 3) * P ≤ (2 * Real.sqrt 3 / 3) * P :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hP.le
    dsimp only [u, D, K] at harc hu_ge
    linarith

private lemma rossbyModifiedKernel_cone_case3 {M' P Q : ℝ}
    (hP : 0 < P) (hP1 : P ≤ 1) (hQ0 : 0 ≤ Q) (hQM : Q ≤ M' * P) (hQ4 : 4 * P ^ 2 < Q ^ 2) :
    let A₁ := 1 + M' ^ 2
    (8 * Real.sqrt 3 / (((A₁ ^ 2 + A₁) ^ 2 + 4 * A₁ ^ 2) * (1 + A₁))) * P ≤
      rossbyModifiedKernel P Q := by
  dsimp only
  have hQ3 : 3 * P ^ 2 < Q ^ 2 := by nlinarith
  rw [rossbyModifiedKernel_apply, rossbyExtraKernel_eq_arctan hP hQ3]
  let A₁ : ℝ := 1 + M' ^ 2
  let K : ℝ := P ^ 2 + Q ^ 2
  let D : ℝ := K ^ 2 + Q ^ 2 - 3 * P ^ 2
  let u : ℝ := 2 * Real.sqrt 3 * P * K / D
  have hD_pos : 0 < D := by
    dsimp only [D, K]
    have : 0 < (P ^ 2 + Q ^ 2) ^ 2 := by positivity
    linarith
  have hu_pos : 0 < u := by dsimp only [u]; positivity
  have hdiff := rossbyModified_rational_case2_diff hP hQ3
  dsimp only at hdiff
  have harc := arctan_gt_three_div hu_pos
  have hQ2_le : Q ^ 2 ≤ M' ^ 2 * P ^ 2 := by nlinarith
  have hK_le : K ≤ A₁ * P ^ 2 := by dsimp only [K, A₁]; linarith
  have hP2_1 : P ^ 2 ≤ 1 := by nlinarith
  have hA1_pos : 0 < A₁ := by dsimp only [A₁]; positivity
  have hK_le_A1 : K ≤ A₁ := by nlinarith [hA1_pos]
  have hK2_le : K ^ 2 ≤ A₁ ^ 2 * P ^ 2 := by
    have h1 : K ^ 2 ≤ (A₁ * P ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by dsimp only [K]; positivity) hK_le 2
    nlinarith [sq_nonneg A₁]
  have hD_le : D ≤ (A₁ ^ 2 + A₁) * P ^ 2 := by
    dsimp only [D]
    have : Q ^ 2 ≤ A₁ * P ^ 2 := by dsimp only [A₁]; nlinarith [sq_nonneg P]
    linarith [sq_nonneg P]
  have hden_le : (D ^ 2 + 4 * P ^ 2 * K ^ 2) * (1 + P ^ 2 + Q ^ 2) ≤
      ((A₁ ^ 2 + A₁) ^ 2 + 4 * A₁ ^ 2) * (1 + A₁) * P ^ 4 := by
    have hD2 : D ^ 2 ≤ ((A₁ ^ 2 + A₁) * P ^ 2) ^ 2 := pow_le_pow_left₀ hD_pos.le hD_le 2
    have h1 : D ^ 2 + 4 * P ^ 2 * K ^ 2 ≤ ((A₁ ^ 2 + A₁) ^ 2 + 4 * A₁ ^ 2) * P ^ 4 := by
      nlinarith [sq_nonneg P]
    have h2 : 1 + P ^ 2 + Q ^ 2 ≤ 1 + A₁ := by dsimp only [K] at hK_le_A1; linarith
    calc
      (D ^ 2 + 4 * P ^ 2 * K ^ 2) * (1 + P ^ 2 + Q ^ 2)
        ≤ (((A₁ ^ 2 + A₁) ^ 2 + 4 * A₁ ^ 2) * P ^ 4) * (1 + A₁) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = ((A₁ ^ 2 + A₁) ^ 2 + 4 * A₁ ^ 2) * (1 + A₁) * P ^ 4 := by ring
  have hnum_ge : 8 * Real.sqrt 3 * P ^ 5 ≤ 8 * Real.sqrt 3 * P ^ 3 * (Q ^ 2 - 3 * P ^ 2) := by
    have : P ^ 2 ≤ Q ^ 2 - 3 * P ^ 2 := by linarith
    calc
      8 * Real.sqrt 3 * P ^ 5 = 8 * Real.sqrt 3 * P ^ 3 * P ^ 2 := by ring
      _ ≤ 8 * Real.sqrt 3 * P ^ 3 * (Q ^ 2 - 3 * P ^ 2) := by gcongr
  have hdiv : (8 * Real.sqrt 3 * P ^ 5) /
      (((A₁ ^ 2 + A₁) ^ 2 + 4 * A₁ ^ 2) * (1 + A₁) * P ^ 4) ≤
      8 * Real.sqrt 3 * P ^ 3 * (Q ^ 2 - 3 * P ^ 2) /
        ((D ^ 2 + 4 * P ^ 2 * K ^ 2) * (1 + P ^ 2 + Q ^ 2)) :=
    div_le_div₀ (by positivity) hnum_ge (by positivity) hden_le
  have hlhs : (8 * Real.sqrt 3 * P ^ 5) /
      (((A₁ ^ 2 + A₁) ^ 2 + 4 * A₁ ^ 2) * (1 + A₁) * P ^ 4) =
      (8 * Real.sqrt 3 / (((A₁ ^ 2 + A₁) ^ 2 + 4 * A₁ ^ 2) * (1 + A₁))) * P := by
    field_simp [hP.ne']
  dsimp only [u, D, K] at harc hdiv; linarith

private lemma exists_rossbyModified_cone_lower_bound {P_max M' : ℝ}
    (hP_max : 0 < P_max) (hM' : 0 ≤ M') :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ P Q : ℝ, 0 < P → P ≤ P_max → 0 ≤ Q → Q ≤ M' * P →
      K₀ * P ≤ rossbyModifiedKernel P Q := by
  let P₀ : ℝ := min (min (1 / 5) (Real.pi / (16 * Real.sqrt 3))) P_max
  have hP₀_pos : 0 < P₀ := lt_min (lt_min (by norm_num) (by positivity)) hP_max
  have hP₀_le_max : P₀ ≤ P_max := min_le_right _ _
  have hP₀_1 : P₀ ≤ min (1 / 5) (Real.pi / (16 * Real.sqrt 3)) := min_le_left _ _
  have hP₀_14 : P₀ ≤ min (1 / 4) (Real.pi / (12 * Real.sqrt 3)) := by
    refine le_min (by linarith [le_trans hP₀_1 (min_le_left _ _)]) ?_
    exact le_trans (le_trans hP₀_1 (min_le_right _ _))
      (div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by gcongr; norm_num))
  have hP₀_le_1 : P₀ ≤ 1 := by linarith [le_trans hP₀_1 (min_le_left _ _)]
  let S : Set (ℝ × ℝ) := Icc P₀ P_max ×ˢ Icc 0 (M' * P_max)
  have hS_compact : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hS_ne : S.Nonempty := ⟨(P₀, 0), ⟨le_rfl, hP₀_le_max⟩, ⟨le_rfl, mul_nonneg hM' hP_max.le⟩⟩
  have hcont : ContinuousOn (fun x : ℝ × ℝ ↦ rossbyModifiedKernel x.1 x.2) S := by
    simp_rw [rossbyModifiedKernel_apply, rossbyExtraKernel_apply]
    have hden1 : ∀ x ∈ S, x.1 ^ 2 + x.2 ^ 2 ≠ 0 := fun x hx ↦ by
      have : 0 < x.1 := lt_of_lt_of_le hP₀_pos hx.1.1; positivity
    refine ContinuousOn.sub (ContinuousOn.sub ?_ ?_) ?_
    · exact Real.continuous_arctan.comp_continuousOn
        ((continuousOn_snd.add (continuousOn_const.mul continuousOn_fst)).div
          ((continuousOn_fst.pow 2).add (continuousOn_snd.pow 2)) hden1)
    · exact Real.continuous_arctan.comp_continuousOn
        ((continuousOn_snd.sub (continuousOn_const.mul continuousOn_fst)).div
          ((continuousOn_fst.pow 2).add (continuousOn_snd.pow 2)) hden1)
    · exact (continuousOn_const.mul continuousOn_fst).div
        ((continuousOn_const.add (continuousOn_fst.pow 2)).add (continuousOn_snd.pow 2))
        fun _ _ ↦ by positivity
  obtain ⟨x_min, hx_mem, hx_min⟩ := hS_compact.exists_isMinOn hS_ne hcont
  let K₄ : ℝ := rossbyModifiedKernel x_min.1 x_min.2
  have hK₄_pos : 0 < K₄ := rossbyModifiedKernel_pos_of_pos (lt_of_lt_of_le hP₀_pos hx_mem.1.1)
  let A₁ : ℝ := 1 + M' ^ 2
  let c₃ : ℝ := 8 * Real.sqrt 3 / (((A₁ ^ 2 + A₁) ^ 2 + 4 * A₁ ^ 2) * (1 + A₁))
  have hc₃_pos : 0 < c₃ := by dsimp only [c₃, A₁]; positivity
  let K₀ : ℝ := min (min (Real.pi / 6) (min (Real.pi / 8) (2 * Real.sqrt 3 / 3)))
    (min c₃ (K₄ / P_max))
  refine ⟨K₀, by dsimp only [K₀]; positivity, fun P Q hP hPP hQ0 hQM ↦ ?_⟩
  by_cases hPP₀ : P ≤ P₀
  · have hP_1 : P ≤ 1 := le_trans hPP₀ hP₀_le_1
    rcases le_or_gt (Q ^ 2) (3 * P ^ 2) with hQ3 | hQ3
    · have h1 := rossbyModifiedKernel_cone_case1 hP (le_trans hPP₀ hP₀_14) hQ0 hQ3
      have hK0 : K₀ ≤ Real.pi / 6 := le_trans (min_le_left _ _) (min_le_left _ _)
      exact le_trans (le_trans (mul_le_mul_of_nonneg_right hK0 hP.le)
        (mul_le_of_le_one_right (by positivity) hP_1)) h1
    · rcases le_or_gt (Q ^ 2) (4 * P ^ 2) with hQ4 | hQ4
      · have h1 := rossbyModifiedKernel_cone_case2 hP (le_trans hPP₀ hP₀_1) hQ3 hQ4
        have hK0 : K₀ ≤ min (Real.pi / 8) (2 * Real.sqrt 3 / 3) :=
          le_trans (min_le_left _ _) (min_le_right _ _)
        exact le_trans (mul_le_mul_of_nonneg_right hK0 hP.le) h1
      · have h1 := rossbyModifiedKernel_cone_case3 hP hP_1 hQ0 hQM hQ4
        have hK0 : K₀ ≤ c₃ := le_trans (min_le_right _ _) (min_le_left _ _)
        exact le_trans (mul_le_mul_of_nonneg_right hK0 hP.le) h1
  · push Not at hPP₀
    have hmem : (P, Q) ∈ S :=
      ⟨⟨hPP₀.le, hPP⟩, ⟨hQ0, le_trans hQM (mul_le_mul_of_nonneg_left hPP hM')⟩⟩
    have h1 : K₄ ≤ rossbyModifiedKernel P Q := isMinOn_iff.1 hx_min (P, Q) hmem
    have hK0 : K₀ ≤ K₄ / P_max := le_trans (min_le_right _ _) (min_le_right _ _)
    have h3 : (K₄ / P_max) * P ≤ K₄ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hP_max]; exact mul_le_mul_of_nonneg_left hPP hK₄_pos.le
    exact le_trans (le_trans (mul_le_mul_of_nonneg_right hK0 hP.le) h3) h1

/-- Off-$q$-axis cone blowup: for any slope bound $M \ge 0$, the
invariant-per-energy ratio satisfies $\tilde\varphi(p, q) / \omega_{\mathrm{Pade}}(p, q) \ge
c_0 / p^2 \to +\infty$ uniformly on the cone $|q| \le M |p|$, $0 < |p| \le 1$. -/
theorem extraPerEnergyRatio_cone_blowup {f β A c M : ℝ}
    (hf : 0 < f) (hβ : 0 < β) (hA : 0 < A) (hc : 0 < c) (hM : 0 ≤ M) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ p q : ℝ, p ≠ 0 → |p| ≤ 1 → |q| ≤ M * |p| →
      c₀ / p ^ 2 ≤ extraPerEnergyRatio f β A c p q := by
  have hm_pos : 0 < magRossbyRadius f β A c := magRossbyRadius_pos hf hβ hA hc
  have hα_pos : 0 < anisotropyRatio A c := anisotropyRatio_pos hc.ne'
  obtain ⟨m, hm_eq⟩ : ∃ m : ℝ, m = magRossbyRadius f β A c := ⟨_, rfl⟩
  obtain ⟨α, hα_eq⟩ : ∃ α : ℝ, α = anisotropyRatio A c := ⟨_, rfl⟩
  have hm_pos' : 0 < m := by rw [hm_eq]; exact hm_pos
  have hα_pos' : 0 < α := by rw [hα_eq]; exact hα_pos
  let sα : ℝ := Real.sqrt α
  have hs_pos : 0 < sα := Real.sqrt_pos.2 hα_pos'
  obtain ⟨K₀, hK₀_pos, hK₀_le⟩ :=
    exists_rossbyModified_cone_lower_bound (mul_pos hm_pos' hs_pos) (div_nonneg hM hs_pos.le)
  let M' : ℝ := M / sα
  let c₀ : ℝ := K₀ * β * m / (A ^ 2 * sα * (1 + M' ^ 2))
  refine ⟨c₀, by dsimp only [c₀, M']; positivity, fun p q hp hp1 hqM ↦ ?_⟩
  have heven_p : extraPerEnergyRatio f β A c |p| q = extraPerEnergyRatio f β A c p q := by
    rcases le_total 0 p with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, extraPerEnergyRatio_even_fst hf.ne' hβ.ne' hA.ne' hc.ne']
  have heven_q : extraPerEnergyRatio f β A c |p| |q| = extraPerEnergyRatio f β A c |p| q := by
    rcases le_total 0 q with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, extraPerEnergyRatio_even_snd hf.ne' hβ.ne' hA.ne' hc.ne']
  rw [← heven_p, ← heven_q, ← sq_abs p]
  have hp_pos : 0 < |p| := abs_pos.2 hp
  let P : ℝ := m * sα * |p|
  let Q : ℝ := m * |q|
  have hP_pos : 0 < P := by dsimp only [P]; positivity
  have hPP : P ≤ m * sα := mul_le_of_le_one_right (by positivity) hp1
  have hQ0 : 0 ≤ Q := by dsimp only [Q]; positivity
  have hQM : Q ≤ M' * P := by
    dsimp only [Q, M', P]
    rw [show M / sα * (m * sα * |p|) = m * (M * |p|) by field_simp [hs_pos.ne']]
    exact mul_le_mul_of_nonneg_left hqM hm_pos'.le
  have hnum : K₀ * P ≤ rossbyModifiedKernel P Q := hK₀_le P Q hP_pos hPP hQ0 hQM
  have hω_pos : 0 < rossbyFreq P Q := by rw [rossbyFreq_apply]; positivity
  have hω_le : rossbyFreq P Q ≤ (1 + M' ^ 2) * P ^ 3 := by
    rw [rossbyFreq_apply]
    have hQ2 : Q ^ 2 ≤ M' ^ 2 * P ^ 2 := by nlinarith [div_nonneg hM hs_pos.le]
    refine le_trans (div_le_self (by positivity) (by nlinarith)) ?_
    nlinarith [hP_pos]
  rw [extraPerEnergyRatio_apply,
    modifiedExtraKernel_eq_rossbyModifiedKernel hf.ne' hβ.ne' hA.ne' hc.ne',
    padeSlowFreq_rescale hf.ne' hβ.ne' hA.ne' hc.ne']
  rw [← hm_eq, ← hα_eq]
  change c₀ / |p| ^ 2 ≤
    rossbyModifiedKernel P Q / ((A ^ 2 / (β * m ^ 3 * sα)) * rossbyFreq P Q)
  have hpref_pos : 0 < A ^ 2 / (β * m ^ 3 * sα) := by positivity
  rw [le_div_iff₀ (mul_pos hpref_pos hω_pos)]
  calc
    c₀ / |p| ^ 2 * (A ^ 2 / (β * m ^ 3 * sα) * rossbyFreq P Q)
      ≤ c₀ / |p| ^ 2 * (A ^ 2 / (β * m ^ 3 * sα) * ((1 + M' ^ 2) * P ^ 3)) := by gcongr
    _ = K₀ * P := by
        dsimp only [c₀, P]
        field_simp [hp_pos.ne', hm_pos'.ne', hs_pos.ne', hA.ne', hβ.ne']
    _ ≤ rossbyModifiedKernel P Q := hnum

/-! ### Characteristic length scales (`\label{cond}`, `\label{cond1}`–`\label{cond3}`) -/

/-- The third scale condition $\ell < \varepsilon R$ follows from $\mathsf{r} < \varepsilon R$
and $\mathsf{m} < \varepsilon R$ via $\ell = \sqrt{\mathsf{m}\,\mathsf{r}}$. -/
theorem magRhinesLength_lt_of_rossby_and_magRossby_lt {f β A c R ε : ℝ}
    (hf : 0 < f) (hβ : 0 < β) (hA : 0 < A) (hc : 0 < c) (hR : 0 < R) (hε : 0 < ε)
    (hr : rossbyRadius f c < ε * R) (hm : magRossbyRadius f β A c < ε * R) :
    magRhinesLength β A < ε * R := by
  rw [magRhinesLength_eq_sqrt_mul hf.ne' hc.ne', Real.sqrt_lt' (by positivity)]
  have hm_pos : 0 < magRossbyRadius f β A c := magRossbyRadius_pos hf hβ hA hc
  have hr_pos : 0 < rossbyRadius f c := by rw [rossbyRadius_apply]; positivity
  calc
    magRossbyRadius f β A c * rossbyRadius f c < (ε * R) * (ε * R) :=
      mul_lt_mul'' hm hr hm_pos.le hr_pos.le
    _ = (ε * R) ^ 2 := by ring

/-- Verification of the planetary-core scale separation conditions: for Earth's outer core
parameters ($R = 3475\text{ km}$ and
$\mathsf{r} = \mathsf{m} = 90\text{ km}$), the magnetic length scale satisfies
$\ell = 90\text{ km}$ and all three length scales lie below $R / 30 \ll R$. -/
theorem earth_core_scales_satisfy_conditions {f β A c R : ℝ}
    (hf : 0 < f) (hβ : 0 < β) (hA : 0 < A) (hc : 0 < c)
    (hR : R = 3475) (hr : rossbyRadius f c = 90) (hm : magRossbyRadius f β A c = 90) :
    magRhinesLength β A = 90 ∧
      rossbyRadius f c / R < 1 / 30 ∧
      magRossbyRadius f β A c / R < 1 / 30 ∧
      magRhinesLength β A / R < 1 / 30 := by
  have hl : magRhinesLength β A = 90 := by
    rw [magRhinesLength_eq_sqrt_mul hf.ne' hc.ne', hm, hr, ← sq, Real.sqrt_sq (by norm_num)]
  have hR_pos : 0 < R := by rw [hR]; norm_num
  have hr_lt : rossbyRadius f c < (1 / 30 : ℝ) * R := by rw [hr, hR]; norm_num
  have hm_lt : magRossbyRadius f β A c < (1 / 30 : ℝ) * R := by rw [hm, hR]; norm_num
  have hl_lt : magRhinesLength β A < (1 / 30 : ℝ) * R :=
    magRhinesLength_lt_of_rossby_and_magRossby_lt hf hβ hA hc hR_pos (by norm_num) hr_lt hm_lt
  exact ⟨hl, (div_lt_iff₀ hR_pos).2 hr_lt, (div_lt_iff₀ hR_pos).2 hm_lt,
    (div_lt_iff₀ hR_pos).2 hl_lt⟩

/-- Joint non-vacuity witness for Earth's outer core scale parameters
($f = 1, \beta = 1, A = 8100, c = 90$), realizing
$\mathsf{r} = \mathsf{m} = \ell = 90$. -/
theorem exists_earth_core_scale_params :
    ∃ f β A c : ℝ, 0 < f ∧ 0 < β ∧ 0 < A ∧ 0 < c ∧
      rossbyRadius f c = 90 ∧ magRossbyRadius f β A c = 90 ∧ magRhinesLength β A = 90 := by
  refine ⟨1, 1, 8100, 90, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · rw [rossbyRadius_apply]; norm_num
  · rw [magRossbyRadius_apply]; norm_num
  · rw [magRhinesLength_apply, div_one, show (8100 : ℝ) = 90 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]

end Papers.arxiv_2607_07654
