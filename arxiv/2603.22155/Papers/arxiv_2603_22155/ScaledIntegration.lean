module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhankun Luo, M. Berk Sahin, Antesh
   Upadhyay, Behzad Sharif, Abolfazl Hashemi, "RAMPAGE: RAndomized Mid-Point for debiAsed
   Gradient Extrapolation", arXiv:2603.22155 (v2), https://arxiv.org/abs/2603.22155. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_22155.GeneralizedLipschitzAndGap
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Positivity

/-!
# Scaled Integration: Conservative vs. Non-Conservative Vector Fields

Formalization of Appendix D (`app:scale`, `arXiv.tex` lines 580–630) of `arXiv:2603.22155v2`,
analyzing `scaledLineIntegral F c η θ` for linear conservative (`H† = H ≥ 0`) and skew-adjoint
(`S† = -S`) operators and proving strict global optimality of the scaling factor `c = 2`.

## Main declarations

- `scaledLineIntegral_continuousLinearMap`: exact formula `T θ - (c η / 2) • T (T θ)`.
- `app_scale_conservative_scalar`, `app_scale_conservative_scalar_iff_max`: scalar spectral
  stability `-1 ≤ P_c(λ) ≤ 1` on `[0, L]`.
- `reid_inequality_of_isSelfAdjoint`, `app_scale_conservative_hilbert`: Reid inequality and
  Hilbert-space contraction for positive self-adjoint `H` when `1/4 ≤ c`, `0 ≤ η ≤ 2 / (c L)`.
- `app_scale_skew_energy_identity`, `app_scale_skew_contraction`: exact energy identity and
  contraction for skew-adjoint `S` when `1 < c` and `0 ≤ η ≤ 2 √(c - 1) / (c L)`.
- `app_scale_opt_deriv`, `app_scale_opt_max`: derivative of `g(c) = 2 √(c - 1) / c` on `(1, ∞)`
  and proof that `c = 2` is the unique global maximizer.

## Source correspondence

Read against `arXiv.tex` (`arXiv:2603.22155v2`):
- Appendix D (`app:scale`, lines 580–630):
  - Linear scaled integral (line 589): `scaledLineIntegral_continuousLinearMap`.
  - Conservative scalar spectral bound & Hilbert contraction (lines 587–603):
    `app_scale_conservative_scalar`, `app_scale_conservative_scalar_iff_max`,
    `reid_inequality_of_isSelfAdjoint`, `app_scale_conservative_hilbert`.
  - Skew-adjoint energy identity & contraction (lines 605–625, `eq:scale_step_bound`):
    `app_scale_skew_energy_identity`, `app_scale_skew_contraction`.
  - Optimality of `c = 2` (lines 626–630): `app_scale_opt_deriv`, `app_scale_opt_max`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2603_22155

section ScaledIntegration

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Exact evaluation of `scaledLineIntegral` on any continuous linear operator `T`, yielding
`T θ - (c * η / 2) • T (T θ)`. -/
theorem scaledLineIntegral_continuousLinearMap (T : E →L[ℝ] E) (c η : ℝ) (θ : E) :
    scaledLineIntegral (fun x ↦ T x) c η θ = T θ - ((c * η / 2) • T (T θ)) := by
  have hint : IntervalIntegrable (fun s : ℝ ↦ θ - (c * η * s) • T θ) volume 0 1 :=
    (continuous_const.sub
      ((continuous_const.mul continuous_id).smul continuous_const)).intervalIntegrable 0 1
  rw [scaledLineIntegral_def, T.intervalIntegral_comp_comm hint]
  have hp1 : IntervalIntegrable (fun _ : ℝ ↦ θ) volume 0 1 := intervalIntegrable_const
  have hp2 : IntervalIntegrable (fun s : ℝ ↦ (c * η * s) • T θ) volume 0 1 :=
    ((continuous_const.mul continuous_id).smul continuous_const).intervalIntegrable 0 1
  rw [intervalIntegral.integral_sub hp1 hp2, intervalIntegral.integral_const,
    intervalIntegral.integral_smul_const, intervalIntegral.integral_const_mul, integral_id]
  simp only [sub_zero, one_smul, one_pow, zero_pow (by decide : 2 ≠ 0), map_sub, map_smul]
  congr 2
  ring

/-- Scalar spectral stability of `P_c(λ) = 1 - η λ + c η² λ² / 2`: conditions `1/4 ≤ c`,
`0 ≤ η`, and `η ≤ 2 / (c L)` guarantee `-1 ≤ P_c(λ) ≤ 1` for all `λ ∈ [0, L]`. -/
theorem app_scale_conservative_scalar {c η L : ℝ} (hc : 1 / 4 ≤ c) (hη0 : 0 ≤ η) (hL : 0 < L)
    (hηL : η ≤ 2 / (c * L)) :
    ∀ lam ∈ Icc (0 : ℝ) L,
      (-1 : ℝ) ≤ 1 - η * lam + c * η ^ 2 * lam ^ 2 / 2 ∧
        1 - η * lam + c * η ^ 2 * lam ^ 2 / 2 ≤ 1 := by
  have hc_pos : 0 < c := by linarith
  have hmul : η * L ≤ 2 / c := by
    have h := mul_le_mul_of_nonneg_right hηL hL.le
    calc η * L ≤ 2 / (c * L) * L := h
      _ = 2 / c := by field_simp [hc_pos.ne', hL.ne']
  intro lam hlam
  constructor
  · have hq : 2 - η * lam + c * η ^ 2 * lam ^ 2 / 2 =
        (2 - 1 / (2 * c)) + (c * η * lam - 1) ^ 2 / (2 * c) := by
      field_simp [hc_pos.ne']; ring
    have h1 : 0 ≤ 2 - 1 / (2 * c) := by
      rw [sub_nonneg, div_le_iff₀ (by positivity)]
      linarith
    have h2 : 0 ≤ (c * η * lam - 1) ^ 2 / (2 * c) := div_nonneg (sq_nonneg _) (by positivity)
    linarith
  · have hηlam : η * lam ≤ 2 / c := (mul_le_mul_of_nonneg_left hlam.2 hη0).trans hmul
    have hcηlam : c * η * lam ≤ 2 := by
      have := mul_le_mul_of_nonneg_left hηlam hc_pos.le
      rw [mul_div_cancel₀ 2 hc_pos.ne'] at this
      linarith
    have hnonneg : 0 ≤ η * lam * (2 - c * η * lam) :=
      mul_nonneg (mul_nonneg hη0 hlam.1) (by linarith)
    nlinarith

/-- Sharp characterization of uniform scalar stability for `P_c(λ)`: for `0 < c, L`,
`-1 ≤ P_c(λ) ≤ 1` holds across all `η ∈ (0, 2/(c L)]` and `λ ∈ [0, L]` if and only if `1/4 ≤ c`;
for fixed `η > 0`, `P_c(λ) ≤ 1` on `[0, L]` holds if and only if `η ≤ 2 / (c L)`. -/
theorem app_scale_conservative_scalar_iff_max {c L : ℝ} (hc : 0 < c) (hL : 0 < L) :
    ((∀ η ∈ Ioc (0 : ℝ) (2 / (c * L)), ∀ lam ∈ Icc (0 : ℝ) L,
        (-1 : ℝ) ≤ 1 - η * lam + c * η ^ 2 * lam ^ 2 / 2 ∧
          1 - η * lam + c * η ^ 2 * lam ^ 2 / 2 ≤ 1) ↔
      1 / 4 ≤ c) ∧
      (∀ η : ℝ, 0 < η →
        ((∀ lam ∈ Icc (0 : ℝ) L, 1 - η * lam + c * η ^ 2 * lam ^ 2 / 2 ≤ 1) ↔
          η ≤ 2 / (c * L))) := by
  constructor
  · constructor
    · intro h
      have hη_mem : 2 / (c * L) ∈ Ioc (0 : ℝ) (2 / (c * L)) :=
        ⟨div_pos two_pos (mul_pos hc hL), le_rfl⟩
      have hlam_mem : L / 2 ∈ Icc (0 : ℝ) L := ⟨by linarith, by linarith⟩
      have hpt := (h (2 / (c * L)) hη_mem (L / 2) hlam_mem).1
      have heval : 1 - (2 / (c * L)) * (L / 2) + c * (2 / (c * L)) ^ 2 * (L / 2) ^ 2 / 2 =
          1 - 1 / (2 * c) := by
        field_simp [hc.ne', hL.ne']; ring
      rw [heval] at hpt
      have hle : 1 / (2 * c) ≤ 2 := by linarith
      rw [div_le_iff₀ (by positivity)] at hle
      linarith
    · intro hc4 η hη lam hlam
      exact app_scale_conservative_scalar hc4 hη.1.le hL hη.2 lam hlam
  · intro η hη
    constructor
    · intro h
      have hL_bd := h L ⟨hL.le, le_rfl⟩
      have hcL : 0 < c * L := mul_pos hc hL
      rw [le_div_iff₀ hcL]
      nlinarith [mul_pos hη hL]
    · intro hηL lam hlam
      have hmul : η * L ≤ 2 / c := by
        have h := mul_le_mul_of_nonneg_right hηL hL.le
        calc η * L ≤ 2 / (c * L) * L := h
          _ = 2 / c := by field_simp [hc.ne', hL.ne']
      have hcηlam : c * η * lam ≤ 2 := by
        have h := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hlam.2 hη.le).trans hmul)
          hc.le
        rw [mul_div_cancel₀ 2 hc.ne'] at h
        linarith
      have hnonneg : 0 ≤ η * lam * (2 - c * η * lam) :=
        mul_nonneg (mul_nonneg hη.le hlam.1) (by linarith)
      nlinarith

/-- Reid's inequality for positive self-adjoint bounded linear operators on a real Hilbert space:
if `H` is self-adjoint, `0 ≤ ⟪H v, v⟫`, and `‖H v‖ ≤ L ‖v‖`, then `‖H v‖² ≤ L ⟪H v, v⟫`. -/
theorem reid_inequality_of_isSelfAdjoint {H : E →L[ℝ] E} (hsa : IsSelfAdjoint H)
    (hpos : ∀ v : E, 0 ≤ ⟪H v, v⟫_ℝ) {L : ℝ} (hL : 0 ≤ L) (hbd : ∀ v : E, ‖H v‖ ≤ L * ‖v‖)
    (v : E) :
    ‖H v‖ ^ 2 ≤ L * ⟪H v, v⟫_ℝ := by
  have hsym : ∀ x y : E, ⟪H x, y⟫_ℝ = ⟪x, H y⟫_ℝ :=
    fun x y ↦ ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hsa x y
  have hquad : ∀ s : ℝ, 0 ≤ L * ‖H v‖ ^ 2 - 2 * s * ‖H v‖ ^ 2 + s ^ 2 * ⟪H v, v⟫_ℝ := by
    intro s
    have h0 := hpos (H v - s • v)
    have hexp : ⟪H (H v - s • v), H v - s • v⟫_ℝ =
        ⟪H (H v), H v⟫_ℝ - 2 * s * ‖H v‖ ^ 2 + s ^ 2 * ⟪H v, v⟫_ℝ := by
      simp only [map_sub, map_smul, inner_sub_left, inner_sub_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hsym (H v) v]
      ring
    have hcub : ⟪H (H v), H v⟫_ℝ ≤ L * ‖H v‖ ^ 2 := by
      calc ⟪H (H v), H v⟫_ℝ ≤ ‖H (H v)‖ * ‖H v‖ := real_inner_le_norm _ _
        _ ≤ (L * ‖H v‖) * ‖H v‖ := mul_le_mul_of_nonneg_right (hbd (H v)) (norm_nonneg _)
        _ = L * ‖H v‖ ^ 2 := by ring
    linarith
  by_cases hhv : ⟪H v, v⟫_ℝ = 0
  · have h1 := hquad (L + 1)
    rw [hhv, mul_zero, add_zero] at h1
    have hnorm0 : ‖H v‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖H v‖, hL]
    rw [hnorm0, hhv, mul_zero]
  · have hhv_pos : 0 < ⟪H v, v⟫_ℝ := lt_of_le_of_ne (hpos v) (Ne.symm hhv)
    have h1 := hquad (‖H v‖ ^ 2 / ⟪H v, v⟫_ℝ)
    have hsimp : -2 * (‖H v‖ ^ 2 / ⟪H v, v⟫_ℝ) * ‖H v‖ ^ 2 +
        (‖H v‖ ^ 2 / ⟪H v, v⟫_ℝ) ^ 2 * ⟪H v, v⟫_ℝ = -(‖H v‖ ^ 2) ^ 2 / ⟪H v, v⟫_ℝ := by
      field_simp [hhv_pos.ne']
      ring
    have h1' : 0 ≤ L * ‖H v‖ ^ 2 - (‖H v‖ ^ 2) ^ 2 / ⟪H v, v⟫_ℝ := by
      calc (0 : ℝ) ≤ L * ‖H v‖ ^ 2 - 2 * (‖H v‖ ^ 2 / ⟪H v, v⟫_ℝ) * ‖H v‖ ^ 2 +
              (‖H v‖ ^ 2 / ⟪H v, v⟫_ℝ) ^ 2 * ⟪H v, v⟫_ℝ := h1
        _ = L * ‖H v‖ ^ 2 +
              (-2 * (‖H v‖ ^ 2 / ⟪H v, v⟫_ℝ) * ‖H v‖ ^ 2 +
                (‖H v‖ ^ 2 / ⟪H v, v⟫_ℝ) ^ 2 * ⟪H v, v⟫_ℝ) := by ring
        _ = L * ‖H v‖ ^ 2 + (-(‖H v‖ ^ 2) ^ 2 / ⟪H v, v⟫_ℝ) := by rw [hsimp]
        _ = L * ‖H v‖ ^ 2 - (‖H v‖ ^ 2) ^ 2 / ⟪H v, v⟫_ℝ := by ring
    have h2 : (‖H v‖ ^ 2) ^ 2 ≤ L * ‖H v‖ ^ 2 * ⟪H v, v⟫_ℝ := by
      have := mul_le_mul_of_nonneg_right h1' hhv_pos.le
      rw [zero_mul, sub_mul, div_mul_cancel₀ _ hhv_pos.ne'] at this
      linarith
    rcases eq_or_lt_of_le (sq_nonneg ‖H v‖) with hsq0 | hsq_pos
    · rw [← hsq0]
      exact mul_nonneg hL hhv_pos.le
    · exact le_of_mul_le_mul_right (by
        calc ‖H v‖ ^ 2 * ‖H v‖ ^ 2 = (‖H v‖ ^ 2) ^ 2 := by ring
          _ ≤ L * ‖H v‖ ^ 2 * ⟪H v, v⟫_ℝ := h2
          _ = (L * ⟪H v, v⟫_ℝ) * ‖H v‖ ^ 2 := by ring) hsq_pos

/-- Hilbert-space non-expansiveness of the scaled line-integral step for positive self-adjoint
linear operators `H` satisfying `‖H v‖ ≤ L ‖v‖` whenever `1/4 ≤ c` and `0 ≤ η ≤ 2 / (c L)`. -/
theorem app_scale_conservative_hilbert {H : E →L[ℝ] E} (hsa : IsSelfAdjoint H)
    (hpos : ∀ v : E, 0 ≤ ⟪H v, v⟫_ℝ) {L c η : ℝ} (hL : 0 < L) (hc : 1 / 4 ≤ c) (hη0 : 0 ≤ η)
    (hηL : η ≤ 2 / (c * L)) (hbd : ∀ v : E, ‖H v‖ ≤ L * ‖v‖) (x : E) :
    ‖x - η • scaledLineIntegral (fun v ↦ H v) c η x‖ ≤ ‖x‖ := by
  have hc_pos : 0 < c := by linarith
  have hsym : ∀ u v : E, ⟪H u, v⟫_ℝ = ⟪u, H v⟫_ℝ :=
    fun u v ↦ ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hsa u v
  rw [scaledLineIntegral_continuousLinearMap]
  have hstep : x - η • (H x - (c * η / 2) • H (H x)) =
      x - η • H x + (c * η ^ 2 / 2) • H (H x) := by
    rw [smul_sub, smul_smul]; module
  rw [hstep]
  let T : E →L[ℝ] E := η • H
  let w : E := x - c • T x
  have hR_nn : ∀ u : E, 0 ≤ ⟪T u, u⟫_ℝ - (c / 2) * ‖T u‖ ^ 2 := by
    intro u
    have hreid := reid_inequality_of_isSelfAdjoint hsa hpos hL.le hbd u
    have hT_norm : ‖T u‖ ^ 2 = η ^ 2 * ‖H u‖ ^ 2 := by
      dsimp only [T]
      rw [smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hT_inner : ⟪T u, u⟫_ℝ = η * ⟪H u, u⟫_ℝ := by
      dsimp only [T]; rw [smul_apply, real_inner_smul_left]
    have hcηL : c * η * L ≤ 2 := by
      have hcL : 0 < c * L := mul_pos hc_pos hL
      have := mul_le_mul_of_nonneg_right hηL hcL.le
      rw [div_mul_cancel₀ 2 hcL.ne'] at this
      linarith
    have hbound : (c / 2) * η ^ 2 * ‖H u‖ ^ 2 ≤ η * ⟪H u, u⟫_ℝ := by
      calc (c / 2) * η ^ 2 * ‖H u‖ ^ 2
          ≤ (c / 2) * η ^ 2 * (L * ⟪H u, u⟫_ℝ) :=
            mul_le_mul_of_nonneg_left hreid (by positivity)
        _ = (c * η * L / 2) * (η * ⟪H u, u⟫_ℝ) := by ring
        _ ≤ 1 * (η * ⟪H u, u⟫_ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hη0 (hpos u))
        _ = η * ⟪H u, u⟫_ℝ := one_mul _
    rw [hT_inner, hT_norm]
    linarith
  have hTsym : ∀ u v : E, ⟪T u, v⟫_ℝ = ⟪u, T v⟫_ℝ := fun u v ↦ by
    dsimp only [T]
    rw [smul_apply, smul_apply, real_inner_smul_left, real_inner_smul_right, hsym]
  have hw_eq : ⟪T w, w⟫_ℝ - (c / 2) * ‖T w‖ ^ 2 =
      (⟪T x, x⟫_ℝ - 2 * c * ‖T x‖ ^ 2 + c ^ 2 * ⟪T (T x), T x⟫_ℝ) -
        (c / 2) * (‖T x‖ ^ 2 - 2 * c * ⟪T x, T (T x)⟫_ℝ + c ^ 2 * ‖T (T x)‖ ^ 2) := by
    have hTw : T w = T x - c • T (T x) := by dsimp only [w]; rw [map_sub, map_smul]
    have h1 : ⟪T w, w⟫_ℝ = ⟪T x, x⟫_ℝ - 2 * c * ‖T x‖ ^ 2 + c ^ 2 * ⟪T (T x), T x⟫_ℝ := by
      rw [hTw]
      dsimp only [w]
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left,
        real_inner_smul_right, real_inner_self_eq_norm_sq, hTsym (T x) x]
      ring
    have h2 : ‖T w‖ ^ 2 = ‖T x‖ ^ 2 - 2 * c * ⟪T x, T (T x)⟫_ℝ + c ^ 2 * ‖T (T x)‖ ^ 2 := by
      rw [hTw, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, real_inner_smul_right,
        mul_pow, sq_abs]
      ring
    rw [h1, h2]
  have h_id : ‖x‖ ^ 2 - ‖x - η • H x + (c * η ^ 2 / 2) • H (H x)‖ ^ 2 =
      (2 - 1 / (2 * c)) * (⟪T x, x⟫_ℝ - (c / 2) * ‖T x‖ ^ 2) +
        (1 / (2 * c)) * (⟪T w, w⟫_ℝ - (c / 2) * ‖T w‖ ^ 2) := by
    have h_step_T : x - η • H x + (c * η ^ 2 / 2) • H (H x) =
        x - T x + (c / 2) • T (T x) := by
      dsimp only [T]
      simp only [smul_apply, map_smul, smul_smul]
      congr 2; ring
    have h_xT2 : ⟪x, T (T x)⟫_ℝ = ‖T x‖ ^ 2 := by
      rw [← hTsym x (T x), real_inner_self_eq_norm_sq]
    have h_TT : ⟪T x, T (T x)⟫_ℝ = ⟪T (T x), T x⟫_ℝ := real_inner_comm _ _
    have h_lhs : ‖x - T x + (c / 2) • T (T x)‖ ^ 2 =
        ‖x‖ ^ 2 - 2 * ⟪T x, x⟫_ℝ + (c + 1) * ‖T x‖ ^ 2 - c * ⟪T (T x), T x⟫_ℝ +
          (c ^ 2 / 4) * ‖T (T x)‖ ^ 2 := by
      simp only [norm_add_sq_real, norm_sub_sq_real, inner_sub_left, real_inner_smul_right,
        norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_comm x (T x),
        h_xT2, h_TT]
      ring
    rw [h_step_T, h_lhs, hw_eq, h_TT]
    field_simp [hc_pos.ne']
    ring
  have hc1 : 0 ≤ 2 - 1 / (2 * c) := by
    rw [sub_nonneg, div_le_iff₀ (by positivity)]
    linarith
  have hc2 : 0 ≤ 1 / (2 * c) := by positivity
  have hsq_le : ‖x - η • H x + (c * η ^ 2 / 2) • H (H x)‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    have hrhs : 0 ≤ ‖x‖ ^ 2 - ‖x - η • H x + (c * η ^ 2 / 2) • H (H x)‖ ^ 2 := by
      rw [h_id]
      exact add_nonneg (mul_nonneg hc1 (hR_nn x)) (mul_nonneg hc2 (hR_nn w))
    linarith
  exact le_of_sq_le_sq hsq_le (norm_nonneg x)

/-- Exact squared-norm identity `‖x - η • scaledLineIntegral S c η x‖²` for a skew-adjoint
continuous linear operator `S† = -S`. -/
theorem app_scale_skew_energy_identity {S : E →L[ℝ] E} (hskew : S.adjoint = -S)
    (c η : ℝ) (x : E) :
    ‖x - η • scaledLineIntegral (fun v ↦ S v) c η x‖ ^ 2 =
      ‖x‖ ^ 2 - (c - 1) * η ^ 2 * ‖S x‖ ^ 2 + (c ^ 2 * η ^ 4 / 4) * ‖S (S x)‖ ^ 2 := by
  have hS_skew : ∀ u v : E, ⟪S u, v⟫_ℝ = -⟪u, S v⟫_ℝ := by
    intro u v
    calc ⟪S u, v⟫_ℝ = ⟪u, S.adjoint v⟫_ℝ := (S.adjoint_inner_right u v).symm
      _ = ⟪u, (-S) v⟫_ℝ := by rw [hskew]
      _ = -⟪u, S v⟫_ℝ := by simp [inner_neg_right]
  have hS_orth : ∀ u : E, ⟪u, S u⟫_ℝ = 0 := fun u ↦ by
    linarith [hS_skew u u, real_inner_comm (S u) u]
  have hS2 : ⟪x, S (S x)⟫_ℝ = -‖S x‖ ^ 2 := by
    have h := hS_skew x (S x)
    rw [real_inner_self_eq_norm_sq] at h
    linarith
  rw [scaledLineIntegral_continuousLinearMap]
  have hstep : x - η • (S x - (c * η / 2) • S (S x)) =
      x - η • S x + (c * η ^ 2 / 2) • S (S x) := by
    rw [smul_sub, smul_smul]; module
  simp only [hstep, norm_add_sq_real, norm_sub_sq_real, inner_sub_left,
    real_inner_smul_right, real_inner_smul_left, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, hS_orth x, hS_orth (S x), hS2]
  ring

/-- Hilbert-space non-expansiveness of the scaled line-integral step for skew-adjoint
continuous linear operators `S† = -S` when `1 < c` and `0 ≤ η ≤ 2 √(c - 1) / (c L)`. -/
theorem app_scale_skew_contraction {S : E →L[ℝ] E} (hskew : S.adjoint = -S) {L c η : ℝ}
    (hL : 0 < L) (hc : 1 < c) (hη0 : 0 ≤ η) (hηL : η ≤ 2 * Real.sqrt (c - 1) / (c * L))
    (hbd : ∀ v : E, ‖S v‖ ≤ L * ‖v‖) (x : E) :
    ‖x - η • scaledLineIntegral (fun v ↦ S v) c η x‖ ≤ ‖x‖ := by
  have hsq_id := app_scale_skew_energy_identity hskew c η x
  have hS2_le : ‖S (S x)‖ ^ 2 ≤ L ^ 2 * ‖S x‖ ^ 2 := by
    have h := hbd (S x)
    calc ‖S (S x)‖ ^ 2 ≤ (L * ‖S x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
      _ = L ^ 2 * ‖S x‖ ^ 2 := by ring
  have hcηL_sq : c ^ 2 * η ^ 2 * L ^ 2 / 4 ≤ c - 1 := by
    have hc_pos : 0 < c := by linarith
    have hcL_pos : 0 < c * L := mul_pos hc_pos hL
    have hmul : c * η * L ≤ 2 * Real.sqrt (c - 1) := by
      have h := mul_le_mul_of_nonneg_right hηL hcL_pos.le
      rw [div_mul_cancel₀ _ hcL_pos.ne'] at h
      linarith
    have hsq := pow_le_pow_left₀ (by positivity) hmul 2
    simp only [mul_pow, Real.sq_sqrt (by linarith : 0 ≤ c - 1)] at hsq
    linarith
  have hsq_le : ‖x - η • scaledLineIntegral (fun v ↦ S v) c η x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    have h1 : (c ^ 2 * η ^ 4 / 4) * ‖S (S x)‖ ^ 2 ≤ (c ^ 2 * η ^ 4 / 4) * (L ^ 2 * ‖S x‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hS2_le (by positivity)
    have h2 : (c ^ 2 * η ^ 4 / 4) * (L ^ 2 * ‖S x‖ ^ 2) ≤ (c - 1) * η ^ 2 * ‖S x‖ ^ 2 := by
      calc (c ^ 2 * η ^ 4 / 4) * (L ^ 2 * ‖S x‖ ^ 2)
          = (c ^ 2 * η ^ 2 * L ^ 2 / 4) * (η ^ 2 * ‖S x‖ ^ 2) := by ring
        _ ≤ (c - 1) * (η ^ 2 * ‖S x‖ ^ 2) := mul_le_mul_of_nonneg_right hcηL_sq (by positivity)
        _ = (c - 1) * η ^ 2 * ‖S x‖ ^ 2 := by ring
    linarith
  exact le_of_sq_le_sq hsq_le (norm_nonneg x)

/-- Exact derivative `(2 - c) / (c² √(c - 1))` of the stability threshold `2 √(c - 1) / c`
on `(1, ∞)`. -/
theorem app_scale_opt_deriv {c : ℝ} (hc : 1 < c) :
    HasDerivAt (fun t : ℝ ↦ 2 * Real.sqrt (t - 1) / t)
      ((2 - c) / (c ^ 2 * Real.sqrt (c - 1))) c := by
  have hc1 : c - 1 ≠ 0 := by linarith
  have hc0 : c ≠ 0 := by linarith
  have hsq_pos : 0 < Real.sqrt (c - 1) := Real.sqrt_pos.mpr (by linarith)
  have hlin : HasDerivAt (fun t : ℝ ↦ t - 1) 1 c := by simpa using (hasDerivAt_id c).sub_const 1
  have hsqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (t - 1)) (1 / (2 * Real.sqrt (c - 1))) c := by
    have hcomp := (Real.hasDerivAt_sqrt hc1).comp c hlin
    exact hcomp.congr_deriv (by ring)
  have hnum : HasDerivAt (fun t : ℝ ↦ 2 * Real.sqrt (t - 1))
      (2 * (1 / (2 * Real.sqrt (c - 1)))) c := hsqrt.const_mul 2
  have hq := hnum.div (hasDerivAt_id c) hc0
  refine hq.congr_deriv ?_
  have hsq_sq : Real.sqrt (c - 1) ^ 2 = c - 1 := Real.sq_sqrt (by linarith)
  simp only [id_eq]
  field_simp [hc0, hsq_pos.ne']
  nlinarith [hsq_sq]

/-- Strict global optimality of the scaling factor `c = 2`: `2 √(c - 1) / c ≤ 1` for all
`c > 1`, with equality if and only if `c = 2`. -/
theorem app_scale_opt_max :
    (∀ c : ℝ, 1 < c → 2 * Real.sqrt (c - 1) / c ≤ 1) ∧
      (∀ c : ℝ, 1 < c → (2 * Real.sqrt (c - 1) / c = 1 ↔ c = 2)) := by
  constructor
  · intro c hc
    have hc_pos : 0 < c := by linarith
    rw [div_le_one hc_pos]
    have hsq : (2 * Real.sqrt (c - 1)) ^ 2 ≤ c ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      nlinarith [sq_nonneg (c - 2)]
    exact le_of_sq_le_sq hsq hc_pos.le
  · intro c hc
    have hc_pos : 0 < c := by linarith
    rw [div_eq_one_iff_eq hc_pos.ne']
    constructor
    · intro heq
      have hsq : (2 * Real.sqrt (c - 1)) ^ 2 = c ^ 2 := by rw [heq]
      rw [mul_pow, Real.sq_sqrt (by linarith)] at hsq
      have : (c - 2) ^ 2 = 0 := by linarith
      linarith [sq_eq_zero_iff.mp this]
    · rintro rfl
      norm_num

end ScaledIntegration

end Papers.arxiv_2603_22155
