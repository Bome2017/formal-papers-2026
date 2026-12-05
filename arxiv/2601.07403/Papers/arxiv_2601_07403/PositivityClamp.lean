module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Burcu Gürbüz, Aytül Gökçe, Joseph Páez Chávez, Thomas Götz, "Modeling and analysis of a novel
   two-strain dengue epidemics model considering secondary infections with increased mortality",
   arXiv:2601.07403, https://arxiv.org/abs/2601.07403. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2601_07403.PopulationBounds

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Clamped Vector Field and Global Lipschitz Estimates (`arXiv:2601.07403`, Section 3)

This module constructs the clamped, globally Lipschitz modification `clampedField p mN mM R` of
the two-strain dengue vector field `vectorField p` on a bounded box `[0, R]^14` with
population floors `mN > 0`, `mM > 0`, establishes its global Lipschitz bound, proves
total-population preservation and exact agreement with `vectorField p` on the admissible box, and
verifies the inward-pointing boundary condition at zero compartments.

## Main declarations

- `Papers.arxiv_2601_07403.clampedField`: globally Lipschitz modification of `vectorField p`.
- `Papers.arxiv_2601_07403.humanPop_clampedField`,
  `Papers.arxiv_2601_07403.vectorPop_clampedField`: exact total-population balances.
- `Papers.arxiv_2601_07403.clampedField_eq_vectorField`: exact coincidence on the admissible box.
- `Papers.arxiv_2601_07403.clampedField_nonneg_at_zero`: inward-pointing property on
  zero-coordinate faces of `ODE.nonnegOrthant (Fin 14)`.
- `Papers.arxiv_2601_07403.exists_lipschitzWith_clampedField`: existence of a global Lipschitz
  constant on `DengueState`.

## Source correspondence

Technical preliminary for Section `\label{Sec:Prelim}` of
`twostrainbg.tex` (lines 426–436).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_07403

open scoped NNReal

private def clampNonneg (R x : ℝ) : ℝ := max 0 (min R x)

private lemma clampNonneg_nonneg (R x : ℝ) : 0 ≤ clampNonneg R x :=
  le_max_left 0 _

private lemma clampNonneg_le {R : ℝ} (hR : 0 ≤ R) (x : ℝ) : clampNonneg R x ≤ R :=
  max_le hR (min_le_left R x)

private lemma clampNonneg_eq_self {R x : ℝ} (hx0 : 0 ≤ x) (hxR : x ≤ R) :
    clampNonneg R x = x := by
  simp [clampNonneg, min_eq_right hxR, max_eq_right hx0]

private lemma clampNonneg_eq_zero {R x : ℝ} (hx : x ≤ 0) : clampNonneg R x = 0 := by
  simp only [clampNonneg]
  exact max_eq_left (min_le_of_right_le hx)

private lemma lipschitzWith_clampNonneg (R : ℝ) : LipschitzWith 1 (clampNonneg R) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp only [NNReal.coe_one, one_mul, Real.dist_eq, clampNonneg]
  have hmin : |min R x - min R y| ≤ |x - y| := by
    rcases le_total R x with hRx | hxR <;> rcases le_total R y with hRy | hyR
    · simp [min_eq_left hRx, min_eq_left hRy, abs_nonneg]
    · rw [min_eq_left hRx, min_eq_right hyR]
      rw [abs_of_nonneg (sub_nonneg.2 hyR), abs_of_nonneg (sub_nonneg.2 (hyR.trans hRx))]
      linarith
    · rw [min_eq_right hxR, min_eq_left hRy]
      rw [abs_of_nonpos (sub_nonpos.2 hxR), abs_of_nonpos (sub_nonpos.2 (hxR.trans hRy))]
      linarith
    · simp [min_eq_right hxR, min_eq_right hyR]
  have hmax : ∀ a b : ℝ, |max 0 a - max 0 b| ≤ |a - b| := fun a b ↦ by
    rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
    · simp [max_eq_right ha, max_eq_right hb]
    · rw [max_eq_right ha, max_eq_left hb, sub_zero, abs_of_nonneg ha,
        abs_of_nonneg (sub_nonneg.2 (hb.trans ha))]
      linarith
    · rw [max_eq_left ha, max_eq_right hb, zero_sub, abs_neg, abs_of_nonneg hb,
        abs_of_nonpos (sub_nonpos.2 (ha.trans hb))]
      linarith
    · simp [max_eq_left ha, max_eq_left hb, abs_nonneg]
  exact (hmax _ _).trans hmin

private noncomputable def invFloor (m u : ℝ) : ℝ := (max m u)⁻¹

private lemma invFloor_pos {m : ℝ} (hm : 0 < m) (u : ℝ) : 0 < invFloor m u :=
  inv_pos.2 (lt_of_lt_of_le hm (le_max_left m u))

private lemma invFloor_le {m : ℝ} (hm : 0 < m) (u : ℝ) : invFloor m u ≤ m⁻¹ :=
  inv_anti₀ hm (le_max_left m u)

private lemma invFloor_eq_inv {m u : ℝ} (hu : m ≤ u) : invFloor m u = u⁻¹ := by
  simp [invFloor, max_eq_right hu]

private lemma lipschitzWith_invFloor {m : ℝ} (hm : 0 < m) :
    LipschitzWith (NNReal.mk (m ^ 2)⁻¹ (by positivity)) (invFloor m) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro u v
  simp only [NNReal.coe_mk, Real.dist_eq, invFloor]
  have hmu : m ≤ max m u := le_max_left m u
  have hmv : m ≤ max m v := le_max_left m v
  have hpu : 0 < max m u := lt_of_lt_of_le hm hmu
  have hpv : 0 < max m v := lt_of_lt_of_le hm hmv
  rw [inv_sub_inv hpu.ne' hpv.ne', abs_div, abs_mul, abs_of_pos hpu, abs_of_pos hpv]
  have hdiff : |max m v - max m u| ≤ |u - v| := by
    rcases le_total m u with hu | hu <;> rcases le_total m v with hv | hv
    · simp [max_eq_right hu, max_eq_right hv, abs_sub_comm]
    · rw [max_eq_right hu, max_eq_left hv, abs_of_nonpos (sub_nonpos.2 hu),
        abs_of_nonneg (sub_nonneg.2 (hv.trans hu))]
      linarith
    · rw [max_eq_left hu, max_eq_right hv, abs_of_nonneg (sub_nonneg.2 hv),
        abs_of_nonpos (sub_nonpos.2 (hu.trans hv))]
      linarith
    · simp [max_eq_left hu, max_eq_left hv, abs_nonneg]
  have hprod : m ^ 2 ≤ max m u * max m v := by
    rw [sq]
    exact mul_le_mul hmu hmv hm.le hpu.le
  calc |max m v - max m u| / (max m u * max m v)
      ≤ |u - v| / (max m u * max m v) := div_le_div_of_nonneg_right hdiff (mul_pos hpu hpv).le
    _ ≤ |u - v| / m ^ 2 := by
        rcases eq_or_lt_of_le (abs_nonneg (u - v)) with h0 | hpos
        · simp [← h0]
        · exact div_le_div_of_nonneg_left hpos.le (sq_pos_of_pos hm) hprod
    _ = (m ^ 2)⁻¹ * |u - v| := by rw [div_eq_inv_mul]

/-- Coordinatewise bound `|x i| ≤ ‖x‖` in `DengueState`. -/
lemma abs_coord_le_norm (x : DengueState) (i : Fin 14) : |x i| ≤ ‖x‖ := by
  simpa using PiLp.norm_apply_le x i

/-- Coordinate projection `x ↦ x i` on `DengueState` is 1-Lipschitz. -/
lemma lipschitzWith_coord (i : Fin 14) :
    LipschitzWith 1 (fun x : DengueState ↦ x i) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  rw [dist_eq_norm]
  simpa [PiLp.sub_apply] using abs_coord_le_norm (x - y) i

private lemma lipschitzWith_const_mul (c : ℝ) {f : DengueState → ℝ} {K : ℝ≥0}
    (hf : LipschitzWith K f) :
    LipschitzWith (NNReal.mk |c| (abs_nonneg c) * K) (fun x ↦ c * f x) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [Real.dist_eq, ← mul_sub, abs_mul, NNReal.coe_mul, NNReal.coe_mk, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using hf.dist_le_mul x y)
    (abs_nonneg c)

private lemma lipschitzWith_mul_bounded {f g : DengueState → ℝ} {Bf Bg : ℝ} {Kf Kg : ℝ≥0}
    (hfB : ∀ x, |f x| ≤ Bf) (hgB : ∀ x, |g x| ≤ Bg)
    (hfL : LipschitzWith Kf f) (hgL : LipschitzWith Kg g)
    (hBf : 0 ≤ Bf) (hBg : 0 ≤ Bg) :
    LipschitzWith (NNReal.mk (Bf * Kg + Bg * Kf) (by positivity)) (fun x ↦ f x * g x) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  have hfx : |f x| ≤ Bf := hfB x
  have hgy : |g y| ≤ Bg := hgB y
  have hdx : |f x - f y| ≤ Kf * ‖x - y‖ := by
    simpa [Real.dist_eq, dist_eq_norm] using hfL.dist_le_mul x y
  have hdy : |g x - g y| ≤ Kg * ‖x - y‖ := by
    simpa [Real.dist_eq, dist_eq_norm] using hgL.dist_le_mul x y
  calc dist (f x * g x) (f y * g y)
      = |f x * (g x - g y) + (f x - f y) * g y| := by rw [Real.dist_eq]; ring_nf
    _ ≤ |f x * (g x - g y)| + |(f x - f y) * g y| := abs_add_le _ _
    _ = |f x| * |g x - g y| + |f x - f y| * |g y| := by rw [abs_mul, abs_mul]
    _ ≤ Bf * (Kg * ‖x - y‖) + (Kf * ‖x - y‖) * Bg := by gcongr
    _ = (Bf * Kg + Bg * Kf) * dist x y := by rw [dist_eq_norm]; ring

private lemma norm_ofPi_le_sum (v : Fin 14 → ℝ) :
    ‖ofPi v‖ ≤ ∑ i : Fin 14, |v i| := by
  rw [PiLp.norm_eq_of_L2]
  have hsq : ∑ i : Fin 14, ‖ofPi v i‖ ^ 2 ≤ (∑ i : Fin 14, |v i|) ^ 2 := by
    have hnonneg : ∀ i ∈ Finset.univ, 0 ≤ |v i| := fun i _ ↦ abs_nonneg _
    simpa [ofPi_apply, Real.norm_eq_abs, sq_abs] using
      Finset.sum_sq_le_sq_sum_of_nonneg hnonneg
  exact Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun i _ ↦ abs_nonneg _, hsq⟩

private lemma lipschitzWith_ofPi {f : DengueState → Fin 14 → ℝ} {K : Fin 14 → ℝ≥0}
    (hf : ∀ i, LipschitzWith (K i) (fun x ↦ f x i)) :
    LipschitzWith (∑ i : Fin 14, K i) (fun x ↦ ofPi (f x)) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [dist_eq_norm]
  have hsub : ofPi (f x) - ofPi (f y) = ofPi (fun i ↦ f x i - f y i) := by
    ext i; rfl
  rw [hsub]
  calc ‖ofPi (fun i ↦ f x i - f y i)‖
      ≤ ∑ i : Fin 14, |f x i - f y i| := norm_ofPi_le_sum _
    _ ≤ ∑ i : Fin 14, (K i : ℝ) * dist x y := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        simpa [Real.dist_eq] using (hf i).dist_le_mul x y
    _ = ((∑ i : Fin 14, K i : ℝ≥0) : ℝ) * dist x y := by
        rw [← Finset.sum_mul, NNReal.coe_sum]

/-- Clamped, globally Lipschitz version of `vectorField p` with coordinate box `[0, R]^14` and
population floors `mN, mM > 0`. -/
noncomputable def clampedField (p : ModelParams) (mN mM R : ℝ)
    (x : DengueState) : DengueState :=
  let c : Fin 14 → ℝ := fun i ↦ clampNonneg R (x i)
  let invM := invFloor mM (vectorPop x)
  let invN := invFloor mN (humanPop x)
  stateVec
    (p.ΛN - p.α * invM * c 0 * (c 11 + c 12 + 2 * c 13) - p.μ * x 0)
    (p.α * invM * c 0 * (c 11 + c 13) - p.γbar * x 1)
    (p.α * invM * c 0 * (c 12 + c 13) - p.γbar * x 2)
    (p.γ * x 1 - p.νbar * x 3)
    (p.γ * x 2 - p.νbar * x 4)
    (p.ν * x 3 - p.σ * invM * c 5 * (c 12 + c 13) - p.μ * x 5)
    (p.ν * x 4 - p.σ * invM * c 6 * (c 11 + c 13) - p.μ * x 6)
    (p.σ * invM * c 5 * (c 12 + c 13) - p.δbar * x 7)
    (p.σ * invM * c 6 * (c 11 + c 13) - p.δbar * x 8)
    (p.γ * (x 7 + x 8) - p.μ * x 9)
    (p.ΛM - p.β * invN * c 10 * (c 1 + c 2 + c 7 + c 8) - p.κ * x 10)
    (p.β * invN * c 10 * (c 1 + c 8) - p.β * invN * c 11 * (c 2 + c 7) - p.κ * x 11)
    (p.β * invN * c 10 * (c 2 + c 7) - p.β * invN * c 12 * (c 1 + c 8) - p.κ * x 12)
    (p.β * invN * c 11 * (c 2 + c 7) + p.β * invN * c 12 * (c 1 + c 8) - p.κ * x 13)

/-- Total human population balance along `clampedField`. -/
lemma humanPop_clampedField (p : ModelParams) (mN mM R : ℝ) (x : DengueState) :
    humanPop (clampedField p mN mM R x) = p.ΛN - p.μ * humanPop x - p.δ * (x 7 + x 8) := by
  simp only [humanPop_def, clampedField, stateVec_0, stateVec_1, stateVec_2, stateVec_3,
    stateVec_4, stateVec_5, stateVec_6, stateVec_7, stateVec_8, stateVec_9,
    ModelParams.γbar_def, ModelParams.νbar_def, ModelParams.δbar_def]
  ring

/-- Total vector population balance along `clampedField`. -/
lemma vectorPop_clampedField (p : ModelParams) (mN mM R : ℝ) (x : DengueState) :
    vectorPop (clampedField p mN mM R x) = p.ΛM - p.κ * vectorPop x := by
  simp only [vectorPop_def, clampedField, stateVec_10, stateVec_11, stateVec_12, stateVec_13]
  ring

/-- Exact coincidence of `clampedField p mN mM R` and `vectorField p` on the admissible box. -/
lemma clampedField_eq_vectorField {p : ModelParams} {mN mM R : ℝ} {x : DengueState}
    (hx_nonneg : IsNonnegState x) (hx_le : ∀ i, x i ≤ R)
    (hmN : mN ≤ humanPop x) (hmM : mM ≤ vectorPop x) :
    clampedField p mN mM R x = vectorField p x := by
  have hc : ∀ i, clampNonneg R (x i) = x i := fun i ↦ clampNonneg_eq_self (hx_nonneg i) (hx_le i)
  have hM : invFloor mM (vectorPop x) = (vectorPop x)⁻¹ := invFloor_eq_inv hmM
  have hN : invFloor mN (humanPop x) = (humanPop x)⁻¹ := invFloor_eq_inv hmN
  ext i
  fin_cases i <;>
    simp [clampedField, hc, hM, hN, div_eq_mul_inv]

/-- On every coordinate face `x i = 0` of `ODE.nonnegOrthant (Fin 14)`, `clampedField` points
inward (`0 ≤ clampedField p mN mM R x i`). -/
lemma clampedField_nonneg_at_zero {p : ModelParams} {mN mM R : ℝ}
    (hmN : 0 < mN) (hmM : 0 < mM) {x : DengueState}
    (hx : IsNonnegState x) {i : Fin 14} (hxi : x i = 0) :
    0 ≤ clampedField p mN mM R x i := by
  have hc : ∀ j, 0 ≤ clampNonneg R (x j) := fun j ↦ clampNonneg_nonneg R (x j)
  have hinvM : 0 < invFloor mM (vectorPop x) := invFloor_pos hmM _
  have hinvN : 0 < invFloor mN (humanPop x) := invFloor_pos hmN _
  fin_cases i <;> dsimp [clampedField] at *
  · rw [hxi, clampNonneg_eq_zero le_rfl]
    simp [p.ΛN_pos.le]
  · rw [hxi]
    have h0 := hc 0; have h11 := hc 11; have h13 := hc 13
    have hα := p.α_pos.le
    simp only [mul_zero, sub_zero]
    positivity
  · rw [hxi]
    have h0 := hc 0; have h12 := hc 12; have h13 := hc 13
    have hα := p.α_pos.le
    simp only [mul_zero, sub_zero]
    positivity
  · rw [hxi]
    have h1 := hx 1; have hγ := p.γ_pos.le
    nlinarith
  · rw [hxi]
    have h2 := hx 2; have hγ := p.γ_pos.le
    nlinarith
  · rw [hxi, clampNonneg_eq_zero le_rfl]
    have h3 := hx 3; have hν := p.ν_pos.le
    simp only [mul_zero, zero_mul, sub_zero]
    positivity
  · rw [hxi, clampNonneg_eq_zero le_rfl]
    have h4 := hx 4; have hν := p.ν_pos.le
    simp only [mul_zero, zero_mul, sub_zero]
    positivity
  · rw [hxi]
    have h5 := hc 5; have h12 := hc 12; have h13 := hc 13
    have hσ := p.σ_pos.le
    simp only [mul_zero, sub_zero]
    positivity
  · rw [hxi]
    have h6 := hc 6; have h11 := hc 11; have h13 := hc 13
    have hσ := p.σ_pos.le
    simp only [mul_zero, sub_zero]
    positivity
  · rw [hxi]
    have h7 := hx 7; have h8 := hx 8; have hγ := p.γ_pos.le
    nlinarith
  · rw [hxi, clampNonneg_eq_zero le_rfl]
    simp [p.ΛM_pos.le]
  · rw [hxi, clampNonneg_eq_zero le_rfl]
    have h10 := hc 10; have h1 := hc 1; have h8 := hc 8
    have hβ := p.β_pos.le
    simp only [mul_zero, zero_mul, sub_zero]
    positivity
  · rw [hxi, clampNonneg_eq_zero le_rfl]
    have h10 := hc 10; have h2 := hc 2; have h7 := hc 7
    have hβ := p.β_pos.le
    simp only [mul_zero, zero_mul, sub_zero]
    positivity
  · rw [hxi]
    have h11 := hc 11; have h12 := hc 12; have h2 := hc 2; have h7 := hc 7
    have h1 := hc 1; have h8 := hc 8; have hβ := p.β_pos.le
    simp only [mul_zero, sub_zero]
    positivity

/-- Global Lipschitz property of `clampedField p mN mM R` on `DengueState`. -/
lemma exists_lipschitzWith_clampedField (p : ModelParams) {mN mM R : ℝ}
    (hmN : 0 < mN) (hmM : 0 < mM) (hR : 0 ≤ R) :
    ∃ K : ℝ≥0, LipschitzWith K (clampedField p mN mM R) := by
  have hcL : ∀ i, LipschitzWith 1 (fun x : DengueState ↦ clampNonneg R (x i)) := fun i ↦
    ((lipschitzWith_clampNonneg R).comp (lipschitzWith_coord i)).weaken (by norm_num)
  have hcB : ∀ (i : Fin 14) (x : DengueState), |clampNonneg R (x i)| ≤ R := fun i x ↦
    abs_le.2 ⟨by linarith [clampNonneg_nonneg R (x i)], clampNonneg_le hR (x i)⟩
  have hNL : LipschitzWith 10 humanPop := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    simp only [NNReal.coe_ofNat, Real.dist_eq, humanPop_def]
    have h := fun i ↦ (lipschitzWith_coord i).dist_le_mul x y
    simp only [NNReal.coe_one, one_mul, Real.dist_eq] at h
    have h0' : |x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 + x 7 + x 8 + x 9 -
        (y 0 + y 1 + y 2 + y 3 + y 4 + y 5 + y 6 + y 7 + y 8 + y 9)| ≤
        |x 0 - y 0| + |x 1 - y 1| + |x 2 - y 2| + |x 3 - y 3| + |x 4 - y 4| +
        |x 5 - y 5| + |x 6 - y 6| + |x 7 - y 7| + |x 8 - y 8| + |x 9 - y 9| := by
      have heq : x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 + x 7 + x 8 + x 9 -
          (y 0 + y 1 + y 2 + y 3 + y 4 + y 5 + y 6 + y 7 + y 8 + y 9) =
          (x 0 - y 0) + (x 1 - y 1) + (x 2 - y 2) + (x 3 - y 3) + (x 4 - y 4) +
          (x 5 - y 5) + (x 6 - y 6) + (x 7 - y 7) + (x 8 - y 8) + (x 9 - y 9) := by ring
      rw [heq]
      linarith [abs_add_le ((x 0 - y 0) + (x 1 - y 1) + (x 2 - y 2) + (x 3 - y 3) + (x 4 - y 4) +
          (x 5 - y 5) + (x 6 - y 6) + (x 7 - y 7) + (x 8 - y 8)) (x 9 - y 9),
        abs_add_le ((x 0 - y 0) + (x 1 - y 1) + (x 2 - y 2) + (x 3 - y 3) + (x 4 - y 4) +
          (x 5 - y 5) + (x 6 - y 6) + (x 7 - y 7)) (x 8 - y 8),
        abs_add_le ((x 0 - y 0) + (x 1 - y 1) + (x 2 - y 2) + (x 3 - y 3) + (x 4 - y 4) +
          (x 5 - y 5) + (x 6 - y 6)) (x 7 - y 7),
        abs_add_le ((x 0 - y 0) + (x 1 - y 1) + (x 2 - y 2) + (x 3 - y 3) + (x 4 - y 4) +
          (x 5 - y 5)) (x 6 - y 6),
        abs_add_le ((x 0 - y 0) + (x 1 - y 1) + (x 2 - y 2) + (x 3 - y 3) + (x 4 - y 4))
          (x 5 - y 5),
        abs_add_le ((x 0 - y 0) + (x 1 - y 1) + (x 2 - y 2) + (x 3 - y 3)) (x 4 - y 4),
        abs_add_le ((x 0 - y 0) + (x 1 - y 1) + (x 2 - y 2)) (x 3 - y 3),
        abs_add_le ((x 0 - y 0) + (x 1 - y 1)) (x 2 - y 2),
        abs_add_le (x 0 - y 0) (x 1 - y 1)]
    linarith [h 0, h 1, h 2, h 3, h 4, h 5, h 6, h 7, h 8, h 9]
  have hML : LipschitzWith 4 vectorPop := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    simp only [NNReal.coe_ofNat, Real.dist_eq, vectorPop_def]
    have h := fun i ↦ (lipschitzWith_coord i).dist_le_mul x y
    simp only [NNReal.coe_one, one_mul, Real.dist_eq] at h
    have h0' : |x 10 + x 11 + x 12 + x 13 - (y 10 + y 11 + y 12 + y 13)| ≤
        |x 10 - y 10| + |x 11 - y 11| + |x 12 - y 12| + |x 13 - y 13| := by
      have heq : x 10 + x 11 + x 12 + x 13 - (y 10 + y 11 + y 12 + y 13) =
          (x 10 - y 10) + (x 11 - y 11) + (x 12 - y 12) + (x 13 - y 13) := by ring
      rw [heq]
      linarith [abs_add_le ((x 10 - y 10) + (x 11 - y 11) + (x 12 - y 12)) (x 13 - y 13),
        abs_add_le ((x 10 - y 10) + (x 11 - y 11)) (x 12 - y 12),
        abs_add_le (x 10 - y 10) (x 11 - y 11)]
    linarith [h 10, h 11, h 12, h 13]
  have hinvNL := (lipschitzWith_invFloor hmN).comp hNL
  have hinvML := (lipschitzWith_invFloor hmM).comp hML
  have hinvNB : ∀ x, |invFloor mN (humanPop x)| ≤ mN⁻¹ := fun x ↦
    abs_of_pos (invFloor_pos hmN _) |>.trans_le (invFloor_le hmN _)
  have hinvMB : ∀ x, |invFloor mM (vectorPop x)| ≤ mM⁻¹ := fun x ↦
    abs_of_pos (invFloor_pos hmM _) |>.trans_le (invFloor_le hmM _)
  have hMprod : ∀ i j, ∃ K, LipschitzWith K (fun x : DengueState ↦
      invFloor mM (vectorPop x) * clampNonneg R (x i) * clampNonneg R (x j)) := fun i j ↦ by
    have h1 := lipschitzWith_mul_bounded hinvMB (hcB i) hinvML (hcL i) (by positivity) hR
    have hB1 : ∀ x, |invFloor mM (vectorPop x) * clampNonneg R (x i)| ≤ mM⁻¹ * R := fun x ↦ by
      rw [abs_mul]
      exact mul_le_mul (hinvMB x) (hcB i x) (abs_nonneg _) (by positivity)
    exact ⟨_, lipschitzWith_mul_bounded hB1 (hcB j) h1 (hcL j) (by positivity) hR⟩
  have hNprod : ∀ i j, ∃ K, LipschitzWith K (fun x : DengueState ↦
      invFloor mN (humanPop x) * clampNonneg R (x i) * clampNonneg R (x j)) := fun i j ↦ by
    have h1 := lipschitzWith_mul_bounded hinvNB (hcB i) hinvNL (hcL i) (by positivity) hR
    have hB1 : ∀ x, |invFloor mN (humanPop x) * clampNonneg R (x i)| ≤ mN⁻¹ * R := fun x ↦ by
      rw [abs_mul]
      exact mul_le_mul (hinvNB x) (hcB i x) (abs_nonneg _) (by positivity)
    exact ⟨_, lipschitzWith_mul_bounded hB1 (hcB j) h1 (hcL j) (by positivity) hR⟩
  have hcongr : ∀ {f g : DengueState → ℝ} {K : ℝ≥0},
      LipschitzWith K f → (∀ x, f x = g x) → LipschitzWith K g := by
    intro f g K hf hfg
    have heq : f = g := funext hfg
    rwa [← heq]
  have hcoord : ∀ k : Fin 14, ∃ K : ℝ≥0,
      LipschitzWith K (fun x : DengueState ↦ clampedField p mN mM R x k) := by
    intro k
    fin_cases k
    · obtain ⟨_, h11⟩ := hMprod 0 11; obtain ⟨_, h12⟩ := hMprod 0 12
      obtain ⟨_, h13⟩ := hMprod 0 13
      have hl : LipschitzWith _ (fun x : DengueState ↦ p.ΛN - (p.α *
          (invFloor mM (vectorPop x) * clampNonneg R (x 0) * clampNonneg R (x 11) +
           invFloor mM (vectorPop x) * clampNonneg R (x 0) * clampNonneg R (x 12) +
           2 * (invFloor mM (vectorPop x) * clampNonneg R (x 0) * clampNonneg R (x 13))) +
          p.μ * x 0)) :=
        (LipschitzWith.const p.ΛN).sub ((lipschitzWith_const_mul p.α
          ((h11.add h12).add (lipschitzWith_const_mul 2 h13))).add
          (lipschitzWith_const_mul p.μ (lipschitzWith_coord 0)))
      refine ⟨_, hcongr hl (fun x ↦ ?_)⟩
      dsimp [clampedField]; ring
    · obtain ⟨_, h11⟩ := hMprod 0 11; obtain ⟨_, h13⟩ := hMprod 0 13
      have hl : LipschitzWith _ (fun x : DengueState ↦ p.α *
          (invFloor mM (vectorPop x) * clampNonneg R (x 0) * clampNonneg R (x 11) +
           invFloor mM (vectorPop x) * clampNonneg R (x 0) * clampNonneg R (x 13)) -
          p.γbar * x 1) :=
        (lipschitzWith_const_mul p.α (h11.add h13)).sub
          (lipschitzWith_const_mul p.γbar (lipschitzWith_coord 1))
      refine ⟨_, hcongr hl (fun x ↦ ?_)⟩
      dsimp [clampedField]; ring
    · obtain ⟨_, h12⟩ := hMprod 0 12; obtain ⟨_, h13⟩ := hMprod 0 13
      have hl : LipschitzWith _ (fun x : DengueState ↦ p.α *
          (invFloor mM (vectorPop x) * clampNonneg R (x 0) * clampNonneg R (x 12) +
           invFloor mM (vectorPop x) * clampNonneg R (x 0) * clampNonneg R (x 13)) -
          p.γbar * x 2) :=
        (lipschitzWith_const_mul p.α (h12.add h13)).sub
          (lipschitzWith_const_mul p.γbar (lipschitzWith_coord 2))
      refine ⟨_, hcongr hl (fun x ↦ ?_)⟩
      dsimp [clampedField]; ring
    · refine ⟨_, hcongr ((lipschitzWith_const_mul p.γ (lipschitzWith_coord 1)).sub
        (lipschitzWith_const_mul p.νbar (lipschitzWith_coord 3))) (fun _ ↦ rfl)⟩
    · refine ⟨_, hcongr ((lipschitzWith_const_mul p.γ (lipschitzWith_coord 2)).sub
        (lipschitzWith_const_mul p.νbar (lipschitzWith_coord 4))) (fun _ ↦ rfl)⟩
    · obtain ⟨_, h12⟩ := hMprod 5 12; obtain ⟨_, h13⟩ := hMprod 5 13
      have hl : LipschitzWith _ (fun x : DengueState ↦ p.ν * x 3 - (p.σ *
          (invFloor mM (vectorPop x) * clampNonneg R (x 5) * clampNonneg R (x 12) +
           invFloor mM (vectorPop x) * clampNonneg R (x 5) * clampNonneg R (x 13)) +
          p.μ * x 5)) :=
        (lipschitzWith_const_mul p.ν (lipschitzWith_coord 3)).sub
          ((lipschitzWith_const_mul p.σ (h12.add h13)).add
            (lipschitzWith_const_mul p.μ (lipschitzWith_coord 5)))
      refine ⟨_, hcongr hl (fun x ↦ ?_)⟩
      dsimp [clampedField]; ring
    · obtain ⟨_, h11⟩ := hMprod 6 11; obtain ⟨_, h13⟩ := hMprod 6 13
      have hl : LipschitzWith _ (fun x : DengueState ↦ p.ν * x 4 - (p.σ *
          (invFloor mM (vectorPop x) * clampNonneg R (x 6) * clampNonneg R (x 11) +
           invFloor mM (vectorPop x) * clampNonneg R (x 6) * clampNonneg R (x 13)) +
          p.μ * x 6)) :=
        (lipschitzWith_const_mul p.ν (lipschitzWith_coord 4)).sub
          ((lipschitzWith_const_mul p.σ (h11.add h13)).add
            (lipschitzWith_const_mul p.μ (lipschitzWith_coord 6)))
      refine ⟨_, hcongr hl (fun x ↦ ?_)⟩
      dsimp [clampedField]; ring
    · obtain ⟨_, h12⟩ := hMprod 5 12; obtain ⟨_, h13⟩ := hMprod 5 13
      have hl : LipschitzWith _ (fun x : DengueState ↦ p.σ *
          (invFloor mM (vectorPop x) * clampNonneg R (x 5) * clampNonneg R (x 12) +
           invFloor mM (vectorPop x) * clampNonneg R (x 5) * clampNonneg R (x 13)) -
          p.δbar * x 7) :=
        (lipschitzWith_const_mul p.σ (h12.add h13)).sub
          (lipschitzWith_const_mul p.δbar (lipschitzWith_coord 7))
      refine ⟨_, hcongr hl (fun x ↦ ?_)⟩
      dsimp [clampedField]; ring
    · obtain ⟨_, h11⟩ := hMprod 6 11; obtain ⟨_, h13⟩ := hMprod 6 13
      have hl : LipschitzWith _ (fun x : DengueState ↦ p.σ *
          (invFloor mM (vectorPop x) * clampNonneg R (x 6) * clampNonneg R (x 11) +
           invFloor mM (vectorPop x) * clampNonneg R (x 6) * clampNonneg R (x 13)) -
          p.δbar * x 8) :=
        (lipschitzWith_const_mul p.σ (h11.add h13)).sub
          (lipschitzWith_const_mul p.δbar (lipschitzWith_coord 8))
      refine ⟨_, hcongr hl (fun x ↦ ?_)⟩
      dsimp [clampedField]; ring
    · refine ⟨_, hcongr ((lipschitzWith_const_mul p.γ
        ((lipschitzWith_coord 7).add (lipschitzWith_coord 8))).sub
        (lipschitzWith_const_mul p.μ (lipschitzWith_coord 9))) (fun _ ↦ rfl)⟩
    · obtain ⟨_, h1⟩ := hNprod 10 1; obtain ⟨_, h2⟩ := hNprod 10 2
      obtain ⟨_, h7⟩ := hNprod 10 7; obtain ⟨_, h8⟩ := hNprod 10 8
      have hl : LipschitzWith _ (fun x : DengueState ↦ p.ΛM - (p.β *
          (invFloor mN (humanPop x) * clampNonneg R (x 10) * clampNonneg R (x 1) +
           invFloor mN (humanPop x) * clampNonneg R (x 10) * clampNonneg R (x 2) +
           invFloor mN (humanPop x) * clampNonneg R (x 10) * clampNonneg R (x 7) +
           invFloor mN (humanPop x) * clampNonneg R (x 10) * clampNonneg R (x 8)) +
          p.κ * x 10)) :=
        (LipschitzWith.const p.ΛM).sub ((lipschitzWith_const_mul p.β
          (((h1.add h2).add h7).add h8)).add
          (lipschitzWith_const_mul p.κ (lipschitzWith_coord 10)))
      refine ⟨_, hcongr hl (fun x ↦ ?_)⟩
      dsimp [clampedField]; ring
    · obtain ⟨_, ha⟩ := hNprod 10 1; obtain ⟨_, hb⟩ := hNprod 10 8
      obtain ⟨_, hc'⟩ := hNprod 11 2; obtain ⟨_, hd⟩ := hNprod 11 7
      have hl : LipschitzWith _ (fun x : DengueState ↦ p.β *
          (invFloor mN (humanPop x) * clampNonneg R (x 10) * clampNonneg R (x 1) +
           invFloor mN (humanPop x) * clampNonneg R (x 10) * clampNonneg R (x 8)) -
          (p.β * (invFloor mN (humanPop x) * clampNonneg R (x 11) * clampNonneg R (x 2) +
           invFloor mN (humanPop x) * clampNonneg R (x 11) * clampNonneg R (x 7)) +
           p.κ * x 11)) :=
        (lipschitzWith_const_mul p.β (ha.add hb)).sub
          ((lipschitzWith_const_mul p.β (hc'.add hd)).add
            (lipschitzWith_const_mul p.κ (lipschitzWith_coord 11)))
      refine ⟨_, hcongr hl (fun x ↦ ?_)⟩
      dsimp [clampedField]; ring
    · obtain ⟨_, ha⟩ := hNprod 10 2; obtain ⟨_, hb⟩ := hNprod 10 7
      obtain ⟨_, hc'⟩ := hNprod 12 1; obtain ⟨_, hd⟩ := hNprod 12 8
      have hl : LipschitzWith _ (fun x : DengueState ↦ p.β *
          (invFloor mN (humanPop x) * clampNonneg R (x 10) * clampNonneg R (x 2) +
           invFloor mN (humanPop x) * clampNonneg R (x 10) * clampNonneg R (x 7)) -
          (p.β * (invFloor mN (humanPop x) * clampNonneg R (x 12) * clampNonneg R (x 1) +
           invFloor mN (humanPop x) * clampNonneg R (x 12) * clampNonneg R (x 8)) +
           p.κ * x 12)) :=
        (lipschitzWith_const_mul p.β (ha.add hb)).sub
          ((lipschitzWith_const_mul p.β (hc'.add hd)).add
            (lipschitzWith_const_mul p.κ (lipschitzWith_coord 12)))
      refine ⟨_, hcongr hl (fun x ↦ ?_)⟩
      dsimp [clampedField]; ring
    · obtain ⟨_, ha⟩ := hNprod 11 2; obtain ⟨_, hb⟩ := hNprod 11 7
      obtain ⟨_, hc'⟩ := hNprod 12 1; obtain ⟨_, hd⟩ := hNprod 12 8
      have hl : LipschitzWith _ (fun x : DengueState ↦ p.β *
          (invFloor mN (humanPop x) * clampNonneg R (x 11) * clampNonneg R (x 2) +
           invFloor mN (humanPop x) * clampNonneg R (x 11) * clampNonneg R (x 7) +
           invFloor mN (humanPop x) * clampNonneg R (x 12) * clampNonneg R (x 1) +
           invFloor mN (humanPop x) * clampNonneg R (x 12) * clampNonneg R (x 8)) -
          p.κ * x 13) :=
        (lipschitzWith_const_mul p.β (((ha.add hb).add hc').add hd)).sub
          (lipschitzWith_const_mul p.κ (lipschitzWith_coord 13))
      refine ⟨_, hcongr hl (fun x ↦ ?_)⟩
      dsimp [clampedField]; ring
  choose K hK using hcoord
  refine ⟨∑ k : Fin 14, K k, ?_⟩
  have hcomp : clampedField p mN mM R = fun x ↦ ofPi (fun k ↦ clampedField p mN mM R x k) := by
    ext x k; rfl
  rw [hcomp]
  exact lipschitzWith_ofPi hK

end Papers.arxiv_2601_07403
