module

/- Source paper attribution (adapted work):
   Adapted from: Yunjiang Jiang, "A 0.41275 lower bound for the
   three-dimensional Blaschke--Lebesgue problem", arXiv:2610.13964v1,
   https://arxiv.org/abs/2610.13964v1. Copyright (c) 2026 Yunjiang Jiang,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization;
   no endorsement by the original author is implied.
-/

public import Papers.arxiv_2610_13964.RadialBaseline

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Positive Contact-Cap Calculus (`arXiv:2610.13964`)

Formalization of the positive contact-cap calculus, Jacobian lower bound, monotonicity of
`\Phi_R(z)`, rational endpoint lower bound `P_+(R_0)`, and intermediate-circumradius lower
bound from Section 6.4 and `\eqref{eq:intermediate-final}` of
*A 0.41275 lower bound for the three-dimensional Blaschke--Lebesgue problem* by Yunjiang Jiang
(`Blaschke_Lebesgue_ANALYTIC_FINAL.tex`).

## Main declarations

- **Positive contact-cap definitions (`Section 6.4`)**:
  `Papers.«arxiv-2610.13964».xMid`, `Papers.«arxiv-2610.13964».yMid`,
  `Papers.«arxiv-2610.13964».phiMid`,
  `Papers.«arxiv-2610.13964».pPlus`, `Papers.«arxiv-2610.13964».thetaPlus`.
- **Jacobian lower bound and profile change of variables**:
  `Papers.«arxiv-2610.13964».sqrt_gammaSq_sub_le`, `Papers.«arxiv-2610.13964».jacobian_lower`,
  `Papers.«arxiv-2610.13964».lProfile_thetaPlus`, `Papers.«arxiv-2610.13964».aProfile_deriv_nonneg`,
  `Papers.«arxiv-2610.13964».lProfile_mem_Icc`,
  `Papers.«arxiv-2610.13964».positive_cap_integral_ge`.
- **Monotonicity and endpoint lower bound (`lem:Phi-monotone`, `\eqref{eq:Pplus-endpoint}`)**:
  `Papers.«arxiv-2610.13964».phiMid_antitoneOn_R`, `Papers.«arxiv-2610.13964».pPlus_antitoneOn`,
  `Papers.«arxiv-2610.13964».pPlus_RZero_gt`,
  `Papers.«arxiv-2610.13964».intermediate_lower_endpoint`.

## Source correspondence

- `\eqref{eq:A-B-x}`, `\eqref{eq:B-upper}`, `\eqref{eq:ydef}`, `\eqref{eq:jacobian-lower}`,
  `\eqref{eq:xformula}`, `\eqref{eq:Phi}`, `\eqref{eq:Phi-density}`:
  `xMid`, `yMid`, `phiMid`, `pPlus`, `thetaPlus`, `sqrt_gammaSq_sub_le`, `jacobian_lower`,
  `lProfile_thetaPlus`, `aProfile_deriv_nonneg`, `lProfile_mem_Icc`,
  `positive_cap_integral_ge`.
- `lem:Phi-monotone`, `\eqref{eq:Q-coefficients}`, `\eqref{eq:Pplus-endpoint}`,
  `\eqref{eq:intermediate-final}`: `phiMid_antitoneOn_R`, `pPlus_antitoneOn`,
  `pPlus_RZero_gt`, `intermediate_lower_endpoint`.

-/

@[expose] public section

namespace Papers.arxiv_2610_13964

open MeasureTheory Set
open scoped Topology Interval

/-! ### Positive Contact Cap (`Section 6.4`) -/

/-- Rescaled profile coordinate `x(R, z) = z(1 - R z) / (2 R (R - z))` in `\eqref{eq:xformula}`. -/
noncomputable def xMid (R z : ℝ) : ℝ := z * (1 - R * z) / (2 * R * (R - z))

/-- Definitional unfolding of `xMid`. -/
theorem xMid_def (R z : ℝ) : xMid R z = z * (1 - R * z) / (2 * R * (R - z)) := rfl

/-- Second-order Taylor correction argument `y` in `\eqref{eq:ydef}`. -/
noncomputable def yMid (R z : ℝ) : ℝ :=
  alphaMid R * xMid R z / gammaSqMid R + R ^ 2 * xMid R z ^ 2 / (2 * gammaSqMid R ^ 2)

/-- Definitional unfolding of `yMid`. -/
theorem yMid_def (R z : ℝ) :
    yMid R z =
      alphaMid R * xMid R z / gammaSqMid R + R ^ 2 * xMid R z ^ 2 / (2 * gammaSqMid R ^ 2) := rfl

/-- Lower-bound integrand `\Phi_R(z)` in `\eqref{eq:Phi-density}`. -/
noncomputable def phiMid (R z : ℝ) : ℝ :=
  (4 * Real.pi * (cMid - z) ^ 2 * tangentPoly (mMid R) (sMid R) (R - z) * xMid R z /
      (3 * HMid R * (R - z) ^ 2 * gammaSqMid R)) *
    (1 + alphaMid R * xMid R z / (2 * gammaSqMid R)) * (1 + yMid R z + yMid R z ^ 2)

/-- Definitional unfolding of `phiMid`. -/
theorem phiMid_def (R z : ℝ) :
    phiMid R z =
      (4 * Real.pi * (cMid - z) ^ 2 * tangentPoly (mMid R) (sMid R) (R - z) * xMid R z /
          (3 * HMid R * (R - z) ^ 2 * gammaSqMid R)) *
        (1 + alphaMid R * xMid R z / (2 * gammaSqMid R)) * (1 + yMid R z + yMid R z ^ 2) := rfl

/-- Positive contact-cap lower-bound integral `P_+(R) = \int_0^c \Phi_R(z)\,dz`. -/
noncomputable def pPlus (R : ℝ) : ℝ := ∫ z in (0 : ℝ)..cMid, phiMid R z

/-- Definitional unfolding of `pPlus`. -/
theorem pPlus_def (R : ℝ) : pPlus R = ∫ z in (0 : ℝ)..cMid, phiMid R z := rfl

/-- Cutoff angle `\theta_+(R)` at which the positive contact profile reaches `L(\theta_+) = s`. -/
noncomputable def thetaPlus (R : ℝ) : ℝ :=
  Real.arcsin ((alphaMid R + xMid R cMid) / R) - Real.arcsin (alphaMid R / R)

/-- Definitional unfolding of `thetaPlus`. -/
theorem thetaPlus_def (R : ℝ) :
    thetaPlus R =
      Real.arcsin ((alphaMid R + xMid R cMid) / R) - Real.arcsin (alphaMid R / R) := rfl

/-- Upper bound `\eqref{eq:B-upper}` on `B = \sqrt{\gamma^2 - 2\alpha x - x^2}`. -/
theorem sqrt_gammaSq_sub_le {R x : ℝ} (hR : R ∈ Icc ROne RZero) (hx : 0 ≤ x)
    (hy : 0 ≤ 1 - (alphaMid R * x / gammaSqMid R + R ^ 2 * x ^ 2 / (2 * gammaSqMid R ^ 2))) :
    Real.sqrt (gammaSqMid R - 2 * alphaMid R * x - x ^ 2) ≤
      gammaMid R *
        (1 - (alphaMid R * x / gammaSqMid R + R ^ 2 * x ^ 2 / (2 * gammaSqMid R ^ 2))) := by
  obtain ⟨_, _, _, _, _, ⟨ha1, _⟩, ⟨hg1, _⟩⟩ := mid_param_bounds hR
  rw [Real.sqrt_le_iff]
  refine ⟨mul_nonneg (Real.sqrt_nonneg _) hy, ?_⟩
  rw [gammaMid_def, mul_pow, Real.sq_sqrt (by linarith)]
  have hR2 : R ^ 2 = alphaMid R ^ 2 + gammaSqMid R := (alphaMid_sq_add_gammaSqMid R).symm
  have hid : gammaSqMid R *
      (1 - (alphaMid R * x / gammaSqMid R + R ^ 2 * x ^ 2 / (2 * gammaSqMid R ^ 2))) ^ 2 -
      (gammaSqMid R - 2 * alphaMid R * x - x ^ 2) =
      alphaMid R * R ^ 2 * x ^ 3 / gammaSqMid R ^ 2 +
        R ^ 4 * x ^ 4 / (4 * gammaSqMid R ^ 3) := by
    field_simp; rw [hR2]; ring
  have hnn : 0 ≤ alphaMid R * R ^ 2 * x ^ 3 / gammaSqMid R ^ 2 +
      R ^ 4 * x ^ 4 / (4 * gammaSqMid R ^ 3) := by positivity
  linarith

/-- Jacobian lower bound `\eqref{eq:jacobian-lower}` for the positive contact cap. -/
theorem jacobian_lower {R x : ℝ} (hR : R ∈ Icc ROne RZero) (hx : 0 ≤ x)
    (hB : 0 < gammaSqMid R - 2 * alphaMid R * x - x ^ 2)
    (hy : alphaMid R * x / gammaSqMid R + R ^ 2 * x ^ 2 / (2 * gammaSqMid R ^ 2) < 1) :
    let y := alphaMid R * x / gammaSqMid R + R ^ 2 * x ^ 2 / (2 * gammaSqMid R ^ 2)
    let B := Real.sqrt (gammaSqMid R - 2 * alphaMid R * x - x ^ 2)
    (R ^ 2 * x / gammaSqMid R) * (1 + alphaMid R * x / (2 * gammaSqMid R)) * (1 + y + y ^ 2) ≤
      gammaMid R * (alphaMid R + x) / B - alphaMid R := by
  intro y B
  obtain ⟨_, _, _, _, _, ⟨ha1, _⟩, ⟨hg1, _⟩⟩ := mid_param_bounds hR
  have hy0 : 0 ≤ y := by positivity
  have h1y : 0 < 1 - y := sub_pos.mpr hy
  have hB_pos : 0 < B := Real.sqrt_pos.mpr hB
  have hB_le : B ≤ gammaMid R * (1 - y) := sqrt_gammaSq_sub_le hR hx h1y.le
  have hg_pos : 0 < gammaMid R := by rw [gammaMid_def]; exact Real.sqrt_pos.mpr (by linarith)
  have hnum_id : gammaMid R * (x + alphaMid R * y) =
      gammaMid R * (R ^ 2 * x / gammaSqMid R) * (1 + alphaMid R * x / (2 * gammaSqMid R)) := by
    have hR2 : R ^ 2 = alphaMid R ^ 2 + gammaSqMid R := (alphaMid_sq_add_gammaSqMid R).symm
    dsimp only [y]; field_simp; rw [hR2]; ring
  have hnum_ge : gammaMid R * (x + alphaMid R * y) ≤
      gammaMid R * (alphaMid R + x) - alphaMid R * B := by
    nlinarith [mul_le_mul_of_nonneg_left hB_le (by linarith : 0 ≤ alphaMid R)]
  have hstep1 : (R ^ 2 * x / gammaSqMid R) * (1 + alphaMid R * x / (2 * gammaSqMid R)) / (1 - y) ≤
      gammaMid R * (alphaMid R + x) / B - alphaMid R := by
    have hd1 := div_le_div_of_nonneg_left (by positivity : 0 ≤ gammaMid R * (x + alphaMid R * y))
      hB_pos hB_le
    have hd2 := div_le_div_of_nonneg_right hnum_ge hB_pos.le
    have hL : gammaMid R * (x + alphaMid R * y) / (gammaMid R * (1 - y)) =
        (R ^ 2 * x / gammaSqMid R) * (1 + alphaMid R * x / (2 * gammaSqMid R)) / (1 - y) := by
      rw [hnum_id]; field_simp
    have hR' : (gammaMid R * (alphaMid R + x) - alphaMid R * B) / B =
        gammaMid R * (alphaMid R + x) / B - alphaMid R := by field_simp
    linarith
  have hstep2 : 1 + y + y ^ 2 ≤ 1 / (1 - y) := by
    rw [le_div_iff₀ h1y]; nlinarith [pow_nonneg hy0 3]
  have hstep3 := mul_le_mul_of_nonneg_left hstep2
    (by positivity : 0 ≤ (R ^ 2 * x / gammaSqMid R) * (1 + alphaMid R * x / (2 * gammaSqMid R)))
  rw [mul_one_div] at hstep3
  exact hstep3.trans hstep1

private noncomputable def thetaFromZ (R z : ℝ) : ℝ :=
  Real.arcsin ((alphaMid R + xMid R z) / R) - Real.arcsin (alphaMid R / R)

private lemma xMid_add_alpha_eq {R z : ℝ} (hR : R ≠ 0) (hz : R - z ≠ 0) :
    alphaMid R + xMid R z = (mMid R - (R - z) ^ 2) / (2 * (R - z)) := by
  rw [alphaMid_def, xMid_def, mMid_def]; field_simp; ring

private lemma positive_z_bounds {R z : ℝ} (hR : R ∈ Icc ROne RZero) (hz : z ∈ Icc 0 cMid) :
    0 < R - z ∧ 0 ≤ xMid R z ∧ xMid R z ≤ 194 / 1000 ∧
      yMid R z < 22 / 100 ∧ 0 < alphaMid R + xMid R z ∧ alphaMid R + xMid R z < R ∧
      0 < gammaSqMid R - 2 * alphaMid R * xMid R z - xMid R z ^ 2 := by
  obtain ⟨⟨h1, h2⟩, _, _, _, _, ⟨ha1, ha2⟩, ⟨hg1, _⟩⟩ := mid_param_bounds hR
  have hz0 : 0 ≤ z := hz.1
  have hzc : z ≤ (571 / 5000 : ℝ) := by rw [← cMid_def]; exact hz.2
  have hRz : 0 < R - z := by linarith
  have h1Rz_nn : 0 ≤ 1 - R * z := by nlinarith
  have hx0 : 0 ≤ xMid R z := by
    rw [xMid_def]; exact div_nonneg (mul_nonneg hz0 h1Rz_nn) (by positivity)
  have hx_hi : xMid R z ≤ 194 / 1000 := by
    rw [xMid_def, div_le_iff₀ (by positivity)]
    have h1Rz_le : 1 - R * z ≤ 1 := by nlinarith
    have hnum : z * (1 - R * z) ≤ 571 / 5000 := by nlinarith
    nlinarith
  have hy_hi : yMid R z < 22 / 100 := by
    rw [yMid_def]
    have h1' : alphaMid R * xMid R z / gammaSqMid R ≤ (224 / 1000) * (194 / 1000) / (31 / 100) := by
      gcongr
    have h2' : R ^ 2 * xMid R z ^ 2 / (2 * gammaSqMid R ^ 2) ≤
        (611 / 1000) ^ 2 * (194 / 1000) ^ 2 / (2 * (31 / 100) ^ 2) := by gcongr
    linarith
  have hA_pos : 0 < alphaMid R + xMid R z := by linarith
  have hA_lt_R : alphaMid R + xMid R z < R := by
    rw [xMid_add_alpha_eq (by linarith) hRz.ne', div_lt_iff₀ (by positivity), mMid_def]; nlinarith
  have hB2_pos : 0 < gammaSqMid R - 2 * alphaMid R * xMid R z - xMid R z ^ 2 := by
    rw [show gammaSqMid R - 2 * alphaMid R * xMid R z - xMid R z ^ 2 =
        R ^ 2 - (alphaMid R + xMid R z) ^ 2 from by rw [gammaSqMid_def]; ring]
    nlinarith
  exact ⟨hRz, hx0, hx_hi, hy_hi, hA_pos, hA_lt_R, hB2_pos⟩

private lemma trig_arcsin_alpha {R : ℝ} (hR : R ∈ Icc ROne RZero) :
    Real.sin (Real.arcsin (alphaMid R / R)) = alphaMid R / R ∧
      Real.cos (Real.arcsin (alphaMid R / R)) = gammaMid R / R := by
  obtain ⟨⟨h1, _⟩, _, _, _, _, ⟨ha1, ha2⟩, ⟨hg1, _⟩⟩ := mid_param_bounds hR
  have hle : alphaMid R / R ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hpos : 0 < alphaMid R / R := div_pos (by linarith) (by linarith)
  refine ⟨Real.sin_arcsin (by linarith) hle, ?_⟩
  rw [Real.cos_arcsin]
  have hrad : 1 - (alphaMid R / R) ^ 2 = (gammaMid R / R) ^ 2 := by
    rw [gammaMid_def, div_pow, div_pow, Real.sq_sqrt (by linarith), gammaSqMid_def]; field_simp
  have hg_nn : 0 ≤ gammaMid R / R :=
    div_nonneg (by rw [gammaMid_def]; exact Real.sqrt_nonneg _) (by linarith)
  rw [hrad, Real.sqrt_sq hg_nn]

private lemma aProfile_thetaFromZ {R z : ℝ} (hR : R ∈ Icc ROne RZero) (hz : z ∈ Icc 0 cMid) :
    aProfile R (thetaFromZ R z) = alphaMid R + xMid R z ∧
      Real.sin (thetaFromZ R z) =
        (gammaMid R * (alphaMid R + xMid R z) -
          alphaMid R * Real.sqrt (gammaSqMid R - 2 * alphaMid R * xMid R z - xMid R z ^ 2)) /
          R ^ 2 ∧
      lProfile R (thetaFromZ R z) = R - z := by
  obtain ⟨⟨h1, _⟩, _, ⟨hm1, _⟩, _, _, _, ⟨hg1, _⟩⟩ := mid_param_bounds hR
  obtain ⟨hRz, _, _, _, hA_pos, hA_lt, hB2_pos⟩ := positive_z_bounds hR hz
  obtain ⟨hsin0, hcos0⟩ := trig_arcsin_alpha hR
  set A := alphaMid R + xMid R z
  set B := Real.sqrt (gammaSqMid R - 2 * alphaMid R * xMid R z - xMid R z ^ 2)
  have hA_div_pos : 0 < A / R := div_pos hA_pos (by linarith)
  have hsin1 : Real.sin (Real.arcsin (A / R)) = A / R :=
    Real.sin_arcsin (by linarith) ((div_le_one (by linarith)).mpr hA_lt.le)
  have hcos1 : Real.cos (Real.arcsin (A / R)) = B / R := by
    rw [Real.cos_arcsin]
    have hB_sq : B ^ 2 = R ^ 2 - A ^ 2 := by
      rw [Real.sq_sqrt hB2_pos.le, gammaSqMid_def]; ring
    have hrad : 1 - (A / R) ^ 2 = (B / R) ^ 2 := by field_simp; linarith
    rw [hrad, Real.sqrt_sq (div_nonneg (Real.sqrt_nonneg _) (by linarith))]
  have ha_eq : aProfile R (thetaFromZ R z) = A := by
    rw [aProfile_def, thetaFromZ, Real.cos_sub, Real.sin_sub, hsin1, hsin0, hcos1, hcos0]
    have hR2 : alphaMid R ^ 2 + gammaMid R ^ 2 = R ^ 2 := by
      rw [gammaMid_def, Real.sq_sqrt (by linarith), gammaSqMid_def]; ring
    field_simp; nlinarith [hR2]
  have hsin_eq : Real.sin (thetaFromZ R z) = (gammaMid R * A - alphaMid R * B) / R ^ 2 := by
    rw [thetaFromZ, Real.sin_sub, hsin1, hsin0, hcos1, hcos0]; field_simp
  have hl_eq : lProfile R (thetaFromZ R z) = R - z := by
    rw [lProfile_def, ha_eq]
    have hA_eq := xMid_add_alpha_eq (by linarith) hRz.ne'
    have hrad : mMid R + A ^ 2 = ((mMid R + (R - z) ^ 2) / (2 * (R - z))) ^ 2 := by
      dsimp only [A]; rw [hA_eq]; field_simp; ring
    rw [hrad, Real.sqrt_sq (by positivity)]
    dsimp only [A]; rw [hA_eq]; field_simp; ring
  exact ⟨ha_eq, hsin_eq, hl_eq⟩

/-- Value `lProfile R (thetaPlus R) = sMid R` at the positive cap cutoff angle `\theta_+(R)`. -/
theorem lProfile_thetaPlus {R : ℝ} (hR : R ∈ Icc ROne RZero) :
    lProfile R (thetaPlus R) = sMid R := by
  have hc_mem : cMid ∈ Icc (0 : ℝ) cMid := ⟨by rw [cMid_def]; norm_num, le_rfl⟩
  have hl := (aProfile_thetaFromZ hR hc_mem).2.2
  rw [thetaPlus_def, ← thetaFromZ, hl, sMid_def]

private lemma thetaPlus_bounds {R : ℝ} (hR : R ∈ Icc ROne RZero) :
    0 ≤ thetaPlus R ∧ Real.arcsin (alphaMid R / R) + thetaPlus R < Real.pi / 2 := by
  obtain ⟨⟨h1, _⟩, _, _, _, _, _, _⟩ := mid_param_bounds hR
  have hc_mem : cMid ∈ Icc (0 : ℝ) cMid := ⟨by rw [cMid_def]; norm_num, le_rfl⟩
  obtain ⟨_, hx0, _, _, _, hA_lt, _⟩ := positive_z_bounds hR hc_mem
  refine ⟨?_, ?_⟩
  · rw [thetaPlus_def, sub_nonneg]
    exact Real.arcsin_le_arcsin (div_le_div_of_nonneg_right (by linarith) (by linarith))
  · rw [thetaPlus_def, add_sub_cancel]
    exact Real.arcsin_lt_pi_div_two.mpr ((div_lt_one (by linarith)).mpr hA_lt)

/-- Monotonicity of `aProfile R` on `[0, thetaPlus R]`:
`\gamma \cos \theta - \alpha \sin \theta ≥ 0`. -/
theorem aProfile_deriv_nonneg {R θ : ℝ} (hR : R ∈ Icc ROne RZero)
    (hθ : θ ∈ Icc 0 (thetaPlus R)) :
    0 ≤ gammaMid R * Real.cos θ - alphaMid R * Real.sin θ := by
  obtain ⟨⟨h1, _⟩, _, _, _, _, ⟨ha1, _⟩, _⟩ := mid_param_bounds hR
  obtain ⟨_, hsum_lt⟩ := thetaPlus_bounds hR
  obtain ⟨hsin0, hcos0⟩ := trig_arcsin_alpha hR
  have hid : gammaMid R * Real.cos θ - alphaMid R * Real.sin θ =
      R * Real.cos (θ + Real.arcsin (alphaMid R / R)) := by
    rw [Real.cos_add, hcos0, hsin0]; field_simp
  rw [hid]
  refine mul_nonneg (by linarith) (Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩)
  · have : 0 ≤ Real.arcsin (alphaMid R / R) :=
      Real.arcsin_nonneg.mpr (div_nonneg (by linarith) (by linarith))
    linarith [hθ.1, Real.pi_pos]
  · linarith [hθ.2]

/-- Range bound `sMid R ≤ lProfile R θ ≤ R` for `0 ≤ θ ≤ thetaPlus R`. -/
theorem lProfile_mem_Icc {R θ : ℝ} (hR : R ∈ Icc ROne RZero)
    (hθ : θ ∈ Icc 0 (thetaPlus R)) :
    sMid R ≤ lProfile R θ ∧ lProfile R θ ≤ R := by
  obtain ⟨⟨h1, _⟩, _, ⟨hm1, _⟩, _, _, ⟨ha1, _⟩, _⟩ := mid_param_bounds hR
  obtain ⟨_, hsum_lt⟩ := thetaPlus_bounds hR
  obtain ⟨hsin0, hcos0⟩ := trig_arcsin_alpha hR
  set φ₀ := Real.arcsin (alphaMid R / R)
  have hφ0_nn : 0 ≤ φ₀ := Real.arcsin_nonneg.mpr (div_nonneg (by linarith) (by linarith))
  have ha_eq : ∀ t : ℝ, aProfile R t = R * Real.sin (t + φ₀) := fun t ↦ by
    rw [aProfile_def, Real.sin_add, hsin0, hcos0]; field_simp; ring
  have hsin_mono1 := Real.sin_le_sin_of_le_of_le_pi_div_two
    (x := 0 + φ₀) (y := θ + φ₀) (by linarith [Real.pi_pos]) (by linarith [hθ.2])
    (by linarith [hθ.1])
  have hsin_mono2 := Real.sin_le_sin_of_le_of_le_pi_div_two
    (x := θ + φ₀) (y := thetaPlus R + φ₀) (by linarith [hθ.1, Real.pi_pos]) (by linarith [hsum_lt])
    (by linarith [hθ.2])
  have ha_range : alphaMid R ≤ aProfile R θ ∧ aProfile R θ ≤ aProfile R (thetaPlus R) := by
    rw [ha_eq θ, ha_eq (thetaPlus R)]
    have ha0 : R * Real.sin (0 + φ₀) = alphaMid R := by rw [zero_add, hsin0]; field_simp
    exact ⟨ha0 ▸ mul_le_mul_of_nonneg_left hsin_mono1 (by linarith),
      mul_le_mul_of_nonneg_left hsin_mono2 (by linarith)⟩
  have hdec : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b →
      Real.sqrt (mMid R + b ^ 2) - b ≤ Real.sqrt (mMid R + a ^ 2) - a := by
    intro a b ha hab
    have hmp : 0 < mMid R := by linarith
    have hnum_le : Real.sqrt (mMid R + a ^ 2) + a ≤ Real.sqrt (mMid R + b ^ 2) + b := by
      linarith [Real.sqrt_le_sqrt (by nlinarith : mMid R + a ^ 2 ≤ mMid R + b ^ 2)]
    have hda : 0 < Real.sqrt (mMid R + a ^ 2) + a := by positivity
    have hma : (Real.sqrt (mMid R + a ^ 2) - a) * (Real.sqrt (mMid R + a ^ 2) + a) = mMid R := by
      nlinarith [Real.sq_sqrt (by positivity : 0 ≤ mMid R + a ^ 2)]
    have hmb : (Real.sqrt (mMid R + b ^ 2) - b) * (Real.sqrt (mMid R + b ^ 2) + b) = mMid R := by
      nlinarith [Real.sq_sqrt (by positivity : 0 ≤ mMid R + b ^ 2)]
    have hdiv : ∀ {u : ℝ}, 0 ≤ u → (Real.sqrt (mMid R + u ^ 2) - u) *
        (Real.sqrt (mMid R + u ^ 2) + u) = mMid R →
        Real.sqrt (mMid R + u ^ 2) - u = mMid R / (Real.sqrt (mMid R + u ^ 2) + u) :=
      fun hu heq ↦ eq_div_of_mul_eq (by positivity) heq
    rw [hdiv (ha.trans hab) hmb, hdiv ha hma]
    exact div_le_div_of_nonneg_left hmp.le hda hnum_le
  have hl0 : lProfile R 0 = R := by
    rw [lProfile_def, aProfile_def, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, add_zero]
    have hrad : mMid R + alphaMid R ^ 2 = (1 / (2 * R)) ^ 2 := by
      rw [mMid_def, alphaMid_def]; field_simp; ring
    rw [hrad, Real.sqrt_sq (by positivity), alphaMid_def]; field_simp; ring
  have ha0 : aProfile R 0 = alphaMid R := by rw [aProfile_def, Real.cos_zero, Real.sin_zero]; ring
  refine ⟨?_, ?_⟩
  · calc sMid R = lProfile R (thetaPlus R) := (lProfile_thetaPlus hR).symm
      _ ≤ lProfile R θ := by
          rw [lProfile_def, lProfile_def]
          exact hdec (by linarith) ha_range.2
  · calc lProfile R θ ≤ lProfile R 0 := by
          rw [lProfile_def, lProfile_def, ha0]
          exact hdec (by linarith) ha_range.1
      _ = R := hl0

private lemma thetaFromZ_hasDerivAt {R z : ℝ} (hR : R ∈ Icc ROne RZero) (hz : z ∈ Icc 0 cMid) :
    HasDerivAt (thetaFromZ R)
      ((mMid R + (R - z) ^ 2) /
        (2 * (R - z) ^ 2 * Real.sqrt (gammaSqMid R - 2 * alphaMid R * xMid R z - xMid R z ^ 2)))
      z := by
  obtain ⟨⟨h1, _⟩, _, _, _, _, _, _⟩ := mid_param_bounds hR
  obtain ⟨hRz, _, _, _, hA_pos, hA_lt, hB2_pos⟩ := positive_z_bounds hR hz
  have hev : (fun t ↦ (alphaMid R + xMid R t) / R) =ᶠ[𝓝 z]
      (fun t ↦ (mMid R - (R - t) ^ 2) / (2 * R * (R - t))) := by
    filter_upwards [(continuous_const.sub continuous_id).continuousAt.eventually_ne hRz.ne'] with
      t ht
    have ht' : R - t ≠ 0 := ht
    rw [alphaMid_def, xMid_def, mMid_def]; field_simp; ring
  have h1t : HasDerivAt (fun t : ℝ ↦ R - t) (-1) z :=
    ((hasDerivAt_id' z).const_sub R).congr_deriv (by ring)
  have hd_frac : HasDerivAt (fun t ↦ (alphaMid R + xMid R t) / R)
      ((mMid R + (R - z) ^ 2) / (2 * R * (R - z) ^ 2)) z := by
    have hp := (hasDerivAt_pow 2 (R - z)).comp z h1t
    have hnum := hp.const_sub (mMid R)
    have hden := h1t.const_mul (2 * R)
    have hdiv : HasDerivAt (fun t ↦ (mMid R - (R - t) ^ 2) / (2 * R * (R - t)))
        ((mMid R + (R - z) ^ 2) / (2 * R * (R - z) ^ 2)) z :=
      (hnum.fun_div hden (by positivity)).congr_deriv
        (by dsimp only [Function.comp_def]; field_simp; ring)
    exact hdiv.congr_of_eventuallyEq hev
  have hm1 : (alphaMid R + xMid R z) / R ≠ -1 := by
    have hpos : 0 < (alphaMid R + xMid R z) / R := div_pos hA_pos (by linarith)
    linarith
  have h1' : (alphaMid R + xMid R z) / R ≠ 1 := ((div_lt_one (by linarith)).mpr hA_lt).ne
  have harc := ((Real.hasDerivAt_arcsin hm1 h1').comp z hd_frac).sub_const
    (Real.arcsin (alphaMid R / R))
  have hfun : (fun t ↦ Real.arcsin ((alphaMid R + xMid R t) / R) - Real.arcsin (alphaMid R / R)) =
      thetaFromZ R := rfl
  refine (hfun ▸ harc).congr_deriv ?_
  have hB_sq : Real.sqrt (gammaSqMid R - 2 * alphaMid R * xMid R z - xMid R z ^ 2) ^ 2 =
      R ^ 2 - (alphaMid R + xMid R z) ^ 2 := by
    rw [Real.sq_sqrt hB2_pos.le, gammaSqMid_def]; ring
  have hrad : Real.sqrt (1 - ((alphaMid R + xMid R z) / R) ^ 2) =
      Real.sqrt (gammaSqMid R - 2 * alphaMid R * xMid R z - xMid R z ^ 2) / R := by
    rw [← Real.sqrt_sq (div_nonneg (Real.sqrt_nonneg _) (by linarith))]
    congr 1; rw [div_pow, div_pow, hB_sq]; field_simp
  rw [hrad]
  have hB_ne : Real.sqrt (gammaSqMid R - 2 * alphaMid R * xMid R z - xMid R z ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr hB2_pos).ne'
  field_simp

private lemma phiMid_intervalIntegrable {R : ℝ} (hR : R ∈ Icc ROne RZero) :
    IntervalIntegrable (phiMid R) volume 0 cMid := by
  have hc0 : (0 : ℝ) ≤ cMid := by rw [cMid_def]; norm_num
  refine ContinuousOn.intervalIntegrable_of_Icc hc0 ?_
  intro z hz
  obtain ⟨hRz, _, _, _, _, _, _⟩ := positive_z_bounds hR hz
  obtain ⟨⟨h1', _⟩, _, _, _, ⟨hH1, _⟩, _, ⟨hg1, _⟩⟩ := mid_param_bounds hR
  change ContinuousWithinAt (fun t ↦
    (4 * Real.pi * (cMid - t) ^ 2 * tangentPoly (mMid R) (sMid R) (R - t) *
        (t * (1 - R * t) / (2 * R * (R - t))) /
        (3 * HMid R * (R - t) ^ 2 * gammaSqMid R)) *
      (1 + alphaMid R * (t * (1 - R * t) / (2 * R * (R - t))) / (2 * gammaSqMid R)) *
      (1 + (alphaMid R * (t * (1 - R * t) / (2 * R * (R - t))) / gammaSqMid R +
          R ^ 2 * (t * (1 - R * t) / (2 * R * (R - t))) ^ 2 / (2 * gammaSqMid R ^ 2)) +
        (alphaMid R * (t * (1 - R * t) / (2 * R * (R - t))) / gammaSqMid R +
          R ^ 2 * (t * (1 - R * t) / (2 * R * (R - t))) ^ 2 / (2 * gammaSqMid R ^ 2)) ^ 2))
    (Icc 0 cMid) z
  simp_rw [tangentPoly_def]
  fun_prop (disch := positivity)

/-- Positive contact-cap lower bound: four caps times `2\pi` divided by `3a - 2` is at least
`pPlus R`. -/
theorem positive_cap_integral_ge {R : ℝ} (hR : R ∈ Icc ROne RZero) :
    pPlus R ≤
      8 * Real.pi *
        (∫ θ in (0 : ℝ)..thetaPlus R, tangentGap (mMid R) (sMid R) (lProfile R θ) * Real.sin θ) /
        (3 * tangentA (mMid R) (sMid R) - 2) := by
  obtain ⟨⟨h1, _⟩, ⟨hs1, _⟩, ⟨hm1, _⟩, ⟨hq1, _⟩, ⟨hH1, _⟩, _, ⟨hg1, _⟩⟩ := mid_param_bounds hR
  have hc0 : (0 : ℝ) ≤ cMid := by rw [cMid_def]; norm_num
  have hderiv : ∀ z ∈ uIcc (0 : ℝ) cMid,
      HasDerivAt (thetaFromZ R)
        ((mMid R + (R - z) ^ 2) /
          (2 * (R - z) ^ 2 * Real.sqrt (gammaSqMid R - 2 * alphaMid R * xMid R z - xMid R z ^ 2)))
        z := fun z hz ↦ thetaFromZ_hasDerivAt hR (uIcc_of_le hc0 ▸ hz)
  have hcont_d_Icc : ContinuousOn
      (fun z ↦ (mMid R + (R - z) ^ 2) /
        (2 * (R - z) ^ 2 * Real.sqrt (gammaSqMid R - 2 * alphaMid R * xMid R z - xMid R z ^ 2)))
      (Icc 0 cMid) := by
    intro z hz
    obtain ⟨hRz, _, _, _, _, _, hB2_pos⟩ := positive_z_bounds hR hz
    have hc_Rz : ContinuousWithinAt (fun t : ℝ ↦ R - t) (Icc 0 cMid) z :=
      continuousWithinAt_const.sub continuousWithinAt_id
    have hc_x : ContinuousWithinAt (xMid R) (Icc 0 cMid) z := by
      change ContinuousWithinAt (fun t ↦ t * (1 - R * t) / (2 * R * (R - t))) (Icc 0 cMid) z
      exact (continuousWithinAt_id.mul (continuousWithinAt_const.sub
        (continuousWithinAt_const.mul continuousWithinAt_id))).div
        (continuousWithinAt_const.mul hc_Rz) (by positivity)
    have hc_B : ContinuousWithinAt
        (fun t ↦ Real.sqrt (gammaSqMid R - 2 * alphaMid R * xMid R t - xMid R t ^ 2))
        (Icc 0 cMid) z :=
      ((continuousWithinAt_const.sub (continuousWithinAt_const.mul hc_x)).sub (hc_x.pow 2)).sqrt
    exact (continuousWithinAt_const.add (hc_Rz.pow 2)).div
      ((continuousWithinAt_const.mul (hc_Rz.pow 2)).mul hc_B) (by positivity)
  have hcont_d : ContinuousOn
      (fun z ↦ (mMid R + (R - z) ^ 2) /
        (2 * (R - z) ^ 2 * Real.sqrt (gammaSqMid R - 2 * alphaMid R * xMid R z - xMid R z ^ 2)))
      (uIcc (0 : ℝ) cMid) := (uIcc_of_le hc0).symm ▸ hcont_d_Icc
  have hcont_g : Continuous fun θ ↦ tangentGap (mMid R) (sMid R) (lProfile R θ) * Real.sin θ := by
    have hden : ∀ θ, lProfile R θ ^ 2 + mMid R ≠ 0 := fun θ ↦ by positivity
    have hl_cont : Continuous (lProfile R) := by
      change Continuous (fun θ ↦
        Real.sqrt (mMid R + (alphaMid R * Real.cos θ + gammaMid R * Real.sin θ) ^ 2) -
          (alphaMid R * Real.cos θ + gammaMid R * Real.sin θ))
      exact (Continuous.sqrt (continuous_const.add (((continuous_const.mul Real.continuous_cos).add
        (continuous_const.mul Real.continuous_sin)).pow 2))).sub
        ((continuous_const.mul Real.continuous_cos).add
          (continuous_const.mul Real.continuous_sin))
    have hg_cont : Continuous (fun θ ↦ tangentGap (mMid R) (sMid R) (lProfile R θ)) := by
      simp_rw [tangentGap_def]
      exact ((continuous_const.mul (hl_cont.pow 3)).add continuous_const).sub
        ((continuous_const.mul (hl_cont.pow 3)).div ((hl_cont.pow 2).add continuous_const) hden)
    exact hg_cont.mul Real.continuous_sin
  have hsub := intervalIntegral.integral_comp_mul_deriv hderiv hcont_d hcont_g
  have hθ0 : thetaFromZ R 0 = 0 := by rw [thetaFromZ, xMid_def]; simp
  have hθc : thetaFromZ R cMid = thetaPlus R := by rw [thetaPlus_def, thetaFromZ]
  rw [hθ0, hθc] at hsub
  have hq_ne : qMid R ≠ 0 := by linarith
  have h3a2_pos : 0 < 3 * tangentA (mMid R) (sMid R) - 2 := by
    rw [three_mul_tangentA_sub_two_eq hq_ne]; positivity
  rw [le_div_iff₀ h3a2_pos, ← hsub]
  have hptwise : ∀ z ∈ Icc (0 : ℝ) cMid,
      (2 * HMid R / qMid R ^ 2) / (8 * Real.pi) * phiMid R z ≤
        tangentGap (mMid R) (sMid R) (lProfile R (thetaFromZ R z)) * Real.sin (thetaFromZ R z) *
          ((mMid R + (R - z) ^ 2) /
            (2 * (R - z) ^ 2 *
              Real.sqrt (gammaSqMid R - 2 * alphaMid R * xMid R z - xMid R z ^ 2))) := by
    intro z hz
    obtain ⟨hRz, hx0, _, hy_hi, _, _, hB2_pos⟩ := positive_z_bounds hR hz
    obtain ⟨_, hsin_eq, hl_eq⟩ := aProfile_thetaFromZ hR hz
    have hy_lt1 : alphaMid R * xMid R z / gammaSqMid R +
        R ^ 2 * xMid R z ^ 2 / (2 * gammaSqMid R ^ 2) < 1 := by
      rw [← yMid_def]; linarith
    have hjac := jacobian_lower hR hx0 hB2_pos hy_lt1
    set B := Real.sqrt (gammaSqMid R - 2 * alphaMid R * xMid R z - xMid R z ^ 2)
    have hB_pos : 0 < B := Real.sqrt_pos.mpr hB2_pos
    have hfac := tangentGap_eq_factor (m := mMid R) (s := sMid R) (v := R - z)
      (by positivity) (by positivity)
    rw [← qMid_def] at hfac
    have hgap : tangentGap (mMid R) (sMid R) (R - z) =
        2 * (cMid - z) ^ 2 * tangentPoly (mMid R) (sMid R) (R - z) /
          (3 * qMid R ^ 2 * (mMid R + (R - z) ^ 2)) := by
      have hs_sub : sMid R - (R - z) = -(cMid - z) := by rw [sMid_def]; ring
      have hmv : mMid R + (R - z) ^ 2 ≠ 0 := by positivity
      calc tangentGap (mMid R) (sMid R) (R - z)
          = ((mMid R + (R - z) ^ 2) * tangentGap (mMid R) (sMid R) (R - z)) /
              (mMid R + (R - z) ^ 2) := by field_simp
        _ = (2 * (sMid R - (R - z)) ^ 2 * tangentPoly (mMid R) (sMid R) (R - z) /
              (3 * qMid R ^ 2)) / (mMid R + (R - z) ^ 2) := by rw [hfac]
        _ = _ := by rw [hs_sub]; field_simp
    rw [hl_eq, hsin_eq, hgap]
    have hpoly_nn :=
      tangentPoly_nonneg (m := mMid R) (s := sMid R) (by linarith) (by linarith) hRz.le
    have hc_nn : 0 ≤ (cMid - z) ^ 2 * tangentPoly (mMid R) (sMid R) (R - z) /
        (3 * qMid R ^ 2 * (R - z) ^ 2 * R ^ 2) := by positivity
    have hRHS_eq : (2 * (cMid - z) ^ 2 * tangentPoly (mMid R) (sMid R) (R - z) /
          (3 * qMid R ^ 2 * (mMid R + (R - z) ^ 2))) *
        ((gammaMid R * (alphaMid R + xMid R z) - alphaMid R * B) / R ^ 2) *
        ((mMid R + (R - z) ^ 2) / (2 * (R - z) ^ 2 * B)) =
        ((cMid - z) ^ 2 * tangentPoly (mMid R) (sMid R) (R - z) /
          (3 * qMid R ^ 2 * (R - z) ^ 2 * R ^ 2)) *
        (gammaMid R * (alphaMid R + xMid R z) / B - alphaMid R) := by field_simp
    have hLHS_eq : (2 * HMid R / qMid R ^ 2) / (8 * Real.pi) * phiMid R z =
        ((cMid - z) ^ 2 * tangentPoly (mMid R) (sMid R) (R - z) /
          (3 * qMid R ^ 2 * (R - z) ^ 2 * R ^ 2)) *
        ((R ^ 2 * xMid R z / gammaSqMid R) * (1 + alphaMid R * xMid R z / (2 * gammaSqMid R)) *
          (1 + yMid R z + yMid R z ^ 2)) := by
      rw [phiMid_def, yMid_def]; field_simp; ring
    rw [hLHS_eq, hRHS_eq]
    exact mul_le_mul_of_nonneg_left hjac hc_nn
  have hint_l : IntervalIntegrable (fun z ↦ (2 * HMid R / qMid R ^ 2) / (8 * Real.pi) * phiMid R z)
      volume 0 cMid := (phiMid_intervalIntegrable hR).const_mul _
  have hint_r : IntervalIntegrable
      (fun z ↦ tangentGap (mMid R) (sMid R) (lProfile R (thetaFromZ R z)) *
        Real.sin (thetaFromZ R z) *
        ((mMid R + (R - z) ^ 2) /
          (2 * (R - z) ^ 2 *
            Real.sqrt (gammaSqMid R - 2 * alphaMid R * xMid R z - xMid R z ^ 2))))
      volume 0 cMid := by
    refine ContinuousOn.intervalIntegrable_of_Icc hc0 ?_
    intro z hz
    have htc : ContinuousAt (thetaFromZ R) z :=
      (hderiv z (uIcc_of_le hc0 |>.symm ▸ hz)).continuousAt
    exact ((hcont_g.continuousAt.comp htc).continuousWithinAt).mul (hcont_d_Icc z hz)
  have hmono := intervalIntegral.integral_mono_on hc0 hint_l hint_r hptwise
  rw [intervalIntegral.integral_const_mul, ← pPlus_def] at hmono
  rw [three_mul_tangentA_sub_two_eq hq_ne]
  calc pPlus R * (2 * HMid R / qMid R ^ 2)
      = 8 * Real.pi * ((2 * HMid R / qMid R ^ 2) / (8 * Real.pi) * pPlus R) := by field_simp
    _ ≤ 8 * Real.pi * _ := mul_le_mul_of_nonneg_left hmono (by positivity)

private lemma hasDerivAt_mMid_local (R : ℝ) : HasDerivAt mMid (-2 * R) R := by
  have h := (hasDerivAt_pow 2 R).const_sub 1
  exact (h.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun r ↦ (mMid_def r).symm)).congr_deriv (by ring)

private lemma hasDerivAt_sMid_local (R : ℝ) : HasDerivAt sMid 1 R :=
  ((hasDerivAt_id' R).sub_const cMid).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun r ↦ (sMid_def r).symm)

private lemma hasDerivAt_HMid_local (R : ℝ) :
    HasDerivAt HMid (-4 * R - 2 * cMid + 4 * cMid * qMid R) R := by
  have hq : HasDerivAt qMid (-2 * cMid) R := by
    have h : HasDerivAt (fun r : ℝ ↦ 1 - 2 * cMid * r + cMid ^ 2) (-2 * cMid) R := by
      have h1 := ((hasDerivAt_id' R).const_mul (2 * cMid)).const_sub 1
      exact (h1.add_const (cMid ^ 2)).congr_deriv (by ring)
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ qMid_eq_linear r)
  have hs2 := (hasDerivAt_pow 2 (sMid R)).comp R (hasDerivAt_sMid_local R)
  have hq2 := (hasDerivAt_pow 2 (qMid R)).comp R hq
  have hfull := (hs2.fun_add ((hasDerivAt_mMid_local R).const_mul 3)).fun_sub hq2
  have hfun : (fun r : ℝ ↦ sMid r ^ 2 + 3 * mMid r - qMid r ^ 2) = HMid :=
    funext fun r ↦ (HMid_def r).symm
  refine (hfun ▸ hfull).congr_deriv ?_
  rw [sMid_def]; ring

private noncomputable def kMid (R z : ℝ) : ℝ :=
  tangentPoly (mMid R) (sMid R) (R - z) / (R - z) ^ 2

private noncomputable def capX (R z : ℝ) : ℝ :=
  2 * R * z * (1 - R * z) / ((R - z) * (4 * R ^ 2 - 1))

private noncomputable def xLogDeriv (R z : ℝ) : ℝ :=
  -z / (1 - R * z) - 1 / R - 1 / (R - z) - 2 / (R * (4 * R ^ 2 - 1))

private lemma antitoneOn_mid {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Icc ROne RZero))
    (hderiv : ∀ R ∈ Ioo ROne RZero, ∃ d, HasDerivAt f d R ∧ d ≤ 0) :
    AntitoneOn f (Icc ROne RZero) :=
  antitoneOn_of_deriv_nonpos (convex_Icc ROne RZero) hcont
    (fun R hR ↦ by
      rw [interior_Icc] at hR
      exact (hderiv R hR).choose_spec.1.differentiableAt.differentiableWithinAt)
    fun R hR ↦ by
      rw [interior_Icc] at hR
      obtain ⟨d, hd, hd_le⟩ := hderiv R hR
      rwa [hd.deriv]

private lemma antitoneOn_mul_nonneg {f g : ℝ → ℝ} {s : Set ℝ}
    (hf : AntitoneOn f s) (hg : AntitoneOn g s)
    (hf0 : ∀ x ∈ s, 0 ≤ f x) (hg0 : ∀ x ∈ s, 0 ≤ g x) :
    AntitoneOn (fun x ↦ f x * g x) s :=
  fun x hx y hy hxy ↦ mul_le_mul (hf hx hy hxy) (hg hx hy hxy) (hg0 y hy) (hf0 x hx)

private lemma xLogDeriv_le {R z : ℝ} (hR : R ∈ Icc ROne RZero) (hz : z ∈ Ioo 0 cMid) :
    xLogDeriv R z ≤ -99 / 10 := by
  obtain ⟨⟨h1, h2⟩, _, _, _, _, _, _⟩ := mid_param_bounds hR
  have hzc : z ≤ (571 / 5000 : ℝ) := by rw [← cMid_def]; exact hz.2.le
  have hz0 : 0 ≤ z := hz.1.le
  have h1Rz : 0 ≤ 1 - R * z := by nlinarith
  rw [xLogDeriv]
  have h1' : -(z / (1 - R * z)) ≤ 0 := neg_nonpos.mpr (div_nonneg hz0 h1Rz)
  have h2' : -(1 / (R - z)) ≤ -(1 / R) :=
    neg_le_neg (one_div_le_one_div_of_le (by linarith) (by linarith))
  have h3' : -(1 / R) ≤ -(1 / (611 / 1000)) :=
    neg_le_neg (one_div_le_one_div_of_le (by linarith) h2)
  have h4' : -(2 / (R * (4 * R ^ 2 - 1))) ≤ -(2 / ((611 / 1000) * (4 * (611 / 1000) ^ 2 - 1))) :=
    neg_le_neg (div_le_div_of_nonneg_left (by norm_num) (by nlinarith) (by nlinarith))
  have hnum : -(1 / (611 / 1000 : ℝ)) - 1 / (611 / 1000) -
      2 / ((611 / 1000) * (4 * (611 / 1000) ^ 2 - 1)) ≤ -99 / 10 := by norm_num
  linarith [show -z / (1 - R * z) - 1 / R - 1 / (R - z) - 2 / (R * (4 * R ^ 2 - 1)) =
    -(z / (1 - R * z)) + -(1 / R) + -(1 / (R - z)) + -(2 / (R * (4 * R ^ 2 - 1))) by ring]

private lemma kMid_hasDerivAt {R z : ℝ} (hRz : R - z ≠ 0) :
    let m := mMid R
    let s := sMid R
    let v := R - z
    let pR :=
      (-4 * R * s ^ 3 + 6 * m * s ^ 2) + (-8 * R * s ^ 2 * v + 8 * m * s * v + 4 * m * s ^ 2) +
        (-12 * R * s * v ^ 2 + 6 * m * v ^ 2 + 12 * m * s * v) + (-6 * R * v ^ 3 + 9 * m * v ^ 2) +
        (6 * s ^ 2 * v ^ 2 + 4 * s ^ 3 * v) + (2 * s * v ^ 3 + 3 * s ^ 2 * v ^ 2)
    HasDerivAt (fun r ↦ kMid r z) ((pR * v - 2 * tangentPoly m s v) / v ^ 3) R := by
  intro m s v pR
  have hm := hasDerivAt_mMid_local R
  have hs := hasDerivAt_sMid_local R
  have hv : HasDerivAt (fun r : ℝ ↦ r - z) 1 R := (hasDerivAt_id' R).sub_const z
  have hs2 := (hasDerivAt_pow 2 (sMid R)).comp R hs
  have hs3 := (hasDerivAt_pow 3 (sMid R)).comp R hs
  have hv2 := (hasDerivAt_pow 2 (R - z)).comp R hv
  have hv3 := (hasDerivAt_pow 3 (R - z)).comp R hv
  have hP : HasDerivAt (fun r ↦ tangentPoly (mMid r) (sMid r) (r - z)) pR R := by
    have hd := ((((((hm.const_mul 2).fun_mul hs3).fun_add
      (((hm.const_mul 4).fun_mul hs2).fun_mul hv)).fun_add
      (((hm.const_mul 6).fun_mul hs).fun_mul hv2)).fun_add
      ((hm.const_mul 3).fun_mul hv3)).fun_add
      ((hs3.const_mul 2).fun_mul hv2)).fun_add (hs2.fun_mul hv3)
    refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ by
      dsimp only [Function.comp_def]; rw [tangentPoly_def])).congr_deriv ?_
    dsimp only [Function.comp_def, pR, m, s, v]; ring
  have hq := (hP.fun_div hv2 (pow_ne_zero 2 hRz)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)
  refine hq.congr_deriv ?_
  dsimp only [Function.comp_def, m, s, v]
  norm_num
  field_simp

private lemma capX_hasDerivAt {R z : ℝ} (hR : R ≠ 0) (hRz : R - z ≠ 0)
    (h1Rz : 1 - R * z ≠ 0) (h4R : 4 * R ^ 2 - 1 ≠ 0) :
    HasDerivAt (fun r ↦ capX r z) (capX R z * xLogDeriv R z) R := by
  have hnum : HasDerivAt (fun r : ℝ ↦ 2 * r * z * (1 - r * z))
      (2 * z * (1 - R * z) + 2 * R * z * (-z)) R :=
    ((((hasDerivAt_id' R).const_mul 2).mul_const z).fun_mul
      (((hasDerivAt_id' R).mul_const z).const_sub 1)).congr_deriv (by ring)
  have hden : HasDerivAt (fun r : ℝ ↦ (r - z) * (4 * r ^ 2 - 1))
      (1 * (4 * R ^ 2 - 1) + (R - z) * (8 * R)) R :=
    (((hasDerivAt_id' R).sub_const z).fun_mul
      (((hasDerivAt_pow 2 R).const_mul 4).sub_const 1)).congr_deriv (by ring)
  refine (hnum.fun_div hden (mul_ne_zero hRz h4R)).congr_deriv ?_
  rw [capX, xLogDeriv]
  have hxlog : -z / (1 - R * z) - 1 / R - 1 / (R - z) - 2 / (R * (4 * R ^ 2 - 1)) =
      (-z * R * (R - z) * (4 * R ^ 2 - 1) - (1 - R * z) * (R - z) * (4 * R ^ 2 - 1) -
        R * (1 - R * z) * (4 * R ^ 2 - 1) - 2 * (1 - R * z) * (R - z)) /
        (R * (R - z) * (1 - R * z) * (4 * R ^ 2 - 1)) := by
    rw [div_sub_div _ _ h1Rz hR, div_sub_div _ _ (mul_ne_zero h1Rz hR) hRz,
      div_sub_div _ _ (mul_ne_zero (mul_ne_zero h1Rz hR) hRz) (mul_ne_zero hR h4R),
      div_eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero h1Rz hR) hRz) (mul_ne_zero hR h4R))
        (mul_ne_zero (mul_ne_zero (mul_ne_zero hR hRz) h1Rz) h4R)]
    ring
  rw [hxlog, div_mul_div_comm, div_eq_div_iff (pow_ne_zero 2 (mul_ne_zero hRz h4R))
    (mul_ne_zero (mul_ne_zero hRz h4R) (mul_ne_zero (mul_ne_zero (mul_ne_zero hR hRz) h1Rz) h4R))]
  ring

private lemma kMid_deriv_le_arith {R m s v : ℝ} (hR : 0 ≤ R) (hm : 0 ≤ m)
    (hs1 : (4898 / 10000 : ℝ) ≤ s) (hsv : s ≤ v) :
    let P := tangentPoly m s v
    let pR :=
      (-4 * R * s ^ 3 + 6 * m * s ^ 2) + (-8 * R * s ^ 2 * v + 8 * m * s * v + 4 * m * s ^ 2) +
        (-12 * R * s * v ^ 2 + 6 * m * v ^ 2 + 12 * m * s * v) + (-6 * R * v ^ 3 + 9 * m * v ^ 2) +
        (6 * s ^ 2 * v ^ 2 + 4 * s ^ 3 * v) + (2 * s * v ^ 3 + 3 * s ^ 2 * v ^ 2)
    (pR * v - 2 * P) / v ^ 3 ≤ 7 * (P / v ^ 2) := by
  intro P pR
  have hs0 : 0 ≤ s := by linarith
  have hv0 : 0 < v := by linarith
  rw [show 7 * (P / v ^ 2) = (7 * P) / v ^ 2 by ring,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have hid : 7 * P * v ^ 3 - (pR * v - 2 * P) * v ^ 2 =
      v ^ 2 * (m * s ^ 2 * v * (14 * s - 6) + 4 * m * s ^ 3 + 4 * R * s ^ 3 * v +
        4 * m * s ^ 2 * v + 4 * m * s * v ^ 2 * (7 * s - 2) + 8 * R * s ^ 2 * v ^ 2 +
        6 * m * v ^ 3 * (7 * s - 1) + 12 * R * s * v ^ 3 +
        3 * m * v ^ 3 * (7 * v - 1) + 6 * R * v ^ 4 +
        2 * s ^ 2 * v ^ 3 * (7 * s - 3) + s * v ^ 3 * (7 * s * v - s - 2 * v)) := by
    dsimp only [P, pR]; rw [tangentPoly_def]; ring
  have hpos_sum : 0 ≤ 7 * P * v ^ 3 - (pR * v - 2 * P) * v ^ 2 := by
    rw [hid]; refine mul_nonneg (sq_nonneg v) ?_
    have h7s : 3 ≤ 7 * s := by linarith
    have h7v : 1 ≤ 7 * v := by linarith
    have h7sv : 0 ≤ 7 * s * v - s - 2 * v := by nlinarith
    have ht1 : 0 ≤ m * s ^ 2 * v * (14 * s - 6) := mul_nonneg (by positivity) (by linarith)
    have ht2 : 0 ≤ 4 * m * s * v ^ 2 * (7 * s - 2) := mul_nonneg (by positivity) (by linarith)
    have ht3 : 0 ≤ 6 * m * v ^ 3 * (7 * s - 1) := mul_nonneg (by positivity) (by linarith)
    have ht4 : 0 ≤ 3 * m * v ^ 3 * (7 * v - 1) := mul_nonneg (by positivity) (by linarith)
    have ht5 : 0 ≤ 2 * s ^ 2 * v ^ 3 * (7 * s - 3) := mul_nonneg (by positivity) (by linarith)
    have ht6 : 0 ≤ s * v ^ 3 * (7 * s * v - s - 2 * v) :=
      mul_nonneg (mul_nonneg hs0 (pow_nonneg hv0.le 3)) h7sv
    linarith [show 0 ≤ 4 * m * s ^ 3 + 4 * R * s ^ 3 * v + 4 * m * s ^ 2 * v +
      8 * R * s ^ 2 * v ^ 2 + 12 * R * s * v ^ 3 + 6 * R * v ^ 4 by positivity]
  nlinarith

private lemma corePhi_deriv_le_arith {k k' X xLog H H' : ℝ}
    (hk0 : 0 ≤ k) (hX0 : 0 ≤ X) (hH0 : 0 < H)
    (hk' : k' ≤ 7 * k) (hlog : xLog ≤ -99 / 10) (hHp : -H' ≤ (169 / 100) * H) :
    ((k' * X + k * (X * xLog)) * H - k * X * H') / H ^ 2 ≤ 0 := by
  refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
  have h1 : k' * X * H ≤ 7 * k * X * H :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk' hX0) hH0.le
  have h2 : k * (X * xLog) * H ≤ k * (X * (-99 / 10)) * H :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hlog hX0) hk0) hH0.le
  have h3 : -(k * X * H') ≤ k * X * ((169 / 100) * H) := by
    have := mul_le_mul_of_nonneg_left hHp (mul_nonneg hk0 hX0)
    linarith
  have hdist : (k' * X + k * (X * xLog)) * H - k * X * H' =
      k' * X * H + k * (X * xLog) * H - k * X * H' := by ring
  have hkXH : 0 ≤ k * X * H := mul_nonneg (mul_nonneg hk0 hX0) hH0.le
  linarith [hdist, h1, h2, h3, show (7 * (k * X * H) + (-99 / 10) * (k * X * H) +
    (169 / 100) * (k * X * H)) ≤ 0 by nlinarith]

private lemma corePhi_antitoneOn {z : ℝ} (hz : z ∈ Ioo 0 cMid) :
    AntitoneOn (fun R ↦ kMid R z * capX R z / HMid R) (Icc ROne RZero) := by
  have hz_c : z ≤ (571 / 5000 : ℝ) := by rw [← cMid_def]; exact hz.2.le
  have hz0 : 0 ≤ z := hz.1.le
  refine antitoneOn_mid (fun R hR ↦ by
    obtain ⟨⟨h1, _⟩, _, _, _, ⟨hH1, _⟩, _, _⟩ := mid_param_bounds hR
    have hden1 : (R - z) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith [hz.1])
    have hden2 : (R - z) * (4 * R ^ 2 - 1) ≠ 0 := by nlinarith [hz.1]
    have hden3 : HMid R ≠ 0 := by linarith
    simp_rw [kMid, capX, tangentPoly_def, HMid_def, qMid_def, sMid_def, mMid_def]
    fun_prop (disch := first | exact hden1 | exact hden2 | exact hden3)) fun R hR ↦ ?_
  have hRcc := Ioo_subset_Icc_self hR
  obtain ⟨⟨h1, h2⟩, ⟨hs1, _⟩, ⟨hm1, _⟩, ⟨hq1, hq2⟩, ⟨hH1, _⟩, _, _⟩ := mid_param_bounds hRcc
  have hk := kMid_hasDerivAt (R := R) (z := z) (by linarith [hz.1])
  have hx := capX_hasDerivAt (R := R) (z := z) (by linarith) (by linarith [hz.1])
    (by nlinarith [hz.1]) (by nlinarith)
  have hH := hasDerivAt_HMid_local R
  refine ⟨_, (hk.fun_mul hx).fun_div hH (by linarith), ?_⟩
  have hsv : sMid R ≤ R - z := by rw [sMid_def]; linarith [hz.2]
  have hk_nn : 0 ≤ kMid R z := by
    rw [kMid]
    exact div_nonneg (tangentPoly_nonneg (by linarith) (by linarith) (by linarith)) (sq_nonneg _)
  have hX_nn : 0 ≤ capX R z := by
    have h1Rz : 0 ≤ 1 - R * z := by nlinarith
    rw [capX]; exact div_nonneg (mul_nonneg (by positivity) h1Rz) (by nlinarith)
  have hk_bound := kMid_deriv_le_arith (R := R) (m := mMid R) (s := sMid R) (v := R - z)
    (by linarith) (by linarith) hs1 hsv
  change _ ≤ 7 * kMid R z at hk_bound
  have hlog := xLogDeriv_le hRcc hz
  have hHp : -(-4 * R - 2 * cMid + 4 * cMid * qMid R) ≤ (169 / 100) * HMid R := by
    rw [cMid_def]; linarith
  exact corePhi_deriv_le_arith hk_nn hX_nn (by linarith) hk_bound hlog hHp

/-- Pointwise monotonicity `lem:Phi-monotone`: for every `z ∈ [0, cMid]`,
`R ↦ phiMid R z` is antitone on `[ROne, RZero]`. -/
theorem phiMid_antitoneOn_R {z : ℝ} (hz : z ∈ Icc 0 cMid) :
    AntitoneOn (fun R ↦ phiMid R z) (Icc ROne RZero) := by
  rcases eq_or_lt_of_le hz.1 with rfl | hz_pos
  · have h0 : ∀ R, phiMid R 0 = 0 := fun R ↦ by rw [phiMid_def, xMid_def]; simp
    intro R1 _ R2 _ _; simp [h0]
  rcases eq_or_lt_of_le hz.2 with rfl | hz_lt
  · have h0 : ∀ R, phiMid R cMid = 0 := fun R ↦ by rw [phiMid_def]; simp
    intro R1 _ R2 _ _; simp [h0]
  have hz_oo : z ∈ Ioo 0 cMid := ⟨hz_pos, hz_lt⟩
  have hz_c : z ≤ (571 / 5000 : ℝ) := by rw [← cMid_def]; exact hz.2
  have halpha_anti : AntitoneOn alphaMid (Icc ROne RZero) := by
    refine antitoneOn_mid (fun R hR ↦ by
      obtain ⟨⟨h1, _⟩, _, _, _, _, _, _⟩ := mid_param_bounds hR
      have : ContinuousWithinAt (fun r : ℝ ↦ (1 - 2 * r ^ 2) / (2 * r)) (Icc ROne RZero) R := by
        fun_prop (disch := positivity)
      exact this.congr (fun r _ ↦ (alphaMid_def r).symm) (alphaMid_def R).symm) fun R hR ↦ ?_
    obtain ⟨⟨h1, _⟩, _, _, _, _, _, _⟩ := mid_param_bounds (Ioo_subset_Icc_self hR)
    have hd : HasDerivAt alphaMid ((-4 * R * (2 * R) - (1 - 2 * R ^ 2) * 2) / (2 * R) ^ 2) R := by
      have h := (((hasDerivAt_pow 2 R).const_mul 2).const_sub 1).fun_div
        ((hasDerivAt_id' R).const_mul 2) (by positivity)
      exact (h.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun r ↦ (alphaMid_def r).symm)).congr_deriv (by ring)
    exact ⟨_, hd, div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)⟩
  have hcapX_anti : AntitoneOn (fun R ↦ capX R z) (Icc ROne RZero) := by
    refine antitoneOn_mid (fun R hR ↦ by
      obtain ⟨⟨h1, _⟩, _, _, _, _, _, _⟩ := mid_param_bounds hR
      have hden : (R - z) * (4 * R ^ 2 - 1) ≠ 0 := by nlinarith
      simp_rw [capX]; fun_prop (disch := exact hden)) fun R hR ↦ ?_
    have hRcc := Ioo_subset_Icc_self hR
    obtain ⟨⟨h1, _⟩, _, _, _, _, _, _⟩ := mid_param_bounds hRcc
    have hX_nn : 0 ≤ capX R z := by
      have h1Rz : 0 ≤ 1 - R * z := by nlinarith
      rw [capX]; exact div_nonneg (mul_nonneg (by positivity) h1Rz) (by nlinarith)
    exact ⟨_, capX_hasDerivAt (R := R) (z := z) (by linarith) (by linarith) (by nlinarith)
      (by nlinarith), mul_nonpos_of_nonneg_of_nonpos hX_nn (by linarith [xLogDeriv_le hRcc hz_oo])⟩
  have hRX_anti : AntitoneOn (fun R ↦ R * capX R z) (Icc ROne RZero) := by
    refine antitoneOn_mid (fun R hR ↦ by
      obtain ⟨⟨h1, _⟩, _, _, _, _, _, _⟩ := mid_param_bounds hR
      have hden : (R - z) * (4 * R ^ 2 - 1) ≠ 0 := by nlinarith
      simp_rw [capX]; fun_prop (disch := exact hden)) fun R hR ↦ ?_
    have hRcc := Ioo_subset_Icc_self hR
    obtain ⟨⟨h1, _⟩, _, _, _, _, _, _⟩ := mid_param_bounds hRcc
    have hc := capX_hasDerivAt (R := R) (z := z) (by linarith) (by linarith) (by nlinarith)
      (by nlinarith)
    have hX_nn : 0 ≤ capX R z := by
      have h1Rz : 0 ≤ 1 - R * z := by nlinarith
      rw [capX]; exact div_nonneg (mul_nonneg (by positivity) h1Rz) (by nlinarith)
    have hlog := xLogDeriv_le hRcc hz_oo
    have hder : HasDerivAt (fun R ↦ R * capX R z) (R * capX R z * (1 / R + xLogDeriv R z)) R :=
      ((hasDerivAt_id' R).fun_mul hc).congr_deriv (by field_simp)
    exact ⟨_, hder, mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith) hX_nn)
      (by nlinarith [show 1 / R ≤ 2 from by rw [div_le_iff₀ (by linarith)]; linarith])⟩
  have hcore_anti := corePhi_antitoneOn hz_oo
  have hphi_eq : ∀ R ∈ Icc ROne RZero, phiMid R z =
      (4 * Real.pi * (cMid - z) ^ 2 / 3) * (kMid R z * capX R z / HMid R) *
        (1 + alphaMid R * capX R z / 2) *
        (1 + (alphaMid R * capX R z + (R * capX R z) ^ 2 / 2) +
          (alphaMid R * capX R z + (R * capX R z) ^ 2 / 2) ^ 2) := fun R hR ↦ by
    obtain ⟨⟨h1, _⟩, _, _, _, ⟨hH1, _⟩, _, ⟨hg1, _⟩⟩ := mid_param_bounds hR
    have hg_eq : gammaSqMid R = (4 * R ^ 2 - 1) / (4 * R ^ 2) := by
      rw [gammaSqMid_def, alphaMid_def]; field_simp; ring
    have hX_eq : xMid R z / gammaSqMid R = capX R z := by
      rw [xMid_def, capX, hg_eq]; have h4R : 4 * R ^ 2 - 1 ≠ 0 := by nlinarith
      field_simp; ring
    rw [phiMid_def, yMid_def, kMid]
    have hH_ne : HMid R ≠ 0 := by linarith
    have hRz_ne : R - z ≠ 0 := by linarith
    have hg_ne : gammaSqMid R ≠ 0 := by linarith
    rw [show alphaMid R * xMid R z / gammaSqMid R + R ^ 2 * xMid R z ^ 2 / (2 * gammaSqMid R ^ 2) =
        alphaMid R * capX R z + (R * capX R z) ^ 2 / 2 from by rw [← hX_eq]; ring]
    rw [show alphaMid R * xMid R z / (2 * gammaSqMid R) = alphaMid R * capX R z / 2 from by
      rw [← hX_eq]; ring, ← hX_eq]
    field_simp
  have hX_nn : ∀ R ∈ Icc ROne RZero, 0 ≤ capX R z := fun R hR ↦ by
    obtain ⟨⟨h1, _⟩, _, _, _, _, _, _⟩ := mid_param_bounds hR
    have h1Rz : 0 ≤ 1 - R * z := by nlinarith
    rw [capX]; exact div_nonneg (mul_nonneg (by positivity) h1Rz) (by nlinarith)
  have ha_nn : ∀ R ∈ Icc ROne RZero, 0 ≤ alphaMid R := fun R hR ↦ by
    linarith [(mid_param_bounds hR).2.2.2.2.2.1.1]
  have haX_anti := antitoneOn_mul_nonneg halpha_anti hcapX_anti ha_nn hX_nn
  have hRX_nn : ∀ R ∈ Icc ROne RZero, 0 ≤ R * capX R z := fun R hR ↦
    mul_nonneg (by linarith [(mid_param_bounds hR).1.1]) (hX_nn R hR)
  have hy_anti : AntitoneOn (fun R ↦ alphaMid R * capX R z + (R * capX R z) ^ 2 / 2)
      (Icc ROne RZero) := fun R1 h1 R2 h2 h12 ↦ by
    have h := hRX_anti h1 h2 h12; have := hRX_nn R2 h2
    linarith [haX_anti h1 h2 h12, show (R2 * capX R2 z) ^ 2 / 2 ≤ (R1 * capX R1 z) ^ 2 / 2 by
      nlinarith]
  have hy_nn : ∀ R ∈ Icc ROne RZero,
      0 ≤ alphaMid R * capX R z + (R * capX R z) ^ 2 / 2 := fun R hR ↦
    add_nonneg (mul_nonneg (ha_nn R hR) (hX_nn R hR)) (by positivity)
  have hcorr1_anti : AntitoneOn (fun R ↦ 1 + alphaMid R * capX R z / 2) (Icc ROne RZero) :=
    fun R1 h1 R2 h2 h12 ↦ by linarith [haX_anti h1 h2 h12]
  have hcorr2_anti : AntitoneOn
      (fun R ↦ 1 + (alphaMid R * capX R z + (R * capX R z) ^ 2 / 2) +
        (alphaMid R * capX R z + (R * capX R z) ^ 2 / 2) ^ 2) (Icc ROne RZero) :=
    fun R1 h1 R2 h2 h12 ↦ by
      have h := hy_anti h1 h2 h12; have := hy_nn R2 h2; nlinarith
  have hcore_nn : ∀ R ∈ Icc ROne RZero, 0 ≤ kMid R z * capX R z / HMid R := fun R hR ↦ by
    obtain ⟨⟨h1, _⟩, ⟨hs1, _⟩, ⟨hm1, _⟩, _, ⟨hH1, _⟩, _, _⟩ := mid_param_bounds hR
    exact div_nonneg (mul_nonneg (div_nonneg (tangentPoly_nonneg (by linarith) (by linarith)
      (by linarith)) (sq_nonneg _)) (hX_nn R hR)) (by linarith)
  have hprod12 := antitoneOn_mul_nonneg hcore_anti hcorr1_anti hcore_nn
    (fun R hR ↦ by linarith [mul_nonneg (ha_nn R hR) (hX_nn R hR)])
  have hprod123 := antitoneOn_mul_nonneg hprod12 hcorr2_anti
    (fun R hR ↦ mul_nonneg (hcore_nn R hR) (by linarith [mul_nonneg (ha_nn R hR) (hX_nn R hR)]))
    (fun R hR ↦ by nlinarith [hy_nn R hR])
  intro R1 h1 R2 h2 h12
  dsimp only
  rw [hphi_eq R1 h1, hphi_eq R2 h2]
  have hC : 0 ≤ 4 * Real.pi * (cMid - z) ^ 2 / 3 := by positivity
  have hstep := mul_le_mul_of_nonneg_left (hprod123 h1 h2 h12) hC
  linarith [show ∀ a b c d : ℝ, a * b * c * d = a * (b * c * d) from fun _ _ _ _ ↦ by ring]

/-- Monotonicity of `pPlus`: `pPlus` is antitone on `[ROne, RZero]`. -/
theorem pPlus_antitoneOn : AntitoneOn pPlus (Icc ROne RZero) := by
  intro R1 h1 R2 h2 h12
  have hc0 : (0 : ℝ) ≤ cMid := by rw [cMid_def]; norm_num
  have hint : ∀ R ∈ Icc ROne RZero, IntervalIntegrable (phiMid R) volume 0 cMid :=
    fun _ hR ↦ phiMid_intervalIntegrable hR
  rw [pPlus_def, pPlus_def]
  exact intervalIntegral.integral_mono_on hc0 (hint R2 h2) (hint R1 h1)
    fun z hz ↦ phiMid_antitoneOn_R hz h1 h2 h12

private noncomputable def evalCubic (a0 a1 a2 a3 z : ℝ) : ℝ :=
  a0 + a1 * z + a2 * z ^ 2 + a3 * z ^ 3

private lemma evalCubic_mono {a0 a1 a2 a3 b0 b1 b2 b3 z : ℝ} (hz : 0 ≤ z)
    (h0 : a0 ≤ b0) (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) (h3 : a3 ≤ b3) :
    evalCubic a0 a1 a2 a3 z ≤ evalCubic b0 b1 b2 b3 z := by
  rw [evalCubic, evalCubic]
  have hz2 : 0 ≤ z ^ 2 := sq_nonneg z
  have hz3 : 0 ≤ z ^ 3 := pow_nonneg hz 3
  nlinarith

private lemma evalCubic_mul_ge {a0 a1 a2 a3 b0 b1 b2 b3 z : ℝ}
    (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (ha3 : 0 ≤ a3)
    (hb1 : 0 ≤ b1) (hb2 : 0 ≤ b2) (hb3 : 0 ≤ b3) (hz : 0 ≤ z) :
    evalCubic (a0 * b0) (a0 * b1 + a1 * b0) (a0 * b2 + a1 * b1 + a2 * b0)
        (a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0) z ≤
      evalCubic a0 a1 a2 a3 z * evalCubic b0 b1 b2 b3 z := by
  have hdiff : evalCubic a0 a1 a2 a3 z * evalCubic b0 b1 b2 b3 z -
      evalCubic (a0 * b0) (a0 * b1 + a1 * b0) (a0 * b2 + a1 * b1 + a2 * b0)
        (a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0) z =
      (a1 * b3 + a2 * b2 + a3 * b1) * z ^ 4 + (a2 * b3 + a3 * b2) * z ^ 5 + a3 * b3 * z ^ 6 := by
    rw [evalCubic, evalCubic, evalCubic]; ring
  have hnn : 0 ≤ (a1 * b3 + a2 * b2 + a3 * b1) * z ^ 4 +
      (a2 * b3 + a3 * b2) * z ^ 5 + a3 * b3 * z ^ 6 := by positivity
  linarith

private lemma evalCubic_prod_lower {c0 c1 c2 c3 a0 a1 a2 a3 b0 b1 b2 b3 z X Y : ℝ}
    (hX : evalCubic a0 a1 a2 a3 z ≤ X) (hY : evalCubic b0 b1 b2 b3 z ≤ Y)
    (hXa : 0 ≤ evalCubic a0 a1 a2 a3 z) (hYb : 0 ≤ evalCubic b0 b1 b2 b3 z)
    (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (ha3 : 0 ≤ a3)
    (hb1 : 0 ≤ b1) (hb2 : 0 ≤ b2) (hb3 : 0 ≤ b3) (hz : 0 ≤ z)
    (h0 : c0 ≤ a0 * b0) (h1 : c1 ≤ a0 * b1 + a1 * b0)
    (h2 : c2 ≤ a0 * b2 + a1 * b1 + a2 * b0)
    (h3 : c3 ≤ a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0) :
    evalCubic c0 c1 c2 c3 z ≤ X * Y :=
  (evalCubic_mono hz h0 h1 h2 h3).trans
    ((evalCubic_mul_ge ha1 ha2 ha3 hb1 hb2 hb3 hz).trans (mul_le_mul hX hY hYb (hXa.trans hX)))

private lemma inv_RZero_sub_ge {z : ℝ} (hzR : z < RZero) :
    evalCubic (1 / RZero) (1 / RZero ^ 2) (1 / RZero ^ 3) (1 / RZero ^ 4) z ≤
      1 / (RZero - z) := by
  have hR0 : 0 < RZero := by rw [RZero_def]; norm_num
  have hdiff : 1 / (RZero - z) -
      evalCubic (1 / RZero) (1 / RZero ^ 2) (1 / RZero ^ 3) (1 / RZero ^ 4) z =
      z ^ 4 / (RZero ^ 4 * (RZero - z)) := by rw [evalCubic]; field_simp; ring
  have hnn : 0 ≤ z ^ 4 / (RZero ^ 4 * (RZero - z)) := by positivity
  linarith

private lemma inv_sq_RZero_sub_ge {z : ℝ} (hz0 : 0 ≤ z) (hzR : z < RZero) :
    evalCubic (1 / RZero ^ 2) (2 / RZero ^ 3) (3 / RZero ^ 4) (4 / RZero ^ 5) z ≤
      1 / (RZero - z) ^ 2 := by
  have hR0 : 0 < RZero := by rw [RZero_def]; norm_num
  have hdiff : 1 / (RZero - z) ^ 2 -
      evalCubic (1 / RZero ^ 2) (2 / RZero ^ 3) (3 / RZero ^ 4) (4 / RZero ^ 5) z =
      z ^ 4 * (5 * RZero - 4 * z) / (RZero ^ 5 * (RZero - z) ^ 2) := by
    rw [evalCubic]; field_simp; ring
  have h54 : 0 ≤ 5 * RZero - 4 * z := by linarith
  have hnn : 0 ≤ z ^ 4 * (5 * RZero - 4 * z) / (RZero ^ 5 * (RZero - z) ^ 2) := by positivity
  linarith

private lemma q_taylor_pointwise {z : ℝ} (hz : z ∈ Icc 0 cMid) :
    evalCubic (121 / 2) (752 / 5) 614 2120 z * z * (cMid - z) ^ 2 ≤
      piMinus * ((4 * (cMid - z) ^ 2 * tangentPoly (mMid RZero) (sMid RZero) (RZero - z) *
          xMid RZero z / (3 * HMid RZero * (RZero - z) ^ 2 * gammaSqMid RZero)) *
        (1 + alphaMid RZero * xMid RZero z / (2 * gammaSqMid RZero)) *
        (1 + yMid RZero z + yMid RZero z ^ 2)) := by
  have hz0 : 0 ≤ z := hz.1
  have hR0_mem : RZero ∈ Icc ROne RZero := ⟨ROne_lt_RZero.le, le_rfl⟩
  have hR0_pos : 0 < RZero := by rw [RZero_def]; norm_num
  have hc_lt : cMid < RZero := by rw [cMid_def, RZero_def]; norm_num
  have hzR : z < RZero := lt_of_le_of_lt hz.2 hc_lt
  have hRz_pos : 0 < RZero - z := sub_pos.mpr hzR
  have hm0_pos : 0 < mMid RZero := by rw [mMid_def, RZero_def]; norm_num
  have hs0_pos : 0 < sMid RZero := by rw [sMid_def, RZero_def, cMid_def]; norm_num
  have hH0_pos : 0 < HMid RZero := by
    rw [HMid_def, qMid_def, sMid_def, mMid_def, RZero_def, cMid_def]; norm_num
  have hg0_pos : 0 < gammaSqMid RZero := by rw [gammaSqMid_def, alphaMid_def, RZero_def]; norm_num
  have hinv1 := inv_RZero_sub_ge hzR
  have hinv2 := inv_sq_RZero_sub_ge hz0 hzR
  have hinv1_deg2 : 1 / RZero + z / RZero ^ 2 + z ^ 2 / RZero ^ 3 ≤ 1 / (RZero - z) := by
    have hdiff : 1 / (RZero - z) - (1 / RZero + z / RZero ^ 2 + z ^ 2 / RZero ^ 3) =
        z ^ 3 / (RZero ^ 3 * (RZero - z)) := by field_simp; ring
    linarith [show 0 ≤ z ^ 3 / (RZero ^ 3 * (RZero - z)) by positivity]
  have hxz_cub : evalCubic (134201 / 100000) (137947 / 100000) (113 / 50) (23141 / 6250) z ≤
      (1 - RZero * z) / (2 * RZero * (RZero - z)) := by
    have hxz_id : (1 - RZero * z) / (2 * RZero * (RZero - z)) =
        1 / (2 * RZero ^ 2) + (mMid RZero / (2 * RZero ^ 2)) * (z / (RZero - z)) := by
      rw [mMid_def]; field_simp; ring
    have h1 : evalCubic (1 / (2 * RZero ^ 2)) (mMid RZero / (2 * RZero ^ 3))
        (mMid RZero / (2 * RZero ^ 4)) (mMid RZero / (2 * RZero ^ 5)) z ≤
        (1 - RZero * z) / (2 * RZero * (RZero - z)) := by
      rw [hxz_id, evalCubic]
      have hmz : 0 ≤ mMid RZero * z / (2 * RZero ^ 2) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hinv1_deg2 hmz
      have hL : (mMid RZero * z / (2 * RZero ^ 2)) *
          (1 / RZero + z / RZero ^ 2 + z ^ 2 / RZero ^ 3) =
          mMid RZero / (2 * RZero ^ 3) * z + mMid RZero / (2 * RZero ^ 4) * z ^ 2 +
            mMid RZero / (2 * RZero ^ 5) * z ^ 3 := by ring
      have hR' : (mMid RZero * z / (2 * RZero ^ 2)) * (1 / (RZero - z)) =
          mMid RZero / (2 * RZero ^ 2) * (z / (RZero - z)) := by ring
      linarith
    refine le_trans (evalCubic_mono hz0 ?_ ?_ ?_ ?_) h1 <;>
      · try rw [mMid_def]
        rw [RZero_def]; norm_num
  have hx_cub : evalCubic 0 (134201 / 100000) (137947 / 100000) (113 / 50) z ≤ xMid RZero z := by
    have hdrop : evalCubic 0 (134201 / 100000) (137947 / 100000) (113 / 50) z ≤
        z * evalCubic (134201 / 100000) (137947 / 100000) (113 / 50) (23141 / 6250) z := by
      rw [evalCubic, evalCubic]; linarith [show 0 ≤ (23141 / 6250 : ℝ) * z ^ 4 by positivity]
    have hmul := mul_le_mul_of_nonneg_left hxz_cub hz0
    rw [show z * ((1 - RZero * z) / (2 * RZero * (RZero - z))) = xMid RZero z from by
      rw [xMid_def]; ring] at hmul
    exact hdrop.trans hmul
  set A0 := 2 * mMid RZero * sMid RZero ^ 3
  set B0 := 4 * mMid RZero * sMid RZero ^ 2
  set C0 := 6 * mMid RZero * sMid RZero + 2 * sMid RZero ^ 3
  set D0 := 3 * mMid RZero + sMid RZero ^ 2
  have hK_cub : evalCubic (3022 / 625) (87813 / 100000) (60301 / 10000) (1168839 / 100000) z ≤
      tangentPoly (mMid RZero) (sMid RZero) (RZero - z) / (RZero - z) ^ 2 := by
    have hK_id : tangentPoly (mMid RZero) (sMid RZero) (RZero - z) / (RZero - z) ^ 2 =
        A0 * (1 / (RZero - z) ^ 2) + B0 * (1 / (RZero - z)) + C0 + D0 * (RZero - z) := by
      rw [tangentPoly_def]; dsimp only [A0, B0, C0, D0]; field_simp; ring
    have h1 : A0 * evalCubic (1 / RZero ^ 2) (2 / RZero ^ 3) (3 / RZero ^ 4) (4 / RZero ^ 5) z +
        B0 * evalCubic (1 / RZero) (1 / RZero ^ 2) (1 / RZero ^ 3) (1 / RZero ^ 4) z +
        C0 + D0 * (RZero - z) ≤
        tangentPoly (mMid RZero) (sMid RZero) (RZero - z) / (RZero - z) ^ 2 := by
      rw [hK_id]
      linarith [mul_le_mul_of_nonneg_left hinv2 (by positivity : 0 ≤ A0),
        mul_le_mul_of_nonneg_left hinv1 (by positivity : 0 ≤ B0)]
    have h2 : evalCubic (3022 / 625) (87813 / 100000) (60301 / 10000) (1168839 / 100000) z ≤
        A0 * evalCubic (1 / RZero ^ 2) (2 / RZero ^ 3) (3 / RZero ^ 4) (4 / RZero ^ 5) z +
          B0 * evalCubic (1 / RZero) (1 / RZero ^ 2) (1 / RZero ^ 3) (1 / RZero ^ 4) z +
          C0 + D0 * (RZero - z) := by
      have hid_eq : A0 * evalCubic (1 / RZero ^ 2) (2 / RZero ^ 3) (3 / RZero ^ 4)
            (4 / RZero ^ 5) z +
          B0 * evalCubic (1 / RZero) (1 / RZero ^ 2) (1 / RZero ^ 3) (1 / RZero ^ 4) z +
          C0 + D0 * (RZero - z) =
          evalCubic (A0 * (1 / RZero ^ 2) + B0 * (1 / RZero) + C0 + D0 * RZero)
            (A0 * (2 / RZero ^ 3) + B0 * (1 / RZero ^ 2) - D0)
            (A0 * (3 / RZero ^ 4) + B0 * (1 / RZero ^ 3))
            (A0 * (4 / RZero ^ 5) + B0 * (1 / RZero ^ 4)) z := by
        rw [evalCubic, evalCubic, evalCubic]; ring
      rw [hid_eq]
      refine evalCubic_mono hz0 ?_ ?_ ?_ ?_ <;>
        · dsimp only [A0, B0, C0, D0]; rw [sMid_def, mMid_def, RZero_def, cMid_def]; norm_num
    exact h2.trans h1
  have ha_fac : (31727 / 100000 : ℝ) ≤ alphaMid RZero / (2 * gammaSqMid RZero) := by
    rw [alphaMid_def, gammaSqMid_def, alphaMid_def, RZero_def]; norm_num
  have hy1_fac : (12691 / 20000 : ℝ) ≤ alphaMid RZero / gammaSqMid RZero := by
    rw [alphaMid_def, gammaSqMid_def, alphaMid_def, RZero_def]; norm_num
  have hy2_fac : (10757 / 6250 : ℝ) ≤ RZero ^ 2 / (2 * gammaSqMid RZero ^ 2) := by
    rw [gammaSqMid_def, alphaMid_def, RZero_def]; norm_num
  have hx_nn : 0 ≤ evalCubic 0 (134201 / 100000) (137947 / 100000) (113 / 50) z := by
    rw [evalCubic]; positivity
  have hf3_cub : evalCubic 1 ((31727 / 100000) * (134201 / 100000))
      ((31727 / 100000) * (137947 / 100000)) ((31727 / 100000) * (113 / 50)) z ≤
      1 + alphaMid RZero * xMid RZero z / (2 * gammaSqMid RZero) := by
    have h1 := mul_le_mul ha_fac hx_cub hx_nn (by positivity)
    have h1' : evalCubic 1 ((31727 / 100000) * (134201 / 100000))
        ((31727 / 100000) * (137947 / 100000)) ((31727 / 100000) * (113 / 50)) z =
        1 + (31727 / 100000) * evalCubic 0 (134201 / 100000) (137947 / 100000) (113 / 50) z := by
      rw [evalCubic, evalCubic]; ring
    linarith [h1, h1', show alphaMid RZero / (2 * gammaSqMid RZero) * xMid RZero z =
      alphaMid RZero * xMid RZero z / (2 * gammaSqMid RZero) by ring]
  have hx2_cub : evalCubic 0 0 ((134201 / 100000) ^ 2)
      (2 * (134201 / 100000) * (137947 / 100000)) z ≤ xMid RZero z ^ 2 := by
    rw [pow_two (xMid RZero z)]
    exact evalCubic_prod_lower hx_cub hx_cub hx_nn hx_nn (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hz0 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have hy_cub : evalCubic 0 (85157 / 100000) (397506 / 100000) (780657 / 100000) z ≤
      yMid RZero z := by
    have hx2_nn : 0 ≤ evalCubic 0 0 ((134201 / 100000) ^ 2)
        (2 * (134201 / 100000) * (137947 / 100000)) z := by rw [evalCubic]; positivity
    have h1 := mul_le_mul hy1_fac hx_cub hx_nn (by positivity)
    have h2 := mul_le_mul hy2_fac hx2_cub hx2_nn (by positivity)
    have hcmp : evalCubic 0 (85157 / 100000) (397506 / 100000) (780657 / 100000) z ≤
        evalCubic 0 ((12691 / 20000) * (134201 / 100000))
          ((12691 / 20000) * (137947 / 100000) + (10757 / 6250) * (134201 / 100000) ^ 2)
          ((12691 / 20000) * (113 / 50) +
            (10757 / 6250) * (2 * (134201 / 100000) * (137947 / 100000))) z :=
      evalCubic_mono hz0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hid : evalCubic 0 ((12691 / 20000) * (134201 / 100000))
          ((12691 / 20000) * (137947 / 100000) + (10757 / 6250) * (134201 / 100000) ^ 2)
          ((12691 / 20000) * (113 / 50) +
            (10757 / 6250) * (2 * (134201 / 100000) * (137947 / 100000))) z =
        (12691 / 20000) * evalCubic 0 (134201 / 100000) (137947 / 100000) (113 / 50) z +
          (10757 / 6250) * evalCubic 0 0 ((134201 / 100000) ^ 2)
            (2 * (134201 / 100000) * (137947 / 100000)) z := by
      rw [evalCubic, evalCubic, evalCubic]; ring
    rw [yMid_def]; linarith [h1, h2, hcmp, hid,
      show (alphaMid RZero / gammaSqMid RZero) * xMid RZero z +
        (RZero ^ 2 / (2 * gammaSqMid RZero ^ 2)) * xMid RZero z ^ 2 =
        alphaMid RZero * xMid RZero z / gammaSqMid RZero +
          RZero ^ 2 * xMid RZero z ^ 2 / (2 * gammaSqMid RZero ^ 2) by ring]
  have hf4_cub : evalCubic 1 (85157 / 100000) (470023 / 100000) (145766 / 10000) z ≤
      1 + yMid RZero z + yMid RZero z ^ 2 := by
    have hy_nn : 0 ≤ evalCubic 0 (85157 / 100000) (397506 / 100000) (780657 / 100000) z := by
      rw [evalCubic]; positivity
    have hy2_cub : evalCubic 0 0 ((85157 / 100000) ^ 2)
        (2 * (85157 / 100000) * (397506 / 100000)) z ≤ yMid RZero z ^ 2 := by
      rw [pow_two (yMid RZero z)]
      exact evalCubic_prod_lower hy_cub hy_cub hy_nn hy_nn (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) hz0 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)
    have hcmp : evalCubic 1 (85157 / 100000) (470023 / 100000) (145766 / 10000) z ≤
        evalCubic 1 (85157 / 100000) (397506 / 100000 + (85157 / 100000) ^ 2)
          (780657 / 100000 + 2 * (85157 / 100000) * (397506 / 100000)) z :=
      evalCubic_mono hz0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hid : evalCubic 1 (85157 / 100000) (397506 / 100000 + (85157 / 100000) ^ 2)
        (780657 / 100000 + 2 * (85157 / 100000) * (397506 / 100000)) z =
        1 + evalCubic 0 (85157 / 100000) (397506 / 100000) (780657 / 100000) z +
          evalCubic 0 0 ((85157 / 100000) ^ 2)
            (2 * (85157 / 100000) * (397506 / 100000)) z := by
      rw [evalCubic, evalCubic, evalCubic]; ring
    linarith [hy_cub, hy2_cub, hcmp, hid]
  have hK_nn : 0 ≤ evalCubic (3022 / 625) (87813 / 100000) (60301 / 10000)
      (1168839 / 100000) z := by rw [evalCubic]; positivity
  have hxz_nn : 0 ≤ evalCubic (134201 / 100000) (137947 / 100000) (113 / 50)
      (23141 / 6250) z := by rw [evalCubic]; positivity
  have hp12 : evalCubic (81111 / 12500) (784847 / 100000) (63223 / 3125) (4389147 / 100000) z ≤
      (tangentPoly (mMid RZero) (sMid RZero) (RZero - z) / (RZero - z) ^ 2) *
        ((1 - RZero * z) / (2 * RZero * (RZero - z))) :=
    evalCubic_prod_lower hK_cub hxz_cub hK_nn hxz_nn (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hz0 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have hf3_nn : 0 ≤ evalCubic 1 ((31727 / 100000) * (134201 / 100000))
      ((31727 / 100000) * (137947 / 100000)) ((31727 / 100000) * (113 / 50)) z := by
    rw [evalCubic]; positivity
  have hf4_nn : 0 ≤ evalCubic 1 (85157 / 100000) (470023 / 100000) (145766 / 10000) z := by
    rw [evalCubic]; positivity
  have hp34 : evalCubic 1 (63867 / 50000) (550047 / 100000) (176675 / 10000) z ≤
      (1 + alphaMid RZero * xMid RZero z / (2 * gammaSqMid RZero)) *
        (1 + yMid RZero z + yMid RZero z ^ 2) :=
    evalCubic_prod_lower hf3_cub hf4_cub hf3_nn hf4_nn (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hz0 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have hscale : (932589 / 100000 : ℝ) ≤ 4 * piMinus / (3 * HMid RZero * gammaSqMid RZero) := by
    rw [piMinus_def, HMid_def, qMid_def, sMid_def, mMid_def, gammaSqMid_def, alphaMid_def,
      RZero_def, cMid_def]; norm_num
  have hp12_nn : 0 ≤ evalCubic (81111 / 12500) (784847 / 100000) (63223 / 3125)
      (4389147 / 100000) z := by rw [evalCubic]; positivity
  have hp34_nn : 0 ≤ evalCubic 1 (63867 / 50000) (550047 / 100000) (176675 / 10000) z := by
    rw [evalCubic]; positivity
  have hp1234 : evalCubic (81111 / 12500) (10085609987 / 625000000) (329742072217 / 5000000000)
      (2275463565633 / 10000000000) z ≤
      ((tangentPoly (mMid RZero) (sMid RZero) (RZero - z) / (RZero - z) ^ 2) *
          ((1 - RZero * z) / (2 * RZero * (RZero - z)))) *
        ((1 + alphaMid RZero * xMid RZero z / (2 * gammaSqMid RZero)) *
          (1 + yMid RZero z + yMid RZero z ^ 2)) :=
    evalCubic_prod_lower hp12 hp34 hp12_nn hp34_nn (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hz0 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have hpall : evalCubic (121 / 2) (752 / 5) 614 2120 z ≤
      (4 * piMinus / (3 * HMid RZero * gammaSqMid RZero)) *
        ((tangentPoly (mMid RZero) (sMid RZero) (RZero - z) / (RZero - z) ^ 2) *
          ((1 - RZero * z) / (2 * RZero * (RZero - z)))) *
        ((1 + alphaMid RZero * xMid RZero z / (2 * gammaSqMid RZero)) *
          (1 + yMid RZero z + yMid RZero z ^ 2)) := by
    have hnn1234 : 0 ≤ evalCubic (81111 / 12500) (10085609987 / 625000000)
        (329742072217 / 5000000000) (2275463565633 / 10000000000) z := by
      rw [evalCubic]; positivity
    have hfull := mul_le_mul hscale hp1234 hnn1234 (by rw [piMinus_def]; positivity)
    have hcmp : evalCubic (121 / 2) (752 / 5) 614 2120 z ≤
        evalCubic ((932589 / 100000) * (81111 / 12500))
          ((932589 / 100000) * (10085609987 / 625000000))
          ((932589 / 100000) * (329742072217 / 5000000000))
          ((932589 / 100000) * (2275463565633 / 10000000000)) z :=
      evalCubic_mono hz0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hid : evalCubic ((932589 / 100000) * (81111 / 12500))
        ((932589 / 100000) * (10085609987 / 625000000))
        ((932589 / 100000) * (329742072217 / 5000000000))
        ((932589 / 100000) * (2275463565633 / 10000000000)) z =
        (932589 / 100000 : ℝ) * evalCubic (81111 / 12500) (10085609987 / 625000000)
          (329742072217 / 5000000000) (2275463565633 / 10000000000) z := by
      rw [evalCubic, evalCubic]; ring
    linarith [hcmp, hid, hfull, show ∀ a b c : ℝ, a * (b * c) = a * b * c from fun _ _ _ ↦ by ring]
  have hz_nn : 0 ≤ z * (cMid - z) ^ 2 := mul_nonneg hz0 (sq_nonneg _)
  have hmul := mul_le_mul_of_nonneg_right hpall hz_nn
  have hid_r : (4 * piMinus / (3 * HMid RZero * gammaSqMid RZero)) *
      ((tangentPoly (mMid RZero) (sMid RZero) (RZero - z) / (RZero - z) ^ 2) *
        ((1 - RZero * z) / (2 * RZero * (RZero - z)))) *
      ((1 + alphaMid RZero * xMid RZero z / (2 * gammaSqMid RZero)) *
        (1 + yMid RZero z + yMid RZero z ^ 2)) * (z * (cMid - z) ^ 2) =
      piMinus * ((4 * (cMid - z) ^ 2 * tangentPoly (mMid RZero) (sMid RZero) (RZero - z) *
        xMid RZero z / (3 * HMid RZero * (RZero - z) ^ 2 * gammaSqMid RZero)) *
        (1 + alphaMid RZero * xMid RZero z / (2 * gammaSqMid RZero)) *
        (1 + yMid RZero z + yMid RZero z ^ 2)) := by
    rw [xMid_def]; field_simp
  linarith [hmul, hid_r, show ∀ a b c : ℝ, a * b * c = a * (b * c) from fun _ _ _ ↦ by ring]

private lemma hasDerivAt_cMid_sub_sq_mul_pow (k : ℕ) (z : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ cMid ^ 2 * t ^ (k + 1) / ((k : ℝ) + 1) -
        2 * cMid * t ^ (k + 2) / ((k : ℝ) + 2) + t ^ (k + 3) / ((k : ℝ) + 3))
      (z ^ k * (cMid - z) ^ 2) z := by
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hk2 : ((k : ℝ) + 2) ≠ 0 := by positivity
  have hk3 : ((k : ℝ) + 3) ≠ 0 := by positivity
  have h1 := ((hasDerivAt_pow (k + 1) z).const_mul (cMid ^ 2)).div_const ((k : ℝ) + 1)
  have h2 := ((hasDerivAt_pow (k + 2) z).const_mul (2 * cMid)).div_const ((k : ℝ) + 2)
  have h3 := (hasDerivAt_pow (k + 3) z).div_const ((k : ℝ) + 3)
  refine ((h1.fun_sub h2).fun_add h3).congr_deriv ?_
  push_cast; field_simp; ring

/-- Endpoint lower bound `\eqref{eq:Pplus-endpoint}`: `pPlusRZeroRat < pPlus RZero`. -/
theorem pPlus_RZero_gt : pPlusRZeroRat < pPlus RZero := by
  have hc0 : (0 : ℝ) ≤ cMid := by rw [cMid_def]; norm_num
  have hR0_mem : RZero ∈ Icc ROne RZero := ⟨ROne_lt_RZero.le, le_rfl⟩
  let phiOverPi : ℝ → ℝ := fun z ↦
    (4 * (cMid - z) ^ 2 * tangentPoly (mMid RZero) (sMid RZero) (RZero - z) * xMid RZero z /
        (3 * HMid RZero * (RZero - z) ^ 2 * gammaSqMid RZero)) *
      (1 + alphaMid RZero * xMid RZero z / (2 * gammaSqMid RZero)) *
      (1 + yMid RZero z + yMid RZero z ^ 2)
  have hint_q : IntervalIntegrable
      (fun z ↦ evalCubic (121 / 2) (752 / 5) 614 2120 z * z * (cMid - z) ^ 2) volume 0 cMid := by
    change IntervalIntegrable
      (fun z ↦ (121 / 2 + 752 / 5 * z + 614 * z ^ 2 + 2120 * z ^ 3) * z * (cMid - z) ^ 2)
      volume 0 cMid
    exact (by fun_prop : Continuous fun z ↦
      (121 / 2 + 752 / 5 * z + 614 * z ^ 2 + 2120 * z ^ 3) * z * (cMid - z) ^ 2).intervalIntegrable
      _ _
  have hint_phi : IntervalIntegrable (fun z ↦ piMinus * phiOverPi z) volume 0 cMid := by
    have hphi_eq : ∀ z, piMinus * phiOverPi z = (piMinus / Real.pi) * phiMid RZero z := fun z ↦ by
      rw [phiMid_def]; dsimp only [phiOverPi]
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp
    simpa [hphi_eq] using (phiMid_intervalIntegrable hR0_mem).const_mul (piMinus / Real.pi)
  have heval_q : ∫ z in (0 : ℝ)..cMid,
      evalCubic (121 / 2) (752 / 5) 614 2120 z * z * (cMid - z) ^ 2 = pPlusRZeroRat := by
    let antQ : ℝ → ℝ := fun z ↦
      (121 / 2) * (cMid ^ 2 * z ^ 2 / 2 - 2 * cMid * z ^ 3 / 3 + z ^ 4 / 4) +
        (752 / 5) * (cMid ^ 2 * z ^ 3 / 3 - 2 * cMid * z ^ 4 / 4 + z ^ 5 / 5) +
        614 * (cMid ^ 2 * z ^ 4 / 4 - 2 * cMid * z ^ 5 / 5 + z ^ 6 / 6) +
        2120 * (cMid ^ 2 * z ^ 5 / 5 - 2 * cMid * z ^ 6 / 6 + z ^ 7 / 7)
    have hd : ∀ z ∈ uIcc (0 : ℝ) cMid,
        HasDerivAt antQ (evalCubic (121 / 2) (752 / 5) 614 2120 z * z * (cMid - z) ^ 2) z := by
      intro z _
      have h1 := hasDerivAt_cMid_sub_sq_mul_pow 1 z
      have h2 := hasDerivAt_cMid_sub_sq_mul_pow 2 z
      have h3 := hasDerivAt_cMid_sub_sq_mul_pow 3 z
      have h4 := hasDerivAt_cMid_sub_sq_mul_pow 4 z
      norm_num at h1 h2 h3 h4
      refine (((((h1.const_mul (121 / 2)).fun_add (h2.const_mul (752 / 5))).fun_add
        (h3.const_mul 614)).fun_add (h4.const_mul 2120))).congr_deriv ?_
      rw [evalCubic]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_q]
    dsimp only [antQ]; rw [cMid_def, pPlusRZeroRat_def]; norm_num
  have hmono := intervalIntegral.integral_mono_on hc0 hint_q hint_phi
    (fun z hz ↦ q_taylor_pointwise hz)
  rw [heval_q, intervalIntegral.integral_const_mul] at hmono
  have hp_pos : 0 < pPlusRZeroRat := by rw [pPlusRZeroRat_def]; norm_num
  have hpi_pos : 0 < piMinus := by rw [piMinus_def]; norm_num
  have hint_pos : 0 < ∫ z in (0 : ℝ)..cMid, phiOverPi z :=
    pos_of_mul_pos_right (lt_of_lt_of_le hp_pos hmono) hpi_pos.le
  have hpPlus_eq : pPlus RZero = Real.pi * ∫ z in (0 : ℝ)..cMid, phiOverPi z := by
    rw [pPlus_def, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun z _ ↦ by rw [phiMid_def]; dsimp only [phiOverPi]; ring
  rw [hpPlus_eq]
  exact lt_of_le_of_lt hmono (mul_lt_mul_of_pos_right piMinus_lt_pi hint_pos)

/-- Intermediate-regime endpoint lower bound `\eqref{eq:intermediate-final}`:
`Real.pi * cBaseline R + pPlus R > 1651 / 4000` for every `R ∈ [ROne, RZero]`. -/
theorem intermediate_lower_endpoint {R : ℝ} (hR : R ∈ Icc ROne RZero) :
    (1651 / 4000 : ℝ) < Real.pi * cBaseline R + pPlus R := by
  have hR0 : RZero ∈ Icc ROne RZero := ⟨ROne_lt_RZero.le, le_rfl⟩
  have hC : cRZeroRat ≤ cBaseline R := by
    rw [← cBaseline_at_RZero]
    rcases eq_or_lt_of_le hR.2 with rfl | hlt
    · exact le_rfl
    · exact (cBaseline_strictAntiOn hR hR0 hlt).le
  have hP : pPlusRZeroRat < pPlus R :=
    lt_of_lt_of_le pPlus_RZero_gt (pPlus_antitoneOn hR hR0 hR.2)
  have hc0 : 0 < cRZeroRat := by rw [cRZeroRat_def]; norm_num
  have hpiC : piMinus * cRZeroRat < Real.pi * cBaseline R :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_right piMinus_lt_pi hc0)
      (mul_le_mul_of_nonneg_left hC Real.pi_pos.le)
  linarith [intermediateRadiusBound_gt_target]

end Papers.arxiv_2610_13964
