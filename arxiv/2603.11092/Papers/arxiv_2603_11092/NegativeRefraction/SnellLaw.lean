module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haokun Sui, Feida Jiang, "Far field refraction problem with loss of energy in negative
refractive index material", arXiv:2603.11092 (v1), https://arxiv.org/abs/2603.11092v1.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.CrossProduct

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Vector Snell Law for Negative Refractive Index Media

Formalization of the vector Snell law, refraction factor `refractionPhi`, admissibility
conditions for unit-sphere directions, physical constraint denominator bounds, and the refracted
direction map on `EuclideanSpace ℝ (Fin n)` from Section 2 and Section 5 of
Haokun Sui and Feida Jiang, *Far field refraction problem with loss of energy in negative refractive
index material* (`arXiv:2603.11092v1`).

## Main declarations

* `Papers.arxiv_2603_11092.refractionPhi`: the Snell law scalar factor
  `t + |κ| * √(1 - κ⁻¹ ^ 2 * (1 - t ^ 2))`, with `refractionPhi_def`,
  `refractionPhi_one`, `refractionPhi_neg_one`, `refractionPhi_eq_sqrt`, `refractionPhi_sq_sub`,
  `refractionPhi_nonneg_of_nonneg`, `refractionPhi_pos_of_pos`, `refractionPhi_pos_of_lt_neg_one`,
  `refractionPhi_pos_of_neg_one_lt`, `continuous_refractionPhi`, and `hasDerivAt_refractionPhi`.
* `Papers.arxiv_2603_11092.SnellRefracts`: vector Snell refraction relation on
  `Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1`, with `snellRefracts_iff`,
  `snellRefracts_self`, `snellRefracts_normal_eq`, `snellRefracts_iff_inner_ge_inv`,
  `snellRefracts_iff_inner_ge`, `snellRefracts_tan_eq`, `snellRefracts_crossProduct_eq`, and
  `snellRefracts_sin_eq`.
* Physical constraint denominator bounds: `one_sub_mul_inner_ge_neg_mul`,
  `one_sub_mul_inner_pos_of_inv_add_le`, `one_sub_mul_inner_ge_sub_sq_sub`,
  `one_sub_mul_inner_ge_sub_sq`, `one_sub_mul_inner_pos_of_neg_one_lt`, and
  `one_sub_mul_inner_le`.
* `Papers.arxiv_2603_11092.refractDir`: refracted ray direction map, with `refractDir_def`,
  `snellRefracts_refractDir_eq`, `norm_refractDir_eq_one`, `refractDir_mem_sphere`, and
  `refractDir_self_of_neg`.

## Source correspondence

* `manuscript.tex` (`arXiv:2603.11092v1`):
  - Equations `\label{2.3}`, `\label{2.5}`: `refractionPhi`, `refractionPhi_def`,
    `refractionPhi_eq_sqrt`, `refractionPhi_sq_sub`, `SnellRefracts`, `snellRefracts_iff`,
    `snellRefracts_normal_eq`.
  - Equations `\label{2.1}`, `\label{2.2}`: `snellRefracts_sin_eq`, `snellRefracts_tan_eq`,
    `snellRefracts_crossProduct_eq`.
  - Lemma `\label{lem2.1}` (a)–(b): `snellRefracts_iff_inner_ge_inv`, `snellRefracts_iff_inner_ge`.
  - Remark `\label{rem2.1}`, Equations `\label{2.6}`, `\label{3.1}`:
    `one_sub_mul_inner_ge_neg_mul`, `one_sub_mul_inner_pos_of_inv_add_le`,
    `one_sub_mul_inner_ge_sub_sq_sub`, `one_sub_mul_inner_ge_sub_sq`,
    `one_sub_mul_inner_pos_of_neg_one_lt`, `one_sub_mul_inner_le`.
  - Equation `\label{5.1}`: `refractDir`, `refractDir_def`, `snellRefracts_refractDir_eq`,
    `norm_refractDir_eq_one`, `refractDir_mem_sphere`.

## Source notes

Equation `\label{2.1}` writes $n_1 \sin \theta_1 = n_2 \sin \theta_2$ while defining $\theta_1$
and $\theta_2$ as the angles between $x, m$ and $\nu$ (for which $n_1 > 0$, $n_2 < 0$, and
$\theta_1, \theta_2 \in [0, \pi / 2]$); lines 167 and 176 of `manuscript.tex` use the unsigned-angle
form $n_1 \sin \theta_1 = (-n_2) \sin \theta_2$, formalized in `snellRefracts_sin_eq`.
-/

@[expose] public section

open scoped InnerProductSpace

noncomputable section

namespace Papers.arxiv_2603_11092

/-! ### Refraction Scalar Factor -/

/-- The scalar factor `Φ(t) = t + |κ| * √(1 - κ⁻¹ ^ 2 * (1 - t ^ 2))` appearing in the vector
Snell law for relative refractive index `κ` and incidence cosine `t`. -/
def refractionPhi (κ t : ℝ) : ℝ :=
  t + |κ| * Real.sqrt (1 - κ⁻¹ ^ 2 * (1 - t ^ 2))

/-- Unfolding formula for `refractionPhi`. -/
theorem refractionPhi_def (κ t : ℝ) :
    refractionPhi κ t = t + |κ| * Real.sqrt (1 - κ⁻¹ ^ 2 * (1 - t ^ 2)) := rfl

@[simp]
theorem refractionPhi_one (κ : ℝ) : refractionPhi κ 1 = 1 + |κ| := by
  simp [refractionPhi_def]

@[simp]
theorem refractionPhi_neg_one (κ : ℝ) : refractionPhi κ (-1) = -1 + |κ| := by
  simp [refractionPhi_def]

/-- When `κ ≠ 0`, `refractionPhi κ t` simplifies to `t + √(t ^ 2 - (1 - κ ^ 2))`. -/
theorem refractionPhi_eq_sqrt {κ : ℝ} (hκ : κ ≠ 0) (t : ℝ) :
    refractionPhi κ t = t + Real.sqrt (t ^ 2 - (1 - κ ^ 2)) := by
  rw [refractionPhi_def, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg κ)]
  congr 2
  field_simp
  ring

/-- When `κ ≠ 0` and `1 - κ ^ 2 ≤ t ^ 2`, `(refractionPhi κ t - t) ^ 2 = t ^ 2 - (1 - κ ^ 2)`. -/
theorem refractionPhi_sq_sub {κ t : ℝ} (hκ : κ ≠ 0) (ht : 1 - κ ^ 2 ≤ t ^ 2) :
    (refractionPhi κ t - t) ^ 2 = t ^ 2 - (1 - κ ^ 2) := by
  rw [refractionPhi_eq_sqrt hκ, add_sub_cancel_left, Real.sq_sqrt (sub_nonneg.mpr ht)]

/-- For any relative refractive index `κ`, `refractionPhi κ t` is nonnegative when `0 ≤ t`. -/
theorem refractionPhi_nonneg_of_nonneg {κ t : ℝ} (ht : 0 ≤ t) : 0 ≤ refractionPhi κ t := by
  rw [refractionPhi_def]
  positivity

/-- For any relative refractive index `κ`, `refractionPhi κ t` is strictly positive when
`0 < t`. -/
theorem refractionPhi_pos_of_pos {κ t : ℝ} (ht : 0 < t) : 0 < refractionPhi κ t := by
  rw [refractionPhi_def]
  exact add_pos_of_pos_of_nonneg ht (by positivity)

/-- For `κ < -1` and `0 ≤ t`, `refractionPhi κ t` is strictly positive. -/
theorem refractionPhi_pos_of_lt_neg_one {κ t : ℝ} (hκ : κ < -1) (ht : 0 ≤ t) :
    0 < refractionPhi κ t := by
  have hκ_ne : κ ≠ 0 := by linarith
  rw [refractionPhi_eq_sqrt hκ_ne]
  have hpos : 0 < t ^ 2 - (1 - κ ^ 2) := by
    have hsq : 1 < κ ^ 2 := by nlinarith
    nlinarith [sq_nonneg t]
  exact add_pos_of_nonneg_of_pos ht (Real.sqrt_pos.mpr hpos)

/-- For `-1 < κ < 0`, `0 ≤ t`, and `1 - κ ^ 2 ≤ t ^ 2`, `refractionPhi κ t` is strictly
positive. -/
theorem refractionPhi_pos_of_neg_one_lt {κ t : ℝ} (hκ₁ : -1 < κ) (hκ₂ : κ < 0) (ht : 0 ≤ t)
    (hsq : 1 - κ ^ 2 ≤ t ^ 2) : 0 < refractionPhi κ t := by
  have h1 : 0 < 1 - κ := sub_pos.mpr (lt_trans hκ₂ zero_lt_one)
  have h2 : 0 < 1 + κ := by linarith
  have hfac : 0 < 1 - κ ^ 2 := by
    rw [show 1 - κ ^ 2 = (1 - κ) * (1 + κ) by ring]
    exact mul_pos h1 h2
  have hpos_sq : 0 < t ^ 2 := lt_of_lt_of_le hfac hsq
  have ht_pos : 0 < t := lt_of_le_of_ne ht (fun h ↦ by simp [← h] at hpos_sq)
  exact refractionPhi_pos_of_pos ht_pos

/-- For every `κ`, `refractionPhi κ` is continuous on `ℝ`. -/
theorem continuous_refractionPhi (κ : ℝ) : Continuous (refractionPhi κ) := by
  unfold refractionPhi
  fun_prop

/-- Derivative of `refractionPhi κ` at any `t` with `κ ≠ 0` and `0 < t ^ 2 - (1 - κ ^ 2)`. -/
theorem hasDerivAt_refractionPhi {κ t : ℝ} (hκ : κ ≠ 0) (ht : 0 < t ^ 2 - (1 - κ ^ 2)) :
    HasDerivAt (refractionPhi κ) (1 + t / Real.sqrt (t ^ 2 - (1 - κ ^ 2))) t := by
  have hfun : refractionPhi κ = fun s ↦ s + Real.sqrt (s ^ 2 - (1 - κ ^ 2)) :=
    funext (refractionPhi_eq_sqrt hκ)
  rw [hfun]
  have hpow : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
    have h0 := hasDerivAt_pow 2 t
    rwa [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 by rfl, pow_one] at h0
  have hinner : HasDerivAt (fun s : ℝ ↦ s ^ 2 - (1 - κ ^ 2)) (2 * t) t :=
    hpow.sub_const (1 - κ ^ 2)
  have hsqrt := hinner.sqrt ht.ne'
  have hdiv : (2 * t) / (2 * Real.sqrt (t ^ 2 - (1 - κ ^ 2))) =
      t / Real.sqrt (t ^ 2 - (1 - κ ^ 2)) := by
    field_simp
  have hsum :
      HasDerivAt (fun s : ℝ ↦ s + Real.sqrt (s ^ 2 - (1 - κ ^ 2)))
        (1 + (2 * t) / (2 * Real.sqrt (t ^ 2 - (1 - κ ^ 2)))) t :=
    (hasDerivAt_id t).add hsqrt
  rwa [hdiv] at hsum

/-! ### Vector Snell Law on the Unit Sphere -/

/-- An incident unit direction `x` refracts to unit direction `m` across an interface with unit
normal `ν` (pointing into medium II) and negative relative refractive index `κ` when both
directions have nonnegative inner product with `ν` and
`x - κ • m = refractionPhi κ ⟪x, ν⟫_ℝ • ν`. -/
def SnellRefracts {n : ℕ} (κ : ℝ)
    (x m ν : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : Prop :=
  0 ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (ν : EuclideanSpace ℝ (Fin n))⟫_ℝ ∧
    0 ≤ ⟪(m : EuclideanSpace ℝ (Fin n)), (ν : EuclideanSpace ℝ (Fin n))⟫_ℝ ∧
    (x : EuclideanSpace ℝ (Fin n)) - κ • (m : EuclideanSpace ℝ (Fin n)) =
      (refractionPhi κ ⟪(x : EuclideanSpace ℝ (Fin n)), (ν : EuclideanSpace ℝ (Fin n))⟫_ℝ) •
        (ν : EuclideanSpace ℝ (Fin n))

@[simp]
theorem snellRefracts_iff {n : ℕ} (κ : ℝ)
    (x m ν : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    SnellRefracts κ x m ν ↔
      0 ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (ν : EuclideanSpace ℝ (Fin n))⟫_ℝ ∧
        0 ≤ ⟪(m : EuclideanSpace ℝ (Fin n)), (ν : EuclideanSpace ℝ (Fin n))⟫_ℝ ∧
        (x : EuclideanSpace ℝ (Fin n)) - κ • (m : EuclideanSpace ℝ (Fin n)) =
          refractionPhi κ
            ⟪(x : EuclideanSpace ℝ (Fin n)), (ν : EuclideanSpace ℝ (Fin n))⟫_ℝ •
            (ν : EuclideanSpace ℝ (Fin n)) :=
  Iff.rfl

private theorem norm_coe_sphere {n : ℕ}
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ‖(u : EuclideanSpace ℝ (Fin n))‖ = 1 :=
  mem_sphere_zero_iff_norm.mp u.prop

private theorem inner_self_coe_sphere {n : ℕ}
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ⟪(u : EuclideanSpace ℝ (Fin n)), (u : EuclideanSpace ℝ (Fin n))⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_coe_sphere, one_pow]

/-- At normal incidence `x = ν` with `κ ≤ 0`, every unit ray refracts straight into itself. -/
theorem snellRefracts_self {n : ℕ} {κ : ℝ} (hκ : κ ≤ 0)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : SnellRefracts κ x x x := by
  refine ⟨?_, ?_, ?_⟩
  · rw [inner_self_coe_sphere]
    exact zero_le_one
  · rw [inner_self_coe_sphere]
    exact zero_le_one
  · rw [inner_self_coe_sphere, refractionPhi_one, abs_of_nonpos hκ]
    module

/-- When `κ < 0` and `κ ≠ -1`, any unit normal `ν` witnessing `SnellRefracts κ x m ν` is uniquely
determined as the normalization of `x - κ • m`. -/
theorem snellRefracts_normal_eq {n : ℕ} {κ : ℝ} (hκ₀ : κ < 0) (hκ₁ : κ ≠ -1)
    {x m ν : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (h : SnellRefracts κ x m ν) :
    (ν : EuclideanSpace ℝ (Fin n)) =
      ‖(x : EuclideanSpace ℝ (Fin n)) - κ • (m : EuclideanSpace ℝ (Fin n))‖⁻¹ •
        ((x : EuclideanSpace ℝ (Fin n)) - κ • (m : EuclideanSpace ℝ (Fin n))) := by
  rcases h with ⟨hxν, -, heq⟩
  set w : EuclideanSpace ℝ (Fin n) :=
    (x : EuclideanSpace ℝ (Fin n)) - κ • (m : EuclideanSpace ℝ (Fin n))
  have hphi_nonneg :
      0 ≤ refractionPhi κ ⟪(x : EuclideanSpace ℝ (Fin n)), (ν : EuclideanSpace ℝ (Fin n))⟫_ℝ :=
    refractionPhi_nonneg_of_nonneg hxν
  have hw_norm :
      ‖w‖ = refractionPhi κ ⟪(x : EuclideanSpace ℝ (Fin n)), (ν : EuclideanSpace ℝ (Fin n))⟫_ℝ := by
    rw [show w = _ from heq, norm_smul, norm_coe_sphere, mul_one,
      Real.norm_of_nonneg hphi_nonneg]
  have hw_ne : ‖w‖ ≠ 0 := by
    intro h0
    have hw0 : w = 0 := norm_eq_zero.mp h0
    have hxm : (x : EuclideanSpace ℝ (Fin n)) = κ • (m : EuclideanSpace ℝ (Fin n)) :=
      sub_eq_zero.mp hw0
    have hnorm := congrArg norm hxm
    rw [norm_coe_sphere, norm_smul, norm_coe_sphere, mul_one, Real.norm_eq_abs,
      abs_of_neg hκ₀] at hnorm
    exact hκ₁ (by linarith)
  rw [hw_norm, heq, smul_smul, inv_mul_cancel₀ (hw_norm ▸ hw_ne), one_smul]

private theorem snellRefracts_of_nonneg_bounds {n : ℕ} {κ : ℝ} (hκ₀ : κ < 0) (hκ₁ : κ ≠ -1)
    {x m : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hx : 0 ≤ 1 - κ * ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    (hm : 0 ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ - κ) :
    ∃ ν : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, SnellRefracts κ x m ν := by
  let x' : EuclideanSpace ℝ (Fin n) := x
  let m' : EuclideanSpace ℝ (Fin n) := m
  let w : EuclideanSpace ℝ (Fin n) := x' - κ • m'
  have hw_sq : ‖w‖ ^ 2 = 1 - 2 * κ * ⟪x', m'⟫_ℝ + κ ^ 2 := by
    dsimp [w]
    rw [norm_sub_sq_real, norm_smul, norm_coe_sphere x, norm_coe_sphere m, one_pow,
      real_inner_smul_right, mul_one, Real.norm_eq_abs, sq_abs]
    ring
  have hw_ne_vec : w ≠ 0 := by
    intro hw0
    have hxm : x' = κ • m' := sub_eq_zero.mp hw0
    have hnorm := congrArg norm hxm
    rw [norm_coe_sphere, norm_smul, norm_coe_sphere, mul_one, Real.norm_eq_abs,
      abs_of_neg hκ₀] at hnorm
    exact hκ₁ (by linarith)
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne_vec
  let ν' : EuclideanSpace ℝ (Fin n) := ‖w‖⁻¹ • w
  have hν_norm : ‖ν'‖ = 1 := by
    dsimp [ν']
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hw_pos.le),
      inv_mul_cancel₀ hw_pos.ne']
  let ν : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    ⟨ν', mem_sphere_zero_iff_norm.mpr hν_norm⟩
  refine ⟨ν, ?_, ?_, ?_⟩
  · have hinner_xw : ⟪x', w⟫_ℝ = 1 - κ * ⟪x', m'⟫_ℝ := by
      dsimp [w]
      rw [inner_sub_right, inner_self_coe_sphere, real_inner_smul_right]
    change 0 ≤ ⟪x', ν'⟫_ℝ
    dsimp [ν']
    rw [real_inner_smul_right, hinner_xw]
    exact mul_nonneg (inv_nonneg.mpr hw_pos.le) hx
  · have hinner_mw : ⟪m', w⟫_ℝ = ⟪x', m'⟫_ℝ - κ := by
      dsimp [w]
      rw [inner_sub_right, real_inner_smul_right, inner_self_coe_sphere, mul_one,
        real_inner_comm m' x']
    change 0 ≤ ⟪m', ν'⟫_ℝ
    dsimp [ν']
    rw [real_inner_smul_right, hinner_mw]
    exact mul_nonneg (inv_nonneg.mpr hw_pos.le) hm
  · change w = refractionPhi κ ⟪x', ν'⟫_ℝ • ν'
    have hinner_xν : ⟪x', ν'⟫_ℝ = ‖w‖⁻¹ * (1 - κ * ⟪x', m'⟫_ℝ) := by
      dsimp [ν', w]
      rw [real_inner_smul_right, inner_sub_right, inner_self_coe_sphere, real_inner_smul_right]
    have hdiff_nonneg : 0 ≤ ‖w‖ - ⟪x', ν'⟫_ℝ := by
      have hmul : ‖w‖ * (‖w‖ - ⟪x', ν'⟫_ℝ) = -κ * (⟪x', m'⟫_ℝ - κ) := by
        rw [mul_sub, ← sq, hw_sq, hinner_xν, ← mul_assoc, mul_inv_cancel₀ hw_pos.ne', one_mul]
        ring
      have hrhs : 0 ≤ -κ * (⟪x', m'⟫_ℝ - κ) := mul_nonneg (neg_nonneg.mpr hκ₀.le) hm
      nlinarith
    have hdiff_sq : (‖w‖ - ⟪x', ν'⟫_ℝ) ^ 2 = ⟪x', ν'⟫_ℝ ^ 2 - (1 - κ ^ 2) := by
      have hmul_t : ‖w‖ * ⟪x', ν'⟫_ℝ = 1 - κ * ⟪x', m'⟫_ℝ := by
        rw [hinner_xν, ← mul_assoc, mul_inv_cancel₀ hw_pos.ne', one_mul]
      calc
        (‖w‖ - ⟪x', ν'⟫_ℝ) ^ 2 = ‖w‖ ^ 2 - 2 * (‖w‖ * ⟪x', ν'⟫_ℝ) + ⟪x', ν'⟫_ℝ ^ 2 := by ring
        _ = (1 - 2 * κ * ⟪x', m'⟫_ℝ + κ ^ 2) - 2 * (1 - κ * ⟪x', m'⟫_ℝ) +
            ⟪x', ν'⟫_ℝ ^ 2 := by rw [hw_sq, hmul_t]
        _ = ⟪x', ν'⟫_ℝ ^ 2 - (1 - κ ^ 2) := by ring
    have hphi : refractionPhi κ ⟪x', ν'⟫_ℝ = ‖w‖ := by
      rw [refractionPhi_eq_sqrt hκ₀.ne, ← hdiff_sq, Real.sqrt_sq hdiff_nonneg]
      ring
    rw [hphi]
    dsimp [ν']
    rw [smul_smul, mul_inv_cancel₀ hw_pos.ne', one_smul]

/-- Admissibility criterion for vector Snell refraction when `κ < -1`: a refracting unit
normal `ν` exists if and only if `1 / κ ≤ ⟪x, m⟫_ℝ`. -/
theorem snellRefracts_iff_inner_ge_inv {n : ℕ} {κ : ℝ} (hκ : κ < -1)
    (x m : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (∃ ν, SnellRefracts κ x m ν) ↔
      1 / κ ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ := by
  have hκ₀ : κ < 0 := by linarith
  have hκ₁ : κ ≠ -1 := by linarith
  constructor
  · rintro ⟨ν, hxν, -, heq⟩
    have hphi_nonneg :
        0 ≤ refractionPhi κ ⟪(x : EuclideanSpace ℝ (Fin n)), (ν : EuclideanSpace ℝ (Fin n))⟫_ℝ :=
      refractionPhi_nonneg_of_nonneg hxν
    have hprod_nonneg :
        0 ≤ refractionPhi κ ⟪(x : EuclideanSpace ℝ (Fin n)), (ν : EuclideanSpace ℝ (Fin n))⟫_ℝ *
          ⟪(x : EuclideanSpace ℝ (Fin n)), (ν : EuclideanSpace ℝ (Fin n))⟫_ℝ :=
      mul_nonneg hphi_nonneg hxν
    have hid :
        refractionPhi κ ⟪(x : EuclideanSpace ℝ (Fin n)), (ν : EuclideanSpace ℝ (Fin n))⟫_ℝ *
          ⟪(x : EuclideanSpace ℝ (Fin n)), (ν : EuclideanSpace ℝ (Fin n))⟫_ℝ =
          1 - κ * ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ := by
      have hinner := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦
        ⟪v, (x : EuclideanSpace ℝ (Fin n))⟫_ℝ) heq
      rw [inner_sub_left, inner_self_coe_sphere, real_inner_smul_left,
        real_inner_comm (x : EuclideanSpace ℝ (Fin n)) (m : EuclideanSpace ℝ (Fin n)),
        real_inner_smul_left,
        real_inner_comm (x : EuclideanSpace ℝ (Fin n)) (ν : EuclideanSpace ℝ (Fin n))] at hinner
      exact hinner.symm
    have hle : κ * ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ ≤ 1 := by
      linarith
    have hmul :
        κ⁻¹ * 1 ≤
          κ⁻¹ * (κ * ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ) :=
      mul_le_mul_of_nonpos_left hle (inv_nonpos.mpr hκ₀.le)
    rw [← mul_assoc, inv_mul_cancel₀ hκ₀.ne, one_mul, mul_one] at hmul
    simpa [one_div] using hmul
  · intro h
    have hx : 0 ≤ 1 - κ * ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ := by
      have hmul :
          (-κ) * (1 / κ) ≤
            (-κ) * ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ :=
        mul_le_mul_of_nonneg_left h (neg_nonneg.mpr hκ₀.le)
      have hneg1 : (-κ) * (1 / κ) = -1 := by
        field_simp [hκ₀.ne]
      linarith
    have hm : 0 ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ - κ := by
      have hdiff : 0 < 1 / κ - κ := by
        have hsq : 1 < κ ^ 2 := by nlinarith
        have hdiv : 0 < (1 - κ ^ 2) / κ := div_pos_of_neg_of_neg (by linarith) hκ₀
        have hid : 1 / κ - κ = (1 - κ ^ 2) / κ := by
          field_simp [hκ₀.ne]
        linarith
      linarith
    exact snellRefracts_of_nonneg_bounds hκ₀ hκ₁ hx hm

/-- Admissibility criterion for vector Snell refraction when `-1 < κ < 0`: a refracting unit
normal `ν` exists if and only if `κ ≤ ⟪x, m⟫_ℝ`. -/
theorem snellRefracts_iff_inner_ge {n : ℕ} {κ : ℝ} (hκ₁ : -1 < κ) (hκ₂ : κ < 0)
    (x m : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (∃ ν, SnellRefracts κ x m ν) ↔
      κ ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ := by
  constructor
  · rintro ⟨ν, hxν, hmν, heq⟩
    have hphi_nonneg :
        0 ≤ refractionPhi κ ⟪(x : EuclideanSpace ℝ (Fin n)), (ν : EuclideanSpace ℝ (Fin n))⟫_ℝ :=
      refractionPhi_nonneg_of_nonneg hxν
    have hprod_nonneg :
        0 ≤ refractionPhi κ ⟪(x : EuclideanSpace ℝ (Fin n)), (ν : EuclideanSpace ℝ (Fin n))⟫_ℝ *
          ⟪(m : EuclideanSpace ℝ (Fin n)), (ν : EuclideanSpace ℝ (Fin n))⟫_ℝ :=
      mul_nonneg hphi_nonneg hmν
    have hid :
        refractionPhi κ ⟪(x : EuclideanSpace ℝ (Fin n)), (ν : EuclideanSpace ℝ (Fin n))⟫_ℝ *
          ⟪(m : EuclideanSpace ℝ (Fin n)), (ν : EuclideanSpace ℝ (Fin n))⟫_ℝ =
          ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ - κ := by
      have hinner := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦
        ⟪v, (m : EuclideanSpace ℝ (Fin n))⟫_ℝ) heq
      rw [inner_sub_left, real_inner_smul_left, inner_self_coe_sphere, mul_one,
        real_inner_smul_left,
        real_inner_comm (m : EuclideanSpace ℝ (Fin n)) (ν : EuclideanSpace ℝ (Fin n))] at hinner
      exact hinner.symm
    linarith
  · intro h
    have hx : 0 ≤ 1 - κ * ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ := by
      have hmul :
          (-κ) * κ ≤ (-κ) * ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ :=
        mul_le_mul_of_nonneg_left h (neg_nonneg.mpr hκ₂.le)
      have hsq : κ ^ 2 < 1 := by nlinarith
      linarith
    exact snellRefracts_of_nonneg_bounds hκ₂ hκ₁.ne' hx (sub_nonneg.mpr h)

/-- Scalar Snell law `n₁ * sin θ₁ = (-n₂) * sin θ₂` derived from vector refraction
`SnellRefracts (n₂ / n₁) x m ν` for `0 < n₁` and `n₂ < 0`. -/
theorem snellRefracts_sin_eq {n : ℕ} {n₁ n₂ : ℝ} (hn₁ : 0 < n₁) (hn₂ : n₂ < 0)
    {x m ν : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (h : SnellRefracts (n₂ / n₁) x m ν) :
    n₁ * Real.sin (Real.arccos ⟪(x : EuclideanSpace ℝ (Fin n)), (ν : EuclideanSpace ℝ (Fin n))⟫_ℝ) =
      (-n₂) * Real.sin
        (Real.arccos ⟪(m : EuclideanSpace ℝ (Fin n)), (ν : EuclideanSpace ℝ (Fin n))⟫_ℝ) := by
  rcases h with ⟨-, -, heq⟩
  let x' : EuclideanSpace ℝ (Fin n) := x
  let m' : EuclideanSpace ℝ (Fin n) := m
  let ν' : EuclideanSpace ℝ (Fin n) := ν
  let t₁ : ℝ := ⟪x', ν'⟫_ℝ
  let t₂ : ℝ := ⟪m', ν'⟫_ℝ
  have hinner_ν : t₁ - (n₂ / n₁) * t₂ = refractionPhi (n₂ / n₁) t₁ := by
    have hinner := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ ⟪v, ν'⟫_ℝ) heq
    rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      inner_self_coe_sphere, mul_one] at hinner
    exact hinner
  have htan : x' - t₁ • ν' = (n₂ / n₁) • (m' - t₂ • ν') := by
    have h1 : x' - (n₂ / n₁) • m' = (t₁ - (n₂ / n₁) * t₂) • ν' := hinner_ν.symm ▸ heq
    calc
      x' - t₁ • ν' = (x' - (n₂ / n₁) • m') + (n₂ / n₁) • m' - t₁ • ν' := by module
      _ = (t₁ - (n₂ / n₁) * t₂) • ν' + (n₂ / n₁) • m' - t₁ • ν' := by rw [h1]
      _ = (n₂ / n₁) • (m' - t₂ • ν') := by module
  have hnorm_orth : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      ‖(u : EuclideanSpace ℝ (Fin n)) - ⟪(u : EuclideanSpace ℝ (Fin n)), ν'⟫_ℝ • ν'‖ =
        Real.sin (Real.arccos ⟪(u : EuclideanSpace ℝ (Fin n)), ν'⟫_ℝ) := by
    intro u
    rw [Real.sin_arccos]
    have hsq :
        ‖(u : EuclideanSpace ℝ (Fin n)) - ⟪(u : EuclideanSpace ℝ (Fin n)), ν'⟫_ℝ • ν'‖ ^ 2 =
          1 - ⟪(u : EuclideanSpace ℝ (Fin n)), ν'⟫_ℝ ^ 2 := by
      rw [norm_sub_sq_real, norm_coe_sphere u, one_pow, real_inner_smul_right, norm_smul,
        norm_coe_sphere ν, mul_one, Real.norm_eq_abs, sq_abs]
      ring
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hnorm_eq := congrArg norm htan
  rw [norm_smul, Real.norm_eq_abs, hnorm_orth x, hnorm_orth m] at hnorm_eq
  have habs : |n₂ / n₁| = (-n₂) / n₁ := by
    rw [abs_div, abs_of_neg hn₂, abs_of_pos hn₁]
  rw [habs] at hnorm_eq
  calc
    n₁ * Real.sin (Real.arccos t₁) = n₁ * (((-n₂) / n₁) * Real.sin (Real.arccos t₂)) := by
      rw [hnorm_eq]
    _ = (-n₂) * Real.sin (Real.arccos t₂) := by
      field_simp [hn₁.ne']

/-- Tangential projection form of the vector Snell law: in any ambient dimension `n`, if
`SnellRefracts (n₂ / n₁) x m ν` and `n₁ ≠ 0`, then
`n₁ • (x - ⟪x, ν⟫_ℝ • ν) = n₂ • (m - ⟪m, ν⟫_ℝ • ν)`. -/
theorem snellRefracts_tan_eq {n : ℕ} {n₁ n₂ : ℝ} (hn₁ : n₁ ≠ 0)
    {x m ν : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (h : SnellRefracts (n₂ / n₁) x m ν) :
    n₁ • ((x : EuclideanSpace ℝ (Fin n)) -
        ⟪(x : EuclideanSpace ℝ (Fin n)), (ν : EuclideanSpace ℝ (Fin n))⟫_ℝ •
          (ν : EuclideanSpace ℝ (Fin n))) =
      n₂ • ((m : EuclideanSpace ℝ (Fin n)) -
        ⟪(m : EuclideanSpace ℝ (Fin n)), (ν : EuclideanSpace ℝ (Fin n))⟫_ℝ •
          (ν : EuclideanSpace ℝ (Fin n))) := by
  rcases h with ⟨-, -, heq⟩
  let x' : EuclideanSpace ℝ (Fin n) := x
  let m' : EuclideanSpace ℝ (Fin n) := m
  let ν' : EuclideanSpace ℝ (Fin n) := ν
  have hinner_ν : ⟪x', ν'⟫_ℝ - (n₂ / n₁) * ⟪m', ν'⟫_ℝ = refractionPhi (n₂ / n₁) ⟪x', ν'⟫_ℝ := by
    have hinner := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ ⟪v, ν'⟫_ℝ) heq
    rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      inner_self_coe_sphere, mul_one] at hinner
    exact hinner
  have h1 : n₁ • x' - n₂ • m' = (n₁ * (⟪x', ν'⟫_ℝ - (n₂ / n₁) * ⟪m', ν'⟫_ℝ)) • ν' := by
    calc
      n₁ • x' - n₂ • m' = n₁ • (x' - (n₂ / n₁) • m') := by
        rw [smul_sub, smul_smul, mul_div_cancel₀ _ hn₁]
      _ = n₁ • (refractionPhi (n₂ / n₁) ⟪x', ν'⟫_ℝ • ν') := by rw [heq]
      _ = (n₁ * (⟪x', ν'⟫_ℝ - (n₂ / n₁) * ⟪m', ν'⟫_ℝ)) • ν' := by
        rw [hinner_ν, smul_smul]
  calc
    n₁ • (x' - ⟪x', ν'⟫_ℝ • ν')
        = (n₁ • x' - n₂ • m') + n₂ • m' - (n₁ * ⟪x', ν'⟫_ℝ) • ν' := by
            rw [smul_sub, smul_smul]; abel
    _ = (n₁ * (⟪x', ν'⟫_ℝ - (n₂ / n₁) * ⟪m', ν'⟫_ℝ)) • ν' + n₂ • m' -
          (n₁ * ⟪x', ν'⟫_ℝ) • ν' := by rw [h1]
    _ = n₂ • (m' - ⟪m', ν'⟫_ℝ • ν') := by
          rw [mul_sub, ← mul_assoc, mul_div_cancel₀ _ hn₁, smul_sub, smul_smul]; module

/-- 3D vector cross-product Snell law `\label{2.2}`: for `x, m, ν ∈ S² ⊂ ℝ³` satisfying
`SnellRefracts (n₂ / n₁) x m ν` (`n₁ ≠ 0`),
`n₁ • crossProduct x.ofLp ν.ofLp = n₂ • crossProduct m.ofLp ν.ofLp`. -/
theorem snellRefracts_crossProduct_eq {n₁ n₂ : ℝ} (hn₁ : n₁ ≠ 0)
    {x m ν : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (h : SnellRefracts (n₂ / n₁) x m ν) :
    n₁ • crossProduct (x : EuclideanSpace ℝ (Fin 3)).ofLp
        (ν : EuclideanSpace ℝ (Fin 3)).ofLp =
      n₂ • crossProduct (m : EuclideanSpace ℝ (Fin 3)).ofLp
        (ν : EuclideanSpace ℝ (Fin 3)).ofLp := by
  have htan := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦
      crossProduct v.ofLp (ν : EuclideanSpace ℝ (Fin 3)).ofLp)
    (snellRefracts_tan_eq hn₁ h)
  simpa [WithLp.ofLp_smul, WithLp.ofLp_sub] using htan

private lemma eq_inner_smul_of_crossProduct_eq_zero
    {w ν : EuclideanSpace ℝ (Fin 3)} (hν : ‖ν‖ = 1)
    (hcross : crossProduct w.ofLp ν.ofLp = 0) :
    w = ⟪w, ν⟫_ℝ • ν := by
  have hν_sq : ν.ofLp 0 ^ 2 + ν.ofLp 1 ^ 2 + ν.ofLp 2 ^ 2 = 1 := by
    have hn := congrArg (· ^ 2) hν
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Fin.sum_univ_three] at hn
    simpa [Real.norm_eq_abs, sq_abs] using hn
  have h0 : w.ofLp 1 * ν.ofLp 2 - w.ofLp 2 * ν.ofLp 1 = 0 := by
    simpa [crossProduct] using congrFun hcross 0
  have h1 : w.ofLp 2 * ν.ofLp 0 - w.ofLp 0 * ν.ofLp 2 = 0 := by
    simpa [crossProduct] using congrFun hcross 1
  have h2 : w.ofLp 0 * ν.ofLp 1 - w.ofLp 1 * ν.ofLp 0 = 0 := by
    simpa [crossProduct] using congrFun hcross 2
  have hinner : ⟪w, ν⟫_ℝ = w.ofLp 0 * ν.ofLp 0 + w.ofLp 1 * ν.ofLp 1 + w.ofLp 2 * ν.ofLp 2 := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three, mul_comm]
  ext i
  rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hinner]
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · linear_combination -w.ofLp 0 * hν_sq - ν.ofLp 2 * h1 + ν.ofLp 1 * h2
  · linear_combination -w.ofLp 1 * hν_sq + ν.ofLp 2 * h0 - ν.ofLp 0 * h2
  · linear_combination -w.ofLp 2 * hν_sq - ν.ofLp 1 * h0 + ν.ofLp 0 * h1

/-- Equivalence between the 3D vector cross-product Snell law `\label{2.2}` and
`SnellRefracts (n₂ / n₁) x m ν` when `0 < n₁`, `n₂ < 0`,
`0 ≤ ⟪x, ν⟫_ℝ`, and `0 ≤ ⟪m, ν⟫_ℝ`. -/
theorem snellRefracts_iff_crossProduct {n₁ n₂ : ℝ} (hn₁ : 0 < n₁) (hn₂ : n₂ < 0)
    {x m ν : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hxν : 0 ≤ ⟪(x : EuclideanSpace ℝ (Fin 3)), (ν : EuclideanSpace ℝ (Fin 3))⟫_ℝ)
    (hmν : 0 ≤ ⟪(m : EuclideanSpace ℝ (Fin 3)), (ν : EuclideanSpace ℝ (Fin 3))⟫_ℝ) :
    SnellRefracts (n₂ / n₁) x m ν ↔
      n₁ • crossProduct (x : EuclideanSpace ℝ (Fin 3)).ofLp
          (ν : EuclideanSpace ℝ (Fin 3)).ofLp =
        n₂ • crossProduct (m : EuclideanSpace ℝ (Fin 3)).ofLp
          (ν : EuclideanSpace ℝ (Fin 3)).ofLp := by
  refine ⟨snellRefracts_crossProduct_eq hn₁.ne', fun hcross ↦ ?_⟩
  let κ : ℝ := n₂ / n₁
  have hκ : κ < 0 := div_neg_of_neg_of_pos hn₂ hn₁
  let x' : EuclideanSpace ℝ (Fin 3) := x
  let m' : EuclideanSpace ℝ (Fin 3) := m
  let ν' : EuclideanSpace ℝ (Fin 3) := ν
  let w : EuclideanSpace ℝ (Fin 3) := x' - κ • m'
  have hw_cross : crossProduct w.ofLp ν'.ofLp = 0 := by
    have h1 : crossProduct x'.ofLp ν'.ofLp = κ • crossProduct m'.ofLp ν'.ofLp := by
      have hmul := congrArg (n₁⁻¹ • ·) hcross
      simpa [κ, div_eq_inv_mul, smul_smul, inv_mul_cancel₀ hn₁.ne'] using hmul
    have hw_ofLp : w.ofLp = x'.ofLp - κ • m'.ofLp := rfl
    rw [hw_ofLp, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, h1, sub_self]
  have hw_eq : w = ⟪w, ν'⟫_ℝ • ν' :=
    eq_inner_smul_of_crossProduct_eq_zero (norm_coe_sphere ν) hw_cross
  let t₁ : ℝ := ⟪x', ν'⟫_ℝ
  let t₂ : ℝ := ⟪m', ν'⟫_ℝ
  have hinner_w : ⟪w, ν'⟫_ℝ = t₁ - κ * t₂ := by
    dsimp [w, t₁, t₂]
    rw [inner_sub_left, real_inner_smul_left]
  have htan : x' - t₁ • ν' = κ • (m' - t₂ • ν') := by
    calc
      x' - t₁ • ν' = w + κ • m' - t₁ • ν' := by dsimp [w]; module
      _ = (t₁ - κ * t₂) • ν' + κ • m' - t₁ • ν' := by rw [hw_eq, hinner_w]
      _ = κ • (m' - t₂ • ν') := by module
  have hnorm_orth : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ‖(u : EuclideanSpace ℝ (Fin 3)) - ⟪(u : EuclideanSpace ℝ (Fin 3)), ν'⟫_ℝ • ν'‖ ^ 2 =
        1 - ⟪(u : EuclideanSpace ℝ (Fin 3)), ν'⟫_ℝ ^ 2 := by
    intro u
    rw [norm_sub_sq_real, norm_coe_sphere u, one_pow, real_inner_smul_right, norm_smul,
      norm_coe_sphere ν, mul_one, Real.norm_eq_abs, sq_abs]
    ring
  have hsq_eq : 1 - t₁ ^ 2 = κ ^ 2 * (1 - t₂ ^ 2) := by
    have hn := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ ‖v‖ ^ 2) htan
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hnorm_orth x, hnorm_orth m] at hn
    exact hn
  have ht₂_sq : t₂ ^ 2 = 1 - κ⁻¹ ^ 2 * (1 - t₁ ^ 2) := by
    have hκ_ne : κ ≠ 0 := hκ.ne
    calc
      t₂ ^ 2 = 1 - (κ ^ 2 * (1 - t₂ ^ 2)) / κ ^ 2 := by field_simp [hκ_ne]; ring
      _ = 1 - (1 - t₁ ^ 2) / κ ^ 2 := by rw [← hsq_eq]
      _ = 1 - κ⁻¹ ^ 2 * (1 - t₁ ^ 2) := by rw [inv_pow, div_eq_inv_mul]
  have ht₂_eq : t₂ = Real.sqrt (1 - κ⁻¹ ^ 2 * (1 - t₁ ^ 2)) := by
    rw [← ht₂_sq, Real.sqrt_sq hmν]
  refine ⟨hxν, hmν, ?_⟩
  change w = refractionPhi κ t₁ • ν'
  rw [hw_eq, hinner_w, refractionPhi_def, abs_of_neg hκ, ← ht₂_eq]
  congr 1
  ring

/-! ### Physical Constraint and Denominator Bounds -/

/-- When `κ < 0` and `1 / κ + ε ≤ ⟪x, m⟫_ℝ`, the refractor denominator `1 - κ * ⟪x, m⟫_ℝ` is
bounded below by `-ε * κ`. -/
theorem one_sub_mul_inner_ge_neg_mul {n : ℕ} {κ ε : ℝ} (hκ : κ < 0)
    {x m : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (h : 1 / κ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ) :
    -ε * κ ≤ 1 - κ * ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ := by
  have hmul :
      (-κ) * (1 / κ + ε) ≤
        (-κ) * ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ :=
    mul_le_mul_of_nonneg_left h (neg_nonneg.mpr hκ.le)
  have hneg : (-κ) * (1 / κ + ε) = -1 - ε * κ := by
    field_simp [hκ.ne]
    ring
  linarith

/-- When `κ < 0`, `0 < ε`, and `1 / κ + ε ≤ ⟪x, m⟫_ℝ`, the refractor denominator
`1 - κ * ⟪x, m⟫_ℝ` is strictly positive. -/
theorem one_sub_mul_inner_pos_of_inv_add_le {n : ℕ} {κ ε : ℝ} (hκ : κ < 0) (hε : 0 < ε)
    {x m : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (h : 1 / κ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ) :
    0 < 1 - κ * ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ := by
  have hge := one_sub_mul_inner_ge_neg_mul hκ h
  have hpos : 0 < -ε * κ := by
    rw [show -ε * κ = ε * (-κ) by ring]
    exact mul_pos hε (neg_pos.mpr hκ)
  linarith

/-- When `κ < 0` and `κ + ε ≤ ⟪x, m⟫_ℝ`, `1 - κ ^ 2 - κ * ε ≤ 1 - κ * ⟪x, m⟫_ℝ`. -/
theorem one_sub_mul_inner_ge_sub_sq_sub {n : ℕ} {κ ε : ℝ} (hκ : κ < 0)
    {x m : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (h : κ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ) :
    1 - κ ^ 2 - κ * ε ≤
      1 - κ * ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ := by
  have hmul :
      (-κ) * (κ + ε) ≤
        (-κ) * ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ :=
    mul_le_mul_of_nonneg_left h (neg_nonneg.mpr hκ.le)
  linarith

/-- When `κ < 0`, `0 ≤ ε`, and `κ + ε ≤ ⟪x, m⟫_ℝ`, the refractor denominator
`1 - κ * ⟪x, m⟫_ℝ` is bounded below by `1 - κ ^ 2`. -/
theorem one_sub_mul_inner_ge_sub_sq {n : ℕ} {κ ε : ℝ} (hκ : κ < 0) (hε : 0 ≤ ε)
    {x m : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (h : κ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ) :
    1 - κ ^ 2 ≤ 1 - κ * ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ := by
  have hge := one_sub_mul_inner_ge_sub_sq_sub hκ h
  have hnonneg : 0 ≤ -κ * ε := mul_nonneg (neg_nonneg.mpr hκ.le) hε
  linarith

/-- When `-1 < κ < 0`, `0 ≤ ε`, and `κ + ε ≤ ⟪x, m⟫_ℝ`, the refractor denominator
`1 - κ * ⟪x, m⟫_ℝ` is strictly positive. -/
theorem one_sub_mul_inner_pos_of_neg_one_lt {n : ℕ} {κ ε : ℝ} (hκ₁ : -1 < κ) (hκ₂ : κ < 0)
    (hε : 0 ≤ ε) {x m : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (h : κ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ) :
    0 < 1 - κ * ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ := by
  have hge := one_sub_mul_inner_ge_sub_sq hκ₂ hε h
  have h1 : 0 < 1 - κ := sub_pos.mpr (lt_trans hκ₂ zero_lt_one)
  have h2 : 0 < 1 + κ := by linarith
  have hpos : 0 < 1 - κ ^ 2 := by
    rw [show 1 - κ ^ 2 = (1 - κ) * (1 + κ) by ring]
    exact mul_pos h1 h2
  linarith

/-- When `κ < 0`, `1 - κ * ⟪x, m⟫_ℝ ≤ 1 - κ` for all unit vectors `x, m`. -/
theorem one_sub_mul_inner_le {n : ℕ} {κ : ℝ} (hκ : κ < 0)
    (x m : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    1 - κ * ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ ≤ 1 - κ := by
  have hcs :
      ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ ≤ 1 :=
    real_inner_le_one_of_norm_eq_one (norm_coe_sphere x) (norm_coe_sphere m)
  have hmul :
      (-κ) * ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ ≤ (-κ) * 1 :=
    mul_le_mul_of_nonneg_left hcs (neg_nonneg.mpr hκ.le)
  linarith

private lemma le_sInf_inner_iff {n : ℕ} (c : ℝ)
    {S Sstar : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    (hS : S.Nonempty) (hSstar : Sstar.Nonempty) :
    c ≤ sInf ((fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ×
        Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        ⟪(p.1 : EuclideanSpace ℝ (Fin n)), (p.2 : EuclideanSpace ℝ (Fin n))⟫_ℝ) '' (S ×ˢ Sstar)) ↔
      ∀ x ∈ S, ∀ m ∈ Sstar,
        c ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ := by
  let f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ :=
    fun p ↦ ⟪(p.1 : EuclideanSpace ℝ (Fin n)), (p.2 : EuclideanSpace ℝ (Fin n))⟫_ℝ
  have hbdd : BddBelow (f '' (S ×ˢ Sstar)) := by
    refine ⟨-1, ?_⟩
    rintro _ ⟨⟨x, m⟩, -, rfl⟩
    have hcs := abs_real_inner_le_norm
      (x : EuclideanSpace ℝ (Fin n)) (m : EuclideanSpace ℝ (Fin n))
    rw [norm_coe_sphere x, norm_coe_sphere m, mul_one] at hcs
    exact (abs_le.mp hcs).1
  constructor
  · intro h x hx m hm
    exact h.trans (csInf_le hbdd ⟨(x, m), ⟨hx, hm⟩, rfl⟩)
  · intro h
    refine le_csInf ((hS.prod hSstar).image f) ?_
    rintro _ ⟨⟨x, m⟩, ⟨hx, hm⟩, rfl⟩
    exact h x hx m hm

/-- Equivalence for the standing separation condition `\label{2.6}` in Remark `\label{rem2.1}`(a)
(`κ < -1`): `1 / κ + ε ≤ sInf {⟪x, m⟫_ℝ | x ∈ S, m ∈ Sstar}` iff `1 / κ + ε ≤ ⟪x, m⟫_ℝ` for
all `x ∈ S` and `m ∈ Sstar`. -/
theorem inv_add_le_sInf_inner_iff {n : ℕ} {κ ε : ℝ}
    {S Sstar : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    (hS : S.Nonempty) (hSstar : Sstar.Nonempty) :
    1 / κ + ε ≤ sInf ((fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ×
        Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        ⟪(p.1 : EuclideanSpace ℝ (Fin n)), (p.2 : EuclideanSpace ℝ (Fin n))⟫_ℝ) '' (S ×ˢ Sstar)) ↔
      ∀ x ∈ S, ∀ m ∈ Sstar,
        1 / κ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ :=
  le_sInf_inner_iff (1 / κ + ε) hS hSstar

/-- Equivalence for the standing separation condition `\label{2.7}` in Remark `\label{rem2.1}`(b)
(`-1 < κ < 0`): `κ + ε ≤ sInf {⟪x, m⟫_ℝ | x ∈ S, m ∈ Sstar}` iff `κ + ε ≤ ⟪x, m⟫_ℝ` for all
`x ∈ S` and `m ∈ Sstar`. -/
theorem add_le_sInf_inner_iff {n : ℕ} {κ ε : ℝ}
    {S Sstar : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    (hS : S.Nonempty) (hSstar : Sstar.Nonempty) :
    κ + ε ≤ sInf ((fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ×
        Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        ⟪(p.1 : EuclideanSpace ℝ (Fin n)), (p.2 : EuclideanSpace ℝ (Fin n))⟫_ℝ) '' (S ×ˢ Sstar)) ↔
      ∀ x ∈ S, ∀ m ∈ Sstar,
        κ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ :=
  le_sInf_inner_iff (κ + ε) hS hSstar

/-- Remark `\label{rem2.1}`(a): when `κ < -1`, `0 < ε`, and `1 / κ + ε ≤ ⟪x, m⟫_ℝ`, there exists a
unit normal `ν` satisfying `SnellRefracts κ x m ν` with strictly positive inner products
`0 < ⟪x, ν⟫_ℝ` and `0 < ⟪m, ν⟫_ℝ`. -/
theorem exists_snellRefracts_of_inv_add_le {n : ℕ} {κ ε : ℝ} (hκ : κ < -1) (hε : 0 < ε)
    {x m : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hsep : 1 / κ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ) :
    ∃ ν : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      SnellRefracts κ x m ν ∧
        0 < ⟪(x : EuclideanSpace ℝ (Fin n)), (ν : EuclideanSpace ℝ (Fin n))⟫_ℝ ∧
        0 < ⟪(m : EuclideanSpace ℝ (Fin n)), (ν : EuclideanSpace ℝ (Fin n))⟫_ℝ := by
  have hκ₀ : κ < 0 := by linarith
  have hκ₁ : κ ≠ -1 := by linarith
  obtain ⟨ν, hsnell⟩ := (snellRefracts_iff_inner_ge_inv hκ x m).mpr (by linarith)
  have hν_eq := snellRefracts_normal_eq hκ₀ hκ₁ hsnell
  set w : EuclideanSpace ℝ (Fin n) :=
    (x : EuclideanSpace ℝ (Fin n)) - κ • (m : EuclideanSpace ℝ (Fin n))
  have hw_ne : w ≠ 0 := by
    intro h0
    have hxm : (x : EuclideanSpace ℝ (Fin n)) = κ • (m : EuclideanSpace ℝ (Fin n)) :=
      sub_eq_zero.mp h0
    have hnorm := congrArg norm hxm
    rw [norm_coe_sphere x, norm_smul, norm_coe_sphere m, mul_one, Real.norm_eq_abs,
      abs_of_neg hκ₀] at hnorm
    exact hκ₁ (by linarith)
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  have hxν_pos : 0 < ⟪(x : EuclideanSpace ℝ (Fin n)), (ν : EuclideanSpace ℝ (Fin n))⟫_ℝ := by
    rw [hν_eq, real_inner_smul_right, inner_sub_right, inner_self_coe_sphere x,
      real_inner_smul_right]
    exact mul_pos (inv_pos.mpr hw_pos) (one_sub_mul_inner_pos_of_inv_add_le hκ₀ hε hsep)
  have hmν_pos : 0 < ⟪(m : EuclideanSpace ℝ (Fin n)), (ν : EuclideanSpace ℝ (Fin n))⟫_ℝ := by
    rw [hν_eq, real_inner_smul_right, inner_sub_right, real_inner_smul_right,
      inner_self_coe_sphere m, mul_one, real_inner_comm]
    have hdiff : 0 < 1 / κ - κ := by
      have hsq : 1 < κ ^ 2 := by nlinarith
      have hdiv : 0 < (1 - κ ^ 2) / κ := div_pos_of_neg_of_neg (by linarith) hκ₀
      have hid : 1 / κ - κ = (1 - κ ^ 2) / κ := by field_simp [hκ₀.ne]
      linarith
    exact mul_pos (inv_pos.mpr hw_pos) (by linarith)
  exact ⟨ν, hsnell, hxν_pos, hmν_pos⟩

/-- Remark `\label{rem2.1}`(b): when `-1 < κ < 0`, `0 < ε`, and `κ + ε ≤ ⟪x, m⟫_ℝ`, there exists
a unit normal `ν` satisfying `SnellRefracts κ x m ν` with strictly positive inner products
`0 < ⟪x, ν⟫_ℝ` and `0 < ⟪m, ν⟫_ℝ`. -/
theorem exists_snellRefracts_of_add_le {n : ℕ} {κ ε : ℝ} (hκ₁ : -1 < κ) (hκ₂ : κ < 0)
    (hε : 0 < ε) {x m : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hsep : κ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ) :
    ∃ ν : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      SnellRefracts κ x m ν ∧
        0 < ⟪(x : EuclideanSpace ℝ (Fin n)), (ν : EuclideanSpace ℝ (Fin n))⟫_ℝ ∧
        0 < ⟪(m : EuclideanSpace ℝ (Fin n)), (ν : EuclideanSpace ℝ (Fin n))⟫_ℝ := by
  obtain ⟨ν, hsnell⟩ := (snellRefracts_iff_inner_ge hκ₁ hκ₂ x m).mpr (by linarith)
  have hν_eq := snellRefracts_normal_eq hκ₂ hκ₁.ne' hsnell
  set w : EuclideanSpace ℝ (Fin n) :=
    (x : EuclideanSpace ℝ (Fin n)) - κ • (m : EuclideanSpace ℝ (Fin n))
  have hw_ne : w ≠ 0 := by
    intro h0
    have hxm : (x : EuclideanSpace ℝ (Fin n)) = κ • (m : EuclideanSpace ℝ (Fin n)) :=
      sub_eq_zero.mp h0
    have hnorm := congrArg norm hxm
    rw [norm_coe_sphere x, norm_smul, norm_coe_sphere m, mul_one, Real.norm_eq_abs,
      abs_of_neg hκ₂] at hnorm
    exact hκ₁.ne' (by linarith)
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  have hxν_pos : 0 < ⟪(x : EuclideanSpace ℝ (Fin n)), (ν : EuclideanSpace ℝ (Fin n))⟫_ℝ := by
    rw [hν_eq, real_inner_smul_right, inner_sub_right, inner_self_coe_sphere x,
      real_inner_smul_right]
    exact mul_pos (inv_pos.mpr hw_pos) (one_sub_mul_inner_pos_of_neg_one_lt hκ₁ hκ₂ hε.le hsep)
  have hmν_pos : 0 < ⟪(m : EuclideanSpace ℝ (Fin n)), (ν : EuclideanSpace ℝ (Fin n))⟫_ℝ := by
    rw [hν_eq, real_inner_smul_right, inner_sub_right, real_inner_smul_right,
      inner_self_coe_sphere m, mul_one, real_inner_comm]
    exact mul_pos (inv_pos.mpr hw_pos) (by linarith)
  exact ⟨ν, hsnell, hxν_pos, hmν_pos⟩

/-! ### Refracted Direction Map -/

/-- The refracted direction map `κ⁻¹ • (x - refractionPhi κ ⟪x, ν⟫_ℝ • ν)` associated with
incident direction `x`, interface normal `ν`, and relative refractive index `κ`. -/
def refractDir {n : ℕ} (κ : ℝ) (x ν : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  κ⁻¹ • (x - refractionPhi κ ⟪x, ν⟫_ℝ • ν)

/-- Unfolding formula for `refractDir`. -/
theorem refractDir_def {n : ℕ} (κ : ℝ) (x ν : EuclideanSpace ℝ (Fin n)) :
    refractDir κ x ν = κ⁻¹ • (x - refractionPhi κ ⟪x, ν⟫_ℝ • ν) := rfl

/-- When `κ ≠ 0` and `SnellRefracts κ x m ν`, `refractDir κ x ν` recovers `m`. -/
theorem snellRefracts_refractDir_eq {n : ℕ} {κ : ℝ} (hκ : κ ≠ 0)
    {x m ν : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (h : SnellRefracts κ x m ν) :
    refractDir κ (x : EuclideanSpace ℝ (Fin n)) (ν : EuclideanSpace ℝ (Fin n)) =
      (m : EuclideanSpace ℝ (Fin n)) := by
  rcases h with ⟨-, -, heq⟩
  rw [refractDir_def]
  have hsub :
      (x : EuclideanSpace ℝ (Fin n)) -
          refractionPhi κ ⟪(x : EuclideanSpace ℝ (Fin n)), (ν : EuclideanSpace ℝ (Fin n))⟫_ℝ •
            (ν : EuclideanSpace ℝ (Fin n)) =
        κ • (m : EuclideanSpace ℝ (Fin n)) := by
    rw [sub_eq_iff_eq_add]
    calc
      (x : EuclideanSpace ℝ (Fin n)) =
          ((x : EuclideanSpace ℝ (Fin n)) - κ • (m : EuclideanSpace ℝ (Fin n))) +
            κ • (m : EuclideanSpace ℝ (Fin n)) := by abel
      _ = refractionPhi κ ⟪(x : EuclideanSpace ℝ (Fin n)), (ν : EuclideanSpace ℝ (Fin n))⟫_ℝ •
            (ν : EuclideanSpace ℝ (Fin n)) + κ • (m : EuclideanSpace ℝ (Fin n)) := by rw [heq]
      _ = κ • (m : EuclideanSpace ℝ (Fin n)) +
            refractionPhi κ ⟪(x : EuclideanSpace ℝ (Fin n)), (ν : EuclideanSpace ℝ (Fin n))⟫_ℝ •
              (ν : EuclideanSpace ℝ (Fin n)) := by abel
  rw [hsub, smul_smul, inv_mul_cancel₀ hκ, one_smul]

/-- For unit vectors `x` and `ν`, `κ ≠ 0`, and `1 - κ ^ 2 ≤ ⟪x, ν⟫_ℝ ^ 2`, the refracted
direction `refractDir κ x ν` has unit norm. -/
theorem norm_refractDir_eq_one {n : ℕ} {κ : ℝ} (hκ : κ ≠ 0)
    {x ν : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ = 1) (hν : ‖ν‖ = 1)
    (hsq : 1 - κ ^ 2 ≤ ⟪x, ν⟫_ℝ ^ 2) :
    ‖refractDir κ x ν‖ = 1 := by
  rw [refractDir_def, norm_smul, Real.norm_eq_abs]
  have hnorm_sq : ‖x - refractionPhi κ ⟪x, ν⟫_ℝ • ν‖ ^ 2 = κ ^ 2 := by
    rw [norm_sub_sq_real, hx, one_pow, real_inner_smul_right, norm_smul, hν, mul_one,
      Real.norm_eq_abs, sq_abs]
    have hphi := refractionPhi_sq_sub hκ hsq
    nlinarith
  have hnorm : ‖x - refractionPhi κ ⟪x, ν⟫_ℝ • ν‖ = |κ| := by
    rw [← Real.sqrt_sq (norm_nonneg _), hnorm_sq, Real.sqrt_sq_eq_abs]
  rw [hnorm, abs_inv, inv_mul_cancel₀ (abs_ne_zero.mpr hκ)]

/-- For unit sphere points `x, ν`, `κ ≠ 0`, and `1 - κ ^ 2 ≤ ⟪x, ν⟫_ℝ ^ 2`,
`refractDir κ x ν` lies on the unit sphere. -/
theorem refractDir_mem_sphere {n : ℕ} {κ : ℝ} (hκ : κ ≠ 0)
    {x ν : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hsq : 1 - κ ^ 2 ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (ν : EuclideanSpace ℝ (Fin n))⟫_ℝ ^ 2) :
    refractDir κ (x : EuclideanSpace ℝ (Fin n)) (ν : EuclideanSpace ℝ (Fin n)) ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  mem_sphere_zero_iff_norm.mpr
    (norm_refractDir_eq_one hκ (norm_coe_sphere x) (norm_coe_sphere ν) hsq)

/-- At normal incidence `x = ν` on the unit sphere with `κ < 0`, `refractDir κ x x = x`. -/
theorem refractDir_self_of_neg {n : ℕ} {κ : ℝ} (hκ : κ < 0)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ = 1) :
    refractDir κ x x = x := by
  have hxx : ⟪x, x⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hx, one_pow]
  rw [refractDir_def, hxx, refractionPhi_one, abs_of_neg hκ,
    show x - (1 + -κ) • x = κ • x by module, smul_smul, inv_mul_cancel₀ hκ.ne, one_smul]

end Papers.arxiv_2603_11092
