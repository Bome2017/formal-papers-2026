module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haokun Sui, Feida Jiang, "Far field refraction problem with loss of energy in negative
refractive index material", arXiv:2603.11092 (v1), https://arxiv.org/abs/2603.11092v1.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2603_11092.NegativeRefraction.Fresnel
public import Papers.arxiv_2603_11092.NegativeRefraction.SnellLaw
public import Papers.arxiv_2603_11092.NegativeRefraction.SphereMeasure

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Ellipsoid Refractors, Singular Sets, and Core Mappings for `-1 < κ < 0`

Formalization of the core definitions, Lipschitz regularity, uniform upper bounds, and Rademacher
nullity of primal and dual singular sets for ellipsoid refractors (`-1 < κ < 0`) in Section 4 of
Haokun Sui and Feida Jiang, *Far field refraction problem with loss of energy in negative refractive
index material* (`arXiv:2603.11092v1`).

## Main declarations

* **Core definitions**: `ellipsoidRadius`, `semiEllipsoid`, `IsSupportingEllipsoid`,
  `IsEllipsoidRefractor`, `ellipsoidRefractorMap`, `ellipsoidTraceMap`, `ellipsoidSingularSet`,
  `ellipsoidDualSingularSet`, `ellipsoidNormal`, `ellipsoidDirAt`, `ellipsoidFresnelReflect`,
  `ellipsoidFresnelTransmit`, `ellipsoidRefractorMeasureVal`, `IsEllipsoidWeakSolution`.
* **Supporting ellipsoid & Snell-law bridges**: `supporting_ellipsoid_pos`,
  `supporting_ellipsoid_b_eq`, `supporting_ellipsoid_b_unique`, `supporting_ellipsoid_b_bounds`,
  `snellRefracts_ellipsoidNormal`, `norm_sub_mul_inner_eq_of_eq_ellipsoidRadius`,
  `mem_semiEllipsoid_iff_eq`, `ellipsoidFresnelReflect_snell_eq`.
* **Lipschitz regularity, singular-set nullity, and bounds**:
  `lipschitzOnWith_ellipsoidRefractor_of_le`, `lipschitzOnWith_of_isEllipsoidRefractor`,
  `ae_differentiableAt_radialHomog_of_isEllipsoidRefractor`,
  `not_differentiableAt_radialHomog_of_mem_ellipsoidSingularSet`,
  `sphereMeasure_ellipsoidSingularSet_eq_zero`,
  `sphereMeasure_ellipsoidDualSingularSet_eq_zero`, `sup_le_of_isEllipsoidRefractor`,
  `sSup_le_of_isEllipsoidRefractor`.

## Source correspondence

`manuscript.tex` (`arXiv:2603.11092v1`):
`\label{def4.1}`–`\label{def4.4}` (`(4.1)`–`(4.2)`, `(4.6)`–`(4.7)`),
`\label{lem4.1}`–`\label{lem4.2}`, `\label{rem4.1}`–`\label{rem4.2}`.

## Source notes

None.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace NNReal Pointwise Topology

noncomputable section

namespace Papers.arxiv_2603_11092

/-! ### Helper Bounds on the Ellipsoid Denominator -/

private lemma norm_coe_unitSphere {n : ℕ} (u : UnitSphere n) :
    ‖(u : EuclideanSpace ℝ (Fin n))‖ = 1 :=
  mem_sphere_zero_iff_norm.mp u.prop

private lemma inner_unitSphere_le_one {n : ℕ} (u v : UnitSphere n) :
    ⟪(u : EuclideanSpace ℝ (Fin n)), (v : EuclideanSpace ℝ (Fin n))⟫_ℝ ≤ 1 :=
  real_inner_le_one_of_norm_eq_one (norm_coe_unitSphere u) (norm_coe_unitSphere v)

private lemma neg_one_le_inner_unitSphere {n : ℕ} (u v : UnitSphere n) :
    -1 ≤ ⟪(u : EuclideanSpace ℝ (Fin n)), (v : EuclideanSpace ℝ (Fin n))⟫_ℝ := by
  have hcs := abs_real_inner_le_norm (u : EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n))
  rw [norm_coe_unitSphere u, norm_coe_unitSphere v, mul_one] at hcs
  exact (abs_le.mp hcs).1

/-- For `-1 < κ < 0` and unit vectors `m, x`, `1 + κ ≤ 1 - κ * ⟪m, x⟫_ℝ`. -/
theorem one_add_le_one_sub_mul_inner {n : ℕ} {κ : ℝ} (hκ₂ : κ < 0) (m x : UnitSphere n) :
    1 + κ ≤ 1 - κ * ⟪(m : EuclideanSpace ℝ (Fin n)), (x : EuclideanSpace ℝ (Fin n))⟫_ℝ := by
  have hmul : (-κ) * (-1) ≤ (-κ) *
      ⟪(m : EuclideanSpace ℝ (Fin n)), (x : EuclideanSpace ℝ (Fin n))⟫_ℝ :=
    mul_le_mul_of_nonneg_left (neg_one_le_inner_unitSphere m x) (neg_nonneg.mpr hκ₂.le)
  linarith

/-- For `-1 < κ < 0` and unit vectors `m, x`, `0 < 1 - κ * ⟪m, x⟫_ℝ`. -/
theorem one_sub_mul_inner_pos_of_neg_one_lt_unit {n : ℕ} {κ : ℝ} (hκ₁ : -1 < κ) (hκ₂ : κ < 0)
    (m x : UnitSphere n) :
    0 < 1 - κ * ⟪(m : EuclideanSpace ℝ (Fin n)), (x : EuclideanSpace ℝ (Fin n))⟫_ℝ := by
  linarith [one_add_le_one_sub_mul_inner hκ₂ m x]

/-! ### Core Definitions and API -/

/-- Radial function `b / (1 - κ * ⟪m, x⟫_ℝ)` of a semi-ellipsoid with focus `0`, refracted
direction `m`, parameter `b`, and relative refractive index `κ`. -/
def ellipsoidRadius {n : ℕ} (κ : ℝ) (m : UnitSphere n) (b : ℝ) (x : UnitSphere n) : ℝ :=
  b / (1 - κ * ⟪(m : EuclideanSpace ℝ (Fin n)), (x : EuclideanSpace ℝ (Fin n))⟫_ℝ)

theorem ellipsoidRadius_def {n : ℕ} (κ : ℝ) (m : UnitSphere n) (b : ℝ) (x : UnitSphere n) :
    ellipsoidRadius κ m b x =
      b / (1 - κ * ⟪(m : EuclideanSpace ℝ (Fin n)), (x : EuclideanSpace ℝ (Fin n))⟫_ℝ) := rfl

@[simp] theorem ellipsoidRadius_smul {n : ℕ} (κ : ℝ) (m : UnitSphere n) (c b : ℝ)
    (x : UnitSphere n) : ellipsoidRadius κ m (c * b) x = c * ellipsoidRadius κ m b x := by
  simp only [ellipsoidRadius_def, mul_div_assoc]

/-- Positivity of `ellipsoidRadius` when `-1 < κ < 0` and `0 < b`. -/
theorem ellipsoidRadius_pos {n : ℕ} {κ : ℝ} (hκ₁ : -1 < κ) (hκ₂ : κ < 0) (m : UnitSphere n)
    {b : ℝ} (hb : 0 < b) (x : UnitSphere n) : 0 < ellipsoidRadius κ m b x :=
  div_pos hb (one_sub_mul_inner_pos_of_neg_one_lt_unit hκ₁ hκ₂ m x)

/-- Continuity of `x ↦ ellipsoidRadius κ m b x` on `UnitSphere n` when `-1 < κ < 0`. -/
theorem continuous_ellipsoidRadius {n : ℕ} {κ : ℝ} (hκ₁ : -1 < κ) (hκ₂ : κ < 0)
    (m : UnitSphere n) (b : ℝ) : Continuous (ellipsoidRadius κ m b) :=
  Continuous.div continuous_const
    (continuous_const.sub (continuous_const.mul (continuous_const.inner continuous_subtype_val)))
    fun x ↦ (one_sub_mul_inner_pos_of_neg_one_lt_unit hκ₁ hκ₂ m x).ne'

/-- Semi-ellipsoid `E(m, b)` in `EuclideanSpace ℝ (Fin n)`. -/
def semiEllipsoid {n : ℕ} (κ : ℝ) (m : UnitSphere n) (b : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {z | z ≠ 0 ∧ ‖z‖ - κ * ⟪(m : EuclideanSpace ℝ (Fin n)), z⟫_ℝ = b ∧
    κ ≤ ⟪‖z‖⁻¹ • z, (m : EuclideanSpace ℝ (Fin n))⟫_ℝ}

theorem semiEllipsoid_def {n : ℕ} (κ : ℝ) (m : UnitSphere n) (b : ℝ) :
    semiEllipsoid κ m b = {z | z ≠ 0 ∧ ‖z‖ - κ * ⟪(m : EuclideanSpace ℝ (Fin n)), z⟫_ℝ = b ∧
      κ ≤ ⟪‖z‖⁻¹ • z, (m : EuclideanSpace ℝ (Fin n))⟫_ℝ} := rfl

@[simp] theorem mem_semiEllipsoid_iff {n : ℕ} {κ : ℝ} {m : UnitSphere n} {b : ℝ}
    {z : EuclideanSpace ℝ (Fin n)} :
    z ∈ semiEllipsoid κ m b ↔ z ≠ 0 ∧ ‖z‖ - κ * ⟪(m : EuclideanSpace ℝ (Fin n)), z⟫_ℝ = b ∧
      κ ≤ ⟪‖z‖⁻¹ • z, (m : EuclideanSpace ℝ (Fin n))⟫_ℝ := Iff.rfl

/-- Polar-to-Cartesian equivalence characterizing nonzero points `y ∈ semiEllipsoid κ m b`
(`0 < b`) via `‖y‖ = ellipsoidRadius κ m b ⟨‖y‖⁻¹ • y, ...⟩` and the cone condition. -/
theorem mem_semiEllipsoid_iff_eq {n : ℕ} {κ : ℝ} {m : UnitSphere n} {b : ℝ} (hb : 0 < b)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0) :
    y ∈ semiEllipsoid κ m b ↔
      ‖y‖ = ellipsoidRadius κ m b ⟨‖y‖⁻¹ • y, mem_sphere_zero_iff_norm.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hy)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)])⟩ ∧
      κ ≤ ⟪‖y‖⁻¹ • y, (m : EuclideanSpace ℝ (Fin n))⟫_ℝ := by
  let x : UnitSphere n := ⟨‖y‖⁻¹ • y, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hy)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)])⟩
  have hy_norm_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hy_eq : ‖y‖ • (x : EuclideanSpace ℝ (Fin n)) = y := by
    change ‖y‖ • (‖y‖⁻¹ • y) = y
    rw [smul_smul, mul_inv_cancel₀ hy_norm_pos.ne', one_smul]
  have hprod : ‖y‖ - κ * ⟪(m : EuclideanSpace ℝ (Fin n)), y⟫_ℝ =
      ‖y‖ * (1 - κ * ⟪(m : EuclideanSpace ℝ (Fin n)), (x : EuclideanSpace ℝ (Fin n))⟫_ℝ) := by
    calc
      ‖y‖ - κ * ⟪(m : EuclideanSpace ℝ (Fin n)), y⟫_ℝ
          = ‖y‖ - κ * ⟪(m : EuclideanSpace ℝ (Fin n)), ‖y‖ • (x : EuclideanSpace ℝ (Fin n))⟫_ℝ := by
              rw [hy_eq]
      _ = ‖y‖ * (1 - κ * ⟪(m : EuclideanSpace ℝ (Fin n)), (x : EuclideanSpace ℝ (Fin n))⟫_ℝ) := by
              rw [real_inner_smul_right]
              ring
  rw [mem_semiEllipsoid_iff]
  refine ⟨fun ⟨_, heq, hcone⟩ ↦ ⟨?_, hcone⟩, fun ⟨hr, hcone⟩ ↦ ⟨hy, ?_, hcone⟩⟩
  · rw [hprod] at heq
    have hden : 1 - κ * ⟪(m : EuclideanSpace ℝ (Fin n)), (x : EuclideanSpace ℝ (Fin n))⟫_ℝ ≠ 0 :=
      right_ne_zero_of_mul (heq ▸ hb.ne')
    rw [ellipsoidRadius_def, eq_div_iff hden]
    exact heq
  · rw [ellipsoidRadius_def] at hr
    have hden : 1 - κ * ⟪(m : EuclideanSpace ℝ (Fin n)), (x : EuclideanSpace ℝ (Fin n))⟫_ℝ ≠ 0 := by
      intro hd
      rw [hd, div_zero] at hr
      exact hy_norm_pos.ne' hr
    rw [hprod]
    exact (eq_div_iff hden).mp hr

/-- Supporting semi-ellipsoid relation: `(m, b)` (`0 < b`) supports `ρ` on `S` at `x₀`. -/
def IsSupportingEllipsoid {n : ℕ} (κ : ℝ) (S : Set (UnitSphere n))
    (ρ : UnitSphere n → ℝ) (x₀ m : UnitSphere n) (b : ℝ) : Prop :=
  0 < b ∧ ρ x₀ = ellipsoidRadius κ m b x₀ ∧ ∀ x ∈ S, ρ x ≤ ellipsoidRadius κ m b x

@[simp] theorem isSupportingEllipsoid_iff {n : ℕ} (κ : ℝ) (S : Set (UnitSphere n))
    (ρ : UnitSphere n → ℝ) (x₀ m : UnitSphere n) (b : ℝ) :
    IsSupportingEllipsoid κ S ρ x₀ m b ↔
      0 < b ∧ ρ x₀ = ellipsoidRadius κ m b x₀ ∧ ∀ x ∈ S, ρ x ≤ ellipsoidRadius κ m b x :=
  Iff.rfl

/-- Scaling equivalence for `IsSupportingEllipsoid` when `0 < c`. -/
theorem isSupportingEllipsoid_smul {n : ℕ} {κ : ℝ} {S : Set (UnitSphere n)}
    {ρ : UnitSphere n → ℝ} {x₀ m : UnitSphere n} {b c : ℝ} (hc : 0 < c) :
    IsSupportingEllipsoid κ S (c • ρ) x₀ m (c * b) ↔ IsSupportingEllipsoid κ S ρ x₀ m b := by
  simp only [isSupportingEllipsoid_iff, Pi.smul_apply, smul_eq_mul, ellipsoidRadius_smul]
  exact ⟨fun ⟨hcb, heq, hle⟩ ↦ ⟨pos_of_mul_pos_right hcb hc.le, mul_left_cancel₀ hc.ne' heq,
      fun x hx ↦ le_of_mul_le_mul_left (hle x hx) hc⟩,
    fun ⟨hb, heq, hle⟩ ↦ ⟨mul_pos hc hb, congrArg (c * ·) heq,
      fun x hx ↦ mul_le_mul_of_nonneg_left (hle x hx) hc.le⟩⟩

/-- Positivity of `ρ x₀` at a supported point when `-1 < κ < 0`. -/
theorem supporting_ellipsoid_pos {n : ℕ} {κ : ℝ} (hκ₁ : -1 < κ) (hκ₂ : κ < 0)
    {S : Set (UnitSphere n)} {ρ : UnitSphere n → ℝ} {x₀ m : UnitSphere n} {b : ℝ}
    (h : IsSupportingEllipsoid κ S ρ x₀ m b) : 0 < ρ x₀ :=
  h.2.1 ▸ ellipsoidRadius_pos hκ₁ hκ₂ m h.1 x₀

/-- Exact formula `b = ρ x₀ * (1 - κ * ⟪m, x₀⟫_ℝ)` for the parameter `b`. -/
theorem supporting_ellipsoid_b_eq {n : ℕ} {κ : ℝ} (hκ₁ : -1 < κ) (hκ₂ : κ < 0)
    {S : Set (UnitSphere n)} {ρ : UnitSphere n → ℝ} {x₀ m : UnitSphere n} {b : ℝ}
    (h : IsSupportingEllipsoid κ S ρ x₀ m b) :
    b = ρ x₀ *
      (1 - κ * ⟪(m : EuclideanSpace ℝ (Fin n)), (x₀ : EuclideanSpace ℝ (Fin n))⟫_ℝ) := by
  rw [h.2.1, ellipsoidRadius_def,
    div_mul_cancel₀ _ (one_sub_mul_inner_pos_of_neg_one_lt_unit hκ₁ hκ₂ m x₀).ne']

/-- Uniqueness of the parameter `b` for a fixed supporting direction `m`. -/
theorem supporting_ellipsoid_b_unique {n : ℕ} {κ : ℝ} (hκ₁ : -1 < κ) (hκ₂ : κ < 0)
    {S : Set (UnitSphere n)} {ρ : UnitSphere n → ℝ} {x₀ m : UnitSphere n} {b₁ b₂ : ℝ}
    (h₁ : IsSupportingEllipsoid κ S ρ x₀ m b₁) (h₂ : IsSupportingEllipsoid κ S ρ x₀ m b₂) :
    b₁ = b₂ :=
  (supporting_ellipsoid_b_eq hκ₁ hκ₂ h₁).trans (supporting_ellipsoid_b_eq hκ₁ hκ₂ h₂).symm

/-- Sharp bounds `a₁ * (1 - κ ^ 2) ≤ b ≤ a₂ * (1 - κ)` on `b` under `κ ≤ ⟪x₀, m⟫_ℝ`. -/
theorem supporting_ellipsoid_b_bounds {n : ℕ} {κ : ℝ} (hκ₁ : -1 < κ) (hκ₂ : κ < 0)
    {S : Set (UnitSphere n)} {ρ : UnitSphere n → ℝ} {x₀ m : UnitSphere n} {b a₁ a₂ : ℝ}
    (ha₁ : 0 < a₁) (hbounds : ∀ x ∈ S, a₁ ≤ ρ x ∧ ρ x ≤ a₂) (hx₀ : x₀ ∈ S)
    (hm : κ ≤ ⟪(x₀ : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    (h : IsSupportingEllipsoid κ S ρ x₀ m b) : a₁ * (1 - κ ^ 2) ≤ b ∧ b ≤ a₂ * (1 - κ) := by
  have hden_lo : 1 - κ ^ 2 ≤ 1 - κ * ⟪(m : EuclideanSpace ℝ (Fin n)),
      (x₀ : EuclideanSpace ℝ (Fin n))⟫_ℝ :=
    real_inner_comm (m : EuclideanSpace ℝ (Fin n)) (x₀ : EuclideanSpace ℝ (Fin n)) ▸
      one_sub_mul_inner_ge_sub_sq hκ₂ le_rfl (by simpa using hm)
  have hsq_pos : 0 < 1 - κ ^ 2 := by nlinarith
  obtain ⟨hlo, hhi⟩ := hbounds x₀ hx₀
  rw [supporting_ellipsoid_b_eq hκ₁ hκ₂ h]
  exact ⟨mul_le_mul hlo hden_lo hsq_pos.le (supporting_ellipsoid_pos hκ₁ hκ₂ h).le,
    mul_le_mul hhi (one_sub_mul_inner_le hκ₂ m x₀) (le_trans hsq_pos.le hden_lo)
      (ha₁.le.trans (hlo.trans hhi))⟩

/-- An ellipsoid refractor from `S` to `Sstar` for `-1 < κ < 0`: a function `ρ` continuous on `S`
supported at every `x₀ ∈ S` by a semi-ellipsoid with direction `m ∈ Sstar`. -/
def IsEllipsoidRefractor {n : ℕ} (κ : ℝ) (S Sstar : Set (UnitSphere n))
    (ρ : UnitSphere n → ℝ) : Prop :=
  ContinuousOn ρ S ∧ ∀ x₀ ∈ S, ∃ m ∈ Sstar, ∃ b, IsSupportingEllipsoid κ S ρ x₀ m b

@[simp] theorem isEllipsoidRefractor_iff {n : ℕ} (κ : ℝ) (S Sstar : Set (UnitSphere n))
    (ρ : UnitSphere n → ℝ) :
    IsEllipsoidRefractor κ S Sstar ρ ↔
      ContinuousOn ρ S ∧ ∀ x₀ ∈ S, ∃ m ∈ Sstar, ∃ b, IsSupportingEllipsoid κ S ρ x₀ m b :=
  Iff.rfl

/-- Positive scaling preserves `IsEllipsoidRefractor`. -/
theorem isEllipsoidRefractor_smul {n : ℕ} {κ : ℝ} {S Sstar : Set (UnitSphere n)}
    {ρ : UnitSphere n → ℝ} {c : ℝ} (hc : 0 < c) :
    IsEllipsoidRefractor κ S Sstar (c • ρ) ↔ IsEllipsoidRefractor κ S Sstar ρ := by
  simp only [isEllipsoidRefractor_iff]
  refine ⟨fun ⟨hcont, hsupp⟩ ↦ ?_, fun ⟨hcont, hsupp⟩ ↦
    ⟨continuousOn_const.mul hcont, fun x₀ hx₀ ↦
      let ⟨m, hm, b, hb⟩ := hsupp x₀ hx₀
      ⟨m, hm, c * b, (isSupportingEllipsoid_smul hc).mpr hb⟩⟩⟩
  have heq : ρ = fun x ↦ c⁻¹ * (c • ρ) x := by ext x; simp [inv_mul_cancel_left₀ hc.ne']
  refine ⟨heq ▸ continuousOn_const.mul hcont, fun x₀ hx₀ ↦ ?_⟩
  obtain ⟨m, hm, b, hb⟩ := hsupp x₀ hx₀
  have heq' : ρ = c⁻¹ • (c • ρ) := heq
  exact ⟨m, hm, c⁻¹ * b, heq' ▸ (isSupportingEllipsoid_smul (inv_pos.mpr hc)).mpr hb⟩

/-- Every ellipsoid refractor for `-1 < κ < 0` is strictly positive on `S`. -/
theorem isEllipsoidRefractor_pos {n : ℕ} {κ : ℝ} (hκ₁ : -1 < κ) (hκ₂ : κ < 0)
    {S Sstar : Set (UnitSphere n)} {ρ : UnitSphere n → ℝ} (hρ : IsEllipsoidRefractor κ S Sstar ρ)
    {x : UnitSphere n} (hx : x ∈ S) : 0 < ρ x := by
  obtain ⟨_, _, _, hb⟩ := hρ.2 x hx
  exact supporting_ellipsoid_pos hκ₁ hκ₂ hb

/-- The refractor mapping `N_Γ(x₀)` of supporting directions `m ∈ Sstar` at `x₀`. -/
def ellipsoidRefractorMap {n : ℕ} (κ : ℝ) (S Sstar : Set (UnitSphere n))
    (ρ : UnitSphere n → ℝ) (x₀ : UnitSphere n) : Set (UnitSphere n) :=
  {m ∈ Sstar | ∃ b, IsSupportingEllipsoid κ S ρ x₀ m b}

theorem ellipsoidRefractorMap_def {n : ℕ} (κ : ℝ) (S Sstar : Set (UnitSphere n))
    (ρ : UnitSphere n → ℝ) (x₀ : UnitSphere n) :
    ellipsoidRefractorMap κ S Sstar ρ x₀ =
      {m ∈ Sstar | ∃ b, IsSupportingEllipsoid κ S ρ x₀ m b} := rfl

@[simp] theorem mem_ellipsoidRefractorMap_iff {n : ℕ} {κ : ℝ} {S Sstar : Set (UnitSphere n)}
    {ρ : UnitSphere n → ℝ} {x₀ m : UnitSphere n} :
    m ∈ ellipsoidRefractorMap κ S Sstar ρ x₀ ↔
      m ∈ Sstar ∧ ∃ b, IsSupportingEllipsoid κ S ρ x₀ m b := Iff.rfl

theorem ellipsoidRefractorMap_nonempty {n : ℕ} {κ : ℝ} {S Sstar : Set (UnitSphere n)}
    {ρ : UnitSphere n → ℝ} (hρ : IsEllipsoidRefractor κ S Sstar ρ) {x₀ : UnitSphere n}
    (hx₀ : x₀ ∈ S) : (ellipsoidRefractorMap κ S Sstar ρ x₀).Nonempty := by
  obtain ⟨m, hm, b, hb⟩ := hρ.2 x₀ hx₀; exact ⟨m, hm, b, hb⟩

@[simp] theorem ellipsoidRefractorMap_smul {n : ℕ} {κ : ℝ} (S Sstar : Set (UnitSphere n))
    (ρ : UnitSphere n → ℝ) {c : ℝ} (hc : 0 < c) (x₀ : UnitSphere n) :
    ellipsoidRefractorMap κ S Sstar (c • ρ) x₀ = ellipsoidRefractorMap κ S Sstar ρ x₀ := by
  ext m; simp only [mem_ellipsoidRefractorMap_iff, and_congr_right_iff]; intro _
  refine ⟨fun ⟨b, hb⟩ ↦ ?_, fun ⟨b, hb⟩ ↦ ⟨c * b, (isSupportingEllipsoid_smul hc).mpr hb⟩⟩
  have heq : ρ = c⁻¹ • (c • ρ) := by ext x; simp [inv_mul_cancel_left₀ hc.ne']
  exact ⟨c⁻¹ * b, heq ▸ (isSupportingEllipsoid_smul (inv_pos.mpr hc)).mpr hb⟩

/-- The trace mapping `T_Γ(F) = {x ∈ S | ∃ m ∈ F, m ∈ ellipsoidRefractorMap κ S Sstar ρ x}`. -/
def ellipsoidTraceMap {n : ℕ} (κ : ℝ) (S Sstar : Set (UnitSphere n))
    (ρ : UnitSphere n → ℝ) (F : Set (UnitSphere n)) : Set (UnitSphere n) :=
  {x ∈ S | ∃ m ∈ F, m ∈ ellipsoidRefractorMap κ S Sstar ρ x}

theorem ellipsoidTraceMap_def {n : ℕ} (κ : ℝ) (S Sstar : Set (UnitSphere n))
    (ρ : UnitSphere n → ℝ) (F : Set (UnitSphere n)) :
    ellipsoidTraceMap κ S Sstar ρ F =
      {x ∈ S | ∃ m ∈ F, m ∈ ellipsoidRefractorMap κ S Sstar ρ x} := rfl

@[simp] theorem mem_ellipsoidTraceMap_iff {n : ℕ} {κ : ℝ} {S Sstar : Set (UnitSphere n)}
    {ρ : UnitSphere n → ℝ} {F : Set (UnitSphere n)} {x : UnitSphere n} :
    x ∈ ellipsoidTraceMap κ S Sstar ρ F ↔
      x ∈ S ∧ ∃ m ∈ F, m ∈ ellipsoidRefractorMap κ S Sstar ρ x := Iff.rfl

theorem ellipsoidTraceMap_subset {n : ℕ} (κ : ℝ) (S Sstar : Set (UnitSphere n))
    (ρ : UnitSphere n → ℝ) (F : Set (UnitSphere n)) :
    ellipsoidTraceMap κ S Sstar ρ F ⊆ S := fun _ hx ↦ hx.1

@[simp] theorem ellipsoidTraceMap_empty {n : ℕ} (κ : ℝ) (S Sstar : Set (UnitSphere n))
    (ρ : UnitSphere n → ℝ) : ellipsoidTraceMap κ S Sstar ρ ∅ = ∅ := by ext x; simp

theorem ellipsoidTraceMap_iUnion {n : ℕ} {ι : Sort*} (κ : ℝ) (S Sstar : Set (UnitSphere n))
    (ρ : UnitSphere n → ℝ) (F : ι → Set (UnitSphere n)) :
    ellipsoidTraceMap κ S Sstar ρ (⋃ i, F i) = ⋃ i, ellipsoidTraceMap κ S Sstar ρ (F i) := by
  ext x; simp only [mem_ellipsoidTraceMap_iff, Set.mem_iUnion]
  exact ⟨fun ⟨hx, m, ⟨i, hm⟩, hN⟩ ↦ ⟨i, hx, m, hm, hN⟩,
    fun ⟨i, hx, m, hm, hN⟩ ↦ ⟨hx, m, ⟨i, hm⟩, hN⟩⟩

theorem ellipsoidTraceMap_inter_target {n : ℕ} (κ : ℝ) (S Sstar : Set (UnitSphere n))
    (ρ : UnitSphere n → ℝ) (F : Set (UnitSphere n)) :
    ellipsoidTraceMap κ S Sstar ρ (F ∩ Sstar) = ellipsoidTraceMap κ S Sstar ρ F := by
  ext x; simp only [mem_ellipsoidTraceMap_iff, Set.mem_inter_iff]
  exact ⟨fun ⟨hx, m, ⟨hmF, _⟩, hN⟩ ↦ ⟨hx, m, hmF, hN⟩,
    fun ⟨hx, m, hmF, hN⟩ ↦ ⟨hx, m, ⟨hmF, hN.1⟩, hN⟩⟩

@[simp] theorem ellipsoidTraceMap_smul {n : ℕ} {κ : ℝ} (S Sstar : Set (UnitSphere n))
    (ρ : UnitSphere n → ℝ) {c : ℝ} (hc : 0 < c) (F : Set (UnitSphere n)) :
    ellipsoidTraceMap κ S Sstar (c • ρ) F = ellipsoidTraceMap κ S Sstar ρ F := by
  ext x; simp [ellipsoidRefractorMap_smul S Sstar ρ hc]

/-- Singular set of `ρ`: points `x ∈ S` admitting at least two distinct supporting directions. -/
def ellipsoidSingularSet {n : ℕ} (κ : ℝ) (S Sstar : Set (UnitSphere n))
    (ρ : UnitSphere n → ℝ) : Set (UnitSphere n) :=
  {x ∈ S | ∃ m₁ ∈ ellipsoidRefractorMap κ S Sstar ρ x,
    ∃ m₂ ∈ ellipsoidRefractorMap κ S Sstar ρ x, m₁ ≠ m₂}

theorem ellipsoidSingularSet_def {n : ℕ} (κ : ℝ) (S Sstar : Set (UnitSphere n))
    (ρ : UnitSphere n → ℝ) :
    ellipsoidSingularSet κ S Sstar ρ =
      {x ∈ S | ∃ m₁ ∈ ellipsoidRefractorMap κ S Sstar ρ x,
        ∃ m₂ ∈ ellipsoidRefractorMap κ S Sstar ρ x, m₁ ≠ m₂} := rfl

@[simp] theorem mem_ellipsoidSingularSet_iff {n : ℕ} {κ : ℝ} {S Sstar : Set (UnitSphere n)}
    {ρ : UnitSphere n → ℝ} {x : UnitSphere n} :
    x ∈ ellipsoidSingularSet κ S Sstar ρ ↔
      x ∈ S ∧ ∃ m₁ ∈ ellipsoidRefractorMap κ S Sstar ρ x,
        ∃ m₂ ∈ ellipsoidRefractorMap κ S Sstar ρ x, m₁ ≠ m₂ := Iff.rfl

theorem ellipsoidTraceMap_inter_sdiff_subset_singularSet {n : ℕ} (κ : ℝ)
    (S Sstar : Set (UnitSphere n)) (ρ : UnitSphere n → ℝ) {F₁ F₂ : Set (UnitSphere n)}
    (hdisj : Disjoint F₁ F₂) :
    ellipsoidTraceMap κ S Sstar ρ F₁ ∩ ellipsoidTraceMap κ S Sstar ρ F₂ ⊆
      ellipsoidSingularSet κ S Sstar ρ := by
  rintro x ⟨⟨hx, m₁, hm₁F, hm₁N⟩, ⟨_, m₂, hm₂F, hm₂N⟩⟩
  refine ⟨hx, m₁, hm₁N, m₂, hm₂N, fun h_eq ↦ ?_⟩
  subst h_eq; exact Set.disjoint_left.mp hdisj hm₁F hm₂F

@[simp] theorem ellipsoidSingularSet_smul {n : ℕ} {κ : ℝ} (S Sstar : Set (UnitSphere n))
    (ρ : UnitSphere n → ℝ) {c : ℝ} (hc : 0 < c) :
    ellipsoidSingularSet κ S Sstar (c • ρ) = ellipsoidSingularSet κ S Sstar ρ := by
  ext x; simp [ellipsoidRefractorMap_smul S Sstar ρ hc]

/-- Dual singular set of `ρ`: target directions `m ∈ Sstar` supported by at least two distinct
incident rays in `S`. -/
def ellipsoidDualSingularSet {n : ℕ} (κ : ℝ) (S Sstar : Set (UnitSphere n))
    (ρ : UnitSphere n → ℝ) : Set (UnitSphere n) :=
  {m ∈ Sstar | ∃ x₁ ∈ S, ∃ x₂ ∈ S, x₁ ≠ x₂ ∧
    m ∈ ellipsoidRefractorMap κ S Sstar ρ x₁ ∧ m ∈ ellipsoidRefractorMap κ S Sstar ρ x₂}

theorem ellipsoidDualSingularSet_def {n : ℕ} (κ : ℝ) (S Sstar : Set (UnitSphere n))
    (ρ : UnitSphere n → ℝ) :
    ellipsoidDualSingularSet κ S Sstar ρ =
      {m ∈ Sstar | ∃ x₁ ∈ S, ∃ x₂ ∈ S, x₁ ≠ x₂ ∧
        m ∈ ellipsoidRefractorMap κ S Sstar ρ x₁ ∧ m ∈ ellipsoidRefractorMap κ S Sstar ρ x₂} := rfl

@[simp] theorem mem_ellipsoidDualSingularSet_iff {n : ℕ} {κ : ℝ} {S Sstar : Set (UnitSphere n)}
    {ρ : UnitSphere n → ℝ} {m : UnitSphere n} :
    m ∈ ellipsoidDualSingularSet κ S Sstar ρ ↔
      m ∈ Sstar ∧ ∃ x₁ ∈ S, ∃ x₂ ∈ S, x₁ ≠ x₂ ∧
        m ∈ ellipsoidRefractorMap κ S Sstar ρ x₁ ∧ m ∈ ellipsoidRefractorMap κ S Sstar ρ x₂ :=
  Iff.rfl

@[simp] theorem ellipsoidDualSingularSet_smul {n : ℕ} {κ : ℝ} (S Sstar : Set (UnitSphere n))
    (ρ : UnitSphere n → ℝ) {c : ℝ} (hc : 0 < c) :
    ellipsoidDualSingularSet κ S Sstar (c • ρ) = ellipsoidDualSingularSet κ S Sstar ρ := by
  ext m; simp [ellipsoidRefractorMap_smul S Sstar ρ hc]

/-- Normal vector `‖z‖⁻¹ • z - κ • m` to the semi-ellipsoid `E(m, b)` at `z`. -/
def ellipsoidNormal {n : ℕ} (κ : ℝ) (m : UnitSphere n)
    (z : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  ‖z‖⁻¹ • z - κ • (m : EuclideanSpace ℝ (Fin n))

theorem ellipsoidNormal_def {n : ℕ} (κ : ℝ) (m : UnitSphere n) (z : EuclideanSpace ℝ (Fin n)) :
    ellipsoidNormal κ m z = ‖z‖⁻¹ • z - κ • (m : EuclideanSpace ℝ (Fin n)) := rfl

/-- For `κ < 0`, `κ ≠ -1`, and `z ≠ 0`, `ellipsoidNormal κ m z` is nonzero. -/
theorem ellipsoidNormal_ne_zero {n : ℕ} {κ : ℝ} (hκ₀ : κ < 0) (hκ₁ : κ ≠ -1)
    (m : UnitSphere n) {z : EuclideanSpace ℝ (Fin n)} (hz : z ≠ 0) :
    ellipsoidNormal κ m z ≠ 0 := by
  intro h0; rw [ellipsoidNormal_def, sub_eq_zero] at h0
  have hnorm := congrArg norm h0; have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hz_pos),
    inv_mul_cancel₀ hz_pos.ne', norm_smul, Real.norm_eq_abs, abs_of_neg hκ₀,
    norm_coe_unitSphere, mul_one] at hnorm
  exact hκ₁ (by linarith)

/-- On `UnitSphere n`, normalizing `ellipsoidNormal κ m x` yields a unit normal witnessing
`SnellRefracts κ x m ν` whenever `-1 < κ < 0` and `κ ≤ ⟪x, m⟫_ℝ`. -/
theorem snellRefracts_ellipsoidNormal {n : ℕ} {κ : ℝ} (hκ₁ : -1 < κ) (hκ₂ : κ < 0)
    {x m : UnitSphere n}
    (hm : κ ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ) :
    SnellRefracts κ x m ⟨‖ellipsoidNormal κ m (x : EuclideanSpace ℝ (Fin n))‖⁻¹ •
        ellipsoidNormal κ m (x : EuclideanSpace ℝ (Fin n)), mem_sphere_zero_iff_norm.mpr (by
          have hpos : 0 < ‖ellipsoidNormal κ m (x : EuclideanSpace ℝ (Fin n))‖ :=
            norm_pos_iff.mpr
              (ellipsoidNormal_ne_zero hκ₂ hκ₁.ne' m (ne_zero_of_mem_unit_sphere x))
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
            inv_mul_cancel₀ hpos.ne'])⟩ := by
  obtain ⟨ν, hν⟩ := (snellRefracts_iff_inner_ge hκ₁ hκ₂ x m).mpr hm
  have hν_eq : (ν : EuclideanSpace ℝ (Fin n)) =
      ‖ellipsoidNormal κ m (x : EuclideanSpace ℝ (Fin n))‖⁻¹ •
        ellipsoidNormal κ m (x : EuclideanSpace ℝ (Fin n)) := by
    simpa [ellipsoidNormal_def, norm_coe_unitSphere] using
      snellRefracts_normal_eq hκ₂ hκ₁.ne' hν
  convert hν using 1; exact Subtype.ext hν_eq.symm

/-- Polar-to-Cartesian equivalence for semi-ellipsoid points. -/
theorem norm_sub_mul_inner_eq_of_eq_ellipsoidRadius {n : ℕ} {κ : ℝ} (hκ₁ : -1 < κ) (hκ₂ : κ < 0)
    {m x : UnitSphere n} {b : ℝ} (hb : 0 < b) {z : EuclideanSpace ℝ (Fin n)}
    (hz : z = ellipsoidRadius κ m b x • (x : EuclideanSpace ℝ (Fin n))) :
    z ≠ 0 ∧ ‖z‖ - κ * ⟪(m : EuclideanSpace ℝ (Fin n)), z⟫_ℝ = b := by
  have hr_pos : 0 < ellipsoidRadius κ m b x := ellipsoidRadius_pos hκ₁ hκ₂ m hb x
  refine ⟨hz ▸ smul_ne_zero hr_pos.ne' (ne_zero_of_mem_unit_sphere x), ?_⟩
  rw [hz, norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos, norm_coe_unitSphere, mul_one,
    inner_smul_right, ellipsoidRadius_def]
  field_simp [(one_sub_mul_inner_pos_of_neg_one_lt_unit hκ₁ hκ₂ m x).ne']

/-- Selector assigning a supporting refracted direction `m ∈ ellipsoidRefractorMap κ S Sstar ρ x`
(defaulting to `x` if the map is empty). -/
def ellipsoidDirAt {n : ℕ} (κ : ℝ) (S Sstar : Set (UnitSphere n))
    (ρ : UnitSphere n → ℝ) (x : UnitSphere n) : UnitSphere n :=
  @dite _ (∃ m, m ∈ ellipsoidRefractorMap κ S Sstar ρ x) (Classical.propDecidable _)
    (fun h ↦ Classical.choose h) (fun _ ↦ x)

theorem ellipsoidDirAt_mem {n : ℕ} {κ : ℝ} {S Sstar : Set (UnitSphere n)} {ρ : UnitSphere n → ℝ}
    {x : UnitSphere n} (hx : ∃ m, m ∈ ellipsoidRefractorMap κ S Sstar ρ x) :
    ellipsoidDirAt κ S Sstar ρ x ∈ ellipsoidRefractorMap κ S Sstar ρ x := by
  rw [ellipsoidDirAt, dite_eq_left hx]; exact Classical.choose_spec hx

theorem ellipsoidDirAt_mem_of_isEllipsoidRefractor {n : ℕ} {κ : ℝ} {S Sstar : Set (UnitSphere n)}
    {ρ : UnitSphere n → ℝ} (hρ : IsEllipsoidRefractor κ S Sstar ρ) {x : UnitSphere n}
    (hx : x ∈ S) : ellipsoidDirAt κ S Sstar ρ x ∈ ellipsoidRefractorMap κ S Sstar ρ x :=
  ellipsoidDirAt_mem (ellipsoidRefractorMap_nonempty hρ hx)

theorem ellipsoidDirAt_mem_target {n : ℕ} {κ : ℝ} {S Sstar : Set (UnitSphere n)}
    {ρ : UnitSphere n → ℝ} (hρ : IsEllipsoidRefractor κ S Sstar ρ) {x : UnitSphere n}
    (hx : x ∈ S) : ellipsoidDirAt κ S Sstar ρ x ∈ Sstar :=
  (ellipsoidDirAt_mem_of_isEllipsoidRefractor hρ hx).1

/-- Uniqueness of `ellipsoidDirAt` on the nonsingular locus `S \ ellipsoidSingularSet`. -/
theorem ellipsoidDirAt_eq_of_mem {n : ℕ} {κ : ℝ} {S Sstar : Set (UnitSphere n)}
    {ρ : UnitSphere n → ℝ} {x m : UnitSphere n} (hx : x ∈ S \ ellipsoidSingularSet κ S Sstar ρ)
    (hm : m ∈ ellipsoidRefractorMap κ S Sstar ρ x) : ellipsoidDirAt κ S Sstar ρ x = m :=
  Classical.byContradiction fun hne ↦
    hx.2 ⟨hx.1, ellipsoidDirAt κ S Sstar ρ x, ellipsoidDirAt_mem ⟨m, hm⟩, m, hm, hne⟩

theorem ellipsoidDirAt_eq_of_not_exists {n : ℕ} {κ : ℝ} {S Sstar : Set (UnitSphere n)}
    {ρ : UnitSphere n → ℝ} {x : UnitSphere n}
    (hx : ¬ ∃ m, m ∈ ellipsoidRefractorMap κ S Sstar ρ x) :
    ellipsoidDirAt κ S Sstar ρ x = x := by
  rw [ellipsoidDirAt, dite_eq_right hx]

private lemma ellipsoidDirAt_congr_set {n : ℕ} (x : UnitSphere n) {A B : Set (UnitSphere n)}
    (h : A = B) :
    @dite _ (∃ m, m ∈ A) (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ x) =
    @dite _ (∃ m, m ∈ B) (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ x) :=
  by subst h; rfl

@[simp] theorem ellipsoidDirAt_smul {n : ℕ} {κ : ℝ} (S Sstar : Set (UnitSphere n))
    (ρ : UnitSphere n → ℝ) {c : ℝ} (hc : 0 < c) (x : UnitSphere n) :
    ellipsoidDirAt κ S Sstar (c • ρ) x = ellipsoidDirAt κ S Sstar ρ x :=
  ellipsoidDirAt_congr_set x (ellipsoidRefractorMap_smul S Sstar ρ hc x)

/-- Fresnel reflection coefficient `r_Γ(x)` associated with an ellipsoid refractor `ρ`. -/
def ellipsoidFresnelReflect {n : ℕ} (κ σ α β : ℝ)
    (S Sstar : Set (UnitSphere n)) (ρ : UnitSphere n → ℝ) (x : UnitSphere n) : ℝ :=
  fresnelReflect κ σ α β ⟪(x : EuclideanSpace ℝ (Fin n)),
    (ellipsoidDirAt κ S Sstar ρ x : EuclideanSpace ℝ (Fin n))⟫_ℝ

theorem ellipsoidFresnelReflect_def {n : ℕ} (κ σ α β : ℝ) (S Sstar : Set (UnitSphere n))
    (ρ : UnitSphere n → ℝ) (x : UnitSphere n) :
    ellipsoidFresnelReflect κ σ α β S Sstar ρ x = fresnelReflect κ σ α β
      ⟪(x : EuclideanSpace ℝ (Fin n)),
        (ellipsoidDirAt κ S Sstar ρ x : EuclideanSpace ℝ (Fin n))⟫_ℝ := rfl

@[simp] theorem ellipsoidFresnelReflect_smul {n : ℕ} (κ σ α β : ℝ) (S Sstar : Set (UnitSphere n))
    (ρ : UnitSphere n → ℝ) {c : ℝ} (hc : 0 < c) (x : UnitSphere n) :
    ellipsoidFresnelReflect κ σ α β S Sstar (c • ρ) x =
      ellipsoidFresnelReflect κ σ α β S Sstar ρ x := by
  simp only [ellipsoidFresnelReflect_def, ellipsoidDirAt_smul S Sstar ρ hc]

/-- Fresnel transmission coefficient `t_Γ(x) = 1 - r_Γ(x)` associated with `ρ`. -/
def ellipsoidFresnelTransmit {n : ℕ} (κ σ α β : ℝ)
    (S Sstar : Set (UnitSphere n)) (ρ : UnitSphere n → ℝ) (x : UnitSphere n) : ℝ :=
  fresnelTransmit κ σ α β ⟪(x : EuclideanSpace ℝ (Fin n)),
    (ellipsoidDirAt κ S Sstar ρ x : EuclideanSpace ℝ (Fin n))⟫_ℝ

theorem ellipsoidFresnelTransmit_def {n : ℕ} (κ σ α β : ℝ) (S Sstar : Set (UnitSphere n))
    (ρ : UnitSphere n → ℝ) (x : UnitSphere n) :
    ellipsoidFresnelTransmit κ σ α β S Sstar ρ x = fresnelTransmit κ σ α β
      ⟪(x : EuclideanSpace ℝ (Fin n)),
        (ellipsoidDirAt κ S Sstar ρ x : EuclideanSpace ℝ (Fin n))⟫_ℝ := rfl

@[simp] theorem ellipsoidFresnelReflect_add_ellipsoidFresnelTransmit {n : ℕ} (κ σ α β : ℝ)
    (S Sstar : Set (UnitSphere n)) (ρ : UnitSphere n → ℝ) (x : UnitSphere n) :
    ellipsoidFresnelReflect κ σ α β S Sstar ρ x +
      ellipsoidFresnelTransmit κ σ α β S Sstar ρ x = 1 :=
  fresnelReflect_add_fresnelTransmit _ _ _ _ _

@[simp] theorem ellipsoidFresnelTransmit_smul {n : ℕ} (κ σ α β : ℝ) (S Sstar : Set (UnitSphere n))
    (ρ : UnitSphere n → ℝ) {c : ℝ} (hc : 0 < c) (x : UnitSphere n) :
    ellipsoidFresnelTransmit κ σ α β S Sstar (c • ρ) x =
      ellipsoidFresnelTransmit κ σ α β S Sstar ρ x := by
  simp only [ellipsoidFresnelTransmit_def, ellipsoidDirAt_smul S Sstar ρ hc]

/-- Identification of `ellipsoidFresnelReflect` with the electromagnetic amplitude ratio along
`ellipsoidNormal`. -/
theorem ellipsoidFresnelReflect_snell_eq {n : ℕ} {κ z₁ z₂ aPar aPerp : ℝ} (hκ₁ : -1 < κ)
    (hκ₂ : κ < 0) (hz₁ : z₁ ≠ 0) {S Sstar : Set (UnitSphere n)} {ρ : UnitSphere n → ℝ}
    (hρ : IsEllipsoidRefractor κ S Sstar ρ) (hadm : ∀ x ∈ S, ∀ m ∈ Sstar,
      κ ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {x : UnitSphere n} (hx : x ∈ S) :
    let m := ellipsoidDirAt κ S Sstar ρ x
    let ν := ‖ellipsoidNormal κ m (x : EuclideanSpace ℝ (Fin n))‖⁻¹ •
      ellipsoidNormal κ m (x : EuclideanSpace ℝ (Fin n))
    (fresnelRPar z₁ z₂ ⟪(x : EuclideanSpace ℝ (Fin n)), ν⟫_ℝ
          ⟪(m : EuclideanSpace ℝ (Fin n)), ν⟫_ℝ aPar ^ 2 +
        fresnelRPerp z₁ z₂ ⟪(x : EuclideanSpace ℝ (Fin n)), ν⟫_ℝ
          ⟪(m : EuclideanSpace ℝ (Fin n)), ν⟫_ℝ aPerp ^ 2) / (aPar ^ 2 + aPerp ^ 2) =
      ellipsoidFresnelReflect κ (z₂ / z₁) (aPar ^ 2 / (aPar ^ 2 + aPerp ^ 2))
        (aPerp ^ 2 / (aPar ^ 2 + aPerp ^ 2)) S Sstar ρ x := by
  intro m ν
  obtain ⟨_, _, heq⟩ := snellRefracts_ellipsoidNormal hκ₁ hκ₂
    (hadm x hx m (ellipsoidDirAt_mem_target hρ hx))
  have hlam : refractionPhi κ ⟪(x : EuclideanSpace ℝ (Fin n)), ν⟫_ℝ ≠ 0 := fun h0 ↦ by
    have hsub0 : (x : EuclideanSpace ℝ (Fin n)) - κ • (m : EuclideanSpace ℝ (Fin n)) = 0 := by
      change (x : EuclideanSpace ℝ (Fin n)) - κ • (m : EuclideanSpace ℝ (Fin n)) =
        refractionPhi κ ⟪(x : EuclideanSpace ℝ (Fin n)), ν⟫_ℝ • ν at heq
      rw [h0, zero_smul] at heq; exact heq
    have hnorm := congrArg norm (sub_eq_zero.mp hsub0)
    rw [norm_coe_unitSphere, norm_smul, Real.norm_eq_abs, abs_of_neg hκ₂,
      norm_coe_unitSphere, mul_one] at hnorm
    linarith
  rw [ellipsoidFresnelReflect_def]
  exact fresnelReflect_snell_eq (norm_coe_unitSphere x) (norm_coe_unitSphere m) heq hlam hz₁

/-- Real-valued refractor measure `G_Γ(F) = ∫_{T_Γ(F)} f(x) t_Γ(x) dx`. -/
def ellipsoidRefractorMeasureVal {n : ℕ} (κ σ α β : ℝ)
    (S Sstar : Set (UnitSphere n)) (ρ : UnitSphere n → ℝ) (f : UnitSphere n → ℝ)
    (F : Set (UnitSphere n)) : ℝ :=
  ∫ x in ellipsoidTraceMap κ S Sstar ρ F,
    f x * ellipsoidFresnelTransmit κ σ α β S Sstar ρ x ∂(sphereMeasure n)

theorem ellipsoidRefractorMeasureVal_def {n : ℕ} (κ σ α β : ℝ) (S Sstar : Set (UnitSphere n))
    (ρ : UnitSphere n → ℝ) (f : UnitSphere n → ℝ) (F : Set (UnitSphere n)) :
    ellipsoidRefractorMeasureVal κ σ α β S Sstar ρ f F =
      ∫ x in ellipsoidTraceMap κ S Sstar ρ F,
        f x * ellipsoidFresnelTransmit κ σ α β S Sstar ρ x ∂(sphereMeasure n) := rfl

@[simp] theorem ellipsoidRefractorMeasureVal_smul {n : ℕ} (κ σ α β : ℝ)
    (S Sstar : Set (UnitSphere n)) (ρ : UnitSphere n → ℝ) (f : UnitSphere n → ℝ) {c : ℝ}
    (hc : 0 < c) (F : Set (UnitSphere n)) :
    ellipsoidRefractorMeasureVal κ σ α β S Sstar (c • ρ) f F =
      ellipsoidRefractorMeasureVal κ σ α β S Sstar ρ f F := by
  simp only [ellipsoidRefractorMeasureVal_def, ellipsoidTraceMap_smul S Sstar ρ hc,
    ellipsoidFresnelTransmit_smul κ σ α β S Sstar ρ hc]

/-- Weak solution predicate for the far-field refraction problem when `-1 < κ < 0` with loss of
energy. -/
def IsEllipsoidWeakSolution {n : ℕ} (κ σ α β : ℝ) (S Sstar : Set (UnitSphere n))
    (f : UnitSphere n → ℝ) (μ : Measure (UnitSphere n)) (ρ : UnitSphere n → ℝ) : Prop :=
  IsEllipsoidRefractor κ S Sstar ρ ∧ ∀ ω, MeasurableSet ω → ω ⊆ Sstar →
    μ ω ≤ ENNReal.ofReal (ellipsoidRefractorMeasureVal κ σ α β S Sstar ρ f ω)

@[simp] theorem isEllipsoidWeakSolution_iff {n : ℕ} (κ σ α β : ℝ) (S Sstar : Set (UnitSphere n))
    (f : UnitSphere n → ℝ) (μ : Measure (UnitSphere n)) (ρ : UnitSphere n → ℝ) :
    IsEllipsoidWeakSolution κ σ α β S Sstar f μ ρ ↔
      IsEllipsoidRefractor κ S Sstar ρ ∧ ∀ ω, MeasurableSet ω → ω ⊆ Sstar →
        μ ω ≤ ENNReal.ofReal (ellipsoidRefractorMeasureVal κ σ α β S Sstar ρ f ω) := Iff.rfl

/-! ### Section 4.1: Lipschitz Continuity, Singular Set Nullity, and Uniform Bounds -/

/-- Explicit global Lipschitz continuity of an ellipsoid refractor bounded above by `M` on `S`. -/
theorem lipschitzOnWith_ellipsoidRefractor_of_le {n : ℕ} {κ : ℝ} (hκ₁ : -1 < κ) (hκ₂ : κ < 0)
    {S Sstar : Set (UnitSphere n)} {ρ : UnitSphere n → ℝ} (hρ : IsEllipsoidRefractor κ S Sstar ρ)
    {M : ℝ} (hM_nn : 0 ≤ M) (hM : ∀ x ∈ S, ρ x ≤ M) :
    LipschitzOnWith ⟨M * (1 - κ) * (-κ) / (1 + κ) ^ 2,
      div_nonneg (mul_nonneg (mul_nonneg hM_nn (by linarith)) (by linarith)) (sq_nonneg _)⟩
      ρ S := by
  let Lval : ℝ := M * (1 - κ) * (-κ) / (1 + κ) ^ 2
  have hden_pos : 0 < 1 + κ := by linarith
  refine lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy ↦ ?_
  have hhalf : ∀ u ∈ S, ∀ v ∈ S, ρ v - ρ u ≤ Lval * dist u v := fun u hu v hv ↦ by
    obtain ⟨m, _, b, hb_pos, hu_eq, hle⟩ := hρ.2 u hu
    have hdu_pos := one_sub_mul_inner_pos_of_neg_one_lt_unit hκ₁ hκ₂ m u
    have hdv_pos := one_sub_mul_inner_pos_of_neg_one_lt_unit hκ₁ hκ₂ m v
    have hb_le : b ≤ M * (1 - κ) :=
      (supporting_ellipsoid_b_eq hκ₁ hκ₂ ⟨hb_pos, hu_eq, hle⟩) ▸
        mul_le_mul (hM u hu) (one_sub_mul_inner_le hκ₂ m u) hdu_pos.le hM_nn
    have hid : ellipsoidRadius κ m b v - ellipsoidRadius κ m b u = b * (-κ) *
        ⟪(m : EuclideanSpace ℝ (Fin n)), (u : EuclideanSpace ℝ (Fin n)) -
          (v : EuclideanSpace ℝ (Fin n))⟫_ℝ / ((1 - κ * ⟪(m : EuclideanSpace ℝ (Fin n)),
            (v : EuclideanSpace ℝ (Fin n))⟫_ℝ) * (1 - κ * ⟪(m : EuclideanSpace ℝ (Fin n)),
            (u : EuclideanSpace ℝ (Fin n))⟫_ℝ)) := by
      rw [ellipsoidRadius_def, ellipsoidRadius_def,
        div_sub_div _ _ hdv_pos.ne' hdu_pos.ne', inner_sub_right]
      ring
    have hcs : ⟪(m : EuclideanSpace ℝ (Fin n)), (u : EuclideanSpace ℝ (Fin n)) -
        (v : EuclideanSpace ℝ (Fin n))⟫_ℝ ≤ dist u v := by
      simpa [Subtype.dist_eq, dist_eq_norm, norm_coe_unitSphere] using real_inner_le_norm
        (m : EuclideanSpace ℝ (Fin n))
        ((u : EuclideanSpace ℝ (Fin n)) - (v : EuclideanSpace ℝ (Fin n)))
    have hnum : b * (-κ) * ⟪(m : EuclideanSpace ℝ (Fin n)), (u : EuclideanSpace ℝ (Fin n)) -
        (v : EuclideanSpace ℝ (Fin n))⟫_ℝ ≤ M * (1 - κ) * (-κ) * dist u v :=
      (mul_le_mul_of_nonneg_left hcs (mul_nonneg hb_pos.le (by linarith))).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb_le (by linarith)) dist_nonneg)
    have hnum_nn : 0 ≤ M * (1 - κ) * (-κ) * dist u v :=
      mul_nonneg (mul_nonneg (mul_nonneg hM_nn (by linarith)) (by linarith)) dist_nonneg
    calc ρ v - ρ u ≤ ellipsoidRadius κ m b v - ellipsoidRadius κ m b u :=
          (sub_le_sub_right (hle v hv) (ρ u)).trans_eq (by rw [hu_eq])
      _ ≤ (M * (1 - κ) * (-κ) * dist u v) / ((1 - κ * ⟪(m : EuclideanSpace ℝ (Fin n)),
            (v : EuclideanSpace ℝ (Fin n))⟫_ℝ) * (1 - κ * ⟪(m : EuclideanSpace ℝ (Fin n)),
            (u : EuclideanSpace ℝ (Fin n))⟫_ℝ)) :=
          hid ▸ div_le_div_of_nonneg_right hnum (mul_pos hdv_pos hdu_pos).le
      _ ≤ (M * (1 - κ) * (-κ) * dist u v) / (1 + κ) ^ 2 :=
          div_le_div_of_nonneg_left hnum_nn (sq_pos_of_pos hden_pos)
            (sq (1 + κ) ▸ mul_le_mul (one_add_le_one_sub_mul_inner hκ₂ m v)
              (one_add_le_one_sub_mul_inner hκ₂ m u) hden_pos.le hdv_pos.le)
      _ = Lval * dist u v := by dsimp [Lval]; ring
  rw [Real.dist_eq]
  change |ρ x - ρ y| ≤ Lval * dist x y
  rw [abs_sub_le_iff]
  exact ⟨(hhalf y hy x hx).trans_eq (by rw [dist_comm]), hhalf x hx y hy⟩

/-- Global Lipschitz continuity of an ellipsoid refractor on a compact domain `S`. -/
theorem lipschitzOnWith_of_isEllipsoidRefractor {n : ℕ} {κ : ℝ} (hκ₁ : -1 < κ) (hκ₂ : κ < 0)
    {S Sstar : Set (UnitSphere n)} (hS : IsCompact S) {ρ : UnitSphere n → ℝ}
    (hρ : IsEllipsoidRefractor κ S Sstar ρ) : ∃ L : ℝ≥0, LipschitzOnWith L ρ S := by
  by_cases hSne : S.Nonempty
  · obtain ⟨M, hM_nn, hM⟩ := (hS.bddAbove_image hρ.1).exists_ge 0
    exact ⟨_, lipschitzOnWith_ellipsoidRefractor_of_le hκ₁ hκ₂ hρ hM_nn
      fun x hx ↦ hM (ρ x) (mem_image_of_mem ρ hx)⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hSne
    exact ⟨0, hSne ▸ lipschitzOnWith_empty 0 ρ⟩

/-- Rademacher a.e. differentiability (Lemma `\label{lem4.1}`): the 1-homogeneous radial
extension `radialHomog ρ` of an ellipsoid refractor on compact `S` is Fréchet differentiable
Lebesgue-almost everywhere on the open cone over `interior S`. -/
theorem ae_differentiableAt_radialHomog_of_isEllipsoidRefractor {n : ℕ} {κ : ℝ}
    (hκ₁ : -1 < κ) (hκ₂ : κ < 0) {S Sstar : Set (UnitSphere n)} (hS : IsCompact S)
    {ρ : UnitSphere n → ℝ} (hρ : IsEllipsoidRefractor κ S Sstar ρ) :
    ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      z ∈ {z : EuclideanSpace ℝ (Fin n) | ∃ hz : z ≠ 0,
        (⟨‖z‖⁻¹ • z, mem_sphere_zero_iff_norm.mpr (by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hz)),
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)])⟩ : UnitSphere n) ∈ interior S} →
      DifferentiableAt ℝ (radialHomog ρ) z := by
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨L, hLip⟩ := lipschitzOnWith_of_isEllipsoidRefractor hκ₁ hκ₂ hS hρ
  have hLip_int : LipschitzOnWith L ρ (interior S) := hLip.mono interior_subset
  let V : ℕ → Set E :=
    fun k ↦ Set.Ioo (1 / ((k : ℝ) + 1)) ((k : ℝ) + 2) • (Subtype.val '' interior S)
  have hV_open : ∀ k : ℕ, IsOpen (V k) := fun k ↦
    isOpen_Ioo.smul_sphere one_ne_zero
      (by simp only [Set.mem_Ioo, not_and_or, not_lt]; left; positivity) isOpen_interior
  have hae_shell : ∀ k : ℕ, ∀ᵐ z ∂(volume : Measure E), z ∈ V k →
      DifferentiableAt ℝ (radialHomog ρ) z := by
    intro k
    obtain ⟨K', hK'⟩ := lipschitzOnWith_radialHomog_shell hLip_int
      (a := 1 / ((k : ℝ) + 1)) (b := (k : ℝ) + 2) (by positivity)
    filter_upwards [hK'.ae_differentiableWithinAt_of_mem (μ := volume)] with z hz hzV
    exact (hz hzV).differentiableAt ((hV_open k).mem_nhds hzV)
  filter_upwards [ae_all_iff.mpr hae_shell] with z hz ⟨hz0, hx_int⟩
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  obtain ⟨k₁, hk₁⟩ := exists_nat_gt ‖z‖⁻¹
  obtain ⟨k₂, hk₂⟩ := exists_nat_gt ‖z‖
  let k : ℕ := max k₁ k₂
  have hk_lo : 1 / ((k : ℝ) + 1) < ‖z‖ := by
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hgt : ‖z‖⁻¹ < (k : ℝ) + 1 :=
      lt_of_lt_of_le hk₁ (by exact_mod_cast le_trans (le_max_left k₁ k₂) (Nat.le_succ k))
    rw [div_lt_iff₀ hk_pos]
    calc
      1 = ‖z‖ * ‖z‖⁻¹ := (mul_inv_cancel₀ hnorm_pos.ne').symm
      _ < ‖z‖ * ((k : ℝ) + 1) := mul_lt_mul_of_pos_left hgt hnorm_pos
  have hk_hi : ‖z‖ < (k : ℝ) + 2 := by
    have hle : (k₂ : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_right k₁ k₂
    linarith
  let x : UnitSphere n := ⟨‖z‖⁻¹ • z, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos),
      inv_mul_cancel₀ hnorm_pos.ne'])⟩
  have hx_eq : ‖z‖ • (x : E) = z := by
    change ‖z‖ • (‖z‖⁻¹ • z) = z
    rw [smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]
  exact hz k ⟨‖z‖, ⟨hk_lo, hk_hi⟩, (x : E), ⟨x, hx_int, rfl⟩, hx_eq⟩

/-- At an interior singular point `x ∈ interior S ∩ ellipsoidSingularSet κ S Sstar ρ`, the
1-homogeneous radial extension of `ρ⁻¹` is not Fréchet differentiable. -/
theorem not_differentiableAt_radialHomog_inv_of_mem_ellipsoidSingularSet {n : ℕ} {κ : ℝ}
    (hκ₁ : -1 < κ) (hκ₂ : κ < 0) {S Sstar : Set (UnitSphere n)}
    (hadm : ∀ y ∈ S, ∀ m ∈ Sstar,
      κ ≤ ⟪(y : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {ρ : UnitSphere n → ℝ} (hρ : IsEllipsoidRefractor κ S Sstar ρ) {x : UnitSphere n}
    (hx_int : x ∈ interior S) (hx : x ∈ ellipsoidSingularSet κ S Sstar ρ) :
    ¬ DifferentiableAt ℝ (radialHomog (fun y ↦ (ρ y)⁻¹)) (x : EuclideanSpace ℝ (Fin n)) := by
  intro hdiff
  obtain ⟨hxS, m₁, hm₁, m₂, hm₂, hne⟩ := hx
  obtain ⟨b₁, hb₁, h₁eq, h₁le⟩ := hm₁.2
  obtain ⟨b₂, hb₂, h₂eq, h₂le⟩ := hm₂.2
  exact hne (unique_supporting_ellipsoid_of_differentiableAt hκ₁ hκ₂ isOpen_interior hx_int
    (fun y hy ↦ isEllipsoidRefractor_pos hκ₁ hκ₂ hρ (interior_subset hy)) hdiff hb₁ hb₂
    (hadm x hxS m₁ hm₁.1) (hadm x hxS m₂ hm₂.1) h₁eq h₂eq
    (fun y hy ↦ h₁le y (interior_subset hy)) (fun y hy ↦ h₂le y (interior_subset hy))).1

/-- At an interior singular point `x ∈ interior S ∩ ellipsoidSingularSet κ S Sstar ρ`, the
1-homogeneous radial extension `radialHomog ρ` is not Fréchet differentiable. -/
theorem not_differentiableAt_radialHomog_of_mem_ellipsoidSingularSet {n : ℕ} {κ : ℝ}
    (hκ₁ : -1 < κ) (hκ₂ : κ < 0) {S Sstar : Set (UnitSphere n)}
    (hadm : ∀ y ∈ S, ∀ m ∈ Sstar,
      κ ≤ ⟪(y : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {ρ : UnitSphere n → ℝ} (hρ : IsEllipsoidRefractor κ S Sstar ρ) {x : UnitSphere n}
    (hx_int : x ∈ interior S) (hx : x ∈ ellipsoidSingularSet κ S Sstar ρ) :
    ¬ DifferentiableAt ℝ (radialHomog ρ) (x : EuclideanSpace ℝ (Fin n)) := by
  intro hdiff
  let E := EuclideanSpace ℝ (Fin n)
  have hρx_ne : radialHomog ρ (x : E) ≠ 0 := by
    rw [radialHomog_coe]
    exact (isEllipsoidRefractor_pos hκ₁ hκ₂ hρ (interior_subset hx_int)).ne'
  have hnorm_sq : DifferentiableAt ℝ (fun z : E ↦ ‖z‖ ^ 2) (x : E) := by
    have hid : DifferentiableAt ℝ (fun z : E ↦ z) (x : E) := differentiableAt_id
    simpa only [real_inner_self_eq_norm_sq] using hid.inner ℝ hid
  have hquot : DifferentiableAt ℝ (fun z : E ↦ ‖z‖ ^ 2 * (radialHomog ρ z)⁻¹) (x : E) :=
    hnorm_sq.mul (hdiff.inv hρx_ne)
  have hev : radialHomog (fun y ↦ (ρ y)⁻¹) =ᶠ[𝓝 (x : E)]
      fun z : E ↦ ‖z‖ ^ 2 * (radialHomog ρ z)⁻¹ := by
    refine Filter.eventually_of_mem (isOpen_ne.mem_nhds (ne_zero_of_mem_unit_sphere x)) ?_
    intro z hz
    have hzn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    dsimp only
    rw [radialHomog_of_ne_zero _ hz, radialHomog_of_ne_zero _ hz, sq, mul_inv_rev]
    calc ‖z‖ * (ρ _)⁻¹ = (‖z‖ * ‖z‖⁻¹) * (‖z‖ * (ρ _)⁻¹) := by rw [mul_inv_cancel₀ hzn, one_mul]
      _ = ‖z‖ * ‖z‖ * ((ρ _)⁻¹ * ‖z‖⁻¹) := by ring
  exact not_differentiableAt_radialHomog_inv_of_mem_ellipsoidSingularSet hκ₁ hκ₂ hadm hρ hx_int hx
    (hquot.congr_of_eventuallyEq hev)

/-- The singular set of an ellipsoid refractor on a compact domain `S` with null boundary
`sphereMeasure n (S \ interior S) = 0` has `sphereMeasure n`-measure zero. -/
theorem sphereMeasure_ellipsoidSingularSet_eq_zero {n : ℕ} {κ : ℝ} (hκ₁ : -1 < κ) (hκ₂ : κ < 0)
    {S Sstar : Set (UnitSphere n)} (hS : IsCompact S)
    (hbd : sphereMeasure n (S \ interior S) = 0) (hadm : ∀ x ∈ S, ∀ m ∈ Sstar,
      κ ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {ρ : UnitSphere n → ℝ} (hρ : IsEllipsoidRefractor κ S Sstar ρ) :
    sphereMeasure n (ellipsoidSingularSet κ S Sstar ρ) = 0 := by
  by_cases hSne : S.Nonempty
  · obtain ⟨L, hL⟩ := lipschitzOnWith_of_isEllipsoidRefractor hκ₁ hκ₂ hS hρ
    obtain ⟨x_min, hx_min, hmin⟩ := hS.exists_isMinOn hSne hρ.1
    set a₁ : ℝ := ρ x_min
    have ha₁_pos : 0 < a₁ := isEllipsoidRefractor_pos hκ₁ hκ₂ hρ hx_min
    let K : ℝ≥0 := ⟨(L : ℝ) / a₁ ^ 2, div_nonneg L.2 (sq_nonneg a₁)⟩
    have hL_inv : LipschitzOnWith K (fun x ↦ (ρ x)⁻¹) (interior S) := by
      refine lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy ↦ ?_
      have hax := hmin (interior_subset hx)
      have hay := hmin (interior_subset hy)
      have hρx : 0 < ρ x := ha₁_pos.trans_le hax
      have hρy : 0 < ρ y := ha₁_pos.trans_le hay
      have hlip := hL.dist_le_mul y (interior_subset hy) x (interior_subset hx)
      rw [Real.dist_eq] at hlip ⊢
      have hsub : (ρ x)⁻¹ - (ρ y)⁻¹ = (ρ y - ρ x) / (ρ x * ρ y) := by
        field_simp [hρx.ne', hρy.ne']
      rw [hsub, abs_div, abs_of_pos (mul_pos hρx hρy)]
      calc |ρ y - ρ x| / (ρ x * ρ y) ≤ ((L : ℝ) * dist y x) / (ρ x * ρ y) :=
            div_le_div_of_nonneg_right hlip (mul_pos hρx hρy).le
        _ ≤ ((L : ℝ) * dist y x) / a₁ ^ 2 :=
            div_le_div_of_nonneg_left (mul_nonneg L.2 dist_nonneg) (sq_pos_of_pos ha₁_pos)
              (sq a₁ ▸ mul_le_mul hax hay ha₁_pos.le hρx.le)
        _ = (K : ℝ) * dist x y := by
            rw [dist_comm]
            change (L : ℝ) * dist x y / a₁ ^ 2 = ((L : ℝ) / a₁ ^ 2) * dist x y
            ring
    have hae := ae_differentiableAt_radialHomog (isOpen_interior : IsOpen (interior S)) hL_inv
    let N : Set (UnitSphere n) := {x ∈ interior S | ¬ DifferentiableAt ℝ
      (radialHomog (fun y ↦ (ρ y)⁻¹)) (x : EuclideanSpace ℝ (Fin n))}
    have hN_null : sphereMeasure n N = 0 := by
      rw [ae_iff] at hae; convert hae using 2; ext y; simp [N, not_imp]
    have hsub : ellipsoidSingularSet κ S Sstar ρ ⊆ (S \ interior S) ∪ N := by
      intro x hx; by_cases hx_int : x ∈ interior S
      · exact Or.inr ⟨hx_int,
          not_differentiableAt_radialHomog_inv_of_mem_ellipsoidSingularSet hκ₁ hκ₂ hadm hρ
            hx_int hx⟩
      · exact Or.inl ⟨hx.1, hx_int⟩
    exact measure_mono_null hsub (measure_union_null hbd hN_null)
  · rw [Set.not_nonempty_iff_eq_empty] at hSne; subst hSne
    simp [show ellipsoidSingularSet κ ∅ Sstar ρ = ∅ by ext y; simp]

/-- The dual singular set of an ellipsoid refractor on a compact domain `S` with closed
admissible target `Sstar` satisfying `sphereMeasure n (Sstar \ interior Sstar) = 0` has
`sphereMeasure n`-measure zero. -/
theorem sphereMeasure_ellipsoidDualSingularSet_eq_zero {n : ℕ} {κ : ℝ} (hκ₁ : -1 < κ)
    (hκ₂ : κ < 0) {S Sstar : Set (UnitSphere n)} (hS : IsCompact S) (hSstar : IsClosed Sstar)
    (hSstar_null : sphereMeasure n (Sstar \ interior Sstar) = 0)
    (hadm : ∀ x ∈ S, ∀ m ∈ Sstar,
      κ ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {ρ : UnitSphere n → ℝ} (hρ : IsEllipsoidRefractor κ S Sstar ρ) :
    sphereMeasure n (ellipsoidDualSingularSet κ S Sstar ρ) = 0 := by
  by_cases hSne : S.Nonempty
  · let E := EuclideanSpace ℝ (Fin n)
    let g : UnitSphere n → UnitSphere n → ℝ := fun m x ↦ ρ x * (1 - κ * ⟪(m : E), (x : E)⟫_ℝ)
    let bStar : UnitSphere n → ℝ := fun m ↦ sSup (g m '' S)
    have hg_bdd : ∀ m : UnitSphere n, BddAbove (g m '' S) := fun m ↦ hS.bddAbove_image
      (hρ.1.mul (continuous_const.sub (continuous_const.mul
        (continuous_const.inner continuous_subtype_val))).continuousOn)
    have hbStar_eq : ∀ {x m : UnitSphere n}, x ∈ S → m ∈ ellipsoidRefractorMap κ S Sstar ρ x →
        bStar m = (1 - κ * ⟪(x : E), (m : E)⟫_ℝ) / (ρ x)⁻¹ := by
      intro x m hx ⟨_, b, hb⟩
      have hb_eq := supporting_ellipsoid_b_eq hκ₁ hκ₂ hb
      have hle_b : ∀ y ∈ S, g m y ≤ b := fun y hy ↦
        (le_div_iff₀ (one_sub_mul_inner_pos_of_neg_one_lt_unit hκ₁ hκ₂ m y)).mp (hb.2.2 y hy)
      have hbStar_b : bStar m = b := le_antisymm
        (csSup_le (hSne.image (g m)) (by rintro _ ⟨y, hy, rfl⟩; exact hle_b y hy))
        (le_csSup (hg_bdd m) ⟨x, hx, hb_eq.symm⟩)
      rw [hbStar_b, hb_eq, div_inv_eq_mul, mul_comm, real_inner_comm (m : E) (x : E)]
    have hbStar_ge : ∀ {x m' : UnitSphere n}, x ∈ S → m' ∈ Sstar →
        (1 - κ * ⟪(x : E), (m' : E)⟫_ℝ) / (ρ x)⁻¹ ≤ bStar m' := by
      intro x m' hx _
      rw [div_inv_eq_mul, mul_comm, real_inner_comm (m' : E) (x : E)]
      exact le_csSup (hg_bdd m') (mem_image_of_mem (g m') hx)
    obtain ⟨x_max, hx_max, hmax⟩ := hS.exists_isMaxOn hSne hρ.1
    set M : ℝ := ρ x_max
    have hM_pos : 0 < M := isEllipsoidRefractor_pos hκ₁ hκ₂ hρ hx_max
    let L : ℝ≥0 := ⟨M * |κ|, mul_nonneg hM_pos.le (abs_nonneg κ)⟩
    have hLip_bStar : LipschitzOnWith L bStar (interior Sstar) := by
      refine lipschitzOnWith_iff_dist_le_mul.mpr fun m₁ _ m₂ _ ↦ ?_
      have hhalf : ∀ u v : UnitSphere n, bStar u - bStar v ≤ (M * |κ|) * dist u v := by
        intro u v
        have hsup_le : bStar u ≤ bStar v + M * |κ| * dist u v := by
          refine csSup_le (hSne.image (g u)) ?_
          rintro _ ⟨y, hy, rfl⟩
          have hρy_pos : 0 < ρ y := isEllipsoidRefractor_pos hκ₁ hκ₂ hρ hy
          have hcs : |⟪(u : E) - (v : E), (y : E)⟫_ℝ| ≤ dist u v := by
            simpa [Subtype.dist_eq, dist_eq_norm, norm_coe_unitSphere] using
              abs_real_inner_le_norm ((u : E) - (v : E)) (y : E)
          have hdiff : g u y - g v y ≤ M * |κ| * dist u v := by
            have hid : g u y - g v y = ρ y * (-κ) * ⟪(u : E) - (v : E), (y : E)⟫_ℝ := by
              simp only [g, inner_sub_left]; ring
            rw [hid, ← abs_of_neg hκ₂]
            exact (mul_le_mul_of_nonneg_left (le_abs_self _)
                (mul_nonneg hρy_pos.le (abs_nonneg κ))).trans
              (mul_le_mul (mul_le_mul_of_nonneg_right (hmax hy) (abs_nonneg κ)) hcs
                (abs_nonneg _) (mul_nonneg hM_pos.le (abs_nonneg κ)))
          linarith [le_csSup (hg_bdd v) (mem_image_of_mem (g v) hy)]
        linarith
      rw [Real.dist_eq]
      change |bStar m₁ - bStar m₂| ≤ (M * |κ|) * dist m₁ m₂
      rw [abs_sub_le_iff]
      exact ⟨hhalf m₁ m₂, (hhalf m₂ m₁).trans_eq (by rw [dist_comm])⟩
    have hae := ae_differentiableAt_radialHomog (isOpen_interior : IsOpen (interior Sstar))
      hLip_bStar
    let N : Set (UnitSphere n) :=
      {m ∈ interior Sstar | ¬ DifferentiableAt ℝ (radialHomog bStar) (m : E)}
    have hN_null : sphereMeasure n N = 0 := by
      rw [ae_iff] at hae; convert hae using 2; ext y; simp [N, not_imp]
    have hfr_null : sphereMeasure n (frontier Sstar) = 0 := by rwa [hSstar.frontier_eq]
    have hsub : ellipsoidDualSingularSet κ S Sstar ρ ⊆ frontier Sstar ∪ N := by
      intro m hm; by_cases hm_int : m ∈ interior Sstar
      · refine Or.inr ⟨hm_int, fun hdiff ↦ ?_⟩
        obtain ⟨hmSstar, x₁, hx₁, x₂, hx₂, hne, hm₁, hm₂⟩ := hm
        exact hne (unique_supporting_of_differentiableAt_radialHomog hκ₂ hκ₁.ne'
          isOpen_interior hm_int hdiff (inv_pos.mpr (isEllipsoidRefractor_pos hκ₁ hκ₂ hρ hx₁))
          (inv_pos.mpr (isEllipsoidRefractor_pos hκ₁ hκ₂ hρ hx₂))
          (real_inner_comm (x₁ : E) (m : E) ▸ hadm x₁ hx₁ m hmSstar)
          (real_inner_comm (x₂ : E) (m : E) ▸ hadm x₂ hx₂ m hmSstar)
          (hbStar_eq hx₁ hm₁) (hbStar_eq hx₂ hm₂)
          (Or.inr fun m' hm' ↦ ⟨hbStar_ge hx₁ (interior_subset hm'),
            hbStar_ge hx₂ (interior_subset hm')⟩)).1
      · exact Or.inl ((mem_frontier_iff_notMem_interior hm.1).mpr hm_int)
    exact measure_mono_null hsub (measure_union_null hfr_null hN_null)
  · rw [Set.not_nonempty_iff_eq_empty] at hSne; subst hSne
    simp [show ellipsoidDualSingularSet κ ∅ Sstar ρ = ∅ by ext m; simp]

/-- Uniform upper bound `1 / (1 + κ)` on `ρ` over compact nonempty `S` when
`sInf (ρ '' S) = 1` (depending only on `κ`). -/
theorem sup_le_of_isEllipsoidRefractor {n : ℕ} {κ : ℝ} (hκ₁ : -1 < κ) (hκ₂ : κ < 0)
    {S Sstar : Set (UnitSphere n)} (hS : IsCompact S) (hSne : S.Nonempty)
    (hadm : ∀ x ∈ S, ∀ m ∈ Sstar,
      κ ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {ρ : UnitSphere n → ℝ} (hρ : IsEllipsoidRefractor κ S Sstar ρ)
    (hinf : sInf (ρ '' S) = 1) : ∀ x ∈ S, ρ x ≤ 1 / (1 + κ) := by
  obtain ⟨x₀, hx₀, hmin⟩ := hS.exists_isMinOn hSne hρ.1
  have hglb : IsGLB (ρ '' S) (ρ x₀) :=
    ⟨mem_lowerBounds.mpr (by rintro _ ⟨x, _, rfl⟩; exact hmin (by assumption)),
      fun _ hy ↦ hy (mem_image_of_mem ρ hx₀)⟩
  have hρx₀ : ρ x₀ = 1 := hinf ▸ (hglb.csInf_eq (hSne.image ρ)).symm
  obtain ⟨m₀, hm₀_star, b₀, hb₀_pos, hx₀_eq, hle⟩ := hρ.2 x₀ hx₀
  have hb₀_le : b₀ ≤ 1 - κ := by
    have h1 := supporting_ellipsoid_b_eq hκ₁ hκ₂ ⟨hb₀_pos, hx₀_eq, hle⟩
    rw [hρx₀, one_mul] at h1
    exact h1 ▸ one_sub_mul_inner_le hκ₂ m₀ x₀
  intro x hx
  have hden_ge : 1 - κ ^ 2 ≤ 1 - κ * ⟪(m₀ : EuclideanSpace ℝ (Fin n)),
      (x : EuclideanSpace ℝ (Fin n))⟫_ℝ :=
    real_inner_comm (m₀ : EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) ▸
      one_sub_mul_inner_ge_sub_sq hκ₂ le_rfl (by simpa using hadm x hx m₀ hm₀_star)
  have hsq_pos : 0 < 1 - κ ^ 2 := by nlinarith
  have hid : (1 - κ) / (1 - κ ^ 2) = 1 / (1 + κ) := by
    have : 1 - κ ≠ 0 := by linarith
    have : 1 + κ ≠ 0 := by linarith
    field_simp; ring
  exact (hle x hx).trans ((div_le_div₀ (by linarith) hb₀_le hsq_pos hden_ge).trans_eq hid)

/-- Uniform `sSup` bound `sSup (ρ '' S) ≤ 1 / (1 + κ)`. -/
theorem sSup_le_of_isEllipsoidRefractor {n : ℕ} {κ : ℝ} (hκ₁ : -1 < κ) (hκ₂ : κ < 0)
    {S Sstar : Set (UnitSphere n)} (hS : IsCompact S) (hSne : S.Nonempty)
    (hadm : ∀ x ∈ S, ∀ m ∈ Sstar,
      κ ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {ρ : UnitSphere n → ℝ} (hρ : IsEllipsoidRefractor κ S Sstar ρ)
    (hinf : sInf (ρ '' S) = 1) : sSup (ρ '' S) ≤ 1 / (1 + κ) :=
  csSup_le (hSne.image ρ) (by
    rintro _ ⟨x, hx, rfl⟩
    exact sup_le_of_isEllipsoidRefractor hκ₁ hκ₂ hS hSne hadm hρ hinf x hx)

end Papers.arxiv_2603_11092
