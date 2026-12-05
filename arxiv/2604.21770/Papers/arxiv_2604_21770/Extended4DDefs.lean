module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudip Halder, Jaume de Haro, Supriya Pan,
   Emmanuel N. Saridakis, Tapan Saha, Subenoy Chakraborty, "Accelerating scaling solutions from
   dark matter particle creation", arXiv:2604.21770 (v2), https://arxiv.org/abs/2604.21770, DOI:
   https://doi.org/10.1016/j.physletb.2026.140483. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_21770.Defs
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Four-Dimensional Extended FLRW Definitions and Interaction Regularity

Core definitions, physical domain, and piecewise-continuous regularized interaction terms for the
four-dimensional baryon-and-radiation cosmological extension remarked across Section 3 of
Halder et al. (`arXiv:2604.21770v2`), lines 538–540, 655, 715, 776, 857, and 928:

* **4D cosmological observables and ODEs**: `omegaF4D`, `decelerationParam4D`, `physicalDomain4D`,
  `regZ4D`, `generalSystem4D`, `vf4D`, and 2D slice reductions (`omegaF4D_slice_zero`,
  `decelerationParam4D_slice_zero`, `regZ4D_slice_zero`).
* **Regularized 4D interaction rates and vector fields**: `qReg4D_A`–`qReg4D_F` (including
  explicit piecewise continuous extensions for `qReg4D_E` and `qReg4D_F`, 2D slice reductions
  `qReg4D_E_slice_zero` and `qReg4D_F_slice_zero`, singular boundary limits
  `tendsto_qReg4D_E_of_add_eq_zero` and `tendsto_qReg4D_F_of_add_eq_zero`, and global continuity
  `continuousOn_qReg4D_E` and `continuousOn_qReg4D_F` on `physicalDomain4D`), and
  `vf4D_A`–`vf4D_F`.

## Main declarations

* `omegaF4D`, `decelerationParam4D`, `physicalDomain4D`, `regZ4D`, `generalSystem4D`, `vf4D`
* `qReg4D_A` .. `qReg4D_F`, `qReg4D_E_of_add_ne_zero`, `qReg4D_F_of_add_ne_zero`,
  `qReg4D_E_slice_zero`, `qReg4D_F_slice_zero`
* `tendsto_qReg4D_E_of_add_eq_zero`, `tendsto_qReg4D_F_of_add_eq_zero`, `continuousOn_qReg4D_E`,
  `continuousOn_qReg4D_F`
* `vf4D_A` .. `vf4D_F`

## Source correspondence

- `Matter_Creation+interaction.tex`:
  Sec. 3 baryon+radiation remarks (lines 538–540, 655, 715, 776, 857, 928).

## Formalization notes

None in the 4D definitions and interaction continuity extensions themselves.
-/

public section

open Filter Matrix Metric Set Topology

namespace Papers.arxiv_2604_21770

/-- Second-fluid density parameter `Ω_f = 1 - x - y_b - y_r` in the 4D FLRW model with baryons
`y_b = κ² ρ_b / (3 H²)` and radiation `y_r = κ² ρ_r / (3 H²)`. State `q = ((x, z), (y_b, y_r))`. -/
def omegaF4D (q : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ := 1 - q.1.1 - q.2.1 - q.2.2

theorem omegaF4D_def (q : (ℝ × ℝ) × (ℝ × ℝ)) :
    omegaF4D q = 1 - q.1.1 - q.2.1 - q.2.2 := by rfl

@[simp, grind =] theorem omegaF4D_apply (q : (ℝ × ℝ) × (ℝ × ℝ)) :
    omegaF4D q = 1 - q.1.1 - q.2.1 - q.2.2 := by rfl

theorem omegaF4D_slice_zero (p : ℝ × ℝ) : omegaF4D (p, 0) = omegaF p.1 := by
  simp [omegaF4D_apply, omegaF_apply]

/-- Four-dimensional deceleration parameter
`q_dec = (1 + 3 w (1 - x - y_b - y_r) + y_r - α x z / (1 - z)) / 2` (guarded by `z < 1`). -/
noncomputable def decelerationParam4D (w α : ℝ) (q : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  (1 + 3 * w * omegaF4D q + q.2.2 - α * q.1.1 * q.1.2 / (1 - q.1.2)) / 2

theorem decelerationParam4D_def (w α : ℝ) (q : (ℝ × ℝ) × (ℝ × ℝ)) :
    decelerationParam4D w α q =
      (1 + 3 * w * omegaF4D q + q.2.2 - α * q.1.1 * q.1.2 / (1 - q.1.2)) / 2 := by rfl

@[simp, grind =] theorem decelerationParam4D_apply (w α : ℝ) (q : (ℝ × ℝ) × (ℝ × ℝ)) :
    decelerationParam4D w α q =
      (1 + 3 * w * omegaF4D q + q.2.2 - α * q.1.1 * q.1.2 / (1 - q.1.2)) / 2 := by rfl

theorem decelerationParam4D_slice_zero (w α : ℝ) (p : ℝ × ℝ) :
    decelerationParam4D w α (p, 0) = decelerationParam w α p.1 p.2 := by
  simp [decelerationParam4D_apply, decelerationParam_apply]

/-- Compact physical 4D phase space: `x ≥ 0`, `y_b ≥ 0`, `y_r ≥ 0`, `x + y_b + y_r ≤ 1`
(so `Ω_f ≥ 0`), and `z ∈ [0, 1]`. -/
def physicalDomain4D : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
  {q | 0 ≤ q.1.1 ∧ 0 ≤ q.2.1 ∧ 0 ≤ q.2.2 ∧ q.1.1 + q.2.1 + q.2.2 ≤ 1 ∧ q.1.2 ∈ Icc 0 1}

theorem physicalDomain4D_def :
    physicalDomain4D =
      {q : (ℝ × ℝ) × (ℝ × ℝ) | 0 ≤ q.1.1 ∧ 0 ≤ q.2.1 ∧ 0 ≤ q.2.2 ∧
        q.1.1 + q.2.1 + q.2.2 ≤ 1 ∧ q.1.2 ∈ Icc 0 1} := by rfl

@[simp, grind =] theorem mem_physicalDomain4D_iff {q : (ℝ × ℝ) × (ℝ × ℝ)} :
    q ∈ physicalDomain4D ↔ 0 ≤ q.1.1 ∧ 0 ≤ q.2.1 ∧ 0 ≤ q.2.2 ∧
      q.1.1 + q.2.1 + q.2.2 ≤ 1 ∧ q.1.2 ∈ Icc 0 1 := Iff.rfl

/-- Shared regularized `z`-component `dz/dτ` of the 4D extended dynamical system. -/
noncomputable def regZ4D (w α : ℝ) (q : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  (3 / 2) * q.1.2 * (1 - q.1.2) *
    ((1 + w * omegaF4D q + q.2.2 / 3) * (1 - q.1.2) - α * q.1.1 * q.1.2 / 3)

theorem regZ4D_def (w α : ℝ) (q : (ℝ × ℝ) × (ℝ × ℝ)) :
    regZ4D w α q =
      (3 / 2) * q.1.2 * (1 - q.1.2) *
        ((1 + w * omegaF4D q + q.2.2 / 3) * (1 - q.1.2) - α * q.1.1 * q.1.2 / 3) := by rfl

@[simp, grind =] theorem regZ4D_apply (w α : ℝ) (q : (ℝ × ℝ) × (ℝ × ℝ)) :
    regZ4D w α q =
      (3 / 2) * q.1.2 * (1 - q.1.2) *
        ((1 + w * omegaF4D q + q.2.2 / 3) * (1 - q.1.2) - α * q.1.1 * q.1.2 / 3) := by rfl

theorem regZ4D_slice_zero (w α : ℝ) (p : ℝ × ℝ) :
    regZ4D w α (p, 0) = regZ w α p := by
  simp [regZ4D_apply, regZ_apply]

/-- Unregularized 4D autonomous FLRW ODE vector field `d/dN (x, z, y_b, y_r)` parameterized by
`qNorm = κ² Q / (3 H³)` (valid for `z < 1`). -/
noncomputable def generalSystem4D (w α qNorm : ℝ) (q : (ℝ × ℝ) × (ℝ × ℝ)) :
    (ℝ × ℝ) × (ℝ × ℝ) :=
  ((-qNorm + q.1.1 * (3 * w * omegaF4D q + q.2.2 + α * (1 - q.1.1) * q.1.2 / (1 - q.1.2)),
    (3 / 2) * q.1.2 * ((1 + w * omegaF4D q + q.2.2 / 3) * (1 - q.1.2) - α * q.1.1 * q.1.2 / 3)),
   (q.2.1 * (3 * w * omegaF4D q + q.2.2 - α * q.1.1 * q.1.2 / (1 - q.1.2)),
    q.2.2 * (3 * w * omegaF4D q + (q.2.2 - 1) - α * q.1.1 * q.1.2 / (1 - q.1.2))))

theorem generalSystem4D_def (w α qNorm : ℝ) (q : (ℝ × ℝ) × (ℝ × ℝ)) :
    generalSystem4D w α qNorm q =
      ((-qNorm + q.1.1 * (3 * w * omegaF4D q + q.2.2 + α * (1 - q.1.1) * q.1.2 / (1 - q.1.2)),
        (3 / 2) * q.1.2 *
          ((1 + w * omegaF4D q + q.2.2 / 3) * (1 - q.1.2) - α * q.1.1 * q.1.2 / 3)),
       (q.2.1 * (3 * w * omegaF4D q + q.2.2 - α * q.1.1 * q.1.2 / (1 - q.1.2)),
        q.2.2 * (3 * w * omegaF4D q + (q.2.2 - 1) - α * q.1.1 * q.1.2 / (1 - q.1.2)))) := by rfl

@[simp, grind =] theorem generalSystem4D_apply (w α qNorm : ℝ) (q : (ℝ × ℝ) × (ℝ × ℝ)) :
    generalSystem4D w α qNorm q =
      ((-qNorm + q.1.1 * (3 * w * omegaF4D q + q.2.2 + α * (1 - q.1.1) * q.1.2 / (1 - q.1.2)),
        (3 / 2) * q.1.2 *
          ((1 + w * omegaF4D q + q.2.2 / 3) * (1 - q.1.2) - α * q.1.1 * q.1.2 / 3)),
       (q.2.1 * (3 * w * omegaF4D q + q.2.2 - α * q.1.1 * q.1.2 / (1 - q.1.2)),
        q.2.2 * (3 * w * omegaF4D q + (q.2.2 - 1) - α * q.1.1 * q.1.2 / (1 - q.1.2)))) := by rfl

/-- Regularized 4D vector field `(1 - z) • generalSystem4D` given the regularized interaction
`qReg q = (1 - z) * κ² Q / (3 H³)`. -/
noncomputable def vf4D (w α : ℝ) (qReg : (ℝ × ℝ) × (ℝ × ℝ) → ℝ) (q : (ℝ × ℝ) × (ℝ × ℝ)) :
    (ℝ × ℝ) × (ℝ × ℝ) :=
  ((-qReg q + q.1.1 * (3 * w * omegaF4D q * (1 - q.1.2) + q.2.2 * (1 - q.1.2) +
      α * (1 - q.1.1) * q.1.2),
    regZ4D w α q),
   (q.2.1 * (3 * w * omegaF4D q * (1 - q.1.2) + q.2.2 * (1 - q.1.2) - α * q.1.1 * q.1.2),
    q.2.2 * (3 * w * omegaF4D q * (1 - q.1.2) + (q.2.2 - 1) * (1 - q.1.2) -
      α * q.1.1 * q.1.2)))

theorem vf4D_def (w α : ℝ) (qReg : (ℝ × ℝ) × (ℝ × ℝ) → ℝ) (q : (ℝ × ℝ) × (ℝ × ℝ)) :
    vf4D w α qReg q =
      ((-qReg q + q.1.1 * (3 * w * omegaF4D q * (1 - q.1.2) + q.2.2 * (1 - q.1.2) +
          α * (1 - q.1.1) * q.1.2),
        regZ4D w α q),
       (q.2.1 * (3 * w * omegaF4D q * (1 - q.1.2) + q.2.2 * (1 - q.1.2) - α * q.1.1 * q.1.2),
        q.2.2 * (3 * w * omegaF4D q * (1 - q.1.2) + (q.2.2 - 1) * (1 - q.1.2) -
          α * q.1.1 * q.1.2))) := by rfl

@[simp, grind =] theorem vf4D_apply (w α : ℝ) (qReg : (ℝ × ℝ) × (ℝ × ℝ) → ℝ)
    (q : (ℝ × ℝ) × (ℝ × ℝ)) :
    vf4D w α qReg q =
      ((-qReg q + q.1.1 * (3 * w * omegaF4D q * (1 - q.1.2) + q.2.2 * (1 - q.1.2) +
          α * (1 - q.1.1) * q.1.2),
        regZ4D w α q),
       (q.2.1 * (3 * w * omegaF4D q * (1 - q.1.2) + q.2.2 * (1 - q.1.2) - α * q.1.1 * q.1.2),
        q.2.2 * (3 * w * omegaF4D q * (1 - q.1.2) + (q.2.2 - 1) * (1 - q.1.2) -
          α * q.1.1 * q.1.2))) := by rfl

/-- Regularized 4D Model A interaction term `(1 - z) μ x`. -/
def qReg4D_A (μ : ℝ) (q : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ := μ * q.1.1 * (1 - q.1.2)
/-- Regularized 4D Model B interaction term `β x z`. -/
def qReg4D_B (β : ℝ) (q : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ := β * q.1.1 * q.1.2
/-- Regularized 4D Model C interaction term `ξ (1 - z) Ω_f`. -/
def qReg4D_C (ξ : ℝ) (q : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ := ξ * omegaF4D q * (1 - q.1.2)
/-- Regularized 4D Model D interaction term `γ z Ω_f`. -/
def qReg4D_D (γ : ℝ) (q : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ := γ * omegaF4D q * q.1.2
/-- Regularized 4D Model E interaction term `δ (1 - z) x Ω_f / (1 - y_b - y_r)`, extended
continuously by `0` on the singular boundary `x + Ω_f = 0`. -/
noncomputable def qReg4D_E (δ : ℝ) (q : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  if q.1.1 + omegaF4D q = 0 then 0
  else δ * (1 - q.1.2) * (q.1.1 * omegaF4D q / (q.1.1 + omegaF4D q))

/-- Regularized 4D Model F interaction term `ν z x Ω_f / (1 - y_b - y_r)`, extended
continuously by `0` on the singular boundary `x + Ω_f = 0`. -/
noncomputable def qReg4D_F (ν : ℝ) (q : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  if q.1.1 + omegaF4D q = 0 then 0
  else ν * q.1.2 * (q.1.1 * omegaF4D q / (q.1.1 + omegaF4D q))

theorem qReg4D_A_def (μ : ℝ) (q : (ℝ × ℝ) × (ℝ × ℝ)) :
    qReg4D_A μ q = μ * q.1.1 * (1 - q.1.2) := by rfl
@[simp, grind =] theorem qReg4D_A_apply (μ : ℝ) (q : (ℝ × ℝ) × (ℝ × ℝ)) :
    qReg4D_A μ q = μ * q.1.1 * (1 - q.1.2) := by rfl
theorem qReg4D_B_def (β : ℝ) (q : (ℝ × ℝ) × (ℝ × ℝ)) :
    qReg4D_B β q = β * q.1.1 * q.1.2 := by rfl
@[simp, grind =] theorem qReg4D_B_apply (β : ℝ) (q : (ℝ × ℝ) × (ℝ × ℝ)) :
    qReg4D_B β q = β * q.1.1 * q.1.2 := by rfl
theorem qReg4D_C_def (ξ : ℝ) (q : (ℝ × ℝ) × (ℝ × ℝ)) :
    qReg4D_C ξ q = ξ * omegaF4D q * (1 - q.1.2) := by rfl
@[simp, grind =] theorem qReg4D_C_apply (ξ : ℝ) (q : (ℝ × ℝ) × (ℝ × ℝ)) :
    qReg4D_C ξ q = ξ * omegaF4D q * (1 - q.1.2) := by rfl
theorem qReg4D_D_def (γ : ℝ) (q : (ℝ × ℝ) × (ℝ × ℝ)) :
    qReg4D_D γ q = γ * omegaF4D q * q.1.2 := by rfl
@[simp, grind =] theorem qReg4D_D_apply (γ : ℝ) (q : (ℝ × ℝ) × (ℝ × ℝ)) :
    qReg4D_D γ q = γ * omegaF4D q * q.1.2 := by rfl

/-- Definitional equality for `qReg4D_E`. -/
theorem qReg4D_E_def (δ : ℝ) (q : (ℝ × ℝ) × (ℝ × ℝ)) :
    qReg4D_E δ q =
      if q.1.1 + omegaF4D q = 0 then 0
      else δ * (1 - q.1.2) * (q.1.1 * omegaF4D q / (q.1.1 + omegaF4D q)) := by rfl

/-- Evaluation lemma for `qReg4D_E`. -/
@[simp, grind =] theorem qReg4D_E_apply (δ : ℝ) (q : (ℝ × ℝ) × (ℝ × ℝ)) :
    qReg4D_E δ q =
      if q.1.1 + omegaF4D q = 0 then 0
      else δ * (1 - q.1.2) * (q.1.1 * omegaF4D q / (q.1.1 + omegaF4D q)) := by rfl

/-- Definitional equality for `qReg4D_F`. -/
theorem qReg4D_F_def (ν : ℝ) (q : (ℝ × ℝ) × (ℝ × ℝ)) :
    qReg4D_F ν q =
      if q.1.1 + omegaF4D q = 0 then 0
      else ν * q.1.2 * (q.1.1 * omegaF4D q / (q.1.1 + omegaF4D q)) := by rfl

/-- Evaluation lemma for `qReg4D_F`. -/
@[simp, grind =] theorem qReg4D_F_apply (ν : ℝ) (q : (ℝ × ℝ) × (ℝ × ℝ)) :
    qReg4D_F ν q =
      if q.1.1 + omegaF4D q = 0 then 0
      else ν * q.1.2 * (q.1.1 * omegaF4D q / (q.1.1 + omegaF4D q)) := by rfl

/-- Rational formula for `qReg4D_E` off the singular boundary `x + Ω_f = 0`. -/
theorem qReg4D_E_of_add_ne_zero (δ : ℝ) {q : (ℝ × ℝ) × (ℝ × ℝ)}
    (hq : q.1.1 + omegaF4D q ≠ 0) :
    qReg4D_E δ q = δ * (1 - q.1.2) * (q.1.1 * omegaF4D q / (q.1.1 + omegaF4D q)) := by
  rw [qReg4D_E_apply, ite_eq_right_iff.mpr fun h ↦ (hq h).elim]

/-- Rational formula for `qReg4D_F` off the singular boundary `x + Ω_f = 0`. -/
theorem qReg4D_F_of_add_ne_zero (ν : ℝ) {q : (ℝ × ℝ) × (ℝ × ℝ)}
    (hq : q.1.1 + omegaF4D q ≠ 0) :
    qReg4D_F ν q = ν * q.1.2 * (q.1.1 * omegaF4D q / (q.1.1 + omegaF4D q)) := by
  rw [qReg4D_F_apply, ite_eq_right_iff.mpr fun h ↦ (hq h).elim]

/-- Evaluation of `qReg4D_E` on the baryon- and radiation-free 2D slice `y_b = y_r = 0`. -/
theorem qReg4D_E_slice_zero (δ : ℝ) (p : ℝ × ℝ) :
    qReg4D_E δ (p, 0) = δ * (1 - p.2) * (p.1 * (1 - p.1)) := by
  have hadd : p.1 + omegaF4D (p, 0) = 1 := by simp [omegaF4D_apply]
  rw [qReg4D_E_of_add_ne_zero δ (by rw [hadd]; exact one_ne_zero), hadd]
  simp [omegaF4D_apply]

/-- Evaluation of `qReg4D_F` on the baryon- and radiation-free 2D slice `y_b = y_r = 0`. -/
theorem qReg4D_F_slice_zero (ν : ℝ) (p : ℝ × ℝ) :
    qReg4D_F ν (p, 0) = ν * p.2 * (p.1 * (1 - p.1)) := by
  have hadd : p.1 + omegaF4D (p, 0) = 1 := by simp [omegaF4D_apply]
  rw [qReg4D_F_of_add_ne_zero ν (by rw [hadd]; exact one_ne_zero), hadd]
  simp [omegaF4D_apply]

private lemma abs_ratio_le_add_of_mem_physicalDomain4D {q : (ℝ × ℝ) × (ℝ × ℝ)}
    (hq : q ∈ physicalDomain4D) :
    |q.1.1 * omegaF4D q / (q.1.1 + omegaF4D q)| ≤ q.1.1 + omegaF4D q := by
  obtain ⟨hx, _, _, hsum, _⟩ := mem_physicalDomain4D_iff.mp hq
  have hω : 0 ≤ omegaF4D q := by rw [omegaF4D_apply]; linarith
  have hadd : 0 ≤ q.1.1 + omegaF4D q := add_nonneg hx hω
  by_cases hz : q.1.1 + omegaF4D q = 0
  · rw [hz, div_zero, abs_zero]
  · have hpos : 0 < q.1.1 + omegaF4D q := lt_of_le_of_ne hadd (Ne.symm hz)
    have hnn : 0 ≤ q.1.1 * omegaF4D q / (q.1.1 + omegaF4D q) := by positivity
    rw [abs_of_nonneg hnn]
    have hle : q.1.1 * omegaF4D q / (q.1.1 + omegaF4D q) ≤ omegaF4D q :=
      (div_le_iff₀ hpos).mpr (by nlinarith [sq_nonneg (omegaF4D q)])
    linarith

private lemma norm_qReg4D_E_le (δ : ℝ) {q : (ℝ × ℝ) × (ℝ × ℝ)} (hq : q ∈ physicalDomain4D) :
    ‖qReg4D_E δ q‖ ≤ |δ| * (q.1.1 + omegaF4D q) := by
  obtain ⟨_, _, _, _, hz⟩ := mem_physicalDomain4D_iff.mp hq
  by_cases hzero : q.1.1 + omegaF4D q = 0
  · rw [qReg4D_E_apply, ite_eq_left_iff.mpr fun h ↦ (h hzero).elim, norm_zero, hzero, mul_zero]
  · rw [qReg4D_E_of_add_ne_zero δ hzero, Real.norm_eq_abs, abs_mul, abs_mul]
    have h1z : |1 - q.1.2| ≤ 1 := by
      rw [abs_of_nonneg (by linarith [hz.2])]; linarith [hz.1]
    have hrat := abs_ratio_le_add_of_mem_physicalDomain4D hq
    calc |δ| * |1 - q.1.2| * |q.1.1 * omegaF4D q / (q.1.1 + omegaF4D q)|
        ≤ |δ| * 1 * (q.1.1 + omegaF4D q) := by gcongr
      _ = |δ| * (q.1.1 + omegaF4D q) := by ring

private lemma norm_qReg4D_F_le (ν : ℝ) {q : (ℝ × ℝ) × (ℝ × ℝ)} (hq : q ∈ physicalDomain4D) :
    ‖qReg4D_F ν q‖ ≤ |ν| * (q.1.1 + omegaF4D q) := by
  obtain ⟨_, _, _, _, hz⟩ := mem_physicalDomain4D_iff.mp hq
  by_cases hzero : q.1.1 + omegaF4D q = 0
  · rw [qReg4D_F_apply, ite_eq_left_iff.mpr fun h ↦ (h hzero).elim, norm_zero, hzero, mul_zero]
  · rw [qReg4D_F_of_add_ne_zero ν hzero, Real.norm_eq_abs, abs_mul, abs_mul]
    have hz1 : |q.1.2| ≤ 1 := by rw [abs_of_nonneg hz.1]; exact hz.2
    have hrat := abs_ratio_le_add_of_mem_physicalDomain4D hq
    calc |ν| * |q.1.2| * |q.1.1 * omegaF4D q / (q.1.1 + omegaF4D q)|
        ≤ |ν| * 1 * (q.1.1 + omegaF4D q) := by gcongr
      _ = |ν| * (q.1.1 + omegaF4D q) := by ring

/-- Along `physicalDomain4D`, `qReg4D_E δ` converges to `0` at every singular boundary point
`q₀` where `q₀.1.1 + omegaF4D q₀ = 0` (`x = 0` and `y_b + y_r = 1`). -/
theorem tendsto_qReg4D_E_of_add_eq_zero (δ : ℝ) {q₀ : (ℝ × ℝ) × (ℝ × ℝ)}
    (hq₀ : q₀.1.1 + omegaF4D q₀ = 0) :
    Tendsto (qReg4D_E δ) (𝓝[physicalDomain4D] q₀) (𝓝 0) := by
  refine squeeze_zero_norm' (eventually_nhdsWithin_of_forall fun _ hq ↦ norm_qReg4D_E_le δ hq) ?_
  have hcont : Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ |δ| * (q.1.1 + omegaF4D q)) := by
    simp only [omegaF4D_apply]; fun_prop
  rw [show (0 : ℝ) = |δ| * (q₀.1.1 + omegaF4D q₀) by rw [hq₀, mul_zero]]
  exact (hcont.continuousAt (x := q₀)).tendsto.mono_left nhdsWithin_le_nhds

/-- Along `physicalDomain4D`, `qReg4D_F ν` converges to `0` at every singular boundary point
`q₀` where `q₀.1.1 + omegaF4D q₀ = 0` (`x = 0` and `y_b + y_r = 1`). -/
theorem tendsto_qReg4D_F_of_add_eq_zero (ν : ℝ) {q₀ : (ℝ × ℝ) × (ℝ × ℝ)}
    (hq₀ : q₀.1.1 + omegaF4D q₀ = 0) :
    Tendsto (qReg4D_F ν) (𝓝[physicalDomain4D] q₀) (𝓝 0) := by
  refine squeeze_zero_norm' (eventually_nhdsWithin_of_forall fun _ hq ↦ norm_qReg4D_F_le ν hq) ?_
  have hcont : Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ |ν| * (q.1.1 + omegaF4D q)) := by
    simp only [omegaF4D_apply]; fun_prop
  rw [show (0 : ℝ) = |ν| * (q₀.1.1 + omegaF4D q₀) by rw [hq₀, mul_zero]]
  exact (hcont.continuousAt (x := q₀)).tendsto.mono_left nhdsWithin_le_nhds

/-- Global continuity of the piecewise extension `qReg4D_E δ` on `physicalDomain4D`. -/
theorem continuousOn_qReg4D_E (δ : ℝ) : ContinuousOn (qReg4D_E δ) physicalDomain4D := by
  intro q₀ _
  by_cases hzero : q₀.1.1 + omegaF4D q₀ = 0
  · rw [ContinuousWithinAt, qReg4D_E_apply, ite_eq_left_iff.mpr fun h ↦ (h hzero).elim]
    exact tendsto_qReg4D_E_of_add_eq_zero δ hzero
  · let U : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {q | q.1.1 + omegaF4D q ≠ 0}
    let f : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun q ↦
      δ * (1 - q.1.2) * (q.1.1 * omegaF4D q / (q.1.1 + omegaF4D q))
    have hU : IsOpen U := isOpen_ne.preimage (by simp only [omegaF4D_apply]; fun_prop)
    have hcont : ContinuousAt f q₀ := by
      dsimp [f]
      simp only [omegaF4D_apply] at hzero ⊢
      fun_prop (disch := exact hzero)
    have heq : qReg4D_E δ =ᶠ[𝓝 q₀] f :=
      Eventually.mono (hU.mem_nhds hzero) fun _ hq ↦ qReg4D_E_of_add_ne_zero δ hq
    exact (hcont.congr_of_eventuallyEq heq).continuousWithinAt

/-- Global continuity of the piecewise extension `qReg4D_F ν` on `physicalDomain4D`. -/
theorem continuousOn_qReg4D_F (ν : ℝ) : ContinuousOn (qReg4D_F ν) physicalDomain4D := by
  intro q₀ _
  by_cases hzero : q₀.1.1 + omegaF4D q₀ = 0
  · rw [ContinuousWithinAt, qReg4D_F_apply, ite_eq_left_iff.mpr fun h ↦ (h hzero).elim]
    exact tendsto_qReg4D_F_of_add_eq_zero ν hzero
  · let U : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {q | q.1.1 + omegaF4D q ≠ 0}
    let f : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun q ↦
      ν * q.1.2 * (q.1.1 * omegaF4D q / (q.1.1 + omegaF4D q))
    have hU : IsOpen U := isOpen_ne.preimage (by simp only [omegaF4D_apply]; fun_prop)
    have hcont : ContinuousAt f q₀ := by
      dsimp [f]
      simp only [omegaF4D_apply] at hzero ⊢
      fun_prop (disch := exact hzero)
    have heq : qReg4D_F ν =ᶠ[𝓝 q₀] f :=
      Eventually.mono (hU.mem_nhds hzero) fun _ hq ↦ qReg4D_F_of_add_ne_zero ν hq
    exact (hcont.congr_of_eventuallyEq heq).continuousWithinAt

/-- Regularized 4D vector field for Model A (`Q = μ H ρ_dm`). -/
noncomputable def vf4D_A (w α μ : ℝ) : (ℝ × ℝ) × (ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ) :=
  vf4D w α (qReg4D_A μ)
/-- Regularized 4D vector field for Model B (`Q = Γ ρ_dm`). -/
noncomputable def vf4D_B (w α β : ℝ) : (ℝ × ℝ) × (ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ) :=
  vf4D w α (qReg4D_B β)
/-- Regularized 4D vector field for Model C (`Q = ξ H ρ_f`). -/
noncomputable def vf4D_C (w α ξ : ℝ) : (ℝ × ℝ) × (ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ) :=
  vf4D w α (qReg4D_C ξ)
/-- Regularized 4D vector field for Model D (`Q = Γ̃ ρ_f`). -/
noncomputable def vf4D_D (w α γ : ℝ) : (ℝ × ℝ) × (ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ) :=
  vf4D w α (qReg4D_D γ)
/-- Regularized 4D vector field for Model E (`Q = δ H ρ_dm ρ_f / (ρ_dm + ρ_f)`). -/
noncomputable def vf4D_E (w α δ : ℝ) : (ℝ × ℝ) × (ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ) :=
  vf4D w α (qReg4D_E δ)
/-- Regularized 4D vector field for Model F (`Q = Γ̄ ρ_dm ρ_f / (ρ_dm + ρ_f)`). -/
noncomputable def vf4D_F (w α ν : ℝ) : (ℝ × ℝ) × (ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ) :=
  vf4D w α (qReg4D_F ν)

theorem vf4D_A_def (w α μ : ℝ) (q : (ℝ × ℝ) × (ℝ × ℝ)) :
    vf4D_A w α μ q = vf4D w α (qReg4D_A μ) q := by rfl
@[simp, grind =] theorem vf4D_A_apply (w α μ : ℝ) (q : (ℝ × ℝ) × (ℝ × ℝ)) :
    vf4D_A w α μ q = vf4D w α (qReg4D_A μ) q := by rfl
theorem vf4D_B_def (w α β : ℝ) (q : (ℝ × ℝ) × (ℝ × ℝ)) :
    vf4D_B w α β q = vf4D w α (qReg4D_B β) q := by rfl
@[simp, grind =] theorem vf4D_B_apply (w α β : ℝ) (q : (ℝ × ℝ) × (ℝ × ℝ)) :
    vf4D_B w α β q = vf4D w α (qReg4D_B β) q := by rfl
theorem vf4D_C_def (w α ξ : ℝ) (q : (ℝ × ℝ) × (ℝ × ℝ)) :
    vf4D_C w α ξ q = vf4D w α (qReg4D_C ξ) q := by rfl
@[simp, grind =] theorem vf4D_C_apply (w α ξ : ℝ) (q : (ℝ × ℝ) × (ℝ × ℝ)) :
    vf4D_C w α ξ q = vf4D w α (qReg4D_C ξ) q := by rfl
theorem vf4D_D_def (w α γ : ℝ) (q : (ℝ × ℝ) × (ℝ × ℝ)) :
    vf4D_D w α γ q = vf4D w α (qReg4D_D γ) q := by rfl
@[simp, grind =] theorem vf4D_D_apply (w α γ : ℝ) (q : (ℝ × ℝ) × (ℝ × ℝ)) :
    vf4D_D w α γ q = vf4D w α (qReg4D_D γ) q := by rfl
theorem vf4D_E_def (w α δ : ℝ) (q : (ℝ × ℝ) × (ℝ × ℝ)) :
    vf4D_E w α δ q = vf4D w α (qReg4D_E δ) q := by rfl
@[simp, grind =] theorem vf4D_E_apply (w α δ : ℝ) (q : (ℝ × ℝ) × (ℝ × ℝ)) :
    vf4D_E w α δ q = vf4D w α (qReg4D_E δ) q := by rfl
theorem vf4D_F_def (w α ν : ℝ) (q : (ℝ × ℝ) × (ℝ × ℝ)) :
    vf4D_F w α ν q = vf4D w α (qReg4D_F ν) q := by rfl
@[simp, grind =] theorem vf4D_F_apply (w α ν : ℝ) (q : (ℝ × ℝ) × (ℝ × ℝ)) :
    vf4D_F w α ν q = vf4D w α (qReg4D_F ν) q := by rfl

end Papers.arxiv_2604_21770
