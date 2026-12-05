module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lee Ricketson, Jingwei Hu, "An explicit,
   energy-conserving particle-in-cell scheme for relativistic plasmas", arXiv:2605.18542 (v1),
   https://arxiv.org/abs/2605.18542v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_18542.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Local Per-Particle Constrained Optimization and Analytic Velocity Scaling

This module formalizes the per-particle constrained optimization problems underlying both the
relativistic and non-relativistic explicit energy-conserving particle-in-cell schemes of
Ricketson and Hu (`arXiv:2605.18542v1`), together with their closed-form analytic solutions.

## Main declarations

- `energyTargetGamma`, `EnergyConstraint`: Relativistic energy-conservation constraint
  $(\gamma(\mathbf{u}) - \gamma^n) c^2 =
  \langle \mathbf{v}^*, \mathbf{u}^\dagger - \mathbf{u}^n \rangle$.
- `exists_energyConstraint_iff`: Exact feasibility criterion $1 \le \gamma_{\mathrm{target}}$.
- `relDelta`, `relGammaFactor`, `relGammaFactorAlt`, `relOptVelocity`: Analytic relativistic
  scaling factor $\Gamma^n$, perturbation $\delta$, and candidate minimizer
  $G^r(\mathbf{u}^n, \mathbf{u}^*, \mathbf{u}^\dagger) = \Gamma^n \mathbf{u}^\dagger$.
- `relOptVelocity_satisfies_constraint`, `relOptVelocity_minimizes_sq_dist`,
  `relOptVelocity_unique_minimizer`: Feasibility, global optimality, and uniqueness of $G^r$.
- `lagrange_stationarity_iff`: Lagrange multiplier stationarity condition yielding collinearity
  with $\mathbf{u}^\dagger$.
- `classicalGammaFactor`, `classicalOptVelocity`, `ClassicalEnergyConstraint`,
  `classicalOptVelocity_satisfies_constraint`, `classicalOptVelocity_minimizes_sq_dist`,
  `classicalOptVelocity_unique_minimizer`: Non-relativistic optimization problem and analytic
  scaling factor.

## Source correspondence

- `main.tex`, Section 2.5 (`eq:EMbasic`, `eq:nonrel_opt_def`,
  `eq:particle_id`, `eq:classical_gamma`) and Section 3 (`eq:opt_prob`, `eq:delta_def`,
  `eq:Gamma_formula`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2605_18542

open scoped RealInnerProductSpace

public section

/-! ### Relativistic energy target and constraint -/

/-- Target Lorentz factor
$\gamma^n + \langle \mathbf{v}^*, \mathbf{u}^\dagger - \mathbf{u}^n \rangle / c^2$
imposed by single-particle relativistic energy conservation. -/
noncomputable def energyTargetGamma (c : ℝ) (un ustar udag : Vec3) : ℝ :=
  lorentzFactor c un + ⟪properToVel c ustar, udag - un⟫ / c ^ 2

lemma energyTargetGamma_def (c : ℝ) (un ustar udag : Vec3) :
    energyTargetGamma c un ustar udag =
      lorentzFactor c un + ⟪properToVel c ustar, udag - un⟫ / c ^ 2 := by
  unfold energyTargetGamma; rfl

/-- Single-particle relativistic energy-conservation constraint
$\langle \mathbf{v}^*, \mathbf{u}^\dagger - \mathbf{u}^n \rangle =
(\gamma(\mathbf{u}) - \gamma(\mathbf{u}^n)) c^2$. -/
def EnergyConstraint (c : ℝ) (un ustar udag u : Vec3) : Prop :=
  ⟪properToVel c ustar, udag - un⟫ = (lorentzFactor c u - lorentzFactor c un) * c ^ 2

lemma energyConstraint_iff (c : ℝ) (un ustar udag u : Vec3) :
    EnergyConstraint c un ustar udag u ↔
      ⟪properToVel c ustar, udag - un⟫ = (lorentzFactor c u - lorentzFactor c un) * c ^ 2 := by
  unfold EnergyConstraint; rfl

/-- For $c \ne 0$, the relativistic energy constraint holds for $\mathbf{u}$ if and only if
$\gamma(\mathbf{u}) = \gamma_{\mathrm{target}}$. -/
theorem energyConstraint_iff_lorentzFactor_eq {c : ℝ} (hc : c ≠ 0) (un ustar udag u : Vec3) :
    EnergyConstraint c un ustar udag u ↔
      lorentzFactor c u = energyTargetGamma c un ustar udag := by
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  rw [energyConstraint_iff, energyTargetGamma_def]
  constructor
  · intro h
    rw [h]
    field_simp [hc2]
    ring
  · intro h
    rw [h]
    field_simp [hc2]
    ring

/-- Any vector satisfying the relativistic energy constraint has squared Euclidean norm
$c^2 (\gamma_{\mathrm{target}}^2 - 1)$ when $c \ne 0$. -/
lemma norm_sq_of_energyConstraint {c : ℝ} (hc : c ≠ 0) {un ustar udag u : Vec3}
    (hu : EnergyConstraint c un ustar udag u) :
    ‖u‖ ^ 2 = c ^ 2 * (energyTargetGamma c un ustar udag ^ 2 - 1) := by
  rw [energyConstraint_iff_lorentzFactor_eq hc] at hu
  have hsq := sq_lorentzFactor c u
  rw [hu] at hsq
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have hdiv : ‖u‖ ^ 2 / c ^ 2 = energyTargetGamma c un ustar udag ^ 2 - 1 := by linarith
  calc
    ‖u‖ ^ 2 = (‖u‖ ^ 2 / c ^ 2) * c ^ 2 := by field_simp [hc2]
    _ = (energyTargetGamma c un ustar udag ^ 2 - 1) * c ^ 2 := by rw [hdiv]
    _ = c ^ 2 * (energyTargetGamma c un ustar udag ^ 2 - 1) := by ring

/-- A real proper velocity $\mathbf{u} \in \mathbb{R}^3$ satisfying the relativistic energy
constraint exists if and only if $1 \le \gamma_{\mathrm{target}}$. -/
theorem exists_energyConstraint_iff {c : ℝ} (hc : 0 < c) (un ustar udag : Vec3) :
    (∃ u : Vec3, EnergyConstraint c un ustar udag u) ↔
      1 ≤ energyTargetGamma c un ustar udag := by
  constructor
  · rintro ⟨u, hu⟩
    rw [energyConstraint_iff_lorentzFactor_eq (ne_of_gt hc)] at hu
    rw [← hu]
    exact one_le_lorentzFactor c u
  · intro hge
    set γt := energyTargetGamma c un ustar udag
    let e : Vec3 := WithLp.toLp 2 ![1, 0, 0]
    have he_sq : ‖e‖ ^ 2 = 1 := by
      rw [norm_sq_eq_dotProduct]
      simp [e, dotProduct, Fin.sum_univ_three]
    have he_norm : ‖e‖ = 1 := by nlinarith [norm_nonneg e]
    have hrad : 0 ≤ γt ^ 2 - 1 := by nlinarith
    set r := c * Real.sqrt (γt ^ 2 - 1)
    have hr_nonneg : 0 ≤ r := mul_nonneg (le_of_lt hc) (Real.sqrt_nonneg _)
    refine ⟨r • e, ?_⟩
    rw [energyConstraint_iff_lorentzFactor_eq (ne_of_gt hc)]
    have hu_sq : ‖r • e‖ ^ 2 = c ^ 2 * (γt ^ 2 - 1) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr_nonneg, he_norm, mul_one]
      dsimp only [r]
      rw [mul_pow, Real.sq_sqrt hrad]
    have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hc)
    rw [lorentzFactor_def, hu_sq]
    have hinside : 1 + c ^ 2 * (γt ^ 2 - 1) / c ^ 2 = γt ^ 2 := by
      field_simp [hc2]
      ring
    rw [hinside, Real.sqrt_sq (by linarith)]

/-- Summing single-particle relativistic energy constraints with particle weights $w_p$ yields the
global kinetic-energy increment identity. -/
theorem sum_rel_energyConstraint {ι_p : Type*} [Fintype ι_p] {c : ℝ}
    (w : ι_p → ℝ) (un ustar udag unext : ι_p → Vec3)
    (hcon : ∀ p : ι_p, EnergyConstraint c (un p) (ustar p) (udag p) (unext p)) :
    ∑ p : ι_p, w p * c ^ 2 * (lorentzFactor c (unext p) - lorentzFactor c (un p)) =
      ∑ p : ι_p, w p * ⟪properToVel c (ustar p), udag p - un p⟫ := by
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hp := (energyConstraint_iff c (un p) (ustar p) (udag p) (unext p)).mp (hcon p)
  rw [hp]
  ring

/-! ### Perturbation $\delta$, scaling factor $\Gamma^n$, and candidate minimizer $G^r$ -/

/-- Dimensionless energy-error perturbation
$\delta = \langle \mathbf{v}^* -
\frac{\mathbf{u}^\dagger + \mathbf{u}^n}{\gamma^\dagger + \gamma^n},
\frac{\mathbf{u}^\dagger - \mathbf{u}^n}{c^2} \rangle$. -/
noncomputable def relDelta (c : ℝ) (un ustar udag : Vec3) : ℝ :=
  ⟪properToVel c ustar - (lorentzFactor c udag + lorentzFactor c un)⁻¹ • (udag + un),
    (c ^ 2)⁻¹ • (udag - un)⟫

lemma relDelta_def (c : ℝ) (un ustar udag : Vec3) :
    relDelta c un ustar udag =
      ⟪properToVel c ustar - (lorentzFactor c udag + lorentzFactor c un)⁻¹ • (udag + un),
        (c ^ 2)⁻¹ • (udag - un)⟫ := by
  unfold relDelta; rfl

/-- Decomposition $\gamma_{\mathrm{target}} = \gamma(\mathbf{u}^\dagger) + \delta$ for $c \ne 0$. -/
theorem energyTargetGamma_eq_lorentzFactor_add_relDelta {c : ℝ} (hc : c ≠ 0)
    (un ustar udag : Vec3) :
    energyTargetGamma c un ustar udag = lorentzFactor c udag + relDelta c un ustar udag := by
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have hγsum_pos : 0 < lorentzFactor c udag + lorentzFactor c un := by
    linarith [lorentzFactor_pos c udag, lorentzFactor_pos c un]
  have hγsum_ne : lorentzFactor c udag + lorentzFactor c un ≠ 0 := ne_of_gt hγsum_pos
  have hinner_diff : ⟪udag + un, udag - un⟫ = ‖udag‖ ^ 2 - ‖un‖ ^ 2 := by
    rw [inner_add_left, inner_sub_right, inner_sub_right, real_inner_comm un udag,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    ring
  have hnorm_diff : (‖udag‖ ^ 2 - ‖un‖ ^ 2) / c ^ 2 =
      (lorentzFactor c udag + lorentzFactor c un) *
        (lorentzFactor c udag - lorentzFactor c un) := by
    have h1 := sq_lorentzFactor c udag
    have h2 := sq_lorentzFactor c un
    calc
      (‖udag‖ ^ 2 - ‖un‖ ^ 2) / c ^ 2 = ‖udag‖ ^ 2 / c ^ 2 - ‖un‖ ^ 2 / c ^ 2 := by ring
      _ = lorentzFactor c udag ^ 2 - lorentzFactor c un ^ 2 := by linarith
      _ = (lorentzFactor c udag + lorentzFactor c un) *
            (lorentzFactor c udag - lorentzFactor c un) := by ring
  rw [energyTargetGamma_def, relDelta_def, inner_sub_left, inner_smul_left, inner_smul_right,
    inner_smul_right, starRingEnd_apply, star_trivial, hinner_diff]
  have hterm : (lorentzFactor c udag + lorentzFactor c un)⁻¹ *
      ((c ^ 2)⁻¹ * (‖udag‖ ^ 2 - ‖un‖ ^ 2)) = lorentzFactor c udag - lorentzFactor c un := by
    calc
      (lorentzFactor c udag + lorentzFactor c un)⁻¹ *
          ((c ^ 2)⁻¹ * (‖udag‖ ^ 2 - ‖un‖ ^ 2))
          = (lorentzFactor c udag + lorentzFactor c un)⁻¹ *
              ((‖udag‖ ^ 2 - ‖un‖ ^ 2) / c ^ 2) := by ring
      _ = (lorentzFactor c udag + lorentzFactor c un)⁻¹ *
            ((lorentzFactor c udag + lorentzFactor c un) *
              (lorentzFactor c udag - lorentzFactor c un)) := by rw [hnorm_diff]
      _ = lorentzFactor c udag - lorentzFactor c un := by
          field_simp [hγsum_ne]
  rw [hterm]
  ring

/-- Feasibility threshold in terms of $\delta$: $1 \le \gamma_{\mathrm{target}}$ if and only if
$1 - \gamma(\mathbf{u}^\dagger) \le \delta$ when $c \ne 0$. -/
theorem one_le_energyTargetGamma_iff_relDelta {c : ℝ} (hc : c ≠ 0) (un ustar udag : Vec3) :
    1 ≤ energyTargetGamma c un ustar udag ↔
      1 - lorentzFactor c udag ≤ relDelta c un ustar udag := by
  rw [energyTargetGamma_eq_lorentzFactor_add_relDelta hc]
  constructor <;> intro h <;> linarith

/-- Explicit relativistic velocity scaling factor
$\Gamma^n = \frac{c}{\|\mathbf{u}^\dagger\|} \sqrt{\gamma_{\mathrm{target}}^2 - 1}$. -/
noncomputable def relGammaFactor (c : ℝ) (un ustar udag : Vec3) : ℝ :=
  (c / ‖udag‖) * Real.sqrt (energyTargetGamma c un ustar udag ^ 2 - 1)

lemma relGammaFactor_def (c : ℝ) (un ustar udag : Vec3) :
    relGammaFactor c un ustar udag =
      (c / ‖udag‖) * Real.sqrt (energyTargetGamma c un ustar udag ^ 2 - 1) := by
  unfold relGammaFactor; rfl

/-- Perturbative form of the relativistic scaling factor
$\Gamma^n = \sqrt{1 + \frac{2 \delta \gamma^\dagger + \delta^2}{(\gamma^\dagger)^2 - 1}}$. -/
noncomputable def relGammaFactorAlt (c : ℝ) (un ustar udag : Vec3) : ℝ :=
  Real.sqrt (1 + (2 * relDelta c un ustar udag * lorentzFactor c udag +
    relDelta c un ustar udag ^ 2) / (lorentzFactor c udag ^ 2 - 1))

lemma relGammaFactorAlt_def (c : ℝ) (un ustar udag : Vec3) :
    relGammaFactorAlt c un ustar udag =
      Real.sqrt (1 + (2 * relDelta c un ustar udag * lorentzFactor c udag +
        relDelta c un ustar udag ^ 2) / (lorentzFactor c udag ^ 2 - 1)) := by
  unfold relGammaFactorAlt; rfl

/-- Equivalence of the two closed-form expressions for $\Gamma^n$ whenever $c > 0$ and
$\mathbf{u}^\dagger \ne \mathbf{0}$. -/
theorem relGammaFactor_eq_alt {c : ℝ} (hc : 0 < c) {un ustar udag : Vec3} (hudag : udag ≠ 0) :
    relGammaFactor c un ustar udag = relGammaFactorAlt c un ustar udag := by
  have hnorm_pos : 0 < ‖udag‖ := norm_pos_iff.mpr hudag
  have hnorm_ne : ‖udag‖ ≠ 0 := ne_of_gt hnorm_pos
  have hc_ne : c ≠ 0 := ne_of_gt hc
  have hc2_ne : c ^ 2 ≠ 0 := pow_ne_zero 2 hc_ne
  have hratio_nonneg : 0 ≤ c / ‖udag‖ := div_nonneg (le_of_lt hc) (le_of_lt hnorm_pos)
  have hγ_sub : lorentzFactor c udag ^ 2 - 1 = ‖udag‖ ^ 2 / c ^ 2 := by
    linarith [sq_lorentzFactor c udag]
  have hγ_sub_ne : lorentzFactor c udag ^ 2 - 1 ≠ 0 := by
    rw [hγ_sub]
    exact div_ne_zero (pow_ne_zero 2 hnorm_ne) hc2_ne
  rw [relGammaFactor_def, relGammaFactorAlt_def,
    ← Real.sqrt_sq hratio_nonneg, ← Real.sqrt_mul (sq_nonneg (c / ‖udag‖))]
  congr 1
  rw [energyTargetGamma_eq_lorentzFactor_add_relDelta hc_ne]
  have hprod : (c / ‖udag‖) ^ 2 * (lorentzFactor c udag ^ 2 - 1) = 1 := by
    rw [hγ_sub]
    field_simp [hnorm_ne, hc2_ne]
  have hnum : (lorentzFactor c udag + relDelta c un ustar udag) ^ 2 - 1 =
      (lorentzFactor c udag ^ 2 - 1) +
        (2 * relDelta c un ustar udag * lorentzFactor c udag +
          relDelta c un ustar udag ^ 2) := by
    ring
  calc
    (c / ‖udag‖) ^ 2 * ((lorentzFactor c udag + relDelta c un ustar udag) ^ 2 - 1)
        = (c / ‖udag‖) ^ 2 * ((lorentzFactor c udag ^ 2 - 1) +
            (2 * relDelta c un ustar udag * lorentzFactor c udag +
              relDelta c un ustar udag ^ 2)) := by rw [hnum]
    _ = (c / ‖udag‖) ^ 2 * (lorentzFactor c udag ^ 2 - 1) +
          ((c / ‖udag‖) ^ 2 * (lorentzFactor c udag ^ 2 - 1)) *
            ((2 * relDelta c un ustar udag * lorentzFactor c udag +
              relDelta c un ustar udag ^ 2) / (lorentzFactor c udag ^ 2 - 1)) := by
          field_simp [hγ_sub_ne]
    _ = 1 + (2 * relDelta c un ustar udag * lorentzFactor c udag +
          relDelta c un ustar udag ^ 2) / (lorentzFactor c udag ^ 2 - 1) := by
          rw [hprod, one_mul]

/-- Candidate minimizer
$G^r(\mathbf{u}^n, \mathbf{u}^*, \mathbf{u}^\dagger) = \Gamma^n \mathbf{u}^\dagger$. -/
noncomputable def relOptVelocity (c : ℝ) (un ustar udag : Vec3) : Vec3 :=
  relGammaFactor c un ustar udag • udag

lemma relOptVelocity_def (c : ℝ) (un ustar udag : Vec3) :
    relOptVelocity c un ustar udag = relGammaFactor c un ustar udag • udag := by
  unfold relOptVelocity; rfl

/-! ### Feasibility, global optimality, uniqueness, and Lagrange stationarity -/

/-- Non-negativity of the scaling factor $\Gamma^n$ for $c \ge 0$. -/
lemma relGammaFactor_nonneg {c : ℝ} (hc : 0 ≤ c) (un ustar udag : Vec3) :
    0 ≤ relGammaFactor c un ustar udag := by
  rw [relGammaFactor_def]
  exact mul_nonneg (div_nonneg hc (norm_nonneg udag)) (Real.sqrt_nonneg _)

/-- Squared norm of the candidate minimizer $G^r(\mathbf{u}^n, \mathbf{u}^*, \mathbf{u}^\dagger)$
in the feasible regime $1 \le \gamma_{\mathrm{target}}$. -/
theorem norm_relOptVelocity_sq {c : ℝ} (hc : 0 < c) {un ustar udag : Vec3}
    (hudag : udag ≠ 0) (hfeas : 1 ≤ energyTargetGamma c un ustar udag) :
    ‖relOptVelocity c un ustar udag‖ ^ 2 =
      c ^ 2 * (energyTargetGamma c un ustar udag ^ 2 - 1) := by
  have hnorm_ne : ‖udag‖ ≠ 0 := norm_ne_zero_iff.mpr hudag
  have hrad : 0 ≤ energyTargetGamma c un ustar udag ^ 2 - 1 := by nlinarith
  rw [relOptVelocity_def, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (relGammaFactor_nonneg (le_of_lt hc) un ustar udag), relGammaFactor_def]
  have hcancel : (c / ‖udag‖) * Real.sqrt (energyTargetGamma c un ustar udag ^ 2 - 1) * ‖udag‖ =
      c * Real.sqrt (energyTargetGamma c un ustar udag ^ 2 - 1) := by
    field_simp [hnorm_ne]
  rw [hcancel, mul_pow, Real.sq_sqrt hrad]

/-- Whenever $c > 0$, $\mathbf{u}^\dagger \ne \mathbf{0}$, and $1 \le \gamma_{\mathrm{target}}$,
the explicit vector $G^r(\mathbf{u}^n, \mathbf{u}^*, \mathbf{u}^\dagger)$ satisfies the
relativistic energy constraint. -/
theorem relOptVelocity_satisfies_constraint {c : ℝ} (hc : 0 < c) {un ustar udag : Vec3}
    (hudag : udag ≠ 0) (hfeas : 1 ≤ energyTargetGamma c un ustar udag) :
    EnergyConstraint c un ustar udag (relOptVelocity c un ustar udag) := by
  rw [energyConstraint_iff_lorentzFactor_eq (ne_of_gt hc)]
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hc)
  rw [lorentzFactor_def, norm_relOptVelocity_sq hc hudag hfeas]
  have hinside : 1 + c ^ 2 * (energyTargetGamma c un ustar udag ^ 2 - 1) / c ^ 2 =
      energyTargetGamma c un ustar udag ^ 2 := by
    field_simp [hc2]
    ring
  rw [hinside, Real.sqrt_sq (by linarith)]

/-- Global optimality of $G^r(\mathbf{u}^n, \mathbf{u}^*, \mathbf{u}^\dagger)$: among all
vectors $\mathbf{u}$ satisfying the relativistic energy constraint, $G^r$ minimizes
$\|\mathbf{u} - \mathbf{u}^\dagger\|^2$. -/
theorem relOptVelocity_minimizes_sq_dist {c : ℝ} (hc : 0 < c) {un ustar udag u : Vec3}
    (hudag : udag ≠ 0) (hfeas : 1 ≤ energyTargetGamma c un ustar udag)
    (hu : EnergyConstraint c un ustar udag u) :
    ‖relOptVelocity c un ustar udag - udag‖ ^ 2 ≤ ‖u - udag‖ ^ 2 := by
  set uopt := relOptVelocity c un ustar udag
  have huopt_sq : ‖uopt‖ ^ 2 = c ^ 2 * (energyTargetGamma c un ustar udag ^ 2 - 1) :=
    norm_relOptVelocity_sq hc hudag hfeas
  have hu_sq : ‖u‖ ^ 2 = ‖uopt‖ ^ 2 := by
    rw [norm_sq_of_energyConstraint (ne_of_gt hc) hu, huopt_sq]
  have hu_norm : ‖u‖ = ‖uopt‖ := by nlinarith [norm_nonneg u, norm_nonneg uopt]
  have hΓ_nonneg : 0 ≤ relGammaFactor c un ustar udag :=
    relGammaFactor_nonneg (le_of_lt hc) un ustar udag
  have huopt_norm : ‖uopt‖ = relGammaFactor c un ustar udag * ‖udag‖ := by
    rw [show uopt = relGammaFactor c un ustar udag • udag by exact relOptVelocity_def _ _ _ _,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg hΓ_nonneg]
  have hinner_uopt : ⟪uopt, udag⟫ = ‖uopt‖ * ‖udag‖ := by
    conv_lhs =>
      rw [show uopt = relGammaFactor c un ustar udag • udag by exact relOptVelocity_def _ _ _ _,
        inner_smul_left, starRingEnd_apply, star_trivial, real_inner_self_eq_norm_sq]
    rw [huopt_norm]
    ring
  have hinner_le : ⟪u, udag⟫ ≤ ⟪uopt, udag⟫ := by
    rw [hinner_uopt, ← hu_norm]
    exact real_inner_le_norm u udag
  rw [norm_sub_sq_real uopt udag, norm_sub_sq_real u udag, hu_sq]
  linarith

/-- Strict uniqueness of the minimizer $G^r(\mathbf{u}^n, \mathbf{u}^*, \mathbf{u}^\dagger)$
when $1 < \gamma_{\mathrm{target}}$ (so the target energy sphere has positive radius). -/
theorem relOptVelocity_unique_minimizer {c : ℝ} (hc : 0 < c) {un ustar udag u : Vec3}
    (hudag : udag ≠ 0) (hgt : 1 < energyTargetGamma c un ustar udag)
    (hu : EnergyConstraint c un ustar udag u)
    (hmin : ‖u - udag‖ ^ 2 ≤ ‖relOptVelocity c un ustar udag - udag‖ ^ 2) :
    u = relOptVelocity c un ustar udag := by
  set uopt := relOptVelocity c un ustar udag
  have hfeas : 1 ≤ energyTargetGamma c un ustar udag := le_of_lt hgt
  have hle := relOptVelocity_minimizes_sq_dist hc hudag hfeas hu
  have heq_dist : ‖u - udag‖ ^ 2 = ‖uopt - udag‖ ^ 2 := le_antisymm hmin hle
  have huopt_sq : ‖uopt‖ ^ 2 = c ^ 2 * (energyTargetGamma c un ustar udag ^ 2 - 1) :=
    norm_relOptVelocity_sq hc hudag hfeas
  have hu_sq : ‖u‖ ^ 2 = ‖uopt‖ ^ 2 := by
    rw [norm_sq_of_energyConstraint (ne_of_gt hc) hu, huopt_sq]
  have hinner_eq : ⟪u, udag⟫ = ⟪uopt, udag⟫ := by
    rw [norm_sub_sq_real u udag, norm_sub_sq_real uopt udag, hu_sq] at heq_dist
    linarith
  have hdiff_sq : ‖u - uopt‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real u uopt, hu_sq]
    have hu_uopt : ⟪u, uopt⟫ = ‖uopt‖ ^ 2 := by
      conv_lhs =>
        rw [show uopt = relGammaFactor c un ustar udag • udag by exact relOptVelocity_def _ _ _ _,
          inner_smul_right, hinner_eq]
      rw [show uopt = relGammaFactor c un ustar udag • udag by exact relOptVelocity_def _ _ _ _,
        inner_smul_left, starRingEnd_apply, star_trivial, real_inner_self_eq_norm_sq,
        norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (relGammaFactor_nonneg (le_of_lt hc) un ustar udag)]
      ring
    linarith
  have hdiff_norm : ‖u - uopt‖ = 0 := sq_eq_zero_iff.mp hdiff_sq
  exact sub_eq_zero.mp (norm_eq_zero.mp hdiff_norm)

/-- Lagrange multiplier stationarity equation for the constrained minimization problem,
showing that canceling $c^2 \ne 0$ in $\nabla_{\mathbf{u}} \mathcal{L} = \mathbf{0}$ yields
$(1 - \lambda / \gamma(\mathbf{u}^{n+1})) \mathbf{u}^{n+1} = \mathbf{u}^\dagger$. -/
theorem lagrange_stationarity_iff {c lam : ℝ} (hc : c ≠ 0) (unew udag : Vec3) :
    (unew - udag) - (lam * c ^ 2 / (c ^ 2 * lorentzFactor c unew)) • unew = 0 ↔
      (1 - lam / lorentzFactor c unew) • unew = udag := by
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have hcancel : lam * c ^ 2 / (c ^ 2 * lorentzFactor c unew) = lam / lorentzFactor c unew := by
    rw [mul_comm lam (c ^ 2), mul_div_mul_left _ _ hc2]
  rw [hcancel, sub_smul, one_smul, sub_right_comm, sub_eq_zero]

/-- Any nonzero scalar multiple $\mathbf{u}^{n+1} = \Gamma \mathbf{u}^\dagger$ solves the
Lagrange multiplier stationarity equation with
$\lambda = \gamma(\mathbf{u}^{n+1}) (1 - \Gamma^{-1})$. -/
theorem lagrange_multiplier_exists {c Γ : ℝ} (hΓ : Γ ≠ 0) (udag : Vec3) :
    ∃ lam : ℝ, (1 - lam / lorentzFactor c (Γ • udag)) • (Γ • udag) = udag := by
  refine ⟨lorentzFactor c (Γ • udag) * (1 - Γ⁻¹), ?_⟩
  have hγ : lorentzFactor c (Γ • udag) ≠ 0 := ne_of_gt (lorentzFactor_pos c (Γ • udag))
  rw [mul_div_cancel_left₀ _ hγ, sub_sub_cancel, smul_smul, inv_mul_cancel₀ hΓ, one_smul]

/-! ### Non-relativistic optimization problem and analytic solution -/

/-- Non-relativistic velocity scaling factor
$\Gamma^n = \sqrt{1 + 2 \frac{\langle \mathbf{v}^* -
\frac{1}{2}(\mathbf{v}^\dagger + \mathbf{v}^n), \mathbf{v}^\dagger - \mathbf{v}^n \rangle}
{\|\mathbf{v}^\dagger\|^2}}$. -/
noncomputable def classicalGammaFactor (vn vstar vdag : Vec3) : ℝ :=
  Real.sqrt (1 + 2 * ⟪vstar - ((1 : ℝ) / 2) • (vdag + vn), vdag - vn⟫ / ‖vdag‖ ^ 2)

lemma classicalGammaFactor_def (vn vstar vdag : Vec3) :
    classicalGammaFactor vn vstar vdag =
      Real.sqrt (1 + 2 * ⟪vstar - ((1 : ℝ) / 2) • (vdag + vn), vdag - vn⟫ / ‖vdag‖ ^ 2) := by
  unfold classicalGammaFactor; rfl

/-- Candidate minimizer $\mathbf{v}^{n+1} = \Gamma^n \mathbf{v}^\dagger$ for the non-relativistic
energy-conserving optimization problem. -/
noncomputable def classicalOptVelocity (vn vstar vdag : Vec3) : Vec3 :=
  classicalGammaFactor vn vstar vdag • vdag

lemma classicalOptVelocity_def (vn vstar vdag : Vec3) :
    classicalOptVelocity vn vstar vdag = classicalGammaFactor vn vstar vdag • vdag := by
  unfold classicalOptVelocity; rfl

/-- Single-particle non-relativistic kinetic-energy increment constraint
$\frac{1}{2} \|\mathbf{v}\|^2 - \frac{1}{2} \|\mathbf{v}^n\|^2 =
\langle \mathbf{v}^*, \mathbf{v}^\dagger - \mathbf{v}^n \rangle$. -/
def ClassicalEnergyConstraint (vn vstar vdag v : Vec3) : Prop :=
  (1 / 2 : ℝ) * ‖v‖ ^ 2 - (1 / 2 : ℝ) * ‖vn‖ ^ 2 = ⟪vstar, vdag - vn⟫

lemma classicalEnergyConstraint_iff (vn vstar vdag v : Vec3) :
    ClassicalEnergyConstraint vn vstar vdag v ↔
      (1 / 2 : ℝ) * ‖v‖ ^ 2 - (1 / 2 : ℝ) * ‖vn‖ ^ 2 = ⟪vstar, vdag - vn⟫ := by
  unfold ClassicalEnergyConstraint; rfl

/-- Algebraic simplification of the radicand in `classicalGammaFactor`. -/
lemma classicalGammaFactor_radicand_eq {vn vstar vdag : Vec3} (hvdag : vdag ≠ 0) :
    1 + 2 * ⟪vstar - ((1 : ℝ) / 2) • (vdag + vn), vdag - vn⟫ / ‖vdag‖ ^ 2 =
      (‖vn‖ ^ 2 + 2 * ⟪vstar, vdag - vn⟫) / ‖vdag‖ ^ 2 := by
  have hnorm_ne : ‖vdag‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hvdag)
  have hinner_diff : ⟪vdag + vn, vdag - vn⟫ = ‖vdag‖ ^ 2 - ‖vn‖ ^ 2 := by
    rw [inner_add_left, inner_sub_right, inner_sub_right, real_inner_comm vn vdag,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    ring
  rw [inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial, hinner_diff]
  field_simp [hnorm_ne]
  ring

/-- Squared norm of the non-relativistic candidate minimizer $\Gamma^n \mathbf{v}^\dagger$
when $\mathbf{v}^\dagger \ne \mathbf{0}$ and
$\|\mathbf{v}^n\|^2 + 2 \langle \mathbf{v}^*, \mathbf{v}^\dagger - \mathbf{v}^n \rangle \ge 0$. -/
theorem norm_classicalOptVelocity_sq {vn vstar vdag : Vec3} (hvdag : vdag ≠ 0)
    (hfeas : 0 ≤ ‖vn‖ ^ 2 + 2 * ⟪vstar, vdag - vn⟫) :
    ‖classicalOptVelocity vn vstar vdag‖ ^ 2 =
      ‖vn‖ ^ 2 + 2 * ⟪vstar, vdag - vn⟫ := by
  have hnorm_ne : ‖vdag‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hvdag)
  have hrad_nonneg :
      0 ≤ 1 + 2 * ⟪vstar - ((1 : ℝ) / 2) • (vdag + vn), vdag - vn⟫ / ‖vdag‖ ^ 2 := by
    rw [classicalGammaFactor_radicand_eq hvdag]
    exact div_nonneg hfeas (sq_nonneg ‖vdag‖)
  rw [classicalOptVelocity_def, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    classicalGammaFactor_def, Real.sq_sqrt hrad_nonneg, classicalGammaFactor_radicand_eq hvdag]
  field_simp [hnorm_ne]

/-- The explicit non-relativistic update $\mathbf{v}^{n+1} = \Gamma^n \mathbf{v}^\dagger$
satisfies the single-particle kinetic-energy increment constraint. -/
theorem classicalOptVelocity_satisfies_constraint {vn vstar vdag : Vec3} (hvdag : vdag ≠ 0)
    (hfeas : 0 ≤ ‖vn‖ ^ 2 + 2 * ⟪vstar, vdag - vn⟫) :
    ClassicalEnergyConstraint vn vstar vdag (classicalOptVelocity vn vstar vdag) := by
  rw [classicalEnergyConstraint_iff, norm_classicalOptVelocity_sq hvdag hfeas]
  ring

/-- Global optimality of $\Gamma^n \mathbf{v}^\dagger$: among all velocities $\mathbf{v}$
satisfying the non-relativistic kinetic-energy increment constraint,
$\Gamma^n \mathbf{v}^\dagger$ minimizes $\|\mathbf{v} - \mathbf{v}^\dagger\|^2$. -/
theorem classicalOptVelocity_minimizes_sq_dist {vn vstar vdag v : Vec3} (hvdag : vdag ≠ 0)
    (hfeas : 0 ≤ ‖vn‖ ^ 2 + 2 * ⟪vstar, vdag - vn⟫)
    (hv : ClassicalEnergyConstraint vn vstar vdag v) :
    ‖classicalOptVelocity vn vstar vdag - vdag‖ ^ 2 ≤ ‖v - vdag‖ ^ 2 := by
  set vopt := classicalOptVelocity vn vstar vdag
  have hvopt_sq : ‖vopt‖ ^ 2 = ‖vn‖ ^ 2 + 2 * ⟪vstar, vdag - vn⟫ :=
    norm_classicalOptVelocity_sq hvdag hfeas
  have hv_sq : ‖v‖ ^ 2 = ‖vopt‖ ^ 2 := by
    rw [classicalEnergyConstraint_iff] at hv
    linarith
  have hv_norm : ‖v‖ = ‖vopt‖ := by nlinarith [norm_nonneg v, norm_nonneg vopt]
  have hΓ_nonneg : 0 ≤ classicalGammaFactor vn vstar vdag := by
    rw [classicalGammaFactor_def]
    exact Real.sqrt_nonneg _
  have hvopt_norm : ‖vopt‖ = classicalGammaFactor vn vstar vdag * ‖vdag‖ := by
    rw [show vopt = classicalGammaFactor vn vstar vdag • vdag by
      exact classicalOptVelocity_def _ _ _,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg hΓ_nonneg]
  have hinner_vopt : ⟪vopt, vdag⟫ = ‖vopt‖ * ‖vdag‖ := by
    conv_lhs =>
      rw [show vopt = classicalGammaFactor vn vstar vdag • vdag by
        exact classicalOptVelocity_def _ _ _,
        inner_smul_left, starRingEnd_apply, star_trivial, real_inner_self_eq_norm_sq]
    rw [hvopt_norm]
    ring
  have hinner_le : ⟪v, vdag⟫ ≤ ⟪vopt, vdag⟫ := by
    rw [hinner_vopt, ← hv_norm]
    exact real_inner_le_norm v vdag
  rw [norm_sub_sq_real vopt vdag, norm_sub_sq_real v vdag, hv_sq]
  linarith

/-- Strict uniqueness of the non-relativistic minimizer $\Gamma^n \mathbf{v}^\dagger$ when
$0 < \|\mathbf{v}^n\|^2 + 2 \langle \mathbf{v}^*, \mathbf{v}^\dagger - \mathbf{v}^n \rangle$. -/
theorem classicalOptVelocity_unique_minimizer {vn vstar vdag v : Vec3} (hvdag : vdag ≠ 0)
    (hpos : 0 < ‖vn‖ ^ 2 + 2 * ⟪vstar, vdag - vn⟫)
    (hv : ClassicalEnergyConstraint vn vstar vdag v)
    (hmin : ‖v - vdag‖ ^ 2 ≤ ‖classicalOptVelocity vn vstar vdag - vdag‖ ^ 2) :
    v = classicalOptVelocity vn vstar vdag := by
  set vopt := classicalOptVelocity vn vstar vdag
  have hfeas : 0 ≤ ‖vn‖ ^ 2 + 2 * ⟪vstar, vdag - vn⟫ := le_of_lt hpos
  have hle := classicalOptVelocity_minimizes_sq_dist hvdag hfeas hv
  have heq_dist : ‖v - vdag‖ ^ 2 = ‖vopt - vdag‖ ^ 2 := le_antisymm hmin hle
  have hvopt_sq : ‖vopt‖ ^ 2 = ‖vn‖ ^ 2 + 2 * ⟪vstar, vdag - vn⟫ :=
    norm_classicalOptVelocity_sq hvdag hfeas
  have hv_sq : ‖v‖ ^ 2 = ‖vopt‖ ^ 2 := by
    rw [classicalEnergyConstraint_iff] at hv
    linarith
  have hinner_eq : ⟪v, vdag⟫ = ⟪vopt, vdag⟫ := by
    rw [norm_sub_sq_real v vdag, norm_sub_sq_real vopt vdag, hv_sq] at heq_dist
    linarith
  have hΓ_nonneg : 0 ≤ classicalGammaFactor vn vstar vdag := by
    rw [classicalGammaFactor_def]
    exact Real.sqrt_nonneg _
  have hdiff_sq : ‖v - vopt‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real v vopt, hv_sq]
    have hv_vopt : ⟪v, vopt⟫ = ‖vopt‖ ^ 2 := by
      conv_lhs =>
        rw [show vopt = classicalGammaFactor vn vstar vdag • vdag by
          exact classicalOptVelocity_def _ _ _,
          inner_smul_right, hinner_eq]
      rw [show vopt = classicalGammaFactor vn vstar vdag • vdag by
        exact classicalOptVelocity_def _ _ _,
        inner_smul_left, starRingEnd_apply, star_trivial, real_inner_self_eq_norm_sq,
        norm_smul, Real.norm_eq_abs, abs_of_nonneg hΓ_nonneg]
      ring
    linarith
  have hdiff_norm : ‖v - vopt‖ = 0 := sq_eq_zero_iff.mp hdiff_sq
  exact sub_eq_zero.mp (norm_eq_zero.mp hdiff_norm)

/-- Summing single-particle non-relativistic energy constraints with particle weights $w_p$
yields the global kinetic-energy increment identity. -/
theorem sum_classical_energyConstraint {ι_p : Type*} [Fintype ι_p]
    (w : ι_p → ℝ) (vn vstar vdag vnext : ι_p → Vec3)
    (hcon : ∀ p : ι_p, ClassicalEnergyConstraint (vn p) (vstar p) (vdag p) (vnext p)) :
    ∑ p : ι_p, ((w p / 2) * ‖vnext p‖ ^ 2 - (w p / 2) * ‖vn p‖ ^ 2) =
      ∑ p : ι_p, w p * ⟪vstar p, vdag p - vn p⟫ := by
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hp := (classicalEnergyConstraint_iff (vn p) (vstar p) (vdag p) (vnext p)).mp (hcon p)
  have hmul : (w p / 2) * ‖vnext p‖ ^ 2 - (w p / 2) * ‖vn p‖ ^ 2 =
      w p * ((1 / 2 : ℝ) * ‖vnext p‖ ^ 2 - (1 / 2 : ℝ) * ‖vn p‖ ^ 2) := by
    ring
  rw [hmul, hp]

end

end Papers.arxiv_2605_18542
