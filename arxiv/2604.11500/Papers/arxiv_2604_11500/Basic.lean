module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Boscaggin, Walter Dambrosio,
   "Reparametrizing the relativistic Kepler equation: a bridge to Levi-Civita-type models",
   arXiv:2604.11500, https://arxiv.org/abs/2604.11500. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-!
# Special-Relativistic Mechanics and Modified Newtonian Potential

This module establishes the foundational definitions, gradient identities, energy conservation
laws, and energy-sublevel confinement properties for the conservative special-relativistic equation
of motion and its associated modified Newtonian problem in `EuclideanSpace ℝ (Fin n)`, proved in
standard Lean axioms.

## Main declarations

* `relativisticMomentum`, `relativisticVelocity`, `relativisticEnergy`: relativistic momentum,
  velocity-momentum inversion, and total energy in a conservative potential `V`.
* `omegaSublevel`, `sigmaSublevel`: admissible configuration regions determined by energy `h`.
* `modifiedPotential`: modified Newtonian potential `V x + (V x + h) ^ 2 / (2 * m * c ^ 2)`.
* `IsRelativisticSolutionOn`, `HasRelativisticEnergyOn`, `IsModifiedNewtonSolutionOn`,
  `HasModifiedEnergyOn`: solution and energy predicates on real intervals.
* `exists_relativisticEnergy_of_isRelativisticSolutionOn`: conservation of relativistic energy
  along solutions on order-connected sets.
* `exists_modifiedEnergy_of_isModifiedNewtonSolutionOn`: conservation of modified Newtonian energy
  along solutions on order-connected sets.
* `mem_omegaSublevel_of_hasRelativisticEnergyOn`,
  `mem_omegaSublevel_or_sigmaSublevel_of_hasModifiedEnergyOn`,
  `mapsTo_omegaSublevel_or_sigmaSublevel`: confinement of trajectories to energy sublevels.

## Source correspondence

Formalizes Section `sec-2` (equations `eq-rel`, `eq-consenergy`, `eq-defomegah`, `eq-condnec`,
`def-Z`, `eq-contoZ`, `eq-duepunti`, `eq-energiaduepunti`, and Remark `rem-duezone`) of
`arXiv:2604.11500`.
-/

@[expose] public section

open Set

open scoped RealInnerProductSpace

namespace Papers.arxiv_2604_11500

/-! ### Relativistic Kinematics and Energy -/

/-- Relativistic momentum of a particle of mass `m` moving with velocity `v` when the speed of
light is `c`. -/
noncomputable def relativisticMomentum {n : ℕ} (m c : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  (m / √(1 - ‖v‖ ^ 2 / c ^ 2)) • v

/-- Velocity expressed as a function of relativistic momentum `p` for a particle of mass `m` and
speed of light `c`. -/
noncomputable def relativisticVelocity {n : ℕ} (m c : ℝ) (p : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  (c / √(m ^ 2 * c ^ 2 + ‖p‖ ^ 2)) • p

/-- Relativistic total energy of a particle of mass `m` at position `x` with velocity `v` in a
conservative force field with potential `V` and speed of light `c`. -/
noncomputable def relativisticEnergy {n : ℕ} (m c : ℝ) (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (x v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  m * c ^ 2 * (1 / √(1 - ‖v‖ ^ 2 / c ^ 2) - 1) - V x

/-- Admissible configuration region `{x ∈ Ω | 0 ≤ V x + h}` at relativistic energy level `h`. -/
def omegaSublevel {n : ℕ} (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (h : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ Ω | 0 ≤ V x + h}

/-- Membership characterization for `omegaSublevel`. -/
@[simp]
theorem mem_omegaSublevel {n : ℕ} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {h : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ omegaSublevel V Ω h ↔ x ∈ Ω ∧ 0 ≤ V x + h :=
  Iff.rfl

/-- Modified Newtonian potential `V x + (V x + h) ^ 2 / (2 * m * c ^ 2)` at energy level `h`. -/
noncomputable def modifiedPotential {n : ℕ} (m c : ℝ) (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (h : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  V x + (V x + h) ^ 2 / (2 * m * c ^ 2)

/-- Secondary admissible configuration region `{x ∈ Ω | V x + h + 2 * m * c ^ 2 ≤ 0}` at modified
energy level `h`. -/
def sigmaSublevel {n : ℕ} (m c : ℝ) (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (h : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ Ω | V x + h + 2 * m * c ^ 2 ≤ 0}

/-- Membership characterization for `sigmaSublevel`. -/
@[simp]
theorem mem_sigmaSublevel {n : ℕ} {m c : ℝ} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {h : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ sigmaSublevel m c V Ω h ↔ x ∈ Ω ∧ V x + h + 2 * m * c ^ 2 ≤ 0 :=
  Iff.rfl

/-! ### Solution and Energy Predicates -/

/-- Predicate asserting that `x` is a solution on `I` to the special-relativistic equation of
motion with mass `m`, speed of light `c`, domain `Ω`, and potential `V`. -/
def IsRelativisticSolutionOn {n : ℕ} (m c : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (I : Set ℝ) (x : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  (∀ t ∈ I, x t ∈ Ω) ∧
    (∀ t ∈ I, DifferentiableWithinAt ℝ x I t) ∧
    (∀ t ∈ I, ‖derivWithin x I t‖ < c) ∧
    (∀ t ∈ I,
      DifferentiableWithinAt ℝ (fun τ ↦ relativisticMomentum m c (derivWithin x I τ)) I t) ∧
    (∀ t ∈ I,
      derivWithin (fun τ ↦ relativisticMomentum m c (derivWithin x I τ)) I t = gradient V (x t))

/-- Unfolding equivalence for `IsRelativisticSolutionOn`. -/
theorem isRelativisticSolutionOn_iff {n : ℕ} (m c : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (I : Set ℝ) (x : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsRelativisticSolutionOn m c Ω V I x ↔
      (∀ t ∈ I, x t ∈ Ω) ∧
        (∀ t ∈ I, DifferentiableWithinAt ℝ x I t) ∧
        (∀ t ∈ I, ‖derivWithin x I t‖ < c) ∧
        (∀ t ∈ I,
          DifferentiableWithinAt ℝ (fun τ ↦ relativisticMomentum m c (derivWithin x I τ)) I t) ∧
        (∀ t ∈ I,
          derivWithin (fun τ ↦ relativisticMomentum m c (derivWithin x I τ)) I t =
            gradient V (x t)) :=
  Iff.rfl

/-- Predicate asserting that `x` has constant relativistic energy `h` on `I` for mass `m`, speed
of light `c`, and potential `V`. -/
def HasRelativisticEnergyOn {n : ℕ} (m c : ℝ) (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (h : ℝ) (I : Set ℝ) (x : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ t ∈ I, relativisticEnergy m c V (x t) (derivWithin x I t) = h

/-- Unfolding equivalence for `HasRelativisticEnergyOn`. -/
theorem hasRelativisticEnergyOn_iff {n : ℕ} (m c : ℝ) (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (h : ℝ) (I : Set ℝ) (x : ℝ → EuclideanSpace ℝ (Fin n)) :
    HasRelativisticEnergyOn m c V h I x ↔
      ∀ t ∈ I, relativisticEnergy m c V (x t) (derivWithin x I t) = h :=
  Iff.rfl

/-- Predicate asserting that `z` is a solution on `J` to the Newtonian equation of motion with
mass `m` in the modified potential `modifiedPotential m c V h` on `Ω`. -/
def IsModifiedNewtonSolutionOn {n : ℕ} (m c : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (h : ℝ) (J : Set ℝ)
    (z : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  (∀ s ∈ J, z s ∈ Ω) ∧
    (∀ s ∈ J, DifferentiableWithinAt ℝ z J s) ∧
    (∀ s ∈ J, DifferentiableWithinAt ℝ (derivWithin z J) J s) ∧
    (∀ s ∈ J, m • derivWithin (derivWithin z J) J s = gradient (modifiedPotential m c V h) (z s))

/-- Unfolding equivalence for `IsModifiedNewtonSolutionOn`. -/
theorem isModifiedNewtonSolutionOn_iff {n : ℕ} (m c : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (h : ℝ) (J : Set ℝ)
    (z : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsModifiedNewtonSolutionOn m c Ω V h J z ↔
      (∀ s ∈ J, z s ∈ Ω) ∧
        (∀ s ∈ J, DifferentiableWithinAt ℝ z J s) ∧
        (∀ s ∈ J, DifferentiableWithinAt ℝ (derivWithin z J) J s) ∧
        (∀ s ∈ J,
          m • derivWithin (derivWithin z J) J s = gradient (modifiedPotential m c V h) (z s)) :=
  Iff.rfl

/-- Predicate asserting that `z` has constant modified Newtonian energy `lambda` on `J` for mass
`m`, speed of light `c`, potential `V`, and energy parameter `h`. -/
def HasModifiedEnergyOn {n : ℕ} (m c : ℝ) (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (h lambda : ℝ) (J : Set ℝ) (z : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ s ∈ J, (1 / 2 : ℝ) * m * ‖derivWithin z J s‖ ^ 2 - modifiedPotential m c V h (z s) = lambda

/-- Unfolding equivalence for `HasModifiedEnergyOn`. -/
theorem hasModifiedEnergyOn_iff {n : ℕ} (m c : ℝ) (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (h lambda : ℝ) (J : Set ℝ) (z : ℝ → EuclideanSpace ℝ (Fin n)) :
    HasModifiedEnergyOn m c V h lambda J z ↔
      ∀ s ∈ J,
        (1 / 2 : ℝ) * m * ‖derivWithin z J s‖ ^ 2 - modifiedPotential m c V h (z s) = lambda :=
  Iff.rfl

/-! ### Kinematic Identities and Gradients -/

/-- For subluminal velocity `‖v‖ < c` with `0 < c`, the Lorentz factor denominator
`1 - ‖v‖ ^ 2 / c ^ 2` is strictly positive. -/
theorem one_sub_norm_sq_div_pos {n : ℕ} {c : ℝ} {v : EuclideanSpace ℝ (Fin n)}
    (hc : 0 < c) (hv : ‖v‖ < c) : 0 < 1 - ‖v‖ ^ 2 / c ^ 2 := by
  have hsq : ‖v‖ ^ 2 < c ^ 2 := sq_lt_sq' (by linarith [norm_nonneg v]) hv
  have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
  exact sub_pos.mpr ((div_lt_one hc2).mpr hsq)

/-- Squared Euclidean norm of the relativistic momentum `relativisticMomentum m c v` for subluminal
velocity `‖v‖ < c` with `0 < c`. -/
theorem norm_sq_relativisticMomentum {n : ℕ} (m : ℝ) {c : ℝ} {v : EuclideanSpace ℝ (Fin n)}
    (hc : 0 < c) (hv : ‖v‖ < c) :
    ‖relativisticMomentum m c v‖ ^ 2 = m ^ 2 * ‖v‖ ^ 2 / (1 - ‖v‖ ^ 2 / c ^ 2) := by
  have hden : 0 ≤ 1 - ‖v‖ ^ 2 / c ^ 2 := (one_sub_norm_sq_div_pos hc hv).le
  rw [relativisticMomentum, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_pow,
    Real.sq_sqrt hden]
  ring

/-- Relativistic energy-momentum identity expressing `√(m ^ 2 * c ^ 2 + ‖p‖ ^ 2)` in terms of
velocity when `p = relativisticMomentum m c v`, `0 < m`, `0 < c`, and `‖v‖ < c`. -/
theorem sqrt_mass_sq_add_norm_sq_momentum {n : ℕ} {m c : ℝ} {v : EuclideanSpace ℝ (Fin n)}
    (hm : 0 < m) (hc : 0 < c) (hv : ‖v‖ < c) :
    √(m ^ 2 * c ^ 2 + ‖relativisticMomentum m c v‖ ^ 2) = m * c / √(1 - ‖v‖ ^ 2 / c ^ 2) := by
  have hpos : 0 < 1 - ‖v‖ ^ 2 / c ^ 2 := one_sub_norm_sq_div_pos hc hv
  have hsub : c ^ 2 - ‖v‖ ^ 2 ≠ 0 :=
    sub_ne_zero.mpr (sq_lt_sq' (by linarith [norm_nonneg v]) hv).ne'
  have hc0 : c ≠ 0 := hc.ne'
  rw [norm_sq_relativisticMomentum m hc hv]
  have hrad :
      m ^ 2 * c ^ 2 + m ^ 2 * ‖v‖ ^ 2 / (1 - ‖v‖ ^ 2 / c ^ 2) =
        (m * c / √(1 - ‖v‖ ^ 2 / c ^ 2)) ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt hpos.le]
    field_simp
    ring
  rw [hrad, Real.sqrt_sq (by positivity)]

/-- Inversion identity showing that `relativisticVelocity m c` is a left inverse to
`relativisticMomentum m c` on subluminal velocities `‖v‖ < c` when `0 < m` and `0 < c`. -/
theorem relativisticVelocity_relativisticMomentum {n : ℕ} {m c : ℝ}
    {v : EuclideanSpace ℝ (Fin n)} (hm : 0 < m) (hc : 0 < c) (hv : ‖v‖ < c) :
    relativisticVelocity m c (relativisticMomentum m c v) = v := by
  have hsqrt_pos : 0 < √(1 - ‖v‖ ^ 2 / c ^ 2) :=
    Real.sqrt_pos.mpr (one_sub_norm_sq_div_pos hc hv)
  rw [relativisticVelocity, sqrt_mass_sq_add_norm_sq_momentum hm hc hv, relativisticMomentum,
    smul_smul]
  have hs0 : √(1 - ‖v‖ ^ 2 / c ^ 2) ≠ 0 := hsqrt_pos.ne'
  have hcoef :
      (c / (m * c / √(1 - ‖v‖ ^ 2 / c ^ 2))) * (m / √(1 - ‖v‖ ^ 2 / c ^ 2)) = 1 := by
    have halg : ∀ a b s : ℝ, a ≠ 0 → b ≠ 0 → s ≠ 0 → (b / (a * b / s)) * (a / s) = 1 :=
      fun a b s ha hb hs ↦ by field_simp
    exact halg m c _ hm.ne' hc.ne' hs0
  rw [hcoef, one_smul]

/-- For `0 < m` and `0 < c`, the relativistic velocity corresponding to any momentum `p` has
strictly subluminal norm `‖relativisticVelocity m c p‖ < c`. -/
theorem norm_relativisticVelocity_lt {n : ℕ} {m c : ℝ} (hm : 0 < m) (hc : 0 < c)
    (p : EuclideanSpace ℝ (Fin n)) :
    ‖relativisticVelocity m c p‖ < c := by
  have hrad_pos : 0 < m ^ 2 * c ^ 2 + ‖p‖ ^ 2 := by positivity
  have hsqrt_pos : 0 < √(m ^ 2 * c ^ 2 + ‖p‖ ^ 2) := Real.sqrt_pos.mpr hrad_pos
  have hnorm_lt : ‖p‖ < √(m ^ 2 * c ^ 2 + ‖p‖ ^ 2) := by
    have hmc : 0 < m ^ 2 * c ^ 2 := by positivity
    have hlt : ‖p‖ ^ 2 < m ^ 2 * c ^ 2 + ‖p‖ ^ 2 := by linarith
    simpa [Real.sqrt_sq (norm_nonneg p)] using Real.sqrt_lt_sqrt (sq_nonneg ‖p‖) hlt
  rw [relativisticVelocity, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hc hsqrt_pos)]
  calc
    c / √(m ^ 2 * c ^ 2 + ‖p‖ ^ 2) * ‖p‖
      = c * (‖p‖ / √(m ^ 2 * c ^ 2 + ‖p‖ ^ 2)) := by ring
    _ < c * 1 := mul_lt_mul_of_pos_left ((div_lt_one hsqrt_pos).mpr hnorm_lt) hc
    _ = c := mul_one c

/-- Right inverse identity showing that `relativisticMomentum m c` is a right inverse to
`relativisticVelocity m c` when `0 < m` and `0 < c`. -/
theorem relativisticMomentum_relativisticVelocity {n : ℕ} {m c : ℝ}
    (hm : 0 < m) (hc : 0 < c) (p : EuclideanSpace ℝ (Fin n)) :
    relativisticMomentum m c (relativisticVelocity m c p) = p := by
  have hrad_pos : 0 < m ^ 2 * c ^ 2 + ‖p‖ ^ 2 := by positivity
  have hrad_ne : m ^ 2 * c ^ 2 + ‖p‖ ^ 2 ≠ 0 := hrad_pos.ne'
  have hsqrt_pos : 0 < √(m ^ 2 * c ^ 2 + ‖p‖ ^ 2) := Real.sqrt_pos.mpr hrad_pos
  have hsub :
      1 - ‖relativisticVelocity m c p‖ ^ 2 / c ^ 2 =
        (m * c / √(m ^ 2 * c ^ 2 + ‖p‖ ^ 2)) ^ 2 := by
    rw [relativisticVelocity, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_pow, div_pow,
      Real.sq_sqrt hrad_pos.le]
    have hc0 : c ≠ 0 := hc.ne'
    field_simp
    ring
  rw [relativisticMomentum, hsub, Real.sqrt_sq (by positivity), relativisticVelocity, smul_smul]
  have hs0 : √(m ^ 2 * c ^ 2 + ‖p‖ ^ 2) ≠ 0 := hsqrt_pos.ne'
  have hcoef :
      (m / (m * c / √(m ^ 2 * c ^ 2 + ‖p‖ ^ 2))) * (c / √(m ^ 2 * c ^ 2 + ‖p‖ ^ 2)) = 1 := by
    have halg : ∀ a b s : ℝ, a ≠ 0 → b ≠ 0 → s ≠ 0 → (a / (a * b / s)) * (b / s) = 1 :=
      fun a b s ha hb hs ↦ by field_simp
    exact halg m c _ hm.ne' hc.ne' hs0
  rw [hcoef, one_smul]

/-- Expression for `relativisticEnergy m c V x v` in terms of `p = relativisticMomentum m c v`
when `0 < m`, `0 < c`, and `‖v‖ < c`. -/
theorem relativisticEnergy_eq_momentum {n : ℕ} {m c : ℝ}
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))
    {v : EuclideanSpace ℝ (Fin n)} (hm : 0 < m) (hc : 0 < c) (hv : ‖v‖ < c) :
    relativisticEnergy m c V x v =
      c * √(m ^ 2 * c ^ 2 + ‖relativisticMomentum m c v‖ ^ 2) - m * c ^ 2 - V x := by
  rw [sqrt_mass_sq_add_norm_sq_momentum hm hc hv, relativisticEnergy]
  ring

/-- The relativistic kinetic energy function `p ↦ c * √(m ^ 2 * c ^ 2 + ‖p‖ ^ 2)` has gradient
`relativisticVelocity m c p` at every `p` whenever `0 < m` and `0 < c`. -/
theorem hasGradientAt_kineticMomentumNorm {n : ℕ} {m c : ℝ}
    (hm : 0 < m) (hc : 0 < c) (p : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun q : EuclideanSpace ℝ (Fin n) ↦ c * √(m ^ 2 * c ^ 2 + ‖q‖ ^ 2))
      (relativisticVelocity m c p) p := by
  have hrad_ne : m ^ 2 * c ^ 2 + ‖p‖ ^ 2 ≠ 0 := by positivity
  have h1 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin n) ↦ m ^ 2 * c ^ 2 + ‖q‖ ^ 2)
      (2 • innerSL ℝ p) p :=
    (hasStrictFDerivAt_norm_sq p).hasFDerivAt.const_add (m ^ 2 * c ^ 2)
  have h2 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin n) ↦ c * √(m ^ 2 * c ^ 2 + ‖q‖ ^ 2))
      (c • ((1 / (2 * √(m ^ 2 * c ^ 2 + ‖p‖ ^ 2))) • (2 • innerSL ℝ p))) p :=
    (h1.sqrt hrad_ne).const_mul c
  rw [hasGradientAt_iff_hasFDerivAt]
  refine h2.congr_fderiv ?_
  ext y
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply,
    InnerProductSpace.toDual_apply_apply, relativisticVelocity, inner_smul_left,
    RCLike.conj_to_real]
  ring

/-- Algebraic factorization of `modifiedPotential m c V h x + h`. -/
theorem modifiedPotential_add_eq {n : ℕ} (m c : ℝ) (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (h : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    modifiedPotential m c V h x + h = (V x + h) * (1 + (V x + h) / (2 * m * c ^ 2)) := by
  unfold modifiedPotential
  ring

/-- If `V` has gradient `g` at `x`, then `modifiedPotential m c V h` has gradient
`(1 + (V x + h) / (m * c ^ 2)) • g` at `x`. -/
theorem hasGradientAt_modifiedPotential {n : ℕ} (m c : ℝ)
    {V : EuclideanSpace ℝ (Fin n) → ℝ} (h : ℝ) {x g : EuclideanSpace ℝ (Fin n)}
    (hV : HasGradientAt V g x) :
    HasGradientAt (modifiedPotential m c V h) ((1 + (V x + h) / (m * c ^ 2)) • g) x := by
  have hVf := hV.hasFDerivAt
  have hsum := hVf.add (((hVf.add_const h).pow 2).const_mul (1 / (2 * m * c ^ 2)))
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hsum using 1
  · ext y
    simp only [modifiedPotential, Pi.add_apply]
    ring
  · ext y
    simp only [add_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
      InnerProductSpace.toDual_apply_apply, inner_smul_left, RCLike.conj_to_real]
    ring

/-- Gradient of `modifiedPotential m c V h` at a point `x` where `V` is differentiable. -/
theorem gradient_modifiedPotential {n : ℕ} (m c : ℝ) {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : ℝ) {x : EuclideanSpace ℝ (Fin n)} (hV : DifferentiableAt ℝ V x) :
    gradient (modifiedPotential m c V h) x =
      (1 + (V x + h) / (m * c ^ 2)) • gradient V x :=
  (hasGradientAt_modifiedPotential m c h hV.hasGradientAt).gradient

/-- Regularity preservation: if `V` is `C^k` on `Ω`, then so is `modifiedPotential m c V h`. -/
theorem contDiffOn_modifiedPotential {n : ℕ} (m c : ℝ) {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : ℝ) {Ω : Set (EuclideanSpace ℝ (Fin n))} {k : WithTop ℕ∞}
    (hV : ContDiffOn ℝ k V Ω) :
    ContDiffOn ℝ k (modifiedPotential m c V h) Ω :=
  hV.add (((hV.add contDiffOn_const).pow 2).div_const _)

/-! ### Energy Conservation and Sublevel Confinement -/

/-- A real-valued function on an order-connected set whose within-derivative vanishes everywhere is
constant on that set. -/
private lemma is_const_on_ordConnected_of_hasDerivWithinAt_zero {f : ℝ → ℝ} {I : Set ℝ}
    (hI : I.OrdConnected) (hf : ∀ t ∈ I, HasDerivWithinAt f 0 I t) :
    ∃ c, ∀ t ∈ I, f t = c := by
  have hpair : ∀ a ∈ I, ∀ b ∈ I, a ≤ b → f a = f b := by
    intro a ha b hb hab
    rcases eq_or_lt_of_le hab with rfl | hab'
    · rfl
    · have hsub : Icc a b ⊆ I := hI.out ha hb
      have hcont : ContinuousOn f (Icc a b) := fun t ht ↦
        (hf t (hsub ht)).continuousWithinAt.mono hsub
      have hderiv : ∀ t ∈ Ioo a b, HasDerivAt f 0 t := fun t ht ↦
        (hf t (hsub (Ioo_subset_Icc_self ht))).hasDerivAt
          (Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) (Ioo_subset_Icc_self.trans hsub))
      obtain ⟨ξ, _, hξ⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ 0) hab' hcont hderiv
      have hba : b - a ≠ 0 := sub_ne_zero.mpr hab'.ne'
      have hdiff : f b - f a = 0 := by
        rw [eq_comm, div_eq_zero_iff] at hξ
        exact hξ.resolve_right hba
      exact (sub_eq_zero.mp hdiff).symm
  by_cases hne : I.Nonempty
  · obtain ⟨t₀, ht₀⟩ := hne
    refine ⟨f t₀, fun t ht ↦ ?_⟩
    rcases le_total t t₀ with htt₀ | ht₀t
    · exact hpair t ht t₀ ht₀ htt₀
    · exact (hpair t₀ ht₀ t ht ht₀t).symm
  · exact ⟨0, fun t ht ↦ False.elim (hne ⟨t, ht⟩)⟩

/-- Conservation of relativistic energy: every solution `x` on an order-connected set `I` of the
special-relativistic equation with `0 < m`, `0 < c`, open `Ω`, and `C^1` potential `V` on `Ω` has
constant relativistic energy `h` on `I`. -/
theorem exists_relativisticEnergy_of_isRelativisticSolutionOn {n : ℕ} {m c : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {V : EuclideanSpace ℝ (Fin n) → ℝ} {I : Set ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} (hm : 0 < m) (hc : 0 < c) (hΩ : IsOpen Ω)
    (hV : ContDiffOn ℝ 1 V Ω) (hI : I.OrdConnected)
    (hx : IsRelativisticSolutionOn m c Ω V I x) :
    ∃ h, HasRelativisticEnergyOn m c V h I x := by
  rcases hx with ⟨hxΩ, hxDiff, hvNorm, hpDiff, hpEq⟩
  let v : ℝ → EuclideanSpace ℝ (Fin n) := derivWithin x I
  let p : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ relativisticMomentum m c (v t)
  let E : ℝ → ℝ := fun t ↦ relativisticEnergy m c V (x t) (v t)
  let E1 : ℝ → ℝ := fun t ↦ c * √(m ^ 2 * c ^ 2 + ‖p t‖ ^ 2) - m * c ^ 2 - V (x t)
  have hE_eq : ∀ t ∈ I, E t = E1 t := fun t ht ↦
    relativisticEnergy_eq_momentum V (x t) hm hc (hvNorm t ht)
  have hderiv : ∀ t ∈ I, HasDerivWithinAt E 0 I t := by
    intro t ht
    have hK : HasGradientAt
        (fun q : EuclideanSpace ℝ (Fin n) ↦ c * √(m ^ 2 * c ^ 2 + ‖q‖ ^ 2))
        (relativisticVelocity m c (p t)) (p t) :=
      hasGradientAt_kineticMomentumNorm hm hc (p t)
    have hterm1 : HasDerivWithinAt (fun τ ↦ c * √(m ^ 2 * c ^ 2 + ‖p τ‖ ^ 2) - m * c ^ 2)
        ⟪v t, gradient V (x t)⟫ I t := by
      have hcomp :=
        (hK.hasFDerivAt.comp_hasDerivWithinAt t (hpDiff t ht).hasDerivWithinAt).sub_const
          (m * c ^ 2)
      have hval :
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (relativisticVelocity m c (p t)))
              (derivWithin p I t) =
            ⟪v t, gradient V (x t)⟫ := by
        rw [InnerProductSpace.toDual_apply_apply,
          relativisticVelocity_relativisticMomentum hm hc (hvNorm t ht), hpEq t ht]
      rw [hval] at hcomp
      exact hcomp
    have hV_diff : DifferentiableAt ℝ V (x t) :=
      (hV.contDiffAt (hΩ.mem_nhds (hxΩ t ht))).differentiableAt one_ne_zero
    have hterm2 : HasDerivWithinAt (fun τ ↦ V (x τ)) ⟪gradient V (x t), v t⟫ I t := by
      have hcomp := hV_diff.hasGradientAt.hasFDerivAt.comp_hasDerivWithinAt t
        (hxDiff t ht).hasDerivWithinAt
      rw [InnerProductSpace.toDual_apply_apply] at hcomp
      exact hcomp
    have hE1 : HasDerivWithinAt E1 0 I t := by
      have hsub := hterm1.sub hterm2
      rwa [real_inner_comm (v t) (gradient V (x t)), sub_self] at hsub
    exact hE1.congr hE_eq (hE_eq t ht)
  exact is_const_on_ordConnected_of_hasDerivWithinAt_zero hI hderiv

/-- Any trajectory in `Ω` with subluminal speed `‖derivWithin x I t‖ < c` and constant relativistic
energy `h` on `I` remains inside the sublevel set `omegaSublevel V Ω h`. -/
theorem mem_omegaSublevel_of_hasRelativisticEnergyOn {n : ℕ} {m c : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {V : EuclideanSpace ℝ (Fin n) → ℝ} {h : ℝ}
    {I : Set ℝ} {x : ℝ → EuclideanSpace ℝ (Fin n)} (hm : 0 < m) (hc : 0 < c)
    (hxΩ : ∀ t ∈ I, x t ∈ Ω) (hv : ∀ t ∈ I, ‖derivWithin x I t‖ < c)
    (hE : HasRelativisticEnergyOn m c V h I x) :
    ∀ t ∈ I, x t ∈ omegaSublevel V Ω h := by
  intro t ht
  refine ⟨hxΩ t ht, ?_⟩
  have hpos : 0 < 1 - ‖derivWithin x I t‖ ^ 2 / c ^ 2 :=
    one_sub_norm_sq_div_pos hc (hv t ht)
  have hle_one : 1 - ‖derivWithin x I t‖ ^ 2 / c ^ 2 ≤ 1 := by
    linarith [show 0 ≤ ‖derivWithin x I t‖ ^ 2 / c ^ 2 by positivity]
  have hs_pos : 0 < √(1 - ‖derivWithin x I t‖ ^ 2 / c ^ 2) := Real.sqrt_pos.mpr hpos
  have hs_le : √(1 - ‖derivWithin x I t‖ ^ 2 / c ^ 2) ≤ 1 := Real.sqrt_le_one.mpr hle_one
  have hinv : 1 ≤ 1 / √(1 - ‖derivWithin x I t‖ ^ 2 / c ^ 2) :=
    (one_le_div hs_pos).mpr hs_le
  have hkin : 0 ≤ m * c ^ 2 * (1 / √(1 - ‖derivWithin x I t‖ ^ 2 / c ^ 2) - 1) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hinv)
  have hEt := hE t ht
  unfold relativisticEnergy at hEt
  linarith

/-- Conservation of modified Newtonian energy: every solution `z` on an order-connected set `J`
of the modified Newton equation with open `Ω` and `C^1` potential `V` on `Ω` has constant modified
energy `lambda` on `J`. -/
theorem exists_modifiedEnergy_of_isModifiedNewtonSolutionOn {n : ℕ} {m c : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {V : EuclideanSpace ℝ (Fin n) → ℝ} {h : ℝ}
    {J : Set ℝ} {z : ℝ → EuclideanSpace ℝ (Fin n)} (hΩ : IsOpen Ω)
    (hV : ContDiffOn ℝ 1 V Ω) (hJ : J.OrdConnected)
    (hz : IsModifiedNewtonSolutionOn m c Ω V h J z) :
    ∃ lambda, HasModifiedEnergyOn m c V h lambda J z := by
  rcases hz with ⟨hzΩ, hzDiff, hz'Diff, hzEq⟩
  let W := modifiedPotential m c V h
  have hW : ContDiffOn ℝ 1 W Ω := contDiffOn_modifiedPotential m c h hV
  let v : ℝ → EuclideanSpace ℝ (Fin n) := derivWithin z J
  let F : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * m * ‖v s‖ ^ 2 - W (z s)
  have hderiv : ∀ s ∈ J, HasDerivWithinAt F 0 J s := by
    intro s hs
    have hterm1 : HasDerivWithinAt (fun τ ↦ (1 / 2 : ℝ) * m * ‖v τ‖ ^ 2)
        ⟪v s, gradient W (z s)⟫ J s := by
      have hnorm := ((hz'Diff s hs).hasDerivWithinAt.norm_sq).const_mul ((1 / 2 : ℝ) * m)
      have hval : (1 / 2 : ℝ) * m * (2 * ⟪v s, derivWithin v J s⟫) =
          ⟪v s, gradient W (z s)⟫ := by
        calc
          (1 / 2 : ℝ) * m * (2 * ⟪v s, derivWithin v J s⟫)
            = m * ⟪v s, derivWithin v J s⟫ := by ring
          _ = ⟪v s, m • derivWithin v J s⟫ := (inner_smul_right _ _ _).symm
          _ = ⟪v s, gradient W (z s)⟫ := by rw [hzEq s hs]
      rw [hval] at hnorm
      exact hnorm
    have hW_diff : DifferentiableAt ℝ W (z s) :=
      (hW.contDiffAt (hΩ.mem_nhds (hzΩ s hs))).differentiableAt one_ne_zero
    have hterm2 : HasDerivWithinAt (fun τ ↦ W (z τ)) ⟪gradient W (z s), v s⟫ J s := by
      have hcomp := hW_diff.hasGradientAt.hasFDerivAt.comp_hasDerivWithinAt s
        (hzDiff s hs).hasDerivWithinAt
      rw [InnerProductSpace.toDual_apply_apply] at hcomp
      exact hcomp
    have hsub := hterm1.sub hterm2
    rwa [real_inner_comm (v s) (gradient W (z s)), sub_self] at hsub
  exact is_const_on_ordConnected_of_hasDerivWithinAt_zero hJ hderiv

/-- Pointwise dichotomy: if `z` has modified energy `h` on `J` with `0 < m` and `0 < c`, then at
every `s ∈ J` with `z s ∈ Ω`, `z s` lies in `omegaSublevel V Ω h` or `sigmaSublevel m c V Ω h`. -/
theorem mem_omegaSublevel_or_sigmaSublevel_of_hasModifiedEnergyOn {n : ℕ} {m c : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {V : EuclideanSpace ℝ (Fin n) → ℝ} {h : ℝ}
    {J : Set ℝ} {z : ℝ → EuclideanSpace ℝ (Fin n)} {s : ℝ} (hm : 0 < m) (hc : 0 < c)
    (hzΩ : z s ∈ Ω) (hE : HasModifiedEnergyOn m c V h h J z) (hs : s ∈ J) :
    z s ∈ omegaSublevel V Ω h ∨ z s ∈ sigmaSublevel m c V Ω h := by
  have hEs := hE s hs
  have hkin : 0 ≤ (1 / 2 : ℝ) * m * ‖derivWithin z J s‖ ^ 2 := by positivity
  have hmod : 0 ≤ modifiedPotential m c V h (z s) + h := by linarith
  rw [modifiedPotential_add_eq] at hmod
  have hd_pos : 0 < 2 * m * c ^ 2 := by positivity
  have hd_ne : 2 * m * c ^ 2 ≠ 0 := hd_pos.ne'
  have hprod :
      0 ≤ (V (z s) + h) * (V (z s) + h + 2 * m * c ^ 2) := by
    have hrewrite :
        (V (z s) + h) * (V (z s) + h + 2 * m * c ^ 2) =
          (V (z s) + h) * (1 + (V (z s) + h) / (2 * m * c ^ 2)) * (2 * m * c ^ 2) := by
      field_simp
      ring
    rw [hrewrite]
    exact mul_nonneg hmod hd_pos.le
  rcases mul_nonneg_iff.mp hprod with ⟨hy, _⟩ | ⟨_, hy⟩
  · exact Or.inl ⟨hzΩ, hy⟩
  · exact Or.inr ⟨hzΩ, hy⟩

/-- Connectedness dichotomy on `[0, S]`: if `V` is continuous on `Ω`, `z` is continuous on
`Icc 0 S` with values in `Ω`, and `z` has modified energy `h` on `Icc 0 S` with `0 < m`, `0 < c`,
and `0 ≤ S`, then either `z` maps `Icc 0 S` into `omegaSublevel V Ω h` or `z` maps `Icc 0 S` into
`sigmaSublevel m c V Ω h`. -/
theorem mapsTo_omegaSublevel_or_sigmaSublevel {n : ℕ} {m c : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {V : EuclideanSpace ℝ (Fin n) → ℝ} {h S : ℝ}
    {z : ℝ → EuclideanSpace ℝ (Fin n)} (hm : 0 < m) (hc : 0 < c) (hS : 0 ≤ S)
    (hV : ContinuousOn V Ω) (hz : ContinuousOn z (Icc 0 S))
    (hzΩ : ∀ s ∈ Icc 0 S, z s ∈ Ω) (hE : HasModifiedEnergyOn m c V h h (Icc 0 S) z) :
    (∀ s ∈ Icc 0 S, z s ∈ omegaSublevel V Ω h) ∨
      (∀ s ∈ Icc 0 S, z s ∈ sigmaSublevel m c V Ω h) := by
  have h0_mem : (0 : ℝ) ∈ Icc 0 S := left_mem_Icc.mpr hS
  have hmc2 : 0 < m * c ^ 2 := by positivity
  have hf_cont : ContinuousOn (fun s ↦ V (z s) + h) (Icc 0 S) :=
    (hV.comp hz hzΩ).add continuousOn_const
  rcases mem_omegaSublevel_or_sigmaSublevel_of_hasModifiedEnergyOn hm hc (hzΩ 0 h0_mem) hE h0_mem
    with h0ω | h0σ
  · refine Or.inl fun s hs ↦ ?_
    rcases mem_omegaSublevel_or_sigmaSublevel_of_hasModifiedEnergyOn hm hc (hzΩ s hs) hE hs with
      hsω | hsσ
    · exact hsω
    · have hf0 : -(m * c ^ 2) < V (z 0) + h := by linarith [h0ω.2]
      have hfs : V (z s) + h < -(m * c ^ 2) := by linarith [hsσ.2]
      obtain ⟨τ, hτ, hval⟩ := intermediate_value_Icc' hs.1
        (hf_cont.mono (Icc_subset_Icc le_rfl hs.2)) ⟨hfs.le, hf0.le⟩
      have hτ_mem : τ ∈ Icc 0 S := Icc_subset_Icc le_rfl hs.2 hτ
      rcases mem_omegaSublevel_or_sigmaSublevel_of_hasModifiedEnergyOn hm hc (hzΩ τ hτ_mem) hE
        hτ_mem with hτω | hτσ
      · linarith [hτω.2]
      · linarith [hτσ.2]
  · refine Or.inr fun s hs ↦ ?_
    rcases mem_omegaSublevel_or_sigmaSublevel_of_hasModifiedEnergyOn hm hc (hzΩ s hs) hE hs with
      hsω | hsσ
    · have hf0 : V (z 0) + h < -(m * c ^ 2) := by linarith [h0σ.2]
      have hfs : -(m * c ^ 2) < V (z s) + h := by linarith [hsω.2]
      obtain ⟨τ, hτ, hval⟩ := intermediate_value_Icc hs.1
        (hf_cont.mono (Icc_subset_Icc le_rfl hs.2)) ⟨hf0.le, hfs.le⟩
      have hτ_mem : τ ∈ Icc 0 S := Icc_subset_Icc le_rfl hs.2 hτ
      rcases mem_omegaSublevel_or_sigmaSublevel_of_hasModifiedEnergyOn hm hc (hzΩ τ hτ_mem) hE
        hτ_mem with hτω | hτσ
      · linarith [hτω.2]
      · linarith [hτσ.2]
    · exact hsσ

end Papers.arxiv_2604_11500
