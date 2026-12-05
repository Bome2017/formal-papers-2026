module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Naplekov, Yury Bezruk, Vladimir
   Yanovsky, "Coordinate and Momentum Distributions of a Small Composite System",
   arXiv:2607.27244 (v1), https://arxiv.org/abs/2607.27244v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Composite Shell-Particle System and Microcanonical Projection

This module formalizes the physical model, conserved integrals of motion, equal-mass elastic
collision momentum swap, and two-particle microcanonical elimination of Sections 2 and 3 of
Naplekov, Bezruk, and Yanovsky (`arXiv:2607.27244v1`).

## Main declarations

- `Papers.arxiv_2607_27244.CompositeSystem`: a movable 1D shell of mass $M > 0$ and half-length
  $R > 0$ containing $N$ internal particles of positive masses $m_0, \dots, m_{N-1} > 0$.
- `Papers.arxiv_2607_27244.CompositeSystem.totalInternalMass`,
  `Papers.arxiv_2607_27244.CompositeSystem.totalMass`,
  `Papers.arxiv_2607_27244.CompositeSystem.reducedMass`: mass parameters of the system.
- `Papers.arxiv_2607_27244.CompositeSystem.kineticEnergy1D`,
  `Papers.arxiv_2607_27244.CompositeSystem.kineticEnergy2D`,
  `Papers.arxiv_2607_27244.totalMomentumX`,
  `Papers.arxiv_2607_27244.CompositeSystem.centerOfMass`: conserved integrals of motion.
- `Papers.arxiv_2607_27244.elasticCollision1D_equal_mass`: exact momentum exchange when
  colliding masses are equal.
- `Papers.arxiv_2607_27244.twoBodyLaplaceIntegral`: bivariate Gaussian Laplace transform
  eliminating two momentum components.
- `Papers.arxiv_2607_27244.twoBodyInvVelocityDiff_eq`: exact Jacobian factor for two-particle
  energy-momentum projection.

## Source correspondence

- `NBYar.tex:38-52` (Section 2): `CompositeSystem`, conserved quantities, confinement, and
  `elasticCollision1D_equal_mass`.
- `NBYar.tex:53-98` (Section 3, Eqs. `ODO-1-3`, `ODO-1-4`, `ODO-1-6`): `twoBodyLaplaceIntegral`
  and `twoBodyInvVelocityDiff_eq`.
- `NBYar.tex:125,237`: concrete benchmark instances `benchmarkThreeBodyLight`,
  `benchmarkThreeBodyHeavy`, and `benchmarkEqualMass`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_27244

open MeasureTheory Real

/-- A composite system consisting of a one-dimensional movable shell of mass `M > 0` and
half-length `R > 0` containing `N` internal particles of positive masses `m i > 0`. -/
@[ext]
structure CompositeSystem where
  /-- Number of internal particles. -/
  N : ℕ
  /-- Mass of the enclosing shell. -/
  M : ℝ
  /-- Half-length of the shell (the shell occupies `[X - R, X + R]`). -/
  R : ℝ
  /-- Masses of the `N` internal particles. -/
  m : Fin N → ℝ
  /-- Positivity of the shell mass. -/
  hM : 0 < M
  /-- Positivity of the shell half-length. -/
  hR : 0 < R
  /-- Positivity of every internal particle mass. -/
  hm : ∀ i, 0 < m i

namespace CompositeSystem

/-- Total mass `m_tot = ∑ i, m_i` of the internal particles. -/
def totalInternalMass (sys : CompositeSystem) : ℝ :=
  ∑ i, sys.m i

lemma totalInternalMass_def (sys : CompositeSystem) :
    sys.totalInternalMass = ∑ i, sys.m i := rfl

lemma totalInternalMass_nonneg (sys : CompositeSystem) : 0 ≤ sys.totalInternalMass :=
  Finset.sum_nonneg fun i _ ↦ (sys.hm i).le

lemma totalInternalMass_pos (sys : CompositeSystem) (hN : 0 < sys.N) :
    0 < sys.totalInternalMass := by
  rw [totalInternalMass_def]
  exact Finset.sum_pos (fun i _ ↦ sys.hm i) ⟨⟨0, hN⟩, Finset.mem_univ _⟩

/-- Total mass `M + m_tot` of the shell and all internal particles. -/
def totalMass (sys : CompositeSystem) : ℝ :=
  sys.M + sys.totalInternalMass

lemma totalMass_def (sys : CompositeSystem) :
    sys.totalMass = sys.M + sys.totalInternalMass := rfl

lemma totalMass_pos (sys : CompositeSystem) : 0 < sys.totalMass :=
  add_pos_of_pos_of_nonneg sys.hM sys.totalInternalMass_nonneg

lemma totalMass_ne_zero (sys : CompositeSystem) : sys.totalMass ≠ 0 :=
  sys.totalMass_pos.ne'

/-- Reduced mass `M * m_tot / (M + m_tot)` of the shell and the internal gas. -/
noncomputable def reducedMass (sys : CompositeSystem) : ℝ :=
  sys.M * sys.totalInternalMass / sys.totalMass

lemma reducedMass_def (sys : CompositeSystem) :
    sys.reducedMass = sys.M * sys.totalInternalMass / sys.totalMass := rfl

lemma reducedMass_pos (sys : CompositeSystem) (hN : 0 < sys.N) : 0 < sys.reducedMass :=
  div_pos (mul_pos sys.hM (sys.totalInternalMass_pos hN)) sys.totalMass_pos

/-- Total kinetic energy of the shell and `N` one-dimensional internal particles. -/
noncomputable def kineticEnergy1D (sys : CompositeSystem) (P : ℝ) (px : Fin sys.N → ℝ) : ℝ :=
  P ^ 2 / (2 * sys.M) + ∑ i, (px i) ^ 2 / (2 * sys.m i)

lemma kineticEnergy1D_def (sys : CompositeSystem) (P : ℝ) (px : Fin sys.N → ℝ) :
    sys.kineticEnergy1D P px = P ^ 2 / (2 * sys.M) + ∑ i, (px i) ^ 2 / (2 * sys.m i) := rfl

/-- Total kinetic energy of the shell (1D) and `N` two-dimensional internal particles. -/
noncomputable def kineticEnergy2D (sys : CompositeSystem) (P : ℝ) (px py : Fin sys.N → ℝ) : ℝ :=
  P ^ 2 / (2 * sys.M) + ∑ i, ((px i) ^ 2 + (py i) ^ 2) / (2 * sys.m i)

lemma kineticEnergy2D_def (sys : CompositeSystem) (P : ℝ) (px py : Fin sys.N → ℝ) :
    sys.kineticEnergy2D P px py =
      P ^ 2 / (2 * sys.M) + ∑ i, ((px i) ^ 2 + (py i) ^ 2) / (2 * sys.m i) := rfl

/-- Center-of-mass coordinate `(M * X + ∑ i, m_i * x_i) / (M + m_tot)` along the `x`-axis. -/
noncomputable def centerOfMass (sys : CompositeSystem) (X : ℝ) (x : Fin sys.N → ℝ) : ℝ :=
  (sys.M * X + ∑ i, sys.m i * x i) / sys.totalMass

lemma centerOfMass_def (sys : CompositeSystem) (X : ℝ) (x : Fin sys.N → ℝ) :
    sys.centerOfMass X x = (sys.M * X + ∑ i, sys.m i * x i) / sys.totalMass := rfl

lemma centerOfMass_eq_zero_iff (sys : CompositeSystem) (X : ℝ) (x : Fin sys.N → ℝ) :
    sys.centerOfMass X x = 0 ↔ sys.M * X + ∑ i, sys.m i * x i = 0 := by
  rw [centerOfMass_def, div_eq_zero_iff]
  exact or_iff_left sys.totalMass_ne_zero

/-- Closed confinement predicate: every internal particle lies in `[X - R, X + R]`. -/
def IsConfined (sys : CompositeSystem) (X : ℝ) (x : Fin sys.N → ℝ) : Prop :=
  ∀ i, X - sys.R ≤ x i ∧ x i ≤ X + sys.R

@[simp]
lemma isConfined_iff (sys : CompositeSystem) (X : ℝ) (x : Fin sys.N → ℝ) :
    sys.IsConfined X x ↔ ∀ i, X - sys.R ≤ x i ∧ x i ≤ X + sys.R := Iff.rfl

/-- Strict confinement predicate: every internal particle lies in `(X - R, X + R)`. -/
def IsStrictlyConfined (sys : CompositeSystem) (X : ℝ) (x : Fin sys.N → ℝ) : Prop :=
  ∀ i, X - sys.R < x i ∧ x i < X + sys.R

@[simp]
lemma isStrictlyConfined_iff (sys : CompositeSystem) (X : ℝ) (x : Fin sys.N → ℝ) :
    sys.IsStrictlyConfined X x ↔ ∀ i, X - sys.R < x i ∧ x i < X + sys.R := Iff.rfl

/-- Admissibility of internal particle positions `x` for shell position `X` in the
center-of-mass frame (`X_tot = 0`). -/
def IsAdmissibleCoord (sys : CompositeSystem) (X : ℝ) (x : Fin sys.N → ℝ) : Prop :=
  sys.IsConfined X x ∧ sys.centerOfMass X x = 0

@[simp]
lemma isAdmissibleCoord_iff (sys : CompositeSystem) (X : ℝ) (x : Fin sys.N → ℝ) :
    sys.IsAdmissibleCoord X x ↔ sys.IsConfined X x ∧ sys.centerOfMass X x = 0 := Iff.rfl

end CompositeSystem

/-- Total `x`-component of momentum `P + ∑ i, px_i`. -/
def totalMomentumX {N : ℕ} (P : ℝ) (px : Fin N → ℝ) : ℝ :=
  P + ∑ i, px i

lemma totalMomentumX_def {N : ℕ} (P : ℝ) (px : Fin N → ℝ) :
    totalMomentumX P px = P + ∑ i, px i := rfl

/-- Post-collision momenta `(p₁', p₂')` of two particles of masses `m₁, m₂` undergoing a
one-dimensional perfectly elastic collision from momenta `(p₁, p₂)`. -/
noncomputable def elasticCollision1D (m₁ m₂ p₁ p₂ : ℝ) : ℝ × ℝ :=
  (((m₁ - m₂) * p₁ + 2 * m₁ * p₂) / (m₁ + m₂),
   (2 * m₂ * p₁ + (m₂ - m₁) * p₂) / (m₁ + m₂))

lemma elasticCollision1D_def (m₁ m₂ p₁ p₂ : ℝ) :
    elasticCollision1D m₁ m₂ p₁ p₂ =
      (((m₁ - m₂) * p₁ + 2 * m₁ * p₂) / (m₁ + m₂),
       (2 * m₂ * p₁ + (m₂ - m₁) * p₂) / (m₁ + m₂)) := rfl

/-- Conservation of total momentum in a one-dimensional elastic collision. -/
theorem elasticCollision1D_momentum {m₁ m₂ : ℝ} (hm : m₁ + m₂ ≠ 0) (p₁ p₂ : ℝ) :
    (elasticCollision1D m₁ m₂ p₁ p₂).1 + (elasticCollision1D m₁ m₂ p₁ p₂).2 = p₁ + p₂ := by
  rw [elasticCollision1D_def]
  field_simp [hm]
  ring

/-- Conservation of kinetic energy in a one-dimensional elastic collision. -/
theorem elasticCollision1D_energy {m₁ m₂ : ℝ} (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0) (hm : m₁ + m₂ ≠ 0)
    (p₁ p₂ : ℝ) :
    (elasticCollision1D m₁ m₂ p₁ p₂).1 ^ 2 / (2 * m₁) +
      (elasticCollision1D m₁ m₂ p₁ p₂).2 ^ 2 / (2 * m₂) =
    p₁ ^ 2 / (2 * m₁) + p₂ ^ 2 / (2 * m₂) := by
  rw [elasticCollision1D_def]
  field_simp [hm₁, hm₂, hm]
  ring

/-- In the degenerate equal-mass case `m₁ = m₂ = M > 0`, an elastic collision simply swaps the
momenta of the two colliding bodies (`NBYar.tex:49`). -/
theorem elasticCollision1D_equal_mass {M : ℝ} (hM : 0 < M) (P p : ℝ) :
    elasticCollision1D M M P p = (p, P) := by
  rw [elasticCollision1D_def]
  have h2M : M + M ≠ 0 := by linarith
  ext <;>
  · field_simp [hM.ne', h2M]
    ring

/-- Integrand of the two-variable Laplace-transformed microcanonical projection (`ODO-1-4`). -/
noncomputable def twoBodyLaplaceIntegrand (mᵢ mⱼ E₁ P₁ s₁ s₂ pᵢ pⱼ : ℝ) : ℝ :=
  Real.exp (-((pᵢ ^ 2 / (2 * mᵢ) + pⱼ ^ 2 / (2 * mⱼ) + E₁) * s₁ + (pᵢ + pⱼ + P₁) * s₂))

lemma twoBodyLaplaceIntegrand_def (mᵢ mⱼ E₁ P₁ s₁ s₂ pᵢ pⱼ : ℝ) :
    twoBodyLaplaceIntegrand mᵢ mⱼ E₁ P₁ s₁ s₂ pᵢ pⱼ =
      Real.exp (-((pᵢ ^ 2 / (2 * mᵢ) + pⱼ ^ 2 / (2 * mⱼ) + E₁) * s₁ + (pᵢ + pⱼ + P₁) * s₂)) := rfl

private lemma gaussian_shifted_integral {m s₁ s₂ : ℝ} (hm : 0 < m) (hs₁ : 0 < s₁) :
    ∫ p : ℝ, Real.exp (-(p ^ 2 / (2 * m) * s₁ + p * s₂)) =
      Real.sqrt (2 * Real.pi * m / s₁) * Real.exp (m * s₂ ^ 2 / (2 * s₁)) := by
  have hb : 0 < s₁ / (2 * m) := by positivity
  have hshift :
      ∫ p : ℝ, Real.exp (-(s₁ / (2 * m)) * (p + m * s₂ / s₁) ^ 2) =
        ∫ p : ℝ, Real.exp (-(s₁ / (2 * m)) * p ^ 2) :=
    integral_add_right_eq_self (fun p : ℝ ↦ Real.exp (-(s₁ / (2 * m)) * p ^ 2)) (m * s₂ / s₁)
  have hfun :
      (fun p : ℝ ↦ Real.exp (-(p ^ 2 / (2 * m) * s₁ + p * s₂))) =
        fun p : ℝ ↦
          Real.exp (m * s₂ ^ 2 / (2 * s₁)) *
            Real.exp (-(s₁ / (2 * m)) * (p + m * s₂ / s₁) ^ 2) := by
    ext p
    rw [← Real.exp_add]
    congr 1
    field_simp [hm.ne', hs₁.ne']
    ring
  rw [hfun, integral_const_mul, hshift, integral_gaussian, mul_comm]
  congr 2
  field_simp [hm.ne', hs₁.ne']

/-- Exact bivariate Gaussian Laplace transform eliminating two momentum components `pᵢ, pⱼ`
(`NBYar.tex:80-84`, Eq. `ODO-1-4`). -/
theorem twoBodyLaplaceIntegral {mᵢ mⱼ s₁ : ℝ} (hmᵢ : 0 < mᵢ) (hmⱼ : 0 < mⱼ) (hs₁ : 0 < s₁)
    (E₁ P₁ s₂ : ℝ) :
    ∫ pᵢ : ℝ, ∫ pⱼ : ℝ, twoBodyLaplaceIntegrand mᵢ mⱼ E₁ P₁ s₁ s₂ pᵢ pⱼ =
      2 * Real.pi * Real.sqrt (mᵢ * mⱼ) / s₁ *
        Real.exp (-E₁ * s₁ - P₁ * s₂ + (mᵢ + mⱼ) * s₂ ^ 2 / (2 * s₁)) := by
  have hinner : ∀ pᵢ : ℝ,
      (∫ pⱼ : ℝ, twoBodyLaplaceIntegrand mᵢ mⱼ E₁ P₁ s₁ s₂ pᵢ pⱼ) =
        Real.exp (-E₁ * s₁ - P₁ * s₂) *
          Real.exp (-(pᵢ ^ 2 / (2 * mᵢ) * s₁ + pᵢ * s₂)) *
          (Real.sqrt (2 * Real.pi * mⱼ / s₁) * Real.exp (mⱼ * s₂ ^ 2 / (2 * s₁))) := by
    intro pᵢ
    have hrew :
        (fun pⱼ : ℝ ↦ twoBodyLaplaceIntegrand mᵢ mⱼ E₁ P₁ s₁ s₂ pᵢ pⱼ) =
          fun pⱼ : ℝ ↦
            (Real.exp (-E₁ * s₁ - P₁ * s₂) * Real.exp (-(pᵢ ^ 2 / (2 * mᵢ) * s₁ + pᵢ * s₂))) *
              Real.exp (-(pⱼ ^ 2 / (2 * mⱼ) * s₁ + pⱼ * s₂)) := by
      ext pⱼ
      rw [twoBodyLaplaceIntegrand_def, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    rw [hrew, integral_const_mul, gaussian_shifted_integral hmⱼ hs₁]
  simp_rw [hinner]
  have houter :
      (fun pᵢ : ℝ ↦
        Real.exp (-E₁ * s₁ - P₁ * s₂) * Real.exp (-(pᵢ ^ 2 / (2 * mᵢ) * s₁ + pᵢ * s₂)) *
          (Real.sqrt (2 * Real.pi * mⱼ / s₁) * Real.exp (mⱼ * s₂ ^ 2 / (2 * s₁)))) =
        fun pᵢ : ℝ ↦
          (Real.exp (-E₁ * s₁ - P₁ * s₂) *
            (Real.sqrt (2 * Real.pi * mⱼ / s₁) * Real.exp (mⱼ * s₂ ^ 2 / (2 * s₁)))) *
            Real.exp (-(pᵢ ^ 2 / (2 * mᵢ) * s₁ + pᵢ * s₂)) := by
    ext pᵢ
    ring
  rw [houter, integral_const_mul, gaussian_shifted_integral hmᵢ hs₁]
  have hsqrt :
      Real.sqrt (2 * Real.pi * mⱼ / s₁) * Real.sqrt (2 * Real.pi * mᵢ / s₁) =
        2 * Real.pi * Real.sqrt (mᵢ * mⱼ) / s₁ := by
    rw [← Real.sqrt_mul (by positivity)]
    have hid :
        2 * Real.pi * mⱼ / s₁ * (2 * Real.pi * mᵢ / s₁) =
          (2 * Real.pi / s₁) ^ 2 * (mᵢ * mⱼ) := by
      field_simp [hs₁.ne']
    rw [hid, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    ring
  calc
    Real.exp (-E₁ * s₁ - P₁ * s₂) *
        (Real.sqrt (2 * Real.pi * mⱼ / s₁) * Real.exp (mⱼ * s₂ ^ 2 / (2 * s₁))) *
        (Real.sqrt (2 * Real.pi * mᵢ / s₁) * Real.exp (mᵢ * s₂ ^ 2 / (2 * s₁)))
      = (Real.sqrt (2 * Real.pi * mⱼ / s₁) * Real.sqrt (2 * Real.pi * mᵢ / s₁)) *
          (Real.exp (-E₁ * s₁ - P₁ * s₂) * Real.exp (mⱼ * s₂ ^ 2 / (2 * s₁)) *
            Real.exp (mᵢ * s₂ ^ 2 / (2 * s₁))) := by ring
    _ = 2 * Real.pi * Real.sqrt (mᵢ * mⱼ) / s₁ *
          Real.exp (-E₁ * s₁ - P₁ * s₂ + (mᵢ + mⱼ) * s₂ ^ 2 / (2 * s₁)) := by
      rw [hsqrt, ← Real.exp_add, ← Real.exp_add]
      congr 2
      field_simp [hs₁.ne']
      ring

/-- Discriminant `2 * (E_tot - E₁) * (mᵢ + mⱼ) - (P_tot - P₁)^2` governing two-particle
energy-momentum elimination (`NBYar.tex:94`, Eq. `ODO-1-6`). -/
def twoBodyDiscriminant (mᵢ mⱼ dE dP : ℝ) : ℝ :=
  2 * dE * (mᵢ + mⱼ) - dP ^ 2

lemma twoBodyDiscriminant_def (mᵢ mⱼ dE dP : ℝ) :
    twoBodyDiscriminant mᵢ mⱼ dE dP = 2 * dE * (mᵢ + mⱼ) - dP ^ 2 := rfl

/-- Algebraic Jacobian identity relating the velocity difference `pᵢ / mᵢ - pⱼ / mⱼ` to the
two-body discriminant `2 * ΔE * (mᵢ + mⱼ) - ΔP^2`. -/
theorem twoBodyVelocityDiff_sq {mᵢ mⱼ : ℝ} (hmᵢ : mᵢ ≠ 0) (hmⱼ : mⱼ ≠ 0) (pᵢ pⱼ : ℝ) :
    mᵢ * mⱼ * (pᵢ / mᵢ - pⱼ / mⱼ) ^ 2 =
      twoBodyDiscriminant mᵢ mⱼ (pᵢ ^ 2 / (2 * mᵢ) + pⱼ ^ 2 / (2 * mⱼ)) (pᵢ + pⱼ) := by
  rw [twoBodyDiscriminant_def]
  field_simp [hmᵢ, hmⱼ]
  ring

/-- Inverse Jacobian determinant `|pᵢ / mᵢ - pⱼ / mⱼ|⁻¹` of the map
`(pᵢ, pⱼ) ↦ (pᵢ^2 / (2 mᵢ) + pⱼ^2 / (2 mⱼ), pᵢ + pⱼ)` on the energy-momentum shell
(`NBYar.tex:94`, Eq. `ODO-1-6`). -/
theorem twoBodyInvVelocityDiff_eq {mᵢ mⱼ Etot E₁ Ptot P₁ pᵢ pⱼ : ℝ}
    (hmᵢ : 0 < mᵢ) (hmⱼ : 0 < mⱼ)
    (hE : pᵢ ^ 2 / (2 * mᵢ) + pⱼ ^ 2 / (2 * mⱼ) = Etot - E₁)
    (hP : pᵢ + pⱼ = Ptot - P₁)
    (hdisc : 0 < twoBodyDiscriminant mᵢ mⱼ (Etot - E₁) (Ptot - P₁)) :
    |pᵢ / mᵢ - pⱼ / mⱼ|⁻¹ =
      Real.sqrt (mᵢ * mⱼ) / Real.sqrt (twoBodyDiscriminant mᵢ mⱼ (Etot - E₁) (Ptot - P₁)) := by
  have hsq :
      mᵢ * mⱼ * (pᵢ / mᵢ - pⱼ / mⱼ) ^ 2 = twoBodyDiscriminant mᵢ mⱼ (Etot - E₁) (Ptot - P₁) := by
    rw [← hE, ← hP]
    exact twoBodyVelocityDiff_sq hmᵢ.ne' hmⱼ.ne' pᵢ pⱼ
  have habs :
      Real.sqrt (mᵢ * mⱼ) * |pᵢ / mᵢ - pⱼ / mⱼ| =
        Real.sqrt (twoBodyDiscriminant mᵢ mⱼ (Etot - E₁) (Ptot - P₁)) := by
    calc
      Real.sqrt (mᵢ * mⱼ) * |pᵢ / mᵢ - pⱼ / mⱼ|
        = Real.sqrt (mᵢ * mⱼ) * Real.sqrt ((pᵢ / mᵢ - pⱼ / mⱼ) ^ 2) := by
          rw [Real.sqrt_sq_eq_abs]
      _ = Real.sqrt (mᵢ * mⱼ * (pᵢ / mᵢ - pⱼ / mⱼ) ^ 2) := by
          rw [← Real.sqrt_mul (by positivity)]
      _ = Real.sqrt (twoBodyDiscriminant mᵢ mⱼ (Etot - E₁) (Ptot - P₁)) := by
          rw [hsq]
  have hden : Real.sqrt (twoBodyDiscriminant mᵢ mⱼ (Etot - E₁) (Ptot - P₁)) ≠ 0 :=
    (Real.sqrt_pos.mpr hdisc).ne'
  have hnum : Real.sqrt (mᵢ * mⱼ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hv : |pᵢ / mᵢ - pⱼ / mⱼ| ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at habs
    exact hden habs.symm
  rw [inv_eq_iff_eq_inv, inv_div, eq_div_iff hnum, mul_comm]
  exact habs

/-- Benchmark 3-particle composite system with `m₃ < m₁ + m₂` from `NBYar.tex:125`:
`M = 3π`, `R = 10`, `m = (1, √2, √3)`. -/
noncomputable def benchmarkThreeBodyLight : CompositeSystem where
  N := 3
  M := 3 * Real.pi
  R := 10
  m := ![1, Real.sqrt 2, Real.sqrt 3]
  hM := by positivity
  hR := by norm_num
  hm := fun i ↦ by
    fin_cases i <;> simp

@[simp]
lemma benchmarkThreeBodyLight_N : benchmarkThreeBodyLight.N = 3 := rfl

@[simp]
lemma benchmarkThreeBodyLight_M : benchmarkThreeBodyLight.M = 3 * Real.pi := rfl

@[simp]
lemma benchmarkThreeBodyLight_R : benchmarkThreeBodyLight.R = 10 := rfl

@[simp]
lemma benchmarkThreeBodyLight_m :
    benchmarkThreeBodyLight.m = ![1, Real.sqrt 2, Real.sqrt 3] := rfl

@[simp]
lemma benchmarkThreeBodyLight_m_zero : benchmarkThreeBodyLight.m (0 : Fin 3) = 1 := rfl

@[simp]
lemma benchmarkThreeBodyLight_m_one : benchmarkThreeBodyLight.m (1 : Fin 3) = Real.sqrt 2 := rfl

@[simp]
lemma benchmarkThreeBodyLight_m_two : benchmarkThreeBodyLight.m (2 : Fin 3) = Real.sqrt 3 := rfl

/-- Benchmark 3-particle composite system with `m₃ > m₁ + m₂` from `NBYar.tex:125`:
`M = 3π`, `R = 10`, `m = (1, √2, 3√3)`. -/
noncomputable def benchmarkThreeBodyHeavy : CompositeSystem where
  N := 3
  M := 3 * Real.pi
  R := 10
  m := ![1, Real.sqrt 2, 3 * Real.sqrt 3]
  hM := by positivity
  hR := by norm_num
  hm := fun i ↦ by
    fin_cases i <;> simp

@[simp]
lemma benchmarkThreeBodyHeavy_N : benchmarkThreeBodyHeavy.N = 3 := rfl

@[simp]
lemma benchmarkThreeBodyHeavy_M : benchmarkThreeBodyHeavy.M = 3 * Real.pi := rfl

@[simp]
lemma benchmarkThreeBodyHeavy_R : benchmarkThreeBodyHeavy.R = 10 := rfl

@[simp]
lemma benchmarkThreeBodyHeavy_m :
    benchmarkThreeBodyHeavy.m = ![1, Real.sqrt 2, 3 * Real.sqrt 3] := rfl

@[simp]
lemma benchmarkThreeBodyHeavy_m_zero : benchmarkThreeBodyHeavy.m (0 : Fin 3) = 1 := rfl

@[simp]
lemma benchmarkThreeBodyHeavy_m_one : benchmarkThreeBodyHeavy.m (1 : Fin 3) = Real.sqrt 2 := rfl

@[simp]
lemma benchmarkThreeBodyHeavy_m_two :
    benchmarkThreeBodyHeavy.m (2 : Fin 3) = 3 * Real.sqrt 3 := rfl

/-- Benchmark equal-mass composite system from `NBYar.tex:237`:
`M = 0.5`, `R = 15`, `m_i = 5` for `N ≥ 1`. -/
noncomputable def benchmarkEqualMass (N : ℕ) : CompositeSystem where
  N := N
  M := 1 / 2
  R := 15
  m := fun _ ↦ 5
  hM := by norm_num
  hR := by norm_num
  hm := fun _ ↦ by norm_num

/-- Bilateral Laplace transform over total momentum `ΔP = P_tot - P₁` bridging `ODO-1-4` and
`ODO-1-5` (`NBYar.tex:85-89`). -/
theorem twoBodyMomentumLaplace {mᵢ mⱼ s₁ : ℝ} (hmᵢ : 0 < mᵢ) (hmⱼ : 0 < mⱼ) (hs₁ : 0 < s₁)
    (s₂ : ℝ) :
    ∫ dP : ℝ, Real.exp (-(s₁ * dP ^ 2 / (2 * (mᵢ + mⱼ)) + s₂ * dP)) =
      Real.sqrt (2 * Real.pi * (mᵢ + mⱼ) / s₁) *
        Real.exp ((mᵢ + mⱼ) * s₂ ^ 2 / (2 * s₁)) := by
  have hsum : 0 < mᵢ + mⱼ := add_pos hmᵢ hmⱼ
  have hrew :
      (fun dP : ℝ ↦ Real.exp (-(s₁ * dP ^ 2 / (2 * (mᵢ + mⱼ)) + s₂ * dP))) =
        fun dP : ℝ ↦ Real.exp (-(dP ^ 2 / (2 * (mᵢ + mⱼ)) * s₁ + dP * s₂)) := by
    ext dP
    congr 2
    ring
  rw [hrew]
  exact gaussian_shifted_integral hsum hs₁

/-- When all internal particles have mass equal to the shell mass `M`, an elastic collision
between the shell and particle `i` preserves the set of momenta `{P} ∪ range px`
(`NBYar.tex:49`). -/
theorem elasticCollision1D_equal_mass_mem_set {N : ℕ} {M : ℝ} (hM : 0 < M)
    (P : ℝ) (px : Fin N → ℝ) (i : Fin N) :
    let col := elasticCollision1D M M P (px i)
    let px' := Function.update px i col.2
    {col.1} ∪ Set.range px' = ({P} ∪ Set.range px : Set ℝ) := by
  intro col px'
  have hswap : col = (px i, P) := elasticCollision1D_equal_mass hM P (px i)
  have hcol1 : col.1 = px i := congr_arg Prod.fst hswap
  have hcol2 : col.2 = P := congr_arg Prod.snd hswap
  ext q
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_range, px', hcol1, hcol2]
  constructor
  · rintro (rfl | ⟨j, rfl⟩)
    · exact Or.inr ⟨i, rfl⟩
    · by_cases hji : j = i
      · subst hji
        simp
      · simp only [Function.update_of_ne hji]
        exact Or.inr ⟨j, rfl⟩
  · rintro (rfl | ⟨j, rfl⟩)
    · exact Or.inr ⟨i, by simp⟩
    · by_cases hji : j = i
      · subst hji
        exact Or.inl rfl
      · exact Or.inr ⟨j, by simp [hji]⟩

end Papers.arxiv_2607_27244
