module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandre Anahory Simoes, Leonardo Colombo,
   Juan Giribet, Efstratios Stratoglou, "Virtual Constraint for a Quadrotor UAV Enforcing a
   Body-Axis Pointing Direction", arXiv:2602.24268 (v1), https://arxiv.org/abs/2602.24268.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_24268.VirtualConstraints
public import TauCeti.LinearAlgebra.Matrix.SpecialOrthogonalGroup.Frame

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Pointing--Altitude Submanifolds $\mathcal{M}_0, \mathcal{M}, \mathcal{M}_1$, Velocity
# Compatibility, and Transversality

Formalization of Sections III, III-A, and III-B of the paper:
- The feasible submanifold $\mathcal{M}_0 = \{(R, p) \in \mathrm{SE}(3) : e_3^\top R e_3 \neq 0,\,
  p \neq 0\}$, the body-axis pointing submanifold $\mathcal{M} = \{(R, p) \in \mathcal{M}_0 :
  b_1 = -\hat p\}$, and the fixed-altitude pointing submanifold $\mathcal{M}_1 = \{(R, p) \in
  \mathcal{M} : e_3^\top p = z_0\}$, together with non-emptiness and explicit circular-arc
  configurations for every $z_0 \in \mathbb{R}$.
- Velocity-level compatibility conditions for $\mathcal{M}_1$ (`tangentPointingCovectors` vs.
  the paper's stated `paperPointingCovectors`), proving exact equivalence with
  $\dot b_1 + \dot{\hat p} = 0$ and $\dot p_3 = 0$ on $\mathcal{M}_1$ and exhibiting the sign
  discrepancy in Equation (21).
- Explicit $3 \times 3$ coupling matrix, determinant formula $\det M(R, p) = -e_3^\top b_3 /
  (m J_2 J_3)$, linear independence and dimension-$3$ characterization of the actuated directions
  $(a_f, a_{\tau_2}, a_{\tau_3})$, codimension-$3$ constraint fibers, transversality
  characterization on $\mathcal{M}_0$, and singular intersection analysis when
  $e_3^\top R e_3 = 0$.

## Main declarations

- **Configuration submanifolds & circular-arc witnesses**:
  `Papers.arxiv_2602_24268.feasibleSet`,
  `Papers.arxiv_2602_24268.pointingSet`,
  `Papers.arxiv_2602_24268.pointingAltitudeSet`,
  `Papers.arxiv_2602_24268.circularPos`,
  `Papers.arxiv_2602_24268.circularAttitudeMat`,
  `Papers.arxiv_2602_24268.circularSE3`,
  `Papers.arxiv_2602_24268.circularSE3_mem_pointingAltitudeSet`,
  `Papers.arxiv_2602_24268.pointingAltitudeSet_nonempty`.
- **Velocity-level compatibility**:
  `Papers.arxiv_2602_24268.paperPointingCovectors`,
  `Papers.arxiv_2602_24268.tangentPointingCovectors`,
  `Papers.arxiv_2602_24268.hasDerivAt_bodyAxis_zero_add_unitRadial_on_pointingSet`,
  `Papers.arxiv_2602_24268.hasDerivAt_pointing_and_altitude_eq_zero_iff`,
  `Papers.arxiv_2602_24268.not_hasDerivAt_pointing_of_paperPointingCovectors`.
- **Transversality & singular locus**:
  `Papers.arxiv_2602_24268.pointingTorqueIdx`,
  `Papers.arxiv_2602_24268.linearIndependent_pointing_controlDirection`,
  `Papers.arxiv_2602_24268.finrank_effectiveControlSubspace_pointing`,
  `Papers.arxiv_2602_24268.det_couplingMatrix_tangentPointing`,
  `Papers.arxiv_2602_24268.det_couplingMatrix_paperPointing`,
  `Papers.arxiv_2602_24268.finrank_constraintFiber_tangentPointing`,
  `Papers.arxiv_2602_24268.finrank_constraintFiber_paperPointing`,
  `Papers.arxiv_2602_24268.isCompl_tangentPointing_iff`,
  `Papers.arxiv_2602_24268.isCompl_paperPointing_iff`,
  `Papers.arxiv_2602_24268.singular_intersection_mem_tangentPointing`,
  `Papers.arxiv_2602_24268.singular_intersection_mem_paperPointing`,
  `Papers.arxiv_2602_24268.not_stdBasis_bodyAxis_two_mem_paperPointing`.

## Source correspondence

From `main_file__1_.tex` (`arXiv:2602.24268v1`, Section III):
- Section III (lines 528–537), Equations (17)–(18): $\mathcal{M}_0$, $\mathcal{M}$, $\mathcal{M}_1$.
- Section III-A, Equations (19)–(22) & lines 579–581: velocity-level compatibility conditions.
- Section III-B (lines 586–597): codimension-$3$ constraint fiber, dimension-$3$ effective
  control distribution, transversality of $\mathcal{F}^{\{2, 3\}}$ and $T\mathcal{M}_1$ on
  $\mathcal{M}_0$, and failure at $e_3^\top b_3 = 0$.

## Formalization Notes

- Section III-A, Equation (21) & lines 579–581: the paper writes $\Omega_3 = v_2/\rho$ and
  $\Omega_2 = -v_3/\rho$, whereas $\dot b_1 + \dot{\hat p} = (\Omega_3 + v_2/\rho) b_2 +
  (-\Omega_2 + v_3/\rho) b_3 = 0$ on $\mathcal{M}$ gives $\Omega_3 = -v_2/\rho$ and
  $\Omega_2 = v_3/\rho$ (`not_hasDerivAt_pointing_of_paperPointingCovectors`).
- Section III-B, line 596: when $e_3^\top b_3 = 0$, the vector $(\Omega, v) = (e_2, b_3)$ does
  not satisfy $\mu^3 = 0$ (nor $\tilde\mu^3 = 0$ unless $\rho = 1$); the true intersection
  direction is $(e_2, \rho b_3)$ for $T\mathcal{M}_1$ and $(-e_2, \rho b_3)$ for
  $\mathcal{D}^{\mathrm{paper}}$ (`not_stdBasis_bodyAxis_two_mem_paperPointing`).
-/

@[expose] public section

namespace Papers.arxiv_2602_24268

open Matrix
open scoped Matrix

/-! ### 1. Feasible, pointing, and pointing--altitude configuration sets -/

section ConfigurationSets

/-- The feasible open set $\mathcal{M}_0 = \{(R, p) \in \mathrm{SE}(3) \mid e_3^\top R e_3 \neq 0
\;\wedge\; p \neq 0\}$ where the thrust direction is non-orthogonal to vertical and the radial
distance is strictly positive. -/
def feasibleSet : Set SE3 :=
  {g : SE3 | stdBasis 2 ⬝ᵥ bodyAxis g.1 2 ≠ 0 ∧ g.2 ≠ 0}

/-- Definitional unfolding of `feasibleSet`. -/
theorem feasibleSet_def :
    feasibleSet = {g : SE3 | stdBasis 2 ⬝ᵥ bodyAxis g.1 2 ≠ 0 ∧ g.2 ≠ 0} := rfl

/-- Membership characterization of `feasibleSet`. -/
@[simp, grind =]
theorem mem_feasibleSet_iff {g : SE3} :
    g ∈ feasibleSet ↔ stdBasis 2 ⬝ᵥ bodyAxis g.1 2 ≠ 0 ∧ g.2 ≠ 0 := Iff.rfl

/-- The body-axis pointing set $\mathcal{M} = \{(R, p) \in \mathcal{M}_0 \mid b_1 = -\hat p\}$
(in 0-based indexing: `bodyAxis g.1 0 = -unitRadial g.2`). -/
def pointingSet : Set SE3 :=
  {g : SE3 | g ∈ feasibleSet ∧ bodyAxis g.1 0 = -unitRadial g.2}

/-- Definitional unfolding of `pointingSet`. -/
theorem pointingSet_def :
    pointingSet = {g : SE3 | g ∈ feasibleSet ∧ bodyAxis g.1 0 = -unitRadial g.2} := rfl

/-- Membership characterization of `pointingSet`. -/
@[simp, grind =]
theorem mem_pointingSet_iff {g : SE3} :
    g ∈ pointingSet ↔ g ∈ feasibleSet ∧ bodyAxis g.1 0 = -unitRadial g.2 := Iff.rfl

/-- Inclusion $\mathcal{M} \subseteq \mathcal{M}_0$. -/
theorem pointingSet_subset_feasibleSet : pointingSet ⊆ feasibleSet :=
  fun _ hg ↦ hg.1

/-- The pointing--altitude set $\mathcal{M}_1 = \{(R, p) \in \mathcal{M} \mid e_3^\top p = z_0\}$
locking the first body axis to $-\hat p$ at prescribed altitude $z_0 \in \mathbb{R}$. -/
def pointingAltitudeSet (z₀ : ℝ) : Set SE3 :=
  {g : SE3 | g ∈ pointingSet ∧ stdBasis 2 ⬝ᵥ g.2 = z₀}

/-- Definitional unfolding of `pointingAltitudeSet`. -/
theorem pointingAltitudeSet_def (z₀ : ℝ) :
    pointingAltitudeSet z₀ = {g : SE3 | g ∈ pointingSet ∧ stdBasis 2 ⬝ᵥ g.2 = z₀} := rfl

/-- Membership characterization of `pointingAltitudeSet`. -/
@[simp, grind =]
theorem mem_pointingAltitudeSet_iff {z₀ : ℝ} {g : SE3} :
    g ∈ pointingAltitudeSet z₀ ↔ g ∈ pointingSet ∧ stdBasis 2 ⬝ᵥ g.2 = z₀ := Iff.rfl

/-- Inclusion $\mathcal{M}_1 \subseteq \mathcal{M}$. -/
theorem pointingAltitudeSet_subset_pointingSet (z₀ : ℝ) : pointingAltitudeSet z₀ ⊆ pointingSet :=
  fun _ hg ↦ hg.1

/-- Representative circular-arc position $p(\theta) = (r\cos\theta,\, r\sin\theta,\, z_0)$ on the
horizontal plane $z = z_0$. -/
noncomputable def circularPos (r z₀ θ : ℝ) : Fin 3 → ℝ :=
  ![r * Real.cos θ, r * Real.sin θ, z₀]

/-- Definitional unfolding of `circularPos`. -/
theorem circularPos_def (r z₀ θ : ℝ) :
    circularPos r z₀ θ = ![r * Real.cos θ, r * Real.sin θ, z₀] := rfl

/-- Horizontal tangent unit vector $b_2(\theta) = (\sin\theta,\, -\cos\theta,\, 0)$ orthogonal to
`circularPos r z₀ θ`. -/
noncomputable def circularHorizontalAxis (θ : ℝ) : Fin 3 → ℝ :=
  ![Real.sin θ, -Real.cos θ, 0]

/-- Definitional unfolding of `circularHorizontalAxis`. -/
theorem circularHorizontalAxis_def (θ : ℝ) :
    circularHorizontalAxis θ = ![Real.sin θ, -Real.cos θ, 0] := rfl

/-- Squared Euclidean norm of `circularPos r z₀ θ` is $r^2 + z_0^2$. -/
theorem circularPos_dotProduct_self (r z₀ θ : ℝ) :
    circularPos r z₀ θ ⬝ᵥ circularPos r z₀ θ = r ^ 2 + z₀ ^ 2 := by
  simp only [circularPos, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  calc (r * Real.cos θ) * (r * Real.cos θ) + (r * Real.sin θ) * (r * Real.sin θ) + z₀ * z₀
      = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) + z₀ ^ 2 := by ring
    _ = r ^ 2 + z₀ ^ 2 := by rw [Real.cos_sq_add_sin_sq]; ring

/-- Radial distance of `circularPos r z₀ θ` is $\sqrt{r^2 + z_0^2}$. -/
theorem radialDist_circularPos (r z₀ θ : ℝ) :
    radialDist (circularPos r z₀ θ) = Real.sqrt (r ^ 2 + z₀ ^ 2) := by
  rw [radialDist_eq_sqrt_dotProduct, circularPos_dotProduct_self]

/-- For $r > 0$, `circularPos r z₀ θ` is nonzero. -/
theorem circularPos_ne_zero {r : ℝ} (hr : 0 < r) (z₀ θ : ℝ) :
    circularPos r z₀ θ ≠ 0 := by
  rw [← radialDist_pos_iff, radialDist_circularPos]
  exact Real.sqrt_pos.mpr (by positivity)

/-- Inward-pointing attitude matrix $R(\theta) \in \mathrm{SO}(3)$ along the circular arc at
altitude $z_0$, with columns $b_1 = -\hat p(\theta)$, $b_2 = (\sin\theta, -\cos\theta, 0)$, and
$b_3 = b_1 \times b_2$. -/
noncomputable def circularAttitudeMat (r z₀ θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame
    (-unitRadial (circularPos r z₀ θ)) (circularHorizontalAxis θ)

/-- Definitional unfolding of `circularAttitudeMat`. -/
theorem circularAttitudeMat_def (r z₀ θ : ℝ) :
    circularAttitudeMat r z₀ θ =
      TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame
        (-unitRadial (circularPos r z₀ θ)) (circularHorizontalAxis θ) := rfl

/-- For $r > 0$, `circularAttitudeMat r z₀ θ` belongs to $\mathrm{SO}(3)$. -/
theorem circularAttitudeMat_mem_specialOrthogonalGroup {r : ℝ} (hr : 0 < r) (z₀ θ : ℝ) :
    circularAttitudeMat r z₀ θ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [circularAttitudeMat, TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_mem_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [neg_dotProduct, dotProduct_neg, neg_neg]
    exact unitRadial_dotProduct_self (circularPos_ne_zero hr z₀ θ)
  · simp only [circularHorizontalAxis, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    calc Real.sin θ * Real.sin θ + (-Real.cos θ) * (-Real.cos θ) + 0 * 0
        = Real.cos θ ^ 2 + Real.sin θ ^ 2 := by ring
      _ = 1 := Real.cos_sq_add_sin_sq θ
  · simp only [unitRadial_def, circularPos, circularHorizontalAxis, dotProduct,
      Fin.sum_univ_three, Pi.neg_apply, Pi.smul_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring

/-- Bundled configuration $g(\theta) \in \mathrm{SE}(3)$ along the circular arc of radius $r > 0$
at altitude $z_0$. -/
noncomputable def circularSE3 {r : ℝ} (hr : 0 < r) (z₀ θ : ℝ) : SE3 :=
  (⟨circularAttitudeMat r z₀ θ, circularAttitudeMat_mem_specialOrthogonalGroup hr z₀ θ⟩,
    circularPos r z₀ θ)

/-- Definitional unfolding of `circularSE3`. -/
theorem circularSE3_def {r : ℝ} (hr : 0 < r) (z₀ θ : ℝ) :
    circularSE3 hr z₀ θ =
      (⟨circularAttitudeMat r z₀ θ, circularAttitudeMat_mem_specialOrthogonalGroup hr z₀ θ⟩,
        circularPos r z₀ θ) := rfl

/-- Every point on the circular arc of radius $r > 0$ at altitude $z_0$ lies in $\mathcal{M}_1$,
with vertical thrust cosine $e_3^\top R(\theta) e_3 = r / \sqrt{r^2 + z_0^2} > 0$. -/
theorem circularSE3_mem_pointingAltitudeSet {r : ℝ} (hr : 0 < r) (z₀ θ : ℝ) :
    circularSE3 hr z₀ θ ∈ pointingAltitudeSet z₀ ∧
      stdBasis 2 ⬝ᵥ bodyAxis (circularSE3 hr z₀ θ).1 2 = r / Real.sqrt (r ^ 2 + z₀ ^ 2) := by
  have hb0 : bodyAxis (circularSE3 hr z₀ θ).1 0 = -unitRadial (circularPos r z₀ θ) := by
    rw [bodyAxis_def, mulVec_stdBasis]
    exact TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_col_zero _ _
  have hb1 : bodyAxis (circularSE3 hr z₀ θ).1 1 = circularHorizontalAxis θ := by
    rw [bodyAxis_def, mulVec_stdBasis]
    exact TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_col_one _ _
  have hb2 : bodyAxis (circularSE3 hr z₀ θ).1 2 =
      (-unitRadial (circularPos r z₀ θ)) ⨯₃ circularHorizontalAxis θ := by
    rw [bodyAxis_def, mulVec_stdBasis]
    exact TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_col_two _ _
  have hs3 : stdBasis 2 ⬝ᵥ bodyAxis (circularSE3 hr z₀ θ).1 2 =
      r / Real.sqrt (r ^ 2 + z₀ ^ 2) := by
    rw [hb2, stdBasis_dotProduct_vec]
    simp only [cross_apply, Pi.neg_apply, unitRadial_apply, circularPos, circularHorizontalAxis,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    rw [show radialDist ![r * Real.cos θ, r * Real.sin θ, z₀] = radialDist (circularPos r z₀ θ)
      from rfl, radialDist_circularPos]
    have hsq : Real.sqrt (r ^ 2 + z₀ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    calc -((Real.sqrt (r ^ 2 + z₀ ^ 2))⁻¹ * (r * Real.cos θ)) * (-Real.cos θ) -
          -((Real.sqrt (r ^ 2 + z₀ ^ 2))⁻¹ * (r * Real.sin θ)) * Real.sin θ
        = (r / Real.sqrt (r ^ 2 + z₀ ^ 2)) * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by
            rw [div_eq_mul_inv]; ring
      _ = r / Real.sqrt (r ^ 2 + z₀ ^ 2) := by rw [Real.cos_sq_add_sin_sq, mul_one]
  have hs3_ne : stdBasis 2 ⬝ᵥ bodyAxis (circularSE3 hr z₀ θ).1 2 ≠ 0 := by
    rw [hs3]
    exact (div_pos hr (Real.sqrt_pos.mpr (by positivity))).ne'
  refine ⟨⟨⟨⟨hs3_ne, circularPos_ne_zero hr z₀ θ⟩, hb0⟩, ?_⟩, hs3⟩
  simp only [circularSE3, circularPos, stdBasis_dotProduct_vec, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Fin.isValue]

/-- Non-emptiness of $\mathcal{M}_1$ for every prescribed altitude $z_0 \in \mathbb{R}$. -/
theorem pointingAltitudeSet_nonempty (z₀ : ℝ) : (pointingAltitudeSet z₀).Nonempty :=
  ⟨circularSE3 zero_lt_one z₀ 0, (circularSE3_mem_pointingAltitudeSet zero_lt_one z₀ 0).1⟩

end ConfigurationSets

/-! ### 2. Velocity-level compatibility conditions on $\mathcal{M}_1$ -/

section VelocityCompatibility

/-- The paper's stated constraint covectors $(\mu^1, \mu^2, \mu^3)$ from Equations (21)–(22) /
lines 579–581 (0-indexed by `Fin 3`):
- $a = 0$: $\mu^1(R, p)(\Omega, v) = e_3^\top v$,
- $a = 1$: $\mu^2(R, p)(\Omega, v) = \Omega_3 - \rho^{-1}(b_2^\top v)$,
- $a = 2$: $\mu^3(R, p)(\Omega, v) = \Omega_2 + \rho^{-1}(b_3^\top v)$. -/
noncomputable def paperPointingCovectors : Fin 3 → SE3 → Se3Vec
  | 0, _ => (0, stdBasis 2)
  | 1, g => (stdBasis 2, -((radialDist g.2)⁻¹ • bodyAxis g.1 1))
  | 2, g => (stdBasis 1, (radialDist g.2)⁻¹ • bodyAxis g.1 2)

/-- Definitional unfolding of `paperPointingCovectors`. -/
theorem paperPointingCovectors_def :
    paperPointingCovectors = fun (a : Fin 3) (g : SE3) ↦ match a with
      | 0 => (0, stdBasis 2)
      | 1 => (stdBasis 2, -((radialDist g.2)⁻¹ • bodyAxis g.1 1))
      | 2 => (stdBasis 1, (radialDist g.2)⁻¹ • bodyAxis g.1 2) := by
  funext a g; fin_cases a <;> rfl

/-- Evaluation of `paperPointingCovectors` at $a = 0, 1, 2$. -/
@[simp]
theorem constraintForm_paperPointingCovectors_zero (g : SE3) (ξ : Se3Vec) :
    constraintForm paperPointingCovectors 0 g ξ = stdBasis 2 ⬝ᵥ ξ.2 := by
  simp [constraintForm_def, se3Dot_def, paperPointingCovectors]

@[simp]
theorem constraintForm_paperPointingCovectors_one (g : SE3) (ξ : Se3Vec) :
    constraintForm paperPointingCovectors 1 g ξ =
      ξ.1 2 - (radialDist g.2)⁻¹ * (bodyAxis g.1 1 ⬝ᵥ ξ.2) := by
  simp only [constraintForm_def, se3Dot_def, paperPointingCovectors, stdBasis_dotProduct_vec,
    neg_dotProduct, smul_dotProduct, smul_eq_mul]
  ring

@[simp]
theorem constraintForm_paperPointingCovectors_two (g : SE3) (ξ : Se3Vec) :
    constraintForm paperPointingCovectors 2 g ξ =
      ξ.1 1 + (radialDist g.2)⁻¹ * (bodyAxis g.1 2 ⬝ᵥ ξ.2) := by
  simp only [constraintForm_def, se3Dot_def, paperPointingCovectors, stdBasis_dotProduct_vec,
    smul_dotProduct, smul_eq_mul]

/-- The true tangent-space covectors $(\tilde\mu^1, \tilde\mu^2, \tilde\mu^3)$ defining
$T_{(R, p)}\mathcal{M}_1$ (0-indexed by `Fin 3`):
- $a = 0$: $\tilde\mu^1(R, p)(\Omega, v) = e_3^\top v$,
- $a = 1$: $\tilde\mu^2(R, p)(\Omega, v) = \Omega_3 + \rho^{-1}(b_2^\top v)$,
- $a = 2$: $\tilde\mu^3(R, p)(\Omega, v) = \Omega_2 - \rho^{-1}(b_3^\top v)$. -/
noncomputable def tangentPointingCovectors : Fin 3 → SE3 → Se3Vec
  | 0, _ => (0, stdBasis 2)
  | 1, g => (stdBasis 2, (radialDist g.2)⁻¹ • bodyAxis g.1 1)
  | 2, g => (stdBasis 1, -((radialDist g.2)⁻¹ • bodyAxis g.1 2))

/-- Definitional unfolding of `tangentPointingCovectors`. -/
theorem tangentPointingCovectors_def :
    tangentPointingCovectors = fun (a : Fin 3) (g : SE3) ↦ match a with
      | 0 => (0, stdBasis 2)
      | 1 => (stdBasis 2, (radialDist g.2)⁻¹ • bodyAxis g.1 1)
      | 2 => (stdBasis 1, -((radialDist g.2)⁻¹ • bodyAxis g.1 2)) := by
  funext a g; fin_cases a <;> rfl

/-- Evaluation of `tangentPointingCovectors` at $a = 0, 1, 2$. -/
@[simp]
theorem constraintForm_tangentPointingCovectors_zero (g : SE3) (ξ : Se3Vec) :
    constraintForm tangentPointingCovectors 0 g ξ = stdBasis 2 ⬝ᵥ ξ.2 := by
  simp [constraintForm_def, se3Dot_def, tangentPointingCovectors]

@[simp]
theorem constraintForm_tangentPointingCovectors_one (g : SE3) (ξ : Se3Vec) :
    constraintForm tangentPointingCovectors 1 g ξ =
      ξ.1 2 + (radialDist g.2)⁻¹ * (bodyAxis g.1 1 ⬝ᵥ ξ.2) := by
  simp only [constraintForm_def, se3Dot_def, tangentPointingCovectors, stdBasis_dotProduct_vec,
    smul_dotProduct, smul_eq_mul]

@[simp]
theorem constraintForm_tangentPointingCovectors_two (g : SE3) (ξ : Se3Vec) :
    constraintForm tangentPointingCovectors 2 g ξ =
      ξ.1 1 - (radialDist g.2)⁻¹ * (bodyAxis g.1 2 ⬝ᵥ ξ.2) := by
  simp only [constraintForm_def, se3Dot_def, tangentPointingCovectors, stdBasis_dotProduct_vec,
    neg_dotProduct, smul_dotProduct, smul_eq_mul]
  ring

/-- Derivative of $b_1(t) + \hat p(t)$ (Equations (19)–(20)) along a left-trivialized curve when
$(R(t), p(t)) \in \mathcal{M}$:
$$\frac{d}{dt}\bigl(b_1(t) + \hat p(t)\bigr) =
\Bigl(\Omega_3 + \frac{v_2}{\rho}\Bigr) b_2 + \Bigl(-\Omega_2 + \frac{v_3}{\rho}\Bigr) b_3.$$ -/
theorem hasDerivAt_bodyAxis_zero_add_unitRadial_on_pointingSet {S : Set ℝ} {R : ℝ → SO3}
    {p Ω v : ℝ → Fin 3 → ℝ} (hc : IsLeftTrivializedCurveOn S R p Ω v) {t : ℝ} (ht : t ∈ S)
    (hM : (R t, p t) ∈ pointingSet) :
    HasDerivAt (fun s ↦ bodyAxis (R s) 0 + unitRadial (p s))
      ((Ω t 2 + (radialDist (p t))⁻¹ * (bodyAxis (R t) 1 ⬝ᵥ v t)) • bodyAxis (R t) 1 +
        (-Ω t 1 + (radialDist (p t))⁻¹ * (bodyAxis (R t) 2 ⬝ᵥ v t)) • bodyAxis (R t) 2) t := by
  have hb := hasDerivAt_bodyAxis_zero hc ht
  have hp := hasDerivAt_unitRadial (hc t ht).1 hM.1.2
  have hproj : v t - (unitRadial (p t) ⬝ᵥ v t) • unitRadial (p t) =
      (bodyAxis (R t) 1 ⬝ᵥ v t) • bodyAxis (R t) 1 +
        (bodyAxis (R t) 2 ⬝ᵥ v t) • bodyAxis (R t) 2 := by
    have hpt : unitRadial (p t) = -bodyAxis (R t) 0 := by
      have := hM.2; rw [this, neg_neg]
    rw [hpt, neg_dotProduct, smul_neg, neg_smul, sub_neg_eq_add, ← sub_eq_add_neg]
    exact sub_proj_bodyAxis_zero (R t) (v t)
  refine (hb.add hp).congr_deriv ?_
  rw [hproj]
  ext k
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- **Exact velocity-level compatibility equivalence on $\mathcal{M}_1$**: for a left-trivialized
curve at $(R(t), p(t)) \in \mathcal{M}_1$, the configuration constraints $b_1 + \hat p = 0$ and
$e_3^\top p = z_0$ have vanishing first time derivatives at $t$ **if and only if**
$(\Omega(t), v(t)) \in \mathrm{constraintFiber}\,\mathrm{tangentPointingCovectors}\,(R(t), p(t))$
(i.e. $e_3^\top v = 0$, $\Omega_3 + v_2/\rho = 0$, and $\Omega_2 - v_3/\rho = 0$). -/
theorem hasDerivAt_pointing_and_altitude_eq_zero_iff {S : Set ℝ} {z₀ : ℝ} {R : ℝ → SO3}
    {p Ω v : ℝ → Fin 3 → ℝ} (hc : IsLeftTrivializedCurveOn S R p Ω v) {t : ℝ} (ht : t ∈ S)
    (hM1 : (R t, p t) ∈ pointingAltitudeSet z₀) :
    (HasDerivAt (fun s ↦ bodyAxis (R s) 0 + unitRadial (p s)) 0 t ∧
        HasDerivAt (fun s ↦ stdBasis 2 ⬝ᵥ p s - z₀) 0 t) ↔
      (Ω t, v t) ∈ constraintFiber tangentPointingCovectors (R t, p t) := by
  have hd_pt := hasDerivAt_bodyAxis_zero_add_unitRadial_on_pointingSet hc ht hM1.1
  have hd_alt : HasDerivAt (fun s ↦ stdBasis 2 ⬝ᵥ p s - z₀) (stdBasis 2 ⬝ᵥ v t) t := by
    simpa using
      (Dynamics.hasDerivAt_dotProduct (hasDerivAt_const t (stdBasis 2)) (hc t ht).1).sub_const z₀
  rw [mem_constraintFiber_iff]
  constructor
  · rintro ⟨hpt0, halt0⟩ a
    have hvec : (Ω t 2 + (radialDist (p t))⁻¹ * (bodyAxis (R t) 1 ⬝ᵥ v t)) • bodyAxis (R t) 1 +
        (-Ω t 1 + (radialDist (p t))⁻¹ * (bodyAxis (R t) 2 ⬝ᵥ v t)) • bodyAxis (R t) 2 = 0 :=
      hd_pt.unique hpt0
    have h1 : Ω t 2 + (radialDist (p t))⁻¹ * (bodyAxis (R t) 1 ⬝ᵥ v t) = 0 := by
      have hdot := congrArg (fun w ↦ bodyAxis (R t) 1 ⬝ᵥ w) hvec
      simpa [dotProduct_add, dotProduct_smul, bodyAxis_dotProduct_bodyAxis] using hdot
    have h2 : -Ω t 1 + (radialDist (p t))⁻¹ * (bodyAxis (R t) 2 ⬝ᵥ v t) = 0 := by
      have hdot := congrArg (fun w ↦ bodyAxis (R t) 2 ⬝ᵥ w) hvec
      simpa [dotProduct_add, dotProduct_smul, bodyAxis_dotProduct_bodyAxis] using hdot
    fin_cases a
    · simpa using hd_alt.unique halt0
    · simpa using h1
    · simpa using show Ω t 1 - (radialDist (p t))⁻¹ * (bodyAxis (R t) 2 ⬝ᵥ v t) = 0 by linarith
  · intro hmem
    have h0 : stdBasis 2 ⬝ᵥ v t = 0 := by simpa using hmem 0
    have h1 : Ω t 2 + (radialDist (p t))⁻¹ * (bodyAxis (R t) 1 ⬝ᵥ v t) = 0 := by
      simpa using hmem 1
    have h2 : Ω t 1 - (radialDist (p t))⁻¹ * (bodyAxis (R t) 2 ⬝ᵥ v t) = 0 := by
      simpa using hmem 2
    refine ⟨?_, ?_⟩
    · have h2' : -Ω t 1 + (radialDist (p t))⁻¹ * (bodyAxis (R t) 2 ⬝ᵥ v t) = 0 := by linarith
      simpa [h1, h2'] using hd_pt
    · simpa [h0] using hd_alt

/-- **Source erratum 2a counterexample**: at $(R(0), p(0)) = (\mathrm{diag}(-1, -1, 1),\, e_1) \in
\mathcal{M}_1(0)$ with velocity $v(0) = -e_2 = b_2(0)$ and body angular velocity
$\Omega(0) = e_3$, the paper's velocity constraints $\mu^1 = \mu^2 = \mu^3 = 0$ hold
($\Omega_3 = v_2/\rho = 1$), yet $\left.\frac{d}{dt}(b_1 + \hat p)\right|_{t=0} = 2 b_2(0) \neq 0$,
so the trajectory immediately leaves $\mathcal{M}$ and $\mathcal{M}_1$. -/
theorem not_hasDerivAt_pointing_of_paperPointingCovectors :
    ∃ (R : ℝ → SO3) (p Ω v : ℝ → Fin 3 → ℝ),
      IsLeftTrivializedCurve R p Ω v ∧
        (R 0, p 0) ∈ pointingAltitudeSet 0 ∧
        (Ω 0, v 0) ∈ constraintFiber paperPointingCovectors (R 0, p 0) ∧
        ¬ HasDerivAt (fun s ↦ bodyAxis (R s) 0 + unitRadial (p s)) 0 0 := by
  let R₀Mat : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![-1, -1, 1]
  have hR₀ : R₀Mat ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
    refine ⟨?_, ?_⟩
    · rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    · rw [Matrix.det_diagonal]
      norm_num [Fin.prod_univ_three]
  let R₀ : SO3 := ⟨R₀Mat, hR₀⟩
  let ω : Fin 3 → ℝ := stdBasis 2
  let R : ℝ → SO3 := fun t ↦
    R₀ * ⟨NormedSpace.exp (t • TauCeti.crossProductMatrix ℝ ω),
      Dynamics.exp_crossProductMatrix_mem_specialOrthogonalGroup t ω⟩
  let p : ℝ → Fin 3 → ℝ := fun t ↦ ![1, -t, 0]
  let v : ℝ → Fin 3 → ℝ := fun _ ↦ ![0, -1, 0]
  let Ω : ℝ → Fin 3 → ℝ := fun _ ↦ ω
  have hcurve : IsLeftTrivializedCurve R p Ω v := by
    intro t _
    have hneg : HasDerivAt (fun s : ℝ ↦ -s) (-1) t := (hasDerivAt_id' t).neg
    refine ⟨?_, fun i j ↦ ?_⟩
    · rw [hasDerivAt_pi]; intro k; fin_cases k
      · simpa [p, v] using hasDerivAt_const t (1 : ℝ)
      · simpa [p, v] using hneg
      · simpa [p, v] using hasDerivAt_const t (0 : ℝ)
    · have hexp := fun a b ↦
        Dynamics.hasDerivAt_exp_smul_entry (TauCeti.crossProductMatrix ℝ ω) t a b
      simp only [R, Submonoid.coe_mul, Matrix.mul_apply]
      refine (HasDerivAt.fun_sum fun k _ ↦ (hexp k j).const_mul (R₀Mat i k)).congr_deriv ?_
      simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc, Ω]
      exact Finset.sum_comm
  have hp0 : p 0 = stdBasis 0 := by ext i; fin_cases i <;> simp [p]
  have hρ0 : radialDist (p 0) = 1 := by
    rw [hp0, radialDist_eq_sqrt_dotProduct, stdBasis_dotProduct]; simp
  have hu0 : unitRadial (p 0) = stdBasis 0 := by
    rw [unitRadial_def, hρ0, inv_one, one_smul, hp0]
  have hR_at0 : R 0 = R₀ := by
    ext i j; simp [R]
  have hb0 : bodyAxis (R 0) 0 = -stdBasis 0 := by
    rw [hR_at0]; ext i; fin_cases i <;> simp [R₀, R₀Mat]
  have hb1 : bodyAxis (R 0) 1 = -stdBasis 1 := by
    rw [hR_at0]; ext i; fin_cases i <;> simp [R₀, R₀Mat]
  have hb2 : bodyAxis (R 0) 2 = stdBasis 2 := by
    rw [hR_at0]; ext i; fin_cases i <;> simp [R₀, R₀Mat]
  have hM1 : (R 0, p 0) ∈ pointingAltitudeSet 0 := by
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · rw [hb2, stdBasis_dotProduct]; simp
    · rw [hp0]; intro h; have := congrFun h 0; simp at this
    · rw [hb0, hu0]
    · rw [hp0, stdBasis_dotProduct]; simp
  have hv0 : v 0 = -stdBasis 1 := by ext i; fin_cases i <;> simp [v]
  have hpaper : (Ω 0, v 0) ∈ constraintFiber paperPointingCovectors (R 0, p 0) := by
    rw [mem_constraintFiber_iff]; intro a; fin_cases a
    · simp [hv0]
    · simp [Ω, ω, hρ0, hb1, hv0]
    · simp [Ω, ω, hρ0, hb2, hv0]
  refine ⟨R, p, Ω, v, hcurve, hM1, hpaper, fun hzero ↦ ?_⟩
  have hd := hasDerivAt_bodyAxis_zero_add_unitRadial_on_pointingSet hcurve (Set.mem_univ 0) hM1.1
  have heq := hd.unique hzero
  have hc1 := congrFun heq 1
  simp [Ω, ω, hρ0, hb1, hb2, hv0] at hc1

end VelocityCompatibility

/-! ### 3. Transversality on $\mathcal{M}_0$ and singular locus $e_3^\top R e_3 = 0$ -/

section Transversality

/-- Selected torque indices $\mathcal{I} = \{1, 2\}$ (1-based $\{2, 3\}$, corresponding to
$\tau_1 = 0$) for the 3-input pointing--altitude controller $(f, \tau_2, \tau_3)$. -/
def pointingTorqueIdx : Fin 2 → Fin 3 := ![1, 2]

/-- Definitional unfolding of `pointingTorqueIdx`. -/
theorem pointingTorqueIdx_def : pointingTorqueIdx = ![1, 2] := rfl

/-- `pointingTorqueIdx` is injective. -/
theorem injective_pointingTorqueIdx : Function.Injective pointingTorqueIdx := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all [pointingTorqueIdx]

/-- The three actuated velocity-space directions $(a_f(R), a_{\tau_2}, a_{\tau_3})$ are linearly
independent for every $R \in \mathrm{SO}(3)$ whenever $m \neq 0, J_1 \neq 0, J_2 \neq 0$. -/
theorem linearIndependent_pointing_controlDirection {m : ℝ} (hm : m ≠ 0) {J : Fin 3 → ℝ}
    (hJ1 : J 1 ≠ 0) (hJ2 : J 2 ≠ 0) (R : SO3) :
    Function.Injective (controlInputMap m J pointingTorqueIdx R) := by
  intro u₁ u₂ hu
  have h1 := congrArg Prod.fst hu
  have h2 := congrArg Prod.snd hu
  simp only [controlInputMap_apply, Fin.sum_univ_two, pointingTorqueIdx, Matrix.cons_val_zero,
    Matrix.cons_val_one, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    thrustDir_def, torqueDir_def, smul_zero, zero_add, add_zero] at h1 h2
  have hu0 : u₁ 0 = u₂ 0 := by
    have hdot := congrArg (fun w ↦ bodyAxis R 2 ⬝ᵥ w) h2
    simp only [dotProduct_smul, smul_eq_mul, bodyAxis_dotProduct_bodyAxis, ite_true,
      mul_one] at hdot
    exact mul_right_cancel₀ (inv_ne_zero hm) hdot
  have hu1 : u₁ 1 = u₂ 1 := by
    have hc := congrFun h1 1
    simp only [Pi.add_apply, Pi.smul_apply, Matrix.mulVec_diagonal, stdBasis_apply,
      smul_eq_mul] at hc
    norm_num at hc
    exact hc.resolve_right hJ1
  have hu2 : u₁ 2 = u₂ 2 := by
    have hc := congrFun h1 2
    simp only [Pi.add_apply, Pi.smul_apply, Matrix.mulVec_diagonal, stdBasis_apply,
      smul_eq_mul] at hc
    norm_num at hc
    exact hc.resolve_right hJ2
  ext l; fin_cases l <;> assumption

/-- Dimension of the effective control distribution $\mathcal{F}_g^{\{2, 3\}}$: for every
$R \in \mathrm{SO}(3)$, `effectiveControlSubspace m J pointingTorqueIdx R` has dimension $3$
whenever $m \neq 0$ and $J_1, J_2 \neq 0$. -/
theorem finrank_effectiveControlSubspace_pointing {m : ℝ} (hm : m ≠ 0) {J : Fin 3 → ℝ}
    (hJ1 : J 1 ≠ 0) (hJ2 : J 2 ≠ 0) (R : SO3) :
    Module.finrank ℝ (effectiveControlSubspace m J pointingTorqueIdx R) = 3 := by
  rw [effectiveControlSubspace_def,
    LinearMap.finrank_range_of_inj (linearIndependent_pointing_controlDirection hm hJ1 hJ2 R),
    Module.finrank_fin_fun]

private lemma couplingMatrix_tangentPointing_entries (m : ℝ) (J : Fin 3 → ℝ) (g : SE3) :
    couplingMatrix tangentPointingCovectors m J pointingTorqueIdx g =
      !![(stdBasis 2 ⬝ᵥ bodyAxis g.1 2) / m, 0, 0;
        0, 0, (J 2)⁻¹;
        -((radialDist g.2)⁻¹ * m⁻¹), (J 1)⁻¹, 0] := by
  ext a l
  refine Fin.cases ?_ (Fin.cases ?_ (fun i ↦ ?_)) l
  all_goals rw [couplingMatrix_def, controlDirection_def]
  all_goals simp only [Fin.cons_zero, Fin.cons_succ]
  all_goals (try fin_cases i)
  all_goals fin_cases a
  all_goals simp [tangentPointingCovectors, pointingTorqueIdx, thrustDir_def, torqueDir_def,
    se3Dot_def, stdBasis_apply, bodyAxis_dotProduct_bodyAxis, dotProduct_smul, smul_dotProduct,
    neg_dotProduct, div_eq_mul_inv, mul_comm]

private lemma couplingMatrix_paperPointing_entries (m : ℝ) (J : Fin 3 → ℝ) (g : SE3) :
    couplingMatrix paperPointingCovectors m J pointingTorqueIdx g =
      !![(stdBasis 2 ⬝ᵥ bodyAxis g.1 2) / m, 0, 0;
        0, 0, (J 2)⁻¹;
        (radialDist g.2)⁻¹ * m⁻¹, (J 1)⁻¹, 0] := by
  ext a l
  refine Fin.cases ?_ (Fin.cases ?_ (fun i ↦ ?_)) l
  all_goals rw [couplingMatrix_def, controlDirection_def]
  all_goals simp only [Fin.cons_zero, Fin.cons_succ]
  all_goals (try fin_cases i)
  all_goals fin_cases a
  all_goals simp [paperPointingCovectors, pointingTorqueIdx, thrustDir_def, torqueDir_def,
    se3Dot_def, stdBasis_apply, bodyAxis_dotProduct_bodyAxis, dotProduct_smul, smul_dotProduct,
    neg_dotProduct, div_eq_mul_inv, mul_comm]

/-- Determinant of the $3 \times 3$ coupling matrix for `tangentPointingCovectors`:
$$\det M_{\mathrm{true}}(R, p) = -\frac{e_3^\top R e_3}{m J_2 J_3}.$$ -/
theorem det_couplingMatrix_tangentPointing (m : ℝ) (J : Fin 3 → ℝ) (g : SE3) :
    (couplingMatrix tangentPointingCovectors m J pointingTorqueIdx g).det =
      -(stdBasis 2 ⬝ᵥ bodyAxis g.1 2) / (m * J 1 * J 2) := by
  rw [couplingMatrix_tangentPointing_entries, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_fin_one]
  ring_nf
  simp [mul_comm, mul_left_comm]

/-- Determinant of the $3 \times 3$ coupling matrix for `paperPointingCovectors`:
$$\det M_{\mathrm{paper}}(R, p) = -\frac{e_3^\top R e_3}{m J_2 J_3}.$$ -/
theorem det_couplingMatrix_paperPointing (m : ℝ) (J : Fin 3 → ℝ) (g : SE3) :
    (couplingMatrix paperPointingCovectors m J pointingTorqueIdx g).det =
      -(stdBasis 2 ⬝ᵥ bodyAxis g.1 2) / (m * J 1 * J 2) := by
  rw [couplingMatrix_paperPointing_entries, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_fin_one]
  ring_nf
  simp [mul_comm, mul_left_comm]

private lemma surjective_constraintLinearMap_tangentPointing (g : SE3) :
    Function.Surjective (constraintLinearMap tangentPointingCovectors g) := by
  intro w
  refine ⟨(![0,
      w 2 + (radialDist g.2)⁻¹ * (w 0 * (bodyAxis g.1 2 ⬝ᵥ stdBasis 2)),
      w 1 - (radialDist g.2)⁻¹ * (w 0 * (bodyAxis g.1 1 ⬝ᵥ stdBasis 2))],
    w 0 • stdBasis 2), ?_⟩
  ext a
  fin_cases a <;>
    simp [dotProduct_smul]

private lemma surjective_constraintLinearMap_paperPointing (g : SE3) :
    Function.Surjective (constraintLinearMap paperPointingCovectors g) := by
  intro w
  refine ⟨(![0,
      w 2 - (radialDist g.2)⁻¹ * (w 0 * (bodyAxis g.1 2 ⬝ᵥ stdBasis 2)),
      w 1 + (radialDist g.2)⁻¹ * (w 0 * (bodyAxis g.1 1 ⬝ᵥ stdBasis 2))],
    w 0 • stdBasis 2), ?_⟩
  ext a
  fin_cases a <;>
    simp [dotProduct_smul]

/-- Dimension of the true tangent space $T_g\mathcal{M}_1$: for every $g \in \mathrm{SE}(3)$,
`constraintFiber tangentPointingCovectors g` has dimension $3$ (codimension $3$ in
$\mathbb{R}^6$). -/
theorem finrank_constraintFiber_tangentPointing (g : SE3) :
    Module.finrank ℝ (constraintFiber tangentPointingCovectors g) = 3 := by
  have h := finrank_constraintFiber (surjective_constraintLinearMap_tangentPointing g)
  omega

/-- Dimension of the paper's constraint fiber $\mathcal{D}_g^{\mathrm{paper}}$: for every
$g \in \mathrm{SE}(3)$, `constraintFiber paperPointingCovectors g` has dimension $3$
(codimension $3$ in $\mathbb{R}^6$). -/
theorem finrank_constraintFiber_paperPointing (g : SE3) :
    Module.finrank ℝ (constraintFiber paperPointingCovectors g) = 3 := by
  have h := finrank_constraintFiber (surjective_constraintLinearMap_paperPointing g)
  omega

/-- **Transversality theorem for $T\mathcal{M}_1$**: for $m \neq 0$ and $J_1, J_2 \neq 0$, the
true task tangent space $T_g\mathcal{M}_1$ and the effective control distribution
$\mathcal{F}_g^{\{2, 3\}}$ are transversal ($\mathbb{R}^6 = T_g\mathcal{M}_1 \oplus
\mathcal{F}_g^{\{2, 3\}}$) **if and only if** $e_3^\top R e_3 \neq 0$. -/
theorem isCompl_tangentPointing_iff {m : ℝ} (hm : m ≠ 0) {J : Fin 3 → ℝ}
    (hJ1 : J 1 ≠ 0) (hJ2 : J 2 ≠ 0) (g : SE3) :
    IsCompl (constraintFiber tangentPointingCovectors g)
        (effectiveControlSubspace m J pointingTorqueIdx g.1) ↔
      stdBasis 2 ⬝ᵥ bodyAxis g.1 2 ≠ 0 := by
  have hden : m * J 1 * J 2 ≠ 0 := mul_ne_zero (mul_ne_zero hm hJ1) hJ2
  have hdet_iff : (couplingMatrix tangentPointingCovectors m J pointingTorqueIdx g).det ≠ 0 ↔
      stdBasis 2 ⬝ᵥ bodyAxis g.1 2 ≠ 0 := by
    rw [det_couplingMatrix_tangentPointing, neg_div, neg_ne_zero, div_ne_zero_iff]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hden⟩⟩
  exact ⟨fun hc ↦ hdet_iff.mp (det_couplingMatrix_ne_zero_of_isCompl hc
      (surjective_constraintLinearMap_tangentPointing g)),
    fun hs3 ↦ (isCompl_constraintFiber_effectiveControlSubspace_of_det_ne_zero
      (hdet_iff.mpr hs3)).1⟩

/-- **Transversality theorem for $\mathcal{D}^{\mathrm{paper}}$**: for $m \neq 0$ and
$J_1, J_2 \neq 0$, $\mathcal{D}_g^{\mathrm{paper}}$ and $\mathcal{F}_g^{\{2, 3\}}$ are
transversal **if and only if** $e_3^\top R e_3 \neq 0$. -/
theorem isCompl_paperPointing_iff {m : ℝ} (hm : m ≠ 0) {J : Fin 3 → ℝ}
    (hJ1 : J 1 ≠ 0) (hJ2 : J 2 ≠ 0) (g : SE3) :
    IsCompl (constraintFiber paperPointingCovectors g)
        (effectiveControlSubspace m J pointingTorqueIdx g.1) ↔
      stdBasis 2 ⬝ᵥ bodyAxis g.1 2 ≠ 0 := by
  have hden : m * J 1 * J 2 ≠ 0 := mul_ne_zero (mul_ne_zero hm hJ1) hJ2
  have hdet_iff : (couplingMatrix paperPointingCovectors m J pointingTorqueIdx g).det ≠ 0 ↔
      stdBasis 2 ⬝ᵥ bodyAxis g.1 2 ≠ 0 := by
    rw [det_couplingMatrix_paperPointing, neg_div, neg_ne_zero, div_ne_zero_iff]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hden⟩⟩
  exact ⟨fun hc ↦ hdet_iff.mp (det_couplingMatrix_ne_zero_of_isCompl hc
      (surjective_constraintLinearMap_paperPointing g)),
    fun hs3 ↦ (isCompl_constraintFiber_effectiveControlSubspace_of_det_ne_zero
      (hdet_iff.mpr hs3)).1⟩

/-- When $e_3^\top R e_3 = 0$ and $p \neq 0$ ($m, J_1 \neq 0$), the nonzero velocity vector
$(\Omega, v) = (e_2, \rho b_3)$ lies in $T_g\mathcal{M}_1 \cap \mathcal{F}_g^{\{2, 3\}}$. -/
theorem singular_intersection_mem_tangentPointing {m : ℝ} (hm : m ≠ 0) {J : Fin 3 → ℝ}
    (hJ1 : J 1 ≠ 0) {g : SE3} (hs3 : stdBasis 2 ⬝ᵥ bodyAxis g.1 2 = 0) (hp : g.2 ≠ 0) :
    (stdBasis 1, radialDist g.2 • bodyAxis g.1 2) ∈
      constraintFiber tangentPointingCovectors g ⊓
        effectiveControlSubspace m J pointingTorqueIdx g.1 := by
  have hρ : radialDist g.2 ≠ 0 := (radialDist_pos_iff g.2).mpr hp |>.ne'
  rw [Submodule.mem_inf]
  refine ⟨?_, ?_⟩
  · rw [mem_constraintFiber_iff]; intro a; fin_cases a
    · simp [dotProduct_smul, hs3]
    · simp [dotProduct_smul, bodyAxis_dotProduct_bodyAxis]
    · simp [dotProduct_smul, bodyAxis_dotProduct_bodyAxis, inv_mul_cancel₀ hρ]
  · refine ⟨![m * radialDist g.2, J 1, 0], ?_⟩
    simp only [controlInputMap_apply, Fin.sum_univ_two, pointingTorqueIdx, Matrix.cons_val_zero,
      Matrix.cons_val_one, thrustDir_def, torqueDir_def]
    ext1
    · ext i; fin_cases i <;>
        simp [stdBasis_apply, mul_inv_cancel₀ hJ1]
    · ext i
      simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
        smul_eq_mul, mul_zero, add_zero]
      field_simp [hm]

/-- When $e_3^\top R e_3 = 0$ and $p \neq 0$ ($m, J_1 \neq 0$), the nonzero velocity vector
$(\Omega, v) = (-e_2, \rho b_3)$ lies in $\mathcal{D}_g^{\mathrm{paper}} \cap
\mathcal{F}_g^{\{2, 3\}}$. -/
theorem singular_intersection_mem_paperPointing {m : ℝ} (hm : m ≠ 0) {J : Fin 3 → ℝ}
    (hJ1 : J 1 ≠ 0) {g : SE3} (hs3 : stdBasis 2 ⬝ᵥ bodyAxis g.1 2 = 0) (hp : g.2 ≠ 0) :
    (-stdBasis 1, radialDist g.2 • bodyAxis g.1 2) ∈
      constraintFiber paperPointingCovectors g ⊓
        effectiveControlSubspace m J pointingTorqueIdx g.1 := by
  have hρ : radialDist g.2 ≠ 0 := (radialDist_pos_iff g.2).mpr hp |>.ne'
  rw [Submodule.mem_inf]
  refine ⟨?_, ?_⟩
  · rw [mem_constraintFiber_iff]; intro a; fin_cases a
    · simp [dotProduct_smul, hs3]
    · simp [dotProduct_smul, bodyAxis_dotProduct_bodyAxis]
    · simp [dotProduct_smul, bodyAxis_dotProduct_bodyAxis, inv_mul_cancel₀ hρ]
  · refine ⟨![m * radialDist g.2, -J 1, 0], ?_⟩
    simp only [controlInputMap_apply, Fin.sum_univ_two, pointingTorqueIdx, Matrix.cons_val_zero,
      Matrix.cons_val_one, thrustDir_def, torqueDir_def]
    ext1
    · ext i; fin_cases i <;>
        simp [stdBasis_apply, mul_inv_cancel₀ hJ1]
    · ext i
      simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
        smul_eq_mul, mul_zero, add_zero]
      field_simp [hm]

/-- **Source erratum 2b note (Section III-B, line 596)**: for any $g \in \mathrm{SE}(3)$ with
$p \neq 0$, the vector $(\Omega, v) = (e_2, b_3)$ (`(stdBasis 1, bodyAxis g.1 2)`) never belongs
to $\mathcal{D}_g^{\mathrm{paper}}$ because $\mu^3(e_2, b_3) = 1 + \rho^{-1} > 1 \neq 0$
(and belongs to $T_g\mathcal{M}_1$ only when $\rho = 1$). -/
theorem not_stdBasis_bodyAxis_two_mem_paperPointing {g : SE3} (hp : g.2 ≠ 0) :
    (stdBasis 1, bodyAxis g.1 2) ∉ constraintFiber paperPointingCovectors g := by
  intro hmem
  have h2 := mem_constraintFiber_iff.mp hmem 2
  simp only [constraintForm_paperPointingCovectors_two, stdBasis_apply, ite_true,
    bodyAxis_dotProduct_bodyAxis, mul_one] at h2
  have hρ_pos : 0 < radialDist g.2 := (radialDist_pos_iff g.2).mpr hp
  linarith [inv_pos.mpr hρ_pos]

end Transversality

end Papers.arxiv_2602_24268
