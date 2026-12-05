module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiqing Pan, Jiwei Jia, Lian Zhang,
   "Second-Order Area/Volume-Preserving PFEMs for Surface Diffusion via Simpson--Boole Geometric
   Identities", arXiv:2606.29195, https://arxiv.org/abs/2606.29195. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_29195.Curve2D
public import Papers.arxiv_2606_29195.FiniteDifferenceCoeffs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Second-Order Area-Preserving PFEM and Newton Solver in 2D

Formalization of Section 2.3–2.4 of Zhiqing Pan, Jiwei Jia, and Lian Zhang,
*Second-Order Area/Volume-Preserving PFEMs for Surface Diffusion via Simpson--Boole Geometric
Identities* (`arXiv:2606.29195`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_29195.massLumpedNormalPairing2D`,
  `Papers.arxiv_2606_29195.massLumpedScalarNormalPairing2D`,
  `Papers.arxiv_2606_29195.massLumpedNormalPairing2D_const`: mass-lumped pairings with
  piecewise-constant segment normals and their reduction to `areaPairing2D` under constant test
  functions.
* `Papers.arxiv_2606_29195.spNormal2D`, `Papers.arxiv_2606_29195.edgeLen2D_smul_spNormal2D`:
  the structure-preserving normal vector on the predicted geometry.
* `Papers.arxiv_2606_29195.IsBgn1Predictor2D`, `Papers.arxiv_2606_29195.IsBgnAcStep2D`,
  `Papers.arxiv_2606_29195.IsBgnAcTrajectory2D`: the first-order BGN predictor and the
  second-order three-level area-preserving BGN/AC scheme.
* `Papers.arxiv_2606_29195.two_step_area_conservation_2d`,
  `Papers.arxiv_2606_29195.exact_area_conservation_2d`,
  `Papers.arxiv_2606_29195.IsBgnAcStabilizedStep2D`,
  `Papers.arxiv_2606_29195.two_step_area_conservation_2d_stabilized`: exact discrete area
  conservation over two time steps and across full trajectories, including the Lagrange-multiplier
  stabilized variant.
* `Papers.arxiv_2606_29195.residual2D₁`, `Papers.arxiv_2606_29195.residual2D₂`,
  `Papers.arxiv_2606_29195.newtonJacobian2D₁`, `Papers.arxiv_2606_29195.newtonJacobian2D₂`,
  `Papers.arxiv_2606_29195.IsNewtonStep2D`, `Papers.arxiv_2606_29195.residual2D₁_const_two_tau`,
  `Papers.arxiv_2606_29195.residual2D_linearization_exact`: the nonlinear residuals, the
  Newton-type Jacobian, and its exact directional expansion.
* `Papers.arxiv_2606_29195.isBgn1Predictor2D_unitSquare2D`,
  `Papers.arxiv_2606_29195.isBgnAcStep2D_unitSquare2D`: non-vacuity stationary equilibrium
  witnesses on the nondegenerate unit square with constant discrete curvature.
-/

public section

namespace Papers.arxiv_2606_29195

/-! ### Mass-lumped normal pairings and structure-preserving normal -/

/-- Mass-lumped discrete pairing `(U, φ n)^h_Γ` between a vertex-valued vector field `U` and a
piecewise-linear scalar test function `φ` multiplied by a piecewise-constant segment normal `n`. -/
noncomputable def massLumpedNormalPairing2D {N : ℕ} [NeZero N] (X : Curve2D N)
    (U : Curve2D N) (φ : ScalarField2D N) (n : Fin N → Vec2) : ℝ :=
  (1 / 2 : ℝ) * ∑ j : Fin N,
    edgeLen2D X j * (φ (nextIdx j) * inner ℝ (U (nextIdx j)) (n j) + φ j * inner ℝ (U j) (n j))

/-- Unapplied definitional equality for `massLumpedNormalPairing2D`. -/
theorem massLumpedNormalPairing2D_def {N : ℕ} [NeZero N] (X : Curve2D N) :
    massLumpedNormalPairing2D X = fun U φ n ↦
      (1 / 2 : ℝ) * ∑ j : Fin N,
        edgeLen2D X j *
          (φ (nextIdx j) * inner ℝ (U (nextIdx j)) (n j) + φ j * inner ℝ (U j) (n j)) := by
  rfl

/-- Applied definitional equality for `massLumpedNormalPairing2D`. -/
@[simp]
theorem massLumpedNormalPairing2D_apply {N : ℕ} [NeZero N] (X : Curve2D N)
    (U : Curve2D N) (φ : ScalarField2D N) (n : Fin N → Vec2) :
    massLumpedNormalPairing2D X U φ n =
      (1 / 2 : ℝ) * ∑ j : Fin N,
        edgeLen2D X j *
          (φ (nextIdx j) * inner ℝ (U (nextIdx j)) (n j) + φ j * inner ℝ (U j) (n j)) := by
  rfl

/-- Vanishing of `massLumpedNormalPairing2D` when the velocity field is zero. -/
theorem massLumpedNormalPairing2D_zero_vel {N : ℕ} [NeZero N] (X : Curve2D N)
    (φ : ScalarField2D N) (n : Fin N → Vec2) :
    massLumpedNormalPairing2D X 0 φ n = 0 := by
  simp [massLumpedNormalPairing2D_apply]

/-- Additivity of `massLumpedNormalPairing2D` in the velocity argument. -/
theorem massLumpedNormalPairing2D_add_vel {N : ℕ} [NeZero N] (X : Curve2D N)
    (U₁ U₂ : Curve2D N) (φ : ScalarField2D N) (n : Fin N → Vec2) :
    massLumpedNormalPairing2D X (fun j ↦ U₁ j + U₂ j) φ n =
      massLumpedNormalPairing2D X U₁ φ n + massLumpedNormalPairing2D X U₂ φ n := by
  simp only [massLumpedNormalPairing2D_apply, inner_add_left]
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Scalar homogeneity of `massLumpedNormalPairing2D` in the velocity argument. -/
theorem massLumpedNormalPairing2D_smul_vel {N : ℕ} [NeZero N] (X : Curve2D N)
    (c : ℝ) (U : Curve2D N) (φ : ScalarField2D N) (n : Fin N → Vec2) :
    massLumpedNormalPairing2D X (fun j ↦ c • U j) φ n =
      c * massLumpedNormalPairing2D X U φ n := by
  simp only [massLumpedNormalPairing2D_apply, inner_smul_left, RCLike.conj_to_real]
  have hterm : ∀ j : Fin N,
      edgeLen2D X j *
          (φ (nextIdx j) * (c * inner ℝ (U (nextIdx j)) (n j)) +
            φ j * (c * inner ℝ (U j) (n j))) =
        c * (edgeLen2D X j *
          (φ (nextIdx j) * inner ℝ (U (nextIdx j)) (n j) + φ j * inner ℝ (U j) (n j))) :=
    fun j ↦ by ring
  simp_rw [hterm, ← Finset.mul_sum]
  ring

/-- Vanishing of `massLumpedNormalPairing2D` when the segment normal field is zero. -/
theorem massLumpedNormalPairing2D_zero_normal {N : ℕ} [NeZero N] (X : Curve2D N)
    (U : Curve2D N) (φ : ScalarField2D N) :
    massLumpedNormalPairing2D X U φ 0 = 0 := by
  simp [massLumpedNormalPairing2D_apply]

/-- Additivity of `massLumpedNormalPairing2D` in the segment normal argument. -/
theorem massLumpedNormalPairing2D_add_normal {N : ℕ} [NeZero N] (X : Curve2D N)
    (U : Curve2D N) (φ : ScalarField2D N) (n₁ n₂ : Fin N → Vec2) :
    massLumpedNormalPairing2D X U φ (fun j ↦ n₁ j + n₂ j) =
      massLumpedNormalPairing2D X U φ n₁ + massLumpedNormalPairing2D X U φ n₂ := by
  simp only [massLumpedNormalPairing2D_apply, inner_add_right]
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Scalar homogeneity of `massLumpedNormalPairing2D` in the segment normal argument. -/
theorem massLumpedNormalPairing2D_smul_normal {N : ℕ} [NeZero N] (X : Curve2D N)
    (U : Curve2D N) (φ : ScalarField2D N) (c : ℝ) (n : Fin N → Vec2) :
    massLumpedNormalPairing2D X U φ (fun j ↦ c • n j) =
      c * massLumpedNormalPairing2D X U φ n := by
  simp only [massLumpedNormalPairing2D_apply, inner_smul_right]
  have hterm : ∀ j : Fin N,
      edgeLen2D X j *
          (φ (nextIdx j) * (c * inner ℝ (U (nextIdx j)) (n j)) +
            φ j * (c * inner ℝ (U j) (n j))) =
        c * (edgeLen2D X j *
          (φ (nextIdx j) * inner ℝ (U (nextIdx j)) (n j) + φ j * inner ℝ (U j) (n j))) :=
    fun j ↦ by ring
  simp_rw [hterm, ← Finset.mul_sum]
  ring

/-- Mass-lumped discrete pairing `(κ, n · ω)^h_Γ` between a piecewise-linear scalar curvature
field `κ` and the inner product of a piecewise-constant segment normal `n` with a vertex-valued
test vector field `ω`. -/
noncomputable def massLumpedScalarNormalPairing2D {N : ℕ} [NeZero N] (X : Curve2D N)
    (κ : ScalarField2D N) (n : Fin N → Vec2) (ω : Curve2D N) : ℝ :=
  (1 / 2 : ℝ) * ∑ j : Fin N,
    edgeLen2D X j * (κ (nextIdx j) * inner ℝ (n j) (ω (nextIdx j)) + κ j * inner ℝ (n j) (ω j))

/-- Unapplied definitional equality for `massLumpedScalarNormalPairing2D`. -/
theorem massLumpedScalarNormalPairing2D_def {N : ℕ} [NeZero N] (X : Curve2D N) :
    massLumpedScalarNormalPairing2D X = fun κ n ω ↦
      (1 / 2 : ℝ) * ∑ j : Fin N,
        edgeLen2D X j *
          (κ (nextIdx j) * inner ℝ (n j) (ω (nextIdx j)) + κ j * inner ℝ (n j) (ω j)) := by
  rfl

/-- Applied definitional equality for `massLumpedScalarNormalPairing2D`. -/
@[simp]
theorem massLumpedScalarNormalPairing2D_apply {N : ℕ} [NeZero N] (X : Curve2D N)
    (κ : ScalarField2D N) (n : Fin N → Vec2) (ω : Curve2D N) :
    massLumpedScalarNormalPairing2D X κ n ω =
      (1 / 2 : ℝ) * ∑ j : Fin N,
        edgeLen2D X j *
          (κ (nextIdx j) * inner ℝ (n j) (ω (nextIdx j)) + κ j * inner ℝ (n j) (ω j)) := by
  rfl

/-- Vanishing of `massLumpedScalarNormalPairing2D` when the scalar field is zero. -/
theorem massLumpedScalarNormalPairing2D_zero_scalar {N : ℕ} [NeZero N] (X : Curve2D N)
    (n : Fin N → Vec2) (ω : Curve2D N) :
    massLumpedScalarNormalPairing2D X 0 n ω = 0 := by
  simp [massLumpedScalarNormalPairing2D_apply]

/-- Additivity of `massLumpedScalarNormalPairing2D` in the scalar curvature argument. -/
theorem massLumpedScalarNormalPairing2D_add_scalar {N : ℕ} [NeZero N] (X : Curve2D N)
    (κ₁ κ₂ : ScalarField2D N) (n : Fin N → Vec2) (ω : Curve2D N) :
    massLumpedScalarNormalPairing2D X (fun j ↦ κ₁ j + κ₂ j) n ω =
      massLumpedScalarNormalPairing2D X κ₁ n ω + massLumpedScalarNormalPairing2D X κ₂ n ω := by
  simp only [massLumpedScalarNormalPairing2D_apply]
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Scalar homogeneity of `massLumpedScalarNormalPairing2D` in the scalar curvature argument. -/
theorem massLumpedScalarNormalPairing2D_smul_scalar {N : ℕ} [NeZero N] (X : Curve2D N)
    (c : ℝ) (κ : ScalarField2D N) (n : Fin N → Vec2) (ω : Curve2D N) :
    massLumpedScalarNormalPairing2D X (fun j ↦ c * κ j) n ω =
      c * massLumpedScalarNormalPairing2D X κ n ω := by
  simp only [massLumpedScalarNormalPairing2D_apply]
  have hterm : ∀ j : Fin N,
      edgeLen2D X j *
          (c * κ (nextIdx j) * inner ℝ (n j) (ω (nextIdx j)) +
            c * κ j * inner ℝ (n j) (ω j)) =
        c * (edgeLen2D X j *
          (κ (nextIdx j) * inner ℝ (n j) (ω (nextIdx j)) + κ j * inner ℝ (n j) (ω j))) :=
    fun j ↦ by ring
  simp_rw [hterm, ← Finset.mul_sum]
  ring

/-- Structure-preserving normal vector `n^{m+1}_j = -(h^{m+1}_j)^⊥ / |h̃^{m+1}_j|` evaluated with
the metric factor of the predicted curve `Xtilde` and the rotated edge of `Xp1`. -/
noncomputable def spNormal2D {N : ℕ} [NeZero N] (Xtilde Xp1 : Curve2D N) (j : Fin N) : Vec2 :=
  (edgeLen2D Xtilde j)⁻¹ • (-perp2D (edgeVec2D Xp1 j))

/-- Unapplied definitional equality for `spNormal2D`. -/
theorem spNormal2D_def {N : ℕ} [NeZero N] (Xtilde Xp1 : Curve2D N) :
    spNormal2D Xtilde Xp1 = fun j ↦ (edgeLen2D Xtilde j)⁻¹ • (-perp2D (edgeVec2D Xp1 j)) := by
  rfl

/-- Applied definitional equality for `spNormal2D`. -/
@[simp]
theorem spNormal2D_apply {N : ℕ} [NeZero N] (Xtilde Xp1 : Curve2D N) (j : Fin N) :
    spNormal2D Xtilde Xp1 j = (edgeLen2D Xtilde j)⁻¹ • (-perp2D (edgeVec2D Xp1 j)) := by
  rfl

/-- When `Xp1 = Xtilde`, `spNormal2D` reduces to the discrete outward unit normal `unitNormal2D`. -/
@[simp]
theorem spNormal2D_self {N : ℕ} [NeZero N] (X : Curve2D N) :
    spNormal2D X X = unitNormal2D X := by
  rw [spNormal2D_def, unitNormal2D_def]

/-- Vanishing of `spNormal2D` when the second curve argument is zero. -/
theorem spNormal2D_zero_right {N : ℕ} [NeZero N] (Xtilde : Curve2D N) (j : Fin N) :
    spNormal2D Xtilde 0 j = 0 := by
  simp [spNormal2D_apply, edgeVec2D_apply]

/-- Additivity of `spNormal2D` in its second curve argument. -/
theorem spNormal2D_add_right {N : ℕ} [NeZero N] (Xtilde Y₁ Y₂ : Curve2D N) (j : Fin N) :
    spNormal2D Xtilde (fun i ↦ Y₁ i + Y₂ i) j =
      spNormal2D Xtilde Y₁ j + spNormal2D Xtilde Y₂ j := by
  have hedge : edgeVec2D (fun i ↦ Y₁ i + Y₂ i) j = edgeVec2D Y₁ j + edgeVec2D Y₂ j := by
    simp only [edgeVec2D_apply]
    module
  rw [spNormal2D_apply, hedge, perp2D_add, neg_add, smul_add, spNormal2D_apply, spNormal2D_apply]

/-- Scalar homogeneity of `spNormal2D` in its second curve argument. -/
theorem spNormal2D_smul_right {N : ℕ} [NeZero N] (Xtilde : Curve2D N) (c : ℝ)
    (Y : Curve2D N) (j : Fin N) :
    spNormal2D Xtilde (fun i ↦ c • Y i) j = c • spNormal2D Xtilde Y j := by
  have hedge : edgeVec2D (fun i ↦ c • Y i) j = c • edgeVec2D Y j := by
    simp only [edgeVec2D_apply]
    module
  rw [spNormal2D_apply, hedge, perp2D_smul, ← smul_neg, smul_comm, spNormal2D_apply]

/-- Multiplying `spNormal2D Xtilde Xp1 j` by the predicted segment length `edgeLen2D Xtilde j`
cancels the metric factor on a nondegenerate curve `Xtilde` and recovers
`-perp2D (edgeVec2D Xp1 j)`. -/
theorem edgeLen2D_smul_spNormal2D {N : ℕ} [NeZero N] {Xtilde : Curve2D N}
    (hX : IsNondegenerateCurve2D Xtilde) (Xp1 : Curve2D N) (j : Fin N) :
    edgeLen2D Xtilde j • spNormal2D Xtilde Xp1 j = -perp2D (edgeVec2D Xp1 j) := by
  rw [spNormal2D_apply, smul_smul, mul_inv_cancel₀ (hX.edgeLen2D_ne_zero j), one_smul]

/-- Testing `massLumpedNormalPairing2D` against a constant scalar field `fun _ ↦ c` and the
metric-scaled normal `(edgeLen2D X j)⁻¹ • (-perp2D (edgeVec2D Y j))` on a nondegenerate curve `X`
recovers `c * areaPairing2D U Y`. -/
theorem massLumpedNormalPairing2D_const {N : ℕ} [NeZero N] {X : Curve2D N}
    (hX : IsNondegenerateCurve2D X) (U Y : Curve2D N) (c : ℝ) :
    massLumpedNormalPairing2D X U (fun _ ↦ c)
        (fun j ↦ (edgeLen2D X j)⁻¹ • (-perp2D (edgeVec2D Y j))) =
      c * areaPairing2D U Y := by
  rw [massLumpedNormalPairing2D_apply, areaPairing2D_apply]
  have hterm : ∀ j : Fin N,
      edgeLen2D X j *
          (c * inner ℝ (U (nextIdx j)) ((edgeLen2D X j)⁻¹ • (-perp2D (edgeVec2D Y j))) +
            c * inner ℝ (U j) ((edgeLen2D X j)⁻¹ • (-perp2D (edgeVec2D Y j)))) =
        c * inner ℝ (U (nextIdx j) + U j) (-perp2D (edgeVec2D Y j)) := by
    intro j
    have hlen : edgeLen2D X j ≠ 0 := hX.edgeLen2D_ne_zero j
    rw [inner_smul_right, inner_smul_right, inner_add_left]
    calc edgeLen2D X j *
          (c * ((edgeLen2D X j)⁻¹ * inner ℝ (U (nextIdx j)) (-perp2D (edgeVec2D Y j))) +
            c * ((edgeLen2D X j)⁻¹ * inner ℝ (U j) (-perp2D (edgeVec2D Y j))))
        = c * ((edgeLen2D X j * (edgeLen2D X j)⁻¹) *
            (inner ℝ (U (nextIdx j)) (-perp2D (edgeVec2D Y j)) +
              inner ℝ (U j) (-perp2D (edgeVec2D Y j)))) := by ring
      _ = c * (inner ℝ (U (nextIdx j)) (-perp2D (edgeVec2D Y j)) +
            inner ℝ (U j) (-perp2D (edgeVec2D Y j))) := by
          rw [mul_inv_cancel₀ hlen, one_mul]
  simp_rw [hterm, ← Finset.mul_sum]
  ring

/-- Specialization of `massLumpedNormalPairing2D_const` to the discrete outward unit normal
`unitNormal2D X`. -/
theorem massLumpedNormalPairing2D_const_unitNormal2D {N : ℕ} [NeZero N] {X : Curve2D N}
    (hX : IsNondegenerateCurve2D X) (U : Curve2D N) (c : ℝ) :
    massLumpedNormalPairing2D X U (fun _ ↦ c) (unitNormal2D X) = c * areaPairing2D U X := by
  simpa [unitNormal2D_def] using massLumpedNormalPairing2D_const hX U X c

/-- Specialization of `massLumpedNormalPairing2D_const` to the structure-preserving normal
`spNormal2D Xtilde Xp1`. -/
theorem massLumpedNormalPairing2D_const_spNormal2D {N : ℕ} [NeZero N] {Xtilde : Curve2D N}
    (hXtilde : IsNondegenerateCurve2D Xtilde) (U Xp1 : Curve2D N) (c : ℝ) :
    massLumpedNormalPairing2D Xtilde U (fun _ ↦ c) (spNormal2D Xtilde Xp1) =
      c * areaPairing2D U Xp1 := by
  simpa [spNormal2D_def] using massLumpedNormalPairing2D_const hXtilde U Xp1 c

/-! ### Classical BGN1 predictor and second-order BGN/AC scheme -/

/-- One step of the classical first-order Barrett--Garcke--Nürnberg (BGN1) predictor from `Xm` with
time step `τ`, producing `(Xtilde, κtilde)`. -/
def IsBgn1Predictor2D {N : ℕ} [NeZero N] (τ : ℝ)
    (Xm Xtilde : Curve2D N) (κtilde : ScalarField2D N) : Prop :=
  (∀ φ : ScalarField2D N,
    massLumpedNormalPairing2D Xm (fun j ↦ τ⁻¹ • (Xtilde j - Xm j)) φ (unitNormal2D Xm) +
      stiffnessInner2D Xm κtilde φ = 0) ∧
  (∀ ω : Curve2D N,
    massLumpedScalarNormalPairing2D Xm κtilde (unitNormal2D Xm) ω -
      stiffnessInner2DVec Xm Xtilde ω = 0)

/-- Definitional equality for `IsBgn1Predictor2D`. -/
theorem isBgn1Predictor2D_def {N : ℕ} [NeZero N] (τ : ℝ)
    (Xm Xtilde : Curve2D N) (κtilde : ScalarField2D N) :
    IsBgn1Predictor2D τ Xm Xtilde κtilde =
      ((∀ φ : ScalarField2D N,
        massLumpedNormalPairing2D Xm (fun j ↦ τ⁻¹ • (Xtilde j - Xm j)) φ (unitNormal2D Xm) +
          stiffnessInner2D Xm κtilde φ = 0) ∧
      (∀ ω : Curve2D N,
        massLumpedScalarNormalPairing2D Xm κtilde (unitNormal2D Xm) ω -
          stiffnessInner2DVec Xm Xtilde ω = 0)) := by
  rfl

/-- Characterization of `IsBgn1Predictor2D` as a conjunction of its discrete velocity and curvature
equations. -/
@[simp]
theorem isBgn1Predictor2D_iff {N : ℕ} [NeZero N] (τ : ℝ)
    (Xm Xtilde : Curve2D N) (κtilde : ScalarField2D N) :
    IsBgn1Predictor2D τ Xm Xtilde κtilde ↔
      (∀ φ : ScalarField2D N,
        massLumpedNormalPairing2D Xm (fun j ↦ τ⁻¹ • (Xtilde j - Xm j)) φ (unitNormal2D Xm) +
          stiffnessInner2D Xm κtilde φ = 0) ∧
      (∀ ω : Curve2D N,
        massLumpedScalarNormalPairing2D Xm κtilde (unitNormal2D Xm) ω -
          stiffnessInner2DVec Xm Xtilde ω = 0) :=
  Iff.rfl

/-- One step of the second-order three-level area-preserving BGN/AC parametric finite element
scheme advancing `(Xm1, κm1)` and `(Xm, κm)` to `(Xp1, κp1)` using the predicted geometry
`Xtilde`. -/
def IsBgnAcStep2D {N : ℕ} [NeZero N] (τ : ℝ)
    (Xm1 Xm Xp1 Xtilde : Curve2D N) (κm1 _κm κp1 : ScalarField2D N) : Prop :=
  (∀ φ : ScalarField2D N,
    (1 / 6 : ℝ) *
      (massLumpedNormalPairing2D Xtilde (quadTimeDerivRight τ Xm1 Xm Xp1) φ
        (spNormal2D Xtilde Xp1) +
        stiffnessInner2D Xtilde κp1 φ) +
    (4 / 6 : ℝ) *
      (massLumpedNormalPairing2D Xm (quadTimeDerivMid τ Xm1 Xm Xp1) φ (unitNormal2D Xm) +
        stiffnessInner2D Xm (fun j ↦ (1 / 2 : ℝ) * (κp1 j + κm1 j)) φ) +
    (1 / 6 : ℝ) *
      (massLumpedNormalPairing2D Xm1 (quadTimeDerivLeft τ Xm1 Xm Xp1) φ (unitNormal2D Xm1) +
        stiffnessInner2D Xm1 κm1 φ) = 0) ∧
  (∀ ω : Curve2D N,
    massLumpedScalarNormalPairing2D Xtilde κp1 (unitNormal2D Xtilde) ω -
      stiffnessInner2DVec Xtilde Xp1 ω = 0)

/-- Definitional equality for `IsBgnAcStep2D`. -/
theorem isBgnAcStep2D_def {N : ℕ} [NeZero N] (τ : ℝ)
    (Xm1 Xm Xp1 Xtilde : Curve2D N) (κm1 κm κp1 : ScalarField2D N) :
    IsBgnAcStep2D τ Xm1 Xm Xp1 Xtilde κm1 κm κp1 =
      ((∀ φ : ScalarField2D N,
        (1 / 6 : ℝ) *
          (massLumpedNormalPairing2D Xtilde (quadTimeDerivRight τ Xm1 Xm Xp1) φ
            (spNormal2D Xtilde Xp1) +
            stiffnessInner2D Xtilde κp1 φ) +
        (4 / 6 : ℝ) *
          (massLumpedNormalPairing2D Xm (quadTimeDerivMid τ Xm1 Xm Xp1) φ (unitNormal2D Xm) +
            stiffnessInner2D Xm (fun j ↦ (1 / 2 : ℝ) * (κp1 j + κm1 j)) φ) +
        (1 / 6 : ℝ) *
          (massLumpedNormalPairing2D Xm1 (quadTimeDerivLeft τ Xm1 Xm Xp1) φ (unitNormal2D Xm1) +
            stiffnessInner2D Xm1 κm1 φ) = 0) ∧
      (∀ ω : Curve2D N,
        massLumpedScalarNormalPairing2D Xtilde κp1 (unitNormal2D Xtilde) ω -
          stiffnessInner2DVec Xtilde Xp1 ω = 0)) := by
  rfl

/-- Characterization of `IsBgnAcStep2D` as a conjunction of its Simpson-weighted velocity equation
and its predicted-geometry curvature equation. -/
@[simp]
theorem isBgnAcStep2D_iff {N : ℕ} [NeZero N] (τ : ℝ)
    (Xm1 Xm Xp1 Xtilde : Curve2D N) (κm1 κm κp1 : ScalarField2D N) :
    IsBgnAcStep2D τ Xm1 Xm Xp1 Xtilde κm1 κm κp1 ↔
      (∀ φ : ScalarField2D N,
        (1 / 6 : ℝ) *
          (massLumpedNormalPairing2D Xtilde (quadTimeDerivRight τ Xm1 Xm Xp1) φ
            (spNormal2D Xtilde Xp1) +
            stiffnessInner2D Xtilde κp1 φ) +
        (4 / 6 : ℝ) *
          (massLumpedNormalPairing2D Xm (quadTimeDerivMid τ Xm1 Xm Xp1) φ (unitNormal2D Xm) +
            stiffnessInner2D Xm (fun j ↦ (1 / 2 : ℝ) * (κp1 j + κm1 j)) φ) +
        (1 / 6 : ℝ) *
          (massLumpedNormalPairing2D Xm1 (quadTimeDerivLeft τ Xm1 Xm Xp1) φ (unitNormal2D Xm1) +
            stiffnessInner2D Xm1 κm1 φ) = 0) ∧
      (∀ ω : Curve2D N,
        massLumpedScalarNormalPairing2D Xtilde κp1 (unitNormal2D Xtilde) ω -
          stiffnessInner2DVec Xtilde Xp1 ω = 0) :=
  Iff.rfl

/-- Full time-marching BGN/AC trajectory `(X m, κ m)` with BGN1 predictor states
`(Xtilde (m + 1), κtilde (m + 1))` at every step `m ≥ 1`. -/
def IsBgnAcTrajectory2D {N : ℕ} [NeZero N] (τ : ℝ)
    (X Xtilde : ℕ → Curve2D N) (κ κtilde : ℕ → ScalarField2D N) : Prop :=
  ∀ m : ℕ, 1 ≤ m →
    IsBgn1Predictor2D τ (X m) (Xtilde (m + 1)) (κtilde (m + 1)) ∧
    IsBgnAcStep2D τ (X (m - 1)) (X m) (X (m + 1)) (Xtilde (m + 1))
      (κ (m - 1)) (κ m) (κ (m + 1))

/-- Definitional equality for `IsBgnAcTrajectory2D`. -/
theorem isBgnAcTrajectory2D_def {N : ℕ} [NeZero N] (τ : ℝ)
    (X Xtilde : ℕ → Curve2D N) (κ κtilde : ℕ → ScalarField2D N) :
    IsBgnAcTrajectory2D τ X Xtilde κ κtilde =
      (∀ m : ℕ, 1 ≤ m →
        IsBgn1Predictor2D τ (X m) (Xtilde (m + 1)) (κtilde (m + 1)) ∧
        IsBgnAcStep2D τ (X (m - 1)) (X m) (X (m + 1)) (Xtilde (m + 1))
          (κ (m - 1)) (κ m) (κ (m + 1))) := by
  rfl

/-- Characterization of `IsBgnAcTrajectory2D`. -/
@[simp]
theorem isBgnAcTrajectory2D_iff {N : ℕ} [NeZero N] (τ : ℝ)
    (X Xtilde : ℕ → Curve2D N) (κ κtilde : ℕ → ScalarField2D N) :
    IsBgnAcTrajectory2D τ X Xtilde κ κtilde ↔
      ∀ m : ℕ, 1 ≤ m →
        IsBgn1Predictor2D τ (X m) (Xtilde (m + 1)) (κtilde (m + 1)) ∧
        IsBgnAcStep2D τ (X (m - 1)) (X m) (X (m + 1)) (Xtilde (m + 1))
          (κ (m - 1)) (κ m) (κ (m + 1)) :=
  Iff.rfl

/-! ### Exact discrete area conservation and Lagrange-multiplier stabilization -/

/-- Auxiliary identity showing that on any curve `X` (even without nondegeneracy), testing
`massLumpedNormalPairing2D X U (fun _ ↦ c) (unitNormal2D X)` recovers `c * areaPairing2D U X`. -/
private theorem massLumpedNormalPairing2D_const_unitNormal2D_any {N : ℕ} [NeZero N]
    (X U : Curve2D N) (c : ℝ) :
    massLumpedNormalPairing2D X U (fun _ ↦ c) (unitNormal2D X) = c * areaPairing2D U X := by
  rw [massLumpedNormalPairing2D_apply, areaPairing2D_apply]
  have hterm : ∀ j : Fin N,
      edgeLen2D X j *
          (c * inner ℝ (U (nextIdx j)) (unitNormal2D X j) +
            c * inner ℝ (U j) (unitNormal2D X j)) =
        c * inner ℝ (U (nextIdx j) + U j) (-perp2D (edgeVec2D X j)) := by
    intro j
    by_cases hlen : edgeLen2D X j = 0
    · have hnorm : ‖edgeVec2D X j‖ = 0 := by rwa [edgeLen2D_apply] at hlen
      have hedge : edgeVec2D X j = 0 := norm_eq_zero.mp hnorm
      rw [hlen, hedge, zero_mul, perp2D_zero, neg_zero, inner_zero_right, mul_zero]
    · rw [unitNormal2D_apply, inner_smul_right, inner_smul_right, inner_add_left]
      calc edgeLen2D X j *
            (c * ((edgeLen2D X j)⁻¹ * inner ℝ (U (nextIdx j)) (-perp2D (edgeVec2D X j))) +
              c * ((edgeLen2D X j)⁻¹ * inner ℝ (U j) (-perp2D (edgeVec2D X j))))
          = c * ((edgeLen2D X j * (edgeLen2D X j)⁻¹) *
              (inner ℝ (U (nextIdx j)) (-perp2D (edgeVec2D X j)) +
                inner ℝ (U j) (-perp2D (edgeVec2D X j)))) := by ring
        _ = c * (inner ℝ (U (nextIdx j)) (-perp2D (edgeVec2D X j)) +
              inner ℝ (U j) (-perp2D (edgeVec2D X j))) := by
            rw [mul_inv_cancel₀ hlen, one_mul]
  simp_rw [hterm, ← Finset.mul_sum]
  ring

/-- Helper evaluating the Simpson-weighted sum of the three discrete normal velocity terms at the
constant test function `φ ≡ 2 * τ` as `enclosedArea2D Xl - enclosedArea2D Xm1`. -/
private theorem simpson_velocity_pairing_const_two_tau {N : ℕ} [NeZero N] {τ : ℝ}
    {Xm1 Xm Xl Xtilde : Curve2D N} (hτ : τ ≠ 0) (hXtilde : IsNondegenerateCurve2D Xtilde) :
    (1 / 6 : ℝ) *
        massLumpedNormalPairing2D Xtilde (quadTimeDerivRight τ Xm1 Xm Xl) (fun _ ↦ 2 * τ)
          (spNormal2D Xtilde Xl) +
      (4 / 6 : ℝ) *
        massLumpedNormalPairing2D Xm (quadTimeDerivMid τ Xm1 Xm Xl) (fun _ ↦ 2 * τ)
          (unitNormal2D Xm) +
      (1 / 6 : ℝ) *
        massLumpedNormalPairing2D Xm1 (quadTimeDerivLeft τ Xm1 Xm Xl) (fun _ ↦ 2 * τ)
          (unitNormal2D Xm1) =
      enclosedArea2D Xl - enclosedArea2D Xm1 := by
  have h2τ : 2 * τ ≠ 0 := mul_ne_zero two_ne_zero hτ
  have hR :
      massLumpedNormalPairing2D Xtilde (quadTimeDerivRight τ Xm1 Xm Xl) (fun _ ↦ 2 * τ)
          (spNormal2D Xtilde Xl) =
        areaPairing2D (fun j ↦ (3 : ℝ) • Xl j - (4 : ℝ) • Xm j + Xm1 j) Xl := by
    rw [massLumpedNormalPairing2D_const_spNormal2D hXtilde]
    have hsmul : quadTimeDerivRight τ Xm1 Xm Xl =
        fun j ↦ (2 * τ)⁻¹ • ((3 : ℝ) • Xl j - (4 : ℝ) • Xm j + Xm1 j) := rfl
    rw [hsmul, areaPairing2D_smul_left, ← mul_assoc, mul_inv_cancel₀ h2τ, one_mul]
  have hM :
      massLumpedNormalPairing2D Xm (quadTimeDerivMid τ Xm1 Xm Xl) (fun _ ↦ 2 * τ)
          (unitNormal2D Xm) =
        areaPairing2D (fun j ↦ Xl j - Xm1 j) Xm := by
    rw [massLumpedNormalPairing2D_const_unitNormal2D_any]
    have hsmul : quadTimeDerivMid τ Xm1 Xm Xl = fun j ↦ (2 * τ)⁻¹ • (Xl j - Xm1 j) := rfl
    rw [hsmul, areaPairing2D_smul_left, ← mul_assoc, mul_inv_cancel₀ h2τ, one_mul]
  have hL :
      massLumpedNormalPairing2D Xm1 (quadTimeDerivLeft τ Xm1 Xm Xl) (fun _ ↦ 2 * τ)
          (unitNormal2D Xm1) =
        areaPairing2D (fun j ↦ -Xl j + (4 : ℝ) • Xm j - (3 : ℝ) • Xm1 j) Xm1 := by
    rw [massLumpedNormalPairing2D_const_unitNormal2D_any]
    have hsmul : quadTimeDerivLeft τ Xm1 Xm Xl =
        fun j ↦ (2 * τ)⁻¹ • (-Xl j + (4 : ℝ) • Xm j - (3 : ℝ) • Xm1 j) := rfl
    rw [hsmul, areaPairing2D_smul_left, ← mul_assoc, mul_inv_cancel₀ h2τ, one_mul]
  rw [hR, hM, hL, enclosedArea2D_sub_eq_simpson Xm1 Xm Xl]
  ring

/-- Two-step exact area conservation for the second-order BGN/AC scheme: any solution step
`(Xp1, κp1)` satisfies `enclosedArea2D Xp1 = enclosedArea2D Xm1`. -/
theorem two_step_area_conservation_2d {N : ℕ} [NeZero N] {τ : ℝ}
    {Xm1 Xm Xp1 Xtilde : Curve2D N} {κm1 κm κp1 : ScalarField2D N}
    (hτ : τ ≠ 0) (hXtilde : IsNondegenerateCurve2D Xtilde)
    (hstep : IsBgnAcStep2D τ Xm1 Xm Xp1 Xtilde κm1 κm κp1) :
    enclosedArea2D Xp1 = enclosedArea2D Xm1 := by
  have hvel := hstep.1 (fun _ ↦ 2 * τ)
  simp only [stiffnessInner2D_const_right, add_zero] at hvel
  rw [simpson_velocity_pairing_const_two_tau hτ hXtilde] at hvel
  exact sub_eq_zero.mp hvel

/-- Exact discrete area conservation across all time levels `m : ℕ` when the first step
preserves area (`enclosedArea2D (X 1) = enclosedArea2D (X 0)`) and every subsequent step satisfies
`IsBgnAcStep2D` with a nondegenerate predicted curve. -/
theorem exact_area_conservation_2d {N : ℕ} [NeZero N] {τ : ℝ}
    (X Xtilde : ℕ → Curve2D N) (κ : ℕ → ScalarField2D N)
    (hτ : τ ≠ 0) (h1 : enclosedArea2D (X 1) = enclosedArea2D (X 0))
    (hnd : ∀ m : ℕ, 1 ≤ m → IsNondegenerateCurve2D (Xtilde (m + 1)))
    (hsteps : ∀ m : ℕ, 1 ≤ m →
      IsBgnAcStep2D τ (X (m - 1)) (X m) (X (m + 1)) (Xtilde (m + 1))
        (κ (m - 1)) (κ m) (κ (m + 1))) :
    ∀ m : ℕ, enclosedArea2D (X m) = enclosedArea2D (X 0) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases m with _ | _ | k
    · rfl
    · exact h1
    · have hk1 : 1 ≤ k + 1 := Nat.le_add_left 1 k
      have heq := two_step_area_conservation_2d hτ (hnd (k + 1) hk1) (hsteps (k + 1) hk1)
      have hsub : k + 1 - 1 = k := Nat.add_sub_cancel k 1
      rw [hsub] at heq
      exact heq.trans (ih k (by omega))

/-- Trajectory-level corollary of `exact_area_conservation_2d` for `IsBgnAcTrajectory2D`. -/
theorem exact_area_conservation_2d_of_trajectory {N : ℕ} [NeZero N] {τ : ℝ}
    (X Xtilde : ℕ → Curve2D N) (κ κtilde : ℕ → ScalarField2D N)
    (hτ : τ ≠ 0) (h1 : enclosedArea2D (X 1) = enclosedArea2D (X 0))
    (hnd : ∀ m : ℕ, 1 ≤ m → IsNondegenerateCurve2D (Xtilde (m + 1)))
    (htraj : IsBgnAcTrajectory2D τ X Xtilde κ κtilde) :
    ∀ m : ℕ, enclosedArea2D (X m) = enclosedArea2D (X 0) :=
  exact_area_conservation_2d X Xtilde κ hτ h1 hnd fun m hm ↦ (htraj m hm).2

/-- Lagrange-multiplier energy-stabilized variant of the second-order BGN/AC step, scaling the
three curvature-diffusion stiffness terms by `1 + lam`. -/
def IsBgnAcStabilizedStep2D {N : ℕ} [NeZero N] (τ lam : ℝ)
    (Xm1 Xm Xp1 Xtilde : Curve2D N) (κm1 _κm κp1 : ScalarField2D N) : Prop :=
  (∀ φ : ScalarField2D N,
    (1 / 6 : ℝ) *
      (massLumpedNormalPairing2D Xtilde (quadTimeDerivRight τ Xm1 Xm Xp1) φ
        (spNormal2D Xtilde Xp1) +
        (1 + lam) * stiffnessInner2D Xtilde κp1 φ) +
    (4 / 6 : ℝ) *
      (massLumpedNormalPairing2D Xm (quadTimeDerivMid τ Xm1 Xm Xp1) φ (unitNormal2D Xm) +
        (1 + lam) * stiffnessInner2D Xm (fun j ↦ (1 / 2 : ℝ) * (κp1 j + κm1 j)) φ) +
    (1 / 6 : ℝ) *
      (massLumpedNormalPairing2D Xm1 (quadTimeDerivLeft τ Xm1 Xm Xp1) φ (unitNormal2D Xm1) +
        (1 + lam) * stiffnessInner2D Xm1 κm1 φ) = 0) ∧
  (∀ ω : Curve2D N,
    massLumpedScalarNormalPairing2D Xtilde κp1 (unitNormal2D Xtilde) ω -
      stiffnessInner2DVec Xtilde Xp1 ω = 0)

/-- Definitional equality for `IsBgnAcStabilizedStep2D`. -/
theorem isBgnAcStabilizedStep2D_def {N : ℕ} [NeZero N] (τ lam : ℝ)
    (Xm1 Xm Xp1 Xtilde : Curve2D N) (κm1 κm κp1 : ScalarField2D N) :
    IsBgnAcStabilizedStep2D τ lam Xm1 Xm Xp1 Xtilde κm1 κm κp1 =
      ((∀ φ : ScalarField2D N,
        (1 / 6 : ℝ) *
          (massLumpedNormalPairing2D Xtilde (quadTimeDerivRight τ Xm1 Xm Xp1) φ
            (spNormal2D Xtilde Xp1) +
            (1 + lam) * stiffnessInner2D Xtilde κp1 φ) +
        (4 / 6 : ℝ) *
          (massLumpedNormalPairing2D Xm (quadTimeDerivMid τ Xm1 Xm Xp1) φ (unitNormal2D Xm) +
            (1 + lam) * stiffnessInner2D Xm (fun j ↦ (1 / 2 : ℝ) * (κp1 j + κm1 j)) φ) +
        (1 / 6 : ℝ) *
          (massLumpedNormalPairing2D Xm1 (quadTimeDerivLeft τ Xm1 Xm Xp1) φ (unitNormal2D Xm1) +
            (1 + lam) * stiffnessInner2D Xm1 κm1 φ) = 0) ∧
      (∀ ω : Curve2D N,
        massLumpedScalarNormalPairing2D Xtilde κp1 (unitNormal2D Xtilde) ω -
          stiffnessInner2DVec Xtilde Xp1 ω = 0)) := by
  rfl

/-- Characterization of `IsBgnAcStabilizedStep2D`. -/
@[simp]
theorem isBgnAcStabilizedStep2D_iff {N : ℕ} [NeZero N] (τ lam : ℝ)
    (Xm1 Xm Xp1 Xtilde : Curve2D N) (κm1 κm κp1 : ScalarField2D N) :
    IsBgnAcStabilizedStep2D τ lam Xm1 Xm Xp1 Xtilde κm1 κm κp1 ↔
      (∀ φ : ScalarField2D N,
        (1 / 6 : ℝ) *
          (massLumpedNormalPairing2D Xtilde (quadTimeDerivRight τ Xm1 Xm Xp1) φ
            (spNormal2D Xtilde Xp1) +
            (1 + lam) * stiffnessInner2D Xtilde κp1 φ) +
        (4 / 6 : ℝ) *
          (massLumpedNormalPairing2D Xm (quadTimeDerivMid τ Xm1 Xm Xp1) φ (unitNormal2D Xm) +
            (1 + lam) * stiffnessInner2D Xm (fun j ↦ (1 / 2 : ℝ) * (κp1 j + κm1 j)) φ) +
        (1 / 6 : ℝ) *
          (massLumpedNormalPairing2D Xm1 (quadTimeDerivLeft τ Xm1 Xm Xp1) φ (unitNormal2D Xm1) +
            (1 + lam) * stiffnessInner2D Xm1 κm1 φ) = 0) ∧
      (∀ ω : Curve2D N,
        massLumpedScalarNormalPairing2D Xtilde κp1 (unitNormal2D Xtilde) ω -
          stiffnessInner2DVec Xtilde Xp1 ω = 0) :=
  Iff.rfl

/-- Setting the Lagrange multiplier `lam = 0` recovers the unstabilized `IsBgnAcStep2D`. -/
theorem isBgnAcStabilizedStep2D_zero_iff {N : ℕ} [NeZero N] (τ : ℝ)
    (Xm1 Xm Xp1 Xtilde : Curve2D N) (κm1 κm κp1 : ScalarField2D N) :
    IsBgnAcStabilizedStep2D τ 0 Xm1 Xm Xp1 Xtilde κm1 κm κp1 ↔
      IsBgnAcStep2D τ Xm1 Xm Xp1 Xtilde κm1 κm κp1 := by
  simp [IsBgnAcStabilizedStep2D, IsBgnAcStep2D]

/-- Exact two-step area conservation holds identically for the Lagrange-multiplier stabilized
BGN/AC scheme for every scalar multiplier `lam : ℝ`. -/
theorem two_step_area_conservation_2d_stabilized {N : ℕ} [NeZero N] {τ lam : ℝ}
    {Xm1 Xm Xp1 Xtilde : Curve2D N} {κm1 κm κp1 : ScalarField2D N}
    (hτ : τ ≠ 0) (hXtilde : IsNondegenerateCurve2D Xtilde)
    (hstep : IsBgnAcStabilizedStep2D τ lam Xm1 Xm Xp1 Xtilde κm1 κm κp1) :
    enclosedArea2D Xp1 = enclosedArea2D Xm1 := by
  have hvel := hstep.1 (fun _ ↦ 2 * τ)
  simp only [stiffnessInner2D_const_right, mul_zero, add_zero] at hvel
  rw [simpson_velocity_pairing_const_two_tau hτ hXtilde] at hvel
  exact sub_eq_zero.mp hvel

/-! ### Newton-type iterative solver and exact directional linearization -/

/-- First nonlinear residual `R₁^l(φ)` of the BGN/AC velocity equation evaluated at `(Xl, κl)`. -/
noncomputable def residual2D₁ {N : ℕ} [NeZero N] (τ : ℝ)
    (Xm1 Xm Xtilde : Curve2D N) (κm1 : ScalarField2D N)
    (Xl : Curve2D N) (κl : ScalarField2D N) (φ : ScalarField2D N) : ℝ :=
  (1 / 6 : ℝ) *
    (massLumpedNormalPairing2D Xtilde (quadTimeDerivRight τ Xm1 Xm Xl) φ
      (spNormal2D Xtilde Xl) +
      stiffnessInner2D Xtilde κl φ) +
  (4 / 6 : ℝ) *
    (massLumpedNormalPairing2D Xm (quadTimeDerivMid τ Xm1 Xm Xl) φ (unitNormal2D Xm) +
      stiffnessInner2D Xm (fun j ↦ (1 / 2 : ℝ) * (κl j + κm1 j)) φ) +
  (1 / 6 : ℝ) *
    (massLumpedNormalPairing2D Xm1 (quadTimeDerivLeft τ Xm1 Xm Xl) φ (unitNormal2D Xm1) +
      stiffnessInner2D Xm1 κm1 φ)

/-- Unapplied definitional equality for `residual2D₁`. -/
theorem residual2D₁_def {N : ℕ} [NeZero N] (τ : ℝ)
    (Xm1 Xm Xtilde : Curve2D N) (κm1 : ScalarField2D N) :
    residual2D₁ τ Xm1 Xm Xtilde κm1 = fun Xl κl φ ↦
      (1 / 6 : ℝ) *
        (massLumpedNormalPairing2D Xtilde (quadTimeDerivRight τ Xm1 Xm Xl) φ
          (spNormal2D Xtilde Xl) +
          stiffnessInner2D Xtilde κl φ) +
      (4 / 6 : ℝ) *
        (massLumpedNormalPairing2D Xm (quadTimeDerivMid τ Xm1 Xm Xl) φ (unitNormal2D Xm) +
          stiffnessInner2D Xm (fun j ↦ (1 / 2 : ℝ) * (κl j + κm1 j)) φ) +
      (1 / 6 : ℝ) *
        (massLumpedNormalPairing2D Xm1 (quadTimeDerivLeft τ Xm1 Xm Xl) φ (unitNormal2D Xm1) +
          stiffnessInner2D Xm1 κm1 φ) := by
  rfl

/-- Applied definitional equality for `residual2D₁`. -/
@[simp]
theorem residual2D₁_apply {N : ℕ} [NeZero N] (τ : ℝ)
    (Xm1 Xm Xtilde : Curve2D N) (κm1 : ScalarField2D N)
    (Xl : Curve2D N) (κl : ScalarField2D N) (φ : ScalarField2D N) :
    residual2D₁ τ Xm1 Xm Xtilde κm1 Xl κl φ =
      (1 / 6 : ℝ) *
        (massLumpedNormalPairing2D Xtilde (quadTimeDerivRight τ Xm1 Xm Xl) φ
          (spNormal2D Xtilde Xl) +
          stiffnessInner2D Xtilde κl φ) +
      (4 / 6 : ℝ) *
        (massLumpedNormalPairing2D Xm (quadTimeDerivMid τ Xm1 Xm Xl) φ (unitNormal2D Xm) +
          stiffnessInner2D Xm (fun j ↦ (1 / 2 : ℝ) * (κl j + κm1 j)) φ) +
      (1 / 6 : ℝ) *
        (massLumpedNormalPairing2D Xm1 (quadTimeDerivLeft τ Xm1 Xm Xl) φ (unitNormal2D Xm1) +
          stiffnessInner2D Xm1 κm1 φ) := by
  rfl

/-- Second residual `R₂^l(ω)` of the BGN/AC curvature equation evaluated at `(Xl, κl)`. -/
noncomputable def residual2D₂ {N : ℕ} [NeZero N] (Xtilde : Curve2D N)
    (Xl : Curve2D N) (κl : ScalarField2D N) (ω : Curve2D N) : ℝ :=
  massLumpedScalarNormalPairing2D Xtilde κl (unitNormal2D Xtilde) ω -
    stiffnessInner2DVec Xtilde Xl ω

/-- Unapplied definitional equality for `residual2D₂`. -/
theorem residual2D₂_def {N : ℕ} [NeZero N] (Xtilde : Curve2D N) :
    residual2D₂ Xtilde = fun Xl κl ω ↦
      massLumpedScalarNormalPairing2D Xtilde κl (unitNormal2D Xtilde) ω -
        stiffnessInner2DVec Xtilde Xl ω := by
  rfl

/-- Applied definitional equality for `residual2D₂`. -/
@[simp]
theorem residual2D₂_apply {N : ℕ} [NeZero N] (Xtilde : Curve2D N)
    (Xl : Curve2D N) (κl : ScalarField2D N) (ω : Curve2D N) :
    residual2D₂ Xtilde Xl κl ω =
      massLumpedScalarNormalPairing2D Xtilde κl (unitNormal2D Xtilde) ω -
        stiffnessInner2DVec Xtilde Xl ω := by
  rfl

/-- `IsBgnAcStep2D` is equivalent to the vanishing of both residuals `residual2D₁` and
`residual2D₂` at `(Xp1, κp1)`. -/
theorem isBgnAcStep2D_iff_residual2D_eq_zero {N : ℕ} [NeZero N] (τ : ℝ)
    (Xm1 Xm Xp1 Xtilde : Curve2D N) (κm1 κm κp1 : ScalarField2D N) :
    IsBgnAcStep2D τ Xm1 Xm Xp1 Xtilde κm1 κm κp1 ↔
      (∀ φ : ScalarField2D N, residual2D₁ τ Xm1 Xm Xtilde κm1 Xp1 κp1 φ = 0) ∧
      (∀ ω : Curve2D N, residual2D₂ Xtilde Xp1 κp1 ω = 0) :=
  Iff.rfl

/-- Linearized Newton Jacobian operator `J₁` acting on increments `(δX, δκ)` at iterate `Xl`
in the velocity equation. -/
noncomputable def newtonJacobian2D₁ {N : ℕ} [NeZero N] (τ : ℝ)
    (Xm1 Xm Xtilde Xl δX : Curve2D N) (δκ φ : ScalarField2D N) : ℝ :=
  (1 / 6 : ℝ) *
    (massLumpedNormalPairing2D Xtilde (fun j ↦ (3 / (2 * τ)) • δX j) φ
      (spNormal2D Xtilde Xl) +
      massLumpedNormalPairing2D Xtilde (quadTimeDerivRight τ Xm1 Xm Xl) φ
        (spNormal2D Xtilde δX) +
      stiffnessInner2D Xtilde δκ φ) +
  (4 / 6 : ℝ) *
    (massLumpedNormalPairing2D Xm (fun j ↦ (2 * τ)⁻¹ • δX j) φ (unitNormal2D Xm) +
      stiffnessInner2D Xm (fun j ↦ (1 / 2 : ℝ) * δκ j) φ) +
  (1 / 6 : ℝ) *
    massLumpedNormalPairing2D Xm1 (fun j ↦ (-(2 * τ)⁻¹) • δX j) φ (unitNormal2D Xm1)

/-- Unapplied definitional equality for `newtonJacobian2D₁`. -/
theorem newtonJacobian2D₁_def {N : ℕ} [NeZero N] (τ : ℝ)
    (Xm1 Xm Xtilde Xl : Curve2D N) :
    newtonJacobian2D₁ τ Xm1 Xm Xtilde Xl = fun δX δκ φ ↦
      (1 / 6 : ℝ) *
        (massLumpedNormalPairing2D Xtilde (fun j ↦ (3 / (2 * τ)) • δX j) φ
          (spNormal2D Xtilde Xl) +
          massLumpedNormalPairing2D Xtilde (quadTimeDerivRight τ Xm1 Xm Xl) φ
            (spNormal2D Xtilde δX) +
          stiffnessInner2D Xtilde δκ φ) +
      (4 / 6 : ℝ) *
        (massLumpedNormalPairing2D Xm (fun j ↦ (2 * τ)⁻¹ • δX j) φ (unitNormal2D Xm) +
          stiffnessInner2D Xm (fun j ↦ (1 / 2 : ℝ) * δκ j) φ) +
      (1 / 6 : ℝ) *
        massLumpedNormalPairing2D Xm1 (fun j ↦ (-(2 * τ)⁻¹) • δX j) φ (unitNormal2D Xm1) := by
  rfl

/-- Applied definitional equality for `newtonJacobian2D₁`. -/
@[simp]
theorem newtonJacobian2D₁_apply {N : ℕ} [NeZero N] (τ : ℝ)
    (Xm1 Xm Xtilde Xl δX : Curve2D N) (δκ φ : ScalarField2D N) :
    newtonJacobian2D₁ τ Xm1 Xm Xtilde Xl δX δκ φ =
      (1 / 6 : ℝ) *
        (massLumpedNormalPairing2D Xtilde (fun j ↦ (3 / (2 * τ)) • δX j) φ
          (spNormal2D Xtilde Xl) +
          massLumpedNormalPairing2D Xtilde (quadTimeDerivRight τ Xm1 Xm Xl) φ
            (spNormal2D Xtilde δX) +
          stiffnessInner2D Xtilde δκ φ) +
      (4 / 6 : ℝ) *
        (massLumpedNormalPairing2D Xm (fun j ↦ (2 * τ)⁻¹ • δX j) φ (unitNormal2D Xm) +
          stiffnessInner2D Xm (fun j ↦ (1 / 2 : ℝ) * δκ j) φ) +
      (1 / 6 : ℝ) *
        massLumpedNormalPairing2D Xm1 (fun j ↦ (-(2 * τ)⁻¹) • δX j) φ (unitNormal2D Xm1) := by
  rfl

/-- Linearized Newton Jacobian operator `J₂` acting on increments `(δX, δκ)` in the curvature
equation. -/
noncomputable def newtonJacobian2D₂ {N : ℕ} [NeZero N] (Xtilde : Curve2D N)
    (δX : Curve2D N) (δκ : ScalarField2D N) (ω : Curve2D N) : ℝ :=
  massLumpedScalarNormalPairing2D Xtilde δκ (unitNormal2D Xtilde) ω -
    stiffnessInner2DVec Xtilde δX ω

/-- Unapplied definitional equality for `newtonJacobian2D₂`. -/
theorem newtonJacobian2D₂_def {N : ℕ} [NeZero N] (Xtilde : Curve2D N) :
    newtonJacobian2D₂ Xtilde = fun δX δκ ω ↦
      massLumpedScalarNormalPairing2D Xtilde δκ (unitNormal2D Xtilde) ω -
        stiffnessInner2DVec Xtilde δX ω := by
  rfl

/-- Applied definitional equality for `newtonJacobian2D₂`. -/
@[simp]
theorem newtonJacobian2D₂_apply {N : ℕ} [NeZero N] (Xtilde : Curve2D N)
    (δX : Curve2D N) (δκ : ScalarField2D N) (ω : Curve2D N) :
    newtonJacobian2D₂ Xtilde δX δκ ω =
      massLumpedScalarNormalPairing2D Xtilde δκ (unitNormal2D Xtilde) ω -
        stiffnessInner2DVec Xtilde δX ω := by
  rfl

/-- Linear system satisfied by the Newton increment `(δX, δκ)` at iterate `(Xl, κl)`. -/
def IsNewtonStep2D {N : ℕ} [NeZero N] (τ : ℝ)
    (Xm1 Xm Xtilde : Curve2D N) (κm1 : ScalarField2D N)
    (Xl δX : Curve2D N) (κl δκ : ScalarField2D N) : Prop :=
  (∀ φ : ScalarField2D N,
    newtonJacobian2D₁ τ Xm1 Xm Xtilde Xl δX δκ φ =
      -residual2D₁ τ Xm1 Xm Xtilde κm1 Xl κl φ) ∧
  (∀ ω : Curve2D N,
    newtonJacobian2D₂ Xtilde δX δκ ω =
      -residual2D₂ Xtilde Xl κl ω)

/-- Definitional equality for `IsNewtonStep2D`. -/
theorem isNewtonStep2D_def {N : ℕ} [NeZero N] (τ : ℝ)
    (Xm1 Xm Xtilde : Curve2D N) (κm1 : ScalarField2D N)
    (Xl δX : Curve2D N) (κl δκ : ScalarField2D N) :
    IsNewtonStep2D τ Xm1 Xm Xtilde κm1 Xl δX κl δκ =
      ((∀ φ : ScalarField2D N,
        newtonJacobian2D₁ τ Xm1 Xm Xtilde Xl δX δκ φ =
          -residual2D₁ τ Xm1 Xm Xtilde κm1 Xl κl φ) ∧
      (∀ ω : Curve2D N,
        newtonJacobian2D₂ Xtilde δX δκ ω =
          -residual2D₂ Xtilde Xl κl ω)) := by
  rfl

/-- Characterization of `IsNewtonStep2D`. -/
@[simp]
theorem isNewtonStep2D_iff {N : ℕ} [NeZero N] (τ : ℝ)
    (Xm1 Xm Xtilde : Curve2D N) (κm1 : ScalarField2D N)
    (Xl δX : Curve2D N) (κl δκ : ScalarField2D N) :
    IsNewtonStep2D τ Xm1 Xm Xtilde κm1 Xl δX κl δκ ↔
      (∀ φ : ScalarField2D N,
        newtonJacobian2D₁ τ Xm1 Xm Xtilde Xl δX δκ φ =
          -residual2D₁ τ Xm1 Xm Xtilde κm1 Xl κl φ) ∧
      (∀ ω : Curve2D N,
        newtonJacobian2D₂ Xtilde δX δκ ω =
          -residual2D₂ Xtilde Xl κl ω) :=
  Iff.rfl

/-- Evaluating the first residual `residual2D₁` at the constant test function `φ ≡ 2 * τ`
equals the exact discrete enclosed-area increment `enclosedArea2D Xl - enclosedArea2D Xm1`. -/
theorem residual2D₁_const_two_tau {N : ℕ} [NeZero N] {τ : ℝ}
    (Xm1 Xm Xtilde : Curve2D N) (κm1 : ScalarField2D N)
    (Xl : Curve2D N) (κl : ScalarField2D N)
    (hτ : τ ≠ 0) (hXtilde : IsNondegenerateCurve2D Xtilde) :
    residual2D₁ τ Xm1 Xm Xtilde κm1 Xl κl (fun _ ↦ 2 * τ) =
      enclosedArea2D Xl - enclosedArea2D Xm1 := by
  rw [residual2D₁_apply]
  simp only [stiffnessInner2D_const_right, add_zero]
  exact simpson_velocity_pairing_const_two_tau hτ hXtilde

private theorem stiffnessInner2D_add_left {N : ℕ} [NeZero N] (X : Curve2D N)
    (u₁ u₂ v : ScalarField2D N) :
    stiffnessInner2D X (fun j ↦ u₁ j + u₂ j) v =
      stiffnessInner2D X u₁ v + stiffnessInner2D X u₂ v := by
  simp only [stiffnessInner2D_apply, arclengthDerivScalar2D_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private theorem stiffnessInner2DVec_add_left {N : ℕ} [NeZero N] (X : Curve2D N)
    (U₁ U₂ V : Curve2D N) :
    stiffnessInner2DVec X (fun j ↦ U₁ j + U₂ j) V =
      stiffnessInner2DVec X U₁ V + stiffnessInner2DVec X U₂ V := by
  simp only [stiffnessInner2DVec_apply, arclengthDerivVec2D_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hdiff : (U₁ (nextIdx j) + U₂ (nextIdx j)) - (U₁ j + U₂ j) =
      (U₁ (nextIdx j) - U₁ j) + (U₂ (nextIdx j) - U₂ j) := by module
  rw [hdiff, smul_add, inner_add_left, mul_add]

/-- Exact directional expansion of `residual2D₁` under an increment `(δX, δκ)`, proving that
`newtonJacobian2D₁` is its exact Fréchet derivative with explicit quadratic remainder in `δX`. -/
theorem residual2D₁_linearization_exact {N : ℕ} [NeZero N] (τ : ℝ)
    (Xm1 Xm Xtilde : Curve2D N) (κm1 : ScalarField2D N)
    (Xl δX : Curve2D N) (κl δκ : ScalarField2D N) (φ : ScalarField2D N) :
    residual2D₁ τ Xm1 Xm Xtilde κm1 (fun j ↦ Xl j + δX j) (fun j ↦ κl j + δκ j) φ =
      residual2D₁ τ Xm1 Xm Xtilde κm1 Xl κl φ +
      newtonJacobian2D₁ τ Xm1 Xm Xtilde Xl δX δκ φ +
      (1 / 6 : ℝ) *
        massLumpedNormalPairing2D Xtilde (fun j ↦ (3 / (2 * τ)) • δX j) φ
          (spNormal2D Xtilde δX) := by
  have hRvel : quadTimeDerivRight τ Xm1 Xm (fun j ↦ Xl j + δX j) =
      fun j ↦ quadTimeDerivRight τ Xm1 Xm Xl j + (3 / (2 * τ)) • δX j := by
    funext j
    change (2 * τ)⁻¹ • ((3 : ℝ) • (Xl j + δX j) - (4 : ℝ) • Xm j + Xm1 j) =
      (2 * τ)⁻¹ • ((3 : ℝ) • Xl j - (4 : ℝ) • Xm j + Xm1 j) + (3 / (2 * τ)) • δX j
    have hcoeff : (2 * τ)⁻¹ * (3 : ℝ) = 3 / (2 * τ) := by ring
    rw [← hcoeff, mul_smul]
    module
  have hMvel : quadTimeDerivMid τ Xm1 Xm (fun j ↦ Xl j + δX j) =
      fun j ↦ quadTimeDerivMid τ Xm1 Xm Xl j + (2 * τ)⁻¹ • δX j := by
    funext j
    change (2 * τ)⁻¹ • ((Xl j + δX j) - Xm1 j) =
      (2 * τ)⁻¹ • (Xl j - Xm1 j) + (2 * τ)⁻¹ • δX j
    module
  have hLvel : quadTimeDerivLeft τ Xm1 Xm (fun j ↦ Xl j + δX j) =
      fun j ↦ quadTimeDerivLeft τ Xm1 Xm Xl j + (-(2 * τ)⁻¹) • δX j := by
    funext j
    change (2 * τ)⁻¹ • (-(Xl j + δX j) + (4 : ℝ) • Xm j - (3 : ℝ) • Xm1 j) =
      (2 * τ)⁻¹ • (-Xl j + (4 : ℝ) • Xm j - (3 : ℝ) • Xm1 j) + (-(2 * τ)⁻¹) • δX j
    module
  have hRnorm : spNormal2D Xtilde (fun j ↦ Xl j + δX j) =
      fun j ↦ spNormal2D Xtilde Xl j + spNormal2D Xtilde δX j := by
    funext j
    exact spNormal2D_add_right Xtilde Xl δX j
  have hMκ : (fun j ↦ (1 / 2 : ℝ) * ((κl j + δκ j) + κm1 j)) =
      fun j ↦ (1 / 2 : ℝ) * (κl j + κm1 j) + (1 / 2 : ℝ) * δκ j := by
    funext j
    ring
  rw [residual2D₁_apply, hRvel, hMvel, hLvel, hRnorm, hMκ,
    massLumpedNormalPairing2D_add_vel, massLumpedNormalPairing2D_add_normal,
    massLumpedNormalPairing2D_add_normal,
    massLumpedNormalPairing2D_add_vel, massLumpedNormalPairing2D_add_vel,
    stiffnessInner2D_add_left, stiffnessInner2D_add_left,
    residual2D₁_apply, newtonJacobian2D₁_apply]
  ring

/-- Exact directional expansion of `residual2D₂` under an increment `(δX, δκ)`, proving that
`residual2D₂` is affine in `(Xl, κl)` with exact derivative `newtonJacobian2D₂`. -/
theorem residual2D₂_linearization_exact {N : ℕ} [NeZero N] (Xtilde : Curve2D N)
    (Xl δX : Curve2D N) (κl δκ : ScalarField2D N) (ω : Curve2D N) :
    residual2D₂ Xtilde (fun j ↦ Xl j + δX j) (fun j ↦ κl j + δκ j) ω =
      residual2D₂ Xtilde Xl κl ω + newtonJacobian2D₂ Xtilde δX δκ ω := by
  rw [residual2D₂_apply, massLumpedScalarNormalPairing2D_add_scalar,
    stiffnessInner2DVec_add_left, residual2D₂_apply, newtonJacobian2D₂_apply]
  ring

/-- Combined exact directional expansion of both components `(residual2D₁, residual2D₂)` under an
increment `(δX, δκ)`. -/
theorem residual2D_linearization_exact {N : ℕ} [NeZero N] (τ : ℝ)
    (Xm1 Xm Xtilde : Curve2D N) (κm1 : ScalarField2D N)
    (Xl δX : Curve2D N) (κl δκ : ScalarField2D N) :
    (∀ φ : ScalarField2D N,
      residual2D₁ τ Xm1 Xm Xtilde κm1 (fun j ↦ Xl j + δX j) (fun j ↦ κl j + δκ j) φ =
        residual2D₁ τ Xm1 Xm Xtilde κm1 Xl κl φ +
        newtonJacobian2D₁ τ Xm1 Xm Xtilde Xl δX δκ φ +
        (1 / 6 : ℝ) *
          massLumpedNormalPairing2D Xtilde (fun j ↦ (3 / (2 * τ)) • δX j) φ
            (spNormal2D Xtilde δX)) ∧
    (∀ ω : Curve2D N,
      residual2D₂ Xtilde (fun j ↦ Xl j + δX j) (fun j ↦ κl j + δκ j) ω =
        residual2D₂ Xtilde Xl κl ω + newtonJacobian2D₂ Xtilde δX δκ ω) :=
  ⟨fun φ ↦ residual2D₁_linearization_exact τ Xm1 Xm Xtilde κm1 Xl δX κl δκ φ,
   fun ω ↦ residual2D₂_linearization_exact Xtilde Xl δX κl δκ ω⟩

/-- After one Newton step `(δX, δκ)` satisfying `IsNewtonStep2D`, the updated iterate
`(Xl + δX, κl + δκ)` eliminates the linear residual in `residual2D₁` (leaving only the
quadratic `δX` term) and satisfies `residual2D₂ = 0` identically. -/
theorem residual2D_newton_update {N : ℕ} [NeZero N] {τ : ℝ}
    {Xm1 Xm Xtilde : Curve2D N} {κm1 : ScalarField2D N}
    {Xl δX : Curve2D N} {κl δκ : ScalarField2D N}
    (hnewton : IsNewtonStep2D τ Xm1 Xm Xtilde κm1 Xl δX κl δκ) :
    (∀ φ : ScalarField2D N,
      residual2D₁ τ Xm1 Xm Xtilde κm1 (fun j ↦ Xl j + δX j) (fun j ↦ κl j + δκ j) φ =
        (1 / 6 : ℝ) *
          massLumpedNormalPairing2D Xtilde (fun j ↦ (3 / (2 * τ)) • δX j) φ
            (spNormal2D Xtilde δX)) ∧
    (∀ ω : Curve2D N,
      residual2D₂ Xtilde (fun j ↦ Xl j + δX j) (fun j ↦ κl j + δκ j) ω = 0) := by
  refine ⟨fun φ ↦ ?_, fun ω ↦ ?_⟩
  · rw [residual2D₁_linearization_exact, hnewton.1 φ]
    ring
  · rw [residual2D₂_linearization_exact, hnewton.2 ω]
    ring

/-! ### Non-vacuity witness on the unit square -/

private theorem edgeVec2D_unitSquare2D (j : Fin 4) :
    edgeVec2D unitSquare2D j =
      (![(EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0],
         (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 1],
         (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-1, 0],
         (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, -1]] : Fin 4 → Vec2) j := by
  fin_cases j <;>
    · ext i
      fin_cases i <;> simp [edgeVec2D_apply, unitSquare2D_apply, nextIdx_apply]

private theorem edgeLen2D_unitSquare2D (j : Fin 4) : edgeLen2D unitSquare2D j = 1 := by
  rw [edgeLen2D_apply, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_two, edgeVec2D_unitSquare2D]
  fin_cases j <;> simp

private theorem unitNormal2D_unitSquare2D (j : Fin 4) :
    unitNormal2D unitSquare2D j =
      (![(EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, -1],
         (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0],
         (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 1],
         (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-1, 0]] : Fin 4 → Vec2) j := by
  rw [unitNormal2D_apply, edgeLen2D_unitSquare2D, inv_one, one_smul, edgeVec2D_unitSquare2D]
  fin_cases j <;>
    · ext i
      fin_cases i <;> simp [perp2D_apply]

private theorem stiffnessInner2DVec_unitSquare2D_self (ω : Curve2D 4) :
    stiffnessInner2DVec unitSquare2D unitSquare2D ω =
      -(ω 0) 0 + (ω 1) 0 + (ω 2) 0 - (ω 3) 0 - (ω 0) 1 - (ω 1) 1 + (ω 2) 1 + (ω 3) 1 := by
  simp only [stiffnessInner2DVec_apply, Fin.sum_univ_four, arclengthDerivVec2D_apply,
    edgeLen2D_unitSquare2D, inv_one, one_smul, one_mul]
  simp [unitSquare2D_apply, nextIdx_apply, PiLp.inner_apply, Fin.sum_univ_two]
  ring

private theorem massLumpedScalarNormalPairing2D_unitSquare2D_two (ω : Curve2D 4) :
    massLumpedScalarNormalPairing2D unitSquare2D (fun _ ↦ 2) (unitNormal2D unitSquare2D) ω =
      -(ω 0) 0 + (ω 1) 0 + (ω 2) 0 - (ω 3) 0 - (ω 0) 1 - (ω 1) 1 + (ω 2) 1 + (ω 3) 1 := by
  rw [massLumpedScalarNormalPairing2D_apply, Fin.sum_univ_four]
  simp only [edgeLen2D_unitSquare2D, one_mul, unitNormal2D_unitSquare2D, PiLp.inner_apply,
    Fin.sum_univ_two, nextIdx_apply]
  simp
  ring

/-- Non-vacuity witness for the BGN1 predictor: on the nondegenerate unit square with constant
discrete curvature `κ ≡ 2`, `(unitSquare2D, fun _ ↦ 2)` is a stationary fixed point of
`IsBgn1Predictor2D` for every time step `τ`. -/
theorem isBgn1Predictor2D_unitSquare2D (τ : ℝ) :
    IsBgn1Predictor2D τ unitSquare2D unitSquare2D (fun _ ↦ 2) := by
  refine ⟨fun φ ↦ ?_, fun ω ↦ ?_⟩
  · have hvel : (fun j : Fin 4 ↦ τ⁻¹ • (unitSquare2D j - unitSquare2D j)) = 0 := by
      funext j
      simp
    rw [hvel, massLumpedNormalPairing2D_zero_vel, stiffnessInner2D_const_left, add_zero]
  · rw [massLumpedScalarNormalPairing2D_unitSquare2D_two, stiffnessInner2DVec_unitSquare2D_self,
      sub_self]

/-- Non-vacuity witness for the second-order BGN/AC scheme: on the nondegenerate unit square with
constant discrete curvature `κ ≡ 2`, `IsBgnAcStep2D` holds identically at the stationary state for
every `τ`. -/
theorem isBgnAcStep2D_unitSquare2D (τ : ℝ) :
    IsBgnAcStep2D τ unitSquare2D unitSquare2D unitSquare2D unitSquare2D
      (fun _ ↦ 2) (fun _ ↦ 2) (fun _ ↦ 2) := by
  refine ⟨fun φ ↦ ?_, fun ω ↦ ?_⟩
  · have hR : quadTimeDerivRight τ unitSquare2D unitSquare2D unitSquare2D = 0 := by
      funext j
      change (2 * τ)⁻¹ • ((3 : ℝ) • unitSquare2D j - (4 : ℝ) • unitSquare2D j + unitSquare2D j) = 0
      module
    have hM : quadTimeDerivMid τ unitSquare2D unitSquare2D unitSquare2D = 0 := by
      funext j
      change (2 * τ)⁻¹ • (unitSquare2D j - unitSquare2D j) = 0
      module
    have hL : quadTimeDerivLeft τ unitSquare2D unitSquare2D unitSquare2D = 0 := by
      funext j
      change (2 * τ)⁻¹ • (-unitSquare2D j + (4 : ℝ) • unitSquare2D j - (3 : ℝ) • unitSquare2D j) = 0
      module
    have hκ : (fun _ : Fin 4 ↦ (1 / 2 : ℝ) * ((2 : ℝ) + 2)) = fun _ ↦ (2 : ℝ) := by
      funext j
      norm_num
    rw [hR, hM, hL, hκ]
    simp only [massLumpedNormalPairing2D_zero_vel, stiffnessInner2D_const_left, add_zero, mul_zero]
  · rw [massLumpedScalarNormalPairing2D_unitSquare2D_two, stiffnessInner2DVec_unitSquare2D_self,
      sub_self]

/-- Non-vacuity witness for the Newton iteration: at the stationary unit-square equilibrium
`(unitSquare2D, fun _ ↦ 2)`, the zero increment `(0, 0)` solves `IsNewtonStep2D`. -/
theorem isNewtonStep2D_unitSquare2D (τ : ℝ) :
    IsNewtonStep2D τ unitSquare2D unitSquare2D unitSquare2D (fun _ ↦ 2)
      unitSquare2D 0 (fun _ ↦ 2) 0 := by
  have hstep := isBgnAcStep2D_unitSquare2D τ
  rw [isBgnAcStep2D_iff_residual2D_eq_zero] at hstep
  refine ⟨fun φ ↦ ?_, fun ω ↦ ?_⟩
  · rw [hstep.1 φ, neg_zero]
    simp only [newtonJacobian2D₁_apply, massLumpedNormalPairing2D_apply, spNormal2D_apply,
      edgeVec2D_apply, stiffnessInner2D_apply, arclengthDerivScalar2D_apply, Pi.zero_apply,
      sub_self, zero_div, zero_mul, smul_zero, perp2D_zero, neg_zero, inner_zero_left,
      inner_zero_right, mul_zero, add_zero, Finset.sum_const_zero]
  · rw [hstep.2 ω, neg_zero]
    simp only [newtonJacobian2D₂_apply, Pi.zero_apply,
      massLumpedScalarNormalPairing2D_zero_scalar, stiffnessInner2DVec_apply,
      arclengthDerivVec2D_apply, sub_self, smul_zero, inner_zero_left, mul_zero,
      Finset.sum_const_zero]

end Papers.arxiv_2606_29195
