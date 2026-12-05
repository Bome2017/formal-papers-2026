module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zhengyu Wu, Jun Liu, and Wei Wang,
"A Boundary Integral-based Neural Operator for Mesh Deformation", arXiv:2602.23703 (v2),
https://arxiv.org/abs/2602.23703. Original paper copyright (c) 2026 Zhengyu Wu, Jun Liu,
and Wei Wang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md.
-/

public import Papers.arxiv_2602_23703.ElasticBetti
public import Papers.arxiv_2602_23703.MeshQuality

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Boundary Parametrizations, Flexible Beam, and NACA 0012 Airfoil Setups

This module formalizes the boundary-condition parametrizations and benchmark geometric setups
from Sections 6.1–6.4 of Zhengyu Wu, Jun Liu, and Wei Wang, *"A Boundary Integral-based Neural
Operator for Mesh Deformation"* (`arXiv:2602.23703v2`):

* **Section 6.1.1 — Affine and translational boundary parametrization (Eqs. (14)–(15))**:
  entrywise matrix infinity norm `matrixMaxAbs` and normalized stochastic affine generator
  `normalizedRandomAffineMatrix M_rand A_target = (A_target / matrixMaxAbs M_rand) • M_rand`,
  with sharp entrywise and infinity-norm bounds `|M i j| ≤ |A_target|` and
  `matrixMaxAbs M = |A_target|` for `M_rand ≠ 0`, plus compatibility with `planeStrainElasticOp`.
* **Section 6.1.1 — Polar harmonic distortion patterns (Eq. (16))**:
  relative polar angle `polarAngleAt x_c x ∈ (-π, π]` via `Complex.arg` and harmonic boundary
  displacement `harmonicBoundaryDisplacement α A k₁ k₂ φ₁ φ₂ x_c x`, with componentwise bounds
  `≤ |α * A|`, Euclidean norm bound `≤ √2 * |α * A|`, and scaling linearity.
* **Section 6.2 & 6.4 — Flexible beam geometry and bending modes**:
  computational domain `beamOuterDomain = (0, 15) × (0, 15)`, beam domain
  `beamInnerDomain = (7/2, 23/2) × (7, 8)`, strict interior containment
  `closure beamInnerDomain ⊆ beamOuterDomain`, primary sinusoidal bending displacement
  `beamBendingDisplacement`, and Section 6.4 higher-harmonic homogeneity mode
  `beamHomogeneityBaseMode` with clamped left-end vanishing and right-end tip deflections.
* **Section 6.3 & 6.4 — NACA 0012 airfoil geometry, rigid-body motion, and mesh quality**:
  outer domain `airfoilOuterDomain = (-1/2, 3/2) × (-1, 1)`, center `airfoilCenter = (1/2, 0)`,
  standard NACA 0012 half-thickness profile `naca0012HalfThickness` on `[0, 1]` with sharp bounds
  `0 ≤ y_t(x) ≤ 1/5` and strict containment `naca0012AirfoilSet ⊆ airfoilOuterDomain`, planar
  rotation matrix `planarRotationMatrix θ ∈ SO(2)`, rigid-body displacement
  `rigidBodyDisplacement x_c θ t`, exact Euclidean isometry of `x ↦ x + rigidBodyDisplacement ...`,
  exact Knupp mesh quality invariance (`knuppQuality_rigidBodyDisplacement`), and the Section 6.4
  superposition identity for `airfoilModeA` and `airfoilModeB`.

## Main declarations

* `Papers.arxiv_2602_23703.matrixMaxAbs`,
  `Papers.arxiv_2602_23703.normalizedRandomAffineMatrix`,
  `Papers.arxiv_2602_23703.abs_normalizedRandomAffineMatrix_entry_le`,
  `Papers.arxiv_2602_23703.matrixMaxAbs_normalizedRandomAffineMatrix`.
* `Papers.arxiv_2602_23703.polarAngleAt`,
  `Papers.arxiv_2602_23703.harmonicBoundaryDisplacement`,
  `Papers.arxiv_2602_23703.norm_harmonicBoundaryDisplacement_le`.
* `Papers.arxiv_2602_23703.beamOuterDomain`, `Papers.arxiv_2602_23703.beamInnerDomain`,
  `Papers.arxiv_2602_23703.closure_beamInnerDomain_subset_beamOuterDomain`,
  `Papers.arxiv_2602_23703.beamBendingDisplacement`,
  `Papers.arxiv_2602_23703.beamHomogeneityBaseMode`.
* `Papers.arxiv_2602_23703.airfoilOuterDomain`, `Papers.arxiv_2602_23703.airfoilCenter`,
  `Papers.arxiv_2602_23703.naca0012HalfThickness`,
  `Papers.arxiv_2602_23703.naca0012AirfoilSet_subset_airfoilOuterDomain`,
  `Papers.arxiv_2602_23703.planarRotationMatrix`,
  `Papers.arxiv_2602_23703.rigidBodyDisplacement`,
  `Papers.arxiv_2602_23703.isometry_add_rigidBodyDisplacement`,
  `Papers.arxiv_2602_23703.knuppQuality_rigidBodyDisplacement`,
  `Papers.arxiv_2602_23703.airfoilModeA`, `Papers.arxiv_2602_23703.airfoilModeB`,
  `Papers.arxiv_2602_23703.airfoilMode_superposition`.

## Source correspondence

* Section 6.1.1 (Eqs. (14)–(16), lines 217–234): `matrixMaxAbs`,
  `normalizedRandomAffineMatrix`, `polarAngleAt`, `harmonicBoundaryDisplacement`.
* Section 6.2 (lines 246–249) and Section 6.4 (line 373): `beamOuterDomain`,
  `beamInnerDomain`, `beamBendingDisplacement`, `beamPaperBaseAmplitude`,
  `beamHomogeneityBaseMode`.
* Section 6.3 (lines 313–349) and Section 6.4 (lines 373–380): `airfoilOuterDomain`,
  `airfoilCenter`, `naca0012HalfThickness`, `naca0012AirfoilSet`, `planarRotationMatrix`,
  `rigidBodyDisplacement`, `airfoilExperimentDisplacement`, `airfoilModeA`, `airfoilModeB`.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_23703

open Matrix Set
open scoped RealInnerProductSpace Topology

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ### Section 1: Affine & Translational Boundary Parametrization (Section 6.1.1, Eqs. 14–15) -/

/-- At the geometric center `x_c`, `planarAffineDisplacement M x_c b` evaluates to `b`. -/
@[simp] theorem planarAffineDisplacement_self (M : Matrix (Fin 2) (Fin 2) ℝ) (x_c b : ℝ²) :
    planarAffineDisplacement M x_c b x_c = b := by
  ext i; fin_cases i <;> simp

/-- Difference of `planarAffineDisplacement M x_c b` at two points `x` and `y`. -/
theorem planarAffineDisplacement_sub (M : Matrix (Fin 2) (Fin 2) ℝ) (x_c b x y : ℝ²) :
    planarAffineDisplacement M x_c b x - planarAffineDisplacement M x_c b y =
      WithLp.toLp 2 (M.mulVec (WithLp.ofLp (x - y))) := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- Linear combination law for `planarAffineDisplacement` sharing a common center `x_c`. -/
theorem planarAffineDisplacement_add_combination (a b : ℝ)
    (M₁ M₂ : Matrix (Fin 2) (Fin 2) ℝ) (x_c b₁ b₂ x : ℝ²) :
    a • planarAffineDisplacement M₁ x_c b₁ x + b • planarAffineDisplacement M₂ x_c b₂ x =
      planarAffineDisplacement (a • M₁ + b • M₂) x_c (a • b₁ + b • b₂) x := by
  ext i; fin_cases i <;> simp <;> ring

/-- Entrywise maximum absolute value $\max_{i,j \in \{0,1\}} |M_{ij}|$ of a $2 \times 2$ real
matrix. -/
def matrixMaxAbs (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  max (max |M 0 0| |M 0 1|) (max |M 1 0| |M 1 1|)
/-- Definitional unfolding of `matrixMaxAbs`. -/
theorem matrixMaxAbs_def (M : Matrix (Fin 2) (Fin 2) ℝ) :
    matrixMaxAbs M = max (max |M 0 0| |M 0 1|) (max |M 1 0| |M 1 1|) := by rfl
@[simp] theorem matrixMaxAbs_zero : matrixMaxAbs 0 = 0 := by simp [matrixMaxAbs_def]

/-- `matrixMaxAbs M` is always nonnegative. -/
theorem matrixMaxAbs_nonneg (M : Matrix (Fin 2) (Fin 2) ℝ) : 0 ≤ matrixMaxAbs M :=
  le_trans (abs_nonneg (M 0 0)) (le_trans (le_max_left _ _) (le_max_left _ _))

/-- Every entry of `M` has absolute value at most `matrixMaxAbs M`. -/
theorem abs_entry_le_matrixMaxAbs (M : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2) :
    |M i j| ≤ matrixMaxAbs M := by
  rw [matrixMaxAbs_def]
  fin_cases i <;> fin_cases j
  · exact le_trans (le_max_left _ _) (le_max_left _ _)
  · exact le_trans (le_max_right _ _) (le_max_left _ _)
  · exact le_trans (le_max_left _ _) (le_max_right _ _)
  · exact le_trans (le_max_right _ _) (le_max_right _ _)

/-- Characterization of `matrixMaxAbs M ≤ c` in terms of entrywise bounds. -/
theorem matrixMaxAbs_le_iff (M : Matrix (Fin 2) (Fin 2) ℝ) {c : ℝ} :
    matrixMaxAbs M ≤ c ↔ ∀ i j : Fin 2, |M i j| ≤ c := by
  refine ⟨fun h i j ↦ le_trans (abs_entry_le_matrixMaxAbs M i j) h, fun h ↦ ?_⟩
  rw [matrixMaxAbs_def]; exact max_le (max_le (h 0 0) (h 0 1)) (max_le (h 1 0) (h 1 1))

/-- `matrixMaxAbs M = 0` if and only if `M = 0`. -/
@[simp] theorem matrixMaxAbs_eq_zero_iff (M : Matrix (Fin 2) (Fin 2) ℝ) :
    matrixMaxAbs M = 0 ↔ M = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hM ↦ by rw [hM, matrixMaxAbs_zero]⟩
  ext i j
  exact abs_eq_zero.mp (le_antisymm (h0 ▸ abs_entry_le_matrixMaxAbs M i j) (abs_nonneg _))

/-- `matrixMaxAbs M` is strictly positive if and only if `M ≠ 0`. -/
theorem matrixMaxAbs_pos_iff (M : Matrix (Fin 2) (Fin 2) ℝ) :
    0 < matrixMaxAbs M ↔ M ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (matrixMaxAbs_nonneg M), ne_comm, Ne,
    matrixMaxAbs_eq_zero_iff]

/-- Homogeneity of `matrixMaxAbs` under scalar multiplication. -/
theorem matrixMaxAbs_smul (c : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    matrixMaxAbs (c • M) = |c| * matrixMaxAbs M := by
  simp only [matrixMaxAbs_def, Matrix.smul_apply, smul_eq_mul, abs_mul,
    mul_max_of_nonneg _ _ (abs_nonneg c)]

/-- Any nonzero matrix `M_rand` with entries in `[-1/2, 1/2]` satisfies
`0 < matrixMaxAbs M_rand ≤ 1/2` (Section 6.1.1, line 226 of `arXiv:2602.23703v2`). -/
theorem matrixMaxAbs_mem_Ioc_half_of_entries {M_rand : Matrix (Fin 2) (Fin 2) ℝ}
    (hne : M_rand ≠ 0) (hb : ∀ i j : Fin 2, M_rand i j ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    0 < matrixMaxAbs M_rand ∧ matrixMaxAbs M_rand ≤ 1 / 2 := by
  refine ⟨(matrixMaxAbs_pos_iff M_rand).mpr hne, (matrixMaxAbs_le_iff M_rand).mpr fun i j ↦ ?_⟩
  rcases hb i j with ⟨hlo, hhi⟩; exact abs_le.mpr ⟨by linarith, hhi⟩

/-- Normalized stochastic affine matrix
$\mathbf{M} = (\mathbf{M}_{\mathrm{rand}} / \max(|\mathbf{M}_{\mathrm{rand}}|))
\cdot A_{\mathrm{target}}$ from Eq. (15) of `arXiv:2602.23703v2`. -/
def normalizedRandomAffineMatrix (M_rand : Matrix (Fin 2) (Fin 2) ℝ) (A_target : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  (A_target / matrixMaxAbs M_rand) • M_rand
/-- Definitional unfolding of `normalizedRandomAffineMatrix`. -/
theorem normalizedRandomAffineMatrix_def (M_rand : Matrix (Fin 2) (Fin 2) ℝ) (A_target : ℝ) :
    normalizedRandomAffineMatrix M_rand A_target = (A_target / matrixMaxAbs M_rand) • M_rand := by
  rfl
@[simp] theorem normalizedRandomAffineMatrix_apply (M_rand : Matrix (Fin 2) (Fin 2) ℝ)
    (A_target : ℝ) (i j : Fin 2) :
    normalizedRandomAffineMatrix M_rand A_target i j =
      (A_target / matrixMaxAbs M_rand) * M_rand i j := by rfl
@[simp] theorem normalizedRandomAffineMatrix_zero_left (A_target : ℝ) :
    normalizedRandomAffineMatrix 0 A_target = 0 := by simp [normalizedRandomAffineMatrix_def]
@[simp] theorem normalizedRandomAffineMatrix_zero_right (M_rand : Matrix (Fin 2) (Fin 2) ℝ) :
    normalizedRandomAffineMatrix M_rand 0 = 0 := by simp [normalizedRandomAffineMatrix_def]

/-- Every entry of `normalizedRandomAffineMatrix M_rand A_target` has magnitude at most
`|A_target|`. -/
theorem abs_normalizedRandomAffineMatrix_entry_le (M_rand : Matrix (Fin 2) (Fin 2) ℝ)
    (A_target : ℝ) (i j : Fin 2) :
    |normalizedRandomAffineMatrix M_rand A_target i j| ≤ |A_target| := by
  by_cases h0 : M_rand = 0
  · subst h0; simp
  · have hm : 0 < matrixMaxAbs M_rand := (matrixMaxAbs_pos_iff M_rand).mpr h0
    have he := abs_entry_le_matrixMaxAbs M_rand i j
    rw [normalizedRandomAffineMatrix_apply, abs_mul, abs_div, abs_of_pos hm]
    calc
      |A_target| / matrixMaxAbs M_rand * |M_rand i j|
        = |A_target| * (|M_rand i j| / matrixMaxAbs M_rand) := by ring
      _ ≤ |A_target| * 1 := by gcongr; exact (div_le_one hm).mpr he
      _ = |A_target| := mul_one _

/-- For any nonzero seed matrix `M_rand ≠ 0`, `normalizedRandomAffineMatrix M_rand A_target` attains
the exact infinity norm `|A_target|` (Eq. (15) of `arXiv:2602.23703v2`). -/
theorem matrixMaxAbs_normalizedRandomAffineMatrix {M_rand : Matrix (Fin 2) (Fin 2) ℝ}
    (hne : M_rand ≠ 0) (A_target : ℝ) :
    matrixMaxAbs (normalizedRandomAffineMatrix M_rand A_target) = |A_target| := by
  have hm : 0 < matrixMaxAbs M_rand := (matrixMaxAbs_pos_iff M_rand).mpr hne
  rw [normalizedRandomAffineMatrix_def, matrixMaxAbs_smul, abs_div, abs_of_pos hm,
    div_mul_cancel₀ _ hm.ne']

/-- Every Eq. (14)–(15) affine boundary displacement is an exact homogeneous solution of
`planeStrainElasticOp E ν`. -/
theorem planeStrainElasticOp_normalizedAffine (E ν : ℝ)
    (M_rand : Matrix (Fin 2) (Fin 2) ℝ) (A_target : ℝ) (x_c b x : ℝ²) :
    planeStrainElasticOp E ν
        (planarAffineDisplacement (normalizedRandomAffineMatrix M_rand A_target) x_c b) x = 0 :=
  planeStrainElasticOp_planarAffineDisplacement E ν _ x_c b x

/-! ### Section 2: Polar Harmonic Distortion Patterns (Section 6.1.1, Eq. 16) -/

/-- Polar angle $\theta = \mathrm{atan2}(x_1 - x_{c,1}, x_0 - x_{c,0}) \in (-\pi, \pi]$ of
`x : ℝ²` relative to center `x_c : ℝ²` (Eq. (16) of `arXiv:2602.23703v2`). -/
def polarAngleAt (x_c x : ℝ²) : ℝ :=
  Complex.arg ⟨x 0 - x_c 0, x 1 - x_c 1⟩
/-- Definitional unfolding of `polarAngleAt`. -/
theorem polarAngleAt_def (x_c x : ℝ²) :
    polarAngleAt x_c x = Complex.arg ⟨x 0 - x_c 0, x 1 - x_c 1⟩ := by rfl
@[simp] theorem polarAngleAt_self (x_c : ℝ²) : polarAngleAt x_c x_c = 0 := by
  rw [polarAngleAt_def, sub_self, sub_self]; exact Complex.arg_zero

/-- `polarAngleAt x_c x` always lies in the principal branch interval `(-π, π]`. -/
theorem polarAngleAt_mem_Ioc (x_c x : ℝ²) : polarAngleAt x_c x ∈ Ioc (-Real.pi) Real.pi :=
  ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩

/-- In the right half-plane `x_c 0 < x 0`, `polarAngleAt x_c x` agrees with
`Real.arctan ((x 1 - x_c 1) / (x 0 - x_c 0))`. -/
theorem polarAngleAt_eq_arctan_of_lt {x_c x : ℝ²} (hx : x_c 0 < x 0) :
    polarAngleAt x_c x = Real.arctan ((x 1 - x_c 1) / (x 0 - x_c 0)) := by
  let z : ℂ := ⟨x 0 - x_c 0, x 1 - x_c 1⟩
  have hre : 0 < z.re := sub_pos.mpr hx
  have habs : |Complex.arg z| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
  rcases abs_lt.mp habs with ⟨hlo, hhi⟩
  have htan : Real.tan (Complex.arg z) = (x 1 - x_c 1) / (x 0 - x_c 0) := Complex.tan_arg z
  rw [polarAngleAt_def, ← htan, Real.arctan_tan hlo hhi]

/-- Polar harmonic distortion boundary displacement field
$\mathbf{g}(\mathbf{x}) = [\alpha A \sin(k_1 \theta + \phi_1),\,
\alpha A \cos(k_2 \theta + \phi_2)]^T$
with $\theta = \mathrm{polarAngleAt}(x_c, x)$ from Eq. (16) of `arXiv:2602.23703v2`. -/
def harmonicBoundaryDisplacement (α A k₁ k₂ φ₁ φ₂ : ℝ) (x_c x : ℝ²) : ℝ² :=
  WithLp.toLp 2 ![α * A * Real.sin (k₁ * polarAngleAt x_c x + φ₁),
    α * A * Real.cos (k₂ * polarAngleAt x_c x + φ₂)]
/-- Definitional unfolding of `harmonicBoundaryDisplacement`. -/
theorem harmonicBoundaryDisplacement_def (α A k₁ k₂ φ₁ φ₂ : ℝ) (x_c x : ℝ²) :
    harmonicBoundaryDisplacement α A k₁ k₂ φ₁ φ₂ x_c x =
      WithLp.toLp 2 ![α * A * Real.sin (k₁ * polarAngleAt x_c x + φ₁),
        α * A * Real.cos (k₂ * polarAngleAt x_c x + φ₂)] := by rfl
@[simp] theorem harmonicBoundaryDisplacement_zero_apply (α A k₁ k₂ φ₁ φ₂ : ℝ) (x_c x : ℝ²) :
    harmonicBoundaryDisplacement α A k₁ k₂ φ₁ φ₂ x_c x 0 =
      α * A * Real.sin (k₁ * polarAngleAt x_c x + φ₁) := by rfl
@[simp] theorem harmonicBoundaryDisplacement_one_apply (α A k₁ k₂ φ₁ φ₂ : ℝ) (x_c x : ℝ²) :
    harmonicBoundaryDisplacement α A k₁ k₂ φ₁ φ₂ x_c x 1 =
      α * A * Real.cos (k₂ * polarAngleAt x_c x + φ₂) := by rfl
@[simp] theorem harmonicBoundaryDisplacement_zero_amplitude (α k₁ k₂ φ₁ φ₂ : ℝ) (x_c x : ℝ²) :
    harmonicBoundaryDisplacement α 0 k₁ k₂ φ₁ φ₂ x_c x = 0 := by ext i; fin_cases i <;> simp
@[simp] theorem harmonicBoundaryDisplacement_zero_coeff (A k₁ k₂ φ₁ φ₂ : ℝ) (x_c x : ℝ²) :
    harmonicBoundaryDisplacement 0 A k₁ k₂ φ₁ φ₂ x_c x = 0 := by ext i; fin_cases i <;> simp

/-- Homogeneity of `harmonicBoundaryDisplacement` in the amplitude `A`. -/
theorem harmonicBoundaryDisplacement_smul_amplitude (α s A k₁ k₂ φ₁ φ₂ : ℝ) (x_c : ℝ²) :
    harmonicBoundaryDisplacement α (s * A) k₁ k₂ φ₁ φ₂ x_c =
      s • harmonicBoundaryDisplacement α A k₁ k₂ φ₁ φ₂ x_c := by
  ext x i; fin_cases i <;> simp [mul_assoc, mul_left_comm]

/-- Homogeneity of `harmonicBoundaryDisplacement` in the scaling coefficient `α`. -/
theorem harmonicBoundaryDisplacement_smul_coeff (s α A k₁ k₂ φ₁ φ₂ : ℝ) (x_c : ℝ²) :
    harmonicBoundaryDisplacement (s * α) A k₁ k₂ φ₁ φ₂ x_c =
      s • harmonicBoundaryDisplacement α A k₁ k₂ φ₁ φ₂ x_c := by
  ext x i; fin_cases i <;> simp [mul_assoc]

/-- Component `0` bound `|g₀(x)| ≤ |α * A|` for `harmonicBoundaryDisplacement`. -/
theorem abs_harmonicBoundaryDisplacement_zero_le (α A k₁ k₂ φ₁ φ₂ : ℝ) (x_c x : ℝ²) :
    |harmonicBoundaryDisplacement α A k₁ k₂ φ₁ φ₂ x_c x 0| ≤ |α * A| := by
  rw [harmonicBoundaryDisplacement_zero_apply, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)

/-- Component `1` bound `|g₁(x)| ≤ |α * A|` for `harmonicBoundaryDisplacement`. -/
theorem abs_harmonicBoundaryDisplacement_one_le (α A k₁ k₂ φ₁ φ₂ : ℝ) (x_c x : ℝ²) :
    |harmonicBoundaryDisplacement α A k₁ k₂ φ₁ φ₂ x_c x 1| ≤ |α * A| := by
  rw [harmonicBoundaryDisplacement_one_apply, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

/-- Euclidean norm bound `‖g(x)‖ ≤ √2 * |α * A|` for `harmonicBoundaryDisplacement`
(Section 6.1.1, Eq. (16) of `arXiv:2602.23703v2`). -/
theorem norm_harmonicBoundaryDisplacement_le (α A k₁ k₂ φ₁ φ₂ : ℝ) (x_c x : ℝ²) :
    ‖harmonicBoundaryDisplacement α A k₁ k₂ φ₁ φ₂ x_c x‖ ≤ Real.sqrt 2 * |α * A| := by
  set v := harmonicBoundaryDisplacement α A k₁ k₂ φ₁ φ₂ x_c x
  have h0 : (v 0) ^ 2 ≤ |α * A| ^ 2 := by
    rw [← sq_abs (v 0)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_harmonicBoundaryDisplacement_zero_le ..) 2
  have h1 : (v 1) ^ 2 ≤ |α * A| ^ 2 := by
    rw [← sq_abs (v 1)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_harmonicBoundaryDisplacement_one_le ..) 2
  have hsq : ‖v‖ ^ 2 ≤ (Real.sqrt 2 * |α * A|) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs, mul_pow, Real.sq_sqrt (by positivity)]
    linarith
  have hrhs : 0 ≤ Real.sqrt 2 * |α * A| := by positivity
  nlinarith [norm_nonneg v]

/-! ### Section 3: Flexible Beam Geometry and Bending Modes (Sections 6.2 & 6.4) -/

/-- Outer square computational domain `(0, 15) × (0, 15)` for the flexible beam case study
(Section 6.2, line 247 of `arXiv:2602.23703v2`). -/
def beamOuterDomain : Set ℝ² :=
  {x | x 0 ∈ Ioo 0 15 ∧ x 1 ∈ Ioo 0 15}
/-- Definitional unfolding of `beamOuterDomain`. -/
theorem beamOuterDomain_def :
    beamOuterDomain = {x : ℝ² | x 0 ∈ Ioo 0 15 ∧ x 1 ∈ Ioo 0 15} := by rfl
@[simp] theorem mem_beamOuterDomain_iff (x : ℝ²) :
    x ∈ beamOuterDomain ↔ x 0 ∈ Ioo 0 15 ∧ x 1 ∈ Ioo 0 15 := by rfl

/-- `beamOuterDomain` is open in `ℝ²`. -/
theorem isOpen_beamOuterDomain : IsOpen beamOuterDomain :=
  (isOpen_Ioo.preimage (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
    (isOpen_Ioo.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous)

/-- Rectangular flexible beam region `(3.5, 11.5) × (7, 8) = (7/2, 23/2) × (7, 8)` inside
`beamOuterDomain` (Section 6.2, line 247 of `arXiv:2602.23703v2`). -/
def beamInnerDomain : Set ℝ² :=
  {x | x 0 ∈ Ioo (7 / 2) (23 / 2) ∧ x 1 ∈ Ioo 7 8}
/-- Definitional unfolding of `beamInnerDomain`. -/
theorem beamInnerDomain_def :
    beamInnerDomain = {x : ℝ² | x 0 ∈ Ioo (7 / 2) (23 / 2) ∧ x 1 ∈ Ioo 7 8} := by rfl
@[simp] theorem mem_beamInnerDomain_iff (x : ℝ²) :
    x ∈ beamInnerDomain ↔ x 0 ∈ Ioo (7 / 2) (23 / 2) ∧ x 1 ∈ Ioo 7 8 := by rfl

/-- `beamInnerDomain` is open in `ℝ²`. -/
theorem isOpen_beamInnerDomain : IsOpen beamInnerDomain :=
  (isOpen_Ioo.preimage (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
    (isOpen_Ioo.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous)

/-- Strict interior containment of the closed beam `[7/2, 23/2] × [7, 8]` inside the open outer
domain `(0, 15) × (0, 15)` (Section 6.2, line 247 of `arXiv:2602.23703v2`). -/
theorem closure_beamInnerDomain_subset_beamOuterDomain :
    closure beamInnerDomain ⊆ beamOuterDomain := by
  let B : Set ℝ² := {x | x 0 ∈ Icc (7 / 2) (23 / 2) ∧ x 1 ∈ Icc 7 8}
  have hB_closed : IsClosed B :=
    (isClosed_Icc.preimage (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
      (isClosed_Icc.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous)
  have hsubB : beamInnerDomain ⊆ B := fun x ⟨hx0, hx1⟩ ↦
    ⟨Ioo_subset_Icc_self hx0, Ioo_subset_Icc_self hx1⟩
  have hB_sub : B ⊆ beamOuterDomain := fun x ⟨⟨hx0l, hx0r⟩, ⟨hx1l, hx1r⟩⟩ ↦
    ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  exact (hB_closed.closure_subset_iff.mpr hsubB).trans hB_sub

/-- Sinusoidal transverse bending displacement $[0,\, A \sin(\pi(x_0 - 7/2)/16)]^T$ for the
flexible beam (Section 6.2, line 248 of `arXiv:2602.23703v2`). -/
def beamBendingDisplacement (A : ℝ) (x : ℝ²) : ℝ² :=
  WithLp.toLp 2 ![0, A * Real.sin (Real.pi * (x 0 - 7 / 2) / 16)]
/-- Definitional unfolding of `beamBendingDisplacement`. -/
theorem beamBendingDisplacement_def (A : ℝ) (x : ℝ²) :
    beamBendingDisplacement A x =
      WithLp.toLp 2 ![0, A * Real.sin (Real.pi * (x 0 - 7 / 2) / 16)] := by rfl
@[simp] theorem beamBendingDisplacement_zero_apply (A : ℝ) (x : ℝ²) :
    beamBendingDisplacement A x 0 = 0 := by rfl
@[simp] theorem beamBendingDisplacement_one_apply (A : ℝ) (x : ℝ²) :
    beamBendingDisplacement A x 1 = A * Real.sin (Real.pi * (x 0 - 7 / 2) / 16) := by rfl
@[simp] theorem beamBendingDisplacement_zero_amplitude (x : ℝ²) :
    beamBendingDisplacement 0 x = 0 := by ext i; fin_cases i <;> simp

/-- Scaling linearity of `beamBendingDisplacement` in the amplitude `A`. -/
theorem beamBendingDisplacement_smul (s A : ℝ) :
    beamBendingDisplacement (s * A) = s • beamBendingDisplacement A := by
  ext x i; fin_cases i <;> simp [mul_assoc]

/-- Clamped left-end condition: `beamBendingDisplacement A x = 0` along `x 0 = 7 / 2`. -/
theorem beamBendingDisplacement_leftEnd {x : ℝ²} (hx : x 0 = 7 / 2) (A : ℝ) :
    beamBendingDisplacement A x = 0 := by
  ext i; fin_cases i <;> simp [hx]

/-- Right-end tip deflection: `beamBendingDisplacement A x 1 = A` along `x 0 = 23 / 2`. -/
theorem beamBendingDisplacement_rightEnd_one {x : ℝ²} (hx : x 0 = 23 / 2) (A : ℝ) :
    beamBendingDisplacement A x 1 = A := by
  have harg : Real.pi * (x 0 - 7 / 2) / 16 = Real.pi / 2 := by rw [hx]; ring
  rw [beamBendingDisplacement_one_apply, harg, Real.sin_pi_div_two, mul_one]

/-- Default base bending amplitude $\epsilon_y = 2.2 = 11 / 5$ for the flexible beam homogeneity
test (Section 6.4, line 373 of `arXiv:2602.23703v2`). -/
def beamPaperBaseAmplitude : ℝ := 11 / 5
/-- Definitional unfolding of `beamPaperBaseAmplitude`. -/
theorem beamPaperBaseAmplitude_def : beamPaperBaseAmplitude = 11 / 5 := by rfl

/-- Higher-harmonic transverse bending base mode
$\mathbf{d}_{\mathrm{base}}(\mathbf{x}) = [0,\, \epsilon_y \sin(3\pi(x_0 - 7/2)/16)]^T$
used in the flexible beam scale-invariance test (Section 6.4, line 373 of `arXiv:2602.23703v2`). -/
def beamHomogeneityBaseMode (ε_y : ℝ) (x : ℝ²) : ℝ² :=
  WithLp.toLp 2 ![0, ε_y * Real.sin (3 * Real.pi * (x 0 - 7 / 2) / 16)]
/-- Definitional unfolding of `beamHomogeneityBaseMode`. -/
theorem beamHomogeneityBaseMode_def (ε_y : ℝ) (x : ℝ²) :
    beamHomogeneityBaseMode ε_y x =
      WithLp.toLp 2 ![0, ε_y * Real.sin (3 * Real.pi * (x 0 - 7 / 2) / 16)] := by rfl
@[simp] theorem beamHomogeneityBaseMode_zero_apply (ε_y : ℝ) (x : ℝ²) :
    beamHomogeneityBaseMode ε_y x 0 = 0 := by rfl
@[simp] theorem beamHomogeneityBaseMode_one_apply (ε_y : ℝ) (x : ℝ²) :
    beamHomogeneityBaseMode ε_y x 1 = ε_y * Real.sin (3 * Real.pi * (x 0 - 7 / 2) / 16) := by rfl
@[simp] theorem beamHomogeneityBaseMode_zero_amplitude (x : ℝ²) :
    beamHomogeneityBaseMode 0 x = 0 := by ext i; fin_cases i <;> simp

/-- Scaling linearity of `beamHomogeneityBaseMode` in `ε_y` (Section 6.4, line 373). -/
theorem beamHomogeneityBaseMode_smul (k ε_y : ℝ) :
    beamHomogeneityBaseMode (k * ε_y) = k • beamHomogeneityBaseMode ε_y := by
  ext x i; fin_cases i <;> simp [mul_assoc]

/-- Clamped left-end condition for `beamHomogeneityBaseMode` along `x 0 = 7 / 2`. -/
theorem beamHomogeneityBaseMode_leftEnd {x : ℝ²} (hx : x 0 = 7 / 2) (ε_y : ℝ) :
    beamHomogeneityBaseMode ε_y x = 0 := by
  ext i; fin_cases i <;> simp [hx]

/-- Right-end tip deflection `beamHomogeneityBaseMode ε_y x 1 = -ε_y` along `x 0 = 23 / 2`. -/
theorem beamHomogeneityBaseMode_rightEnd_one {x : ℝ²} (hx : x 0 = 23 / 2) (ε_y : ℝ) :
    beamHomogeneityBaseMode ε_y x 1 = -ε_y := by
  have harg : 3 * Real.pi * (x 0 - 7 / 2) / 16 = Real.pi / 2 + Real.pi := by rw [hx]; ring
  rw [beamHomogeneityBaseMode_one_apply, harg, Real.sin_add_pi, Real.sin_pi_div_two]; ring

/-! ### Section 4: NACA 0012 Airfoil, Rigid-Body Motion, and Mesh Quality (Sections 6.3–6.4) -/

/-- Outer rectangular computational domain `(-1/2, 3/2) × (-1, 1)` for the NACA 0012 airfoil
case study (Section 6.3, line 314 of `arXiv:2602.23703v2`). -/
def airfoilOuterDomain : Set ℝ² :=
  {x | x 0 ∈ Ioo (-1 / 2) (3 / 2) ∧ x 1 ∈ Ioo (-1) 1}
/-- Definitional unfolding of `airfoilOuterDomain`. -/
theorem airfoilOuterDomain_def :
    airfoilOuterDomain = {x : ℝ² | x 0 ∈ Ioo (-1 / 2) (3 / 2) ∧ x 1 ∈ Ioo (-1) 1} := by rfl
@[simp] theorem mem_airfoilOuterDomain_iff (x : ℝ²) :
    x ∈ airfoilOuterDomain ↔ x 0 ∈ Ioo (-1 / 2) (3 / 2) ∧ x 1 ∈ Ioo (-1) 1 := by rfl

/-- `airfoilOuterDomain` is open in `ℝ²`. -/
theorem isOpen_airfoilOuterDomain : IsOpen airfoilOuterDomain :=
  (isOpen_Ioo.preimage (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
    (isOpen_Ioo.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous)

/-- Geometric center `(1/2, 0)` of the unit-chord NACA 0012 airfoil
(Section 6.4, line 373 of `arXiv:2602.23703v2`). -/
def airfoilCenter : ℝ² := WithLp.toLp 2 ![1 / 2, 0]
/-- Definitional unfolding of `airfoilCenter`. -/
theorem airfoilCenter_def : airfoilCenter = WithLp.toLp 2 ![1 / 2, 0] := by rfl
@[simp] theorem airfoilCenter_zero : airfoilCenter 0 = 1 / 2 := by rfl
@[simp] theorem airfoilCenter_one : airfoilCenter 1 = 0 := by rfl

/-- `airfoilCenter` lies inside `airfoilOuterDomain`. -/
theorem airfoilCenter_mem_airfoilOuterDomain : airfoilCenter ∈ airfoilOuterDomain := by
  simp only [mem_airfoilOuterDomain_iff, airfoilCenter_zero, airfoilCenter_one, mem_Ioo]
  norm_num

/-- Standard NACA 0012 half-thickness profile
$y_t(x) = \frac{3}{5}(0.2969\sqrt{x} - 0.1260 x - 0.3516 x^2 + 0.2843 x^3 - 0.1015 x^4)$
for normalized chordwise coordinate $x \in [0, 1]$ (Section 6.3, line 314 of
`arXiv:2602.23703v2`). -/
def naca0012HalfThickness (x : ℝ) : ℝ :=
  (3 / 5 : ℝ) * ((2969 / 10000) * Real.sqrt x - (1260 / 10000) * x -
    (3516 / 10000) * x ^ 2 + (2843 / 10000) * x ^ 3 - (1015 / 10000) * x ^ 4)
/-- Definitional unfolding of `naca0012HalfThickness`. -/
theorem naca0012HalfThickness_def (x : ℝ) :
    naca0012HalfThickness x =
      (3 / 5 : ℝ) * ((2969 / 10000) * Real.sqrt x - (1260 / 10000) * x -
        (3516 / 10000) * x ^ 2 + (2843 / 10000) * x ^ 3 - (1015 / 10000) * x ^ 4) := by rfl
@[simp] theorem naca0012HalfThickness_zero : naca0012HalfThickness 0 = 0 := by
  simp [naca0012HalfThickness_def]
@[simp] theorem naca0012HalfThickness_one : naca0012HalfThickness 1 = 63 / 50000 := by
  rw [naca0012HalfThickness_def, Real.sqrt_one]; norm_num

private lemma naca0012_poly_nonneg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ (2969 / 10000 : ℝ) * t - (1260 / 10000) * t ^ 2 -
      (3516 / 10000) * t ^ 4 + (2843 / 10000) * t ^ 6 - (1015 / 10000) * t ^ 8 := by
  rcases le_total t (3 / 4) with hmid | hmid
  · have ht2 : t ^ 2 ≤ (3 / 4) * t := by nlinarith
    have ht4 : t ^ 4 ≤ (27 / 64) * t := by nlinarith [sq_nonneg t]
    have ht6 : 0 ≤ t ^ 6 := by positivity
    have ht8 : t ^ 8 ≤ t ^ 6 := by
      have : t ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg (t ^ 3)]
    linarith
  · set s := 1 - t
    have hs0 : 0 ≤ s := by linarith
    have hs1 : s ≤ 1 / 4 := by linarith
    have hpoly : (2969 / 10000 : ℝ) * t - (1260 / 10000) * t ^ 2 -
        (3516 / 10000) * t ^ 4 + (2843 / 10000) * t ^ 6 - (1015 / 10000) * t ^ 8 =
        (21 + 4677 * s - 8131 * s ^ 2 + 14044 * s ^ 3 - 31921 * s ^ 4 +
          39782 * s ^ 5 - 25577 * s ^ 6 + 8120 * s ^ 7 - 1015 * s ^ 8) / 10000 := by
      simp only [s]; ring
    rw [hpoly]
    have hs2 : s ^ 2 ≤ (1 / 4) * s := by nlinarith
    have hs4 : s ^ 4 ≤ (1 / 4) * s ^ 3 := by nlinarith [sq_nonneg s]
    have hs6 : s ^ 6 ≤ (1 / 4) * s ^ 5 := by nlinarith [sq_nonneg (s ^ 2)]
    have hs8 : s ^ 8 ≤ (1 / 4) * s ^ 7 := by nlinarith [sq_nonneg (s ^ 3)]
    have hs3 : 0 ≤ s ^ 3 := by positivity
    have hs5 : 0 ≤ s ^ 5 := by positivity
    have hs7 : 0 ≤ s ^ 7 := by positivity
    linarith

/-- Sharp envelope bounds `0 ≤ naca0012HalfThickness x ≤ 1 / 5` on `[0, 1]`. -/
theorem naca0012HalfThickness_bounds {x : ℝ} (hx : x ∈ Icc 0 1) :
    0 ≤ naca0012HalfThickness x ∧ naca0012HalfThickness x ≤ 1 / 5 := by
  rcases hx with ⟨hx0, hx1⟩
  set t := Real.sqrt x
  have ht0 : 0 ≤ t := Real.sqrt_nonneg x
  have ht_sq : t ^ 2 = x := Real.sq_sqrt hx0
  have ht1 : t ≤ 1 := by nlinarith
  have hrewrite : naca0012HalfThickness x =
      (3 / 5 : ℝ) * ((2969 / 10000) * t - (1260 / 10000) * t ^ 2 -
        (3516 / 10000) * t ^ 4 + (2843 / 10000) * t ^ 6 - (1015 / 10000) * t ^ 8) := by
    rw [naca0012HalfThickness_def, show Real.sqrt x = t from rfl, ← ht_sq]; ring
  rw [hrewrite]
  refine ⟨mul_nonneg (by positivity) (naca0012_poly_nonneg ht0 ht1), ?_⟩
  have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
  have ht4 : 0 ≤ t ^ 4 := by positivity
  have ht6 : t ^ 6 ≤ t ^ 4 := by
    have : t ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg (t ^ 2)]
  have ht8 : 0 ≤ t ^ 8 := by positivity
  have ht_lin : (2969 / 10000 : ℝ) * t ≤ 2969 / 10000 := by nlinarith
  linarith

/-- Closed NACA 0012 airfoil domain
$\{(x_0, x_1) \in [0, 1] \times \mathbb{R} : |x_1| \le y_t(x_0)\}$
(Section 6.3, line 314 of `arXiv:2602.23703v2`). -/
def naca0012AirfoilSet : Set ℝ² :=
  {x | x 0 ∈ Icc 0 1 ∧ |x 1| ≤ naca0012HalfThickness (x 0)}
/-- Definitional unfolding of `naca0012AirfoilSet`. -/
theorem naca0012AirfoilSet_def :
    naca0012AirfoilSet = {x : ℝ² | x 0 ∈ Icc 0 1 ∧ |x 1| ≤ naca0012HalfThickness (x 0)} := by rfl
@[simp] theorem mem_naca0012AirfoilSet_iff (x : ℝ²) :
    x ∈ naca0012AirfoilSet ↔ x 0 ∈ Icc 0 1 ∧ |x 1| ≤ naca0012HalfThickness (x 0) := by rfl

/-- Strict containment of the NACA 0012 airfoil profile `naca0012AirfoilSet` inside the open
computational domain `airfoilOuterDomain` (Section 6.3, line 314 of `arXiv:2602.23703v2`). -/
theorem naca0012AirfoilSet_subset_airfoilOuterDomain :
    naca0012AirfoilSet ⊆ airfoilOuterDomain := by
  intro x ⟨hx0, hx1⟩
  have habs : |x 1| < 1 :=
    lt_of_le_of_lt (le_trans hx1 (naca0012HalfThickness_bounds hx0).2) (by norm_num)
  rcases hx0 with ⟨hx0l, hx0r⟩
  rcases abs_lt.mp habs with ⟨hx1l, hx1r⟩
  exact ⟨⟨by linarith, by linarith⟩, ⟨hx1l, hx1r⟩⟩

/-- Planar counterclockwise rotation matrix
$R(\theta) = \begin{pmatrix} \cos\theta & -\sin\theta \\ \sin\theta & \cos\theta \end{pmatrix}$
in $\mathrm{SO}(2)$ (Section 6.3, line 314 of `arXiv:2602.23703v2`). -/
def planarRotationMatrix (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![Real.cos θ, -Real.sin θ], ![Real.sin θ, Real.cos θ]]
/-- Definitional unfolding of `planarRotationMatrix`. -/
theorem planarRotationMatrix_def (θ : ℝ) :
    planarRotationMatrix θ =
      Matrix.of ![![Real.cos θ, -Real.sin θ], ![Real.sin θ, Real.cos θ]] := by rfl
@[simp] theorem planarRotationMatrix_zero_zero (θ : ℝ) :
    planarRotationMatrix θ 0 0 = Real.cos θ := by rfl
@[simp] theorem planarRotationMatrix_zero_one (θ : ℝ) :
    planarRotationMatrix θ 0 1 = -Real.sin θ := by rfl
@[simp] theorem planarRotationMatrix_one_zero (θ : ℝ) :
    planarRotationMatrix θ 1 0 = Real.sin θ := by rfl
@[simp] theorem planarRotationMatrix_one_one (θ : ℝ) :
    planarRotationMatrix θ 1 1 = Real.cos θ := by rfl
@[simp] theorem planarRotationMatrix_zero : planarRotationMatrix 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- `planarRotationMatrix θ` has unit determinant `1`. -/
@[simp] theorem det_planarRotationMatrix (θ : ℝ) : (planarRotationMatrix θ).det = 1 := by
  rw [Matrix.det_fin_two]
  simp only [planarRotationMatrix_zero_zero, planarRotationMatrix_zero_one,
    planarRotationMatrix_one_zero, planarRotationMatrix_one_one]
  nlinarith [Real.cos_sq_add_sin_sq θ]

/-- `planarRotationMatrix θ` preserves the Euclidean norm on `ℝ²`. -/
theorem norm_toLp_mulVec_planarRotationMatrix (θ : ℝ) (v : ℝ²) :
    ‖WithLp.toLp 2 ((planarRotationMatrix θ).mulVec (WithLp.ofLp v))‖ = ‖v‖ := by
  set w : ℝ² := WithLp.toLp 2 ((planarRotationMatrix θ).mulVec (WithLp.ofLp v))
  have hsq : ‖w‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [w, Real.norm_eq_abs, sq_abs, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      planarRotationMatrix_zero_zero, planarRotationMatrix_zero_one,
      planarRotationMatrix_one_zero, planarRotationMatrix_one_one]
    have htrig := Real.cos_sq_add_sin_sq θ
    calc
      (Real.cos θ * v 0 + -Real.sin θ * v 1) ^ 2 + (Real.sin θ * v 0 + Real.cos θ * v 1) ^ 2
        = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * (v 0 ^ 2 + v 1 ^ 2) := by ring
      _ = 1 * (v 0 ^ 2 + v 1 ^ 2) := by rw [htrig]
      _ = v 0 ^ 2 + v 1 ^ 2 := one_mul _
  nlinarith [norm_nonneg w, norm_nonneg v]

/-- Planar rigid-body displacement field
$\mathbf{g}_{\mathrm{rigid}}(\mathbf{x}) = (R(\theta) - I)(\mathbf{x} - \mathbf{x}_c) + \mathbf{t}$
(Section 6.3, line 314 of `arXiv:2602.23703v2`). -/
def rigidBodyDisplacement (x_c : ℝ²) (θ : ℝ) (t x : ℝ²) : ℝ² :=
  planarAffineDisplacement (planarRotationMatrix θ - 1) x_c t x
/-- Definitional unfolding of `rigidBodyDisplacement`. -/
theorem rigidBodyDisplacement_def (x_c : ℝ²) (θ : ℝ) (t x : ℝ²) :
    rigidBodyDisplacement x_c θ t x =
      planarAffineDisplacement (planarRotationMatrix θ - 1) x_c t x := by rfl
@[simp] theorem rigidBodyDisplacement_zero_angle (x_c t x : ℝ²) :
    rigidBodyDisplacement x_c 0 t x = t := by
  ext i; fin_cases i <;> simp [rigidBodyDisplacement_def]
@[simp] theorem rigidBodyDisplacement_self (x_c : ℝ²) (θ : ℝ) (t : ℝ²) :
    rigidBodyDisplacement x_c θ t x_c = t := by simp [rigidBodyDisplacement_def]

/-- Deformed coordinate formula
`x + rigidBodyDisplacement x_c θ t x = R(θ)(x - x_c) + (x_c + t)`. -/
theorem add_rigidBodyDisplacement_eq (x_c : ℝ²) (θ : ℝ) (t x : ℝ²) :
    x + rigidBodyDisplacement x_c θ t x =
      WithLp.toLp 2 ((planarRotationMatrix θ).mulVec (WithLp.ofLp (x - x_c))) + (x_c + t) := by
  ext i; fin_cases i <;>
    simp [rigidBodyDisplacement_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- The deformed mesh map `x ↦ x + rigidBodyDisplacement x_c θ t x` is an exact Euclidean
isometry (Section 6.3, line 314 of `arXiv:2602.23703v2`). -/
theorem isometry_add_rigidBodyDisplacement (x_c : ℝ²) (θ : ℝ) (t : ℝ²) :
    Isometry (fun x ↦ x + rigidBodyDisplacement x_c θ t x) := by
  refine Isometry.of_dist_eq fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  have hdiff : (x + rigidBodyDisplacement x_c θ t x) - (y + rigidBodyDisplacement x_c θ t y) =
      WithLp.toLp 2 ((planarRotationMatrix θ).mulVec (WithLp.ofLp (x - y))) := by
    ext i; fin_cases i <;>
      simp [rigidBodyDisplacement_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  rw [hdiff, norm_toLp_mulVec_planarRotationMatrix]

/-- Exact Euclidean distance preservation under rigid-body displacement. -/
theorem norm_deformed_sub_eq_of_rigidBodyDisplacement (x_c : ℝ²) (θ : ℝ) (t x y : ℝ²) :
    ‖(x + rigidBodyDisplacement x_c θ t x) - (y + rigidBodyDisplacement x_c θ t y)‖ = ‖x - y‖ := by
  simpa only [dist_eq_norm] using (isometry_add_rigidBodyDisplacement x_c θ t).dist_eq x y

/-- **Exact Knupp mesh quality invariance under rigid-body motion**: for every triangle
`p : Fin 3 → ℝ²`, rigid-body deformation preserves `knuppQuality p` identically
(Section 6.3, lines 332–349 of `arXiv:2602.23703v2`). -/
theorem knuppQuality_rigidBodyDisplacement (x_c : ℝ²) (θ : ℝ) (t : ℝ²) (p : Fin 3 → ℝ²) :
    knuppQuality (fun i ↦ p i + rigidBodyDisplacement x_c θ t (p i)) = knuppQuality p :=
  knuppQuality_comp_isometry (isometry_add_rigidBodyDisplacement x_c θ t) p

/-- Prescribed NACA 0012 airfoil rigid-body displacement with translation `(-1/10, 1/100)` and
counterclockwise rotation `13° = 13π/180` about `airfoilCenter` (Section 6.3, line 314 of
`arXiv:2602.23703v2`). -/
def airfoilExperimentDisplacement (x : ℝ²) : ℝ² :=
  rigidBodyDisplacement airfoilCenter (13 * Real.pi / 180)
    (WithLp.toLp 2 ![-1 / 10, 1 / 100]) x
/-- Definitional unfolding of `airfoilExperimentDisplacement`. -/
theorem airfoilExperimentDisplacement_def (x : ℝ²) :
    airfoilExperimentDisplacement x =
      rigidBodyDisplacement airfoilCenter (13 * Real.pi / 180)
        (WithLp.toLp 2 ![-1 / 10, 1 / 100]) x := by rfl

/-- Exact preservation of `knuppQuality` under `airfoilExperimentDisplacement`. -/
theorem knuppQuality_airfoilExperimentDisplacement (p : Fin 3 → ℝ²) :
    knuppQuality (fun i ↦ p i + airfoilExperimentDisplacement (p i)) = knuppQuality p :=
  knuppQuality_rigidBodyDisplacement _ _ _ p

/-- Airfoil Mode A: pure rotation of `-20° = -20π/180` around `airfoilCenter`
(Section 6.4, line 373 of `arXiv:2602.23703v2`). -/
def airfoilModeA (x : ℝ²) : ℝ² :=
  rigidBodyDisplacement airfoilCenter (-20 * Real.pi / 180) 0 x
/-- Definitional unfolding of `airfoilModeA`. -/
theorem airfoilModeA_def (x : ℝ²) :
    airfoilModeA x = rigidBodyDisplacement airfoilCenter (-20 * Real.pi / 180) 0 x := by rfl
@[simp] theorem airfoilModeA_airfoilCenter : airfoilModeA airfoilCenter = 0 := by
  simp [airfoilModeA_def]

/-- Airfoil Mode B: pure translation by `(1/10, 1/10)` around `airfoilCenter`
(Section 6.4, line 373 of `arXiv:2602.23703v2`). -/
def airfoilModeB (x : ℝ²) : ℝ² :=
  rigidBodyDisplacement airfoilCenter 0 (WithLp.toLp 2 ![1 / 10, 1 / 10]) x
/-- Definitional unfolding of `airfoilModeB`. -/
theorem airfoilModeB_def (x : ℝ²) :
    airfoilModeB x =
      rigidBodyDisplacement airfoilCenter 0 (WithLp.toLp 2 ![1 / 10, 1 / 10]) x := by rfl
@[simp] theorem airfoilModeB_eq (x : ℝ²) :
    airfoilModeB x = WithLp.toLp 2 ![1 / 10, 1 / 10] := by simp [airfoilModeB_def]

/-- **Section 6.4 Superposition Identity for Airfoil Modes A & B** (lines 373–380 of
`arXiv:2602.23703v2`): any linear combination `a • airfoilModeA + b • airfoilModeB` is an exact
affine boundary displacement centered at `airfoilCenter`. -/
theorem airfoilMode_superposition (a b : ℝ) (x : ℝ²) :
    a • airfoilModeA x + b • airfoilModeB x =
      planarAffineDisplacement (a • (planarRotationMatrix (-20 * Real.pi / 180) - 1))
        airfoilCenter (b • WithLp.toLp 2 ![1 / 10, 1 / 10]) x := by
  rw [airfoilModeA_def, rigidBodyDisplacement_def, airfoilModeB_def, rigidBodyDisplacement_def,
    planarRotationMatrix_zero, sub_self, planarAffineDisplacement_add_combination]
  simp

/-- Every linear combination `a • airfoilModeA + b • airfoilModeB` solves `planeStrainElasticOp`
identically. -/
theorem planeStrainElasticOp_airfoilMode_superposition (E ν a b : ℝ) (x : ℝ²) :
    planeStrainElasticOp E ν (fun y ↦ a • airfoilModeA y + b • airfoilModeB y) x = 0 := by
  have hfun : (fun y ↦ a • airfoilModeA y + b • airfoilModeB y) =
      planarAffineDisplacement (a • (planarRotationMatrix (-20 * Real.pi / 180) - 1))
        airfoilCenter (b • WithLp.toLp 2 ![1 / 10, 1 / 10]) :=
    funext (airfoilMode_superposition a b)
  rw [hfun, planeStrainElasticOp_planarAffineDisplacement]

end Papers.arxiv_2602_23703
