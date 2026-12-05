module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shintaro Akamine, Wonjoo Lee, Seong-Deog Yang,
"Bernstein-type Theorems for constant mean curvature surfaces in the three-dimensional light cone",
arXiv:2603.17727 (v1), https://arxiv.org/abs/2603.17727. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See Papers/arxiv-2603.17727/README.md.
-/

public import PaperLib.Geometry.PseudoRiemannian.MinkowskiSpace

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Lorentzian, Hermitian, Punctured-Ball, and Half-Space Models of the 3D Light Cone

Formalization of the ambient geometric models of the three-dimensional positive and negative light
cones $\mathbb{Q}^3_\pm \subset \mathbb{L}^4$, their isometry group $\mathrm{Isom}(\mathbb{Q}^3_+)$,
ideal boundary $\partial^\infty \mathbb{Q}^3_+$, punctured-ball stereographic model, upper
half-space model $\mathring{\mathbb{Q}}^3_+ \cong \mathbb{R}^2 \times \mathbb{R}^+$, horosphere
graphs, and hyperplane sections (spheres, horospheres, and hyperspheres).

## Main declarations

- **Hermitian model**: `hermMatrix`, `hermCoords`, `lorentzHermLinearEquiv`, `hermInnerC`,
  `hermInner`, `lightConePos`, `lightConeNeg`, `mem_lightConeNeg_of_hermInner_pos`.
- **Isometries and congruence**: `sl2Action`, `hermReflect`, `lightConePosEquivSL2`,
  `lightConePosReflect`, `lightConeIsomGroup`, `mem_lightConeIsomGroup_iff`,
  `AreCongruentInLightCone`, `areCongruentInLightCone_iff`.
- **Ideal boundary and punctured-ball model**: `lightlikeRay`, `IdealBoundary`, `idealProj`,
  `stereoProj`, `puncturedBall`, `unitSphereR3`, `stereoProjEquiv`, `idealBoundarySphereEquiv`.
- **Half-space model and horosphere graphs**: `northRayMatrix`, `puncturedLightConePos`,
  `halfSpaceBase`, `halfSpaceMapC`, `halfSpaceMap`, `halfSpaceEquiv`, `halfSpaceMetric_pullback`,
  `stereoProj_image_puncturedLightConePos`, `horosphereGraph`, `IsHorosphereGraphOn`,
  `IsEntireHorosphereGraph`.
- **Hyperplane sections**: `lorentzHyperplane`, `IsLightConeSphere`, `IsLightConeHorosphere`,
  `IsLightConeHypersphere`, `standardHorosphere`, `parallelHorosphere`,
  `isLightConeHorosphere_parallelHorosphere`, `isLightConeHorosphere_standardHorosphere`,
  `range_horosphereGraph_const`.

## Source correspondence

- `BernsteinTypeTheoremsInLightCone.tex` (`arXiv:2603.17727v1`):
  - Section 1 (`\label{Sec.1}`): ideal boundary $\partial^\infty \mathbb{Q}^3_+$ and ray projection
    $\pi$.
  - Section 2.1: Hermitian model $\mathrm{Herm}(2, \mathbb{C})$ of $\mathbb{L}^4$, determinant
    inner product, $\mathbb{Q}^3_\pm$, $\mathrm{SL}(2, \mathbb{C})$ action $\varphi_A$, reflection
    $\varphi_-$, $\mathrm{Isom}(\mathbb{Q}^3_+)$, and congruence.
  - Section 2.2: stereographic projection $\Pi$, punctured ball $B$, and unit sphere $S$.
  - Section 2.3: punctured light cone $\mathring{\mathbb{Q}}^3_+$, half-space parametrization
    $\Phi$ (`\label{Eq:202601170935PM}`), degenerate metric pullback (`\label{202602210753AM}`),
    and graphs over the standard horosphere (`\label{Eq:202505110555AM}`).
  - Section 3.1: Definition 3.1 (`\label{Def:202601140823PM}`) of spheres, horospheres,
    hyperspheres, and parallel horospheres $\Pi_t$ (`\label{Eq:202601260727PM}`).

-/

public section

open scoped Matrix

namespace Papers.arxiv_2603_17727

/-! ### 1. Hermitian Model of $\mathbb{L}^4$ and $\mathbb{Q}^3_\pm$ -/

section HermitianModel

/-- Identification of Minkowski 4-space `Fin 4 → ℝ` with `2 × 2` complex Hermitian matrices sending
`(x₀, x₁, x₂, x₃)` to `[[x₀ + x₃, x₁ + i x₂], [x₁ - i x₂, x₀ - x₃]]`. -/
def hermMatrix (x : Fin 4 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![(x 0 + x 3 : ℂ), (x 1 : ℂ) + Complex.I * (x 2 : ℂ)],
    ![(x 1 : ℂ) - Complex.I * (x 2 : ℂ), (x 0 - x 3 : ℂ)]]
lemma hermMatrix_def (x : Fin 4 → ℝ) :
    hermMatrix x = Matrix.of ![![(x 0 + x 3 : ℂ), (x 1 : ℂ) + Complex.I * (x 2 : ℂ)],
      ![(x 1 : ℂ) - Complex.I * (x 2 : ℂ), (x 0 - x 3 : ℂ)]] := by rfl
@[simp, grind =] lemma hermMatrix_zero_zero (x : Fin 4 → ℝ) :
    hermMatrix x 0 0 = (x 0 : ℂ) + (x 3 : ℂ) := by rfl
@[simp, grind =] lemma hermMatrix_zero_one (x : Fin 4 → ℝ) :
    hermMatrix x 0 1 = (x 1 : ℂ) + Complex.I * (x 2 : ℂ) := by rfl
@[simp, grind =] lemma hermMatrix_one_zero (x : Fin 4 → ℝ) :
    hermMatrix x 1 0 = (x 1 : ℂ) - Complex.I * (x 2 : ℂ) := by rfl
@[simp, grind =] lemma hermMatrix_one_one (x : Fin 4 → ℝ) :
    hermMatrix x 1 1 = (x 0 : ℂ) - (x 3 : ℂ) := by rfl

/-- Coordinate map from `2 × 2` complex matrices to `Fin 4 → ℝ`, inverse to `hermMatrix` on
Hermitian matrices. -/
noncomputable def hermCoords (X : Matrix (Fin 2) (Fin 2) ℂ) : Fin 4 → ℝ :=
  ![((X 0 0).re + (X 1 1).re) / 2, (X 0 1).re, (X 0 1).im, ((X 0 0).re - (X 1 1).re) / 2]
lemma hermCoords_def (X : Matrix (Fin 2) (Fin 2) ℂ) : hermCoords X =
    ![((X 0 0).re + (X 1 1).re) / 2, (X 0 1).re, (X 0 1).im, ((X 0 0).re - (X 1 1).re) / 2] := by
  rfl
@[simp, grind =] lemma hermCoords_zero (X : Matrix (Fin 2) (Fin 2) ℂ) :
    hermCoords X 0 = ((X 0 0).re + (X 1 1).re) / 2 := by rfl
@[simp, grind =] lemma hermCoords_one (X : Matrix (Fin 2) (Fin 2) ℂ) :
    hermCoords X 1 = (X 0 1).re := by rfl
@[simp, grind =] lemma hermCoords_two (X : Matrix (Fin 2) (Fin 2) ℂ) :
    hermCoords X 2 = (X 0 1).im := by rfl
@[simp, grind =] lemma hermCoords_three (X : Matrix (Fin 2) (Fin 2) ℂ) :
    hermCoords X 3 = ((X 0 0).re - (X 1 1).re) / 2 := by rfl

private lemma ext_fin2_matrix {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) :
    A = B := by
  ext i j; fin_cases i <;> fin_cases j
  exacts [h00, h01, h10, h11]

private lemma isHermitian_diag_eq {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : X.IsHermitian) (i : Fin 2) :
    ((X i i).re : ℂ) = X i i := by
  have him : (star (X i i)).im = (X i i).im := congrArg Complex.im (hX.apply i i)
  simp only [Complex.star_def, Complex.conj_im] at him
  exact Complex.ext (by simp) (by simp; linarith)

private lemma isHermitian_one_zero_eq {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : X.IsHermitian) :
    X 1 0 = star (X 0 1) := (hX.apply 1 0).symm

/-- Every matrix in the image of `hermMatrix` is Hermitian. -/
@[simp] theorem isHermitian_hermMatrix (x : Fin 4 → ℝ) : (hermMatrix x).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;> simp [Complex.ext_iff]

/-- `hermCoords` is a left inverse to `hermMatrix`. -/
@[simp, grind =] theorem hermCoords_hermMatrix (x : Fin 4 → ℝ) : hermCoords (hermMatrix x) = x := by
  ext i; fin_cases i <;> simp

/-- `hermMatrix` is a left inverse to `hermCoords` on Hermitian `2 × 2` matrices. -/
theorem hermMatrix_hermCoords {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : X.IsHermitian) :
    hermMatrix (hermCoords X) = X := by
  refine ext_fin2_matrix ?_ ?_ ?_ ?_
  · rw [hermMatrix_zero_zero, hermCoords_zero, hermCoords_three, ← isHermitian_diag_eq hX 0]
    exact Complex.ext (by simp; ring) (by simp)
  · rw [hermMatrix_zero_one, hermCoords_one, hermCoords_two]; exact Complex.ext (by simp) (by simp)
  · rw [hermMatrix_one_zero, hermCoords_one, hermCoords_two, isHermitian_one_zero_eq hX]
    exact Complex.ext (by simp) (by simp)
  · rw [hermMatrix_one_one, hermCoords_zero, hermCoords_three, ← isHermitian_diag_eq hX 1]
    exact Complex.ext (by simp; ring) (by simp)

@[simp, grind =] lemma hermMatrix_zero : hermMatrix 0 = 0 :=
  ext_fin2_matrix (by simp) (by simp) (by simp) (by simp)
lemma hermMatrix_add (x y : Fin 4 → ℝ) : hermMatrix (x + y) = hermMatrix x + hermMatrix y :=
  ext_fin2_matrix (by simp; ring) (by simp; ring) (by simp; ring) (by simp; ring)
lemma hermMatrix_smul (c : ℝ) (x : Fin 4 → ℝ) : hermMatrix (c • x) = c • hermMatrix x := by
  refine ext_fin2_matrix ?_ ?_ ?_ ?_ <;>
    (simp only [hermMatrix_zero_zero, hermMatrix_zero_one, hermMatrix_one_zero,
      hermMatrix_one_one, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul,
      Complex.ofReal_mul]; ring)
lemma hermCoords_smul (c : ℝ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    hermCoords (c • X) = c • hermCoords X := by
  ext i; fin_cases i; exacts [by simp; ring, by simp, by simp, by simp; ring]

/-- Zero element of the subtype of `2 × 2` complex Hermitian matrices. -/
scoped instance instZeroHermitian2 : Zero { X : Matrix (Fin 2) (Fin 2) ℂ // X.IsHermitian } :=
  ⟨⟨0, Matrix.isHermitian_zero⟩⟩
/-- Addition on the subtype of `2 × 2` complex Hermitian matrices. -/
scoped instance instAddHermitian2 : Add { X : Matrix (Fin 2) (Fin 2) ℂ // X.IsHermitian } :=
  ⟨fun X Y ↦ ⟨X.1 + Y.1, X.2.add Y.2⟩⟩
/-- Negation on the subtype of `2 × 2` complex Hermitian matrices. -/
scoped instance instNegHermitian2 : Neg { X : Matrix (Fin 2) (Fin 2) ℂ // X.IsHermitian } :=
  ⟨fun X ↦ ⟨-X.1, X.2.neg⟩⟩
/-- Subtraction on the subtype of `2 × 2` complex Hermitian matrices. -/
scoped instance instSubHermitian2 : Sub { X : Matrix (Fin 2) (Fin 2) ℂ // X.IsHermitian } :=
  ⟨fun X Y ↦ ⟨X.1 - Y.1, X.2.sub Y.2⟩⟩
/-- Real scalar multiplication on the subtype of `2 × 2` complex Hermitian matrices. -/
noncomputable scoped instance instSMulRealHermitian2 :
    SMul ℝ { X : Matrix (Fin 2) (Fin 2) ℂ // X.IsHermitian } :=
  ⟨fun c X ↦ ⟨c • X.1, X.2.smul (IsSelfAdjoint.all c)⟩⟩
/-- Natural-number scalar multiplication on the subtype of `2 × 2` complex Hermitian matrices. -/
scoped instance instSMulNatHermitian2 : SMul ℕ { X : Matrix (Fin 2) (Fin 2) ℂ // X.IsHermitian } :=
  ⟨fun n X ↦ ⟨n • X.1, by rw [← Nat.cast_smul_eq_nsmul ℝ]; exact X.2.smul (IsSelfAdjoint.all _)⟩⟩
/-- Integer scalar multiplication on the subtype of `2 × 2` complex Hermitian matrices. -/
scoped instance instSMulIntHermitian2 : SMul ℤ { X : Matrix (Fin 2) (Fin 2) ℂ // X.IsHermitian } :=
  ⟨fun n X ↦ ⟨n • X.1, by rw [← Int.cast_smul_eq_zsmul ℝ]; exact X.2.smul (IsSelfAdjoint.all _)⟩⟩

/-- Additive commutative group structure on `2 × 2` complex Hermitian matrices. -/
scoped instance instAddCommGroupHermitian2 :
    AddCommGroup { X : Matrix (Fin 2) (Fin 2) ℂ // X.IsHermitian } :=
  Subtype.coe_injective.addCommGroup Subtype.val rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Real vector space structure on `2 × 2` complex Hermitian matrices. -/
noncomputable scoped instance instModuleRealHermitian2 :
    Module ℝ { X : Matrix (Fin 2) (Fin 2) ℂ // X.IsHermitian } :=
  Subtype.coe_injective.module ℝ
    { toFun := Subtype.val, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } (fun _ _ ↦ rfl)

/-- Bundled `ℝ`-linear equivalence between Minkowski 4-space `Fin 4 → ℝ` and the space of `2 × 2`
complex Hermitian matrices. -/
noncomputable def lorentzHermLinearEquiv :
    (Fin 4 → ℝ) ≃ₗ[ℝ] { X : Matrix (Fin 2) (Fin 2) ℂ // X.IsHermitian } :=
  { toFun := fun x ↦ ⟨hermMatrix x, isHermitian_hermMatrix x⟩, invFun := fun X ↦ hermCoords X.1
    left_inv := hermCoords_hermMatrix, right_inv := fun X ↦ Subtype.ext (hermMatrix_hermCoords X.2)
    map_add' := fun x y ↦ Subtype.ext (hermMatrix_add x y)
    map_smul' := fun c x ↦ Subtype.ext (hermMatrix_smul c x) }

@[simp, grind =] lemma lorentzHermLinearEquiv_apply_coe (x : Fin 4 → ℝ) :
    (lorentzHermLinearEquiv x : Matrix (Fin 2) (Fin 2) ℂ) = hermMatrix x := by rfl
@[simp, grind =] lemma lorentzHermLinearEquiv_symm_apply
    (X : { X : Matrix (Fin 2) (Fin 2) ℂ // X.IsHermitian }) :
    lorentzHermLinearEquiv.symm X = hermCoords X.1 := by rfl

end HermitianModel

/-! ### 2. Determinant Bilinear Form and Light Cones $\mathbb{Q}^3_\pm$ -/

section BilinearAndCones

/-- Complex symmetric determinant polarization form
`-(1 / 2) * (det (X + Y) - det X - det Y)` on `2 × 2` complex matrices. -/
noncomputable def hermInnerC (X Y : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  -(1 / 2 : ℂ) * ((X + Y).det - X.det - Y.det)
lemma hermInnerC_def (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    hermInnerC X Y = -(1 / 2 : ℂ) * ((X + Y).det - X.det - Y.det) := by rfl

/-- Real part of `hermInnerC`, restricting to the Lorentzian inner product on Hermitian `2 × 2`
matrices. -/
noncomputable def hermInner (X Y : Matrix (Fin 2) (Fin 2) ℂ) : ℝ := (hermInnerC X Y).re
lemma hermInner_def (X Y : Matrix (Fin 2) (Fin 2) ℂ) : hermInner X Y = (hermInnerC X Y).re := by
  rfl

/-- Explicit entrywise formula for `hermInnerC` on `2 × 2` complex matrices. -/
theorem hermInnerC_eq_entries (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    hermInnerC X Y =
      -(1 / 2 : ℂ) * (X 0 0 * Y 1 1 + X 1 1 * Y 0 0 - X 0 1 * Y 1 0 - X 1 0 * Y 0 1) := by
  rw [hermInnerC_def, Matrix.det_fin_two, Matrix.det_fin_two, Matrix.det_fin_two]
  simp only [Matrix.add_apply]; ring

/-- Symmetry of `hermInnerC`. -/
theorem hermInnerC_comm (X Y : Matrix (Fin 2) (Fin 2) ℂ) : hermInnerC X Y = hermInnerC Y X := by
  rw [hermInnerC_eq_entries, hermInnerC_eq_entries]; ring
/-- Symmetry of `hermInner`. -/
theorem hermInner_comm (X Y : Matrix (Fin 2) (Fin 2) ℂ) : hermInner X Y = hermInner Y X := by
  rw [hermInner_def, hermInner_def, hermInnerC_comm]
/-- Left additivity of `hermInnerC`. -/
theorem hermInnerC_add_left (X₁ X₂ Y : Matrix (Fin 2) (Fin 2) ℂ) :
    hermInnerC (X₁ + X₂) Y = hermInnerC X₁ Y + hermInnerC X₂ Y := by
  simp only [hermInnerC_eq_entries, Matrix.add_apply]; ring
/-- Right additivity of `hermInnerC`. -/
theorem hermInnerC_add_right (X Y₁ Y₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    hermInnerC X (Y₁ + Y₂) = hermInnerC X Y₁ + hermInnerC X Y₂ := by
  simp only [hermInnerC_eq_entries, Matrix.add_apply]; ring
/-- Left `ℂ`-homogeneity of `hermInnerC`. -/
theorem hermInnerC_smul_left (c : ℂ) (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    hermInnerC (c • X) Y = c * hermInnerC X Y := by
  simp only [hermInnerC_eq_entries, Matrix.smul_apply, smul_eq_mul]; ring
/-- Right `ℂ`-homogeneity of `hermInnerC`. -/
theorem hermInnerC_smul_right (c : ℂ) (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    hermInnerC X (c • Y) = c * hermInnerC X Y := by
  simp only [hermInnerC_eq_entries, Matrix.smul_apply, smul_eq_mul]; ring
/-- Left subtraction law for `hermInnerC`. -/
theorem hermInnerC_sub_left (X₁ X₂ Y : Matrix (Fin 2) (Fin 2) ℂ) :
    hermInnerC (X₁ - X₂) Y = hermInnerC X₁ Y - hermInnerC X₂ Y := by
  simp only [hermInnerC_eq_entries, Matrix.sub_apply]; ring
/-- Right subtraction law for `hermInnerC`. -/
theorem hermInnerC_sub_right (X Y₁ Y₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    hermInnerC X (Y₁ - Y₂) = hermInnerC X Y₁ - hermInnerC X Y₂ := by
  simp only [hermInnerC_eq_entries, Matrix.sub_apply]; ring

@[simp, grind =] theorem hermInnerC_neg_left (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    hermInnerC (-X) Y = -hermInnerC X Y := by
  simp only [hermInnerC_eq_entries, Matrix.neg_apply]; ring
@[simp, grind =] theorem hermInnerC_neg_right (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    hermInnerC X (-Y) = -hermInnerC X Y := by
  simp only [hermInnerC_eq_entries, Matrix.neg_apply]; ring
@[simp, grind =] theorem hermInnerC_zero_left (Y : Matrix (Fin 2) (Fin 2) ℂ) :
    hermInnerC 0 Y = 0 := by simp [hermInnerC_eq_entries]
@[simp, grind =] theorem hermInnerC_zero_right (X : Matrix (Fin 2) (Fin 2) ℂ) :
    hermInnerC X 0 = 0 := by simp [hermInnerC_eq_entries]

/-- Left additivity of `hermInner`. -/
theorem hermInner_add_left (X₁ X₂ Y : Matrix (Fin 2) (Fin 2) ℂ) :
    hermInner (X₁ + X₂) Y = hermInner X₁ Y + hermInner X₂ Y := by
  rw [hermInner_def, hermInnerC_add_left, Complex.add_re, ← hermInner_def, ← hermInner_def]
/-- Right additivity of `hermInner`. -/
theorem hermInner_add_right (X Y₁ Y₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    hermInner X (Y₁ + Y₂) = hermInner X Y₁ + hermInner X Y₂ := by
  rw [hermInner_def, hermInnerC_add_right, Complex.add_re, ← hermInner_def, ← hermInner_def]
/-- Left `ℝ`-homogeneity of `hermInner`. -/
theorem hermInner_smul_left (c : ℝ) (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    hermInner (c • X) Y = c * hermInner X Y := by
  have hc : c • X = (c : ℂ) • X := by ext i j; simp [Complex.real_smul]
  rw [hermInner_def, hc, hermInnerC_smul_left, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, ← hermInner_def]
/-- Right `ℝ`-homogeneity of `hermInner`. -/
theorem hermInner_smul_right (c : ℝ) (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    hermInner X (c • Y) = c * hermInner X Y := by
  rw [hermInner_comm, hermInner_smul_left, hermInner_comm]
/-- Left subtraction law for `hermInner`. -/
theorem hermInner_sub_left (X₁ X₂ Y : Matrix (Fin 2) (Fin 2) ℂ) :
    hermInner (X₁ - X₂) Y = hermInner X₁ Y - hermInner X₂ Y := by
  rw [hermInner_def, hermInnerC_sub_left, Complex.sub_re, ← hermInner_def, ← hermInner_def]
/-- Right subtraction law for `hermInner`. -/
theorem hermInner_sub_right (X Y₁ Y₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    hermInner X (Y₁ - Y₂) = hermInner X Y₁ - hermInner X Y₂ := by
  rw [hermInner_def, hermInnerC_sub_right, Complex.sub_re, ← hermInner_def, ← hermInner_def]

@[simp, grind =] theorem hermInner_neg_left (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    hermInner (-X) Y = -hermInner X Y := by
  rw [hermInner_def, hermInnerC_neg_left, Complex.neg_re, ← hermInner_def]
@[simp, grind =] theorem hermInner_neg_right (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    hermInner X (-Y) = -hermInner X Y := by
  rw [hermInner_def, hermInnerC_neg_right, Complex.neg_re, ← hermInner_def]
@[simp, grind =] theorem hermInner_zero_left (Y : Matrix (Fin 2) (Fin 2) ℂ) :
    hermInner 0 Y = 0 := by rw [hermInner_def, hermInnerC_zero_left, Complex.zero_re]
@[simp, grind =] theorem hermInner_zero_right (X : Matrix (Fin 2) (Fin 2) ℂ) :
    hermInner X 0 = 0 := by rw [hermInner_def, hermInnerC_zero_right, Complex.zero_re]

/-- On the diagonal, `hermInnerC X X` equals `-det X`. -/
theorem hermInnerC_self (X : Matrix (Fin 2) (Fin 2) ℂ) : hermInnerC X X = -X.det := by
  rw [hermInnerC_eq_entries, Matrix.det_fin_two]; ring

private lemma hermInnerC_hermMatrix (x y : Fin 4 → ℝ) :
    hermInnerC (hermMatrix x) (hermMatrix y) = (PseudoEuclidean.minkowskiInner x y : ℂ) := by
  rw [hermInnerC_eq_entries, PseudoEuclidean.minkowskiInner_apply]
  simp only [hermMatrix_zero_zero, hermMatrix_zero_one, hermMatrix_one_zero, hermMatrix_one_one]
  exact Complex.ext (by simp; ring) (by simp; ring)

/-- `hermMatrix` is an isometry from `(Fin 4 → ℝ, minkowskiInner)` to `(Herm(2, ℂ), hermInner)`. -/
@[simp, grind =] theorem hermInner_hermMatrix (x y : Fin 4 → ℝ) :
    hermInner (hermMatrix x) (hermMatrix y) = PseudoEuclidean.minkowskiInner x y := by
  rw [hermInner_def, hermInnerC_hermMatrix, Complex.ofReal_re]

/-- For Hermitian matrices `X, Y`, `hermInner X Y` coincides with the Minkowski inner product of
their `hermCoords`. -/
theorem hermInner_eq_minkowskiInner_hermCoords {X Y : Matrix (Fin 2) (Fin 2) ℂ}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    hermInner X Y = PseudoEuclidean.minkowskiInner (hermCoords X) (hermCoords Y) := by
  conv_lhs => rw [← hermMatrix_hermCoords hX, ← hermMatrix_hermCoords hY]
  exact hermInner_hermMatrix (hermCoords X) (hermCoords Y)

/-- On Hermitian matrices, `hermInnerC X Y` is real-valued and equals `(hermInner X Y : ℂ)`. -/
theorem hermInnerC_of_isHermitian {X Y : Matrix (Fin 2) (Fin 2) ℂ}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) : hermInnerC X Y = (hermInner X Y : ℂ) := by
  rw [hermInner_eq_minkowskiInner_hermCoords hX hY]
  conv_lhs => rw [← hermMatrix_hermCoords hX, ← hermMatrix_hermCoords hY]
  exact hermInnerC_hermMatrix (hermCoords X) (hermCoords Y)

/-- Three-dimensional future/positive light cone
`ℚ³₊ = {X ∈ Herm(2, ℂ) | ⟨X, X⟩ = 0 ∧ Re(tr X) > 0}`. -/
def lightConePos : Set (Matrix (Fin 2) (Fin 2) ℂ) :=
  { X | X.IsHermitian ∧ hermInner X X = 0 ∧ 0 < (Matrix.trace X).re }
lemma lightConePos_def :
    lightConePos = { X | X.IsHermitian ∧ hermInner X X = 0 ∧ 0 < (Matrix.trace X).re } := by rfl

/-- Three-dimensional past/negative light cone
`ℚ³₋ = {X ∈ Herm(2, ℂ) | ⟨X, X⟩ = 0 ∧ Re(tr X) < 0}`. -/
def lightConeNeg : Set (Matrix (Fin 2) (Fin 2) ℂ) :=
  { X | X.IsHermitian ∧ hermInner X X = 0 ∧ (Matrix.trace X).re < 0 }
lemma lightConeNeg_def :
    lightConeNeg = { X | X.IsHermitian ∧ hermInner X X = 0 ∧ (Matrix.trace X).re < 0 } := by rfl

/-- Membership characterization for `lightConePos`. -/
@[grind =] theorem mem_lightConePos_iff {X : Matrix (Fin 2) (Fin 2) ℂ} :
    X ∈ lightConePos ↔ X.IsHermitian ∧ hermInner X X = 0 ∧ 0 < (Matrix.trace X).re := by rfl
/-- Membership characterization for `lightConeNeg`. -/
@[grind =] theorem mem_lightConeNeg_iff {X : Matrix (Fin 2) (Fin 2) ℂ} :
    X ∈ lightConeNeg ↔ X.IsHermitian ∧ hermInner X X = 0 ∧ (Matrix.trace X).re < 0 := by rfl

private lemma re_trace_hermMatrix (x : Fin 4 → ℝ) :
    (Matrix.trace (hermMatrix x)).re = 2 * x 0 := by
  simp only [Matrix.trace_fin_two, hermMatrix_zero_zero, hermMatrix_one_one, Complex.add_re,
    Complex.sub_re, Complex.ofReal_re]; ring

/-- Characterization of `hermMatrix x ∈ lightConePos` in Minkowski coordinates. -/
@[simp, grind =] theorem hermMatrix_mem_lightConePos_iff {x : Fin 4 → ℝ} :
    hermMatrix x ∈ lightConePos ↔ PseudoEuclidean.minkowskiInner x x = 0 ∧ 0 < x 0 := by
  rw [mem_lightConePos_iff, hermInner_hermMatrix, re_trace_hermMatrix]
  exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, by linarith⟩,
    fun ⟨h1, h2⟩ ↦ ⟨isHermitian_hermMatrix x, h1, by linarith⟩⟩

/-- Characterization of `hermMatrix x ∈ lightConeNeg` in Minkowski coordinates. -/
@[simp, grind =] theorem hermMatrix_mem_lightConeNeg_iff {x : Fin 4 → ℝ} :
    hermMatrix x ∈ lightConeNeg ↔ PseudoEuclidean.minkowskiInner x x = 0 ∧ x 0 < 0 := by
  rw [mem_lightConeNeg_iff, hermInner_hermMatrix, re_trace_hermMatrix]
  exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, by linarith⟩,
    fun ⟨h1, h2⟩ ↦ ⟨isHermitian_hermMatrix x, h1, by linarith⟩⟩

/-- `lightConePos` is invariant under positive real scaling. -/
theorem smul_mem_lightConePos {c : ℝ} {X : Matrix (Fin 2) (Fin 2) ℂ}
    (hc : 0 < c) (hX : X ∈ lightConePos) : c • X ∈ lightConePos := by
  rcases hX with ⟨hH, hI, hT⟩
  refine ⟨hH.smul (IsSelfAdjoint.all c), ?_, ?_⟩
  · rw [hermInner_smul_left, hermInner_smul_right, hI, mul_zero, mul_zero]
  · simp only [Matrix.trace_fin_two, Matrix.smul_apply, Complex.real_smul, Complex.add_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hT ⊢
    nlinarith

/-- Negation exchanges `lightConePos` and `lightConeNeg`. -/
@[simp, grind =] theorem neg_mem_lightConeNeg_iff {X : Matrix (Fin 2) (Fin 2) ℂ} :
    -X ∈ lightConeNeg ↔ X ∈ lightConePos := by
  simp only [mem_lightConeNeg_iff, mem_lightConePos_iff, Matrix.isHermitian_neg_iff,
    hermInner_neg_left, hermInner_neg_right, neg_neg, Matrix.trace_neg, Complex.neg_re, neg_lt_zero]

/-- Both diagonal entries of any `X ∈ lightConePos` have nonnegative real part. -/
theorem nonneg_re_diag_of_mem_lightConePos {X : Matrix (Fin 2) (Fin 2) ℂ}
    (hX : X ∈ lightConePos) : 0 ≤ (X 0 0).re ∧ 0 ≤ (X 1 1).re := by
  have hXH : hermMatrix (hermCoords X) = X := hermMatrix_hermCoords hX.1
  have hmem : hermMatrix (hermCoords X) ∈ lightConePos := hXH.symm ▸ hX
  rw [hermMatrix_mem_lightConePos_iff, PseudoEuclidean.minkowskiInner_apply] at hmem
  rcases hmem with ⟨hnull, hx0⟩
  have h00 : (X 0 0).re = hermCoords X 0 + hermCoords X 3 := by simp; ring
  have h11 : (X 1 1).re = hermCoords X 0 - hermCoords X 3 := by simp; ring
  rw [h00, h11]
  refine ⟨?_, ?_⟩ <;>
    nlinarith [sq_nonneg (hermCoords X 1), sq_nonneg (hermCoords X 2),
      sq_nonneg (hermCoords X 0 - hermCoords X 3), sq_nonneg (hermCoords X 0 + hermCoords X 3)]

/-- Any Hermitian null matrix `G` having positive Lorentzian inner product with a point
`X ∈ lightConePos` lies in `lightConeNeg`. -/
theorem mem_lightConeNeg_of_hermInner_pos {X G : Matrix (Fin 2) (Fin 2) ℂ}
    (hX : X ∈ lightConePos) (hGH : G.IsHermitian) (hG0 : hermInner G G = 0)
    (hGX : 0 < hermInner G X) : G ∈ lightConeNeg := by
  have hXeq : hermMatrix (hermCoords X) = X := hermMatrix_hermCoords hX.1
  have hGeq : hermMatrix (hermCoords G) = G := hermMatrix_hermCoords hGH
  set x := hermCoords X; set g := hermCoords G
  have hx : PseudoEuclidean.minkowskiInner x x = 0 ∧ 0 < x 0 :=
    hermMatrix_mem_lightConePos_iff.mp (hXeq.symm ▸ hX)
  have hg0 : PseudoEuclidean.minkowskiInner g g = 0 := by rwa [← hermInner_hermMatrix, hGeq]
  have hgx : 0 < PseudoEuclidean.minkowskiInner g x := by rwa [← hermInner_hermMatrix, hGeq, hXeq]
  rw [PseudoEuclidean.minkowskiInner_apply] at hx hg0 hgx
  rw [← hGeq, hermMatrix_mem_lightConeNeg_iff, PseudoEuclidean.minkowskiInner_apply]
  refine ⟨hg0, ?_⟩
  by_contra hge
  have hprod_nonneg : 0 ≤ g 0 * x 0 := mul_nonneg (not_lt.mp hge) hx.2.le
  have hcs : (g 1 * x 1 + g 2 * x 2 + g 3 * x 3) ^ 2 ≤
      (g 1 ^ 2 + g 2 ^ 2 + g 3 ^ 2) * (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) := by
    nlinarith [sq_nonneg (g 1 * x 2 - g 2 * x 1), sq_nonneg (g 2 * x 3 - g 3 * x 2),
      sq_nonneg (g 3 * x 1 - g 1 * x 3)]
  nlinarith [hx.1, hg0, hgx, hprod_nonneg, hcs]

end BilinearAndCones

/-! ### 3. Isometry Group $\mathrm{Isom}(\mathbb{Q}^3_+)$ and Congruence -/

section Isometries

/-- Congruence action `φ_A(X) = A X Aᴴ` of `SL(2, ℂ)` on `2 × 2` complex matrices. -/
def sl2Action (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (A : Matrix (Fin 2) (Fin 2) ℂ) * X * (A : Matrix (Fin 2) (Fin 2) ℂ)ᴴ
lemma sl2Action_def (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    sl2Action A X = (A : Matrix (Fin 2) (Fin 2) ℂ) * X * (A : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by rfl

@[simp, grind =] theorem sl2Action_one (X : Matrix (Fin 2) (Fin 2) ℂ) : sl2Action 1 X = X := by
  simp [sl2Action_def]

/-- `sl2Action` is a left group action of `SL(2, ℂ)`. -/
theorem sl2Action_mul (A B : Matrix.SpecialLinearGroup (Fin 2) ℂ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    sl2Action (A * B) X = sl2Action A (sl2Action B X) := by
  simp only [sl2Action_def, Matrix.SpecialLinearGroup.coe_mul, Matrix.conjTranspose_mul,
    Matrix.mul_assoc]

@[simp, grind =] lemma sl2Action_inv_sl2Action (A : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (X : Matrix (Fin 2) (Fin 2) ℂ) : sl2Action A⁻¹ (sl2Action A X) = X := by
  rw [← sl2Action_mul, inv_mul_cancel, sl2Action_one]
@[simp, grind =] lemma sl2Action_sl2Action_inv (A : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (X : Matrix (Fin 2) (Fin 2) ℂ) : sl2Action A (sl2Action A⁻¹ X) = X := by
  rw [← sl2Action_mul, mul_inv_cancel, sl2Action_one]

private lemma sl2Action_add (A : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (X Y : Matrix (Fin 2) (Fin 2) ℂ) : sl2Action A (X + Y) = sl2Action A X + sl2Action A Y := by
  simp only [sl2Action_def, Matrix.mul_add, Matrix.add_mul]
private lemma sl2Action_neg (A : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (X : Matrix (Fin 2) (Fin 2) ℂ) : sl2Action A (-X) = -sl2Action A X := by simp [sl2Action_def]
private lemma det_sl2Action (A : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (X : Matrix (Fin 2) (Fin 2) ℂ) : (sl2Action A X).det = X.det := by
  rw [sl2Action_def, Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, A.prop]; simp

/-- `sl2Action A` preserves Hermitian matrices. -/
theorem isHermitian_sl2Action (A : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : X.IsHermitian) : (sl2Action A X).IsHermitian :=
  Matrix.isHermitian_mul_mul_conjTranspose _ hX

/-- `sl2Action A` preserves `hermInnerC`. -/
@[simp, grind =] theorem hermInnerC_sl2Action (A : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    hermInnerC (sl2Action A X) (sl2Action A Y) = hermInnerC X Y := by
  rw [hermInnerC_def, hermInnerC_def, ← sl2Action_add, det_sl2Action, det_sl2Action, det_sl2Action]

/-- `sl2Action A` preserves `hermInner`. -/
@[simp, grind =] theorem hermInner_sl2Action (A : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    hermInner (sl2Action A X) (sl2Action A Y) = hermInner X Y := by
  rw [hermInner_def, hermInnerC_sl2Action, ← hermInner_def]

private lemma rankOne_entry (c : ℝ) (v₀ v₁ : ℂ) :
    c⁻¹ • (Matrix.of ![![v₀], ![v₁]] * (Matrix.of ![![v₀], ![v₁]])ᴴ) =
      Matrix.of ![![(c⁻¹ : ℂ) * (v₀ * star v₀), (c⁻¹ : ℂ) * (v₀ * star v₁)],
        ![(c⁻¹ : ℂ) * (v₁ * star v₀), (c⁻¹ : ℂ) * (v₁ * star v₁)]] := by
  refine ext_fin2_matrix ?_ ?_ ?_ ?_ <;>
    simp only [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.conjTranspose_apply, Complex.real_smul,
      Complex.ofReal_inv]

private lemma exists_rankOne_of_mem_lightConePos {X : Matrix (Fin 2) (Fin 2) ℂ}
    (hX : X ∈ lightConePos) :
    ∃ (c : ℝ) (V : Matrix (Fin 2) (Fin 1) ℂ), 0 < c ∧ V ≠ 0 ∧ X = c⁻¹ • (V * Vᴴ) := by
  have hdiag := nonneg_re_diag_of_mem_lightConePos hX
  have hdet0 : X.det = 0 := by
    have h1 := hermInnerC_of_isHermitian hX.1 hX.1
    rw [hX.2.1, Complex.ofReal_zero, hermInnerC_self, neg_eq_zero] at h1; exact h1
  have h00 := isHermitian_diag_eq hX.1 0
  have h11 := isHermitian_diag_eq hX.1 1
  have h10 := isHermitian_one_zero_eq hX.1
  by_cases hc0 : 0 < (X 0 0).re
  · set c := (X 0 0).re
    let V : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![(c : ℂ)], ![X 1 0]]
    have hVne : V ≠ 0 := fun hV ↦ hc0.ne' <| by
      simpa [V] using congrArg Complex.re (congrFun (congrFun hV 0) 0)
    have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc0.ne'
    have hX01 : star (X 1 0) = X 0 1 := by rw [h10, star_star]
    have hX11 : X 1 1 = (c⁻¹ : ℂ) * (X 1 0 * star (X 1 0)) := by
      rw [Matrix.det_fin_two] at hdet0; rw [← h00, ← hX01] at hdet0
      have hmul : (c : ℂ) * X 1 1 = X 1 0 * star (X 1 0) := by linear_combination hdet0
      calc X 1 1 = (c : ℂ)⁻¹ * ((c : ℂ) * X 1 1) := by field_simp
        _ = (c : ℂ)⁻¹ * (X 1 0 * star (X 1 0)) := by rw [hmul]
        _ = (c⁻¹ : ℂ) * (X 1 0 * star (X 1 0)) := by simp
    refine ⟨c, V, hc0, hVne, ?_⟩; rw [rankOne_entry]
    refine ext_fin2_matrix ?_ ?_ ?_ ?_
    · dsimp only [Matrix.of_apply, Matrix.cons_val_zero]
      rw [← h00, RCLike.star_def, Complex.conj_ofReal]; field_simp
    · dsimp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hX01]; field_simp
    · dsimp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [RCLike.star_def, Complex.conj_ofReal]; field_simp
    · dsimp only [Matrix.of_apply, Matrix.cons_val_one]; rw [hX11]; simp
  · have hX00_re : (X 0 0).re = 0 := le_antisymm (not_lt.mp hc0) hdiag.1
    have hX00 : X 0 0 = 0 := by rw [← h00, hX00_re, Complex.ofReal_zero]
    have htr := hX.2.2; simp only [Matrix.trace_fin_two, Complex.add_re, hX00_re, zero_add] at htr
    set c := (X 1 1).re
    let V : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![0], ![(c : ℂ)]]
    have hVne : V ≠ 0 := fun hV ↦ htr.ne' <| by
      simpa [V] using congrArg Complex.re (congrFun (congrFun hV 1) 0)
    have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr htr.ne'
    have hX01 : X 0 1 = 0 := by
      rw [Matrix.det_fin_two, hX00, zero_mul, zero_sub, neg_eq_zero, h10, mul_eq_zero,
        star_eq_zero, or_self] at hdet0
      exact hdet0
    refine ⟨c, V, htr, hVne, ?_⟩; rw [rankOne_entry]
    refine ext_fin2_matrix (by simp [hX00]) (by simp [hX01]) (by simp [h10, hX01]) ?_
    dsimp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← h11, RCLike.star_def, Complex.conj_ofReal]; field_simp

private lemma sl2Action_mem_lightConePos (A : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : X ∈ lightConePos) : sl2Action A X ∈ lightConePos := by
  refine ⟨isHermitian_sl2Action A hX.1, by rw [hermInner_sl2Action, hX.2.1], ?_⟩
  obtain ⟨c, V, hc, hVne, rfl⟩ := exists_rankOne_of_mem_lightConePos hX
  let W : Matrix (Fin 2) (Fin 1) ℂ := (A : Matrix (Fin 2) (Fin 2) ℂ) * V
  have hWne : W ≠ 0 := by
    intro hW; apply hVne
    calc V = 1 * V := (Matrix.one_mul V).symm
      _ = ((A⁻¹ * A : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) * V := by
        rw [inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
      _ = ((A⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) * W := by
        rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]
      _ = 0 := by rw [hW, Matrix.mul_zero]
  have hEq : sl2Action A (c⁻¹ • (V * Vᴴ)) = c⁻¹ • (W * Wᴴ) := by
    simp only [sl2Action_def, W, Matrix.mul_smul, Matrix.smul_mul, Matrix.conjTranspose_mul,
      Matrix.mul_assoc]
  rw [hEq]
  have hWnorm : 0 < Complex.normSq (W 0 0) + Complex.normSq (W 1 0) := by
    by_contra hle
    have h0 : W 0 0 = 0 := Complex.normSq_eq_zero.mp
      (by linarith [Complex.normSq_nonneg (W 0 0), Complex.normSq_nonneg (W 1 0)])
    have h1 : W 1 0 = 0 := Complex.normSq_eq_zero.mp
      (by linarith [Complex.normSq_nonneg (W 0 0), Complex.normSq_nonneg (W 1 0)])
    apply hWne; ext i j; fin_cases j; fin_cases i; exacts [h0, h1]
  have htrW : (Matrix.trace (c⁻¹ • (W * Wᴴ))).re =
      c⁻¹ * (Complex.normSq (W 0 0) + Complex.normSq (W 1 0)) := by
    simp only [Matrix.trace_fin_two, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_one,
      Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj, Complex.real_smul,
      Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  rw [htrW]; exact mul_pos (inv_pos.mpr hc) hWnorm

/-- `sl2Action A` preserves the positive light cone `lightConePos`. -/
@[simp, grind =] theorem sl2Action_mem_lightConePos_iff (A : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    {X : Matrix (Fin 2) (Fin 2) ℂ} : sl2Action A X ∈ lightConePos ↔ X ∈ lightConePos :=
  ⟨fun h ↦ sl2Action_inv_sl2Action A X ▸ sl2Action_mem_lightConePos A⁻¹ h,
    sl2Action_mem_lightConePos A⟩

/-- `sl2Action A` preserves the negative light cone `lightConeNeg`. -/
@[simp, grind =] theorem sl2Action_mem_lightConeNeg_iff (A : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    {X : Matrix (Fin 2) (Fin 2) ℂ} : sl2Action A X ∈ lightConeNeg ↔ X ∈ lightConeNeg := by
  have h1 := neg_mem_lightConeNeg_iff (X := -sl2Action A X)
  have h2 := neg_mem_lightConeNeg_iff (X := -X)
  rw [neg_neg] at h1 h2; rw [h1, ← sl2Action_neg, sl2Action_mem_lightConePos_iff, ← h2]

/-- Spatial reflection `φ₋` swapping the `(0, 0)` and `(1, 1)` entries (`x₃ ↦ -x₃`). -/
def hermReflect (X : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![X 1 1, X 0 1], ![X 1 0, X 0 0]]
lemma hermReflect_def (X : Matrix (Fin 2) (Fin 2) ℂ) :
    hermReflect X = Matrix.of ![![X 1 1, X 0 1], ![X 1 0, X 0 0]] := by rfl
@[simp, grind =] lemma hermReflect_zero_zero (X : Matrix (Fin 2) (Fin 2) ℂ) :
    hermReflect X 0 0 = X 1 1 := by rfl
@[simp, grind =] lemma hermReflect_zero_one (X : Matrix (Fin 2) (Fin 2) ℂ) :
    hermReflect X 0 1 = X 0 1 := by rfl
@[simp, grind =] lemma hermReflect_one_zero (X : Matrix (Fin 2) (Fin 2) ℂ) :
    hermReflect X 1 0 = X 1 0 := by rfl
@[simp, grind =] lemma hermReflect_one_one (X : Matrix (Fin 2) (Fin 2) ℂ) :
    hermReflect X 1 1 = X 0 0 := by rfl

/-- On `hermMatrix x`, `hermReflect` negates the third spatial coordinate `x 3`. -/
theorem hermReflect_hermMatrix (x : Fin 4 → ℝ) :
    hermReflect (hermMatrix x) = hermMatrix ![x 0, x 1, x 2, -x 3] :=
  ext_fin2_matrix (by simp; ring) (by simp) (by simp) (by simp)

/-- `hermReflect` is an involution. -/
@[simp, grind =] theorem hermReflect_hermReflect (X : Matrix (Fin 2) (Fin 2) ℂ) :
    hermReflect (hermReflect X) = X := ext_fin2_matrix rfl rfl rfl rfl

/-- `hermReflect` preserves Hermitian matrices. -/
theorem isHermitian_hermReflect {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : X.IsHermitian) :
    (hermReflect X).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j; exacts [hX.apply 1 1, hX.apply 0 1, hX.apply 1 0, hX.apply 0 0]

/-- `hermReflect` preserves `hermInnerC`. -/
@[simp, grind =] theorem hermInnerC_hermReflect (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    hermInnerC (hermReflect X) (hermReflect Y) = hermInnerC X Y := by
  simp only [hermInnerC_eq_entries, hermReflect_zero_zero, hermReflect_zero_one,
    hermReflect_one_zero, hermReflect_one_one]; ring

/-- `hermReflect` preserves `hermInner`. -/
@[simp, grind =] theorem hermInner_hermReflect (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    hermInner (hermReflect X) (hermReflect Y) = hermInner X Y := by
  rw [hermInner_def, hermInnerC_hermReflect, ← hermInner_def]

/-- `hermReflect` preserves `lightConePos`. -/
@[simp, grind =] theorem hermReflect_mem_lightConePos_iff {X : Matrix (Fin 2) (Fin 2) ℂ} :
    hermReflect X ∈ lightConePos ↔ X ∈ lightConePos := by
  refine ⟨fun h ↦ ⟨hermReflect_hermReflect X ▸ isHermitian_hermReflect h.1,
    by rw [← hermInner_hermReflect, h.2.1], ?_⟩,
    fun h ↦ ⟨isHermitian_hermReflect h.1, by rw [hermInner_hermReflect, h.2.1], ?_⟩⟩ <;>
  · have htr := h.2.2
    simp only [Matrix.trace_fin_two, hermReflect_zero_zero, hermReflect_one_one,
      Complex.add_re] at htr ⊢; linarith

/-- `hermReflect` preserves `lightConeNeg`. -/
@[simp, grind =] theorem hermReflect_mem_lightConeNeg_iff {X : Matrix (Fin 2) (Fin 2) ℂ} :
    hermReflect X ∈ lightConeNeg ↔ X ∈ lightConeNeg := by
  have hneg : hermReflect (-X) = -hermReflect X :=
    ext_fin2_matrix (by simp) (by simp) (by simp) (by simp)
  have h1 := neg_mem_lightConeNeg_iff (X := -hermReflect X)
  have h2 := neg_mem_lightConeNeg_iff (X := -X)
  rw [neg_neg] at h1 h2; rw [h1, ← hneg, hermReflect_mem_lightConePos_iff, ← h2]

private def sl2ConjReflect (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨Matrix.of ![![star ((A : Matrix (Fin 2) (Fin 2) ℂ) 1 1),
      star ((A : Matrix (Fin 2) (Fin 2) ℂ) 1 0)],
    ![star ((A : Matrix (Fin 2) (Fin 2) ℂ) 0 1),
      star ((A : Matrix (Fin 2) (Fin 2) ℂ) 0 0)]], by
    rw [Matrix.det_fin_two]; simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hdet := A.prop; rw [Matrix.det_fin_two] at hdet
    calc star ((A : Matrix (Fin 2) (Fin 2) ℂ) 1 1) * star ((A : Matrix (Fin 2) (Fin 2) ℂ) 0 0) -
          star ((A : Matrix (Fin 2) (Fin 2) ℂ) 1 0) * star ((A : Matrix (Fin 2) (Fin 2) ℂ) 0 1)
        = star ((A : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * (A : Matrix (Fin 2) (Fin 2) ℂ) 1 1 -
            (A : Matrix (Fin 2) (Fin 2) ℂ) 0 1 * (A : Matrix (Fin 2) (Fin 2) ℂ) 1 0) := by
          simp [mul_comm]
      _ = 1 := by rw [hdet, star_one]⟩

private lemma hermReflect_sl2Action_hermReflect_eq (A : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (X : Matrix (Fin 2) (Fin 2) ℂ) :
    hermReflect (sl2Action A (hermReflect X)) = sl2Action (sl2ConjReflect A) X := by
  have hcoe : (sl2ConjReflect A : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.of ![![star ((A : Matrix (Fin 2) (Fin 2) ℂ) 1 1),
          star ((A : Matrix (Fin 2) (Fin 2) ℂ) 1 0)],
        ![star ((A : Matrix (Fin 2) (Fin 2) ℂ) 0 1),
          star ((A : Matrix (Fin 2) (Fin 2) ℂ) 0 0)]] := rfl
  refine ext_fin2_matrix ?_ ?_ ?_ ?_ <;>
    simp only [hermReflect_zero_zero, hermReflect_zero_one, hermReflect_one_zero,
      hermReflect_one_one, sl2Action_def, hcoe, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      star_star] <;> ring

/-- Conjugating `sl2Action A` by `hermReflect` yields `sl2Action A'` for another element
`A' ∈ SL(2, ℂ)`. -/
theorem hermReflect_sl2Action_hermReflect (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    ∃ A' : Matrix.SpecialLinearGroup (Fin 2) ℂ,
      ∀ X, hermReflect (sl2Action A (hermReflect X)) = sl2Action A' X :=
  ⟨sl2ConjReflect A, hermReflect_sl2Action_hermReflect_eq A⟩

/-- Permutation of `lightConePos` induced by `A ∈ SL(2, ℂ)` via `sl2Action A`. -/
def lightConePosEquivSL2 (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Equiv.Perm lightConePos :=
  { toFun := fun p ↦ ⟨sl2Action A p.1, (sl2Action_mem_lightConePos_iff A).mpr p.2⟩
    invFun := fun p ↦ ⟨sl2Action A⁻¹ p.1, (sl2Action_mem_lightConePos_iff A⁻¹).mpr p.2⟩
    left_inv := fun p ↦ Subtype.ext (sl2Action_inv_sl2Action A p.1)
    right_inv := fun p ↦ Subtype.ext (sl2Action_sl2Action_inv A p.1) }

@[simp, grind =] lemma lightConePosEquivSL2_apply_coe (A : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (p : lightConePos) : (lightConePosEquivSL2 A p : Matrix (Fin 2) (Fin 2) ℂ) = sl2Action A p.1 :=
  by rfl
@[simp, grind =] lemma lightConePosEquivSL2_one : lightConePosEquivSL2 1 = 1 := by
  ext p : 2; exact sl2Action_one p.1
lemma lightConePosEquivSL2_mul (A B : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    lightConePosEquivSL2 (A * B) = lightConePosEquivSL2 A * lightConePosEquivSL2 B := by
  ext p : 2; exact sl2Action_mul A B p.1
@[simp, grind =] lemma lightConePosEquivSL2_inv (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    (lightConePosEquivSL2 A)⁻¹ = lightConePosEquivSL2 A⁻¹ := by ext p : 2; rfl

/-- Involutive permutation of `lightConePos` induced by `hermReflect`. -/
def lightConePosReflect : Equiv.Perm lightConePos :=
  { toFun := fun p ↦ ⟨hermReflect p.1, hermReflect_mem_lightConePos_iff.mpr p.2⟩
    invFun := fun p ↦ ⟨hermReflect p.1, hermReflect_mem_lightConePos_iff.mpr p.2⟩
    left_inv := fun p ↦ Subtype.ext (hermReflect_hermReflect p.1)
    right_inv := fun p ↦ Subtype.ext (hermReflect_hermReflect p.1) }

@[simp, grind =] lemma lightConePosReflect_apply_coe (p : lightConePos) :
    (lightConePosReflect p : Matrix (Fin 2) (Fin 2) ℂ) = hermReflect p.1 := by rfl
@[simp, grind =] lemma lightConePosReflect_mul_self :
    lightConePosReflect * lightConePosReflect = 1 := by ext p : 2; exact hermReflect_hermReflect p.1
@[simp, grind =] lemma lightConePosReflect_inv :
    lightConePosReflect⁻¹ = lightConePosReflect := by ext p : 2; rfl

private lemma lightConePosReflect_conj (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    lightConePosReflect * lightConePosEquivSL2 A * lightConePosReflect =
      lightConePosEquivSL2 (sl2ConjReflect A) := by
  ext p : 2; exact hermReflect_sl2Action_hermReflect_eq A p.1

/-- Isometry group `Isom(ℚ³₊)` generated by `{φ_A | A ∈ SL(2, ℂ)}` and `φ₋` on `lightConePos`. -/
def lightConeIsomGroup : Subgroup (Equiv.Perm lightConePos) :=
  Subgroup.closure (Set.range lightConePosEquivSL2 ∪ {lightConePosReflect})
lemma lightConeIsomGroup_def : lightConeIsomGroup =
    Subgroup.closure (Set.range lightConePosEquivSL2 ∪ {lightConePosReflect}) := by rfl

/-- Every element of `lightConeIsomGroup` has the form `φ_A` or `φ_A ∘ φ₋` for some
`A ∈ SL(2, ℂ)`. -/
theorem mem_lightConeIsomGroup_iff {φ : Equiv.Perm lightConePos} :
    φ ∈ lightConeIsomGroup ↔ (∃ A, φ = lightConePosEquivSL2 A) ∨
      (∃ A, φ = lightConePosEquivSL2 A * lightConePosReflect) := by
  have hconj (B : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
      lightConePosReflect * lightConePosEquivSL2 B =
        lightConePosEquivSL2 (sl2ConjReflect B) * lightConePosReflect := by
    rw [← lightConePosReflect_conj, mul_assoc, lightConePosReflect_mul_self, mul_one]
  let H : Subgroup (Equiv.Perm lightConePos) :=
    { carrier := { ψ | (∃ A, ψ = lightConePosEquivSL2 A) ∨
        (∃ A, ψ = lightConePosEquivSL2 A * lightConePosReflect) }
      one_mem' := Or.inl ⟨1, lightConePosEquivSL2_one.symm⟩
      mul_mem' := by
        intro a b ha hb
        rcases ha with ⟨A, rfl⟩ | ⟨A, rfl⟩ <;> rcases hb with ⟨B, rfl⟩ | ⟨B, rfl⟩
        · exact Or.inl ⟨A * B, (lightConePosEquivSL2_mul A B).symm⟩
        · exact Or.inr ⟨A * B, by rw [lightConePosEquivSL2_mul, mul_assoc]⟩
        · exact Or.inr ⟨A * sl2ConjReflect B, by
            rw [mul_assoc, hconj, ← mul_assoc, ← lightConePosEquivSL2_mul]⟩
        · exact Or.inl ⟨A * sl2ConjReflect B, by
            rw [mul_assoc, ← mul_assoc lightConePosReflect, hconj, mul_assoc,
              lightConePosReflect_mul_self, mul_one, ← lightConePosEquivSL2_mul]⟩
      inv_mem' := by
        intro a ha; rcases ha with ⟨A, rfl⟩ | ⟨A, rfl⟩
        · exact Or.inl ⟨A⁻¹, lightConePosEquivSL2_inv A⟩
        · exact Or.inr ⟨sl2ConjReflect A⁻¹, by
            rw [mul_inv_rev, lightConePosReflect_inv, lightConePosEquivSL2_inv, hconj]⟩ }
  have hle1 : lightConeIsomGroup ≤ H := by
    rw [lightConeIsomGroup_def, Subgroup.closure_le]
    rintro ψ (⟨A, rfl⟩ | rfl)
    · exact Or.inl ⟨A, rfl⟩
    · exact Or.inr ⟨1, by rw [lightConePosEquivSL2_one, one_mul]⟩
  have hle2 : H ≤ lightConeIsomGroup := by
    rintro ψ (⟨A, rfl⟩ | ⟨A, rfl⟩)
    · exact Subgroup.subset_closure (Or.inl ⟨A, rfl⟩)
    · exact mul_mem (Subgroup.subset_closure (Or.inl ⟨A, rfl⟩))
        (Subgroup.subset_closure (Or.inr rfl))
  exact SetLike.ext_iff.mp (le_antisymm hle1 hle2) φ

/-- Two subsets `S₁, S₂ ⊆ ℚ³₊` are congruent in `ℚ³₊` if some `φ ∈ Isom(ℚ³₊)` carries `S₁` onto
`S₂`. -/
def AreCongruentInLightCone (S₁ S₂ : Set (Matrix (Fin 2) (Fin 2) ℂ)) : Prop :=
  S₁ ⊆ lightConePos ∧ S₂ ⊆ lightConePos ∧
    ∃ φ ∈ lightConeIsomGroup, Subtype.val '' (φ '' (Subtype.val ⁻¹' S₁)) = S₂
lemma areCongruentInLightCone_def (S₁ S₂ : Set (Matrix (Fin 2) (Fin 2) ℂ)) :
    AreCongruentInLightCone S₁ S₂ =
      (S₁ ⊆ lightConePos ∧ S₂ ⊆ lightConePos ∧
        ∃ φ ∈ lightConeIsomGroup, Subtype.val '' (φ '' (Subtype.val ⁻¹' S₁)) = S₂) := by rfl

private lemma image_coe_perm_preimage {S : Set (Matrix (Fin 2) (Fin 2) ℂ)}
    (hS : S ⊆ lightConePos) (φ : Equiv.Perm lightConePos)
    (f : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    (hφf : ∀ p : lightConePos, (φ p : Matrix (Fin 2) (Fin 2) ℂ) = f p.1) :
    Subtype.val '' (φ '' (Subtype.val ⁻¹' S)) = f '' S := by
  ext X; constructor
  · rintro ⟨_, ⟨⟨Z, hZ⟩, hZS, rfl⟩, rfl⟩; exact ⟨Z, hZS, (hφf ⟨Z, hZ⟩).symm⟩
  · rintro ⟨Z, hZS, rfl⟩; exact ⟨φ ⟨Z, hS hZS⟩, ⟨⟨Z, hS hZS⟩, hZS, rfl⟩, hφf ⟨Z, hS hZS⟩⟩

/-- Explicit characterization of congruence in `lightConePos` in terms of `sl2Action` and
`hermReflect`. -/
theorem areCongruentInLightCone_iff {S₁ S₂ : Set (Matrix (Fin 2) (Fin 2) ℂ)}
    (hS₁ : S₁ ⊆ lightConePos) :
    AreCongruentInLightCone S₁ S₂ ↔
      ∃ A : Matrix.SpecialLinearGroup (Fin 2) ℂ,
        S₂ = sl2Action A '' S₁ ∨ S₂ = (sl2Action A ∘ hermReflect) '' S₁ := by
  constructor
  · rintro ⟨_, _, φ, hφ, rfl⟩
    rcases mem_lightConeIsomGroup_iff.mp hφ with ⟨A, rfl⟩ | ⟨A, rfl⟩
    · exact ⟨A, Or.inl (image_coe_perm_preimage hS₁ (lightConePosEquivSL2 A)
        (sl2Action A) fun _ ↦ rfl)⟩
    · exact ⟨A, Or.inr (image_coe_perm_preimage hS₁
        (lightConePosEquivSL2 A * lightConePosReflect) (sl2Action A ∘ hermReflect) fun _ ↦ rfl)⟩
  · rintro ⟨A, rfl | rfl⟩
    · refine ⟨hS₁, ?_, lightConePosEquivSL2 A,
        mem_lightConeIsomGroup_iff.mpr (Or.inl ⟨A, rfl⟩),
        image_coe_perm_preimage hS₁ _ _ fun p ↦ rfl⟩
      rintro _ ⟨Z, hZ, rfl⟩; exact (sl2Action_mem_lightConePos_iff A).mpr (hS₁ hZ)
    · refine ⟨hS₁, ?_, lightConePosEquivSL2 A * lightConePosReflect,
        mem_lightConeIsomGroup_iff.mpr (Or.inr ⟨A, rfl⟩),
        image_coe_perm_preimage hS₁ _ _ fun p ↦ rfl⟩
      rintro _ ⟨Z, hZ, rfl⟩
      exact (sl2Action_mem_lightConePos_iff A).mpr (hermReflect_mem_lightConePos_iff.mpr (hS₁ hZ))

/-- Reflexivity of `AreCongruentInLightCone` for subsets of `lightConePos`. -/
theorem AreCongruentInLightCone.refl {S : Set (Matrix (Fin 2) (Fin 2) ℂ)}
    (hS : S ⊆ lightConePos) : AreCongruentInLightCone S S := by
  refine ⟨hS, hS, 1, one_mem lightConeIsomGroup, ?_⟩
  rw [image_coe_perm_preimage hS 1 id fun _ ↦ rfl, Set.image_id]

/-- Symmetry of `AreCongruentInLightCone`. -/
theorem AreCongruentInLightCone.symm {S₁ S₂ : Set (Matrix (Fin 2) (Fin 2) ℂ)}
    (h : AreCongruentInLightCone S₁ S₂) : AreCongruentInLightCone S₂ S₁ := by
  rcases h with ⟨hS₁, hS₂, φ, hφ, hEq⟩
  refine ⟨hS₂, hS₁, φ⁻¹, inv_mem hφ, ?_⟩
  have hpre : Subtype.val ⁻¹' S₂ = φ '' (Subtype.val ⁻¹' S₁) := by
    rw [← hEq, Set.preimage_image_eq _ Subtype.val_injective]
  rw [hpre, Equiv.Perm.inv_def, Equiv.symm_image_image]
  simpa using image_coe_perm_preimage hS₁ 1 id fun _ ↦ rfl

/-- Transitivity of `AreCongruentInLightCone`. -/
theorem AreCongruentInLightCone.trans {S₁ S₂ S₃ : Set (Matrix (Fin 2) (Fin 2) ℂ)}
    (h₁₂ : AreCongruentInLightCone S₁ S₂) (h₂₃ : AreCongruentInLightCone S₂ S₃) :
    AreCongruentInLightCone S₁ S₃ := by
  rcases h₁₂ with ⟨hS₁, _, φ, hφ, hEq₁₂⟩
  rcases h₂₃ with ⟨_, hS₃, ψ, hψ, hEq₂₃⟩
  refine ⟨hS₁, hS₃, ψ * φ, mul_mem hψ hφ, ?_⟩
  have hpre : Subtype.val ⁻¹' S₂ = φ '' (Subtype.val ⁻¹' S₁) := by
    rw [← hEq₁₂, Set.preimage_image_eq _ Subtype.val_injective]
  rw [Equiv.Perm.coe_mul, Set.image_comp, ← hpre, hEq₂₃]

end Isometries

/-! ### 4. Ideal Boundary $\partial^\infty \mathbb{Q}^3_+$ and Punctured-Ball Model -/

section IdealBoundaryAndBall

/-- Positive open ray `{c • p | 0 < c}` generated by a matrix `p`. -/
def lightlikeRay (p : Matrix (Fin 2) (Fin 2) ℂ) : Set (Matrix (Fin 2) (Fin 2) ℂ) :=
  { q | ∃ c : ℝ, 0 < c ∧ q = (c : ℝ) • p }
lemma lightlikeRay_def (p : Matrix (Fin 2) (Fin 2) ℂ) :
    lightlikeRay p = { q | ∃ c : ℝ, 0 < c ∧ q = (c : ℝ) • p } := by rfl
@[simp, grind =] lemma mem_lightlikeRay_iff {p q : Matrix (Fin 2) (Fin 2) ℂ} :
    q ∈ lightlikeRay p ↔ ∃ c : ℝ, 0 < c ∧ q = (c : ℝ) • p := by rfl

private lemma lightlikeRay_eq_iff {p q : Matrix (Fin 2) (Fin 2) ℂ} :
    lightlikeRay p = lightlikeRay q ↔ ∃ c : ℝ, 0 < c ∧ p = (c : ℝ) • q := by
  constructor
  · intro h; have hp : p ∈ lightlikeRay p := ⟨1, zero_lt_one, (one_smul ℝ p).symm⟩; rwa [h] at hp
  · rintro ⟨c, hc, rfl⟩; ext r; simp only [mem_lightlikeRay_iff]
    exact ⟨fun ⟨d, hd, h⟩ ↦ ⟨d * c, mul_pos hd hc, h.trans (smul_smul d c q)⟩,
      fun ⟨d, hd, h⟩ ↦ ⟨d * c⁻¹, mul_pos hd (inv_pos.mpr hc),
        by rw [h, smul_smul, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]⟩⟩

/-- Ideal boundary `∂^∞ ℚ³₊`, defined as the type of lightlike rays in `ℚ³₊`. -/
@[expose] def IdealBoundary : Type :=
  { r : Set (Matrix (Fin 2) (Fin 2) ℂ) // ∃ p ∈ lightConePos, r = lightlikeRay p }

/-- Natural ray projection `π : ℚ³₊ → ∂^∞ ℚ³₊` sending `p` to `lightlikeRay p`. -/
def idealProj (p : lightConePos) : IdealBoundary := ⟨lightlikeRay p.1, p.1, p.2, rfl⟩
lemma idealProj_def (p : lightConePos) : idealProj p = ⟨lightlikeRay p.1, p.1, p.2, rfl⟩ := by rfl

/-- Two points of `ℚ³₊` have the same ideal boundary projection iff they lie on the same positive
real ray. -/
theorem idealProj_eq_iff {p q : lightConePos} :
    idealProj p = idealProj q ↔ ∃ c : ℝ, 0 < c ∧ p.1 = (c : ℝ) • q.1 := by
  exact Subtype.ext_iff.trans lightlikeRay_eq_iff

/-- The natural projection `idealProj : ℚ³₊ → ∂^∞ ℚ³₊` is surjective. -/
theorem idealProj_surjective : Function.Surjective idealProj := fun ⟨_, p, hp, h⟩ ↦
  ⟨⟨p, hp⟩, Subtype.ext h.symm⟩

/-- Stereographic projection `Π` from `(-1, 0, 0, 0)` mapping `X` with coordinates
`(x₀, x₁, x₂, x₃)` to `(x₁ / (1 + x₀), x₂ / (1 + x₀), x₃ / (1 + x₀))`. -/
noncomputable def stereoProj (X : Matrix (Fin 2) (Fin 2) ℂ) : Fin 3 → ℝ :=
  let x := hermCoords X
  ![x 1 / (1 + x 0), x 2 / (1 + x 0), x 3 / (1 + x 0)]
lemma stereoProj_def (X : Matrix (Fin 2) (Fin 2) ℂ) : stereoProj X =
    let x := hermCoords X; ![x 1 / (1 + x 0), x 2 / (1 + x 0), x 3 / (1 + x 0)] := by rfl
@[simp, grind =] lemma stereoProj_zero (X : Matrix (Fin 2) (Fin 2) ℂ) :
    stereoProj X 0 = hermCoords X 1 / (1 + hermCoords X 0) := by rfl
@[simp, grind =] lemma stereoProj_one (X : Matrix (Fin 2) (Fin 2) ℂ) :
    stereoProj X 1 = hermCoords X 2 / (1 + hermCoords X 0) := by rfl
@[simp, grind =] lemma stereoProj_two (X : Matrix (Fin 2) (Fin 2) ℂ) :
    stereoProj X 2 = hermCoords X 3 / (1 + hermCoords X 0) := by rfl

/-- Punctured open unit ball `B = {y ∈ ℝ³ | 0 < y₀² + y₁² + y₂² < 1}`. -/
def puncturedBall : Set (Fin 3 → ℝ) :=
  { y | 0 < y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 ∧ y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 < 1 }
lemma puncturedBall_def : puncturedBall =
    { y | 0 < y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 ∧ y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 < 1 } := by rfl
@[simp, grind =] lemma mem_puncturedBall_iff {y : Fin 3 → ℝ} :
    y ∈ puncturedBall ↔ 0 < y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 ∧ y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 < 1 := by
  rfl

/-- Euclidean unit sphere `S = {y ∈ ℝ³ | y₀² + y₁² + y₂² = 1}`. -/
def unitSphereR3 : Set (Fin 3 → ℝ) := { y | y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1 }
lemma unitSphereR3_def : unitSphereR3 = { y | y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1 } := by rfl
@[simp, grind =] lemma mem_unitSphereR3_iff {y : Fin 3 → ℝ} :
    y ∈ unitSphereR3 ↔ y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1 := by rfl

private lemma stereoProj_sq_sum {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : X ∈ lightConePos) :
    (stereoProj X 0) ^ 2 + (stereoProj X 1) ^ 2 + (stereoProj X 2) ^ 2 =
      (hermCoords X 0 / (1 + hermCoords X 0)) ^ 2 := by
  have hXH : hermMatrix (hermCoords X) = X := hermMatrix_hermCoords hX.1
  obtain ⟨hnull, hx0⟩ := hermMatrix_mem_lightConePos_iff.mp (hXH.symm ▸ hX)
  rw [PseudoEuclidean.minkowskiInner_apply] at hnull
  have h1x : 0 < 1 + hermCoords X 0 := by linarith
  have hsq : hermCoords X 1 ^ 2 + hermCoords X 2 ^ 2 + hermCoords X 3 ^ 2 = hermCoords X 0 ^ 2 := by
    nlinarith
  simp only [stereoProj_zero, stereoProj_one, stereoProj_two]; field_simp [h1x.ne']; exact hsq

private lemma stereoProj_mem_puncturedBall {X : Matrix (Fin 2) (Fin 2) ℂ}
    (hX : X ∈ lightConePos) : stereoProj X ∈ puncturedBall := by
  have hXH : hermMatrix (hermCoords X) = X := hermMatrix_hermCoords hX.1
  obtain ⟨_, hx0⟩ := hermMatrix_mem_lightConePos_iff.mp (hXH.symm ▸ hX)
  have h1x : 0 < 1 + hermCoords X 0 := by linarith
  rw [mem_puncturedBall_iff, stereoProj_sq_sum hX]
  have hq_pos : 0 < hermCoords X 0 / (1 + hermCoords X 0) := div_pos hx0 h1x
  have hq_lt : hermCoords X 0 / (1 + hermCoords X 0) < 1 := (div_lt_one h1x).mpr (by linarith)
  exact ⟨sq_pos_of_pos hq_pos, by nlinarith⟩

private noncomputable def stereoProjInv (y : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let r := Real.sqrt (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2)
  hermMatrix ![r / (1 - r), y 0 / (1 - r), y 1 / (1 - r), y 2 / (1 - r)]

private lemma stereoProjInv_mem_lightConePos {y : Fin 3 → ℝ} (hy : y ∈ puncturedBall) :
    stereoProjInv y ∈ lightConePos := by
  rcases hy with ⟨hpos, hlt⟩
  set s := y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2; set r := Real.sqrt s
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
  have hr_sq : r ^ 2 = s := Real.sq_sqrt hpos.le
  have h1r : 0 < 1 - r := sub_pos.mpr (by nlinarith [hr_pos, hr_sq, hlt])
  rw [stereoProjInv, hermMatrix_mem_lightConePos_iff, PseudoEuclidean.minkowskiInner_apply]
  refine ⟨?_, div_pos hr_pos h1r⟩
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp [h1r.ne']
  rw [Real.sq_sqrt hpos.le]; ring

/-- Bijection between `lightConePos` (`ℚ³₊`) and the punctured open unit ball `puncturedBall` (`B`)
given by stereographic projection `stereoProj`. -/
noncomputable def stereoProjEquiv : lightConePos ≃ puncturedBall where
  toFun p := ⟨stereoProj p.1, stereoProj_mem_puncturedBall p.2⟩
  invFun y := ⟨stereoProjInv y.1, stereoProjInv_mem_lightConePos y.2⟩
  left_inv p := by
    apply Subtype.ext
    have hXH : hermMatrix (hermCoords p.1) = p.1 := hermMatrix_hermCoords p.2.1
    obtain ⟨_, hx0⟩ := hermMatrix_mem_lightConePos_iff.mp (hXH.symm ▸ p.2)
    set x := hermCoords p.1
    have h1x : 0 < 1 + x 0 := by linarith
    have hr : Real.sqrt ((stereoProj p.1 0) ^ 2 + (stereoProj p.1 1) ^ 2 +
        (stereoProj p.1 2) ^ 2) = x 0 / (1 + x 0) := by
      rw [stereoProj_sq_sum p.2, Real.sqrt_sq (div_nonneg hx0.le h1x.le)]
    have h1r : 1 - x 0 / (1 + x 0) = 1 / (1 + x 0) := by field_simp [h1x.ne']; ring
    dsimp only [stereoProjInv]; rw [hr, h1r]
    have hvec : ![x 0 / (1 + x 0) / (1 / (1 + x 0)), stereoProj p.1 0 / (1 / (1 + x 0)),
        stereoProj p.1 1 / (1 / (1 + x 0)), stereoProj p.1 2 / (1 / (1 + x 0))] = x := by
      have hdiv (a : ℝ) : a / (1 + x 0) / (1 / (1 + x 0)) = a := by field_simp [h1x.ne']
      ext i; fin_cases i
      exacts [hdiv (x 0), hdiv (x 1), hdiv (x 2), hdiv (x 3)]
    rw [hvec]; exact hXH
  right_inv y := by
    apply Subtype.ext; rcases y.2 with ⟨hpos, hlt⟩
    set s := y.1 0 ^ 2 + y.1 1 ^ 2 + y.1 2 ^ 2; set r := Real.sqrt s
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
    have hr_sq : r ^ 2 = s := Real.sq_sqrt hpos.le
    have h1r : 0 < 1 - r := sub_pos.mpr (by nlinarith [hr_pos, hr_sq, hlt])
    have hdiv (a : ℝ) : (a / (1 - r)) / (1 + r / (1 - r)) = a := by
      have hden : 1 + r / (1 - r) = 1 / (1 - r) := by field_simp [h1r.ne']; ring
      rw [hden]; field_simp [h1r.ne']
    ext j; dsimp only [stereoProj, stereoProjInv]; rw [hermCoords_hermMatrix]
    fin_cases j
    exacts [hdiv (y.1 0), hdiv (y.1 1), hdiv (y.1 2)]

@[simp, grind =] lemma stereoProjEquiv_apply_coe (p : lightConePos) :
    (stereoProjEquiv p : Fin 3 → ℝ) = stereoProj p.1 := by rfl

private noncomputable def rayDir (X : Matrix (Fin 2) (Fin 2) ℂ) : Fin 3 → ℝ :=
  let x := hermCoords X; ![x 1 / x 0, x 2 / x 0, x 3 / x 0]

private lemma rayDir_mem_unitSphereR3 {X : Matrix (Fin 2) (Fin 2) ℂ}
    (hX : X ∈ lightConePos) : rayDir X ∈ unitSphereR3 := by
  have hXH : hermMatrix (hermCoords X) = X := hermMatrix_hermCoords hX.1
  obtain ⟨hnull, hx0⟩ := hermMatrix_mem_lightConePos_iff.mp (hXH.symm ▸ hX)
  rw [PseudoEuclidean.minkowskiInner_apply] at hnull
  rw [mem_unitSphereR3_iff]; dsimp only [rayDir]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp [hx0.ne']; nlinarith

private lemma rayDir_smul {c : ℝ} (hc : 0 < c) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    rayDir (c • X) = rayDir X := by
  dsimp only [rayDir]; rw [hermCoords_smul]; ext j
  fin_cases j <;> simp [mul_div_mul_left _ _ hc.ne']

private lemma sphereRay_mem_lightConePos {y : Fin 3 → ℝ} (hy : y ∈ unitSphereR3) :
    hermMatrix ![1, y 0, y 1, y 2] ∈ lightConePos := by
  rw [hermMatrix_mem_lightConePos_iff, PseudoEuclidean.minkowskiInner_apply]
  rw [mem_unitSphereR3_iff] at hy; refine ⟨?_, zero_lt_one⟩
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; nlinarith

/-- Bijection between the ideal boundary `IdealBoundary` (`∂^∞ ℚ³₊`) and the Euclidean unit sphere
`unitSphereR3` (`S ⊂ ℝ³`). -/
noncomputable def idealBoundarySphereEquiv : IdealBoundary ≃ unitSphereR3 where
  toFun r := ⟨rayDir r.2.choose, rayDir_mem_unitSphereR3 r.2.choose_spec.1⟩
  invFun y := idealProj ⟨hermMatrix ![1, y.1 0, y.1 1, y.1 2], sphereRay_mem_lightConePos y.2⟩
  left_inv r := by
    apply Subtype.ext
    set p := r.2.choose
    have hp : p ∈ lightConePos := r.2.choose_spec.1
    have hreq : Subtype.val r = lightlikeRay p := r.2.choose_spec.2
    change lightlikeRay (hermMatrix ![1, rayDir p 0, rayDir p 1, rayDir p 2]) = Subtype.val r
    rw [hreq, lightlikeRay_eq_iff]
    have hpH : hermMatrix (hermCoords p) = p := hermMatrix_hermCoords hp.1
    obtain ⟨_, hx0⟩ := hermMatrix_mem_lightConePos_iff.mp (hpH.symm ▸ hp)
    refine ⟨(hermCoords p 0)⁻¹, inv_pos.mpr hx0, ?_⟩
    have hsmul : (hermCoords p 0)⁻¹ • p = hermMatrix ((hermCoords p 0)⁻¹ • hermCoords p) :=
      (congrArg ((hermCoords p 0)⁻¹ • ·) hpH.symm).trans (hermMatrix_smul _ _).symm
    rw [hsmul]; congr 1; ext i
    fin_cases i
    exacts [(inv_mul_cancel₀ hx0.ne').symm, div_eq_inv_mul _ _, div_eq_inv_mul _ _,
      div_eq_inv_mul _ _]
  right_inv y := by
    apply Subtype.ext
    let q : lightConePos := ⟨hermMatrix ![1, y.1 0, y.1 1, y.1 2], sphereRay_mem_lightConePos y.2⟩
    obtain ⟨c, hc, hcq⟩ := lightlikeRay_eq_iff.mp (idealProj q).2.choose_spec.2.symm
    change rayDir (idealProj q).2.choose = y.1
    rw [hcq, rayDir_smul hc]; dsimp only [rayDir, q]; rw [hermCoords_hermMatrix]
    ext j; fin_cases j <;> simp

@[simp, grind =] lemma idealBoundarySphereEquiv_idealProj_coe (p : lightConePos) :
    (idealBoundarySphereEquiv (idealProj p) : Fin 3 → ℝ) =
      ![hermCoords p.1 1 / hermCoords p.1 0, hermCoords p.1 2 / hermCoords p.1 0,
        hermCoords p.1 3 / hermCoords p.1 0] := by
  obtain ⟨c, hc, hcp⟩ := lightlikeRay_eq_iff.mp (idealProj p).2.choose_spec.2.symm
  change rayDir (idealProj p).2.choose = _; rw [hcp, rayDir_smul hc]; rfl

end IdealBoundaryAndBall

/-! ### 5. Punctured Light Cone $\mathring{\mathbb{Q}}^3_+$, Half-Space Model, and Graphs -/

section HalfSpaceModel

/-- Standard north-ray generator `E₁₁ = [[1, 0], [0, 0]]` corresponding to `(1/2, 0, 0, 1/2)`. -/
def northRayMatrix : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 0], ![0, 0]]
lemma northRayMatrix_def : northRayMatrix = Matrix.of ![![1, 0], ![0, 0]] := by rfl
@[simp, grind =] lemma northRayMatrix_zero_zero : northRayMatrix 0 0 = 1 := by rfl
@[simp, grind =] lemma northRayMatrix_zero_one : northRayMatrix 0 1 = 0 := by rfl
@[simp, grind =] lemma northRayMatrix_one_zero : northRayMatrix 1 0 = 0 := by rfl
@[simp, grind =] lemma northRayMatrix_one_one : northRayMatrix 1 1 = 0 := by rfl

/-- `northRayMatrix` lies in the positive light cone `lightConePos`. -/
theorem northRayMatrix_mem_lightConePos : northRayMatrix ∈ lightConePos :=
  ⟨Matrix.IsHermitian.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp,
    by simp [hermInner_def, hermInnerC_eq_entries], by simp [Matrix.trace_fin_two]⟩

/-- Punctured positive light cone
`ℚ̊³₊ = {X ∈ ℚ³₊ | ¬(x₀ - x₃ = 0 ∧ x₁ = 0 ∧ x₂ = 0)}` obtained by removing the north lightlike
ray. -/
def puncturedLightConePos : Set (Matrix (Fin 2) (Fin 2) ℂ) :=
  { X ∈ lightConePos | ¬(hermCoords X 0 - hermCoords X 3 = 0 ∧ hermCoords X 1 = 0 ∧
      hermCoords X 2 = 0) }
lemma puncturedLightConePos_def : puncturedLightConePos =
    { X ∈ lightConePos | ¬(hermCoords X 0 - hermCoords X 3 = 0 ∧ hermCoords X 1 = 0 ∧
        hermCoords X 2 = 0) } := by rfl

/-- A matrix `X` lies in `puncturedLightConePos` iff `X ∈ lightConePos` and `0 < (X 1 1).re`. -/
@[simp, grind =] theorem mem_puncturedLightConePos_iff {X : Matrix (Fin 2) (Fin 2) ℂ} :
    X ∈ puncturedLightConePos ↔ X ∈ lightConePos ∧ 0 < (X 1 1).re := by
  have h11 : (X 1 1).re = hermCoords X 0 - hermCoords X 3 := by simp; ring
  constructor
  · rintro ⟨hX, hnot⟩
    have hdiag := (nonneg_re_diag_of_mem_lightConePos hX).2
    have hXH : hermMatrix (hermCoords X) = X := hermMatrix_hermCoords hX.1
    obtain ⟨hnull, _⟩ := hermMatrix_mem_lightConePos_iff.mp (hXH.symm ▸ hX)
    rw [PseudoEuclidean.minkowskiInner_apply] at hnull
    refine ⟨hX, lt_of_le_of_ne hdiag fun h0 ↦ hnot ?_⟩
    have hdiff : hermCoords X 0 - hermCoords X 3 = 0 := by linarith
    have hsq : hermCoords X 1 ^ 2 + hermCoords X 2 ^ 2 = 0 := by nlinarith
    exact ⟨hdiff, by nlinarith [sq_nonneg (hermCoords X 1), sq_nonneg (hermCoords X 2)],
      by nlinarith [sq_nonneg (hermCoords X 1), sq_nonneg (hermCoords X 2)]⟩
  · rintro ⟨hX, h11_pos⟩; refine ⟨hX, fun ⟨hdiff, _, _⟩ ↦ by linarith⟩

/-- The complement of `puncturedLightConePos` inside `lightConePos` is precisely the positive
lightlike ray generated by `northRayMatrix`. -/
theorem lightConePos_diff_puncturedLightConePos :
    lightConePos \ puncturedLightConePos = lightlikeRay northRayMatrix := by
  ext X
  simp only [Set.mem_sdiff, mem_puncturedLightConePos_iff, not_and, not_lt, mem_lightlikeRay_iff]
  constructor
  · rintro ⟨hX, hle⟩
    have h11_re : (X 1 1).re = 0 := le_antisymm (hle hX) (nonneg_re_diag_of_mem_lightConePos hX).2
    have htr := hX.2.2; simp only [Matrix.trace_fin_two, Complex.add_re, h11_re, add_zero] at htr
    have hdet0 : X.det = 0 := by
      have h1 := hermInnerC_of_isHermitian hX.1 hX.1
      rw [hX.2.1, Complex.ofReal_zero, hermInnerC_self, neg_eq_zero] at h1; exact h1
    have hX11 : X 1 1 = 0 := by rw [← isHermitian_diag_eq hX.1 1, h11_re, Complex.ofReal_zero]
    have h10 := isHermitian_one_zero_eq hX.1
    have hX01 : X 0 1 = 0 := by
      rw [Matrix.det_fin_two, hX11, mul_zero, zero_sub, neg_eq_zero, h10, mul_eq_zero,
        star_eq_zero, or_self] at hdet0
      exact hdet0
    refine ⟨(X 0 0).re, htr, ext_fin2_matrix ?_ (by simp [hX01]) (by simp [h10, hX01])
      (by simp [hX11])⟩
    rw [← isHermitian_diag_eq hX.1 0]; simp [Complex.real_smul]
  · rintro ⟨c, hc, rfl⟩
    exact ⟨smul_mem_lightConePos hc northRayMatrix_mem_lightConePos, fun _ ↦ by simp⟩

/-- Unscaled horosphere base matrix `[[‖z‖², z], [conj z, 1]]` at height `t = 1`. -/
noncomputable def halfSpaceBase (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![((‖z‖ ^ 2 : ℝ) : ℂ), z], ![star z, 1]]
lemma halfSpaceBase_def (z : ℂ) :
    halfSpaceBase z = Matrix.of ![![((‖z‖ ^ 2 : ℝ) : ℂ), z], ![star z, 1]] := by rfl
@[simp, grind =] lemma halfSpaceBase_zero_zero (z : ℂ) :
    halfSpaceBase z 0 0 = ((‖z‖ ^ 2 : ℝ) : ℂ) := by rfl
@[simp, grind =] lemma halfSpaceBase_zero_one (z : ℂ) : halfSpaceBase z 0 1 = z := by rfl
@[simp, grind =] lemma halfSpaceBase_one_zero (z : ℂ) : halfSpaceBase z 1 0 = star z := by rfl
@[simp, grind =] lemma halfSpaceBase_one_one (z : ℂ) : halfSpaceBase z 1 1 = 1 := by rfl

/-- Complex half-space chart `Φ(z, t) = t⁻¹ • halfSpaceBase z`. -/
noncomputable def halfSpaceMapC (z : ℂ) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (t⁻¹ : ℝ) • halfSpaceBase z
lemma halfSpaceMapC_def (z : ℂ) (t : ℝ) : halfSpaceMapC z t = (t⁻¹ : ℝ) • halfSpaceBase z := by rfl

/-- Real upper half-space chart `Φ(u, v, t) = halfSpaceMapC (u + i v) t` on `ℝ × ℝ × ℝ⁺`. -/
noncomputable def halfSpaceMap (u v t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  halfSpaceMapC ((u : ℂ) + Complex.I * (v : ℂ)) t
lemma halfSpaceMap_def (u v t : ℝ) :
    halfSpaceMap u v t = halfSpaceMapC ((u : ℂ) + Complex.I * (v : ℂ)) t := by rfl

private lemma halfSpaceBase_mem_lightConePos (z : ℂ) : halfSpaceBase z ∈ lightConePos := by
  refine ⟨Matrix.IsHermitian.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp, ?_, ?_⟩
  · rw [hermInner_def, hermInnerC_self, Matrix.det_fin_two]
    simp [Complex.mul_conj, Complex.sq_norm]
  · simp only [Matrix.trace_fin_two, halfSpaceBase_zero_zero, halfSpaceBase_one_one,
      Complex.add_re, Complex.ofReal_re, Complex.one_re]; positivity

private lemma halfSpaceMapC_mem_puncturedLightConePos {z : ℂ} {t : ℝ} (ht : 0 < t) :
    halfSpaceMapC z t ∈ puncturedLightConePos := by
  rw [mem_puncturedLightConePos_iff, halfSpaceMapC_def]
  refine ⟨smul_mem_lightConePos (inv_pos.mpr ht) (halfSpaceBase_mem_lightConePos z), ?_⟩
  simp [Complex.real_smul, ht]

private lemma halfSpaceMap_mem_puncturedLightConePos {u v t : ℝ} (ht : 0 < t) :
    halfSpaceMap u v t ∈ puncturedLightConePos := halfSpaceMapC_mem_puncturedLightConePos ht

/-- Bijection between the upper half-space `ℝ × ℝ × {t : ℝ // 0 < t}` and the punctured light cone
`puncturedLightConePos` (`ℚ̊³₊`) induced by `halfSpaceMap`. -/
noncomputable def halfSpaceEquiv :
    (ℝ × ℝ × { t : ℝ // 0 < t }) ≃ puncturedLightConePos where
  toFun p := ⟨halfSpaceMap p.1 p.2.1 p.2.2.1, halfSpaceMap_mem_puncturedLightConePos p.2.2.2⟩
  invFun X :=
    let h := mem_puncturedLightConePos_iff.mp X.2
    ((X.1 0 1).re / (X.1 1 1).re, (X.1 0 1).im / (X.1 1 1).re,
      ⟨((X.1 1 1).re)⁻¹, inv_pos.mpr h.2⟩)
  left_inv p := by
    rcases p with ⟨u, v, ⟨t, ht⟩⟩
    have hre11 : (halfSpaceMap u v t 1 1).re = t⁻¹ := by
      simp [halfSpaceMap_def, halfSpaceMapC_def, Complex.real_smul]
    have hre01 : (halfSpaceMap u v t 0 1).re = t⁻¹ * u := by
      simp [halfSpaceMap_def, halfSpaceMapC_def, Complex.real_smul]
    have him01 : (halfSpaceMap u v t 0 1).im = t⁻¹ * v := by
      simp [halfSpaceMap_def, halfSpaceMapC_def, Complex.real_smul]
    ext <;> dsimp only
    · rw [hre01, hre11]; field_simp [ht.ne']
    · rw [him01, hre11]; field_simp [ht.ne']
    · rw [hre11, inv_inv]
  right_inv X := by
    apply Subtype.ext; obtain ⟨hX, h11_pos⟩ := mem_puncturedLightConePos_iff.mp X.2
    have hdet0 : X.1.det = 0 := by
      have h1 := hermInnerC_of_isHermitian hX.1 hX.1
      rw [hX.2.1, Complex.ofReal_zero, hermInnerC_self, neg_eq_zero] at h1; exact h1
    have h00 := isHermitian_diag_eq hX.1 0; have h11 := isHermitian_diag_eq hX.1 1
    have h10 := isHermitian_one_zero_eq hX.1
    set a := (X.1 1 1).re; have ha : a ≠ 0 := h11_pos.ne'
    set z0 : ℂ := ((X.1 0 1).re / a : ℂ) + Complex.I * ((X.1 0 1).im / a : ℂ)
    have hz0 : z0 = (a⁻¹ : ℝ) • X.1 0 1 := by
      apply Complex.ext <;> simp [z0, Complex.real_smul, div_eq_inv_mul]
    have hnorm : ‖z0‖ ^ 2 = ((X.1 0 1).re ^ 2 + (X.1 0 1).im ^ 2) / a ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have hre : z0.re = (X.1 0 1).re / a := by simp [z0]
      have him : z0.im = (X.1 0 1).im / a := by simp [z0]
      rw [hre, him]; ring
    have hX00_re : (X.1 0 0).re * a = (X.1 0 1).re ^ 2 + (X.1 0 1).im ^ 2 := by
      rw [Matrix.det_fin_two, ← h00, ← h11, h10, Complex.star_def, Complex.mul_conj,
        Complex.normSq_apply] at hdet0
      have hre := congrArg Complex.re hdet0
      simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        sub_zero, Complex.zero_re] at hre; linarith
    change halfSpaceMap ((X.1 0 1).re / a) ((X.1 0 1).im / a) a⁻¹ = X.1
    rw [halfSpaceMap_def, halfSpaceMapC_def, inv_inv]
    have hz_eq : (((X.1 0 1).re / a : ℝ) : ℂ) + Complex.I * (((X.1 0 1).im / a : ℝ) : ℂ) = z0 := by
      simp [z0]
    rw [hz_eq]
    refine ext_fin2_matrix ?_ ?_ ?_ ?_
    · rw [Matrix.smul_apply, halfSpaceBase_zero_zero, hnorm, ← h00]
      refine Complex.ext ?_ (by simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, zero_mul, add_zero])
      simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero]
      field_simp [ha]; linarith [hX00_re]
    · rw [Matrix.smul_apply, halfSpaceBase_zero_one, hz0, smul_smul, mul_inv_cancel₀ ha, one_smul]
    · rw [Matrix.smul_apply, halfSpaceBase_one_zero, hz0, h10, star_smul, star_trivial,
        smul_smul, mul_inv_cancel₀ ha, one_smul]
    · rw [Matrix.smul_apply, halfSpaceBase_one_one, Complex.real_smul, mul_one]; exact h11

@[simp, grind =] lemma halfSpaceEquiv_apply_coe (p : ℝ × ℝ × { t : ℝ // 0 < t }) :
    (halfSpaceEquiv p : Matrix (Fin 2) (Fin 2) ℂ) = halfSpaceMap p.1 p.2.1 p.2.2.1 := by rfl

private lemma deriv_matrix_of_entries {M : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {M' : Matrix (Fin 2) (Fin 2) ℂ} {s : ℝ}
    (h00 : HasDerivAt (fun r ↦ M r 0 0) (M' 0 0) s)
    (h01 : HasDerivAt (fun r ↦ M r 0 1) (M' 0 1) s)
    (h10 : HasDerivAt (fun r ↦ M r 1 0) (M' 1 0) s)
    (h11 : HasDerivAt (fun r ↦ M r 1 1) (M' 1 1) s) : deriv M s = M' := by
  have hpi : HasFDerivAt M (ContinuousLinearMap.toSpanSingleton ℝ M') s :=
    (hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ by
      fin_cases i <;> fin_cases j <;> assumption).hasFDerivAt
  change fderiv ℝ M s 1 = M'
  rw [hpi.fderiv]; simp

/-- Pullback of the ambient Lorentzian metric `hermInner` along `halfSpaceMap` is the degenerate
conformal metric `(u'² + v'²) / t²`. -/
theorem halfSpaceMetric_pullback {u v t : ℝ → ℝ} {s : ℝ}
    (hu : DifferentiableAt ℝ u s) (hv : DifferentiableAt ℝ v s) (ht : DifferentiableAt ℝ t s)
    (hts : 0 < t s) :
    hermInner (deriv (fun r ↦ halfSpaceMap (u r) (v r) (t r)) s)
        (deriv (fun r ↦ halfSpaceMap (u r) (v r) (t r)) s) =
      ((deriv u s) ^ 2 + (deriv v s) ^ 2) / (t s) ^ 2 := by
  set u' := deriv u s; set v' := deriv v s; set t' := deriv t s
  have hu' : HasDerivAt u u' s := hu.hasDerivAt
  have hv' : HasDerivAt v v' s := hv.hasDerivAt
  have ht_inv : HasDerivAt (fun r ↦ (t r)⁻¹) (-t' / (t s) ^ 2) s := ht.hasDerivAt.inv hts.ne'
  have hnorm_eq : ∀ r, ‖(u r : ℂ) + Complex.I * (v r : ℂ)‖ ^ 2 = u r ^ 2 + v r ^ 2 := fun r ↦ by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hre : ((u r : ℂ) + Complex.I * (v r : ℂ)).re = u r := by simp
    have him : ((u r : ℂ) + Complex.I * (v r : ℂ)).im = v r := by simp
    rw [hre, him]; ring
  let M' : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of
      ![![(((-t' / (t s) ^ 2) * (u s ^ 2 + v s ^ 2) +
            (t s)⁻¹ * (2 * u s * u' + 2 * v s * v') : ℝ) : ℂ),
          ((-t' / (t s) ^ 2) * u s + (t s)⁻¹ * u' : ℝ) +
            Complex.I * ((-t' / (t s) ^ 2) * v s + (t s)⁻¹ * v' : ℝ)],
        ![((-t' / (t s) ^ 2) * u s + (t s)⁻¹ * u' : ℝ) -
            Complex.I * ((-t' / (t s) ^ 2) * v s + (t s)⁻¹ * v' : ℝ),
          ((-t' / (t s) ^ 2 : ℝ) : ℂ)]]
  have hre : HasDerivAt (fun r ↦ (t r)⁻¹ * u r) ((-t' / (t s) ^ 2) * u s + (t s)⁻¹ * u') s :=
    ht_inv.mul hu'
  have him : HasDerivAt (fun r ↦ (t r)⁻¹ * v r) ((-t' / (t s) ^ 2) * v s + (t s)⁻¹ * v') s :=
    ht_inv.mul hv'
  have hderiv_eq : deriv (fun r ↦ halfSpaceMap (u r) (v r) (t r)) s = M' := by
    refine deriv_matrix_of_entries ?_ ?_ ?_ ?_
    · have hsq : HasDerivAt (fun r ↦ u r ^ 2 + v r ^ 2) (2 * u s * u' + 2 * v s * v') s :=
        ((hu'.pow 2).add (hv'.pow 2)).congr_deriv (by ring)
      have hfun : (fun r ↦ halfSpaceMap (u r) (v r) (t r) 0 0) =
          fun r ↦ (((t r)⁻¹ * (u r ^ 2 + v r ^ 2) : ℝ) : ℂ) := by
        ext r; simp [halfSpaceMap_def, halfSpaceMapC_def, hnorm_eq, Complex.real_smul]; ring
      rw [hfun]; exact (ht_inv.mul hsq).ofReal_comp
    · have hfun : (fun r ↦ halfSpaceMap (u r) (v r) (t r) 0 1) =
          fun r ↦ (((t r)⁻¹ * u r : ℝ) : ℂ) + Complex.I * (((t r)⁻¹ * v r : ℝ) : ℂ) := by
        ext r; simp [halfSpaceMap_def, halfSpaceMapC_def, Complex.real_smul]; ring
      rw [hfun]; exact hre.ofReal_comp.add (him.ofReal_comp.const_mul Complex.I)
    · have hfun : (fun r ↦ halfSpaceMap (u r) (v r) (t r) 1 0) =
          fun r ↦ (((t r)⁻¹ * u r : ℝ) : ℂ) - Complex.I * (((t r)⁻¹ * v r : ℝ) : ℂ) := by
        ext r; simp [halfSpaceMap_def, halfSpaceMapC_def, Complex.real_smul]; ring
      rw [hfun]; exact hre.ofReal_comp.sub (him.ofReal_comp.const_mul Complex.I)
    · have hfun : (fun r ↦ halfSpaceMap (u r) (v r) (t r) 1 1) =
          fun r ↦ (((t r)⁻¹ : ℝ) : ℂ) := by
        ext r; simp [halfSpaceMap_def, halfSpaceMapC_def, Complex.real_smul]
      rw [hfun]; exact ht_inv.ofReal_comp
  rw [hderiv_eq, hermInner_def, hermInnerC_self, Matrix.det_fin_two]
  dsimp only [M']
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.neg_re,
    Complex.sub_re, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.sub_im,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  field_simp [hts.ne']; ring

/-- Under `stereoProj`, the punctured light cone `puncturedLightConePos` maps onto the punctured
ball `B` minus the open northern radius `{(0, 0, z) | 0 < z < 1}`. -/
theorem stereoProj_image_puncturedLightConePos :
    stereoProj '' puncturedLightConePos =
      puncturedBall \ { y : Fin 3 → ℝ | ∃ z : ℝ, 0 < z ∧ z < 1 ∧ y = ![0, 0, z] } := by
  have himg_all : stereoProj '' lightConePos = puncturedBall := by
    ext y; refine ⟨?_, fun hy ↦ ?_⟩
    · rintro ⟨_, hX, rfl⟩; exact stereoProj_mem_puncturedBall hX
    · refine ⟨(stereoProjEquiv.symm ⟨y, hy⟩).1, (stereoProjEquiv.symm ⟨y, hy⟩).2, ?_⟩
      exact (stereoProjEquiv_apply_coe (stereoProjEquiv.symm ⟨y, hy⟩)).symm.trans
        (congrArg Subtype.val (stereoProjEquiv.apply_symm_apply ⟨y, hy⟩))
  have hinj : Set.InjOn stereoProj lightConePos := fun X hX Y hY hXY ↦
    congrArg Subtype.val (stereoProjEquiv.injective (Subtype.ext hXY :
      stereoProjEquiv ⟨X, hX⟩ = stereoProjEquiv ⟨Y, hY⟩))
  have hray_img : stereoProj '' (lightlikeRay northRayMatrix) =
      { y : Fin 3 → ℝ | ∃ z : ℝ, 0 < z ∧ z < 1 ∧ y = ![0, 0, z] } := by
    ext y; simp only [Set.mem_image, mem_lightlikeRay_iff, Set.mem_ofPred_eq]; constructor
    · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩
      have hcoords : hermCoords (c • northRayMatrix) = ![c / 2, 0, 0, c / 2] := by
        ext i; fin_cases i <;> simp
      have h1c : 0 < 1 + c / 2 := by linarith
      refine ⟨(c / 2) / (1 + c / 2), div_pos (by linarith) h1c,
        (div_lt_one h1c).mpr (by linarith), ?_⟩
      ext j; rw [stereoProj_def, hcoords]; fin_cases j <;> simp
    · rintro ⟨z, hz0, hz1, rfl⟩
      have h1z : 0 < 1 - z := sub_pos.mpr hz1
      let c := 2 * z / (1 - z)
      have hc : 0 < c := div_pos (by linarith) h1z
      have hcoords : hermCoords (c • northRayMatrix) = ![c / 2, 0, 0, c / 2] := by
        ext i; fin_cases i <;> simp
      refine ⟨c • northRayMatrix, ⟨c, hc, rfl⟩, ?_⟩
      ext j; rw [stereoProj_def, hcoords]; fin_cases j
      exacts [by simp, by simp, by simp [c]; field_simp [h1z.ne']; ring]
  have himg_diff : stereoProj '' puncturedLightConePos =
      stereoProj '' lightConePos \ stereoProj '' (lightConePos \ puncturedLightConePos) := by
    ext y; simp only [Set.mem_image, Set.mem_sdiff]; constructor
    · rintro ⟨X, hXp, rfl⟩
      exact ⟨⟨X, hXp.1, rfl⟩, fun ⟨Y, ⟨hYl, hYnp⟩, hYX⟩ ↦ hYnp (hinj hYl hXp.1 hYX ▸ hXp)⟩
    · rintro ⟨⟨X, hXl, rfl⟩, hnot⟩
      exact ⟨X, by by_contra hXp; exact hnot ⟨X, ⟨hXl, hXp⟩, rfl⟩, rfl⟩
  rw [himg_diff, himg_all, lightConePos_diff_puncturedLightConePos, hray_img]

/-- Horosphere graph immersion `X(z) = halfSpaceMapC z (τ z)` associated to a height function
`τ : ℂ → ℝ`. -/
noncomputable def horosphereGraph (τ : ℂ → ℝ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  halfSpaceMapC z (τ z)
lemma horosphereGraph_def (τ : ℂ → ℝ) (z : ℂ) : horosphereGraph τ z = halfSpaceMapC z (τ z) := by
  rfl
@[simp, grind =] lemma horosphereGraph_apply (τ : ℂ → ℝ) (z : ℂ) :
    horosphereGraph τ z = ((τ z)⁻¹ : ℝ) • halfSpaceBase z := by rfl

/-- Regularity and positivity predicate for a `C²` horosphere graph height function `τ` over an
open domain `U ⊆ ℂ`. -/
def IsHorosphereGraphOn (τ : ℂ → ℝ) (U : Set ℂ) : Prop :=
  IsOpen U ∧ ContDiffOn ℝ 2 τ U ∧ ∀ z ∈ U, 0 < τ z
lemma isHorosphereGraphOn_def (τ : ℂ → ℝ) (U : Set ℂ) :
    IsHorosphereGraphOn τ U = (IsOpen U ∧ ContDiffOn ℝ 2 τ U ∧ ∀ z ∈ U, 0 < τ z) := by rfl
@[simp, grind =] lemma isHorosphereGraphOn_iff {τ : ℂ → ℝ} {U : Set ℂ} :
    IsHorosphereGraphOn τ U ↔ IsOpen U ∧ ContDiffOn ℝ 2 τ U ∧ ∀ z ∈ U, 0 < τ z := by rfl

/-- Regularity and positivity predicate for an entire `C²` horosphere graph height function
`τ : ℂ → ℝ`. -/
def IsEntireHorosphereGraph (τ : ℂ → ℝ) : Prop := ContDiff ℝ 2 τ ∧ ∀ z : ℂ, 0 < τ z
lemma isEntireHorosphereGraph_def (τ : ℂ → ℝ) :
    IsEntireHorosphereGraph τ = (ContDiff ℝ 2 τ ∧ ∀ z : ℂ, 0 < τ z) := by rfl
@[simp, grind =] lemma isEntireHorosphereGraph_iff {τ : ℂ → ℝ} :
    IsEntireHorosphereGraph τ ↔ ContDiff ℝ 2 τ ∧ ∀ z : ℂ, 0 < τ z := by rfl

/-- An entire horosphere graph is equivalently a horosphere graph over `Set.univ`. -/
theorem isEntireHorosphereGraph_iff_univ {τ : ℂ → ℝ} :
    IsEntireHorosphereGraph τ ↔ IsHorosphereGraphOn τ Set.univ := by
  simp [isEntireHorosphereGraph_iff, isHorosphereGraphOn_iff, isOpen_univ, contDiffOn_univ]

end HalfSpaceModel

/-! ### 6. Hyperplane Sections: Spheres, Horospheres, and Hyperspheres -/

section HyperplaneSections

/-- Affine hyperplane `{X ∈ Herm(2, ℂ) | ⟨X, n⟩ = k}` in the Hermitian model of `𝕃⁴`. -/
def lorentzHyperplane (n : Matrix (Fin 2) (Fin 2) ℂ) (k : ℝ) : Set (Matrix (Fin 2) (Fin 2) ℂ) :=
  { X | X.IsHermitian ∧ hermInner X n = k }
lemma lorentzHyperplane_def (n : Matrix (Fin 2) (Fin 2) ℂ) (k : ℝ) :
    lorentzHyperplane n k = { X | X.IsHermitian ∧ hermInner X n = k } := by rfl
@[simp, grind =] lemma mem_lorentzHyperplane_iff {X n : Matrix (Fin 2) (Fin 2) ℂ} {k : ℝ} :
    X ∈ lorentzHyperplane n k ↔ X.IsHermitian ∧ hermInner X n = k := by rfl

/-- A subset `S ⊆ ℚ³₊` is a sphere of `ℚ³₊` if it is a nonempty intersection of `ℚ³₊` with a
spacelike affine hyperplane (`⟨n, n⟩ < 0`, `k ≠ 0`) not passing through the origin. -/
def IsLightConeSphere (S : Set (Matrix (Fin 2) (Fin 2) ℂ)) : Prop :=
  S.Nonempty ∧ ∃ (n : Matrix (Fin 2) (Fin 2) ℂ) (k : ℝ),
    n.IsHermitian ∧ hermInner n n < 0 ∧ k ≠ 0 ∧ S = lorentzHyperplane n k ∩ lightConePos
lemma isLightConeSphere_def (S : Set (Matrix (Fin 2) (Fin 2) ℂ)) :
    IsLightConeSphere S = (S.Nonempty ∧ ∃ (n : Matrix (Fin 2) (Fin 2) ℂ) (k : ℝ),
      n.IsHermitian ∧ hermInner n n < 0 ∧ k ≠ 0 ∧ S = lorentzHyperplane n k ∩ lightConePos) := by
  rfl
@[simp, grind =] lemma isLightConeSphere_iff {S : Set (Matrix (Fin 2) (Fin 2) ℂ)} :
    IsLightConeSphere S ↔ S.Nonempty ∧ ∃ (n : Matrix (Fin 2) (Fin 2) ℂ) (k : ℝ),
      n.IsHermitian ∧ hermInner n n < 0 ∧ k ≠ 0 ∧ S = lorentzHyperplane n k ∩ lightConePos := by
  rfl

/-- A subset `S ⊆ ℚ³₊` is a horosphere of `ℚ³₊` if it is a nonempty intersection of `ℚ³₊` with a
lightlike affine hyperplane (`n ≠ 0`, `⟨n, n⟩ = 0`, `k ≠ 0`) not passing through the origin. -/
def IsLightConeHorosphere (S : Set (Matrix (Fin 2) (Fin 2) ℂ)) : Prop :=
  S.Nonempty ∧ ∃ (n : Matrix (Fin 2) (Fin 2) ℂ) (k : ℝ),
    n.IsHermitian ∧ n ≠ 0 ∧ hermInner n n = 0 ∧ k ≠ 0 ∧ S = lorentzHyperplane n k ∩ lightConePos
lemma isLightConeHorosphere_def (S : Set (Matrix (Fin 2) (Fin 2) ℂ)) :
    IsLightConeHorosphere S = (S.Nonempty ∧ ∃ (n : Matrix (Fin 2) (Fin 2) ℂ) (k : ℝ),
      n.IsHermitian ∧ n ≠ 0 ∧ hermInner n n = 0 ∧ k ≠ 0 ∧
        S = lorentzHyperplane n k ∩ lightConePos) := by rfl
@[simp, grind =] lemma isLightConeHorosphere_iff {S : Set (Matrix (Fin 2) (Fin 2) ℂ)} :
    IsLightConeHorosphere S ↔ S.Nonempty ∧ ∃ (n : Matrix (Fin 2) (Fin 2) ℂ) (k : ℝ),
      n.IsHermitian ∧ n ≠ 0 ∧ hermInner n n = 0 ∧ k ≠ 0 ∧
        S = lorentzHyperplane n k ∩ lightConePos := by rfl

/-- A subset `S ⊆ ℚ³₊` is a hypersphere of `ℚ³₊` if it is a nonempty intersection of `ℚ³₊` with a
timelike affine hyperplane (`0 < ⟨n, n⟩`, `k ≠ 0`) not passing through the origin. -/
def IsLightConeHypersphere (S : Set (Matrix (Fin 2) (Fin 2) ℂ)) : Prop :=
  S.Nonempty ∧ ∃ (n : Matrix (Fin 2) (Fin 2) ℂ) (k : ℝ),
    n.IsHermitian ∧ 0 < hermInner n n ∧ k ≠ 0 ∧ S = lorentzHyperplane n k ∩ lightConePos
lemma isLightConeHypersphere_def (S : Set (Matrix (Fin 2) (Fin 2) ℂ)) :
    IsLightConeHypersphere S = (S.Nonempty ∧ ∃ (n : Matrix (Fin 2) (Fin 2) ℂ) (k : ℝ),
      n.IsHermitian ∧ 0 < hermInner n n ∧ k ≠ 0 ∧ S = lorentzHyperplane n k ∩ lightConePos) := by
  rfl
@[simp, grind =] lemma isLightConeHypersphere_iff {S : Set (Matrix (Fin 2) (Fin 2) ℂ)} :
    IsLightConeHypersphere S ↔ S.Nonempty ∧ ∃ (n : Matrix (Fin 2) (Fin 2) ℂ) (k : ℝ),
      n.IsHermitian ∧ 0 < hermInner n n ∧ k ≠ 0 ∧ S = lorentzHyperplane n k ∩ lightConePos := by
  rfl

/-- Standard horosphere `Π₁ ∩ ℚ³₊ = {X ∈ ℚ³₊ | Re(X₁₁) = 1}` (`x₀ - x₃ = 1`). -/
def standardHorosphere : Set (Matrix (Fin 2) (Fin 2) ℂ) := { X ∈ lightConePos | (X 1 1).re = 1 }
lemma standardHorosphere_def :
    standardHorosphere = { X ∈ lightConePos | (X 1 1).re = 1 } := by rfl
@[simp, grind =] lemma mem_standardHorosphere_iff {X : Matrix (Fin 2) (Fin 2) ℂ} :
    X ∈ standardHorosphere ↔ X ∈ lightConePos ∧ (X 1 1).re = 1 := by rfl

/-- Parallel horosphere `Π_t ∩ ℚ³₊ = {X ∈ ℚ³₊ | Re(X₁₁) = 1 / t}` (`x₀ - x₃ = 1 / t`). -/
def parallelHorosphere (t : ℝ) : Set (Matrix (Fin 2) (Fin 2) ℂ) :=
  { X ∈ lightConePos | (X 1 1).re = 1 / t }
lemma parallelHorosphere_def (t : ℝ) :
    parallelHorosphere t = { X ∈ lightConePos | (X 1 1).re = 1 / t } := by rfl
@[simp, grind =] lemma mem_parallelHorosphere_iff {X : Matrix (Fin 2) (Fin 2) ℂ} {t : ℝ} :
    X ∈ parallelHorosphere t ↔ X ∈ lightConePos ∧ (X 1 1).re = 1 / t := by rfl
@[simp, grind =] lemma parallelHorosphere_one : parallelHorosphere 1 = standardHorosphere := by
  ext X; simp

/-- For every `0 < t`, `parallelHorosphere t` is a horosphere of `ℚ³₊`. -/
theorem isLightConeHorosphere_parallelHorosphere {t : ℝ} (ht : 0 < t) :
    IsLightConeHorosphere (parallelHorosphere t) := by
  have hne : (parallelHorosphere t).Nonempty :=
    ⟨halfSpaceMapC 0 t, (halfSpaceMapC_mem_puncturedLightConePos ht).1,
      by simp [halfSpaceMapC_def, Complex.real_smul, one_div]⟩
  refine ⟨hne, (-2 : ℝ) • northRayMatrix, 1 / t,
    northRayMatrix_mem_lightConePos.1.smul (IsSelfAdjoint.all (-2 : ℝ)), ?_, ?_,
    one_div_ne_zero ht.ne', ?_⟩
  · intro h0
    have h00 := congrArg Complex.re (congrFun (congrFun h0 0) 0)
    simp [Complex.real_smul] at h00
  · rw [hermInner_smul_left, hermInner_smul_right, northRayMatrix_mem_lightConePos.2.1,
      mul_zero, mul_zero]
  · ext X
    simp only [mem_parallelHorosphere_iff, Set.mem_inter_iff, mem_lorentzHyperplane_iff]
    have hpair : hermInner X ((-2 : ℝ) • northRayMatrix) = (X 1 1).re := by
      rw [hermInner_smul_right, hermInner_def, hermInnerC_eq_entries]
      simp [northRayMatrix_zero_zero, northRayMatrix_zero_one, northRayMatrix_one_zero,
        northRayMatrix_one_one]
    rw [hpair]
    exact ⟨fun ⟨hX, h11⟩ ↦ ⟨⟨hX.1, h11⟩, hX⟩, fun ⟨⟨_, h11⟩, hX⟩ ↦ ⟨hX, h11⟩⟩

/-- The standard horosphere `standardHorosphere` is a horosphere of `ℚ³₊`. -/
theorem isLightConeHorosphere_standardHorosphere : IsLightConeHorosphere standardHorosphere :=
  parallelHorosphere_one ▸ isLightConeHorosphere_parallelHorosphere zero_lt_one

/-- For any positive constant `0 < t₀`, the range of the constant-height horosphere graph
`z ↦ horosphereGraph (fun _ ↦ t₀) z` equals `parallelHorosphere t₀`. -/
theorem range_horosphereGraph_const {t₀ : ℝ} (ht₀ : 0 < t₀) :
    Set.range (horosphereGraph (fun _ ↦ t₀)) = parallelHorosphere t₀ := by
  ext X; simp only [Set.mem_range, horosphereGraph_def, mem_parallelHorosphere_iff]; constructor
  · rintro ⟨z, rfl⟩
    exact ⟨(halfSpaceMapC_mem_puncturedLightConePos ht₀).1,
      by simp [halfSpaceMapC_def, Complex.real_smul, one_div]⟩
  · rintro ⟨hX, h11⟩
    have hpunc : X ∈ puncturedLightConePos :=
      mem_puncturedLightConePos_iff.mpr ⟨hX, h11 ▸ one_div_pos.mpr ht₀⟩
    let p := halfSpaceEquiv.symm ⟨X, hpunc⟩
    have hp : halfSpaceMap p.1 p.2.1 p.2.2.1 = X :=
      (halfSpaceEquiv_apply_coe p).symm.trans
        (congrArg Subtype.val (halfSpaceEquiv.apply_symm_apply ⟨X, hpunc⟩))
    have ht_eq : p.2.2.1 = t₀ := by
      have hre : (halfSpaceMap p.1 p.2.1 p.2.2.1 1 1).re = (p.2.2.1)⁻¹ := by
        simp [halfSpaceMap_def, halfSpaceMapC_def, Complex.real_smul]
      rw [hp, h11, one_div] at hre
      exact inv_injective hre.symm
    exact ⟨(p.1 : ℂ) + Complex.I * (p.2.1 : ℂ), by rw [← ht_eq, ← halfSpaceMap_def, hp]⟩

end HyperplaneSections

end Papers.arxiv_2603_17727
