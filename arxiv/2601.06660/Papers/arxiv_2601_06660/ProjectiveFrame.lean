module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonid Bedratyuk, "Relative Invariants from
   Moving Frames on an Extended Manifold", arXiv:2601.06660, https://arxiv.org/abs/2601.06660.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
public import Mathlib.LinearAlgebra.Pi

/-!
# Planar Projective Moving Frame and Fundamental Joint Absolute Invariants

This file formalizes Section 3.1 and the first half of Section 3.2 (lines 979–1077) of
Leonid Bedratyuk, *Relative Invariants from Moving Frames on an Extended Manifold*
(`arXiv:2601.06660`).

## Main declarations

* `projDenom`, `projActMat`, `projActPGL`, `diagProjActMat`, `diagProjActPGL`: the planar
  projective action of `GL (Fin 3) ℝ` and `PGL(Fin 3, ℝ)` on `ℝ × ℝ` and `Fin n → ℝ × ℝ`.
* `projActFDeriv`: the explicit Fréchet derivative of `projActMat g` at `p : ℝ × ℝ`.
* `singleJacobian`, `totalJacobian`, `singleJacobianPGL`, `totalJacobianPGL`: the Jacobian
  multiplier `det g / (c₁ x + c₂ y + c₃)^3` and its diagonal product.
* `deltaMat`, `delta`: the 3-point homogeneous determinant `δ_{ijk}`.
* `det2`, `frameDelta`, `frameMatrix`, `normalizedFrameMatrix`, `IsGeneralPosition4`,
  `frameGL`, `framePGL`: the cross-section `K` and explicit `PGL(Fin 3, ℝ)` moving frame for
  configurations of `n ≥ 4` points in general position.
* `mixedComb`, `projInvI1`, `projInvI2`, `normalizedFromInvariants`: invariantized coordinates
  and the `2(n - 4)` fundamental joint absolute invariants.
* `hasFDerivAt_projActMat`, `det_projActFDeriv`, `singleJacobian_mul`, `totalJacobian_mul`,
  `delta_projActMat`, `det_frameMatrix`, `frameMatrix_unique_scalar`,
  `framePGL_right_equivariant`, `projInvI1_projActMat`, `projInvI2_projActMat`,
  `invariant_four_points_eq_const`, `invariant_factors_through_projInvs`.

## Source correspondence

* `arXiv:2601.06660`, Section 3.1 (`\label{pgl-action-point}`, lines 979–1027): `projDenom`,
  `projActMat`, `projActPGL`, `diagProjActMat`, `diagProjActPGL`, `hasFDerivAt_projActMat`,
  `det_projActFDeriv`, `singleJacobian`, `totalJacobian`, `singleJacobian_mul`,
  `totalJacobian_mul`.
* `arXiv:2601.06660`, Section 3.2 (lines 1029–1077, `\eqref{delta-transform}`): `delta`,
  `delta_projActMat`, `frameDelta`, `frameMatrix`, `det_frameMatrix`, `frameMatrix_unique_scalar`,
  `frameGL`, `framePGL`, `framePGL_right_equivariant`, `projInvI1`, `projInvI2`,
  `projInvI1_projActMat`, `projInvI2_projActMat`, `invariant_four_points_eq_const`,
  `normalizedFromInvariants`, `invariant_factors_through_projInvs`.

## Formalization Notes

* Line 1057 (`Δ` denominator): the printed formula duplicates the row `(x₂, y₂)` in the second
  `2 × 2` determinant; `frameDelta` uses `(x₂, y₂)` and `(x₃, y₃)`, matching the moving-frame
  normalization (`frameMatrix_mul_vec_p1`–`p4`) and invertible determinant (`det_frameMatrix`).
-/

public section

namespace Papers.arxiv_2601_06660

open Matrix
open scoped MatrixGroups

noncomputable section

/-! ### Section 3.1: Planar Projective Action -/

/-- The projective denominator `c₁ x + c₂ y + c₃` of a `3 × 3` matrix `g` at `p = (x, y)`. -/
def projDenom (g : Matrix (Fin 3) (Fin 3) ℝ) (p : ℝ × ℝ) : ℝ :=
  g 2 0 * p.1 + g 2 1 * p.2 + g 2 2

@[simp]
lemma projDenom_apply (g : Matrix (Fin 3) (Fin 3) ℝ) (p : ℝ × ℝ) :
    projDenom g p = g 2 0 * p.1 + g 2 1 * p.2 + g 2 2 := by
  rfl

/-- The planar projective action of a `3 × 3` matrix `g` on `p = (x, y) ∈ ℝ × ℝ`. -/
def projActMat (g : Matrix (Fin 3) (Fin 3) ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((g 0 0 * p.1 + g 0 1 * p.2 + g 0 2) / projDenom g p,
    (g 1 0 * p.1 + g 1 1 * p.2 + g 1 2) / projDenom g p)

@[simp]
lemma projActMat_fst (g : Matrix (Fin 3) (Fin 3) ℝ) (p : ℝ × ℝ) :
    (projActMat g p).1 = (g 0 0 * p.1 + g 0 1 * p.2 + g 0 2) / projDenom g p := by
  rfl

@[simp]
lemma projActMat_snd (g : Matrix (Fin 3) (Fin 3) ℝ) (p : ℝ × ℝ) :
    (projActMat g p).2 = (g 1 0 * p.1 + g 1 1 * p.2 + g 1 2) / projDenom g p := by
  rfl

lemma projActMat_def (g : Matrix (Fin 3) (Fin 3) ℝ) (p : ℝ × ℝ) :
    projActMat g p =
      ((g 0 0 * p.1 + g 0 1 * p.2 + g 0 2) / projDenom g p,
        (g 1 0 * p.1 + g 1 1 * p.2 + g 1 2) / projDenom g p) := by
  rfl

lemma projDenom_smul (c : ℝ) (g : Matrix (Fin 3) (Fin 3) ℝ) (p : ℝ × ℝ) :
    projDenom (c • g) p = c * projDenom g p := by
  simp only [projDenom, Matrix.smul_apply, smul_eq_mul]
  ring

lemma projDenom_one (p : ℝ × ℝ) : projDenom 1 p = 1 := by
  simp [projDenom]

lemma projActMat_smul {c : ℝ} (hc : c ≠ 0) (g : Matrix (Fin 3) (Fin 3) ℝ) (p : ℝ × ℝ) :
    projActMat (c • g) p = projActMat g p := by
  ext <;> simp only [projActMat, projDenom_smul, Matrix.smul_apply, smul_eq_mul]
  · have h1 : c * g 0 0 * p.1 + c * g 0 1 * p.2 + c * g 0 2 =
        c * (g 0 0 * p.1 + g 0 1 * p.2 + g 0 2) := by ring
    rw [h1, mul_div_mul_left _ _ hc]
  · have h2 : c * g 1 0 * p.1 + c * g 1 1 * p.2 + c * g 1 2 =
        c * (g 1 0 * p.1 + g 1 1 * p.2 + g 1 2) := by ring
    rw [h2, mul_div_mul_left _ _ hc]

@[simp]
lemma projActMat_one (p : ℝ × ℝ) : projActMat 1 p = p := by
  ext <;> simp [projActMat, projDenom]

private lemma mul_entry_three (g h : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    (g * h) i j = g i 0 * h 0 j + g i 1 * h 1 j + g i 2 * h 2 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_three]

lemma projDenom_mul {g h : Matrix (Fin 3) (Fin 3) ℝ} {p : ℝ × ℝ}
    (hh : projDenom h p ≠ 0) :
    projDenom (g * h) p = projDenom g (projActMat h p) * projDenom h p := by
  simp only [projDenom, projActMat, mul_entry_three] at hh ⊢
  field_simp [hh]
  ring

lemma projActMat_mul {g h : Matrix (Fin 3) (Fin 3) ℝ} {p : ℝ × ℝ}
    (hh : projDenom h p ≠ 0) (hg : projDenom g (projActMat h p) ≠ 0) :
    projActMat (g * h) p = projActMat g (projActMat h p) := by
  have hgh : projDenom (g * h) p ≠ 0 := by
    rw [projDenom_mul hh]
    exact mul_ne_zero hg hh
  ext
  · simp only [projActMat, projDenom_mul hh]
    simp only [projDenom, mul_entry_three] at hh hg hgh ⊢
    field_simp [hh, hg]
    ring
  · simp only [projActMat, projDenom_mul hh]
    simp only [projDenom, mul_entry_three] at hh hg hgh ⊢
    field_simp [hh, hg]
    ring

private lemma gl_mul_scalar_val (g : GL (Fin 3) ℝ) (u : ℝˣ) :
    (g * Matrix.GeneralLinearGroup.scalar (Fin 3) u).val = (u : ℝ) • g.val := by
  ext i j
  rw [Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
    Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul, mul_comm]

/-- The well-definedness predicate `projDenom g p ≠ 0` descended to `PGL(Fin 3, ℝ)`. -/
def projDenomNeZeroPGL (g : PGL(Fin 3, ℝ)) (p : ℝ × ℝ) : Prop :=
  Quotient.liftOn' g (fun A : GL (Fin 3) ℝ ↦ projDenom A.val p ≠ 0) <| by
    intro A B hAB
    have hmk : ProjGenLinGroup.mk A = ProjGenLinGroup.mk B := Quotient.sound' hAB
    obtain ⟨u, rfl⟩ := ProjGenLinGroup.mk_eq_mk_iff.mp hmk
    have hval : (A * Matrix.GeneralLinearGroup.scalar (Fin 3) u).val = (u : ℝ) • A.val :=
      gl_mul_scalar_val A u
    rw [hval, projDenom_smul, mul_ne_zero_iff]
    exact propext ⟨fun h ↦ ⟨u.ne_zero, h⟩, fun h ↦ h.2⟩

@[simp]
lemma projDenomNeZeroPGL_mk (g : GL (Fin 3) ℝ) (p : ℝ × ℝ) :
    projDenomNeZeroPGL (ProjGenLinGroup.mk g) p ↔ projDenom g.val p ≠ 0 := by
  rfl

/-- The planar projective action descended to `PGL(Fin 3, ℝ)`. -/
def projActPGL (g : PGL(Fin 3, ℝ)) (p : ℝ × ℝ) : ℝ × ℝ :=
  Quotient.liftOn' g (fun A : GL (Fin 3) ℝ ↦ projActMat A.val p) <| by
    intro A B hAB
    have hmk : ProjGenLinGroup.mk A = ProjGenLinGroup.mk B := Quotient.sound' hAB
    obtain ⟨u, rfl⟩ := ProjGenLinGroup.mk_eq_mk_iff.mp hmk
    rw [gl_mul_scalar_val A u, projActMat_smul u.ne_zero]

@[simp]
lemma projActPGL_mk (g : GL (Fin 3) ℝ) (p : ℝ × ℝ) :
    projActPGL (ProjGenLinGroup.mk g) p = projActMat g.val p := by
  rfl

@[simp]
lemma projActPGL_one (p : ℝ × ℝ) : projActPGL 1 p = p := by
  change projActPGL (ProjGenLinGroup.mk 1) p = p
  rw [projActPGL_mk, Units.val_one, projActMat_one]

lemma projActPGL_mul {g h : PGL(Fin 3, ℝ)} {p : ℝ × ℝ}
    (hh : projDenomNeZeroPGL h p) (hg : projDenomNeZeroPGL g (projActPGL h p)) :
    projActPGL (g * h) p = projActPGL g (projActPGL h p) := by
  induction g using ProjGenLinGroup.induction_on with | mk A =>
  induction h using ProjGenLinGroup.induction_on with | mk B =>
  rw [← map_mul, projActPGL_mk, projActPGL_mk, projActPGL_mk, Units.val_mul]
  exact projActMat_mul hh hg

/-- Diagonal action of a `3 × 3` matrix on `n`-tuples of planar points. -/
def diagProjActMat {n : ℕ} (g : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin n → ℝ × ℝ) : Fin n → ℝ × ℝ :=
  fun i ↦ projActMat g (x i)

@[simp]
lemma diagProjActMat_apply {n : ℕ} (g : Matrix (Fin 3) (Fin 3) ℝ)
    (x : Fin n → ℝ × ℝ) (i : Fin n) :
    diagProjActMat g x i = projActMat g (x i) := by
  rfl

/-- Diagonal action of `PGL(Fin 3, ℝ)` on `n`-tuples of planar points. -/
def diagProjActPGL {n : ℕ} (g : PGL(Fin 3, ℝ)) (x : Fin n → ℝ × ℝ) : Fin n → ℝ × ℝ :=
  fun i ↦ projActPGL g (x i)

@[simp]
lemma diagProjActPGL_apply {n : ℕ} (g : PGL(Fin 3, ℝ)) (x : Fin n → ℝ × ℝ) (i : Fin n) :
    diagProjActPGL g x i = projActPGL g (x i) := by
  rfl

@[simp]
lemma diagProjActPGL_mk {n : ℕ} (g : GL (Fin 3) ℝ) (x : Fin n → ℝ × ℝ) :
    diagProjActPGL (ProjGenLinGroup.mk g) x = diagProjActMat g.val x := by
  rfl

/-! ### Section 3.1: Fréchet Derivative and Jacobian Multiplier -/

/-- Explicit continuous linear map giving the Fréchet derivative of `projActMat g` at `p`. -/
def projActFDeriv (g : Matrix (Fin 3) (Fin 3) ℝ) (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  let s := projDenom g p
  let u := g 0 0 * p.1 + g 0 1 * p.2 + g 0 2
  let v := g 1 0 * p.1 + g 1 1 * p.2 + g 1 2
  let df1 : (ℝ × ℝ) →L[ℝ] ℝ :=
    ((g 0 0 * s - u * g 2 0) / s ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    ((g 0 1 * s - u * g 2 1) / s ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ
  let df2 : (ℝ × ℝ) →L[ℝ] ℝ :=
    ((g 1 0 * s - v * g 2 0) / s ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    ((g 1 1 * s - v * g 2 1) / s ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ
  df1.prod df2

@[simp]
lemma projActFDeriv_apply_fst (g : Matrix (Fin 3) (Fin 3) ℝ) (p v : ℝ × ℝ) :
    (projActFDeriv g p v).1 =
      ((g 0 0 * projDenom g p - (g 0 0 * p.1 + g 0 1 * p.2 + g 0 2) * g 2 0) /
          projDenom g p ^ 2) * v.1 +
      ((g 0 1 * projDenom g p - (g 0 0 * p.1 + g 0 1 * p.2 + g 0 2) * g 2 1) /
          projDenom g p ^ 2) * v.2 := by
  rfl

@[simp]
lemma projActFDeriv_apply_snd (g : Matrix (Fin 3) (Fin 3) ℝ) (p v : ℝ × ℝ) :
    (projActFDeriv g p v).2 =
      ((g 1 0 * projDenom g p - (g 1 0 * p.1 + g 1 1 * p.2 + g 1 2) * g 2 0) /
          projDenom g p ^ 2) * v.1 +
      ((g 1 1 * projDenom g p - (g 1 0 * p.1 + g 1 1 * p.2 + g 1 2) * g 2 1) /
          projDenom g p ^ 2) * v.2 := by
  rfl

private lemma hasFDerivAt_affine_plane (a b c : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ a * q.1 + b * q.2 + c)
      (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ a * q.1)
      (a • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).const_mul a
  have h2 : HasFDerivAt (fun q : ℝ × ℝ ↦ b * q.2)
      (b • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).const_mul b
  exact (hasFDerivAt_add_const_iff c).mpr (h1.add h2)

private lemma hasFDerivAt_div_affine (a1 a2 a3 c1 c2 c3 : ℝ) (p : ℝ × ℝ)
    (hs : c1 * p.1 + c2 * p.2 + c3 ≠ 0) :
    HasFDerivAt
      (fun q : ℝ × ℝ ↦ (a1 * q.1 + a2 * q.2 + a3) / (c1 * q.1 + c2 * q.2 + c3))
      (((a1 * (c1 * p.1 + c2 * p.2 + c3) - (a1 * p.1 + a2 * p.2 + a3) * c1) /
            (c1 * p.1 + c2 * p.2 + c3) ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        ((a2 * (c1 * p.1 + c2 * p.2 + c3) - (a1 * p.1 + a2 * p.2 + a3) * c2) /
            (c1 * p.1 + c2 * p.2 + c3) ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      p := by
  set s := c1 * p.1 + c2 * p.2 + c3
  set u := a1 * p.1 + a2 * p.2 + a3
  have hu := hasFDerivAt_affine_plane a1 a2 a3 p
  have hd := hasFDerivAt_affine_plane c1 c2 c3 p
  have hinv : HasFDerivAt (fun q : ℝ × ℝ ↦ (c1 * q.1 + c2 * q.2 + c3)⁻¹)
      ((ContinuousLinearMap.toSpanSingleton ℝ (-(s ^ 2)⁻¹)).comp
        (c1 • ContinuousLinearMap.fst ℝ ℝ ℝ + c2 • ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
    (hasFDerivAt_inv hs).comp p hd
  have hmul := hu.mul hinv
  have hfun : (fun q : ℝ × ℝ ↦ (a1 * q.1 + a2 * q.2 + a3) / (c1 * q.1 + c2 * q.2 + c3)) =
      (fun q : ℝ × ℝ ↦ (a1 * q.1 + a2 * q.2 + a3) * (c1 * q.1 + c2 * q.2 + c3)⁻¹) := by
    ext q
    exact div_eq_mul_inv _ _
  rw [hfun]
  refine hmul.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  change (a1 * p.1 + a2 * p.2 + a3) * ((c1 * v.1 + c2 * v.2) * -(s ^ 2)⁻¹) +
      s⁻¹ * (a1 * v.1 + a2 * v.2) =
    (a1 * s - u * c1) / s ^ 2 * v.1 + (a2 * s - u * c2) / s ^ 2 * v.2
  field_simp [hs]
  dsimp only [s, u]
  ring

/-- The planar projective map `projActMat g` has Fréchet derivative `projActFDeriv g p`
wherever `projDenom g p ≠ 0`. -/
theorem hasFDerivAt_projActMat (g : Matrix (Fin 3) (Fin 3) ℝ) (p : ℝ × ℝ)
    (hs : projDenom g p ≠ 0) :
    HasFDerivAt (projActMat g) (projActFDeriv g p) p := by
  have h1 := hasFDerivAt_div_affine (g 0 0) (g 0 1) (g 0 2) (g 2 0) (g 2 1) (g 2 2) p hs
  have h2 := hasFDerivAt_div_affine (g 1 0) (g 1 1) (g 1 2) (g 2 0) (g 2 1) (g 2 2) p hs
  exact h1.prodMk h2

private noncomputable def stdBasisPlane : Module.Basis (Fin 2) ℝ (ℝ × ℝ) :=
  (Pi.basisFun ℝ (Fin 2)).map (LinearEquiv.finTwoArrow ℝ ℝ)

private lemma stdBasisPlane_zero : stdBasisPlane 0 = (1, 0) := by
  simp [stdBasisPlane, Pi.basisFun_apply, LinearEquiv.finTwoArrow]

private lemma stdBasisPlane_one : stdBasisPlane 1 = (0, 1) := by
  simp [stdBasisPlane, Pi.basisFun_apply, LinearEquiv.finTwoArrow]

private lemma stdBasisPlane_repr_zero (v : ℝ × ℝ) : stdBasisPlane.repr v 0 = v.1 := by
  simp [stdBasisPlane, LinearEquiv.finTwoArrow]

private lemma stdBasisPlane_repr_one (v : ℝ × ℝ) : stdBasisPlane.repr v 1 = v.2 := by
  simp [stdBasisPlane, LinearEquiv.finTwoArrow]

/-- The `2 × 2` Jacobian determinant of `projActFDeriv g p` equals `det g / (projDenom g p) ^ 3`. -/
theorem det_projActFDeriv (g : Matrix (Fin 3) (Fin 3) ℝ) (p : ℝ × ℝ)
    (hs : projDenom g p ≠ 0) :
    (projActFDeriv g p).toLinearMap.det = g.det / projDenom g p ^ 3 := by
  rw [← LinearMap.det_toMatrix stdBasisPlane]
  rw [Matrix.det_fin_two, Matrix.det_fin_three]
  simp only [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe,
    stdBasisPlane_zero, stdBasisPlane_one, stdBasisPlane_repr_zero, stdBasisPlane_repr_one,
    projActFDeriv_apply_fst, projActFDeriv_apply_snd, mul_one, mul_zero, add_zero, zero_add]
  simp only [projDenom] at hs ⊢
  field_simp [hs]
  ring

/-- Single-point projective Jacobian multiplier `det g / (c₁ x + c₂ y + c₃)^3`. -/
def singleJacobian (g : Matrix (Fin 3) (Fin 3) ℝ) (p : ℝ × ℝ) : ℝ :=
  g.det / projDenom g p ^ 3

@[simp]
lemma singleJacobian_apply (g : Matrix (Fin 3) (Fin 3) ℝ) (p : ℝ × ℝ) :
    singleJacobian g p = g.det / projDenom g p ^ 3 := by
  rfl

/-- Total Jacobian multiplier for the diagonal action on `n`-point configurations. -/
def totalJacobian {n : ℕ} (g : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin n → ℝ × ℝ) : ℝ :=
  ∏ i : Fin n, singleJacobian g (x i)

@[simp]
lemma totalJacobian_apply {n : ℕ} (g : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin n → ℝ × ℝ) :
    totalJacobian g x = ∏ i : Fin n, singleJacobian g (x i) := by
  rfl

lemma singleJacobian_smul {c : ℝ} (hc : c ≠ 0) (g : Matrix (Fin 3) (Fin 3) ℝ) (p : ℝ × ℝ) :
    singleJacobian (c • g) p = singleJacobian g p := by
  simp only [singleJacobian, Matrix.det_smul, Fintype.card_fin, projDenom_smul, mul_pow]
  exact mul_div_mul_left _ _ (pow_ne_zero 3 hc)

lemma totalJacobian_smul {n : ℕ} {c : ℝ} (hc : c ≠ 0) (g : Matrix (Fin 3) (Fin 3) ℝ)
    (x : Fin n → ℝ × ℝ) :
    totalJacobian (c • g) x = totalJacobian g x := by
  simp only [totalJacobian, singleJacobian_smul hc]

lemma singleJacobian_one (p : ℝ × ℝ) : singleJacobian 1 p = 1 := by
  simp [singleJacobian]

lemma totalJacobian_one {n : ℕ} (x : Fin n → ℝ × ℝ) : totalJacobian 1 x = 1 := by
  simp [totalJacobian]

/-- Single-point Jacobian multiplier descended to `PGL(Fin 3, ℝ)`. -/
def singleJacobianPGL (g : PGL(Fin 3, ℝ)) (p : ℝ × ℝ) : ℝ :=
  Quotient.liftOn' g (fun A : GL (Fin 3) ℝ ↦ singleJacobian A.val p) <| by
    intro A B hAB
    have hmk : ProjGenLinGroup.mk A = ProjGenLinGroup.mk B := Quotient.sound' hAB
    obtain ⟨u, rfl⟩ := ProjGenLinGroup.mk_eq_mk_iff.mp hmk
    rw [gl_mul_scalar_val A u, singleJacobian_smul u.ne_zero]

@[simp]
lemma singleJacobianPGL_mk (g : GL (Fin 3) ℝ) (p : ℝ × ℝ) :
    singleJacobianPGL (ProjGenLinGroup.mk g) p = singleJacobian g.val p := by
  rfl

/-- Total Jacobian multiplier descended to `PGL(Fin 3, ℝ)`. -/
def totalJacobianPGL {n : ℕ} (g : PGL(Fin 3, ℝ)) (x : Fin n → ℝ × ℝ) : ℝ :=
  ∏ i : Fin n, singleJacobianPGL g (x i)

@[simp]
lemma totalJacobianPGL_mk {n : ℕ} (g : GL (Fin 3) ℝ) (x : Fin n → ℝ × ℝ) :
    totalJacobianPGL (ProjGenLinGroup.mk g) x = totalJacobian g.val x := by
  rfl

lemma singleJacobian_mul {g h : Matrix (Fin 3) (Fin 3) ℝ} {p : ℝ × ℝ}
    (hh : projDenom h p ≠ 0) (hg : projDenom g (projActMat h p) ≠ 0) :
    singleJacobian (g * h) p = singleJacobian g (projActMat h p) * singleJacobian h p := by
  simp only [singleJacobian, Matrix.det_mul, projDenom_mul hh, mul_pow]
  field_simp [hh, hg]

lemma totalJacobian_mul {n : ℕ} {g h : Matrix (Fin 3) (Fin 3) ℝ} {x : Fin n → ℝ × ℝ}
    (hh : ∀ i, projDenom h (x i) ≠ 0)
    (hg : ∀ i, projDenom g (projActMat h (x i)) ≠ 0) :
    totalJacobian (g * h) x = totalJacobian g (diagProjActMat h x) * totalJacobian h x := by
  simp only [totalJacobian, diagProjActMat, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact singleJacobian_mul (hh i) (hg i)

lemma totalJacobianPGL_mul {n : ℕ} {g h : PGL(Fin 3, ℝ)} {x : Fin n → ℝ × ℝ}
    (hh : ∀ i, projDenomNeZeroPGL h (x i))
    (hg : ∀ i, projDenomNeZeroPGL g (projActPGL h (x i))) :
    totalJacobianPGL (g * h) x =
      totalJacobianPGL g (diagProjActPGL h x) * totalJacobianPGL h x := by
  induction g using ProjGenLinGroup.induction_on with | mk A =>
  induction h using ProjGenLinGroup.induction_on with | mk B =>
  rw [← map_mul, totalJacobianPGL_mk, totalJacobianPGL_mk, totalJacobianPGL_mk,
    diagProjActPGL_mk, Units.val_mul]
  exact totalJacobian_mul hh hg

/-! ### Section 3.2: Three-Point Determinants `delta` and Transformation Law -/

private lemma forall_fin3 {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2

private lemma forall_fin4 {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3

/-- The `3 × 3` homogeneous-coordinate matrix of three planar points `p, q, r`. -/
def deltaMat (p q r : ℝ × ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => p.1
    | 0, 1 => q.1
    | 0, 2 => r.1
    | 1, 0 => p.2
    | 1, 1 => q.2
    | 1, 2 => r.2
    | 2, 0 => 1
    | 2, 1 => 1
    | 2, 2 => 1

@[simp]
lemma deltaMat_apply_zero_zero (p q r : ℝ × ℝ) : deltaMat p q r 0 0 = p.1 := by rfl
@[simp]
lemma deltaMat_apply_zero_one (p q r : ℝ × ℝ) : deltaMat p q r 0 1 = q.1 := by rfl
@[simp]
lemma deltaMat_apply_zero_two (p q r : ℝ × ℝ) : deltaMat p q r 0 2 = r.1 := by rfl
@[simp]
lemma deltaMat_apply_one_zero (p q r : ℝ × ℝ) : deltaMat p q r 1 0 = p.2 := by rfl
@[simp]
lemma deltaMat_apply_one_one (p q r : ℝ × ℝ) : deltaMat p q r 1 1 = q.2 := by rfl
@[simp]
lemma deltaMat_apply_one_two (p q r : ℝ × ℝ) : deltaMat p q r 1 2 = r.2 := by rfl
@[simp]
lemma deltaMat_apply_two_zero (p q r : ℝ × ℝ) : deltaMat p q r 2 0 = 1 := by rfl
@[simp]
lemma deltaMat_apply_two_one (p q r : ℝ × ℝ) : deltaMat p q r 2 1 = 1 := by rfl
@[simp]
lemma deltaMat_apply_two_two (p q r : ℝ × ℝ) : deltaMat p q r 2 2 = 1 := by rfl

/-- The 3-point determinant `δ_{ijk} = det [[x_i, x_j, x_k], [y_i, y_j, y_k], [1, 1, 1]]`. -/
def delta (p q r : ℝ × ℝ) : ℝ :=
  (deltaMat p q r).det

lemma delta_eq (p q r : ℝ × ℝ) :
    delta p q r = p.1 * q.2 - p.1 * r.2 - q.1 * p.2 + q.1 * r.2 + r.1 * p.2 - r.1 * q.2 := by
  simp only [delta, Matrix.det_fin_three, deltaMat]
  dsimp only [Matrix.of_apply]
  ring

private lemma deltaMat_projAct_mul_diagonal (g : Matrix (Fin 3) (Fin 3) ℝ) (p q r : ℝ × ℝ)
    (hp : projDenom g p ≠ 0) (hq : projDenom g q ≠ 0) (hr : projDenom g r ≠ 0) :
    deltaMat (projActMat g p) (projActMat g q) (projActMat g r) *
      Matrix.diagonal ![projDenom g p, projDenom g q, projDenom g r] =
      g * deltaMat p q r := by
  ext i j
  rw [Matrix.mul_diagonal, mul_entry_three]
  revert i j
  refine forall_fin3 ?_ ?_ ?_ <;> refine forall_fin3 ?_ ?_ ?_ <;>
    simp only [deltaMat, Matrix.of_apply, projActMat, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] <;>
    (first
      | (rw [div_mul_cancel₀ _ hp]; ring)
      | (rw [div_mul_cancel₀ _ hq]; ring)
      | (rw [div_mul_cancel₀ _ hr]; ring)
      | (simp only [projDenom]; ring))

/-- Transformation law for 3-point determinants under planar projective maps. -/
theorem delta_projActMat (g : Matrix (Fin 3) (Fin 3) ℝ) (p q r : ℝ × ℝ)
    (hp : projDenom g p ≠ 0) (hq : projDenom g q ≠ 0) (hr : projDenom g r ≠ 0) :
    delta (projActMat g p) (projActMat g q) (projActMat g r) =
      (g.det / (projDenom g p * projDenom g q * projDenom g r)) * delta p q r := by
  have hmat := congrArg Matrix.det (deltaMat_projAct_mul_diagonal g p q r hp hq hr)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_three] at hmat
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Fin.isValue] at hmat
  change delta (projActMat g p) (projActMat g q) (projActMat g r) *
      (projDenom g p * projDenom g q * projDenom g r) = g.det * delta p q r at hmat
  have hprod : projDenom g p * projDenom g q * projDenom g r ≠ 0 :=
    mul_ne_zero (mul_ne_zero hp hq) hr
  rw [div_mul_eq_mul_div, eq_div_iff hprod]
  exact hmat

/-! ### Section 3.2: Cross-Section `K` and Explicit Moving Frame -/

/-- The `2 × 2` determinant `x₁ y₂ - y₁ x₂` of two planar points. -/
def det2 (p q : ℝ × ℝ) : ℝ :=
  p.1 * q.2 - p.2 * q.1

@[simp]
lemma det2_apply (p q : ℝ × ℝ) : det2 p q = p.1 * q.2 - p.2 * q.1 := by
  rfl

/-- Corrected denominator `Δ` of the normalized (`c₃ = 1`) moving frame. -/
def frameDelta (p₁ p₂ p₃ p₄ : ℝ × ℝ) : ℝ :=
  delta p₁ p₂ p₃ * delta p₂ p₃ p₄ * det2 p₁ p₄ +
    delta p₁ p₃ p₄ * delta p₁ p₂ p₄ * det2 p₂ p₃

lemma frameDelta_def (p₁ p₂ p₃ p₄ : ℝ × ℝ) :
    frameDelta p₁ p₂ p₃ p₄ =
      delta p₁ p₂ p₃ * delta p₂ p₃ p₄ * det2 p₁ p₄ +
        delta p₁ p₃ p₄ * delta p₁ p₂ p₄ * det2 p₂ p₃ := by
  rfl

/-- Polynomial `3 × 3` matrix representing the moving frame `ρ(p₁, p₂, p₃, p₄)` in `PGL(3, ℝ)`. -/
def frameMatrix (p₁ p₂ p₃ p₄ : ℝ × ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let d123 := delta p₁ p₂ p₃
  let d124 := delta p₁ p₂ p₄
  let d134 := delta p₁ p₃ p₄
  let d234 := delta p₂ p₃ p₄
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => (p₁.2 - p₄.2) * d123 * d234
    | 0, 1 => -(p₁.1 - p₄.1) * d123 * d234
    | 0, 2 => d123 * d234 * det2 p₁ p₄
    | 1, 0 => -(p₃.2 - p₄.2) * d123 * d124
    | 1, 1 => (p₃.1 - p₄.1) * d123 * d124
    | 1, 2 => -d123 * d124 * det2 p₃ p₄
    | 2, 0 => (p₁.2 - p₄.2) * d123 * d234 + (p₂.2 - p₃.2) * d124 * d134
    | 2, 1 => -((p₁.1 - p₄.1) * d123 * d234 + (p₂.1 - p₃.1) * d124 * d134)
    | 2, 2 => frameDelta p₁ p₂ p₃ p₄

@[simp]
lemma frameMatrix_apply_00 (p₁ p₂ p₃ p₄ : ℝ × ℝ) :
    frameMatrix p₁ p₂ p₃ p₄ 0 0 = (p₁.2 - p₄.2) * delta p₁ p₂ p₃ * delta p₂ p₃ p₄ := by rfl

@[simp]
lemma frameMatrix_apply_01 (p₁ p₂ p₃ p₄ : ℝ × ℝ) :
    frameMatrix p₁ p₂ p₃ p₄ 0 1 = -(p₁.1 - p₄.1) * delta p₁ p₂ p₃ * delta p₂ p₃ p₄ := by rfl

@[simp]
lemma frameMatrix_apply_02 (p₁ p₂ p₃ p₄ : ℝ × ℝ) :
    frameMatrix p₁ p₂ p₃ p₄ 0 2 = delta p₁ p₂ p₃ * delta p₂ p₃ p₄ * det2 p₁ p₄ := by rfl

@[simp]
lemma frameMatrix_apply_10 (p₁ p₂ p₃ p₄ : ℝ × ℝ) :
    frameMatrix p₁ p₂ p₃ p₄ 1 0 = -(p₃.2 - p₄.2) * delta p₁ p₂ p₃ * delta p₁ p₂ p₄ := by rfl

@[simp]
lemma frameMatrix_apply_11 (p₁ p₂ p₃ p₄ : ℝ × ℝ) :
    frameMatrix p₁ p₂ p₃ p₄ 1 1 = (p₃.1 - p₄.1) * delta p₁ p₂ p₃ * delta p₁ p₂ p₄ := by rfl

@[simp]
lemma frameMatrix_apply_12 (p₁ p₂ p₃ p₄ : ℝ × ℝ) :
    frameMatrix p₁ p₂ p₃ p₄ 1 2 = -delta p₁ p₂ p₃ * delta p₁ p₂ p₄ * det2 p₃ p₄ := by rfl

@[simp]
lemma frameMatrix_apply_20 (p₁ p₂ p₃ p₄ : ℝ × ℝ) :
    frameMatrix p₁ p₂ p₃ p₄ 2 0 =
      (p₁.2 - p₄.2) * delta p₁ p₂ p₃ * delta p₂ p₃ p₄ +
        (p₂.2 - p₃.2) * delta p₁ p₂ p₄ * delta p₁ p₃ p₄ := by rfl

@[simp]
lemma frameMatrix_apply_21 (p₁ p₂ p₃ p₄ : ℝ × ℝ) :
    frameMatrix p₁ p₂ p₃ p₄ 2 1 =
      -((p₁.1 - p₄.1) * delta p₁ p₂ p₃ * delta p₂ p₃ p₄ +
        (p₂.1 - p₃.1) * delta p₁ p₂ p₄ * delta p₁ p₃ p₄) := by rfl

@[simp]
lemma frameMatrix_apply_22 (p₁ p₂ p₃ p₄ : ℝ × ℝ) :
    frameMatrix p₁ p₂ p₃ p₄ 2 2 = frameDelta p₁ p₂ p₃ p₄ := by rfl

/-- The normalized (`c₃ = 1`) moving frame matrix `Δ⁻¹ • frameMatrix`. -/
def normalizedFrameMatrix (p₁ p₂ p₃ p₄ : ℝ × ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (frameDelta p₁ p₂ p₃ p₄)⁻¹ • frameMatrix p₁ p₂ p₃ p₄

lemma normalizedFrameMatrix_def (p₁ p₂ p₃ p₄ : ℝ × ℝ) :
    normalizedFrameMatrix p₁ p₂ p₃ p₄ =
      (frameDelta p₁ p₂ p₃ p₄)⁻¹ • frameMatrix p₁ p₂ p₃ p₄ := by
  rfl

/-- General-position predicate for 4 planar points: no 3 points are collinear. -/
def IsGeneralPosition4 (p₁ p₂ p₃ p₄ : ℝ × ℝ) : Prop :=
  delta p₁ p₂ p₃ ≠ 0 ∧ delta p₁ p₂ p₄ ≠ 0 ∧ delta p₁ p₃ p₄ ≠ 0 ∧ delta p₂ p₃ p₄ ≠ 0

lemma isGeneralPosition4_iff (p₁ p₂ p₃ p₄ : ℝ × ℝ) :
    IsGeneralPosition4 p₁ p₂ p₃ p₄ ↔
      delta p₁ p₂ p₃ ≠ 0 ∧ delta p₁ p₂ p₄ ≠ 0 ∧ delta p₁ p₃ p₄ ≠ 0 ∧ delta p₂ p₃ p₄ ≠ 0 := by
  rfl

private lemma line_eval_eq_delta (a b q : ℝ × ℝ) :
    (a.2 - b.2) * q.1 - (a.1 - b.1) * q.2 + det2 a b = delta a b q := by
  rw [det2_apply, delta_eq]
  ring

/-- The mixed combination `δ₂₃₄ δ₁₂₃ δ₁₄q + δ₁₃₄ δ₁₂₄ δ₂₃q` appearing in the projective denominator
of `frameMatrix p₁ p₂ p₃ p₄` evaluated at a fifth point `q`. -/
def mixedComb (p₁ p₂ p₃ p₄ q : ℝ × ℝ) : ℝ :=
  delta p₂ p₃ p₄ * delta p₁ p₂ p₃ * delta p₁ p₄ q +
    delta p₁ p₃ p₄ * delta p₁ p₂ p₄ * delta p₂ p₃ q

lemma mixedComb_def (p₁ p₂ p₃ p₄ q : ℝ × ℝ) :
    mixedComb p₁ p₂ p₃ p₄ q =
      delta p₂ p₃ p₄ * delta p₁ p₂ p₃ * delta p₁ p₄ q +
        delta p₁ p₃ p₄ * delta p₁ p₂ p₄ * delta p₂ p₃ q := by
  rfl

/-- Evaluation of the numerator and denominator of `frameMatrix p₁ p₂ p₃ p₄` at an arbitrary
point `q : ℝ × ℝ`. -/
lemma frameMatrix_num0 (p₁ p₂ p₃ p₄ q : ℝ × ℝ) :
    frameMatrix p₁ p₂ p₃ p₄ 0 0 * q.1 + frameMatrix p₁ p₂ p₃ p₄ 0 1 * q.2 +
      frameMatrix p₁ p₂ p₃ p₄ 0 2 =
      delta p₂ p₃ p₄ * delta p₁ p₂ p₃ * delta p₁ p₄ q := by
  simp only [frameMatrix_apply_00, frameMatrix_apply_01, frameMatrix_apply_02]
  rw [← line_eval_eq_delta p₁ p₄ q]
  ring

lemma frameMatrix_num1 (p₁ p₂ p₃ p₄ q : ℝ × ℝ) :
    frameMatrix p₁ p₂ p₃ p₄ 1 0 * q.1 + frameMatrix p₁ p₂ p₃ p₄ 1 1 * q.2 +
      frameMatrix p₁ p₂ p₃ p₄ 1 2 =
      -(delta p₁ p₂ p₄ * delta p₁ p₂ p₃ * delta p₃ p₄ q) := by
  simp only [frameMatrix_apply_10, frameMatrix_apply_11, frameMatrix_apply_12]
  rw [← line_eval_eq_delta p₃ p₄ q]
  ring

lemma projDenom_frameMatrix (p₁ p₂ p₃ p₄ q : ℝ × ℝ) :
    projDenom (frameMatrix p₁ p₂ p₃ p₄) q = mixedComb p₁ p₂ p₃ p₄ q := by
  simp only [projDenom, frameMatrix_apply_20, frameMatrix_apply_21, frameMatrix_apply_22,
    frameDelta, mixedComb]
  rw [← line_eval_eq_delta p₁ p₄ q, ← line_eval_eq_delta p₂ p₃ q]
  ring

theorem frameMatrix_projAct_fifth (p₁ p₂ p₃ p₄ q : ℝ × ℝ) :
    projActMat (frameMatrix p₁ p₂ p₃ p₄) q =
      ((delta p₂ p₃ p₄ * delta p₁ p₂ p₃ * delta p₁ p₄ q) / mixedComb p₁ p₂ p₃ p₄ q,
        -(delta p₁ p₂ p₄ * delta p₁ p₂ p₃ * delta p₃ p₄ q) / mixedComb p₁ p₂ p₃ p₄ q) := by
  ext
  · rw [projActMat_fst, frameMatrix_num0, projDenom_frameMatrix]
  · rw [projActMat_snd, frameMatrix_num1, projDenom_frameMatrix]

private lemma delta_self_left (a b : ℝ × ℝ) : delta a b a = 0 := by
  rw [delta_eq]; ring

private lemma delta_self_mid (a b : ℝ × ℝ) : delta a b b = 0 := by
  rw [delta_eq]; ring

private lemma delta_swap_23 (a b c : ℝ × ℝ) : delta a c b = -delta a b c := by
  rw [delta_eq, delta_eq]; ring

private lemma delta_cycle_1 (a b c : ℝ × ℝ) : delta b c a = delta a b c := by
  rw [delta_eq, delta_eq]; ring

lemma projDenom_frameMatrix_p1 (p₁ p₂ p₃ p₄ : ℝ × ℝ) :
    projDenom (frameMatrix p₁ p₂ p₃ p₄) p₁ =
      delta p₁ p₂ p₃ * delta p₁ p₂ p₄ * delta p₁ p₃ p₄ := by
  rw [projDenom_frameMatrix, mixedComb, delta_self_left, delta_cycle_1 p₁ p₂ p₃]
  ring

lemma projDenom_frameMatrix_p2 (p₁ p₂ p₃ p₄ : ℝ × ℝ) :
    projDenom (frameMatrix p₁ p₂ p₃ p₄) p₂ =
      -(delta p₁ p₂ p₃ * delta p₁ p₂ p₄ * delta p₂ p₃ p₄) := by
  rw [projDenom_frameMatrix, mixedComb, delta_self_left, delta_swap_23 p₁ p₂ p₄]
  ring

lemma projDenom_frameMatrix_p3 (p₁ p₂ p₃ p₄ : ℝ × ℝ) :
    projDenom (frameMatrix p₁ p₂ p₃ p₄) p₃ =
      -(delta p₁ p₂ p₃ * delta p₁ p₃ p₄ * delta p₂ p₃ p₄) := by
  rw [projDenom_frameMatrix, mixedComb, delta_self_mid, delta_swap_23 p₁ p₃ p₄]
  ring

lemma projDenom_frameMatrix_p4 (p₁ p₂ p₃ p₄ : ℝ × ℝ) :
    projDenom (frameMatrix p₁ p₂ p₃ p₄) p₄ =
      delta p₁ p₂ p₄ * delta p₁ p₃ p₄ * delta p₂ p₃ p₄ := by
  rw [projDenom_frameMatrix, mixedComb, delta_self_mid]
  ring

lemma frameMatrix_mul_vec_p1 {p₁ p₂ p₃ p₄ : ℝ × ℝ} (h : IsGeneralPosition4 p₁ p₂ p₃ p₄) :
    projActMat (frameMatrix p₁ p₂ p₃ p₄) p₁ = (0, -1) := by
  rcases h with ⟨h123, h124, h134, _⟩
  rw [frameMatrix_projAct_fifth]
  have hmix : mixedComb p₁ p₂ p₃ p₄ p₁ =
      delta p₁ p₂ p₃ * delta p₁ p₂ p₄ * delta p₁ p₃ p₄ := by
    rw [← projDenom_frameMatrix, projDenom_frameMatrix_p1]
  ext
  · simp [delta_self_left]
  · rw [hmix, delta_cycle_1 p₁ p₃ p₄]
    have hden : delta p₁ p₂ p₃ * delta p₁ p₂ p₄ * delta p₁ p₃ p₄ ≠ 0 :=
      mul_ne_zero (mul_ne_zero h123 h124) h134
    field_simp [hden]

lemma frameMatrix_mul_vec_p2 {p₁ p₂ p₃ p₄ : ℝ × ℝ} (h : IsGeneralPosition4 p₁ p₂ p₃ p₄) :
    projActMat (frameMatrix p₁ p₂ p₃ p₄) p₂ = (1, 1) := by
  rcases h with ⟨h123, h124, _, h234⟩
  rw [frameMatrix_projAct_fifth]
  have hmix : mixedComb p₁ p₂ p₃ p₄ p₂ =
      -(delta p₁ p₂ p₃ * delta p₁ p₂ p₄ * delta p₂ p₃ p₄) := by
    rw [← projDenom_frameMatrix, projDenom_frameMatrix_p2]
  have hden : delta p₁ p₂ p₃ * delta p₁ p₂ p₄ * delta p₂ p₃ p₄ ≠ 0 :=
    mul_ne_zero (mul_ne_zero h123 h124) h234
  ext
  · rw [hmix, delta_swap_23 p₁ p₂ p₄]
    field_simp [hden]
  · rw [hmix, delta_cycle_1 p₂ p₃ p₄]
    field_simp [hden]

lemma frameMatrix_mul_vec_p3 {p₁ p₂ p₃ p₄ : ℝ × ℝ} (h : IsGeneralPosition4 p₁ p₂ p₃ p₄) :
    projActMat (frameMatrix p₁ p₂ p₃ p₄) p₃ = (1, 0) := by
  rcases h with ⟨h123, _, h134, h234⟩
  rw [frameMatrix_projAct_fifth]
  have hmix : mixedComb p₁ p₂ p₃ p₄ p₃ =
      -(delta p₁ p₂ p₃ * delta p₁ p₃ p₄ * delta p₂ p₃ p₄) := by
    rw [← projDenom_frameMatrix, projDenom_frameMatrix_p3]
  have hden : delta p₁ p₂ p₃ * delta p₁ p₃ p₄ * delta p₂ p₃ p₄ ≠ 0 :=
    mul_ne_zero (mul_ne_zero h123 h134) h234
  ext
  · rw [hmix, delta_swap_23 p₁ p₃ p₄]
    field_simp [hden]
  · simp [delta_self_left]

lemma frameMatrix_mul_vec_p4 {p₁ p₂ p₃ p₄ : ℝ × ℝ} (h : IsGeneralPosition4 p₁ p₂ p₃ p₄) :
    projActMat (frameMatrix p₁ p₂ p₃ p₄) p₄ = (0, 0) := by
  rcases h with ⟨_, h124, h134, h234⟩
  rw [frameMatrix_projAct_fifth]
  have hmix : mixedComb p₁ p₂ p₃ p₄ p₄ =
      delta p₁ p₂ p₄ * delta p₁ p₃ p₄ * delta p₂ p₃ p₄ := by
    rw [← projDenom_frameMatrix, projDenom_frameMatrix_p4]
  have hden : delta p₁ p₂ p₄ * delta p₁ p₃ p₄ * delta p₂ p₃ p₄ ≠ 0 :=
    mul_ne_zero (mul_ne_zero h124 h134) h234
  ext <;> rw [hmix] <;> field_simp [hden] <;> simp [delta_self_mid]

private lemma frameMatrix_mul_deltaMat (p₁ p₂ p₃ p₄ : ℝ × ℝ) :
    frameMatrix p₁ p₂ p₃ p₄ * deltaMat p₁ p₂ p₃ =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => 0
        | 0, 1 => -(delta p₂ p₃ p₄ * delta p₁ p₂ p₃ * delta p₁ p₂ p₄)
        | 0, 2 => -(delta p₂ p₃ p₄ * delta p₁ p₂ p₃ * delta p₁ p₃ p₄)
        | 1, 0 => -(delta p₁ p₂ p₄ * delta p₁ p₂ p₃ * delta p₁ p₃ p₄)
        | 1, 1 => -(delta p₁ p₂ p₄ * delta p₁ p₂ p₃ * delta p₂ p₃ p₄)
        | 1, 2 => 0
        | 2, 0 => delta p₁ p₂ p₃ * delta p₁ p₂ p₄ * delta p₁ p₃ p₄
        | 2, 1 => -(delta p₁ p₂ p₃ * delta p₁ p₂ p₄ * delta p₂ p₃ p₄)
        | 2, 2 => -(delta p₁ p₂ p₃ * delta p₁ p₃ p₄ * delta p₂ p₃ p₄) := by
  ext i j
  rw [mul_entry_three]
  revert i j
  refine forall_fin3 ?_ ?_ ?_ <;> refine forall_fin3 ?_ ?_ ?_ <;>
    simp only [deltaMat, Matrix.of_apply, mul_one]
  · rw [frameMatrix_num0, delta_self_left]; ring
  · rw [frameMatrix_num0, delta_swap_23 p₁ p₂ p₄]; ring
  · rw [frameMatrix_num0, delta_swap_23 p₁ p₃ p₄]; ring
  · rw [frameMatrix_num1, delta_cycle_1 p₁ p₃ p₄]
  · rw [frameMatrix_num1, delta_cycle_1 p₂ p₃ p₄]
  · rw [frameMatrix_num1, delta_self_left]; ring
  · exact projDenom_frameMatrix_p1 p₁ p₂ p₃ p₄
  · exact projDenom_frameMatrix_p2 p₁ p₂ p₃ p₄
  · exact projDenom_frameMatrix_p3 p₁ p₂ p₃ p₄

/-- Exact determinant of the polynomial moving-frame matrix `frameMatrix p₁ p₂ p₃ p₄`. -/
theorem det_frameMatrix (p₁ p₂ p₃ p₄ : ℝ × ℝ) :
    (frameMatrix p₁ p₂ p₃ p₄).det =
      -(delta p₁ p₂ p₃ * delta p₁ p₂ p₄ * delta p₁ p₃ p₄ * delta p₂ p₃ p₄) ^ 2 := by
  by_cases h123 : delta p₁ p₂ p₃ = 0
  · have hrow0 : ∀ j : Fin 3, frameMatrix p₁ p₂ p₃ p₄ 0 j = 0 := by
      intro j
      fin_cases j <;> simp [h123]
    rw [Matrix.det_eq_zero_of_row_eq_zero 0 hrow0, h123]
    ring
  · have hmul := congrArg Matrix.det (frameMatrix_mul_deltaMat p₁ p₂ p₃ p₄)
    rw [Matrix.det_mul] at hmul
    change (frameMatrix p₁ p₂ p₃ p₄).det * delta p₁ p₂ p₃ = _ at hmul
    conv at hmul => rhs; rw [Matrix.det_fin_three]; simp only [Matrix.of_apply]
    apply mul_right_cancel₀ h123
    rw [hmul]
    ring

private lemma projActMat_fix_four_points_eq_scalar {h : Matrix (Fin 3) (Fin 3) ℝ}
    (hs1 : projDenom h (0, -1) ≠ 0) (hs2 : projDenom h (1, 1) ≠ 0)
    (hs3 : projDenom h (1, 0) ≠ 0) (hs4 : projDenom h (0, 0) ≠ 0)
    (hf1 : projActMat h (0, -1) = (0, -1)) (hf2 : projActMat h (1, 1) = (1, 1))
    (hf3 : projActMat h (1, 0) = (1, 0)) (hf4 : projActMat h (0, 0) = (0, 0)) :
    ∃ c : ℝˣ, h = (c : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  have h4x : h 0 2 = 0 := by
    have := congrArg Prod.fst hf4
    simp only [projActMat_fst, projDenom, mul_zero, add_zero, zero_add] at this hs4
    exact (div_eq_zero_iff.mp this).resolve_right hs4
  have h4y : h 1 2 = 0 := by
    have := congrArg Prod.snd hf4
    simp only [projActMat_snd, projDenom, mul_zero, add_zero, zero_add] at this hs4
    exact (div_eq_zero_iff.mp this).resolve_right hs4
  have h22 : h 2 2 ≠ 0 := by
    simpa [projDenom] using hs4
  have h3x : h 0 0 = h 2 0 + h 2 2 := by
    have := congrArg Prod.fst hf3
    simp only [projActMat_fst, projDenom, mul_one, mul_zero, add_zero, h4x] at this hs3
    exact (div_eq_one_iff_eq hs3).mp this
  have h3y : h 1 0 = 0 := by
    have := congrArg Prod.snd hf3
    simp only [projActMat_snd, projDenom, mul_one, mul_zero, add_zero, h4y] at this hs3
    exact (div_eq_zero_iff.mp this).resolve_right hs3
  have h1x : h 0 1 = 0 := by
    have := congrArg Prod.fst hf1
    simp only [projActMat_fst, projDenom, mul_zero, zero_add, h4x, add_zero] at this hs1
    have hnum : h 0 1 * (-1) = 0 := (div_eq_zero_iff.mp this).resolve_right hs1
    linarith
  have h1y : h 1 1 = -h 2 1 + h 2 2 := by
    have := congrArg Prod.snd hf1
    simp only [projActMat_snd, projDenom, mul_zero, zero_add, h4y, add_zero] at this hs1
    have hnum : h 1 1 * (-1) = (-1) * (h 2 1 * (-1) + h 2 2) := (div_eq_iff hs1).mp this
    linarith
  have h2x : h 0 0 = h 2 0 + h 2 1 + h 2 2 := by
    have := congrArg Prod.fst hf2
    simp only [projActMat_fst, projDenom, mul_one, h1x, h4x, add_zero] at this hs2
    exact (div_eq_one_iff_eq hs2).mp this
  have h2y : h 1 1 = h 2 0 + h 2 1 + h 2 2 := by
    have := congrArg Prod.snd hf2
    simp only [projActMat_snd, projDenom, mul_one, h3y, h4y, zero_add, add_zero] at this hs2
    exact (div_eq_one_iff_eq hs2).mp this
  have h21 : h 2 1 = 0 := by linarith
  have h20 : h 2 0 = 0 := by linarith
  have h00 : h 0 0 = h 2 2 := by linarith
  have h11 : h 1 1 = h 2 2 := by linarith
  refine ⟨Units.mk0 (h 2 2) h22, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h00, h11, h1x, h4x, h3y, h4y, h20, h21]

/-- Any `3 × 3` matrix sending `p₁, p₂, p₃, p₄` (in general position) with nonzero projective
denominators to `(0, -1), (1, 1), (1, 0), (0, 0)` is a nonzero scalar multiple of
`frameMatrix p₁ p₂ p₃ p₄`. -/
theorem frameMatrix_unique_scalar {p₁ p₂ p₃ p₄ : ℝ × ℝ}
    (hp : IsGeneralPosition4 p₁ p₂ p₃ p₄)
    {g : Matrix (Fin 3) (Fin 3) ℝ}
    (hs1 : projDenom g p₁ ≠ 0) (hs2 : projDenom g p₂ ≠ 0)
    (hs3 : projDenom g p₃ ≠ 0) (hs4 : projDenom g p₄ ≠ 0)
    (hm1 : projActMat g p₁ = (0, -1)) (hm2 : projActMat g p₂ = (1, 1))
    (hm3 : projActMat g p₃ = (1, 0)) (hm4 : projActMat g p₄ = (0, 0)) :
    ∃ c : ℝˣ, g = (c : ℝ) • frameMatrix p₁ p₂ p₃ p₄ := by
  set F := frameMatrix p₁ p₂ p₃ p₄
  have hFdet : F.det ≠ 0 := by
    rw [det_frameMatrix]
    rcases hp with ⟨h123, h124, h134, h234⟩
    exact neg_ne_zero.mpr (pow_ne_zero 2
      (mul_ne_zero (mul_ne_zero (mul_ne_zero h123 h124) h134) h234))
  have hF1 : projDenom F p₁ ≠ 0 := by
    rw [projDenom_frameMatrix_p1]
    exact mul_ne_zero (mul_ne_zero hp.1 hp.2.1) hp.2.2.1
  have hF2 : projDenom F p₂ ≠ 0 := by
    rw [projDenom_frameMatrix_p2]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hp.1 hp.2.1) hp.2.2.2)
  have hF3 : projDenom F p₃ ≠ 0 := by
    rw [projDenom_frameMatrix_p3]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hp.1 hp.2.2.1) hp.2.2.2)
  have hF4 : projDenom F p₄ ≠ 0 := by
    rw [projDenom_frameMatrix_p4]
    exact mul_ne_zero (mul_ne_zero hp.2.1 hp.2.2.1) hp.2.2.2
  set h := g * F⁻¹
  have hinv_mul : F⁻¹ * F = 1 := Matrix.nonsing_inv_mul F (isUnit_iff_ne_zero.mpr hFdet)
  have hhF : h * F = g := by simp [h, Matrix.mul_assoc, hinv_mul]
  have hden : ∀ p, projDenom F p ≠ 0 → projDenom g p ≠ 0 → projDenom h (projActMat F p) ≠ 0 := by
    intro p hFp hgp
    have hmul := projDenom_mul (g := h) (h := F) (p := p) hFp
    rw [hhF] at hmul
    intro h0
    rw [h0, zero_mul] at hmul
    exact hgp hmul
  have hfix : ∀ p q, projDenom F p ≠ 0 → projDenom g p ≠ 0 →
      projActMat F p = q → projActMat g p = q → projActMat h q = q := by
    intro p q hFp hgp hFq hgq
    have hhq : projDenom h (projActMat F p) ≠ 0 := hden p hFp hgp
    have hact := projActMat_mul (g := h) (h := F) (p := p) hFp hhq
    rw [hhF, hFq, hgq] at hact
    exact hact.symm
  have hs1' : projDenom h (0, -1) ≠ 0 :=
    frameMatrix_mul_vec_p1 hp ▸ hden p₁ hF1 hs1
  have hs2' : projDenom h (1, 1) ≠ 0 :=
    frameMatrix_mul_vec_p2 hp ▸ hden p₂ hF2 hs2
  have hs3' : projDenom h (1, 0) ≠ 0 :=
    frameMatrix_mul_vec_p3 hp ▸ hden p₃ hF3 hs3
  have hs4' : projDenom h (0, 0) ≠ 0 :=
    frameMatrix_mul_vec_p4 hp ▸ hden p₄ hF4 hs4
  have hf1 : projActMat h (0, -1) = (0, -1) :=
    hfix p₁ (0, -1) hF1 hs1 (frameMatrix_mul_vec_p1 hp) hm1
  have hf2 : projActMat h (1, 1) = (1, 1) :=
    hfix p₂ (1, 1) hF2 hs2 (frameMatrix_mul_vec_p2 hp) hm2
  have hf3 : projActMat h (1, 0) = (1, 0) :=
    hfix p₃ (1, 0) hF3 hs3 (frameMatrix_mul_vec_p3 hp) hm3
  have hf4 : projActMat h (0, 0) = (0, 0) :=
    hfix p₄ (0, 0) hF4 hs4 (frameMatrix_mul_vec_p4 hp) hm4
  obtain ⟨c, hc⟩ := projActMat_fix_four_points_eq_scalar hs1' hs2' hs3' hs4' hf1 hf2 hf3 hf4
  refine ⟨c, ?_⟩
  calc
    g = h * F := hhF.symm
    _ = ((c : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) * F := by rw [hc]
    _ = (c : ℝ) • F := by rw [Matrix.smul_mul, Matrix.one_mul]

/-- The moving frame element in `GL (Fin 3) ℝ` for four points in general position. -/
def frameGL {p₁ p₂ p₃ p₄ : ℝ × ℝ} (h : IsGeneralPosition4 p₁ p₂ p₃ p₄) :
    GL (Fin 3) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (frameMatrix p₁ p₂ p₃ p₄) <| by
    rw [det_frameMatrix]
    rcases h with ⟨h123, h124, h134, h234⟩
    exact neg_ne_zero.mpr (pow_ne_zero 2
      (mul_ne_zero (mul_ne_zero (mul_ne_zero h123 h124) h134) h234))

@[simp]
lemma frameGL_val {p₁ p₂ p₃ p₄ : ℝ × ℝ} (h : IsGeneralPosition4 p₁ p₂ p₃ p₄) :
    (frameGL h).val = frameMatrix p₁ p₂ p₃ p₄ := by
  rfl

/-- The moving frame element in `PGL(Fin 3, ℝ)` for four points in general position. -/
def framePGL {p₁ p₂ p₃ p₄ : ℝ × ℝ} (h : IsGeneralPosition4 p₁ p₂ p₃ p₄) :
    PGL(Fin 3, ℝ) :=
  ProjGenLinGroup.mk (frameGL h)

lemma framePGL_def {p₁ p₂ p₃ p₄ : ℝ × ℝ} (h : IsGeneralPosition4 p₁ p₂ p₃ p₄) :
    framePGL h = ProjGenLinGroup.mk (frameGL h) := by
  rfl

/-- General position is preserved by any `g ∈ GL (Fin 3) ℝ` whose denominators do not vanish
at `p₁, p₂, p₃, p₄`. -/
lemma isGeneralPosition4_projActMat {p₁ p₂ p₃ p₄ : ℝ × ℝ}
    (hp : IsGeneralPosition4 p₁ p₂ p₃ p₄) {g : GL (Fin 3) ℝ}
    (hs1 : projDenom g.val p₁ ≠ 0) (hs2 : projDenom g.val p₂ ≠ 0)
    (hs3 : projDenom g.val p₃ ≠ 0) (hs4 : projDenom g.val p₄ ≠ 0) :
    IsGeneralPosition4 (projActMat g.val p₁) (projActMat g.val p₂)
      (projActMat g.val p₃) (projActMat g.val p₄) := by
  have hgdet : g.val.det ≠ 0 := by
    have hdet : IsUnit g.val.det := (Matrix.isUnit_iff_isUnit_det g.val).mp g.isUnit
    exact hdet.ne_zero
  rcases hp with ⟨h123, h124, h134, h234⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [delta_projActMat g.val p₁ p₂ p₃ hs1 hs2 hs3]
    exact mul_ne_zero (div_ne_zero hgdet (mul_ne_zero (mul_ne_zero hs1 hs2) hs3)) h123
  · rw [delta_projActMat g.val p₁ p₂ p₄ hs1 hs2 hs4]
    exact mul_ne_zero (div_ne_zero hgdet (mul_ne_zero (mul_ne_zero hs1 hs2) hs4)) h124
  · rw [delta_projActMat g.val p₁ p₃ p₄ hs1 hs3 hs4]
    exact mul_ne_zero (div_ne_zero hgdet (mul_ne_zero (mul_ne_zero hs1 hs3) hs4)) h134
  · rw [delta_projActMat g.val p₂ p₃ p₄ hs2 hs3 hs4]
    exact mul_ne_zero (div_ne_zero hgdet (mul_ne_zero (mul_ne_zero hs2 hs3) hs4)) h234

/-- Right equivariance of the `PGL(Fin 3, ℝ)` moving frame:
`ρ(g · p) = ρ(p) · g⁻¹` in `PGL(Fin 3, ℝ)`. -/
theorem framePGL_right_equivariant {p₁ p₂ p₃ p₄ : ℝ × ℝ}
    (hp : IsGeneralPosition4 p₁ p₂ p₃ p₄) (g : GL (Fin 3) ℝ)
    (hs1 : projDenom g.val p₁ ≠ 0) (hs2 : projDenom g.val p₂ ≠ 0)
    (hs3 : projDenom g.val p₃ ≠ 0) (hs4 : projDenom g.val p₄ ≠ 0) :
    ∃ hgp : IsGeneralPosition4 (projActMat g.val p₁) (projActMat g.val p₂)
        (projActMat g.val p₃) (projActMat g.val p₄),
      framePGL hgp = framePGL hp * (ProjGenLinGroup.mk g)⁻¹ := by
  have hgp := isGeneralPosition4_projActMat hp hs1 hs2 hs3 hs4
  refine ⟨hgp, ?_⟩
  set F := frameGL hp
  set A := F * g⁻¹
  have hAg : A.val * g.val = F.val := by
    change (F.val * (g⁻¹).val) * g.val = F.val
    rw [Matrix.mul_assoc]
    have hmul : (g⁻¹).val * g.val = 1 := Units.inv_mul g
    rw [hmul, Matrix.mul_one]
  have hF1 : projDenom F.val p₁ ≠ 0 := by
    rw [frameGL_val, projDenom_frameMatrix_p1]
    exact mul_ne_zero (mul_ne_zero hp.1 hp.2.1) hp.2.2.1
  have hF2 : projDenom F.val p₂ ≠ 0 := by
    rw [frameGL_val, projDenom_frameMatrix_p2]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hp.1 hp.2.1) hp.2.2.2)
  have hF3 : projDenom F.val p₃ ≠ 0 := by
    rw [frameGL_val, projDenom_frameMatrix_p3]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hp.1 hp.2.2.1) hp.2.2.2)
  have hF4 : projDenom F.val p₄ ≠ 0 := by
    rw [frameGL_val, projDenom_frameMatrix_p4]
    exact mul_ne_zero (mul_ne_zero hp.2.1 hp.2.2.1) hp.2.2.2
  have hAden : ∀ p, projDenom g.val p ≠ 0 → projDenom F.val p ≠ 0 →
      projDenom A.val (projActMat g.val p) ≠ 0 := by
    intro p hgp' hFp'
    have hmul := projDenom_mul (g := A.val) (h := g.val) (p := p) hgp'
    rw [hAg] at hmul
    intro h0
    rw [h0, zero_mul] at hmul
    exact hFp' hmul
  have hAact : ∀ p, projDenom g.val p ≠ 0 → projDenom F.val p ≠ 0 →
      projActMat A.val (projActMat g.val p) = projActMat F.val p := by
    intro p hgp' hFp'
    have h := projActMat_mul (g := A.val) (h := g.val) (p := p) hgp' (hAden p hgp' hFp')
    rw [hAg] at h
    exact h.symm
  have hA1 := hAden p₁ hs1 hF1
  have hA2 := hAden p₂ hs2 hF2
  have hA3 := hAden p₃ hs3 hF3
  have hA4 := hAden p₄ hs4 hF4
  obtain ⟨c, hc⟩ := frameMatrix_unique_scalar hgp hA1 hA2 hA3 hA4
    ((hAact p₁ hs1 hF1).trans (frameMatrix_mul_vec_p1 hp))
    ((hAact p₂ hs2 hF2).trans (frameMatrix_mul_vec_p2 hp))
    ((hAact p₃ hs3 hF3).trans (frameMatrix_mul_vec_p3 hp))
    ((hAact p₄ hs4 hF4).trans (frameMatrix_mul_vec_p4 hp))
  rw [framePGL_def, framePGL_def, ← map_inv, ← map_mul]
  symm
  rw [ProjGenLinGroup.mk_eq_mk_iff]
  refine ⟨c⁻¹, ?_⟩
  apply Units.ext
  rw [gl_mul_scalar_val]
  change ((c⁻¹ : ℝˣ) : ℝ) • A.val = (frameGL hgp).val
  rw [hc, frameGL_val, smul_smul, Units.val_inv_eq_inv_val, inv_mul_cancel₀ c.ne_zero, one_smul]

/-! ### Section 3.2: Invariantized Coordinates and Fundamental Absolute Invariants -/

/-- The first fundamental joint projective absolute invariant `I_q^{(1)}`. -/
def projInvI1 (p₁ p₂ p₃ p₄ q : ℝ × ℝ) : ℝ :=
  (delta p₁ p₃ p₄ * delta p₁ p₂ p₄ * delta p₂ p₃ q) /
    (delta p₂ p₃ p₄ * delta p₁ p₂ p₃ * delta p₁ p₄ q)

lemma projInvI1_def (p₁ p₂ p₃ p₄ q : ℝ × ℝ) :
    projInvI1 p₁ p₂ p₃ p₄ q =
      (delta p₁ p₃ p₄ * delta p₁ p₂ p₄ * delta p₂ p₃ q) /
        (delta p₂ p₃ p₄ * delta p₁ p₂ p₃ * delta p₁ p₄ q) := by
  rfl

/-- The second fundamental joint projective absolute invariant `I_q^{(2)}`. -/
def projInvI2 (p₁ p₂ p₃ p₄ q : ℝ × ℝ) : ℝ :=
  (delta p₂ p₃ p₄ * delta p₁ p₄ q) / (delta p₁ p₂ p₄ * delta p₃ p₄ q)

lemma projInvI2_def (p₁ p₂ p₃ p₄ q : ℝ × ℝ) :
    projInvI2 p₁ p₂ p₃ p₄ q =
      (delta p₂ p₃ p₄ * delta p₁ p₄ q) / (delta p₁ p₂ p₄ * delta p₃ p₄ q) := by
  rfl

/-- Reciprocal identity `ι(x_i)⁻¹ = 1 + I_i^{(1)}`. -/
theorem inv_frameMatrix_projAct_fst {p₁ p₂ p₃ p₄ q : ℝ × ℝ}
    (h123 : delta p₁ p₂ p₃ ≠ 0) (h234 : delta p₂ p₃ p₄ ≠ 0) (h14q : delta p₁ p₄ q ≠ 0)
    (hmix : mixedComb p₁ p₂ p₃ p₄ q ≠ 0) :
    (projActMat (frameMatrix p₁ p₂ p₃ p₄) q).1⁻¹ = 1 + projInvI1 p₁ p₂ p₃ p₄ q := by
  have hden : delta p₂ p₃ p₄ * delta p₁ p₂ p₃ * delta p₁ p₄ q ≠ 0 :=
    mul_ne_zero (mul_ne_zero h234 h123) h14q
  have hfst : (projActMat (frameMatrix p₁ p₂ p₃ p₄) q).1 ≠ 0 := by
    rw [frameMatrix_projAct_fifth]
    exact div_ne_zero hden hmix
  rw [← one_div, div_eq_iff hfst, frameMatrix_projAct_fifth, projInvI1]
  field_simp [hden, hmix]
  rw [mixedComb]

/-- Ratio identity `ι(x_i) / ι(y_i) = -I_i^{(2)}`. -/
theorem div_frameMatrix_projAct_fst_snd {p₁ p₂ p₃ p₄ q : ℝ × ℝ}
    (h123 : delta p₁ p₂ p₃ ≠ 0) (h124 : delta p₁ p₂ p₄ ≠ 0)
    (h34q : delta p₃ p₄ q ≠ 0) (hmix : mixedComb p₁ p₂ p₃ p₄ q ≠ 0) :
    (projActMat (frameMatrix p₁ p₂ p₃ p₄) q).1 /
      (projActMat (frameMatrix p₁ p₂ p₃ p₄) q).2 = -projInvI2 p₁ p₂ p₃ p₄ q := by
  rw [frameMatrix_projAct_fifth, projInvI2]
  field_simp [h123, h124, h34q, hmix]

/-- Explicit recovery of the invariantized first coordinate `ι(x_i)` from `I_i^{(1)}`. -/
theorem frameMatrix_projAct_fst_eq_inv {p₁ p₂ p₃ p₄ q : ℝ × ℝ}
    (h123 : delta p₁ p₂ p₃ ≠ 0) (h234 : delta p₂ p₃ p₄ ≠ 0) (h14q : delta p₁ p₄ q ≠ 0)
    (hmix : mixedComb p₁ p₂ p₃ p₄ q ≠ 0) :
    (projActMat (frameMatrix p₁ p₂ p₃ p₄) q).1 = (1 + projInvI1 p₁ p₂ p₃ p₄ q)⁻¹ := by
  rw [← inv_frameMatrix_projAct_fst h123 h234 h14q hmix, inv_inv]

/-- Recovery of the invariantized second coordinate `ι(y_i)` from `(I_i^{(1)}, I_i^{(2)})`. -/
theorem frameMatrix_projAct_snd_eq_inv {p₁ p₂ p₃ p₄ q : ℝ × ℝ}
    (h123 : delta p₁ p₂ p₃ ≠ 0) (h124 : delta p₁ p₂ p₄ ≠ 0) (h234 : delta p₂ p₃ p₄ ≠ 0)
    (h14q : delta p₁ p₄ q ≠ 0) (h34q : delta p₃ p₄ q ≠ 0)
    (hmix : mixedComb p₁ p₂ p₃ p₄ q ≠ 0) :
    (projActMat (frameMatrix p₁ p₂ p₃ p₄) q).2 =
      -((1 + projInvI1 p₁ p₂ p₃ p₄ q) * projInvI2 p₁ p₂ p₃ p₄ q)⁻¹ := by
  have h1 := frameMatrix_projAct_fst_eq_inv h123 h234 h14q hmix
  have h2 := div_frameMatrix_projAct_fst_snd h123 h124 h34q hmix
  have hy : (projActMat (frameMatrix p₁ p₂ p₃ p₄) q).2 ≠ 0 := by
    rw [frameMatrix_projAct_fifth]
    exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero h124 h123) h34q)) hmix
  have hI2 : projInvI2 p₁ p₂ p₃ p₄ q ≠ 0 := by
    rw [projInvI2]
    exact div_ne_zero (mul_ne_zero h234 h14q) (mul_ne_zero h124 h34q)
  have h1plus : 1 + projInvI1 p₁ p₂ p₃ p₄ q ≠ 0 := by
    rw [← inv_frameMatrix_projAct_fst h123 h234 h14q hmix]
    rw [frameMatrix_projAct_fifth]
    exact inv_ne_zero (div_ne_zero (mul_ne_zero (mul_ne_zero h234 h123) h14q) hmix)
  have hmul : (projActMat (frameMatrix p₁ p₂ p₃ p₄) q).1 =
      -projInvI2 p₁ p₂ p₃ p₄ q * (projActMat (frameMatrix p₁ p₂ p₃ p₄) q).2 :=
    (div_eq_iff hy).mp h2
  rw [h1] at hmul
  have hstep : ((1 + projInvI1 p₁ p₂ p₃ p₄ q) * projInvI2 p₁ p₂ p₃ p₄ q) *
      (projActMat (frameMatrix p₁ p₂ p₃ p₄) q).2 = -1 := by
    calc
      ((1 + projInvI1 p₁ p₂ p₃ p₄ q) * projInvI2 p₁ p₂ p₃ p₄ q) *
          (projActMat (frameMatrix p₁ p₂ p₃ p₄) q).2
        = -(1 + projInvI1 p₁ p₂ p₃ p₄ q) *
            (-projInvI2 p₁ p₂ p₃ p₄ q * (projActMat (frameMatrix p₁ p₂ p₃ p₄) q).2) := by ring
      _ = -(1 + projInvI1 p₁ p₂ p₃ p₄ q) * (1 + projInvI1 p₁ p₂ p₃ p₄ q)⁻¹ := by rw [← hmul]
      _ = -1 := by rw [neg_mul, mul_inv_cancel₀ h1plus]
  have hprod : (1 + projInvI1 p₁ p₂ p₃ p₄ q) * projInvI2 p₁ p₂ p₃ p₄ q ≠ 0 :=
    mul_ne_zero h1plus hI2
  apply mul_left_cancel₀ hprod
  rw [hstep, mul_neg, mul_inv_cancel₀ hprod]

/-- Exact `PGL(3, ℝ)` invariance of the first fundamental absolute invariant `I_q^{(1)}`. -/
theorem projInvI1_projActMat {g : Matrix (Fin 3) (Fin 3) ℝ} (hgdet : g.det ≠ 0)
    {p₁ p₂ p₃ p₄ q : ℝ × ℝ}
    (hs1 : projDenom g p₁ ≠ 0) (hs2 : projDenom g p₂ ≠ 0)
    (hs3 : projDenom g p₃ ≠ 0) (hs4 : projDenom g p₄ ≠ 0) (hsq : projDenom g q ≠ 0)
    (h123 : delta p₁ p₂ p₃ ≠ 0) (h234 : delta p₂ p₃ p₄ ≠ 0) (h14q : delta p₁ p₄ q ≠ 0) :
    projInvI1 (projActMat g p₁) (projActMat g p₂) (projActMat g p₃) (projActMat g p₄)
        (projActMat g q) =
      projInvI1 p₁ p₂ p₃ p₄ q := by
  simp only [projInvI1,
    delta_projActMat g p₁ p₃ p₄ hs1 hs3 hs4,
    delta_projActMat g p₁ p₂ p₄ hs1 hs2 hs4,
    delta_projActMat g p₂ p₃ q hs2 hs3 hsq,
    delta_projActMat g p₂ p₃ p₄ hs2 hs3 hs4,
    delta_projActMat g p₁ p₂ p₃ hs1 hs2 hs3,
    delta_projActMat g p₁ p₄ q hs1 hs4 hsq]
  field_simp [hgdet, hs1, hs2, hs3, hs4, hsq, h123, h234, h14q]

/-- Exact `PGL(3, ℝ)` invariance of the second fundamental absolute invariant `I_q^{(2)}`. -/
theorem projInvI2_projActMat {g : Matrix (Fin 3) (Fin 3) ℝ} (hgdet : g.det ≠ 0)
    {p₁ p₂ p₃ p₄ q : ℝ × ℝ}
    (hs1 : projDenom g p₁ ≠ 0) (hs2 : projDenom g p₂ ≠ 0)
    (hs3 : projDenom g p₃ ≠ 0) (hs4 : projDenom g p₄ ≠ 0) (hsq : projDenom g q ≠ 0)
    (h124 : delta p₁ p₂ p₄ ≠ 0) (h34q : delta p₃ p₄ q ≠ 0) :
    projInvI2 (projActMat g p₁) (projActMat g p₂) (projActMat g p₃) (projActMat g p₄)
        (projActMat g q) =
      projInvI2 p₁ p₂ p₃ p₄ q := by
  simp only [projInvI2,
    delta_projActMat g p₂ p₃ p₄ hs2 hs3 hs4,
    delta_projActMat g p₁ p₄ q hs1 hs4 hsq,
    delta_projActMat g p₁ p₂ p₄ hs1 hs2 hs4,
    delta_projActMat g p₃ p₄ q hs3 hs4 hsq]
  field_simp [hgdet, hs1, hs2, hs3, hs4, hsq, h124, h34q]

/-- The canonical 4-point cross-section configuration `K_4 = ((0,-1), (1,1), (1,0), (0,0))`. -/
def crossSection4 : Fin 4 → ℝ × ℝ :=
  ![(0, -1), (1, 1), (1, 0), (0, 0)]

@[simp]
lemma crossSection4_0 : crossSection4 0 = (0, -1) := by rfl
@[simp]
lemma crossSection4_1 : crossSection4 1 = (1, 1) := by rfl
@[simp]
lemma crossSection4_2 : crossSection4 2 = (1, 0) := by rfl
@[simp]
lemma crossSection4_3 : crossSection4 3 = (0, 0) := by rfl

/-- For `n = 4`, there are no nonconstant joint absolute projective invariants: any
`GL(3, ℝ)`-invariant function takes the constant value `F crossSection4` on all
general-position 4-point configurations. -/
theorem invariant_four_points_eq_const (F : (Fin 4 → ℝ × ℝ) → ℝ)
    (hF : ∀ (g : GL (Fin 3) ℝ) (x : Fin 4 → ℝ × ℝ),
      (∀ i : Fin 4, projDenom g.val (x i) ≠ 0) → F (diagProjActMat g.val x) = F x)
    {x : Fin 4 → ℝ × ℝ} (hx : IsGeneralPosition4 (x 0) (x 1) (x 2) (x 3)) :
    F x = F crossSection4 := by
  have hden : ∀ i : Fin 4, projDenom (frameGL hx).val (x i) ≠ 0 := by
    refine forall_fin4 ?_ ?_ ?_ ?_
    · rw [frameGL_val, projDenom_frameMatrix_p1]
      exact mul_ne_zero (mul_ne_zero hx.1 hx.2.1) hx.2.2.1
    · rw [frameGL_val, projDenom_frameMatrix_p2]
      exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hx.1 hx.2.1) hx.2.2.2)
    · rw [frameGL_val, projDenom_frameMatrix_p3]
      exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hx.1 hx.2.2.1) hx.2.2.2)
    · rw [frameGL_val, projDenom_frameMatrix_p4]
      exact mul_ne_zero (mul_ne_zero hx.2.1 hx.2.2.1) hx.2.2.2
  have hact : diagProjActMat (frameGL hx).val x = crossSection4 := by
    funext i
    revert i
    refine forall_fin4 ?_ ?_ ?_ ?_
    · rw [diagProjActMat_apply, frameGL_val, crossSection4_0]
      exact frameMatrix_mul_vec_p1 hx
    · rw [diagProjActMat_apply, frameGL_val, crossSection4_1]
      exact frameMatrix_mul_vec_p2 hx
    · rw [diagProjActMat_apply, frameGL_val, crossSection4_2]
      exact frameMatrix_mul_vec_p3 hx
    · rw [diagProjActMat_apply, frameGL_val, crossSection4_3]
      exact frameMatrix_mul_vec_p4 hx
  rw [← hF (frameGL hx) x hden, hact]

/-- Reconstructs a normalized `n`-point configuration (with the first 4 points on `K_4`) from
the `n - 4` pairs of fundamental invariants `(I_i^{(1)}, I_i^{(2)})` for `i ≥ 4`. -/
def normalizedFromInvariants {n : ℕ} (I : Fin (n - 4) → ℝ × ℝ) : Fin n → ℝ × ℝ :=
  fun i ↦
    if i.val = 0 then (0, -1)
    else if i.val = 1 then (1, 1)
    else if i.val = 2 then (1, 0)
    else if i.val = 3 then (0, 0)
    else if h : 4 ≤ i.val then
      let k : Fin (n - 4) := ⟨i.val - 4, Nat.sub_lt_sub_right h i.isLt⟩
      ((1 + (I k).1)⁻¹, -((1 + (I k).1) * (I k).2)⁻¹)
    else (0, 0)

theorem normalizedFromInvariants_def {n : ℕ} (I : Fin (n - 4) → ℝ × ℝ) :
    normalizedFromInvariants I = fun i : Fin n ↦
      if i.val = 0 then (0, -1)
      else if i.val = 1 then (1, 1)
      else if i.val = 2 then (1, 0)
      else if i.val = 3 then (0, 0)
      else if h : 4 ≤ i.val then
        let k : Fin (n - 4) := ⟨i.val - 4, Nat.sub_lt_sub_right h i.isLt⟩
        ((1 + (I k).1)⁻¹, -((1 + (I k).1) * (I k).2)⁻¹)
      else (0, 0) := by
  rfl

/-- Applying the canonical `frameGL hx` transformation sends a generic `n`-point configuration
`x` (`n ≥ 4`) directly to `normalizedFromInvariants` evaluated on `(projInvI1, projInvI2)`. -/
theorem diagProjActMat_frameGL_eq_normalizedFromInvariants {n : ℕ} (_hn : 4 ≤ n)
    {x : Fin n → ℝ × ℝ}
    (hx : IsGeneralPosition4 (x ⟨0, by omega⟩) (x ⟨1, by omega⟩)
      (x ⟨2, by omega⟩) (x ⟨3, by omega⟩))
    (h14 : ∀ k : Fin (n - 4),
      delta (x ⟨0, by omega⟩) (x ⟨3, by omega⟩) (x ⟨k.val + 4, by omega⟩) ≠ 0)
    (h34 : ∀ k : Fin (n - 4),
      delta (x ⟨2, by omega⟩) (x ⟨3, by omega⟩) (x ⟨k.val + 4, by omega⟩) ≠ 0)
    (hmix : ∀ k : Fin (n - 4),
      mixedComb (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) (x ⟨2, by omega⟩) (x ⟨3, by omega⟩)
        (x ⟨k.val + 4, by omega⟩) ≠ 0) :
    diagProjActMat (frameGL hx).val x =
      normalizedFromInvariants fun k : Fin (n - 4) ↦
        (projInvI1 (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) (x ⟨2, by omega⟩) (x ⟨3, by omega⟩)
            (x ⟨k.val + 4, by omega⟩),
          projInvI2 (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) (x ⟨2, by omega⟩) (x ⟨3, by omega⟩)
            (x ⟨k.val + 4, by omega⟩)) := by
  funext i
  rw [diagProjActMat_apply, frameGL_val]
  by_cases h0 : i.val = 0
  · have hi : i = ⟨0, by omega⟩ := Fin.ext h0
    simp only [normalizedFromInvariants, h0, ↓reduceIte]
    rw [hi]
    exact frameMatrix_mul_vec_p1 hx
  · by_cases h1 : i.val = 1
    · have hi : i = ⟨1, by omega⟩ := Fin.ext h1
      simp only [normalizedFromInvariants, h1, ↓reduceIte]
      rw [hi]
      exact frameMatrix_mul_vec_p2 hx
    · by_cases h2 : i.val = 2
      · have hi : i = ⟨2, by omega⟩ := Fin.ext h2
        simp only [normalizedFromInvariants, h2, ↓reduceIte]
        rw [hi]
        exact frameMatrix_mul_vec_p3 hx
      · by_cases h3 : i.val = 3
        · have hi : i = ⟨3, by omega⟩ := Fin.ext h3
          simp only [normalizedFromInvariants, h3, ↓reduceIte]
          rw [hi]
          exact frameMatrix_mul_vec_p4 hx
        · have h4 : 4 ≤ i.val := by omega
          let k : Fin (n - 4) := ⟨i.val - 4, Nat.sub_lt_sub_right h4 i.isLt⟩
          have hi : x i = x ⟨k.val + 4, by omega⟩ :=
            congrArg x (Fin.ext (by dsimp [k]; omega))
          simp only [normalizedFromInvariants, h0, h1, h2, h3, h4, ↓reduceDIte, ↓reduceIte]
          rw [hi]
          ext
          · exact frameMatrix_projAct_fst_eq_inv hx.1 hx.2.2.2 (h14 k) (hmix k)
          · exact frameMatrix_projAct_snd_eq_inv hx.1 hx.2.1 hx.2.2.2 (h14 k) (h34 k) (hmix k)

/-- Generation of joint absolute invariants for `n ≥ 4`: any `GL(3, ℝ)`-invariant function
`F : (Fin n → ℝ × ℝ) → ℝ` factors explicitly through the `2(n - 4)` fundamental invariants
`(projInvI1, projInvI2)` on generic configurations. -/
theorem invariant_factors_through_projInvs {n : ℕ} (hn : 4 ≤ n)
    (F : (Fin n → ℝ × ℝ) → ℝ)
    (hF : ∀ (g : GL (Fin 3) ℝ) (x : Fin n → ℝ × ℝ),
      (∀ i : Fin n, projDenom g.val (x i) ≠ 0) → F (diagProjActMat g.val x) = F x)
    {x : Fin n → ℝ × ℝ}
    (hx : IsGeneralPosition4 (x ⟨0, by omega⟩) (x ⟨1, by omega⟩)
      (x ⟨2, by omega⟩) (x ⟨3, by omega⟩))
    (h14 : ∀ k : Fin (n - 4),
      delta (x ⟨0, by omega⟩) (x ⟨3, by omega⟩) (x ⟨k.val + 4, by omega⟩) ≠ 0)
    (h34 : ∀ k : Fin (n - 4),
      delta (x ⟨2, by omega⟩) (x ⟨3, by omega⟩) (x ⟨k.val + 4, by omega⟩) ≠ 0)
    (hmix : ∀ k : Fin (n - 4),
      mixedComb (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) (x ⟨2, by omega⟩) (x ⟨3, by omega⟩)
        (x ⟨k.val + 4, by omega⟩) ≠ 0) :
    F x = F (normalizedFromInvariants fun k : Fin (n - 4) ↦
      (projInvI1 (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) (x ⟨2, by omega⟩) (x ⟨3, by omega⟩)
          (x ⟨k.val + 4, by omega⟩),
        projInvI2 (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) (x ⟨2, by omega⟩) (x ⟨3, by omega⟩)
          (x ⟨k.val + 4, by omega⟩))) := by
  have hden : ∀ i : Fin n, projDenom (frameGL hx).val (x i) ≠ 0 := by
    intro i
    rw [frameGL_val]
    by_cases h0 : i.val = 0
    · have hi : i = ⟨0, by omega⟩ := Fin.ext h0
      rw [hi, projDenom_frameMatrix_p1]
      exact mul_ne_zero (mul_ne_zero hx.1 hx.2.1) hx.2.2.1
    · by_cases h1 : i.val = 1
      · have hi : i = ⟨1, by omega⟩ := Fin.ext h1
        rw [hi, projDenom_frameMatrix_p2]
        exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hx.1 hx.2.1) hx.2.2.2)
      · by_cases h2 : i.val = 2
        · have hi : i = ⟨2, by omega⟩ := Fin.ext h2
          rw [hi, projDenom_frameMatrix_p3]
          exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hx.1 hx.2.2.1) hx.2.2.2)
        · by_cases h3 : i.val = 3
          · have hi : i = ⟨3, by omega⟩ := Fin.ext h3
            rw [hi, projDenom_frameMatrix_p4]
            exact mul_ne_zero (mul_ne_zero hx.2.1 hx.2.2.1) hx.2.2.2
          · have h4 : 4 ≤ i.val := by omega
            let k : Fin (n - 4) := ⟨i.val - 4, by omega⟩
            have hi : i = ⟨k.val + 4, by omega⟩ := Fin.ext (by simp [k]; omega)
            rw [hi, projDenom_frameMatrix]
            exact hmix k
  rw [← hF (frameGL hx) x hden,
    diagProjActMat_frameGL_eq_normalizedFromInvariants hn hx h14 h34 hmix]

end

end Papers.arxiv_2601_06660
