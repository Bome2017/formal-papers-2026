module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gérard Letac, Mauro Piccioni, Jacek
   Wesołowski, "GIG random matrices and a Yang-Baxter extension of the Matsumoto-Yor property",
   arXiv:2602.12713, https://arxiv.org/abs/2602.12713. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_12713.Defs

/-!
# Parametric Yang-Baxter Property for the Matrix GIG Transformation

This module formalizes Theorem 1.3 and its complete Appendix
proof from Letac, Piccioni, and Wesołowski (`arXiv:2602.12713`): the quadrirational
transformation `phiMap` on positive definite `r × r` real matrices satisfies the parametric
Yang-Baxter equation
`ybF12 α β (ybF13 α γ (ybF23 β γ (x, y, z))) = ybF23 β γ (ybF13 α γ (ybF12 α β (x, y, z)))`,
and the induced transformation `symPhi` satisfies the same relation on `posDefCone r`.
All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_12713

open Matrix

section YangBaxterOperators

/-- Three-body Yang-Baxter operator `F_{12}^{(α,β)}` acting on the first two coordinates. -/
def ybF12 {r : ℕ} (α β : ℝ)
    (p : Matrix (Fin r) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ) :
    Matrix (Fin r) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ :=
  ((phiMap α β p.1 p.2.1).1, (phiMap α β p.1 p.2.1).2, p.2.2)

/-- Definitional unfolding of `ybF12`. -/
theorem ybF12_def {r : ℕ} (α β : ℝ)
    (p : Matrix (Fin r) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ) :
    ybF12 α β p = ((phiMap α β p.1 p.2.1).1, (phiMap α β p.1 p.2.1).2, p.2.2) := by rfl

/-- Evaluation of `ybF12` on an explicit triple. -/
@[simp]
theorem ybF12_apply {r : ℕ} (α β : ℝ) (x y z : Matrix (Fin r) (Fin r) ℝ) :
    ybF12 α β (x, y, z) = ((phiMap α β x y).1, (phiMap α β x y).2, z) := by rfl

/-- Three-body Yang-Baxter operator `F_{13}^{(α,γ)}` acting on the first and third coordinates. -/
def ybF13 {r : ℕ} (α γ : ℝ)
    (p : Matrix (Fin r) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ) :
    Matrix (Fin r) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ :=
  ((phiMap α γ p.1 p.2.2).1, p.2.1, (phiMap α γ p.1 p.2.2).2)

/-- Definitional unfolding of `ybF13`. -/
theorem ybF13_def {r : ℕ} (α γ : ℝ)
    (p : Matrix (Fin r) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ) :
    ybF13 α γ p = ((phiMap α γ p.1 p.2.2).1, p.2.1, (phiMap α γ p.1 p.2.2).2) := by rfl

/-- Evaluation of `ybF13` on an explicit triple. -/
@[simp]
theorem ybF13_apply {r : ℕ} (α γ : ℝ) (x y z : Matrix (Fin r) (Fin r) ℝ) :
    ybF13 α γ (x, y, z) = ((phiMap α γ x z).1, y, (phiMap α γ x z).2) := by rfl

/-- Three-body Yang-Baxter operator `F_{23}^{(β,γ)}` acting on the last two coordinates. -/
def ybF23 {r : ℕ} (β γ : ℝ)
    (p : Matrix (Fin r) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ) :
    Matrix (Fin r) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ :=
  (p.1, (phiMap β γ p.2.1 p.2.2).1, (phiMap β γ p.2.1 p.2.2).2)

/-- Definitional unfolding of `ybF23`. -/
theorem ybF23_def {r : ℕ} (β γ : ℝ)
    (p : Matrix (Fin r) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ) :
    ybF23 β γ p = (p.1, (phiMap β γ p.2.1 p.2.2).1, (phiMap β γ p.2.1 p.2.2).2) := by rfl

/-- Evaluation of `ybF23` on an explicit triple. -/
@[simp]
theorem ybF23_apply {r : ℕ} (β γ : ℝ) (x y z : Matrix (Fin r) (Fin r) ℝ) :
    ybF23 β γ (x, y, z) = (x, (phiMap β γ y z).1, (phiMap β γ y z).2) := by rfl

/-- Symmetric-subspace three-body operator `F_{12}^{(α,β)}`. -/
def symYbF12 {r : ℕ} (α β : ℝ) (p : SymMat r × SymMat r × SymMat r) :
    SymMat r × SymMat r × SymMat r :=
  ((symPhi α β p.1 p.2.1).1, (symPhi α β p.1 p.2.1).2, p.2.2)

/-- Definitional unfolding of `symYbF12`. -/
theorem symYbF12_def {r : ℕ} (α β : ℝ) (p : SymMat r × SymMat r × SymMat r) :
    symYbF12 α β p = ((symPhi α β p.1 p.2.1).1, (symPhi α β p.1 p.2.1).2, p.2.2) := by rfl

/-- Evaluation of `symYbF12` on an explicit triple. -/
@[simp]
theorem symYbF12_apply {r : ℕ} (α β : ℝ) (x y z : SymMat r) :
    symYbF12 α β (x, y, z) = ((symPhi α β x y).1, (symPhi α β x y).2, z) := by rfl

/-- Symmetric-subspace three-body operator `F_{13}^{(α,γ)}`. -/
def symYbF13 {r : ℕ} (α γ : ℝ) (p : SymMat r × SymMat r × SymMat r) :
    SymMat r × SymMat r × SymMat r :=
  ((symPhi α γ p.1 p.2.2).1, p.2.1, (symPhi α γ p.1 p.2.2).2)

/-- Definitional unfolding of `symYbF13`. -/
theorem symYbF13_def {r : ℕ} (α γ : ℝ) (p : SymMat r × SymMat r × SymMat r) :
    symYbF13 α γ p = ((symPhi α γ p.1 p.2.2).1, p.2.1, (symPhi α γ p.1 p.2.2).2) := by rfl

/-- Evaluation of `symYbF13` on an explicit triple. -/
@[simp]
theorem symYbF13_apply {r : ℕ} (α γ : ℝ) (x y z : SymMat r) :
    symYbF13 α γ (x, y, z) = ((symPhi α γ x z).1, y, (symPhi α γ x z).2) := by rfl

/-- Symmetric-subspace three-body operator `F_{23}^{(β,γ)}`. -/
def symYbF23 {r : ℕ} (β γ : ℝ) (p : SymMat r × SymMat r × SymMat r) :
    SymMat r × SymMat r × SymMat r :=
  (p.1, (symPhi β γ p.2.1 p.2.2).1, (symPhi β γ p.2.1 p.2.2).2)

/-- Definitional unfolding of `symYbF23`. -/
theorem symYbF23_def {r : ℕ} (β γ : ℝ) (p : SymMat r × SymMat r × SymMat r) :
    symYbF23 β γ p = (p.1, (symPhi β γ p.2.1 p.2.2).1, (symPhi β γ p.2.1 p.2.2).2) := by rfl

/-- Evaluation of `symYbF23` on an explicit triple. -/
@[simp]
theorem symYbF23_apply {r : ℕ} (β γ : ℝ) (x y z : SymMat r) :
    symYbF23 β γ (x, y, z) = (x, (symPhi β γ y z).1, (symPhi β γ y z).2) := by rfl

/-- Cone invariance of `symYbF12` on `posDefCone r` for `α, β ≥ 0`. -/
theorem symYbF12_mem {r : ℕ} {α β : ℝ} {x y z : SymMat r}
    (hx : x ∈ posDefCone r) (hy : y ∈ posDefCone r) (hz : z ∈ posDefCone r)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    (symYbF12 α β (x, y, z)).1 ∈ posDefCone r ∧
      (symYbF12 α β (x, y, z)).2.1 ∈ posDefCone r ∧
      (symYbF12 α β (x, y, z)).2.2 ∈ posDefCone r :=
  ⟨(symPhi_mem_posDefCone hx hy hα hβ).1, (symPhi_mem_posDefCone hx hy hα hβ).2, hz⟩

/-- Cone invariance of `symYbF13` on `posDefCone r` for `α, γ ≥ 0`. -/
theorem symYbF13_mem {r : ℕ} {α γ : ℝ} {x y z : SymMat r}
    (hx : x ∈ posDefCone r) (hy : y ∈ posDefCone r) (hz : z ∈ posDefCone r)
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) :
    (symYbF13 α γ (x, y, z)).1 ∈ posDefCone r ∧
      (symYbF13 α γ (x, y, z)).2.1 ∈ posDefCone r ∧
      (symYbF13 α γ (x, y, z)).2.2 ∈ posDefCone r :=
  ⟨(symPhi_mem_posDefCone hx hz hα hγ).1, hy, (symPhi_mem_posDefCone hx hz hα hγ).2⟩

/-- Cone invariance of `symYbF23` on `posDefCone r` for `β, γ ≥ 0`. -/
theorem symYbF23_mem {r : ℕ} {β γ : ℝ} {x y z : SymMat r}
    (hx : x ∈ posDefCone r) (hy : y ∈ posDefCone r) (hz : z ∈ posDefCone r)
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) :
    (symYbF23 β γ (x, y, z)).1 ∈ posDefCone r ∧
      (symYbF23 β γ (x, y, z)).2.1 ∈ posDefCone r ∧
      (symYbF23 β γ (x, y, z)).2.2 ∈ posDefCone r :=
  ⟨hx, (symPhi_mem_posDefCone hy hz hβ hγ).1, (symPhi_mem_posDefCone hy hz hβ hγ).2⟩

/-- Coercion of `symYbF12` to matrices agrees with `ybF12` on `posDefCone r`. -/
theorem coe_symYbF12 {r : ℕ} {α β : ℝ} {x y z : SymMat r}
    (hx : x ∈ posDefCone r) (hy : y ∈ posDefCone r) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    (((symYbF12 α β (x, y, z)).1 : Matrix (Fin r) (Fin r) ℝ),
      ((symYbF12 α β (x, y, z)).2.1 : Matrix (Fin r) (Fin r) ℝ),
      ((symYbF12 α β (x, y, z)).2.2 : Matrix (Fin r) (Fin r) ℝ)) =
      ybF12 α β (x, y, z) := by
  simp only [symYbF12_apply, ybF12_apply, coe_symPhi_fst hx hy hα hβ, coe_symPhi_snd hx hy hα hβ]

/-- Coercion of `symYbF13` to matrices agrees with `ybF13` on `posDefCone r`. -/
theorem coe_symYbF13 {r : ℕ} {α γ : ℝ} {x y z : SymMat r}
    (hx : x ∈ posDefCone r) (hz : z ∈ posDefCone r) (hα : 0 ≤ α) (hγ : 0 ≤ γ) :
    (((symYbF13 α γ (x, y, z)).1 : Matrix (Fin r) (Fin r) ℝ),
      ((symYbF13 α γ (x, y, z)).2.1 : Matrix (Fin r) (Fin r) ℝ),
      ((symYbF13 α γ (x, y, z)).2.2 : Matrix (Fin r) (Fin r) ℝ)) =
      ybF13 α γ (x, y, z) := by
  simp only [symYbF13_apply, ybF13_apply, coe_symPhi_fst hx hz hα hγ, coe_symPhi_snd hx hz hα hγ]

/-- Coercion of `symYbF23` to matrices agrees with `ybF23` on `posDefCone r`. -/
theorem coe_symYbF23 {r : ℕ} {β γ : ℝ} {x y z : SymMat r}
    (hy : y ∈ posDefCone r) (hz : z ∈ posDefCone r) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) :
    (((symYbF23 β γ (x, y, z)).1 : Matrix (Fin r) (Fin r) ℝ),
      ((symYbF23 β γ (x, y, z)).2.1 : Matrix (Fin r) (Fin r) ℝ),
      ((symYbF23 β γ (x, y, z)).2.2 : Matrix (Fin r) (Fin r) ℝ)) =
      ybF23 β γ (x, y, z) := by
  simp only [symYbF23_apply, ybF23_apply, coe_symPhi_fst hy hz hβ hγ, coe_symPhi_snd hy hz hβ hγ]

end YangBaxterOperators

section AlgebraicHelpers

private theorem isUnit_det_of_isUnit {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {A : Matrix n n R} (hA : IsUnit A) : IsUnit A.det :=
  (_root_.Matrix.isUnit_iff_isUnit_det A).mp hA

private theorem mul_inv_of_isUnit {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {A : Matrix n n R} (hA : IsUnit A) : A * A⁻¹ = 1 :=
  Matrix.mul_nonsing_inv A (isUnit_det_of_isUnit hA)

private theorem inv_mul_of_isUnit {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {A : Matrix n n R} (hA : IsUnit A) : A⁻¹ * A = 1 :=
  Matrix.nonsing_inv_mul A (isUnit_det_of_isUnit hA)

private theorem inv_inv_of_isUnit {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {A : Matrix n n R} (hA : IsUnit A) : A⁻¹⁻¹ = A := by
  let _ := hA.invertible; exact Matrix.inv_inv_of_invertible A

private theorem isUnit_of_mul_eq_mul {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {U W Z : Matrix n n R} (hU : IsUnit U) (hZ : IsUnit Z) (h : U * W = Z * U) :
    IsUnit W := by
  have hW : W = U⁻¹ * Z * U := by
    calc
      W = (U⁻¹ * U) * W := by rw [inv_mul_of_isUnit hU, one_mul]
      _ = U⁻¹ * (U * W) := by simp only [mul_assoc]
      _ = U⁻¹ * Z * U := by rw [h]; simp only [mul_assoc]
  rw [hW]
  exact ((Matrix.isUnit_nonsing_inv_iff.mpr hU).mul hZ).mul hU

private theorem isUnit_of_mul_eq_mul' {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {U W Z : Matrix n n R} (hU : IsUnit U) (hZ : IsUnit Z) (h : U * Z = W * U) :
    IsUnit W := by
  have hW : W = U * Z * U⁻¹ := by
    calc
      W = W * (U * U⁻¹) := by rw [mul_inv_of_isUnit hU, mul_one]
      _ = (W * U) * U⁻¹ := by simp only [mul_assoc]
      _ = U * Z * U⁻¹ := by rw [← h]
  rw [hW]
  exact (hU.mul hZ).mul (Matrix.isUnit_nonsing_inv_iff.mpr hU)

private theorem mul_add_mul_comm {n R : Type*} [Fintype n] [CommSemiring R]
    {s M t : Matrix n n R} (hsM : s * M = M * s) :
    s * (M + t * s) = (M + s * t) * s := by
  rw [mul_add, hsM, ← mul_assoc, add_mul]

private theorem one_add_smul_comm {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (a b : R) (M : Matrix n n R) :
    (1 + a • M) * (1 + b • M) = (1 + b • M) * (1 + a • M) := by
  simp only [mul_add, add_mul, smul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
    smul_smul, mul_comm a b]
  abel

private theorem one_add_smul_mul_inv_comm {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {a b : R} {M : Matrix n n R} (hb : IsUnit (1 + b • M)) :
    (1 + a • M) * (1 + b • M)⁻¹ = (1 + b • M)⁻¹ * (1 + a • M) := by
  refine hb.mul_left_cancel (hb.mul_right_cancel ?_)
  calc
    (1 + b • M) * ((1 + a • M) * (1 + b • M)⁻¹) * (1 + b • M)
        = (1 + b • M) * (1 + a • M) * ((1 + b • M)⁻¹ * (1 + b • M)) := by simp only [mul_assoc]
    _ = (1 + b • M) * (1 + a • M) := by rw [inv_mul_of_isUnit hb, mul_one]
    _ = (1 + a • M) * (1 + b • M) := (one_add_smul_comm a b M).symm
    _ = (1 + b • M) * ((1 + b • M)⁻¹ * (1 + a • M)) * (1 + b • M) := by
          rw [← mul_assoc (1 + b • M), mul_inv_of_isUnit hb, one_mul]

private theorem inv_one_add_smul_comm {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {a b : R} {M : Matrix n n R}
    (ha : IsUnit (1 + a • M)) (hb : IsUnit (1 + b • M)) :
    (1 + a • M)⁻¹ * (1 + b • M)⁻¹ = (1 + b • M)⁻¹ * (1 + a • M)⁻¹ := by
  refine ha.mul_left_cancel (hb.mul_left_cancel ?_)
  calc
    (1 + b • M) * ((1 + a • M) * ((1 + a • M)⁻¹ * (1 + b • M)⁻¹))
        = (1 + b • M) * (((1 + a • M) * (1 + a • M)⁻¹) * (1 + b • M)⁻¹) := by
            simp only [mul_assoc]
    _ = 1 := by rw [mul_inv_of_isUnit ha, one_mul, mul_inv_of_isUnit hb]
    _ = (1 + a • M) * (1 + a • M)⁻¹ := (mul_inv_of_isUnit ha).symm
    _ = (1 + a • M) * (((1 + b • M) * (1 + b • M)⁻¹) * (1 + a • M)⁻¹) := by
          rw [mul_inv_of_isUnit hb, one_mul]
    _ = ((1 + a • M) * (1 + b • M)) * ((1 + b • M)⁻¹ * (1 + a • M)⁻¹) := by
          simp only [mul_assoc]
    _ = (1 + b • M) * ((1 + a • M) * ((1 + b • M)⁻¹ * (1 + a • M)⁻¹)) := by
          rw [one_add_smul_comm a b M, mul_assoc]

private theorem posDef_transpose_eq {r : ℕ} {x : Matrix (Fin r) (Fin r) ℝ} (hx : x.PosDef) :
    xᵀ = x := by
  have h := Matrix.IsHermitian.eq hx.isHermitian
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h

private theorem transpose_one_add_smul_mul_symm {r : ℕ} (c : ℝ)
    {x y : Matrix (Fin r) (Fin r) ℝ} (hx : x.PosDef) (hy : y.PosDef) :
    (1 + c • (x * y))ᵀ = 1 + c • (y * x) := by
  rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul,
    Matrix.transpose_mul, posDef_transpose_eq hx, posDef_transpose_eq hy]

end AlgebraicHelpers

section FirstCoordinate

private theorem yb_x2_mul_y1_and_units {r : ℕ} {α β γ : ℝ} {x y z : Matrix (Fin r) (Fin r) ℝ}
    (hx : x.PosDef) (hy : y.PosDef) (hz : z.PosDef)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) :
    let p₁ := ybF23 β γ (x, y, z)
    let p₂ := ybF13 α γ p₁
    let Bt : Matrix (Fin r) (Fin r) ℝ := 1 + β • (y * z)
    let Ct : Matrix (Fin r) (Fin r) ℝ := 1 + γ • (y * z)
    p₂.1 * p₁.2.1 =
      (Ct + α • (Bt * (y * x)))⁻¹ * (Ct + γ • (Bt * (y * x))) * (y * z) ∧
    IsUnit (Ct + α • (Bt * (y * x))) ∧
    IsUnit (Ct + γ • (Bt * (y * x))) := by
  intro p₁ p₂ Bt Ct
  set B : Matrix (Fin r) (Fin r) ℝ := 1 + β • (z * y)
  set C : Matrix (Fin r) (Fin r) ℝ := 1 + γ • (z * y)
  have hB : IsUnit B := isUnit_one_add_smul_mul hz hy hβ
  have hC : IsUnit C := isUnit_one_add_smul_mul hz hy hγ
  have hBt : IsUnit Bt := isUnit_one_add_smul_mul hy hz hβ
  have hBC : B * C = C * B := one_add_smul_comm β γ (z * y)
  have hBCinv : B * C⁻¹ = C⁻¹ * B := one_add_smul_mul_inv_comm hC
  have hp₁_pos := phiMap_posDef hy hz hβ hγ
  have hy₁_eq : p₁.2.1 = C * B⁻¹ * z := by
    change (phiMap β γ y z).1 = C * B⁻¹ * z
    rw [phiMap_fst, mul_inv_one_add_smul_mul hBt hB]
    have hCz : z * Ct = C * z := mul_one_add_smul_mul γ z y
    calc
      B⁻¹ * z * Ct = B⁻¹ * (z * Ct) := by simp only [mul_assoc]
      _ = B⁻¹ * C * z := by rw [hCz]; simp only [mul_assoc]
      _ = C * B⁻¹ * z := by rw [← one_add_smul_mul_inv_comm hB]
  have hz₁_eq : p₁.2.2 = y * C⁻¹ * B := by
    change (ybF23 β γ (x, y, z)).2.2 = _
    rw [ybF23_apply, phiMap_snd]
  have h_num_eq : ∀ c : ℝ,
      1 + c • (x * p₁.2.2) = (C + c • (x * y * B)) * C⁻¹ := by
    intro c
    rw [hz₁_eq, add_mul, mul_inv_of_isUnit hC, smul_mul_assoc]
    have : x * y * B * C⁻¹ = x * (y * C⁻¹ * B) := by
      calc
        x * y * B * C⁻¹ = x * y * (B * C⁻¹) := by simp only [mul_assoc]
        _ = x * (y * C⁻¹ * B) := by rw [hBCinv]; simp only [mul_assoc]
    rw [this]
  have hC_unit_of_nonneg : ∀ {c : ℝ}, 0 ≤ c → IsUnit (C + c • (x * y * B)) := by
    intro c hc
    have hu : IsUnit (1 + c • (x * p₁.2.2)) := isUnit_one_add_smul_mul hx hp₁_pos.2 hc
    have heq : C + c • (x * y * B) = (1 + c • (x * p₁.2.2)) * C := by
      rw [h_num_eq c]
      simp only [mul_assoc, inv_mul_of_isUnit hC, mul_one]
    rw [heq]
    exact hu.mul hC
  have hCα : IsUnit (C + α • (x * y * B)) := hC_unit_of_nonneg hα
  have hx₂_eq : p₂.1 =
      y * B * (C + α • (x * y * B))⁻¹ * (C + γ • (x * y * B)) * C⁻¹ := by
    change (ybF13 α γ p₁).1 = _
    rw [ybF13_def, phiMap_fst]
    have hp₁1 : p₁.1 = x := by change (ybF23 β γ (x, y, z)).1 = x; rw [ybF23_apply]
    rw [hp₁1, h_num_eq α, h_num_eq γ, Matrix.mul_inv_rev, inv_inv_of_isUnit hC, hz₁_eq]
    calc
      y * C⁻¹ * B * (C * (C + α • (x * y * B))⁻¹) * ((C + γ • (x * y * B)) * C⁻¹)
          = y * (C⁻¹ * (B * C)) * (C + α • (x * y * B))⁻¹ *
              (C + γ • (x * y * B)) * C⁻¹ := by simp only [mul_assoc]
      _ = y * B * (C + α • (x * y * B))⁻¹ * (C + γ • (x * y * B)) * C⁻¹ := by
            rw [hBC, ← mul_assoc C⁻¹, inv_mul_of_isUnit hC, one_mul]
  have hB_comm_C : ∀ c : ℝ,
      B * (C + c • (x * y * B)) = (C + c • (B * x * y)) * B := by
    intro c
    have := mul_add_mul_comm (t := c • (x * y)) hBC
    simpa only [smul_mul_assoc, mul_smul_comm, mul_assoc] using this
  have hB_unit_of_nonneg : ∀ {c : ℝ}, 0 ≤ c → IsUnit (C + c • (B * x * y)) := by
    intro c hc
    exact isUnit_of_mul_eq_mul' hB (hC_unit_of_nonneg hc) (hB_comm_C c)
  have hBα : IsUnit (C + α • (B * x * y)) := hB_unit_of_nonneg hα
  have hB_inv_push :
      B * (C + α • (x * y * B))⁻¹ = (C + α • (B * x * y))⁻¹ * B := by
    refine hBα.mul_left_cancel (hCα.mul_right_cancel ?_)
    calc
      (C + α • (B * x * y)) * (B * (C + α • (x * y * B))⁻¹) * (C + α • (x * y * B))
          = (C + α • (B * x * y)) * B * ((C + α • (x * y * B))⁻¹ * (C + α • (x * y * B))) := by
              simp only [mul_assoc]
      _ = (C + α • (B * x * y)) * B := by rw [inv_mul_of_isUnit hCα, mul_one]
      _ = B * (C + α • (x * y * B)) := (hB_comm_C α).symm
      _ = (C + α • (B * x * y)) * ((C + α • (B * x * y))⁻¹ * B) * (C + α • (x * y * B)) := by
            rw [← mul_assoc (C + α • (B * x * y)), mul_inv_of_isUnit hBα, one_mul]
  have hBinv_push :
      (C + γ • (x * y * B)) * B⁻¹ = B⁻¹ * (C + γ • (B * x * y)) := by
    refine hB.mul_left_cancel (hB.mul_right_cancel ?_)
    calc
      B * ((C + γ • (x * y * B)) * B⁻¹) * B
          = B * (C + γ • (x * y * B)) * (B⁻¹ * B) := by simp only [mul_assoc]
      _ = B * (C + γ • (x * y * B)) := by rw [inv_mul_of_isUnit hB, mul_one]
      _ = (C + γ • (B * x * y)) * B := hB_comm_C γ
      _ = B * (B⁻¹ * (C + γ • (B * x * y))) * B := by
            rw [← mul_assoc B, mul_inv_of_isUnit hB, one_mul]
  have hy_push : ∀ c : ℝ,
      y * (C + c • (B * x * y)) = (Ct + c • (Bt * (y * x))) * y := by
    intro c
    have hyC : y * C = Ct * y := mul_one_add_smul_mul γ y z
    have hyB : y * B = Bt * y := mul_one_add_smul_mul β y z
    calc
      y * (C + c • (B * x * y)) = y * C + c • ((y * B) * x * y) := by
        rw [mul_add, mul_smul_comm]; simp only [mul_assoc]
      _ = Ct * y + c • (Bt * (y * x)) * y := by
        rw [hyC, hyB, smul_mul_assoc]; simp only [mul_assoc]
      _ = (Ct + c • (Bt * (y * x))) * y := (add_mul _ _ _).symm
  have hCt_unit_of_nonneg : ∀ {c : ℝ}, 0 ≤ c → IsUnit (Ct + c • (Bt * (y * x))) := by
    intro c hc
    exact isUnit_of_mul_eq_mul' hy.isUnit (hB_unit_of_nonneg hc) (hy_push c)
  have hCtα : IsUnit (Ct + α • (Bt * (y * x))) := hCt_unit_of_nonneg hα
  have hy_inv_push :
      y * (C + α • (B * x * y))⁻¹ = (Ct + α • (Bt * (y * x)))⁻¹ * y := by
    refine hCtα.mul_left_cancel (hBα.mul_right_cancel ?_)
    calc
      (Ct + α • (Bt * (y * x))) * (y * (C + α • (B * x * y))⁻¹) * (C + α • (B * x * y))
          = (Ct + α • (Bt * (y * x))) * y * ((C + α • (B * x * y))⁻¹ * (C + α • (B * x * y))) := by
              simp only [mul_assoc]
      _ = (Ct + α • (Bt * (y * x))) * y := by rw [inv_mul_of_isUnit hBα, mul_one]
      _ = y * (C + α • (B * x * y)) := (hy_push α).symm
      _ = (Ct + α • (Bt * (y * x))) * ((Ct + α • (Bt * (y * x)))⁻¹ * y) *
            (C + α • (B * x * y)) := by
            rw [← mul_assoc (Ct + α • (Bt * (y * x))), mul_inv_of_isUnit hCtα, one_mul]
  refine ⟨?_, hCtα, hCt_unit_of_nonneg hγ⟩
  calc
    p₂.1 * p₁.2.1
        = y * B * (C + α • (x * y * B))⁻¹ * (C + γ • (x * y * B)) * C⁻¹ * (C * B⁻¹ * z) := by
            rw [hx₂_eq, hy₁_eq]
    _ = y * (B * (C + α • (x * y * B))⁻¹) * ((C + γ • (x * y * B)) * B⁻¹) * z := by
          have : C⁻¹ * (C * B⁻¹) = B⁻¹ := by rw [← mul_assoc, inv_mul_of_isUnit hC, one_mul]
          calc
            y * B * (C + α • (x * y * B))⁻¹ * (C + γ • (x * y * B)) * C⁻¹ * (C * B⁻¹ * z)
                = y * B * (C + α • (x * y * B))⁻¹ * (C + γ • (x * y * B)) *
                    (C⁻¹ * (C * B⁻¹)) * z := by simp only [mul_assoc]
            _ = y * (B * (C + α • (x * y * B))⁻¹) * ((C + γ • (x * y * B)) * B⁻¹) * z := by
                  rw [this]; simp only [mul_assoc]
    _ = (y * (C + α • (B * x * y))⁻¹) * (C + γ • (B * x * y)) * z := by
          rw [hB_inv_push, hBinv_push]
          calc
            y * ((C + α • (B * x * y))⁻¹ * B) * (B⁻¹ * (C + γ • (B * x * y))) * z
                = y * (C + α • (B * x * y))⁻¹ * ((B * B⁻¹) * (C + γ • (B * x * y))) * z := by
                    simp only [mul_assoc]
            _ = (y * (C + α • (B * x * y))⁻¹) * (C + γ • (B * x * y)) * z := by
                  rw [mul_inv_of_isUnit hB, one_mul]
    _ = (Ct + α • (Bt * (y * x)))⁻¹ * (Ct + γ • (Bt * (y * x))) * (y * z) := by
          rw [hy_inv_push]
          calc
            (Ct + α • (Bt * (y * x)))⁻¹ * y * (C + γ • (B * x * y)) * z
                = (Ct + α • (Bt * (y * x)))⁻¹ * (y * (C + γ • (B * x * y))) * z := by
                    simp only [mul_assoc]
            _ = (Ct + α • (Bt * (y * x)))⁻¹ * (Ct + γ • (Bt * (y * x))) * (y * z) := by
                  rw [hy_push γ]; simp only [mul_assoc]

private theorem yb_x3_formula {r : ℕ} {α β γ : ℝ} {x y z : Matrix (Fin r) (Fin r) ℝ}
    (hx : x.PosDef) (hy : y.PosDef) (hz : z.PosDef)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) :
    let At : Matrix (Fin r) (Fin r) ℝ := 1 + α • (y * z)
    let Bt : Matrix (Fin r) (Fin r) ℝ := 1 + β • (y * z)
    let Ct : Matrix (Fin r) (Fin r) ℝ := 1 + γ • (y * z)
    (ybF12 α β (ybF13 α γ (ybF23 β γ (x, y, z)))).1 =
      z * (At + α • ((y * x) * Bt))⁻¹ *
        (Ct + y * x * (α • (1 : Matrix (Fin r) (Fin r) ℝ) + (β * γ) • (y * z))) := by
  intro At Bt Ct
  set p₁ := ybF23 β γ (x, y, z) with hp₁_def
  set p₂ := ybF13 α γ p₁ with hp₂_def
  have hp₁_pos := phiMap_posDef hy hz hβ hγ
  have hp₂_pos := phiMap_posDef hx hp₁_pos.2 hα hγ
  have hBt : IsUnit Bt := isUnit_one_add_smul_mul hy hz hβ
  have hCt : IsUnit Ct := isUnit_one_add_smul_mul hy hz hγ
  have hAtBt : Bt * At = At * Bt := one_add_smul_comm β α (y * z)
  have hAtCt : Ct * At = At * Ct := one_add_smul_comm γ α (y * z)
  have hBtCt : Ct * Bt = Bt * Ct := one_add_smul_comm γ β (y * z)
  set D : Matrix (Fin r) (Fin r) ℝ := Ct + α • (Bt * (y * x))
  set E : Matrix (Fin r) (Fin r) ℝ := Ct + γ • (Bt * (y * x))
  obtain ⟨hx₂y₁, hD, _⟩ := yb_x2_mul_y1_and_units hx hy hz hα hβ hγ
  have hDu : IsUnit D := hD
  have hx₂y₁' : p₂.1 * p₁.2.1 = D⁻¹ * E * (y * z) := hx₂y₁
  have h_num_eq : ∀ c : ℝ,
      1 + c • (p₂.1 * p₁.2.1) = D⁻¹ * (D + c • (E * (y * z))) := by
    intro c
    rw [hx₂y₁']
    simp only [mul_add, inv_mul_of_isUnit hDu, mul_smul_comm, mul_assoc]
  have h_fac_α : D + α • (E * (y * z)) = (At + α • (Bt * (y * x))) * Ct := by
    simp only [D, E, At, Ct, add_mul, mul_add, one_mul, mul_one,
      smul_add, smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm γ α, mul_assoc]
    abel
  have h_fac_β : D + β • (E * (y * z)) =
      Bt * (Ct + y * x * (α • (1 : Matrix (Fin r) (Fin r) ℝ) + (β * γ) • (y * z))) := by
    simp only [D, E, Bt, Ct, add_mul, mul_add, one_mul, mul_one,
      smul_add, smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm γ β, mul_assoc]
    abel
  have hAt_unit : IsUnit (At + α • (Bt * (y * x))) := by
    have hu : IsUnit (1 + α • (p₂.1 * p₁.2.1)) :=
      isUnit_one_add_smul_mul hp₂_pos.1 hp₁_pos.1 hα
    have heq : (At + α • (Bt * (y * x))) * Ct = D * (1 + α • (p₂.1 * p₁.2.1)) := by
      rw [← h_fac_α, h_num_eq α]
      simp only [← mul_assoc, mul_inv_of_isUnit hDu, one_mul]
    have hprod : IsUnit ((At + α • (Bt * (y * x))) * Ct) := heq ▸ hDu.mul hu
    have hAt_eq : At + α • (Bt * (y * x)) = ((At + α • (Bt * (y * x))) * Ct) * Ct⁻¹ := by
      rw [mul_assoc, mul_inv_of_isUnit hCt, mul_one]
    rw [hAt_eq]
    exact hprod.mul (Matrix.isUnit_nonsing_inv_iff.mpr hCt)
  have hAt_right_unit : IsUnit (At + α • ((y * x) * Bt)) := by
    have hcomm : Bt * (At + α • ((y * x) * Bt)) = (At + α • (Bt * (y * x))) * Bt := by
      have := mul_add_mul_comm (t := α • (y * x)) hAtBt
      simpa [mul_smul_comm, smul_mul_assoc, mul_assoc] using this
    exact isUnit_of_mul_eq_mul hBt hAt_unit hcomm
  have hBt_inv_push :
      (At + α • (Bt * (y * x)))⁻¹ * Bt = Bt * (At + α • ((y * x) * Bt))⁻¹ := by
    have hcomm : Bt * (At + α • ((y * x) * Bt)) = (At + α • (Bt * (y * x))) * Bt := by
      have := mul_add_mul_comm (t := α • (y * x)) hAtBt
      simpa [mul_smul_comm, smul_mul_assoc, mul_assoc] using this
    refine hAt_unit.mul_left_cancel (hAt_right_unit.mul_right_cancel ?_)
    calc
      (At + α • (Bt * (y * x))) * ((At + α • (Bt * (y * x)))⁻¹ * Bt) *
          (At + α • ((y * x) * Bt))
          = ((At + α • (Bt * (y * x))) * (At + α • (Bt * (y * x)))⁻¹) *
              (Bt * (At + α • ((y * x) * Bt))) := by simp only [mul_assoc]
      _ = (At + α • (Bt * (y * x))) * Bt := by
            rw [mul_inv_of_isUnit hAt_unit, one_mul, hcomm]
      _ = (At + α • (Bt * (y * x))) * (Bt * (At + α • ((y * x) * Bt))⁻¹) *
            (At + α • ((y * x) * Bt)) := by
            rw [mul_assoc (At + α • (Bt * (y * x))) (Bt * _),
              mul_assoc Bt, inv_mul_of_isUnit hAt_right_unit, mul_one]
  have hp₂_21 : p₂.2.1 = p₁.2.1 := by rw [hp₂_def, ybF13_def]
  change (ybF12 α β p₂).1 = _
  rw [ybF12_def, phiMap_fst, hp₂_21]
  have hy₁ : p₁.2.1 = z * Bt⁻¹ * Ct := by rw [hp₁_def, ybF23_apply, phiMap_fst]
  rw [h_num_eq α, h_num_eq β, hy₁, h_fac_α, h_fac_β, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
    inv_inv_of_isUnit hDu]
  calc
    z * Bt⁻¹ * Ct * (Ct⁻¹ * (At + α • (Bt * (y * x)))⁻¹ * D) *
        (D⁻¹ * (Bt * (Ct + y * x * (α • (1 : Matrix (Fin r) (Fin r) ℝ) + (β * γ) • (y * z)))))
        = z * (Bt⁻¹ * ((Ct * Ct⁻¹) * ((At + α • (Bt * (y * x)))⁻¹ *
            ((D * D⁻¹) * Bt)))) *
            (Ct + y * x * (α • (1 : Matrix (Fin r) (Fin r) ℝ) + (β * γ) • (y * z))) := by
              simp only [mul_assoc]
    _ = z * (Bt⁻¹ * ((At + α • (Bt * (y * x)))⁻¹ * Bt)) *
          (Ct + y * x * (α • (1 : Matrix (Fin r) (Fin r) ℝ) + (β * γ) • (y * z))) := by
          rw [mul_inv_of_isUnit hCt, one_mul, mul_inv_of_isUnit hDu, one_mul]
    _ = z * (At + α • ((y * x) * Bt))⁻¹ *
          (Ct + y * x * (α • (1 : Matrix (Fin r) (Fin r) ℝ) + (β * γ) • (y * z))) := by
          rw [hBt_inv_push, ← mul_assoc Bt⁻¹, inv_mul_of_isUnit hBt, one_mul]

private theorem yb_X3_formula {r : ℕ} {α : ℝ} (β γ : ℝ) {x y : Matrix (Fin r) (Fin r) ℝ}
    (z : Matrix (Fin r) (Fin r) ℝ) (hx : x.PosDef) (hy : y.PosDef) (hα : 0 ≤ α) :
    let At : Matrix (Fin r) (Fin r) ℝ := 1 + α • (y * z)
    let Bt : Matrix (Fin r) (Fin r) ℝ := 1 + β • (y * z)
    let Ct : Matrix (Fin r) (Fin r) ℝ := 1 + γ • (y * z)
    (ybF23 β γ (ybF13 α γ (ybF12 α β (x, y, z)))).1 =
      z * (At + α • ((y * x) * Bt))⁻¹ *
        (Ct + y * x * (α • (1 : Matrix (Fin r) (Fin r) ℝ) + (β * γ) • (y * z))) := by
  intro At Bt Ct
  set P₁ := ybF12 α β (x, y, z) with hP₁_def
  set P := 1 + α • (y * x)
  set Q := 1 + β • (y * x)
  have hP : IsUnit P := isUnit_one_add_smul_mul hy hx hα
  have hX₁z : P₁.1 * z = P⁻¹ * Q * (y * z) := by
    change (phiMap α β x y).1 * z = P⁻¹ * Q * (y * z)
    rw [phiMap_fst, mul_inv_one_add_smul_mul
      (isUnit_one_add_smul_mul hx hy hα) hP]
    have hyQ : y * (1 + β • (x * y)) = Q * y := mul_one_add_smul_mul β y x
    calc
      P⁻¹ * y * (1 + β • (x * y)) * z = P⁻¹ * (y * (1 + β • (x * y))) * z := by
        simp only [mul_assoc]
      _ = P⁻¹ * Q * (y * z) := by rw [hyQ]; simp only [mul_assoc]
  have h_num_eq : ∀ c : ℝ,
      1 + c • (P₁.1 * z) = P⁻¹ * (P + c • (Q * (y * z))) := by
    intro c
    rw [hX₁z]
    simp only [mul_add, inv_mul_of_isUnit hP, mul_smul_comm, mul_assoc]
  have h_fac_α : P + α • (Q * (y * z)) = At + α • ((y * x) * Bt) := by
    simp only [P, Q, At, Bt, add_mul, mul_add, one_mul, mul_one,
      smul_add, smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
    abel
  have h_fac_γ : P + γ • (Q * (y * z)) =
      Ct + y * x * (α • (1 : Matrix (Fin r) (Fin r) ℝ) + (β * γ) • (y * z)) := by
    simp only [P, Q, Ct, add_mul, mul_add, one_mul, mul_one,
      smul_add, smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm γ β, mul_assoc]
    abel
  change (ybF23 β γ (ybF13 α γ P₁)).1 = _
  rw [ybF23_def, ybF13_def, phiMap_fst]
  have hP₁z : P₁.2.2 = z := by rw [hP₁_def, ybF12_apply]
  rw [hP₁z, h_num_eq α, h_num_eq γ, h_fac_α, h_fac_γ,
    Matrix.mul_inv_rev, inv_inv_of_isUnit hP]
  calc
    z * ((At + α • ((y * x) * Bt))⁻¹ * P) *
        (P⁻¹ * (Ct + y * x * (α • (1 : Matrix (Fin r) (Fin r) ℝ) + (β * γ) • (y * z))))
        = z * (At + α • ((y * x) * Bt))⁻¹ * (P * P⁻¹) *
            (Ct + y * x * (α • (1 : Matrix (Fin r) (Fin r) ℝ) + (β * γ) • (y * z))) := by
              simp only [mul_assoc]
    _ = z * (At + α • ((y * x) * Bt))⁻¹ *
          (Ct + y * x * (α • (1 : Matrix (Fin r) (Fin r) ℝ) + (β * γ) • (y * z))) := by
          rw [mul_inv_of_isUnit hP, mul_one]

/-- First coordinate equality `x₃ = X₃` in the matrix Yang-Baxter identity. -/
theorem yb_first_coord {r : ℕ} {α β γ : ℝ} {x y z : Matrix (Fin r) (Fin r) ℝ}
    (hx : x.PosDef) (hy : y.PosDef) (hz : z.PosDef)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) :
    (ybF12 α β (ybF13 α γ (ybF23 β γ (x, y, z)))).1 =
      (ybF23 β γ (ybF13 α γ (ybF12 α β (x, y, z)))).1 := by
  rw [yb_x3_formula hx hy hz hα hβ hγ, yb_X3_formula β γ z hx hy hα]

end FirstCoordinate

section ThirdCoordinate

private def revTriple {α : Type*} (p : α × α × α) : α × α × α := (p.2.2, p.2.1, p.1)

private theorem ybF12_rev {r : ℕ} (α β : ℝ)
    (p : Matrix (Fin r) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ) :
    revTriple (ybF12 α β p) = ybF23 β α (revTriple p) := by
  simp only [revTriple, ybF12_def, ybF23_def, phiMap_fst, phiMap_snd]

private theorem ybF13_rev {r : ℕ} (α γ : ℝ)
    (p : Matrix (Fin r) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ) :
    revTriple (ybF13 α γ p) = ybF13 γ α (revTriple p) := by
  simp only [revTriple, ybF13_def, phiMap_fst, phiMap_snd]

private theorem ybF23_rev {r : ℕ} (β γ : ℝ)
    (p : Matrix (Fin r) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ) :
    revTriple (ybF23 β γ p) = ybF12 γ β (revTriple p) := by
  simp only [revTriple, ybF23_def, ybF12_def, phiMap_fst, phiMap_snd]

/-- Third coordinate equality `z₃ = Z₃` deduced by reversing `(x, y, z) ↦ (z, y, x)` and
swapping `(α, γ)`. -/
theorem yb_third_coord {r : ℕ} {α β γ : ℝ} {x y z : Matrix (Fin r) (Fin r) ℝ}
    (hx : x.PosDef) (hy : y.PosDef) (hz : z.PosDef)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) :
    (ybF12 α β (ybF13 α γ (ybF23 β γ (x, y, z)))).2.2 =
      (ybF23 β γ (ybF13 α γ (ybF12 α β (x, y, z)))).2.2 := by
  have h1 :
      (revTriple (ybF12 α β (ybF13 α γ (ybF23 β γ (x, y, z))))).1 =
        (revTriple (ybF23 β γ (ybF13 α γ (ybF12 α β (x, y, z))))).1 := by
    rw [ybF12_rev, ybF13_rev, ybF23_rev, ybF23_rev, ybF13_rev, ybF12_rev]
    exact (yb_first_coord hz hy hx hγ hβ hα).symm
  exact h1

end ThirdCoordinate

section SecondCoordinate

private theorem yb_y3_iff_conj {r : ℕ} {α β γ : ℝ} {x y z : Matrix (Fin r) (Fin r) ℝ}
    (hx : x.PosDef) (hy : y.PosDef) (hz : z.PosDef)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) :
    (ybF12 α β (ybF13 α γ (ybF23 β γ (x, y, z)))).2.1 =
      (ybF23 β γ (ybF13 α γ (ybF12 α β (x, y, z)))).2.1 ↔
      (ybF13 α γ (ybF12 α β (x, y, z))).1⁻¹ *
        (ybF23 β γ (x, y, z)).2.1 * (ybF13 α γ (ybF23 β γ (x, y, z))).1 =
      (ybF13 α γ (ybF23 β γ (x, y, z))).2.2⁻¹ *
        (ybF12 α β (x, y, z)).2.1 * (ybF13 α γ (ybF12 α β (x, y, z))).2.2 := by
  set p₁ := ybF23 β γ (x, y, z)
  set p₂ := ybF13 α γ p₁ with hp₂_def
  set P₁ := ybF12 α β (x, y, z)
  set P₂ := ybF13 α γ P₁ with hP₂_def
  have hp₁ := phiMap_posDef hy hz hβ hγ
  have hp₂ := phiMap_posDef hx hp₁.2 hα hγ
  have hP₁ := phiMap_posDef hx hy hα hβ
  have hP₂ := phiMap_posDef hP₁.1 hz hα hγ
  have hp₂_21 : p₂.2.1 = p₁.2.1 := by rw [hp₂_def, ybF13_def]
  have hP₂_21 : P₂.2.1 = P₁.2.1 := by rw [hP₂_def, ybF13_def]
  have hx₃_eq : P₂.1 = p₁.2.1 * (1 + α • (p₂.1 * p₁.2.1))⁻¹ * (1 + β • (p₂.1 * p₁.2.1)) := by
    have h1 := (yb_first_coord hx hy hz hα hβ hγ).symm
    change (ybF23 β γ P₂).1 = (ybF12 α β p₂).1 at h1
    rwa [ybF23_def, ybF12_def, phiMap_fst, hp₂_21] at h1
  have hz₃_eq : p₂.2.2 = P₁.2.1 * (1 + γ • (P₂.2.2 * P₁.2.1))⁻¹ * (1 + β • (P₂.2.2 * P₁.2.1)) := by
    have h3 := yb_third_coord hx hy hz hα hβ hγ
    change (ybF12 α β p₂).2.2 = (ybF23 β γ P₂).2.2 at h3
    rwa [ybF12_def, ybF23_def, phiMap_snd, hP₂_21] at h3
  have hy₃_t : ((ybF12 α β p₂).2.1)ᵀ =
      (1 + α • (p₂.1 * p₁.2.1)) * (1 + β • (p₂.1 * p₁.2.1))⁻¹ * p₂.1 := by
    have hy₁_pos : p₁.2.1.PosDef := hp₁.1
    have hx₂_pos : p₂.1.PosDef := hp₂.1
    have hdef : (ybF12 α β p₂).2.1 =
        p₂.1 * (1 + β • (p₁.2.1 * p₂.1))⁻¹ * (1 + α • (p₁.2.1 * p₂.1)) := by
      rw [ybF12_def, phiMap_snd, hp₂_21]
    rw [hdef, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_nonsing_inv,
      transpose_one_add_smul_mul_symm α hy₁_pos hx₂_pos,
      transpose_one_add_smul_mul_symm β hy₁_pos hx₂_pos,
      posDef_transpose_eq hx₂_pos, mul_assoc]
  have hY₃_t : ((ybF23 β γ P₂).2.1)ᵀ =
      (1 + γ • (P₂.2.2 * P₁.2.1)) * (1 + β • (P₂.2.2 * P₁.2.1))⁻¹ * P₂.2.2 := by
    have hY₁_pos : P₁.2.1.PosDef := hP₁.2
    have hZ₂_pos : P₂.2.2.PosDef := hP₂.2
    have hdef : (ybF23 β γ P₂).2.1 =
        P₂.2.2 * (1 + β • (P₁.2.1 * P₂.2.2))⁻¹ * (1 + γ • (P₁.2.1 * P₂.2.2)) := by
      rw [ybF23_def, phiMap_fst, hP₂_21]
    rw [hdef, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_nonsing_inv,
      transpose_one_add_smul_mul_symm γ hY₁_pos hZ₂_pos,
      transpose_one_add_smul_mul_symm β hY₁_pos hZ₂_pos,
      posDef_transpose_eq hZ₂_pos, mul_assoc]
  have h_lhs_eq : P₂.1⁻¹ * p₁.2.1 * p₂.1 = ((ybF12 α β p₂).2.1)ᵀ := by
    have hαu : IsUnit (1 + α • (p₂.1 * p₁.2.1)) :=
      isUnit_one_add_smul_mul hp₂.1 hp₁.1 hα
    have hβu : IsUnit (1 + β • (p₂.1 * p₁.2.1)) :=
      isUnit_one_add_smul_mul hp₂.1 hp₁.1 hβ
    have hy₁u : IsUnit p₁.2.1 := hp₁.1.isUnit
    rw [hx₃_eq, Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_inv_of_isUnit hαu,
      hy₃_t, one_add_smul_mul_inv_comm (a := α) hβu]
    calc
      (1 + β • (p₂.1 * p₁.2.1))⁻¹ * ((1 + α • (p₂.1 * p₁.2.1)) * p₁.2.1⁻¹) * p₁.2.1 * p₂.1
          = (1 + β • (p₂.1 * p₁.2.1))⁻¹ * (1 + α • (p₂.1 * p₁.2.1)) *
              (p₁.2.1⁻¹ * p₁.2.1) * p₂.1 := by simp only [mul_assoc]
      _ = (1 + β • (p₂.1 * p₁.2.1))⁻¹ * (1 + α • (p₂.1 * p₁.2.1)) * p₂.1 := by
            rw [inv_mul_of_isUnit hy₁u, mul_one]
  have h_rhs_eq : p₂.2.2⁻¹ * P₁.2.1 * P₂.2.2 = ((ybF23 β γ P₂).2.1)ᵀ := by
    have hγu : IsUnit (1 + γ • (P₂.2.2 * P₁.2.1)) :=
      isUnit_one_add_smul_mul hP₂.2 hP₁.2 hγ
    have hβu : IsUnit (1 + β • (P₂.2.2 * P₁.2.1)) :=
      isUnit_one_add_smul_mul hP₂.2 hP₁.2 hβ
    have hY₁u : IsUnit P₁.2.1 := hP₁.2.isUnit
    rw [hz₃_eq, Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_inv_of_isUnit hγu,
      hY₃_t, one_add_smul_mul_inv_comm (a := γ) hβu]
    calc
      (1 + β • (P₂.2.2 * P₁.2.1))⁻¹ * ((1 + γ • (P₂.2.2 * P₁.2.1)) * P₁.2.1⁻¹) * P₁.2.1 * P₂.2.2
          = (1 + β • (P₂.2.2 * P₁.2.1))⁻¹ * (1 + γ • (P₂.2.2 * P₁.2.1)) *
              (P₁.2.1⁻¹ * P₁.2.1) * P₂.2.2 := by simp only [mul_assoc]
      _ = (1 + β • (P₂.2.2 * P₁.2.1))⁻¹ * (1 + γ • (P₂.2.2 * P₁.2.1)) * P₂.2.2 := by
            rw [inv_mul_of_isUnit hY₁u, mul_one]
  rw [h_lhs_eq, h_rhs_eq, Matrix.transpose_inj]

private theorem yb_lhs_block1 {r : ℕ} {α β γ : ℝ} {x y z : Matrix (Fin r) (Fin r) ℝ}
    (hx : x.PosDef) (hy : y.PosDef) (hz : z.PosDef)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) :
    (1 + γ • ((ybF12 α β (x, y, z)).1 * z))⁻¹ * (1 + α • ((ybF12 α β (x, y, z)).1 * z)) =
      (1 + α • (y * x) + γ • (y * z) + (β * γ) • ((y * x) * (y * z)))⁻¹ *
        (1 + α • ((y * x) + (y * z) + β • ((y * x) * (y * z)))) ∧
    IsUnit (1 + α • (y * x) + γ • (y * z) + (β * γ) • ((y * x) * (y * z))) ∧
    IsUnit (1 + α • ((y * x) + (y * z) + β • ((y * x) * (y * z)))) := by
  have hP₁ := phiMap_posDef hx hy hα hβ
  set P := 1 + α • (y * x)
  set Q := 1 + β • (y * x)
  have hP : IsUnit P := isUnit_one_add_smul_mul hy hx hα
  have hX₁z : (ybF12 α β (x, y, z)).1 * z = P⁻¹ * Q * (y * z) := by
    change (phiMap α β x y).1 * z = P⁻¹ * Q * (y * z)
    rw [phiMap_fst, mul_inv_one_add_smul_mul (isUnit_one_add_smul_mul hx hy hα) hP]
    have hyQ : y * (1 + β • (x * y)) = Q * y := mul_one_add_smul_mul β y x
    calc
      P⁻¹ * y * (1 + β • (x * y)) * z = P⁻¹ * (y * (1 + β • (x * y))) * z := by
        simp only [mul_assoc]
      _ = P⁻¹ * Q * (y * z) := by rw [hyQ]; simp only [mul_assoc]
  have hnum : ∀ c : ℝ,
      1 + c • ((ybF12 α β (x, y, z)).1 * z) = P⁻¹ * (P + c • (Q * (y * z))) := by
    intro c
    rw [hX₁z]
    simp only [mul_add, inv_mul_of_isUnit hP, mul_smul_comm, mul_assoc]
  have hγ_eq : P + γ • (Q * (y * z)) =
      1 + α • (y * x) + γ • (y * z) + (β * γ) • ((y * x) * (y * z)) := by
    simp only [P, Q, add_mul, one_mul, smul_add, smul_mul_assoc, smul_smul, mul_comm γ β]
    abel
  have hα_eq : P + α • (Q * (y * z)) =
      1 + α • ((y * x) + (y * z) + β • ((y * x) * (y * z))) := by
    simp only [P, Q, add_mul, one_mul, smul_add, smul_mul_assoc, smul_smul]
    abel
  have huγ : IsUnit (1 + α • (y * x) + γ • (y * z) + (β * γ) • ((y * x) * (y * z))) := by
    have hu : IsUnit (1 + γ • ((ybF12 α β (x, y, z)).1 * z)) :=
      isUnit_one_add_smul_mul hP₁.1 hz hγ
    have heq : 1 + α • (y * x) + γ • (y * z) + (β * γ) • ((y * x) * (y * z)) =
        P * (1 + γ • ((ybF12 α β (x, y, z)).1 * z)) := by
      rw [← hγ_eq, hnum γ]
      simp only [← mul_assoc, mul_inv_of_isUnit hP, one_mul]
    rw [heq]
    exact hP.mul hu
  have huα : IsUnit (1 + α • ((y * x) + (y * z) + β • ((y * x) * (y * z)))) := by
    have hu : IsUnit (1 + α • ((ybF12 α β (x, y, z)).1 * z)) :=
      isUnit_one_add_smul_mul hP₁.1 hz hα
    have heq : 1 + α • ((y * x) + (y * z) + β • ((y * x) * (y * z))) =
        P * (1 + α • ((ybF12 α β (x, y, z)).1 * z)) := by
      rw [← hα_eq, hnum α]
      simp only [← mul_assoc, mul_inv_of_isUnit hP, one_mul]
    rw [heq]
    exact hP.mul hu
  refine ⟨?_, huγ, huα⟩
  rw [hnum γ, hnum α, hγ_eq, hα_eq, Matrix.mul_inv_rev, inv_inv_of_isUnit hP]
  calc
    (1 + α • (y * x) + γ • (y * z) + (β * γ) • ((y * x) * (y * z)))⁻¹ * P *
        (P⁻¹ * (1 + α • ((y * x) + (y * z) + β • ((y * x) * (y * z)))))
        = (1 + α • (y * x) + γ • (y * z) + (β * γ) • ((y * x) * (y * z)))⁻¹ *
            (P * P⁻¹) * (1 + α • ((y * x) + (y * z) + β • ((y * x) * (y * z)))) := by
              simp only [mul_assoc]
    _ = (1 + α • (y * x) + γ • (y * z) + (β * γ) • ((y * x) * (y * z)))⁻¹ *
          (1 + α • ((y * x) + (y * z) + β • ((y * x) * (y * z)))) := by
          rw [mul_inv_of_isUnit hP, mul_one]

private theorem yb_lhs_block2 {r : ℕ} {α β γ : ℝ} {x y z : Matrix (Fin r) (Fin r) ℝ}
    (hx : x.PosDef) (hy : y.PosDef) (hz : z.PosDef)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) :
    y * (1 + α • (x * (ybF23 β γ (x, y, z)).2.2))⁻¹ *
        (1 + γ • (x * (ybF23 β γ (x, y, z)).2.2)) =
      (1 + γ • ((y * x) + (y * z) + β • ((y * x) * (y * z)))) *
        (1 + α • (y * x) + γ • (y * z) + (α * β) • ((y * x) * (y * z)))⁻¹ * y ∧
    IsUnit (1 + α • (y * x) + γ • (y * z) + (α * β) • ((y * x) * (y * z))) ∧
    IsUnit (1 + γ • ((y * x) + (y * z) + β • ((y * x) * (y * z)))) := by
  have hp₁ := phiMap_posDef hy hz hβ hγ
  set u := y * x
  set v := y * z
  set s := u + v + β • (u * v)
  set ut := x * y
  set vt := z * y
  set st := ut + vt + β • (ut * vt)
  set C := 1 + γ • vt
  set B := 1 + β • vt
  have hC : IsUnit C := isUnit_one_add_smul_mul hz hy hγ
  have hBCinv : B * C⁻¹ = C⁻¹ * B := one_add_smul_mul_inv_comm hC
  have hxz₁ : x * (ybF23 β γ (x, y, z)).2.2 = ut * B * C⁻¹ := by
    have hz₁ : (ybF23 β γ (x, y, z)).2.2 = y * C⁻¹ * B := by
      rw [ybF23_apply, phiMap_snd]
    calc
      x * (ybF23 β γ (x, y, z)).2.2 = x * (y * C⁻¹ * B) := by rw [hz₁]
      _ = ut * (C⁻¹ * B) := by simp only [ut, mul_assoc]
      _ = ut * B * C⁻¹ := by rw [← hBCinv, ← mul_assoc]
  have hnum : ∀ c : ℝ,
      1 + c • (x * (ybF23 β γ (x, y, z)).2.2) = (C + c • (ut * B)) * C⁻¹ := by
    intro c
    rw [hxz₁, add_mul, mul_inv_of_isUnit hC, smul_mul_assoc]
  have hα_t : C + α • (ut * B) = 1 + α • ut + γ • vt + (α * β) • (ut * vt) := by
    simp only [C, B, mul_add, mul_one, smul_add, mul_smul_comm, smul_smul]
    abel
  have hγ_t : C + γ • (ut * B) = 1 + γ • st := by
    simp only [C, B, st, mul_add, mul_one, smul_add, mul_smul_comm, smul_smul, mul_comm γ β]
    abel
  have huα_t : IsUnit (1 + α • ut + γ • vt + (α * β) • (ut * vt)) := by
    have hu : IsUnit (1 + α • (x * (ybF23 β γ (x, y, z)).2.2)) :=
      isUnit_one_add_smul_mul hx hp₁.2 hα
    have heq : 1 + α • ut + γ • vt + (α * β) • (ut * vt) =
        (1 + α • (x * (ybF23 β γ (x, y, z)).2.2)) * C := by
      rw [← hα_t, hnum α]
      simp only [mul_assoc, inv_mul_of_isUnit hC, mul_one]
    rw [heq]
    exact hu.mul hC
  have huγ_t : IsUnit (1 + γ • st) := by
    have hu : IsUnit (1 + γ • (x * (ybF23 β γ (x, y, z)).2.2)) :=
      isUnit_one_add_smul_mul hx hp₁.2 hγ
    have heq : 1 + γ • st = (1 + γ • (x * (ybF23 β γ (x, y, z)).2.2)) * C := by
      rw [← hγ_t, hnum γ]
      simp only [mul_assoc, inv_mul_of_isUnit hC, mul_one]
    rw [heq]
    exact hu.mul hC
  have hy_ut : y * ut = u * y := (mul_assoc y x y).symm
  have hy_vt : y * vt = v * y := (mul_assoc y z y).symm
  have hy_utvt : y * (ut * vt) = (u * v) * y := by
    calc
      y * (ut * vt) = (y * ut) * vt := (mul_assoc y ut vt).symm
      _ = u * (y * vt) := by rw [hy_ut, mul_assoc]
      _ = (u * v) * y := by rw [hy_vt, ← mul_assoc]
  have hy_push_α : y * (1 + α • ut + γ • vt + (α * β) • (ut * vt)) =
      (1 + α • u + γ • v + (α * β) • (u * v)) * y := by
    rw [mul_add, mul_add, mul_add, add_mul, add_mul, add_mul, mul_one, one_mul,
      mul_smul_comm, smul_mul_assoc, hy_ut,
      mul_smul_comm, smul_mul_assoc, hy_vt,
      mul_smul_comm, smul_mul_assoc, hy_utvt]
  have hy_push_γ : y * (1 + γ • st) = (1 + γ • s) * y := by
    dsimp [st, s]
    rw [mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc,
      mul_add, add_mul, mul_add, add_mul, hy_ut, hy_vt, mul_smul_comm, smul_mul_assoc, hy_utvt]
  have huα : IsUnit (1 + α • u + γ • v + (α * β) • (u * v)) :=
    isUnit_of_mul_eq_mul' hy.isUnit huα_t hy_push_α
  have huγ : IsUnit (1 + γ • s) :=
    isUnit_of_mul_eq_mul' hy.isUnit huγ_t hy_push_γ
  have hy_inv_push : y * (1 + α • ut + γ • vt + (α * β) • (ut * vt))⁻¹ =
      (1 + α • u + γ • v + (α * β) • (u * v))⁻¹ * y := by
    refine huα.mul_left_cancel (huα_t.mul_right_cancel ?_)
    calc
      (1 + α • u + γ • v + (α * β) • (u * v)) *
          (y * (1 + α • ut + γ • vt + (α * β) • (ut * vt))⁻¹) *
          (1 + α • ut + γ • vt + (α * β) • (ut * vt))
          = (1 + α • u + γ • v + (α * β) • (u * v)) * y *
              ((1 + α • ut + γ • vt + (α * β) • (ut * vt))⁻¹ *
               (1 + α • ut + γ • vt + (α * β) • (ut * vt))) := by simp only [mul_assoc]
      _ = y * (1 + α • ut + γ • vt + (α * β) • (ut * vt)) := by
            rw [inv_mul_of_isUnit huα_t, mul_one, hy_push_α]
      _ = (1 + α • u + γ • v + (α * β) • (u * v)) *
            ((1 + α • u + γ • v + (α * β) • (u * v))⁻¹ * y) *
            (1 + α • ut + γ • vt + (α * β) • (ut * vt)) := by
            rw [← mul_assoc (1 + α • u + γ • v + (α * β) • (u * v)),
              mul_inv_of_isUnit huα, one_mul]
  refine ⟨?_, huα, huγ⟩
  have hαu : IsUnit (1 + α • (x * (ybF23 β γ (x, y, z)).2.2)) :=
    isUnit_one_add_smul_mul hx hp₁.2 hα
  rw [mul_assoc y, ← one_add_smul_mul_inv_comm hαu,
    hnum γ, hnum α, hγ_t, hα_t, Matrix.mul_inv_rev, inv_inv_of_isUnit hC]
  calc
    y * ((1 + γ • st) * C⁻¹ * (C * (1 + α • ut + γ • vt + (α * β) • (ut * vt))⁻¹))
        = y * ((1 + γ • st) * ((C⁻¹ * C) *
            (1 + α • ut + γ • vt + (α * β) • (ut * vt))⁻¹)) := by simp only [mul_assoc]
    _ = (y * (1 + γ • st)) * (1 + α • ut + γ • vt + (α * β) • (ut * vt))⁻¹ := by
          rw [inv_mul_of_isUnit hC, one_mul]; simp only [mul_assoc]
    _ = (1 + γ • s) * (1 + α • u + γ • v + (α * β) • (u * v))⁻¹ * y := by
          rw [hy_push_γ, mul_assoc (1 + γ • s), hy_inv_push, ← mul_assoc]

private theorem yb_rhs_block1 {r : ℕ} {α β γ : ℝ} {x y z : Matrix (Fin r) (Fin r) ℝ}
    (hx : x.PosDef) (hy : y.PosDef) (hz : z.PosDef)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) :
    (1 + α • ((ybF23 β γ (x, y, z)).2.2 * x))⁻¹ * (1 + γ • ((ybF23 β γ (x, y, z)).2.2 * x)) =
      (1 + α • (y * x) + γ • (y * z) + (α * β) • ((y * z) * (y * x)))⁻¹ *
        (1 + γ • ((y * x) + (y * z) + β • ((y * z) * (y * x)))) ∧
    IsUnit (1 + α • (y * x) + γ • (y * z) + (α * β) • ((y * z) * (y * x))) ∧
    IsUnit (1 + γ • ((y * x) + (y * z) + β • ((y * z) * (y * x)))) := by
  have hp₁ := phiMap_posDef hy hz hβ hγ
  set P := 1 + γ • (y * z)
  set Q := 1 + β • (y * z)
  have hP : IsUnit P := isUnit_one_add_smul_mul hy hz hγ
  have hz₁x : (ybF23 β γ (x, y, z)).2.2 * x = P⁻¹ * Q * (y * x) := by
    change (phiMap β γ y z).2 * x = P⁻¹ * Q * (y * x)
    rw [phiMap_snd, mul_inv_one_add_smul_mul (isUnit_one_add_smul_mul hz hy hγ) hP]
    have hyQ : y * (1 + β • (z * y)) = Q * y := mul_one_add_smul_mul β y z
    calc
      P⁻¹ * y * (1 + β • (z * y)) * x = P⁻¹ * (y * (1 + β • (z * y))) * x := by
        simp only [mul_assoc]
      _ = P⁻¹ * Q * (y * x) := by rw [hyQ]; simp only [mul_assoc]
  have hnum : ∀ c : ℝ,
      1 + c • ((ybF23 β γ (x, y, z)).2.2 * x) = P⁻¹ * (P + c • (Q * (y * x))) := by
    intro c
    rw [hz₁x]
    simp only [mul_add, inv_mul_of_isUnit hP, mul_smul_comm, mul_assoc]
  have hα_eq : P + α • (Q * (y * x)) =
      1 + α • (y * x) + γ • (y * z) + (α * β) • ((y * z) * (y * x)) := by
    simp only [P, Q, add_mul, one_mul, smul_add, smul_mul_assoc, smul_smul]
    abel
  have hγ_eq : P + γ • (Q * (y * x)) =
      1 + γ • ((y * x) + (y * z) + β • ((y * z) * (y * x))) := by
    simp only [P, Q, add_mul, one_mul, smul_add, smul_mul_assoc, smul_smul]
    abel
  have huα : IsUnit (1 + α • (y * x) + γ • (y * z) + (α * β) • ((y * z) * (y * x))) := by
    have hu : IsUnit (1 + α • ((ybF23 β γ (x, y, z)).2.2 * x)) :=
      isUnit_one_add_smul_mul hp₁.2 hx hα
    have heq : 1 + α • (y * x) + γ • (y * z) + (α * β) • ((y * z) * (y * x)) =
        P * (1 + α • ((ybF23 β γ (x, y, z)).2.2 * x)) := by
      rw [← hα_eq, hnum α]
      simp only [← mul_assoc, mul_inv_of_isUnit hP, one_mul]
    rw [heq]
    exact hP.mul hu
  have huγ : IsUnit (1 + γ • ((y * x) + (y * z) + β • ((y * z) * (y * x)))) := by
    have hu : IsUnit (1 + γ • ((ybF23 β γ (x, y, z)).2.2 * x)) :=
      isUnit_one_add_smul_mul hp₁.2 hx hγ
    have heq : 1 + γ • ((y * x) + (y * z) + β • ((y * z) * (y * x))) =
        P * (1 + γ • ((ybF23 β γ (x, y, z)).2.2 * x)) := by
      rw [← hγ_eq, hnum γ]
      simp only [← mul_assoc, mul_inv_of_isUnit hP, one_mul]
    rw [heq]
    exact hP.mul hu
  refine ⟨?_, huα, huγ⟩
  rw [hnum α, hnum γ, hα_eq, hγ_eq, Matrix.mul_inv_rev, inv_inv_of_isUnit hP]
  calc
    (1 + α • (y * x) + γ • (y * z) + (α * β) • ((y * z) * (y * x)))⁻¹ * P *
        (P⁻¹ * (1 + γ • ((y * x) + (y * z) + β • ((y * z) * (y * x)))))
        = (1 + α • (y * x) + γ • (y * z) + (α * β) • ((y * z) * (y * x)))⁻¹ *
            (P * P⁻¹) * (1 + γ • ((y * x) + (y * z) + β • ((y * z) * (y * x)))) := by
              simp only [mul_assoc]
    _ = (1 + α • (y * x) + γ • (y * z) + (α * β) • ((y * z) * (y * x)))⁻¹ *
          (1 + γ • ((y * x) + (y * z) + β • ((y * z) * (y * x)))) := by
          rw [mul_inv_of_isUnit hP, mul_one]

private theorem yb_rhs_block2 {r : ℕ} {α β γ : ℝ} {x y z : Matrix (Fin r) (Fin r) ℝ}
    (hx : x.PosDef) (hy : y.PosDef) (hz : z.PosDef)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) :
    y * (1 + γ • (z * (ybF12 α β (x, y, z)).1))⁻¹ *
        (1 + α • (z * (ybF12 α β (x, y, z)).1)) =
      (1 + α • ((y * x) + (y * z) + β • ((y * z) * (y * x)))) *
        (1 + α • (y * x) + γ • (y * z) + (β * γ) • ((y * z) * (y * x)))⁻¹ * y ∧
    IsUnit (1 + α • (y * x) + γ • (y * z) + (β * γ) • ((y * z) * (y * x))) ∧
    IsUnit (1 + α • ((y * x) + (y * z) + β • ((y * z) * (y * x)))) := by
  have hP₁ := phiMap_posDef hx hy hα hβ
  set u := y * x
  set v := y * z
  set st := u + v + β • (v * u)
  set ut := x * y
  set vt := z * y
  set st' := ut + vt + β • (vt * ut)
  set C := 1 + α • ut
  set B := 1 + β • ut
  have hC : IsUnit C := isUnit_one_add_smul_mul hx hy hα
  have hBCinv : B * C⁻¹ = C⁻¹ * B := one_add_smul_mul_inv_comm hC
  have hzX₁ : z * (ybF12 α β (x, y, z)).1 = vt * B * C⁻¹ := by
    have hX₁ : (ybF12 α β (x, y, z)).1 = y * C⁻¹ * B := by
      rw [ybF12_apply, phiMap_fst]
    calc
      z * (ybF12 α β (x, y, z)).1 = z * (y * C⁻¹ * B) := by rw [hX₁]
      _ = vt * (C⁻¹ * B) := by simp only [vt, mul_assoc]
      _ = vt * B * C⁻¹ := by rw [← hBCinv, ← mul_assoc]
  have hnum : ∀ c : ℝ,
      1 + c • (z * (ybF12 α β (x, y, z)).1) = (C + c • (vt * B)) * C⁻¹ := by
    intro c
    rw [hzX₁, add_mul, mul_inv_of_isUnit hC, smul_mul_assoc]
  have hγ_t : C + γ • (vt * B) = 1 + α • ut + γ • vt + (β * γ) • (vt * ut) := by
    simp only [C, B, mul_add, mul_one, smul_add, mul_smul_comm, smul_smul, mul_comm γ β]
    abel
  have hα_t : C + α • (vt * B) = 1 + α • st' := by
    simp only [C, B, st', mul_add, mul_one, smul_add, mul_smul_comm, smul_smul]
    abel
  have huγ_t : IsUnit (1 + α • ut + γ • vt + (β * γ) • (vt * ut)) := by
    have hu : IsUnit (1 + γ • (z * (ybF12 α β (x, y, z)).1)) :=
      isUnit_one_add_smul_mul hz hP₁.1 hγ
    have heq : 1 + α • ut + γ • vt + (β * γ) • (vt * ut) =
        (1 + γ • (z * (ybF12 α β (x, y, z)).1)) * C := by
      rw [← hγ_t, hnum γ]
      simp only [mul_assoc, inv_mul_of_isUnit hC, mul_one]
    rw [heq]
    exact hu.mul hC
  have huα_t : IsUnit (1 + α • st') := by
    have hu : IsUnit (1 + α • (z * (ybF12 α β (x, y, z)).1)) :=
      isUnit_one_add_smul_mul hz hP₁.1 hα
    have heq : 1 + α • st' = (1 + α • (z * (ybF12 α β (x, y, z)).1)) * C := by
      rw [← hα_t, hnum α]
      simp only [mul_assoc, inv_mul_of_isUnit hC, mul_one]
    rw [heq]
    exact hu.mul hC
  have hy_ut : y * ut = u * y := (mul_assoc y x y).symm
  have hy_vt : y * vt = v * y := (mul_assoc y z y).symm
  have hy_vtut : y * (vt * ut) = (v * u) * y := by
    calc
      y * (vt * ut) = (y * vt) * ut := (mul_assoc y vt ut).symm
      _ = v * (y * ut) := by rw [hy_vt, mul_assoc]
      _ = (v * u) * y := by rw [hy_ut, ← mul_assoc]
  have hy_push_γ : y * (1 + α • ut + γ • vt + (β * γ) • (vt * ut)) =
      (1 + α • u + γ • v + (β * γ) • (v * u)) * y := by
    rw [mul_add, mul_add, mul_add, add_mul, add_mul, add_mul, mul_one, one_mul,
      mul_smul_comm, smul_mul_assoc, hy_ut,
      mul_smul_comm, smul_mul_assoc, hy_vt,
      mul_smul_comm, smul_mul_assoc, hy_vtut]
  have hy_push_α : y * (1 + α • st') = (1 + α • st) * y := by
    dsimp [st', st]
    rw [mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc,
      mul_add, add_mul, mul_add, add_mul, hy_ut, hy_vt, mul_smul_comm, smul_mul_assoc, hy_vtut]
  have huγ : IsUnit (1 + α • u + γ • v + (β * γ) • (v * u)) :=
    isUnit_of_mul_eq_mul' hy.isUnit huγ_t hy_push_γ
  have huα : IsUnit (1 + α • st) :=
    isUnit_of_mul_eq_mul' hy.isUnit huα_t hy_push_α
  have hy_inv_push : y * (1 + α • ut + γ • vt + (β * γ) • (vt * ut))⁻¹ =
      (1 + α • u + γ • v + (β * γ) • (v * u))⁻¹ * y := by
    refine huγ.mul_left_cancel (huγ_t.mul_right_cancel ?_)
    calc
      (1 + α • u + γ • v + (β * γ) • (v * u)) *
          (y * (1 + α • ut + γ • vt + (β * γ) • (vt * ut))⁻¹) *
          (1 + α • ut + γ • vt + (β * γ) • (vt * ut))
          = (1 + α • u + γ • v + (β * γ) • (v * u)) * y *
              ((1 + α • ut + γ • vt + (β * γ) • (vt * ut))⁻¹ *
               (1 + α • ut + γ • vt + (β * γ) • (vt * ut))) := by simp only [mul_assoc]
      _ = y * (1 + α • ut + γ • vt + (β * γ) • (vt * ut)) := by
            rw [inv_mul_of_isUnit huγ_t, mul_one, hy_push_γ]
      _ = (1 + α • u + γ • v + (β * γ) • (v * u)) *
            ((1 + α • u + γ • v + (β * γ) • (v * u))⁻¹ * y) *
            (1 + α • ut + γ • vt + (β * γ) • (vt * ut)) := by
            rw [← mul_assoc (1 + α • u + γ • v + (β * γ) • (v * u)),
              mul_inv_of_isUnit huγ, one_mul]
  refine ⟨?_, huγ, huα⟩
  have hγu : IsUnit (1 + γ • (z * (ybF12 α β (x, y, z)).1)) :=
    isUnit_one_add_smul_mul hz hP₁.1 hγ
  rw [mul_assoc y, ← one_add_smul_mul_inv_comm hγu,
    hnum α, hnum γ, hα_t, hγ_t, Matrix.mul_inv_rev, inv_inv_of_isUnit hC]
  calc
    y * ((1 + α • st') * C⁻¹ * (C * (1 + α • ut + γ • vt + (β * γ) • (vt * ut))⁻¹))
        = y * ((1 + α • st') * ((C⁻¹ * C) *
            (1 + α • ut + γ • vt + (β * γ) • (vt * ut))⁻¹)) := by simp only [mul_assoc]
    _ = (y * (1 + α • st')) * (1 + α • ut + γ • vt + (β * γ) • (vt * ut))⁻¹ := by
          rw [inv_mul_of_isUnit hC, one_mul]; simp only [mul_assoc]
    _ = (1 + α • st) * (1 + α • u + γ • v + (β * γ) • (v * u))⁻¹ * y := by
          rw [hy_push_α, mul_assoc (1 + α • st), hy_inv_push, ← mul_assoc]

private theorem yb_resolvent_eq {r : ℕ} (α β γ : ℝ) (u v : Matrix (Fin r) (Fin r) ℝ)
    (huL1 : IsUnit (1 + α • u + γ • v + (β * γ) • (u * v)))
    (huL2 : IsUnit (1 + α • u + γ • v + (α * β) • (u * v)))
    (huR1 : IsUnit (1 + α • u + γ • v + (α * β) • (v * u)))
    (huR2 : IsUnit (1 + α • u + γ • v + (β * γ) • (v * u)))
    (hsα : IsUnit (1 + α • (u + v + β • (u * v))))
    (hsγ : IsUnit (1 + γ • (u + v + β • (u * v))))
    (hstα : IsUnit (1 + α • (u + v + β • (v * u))))
    (hstγ : IsUnit (1 + γ • (u + v + β • (v * u)))) :
    let s := u + v + β • (u * v)
    let st := u + v + β • (v * u)
    (1 + α • u + γ • v + (β * γ) • (u * v))⁻¹ * (1 + γ • s) * (1 + α • s) *
      (1 + α • u + γ • v + (α * β) • (u * v))⁻¹ =
    (1 + α • u + γ • v + (α * β) • (v * u))⁻¹ * (1 + α • st) * (1 + γ • st) *
      (1 + α • u + γ • v + (β * γ) • (v * u))⁻¹ := by
  intro s st
  have hLHS_unit :
      IsUnit ((1 + α • u + γ • v + (β * γ) • (u * v))⁻¹ * (1 + γ • s) * (1 + α • s) *
        (1 + α • u + γ • v + (α * β) • (u * v))⁻¹) :=
    (((Matrix.isUnit_nonsing_inv_iff.mpr huL1).mul hsγ).mul hsα).mul
      (Matrix.isUnit_nonsing_inv_iff.mpr huL2)
  have hRHS_unit :
      IsUnit ((1 + α • u + γ • v + (α * β) • (v * u))⁻¹ * (1 + α • st) * (1 + γ • st) *
        (1 + α • u + γ • v + (β * γ) • (v * u))⁻¹) :=
    (((Matrix.isUnit_nonsing_inv_iff.mpr huR1).mul hstα).mul hstγ).mul
      (Matrix.isUnit_nonsing_inv_iff.mpr huR2)
  suffices hinv :
      ((1 + α • u + γ • v + (β * γ) • (u * v))⁻¹ * (1 + γ • s) * (1 + α • s) *
        (1 + α • u + γ • v + (α * β) • (u * v))⁻¹)⁻¹ =
      ((1 + α • u + γ • v + (α * β) • (v * u))⁻¹ * (1 + α • st) * (1 + γ • st) *
        (1 + α • u + γ • v + (β * γ) • (v * u))⁻¹)⁻¹ by
    rw [← inv_inv_of_isUnit hLHS_unit, hinv, inv_inv_of_isUnit hRHS_unit]
  set sα := (1 + α • s)⁻¹
  set sγ := (1 + γ • s)⁻¹
  set tα := (1 + α • st)⁻¹
  set tγ := (1 + γ • st)⁻¹
  have hL_split1 : 1 + α • u + γ • v + (α * β) • (u * v) = (1 + α • s) + (γ - α) • v := by
    dsimp [s]
    rw [smul_add, smul_add, smul_smul, sub_smul]
    abel
  have hL_split2 : 1 + α • u + γ • v + (β * γ) • (u * v) = (1 + γ • s) + (α - γ) • u := by
    dsimp [s]
    rw [smul_add, smul_add, smul_smul, sub_smul, mul_comm γ β]
    abel
  have hR_split1 : 1 + α • u + γ • v + (β * γ) • (v * u) = (1 + γ • st) + (α - γ) • u := by
    dsimp [st]
    rw [smul_add, smul_add, smul_smul, sub_smul, mul_comm γ β]
    abel
  have hR_split2 : 1 + α • u + γ • v + (α * β) • (v * u) = (1 + α • st) + (γ - α) • v := by
    dsimp [st]
    rw [smul_add, smul_add, smul_smul, sub_smul]
    abel
  have hL_inv_expand :
      ((1 + α • u + γ • v + (β * γ) • (u * v))⁻¹ * (1 + γ • s) * (1 + α • s) *
        (1 + α • u + γ • v + (α * β) • (u * v))⁻¹)⁻¹ =
      1 + (γ - α) • (v * sα - sγ * u - (γ - α) • (v * sα * sγ * u)) := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
      inv_inv_of_isUnit huL1, inv_inv_of_isUnit huL2, hL_split1, hL_split2]
    have h1 : ((1 + α • s) + (γ - α) • v) * sα = 1 + (γ - α) • (v * sα) := by
      rw [add_mul, mul_inv_of_isUnit hsα, smul_mul_assoc]
    have h2 : sγ * ((1 + γ • s) + (α - γ) • u) = 1 + (α - γ) • (sγ * u) := by
      rw [mul_add, inv_mul_of_isUnit hsγ, mul_smul_comm]
    calc
      ((1 + α • s) + (γ - α) • v) * ((1 + α • s)⁻¹ * ((1 + γ • s)⁻¹ *
          ((1 + γ • s) + (α - γ) • u)))
          = (((1 + α • s) + (γ - α) • v) * sα) *
              (sγ * ((1 + γ • s) + (α - γ) • u)) := by simp only [sα, sγ, mul_assoc]
      _ = (1 + (γ - α) • (v * sα)) * (1 + (α - γ) • (sγ * u)) := by rw [h1, h2]
      _ = 1 + (γ - α) • (v * sα - sγ * u - (γ - α) • (v * sα * sγ * u)) := by
            have hαγ : α - γ = -(γ - α) := by ring
            have hcross : ((γ - α) • (v * sα)) * ((α - γ) • (sγ * u)) =
                -((γ - α) • ((γ - α) • (v * sα * sγ * u))) := by
              rw [hαγ, neg_smul, smul_mul_assoc, mul_neg, mul_smul_comm, smul_neg]
              simp only [mul_assoc]
            rw [mul_add, add_mul, add_mul, one_mul, one_mul, mul_one, hcross, hαγ, neg_smul,
              smul_sub, smul_sub]
            abel
  have hR_inv_expand :
      ((1 + α • u + γ • v + (α * β) • (v * u))⁻¹ * (1 + α • st) * (1 + γ • st) *
        (1 + α • u + γ • v + (β * γ) • (v * u))⁻¹)⁻¹ =
      1 + (γ - α) • (tα * v - u * tγ - (γ - α) • (u * tγ * tα * v)) := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
      inv_inv_of_isUnit huR1, inv_inv_of_isUnit huR2, hR_split1, hR_split2]
    have h1 : ((1 + γ • st) + (α - γ) • u) * tγ = 1 + (α - γ) • (u * tγ) := by
      rw [add_mul, mul_inv_of_isUnit hstγ, smul_mul_assoc]
    have h2 : tα * ((1 + α • st) + (γ - α) • v) = 1 + (γ - α) • (tα * v) := by
      rw [mul_add, inv_mul_of_isUnit hstα, mul_smul_comm]
    calc
      ((1 + γ • st) + (α - γ) • u) * ((1 + γ • st)⁻¹ * ((1 + α • st)⁻¹ *
          ((1 + α • st) + (γ - α) • v)))
          = (((1 + γ • st) + (α - γ) • u) * tγ) *
              (tα * ((1 + α • st) + (γ - α) • v)) := by simp only [tα, tγ, mul_assoc]
      _ = (1 + (α - γ) • (u * tγ)) * (1 + (γ - α) • (tα * v)) := by rw [h1, h2]
      _ = 1 + (γ - α) • (tα * v - u * tγ - (γ - α) • (u * tγ * tα * v)) := by
            have hαγ : α - γ = -(γ - α) := by ring
            have hcross : ((α - γ) • (u * tγ)) * ((γ - α) • (tα * v)) =
                -((γ - α) • ((γ - α) • (u * tγ * tα * v))) := by
              rw [hαγ, neg_smul, neg_mul, smul_mul_assoc, mul_smul_comm]
              simp only [mul_assoc]
            rw [mul_add, add_mul, add_mul, one_mul, one_mul, mul_one, hcross, hαγ, neg_smul,
              smul_sub, smul_sub]
            abel
  rw [hL_inv_expand, hR_inv_expand]
  by_cases hαγ0 : α = γ
  · subst hαγ0
    simp only [sub_self, zero_smul, add_zero]
  · congr 1
    congr 1
    have hsαγ : sα * sγ = sγ * sα := inv_one_add_smul_comm hsα hsγ
    have htαγ : tα * tγ = tγ * tα := inv_one_add_smul_comm hstα hstγ
    have h_res_s : sα - sγ = (γ - α) • (s * sα * sγ) := by
      refine hsα.mul_left_cancel (hsγ.mul_right_cancel ?_)
      calc
        (1 + α • s) * (sα - sγ) * (1 + γ • s)
            = ((1 + α • s) * sα) * (1 + γ • s) - (1 + α • s) * (sγ * (1 + γ • s)) := by
                rw [mul_sub, sub_mul]; simp only [mul_assoc]
        _ = (γ - α) • s := by
              rw [mul_inv_of_isUnit hsα, one_mul, inv_mul_of_isUnit hsγ, mul_one, sub_smul]
              abel
        _ = (1 + α • s) * ((γ - α) • (s * sα * sγ)) * (1 + γ • s) := by
              have hs_comm : (1 + α • s) * s = s * (1 + α • s) := by
                simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
              rw [mul_smul_comm, smul_mul_assoc, ← mul_assoc (1 + α • s),
                ← mul_assoc (1 + α • s), hs_comm, mul_assoc s (1 + α • s),
                mul_inv_of_isUnit hsα, mul_one, mul_assoc s, inv_mul_of_isUnit hsγ, mul_one]
    have h_res_t : tα - tγ = (γ - α) • (tγ * tα * st) := by
      refine hstγ.mul_left_cancel (hstα.mul_right_cancel ?_)
      calc
        (1 + γ • st) * (tα - tγ) * (1 + α • st)
            = (1 + γ • st) * (tα * (1 + α • st)) - ((1 + γ • st) * tγ) * (1 + α • st) := by
                rw [mul_sub, sub_mul]; simp only [mul_assoc]
        _ = (γ - α) • st := by
              rw [inv_mul_of_isUnit hstα, mul_one, mul_inv_of_isUnit hstγ, one_mul, sub_smul]
              abel
        _ = (1 + γ • st) * ((γ - α) • (tγ * tα * st)) * (1 + α • st) := by
              have hinv_γ : (1 + γ • st) * tγ = 1 := mul_inv_of_isUnit hstγ
              have hinv_α : tα * (1 + α • st) = 1 := inv_mul_of_isUnit hstα
              have hst_comm : st * (1 + α • st) = (1 + α • st) * st := by
                simp only [mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc]
              calc
                (γ - α) • st
                    = (γ - α) • (((1 + γ • st) * tγ) * (tα * (st * (1 + α • st)))) := by
                        rw [hinv_γ, one_mul, hst_comm, ← mul_assoc tα, hinv_α, one_mul]
                _ = (1 + γ • st) * ((γ - α) • (tγ * tα * st)) * (1 + α • st) := by
                      rw [mul_smul_comm, smul_mul_assoc]; simp only [mul_assoc]
    have h_lhs_rewrite :
        v * sα - sγ * u - (γ - α) • (v * sα * sγ * u) =
          (v * sα - sα * u) + (γ - α) • ((s - v) * sα * sγ * u) := by
      have : sγ * u = sα * u - (γ - α) • (s * sα * sγ * u) := by
        have h1 : sγ = sα - (γ - α) • (s * sα * sγ) := by
          rw [← h_res_s]; abel
        conv_lhs => rw [h1]
        rw [sub_mul, smul_mul_assoc]
      conv_lhs => rw [this]
      conv_rhs => rw [sub_mul, sub_mul, sub_mul, smul_sub]
      simp only [sub_eq_add_neg]
      abel_nf
    have h_rhs_rewrite :
        tα * v - u * tγ - (γ - α) • (u * tγ * tα * v) =
          (tα * v - u * tα) + (γ - α) • (u * tγ * tα * (st - v)) := by
      have : u * tγ = u * tα - (γ - α) • (u * tγ * tα * st) := by
        have h1 : tγ = tα - (γ - α) • (tγ * tα * st) := by
          rw [← h_res_t]; abel
        conv_lhs => rw [h1]
        rw [mul_sub, mul_smul_comm]
        simp only [mul_assoc]
      conv_lhs =>
        arg 1
        arg 2
        rw [this]
      conv_rhs => rw [mul_sub, smul_sub]
      simp only [mul_assoc, sub_eq_add_neg]
      abel_nf
    have hs_sub_v : s - v = u * (1 + β • v) := by
      dsimp [s]
      rw [mul_add, mul_one, mul_smul_comm]
      abel
    have hst_sub_v : st - v = (1 + β • v) * u := by
      dsimp [st]
      rw [add_mul, one_mul, smul_mul_assoc]
      abel
    have hv_intertwine : (1 + β • v) * s = st * (1 + β • v) := by
      dsimp [s, st]
      simp only [mul_add, add_mul, smul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
        mul_assoc]
      abel
    have hu_intertwine : s * (1 + β • u) = (1 + β • u) * st := by
      dsimp [s, st]
      simp only [mul_add, add_mul, smul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
        mul_assoc]
      abel
    have hv_res : ∀ {κ : ℝ},
        IsUnit (1 + κ • s) → IsUnit (1 + κ • st) →
        (1 + β • v) * (1 + κ • s)⁻¹ = (1 + κ • st)⁻¹ * (1 + β • v) := by
      intro κ hsκ hstκ
      have h1 : (1 + κ • st) * (1 + β • v) = (1 + β • v) * (1 + κ • s) := by
        calc
          (1 + κ • st) * (1 + β • v) = (1 + β • v) + κ • (st * (1 + β • v)) := by
            rw [add_mul (1 : Matrix (Fin r) (Fin r) ℝ), one_mul, smul_mul_assoc]
          _ = (1 + β • v) + κ • ((1 + β • v) * s) := by rw [hv_intertwine]
          _ = (1 + β • v) * (1 + κ • s) := by
            rw [mul_add (1 + β • v) (1 : Matrix (Fin r) (Fin r) ℝ), mul_one, mul_smul_comm]
      refine hstκ.mul_left_cancel (hsκ.mul_right_cancel ?_)
      calc
        (1 + κ • st) * ((1 + β • v) * (1 + κ • s)⁻¹) * (1 + κ • s)
            = (1 + κ • st) * (1 + β • v) * ((1 + κ • s)⁻¹ * (1 + κ • s)) := by
                simp only [mul_assoc]
        _ = (1 + β • v) * (1 + κ • s) := by rw [inv_mul_of_isUnit hsκ, mul_one, h1]
        _ = (1 + κ • st) * ((1 + κ • st)⁻¹ * (1 + β • v)) * (1 + κ • s) := by
              rw [← mul_assoc (1 + κ • st), mul_inv_of_isUnit hstκ, one_mul]
    have hu_res : ∀ {κ : ℝ},
        IsUnit (1 + κ • s) → IsUnit (1 + κ • st) →
        (1 + κ • s)⁻¹ * (1 + β • u) = (1 + β • u) * (1 + κ • st)⁻¹ := by
      intro κ hsκ hstκ
      have h1 : (1 + κ • s) * (1 + β • u) = (1 + β • u) * (1 + κ • st) := by
        calc
          (1 + κ • s) * (1 + β • u) = (1 + β • u) + κ • (s * (1 + β • u)) := by
            rw [add_mul (1 : Matrix (Fin r) (Fin r) ℝ), one_mul, smul_mul_assoc]
          _ = (1 + β • u) + κ • ((1 + β • u) * st) := by rw [hu_intertwine]
          _ = (1 + β • u) * (1 + κ • st) := by
            rw [mul_add (1 + β • u) (1 : Matrix (Fin r) (Fin r) ℝ), mul_one, mul_smul_comm]
      refine hsκ.mul_left_cancel (hstκ.mul_right_cancel ?_)
      calc
        (1 + κ • s) * ((1 + κ • s)⁻¹ * (1 + β • u)) * (1 + κ • st)
            = ((1 + κ • s) * (1 + κ • s)⁻¹) * ((1 + β • u) * (1 + κ • st)) := by
                simp only [mul_assoc]
        _ = (1 + κ • s) * (1 + β • u) := by rw [mul_inv_of_isUnit hsκ, one_mul, h1]
        _ = (1 + κ • s) * ((1 + β • u) * (1 + κ • st)⁻¹) * (1 + κ • st) := by
              simp only [mul_assoc]
              rw [inv_mul_of_isUnit hstκ, mul_one]
    have heq5_2 : (1 + β • v) * sα * sγ = tγ * tα * (1 + β • v) := by
      have h1 : (1 + β • v) * sα = tα * (1 + β • v) := hv_res hsα hstα
      have h2 : (1 + β • v) * sγ = tγ * (1 + β • v) := hv_res hsγ hstγ
      calc
        (1 + β • v) * sα * sγ = tα * ((1 + β • v) * sγ) := by rw [h1]; simp only [mul_assoc]
        _ = tγ * tα * (1 + β • v) := by rw [h2, ← mul_assoc, htαγ]
    have heq5_1 : v * sα - sα * u = tα * v - u * tα := by
      by_cases hβ0 : β = 0
      · subst hβ0
        have hst_eq : st = s := by
          dsimp [st, s]; simp only [zero_smul, add_zero]
        have htα_eq : tα = sα := by dsimp [tα, sα]; rw [hst_eq]
        rw [htα_eq]
        have hinv : sα * (1 + α • s) = 1 := inv_mul_of_isUnit hsα
        have hs_comm : s * sα = sα * s := by
          have h1 : s * (1 + α • s) = (1 + α • s) * s := by
            rw [mul_add s (1 : Matrix (Fin r) (Fin r) ℝ), mul_one,
              add_mul (1 : Matrix (Fin r) (Fin r) ℝ), one_mul, mul_smul_comm, smul_mul_assoc]
          refine hsα.mul_right_cancel ?_
          calc
            s * sα * (1 + α • s) = s * (sα * (1 + α • s)) := by simp only [mul_assoc]
            _ = s := by rw [hinv, mul_one]
            _ = (sα * (1 + α • s)) * s := by rw [hinv, one_mul]
            _ = sα * ((1 + α • s) * s) := by simp only [mul_assoc]
            _ = sα * (s * (1 + α • s)) := by rw [h1]
            _ = sα * s * (1 + α • s) := by simp only [mul_assoc]
        have hs_expand : (u + v) * sα = sα * (u + v) := by
          have : u + v = s := by dsimp [s]; simp only [zero_smul, add_zero]
          rwa [this]
        rw [add_mul, mul_add] at hs_expand
        calc
          v * sα - sα * u = (u * sα + v * sα) - sα * u - u * sα := by abel
          _ = (sα * u + sα * v) - sα * u - u * sα := by rw [hs_expand]
          _ = sα * v - u * sα := by abel
      · have hβ_eq : β • (v * sα - sα * u) = β • (tα * v - u * tα) := by
          have hL : (1 + β • v) * sα - sα * (1 + β • u) = β • (v * sα - sα * u) := by
            rw [add_mul, one_mul, mul_add, mul_one, smul_mul_assoc, mul_smul_comm, smul_sub]
            abel
          have hR : tα * (1 + β • v) - (1 + β • u) * tα = β • (tα * v - u * tα) := by
            rw [mul_add, mul_one, add_mul, one_mul, mul_smul_comm, smul_mul_assoc, smul_sub]
            abel
          have hv1 : (1 + β • v) * sα = tα * (1 + β • v) := hv_res hsα hstα
          have hu1 : sα * (1 + β • u) = (1 + β • u) * tα := hu_res hsα hstα
          rw [← hL, ← hR, hv1, hu1]
        exact smul_right_injective _ hβ0 hβ_eq
    rw [h_lhs_rewrite, h_rhs_rewrite, heq5_1, hs_sub_v, hst_sub_v]
    congr 2
    calc
      u * (1 + β • v) * sα * sγ * u = u * ((1 + β • v) * sα * sγ) * u := by
        simp only [mul_assoc]
      _ = u * tγ * tα * ((1 + β • v) * u) := by rw [heq5_2]; simp only [mul_assoc]

/-- Second coordinate equality `y₃ = Y₃` in the matrix Yang-Baxter identity. -/
theorem yb_second_coord {r : ℕ} {α β γ : ℝ} {x y z : Matrix (Fin r) (Fin r) ℝ}
    (hx : x.PosDef) (hy : y.PosDef) (hz : z.PosDef)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) :
    (ybF12 α β (ybF13 α γ (ybF23 β γ (x, y, z)))).2.1 =
      (ybF23 β γ (ybF13 α γ (ybF12 α β (x, y, z)))).2.1 := by
  rw [yb_y3_iff_conj hx hy hz hα hβ hγ]
  have hp₁ := phiMap_posDef hy hz hβ hγ
  have hP₁ := phiMap_posDef hx hy hα hβ
  have hy₁z₁ : z⁻¹ * (ybF23 β γ (x, y, z)).2.1 * (ybF23 β γ (x, y, z)).2.2 = y := by
    have hmul : (ybF23 β γ (x, y, z)).2.1 * (ybF23 β γ (x, y, z)).2.2 = z * y :=
      phiMap_fst_mul_snd (isUnit_one_add_smul_mul hy hz hβ) (isUnit_one_add_smul_mul hz hy hγ)
    rw [mul_assoc, hmul, ← mul_assoc, inv_mul_of_isUnit hz.isUnit, one_mul]
  have hY₁X₁ : x⁻¹ * (ybF12 α β (x, y, z)).2.1 * (ybF12 α β (x, y, z)).1 = y := by
    have hmul : (ybF12 α β (x, y, z)).2.1 * (ybF12 α β (x, y, z)).1 = x * y :=
      phiMap_snd_mul_fst (isUnit_one_add_smul_mul hy hx hβ) (isUnit_one_add_smul_mul hx hy hα)
    rw [mul_assoc, hmul, ← mul_assoc, inv_mul_of_isUnit hx.isUnit, one_mul]
  obtain ⟨hL1, huL1, hsα⟩ := yb_lhs_block1 hx hy hz hα hβ hγ
  obtain ⟨hL2, huL2, hsγ⟩ := yb_lhs_block2 hx hy hz hα hβ hγ
  obtain ⟨hR1, huR1, hstγ⟩ := yb_rhs_block1 hx hy hz hα hβ hγ
  obtain ⟨hR2, huR2, hstα⟩ := yb_rhs_block2 hx hy hz hα hβ hγ
  set u := y * x
  set v := y * z
  set s := u + v + β • (u * v)
  set st := u + v + β • (v * u)
  have hLHS_conj :
      (ybF13 α γ (ybF12 α β (x, y, z))).1⁻¹ *
          (ybF23 β γ (x, y, z)).2.1 * (ybF13 α γ (ybF23 β γ (x, y, z))).1 =
        (1 + α • u + γ • v + (β * γ) • (u * v))⁻¹ * (1 + γ • s) * (1 + α • s) *
          (1 + α • u + γ • v + (α * β) • (u * v))⁻¹ * y := by
    have hP₂1 : (ybF13 α γ (ybF12 α β (x, y, z))).1⁻¹ =
        (1 + γ • ((ybF12 α β (x, y, z)).1 * z))⁻¹ *
          (1 + α • ((ybF12 α β (x, y, z)).1 * z)) * z⁻¹ := by
      have hαu : IsUnit (1 + α • ((ybF12 α β (x, y, z)).1 * z)) :=
        isUnit_one_add_smul_mul hP₁.1 hz hα
      have hdef : (ybF13 α γ (ybF12 α β (x, y, z))).1 =
          z * (1 + α • ((ybF12 α β (x, y, z)).1 * z))⁻¹ *
            (1 + γ • ((ybF12 α β (x, y, z)).1 * z)) := by
        rw [ybF13_def, phiMap_fst]
        simp only [ybF12_apply]
      rw [hdef, Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_inv_of_isUnit hαu, ← mul_assoc]
    have hp₂1 : (ybF13 α γ (ybF23 β γ (x, y, z))).1 =
        (ybF23 β γ (x, y, z)).2.2 * (1 + α • (x * (ybF23 β γ (x, y, z)).2.2))⁻¹ *
          (1 + γ • (x * (ybF23 β γ (x, y, z)).2.2)) := by
      rw [ybF13_def, phiMap_fst]
      simp only [ybF23_apply]
    rw [hP₂1, hp₂1]
    have hgroup :
        (1 + γ • ((ybF12 α β (x, y, z)).1 * z))⁻¹ *
            (1 + α • ((ybF12 α β (x, y, z)).1 * z)) * z⁻¹ * (ybF23 β γ (x, y, z)).2.1 *
            ((ybF23 β γ (x, y, z)).2.2 * (1 + α • (x * (ybF23 β γ (x, y, z)).2.2))⁻¹ *
              (1 + γ • (x * (ybF23 β γ (x, y, z)).2.2))) =
          ((1 + γ • ((ybF12 α β (x, y, z)).1 * z))⁻¹ *
              (1 + α • ((ybF12 α β (x, y, z)).1 * z))) *
            (z⁻¹ * (ybF23 β γ (x, y, z)).2.1 * (ybF23 β γ (x, y, z)).2.2) *
            (1 + α • (x * (ybF23 β γ (x, y, z)).2.2))⁻¹ *
            (1 + γ • (x * (ybF23 β γ (x, y, z)).2.2)) := by simp only [mul_assoc]
    rw [hgroup, hy₁z₁, mul_assoc _ y, mul_assoc _ (y * _), hL1, hL2]
    have hs_comm : (1 + α • s) * (1 + γ • s) = (1 + γ • s) * (1 + α • s) :=
      one_add_smul_comm α γ s
    calc
      (1 + α • u + γ • v + (β * γ) • (u * v))⁻¹ * (1 + α • s) *
          ((1 + γ • s) * (1 + α • u + γ • v + (α * β) • (u * v))⁻¹ * y)
          = (1 + α • u + γ • v + (β * γ) • (u * v))⁻¹ * ((1 + α • s) * (1 + γ • s)) *
              (1 + α • u + γ • v + (α * β) • (u * v))⁻¹ * y := by simp only [mul_assoc]
      _ = (1 + α • u + γ • v + (β * γ) • (u * v))⁻¹ * (1 + γ • s) * (1 + α • s) *
            (1 + α • u + γ • v + (α * β) • (u * v))⁻¹ * y := by
            rw [hs_comm]; simp only [mul_assoc]
  have hRHS_conj :
      (ybF13 α γ (ybF23 β γ (x, y, z))).2.2⁻¹ *
          (ybF12 α β (x, y, z)).2.1 * (ybF13 α γ (ybF12 α β (x, y, z))).2.2 =
        (1 + α • u + γ • v + (α * β) • (v * u))⁻¹ * (1 + α • st) * (1 + γ • st) *
          (1 + α • u + γ • v + (β * γ) • (v * u))⁻¹ * y := by
    have hp₂2 : (ybF13 α γ (ybF23 β γ (x, y, z))).2.2⁻¹ =
        (1 + α • ((ybF23 β γ (x, y, z)).2.2 * x))⁻¹ *
          (1 + γ • ((ybF23 β γ (x, y, z)).2.2 * x)) * x⁻¹ := by
      have hγu : IsUnit (1 + γ • ((ybF23 β γ (x, y, z)).2.2 * x)) :=
        isUnit_one_add_smul_mul hp₁.2 hx hγ
      have hdef : (ybF13 α γ (ybF23 β γ (x, y, z))).2.2 =
          x * (1 + γ • ((ybF23 β γ (x, y, z)).2.2 * x))⁻¹ *
            (1 + α • ((ybF23 β γ (x, y, z)).2.2 * x)) := by
        rw [ybF13_def, phiMap_snd]
        simp only [ybF23_apply]
      rw [hdef, Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_inv_of_isUnit hγu, ← mul_assoc]
    have hP₂2 : (ybF13 α γ (ybF12 α β (x, y, z))).2.2 =
        (ybF12 α β (x, y, z)).1 * (1 + γ • (z * (ybF12 α β (x, y, z)).1))⁻¹ *
          (1 + α • (z * (ybF12 α β (x, y, z)).1)) := by
      rw [ybF13_def, phiMap_snd]
      simp only [ybF12_apply]
    rw [hp₂2, hP₂2]
    have hgroup :
        (1 + α • ((ybF23 β γ (x, y, z)).2.2 * x))⁻¹ *
            (1 + γ • ((ybF23 β γ (x, y, z)).2.2 * x)) * x⁻¹ * (ybF12 α β (x, y, z)).2.1 *
            ((ybF12 α β (x, y, z)).1 * (1 + γ • (z * (ybF12 α β (x, y, z)).1))⁻¹ *
              (1 + α • (z * (ybF12 α β (x, y, z)).1))) =
          ((1 + α • ((ybF23 β γ (x, y, z)).2.2 * x))⁻¹ *
              (1 + γ • ((ybF23 β γ (x, y, z)).2.2 * x))) *
            (x⁻¹ * (ybF12 α β (x, y, z)).2.1 * (ybF12 α β (x, y, z)).1) *
            (1 + γ • (z * (ybF12 α β (x, y, z)).1))⁻¹ *
            (1 + α • (z * (ybF12 α β (x, y, z)).1)) := by simp only [mul_assoc]
    rw [hgroup, hY₁X₁, mul_assoc _ y, mul_assoc _ (y * _), hR1, hR2]
    have hst_comm : (1 + γ • st) * (1 + α • st) = (1 + α • st) * (1 + γ • st) :=
      one_add_smul_comm γ α st
    calc
      (1 + α • u + γ • v + (α * β) • (v * u))⁻¹ * (1 + γ • st) *
          ((1 + α • st) * (1 + α • u + γ • v + (β * γ) • (v * u))⁻¹ * y)
          = (1 + α • u + γ • v + (α * β) • (v * u))⁻¹ * ((1 + γ • st) * (1 + α • st)) *
              (1 + α • u + γ • v + (β * γ) • (v * u))⁻¹ * y := by simp only [mul_assoc]
      _ = (1 + α • u + γ • v + (α * β) • (v * u))⁻¹ * (1 + α • st) * (1 + γ • st) *
            (1 + α • u + γ • v + (β * γ) • (v * u))⁻¹ * y := by
            rw [hst_comm]; simp only [mul_assoc]
  rw [hLHS_conj, hRHS_conj,
    yb_resolvent_eq α β γ u v huL1 huL2 huR1 huR2 hsα hsγ hstα hstγ]

end SecondCoordinate

section MainTheorem

/-- Parametric Yang-Baxter equation for `phiMap` on positive definite matrices with
`α, β, γ ≥ 0`. -/
theorem phiMap_yangBaxter {r : ℕ} {α β γ : ℝ} {x y z : Matrix (Fin r) (Fin r) ℝ}
    (hx : x.PosDef) (hy : y.PosDef) (hz : z.PosDef)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) :
    ybF12 α β (ybF13 α γ (ybF23 β γ (x, y, z))) =
      ybF23 β γ (ybF13 α γ (ybF12 α β (x, y, z))) := by
  ext1
  · exact yb_first_coord hx hy hz hα hβ hγ
  · ext1
    · exact yb_second_coord hx hy hz hα hβ hγ
    · exact yb_third_coord hx hy hz hα hβ hγ

/-- Parametric Yang-Baxter equation for `symPhi` on `posDefCone r` with `α, β, γ ≥ 0`. -/
theorem symPhi_yangBaxter {r : ℕ} {α β γ : ℝ} {x y z : SymMat r}
    (hx : x ∈ posDefCone r) (hy : y ∈ posDefCone r) (hz : z ∈ posDefCone r)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) :
    symYbF12 α β (symYbF13 α γ (symYbF23 β γ (x, y, z))) =
      symYbF23 β γ (symYbF13 α γ (symYbF12 α β (x, y, z))) := by
  have hp₁ := symYbF23_mem hx hy hz hβ hγ
  have hp₂ := symYbF13_mem hp₁.1 hp₁.2.1 hp₁.2.2 hα hγ
  have hP₁ := symYbF12_mem hx hy hz hα hβ
  have hP₂ := symYbF13_mem hP₁.1 hP₁.2.1 hP₁.2.2 hα hγ
  have hcoe_L :
      (((symYbF12 α β (symYbF13 α γ (symYbF23 β γ (x, y, z)))).1 : Matrix (Fin r) (Fin r) ℝ),
        ((symYbF12 α β (symYbF13 α γ (symYbF23 β γ (x, y, z)))).2.1 : Matrix (Fin r) (Fin r) ℝ),
        ((symYbF12 α β (symYbF13 α γ (symYbF23 β γ (x, y, z)))).2.2 : Matrix (Fin r) (Fin r) ℝ)) =
        ybF12 α β (ybF13 α γ (ybF23 β γ (x, y, z))) := by
    rw [coe_symYbF12 hp₂.1 hp₂.2.1 hα hβ, coe_symYbF13 hp₁.1 hp₁.2.2 hα hγ,
      coe_symYbF23 hy hz hβ hγ]
  have hcoe_R :
      (((symYbF23 β γ (symYbF13 α γ (symYbF12 α β (x, y, z)))).1 : Matrix (Fin r) (Fin r) ℝ),
        ((symYbF23 β γ (symYbF13 α γ (symYbF12 α β (x, y, z)))).2.1 : Matrix (Fin r) (Fin r) ℝ),
        ((symYbF23 β γ (symYbF13 α γ (symYbF12 α β (x, y, z)))).2.2 : Matrix (Fin r) (Fin r) ℝ)) =
        ybF23 β γ (ybF13 α γ (ybF12 α β (x, y, z))) := by
    rw [coe_symYbF23 hP₂.2.1 hP₂.2.2 hβ hγ, coe_symYbF13 hP₁.1 hP₁.2.2 hα hγ,
      coe_symYbF12 hx hy hα hβ]
  have hmat := phiMap_yangBaxter hx hy hz hα hβ hγ
  rw [← hcoe_L, ← hcoe_R] at hmat
  ext1
  · exact Subtype.ext (congrArg (·.1) hmat)
  · ext1
    · exact Subtype.ext (congrArg (·.2.1) hmat)
    · exact Subtype.ext (congrArg (·.2.2) hmat)

end MainTheorem

end Papers.arxiv_2602_12713
