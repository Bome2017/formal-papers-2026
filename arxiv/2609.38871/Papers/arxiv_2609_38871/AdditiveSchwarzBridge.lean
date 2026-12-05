module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shubin Fu and Xiang Zhong,
   "A Kernel-Aware Two-Grid Preconditioner for Cell-Centered Nearly Incompressible Elasticity",
   arXiv:2609.38871 (nearly-2g-arxiv.tex), https://arxiv.org/abs/2609.38871.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.LinearAlgebra.AdditiveSchwarz

/-!
# Split Additive Schwarz, Colored Sweeps, and Symmetric Two-Grid Operator

Matrix-level additive Schwarz and smoother infrastructure for Shubin Fu and Xiang Zhong,
*A Kernel-Aware Two-Grid Preconditioner for Cell-Centered Nearly Incompressible Elasticity*
(`arXiv:2609.38871`, `nearly-2g-arxiv.tex`): split coarse
preconditioning and two-level additive Schwarz bridged to `Matrix.amgCoarseMatrix`,
`Matrix.amgCoarseCorrection`, and `Matrix.additiveSchwarzMatrix`, colorwise overlap upper bounds,
colored forward/backward sweeps, and equivalence with the symmetric two-grid operator. The
additive-vs-hybrid comparison and spectral conditioning bounds are formalized in
`Papers.arxiv-2609.38871.HybridComparison`.

## Main declarations

- **Two-level Schwarz bridge & split coarse preconditioner**: `TwoLevelIdx`, `TwoLevelDof`,
  `TwoLevelDof.toDispEquiv`, `TwoLevelDof.toKernelEquiv`, `TwoLevelDof.toPatchEquiv`,
  `twoLevelSchwarzRestrict`, `twoLevelSchwarzRestrict_def`, `splitCoarsePrecond`,
  `splitCoarsePrecond_def`, `isSymm_splitCoarsePrecond`, `splitCoarsePrecond_mul_eq`,
  `twoLevelSchwarzPrecondInv_eq`, `twoLevelSchwarzMatrix_eq`,
  `dotProduct_mulVec_twoLevelSchwarzMatrix`, `twoLevelSchwarzMatrix_lower_of_decomp`.
- **Colorwise overlap upper bound**: `colorOp`, `colorOp_def`, `mul_colorOp_eq_transpose_mul`,
  `dotProduct_mulVec_colorOp_comm`, `dotProduct_mulVec_colorOp_eq_sum`, `colorOp_energy_bounds`,
  `twoLevelSchwarzMatrix_energy_le`.
- **Colored sweeps & symmetric two-grid preconditioner**: `symmSmoother`, `symmSmoother_def`,
  `isSymm_symmSmoother`, `forwardErrorProp`, `forwardErrorProp_def`, `backwardErrorProp`,
  `backwardErrorProp_def`, `forwardSmoother`, `forwardSmoother_def`, `twoLevelPrecond`,
  `twoLevelPrecond_def`, `isSymm_twoLevelPrecond`, `one_sub_forwardSmoother_mul`,
  `one_sub_transpose_forwardSmoother_mul`, `one_sub_transpose_forwardSmoother_mul_eq_backward`,
  `colorPrecond`, `colorPrecond_def`, `colorPrecond_mul_eq`, `colorSweepStep`,
  `colorSweepStep_def`, `forwardSweep`, `forwardSweep_def`, `backwardSweep`, `backwardSweep_def`,
  `twoLevelAlgApply`, `twoLevelAlgApply_def`, `forwardSweep_zero_eq`, `twoLevelAlgApply_eq`.

## Source correspondence

- `nearly-2g-arxiv.tex` (`arXiv:2609.38871`):
  - Section 3.2: `Matrix.amgCoarseMatrix`, `Matrix.amgCoarseCorrection`,
    `splitCoarsePrecond`.
  - Section 3.3: `forwardErrorProp`, `backwardErrorProp`, `forwardSmoother`,
    `symmSmoother`, `colorPrecond`, `colorSweepStep`, `forwardSweep`, `backwardSweep`.
  - Section 3.4: `twoLevelPrecond`,
    `twoLevelAlgApply`, `isSymm_twoLevelPrecond`, `forwardSweep_zero_eq`, `twoLevelAlgApply_eq`.
  - Section 4.4: `Matrix.additiveSchwarzMatrix`,
    `TwoLevelIdx`, `TwoLevelDof`, `twoLevelSchwarzRestrict`,
    `twoLevelSchwarzMatrix_lower_of_decomp`, `colorOp`, `colorOp_energy_bounds`,
    `twoLevelSchwarzMatrix_energy_le`, `one_sub_forwardSmoother_mul`,
    `one_sub_transpose_forwardSmoother_mul`, `one_sub_transpose_forwardSmoother_mul_eq_backward`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix MatrixOrder

namespace Papers.arxiv_2609_38871

section Helpers

private lemma psd_nonneg {N : Type*} [Fintype N] {M : Matrix N N ℝ}
    (hM : M.PosSemidef) (u : N → ℝ) : 0 ≤ dotProduct u (M *ᵥ u) := by
  simpa only [star_trivial] using hM.dotProduct_mulVec_nonneg u

private lemma bilin_cauchy_schwarz_sq {N : Type*} [Fintype N] {M : Matrix N N ℝ}
    (hM : M.PosSemidef) (u v : N → ℝ) :
    (dotProduct u (M *ᵥ v)) ^ 2 ≤ dotProduct u (M *ᵥ u) * dotProduct v (M *ᵥ v) := by
  have hcomm : dotProduct v (M *ᵥ u) = dotProduct u (M *ᵥ v) :=
    hM.isHermitian.isSymm.dotProduct_mulVec_comm
  have hquad : ∀ t : ℝ, 0 ≤ dotProduct u (M *ᵥ u) + 2 * t * dotProduct u (M *ᵥ v) +
      t ^ 2 * dotProduct v (M *ᵥ v) := fun t ↦ by
    have h := psd_nonneg hM (u + t • v)
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct, add_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, hcomm] at h
    linarith
  by_cases hv : dotProduct v (M *ᵥ v) = 0
  · have huv : dotProduct u (M *ᵥ v) = 0 := by
      by_contra hne
      have h := hquad (-(dotProduct u (M *ᵥ u) + 1) / (2 * dotProduct u (M *ᵥ v)))
      rw [hv, mul_zero, add_zero] at h
      have hmul : 2 * (-(dotProduct u (M *ᵥ u) + 1) / (2 * dotProduct u (M *ᵥ v))) *
          dotProduct u (M *ᵥ v) = -(dotProduct u (M *ᵥ u) + 1) := by field_simp [hne]
      linarith
    rw [huv, hv, mul_zero, zero_pow two_ne_zero]
  · have hvpos : 0 < dotProduct v (M *ᵥ v) := lt_of_le_of_ne (psd_nonneg hM v) (Ne.symm hv)
    have hmul := mul_nonneg (hquad (-dotProduct u (M *ᵥ v) / dotProduct v (M *ᵥ v))) hvpos.le
    have hid : (dotProduct u (M *ᵥ u) +
        2 * (-dotProduct u (M *ᵥ v) / dotProduct v (M *ᵥ v)) * dotProduct u (M *ᵥ v) +
        (-dotProduct u (M *ᵥ v) / dotProduct v (M *ᵥ v)) ^ 2 * dotProduct v (M *ᵥ v)) *
        dotProduct v (M *ᵥ v) =
        dotProduct u (M *ᵥ u) * dotProduct v (M *ᵥ v) - (dotProduct u (M *ᵥ v)) ^ 2 := by
      field_simp [hvpos.ne']; ring
    linarith

private lemma bilin_abs_le_sqrt_mul_sqrt {N : Type*} [Fintype N] {M : Matrix N N ℝ}
    (hM : M.PosSemidef) (u v : N → ℝ) :
    |dotProduct u (M *ᵥ v)| ≤
      Real.sqrt (dotProduct u (M *ᵥ u)) * Real.sqrt (dotProduct v (M *ᵥ v)) := by
  rw [← Real.sqrt_mul (psd_nonneg hM u), ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (bilin_cauchy_schwarz_sq hM u v)

private lemma dotProduct_mulVec_left {p q : Type*} [Fintype p] [Fintype q]
    (M : Matrix p q ℝ) (u : q → ℝ) (y : p → ℝ) :
    dotProduct (M *ᵥ u) y = dotProduct u (Mᵀ *ᵥ y) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.transpose_transpose M,
    Matrix.vecMul_transpose, Matrix.transpose_transpose, dotProduct_comm]

private lemma isSymm_amgCoarseCorrection {N K : Type*} [Fintype N] [Fintype K] [DecidableEq K]
    {A : Matrix N N ℝ} (hA : A.IsSymm) (R_op : Matrix K N ℝ) :
    (Matrix.amgCoarseCorrection R_op A R_opᵀ).IsSymm := by
  have hG : (Matrix.amgCoarseMatrix R_op A R_opᵀ)ᵀ = Matrix.amgCoarseMatrix R_op A R_opᵀ := by
    rw [Matrix.amgCoarseMatrix_def, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hA.eq, Matrix.mul_assoc]
  rw [Matrix.IsSymm, Matrix.amgCoarseCorrection_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_nonsing_inv, hG, Matrix.mul_assoc]

private lemma mul_amgCoarseCorrection_mul_eq_transpose {N K : Type*} [Fintype N] [Fintype K]
    [DecidableEq K] {A : Matrix N N ℝ} (hA : A.IsSymm) (R_op : Matrix K N ℝ) :
    A * (Matrix.amgCoarseCorrection R_op A R_opᵀ * A) =
      (Matrix.amgCoarseCorrection R_op A R_opᵀ * A)ᵀ * A := by
  rw [Matrix.transpose_mul, hA.eq, (isSymm_amgCoarseCorrection hA R_op).eq, Matrix.mul_assoc]

private lemma dotProduct_amgCoarseCorrection_mul_self {N K : Type*} [Fintype N]
    [Fintype K] [DecidableEq K] {A : Matrix N N ℝ} (hA : A.PosDef) {R_op : Matrix K N ℝ}
    (hR : Function.Injective R_opᵀ.mulVec) (v : N → ℝ) :
    dotProduct v (A *ᵥ ((Matrix.amgCoarseCorrection R_op A R_opᵀ * A) *ᵥ v)) =
      dotProduct ((Matrix.amgCoarseCorrection R_op A R_opᵀ * A) *ᵥ v)
        (A *ᵥ ((Matrix.amgCoarseCorrection R_op A R_opᵀ * A) *ᵥ v)) := by
  classical
  have hAc : IsUnit (Matrix.amgCoarseMatrix R_op A R_opᵀ) := by
    rw [Matrix.amgCoarseMatrix_def]
    exact (Matrix.posDef_galerkinLocalMatrix hA hR).isUnit
  have hE := Matrix.amgErrorPropagation_mul_self hAc
  rw [Matrix.amgErrorPropagation_def] at hE
  set Q := Matrix.amgCoarseCorrection R_op A R_opᵀ * A
  have hQ2 : Q * Q = Q := by
    calc Q * Q = (1 - Q) * (1 - Q) - (1 - Q - Q) := by noncomm_ring
      _ = (1 - Q) - (1 - Q - Q) := by rw [hE]
      _ = Q := by abel
  calc dotProduct v (A *ᵥ (Q *ᵥ v))
      = dotProduct v (A *ᵥ ((Q * Q) *ᵥ v)) := by rw [hQ2]
    _ = dotProduct v (A *ᵥ (Q *ᵥ (Q *ᵥ v))) := by simp only [Matrix.mulVec_mulVec]
    _ = dotProduct v ((A * Q) *ᵥ (Q *ᵥ v)) := by
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = dotProduct v ((Qᵀ * A) *ᵥ (Q *ᵥ v)) := by
        rw [mul_amgCoarseCorrection_mul_eq_transpose hA.isHermitian.isSymm R_op]
    _ = dotProduct (Q *ᵥ v) (A *ᵥ (Q *ᵥ v)) := by
        rw [dotProduct_mulVec_left]; simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]

private lemma amgCoarseCorrection_mul_energy_le {N K : Type*} [Fintype N]
    [Fintype K] [DecidableEq K] {A : Matrix N N ℝ} (hA : A.PosDef) {P : Matrix N K ℝ}
    (hP : Function.Injective P.mulVec) (v : N → ℝ) :
    dotProduct ((Matrix.amgCoarseCorrection Pᵀ A P * A) *ᵥ v)
        (A *ᵥ ((Matrix.amgCoarseCorrection Pᵀ A P * A) *ᵥ v)) ≤
      dotProduct v (A *ᵥ v) := by
  classical
  have hpy := Matrix.amgErrorPropagation_energy_pythagorean hA.isHermitian
    (Matrix.posDef_amgCoarseMatrix hA hP).isUnit v
  simp only [star_trivial, Matrix.conjTranspose_eq_transpose_of_trivial] at hpy
  rw [hpy]
  exact le_add_of_nonneg_left (psd_nonneg hA.posSemidef _)

private lemma amgCoarseCorrection_submatrix {N K K' : Type*} [Fintype N] [Fintype K] [Fintype K']
    [DecidableEq K] [DecidableEq K'] (e : K' ≃ K) (R_op : Matrix K N ℝ) (A : Matrix N N ℝ) :
    Matrix.amgCoarseCorrection (R_op.submatrix e id) A (R_op.submatrix e id)ᵀ =
      Matrix.amgCoarseCorrection R_op A R_opᵀ := by
  have hM : Matrix.amgCoarseMatrix (R_op.submatrix e id) A (R_op.submatrix e id)ᵀ =
      (Matrix.amgCoarseMatrix R_op A R_opᵀ).submatrix e e := by
    rw [Matrix.amgCoarseMatrix_def, Matrix.amgCoarseMatrix_def, Matrix.transpose_submatrix]
    calc R_op.submatrix e id * A * R_opᵀ.submatrix id e
        = R_op.submatrix e (Equiv.refl N) * A.submatrix id id *
            R_opᵀ.submatrix (Equiv.refl N) e := by
          change R_op.submatrix e id * A * R_opᵀ.submatrix id e =
            R_op.submatrix e id * A.submatrix id id * R_opᵀ.submatrix id e
          rw [Matrix.submatrix_id_id]
      _ = R_op.submatrix e (Equiv.refl N) * A.submatrix (Equiv.refl N) (Equiv.refl N) *
            R_opᵀ.submatrix (Equiv.refl N) e := rfl
      _ = (R_op * A).submatrix e (Equiv.refl N) * R_opᵀ.submatrix (Equiv.refl N) e := by
            rw [Matrix.submatrix_mul_equiv]
      _ = (R_op * A * R_opᵀ).submatrix e e := Matrix.submatrix_mul_equiv _ _ _ _ _
  rw [Matrix.amgCoarseCorrection_def, Matrix.amgCoarseCorrection_def, hM,
    Matrix.inv_submatrix_equiv, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]

private lemma submatrix_transpose_mulVec_injective {N K K' : Type*} [Fintype K] [Fintype K']
    (e : K' ≃ K) {R_op : Matrix K N ℝ} (hR : Function.Injective R_opᵀ.mulVec) :
    Function.Injective (R_op.submatrix e id)ᵀ.mulVec := by
  intro x y hxy
  rw [Matrix.transpose_submatrix] at hxy
  change R_opᵀ.submatrix id e *ᵥ x = R_opᵀ.submatrix id e *ᵥ y at hxy
  rw [Matrix.submatrix_mulVec_equiv, Matrix.submatrix_mulVec_equiv] at hxy
  have hcomp := hR hxy
  funext k
  simpa using congr_fun hcomp (e k)

end Helpers

/-! ### 1. Split Coarse Preconditioner and Two-Level Additive Schwarz Bridge -/

section AdditiveSchwarzDef

/-- Disjoint subspace index set for the two-level split additive Schwarz preconditioner:
coarse displacement (`Sum.inl ()`), coarse kernel (`Sum.inr (Sum.inl ())`), and local vertex
patches (`Sum.inr (Sum.inr i)`). -/
abbrev TwoLevelIdx (ι : Type*) := Unit ⊕ (Unit ⊕ ι)

universe u₁ u₂ u₃ u₄ in
/-- Disjoint local DOF index family lifting coarse displacement (`NU`), coarse kernel (`NZ`), and
vertex-patch DOFs (`Mi i`) into a uniform universe level `max u₁ u₂ u₄` for
`Matrix.additiveSchwarzMatrix`. -/
structure TwoLevelDof (NU : Type u₁) (NZ : Type u₂) {ι : Type u₃} (Mi : ι → Type u₄)
    (k : TwoLevelIdx ι) : Type (max u₁ u₂ u₄) where
  /-- Wrapped underlying DOF index in `NU`, `NZ`, or `Mi i`. -/
  val : match k with
    | Sum.inl () => ULift.{max u₁ u₂ u₄} NU
    | Sum.inr (Sum.inl ()) => ULift.{max u₁ u₂ u₄} NZ
    | Sum.inr (Sum.inr i) => ULift.{max u₁ u₂ u₄} (Mi i)

universe u₁ u₂ u₃ u₄ in
/-- Equivalence identifying the coarse-displacement branch of `TwoLevelDof` with `NU`. -/
def TwoLevelDof.toDispEquiv {NU : Type u₁} {NZ : Type u₂} {ι : Type u₃} {Mi : ι → Type u₄} :
    TwoLevelDof NU NZ Mi (Sum.inl ()) ≃ NU where
  toFun x := x.val.down
  invFun x := ⟨ULift.up x⟩
  left_inv x := by cases x; rfl
  right_inv _ := rfl

universe u₁ u₂ u₃ u₄ in
/-- Equivalence identifying the coarse-kernel branch of `TwoLevelDof` with `NZ`. -/
def TwoLevelDof.toKernelEquiv {NU : Type u₁} {NZ : Type u₂} {ι : Type u₃} {Mi : ι → Type u₄} :
    TwoLevelDof NU NZ Mi (Sum.inr (Sum.inl ())) ≃ NZ where
  toFun x := x.val.down
  invFun x := ⟨ULift.up x⟩
  left_inv x := by cases x; rfl
  right_inv _ := rfl

universe u₁ u₂ u₃ u₄ in
/-- Equivalence identifying the patch branch `i` of `TwoLevelDof` with `Mi i`. -/
def TwoLevelDof.toPatchEquiv {NU : Type u₁} {NZ : Type u₂} {ι : Type u₃} {Mi : ι → Type u₄}
    (i : ι) : TwoLevelDof NU NZ Mi (Sum.inr (Sum.inr i)) ≃ Mi i where
  toFun x := x.val.down
  invFun x := ⟨ULift.up x⟩
  left_inv x := by cases x; rfl
  right_inv _ := rfl

universe u₁ u₂ u₃ u₄ in
instance instDecidableEqTwoLevelDof {NU : Type u₁} {NZ : Type u₂} {ι : Type u₃}
    {Mi : ι → Type u₄} [DecidableEq NU] [DecidableEq NZ] [∀ i, DecidableEq (Mi i)]
    (k : TwoLevelIdx ι) : DecidableEq (TwoLevelDof NU NZ Mi k) :=
  match k with
  | Sum.inl () => TwoLevelDof.toDispEquiv.decidableEq
  | Sum.inr (Sum.inl ()) => TwoLevelDof.toKernelEquiv.decidableEq
  | Sum.inr (Sum.inr i) => (TwoLevelDof.toPatchEquiv i).decidableEq

universe u₁ u₂ u₃ u₄ in
instance instFintypeTwoLevelDof {NU : Type u₁} {NZ : Type u₂} {ι : Type u₃} {Mi : ι → Type u₄}
    [Fintype NU] [Fintype NZ] [∀ i, Fintype (Mi i)]
    (k : TwoLevelIdx ι) : Fintype (TwoLevelDof NU NZ Mi k) :=
  match k with
  | Sum.inl () => Fintype.ofEquiv NU TwoLevelDof.toDispEquiv.symm
  | Sum.inr (Sum.inl ()) => Fintype.ofEquiv NZ TwoLevelDof.toKernelEquiv.symm
  | Sum.inr (Sum.inr i) => Fintype.ofEquiv (Mi i) (TwoLevelDof.toPatchEquiv i).symm

universe u₁ u₂ u₃ u₄ in
/-- Unified subspace restriction operator family packaging `PUᵀ`, `PZᵀ`, and `R i` over
`TwoLevelIdx ι` and `TwoLevelDof NU NZ Mi`. -/
def twoLevelSchwarzRestrict {N : Type*} {NU : Type u₁} {NZ : Type u₂} {ι : Type u₃}
    {Mi : ι → Type u₄} (PU : Matrix N NU ℝ) (PZ : Matrix N NZ ℝ)
    (R : ∀ i : ι, Matrix (Mi i) N ℝ) :
    ∀ k : TwoLevelIdx ι, Matrix (TwoLevelDof NU NZ Mi k) N ℝ
  | Sum.inl () => PUᵀ.submatrix TwoLevelDof.toDispEquiv id
  | Sum.inr (Sum.inl ()) => PZᵀ.submatrix TwoLevelDof.toKernelEquiv id
  | Sum.inr (Sum.inr i) => (R i).submatrix (TwoLevelDof.toPatchEquiv i) id

universe u₁ u₂ u₃ u₄ in
/-- Definitional expansion of `twoLevelSchwarzRestrict`. -/
theorem twoLevelSchwarzRestrict_def {N : Type*} {NU : Type u₁} {NZ : Type u₂} {ι : Type u₃}
    {Mi : ι → Type u₄} (PU : Matrix N NU ℝ) (PZ : Matrix N NZ ℝ)
    (R : ∀ i : ι, Matrix (Mi i) N ℝ) (k : TwoLevelIdx ι) :
    twoLevelSchwarzRestrict PU PZ R k =
      match k with
      | Sum.inl () => PUᵀ.submatrix TwoLevelDof.toDispEquiv id
      | Sum.inr (Sum.inl ()) => PZᵀ.submatrix TwoLevelDof.toKernelEquiv id
      | Sum.inr (Sum.inr i) => (R i).submatrix (TwoLevelDof.toPatchEquiv i) id := by
  cases k with
  | inl u => cases u; rfl
  | inr k => cases k with
    | inl u => cases u; rfl
    | inr i => rfl

private lemma twoLevelIdx_sum {ι α : Type*} [Fintype ι] [AddCommMonoid α]
    (f : TwoLevelIdx ι → α) :
    ∑ k, f k = f (Sum.inl ()) + f (Sum.inr (Sum.inl ())) + ∑ i, f (Sum.inr (Sum.inr i)) := by
  rw [Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit), Fintype.sum_sum_type,
    Fintype.sum_unique (ι := Unit), add_assoc]

private lemma twoLevelSchwarzRestrict_transpose_mulVec_injective {N NU NZ ι : Type*}
    {Mi : ι → Type*} [Fintype NU] [Fintype NZ] [∀ i, Fintype (Mi i)]
    {PU : Matrix N NU ℝ} (hPU : Function.Injective PU.mulVec)
    {PZ : Matrix N NZ ℝ} (hPZ : Function.Injective PZ.mulVec)
    {R : ∀ i : ι, Matrix (Mi i) N ℝ} (hR : ∀ i, Function.Injective (R i)ᵀ.mulVec) :
    ∀ k : TwoLevelIdx ι, Function.Injective (twoLevelSchwarzRestrict PU PZ R k)ᵀ.mulVec
  | Sum.inl () =>
      submatrix_transpose_mulVec_injective TwoLevelDof.toDispEquiv
        (by simpa only [Matrix.transpose_transpose] using hPU)
  | Sum.inr (Sum.inl ()) =>
      submatrix_transpose_mulVec_injective TwoLevelDof.toKernelEquiv
        (by simpa only [Matrix.transpose_transpose] using hPZ)
  | Sum.inr (Sum.inr i) =>
      submatrix_transpose_mulVec_injective (TwoLevelDof.toPatchEquiv i) (hR i)

variable {N NU NZ ι : Type*} {Mi : ι → Type*}
  [Fintype N] [Fintype NU] [DecidableEq NU] [Fintype NZ] [DecidableEq NZ]
  [Fintype ι] [∀ i, Fintype (Mi i)] [∀ i, DecidableEq (Mi i)]

/-- The split coarse preconditioner `B_H = P_U A_U⁻¹ P_Uᵀ + P_Z A_Z⁻¹ P_Zᵀ` expressed via
`Matrix.amgCoarseCorrection`. -/
noncomputable def splitCoarsePrecond (A : Matrix N N ℝ) (PU : Matrix N NU ℝ)
    (PZ : Matrix N NZ ℝ) : Matrix N N ℝ :=
  Matrix.amgCoarseCorrection PUᵀ A PU + Matrix.amgCoarseCorrection PZᵀ A PZ

/-- Definitional expansion of `splitCoarsePrecond`. -/
theorem splitCoarsePrecond_def (A : Matrix N N ℝ) (PU : Matrix N NU ℝ) (PZ : Matrix N NZ ℝ) :
    splitCoarsePrecond A PU PZ =
      Matrix.amgCoarseCorrection PUᵀ A PU + Matrix.amgCoarseCorrection PZᵀ A PZ := rfl

/-- Symmetry of `splitCoarsePrecond A PU PZ` whenever `A` is symmetric. -/
theorem isSymm_splitCoarsePrecond {A : Matrix N N ℝ} (hA : A.IsSymm) (PU : Matrix N NU ℝ)
    (PZ : Matrix N NZ ℝ) : (splitCoarsePrecond A PU PZ).IsSymm := by
  rw [Matrix.IsSymm, splitCoarsePrecond_def, Matrix.transpose_add]
  have hU : (Matrix.amgCoarseCorrection PUᵀ A PU)ᵀ = Matrix.amgCoarseCorrection PUᵀ A PU := by
    simpa only [Matrix.transpose_transpose] using (isSymm_amgCoarseCorrection hA PUᵀ).eq
  have hZ : (Matrix.amgCoarseCorrection PZᵀ A PZ)ᵀ = Matrix.amgCoarseCorrection PZᵀ A PZ := by
    simpa only [Matrix.transpose_transpose] using (isSymm_amgCoarseCorrection hA PZᵀ).eq
  rw [hU, hZ]

/-- Action of `splitCoarsePrecond A PU PZ * A` as the sum of coarse Galerkin projections. -/
theorem splitCoarsePrecond_mul_eq (A : Matrix N N ℝ) (PU : Matrix N NU ℝ) (PZ : Matrix N NZ ℝ) :
    splitCoarsePrecond A PU PZ * A =
      Matrix.amgCoarseCorrection PUᵀ A PU * A + Matrix.amgCoarseCorrection PZᵀ A PZ * A := by
  rw [splitCoarsePrecond_def, Matrix.add_mul]

/-- Identification of `Matrix.additiveSchwarzPrecondInv` over `twoLevelSchwarzRestrict PU PZ R`
with `splitCoarsePrecond A PU PZ + ∑ i, Matrix.amgCoarseCorrection (R i) A (R i)ᵀ`. -/
theorem twoLevelSchwarzPrecondInv_eq (A : Matrix N N ℝ) (PU : Matrix N NU ℝ)
    (PZ : Matrix N NZ ℝ) (R : ∀ i : ι, Matrix (Mi i) N ℝ) :
    let Rt := twoLevelSchwarzRestrict PU PZ R
    Matrix.additiveSchwarzPrecondInv Rt (fun k ↦ Matrix.amgCoarseMatrix (Rt k) A (Rt k)ᵀ) =
      splitCoarsePrecond A PU PZ + ∑ i, Matrix.amgCoarseCorrection (R i) A (R i)ᵀ := by
  intro Rt
  rw [Matrix.additiveSchwarzPrecondInv_galerkin_eq_sum_amgCoarseCorrection, twoLevelIdx_sum]
  have hU : Matrix.amgCoarseCorrection (Rt (Sum.inl ())) A (Rt (Sum.inl ()))ᵀ =
      Matrix.amgCoarseCorrection PUᵀ A PU := by
    dsimp only [Rt, twoLevelSchwarzRestrict]
    simpa only [Matrix.transpose_transpose] using
      amgCoarseCorrection_submatrix TwoLevelDof.toDispEquiv PUᵀ A
  have hZ : Matrix.amgCoarseCorrection (Rt (Sum.inr (Sum.inl ()))) A
        (Rt (Sum.inr (Sum.inl ())))ᵀ =
      Matrix.amgCoarseCorrection PZᵀ A PZ := by
    dsimp only [Rt, twoLevelSchwarzRestrict]
    simpa only [Matrix.transpose_transpose] using
      amgCoarseCorrection_submatrix TwoLevelDof.toKernelEquiv PZᵀ A
  have hR' : ∀ i : ι, Matrix.amgCoarseCorrection (Rt (Sum.inr (Sum.inr i))) A
        (Rt (Sum.inr (Sum.inr i)))ᵀ =
      Matrix.amgCoarseCorrection (R i) A (R i)ᵀ := fun i ↦
    amgCoarseCorrection_submatrix (TwoLevelDof.toPatchEquiv i) (R i) A
  rw [hU, hZ, Finset.sum_congr rfl fun i _ ↦ hR' i, splitCoarsePrecond_def]

/-- Expansion of `Matrix.additiveSchwarzMatrix` over `twoLevelSchwarzRestrict PU PZ R` into
coarse and patch Galerkin projections. -/
theorem twoLevelSchwarzMatrix_eq (A : Matrix N N ℝ) (PU : Matrix N NU ℝ)
    (PZ : Matrix N NZ ℝ) (R : ∀ i : ι, Matrix (Mi i) N ℝ) :
    let Rt := twoLevelSchwarzRestrict PU PZ R
    Matrix.additiveSchwarzMatrix Rt (fun k ↦ Matrix.amgCoarseMatrix (Rt k) A (Rt k)ᵀ) A =
      Matrix.amgCoarseCorrection PUᵀ A PU * A + Matrix.amgCoarseCorrection PZᵀ A PZ * A +
        ∑ i, Matrix.amgCoarseCorrection (R i) A (R i)ᵀ * A := by
  intro Rt
  rw [Matrix.additiveSchwarzMatrix_def, twoLevelSchwarzPrecondInv_eq, Matrix.add_mul,
    splitCoarsePrecond_mul_eq, Finset.sum_mul]

/-- Energy identity `(v, A P_AS v) = ‖P_U v‖_A² + ‖P_Z v‖_A² + ∑ i, ‖P_i v‖_A²` for the
two-level `Matrix.additiveSchwarzMatrix`. -/
theorem dotProduct_mulVec_twoLevelSchwarzMatrix {A : Matrix N N ℝ} (hA : A.PosDef)
    {PU : Matrix N NU ℝ} (hPU : Function.Injective PU.mulVec)
    {PZ : Matrix N NZ ℝ} (hPZ : Function.Injective PZ.mulVec)
    {R : ∀ i : ι, Matrix (Mi i) N ℝ} (hR : ∀ i, Function.Injective (R i)ᵀ.mulVec) (v : N → ℝ) :
    let Rt := twoLevelSchwarzRestrict PU PZ R
    let P_AS := Matrix.additiveSchwarzMatrix Rt (fun k ↦ Matrix.amgCoarseMatrix (Rt k) A (Rt k)ᵀ) A
    dotProduct v (A *ᵥ (P_AS *ᵥ v)) =
      dotProduct ((Matrix.amgCoarseCorrection PUᵀ A PU * A) *ᵥ v)
          (A *ᵥ ((Matrix.amgCoarseCorrection PUᵀ A PU * A) *ᵥ v)) +
        dotProduct ((Matrix.amgCoarseCorrection PZᵀ A PZ * A) *ᵥ v)
          (A *ᵥ ((Matrix.amgCoarseCorrection PZᵀ A PZ * A) *ᵥ v)) +
        ∑ i, dotProduct ((Matrix.amgCoarseCorrection (R i) A (R i)ᵀ * A) *ᵥ v)
          (A *ᵥ ((Matrix.amgCoarseCorrection (R i) A (R i)ᵀ * A) *ᵥ v)) := by
  intro Rt P_AS
  have hPU' : Function.Injective PUᵀᵀ.mulVec := by simpa only [Matrix.transpose_transpose] using hPU
  have hPZ' : Function.Injective PZᵀᵀ.mulVec := by simpa only [Matrix.transpose_transpose] using hPZ
  dsimp only [P_AS]
  rw [twoLevelSchwarzMatrix_eq, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.sum_mulVec,
    Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_sum, dotProduct_add, dotProduct_add,
    dotProduct_sum,
    show Matrix.amgCoarseCorrection PUᵀ A PU = Matrix.amgCoarseCorrection PUᵀ A PUᵀᵀ by
      rw [Matrix.transpose_transpose],
    show Matrix.amgCoarseCorrection PZᵀ A PZ = Matrix.amgCoarseCorrection PZᵀ A PZᵀᵀ by
      rw [Matrix.transpose_transpose],
    dotProduct_amgCoarseCorrection_mul_self hA hPU' v,
    dotProduct_amgCoarseCorrection_mul_self hA hPZ' v]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ dotProduct_amgCoarseCorrection_mul_self hA (hR i) v

/-- **Two-level Lions' Lemma lower bound** via
`Matrix.inv_sq_mul_dotProduct_le_additiveSchwarzMatrix`: if `v` admits a decomposition
`v = PU *ᵥ wU + PZ *ᵥ wZ + ∑ i, (R i)ᵀ *ᵥ wi i` with component `A`-energies `≤ C₀ * ‖v‖_A²`
(`C₀ > 0`), then `C₀⁻¹ * ‖v‖_A² ≤ (v, A * P_AS *ᵥ v)`. -/
theorem twoLevelSchwarzMatrix_lower_of_decomp {A : Matrix N N ℝ} (hA : A.PosDef)
    {PU : Matrix N NU ℝ} (hPU : Function.Injective PU.mulVec)
    {PZ : Matrix N NZ ℝ} (hPZ : Function.Injective PZ.mulVec)
    {R : ∀ i : ι, Matrix (Mi i) N ℝ} (hR : ∀ i, Function.Injective (R i)ᵀ.mulVec)
    {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hstab : ∀ v : N → ℝ, ∃ (wU : NU → ℝ) (wZ : NZ → ℝ) (wi : ∀ i, Mi i → ℝ),
      v = PU *ᵥ wU + PZ *ᵥ wZ + ∑ i, (R i)ᵀ *ᵥ wi i ∧
        dotProduct (PU *ᵥ wU) (A *ᵥ (PU *ᵥ wU)) +
          dotProduct (PZ *ᵥ wZ) (A *ᵥ (PZ *ᵥ wZ)) +
          ∑ i, dotProduct ((R i)ᵀ *ᵥ wi i) (A *ᵥ ((R i)ᵀ *ᵥ wi i)) ≤
          C₀ * dotProduct v (A *ᵥ v))
    (v : N → ℝ) :
    let Rt := twoLevelSchwarzRestrict PU PZ R
    C₀⁻¹ * dotProduct v (A *ᵥ v) ≤
      dotProduct v (A *ᵥ (Matrix.additiveSchwarzMatrix Rt
        (fun k ↦ Matrix.amgCoarseMatrix (Rt k) A (Rt k)ᵀ) A *ᵥ v)) := by
  intro Rt
  let Btilde := fun k ↦ Matrix.amgCoarseMatrix (Rt k) A (Rt k)ᵀ
  have hR_inj := twoLevelSchwarzRestrict_transpose_mulVec_injective hPU hPZ hR
  have hBtilde : ∀ k, (Btilde k).PosDef := fun k ↦ by
    dsimp only [Btilde]; rw [Matrix.amgCoarseMatrix_def]
    exact Matrix.posDef_galerkinLocalMatrix hA (hR_inj k)
  have hstab' : ∀ x : N → ℝ, ∃ x_i : ∀ k : TwoLevelIdx ι, TwoLevelDof NU NZ Mi k → ℝ,
      x = ∑ k, (Rt k)ᵀ *ᵥ x_i k ∧
        ∑ k, dotProduct (x_i k) (Btilde k *ᵥ x_i k) ≤ (Real.sqrt C₀) ^ 2 * dotProduct x (A *ᵥ x) :=
    fun x ↦ by
      obtain ⟨wU, wZ, wi, hdec, hst⟩ := hstab x
      let x_i : ∀ k : TwoLevelIdx ι, TwoLevelDof NU NZ Mi k → ℝ
        | Sum.inl () => wU ∘ TwoLevelDof.toDispEquiv
        | Sum.inr (Sum.inl ()) => wZ ∘ TwoLevelDof.toKernelEquiv
        | Sum.inr (Sum.inr i) => wi i ∘ TwoLevelDof.toPatchEquiv i
      have hxU : (Rt (Sum.inl ()))ᵀ *ᵥ x_i (Sum.inl ()) = PU *ᵥ wU := by
        dsimp only [x_i, Rt, twoLevelSchwarzRestrict]
        rw [Matrix.transpose_submatrix, Matrix.transpose_transpose, Matrix.submatrix_mulVec_equiv]
        rfl
      have hxZ : (Rt (Sum.inr (Sum.inl ())))ᵀ *ᵥ x_i (Sum.inr (Sum.inl ())) = PZ *ᵥ wZ := by
        dsimp only [x_i, Rt, twoLevelSchwarzRestrict]
        rw [Matrix.transpose_submatrix, Matrix.transpose_transpose, Matrix.submatrix_mulVec_equiv]
        rfl
      have hxR : ∀ i : ι, (Rt (Sum.inr (Sum.inr i)))ᵀ *ᵥ x_i (Sum.inr (Sum.inr i)) =
          (R i)ᵀ *ᵥ wi i := fun i ↦ by
        dsimp only [x_i, Rt, twoLevelSchwarzRestrict]
        rw [Matrix.transpose_submatrix, Matrix.submatrix_mulVec_equiv]
        rfl
      refine ⟨x_i, ?_, ?_⟩
      · rw [twoLevelIdx_sum, hxU, hxZ, Finset.sum_congr rfl fun i _ ↦ hxR i]
        exact hdec
      · have he : ∀ k, dotProduct (x_i k) (Btilde k *ᵥ x_i k) =
            dotProduct ((Rt k)ᵀ *ᵥ x_i k) (A *ᵥ ((Rt k)ᵀ *ᵥ x_i k)) := fun k ↦ by
          dsimp only [Btilde]
          rw [Matrix.amgCoarseMatrix_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            dotProduct_mulVec_left, Matrix.transpose_transpose]
        simp_rw [he, twoLevelIdx_sum, hxU, hxZ, hxR]
        rw [Real.sq_sqrt hC₀.le]
        exact hst
  have hlow := Matrix.inv_sq_mul_dotProduct_le_additiveSchwarzMatrix hA hBtilde
    (Real.sqrt_pos.mpr hC₀) hstab' v
  rwa [inv_pow, Real.sq_sqrt hC₀.le, ← Matrix.mulVec_mulVec] at hlow

end AdditiveSchwarzDef

/-! ### 2. Colorwise Overlap Upper Bound -/

section ColorOverlap

variable {N ι α : Type*} {Mi : ι → Type*} [Fintype N] [Fintype ι] [Fintype α]
  [∀ i, Fintype (Mi i)] [∀ i, DecidableEq (Mi i)]

/-- The sum of local Galerkin projections belonging to color class `j`:
`H_j = ∑_{color i = j} Matrix.amgCoarseCorrection (R i) A (R i)ᵀ * A`. -/
noncomputable def colorOp (A : Matrix N N ℝ) (R : ∀ i : ι, Matrix (Mi i) N ℝ)
    {Nc : ℕ} (color : ι → Fin Nc) (j : Fin Nc) : Matrix N N ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i ↦ color i = j),
    Matrix.amgCoarseCorrection (R i) A (R i)ᵀ * A

/-- Definitional expansion of `colorOp`. -/
theorem colorOp_def (A : Matrix N N ℝ) (R : ∀ i : ι, Matrix (Mi i) N ℝ)
    {Nc : ℕ} (color : ι → Fin Nc) (j : Fin Nc) :
    colorOp A R color j =
      ∑ i ∈ Finset.univ.filter (fun i ↦ color i = j),
        Matrix.amgCoarseCorrection (R i) A (R i)ᵀ * A := rfl

/-- `A`-self-adjointness of each color operator `colorOp A R color j` whenever `A` is symmetric. -/
theorem mul_colorOp_eq_transpose_mul {A : Matrix N N ℝ} (hA : A.IsSymm)
    (R : ∀ i : ι, Matrix (Mi i) N ℝ) {Nc : ℕ} (color : ι → Fin Nc) (j : Fin Nc) :
    A * colorOp A R color j = (colorOp A R color j)ᵀ * A := by
  rw [colorOp_def, Matrix.mul_sum, Matrix.transpose_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ mul_amgCoarseCorrection_mul_eq_transpose hA (R i)

/-- Bilinear `A`-self-adjointness of `colorOp A R color j`. -/
theorem dotProduct_mulVec_colorOp_comm {A : Matrix N N ℝ} (hA : A.IsSymm)
    (R : ∀ i : ι, Matrix (Mi i) N ℝ) {Nc : ℕ} (color : ι → Fin Nc) (j : Fin Nc) (u v : N → ℝ) :
    dotProduct u (A *ᵥ (colorOp A R color j *ᵥ v)) =
      dotProduct (colorOp A R color j *ᵥ u) (A *ᵥ v) := by
  rw [dotProduct_mulVec_left, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    mul_colorOp_eq_transpose_mul hA R color j]

/-- Quadratic energy expansion `(v, A H_j v) = ∑_{color i = j} ‖P_i v‖_A²`. -/
theorem dotProduct_mulVec_colorOp_eq_sum {A : Matrix N N ℝ} (hA : A.PosDef)
    {R : ∀ i : ι, Matrix (Mi i) N ℝ} (hR : ∀ i, Function.Injective (R i)ᵀ.mulVec)
    {Nc : ℕ} (color : ι → Fin Nc) (j : Fin Nc) (v : N → ℝ) :
    dotProduct v (A *ᵥ (colorOp A R color j *ᵥ v)) =
      ∑ i ∈ Finset.univ.filter (fun i ↦ color i = j),
        dotProduct ((Matrix.amgCoarseCorrection (R i) A (R i)ᵀ * A) *ᵥ v)
          (A *ᵥ ((Matrix.amgCoarseCorrection (R i) A (R i)ᵀ * A) *ᵥ v)) := by
  rw [colorOp_def, Matrix.sum_mulVec, Matrix.mulVec_sum, dotProduct_sum]
  exact Finset.sum_congr rfl fun i _ ↦ dotProduct_amgCoarseCorrection_mul_self hA (hR i) v

omit [Fintype ι] in
private lemma patch_energy_le_nbr {A : Matrix N N ℝ} (hA : A.PosDef)
    {A_loc : α → Matrix N N ℝ} (hA_sum : A = ∑ a : α, A_loc a)
    (hA_loc_psd : ∀ a, (A_loc a).PosSemidef)
    {R : ∀ i : ι, Matrix (Mi i) N ℝ} (hR : ∀ i, Function.Injective (R i)ᵀ.mulVec)
    (inNbr : ι → α → Prop) [∀ i a, Decidable (inNbr i a)]
    (hsupp : ∀ i a, ¬ inNbr i a → A_loc a * (R i)ᵀ = 0) (u : N → ℝ) (i : ι) :
    dotProduct ((Matrix.amgCoarseCorrection (R i) A (R i)ᵀ * A) *ᵥ u)
        (A *ᵥ ((Matrix.amgCoarseCorrection (R i) A (R i)ᵀ * A) *ᵥ u)) ≤
      ∑ a ∈ Finset.univ.filter (fun a ↦ inNbr i a), dotProduct u (A_loc a *ᵥ u) := by
  classical
  set w := (Matrix.amgCoarseCorrection (R i) A (R i)ᵀ * A) *ᵥ u
  obtain ⟨u_loc, hu⟩ : ∃ u_loc : Mi i → ℝ, w = (R i)ᵀ *ᵥ u_loc :=
    ⟨(Matrix.amgCoarseMatrix (R i) A (R i)ᵀ)⁻¹ *ᵥ (R i *ᵥ (A *ᵥ u)), by
      simp only [w, Matrix.amgCoarseCorrection_def, Matrix.mulVec_mulVec, Matrix.mul_assoc]⟩
  have hvw : dotProduct w (A *ᵥ w) =
      ∑ a ∈ Finset.univ.filter (fun a ↦ inNbr i a), dotProduct u (A_loc a *ᵥ w) := by
    rw [← dotProduct_amgCoarseCorrection_mul_self hA (hR i) u]
    change dotProduct u (A *ᵥ w) = _
    rw [hA_sum, Matrix.sum_mulVec, dotProduct_sum, ← Finset.sum_filter_add_sum_filter_not
      (Finset.univ : Finset α) (fun a ↦ inNbr i a)]
    have hzero : ∑ a ∈ Finset.univ.filter (fun a ↦ ¬ inNbr i a), dotProduct u (A_loc a *ᵥ w) =
        0 := Finset.sum_eq_zero fun a ha ↦ by
      rw [hu, Matrix.mulVec_mulVec, hsupp i a (Finset.mem_filter.mp ha).2,
        Matrix.zero_mulVec, dotProduct_zero]
    rw [hzero, add_zero]
  have habs : |dotProduct w (A *ᵥ w)| ≤
      ∑ a ∈ Finset.univ.filter (fun a ↦ inNbr i a),
        Real.sqrt (dotProduct u (A_loc a *ᵥ u)) *
          Real.sqrt (dotProduct w (A_loc a *ᵥ w)) := by
    rw [hvw]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦
      bilin_abs_le_sqrt_mul_sqrt (hA_loc_psd a) u w)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.filter (fun a ↦ inNbr i a))
    (fun a ↦ Real.sqrt (dotProduct u (A_loc a *ᵥ u)))
    (fun a ↦ Real.sqrt (dotProduct w (A_loc a *ᵥ w)))
  have hsq1 : ∑ a ∈ Finset.univ.filter (fun a ↦ inNbr i a),
      (Real.sqrt (dotProduct u (A_loc a *ᵥ u))) ^ 2 =
      ∑ a ∈ Finset.univ.filter (fun a ↦ inNbr i a), dotProduct u (A_loc a *ᵥ u) :=
    Finset.sum_congr rfl fun a _ ↦ Real.sq_sqrt (psd_nonneg (hA_loc_psd a) u)
  have hsq2 : ∑ a ∈ Finset.univ.filter (fun a ↦ inNbr i a),
      (Real.sqrt (dotProduct w (A_loc a *ᵥ w))) ^ 2 ≤ dotProduct w (A *ᵥ w) := by
    calc ∑ a ∈ Finset.univ.filter (fun a ↦ inNbr i a),
            (Real.sqrt (dotProduct w (A_loc a *ᵥ w))) ^ 2
        = ∑ a ∈ Finset.univ.filter (fun a ↦ inNbr i a), dotProduct w (A_loc a *ᵥ w) :=
          Finset.sum_congr rfl fun a _ ↦ Real.sq_sqrt (psd_nonneg (hA_loc_psd a) w)
      _ ≤ ∑ a : α, dotProduct w (A_loc a *ᵥ w) :=
          Finset.sum_le_univ_sum_of_nonneg fun a ↦ psd_nonneg (hA_loc_psd a) w
      _ = dotProduct w (A *ᵥ w) := by rw [hA_sum, Matrix.sum_mulVec, dotProduct_sum]
  have hnbr_nn : 0 ≤ ∑ a ∈ Finset.univ.filter (fun a ↦ inNbr i a), dotProduct u (A_loc a *ᵥ u) :=
    Finset.sum_nonneg fun a _ ↦ psd_nonneg (hA_loc_psd a) u
  have hpow : (dotProduct w (A *ᵥ w)) ^ 2 ≤
      (∑ a ∈ Finset.univ.filter (fun a ↦ inNbr i a), dotProduct u (A_loc a *ᵥ u)) *
        dotProduct w (A *ᵥ w) := by
    have h1 := (sq_abs (dotProduct w (A *ᵥ w))).symm ▸ pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [hsq1] at hcs
    exact h1.trans (hcs.trans (mul_le_mul_of_nonneg_left hsq2 hnbr_nn))
  by_cases h0 : dotProduct w (A *ᵥ w) = 0
  · rw [h0]; exact hnbr_nn
  · have hpos : 0 < dotProduct w (A *ᵥ w) :=
      lt_of_le_of_ne (psd_nonneg hA.posSemidef w) (Ne.symm h0)
    nlinarith

/-- **Colorwise overlap upper bound**: if `A = ∑ a, A_loc a` with PSD local matrices vanishing off
neighborhoods `inNbr i` of overlap multiplicity `≤ C_col` per color, then
`0 ≤ (v, A H_j v) ≤ C_col * ‖v‖_A²` and `‖H_j v‖_A² ≤ C_col * (v, A H_j v)`. -/
theorem colorOp_energy_bounds {A : Matrix N N ℝ} (hA : A.PosDef)
    {A_loc : α → Matrix N N ℝ} (hA_sum : A = ∑ a : α, A_loc a)
    (hA_loc_psd : ∀ a, (A_loc a).PosSemidef)
    {R : ∀ i : ι, Matrix (Mi i) N ℝ} (hR : ∀ i, Function.Injective (R i)ᵀ.mulVec)
    {Nc : ℕ} (color : ι → Fin Nc) (inNbr : ι → α → Prop)
    (hsupp : ∀ i a, ¬ inNbr i a → A_loc a * (R i)ᵀ = 0)
    {C_col : ℝ} (hcol : ∀ j a, ((Nat.card { i : ι // color i = j ∧ inNbr i a } : ℕ) : ℝ) ≤ C_col)
    (j : Fin Nc) (v : N → ℝ) :
    (0 ≤ dotProduct v (A *ᵥ (colorOp A R color j *ᵥ v)) ∧
      dotProduct v (A *ᵥ (colorOp A R color j *ᵥ v)) ≤ C_col * dotProduct v (A *ᵥ v)) ∧
      dotProduct (colorOp A R color j *ᵥ v) (A *ᵥ (colorOp A R color j *ᵥ v)) ≤
        C_col * dotProduct v (A *ᵥ (colorOp A R color j *ᵥ v)) := by
  classical
  have hupper_all : ∀ u : N → ℝ,
      0 ≤ dotProduct u (A *ᵥ (colorOp A R color j *ᵥ u)) ∧
        dotProduct u (A *ᵥ (colorOp A R color j *ᵥ u)) ≤ C_col * dotProduct u (A *ᵥ u) := fun u ↦ by
    rw [dotProduct_mulVec_colorOp_eq_sum hA hR color j u]
    refine ⟨Finset.sum_nonneg fun i _ ↦ psd_nonneg hA.posSemidef _, ?_⟩
    calc ∑ i ∈ Finset.univ.filter (fun i ↦ color i = j),
            dotProduct ((Matrix.amgCoarseCorrection (R i) A (R i)ᵀ * A) *ᵥ u)
              (A *ᵥ ((Matrix.amgCoarseCorrection (R i) A (R i)ᵀ * A) *ᵥ u))
        ≤ ∑ i ∈ Finset.univ.filter (fun i ↦ color i = j),
            ∑ a ∈ Finset.univ.filter (fun a ↦ inNbr i a), dotProduct u (A_loc a *ᵥ u) :=
          Finset.sum_le_sum fun i _ ↦
            patch_energy_le_nbr hA hA_sum hA_loc_psd hR inNbr hsupp u i
      _ = ∑ i ∈ Finset.univ.filter (fun i ↦ color i = j),
            ∑ a : α, if inNbr i a then dotProduct u (A_loc a *ᵥ u) else 0 :=
          Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.sum_filter]
      _ = ∑ a : α, ∑ i ∈ Finset.univ.filter (fun i ↦ color i = j),
            if inNbr i a then dotProduct u (A_loc a *ᵥ u) else 0 := Finset.sum_comm
      _ = ∑ a : α, ((Nat.card { i : ι // color i = j ∧ inNbr i a } : ℕ) : ℝ) *
            dotProduct u (A_loc a *ᵥ u) := Finset.sum_congr rfl fun a _ ↦ by
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.sum_filter,
            Finset.sum_const, nsmul_eq_mul]
          congr 1; exact congr_arg (fun s : Finset ι ↦ (s.card : ℝ)) (by
            ext i; simp [Finset.mem_filter])
      _ ≤ ∑ a : α, C_col * dotProduct u (A_loc a *ᵥ u) :=
          Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_right (hcol j a)
            (psd_nonneg (hA_loc_psd a) u)
      _ = C_col * dotProduct u (A *ᵥ u) := by
          rw [← Finset.mul_sum, hA_sum, Matrix.sum_mulVec, dotProduct_sum]
  have hHj_psd : (A * colorOp A R color j).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_iff_isSymm.mpr ?_)
      fun u ↦ ?_
    · rw [Matrix.IsSymm, Matrix.transpose_mul, hA.isHermitian.isSymm.eq,
        ← mul_colorOp_eq_transpose_mul hA.isHermitian.isSymm R color j]
    · rw [star_trivial, ← Matrix.mulVec_mulVec]; exact (hupper_all u).1
  refine ⟨hupper_all v, ?_⟩
  set w := colorOp A R color j *ᵥ v
  have hcs := bilin_cauchy_schwarz_sq hHj_psd v w
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hcs
  have hvw_eq : dotProduct v (A *ᵥ (colorOp A R color j *ᵥ w)) = dotProduct w (A *ᵥ w) :=
    dotProduct_mulVec_colorOp_comm hA.isHermitian.isSymm R color j v w
  rw [hvw_eq] at hcs
  by_cases hw0 : dotProduct w (A *ᵥ w) = 0
  · rw [hw0]
    by_cases hα : Nonempty α
    · obtain ⟨a₀⟩ := hα
      exact mul_nonneg (le_trans (Nat.cast_nonneg _) (hcol j a₀)) (hupper_all v).1
    · have hA0 : A = 0 := by rw [hA_sum]; exact Finset.sum_eq_zero fun a _ ↦ (hα ⟨a⟩).elim
      simp [hA0]
  · have hwpos : 0 < dotProduct w (A *ᵥ w) :=
      lt_of_le_of_ne (psd_nonneg hA.posSemidef w) (Ne.symm hw0)
    have hle := hcs.trans (mul_le_mul_of_nonneg_left (hupper_all w).2 (hupper_all v).1)
    nlinarith

/-- **Additive Schwarz upper bound** on `Matrix.additiveSchwarzMatrix` under colorwise bounded
overlap `≤ C_col`: `(v, A P_AS v) ≤ (2 + Nc * C_col) * ‖v‖_A²`. -/
theorem twoLevelSchwarzMatrix_energy_le {NU NZ : Type*} [Fintype NU] [DecidableEq NU]
    [Fintype NZ] [DecidableEq NZ] {A : Matrix N N ℝ} (hA : A.PosDef)
    {PU : Matrix N NU ℝ} (hPU : Function.Injective PU.mulVec)
    {PZ : Matrix N NZ ℝ} (hPZ : Function.Injective PZ.mulVec)
    {R : ∀ i : ι, Matrix (Mi i) N ℝ} (hR : ∀ i, Function.Injective (R i)ᵀ.mulVec)
    {A_loc : α → Matrix N N ℝ} (hA_sum : A = ∑ a : α, A_loc a)
    (hA_loc_psd : ∀ a, (A_loc a).PosSemidef)
    {Nc : ℕ} (color : ι → Fin Nc) (inNbr : ι → α → Prop)
    (hsupp : ∀ i a, ¬ inNbr i a → A_loc a * (R i)ᵀ = 0)
    {C_col : ℝ} (hcol : ∀ j a, ((Nat.card { i : ι // color i = j ∧ inNbr i a } : ℕ) : ℝ) ≤ C_col)
    (v : N → ℝ) :
    let Rt := twoLevelSchwarzRestrict PU PZ R
    let P_AS := Matrix.additiveSchwarzMatrix Rt (fun k ↦ Matrix.amgCoarseMatrix (Rt k) A (Rt k)ᵀ) A
    dotProduct v (A *ᵥ (P_AS *ᵥ v)) ≤ (2 + (Nc : ℝ) * C_col) * dotProduct v (A *ᵥ v) := by
  classical
  intro Rt P_AS
  have hsplit : ∑ i : ι,
      dotProduct ((Matrix.amgCoarseCorrection (R i) A (R i)ᵀ * A) *ᵥ v)
        (A *ᵥ ((Matrix.amgCoarseCorrection (R i) A (R i)ᵀ * A) *ᵥ v)) =
      ∑ j : Fin Nc, dotProduct v (A *ᵥ (colorOp A R color j *ᵥ v)) := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := color)
      (fun _ _ ↦ Finset.mem_univ _)]
    exact Finset.sum_congr rfl fun j _ ↦
      (dotProduct_mulVec_colorOp_eq_sum hA hR color j v).symm
  rw [dotProduct_mulVec_twoLevelSchwarzMatrix hA hPU hPZ hR v, hsplit]
  have hU := amgCoarseCorrection_mul_energy_le hA hPU v
  have hZ := amgCoarseCorrection_mul_energy_le hA hPZ v
  have hC : ∑ j : Fin Nc, dotProduct v (A *ᵥ (colorOp A R color j *ᵥ v)) ≤
      (Nc : ℝ) * C_col * dotProduct v (A *ᵥ v) := by
    calc ∑ j : Fin Nc, dotProduct v (A *ᵥ (colorOp A R color j *ᵥ v))
        ≤ ∑ _j : Fin Nc, C_col * dotProduct v (A *ᵥ v) := Finset.sum_le_sum fun j _ ↦
          (colorOp_energy_bounds hA hA_sum hA_loc_psd hR color inNbr hsupp hcol j v).1.2
      _ = (Nc : ℝ) * C_col * dotProduct v (A *ᵥ v) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_assoc]
  linarith

end ColorOverlap

/-! ### 3. Colored Sweeps, Symmetric Two-Grid Preconditioner, and Algorithm Equivalence -/

section SweepsAndTwoGrid

section SymmSmootherDef

variable {N : Type*} [Fintype N]

/-- Symmetrized smoother operator `S̄ = S + Sᵀ - Sᵀ * A * S`. -/
def symmSmoother (A S : Matrix N N ℝ) : Matrix N N ℝ := S + Sᵀ - Sᵀ * A * S

/-- Definitional expansion of `symmSmoother`. -/
theorem symmSmoother_def (A S : Matrix N N ℝ) :
    symmSmoother A S = S + Sᵀ - Sᵀ * A * S := rfl

/-- Symmetry of `symmSmoother A S` whenever `A` is symmetric. -/
theorem isSymm_symmSmoother {A : Matrix N N ℝ} (hA : A.IsSymm) (S : Matrix N N ℝ) :
    (symmSmoother A S).IsSymm := by
  rw [Matrix.IsSymm, symmSmoother_def, Matrix.transpose_sub, Matrix.transpose_add,
    Matrix.transpose_transpose, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hA.eq, add_comm Sᵀ S, Matrix.mul_assoc]

end SymmSmootherDef

section SmootherOps

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- Forward colored error propagation operator
`E_S = (1 - ωs • H (Nc - 1)) * ... * (1 - ωs • H 0)`. -/
def forwardErrorProp {Nc : ℕ} (H : Fin Nc → Matrix N N ℝ) (ωs : ℝ) : Matrix N N ℝ :=
  (List.finRange Nc).foldl (fun acc j ↦ (1 - ωs • H j) * acc) 1

/-- Definitional expansion of `forwardErrorProp`. -/
theorem forwardErrorProp_def {Nc : ℕ} (H : Fin Nc → Matrix N N ℝ) (ωs : ℝ) :
    forwardErrorProp H ωs = (List.finRange Nc).foldl (fun acc j ↦ (1 - ωs • H j) * acc) 1 := rfl

/-- Backward colored error propagation operator
`E_S† = (1 - ωs • H 0) * ... * (1 - ωs • H (Nc - 1))`. -/
def backwardErrorProp {Nc : ℕ} (H : Fin Nc → Matrix N N ℝ) (ωs : ℝ) : Matrix N N ℝ :=
  (List.finRange Nc).reverse.foldl (fun acc j ↦ (1 - ωs • H j) * acc) 1

/-- Definitional expansion of `backwardErrorProp`. -/
theorem backwardErrorProp_def {Nc : ℕ} (H : Fin Nc → Matrix N N ℝ) (ωs : ℝ) :
    backwardErrorProp H ωs =
      (List.finRange Nc).reverse.foldl (fun acc j ↦ (1 - ωs • H j) * acc) 1 := rfl

/-- Forward smoother operator `S = (1 - E_S) * A⁻¹` induced by the forward error propagator. -/
noncomputable def forwardSmoother (A : Matrix N N ℝ) {Nc : ℕ}
    (H : Fin Nc → Matrix N N ℝ) (ωs : ℝ) : Matrix N N ℝ :=
  (1 - forwardErrorProp H ωs) * A⁻¹

/-- Definitional expansion of `forwardSmoother`. -/
theorem forwardSmoother_def (A : Matrix N N ℝ) {Nc : ℕ}
    (H : Fin Nc → Matrix N N ℝ) (ωs : ℝ) :
    forwardSmoother A H ωs = (1 - forwardErrorProp H ωs) * A⁻¹ := rfl

/-- Symmetric two-grid preconditioner `B_TL = S̄ + (1 - Sᵀ * A) * B_H * (1 - A * S)`. -/
def twoLevelPrecond (A S BH : Matrix N N ℝ) : Matrix N N ℝ :=
  symmSmoother A S + (1 - Sᵀ * A) * BH * (1 - A * S)

/-- Definitional expansion of `twoLevelPrecond`. -/
theorem twoLevelPrecond_def (A S BH : Matrix N N ℝ) :
    twoLevelPrecond A S BH = symmSmoother A S + (1 - Sᵀ * A) * BH * (1 - A * S) := rfl

/-- Symmetry of `twoLevelPrecond A S BH` whenever `A` and `BH` are symmetric. -/
theorem isSymm_twoLevelPrecond {A BH : Matrix N N ℝ} (hA : A.IsSymm) (hBH : BH.IsSymm)
    (S : Matrix N N ℝ) :
    (twoLevelPrecond A S BH).IsSymm := by
  rw [Matrix.IsSymm, twoLevelPrecond_def, Matrix.transpose_add, (isSymm_symmSmoother hA S).eq]
  have htr : (1 - Sᵀ * A)ᵀ = 1 - A * S := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
      Matrix.transpose_transpose, hA.eq]
  have htr2 : (1 - A * S)ᵀ = 1 - Sᵀ * A := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul, hA.eq]
  rw [Matrix.transpose_mul, Matrix.transpose_mul, htr, htr2, hBH.eq, Matrix.mul_assoc]

private lemma foldl_mul_left_eq {α : Type*} (f : α → Matrix N N ℝ) (L : List α)
    (M : Matrix N N ℝ) :
    L.foldl (fun acc x ↦ f x * acc) M = L.foldl (fun acc x ↦ f x * acc) 1 * M := by
  induction L generalizing M with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, List.foldl_cons, Matrix.mul_one, ih (f x * M), ih (f x),
      ← Matrix.mul_assoc]

private lemma adjoint_foldl_eq_reverse {A : Matrix N N ℝ} (hA : A.PosDef) {Nc : ℕ}
    (H : Fin Nc → Matrix N N ℝ) (hH : ∀ j, A * H j = (H j)ᵀ * A) (ωs : ℝ)
    (L : List (Fin Nc)) :
    A⁻¹ * (L.foldl (fun acc j ↦ (1 - ωs • H j) * acc) 1)ᵀ * A =
      L.reverse.foldl (fun acc j ↦ (1 - ωs • H j) * acc) 1 := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hstep : ∀ j, A⁻¹ * (1 - ωs • H j)ᵀ * A = 1 - ωs • H j := fun j ↦ by
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.nonsing_inv_mul _ hdet,
      Matrix.mul_smul, Matrix.smul_mul]
    simp only [Matrix.mul_assoc]
    rw [← hH j, ← Matrix.mul_assoc A⁻¹, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
  induction L with
  | nil => simp [Matrix.nonsing_inv_mul _ hdet]
  | cons j js ih =>
    rw [List.foldl_cons, Matrix.mul_one, foldl_mul_left_eq, Matrix.transpose_mul, List.reverse_cons,
      List.foldl_append, List.foldl_cons, List.foldl_nil]
    calc A⁻¹ * ((1 - ωs • H j)ᵀ * (js.foldl (fun acc k ↦ (1 - ωs • H k) * acc) 1)ᵀ) * A
        = (A⁻¹ * (1 - ωs • H j)ᵀ * A) *
            (A⁻¹ * (js.foldl (fun acc k ↦ (1 - ωs • H k) * acc) 1)ᵀ * A) := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc A A⁻¹ _, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
      _ = (1 - ωs • H j) * js.reverse.foldl (fun acc k ↦ (1 - ωs • H k) * acc) 1 := by
          rw [hstep j, ih]

/-- Relation between `forwardSmoother` and `forwardErrorProp`: `1 - S * A = E_S`. -/
theorem one_sub_forwardSmoother_mul {A : Matrix N N ℝ} (hA : A.PosDef) {Nc : ℕ}
    (H : Fin Nc → Matrix N N ℝ) (ωs : ℝ) :
    1 - forwardSmoother A H ωs * A = forwardErrorProp H ωs := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  rw [forwardSmoother_def, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one,
    sub_sub_cancel]

/-- The `A`-adjoint of `forwardErrorProp`: `1 - Sᵀ * A = A⁻¹ * E_Sᵀ * A`. -/
theorem one_sub_transpose_forwardSmoother_mul {A : Matrix N N ℝ} (hA : A.PosDef) {Nc : ℕ}
    (H : Fin Nc → Matrix N N ℝ) (ωs : ℝ) :
    1 - (forwardSmoother A H ωs)ᵀ * A = A⁻¹ * (forwardErrorProp H ωs)ᵀ * A := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hinv_sym : A⁻¹ᵀ = A⁻¹ := by rw [Matrix.transpose_nonsing_inv, hA.isHermitian.isSymm.eq]
  rw [forwardSmoother_def, Matrix.transpose_mul, hinv_sym, Matrix.transpose_sub,
    Matrix.transpose_one, Matrix.mul_assoc A⁻¹, Matrix.sub_mul, Matrix.one_mul,
    Matrix.mul_sub, Matrix.nonsing_inv_mul _ hdet, sub_sub_cancel, Matrix.mul_assoc]

/-- For `A`-self-adjoint color operators `H j`, `1 - Sᵀ * A` equals `backwardErrorProp`. -/
theorem one_sub_transpose_forwardSmoother_mul_eq_backward {A : Matrix N N ℝ} (hA : A.PosDef)
    {Nc : ℕ} (H : Fin Nc → Matrix N N ℝ) (hH : ∀ j, A * H j = (H j)ᵀ * A) (ωs : ℝ) :
    1 - (forwardSmoother A H ωs)ᵀ * A = backwardErrorProp H ωs := by
  rw [one_sub_transpose_forwardSmoother_mul hA, forwardErrorProp_def, backwardErrorProp_def]
  exact adjoint_foldl_eq_reverse hA H hH ωs (List.finRange Nc)

end SmootherOps

section ColoredSweeps

section ColorPrecondDef

variable {N ι : Type*} {Mi : ι → Type*} [Fintype N] [Fintype ι]
  [∀ i, Fintype (Mi i)] [∀ i, DecidableEq (Mi i)]

/-- Preconditioner matrix for a single color class `j`:
`M_j = ∑_{color i = j} Matrix.amgCoarseCorrection (R i) A (R i)ᵀ`. -/
noncomputable def colorPrecond (A : Matrix N N ℝ) (R : ∀ i : ι, Matrix (Mi i) N ℝ)
    {Nc : ℕ} (color : ι → Fin Nc) (j : Fin Nc) : Matrix N N ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i ↦ color i = j), Matrix.amgCoarseCorrection (R i) A (R i)ᵀ

/-- Definitional expansion of `colorPrecond`. -/
theorem colorPrecond_def (A : Matrix N N ℝ) (R : ∀ i : ι, Matrix (Mi i) N ℝ)
    {Nc : ℕ} (color : ι → Fin Nc) (j : Fin Nc) :
    colorPrecond A R color j =
      ∑ i ∈ Finset.univ.filter (fun i ↦ color i = j),
        Matrix.amgCoarseCorrection (R i) A (R i)ᵀ := rfl

/-- Right-multiplication of `colorPrecond` by `A` recovers `colorOp`. -/
theorem colorPrecond_mul_eq (A : Matrix N N ℝ) (R : ∀ i : ι, Matrix (Mi i) N ℝ)
    {Nc : ℕ} (color : ι → Fin Nc) (j : Fin Nc) :
    colorPrecond A R color j * A = colorOp A R color j := by
  rw [colorPrecond_def, colorOp_def, Finset.sum_mul]

end ColorPrecondDef

variable {N NU NZ ι : Type*} {Mi : ι → Type*}
  [Fintype N] [Fintype NU] [DecidableEq NU] [Fintype NZ] [DecidableEq NZ]
  [Fintype ι] [∀ i, Fintype (Mi i)] [∀ i, DecidableEq (Mi i)]

/-- One color-class update step in the multiplicative patch sweep:
`y ↦ y + ωs • M_j *ᵥ (r - A *ᵥ y)`. -/
noncomputable def colorSweepStep (A : Matrix N N ℝ) (R : ∀ i : ι, Matrix (Mi i) N ℝ)
    {Nc : ℕ} (color : ι → Fin Nc) (ωs : ℝ) (r y : N → ℝ) (j : Fin Nc) : N → ℝ :=
  y + ωs • (colorPrecond A R color j *ᵥ (r - A *ᵥ y))

/-- Definitional expansion of `colorSweepStep`. -/
theorem colorSweepStep_def (A : Matrix N N ℝ) (R : ∀ i : ι, Matrix (Mi i) N ℝ)
    {Nc : ℕ} (color : ι → Fin Nc) (ωs : ℝ) (r y : N → ℝ) (j : Fin Nc) :
    colorSweepStep A R color ωs r y j =
      y + ωs • (colorPrecond A R color j *ᵥ (r - A *ᵥ y)) := rfl

/-- Forward multiplicative color sweep over `j = 0, ..., Nc - 1` starting from `y₀`. -/
noncomputable def forwardSweep (A : Matrix N N ℝ) (R : ∀ i : ι, Matrix (Mi i) N ℝ)
    {Nc : ℕ} (color : ι → Fin Nc) (ωs : ℝ) (r y₀ : N → ℝ) : N → ℝ :=
  (List.finRange Nc).foldl (colorSweepStep A R color ωs r) y₀

/-- Definitional expansion of `forwardSweep`. -/
theorem forwardSweep_def (A : Matrix N N ℝ) (R : ∀ i : ι, Matrix (Mi i) N ℝ)
    {Nc : ℕ} (color : ι → Fin Nc) (ωs : ℝ) (r y₀ : N → ℝ) :
    forwardSweep A R color ωs r y₀ =
      (List.finRange Nc).foldl (colorSweepStep A R color ωs r) y₀ := rfl

/-- Backward multiplicative color sweep over `j = Nc - 1, ..., 0` starting from `y₀`. -/
noncomputable def backwardSweep (A : Matrix N N ℝ) (R : ∀ i : ι, Matrix (Mi i) N ℝ)
    {Nc : ℕ} (color : ι → Fin Nc) (ωs : ℝ) (r y₀ : N → ℝ) : N → ℝ :=
  (List.finRange Nc).reverse.foldl (colorSweepStep A R color ωs r) y₀

/-- Definitional expansion of `backwardSweep`. -/
theorem backwardSweep_def (A : Matrix N N ℝ) (R : ∀ i : ι, Matrix (Mi i) N ℝ)
    {Nc : ℕ} (color : ι → Fin Nc) (ωs : ℝ) (r y₀ : N → ℝ) :
    backwardSweep A R color ωs r y₀ =
      (List.finRange Nc).reverse.foldl (colorSweepStep A R color ωs r) y₀ := rfl

/-- Full application of the symmetric two-grid preconditioner algorithm: forward sweep from `0`,
split coarse correction on the residual, and backward sweep. -/
noncomputable def twoLevelAlgApply (A : Matrix N N ℝ) (PU : Matrix N NU ℝ)
    (PZ : Matrix N NZ ℝ) (R : ∀ i : ι, Matrix (Mi i) N ℝ) {Nc : ℕ} (color : ι → Fin Nc)
    (ωs : ℝ) (r : N → ℝ) : N → ℝ :=
  let y1 := forwardSweep A R color ωs r 0
  let rc := r - A *ᵥ y1
  let y2 := y1 + splitCoarsePrecond A PU PZ *ᵥ rc
  backwardSweep A R color ωs r y2

/-- Definitional expansion of `twoLevelAlgApply`. -/
theorem twoLevelAlgApply_def (A : Matrix N N ℝ) (PU : Matrix N NU ℝ)
    (PZ : Matrix N NZ ℝ) (R : ∀ i : ι, Matrix (Mi i) N ℝ) {Nc : ℕ} (color : ι → Fin Nc)
    (ωs : ℝ) (r : N → ℝ) :
    twoLevelAlgApply A PU PZ R color ωs r =
      let y1 := forwardSweep A R color ωs r 0
      let rc := r - A *ᵥ y1
      let y2 := y1 + splitCoarsePrecond A PU PZ *ᵥ rc
      backwardSweep A R color ωs r y2 := rfl

section ColoredSweepEquiv

variable [DecidableEq N]

private lemma list_sweep_error {A : Matrix N N ℝ} (hA : A.PosDef)
    (R : ∀ i : ι, Matrix (Mi i) N ℝ) {Nc : ℕ} (color : ι → Fin Nc) (ωs : ℝ)
    (r : N → ℝ) (L : List (Fin Nc)) (y₀ : N → ℝ) :
    A⁻¹ *ᵥ r - L.foldl (colorSweepStep A R color ωs r) y₀ =
      (L.foldl (fun acc j ↦ (1 - ωs • colorOp A R color j) * acc) 1) *ᵥ (A⁻¹ *ᵥ r - y₀) := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hstep : ∀ y j, A⁻¹ *ᵥ r - colorSweepStep A R color ωs r y j =
      (1 - ωs • colorOp A R color j) *ᵥ (A⁻¹ *ᵥ r - y) := fun y j ↦ by
    have hAr : r - A *ᵥ y = A *ᵥ (A⁻¹ *ᵥ r - y) := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
    rw [colorSweepStep_def, sub_add_eq_sub_sub, hAr, Matrix.mulVec_mulVec, colorPrecond_mul_eq,
      Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  induction L generalizing y₀ with
  | nil => simp
  | cons j js ih =>
    rw [List.foldl_cons, List.foldl_cons, Matrix.mul_one, foldl_mul_left_eq, ih, hstep,
      Matrix.mulVec_mulVec]

/-- Applying one forward color loop from `y = 0` yields
`forwardSmoother A (colorOp A R color) ωs *ᵥ r`. -/
theorem forwardSweep_zero_eq {A : Matrix N N ℝ} (hA : A.PosDef)
    (R : ∀ i : ι, Matrix (Mi i) N ℝ) {Nc : ℕ} (color : ι → Fin Nc) (ωs : ℝ) (r : N → ℝ) :
    forwardSweep A R color ωs r 0 = forwardSmoother A (colorOp A R color) ωs *ᵥ r := by
  have h := list_sweep_error hA R color ωs r (List.finRange Nc) 0
  rw [sub_zero, ← forwardSweep_def, ← forwardErrorProp_def] at h
  have hsub : forwardSweep A R color ωs r 0 = A⁻¹ *ᵥ r -
      forwardErrorProp (colorOp A R color) ωs *ᵥ (A⁻¹ *ᵥ r) := by rw [← h]; abel
  rw [hsub, forwardSmoother_def, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mulVec,
    Matrix.mulVec_mulVec]

/-- The full forward-coarse-backward sweep algorithm coincides with
`twoLevelPrecond A S BH *ᵥ r`. -/
theorem twoLevelAlgApply_eq {A : Matrix N N ℝ} (hA : A.PosDef)
    (PU : Matrix N NU ℝ) (PZ : Matrix N NZ ℝ)
    (R : ∀ i : ι, Matrix (Mi i) N ℝ) {Nc : ℕ} (color : ι → Fin Nc) (ωs : ℝ) (r : N → ℝ) :
    twoLevelAlgApply A PU PZ R color ωs r =
      twoLevelPrecond A (forwardSmoother A (colorOp A R color) ωs)
        (splitCoarsePrecond A PU PZ) *ᵥ r := by
  set H := colorOp A R color
  set S := forwardSmoother A H ωs
  set BH := splitCoarsePrecond A PU PZ
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hy1 : forwardSweep A R color ωs r 0 = S *ᵥ r := forwardSweep_zero_eq hA R color ωs r
  have hEB : backwardErrorProp H ωs = 1 - Sᵀ * A :=
    (one_sub_transpose_forwardSmoother_mul_eq_backward hA H
      (fun j ↦ mul_colorOp_eq_transpose_mul hA.isHermitian.isSymm R color j) ωs).symm
  have hb := list_sweep_error hA R color ωs r (List.finRange Nc).reverse
    (S *ᵥ r + BH *ᵥ (r - A *ᵥ (S *ᵥ r)))
  rw [← backwardSweep_def, ← backwardErrorProp_def, hEB] at hb
  have hres : twoLevelAlgApply A PU PZ R color ωs r =
      (A⁻¹ - (1 - Sᵀ * A) * A⁻¹) *ᵥ r +
        (1 - Sᵀ * A) *ᵥ (S *ᵥ r + BH *ᵥ (r - A *ᵥ (S *ᵥ r))) := by
    have hsub : twoLevelAlgApply A PU PZ R color ωs r =
        A⁻¹ *ᵥ r - (1 - Sᵀ * A) *ᵥ (A⁻¹ *ᵥ r - (S *ᵥ r + BH *ᵥ (r - A *ᵥ (S *ᵥ r)))) := by
      rw [twoLevelAlgApply_def, hy1, ← hb]; abel
    simp only [hsub, Matrix.sub_mul, Matrix.one_mul, Matrix.mulVec_sub, Matrix.sub_mulVec,
      Matrix.mulVec_mulVec, Matrix.one_mulVec, Matrix.mul_assoc]
    abel_nf
  have hAinv : A⁻¹ - (1 - Sᵀ * A) * A⁻¹ = Sᵀ := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet,
      Matrix.mul_one, sub_sub_cancel]
  have hrc : r - A *ᵥ (S *ᵥ r) = (1 - A * S) *ᵥ r := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]
  rw [hres, hAinv, hrc, Matrix.mulVec_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, ← Matrix.add_mulVec, ← Matrix.add_mulVec]
  congr 1
  rw [twoLevelPrecond_def, symmSmoother_def, Matrix.sub_mul, Matrix.one_mul]
  simp only [Matrix.mul_assoc]
  abel_nf

end ColoredSweepEquiv

end ColoredSweeps

end SweepsAndTwoGrid

end Papers.arxiv_2609_38871
