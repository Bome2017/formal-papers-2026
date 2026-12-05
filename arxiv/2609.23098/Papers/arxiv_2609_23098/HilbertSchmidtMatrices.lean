module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksii Kachaiev, "A short operator proof
   of Hoeffding inequalities for Markov chains", arXiv:2609.23098 (v1),
   https://arxiv.org/abs/2609.23098. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

/-!
# Hilbert–Schmidt Matrix Space `S₂^d` and Symmetrized Anticommutator `T_{F,φ}`

Formalization of the Section 3 finite-dimensional Hilbert–Schmidt space `S₂^d = ℂ^{d × d}` and
the symmetrized anticommutator `T_{F,φ}(Z) = (cos φ / 2)(F Z + Z F)` from Oleksii Kachaiev,
*"A short operator proof of Hoeffding inequalities for Markov chains"* (`arXiv:2609.23098v1`).

## Main declarations

* `HSMatrix`: complex `d × d` matrices equipped with the Hilbert–Schmidt inner product
  `⟪A, B⟫ = Tr(Aᴴ * B)` and Frobenius/Hilbert–Schmidt norm `‖A‖ = √Re Tr(Aᴴ * A)`.
* `entryCLM`, `singleCLM`, `twoSidedMulCLM`: coordinate projection, matrix unit injection, and
  two-sided matrix multiplication `Z ↦ L * Z * R` on `HSMatrix d`.
* `symAnticommOp`: the symmetrized anticommutator `T_{F,φ}(Z) = (cos φ / 2) • (⟨F⟩ * Z + Z * ⟨F⟩)`.
* `isSelfAdjoint_symAnticommOp`, `symAnticommOp_eigenvector`,
  `symAnticommOp_eigenvector_unitary`, `symAnticommOp_loewner_bounds`: self-adjointness,
  outer-product eigenvectors `v_i v_jᴴ` with eigenvalues `(cos φ / 2)(μ_i + μ_j)`, and Loewner
  spectral bounds `(cos φ · a) I ⪯ T_{F,φ} ⪯ (cos φ · b) I`.

## Source correspondence

* Section 3, Notation & Setup (`main.tex`, lines 620–646):
  `HSMatrix`, `twoSidedMulCLM`, `symAnticommOp`, `isSelfAdjoint_symAnticommOp`,
  `symAnticommOp_eigenvector`, `symAnticommOp_eigenvector_unitary`,
  `symAnticommOp_loewner_bounds`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_23098

noncomputable section

open scoped InnerProduct Matrix MatrixOrder ComplexOrder

/-! ### Hilbert–Schmidt matrix space `S₂^d` -/

/-- Complex `d × d` matrices equipped with the Hilbert–Schmidt inner product
`⟪A, B⟫ = Tr(Aᴴ * B)` and Hilbert–Schmidt (Frobenius) norm `‖A‖ = √(Re Tr(Aᴴ * A))`. -/
@[ext]
structure HSMatrix (d : Type*) where
  /-- Underlying `d × d` complex matrix. -/
  toMatrix : Matrix d d ℂ

namespace HSMatrix

section Algebra

variable {d : Type*}

instance : Zero (HSMatrix d) := ⟨⟨0⟩⟩
instance : Add (HSMatrix d) := ⟨fun A B ↦ ⟨A.toMatrix + B.toMatrix⟩⟩
instance : Sub (HSMatrix d) := ⟨fun A B ↦ ⟨A.toMatrix - B.toMatrix⟩⟩
instance : Neg (HSMatrix d) := ⟨fun A ↦ ⟨-A.toMatrix⟩⟩
instance : SMul ℂ (HSMatrix d) := ⟨fun c A ↦ ⟨c • A.toMatrix⟩⟩
instance : SMul ℝ (HSMatrix d) := ⟨fun r A ↦ ⟨r • A.toMatrix⟩⟩
instance : Star (HSMatrix d) := ⟨fun A ↦ ⟨A.toMatrixᴴ⟩⟩

@[simp] theorem toMatrix_zero : (0 : HSMatrix d).toMatrix = 0 := (rfl)
@[simp] theorem toMatrix_add (A B : HSMatrix d) :
    (A + B).toMatrix = A.toMatrix + B.toMatrix := (rfl)
@[simp] theorem toMatrix_sub (A B : HSMatrix d) :
    (A - B).toMatrix = A.toMatrix - B.toMatrix := (rfl)
@[simp] theorem toMatrix_neg (A : HSMatrix d) : (-A).toMatrix = -A.toMatrix := (rfl)
@[simp] theorem toMatrix_smul (c : ℂ) (A : HSMatrix d) :
    (c • A).toMatrix = c • A.toMatrix := (rfl)
@[simp] theorem toMatrix_real_smul (r : ℝ) (A : HSMatrix d) :
    (r • A).toMatrix = r • A.toMatrix := (rfl)
@[simp] theorem toMatrix_star (A : HSMatrix d) : (star A).toMatrix = A.toMatrixᴴ := (rfl)

instance : AddCommGroup (HSMatrix d) where
  add_assoc _ _ _ := by apply HSMatrix.ext; simp [add_assoc]
  zero_add _ := by apply HSMatrix.ext; simp
  add_zero _ := by apply HSMatrix.ext; simp
  nsmul n a := ⟨n • a.toMatrix⟩
  nsmul_zero a := by apply HSMatrix.ext; exact zero_smul ℕ a.toMatrix
  nsmul_succ n a := by apply HSMatrix.ext; exact succ_nsmul a.toMatrix n
  zsmul z a := ⟨z • a.toMatrix⟩
  zsmul_zero' a := by apply HSMatrix.ext; exact zero_smul ℤ a.toMatrix
  zsmul_succ' n a := by
    apply HSMatrix.ext
    change ((n + 1 : ℕ) : ℤ) • a.toMatrix = (n : ℤ) • a.toMatrix + a.toMatrix
    rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul]
  zsmul_neg' n a := by
    apply HSMatrix.ext
    change Int.negSucc n • a.toMatrix = -(((n + 1 : ℕ) : ℤ) • a.toMatrix)
    rw [Int.negSucc_eq, neg_smul]; norm_cast
  neg_add_cancel _ := by apply HSMatrix.ext; simp
  add_comm _ _ := by apply HSMatrix.ext; simp [add_comm]
  sub_eq_add_neg _ _ := by apply HSMatrix.ext; simp [sub_eq_add_neg]

@[simp] theorem toMatrix_sum {ι : Type*} (s : Finset ι) (f : ι → HSMatrix d) :
    (∑ i ∈ s, f i).toMatrix = ∑ i ∈ s, (f i).toMatrix := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

instance : Module ℂ (HSMatrix d) where
  one_smul _ := by apply HSMatrix.ext; simp
  mul_smul _ _ _ := by apply HSMatrix.ext; simp [mul_smul]
  smul_zero _ := by apply HSMatrix.ext; simp
  smul_add _ _ _ := by apply HSMatrix.ext; simp [smul_add]
  add_smul _ _ _ := by apply HSMatrix.ext; simp [add_smul]
  zero_smul _ := by apply HSMatrix.ext; simp

instance : Module ℝ (HSMatrix d) where
  one_smul _ := by apply HSMatrix.ext; simp
  mul_smul _ _ _ := by apply HSMatrix.ext; simp [mul_smul]
  smul_zero _ := by apply HSMatrix.ext; simp
  smul_add _ _ _ := by apply HSMatrix.ext; simp [smul_add]
  add_smul _ _ _ := by apply HSMatrix.ext; simp [add_smul]
  zero_smul _ := by apply HSMatrix.ext; simp

instance : IsScalarTower ℝ ℂ (HSMatrix d) where
  smul_assoc r c a := by apply HSMatrix.ext; exact smul_assoc r c a.toMatrix
instance : SMulCommClass ℝ ℂ (HSMatrix d) where
  smul_comm r c a := by apply HSMatrix.ext; exact smul_comm r c a.toMatrix
instance : StarAddMonoid (HSMatrix d) where
  star_involutive _ := by apply HSMatrix.ext; simp
  star_add _ _ := by apply HSMatrix.ext; simp
instance : StarModule ℂ (HSMatrix d) where
  star_smul _ _ := by apply HSMatrix.ext; simp

instance [Fintype d] : Mul (HSMatrix d) := ⟨fun A B ↦ ⟨A.toMatrix * B.toMatrix⟩⟩
@[simp] theorem toMatrix_mul [Fintype d] (A B : HSMatrix d) :
    (A * B).toMatrix = A.toMatrix * B.toMatrix := (rfl)

instance [Fintype d] : NonUnitalRing (HSMatrix d) where
  left_distrib _ _ _ := by apply HSMatrix.ext; simp [mul_add]
  right_distrib _ _ _ := by apply HSMatrix.ext; simp [add_mul]
  zero_mul _ := by apply HSMatrix.ext; simp
  mul_zero _ := by apply HSMatrix.ext; simp
  mul_assoc _ _ _ := by apply HSMatrix.ext; simp [mul_assoc]

instance [Fintype d] : StarRing (HSMatrix d) where
  star_involutive _ := by apply HSMatrix.ext; simp
  star_mul _ _ := by apply HSMatrix.ext; simp [Matrix.conjTranspose_mul]
  star_add _ _ := by apply HSMatrix.ext; simp

instance [DecidableEq d] : One (HSMatrix d) := ⟨⟨1⟩⟩
@[simp] theorem toMatrix_one [DecidableEq d] : (1 : HSMatrix d).toMatrix = 1 := (rfl)

instance instRing [Fintype d] [DecidableEq d] : Ring (HSMatrix d) where
  one_mul _ := by apply HSMatrix.ext; simp
  mul_one _ := by apply HSMatrix.ext; simp
  natCast n := ⟨n⟩
  natCast_zero := by apply HSMatrix.ext; simp
  natCast_succ _ := by apply HSMatrix.ext; simp
  intCast z := ⟨z⟩
  intCast_ofNat _ := rfl
  intCast_negSucc n := by
    apply HSMatrix.ext
    change (Int.negSucc n : Matrix d d ℂ) = -((n + 1 : ℕ) : Matrix d d ℂ)
    simp [Int.negSucc_eq]

instance instAlgebraComplex [Fintype d] [DecidableEq d] : Algebra ℂ (HSMatrix d) :=
  Algebra.ofModule (fun _ _ _ ↦ by apply HSMatrix.ext; simp)
    (fun _ _ _ ↦ by apply HSMatrix.ext; simp)
instance [Fintype d] [DecidableEq d] : Algebra ℝ (HSMatrix d) :=
  Algebra.ofModule (fun _ _ _ ↦ by apply HSMatrix.ext; simp)
    (fun _ _ _ ↦ by apply HSMatrix.ext; simp)

end Algebra

section InnerProduct

variable {d : Type*} [Fintype d]

/-- Entrywise expansion of `Tr(Aᴴ * B)`. -/
theorem trace_conjTranspose_mul_eq_sum (A B : HSMatrix d) :
    Matrix.trace (A.toMatrixᴴ * B.toMatrix) =
      ∑ i : d, ∑ j : d, star (A.toMatrix i j) * B.toMatrix i j := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]

private lemma trace_conjTranspose_mul_self_re (A : HSMatrix d) :
    (Matrix.trace (A.toMatrixᴴ * A.toMatrix)).re =
      ∑ i : d, ∑ j : d, ‖A.toMatrix i j‖ ^ 2 := by
  rw [trace_conjTranspose_mul_eq_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.re_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  change RCLike.re (starRingEnd ℂ (A.toMatrix i j) * A.toMatrix i j) = ‖A.toMatrix i j‖ ^ 2
  rw [RCLike.conj_mul]; norm_cast

instance instNormedAddCommGroup : NormedAddCommGroup (HSMatrix d) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℂ (HSMatrix d) _ _ _
    { inner A B := Matrix.trace (A.toMatrixᴴ * B.toMatrix)
      conj_inner_symm A B := by
        rw [trace_conjTranspose_mul_eq_sum, trace_conjTranspose_mul_eq_sum, map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm]
      re_inner_nonneg A := by
        change 0 ≤ (Matrix.trace (A.toMatrixᴴ * A.toMatrix)).re
        rw [trace_conjTranspose_mul_self_re]
        exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      add_left _ _ _ := by
        simp only [toMatrix_add, Matrix.conjTranspose_add, add_mul, Matrix.trace_add]
      smul_left _ _ _ := by
        simp only [toMatrix_smul, Matrix.conjTranspose_smul, smul_mul_assoc, Matrix.trace_smul,
          smul_eq_mul, starRingEnd_apply]
      definite A hA := by
        have hre := congrArg Complex.re hA
        rw [Complex.zero_re, trace_conjTranspose_mul_self_re] at hre
        apply HSMatrix.ext; ext i j
        have h1 : ∑ j' : d, ‖A.toMatrix i j'‖ ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp hre i (Finset.mem_univ i)
        have h2 : ‖A.toMatrix i j‖ ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp h1 j (Finset.mem_univ j)
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp h2) }

/-- Squared Hilbert–Schmidt norm equals the sum of squared entry magnitudes. -/
theorem norm_sq_eq_sum (A : HSMatrix d) :
    ‖A‖ ^ 2 = ∑ i : d, ∑ j : d, ‖A.toMatrix i j‖ ^ 2 := by
  change (√(Complex.re (Matrix.trace (A.toMatrixᴴ * A.toMatrix)))) ^ 2 = _
  rw [Real.sq_sqrt (by
    rw [trace_conjTranspose_mul_self_re]
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    trace_conjTranspose_mul_self_re]

instance instInnerProductSpaceComplex : InnerProductSpace ℂ (HSMatrix d) where
  inner A B := Matrix.trace (A.toMatrixᴴ * B.toMatrix)
  norm_sq_eq_re_inner A := by
    change ‖A‖ ^ 2 = (Matrix.trace (A.toMatrixᴴ * A.toMatrix)).re
    rw [norm_sq_eq_sum, trace_conjTranspose_mul_self_re]
  conj_inner_symm A B := by
    rw [trace_conjTranspose_mul_eq_sum, trace_conjTranspose_mul_eq_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm]
  add_left _ _ _ := by
    simp only [toMatrix_add, Matrix.conjTranspose_add, add_mul, Matrix.trace_add]
  smul_left _ _ _ := by
    simp only [toMatrix_smul, Matrix.conjTranspose_smul, smul_mul_assoc, Matrix.trace_smul,
      smul_eq_mul, starRingEnd_apply]
  norm_smul_le c A := by
    refine le_of_eq ((sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_)
    rw [mul_pow, norm_sq_eq_sum, norm_sq_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [toMatrix_smul, Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow]

/-- The Hilbert–Schmidt inner product on `HSMatrix d` equals `Tr(Aᴴ * B)`. -/
theorem inner_eq_trace (A B : HSMatrix d) :
    inner ℂ A B = Matrix.trace (A.toMatrixᴴ * B.toMatrix) := (rfl)

/-- The squared Hilbert–Schmidt norm equals `Re Tr(Aᴴ * A)`. -/
theorem norm_sq_eq_re_trace (A : HSMatrix d) :
    ‖A‖ ^ 2 = (Matrix.trace (A.toMatrixᴴ * A.toMatrix)).re := norm_sq_eq_re_inner (𝕜 := ℂ) A

private def toPiLpLI :
    HSMatrix d ≃ₗᵢ[ℂ] PiLp 2 (fun _ : d × d ↦ ℂ) where
  toFun A := WithLp.toLp 2 (fun p : d × d ↦ A.toMatrix p.1 p.2)
  invFun v := ⟨Matrix.of fun i j ↦ v (i, j)⟩
  left_inv _ := by ext i j; rfl
  right_inv _ := by ext p; rfl
  map_add' _ _ := by ext p; rfl
  map_smul' _ _ := by ext p; rfl
  norm_map' A := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type, norm_sq_eq_sum]; rfl

instance : CompleteSpace (HSMatrix d) := by
  exact toPiLpLI.toIsometryEquiv.completeSpace_iff.mpr inferInstance
instance : SecondCountableTopology (HSMatrix d) := by
  exact toPiLpLI.toHomeomorph.secondCountableTopology
instance : MeasurableSpace (HSMatrix d) := borel (HSMatrix d)
instance : BorelSpace (HSMatrix d) := ⟨rfl⟩

private lemma hs_norm_mul_le (A B : HSMatrix d) : ‖A * B‖ ≤ ‖A‖ * ‖B‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
  rw [mul_pow, norm_sq_eq_sum, norm_sq_eq_sum, norm_sq_eq_sum, Finset.sum_mul]
  have hrhs : ∑ i : d, (∑ k : d, ‖A.toMatrix i k‖ ^ 2) * (∑ l : d, ∑ j : d, ‖B.toMatrix l j‖ ^ 2) =
      ∑ i : d, ∑ j : d, (∑ k : d, ‖A.toMatrix i k‖ ^ 2) * (∑ l : d, ‖B.toMatrix l j‖ ^ 2) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [Finset.sum_comm, Finset.mul_sum]
  rw [hrhs]; refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  simp only [toMatrix_mul, Matrix.mul_apply]
  exact (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ by positivity) |>.mpr
    ((norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ norm_mul _ _))).trans
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k ↦ ‖A.toMatrix i k‖)
      (fun k ↦ ‖B.toMatrix k j‖))

instance [DecidableEq d] : NormedRing (HSMatrix d) :=
  { instNormedAddCommGroup, instRing with
    norm_mul_le := by exact hs_norm_mul_le
    eq_of_dist_eq_zero := eq_of_dist_eq_zero }
instance [DecidableEq d] : NormedAlgebra ℂ (HSMatrix d) where
  toAlgebra := HSMatrix.instAlgebraComplex
  norm_smul_le := by exact norm_smul_le
instance [DecidableEq d] : NormedAlgebra ℝ (HSMatrix d) where
  toAlgebra := inferInstance; norm_smul_le := by exact norm_smul_le
instance [DecidableEq d] : NormedAlgebra ℚ (HSMatrix d) :=
  NormedAlgebra.restrictScalars ℚ ℝ (HSMatrix d)

@[simp]
theorem norm_star (A : HSMatrix d) : ‖star A‖ = ‖A‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sq_eq_sum, norm_sq_eq_sum, Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by simp

instance : ContinuousStar (HSMatrix d) where
  continuous_star := Isometry.continuous fun _ _ ↦ by
    rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ← star_sub, norm_star]

/-- Squared Hilbert–Schmidt norm of the identity matrix `1 : HSMatrix d` equals
`Fintype.card d`. -/
@[simp]
theorem norm_one_sq [DecidableEq d] : ‖(1 : HSMatrix d)‖ ^ 2 = Fintype.card d := by
  rw [norm_sq_eq_sum]; simp [Matrix.one_apply, apply_ite]

/-- Moving a left factor across the Hilbert–Schmidt inner product takes its adjoint:
`⟪A * B, C⟫ = ⟪B, star A * C⟫`. -/
theorem inner_mul_left (A B C : HSMatrix d) : inner ℂ (A * B) C = inner ℂ B (star A * C) := by
  simp only [inner_eq_trace, toMatrix_mul, toMatrix_star, Matrix.conjTranspose_mul, mul_assoc]

/-- Moving a right factor across the Hilbert–Schmidt inner product takes its adjoint:
`⟪A * B, C⟫ = ⟪A, C * star B⟫`. -/
theorem inner_mul_right (A B C : HSMatrix d) : inner ℂ (A * B) C = inner ℂ A (C * star B) := by
  simp only [inner_eq_trace, toMatrix_mul, toMatrix_star, Matrix.conjTranspose_mul]
  rw [mul_assoc, Matrix.trace_mul_comm B.toMatrixᴴ, ← mul_assoc]

section ElementwiseBound

open scoped Matrix.Norms.Elementwise

/-- Hilbert–Schmidt norm bound in terms of the entrywise supremum matrix norm. -/
theorem norm_mk_le_card_mul (M : Matrix d d ℂ) :
    ‖(⟨M⟩ : HSMatrix d)‖ ≤ (Fintype.card d : ℝ) * ‖M‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))).mp ?_
  rw [norm_sq_eq_sum]
  refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
    sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mpr (Matrix.norm_apply_le_norm M)).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end ElementwiseBound

/-- Measurability of matrix-valued maps into `HSMatrix d` from entrywise measurability. -/
theorem measurable_mk {α : Type*} [MeasurableSpace α] {F : α → Matrix d d ℂ}
    (hF : ∀ i j, Measurable (fun x ↦ F x i j)) :
    Measurable (fun x ↦ (⟨F x⟩ : HSMatrix d)) := by
  classical
  have hdecomp : (fun x ↦ (⟨F x⟩ : HSMatrix d)) =
      fun x ↦ ∑ i : d, ∑ j : d, (F x i j) • (⟨Matrix.single i j 1⟩ : HSMatrix d) := by
    ext x i' j'; simp [toMatrix_sum, toMatrix_smul, Matrix.single, ite_and, Matrix.sum_apply]
  rw [hdecomp]
  exact Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
    (continuous_id.smul continuous_const).measurable.comp (hF i j)

end InnerProduct

end HSMatrix

/-! ### Coordinate projections, matrix units, and two-sided multiplication -/

section BasicOperators

/-- Entry projection `A ↦ A.toMatrix i j` as a contraction on `HSMatrix d`. -/
def entryCLM (d : Type*) [Fintype d] (i j : d) : HSMatrix d →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ A.toMatrix i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun A ↦ by
      rw [one_mul]; refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [HSMatrix.norm_sq_eq_sum]
      exact (Finset.single_le_sum (f := fun j' : d ↦ ‖A.toMatrix i j'‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun i' : d ↦ ∑ j' : d, ‖A.toMatrix i' j'‖ ^ 2)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))

/-- Evaluation of `entryCLM`. -/
@[simp]
theorem entryCLM_apply {d : Type*} [Fintype d] (i j : d) (A : HSMatrix d) :
    entryCLM d i j A = A.toMatrix i j := (rfl)

/-- `entryCLM d i j` has operator norm at most `1`. -/
theorem norm_entryCLM_le (d : Type*) [Fintype d] (i j : d) : ‖entryCLM d i j‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

private lemma sum_sum_ite_eq {d : Type*} [Fintype d] [DecidableEq d] (i j : d) (r : ℝ) :
    (∑ i' : d, ∑ j' : d, if i = i' ∧ j = j' then r else 0) = r := by
  rw [Finset.sum_eq_single i
      (fun _ _ hne ↦ Finset.sum_eq_zero fun _ _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.1 hne.symm)
      (fun h ↦ absurd (Finset.mem_univ i) h),
    Finset.sum_eq_single j
      (fun _ _ hne ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.2 hne.symm)
      (fun h ↦ absurd (Finset.mem_univ j) h),
    ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, rfl⟩ h]

/-- Matrix-unit embedding `z ↦ ⟨Matrix.single i j z⟩` as a continuous linear isometry. -/
def singleCLM (d : Type*) [Fintype d] [DecidableEq d] (i j : d) : ℂ →L[ℂ] HSMatrix d :=
  LinearMap.mkContinuous
    { toFun := fun z ↦ ⟨Matrix.single i j z⟩
      map_add' := fun z₁ z₂ ↦ by
        apply HSMatrix.ext; dsimp only; rw [HSMatrix.toMatrix_add]; dsimp only
        unfold Matrix.single
        exact congrArg Matrix.of (funext fun a ↦ funext fun b ↦
          (by by_cases h : i = a ∧ j = b <;> simp [h] :
            (if i = a ∧ j = b then z₁ + z₂ else 0) =
              (if i = a ∧ j = b then z₁ else 0) + (if i = a ∧ j = b then z₂ else 0)))
      map_smul' := fun c z ↦ by
        apply HSMatrix.ext; dsimp only; rw [HSMatrix.toMatrix_smul]; dsimp only
        unfold Matrix.single
        exact congrArg Matrix.of (funext fun a ↦ funext fun b ↦
          (by by_cases h : i = a ∧ j = b <;> simp [h] :
            (if i = a ∧ j = b then c • z else 0) = c • (if i = a ∧ j = b then z else 0))) }
    1 fun z ↦ by
      rw [one_mul, LinearMap.coe_mk, AddHom.coe_mk]
      refine le_of_eq ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_)
      rw [HSMatrix.norm_sq_eq_sum]
      have h1 : ∀ i' j' : d, ‖(Matrix.single i j z) i' j'‖ ^ 2 =
          if i = i' ∧ j = j' then ‖z‖ ^ 2 else 0 := fun i' j' ↦ by
        rw [Matrix.single_apply]; by_cases h : i = i' ∧ j = j' <;> simp [h]
      simp_rw [h1]; exact sum_sum_ite_eq i j (‖z‖ ^ 2)

/-- Evaluation of `singleCLM`. -/
@[simp]
theorem singleCLM_apply {d : Type*} [Fintype d] [DecidableEq d] (i j : d) (z : ℂ) :
    singleCLM d i j z = ⟨Matrix.single i j z⟩ := (rfl)

/-- Norm preservation for `singleCLM`: `‖singleCLM d i j z‖ = ‖z‖`. -/
theorem norm_singleCLM {d : Type*} [Fintype d] [DecidableEq d] (i j : d) (z : ℂ) :
    ‖singleCLM d i j z‖ = ‖z‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [singleCLM_apply, HSMatrix.norm_sq_eq_sum]
  have h1 : ∀ i' j' : d, ‖(Matrix.single i j z) i' j'‖ ^ 2 =
      if i = i' ∧ j = j' then ‖z‖ ^ 2 else 0 := fun i' j' ↦ by
    rw [Matrix.single_apply]; by_cases h : i = i' ∧ j = j' <;> simp [h]
  simp_rw [h1]; exact sum_sum_ite_eq i j (‖z‖ ^ 2)

/-- Two-sided matrix multiplication `Z ↦ L * Z * R` as a bounded operator on `HSMatrix d`. -/
def twoSidedMulCLM {d : Type*} [Fintype d] [DecidableEq d] (L R : HSMatrix d) :
    HSMatrix d →L[ℂ] HSMatrix d :=
  LinearMap.mkContinuous
    { toFun := fun Z ↦ L * Z * R
      map_add' := fun _ _ ↦ by simp [mul_add, add_mul]
      map_smul' := fun _ _ ↦ by simp }
    (‖L‖ * ‖R‖) fun Z ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk]
      exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right (norm_mul_le _ _)
        (norm_nonneg R)).trans_eq (by ring))

/-- Pointwise action of `twoSidedMulCLM`. -/
@[simp]
theorem twoSidedMulCLM_apply {d : Type*} [Fintype d] [DecidableEq d] (L R Z : HSMatrix d) :
    twoSidedMulCLM L R Z = L * Z * R := (rfl)

/-- Operator norm bound `‖twoSidedMulCLM L R‖ ≤ ‖L‖ * ‖R‖`. -/
theorem norm_twoSidedMulCLM_le {d : Type*} [Fintype d] [DecidableEq d] (L R : HSMatrix d) :
    ‖twoSidedMulCLM L R‖ ≤ ‖L‖ * ‖R‖ :=
  LinearMap.mkContinuous_norm_le _ (mul_nonneg (norm_nonneg L) (norm_nonneg R)) _

/-- Composition of two-sided matrix multiplications:
`twoSidedMulCLM L₁ R₁ * twoSidedMulCLM L₂ R₂ = twoSidedMulCLM (L₁ * L₂) (R₂ * R₁)`. -/
theorem twoSidedMulCLM_mul {d : Type*} [Fintype d] [DecidableEq d] (L₁ R₁ L₂ R₂ : HSMatrix d) :
    twoSidedMulCLM L₁ R₁ * twoSidedMulCLM L₂ R₂ = twoSidedMulCLM (L₁ * L₂) (R₂ * R₁) := by
  ext Z : 1
  change twoSidedMulCLM L₁ R₁ (twoSidedMulCLM L₂ R₂ Z) = twoSidedMulCLM (L₁ * L₂) (R₂ * R₁) Z
  simp only [twoSidedMulCLM_apply, mul_assoc]

/-- Adjoint of two-sided matrix multiplication:
`(twoSidedMulCLM L R)† = twoSidedMulCLM (star L) (star R)`. -/
theorem adjoint_twoSidedMulCLM {d : Type*} [Fintype d] [DecidableEq d] (L R : HSMatrix d) :
    ContinuousLinearMap.adjoint (twoSidedMulCLM L R) = twoSidedMulCLM (star L) (star R) := by
  ext Y : 1; refine ext_inner_left ℂ fun Z ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, twoSidedMulCLM_apply, twoSidedMulCLM_apply]
  calc
    inner ℂ (L * Z * R) Y = inner ℂ (L * Z) (Y * star R) := HSMatrix.inner_mul_right _ _ _
    _ = inner ℂ Z (star L * (Y * star R)) := HSMatrix.inner_mul_left _ _ _
    _ = inner ℂ Z (star L * Y * star R) := by rw [mul_assoc]

/-- Bilinear bounded map `(L, R) ↦ twoSidedMulCLM L R` for measurability transfer. -/
def twoSidedMulBilin (d : Type*) [Fintype d] [DecidableEq d] :
    HSMatrix d →L[ℂ] HSMatrix d →L[ℂ] (HSMatrix d →L[ℂ] HSMatrix d) :=
  LinearMap.mkContinuous₂
    { toFun := fun l ↦
        { toFun := fun r ↦ twoSidedMulCLM l r
          map_add' := fun r₁ r₂ ↦ by ext Z; simp [mul_add]
          map_smul' := fun c r ↦ by ext Z; simp }
      map_add' := fun l₁ l₂ ↦ by ext r Z; simp [add_mul]
      map_smul' := fun c l ↦ by ext r Z; simp }
    1 fun l r ↦ by rw [one_mul]; exact norm_twoSidedMulCLM_le l r

/-- Evaluation of `twoSidedMulBilin`. -/
@[simp]
theorem twoSidedMulBilin_apply {d : Type*} [Fintype d] [DecidableEq d] (L R : HSMatrix d) :
    twoSidedMulBilin d L R = twoSidedMulCLM L R := (rfl)

end BasicOperators

/-! ### Symmetrized anticommutator `T_{F,φ}`, eigenvectors, and Loewner spectral bounds -/

section SymAnticommOp

/-- Symmetrized anticommutator operator `T_{F,φ}(Z) = (cos φ / 2) (F * Z + Z * F)` on
`HSMatrix d` (`main.tex`, line 641). -/
def symAnticommOp {d : Type*} [Fintype d] [DecidableEq d]
    (F : Matrix d d ℂ) (φ : ℝ) : HSMatrix d →L[ℂ] HSMatrix d :=
  ((Real.cos φ / 2 : ℝ) : ℂ) • (twoSidedMulCLM ⟨F⟩ 1 + twoSidedMulCLM 1 ⟨F⟩)

/-- Definition lemma for `symAnticommOp`. -/
theorem symAnticommOp_def {d : Type*} [Fintype d] [DecidableEq d]
    (F : Matrix d d ℂ) (φ : ℝ) :
    symAnticommOp F φ =
      ((Real.cos φ / 2 : ℝ) : ℂ) • (twoSidedMulCLM ⟨F⟩ 1 + twoSidedMulCLM 1 ⟨F⟩) := (rfl)

/-- Pointwise action of `symAnticommOp`: `T_{F,φ}(Z) = (cos φ / 2) • (⟨F⟩ * Z + Z * ⟨F⟩)`. -/
@[simp]
theorem symAnticommOp_apply {d : Type*} [Fintype d] [DecidableEq d]
    (F : Matrix d d ℂ) (φ : ℝ) (Z : HSMatrix d) :
    symAnticommOp F φ Z = ((Real.cos φ / 2 : ℝ) : ℂ) • (⟨F⟩ * Z + Z * ⟨F⟩) := by
  rw [symAnticommOp_def, smul_apply, add_apply,
    twoSidedMulCLM_apply, twoSidedMulCLM_apply, mul_one, one_mul]

/-- `symAnticommOp F φ` is self-adjoint on `HSMatrix d` whenever `F` is Hermitian. -/
theorem isSelfAdjoint_symAnticommOp {d : Type*} [Fintype d] [DecidableEq d]
    {F : Matrix d d ℂ} (hF : F.IsHermitian) (φ : ℝ) :
    IsSelfAdjoint (symAnticommOp F φ) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro Y Z
  simp only [ContinuousLinearMap.coe_coe, symAnticommOp_apply, inner_smul_left, inner_smul_right,
    inner_add_left, inner_add_right, Complex.conj_ofReal]
  have hstar : star (⟨F⟩ : HSMatrix d) = ⟨F⟩ := by apply HSMatrix.ext; exact hF.eq
  rw [HSMatrix.inner_mul_left, HSMatrix.inner_mul_right, hstar]

/-- Outer-product eigenvector identity (`main.tex`, line 645): if `F` is Hermitian with
eigenpairs `F *ᵥ v = μ • v` and `F *ᵥ w = ν • w` (`μ, ν : ℝ`), then `v wᴴ` is an eigenvector of
`symAnticommOp F φ` with eigenvalue `(cos φ / 2) * (μ + ν)`. -/
theorem symAnticommOp_eigenvector {d : Type*} [Fintype d] [DecidableEq d]
    {F : Matrix d d ℂ} (hF : F.IsHermitian) {μ ν : ℝ} {v w : d → ℂ}
    (hv : F *ᵥ v = (μ : ℂ) • v) (hw : F *ᵥ w = (ν : ℂ) • w) (φ : ℝ) :
    symAnticommOp F φ ⟨Matrix.vecMulVec v (star w)⟩ =
      ((Real.cos φ / 2 * (μ + ν) : ℝ) : ℂ) • ⟨Matrix.vecMulVec v (star w)⟩ := by
  rw [symAnticommOp_apply]
  apply HSMatrix.ext
  rw [HSMatrix.toMatrix_smul, HSMatrix.toMatrix_smul, HSMatrix.toMatrix_add,
    HSMatrix.toMatrix_mul, HSMatrix.toMatrix_mul]
  have hleft : F * Matrix.vecMulVec v (star w) = (μ : ℂ) • Matrix.vecMulVec v (star w) := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.smul_apply,
      smul_eq_mul]
    have hmul : ∑ x : d, F a x * (v x * star (w b)) = (∑ x : d, F a x * v x) * star (w b) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ ↦ by ring
    have hfa : ∑ x : d, F a x * v x = (μ : ℂ) * v a := by
      have := congrFun hv a; simpa [Matrix.mulVec, dotProduct] using this
    rw [hmul, hfa]; ring
  have hright : Matrix.vecMulVec v (star w) * F = (ν : ℂ) • Matrix.vecMulVec v (star w) := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.smul_apply,
      smul_eq_mul]
    have hmul : ∑ x : d, v a * star (w x) * F x b = v a * ∑ x : d, star (w x) * F x b := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ by ring
    have hfb : ∑ x : d, star (w x) * F x b = (ν : ℂ) * star (w b) := by
      have hconj := congrArg star (congrFun hw b)
      have hdot : star (∑ x : d, F b x * w x) = (ν : ℂ) * star (w b) := by
        simpa [Matrix.mulVec, dotProduct, Complex.conj_ofReal] using hconj
      rw [star_sum] at hdot
      rw [← hdot]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hFx : F x b = star (F b x) := (hF.apply x b).symm
      rw [hFx, star_mul', mul_comm]
    rw [hmul, hfb]; ring
  rw [hleft, hright, ← add_smul, smul_smul]
  dsimp only
  push_cast
  ring_nf

/-- Spectral-basis outer-product eigenvectors (`main.tex`, line 645): the outer products
`v_i v_jᴴ` of the columns of `hF.eigenvectorUnitary` are unit-norm eigenvectors of
`symAnticommOp F φ` with eigenvalues `(cos φ / 2) * (hF.eigenvalues i + hF.eigenvalues j)`. -/
theorem symAnticommOp_eigenvector_unitary {d : Type*} [Fintype d] [DecidableEq d]
    {F : Matrix d d ℂ} (hF : F.IsHermitian) (φ : ℝ) (i j : d) :
    let U : Matrix d d ℂ := (hF.eigenvectorUnitary : Matrix d d ℂ)
    let Eij : HSMatrix d := ⟨Matrix.vecMulVec (fun a ↦ U a i) (star fun b ↦ U b j)⟩
    ‖Eij‖ = 1 ∧ Eij ≠ 0 ∧
      symAnticommOp F φ Eij =
        ((Real.cos φ / 2 * (hF.eigenvalues i + hF.eigenvalues j) : ℝ) : ℂ) • Eij := by
  intro U Eij
  have hUU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hF.eigenvectorUnitary
  have hspec : Uᴴ * F * U = Matrix.diagonal (RCLike.ofReal ∘ hF.eigenvalues) := by
    conv_lhs => rw [hF.spectral_theorem, Unitary.conjStarAlgAut_apply]
    change Uᴴ * (U * Matrix.diagonal (RCLike.ofReal ∘ hF.eigenvalues) * Uᴴ) * U = _
    calc
      Uᴴ * (U * Matrix.diagonal (RCLike.ofReal ∘ hF.eigenvalues) * Uᴴ) * U =
          (Uᴴ * U) * Matrix.diagonal (RCLike.ofReal ∘ hF.eigenvalues) * (Uᴴ * U) := by
        simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (RCLike.ofReal ∘ hF.eigenvalues) := by
        rw [hUU, Matrix.one_mul, Matrix.mul_one]
  have heig_col (k : d) : F *ᵥ (fun a ↦ U a k) = (hF.eigenvalues k : ℂ) • (fun a ↦ U a k) := by
    have hFU : F * U = U * Matrix.diagonal (RCLike.ofReal ∘ hF.eigenvalues) := by
      have hU_mul : U * Uᴴ = 1 := Unitary.coe_mul_star_self hF.eigenvectorUnitary
      calc
        F * U = U * (Uᴴ * F * U) := by
          simp only [← Matrix.mul_assoc, hU_mul, Matrix.one_mul]
        _ = U * Matrix.diagonal (RCLike.ofReal ∘ hF.eigenvalues) := by rw [hspec]
    ext a
    have h1 := congrFun (congrFun hFU a) k
    rw [Matrix.mul_apply, Matrix.mul_diagonal] at h1
    simpa [Matrix.mulVec, dotProduct, mul_comm (U a k)] using h1
  have hcol_norm_sq (k : d) : ∑ a : d, ‖U a k‖ ^ 2 = 1 := by
    have h1 := congrArg Complex.re (congrFun (congrFun hUU k) k)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def,
      Complex.re_sum, Matrix.one_apply_eq, Complex.one_re] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hnorm : ‖Eij‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [one_pow, HSMatrix.norm_sq_eq_sum]
    calc
      ∑ a : d, ∑ b : d, ‖Eij.toMatrix a b‖ ^ 2 =
          ∑ a : d, ∑ b : d, ‖U a i‖ ^ 2 * ‖U b j‖ ^ 2 := by
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        dsimp [Eij]
        rw [Matrix.vecMulVec_apply, Pi.star_apply, norm_mul, norm_star, mul_pow]
      _ = (∑ a : d, ‖U a i‖ ^ 2) * (∑ b : d, ‖U b j‖ ^ 2) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ ↦ (Finset.mul_sum _ _ _).symm
      _ = 1 := by rw [hcol_norm_sq i, hcol_norm_sq j, mul_one]
  refine ⟨hnorm, norm_ne_zero_iff.mp (by rw [hnorm]; exact one_ne_zero),
    symAnticommOp_eigenvector hF (heig_col i) (heig_col j) φ⟩

private lemma hermitian_eigenvalues_bounds {d : Type*} [Fintype d] [DecidableEq d]
    {F : Matrix d d ℂ} (hF : F.IsHermitian) {a b : ℝ}
    (ha : (a : ℂ) • (1 : Matrix d d ℂ) ≤ F) (hb : F ≤ (b : ℂ) • (1 : Matrix d d ℂ)) (i : d) :
    a ≤ hF.eigenvalues i ∧ hF.eigenvalues i ≤ b := by
  let U : Matrix d d ℂ := (hF.eigenvectorUnitary : Matrix d d ℂ)
  have hUU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hF.eigenvectorUnitary
  have hspec : Uᴴ * F * U = Matrix.diagonal (RCLike.ofReal ∘ hF.eigenvalues) := by
    conv_lhs => rw [hF.spectral_theorem, Unitary.conjStarAlgAut_apply]
    change Uᴴ * (U * Matrix.diagonal (RCLike.ofReal ∘ hF.eigenvalues) * Uᴴ) * U = _
    calc
      Uᴴ * (U * Matrix.diagonal (RCLike.ofReal ∘ hF.eigenvalues) * Uᴴ) * U =
          (Uᴴ * U) * Matrix.diagonal (RCLike.ofReal ∘ hF.eigenvalues) * (Uᴴ * U) := by
        simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (RCLike.ofReal ∘ hF.eigenvalues) := by
        rw [hUU, Matrix.one_mul, Matrix.mul_one]
  have hdiag_quad (M : Matrix d d ℂ) (hM : M.PosSemidef) : 0 ≤ ((Uᴴ * M * U) i i).re := by
    have hq := (Complex.nonneg_iff.mp ((hM.conjTranspose_mul_mul_same U).2 (Finsupp.single i 1))).1
    simpa [Finsupp.single_apply] using hq
  have ha_entry : ((Uᴴ * (F - (a : ℂ) • 1) * U) i i).re = hF.eigenvalues i - a := by
    have hsub : Uᴴ * (F - (a : ℂ) • 1) * U = Uᴴ * F * U - (a : ℂ) • (Uᴴ * U) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    rw [hsub, hspec, hUU]; simp
  have hb_entry : ((Uᴴ * ((b : ℂ) • 1 - F) * U) i i).re = b - hF.eigenvalues i := by
    have hsub : Uᴴ * ((b : ℂ) • 1 - F) * U = (b : ℂ) • (Uᴴ * U) - Uᴴ * F * U := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    rw [hsub, hspec, hUU]; simp
  have h1 := hdiag_quad (F - (a : ℂ) • 1) ha
  have h2 := hdiag_quad ((b : ℂ) • 1 - F) hb
  rw [ha_entry] at h1; rw [hb_entry] at h2
  exact ⟨sub_nonneg.mp h1, sub_nonneg.mp h2⟩

/-- Loewner spectral sandwich for the symmetrized anticommutator (`main.tex`, line 645):
if `F` is Hermitian with `a I_d ⪯ F ⪯ b I_d` and `cos φ ≥ 0`, then
`(cos φ · a) I ⪯ T_{F,φ} ⪯ (cos φ · b) I` in `HSMatrix d →L[ℂ] HSMatrix d`. -/
theorem symAnticommOp_loewner_bounds {d : Type*} [Fintype d] [DecidableEq d]
    {F : Matrix d d ℂ} (hF : F.IsHermitian) {a b : ℝ}
    (ha : (a : ℂ) • (1 : Matrix d d ℂ) ≤ F) (hb : F ≤ (b : ℂ) • (1 : Matrix d d ℂ))
    {φ : ℝ} (hcos : 0 ≤ Real.cos φ) :
    ((Real.cos φ * a : ℝ) : ℂ) • (1 : HSMatrix d →L[ℂ] HSMatrix d) ≤ symAnticommOp F φ ∧
      symAnticommOp F φ ≤ ((Real.cos φ * b : ℝ) : ℂ) • (1 : HSMatrix d →L[ℂ] HSMatrix d) := by
  let U : Matrix d d ℂ := (hF.eigenvectorUnitary : Matrix d d ℂ)
  let D : Matrix d d ℂ := Matrix.diagonal (RCLike.ofReal ∘ hF.eigenvalues)
  have hUU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hF.eigenvectorUnitary
  have hUU' : U * Uᴴ = 1 := Unitary.coe_mul_star_self hF.eigenvectorUnitary
  have hspec : F = U * D * Uᴴ := by
    conv_lhs => rw [hF.spectral_theorem, Unitary.conjStarAlgAut_apply]
    simp [U, D, Matrix.star_eq_conjTranspose]
  have hunit_tr (A B : Matrix d d ℂ) :
      Matrix.trace ((U * A * Uᴴ) * (U * B * Uᴴ)) = Matrix.trace (A * B) := by
    have hassoc : (U * A * Uᴴ) * (U * B * Uᴴ) = (U * (A * (Uᴴ * U) * B)) * Uᴴ := by
      simp only [Matrix.mul_assoc]
    rw [hassoc, Matrix.trace_mul_comm _ Uᴴ]
    have hassoc2 : Uᴴ * (U * (A * (Uᴴ * U) * B)) = (Uᴴ * U) * (A * (Uᴴ * U) * B) := by
      simp only [Matrix.mul_assoc]
    rw [hassoc2, hUU, Matrix.one_mul, Matrix.mul_one]
  have hquad_eq (Z : HSMatrix d) :
      inner ℂ (symAnticommOp F φ Z) Z =
        ∑ i : d, ∑ j : d,
          ((Real.cos φ * ((hF.eigenvalues i + hF.eigenvalues j) / 2) : ℝ) : ℂ) *
            ((‖(Uᴴ * Z.toMatrix * U) i j‖ ^ 2 : ℝ) : ℂ) := by
    set W : Matrix d d ℂ := Uᴴ * Z.toMatrix * U
    have hZW : Z.toMatrix = U * W * Uᴴ := by
      calc
        Z.toMatrix = (U * Uᴴ) * Z.toMatrix * (U * Uᴴ) := by
          rw [hUU', Matrix.one_mul, Matrix.mul_one]
        _ = U * W * Uᴴ := by simp only [W, Matrix.mul_assoc]
    have hZstar : Z.toMatrixᴴ = U * Wᴴ * Uᴴ := by
      rw [hZW, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    have htr : Matrix.trace ((F * Z.toMatrix + Z.toMatrix * F)ᴴ * Z.toMatrix) =
        Matrix.trace (Wᴴ * (D * W + W * D)) := by
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hF.eq,
        hZstar, hZW, hspec]
      have h1 : U * Wᴴ * Uᴴ * (U * D * Uᴴ) = U * (Wᴴ * D) * Uᴴ := by
        calc
          _ = U * Wᴴ * (Uᴴ * U) * D * Uᴴ := by simp only [Matrix.mul_assoc]
          _ = U * (Wᴴ * D) * Uᴴ := by rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      have h2 : U * D * Uᴴ * (U * Wᴴ * Uᴴ) = U * (D * Wᴴ) * Uᴴ := by
        calc
          _ = U * D * (Uᴴ * U) * Wᴴ * Uᴴ := by simp only [Matrix.mul_assoc]
          _ = U * (D * Wᴴ) * Uᴴ := by rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      calc
        Matrix.trace ((U * Wᴴ * Uᴴ * (U * D * Uᴴ) + U * D * Uᴴ * (U * Wᴴ * Uᴴ)) * (U * W * Uᴴ)) =
            Matrix.trace ((U * (Wᴴ * D + D * Wᴴ) * Uᴴ) * (U * W * Uᴴ)) := by
          rw [h1, h2, ← Matrix.add_mul, ← Matrix.mul_add]
        _ = Matrix.trace ((Wᴴ * D + D * Wᴴ) * W) := hunit_tr _ _
        _ = Matrix.trace (Wᴴ * (D * W + W * D)) := by
          rw [add_mul, mul_add, mul_assoc Wᴴ D W, mul_assoc D Wᴴ W, Matrix.trace_add,
            Matrix.trace_add, Matrix.trace_mul_comm D (Wᴴ * W), ← mul_assoc Wᴴ W D, add_comm]
    have hentry (i j : d) :
        (D * W + W * D) i j = ((hF.eigenvalues i + hF.eigenvalues j : ℝ) : ℂ) * W i j := by
      simp only [D, Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Function.comp_apply,
        RCLike.ofReal_eq_complex_ofReal]; push_cast; ring
    rw [symAnticommOp_apply, inner_smul_left, HSMatrix.inner_eq_trace, HSMatrix.toMatrix_add,
      HSMatrix.toMatrix_mul, HSMatrix.toMatrix_mul, htr,
      HSMatrix.trace_conjTranspose_mul_eq_sum ⟨W⟩ ⟨D * W + W * D⟩, Complex.conj_ofReal]
    simp only [hentry, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hconj : star (W i j) * W i j = ((‖W i j‖ ^ 2 : ℝ) : ℂ) := by
      change starRingEnd ℂ (W i j) * W i j = _; rw [RCLike.conj_mul]; norm_cast
    calc
      ((Real.cos φ / 2 : ℝ) : ℂ) * (star (W i j) *
          (((hF.eigenvalues i + hF.eigenvalues j : ℝ) : ℂ) * W i j)) =
          ((Real.cos φ * ((hF.eigenvalues i + hF.eigenvalues j) / 2) : ℝ) : ℂ) *
            (star (W i j) * W i j) := by push_cast; ring
      _ = ((Real.cos φ * ((hF.eigenvalues i + hF.eigenvalues j) / 2) : ℝ) : ℂ) *
            ((‖W i j‖ ^ 2 : ℝ) : ℂ) := by rw [hconj]
  have hnorm_eq (Z : HSMatrix d) :
      inner ℂ Z Z = ∑ i : d, ∑ j : d, ((‖(Uᴴ * Z.toMatrix * U) i j‖ ^ 2 : ℝ) : ℂ) := by
    set W : Matrix d d ℂ := Uᴴ * Z.toMatrix * U
    have hZW : Z.toMatrix = U * W * Uᴴ := by
      calc
        Z.toMatrix = (U * Uᴴ) * Z.toMatrix * (U * Uᴴ) := by
          rw [hUU', Matrix.one_mul, Matrix.mul_one]
        _ = U * W * Uᴴ := by simp only [W, Matrix.mul_assoc]
    have hZstar : Z.toMatrixᴴ = U * Wᴴ * Uᴴ := by
      rw [hZW, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [HSMatrix.inner_eq_trace, hZstar, hZW, hunit_tr,
      HSMatrix.trace_conjTranspose_mul_eq_sum ⟨W⟩ ⟨W⟩]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    change starRingEnd ℂ (W i j) * W i j = _; rw [RCLike.conj_mul]; norm_cast
  have hre_quad (Z : HSMatrix d) : (inner ℂ (symAnticommOp F φ Z) Z).re =
      ∑ i : d, ∑ j : d,
        Real.cos φ * ((hF.eigenvalues i + hF.eigenvalues j) / 2) *
          ‖(Uᴴ * Z.toMatrix * U) i j‖ ^ 2 := by
    rw [hquad_eq]; simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
  have hre_norm (Z : HSMatrix d) : (inner ℂ Z Z).re =
      ∑ i : d, ∑ j : d, ‖(Uᴴ * Z.toMatrix * U) i j‖ ^ 2 := by
    rw [hnorm_eq]; simp only [Complex.re_sum, Complex.ofReal_re]
  have hsa_scalar (r : ℝ) : IsSelfAdjoint ((r : ℂ) • (1 : HSMatrix d →L[ℂ] HSMatrix d)) := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff', map_smulₛₗ, Complex.conj_ofReal,
      ContinuousLinearMap.adjoint_one]
  refine ⟨?_, ?_⟩
  · rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_iff']
    refine ⟨(isSelfAdjoint_symAnticommOp hF φ).sub (hsa_scalar _), fun Z ↦ ?_⟩
    rw [sub_apply, smul_apply, one_apply_eq_self, inner_sub_left,
      inner_smul_left, Complex.conj_ofReal]
    refine Complex.nonneg_iff.mpr ⟨?_, ?_⟩
    · rw [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        hre_quad, hre_norm]; simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
      have hi := (hermitian_eigenvalues_bounds hF ha hb i).1
      have hj := (hermitian_eigenvalues_bounds hF ha hb j).1
      have h1 : 0 ≤ Real.cos φ * ((hF.eigenvalues i + hF.eigenvalues j) / 2 - a) :=
        mul_nonneg hcos (by linarith)
      have h2 : 0 ≤ Real.cos φ * ((hF.eigenvalues i + hF.eigenvalues j) / 2 - a) *
          ‖(Uᴴ * Z.toMatrix * U) i j‖ ^ 2 :=
        mul_nonneg h1 (sq_nonneg _)
      linarith
    · rw [hquad_eq, hnorm_eq]
      simp only [Complex.sub_im, Complex.mul_im, Complex.im_sum, Complex.ofReal_im,
        Complex.ofReal_re, mul_zero, zero_mul, add_zero, Finset.sum_const_zero, sub_self]
  · rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_iff']
    refine ⟨(hsa_scalar _).sub (isSelfAdjoint_symAnticommOp hF φ), fun Z ↦ ?_⟩
    rw [sub_apply, smul_apply, one_apply_eq_self, inner_sub_left,
      inner_smul_left, Complex.conj_ofReal]
    refine Complex.nonneg_iff.mpr ⟨?_, ?_⟩
    · rw [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        hre_quad, hre_norm]; simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
      have hi := (hermitian_eigenvalues_bounds hF ha hb i).2
      have hj := (hermitian_eigenvalues_bounds hF ha hb j).2
      have h1 : 0 ≤ Real.cos φ * (b - (hF.eigenvalues i + hF.eigenvalues j) / 2) :=
        mul_nonneg hcos (by linarith)
      have h2 : 0 ≤ Real.cos φ * (b - (hF.eigenvalues i + hF.eigenvalues j) / 2) *
          ‖(Uᴴ * Z.toMatrix * U) i j‖ ^ 2 :=
        mul_nonneg h1 (sq_nonneg _)
      linarith
    · rw [hquad_eq, hnorm_eq]
      simp only [Complex.sub_im, Complex.mul_im, Complex.im_sum, Complex.ofReal_im,
        Complex.ofReal_re, mul_zero, zero_mul, add_zero, Finset.sum_const_zero, sub_self]

end SymAnticommOp

end

end Papers.arxiv_2609_23098
