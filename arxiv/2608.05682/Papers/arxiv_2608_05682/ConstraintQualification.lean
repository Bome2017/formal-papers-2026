module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanming Su, Yukuan Hu, Xin Liu, Guanghui
   Hu, "A Damped Subspace Splitting Algorithm for Constrained Density Functional Theory",
   arXiv:2608.05682v1, https://arxiv.org/abs/2608.05682v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_05682.Formulation
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Riemannian LICQ, Closed-Form Projections, and KKT Necessity

Formalization in Lean 4 under standard Lean axioms of the Riemannian linear independence constraint
qualification (LICQ), the standing blanket assumption, invertibility of the constraint Gram matrix,
closed-form tangent and affine projections, and KKT stationarity necessity for local minimizers of
the discretized CDFT problem in `arXiv:2608.05682`.

## Main declarations

- **Riemannian LICQ & Gram matrix**: `IsRiemannianLICQAt`, `HasBlanketAssumption`,
  `constraintGramMatrix`, `posDef_constraintGramMatrix_iff_linearIndependent`,
  `isUnit_constraintGramMatrix_iff_linearIndependent`,
  `isUnit_constraintGramMatrix_of_isRiemannianLICQAt`,
  `isUnit_constraintGramMatrix_of_hasBlanketAssumption`.
- **Closed-form tangent & affine projections**: `projConstraintTangent`, `projMultiplierVec`,
  `constraintGramMatrix_mulVec_projMultiplierVec`,
  `eq_projMultiplierVec_of_constraintGramMatrix_mulVec_eq`,
  `projConstraintTangent_eq_add_sum_projMultiplierVec`, `projConstraintAffine`,
  `projConstraintAffine_mem`, `norm_sub_projConstraintAffine_le`,
  `projConstraintAffine_eq_add_sum_of_linearIndependent`.
- **Intrinsic KKT necessity**: `isCDFTKKTPoint_of_isLocalMinOn_of_differentiableAt`,
  `isCDFTKKTPoint_of_isLocalMinOn`, `isCDFTKKTPoint_of_isLocalMinOn_of_hasBlanketAssumption`.

## Source correspondence

`main.tex` (`arXiv:2608.05682`): `\label{asp:LICQ}`,
`\label{eqn:projection linear system}`.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Matrix Matrix.Norms.Frobenius RealInnerProductSpace Topology

namespace Papers.arxiv_2608_05682

/-! ### 1. Riemannian LICQ, Constraint Gram Matrix, and Closed-Form Projections -/

section LICQAndProjections

variable {n p m : ℕ}

/-- Riemannian LICQ at `X`: linear independence of `{(I_n - X Xᵀ) W_j X}` in `ℝ^{n × p}`. -/
def IsRiemannianLICQAt (W : Fin m → Matrix.SymmFrobenius (Fin n))
    (X : Matrix (Fin n) (Fin p) ℝ) : Prop :=
  LinearIndependent ℝ (fun j ↦ Matrix.orthonormalComplProjMat X * (W j).toMatrix * X)

/-- Definitional expansion of `IsRiemannianLICQAt`. -/
theorem isRiemannianLICQAt_def (W : Fin m → Matrix.SymmFrobenius (Fin n)) :
    IsRiemannianLICQAt (p := p) W = fun X ↦ LinearIndependent ℝ
      (fun j ↦ Matrix.orthonormalComplProjMat X * (W j).toMatrix * X) := rfl

/-- Characterization of `IsRiemannianLICQAt`. -/
@[simp, grind =] theorem isRiemannianLICQAt_iff (W : Fin m → Matrix.SymmFrobenius (Fin n))
    (X : Matrix (Fin n) (Fin p) ℝ) : IsRiemannianLICQAt W X ↔ LinearIndependent ℝ
    (fun j ↦ Matrix.orthonormalComplProjMat X * (W j).toMatrix * X) := Iff.rfl

/-- Orthogonal right-rotation invariance of `IsRiemannianLICQAt`. -/
theorem isRiemannianLICQAt_mul_orthogonal (W : Fin m → Matrix.SymmFrobenius (Fin n))
    (X : Matrix (Fin n) (Fin p) ℝ) {Q : Matrix (Fin p) (Fin p) ℝ}
    (hQ : Q ∈ Matrix.stiefelMatrixSet (Fin p) (Fin p)) :
    IsRiemannianLICQAt W (X * Q) ↔ IsRiemannianLICQAt W X := by
  have hQQt := mul_eq_one_comm.mp (Matrix.isOrthonormalCols_iff.mp hQ)
  have hP : Matrix.orthonormalComplProjMat (X * Q) = Matrix.orthonormalComplProjMat X := by
    rw [Matrix.orthonormalComplProjMat_def, Matrix.orthonormalComplProjMat_def,
      Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q Qᵀ Xᵀ, hQQt, Matrix.one_mul]
  rw [isRiemannianLICQAt_iff, isRiemannianLICQAt_iff, Fintype.linearIndependent_iff,
    Fintype.linearIndependent_iff]
  refine ⟨fun h c hc ↦ h c ?_, fun h c hc ↦ h c ?_⟩
  · simpa [Matrix.sum_mul, hP, Matrix.smul_mul, Matrix.mul_assoc] using congrArg (· * Q) hc
  · simpa [Matrix.sum_mul, hP, Matrix.smul_mul, Matrix.mul_assoc, hQQt] using congrArg (· * Qᵀ) hc

/-- Blanket assumption: `(cdftFeasibleSet (p := p) W b).Nonempty` and LICQ at local minimizers. -/
def HasBlanketAssumption (p : ℕ) (f : Matrix.SymmFrobenius (Fin n) → ℝ)
    (W : Fin m → Matrix.SymmFrobenius (Fin n)) (b : Fin m → ℝ) : Prop :=
  (cdftFeasibleSet (p := p) W b).Nonempty ∧ ∀ X : Matrix (Fin n) (Fin p) ℝ,
    IsLocalMinOn (fun U ↦ f (symmProjector U)) (cdftFeasibleSet W b) X →
      X ∈ cdftFeasibleSet W b → IsRiemannianLICQAt W X

/-- Definitional expansion of `HasBlanketAssumption`. -/
theorem hasBlanketAssumption_def (p : ℕ) (f : Matrix.SymmFrobenius (Fin n) → ℝ)
    (W : Fin m → Matrix.SymmFrobenius (Fin n)) : HasBlanketAssumption p f W = fun b ↦
    (cdftFeasibleSet (p := p) W b).Nonempty ∧ ∀ X : Matrix (Fin n) (Fin p) ℝ,
      IsLocalMinOn (fun U ↦ f (symmProjector U)) (cdftFeasibleSet W b) X →
        X ∈ cdftFeasibleSet W b → IsRiemannianLICQAt W X := rfl

/-- Characterization of `HasBlanketAssumption`. -/
@[simp, grind =] theorem hasBlanketAssumption_iff (p : ℕ) (f : Matrix.SymmFrobenius (Fin n) → ℝ)
    (W : Fin m → Matrix.SymmFrobenius (Fin n)) (b : Fin m → ℝ) :
    HasBlanketAssumption p f W b ↔ (cdftFeasibleSet (p := p) W b).Nonempty ∧
      ∀ X : Matrix (Fin n) (Fin p) ℝ, IsLocalMinOn (fun U ↦ f (symmProjector U))
        (cdftFeasibleSet W b) X → X ∈ cdftFeasibleSet W b → IsRiemannianLICQAt W X := Iff.rfl

/-- Constraint Gram matrix $M \in \mathbb{R}^{m \times m}$ with $M_{ij} = \mathrm{Tr}(W_i W_j)$. -/
def constraintGramMatrix (W : Fin m → Matrix.SymmFrobenius (Fin n)) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ ((W i).toMatrix * (W j).toMatrix).trace

/-- Definitional expansion of `constraintGramMatrix`. -/
theorem constraintGramMatrix_def (W : Fin m → Matrix.SymmFrobenius (Fin n)) :
    constraintGramMatrix W = Matrix.of fun i j ↦ ((W i).toMatrix * (W j).toMatrix).trace := rfl

/-- Entrywise formula for `constraintGramMatrix`. -/
@[simp, grind =] theorem constraintGramMatrix_apply (W : Fin m → Matrix.SymmFrobenius (Fin n))
    (i j : Fin m) : constraintGramMatrix W i j = ((W i).toMatrix * (W j).toMatrix).trace := rfl

/-- `constraintGramMatrix W` equals `Matrix.gram ℝ W`. -/
theorem constraintGramMatrix_eq_gram (W : Fin m → Matrix.SymmFrobenius (Fin n)) :
    constraintGramMatrix W = Matrix.gram ℝ W := by
  ext i j
  rw [constraintGramMatrix_apply, Matrix.gram_apply, Matrix.SymmFrobenius.inner_eq_trace_mul]

/-- Positive semidefiniteness of `constraintGramMatrix W`. -/
theorem posSemidef_constraintGramMatrix (W : Fin m → Matrix.SymmFrobenius (Fin n)) :
    (constraintGramMatrix W).PosSemidef :=
  (constraintGramMatrix_eq_gram W).symm ▸ Matrix.posSemidef_gram ℝ W

/-- Positive definiteness of `constraintGramMatrix W` iff `W` is linearly independent. -/
theorem posDef_constraintGramMatrix_iff_linearIndependent
    (W : Fin m → Matrix.SymmFrobenius (Fin n)) : (constraintGramMatrix W).PosDef ↔
    LinearIndependent ℝ W := (constraintGramMatrix_eq_gram W).symm ▸
  Matrix.posDef_gram_iff_linearIndependent

/-- Invertibility of `constraintGramMatrix W` iff `W` is linearly independent. -/
theorem isUnit_constraintGramMatrix_iff_linearIndependent
    (W : Fin m → Matrix.SymmFrobenius (Fin n)) :
    IsUnit (constraintGramMatrix W) ↔ LinearIndependent ℝ W := by
  refine ⟨fun hunit ↦ ?_, fun hW ↦ ((posDef_constraintGramMatrix_iff_linearIndependent W).mpr
    hW).isUnit⟩
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hmul : constraintGramMatrix W *ᵥ c = 0 := by
    ext i; simp only [Matrix.mulVec, dotProduct, constraintGramMatrix_apply,
      ← Matrix.SymmFrobenius.inner_eq_trace_mul, Pi.zero_apply]
    simpa only [inner_sum, real_inner_smul_right, mul_comm, inner_zero_right] using
      congrArg (inner ℝ (W i)) hc
  exact congr_fun (Matrix.mulVec_injective_of_isUnit hunit (hmul.trans (Matrix.mulVec_zero _).symm))

/-- Riemannian LICQ at `X` implies linear independence of `{W_j}`. -/
theorem linearIndependent_of_isRiemannianLICQAt {W : Fin m → Matrix.SymmFrobenius (Fin n)}
    {X : Matrix (Fin n) (Fin p) ℝ} (hlicq : IsRiemannianLICQAt W X) : LinearIndependent ℝ W :=
  ((isRiemannianLICQAt_iff W X).mp hlicq).of_comp
    ({ toFun := fun M ↦ Matrix.orthonormalComplProjMat X * M.toMatrix * X
       map_add' := fun _ _ ↦ by rw [map_add, Matrix.mul_add, Matrix.add_mul]
       map_smul' := fun _ _ ↦ by rw [map_smul, Matrix.mul_smul, Matrix.smul_mul,
         RingHom.id_apply] } : Matrix.SymmFrobenius (Fin n) →ₗ[ℝ] Matrix (Fin n) (Fin p) ℝ)

/-- Riemannian LICQ at `X` implies invertibility of `constraintGramMatrix W`. -/
theorem isUnit_constraintGramMatrix_of_isRiemannianLICQAt {W : Fin m → Matrix.SymmFrobenius (Fin n)}
    {X : Matrix (Fin n) (Fin p) ℝ} (hlicq : IsRiemannianLICQAt W X) :
    IsUnit (constraintGramMatrix W) :=
  (isUnit_constraintGramMatrix_iff_linearIndependent W).mpr
    (linearIndependent_of_isRiemannianLICQAt hlicq)

/-- For continuous `f`, `HasBlanketAssumption p f W b` implies `IsUnit (constraintGramMatrix W)`. -/
theorem isUnit_constraintGramMatrix_of_hasBlanketAssumption {f : Matrix.SymmFrobenius (Fin n) → ℝ}
    {W : Fin m → Matrix.SymmFrobenius (Fin n)} {b : Fin m → ℝ} (hf : Continuous f)
    (hblanket : HasBlanketAssumption p f W b) : IsUnit (constraintGramMatrix W) := by
  obtain ⟨X, hX, hmin⟩ := exists_isMinOn_cdftFeasibleSet p W b hblanket.1 hf
  exact isUnit_constraintGramMatrix_of_isRiemannianLICQAt (hblanket.2 X hmin.isLocalMinOn hX)

/-- Orthogonal projection onto `constraintTangentSubspace W`. -/
def projConstraintTangent (W : Fin m → Matrix.SymmFrobenius (Fin n))
    (S : Matrix.SymmFrobenius (Fin n)) : Matrix.SymmFrobenius (Fin n) :=
  (constraintTangentSubspace W).starProjection S

/-- Definitional expansion of `projConstraintTangent`. -/
theorem projConstraintTangent_def (W : Fin m → Matrix.SymmFrobenius (Fin n))
    (S : Matrix.SymmFrobenius (Fin n)) :
    projConstraintTangent W S = (constraintTangentSubspace W).starProjection S := rfl

/-- `projConstraintTangent W S` belongs to `constraintTangentSubspace W`. -/
theorem projConstraintTangent_mem (W : Fin m → Matrix.SymmFrobenius (Fin n))
    (S : Matrix.SymmFrobenius (Fin n)) : projConstraintTangent W S ∈ constraintTangentSubspace W :=
  (constraintTangentSubspace W).starProjection_apply_mem S

/-- `S - projConstraintTangent W S` belongs to `constraintNormalSubspace W`. -/
theorem sub_projConstraintTangent_mem_normal (W : Fin m → Matrix.SymmFrobenius (Fin n))
    (S : Matrix.SymmFrobenius (Fin n)) :
    S - projConstraintTangent W S ∈ constraintNormalSubspace W := by
  rw [← orthogonal_constraintTangentSubspace_eq W]
  exact (constraintTangentSubspace W).sub_starProjection_mem_orthogonal S

/-- `projConstraintTangent W` fixes elements of `constraintTangentSubspace W`. -/
theorem projConstraintTangent_eq_self_of_mem (W : Fin m → Matrix.SymmFrobenius (Fin n))
    {Z : Matrix.SymmFrobenius (Fin n)} (hZ : Z ∈ constraintTangentSubspace W) :
    projConstraintTangent W Z = Z := (constraintTangentSubspace W).starProjection_eq_self_iff.mpr hZ

/-- Idempotency of `projConstraintTangent W`. -/
theorem projConstraintTangent_idempotent (W : Fin m → Matrix.SymmFrobenius (Fin n))
    (S : Matrix.SymmFrobenius (Fin n)) :
    projConstraintTangent W (projConstraintTangent W S) = projConstraintTangent W S :=
  projConstraintTangent_eq_self_of_mem W (projConstraintTangent_mem W S)

/-- Additivity of `projConstraintTangent W`. -/
theorem projConstraintTangent_add (W : Fin m → Matrix.SymmFrobenius (Fin n))
    (S₁ S₂ : Matrix.SymmFrobenius (Fin n)) : projConstraintTangent W (S₁ + S₂) =
    projConstraintTangent W S₁ + projConstraintTangent W S₂ :=
  map_add (constraintTangentSubspace W).starProjection S₁ S₂

/-- `projConstraintTangent W 0 = 0`. -/
@[simp] theorem projConstraintTangent_zero (W : Fin m → Matrix.SymmFrobenius (Fin n)) :
    projConstraintTangent W 0 = 0 := map_zero (constraintTangentSubspace W).starProjection

/-- Closed-form multiplier vector `-M⁻¹ c` solving `M μ = -c`, where `c_i = Tr(W_i S)`. -/
def projMultiplierVec (W : Fin m → Matrix.SymmFrobenius (Fin n))
    (S : Matrix.SymmFrobenius (Fin n)) : Fin m → ℝ :=
  -((constraintGramMatrix W)⁻¹ *ᵥ (fun i ↦ ((W i).toMatrix * S.toMatrix).trace))

/-- Definitional expansion of `projMultiplierVec`. -/
theorem projMultiplierVec_def (W : Fin m → Matrix.SymmFrobenius (Fin n)) : projMultiplierVec W =
    fun S ↦ -((constraintGramMatrix W)⁻¹ *ᵥ (fun i ↦ ((W i).toMatrix * S.toMatrix).trace)) := rfl

/-- Evaluation formula for `projMultiplierVec`. -/
@[simp, grind =] theorem projMultiplierVec_apply (W : Fin m → Matrix.SymmFrobenius (Fin n))
    (S : Matrix.SymmFrobenius (Fin n)) (j : Fin m) : projMultiplierVec W S j =
    -((constraintGramMatrix W)⁻¹ *ᵥ (fun i ↦ ((W i).toMatrix * S.toMatrix).trace)) j := rfl

/-- Under linear independence of `W`, `projMultiplierVec W S` solves `M *ᵥ μ = -c`. -/
theorem constraintGramMatrix_mulVec_projMultiplierVec {W : Fin m → Matrix.SymmFrobenius (Fin n)}
    (hW : LinearIndependent ℝ W) (S : Matrix.SymmFrobenius (Fin n)) :
    constraintGramMatrix W *ᵥ projMultiplierVec W S =
      -(fun i ↦ ((W i).toMatrix * S.toMatrix).trace) := by
  have hunit := (isUnit_constraintGramMatrix_iff_linearIndependent W).mpr hW
  rw [projMultiplierVec_def, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp hunit), Matrix.one_mulVec]

/-- Uniqueness of the solution to `constraintGramMatrix W *ᵥ μ = -c` under linear independence. -/
theorem eq_projMultiplierVec_of_constraintGramMatrix_mulVec_eq
    {W : Fin m → Matrix.SymmFrobenius (Fin n)} (hW : LinearIndependent ℝ W)
    (S : Matrix.SymmFrobenius (Fin n)) {μ : Fin m → ℝ}
    (hμ : constraintGramMatrix W *ᵥ μ = -(fun i ↦ ((W i).toMatrix * S.toMatrix).trace)) :
    μ = projMultiplierVec W S := Matrix.mulVec_injective_of_isUnit
  ((isUnit_constraintGramMatrix_iff_linearIndependent W).mpr hW)
  (hμ.trans (constraintGramMatrix_mulVec_projMultiplierVec hW S).symm)

/-- Closed-form tangent projection under linear independence of `W`. -/
theorem projConstraintTangent_eq_add_sum_projMultiplierVec
    {W : Fin m → Matrix.SymmFrobenius (Fin n)} (hW : LinearIndependent ℝ W)
    (S : Matrix.SymmFrobenius (Fin n)) :
    projConstraintTangent W S = S + ∑ j, projMultiplierVec W S j • W j := by
  refine Submodule.eq_starProjection_of_mem_orthogonal ?_ ?_
  · rw [mem_constraintTangentSubspace_iff_inner]; intro i
    have hi : ∑ j, projMultiplierVec W S j * inner ℝ (W i) (W j) =
        -((W i).toMatrix * S.toMatrix).trace := by
      simpa only [Matrix.mulVec, dotProduct, constraintGramMatrix_apply,
        Matrix.SymmFrobenius.inner_eq_trace_mul, mul_comm, Pi.neg_apply] using
        congr_fun (constraintGramMatrix_mulVec_projMultiplierVec hW S) i
    rw [inner_add_right, inner_sum]; simp_rw [real_inner_smul_right]
    rw [Matrix.SymmFrobenius.inner_eq_trace_mul, hi, add_neg_cancel]
  · rw [orthogonal_constraintTangentSubspace_eq W, mem_constraintNormalSubspace_iff_exists_coeffs]
    exact ⟨fun j ↦ -projMultiplierVec W S j, by simp⟩

/-- Euclidean projection onto `constraintAffineSet W b`, returning `Y₀` if empty. -/
def projConstraintAffine (W : Fin m → Matrix.SymmFrobenius (Fin n)) (b : Fin m → ℝ)
    (Y₀ : Matrix.SymmFrobenius (Fin n)) : Matrix.SymmFrobenius (Fin n) := @dite _
  (constraintAffineSet W b).Nonempty (Classical.propDecidable _)
  (fun h ↦ h.some + projConstraintTangent W (Y₀ - h.some)) (fun _ ↦ Y₀)

/-- Definitional expansion of `projConstraintAffine`. -/
theorem projConstraintAffine_def (W : Fin m → Matrix.SymmFrobenius (Fin n)) (b : Fin m → ℝ)
    (Y₀ : Matrix.SymmFrobenius (Fin n)) : projConstraintAffine W b Y₀ = @dite _
    (constraintAffineSet W b).Nonempty (Classical.propDecidable _)
    (fun h ↦ h.some + projConstraintTangent W (Y₀ - h.some)) (fun _ ↦ Y₀) := rfl

/-- Reference-point independence of `projConstraintAffine` on nonempty `constraintAffineSet W b`. -/
theorem projConstraintAffine_eq_of_mem (W : Fin m → Matrix.SymmFrobenius (Fin n)) (b : Fin m → ℝ)
    {Y_feas : Matrix.SymmFrobenius (Fin n)} (hY : Y_feas ∈ constraintAffineSet W b)
    (Y₀ : Matrix.SymmFrobenius (Fin n)) :
    projConstraintAffine W b Y₀ = Y_feas + projConstraintTangent W (Y₀ - Y_feas) := by
  have hne : (constraintAffineSet W b).Nonempty := ⟨Y_feas, hY⟩
  rw [projConstraintAffine_def, dite_eq_left_of_eq_true (eq_true hne), show Y₀ - Y_feas =
      (Y₀ - hne.some) + (hne.some - Y_feas) by abel, projConstraintTangent_add,
    projConstraintTangent_eq_self_of_mem W (sub_mem_constraintTangentSubspace_of_mem W b
      hne.some_mem hY)]; abel

/-- `projConstraintAffine W b Y₀` belongs to `constraintAffineSet W b` when nonempty. -/
theorem projConstraintAffine_mem (W : Fin m → Matrix.SymmFrobenius (Fin n)) (b : Fin m → ℝ)
    (hne : (constraintAffineSet W b).Nonempty) (Y₀ : Matrix.SymmFrobenius (Fin n)) :
    projConstraintAffine W b Y₀ ∈ constraintAffineSet W b := by
  rcases hne with ⟨Y_feas, hY⟩
  rw [projConstraintAffine_eq_of_mem W b hY Y₀, add_mem_constraintAffineSet_iff W b hY]
  exact projConstraintTangent_mem W (Y₀ - Y_feas)

/-- `projConstraintAffine W b` fixes every point in `constraintAffineSet W b`. -/
theorem projConstraintAffine_eq_self_of_mem (W : Fin m → Matrix.SymmFrobenius (Fin n))
    (b : Fin m → ℝ) {Y₀ : Matrix.SymmFrobenius (Fin n)} (hY₀ : Y₀ ∈ constraintAffineSet W b) :
    projConstraintAffine W b Y₀ = Y₀ := by
  rw [projConstraintAffine_eq_of_mem W b hY₀ Y₀, sub_self, projConstraintTangent_zero, add_zero]

/-- Idempotency of `projConstraintAffine W b`. -/
theorem projConstraintAffine_idempotent (W : Fin m → Matrix.SymmFrobenius (Fin n)) (b : Fin m → ℝ)
    (Y₀ : Matrix.SymmFrobenius (Fin n)) :
    projConstraintAffine W b (projConstraintAffine W b Y₀) = projConstraintAffine W b Y₀ := by
  classical
  by_cases hne : (constraintAffineSet W b).Nonempty
  · exact projConstraintAffine_eq_self_of_mem W b (projConstraintAffine_mem W b hne Y₀)
  · simp only [projConstraintAffine_def, dite_eq_right_of_eq_false (eq_false hne)]

/-- Pythagorean optimality identity for `projConstraintAffine W b`. -/
theorem norm_sub_sq_eq_projConstraintAffine (W : Fin m → Matrix.SymmFrobenius (Fin n))
    (b : Fin m → ℝ) (Y₀ : Matrix.SymmFrobenius (Fin n)) {Y : Matrix.SymmFrobenius (Fin n)}
    (hY : Y ∈ constraintAffineSet W b) : ‖Y₀ - Y‖ ^ 2 =
    ‖Y₀ - projConstraintAffine W b Y₀‖ ^ 2 + ‖projConstraintAffine W b Y₀ - Y‖ ^ 2 := by
  rw [projConstraintAffine_eq_of_mem W b hY Y₀, show Y₀ - (Y + projConstraintTangent W (Y₀ - Y)) =
      (Y₀ - Y) - projConstraintTangent W (Y₀ - Y) by abel, show (Y + projConstraintTangent W
      (Y₀ - Y)) - Y = projConstraintTangent W (Y₀ - Y) by abel]
  have horth := (constraintTangentSubspace W).starProjection_inner_eq_zero (Y₀ - Y)
    (projConstraintTangent W (Y₀ - Y)) (projConstraintTangent_mem W (Y₀ - Y))
  rw [show (constraintTangentSubspace W).starProjection (Y₀ - Y) =
    projConstraintTangent W (Y₀ - Y) from rfl] at horth
  have hsq := norm_add_sq_real ((Y₀ - Y) - projConstraintTangent W (Y₀ - Y))
    (projConstraintTangent W (Y₀ - Y))
  rw [sub_add_cancel, horth, mul_zero, add_zero] at hsq; exact hsq

/-- Best-approximation optimality of `projConstraintAffine W b`. -/
theorem norm_sub_projConstraintAffine_le (W : Fin m → Matrix.SymmFrobenius (Fin n))
    (b : Fin m → ℝ) (Y₀ : Matrix.SymmFrobenius (Fin n)) {Y : Matrix.SymmFrobenius (Fin n)}
    (hY : Y ∈ constraintAffineSet W b) : ‖Y₀ - projConstraintAffine W b Y₀‖ ≤ ‖Y₀ - Y‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sub_sq_eq_projConstraintAffine W b Y₀ hY]
  linarith [sq_nonneg ‖projConstraintAffine W b Y₀ - Y‖]

/-- Linear independence of `W` ensures `constraintAffineSet W b` is nonempty. -/
theorem constraintAffineSet_nonempty_of_linearIndependent
    {W : Fin m → Matrix.SymmFrobenius (Fin n)} (hW : LinearIndependent ℝ W) (b : Fin m → ℝ) :
    (constraintAffineSet W b).Nonempty := by
  have hunit := (isUnit_constraintGramMatrix_iff_linearIndependent W).mpr hW
  refine ⟨∑ j, ((constraintGramMatrix W)⁻¹ *ᵥ b) j • W j, (mem_constraintAffineSet_iff_inner W
    b).mpr fun i ↦ ?_⟩
  rw [inner_sum]; simp_rw [real_inner_smul_right, Matrix.SymmFrobenius.inner_eq_trace_mul]
  simpa [Matrix.mulVec, dotProduct, mul_comm] using congr_fun (show constraintGramMatrix W *ᵥ
    ((constraintGramMatrix W)⁻¹ *ᵥ b) = b by rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp hunit), Matrix.one_mulVec]) i

/-- Closed-form formula for `projConstraintAffine W b Y₀` when `W` is linearly independent. -/
theorem projConstraintAffine_eq_add_sum_of_linearIndependent
    {W : Fin m → Matrix.SymmFrobenius (Fin n)} (hW : LinearIndependent ℝ W) (b : Fin m → ℝ)
    (Y₀ : Matrix.SymmFrobenius (Fin n)) :
    projConstraintAffine W b Y₀ = Y₀ + ∑ j, (-((constraintGramMatrix W)⁻¹ *ᵥ
      (fun i ↦ ((W i).toMatrix * Y₀.toMatrix).trace - b i))) j • W j := by
  have hunit := (isUnit_constraintGramMatrix_iff_linearIndependent W).mpr hW
  let μ := -((constraintGramMatrix W)⁻¹ *ᵥ (fun i ↦ ((W i).toMatrix * Y₀.toMatrix).trace - b i))
  let Y_star := Y₀ + ∑ j, μ j • W j
  have hY_mem : Y_star ∈ constraintAffineSet W b := by
    rw [mem_constraintAffineSet_iff_inner]; intro i
    have hrow := congr_fun (show constraintGramMatrix W *ᵥ μ =
        -(fun k ↦ ((W k).toMatrix * Y₀.toMatrix).trace - b k) by dsimp [μ]; rw [Matrix.mulVec_neg,
      Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit),
      Matrix.one_mulVec]) i
    rw [inner_add_right, inner_sum]; simp_rw [real_inner_smul_right,
      Matrix.SymmFrobenius.inner_eq_trace_mul]
    rw [show ∑ j, μ j * ((W i).toMatrix * (W j).toMatrix).trace =
      -(((W i).toMatrix * Y₀.toMatrix).trace - b i) by
        simpa [Matrix.mulVec, dotProduct, mul_comm] using hrow]; ring
  have h0 : inner ℝ (Y₀ - Y_star) (Y_star - projConstraintAffine W b Y₀) = 0 := by
    rw [real_inner_comm]; exact (by rw [orthogonal_constraintTangentSubspace_eq W,
      mem_constraintNormalSubspace_iff_exists_coeffs]; exact ⟨fun j ↦ -μ j, by simp [Y_star]⟩ :
      Y₀ - Y_star ∈ (constraintTangentSubspace W)ᗮ) _ (sub_mem_constraintTangentSubspace_of_mem W
        b hY_mem (projConstraintAffine_mem W b
          (constraintAffineSet_nonempty_of_linearIndependent hW b) Y₀))
  have hsq := norm_add_sq_real (Y₀ - Y_star) (Y_star - projConstraintAffine W b Y₀)
  rw [show (Y₀ - Y_star) + (Y_star - projConstraintAffine W b Y₀) =
    Y₀ - projConstraintAffine W b Y₀ by abel, h0, mul_zero, add_zero] at hsq
  have hle := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
    (norm_sub_projConstraintAffine_le W b Y₀ hY_mem)
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith)))).symm

/-! ### 2. Intrinsic KKT Necessity via the Implicit Function Theorem -/

private lemma isLittleO_transpose_mul_self (X : Matrix (Fin n) (Fin p) ℝ) :
    (fun q : Matrix (Fin n) (Fin p) ℝ × Matrix (Fin n) (Fin p) ℝ ↦
      q.1ᵀ * q.1 - q.2ᵀ * q.2 - ((q.1 - q.2)ᵀ * X + Xᵀ * (q.1 - q.2))) =o[𝓝 (X, X)]
    fun q ↦ q.1 - q.2 := by
  refine Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_
  have hb : Metric.ball X (ε / 2) ∈ 𝓝 X := Metric.ball_mem_nhds X (half_pos hε)
  rw [nhds_prod_eq]; filter_upwards [Filter.prod_mem_prod hb hb] with q hq
  have h1 := mem_ball_iff_norm.mp hq.1; have h2 := mem_ball_iff_norm.mp hq.2
  rw [show q.1ᵀ * q.1 - q.2ᵀ * q.2 - ((q.1 - q.2)ᵀ * X + Xᵀ * (q.1 - q.2)) =
      (q.1 - q.2)ᵀ * (q.1 - X) + (q.2 - X)ᵀ * (q.1 - q.2) by
    simp only [Matrix.transpose_sub, Matrix.mul_sub, Matrix.sub_mul]; abel]
  calc ‖(q.1 - q.2)ᵀ * (q.1 - X) + (q.2 - X)ᵀ * (q.1 - q.2)‖
      ≤ ‖(q.1 - q.2)ᵀ‖ * ‖q.1 - X‖ + ‖(q.2 - X)ᵀ‖ * ‖q.1 - q.2‖ :=
        (norm_add_le _ _).trans (add_le_add (Matrix.frobenius_norm_mul _ _)
          (Matrix.frobenius_norm_mul _ _))
    _ = (‖q.1 - X‖ + ‖q.2 - X‖) * ‖q.1 - q.2‖ := by
        rw [Matrix.frobenius_norm_transpose, Matrix.frobenius_norm_transpose]; ring
    _ ≤ ε * ‖q.1 - q.2‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

private lemma inner_complProj_mul_eq (X A B : Matrix (Fin n) (Fin p) ℝ) :
    inner ℝ A (Matrix.orthonormalComplProjMat X * B) =
      inner ℝ (Matrix.orthonormalComplProjMat X * A) B := by
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_mul, Matrix.orthonormalComplProjMat_transpose, Matrix.mul_assoc]

private lemma exists_inner_sum_eq_matrix {q : ℕ} {v : Fin q → Matrix (Fin n) (Fin p) ℝ}
    (hv : LinearIndependent ℝ v) (r : Fin q → ℝ) :
    ∃ α : Fin q → ℝ, ∀ j, inner ℝ (v j) (∑ k, α k • v k) = r j := by
  let M : Matrix (Fin q) (Fin q) ℝ := Matrix.of fun i j ↦ inner ℝ (v i) (v j)
  have hsr : ∀ (a : ℝ) (A B : Matrix (Fin n) (Fin p) ℝ), inner ℝ A (a • B) = a * inner ℝ A B :=
    fun a A B ↦ by rw [real_inner_comm, Matrix.frobenius_inner_smul_left, RCLike.conj_to_real,
      real_inner_comm]
  have hM : M.PosDef := by
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr
      ⟨by ext i j; exact real_inner_comm (v i) (v j), fun x hx ↦ ?_⟩
    obtain ⟨a, b, hab⟩ : ∃ a b, (∑ i, x i • v i) a b ≠ 0 := by
      by_contra h; push Not at h
      exact hx (funext fun i ↦ (Fintype.linearIndependent_iff.mp hv) x (by ext a b; exact h a b) i)
    have hpos : 0 < ‖∑ i, x i • v i‖ ^ 2 := sq_pos_of_pos
      (lt_of_lt_of_le (norm_pos_iff.mpr hab) (Matrix.norm_apply_le_frobenius_norm _ a b))
    have hid : star x ⬝ᵥ M *ᵥ x = ‖∑ i, x i • v i‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      simp_rw [inner_sum, Matrix.frobenius_inner_smul_left, RCLike.conj_to_real, hsr]
      simp only [M, Matrix.mulVec, dotProduct, Matrix.of_apply, star_trivial, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    exact hid ▸ hpos
  refine ⟨M⁻¹ *ᵥ r, fun j ↦ ?_⟩
  have hinv := congr_fun (show M *ᵥ (M⁻¹ *ᵥ r) = r by rw [Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hM.isUnit), Matrix.one_mulVec]) j
  rw [inner_sum]; simp_rw [hsr]
  simpa only [M, Matrix.mulVec, dotProduct, Matrix.of_apply, mul_comm] using hinv

private def cdftConstraintMap (W : Fin m → Matrix.SymmFrobenius (Fin n)) (b : Fin m → ℝ)
    (U : Matrix (Fin n) (Fin p) ℝ) : Matrix.SymmFrobenius (Fin p) × (Fin m → ℝ) :=
  (Matrix.SymmFrobenius.ofIsSymm (Uᵀ * U - 1) (show (Uᵀ * U - 1).IsSymm from by
    simp [Matrix.IsSymm, Matrix.transpose_sub]), fun j ↦ inner ℝ (W j) (symmProjector U) - b j)

private lemma cdftConstraintMap_eq_zero_iff (W : Fin m → Matrix.SymmFrobenius (Fin n))
    (b : Fin m → ℝ) (U : Matrix (Fin n) (Fin p) ℝ) :
    cdftConstraintMap W b U = 0 ↔ U ∈ cdftFeasibleSet W b := by
  dsimp only [cdftConstraintMap]; rw [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero]; dsimp only
  rw [← Matrix.SymmFrobenius.toMatrix_inj, map_zero, Matrix.SymmFrobenius.toMatrix_ofIsSymm,
    sub_eq_zero, mem_cdftFeasibleSet_iff, isCDFTFeasible_iff_inner,
    Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]
  exact and_congr_right fun _ ↦
    ⟨fun h j ↦ sub_eq_zero.mp (congr_fun h j), fun h ↦ funext fun j ↦ sub_eq_zero.mpr (h j)⟩

private def cdftConstraintDeriv₁ (X : Matrix (Fin n) (Fin p) ℝ) :
    Matrix (Fin n) (Fin p) ℝ →L[ℝ] Matrix.SymmFrobenius (Fin p) :=
  LinearMap.mkContinuous
    { toFun := fun D ↦ Matrix.SymmFrobenius.ofIsSymm (Dᵀ * X + Xᵀ * D)
        (show (Dᵀ * X + Xᵀ * D).IsSymm from by simp [Matrix.IsSymm, Matrix.transpose_add, add_comm])
      map_add' := fun _ _ ↦ by
        apply Matrix.SymmFrobenius.toMatrix_injective
        rw [Matrix.SymmFrobenius.toMatrix_ofIsSymm, map_add,
          Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.SymmFrobenius.toMatrix_ofIsSymm,
          Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]; abel
      map_smul' := fun _ _ ↦ by
        apply Matrix.SymmFrobenius.toMatrix_injective
        rw [Matrix.SymmFrobenius.toMatrix_ofIsSymm, map_smul,
          Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.transpose_smul, Matrix.smul_mul,
          Matrix.mul_smul, smul_add, RingHom.id_apply] }
    (2 * ‖X‖) fun D ↦ by
      change ‖Dᵀ * X + Xᵀ * D‖ ≤ (2 * ‖X‖) * ‖D‖
      calc ‖Dᵀ * X + Xᵀ * D‖ ≤ ‖Dᵀ‖ * ‖X‖ + ‖Xᵀ‖ * ‖D‖ :=
          le_trans (norm_add_le _ _)
            (add_le_add (Matrix.frobenius_norm_mul _ _) (Matrix.frobenius_norm_mul _ _))
        _ = (2 * ‖X‖) * ‖D‖ := by
            rw [Matrix.frobenius_norm_transpose, Matrix.frobenius_norm_transpose]; ring

private def cdftConstraintDeriv₂ (W : Fin m → Matrix.SymmFrobenius (Fin n))
    (X : Matrix (Fin n) (Fin p) ℝ) : Matrix (Fin n) (Fin p) ℝ →L[ℝ] (Fin m → ℝ) :=
  ContinuousLinearMap.pi fun j ↦
    (InnerProductSpace.toDual ℝ (Matrix.SymmFrobenius (Fin n)) (W j)).comp
      (symmProjectorDerivCLM X)

private lemma cdftConstraintDeriv₁_apply (X D : Matrix (Fin n) (Fin p) ℝ) :
    (cdftConstraintDeriv₁ X D).toMatrix = Dᵀ * X + Xᵀ * D := rfl

private lemma cdftConstraintDeriv₂_apply (W : Fin m → Matrix.SymmFrobenius (Fin n))
    (X D : Matrix (Fin n) (Fin p) ℝ) (j : Fin m) :
    cdftConstraintDeriv₂ W X D j = 2 * inner ℝ ((W j).toMatrix * X) D := by
  simp [cdftConstraintDeriv₂, inner_symmProjectorDerivCLM]

private lemma hasStrictFDerivAt_cdftConstraintMap (W : Fin m → Matrix.SymmFrobenius (Fin n))
    (b : Fin m → ℝ) (X : Matrix (Fin n) (Fin p) ℝ) : HasStrictFDerivAt (cdftConstraintMap W b)
    ((cdftConstraintDeriv₁ X).prod (cdftConstraintDeriv₂ W X)) X := by
  refine HasStrictFDerivAt.prodMk (hasStrictFDerivAt_iff_isLittleO.mpr
    (Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_)) (hasStrictFDerivAt_pi.mpr fun j ↦
      (((InnerProductSpace.toDual ℝ (Matrix.SymmFrobenius (Fin n)) (W j)).hasStrictFDerivAt.comp
        X (hasStrictFDerivAt_symmProjector X)).sub_const (b j)))
  filter_upwards [Asymptotics.isLittleO_iff.mp (isLittleO_transpose_mul_self X) hc] with q hq
  change ‖((cdftConstraintMap W b q.1).1 - (cdftConstraintMap W b q.2).1 -
    cdftConstraintDeriv₁ X (q.1 - q.2)).toMatrix‖ ≤ c * ‖q.1 - q.2‖
  rw [map_sub, map_sub, cdftConstraintMap, cdftConstraintMap,
    Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.SymmFrobenius.toMatrix_ofIsSymm,
    cdftConstraintDeriv₁_apply, sub_sub_sub_cancel_right]
  exact hq

private lemma cdftConstraintDeriv₁_eq_zero_of_xt_mul_eq_zero {X A : Matrix (Fin n) (Fin p) ℝ}
    (hXA : Xᵀ * A = 0) : cdftConstraintDeriv₁ X A = 0 := by
  apply Matrix.SymmFrobenius.toMatrix_injective
  rw [cdftConstraintDeriv₁_apply, map_zero,
    show Aᵀ * X = 0 by rw [← Matrix.transpose_transpose X, ← Matrix.transpose_mul, hXA,
      Matrix.transpose_zero], hXA, add_zero]

private lemma range_cdftConstraintDeriv_eq_top {W : Fin m → Matrix.SymmFrobenius (Fin n)}
    {X : Matrix (Fin n) (Fin p) ℝ} (hX : X ∈ Matrix.stiefelMatrixSet (Fin n) (Fin p))
    (hlicq : IsRiemannianLICQAt W X) : LinearMap.range
    ((cdftConstraintDeriv₁ X).prod (cdftConstraintDeriv₂ W X)).toLinearMap = ⊤ := by
  rw [LinearMap.range_eq_top]; rintro ⟨S, c⟩
  let v := fun j ↦ (2 : ℝ) • (Matrix.orthonormalComplProjMat X * (W j).toMatrix * X)
  have hv : LinearIndependent ℝ v := by
    convert ((isRiemannianLICQAt_iff W X).mp hlicq).units_smul
      (fun _ ↦ Units.mk0 (2 : ℝ) two_ne_zero); ext j; rfl
  let D₀ := (1 / 2 : ℝ) • (X * S.toMatrix)
  obtain ⟨α, hα⟩ := exists_inner_sum_eq_matrix hv (fun j ↦ c j - cdftConstraintDeriv₂ W X D₀ j)
  let D₁ := Matrix.orthonormalComplProjMat X * (∑ k, α k • v k)
  have h1₀ : cdftConstraintDeriv₁ X D₀ = S := by
    apply Matrix.SymmFrobenius.toMatrix_injective; rw [cdftConstraintDeriv₁_apply]
    have hXtX := Matrix.isOrthonormalCols_iff.mp hX
    rw [show D₀ᵀ * X = (1 / 2 : ℝ) • S.toMatrix by dsimp [D₀]; rw [Matrix.smul_mul,
        Matrix.transpose_mul, S.transpose_toMatrix, Matrix.mul_assoc, hXtX, Matrix.mul_one],
      show Xᵀ * D₀ = (1 / 2 : ℝ) • S.toMatrix by dsimp [D₀]; rw [Matrix.mul_smul,
        ← Matrix.mul_assoc Xᵀ X S.toMatrix, hXtX, Matrix.one_mul]]
    ext i j; simp; ring
  have h1₁ : cdftConstraintDeriv₁ X D₁ = 0 := cdftConstraintDeriv₁_eq_zero_of_xt_mul_eq_zero (by
    dsimp [D₁]; rw [← Matrix.mul_assoc, Matrix.transpose_stiefel_mul_orthonormalComplProjMat hX,
      Matrix.zero_mul])
  have h2₁ : cdftConstraintDeriv₂ W X D₁ = fun j ↦ c j - cdftConstraintDeriv₂ W X D₀ j := by
    ext j; rw [cdftConstraintDeriv₂_apply, inner_complProj_mul_eq,
      show 2 * inner ℝ (Matrix.orthonormalComplProjMat X * ((W j).toMatrix * X))
          (∑ k : Fin m, α k • v k) = inner ℝ (v j) (∑ k : Fin m, α k • v k) by
        dsimp [v]; rw [Matrix.frobenius_inner_smul_left, RCLike.conj_to_real, Matrix.mul_assoc]]
    exact hα j
  refine ⟨D₀ + D₁, Prod.ext ?_ ?_⟩
  · change cdftConstraintDeriv₁ X (D₀ + D₁) = S; rw [map_add, h1₀, h1₁, add_zero]
  · change cdftConstraintDeriv₂ W X (D₀ + D₁) = c; rw [map_add, h2₁]; ext j; simp

/-- **KKT necessity under Riemannian LICQ**: any local minimizer `X` on `cdftFeasibleSet W b`
at which `f` is differentiable at `symmProjector X` and `IsRiemannianLICQAt W X` holds satisfies
`IsCDFTKKTPoint f W b X`. -/
theorem isCDFTKKTPoint_of_isLocalMinOn_of_differentiableAt {f : Matrix.SymmFrobenius (Fin n) → ℝ}
    {W : Fin m → Matrix.SymmFrobenius (Fin n)} {b : Fin m → ℝ} {X : Matrix (Fin n) (Fin p) ℝ}
    (hf : DifferentiableAt ℝ f (symmProjector X)) (hX : X ∈ cdftFeasibleSet W b)
    (hmin : IsLocalMinOn (fun U ↦ f (symmProjector U)) (cdftFeasibleSet W b) X)
    (hlicq : IsRiemannianLICQAt W X) : IsCDFTKKTPoint f W b X := by
  let G := cdftConstraintMap (p := p) W b
  let DG := (cdftConstraintDeriv₁ X).prod (cdftConstraintDeriv₂ W X)
  have hG := hasStrictFDerivAt_cdftConstraintMap W b X
  have hDG : LinearMap.range DG.toLinearMap = ⊤ := range_cdftConstraintDeriv_eq_top hX.1 hlicq
  let φ := hG.implicitFunction G DG hDG
  let g := (gradient f (symmProjector X)).toMatrix * X
  have hker : ∀ D, D ∈ DG.ker → inner ℝ g D = 0 := fun D hD ↦ by
    let γ : ℝ → Matrix (Fin n) (Fin p) ℝ := fun t ↦ φ (G X) (t • ⟨D, hD⟩)
    have hγ0 : γ 0 = X := by
      dsimp [γ]
      rw [show (⟨(0 : ℝ) • D, DG.ker.smul_mem 0 hD⟩ : DG.ker) = 0 from Subtype.ext (zero_smul ℝ D)]
      exact hG.implicitFunction_apply_image hDG
    let hl := (one_smul ℝ (⟨D, hD⟩ : DG.ker)) ▸
      ((hasDerivAt_id' (0 : ℝ)).smul_const (⟨D, hD⟩ : DG.ker))
    have hγ_deriv := ((zero_smul ℝ (⟨D, hD⟩ : DG.ker)).symm ▸
      (hG.to_implicitFunction hDG).hasFDerivAt).comp_hasDerivAt 0 hl
    have hγ_feas : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), γ t ∈ cdftFeasibleSet W b := by
      have ht := (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ G X) (𝓝 (0 : ℝ))
        (𝓝 (G X))).prodMk_nhds ((zero_smul ℝ (⟨D, hD⟩ : DG.ker)).symm ▸ hl.continuousAt.tendsto)
      filter_upwards [ht.eventually (hG.map_implicitFunction_eq hDG)] with t ht
      exact (cdftConstraintMap_eq_zero_iff W b (γ t)).mp
        (ht.trans ((cdftConstraintMap_eq_zero_iff W b X).mpr hX))
    have hγ_tend : Tendsto γ (𝓝 (0 : ℝ)) (𝓝 X) := by
      refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ Metric.tendsto_nhds.mpr ?_
      intro ε hε; filter_upwards [Metric.tendsto_nhds.mp (hγ_deriv.continuousAt.tendsto.mono_right
        (le_of_eq (congrArg 𝓝 hγ0))) ε hε] with t ht
      rw [SeminormedAddGroup.dist_eq, neg_add_eq_sub, norm_sub_rev] at ht
      exact lt_of_le_of_lt (Matrix.norm_apply_le_frobenius_norm (γ t - X) i j) ht
    have hloc := (hγ0.symm ▸ hmin).comp_of_tendsto (tendsto_nhdsWithin_iff.mpr
      ⟨hγ_tend.mono_right (le_of_eq (congrArg 𝓝 hγ0.symm)), hγ_feas⟩)
    have hfX : HasFDerivAt (fun U ↦ f (symmProjector U))
        ((InnerProductSpace.toDual ℝ (Matrix.SymmFrobenius (Fin n))
          (gradient f (symmProjector X))).comp (symmProjectorDerivCLM X)) (γ 0) :=
      hγ0.symm ▸ hasFDerivAt_comp_symmProjector hf
    have hval : ((InnerProductSpace.toDual ℝ (Matrix.SymmFrobenius (Fin n))
        (gradient f (symmProjector X))).comp (symmProjectorDerivCLM X))
        (DG.ker.subtypeL ⟨D, hD⟩) = 2 * inner ℝ g D :=
      inner_symmProjectorDerivCLM (gradient f (symmProjector X)) X D
    linarith [IsLocalMin.hasDerivAt_eq_zero hloc (hval ▸ hfX.comp_hasDerivAt 0 hγ_deriv)]
  let v := fun j ↦ (2 : ℝ) • (Matrix.orthonormalComplProjMat X * (W j).toMatrix * X)
  have hv : LinearIndependent ℝ v := by
    convert ((isRiemannianLICQAt_iff W X).mp hlicq).units_smul
      fun _ ↦ Units.mk0 (2 : ℝ) two_ne_zero
    ext j; rfl
  let g_perp := Matrix.orthonormalComplProjMat X * g
  obtain ⟨μ, hμ⟩ := exists_inner_sum_eq_matrix hv (fun i ↦ -inner ℝ (v i) g_perp)
  let R := g_perp + ∑ j : Fin m, μ j • v j
  have hR_eq : R = Matrix.orthonormalComplProjMat X *
      (effectiveHamiltonian f W X ((2 : ℝ) • μ)).toMatrix * X := by
    have hv_sum : ∑ j : Fin m, μ j • v j = Matrix.orthonormalComplProjMat X *
        ((∑ j : Fin m, ((2 : ℝ) • μ) j • (W j).toMatrix) * X) := by
      rw [Matrix.sum_mul, Matrix.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [v]; rw [smul_smul, mul_comm (μ j) 2, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.mul_assoc]
    dsimp [R, g_perp, g]; rw [hv_sum, Matrix.mul_assoc (Matrix.orthonormalComplProjMat X) _ X,
      ← Matrix.mul_add, ← Matrix.add_mul]
    simp only [map_add, map_sum, map_smul, Pi.smul_apply, smul_eq_mul]
  have hDG₁ := cdftConstraintDeriv₁_eq_zero_of_xt_mul_eq_zero (A := R) (by rw [hR_eq,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.transpose_stiefel_mul_orthonormalComplProjMat
      hX.1, Matrix.zero_mul, Matrix.zero_mul])
  have hvR : ∀ i : Fin m, inner ℝ (v i) R = 0 := fun i ↦ by dsimp [R]; rw [inner_add_right, hμ i,
    add_neg_cancel]
  have hPR : Matrix.orthonormalComplProjMat X * R = R := by rw [hR_eq, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, Matrix.orthonormalComplProjMat_mul_self hX.1]
  have hDG₂ : cdftConstraintDeriv₂ W X R = 0 := by
    ext i; rw [cdftConstraintDeriv₂_apply, ← hPR, inner_complProj_mul_eq,
      show 2 * inner ℝ (Matrix.orthonormalComplProjMat X * ((W i).toMatrix * X)) R =
          inner ℝ (v i) R from by
        dsimp [v]; rw [Matrix.frobenius_inner_smul_left, RCLike.conj_to_real, Matrix.mul_assoc]]
    exact hvR i
  have hRR : inner ℝ R R = 0 := by
    calc inner ℝ R R = inner ℝ (Matrix.orthonormalComplProjMat X * g) R + ∑ j, μ j * inner ℝ (v j)
          R := by dsimp [R, g_perp]; rw [inner_add_left, sum_inner]; congr 1; exact
            Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.frobenius_inner_smul_left,
              RCLike.conj_to_real]
      _ = inner ℝ g R := by rw [← inner_complProj_mul_eq, hPR, Finset.sum_eq_zero (fun j _ ↦ by
          rw [hvR j, mul_zero]), add_zero]
      _ = 0 := hker R (Prod.ext hDG₁ hDG₂)
  rw [isCDFTKKTPoint_iff_orthonormalComplProjMat]
  exact ⟨hX, (2 : ℝ) • μ, hR_eq.symm.trans (inner_self_eq_zero.mp hRR)⟩

/-- **KKT necessity under Riemannian LICQ** for `C^1` objective `f`. -/
theorem isCDFTKKTPoint_of_isLocalMinOn {f : Matrix.SymmFrobenius (Fin n) → ℝ}
    {W : Fin m → Matrix.SymmFrobenius (Fin n)} {b : Fin m → ℝ} {X : Matrix (Fin n) (Fin p) ℝ}
    (hf : ContDiff ℝ 1 f) (hX : X ∈ cdftFeasibleSet W b)
    (hmin : IsLocalMinOn (fun U ↦ f (symmProjector U)) (cdftFeasibleSet W b) X)
    (hlicq : IsRiemannianLICQAt W X) : IsCDFTKKTPoint f W b X :=
  isCDFTKKTPoint_of_isLocalMinOn_of_differentiableAt
    ((hf.differentiable one_ne_zero) (symmProjector X)) hX hmin hlicq

/-- Under `HasBlanketAssumption p f W b` and `C^1` smoothness of `f`, every feasible local
minimizer of the discretized CDFT problem satisfies `IsCDFTKKTPoint f W b X`. -/
theorem isCDFTKKTPoint_of_isLocalMinOn_of_hasBlanketAssumption
    {f : Matrix.SymmFrobenius (Fin n) → ℝ} {W : Fin m → Matrix.SymmFrobenius (Fin n)}
    {b : Fin m → ℝ} {X : Matrix (Fin n) (Fin p) ℝ} (hf : ContDiff ℝ 1 f)
    (hblanket : HasBlanketAssumption p f W b) (hX : X ∈ cdftFeasibleSet W b)
    (hmin : IsLocalMinOn (fun U ↦ f (symmProjector U)) (cdftFeasibleSet W b) X) :
    IsCDFTKKTPoint f W b X :=
  isCDFTKKTPoint_of_isLocalMinOn hf hX hmin (hblanket.2 X hmin hX)

end LICQAndProjections

end Papers.arxiv_2608_05682
