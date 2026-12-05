module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Bachmayr, Sebastian Krämer, Max
   Pfeffer, "Low-rank eigenvalue solvers for block-sparse matrix product states",
   arXiv:2604.16118v1, https://arxiv.org/abs/2604.16118. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_16118.JointMPS

/-!
# Concrete `K = 4, N = 2, D = 2` Joint Block-Sparse MPS Example

Formalization of the concrete `K = 4, N = 2, D = 2` example from Section 5.2 (`sec:jointMPS`,
`BKPsqpinvit.tex`, L1777–1807) of `arXiv:2604.16118v1`: explicit left- and right-orthogonal,
sector-graded `JointMPS 4 2` with eigenvector core at bond position `p = 2`, exact sector ranges,
exact orthonormality via core trace reduction, sector-block unit-norm verification, and linear
independence in `fockSectorSubmodule 4 2`.

All results are established under standard Lean axioms.

## Main declarations

* `sectorRange_four_two`: exact bond sector ranges `{0}, {0, 1}, {0, 1, 2}, {1, 2}, {2}`.
* `example42LeftCore`, `example42EvCore`, `example42RightCore`, `example42JointMPS`: explicit
  `JointMPS 4 2` cores and structure at cut `p = 2`.
* `example42LeftBond`, `example42RightBond`, `example42Bond_mem_sectorRange`: bond quantum-number
  labels and sector-range membership.
* `example42JointMPS_isLeftOrthogonal`, `example42JointMPS_isRightOrthogonal`,
  `example42JointMPS_isSectorGraded`, `example42JointMPS_eval_mem_fockSectorSubmodule`:
  orthogonality, sector grading, and Fock-sector membership.
* `example42JointMPS_inner_eq_delta`, `example42JointMPS_norm_sq`,
  `example42JointMPS_linearIndependent`: exact orthonormality, sector-block trace identity, and
  linear independence.

## Source correspondence

Corresponds to `BKPsqpinvit.tex` (`arXiv:2604.16118v1`, Section 5.2
`sec:jointMPS`, Example `K = 4, N = 2, D = 2`, L1777–1807).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2604_16118

open scoped InnerProductSpace Matrix

public section

section ConcreteExample

/-- Exact bond sector ranges `{0}, {0, 1}, {0, 1, 2}, {1, 2}, {2}` for `K = 4, N = 2` (L1777). -/
theorem sectorRange_four_two :
    sectorRange 4 2 0 = {0} ∧ sectorRange 4 2 1 = {0, 1} ∧
      sectorRange 4 2 2 = {0, 1, 2} ∧ sectorRange 4 2 3 = {1, 2} ∧
      sectorRange 4 2 4 = {2} := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (ext n; simp only [mem_sectorRange_iff, Finset.mem_singleton, Finset.mem_insert]; omega)

/-- Left orbital cores for the `K = 4, N = 2, D = 2` example with bond ranks `1 → 2 → 3`. -/
noncomputable def example42LeftCore (k : Fin 2) :
    Matrix (Fin ((![1, 2, 3] : Fin 3 → ℕ) k.castSucc) × Fin 2)
      (Fin ((![1, 2, 3] : Fin 3 → ℕ) k.succ)) ℝ :=
  match k with
  | ⟨0, _⟩ => Matrix.of fun p b ↦ if p.2.1 = b.1 then 1 else 0
  | ⟨1, _⟩ => Matrix.of fun p b ↦
      if p.1.1 + p.2.1 = b.1 then (if b.1 = 1 then (Real.sqrt 2)⁻¹ else 1) else 0

/-- Eigenvector core `X̌` (`D = 2`, cut `p = 2`) for `K = 4, N = 2`:
`X̌^{(0)} = diag(1/√2, 0, 1/√2)` and `X̌^{(1)} = diag(0, 1, 0)`. -/
noncomputable def example42EvCore (i : Fin 2) : Matrix (Fin 3) (Fin 3) ℝ :=
  if i = 0 then Matrix.diagonal ![(Real.sqrt 2)⁻¹, 0, (Real.sqrt 2)⁻¹]
  else Matrix.diagonal ![0, 1, 0]

/-- Right orbital cores for the `K = 4, N = 2, D = 2` example with bond ranks `3 → 2 → 1`. -/
noncomputable def example42RightCore (k : Fin 2) :
    Matrix (Fin ((![3, 2, 1] : Fin 3 → ℕ) k.castSucc))
      (Fin 2 × Fin ((![3, 2, 1] : Fin 3 → ℕ) k.succ)) ℝ :=
  match k with
  | ⟨0, _⟩ => Matrix.of fun a p ↦
      if a.1 + p.1.1 = p.2.1 + 1 then (if a.1 = 1 then (Real.sqrt 2)⁻¹ else 1) else 0
  | ⟨1, _⟩ => Matrix.of fun a p ↦ if a.1 + 1 + p.1.1 = 2 then 1 else 0

/-- Explicit left- and right-orthogonal, sector-graded `JointMPS 4 2` for `K = 4, N = 2, D = 2`
with eigenvector core at `p = 2` (`BKPsqpinvit.tex`, Example L1777–1807). -/
noncomputable abbrev example42JointMPS : JointMPS 4 2 where
  splitPos := 2
  splitPos_le := by decide
  rankLeft := ![1, 2, 3]
  rankLeft_zero := rfl
  rankRight := ![3, 2, 1]
  rankRight_last := rfl
  leftCore := example42LeftCore
  evCore := example42EvCore
  rightCore := example42RightCore

/-- Left bond quantum-number labels of `example42JointMPS` (`{0}`, `{0, 1}`, `{0, 1, 2}`). -/
def example42LeftBond (k : Fin 3) (a : Fin ((![1, 2, 3] : Fin 3 → ℕ) k)) : ℕ := a.1
/-- Definitional expansion of `example42LeftBond`. -/
theorem example42LeftBond_def (k : Fin 3) (a : Fin ((![1, 2, 3] : Fin 3 → ℕ) k)) :
    example42LeftBond k a = a.1 := by rfl

/-- Right bond quantum-number labels of `example42JointMPS` (`{0, 1, 2}`, `{1, 2}`, `{2}`). -/
def example42RightBond (k : Fin 3) (b : Fin ((![3, 2, 1] : Fin 3 → ℕ) k)) : ℕ := k.1 + b.1
/-- Definitional expansion of `example42RightBond`. -/
theorem example42RightBond_def (k : Fin 3) (b : Fin ((![3, 2, 1] : Fin 3 → ℕ) k)) :
    example42RightBond k b = k.1 + b.1 := by rfl

/-- Every bond label of `example42JointMPS` lies in the corresponding `sectorRange 4 2`. -/
theorem example42Bond_mem_sectorRange :
    (∀ (k : Fin 3) (a : Fin (example42JointMPS.rankLeft k)),
      example42LeftBond k a ∈ sectorRange 4 2 k.1) ∧
    (∀ (k : Fin 3) (b : Fin (example42JointMPS.rankRight k)),
      example42RightBond k b ∈ sectorRange 4 2 (2 + k.1)) := by
  constructor
  · rintro ⟨k, hk⟩ a; rw [example42LeftBond_def, mem_sectorRange_iff]
    interval_cases k <;> (have ha := a.2; dsimp at ha ⊢; omega)
  · rintro ⟨k, hk⟩ b; rw [example42RightBond_def, mem_sectorRange_iff]
    interval_cases k <;> (have hb := b.2; dsimp at hb ⊢; omega)

private lemma inv_sqrt_two_mul_self : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 : ℝ) / 2 := by
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num

private lemma example42LeftCore_zero_apply (p : Fin 1 × Fin 2) (b : Fin 2) :
    example42LeftCore 0 p b = if p.2.1 = b.1 then 1 else 0 := rfl

private lemma example42LeftCore_one_apply (p : Fin 2 × Fin 2) (b : Fin 3) :
    example42LeftCore 1 p b =
      if p.1.1 + p.2.1 = b.1 then (if b.1 = 1 then (Real.sqrt 2)⁻¹ else 1) else 0 := rfl

private lemma example42RightCore_zero_apply (a : Fin 3) (p : Fin 2 × Fin 2) :
    example42RightCore 0 a p =
      if a.1 + p.1.1 = p.2.1 + 1 then (if a.1 = 1 then (Real.sqrt 2)⁻¹ else 1) else 0 := rfl

private lemma example42RightCore_one_apply (a : Fin 2) (p : Fin 2 × Fin 1) :
    example42RightCore 1 a p = if a.1 + 1 + p.1.1 = 2 then 1 else 0 := rfl

private lemma example42EvCore_zero_apply (a b : Fin 3) :
    example42EvCore 0 a b = Matrix.diagonal ![(Real.sqrt 2)⁻¹, 0, (Real.sqrt 2)⁻¹] a b := rfl

private lemma example42EvCore_one_apply (a b : Fin 3) :
    example42EvCore 1 a b = Matrix.diagonal ![0, 1, 0] a b := rfl

private lemma matrix_trace_transpose_mul' {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) : Matrix.trace (Aᵀ * B) = ∑ i : m, ∑ j : n, A i j * B i j := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_comm

/-- `example42JointMPS` is left-orthogonal. -/
theorem example42JointMPS_isLeftOrthogonal : example42JointMPS.IsLeftOrthogonal := by
  rw [JointMPS.isLeftOrthogonal_iff]
  rintro ⟨k, hk⟩
  rw [Matrix.isOrthonormalCols_iff]
  interval_cases k
  · ext i j
    rw [Matrix.one_apply]
    change (∑ p : Fin 1 × Fin 2, example42LeftCore 0 p i * example42LeftCore 0 p j) =
      if i = j then 1 else 0
    rw [Fintype.sum_prod_type]
    have h := example42LeftCore_zero_apply
    fin_cases i <;> fin_cases j <;> simp [h, Fin.sum_univ_two]
  · ext i j
    rw [Matrix.one_apply]
    change (∑ p : Fin 2 × Fin 2, example42LeftCore 1 p i * example42LeftCore 1 p j) =
      if i = j then 1 else 0
    rw [Fintype.sum_prod_type]
    have h := example42LeftCore_one_apply
    fin_cases i <;> fin_cases j <;>
      first
      | (simp [h, Fin.sum_univ_two]; done)
      | (simp [h, Fin.sum_univ_two, inv_sqrt_two_mul_self]; norm_num)

/-- `example42JointMPS` is right-orthogonal. -/
theorem example42JointMPS_isRightOrthogonal : example42JointMPS.IsRightOrthogonal := by
  rw [JointMPS.isRightOrthogonal_iff]
  rintro ⟨k, hk⟩
  rw [Matrix.isOrthonormalCols_iff, Matrix.transpose_transpose]
  interval_cases k
  · ext i j
    rw [Matrix.one_apply]
    change (∑ p : Fin 2 × Fin 2, example42RightCore 0 i p * example42RightCore 0 j p) =
      if i = j then 1 else 0
    rw [Fintype.sum_prod_type]
    have h := example42RightCore_zero_apply
    fin_cases i <;> fin_cases j <;>
      first
      | (simp [h, Fin.sum_univ_two]; done)
      | (simp [h, Fin.sum_univ_two, inv_sqrt_two_mul_self]; norm_num)
  · ext i j
    rw [Matrix.one_apply]
    change (∑ p : Fin 2 × Fin 1, example42RightCore 1 i p * example42RightCore 1 j p) =
      if i = j then 1 else 0
    rw [Fintype.sum_prod_type]
    have h := example42RightCore_one_apply
    fin_cases i <;> fin_cases j <;> simp [h, Fin.sum_univ_two]

/-- `example42JointMPS` is sector-graded in the `N = 2` particle sector. -/
theorem example42JointMPS_isSectorGraded :
    example42JointMPS.IsSectorGraded 2 example42LeftBond example42RightBond := by
  rw [JointMPS.isSectorGraded_def]
  refine ⟨fun a ↦ by have ha := a.2; rw [example42LeftBond_def]; dsimp at ha; omega,
    fun b ↦ by have hb := b.2; rw [example42RightBond_def]; dsimp at hb ⊢; omega, ?_, ?_, ?_⟩
  · rintro ⟨k, hk⟩ a x b hne
    interval_cases k
    · have hne' : (if x.1 = b.1 then (1 : ℝ) else 0) ≠ 0 := hne
      have ha : a.1 = 0 := by have := a.2; dsimp at this; omega
      have hxb : x.1 = b.1 := by by_contra h; simp [h] at hne'
      rw [example42LeftBond_def, example42LeftBond_def, fermionWeight_apply]; omega
    · have hne' : (if a.1 + x.1 = b.1 then (if b.1 = 1 then (Real.sqrt 2)⁻¹ else 1) else 0) ≠ 0 :=
        hne
      have hsum : a.1 + x.1 = b.1 := by by_contra h; simp [h] at hne'
      rw [example42LeftBond_def, example42LeftBond_def, fermionWeight_apply]; exact hsum
  · intro i a b hne
    have hab : a.1 = b.1 := by
      by_contra h
      have hne' : (⟨a.1, a.2⟩ : Fin 3) ≠ ⟨b.1, b.2⟩ := fun heq ↦ h (congrArg Fin.val heq)
      fin_cases i
      · exact hne (Matrix.diagonal_apply_ne ![(Real.sqrt 2)⁻¹, 0, (Real.sqrt 2)⁻¹] hne')
      · exact hne (Matrix.diagonal_apply_ne ![0, 1, 0] hne')
    change a.1 = 0 + b.1
    rw [zero_add]; exact hab
  · rintro ⟨k, hk⟩ a x b hne
    interval_cases k
    · have hne' :
          (if a.1 + x.1 = b.1 + 1 then (if a.1 = 1 then (Real.sqrt 2)⁻¹ else 1) else 0) ≠ 0 :=
        hne
      have hsum : a.1 + x.1 = b.1 + 1 := by by_contra h; simp [h] at hne'
      rw [example42RightBond_def, example42RightBond_def, fermionWeight_apply]; simp; omega
    · have hne' : (if a.1 + 1 + x.1 = 2 then (1 : ℝ) else 0) ≠ 0 := hne
      have hb : b.1 = 0 := by have := b.2; dsimp at this; omega
      have hsum : a.1 + 1 + x.1 = 2 := by by_contra h; simp [h] at hne'
      rw [example42RightBond_def, example42RightBond_def, fermionWeight_apply]; simp; omega

/-- Both represented states of `example42JointMPS` belong to `fockSectorSubmodule 4 2`. -/
theorem example42JointMPS_eval_mem_fockSectorSubmodule (i : Fin 2) :
    TensorTrain.tensorEuclideanEquiv 4 2 (example42JointMPS.eval i) ∈ fockSectorSubmodule 4 2 :=
  JointMPS.eval_mem_fockSectorSubmodule_of_isSectorGraded example42JointMPS_isSectorGraded i

/-- **Exact orthonormality of the `K = 4, N = 2, D = 2` example via core trace reduction**:
`⟪x_i, x_j⟫ = δ_{ij}`. -/
theorem example42JointMPS_inner_eq_delta (i j : Fin 2) :
    ⟪TensorTrain.tensorEuclideanEquiv 4 2 (example42JointMPS.eval i),
        TensorTrain.tensorEuclideanEquiv 4 2 (example42JointMPS.eval j)⟫_ℝ =
      if i = j then 1 else 0 := by
  rw [JointMPS.inner_eval_eq_trace_mul example42JointMPS_isLeftOrthogonal
    example42JointMPS_isRightOrthogonal, matrix_trace_transpose_mul']
  change (∑ a : Fin 3, ∑ b : Fin 3, example42EvCore i a b * example42EvCore j a b) = _
  fin_cases i <;> fin_cases j
  · simp [example42EvCore_zero_apply, Fin.sum_univ_three, inv_sqrt_two_mul_self]; norm_num
  · simp [example42EvCore_zero_apply, example42EvCore_one_apply, Fin.sum_univ_three]
  · simp [example42EvCore_zero_apply, example42EvCore_one_apply, Fin.sum_univ_three]
  · simp [example42EvCore_one_apply, Fin.sum_univ_three]

/-- Explicit unit-norm trace verification via sector-decomposed blocks for `example42JointMPS`. -/
theorem example42JointMPS_norm_sq (i : Fin 2) :
    ‖TensorTrain.tensorEuclideanEquiv 4 2 (example42JointMPS.eval i)‖ ^ 2 = 1 ∧
      ∑ n ∈ sectorRange 4 2 2,
        Matrix.trace ((example42JointMPS.evCoreBlock (example42LeftBond 2) (example42RightBond 0)
            i n)ᵀ *
          example42JointMPS.evCoreBlock (example42LeftBond 2) (example42RightBond 0) i n) = 1 := by
  have h1 : ‖TensorTrain.tensorEuclideanEquiv 4 2 (example42JointMPS.eval i)‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, example42JointMPS_inner_eq_delta]; simp
  have h2 := JointMPS.norm_sq_eval_eq_sum_sectorRange_trace (N := 2)
    example42JointMPS_isLeftOrthogonal example42JointMPS_isRightOrthogonal
    ((JointMPS.isSectorGraded_def 2 example42JointMPS example42LeftBond example42RightBond).mp
      example42JointMPS_isSectorGraded).2.2.2.1
    (example42Bond_mem_sectorRange.2 0) i
  exact ⟨h1, h2.symm.trans h1⟩

/-- Non-degeneracy: the two states of `example42JointMPS` are linearly independent in `F_2^4`. -/
theorem example42JointMPS_linearIndependent :
    LinearIndependent ℝ (fun i : Fin 2 ↦
      TensorTrain.tensorEuclideanEquiv 4 2 (example42JointMPS.eval i)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h0 : ⟪∑ j : Fin 2, c j • TensorTrain.tensorEuclideanEquiv 4 2 (example42JointMPS.eval j),
      TensorTrain.tensorEuclideanEquiv 4 2 (example42JointMPS.eval i)⟫_ℝ = 0 := by
    rw [hc, inner_zero_left]
  rw [sum_inner] at h0
  simp_rw [real_inner_smul_left, example42JointMPS_inner_eq_delta] at h0
  simpa using h0

end ConcreteExample

end

end Papers.arxiv_2604_16118
