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

public import PaperLib.NumericalAnalysis.LinearAlgebra.TensorTrain.Truncation
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2604_16118.MultipleEigenvalues
public import Papers.arxiv_2604_16118.SecondQuantization

/-!
# Joint Block-Sparse Matrix Product States (Block Tensor Trains)

Formalization of Section 5.2 (`sec:jointMPS`) of `arXiv:2604.16118v1`: joint tensor / block tensor
train parameterizations of `D` eigenvectors with core norm and inner-product reduction, direct
eigenvector-core transformations, and block-diagonal concatenation of sector-graded MPSs.
Section 5.1 (`ssc:stepsize`) lives in `MultipleEigenvalues.lean` and the concrete
`K = 4, N = 2, D = 2` example lives in `JointMPSExample.lean`.

## Main declarations

- Joint tensor parameterization (`sec:jointMPS`): `JointMPS`, `JointMPS.prefixMat`,
  `JointMPS.suffixMat`, `JointMPS.leftMat`, `JointMPS.rightMat`, `JointMPS.eval`,
  `JointMPS.unfolding_eval`, `JointMPS.IsLeftOrthogonal`, `JointMPS.IsRightOrthogonal`,
  `JointMPS.isOrthonormalCols_prefixMat`, `JointMPS.isOrthonormalCols_leftMat`,
  `JointMPS.isOrthonormalCols_transpose_suffixMat`,
  `JointMPS.isOrthonormalCols_transpose_rightMat`, `JointMPS.inner_eval_eq_trace_mul`,
  `JointMPS.norm_sq_eval_eq_trace`, `JointMPS.IsSectorGraded`,
  `JointMPS.eval_mem_fockSectorSubmodule_of_isSectorGraded`, `JointMPS.evCoreBlock`,
  `JointMPS.inner_eval_eq_sum_sectorRange_trace`,
  `JointMPS.norm_sq_eval_eq_sum_sectorRange_trace`, `JointMPS.transformEvCore`,
  `JointMPS.eval_transformEvCore`, `JointMPS.tensorEuclideanEquiv_eval_transformEvCore`,
  `JointMPS.ofSectorTTs`, `JointMPS.rankLeft_ofSectorTTs`, `JointMPS.rankRight_ofSectorTTs`,
  `JointMPS.eval_ofSectorTTs`, `JointMPS.isSectorGraded_ofSectorTTs`,
  `JointMPS.card_ofSectorTTs_leftSector_eq_sum`,
  `JointMPS.card_ofSectorTTs_rightSector_eq_sum`,
  `JointMPS.eval_ofSectorTTs_mem_fockSectorSubmodule`.

## Source correspondence

Corresponds to `BKPsqpinvit.tex` (`arXiv:2604.16118v1`, Section 5.2
`sec:jointMPS`, `eq:evspecific`, L1717–1816).

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2604_16118

/-! ### Private Helpers -/

section Helpers

private lemma matrix_trace_transpose_mul {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) : Matrix.trace (Aᵀ * B) = ∑ i : m, ∑ j : n, A i j * B i j := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_comm

private lemma sum_filter_eq_sum_subtype {ι : Type*} [Fintype ι] (p : ι → Prop) [DecidablePred p]
    (f : ι → ℝ) : (∑ x ∈ Finset.univ.filter p, f x) = ∑ x : {x : ι // p x}, f x.1 := by
  symm
  refine Finset.sum_bij (fun x _ ↦ x.1) (fun x _ ↦ by simp [x.2])
    (fun _ _ _ _ h ↦ Subtype.ext h) ?_ (fun _ _ ↦ rfl)
  intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
  exact ⟨⟨x, hx⟩, Finset.mem_univ _, rfl⟩

private lemma fin_eq_of_eq_one {n : ℕ} (hn : n = 1) (a b : Fin n) : a = b :=
  Fin.ext (by omega)

private lemma finSuffixStepEquiv_symm_fst {d m : ℕ} (h : m < d) (c : Fin (d - m) → Fin 2) :
    ((TensorTrain.finSuffixStepEquiv d m h).symm c).1 = c ⟨0, by omega⟩ := by
  have h0 := congrFun ((TensorTrain.finSuffixStepEquiv d m h).apply_symm_apply c) ⟨0, by omega⟩
  simpa [TensorTrain.finSuffixStepEquiv_apply] using h0

private lemma finSuffixStepEquiv_symm_snd {d m : ℕ} (h : m < d) (c : Fin (d - m) → Fin 2)
    (t : Fin (d - (m + 1))) :
    ((TensorTrain.finSuffixStepEquiv d m h).symm c).2 t = c ⟨t.1 + 1, by omega⟩ := by
  have h1 := congrFun ((TensorTrain.finSuffixStepEquiv d m h).apply_symm_apply c)
    ⟨t.1 + 1, by omega⟩
  simpa [TensorTrain.finSuffixStepEquiv_apply] using h1

end Helpers

/-! ### 3. Section 5.2: Joint Tensor Parameterization (Block Tensor Train) -/

section JointTensorParameterization

/-- Joint matrix product state (block tensor train) parameterization of `D` fermionic tensors on
`K` orbitals with the eigenvector core `evCore` inserted at bond position `splitPos ≤ K`
(`BKPsqpinvit.tex`, Section 5.2 `sec:jointMPS`, L1717–1731). -/
structure JointMPS (K D : ℕ) where
  /-- Split position `p ∈ {0, ..., K}`: `p` left orbital cores and `K - p` right orbital cores. -/
  splitPos : ℕ
  /-- The split position satisfies `splitPos ≤ K`. -/
  splitPos_le : splitPos ≤ K
  /-- Bond ranks along the left prefix chain (length `splitPos`). -/
  rankLeft : Fin (splitPos + 1) → ℕ
  /-- Left boundary rank is `1`. -/
  rankLeft_zero : rankLeft 0 = 1
  /-- Bond ranks along the right suffix chain (length `K - splitPos`). -/
  rankRight : Fin (K - splitPos + 1) → ℕ
  /-- Right boundary rank is `1`. -/
  rankRight_last : rankRight (Fin.last (K - splitPos)) = 1
  /-- Left orbital cores `X_k` (`k < splitPos`), matricized as `(r_{k-1} × 2) × r_k`. -/
  leftCore : (k : Fin splitPos) →
    Matrix (Fin (rankLeft k.castSucc) × Fin 2) (Fin (rankLeft k.succ)) ℝ
  /-- Eigenvector core `X̌` at position `splitPos`, carrying index `i : Fin D`. -/
  evCore : Fin D → Matrix (Fin (rankLeft (Fin.last splitPos))) (Fin (rankRight 0)) ℝ
  /-- Right orbital cores `X_{p + k}` (`k < K - splitPos`), matricized as `r_k × (2 × r_{k+1})`. -/
  rightCore : (k : Fin (K - splitPos)) →
    Matrix (Fin (rankRight k.castSucc)) (Fin 2 × Fin (rankRight k.succ)) ℝ

namespace JointMPS

variable {K D : ℕ}

/-- Recursive prefix contraction matrix of the first `m ≤ J.splitPos` left cores. -/
def prefixMat (J : JointMPS K D) :
    (m : ℕ) → (hm : m ≤ J.splitPos) →
      Matrix (Fin m → Fin 2) (Fin (J.rankLeft ⟨m, Nat.lt_succ_of_le hm⟩)) ℝ
  | 0, _ => Matrix.of fun _ _ ↦ 1
  | m + 1, hm =>
    Matrix.of fun f β ↦
      ∑ α : Fin (J.rankLeft ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩),
        J.prefixMat m (Nat.le_of_succ_le hm) (fun i : Fin m ↦ f i.castSucc) α *
          J.leftCore ⟨m, hm⟩ (α, f (Fin.last m)) β
/-- Base case `prefixMat 0` is the all-ones `1 × 1` matrix. -/
theorem prefixMat_zero (J : JointMPS K D) :
    J.prefixMat 0 (Nat.zero_le _) = Matrix.of fun _ _ ↦ 1 := by rfl
/-- Step recurrence for `prefixMat (m + 1)`. -/
theorem prefixMat_succ_apply (J : JointMPS K D) (m : ℕ) (hm : m + 1 ≤ J.splitPos)
    (f : Fin (m + 1) → Fin 2) (β : Fin (J.rankLeft ⟨m + 1, Nat.lt_succ_of_le hm⟩)) :
    J.prefixMat (m + 1) hm f β =
      ∑ α : Fin (J.rankLeft ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩),
        J.prefixMat m (Nat.le_of_succ_le hm) (fun i : Fin m ↦ f i.castSucc) α *
          J.leftCore ⟨m, hm⟩ (α, f (Fin.last m)) β := by rfl

/-- Full left contraction matrix `J.leftMat` covering sites `0, ..., splitPos - 1`. -/
def leftMat (J : JointMPS K D) :
    Matrix (Fin J.splitPos → Fin 2) (Fin (J.rankLeft (Fin.last J.splitPos))) ℝ :=
  J.prefixMat J.splitPos le_rfl
/-- Definitional expansion of `JointMPS.leftMat`. -/
theorem leftMat_def (J : JointMPS K D) : J.leftMat = J.prefixMat J.splitPos le_rfl := by rfl

/-- Recursive suffix contraction matrix of the right cores from `m ≤ K - J.splitPos` to end. -/
def suffixMat (J : JointMPS K D) (m : ℕ) (hm : m ≤ K - J.splitPos) :
    Matrix (Fin (J.rankRight ⟨m, Nat.lt_succ_of_le hm⟩))
      (Fin (K - J.splitPos - m) → Fin 2) ℝ :=
  if hlt : m < K - J.splitPos then
    Matrix.of fun α c ↦
      let xb := (TensorTrain.finSuffixStepEquiv (K - J.splitPos) m hlt).symm c
      ∑ β : Fin (J.rankRight ⟨m + 1, Nat.lt_succ_of_le hlt⟩),
        J.rightCore ⟨m, hlt⟩ α (xb.1, β) * J.suffixMat (m + 1) hlt β xb.2
  else Matrix.of fun _ _ ↦ 1
termination_by K - J.splitPos - m
decreasing_by omega
/-- Base case `suffixMat (K - J.splitPos)` is the all-ones `1 × 1` matrix. -/
theorem suffixMat_last (J : JointMPS K D) :
    J.suffixMat (K - J.splitPos) le_rfl = Matrix.of fun _ _ ↦ 1 := by rw [suffixMat]; simp
/-- Step recurrence for `suffixMat m` when `m < K - J.splitPos`. -/
theorem suffixMat_lt_apply (J : JointMPS K D) (m : ℕ) (hlt : m < K - J.splitPos)
    (α : Fin (J.rankRight ⟨m, Nat.lt_succ_of_le hlt.le⟩))
    (c : Fin (K - J.splitPos - m) → Fin 2) :
    J.suffixMat m hlt.le α c =
      let xb := (TensorTrain.finSuffixStepEquiv (K - J.splitPos) m hlt).symm c
      ∑ β : Fin (J.rankRight ⟨m + 1, Nat.lt_succ_of_le hlt⟩),
        J.rightCore ⟨m, hlt⟩ α (xb.1, β) * J.suffixMat (m + 1) hlt β xb.2 := by
  rw [suffixMat]; simp [hlt]

/-- Full right contraction matrix `J.rightMat` covering sites `splitPos, ..., K - 1`. -/
def rightMat (J : JointMPS K D) :
    Matrix (Fin (J.rankRight 0)) (Fin (K - J.splitPos) → Fin 2) ℝ :=
  J.suffixMat 0 (Nat.zero_le _)
/-- Definitional expansion of `JointMPS.rightMat`. -/
theorem rightMat_def (J : JointMPS K D) : J.rightMat = J.suffixMat 0 (Nat.zero_le _) := by rfl

/-- Evaluation of the `i`-th represented tensor `x_i` of `J : JointMPS K D`. -/
def eval (J : JointMPS K D) (i : Fin D) (α : Fin K → Fin 2) : ℝ :=
  let ab := TensorTrain.finSplitEquiv K J.splitPos J.splitPos_le α
  (J.leftMat * J.evCore i * J.rightMat) ab.1 ab.2
/-- Definitional expansion of `JointMPS.eval`. -/
theorem eval_def (J : JointMPS K D) (i : Fin D) :
    J.eval i = fun α ↦
      let ab := TensorTrain.finSplitEquiv K J.splitPos J.splitPos_le α
      (J.leftMat * J.evCore i * J.rightMat) ab.1 ab.2 := by rfl
@[simp] theorem eval_apply (J : JointMPS K D) (i : Fin D) (α : Fin K → Fin 2) :
    J.eval i α =
      (J.leftMat * J.evCore i * J.rightMat)
        (TensorTrain.finSplitEquiv K J.splitPos J.splitPos_le α).1
        (TensorTrain.finSplitEquiv K J.splitPos J.splitPos_le α).2 := by rfl

/-- Unfolding of `J.eval i` at the cut `J.splitPos` equals `J.leftMat * J.evCore i * J.rightMat`.
-/
theorem unfolding_eval (J : JointMPS K D) (i : Fin D) :
    TensorTrain.unfolding J.splitPos J.splitPos_le (J.eval i) =
      J.leftMat * J.evCore i * J.rightMat := by
  ext a b; rw [TensorTrain.unfolding_apply, eval_apply, Equiv.apply_symm_apply]

/-- Left-orthogonality of all orbital cores to the left of `evCore` (`BKPsqpinvit.tex`, L1808). -/
def IsLeftOrthogonal (J : JointMPS K D) : Prop :=
  ∀ k : Fin J.splitPos, (J.leftCore k).IsOrthonormalCols
/-- Definitional expansion of `JointMPS.IsLeftOrthogonal`. -/
theorem isLeftOrthogonal_def (J : JointMPS K D) :
    J.IsLeftOrthogonal ↔ ∀ k : Fin J.splitPos, (J.leftCore k).IsOrthonormalCols := by rfl
@[simp] theorem isLeftOrthogonal_iff {J : JointMPS K D} :
    J.IsLeftOrthogonal ↔ ∀ k : Fin J.splitPos, (J.leftCore k).IsOrthonormalCols := by rfl

/-- Right-orthogonality of all orbital cores to the right of `evCore` (L1808): `R_k * R_kᵀ = 1`. -/
def IsRightOrthogonal (J : JointMPS K D) : Prop :=
  ∀ k : Fin (K - J.splitPos), (J.rightCore k)ᵀ.IsOrthonormalCols
/-- Definitional expansion of `JointMPS.IsRightOrthogonal`. -/
theorem isRightOrthogonal_def (J : JointMPS K D) :
    J.IsRightOrthogonal ↔ ∀ k : Fin (K - J.splitPos), (J.rightCore k)ᵀ.IsOrthonormalCols := by rfl
@[simp] theorem isRightOrthogonal_iff {J : JointMPS K D} :
    J.IsRightOrthogonal ↔ ∀ k : Fin (K - J.splitPos), (J.rightCore k)ᵀ.IsOrthonormalCols := by rfl

/-- Every prefix contraction matrix of a left-orthogonal `JointMPS` has orthonormal columns. -/
theorem isOrthonormalCols_prefixMat {J : JointMPS K D} (hL : J.IsLeftOrthogonal) (m : ℕ)
    (hm : m ≤ J.splitPos) : (J.prefixMat m hm).IsOrthonormalCols := by
  induction m with
  | zero =>
    rw [Matrix.isOrthonormalCols_iff]; ext a b
    have hab : a = b := fin_eq_of_eq_one J.rankLeft_zero a b
    subst hab
    rw [Matrix.mul_apply, Matrix.one_apply_eq, prefixMat_zero, Finset.sum_eq_single (fun _ ↦ 0)]
    · change (1 : ℝ) * 1 = 1; norm_num
    · intro x _ hx; exact False.elim (hx (funext fun t ↦ Fin.elim0 t))
    · intro h; exact False.elim (h (Finset.mem_univ _))
  | succ m ih =>
    have hprev := Matrix.isOrthonormalCols_iff.mp (ih (Nat.le_of_succ_le hm))
    have hcore := Matrix.isOrthonormalCols_iff.mp (hL ⟨m, hm⟩)
    rw [Matrix.isOrthonormalCols_iff]; ext β₁ β₂; rw [Matrix.mul_apply]
    let e := TensorTrain.finPrefixStepEquiv (α := Fin 2) m
    rw [← Fintype.sum_equiv e (fun p ↦ (J.prefixMat (m + 1) hm)ᵀ β₁ (e p) *
          J.prefixMat (m + 1) hm (e p) β₂) _ (fun _ ↦ rfl), Fintype.sum_prod_type]
    have hstep : ∀ (a : Fin m → Fin 2) (x : Fin 2) (β : Fin (J.rankLeft ⟨m + 1, _⟩)),
        J.prefixMat (m + 1) hm (e (a, x)) β =
          ∑ α : Fin (J.rankLeft ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩),
            J.prefixMat m (Nat.le_of_succ_le hm) a α * J.leftCore ⟨m, hm⟩ (α, x) β := fun a x β ↦ by
      rw [prefixMat_succ_apply]
      have ha : (fun i : Fin m ↦ e (a, x) i.castSucc) = a :=
        funext fun i ↦ by simp [e, TensorTrain.finPrefixStepEquiv_apply, i.2]
      rw [ha, show e (a, x) (Fin.last m) = x by simp [e, TensorTrain.finPrefixStepEquiv_apply]]
    simp_rw [Matrix.transpose_apply, hstep]
    calc ∑ a : Fin m → Fin 2, ∑ x : Fin 2,
            (∑ α₁, J.prefixMat m (Nat.le_of_succ_le hm) a α₁ * J.leftCore ⟨m, hm⟩ (α₁, x) β₁) *
            (∑ α₂, J.prefixMat m (Nat.le_of_succ_le hm) a α₂ * J.leftCore ⟨m, hm⟩ (α₂, x) β₂)
        = ∑ x : Fin 2, ∑ α₁, ∑ α₂,
            ((∑ a : Fin m → Fin 2, J.prefixMat m (Nat.le_of_succ_le hm) a α₁ *
                J.prefixMat m (Nat.le_of_succ_le hm) a α₂) *
              (J.leftCore ⟨m, hm⟩ (α₁, x) β₁ * J.leftCore ⟨m, hm⟩ (α₂, x) β₂)) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ ↦ ?_
          simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun α₁ _ ↦ ?_; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun α₂ _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
      _ = ∑ x : Fin 2, ∑ α₁, J.leftCore ⟨m, hm⟩ (α₁, x) β₁ * J.leftCore ⟨m, hm⟩ (α₁, x) β₂ := by
          refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun α₁ _ ↦ ?_
          rw [Finset.sum_eq_single α₁]
          · have h1 := congrArg (fun M ↦ M α₁ α₁) hprev
            simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h1
            rw [h1, one_mul]
          · intro α₂ _ hne
            have h0 := congrArg (fun M ↦ M α₁ α₂) hprev
            simp only [Matrix.mul_apply, Matrix.transpose_apply,
              Matrix.one_apply_ne (Ne.symm hne)] at h0
            rw [h0, zero_mul]
          · intro h; exact False.elim (h (Finset.mem_univ _))
      _ = ((J.leftCore ⟨m, hm⟩)ᵀ * J.leftCore ⟨m, hm⟩) β₁ β₂ := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
          exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun α₁ _ ↦ rfl
      _ = (1 : Matrix _ _ ℝ) β₁ β₂ := by rw [hcore]

/-- For a left-orthogonal `JointMPS`, `J.leftMat` has orthonormal columns. -/
theorem isOrthonormalCols_leftMat {J : JointMPS K D} (hL : J.IsLeftOrthogonal) :
    J.leftMat.IsOrthonormalCols := isOrthonormalCols_prefixMat hL J.splitPos le_rfl

private lemma suffix_ind {n : ℕ} (P : (m : ℕ) → m ≤ n → Prop) (hn : P n le_rfl)
    (hstep : ∀ m (hlt : m < n), P (m + 1) hlt → P m hlt.le) (m : ℕ) (hm : m ≤ n) : P m hm := by
  generalize hk : n - m = k
  induction k generalizing m with
  | zero => have hmn : m = n := by omega
            subst hmn; exact hn
  | succ k ih => have hlt : m < n := by omega
                 exact hstep m hlt (ih (m + 1) hlt (by omega))

/-- Every suffix contraction matrix of a right-orthogonal `JointMPS` has orthonormal rows. -/
theorem isOrthonormalCols_transpose_suffixMat {J : JointMPS K D} (hR : J.IsRightOrthogonal)
    (m : ℕ) (hm : m ≤ K - J.splitPos) : (J.suffixMat m hm)ᵀ.IsOrthonormalCols := by
  refine suffix_ind (fun m hm ↦ (J.suffixMat m hm)ᵀ.IsOrthonormalCols) ?_ ?_ m hm
  · rw [Matrix.isOrthonormalCols_iff, Matrix.transpose_transpose]; ext a b
    have hab : a = b := fin_eq_of_eq_one J.rankRight_last a b
    subst hab
    rw [Matrix.mul_apply, Matrix.one_apply_eq, suffixMat_last, Finset.sum_eq_single (fun _ ↦ 0)]
    · change (1 : ℝ) * 1 = 1; norm_num
    · intro x _ hx; exact False.elim (hx (funext fun t ↦ Fin.elim0 ⟨t.1, by omega⟩))
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · intro m hlt ih
    have hnext := Matrix.isOrthonormalCols_iff.mp ih; rw [Matrix.transpose_transpose] at hnext
    have hcore := Matrix.isOrthonormalCols_iff.mp (hR ⟨m, hlt⟩)
    rw [Matrix.transpose_transpose] at hcore
    rw [Matrix.isOrthonormalCols_iff, Matrix.transpose_transpose]; ext α₁ α₂; rw [Matrix.mul_apply]
    let e := TensorTrain.finSuffixStepEquiv (α := Fin 2) (K - J.splitPos) m hlt
    rw [← Fintype.sum_equiv e (fun p ↦ J.suffixMat m hlt.le α₁ (e p) *
          (J.suffixMat m hlt.le)ᵀ (e p) α₂) _ (fun _ ↦ rfl), Fintype.sum_prod_type]
    have hstep : ∀ (x : Fin 2) (b : Fin (K - J.splitPos - (m + 1)) → Fin 2)
        (α : Fin (J.rankRight ⟨m, Nat.lt_succ_of_le hlt.le⟩)),
        J.suffixMat m hlt.le α (e (x, b)) =
          ∑ β : Fin (J.rankRight ⟨m + 1, Nat.lt_succ_of_le hlt⟩),
            J.rightCore ⟨m, hlt⟩ α (x, β) * J.suffixMat (m + 1) hlt β b := fun x b α ↦ by
      rw [suffixMat_lt_apply J m hlt]; simp [e]
    simp_rw [Matrix.transpose_apply, hstep]
    calc ∑ x : Fin 2, ∑ b : Fin (K - J.splitPos - (m + 1)) → Fin 2,
            (∑ β₁, J.rightCore ⟨m, hlt⟩ α₁ (x, β₁) * J.suffixMat (m + 1) hlt β₁ b) *
            (∑ β₂, J.rightCore ⟨m, hlt⟩ α₂ (x, β₂) * J.suffixMat (m + 1) hlt β₂ b)
        = ∑ x : Fin 2, ∑ β₁, ∑ β₂,
            ((J.rightCore ⟨m, hlt⟩ α₁ (x, β₁) * J.rightCore ⟨m, hlt⟩ α₂ (x, β₂)) *
              (∑ b : Fin (K - J.splitPos - (m + 1)) → Fin 2,
                J.suffixMat (m + 1) hlt β₁ b * J.suffixMat (m + 1) hlt β₂ b)) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun β₁ _ ↦ ?_; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun β₂ _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
      _ = ∑ x : Fin 2, ∑ β₁, J.rightCore ⟨m, hlt⟩ α₁ (x, β₁) * J.rightCore ⟨m, hlt⟩ α₂ (x, β₁) := by
          refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun β₁ _ ↦ ?_
          rw [Finset.sum_eq_single β₁]
          · have h1 := congrArg (fun M ↦ M β₁ β₁) hnext
            simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h1
            rw [h1, mul_one]
          · intro β₂ _ hne
            have h0 := congrArg (fun M ↦ M β₁ β₂) hnext
            simp only [Matrix.mul_apply, Matrix.transpose_apply,
              Matrix.one_apply_ne (Ne.symm hne)] at h0
            rw [h0, mul_zero]
          · intro h; exact False.elim (h (Finset.mem_univ _))
      _ = (J.rightCore ⟨m, hlt⟩ * (J.rightCore ⟨m, hlt⟩)ᵀ) α₁ α₂ := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type]
          exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun β₁ _ ↦ rfl
      _ = (1 : Matrix _ _ ℝ) α₁ α₂ := by rw [hcore]

/-- For a right-orthogonal `JointMPS`, `J.rightMat` has orthonormal rows. -/
theorem isOrthonormalCols_transpose_rightMat {J : JointMPS K D} (hR : J.IsRightOrthogonal) :
    J.rightMatᵀ.IsOrthonormalCols := isOrthonormalCols_transpose_suffixMat hR 0 (Nat.zero_le _)

/-- **Core inner-product reduction (`BKPsqpinvit.tex`, L1808–1813)**:
for left- and right-orthogonal `J`, `⟪x_i, x_j⟫ = tr((X̌_i)ᵀ X̌_j)`. -/
theorem inner_eval_eq_trace_mul {J : JointMPS K D} (hL : J.IsLeftOrthogonal)
    (hR : J.IsRightOrthogonal) (i j : Fin D) :
    ⟪TensorTrain.tensorEuclideanEquiv K 2 (J.eval i),
        TensorTrain.tensorEuclideanEquiv K 2 (J.eval j)⟫_ℝ =
      Matrix.trace ((J.evCore i)ᵀ * J.evCore j) := by
  have hP := Matrix.isOrthonormalCols_iff.mp (isOrthonormalCols_leftMat hL)
  have hQ := Matrix.isOrthonormalCols_iff.mp (isOrthonormalCols_transpose_rightMat hR)
  rw [Matrix.transpose_transpose] at hQ
  rw [TensorTrain.inner_tensorEuclideanEquiv, Matrix.frobeniusInner_def]
  let e := TensorTrain.finSplitEquiv (α := Fin 2) K J.splitPos J.splitPos_le
  rw [← Fintype.sum_equiv e.symm (fun p ↦ J.eval i (e.symm p) * J.eval j (e.symm p))
      (fun α ↦ J.eval i α * J.eval j α) (fun _ ↦ rfl), Fintype.sum_prod_type]
  have hunf :
      (∑ a : Fin J.splitPos → Fin 2, ∑ b : Fin (K - J.splitPos) → Fin 2,
          J.eval i (e.symm (a, b)) * J.eval j (e.symm (a, b))) =
        Matrix.trace ((TensorTrain.unfolding J.splitPos J.splitPos_le (J.eval i))ᵀ *
          TensorTrain.unfolding J.splitPos J.splitPos_le (J.eval j)) := by
    rw [matrix_trace_transpose_mul]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
      rw [TensorTrain.unfolding_apply, TensorTrain.unfolding_apply]
  rw [hunf, unfolding_eval, unfolding_eval]
  have hred : (J.leftMat * J.evCore i * J.rightMat)ᵀ * (J.leftMat * J.evCore j * J.rightMat) =
      J.rightMatᵀ * ((J.evCore i)ᵀ * J.evCore j * J.rightMat) := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul]
    calc J.rightMatᵀ * ((J.evCore i)ᵀ * J.leftMatᵀ) * (J.leftMat * J.evCore j * J.rightMat)
        = J.rightMatᵀ * ((J.evCore i)ᵀ * (J.leftMatᵀ * J.leftMat) * J.evCore j * J.rightMat) := by
            simp [Matrix.mul_assoc]
      _ = J.rightMatᵀ * ((J.evCore i)ᵀ * J.evCore j * J.rightMat) := by rw [hP, Matrix.mul_one]
  rw [hred, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc, hQ, Matrix.mul_one]

/-- **Core norm reduction (`BKPsqpinvit.tex`, L1810)**: `‖x_i‖^2 = tr((X̌_i)ᵀ X̌_i)`. -/
theorem norm_sq_eval_eq_trace {J : JointMPS K D} (hL : J.IsLeftOrthogonal)
    (hR : J.IsRightOrthogonal) (i : Fin D) :
    ‖TensorTrain.tensorEuclideanEquiv K 2 (J.eval i)‖ ^ 2 =
      Matrix.trace ((J.evCore i)ᵀ * J.evCore i) := by
  rw [← real_inner_self_eq_norm_sq, inner_eval_eq_trace_mul hL hR i i]

/-- Particle-number sector grading of a `JointMPS K D` in the `N`-particle Fock sector. -/
def IsSectorGraded (N : ℕ) (J : JointMPS K D)
    (qLeft : (k : Fin (J.splitPos + 1)) → Fin (J.rankLeft k) → ℕ)
    (qRight : (k : Fin (K - J.splitPos + 1)) → Fin (J.rankRight k) → ℕ) : Prop :=
  (∀ a : Fin (J.rankLeft 0), qLeft 0 a = 0) ∧
    (∀ b : Fin (J.rankRight (Fin.last (K - J.splitPos))),
      qRight (Fin.last (K - J.splitPos)) b = N) ∧
    (∀ (k : Fin J.splitPos) (a : Fin (J.rankLeft k.castSucc)) (x : Fin 2)
        (b : Fin (J.rankLeft k.succ)),
      J.leftCore k (a, x) b ≠ 0 → qLeft k.castSucc a + fermionWeight x = qLeft k.succ b) ∧
    (∀ (i : Fin D) (a : Fin (J.rankLeft (Fin.last J.splitPos))) (b : Fin (J.rankRight 0)),
      J.evCore i a b ≠ 0 → qLeft (Fin.last J.splitPos) a = qRight 0 b) ∧
    (∀ (k : Fin (K - J.splitPos)) (a : Fin (J.rankRight k.castSucc)) (x : Fin 2)
        (b : Fin (J.rankRight k.succ)),
      J.rightCore k a (x, b) ≠ 0 → qRight k.castSucc a + fermionWeight x = qRight k.succ b)

/-- Definitional expansion of `JointMPS.IsSectorGraded`. -/
theorem isSectorGraded_def (N : ℕ) (J : JointMPS K D)
    (qLeft : (k : Fin (J.splitPos + 1)) → Fin (J.rankLeft k) → ℕ)
    (qRight : (k : Fin (K - J.splitPos + 1)) → Fin (J.rankRight k) → ℕ) :
    J.IsSectorGraded N qLeft qRight ↔
      (∀ a : Fin (J.rankLeft 0), qLeft 0 a = 0) ∧
        (∀ b : Fin (J.rankRight (Fin.last (K - J.splitPos))),
          qRight (Fin.last (K - J.splitPos)) b = N) ∧
        (∀ (k : Fin J.splitPos) (a : Fin (J.rankLeft k.castSucc)) (x : Fin 2)
            (b : Fin (J.rankLeft k.succ)),
          J.leftCore k (a, x) b ≠ 0 → qLeft k.castSucc a + fermionWeight x = qLeft k.succ b) ∧
        (∀ (i : Fin D) (a : Fin (J.rankLeft (Fin.last J.splitPos))) (b : Fin (J.rankRight 0)),
          J.evCore i a b ≠ 0 → qLeft (Fin.last J.splitPos) a = qRight 0 b) ∧
        (∀ (k : Fin (K - J.splitPos)) (a : Fin (J.rankRight k.castSucc)) (x : Fin 2)
            (b : Fin (J.rankRight k.succ)),
          J.rightCore k a (x, b) ≠ 0 →
            qRight k.castSucc a + fermionWeight x = qRight k.succ b) := by rfl

private lemma prefixMat_qLeft_eq {N : ℕ} {J : JointMPS K D}
    {qLeft : (k : Fin (J.splitPos + 1)) → Fin (J.rankLeft k) → ℕ}
    {qRight : (k : Fin (K - J.splitPos + 1)) → Fin (J.rankRight k) → ℕ}
    (hS : J.IsSectorGraded N qLeft qRight) (m : ℕ) (hm : m ≤ J.splitPos)
    (a : Fin m → Fin 2) (β : Fin (J.rankLeft ⟨m, Nat.lt_succ_of_le hm⟩))
    (hne : J.prefixMat m hm a β ≠ 0) :
    qLeft ⟨m, Nat.lt_succ_of_le hm⟩ β = ∑ t : Fin m, fermionWeight (a t) := by
  induction m with
  | zero => simpa using hS.1 β
  | succ m ih =>
    rw [prefixMat_succ_apply] at hne
    obtain ⟨α, _, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have h1 := ih (Nat.le_of_succ_le hm) (fun t ↦ a t.castSucc) α (left_ne_zero_of_mul hterm)
    have h2 := hS.2.2.1 ⟨m, hm⟩ α (a (Fin.last m)) β (right_ne_zero_of_mul hterm)
    rw [Fin.sum_univ_castSucc, ← h1]; exact h2.symm

private lemma suffixMat_qRight_add_eq {N : ℕ} {J : JointMPS K D}
    {qLeft : (k : Fin (J.splitPos + 1)) → Fin (J.rankLeft k) → ℕ}
    {qRight : (k : Fin (K - J.splitPos + 1)) → Fin (J.rankRight k) → ℕ}
    (hS : J.IsSectorGraded N qLeft qRight) (m : ℕ) (hm : m ≤ K - J.splitPos) :
    ∀ (α : Fin (J.rankRight ⟨m, Nat.lt_succ_of_le hm⟩))
      (c : Fin (K - J.splitPos - m) → Fin 2),
      J.suffixMat m hm α c ≠ 0 →
        qRight ⟨m, Nat.lt_succ_of_le hm⟩ α + ∑ t : Fin (K - J.splitPos - m), fermionWeight (c t) =
          N := by
  refine suffix_ind (fun m hm ↦ ∀ (α : Fin (J.rankRight ⟨m, Nat.lt_succ_of_le hm⟩))
      (c : Fin (K - J.splitPos - m) → Fin 2),
      J.suffixMat m hm α c ≠ 0 →
        qRight ⟨m, Nat.lt_succ_of_le hm⟩ α + ∑ t : Fin (K - J.splitPos - m), fermionWeight (c t) =
          N) ?_ ?_ m hm
  · intro α c _
    have hs : (∑ t : Fin (K - J.splitPos - (K - J.splitPos)), fermionWeight (c t)) = 0 :=
      Finset.sum_eq_zero fun t _ ↦ False.elim (Nat.not_lt_zero _ (by omega : t.1 < 0))
    rw [hs, add_zero]; exact hS.2.1 α
  · intro m hlt ih α c hne
    rw [suffixMat_lt_apply J m hlt] at hne
    obtain ⟨β, _, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    set xb := (TensorTrain.finSuffixStepEquiv (K - J.splitPos) m hlt).symm c
    have h1 : qRight ⟨m, Nat.lt_succ_of_le hlt.le⟩ α + fermionWeight xb.1 =
        qRight ⟨m + 1, Nat.lt_succ_of_le hlt⟩ β :=
      hS.2.2.2.2 ⟨m, hlt⟩ α xb.1 β (left_ne_zero_of_mul hterm)
    have h2 := ih β xb.2 (right_ne_zero_of_mul hterm)
    have hsum : (∑ t : Fin (K - J.splitPos - m), fermionWeight (c t)) =
        fermionWeight xb.1 + ∑ t : Fin (K - J.splitPos - (m + 1)), fermionWeight (xb.2 t) := by
      let e0 : Fin ((K - J.splitPos - (m + 1)) + 1) ≃ Fin (K - J.splitPos - m) :=
        finCongr (by omega)
      rw [← Fintype.sum_equiv e0 (fun t ↦ fermionWeight (c (e0 t))) _ (fun _ ↦ rfl),
        Fin.sum_univ_succ]
      exact congrArg₂ (· + ·)
        (congrArg fermionWeight (finSuffixStepEquiv_symm_fst hlt c).symm)
        (Finset.sum_congr rfl fun t _ ↦
          congrArg fermionWeight (finSuffixStepEquiv_symm_snd hlt c t).symm)
    rw [hsum, ← add_assoc, h1, h2]

/-- Every tensor represented by a sector-graded `JointMPS` belongs to `fockSectorSubmodule K N`. -/
theorem eval_mem_fockSectorSubmodule_of_isSectorGraded {N : ℕ} {J : JointMPS K D}
    {qLeft : (k : Fin (J.splitPos + 1)) → Fin (J.rankLeft k) → ℕ}
    {qRight : (k : Fin (K - J.splitPos + 1)) → Fin (J.rankRight k) → ℕ}
    (hS : J.IsSectorGraded N qLeft qRight) (i : Fin D) :
    TensorTrain.tensorEuclideanEquiv K 2 (J.eval i) ∈ fockSectorSubmodule K N := by
  rw [tensorEuclideanEquiv_mem_fockSectorSubmodule_iff, TensorTrain.inQuantumSector_iff]
  intro α hne_N; by_contra hval
  rw [eval_apply, Matrix.mul_apply] at hval
  obtain ⟨γR, _, hR⟩ := Finset.exists_ne_zero_of_sum_ne_zero hval
  have hLR := left_ne_zero_of_mul hR; rw [Matrix.mul_apply] at hLR
  obtain ⟨γL, _, hL⟩ := Finset.exists_ne_zero_of_sum_ne_zero hLR
  set ab := TensorTrain.finSplitEquiv K J.splitPos J.splitPos_le α
  have hqL : qLeft (Fin.last J.splitPos) γL = ∑ t : Fin J.splitPos, fermionWeight (ab.1 t) :=
    prefixMat_qLeft_eq hS J.splitPos le_rfl ab.1 γL (left_ne_zero_of_mul hL)
  have hqEv := hS.2.2.2.1 i γL γR (right_ne_zero_of_mul hL)
  have hqR : qRight 0 γR + ∑ t : Fin (K - J.splitPos), fermionWeight (ab.2 t) = N :=
    suffixMat_qRight_add_eq hS 0 (Nat.zero_le _) γR ab.2 (right_ne_zero_of_mul hR)
  have htot : (∑ q : Fin K, fermionWeight (α q)) =
      (∑ t : Fin J.splitPos, fermionWeight (ab.1 t)) +
        ∑ t : Fin (K - J.splitPos), fermionWeight (ab.2 t) := by
    let e : Fin J.splitPos ⊕ Fin (K - J.splitPos) ≃ Fin K :=
      finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le J.splitPos_le))
    rw [← Fintype.sum_equiv e (fun u ↦ fermionWeight (α (e u))) _ (fun _ ↦ rfl),
      Fintype.sum_sum_type]
    rfl
  exact hne_N (by rw [htot, ← hqL, hqEv]; exact hqR)

/-- Sector-`n` diagonal block `X̌_n^{(i)}` of the eigenvector core (`eq:evspecific`, L1773). -/
def evCoreBlock (J : JointMPS K D) (qL : Fin (J.rankLeft (Fin.last J.splitPos)) → ℕ)
    (qR : Fin (J.rankRight 0) → ℕ) (i : Fin D) (n : ℕ) :
    Matrix {a : Fin (J.rankLeft (Fin.last J.splitPos)) // qL a = n}
      {b : Fin (J.rankRight 0) // qR b = n} ℝ :=
  Matrix.of fun a b ↦ J.evCore i a.1 b.1
/-- Definitional expansion of `JointMPS.evCoreBlock`. -/
theorem evCoreBlock_def (J : JointMPS K D) (qL : Fin (J.rankLeft (Fin.last J.splitPos)) → ℕ)
    (qR : Fin (J.rankRight 0) → ℕ) (i : Fin D) (n : ℕ) :
    J.evCoreBlock qL qR i n = Matrix.of fun a b ↦ J.evCore i a.1 b.1 := by rfl
@[simp] theorem evCoreBlock_apply (J : JointMPS K D)
    (qL : Fin (J.rankLeft (Fin.last J.splitPos)) → ℕ) (qR : Fin (J.rankRight 0) → ℕ)
    (i : Fin D) (n : ℕ) (a : {a : Fin (J.rankLeft (Fin.last J.splitPos)) // qL a = n})
    (b : {b : Fin (J.rankRight 0) // qR b = n}) :
    J.evCoreBlock qL qR i n a b = J.evCore i a.1 b.1 := by rfl

/-- **Sector-decomposed core inner-product formula (`BKPsqpinvit.tex`, L1810, L1813)**:
`⟪x_i, x_j⟫ = ∑_{n ∈ K_p} tr((X̌_n^{(i)})ᵀ X̌_n^{(j)})`. -/
theorem inner_eval_eq_sum_sectorRange_trace {N : ℕ} {J : JointMPS K D}
    {qL : Fin (J.rankLeft (Fin.last J.splitPos)) → ℕ} {qR : Fin (J.rankRight 0) → ℕ}
    (hL : J.IsLeftOrthogonal) (hR : J.IsRightOrthogonal)
    (hev : ∀ (k : Fin D) a b, J.evCore k a b ≠ 0 → qL a = qR b)
    (hrange : ∀ b, qR b ∈ sectorRange K N J.splitPos) (i j : Fin D) :
    ⟪TensorTrain.tensorEuclideanEquiv K 2 (J.eval i),
        TensorTrain.tensorEuclideanEquiv K 2 (J.eval j)⟫_ℝ =
      ∑ n ∈ sectorRange K N J.splitPos,
        Matrix.trace ((J.evCoreBlock qL qR i n)ᵀ * J.evCoreBlock qL qR j n) := by
  rw [inner_eval_eq_trace_mul hL hR i j, matrix_trace_transpose_mul, Finset.sum_comm]
  simp_rw [matrix_trace_transpose_mul, evCoreBlock_apply]
  rw [(Finset.sum_fiberwise_of_maps_to (fun b _ ↦ hrange b)
    (fun b : Fin (J.rankRight 0) ↦
      ∑ a : Fin (J.rankLeft (Fin.last J.splitPos)), J.evCore i a b * J.evCore j a b)).symm]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [sum_filter_eq_sum_subtype (fun b ↦ qR b = n)
    (fun b ↦ ∑ a : Fin (J.rankLeft (Fin.last J.splitPos)), J.evCore i a b * J.evCore j a b)]
  rw [show (∑ a : {a : Fin (J.rankLeft (Fin.last J.splitPos)) // qL a = n},
      ∑ b : {b : Fin (J.rankRight 0) // qR b = n}, J.evCore i a.1 b.1 * J.evCore j a.1 b.1) =
    ∑ b : {b : Fin (J.rankRight 0) // qR b = n},
      ∑ a : {a : Fin (J.rankLeft (Fin.last J.splitPos)) // qL a = n},
        J.evCore i a.1 b.1 * J.evCore j a.1 b.1 from Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← sum_filter_eq_sum_subtype (fun a ↦ qL a = n) (fun a ↦ J.evCore i a b.1 * J.evCore j a b.1)]
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun a _ ha ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
  have hz : J.evCore i a b.1 = 0 := by by_contra hne; exact ha ((hev i a b.1 hne).trans b.2)
  rw [hz, zero_mul]

/-- **Sector-decomposed core norm formula (`BKPsqpinvit.tex`, L1810)**:
`‖x_i‖^2 = ∑_{n ∈ K_p} tr((X̌_n^{(i)})ᵀ X̌_n^{(i)})`. -/
theorem norm_sq_eval_eq_sum_sectorRange_trace {N : ℕ} {J : JointMPS K D}
    {qL : Fin (J.rankLeft (Fin.last J.splitPos)) → ℕ} {qR : Fin (J.rankRight 0) → ℕ}
    (hL : J.IsLeftOrthogonal) (hR : J.IsRightOrthogonal)
    (hev : ∀ (k : Fin D) a b, J.evCore k a b ≠ 0 → qL a = qR b)
    (hrange : ∀ b, qR b ∈ sectorRange K N J.splitPos) (i : Fin D) :
    ‖TensorTrain.tensorEuclideanEquiv K 2 (J.eval i)‖ ^ 2 =
      ∑ n ∈ sectorRange K N J.splitPos,
        Matrix.trace ((J.evCoreBlock qL qR i n)ᵀ * J.evCoreBlock qL qR i n) := by
  rw [← real_inner_self_eq_norm_sq, inner_eval_eq_sum_sectorRange_trace hL hR hev hrange i i]

/-- Direct eigenvector-core transformation `transformEvCore J W` applying `W` directly to
`J.evCore` while keeping all orbital cores unchanged (`BKPsqpinvit.tex`, L1814–1815). -/
abbrev transformEvCore {D₁ D₂ : ℕ} (J : JointMPS K D₁) (W : Matrix (Fin D₁) (Fin D₂) ℝ) :
    JointMPS K D₂ where
  splitPos := J.splitPos
  splitPos_le := J.splitPos_le
  rankLeft := J.rankLeft
  rankLeft_zero := J.rankLeft_zero
  rankRight := J.rankRight
  rankRight_last := J.rankRight_last
  leftCore := J.leftCore
  rightCore := J.rightCore
  evCore j := ∑ i : Fin D₁, W i j • J.evCore i

private lemma prefixMat_transformEvCore {D₁ D₂ : ℕ} (J : JointMPS K D₁)
    (W : Matrix (Fin D₁) (Fin D₂) ℝ) (m : ℕ) (hm : m ≤ J.splitPos) :
    (J.transformEvCore W).prefixMat m hm = J.prefixMat m hm := by
  induction m with
  | zero => rw [prefixMat_zero, prefixMat_zero]
  | succ m ih =>
    ext f β; rw [prefixMat_succ_apply, prefixMat_succ_apply]
    exact Finset.sum_congr rfl fun α _ ↦ by
      rw [congrFun (congrFun (ih (Nat.le_of_succ_le hm)) _) α]

private lemma suffixMat_transformEvCore {D₁ D₂ : ℕ} (J : JointMPS K D₁)
    (W : Matrix (Fin D₁) (Fin D₂) ℝ) (m : ℕ) (hm : m ≤ K - J.splitPos) :
    (J.transformEvCore W).suffixMat m hm = J.suffixMat m hm := by
  refine suffix_ind (fun m hm ↦ (J.transformEvCore W).suffixMat m hm = J.suffixMat m hm) ?_ ?_ m hm
  · rw [suffixMat_last, suffixMat_last]
  · intro m hlt ih; ext α c
    rw [suffixMat_lt_apply (J.transformEvCore W) m hlt, suffixMat_lt_apply J m hlt]
    exact Finset.sum_congr rfl fun β _ ↦ by rw [congrFun (congrFun ih β) _]

/-- Evaluation of `J.transformEvCore W` is the linear combination `(X W)_j = ∑_i W_{ij} x_i`
(`BKPsqpinvit.tex`, L1814–1815). -/
theorem eval_transformEvCore {D₁ D₂ : ℕ} (J : JointMPS K D₁) (W : Matrix (Fin D₁) (Fin D₂) ℝ)
    (j : Fin D₂) (α : Fin K → Fin 2) :
    (J.transformEvCore W).eval j α = ∑ i : Fin D₁, W i j * J.eval i α := by
  have hL : (J.transformEvCore W).leftMat = J.leftMat :=
    prefixMat_transformEvCore J W J.splitPos le_rfl
  have hR : (J.transformEvCore W).rightMat = J.rightMat :=
    suffixMat_transformEvCore J W 0 (Nat.zero_le _)
  have hmul : J.leftMat * (∑ i : Fin D₁, W i j • J.evCore i) * J.rightMat =
      ∑ i : Fin D₁, W i j • (J.leftMat * J.evCore i * J.rightMat) := by
    rw [Matrix.mul_sum, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.mul_smul, Matrix.smul_mul]
  rw [eval_apply, hL, hR]
  change (J.leftMat * (∑ i : Fin D₁, W i j • J.evCore i) * J.rightMat) _ _ = _
  rw [hmul, Matrix.sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [eval_apply]

/-- Euclidean-space form of `eval_transformEvCore`:
`tensorEuclideanEquiv ((J.transformEvCore W).eval j) = linCombVec (J.eval) W j`. -/
theorem tensorEuclideanEquiv_eval_transformEvCore {D₁ D₂ : ℕ} (J : JointMPS K D₁)
    (W : Matrix (Fin D₁) (Fin D₂) ℝ) (j : Fin D₂) :
    TensorTrain.tensorEuclideanEquiv K 2 ((J.transformEvCore W).eval j) =
      linCombVec (fun i ↦ TensorTrain.tensorEuclideanEquiv K 2 (J.eval i)) W j := by
  ext α
  rw [TensorTrain.ofLp_tensorEuclideanEquiv, eval_transformEvCore, linCombVec_apply]
  simp [WithLp.ofLp_sum, WithLp.ofLp_smul]

/-- `transformEvCore` preserves left-orthogonality. -/
theorem isLeftOrthogonal_transformEvCore {D₁ D₂ : ℕ} {J : JointMPS K D₁}
    (hL : J.IsLeftOrthogonal) (W : Matrix (Fin D₁) (Fin D₂) ℝ) :
    (J.transformEvCore W).IsLeftOrthogonal := hL

/-- `transformEvCore` preserves right-orthogonality. -/
theorem isRightOrthogonal_transformEvCore {D₁ D₂ : ℕ} {J : JointMPS K D₁}
    (hR : J.IsRightOrthogonal) (W : Matrix (Fin D₁) (Fin D₂) ℝ) :
    (J.transformEvCore W).IsRightOrthogonal := hR

/-- `transformEvCore` preserves particle-number sector grading. -/
theorem isSectorGraded_transformEvCore {N D₁ D₂ : ℕ} {J : JointMPS K D₁}
    {qLeft : (k : Fin (J.splitPos + 1)) → Fin (J.rankLeft k) → ℕ}
    {qRight : (k : Fin (K - J.splitPos + 1)) → Fin (J.rankRight k) → ℕ}
    (hS : J.IsSectorGraded N qLeft qRight) (W : Matrix (Fin D₁) (Fin D₂) ℝ) :
    (J.transformEvCore W).IsSectorGraded N qLeft qRight := by
  refine ⟨hS.1, hS.2.1, hS.2.2.1, ?_, hS.2.2.2.2⟩
  intro j a b hne
  change (∑ i : Fin D₁, W i j • J.evCore i) a b ≠ 0 at hne
  rw [Matrix.sum_apply] at hne
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  rw [Matrix.smul_apply, smul_eq_mul] at hi
  exact hS.2.2.2.1 i a b (right_ne_zero_of_mul hi)

/-! #### Block-Diagonal Concatenation of `D` Sector-Graded MPSs (`BKPsqpinvit.tex`, L1731–1775) -/

private noncomputable def sigmaFinEquiv {D : ℕ} (r : Fin D → ℕ) :
    (Σ i : Fin D, Fin (r i)) ≃ Fin (∑ i : Fin D, r i) :=
  Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma])

/-- Left concatenated bond rank of `ofSectorTTs T p hp`. -/
def concatLeftRank (T : Fin D → TensorTrain K 2) (p : ℕ) (hp : p ≤ K) (k : Fin (p + 1)) : ℕ :=
  if k.1 = 0 then 1 else ∑ i : Fin D, (T i).rank ⟨k.1, by omega⟩

/-- Right concatenated bond rank of `ofSectorTTs T p hp`. -/
def concatRightRank (T : Fin D → TensorTrain K 2) (p : ℕ) (hp : p ≤ K)
    (k : Fin (K - p + 1)) : ℕ :=
  if k.1 = K - p then 1 else ∑ i : Fin D, (T i).rank ⟨p + k.1, by omega⟩

/-- Boundary left rank of `concatLeftRank` is `1`. -/
theorem concatLeftRank_zero (T : Fin D → TensorTrain K 2) (p : ℕ) (hp : p ≤ K) :
    concatLeftRank T p hp 0 = 1 := by simp [concatLeftRank]

/-- Boundary right rank of `concatRightRank` is `1`. -/
theorem concatRightRank_last (T : Fin D → TensorTrain K 2) (p : ℕ) (hp : p ≤ K) :
    concatRightRank T p hp (Fin.last (K - p)) = 1 := by simp [concatRightRank]

private noncomputable def leftBondEquiv (T : Fin D → TensorTrain K 2) (p : ℕ) (hp : p ≤ K)
    (k : Fin (p + 1)) (hk : k.1 ≠ 0) :
    (Σ i : Fin D, Fin ((T i).rank ⟨k.1, by omega⟩)) ≃ Fin (concatLeftRank T p hp k) :=
  (sigmaFinEquiv fun i ↦ (T i).rank ⟨k.1, by omega⟩).trans
    (finCongr (by simp [concatLeftRank, hk]))

private noncomputable def rightBondEquiv (T : Fin D → TensorTrain K 2) (p : ℕ) (hp : p ≤ K)
    (k : Fin (K - p + 1)) (hk : k.1 ≠ K - p) :
    (Σ i : Fin D, Fin ((T i).rank ⟨p + k.1, by omega⟩)) ≃ Fin (concatRightRank T p hp k) :=
  (sigmaFinEquiv fun i ↦ (T i).rank ⟨p + k.1, by omega⟩).trans
    (finCongr (by simp [concatRightRank, hk]))

private lemma leftBondEquiv_symm_apply (T : Fin D → TensorTrain K 2) (p : ℕ) (hp : p ≤ K)
    (k : Fin (p + 1)) (hk₁ hk₂ : k.1 ≠ 0) (x : Σ i : Fin D, Fin ((T i).rank ⟨k.1, by omega⟩)) :
    (leftBondEquiv T p hp k hk₁).symm (leftBondEquiv T p hp k hk₂ x) = x :=
  Equiv.symm_apply_apply (leftBondEquiv T p hp k hk₁) x

private lemma rightBondEquiv_symm_apply (T : Fin D → TensorTrain K 2) (p : ℕ) (hp : p ≤ K)
    (k : Fin (K - p + 1)) (hk₁ hk₂ : k.1 ≠ K - p)
    (x : Σ i : Fin D, Fin ((T i).rank ⟨p + k.1, by omega⟩)) :
    (rightBondEquiv T p hp k hk₁).symm (rightBondEquiv T p hp k hk₂ x) = x :=
  Equiv.symm_apply_apply (rightBondEquiv T p hp k hk₁) x

/-- Left concatenated orbital core at site `k < p` (`BKPsqpinvit.tex`, L1741–1751). -/
noncomputable def concatLeftCore (T : Fin D → TensorTrain K 2) (p : ℕ) (hp : p ≤ K) (k : Fin p) :
    Matrix (Fin (concatLeftRank T p hp k.castSucc) × Fin 2)
      (Fin (concatLeftRank T p hp k.succ)) ℝ :=
  Matrix.of fun pα β ↦
    let ⟨j, b⟩ := (leftBondEquiv T p hp k.succ (Nat.succ_ne_zero k.1)).symm β
    if hk0 : k.1 = 0 then
      (T j).core ⟨k.1, Nat.lt_of_lt_of_le k.2 hp⟩
        (⟨0, by
            have h0 : (⟨k.1, Nat.lt_of_lt_of_le k.2 hp⟩ : Fin K).castSucc = 0 := Fin.ext hk0
            rw [h0, (T j).rank_zero]; exact Nat.zero_lt_one⟩, pα.2) b
    else
      let ⟨i, a⟩ := (leftBondEquiv T p hp k.castSucc hk0).symm pα.1
      if hij : i = j then (T j).core ⟨k.1, Nat.lt_of_lt_of_le k.2 hp⟩ (hij ▸ a, pα.2) b else 0

/-- Right concatenated orbital core at site `p + k` (`k < K - p`, L1741–1751). -/
noncomputable def concatRightCore (T : Fin D → TensorTrain K 2) (p : ℕ) (hp : p ≤ K)
    (k : Fin (K - p)) :
    Matrix (Fin (concatRightRank T p hp k.castSucc))
      (Fin 2 × Fin (concatRightRank T p hp k.succ)) ℝ :=
  Matrix.of fun α pβ ↦
    let ⟨i, a⟩ := (rightBondEquiv T p hp k.castSucc (Nat.ne_of_lt k.2)).symm α
    let k' : Fin K := ⟨p + k.1, by omega⟩
    if hkL : k.succ.1 = K - p then
      (T i).core k' (a, pβ.1)
        (Fin.cast (by congr 1; exact Fin.ext (by simp [k']; simp only [Fin.val_succ] at hkL; omega))
          (T i).lastRankIdx)
    else
      let ⟨j, b⟩ := (rightBondEquiv T p hp k.succ hkL).symm pβ.2
      if hij : i = j then (T i).core k' (a, pβ.1) (hij ▸ b) else 0

/-- Eigenvector selector core `X̌` for `ofSectorTTs T p hp` at cut `p` (L1752–1774). -/
noncomputable def concatEvCore (T : Fin D → TensorTrain K 2) (p : ℕ) (hp : p ≤ K) (i : Fin D) :
    Matrix (Fin (concatLeftRank T p hp (Fin.last p))) (Fin (concatRightRank T p hp 0)) ℝ :=
  Matrix.of fun γL γR ↦
    if hp0 : p = 0 then
      if hpK : (0 : Fin (K - p + 1)).1 = K - p then 1
      else
        let ⟨jR, _⟩ := (rightBondEquiv T p hp 0 hpK).symm γR
        if jR = i then 1 else 0
    else
      let ⟨jL, αL⟩ := (leftBondEquiv T p hp (Fin.last p) hp0).symm γL
      if hpK : (0 : Fin (K - p + 1)).1 = K - p then
        if jL = i then 1 else 0
      else
        let ⟨jR, αR⟩ := (rightBondEquiv T p hp 0 hpK).symm γR
        if jL = i ∧ jR = i ∧ αL.1 = αR.1 then 1 else 0

/-- Block-diagonal concatenation of `D` tensor trains `T : Fin D → TensorTrain K 2` into a single
`JointMPS K D` with eigenvector core inserted at bond position `p ≤ K` (L1731–1775). -/
noncomputable abbrev ofSectorTTs (T : Fin D → TensorTrain K 2) (p : ℕ) (hp : p ≤ K) :
    JointMPS K D where
  splitPos := p
  splitPos_le := hp
  rankLeft := concatLeftRank T p hp
  rankLeft_zero := concatLeftRank_zero T p hp
  rankRight := concatRightRank T p hp
  rankRight_last := concatRightRank_last T p hp
  leftCore := concatLeftCore T p hp
  evCore := concatEvCore T p hp
  rightCore := concatRightCore T p hp

/-- Interior left bond rank of `ofSectorTTs T p hp` equals `∑ i, (T i).rank k` (L1731). -/
theorem rankLeft_ofSectorTTs (T : Fin D → TensorTrain K 2) (p : ℕ) (hp : p ≤ K)
    (k : Fin (p + 1)) (hk : k.1 ≠ 0) :
    (ofSectorTTs T p hp).rankLeft k = ∑ i : Fin D, (T i).rank ⟨k.1, by omega⟩ := by
  change concatLeftRank T p hp k = _; simp [concatLeftRank, hk]

/-- Interior right bond rank of `ofSectorTTs T p hp` equals `∑ i, (T i).rank (p + k)` (L1731). -/
theorem rankRight_ofSectorTTs (T : Fin D → TensorTrain K 2) (p : ℕ) (hp : p ≤ K)
    (k : Fin (K - p + 1)) (hk : k.1 ≠ K - p) :
    (ofSectorTTs T p hp).rankRight k = ∑ i : Fin D, (T i).rank ⟨p + k.1, by omega⟩ := by
  change concatRightRank T p hp k = _; simp [concatRightRank, hk]

private lemma concatLeftCore_zero_apply (T : Fin D → TensorTrain K 2) (p : ℕ) (hp : p ≤ K)
    (h0p : 0 < p) (α : Fin (concatLeftRank T p hp ⟨0, Nat.lt_succ_of_le (Nat.zero_le p)⟩))
    (x : Fin 2) (j : Fin D) (b : Fin ((T j).rank ⟨1, by omega⟩)) :
    concatLeftCore T p hp ⟨0, h0p⟩ (α, x)
        (leftBondEquiv T p hp (⟨0, h0p⟩ : Fin p).succ (Nat.succ_ne_zero 0) ⟨j, b⟩) =
      (T j).core ⟨0, Nat.lt_of_lt_of_le h0p hp⟩
        (⟨0, by change 0 < (T j).rank 0; rw [(T j).rank_zero]; exact Nat.zero_lt_one⟩, x) b := by
  unfold concatLeftCore; rw [Matrix.of_apply]; dsimp only
  rw [leftBondEquiv_symm_apply T p hp (⟨0, h0p⟩ : Fin p).succ
    (Nat.succ_ne_zero 0) (Nat.succ_ne_zero 0) ⟨j, b⟩]
  simp only [↓reduceDIte]

private lemma concatLeftCore_pos_apply (T : Fin D → TensorTrain K 2) (p : ℕ) (hp : p ≤ K)
    (k : Fin p) (hk0 : k.1 ≠ 0) (i j : Fin D) (a : Fin ((T i).rank ⟨k.1, by omega⟩))
    (x : Fin 2) (b : Fin ((T j).rank ⟨k.1 + 1, by omega⟩)) :
    concatLeftCore T p hp k (leftBondEquiv T p hp k.castSucc hk0 ⟨i, a⟩, x)
        (leftBondEquiv T p hp k.succ (Nat.succ_ne_zero k.1) ⟨j, b⟩) =
      if hij : i = j then (T j).core ⟨k.1, Nat.lt_of_lt_of_le k.2 hp⟩ (hij ▸ a, x) b else 0 := by
  unfold concatLeftCore; rw [Matrix.of_apply]; dsimp only
  rw [leftBondEquiv_symm_apply T p hp k.succ (Nat.succ_ne_zero k.1) (Nat.succ_ne_zero k.1) ⟨j, b⟩]
  simp only [hk0, ↓reduceDIte]
  rw [leftBondEquiv_symm_apply T p hp k.castSucc hk0 hk0 ⟨i, a⟩]

private lemma concatRightCore_last_apply (T : Fin D → TensorTrain K 2) (p : ℕ) (hp : p ≤ K)
    (k : Fin (K - p)) (hkL : k.succ.1 = K - p) (i : Fin D)
    (a : Fin ((T i).rank ⟨p + k.1, by omega⟩)) (x : Fin 2)
    (β : Fin (concatRightRank T p hp k.succ)) :
    concatRightCore T p hp k (rightBondEquiv T p hp k.castSucc (Nat.ne_of_lt k.2) ⟨i, a⟩) (x, β) =
      (T i).core ⟨p + k.1, by omega⟩ (a, x)
        (Fin.cast (by congr 1; exact Fin.ext (by simp only [Fin.val_succ] at hkL ⊢; simp; omega))
          (T i).lastRankIdx) := by
  unfold concatRightCore; rw [Matrix.of_apply]; dsimp only
  rw [rightBondEquiv_symm_apply T p hp k.castSucc (Nat.ne_of_lt k.2) (Nat.ne_of_lt k.2) ⟨i, a⟩]
  simp only [hkL, ↓reduceDIte]

private lemma concatRightCore_lt_apply (T : Fin D → TensorTrain K 2) (p : ℕ) (hp : p ≤ K)
    (k : Fin (K - p)) (hkL : k.succ.1 ≠ K - p) (i j : Fin D)
    (a : Fin ((T i).rank ⟨p + k.1, by omega⟩)) (x : Fin 2)
    (b : Fin ((T j).rank ⟨p + k.succ.1, by omega⟩)) :
    concatRightCore T p hp k (rightBondEquiv T p hp k.castSucc (Nat.ne_of_lt k.2) ⟨i, a⟩)
        (x, rightBondEquiv T p hp k.succ hkL ⟨j, b⟩) =
      if hij : i = j then (T i).core ⟨p + k.1, by omega⟩ (a, x) (hij ▸ b) else 0 := by
  unfold concatRightCore; rw [Matrix.of_apply]; dsimp only
  rw [rightBondEquiv_symm_apply T p hp k.castSucc (Nat.ne_of_lt k.2) (Nat.ne_of_lt k.2) ⟨i, a⟩]
  simp only [hkL, ↓reduceDIte]
  rw [rightBondEquiv_symm_apply T p hp k.succ hkL hkL ⟨j, b⟩]

private lemma concatEvCore_pos_lt_apply (T : Fin D → TensorTrain K 2) (p : ℕ) (hp : p ≤ K)
    (hp0 : p ≠ 0) (hpK : (0 : Fin (K - p + 1)).1 ≠ K - p) (i jL jR : Fin D)
    (αL : Fin ((T jL).rank ⟨p, by omega⟩)) (αR : Fin ((T jR).rank ⟨p + 0, by omega⟩)) :
    concatEvCore T p hp i (leftBondEquiv T p hp (Fin.last p) hp0 ⟨jL, αL⟩)
        (rightBondEquiv T p hp 0 hpK ⟨jR, αR⟩) =
      if jL = i ∧ jR = i ∧ αL.1 = αR.1 then 1 else 0 := by
  unfold concatEvCore; rw [Matrix.of_apply]
  simp only [hp0, hpK, ↓reduceDIte]
  rw [leftBondEquiv_symm_apply T p hp (Fin.last p) hp0 hp0 ⟨jL, αL⟩,
    rightBondEquiv_symm_apply T p hp 0 hpK hpK ⟨jR, αR⟩]

private lemma concatEvCore_pos_eq_apply (T : Fin D → TensorTrain K 2) (p : ℕ) (hp : p ≤ K)
    (hp0 : p ≠ 0) (hpK : (0 : Fin (K - p + 1)).1 = K - p) (i jL : Fin D)
    (αL : Fin ((T jL).rank ⟨p, by omega⟩)) (γR : Fin (concatRightRank T p hp 0)) :
    concatEvCore T p hp i (leftBondEquiv T p hp (Fin.last p) hp0 ⟨jL, αL⟩) γR =
      if jL = i then 1 else 0 := by
  unfold concatEvCore; rw [Matrix.of_apply]
  simp only [hp0, hpK, ↓reduceDIte]
  rw [leftBondEquiv_symm_apply T p hp (Fin.last p) hp0 hp0 ⟨jL, αL⟩]

private lemma prefixMat_ofSectorTTs (T : Fin D → TensorTrain K 2) (p : ℕ) (hp : p ≤ K)
    (m : ℕ) (hm0 : 0 < m) (hm : m ≤ p) (a : Fin m → Fin 2) (i : Fin D)
    (b : Fin ((T i).rank ⟨m, by omega⟩)) :
    (ofSectorTTs T p hp).prefixMat m hm a
        (leftBondEquiv T p hp ⟨m, Nat.lt_succ_of_le hm⟩ (Nat.ne_of_gt hm0) ⟨i, b⟩) =
      (T i).prefixMat m (hm.trans hp) a b := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [prefixMat_succ_apply, TensorTrain.prefixMat_succ_apply]
    by_cases hm' : m = 0
    · subst hm'
      let α₀ : Fin (concatLeftRank T p hp ⟨0, Nat.lt_succ_of_le (Nat.zero_le p)⟩) :=
        ⟨0, by rw [show concatLeftRank T p hp ⟨0, _⟩ = 1 from concatLeftRank_zero T p hp]; omega⟩
      let a₀ : Fin ((T i).rank ⟨0, by omega⟩) :=
        ⟨0, by change 0 < (T i).rank 0; rw [(T i).rank_zero]; exact Nat.zero_lt_one⟩
      rw [Finset.sum_eq_single α₀, Finset.sum_eq_single a₀]
      · rw [prefixMat_zero, TensorTrain.prefixMat_zero, Matrix.of_apply, Matrix.of_apply,
          one_mul, one_mul]
        exact concatLeftCore_zero_apply T p hp hm α₀ (a (Fin.last 0)) i b
      · intro a' _ hne; exact False.elim (hne (fin_eq_of_eq_one (T i).rank_zero a' a₀))
      · intro h; exact False.elim (h (Finset.mem_univ _))
      · intro α' _ hne; exact False.elim (hne (fin_eq_of_eq_one (concatLeftRank_zero T p hp) α' α₀))
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · have hmpos : 0 < m := Nat.pos_of_ne_zero hm'
      let e := leftBondEquiv T p hp (⟨m, hm⟩ : Fin p).castSucc hm'
      change (∑ α : Fin (concatLeftRank T p hp (⟨m, hm⟩ : Fin p).castSucc),
        (ofSectorTTs T p hp).prefixMat m (Nat.le_of_succ_le hm) (fun t ↦ a t.castSucc) α *
          concatLeftCore T p hp ⟨m, hm⟩ (α, a (Fin.last m))
            (leftBondEquiv T p hp (⟨m, hm⟩ : Fin p).succ (Nat.succ_ne_zero m) ⟨i, b⟩)) = _
      rw [← e.sum_comp, Fintype.sum_sigma, Finset.sum_eq_single i]
      · refine Finset.sum_congr rfl fun a' _ ↦ ?_
        have hp' := ih hmpos (Nat.le_of_succ_le hm) (fun t ↦ a t.castSucc) a'
        have hc := concatLeftCore_pos_apply T p hp ⟨m, hm⟩ hm' i i a' (a (Fin.last m)) b
        simp only [↓reduceDIte] at hc
        exact congrArg₂ (· * ·) hp' hc
      · intro j _ hji
        refine Finset.sum_eq_zero fun a' _ ↦ ?_
        have hc := concatLeftCore_pos_apply T p hp ⟨m, hm⟩ hm' j i a' (a (Fin.last m)) b
        rw [dite_eq_right_iff.mpr (fun h ↦ False.elim (hji h))] at hc
        change _ * concatLeftCore T p hp ⟨m, hm⟩ (e ⟨j, a'⟩, a (Fin.last m)) _ = 0
        rw [hc, mul_zero]
      · intro h; exact False.elim (h (Finset.mem_univ _))

private lemma sum_contractPrefix_mul_suffixMat (T : Fin D → TensorTrain K 2) (p : ℕ) (hp : p ≤ K)
    (i : Fin D) (α : Fin K → Fin 2) (m : ℕ) (hm : m ≤ K - p) :
    ∀ (hlt : m < K - p),
      (∑ a : Fin ((T i).rank ⟨p + m, by omega⟩),
          (T i).contractPrefix α (p + m) (by omega) a *
            (ofSectorTTs T p hp).suffixMat m hm
              (rightBondEquiv T p hp ⟨m, Nat.lt_succ_of_le hm⟩ (Nat.ne_of_lt hlt) ⟨i, a⟩)
              (fun t : Fin (K - p - m) ↦ α ⟨p + m + t.1, by omega⟩)) =
        (T i).eval α := by
  refine suffix_ind (n := K - p)
    (P := fun m hm ↦ ∀ (hlt : m < K - p),
      (∑ a : Fin ((T i).rank ⟨p + m, by omega⟩),
          (T i).contractPrefix α (p + m) (by omega) a *
            (ofSectorTTs T p hp).suffixMat m hm
              (rightBondEquiv T p hp ⟨m, Nat.lt_succ_of_le hm⟩ (Nat.ne_of_lt hlt) ⟨i, a⟩)
              (fun t : Fin (K - p - m) ↦ α ⟨p + m + t.1, by omega⟩)) =
        (T i).eval α) (fun hlt ↦ by omega) ?_ m hm
  intro m hlt ih _
  have hltK : p + m < K := by omega
  let c : Fin (K - p - m) → Fin 2 := fun t ↦ α ⟨p + m + t.1, by omega⟩
  have hxb1 : ((TensorTrain.finSuffixStepEquiv (K - p) m hlt).symm c).1 = α ⟨p + m, hltK⟩ := by
    rw [finSuffixStepEquiv_symm_fst]; exact congrArg α (Fin.ext (by simp))
  have hxb2 : ((TensorTrain.finSuffixStepEquiv (K - p) m hlt).symm c).2 =
      fun t : Fin (K - p - (m + 1)) ↦ α ⟨p + (m + 1) + t.1, by omega⟩ := by
    funext t; rw [finSuffixStepEquiv_symm_snd]; exact congrArg α (Fin.ext (by dsimp; omega))
  have hstep : ∀ a : Fin ((T i).rank ⟨p + m, by omega⟩),
      (ofSectorTTs T p hp).suffixMat m hlt.le
        (rightBondEquiv T p hp ⟨m, Nat.lt_succ_of_le hlt.le⟩ (Nat.ne_of_lt hlt) ⟨i, a⟩) c =
      ∑ β : Fin (concatRightRank T p hp ⟨m + 1, Nat.lt_succ_of_le hlt⟩),
        concatRightCore T p hp ⟨m, hlt⟩
          (rightBondEquiv T p hp ⟨m, Nat.lt_succ_of_le hlt.le⟩ (Nat.ne_of_lt hlt) ⟨i, a⟩)
          (α ⟨p + m, hltK⟩, β) *
        (ofSectorTTs T p hp).suffixMat (m + 1) hlt β
          (fun t : Fin (K - p - (m + 1)) ↦ α ⟨p + (m + 1) + t.1, by omega⟩) := fun a ↦ by
    rw [suffixMat_lt_apply (ofSectorTTs T p hp) m hlt]; dsimp only; rw [hxb1, hxb2]
  change (∑ a, (T i).contractPrefix α (p + m) (by omega) a *
      (ofSectorTTs T p hp).suffixMat m hlt.le _ c) = _
  simp_rw [hstep]
  by_cases hm1 : m + 1 = K - p
  · have hKeq : p + m + 1 = K := by omega
    have hrR : concatRightRank T p hp ⟨m + 1, Nat.lt_succ_of_le hlt⟩ = 1 := by
      simp [concatRightRank, hm1]
    let β₀ : Fin (concatRightRank T p hp ⟨m + 1, Nat.lt_succ_of_le hlt⟩) :=
      ⟨0, by rw [hrR]; exact Nat.zero_lt_one⟩
    have hβ : ∀ a : Fin ((T i).rank ⟨p + m, by omega⟩),
        (∑ β : Fin (concatRightRank T p hp ⟨m + 1, Nat.lt_succ_of_le hlt⟩),
          concatRightCore T p hp ⟨m, hlt⟩
            (rightBondEquiv T p hp ⟨m, Nat.lt_succ_of_le hlt.le⟩ (Nat.ne_of_lt hlt) ⟨i, a⟩)
            (α ⟨p + m, hltK⟩, β) *
          (ofSectorTTs T p hp).suffixMat (m + 1) hlt β
            (fun t : Fin (K - p - (m + 1)) ↦ α ⟨p + (m + 1) + t.1, by omega⟩)) =
        (T i).core ⟨p + m, hltK⟩ (a, α ⟨p + m, hltK⟩)
          (Fin.cast (by congr 1; exact Fin.ext (by simp; omega)) (T i).lastRankIdx) := fun a ↦ by
      rw [Finset.sum_eq_single β₀]
      · have hsuf1 : (ofSectorTTs T p hp).suffixMat (m + 1) hlt β₀
            (fun t : Fin (K - p - (m + 1)) ↦ α ⟨p + (m + 1) + t.1, by omega⟩) = 1 := by
          rw [suffixMat]; simp only [show ¬ (m + 1 < K - p) by omega, ↓reduceDIte, Matrix.of_apply]
        rw [hsuf1, mul_one]
        exact concatRightCore_last_apply T p hp ⟨m, hlt⟩ hm1 i a (α ⟨p + m, hltK⟩) β₀
      · intro β' _ hne; exact False.elim (hne (fin_eq_of_eq_one hrR β' β₀))
      · intro h; exact False.elim (h (Finset.mem_univ _))
    simp_rw [hβ]
    rw [← TensorTrain.contractPrefix_succ (T i) α (p + m) hltK
      (Fin.cast (by congr 1; exact Fin.ext (by simp; omega)) (T i).lastRankIdx),
      TensorTrain.eval_def]
    clear c hxb1 hxb2 hstep hβ β₀ hrR hm1 ih
    have hKeq' : p + m + 1 = K := hKeq
    have hfin : ∀ (q : ℕ) (hq : q ≤ K) (hqK : q = K)
        (x : Fin ((T i).rank ⟨q, Nat.lt_succ_of_le hq⟩)),
        (T i).contractPrefix α q hq x = (T i).contractPrefix α K le_rfl (T i).lastRankIdx := by
      intro q hq hqK x; subst hqK; congr 1; exact fin_eq_of_eq_one (T i).rank_last x _
    exact hfin (p + m + 1) hltK hKeq' _
  · have hlt1 : m + 1 < K - p := by omega
    let e := rightBondEquiv T p hp (⟨m, hlt⟩ : Fin (K - p)).succ hm1
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    change (∑ β : Fin (concatRightRank T p hp (⟨m, hlt⟩ : Fin (K - p)).succ),
        ∑ a : Fin ((T i).rank ⟨p + m, by omega⟩),
          (T i).contractPrefix α (p + m) (by omega) a *
            (concatRightCore T p hp ⟨m, hlt⟩
                (rightBondEquiv T p hp (⟨m, hlt⟩ : Fin (K - p)).castSucc (Nat.ne_of_lt hlt) ⟨i, a⟩)
                (α ⟨p + m, hltK⟩, β) *
              (ofSectorTTs T p hp).suffixMat (m + 1) hlt β
                (fun t : Fin (K - p - (m + 1)) ↦ α ⟨p + (m + 1) + t.1, by omega⟩))) = _
    rw [← e.sum_comp, Fintype.sum_sigma, Finset.sum_eq_single i]
    · rw [← ih hlt1]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hcp : (T i).contractPrefix α (p + (m + 1)) (by omega) b =
          ∑ a : Fin ((T i).rank ⟨p + m, by omega⟩),
            (T i).contractPrefix α (p + m) (by omega) a *
              (T i).core ⟨p + m, hltK⟩ (a, α ⟨p + m, hltK⟩) b :=
        TensorTrain.contractPrefix_succ (T i) α (p + m) hltK b
      rw [hcp, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hc := concatRightCore_lt_apply T p hp ⟨m, hlt⟩ hm1 i i a (α ⟨p + m, hltK⟩) b
      simp only [↓reduceDIte] at hc
      rw [hc, mul_assoc]; rfl
    · intro j _ hji
      refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun a _ ↦ ?_
      have hc := concatRightCore_lt_apply T p hp ⟨m, hlt⟩ hm1 i j a (α ⟨p + m, hltK⟩) b
      rw [dite_eq_right_iff.mpr (fun h ↦ False.elim (hji h.symm))] at hc
      rw [hc, zero_mul, mul_zero]
    · intro h; exact False.elim (h (Finset.mem_univ _))

private lemma sum_leftMat_mul_evCore_of_lt (T : Fin D → TensorTrain K 2) (p : ℕ) (hp : p ≤ K)
    (hpK : (0 : Fin (K - p + 1)).1 ≠ K - p) (i : Fin D) (α : Fin K → Fin 2)
    (j : Fin D) (a : Fin ((T j).rank ⟨p + 0, by omega⟩)) :
    (∑ γL : Fin (concatLeftRank T p hp (Fin.last p)),
        (ofSectorTTs T p hp).leftMat (TensorTrain.finSplitEquiv K p hp α).1 γL *
          concatEvCore T p hp i γL (rightBondEquiv T p hp 0 hpK ⟨j, a⟩)) =
      if h : j = i then (T i).contractPrefix α p hp (h ▸ a) else 0 := by
  by_cases hp0 : p = 0
  · subst hp0
    let γL0 : Fin (concatLeftRank T 0 hp (Fin.last 0)) :=
      ⟨0, by
        rw [show concatLeftRank T 0 hp (Fin.last 0) = 1 from concatLeftRank_zero T 0 hp]
        omega⟩
    rw [Finset.sum_eq_single γL0]
    · rw [leftMat_def, prefixMat_zero, Matrix.of_apply, one_mul]
      unfold concatEvCore; rw [Matrix.of_apply]
      simp only [↓reduceDIte, hpK]
      rw [rightBondEquiv_symm_apply T 0 hp 0 hpK hpK ⟨j, a⟩]
      split_ifs with h
      · subst h; exact (TensorTrain.contractPrefix_zero (T j) α hp a).symm
      · rfl
    · intro γ _ hne; exact False.elim (hne (fin_eq_of_eq_one (concatLeftRank_zero T 0 hp) γ γL0))
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · have hppos : 0 < p := Nat.pos_of_ne_zero hp0
    let eL := leftBondEquiv T p hp (Fin.last p) hp0
    rw [← eL.sum_comp, Fintype.sum_sigma]
    by_cases hji : j = i
    · subst hji; simp only [↓reduceDIte]
      rw [Finset.sum_eq_single j]
      · refine (Finset.sum_eq_single a (fun a' _ hne ↦ ?_)
            (fun h ↦ False.elim (h (Finset.mem_univ _)))).trans ?_
        · have hev : concatEvCore T p hp j (eL ⟨j, a'⟩)
              (rightBondEquiv T p hp 0 hpK ⟨j, a⟩) = 0 := by
            rw [concatEvCore_pos_lt_apply T p hp hp0 hpK j j j a' a]
            simp [Fin.val_ne_of_ne hne]
          rw [hev, mul_zero]
        · have hev : concatEvCore T p hp j (eL ⟨j, a⟩)
              (rightBondEquiv T p hp 0 hpK ⟨j, a⟩) = 1 := by
            rw [concatEvCore_pos_lt_apply T p hp hp0 hpK j j j a a]; simp
          rw [hev, mul_one, leftMat_def]
          change (ofSectorTTs T p hp).prefixMat p le_rfl (TensorTrain.finSplitEquiv K p hp α).1
              (leftBondEquiv T p hp ⟨p, Nat.lt_succ_of_le le_rfl⟩ (Nat.ne_of_gt hppos) ⟨j, a⟩) = _
          rw [prefixMat_ofSectorTTs T p hp p hppos le_rfl _ j a]
          exact (TensorTrain.contractPrefix_eq_prefixMat (T j) α p hp a).symm
      · intro k _ hkj
        refine Finset.sum_eq_zero fun a' _ ↦ ?_
        rw [concatEvCore_pos_lt_apply T p hp hp0 hpK j k j a' a,
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hkj h.1)), mul_zero]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · simp only [hji, ↓reduceDIte]
      refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun a' _ ↦ ?_
      rw [concatEvCore_pos_lt_apply T p hp hp0 hpK i k j a' a,
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hji h.2.1)), mul_zero]

/-- **Exact tensor reconstruction for `ofSectorTTs` (`BKPsqpinvit.tex`, L1731–1775)**:
for every `i : Fin D`, `(ofSectorTTs T p hp).eval i = (T i).eval`. -/
theorem eval_ofSectorTTs (T : Fin D → TensorTrain K 2) (p : ℕ) (hp : p ≤ K) (i : Fin D) :
    (ofSectorTTs T p hp).eval i = (T i).eval := by
  funext α
  rw [eval_apply, Matrix.mul_apply]; simp_rw [Matrix.mul_apply]
  by_cases hpK : (0 : Fin (K - p + 1)).1 = K - p
  · have hpEq : p = K := by simp at hpK; omega
    subst hpEq
    have hrR : concatRightRank T p le_rfl 0 = 1 := by simp [concatRightRank]
    let γR0 : Fin (concatRightRank T p le_rfl 0) := ⟨0, by rw [hrR]; exact Nat.zero_lt_one⟩
    change (∑ γR : Fin (concatRightRank T p le_rfl 0),
      (∑ γL : Fin (concatLeftRank T p le_rfl (Fin.last p)),
        (ofSectorTTs T p le_rfl).leftMat (TensorTrain.finSplitEquiv p p le_rfl α).1 γL *
          concatEvCore T p le_rfl i γL γR) *
        (ofSectorTTs T p le_rfl).rightMat γR (TensorTrain.finSplitEquiv p p le_rfl α).2) = _
    rw [Finset.sum_eq_single γR0]
    · have hs1 : (ofSectorTTs T p le_rfl).rightMat γR0
          (TensorTrain.finSplitEquiv p p le_rfl α).2 = 1 := by
        rw [rightMat_def, suffixMat]; simp only [Nat.sub_self, lt_irrefl, ↓reduceDIte]; rfl
      rw [hs1, mul_one]
      by_cases hp0 : p = 0
      · subst hp0
        let γL0 : Fin (concatLeftRank T 0 le_rfl (Fin.last 0)) :=
          ⟨0, by rw [show concatLeftRank T 0 le_rfl (Fin.last 0) = 1 from
            concatLeftRank_zero T 0 le_rfl]; omega⟩
        rw [Finset.sum_eq_single γL0]
        · rw [leftMat_def, prefixMat_zero, Matrix.of_apply, one_mul, TensorTrain.eval_def]
          unfold concatEvCore; rw [Matrix.of_apply]
          simp only [↓reduceDIte, hpK, TensorTrain.contractPrefix_zero]
        · intro γ _ hne
          exact False.elim (hne (fin_eq_of_eq_one (concatLeftRank_zero T 0 le_rfl) γ γL0))
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · have hppos : 0 < p := Nat.pos_of_ne_zero hp0
        let eL := leftBondEquiv T p le_rfl (Fin.last p) hp0
        rw [← eL.sum_comp, Fintype.sum_sigma, Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single (T i).lastRankIdx]
          · have hev : concatEvCore T p le_rfl i (eL ⟨i, (T i).lastRankIdx⟩) γR0 = 1 := by
              rw [concatEvCore_pos_eq_apply T p le_rfl hp0 hpK i i (T i).lastRankIdx γR0]; simp
            rw [hev, mul_one, leftMat_def]
            change (ofSectorTTs T p le_rfl).prefixMat p le_rfl
                (TensorTrain.finSplitEquiv p p le_rfl α).1
                (leftBondEquiv T p le_rfl ⟨p, Nat.lt_succ_of_le le_rfl⟩
                  (Nat.ne_of_gt hppos) ⟨i, (T i).lastRankIdx⟩) = _
            rw [prefixMat_ofSectorTTs T p le_rfl p hppos le_rfl _ i (T i).lastRankIdx,
              TensorTrain.eval_eq_prefixMat_last]
            rfl
          · intro a' _ hne; exact False.elim (hne (fin_eq_of_eq_one (T i).rank_last a' _))
          · intro h; exact False.elim (h (Finset.mem_univ _))
        · intro j _ hji
          refine Finset.sum_eq_zero fun a' _ ↦ ?_
          rw [concatEvCore_pos_eq_apply T p le_rfl hp0 hpK i j a' γR0,
            ite_eq_right_iff.mpr (fun h ↦ False.elim (hji h)), mul_zero]
        · intro h; exact False.elim (h (Finset.mem_univ _))
    · intro γ _ hne; exact False.elim (hne (fin_eq_of_eq_one hrR γ γR0))
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · have hKp : 0 < K - p := by simp at hpK; omega
    let eR := rightBondEquiv T p hp 0 hpK
    change (∑ γR : Fin (concatRightRank T p hp 0),
      (∑ γL : Fin (concatLeftRank T p hp (Fin.last p)),
        (ofSectorTTs T p hp).leftMat (TensorTrain.finSplitEquiv K p hp α).1 γL *
          concatEvCore T p hp i γL γR) *
        (ofSectorTTs T p hp).rightMat γR (TensorTrain.finSplitEquiv K p hp α).2) = _
    rw [← eR.sum_comp, Fintype.sum_sigma]
    have hsum : (∑ j : Fin D, ∑ a : Fin ((T j).rank ⟨p + 0, by omega⟩),
          (∑ γL : Fin (concatLeftRank T p hp (Fin.last p)),
            (ofSectorTTs T p hp).leftMat (TensorTrain.finSplitEquiv K p hp α).1 γL *
              concatEvCore T p hp i γL (eR ⟨j, a⟩)) *
            (ofSectorTTs T p hp).rightMat (eR ⟨j, a⟩) (TensorTrain.finSplitEquiv K p hp α).2) =
        ∑ j : Fin D, ∑ a : Fin ((T j).rank ⟨p + 0, by omega⟩),
          (if h : j = i then (T i).contractPrefix α p hp (h ▸ a) else 0) *
            (ofSectorTTs T p hp).rightMat (eR ⟨j, a⟩) (TensorTrain.finSplitEquiv K p hp α).2 :=
      Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun a _ ↦
        congrArg (· * _) (sum_leftMat_mul_evCore_of_lt T p hp hpK i α j a)
    refine hsum.trans ?_
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceDIte, rightMat_def]
      exact sum_contractPrefix_mul_suffixMat T p hp i α 0 (Nat.zero_le _) hKp
    · intro j _ hji; exact Finset.sum_eq_zero fun a _ ↦ by simp [hji]
    · intro h; exact False.elim (h (Finset.mem_univ _))

/-- Left bond quantum-number labels of `ofSectorTTs T p hp` induced by `qBond`. -/
noncomputable def ofSectorTTsLeftBond (T : Fin D → TensorTrain K 2)
    (qBond : (i : Fin D) → (k : Fin (K + 1)) → Fin ((T i).rank k) → ℕ)
    (p : ℕ) (hp : p ≤ K) (k : Fin (p + 1)) (α : Fin (concatLeftRank T p hp k)) : ℕ :=
  if hk : k.1 = 0 then 0
  else
    let ⟨i, a⟩ := (leftBondEquiv T p hp k hk).symm α
    qBond i ⟨k.1, by omega⟩ a

/-- Right bond quantum-number labels of `ofSectorTTs T p hp` induced by `qBond` and `N`. -/
noncomputable def ofSectorTTsRightBond (N : ℕ) (T : Fin D → TensorTrain K 2)
    (qBond : (i : Fin D) → (k : Fin (K + 1)) → Fin ((T i).rank k) → ℕ)
    (p : ℕ) (hp : p ≤ K) (k : Fin (K - p + 1)) (β : Fin (concatRightRank T p hp k)) : ℕ :=
  if hk : k.1 = K - p then N
  else
    let ⟨i, b⟩ := (rightBondEquiv T p hp k hk).symm β
    qBond i ⟨p + k.1, by omega⟩ b

private lemma qBond_eq_zero_of_val_zero {N : ℕ} {T : TensorTrain K 2}
    {q : (k : Fin (K + 1)) → Fin (T.rank k) → ℕ}
    (hT : TensorTrain.IsSectorGradedTT fermionWeight N T q)
    {k : Fin (K + 1)} (hk : k = 0) (a : Fin (T.rank k)) : q k a = 0 := by
  subst hk
  rw [fin_eq_of_eq_one T.rank_zero a ⟨0, by rw [T.rank_zero]; exact Nat.zero_lt_one⟩]
  exact (TensorTrain.isSectorGradedTT_iff.mp hT).1

private lemma qBond_eq_last_of_val_last {N : ℕ} {T : TensorTrain K 2}
    {q : (k : Fin (K + 1)) → Fin (T.rank k) → ℕ}
    (hT : TensorTrain.IsSectorGradedTT fermionWeight N T q)
    {k : Fin (K + 1)} (hk : k = Fin.last K) (a : Fin (T.rank k)) : q k a = N := by
  subst hk
  rw [fin_eq_of_eq_one T.rank_last a T.lastRankIdx]
  exact (TensorTrain.isSectorGradedTT_iff.mp hT).2.1

/-- **Sector-grading preservation of `ofSectorTTs` (`BKPsqpinvit.tex`, L1741–1775)**:
concatenating `D` sector-graded fermionic MPSs yields a sector-graded `JointMPS`. -/
theorem isSectorGraded_ofSectorTTs {N : ℕ} (T : Fin D → TensorTrain K 2)
    (qBond : (i : Fin D) → (k : Fin (K + 1)) → Fin ((T i).rank k) → ℕ)
    (hT : ∀ i, TensorTrain.IsSectorGradedTT fermionWeight N (T i) (qBond i))
    (p : ℕ) (hp : p ≤ K) :
    (ofSectorTTs T p hp).IsSectorGraded N
      (ofSectorTTsLeftBond T qBond p hp) (ofSectorTTsRightBond N T qBond p hp) := by
  refine ⟨fun a ↦ by simp [ofSectorTTsLeftBond], fun b ↦ by simp [ofSectorTTsRightBond], ?_, ?_, ?_⟩
  · intro k α x β hne
    have hklt : k.1 < p := k.2
    change concatLeftCore T p hp k (α, x) β ≠ 0 at hne
    unfold concatLeftCore at hne; rw [Matrix.of_apply] at hne
    rcases hjb : (leftBondEquiv T p hp k.succ (Nat.succ_ne_zero k.1)).symm β with ⟨j₁, b₁⟩
    rw [hjb] at hne; dsimp only at hne
    have hR : ofSectorTTsLeftBond T qBond p hp k.succ β = qBond j₁ ⟨k.1 + 1, by omega⟩ b₁ := by
      unfold ofSectorTTsLeftBond; simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte]
      rw [hjb]
    rw [hR]
    by_cases hk0 : k.1 = 0
    · simp only [hk0, ↓reduceDIte] at hne
      have hL : ofSectorTTsLeftBond T qBond p hp k.castSucc α = 0 := by
        simp [ofSectorTTsLeftBond, hk0]
      have hcore := (TensorTrain.isSectorGradedTT_iff.mp (hT j₁)).2.2
        ⟨k.1, Nat.lt_of_lt_of_le hklt hp⟩ _ x b₁ hne
      have h0eq : (⟨k.1, Nat.lt_of_lt_of_le hklt hp⟩ : Fin K).castSucc = (0 : Fin (K + 1)) :=
        Fin.ext hk0
      rw [hL, ← qBond_eq_zero_of_val_zero (hT j₁) h0eq _]; exact hcore
    · simp only [hk0, ↓reduceDIte] at hne
      rcases hia : (leftBondEquiv T p hp k.castSucc hk0).symm α with ⟨i₁, a₁⟩
      rw [hia] at hne; dsimp only at hne
      by_cases hij : i₁ = j₁
      · subst hij; simp only [↓reduceDIte] at hne
        have hL : ofSectorTTsLeftBond T qBond p hp k.castSucc α = qBond i₁ ⟨k.1, by omega⟩ a₁ := by
          unfold ofSectorTTsLeftBond; simp only [Fin.val_castSucc, hk0, ↓reduceDIte]
          rw [hia]
        rw [hL]
        exact (TensorTrain.isSectorGradedTT_iff.mp (hT i₁)).2.2
          ⟨k.1, Nat.lt_of_lt_of_le hklt hp⟩ a₁ x b₁ hne
      · simp [hij] at hne
  · intro i γL γR hne
    change concatEvCore T p hp i γL γR ≠ 0 at hne
    unfold concatEvCore at hne; rw [Matrix.of_apply] at hne
    by_cases hp0 : p = 0
    · simp only [hp0, ↓reduceDIte] at hne
      have hL : ofSectorTTsLeftBond T qBond p hp (Fin.last p) γL = 0 := by
        simp [ofSectorTTsLeftBond, hp0]
      rw [hL]
      by_cases hpK : (0 : Fin (K - p + 1)).1 = K - p
      · have hR : ofSectorTTsRightBond N T qBond p hp 0 γR = N := by
          unfold ofSectorTTsRightBond; simp only [hpK, ↓reduceDIte]
        rw [hR]
        have hK0 : K = 0 := by simp at hpK; omega
        subst hK0
        have h0 := qBond_eq_zero_of_val_zero (hT i) (k := 0) rfl (T i).lastRankIdx
        have hN := qBond_eq_last_of_val_last (hT i) (k := 0) rfl (T i).lastRankIdx
        exact h0.symm.trans hN
      · rcases hja : (rightBondEquiv T p hp 0 hpK).symm γR with ⟨j₁, a₁⟩
        have hR : ofSectorTTsRightBond N T qBond p hp 0 γR = qBond j₁ ⟨p + 0, by omega⟩ a₁ := by
          unfold ofSectorTTsRightBond; simp only [hpK, ↓reduceDIte]
          rw [hja]; rfl
        rw [hR]
        exact (qBond_eq_zero_of_val_zero (hT j₁) (Fin.ext (by simp [hp0])) a₁).symm
    · simp only [hp0, ↓reduceDIte] at hne
      rcases hjL : (leftBondEquiv T p hp (Fin.last p) hp0).symm γL with ⟨iL, aL⟩
      rw [hjL] at hne; dsimp only at hne
      have hL : ofSectorTTsLeftBond T qBond p hp (Fin.last p) γL = qBond iL ⟨p, by omega⟩ aL := by
        unfold ofSectorTTsLeftBond; simp only [Fin.val_last, hp0, ↓reduceDIte]
        rw [hjL]
      rw [hL]
      by_cases hpK : (0 : Fin (K - p + 1)).1 = K - p
      · have hR : ofSectorTTsRightBond N T qBond p hp 0 γR = N := by
          unfold ofSectorTTsRightBond; simp only [hpK, ↓reduceDIte]
        rw [hR]
        exact qBond_eq_last_of_val_last (hT iL) (Fin.ext (by simp at hpK ⊢; omega)) aL
      · simp only [hpK, ↓reduceDIte] at hne
        rcases hjR : (rightBondEquiv T p hp 0 hpK).symm γR with ⟨iR, aR⟩
        rw [hjR] at hne; dsimp only at hne
        have hR : ofSectorTTsRightBond N T qBond p hp 0 γR = qBond iR ⟨p + 0, by omega⟩ aR := by
          unfold ofSectorTTsRightBond; simp only [hpK, ↓reduceDIte]
          rw [hjR]; rfl
        rw [hR]
        have hcond : iL = i ∧ iR = i ∧ aL.1 = aR.1 := by by_contra hc; simp [hc] at hne
        have hij : iL = iR := hcond.1.trans hcond.2.1.symm
        subst hij
        exact congrArg (qBond iL ⟨p, by omega⟩) (Fin.ext hcond.2.2)
  · intro k α x β hne
    have hklt : k.1 < K - p := k.2
    change concatRightCore T p hp k α (x, β) ≠ 0 at hne
    unfold concatRightCore at hne; rw [Matrix.of_apply] at hne
    rcases hia : (rightBondEquiv T p hp k.castSucc (Nat.ne_of_lt hklt)).symm α with ⟨i₁, a₁⟩
    rw [hia] at hne; dsimp only at hne
    have hL : ofSectorTTsRightBond N T qBond p hp k.castSucc α =
        qBond i₁ ⟨p + k.1, by omega⟩ a₁ := by
      unfold ofSectorTTsRightBond; simp only [Fin.val_castSucc, Nat.ne_of_lt hklt, ↓reduceDIte]
      rw [hia]
    rw [hL]
    by_cases hkL : k.1 + 1 = K - p
    · have hkL' : k.succ.1 = K - p := hkL
      simp only [hkL', ↓reduceDIte] at hne
      have hR : ofSectorTTsRightBond N T qBond p hp k.succ β = N := by
        simp only [ofSectorTTsRightBond, Fin.val_succ, hkL, ↓reduceDIte]
      rw [hR]
      have hcore := (TensorTrain.isSectorGradedTT_iff.mp (hT i₁)).2.2
        ⟨p + k.1, by omega⟩ a₁ x
        (Fin.cast (by congr 1; exact Fin.ext (by simp; omega)) (T i₁).lastRankIdx) hne
      exact hcore.trans (qBond_eq_last_of_val_last (hT i₁) (Fin.ext (by simp; omega)) _)
    · have hkL' : k.succ.1 ≠ K - p := hkL
      simp only [hkL', ↓reduceDIte] at hne
      rcases hjb : (rightBondEquiv T p hp k.succ hkL').symm β with ⟨j₁, b₁⟩
      rw [hjb] at hne; dsimp only at hne
      by_cases hij : i₁ = j₁
      · subst hij; simp only [↓reduceDIte] at hne
        have hR : ofSectorTTsRightBond N T qBond p hp k.succ β =
            qBond i₁ ⟨p + k.1 + 1, by omega⟩ b₁ := by
          unfold ofSectorTTsRightBond; simp only [Fin.val_succ, hkL, ↓reduceDIte]
          rw [hjb]; rfl
        rw [hR]
        exact (TensorTrain.isSectorGradedTT_iff.mp (hT i₁)).2.2
          ⟨p + k.1, by omega⟩ a₁ x b₁ hne
      · simp [hij] at hne

/-- Per-sector block dimension on interior left bonds equals `∑_i ρ_{i, k, n}` (L1751). -/
theorem card_ofSectorTTs_leftSector_eq_sum (T : Fin D → TensorTrain K 2)
    (qBond : (i : Fin D) → (k : Fin (K + 1)) → Fin ((T i).rank k) → ℕ)
    (p : ℕ) (hp : p ≤ K) (k : Fin (p + 1)) (hk : k.1 ≠ 0) (n : ℕ) :
    (Finset.univ.filter fun α ↦ ofSectorTTsLeftBond T qBond p hp k α = n).card =
      ∑ i : Fin D, (Finset.univ.filter fun a ↦ qBond i ⟨k.1, by omega⟩ a = n).card := by
  simp_rw [Finset.card_filter]
  rw [← (leftBondEquiv T p hp k hk).sum_comp, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  unfold ofSectorTTsLeftBond
  simp only [hk, ↓reduceDIte]
  rw [leftBondEquiv_symm_apply T p hp k hk hk ⟨i, a⟩]

/-- Per-sector block dimension on interior right bonds equals `∑_i ρ_{i, p + k, n}` (L1751). -/
theorem card_ofSectorTTs_rightSector_eq_sum (N : ℕ) (T : Fin D → TensorTrain K 2)
    (qBond : (i : Fin D) → (k : Fin (K + 1)) → Fin ((T i).rank k) → ℕ)
    (p : ℕ) (hp : p ≤ K) (k : Fin (K - p + 1)) (hk : k.1 ≠ K - p) (n : ℕ) :
    (Finset.univ.filter fun β ↦ ofSectorTTsRightBond N T qBond p hp k β = n).card =
      ∑ i : Fin D, (Finset.univ.filter fun b ↦ qBond i ⟨p + k.1, by omega⟩ b = n).card := by
  simp_rw [Finset.card_filter]
  rw [← (rightBondEquiv T p hp k hk).sum_comp, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  unfold ofSectorTTsRightBond
  simp only [hk, ↓reduceDIte]
  rw [rightBondEquiv_symm_apply T p hp k hk hk ⟨i, b⟩]

/-- Every tensor evaluated from `ofSectorTTs` belongs to `fockSectorSubmodule K N`. -/
theorem eval_ofSectorTTs_mem_fockSectorSubmodule {N : ℕ} (T : Fin D → TensorTrain K 2)
    (qBond : (i : Fin D) → (k : Fin (K + 1)) → Fin ((T i).rank k) → ℕ)
    (hT : ∀ i, TensorTrain.IsSectorGradedTT fermionWeight N (T i) (qBond i))
    (p : ℕ) (hp : p ≤ K) (i : Fin D) :
    TensorTrain.tensorEuclideanEquiv K 2 ((ofSectorTTs T p hp).eval i) ∈
      fockSectorSubmodule K N :=
  eval_mem_fockSectorSubmodule_of_isSectorGraded (isSectorGraded_ofSectorTTs T qBond hT p hp) i

end JointMPS

end JointTensorParameterization

end Papers.arxiv_2604_16118
