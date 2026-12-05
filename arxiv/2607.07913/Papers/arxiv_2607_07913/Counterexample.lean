module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad A. Alhejji, Cole Kelson-Packer, "A
   majorization relation for a sum of two tensor products of positive semidefinite operators",
   arXiv:2607.07913, https://arxiv.org/abs/2607.07913. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_07913.TensorHilbert

/-!
# Counterexample for Three Tensor-Product Summands

This module formalizes the three-summand, three-qubit counterexample to the conjectured
multi-summand generalization
$\lambda\!\left(\sum_{j=1}^m \bigotimes_{i=1}^n A^{(j)}_i\right) \preceq
\sum_{j=1}^m \bigotimes_{i=1}^n \lambda(A^{(j)}_i)$
of the two-summand tensor-product majorization relation, under standard Lean axioms.

Specifically, we define the six explicit unit vectors in $\mathbb{C}^2$, build the three positive
semidefinite tensor-product summands on $(\mathbb{C}^2)^{\otimes 3}$, evaluate the sum of the
three largest entries of the right-hand side eigenvalue tensor sum (which equals $5$), and exhibit
an explicit orthonormal $3$-frame in $(\mathbb{C}^2)^{\otimes 3}$ whose Rayleigh-quotient sum for
the left-hand side operator strictly exceeds $5.03$. By Ky Fan's variational principle
(`sum_re_inner_le_topEigSum`), the sum of the three largest eigenvalues exceeds the right-hand
side top-$3$ sum by more than $0.03$, refuting majorization.

## Main declarations

* `Papers.«arxiv-2607.07913».counterDims`: dimension vector `![2, 2, 2]` on `Fin 3`.
* `Papers.«arxiv-2607.07913».psi12`, `psi13`, `psi21`, `psi23`, `psi31`, `psi32`: the six unit
  vectors in $\mathbb{C}^2$, with unit-norm proofs `norm_psi12`, ..., `norm_psi32`.
* `Papers.«arxiv-2607.07913».projOfVec`: rank-one operator $\ket{v}\bra{v}$, with positivity and
  spectrum lemmas (`isPositive_projOfVec`, `eigenvalues_projOfVec_fin2`, `eigenvalues_id_fin2`).
* `Papers.«arxiv-2607.07913».counterFactors1`, `counterFactors2`, `counterFactors3`,
  `Papers.«arxiv-2607.07913».counterOp`: the three tensor-product summands and their positive
  semidefinite sum on $(\mathbb{C}^2)^{\otimes 3}$.
* `Papers.«arxiv-2607.07913».counterRHSVec`,
  `Papers.«arxiv-2607.07913».prefixSum_three_counterRHSVec`: the right-hand side sum of tensor
  products of eigenvalue vectors, whose top-$3$ coordinate sum equals $5$.
* `Papers.«arxiv-2607.07913».counterexample_topEigSum_gap`: strict gap exceeding $0.03$ between
  the top-$3$ eigenvalue sum of `counterOp` and the top-$3$ coordinate sum of `counterRHSVec`.
* `Papers.«arxiv-2607.07913».not_majorizedBy_counterexample`: refutation of spectral majorization
  between `counterOp` and `counterRHSVec`.

## Source correspondence

* Section `\label{sec: conclusion}`, Example `\label{ex: counter}`
  (`main.tex`, lines 344–372): six unit vectors in $\mathbb{C}^2$,
  three-summand operator on $(\mathbb{C}^2)^{\otimes 3}$, top-$3$ eigenvalue gap exceeding $0.03$,
  and failure of majorization for $m = 3, n = 3$.
-/

public section

namespace Papers.arxiv_2607_07913

open scoped TensorHilbert PiTensorProduct InnerProductSpace BigOperators TensorProduct

/-! ### 1. Six Unit Vectors in $\mathbb{C}^2$ and Rank-One Projectors -/

/-- Dimension vector $(2, 2, 2)$ for the three-qubit tensor space $(\mathbb{C}^2)^{\otimes 3}$. -/
abbrev counterDims : Fin 3 → ℕ := ![2, 2, 2]

private noncomputable def psi12Raw : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![(1 : ℂ), 4 - 3 * Complex.I]
private noncomputable def psi13Raw : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![2 + 4 * Complex.I, 1 + 3 * Complex.I]
private noncomputable def psi21Raw : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![1 + Complex.I, 1 + 2 * Complex.I]
private noncomputable def psi23Raw : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![5 + Complex.I, 1 + Complex.I]
private noncomputable def psi31Raw : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![(1 : ℂ), 5]
private noncomputable def psi32Raw : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![2 + Complex.I, 3 + 4 * Complex.I]

/-- Unit vector $\ket{\psi^{(1)}_2} = \frac{1}{\sqrt{26}}(\ket{e_1} + (4 - 3i)\ket{e_2})$. -/
noncomputable def psi12 : EuclideanSpace ℂ (Fin 2) :=
  (1 / (Real.sqrt 26 : ℂ)) • WithLp.toLp 2 ![(1 : ℂ), 4 - 3 * Complex.I]

/-- Unit vector $\ket{\psi^{(1)}_3} = \frac{1}{\sqrt{30}}((2 + 4i)\ket{e_1} +
(1 + 3i)\ket{e_2})$. -/
noncomputable def psi13 : EuclideanSpace ℂ (Fin 2) :=
  (1 / (Real.sqrt 30 : ℂ)) • WithLp.toLp 2 ![2 + 4 * Complex.I, 1 + 3 * Complex.I]

/-- Unit vector $\ket{\psi^{(2)}_1} = \frac{1}{\sqrt{7}}((1 + i)\ket{e_1} +
(1 + 2i)\ket{e_2})$. -/
noncomputable def psi21 : EuclideanSpace ℂ (Fin 2) :=
  (1 / (Real.sqrt 7 : ℂ)) • WithLp.toLp 2 ![1 + Complex.I, 1 + 2 * Complex.I]

/-- Unit vector $\ket{\psi^{(2)}_3} = \frac{1}{\sqrt{28}}((5 + i)\ket{e_1} +
(1 + i)\ket{e_2})$. -/
noncomputable def psi23 : EuclideanSpace ℂ (Fin 2) :=
  (1 / (Real.sqrt 28 : ℂ)) • WithLp.toLp 2 ![5 + Complex.I, 1 + Complex.I]

/-- Unit vector $\ket{\psi^{(3)}_1} = \frac{1}{\sqrt{26}}(\ket{e_1} + 5\ket{e_2})$. -/
noncomputable def psi31 : EuclideanSpace ℂ (Fin 2) :=
  (1 / (Real.sqrt 26 : ℂ)) • WithLp.toLp 2 ![(1 : ℂ), 5]

/-- Unit vector $\ket{\psi^{(3)}_2} = \frac{1}{\sqrt{30}}((2 + i)\ket{e_1} +
(3 + 4i)\ket{e_2})$. -/
noncomputable def psi32 : EuclideanSpace ℂ (Fin 2) :=
  (1 / (Real.sqrt 30 : ℂ)) • WithLp.toLp 2 ![2 + Complex.I, 3 + 4 * Complex.I]

private lemma norm_inv_sqrt_smul_fin2 {c : ℝ} (hc : 0 < c) {a b : ℂ}
    (hab : Complex.normSq a + Complex.normSq b = c) :
    ‖(1 / (Real.sqrt c : ℂ)) • WithLp.toLp 2 ![a, b]‖ = 1 := by
  have hsq : ‖WithLp.toLp 2 ![a, b]‖ = Real.sqrt c := by
    rw [EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.sq_norm]
    rw [hab]
  rw [norm_smul, one_div, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg c),
    hsq, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr hc)]

/-- `psi12` has unit norm. -/
theorem norm_psi12 : ‖psi12‖ = 1 :=
  norm_inv_sqrt_smul_fin2 (by norm_num : (0 : ℝ) < 26) (by simp [Complex.normSq_apply]; norm_num)

/-- `psi13` has unit norm. -/
theorem norm_psi13 : ‖psi13‖ = 1 :=
  norm_inv_sqrt_smul_fin2 (by norm_num : (0 : ℝ) < 30) (by simp [Complex.normSq_apply]; norm_num)

/-- `psi21` has unit norm. -/
theorem norm_psi21 : ‖psi21‖ = 1 :=
  norm_inv_sqrt_smul_fin2 (by norm_num : (0 : ℝ) < 7) (by simp [Complex.normSq_apply]; norm_num)

/-- `psi23` has unit norm. -/
theorem norm_psi23 : ‖psi23‖ = 1 :=
  norm_inv_sqrt_smul_fin2 (by norm_num : (0 : ℝ) < 28) (by simp [Complex.normSq_apply]; norm_num)

/-- `psi31` has unit norm. -/
theorem norm_psi31 : ‖psi31‖ = 1 :=
  norm_inv_sqrt_smul_fin2 (by norm_num : (0 : ℝ) < 26) (by simp [Complex.normSq_apply]; norm_num)

/-- `psi32` has unit norm. -/
theorem norm_psi32 : ‖psi32‖ = 1 :=
  norm_inv_sqrt_smul_fin2 (by norm_num : (0 : ℝ) < 30) (by simp [Complex.normSq_apply]; norm_num)

/-- The rank-one operator $\ket{v}\bra{v} : x \mapsto \langle v, x \rangle v$. -/
noncomputable def projOfVec {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (v : E) : E →ₗ[ℂ] E :=
  (InnerProductSpace.rankOne ℂ v v).toLinearMap

/-- Definitional unfolding of `projOfVec`. -/
theorem projOfVec_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (v : E) :
    projOfVec v = (InnerProductSpace.rankOne ℂ v v).toLinearMap := by
  rw [projOfVec]

/-- Action of `projOfVec v` on a vector `x`. -/
@[simp]
theorem projOfVec_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (v x : E) : projOfVec v x = ⟪v, x⟫_ℂ • v := by
  rw [projOfVec_def]
  exact InnerProductSpace.rankOne_apply _ _ _

/-- `projOfVec v` is symmetric for any vector `v`. -/
theorem isSymmetric_projOfVec {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (v : E) : (projOfVec v).IsSymmetric := by
  intro x y
  simp only [projOfVec_apply, inner_smul_left, inner_smul_right, inner_conj_symm]
  ring

/-- `projOfVec v` is positive semidefinite for any vector `v`. -/
theorem isPositive_projOfVec {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (v : E) : (projOfVec v).IsPositive := by
  refine ⟨isSymmetric_projOfVec v, fun x ↦ ?_⟩
  simp only [projOfVec_apply, inner_smul_left]
  rw [← Complex.normSq_eq_conj_mul_self, RCLike.re_to_complex, Complex.ofReal_re]
  exact Complex.normSq_nonneg _

/-- The identity operator on $\mathbb{C}^2$ is symmetric. -/
theorem isSymmetric_id_fin2 :
    (LinearMap.id : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)).IsSymmetric :=
  fun _ _ ↦ rfl

/-- The eigenvalues of the identity operator on $\mathbb{C}^2$ are `![1, 1]`. -/
theorem eigenvalues_id_fin2 :
    isSymmetric_id_fin2.eigenvalues finrank_euclideanSpace_fin = ![1, 1] := by
  have hanti : Antitone (![1, 1] : Fin 2 → ℝ) := fun i j _ ↦ by
    fin_cases i <;> fin_cases j <;> norm_num
  refine isSymmetric_id_fin2.eigenvalues_eq_of_eigenbasis finrank_euclideanSpace_fin
    (EuclideanSpace.basisFun (Fin 2) ℂ) hanti fun i ↦ ?_
  fin_cases i <;> simp

/-- The eigenvalues of a rank-one orthogonal projector $\ket{v}\bra{v}$ on $\mathbb{C}^2$
(with $\|v\| = 1$) are `![1, 0]`. -/
theorem eigenvalues_projOfVec_fin2 {v : EuclideanSpace ℂ (Fin 2)} (hv : ‖v‖ = 1) :
    (isSymmetric_projOfVec v).eigenvalues finrank_euclideanSpace_fin = ![1, 0] := by
  let vPerp : EuclideanSpace ℂ (Fin 2) :=
    WithLp.toLp 2 ![-starRingEnd ℂ (v.ofLp 1), starRingEnd ℂ (v.ofLp 0)]
  have hv_inner : ⟪v, v⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hv]; simp
  have hvPerp_orth : ⟪v, vPerp⟫_ℂ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp only [vPerp, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.star_apply, RCLike.star_def]
    ring
  have hvPerp_norm : ‖vPerp‖ = 1 := by
    have hnorm_sq : ‖vPerp‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [vPerp, Matrix.cons_val_zero, Matrix.cons_val_one, norm_neg, Complex.norm_conj]
      ring
    rw [hv, one_pow] at hnorm_sq
    nlinarith [norm_nonneg vPerp]
  have horth : Orthonormal ℂ ![v, vPerp] := by
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · match i with | 0 => exact hv | 1 => exact hvPerp_norm
    · match i, j with
      | 0, 0 => exact absurd rfl hij
      | 0, 1 => exact hvPerp_orth
      | 1, 0 => change ⟪vPerp, v⟫_ℂ = 0; rw [← inner_conj_symm, hvPerp_orth, map_zero]
      | 1, 1 => exact absurd rfl hij
  have htop : ⊤ ≤ Submodule.span ℂ (Set.range ![v, vPerp]) := by
    have hcard : Fintype.card (Fin 2) = Module.finrank ℂ (EuclideanSpace ℂ (Fin 2)) := by simp
    exact (Submodule.eq_top_of_finrank_eq
      (by rw [finrank_span_eq_card horth.linearIndependent, hcard])).ge
  let b : OrthonormalBasis (Fin 2) ℂ (EuclideanSpace ℂ (Fin 2)) :=
    (Module.Basis.mk horth.linearIndependent htop).toOrthonormalBasis
      (by simpa [Module.Basis.coe_mk] using horth)
  have hanti : Antitone (![1, 0] : Fin 2 → ℝ) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  refine (isSymmetric_projOfVec v).eigenvalues_eq_of_eigenbasis finrank_euclideanSpace_fin b
    hanti fun i ↦ ?_
  match i with
  | 0 =>
    have hb0 : b 0 = v := by simp [b, Module.Basis.coe_toOrthonormalBasis, Module.Basis.coe_mk]
    rw [hb0, projOfVec_apply, hv_inner]; simp
  | 1 =>
    have hb1 : b 1 = vPerp := by
      simp [b, Module.Basis.coe_toOrthonormalBasis, Module.Basis.coe_mk]
    rw [hb1, projOfVec_apply, hvPerp_orth]; simp

/-! ### 2. The Three Tensor-Product Summands and Left-Hand Side Operator -/

/-- Factor family $(I, \ket{\psi^{(1)}_2}\bra{\psi^{(1)}_2},
\ket{\psi^{(1)}_3}\bra{\psi^{(1)}_3})$ of the first summand. -/
noncomputable def counterFactors1 :
    ∀ i : Fin 3,
      EuclideanSpace ℂ (Fin (counterDims i)) →ₗ[ℂ] EuclideanSpace ℂ (Fin (counterDims i))
  | ⟨0, _⟩ => LinearMap.id
  | ⟨1, _⟩ => projOfVec psi12
  | ⟨2, _⟩ => projOfVec psi13

/-- Factor family $(\ket{\psi^{(2)}_1}\bra{\psi^{(2)}_1}, I,
\ket{\psi^{(2)}_3}\bra{\psi^{(2)}_3})$ of the second summand. -/
noncomputable def counterFactors2 :
    ∀ i : Fin 3,
      EuclideanSpace ℂ (Fin (counterDims i)) →ₗ[ℂ] EuclideanSpace ℂ (Fin (counterDims i))
  | ⟨0, _⟩ => projOfVec psi21
  | ⟨1, _⟩ => LinearMap.id
  | ⟨2, _⟩ => projOfVec psi23

/-- Factor family $(\ket{\psi^{(3)}_1}\bra{\psi^{(3)}_1},
\ket{\psi^{(3)}_2}\bra{\psi^{(3)}_2}, I)$ of the third summand. -/
noncomputable def counterFactors3 :
    ∀ i : Fin 3,
      EuclideanSpace ℂ (Fin (counterDims i)) →ₗ[ℂ] EuclideanSpace ℂ (Fin (counterDims i))
  | ⟨0, _⟩ => projOfVec psi31
  | ⟨1, _⟩ => projOfVec psi32
  | ⟨2, _⟩ => LinearMap.id

private lemma isPositive_id_fin2 :
    (LinearMap.id : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)).IsPositive :=
  ⟨isSymmetric_id_fin2, fun x ↦ by simpa using inner_self_nonneg (𝕜 := ℂ) (x := x)⟩

/-- Every factor of `counterFactors1` is positive semidefinite. -/
theorem isPositive_counterFactors1 : ∀ i : Fin 3, (counterFactors1 i).IsPositive
  | ⟨0, _⟩ => isPositive_id_fin2
  | ⟨1, _⟩ => isPositive_projOfVec psi12
  | ⟨2, _⟩ => isPositive_projOfVec psi13

/-- Every factor of `counterFactors2` is positive semidefinite. -/
theorem isPositive_counterFactors2 : ∀ i : Fin 3, (counterFactors2 i).IsPositive
  | ⟨0, _⟩ => isPositive_projOfVec psi21
  | ⟨1, _⟩ => isPositive_id_fin2
  | ⟨2, _⟩ => isPositive_projOfVec psi23

/-- Every factor of `counterFactors3` is positive semidefinite. -/
theorem isPositive_counterFactors3 : ∀ i : Fin 3, (counterFactors3 i).IsPositive
  | ⟨0, _⟩ => isPositive_projOfVec psi31
  | ⟨1, _⟩ => isPositive_projOfVec psi32
  | ⟨2, _⟩ => isPositive_id_fin2

/-- Every factor of `counterFactors1` is symmetric. -/
theorem isSymmetric_counterFactors1 : ∀ i : Fin 3, (counterFactors1 i).IsSymmetric :=
  fun i ↦ (isPositive_counterFactors1 i).isSymmetric

/-- Every factor of `counterFactors2` is symmetric. -/
theorem isSymmetric_counterFactors2 : ∀ i : Fin 3, (counterFactors2 i).IsSymmetric :=
  fun i ↦ (isPositive_counterFactors2 i).isSymmetric

/-- Every factor of `counterFactors3` is symmetric. -/
theorem isSymmetric_counterFactors3 : ∀ i : Fin 3, (counterFactors3 i).IsSymmetric :=
  fun i ↦ (isPositive_counterFactors3 i).isSymmetric

/-- The three-summand left-hand side operator on $(\mathbb{C}^2)^{\otimes 3}$:
$I \otimes \ket{\psi^{(1)}_2}\bra{\psi^{(1)}_2} \otimes \ket{\psi^{(1)}_3}\bra{\psi^{(1)}_3}
+ \ket{\psi^{(2)}_1}\bra{\psi^{(2)}_1} \otimes I \otimes \ket{\psi^{(2)}_3}\bra{\psi^{(2)}_3}
+ \ket{\psi^{(3)}_1}\bra{\psi^{(3)}_1} \otimes \ket{\psi^{(3)}_2}\bra{\psi^{(3)}_2} \otimes I$. -/
noncomputable def counterOp : TensorSpace ℂ counterDims →ₗ[ℂ] TensorSpace ℂ counterDims :=
  PiTensorProduct.map counterFactors1 +
    PiTensorProduct.map counterFactors2 +
    PiTensorProduct.map counterFactors3

/-- Definitional unfolding of `counterOp`. -/
theorem counterOp_def :
    counterOp =
      PiTensorProduct.map counterFactors1 +
        PiTensorProduct.map counterFactors2 +
        PiTensorProduct.map counterFactors3 := by
  rw [counterOp]

/-- `counterOp` is positive semidefinite. -/
theorem isPositive_counterOp : counterOp.IsPositive :=
  ((isPositive_piTensorProductMap ℂ counterDims isPositive_counterFactors1).add
    (isPositive_piTensorProductMap ℂ counterDims isPositive_counterFactors2)).add
    (isPositive_piTensorProductMap ℂ counterDims isPositive_counterFactors3)

/-- `counterOp` is symmetric. -/
theorem isSymmetric_counterOp : counterOp.IsSymmetric :=
  isPositive_counterOp.isSymmetric

/-! ### 3. Right-Hand Side Eigenvalue Tensor Sum -/

/-- The right-hand side sum of tensor products of factor eigenvalue vectors:
$\sum_{j=1}^3 \bigotimes_{i=1}^3 \lambda(A^{(j)}_i)$. -/
noncomputable def counterRHSVec (p : ∀ i : Fin 3, Fin (counterDims i)) : ℝ :=
  tensorEigVec isSymmetric_counterFactors1 p +
    tensorEigVec isSymmetric_counterFactors2 p +
    tensorEigVec isSymmetric_counterFactors3 p

/-- Definitional unfolding of `counterRHSVec`. -/
theorem counterRHSVec_def (p : ∀ i : Fin 3, Fin (counterDims i)) :
    counterRHSVec p =
      tensorEigVec isSymmetric_counterFactors1 p +
        tensorEigVec isSymmetric_counterFactors2 p +
        tensorEigVec isSymmetric_counterFactors3 p := by
  rw [counterRHSVec]

private def mkTuple (a b c : Fin 2) : ∀ i : Fin 3, Fin (counterDims i)
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c

private def rhsOrder : Fin 8 → (∀ i : Fin 3, Fin (counterDims i))
  | ⟨0, _⟩ => mkTuple 0 0 0
  | ⟨1, _⟩ => mkTuple 1 0 0
  | ⟨2, _⟩ => mkTuple 0 1 0
  | ⟨3, _⟩ => mkTuple 0 0 1
  | ⟨4, _⟩ => mkTuple 1 1 0
  | ⟨5, _⟩ => mkTuple 1 0 1
  | ⟨6, _⟩ => mkTuple 0 1 1
  | ⟨7, _⟩ => mkTuple 1 1 1

private def rhsOrderInv (p : ∀ i : Fin 3, Fin (counterDims i)) : Fin 8 :=
  match (p 0).val, (p 1).val, (p 2).val with
  | 0, 0, 0 => 0
  | 1, 0, 0 => 1
  | 0, 1, 0 => 2
  | 0, 0, 1 => 3
  | 1, 1, 0 => 4
  | 1, 0, 1 => 5
  | 0, 1, 1 => 6
  | _, _, _ => 7

private def rhsOrderEquiv : Fin 8 ≃ (∀ i : Fin 3, Fin (counterDims i)) where
  toFun := rhsOrder
  invFun := rhsOrderInv
  left_inv x := by fin_cases x <;> rfl
  right_inv p := by
    have hp : p = mkTuple (p 0) (p 1) (p 2) := by
      funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
    rw [hp]
    generalize (p 0 : Fin 2) = a
    generalize (p 1 : Fin 2) = b
    generalize (p 2 : Fin 2) = c
    fin_cases a <;> fin_cases b <;> fin_cases c <;> rfl

private lemma counterRHSVec_comp_rhsOrderEquiv :
    counterRHSVec ∘ rhsOrderEquiv = ![3, 1, 1, 1, 0, 0, 0, 0] := by
  have h1 (p : ∀ i : Fin 3, Fin (counterDims i)) :
      tensorEigVec isSymmetric_counterFactors1 p =
        (![1, 1] : Fin 2 → ℝ) (p 0) * (![1, 0] : Fin 2 → ℝ) (p 1) *
          (![1, 0] : Fin 2 → ℝ) (p 2) := by
    rw [tensorEigVec_def, Fin.prod_univ_three,
      show (isSymmetric_counterFactors1 0).eigenvalues finrank_euclideanSpace_fin = ![1, 1] from
        eigenvalues_id_fin2,
      show (isSymmetric_counterFactors1 1).eigenvalues finrank_euclideanSpace_fin = ![1, 0] from
        eigenvalues_projOfVec_fin2 norm_psi12,
      show (isSymmetric_counterFactors1 2).eigenvalues finrank_euclideanSpace_fin = ![1, 0] from
        eigenvalues_projOfVec_fin2 norm_psi13]
  have h2 (p : ∀ i : Fin 3, Fin (counterDims i)) :
      tensorEigVec isSymmetric_counterFactors2 p =
        (![1, 0] : Fin 2 → ℝ) (p 0) * (![1, 1] : Fin 2 → ℝ) (p 1) *
          (![1, 0] : Fin 2 → ℝ) (p 2) := by
    rw [tensorEigVec_def, Fin.prod_univ_three,
      show (isSymmetric_counterFactors2 0).eigenvalues finrank_euclideanSpace_fin = ![1, 0] from
        eigenvalues_projOfVec_fin2 norm_psi21,
      show (isSymmetric_counterFactors2 1).eigenvalues finrank_euclideanSpace_fin = ![1, 1] from
        eigenvalues_id_fin2,
      show (isSymmetric_counterFactors2 2).eigenvalues finrank_euclideanSpace_fin = ![1, 0] from
        eigenvalues_projOfVec_fin2 norm_psi23]
  have h3 (p : ∀ i : Fin 3, Fin (counterDims i)) :
      tensorEigVec isSymmetric_counterFactors3 p =
        (![1, 0] : Fin 2 → ℝ) (p 0) * (![1, 0] : Fin 2 → ℝ) (p 1) *
          (![1, 1] : Fin 2 → ℝ) (p 2) := by
    rw [tensorEigVec_def, Fin.prod_univ_three,
      show (isSymmetric_counterFactors3 0).eigenvalues finrank_euclideanSpace_fin = ![1, 0] from
        eigenvalues_projOfVec_fin2 norm_psi31,
      show (isSymmetric_counterFactors3 1).eigenvalues finrank_euclideanSpace_fin = ![1, 0] from
        eigenvalues_projOfVec_fin2 norm_psi32,
      show (isSymmetric_counterFactors3 2).eigenvalues finrank_euclideanSpace_fin = ![1, 1] from
        eigenvalues_id_fin2]
  funext k
  simp only [Function.comp_apply, counterRHSVec_def, h1, h2, h3]
  fin_cases k <;> norm_num [rhsOrderEquiv, rhsOrder, mkTuple]

/-- For any enumeration `e` of the product index set, the sum of the three largest coordinates of
`counterRHSVec` equals $5$. -/
theorem prefixSum_three_counterRHSVec
    (e : Fin (∏ i : Fin 3, counterDims i) ≃ (∀ i : Fin 3, Fin (counterDims i))) :
    TauCeti.prefixSum 3 (TauCeti.decSort (counterRHSVec ∘ e)) = 5 := by
  have hprod : (∏ i : Fin 3, counterDims i) = 8 := by decide
  revert e
  rw [hprod]
  intro e
  let σ : Equiv.Perm (Fin 8) := e.trans rhsOrderEquiv.symm
  have hcomp : counterRHSVec ∘ e = (counterRHSVec ∘ rhsOrderEquiv) ∘ σ := by
    funext k; simp [σ]
  rw [hcomp, TauCeti.decSort_comp_perm, counterRHSVec_comp_rhsOrderEquiv]
  have hanti : Antitone (![3, 1, 1, 1, 0, 0, 0, 0] : Fin 8 → ℝ) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  rw [TauCeti.decSort_eq_self_of_antitone hanti, TauCeti.prefixSum_def, Finset.sum_filter,
    Fin.sum_univ_eight]
  norm_num

/-! ### 4. Rank-One Decomposition of `counterOp` and Explicit Witness Frame -/

private def mkVec (x y z : EuclideanSpace ℂ (Fin 2)) :
    ∀ i : Fin 3, EuclideanSpace ℂ (Fin (counterDims i))
  | ⟨0, _⟩ => x
  | ⟨1, _⟩ => y
  | ⟨2, _⟩ => z

private lemma tprod_smul_mkVec (c0 c1 c2 : ℂ) (x y z : EuclideanSpace ℂ (Fin 2)) :
    (⨂ₜ[ℂ] i : Fin 3, mkVec (c0 • x) (c1 • y) (c2 • z) i) =
      (c0 * c1 * c2) • (⨂ₜ[ℂ] i : Fin 3, mkVec x y z i) := by
  have h : (fun i : Fin 3 ↦ mkVec (c0 • x) (c1 • y) (c2 • z) i) =
      fun i : Fin 3 ↦ (![c0, c1, c2] i) • mkVec x y z i := by
    funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
  rw [h, MultilinearMap.map_smul_univ, Fin.prod_univ_three]
  rfl

private lemma stdProdBasis_eq_mkVec (p : ∀ i : Fin 3, Fin (counterDims i)) :
    stdProdBasis ℂ counterDims p =
      ⨂ₜ[ℂ] i : Fin 3, mkVec (EuclideanSpace.basisFun (Fin 2) ℂ (p 0))
        (EuclideanSpace.basisFun (Fin 2) ℂ (p 1))
        (EuclideanSpace.basisFun (Fin 2) ℂ (p 2)) i := by
  rw [stdProdBasis_apply]
  congr 1
  funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl

private lemma inner_basisFun_fin2 (k a : Fin 2) :
    ⟪EuclideanSpace.basisFun (Fin 2) ℂ k, EuclideanSpace.basisFun (Fin 2) ℂ a⟫_ℂ =
      if k = a then 1 else 0 := by
  split_ifs with h
  · subst h
    rw [inner_self_eq_norm_sq_to_K, (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal.1]; simp
  · exact (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal.2 h

private lemma smul_basis_sum_fin2 {E : Type*} [AddCommGroup E] [Module ℂ E]
    (f : Fin 2 → E) (a : Fin 2) (s c z : ℂ) (hs : s = c * z) :
    s • f a = c • (((if (0 : Fin 2) = a then (1 : ℂ) else 0) * z) • f 0 +
      ((if (1 : Fin 2) = a then (1 : ℂ) else 0) * z) • f 1) := by
  subst hs
  match a with
  | 0 => simp [smul_smul]
  | 1 => simp [smul_smul]

private noncomputable def phi1 (k : Fin 2) : TensorSpace ℂ counterDims :=
  ⨂ₜ[ℂ] i : Fin 3, mkVec (EuclideanSpace.basisFun (Fin 2) ℂ k) psi12Raw psi13Raw i

private noncomputable def phi2 (k : Fin 2) : TensorSpace ℂ counterDims :=
  ⨂ₜ[ℂ] i : Fin 3, mkVec psi21Raw (EuclideanSpace.basisFun (Fin 2) ℂ k) psi23Raw i

private noncomputable def phi3 (k : Fin 2) : TensorSpace ℂ counterDims :=
  ⨂ₜ[ℂ] i : Fin 3, mkVec psi31Raw psi32Raw (EuclideanSpace.basisFun (Fin 2) ℂ k) i

private lemma norm_sq_of_inv_sqrt_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ((1 / (Real.sqrt a : ℂ)) * starRingEnd ℂ (1 / (Real.sqrt a : ℂ))) *
      ((1 / (Real.sqrt b : ℂ)) * starRingEnd ℂ (1 / (Real.sqrt b : ℂ))) =
    ((1 / (a * b) : ℝ) : ℂ) := by
  have hsq (x : ℝ) (hx : 0 < x) :
      (1 / (Real.sqrt x : ℂ)) * starRingEnd ℂ (1 / (Real.sqrt x : ℂ)) = ((x⁻¹ : ℝ) : ℂ) := by
    simp only [one_div, Complex.conj_ofReal, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
      ← mul_inv, Real.mul_self_sqrt hx.le]
  rw [hsq a ha, hsq b hb, ← Complex.ofReal_mul, one_div, mul_inv]

private lemma projOfVec_smul_eq (c : ℂ) (v x : EuclideanSpace ℂ (Fin 2)) :
    projOfVec (c • v) x = (c * starRingEnd ℂ c * ⟪v, x⟫_ℂ) • v := by
  rw [projOfVec_apply, inner_smul_left, smul_smul]; ring_nf

private lemma inner_tprod_mkVec (x₁ y₁ z₁ x₂ y₂ z₂ : EuclideanSpace ℂ (Fin 2)) :
    ⟪⨂ₜ[ℂ] i : Fin 3, mkVec x₁ y₁ z₁ i, ⨂ₜ[ℂ] i : Fin 3, mkVec x₂ y₂ z₂ i⟫_ℂ =
      ⟪x₁, x₂⟫_ℂ * ⟪y₁, y₂⟫_ℂ * ⟪z₁, z₂⟫_ℂ := by
  rw [PiTensorProduct.inner_tprod, Fin.prod_univ_three]
  rfl

private lemma piTensorProduct_map_counterFactors1_eq :
    PiTensorProduct.map counterFactors1 =
      ((1 / 780 : ℝ) : ℂ) • (projOfVec (phi1 0) + projOfVec (phi1 1)) := by
  apply (stdProdBasis ℂ counterDims).toBasis.ext
  intro p
  rw [OrthonormalBasis.coe_toBasis, stdProdBasis_eq_mkVec, PiTensorProduct.map_tprod]
  simp only [LinearMap.smul_apply, LinearMap.add_apply, projOfVec_apply]
  let a0 : Fin 2 := p 0
  let e1 := EuclideanSpace.basisFun (Fin 2) ℂ (p 1)
  let e2 := EuclideanSpace.basisFun (Fin 2) ℂ (p 2)
  have hfac : (fun i : Fin 3 ↦ counterFactors1 i
        (mkVec (EuclideanSpace.basisFun (Fin 2) ℂ a0) e1 e2 i)) =
      mkVec ((1 : ℂ) • EuclideanSpace.basisFun (Fin 2) ℂ a0)
        (((1 / (Real.sqrt 26 : ℂ)) * starRingEnd ℂ (1 / (Real.sqrt 26 : ℂ)) *
            ⟪psi12Raw, e1⟫_ℂ) • psi12Raw)
        (((1 / (Real.sqrt 30 : ℂ)) * starRingEnd ℂ (1 / (Real.sqrt 30 : ℂ)) *
            ⟪psi13Raw, e2⟫_ℂ) • psi13Raw) := by
    funext i
    match i with
    | ⟨0, _⟩ => exact (one_smul ℂ _).symm
    | ⟨1, _⟩ => exact projOfVec_smul_eq _ psi12Raw e1
    | ⟨2, _⟩ => exact projOfVec_smul_eq _ psi13Raw e2
  rw [hfac, tprod_smul_mkVec]
  have hinner (k : Fin 2) :
      ⟪phi1 k, ⨂ₜ[ℂ] i : Fin 3, mkVec (EuclideanSpace.basisFun (Fin 2) ℂ a0) e1 e2 i⟫_ℂ =
        (if k = a0 then (1 : ℂ) else 0) * (⟪psi12Raw, e1⟫_ℂ * ⟪psi13Raw, e2⟫_ℂ) := by
    rw [phi1, inner_tprod_mkVec, inner_basisFun_fin2 k a0, mul_assoc]
  rw [hinner 0, hinner 1]
  refine smul_basis_sum_fin2 phi1 a0 _ _ (⟪psi12Raw, e1⟫_ℂ * ⟪psi13Raw, e2⟫_ℂ) ?_
  have hc : ((1 / (Real.sqrt 26 : ℂ)) * starRingEnd ℂ (1 / (Real.sqrt 26 : ℂ))) *
      ((1 / (Real.sqrt 30 : ℂ)) * starRingEnd ℂ (1 / (Real.sqrt 30 : ℂ))) =
      ((1 / 780 : ℝ) : ℂ) := by
    simpa [show (26 : ℝ) * 30 = 780 by norm_num] using
      norm_sq_of_inv_sqrt_mul (by norm_num : (0 : ℝ) < 26) (by norm_num : (0 : ℝ) < 30)
  linear_combination (⟪psi12Raw, e1⟫_ℂ * ⟪psi13Raw, e2⟫_ℂ) * hc

private lemma piTensorProduct_map_counterFactors2_eq :
    PiTensorProduct.map counterFactors2 =
      ((1 / 196 : ℝ) : ℂ) • (projOfVec (phi2 0) + projOfVec (phi2 1)) := by
  apply (stdProdBasis ℂ counterDims).toBasis.ext
  intro p
  rw [OrthonormalBasis.coe_toBasis, stdProdBasis_eq_mkVec, PiTensorProduct.map_tprod]
  simp only [LinearMap.smul_apply, LinearMap.add_apply, projOfVec_apply]
  let a1 : Fin 2 := p 1
  let e0 := EuclideanSpace.basisFun (Fin 2) ℂ (p 0)
  let e2 := EuclideanSpace.basisFun (Fin 2) ℂ (p 2)
  have hfac : (fun i : Fin 3 ↦ counterFactors2 i
        (mkVec e0 (EuclideanSpace.basisFun (Fin 2) ℂ a1) e2 i)) =
      mkVec
        (((1 / (Real.sqrt 7 : ℂ)) * starRingEnd ℂ (1 / (Real.sqrt 7 : ℂ)) *
            ⟪psi21Raw, e0⟫_ℂ) • psi21Raw)
        ((1 : ℂ) • EuclideanSpace.basisFun (Fin 2) ℂ a1)
        (((1 / (Real.sqrt 28 : ℂ)) * starRingEnd ℂ (1 / (Real.sqrt 28 : ℂ)) *
            ⟪psi23Raw, e2⟫_ℂ) • psi23Raw) := by
    funext i
    match i with
    | ⟨0, _⟩ => exact projOfVec_smul_eq _ psi21Raw e0
    | ⟨1, _⟩ => exact (one_smul ℂ _).symm
    | ⟨2, _⟩ => exact projOfVec_smul_eq _ psi23Raw e2
  rw [hfac, tprod_smul_mkVec]
  have hinner (k : Fin 2) :
      ⟪phi2 k, ⨂ₜ[ℂ] i : Fin 3, mkVec e0 (EuclideanSpace.basisFun (Fin 2) ℂ a1) e2 i⟫_ℂ =
        (if k = a1 then (1 : ℂ) else 0) * (⟪psi21Raw, e0⟫_ℂ * ⟪psi23Raw, e2⟫_ℂ) := by
    rw [phi2, inner_tprod_mkVec, inner_basisFun_fin2 k a1]
    ring
  rw [hinner 0, hinner 1]
  refine smul_basis_sum_fin2 phi2 a1 _ _ (⟪psi21Raw, e0⟫_ℂ * ⟪psi23Raw, e2⟫_ℂ) ?_
  have hc : ((1 / (Real.sqrt 7 : ℂ)) * starRingEnd ℂ (1 / (Real.sqrt 7 : ℂ))) *
      ((1 / (Real.sqrt 28 : ℂ)) * starRingEnd ℂ (1 / (Real.sqrt 28 : ℂ))) =
      ((1 / 196 : ℝ) : ℂ) := by
    simpa [show (7 : ℝ) * 28 = 196 by norm_num] using
      norm_sq_of_inv_sqrt_mul (by norm_num : (0 : ℝ) < 7) (by norm_num : (0 : ℝ) < 28)
  linear_combination (⟪psi21Raw, e0⟫_ℂ * ⟪psi23Raw, e2⟫_ℂ) * hc

private lemma piTensorProduct_map_counterFactors3_eq :
    PiTensorProduct.map counterFactors3 =
      ((1 / 780 : ℝ) : ℂ) • (projOfVec (phi3 0) + projOfVec (phi3 1)) := by
  apply (stdProdBasis ℂ counterDims).toBasis.ext
  intro p
  rw [OrthonormalBasis.coe_toBasis, stdProdBasis_eq_mkVec, PiTensorProduct.map_tprod]
  simp only [LinearMap.smul_apply, LinearMap.add_apply, projOfVec_apply]
  let a2 : Fin 2 := p 2
  let e0 := EuclideanSpace.basisFun (Fin 2) ℂ (p 0)
  let e1 := EuclideanSpace.basisFun (Fin 2) ℂ (p 1)
  have hfac : (fun i : Fin 3 ↦ counterFactors3 i
        (mkVec e0 e1 (EuclideanSpace.basisFun (Fin 2) ℂ a2) i)) =
      mkVec
        (((1 / (Real.sqrt 26 : ℂ)) * starRingEnd ℂ (1 / (Real.sqrt 26 : ℂ)) *
            ⟪psi31Raw, e0⟫_ℂ) • psi31Raw)
        (((1 / (Real.sqrt 30 : ℂ)) * starRingEnd ℂ (1 / (Real.sqrt 30 : ℂ)) *
            ⟪psi32Raw, e1⟫_ℂ) • psi32Raw)
        ((1 : ℂ) • EuclideanSpace.basisFun (Fin 2) ℂ a2) := by
    funext i
    match i with
    | ⟨0, _⟩ => exact projOfVec_smul_eq _ psi31Raw e0
    | ⟨1, _⟩ => exact projOfVec_smul_eq _ psi32Raw e1
    | ⟨2, _⟩ => exact (one_smul ℂ _).symm
  rw [hfac, tprod_smul_mkVec]
  have hinner (k : Fin 2) :
      ⟪phi3 k, ⨂ₜ[ℂ] i : Fin 3, mkVec e0 e1 (EuclideanSpace.basisFun (Fin 2) ℂ a2) i⟫_ℂ =
        (if k = a2 then (1 : ℂ) else 0) * (⟪psi31Raw, e0⟫_ℂ * ⟪psi32Raw, e1⟫_ℂ) := by
    rw [phi3, inner_tprod_mkVec, inner_basisFun_fin2 k a2]
    ring
  rw [hinner 0, hinner 1]
  refine smul_basis_sum_fin2 phi3 a2 _ _ (⟪psi31Raw, e0⟫_ℂ * ⟪psi32Raw, e1⟫_ℂ) ?_
  have hc : ((1 / (Real.sqrt 26 : ℂ)) * starRingEnd ℂ (1 / (Real.sqrt 26 : ℂ))) *
      ((1 / (Real.sqrt 30 : ℂ)) * starRingEnd ℂ (1 / (Real.sqrt 30 : ℂ))) =
      ((1 / 780 : ℝ) : ℂ) := by
    simpa [show (26 : ℝ) * 30 = 780 by norm_num] using
      norm_sq_of_inv_sqrt_mul (by norm_num : (0 : ℝ) < 26) (by norm_num : (0 : ℝ) < 30)
  linear_combination (⟪psi31Raw, e0⟫_ℂ * ⟪psi32Raw, e1⟫_ℂ) * hc

private lemma re_inner_projOfVec_self (φ u : TensorSpace ℂ counterDims) :
    RCLike.re ⟪projOfVec φ u, u⟫_ℂ = Complex.normSq ⟪φ, u⟫_ℂ := by
  simp only [projOfVec_apply, inner_smul_left]
  rw [← Complex.normSq_eq_conj_mul_self, RCLike.re_to_complex, Complex.ofReal_re]

private lemma re_inner_counterOp_self (u : TensorSpace ℂ counterDims) :
    RCLike.re ⟪counterOp u, u⟫_ℂ =
      (1 / 780 : ℝ) * (Complex.normSq ⟪phi1 0, u⟫_ℂ + Complex.normSq ⟪phi1 1, u⟫_ℂ) +
      (1 / 196 : ℝ) * (Complex.normSq ⟪phi2 0, u⟫_ℂ + Complex.normSq ⟪phi2 1, u⟫_ℂ) +
      (1 / 780 : ℝ) * (Complex.normSq ⟪phi3 0, u⟫_ℂ + Complex.normSq ⟪phi3 1, u⟫_ℂ) := by
  rw [counterOp_def, piTensorProduct_map_counterFactors1_eq,
    piTensorProduct_map_counterFactors2_eq, piTensorProduct_map_counterFactors3_eq]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, inner_add_left, inner_smul_left,
    Complex.conj_ofReal, map_add, RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.add_re]
  simp only [← RCLike.re_to_complex, re_inner_projOfVec_self]

/-! ### 5. Exact Witness Vectors and Rational Verification -/

private def fin8ToTuple : Fin 8 → (∀ i : Fin 3, Fin (counterDims i))
  | ⟨0, _⟩ => mkTuple 0 0 0
  | ⟨1, _⟩ => mkTuple 0 0 1
  | ⟨2, _⟩ => mkTuple 0 1 0
  | ⟨3, _⟩ => mkTuple 0 1 1
  | ⟨4, _⟩ => mkTuple 1 0 0
  | ⟨5, _⟩ => mkTuple 1 0 1
  | ⟨6, _⟩ => mkTuple 1 1 0
  | ⟨7, _⟩ => mkTuple 1 1 1

private lemma fin8ToTuple_injective : Function.Injective fin8ToTuple := by
  intro j k h
  have hval : ∀ i : Fin 3, (fin8ToTuple j i).val = (fin8ToTuple k i).val := fun i ↦
    congrArg (fun p ↦ (p i).val) h
  have h0 := hval 0; have h1 := hval 1; have h2 := hval 2
  fin_cases j <;> fin_cases k <;> simp_all [fin8ToTuple, mkTuple]

private noncomputable def vecOfFin8 (c : Fin 8 → ℂ) : TensorSpace ℂ counterDims :=
  ∑ k : Fin 8, c k • stdProdBasis ℂ counterDims (fin8ToTuple k)

private lemma inner_vecOfFin8 (a b : Fin 8 → ℂ) :
    ⟪vecOfFin8 a, vecOfFin8 b⟫_ℂ = ∑ k : Fin 8, starRingEnd ℂ (a k) * b k := by
  simp only [vecOfFin8, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single j]
  · rw [inner_self_eq_norm_sq_to_K, (stdProdBasis ℂ counterDims).orthonormal.1]
    simp [mul_comm]
  · intro k _ hkj
    rw [(stdProdBasis ℂ counterDims).orthonormal.2 (fun h ↦ hkj (fin8ToTuple_injective h)),
      mul_zero]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma inner_tprod_vecOfFin8
    (u : ∀ i : Fin 3, EuclideanSpace ℂ (Fin (counterDims i))) (c : Fin 8 → ℂ) :
    ⟪⨂ₜ[ℂ] i, u i, vecOfFin8 c⟫_ℂ =
      ∑ k : Fin 8,
        starRingEnd ℂ ((u 0).ofLp (fin8ToTuple k 0) * (u 1).ofLp (fin8ToTuple k 1) *
          (u 2).ofLp (fin8ToTuple k 2)) * c k := by
  simp only [vecOfFin8, inner_sum, inner_smul_right, stdProdBasis_apply,
    PiTensorProduct.inner_tprod, Fin.prod_univ_three]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hb (i : Fin 3) :
      ⟪u i, EuclideanSpace.basisFun (Fin (counterDims i)) ℂ (fin8ToTuple k i)⟫_ℂ =
        starRingEnd ℂ ((u i).ofLp (fin8ToTuple k i)) := by
    rw [← inner_conj_symm, ← OrthonormalBasis.repr_apply_apply, EuclideanSpace.basisFun_repr]
  rw [hb 0, hb 1, hb 2, map_mul, map_mul]
  ring

private def v0Coord : Fin 8 → ℂ :=
  ![(-5 : ℂ), -2 - Complex.I, -20, -8 - 3 * Complex.I,
    -14 - 2 * Complex.I, -6 - 3 * Complex.I, -47 - 13 * Complex.I, -20 - 12 * Complex.I]

private def v1Coord : Fin 8 → ℂ :=
  ![(8 : ℂ), 1 + 3 * Complex.I, 33 - 9 * Complex.I, 13 - 3 * Complex.I,
    4 - 6 * Complex.I, -15 + 4 * Complex.I, 3 - 2 * Complex.I, -43 - 4 * Complex.I]

private def v2Coord : Fin 8 → ℂ :=
  ![(23 : ℂ), 4, -17 - 16 * Complex.I, -9 - 17 * Complex.I,
    37 + 21 * Complex.I, 1 + 4 * Complex.I, -1 + 9 * Complex.I, -5 - 16 * Complex.I]

private noncomputable def v0 : TensorSpace ℂ counterDims := vecOfFin8 v0Coord
private noncomputable def v1 : TensorSpace ℂ counterDims := vecOfFin8 v1Coord
private noncomputable def v2 : TensorSpace ℂ counterDims := vecOfFin8 v2Coord

private lemma G00 : ⟪v0, v0⟫_ℂ = 3670 := by
  rw [v0, inner_vecOfFin8, Fin.sum_univ_eight]
  simp only [v0Coord, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    map_neg, map_sub, map_mul, map_ofNat, Complex.conj_I]
  ring_nf; simp only [Complex.I_sq]; norm_num

private lemma G01 : ⟪v0, v1⟫_ℂ = 27 - 42 * Complex.I := by
  rw [v0, v1, inner_vecOfFin8, Fin.sum_univ_eight]
  simp only [v0Coord, v1Coord, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    map_neg, map_sub, map_mul, map_ofNat, Complex.conj_I]
  ring_nf; simp only [Complex.I_sq]; ring

private lemma G02 : ⟪v0, v2⟫_ℂ = -16 + 16 * Complex.I := by
  rw [v0, v2, inner_vecOfFin8, Fin.sum_univ_eight]
  simp only [v0Coord, v2Coord, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    map_neg, map_sub, map_mul, map_ofNat, Complex.conj_I]
  ring_nf; simp only [Complex.I_sq]; ring

private lemma G11 : ⟪v1, v1⟫_ℂ = 3593 := by
  rw [v1, inner_vecOfFin8, Fin.sum_univ_eight]
  simp only [v1Coord, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    map_neg, map_sub, map_add, map_mul, map_one, map_ofNat, Complex.conj_I]
  ring_nf; simp only [Complex.I_sq]; norm_num

private lemma G12 : ⟪v1, v2⟫_ℂ = -14 - 6 * Complex.I := by
  rw [v1, v2, inner_vecOfFin8, Fin.sum_univ_eight]
  simp only [v1Coord, v2Coord, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    map_neg, map_sub, map_add, map_mul, map_one, map_ofNat, Complex.conj_I]
  ring_nf; simp only [Complex.I_sq]; ring

private lemma G22 : ⟪v2, v2⟫_ℂ = 3650 := by
  rw [v2, inner_vecOfFin8, Fin.sum_univ_eight]
  simp only [v2Coord, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    map_neg, map_sub, map_add, map_mul, map_one, map_ofNat, Complex.conj_I]
  ring_nf; simp only [Complex.I_sq]; norm_num

private lemma G10 : ⟪v1, v0⟫_ℂ = 27 + 42 * Complex.I := by
  rw [← inner_conj_symm, G01]; simp [map_sub, map_mul, map_ofNat, Complex.conj_I]

private lemma G20 : ⟪v2, v0⟫_ℂ = -16 - 16 * Complex.I := by
  rw [← inner_conj_symm, G02]; simp [map_add, map_neg, map_mul, map_ofNat, Complex.conj_I]; ring

private lemma G21 : ⟪v2, v1⟫_ℂ = -14 + 6 * Complex.I := by
  rw [← inner_conj_symm, G12]; simp [map_sub, map_neg, map_mul, map_ofNat, Complex.conj_I]

private lemma inner_phi1_0 (c : Fin 8 → ℂ) :
    ⟪phi1 0, vecOfFin8 c⟫_ℂ =
      (2 - 4 * Complex.I) * c 0 + (1 - 3 * Complex.I) * c 1 +
      (20 - 10 * Complex.I) * c 2 + (13 - 9 * Complex.I) * c 3 := by
  rw [phi1, inner_tprod_vecOfFin8, Fin.sum_univ_eight]
  simp only [fin8ToTuple, mkTuple, mkVec, psi12Raw, psi13Raw, EuclideanSpace.basisFun_apply,
    PiLp.single_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceEq, ↓reduceIte,
    zero_mul, map_zero, one_mul, map_mul, map_add, map_sub, map_one, map_ofNat, Complex.conj_I]
  ring_nf; simp only [Complex.I_sq]; ring

private lemma inner_phi1_1 (c : Fin 8 → ℂ) :
    ⟪phi1 1, vecOfFin8 c⟫_ℂ =
      (2 - 4 * Complex.I) * c 4 + (1 - 3 * Complex.I) * c 5 +
      (20 - 10 * Complex.I) * c 6 + (13 - 9 * Complex.I) * c 7 := by
  rw [phi1, inner_tprod_vecOfFin8, Fin.sum_univ_eight]
  simp only [fin8ToTuple, mkTuple, mkVec, psi12Raw, psi13Raw, EuclideanSpace.basisFun_apply,
    PiLp.single_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceEq, ↓reduceIte,
    zero_mul, map_zero, one_mul, map_mul, map_add, map_sub, map_one, map_ofNat, Complex.conj_I]
  ring_nf; simp only [Complex.I_sq]; ring

private lemma inner_phi2_0 (c : Fin 8 → ℂ) :
    ⟪phi2 0, vecOfFin8 c⟫_ℂ =
      (4 - 6 * Complex.I) * c 0 + (-2 * Complex.I) * c 1 +
      (3 - 11 * Complex.I) * c 4 + (-1 - 3 * Complex.I) * c 5 := by
  rw [phi2, inner_tprod_vecOfFin8, Fin.sum_univ_eight]
  simp only [fin8ToTuple, mkTuple, mkVec, psi21Raw, psi23Raw, EuclideanSpace.basisFun_apply,
    PiLp.single_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceEq, ↓reduceIte,
    zero_mul, mul_zero, map_zero, mul_one, map_mul, map_add, map_one, map_ofNat, Complex.conj_I]
  ring_nf; simp only [Complex.I_sq]; ring

private lemma inner_phi2_1 (c : Fin 8 → ℂ) :
    ⟪phi2 1, vecOfFin8 c⟫_ℂ =
      (4 - 6 * Complex.I) * c 2 + (-2 * Complex.I) * c 3 +
      (3 - 11 * Complex.I) * c 6 + (-1 - 3 * Complex.I) * c 7 := by
  rw [phi2, inner_tprod_vecOfFin8, Fin.sum_univ_eight]
  simp only [fin8ToTuple, mkTuple, mkVec, psi21Raw, psi23Raw, EuclideanSpace.basisFun_apply,
    PiLp.single_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceEq, ↓reduceIte,
    zero_mul, mul_zero, map_zero, mul_one, map_mul, map_add, map_one, map_ofNat, Complex.conj_I]
  ring_nf; simp only [Complex.I_sq]; ring

private lemma inner_phi3_0 (c : Fin 8 → ℂ) :
    ⟪phi3 0, vecOfFin8 c⟫_ℂ =
      (2 - Complex.I) * c 0 + (3 - 4 * Complex.I) * c 2 +
      (10 - 5 * Complex.I) * c 4 + (15 - 20 * Complex.I) * c 6 := by
  rw [phi3, inner_tprod_vecOfFin8, Fin.sum_univ_eight]
  simp only [fin8ToTuple, mkTuple, mkVec, psi31Raw, psi32Raw, EuclideanSpace.basisFun_apply,
    PiLp.single_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceEq, ↓reduceIte,
    mul_zero, map_zero, mul_one, one_mul, map_mul, map_add, map_ofNat, Complex.conj_I]
  ring

private lemma inner_phi3_1 (c : Fin 8 → ℂ) :
    ⟪phi3 1, vecOfFin8 c⟫_ℂ =
      (2 - Complex.I) * c 1 + (3 - 4 * Complex.I) * c 3 +
      (10 - 5 * Complex.I) * c 5 + (15 - 20 * Complex.I) * c 7 := by
  rw [phi3, inner_tprod_vecOfFin8, Fin.sum_univ_eight]
  simp only [fin8ToTuple, mkTuple, mkVec, psi31Raw, psi32Raw, EuclideanSpace.basisFun_apply,
    PiLp.single_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceEq, ↓reduceIte,
    mul_zero, map_zero, mul_one, one_mul, map_mul, map_add, map_ofNat, Complex.conj_I]
  ring

private noncomputable def w0 : TensorSpace ℂ counterDims := v0
private noncomputable def w1 : TensorSpace ℂ counterDims :=
  (-27 + 42 * Complex.I) • v0 + (3670 : ℂ) • v1
private noncomputable def w2 : TensorSpace ℂ counterDims :=
  (56858 - 57062 * Complex.I) • v0 + (50276 + 21780 * Complex.I) • v1 + (13183817 : ℂ) • v2

private noncomputable def orthFrame : Fin 3 → TensorSpace ℂ counterDims
  | 0 => w0 | 1 => w1 | 2 => w2

private lemma I_pow_three : Complex.I ^ 3 = -Complex.I := by
  rw [pow_succ, Complex.I_sq]; ring

private lemma inner_w0_w1 : ⟪w0, w1⟫_ℂ = 0 := by
  simp only [w0, w1, inner_add_right, inner_smul_right, G00, G01]; ring

private lemma inner_w0_w2 : ⟪w0, w2⟫_ℂ = 0 := by
  simp only [w0, w2, inner_add_right, inner_smul_right, G00, G01, G02]
  ring_nf; simp only [Complex.I_sq]; ring

private lemma inner_w1_w2 : ⟪w1, w2⟫_ℂ = 0 := by
  simp only [w1, w2, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    G00, G01, G02, G10, G11, G12, map_add, map_neg, map_mul, map_ofNat, Complex.conj_I]
  ring_nf; simp only [Complex.I_sq, I_pow_three]; ring

private lemma norm_sq_of_inner_eq {x : TensorSpace ℂ counterDims} {r : ℝ}
    (hx : ⟪x, x⟫_ℂ = (r : ℂ)) : ‖x‖ ^ 2 = r := by
  have h := congrArg Complex.re ((inner_self_eq_norm_sq_to_K (𝕜 := ℂ) x).symm.trans hx)
  simpa [sq, Complex.mul_re] using h

private lemma norm_sq_w0 : ‖w0‖ ^ 2 = (3670 : ℝ) :=
  norm_sq_of_inner_eq (by simpa [w0] using G00)

private lemma norm_sq_w1 : ‖w1‖ ^ 2 = (48384608390 : ℝ) := by
  refine norm_sq_of_inner_eq ?_
  simp only [w1, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    G00, G01, G10, G11, map_add, map_neg, map_mul, map_ofNat, Complex.conj_I]
  ring_nf; simp only [Complex.I_sq]; norm_num

private lemma norm_sq_w2 : ‖w2‖ ^ 2 = (634382529134338162 : ℝ) := by
  refine norm_sq_of_inner_eq ?_
  simp only [w2, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    G00, G01, G02, G10, G11, G12, G20, G21, G22, map_add, map_sub, map_mul,
    map_ofNat, Complex.conj_I]
  ring_nf; simp only [Complex.I_sq]; norm_num

private lemma re_inner_counterOp_w0 :
    RCLike.re ⟪counterOp w0, w0⟫_ℂ = (196040489 / 19110 : ℝ) := by
  rw [re_inner_counterOp_self]
  simp only [w0, v0, inner_phi1_0, inner_phi1_1, inner_phi2_0, inner_phi2_1,
    inner_phi3_0, inner_phi3_1, v0Coord, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
  norm_num

private lemma re_inner_counterOp_w1 :
    RCLike.re ⟪counterOp w1, w1⟫_ℂ = (1036844300060417 / 19110 : ℝ) := by
  rw [re_inner_counterOp_self]
  simp only [w1, inner_add_right, inner_smul_right, v0, v1, inner_phi1_0, inner_phi1_1,
    inner_phi2_0, inner_phi2_1, inner_phi3_0, inner_phi3_1, v0Coord, v1Coord,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
  norm_num

private lemma re_inner_counterOp_w2 :
    RCLike.re ⟪counterOp w2, w2⟫_ℂ = (4506311264430232537873 / 6370 : ℝ) := by
  rw [re_inner_counterOp_self]
  simp only [w2, inner_add_right, inner_smul_right, v0, v1, v2, inner_phi1_0, inner_phi1_1,
    inner_phi2_0, inner_phi2_1, inner_phi3_0, inner_phi3_1, v0Coord, v1Coord, v2Coord,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
  norm_num

private noncomputable def unitFrame (r : Fin 3) : TensorSpace ℂ counterDims :=
  ((‖orthFrame r‖ : ℂ)⁻¹) • orthFrame r

private lemma norm_orthFrame_pos (r : Fin 3) : 0 < ‖orthFrame r‖ := by
  match r with
  | 0 => have := norm_sq_w0; change 0 < ‖w0‖; nlinarith [norm_nonneg w0]
  | 1 => have := norm_sq_w1; change 0 < ‖w1‖; nlinarith [norm_nonneg w1]
  | 2 => have := norm_sq_w2; change 0 < ‖w2‖; nlinarith [norm_nonneg w2]

private lemma orthonormal_unitFrame : Orthonormal ℂ unitFrame := by
  refine ⟨fun r ↦ ?_, fun r s hrs ↦ ?_⟩
  · have hpos := norm_orthFrame_pos r
    rw [unitFrame, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le,
      inv_mul_cancel₀ hpos.ne']
  · simp only [unitFrame, inner_smul_left, inner_smul_right]
    have horth : ⟪orthFrame r, orthFrame s⟫_ℂ = 0 := by
      match r, s with
      | 0, 0 => exact absurd rfl hrs
      | 0, 1 => exact inner_w0_w1
      | 0, 2 => exact inner_w0_w2
      | 1, 0 => change ⟪w1, w0⟫_ℂ = 0; rw [← inner_conj_symm, inner_w0_w1, map_zero]
      | 1, 1 => exact absurd rfl hrs
      | 1, 2 => exact inner_w1_w2
      | 2, 0 => change ⟪w2, w0⟫_ℂ = 0; rw [← inner_conj_symm, inner_w0_w2, map_zero]
      | 2, 1 => change ⟪w2, w1⟫_ℂ = 0; rw [← inner_conj_symm, inner_w1_w2, map_zero]
      | 2, 2 => exact absurd rfl hrs
    rw [horth, mul_zero, mul_zero]

private lemma re_inner_counterOp_unitFrame (r : Fin 3) :
    RCLike.re ⟪counterOp (unitFrame r), unitFrame r⟫_ℂ =
      RCLike.re ⟪counterOp (orthFrame r), orthFrame r⟫_ℂ / ‖orthFrame r‖ ^ 2 := by
  rw [unitFrame, map_smul, inner_smul_left, inner_smul_right]
  simp only [Complex.conj_ofReal, RCLike.re_to_complex, ← mul_assoc,
    ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

/-- The sum of the three largest eigenvalues of `counterOp` strictly exceeds the sum of the three
largest coordinates of `counterRHSVec` by more than $0.03$. -/
theorem counterexample_topEigSum_gap
    (e : Fin (∏ i : Fin 3, counterDims i) ≃ (∀ i : Fin 3, Fin (counterDims i))) :
    TauCeti.prefixSum 3 (TauCeti.decSort (counterRHSVec ∘ e)) + (3 / 100 : ℝ) <
      topEigSum isSymmetric_counterOp (finrank_tensorSpace ℂ counterDims) 3 := by
  rw [prefixSum_three_counterRHSVec e]
  have hky : ∑ r : Fin 3, RCLike.re ⟪counterOp (unitFrame r), unitFrame r⟫_ℂ ≤
      topEigSum isSymmetric_counterOp (finrank_tensorSpace ℂ counterDims) 3 := by
    simpa using sum_re_inner_le_topEigSum isSymmetric_counterOp
      (finrank_tensorSpace ℂ counterDims) orthonormal_unitFrame
  have hsum : (5 : ℝ) + (3 / 100 : ℝ) <
      ∑ r : Fin 3, RCLike.re ⟪counterOp (unitFrame r), unitFrame r⟫_ℂ := by
    rw [Fin.sum_univ_three]
    simp only [re_inner_counterOp_unitFrame, orthFrame, re_inner_counterOp_w0,
      re_inner_counterOp_w1, re_inner_counterOp_w2, norm_sq_w0, norm_sq_w1, norm_sq_w2]
    norm_num
  exact lt_of_lt_of_le hsum hky

/-- The eigenvalues of `counterOp` are not majorized by `counterRHSVec ∘ e` for any enumeration
`e` of the product index set. -/
theorem not_majorizedBy_counterexample
    (e : Fin (∏ i : Fin 3, counterDims i) ≃ (∀ i : Fin 3, Fin (counterDims i))) :
    ¬ TauCeti.MajorizedBy
        (isSymmetric_counterOp.eigenvalues (finrank_tensorSpace ℂ counterDims))
        (counterRHSVec ∘ e) := by
  intro hmaj
  have hsub := hmaj.weaklySubmajorizedBy
  rw [TauCeti.weaklySubmajorizedBy_iff] at hsub
  have h3 := hsub 3
  rw [TauCeti.decSort_eq_self_of_antitone
    (isSymmetric_counterOp.eigenvalues_antitone (finrank_tensorSpace ℂ counterDims))] at h3
  have hgap := counterexample_topEigSum_gap e
  rw [topEigSum_def] at hgap
  linarith

end Papers.arxiv_2607_07913
